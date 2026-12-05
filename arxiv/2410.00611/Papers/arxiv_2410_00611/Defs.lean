module

/-
Source paper attribution (adapted work):
  Title: The combinatorial structure and value distributions of plateaued functions
  Authors: Lukas Kölsch, Alexandr Polujan
  Source: https://arxiv.org/abs/2410.00611 (arXiv:2410.00611; DOI: 10.1007/s00145-026-09578-5)
  Source license: CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/),
    copyright (c) 2026 the author(s), provided without warranties
    (https://creativecommons.org/licenses/by/4.0/legalcode).
  Formalization license: Apache-2.0
  Modifications: Formalized in Lean 4 for Formal Papers; adapted statements, definitions, and
    proofs;
    no endorsement by the original authors is implied. See Papers/arxiv-2410.00611/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

import Mathlib.Algebra.Polynomial.Roots
import PaperLib.FieldTheory.Finite.PowerWaring
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Vectorial Models, Character Orthogonality, Value Distributions, and Differential Uniformity

Foundational prime-field vector space models, trace pairings, additive character orthogonality,
preimage/image value distributions, $d$-to-$1$ functions, affine/quadratic mappings, and
differential uniformity (including planar and APN mappings) for Lukas Kölsch and Alexandr Polujan,
*The combinatorial structure and value distributions of plateaued functions* (`arXiv:2410.00611`,
`REVISION3_publication.tex`).

## Main declarations

* **Models and pairings**: `VecSpace`, `vecDotPairing`, `tracePairing`, `prodTracePairing`,
  `finrank_eq_of_card_eq_pow`, `exists_linearEquiv_vecSpace`.
* **Character orthogonality**: `sum_stdAddChar_linearMap`, `sum_stdAddChar_pairing`,
  `sum_stdAddChar_pairing_right`, `sum_stdAddChar_pairing_sub`, `sum_stdAddChar_vecDotPairing`,
  `sum_stdAddChar_tracePairing`, `sum_stdAddChar_prodTracePairing`.
* **Value distributions & differentials**: `preimageFinset`, `preimageCard`, `imageFinset`,
  `valueDistMultiset`, `IsBalanced`, `IsDToOne`, `IsAffine`, `IsQuadratic`, `diffCount`,
  `diffUniformity`, `IsDifferentialAtMostTwoValued`, `IsPlanar`, `IsAPN`,
  `diffCount_even_of_char_two`, `isDifferentialAtMostTwoValued_of_isAPN`.
* **Equivalence & shift transport**: `card_imageFinset_comp_equiv`,
  `card_imageFinset_precomp_equiv`, `preimageCard_equiv`, `preimageCard_add_const`,
  `preimageCard_comp_add`, `valueDistMultiset_add_const`, `valueDistMultiset_comp_add`,
  `diffCount_linearEquiv`, `diffUniformity_linearEquiv`.

## Source correspondence

* Section 2 (`\label{sec: 2}`): inner products on $\mathbb{F}_p^n$, $\mathbb{F}_{p^n}$, and
  $\mathbb{F}_{p^k} \times \mathbb{F}_{p^k}$, preimage sets, value distributions, balancedness,
  affine and quadratic maps, differential uniformity, planar/perfect nonlinear and APN functions.
* Section 3 (`\label{sec:walsh}`): fiberwise square-sum identity `\label{eq:walsh}`.
* Section 5.1 (`\label{sec 4.1}`): $d$-to-$1$ mappings (`IsDToOne`).

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_00611

open Finset

/-! ### Prime-field vector spaces and trace pairings -/

section Models

/-- The $n$-dimensional vector space $\mathbb{F}_p^n$ modeled as `Fin n → ZMod p`. -/
abbrev VecSpace (p n : ℕ) : Type := Fin n → ZMod p

lemma vecSpace_def (p n : ℕ) : VecSpace p n = (Fin n → ZMod p) := by rfl

/-- Standard dot-product bilinear pairing $\langle x, y \rangle = \sum_i x_i y_i$ on
`VecSpace p n`. -/
def vecDotPairing (p n : ℕ) : VecSpace p n →ₗ[ZMod p] VecSpace p n →ₗ[ZMod p] ZMod p :=
  LinearMap.mk₂ (ZMod p) dotProduct
    (fun x y z ↦ add_dotProduct x y z) (fun c x y ↦ smul_dotProduct c x y)
    (fun x y z ↦ dotProduct_add x y z) (fun c x y ↦ dotProduct_smul c x y)

@[simp, grind =]
lemma vecDotPairing_apply (p n : ℕ) (x y : VecSpace p n) :
    vecDotPairing p n x y = x ⬝ᵥ y := by rfl

/-- Symmetry of `vecDotPairing`. -/
lemma vecDotPairing_comm (p n : ℕ) (x y : VecSpace p n) :
    vecDotPairing p n x y = vecDotPairing p n y x := dotProduct_comm x y

/-- Left nondegeneracy of `vecDotPairing`. -/
lemma vecDotPairing_eq_zero_of_forall {p n : ℕ} {a : VecSpace p n}
    (h : ∀ x : VecSpace p n, vecDotPairing p n a x = 0) : a = 0 := dotProduct_eq_zero a h

/-- Right nondegeneracy of `vecDotPairing`. -/
lemma vecDotPairing_eq_zero_of_forall_right {p n : ℕ} {y : VecSpace p n}
    (h : ∀ a : VecSpace p n, vecDotPairing p n a y = 0) : y = 0 :=
  vecDotPairing_eq_zero_of_forall fun a ↦ by rw [vecDotPairing_comm]; exact h a

/-- Absolute trace pairing $(x, y) \mapsto \mathrm{Tr}_{E/\mathbb{F}_p}(x y)$ on a field $E$ over
$\mathbb{F}_p$. -/
noncomputable def tracePairing (p : ℕ) (E : Type*) [Field E] [Algebra (ZMod p) E] :
    E →ₗ[ZMod p] E →ₗ[ZMod p] ZMod p :=
  Algebra.traceForm (ZMod p) E

@[simp, grind =]
lemma tracePairing_apply (p : ℕ) (E : Type*) [Field E] [Algebra (ZMod p) E]
    (x y : E) : tracePairing p E x y = Algebra.trace (ZMod p) E (x * y) := by rfl

/-- Symmetry of `tracePairing`. -/
lemma tracePairing_comm (p : ℕ) (E : Type*) [Field E] [Algebra (ZMod p) E]
    (x y : E) : tracePairing p E x y = tracePairing p E y x := by
  simp only [tracePairing_apply, mul_comm]

/-- Left nondegeneracy of `tracePairing` on a finite field over $\mathbb{F}_p$. -/
lemma tracePairing_eq_zero_of_forall (p : ℕ) [Fact p.Prime] (E : Type*) [Field E] [Finite E]
    [Algebra (ZMod p) E] {a : E} (h : ∀ x : E, tracePairing p E a x = 0) : a = 0 :=
  (traceForm_nondegenerate (ZMod p) E).1 a h

/-- Right nondegeneracy of `tracePairing` on a finite field over $\mathbb{F}_p$. -/
lemma tracePairing_eq_zero_of_forall_right (p : ℕ) [Fact p.Prime] (E : Type*) [Field E] [Finite E]
    [Algebra (ZMod p) E] {y : E} (h : ∀ a : E, tracePairing p E a y = 0) : y = 0 :=
  tracePairing_eq_zero_of_forall p E fun a ↦ by rw [tracePairing_comm]; exact h a

/-- Product trace pairing on $E_1 \times E_2$ over $\mathbb{F}_p$. -/
noncomputable def prodTracePairing (p : ℕ) (E₁ E₂ : Type*) [Field E₁]
    [Algebra (ZMod p) E₁] [Field E₂] [Algebra (ZMod p) E₂] :
    (E₁ × E₂) →ₗ[ZMod p] (E₁ × E₂) →ₗ[ZMod p] ZMod p :=
  LinearMap.mk₂ (ZMod p)
    (fun u v ↦ Algebra.trace (ZMod p) E₁ (u.1 * v.1) + Algebra.trace (ZMod p) E₂ (u.2 * v.2))
    (fun u₁ u₂ v ↦ by simp only [Prod.fst_add, Prod.snd_add, add_mul, map_add]; ring)
    (fun c u v ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_mul_assoc, map_smul, smul_eq_mul]; ring)
    (fun u v₁ v₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, mul_add, map_add]; ring)
    (fun c u v ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, mul_smul_comm, map_smul, smul_eq_mul]; ring)

@[simp, grind =]
lemma prodTracePairing_apply (p : ℕ) (E₁ E₂ : Type*) [Field E₁]
    [Algebra (ZMod p) E₁] [Field E₂] [Algebra (ZMod p) E₂] (u v : E₁ × E₂) :
    prodTracePairing p E₁ E₂ u v =
      Algebra.trace (ZMod p) E₁ (u.1 * v.1) + Algebra.trace (ZMod p) E₂ (u.2 * v.2) := by rfl

/-- Symmetry of `prodTracePairing`. -/
lemma prodTracePairing_comm (p : ℕ) (E₁ E₂ : Type*) [Field E₁]
    [Algebra (ZMod p) E₁] [Field E₂] [Algebra (ZMod p) E₂] (u v : E₁ × E₂) :
    prodTracePairing p E₁ E₂ u v = prodTracePairing p E₁ E₂ v u := by
  simp only [prodTracePairing_apply, mul_comm]

/-- Left nondegeneracy of `prodTracePairing`. -/
lemma prodTracePairing_eq_zero_of_forall (p : ℕ) [Fact p.Prime] (E₁ E₂ : Type*) [Field E₁]
    [Finite E₁] [Algebra (ZMod p) E₁] [Field E₂] [Finite E₂] [Algebra (ZMod p) E₂]
    {a : E₁ × E₂} (h : ∀ x : E₁ × E₂, prodTracePairing p E₁ E₂ a x = 0) : a = 0 := by
  ext
  · exact tracePairing_eq_zero_of_forall p E₁ fun x₁ ↦ by simpa using h (x₁, 0)
  · exact tracePairing_eq_zero_of_forall p E₂ fun x₂ ↦ by simpa using h (0, x₂)

/-- Right nondegeneracy of `prodTracePairing`. -/
lemma prodTracePairing_eq_zero_of_forall_right (p : ℕ) [Fact p.Prime] (E₁ E₂ : Type*) [Field E₁]
    [Finite E₁] [Algebra (ZMod p) E₁] [Field E₂] [Finite E₂] [Algebra (ZMod p) E₂]
    {y : E₁ × E₂} (h : ∀ a : E₁ × E₂, prodTracePairing p E₁ E₂ a y = 0) : y = 0 :=
  prodTracePairing_eq_zero_of_forall p E₁ E₂ fun a ↦ by rw [prodTracePairing_comm]; exact h a

/-- Every finite field `E` with `[Algebra (ZMod p) E]` and `Fintype.card E = p ^ n` has
$\dim_{\mathbb{F}_p} E = n$. -/
lemma finrank_eq_of_card_eq_pow (p : ℕ) [hp : Fact p.Prime] (E : Type*) [Field E] [Fintype E]
    [Algebra (ZMod p) E] {n : ℕ} (hcard : Fintype.card E = p ^ n) :
    Module.finrank (ZMod p) E = n := by
  have hpow := Module.card_eq_pow_finrank (K := ZMod p) (V := E)
  rw [ZMod.card, hcard] at hpow
  exact Nat.pow_right_injective hp.out.one_lt hpow.symm

/-- Any finite-dimensional $\mathbb{F}_p$-vector space $V$ of cardinality $p^n$ admits a linear
equivalence $V \simeq_{\mathbb{F}_p} \mathrm{VecSpace}\,p\,n$. -/
lemma exists_linearEquiv_vecSpace (p : ℕ) [hp : Fact p.Prime] (V : Type*) [AddCommGroup V]
    [Module (ZMod p) V] [Fintype V] {n : ℕ} (hcard : Fintype.card V = p ^ n) :
    Nonempty (V ≃ₗ[ZMod p] VecSpace p n) := by
  have hpow := Module.card_eq_pow_finrank (K := ZMod p) (V := V)
  rw [ZMod.card, hcard] at hpow
  have hfin : Module.finrank (ZMod p) V = n :=
    Nat.pow_right_injective hp.out.one_lt hpow.symm
  have hfin_vec : Module.finrank (ZMod p) (VecSpace p n) = n := by
    change Module.finrank (ZMod p) (Fin n → ZMod p) = n
    rw [Module.finrank_pi, Fintype.card_fin]
  exact ⟨LinearEquiv.ofFinrankEq V (VecSpace p n) (hfin.trans hfin_vec.symm)⟩

/-- Every function $F : E \to E$ on a finite field $E$ has a unique univariate polynomial
representation $F(x) = \sum_{i < |E|} a_i x^i$ of degree strictly less than $|E|$. -/
theorem existsUnique_univariate_poly_repr {E : Type*} [Field E] [Fintype E] (F : E → E) :
    ∃! a : Fin (Fintype.card E) → E,
      ∀ x : E, F x = ∑ i : Fin (Fintype.card E), a i * x ^ (i : ℕ) := by
  classical
  let evalMap : (Fin (Fintype.card E) → E) → (E → E) :=
    fun a x ↦ ∑ i : Fin (Fintype.card E), a i * x ^ (i : ℕ)
  have hinj : Function.Injective evalMap := by
    intro a b hab
    by_contra hne
    have hex : ∃ i₀ : Fin (Fintype.card E), a i₀ ≠ b i₀ := by
      by_contra! hall
      exact hne (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    let P : Polynomial E :=
      ∑ i : Fin (Fintype.card E), Polynomial.monomial (i : ℕ) (a i - b i)
    have hcoeff : P.coeff (i₀ : ℕ) = a i₀ - b i₀ := by
      rw [← Polynomial.lcoeff_apply]
      dsimp only [P]
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj
        simp [Fin.val_injective.ne hj]
      · intro hi₀_mem
        exact absurd (Finset.mem_univ i₀) hi₀_mem
    have hP_ne : P ≠ 0 := fun h0 ↦ sub_ne_zero.mpr hi₀ (by simpa [h0] using hcoeff.symm)
    have hdeg_lt : P.natDegree < Fintype.card E := by
      refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
      rw [Finset.fold_max_lt]
      refine ⟨Fintype.card_pos, fun i _ ↦ ?_⟩
      exact lt_of_le_of_lt (Polynomial.natDegree_monomial_le _) i.isLt
    have heval_zero : ∀ x : E, P.eval x = 0 := fun x ↦ by
      rw [← Polynomial.coe_evalRingHom]
      dsimp only [P]
      rw [map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_monomial, sub_mul,
        Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (congrFun hab x)
    have hsub_roots : (Finset.univ : Finset E) ⊆ P.roots.toFinset := fun x _ ↦ by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      exact heval_zero x
    have hcard_le : Fintype.card E ≤ P.natDegree := by
      calc
        Fintype.card E = (Finset.univ : Finset E).card := Finset.card_univ.symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub_roots
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
    exact lt_irrefl _ (lt_of_le_of_lt hcard_le hdeg_lt)
  have hcard_eq : Fintype.card (Fin (Fintype.card E) → E) = Fintype.card (E → E) := by
    simp [Fintype.card_fin]
  have hbij : Function.Bijective evalMap :=
    (Fintype.bijective_iff_injective_and_card evalMap).mpr ⟨hinj, hcard_eq⟩
  obtain ⟨a, ha⟩ := hbij.surjective F
  refine ⟨a, fun x ↦ (congrFun ha x).symm, fun b hb ↦ hinj ?_⟩
  ext x
  exact (hb x).symm.trans (congrFun ha x).symm

/-- Every function $F : E \to K$ from a finite field $E$ to a subfield $K$ admits a univariate
relative-trace representation $F(x) = \mathrm{Tr}_{E/K}\!\left(\sum_{i < |E|} a_i x^i\right)$. -/
theorem exists_univariate_trace_repr {K E : Type*} [Field K] [Field E] [Fintype E]
    [Algebra K E] (F : E → K) :
    ∃ a : Fin (Fintype.card E) → E,
      ∀ x : E, F x = Algebra.trace K E (∑ i : Fin (Fintype.card E), a i * x ^ (i : ℕ)) := by
  have htr_ne : ∃ u : E, Algebra.trace K E u ≠ 0 := by
    by_contra! hall
    have h1 : (1 : E) = 0 :=
      (traceForm_nondegenerate K E).1 1 fun x ↦ by simpa [Algebra.traceForm_apply] using hall x
    exact one_ne_zero h1
  obtain ⟨u, hu⟩ := htr_ne
  obtain ⟨a, ha, _⟩ := existsUnique_univariate_poly_repr
    (fun x : E ↦ ((F x * (Algebra.trace K E u)⁻¹) • u))
  refine ⟨a, fun x ↦ ?_⟩
  have hax := congrArg (Algebra.trace K E) (ha x)
  rw [LinearMap.map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hu, mul_one] at hax
  exact hax

/-- When $[E : K] > 1$, the univariate relative-trace representation of any $F : E \to K$ is not
unique: there exist two distinct coefficient tuples representing $F$. -/
theorem exists_ne_univariate_trace_repr {K E : Type*} [Field K] [Field E] [Fintype E]
    [Algebra K E] (hdim : 1 < Module.finrank K E) (F : E → K) :
    ∃ a b : Fin (Fintype.card E) → E, a ≠ b ∧
      (∀ x : E, F x = Algebra.trace K E (∑ i : Fin (Fintype.card E), a i * x ^ (i : ℕ))) ∧
      (∀ x : E, F x = Algebra.trace K E (∑ i : Fin (Fintype.card E), b i * x ^ (i : ℕ))) := by
  classical
  obtain ⟨a, ha⟩ := exists_univariate_trace_repr F
  have hrk := LinearMap.finrank_range_add_finrank_ker (Algebra.trace K E)
  have hrange_le : Module.finrank K (LinearMap.range (Algebra.trace K E)) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range (Algebra.trace K E))
  have hker_pos : 0 < Module.finrank K (LinearMap.ker (Algebra.trace K E)) := by omega
  have hker_nt : Nontrivial (LinearMap.ker (Algebra.trace K E)) :=
    Module.nontrivial_of_finrank_pos hker_pos
  obtain ⟨⟨c, hc_ker⟩, hc_ne⟩ := exists_ne (0 : LinearMap.ker (Algebra.trace K E))
  have hc0 : c ≠ 0 := fun h ↦ hc_ne (Subtype.ext h)
  have htr_c : Algebra.trace K E c = 0 := LinearMap.mem_ker.mp hc_ker
  let i₀ : Fin (Fintype.card E) := ⟨0, Fintype.card_pos⟩
  let b : Fin (Fintype.card E) → E := fun i ↦ if i = i₀ then a i + c else a i
  have hab : a ≠ b := fun h ↦ hc0 <| by
    have hi₀ := congrFun h i₀
    simp only [b, ↓reduceIte, left_eq_add] at hi₀
    exact hi₀
  refine ⟨a, b, hab, ha, fun x ↦ ?_⟩
  have hsum : (∑ i : Fin (Fintype.card E), b i * x ^ (i : ℕ)) =
      (∑ i : Fin (Fintype.card E), a i * x ^ (i : ℕ)) + c := by
    have hdiff : ∀ i : Fin (Fintype.card E),
        b i * x ^ (i : ℕ) = a i * x ^ (i : ℕ) + if i = i₀ then c else 0 := fun i ↦ by
      by_cases hi : i = i₀
      · subst hi
        simp [b, i₀]
      · simp [b, hi]
    rw [Finset.sum_congr rfl fun i _ ↦ hdiff i, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp
  rw [hsum, map_add, htr_c, add_zero]
  exact ha x

end Models

/-! ### Character Orthogonality for Bilinear Pairings -/

section CharacterOrthogonality

private lemma neZero_p (p : ℕ) [hp : Fact p.Prime] : NeZero p := ⟨hp.out.ne_zero⟩
attribute [local instance] neZero_p

variable {p : ℕ} [Fact p.Prime]

/-- Orthogonality of `ZMod.stdAddChar` against a linear functional $\varphi : V \to \mathbb{F}_p$.
-/
lemma sum_stdAddChar_linearMap {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    (φ : V →ₗ[ZMod p] ZMod p) :
    (∑ x : V, ZMod.stdAddChar (φ x)) =
      @ite ℂ (φ = 0) (Classical.propDecidable _) (Fintype.card V : ℂ) 0 := by
  classical
  split_ifs with hφ
  · subst hφ; simp [Finset.sum_const, nsmul_eq_mul]
  · let ψ : AddChar V ℂ := ZMod.stdAddChar.compAddMonoidHom φ.toAddMonoidHom
    have hψ : ψ ≠ 1 := by
      have hne : ∃ v : V, φ v ≠ 0 := by by_contra! hall; exact hφ (LinearMap.ext hall)
      obtain ⟨v, hv⟩ := hne
      rw [AddChar.ne_one_iff]
      refine ⟨v, fun heq ↦ hv ?_⟩
      change ZMod.stdAddChar (φ v) = 1 at heq
      rwa [← (ZMod.stdAddChar (N := p)).map_zero_eq_one,
        ZMod.injective_stdAddChar.eq_iff] at heq
    exact AddChar.sum_eq_zero_of_ne_one hψ

/-- Character orthogonality for a left-nondegenerate bilinear pairing:
$\sum_{x \in V} \zeta_p^{\langle a, x \rangle} = |V| \cdot \mathbf{1}_{a = 0}$. -/
lemma sum_stdAddChar_pairing {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    [DecidableEq V] (B : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hB : ∀ a : V, (∀ x : V, B a x = 0) → a = 0) (a : V) :
    (∑ x : V, ZMod.stdAddChar (B a x)) = if a = 0 then (Fintype.card V : ℂ) else 0 := by
  have h := sum_stdAddChar_linearMap (p := p) (B a)
  have hiff : B a = 0 ↔ a = 0 := ⟨fun hz ↦ hB a (fun x ↦ congrArg (fun f ↦ f x) hz),
    fun hz ↦ by subst hz; simp⟩
  by_cases ha : a = 0 <;> simp [h, ha, hiff]

/-- Right-argument character orthogonality for a right-nondegenerate bilinear pairing. -/
lemma sum_stdAddChar_pairing_right {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    [DecidableEq V] (B : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hB_right : ∀ v : V, (∀ a : V, B a v = 0) → v = 0) (v : V) :
    (∑ a : V, ZMod.stdAddChar (B a v)) = if v = 0 then (Fintype.card V : ℂ) else 0 :=
  sum_stdAddChar_pairing B.flip hB_right v

/-- Subtracted character orthogonality:
$\sum_{x \in V} \zeta_p^{\langle a, x \rangle - \langle a', x \rangle} =
|V| \cdot \mathbf{1}_{a = a'}$. -/
lemma sum_stdAddChar_pairing_sub {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    [DecidableEq V] (B : V →ₗ[ZMod p] V →ₗ[ZMod p] ZMod p)
    (hB : ∀ a : V, (∀ x : V, B a x = 0) → a = 0) (a a' : V) :
    (∑ x : V, ZMod.stdAddChar (B a x - B a' x)) = if a = a' then (Fintype.card V : ℂ) else 0 := by
  have hsub : ∀ x : V, B a x - B a' x = B (a - a') x := fun x ↦ by
    simp only [map_sub, LinearMap.sub_apply]
  simp_rw [hsub, sum_stdAddChar_pairing B hB (a - a'), sub_eq_zero]

/-- Character orthogonality for `VecSpace p n` with `vecDotPairing`. -/
lemma sum_stdAddChar_vecDotPairing (n : ℕ) (a : VecSpace p n) :
    (∑ x : VecSpace p n, ZMod.stdAddChar (vecDotPairing p n a x)) =
      if a = 0 then ((p ^ n : ℕ) : ℂ) else 0 := by
  rw [sum_stdAddChar_pairing (vecDotPairing p n) (fun _ h ↦ vecDotPairing_eq_zero_of_forall h)]
  simp [VecSpace]

/-- Character orthogonality for `tracePairing` on a finite field `E`. -/
lemma sum_stdAddChar_tracePairing (E : Type*) [Field E] [Fintype E]
    [Algebra (ZMod p) E] [DecidableEq E] (a : E) :
    (∑ x : E, ZMod.stdAddChar (tracePairing p E a x)) =
      if a = 0 then (Fintype.card E : ℂ) else 0 :=
  sum_stdAddChar_pairing (tracePairing p E) (fun _ h ↦ tracePairing_eq_zero_of_forall p E h) a

/-- Character orthogonality for `prodTracePairing` on `E₁ × E₂`. -/
lemma sum_stdAddChar_prodTracePairing (E₁ E₂ : Type*) [Field E₁] [Fintype E₁]
    [Algebra (ZMod p) E₁] [Field E₂] [Fintype E₂] [Algebra (ZMod p) E₂]
    [DecidableEq E₁] [DecidableEq E₂] (a : E₁ × E₂) :
    (∑ x : E₁ × E₂, ZMod.stdAddChar (prodTracePairing p E₁ E₂ a x)) =
      if a = 0 then (Fintype.card (E₁ × E₂) : ℂ) else 0 :=
  sum_stdAddChar_pairing (prodTracePairing p E₁ E₂)
    (fun _ h ↦ prodTracePairing_eq_zero_of_forall p E₁ E₂ h) a

end CharacterOrthogonality

/-! ### Value Distributions, Preimages, Affine/Quadratic, and Differential Properties -/

section ValueDistributionAndDifferential

/-- Preimage finset $F^{-1}(\beta)$ for a map $F : V \to W$ between finite types. -/
def preimageFinset {V W : Type*} [Fintype V] [DecidableEq W] (F : V → W) (β : W) : Finset V :=
  Finset.univ.filter (fun x ↦ F x = β)

lemma preimageFinset_def {V W : Type*} [Fintype V] [DecidableEq W] (F : V → W) (β : W) :
    preimageFinset F β = Finset.univ.filter (fun x ↦ F x = β) := by rfl

@[simp, grind =]
lemma mem_preimageFinset {V W : Type*} [Fintype V] [DecidableEq W] (F : V → W) (β : W) (x : V) :
    x ∈ preimageFinset F β ↔ F x = β := by simp [preimageFinset]

/-- Preimage cardinality $|F^{-1}(\beta)|$. -/
def preimageCard {V W : Type*} [Fintype V] [DecidableEq W] (F : V → W) (β : W) : ℕ :=
  (preimageFinset F β).card

lemma preimageCard_def {V W : Type*} [Fintype V] [DecidableEq W] (F : V → W) (β : W) :
    preimageCard F β = (preimageFinset F β).card := by rfl

/-- Filter-cardinality characterization of `preimageCard`. -/
lemma preimageCard_eq_card_filter {V W : Type*} [Fintype V] [DecidableEq W] (F : V → W) (β : W) :
    preimageCard F β = (Finset.univ.filter (fun x ↦ F x = β)).card := by rfl

/-- Image finset $\mathrm{im}(F) = \{F(x) \mid x \in V\}$. -/
def imageFinset {V W : Type*} [Fintype V] [DecidableEq W] (F : V → W) : Finset W :=
  Finset.univ.image F

lemma imageFinset_def {V W : Type*} [Fintype V] [DecidableEq W] (F : V → W) :
    imageFinset F = Finset.univ.image F := by rfl

@[simp, grind =]
lemma mem_imageFinset {V W : Type*} [Fintype V] [DecidableEq W] (F : V → W) (β : W) :
    β ∈ imageFinset F ↔ ∃ x : V, F x = β := by simp [imageFinset]

/-- Nonemptiness of `imageFinset F` on a nonempty domain. -/
lemma imageFinset_nonempty {V W : Type*} [Fintype V] [Nonempty V] [DecidableEq W] (F : V → W) :
    (imageFinset F).Nonempty := by
  rw [imageFinset_def]
  exact Finset.univ_nonempty.image F

/-- Positive cardinality of `imageFinset F` on a nonempty domain. -/
lemma card_imageFinset_pos {V W : Type*} [Fintype V] [Nonempty V] [DecidableEq W] (F : V → W) :
    0 < (imageFinset F).card :=
  Finset.card_pos.mpr (imageFinset_nonempty F)

/-- $\beta \in \mathrm{im}(F)$ iff $0 < |F^{-1}(\beta)|$. -/
lemma mem_imageFinset_iff_preimageCard_pos {V W : Type*} [Fintype V] [DecidableEq W]
    (F : V → W) (β : W) : β ∈ imageFinset F ↔ 0 < preimageCard F β := by
  rw [mem_imageFinset, preimageCard_def, Finset.card_pos]; simp [Finset.Nonempty]

/-- If $\beta \notin \mathrm{im}(F)$, then $|F^{-1}(\beta)| = 0$. -/
lemma preimageCard_eq_zero_of_notMem_imageFinset {V W : Type*} [Fintype V] [DecidableEq W]
    {F : V → W} {β : W} (hβ : β ∉ imageFinset F) : preimageCard F β = 0 := by
  by_contra hne
  exact hβ ((mem_imageFinset_iff_preimageCard_pos F β).mpr (Nat.pos_of_ne_zero hne))

/-- Sum of preimage cardinalities over `imageFinset F` equals $|V|$. -/
lemma sum_imageFinset_preimageCard {V W : Type*} [Fintype V] [DecidableEq W] (F : V → W) :
    (∑ β ∈ imageFinset F, preimageCard F β) = Fintype.card V := by
  simp only [preimageCard, preimageFinset, imageFinset]
  rw [← Finset.card_eq_sum_card_fiberwise (f := F) (s := Finset.univ)
    (t := Finset.univ.image F) (fun x hx ↦ Finset.mem_image_of_mem F hx)]
  rfl

/-- Sum of preimage cardinalities over all $\beta \in W$ equals $|V|$. -/
lemma sum_preimageCard {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W] (F : V → W) :
    (∑ β : W, preimageCard F β) = Fintype.card V := by
  rw [← sum_imageFinset_preimageCard F]
  exact (Finset.sum_subset (Finset.subset_univ _) fun β _ hβ ↦
    preimageCard_eq_zero_of_notMem_imageFinset hβ).symm

/-- Sum of squares of preimage cardinalities over `imageFinset F` equals the sum over all $W$. -/
lemma sum_imageFinset_sq_preimageCard {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (F : V → W) :
    (∑ β ∈ imageFinset F, preimageCard F β ^ 2) = ∑ β : W, preimageCard F β ^ 2 := by
  refine Finset.sum_subset (Finset.subset_univ _) fun β _ hβ ↦ ?_
  rw [preimageCard_eq_zero_of_notMem_imageFinset hβ, sq, zero_mul]

/-- Sum of squared preimage cardinalities equals the collision count
$|\{(x, y) \in V \times V \mid F(x) = F(y)\}|$. -/
lemma sum_sq_preimageCard_eq_card_collisions {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (F : V → W) :
    (∑ β : W, preimageCard F β ^ 2) =
      (Finset.univ.filter (fun xy : V × V ↦ F xy.1 = F xy.2)).card := by
  classical
  have h1 : ∀ β : W, preimageCard F β ^ 2 =
      ((preimageFinset F β) ×ˢ (preimageFinset F β)).card := fun β ↦ by
    rw [Finset.card_product, sq, preimageCard_def]
  simp_rw [h1]
  rw [← Finset.card_biUnion]
  · congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_product,
      mem_preimageFinset, Finset.mem_filter]
    exact ⟨fun ⟨β, hx, hy⟩ ↦ hx.trans hy.symm, fun hxy ↦ ⟨F y, hxy, rfl⟩⟩
  · intro β₁ _ β₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h₁ h₂
    rw [Finset.mem_product, mem_preimageFinset, mem_preimageFinset] at h₁ h₂
    exact hne (h₁.1.symm.trans h₂.1)

/-- Surjectivity of $F$ is equivalent to $\mathrm{im}(F) = \mathrm{univ}$. -/
lemma surjective_iff_imageFinset_eq_univ {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (F : V → W) : Function.Surjective F ↔ imageFinset F = Finset.univ := by
  simp [Function.Surjective, Finset.eq_univ_iff_forall]

/-- Surjectivity of $F$ is equivalent to `0 < preimageCard F β` for every $\beta$. -/
lemma surjective_iff_forall_preimageCard_pos {V W : Type*} [Fintype V] [DecidableEq W]
    (F : V → W) : Function.Surjective F ↔ ∀ β : W, 0 < preimageCard F β := by
  simp_rw [← mem_imageFinset_iff_preimageCard_pos, mem_imageFinset, Function.Surjective]

/-- Multiset of nonzero preimage cardinalities $\{|F^{-1}(\beta)| \mid \beta \in \mathrm{im}(F)\}$.
-/
def valueDistMultiset {V W : Type*} [Fintype V] [DecidableEq W] (F : V → W) : Multiset ℕ :=
  (imageFinset F).val.map (preimageCard F)

lemma valueDistMultiset_def {V W : Type*} [Fintype V] [DecidableEq W] (F : V → W) :
    valueDistMultiset F = (imageFinset F).val.map (preimageCard F) := by rfl

@[simp, grind =]
lemma card_valueDistMultiset {V W : Type*} [Fintype V] [DecidableEq W] (F : V → W) :
    (valueDistMultiset F).card = (imageFinset F).card := by
  simp [valueDistMultiset]

/-- Membership in `valueDistMultiset` corresponds to image elements with that fiber size. -/
lemma mem_valueDistMultiset {V W : Type*} [Fintype V] [DecidableEq W] (F : V → W) (k : ℕ) :
    k ∈ valueDistMultiset F ↔ ∃ β ∈ imageFinset F, preimageCard F β = k := by
  rw [valueDistMultiset_def, Multiset.mem_map]
  simp only [Finset.mem_val]

/-- Sum of `valueDistMultiset` equals $|V|$. -/
lemma sum_valueDistMultiset {V W : Type*} [Fintype V] [DecidableEq W] (F : V → W) :
    (valueDistMultiset F).sum = Fintype.card V := by
  rw [valueDistMultiset_def, ← Finset.sum_eq_multiset_sum, sum_imageFinset_preimageCard]

/-- Sum of squares over `valueDistMultiset` equals $\sum_{\beta \in \mathrm{im}(F)}
|F^{-1}(\beta)|^2$. -/
lemma sum_sq_valueDistMultiset {V W : Type*} [Fintype V] [DecidableEq W] (F : V → W) :
    ((valueDistMultiset F).map (fun x ↦ x ^ 2)).sum =
      ∑ β ∈ imageFinset F, preimageCard F β ^ 2 := by
  rw [valueDistMultiset_def, Multiset.map_map, Function.comp_def, ← Finset.sum_eq_multiset_sum]

/-- A function $F : V \to W$ between finite types is **balanced** if $|W| \mid |V|$ and every
$\beta \in W$ has preimage cardinality $|F^{-1}(\beta)| = |V| / |W|$. -/
def IsBalanced {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W] (F : V → W) : Prop :=
  Fintype.card W ∣ Fintype.card V ∧ ∀ β : W, preimageCard F β = Fintype.card V / Fintype.card W

lemma isBalanced_def {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W] (F : V → W) :
    IsBalanced F = (Fintype.card W ∣ Fintype.card V ∧
      ∀ β : W, preimageCard F β = Fintype.card V / Fintype.card W) := by rfl

/-- Multiplicative characterization of `IsBalanced`. -/
lemma isBalanced_iff_mul {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W] (F : V → W) :
    IsBalanced F ↔ ∀ β : W, preimageCard F β * Fintype.card W = Fintype.card V := by
  refine ⟨fun ⟨hdvd, h⟩ β ↦ ?_, fun h ↦ ?_⟩
  · rw [h β, Nat.div_mul_cancel hdvd]
  · by_cases hW : Fintype.card W = 0
    · have hEmpty : IsEmpty W := Fintype.card_eq_zero_iff.mp hW
      have hV : Fintype.card V = 0 := by
        by_contra hne
        obtain ⟨v⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hne)
        exact hEmpty.elim (F v)
      exact ⟨by simp [hV], fun β ↦ hEmpty.elim β⟩
    · have hWpos : 0 < Fintype.card W := Nat.pos_of_ne_zero hW
      obtain ⟨β₀⟩ := Fintype.card_pos_iff.mp hWpos
      exact ⟨⟨preimageCard F β₀, by rw [mul_comm, h β₀]⟩,
        fun β ↦ Nat.eq_div_of_mul_eq_left hW (h β)⟩

/-- If $F$ is balanced and $|V| > 0$, then $F$ is surjective. -/
lemma IsBalanced.surjective {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    [Nonempty V] {F : V → W} (hF : IsBalanced F) : Function.Surjective F := by
  rw [surjective_iff_forall_preimageCard_pos]
  intro β
  have hmul := (isBalanced_iff_mul F).mp hF β
  have hpos : 0 < Fintype.card V := Fintype.card_pos
  rw [← hmul] at hpos
  exact Nat.pos_of_mul_pos_right hpos

/-- A function $F : V \to V$ is **$d$-to-$1$** if $d \mid |V| - 1$, $F$ has a unique element
$\beta_0$ with $|F^{-1}(\beta_0)| = 1$, and every other $\beta$ has $|F^{-1}(\beta)| \in \{0, d\}$.
-/
def IsDToOne {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) (F : V → V) : Prop :=
  d ∣ Fintype.card V - 1 ∧
    ∃! β₀ : V, preimageCard F β₀ = 1 ∧
      ∀ β : V, β ≠ β₀ → preimageCard F β = 0 ∨ preimageCard F β = d

lemma isDToOne_def {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ) (F : V → V) :
    IsDToOne d F = (d ∣ Fintype.card V - 1 ∧
      ∃! β₀ : V, preimageCard F β₀ = 1 ∧
        ∀ β : V, β ≠ β₀ → preimageCard F β = 0 ∨ preimageCard F β = d) := by rfl

/-- Image cardinality formula for a $d$-to-$1$ function:
$(|\mathrm{im}(F)| - 1) \cdot d = |V| - 1$. -/
lemma card_imageFinset_sub_one_mul_of_isDToOne {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} {F : V → V} (hF : IsDToOne d F) :
    ((imageFinset F).card - 1) * d = Fintype.card V - 1 := by
  obtain ⟨_, β₀, ⟨h1, hrest⟩, _⟩ := hF
  have hβ₀_mem : β₀ ∈ imageFinset F := (mem_imageFinset_iff_preimageCard_pos F β₀).mpr (by omega)
  have hsum := sum_imageFinset_preimageCard F
  have hsplit := Finset.add_sum_erase (imageFinset F) (preimageCard F) hβ₀_mem
  rw [h1, hsum] at hsplit
  have hother : ∑ β ∈ (imageFinset F).erase β₀, preimageCard F β =
      ((imageFinset F).erase β₀).card * d := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun β hβ ↦ ?_
    have hmem := Finset.mem_erase.mp hβ
    have hpos : 0 < preimageCard F β := (mem_imageFinset_iff_preimageCard_pos F β).mp hmem.2
    rcases hrest β hmem.1 with h0 | hd
    · omega
    · exact hd
  rw [hother, Finset.card_erase_of_mem hβ₀_mem] at hsplit
  omega

/-- Explicit image cardinality formula for a $d$-to-$1$ function ($d \ge 1$):
$|\mathrm{im}(F)| = (|V| - 1) / d + 1 = (|V| + d - 1) / d$. -/
lemma card_imageFinset_eq_of_isDToOne {V : Type*} [Fintype V] [DecidableEq V]
    {d : ℕ} (hd : 1 ≤ d) {F : V → V} (hF : IsDToOne d F) :
    (imageFinset F).card = (Fintype.card V - 1) / d + 1 ∧
      (imageFinset F).card = (Fintype.card V + d - 1) / d := by
  have hmul := card_imageFinset_sub_one_mul_of_isDToOne hF
  obtain ⟨_, β₀, ⟨h1, _⟩, _⟩ := hF
  have hβ₀_mem : β₀ ∈ imageFinset F := (mem_imageFinset_iff_preimageCard_pos F β₀).mpr (by omega)
  have him_pos : 1 ≤ (imageFinset F).card := Finset.card_pos.mpr ⟨β₀, hβ₀_mem⟩
  have hV_pos : 1 ≤ Fintype.card V := by
    obtain ⟨x, hx⟩ := (mem_imageFinset F β₀).mp hβ₀_mem
    exact Fintype.card_pos_iff.mpr ⟨x⟩
  have hdiv1 : (Fintype.card V - 1) / d = (imageFinset F).card - 1 := by
    rw [← hmul, Nat.mul_div_cancel _ (by omega)]
  have hdiv2 : (Fintype.card V + d - 1) / d = (Fintype.card V - 1) / d + 1 := by
    have hadd : Fintype.card V + d - 1 = (Fintype.card V - 1) + d := by omega
    rw [hadd, Nat.add_div_right _ (by omega)]
  exact ⟨by omega, by omega⟩

/-- On any finite field $E$, $x \mapsto x^d$ ($d \ge 1$) is a permutation whenever
$\gcd(d, |E| - 1) = 1$. -/
theorem bijective_pow_of_gcd_eq_one {E : Type*} [Field E] [Fintype E] {d : ℕ} (hd : 1 ≤ d)
    (hgcd : Nat.gcd d (Fintype.card E - 1) = 1) :
    Function.Bijective (fun x : E ↦ x ^ d) := by
  refine Finite.surjective_iff_bijective.mp fun x ↦ ?_
  rw [FiniteField.exists_pow_eq_iff_exists_pow_gcd_eq hd x, Nat.card_eq_fintype_card, hgcd]
  exact ⟨x, pow_one x⟩

/-- On any finite field $E$, $x \mapsto x^d$ ($d \ge 1$) is $\gcd(d, |E| - 1)$-to-$1$ whenever
$\gcd(d, |E| - 1) > 1$. -/
theorem isDToOne_pow_of_one_lt_gcd {E : Type*} [Field E] [Fintype E] [DecidableEq E] {d : ℕ}
    (hd : 1 ≤ d) (hgcd : 1 < Nat.gcd d (Fintype.card E - 1)) :
    IsDToOne (Nat.gcd d (Fintype.card E - 1)) (fun x : E ↦ x ^ d) := by
  set g : ℕ := Nat.gcd d (Fintype.card E - 1)
  have hg1 : 1 ≤ g := by omega
  have hg_dvd : g ∣ Fintype.card E - 1 := Nat.gcd_dvd_right d (Fintype.card E - 1)
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d (Fintype.card E - 1)
  have hpre0 : preimageCard (fun x : E ↦ x ^ d) 0 = 1 := by
    rw [preimageCard_eq_card_filter]
    have hfilt : (Finset.univ.filter (fun x : E ↦ x ^ d = 0)) = {0} := by
      ext x; simp [pow_eq_zero_iff (by omega : d ≠ 0)]
    rw [hfilt, Finset.card_singleton]
  have hcard_one : (Finset.univ.filter (fun v : E ↦ v ^ g = 1)).card = g := by
    have hnat := FiniteField.natCard_pow_fiber_of_exists (F := E) hg1
      (by rwa [Nat.card_eq_fintype_card]) (one_ne_zero (α := E)) ⟨1, one_pow g⟩
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hnat
  have hpow_one_iff : ∀ v : E, v ^ d = 1 ↔ v ^ g = 1 := fun v ↦ by
    by_cases hv : v = 0
    · subst hv; simp [zero_pow (by omega : d ≠ 0), zero_pow (by omega : g ≠ 0)]
    · refine ⟨fun hvd ↦ orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd
        (orderOf_dvd_of_pow_eq_one hvd)
        (orderOf_dvd_of_pow_eq_one (FiniteField.pow_card_sub_one_eq_one v hv))), fun hvg ↦ ?_⟩
      obtain ⟨q, hq⟩ := hg_dvd_d; rw [hq, pow_mul, hvg, one_pow]
  have hrest : ∀ β : E, β ≠ 0 →
      preimageCard (fun x : E ↦ x ^ d) β = 0 ∨ preimageCard (fun x : E ↦ x ^ d) β = g := by
    intro β hβ
    by_cases hex : ∃ u : E, u ^ d = β
    · right
      obtain ⟨u₀, hu₀⟩ := hex
      have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hβ (by rw [← hu₀, h0, zero_pow (by omega : d ≠ 0)])
      rw [preimageCard_eq_card_filter, ← hcard_one]
      refine Finset.card_bij (fun x _ ↦ x * u₀⁻¹) ?_
        (fun _ _ _ _ heq ↦ mul_right_cancel₀ (inv_ne_zero hu₀_ne) heq) ?_
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨Finset.mem_univ _, (hpow_one_iff _).mp ?_⟩
        rw [mul_pow, hx.2, inv_pow, ← hu₀, mul_inv_cancel₀ (pow_ne_zero d hu₀_ne)]
      · intro v hv
        rw [Finset.mem_filter] at hv
        refine ⟨v * u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          mul_inv_cancel_right₀ hu₀_ne v⟩
        rw [mul_pow, (hpow_one_iff v).mpr hv.2, one_mul, hu₀]
    · left
      rw [preimageCard_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun u _ hu ↦ hex ⟨u, hu⟩
  rw [isDToOne_def]
  refine ⟨hg_dvd, 0, ⟨hpre0, hrest⟩, fun β ⟨hβ1, _⟩ ↦ ?_⟩
  by_contra hne; rcases hrest β hne with h0 | hg_eq <;> omega

/-- Remark 5.3(b): if $G : E \to E$ is injective on the image of $x \mapsto x^k$ ($k \ge 1$) and
$d = \gcd(k, |E| - 1) > 1$, then $x \mapsto G(x^k)$ is $d$-to-$1$. -/
theorem isDToOne_comp_pow_of_injOn {E : Type*} [Field E] [Fintype E] [DecidableEq E]
    {k : ℕ} (hk : 1 ≤ k) (hgcd : 1 < Nat.gcd k (Fintype.card E - 1))
    {G : E → E} (hG : Set.InjOn G (Set.range (fun x : E ↦ x ^ k))) :
    IsDToOne (Nat.gcd k (Fintype.card E - 1)) (fun x : E ↦ G (x ^ k)) := by
  let P : E → E := fun x ↦ x ^ k
  set d : ℕ := Nat.gcd k (Fintype.card E - 1)
  have hP := isDToOne_pow_of_one_lt_gcd hk hgcd
  obtain ⟨hdvd, β₀, ⟨hβ₀1, hβ₀rest⟩, _⟩ := (isDToOne_def d P).mp hP
  have hP0 : preimageCard P 0 = 1 := by
    rw [preimageCard_eq_card_filter]
    have hfilt : (Finset.univ.filter (fun x : E ↦ x ^ k = 0)) = {0} := by
      ext x; simp [pow_eq_zero_iff (by omega : k ≠ 0)]
    rw [hfilt, Finset.card_singleton]
  have hβ₀0 : β₀ = 0 := by
    by_contra hne
    rcases hβ₀rest 0 (Ne.symm hne) with h0 | hd_eq <;> omega
  subst hβ₀0
  have h0_mem : (0 : E) ∈ Set.range P := ⟨0, zero_pow (by omega)⟩
  have hpreG0 : preimageCard (fun x : E ↦ G (P x)) (G 0) = 1 := by
    rw [preimageCard_eq_card_filter, ← hP0, preimageCard_eq_card_filter]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ hG ⟨x, rfl⟩ h0_mem hx, fun hx ↦ hx ▸ rfl⟩
  have hrestG : ∀ β : E, β ≠ G 0 →
      preimageCard (fun x : E ↦ G (P x)) β = 0 ∨
        preimageCard (fun x : E ↦ G (P x)) β = d := fun β hβ ↦ by
    by_cases hex : ∃ x₀ : E, G (P x₀) = β
    · obtain ⟨x₀, rfl⟩ := hex
      have hPx₀ : P x₀ ≠ 0 := fun h0 ↦ hβ (congrArg G h0)
      have hfib : preimageCard (fun x : E ↦ G (P x)) (G (P x₀)) = preimageCard P (P x₀) := by
        rw [preimageCard_eq_card_filter, preimageCard_eq_card_filter]
        congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hx ↦ hG ⟨x, rfl⟩ ⟨x₀, rfl⟩ hx, fun hx ↦ congrArg G hx⟩
      rw [hfib]
      exact hβ₀rest (P x₀) hPx₀
    · left
      rw [preimageCard_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun x _ hx ↦ hex ⟨x, hx⟩
  rw [isDToOne_def]
  refine ⟨hdvd, G 0, ⟨hpreG0, hrestG⟩, fun β ⟨hβ1, _⟩ ↦ ?_⟩
  change preimageCard (fun x ↦ G (P x)) β = 1 at hβ1
  by_contra hne
  rcases hrestG β hne with h0 | hd_eq <;> omega

/-- A map $A : V \to W$ between $\mathbb{F}_p$-vector spaces is **affine** if $A(x) = L(x) + c$
for some $\mathbb{F}_p$-linear map $L$ and constant $c \in W$. -/
def IsAffine (p : ℕ) {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module (ZMod p) V]
    [Module (ZMod p) W] (A : V → W) : Prop :=
  ∃ (L : V →ₗ[ZMod p] W) (c : W), ∀ x : V, A x = L x + c

@[simp, grind =]
lemma isAffine_iff (p : ℕ) {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module (ZMod p) V]
    [Module (ZMod p) W] (A : V → W) :
    IsAffine p A ↔ ∃ (L : V →ₗ[ZMod p] W) (c : W), ∀ x : V, A x = L x + c := by rfl

/-- A map $F : V \to W$ is **quadratic** if $x \mapsto F(x + a) - F(x)$ is affine for all $a$. -/
def IsQuadratic (p : ℕ) {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module (ZMod p) V]
    [Module (ZMod p) W] (F : V → W) : Prop :=
  ∀ a : V, IsAffine p (fun x ↦ F (x + a) - F x)

@[simp, grind =]
lemma isQuadratic_iff (p : ℕ) {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module (ZMod p) V]
    [Module (ZMod p) W] (F : V → W) :
    IsQuadratic p F ↔ ∀ a : V, IsAffine p (fun x ↦ F (x + a) - F x) := by rfl

/-- Number of solutions $x \in V$ to $F(x + a) - F(x) = b$. -/
def diffCount {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [DecidableEq W]
    (F : V → W) (a : V) (b : W) : ℕ :=
  (Finset.univ.filter (fun x : V ↦ F (x + a) - F x = b)).card

lemma diffCount_def {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [DecidableEq W]
    (F : V → W) (a : V) (b : W) :
    diffCount F a b = (Finset.univ.filter (fun x : V ↦ F (x + a) - F x = b)).card := by rfl

/-- `diffCount F a b` equals the preimage cardinality of $b$ under the difference map
$x \mapsto F(x + a) - F(x)$. -/
lemma diffCount_eq_preimageCard {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V]
    [DecidableEq W] (F : V → W) (a : V) (b : W) :
    diffCount F a b = preimageCard (fun x ↦ F (x + a) - F x) b := by rfl

/-- Sum of `diffCount F a b` over all $b \in W$ equals $|V|$. -/
lemma sum_diffCount {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [Fintype W]
    [DecidableEq W] (F : V → W) (a : V) : (∑ b : W, diffCount F a b) = Fintype.card V :=
  sum_preimageCard (fun x : V ↦ F (x + a) - F x)

/-- For an affine map $A : V \to W$, the differential equation $A(x + a) - A(x) = b$ has either
$0$ or $|V|$ solutions for every $a \in V$ and $b \in W$. -/
lemma IsAffine.diffCount_eq_zero_or_card {p : ℕ} {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod p) V] [Module (ZMod p) W] [Fintype V] [DecidableEq W]
    {A : V → W} (hA : IsAffine p A) (a : V) (b : W) :
    diffCount A a b = 0 ∨ diffCount A a b = Fintype.card V := by
  obtain ⟨L, c, hL⟩ := hA
  have hconst : ∀ x : V, A (x + a) - A x = L a := fun x ↦ by
    rw [hL (x + a), hL x, map_add]
    abel
  rw [diffCount_def]
  by_cases h : L a = b
  · right
    have hfilt : Finset.univ.filter (fun x : V ↦ A (x + a) - A x = b) = Finset.univ := by
      ext x
      simp [hconst x, h]
    rw [hfilt, Finset.card_univ]
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    rw [hconst x]
    exact h

/-- Differential uniformity $\delta(F) := \max_{a \ne 0, b} |\{x \mid F(x + a) - F(x) = b\}|$. -/
def diffUniformity {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (F : V → W) : ℕ :=
  ((Finset.univ.erase (0 : V)) ×ˢ (Finset.univ : Finset W)).sup (fun ab ↦ diffCount F ab.1 ab.2)

lemma diffUniformity_def {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (F : V → W) :
    diffUniformity F =
      ((Finset.univ.erase (0 : V)) ×ˢ (Finset.univ : Finset W)).sup
        (fun ab ↦ diffCount F ab.1 ab.2) := by rfl

/-- Pointwise bound: for any $a \ne 0$ and $b$, `diffCount F a b ≤ diffUniformity F`. -/
lemma diffCount_le_diffUniformity {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] (F : V → W)
    {a : V} (ha : a ≠ 0) (b : W) : diffCount F a b ≤ diffUniformity F := by
  rw [diffUniformity_def]
  exact Finset.le_sup (s := (Finset.univ.erase (0 : V)) ×ˢ (Finset.univ : Finset W))
    (f := fun ab : V × W ↦ diffCount F ab.1 ab.2) (b := (a, b))
    (Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩, Finset.mem_univ b⟩)

/-- Upper bound equivalence for `diffUniformity`. -/
lemma diffUniformity_le_iff {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V]
    [Fintype W] [DecidableEq V] [DecidableEq W] (F : V → W) (δ : ℕ) :
    diffUniformity F ≤ δ ↔ ∀ a : V, a ≠ 0 → ∀ b : W, diffCount F a b ≤ δ := by
  rw [diffUniformity_def, Finset.sup_le_iff]
  constructor
  · intro h a ha b
    exact h (a, b) (Finset.mem_product.mpr
      ⟨Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩, Finset.mem_univ b⟩)
  · rintro h ⟨a, b⟩ hab
    rw [Finset.mem_product, Finset.mem_erase] at hab
    exact h a hab.1.1 b

/-- Attainment of `diffUniformity` when $V$ is nontrivial. -/
lemma exists_diffCount_eq_diffUniformity {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Nontrivial V] (F : V → W) :
    ∃ a : V, a ≠ 0 ∧ ∃ b : W, diffCount F a b = diffUniformity F := by
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : V)
  have hne : ((Finset.univ.erase (0 : V)) ×ˢ (Finset.univ : Finset W)).Nonempty :=
    ⟨(a₀, F a₀), Finset.mem_product.mpr
      ⟨Finset.mem_erase.mpr ⟨ha₀, Finset.mem_univ a₀⟩, Finset.mem_univ (F a₀)⟩⟩
  obtain ⟨⟨a, b⟩, hab, hsup⟩ := Finset.exists_mem_eq_sup _ hne (fun ab ↦ diffCount F ab.1 ab.2)
  rw [Finset.mem_product, Finset.mem_erase] at hab
  exact ⟨a, hab.1.1, b, hsup.symm⟩

/-- For nontrivial $V$, `1 ≤ diffUniformity F`. -/
lemma one_le_diffUniformity {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V]
    [Fintype W] [DecidableEq V] [DecidableEq W] [Nontrivial V] (F : V → W) :
    1 ≤ diffUniformity F := by
  obtain ⟨a, ha⟩ := exists_ne (0 : V)
  calc
    1 ≤ diffCount F a (F a - F 0) :=
      Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simp⟩⟩
    _ ≤ diffUniformity F := diffCount_le_diffUniformity F ha (F a - F 0)

/-- $F$ is **differentially at most two-valued** (with nonzero value $v$) if
`diffCount F a b ∈ {0, v}` for all $a \ne 0$ and $b$. -/
def IsDifferentialAtMostTwoValued {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V]
    [DecidableEq W] (v : ℕ) (F : V → W) : Prop :=
  ∀ a : V, a ≠ 0 → ∀ b : W, diffCount F a b = 0 ∨ diffCount F a b = v

@[simp, grind =]
lemma isDifferentialAtMostTwoValued_iff {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V]
    [DecidableEq W] (v : ℕ) (F : V → W) :
    IsDifferentialAtMostTwoValued v F ↔
      ∀ a : V, a ≠ 0 → ∀ b : W, diffCount F a b = 0 ∨ diffCount F a b = v := by rfl

/-- $F : V \to W$ is **planar** (perfect nonlinear) if $|W| \mid |V|$ and
`diffCount F a b = |V| / |W|` for all $a \ne 0$ and $b \in W$. -/
def IsPlanar {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [Fintype W]
    [DecidableEq W] (F : V → W) : Prop :=
  Fintype.card W ∣ Fintype.card V ∧
    ∀ a : V, a ≠ 0 → ∀ b : W, diffCount F a b = Fintype.card V / Fintype.card W

@[simp, grind =]
lemma isPlanar_iff {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [Fintype W]
    [DecidableEq W] (F : V → W) :
    IsPlanar F ↔ Fintype.card W ∣ Fintype.card V ∧
      ∀ a : V, a ≠ 0 → ∀ b : W, diffCount F a b = Fintype.card V / Fintype.card W := by rfl

/-- When $V$ is nontrivial, `IsPlanar F` iff every nonzero difference is balanced. -/
lemma isPlanar_iff_isBalanced_diff {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V]
    [Fintype W] [DecidableEq W] [Nontrivial V] (F : V → W) :
    IsPlanar F ↔ ∀ a : V, a ≠ 0 → IsBalanced (fun x ↦ F (x + a) - F x) := by
  obtain ⟨a₀, ha₀⟩ := exists_ne (0 : V)
  exact ⟨fun ⟨hdvd, h⟩ a ha ↦ ⟨hdvd, fun b ↦ h a ha b⟩,
    fun h ↦ ⟨(h a₀ ha₀).1, fun a ha b ↦ (h a ha).2 b⟩⟩

/-- When $V$ is nontrivial and $|V| = |W|$, `IsPlanar F` iff `diffUniformity F = 1`. -/
lemma isPlanar_iff_diffUniformity_eq_one {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] [Nontrivial V]
    (hcard : Fintype.card V = Fintype.card W) (F : V → W) :
    IsPlanar F ↔ diffUniformity F = 1 := by
  have hpos : 0 < Fintype.card W := by rw [← hcard]; exact Fintype.card_pos
  have hdiv : Fintype.card V / Fintype.card W = 1 := by rw [hcard, Nat.div_self hpos]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hδ ↦ ⟨hcard ▸ dvd_refl _, fun a ha b ↦ ?_⟩⟩
  · refine le_antisymm ?_ (one_le_diffUniformity F)
    rw [diffUniformity_le_iff]
    intro a ha b
    rw [h a ha b, hdiv]
  · rw [hdiv]
    by_contra hne
    have hle : diffCount F a b ≤ 1 := hδ ▸ diffCount_le_diffUniformity F ha b
    have h0 : diffCount F a b = 0 := by omega
    have hsum := sum_diffCount F a
    have hlt : ∑ c : W, diffCount F a c < Fintype.card W := by
      have h1 : ∀ c ∈ Finset.univ.erase b, diffCount F a c ≤ 1 := fun c _ ↦
        hδ ▸ diffCount_le_diffUniformity F ha c
      have hsplit := Finset.add_sum_erase Finset.univ (fun c ↦ diffCount F a c) (Finset.mem_univ b)
      rw [h0, zero_add] at hsplit
      rw [← hsplit]
      calc
        ∑ c ∈ Finset.univ.erase b, diffCount F a c ≤
            ∑ _c ∈ Finset.univ.erase b, 1 := Finset.sum_le_sum h1
        _ = (Finset.univ.erase b).card := by simp
        _ < Fintype.card W := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]
          exact Nat.sub_lt hpos zero_lt_one
    omega

/-- $F : V \to W$ is **almost perfect nonlinear** (**APN**) if `diffUniformity F ≤ 2`. -/
def IsAPN {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (F : V → W) : Prop :=
  diffUniformity F ≤ 2

@[simp, grind =]
lemma isAPN_iff {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (F : V → W) :
    IsAPN F ↔ ∀ a : V, a ≠ 0 → ∀ b : W, diffCount F a b ≤ 2 :=
  diffUniformity_le_iff F 2

/-- In characteristic $2$, solutions to $F(x + a) - F(x) = b$ come in pairs $\{x, x + a\}$, so
`diffCount F a b` is always even. -/
lemma diffCount_even_of_char_two {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 2) V] [Module (ZMod 2) W] [Fintype V] [DecidableEq W] (F : V → W)
    {a : V} (ha : a ≠ 0) (b : W) : Even (diffCount F a b) := by
  classical
  let s := Finset.univ.filter (fun x : V ↦ F (x + a) - F x = b)
  have htwoV : ∀ x : V, x + x = 0 := fun x ↦ by
    have := two_smul (ZMod 2) x
    rw [show (2 : ZMod 2) = 0 from rfl, zero_smul] at this
    exact this.symm
  have htwoW : ∀ y : W, y + y = 0 := fun y ↦ by
    have := two_smul (ZMod 2) y
    rw [show (2 : ZMod 2) = 0 from rfl, zero_smul] at this
    exact this.symm
  have hnegW : ∀ y : W, -y = y := fun y ↦ neg_eq_iff_add_eq_zero.mpr (htwoW y)
  have hsubW : ∀ y z : W, y - z = z - y := fun y z ↦ by
    rw [sub_eq_add_neg, sub_eq_add_neg, hnegW, hnegW, add_comm]
  have hmem : ∀ x, x ∈ s ↔ x + a ∈ s := fun x ↦ by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [add_assoc, htwoV a, add_zero, hsubW (F x) (F (x + a))]
  change Even s.card
  suffices hgen : ∀ (t : Finset V), (∀ x, x ∈ t → x + a ∈ t) → Even t.card from
    hgen s (fun x hx ↦ (hmem x).mp hx)
  intro t
  induction hN : t.card using Nat.strong_induction_on generalizing t with
  | _ N ih =>
    intro ht
    rcases t.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact ⟨0, by simp [← hN]⟩
    · have hxa : x + a ∈ t := ht x hx
      have hne : x + a ≠ x := fun h ↦ ha (by simpa using h)
      let t' := (t.erase (x + a)).erase x
      have ht'_card : t'.card + 2 = t.card := by
        have hx' : x ∈ t.erase (x + a) := Finset.mem_erase.mpr ⟨hne.symm, hx⟩
        rw [Finset.card_erase_of_mem hx', Finset.card_erase_of_mem hxa]
        have hpos : 2 ≤ t.card := by
          have : ({x, x + a} : Finset V) ⊆ t := fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption
          exact (Finset.card_pair hne.symm) ▸ Finset.card_le_card this
        omega
      have ht'_inv : ∀ y, y ∈ t' → y + a ∈ t' := fun y hy ↦ by
        simp only [t', Finset.mem_erase] at hy ⊢
        refine ⟨fun hyx ↦ hy.2.1 ?_, fun hyxa ↦ hy.1 (add_right_cancel (by rw [hyxa])), ht y hy.2.2⟩
        have hadd := congrArg (· + a) hyx
        rwa [add_assoc, htwoV a, add_zero] at hadd
      obtain ⟨k, hk⟩ := ih t'.card (by omega) t' rfl ht'_inv
      rw [← hN, ← ht'_card]
      exact ⟨k + 1, by omega⟩

/-- For an APN function over $\mathbb{F}_2$, `diffCount F a b ∈ {0, 2}` for all $a \ne 0, b$. -/
lemma isDifferentialAtMostTwoValued_of_isAPN {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod 2) V] [Module (ZMod 2) W] [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] {F : V → W} (hF : IsAPN F) : IsDifferentialAtMostTwoValued 2 F := by
  intro a ha b
  have hle : diffCount F a b ≤ 2 := (isAPN_iff F).mp hF a ha b
  obtain ⟨k, hk⟩ := diffCount_even_of_char_two F ha b
  omega

end ValueDistributionAndDifferential

/-! ### Equivalence and Shift Transport for Preimages and Differentials -/

section Transport

/-- Transport of `imageFinset` cardinality under post-composition with an equivalence. -/
lemma card_imageFinset_comp_equiv {V W W' : Type*} [Fintype V] [DecidableEq W] [DecidableEq W']
    (F : V → W) (e : W ≃ W') : (imageFinset (e ∘ F)).card = (imageFinset F).card := by
  rw [imageFinset_def, imageFinset_def, ← Finset.image_image,
    Finset.card_image_of_injective _ e.injective]

/-- Transport of `imageFinset` cardinality under pre-composition with an equivalence. -/
lemma card_imageFinset_precomp_equiv {V V' W : Type*} [Fintype V] [Fintype V'] [DecidableEq W]
    (F : V → W) (e : V' ≃ V) : (imageFinset (F ∘ e)).card = (imageFinset F).card := by
  congr 1; ext y
  simp only [mem_imageFinset, Function.comp_apply]
  exact ⟨fun ⟨x', hx'⟩ ↦ ⟨e x', hx'⟩, fun ⟨x, hx⟩ ↦ ⟨e.symm x, by simpa using hx⟩⟩

/-- Transport of `preimageCard` under domain and codomain equivalences. -/
lemma preimageCard_equiv {V V' W W' : Type*} [Fintype V] [Fintype V']
    [DecidableEq W] [DecidableEq W'] (F : V → W) (eV : V' ≃ V) (eW : W ≃ W') (β : W') :
    preimageCard (fun x' ↦ eW (F (eV x'))) β = preimageCard F (eW.symm β) := by
  simp only [preimageCard, preimageFinset]
  refine Finset.card_bij (fun x' _ ↦ eV x') ?_ (fun _ _ _ _ h ↦ eV.injective h) ?_
  · intro x' hx'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx' ⊢
    exact eW.eq_symm_apply.mpr hx'
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨eV.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hx]⟩,
      eV.apply_symm_apply x⟩

/-- Transport of `preimageCard` under constant codomain shift $x \mapsto F(x) + c$. -/
lemma preimageCard_add_const {V W : Type*} [AddCommGroup W] [Fintype V] [DecidableEq W]
    (F : V → W) (c β : W) : preimageCard (fun x ↦ F x + c) β = preimageCard F (β - c) := by
  simp only [preimageCard, preimageFinset]; congr 1; ext x; simp [eq_sub_iff_add_eq]

/-- Transport of `preimageCard` under domain shift $x \mapsto F(x + u)$. -/
lemma preimageCard_comp_add {V W : Type*} [AddCommGroup V] [Fintype V] [DecidableEq W]
    (F : V → W) (u : V) (β : W) : preimageCard (fun x ↦ F (x + u)) β = preimageCard F β :=
  preimageCard_equiv F (Equiv.addRight u) (Equiv.refl W) β

/-- Transport of `imageFinset` cardinality under constant codomain shift $x \mapsto F(x) + c$. -/
lemma card_imageFinset_add_const {V W : Type*} [AddCommGroup W] [Fintype V] [DecidableEq W]
    (F : V → W) (c : W) : (imageFinset (fun x ↦ F x + c)).card = (imageFinset F).card :=
  card_imageFinset_comp_equiv F (Equiv.addRight c)

/-- Transport of `imageFinset` cardinality under domain shift $x \mapsto F(x + u)$. -/
lemma card_imageFinset_comp_add {V W : Type*} [AddCommGroup V] [Fintype V] [DecidableEq W]
    (F : V → W) (u : V) : (imageFinset (fun x ↦ F (x + u))).card = (imageFinset F).card :=
  card_imageFinset_precomp_equiv F (Equiv.addRight u)

/-- Invariance of `valueDistMultiset` under constant codomain shift. -/
lemma valueDistMultiset_add_const {V W : Type*} [AddCommGroup W] [Fintype V] [DecidableEq W]
    (F : V → W) (c : W) : valueDistMultiset (fun x ↦ F x + c) = valueDistMultiset F := by
  have him : imageFinset (fun x ↦ F x + c) =
      (imageFinset F).map (Equiv.addRight c).toEmbedding := by
    ext y
    simp only [mem_imageFinset, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_addRight]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨F x, ⟨x, rfl⟩, hx⟩, fun ⟨_, ⟨x, rfl⟩, hx⟩ ↦ ⟨x, hx⟩⟩
  rw [valueDistMultiset_def, valueDistMultiset_def, him, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun β _ ↦ ?_
  simp [preimageCard_add_const]

/-- Invariance of `valueDistMultiset` under domain shift. -/
lemma valueDistMultiset_comp_add {V W : Type*} [AddCommGroup V] [Fintype V] [DecidableEq W]
    (F : V → W) (u : V) : valueDistMultiset (fun x ↦ F (x + u)) = valueDistMultiset F := by
  have him : imageFinset (fun x ↦ F (x + u)) = imageFinset F := by
    ext y
    simp only [mem_imageFinset]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x + u, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x - u, by simpa using hx⟩⟩
  rw [valueDistMultiset_def, valueDistMultiset_def, him]
  exact Multiset.map_congr rfl fun β _ ↦ preimageCard_comp_add F u β

/-- Transport of `IsDToOne` under domain and codomain shifts. -/
lemma isDToOne_shift {V : Type*} [AddCommGroup V] [Fintype V] [DecidableEq V]
    {d : ℕ} {F : V → V} (u c : V) (hF : IsDToOne d F) :
    IsDToOne d (fun x ↦ F (x + u) + c) := by
  obtain ⟨hdvd, β₀, ⟨h1, hrest⟩, huniq⟩ := hF
  refine ⟨hdvd, β₀ + c, ⟨?_, ?_⟩, ?_⟩
  · rw [preimageCard_add_const, preimageCard_comp_add, add_sub_cancel_right]; exact h1
  · intro β hβ
    rw [preimageCard_add_const, preimageCard_comp_add]
    exact hrest (β - c) (fun h ↦ hβ (eq_add_of_sub_eq h))
  · intro β ⟨hβ1, hβrest⟩
    rw [preimageCard_add_const, preimageCard_comp_add] at hβ1
    have heq := huniq (β - c) ⟨hβ1, fun α hα ↦ by
      have := hβrest (α + c) (fun h ↦ hα (by
        have := congrArg (· - c) h; simpa using this))
      rwa [preimageCard_add_const, preimageCard_comp_add, add_sub_cancel_right] at this⟩
    exact eq_add_of_sub_eq heq

/-- Transport of `diffCount` under linear equivalences and constant codomain shift. -/
lemma diffCount_linearEquiv {p : ℕ} {V V' W W' : Type*} [AddCommGroup V] [AddCommGroup V']
    [AddCommGroup W] [AddCommGroup W'] [Module (ZMod p) V] [Module (ZMod p) V']
    [Module (ZMod p) W] [Module (ZMod p) W'] [Fintype V] [Fintype V']
    [DecidableEq W] [DecidableEq W']
    (F : V → W) (eV : V' ≃ₗ[ZMod p] V) (eW : W ≃ₗ[ZMod p] W') (c : W') (a : V') (b : W') :
    diffCount (fun x' ↦ eW (F (eV x')) + c) a b = diffCount F (eV a) (eW.symm b) := by
  simp only [diffCount_def]
  refine Finset.card_bij (fun x' _ ↦ eV x') ?_ (fun _ _ _ _ h ↦ eV.injective h) ?_
  · intro x' hx'; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx' ⊢
    rw [eV.map_add, add_sub_add_right_eq_sub, ← map_sub eW] at hx'
    exact eW.eq_symm_apply.mpr hx'
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    refine ⟨eV.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [map_add, ← map_sub, hx]⟩,
      eV.apply_symm_apply x⟩

/-- Transport of `diffUniformity` under linear equivalences and constant codomain shift. -/
lemma diffUniformity_linearEquiv {p : ℕ} {V V' W W' : Type*} [AddCommGroup V] [AddCommGroup V']
    [AddCommGroup W] [AddCommGroup W'] [Module (ZMod p) V] [Module (ZMod p) V']
    [Module (ZMod p) W] [Module (ZMod p) W'] [Fintype V] [Fintype V'] [Fintype W] [Fintype W']
    [DecidableEq V] [DecidableEq V'] [DecidableEq W] [DecidableEq W']
    (F : V → W) (eV : V' ≃ₗ[ZMod p] V) (eW : W ≃ₗ[ZMod p] W') (c : W') :
    diffUniformity (fun x' ↦ eW (F (eV x')) + c) = diffUniformity F := by
  refine le_antisymm ?_ ?_
  · rw [diffUniformity_le_iff]; intro a ha b; rw [diffCount_linearEquiv]
    exact diffCount_le_diffUniformity F (fun h ↦ ha (eV.injective (by simpa using h))) _
  · rw [diffUniformity_le_iff]; intro a ha b
    have h := diffCount_le_diffUniformity (fun x' ↦ eW (F (eV x')) + c)
      (a := eV.symm a) (fun h0 ↦ ha (eV.symm.injective (by simpa using h0))) (eW b)
    simpa [diffCount_linearEquiv] using h

end Transport

end Papers.arxiv_2410_00611
