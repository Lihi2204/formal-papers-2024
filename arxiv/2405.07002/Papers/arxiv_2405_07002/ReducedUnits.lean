module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Kreuzer, Florian Walsh, "Computing
   the unit group of a commutative finite $\mathbb{Z}$-algebra", arXiv:2405.07002,
   https://arxiv.org/abs/2405.07002v3, DOI: https://doi.org/10.46298/jgcc.2024.16.1.13875.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Idempotents
public import Papers.arxiv_2405_07002.IntegralOrders
public import Papers.arxiv_2405_07002.NilradicalUnits
public import Papers.arxiv_2405_07002.OrderDecomp
public import TauCeti.RingTheory.Idempotents.Corner.Basic

import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import TauCeti.GroupTheory.Finiteness

/-!
# Reduced Algebras and Samuel's Unit-Group Finiteness Theorem (`arXiv:2405.07002`)

Formalizes the decomposition of arbitrary reduced finite $\mathbb{Z}$-algebras into a torsion-free
component and finite fields (`\label{lemma:reduction_to_torsion_free}`), correctness of Algorithm
`\label{alg:units_reduced}`, finite generation of unit groups of reduced finite
$\mathbb{Z}$-algebras, and Samuel's theorem `Group.FG Rˣ` for every commutative finite
$\mathbb{Z}$-algebra `R` from Sections 4–5 of Martin Kreuzer and Florian Walsh, *Computing the
unit group of a commutative finite $\mathbb{Z}$-algebra* (`arXiv:2405.07002`).

## Main declarations

* `Papers.«arxiv-2405.07002».minimalPrimes_finite_of_module_finite_int`,
  `Papers.«arxiv-2405.07002».nonMaxMinimalPrimes`,
  `Papers.«arxiv-2405.07002».maxMinimalPrimes`,
  `Papers.«arxiv-2405.07002».torsionFreeComponentIdeal`,
  `Papers.«arxiv-2405.07002».reduced_finite_int_algebra_decomp`,
  `Papers.«arxiv-2405.07002».reduced_poly_quotient_decomp`: repaired decomposition of reduced
  finite $\mathbb{Z}$-algebras (`\label{lemma:reduction_to_torsion_free}`).
* `Papers.«arxiv-2405.07002».units_reduced_algorithm_correct`,
  `Papers.«arxiv-2405.07002».reduced_finite_int_algebra_units_fg`,
  `Papers.«arxiv-2405.07002».finite_int_algebra_units_fg`: correctness of Algorithm
  `\label{alg:units_reduced}`, finite generation for reduced finite $\mathbb{Z}$-algebras, and
  Samuel's theorem `Group.FG Rˣ` for arbitrary commutative finite $\mathbb{Z}$-algebras.

## Source correspondence

* `unit_group_paper.tex`, Section 4 (`arXiv:2405.07002`):
  * Lemma (`\label{lemma:reduction_to_torsion_free}`, lines 888–902):
    `minimalPrimes_finite_of_module_finite_int`, `nonMaxMinimalPrimes`, `maxMinimalPrimes`,
    `torsionFreeComponentIdeal`, `reduced_finite_int_algebra_decomp`,
    `reduced_poly_quotient_decomp`.
  * Algorithm (`\label{alg:units_reduced}`, lines 908–943):
    `units_reduced_algorithm_correct`, `reduced_finite_int_algebra_units_fg`.
  * Introduction / Section 5 (Samuel's finite-generation theorem for commutative finite
    $\mathbb{Z}$-algebras): `finite_int_algebra_units_fg`.

## Formalization notes

* In `\label{lemma:reduction_to_torsion_free}` (lines 888–893), the statement refers to "the
  maximal ideals of $R$" rather than "the maximal minimal prime ideals of $R$". For example, when
  $R = \mathbb{Z}$, $J = (0)$ is contained in every maximal ideal $(p)$ so the decomposition holds
  only over the minimal primes that are maximal, as formalized in
  `reduced_finite_int_algebra_decomp` and `reduced_poly_quotient_decomp`.
-/

public section

namespace Papers.arxiv_2405_07002

open MvPolynomial
open scoped TensorProduct

/-! ### Repaired Lemma `\label{lemma:reduction_to_torsion_free}` & `alg:units_reduced` -/

section ReductionToTorsionFree

/-- A finite `ℤ`-algebra has only finitely many minimal prime ideals. -/
theorem minimalPrimes_finite_of_module_finite_int (R : Type*) [CommRing R] [Module.Finite ℤ R] :
    (minimalPrimes R).Finite := by
  have : IsNoetherian ℤ R := isNoetherian_of_isNoetherianRing_of_finite ℤ R
  have : IsNoetherianRing R := isNoetherian_of_tower ℤ inferInstance
  exact minimalPrimes.finite_of_isNoetherianRing R

/-- The non-maximal minimal prime ideals of a commutative ring `R`. -/
def nonMaxMinimalPrimes (R : Type*) [CommRing R] : Set (Ideal R) :=
  {p ∈ minimalPrimes R | ¬ p.IsMaximal}

@[simp]
theorem mem_nonMaxMinimalPrimes_iff {R : Type*} [CommRing R] {p : Ideal R} :
    p ∈ nonMaxMinimalPrimes R ↔ p ∈ minimalPrimes R ∧ ¬ p.IsMaximal :=
  Iff.rfl

/-- The maximal minimal prime ideals of a commutative ring `R`. -/
def maxMinimalPrimes (R : Type*) [CommRing R] : Set (Ideal R) :=
  {p ∈ minimalPrimes R | p.IsMaximal}

@[simp]
theorem mem_maxMinimalPrimes_iff {R : Type*} [CommRing R] {p : Ideal R} :
    p ∈ maxMinimalPrimes R ↔ p ∈ minimalPrimes R ∧ p.IsMaximal :=
  Iff.rfl

/-- The ideal `J = ⋂ {p ∈ minimalPrimes R | ¬ p.IsMaximal}` defining the torsion-free component
of a reduced finite `ℤ`-algebra (`\label{lemma:reduction_to_torsion_free}`). -/
def torsionFreeComponentIdeal (R : Type*) [CommRing R] : Ideal R :=
  ⨅ p ∈ nonMaxMinimalPrimes R, p

/-- Definitional unfolding of `torsionFreeComponentIdeal`. -/
theorem torsionFreeComponentIdeal_def (R : Type*) [CommRing R] :
    torsionFreeComponentIdeal R = ⨅ p ∈ nonMaxMinimalPrimes R, p := by
  rfl

private lemma prime_ideal_int_exists_nat_prime' {q : Ideal ℤ} [q.IsPrime] (hq : q ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ q = Ideal.span {(p : ℤ)} := by
  let d : ℤ := Submodule.IsPrincipal.generator q
  have hq_span : q = Ideal.span {d} := (Submodule.IsPrincipal.span_singleton_generator q).symm
  have hd0 : d ≠ 0 := by
    intro h0; apply hq; rw [hq_span, h0, Ideal.span_singleton_eq_bot]
  have hd_prime : Prime d := by
    have hp : (Ideal.span {d} : Ideal ℤ).IsPrime := hq_span ▸ inferInstance
    exact (Ideal.span_singleton_prime hd0).mp hp
  refine ⟨d.natAbs, Int.prime_iff_natAbs_prime.mp hd_prime, ?_⟩
  rw [hq_span]
  exact Ideal.span_singleton_eq_span_singleton.mpr (Int.associated_natAbs d)

/-- Repaired Lemma `\label{lemma:reduction_to_torsion_free}`: any reduced finite `ℤ`-algebra `R`
decomposes as `R ≃+* (R ⧸ J) × ∏_{m ∈ maxMinimalPrimes R} (R ⧸ m)`, where `R ⧸ J` is reduced and
torsion-free and each `R ⧸ m` is a finite field with cyclic unit group. -/
theorem reduced_finite_int_algebra_decomp (R : Type*) [CommRing R] [IsReduced R]
    [Module.Finite ℤ R] :
    (IsReduced (R ⧸ torsionFreeComponentIdeal R) ∧
      Module.IsTorsionFree ℤ (R ⧸ torsionFreeComponentIdeal R)) ∧
    ((∀ m ∈ maxMinimalPrimes R, IsCoprime (torsionFreeComponentIdeal R) m) ∧
      (maxMinimalPrimes R).Pairwise IsCoprime) ∧
    (∀ m ∈ maxMinimalPrimes R,
      Finite (R ⧸ m) ∧ IsField (R ⧸ m) ∧ IsCyclic (R ⧸ m)ˣ) ∧
    Nonempty (R ≃+* (R ⧸ torsionFreeComponentIdeal R) ×
      ∀ m : maxMinimalPrimes R, R ⧸ m.1) := by
  classical
  let J := torsionFreeComponentIdeal R
  have hfin_min : (minimalPrimes R).Finite := minimalPrimes_finite_of_module_finite_int R
  have hfin_nonMax : (nonMaxMinimalPrimes R).Finite := hfin_min.subset fun _ h ↦ h.1
  have hfin_max : (maxMinimalPrimes R).Finite := hfin_min.subset fun _ h ↦ h.1
  have hRedJ : IsReduced (R ⧸ J) := by
    refine ⟨fun x ⟨k, hxk⟩ ↦ ?_⟩
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hxk
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change r ∈ ⨅ p ∈ nonMaxMinimalPrimes R, p
    rw [Ideal.mem_iInf]
    intro p
    rw [Ideal.mem_iInf]
    intro hp
    exact hp.1.isPrime.mem_of_pow_mem k (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hxk p) hp)
  have hTFJ : Module.IsTorsionFree ℤ (R ⧸ J) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun {d x} hdx ↦ ?_
    by_cases hd : d = 0
    · exact Or.inl hd
    · right
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hmem : (d : R) * r ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_intCast, ← zsmul_eq_mul]
        exact hdx
      rw [Ideal.Quotient.eq_zero_iff_mem]
      change r ∈ ⨅ p ∈ nonMaxMinimalPrimes R, p
      rw [Ideal.mem_iInf]
      intro p
      rw [Ideal.mem_iInf]
      intro hp
      have : p.IsPrime := hp.1.isPrime
      have hbot : p.comap (Int.castRingHom R) = ⊥ := by
        by_contra hne
        exact hp.2 ((prime_isMaximal_iff_comap_int_ne_bot p).mpr hne)
      have hd_notMem : (d : R) ∉ p := by
        intro hc
        have : d ∈ p.comap (Int.castRingHom R) := hc
        rw [hbot, Ideal.mem_bot] at this
        exact hd this
      exact (hp.1.isPrime.mem_or_mem (Ideal.mem_iInf.mp (Ideal.mem_iInf.mp hmem p) hp)).resolve_left
        hd_notMem
  have hcop_Jm : ∀ m ∈ maxMinimalPrimes R, IsCoprime J m := by
    intro m hm
    have hnotle : ¬ J ≤ m := by
      intro hle
      let S := hfin_nonMax.toFinset
      have hJ_eq : S.inf id = J := by
        rw [Finset.inf_eq_iInf]
        ext x
        simp [J, torsionFreeComponentIdeal, S]
      obtain ⟨p, hpS, hpm⟩ := hm.2.isPrime.inf_le'.mp (hJ_eq.symm ▸ hle)
      have hp : p ∈ nonMaxMinimalPrimes R := hfin_nonMax.mem_toFinset.mp hpS
      have hpm' : p ≤ m := hpm
      have hmp' : m ≤ p := hm.1.2 ⟨hp.1.isPrime, bot_le⟩ hpm'
      have heq : p = m := le_antisymm hpm' hmp'
      exact hp.2 (heq ▸ hm.2)
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    have hle : m ≤ J ⊔ m := le_sup_right
    have heq := hm.2.eq_of_le hne hle
    exact hnotle (heq ▸ le_sup_left)
  have hcop_mm : (maxMinimalPrimes R).Pairwise IsCoprime := fun m₁ hm₁ m₂ hm₂ hne ↦
    Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne hm₁.2 hm₂.2 hne)
  have hfields : ∀ m ∈ maxMinimalPrimes R,
      Finite (R ⧸ m) ∧ IsField (R ⧸ m) ∧ IsCyclic (R ⧸ m)ˣ := by
    intro m hm
    have : m.IsPrime := hm.2.isPrime
    have : Module.Finite ℤ (R ⧸ m) :=
      Module.Finite.of_surjective (Ideal.Quotient.mk m).toIntAlgHom.toLinearMap
        Ideal.Quotient.mk_surjective
    have hne : m.comap (Int.castRingHom R) ≠ ⊥ :=
      (prime_isMaximal_iff_comap_int_ne_bot m).mp hm.2
    have : (m.comap (Int.castRingHom R)).IsPrime := Ideal.IsPrime.comap (Int.castRingHom R)
    obtain ⟨p, hp_prime, hq_eq⟩ := prime_ideal_int_exists_nat_prime' hne
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp_mem : (p : R) ∈ m := by
      have h1 : (p : ℤ) ∈ m.comap (Int.castRingHom R) := by
        rw [hq_eq]; exact Ideal.mem_span_singleton_self (p : ℤ)
      simpa using h1
    have hp_zero : ((p : ℕ) : R ⧸ m) = 0 := by
      have h1 : Ideal.Quotient.mk m (p : R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hp_mem
      simpa using h1
    obtain ⟨hF, hFld, hCyc, _⟩ := integral_finite_int_algebra_char_prime (R ⧸ m) p hp_zero
    exact ⟨hF, hFld, hCyc⟩
  let : Fintype (maxMinimalPrimes R) := hfin_max.fintype
  let F : Option (maxMinimalPrimes R) → Ideal R := Option.elim' J fun m ↦ m.1
  have hF_cop : Pairwise (Function.onFun IsCoprime F) := by
    rintro (_ | m₁) (_ | m₂) hne
    · exact absurd rfl hne
    · exact hcop_Jm m₂.1 m₂.2
    · exact (hcop_Jm m₁.1 m₁.2).symm
    · exact hcop_mm m₁.2 m₂.2 (fun h ↦ hne (congrArg some (Subtype.ext h)))
  have hF_inf : (⨅ x : Option (maxMinimalPrimes R), F x) = ⊥ := by
    have hrad : (⊥ : Ideal R).radical = ⊥ := by
      ext r
      simp only [Ideal.mem_radical_iff, Ideal.mem_bot]
      exact ⟨fun ⟨k, hk⟩ ↦ IsReduced.eq_zero r ⟨k, hk⟩, fun hr ↦ ⟨1, by simpa using hr⟩⟩
    rw [← hrad, ← Ideal.sInf_minimalPrimes]
    ext r
    simp only [Ideal.mem_iInf, Ideal.mem_sInf, F, Option.forall, Option.elim'_none,
      Option.elim'_some, J, torsionFreeComponentIdeal]
    constructor
    · intro ⟨h1, h2⟩ p hp
      by_cases hmax : p.IsMaximal
      · exact h2 ⟨p, ⟨hp, hmax⟩⟩
      · exact h1 p ⟨hp, hmax⟩
    · intro h
      exact ⟨fun p hp ↦ h hp.1, fun m ↦ h m.2.1⟩
  let eCRT : (R ⧸ ⊥) ≃+* ∀ x : Option (maxMinimalPrimes R), R ⧸ F x :=
    (Ideal.quotEquivOfEq hF_inf.symm).trans (Ideal.quotientInfRingEquivPiQuotient F hF_cop)
  let eOpt : (∀ x : Option (maxMinimalPrimes R), R ⧸ F x) ≃+*
      (R ⧸ J) × ∀ m : maxMinimalPrimes R, R ⧸ m.1 :=
    { toFun := fun f ↦ (f none, fun m ↦ f (some m))
      invFun := fun p x ↦ match x with | none => p.1 | some m => p.2 m
      left_inv := fun f ↦ funext fun x ↦ by cases x <;> rfl
      right_inv := fun ⟨a, b⟩ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  exact ⟨⟨hRedJ, hTFJ⟩, ⟨hcop_Jm, hcop_mm⟩, hfields,
    ⟨(RingEquiv.quotientBot R).symm.trans (eCRT.trans eOpt)⟩⟩

private def piCornerEquiv {R ι : Type*} [CommRing R] [DecidableEq ι]
    {S : ι → Type*} [∀ k, CommRing (S k)] (e_pi : R ≃+* ∀ k, S k) (k : ι)
    (he : IsIdempotentElem (e_pi.symm (Pi.single k 1))) :
    he.Corner ≃+* S k where
  toFun x := e_pi x.1 k
  invFun y := ⟨e_pi.symm (Pi.single k y), (Subsemigroup.mem_corner_iff he).mpr
    ⟨by
        rw [← map_mul]
        congr 1
        ext j
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk],
      by
        rw [← map_mul]
        congr 1
        ext j
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [hjk]⟩⟩
  left_inv x := by
    apply Subtype.ext
    apply e_pi.injective
    rw [e_pi.apply_symm_apply]
    have hx : e_pi.symm (Pi.single k 1) * x.1 = x.1 := he.mul_corner_val x
    have hx' := congrArg e_pi hx
    rw [map_mul, e_pi.apply_symm_apply] at hx'
    ext j
    have hv := congrFun hx' j
    by_cases hjk : j = k
    · subst hjk; simp
    · simp only [Pi.single_eq_of_ne hjk]
      simp only [Pi.mul_apply, Pi.single_eq_of_ne hjk, zero_mul] at hv
      exact hv
  right_inv y := by simp
  map_mul' x y := by
    change e_pi (x.1 * y.1) k = e_pi x.1 k * e_pi y.1 k
    rw [map_mul]; rfl
  map_add' x y := by
    change e_pi (x.1 + y.1) k = e_pi x.1 k + e_pi y.1 k
    rw [map_add]; rfl

/-- Indexed polynomial-quotient version of repaired `\label{lemma:reduction_to_torsion_free}`:
for a reduced finite `ℤ`-algebra `P ⧸ I` whose non-maximal and maximal minimal primes over `I`
are enumerated by `p : Fin r → Ideal P` and `m : Fin s → Ideal P`, letting `J = ⨅ i, p i`, we
have `I = J ⊓ ⨅ j, m j`, `P ⧸ J` is reduced and torsion-free,
`P ⧸ I ≃+* (P ⧸ J) × ∏ j, P ⧸ m j`, and there exists a complete family of orthogonal idempotents
`e : Fin (s + 1) → P ⧸ I` whose corner rings recover `P ⧸ m j` and `P ⧸ J`. -/
theorem reduced_poly_quotient_decomp {n r s : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℤ))
    [IsReduced (MvPolynomial (Fin n) ℤ ⧸ I)]
    [Module.Finite ℤ (MvPolynomial (Fin n) ℤ ⧸ I)]
    (p : Fin r → Ideal (MvPolynomial (Fin n) ℤ))
    (m : Fin s → Ideal (MvPolynomial (Fin n) ℤ))
    (hp_range : Set.range p = {q ∈ I.minimalPrimes | ¬ q.IsMaximal})
    (hm_inj : Function.Injective m)
    (hm_range : Set.range m = {q ∈ I.minimalPrimes | q.IsMaximal}) :
    let J := ⨅ i : Fin r, p i
    I = J ⊓ ⨅ j : Fin s, m j ∧
    IsReduced (MvPolynomial (Fin n) ℤ ⧸ J) ∧
    Module.IsTorsionFree ℤ (MvPolynomial (Fin n) ℤ ⧸ J) ∧
    Nonempty ((MvPolynomial (Fin n) ℤ ⧸ I) ≃+*
      (MvPolynomial (Fin n) ℤ ⧸ J) × ∀ j : Fin s, MvPolynomial (Fin n) ℤ ⧸ m j) ∧
    ∃ (e : Fin (s + 1) → MvPolynomial (Fin n) ℤ ⧸ I) (he : CompleteOrthogonalIdempotents e),
      (∀ j : Fin s, Nonempty ((he.idem (Fin.castSucc j)).Corner ≃+*
        (MvPolynomial (Fin n) ℤ ⧸ m j))) ∧
      Nonempty ((he.idem (Fin.last s)).Corner ≃+* (MvPolynomial (Fin n) ℤ ⧸ J)) := by
  classical
  intro J
  have hp_mem : ∀ i, p i ∈ I.minimalPrimes ∧ ¬ (p i).IsMaximal := fun i ↦ by
    have h : p i ∈ Set.range p := ⟨i, rfl⟩
    rwa [hp_range] at h
  have hm_mem : ∀ j, m j ∈ I.minimalPrimes ∧ (m j).IsMaximal := fun j ↦ by
    have h : m j ∈ Set.range m := ⟨j, rfl⟩
    rwa [hm_range] at h
  have hI_eq : I = J ⊓ ⨅ j : Fin s, m j := by
    have hrad : I.radical = I := by
      refine le_antisymm ?_ Ideal.le_radical
      intro f ⟨k, hfk⟩
      have hq : (Ideal.Quotient.mk I f) ^ k = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact hfk
      exact Ideal.Quotient.eq_zero_iff_mem.mp (IsReduced.eq_zero _ ⟨k, hq⟩)
    rw [← hrad, ← Ideal.sInf_minimalPrimes]
    ext f
    simp only [Ideal.mem_sInf, Ideal.mem_inf, Ideal.mem_iInf, J]
    constructor
    · intro h
      exact ⟨fun i ↦ h (hp_mem i).1, fun j ↦ h (hm_mem j).1⟩
    · intro ⟨h1, h2⟩ q hq
      by_cases hmax : q.IsMaximal
      · have hqm : q ∈ Set.range m := hm_range ▸ ⟨hq, hmax⟩
        rcases hqm with ⟨j, rfl⟩
        exact h2 j
      · have hqp : q ∈ Set.range p := hp_range ▸ ⟨hq, hmax⟩
        rcases hqp with ⟨i, rfl⟩
        exact h1 i
  have hRedJ : IsReduced (MvPolynomial (Fin n) ℤ ⧸ J) := by
    refine ⟨fun x ⟨k, hxk⟩ ↦ ?_⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hxk
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_iInf]
    intro i
    exact (hp_mem i).1.isPrime.mem_of_pow_mem k (Ideal.mem_iInf.mp hxk i)
  have hTFJ : Module.IsTorsionFree ℤ (MvPolynomial (Fin n) ℤ ⧸ J) := by
    refine Module.IsTorsionFree.of_smul_eq_zero fun {d x} hdx ↦ ?_
    by_cases hd : d = 0
    · exact Or.inl hd
    · right
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hmem : C d * f ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
        have hC : Ideal.Quotient.mk J (C d) = (d : MvPolynomial (Fin n) ℤ ⧸ J) := by
          rw [← map_intCast (Ideal.Quotient.mk J)]; rfl
        rwa [hC, ← zsmul_eq_mul]
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_iInf]
      intro i
      have : (p i).IsPrime := (hp_mem i).1.isPrime
      have hpi_map_prime : ((p i).map (Ideal.Quotient.mk I)).IsPrime :=
        Ideal.isPrime_map_quotientMk_of_isPrime (hp_mem i).1.le
      have hpi_not_max : ¬ ((p i).map (Ideal.Quotient.mk I)).IsMaximal := by
        intro hmax
        have hcm : ((p i).map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = p i := by
          rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
            ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr (hp_mem i).1.le]
        have hpi_max : (p i).IsMaximal :=
          hcm ▸ Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
        exact (hp_mem i).2 hpi_max
      have hbot : ((p i).map (Ideal.Quotient.mk I)).comap
          (Int.castRingHom (MvPolynomial (Fin n) ℤ ⧸ I)) = ⊥ := by
        by_contra hne
        exact hpi_not_max ((prime_isMaximal_iff_comap_int_ne_bot _).mpr hne)
      have hd_notMem : C d ∉ p i := by
        intro hc
        have h1 : d ∈ ((p i).map (Ideal.Quotient.mk I)).comap
            (Int.castRingHom (MvPolynomial (Fin n) ℤ ⧸ I)) := by
          rw [Ideal.mem_comap]
          change (d : MvPolynomial (Fin n) ℤ ⧸ I) ∈ _
          have hC : Ideal.Quotient.mk I (C d) = (d : MvPolynomial (Fin n) ℤ ⧸ I) := by
            rw [← map_intCast (Ideal.Quotient.mk I)]; rfl
          rw [← hC]
          exact Ideal.mem_map_of_mem _ hc
        rw [hbot, Ideal.mem_bot] at h1
        exact hd h1
      exact ((hp_mem i).1.isPrime.mem_or_mem (Ideal.mem_iInf.mp hmem i)).resolve_left hd_notMem
  have hcop_Jm : ∀ j : Fin s, IsCoprime J (m j) := by
    intro j
    have hnotle : ¬ J ≤ m j := by
      intro hle
      have hle' : Finset.univ.inf p ≤ m j := by
        rw [Finset.inf_eq_iInf]
        simpa only [iInf_pos (Finset.mem_univ _)] using hle
      obtain ⟨i, _, hpim⟩ := (hm_mem j).2.isPrime.inf_le'.mp hle'
      have hmip : m j ≤ p i := (hm_mem j).1.2 ⟨(hp_mem i).1.isPrime, (hp_mem i).1.le⟩ hpim
      exact (hp_mem i).2 ((le_antisymm hpim hmip) ▸ (hm_mem j).2)
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    exact hnotle (((hm_mem j).2.eq_of_le hne le_sup_right) ▸ le_sup_left)
  let F : Fin (s + 1) → Ideal (MvPolynomial (Fin n) ℤ) := Fin.snoc m J
  have hF_cast : ∀ j : Fin s, F (Fin.castSucc j) = m j := fun j ↦ by simp [F]
  have hF_last : F (Fin.last s) = J := by simp [F]
  have hF_cop : Pairwise (Function.onFun IsCoprime F) := by
    intro a b
    refine Fin.lastCases ?_ (fun i ↦ ?_) a
    · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun j _ ↦ ?_) b
      rw [Function.onFun, hF_last, hF_cast]
      exact hcop_Jm j
    · refine Fin.lastCases (fun _ ↦ ?_) (fun j hne ↦ ?_) b
      · rw [Function.onFun, hF_cast, hF_last]
        exact (hcop_Jm i).symm
      · rw [Function.onFun, hF_cast, hF_cast, Ideal.isCoprime_iff_sup_eq]
        exact Ideal.IsMaximal.coprime_of_ne (hm_mem i).2 (hm_mem j).2
          (fun h ↦ hne (congrArg Fin.castSucc (hm_inj h)))
  have hF_inf : (⨅ k : Fin (s + 1), F k) = I := by
    rw [hI_eq]
    ext f
    simp only [Ideal.mem_iInf, Ideal.mem_inf, Fin.forall_fin_succ', hF_cast, hF_last]
    exact and_comm
  let e_pi : (MvPolynomial (Fin n) ℤ ⧸ I) ≃+*
      ∀ k : Fin (s + 1), MvPolynomial (Fin n) ℤ ⧸ F k :=
    (Ideal.quotEquivOfEq hF_inf.symm).trans (Ideal.quotientInfRingEquivPiQuotient F hF_cop)
  let e_prod : (∀ k : Fin (s + 1), MvPolynomial (Fin n) ℤ ⧸ F k) ≃+*
      (MvPolynomial (Fin n) ℤ ⧸ J) × ∀ j : Fin s, MvPolynomial (Fin n) ℤ ⧸ m j :=
    { toFun := fun f ↦
        (Ideal.quotEquivOfEq hF_last (f (Fin.last s)),
          fun j ↦ Ideal.quotEquivOfEq (hF_cast j) (f (Fin.castSucc j)))
      invFun := fun ⟨a, b⟩ k ↦
        Fin.lastCases
          ((Ideal.quotEquivOfEq hF_last).symm a)
          (fun j ↦ (Ideal.quotEquivOfEq (hF_cast j)).symm (b j)) k
      left_inv := fun f ↦ funext fun k ↦ by
        refine Fin.lastCases ?_ (fun j ↦ ?_) k
        · simp only [Fin.lastCases_last, RingEquiv.symm_apply_apply]
        · simp only [Fin.lastCases_castSucc, RingEquiv.symm_apply_apply]
      right_inv := fun ⟨a, b⟩ ↦ by
        ext
        · simp only [Fin.lastCases_last, RingEquiv.apply_symm_apply]
        · simp only [Fin.lastCases_castSucc, RingEquiv.apply_symm_apply]
      map_mul' := fun _ _ ↦ by ext <;> simp [map_mul]
      map_add' := fun _ _ ↦ by ext <;> simp [map_add] }
  let e : Fin (s + 1) → MvPolynomial (Fin n) ℤ ⧸ I := fun k ↦ e_pi.symm (Pi.single k 1)
  have he : CompleteOrthogonalIdempotents e := by
    rw [← CompleteOrthogonalIdempotents.map_injective_iff e_pi.toRingHom e_pi.injective]
    have hcomp : e_pi.toRingHom ∘ e =
        fun k ↦ Pi.single (M := fun t ↦ MvPolynomial (Fin n) ℤ ⧸ F t) k 1 :=
      funext fun k ↦ e_pi.apply_symm_apply _
    rw [hcomp]
    exact CompleteOrthogonalIdempotents.single _
  refine ⟨hI_eq, hRedJ, hTFJ, ⟨e_pi.trans e_prod⟩, e, he, fun j ↦ ?_, ?_⟩
  · exact ⟨(piCornerEquiv e_pi (Fin.castSucc j) (he.idem (Fin.castSucc j))).trans
      (Ideal.quotEquivOfEq (hF_cast j))⟩
  · exact ⟨(piCornerEquiv e_pi (Fin.last s) (he.idem (Fin.last s))).trans
      (Ideal.quotEquivOfEq hF_last)⟩

/-- Correctness of Algorithm `\label{alg:units_reduced}` (lines 908–943): given a complete family
of orthogonal idempotents `e : Fin (s + 1) → P ⧸ I` realizing the CRT decomposition
`P ⧸ I ≃+* (P ⧸ J) × ∏_{j : Fin s} (P ⧸ m j)` (where `I ≤ J` and `I ≤ m j`, with
`e (Fin.last s)` projecting onto `P ⧸ J` and `e (Fin.castSucc j)` projecting onto `P ⧸ m j`),
polynomials `H` whose residue classes generate `(P ⧸ J)ˣ`, and polynomials `g : Fin s → P` whose
residue classes generate `(P ⧸ m j)ˣ`, the assembled elements
`{e_{last} * h̄ + ∑_{j : Fin s} e_j | h ∈ H} ∪ {e_j * ḡ_j + ∑_{k ≠ j} e_k | j : Fin s}`
are all units of `P ⧸ I` and generate `(P ⧸ I)ˣ`. -/
theorem units_reduced_algorithm_correct {n s : ℕ}
    (I J : Ideal (MvPolynomial (Fin n) ℤ)) (m : Fin s → Ideal (MvPolynomial (Fin n) ℤ))
    (hIJ : I ≤ J) (hIm : ∀ j : Fin s, I ≤ m j)
    (hI_eq : I = J ⊓ ⨅ j : Fin s, m j)
    (e : Fin (s + 1) → MvPolynomial (Fin n) ℤ ⧸ I)
    (he : CompleteOrthogonalIdempotents e)
    (he_last_J : Ideal.Quotient.factor hIJ (e (Fin.last s)) = 1)
    (he_last_m : ∀ j : Fin s, Ideal.Quotient.factor (hIm j) (e (Fin.last s)) = 0)
    (he_cast_J : ∀ j : Fin s, Ideal.Quotient.factor hIJ (e (Fin.castSucc j)) = 0)
    (he_cast_m : ∀ i j : Fin s,
      Ideal.Quotient.factor (hIm j) (e (Fin.castSucc i)) = if i = j then 1 else 0)
    (H : Set (MvPolynomial (Fin n) ℤ))
    (hH_unit : ∀ h ∈ H, IsUnit (Ideal.Quotient.mk J h))
    (hH_gen : Subgroup.closure
      {u : (MvPolynomial (Fin n) ℤ ⧸ J)ˣ |
        ∃ h ∈ H, Ideal.Quotient.mk J h = (u : MvPolynomial (Fin n) ℤ ⧸ J)} = ⊤)
    (g : Fin s → MvPolynomial (Fin n) ℤ)
    (hg_unit : ∀ j : Fin s, IsUnit (Ideal.Quotient.mk (m j) (g j)))
    (hg_gen : ∀ j : Fin s,
      Subgroup.closure ({(hg_unit j).unit} : Set (MvPolynomial (Fin n) ℤ ⧸ m j)ˣ) = ⊤) :
    let G_H : Set (MvPolynomial (Fin n) ℤ ⧸ I) :=
      {x | ∃ h ∈ H, x = e (Fin.last s) * Ideal.Quotient.mk I h +
        ∑ j : Fin s, e (Fin.castSucc j)}
    let G_m : Set (MvPolynomial (Fin n) ℤ ⧸ I) :=
      {x | ∃ j : Fin s, x = e (Fin.castSucc j) * Ideal.Quotient.mk I (g j) +
        ∑ k ∈ Finset.univ.erase (Fin.castSucc j), e k}
    (∀ x ∈ G_H ∪ G_m, IsUnit x) ∧
    Subgroup.closure {u : (MvPolynomial (Fin n) ℤ ⧸ I)ˣ | (u : MvPolynomial (Fin n) ℤ ⧸ I) ∈
      G_H ∪ G_m} = ⊤ := by
  classical
  intro G_H G_m
  let R := MvPolynomial (Fin n) ℤ ⧸ I
  let φJ : R →+* MvPolynomial (Fin n) ℤ ⧸ J := Ideal.Quotient.factor hIJ
  let φm : ∀ j : Fin s, R →+* MvPolynomial (Fin n) ℤ ⧸ m j := fun j ↦ Ideal.Quotient.factor (hIm j)
  let Φ : R →+* (MvPolynomial (Fin n) ℤ ⧸ J) × ∀ j : Fin s, MvPolynomial (Fin n) ℤ ⧸ m j :=
    RingHom.prod φJ (RingHom.pi φm)
  have hΦ_fst (x : R) : (Φ x).1 = φJ x := rfl
  have hΦ_snd (x : R) (j : Fin s) : (Φ x).2 j = φm j x := rfl
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hxJ : f ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Prod.fst hx)
    have hxm : ∀ j : Fin s, f ∈ m j := fun j ↦
      Ideal.Quotient.eq_zero_iff_mem.mp (congrFun (congrArg Prod.snd hx) j)
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [hI_eq, Ideal.mem_inf, Ideal.mem_iInf]
    exact ⟨hxJ, hxm⟩
  have hΦ_surj : Function.Surjective Φ := by
    rintro ⟨a, b⟩
    obtain ⟨fa, rfl⟩ := Ideal.Quotient.mk_surjective a
    have hbm : ∀ j : Fin s, ∃ fb : MvPolynomial (Fin n) ℤ, Ideal.Quotient.mk (m j) fb = b j :=
      fun j ↦ Ideal.Quotient.mk_surjective (b j)
    choose fb hfb using hbm
    refine ⟨e (Fin.last s) * Ideal.Quotient.mk I fa +
      ∑ j : Fin s, e (Fin.castSucc j) * Ideal.Quotient.mk I (fb j), ?_⟩
    ext
    · rw [hΦ_fst, map_add, map_mul, map_sum]
      simp only [φJ, map_mul, he_last_J, one_mul, he_cast_J, zero_mul, Finset.sum_const_zero,
        add_zero]
      exact Ideal.Quotient.factor_mk hIJ fa
    · rename_i j
      rw [hΦ_snd, map_add, map_mul, map_sum]
      simp only [φm, map_mul, he_last_m j, zero_mul, zero_add, he_cast_m _ j, ite_mul, one_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact (Ideal.Quotient.factor_mk (hIm j) (fb j)).trans (hfb j)
  let eProd : R ≃+* (MvPolynomial (Fin n) ℤ ⧸ J) × ∀ j : Fin s, MvPolynomial (Fin n) ℤ ⧸ m j :=
    RingEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩
  have heProd_fst (x : R) : (eProd x).1 = φJ x := rfl
  have heProd_snd (x : R) (j : Fin s) : (eProd x).2 j = φm j x := rfl
  have hGH_img : ∀ h ∈ H,
      eProd (e (Fin.last s) * Ideal.Quotient.mk I h + ∑ j : Fin s, e (Fin.castSucc j)) =
        (Ideal.Quotient.mk J h, 1) := by
    intro h _
    ext
    · rw [heProd_fst, map_add, map_mul, map_sum]
      simp only [φJ, he_last_J, one_mul, he_cast_J, Finset.sum_const_zero, add_zero]
      exact Ideal.Quotient.factor_mk hIJ h
    · rename_i j
      rw [heProd_snd, map_add, map_mul, map_sum]
      simp only [φm, he_last_m j, zero_mul, zero_add, he_cast_m _ j, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Pi.one_apply]
  have hGm_img : ∀ j : Fin s,
      eProd (e (Fin.castSucc j) * Ideal.Quotient.mk I (g j) +
        ∑ k ∈ Finset.univ.erase (Fin.castSucc j), e k) =
        (1, Function.update (1 : ∀ t : Fin s, MvPolynomial (Fin n) ℤ ⧸ m t) j
          (Ideal.Quotient.mk (m j) (g j))) := by
    intro j
    have herase : ∑ k ∈ Finset.univ.erase (Fin.castSucc j), e k = 1 - e (Fin.castSucc j) := by
      have h1 := Finset.add_sum_erase Finset.univ e (Finset.mem_univ (Fin.castSucc j))
      rw [he.complete] at h1
      exact eq_sub_of_add_eq' h1
    rw [herase]
    ext
    · rw [heProd_fst, map_add, map_mul, map_sub, map_one]
      simp only [φJ, he_cast_J, zero_mul, zero_add, sub_zero]
    · rename_i t
      rw [heProd_snd, map_add, map_mul, map_sub, map_one]
      simp only [φm, he_cast_m j t]
      by_cases hjt : t = j
      · subst hjt
        simp only [↓reduceIte, one_mul, sub_self, add_zero, Function.update_self]
        exact Ideal.Quotient.factor_mk (hIm t) (g t)
      · simp [Ne.symm hjt, hjt]
  have hUnit : ∀ x ∈ G_H ∪ G_m, IsUnit x := by
    rintro x (⟨h, hh, rfl⟩ | ⟨j, rfl⟩)
    · rw [← isUnit_map_iff eProd, hGH_img h hh, Prod.isUnit_iff]
      exact ⟨hH_unit h hh, isUnit_one⟩
    · rw [← isUnit_map_iff eProd, hGm_img j, Prod.isUnit_iff, Pi.isUnit_iff]
      refine ⟨isUnit_one, fun t ↦ ?_⟩
      by_cases htj : t = j
      · subst htj; simpa using hg_unit t
      · simp [htj]
  refine ⟨hUnit, ?_⟩
  let eU : Rˣ ≃*
      (MvPolynomial (Fin n) ℤ ⧸ J)ˣ × ∀ j : Fin s, (MvPolynomial (Fin n) ℤ ⧸ m j)ˣ :=
    (Units.mapEquiv eProd.toMulEquiv).trans
      (MulEquiv.prodUnits.trans (MulEquiv.prodCongr (MulEquiv.refl _) MulEquiv.piUnits))
  have heU_symm_val (p : (MvPolynomial (Fin n) ℤ ⧸ J)ˣ ×
      ∀ j : Fin s, (MvPolynomial (Fin n) ℤ ⧸ m j)ˣ) :
      eProd (eU.symm p : R) = ((p.1 : MvPolynomial (Fin n) ℤ ⧸ J),
        fun t ↦ (p.2 t : MvPolynomial (Fin n) ℤ ⧸ m t)) := by
    have h1 : eU (eU.symm p) = p := eU.apply_symm_apply p
    have hfst : ((eU (eU.symm p)).1 : MvPolynomial (Fin n) ℤ ⧸ J) = p.1 :=
      congrArg (fun q ↦ (q.1 : MvPolynomial (Fin n) ℤ ⧸ J)) h1
    have hsnd : ∀ t : Fin s, ((eU (eU.symm p)).2 t : MvPolynomial (Fin n) ℤ ⧸ m t) = p.2 t :=
      fun t ↦ congrArg (fun q ↦ (q.2 t : MvPolynomial (Fin n) ℤ ⧸ m t)) h1
    ext
    · exact hfst
    · rename_i t
      exact hsnd t
  set S : Subgroup Rˣ := Subgroup.closure {u : Rˣ | (u : R) ∈ G_H ∪ G_m}
  have hS_J : ∀ u : (MvPolynomial (Fin n) ℤ ⧸ J)ˣ, eU.symm (u, 1) ∈ S := by
    let T : Subgroup (MvPolynomial (Fin n) ℤ ⧸ J)ˣ :=
      { carrier := {u | eU.symm (u, 1) ∈ S}
        mul_mem' := fun {a b} ha hb ↦ by
          change eU.symm (a * b, 1) ∈ S
          have hmul : eU.symm (a * b, 1) = eU.symm (a, 1) * eU.symm (b, 1) := by
            rw [← map_mul]; simp
          rw [hmul]
          exact S.mul_mem ha hb
        one_mem' := by
          change eU.symm (1, 1) ∈ S
          have h1 : eU.symm (1, 1) = 1 := map_one eU.symm
          rw [h1]
          exact S.one_mem
        inv_mem' := fun {a} ha ↦ by
          change eU.symm (a⁻¹, 1) ∈ S
          have hinv : eU.symm (a⁻¹, 1) = (eU.symm (a, 1))⁻¹ := by
            rw [← map_inv]; simp
          rw [hinv]
          exact S.inv_mem ha }
    have hle : Subgroup.closure {u : (MvPolynomial (Fin n) ℤ ⧸ J)ˣ |
        ∃ h ∈ H, Ideal.Quotient.mk J h = (u : MvPolynomial (Fin n) ℤ ⧸ J)} ≤ T := by
      rw [Subgroup.closure_le]
      rintro u ⟨h, hh, hu⟩
      change eU.symm (u, 1) ∈ S
      apply Subgroup.subset_closure
      left
      refine ⟨h, hh, ?_⟩
      apply eProd.injective
      rw [hGH_img h hh, heU_symm_val, hu]
      rfl
    intro u
    exact hle (by rw [hH_gen]; exact Subgroup.mem_top u)
  have hS_m : ∀ (j : Fin s) (v : (MvPolynomial (Fin n) ℤ ⧸ m j)ˣ),
      eU.symm (1, Pi.mulSingle j v) ∈ S := by
    intro j
    let T : Subgroup (MvPolynomial (Fin n) ℤ ⧸ m j)ˣ :=
      { carrier := {v | eU.symm (1, Pi.mulSingle j v) ∈ S}
        mul_mem' := fun {a b} ha hb ↦ by
          change eU.symm (1, Pi.mulSingle j (a * b)) ∈ S
          have hmul : eU.symm (1, Pi.mulSingle j (a * b)) =
              eU.symm (1, Pi.mulSingle j a) * eU.symm (1, Pi.mulSingle j b) := by
            rw [← map_mul, Prod.mk_mul_mk, mul_one, Pi.mulSingle_mul]
          rw [hmul]
          exact S.mul_mem ha hb
        one_mem' := by
          change eU.symm (1, Pi.mulSingle j 1) ∈ S
          have h1 : eU.symm (1, Pi.mulSingle j 1) = 1 := by
            rw [Pi.mulSingle_one]; exact map_one eU.symm
          rw [h1]
          exact S.one_mem
        inv_mem' := fun {a} ha ↦ by
          change eU.symm (1, Pi.mulSingle j a⁻¹) ∈ S
          have hinv : eU.symm (1, Pi.mulSingle j a⁻¹) = (eU.symm (1, Pi.mulSingle j a))⁻¹ := by
            rw [← map_inv, Prod.inv_mk, inv_one, Pi.mulSingle_inv]
          rw [hinv]
          exact S.inv_mem ha }
    have hle : Subgroup.closure ({(hg_unit j).unit} : Set (MvPolynomial (Fin n) ℤ ⧸ m j)ˣ) ≤ T := by
      rw [Subgroup.closure_le]
      rintro v rfl
      change eU.symm (1, Pi.mulSingle j (hg_unit j).unit) ∈ S
      apply Subgroup.subset_closure
      right
      refine ⟨j, ?_⟩
      apply eProd.injective
      rw [hGm_img j, heU_symm_val]
      ext
      · rfl
      · rename_i t
        by_cases htj : t = j
        · subst htj; simp
        · simp [htj]
    intro v
    exact hle (by rw [hg_gen j]; exact Subgroup.mem_top v)
  refine eq_top_iff.mpr fun u _ ↦ ?_
  let p := eU u
  have hp_eq : u = eU.symm (p.1, 1) * ∏ j : Fin s, eU.symm (1, Pi.mulSingle j (p.2 j)) := by
    apply eU.injective
    rw [map_mul, map_prod]
    simp only [MulEquiv.apply_symm_apply]
    ext
    · simp [p, Prod.fst_prod]
    · rename_i j
      simp only [Prod.snd_mul, Pi.mul_apply, Pi.one_apply, one_mul, Prod.snd_prod,
        Finset.prod_apply]
      rw [Finset.prod_eq_single j]
      · simp [p]
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hp_eq]
  exact S.mul_mem (hS_J p.1) (prod_mem fun j _ ↦ hS_m j (p.2 j))

/-- Every reduced commutative finite `ℤ`-algebra has a finitely generated unit group. -/
theorem reduced_finite_int_algebra_units_fg (R : Type*) [CommRing R] [IsReduced R]
    [Module.Finite ℤ R] : Group.FG Rˣ := by
  classical
  obtain ⟨⟨hRedJ, hTFJ⟩, _, hfields, ⟨eDecomp⟩⟩ := reduced_finite_int_algebra_decomp R
  let J := torsionFreeComponentIdeal R
  have hfin_max : (maxMinimalPrimes R).Finite :=
    (minimalPrimes_finite_of_module_finite_int R).subset fun _ h ↦ h.1
  let : Fintype (maxMinimalPrimes R) := hfin_max.fintype
  have : Module.Finite ℤ (R ⧸ J) :=
    Module.Finite.of_surjective (Ideal.Quotient.mk J).toIntAlgHom.toLinearMap
      Ideal.Quotient.mk_surjective
  obtain ⟨hfinQ, _, hRedQ, hInjQ, hOrdQ⟩ := rat_baseChange_reduced_artinian_and_order (R ⧸ J)
  let ordSub := (Algebra.TensorProduct.includeRight (R := ℤ) (A := ℚ) (B := R ⧸ J)).range
  have hfg_ord : Group.FG ordSubˣ := order_units_fg ordSub hOrdQ
  let eJ : (R ⧸ J) ≃+* ordSub := (AlgEquiv.ofInjective _ hInjQ).toRingEquiv
  have hfg_J : Group.FG (R ⧸ J)ˣ :=
    Group.fg_of_surjective (f := (Units.mapEquiv eJ.symm.toMulEquiv).toMonoidHom)
      (Units.mapEquiv eJ.symm.toMulEquiv).surjective
  have hfin_pi : Finite (∀ m : maxMinimalPrimes R, (R ⧸ m.1)ˣ) := by
    have : ∀ m : maxMinimalPrimes R, Finite (R ⧸ m.1)ˣ := fun m ↦ by
      have : Finite (R ⧸ m.1) := (hfields m.1 m.2).1
      exact Finite.of_injective Units.val Units.val_injective
    exact Pi.finite
  have hfg_pi : Group.FG (∀ m : maxMinimalPrimes R, (R ⧸ m.1)ˣ) :=
    Group.fg_iff_monoid_fg.mpr Monoid.fg_of_finite
  let eU : Rˣ ≃* (R ⧸ J)ˣ × (∀ m : maxMinimalPrimes R, (R ⧸ m.1)ˣ) :=
    (Units.mapEquiv eDecomp.toMulEquiv).trans
      (MulEquiv.prodUnits.trans (MulEquiv.prodCongr (MulEquiv.refl _) MulEquiv.piUnits))
  have hfg_prod : Group.FG ((R ⧸ J)ˣ × (∀ m : maxMinimalPrimes R, (R ⧸ m.1)ˣ)) := by
    let φ : ((R ⧸ J)ˣ × (∀ m : maxMinimalPrimes R, (R ⧸ m.1)ˣ)) →*
        (R ⧸ J)ˣ := MonoidHom.fst _ _
    have hker : Group.FG φ.ker := by
      let eK : (∀ m : maxMinimalPrimes R, (R ⧸ m.1)ˣ) ≃* φ.ker :=
        { toFun := fun y ↦ ⟨(1, y), rfl⟩
          invFun := fun z ↦ z.1.2
          left_inv := fun _ ↦ rfl
          right_inv := fun ⟨⟨a, b⟩, ha⟩ ↦ Subtype.ext (Prod.ext ha.symm rfl)
          map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext (mul_one 1).symm rfl) }
      exact Group.fg_of_surjective (f := eK.toMonoidHom) eK.surjective
    have hrange : Group.FG φ.range := by
      have htop : φ.range = ⊤ := MonoidHom.range_eq_top.mpr Prod.fst_surjective
      rw [htop]
      exact (Group.fg_iff_subgroup_fg ⊤).mpr (Group.fg_def.mp hfg_J)
    exact Group.fg_of_fg_ker_of_fg_range φ
  exact Group.fg_of_surjective (f := eU.symm.toMonoidHom) eU.symm.surjective

/-- **Samuel's Theorem**: the unit group `Rˣ` of every commutative finite `ℤ`-algebra `R` is
finitely generated (`Group.FG Rˣ`). -/
theorem finite_int_algebra_units_fg (R : Type*) [CommRing R] [Module.Finite ℤ R] :
    Group.FG Rˣ := by
  have : IsNoetherianRing R := IsNoetherianRing.of_finite ℤ R
  have : IsNoetherian ℤ R := isNoetherian_of_isNoetherianRing_of_finite ℤ R
  obtain ⟨s, hs1, hs⟩ := exists_nilradical_pow_eq_bot_of_finite_int (R := R)
  have hstep : ∀ k : ℕ, 1 ≤ k → Group.FG (R ⧸ nilradical R ^ k)ˣ := by
    intro k hk1
    induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · have hRed : IsReduced (R ⧸ nilradical R) := by
          refine ⟨fun x ⟨r, hxr⟩ ↦ ?_⟩
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
          rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hxr
          rcases mem_nilradical.mp hxr with ⟨t, hat⟩
          rw [← pow_mul] at hat
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (mem_nilradical.mpr ⟨r * t, hat⟩)
        have : Module.Finite ℤ (R ⧸ nilradical R) :=
          Module.Finite.of_surjective (Ideal.Quotient.mk (nilradical R)).toIntAlgHom.toLinearMap
            Ideal.Quotient.mk_surjective
        have hfg1 : Group.FG (R ⧸ nilradical R)ˣ := reduced_finite_int_algebra_units_fg _
        let eqv := Ideal.quotEquivOfEq (pow_one (nilradical R)).symm
        exact Group.fg_of_surjective (f := (Units.mapEquiv eqv.toMulEquiv).toMonoidHom)
          (Units.mapEquiv eqv.toMulEquiv).surjective
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hfg_m : Group.FG (R ⧸ nilradical R ^ m)ˣ := ih hm1
        have hle : nilradical R ^ (m + 1) ≤ nilradical R ^ m :=
          Ideal.pow_le_pow_right (Nat.le_succ m)
        let φ : (R ⧸ nilradical R ^ (m + 1))ˣ →* (R ⧸ nilradical R ^ m)ˣ :=
          Units.map (Ideal.Quotient.factor hle).toMonoidHom
        have hsurj : Function.Surjective φ :=
          units_quotient_factor_surjective hle (Ideal.pow_le_self hm0)
        have hrange : Group.FG φ.range := by
          rw [MonoidHom.range_eq_top.mpr hsurj]
          exact (Group.fg_iff_subgroup_fg ⊤).mpr (Group.fg_def.mp hfg_m)
        have hker : Group.FG φ.ker := by
          let Jbar : Ideal (R ⧸ nilradical R ^ (m + 1)) :=
            (nilradical R ^ m).map (Ideal.Quotient.mk (nilradical R ^ (m + 1)))
          have hJbar_sq : Jbar ^ 2 = ⊥ := by
            rw [← Ideal.map_pow, ← pow_mul, eq_bot_iff]
            refine le_trans (Ideal.map_mono (Ideal.pow_le_pow_right (by omega : m + 1 ≤ m * 2))) ?_
            rw [Ideal.map_le_iff_le_comap]
            exact fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hx
          have hker_eq : φ.ker = oneAddIdealSubgroup Jbar (le_nilradical_of_pow_eq_bot hJbar_sq) :=
            units_quotient_factor_ker hle (Ideal.pow_le_self hm0)
          have : Module.Finite ℤ (R ⧸ nilradical R ^ (m + 1)) :=
            Module.Finite.of_surjective
              (Ideal.Quotient.mk (nilradical R ^ (m + 1))).toIntAlgHom.toLinearMap
              Ideal.Quotient.mk_surjective
          have : IsNoetherian ℤ (R ⧸ nilradical R ^ (m + 1)) :=
            isNoetherian_of_isNoetherianRing_of_finite ℤ _
          have : Module.Finite ℤ (Jbar.restrictScalars ℤ) :=
            Module.Finite.of_fg (IsNoetherian.noetherian (Jbar.restrictScalars ℤ))
          have hfg_add : AddGroup.FG Jbar := Module.Finite.iff_addGroup_fg.mp this
          have hfg_mul : Group.FG (Multiplicative Jbar) :=
            AddGroup.fg_iff_mul_fg.mp hfg_add
          have hfg_oneAdd :
              Group.FG (oneAddIdealSubgroup Jbar (le_nilradical_of_pow_eq_bot hJbar_sq)) :=
            Group.fg_of_surjective (f := (oneAddMultiplicativeEquiv Jbar hJbar_sq).toMonoidHom)
              (oneAddMultiplicativeEquiv Jbar hJbar_sq).surjective
          rw [hker_eq]
          exact hfg_oneAdd
        exact Group.fg_of_fg_ker_of_fg_range φ
  have hfg_s : Group.FG (R ⧸ nilradical R ^ s)ˣ := hstep s hs1
  let eBot : (R ⧸ nilradical R ^ s) ≃+* R :=
    (Ideal.quotEquivOfEq hs).trans (RingEquiv.quotientBot R)
  exact Group.fg_of_surjective (f := (Units.mapEquiv eBot.toMulEquiv).toMonoidHom)
    (Units.mapEquiv eBot.toMulEquiv).surjective

end ReductionToTorsionFree

end Papers.arxiv_2405_07002
