module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. V. Bavula, "$\D$-locally nilpotent
   algebras, their ideal structure and simplicity criteria", arXiv:2406.07569,
   https://arxiv.org/abs/2406.07569. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Papers.arxiv_2406_07569.CanonicalForm
public import Papers.arxiv_2406_07569.EssentialSubalgebras
public import Papers.arxiv_2406_07569.JacobianCriteria

import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.SimpleRing.Congr
import Mathlib.Tactic.TFAE
import Papers.arxiv_2406_07569.Localization

/-!
# Simplicity Criteria for Differential Operators and Essential Subalgebras

This module formalizes the local-global simplicity theorem for $\mathcal{D}(A)$, the three
simplicity criteria for essential subalgebras $A \subseteq R \subseteq \mathcal{D}(A)$,
Proposition 3.5 on the Jacobian power inside $\mathcal{D}(A)_{[0]} * A$, and an intended-domain
strict simple essential subalgebra witness $R_{1/2} \subsetneq \mathcal{D}(\mathbb{Q}[x])$ from
V. V. Bavula, arXiv:2406.07569v1, in Lean under standard Lean axioms.

## Source correspondence

- Source preprint: V. V. Bavula, arXiv:2406.07569v1 (`main.tex` lines 1143–1150, 1280–1328,
  1784–1852, 1898–1903).
- `\label{1Jan20}`: `isSimpleRing_diffOpSubalgebra_iff_forall_maximal_atPrime`,
  `isSimpleRing_diffOpSubalgebra_iff_forall_maximal_ore`.
- `\label{27Dec19}`: `isSimpleRing_subalgebra_tfae_27Dec19`.
- `\label{28Dec19}`: `isSimpleRing_subalgebra_tfae_28Dec19`.
- `\label{8Jan20}`: `isSimpleRing_subalgebra_tfae_8Jan20`.
- `\label{B3Jan20}`: `exists_jacobianIdeal_pow_le_diffOpAnnOneActIdeal_of_ne_bot`,
  `exists_jacobianIdeal_pow_le_diffOpAnnOneActIdeal`,
  `not_exists_jacobianIdeal_pow_le_diffOpAnnOneActIdeal_rat`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2406_07569

open scoped OreLocalization nonZeroDivisors

/-! ### 1. Shared Ore-localization and ideal-generation helpers -/

section Helpers

private lemma adLeft_pow_subalg_eq_zero {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]
    {R : Subalgebra K (Module.End K A)} (hAR : (Algebra.lmul K A).range ≤ R)
    (hRD : R ≤ diffOpSubalgebra K A) {S : Submonoid A} {g : R} (hg : g ∈ subalgSubmonoid hAR S)
    (P : R) : ∃ n : ℕ, (adLeft g ^ n) P = 0 := by
  obtain ⟨s, _, rfl⟩ := (mem_subalgSubmonoid_iff hAR).mp hg
  obtain ⟨i, hi⟩ := (mem_diffOpSubalgebra_iff K A).mp (hRD P.2)
  have hcoe : ∀ (x Q : R) (n : ℕ),
      ((adLeft x ^ n) Q : Module.End K A) = (adLeft (x : Module.End K A) ^ n) Q.1 := by
    intro x Q n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ' (adLeft x), mul_apply_eq_comp, adLeft_apply, Subalgebra.coe_sub,
        Subalgebra.coe_mul, Subalgebra.coe_mul, ih, pow_succ' (adLeft (x : Module.End K A)),
        mul_apply_eq_comp, adLeft_apply]
  have had : ∀ (a : A) (k : ℕ) (Q : Module.End K A),
      (adLeft (Algebra.lmul K A a) ^ k) Q =
        (innerDer (K := K) (Algebra.lmul K A a) ^ k) Q := by
    intro a k Q
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ' (adLeft _), mul_apply_eq_comp, adLeft_apply, ih,
        pow_succ' (innerDer _), mul_apply_eq_comp]
      rfl
  refine ⟨i + 1, Subtype.ext ?_⟩
  rw [hcoe]
  change (adLeft (diffOpSubalgebraMap hAR s : Module.End K A) ^ (i + 1)) P.1 = 0
  rw [coe_diffOpSubalgebraMap_apply, had, innerDer_lmul_pow_eq_zero_of_lt s hi (Nat.lt_succ_self i)]

private lemma isMultiplicativeSet_subalgSubmonoid {K A : Type*} [CommRing K] [CommRing A]
    [IsDomain A] [Algebra K A] {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) {S : Submonoid A} (hS : S ≤ A⁰) :
    OreLocalization.IsMultiplicativeSet (subalgSubmonoid hAR S) :=
  OreLocalization.isMultiplicativeSet_iff.mpr fun h0 ↦ by
    obtain ⟨s, hs, hs0⟩ := (mem_subalgSubmonoid_iff hAR).mp h0
    exact mem_nonZeroDivisors_iff_ne_zero.mp (hS hs)
      (diffOpSubalgebraMap_injective hAR (hs0.trans (map_zero _).symm))

private lemma nontrivial_subalg {K A : Type*} [CommRing K] [CommRing A] [Nontrivial A]
    [Algebra K A] {R : Subalgebra K (Module.End K A)} (hAR : (Algebra.lmul K A).range ≤ R) :
    Nontrivial R :=
  let ι := diffOpSubalgebraMap hAR
  ⟨⟨ι 0, ι 1, fun h ↦ zero_ne_one (diffOpSubalgebraMap_injective hAR h)⟩⟩

private lemma twoSidedIdeal_span_image_eq_top_of_isSimpleRing {K A : Type*} [CommRing K]
    [CommRing A] [Algebra K A] {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (hsimp : IsSimpleRing R) {I : Ideal A}
    (hI : I ≠ ⊥) :
    TwoSidedIdeal.span ((diffOpSubalgebraMap hAR) '' (I : Set A)) = ⊤ := by
  let ι := diffOpSubalgebraMap hAR
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have hne : TwoSidedIdeal.span (ι '' (I : Set A)) ≠ ⊥ := by
    intro hbot
    have h0 : ι a = 0 :=
      (TwoSidedIdeal.mem_bot _).mp (hbot ▸ TwoSidedIdeal.subset_span ⟨a, haI, rfl⟩)
    exact ha0 (diffOpSubalgebraMap_injective hAR (h0.trans (map_zero ι).symm))
  exact ((isSimpleRing_iff _).mp hsimp).eq_bot_or_eq_top _ |>.resolve_left hne

private lemma not_isSimpleRing_ore_of_comap_le_prime {K A : Type*} [CommRing K] [CommRing A]
    [IsDomain A] [Algebra K A] {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (hRD : R ≤ diffOpSubalgebra K A)
    {J : TwoSidedIdeal R} (hJ : J ≠ ⊥) {m : Ideal A} [m.IsPrime]
    (hle : (J.comap (diffOpSubalgebraMap hAR).toRingHom).asIdeal ≤ m) :
    let _ := oreSetSubalgSubmonoid hAR hRD m.primeCompl_le_nonZeroDivisors
    ¬ IsSimpleRing R[(subalgSubmonoid hAR m.primeCompl)⁻¹] := by
  classical
  let ι := diffOpSubalgebraMap hAR
  let S : Submonoid A := m.primeCompl
  have hS : S ≤ A⁰ := m.primeCompl_le_nonZeroDivisors
  let S_R : Submonoid R := subalgSubmonoid hAR S
  let _ : OreLocalization.OreSet S_R := oreSetSubalgSubmonoid hAR hRD hS
  have hSG : S_R = Submonoid.closure (S_R : Set R) := (Submonoid.closure_eq S_R).symm
  have had : ∀ g ∈ (S_R : Set R), ∀ P : R, ∃ n : ℕ, (adLeft g ^ n) P = 0 :=
    fun g hg P ↦ adLeft_pow_subalg_eq_zero hAR hRD hg P
  let L : TwoSidedIdeal R[S_R⁻¹] := locTwoSidedIdeal hSG had J
  have hL_ne : L ≠ ⊥ := by
    intro hbot
    have hex : ∃ x : R, x ∈ J ∧ x ≠ 0 := by
      by_contra! hall
      apply hJ
      rw [eq_bot_iff]
      intro x hx
      exact (TwoSidedIdeal.mem_bot _).mpr (hall x hx)
    obtain ⟨x, hxJ, hx0⟩ := hex
    have hmem : (x /ₒ (1 : S_R) : R[S_R⁻¹]) ∈ L :=
      (mem_locTwoSidedIdeal_iff hSG had).mpr ⟨x, 1, hxJ, rfl⟩
    have hzero : (x /ₒ (1 : S_R) : R[S_R⁻¹]) = 0 :=
      (TwoSidedIdeal.mem_bot _).mp (hbot ▸ hmem)
    have hinj : Function.Injective (numeratorAlgHom K S_R) :=
      numeratorAlgHom_injective_of_bot (isLeftDenominatorSetWith_bot_subalgSubmonoid hAR hRD hS)
    exact hx0 (hinj ((numeratorAlgHom_apply K S_R x).trans (hzero.trans (map_zero _).symm)))
  have hL_ne_top : L ≠ ⊤ := by
    intro htop
    obtain ⟨t, htS, htJ⟩ := (locTwoSidedIdeal_eq_top_iff hSG had).mp htop
    obtain ⟨s, hsS, rfl⟩ := (mem_subalgSubmonoid_iff hAR).mp htS
    have hsm : s ∈ m := hle (by rwa [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap])
    exact hsS hsm
  dsimp only
  intro hsimp
  rcases ((isSimpleRing_iff _).mp hsimp).eq_bot_or_eq_top L with hbot | htop
  · exact hL_ne hbot
  · exact hL_ne_top htop

private lemma ideal_prod_ne_bot {A ι : Type*} [CommRing A] [IsDomain A] (s : Finset ι)
    (I : ι → Ideal A) (hI : ∀ k ∈ s, I k ≠ ⊥) : ∏ k ∈ s, I k ≠ ⊥ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk]
    exact mul_ne_zero (hI k (Finset.mem_insert_self k s))
      (ih fun m hm ↦ hI m (Finset.mem_insert_of_mem hm))

private lemma exists_mem_le_of_prod_le_prime {A ι : Type*} [CommRing A] (s : Finset ι)
    (I : ι → Ideal A) {p : Ideal A} (hp : p.IsPrime) (hprod : ∏ k ∈ s, I k ≤ p) :
    ∃ k ∈ s, I k ≤ p := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty, Ideal.one_eq_top] at hprod
    exact False.elim (hp.ne_top (top_le_iff.mp hprod))
  | insert k s hk ih =>
    rw [Finset.prod_insert hk] at hprod
    rcases hp.mul_le.mp hprod with hk_le | hs_le
    · exact ⟨k, Finset.mem_insert_self k s, hk_le⟩
    · obtain ⟨j, hj, hjp⟩ := ih hs_le
      exact ⟨j, Finset.mem_insert_of_mem hj, hjp⟩

private lemma prod_mem_prod_ideal {A ι : Type*} [CommRing A] (s : Finset ι) (I : ι → Ideal A)
    (f : ι → A) (hf : ∀ k ∈ s, f k ∈ I k) : (∏ k ∈ s, f k) ∈ ∏ k ∈ s, I k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.prod_insert hk]
    exact Ideal.mul_mem_mul (hf k (Finset.mem_insert_self k s))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end Helpers

/-! ### 2. Theorem 1.2 (`\label{1Jan20}`): Local-global simplicity for $\mathcal{D}(A)$ -/

section Theorem1Jan20

/-- **Theorem 1.2 (`\label{1Jan20}`), Ore localization form**: $\mathcal{D}(A)$ is simple iff
$\mathcal{D}(A)_{\mathfrak{m}}$ is simple for every maximal ideal $\mathfrak{m}$ containing the
Jacobian ideal $\mathfrak{a}_r$. -/
theorem isSimpleRing_diffOpSubalgebra_iff_forall_maximal_ore {K A : Type*} [Field K]
    [PerfectField K] [CommRing A] [IsDomain A] [Algebra K A] [Algebra.EssFiniteType K A] :
    IsSimpleRing (diffOpSubalgebra K A) ↔
      ∀ (m : Ideal A) [m.IsMaximal], jacobianIdeal K A ≤ m →
        let _ := oreSetSubalgSubmonoid (K := K) (A := A) range_lmul_le_diffOpSubalgebra le_rfl
          m.primeCompl_le_nonZeroDivisors
        IsSimpleRing ((diffOpSubalgebra K A)[(diffOpSubmonoid K A m.primeCompl)⁻¹]) := by
  classical
  refine ⟨fun hsimp m hm _ ↦ ?_, fun hloc ↦ ?_⟩
  · let _ := oreSetSubalgSubmonoid (K := K) (A := A) range_lmul_le_diffOpSubalgebra le_rfl
      m.primeCompl_le_nonZeroDivisors
    exact isSimpleRing_oreLocalization
      (isMultiplicativeSet_subalgSubmonoid range_lmul_le_diffOpSubalgebra
        m.primeCompl_le_nonZeroDivisors)
  · have _ : Nontrivial (diffOpSubalgebra K A) := nontrivial_subalg range_lmul_le_diffOpSubalgebra
    refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ or_iff_not_imp_left.mpr fun hI ↦ ?_
    by_contra hne_top
    let ι := diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra
    let I₀ : Ideal A := (I.comap ι.toRingHom).asIdeal
    have hI₀_ne_top : I₀ ≠ ⊤ := by
      intro htop
      apply hne_top
      rw [← TwoSidedIdeal.one_mem_iff]
      have h1 : (1 : A) ∈ I₀ := htop ▸ Submodule.mem_top
      rwa [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap, map_one] at h1
    obtain ⟨m, hm, hI₀m⟩ := Ideal.exists_le_maximal I₀ hI₀_ne_top
    obtain ⟨i, _, hjac⟩ := exists_jacobianIdeal_pow_le_of_ideal_ne_bot hI
    have hjac_m : jacobianIdeal K A ≤ m := hm.isPrime.le_of_pow_le (hjac.trans hI₀m)
    have hnot := not_isSimpleRing_ore_of_comap_le_prime range_lmul_le_diffOpSubalgebra le_rfl
      hI hI₀m
    exact hnot (hloc m hjac_m)

/-- **Theorem 1.2 (`\label{1Jan20}`)**: $\mathcal{D}(A)$ is simple iff
$\mathcal{D}(A_{\mathfrak{m}})$ is simple for every maximal ideal $\mathfrak{m}$ of $A$
containing the Jacobian ideal $\mathfrak{a}_r$. -/
theorem isSimpleRing_diffOpSubalgebra_iff_forall_maximal_atPrime {K A : Type*} [Field K]
    [PerfectField K] [CommRing A] [IsDomain A] [Algebra K A] [Algebra.EssFiniteType K A] :
    IsSimpleRing (diffOpSubalgebra K A) ↔
      ∀ (m : Ideal A) [m.IsMaximal], jacobianIdeal K A ≤ m →
        IsSimpleRing (diffOpSubalgebra K (Localization.AtPrime m)) := by
  rw [isSimpleRing_diffOpSubalgebra_iff_forall_maximal_ore]
  refine forall₃_congr fun m hm _ ↦ ?_
  let _ := oreSetSubalgSubmonoid (K := K) (A := A) range_lmul_le_diffOpSubalgebra le_rfl
    m.primeCompl_le_nonZeroDivisors
  let e : (diffOpSubalgebra K A)[(diffOpSubmonoid K A m.primeCompl)⁻¹] ≃ₐ[K]
      diffOpSubalgebra K (Localization.AtPrime m) :=
    diffOpOreAlgEquiv (Localization.AtPrime m) m.primeCompl m.primeCompl_le_nonZeroDivisors
  exact ⟨fun h ↦ IsSimpleRing.of_ringEquiv e.toRingEquiv h,
    fun h ↦ IsSimpleRing.of_ringEquiv e.symm.toRingEquiv h⟩

end Theorem1Jan20

/-! ### 3. Theorem 1.10 (`\label{27Dec19}`): Simplicity criterion for essential subalgebras -/

section Theorem27Dec19

private lemma span_mem_list_triple {R A : Type*} [Ring R] [Semiring A] (ι : A →+* R)
    (a : Ideal A) {x : R} (hx : x ∈ TwoSidedIdeal.span (ι '' (a : Set A))) :
    ∃ L : List (R × A × R), (∀ t ∈ L, t.2.1 ∈ a) ∧
      x = (L.map fun t ↦ t.1 * ι t.2.1 * t.2.2).sum := by
  induction hx using TwoSidedIdeal.span_induction with
  | mem _ hmem =>
    obtain ⟨u, hu, rfl⟩ := hmem
    exact ⟨[(1, u, 1)], fun t ht ↦ by simp only [List.mem_singleton] at ht; exact ht ▸ hu, by simp⟩
  | zero => exact ⟨[], fun _ h ↦ by simp at h, by simp⟩
  | add _ _ _ _ ih1 ih2 =>
    obtain ⟨L₁, hL₁, rfl⟩ := ih1; obtain ⟨L₂, hL₂, rfl⟩ := ih2
    exact ⟨L₁ ++ L₂, fun t ht ↦ (List.mem_append.mp ht).elim (hL₁ t) (hL₂ t),
      by simp [List.map_append, List.sum_append]⟩
  | neg _ _ ih =>
    obtain ⟨L, hL, rfl⟩ := ih
    refine ⟨L.map fun t ↦ (-t.1, t.2.1, t.2.2), fun t ht ↦ ?_, ?_⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht; exact hL s hs
    · generalize L = M; induction M with
      | nil => simp
      | cons t M ihM => simp only [List.map_cons, List.sum_cons, neg_add, ← ihM, neg_mul]
  | left_absorb P _ _ ih =>
    obtain ⟨L, hL, rfl⟩ := ih
    refine ⟨L.map fun t ↦ (P * t.1, t.2.1, t.2.2), fun t ht ↦ ?_, ?_⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht; exact hL s hs
    · generalize L = M; induction M with
      | nil => simp
      | cons t M ihM =>
        simp only [List.map_cons, List.sum_cons]; rw [mul_add, ← ihM]; simp only [mul_assoc]
  | right_absorb Q _ _ ih =>
    obtain ⟨L, hL, rfl⟩ := ih
    refine ⟨L.map fun t ↦ (t.1, t.2.1, t.2.2 * Q), fun t ht ↦ ?_, ?_⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht; exact hL s hs
    · generalize L = M; induction M with
      | nil => simp
      | cons t M ihM =>
        simp only [List.map_cons, List.sum_cons]; rw [add_mul, ← ihM, mul_assoc, mul_assoc]

private lemma isSimpleRing_diffOpSubalgebra_of_isSimpleRing_subalg {K A : Type*} [Field K]
    [CommRing A] [IsDomain A] [Algebra K A] {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (hRD : R ≤ diffOpSubalgebra K A)
    (hsimp : IsSimpleRing R) :
    IsSimpleRing (diffOpSubalgebra K A) := by
  have _ : Nontrivial (diffOpSubalgebra K A) := nontrivial_subalg range_lmul_le_diffOpSubalgebra
  refine IsSimpleRing.of_eq_bot_or_eq_top fun I ↦ or_iff_not_imp_left.mpr fun hI ↦ ?_
  let ι_D := diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra
  let inc := Subalgebra.inclusion hRD
  have hI₀ := (diffOp_ideal_zero_ne_bot hI).1
  obtain ⟨a, haI₀, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI₀
  have hJ_ne : I.comap inc.toRingHom ≠ ⊥ := by
    intro hbot
    let ι_R := diffOpSubalgebraMap (K := K) (A := A) hAR
    have hmem : ι_R a ∈ I.comap inc.toRingHom := by
      rw [TwoSidedIdeal.mem_comap]
      change ι_D a ∈ I
      rwa [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap] at haI₀
    have h0 : ι_R a = 0 := (TwoSidedIdeal.mem_bot _).mp (hbot ▸ hmem)
    exact ha0 (diffOpSubalgebraMap_injective hAR (h0.trans (map_zero ι_R).symm))
  have hJ_top : I.comap inc.toRingHom = ⊤ :=
    ((isSimpleRing_iff _).mp hsimp).eq_bot_or_eq_top _ |>.resolve_left hJ_ne
  rw [← TwoSidedIdeal.one_mem_iff]
  have h1 : (1 : R) ∈ I.comap inc.toRingHom := hJ_top ▸ TwoSidedIdeal.mem_top _
  rwa [TwoSidedIdeal.mem_comap, map_one] at h1

private lemma isSimpleRing_subalgebra_of_quotAnn_mul {K A : Type*} [Field K] [CommRing A]
    [IsDomain A] [Algebra K A] {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (hRD : R ≤ diffOpSubalgebra K A)
    (hD : IsSimpleRing (diffOpSubalgebra K A))
    (hspan : ∀ i ≥ 1, TwoSidedIdeal.span
      ((diffOpSubalgebraMap hAR) '' ((leftQuotAnn hAR i * rightQuotAnn hAR i : Ideal A) : Set A)) =
        ⊤) :
    IsSimpleRing R := by
  have _ : Nontrivial R := nontrivial_subalg hAR
  refine IsSimpleRing.of_eq_bot_or_eq_top fun J ↦ or_iff_not_imp_left.mpr fun hJ ↦ ?_
  let ι_D := diffOpSubalgebraMap (K := K) (A := A) range_lmul_le_diffOpSubalgebra
  let ι_R := diffOpSubalgebraMap (K := K) (A := A) hAR
  obtain ⟨ha_ne, -, -⟩ := diffOpSubalgebra_ideal_zero_ne_bot hAR hRD hJ
  let a : Ideal A := (J.comap ι_R.toRingHom).asIdeal
  have hD_top : TwoSidedIdeal.span (ι_D '' (a : Set A)) = ⊤ :=
    twoSidedIdeal_span_image_eq_top_of_isSimpleRing range_lmul_le_diffOpSubalgebra hD ha_ne
  have h1_span : (1 : diffOpSubalgebra K A) ∈ TwoSidedIdeal.span (ι_D '' (a : Set A)) :=
    hD_top ▸ TwoSidedIdeal.mem_top _
  obtain ⟨L, hLa, hL1⟩ := span_mem_list_triple ι_D.toRingHom a h1_span
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hL1
  have hex_i : ∃ i ≥ 1, ∀ t ∈ L,
      (t.1 : Module.End K A) ∈ diffOpFiltration K A i ∧
        (t.2.2 : Module.End K A) ∈ diffOpFiltration K A i := by
    clear hL1
    induction L with
    | nil => exact ⟨1, le_rfl, fun _ h ↦ by simp at h⟩
    | cons t L ih =>
      obtain ⟨i, hi1, hiL⟩ := ih fun s hs ↦ hLa s (List.mem_cons_of_mem _ hs)
      obtain ⟨p, hp⟩ := (mem_diffOpSubalgebra_iff K A).mp t.1.2
      obtain ⟨q, hq⟩ := (mem_diffOpSubalgebra_iff K A).mp t.2.2.2
      refine ⟨max i (max p q), le_trans hi1 (le_max_left _ _), fun s hs ↦ ?_⟩
      rcases List.mem_cons.mp hs with rfl | hsL
      · exact ⟨TauCeti.differentialOperators_mono
            (le_trans (le_max_left p q) (le_max_right i _)) hp,
          TauCeti.differentialOperators_mono
            (le_trans (le_max_right p q) (le_max_right i _)) hq⟩
      · exact ⟨TauCeti.differentialOperators_mono (le_max_left _ _) (hiL s hsL).1,
          TauCeti.differentialOperators_mono (le_max_left _ _) (hiL s hsL).2⟩
  obtain ⟨i, hi1, hiL⟩ := hex_i
  have hmul_le : leftQuotAnn hAR i * rightQuotAnn hAR i ≤ a := by
    rw [Ideal.mul_le]
    intro b hb c hc
    rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap]
    have hterms : ∀ (M : List (diffOpSubalgebra K A × A × diffOpSubalgebra K A)),
        (∀ t ∈ M, t.2.1 ∈ a ∧ (t.1 : Module.End K A) ∈ diffOpFiltration K A i ∧
          (t.2.2 : Module.End K A) ∈ diffOpFiltration K A i) →
        ∃ hmem : (ι_D b * (M.map fun t ↦ t.1 * ι_D t.2.1 * t.2.2).sum * ι_D c : Module.End K A) ∈
          R, (⟨_, hmem⟩ : R) ∈ J := by
      intro M hM
      induction M with
      | nil =>
        refine ⟨by simp, ?_⟩
        convert J.zero_mem using 1
        ext; simp
      | cons t M ihM =>
        have ht := hM t List.mem_cons_self
        obtain ⟨hM_mem, hMJ⟩ := ihM fun s hs ↦ hM s (List.mem_cons_of_mem _ hs)
        have hbt : (ι_D b * t.1 : Module.End K A) ∈ R := (mem_leftQuotAnn_iff.mp hb) t.1.1 ht.2.1
        have htc : (t.2.2 * ι_D c : Module.End K A) ∈ R :=
          (mem_rightQuotAnn_iff.mp hc) t.2.2.1 ht.2.2
        let P' : R := ⟨(ι_D b * t.1 : Module.End K A), hbt⟩
        let Q' : R := ⟨(t.2.2 * ι_D c : Module.End K A), htc⟩
        have ha_mem : ι_R t.2.1 ∈ J := by
          have := ht.1
          rwa [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap] at this
        have hterm_J : P' * ι_R t.2.1 * Q' ∈ J :=
          J.mul_mem_right _ Q' (J.mul_mem_left P' _ ha_mem)
        have hsum_eq : (ι_D b * ((t :: M).map fun t ↦ t.1 * ι_D t.2.1 * t.2.2).sum * ι_D c :
            Module.End K A) = ((P' * ι_R t.2.1 * Q' : R) : Module.End K A) +
            (ι_D b * (M.map fun t ↦ t.1 * ι_D t.2.1 * t.2.2).sum * ι_D c : Module.End K A) := by
          simp only [List.map_cons, List.sum_cons, Subalgebra.coe_add, Subalgebra.coe_mul,
            mul_add, add_mul, coe_diffOpSubalgebraMap_apply, P', Q', ι_R, ι_D, mul_assoc]
        refine ⟨hsum_eq.symm ▸ R.add_mem (P' * ι_R t.2.1 * Q').2 hM_mem, ?_⟩
        convert J.add_mem hterm_J hMJ using 1
        exact Subtype.ext hsum_eq
    obtain ⟨hmem, hJmem⟩ := hterms L fun t ht ↦ ⟨hLa t ht, hiL t ht⟩
    have heq : (ι_R (b * c) : Module.End K A) =
        (ι_D b * (L.map fun t ↦ t.1 * ι_D t.2.1 * t.2.2).sum * ι_D c : Module.End K A) := by
      rw [← hL1, Subalgebra.coe_one, mul_one,
        coe_diffOpSubalgebraMap_apply, coe_diffOpSubalgebraMap_apply,
        coe_diffOpSubalgebraMap_apply, map_mul]
    convert hJmem using 1
    exact Subtype.ext heq
  have hle : TwoSidedIdeal.span (ι_R '' ((leftQuotAnn hAR i * rightQuotAnn hAR i : Ideal A) :
      Set A)) ≤ J := by
    rw [TwoSidedIdeal.span_le]
    rintro _ ⟨x, hx, rfl⟩
    have hx' := hmul_le hx
    rwa [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap] at hx'
  exact eq_top_iff.mpr (hspan i hi1 ▸ hle)

/-- **Theorem 1.10 (`\label{27Dec19}`)**: 7-way simplicity criterion for an essential subalgebra
$A \subseteq R \subseteq \mathcal{D}(A)$. -/
theorem isSimpleRing_subalgebra_tfae_27Dec19 {K A : Type*} [Field K] [PerfectField K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.EssFiniteType K A]
    {R : Subalgebra K (Module.End K A)} (hAR : (Algebra.lmul K A).range ≤ R)
    (hRD : R ≤ diffOpSubalgebra K A)
    (hEss : TauCeti.IsEssential (subalgLeftSubmodule hAR hRD)) :
    List.TFAE
      [IsSimpleRing R,
       ∀ i ≥ 1, TwoSidedIdeal.span ((diffOpSubalgebraMap (K := K) range_lmul_le_diffOpSubalgebra) ''
           ((jacobianIdeal K A ^ i : Ideal A) : Set A)) = ⊤ ∧
         TwoSidedIdeal.span ((diffOpSubalgebraMap hAR) ''
           ((leftQuotAnn hAR i * rightQuotAnn hAR i : Ideal A) : Set A)) = ⊤,
       IsSimpleRing (diffOpSubalgebra K A) ∧
         ∀ i ≥ 1, TwoSidedIdeal.span ((diffOpSubalgebraMap hAR) ''
           ((leftQuotAnn hAR i * rightQuotAnn hAR i : Ideal A) : Set A)) = ⊤,
       (∀ i ≥ 1, TwoSidedIdeal.span
           ((diffOpSubalgebraMap (K := K) range_lmul_le_diffOpSubalgebra) ''
             ((jacobianIdeal K A ^ i : Ideal A) : Set A)) = ⊤) ∧
         TwoSidedIdeal.span ((diffOpSubalgebraMap hAR) ''
           ((leftQuotAnn hAR 1 ^ 2 : Ideal A) : Set A)) = ⊤ ∧
         ∀ i ≥ 2, TwoSidedIdeal.span ((diffOpSubalgebraMap hAR) ''
           (((∏ j ∈ Finset.Ico 1 i, leftQuotAnn hAR j) * leftQuotAnn hAR i ^ 2 : Ideal A) :
             Set A)) = ⊤,
       IsSimpleRing (diffOpSubalgebra K A) ∧
         TwoSidedIdeal.span ((diffOpSubalgebraMap hAR) ''
           ((leftQuotAnn hAR 1 ^ 2 : Ideal A) : Set A)) = ⊤ ∧
         ∀ i ≥ 2, TwoSidedIdeal.span ((diffOpSubalgebraMap hAR) ''
           (((∏ j ∈ Finset.Ico 1 i, leftQuotAnn hAR j) * leftQuotAnn hAR i ^ 2 : Ideal A) :
             Set A)) = ⊤,
       (∀ i ≥ 1, TwoSidedIdeal.span
           ((diffOpSubalgebraMap (K := K) range_lmul_le_diffOpSubalgebra) ''
             ((jacobianIdeal K A ^ i : Ideal A) : Set A)) = ⊤) ∧
         TwoSidedIdeal.span ((diffOpSubalgebraMap hAR) ''
           ((rightQuotAnn hAR 1 ^ 2 : Ideal A) : Set A)) = ⊤ ∧
         ∀ i ≥ 2, TwoSidedIdeal.span ((diffOpSubalgebraMap hAR) ''
           (((∏ j ∈ Finset.Ico 1 i, rightQuotAnn hAR j) * rightQuotAnn hAR i ^ 2 : Ideal A) :
             Set A)) = ⊤,
       IsSimpleRing (diffOpSubalgebra K A) ∧
         TwoSidedIdeal.span ((diffOpSubalgebraMap hAR) ''
           ((rightQuotAnn hAR 1 ^ 2 : Ideal A) : Set A)) = ⊤ ∧
         ∀ i ≥ 2, TwoSidedIdeal.span ((diffOpSubalgebraMap hAR) ''
           (((∏ j ∈ Finset.Ico 1 i, rightQuotAnn hAR j) * rightQuotAnn hAR i ^ 2 : Ideal A) :
             Set A)) = ⊤] := by
  have hb_ne : ∀ i : ℕ, leftQuotAnn hAR i ≠ ⊥ := fun i ↦
    (leftQuotAnn_and_rightQuotAnn_ne_bot_of_isEssential_subalg hAR hRD hEss i).2.1
  have hc_ne : ∀ i : ℕ, rightQuotAnn hAR i ≠ ⊥ := fun i ↦
    (leftQuotAnn_and_rightQuotAnn_ne_bot_of_isEssential_subalg hAR hRD hEss i).2.2
  have hjac := isSimpleRing_diffOpSubalgebra_iff_forall_jacobianIdeal_pow (K := K) (A := A)
  tfae_have 2 ↔ 3 :=
    ⟨fun h ↦ ⟨hjac.mpr fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩,
      fun ⟨h1, h2⟩ i hi ↦ ⟨hjac.mp h1 i hi, h2 i hi⟩⟩
  tfae_have 4 ↔ 5 := by rw [hjac]
  tfae_have 6 ↔ 7 := by rw [hjac]
  tfae_have 1 → 3 := fun hsimp ↦
    ⟨isSimpleRing_diffOpSubalgebra_of_isSimpleRing_subalg hAR hRD hsimp, fun i _ ↦
      twoSidedIdeal_span_image_eq_top_of_isSimpleRing hAR hsimp
        (mul_ne_zero (hb_ne i) (hc_ne i))⟩
  tfae_have 1 → 5 := fun hsimp ↦
    ⟨isSimpleRing_diffOpSubalgebra_of_isSimpleRing_subalg hAR hRD hsimp,
      twoSidedIdeal_span_image_eq_top_of_isSimpleRing hAR hsimp
        (by rw [sq]; exact mul_ne_zero (hb_ne 1) (hb_ne 1)),
      fun i _ ↦ twoSidedIdeal_span_image_eq_top_of_isSimpleRing hAR hsimp
        (mul_ne_zero (ideal_prod_ne_bot _ _ fun j _ ↦ hb_ne j)
          (by rw [sq]; exact mul_ne_zero (hb_ne i) (hb_ne i)))⟩
  tfae_have 1 → 7 := fun hsimp ↦
    ⟨isSimpleRing_diffOpSubalgebra_of_isSimpleRing_subalg hAR hRD hsimp,
      twoSidedIdeal_span_image_eq_top_of_isSimpleRing hAR hsimp
        (by rw [sq]; exact mul_ne_zero (hc_ne 1) (hc_ne 1)),
      fun i _ ↦ twoSidedIdeal_span_image_eq_top_of_isSimpleRing hAR hsimp
        (mul_ne_zero (ideal_prod_ne_bot _ _ fun j _ ↦ hc_ne j)
          (by rw [sq]; exact mul_ne_zero (hc_ne i) (hc_ne i)))⟩
  tfae_have 5 → 3 := by
    rintro ⟨hD, h1, hge2⟩
    refine ⟨hD, fun i hi ↦ ?_⟩
    have hsub : (∏ j ∈ Finset.Ico 1 i, leftQuotAnn hAR j) * leftQuotAnn hAR i ^ 2 ≤
        leftQuotAnn hAR i * rightQuotAnn hAR i := by
      have hic : insert i (Finset.Ico 1 i) = Finset.Icc 1 i := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_Icc]; omega
      have hprod : (∏ j ∈ Finset.Ico 1 i, leftQuotAnn hAR j) * leftQuotAnn hAR i ≤
          rightQuotAnn hAR i := by
        rw [mul_comm, ← Finset.prod_insert (by simp : i ∉ Finset.Ico 1 i), hic]
        exact prod_leftQuotAnn_le_rightQuotAnn hAR i
      rw [sq, ← mul_assoc, mul_comm (leftQuotAnn hAR i) (rightQuotAnn hAR i)]
      exact mul_le_mul_left hprod (leftQuotAnn hAR i)
    have hspan_i : TwoSidedIdeal.span ((diffOpSubalgebraMap hAR) ''
        (((∏ j ∈ Finset.Ico 1 i, leftQuotAnn hAR j) * leftQuotAnn hAR i ^ 2 : Ideal A) :
          Set A)) = ⊤ := by
      rcases eq_or_lt_of_le hi with rfl | hgt
      · simpa using h1
      · exact hge2 i hgt
    exact eq_top_iff.mpr (hspan_i ▸ TwoSidedIdeal.span_mono (Set.image_mono hsub))
  tfae_have 7 → 3 := by
    rintro ⟨hD, h1, hge2⟩
    refine ⟨hD, fun i hi ↦ ?_⟩
    have hsub : (∏ j ∈ Finset.Ico 1 i, rightQuotAnn hAR j) * rightQuotAnn hAR i ^ 2 ≤
        leftQuotAnn hAR i * rightQuotAnn hAR i := by
      have hic : insert i (Finset.Ico 1 i) = Finset.Icc 1 i := by
        ext k; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_Icc]; omega
      have hprod : (∏ j ∈ Finset.Ico 1 i, rightQuotAnn hAR j) * rightQuotAnn hAR i ≤
          leftQuotAnn hAR i := by
        rw [mul_comm, ← Finset.prod_insert (by simp : i ∉ Finset.Ico 1 i), hic]
        exact prod_rightQuotAnn_le_leftQuotAnn hAR i
      rw [sq, ← mul_assoc, mul_comm _ (rightQuotAnn hAR i),
        mul_comm (leftQuotAnn hAR i) (rightQuotAnn hAR i)]
      exact mul_le_mul_right hprod (rightQuotAnn hAR i)
    have hspan_i : TwoSidedIdeal.span ((diffOpSubalgebraMap hAR) ''
        (((∏ j ∈ Finset.Ico 1 i, rightQuotAnn hAR j) * rightQuotAnn hAR i ^ 2 : Ideal A) :
          Set A)) = ⊤ := by
      rcases eq_or_lt_of_le hi with rfl | hgt
      · simpa using h1
      · exact hge2 i hgt
    exact eq_top_iff.mpr (hspan_i ▸ TwoSidedIdeal.span_mono (Set.image_mono hsub))
  tfae_have 3 → 1 := fun ⟨hD, hspan⟩ ↦ isSimpleRing_subalgebra_of_quotAnn_mul hAR hRD hD hspan
  tfae_finish

end Theorem27Dec19

/-! ### 4. Theorem 1.11 (`\label{28Dec19}`): Simplicity via $S^{-1}R = S^{-1}\mathcal{D}(A)$ -/

section Theorem28Dec19

/-- **Theorem 1.11 (`\label{28Dec19}`)**: 7-way simplicity criterion for a subalgebra
$A \subseteq R \subseteq \mathcal{D}(A)$ satisfying $S^{-1} R = S^{-1} \mathcal{D}(A)$. -/
theorem isSimpleRing_subalgebra_tfae_28Dec19 {K A : Type*} [Field K] [PerfectField K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.EssFiniteType K A]
    {R : Subalgebra K (Module.End K A)} (hAR : (Algebra.lmul K A).range ≤ R)
    (hRD : R ≤ diffOpSubalgebra K A) (S : Submonoid A) (hS : S ≤ nonZeroDivisors A)
    [OreLocalization.OreSet (subalgSubmonoid hAR S)]
    [OreLocalization.OreSet (diffOpSubmonoid K A S)]
    (hsurj : Function.Surjective (subalgOreToDiffOpOreAlgHom hAR hRD S))
    (s t : ℕ → A) (hsS : ∀ i ≥ 1, s i ∈ S) (htS : ∀ i ≥ 1, t i ∈ S)
    (hsb : ∀ i ≥ 1, s i ∈ leftQuotAnn hAR i) (htc : ∀ i ≥ 1, t i ∈ rightQuotAnn hAR i) :
    List.TFAE
      [IsSimpleRing R,
       ∀ i ≥ 1, TwoSidedIdeal.span ((diffOpSubalgebraMap (K := K) range_lmul_le_diffOpSubalgebra) ''
           ((jacobianIdeal K A ^ i : Ideal A) : Set A)) = ⊤ ∧
         TwoSidedIdeal.span {diffOpSubalgebraMap hAR (s i * t i)} = ⊤,
       IsSimpleRing (diffOpSubalgebra K A) ∧
         ∀ i ≥ 1, TwoSidedIdeal.span {diffOpSubalgebraMap hAR (s i * t i)} = ⊤,
       (∀ i ≥ 1, TwoSidedIdeal.span
           ((diffOpSubalgebraMap (K := K) range_lmul_le_diffOpSubalgebra) ''
             ((jacobianIdeal K A ^ i : Ideal A) : Set A)) = ⊤) ∧
         TwoSidedIdeal.span {diffOpSubalgebraMap hAR (s 1 ^ 2)} = ⊤ ∧
         ∀ i ≥ 2, TwoSidedIdeal.span
           {diffOpSubalgebraMap hAR ((∏ j ∈ Finset.Ico 1 i, s j) * s i ^ 2)} = ⊤,
       IsSimpleRing (diffOpSubalgebra K A) ∧
         TwoSidedIdeal.span {diffOpSubalgebraMap hAR (s 1 ^ 2)} = ⊤ ∧
         ∀ i ≥ 2, TwoSidedIdeal.span
           {diffOpSubalgebraMap hAR ((∏ j ∈ Finset.Ico 1 i, s j) * s i ^ 2)} = ⊤,
       (∀ i ≥ 1, TwoSidedIdeal.span
           ((diffOpSubalgebraMap (K := K) range_lmul_le_diffOpSubalgebra) ''
             ((jacobianIdeal K A ^ i : Ideal A) : Set A)) = ⊤) ∧
         TwoSidedIdeal.span {diffOpSubalgebraMap hAR (t 1 ^ 2)} = ⊤ ∧
         ∀ i ≥ 2, TwoSidedIdeal.span
           {diffOpSubalgebraMap hAR ((∏ j ∈ Finset.Ico 1 i, t j) * t i ^ 2)} = ⊤,
       IsSimpleRing (diffOpSubalgebra K A) ∧
         TwoSidedIdeal.span {diffOpSubalgebraMap hAR (t 1 ^ 2)} = ⊤ ∧
         ∀ i ≥ 2, TwoSidedIdeal.span
           {diffOpSubalgebraMap hAR ((∏ j ∈ Finset.Ico 1 i, t j) * t i ^ 2)} = ⊤] := by
  have hEss : TauCeti.IsEssential (subalgLeftSubmodule hAR hRD) :=
    (isEssential_subalg_of_surjective_subalgOreToDiffOpOreAlgHom hAR hRD hS hsurj).1
  have h27 := isSimpleRing_subalgebra_tfae_27Dec19 hAR hRD hEss
  have h13 := h27.out 1 3
  have h15 := h27.out 1 5
  have h17 := h27.out 1 7
  have hjac := isSimpleRing_diffOpSubalgebra_iff_forall_jacobianIdeal_pow (K := K) (A := A)
  have hs0 : ∀ i ≥ 1, s i ≠ 0 := fun i hi ↦ mem_nonZeroDivisors_iff_ne_zero.mp (hS (hsS i hi))
  have ht0 : ∀ i ≥ 1, t i ≠ 0 := fun i hi ↦ mem_nonZeroDivisors_iff_ne_zero.mp (hS (htS i hi))
  have hspan_ne_zero : IsSimpleRing R → ∀ x : A, x ≠ 0 →
      TwoSidedIdeal.span {diffOpSubalgebraMap hAR x} = ⊤ := fun hsimp x hx ↦ by
    have hne : TwoSidedIdeal.span {diffOpSubalgebraMap hAR x} ≠ ⊥ := by
      intro hbot
      have h0 : diffOpSubalgebraMap hAR x = 0 :=
        (TwoSidedIdeal.mem_bot _).mp (hbot ▸ TwoSidedIdeal.subset_span (Set.mem_singleton _))
      exact hx (diffOpSubalgebraMap_injective hAR (h0.trans (map_zero _).symm))
    exact ((isSimpleRing_iff _).mp hsimp).eq_bot_or_eq_top _ |>.resolve_left hne
  tfae_have 2 ↔ 3 :=
    ⟨fun h ↦ ⟨hjac.mpr fun i hi ↦ (h i hi).1, fun i hi ↦ (h i hi).2⟩,
      fun ⟨h1, h2⟩ i hi ↦ ⟨hjac.mp h1 i hi, h2 i hi⟩⟩
  tfae_have 4 ↔ 5 := by rw [hjac]
  tfae_have 6 ↔ 7 := by rw [hjac]
  tfae_have 1 → 3 := fun hsimp ↦
    ⟨(h13.mp hsimp).1, fun i hi ↦
      hspan_ne_zero hsimp _ (mul_ne_zero (hs0 i hi) (ht0 i hi))⟩
  tfae_have 1 → 5 := fun hsimp ↦
    ⟨(h13.mp hsimp).1,
      hspan_ne_zero hsimp _ (pow_ne_zero 2 (hs0 1 le_rfl)),
      fun i hi ↦ hspan_ne_zero hsimp _
        (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj ↦
          hs0 j (Finset.mem_Ico.mp hj).1) (pow_ne_zero 2 (hs0 i (by omega))))⟩
  tfae_have 1 → 7 := fun hsimp ↦
    ⟨(h13.mp hsimp).1,
      hspan_ne_zero hsimp _ (pow_ne_zero 2 (ht0 1 le_rfl)),
      fun i hi ↦ hspan_ne_zero hsimp _
        (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j hj ↦
          ht0 j (Finset.mem_Ico.mp hj).1) (pow_ne_zero 2 (ht0 i (by omega))))⟩
  tfae_have 3 → 1 := by
    rintro ⟨hD, hspan⟩
    refine h13.mpr ⟨hD, fun i hi ↦ eq_top_iff.mpr ?_⟩
    rw [← hspan i hi, TwoSidedIdeal.span_le, Set.singleton_subset_iff]
    exact TwoSidedIdeal.subset_span ⟨s i * t i, Ideal.mul_mem_mul (hsb i hi) (htc i hi), rfl⟩
  tfae_have 5 → 1 := by
    rintro ⟨hD, h1, hge2⟩
    refine h15.mpr ⟨hD, eq_top_iff.mpr ?_, fun i hi ↦ eq_top_iff.mpr ?_⟩
    · rw [← h1, TwoSidedIdeal.span_le, Set.singleton_subset_iff]
      exact TwoSidedIdeal.subset_span ⟨s 1 ^ 2, Ideal.pow_mem_pow (hsb 1 le_rfl) 2, rfl⟩
    · rw [← hge2 i hi, TwoSidedIdeal.span_le, Set.singleton_subset_iff]
      exact TwoSidedIdeal.subset_span ⟨(∏ j ∈ Finset.Ico 1 i, s j) * s i ^ 2,
        Ideal.mul_mem_mul
          (prod_mem_prod_ideal _ _ s fun j hj ↦ hsb j (Finset.mem_Ico.mp hj).1)
          (Ideal.pow_mem_pow (hsb i (by omega)) 2), rfl⟩
  tfae_have 7 → 1 := by
    rintro ⟨hD, h1, hge2⟩
    refine h17.mpr ⟨hD, eq_top_iff.mpr ?_, fun i hi ↦ eq_top_iff.mpr ?_⟩
    · rw [← h1, TwoSidedIdeal.span_le, Set.singleton_subset_iff]
      exact TwoSidedIdeal.subset_span ⟨t 1 ^ 2, Ideal.pow_mem_pow (htc 1 le_rfl) 2, rfl⟩
    · rw [← hge2 i hi, TwoSidedIdeal.span_le, Set.singleton_subset_iff]
      exact TwoSidedIdeal.subset_span ⟨(∏ j ∈ Finset.Ico 1 i, t j) * t i ^ 2,
        Ideal.mul_mem_mul
          (prod_mem_prod_ideal _ _ t fun j hj ↦ htc j (Finset.mem_Ico.mp hj).1)
          (Ideal.pow_mem_pow (htc i (by omega)) 2), rfl⟩
  tfae_finish

end Theorem28Dec19

/-! ### 5. Theorem 1.12 (`\label{8Jan20}`): Local-global simplicity for essential subalgebras -/

section Theorem8Jan20

private lemma exists_maximal_not_isSimpleRing_ore_of_span_ne_top {K A : Type*} [CommRing K]
    [CommRing A] [IsDomain A] [Algebra K A] {R : Subalgebra K (Module.End K A)}
    (hAR : (Algebra.lmul K A).range ≤ R) (hRD : R ≤ diffOpSubalgebra K A) {B : Ideal A}
    (hB_ne : B ≠ ⊥)
    (hspan : TwoSidedIdeal.span ((diffOpSubalgebraMap hAR) '' (B : Set A)) ≠ ⊤) :
    ∃ (m : Ideal A) (_ : m.IsMaximal), B ≤ m ∧
      let _ := oreSetSubalgSubmonoid hAR hRD m.primeCompl_le_nonZeroDivisors
      ¬ IsSimpleRing R[(subalgSubmonoid hAR m.primeCompl)⁻¹] := by
  let ι := diffOpSubalgebraMap hAR
  let J := TwoSidedIdeal.span (ι '' (B : Set A))
  have hJ_ne : J ≠ ⊥ := by
    intro hbot
    obtain ⟨x, hxB, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hB_ne
    have h0 : ι x = 0 :=
      (TwoSidedIdeal.mem_bot _).mp (hbot ▸ TwoSidedIdeal.subset_span ⟨x, hxB, rfl⟩)
    exact hx0 (diffOpSubalgebraMap_injective hAR (h0.trans (map_zero _).symm))
  let a : Ideal A := (J.comap ι.toRingHom).asIdeal
  have ha_ne_top : a ≠ ⊤ := by
    intro htop
    apply hspan
    rw [← TwoSidedIdeal.one_mem_iff]
    have h1 : (1 : A) ∈ a := htop ▸ Submodule.mem_top
    rwa [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap, map_one] at h1
  obtain ⟨m, hm, ham⟩ := Ideal.exists_le_maximal a ha_ne_top
  have hBm : B ≤ m := fun x hx ↦ ham (by
    rw [TwoSidedIdeal.mem_asIdeal, TwoSidedIdeal.mem_comap]
    exact TwoSidedIdeal.subset_span ⟨x, hx, rfl⟩)
  exact ⟨m, hm, hBm, not_isSimpleRing_ore_of_comap_le_prime hAR hRD hJ_ne ham⟩

/-- **Theorem 1.12 (`\label{8Jan20}`)**: 5-way local-global simplicity criterion for an essential
subalgebra $A \subseteq R \subseteq \mathcal{D}(A)$. -/
theorem isSimpleRing_subalgebra_tfae_8Jan20 {K A : Type*} [Field K] [PerfectField K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.EssFiniteType K A]
    {R : Subalgebra K (Module.End K A)} (hAR : (Algebra.lmul K A).range ≤ R)
    (hRD : R ≤ diffOpSubalgebra K A)
    (hEss : TauCeti.IsEssential (subalgLeftSubmodule hAR hRD)) :
    List.TFAE
      [IsSimpleRing R,
       IsSimpleRing (diffOpSubalgebra K A) ∧
         ∀ (m : Ideal A) [m.IsMaximal], (∃ i ≥ 1, leftQuotAnn hAR i ≤ m) →
           let _ := oreSetSubalgSubmonoid hAR hRD m.primeCompl_le_nonZeroDivisors
           IsSimpleRing R[(subalgSubmonoid hAR m.primeCompl)⁻¹],
       (∀ (n : Ideal A) [n.IsMaximal], jacobianIdeal K A ≤ n →
           IsSimpleRing (diffOpSubalgebra K (Localization.AtPrime n))) ∧
         ∀ (m : Ideal A) [m.IsMaximal], (∃ i ≥ 1, leftQuotAnn hAR i ≤ m) →
           let _ := oreSetSubalgSubmonoid hAR hRD m.primeCompl_le_nonZeroDivisors
           IsSimpleRing R[(subalgSubmonoid hAR m.primeCompl)⁻¹],
       IsSimpleRing (diffOpSubalgebra K A) ∧
         ∀ (m : Ideal A) [m.IsMaximal], (∃ i ≥ 1, rightQuotAnn hAR i ≤ m) →
           let _ := oreSetSubalgSubmonoid hAR hRD m.primeCompl_le_nonZeroDivisors
           IsSimpleRing R[(subalgSubmonoid hAR m.primeCompl)⁻¹],
       (∀ (n : Ideal A) [n.IsMaximal], jacobianIdeal K A ≤ n →
           IsSimpleRing (diffOpSubalgebra K (Localization.AtPrime n))) ∧
         ∀ (m : Ideal A) [m.IsMaximal], (∃ i ≥ 1, rightQuotAnn hAR i ≤ m) →
           let _ := oreSetSubalgSubmonoid hAR hRD m.primeCompl_le_nonZeroDivisors
           IsSimpleRing R[(subalgSubmonoid hAR m.primeCompl)⁻¹]] := by
  have h27 := isSimpleRing_subalgebra_tfae_27Dec19 hAR hRD hEss
  have h13 := h27.out 1 3
  have h15 := h27.out 1 5
  have h17 := h27.out 1 7
  have h12 := isSimpleRing_diffOpSubalgebra_iff_forall_maximal_atPrime (K := K) (A := A)
  have hb_ne : ∀ i : ℕ, leftQuotAnn hAR i ≠ ⊥ := fun i ↦
    (leftQuotAnn_and_rightQuotAnn_ne_bot_of_isEssential_subalg hAR hRD hEss i).2.1
  have hc_ne : ∀ i : ℕ, rightQuotAnn hAR i ≠ ⊥ := fun i ↦
    (leftQuotAnn_and_rightQuotAnn_ne_bot_of_isEssential_subalg hAR hRD hEss i).2.2
  tfae_have 2 ↔ 3 := by rw [h12]
  tfae_have 4 ↔ 5 := by rw [h12]
  tfae_have 1 → 2 := fun hsimp ↦
    ⟨(h13.mp hsimp).1, fun m hm _ ↦ by
      let _ := oreSetSubalgSubmonoid hAR hRD m.primeCompl_le_nonZeroDivisors
      exact isSimpleRing_oreLocalization
        (isMultiplicativeSet_subalgSubmonoid hAR m.primeCompl_le_nonZeroDivisors)⟩
  tfae_have 1 → 4 := fun hsimp ↦
    ⟨(h13.mp hsimp).1, fun m hm _ ↦ by
      let _ := oreSetSubalgSubmonoid hAR hRD m.primeCompl_le_nonZeroDivisors
      exact isSimpleRing_oreLocalization
        (isMultiplicativeSet_subalgSubmonoid hAR m.primeCompl_le_nonZeroDivisors)⟩
  have hloc_imp (f : ℕ → Ideal A) (hf_ne : ∀ i, f i ≠ ⊥)
      (himp : IsSimpleRing (diffOpSubalgebra K A) ∧
        TwoSidedIdeal.span ((diffOpSubalgebraMap hAR) '' ((f 1 ^ 2 : Ideal A) : Set A)) = ⊤ ∧
        (∀ i ≥ 2, TwoSidedIdeal.span ((diffOpSubalgebraMap hAR) ''
          (((∏ j ∈ Finset.Ico 1 i, f j) * f i ^ 2 : Ideal A) : Set A)) = ⊤) → IsSimpleRing R)
      (hD : IsSimpleRing (diffOpSubalgebra K A))
      (hloc : ∀ (m : Ideal A) [m.IsMaximal], (∃ i ≥ 1, f i ≤ m) →
        let _ := oreSetSubalgSubmonoid hAR hRD m.primeCompl_le_nonZeroDivisors
        IsSimpleRing R[(subalgSubmonoid hAR m.primeCompl)⁻¹]) : IsSimpleRing R := by
    by_contra hnot
    by_cases h1 : TwoSidedIdeal.span ((diffOpSubalgebraMap hAR) ''
        ((f 1 ^ 2 : Ideal A) : Set A)) = ⊤
    · have hex_i : ∃ i ≥ 2, TwoSidedIdeal.span ((diffOpSubalgebraMap hAR) ''
          (((∏ j ∈ Finset.Ico 1 i, f j) * f i ^ 2 : Ideal A) : Set A)) ≠ ⊤ := by
        by_contra! hall; exact hnot (himp ⟨hD, h1, hall⟩)
      obtain ⟨i, hi, hi_ne⟩ := hex_i
      have hB_ne : (∏ j ∈ Finset.Ico 1 i, f j) * f i ^ 2 ≠ ⊥ :=
        mul_ne_zero (ideal_prod_ne_bot _ _ fun j _ ↦ hf_ne j)
          (by rw [sq]; exact mul_ne_zero (hf_ne i) (hf_ne i))
      obtain ⟨m, hm, hBm, hnot_ore⟩ :=
        exists_maximal_not_isSimpleRing_ore_of_span_ne_top hAR hRD hB_ne hi_ne
      have hex_k : ∃ k ≥ 1, f k ≤ m := by
        rcases hm.isPrime.mul_le.mp hBm with hprod | hsq
        · obtain ⟨j, hj, hjm⟩ := exists_mem_le_of_prod_le_prime _ _ hm.isPrime hprod
          exact ⟨j, (Finset.mem_Ico.mp hj).1, hjm⟩
        · exact ⟨i, by omega, hm.isPrime.le_of_pow_le hsq⟩
      exact hnot_ore (hloc m hex_k)
    · have hB_ne : f 1 ^ 2 ≠ ⊥ := by rw [sq]; exact mul_ne_zero (hf_ne 1) (hf_ne 1)
      obtain ⟨m, hm, hBm, hnot_ore⟩ :=
        exists_maximal_not_isSimpleRing_ore_of_span_ne_top hAR hRD hB_ne h1
      exact hnot_ore (hloc m ⟨1, le_rfl, hm.isPrime.le_of_pow_le hBm⟩)
  tfae_have 2 → 1 := fun ⟨hD, hloc⟩ ↦ hloc_imp (leftQuotAnn hAR) hb_ne h15.mpr hD hloc
  tfae_have 4 → 1 := fun ⟨hD, hloc⟩ ↦ hloc_imp (rightQuotAnn hAR) hc_ne h17.mpr hD hloc
  tfae_finish

end Theorem8Jan20

/-! ### 6. Proposition 3.5 (`\label{B3Jan20}`): Jacobian power inside $\mathcal{D}(A)_{[0]} * A$ -/

section PropositionB3Jan20

open scoped TensorProduct

/-- **Proposition 3.5 (`\label{B3Jan20}`), conditional form**: whenever
$\mathcal{D}(A)_{[0]} \ne 0$, some positive power of the Jacobian ideal $\mathfrak{a}_r$ is
contained in $\mathcal{D}(A)_{[0]} * A$. -/
theorem exists_jacobianIdeal_pow_le_diffOpAnnOneActIdeal_of_ne_bot {K A : Type*} [Field K]
    [PerfectField K] [CommRing A] [IsDomain A] [Algebra K A] [Algebra.EssFiniteType K A]
    (hne : diffOpAnnOne K A ≠ ⊥) :
    ∃ i ≥ 1, jacobianIdeal K A ^ i ≤ diffOpAnnOneActIdeal K A := by
  obtain ⟨P, hP, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  let J : TwoSidedIdeal (diffOpSubalgebra K A) :=
    TwoSidedIdeal.span (diffOpAnnOne K A : Set (diffOpSubalgebra K A))
  have hJ_ne : J ≠ ⊥ := by
    intro hbot
    have hmem : P ∈ J := TwoSidedIdeal.subset_span hP
    rw [hbot] at hmem
    exact hP0 ((TwoSidedIdeal.mem_bot _).mp hmem)
  obtain ⟨i, hi, hle⟩ := exists_jacobianIdeal_pow_le_of_ideal_ne_bot hJ_ne
  exact ⟨i, hi, span_diffOpAnnOne_comap_eq (K := K) (A := A) ▸ hle⟩

private lemma diffOpAnnOne_ne_bot_of_finrank_kaehler_pos {K A : Type*} [Field K] [CommRing A]
    [IsDomain A] [Algebra K A] [Algebra.EssFiniteType K A]
    (hrank : 0 < Module.finrank (FractionRing A) Ω[FractionRing A⁄K]) :
    diffOpAnnOne K A ≠ ⊥ := by
  classical
  let Q := FractionRing A
  have _ : Algebra.FormallyEtale A Q := .of_isLocalization (M := A⁰) (Rₘ := Q)
  have _ : Nontrivial Ω[Q⁄K] := by
    by_contra hsub
    have _ : Subsingleton Ω[Q⁄K] := not_nontrivial_iff_subsingleton.mp hsub
    rw [Module.finrank_eq_zero_of_subsingleton] at hrank
    exact lt_irrefl 0 hrank
  let b := Module.Basis.ofVectorSpace Q Ω[Q⁄K]
  have _ : Nonempty (Module.Basis.ofVectorSpaceIndex Q Ω[Q⁄K]) := b.index_nonempty
  let i₀ := Classical.arbitrary (Module.Basis.ofVectorSpaceIndex Q Ω[Q⁄K])
  let f : Ω[Q⁄K] →ₗ[Q] Q := b.coord i₀
  let eK : Q ⊗[A] Ω[A⁄K] ≃ₗ[Q] Ω[Q⁄K] :=
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K A Q
  let φ : Ω[A⁄K] →ₗ[A] Q :=
    { toFun := fun ω ↦ f (eK (1 ⊗ₜ[A] ω))
      map_add' := fun ω₁ ω₂ ↦ by rw [TensorProduct.tmul_add, map_add, map_add]
      map_smul' := fun a ω ↦ by
        rw [RingHom.id_apply, ← TensorProduct.smul_tmul,
          ← IsScalarTower.algebraMap_smul Q a (1 : Q), ← TensorProduct.smul_tmul',
          map_smul, map_smul, IsScalarTower.algebraMap_smul] }
  have hφ_ne : ∃ ω₀ : Ω[A⁄K], φ ω₀ ≠ 0 := by
    by_contra! hall
    have ht0 : ∀ t : Q ⊗[A] Ω[A⁄K], f (eK t) = 0 := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul q ω =>
        have hq : q ⊗ₜ[A] ω = q • (1 ⊗ₜ[A] ω) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hq, map_smul, map_smul]
        change q • φ ω = 0
        rw [hall ω, smul_zero]
      | add t₁ t₂ ht₁ ht₂ => rw [map_add, map_add, ht₁, ht₂, add_zero]
    have h1 : f (b i₀) = 0 := by simpa using ht0 (eK.symm (b i₀))
    have h1' : f (b i₀) = 1 := by simp [f]
    exact one_ne_zero (h1'.symm.trans h1)
  obtain ⟨ω₀, hω₀⟩ := hφ_ne
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := Ω[A⁄K])
  have hsurj : ∀ x : s, ∃ (a : A) (d : A⁰), φ x.1 * algebraMap A Q d.1 = algebraMap A Q a :=
    fun x ↦ by
      obtain ⟨⟨a, d⟩, had⟩ := IsLocalization.surj A⁰ (φ x.1)
      exact ⟨a, d, had⟩
  choose ax dx hdx using hsurj
  let d : A := ∏ x : s, (dx x).1
  have hd0 : d ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun x _ ↦ mem_nonZeroDivisors_iff_ne_zero.mp (dx x).2
  have hrange : ∀ ω : Ω[A⁄K], ∃ a : A, algebraMap A Q a = algebraMap A Q d * φ ω := by
    intro ω
    have hmem : ω ∈ Submodule.span A (s : Set Ω[A⁄K]) := hs ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun w _ ↦ ∃ a : A, algebraMap A Q a =
        algebraMap A Q d * φ w) (fun x hx ↦ ?_) ⟨0, by simp⟩
      (fun _ _ _ _ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ↦
        ⟨a₁ + a₂, by rw [map_add, map_add, mul_add, ha₁, ha₂]⟩)
      (fun c w _ ⟨a, ha⟩ ↦ ⟨c * a, by
        rw [map_mul, map_smul, Algebra.smul_def, mul_left_comm, ha]⟩) hmem
    let x' : s := ⟨x, hx⟩
    let d_rest : A := ∏ y ∈ Finset.univ.erase x', (dx y).1
    have hd_eq : d = d_rest * (dx x').1 := by
      simpa [d, d_rest, mul_comm] using
        (Finset.mul_prod_erase Finset.univ (fun y : s ↦ (dx y).1) (Finset.mem_univ x')).symm
    refine ⟨d_rest * ax x', ?_⟩
    rw [hd_eq, map_mul, map_mul, mul_assoc, ← hdx x', mul_comm (φ x) _]
  choose g hg using hrange
  have hinj : Function.Injective (algebraMap A Q) := IsFractionRing.injective A Q
  let ψ : Ω[A⁄K] →ₗ[A] A :=
    { toFun := g
      map_add' := fun ω₁ ω₂ ↦ hinj <| by rw [map_add, hg, hg, hg, map_add, mul_add]
      map_smul' := fun c ω ↦ hinj <| by
        rw [RingHom.id_apply, smul_eq_mul, map_mul, hg, hg, map_smul, Algebra.smul_def,
          mul_left_comm] }
  have hψω₀ : ψ ω₀ ≠ 0 := by
    intro h0
    have hmul : algebraMap A Q d * φ ω₀ = 0 := by
      rw [← hg ω₀]; change algebraMap A Q (ψ ω₀) = 0; rw [h0, map_zero]
    rcases mul_eq_zero.mp hmul with hd | hφ0
    · exact hd0 (hinj (hd.trans (map_zero _).symm))
    · exact hω₀ hφ0
  let δ : Derivation K A A := ψ.compDer (KaehlerDifferential.D K A)
  have hδ_ne : ∃ a : A, δ a ≠ 0 := by
    by_contra! hall
    have hker : (⊤ : Submodule A Ω[A⁄K]) ≤ LinearMap.ker ψ := by
      rw [← KaehlerDifferential.span_range_derivation K A, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact hall a
    exact hψω₀ (hker trivial)
  obtain ⟨a, ha⟩ := hδ_ne
  let P : diffOpSubalgebra K A :=
    ⟨δ.toLinearMap, (mem_diffOpSubalgebra_iff K A).mpr ⟨1, δ.mem_differentialOperators_one⟩⟩
  intro hbot
  have h0 : P = 0 := (Submodule.mem_bot _).mp (hbot ▸ derivation_mem_diffOpAnnOne δ)
  have hPa : P.1 a = 0 := by rw [h0]; rfl
  exact ha hPa

/-- **Proposition 3.5 (`\label{B3Jan20}`)**: under the Section 3 standing assumption
$0 < \dim_{\mathrm{Frac}(A)} \Omega_{\mathrm{Frac}(A)/K}$ (that the defining prime ideal $I$ is
not maximal), some positive power of the Jacobian ideal $\mathfrak{a}_r$ lies in
$\mathcal{D}(A)_{[0]} * A$. -/
theorem exists_jacobianIdeal_pow_le_diffOpAnnOneActIdeal {K A : Type*} [Field K] [PerfectField K]
    [CommRing A] [IsDomain A] [Algebra K A] [Algebra.EssFiniteType K A]
    (hrank : 0 < Module.finrank (FractionRing A) Ω[FractionRing A⁄K]) :
    ∃ i ≥ 1, jacobianIdeal K A ^ i ≤ diffOpAnnOneActIdeal K A :=
  exists_jacobianIdeal_pow_le_diffOpAnnOneActIdeal_of_ne_bot
    (diffOpAnnOne_ne_bot_of_finrank_kaehler_pos hrank)

/-- Sharpness witness for Krull dimension zero ($K = A = \mathbb{Q}$):
`jacobianIdeal ℚ ℚ ^ i ≤ diffOpAnnOneActIdeal ℚ ℚ` fails for all `i : ℕ`. -/
theorem not_exists_jacobianIdeal_pow_le_diffOpAnnOneActIdeal_rat :
    ¬ ∃ i : ℕ, jacobianIdeal ℚ ℚ ^ i ≤ diffOpAnnOneActIdeal ℚ ℚ := by
  rintro ⟨i, hi⟩
  have hjac : jacobianIdeal ℚ ℚ = ⊤ :=
    (isRegularRing_iff_jacobianIdeal_eq_top ℚ ℚ).mp inferInstance
  have hbot : diffOpAnnOneActIdeal ℚ ℚ = ⊥ := diffOp_act_ne_diffOpAnnOneActIdeal_rat.2.1
  rw [hjac, Ideal.top_pow, hbot, top_le_iff] at hi
  exact top_ne_bot hi.symm

end PropositionB3Jan20

/-! ### 7. Strict simple essential subalgebra $R_{1/2} \subsetneq \mathcal{D}(\mathbb{Q}[x])$ -/

section HalfShiftBenchmark

private noncomputable def qxMulX : Module.End ℚ (Polynomial ℚ) :=
  Algebra.lmul ℚ (Polynomial ℚ) Polynomial.X

private noncomputable def qxDer : Module.End ℚ (Polynomial ℚ) :=
  (Polynomial.derivative' : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ)).toLinearMap

private noncomputable def qxEuler : Module.End ℚ (Polynomial ℚ) :=
  qxMulX * qxDer

private noncomputable def qxHalfY : Module.End ℚ (Polynomial ℚ) :=
  (qxEuler + (1 / 2 : ℚ) • 1) * qxDer

/-- The strict simple essential subalgebra $R_{1/2} \subsetneq \mathcal{D}(\mathbb{Q}[x])$
generated by $x$, $h = x\partial$, and $y = (x\partial + \frac{1}{2})\partial$. -/
@[expose] noncomputable def halfShiftSubalgebra : Subalgebra ℚ (Module.End ℚ (Polynomial ℚ)) :=
  let xMul : Module.End ℚ (Polynomial ℚ) := Algebra.lmul ℚ (Polynomial ℚ) Polynomial.X
  let der : Module.End ℚ (Polynomial ℚ) :=
    (Polynomial.derivative' : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ)).toLinearMap
  Algebra.adjoin ℚ {xMul, xMul * der, (xMul * der + (1 / 2 : ℚ) • 1) * der}

/-- Definitional equality for `halfShiftSubalgebra`. -/
theorem halfShiftSubalgebra_def :
    halfShiftSubalgebra =
      let xMul : Module.End ℚ (Polynomial ℚ) := Algebra.lmul ℚ (Polynomial ℚ) Polynomial.X
      let der : Module.End ℚ (Polynomial ℚ) :=
        (Polynomial.derivative' : Derivation ℚ (Polynomial ℚ) (Polynomial ℚ)).toLinearMap
      Algebra.adjoin ℚ {xMul, xMul * der, (xMul * der + (1 / 2 : ℚ) • 1) * der} :=
  rfl

private lemma qxMulX_mem_halfShift : qxMulX ∈ halfShiftSubalgebra := by
  rw [halfShiftSubalgebra_def]; exact Algebra.subset_adjoin (Or.inl rfl)

private lemma qxEuler_mem_halfShift : qxEuler ∈ halfShiftSubalgebra := by
  rw [halfShiftSubalgebra_def]; exact Algebra.subset_adjoin (Or.inr (Or.inl rfl))

private lemma qxHalfY_mem_halfShift : qxHalfY ∈ halfShiftSubalgebra := by
  rw [halfShiftSubalgebra_def]; exact Algebra.subset_adjoin (Or.inr (Or.inr rfl))

private lemma qxDer_mul_qxMulX : qxDer * qxMulX = qxMulX * qxDer + 1 := by
  refine LinearMap.ext fun p ↦ ?_
  change Polynomial.derivative (Polynomial.X * p) = Polynomial.X * Polynomial.derivative p + p
  rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul, add_comm]

private lemma isWeylPair_qxMulX_qxDer :
    IsWeylPair (fun _ : Unit ↦ qxMulX) (fun _ : Unit ↦ qxDer) :=
  isWeylPair_iff.mpr
    ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ h ↦ absurd rfl h, fun _ ↦ qxDer_mul_qxMulX⟩

/-- The polynomial coordinate algebra $\mathbb{Q}[x]$ sits inside `halfShiftSubalgebra`. -/
theorem range_lmul_le_halfShiftSubalgebra :
    (Algebra.lmul ℚ (Polynomial ℚ)).range ≤ halfShiftSubalgebra := by
  rintro _ ⟨p, rfl⟩
  have hp : p ∈ Algebra.adjoin ℚ ({Polynomial.X} : Set (Polynomial ℚ)) :=
    Polynomial.adjoin_X (R := ℚ) ▸ Algebra.mem_top
  have hsing : ({qxMulX} : Set (Module.End ℚ (Polynomial ℚ))) =
      (Algebra.lmul ℚ (Polynomial ℚ)) '' {Polynomial.X} := (Set.image_singleton).symm
  have hmem : Algebra.lmul ℚ (Polynomial ℚ) p ∈
      Algebra.adjoin ℚ ({qxMulX} : Set (Module.End ℚ (Polynomial ℚ))) := by
    rw [hsing, ← AlgHom.map_adjoin]; exact Subalgebra.mem_map.mpr ⟨p, hp, rfl⟩
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr qxMulX_mem_halfShift) hmem

/-- `halfShiftSubalgebra` is a subalgebra of $\mathcal{D}(\mathbb{Q}[x])$. -/
theorem halfShiftSubalgebra_le_diffOpSubalgebra :
    halfShiftSubalgebra ≤ diffOpSubalgebra ℚ (Polynomial ℚ) := by
  rw [halfShiftSubalgebra_def, Algebra.adjoin_le_iff]
  have hx : qxMulX ∈ diffOpSubalgebra ℚ (Polynomial ℚ) :=
    range_lmul_le_diffOpSubalgebra ⟨Polynomial.X, rfl⟩
  have hd : qxDer ∈ diffOpSubalgebra ℚ (Polynomial ℚ) :=
    (mem_diffOpSubalgebra_iff ℚ (Polynomial ℚ)).mpr
      ⟨1, (Polynomial.derivative' (R := ℚ)).mem_differentialOperators_one⟩
  rintro T (rfl | rfl | rfl)
  · exact hx
  · exact (diffOpSubalgebra ℚ (Polynomial ℚ)).mul_mem hx hd
  · exact (diffOpSubalgebra ℚ (Polynomial ℚ)).mul_mem
      ((diffOpSubalgebra ℚ (Polynomial ℚ)).add_mem
        ((diffOpSubalgebra ℚ (Polynomial ℚ)).mul_mem hx hd)
        ((diffOpSubalgebra ℚ (Polynomial ℚ)).smul_mem
          (diffOpSubalgebra ℚ (Polynomial ℚ)).one_mem _)) hd

/-- Strictness: `halfShiftSubalgebra` is strictly contained in $\mathcal{D}(\mathbb{Q}[x])$,
witnessed by $\partial \notin R_{1/2}$ via a shifted half-integer Weyl module. -/
theorem halfShiftSubalgebra_lt_diffOpSubalgebra :
    halfShiftSubalgebra < diffOpSubalgebra ℚ (Polynomial ℚ) := by
  refine lt_of_le_of_ne halfShiftSubalgebra_le_diffOpSubalgebra fun heq ↦ ?_
  have hd_mem : qxDer ∈ halfShiftSubalgebra := heq ▸ (mem_diffOpSubalgebra_iff ℚ (Polynomial ℚ)).mpr
    ⟨1, (Polynomial.derivative' (R := ℚ)).mem_differentialOperators_one⟩
  let φ : WeylAlgebra ℚ Unit →ₐ[ℚ] Module.End ℚ (Polynomial ℚ) :=
    WeylAlgebra.lift ℚ ⟨(fun _ ↦ qxMulX, fun _ ↦ qxDer), isWeylPair_qxMulX_qxDer⟩
  let X_W : WeylAlgebra ℚ Unit := WeylAlgebra.X ℚ ()
  let D_W : WeylAlgebra ℚ Unit := WeylAlgebra.D ℚ ()
  let H_W : WeylAlgebra ℚ Unit := X_W * D_W
  let Y_W : WeylAlgebra ℚ Unit := (H_W + (1 / 2 : ℚ) • 1) * D_W
  let S_W : Subalgebra ℚ (WeylAlgebra ℚ Unit) := Algebra.adjoin ℚ {X_W, H_W, Y_W}
  have hle_map : halfShiftSubalgebra ≤ S_W.map φ := by
    rw [halfShiftSubalgebra_def, Algebra.adjoin_le_iff]
    rintro T (rfl | rfl | rfl)
    · exact ⟨X_W, Algebra.subset_adjoin (by simp), by simp [φ, X_W, qxMulX]⟩
    · exact ⟨H_W, Algebra.subset_adjoin (by simp), by simp [φ, H_W, X_W, D_W, qxMulX, qxDer]⟩
    · exact ⟨Y_W, Algebra.subset_adjoin (by simp),
        by simp [φ, Y_W, H_W, X_W, D_W, qxMulX, qxDer]⟩
  obtain ⟨w, hwS, hwφ⟩ := hle_map hd_mem
  have hφ_DW : φ D_W = qxDer := by simp [φ, D_W]
  have _ : Nontrivial (Module.End ℚ (Polynomial ℚ)) :=
    ⟨⟨1, 0, fun h ↦ one_ne_zero (LinearMap.congr_fun h 1)⟩⟩
  have hD_W : D_W ∈ S_W :=
    WeylAlgebra.ringHom_injective_of_charZero ℚ Unit _ φ.toRingHom (hwφ.trans hφ_DW.symm) ▸ hwS
  let X_V : Module.End ℚ (ℤ →₀ ℚ) := Finsupp.lsum ℚ fun k : ℤ ↦ Finsupp.lsingle (k + 1)
  let D_V : Module.End ℚ (ℤ →₀ ℚ) :=
    Finsupp.lsum ℚ fun k : ℤ ↦ ((k : ℚ) + 1 / 2) • (Finsupp.lsingle (k - 1) : ℚ →ₗ[ℚ] ℤ →₀ ℚ)
  have hXV (k : ℤ) (c : ℚ) : X_V (Finsupp.single k c) = Finsupp.single (k + 1) c := by simp [X_V]
  have hDV (k : ℤ) (c : ℚ) :
      D_V (Finsupp.single k c) = ((k : ℚ) + 1 / 2) • Finsupp.single (k - 1) c := by simp [D_V]
  have hweyl_V : IsWeylPair (fun _ : Unit ↦ X_V) (fun _ : Unit ↦ D_V) := by
    refine isWeylPair_iff.mpr ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ h ↦ absurd rfl h, fun _ ↦ ?_⟩
    apply Finsupp.lhom_ext'; intro k; ext c
    simp only [LinearMap.comp_apply, LinearMap.add_apply, one_apply_eq_self, mul_apply_eq_comp,
      Finsupp.lsingle_apply, hXV, hDV, map_smul, sub_add_cancel, add_sub_cancel_right,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  let ρ : WeylAlgebra ℚ Unit →ₐ[ℚ] Module.End ℚ (ℤ →₀ ℚ) :=
    WeylAlgebra.lift ℚ ⟨(fun _ ↦ X_V, fun _ ↦ D_V), hweyl_V⟩
  let W : Submodule ℚ (ℤ →₀ ℚ) :=
    { carrier := {v | ∀ k : ℤ, k < 0 → v k = 0}
      add_mem' := fun {a b} ha hb k hk ↦ by simp [ha k hk, hb k hk]
      zero_mem' := by simp
      smul_mem' := fun c {a} ha k hk ↦ by simp [ha k hk] }
  let P_W : Subalgebra ℚ (WeylAlgebra ℚ Unit) :=
    { carrier := {u | ∀ v ∈ W, ρ u v ∈ W}
      mul_mem' := fun {a b} ha hb v hv ↦ by rw [map_mul, mul_apply_eq_comp]; exact ha _ (hb v hv)
      one_mem' := fun v hv ↦ by simpa using hv
      add_mem' := fun {a b} ha hb v hv ↦ by
        rw [map_add, LinearMap.add_apply]; exact W.add_mem (ha v hv) (hb v hv)
      algebraMap_mem' := fun r v hv ↦ by
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply,
          one_apply_eq_self]; exact W.smul_mem r hv }
  have hpres : ∀ (T : Module.End ℚ (ℤ →₀ ℚ)),
      (∀ n : ℤ, 0 ≤ n → T (Finsupp.single n 1) ∈ W) → ∀ v ∈ W, T v ∈ W := by
    intro T hT v hv
    have hv_sum : v = ∑ n ∈ v.support, v n • Finsupp.single n 1 := by
      conv_lhs => rw [← Finsupp.sum_single v]
      refine Finset.sum_congr rfl fun n _ ↦ by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hv_sum, map_sum]
    refine W.sum_mem fun n hn ↦ by
      rw [map_smul]; refine W.smul_mem (v n) (hT n ?_)
      by_contra! hlt; exact (Finsupp.mem_support_iff.mp hn) (hv n hlt)
  have hSW_PW : S_W ≤ P_W := by
    rw [Algebra.adjoin_le_iff]
    rintro u (rfl | rfl | rfl)
    · refine hpres _ fun n hn k hk ↦ ?_
      simp only [ρ, X_W, WeylAlgebra.lift_X, hXV]; exact Finsupp.single_eq_of_ne (by omega)
    · refine hpres _ fun n hn k hk ↦ ?_
      simp only [ρ, H_W, X_W, D_W, map_mul, mul_apply_eq_comp, WeylAlgebra.lift_X,
        WeylAlgebra.lift_D, hDV, map_smul, hXV, sub_add_cancel, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul]
      rw [Finsupp.single_eq_of_ne (by omega), mul_zero]
    · refine hpres _ fun n hn k hk ↦ ?_
      simp only [ρ, Y_W, H_W, X_W, D_W, map_mul, map_add, map_smul, map_one,
        WeylAlgebra.lift_X, WeylAlgebra.lift_D, mul_apply_eq_comp, LinearMap.add_apply,
        LinearMap.smul_apply, one_apply_eq_self, hDV, map_smul, hXV, sub_add_cancel,
        Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le hn with rfl | hpos
      · push_cast; ring
      · rw [Finsupp.single_eq_of_ne (by omega : k ≠ n - 1)]; ring
  have h0_W : Finsupp.single (0 : ℤ) (1 : ℚ) ∈ W := fun k hk ↦ Finsupp.single_eq_of_ne (by omega)
  have hmem_W := hSW_PW hD_W (Finsupp.single 0 1) h0_W (-1) (by norm_num)
  have heval : (ρ D_W (Finsupp.single 0 1)) (-1) = 1 / 2 := by simp [ρ, D_W, hDV]
  rw [heval] at hmem_W; norm_num at hmem_W

private lemma innerDer_qxMulX_qxDer : innerDer (K := ℚ) qxMulX qxDer = -1 := by
  rw [innerDer_apply, qxDer_mul_qxMulX]; abel

private lemma innerDer_qxMulX_qxDer_pow (k : ℕ) :
    innerDer (K := ℚ) qxMulX (qxDer ^ k) = -(k : ℚ) • qxDer ^ (k - 1) := by
  induction k with
  | zero => simp [innerDer_apply]
  | succ k ih =>
    rw [pow_succ', innerDer_leibniz (K := ℚ) qxMulX, innerDer_qxMulX_qxDer, ih, neg_one_mul]
    rcases k with _ | k
    · simp
    · rw [Nat.add_sub_cancel, Nat.add_sub_cancel, mul_smul_comm, ← pow_succ',
        ← neg_one_smul ℚ (qxDer ^ (k + 1)), ← add_smul]
      congr 1; push_cast; ring

private lemma innerDer_qxMulX_pow_qxDer_pow (m k : ℕ) :
    (innerDer (K := ℚ) qxMulX ^ m) (qxDer ^ k) =
      ((-1 : ℚ) ^ m * (k.descFactorial m : ℚ)) • qxDer ^ (k - m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, innerDer_qxMulX_qxDer_pow, smul_smul,
      Nat.sub_sub, Nat.descFactorial_succ, pow_succ, Nat.cast_mul]
    congr 1; ring

private lemma qxDer_pow_one (n : ℕ) :
    (qxDer ^ n) (1 : Polynomial ℚ) = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [pow_succ, mul_apply_eq_comp]
    have hd1 : qxDer (1 : Polynomial ℚ) = 0 := by
      change Polynomial.derivative (1 : Polynomial ℚ) = 0; simp
    simp [hd1]

private lemma adMulti_unit_eq (m : ℕ) :
    adMulti (K := ℚ) (fun _ : Unit ↦ Polynomial.X) (fun _ ↦ m) =
      innerDer (K := ℚ) qxMulX ^ m := by
  have h : (fun _ : Unit ↦ m) = Pi.single () m := funext fun () ↦ by simp
  rw [h, adMulti_single]; rfl

private lemma qxDer_pow_mem_diffOpFiltration (k : ℕ) :
    qxDer ^ k ∈ diffOpFiltration ℚ (Polynomial ℚ) k := by
  induction k with
  | zero => exact SetLike.one_mem_graded _
  | succ k ih =>
    rw [pow_succ]
    exact SetLike.mul_mem_graded ih (Polynomial.derivative' (R := ℚ)).mem_differentialOperators_one

private lemma halfShift_canonical_form {i : ℕ} {P : Module.End ℚ (Polynomial ℚ)}
    (hP : P ∈ diffOpFiltration ℚ (Polynomial ℚ) i) :
    P = ∑ k ∈ Finset.range (i + 1),
      ((-1 : ℚ) ^ k / (k.factorial : ℚ)) •
        (Algebra.lmul ℚ (Polynomial ℚ) ((innerDer (K := ℚ) qxMulX ^ k) P 1) * qxDer ^ k) := by
  let Q : Module.End ℚ (Polynomial ℚ) := ∑ k ∈ Finset.range (i + 1),
    ((-1 : ℚ) ^ k / (k.factorial : ℚ)) •
      (Algebra.lmul ℚ (Polynomial ℚ) ((innerDer (K := ℚ) qxMulX ^ k) P 1) * qxDer ^ k)
  have hQ : Q ∈ diffOpFiltration ℚ (Polynomial ℚ) i := by
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
    exact TauCeti.smul_mem_differentialOperators _
      (TauCeti.differentialOperators_mono (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
        (qxDer_pow_mem_diffOpFiltration k))
  have hgen : Algebra.adjoin ℚ (Set.range fun _ : Unit ↦ (Polynomial.X : Polynomial ℚ)) = ⊤ := by
    rw [Set.range_const]; exact Polynomial.adjoin_X
  refine (diffOp_eq_iff_adMulti_apply_one_eq hgen hP hQ).mpr fun α hα ↦ ?_
  have hα_eq : α = fun _ ↦ α () := funext fun () ↦ rfl
  rw [hα_eq, adMulti_unit_eq]
  set m : ℕ := α ()
  have hm : m ∈ Finset.range (i + 1) := Finset.mem_range.mpr (by simpa [m] using hα)
  have hterm (k : ℕ) : (innerDer (K := ℚ) qxMulX ^ m)
      (Algebra.lmul ℚ (Polynomial ℚ) ((innerDer (K := ℚ) qxMulX ^ k) P 1) * qxDer ^ k) 1 =
      if k = m then ((-1 : ℚ) ^ m * (m.factorial : ℚ)) • ((innerDer (K := ℚ) qxMulX ^ m) P 1)
      else 0 := by
    rw [← adMulti_unit_eq, adMulti_lmul_mul, adMulti_unit_eq, innerDer_qxMulX_pow_qxDer_pow]
    change (innerDer (K := ℚ) qxMulX ^ k) P 1 *
      ((((-1 : ℚ) ^ m * (k.descFactorial m : ℚ)) • qxDer ^ (k - m)) 1) = _
    rw [LinearMap.smul_apply, qxDer_pow_one]
    rcases lt_trichotomy k m with hlt | rfl | hgt
    · simp [hlt.ne, Nat.descFactorial_of_lt hlt]
    · simp [Algebra.smul_def, mul_comm, Nat.descFactorial_self]
    · simp [hgt.ne', Nat.sub_ne_zero_of_lt hgt]
  symm
  change (innerDer (K := ℚ) qxMulX ^ m) Q 1 = _
  simp only [Q, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hterm]
  rw [Finset.sum_eq_single m (fun k _ hkm ↦ by simp [hkm]) (fun h ↦ absurd hm h),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), smul_smul]
  have hfac : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hcoeff : (-1 : ℚ) ^ m / (m.factorial : ℚ) * ((-1 : ℚ) ^ m * (m.factorial : ℚ)) = 1 := by
    field_simp [hfac]; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hcoeff, one_smul]

private lemma qxMulX_pow_mul_qxDer_pow_mem_halfShift (k : ℕ) :
    qxMulX ^ k * qxDer ^ k ∈ halfShiftSubalgebra := by
  induction k with
  | zero => simp [halfShiftSubalgebra.one_mem]
  | succ k ih =>
    have heq : qxMulX ^ (k + 1) * qxDer ^ (k + 1) =
        (qxMulX ^ k * qxDer ^ k) * (qxEuler - (k : ℚ) • 1) := by
      have hcomm := isWeylPair_qxMulX_qxDer.d_pow_mul_x_self () k
      rcases k with _ | k
      · simp [qxEuler]
      · calc qxMulX ^ (k + 2) * qxDer ^ (k + 2)
            = qxMulX ^ (k + 1) * (qxMulX * qxDer ^ (k + 1)) * qxDer := by
                rw [pow_succ (qxMulX : Module.End ℚ _), pow_succ (qxDer : Module.End ℚ _)]
                simp only [mul_assoc]
          _ = qxMulX ^ (k + 1) * (qxDer ^ (k + 1) * qxMulX - (k + 1) • qxDer ^ k) * qxDer := by
                rw [hcomm, Nat.add_sub_cancel, add_sub_cancel_right]
          _ = (qxMulX ^ (k + 1) * qxDer ^ (k + 1)) * qxEuler -
                (k + 1) • (qxMulX ^ (k + 1) * qxDer ^ (k + 1)) := by
                simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, qxEuler, mul_assoc,
                  ← pow_succ]
          _ = (qxMulX ^ (k + 1) * qxDer ^ (k + 1)) * (qxEuler - ((k + 1 : ℕ) : ℚ) • 1) := by
                rw [mul_sub, mul_smul_comm, mul_one, ← Nat.cast_smul_eq_nsmul ℚ (k + 1)]
    rw [heq]
    exact halfShiftSubalgebra.mul_mem ih (halfShiftSubalgebra.sub_mem qxEuler_mem_halfShift
      (halfShiftSubalgebra.smul_mem halfShiftSubalgebra.one_mem _))

private lemma qxDer_pow_mul_qxMulX_pow_mem_halfShift (k : ℕ) :
    qxDer ^ k * qxMulX ^ k ∈ halfShiftSubalgebra := by
  induction k with
  | zero => simp [halfShiftSubalgebra.one_mem]
  | succ k ih =>
    have heq : qxDer ^ (k + 1) * qxMulX ^ (k + 1) =
        (qxDer ^ k * qxMulX ^ k) * (qxEuler + ((k : ℚ) + 1) • 1) := by
      have hcomm := isWeylPair_qxMulX_qxDer.d_mul_x_pow_self () k
      have h1 : qxEuler + ((k : ℚ) + 1) • (1 : Module.End ℚ (Polynomial ℚ)) =
          qxDer * qxMulX + (k : ℚ) • 1 := by
        rw [qxEuler, qxDer_mul_qxMulX, add_smul, one_smul]; abel
      rw [h1]
      rcases k with _ | k
      · simp
      · calc qxDer ^ (k + 2) * qxMulX ^ (k + 2)
            = qxDer ^ (k + 1) * (qxDer * qxMulX ^ (k + 1)) * qxMulX := by
                rw [pow_succ (qxDer : Module.End ℚ _), pow_succ (qxMulX : Module.End ℚ _)]
                simp only [mul_assoc]
          _ = qxDer ^ (k + 1) * (qxMulX ^ (k + 1) * qxDer + (k + 1) • qxMulX ^ k) * qxMulX := by
                rw [hcomm, Nat.add_sub_cancel]
          _ = (qxDer ^ (k + 1) * qxMulX ^ (k + 1)) * (qxDer * qxMulX) +
                (k + 1) • (qxDer ^ (k + 1) * qxMulX ^ (k + 1)) := by
                simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, ← pow_succ]
          _ = (qxDer ^ (k + 1) * qxMulX ^ (k + 1)) *
                (qxDer * qxMulX + ((k + 1 : ℕ) : ℚ) • 1) := by
                rw [mul_add, mul_smul_comm, mul_one, ← Nat.cast_smul_eq_nsmul ℚ (k + 1)]
    rw [heq]
    exact halfShiftSubalgebra.mul_mem ih (halfShiftSubalgebra.add_mem qxEuler_mem_halfShift
      (halfShiftSubalgebra.smul_mem halfShiftSubalgebra.one_mem _))

private lemma pow_X_mem_leftQuotAnn_halfShift (i : ℕ) :
    Polynomial.X ^ i ∈ leftQuotAnn range_lmul_le_halfShiftSubalgebra i := by
  rw [mem_leftQuotAnn_iff]
  intro P hP
  change Algebra.lmul ℚ (Polynomial ℚ) (Polynomial.X ^ i) * P ∈ halfShiftSubalgebra
  rw [map_pow, halfShift_canonical_form hP]
  change qxMulX ^ i * _ ∈ halfShiftSubalgebra
  rw [Finset.mul_sum]
  refine halfShiftSubalgebra.sum_mem fun k hk ↦ ?_
  rw [mul_smul_comm]
  refine halfShiftSubalgebra.smul_mem ?_ _
  have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hcomm : qxMulX ^ i * Algebra.lmul ℚ (Polynomial ℚ) ((innerDer (K := ℚ) qxMulX ^ k) P 1) =
      Algebra.lmul ℚ (Polynomial ℚ) ((innerDer (K := ℚ) qxMulX ^ k) P 1 * Polynomial.X ^ (i - k)) *
        qxMulX ^ k := by
    change Algebra.lmul ℚ (Polynomial ℚ) Polynomial.X ^ i * _ =
      _ * Algebra.lmul ℚ (Polynomial ℚ) Polynomial.X ^ k
    rw [← map_pow (Algebra.lmul ℚ (Polynomial ℚ)) Polynomial.X, ← map_mul,
      ← map_pow (Algebra.lmul ℚ (Polynomial ℚ)) Polynomial.X, ← map_mul]
    congr 1; rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hki, mul_comm]
  rw [← mul_assoc, hcomm, mul_assoc]
  exact halfShiftSubalgebra.mul_mem
    (range_lmul_le_halfShiftSubalgebra ⟨_, rfl⟩) (qxMulX_pow_mul_qxDer_pow_mem_halfShift k)

private lemma pow_X_mem_rightQuotAnn_halfShift (i : ℕ) :
    Polynomial.X ^ i ∈ rightQuotAnn range_lmul_le_halfShiftSubalgebra i := by
  rw [mem_rightQuotAnn_iff]
  intro P hP
  change P * Algebra.lmul ℚ (Polynomial ℚ) (Polynomial.X ^ i) ∈ halfShiftSubalgebra
  rw [map_pow, halfShift_canonical_form hP]
  change _ * qxMulX ^ i ∈ halfShiftSubalgebra
  rw [Finset.sum_mul]
  refine halfShiftSubalgebra.sum_mem fun k hk ↦ ?_
  rw [smul_mul_assoc]
  refine halfShiftSubalgebra.smul_mem ?_ _
  have hki : k ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [← Nat.add_sub_of_le hki, pow_add, ← mul_assoc, mul_assoc (Algebra.lmul ℚ _ _)]
  exact halfShiftSubalgebra.mul_mem
    (halfShiftSubalgebra.mul_mem (range_lmul_le_halfShiftSubalgebra ⟨_, rfl⟩)
      (qxDer_pow_mul_qxMulX_pow_mem_halfShift k))
    (halfShiftSubalgebra.pow_mem qxMulX_mem_halfShift _)

/-- Powers of `Polynomial.X` consist of non-zero-divisors in `Polynomial ℚ`. -/
theorem powers_X_le_nonZeroDivisors_rat :
    Submonoid.powers (Polynomial.X : Polynomial ℚ) ≤ nonZeroDivisors (Polynomial ℚ) := by
  rintro _ ⟨k, rfl⟩
  exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero k Polynomial.X_ne_zero)

/-- Localization coincidence $S^{-1} R_{1/2} = S^{-1} \mathcal{D}(\mathbb{Q}[x])$ at
$S = \{x^i \mid i \in \mathbb{N}\}$. -/
theorem surjective_subalgOreToDiffOpOreAlgHom_halfShift :
    let S : Submonoid (Polynomial ℚ) := Submonoid.powers Polynomial.X
    let _ := oreSetSubalgSubmonoid range_lmul_le_halfShiftSubalgebra
      halfShiftSubalgebra_le_diffOpSubalgebra powers_X_le_nonZeroDivisors_rat
    let _ := oreSetSubalgSubmonoid (K := ℚ) (A := Polynomial ℚ)
      range_lmul_le_diffOpSubalgebra le_rfl powers_X_le_nonZeroDivisors_rat
    Function.Surjective (subalgOreToDiffOpOreAlgHom range_lmul_le_halfShiftSubalgebra
      halfShiftSubalgebra_le_diffOpSubalgebra S) := by
  dsimp only
  let S : Submonoid (Polynomial ℚ) := Submonoid.powers Polynomial.X
  let _ := oreSetSubalgSubmonoid range_lmul_le_halfShiftSubalgebra
    halfShiftSubalgebra_le_diffOpSubalgebra powers_X_le_nonZeroDivisors_rat
  let _ := oreSetSubalgSubmonoid (K := ℚ) (A := Polynomial ℚ)
    range_lmul_le_diffOpSubalgebra le_rfl powers_X_le_nonZeroDivisors_rat
  rw [surjective_subalgOreToDiffOpOreAlgHom_iff range_lmul_le_halfShiftSubalgebra
    halfShiftSubalgebra_le_diffOpSubalgebra powers_X_le_nonZeroDivisors_rat]
  intro P
  obtain ⟨i, hi⟩ := (mem_diffOpSubalgebra_iff ℚ (Polynomial ℚ)).mp P.2
  exact ⟨⟨Polynomial.X ^ i, i, rfl⟩,
    (mem_subalgLeftSubmodule_iff range_lmul_le_halfShiftSubalgebra
      halfShiftSubalgebra_le_diffOpSubalgebra).mpr
      ((mem_leftQuotAnn_iff.mp (pow_X_mem_leftQuotAnn_halfShift i)) P.1 hi)⟩

/-- **Non-vacuity benchmark**: `halfShiftSubalgebra` is a simple ring (proved via Theorem 1.11
`isSimpleRing_subalgebra_tfae_28Dec19` and coprimality of the shifted Euler products
$\prod_{j=0}^{m-1} (h - j)(h - j - \tfrac{1}{2})$ and
$\prod_{j=0}^{m-1} (h + j + \tfrac{1}{2})(h + j + 1)$). -/
theorem isSimpleRing_halfShiftSubalgebra : IsSimpleRing halfShiftSubalgebra := by
  let S : Submonoid (Polynomial ℚ) := Submonoid.powers Polynomial.X
  let _ := oreSetSubalgSubmonoid range_lmul_le_halfShiftSubalgebra
    halfShiftSubalgebra_le_diffOpSubalgebra powers_X_le_nonZeroDivisors_rat
  let _ := oreSetSubalgSubmonoid (K := ℚ) (A := Polynomial ℚ)
    range_lmul_le_diffOpSubalgebra le_rfl powers_X_le_nonZeroDivisors_rat
  have htfae := isSimpleRing_subalgebra_tfae_28Dec19 range_lmul_le_halfShiftSubalgebra
    halfShiftSubalgebra_le_diffOpSubalgebra S powers_X_le_nonZeroDivisors_rat
    surjective_subalgOreToDiffOpOreAlgHom_halfShift
    (fun i ↦ Polynomial.X ^ i) (fun i ↦ Polynomial.X ^ i)
    (fun i _ ↦ ⟨i, rfl⟩) (fun i _ ↦ ⟨i, rfl⟩)
    (fun i _ ↦ pow_X_mem_leftQuotAnn_halfShift i)
    (fun i _ ↦ pow_X_mem_rightQuotAnn_halfShift i)
  have h13 := htfae.out 1 3
  refine h13.mpr ⟨isSimpleRing_diffOpSubalgebra_of_isRegularRing inferInstance, fun i _ ↦ ?_⟩
  let xR : halfShiftSubalgebra := ⟨qxMulX, qxMulX_mem_halfShift⟩
  let hR : halfShiftSubalgebra := ⟨qxEuler, qxEuler_mem_halfShift⟩
  let yR : halfShiftSubalgebra := ⟨qxHalfY, qxHalfY_mem_halfShift⟩
  have h_mul_x : hR * xR = xR * (hR + 1) := Subtype.ext <| by
    change qxMulX * qxDer * qxMulX = qxMulX * (qxMulX * qxDer + 1); rw [mul_assoc, qxDer_mul_qxMulX]
  have h_mul_aeval (z : halfShiftSubalgebra) (c : ℚ) (hzh : z * hR = (hR + c • 1) * z)
      (f : Polynomial ℚ) : z * Polynomial.aeval hR f = Polynomial.aeval (hR + c • 1) f * z := by
    induction f using Polynomial.induction_on with
    | C a => rw [Polynomial.aeval_C, Polynomial.aeval_C, Algebra.commutes]
    | add f g hf hg => rw [map_add, map_add, mul_add, add_mul, hf, hg]
    | monomial n a hn =>
      rw [pow_succ, ← mul_assoc, map_mul (Polynomial.aeval hR),
        map_mul (Polynomial.aeval (hR + c • 1)), Polynomial.aeval_X, Polynomial.aeval_X,
        ← mul_assoc, hn, mul_assoc, hzh, mul_assoc]
  have x_mul_h : xR * hR = (hR + (-1 : ℚ) • 1) * xR := by
    rw [neg_one_smul, ← sub_eq_add_neg, sub_mul, one_mul, h_mul_x, mul_add, mul_one,
      add_sub_cancel_right]
  have y_mul_h : yR * hR = (hR + (1 : ℚ) • 1) * yR := Subtype.ext <| by
    change (qxEuler + (1 / 2 : ℚ) • 1) * qxDer * (qxMulX * qxDer) =
      (qxEuler + (1 : ℚ) • 1) * ((qxEuler + (1 / 2 : ℚ) • 1) * qxDer)
    rw [one_smul, mul_assoc _ qxDer, ← mul_assoc qxDer qxMulX, qxDer_mul_qxMulX,
      ← mul_assoc, ← mul_assoc]
    congr 1; change (qxEuler + (1 / 2 : ℚ) • 1) * (qxEuler + 1) =
      (qxEuler + 1) * (qxEuler + (1 / 2 : ℚ) • 1)
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add]; abel
  have xy_eq : xR * yR = hR * (hR - (1 / 2 : ℚ) • 1) := Subtype.ext <| by
    change qxMulX * ((qxEuler + (1 / 2 : ℚ) • 1) * qxDer) = qxEuler * (qxEuler - (1 / 2 : ℚ) • 1)
    have hx_h : qxMulX * qxEuler = (qxEuler - 1) * qxMulX := by
      simpa [sub_eq_add_neg] using congrArg Subtype.val x_mul_h
    have hcoeff : qxMulX * (qxEuler + (1 / 2 : ℚ) • 1) = (qxEuler - (1 / 2 : ℚ) • 1) * qxMulX := by
      rw [mul_add, hx_h, mul_smul_comm, mul_one, sub_mul, one_mul, sub_mul, smul_mul_assoc, one_mul,
        sub_eq_add_neg, add_assoc, sub_eq_add_neg]
      congr 1
      rw [show -(qxMulX : Module.End ℚ _) = (-1 : ℚ) • qxMulX by simp, ← add_smul, ← neg_smul]
      congr 1; norm_num
    rw [← mul_assoc, hcoeff, mul_assoc]
    change (qxEuler - (1 / 2 : ℚ) • 1) * qxEuler = qxEuler * (qxEuler - (1 / 2 : ℚ) • 1)
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  have yx_eq : yR * xR = (hR + (1 / 2 : ℚ) • 1) * (hR + 1) := Subtype.ext <| by
    change (qxEuler + (1 / 2 : ℚ) • 1) * qxDer * qxMulX =
      (qxEuler + (1 / 2 : ℚ) • 1) * (qxEuler + 1)
    rw [mul_assoc, qxDer_mul_qxMulX]; rfl
  have aeval_shift (c : ℚ) (f : Polynomial ℚ) :
      Polynomial.aeval (hR + c • 1) f =
        Polynomial.aeval hR (f.comp (Polynomial.X + Polynomial.C c)) := by
    induction f using Polynomial.induction_on with
    | C a => simp
    | add f g hf hg => rw [map_add, Polynomial.add_comp, map_add, hf, hg]
    | monomial n a hn =>
      rw [pow_succ, ← mul_assoc, map_mul (Polynomial.aeval (hR + c • 1)), Polynomial.mul_comp,
        map_mul (Polynomial.aeval hR), hn, Polynomial.aeval_X, Polynomial.X_comp, map_add,
        Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  let pPoly (m : ℕ) : Polynomial ℚ := ∏ j ∈ Finset.range m,
    (Polynomial.X - Polynomial.C (j : ℚ)) * (Polynomial.X - Polynomial.C ((j : ℚ) + 1 / 2))
  let qPoly (m : ℕ) : Polynomial ℚ := ∏ j ∈ Finset.range m,
    (Polynomial.X + Polynomial.C ((j : ℚ) + 1 / 2)) * (Polynomial.X + Polynomial.C ((j : ℚ) + 1))
  have hp_eq (m : ℕ) : xR ^ m * yR ^ m = Polynomial.aeval hR (pPoly m) := by
    induction m with
    | zero => simp [pPoly]
    | succ m ih =>
      have hlin : hR * (hR - (1 / 2 : ℚ) • 1) =
          Polynomial.aeval hR (Polynomial.X * (Polynomial.X - Polynomial.C (1 / 2 : ℚ))) := by
        simp [Algebra.algebraMap_eq_smul_one]
      rw [pow_succ', pow_succ, mul_assoc xR, ← mul_assoc (xR ^ m), ih, ← mul_assoc,
        h_mul_aeval xR (-1) x_mul_h, mul_assoc, xy_eq, aeval_shift, hlin,
        ← map_mul (Polynomial.aeval hR)]
      congr 1; dsimp only [pPoly]; rw [Finset.prod_range_succ']
      congr 1
      · simp only [Polynomial.prod_comp, Polynomial.mul_comp, Polynomial.sub_comp,
          Polynomial.X_comp, Polynomial.C_comp]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have h1 (a : ℚ) : Polynomial.X + Polynomial.C (-1 : ℚ) - Polynomial.C a =
            Polynomial.X - Polynomial.C (a + 1) := by
          rw [add_sub_assoc, ← map_sub, ← sub_neg_eq_add, ← map_neg]; congr 2; ring
        rw [h1, h1]; congr 1 <;> (congr 2; push_cast; ring)
      · simp
  have hq_eq (m : ℕ) : yR ^ m * xR ^ m = Polynomial.aeval hR (qPoly m) := by
    induction m with
    | zero => simp [qPoly]
    | succ m ih =>
      have hlin : (hR + (1 / 2 : ℚ) • 1) * (hR + 1) =
          Polynomial.aeval hR ((Polynomial.X + Polynomial.C (1 / 2 : ℚ)) *
            (Polynomial.X + Polynomial.C (1 : ℚ))) := by
        simp [Algebra.algebraMap_eq_smul_one]
      rw [pow_succ', pow_succ, mul_assoc yR, ← mul_assoc (yR ^ m), ih, ← mul_assoc,
        h_mul_aeval yR 1 y_mul_h, mul_assoc, yx_eq, aeval_shift, hlin,
        ← map_mul (Polynomial.aeval hR)]
      congr 1; dsimp only [qPoly]; rw [Finset.prod_range_succ']
      congr 1
      · simp only [Polynomial.prod_comp, Polynomial.mul_comp, Polynomial.add_comp,
          Polynomial.X_comp, Polynomial.C_comp]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have h1 (a : ℚ) : Polynomial.X + Polynomial.C (1 : ℚ) + Polynomial.C a =
            Polynomial.X + Polynomial.C (a + 1) := by
          rw [add_assoc, ← map_add]; congr 2; ring
        rw [h1, h1]; congr 1 <;> (congr 2; push_cast; ring)
      · simp
  have hcop (m : ℕ) : IsCoprime (pPoly m) (qPoly m) := by
    refine IsCoprime.prod_left fun j _ ↦ ?_
    have hlin (a : ℚ) (ha : 0 ≤ a) : IsCoprime (Polynomial.X - Polynomial.C a) (qPoly m) := by
      refine IsCoprime.prod_right fun k _ ↦ ?_
      have hlin' (b : ℚ) (hb : 0 < b) :
          IsCoprime (Polynomial.X - Polynomial.C a) (Polynomial.X + Polynomial.C b) := by
        rw [show Polynomial.X + Polynomial.C b = Polynomial.X - Polynomial.C (-b) by simp]
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (ne_of_gt (by rw [sub_neg_eq_add]; exact add_pos_of_nonneg_of_pos ha hb)).isUnit
      exact (hlin' _ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (by norm_num))).mul_right
        (hlin' _ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) (by norm_num)))
    exact (hlin _ (Nat.cast_nonneg j)).mul_left
      (hlin _ (add_nonneg (Nat.cast_nonneg j) (by norm_num)))
  let m := i + i
  have hxm : diffOpSubalgebraMap range_lmul_le_halfShiftSubalgebra
      (Polynomial.X ^ i * Polynomial.X ^ i) = xR ^ m := Subtype.ext <| by
    rw [← pow_add, coe_diffOpSubalgebraMap_apply, map_pow, Subalgebra.coe_pow]; rfl
  rw [hxm]
  let J := TwoSidedIdeal.span ({xR ^ m} : Set halfShiftSubalgebra)
  obtain ⟨u, v, huv⟩ := hcop m
  have h1 : Polynomial.aeval hR u * (xR ^ m * yR ^ m) +
      Polynomial.aeval hR v * (yR ^ m * xR ^ m) = 1 := by
    rw [hp_eq, hq_eq, ← map_mul, ← map_mul, ← map_add, huv, map_one]
  exact (TwoSidedIdeal.one_mem_iff J).mp <| h1 ▸ J.add_mem
    (J.mul_mem_left _ _ (J.mul_mem_right _ (yR ^ m) (TwoSidedIdeal.subset_span rfl)))
    (J.mul_mem_left _ _ (J.mul_mem_left (yR ^ m) _ (TwoSidedIdeal.subset_span rfl)))

end HalfShiftBenchmark

end Papers.arxiv_2406_07569
