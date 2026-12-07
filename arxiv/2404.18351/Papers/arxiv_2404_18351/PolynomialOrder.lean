/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexei Entin, "Maximal Ideals in Commutative
   Rings and the Axiom of Choice", arXiv:2404.18351v3, https://arxiv.org/abs/2404.18351v3.
   Original paper copyright (c) 2025 Alexei Entin, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Localization.Basic
public import Papers.arxiv_2404_18351.WeakZorn

import PaperLib.Meta.Linter.ForbidAxioms

/-!
# Polynomial Rings with Partially Ordered Variables

This module formalizes Section 3 of Alexei Entin, *"Maximal Ideals in Commutative Rings and the
Axiom of Choice"* (`arXiv:2404.18351v3`):

- **Definition 8** (`main.tex:128`): polynomial domination `IsDominatedBy f x` (`f ≤ x`) and
  Section 3 **Observations (i) and (ii)** (`dominatedIdeal`, `isDominatedBy_linear_comb`,
  `not_isDominatedBy_add_right`, and prime-domination `isDominatedBy_mul_iff`).
- **Definition 9** (`main.tex:134`): `IsSmallPoly` and `IsBigPoly`.
- **Lemma 10** (`main.tex:138`): multiplicativity of the set of big
  polynomials (`bigSubmonoid`).
- **Definitions 11 & 12** (`main.tex:143–145`): `IsSmallIdeal` and `IsMaximalSmallIdeal`.
- **Lemma 13** (`main.tex:147–149`): `(i)` pulling back a maximal ideal of
  `Localization S` to an ideal maximal among ideals disjoint from `S`, and `(ii)` primality of
  any such maximal ideal (`isPrime_of_maximal_disjoint_mem_zf`, `isPrime_of_maximal_disjoint_zf`,
  `lem_loc_zf`), proved choice-freely in ZF with `0` `Classical.choice` in the membership form.
- **Lemma 14** (`main.tex:155`): existence (under explicit `0 ∉ S` and
  `[Nonempty X]`) and witness construction of a maximal small ideal in `MvPolynomial X R`
  (`localizationMaximalToMaximalSmallIdeal`, `exists_isMaximalSmallIdeal`).
- **Lemma 15** (`main.tex:159`): upward-compatible subsets `Y ⊆ X`
  generate small ideals.
- **Proposition 16** (`main.tex:163–168, 173`): for any maximal small ideal
  `P` and `Y = P ∩ X`, `(i)` `P = (Y)` (proved via `P ⊔ (m)` being small and Lemma 13(ii)
  primality), `(ii)` `Y` is compatible, and `(iii)` `Y` is maximal compatible (`prop_main`).
- **Remark 17** (`main.tex:182–184`): converse of Proposition 16(iii) and canonical bijection
  `maximalCompatibleEquivMaximalSmallIdeal` between maximal compatible subsets of `X` and maximal
  small ideals of `MvPolynomial X R`.
-/

public section

namespace Papers.arxiv_2404_18351

universe u v

/-! ### Lemma 13 (`main.tex:147–153`): Localization (`0` `Classical.choice` in `_mem_zf`) -/

/-- If `Localization S` has a maximal ideal, then `0 ∉ S` (`0` `Classical.choice`). -/
@[constructive_zf]
theorem zero_notMem_of_localization_hasMaximalIdeal {A : Type u} [CommRing A]
    {S : Submonoid A} (hM : ∃ M : Ideal (Localization S), M.IsMaximal) :
    (0 : A) ∉ S := by
  intro h0
  rcases hM with ⟨M, hMmax⟩
  have h10 : (1 : Localization S) = 0 := by
    rw [← Localization.mk_one, ← Localization.mk_zero (1 : S), Localization.mk_eq_mk_iff,
      Localization.r_iff_exists]
    exact ⟨⟨0, h0⟩, by simp⟩
  apply hMmax.ne_top
  rw [Ideal.eq_top_iff_one, h10]
  exact M.zero_mem

/-- Explicit `Ideal (Localization S)` consisting of fractions `Localization.mk i s` with `i ∈ I`
(`0` `Classical.choice`). -/
@[expose, constructive_zf]
def localizationFractionIdeal {A : Type u} [CommRing A] (S : Submonoid A) (I : Ideal A) :
    Ideal (Localization S) where
  carrier := { z : Localization S | ∃ i ∈ I, ∃ s : S, z = Localization.mk i s }
  add_mem' := by
    rintro _ _ ⟨i₁, hi₁, s₁, rfl⟩ ⟨i₂, hi₂, s₂, rfl⟩
    refine ⟨(s₂ : A) * i₁ + (s₁ : A) * i₂,
      I.add_mem (I.mul_mem_left (s₂ : A) hi₁) (I.mul_mem_left (s₁ : A) hi₂),
      s₁ * s₂, ?_⟩
    rw [Localization.add_mk, add_comm ((s₁ : A) * i₂) ((s₂ : A) * i₁)]
  zero_mem' := ⟨0, I.zero_mem, 1, (Localization.mk_zero (1 : S)).symm⟩
  smul_mem' := by
    rintro c _ ⟨i, hi, s, rfl⟩
    change ∃ j ∈ I, ∃ u : S, c * Localization.mk i s = Localization.mk j u
    refine Localization.induction_on c fun p => ?_
    exact ⟨p.1 * i, I.mul_mem_left p.1 hi, p.2 * s,
      Localization.mk_mul p.1 i p.2 s⟩

@[constructive_zf]
theorem mem_localizationFractionIdeal_iff {A : Type u} [CommRing A]
    (S : Submonoid A) (I : Ideal A) (z : Localization S) :
    z ∈ localizationFractionIdeal S I ↔ ∃ i ∈ I, ∃ s : S, z = Localization.mk i s :=
  Iff.rfl

/-- Choice-free (`[propext, Quot.sound]`, `0` `Classical.choice`) formulation of **Lemma 13(i)**
(`main.tex:147–148, 151`), avoiding `SetLike.coe` / `BooleanAlgebra (Set A)` complementation:
for any maximal ideal `M` of `Localization S`, `P = Ideal.comap (algebraMap A _) M` satisfies
`∀ s ∈ S, s ∉ P` and is maximal among ideals `I` satisfying `∀ s ∈ S, s ∉ I`. -/
@[constructive_zf]
theorem comap_localization_maximal_disjoint_mem_zf {A : Type u} [CommRing A]
    (hem : ∀ P : Prop, P ∨ ¬ P) {S : Submonoid A}
    (M : Ideal (Localization S)) (hM : M.IsMaximal) :
    let P : Ideal A := Ideal.comap (algebraMap A (Localization S)) M
    (∀ s : A, s ∈ P → s ∈ S → False) ∧
      ∀ I : Ideal A, (∀ s : A, s ∈ I → s ∈ S → False) → P ≤ I → I = P := by
  intro P
  have hdisj : ∀ s : A, s ∈ P → s ∈ S → False := by
    intro s hsP hsS
    have hunit :
        algebraMap A (Localization S) s * Localization.mk 1 ⟨s, hsS⟩ = 1 := by
      rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul,
        ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp⟩
    have h1M : (1 : Localization S) ∈ M := hunit ▸ M.mul_mem_right _ hsP
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1M)
  refine ⟨hdisj, fun I hIdisj hPI => le_antisymm (fun a haI => ?_) hPI⟩
  let J : Ideal (Localization S) := localizationFractionIdeal S I
  have hMJ : M ≤ J := by
    intro z hzM
    refine Localization.induction_on z (fun p hz => ?_) hzM
    rcases p with ⟨r, s⟩
    have hrM : algebraMap A (Localization S) r ∈ M := by
      have hmul :
          algebraMap A (Localization S) (s : A) * Localization.mk r s =
            algebraMap A (Localization S) r := by
        rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
          Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp [mul_comm]⟩
      exact hmul ▸ M.mul_mem_left _ hz
    exact ⟨r, hPI hrM, s, rfl⟩
  have h1_not_J : (1 : Localization S) ∉ J := by
    rintro ⟨i, hiI, s, h1eq⟩
    rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h1eq
    rcases h1eq with ⟨t, ht⟩
    have hts_eq : (t : A) * (s : A) = (t : A) * i := by
      simpa [mul_one, one_mul] using ht
    have hmemI : (t : A) * (s : A) ∈ I := hts_eq ▸ I.mul_mem_left (t : A) hiI
    have hmemS : (t : A) * (s : A) ∈ S := S.mul_mem t.2 s.2
    exact hIdisj _ hmemI hmemS
  rcases hem (a ∈ P) with haP | hnaP
  · exact haP
  · have haJ : algebraMap A (Localization S) a ∈ J :=
      ⟨a, haI, 1, (Localization.mk_one_eq_algebraMap a).symm⟩
    have hJlt : M < J := lt_of_le_not_ge hMJ fun hJM =>
      hnaP (show algebraMap A (Localization S) a ∈ M from hJM haJ)
    have hJtop : J = ⊤ := hM.1.2 J hJlt
    exact False.elim (h1_not_J (hJtop ▸ Submodule.mem_top))

/-- **Lemma 13(i) Witness Construction** (`main.tex:147–148, 151`, `Set.Disjoint` form):
Given a maximal ideal `M` of `Localization S`, its preimage `Ideal.comap (algebraMap A _) M` is
disjoint from `S` and maximal among all ideals `I` of `A` disjoint from `S`. -/
theorem comap_localization_maximal_disjoint_zf {A : Type u} [CommRing A]
    (hem : ∀ P : Prop, P ∨ ¬ P) {S : Submonoid A}
    (M : Ideal (Localization S)) (hM : M.IsMaximal) :
    let P : Ideal A := Ideal.comap (algebraMap A (Localization S)) M
    Disjoint (P : Set A) (S : Set A) ∧
      ∀ I : Ideal A, Disjoint (I : Set A) (S : Set A) → P ≤ I → I = P := by
  intro P
  have hdisj : Disjoint (P : Set A) (S : Set A) := by
    rw [Set.disjoint_left]
    intro s hsP hsS
    have hsM : algebraMap A (Localization S) s ∈ M := hsP
    have hunit :
        algebraMap A (Localization S) s * Localization.mk 1 ⟨s, hsS⟩ = 1 := by
      rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, mul_one, one_mul,
        ← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp⟩
    have h1M : (1 : Localization S) ∈ M := hunit ▸ M.mul_mem_right _ hsM
    exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1M)
  refine ⟨hdisj, fun I hIdisj hPI => le_antisymm (fun a haI => ?_) hPI⟩
  let J : Ideal (Localization S) := localizationFractionIdeal S I
  have hMJ : M ≤ J := by
    intro z hzM
    refine Localization.induction_on z (fun p hz => ?_) hzM
    rcases p with ⟨r, s⟩
    have hrM : algebraMap A (Localization S) r ∈ M := by
      have hmul :
          algebraMap A (Localization S) (s : A) * Localization.mk r s =
            algebraMap A (Localization S) r := by
        rw [← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
          Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
        exact ⟨1, by simp [mul_comm]⟩
      exact hmul ▸ M.mul_mem_left _ hz
    have hrP : r ∈ P := hrM
    exact ⟨r, hPI hrP, s, rfl⟩
  have h1_not_J : (1 : Localization S) ∉ J := by
    rintro ⟨i, hiI, s, h1eq⟩
    rw [← Localization.mk_one, Localization.mk_eq_mk_iff, Localization.r_iff_exists] at h1eq
    rcases h1eq with ⟨t, ht⟩
    have hts_eq : (t : A) * (s : A) = (t : A) * i := by
      simpa [mul_one, one_mul] using ht
    have hmemI : (t : A) * (s : A) ∈ I := hts_eq ▸ I.mul_mem_left (t : A) hiI
    have hmemS : (t : A) * (s : A) ∈ S := S.mul_mem t.2 s.2
    exact Set.disjoint_left.mp hIdisj hmemI hmemS
  rcases hem (a ∈ P) with haP | hnaP
  · exact haP
  · have haJ : algebraMap A (Localization S) a ∈ J :=
      ⟨a, haI, 1, (Localization.mk_one_eq_algebraMap a).symm⟩
    have hJlt : M < J := lt_of_le_not_ge hMJ fun hJM =>
      hnaP (show algebraMap A (Localization S) a ∈ M from hJM haJ)
    have hJtop : J = ⊤ := hM.1.2 J hJlt
    exact False.elim (h1_not_J (hJtop ▸ Submodule.mem_top))

/-- **Lemma 13(i)** (`main.tex:147–148`, `Set.Disjoint` form):
If `Localization S` has a maximal ideal, then the set of ideals of `A` disjoint from `S` contains
a maximal element with respect to inclusion. -/
theorem exists_maximal_disjoint_ideal_of_localization_maximal_zf {A : Type u} [CommRing A]
    (hem : ∀ P : Prop, P ∨ ¬ P) {S : Submonoid A}
    (hloc : ∃ M : Ideal (Localization S), M.IsMaximal) :
    ∃ P : Ideal A,
      Disjoint (P : Set A) (S : Set A) ∧
      ∀ I : Ideal A, Disjoint (I : Set A) (S : Set A) → P ≤ I → I = P := by
  rcases hloc with ⟨M, hM⟩
  exact ⟨Ideal.comap (algebraMap A (Localization S)) M,
    comap_localization_maximal_disjoint_zf hem M hM⟩

/-- Conditional-signature corollary of **Lemma 13(i)** (`main.tex:147–148`,
`Set.Disjoint` form): retains an explicit `(0 : A) ∉ S` guard matching the hypothesis signature of
Theorem 1 (`main.tex:86`) and Lemma 14 (`main.tex:155`) in `arXiv:2404.18351v3`. -/
theorem exists_maximal_disjoint_ideal_of_cond_localization_maximal_zf {A : Type u} [CommRing A]
    (hem : ∀ P : Prop, P ∨ ¬ P) {S : Submonoid A}
    (h0 : (0 : A) ∉ S) (hloc : (0 : A) ∉ S → ∃ M : Ideal (Localization S), M.IsMaximal) :
    ∃ P : Ideal A,
      Disjoint (P : Set A) (S : Set A) ∧
      ∀ I : Ideal A, Disjoint (I : Set A) (S : Set A) → P ≤ I → I = P :=
  exists_maximal_disjoint_ideal_of_localization_maximal_zf hem (hloc h0)

/-- Explicit ideal `(I, c) = { i + c * r | i ∈ I, r : A }` (`0` `Classical.choice`, avoiding
`Submodule.sup` / `CompleteLattice`). -/
@[constructive_zf]
private def adjoinIdeal {A : Type u} [CommRing A] (I : Ideal A) (c : A) : Ideal A where
  carrier := { x : A | ∃ i ∈ I, ∃ r : A, x = i + c * r }
  add_mem' := by
    rintro _ _ ⟨i₁, hi₁, r₁, rfl⟩ ⟨i₂, hi₂, r₂, rfl⟩
    refine ⟨i₁ + i₂, I.add_mem hi₁ hi₂, r₁ + r₂, ?_⟩
    rw [mul_add, add_assoc, add_assoc, add_left_comm (c * r₁) i₂ (c * r₂), ← add_assoc]
  zero_mem' := ⟨0, I.zero_mem, 0, by rw [mul_zero, add_zero]⟩
  smul_mem' := by
    rintro t _ ⟨i, hi, r, rfl⟩
    refine ⟨t * i, I.mul_mem_left t hi, t * r, ?_⟩
    change t * (i + c * r) = t * i + c * (t * r)
    rw [mul_add, ← mul_assoc t c r, mul_comm t c, mul_assoc c t r]

/-- **Lemma 13(ii)** (`main.tex:149, 153`), choice-free ZF formulation
(`[propext, Quot.sound]`, `0` `Classical.choice`): any ideal `I` maximal among ideals disjoint
from a multiplicative subset `S` (written `∀ s ∈ I, s ∈ S → False`) is prime (`I.IsPrime`). -/
@[constructive_zf]
theorem isPrime_of_maximal_disjoint_mem_zf {A : Type u} [CommRing A]
    (hem : ∀ P : Prop, P ∨ ¬ P) {S : Submonoid A} {I : Ideal A}
    (hdisj : ∀ s : A, s ∈ I → s ∈ S → False)
    (hmax : ∀ J : Ideal A, (∀ s : A, s ∈ J → s ∈ S → False) → I ≤ J → J = I) :
    I.IsPrime where
  ne_top' htop := hdisj 1 (htop ▸ Submodule.mem_top) S.one_mem
  mem_or_mem' {a b} hab := by
    rcases hem (a ∈ I) with ha | hna
    · exact Or.inl ha
    · rcases hem (b ∈ I) with hb | hnb
      · exact Or.inr hb
      · have hex_mem :
            ∀ c : A, c ∉ I → ∃ s : A, s ∈ adjoinIdeal I c ∧ s ∈ S := by
          intro c hc
          rcases hem (∃ s : A, s ∈ adjoinIdeal I c ∧ s ∈ S) with hex | hnex
          · exact hex
          · have hJdisj : ∀ s : A, s ∈ adjoinIdeal I c → s ∈ S → False :=
              fun s hsJ hsS => hnex ⟨s, hsJ, hsS⟩
            have hIJ : I ≤ adjoinIdeal I c := fun i hi =>
              ⟨i, hi, 0, by rw [mul_zero, add_zero]⟩
            have hEq : adjoinIdeal I c = I := hmax _ hJdisj hIJ
            have hcJ : c ∈ adjoinIdeal I c :=
              ⟨0, I.zero_mem, 1, by rw [mul_one, zero_add]⟩
            exact False.elim (hc (hEq ▸ hcJ))
        rcases hex_mem a hna with ⟨s, ⟨i₁, hi₁, r₁, rfl⟩, hsS⟩
        rcases hex_mem b hnb with ⟨t, ⟨i₂, hi₂, r₂, rfl⟩, htS⟩
        have hst_eq :
            (i₁ + a * r₁) * (i₂ + b * r₂) =
              i₁ * (i₂ + b * r₂) + (a * r₁) * i₂ + (a * b) * (r₁ * r₂) := by
          rw [add_mul, mul_add (a * r₁) i₂ (b * r₂), ← add_assoc]
          refine congrArg (i₁ * (i₂ + b * r₂) + (a * r₁) * i₂ + ·) ?_
          rw [mul_assoc a r₁ (b * r₂), ← mul_assoc r₁ b r₂, mul_comm r₁ b, mul_assoc b r₁ r₂,
            ← mul_assoc a b (r₁ * r₂)]
        have hstI : (i₁ + a * r₁) * (i₂ + b * r₂) ∈ I := by
          rw [hst_eq]
          exact I.add_mem
            (I.add_mem (I.mul_mem_right _ hi₁) (I.mul_mem_left _ hi₂))
            (I.mul_mem_right _ hab)
        exact False.elim (hdisj _ hstI (S.mul_mem hsS htS))

/-- **Lemma 13(ii)** (`main.tex:149, 153`), ZF `Set.Disjoint` form:
any ideal `I` maximal among ideals disjoint from `S` is prime (proved directly from
`isPrime_of_maximal_disjoint_mem_zf`). -/
theorem isPrime_of_maximal_disjoint_zf {A : Type u} [CommRing A]
    (hem : ∀ P : Prop, P ∨ ¬ P) {S : Submonoid A} {I : Ideal A}
    (hdisj : Disjoint (I : Set A) (S : Set A))
    (hmax : ∀ J : Ideal A, Disjoint (J : Set A) (S : Set A) → I ≤ J → J = I) :
    I.IsPrime :=
  isPrime_of_maximal_disjoint_mem_zf hem
    (fun _ hsI hsS => Set.disjoint_left.mp hdisj hsI hsS)
    (fun J hJdisj => hmax J (Set.disjoint_left.mpr fun _ hsJ hsS => hJdisj _ hsJ hsS))

/-- **Full Lemma 13** (`main.tex:147–149, 151–153`), ZF `Set.Disjoint` form:
if `Localization S` has a maximal ideal, then there exists an ideal `P` of `A` disjoint from `S`,
maximal among ideals disjoint from `S`, and prime. -/
theorem lem_loc_zf {A : Type u} [CommRing A]
    (hem : ∀ P : Prop, P ∨ ¬ P) {S : Submonoid A}
    (hloc : ∃ M : Ideal (Localization S), M.IsMaximal) :
    ∃ P : Ideal A,
      Disjoint (P : Set A) (S : Set A) ∧
      (∀ I : Ideal A, Disjoint (I : Set A) (S : Set A) → P ≤ I → I = P) ∧
      P.IsPrime := by
  rcases exists_maximal_disjoint_ideal_of_localization_maximal_zf hem hloc with ⟨P, hdisj, hmax⟩
  exact ⟨P, hdisj, hmax, isPrime_of_maximal_disjoint_zf hem hdisj hmax⟩

/-! ### Definition 8 & Observations (i)–(ii) (`main.tex:128–133`): Polynomial Domination -/

section PolynomialDomination

variable {R : Type v} {X : Type u}

private theorem coeff_add_eq [CommSemiring R] (f g : MvPolynomial X R) (m : X →₀ ℕ) :
    (f + g).coeff m = f.coeff m + g.coeff m :=
  rfl

/-- **Definition 8** (`main.tex:128`): A polynomial `f : MvPolynomial X R` is *dominated by `x`*
(written `f ≤ x` in the paper) if every monomial `m ∈ f.support` contains a variable
`y ∈ m.support` (`0 < m y`) satisfying `y ≤ x`. -/
@[expose] def IsDominatedBy [CommSemiring R] [LE X] (f : MvPolynomial X R) (x : X) : Prop :=
  ∀ ⦃m : X →₀ ℕ⦄, m ∈ f.support → ∃ y ∈ m.support, y ≤ x

theorem isDominatedBy_def [CommSemiring R] [LE X] (f : MvPolynomial X R) (x : X) :
    IsDominatedBy f x ↔ ∀ ⦃m : X →₀ ℕ⦄, m ∈ f.support → ∃ y ∈ m.support, y ≤ x :=
  Iff.rfl

@[simp]
theorem isDominatedBy_zero [CommSemiring R] [LE X] (x : X) :
    IsDominatedBy (0 : MvPolynomial X R) x := by
  intro m hm
  simp at hm

theorem not_isDominatedBy_C [CommSemiring R] [LE X] {r : R} (hr : r ≠ 0) (x : X) :
    ¬ IsDominatedBy (MvPolynomial.C r : MvPolynomial X R) x := by
  classical
  intro h
  have h0 : (0 : X →₀ ℕ) ∈ (MvPolynomial.C r : MvPolynomial X R).support := by
    rw [MvPolynomial.mem_support_iff]
    simpa using hr
  rcases h h0 with ⟨y, hy, _⟩
  simp at hy

@[simp]
theorem not_isDominatedBy_one [CommSemiring R] [Nontrivial R] [LE X] (x : X) :
    ¬ IsDominatedBy (1 : MvPolynomial X R) x := by
  rw [← map_one MvPolynomial.C]
  exact not_isDominatedBy_C one_ne_zero x

@[simp]
theorem isDominatedBy_X_iff [CommSemiring R] [Nontrivial R] [LE X] (y x : X) :
    IsDominatedBy (MvPolynomial.X y : MvPolynomial X R) x ↔ y ≤ x := by
  classical
  constructor
  · intro h
    have hm : Finsupp.single y 1 ∈ (MvPolynomial.X y : MvPolynomial X R).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.X, MvPolynomial.coeff_monomial]
      simp
    rcases h hm with ⟨z, hz, hzx⟩
    have hzy : z = y := by
      by_contra hne
      rw [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hne] at hz
      exact hz rfl
    exact hzy ▸ hzx
  · intro hyx m hm
    rw [MvPolynomial.X, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm
    split_ifs at hm with hms
    · subst hms
      exact ⟨y, by simp, hyx⟩
    · exact False.elim (hm rfl)

theorem IsDominatedBy.mono [CommSemiring R] [Preorder X] {f : MvPolynomial X R} {x y : X}
    (hf : IsDominatedBy f x) (hxy : x ≤ y) : IsDominatedBy f y := by
  intro m hm
  rcases hf hm with ⟨z, hz, hzx⟩
  exact ⟨z, hz, le_trans hzx hxy⟩

/-- Monomial decomposition of a product without requiring `[DecidableEq X]` in the signature. -/
theorem exists_add_of_mem_support_mul [CommSemiring R] {p q : MvPolynomial X R}
    {m : X →₀ ℕ} (hm : m ∈ (p * q).support) :
    ∃ u ∈ p.support, ∃ v ∈ q.support, u + v = m := by
  classical
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
  rcases Finset.exists_ne_zero_of_sum_ne_zero hm with ⟨uv, huv_anti, huv_ne⟩
  have hu : uv.1 ∈ p.support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul huv_ne)
  have hv : uv.2 ∈ q.support :=
    MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul huv_ne)
  exact ⟨uv.1, hu, uv.2, hv, Finset.mem_antidiagonal.mp huv_anti⟩

theorem IsDominatedBy.add [CommSemiring R] [LE X] {f g : MvPolynomial X R} {x : X}
    (hf : IsDominatedBy f x) (hg : IsDominatedBy g x) :
    IsDominatedBy (f + g) x := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_add_eq] at hm
  by_cases hfm : f.coeff m = 0
  · rw [hfm, zero_add] at hm
    exact hg (MvPolynomial.mem_support_iff.mpr hm)
  · exact hf (MvPolynomial.mem_support_iff.mpr hfm)

theorem IsDominatedBy.mul_left [CommSemiring R] [LE X] (p : MvPolynomial X R)
    {f : MvPolynomial X R} {x : X} (hf : IsDominatedBy f x) :
    IsDominatedBy (p * f) x := by
  intro m hm
  rcases exists_add_of_mem_support_mul hm with ⟨u, _, v, hv, rfl⟩
  rcases hf hv with ⟨y, hyv, hyx⟩
  refine ⟨y, ?_, hyx⟩
  rw [Finsupp.mem_support_iff] at hyv ⊢
  have hv_pos : 0 < v y := Nat.pos_of_ne_zero hyv
  exact Nat.ne_of_gt (Nat.add_pos_right (u y) hv_pos)

theorem IsDominatedBy.mul_right [CommSemiring R] [LE X] {f : MvPolynomial X R} {x : X}
    (hf : IsDominatedBy f x) (p : MvPolynomial X R) :
    IsDominatedBy (f * p) x :=
  mul_comm p f ▸ hf.mul_left p

/-- **Section 3 Observation (i) (linear combination form)** (`main.tex:131`):
If `f ≤ x` and `g ≤ x`, then `p * f + q * g ≤ x` for all `p, q : MvPolynomial X R`. -/
theorem isDominatedBy_linear_comb [CommSemiring R] [LE X] {f g : MvPolynomial X R} {x : X}
    (hf : IsDominatedBy f x) (hg : IsDominatedBy g x) (p q : MvPolynomial X R) :
    IsDominatedBy (p * f + q * g) x :=
  (hf.mul_left p).add (hg.mul_left q)

/-- **Section 3 Observation (i) (ideal form)** (`main.tex:131`):
The set `{ f ∈ R[X] | f ≤ x }` of polynomials dominated by `x` forms an ideal of `R[X]`. -/
def dominatedIdeal (R : Type v) [CommRing R] [LE X] (x : X) : Ideal (MvPolynomial X R) where
  carrier := { f : MvPolynomial X R | IsDominatedBy f x }
  add_mem' hf hg := hf.add hg
  zero_mem' := isDominatedBy_zero x
  smul_mem' p _ hf := hf.mul_left p

@[simp]
theorem mem_dominatedIdeal_iff [CommRing R] [LE X] (f : MvPolynomial X R) (x : X) :
    f ∈ dominatedIdeal R x ↔ IsDominatedBy f x :=
  Iff.rfl

/-- **Section 3 Observation (ii)** (`main.tex:132`):
If `f ≤ x` and `g ≰ x`, then `f + g ≰ x`. -/
theorem not_isDominatedBy_add_right [CommRing R] [LE X] {f g : MvPolynomial X R} {x : X}
    (hf : IsDominatedBy f x) (hg : ¬ IsDominatedBy g x) :
    ¬ IsDominatedBy (f + g) x := by
  intro hfg
  have hg_eq : (-1 : MvPolynomial X R) * f + 1 * (f + g) = g := by ring
  exact hg (hg_eq ▸ isDominatedBy_linear_comb hf hfg (-1) 1)

/-- Filtering a polynomial `f` to monomials satisfying predicate `P`. -/
noncomputable def filterMonomials [CommSemiring R] (P : (X →₀ ℕ) → Prop)
    (f : MvPolynomial X R) : MvPolynomial X R :=
  ∑ m ∈ @Finset.filter _ P (fun m => Classical.propDecidable (P m)) f.support,
    MvPolynomial.monomial m (f.coeff m)

theorem coeff_filterMonomials [CommSemiring R] (P : (X →₀ ℕ) → Prop)
    (f : MvPolynomial X R) (m : X →₀ ℕ) :
    (filterMonomials P f).coeff m =
      @ite _ (P m) (Classical.propDecidable (P m)) (f.coeff m) 0 := by
  classical
  let filt := @Finset.filter _ P (fun k => Classical.propDecidable (P k)) f.support
  change (∑ k ∈ filt, MvPolynomial.monomial k (f.coeff k)).coeff m = _
  rw [MvPolynomial.coeff_sum]
  by_cases hPm : P m
  · simp only [hPm, ↓reduceIte]
    by_cases hm : m ∈ f.support
    · have hm_filt : m ∈ filt := by
        simpa [filt] using And.intro hm hPm
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm
        rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
        intro hbm_eq
        exact False.elim (hbm hbm_eq)
      · intro hnm
        exact False.elim (hnm hm_filt)
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hbm : b ≠ m := by
        intro rfl
        exact hm (Finset.mem_of_mem_filter b hb)
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro hbm_eq
      exact False.elim (hbm hbm_eq)
  · simp only [hPm, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb => ?_
    have hPb : P b := (Finset.mem_filter.mp hb).2
    have hbm : b ≠ m := by
      intro rfl
      exact hPm hPb
    rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
    intro hbm_eq
    exact False.elim (hbm hbm_eq)

theorem filterMonomials_add_not [CommSemiring R] (P : (X →₀ ℕ) → Prop)
    (f : MvPolynomial X R) :
    filterMonomials P f + filterMonomials (fun m => ¬ P m) f = f := by
  ext m
  rw [coeff_add_eq, coeff_filterMonomials, coeff_filterMonomials]
  by_cases hPm : P m
  · simp [hPm]
  · simp [hPm]

/-- Core step of **Lemma 10** (`main.tex:140`): Over a domain `R`, if
`f ≰ x` and `g ≰ x`, then `f * g ≰ x` (splitting `f = f₁ + f₂` and `g = g₁ + g₂` into dominated
and non-dominated monomials and using `NoZeroDivisors (MvPolynomial X R)` on `f₂ * g₂ ≠ 0`). -/
theorem not_isDominatedBy_mul [CommRing R] [IsDomain R] [LE X]
    {f g : MvPolynomial X R} {x : X}
    (hf : ¬ IsDominatedBy f x) (hg : ¬ IsDominatedBy g x) :
    ¬ IsDominatedBy (f * g) x := by
  let DomPred : (X →₀ ℕ) → Prop := fun m => ∃ y ∈ m.support, y ≤ x
  let f₁ : MvPolynomial X R := filterMonomials DomPred f
  let f₂ : MvPolynomial X R := filterMonomials (fun m => ¬ DomPred m) f
  let g₁ : MvPolynomial X R := filterMonomials DomPred g
  let g₂ : MvPolynomial X R := filterMonomials (fun m => ¬ DomPred m) g
  have hf_eq : f₁ + f₂ = f := filterMonomials_add_not DomPred f
  have hg_eq : g₁ + g₂ = g := filterMonomials_add_not DomPred g
  have hf₁_dom : IsDominatedBy f₁ x := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_filterMonomials] at hm
    by_cases hP : DomPred m
    · exact hP
    · simp [hP] at hm
  have hg₁_dom : IsDominatedBy g₁ x := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_filterMonomials] at hm
    by_cases hP : DomPred m
    · exact hP
    · simp [hP] at hm
  have hf₂_ne : f₂ ≠ 0 := by
    intro hf₂0
    apply hf
    rw [← hf_eq, hf₂0, add_zero]
    exact hf₁_dom
  have hg₂_ne : g₂ ≠ 0 := by
    intro hg₂0
    apply hg
    rw [← hg_eq, hg₂0, add_zero]
    exact hg₁_dom
  have hprod_ne : f₂ * g₂ ≠ 0 := mul_ne_zero hf₂_ne hg₂_ne
  have hprod_not_dom : ¬ IsDominatedBy (f₂ * g₂) x := by
    rcases MvPolynomial.support_nonempty.mpr hprod_ne with ⟨m, hm⟩
    intro hdom
    rcases exists_add_of_mem_support_mul hm with ⟨u, hu, v, hv, rfl⟩
    have hu_nd : ¬ DomPred u := by
      intro hPu
      rw [MvPolynomial.mem_support_iff, coeff_filterMonomials] at hu
      simp [hPu] at hu
    have hv_nd : ¬ DomPred v := by
      intro hPv
      rw [MvPolynomial.mem_support_iff, coeff_filterMonomials] at hv
      simp [hPv] at hv
    rcases hdom hm with ⟨y, hy_uv, hyx⟩
    rw [Finsupp.mem_support_iff, Finsupp.add_apply] at hy_uv
    by_cases huy : u y = 0
    · rw [huy, zero_add] at hy_uv
      exact hv_nd ⟨y, Finsupp.mem_support_iff.mpr hy_uv, hyx⟩
    · exact hu_nd ⟨y, Finsupp.mem_support_iff.mpr huy, hyx⟩
  have h_left_dom : IsDominatedBy (f₁ * g₁ + f₁ * g₂ + f₂ * g₁) x :=
    ((hf₁_dom.mul_right g₁).add (hf₁_dom.mul_right g₂)).add (hg₁_dom.mul_left f₂)
  have hfg_decomp : f * g = (f₁ * g₁ + f₁ * g₂ + f₂ * g₁) + f₂ * g₂ := by
    rw [← hf_eq, ← hg_eq]
    ring
  rw [hfg_decomp]
  exact not_isDominatedBy_add_right h_left_dom hprod_not_dom

/-- Prime-ideal characterization of `IsDominatedBy` over a domain `R`:
`f * g ≤ x ↔ f ≤ x ∨ g ≤ x`. -/
theorem isDominatedBy_mul_iff [CommRing R] [IsDomain R] [LE X]
    (f g : MvPolynomial X R) (x : X) :
    IsDominatedBy (f * g) x ↔ IsDominatedBy f x ∨ IsDominatedBy g x := by
  refine ⟨fun hfg => ?_, fun h => h.elim (fun hf => hf.mul_right g) (fun hg => hg.mul_left f)⟩
  by_contra hnot
  push Not at hnot
  exact not_isDominatedBy_mul hnot.1 hnot.2 hfg

theorem isDominatedBy_pow_iff [CommRing R] [IsDomain R] [LE X]
    (f : MvPolynomial X R) (x : X) {r : ℕ} (hr : 0 < r) :
    IsDominatedBy (f ^ r) x ↔ IsDominatedBy f x := by
  induction r with
  | zero => exact False.elim (Nat.lt_irrefl 0 hr)
  | succ k ih =>
      cases k with
      | zero => simp
      | succ n =>
          rw [pow_succ, isDominatedBy_mul_iff, ih (Nat.succ_pos n), or_self]

/-! ### Definition 9 & Lemma 10 (`main.tex:134–141`): Small & Big Polys -/

/-- **Definition 9** (`main.tex:134`): A polynomial `f ∈ R[X]` is *small* if `f ≤ x` for some
`x ∈ X`. -/
@[expose] def IsSmallPoly [CommSemiring R] [LE X] (f : MvPolynomial X R) : Prop :=
  ∃ x : X, IsDominatedBy f x

theorem isSmallPoly_def [CommSemiring R] [LE X] (f : MvPolynomial X R) :
    IsSmallPoly f ↔ ∃ x : X, IsDominatedBy f x :=
  Iff.rfl

/-- **Definition 9** (`main.tex:134`): A polynomial `f ∈ R[X]` is *big* if no `x ∈ X` dominates
`f` (`¬ IsSmallPoly f`). -/
@[expose] def IsBigPoly [CommSemiring R] [LE X] (f : MvPolynomial X R) : Prop :=
  ¬ IsSmallPoly f

theorem isBigPoly_def [CommSemiring R] [LE X] (f : MvPolynomial X R) :
    IsBigPoly f ↔ ¬ IsSmallPoly f :=
  Iff.rfl

@[simp]
theorem isBigPoly_iff_forall_not [CommSemiring R] [LE X] (f : MvPolynomial X R) :
    IsBigPoly f ↔ ∀ x : X, ¬ IsDominatedBy f x :=
  not_exists

theorem isSmallPoly_zero [CommSemiring R] [LE X] [Nonempty X] :
    IsSmallPoly (0 : MvPolynomial X R) := by
  rcases ‹Nonempty X› with ⟨x₀⟩
  exact ⟨x₀, isDominatedBy_zero x₀⟩

theorem isSmallPoly_X [CommSemiring R] [Nontrivial R] [Preorder X] (x : X) :
    IsSmallPoly (MvPolynomial.X x : MvPolynomial X R) :=
  ⟨x, (isDominatedBy_X_iff x x).mpr (le_refl x)⟩

theorem isBigPoly_C [CommSemiring R] [LE X] {r : R} (hr : r ≠ 0) :
    IsBigPoly (MvPolynomial.C r : MvPolynomial X R) :=
  isBigPoly_iff_forall_not _ |>.mpr (not_isDominatedBy_C hr)

theorem isBigPoly_one [CommSemiring R] [Nontrivial R] [LE X] :
    IsBigPoly (1 : MvPolynomial X R) :=
  isBigPoly_iff_forall_not _ |>.mpr not_isDominatedBy_one

/-- **Lemma 10** (`main.tex:138`, product form):
Over a domain `R`, the product of two big polynomials in `R[X]` is big. -/
theorem isBigPoly_mul [CommRing R] [IsDomain R] [LE X] {f g : MvPolynomial X R}
    (hf : IsBigPoly f) (hg : IsBigPoly g) :
    IsBigPoly (f * g) := by
  rw [isBigPoly_iff_forall_not] at hf hg ⊢
  intro x
  exact not_isDominatedBy_mul (hf x) (hg x)

/-- **Lemma 10** (`main.tex:138`, `Submonoid` carrier):
The set `S` of big polynomials in `MvPolynomial X R` forms a multiplicative submonoid. -/
def bigSubmonoid (R : Type v) (X : Type u) [CommRing R] [IsDomain R] [LE X] :
    Submonoid (MvPolynomial X R) where
  carrier := { f : MvPolynomial X R | IsBigPoly f }
  one_mem' := isBigPoly_one
  mul_mem' hf hg := isBigPoly_mul hf hg

@[simp]
theorem mem_bigSubmonoid_iff [CommRing R] [IsDomain R] [LE X] (f : MvPolynomial X R) :
    f ∈ bigSubmonoid R X ↔ IsBigPoly f :=
  Iff.rfl

theorem zero_notMem_bigSubmonoid [CommRing R] [IsDomain R] [LE X] [Nonempty X] :
    (0 : MvPolynomial X R) ∉ bigSubmonoid R X := by
  rw [mem_bigSubmonoid_iff]
  exact fun hbig => hbig isSmallPoly_zero

/-! ### Definitions 11–12 & Lemmas 14–15 (`main.tex:143–145, 155–161`): Small Ideals -/

/-- **Definition 11** (`main.tex:143`): An ideal `I ◁ R[X]` is *small* if every `f ∈ I` is small. -/
def IsSmallIdeal [CommSemiring R] [LE X] (I : Ideal (MvPolynomial X R)) : Prop :=
  ∀ ⦃f : MvPolynomial X R⦄, f ∈ I → IsSmallPoly f

@[simp]
theorem isSmallIdeal_def [CommSemiring R] [LE X] (I : Ideal (MvPolynomial X R)) :
    IsSmallIdeal I ↔ ∀ ⦃f : MvPolynomial X R⦄, f ∈ I → IsSmallPoly f :=
  Iff.rfl

theorem isSmallIdeal_iff_disjoint_bigSubmonoid [CommRing R] [IsDomain R] [LE X]
    (I : Ideal (MvPolynomial X R)) :
    IsSmallIdeal I ↔ Disjoint (I : Set (MvPolynomial X R)) (bigSubmonoid R X : Set _) := by
  rw [Set.disjoint_left]
  constructor
  · intro hI f hfI hfbig
    exact hfbig (hI hfI)
  · intro hdisj f hfI
    by_contra hnsmall
    exact hdisj hfI hnsmall

theorem IsSmallIdeal.nonempty_vars [CommSemiring R] [LE X] {I : Ideal (MvPolynomial X R)}
    (hI : IsSmallIdeal I) : Nonempty X := by
  rcases hI I.zero_mem with ⟨x, _⟩
  exact ⟨x⟩

/-- **Definition 12** (`main.tex:145`): A *maximal small ideal* is a small ideal `P ◁ R[X]` not
properly contained in any other small ideal. -/
@[expose] def IsMaximalSmallIdeal [CommSemiring R] [LE X] (P : Ideal (MvPolynomial X R)) : Prop :=
  IsSmallIdeal P ∧ ∀ ⦃J : Ideal (MvPolynomial X R)⦄, IsSmallIdeal J → P ≤ J → J = P

theorem isMaximalSmallIdeal_iff_not_lt [CommSemiring R] [LE X] (P : Ideal (MvPolynomial X R)) :
    IsMaximalSmallIdeal P ↔
      IsSmallIdeal P ∧ ¬ ∃ J : Ideal (MvPolynomial X R), IsSmallIdeal J ∧ P < J := by
  constructor
  · rintro ⟨hP, hmax⟩
    refine ⟨hP, ?_⟩
    rintro ⟨J, hJ, hPJ⟩
    exact ne_of_lt hPJ (hmax hJ (le_of_lt hPJ)).symm
  · rintro ⟨hP, hno⟩
    refine ⟨hP, fun J hJ hPJ => ?_⟩
    by_contra hne
    exact hno ⟨J, hJ, lt_of_le_of_ne hPJ (Ne.symm hne)⟩

/-- Every maximal small ideal `P ◁ MvPolynomial X R` is prime (applying Lemma 13(ii)
`isPrime_of_maximal_disjoint_zf` to `bigSubmonoid R X`). -/
theorem isPrime_of_isMaximalSmallIdeal [CommRing R] [IsDomain R] [LE X]
    {P : Ideal (MvPolynomial X R)} (hP : IsMaximalSmallIdeal P) :
    P.IsPrime := by
  refine isPrime_of_maximal_disjoint_zf Classical.em
    ((isSmallIdeal_iff_disjoint_bigSubmonoid P).mp hP.1) fun J hJdisj hPJ => ?_
  exact hP.2 ((isSmallIdeal_iff_disjoint_bigSubmonoid J).mpr hJdisj) hPJ

/-- **Lemma 14 Witness Construction** (`main.tex:155–157`):
Pulls back an explicit maximal ideal `M` of `Localization (bigSubmonoid R X)` directly to a
maximal small ideal `P = Ideal.comap (algebraMap _ _) M` of `MvPolynomial X R`. -/
@[expose] noncomputable def localizationMaximalToMaximalSmallIdeal
    [CommRing R] [IsDomain R] [LE X]
    (M : Ideal (Localization (bigSubmonoid R X))) (hM : M.IsMaximal) :
    { P : Ideal (MvPolynomial X R) // IsMaximalSmallIdeal P } := by
  refine ⟨Ideal.comap (algebraMap (MvPolynomial X R) (Localization (bigSubmonoid R X))) M, ?_⟩
  have hdisj_max :=
    comap_localization_maximal_disjoint_zf Classical.em M hM
  refine ⟨(isSmallIdeal_iff_disjoint_bigSubmonoid _).mpr hdisj_max.1, fun J hJ hPJ => ?_⟩
  exact hdisj_max.2 J ((isSmallIdeal_iff_disjoint_bigSubmonoid J).mp hJ) hPJ

/-- **Lemma 14** (`main.tex:155`, with explicit `0 ∉ S` and sharp
`[Nonempty X]`): If `[Nonempty X]` and every localization of `MvPolynomial X R` at a
multiplicative subset `S` with `0 ∉ S` has a maximal ideal, then `MvPolynomial X R` has a maximal
small ideal. -/
theorem exists_isMaximalSmallIdeal [CommRing R] [IsDomain R] [LE X] [Nonempty X]
    (hloc : ∀ S : Submonoid (MvPolynomial X R),
      (0 : MvPolynomial X R) ∉ S → ∃ M : Ideal (Localization S), M.IsMaximal) :
    ∃ P : Ideal (MvPolynomial X R), IsMaximalSmallIdeal P := by
  rcases hloc (bigSubmonoid R X) zero_notMem_bigSubmonoid with ⟨M, hM⟩
  let P := localizationMaximalToMaximalSmallIdeal M hM
  exact ⟨P.1, P.2⟩

/-- **Lemma 15** (`main.tex:159`):
If `Y ⊆ X` is upward compatible (`Definition 4`), then the ideal `Ideal.span (MvPolynomial.X '' Y)`
generated by `Y` in `MvPolynomial X R` is small. -/
theorem isSmallIdeal_span_of_isUpwardCompatible [CommRing R] [Preorder X]
    {Y : Set X} (hY : IsUpwardCompatible Y) :
    IsSmallIdeal (Ideal.span (MvPolynomial.X '' Y) : Ideal (MvPolynomial X R)) := by
  intro g hg
  have hfin : ∀ f ∈ (Ideal.span (MvPolynomial.X '' Y) : Ideal (MvPolynomial X R)),
      ∃ F : Finset X, { z : X | z ∈ F.val } ⊆ Y ∧
        ∀ x : X, IsPosetUpperBound { z : X | z ∈ F.val } x → IsDominatedBy f x := by
    intro f hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨y, hyY, rfl⟩
      refine ⟨{y}, ?_, fun x hx => ?_⟩
      · intro z hz
        have hzy : z = y := Multiset.mem_singleton.mp hz
        exact hzy ▸ hyY
      · by_cases hnt : Nontrivial R
        · exact (isDominatedBy_X_iff y x).mpr (hx (Multiset.mem_singleton_self y))
        · rw [not_nontrivial_iff_subsingleton] at hnt
          have hzero : (MvPolynomial.X y : MvPolynomial X R) = 0 := Subsingleton.elim _ _
          rw [hzero]
          exact isDominatedBy_zero x
    · refine ⟨∅, ?_, fun x _ => isDominatedBy_zero x⟩
      intro z hz
      exact False.elim (Multiset.notMem_zero z hz)
    · rintro a b _ _ ⟨F₁, hF₁Y, ha⟩ ⟨F₂, hF₂Y, hb⟩
      classical
      refine ⟨F₁ ∪ F₂, ?_, fun x hx => ?_⟩
      · intro z hz
        have hz' : z ∈ F₁ ∨ z ∈ F₂ := Finset.mem_union.mp hz
        exact hz'.elim (fun h1 => hF₁Y h1) (fun h2 => hF₂Y h2)
      · have hx₁ : IsPosetUpperBound { z : X | z ∈ F₁.val } x := fun z hz =>
          hx (show z ∈ F₁ ∪ F₂ from Finset.mem_union_left F₂ hz)
        have hx₂ : IsPosetUpperBound { z : X | z ∈ F₂.val } x := fun z hz =>
          hx (show z ∈ F₁ ∪ F₂ from Finset.mem_union_right F₁ hz)
        exact (ha x hx₁).add (hb x hx₂)
    · rintro p a _ ⟨F, hFY, ha⟩
      exact ⟨F, hFY, fun x hx => (ha x hx).mul_left p⟩
  rcases hfin g hg with ⟨F, hFY, hdom⟩
  rcases hY F hFY with ⟨x, hx⟩
  exact ⟨x, hdom x hx⟩

/-! ### Proposition 16 (`main.tex:163–180`) & Remark 17 (`main.tex:182–184`) -/

/-- Variable intersection `Y = P ∩ X` (`main.tex:163`): the set of variables `x : X` whose
corresponding generator `MvPolynomial.X x` lies in `P`. -/
def variableSet [CommSemiring R] (P : Ideal (MvPolynomial X R)) : Set X :=
  { x : X | MvPolynomial.X x ∈ P }

@[simp]
theorem mem_variableSet_iff [CommSemiring R] (P : Ideal (MvPolynomial X R)) (x : X) :
    x ∈ variableSet P ↔ MvPolynomial.X x ∈ P :=
  Iff.rfl

/-- **Proposition 16(iii) Predicate** (`main.tex:166`): `Y ⊆ X` is *maximal compatible* if `Y` is
upward compatible and no upward-compatible `Y' ⊆ X` strictly contains `Y`. -/
@[expose] def IsMaximalCompatible [LE X] (Y : Set X) : Prop :=
  IsUpwardCompatible Y ∧ ∀ ⦃Y' : Set X⦄, IsUpwardCompatible Y' → Y ⊆ Y' → Y' = Y

/-- Every polynomial in `Ideal.span (MvPolynomial.X '' Y)` has at least one variable from `Y` in
every monomial of its support. -/
theorem mem_span_X_image_iff_forall_support [CommRing R] (Y : Set X)
    (f : MvPolynomial X R) :
    f ∈ (Ideal.span (MvPolynomial.X '' Y) : Ideal (MvPolynomial X R)) ↔
      ∀ m ∈ f.support, ∃ z ∈ Y, z ∈ m.support := by
  constructor
  · intro hf
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨z, hzY, rfl⟩ m hm
      classical
      rw [MvPolynomial.X, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hm
      split_ifs at hm with hms
      · subst hms
        exact ⟨z, hzY, by simp⟩
      · exact False.elim (hm rfl)
    · intro m hm
      simp at hm
    · intro a b _ _ ha hb m hm
      rw [MvPolynomial.mem_support_iff, coeff_add_eq] at hm
      by_cases ham : a.coeff m = 0
      · rw [ham, zero_add] at hm
        exact hb m (MvPolynomial.mem_support_iff.mpr hm)
      · exact ha m (MvPolynomial.mem_support_iff.mpr ham)
    · intro p a _ ha m hm
      rcases exists_add_of_mem_support_mul hm with ⟨u, _, v, hv, rfl⟩
      rcases ha v hv with ⟨z, hzY, hzv⟩
      refine ⟨z, hzY, ?_⟩
      rw [Finsupp.mem_support_iff] at hzv ⊢
      exact Nat.ne_of_gt (Nat.add_pos_right (u z) (Nat.pos_of_ne_zero hzv))
  · intro hsupp
    classical
    rw [MvPolynomial.as_sum f]
    refine Submodule.sum_mem _ fun m hm => ?_
    rcases hsupp m hm with ⟨z, hzY, hzm⟩
    have hm_pos : 1 ≤ m z := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hzm)
    let m' : X →₀ ℕ := m - Finsupp.single z 1
    have hm_eq : m' + Finsupp.single z 1 = m := by
      ext w
      by_cases hwz : w = z
      · subst hwz
        simp [m', Nat.sub_add_cancel hm_pos]
      · have hzero : (Finsupp.single z (1 : ℕ)) w = 0 :=
          Finsupp.single_eq_of_ne hwz
        simp [m', hzero]
    have hmon_eq :
        MvPolynomial.monomial m (f.coeff m) =
          MvPolynomial.monomial m' (f.coeff m) * MvPolynomial.X z := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, hm_eq]
    rw [hmon_eq]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨z, hzY, rfl⟩)

/-- Variables lying in `Ideal.span (MvPolynomial.X '' Y)` recover `Y` (`(Y') ∩ X = Y'`,
`main.tex:179`). -/
@[simp]
theorem variableSet_span_X_image [CommRing R] [Nontrivial R] (Y : Set X) :
    variableSet (Ideal.span (MvPolynomial.X '' Y) : Ideal (MvPolynomial X R)) = Y := by
  classical
  ext x
  rw [mem_variableSet_iff, mem_span_X_image_iff_forall_support]
  constructor
  · intro h
    have hm : Finsupp.single x 1 ∈ (MvPolynomial.X x : MvPolynomial X R).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.X, MvPolynomial.coeff_monomial]
      simp
    rcases h _ hm with ⟨z, hzY, hzx⟩
    have hzx_eq : z = x := by
      by_contra hne
      rw [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hne] at hzx
      exact hzx rfl
    exact hzx_eq ▸ hzY
  · intro hxY
    exact (mem_span_X_image_iff_forall_support Y (MvPolynomial.X x)).mp
      (Ideal.subset_span ⟨x, hxY, rfl⟩)

/-- **Proposition 16(i) Inner Claim** (`main.tex:171–173`):
If `P ◁ R[X]` is a maximal small ideal, `f ∈ P`, and `m ∈ f.support`, then there exists a
variable `z ∈ variableSet P` (`Y = P ∩ X`) appearing in `m` (`z ∈ m.support`), proved by showing
that `P ⊔ (m)` is small (hence `m ∈ P`) and applying Lemma 13(ii) (`P.IsPrime`). -/
theorem exists_mem_variableSet_of_mem_support [CommRing R] [IsDomain R] [LE X]
    {P : Ideal (MvPolynomial X R)} (hP : IsMaximalSmallIdeal P)
    {f : MvPolynomial X R} (hfP : f ∈ P) {m : X →₀ ℕ} (hm : m ∈ f.support) :
    ∃ z ∈ variableSet P, z ∈ m.support := by
  classical
  rcases hP.1 hfP with ⟨x₀, hx₀⟩
  rcases hx₀ hm with ⟨x, hxm, _⟩
  let mPoly : MvPolynomial X R := MvPolynomial.monomial m 1
  have hJ_small : IsSmallIdeal (P ⊔ Ideal.span {mPoly}) := by
    intro u hu
    rcases Submodule.mem_sup.mp hu with ⟨g, hgP, qm, hqm, rfl⟩
    rcases Ideal.mem_span_singleton.mp hqm with ⟨q, rfl⟩
    let d : ℕ := g.totalDegree + 1
    let h : MvPolynomial X R := MvPolynomial.X x ^ d * f + g
    have hhP : h ∈ P := P.add_mem (P.mul_mem_left _ hfP) hgP
    rcases hP.1 hhP with ⟨y, hy_dom⟩
    have hg_dom : IsDominatedBy g y := by
      intro v hv
      have hv_deg : (v.sum fun _ e => e) ≤ g.totalDegree := MvPolynomial.le_totalDegree hv
      have hv_not_xf : v ∉ (MvPolynomial.X x ^ d * f).support := by
        intro hvf
        rw [mul_comm, MvPolynomial.X_pow_eq_monomial] at hvf
        rcases exists_add_of_mem_support_mul hvf with ⟨v', _, w, hw, rfl⟩
        have hw_eq : w = Finsupp.single x d := by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hw
          split_ifs at hw with hws
          · exact hws.symm
          · exact False.elim (hw rfl)
        subst hw_eq
        let vw := v' + Finsupp.single x d
        have hdeg_ge : d ≤ (vw.sum fun _ e => e) := by
          have hxs : x ∈ vw.support := by
            rw [Finsupp.mem_support_iff]
            simp [vw, d]
          have hle : vw x ≤ ∑ w' ∈ vw.support, vw w' :=
            Finset.single_le_sum (f := fun w' : X => vw w')
              (fun _ _ => Nat.zero_le _) hxs
          have hx_ge : d ≤ vw x := by simp [vw]
          exact le_trans hx_ge hle
        dsimp only [vw] at hdeg_ge
        exact not_le_of_gt (lt_of_lt_of_le (Nat.lt_succ_self g.totalDegree) hdeg_ge) hv_deg
      have hv_in_h : v ∈ h.support := by
        rw [MvPolynomial.mem_support_iff, coeff_add_eq,
          MvPolynomial.notMem_support_iff.mp hv_not_xf, zero_add]
        exact MvPolynomial.mem_support_iff.mp hv
      exact hy_dom hv_in_h
    let mShift : X →₀ ℕ := m + Finsupp.single x d
    have hmShift_not_g : mShift ∉ g.support := by
      intro hmG
      have hle : (mShift.sum fun _ e => e) ≤ g.totalDegree := MvPolynomial.le_totalDegree hmG
      have hx_le : d ≤ mShift x := by simp [mShift]
      have hx_supp : x ∈ mShift.support := by
        rw [Finsupp.mem_support_iff]
        omega
      have hsum_ge : mShift x ≤ ∑ w ∈ mShift.support, mShift w :=
        Finset.single_le_sum (f := fun w : X => mShift w)
          (fun _ _ => Nat.zero_le _) hx_supp
      have hdeg : g.totalDegree < (mShift.sum fun _ e => e) :=
        lt_of_lt_of_le (Nat.lt_succ_self g.totalDegree) (le_trans hx_le hsum_ge)
      omega
    have hmShift_in_h : mShift ∈ h.support := by
      rw [MvPolynomial.mem_support_iff, coeff_add_eq,
        MvPolynomial.notMem_support_iff.mp hmShift_not_g, add_zero,
        mul_comm, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial, mul_one]
      exact MvPolynomial.mem_support_iff.mp hm
    rcases hy_dom hmShift_in_h with ⟨z, hz_shift, hzy⟩
    have hzm : z ∈ m.support := by
      by_cases hzx : z = x
      · exact hzx ▸ hxm
      · rw [Finsupp.mem_support_iff] at hz_shift ⊢
        have hzero : (Finsupp.single x d) z = 0 := Finsupp.single_eq_of_ne hzx
        rw [Finsupp.add_apply, hzero, add_zero] at hz_shift
        exact hz_shift
    have hmPoly_dom : IsDominatedBy mPoly y := by
      intro v hv
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hv
      split_ifs at hv with hvm
      · subst hvm
        exact ⟨z, hzm, hzy⟩
      · exact False.elim (hv rfl)
    exact ⟨y, hg_dom.add (hmPoly_dom.mul_right q)⟩
  have hmPoly_P : mPoly ∈ P := by
    have hEq : P ⊔ Ideal.span {mPoly} = P := hP.2 hJ_small le_sup_left
    exact hEq ▸ Submodule.mem_sup_right (Ideal.subset_span (Set.mem_singleton mPoly))
  have hP_prime : P.IsPrime := isPrime_of_isMaximalSmallIdeal hP
  have hprod_P : (∏ z ∈ m.support, MvPolynomial.X z ^ m z : MvPolynomial X R) ∈ P := by
    have hmPoly_eq :
        mPoly = ∏ z ∈ m.support, (MvPolynomial.X z : MvPolynomial X R) ^ m z := by
      dsimp only [mPoly]
      rw [MvPolynomial.monomial_eq, map_one, one_mul]
      rfl
    exact hmPoly_eq ▸ hmPoly_P
  rcases hP_prime.prod_mem_iff.mp hprod_P with ⟨z, hzm, hz_pow_P⟩
  exact ⟨z, hP_prime.mem_of_pow_mem (m z) hz_pow_P, hzm⟩

/-- **Proposition 16(i)** (`main.tex:164, 171–175`):
For any maximal small ideal `P ◁ R[X]`, `P` is generated by `Y = variableSet P` (`P = (Y)`). -/
theorem eq_span_variableSet_of_isMaximalSmallIdeal [CommRing R] [IsDomain R] [LE X]
    {P : Ideal (MvPolynomial X R)} (hP : IsMaximalSmallIdeal P) :
    P = Ideal.span (MvPolynomial.X '' variableSet P) := by
  refine le_antisymm (fun f hfP => ?_) ?_
  · rw [mem_span_X_image_iff_forall_support]
    intro m hm
    exact exists_mem_variableSet_of_mem_support hP hfP hm
  · rw [Ideal.span_le]
    rintro _ ⟨z, hz, rfl⟩
    exact hz

/-- **Proposition 16(ii)** (`main.tex:165, 177`):
For any maximal small ideal `P ◁ R[X]`, `Y = variableSet P` is upward compatible (`Definition 4`),
proved via `∑ z ∈ F, MvPolynomial.X z ∈ P`. -/
theorem isUpwardCompatible_variableSet_of_isMaximalSmallIdeal [CommRing R] [IsDomain R] [LE X]
    {P : Ideal (MvPolynomial X R)} (hP : IsMaximalSmallIdeal P) :
    IsUpwardCompatible (variableSet P) := by
  intro F hFY
  let linSum : MvPolynomial X R := ∑ z ∈ F, MvPolynomial.X z
  have hlinP : linSum ∈ P :=
    Submodule.sum_mem P fun z hz => hFY hz
  rcases hP.1 hlinP with ⟨x, hx_dom⟩
  refine ⟨x, fun z hzF => ?_⟩
  have hz_supp : Finsupp.single z 1 ∈ linSum.support := by
    classical
    rw [MvPolynomial.mem_support_iff]
    dsimp only [linSum]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single z]
    · rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
      simp
    · intro w _ hwz
      rw [MvPolynomial.X, MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro h_eq
      exact False.elim (hwz (Finsupp.single_left_injective Nat.one_ne_zero h_eq))
    · intro hnz
      exact False.elim (hnz hzF)
  rcases hx_dom hz_supp with ⟨w, hw_supp, hwx⟩
  have hwz : w = z := by
    by_contra hne
    rw [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hne] at hw_supp
    exact hw_supp rfl
  exact hwz ▸ hwx

/-- **Proposition 16(iii)** (`main.tex:166, 179`):
For any maximal small ideal `P ◁ R[X]`, `Y = variableSet P` is maximal compatible. -/
theorem isMaximalCompatible_variableSet_of_isMaximalSmallIdeal
    [CommRing R] [IsDomain R] [Preorder X]
    {P : Ideal (MvPolynomial X R)} (hP : IsMaximalSmallIdeal P) :
    IsMaximalCompatible (variableSet P) := by
  refine ⟨isUpwardCompatible_variableSet_of_isMaximalSmallIdeal hP, fun Y' hY' hsub => ?_⟩
  have hspan_small : IsSmallIdeal (Ideal.span (MvPolynomial.X '' Y') : Ideal (MvPolynomial X R)) :=
    isSmallIdeal_span_of_isUpwardCompatible hY'
  have hP_le : P ≤ Ideal.span (MvPolynomial.X '' Y') := by
    rw [eq_span_variableSet_of_isMaximalSmallIdeal hP]
    exact Ideal.span_mono (Set.image_mono hsub)
  have hEq : Ideal.span (MvPolynomial.X '' Y') = P := hP.2 hspan_small hP_le
  calc
    Y' = variableSet (Ideal.span (MvPolynomial.X '' Y') : Ideal (MvPolynomial X R)) :=
      (variableSet_span_X_image Y').symm
    _ = variableSet P := congrArg variableSet hEq

/-- **Combined Proposition 16** (`main.tex:163–168`):
For every maximal small ideal `P ◁ R[X]` with `Y = variableSet P`:
`(i)` `P = Ideal.span (MvPolynomial.X '' Y)`, `(ii)` `IsUpwardCompatible Y`, and
`(iii)` `IsMaximalCompatible Y`. -/
theorem prop_main [CommRing R] [IsDomain R] [Preorder X]
    {P : Ideal (MvPolynomial X R)} (hP : IsMaximalSmallIdeal P) :
    P = Ideal.span (MvPolynomial.X '' variableSet P) ∧
      IsUpwardCompatible (variableSet P) ∧
      IsMaximalCompatible (variableSet P) :=
  ⟨eq_span_variableSet_of_isMaximalSmallIdeal hP,
   isUpwardCompatible_variableSet_of_isMaximalSmallIdeal hP,
   isMaximalCompatible_variableSet_of_isMaximalSmallIdeal hP⟩

/-- **Remark 17 Converse** (`main.tex:182–184`):
If `Y ⊆ X` is maximal compatible, then `Ideal.span (MvPolynomial.X '' Y)` is a maximal small
ideal in `MvPolynomial X R`. -/
theorem isMaximalSmallIdeal_span_of_isMaximalCompatible
    [CommRing R] [IsDomain R] [Preorder X]
    {Y : Set X} (hY : IsMaximalCompatible Y) :
    IsMaximalSmallIdeal (Ideal.span (MvPolynomial.X '' Y) : Ideal (MvPolynomial X R)) := by
  let IY : Ideal (MvPolynomial X R) := Ideal.span (MvPolynomial.X '' Y)
  refine ⟨isSmallIdeal_span_of_isUpwardCompatible hY.1, fun J hJ hIY_le => ?_⟩
  refine le_antisymm (fun f hfJ => ?_) hIY_le
  by_contra hf_not_IY
  let HasVarInY : (X →₀ ℕ) → Prop := fun m => ∃ z ∈ Y, z ∈ m.support
  let f_in : MvPolynomial X R := filterMonomials HasVarInY f
  let f_out : MvPolynomial X R := filterMonomials (fun m => ¬ HasVarInY m) f
  have hf_sum : f_in + f_out = f := filterMonomials_add_not HasVarInY f
  have hf_in_IY : f_in ∈ IY := by
    rw [mem_span_X_image_iff_forall_support]
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_filterMonomials] at hm
    by_cases hP : HasVarInY m
    · exact hP
    · simp [hP] at hm
  have hf_out_ne : f_out ≠ 0 := by
    intro h0
    apply hf_not_IY
    rw [← hf_sum, h0, add_zero]
    exact hf_in_IY
  have hf_out_J : f_out ∈ J := by
    have heq : f_out = f - f_in := eq_sub_of_add_eq' hf_sum
    exact heq ▸ J.sub_mem hfJ (hIY_le hf_in_IY)
  rcases MvPolynomial.support_nonempty.mpr hf_out_ne with ⟨m, hm_out⟩
  have hm_no_Y : ¬ HasVarInY m := by
    intro hPm
    rw [MvPolynomial.mem_support_iff, coeff_filterMonomials] at hm_out
    simp [hPm] at hm_out
  have hex_fin : ∀ x ∈ m.support,
      ∃ Fx : Finset X, { z : X | z ∈ Fx.val } ⊆ Y ∧
        ¬ ∃ u : X, x ≤ u ∧ IsPosetUpperBound { z : X | z ∈ Fx.val } u := by
    intro x hxm
    have hx_not_Y : x ∉ Y := fun hxY => hm_no_Y ⟨x, hxY, hxm⟩
    have hnot_compat : ¬ IsUpwardCompatible (insert x Y) := by
      intro hcompat
      have hEq : insert x Y = Y := hY.2 hcompat (Set.subset_insert x Y)
      exact hx_not_Y (hEq ▸ Set.mem_insert x Y)
    rw [isUpwardCompatible_def] at hnot_compat
    push Not at hnot_compat
    rcases hnot_compat with ⟨F, hF_sub, hF_no_ub⟩
    classical
    refine ⟨F.erase x, ?_, ?_⟩
    · intro z hz
      have hzF : z ∈ F := Finset.mem_of_mem_erase hz
      have hne : z ≠ x := Finset.ne_of_mem_erase hz
      rcases Set.mem_insert_iff.mp (hF_sub hzF) with rfl | hzY
      · exact False.elim (hne rfl)
      · exact hzY
    · rintro ⟨u, hxu, hu_erase⟩
      refine hF_no_ub u (fun z hzF => ?_)
      by_cases hzx : z = x
      · exact hzx ▸ hxu
      · exact hu_erase (Finset.mem_erase.mpr ⟨hzx, hzF⟩)
  have hex_all : ∀ S : Finset X,
      (∀ x ∈ S, ∃ Fx : Finset X, { z : X | z ∈ Fx.val } ⊆ Y ∧
        ¬ ∃ u : X, x ≤ u ∧ IsPosetUpperBound { z : X | z ∈ Fx.val } u) →
      ∃ F_all : Finset X, { z : X | z ∈ F_all.val } ⊆ Y ∧
        ∀ x ∈ S, ¬ ∃ u : X, x ≤ u ∧ IsPosetUpperBound { z : X | z ∈ F_all.val } u := by
    intro S
    classical
    induction S using Finset.induction with
    | empty =>
        intro _
        exact ⟨∅, fun _ hz => False.elim (Multiset.notMem_zero _ hz),
          fun _ hx => False.elim (Finset.notMem_empty _ hx)⟩
    | @insert a S ha ih =>
        intro hS
        rcases hS a (Finset.mem_insert_self a S) with ⟨Fa, hFaY, hFa_no⟩
        rcases ih (fun x hx => hS x (Finset.mem_insert_of_mem hx)) with ⟨FS, hFSY, hFS_no⟩
        refine ⟨Fa ∪ FS, fun z hz => ?_, fun x hx => ?_⟩
        · rcases Finset.mem_union.mp hz with hza | hzS
          · exact hFaY hza
          · exact hFSY hzS
        · rintro ⟨u, hxu, hu_ub⟩
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact hFa_no ⟨u, hxu, fun z hz => hu_ub (Finset.mem_union_left FS hz)⟩
          · exact hFS_no x hxS ⟨u, hxu, fun z hz => hu_ub (Finset.mem_union_right Fa hz)⟩
  rcases hex_all m.support hex_fin with ⟨F_all, hF_all_Y, hF_all_no_ub⟩
  classical
  let sumY : MvPolynomial X R := ∑ y ∈ F_all, MvPolynomial.X y
  have hsumY_IY : sumY ∈ IY :=
    Submodule.sum_mem _ fun y hy => Ideal.subset_span ⟨y, hF_all_Y hy, rfl⟩
  let h : MvPolynomial X R := f_out + sumY
  have hhJ : h ∈ J := J.add_mem hf_out_J (hIY_le hsumY_IY)
  rcases hJ hhJ with ⟨u, hu_dom⟩
  have hm_not_sumY : m ∉ sumY.support := by
    intro hms
    rw [MvPolynomial.mem_support_iff] at hms
    dsimp only [sumY] at hms
    rw [MvPolynomial.coeff_sum] at hms
    rcases Finset.exists_ne_zero_of_sum_ne_zero hms with ⟨y, hyF, hy_ne⟩
    rw [MvPolynomial.X, MvPolynomial.coeff_monomial] at hy_ne
    split_ifs at hy_ne with hmy
    · subst hmy
      exact hm_no_Y ⟨y, hF_all_Y hyF, by simp⟩
    · exact hy_ne rfl
  have hm_in_h : m ∈ h.support := by
    rw [MvPolynomial.mem_support_iff, coeff_add_eq,
      MvPolynomial.notMem_support_iff.mp hm_not_sumY, add_zero]
    exact MvPolynomial.mem_support_iff.mp hm_out
  rcases hu_dom hm_in_h with ⟨x, hxm, hxu⟩
  refine hF_all_no_ub x hxm ⟨u, hxu, fun y hyF_all => ?_⟩
  have hy_not_out : Finsupp.single y 1 ∉ f_out.support := by
    intro hyout
    rw [MvPolynomial.mem_support_iff, coeff_filterMonomials] at hyout
    have hPy : HasVarInY (Finsupp.single y 1) := ⟨y, hF_all_Y hyF_all, by simp⟩
    simp [hPy] at hyout
  have hy_in_h : Finsupp.single y 1 ∈ h.support := by
    rw [MvPolynomial.mem_support_iff, coeff_add_eq,
      MvPolynomial.notMem_support_iff.mp hy_not_out, zero_add]
    dsimp only [sumY]
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single y]
    · rw [MvPolynomial.X, MvPolynomial.coeff_monomial]
      simp
    · intro w _ hwy
      rw [MvPolynomial.X, MvPolynomial.coeff_monomial, ite_eq_right_iff]
      intro h_eq
      exact False.elim (hwy (Finsupp.single_left_injective Nat.one_ne_zero h_eq))
    · intro hny
      exact False.elim (hny hyF_all)
  rcases hu_dom hy_in_h with ⟨w, hw_supp, hwu⟩
  have hwy : w = y := by
    by_contra hne
    rw [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne hne] at hw_supp
    exact hw_supp rfl
  exact hwy ▸ hwu

/-- **Remark 17 Bijection** (`main.tex:184`):
Canonical equivalence between maximal compatible subsets of `X` and maximal small ideals of
`MvPolynomial X R`, valid for all variable types `X` and domains `R`. -/
@[expose] noncomputable def maximalCompatibleEquivMaximalSmallIdeal (R : Type v) (X : Type u)
    [CommRing R] [IsDomain R] [Preorder X] :
    { Y : Set X // IsMaximalCompatible Y } ≃
      { P : Ideal (MvPolynomial X R) // IsMaximalSmallIdeal P } where
  toFun Y := ⟨Ideal.span (MvPolynomial.X '' Y.1),
    isMaximalSmallIdeal_span_of_isMaximalCompatible Y.2⟩
  invFun P := ⟨variableSet P.1, isMaximalCompatible_variableSet_of_isMaximalSmallIdeal P.2⟩
  left_inv Y := Subtype.ext (variableSet_span_X_image Y.1)
  right_inv P := Subtype.ext (eq_span_variableSet_of_isMaximalSmallIdeal P.2).symm

@[simp]
theorem maximalCompatibleEquivMaximalSmallIdeal_apply (R : Type v) (X : Type u)
    [CommRing R] [IsDomain R] [Preorder X]
    (Y : { Y : Set X // IsMaximalCompatible Y }) :
    (maximalCompatibleEquivMaximalSmallIdeal R X Y).1 = Ideal.span (MvPolynomial.X '' Y.1) :=
  rfl

@[simp]
theorem maximalCompatibleEquivMaximalSmallIdeal_symm_apply (R : Type v) (X : Type u)
    [CommRing R] [IsDomain R] [Preorder X]
    (P : { P : Ideal (MvPolynomial X R) // IsMaximalSmallIdeal P }) :
    ((maximalCompatibleEquivMaximalSmallIdeal R X).symm P).1 = variableSet P.1 :=
  rfl

end PolynomialDomination

/-- Any polynomial with non-zero constant term (`f.coeff 0 ≠ 0`) is big. -/
theorem isBigPoly_of_coeff_zero_ne_zero {R : Type v} {X : Type u} [CommSemiring R] [LE X]
    {f : MvPolynomial X R} (hf0 : f.coeff 0 ≠ 0) :
    IsBigPoly f := by
  rw [isBigPoly_iff_forall_not]
  intro x hdom
  rcases hdom (MvPolynomial.mem_support_iff.mpr hf0) with ⟨y, hy0, _⟩
  simp at hy0

/-! ### Concrete Section 3 Joint Non-Vacuity Witness (`ℤ[Bool × Bool]`) -/

/-- Concrete intended-domain joint non-vacuity witness for Section 3 on the non-linear diamond
poset `X = Bool × Bool` (product order, where `(false, true)` and `(true, false)` are
incomparable!) over the domain `R = ℤ`:
- `Y = Set.univ` is maximal compatible (despite not being a chain!);
- `X (false, true) + X (true, false)` is small (dominated by `(true, true)`), while
  `1 + X (false, true)` is big (`∈ bigSubmonoid ℤ (Bool × Bool)`);
- `Ideal.span (MvPolynomial.X '' Set.univ)` is a maximal small ideal. -/
theorem polynomialOrder_joint_nonvacuity :
    let X := Bool × Bool
    ∃ (Y : Set X) (P : Ideal (MvPolynomial X ℤ)),
      ¬ IsPosetChain Y ∧
      IsMaximalCompatible Y ∧
      IsMaximalSmallIdeal P ∧
      P = Ideal.span (MvPolynomial.X '' Y) ∧
      IsSmallPoly (MvPolynomial.X (false, true) + MvPolynomial.X (true, false) :
        MvPolynomial X ℤ) ∧
      (1 + MvPolynomial.X (false, true) : MvPolynomial X ℤ) ∈ bigSubmonoid ℤ X := by
  intro X
  have hnot_chain : ¬ IsPosetChain (Set.univ : Set X) := by
    intro hch
    rcases hch (Set.mem_univ ((false, true) : X)) (Set.mem_univ ((true, false) : X)) with h1 | h2
    · have htf : true = false := le_antisymm h1.2 (Bool.false_le true)
      cases htf
    · have htf : true = false := le_antisymm h2.1 (Bool.false_le true)
      cases htf
  have huniv_compat : IsUpwardCompatible (Set.univ : Set X) := by
    intro F _
    exact ⟨(true, true), fun y _ => ⟨Bool.le_true y.1, Bool.le_true y.2⟩⟩
  have huniv_max_compat : IsMaximalCompatible (Set.univ : Set X) :=
    ⟨huniv_compat, fun _ _ hsub => Set.eq_univ_of_univ_subset hsub⟩
  let P : Ideal (MvPolynomial X ℤ) := Ideal.span (MvPolynomial.X '' (Set.univ : Set X))
  have hP_max_small : IsMaximalSmallIdeal P :=
    isMaximalSmallIdeal_span_of_isMaximalCompatible huniv_max_compat
  have hsmall_sum :
      IsSmallPoly (MvPolynomial.X (false, true) + MvPolynomial.X (true, false) :
        MvPolynomial X ℤ) :=
    hP_max_small.1 (P.add_mem
      (Ideal.subset_span ⟨(false, true), Set.mem_univ _, rfl⟩)
      (Ideal.subset_span ⟨(true, false), Set.mem_univ _, rfl⟩))
  have hbig :
      (1 + MvPolynomial.X (false, true) : MvPolynomial X ℤ) ∈ bigSubmonoid ℤ X := by
    rw [mem_bigSubmonoid_iff]
    refine isBigPoly_of_coeff_zero_ne_zero ?_
    rw [coeff_add_eq, MvPolynomial.coeff_one, MvPolynomial.X,
      MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr fun h =>
        False.elim (Finsupp.single_ne_zero.mpr Nat.one_ne_zero h), add_zero]
    exact one_ne_zero
  exact ⟨Set.univ, P, hnot_chain, huniv_max_compat, hP_max_small, rfl, hsmall_sum, hbig⟩

end Papers.arxiv_2404_18351
