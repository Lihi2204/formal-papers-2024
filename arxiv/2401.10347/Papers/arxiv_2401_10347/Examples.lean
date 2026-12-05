module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicanor Carrasco-Vargas, "On a Rice theorem
   for dynamical properties of SFTs on groups", arXiv:2401.10347,
   https://arxiv.org/abs/2401.10347, DOI: https://doi.org/10.1007/s00013-025-02125-x. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.CompletePositiveEntropy
public import PaperLib.GroupTheory.Amenable.Elementary
public import Papers.arxiv_2401_10347.BergerRice

import Mathlib.GroupTheory.OrderOfElement

/-!
# Examples of Berger Properties and Undecidable SFT Properties

Formalizes Section 3.1 (`sec:examples`) of `arXiv:2401.10347` under standard Lean axioms:

* Shared helpers: countability of finitely generated groups (`countable_of_group_fg`) and
  finite-type presentation of the two-point constant binary subshift `constBoolSubshift G`
  (`constBoolSubshift_isSFT`).
* `HasFixedPoint ∨ empty`: construction of an explicit nonempty fixed-point-free SFT
  `fixedPointFreeSFT` over `Fin 3` via cosets of `Subgroup.zpowers s`, showing that allowing the
  empty subshift turns `HasFixedPoint` into a Berger property
  (`property-that-becomes-undecidable-after-we-allow-empty-subshift`).
* Topological transitivity (`HasDenseOrbit`) and minimality (`IsMinimalSubshift`,
  `HasNoProperNonemptySubsystem`) as nonempty Berger properties using `⊤ : MulSubshift PUnit G`
  and `constBoolSubshift G`.
* Negation of the aperiodic domino problem (`¬ HasStronglyAperiodicConfig`) as a nonempty Berger
  property via `⊤ : MulSubshift PUnit G` and `⊤ : MulSubshift Bool G`, specialized to
  `Multiplicative (Fin d → ℤ)` (`1 ≤ d`).
* Topologically complete positive entropy (`MulSubshift.HasTCPE`) as a nonempty Berger property over
  finitely generated infinite amenable groups (in particular `Multiplicative (Fin d → ℤ)` for
  `1 ≤ d`) via `⊤ : MulSubshift Bool G` and `(⊤ : MulSubshift Bool G).sum (⊤ : MulSubshift Bool G)`.
* Conjugacy (`AreConjugate`), factor (`IsFactorOf`), and embedding (`EmbedsInto`) into a fixed
  nonempty SFT `X` (`ex:conjugacy`) over finitely generated amenable groups.

## Source correspondence

* `main.tex` (`arXiv:2401.10347`, lines 256–300): Section 3.1,
  `property-that-becomes-undecidable-after-we-allow-empty-subshift` (lines 259–261), transitivity
  (lines 268–271), minimality (lines 273–275), aperiodic domino problem (lines 277–281), TCPE
  (lines 282–289), and `ex:conjugacy` (lines 290–299).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_10347

open Set Function SymbolicDynamics.FullShift
open scoped Papers.arxiv_2401_10347

/-! ### 1. Shared helpers: countability and finite-type presentation of `constBoolSubshift` -/

section SharedHelpers

/-- Every finitely generated group is countable. -/
theorem countable_of_group_fg (G : Type*) [Group G] [Group.FG G] : Countable G := by
  obtain ⟨k, gen, hgen⟩ := exists_symmetric_fin_generating_map G
  exact (evalWord_surjective hgen).countable

private noncomputable def constMismatchPattern {G : Type*} [Monoid G] (s : G) (b : Bool) :
    Pattern Bool G where
  config g := by
    classical
    exact if g = 1 then b else if g = s then !b else false
  support := by classical exact {1, s}
  condition g hg := by
    classical
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
    simp [hg.1, hg.2]

private lemma constMismatchPattern_occurs_iff {G : Type*} [Monoid G] {s : G} (hs : s ≠ 1)
    (b : Bool) (x : G → Bool) (g : G) :
    (constMismatchPattern s b).mulOccursInAt x g ↔ x g = b ∧ x (g * s) = !b := by
  classical
  simp only [Pattern.mulOccursInAt_iff, constMismatchPattern]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 := h 1 (by simp)
      simpa using h1
    · have h2 := h s (by simp)
      simpa [hs] using h2
  · rintro ⟨hg, hgs⟩ u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · simpa using hg
    · rw [Finset.mem_singleton] at hu'
      subst hu'
      simpa [hs] using hgs

/-- The all-`false` configuration belongs to `constBoolSubshift G`. -/
theorem const_false_mem_constBoolSubshift (G : Type*) [Monoid G] :
    (fun _ : G ↦ false) ∈ constBoolSubshift G := by
  rw [mem_constBoolSubshift_iff]
  intro _ _
  rfl

/-- The all-`true` configuration belongs to `constBoolSubshift G`. -/
theorem const_true_mem_constBoolSubshift (G : Type*) [Monoid G] :
    (fun _ : G ↦ true) ∈ constBoolSubshift G := by
  rw [mem_constBoolSubshift_iff]
  intro _ _
  rfl

/-- Over any monoid `G`, the two-point constant subshift `constBoolSubshift G` is nonempty. -/
theorem constBoolSubshift_nonempty (G : Type*) [Monoid G] :
    ((constBoolSubshift G : MulSubshift Bool G) : Set (G → Bool)).Nonempty :=
  ⟨fun _ ↦ false, const_false_mem_constBoolSubshift G⟩

/-- Over any finitely generated group `G`, `constBoolSubshift G` is a subshift of finite type. -/
theorem constBoolSubshift_isSFT (G : Type*) [Group G] [Group.FG G] :
    IsSFT (constBoolSubshift G) := by
  classical
  obtain ⟨k, gen, hgen⟩ := exists_symmetric_fin_generating_map G
  let S' : Finset G := (Finset.univ.image gen).filter (· ≠ 1)
  let F : Finset (Pattern Bool G) :=
    S'.biUnion fun s ↦ ({false, true} : Finset Bool).image (constMismatchPattern s)
  refine (isSFT_iff_isOfFiniteType).mpr ⟨F, MulSubshift.ext fun x ↦ ?_⟩
  rw [mem_constBoolSubshift_iff, MulSubshift.mem_ofForbidden_iff]
  constructor
  · intro hx p hp g hoc
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hp) with ⟨s, hs, hpb⟩
    have hs1 : s ≠ 1 := (Finset.mem_filter.mp hs).2
    rcases Finset.mem_image.mp hpb with ⟨b, _, rfl⟩
    obtain ⟨h1, h2⟩ := (constMismatchPattern_occurs_iff hs1 b x g).mp hoc
    have heq := (hx g (g * s)).symm.trans h1
    rw [h2] at heq
    cases b <;> cases heq
  · intro hx
    let H : Subgroup G :=
      { carrier := {g : G | ∀ h : G, x (h * g) = x h}
        one_mem' := fun h ↦ by simp
        mul_mem' := fun hg₁ hg₂ h ↦ by rw [← mul_assoc, hg₂ (h * _), hg₁ h]
        inv_mem' := fun {g} hg h ↦ by have h' := hg (h * g⁻¹); simpa using h'.symm }
    have hrange : Set.range gen ⊆ (H : Set G) := by
      rintro _ ⟨i, rfl⟩ h
      by_cases hs1 : gen i = 1
      · simp [hs1]
      · by_contra hne
        have hs' : gen i ∈ S' :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hs1⟩
        have hnot : x (h * gen i) = !(x h) := by
          cases h1 : x h <;> cases h2 : x (h * gen i) <;> simp_all
        have hpF : constMismatchPattern (gen i) (x h) ∈ (↑F : Set (Pattern Bool G)) :=
          Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨gen i, hs',
            Finset.mem_image_of_mem _ (by cases x h <;> simp)⟩)
        exact hx _ hpF h ((constMismatchPattern_occurs_iff hs1 (x h) x h).mpr ⟨rfl, hnot⟩)
    have hle : Subgroup.closure (Set.range gen) ≤ H := (Subgroup.closure_le H).mpr hrange
    have hHtop : H = ⊤ := eq_top_iff.mpr (hgen.closure_eq_top ▸ hle)
    have hconst : ∀ g : G, x g = x 1 := fun g ↦ by
      have hg : g ∈ H := hHtop ▸ Subgroup.mem_top g
      simpa using hg 1
    intro k₁ k₂
    exact (hconst k₁).trans (hconst k₂).symm

end SharedHelpers

/-! ### 2. Fixed points or empty -/

section FixedPointOrEmpty

private noncomputable def fixedPointFreePattern {G : Type*} [Monoid G] (s : G) (a : Fin 3) :
    Pattern (Fin 3) G where
  config g := by
    classical
    exact if g = 1 then a else if g = s then a else 0
  support := by classical exact {1, s}
  condition g hg := by
    classical
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hg
    simp [hg.1, hg.2]

private lemma fixedPointFreePattern_occurs_iff {G : Type*} [Monoid G] {s : G} (hs : s ≠ 1)
    (a : Fin 3) (x : G → Fin 3) (g : G) :
    (fixedPointFreePattern s a).mulOccursInAt x g ↔ x g = a ∧ x (g * s) = a := by
  classical
  simp only [Pattern.mulOccursInAt_iff, fixedPointFreePattern]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h1 := h 1 (by simp)
      simpa using h1
    · have h2 := h s (by simp)
      simpa [hs] using h2
  · rintro ⟨hg, hgs⟩ u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · simpa using hg
    · rw [Finset.mem_singleton] at hu'
      subst hu'
      simpa [hs] using hgs

/-- Explicit `Fin 3`-valued subshift forbidding adjacent `(g, g * s)` monochromatic pairs,
serving as a nonempty fixed-point-free `G`-SFT whenever `s ≠ 1`. -/
def fixedPointFreeSFT {G : Type*} [Monoid G] (s : G) (_hs : s ≠ 1) : MulSubshift (Fin 3) G where
  carrier := {x : G → Fin 3 | ∀ g : G, x (g * s) ≠ x g}
  isClosed := by
    have heq : {x : G → Fin 3 | ∀ g : G, x (g * s) ≠ x g} =
        ⋂ g : G, {x : G → Fin 3 | x (g * s) = x g}ᶜ := by
      ext x
      simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
    rw [heq]
    refine isClosed_iInter fun g ↦ IsOpen.isClosed_compl ?_
    have hcont : Continuous fun x : G → Fin 3 ↦ (x (g * s), x g) :=
      (continuous_apply (g * s)).prodMk (continuous_apply g)
    exact (isOpen_discrete {p : Fin 3 × Fin 3 | p.1 = p.2}).preimage hcont
  mapsTo h x hx g := by
    simpa [mulShift_apply, mul_assoc] using hx (h * g)

theorem fixedPointFreeSFT_def {G : Type*} [Monoid G] (s : G) (hs : s ≠ 1) :
    (fixedPointFreeSFT s hs : Set (G → Fin 3)) =
      {x : G → Fin 3 | ∀ g : G, x (g * s) ≠ x g} := by rfl

@[simp]
theorem mem_fixedPointFreeSFT_iff {G : Type*} [Monoid G] {s : G} {hs : s ≠ 1}
    {x : G → Fin 3} :
    x ∈ fixedPointFreeSFT s hs ↔ ∀ g : G, x (g * s) ≠ x g := Iff.rfl

/-- `fixedPointFreeSFT s hs` is a subshift of finite type. -/
theorem fixedPointFreeSFT_isSFT {G : Type*} [Monoid G] [IsLeftCancelMul G] (s : G) (hs : s ≠ 1) :
    IsSFT (fixedPointFreeSFT s hs) := by
  classical
  let F : Finset (Pattern (Fin 3) G) :=
    (Finset.univ : Finset (Fin 3)).image (fixedPointFreePattern s)
  refine (isSFT_iff_isOfFiniteType).mpr ⟨F, MulSubshift.ext fun x ↦ ?_⟩
  rw [mem_fixedPointFreeSFT_iff, MulSubshift.mem_ofForbidden_iff]
  constructor
  · intro hx p hp g hoc
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp) with ⟨a, _, rfl⟩
    obtain ⟨h1, h2⟩ := (fixedPointFreePattern_occurs_iff hs a x g).mp hoc
    exact hx g (h2.trans h1.symm)
  · intro hx g heq
    have hpF : fixedPointFreePattern s (x g) ∈ (↑F : Set (Pattern (Fin 3) G)) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ (x g)))
    exact hx _ hpF g ((fixedPointFreePattern_occurs_iff hs (x g) x g).mpr ⟨rfl, heq⟩)

/-- `fixedPointFreeSFT s hs` contains no shift-fixed configuration. -/
theorem not_hasFixedPoint_fixedPointFreeSFT {G : Type*} [Monoid G] (s : G) (hs : s ≠ 1) :
    ¬ HasFixedPoint (fixedPointFreeSFT s hs) := by
  rw [hasFixedPoint_iff]
  rintro ⟨x, hx, hfix⟩
  have h1 := congrFun (hfix s) 1
  simp only [mulShift_apply, mul_one] at h1
  have h2 := mem_fixedPointFreeSFT_iff.mp hx 1
  rw [one_mul] at h2
  exact h2 h1

/-- For any `s ≠ 1` in a group `G`, `fixedPointFreeSFT s hs` is nonempty, constructed by coloring
each left coset of `Subgroup.zpowers s` along powers of `s`. -/
theorem fixedPointFreeSFT_nonempty {G : Type*} [Group G] (s : G) (hs : s ≠ 1) :
    ((fixedPointFreeSFT s hs : MulSubshift (Fin 3) G) : Set (G → Fin 3)).Nonempty := by
  classical
  let Z : Subgroup G := Subgroup.zpowers s
  let rep : G → G := fun g ↦ Quotient.out (QuotientGroup.mk (s := Z) g)
  have hrep_mem : ∀ g : G, (rep g)⁻¹ * g ∈ Z := fun g ↦ by
    have hq : QuotientGroup.mk (s := Z) (rep g) = QuotientGroup.mk (s := Z) g :=
      Quotient.out_eq (QuotientGroup.mk (s := Z) g)
    exact QuotientGroup.leftRel_apply.mp (Quotient.exact hq)
  have hrep_mul : ∀ g : G, rep (g * s) = rep g := fun g ↦ by
    have hq : QuotientGroup.mk (s := Z) (g * s) = QuotientGroup.mk (s := Z) g := by
      refine Quotient.sound (QuotientGroup.leftRel_apply.mpr ?_)
      have hsZ : s⁻¹ ∈ Z := Z.inv_mem (Subgroup.mem_zpowers s)
      simpa [mul_inv_rev, mul_assoc] using hsZ
    dsimp only [rep]
    rw [hq]
  by_cases hm0 : orderOf s = 0
  · have hzpow_inj : Injective (fun k : ℤ ↦ s ^ k) := fun k₁ k₂ heq ↦ by
      change s ^ k₁ = s ^ k₂ at heq
      have h1 : s ^ (k₁ - k₂) = 1 := by rw [zpow_sub, heq, mul_inv_cancel]
      by_contra hne
      have hpos : 0 < (k₁ - k₂).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)
      have hpow : s ^ (k₁ - k₂).natAbs = 1 := by
        rcases Int.natAbs_eq (k₁ - k₂) with h | h
        · have : s ^ ((k₁ - k₂).natAbs : ℤ) = 1 := h ▸ h1
          simpa using this
        · have : (s ^ ((k₁ - k₂).natAbs : ℤ))⁻¹ = 1 := by
            rw [← zpow_neg, ← h]
            exact h1
          simpa using inv_eq_one.mp this
      have hord_pos : 0 < orderOf s := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
        ⟨(k₁ - k₂).natAbs, hpos, hpow⟩)
      omega
    let k : G → ℤ := fun g ↦ Classical.choose (Subgroup.mem_zpowers_iff.mp (hrep_mem g))
    have hk_eq : ∀ g : G, s ^ k g = (rep g)⁻¹ * g := fun g ↦
      Classical.choose_spec (Subgroup.mem_zpowers_iff.mp (hrep_mem g))
    have hk_mul : ∀ g : G, k (g * s) = k g + 1 := fun g ↦ hzpow_inj (by
      change s ^ k (g * s) = s ^ (k g + 1)
      rw [hk_eq (g * s), hrep_mul g, zpow_add_one, hk_eq g, mul_assoc])
    refine ⟨fun g ↦ if k g % 2 = 0 then 0 else 1, mem_fixedPointFreeSFT_iff.mpr fun g ↦ ?_⟩
    rw [hk_mul g]
    by_cases hmod : k g % 2 = 0
    · have hmod1 : (k g + 1) % 2 ≠ 0 := by omega
      simp [hmod, hmod1]
    · have hmod1 : (k g + 1) % 2 = 0 := by omega
      simp [hmod, hmod1]
  · have hm_pos : 0 < orderOf s := Nat.pos_of_ne_zero hm0
    have hm_ne1 : orderOf s ≠ 1 := fun h1 ↦ hs (orderOf_eq_one_iff.mp h1)
    have hm_ge2 : 2 ≤ orderOf s := by omega
    have hex_nat : ∀ g : G, ∃ n : ℕ, n < orderOf s ∧ s ^ n = (rep g)⁻¹ * g := fun g ↦ by
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hrep_mem g)
      refine ⟨j.natMod (orderOf s), ?_, ?_⟩
      · have hmod_lt : j % (orderOf s : ℤ) < (orderOf s : ℤ) :=
          Int.emod_lt_of_pos j (Int.natCast_pos.mpr hm_pos)
        have hmod_nn : 0 ≤ j % (orderOf s : ℤ) :=
          Int.emod_nonneg j (Int.natCast_ne_zero.mpr hm0)
        dsimp only [Int.natMod]
        omega
      · have hdecomp : (orderOf s : ℤ) * (j / (orderOf s : ℤ)) +
            (j.natMod (orderOf s) : ℤ) = j := by
          have hmod_nn : 0 ≤ j % (orderOf s : ℤ) :=
            Int.emod_nonneg j (Int.natCast_ne_zero.mpr hm0)
          have hnat : (j.natMod (orderOf s) : ℤ) = j % (orderOf s : ℤ) :=
            Int.toNat_of_nonneg hmod_nn
          rw [hnat]
          exact Int.mul_ediv_add_emod j (orderOf s : ℤ)
        have hzm : s ^ ((orderOf s : ℤ) * (j / (orderOf s : ℤ))) = 1 := by
          rw [zpow_mul, zpow_natCast, pow_orderOf_eq_one s, one_zpow]
        calc s ^ (j.natMod (orderOf s))
            = s ^ ((j.natMod (orderOf s) : ℤ)) := (zpow_natCast s _).symm
          _ = 1 * s ^ ((j.natMod (orderOf s) : ℤ)) := (one_mul _).symm
          _ = s ^ ((orderOf s : ℤ) * (j / (orderOf s : ℤ))) *
                s ^ ((j.natMod (orderOf s) : ℤ)) := by rw [hzm]
          _ = s ^ ((orderOf s : ℤ) * (j / (orderOf s : ℤ)) +
                (j.natMod (orderOf s) : ℤ)) := (zpow_add s _ _).symm
          _ = s ^ j := by rw [hdecomp]
          _ = (rep g)⁻¹ * g := hj
    let n : G → ℕ := fun g ↦ Classical.choose (hex_nat g)
    have hn_lt : ∀ g : G, n g < orderOf s := fun g ↦ (Classical.choose_spec (hex_nat g)).1
    have hn_eq : ∀ g : G, s ^ n g = (rep g)⁻¹ * g := fun g ↦
      (Classical.choose_spec (hex_nat g)).2
    have huniq : ∀ {k₁ k₂ : ℕ}, k₁ < orderOf s → k₂ < orderOf s → s ^ k₁ = s ^ k₂ → k₁ = k₂ := by
      intro k₁ k₂ h1 h2 heq
      rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
      · have hdiff : s ^ (k₂ - k₁) = 1 := by
          have : s ^ k₁ * s ^ (k₂ - k₁) = s ^ k₂ := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
          rw [heq] at this
          simpa using mul_left_cancel (a := s ^ k₂) (this.trans (mul_one _).symm)
        have hle := orderOf_le_of_pow_eq_one (by omega) hdiff
        omega
      · rfl
      · have hdiff : s ^ (k₁ - k₂) = 1 := by
          have : s ^ k₂ * s ^ (k₁ - k₂) = s ^ k₁ := by rw [← pow_add, Nat.add_sub_cancel' hgt.le]
          rw [← heq] at this
          simpa using mul_left_cancel (a := s ^ k₁) (this.trans (mul_one _).symm)
        have hle := orderOf_le_of_pow_eq_one (by omega) hdiff
        omega
    refine ⟨fun g ↦ if n g + 1 = orderOf s then 2 else if n g % 2 = 0 then 0 else 1,
      mem_fixedPointFreeSFT_iff.mpr fun g ↦ ?_⟩
    by_cases hlast : n g + 1 = orderOf s
    · have hnext0 : n (g * s) = 0 := huniq (hn_lt (g * s)) hm_pos (by
        rw [hn_eq (g * s), hrep_mul g, pow_zero, ← pow_orderOf_eq_one s, ← hlast, pow_succ,
          hn_eq g, mul_assoc])
      have h0not : (0 : ℕ) + 1 ≠ orderOf s := by omega
      simp [hlast, hnext0, h0not]
    · have hlt' : n g + 1 < orderOf s := Nat.lt_of_le_of_ne (hn_lt g) hlast
      have hnext : n (g * s) = n g + 1 := huniq (hn_lt (g * s)) hlt' (by
        rw [hn_eq (g * s), hrep_mul g, pow_succ, hn_eq g, mul_assoc])
      rw [hnext]
      by_cases hlast' : n g + 1 + 1 = orderOf s
      · simp only [hlast', ↓reduceIte, hlast]
        split_ifs <;> decide
      · simp only [hlast', ↓reduceIte, hlast]
        by_cases hmod : n g % 2 = 0
        · have hmod1 : (n g + 1) % 2 ≠ 0 := by omega
          simp [hmod, hmod1]
        · have hmod1 : (n g + 1) % 2 = 0 := by omega
          simp [hmod, hmod1]

/-- Having a fixed point or being empty is a dynamical property of `G`-subshifts. -/
theorem isDynamicalProperty_hasFixedPoint_or_empty (G : Type*) [Monoid G] :
    IsDynamicalProperty G (fun {A} _ X ↦ HasFixedPoint X ∨ (X : Set (G → A)) = ∅) := by
  rw [isDynamicalProperty_def]
  intro A B _ _ _ _ _ _ X Y e hX
  rcases hX with hfix | hbot
  · exact .inl ((isDynamicalProperty_hasFixedPoint G).iff_of_equiv e |>.mp hfix)
  · exact .inr (Set.eq_empty_of_forall_notMem fun y hy ↦ hbot.subset (e.symm ⟨y, hy⟩).2)

/-- Example (`property-that-becomes-undecidable-after-we-allow-empty-subshift`): over any nontrivial
group `G`, "`HasFixedPoint` or empty" is a Berger property (taking `X_pos = ⊥` and
`X_neg = fixedPointFreeSFT s hs`). -/
theorem isBergerProperty_hasFixedPoint_or_empty (G : Type*) [Group G] [Nontrivial G] :
    IsBergerProperty G (fun {A} _ X ↦ HasFixedPoint X ∨ (X : Set (G → A)) = ∅) := by
  obtain ⟨s, hs⟩ := exists_ne (1 : G)
  rw [isBergerProperty_def]
  refine ⟨isDynamicalProperty_hasFixedPoint_or_empty G,
    PUnit, inferInstance, inferInstance, inferInstance, ⊥,
    Fin 3, inferInstance, inferInstance, inferInstance, fixedPointFreeSFT s hs,
    isSFT_bot, fixedPointFreeSFT_isSFT s hs, .inr MulSubshift.coe_bot, ?_, ?_⟩
  · rintro B _ _ _ Z _ ⟨Φ, hΦ⟩ (hfix | hbot)
    · exact not_hasFixedPoint_fixedPointFreeSFT s hs (hfix.of_isFactorMap hΦ)
    · obtain ⟨y₀, hy₀⟩ := fixedPointFreeSFT_nonempty s hs
      obtain ⟨z₀, _⟩ := hΦ.2 ⟨y₀, hy₀⟩
      exact hbot.subset z₀.2
  · exact ⟨fun x ↦ False.elim x.2,
      continuous_iff_continuousAt.mpr fun x ↦ False.elim x.2,
      fun _ x ↦ False.elim x.2⟩

/-- If `G` has undecidable domino problem, then "`HasFixedPoint` or empty" is undecidable from
SFT presentations. -/
theorem not_decidableOnPresentations_hasFixedPoint_or_empty {G : Type*} {ι : Type} [Group G]
    [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G) :
    ¬ DecidableOnPresentations gen
      (fun {A} _ X ↦ HasFixedPoint X ∨ (X : Set (G → A)) = ∅) := by
  have _ := hG.fg
  have _ : Nontrivial G :=
    nontrivial_of_not_computablePred_dominoProblem (hasUndecidableDominoProblem_iff.mp hG gen hgen)
  exact not_decidableOnPresentations_of_isBergerProperty gen hgen hG
    (isBergerProperty_hasFixedPoint_or_empty G)

end FixedPointOrEmpty

/-! ### 3. Topological transitivity (`HasDenseOrbit`) -/

section TopologicalTransitivity

/-- A subshift `X : MulSubshift A G` has a **dense orbit** (is topologically transitive) if it
contains a configuration whose shift orbit `{X.restrictShift g x | g : G}` is dense in `X`. -/
def HasDenseOrbit {A G : Type*} [TopologicalSpace A] [Monoid G] (X : MulSubshift A G) : Prop :=
  ∃ x : X, Dense (Set.range fun g : G ↦ X.restrictShift g x)

theorem hasDenseOrbit_def {A G : Type*} [TopologicalSpace A] [Monoid G] (X : MulSubshift A G) :
    HasDenseOrbit X = ∃ x : X, Dense (Set.range fun g : G ↦ X.restrictShift g x) := by rfl

@[simp]
theorem hasDenseOrbit_iff {A G : Type*} [TopologicalSpace A] [Monoid G] {X : MulSubshift A G} :
    HasDenseOrbit X ↔ ∃ x : X, Dense (Set.range fun g : G ↦ X.restrictShift g x) := Iff.rfl

/-- Having a dense orbit is a dynamical property of `G`-subshifts. -/
theorem isDynamicalProperty_hasDenseOrbit (G : Type*) [Monoid G] :
    IsDynamicalProperty G HasDenseOrbit := by
  rw [isDynamicalProperty_def]
  intro A B _ _ _ _ _ _ X Y e hx
  rw [hasDenseOrbit_iff] at hx ⊢
  rcases hx with ⟨x, hxd⟩
  refine ⟨e x, ?_⟩
  have himg : (Set.range fun g : G ↦ Y.restrictShift g (e x)) =
      e.toHomeomorph '' (Set.range fun g : G ↦ X.restrictShift g x) := by
    ext y
    simp only [Set.mem_range, Set.mem_image, MulSubshiftEquiv.toHomeomorph_apply]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨X.restrictShift g x, ⟨g, rfl⟩, e.map_restrictShift g x⟩
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, (e.map_restrictShift g x).symm⟩
  rw [dense_iff_closure_eq, himg, ← e.toHomeomorph.image_closure, hxd.closure_eq, Set.image_univ]
  exact e.toHomeomorph.surjective.range_eq

/-- The one-point full shift `⊤ : MulSubshift PUnit G` has a dense orbit. -/
theorem hasDenseOrbit_top_punit (G : Type*) [Monoid G] :
    HasDenseOrbit (⊤ : MulSubshift PUnit G) := by
  let x₀ : (⊤ : MulSubshift PUnit G) := ⟨fun _ ↦ PUnit.unit, trivial⟩
  refine ⟨x₀, ?_⟩
  have hrange : (Set.range fun g : G ↦ (⊤ : MulSubshift PUnit G).restrictShift g x₀) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun y ↦ ⟨1, Subtype.ext (funext fun _ ↦ rfl)⟩
  rw [hrange]
  exact dense_univ

/-- No subshift factoring onto `constBoolSubshift G` has a dense orbit. -/
theorem not_hasDenseOrbit_of_isFactorMap_constBoolSubshift {B G : Type*} [TopologicalSpace B]
    [Monoid G] {Z : MulSubshift B G} {Φ : Z → constBoolSubshift G}
    (hΦ : Z.IsFactorMap (constBoolSubshift G) Φ) :
    ¬ HasDenseOrbit Z := by
  rintro ⟨z, hz⟩
  let c₀ : constBoolSubshift G := ⟨fun _ ↦ false, const_false_mem_constBoolSubshift G⟩
  let c₁ : constBoolSubshift G := ⟨fun _ ↦ true, const_true_mem_constBoolSubshift G⟩
  have heval1 : Continuous fun y : constBoolSubshift G ↦ y.1 1 :=
    (continuous_apply 1).comp continuous_subtype_val
  let U₀ : Set Z := Φ ⁻¹' (fun y : constBoolSubshift G ↦ y.1 1) ⁻¹' {false}
  let U₁ : Set Z := Φ ⁻¹' (fun y : constBoolSubshift G ↦ y.1 1) ⁻¹' {true}
  have hU₀_open : IsOpen U₀ := ((isOpen_discrete _).preimage heval1).preimage hΦ.1.1
  have hU₁_open : IsOpen U₁ := ((isOpen_discrete _).preimage heval1).preimage hΦ.1.1
  have hU₀_ne : U₀.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hΦ.2 c₀
    exact ⟨z₀, by simp [U₀, hz₀, c₀]⟩
  have hU₁_ne : U₁.Nonempty := by
    obtain ⟨z₁, hz₁⟩ := hΦ.2 c₁
    exact ⟨z₁, by simp [U₁, hz₁, c₁]⟩
  obtain ⟨w₀, ⟨g₀, hg₀⟩, hw₀⟩ := hz.exists_mem_open hU₀_open hU₀_ne
  obtain ⟨w₁, ⟨g₁, hg₁⟩, hw₁⟩ := hz.exists_mem_open hU₁_open hU₁_ne
  rw [← hg₀] at hw₀
  rw [← hg₁] at hw₁
  have hinv : ∀ g : G, (Φ (Z.restrictShift g z)).1 1 = (Φ z).1 1 := fun g ↦ by
    have hshift := congrArg (fun y : constBoolSubshift G ↦ y.1 1) (hΦ.1.2 g z)
    change (Φ (Z.restrictShift g z)).1 1 = (Φ z).1 (g * 1) at hshift
    exact hshift.trans ((mem_constBoolSubshift_iff.mp (Φ z).2) (g * 1) 1)
  have hf : (Φ z).1 1 = false := (hinv g₀).symm.trans (by simpa [U₀] using hw₀)
  have ht : (Φ z).1 1 = true := (hinv g₁).symm.trans (by simpa [U₁] using hw₁)
  exact Bool.false_ne_true (hf.symm.trans ht)

/-- Transitivity (`HasDenseOrbit`) is a nonempty-witness Berger property over any finitely
generated group. -/
theorem isNonemptyBergerProperty_hasDenseOrbit (G : Type*) [Group G] [Group.FG G] :
    IsNonemptyBergerProperty G HasDenseOrbit := by
  rw [isNonemptyBergerProperty_def]
  refine ⟨isDynamicalProperty_hasDenseOrbit G,
    PUnit, inferInstance, inferInstance, inferInstance, ⊤,
    Bool, inferInstance, inferInstance, inferInstance, constBoolSubshift G,
    isSFT_top, constBoolSubshift_isSFT G, ⟨fun _ ↦ PUnit.unit, trivial⟩,
    hasDenseOrbit_top_punit G, ?_, ?_⟩
  · rintro B _ _ _ Z _ ⟨Φ, hΦ⟩
    exact not_hasDenseOrbit_of_isFactorMap_constBoolSubshift hΦ
  · refine ⟨fun _ ↦ ⟨fun _ ↦ false, const_false_mem_constBoolSubshift G⟩,
      continuous_const, fun _ _ ↦ rfl⟩

/-- Transitivity (`HasDenseOrbit`) is a Berger property over any finitely generated group. -/
theorem isBergerProperty_hasDenseOrbit (G : Type*) [Group G] [Group.FG G] :
    IsBergerProperty G HasDenseOrbit :=
  (isNonemptyBergerProperty_hasDenseOrbit G).toIsBergerProperty

/-- "`HasDenseOrbit` or empty" is a Berger property over any finitely generated group. -/
theorem isBergerProperty_hasDenseOrbit_or_empty (G : Type*) [Group G] [Group.FG G] :
    IsBergerProperty G (fun {A} _ X ↦ HasDenseOrbit X ∨ (X : Set (G → A)) = ∅) :=
  (isNonemptyBergerProperty_hasDenseOrbit G).or_empty

/-- "`HasDenseOrbit` and nonempty" is a Berger property over any finitely generated group. -/
theorem isBergerProperty_hasDenseOrbit_and_nonempty (G : Type*) [Group G] [Group.FG G] :
    IsBergerProperty G (fun {A} _ X ↦ HasDenseOrbit X ∧ (X : Set (G → A)).Nonempty) :=
  (isNonemptyBergerProperty_hasDenseOrbit G).and_nonempty

/-- Topological transitivity (`HasDenseOrbit`) is undecidable from `G`-SFT presentations whenever
`G` has undecidable domino problem. -/
theorem not_decidableOnPresentations_hasDenseOrbit {G : Type*} {ι : Type} [Group G]
    [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G) :
    ¬ DecidableOnPresentations gen HasDenseOrbit := by
  have _ := hG.fg
  exact not_decidableOnPresentations_of_isBergerProperty gen hgen hG
    (isBergerProperty_hasDenseOrbit G)

/-- "`HasDenseOrbit` or empty" is undecidable from `G`-SFT presentations whenever `G` has
undecidable domino problem. -/
theorem not_decidableOnPresentations_hasDenseOrbit_or_empty {G : Type*} {ι : Type} [Group G]
    [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G) :
    ¬ DecidableOnPresentations gen (fun {A} _ X ↦ HasDenseOrbit X ∨ (X : Set (G → A)) = ∅) := by
  have _ := hG.fg
  exact not_decidableOnPresentations_of_isBergerProperty gen hgen hG
    (isBergerProperty_hasDenseOrbit_or_empty G)

/-- "`HasDenseOrbit` and nonempty" is undecidable from `G`-SFT presentations whenever `G` has
undecidable domino problem. -/
theorem not_decidableOnPresentations_hasDenseOrbit_and_nonempty {G : Type*} {ι : Type} [Group G]
    [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G) :
    ¬ DecidableOnPresentations gen
      (fun {A} _ X ↦ HasDenseOrbit X ∧ (X : Set (G → A)).Nonempty) := by
  have _ := hG.fg
  exact not_decidableOnPresentations_of_isBergerProperty gen hgen hG
    (isBergerProperty_hasDenseOrbit_and_nonempty G)

end TopologicalTransitivity

/-! ### 4. Minimality (`IsMinimalSubshift` and `HasNoProperNonemptySubsystem`) -/

section Minimality

/-- A subshift `X : MulSubshift A G` is **minimal** if it is nonempty and admits no proper
nonempty subshift `Y < X`. -/
def IsMinimalSubshift {A G : Type*} [TopologicalSpace A] [Monoid G]
    (X : MulSubshift A G) : Prop :=
  (X : Set (G → A)).Nonempty ∧ ∀ Y : MulSubshift A G, Y ≤ X → (Y : Set (G → A)).Nonempty → Y = X

theorem isMinimalSubshift_def {A G : Type*} [TopologicalSpace A] [Monoid G]
    (X : MulSubshift A G) :
    IsMinimalSubshift X =
      ((X : Set (G → A)).Nonempty ∧
        ∀ Y : MulSubshift A G, Y ≤ X → (Y : Set (G → A)).Nonempty → Y = X) := by rfl

@[simp]
theorem isMinimalSubshift_iff {A G : Type*} [TopologicalSpace A] [Monoid G]
    {X : MulSubshift A G} :
    IsMinimalSubshift X ↔
      (X : Set (G → A)).Nonempty ∧
        ∀ Y : MulSubshift A G, Y ≤ X → (Y : Set (G → A)).Nonempty → Y = X := Iff.rfl

/-- A subshift `X : MulSubshift A G` has **no proper nonempty subsystem** (satisfied by minimal
subshifts and the empty subshift `⊥`). -/
def HasNoProperNonemptySubsystem {A G : Type*} [TopologicalSpace A] [Monoid G]
    (X : MulSubshift A G) : Prop :=
  ∀ Y : MulSubshift A G, Y ≤ X → (Y : Set (G → A)).Nonempty → Y = X

theorem hasNoProperNonemptySubsystem_def {A G : Type*} [TopologicalSpace A] [Monoid G]
    (X : MulSubshift A G) :
    HasNoProperNonemptySubsystem X =
      ∀ Y : MulSubshift A G, Y ≤ X → (Y : Set (G → A)).Nonempty → Y = X := by rfl

@[simp]
theorem hasNoProperNonemptySubsystem_iff {A G : Type*} [TopologicalSpace A] [Monoid G]
    {X : MulSubshift A G} :
    HasNoProperNonemptySubsystem X ↔
      ∀ Y : MulSubshift A G, Y ≤ X → (Y : Set (G → A)).Nonempty → Y = X := Iff.rfl

theorem hasNoProperNonemptySubsystem_iff_isMinimalSubshift_or_empty {A G : Type*}
    [TopologicalSpace A] [Monoid G] {X : MulSubshift A G} :
    HasNoProperNonemptySubsystem X ↔ IsMinimalSubshift X ∨ (X : Set (G → A)) = ∅ := by
  rw [hasNoProperNonemptySubsystem_iff, isMinimalSubshift_iff]
  rcases (X : Set (G → A)).eq_empty_or_nonempty with hXe | hXne
  · simp only [hXe, or_true, iff_true]
    intro Y hYX ⟨y, hy⟩
    exact False.elim (hXe.subset (hYX hy))
  · simp [hXne, Set.nonempty_iff_ne_empty.mp hXne]

/-- Minimality is a dynamical property of `G`-subshifts. -/
theorem isDynamicalProperty_isMinimalSubshift (G : Type*) [Monoid G] :
    IsDynamicalProperty G IsMinimalSubshift := by
  rw [isDynamicalProperty_def]
  intro A B _ _ _ _ _ _ X Y e ⟨⟨x₀, hx₀⟩, hXmin⟩
  refine ⟨⟨(e ⟨x₀, hx₀⟩).1, (e ⟨x₀, hx₀⟩).2⟩, fun W hWY ⟨w₀, hw₀⟩ ↦ ?_⟩
  let Φ : W → (G → A) := fun w ↦ (e.symm ⟨w.1, hWY w.2⟩).1
  have hcont : Continuous Φ :=
    continuous_subtype_val.comp (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hequiv : IsMulShiftEquivariant W Φ := fun g w ↦
    congrArg Subtype.val (e.symm.map_restrictShift g ⟨w.1, hWY w.2⟩)
  let Z : MulSubshift A G := W.imageOfMorphism Φ hcont hequiv
  have hZX : Z ≤ X := by
    rintro _ ⟨w, rfl⟩
    exact (e.symm ⟨w.1, hWY w.2⟩).2
  have hZne : (Z : Set (G → A)).Nonempty :=
    ⟨Φ ⟨w₀, hw₀⟩, ⟨⟨w₀, hw₀⟩, rfl⟩⟩
  have hZeq : Z = X := hXmin Z hZX hZne
  refine le_antisymm hWY fun y hy ↦ ?_
  have hyX : (e.symm ⟨y, hy⟩).1 ∈ (Z : Set (G → A)) := by
    rw [hZeq]
    exact (e.symm ⟨y, hy⟩).2
  rcases hyX with ⟨w, hw⟩
  have hw' : e.symm ⟨w.1, hWY w.2⟩ = e.symm ⟨y, hy⟩ := Subtype.ext hw
  have hwy : (⟨w.1, hWY w.2⟩ : Y) = ⟨y, hy⟩ := e.symm.injective hw'
  have hwy' : w.1 = y := congrArg Subtype.val hwy
  exact hwy' ▸ w.2

/-- The one-point full shift `⊤ : MulSubshift PUnit G` is minimal. -/
theorem isMinimalSubshift_top_punit (G : Type*) [Monoid G] :
    IsMinimalSubshift (⊤ : MulSubshift PUnit G) := by
  refine ⟨⟨fun _ ↦ PUnit.unit, trivial⟩, fun Y _ ⟨y₀, hy₀⟩ ↦ ?_⟩
  exact MulSubshift.ext fun y ↦
    ⟨fun _ ↦ trivial, fun _ ↦ (show y = y₀ from funext fun _ ↦ rfl) ▸ hy₀⟩

/-- No subshift factoring onto `constBoolSubshift G` is minimal. -/
theorem not_isMinimalSubshift_of_isFactorMap_constBoolSubshift {B G : Type*} [TopologicalSpace B]
    [Monoid G] {Z : MulSubshift B G}
    {Φ : Z → constBoolSubshift G} (hΦ : Z.IsFactorMap (constBoolSubshift G) Φ) :
    ¬ IsMinimalSubshift Z := by
  intro ⟨_, hZmin⟩
  let S : Set Z := {z : Z | (Φ z).1 1 = false}
  have heval1 : Continuous fun z : Z ↦ (Φ z).1 1 :=
    (continuous_apply 1).comp (continuous_subtype_val.comp hΦ.1.1)
  have hS_closed : IsClosed S := (isClosed_discrete {false}).preimage heval1
  have hW_closed : IsClosed (Subtype.val '' S : Set (G → B)) :=
    (Z.isClosed.isClosedEmbedding_subtypeVal.isClosedMap) S hS_closed
  let W : MulSubshift B G :=
    { carrier := Subtype.val '' S
      isClosed := hW_closed
      mapsTo := fun g z hz ↦ by
        rcases hz with ⟨⟨z, hzZ⟩, hzS, rfl⟩
        refine ⟨Z.restrictShift g ⟨z, hzZ⟩, ?_, rfl⟩
        change (Φ (Z.restrictShift g ⟨z, hzZ⟩)).1 1 = false
        have hshift := congrArg (fun y : constBoolSubshift G ↦ y.1 1) (hΦ.1.2 g ⟨z, hzZ⟩)
        change (Φ (Z.restrictShift g ⟨z, hzZ⟩)).1 1 = (Φ ⟨z, hzZ⟩).1 (g * 1) at hshift
        rw [hshift, (mem_constBoolSubshift_iff.mp (Φ ⟨z, hzZ⟩).2) (g * 1) 1]
        exact hzS }
  have hWZ : W ≤ Z := by
    rintro _ ⟨z, _, rfl⟩
    exact z.2
  let c₀ : constBoolSubshift G := ⟨fun _ ↦ false, const_false_mem_constBoolSubshift G⟩
  let c₁ : constBoolSubshift G := ⟨fun _ ↦ true, const_true_mem_constBoolSubshift G⟩
  obtain ⟨z₀, hz₀⟩ := hΦ.2 c₀
  obtain ⟨z₁, hz₁⟩ := hΦ.2 c₁
  have hWne : (W : Set (G → B)).Nonempty :=
    ⟨z₀.1, z₀, by simp [S, hz₀, c₀], rfl⟩
  have hWeq : W = Z := hZmin W hWZ hWne
  have hz₁W : z₁.1 ∈ (W : Set (G → B)) := by
    rw [hWeq]
    exact z₁.2
  rcases hz₁W with ⟨z₁', hz₁'S, hz₁'eq⟩
  have hz₁_eq : z₁' = z₁ := Subtype.ext hz₁'eq
  subst hz₁_eq
  change (Φ z₁').1 1 = false at hz₁'S
  rw [hz₁] at hz₁'S
  simp [c₁] at hz₁'S

/-- Minimality (`IsMinimalSubshift`) is a nonempty-witness Berger property over any finitely
generated group. -/
theorem isNonemptyBergerProperty_isMinimalSubshift (G : Type*) [Group G] [Group.FG G] :
    IsNonemptyBergerProperty G IsMinimalSubshift := by
  rw [isNonemptyBergerProperty_def]
  refine ⟨isDynamicalProperty_isMinimalSubshift G,
    PUnit, inferInstance, inferInstance, inferInstance, ⊤,
    Bool, inferInstance, inferInstance, inferInstance, constBoolSubshift G,
    isSFT_top, constBoolSubshift_isSFT G, ⟨fun _ ↦ PUnit.unit, trivial⟩,
    isMinimalSubshift_top_punit G, ?_, ?_⟩
  · rintro B _ _ _ Z _ ⟨Φ, hΦ⟩
    exact not_isMinimalSubshift_of_isFactorMap_constBoolSubshift hΦ
  · refine ⟨fun _ ↦ ⟨fun _ ↦ false, const_false_mem_constBoolSubshift G⟩,
      continuous_const, fun _ _ ↦ rfl⟩

/-- Minimality (`IsMinimalSubshift`) is a Berger property over any finitely generated group. -/
theorem isBergerProperty_isMinimalSubshift (G : Type*) [Group G] [Group.FG G] :
    IsBergerProperty G IsMinimalSubshift :=
  (isNonemptyBergerProperty_isMinimalSubshift G).toIsBergerProperty

/-- "`IsMinimalSubshift` or empty" is a Berger property over any finitely generated group. -/
theorem isBergerProperty_isMinimalSubshift_or_empty (G : Type*) [Group G] [Group.FG G] :
    IsBergerProperty G (fun {A} _ X ↦ IsMinimalSubshift X ∨ (X : Set (G → A)) = ∅) :=
  (isNonemptyBergerProperty_isMinimalSubshift G).or_empty

/-- "`IsMinimalSubshift` and nonempty" is a Berger property over any finitely generated group. -/
theorem isBergerProperty_isMinimalSubshift_and_nonempty (G : Type*) [Group G] [Group.FG G] :
    IsBergerProperty G (fun {A} _ X ↦ IsMinimalSubshift X ∧ (X : Set (G → A)).Nonempty) :=
  (isNonemptyBergerProperty_isMinimalSubshift G).and_nonempty

/-- Having no proper nonempty subsystem (`HasNoProperNonemptySubsystem`) is a Berger property over
any finitely generated group. -/
theorem isBergerProperty_noProperNonemptySubsystem (G : Type*) [Group G] [Group.FG G] :
    IsBergerProperty G HasNoProperNonemptySubsystem := by
  have heq : (fun {A : Type} [TopologicalSpace A] (X : MulSubshift A G) ↦
        HasNoProperNonemptySubsystem X) =
      fun {A : Type} [TopologicalSpace A] (X : MulSubshift A G) ↦
        IsMinimalSubshift X ∨ (X : Set (G → A)) = ∅ := by
    funext A _ X
    exact propext hasNoProperNonemptySubsystem_iff_isMinimalSubshift_or_empty
  rw [heq]
  exact isBergerProperty_isMinimalSubshift_or_empty G

/-- Minimality (`IsMinimalSubshift`) is undecidable from `G`-SFT presentations whenever `G` has
undecidable domino problem. -/
theorem not_decidableOnPresentations_isMinimalSubshift {G : Type*} {ι : Type} [Group G]
    [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G) :
    ¬ DecidableOnPresentations gen IsMinimalSubshift := by
  have _ := hG.fg
  exact not_decidableOnPresentations_of_isBergerProperty gen hgen hG
    (isBergerProperty_isMinimalSubshift G)

/-- Having no proper nonempty subsystem (`HasNoProperNonemptySubsystem`) is undecidable from
`G`-SFT presentations whenever `G` has undecidable domino problem. -/
theorem not_decidableOnPresentations_noProperNonemptySubsystem {G : Type*} {ι : Type} [Group G]
    [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G) :
    ¬ DecidableOnPresentations gen HasNoProperNonemptySubsystem := by
  have _ := hG.fg
  exact not_decidableOnPresentations_of_isBergerProperty gen hgen hG
    (isBergerProperty_noProperNonemptySubsystem G)

end Minimality

/-! ### 5. Aperiodic domino problem (`𝒜𝒟`) -/

section AperiodicDomino

/-- A configuration `x : G → A` is **strongly aperiodic** if its shift stabilizer is trivial:
`mulShift g x = x → g = 1`. -/
def IsStronglyAperiodicConfig {A G : Type*} [Monoid G] (x : G → A) : Prop :=
  ∀ g : G, mulShift g x = x → g = 1

theorem isStronglyAperiodicConfig_def {A G : Type*} [Monoid G] (x : G → A) :
    IsStronglyAperiodicConfig x = ∀ g : G, mulShift g x = x → g = 1 := by rfl

@[simp]
theorem isStronglyAperiodicConfig_iff {A G : Type*} [Monoid G] {x : G → A} :
    IsStronglyAperiodicConfig x ↔ ∀ g : G, mulShift g x = x → g = 1 := Iff.rfl

/-- A subshift `X : MulSubshift A G` satisfies the **aperiodic domino property** if it contains at
least one strongly aperiodic configuration. -/
def HasStronglyAperiodicConfig {A G : Type*} [TopologicalSpace A] [Monoid G]
    (X : MulSubshift A G) : Prop :=
  ∃ x ∈ X, IsStronglyAperiodicConfig x

theorem hasStronglyAperiodicConfig_def {A G : Type*} [TopologicalSpace A] [Monoid G]
    (X : MulSubshift A G) :
    HasStronglyAperiodicConfig X = ∃ x ∈ X, IsStronglyAperiodicConfig x := by rfl

@[simp]
theorem hasStronglyAperiodicConfig_iff {A G : Type*} [TopologicalSpace A] [Monoid G]
    {X : MulSubshift A G} :
    HasStronglyAperiodicConfig X ↔ ∃ x ∈ X, IsStronglyAperiodicConfig x := Iff.rfl

/-- Having a strongly aperiodic configuration is a dynamical property of `G`-subshifts. -/
theorem isDynamicalProperty_hasStronglyAperiodicConfig (G : Type*) [Monoid G] :
    IsDynamicalProperty G HasStronglyAperiodicConfig := by
  rw [isDynamicalProperty_def]
  intro A B _ _ _ _ _ _ X Y e ⟨x, hx, haper⟩
  refine ⟨(e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2, fun g hg ↦ ?_⟩
  have hres : Y.restrictShift g (e ⟨x, hx⟩) = e ⟨x, hx⟩ := Subtype.ext hg
  rw [← e.map_restrictShift g ⟨x, hx⟩] at hres
  exact haper g (congrArg Subtype.val (e.injective hres))

theorem not_hasStronglyAperiodicConfig_top_punit (G : Type*) [Monoid G] [Nontrivial G] :
    ¬ HasStronglyAperiodicConfig (⊤ : MulSubshift PUnit G) := by
  rintro ⟨x, _, haper⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (haper g (funext fun _ ↦ rfl))

theorem hasStronglyAperiodicConfig_of_isFactorMap_top_bool {B G : Type*} [TopologicalSpace B]
    [Monoid G] {Z : MulSubshift B G} {Φ : Z → (⊤ : MulSubshift Bool G)}
    (hΦ : Z.IsFactorMap (⊤ : MulSubshift Bool G) Φ) :
    HasStronglyAperiodicConfig Z := by
  classical
  let δ : (⊤ : MulSubshift Bool G) := ⟨fun h ↦ decide (h = 1), trivial⟩
  obtain ⟨z, hz⟩ := hΦ.2 δ
  refine ⟨z.1, z.2, fun g hg ↦ ?_⟩
  have hres : Z.restrictShift g z = z := Subtype.ext hg
  have hshift := congrArg (fun y : (⊤ : MulSubshift Bool G) ↦ y.1 1) (hΦ.1.2 g z)
  rw [hres, hz] at hshift
  simpa [δ] using hshift.symm

/-- Over any nontrivial left-cancellative monoid `G`, the negation of having a strongly aperiodic
configuration is a nonempty-witness Berger property (`X_pos = ⊤ : MulSubshift PUnit G`,
`X_neg = ⊤ : MulSubshift Bool G`). -/
theorem isNonemptyBergerProperty_not_hasStronglyAperiodicConfig (G : Type*) [Monoid G]
    [IsLeftCancelMul G] [Nontrivial G] :
    IsNonemptyBergerProperty G (fun {_} _ X ↦ ¬ HasStronglyAperiodicConfig X) := by
  rw [isNonemptyBergerProperty_def]
  refine ⟨(isDynamicalProperty_hasStronglyAperiodicConfig G).not,
    PUnit, inferInstance, inferInstance, inferInstance, ⊤,
    Bool, inferInstance, inferInstance, inferInstance, ⊤,
    isSFT_top, isSFT_top, ⟨fun _ ↦ PUnit.unit, trivial⟩,
    not_hasStronglyAperiodicConfig_top_punit G, ?_, ?_⟩
  · rintro B _ _ _ Z _ ⟨Φ, hΦ⟩ hnot
    exact hnot (hasStronglyAperiodicConfig_of_isFactorMap_top_bool hΦ)
  · refine ⟨fun _ ↦ ⟨fun _ ↦ false, trivial⟩, continuous_const, fun _ _ ↦ rfl⟩

/-- `¬ HasStronglyAperiodicConfig` is a Berger property over any nontrivial left-cancellative
monoid `G`. -/
theorem isBergerProperty_not_hasStronglyAperiodicConfig (G : Type*) [Monoid G]
    [IsLeftCancelMul G] [Nontrivial G] :
    IsBergerProperty G (fun {_} _ X ↦ ¬ HasStronglyAperiodicConfig X) :=
  (isNonemptyBergerProperty_not_hasStronglyAperiodicConfig G).toIsBergerProperty

/-- "`¬ HasStronglyAperiodicConfig` or empty" is a Berger property. -/
theorem isBergerProperty_not_hasStronglyAperiodicConfig_or_empty (G : Type*) [Monoid G]
    [IsLeftCancelMul G] [Nontrivial G] :
    IsBergerProperty G
      (fun {A} _ X ↦ ¬ HasStronglyAperiodicConfig X ∨ (X : Set (G → A)) = ∅) :=
  (isNonemptyBergerProperty_not_hasStronglyAperiodicConfig G).or_empty

/-- "`¬ HasStronglyAperiodicConfig` and nonempty" is a Berger property. -/
theorem isBergerProperty_not_hasStronglyAperiodicConfig_and_nonempty (G : Type*) [Monoid G]
    [IsLeftCancelMul G] [Nontrivial G] :
    IsBergerProperty G
      (fun {A} _ X ↦ ¬ HasStronglyAperiodicConfig X ∧ (X : Set (G → A)).Nonempty) :=
  (isNonemptyBergerProperty_not_hasStronglyAperiodicConfig G).and_nonempty

/-- The aperiodic domino problem (`HasStronglyAperiodicConfig`) is undecidable from `G`-SFT
presentations whenever `G` has undecidable domino problem. -/
theorem not_decidableOnPresentations_hasStronglyAperiodicConfig {G : Type*} {ι : Type} [Group G]
    [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hG : HasUndecidableDominoProblem G) :
    ¬ DecidableOnPresentations gen HasStronglyAperiodicConfig := by
  have _ := hG.fg
  have _ : Nontrivial G :=
    nontrivial_of_not_computablePred_dominoProblem (hasUndecidableDominoProblem_iff.mp hG gen hgen)
  have hnot := not_decidableOnPresentations_of_isBergerProperty gen hgen hG
    (isBergerProperty_not_hasStronglyAperiodicConfig G)
  rwa [decidableOnPresentations_not] at hnot

private lemma nontrivial_mulFinInt {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (Multiplicative (Fin d → ℤ)) := by
  refine ⟨⟨Multiplicative.ofAdd (fun _ ↦ 1), 1, fun h ↦ ?_⟩⟩
  have h0 := congrFun (congrArg Multiplicative.toAdd h) ⟨0, hd⟩
  simp at h0

private lemma infinite_mulFinInt {d : ℕ} (hd : 1 ≤ d) :
    Infinite (Multiplicative (Fin d → ℤ)) := by
  refine Infinite.of_injective
    (fun n : ℤ ↦ Multiplicative.ofAdd fun i : Fin d ↦ if i = ⟨0, hd⟩ then n else 0)
    fun n₁ n₂ h ↦ ?_
  have h0 := congrFun (congrArg Multiplicative.toAdd h) ⟨0, hd⟩
  simpa using h0

private lemma hasFoelnerSets_mulFinInt (d : ℕ) :
    TauCeti.HasFoelnerSets (Multiplicative (Fin d → ℤ)) :=
  (Group.IsElementaryAmenable.of_commGroup (G := Multiplicative (Fin d → ℤ))).hasFoelnerSets

/-- Specialization of the negation of the aperiodic domino problem to
`G = Multiplicative (Fin d → ℤ)` for `1 ≤ d` (in particular `2 ≤ d`). -/
theorem isNonemptyBergerProperty_not_hasStronglyAperiodicConfig_mulFinInt {d : ℕ} (hd : 1 ≤ d) :
    IsNonemptyBergerProperty (Multiplicative (Fin d → ℤ))
      (fun {_} _ X ↦ ¬ HasStronglyAperiodicConfig X) :=
  let _ := nontrivial_mulFinInt hd
  isNonemptyBergerProperty_not_hasStronglyAperiodicConfig (Multiplicative (Fin d → ℤ))

/-- Berger-property specialization of `¬ HasStronglyAperiodicConfig` to
`Multiplicative (Fin d → ℤ)` (`1 ≤ d`). -/
theorem isBergerProperty_not_hasStronglyAperiodicConfig_mulFinInt {d : ℕ} (hd : 1 ≤ d) :
    IsBergerProperty (Multiplicative (Fin d → ℤ))
      (fun {_} _ X ↦ ¬ HasStronglyAperiodicConfig X) :=
  (isNonemptyBergerProperty_not_hasStronglyAperiodicConfig_mulFinInt hd).toIsBergerProperty

end AperiodicDomino

/-! ### 6. Topologically complete positive entropy (TCPE) -/

section TCPE

/-- Topologically complete positive entropy (`MulSubshift.HasTCPE`) is a dynamical property. -/
theorem isDynamicalProperty_hasTCPE (G : Type*) [Group G] :
    IsDynamicalProperty G (fun {_} _ X ↦ X.HasTCPE) := by
  rw [isDynamicalProperty_def]
  intro _ _ _ _ _ _ _ _ _ _ e hX
  exact (MulSubshiftEquiv.hasTCPE_iff e).mp hX

private lemma not_hasTCPE_of_isFactorMap_sum_top_bool {B G : Type*} [TopologicalSpace B]
    [Group G] [Infinite G]
    {Z : MulSubshift B G}
    {Φ : Z → (⊤ : MulSubshift Bool G).sum (⊤ : MulSubshift Bool G)}
    (hΦ : Z.IsFactorMap ((⊤ : MulSubshift Bool G).sum (⊤ : MulSubshift Bool G)) Φ) :
    ¬ Z.HasTCPE := by
  let cF : constBoolSubshift G := ⟨fun _ ↦ false, const_false_mem_constBoolSubshift G⟩
  let cT : constBoolSubshift G := ⟨fun _ ↦ true, const_true_mem_constBoolSubshift G⟩
  let Ψ : (⊤ : MulSubshift Bool G).sum (⊤ : MulSubshift Bool G) → constBoolSubshift G :=
    MulSubshift.sumElim (fun _ ↦ cF) (fun _ ↦ cT)
  have hΨ_mor : ((⊤ : MulSubshift Bool G).sum (⊤ : MulSubshift Bool G)).IsMorphism
      (constBoolSubshift G) Ψ :=
    MulSubshift.isMorphism_sumElim ⟨continuous_const, fun _ _ ↦ rfl⟩
      ⟨continuous_const, fun _ _ ↦ rfl⟩
  have hΨ_surj : Surjective Ψ := fun y ↦ by
    by_cases hy : y.1 1 = false
    · refine ⟨((⊤ : MulSubshift Bool G).sumHomeomorph _).symm
        (.inl ⟨fun _ ↦ false, trivial⟩), ?_⟩
      simp only [Ψ, MulSubshift.sumElim_inl]
      exact Subtype.ext (funext fun g ↦
        ((mem_constBoolSubshift_iff.mp y.2) g 1).trans hy |>.symm)
    · have hy1 : y.1 1 = true := by cases h : y.1 1 <;> simp_all
      refine ⟨((⊤ : MulSubshift Bool G).sumHomeomorph _).symm
        (.inr ⟨fun _ ↦ true, trivial⟩), ?_⟩
      simp only [Ψ, MulSubshift.sumElim_inr]
      exact Subtype.ext (funext fun g ↦
        ((mem_constBoolSubshift_iff.mp y.2) g 1).trans hy1 |>.symm)
  exact MulSubshift.not_hasTCPE_of_isFactorMap_constBool
    (MulSubshift.IsFactorMap.comp ⟨hΨ_mor, hΨ_surj⟩ hΦ)

/-- Over any finitely generated infinite group admitting Følner sets, topologically complete
positive entropy (`MulSubshift.HasTCPE`) is a nonempty-witness Berger property. -/
theorem isNonemptyBergerProperty_hasTCPE (G : Type*) [Group G] [Group.FG G] [Infinite G]
    (hFoelner : TauCeti.HasFoelnerSets G) :
    IsNonemptyBergerProperty G (fun {_} _ X ↦ X.HasTCPE) := by
  classical
  have _ : Countable G := countable_of_group_fg G
  obtain ⟨k, gen, hgen⟩ := exists_symmetric_fin_generating_map G
  let S : Finset G := Finset.univ.image gen
  have hS : Group.IsSymmetricGeneratingSet (S : Set G) := by
    simpa [S] using hgen
  rw [isNonemptyBergerProperty_def]
  refine ⟨isDynamicalProperty_hasTCPE G,
    Bool, inferInstance, inferInstance, inferInstance, ⊤,
    Bool ⊕ Bool, inferInstance, inferInstance, inferInstance,
    (⊤ : MulSubshift Bool G).sum (⊤ : MulSubshift Bool G),
    isSFT_top, isSFT_top.sum hS isSFT_top, ⟨fun _ ↦ false, trivial⟩,
    MulSubshift.hasTCPE_top hFoelner, ?_, ?_⟩
  · rintro B _ _ _ Z _ ⟨Φ, hΦ⟩
    exact not_hasTCPE_of_isFactorMap_sum_top_bool hΦ
  · exact ⟨_, MulSubshift.isMorphism_sumInl (⊤ : MulSubshift Bool G) (⊤ : MulSubshift Bool G)⟩

/-- `MulSubshift.HasTCPE` is a Berger property over any finitely generated infinite group with
Følner sets. -/
theorem isBergerProperty_hasTCPE (G : Type*) [Group G] [Group.FG G] [Infinite G]
    (hFoelner : TauCeti.HasFoelnerSets G) :
    IsBergerProperty G (fun {_} _ X ↦ X.HasTCPE) :=
  (isNonemptyBergerProperty_hasTCPE G hFoelner).toIsBergerProperty

/-- "`HasTCPE` or empty" is a Berger property over any finitely generated infinite amenable
group. -/
theorem isBergerProperty_hasTCPE_or_empty (G : Type*) [Group G] [Group.FG G] [Infinite G]
    (hFoelner : TauCeti.HasFoelnerSets G) :
    IsBergerProperty G (fun {A} _ X ↦ X.HasTCPE ∨ (X : Set (G → A)) = ∅) :=
  (isNonemptyBergerProperty_hasTCPE G hFoelner).or_empty

/-- "`HasTCPE` and nonempty" is a Berger property over any finitely generated infinite amenable
group. -/
theorem isBergerProperty_hasTCPE_and_nonempty (G : Type*) [Group G] [Group.FG G] [Infinite G]
    (hFoelner : TauCeti.HasFoelnerSets G) :
    IsBergerProperty G (fun {A} _ X ↦ X.HasTCPE ∧ (X : Set (G → A)).Nonempty) :=
  (isNonemptyBergerProperty_hasTCPE G hFoelner).and_nonempty

/-- Over any amenable group with undecidable domino problem, TCPE is undecidable from `G`-SFT
presentations. -/
theorem not_decidableOnPresentations_hasTCPE {G : Type*} {ι : Type} [Group G]
    [Finite ι] [DecidableEq ι] [Primcodable ι] (gen : ι → G)
    (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hFoelner : TauCeti.HasFoelnerSets G) (hG : HasUndecidableDominoProblem G) :
    ¬ DecidableOnPresentations gen (fun {_} _ X ↦ X.HasTCPE) := by
  have _ := hG.fg
  have _ : Infinite G :=
    not_finite_of_not_computablePred_dominoProblem (hasUndecidableDominoProblem_iff.mp hG gen hgen)
  exact not_decidableOnPresentations_of_isBergerProperty gen hgen hG
    (isBergerProperty_hasTCPE G hFoelner)

/-- Specialization of `isNonemptyBergerProperty_hasTCPE` to `Multiplicative (Fin d → ℤ)` for
`1 ≤ d` (in particular `2 ≤ d`). -/
theorem isNonemptyBergerProperty_hasTCPE_mulFinInt {d : ℕ} (hd : 1 ≤ d) :
    IsNonemptyBergerProperty (Multiplicative (Fin d → ℤ)) (fun {_} _ X ↦ X.HasTCPE) :=
  let _ := infinite_mulFinInt hd
  isNonemptyBergerProperty_hasTCPE (Multiplicative (Fin d → ℤ)) (hasFoelnerSets_mulFinInt d)

/-- Specialization of `isBergerProperty_hasTCPE` to `Multiplicative (Fin d → ℤ)` (`1 ≤ d`). -/
theorem isBergerProperty_hasTCPE_mulFinInt {d : ℕ} (hd : 1 ≤ d) :
    IsBergerProperty (Multiplicative (Fin d → ℤ)) (fun {_} _ X ↦ X.HasTCPE) :=
  (isNonemptyBergerProperty_hasTCPE_mulFinInt hd).toIsBergerProperty

end TCPE

/-! ### 7. Conjugacy, factor, and embedding properties (`ex:conjugacy`) -/

section ConjugacyExamples

/-- Two `G`-subshifts `X` and `Y` are **conjugate** if there exists a topological conjugacy
`MulSubshiftEquiv X Y`. -/
def AreConjugate {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B] [Monoid G]
    (X : MulSubshift A G) (Y : MulSubshift B G) : Prop :=
  Nonempty (MulSubshiftEquiv X Y)

theorem areConjugate_def {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B] [Monoid G]
    (X : MulSubshift A G) (Y : MulSubshift B G) :
    AreConjugate X Y = Nonempty (MulSubshiftEquiv X Y) := by rfl

@[simp]
theorem areConjugate_iff {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B] [Monoid G]
    {X : MulSubshift A G} {Y : MulSubshift B G} :
    AreConjugate X Y ↔ Nonempty (MulSubshiftEquiv X Y) := Iff.rfl

/-- `Y` is a **factor** of `X` if there exists a surjective subshift morphism `X → Y`. -/
def IsFactorOf {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B] [Monoid G]
    (Y : MulSubshift B G) (X : MulSubshift A G) : Prop :=
  ∃ Φ : X → Y, X.IsFactorMap Y Φ

theorem isFactorOf_def {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B] [Monoid G]
    (Y : MulSubshift B G) (X : MulSubshift A G) :
    IsFactorOf Y X = ∃ Φ : X → Y, X.IsFactorMap Y Φ := by rfl

@[simp]
theorem isFactorOf_iff {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B] [Monoid G]
    {Y : MulSubshift B G} {X : MulSubshift A G} :
    IsFactorOf Y X ↔ ∃ Φ : X → Y, X.IsFactorMap Y Φ := Iff.rfl

/-- `Y` **embeds into** `X` if there exists an injective subshift morphism `Y → X`. -/
def EmbedsInto {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B] [Monoid G]
    (Y : MulSubshift B G) (X : MulSubshift A G) : Prop :=
  ∃ Ψ : Y → X, Y.IsMorphism X Ψ ∧ Injective Ψ

theorem embedsInto_def {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B] [Monoid G]
    (Y : MulSubshift B G) (X : MulSubshift A G) :
    EmbedsInto Y X = ∃ Ψ : Y → X, Y.IsMorphism X Ψ ∧ Injective Ψ := by rfl

@[simp]
theorem embedsInto_iff {A B G : Type*} [TopologicalSpace A] [TopologicalSpace B] [Monoid G]
    {Y : MulSubshift B G} {X : MulSubshift A G} :
    EmbedsInto Y X ↔ ∃ Ψ : Y → X, Y.IsMorphism X Ψ ∧ Injective Ψ := Iff.rfl

/-- Being conjugate to `X` is a dynamical property. -/
theorem isDynamicalProperty_areConjugate {A G : Type*} [TopologicalSpace A] [Monoid G]
    (X : MulSubshift A G) :
    IsDynamicalProperty G (fun {B} _ (Y : MulSubshift B G) ↦ AreConjugate X Y) := by
  rw [isDynamicalProperty_def]
  intro B C _ _ _ _ _ _ Y Z e ⟨eXY⟩
  exact ⟨eXY.trans e⟩

/-- Being a factor of `X` is a dynamical property. -/
theorem isDynamicalProperty_isFactorOf {A G : Type*} [TopologicalSpace A] [Monoid G]
    (X : MulSubshift A G) :
    IsDynamicalProperty G (fun {B} _ (Y : MulSubshift B G) ↦ IsFactorOf Y X) := by
  rw [isDynamicalProperty_def]
  intro B C _ _ _ _ _ _ Y Z e ⟨Φ, hΦ⟩
  exact ⟨e ∘ Φ, e.isFactorMap.comp hΦ⟩

/-- Embedding into `X` is a dynamical property. -/
theorem isDynamicalProperty_embedsInto {A G : Type*} [TopologicalSpace A] [Monoid G]
    (X : MulSubshift A G) :
    IsDynamicalProperty G (fun {B} _ (Y : MulSubshift B G) ↦ EmbedsInto Y X) := by
  rw [isDynamicalProperty_def]
  intro B C _ _ _ _ _ _ Y Z e ⟨Ψ, hΨ, hinj⟩
  exact ⟨Ψ ∘ e.symm, hΨ.comp e.symm.isMorphism, hinj.comp e.symm.injective⟩

private lemma topEntropy_lt_sum_top_succ {A : Type} {G : Type*} [TopologicalSpace A] [Finite A]
    [Monoid G] {X : MulSubshift A G} (hXne : (X : Set (G → A)).Nonempty) :
    X.topEntropy < (X.sum (⊤ : MulSubshift (Fin (Nat.card A + 1)) G)).topEntropy := by
  have _ : Nonempty A := ⟨hXne.some 1⟩
  have hA_pos : 0 < Nat.card A := Nat.card_pos
  have hK_card : Nat.card (Fin (Nat.card A + 1)) = Nat.card A + 1 := by simp
  have hle1 : X.topEntropy ≤ Real.log (Nat.card A) := X.topEntropy_le_log_card
  have hlt : Real.log (Nat.card A) < Real.log (Nat.card (Fin (Nat.card A + 1))) := by
    rw [hK_card]
    exact Real.log_lt_log (Nat.cast_pos.mpr hA_pos)
      (by exact_mod_cast Nat.lt_succ_self (Nat.card A))
  have htop : (⊤ : MulSubshift (Fin (Nat.card A + 1)) G).topEntropy =
      Real.log (Nat.card (Fin (Nat.card A + 1))) := MulSubshift.topEntropy_top
  have hle2 : (⊤ : MulSubshift (Fin (Nat.card A + 1)) G).topEntropy ≤
      (X.sum (⊤ : MulSubshift (Fin (Nat.card A + 1)) G)).topEntropy :=
    MulSubshift.topEntropy_le_sum_right X _
  linarith

private lemma topEntropy_lt_of_factor_sum_top_succ {A B : Type} {G : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    [Group G] [Group.FG G] (hFoelner : TauCeti.HasFoelnerSets G) {X : MulSubshift A G}
    (hXne : (X : Set (G → A)).Nonempty) {Z : MulSubshift B G}
    {Φ : Z → X.sum (⊤ : MulSubshift (Fin (Nat.card A + 1)) G)}
    (hΦ : Z.IsFactorMap (X.sum (⊤ : MulSubshift (Fin (Nat.card A + 1)) G)) Φ) :
    X.topEntropy < Z.topEntropy := by
  have _ : Countable G := countable_of_group_fg G
  have hXZ : (X.sum (⊤ : MulSubshift (Fin (Nat.card A + 1)) G)).topEntropy ≤ Z.topEntropy :=
    MulSubshift.topEntropy_le_of_isFactorMap hFoelner hΦ
  exact (topEntropy_lt_sum_top_succ hXne).trans_le hXZ

private lemma isNonemptyBergerProperty_of_entropic_sum {A : Type} {G : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Group G] [Group.FG G]
    (hFoelner : TauCeti.HasFoelnerSets G) {X : MulSubshift A G} (hXsft : IsSFT X)
    (hXne : (X : Set (G → A)).Nonempty)
    {P : ∀ {B : Type} [TopologicalSpace B], MulSubshift B G → Prop}
    (hdyn : IsDynamicalProperty G P) (hPX : P X)
    (hle : ∀ [Countable G] {B : Type} [TopologicalSpace B] [DiscreteTopology B] [Finite B]
      (Z : MulSubshift B G), P Z → Z.topEntropy ≤ X.topEntropy) :
    IsNonemptyBergerProperty G P := by
  classical
  have _ : Countable G := countable_of_group_fg G
  obtain ⟨k, gen, hgen⟩ := exists_symmetric_fin_generating_map G
  let S : Finset G := Finset.univ.image gen
  have hS : Group.IsSymmetricGeneratingSet (S : Set G) := by simpa [S] using hgen
  rw [isNonemptyBergerProperty_def]
  refine ⟨hdyn,
    A, inferInstance, inferInstance, inferInstance, X,
    A ⊕ Fin (Nat.card A + 1), inferInstance, inferInstance, inferInstance,
    X.sum (⊤ : MulSubshift (Fin (Nat.card A + 1)) G),
    hXsft, hXsft.sum hS isSFT_top, hXne, hPX, ?_, _, MulSubshift.isMorphism_sumInl X _⟩
  rintro B _ _ _ Z _ ⟨Φ, hΦ⟩ hPZ
  have hlt := topEntropy_lt_of_factor_sum_top_succ hFoelner hXne hΦ
  have hZle := hle Z hPZ
  linarith

/-- Example (`ex:conjugacy`, property `𝒞(X)`): for any nonempty `G`-SFT `X` over a finitely
generated amenable group `G`, being conjugate to `X` is a nonempty-witness Berger property. -/
theorem isNonemptyBergerProperty_areConjugate {A : Type} {G : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] [Group G] [Group.FG G]
    (hFoelner : TauCeti.HasFoelnerSets G) {X : MulSubshift A G}
    (hXsft : IsSFT X) (hXne : (X : Set (G → A)).Nonempty) :
    IsNonemptyBergerProperty G (fun {B} _ (Y : MulSubshift B G) ↦ AreConjugate X Y) :=
  isNonemptyBergerProperty_of_entropic_sum hFoelner hXsft hXne
    (isDynamicalProperty_areConjugate X) ⟨MulSubshiftEquiv.refl X⟩
    fun {_} _ _ _ _ _ ⟨eXZ⟩ ↦ (MulSubshiftEquiv.topEntropy_eq hFoelner eXZ).symm.le

/-- Example (`ex:conjugacy`, property `ℱ(X)`): for any nonempty `G`-SFT `X` over a finitely
generated amenable group `G`, being a factor of `X` is a nonempty-witness Berger property. -/
theorem isNonemptyBergerProperty_isFactorOf {A : Type} {G : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] [Group G] [Group.FG G]
    (hFoelner : TauCeti.HasFoelnerSets G) {X : MulSubshift A G}
    (hXsft : IsSFT X) (hXne : (X : Set (G → A)).Nonempty) :
    IsNonemptyBergerProperty G (fun {B} _ (Y : MulSubshift B G) ↦ IsFactorOf Y X) :=
  isNonemptyBergerProperty_of_entropic_sum hFoelner hXsft hXne
    (isDynamicalProperty_isFactorOf X) ⟨id, MulSubshift.isFactorMap_id X⟩
    fun {_} _ _ _ _ _ ⟨_, hφ⟩ ↦ MulSubshift.topEntropy_le_of_isFactorMap hFoelner hφ

/-- Example (`ex:conjugacy`, property `ℐ(X)`): for any nonempty `G`-SFT `X` over a finitely
generated amenable group `G`, embedding into `X` is a nonempty-witness Berger property. -/
theorem isNonemptyBergerProperty_embedsInto {A : Type} {G : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] [Group G] [Group.FG G]
    (hFoelner : TauCeti.HasFoelnerSets G) {X : MulSubshift A G}
    (hXsft : IsSFT X) (hXne : (X : Set (G → A)).Nonempty) :
    IsNonemptyBergerProperty G (fun {B} _ (Y : MulSubshift B G) ↦ EmbedsInto Y X) :=
  isNonemptyBergerProperty_of_entropic_sum hFoelner hXsft hXne
    (isDynamicalProperty_embedsInto X) ⟨id, MulSubshift.isMorphism_id X, injective_id⟩
    fun {_} _ _ _ _ _ ⟨_, hψ, hinj⟩ ↦
      MulSubshift.topEntropy_le_of_injective_isMorphism hFoelner hψ hinj

theorem isBergerProperty_areConjugate {A : Type} {G : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] [Group G] [Group.FG G]
    (hFoelner : TauCeti.HasFoelnerSets G) {X : MulSubshift A G}
    (hXsft : IsSFT X) (hXne : (X : Set (G → A)).Nonempty) :
    IsBergerProperty G (fun {B} _ (Y : MulSubshift B G) ↦ AreConjugate X Y) :=
  (isNonemptyBergerProperty_areConjugate hFoelner hXsft hXne).toIsBergerProperty

theorem isBergerProperty_isFactorOf {A : Type} {G : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] [Group G] [Group.FG G]
    (hFoelner : TauCeti.HasFoelnerSets G) {X : MulSubshift A G}
    (hXsft : IsSFT X) (hXne : (X : Set (G → A)).Nonempty) :
    IsBergerProperty G (fun {B} _ (Y : MulSubshift B G) ↦ IsFactorOf Y X) :=
  (isNonemptyBergerProperty_isFactorOf hFoelner hXsft hXne).toIsBergerProperty

theorem isBergerProperty_embedsInto {A : Type} {G : Type*} [TopologicalSpace A]
    [DiscreteTopology A] [Finite A] [Group G] [Group.FG G]
    (hFoelner : TauCeti.HasFoelnerSets G) {X : MulSubshift A G}
    (hXsft : IsSFT X) (hXne : (X : Set (G → A)).Nonempty) :
    IsBergerProperty G (fun {B} _ (Y : MulSubshift B G) ↦ EmbedsInto Y X) :=
  (isNonemptyBergerProperty_embedsInto hFoelner hXsft hXne).toIsBergerProperty

/-- Undecidability of being conjugate to a fixed nonempty `G`-SFT `X` over an amenable group `G`
with undecidable domino problem. -/
theorem not_decidableOnPresentations_areConjugate {A : Type} {G : Type*} {ι : Type}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Group G] [Finite ι] [DecidableEq ι]
    [Primcodable ι] (gen : ι → G) (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hFoelner : TauCeti.HasFoelnerSets G) (hG : HasUndecidableDominoProblem G)
    {X : MulSubshift A G} (hXsft : IsSFT X) (hXne : (X : Set (G → A)).Nonempty) :
    ¬ DecidableOnPresentations gen (fun {B} _ (Y : MulSubshift B G) ↦ AreConjugate X Y) := by
  have _ := hG.fg
  exact not_decidableOnPresentations_of_isBergerProperty gen hgen hG
    (isBergerProperty_areConjugate hFoelner hXsft hXne)

/-- Undecidability of being a factor of a fixed nonempty `G`-SFT `X` over an amenable group `G`
with undecidable domino problem. -/
theorem not_decidableOnPresentations_isFactorOf {A : Type} {G : Type*} {ι : Type}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Group G] [Finite ι] [DecidableEq ι]
    [Primcodable ι] (gen : ι → G) (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hFoelner : TauCeti.HasFoelnerSets G) (hG : HasUndecidableDominoProblem G)
    {X : MulSubshift A G} (hXsft : IsSFT X) (hXne : (X : Set (G → A)).Nonempty) :
    ¬ DecidableOnPresentations gen (fun {B} _ (Y : MulSubshift B G) ↦ IsFactorOf Y X) := by
  have _ := hG.fg
  exact not_decidableOnPresentations_of_isBergerProperty gen hgen hG
    (isBergerProperty_isFactorOf hFoelner hXsft hXne)

/-- Undecidability of embedding into a fixed nonempty `G`-SFT `X` over an amenable group `G` with
undecidable domino problem. -/
theorem not_decidableOnPresentations_embedsInto {A : Type} {G : Type*} {ι : Type}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Group G] [Finite ι] [DecidableEq ι]
    [Primcodable ι] (gen : ι → G) (hgen : Group.IsSymmetricGeneratingSet (Set.range gen))
    (hFoelner : TauCeti.HasFoelnerSets G) (hG : HasUndecidableDominoProblem G)
    {X : MulSubshift A G} (hXsft : IsSFT X) (hXne : (X : Set (G → A)).Nonempty) :
    ¬ DecidableOnPresentations gen (fun {B} _ (Y : MulSubshift B G) ↦ EmbedsInto Y X) := by
  have _ := hG.fg
  exact not_decidableOnPresentations_of_isBergerProperty gen hgen hG
    (isBergerProperty_embedsInto hFoelner hXsft hXne)

end ConjugacyExamples

end Papers.arxiv_2401_10347
