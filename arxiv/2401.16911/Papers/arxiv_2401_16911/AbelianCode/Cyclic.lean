module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   José Joaquín Bernal, "Generalized Reed-Muller codes: A new construction of information sets",
   arXiv:2401.16911 (v1), https://arxiv.org/abs/2401.16911. Original paper copyright (c) 2024
   José Joaquín Bernal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CyclicIdempotent
public import PaperLib.NumberTheory.Cyclotomic.Coset
public import Mathlib.FieldTheory.Finite.Basic
public import TauCeti.InformationTheory.Coding.InformationSet

/-!
# Cyclotomic Cosets, Frobenius Helpers, and One-Dimensional Cyclic Codes

Formalization of the 1D cyclic code preliminaries in Section II (`\label{preliminaries}`) of
José Joaquín Bernal, *"Generalized Reed-Muller codes: A new construction of information sets"*
(`arXiv:2401.16911v1`): $q$-cyclotomic coset closure via canonical `ZMod.cyclotomicCoset`,
Frobenius endomorphism helpers, polynomial evaluation `evalCyclicWord`, defining sets
`cyclicDefiningSet`, codes `cyclicCodeOfDefiningSet`, exact dimension, defining-set recovery,
cyclic invariance under `TauCeti.IsCyclicCode`, and the ideal correspondence in
$F[X] / \langle X^n - 1 \rangle$ via `TauCeti.cyclicQuotLinearEquiv`.

## Main declarations

* `Papers.«arxiv-2401.16911».IsCyclotomicCosetClosed`,
  `Papers.«arxiv-2401.16911».isCyclotomicCosetClosed_iff_cyclotomicCoset_subset`,
  `Papers.«arxiv-2401.16911».IsCyclotomicCosetClosed.compl`.
* `Papers.«arxiv-2401.16911».frobeniusCardHom`,
  `Papers.«arxiv-2401.16911».aeval_pow_card_eq`.
* `Papers.«arxiv-2401.16911».evalCyclicWord`, `Papers.«arxiv-2401.16911».cyclicDefiningSet`,
  `Papers.«arxiv-2401.16911».cyclicCodeOfDefiningSet`,
  `Papers.«arxiv-2401.16911».finrank_cyclicCodeOfDefiningSet`,
  `Papers.«arxiv-2401.16911».cyclicDefiningSet_cyclicCodeOfDefiningSet`,
  `Papers.«arxiv-2401.16911».isCyclicCode_cyclicCodeOfDefiningSet`,
  `Papers.«arxiv-2401.16911».cyclicCodeIdealOfDefiningSet`,
  `Papers.«arxiv-2401.16911».map_cyclicCodeOfDefiningSet_cyclicQuotLinearEquiv`,
  `Papers.«arxiv-2401.16911».cyclicCodeOfDefiningSet_injOn`,
  `Papers.«arxiv-2401.16911».eq_cyclicCodeOfDefiningSet_of_isCyclicCode`,
  `Papers.«arxiv-2401.16911».mul_mem_cyclicDefiningSet`.

## Source correspondence

* `main.tex`: `\label{preliminaries}` (lines 136–164),
  Remark 2 (`\label{definingsetcyclic}`, lines 143–145), uniqueness by defining set (line 147).
-/

public section

namespace Papers.arxiv_2401_16911

open Finset Polynomial

/-! ### 1. Coprime power helpers and $q$-cyclotomic-coset closure -/

section CyclotomicClosure

variable {q n r r₁ r₂ : ℕ}

private lemma cast_pow_card_units_eq_one [NeZero r] (hq : Nat.Coprime q r) :
    (q : ZMod r) ^ Fintype.card (ZMod r)ˣ = 1 := by
  let u : (ZMod r)ˣ := ZMod.unitOfCoprime q hq
  have hu : (u : ZMod r) = (q : ZMod r) := ZMod.coe_unitOfCoprime q hq
  have hum : u ^ Fintype.card (ZMod r)ˣ = 1 := pow_card_eq_one
  rw [← hu, ← Units.val_pow_eq_pow_val, hum, Units.val_one]

private lemma exists_pow_mul_eq_one_of_coprime [NeZero r] (hq : Nat.Coprime q r) (i : ℕ) :
    ∃ j : ℕ, (q : ZMod r) ^ i * (q : ZMod r) ^ j = 1 := by
  let m := Fintype.card (ZMod r)ˣ
  have hm : 1 ≤ m := Fintype.card_pos
  refine ⟨i * (m - 1), ?_⟩
  rw [← pow_add, show i + i * (m - 1) = m * i by
    calc i + i * (m - 1) = i * (1 + (m - 1)) := by ring
    _ = m * i := by rw [Nat.add_sub_of_le hm, mul_comm],
    pow_mul, cast_pow_card_units_eq_one hq, one_pow]

lemma exists_joint_pow_mul_eq_one_of_coprime [NeZero r₁] [NeZero r₂]
    (hq₁ : Nat.Coprime q r₁) (hq₂ : Nat.Coprime q r₂) (i : ℕ) :
    ∃ j : ℕ, (q : ZMod r₁) ^ i * (q : ZMod r₁) ^ j = 1 ∧
      (q : ZMod r₂) ^ i * (q : ZMod r₂) ^ j = 1 := by
  let m₁ := Fintype.card (ZMod r₁)ˣ
  let m₂ := Fintype.card (ZMod r₂)ˣ
  let m := m₁ * m₂
  have hm : 1 ≤ m := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  refine ⟨i * (m - 1), ?_⟩
  have hexp : i + i * (m - 1) = m * i := by
    calc i + i * (m - 1) = i * (1 + (m - 1)) := by ring
    _ = m * i := by rw [Nat.add_sub_of_le hm, mul_comm]
  exact ⟨by rw [← pow_add, hexp, show m * i = m₁ * (m₂ * i) by ring, pow_mul,
      cast_pow_card_units_eq_one hq₁, one_pow],
    by rw [← pow_add, hexp, show m * i = m₂ * (m₁ * i) by ring, pow_mul,
      cast_pow_card_units_eq_one hq₂, one_pow]⟩

/-- A finite subset $D \subseteq \mathbb{Z}_r$ is closed under $q$-cyclotomic cosets if
$a \cdot q \in D$ for all $a \in D$. -/
def IsCyclotomicCosetClosed (q r : ℕ) (D : Finset (ZMod r)) : Prop :=
  ∀ a ∈ D, a * (q : ZMod r) ∈ D

/-- Defining equation for `IsCyclotomicCosetClosed`. -/
theorem isCyclotomicCosetClosed_def (q r : ℕ) (D : Finset (ZMod r)) :
    IsCyclotomicCosetClosed q r D ↔ ∀ a ∈ D, a * (q : ZMod r) ∈ D :=
  Iff.rfl

@[simp, grind =]
theorem isCyclotomicCosetClosed_iff {D : Finset (ZMod r)} :
    IsCyclotomicCosetClosed q r D ↔ ∀ a ∈ D, a * (q : ZMod r) ∈ D :=
  Iff.rfl

/-- A subset $D \subseteq \mathbb{Z}_r$ is closed under multiplication by $q$ if and only if it
contains the canonical `ZMod.cyclotomicCoset r q a` of every $a \in D$. -/
theorem isCyclotomicCosetClosed_iff_cyclotomicCoset_subset [NeZero r] {D : Finset (ZMod r)} :
    IsCyclotomicCosetClosed q r D ↔ ∀ a ∈ D, ZMod.cyclotomicCoset r q a ⊆ D := by
  refine ⟨fun h a ha b hb ↦ ?_, fun h a ha ↦
    h a ha (ZMod.mul_mem_cyclotomicCoset (ZMod.self_mem_cyclotomicCoset r q a))⟩
  obtain ⟨i, rfl⟩ := ZMod.mem_cyclotomicCoset.mp hb
  clear hb
  induction i with
  | zero => simpa using ha
  | succ i ih => rw [pow_succ, ← mul_assoc]; exact h _ ih

/-- When $\gcd(q, r) = 1$, the complement of a $q$-cyclotomic-coset-closed set is also closed. -/
theorem IsCyclotomicCosetClosed.compl [NeZero r] (hq : Nat.Coprime q r)
    {D : Finset (ZMod r)} (hD : IsCyclotomicCosetClosed q r D) :
    IsCyclotomicCosetClosed q r Dᶜ := by
  intro a ha
  rw [Finset.mem_compl] at ha ⊢
  intro hmem
  apply ha
  exact isCyclotomicCosetClosed_iff_cyclotomicCoset_subset.mp hD _ hmem
    ((ZMod.mem_cyclotomicCoset_comm hq).mp
      (ZMod.mul_mem_cyclotomicCoset (ZMod.self_mem_cyclotomicCoset r q a)))

end CyclotomicClosure

/-! ### 2. Frobenius helpers and 1D cyclic codes -/

section FrobeniusAndCyclic

variable {F E : Type*} {q n : ℕ}

/-- Polynomial evaluation of a 1D cyclic word $c : \mathbb{Z}_n \to F$ at $\zeta \in E$:
$\sum_{i \in \mathbb{Z}_n} c_i \zeta^i$. -/
def evalCyclicWord [CommSemiring F] [CommSemiring E] [Algebra F E] [NeZero n]
    (ζ : E) (c : ZMod n → F) : E :=
  ∑ i : ZMod n, algebraMap F E (c i) * ζ ^ i.val

/-- Defining equation for `evalCyclicWord`. -/
theorem evalCyclicWord_def [CommSemiring F] [CommSemiring E] [Algebra F E] [NeZero n]
    (ζ : E) (c : ZMod n → F) :
    evalCyclicWord ζ c = ∑ i : ZMod n, algebraMap F E (c i) * ζ ^ i.val := by
  rw [evalCyclicWord]

@[simp]
theorem evalCyclicWord_zero [CommSemiring F] [CommSemiring E] [Algebra F E] [NeZero n] (ζ : E) :
    evalCyclicWord ζ (0 : ZMod n → F) = 0 := by
  simp [evalCyclicWord]

@[simp]
theorem evalCyclicWord_add [CommSemiring F] [CommSemiring E] [Algebra F E] [NeZero n]
    (ζ : E) (c₁ c₂ : ZMod n → F) :
    evalCyclicWord ζ (c₁ + c₂) = evalCyclicWord ζ c₁ + evalCyclicWord ζ c₂ := by
  simp only [evalCyclicWord, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

@[simp]
theorem evalCyclicWord_smul [CommSemiring F] [CommSemiring E] [Algebra F E] [NeZero n]
    (ζ : E) (a : F) (c : ZMod n → F) :
    evalCyclicWord ζ (a • c) = algebraMap F E a * evalCyclicWord ζ c := by
  simp only [evalCyclicWord, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc, ← Finset.mul_sum]

/-- The defining set of a 1D code $C \subseteq F^{\mathbb{Z}_n}$ with respect to
$\alpha \in E$: $D_\alpha(C) = \{a \in \mathbb{Z}_n \mid \forall c \in C, c(\alpha^a) = 0\}$. -/
def cyclicDefiningSet [Field F] [Field E] [Algebra F E] [NeZero n]
    (α : E) (C : TauCeti.LinearCode F (ZMod n)) : Set (ZMod n) :=
  {a : ZMod n | ∀ c ∈ C, evalCyclicWord (α ^ a.val) c = 0}

/-- Defining equation for `cyclicDefiningSet`. -/
theorem cyclicDefiningSet_def [Field F] [Field E] [Algebra F E] [NeZero n]
    (α : E) (C : TauCeti.LinearCode F (ZMod n)) :
    cyclicDefiningSet α C = {a : ZMod n | ∀ c ∈ C, evalCyclicWord (α ^ a.val) c = 0} := by
  rw [cyclicDefiningSet]

@[simp, grind =]
theorem mem_cyclicDefiningSet_iff [Field F] [Field E] [Algebra F E] [NeZero n]
    {α : E} {C : TauCeti.LinearCode F (ZMod n)} {a : ZMod n} :
    a ∈ cyclicDefiningSet α C ↔ ∀ c ∈ C, evalCyclicWord (α ^ a.val) c = 0 :=
  Iff.rfl

/-- The 1D cyclic code over $F$ determined by a defining set $D \subseteq \mathbb{Z}_n$ with
respect to $\alpha \in E$: $\{c : \mathbb{Z}_n \to F \mid \forall a \in D, c(\alpha^a) = 0\}$. -/
def cyclicCodeOfDefiningSet (F : Type*) [Field F] [Field E] [Algebra F E] [NeZero n]
    (α : E) (D : Finset (ZMod n)) : TauCeti.LinearCode F (ZMod n) where
  carrier := {c : ZMod n → F | ∀ a ∈ D, evalCyclicWord (α ^ a.val) c = 0}
  add_mem' {c₁ c₂} hc₁ hc₂ a ha := by rw [evalCyclicWord_add, hc₁ a ha, hc₂ a ha, add_zero]
  zero_mem' a _ := evalCyclicWord_zero (α ^ a.val)
  smul_mem' r {c} hc a ha := by rw [evalCyclicWord_smul, hc a ha, mul_zero]

/-- Defining equation for `cyclicCodeOfDefiningSet`. -/
theorem cyclicCodeOfDefiningSet_def (F : Type*) [Field F] [Field E] [Algebra F E] [NeZero n]
    (α : E) (D : Finset (ZMod n)) :
    (cyclicCodeOfDefiningSet F α D : Set (ZMod n → F)) =
      {c : ZMod n → F | ∀ a ∈ D, evalCyclicWord (α ^ a.val) c = 0} := by
  rw [cyclicCodeOfDefiningSet]; rfl

@[simp, grind =]
theorem mem_cyclicCodeOfDefiningSet_iff [Field F] [Field E] [Algebra F E] [NeZero n]
    {α : E} {D : Finset (ZMod n)} {c : ZMod n → F} :
    c ∈ cyclicCodeOfDefiningSet F α D ↔ ∀ a ∈ D, evalCyclicWord (α ^ a.val) c = 0 :=
  Iff.rfl

/-- The defining set of `cyclicCodeOfDefiningSet F α D` always contains `D`. -/
theorem coe_subset_cyclicDefiningSet_cyclicCodeOfDefiningSet [Field F] [Field E] [Algebra F E]
    [NeZero n] (α : E) (D : Finset (ZMod n)) :
    (D : Set (ZMod n)) ⊆ cyclicDefiningSet α (cyclicCodeOfDefiningSet F α D) :=
  fun a ha _ hc ↦ hc a ha

/-- Bridge polynomial associated with a cyclic word $c : \mathbb{Z}_n \to F$. -/
noncomputable def zmodWordToPoly [CommSemiring F] [NeZero n] (c : ZMod n → F) : F[X] :=
  ∑ i : ZMod n, Polynomial.monomial i.val (c i)

theorem aeval_zmodWordToPoly [CommSemiring F] [CommSemiring E] [Algebra F E] [NeZero n]
    (ζ : E) (c : ZMod n → F) :
    aeval ζ (zmodWordToPoly c) = evalCyclicWord ζ c := by
  simp only [zmodWordToPoly, evalCyclicWord, map_sum, aeval_monomial]

theorem coeff_zmodWordToPoly_val [CommSemiring F] [NeZero n] (c : ZMod n → F) (i : ZMod n) :
    (zmodWordToPoly c).coeff i.val = c i := by
  change (Polynomial.lcoeff F i.val) (∑ j : ZMod n, Polynomial.monomial j.val (c j)) = c i
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : j.val ≠ i.val := fun hval ↦ hji (ZMod.val_injective n hval)
    simp [hne]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

private lemma coeff_zmodWordToPoly_eq_zero_of_ge [CommSemiring F] [NeZero n] {c : ZMod n → F}
    {B : ℕ} (hc : ∀ i : ZMod n, B ≤ i.val → c i = 0) {m : ℕ} (hm : B ≤ m) :
    (zmodWordToPoly c).coeff m = 0 := by
  change (Polynomial.lcoeff F m) (∑ i : ZMod n, Polynomial.monomial i.val (c i)) = 0
  rw [map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Finsupp.single_apply]
  split_ifs with h
  · exact hc i (h ▸ hm)
  · rfl

theorem degree_zmodWordToPoly_lt_of_forall_ge_eq_zero [CommSemiring F] [NeZero n]
    {c : ZMod n → F} {B : ℕ} (hc : ∀ i : ZMod n, B ≤ i.val → c i = 0) :
    (zmodWordToPoly c).degree < (B : WithBot ℕ) := by
  by_cases hB : B = 0
  · subst hB
    have hp0 : zmodWordToPoly c = 0 := by
      ext m; simpa using coeff_zmodWordToPoly_eq_zero_of_ge hc (Nat.zero_le m)
    rw [hp0, degree_zero]; exact WithBot.bot_lt_coe 0
  · rw [Polynomial.degree_lt_iff_coeff_zero]
    exact fun _ hm ↦ coeff_zmodWordToPoly_eq_zero_of_ge hc hm

theorem eq_zero_of_degree_lt_card_of_aeval_eq_zero [Field F] [Field E] [Algebra F E]
    {α : Type*} (S : Finset α) (x : α → E) (hx : Set.InjOn x (S : Set α)) {p : F[X]}
    (hdeg : p.degree < (S.card : WithBot ℕ)) (hroot : ∀ a ∈ S, aeval (x a) p = 0) :
    p = 0 := by
  classical
  by_contra hp0
  let q : E[X] := p.map (algebraMap F E)
  have hq0 : q ≠ 0 := Polynomial.map_ne_zero hp0
  have hsub : S.image x ⊆ q.roots.toFinset := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, mem_roots hq0, IsRoot.def, eval_map, ← aeval_def]
    exact hroot a ha
  have hcard_le : S.card ≤ q.natDegree := by
    calc S.card = (S.image x).card := (Finset.card_image_of_injOn hx).symm
    _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ q.roots.card := Multiset.toFinset_card_le q.roots
    _ ≤ q.natDegree := Polynomial.card_roots' q
  have hdeg_q : q.degree < (S.card : WithBot ℕ) := by
    rwa [Polynomial.degree_map_eq_of_injective (algebraMap F E).injective]
  have hnat_lt : q.natDegree < S.card := (Polynomial.natDegree_lt_iff_degree_lt hq0).mpr hdeg_q
  omega

theorem card_filter_val_lt {m : ℕ} [NeZero m] {B : ℕ} (hB : B ≤ m) :
    (Finset.univ.filter (fun i : ZMod m ↦ i.val < B)).card = B := by
  refine (Finset.card_bij (fun i _ ↦ i.val)
    (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun i₁ _ i₂ _ h ↦ ZMod.val_injective m h)
    (fun k hk ↦ ⟨(k : ZMod m), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk) hB)]
      exact Finset.mem_range.mp hk⟩,
      ZMod.val_natCast_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hk) hB)⟩)).trans
    (Finset.card_range B)

/-- For any primitive $n$-th root of unity $\alpha \in E$ and any subset
$D \subseteq \mathbb{Z}_n$, the dimension of `cyclicCodeOfDefiningSet F α D` is at most
$n - |D|$. -/
theorem finrank_cyclicCodeOfDefiningSet_le [Field F] [Field E] [Algebra F E] [NeZero n]
    {α : E} (hα : IsPrimitiveRoot α n) (D : Finset (ZMod n)) :
    Module.finrank F (cyclicCodeOfDefiningSet F α D) ≤ n - D.card := by
  let I : Finset (ZMod n) := Finset.univ.filter (fun i : ZMod n ↦ D.card ≤ i.val)
  let res : cyclicCodeOfDefiningSet F α D →ₗ[F] (I → F) :=
    (LinearMap.funLeft F F (Subtype.val : I → ZMod n)).domRestrict
      (cyclicCodeOfDefiningSet F α D)
  have hinj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    ext i
    have hcI : ∀ j : ZMod n, D.card ≤ j.val → (c : ZMod n → F) j = 0 := fun j hj ↦
      congrFun hc ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    have hinj_pow : Set.InjOn (fun a : ZMod n ↦ α ^ a.val) (D : Set (ZMod n)) :=
      fun a _ b _ hab ↦ ZMod.val_injective n (hα.pow_inj a.val_lt b.val_lt hab)
    have hp0 : zmodWordToPoly (c : ZMod n → F) = 0 :=
      eq_zero_of_degree_lt_card_of_aeval_eq_zero D (fun a ↦ α ^ a.val) hinj_pow
        (degree_zmodWordToPoly_lt_of_forall_ge_eq_zero hcI)
        fun a ha ↦ by rw [aeval_zmodWordToPoly]; exact c.2 a ha
    have hcoeff := congrArg (fun p : F[X] ↦ p.coeff i.val) hp0
    rwa [coeff_zmodWordToPoly_val, coeff_zero] at hcoeff
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  rw [Module.finrank_pi, Fintype.card_coe] at hle
  have hcomp : I = (Finset.univ.filter (fun i : ZMod n ↦ i.val < D.card))ᶜ := by ext i; simp [I]
  have hD_le : D.card ≤ n := by simpa using Finset.card_le_univ D
  rwa [hcomp, Finset.card_compl, ZMod.card, card_filter_val_lt hD_le] at hle

/-- If `cyclicCodeOfDefiningSet F α D` has dimension $n - |D|$ (where $\alpha$ is a primitive
$n$-th root of unity), then its defining set equals $D$. -/
theorem cyclicDefiningSet_cyclicCodeOfDefiningSet_of_finrank_eq [Field F] [Field E] [Algebra F E]
    [NeZero n] {α : E} (hα : IsPrimitiveRoot α n) (D : Finset (ZMod n))
    (hdim : Module.finrank F (cyclicCodeOfDefiningSet F α D) = n - D.card) :
    cyclicDefiningSet α (cyclicCodeOfDefiningSet F α D) = (D : Set (ZMod n)) := by
  classical
  refine Set.Subset.antisymm (fun b hb ↦ ?_)
    (coe_subset_cyclicDefiningSet_cyclicCodeOfDefiningSet α D)
  by_contra hbD
  have heq : cyclicCodeOfDefiningSet F α (insert b D) = cyclicCodeOfDefiningSet F α D := by
    ext c
    simp only [mem_cyclicCodeOfDefiningSet_iff, Finset.mem_insert, forall_eq_or_imp]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hb c h, h⟩⟩
  have hle := finrank_cyclicCodeOfDefiningSet_le (F := F) hα (insert b D)
  rw [heq, hdim, Finset.card_insert_of_notMem hbD] at hle
  have hlt : D.card < n := by
    calc D.card < (Finset.univ : Finset (ZMod n)).card :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h ↦ hbD (h ▸ Finset.mem_univ b))
    _ = n := by simp [ZMod.card]
  omega

/-- The $q$-power Frobenius ring endomorphism $y \mapsto y^{|F|}$ on an $F$-algebra $E$. -/
noncomputable def frobeniusCardHom (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E] :
    E →+* E := by
  have : CharP E (ringChar F) := ⟨fun m ↦ by
    rw [← map_natCast (algebraMap F E), map_eq_zero, CharP.cast_eq_zero_iff F (ringChar F) m]⟩
  have : Fact (Nat.Prime (ringChar F)) := ⟨CharP.char_is_prime F (ringChar F)⟩
  exact
    { toFun := fun y ↦ y ^ Fintype.card F
      map_one' := one_pow _
      map_mul' := fun a b ↦ mul_pow a b _
      map_zero' := zero_pow Fintype.card_ne_zero
      map_add' := fun a b ↦ by
        obtain ⟨k, _, hk⟩ := FiniteField.card F (ringChar F)
        rw [hk]; exact add_pow_char_pow a b (ringChar F) (k : ℕ) }

@[simp]
theorem frobeniusCardHom_apply [Field F] [Fintype F] [Field E] [Algebra F E] (y : E) :
    frobeniusCardHom F E y = y ^ Fintype.card F := by
  rw [frobeniusCardHom]; rfl

theorem frobeniusCardHom_algebraMap [Field F] [Fintype F] [Field E] [Algebra F E] (x : F) :
    frobeniusCardHom F E (algebraMap F E x) = algebraMap F E x := by
  rw [frobeniusCardHom_apply, ← map_pow, FiniteField.pow_card]

theorem aeval_pow_card_eq [Field F] [Fintype F] [Field E] [Algebra F E] (p : F[X]) (y : E) :
    aeval (y ^ Fintype.card F) p = (aeval y p) ^ Fintype.card F := by
  rw [← frobeniusCardHom_apply, ← frobeniusCardHom_apply]
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | monomial k a => simp only [aeval_monomial, map_mul, map_pow, frobeniusCardHom_algebraMap]

theorem mem_range_algebraMap_iff_pow_card_eq [Field F] [Fintype F] [Field E] [Algebra F E]
    (y : E) : y ∈ Set.range (algebraMap F E) ↔ y ^ Fintype.card F = y := by
  classical
  refine ⟨fun ⟨x, hx⟩ ↦ by rw [← hx, ← frobeniusCardHom_apply, frobeniusCardHom_algebraMap],
    fun hy ↦ ?_⟩
  let q := Fintype.card F
  let P : E[X] := X ^ q - X
  have hP_deg : P.degree = (q : WithBot ℕ) := by
    rw [degree_sub_eq_left_of_degree_lt
      (by rw [degree_X, degree_X_pow]; exact WithBot.coe_lt_coe.mpr Fintype.one_lt_card)]
    exact degree_X_pow q
  have hP0 : P ≠ 0 := fun h ↦ by simp [h] at hP_deg
  let S : Finset E := Finset.univ.image (algebraMap F E)
  have hS_sub : S ⊆ P.roots.toFinset := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def, eval_sub, eval_pow, eval_X,
      ← frobeniusCardHom_apply, frobeniusCardHom_algebraMap, sub_self]
  have hS_card : S.card = q := by
    rw [Finset.card_image_of_injective _ (algebraMap F E).injective, Finset.card_univ]
  have hroots_le : P.roots.toFinset.card ≤ S.card := (Multiset.toFinset_card_le P.roots).trans
    ((Polynomial.card_roots' P).trans
      ((Polynomial.natDegree_eq_of_degree_eq_some hP_deg).trans hS_card.symm).le)
  have hS_eq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub hroots_le
  have hy_mem : y ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, mem_roots hP0, IsRoot.def, eval_sub, eval_pow, eval_X, hy, sub_self]
  rw [← hS_eq, Finset.mem_image] at hy_mem
  obtain ⟨x, _, hxy⟩ := hy_mem
  exact ⟨x, hxy⟩

theorem natCast_ne_zero_of_coprime_card [Field F] [Fintype F]
    (hqn : Nat.Coprime (Fintype.card F) n) : (n : F) ≠ 0 := by
  intro hn0
  have hp : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
  have hdiv_n : ringChar F ∣ n := (CharP.cast_eq_zero_iff F (ringChar F) n).mp hn0
  obtain ⟨k, _, hk⟩ := FiniteField.card F (ringChar F)
  have hdiv_q : ringChar F ∣ Fintype.card F := hk ▸ dvd_pow_self (ringChar F) k.ne_zero
  exact hp.not_dvd_one (hqn.gcd_eq_one ▸ Nat.dvd_gcd hdiv_q hdiv_n)

theorem pow_val_pow_eq_pow_val_mul_natCast [CommMonoid E] [NeZero n] {α : E} (hα : α ^ n = 1)
    (a : ZMod n) (k : ℕ) : (α ^ a.val) ^ k = α ^ (a * (k : ZMod n)).val := by
  have hmod : (a.val * k) % n = (a * (k : ZMod n)).val := by
    rw [← ZMod.val_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [← pow_mul, ← Nat.div_add_mod (a.val * k) n, hmod, pow_add, pow_mul, hα, one_pow, one_mul]

private lemma pow_val_mul_pow_val_eq_pow_val_add [CommMonoid E] [NeZero n] {α : E}
    (hα : α ^ n = 1) (z i j : ZMod n) :
    (α ^ z.val) ^ i.val * (α ^ z.val) ^ j.val = (α ^ z.val) ^ (i + j).val := by
  rw [pow_val_pow_eq_pow_val_mul_natCast hα z i.val,
    pow_val_pow_eq_pow_val_mul_natCast hα z j.val,
    pow_val_pow_eq_pow_val_mul_natCast hα z (i + j).val,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  have hmod : ((z * i).val + (z * j).val) % n = (z * (i + j)).val := by
    rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, mul_add]
  rw [← pow_add, ← Nat.div_add_mod ((z * i).val + (z * j).val) n, hmod, pow_add, pow_mul, hα,
    one_pow, one_mul]

private lemma exists_fourier_idempotent_word [Field F] [Fintype F] [Field E] [Algebra F E]
    [NeZero n] (hqn : Nat.Coprime (Fintype.card F) n) {α : E} (hα : IsPrimitiveRoot α n)
    (S : Finset (ZMod n)) (hS : IsCyclotomicCosetClosed (Fintype.card F) n S) :
    ∃ d : ZMod n → F, ∀ z : ZMod n, evalCyclicWord (α ^ z.val) d = if z ∈ S then 1 else 0 := by
  classical
  let q := Fintype.card F
  have hnF : (n : F) ≠ 0 := natCast_ne_zero_of_coprime_card hqn
  have hinv_mem : ∀ u < n, (n : E)⁻¹ * (∑ j ∈ S, (α ^ j.val)⁻¹ ^ u) ∈
      Set.range (algebraMap F E) := fun u _ ↦ by
    rw [mem_range_algebraMap_iff_pow_card_eq, ← frobeniusCardHom_apply, map_mul, map_inv₀,
      map_natCast, map_sum]
    congr 1
    have hterm : ∀ j : ZMod n, frobeniusCardHom F E ((α ^ j.val)⁻¹ ^ u) =
        (α ^ (j * (q : ZMod n)).val)⁻¹ ^ u := fun j ↦ by
      change ((α ^ j.val)⁻¹ ^ u) ^ q = (α ^ (j * (q : ZMod n)).val)⁻¹ ^ u
      rw [← pow_mul, mul_comm u q, pow_mul, inv_pow,
        pow_val_pow_eq_pow_val_mul_natCast hα.pow_eq_one j q, ← inv_pow]
    simp_rw [hterm]
    obtain ⟨k, hk⟩ := exists_pow_mul_eq_one_of_coprime hqn 1
    rw [pow_one] at hk
    refine Finset.sum_bij (fun j _ ↦ j * (q : ZMod n)) (fun j hj ↦ hS j hj)
      (fun j₁ _ j₂ _ h ↦ by
        have hmul : (j₁ * (q : ZMod n)) * (q : ZMod n) ^ k =
            (j₂ * (q : ZMod n)) * (q : ZMod n) ^ k := congrArg (· * (q : ZMod n) ^ k) h
        rwa [mul_assoc, mul_assoc, hk, mul_one, mul_one] at hmul)
      (fun b hb ↦ ⟨b * (q : ZMod n) ^ k, isCyclotomicCosetClosed_iff_cyclotomicCoset_subset.mp hS
        b hb (ZMod.mul_pow_mem_cyclotomicCoset (ZMod.self_mem_cyclotomicCoset n q b) k),
        by rw [mul_assoc, mul_comm ((q : ZMod n) ^ k), hk, mul_one]⟩)
      (fun _ _ ↦ rfl)
  let d : ZMod n → F := fun i ↦ (hinv_mem i.val i.val_lt).choose
  refine ⟨d, fun z ↦ ?_⟩
  have hθ_deg : (zmodWordToPoly d).natDegree < n := by
    refine (Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ (n := n - 1) fun i _ ↦
      ?_).trans_lt (Nat.sub_lt (NeZero.pos n) Nat.one_pos)
    exact (Polynomial.natDegree_monomial_le (d i)).trans (Nat.le_sub_one_of_lt i.val_lt)
  have heval := (TauCeti.aeval_pow_eq_ite_iff_coeff_eq_fourier_sum_natDegree hnF hα S
    hθ_deg).mpr fun u hu ↦ by
    have hu_val : ((u : ZMod n).val) = u := ZMod.val_natCast_of_lt hu
    have hcoeff : (zmodWordToPoly d).coeff u = d (u : ZMod n) := by
      conv_lhs => rw [← hu_val]
      exact coeff_zmodWordToPoly_val d (u : ZMod n)
    rw [hcoeff]
    simpa only [d, hu_val] using (hinv_mem ((u : ZMod n).val) (u : ZMod n).val_lt).choose_spec
  rw [← aeval_zmodWordToPoly]
  exact heval z

private lemma evalCyclicWord_conv [CommSemiring F] [CommSemiring E] [Algebra F E] [NeZero n]
    {α : E} (hα : IsPrimitiveRoot α n) (c d : ZMod n → F) (z : ZMod n) :
    evalCyclicWord (α ^ z.val) (fun k : ZMod n ↦ ∑ i : ZMod n, c i * d (k - i)) =
      evalCyclicWord (α ^ z.val) c * evalCyclicWord (α ^ z.val) d := by
  simp only [evalCyclicWord, map_sum, map_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight i) _ _ fun k ↦ ?_
  have hp1 : (α ^ z.val) ^ k.val = (α ^ z.val) ^ i.val * (α ^ z.val) ^ (k - i).val := by
    rw [pow_val_mul_pow_val_eq_pow_val_add hα.pow_eq_one z i (k - i), add_sub_cancel]
  rw [hp1]
  dsimp [Equiv.subRight]
  ring

/-- Over a finite field $F$ of size $q$ with $\gcd(q, n) = 1$, for any primitive $n$-th root of
unity $\alpha \in E$ and any $q$-cyclotomic-coset-closed defining set $D \subseteq \mathbb{Z}_n$,
the cyclic code `cyclicCodeOfDefiningSet F α D` has dimension $n - |D|$. -/
theorem finrank_cyclicCodeOfDefiningSet [Field F] [Fintype F] [Field E] [Algebra F E] [NeZero n]
    (hqn : Nat.Coprime (Fintype.card F) n) {α : E} (hα : IsPrimitiveRoot α n)
    (D : Finset (ZMod n)) (hD : IsCyclotomicCosetClosed (Fintype.card F) n D) :
    Module.finrank F (cyclicCodeOfDefiningSet F α D) = n - D.card := by
  classical
  have hle_D := finrank_cyclicCodeOfDefiningSet_le (F := F) hα D
  have hle_Dc := finrank_cyclicCodeOfDefiningSet_le (F := F) hα Dᶜ
  rw [Finset.card_compl, ZMod.card] at hle_Dc
  have hD_le : D.card ≤ n := by simpa using Finset.card_le_univ D
  rw [Nat.sub_sub_self hD_le] at hle_Dc
  obtain ⟨d, hd⟩ := exists_fourier_idempotent_word (F := F) hqn hα Dᶜ (hD.compl hqn)
  have hsup : cyclicCodeOfDefiningSet F α D ⊔ cyclicCodeOfDefiningSet F α Dᶜ = ⊤ := by
    rw [eq_top_iff]
    intro c _
    let c₁ : ZMod n → F := fun k ↦ ∑ i : ZMod n, c i * d (k - i)
    let c₂ : ZMod n → F := c + (-1 : F) • c₁
    have hc₁ : c₁ ∈ cyclicCodeOfDefiningSet F α D := fun a ha ↦ by
      have ha' : a ∉ Dᶜ := by simpa using ha
      rw [evalCyclicWord_conv hα, hd a]; simp [ha']
    have hc₂ : c₂ ∈ cyclicCodeOfDefiningSet F α Dᶜ := fun a ha ↦ by
      dsimp only [c₂]
      rw [evalCyclicWord_add, evalCyclicWord_smul, evalCyclicWord_conv hα, hd a]; simp [ha]
    have hsum : c₁ + c₂ = c := by ext k; simp [c₂]
    rw [← hsum]
    exact Submodule.add_mem_sup hc₁ hc₂
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq
    (cyclicCodeOfDefiningSet F α D) (cyclicCodeOfDefiningSet F α Dᶜ)
  rw [hsup, finrank_top, Module.finrank_pi, ZMod.card] at h1
  omega

/-- Over a finite field $F$ of size $q$ with $\gcd(q, n) = 1$, the defining set of
`cyclicCodeOfDefiningSet F α D` with respect to a primitive $n$-th root of unity $\alpha$
equals $D$ whenever $D$ is closed under $q$-cyclotomic cosets. -/
theorem cyclicDefiningSet_cyclicCodeOfDefiningSet [Field F] [Fintype F] [Field E] [Algebra F E]
    [NeZero n] (hqn : Nat.Coprime (Fintype.card F) n) {α : E} (hα : IsPrimitiveRoot α n)
    (D : Finset (ZMod n)) (hD : IsCyclotomicCosetClosed (Fintype.card F) n D) :
    cyclicDefiningSet α (cyclicCodeOfDefiningSet F α D) = (D : Set (ZMod n)) :=
  cyclicDefiningSet_cyclicCodeOfDefiningSet_of_finrank_eq hα D
    (finrank_cyclicCodeOfDefiningSet hqn hα D hD)

/-- Under the canonical indexing `ZMod.finEquiv n : Fin n ≃+* ZMod n` (when $\alpha^n = 1$),
`cyclicCodeOfDefiningSet` reindexes to a cyclic linear code in `TauCeti.IsCyclicCode` on
`Fin n → F`. -/
theorem isCyclicCode_cyclicCodeOfDefiningSet [Field F] [Field E] [Algebra F E]
    (n : ℕ) [NeZero n] {α : E} (hα : α ^ n = 1) (D : Finset (ZMod n)) :
    TauCeti.IsCyclicCode
      (TauCeti.reindex (cyclicCodeOfDefiningSet F α D) (ZMod.finEquiv n).toEquiv) := by
  rw [TauCeti.isCyclicCode_iff]
  intro v hv
  rw [TauCeti.mem_reindex] at hv ⊢
  obtain ⟨c, hc, hcv⟩ := hv
  rw [mem_cyclicCodeOfDefiningSet_iff] at hc
  refine ⟨fun i ↦ c (i - 1), mem_cyclicCodeOfDefiningSet_iff.mpr fun a ha ↦ ?_, fun j ↦ ?_⟩
  · have heval :
        evalCyclicWord (α ^ a.val) (fun i : ZMod n ↦ c (i - 1)) =
          evalCyclicWord (α ^ a.val) c * (α ^ a.val) ^ (1 : ZMod n).val := by
      rw [evalCyclicWord_def, evalCyclicWord_def, Finset.sum_mul]
      refine Fintype.sum_equiv (Equiv.subRight (1 : ZMod n)) _ _ fun i ↦ ?_
      change algebraMap F E (c (i - 1)) * (α ^ a.val) ^ i.val =
        algebraMap F E (c (i - 1)) * (α ^ a.val) ^ (i - 1).val * (α ^ a.val) ^ (1 : ZMod n).val
      rw [mul_assoc, pow_val_mul_pow_val_eq_pow_val_add hα a (i - 1) 1, sub_add_cancel]
    rw [heval, hc a ha, zero_mul]
  · rw [TauCeti.cyclicShift_apply, ← hcv ((TauCeti.cyclicShiftPerm n).symm j)]
    dsimp only
    congr 1
    rcases n, ‹NeZero n› with _ | m
    · exact absurd rfl (NeZero.ne 0)
    · apply ZMod.val_injective
      change ((ZMod.finEquiv (m + 1) j - 1 : ZMod (m + 1)).val) =
        ((ZMod.finEquiv (m + 1) ((TauCeti.cyclicShiftPerm (m + 1)).symm j) : ZMod (m + 1)).val)
      have hval : ∀ k : Fin (m + 1), (ZMod.finEquiv (m + 1) k).val = k.val := fun _ ↦ rfl
      rw [hval, TauCeti.cyclicShiftPerm_symm_apply_val, Nat.add_sub_cancel,
        ← ZMod.val_natCast (m + 1) (j.val + m)]
      congr 1
      have hm1 : (m : ZMod (m + 1)) = -1 := eq_neg_of_add_eq_zero_left (by
        exact_mod_cast ZMod.natCast_self (m + 1))
      have hj : ((j.val : ℕ) : ZMod (m + 1)) = ZMod.finEquiv (m + 1) j := by
        rw [← hval j, ZMod.natCast_zmod_val]
      rw [Nat.cast_add, hj, hm1, sub_eq_add_neg]

/-- The defining set of a 1D cyclic code over a finite field is closed under multiplication by
$|F|$ when $\alpha^n = 1$. -/
theorem mul_mem_cyclicDefiningSet [Field F] [Fintype F] [Field E] [Algebra F E]
    [NeZero n] {α : E} (hα : α ^ n = 1) (C : TauCeti.LinearCode F (ZMod n)) {a : ZMod n}
    (ha : a ∈ cyclicDefiningSet α C) :
    a * (Fintype.card F : ZMod n) ∈ cyclicDefiningSet α C := by
  intro c hc
  have hpow : α ^ (a * (Fintype.card F : ZMod n)).val = (α ^ a.val) ^ Fintype.card F :=
    (pow_val_pow_eq_pow_val_mul_natCast hα a (Fintype.card F)).symm
  rw [hpow, ← aeval_zmodWordToPoly, aeval_pow_card_eq, aeval_zmodWordToPoly, ha c hc,
    zero_pow Fintype.card_ne_zero]

/-- Any finset coinciding with `cyclicDefiningSet α C` is closed under $q$-cyclotomic cosets. -/
theorem isCyclotomicCosetClosed_cyclicDefiningSet [Field F] [Fintype F] [Field E] [Algebra F E]
    [NeZero n] {α : E} (hα : α ^ n = 1) (C : TauCeti.LinearCode F (ZMod n))
    (D : Finset (ZMod n)) (hD : (D : Set (ZMod n)) = cyclicDefiningSet α C) :
    IsCyclotomicCosetClosed (Fintype.card F) n D := by
  intro a ha
  rw [← Finset.mem_coe, hD] at ha ⊢
  exact mul_mem_cyclicDefiningSet hα C ha

end FrobeniusAndCyclic

/-! ### 3. Cyclic quotient ideal correspondence and defining-set determination -/

section CyclicQuotientIdeal

variable {F E : Type*} {n : ℕ}

private lemma zmodFinEquiv_val (n : ℕ) [NeZero n] (i : Fin n) :
    (ZMod.finEquiv n i).val = i.val := by
  rcases n, ‹NeZero n› with _ | m
  · exact absurd rfl (NeZero.ne 0)
  · rfl

private lemma aeval_codewordToPoly_eq_evalCyclicWord [CommSemiring F] [CommSemiring E] [Algebra F E]
    [NeZero n] (ζ : E) (c : ZMod n → F) :
    aeval ζ (TauCeti.codewordToPoly (c ∘ ZMod.finEquiv n)) = evalCyclicWord ζ c := by
  rw [TauCeti.codewordToPoly_def]
  change aeval ζ (∑ i : Fin n, Polynomial.monomial (i : ℕ) (c (ZMod.finEquiv n i))) = _
  rw [map_sum, evalCyclicWord_def]
  refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun i ↦ ?_
  simp only [aeval_monomial, RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, zmodFinEquiv_val]

private noncomputable def cyclicQuotEvalAlgHom [Field F] [Field E] [Algebra F E]
    (ζ : E) (hζ : ζ ^ n = 1) :
    (F[X] ⧸ Ideal.span ({X ^ n - 1} : Set F[X])) →ₐ[F] E :=
  Ideal.Quotient.liftₐ (Ideal.span ({X ^ n - 1} : Set F[X])) (Polynomial.aeval ζ) fun p hp ↦ by
    rw [Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    simp [map_mul, map_sub, map_pow, aeval_X, hζ]

private lemma cyclicQuotEvalAlgHom_mk [Field F] [Field E] [Algebra F E] (ζ : E)
    (hζ : ζ ^ n = 1) (p : F[X]) :
    cyclicQuotEvalAlgHom (F := F) ζ hζ
        (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) p) =
      aeval ζ p :=
  rfl

/-- The ideal in $\mathbb{A}(n) = F[X] / \langle X^n - 1 \rangle$ corresponding to
`cyclicCodeOfDefiningSet F α D` under `TauCeti.cyclicQuotLinearEquiv`. -/
noncomputable def cyclicCodeIdealOfDefiningSet (F : Type*) [Field F] {E : Type*} [Field E]
    [Algebra F E] {α : E} (hα : α ^ n = 1) (D : Finset (ZMod n)) :
    Ideal (F[X] ⧸ Ideal.span ({X ^ n - 1} : Set F[X])) where
  carrier := {x | ∀ a ∈ D, cyclicQuotEvalAlgHom (F := F) (α ^ a.val)
    (by rw [← pow_mul, mul_comm, pow_mul, hα, one_pow]) x = 0}
  zero_mem' a _ := map_zero _
  add_mem' {x y} hx hy a ha := by rw [map_add, hx a ha, hy a ha, add_zero]
  smul_mem' r {x} hx a ha := by rw [smul_eq_mul, map_mul, hx a ha, mul_zero]

@[simp, grind =]
theorem mem_cyclicCodeIdealOfDefiningSet_mk_iff [Field F] [Field E] [Algebra F E]
    {α : E} (hα : α ^ n = 1) {D : Finset (ZMod n)} {p : F[X]} :
    Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) p ∈
        cyclicCodeIdealOfDefiningSet F hα D ↔
      ∀ a ∈ D, aeval (α ^ a.val) p = 0 :=
  Iff.rfl

theorem cyclicQuotLinearEquiv_mem_cyclicCodeIdealOfDefiningSet_iff [Field F] [Field E]
    [Algebra F E] [NeZero n] {α : E} (hα : α ^ n = 1) {D : Finset (ZMod n)} {v : Fin n → F} :
    TauCeti.cyclicQuotLinearEquiv F n v ∈ cyclicCodeIdealOfDefiningSet F hα D ↔
      v ∈ TauCeti.reindex (cyclicCodeOfDefiningSet F α D) (ZMod.finEquiv n).toEquiv := by
  rw [TauCeti.cyclicQuotLinearEquiv_apply, mem_cyclicCodeIdealOfDefiningSet_mk_iff,
    TauCeti.mem_reindex]
  have hcomp : v = (v ∘ (ZMod.finEquiv n).symm) ∘ ZMod.finEquiv n := by
    ext i; simp
  constructor
  · intro hv
    refine ⟨v ∘ (ZMod.finEquiv n).symm, mem_cyclicCodeOfDefiningSet_iff.mpr fun a ha ↦ ?_,
      fun i ↦ by simp⟩
    rw [← aeval_codewordToPoly_eq_evalCyclicWord, ← hcomp]
    exact hv a ha
  · rintro ⟨c, hc, hcv⟩ a ha
    have hcv' : c ∘ ZMod.finEquiv n = v := funext hcv
    rw [← hcv', aeval_codewordToPoly_eq_evalCyclicWord]
    exact mem_cyclicCodeOfDefiningSet_iff.mp hc a ha

/-- Under `TauCeti.cyclicQuotLinearEquiv`, the reindexed cyclic code
`cyclicCodeOfDefiningSet F α D` maps onto `cyclicCodeIdealOfDefiningSet F hα D`. -/
theorem map_cyclicCodeOfDefiningSet_cyclicQuotLinearEquiv [Field F] [Field E] [Algebra F E]
    [NeZero n] {α : E} (hα : α ^ n = 1) (D : Finset (ZMod n)) :
    (TauCeti.reindex (cyclicCodeOfDefiningSet F α D) (ZMod.finEquiv n).toEquiv).map
        (TauCeti.cyclicQuotLinearEquiv F n).toLinearMap =
      (cyclicCodeIdealOfDefiningSet F hα D).restrictScalars F := by
  ext x
  rw [Submodule.mem_map, Submodule.restrictScalars_mem]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (cyclicQuotLinearEquiv_mem_cyclicCodeIdealOfDefiningSet_iff hα).mpr hv
  · intro hx
    refine ⟨(TauCeti.cyclicQuotLinearEquiv F n).symm x, ?_,
      (TauCeti.cyclicQuotLinearEquiv F n).apply_symm_apply x⟩
    rw [← cyclicQuotLinearEquiv_mem_cyclicCodeIdealOfDefiningSet_iff hα,
      LinearEquiv.apply_symm_apply]
    exact hx

/-- Distinct $q$-cyclotomic-coset-closed defining sets determine distinct 1D cyclic codes. -/
theorem cyclicCodeOfDefiningSet_injOn [Field F] [Fintype F] [Field E] [Algebra F E] [NeZero n]
    (hqn : Nat.Coprime (Fintype.card F) n) {α : E} (hα : IsPrimitiveRoot α n)
    {D₁ D₂ : Finset (ZMod n)}
    (hD₁ : IsCyclotomicCosetClosed (Fintype.card F) n D₁)
    (hD₂ : IsCyclotomicCosetClosed (Fintype.card F) n D₂)
    (heq : cyclicCodeOfDefiningSet F α D₁ = cyclicCodeOfDefiningSet F α D₂) :
    D₁ = D₂ := by
  have hset : (D₁ : Set (ZMod n)) = (D₂ : Set (ZMod n)) := by
    rw [← cyclicDefiningSet_cyclicCodeOfDefiningSet hqn hα D₁ hD₁,
      ← cyclicDefiningSet_cyclicCodeOfDefiningSet hqn hα D₂ hD₂, heq]
  exact Finset.coe_injective hset

private lemma pow_val_injective_of_isPrimitiveRoot [Field E] [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) : Function.Injective (fun z : ZMod n ↦ α ^ z.val) :=
  fun a b hab ↦ ZMod.val_injective n (hα.pow_inj a.val_lt b.val_lt hab)

private lemma X_pow_sub_one_eq_prod_linear [Field E] [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) :
    (X ^ n - 1 : E[X]) = ∏ z : ZMod n, (X - C (α ^ z.val)) := by
  have hmon : (∏ z : ZMod n, (X - C (α ^ z.val))).Monic :=
    monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hdeg : (∏ z : ZMod n, (X - C (α ^ z.val))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
    simp_rw [natDegree_X_sub_C]
    simp
  have hcop : ∀ a ∈ (Finset.univ : Finset (ZMod n)),
      ∀ b ∈ (Finset.univ : Finset (ZMod n)), a ≠ b →
        IsCoprime (X - C (α ^ a.val)) (X - C (α ^ b.val)) := fun a _ b _ hab ↦
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((pow_val_injective_of_isPrimitiveRoot hα).ne hab)))
  obtain ⟨q, hq⟩ : (∏ z : ZMod n, (X - C (α ^ z.val))) ∣ (X ^ n - 1 : E[X]) := by
    refine Finset.prod_dvd_of_coprime hcop fun z _ ↦ ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one,
      ← pow_mul, mul_comm, pow_mul, hα.pow_eq_one, one_pow, sub_self]
  have hXn_monic : (X ^ n - 1 : E[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : E) (NeZero.ne n)
  have hXn0 : (X ^ n - 1 : E[X]) ≠ 0 := hXn_monic.ne_zero
  have hq_deg : q.natDegree = 0 := by
    have hd := congrArg natDegree hq
    rw [← C_1, natDegree_X_pow_sub_C,
      natDegree_mul hmon.ne_zero (fun h ↦ hXn0 (by simpa [h] using hq)), hdeg] at hd
    omega
  have hq_lc : q.leadingCoeff = 1 := by
    have hlc := congrArg leadingCoeff hq
    rw [hXn_monic.leadingCoeff, leadingCoeff_mul, hmon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq1 : C (q.coeff 0) = (1 : E[X]) := by
    simpa [Polynomial.leadingCoeff, hq_deg] using congrArg C hq_lc
  rw [hq, Polynomial.eq_C_of_natDegree_eq_zero hq_deg, hq1, mul_one]

private lemma exists_root_of_dvd_prod_X_sub_C {E ι : Type*} [Field E] (S : Finset ι)
    (r : ι → E) {q : E[X]} (hq_dvd : q ∣ ∏ a ∈ S, (X - C (r a))) (hq_deg : 0 < q.natDegree) :
    ∃ a ∈ S, q.eval (r a) = 0 := by
  classical
  induction S using Finset.induction with
  | empty =>
    rw [Finset.prod_empty] at hq_dvd
    rw [Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hq_dvd)] at hq_deg
    omega
  | @insert x s hxs ih =>
    rw [Finset.prod_insert hxs] at hq_dvd
    by_cases hdiv : (X - C (r x)) ∣ q
    · exact ⟨x, Finset.mem_insert_self x s, Polynomial.dvd_iff_isRoot.mp hdiv⟩
    · have hcop : IsCoprime (X - C (r x)) q :=
        (Polynomial.irreducible_X_sub_C (r x)).coprime_iff_not_dvd.mpr hdiv
      obtain ⟨a, has, ha⟩ := ih (hcop.symm.dvd_of_dvd_mul_left hq_dvd)
      exact ⟨a, Finset.mem_insert_of_mem has, ha⟩

private lemma poly_dvd_of_map_dvd [Field F] [Field E] [Algebra F E] {g f : F[X]} (hg : g ≠ 0)
    (hdvd : g.map (algebraMap F E) ∣ f.map (algebraMap F E)) : g ∣ f := by
  let g₁ : F[X] := C g.leadingCoeff⁻¹ * g
  have hg₁_monic : g₁.Monic := Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    (inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg))
  have hg₁_dvd_map : g₁.map (algebraMap F E) ∣ f.map (algebraMap F E) := by
    rw [Polynomial.map_mul, Polynomial.map_C]
    exact (IsUnit.mul_left_dvd ((isUnit_iff_ne_zero.mpr
      ((map_ne_zero (algebraMap F E)).mpr (inv_ne_zero
        (Polynomial.leadingCoeff_ne_zero.mpr hg)))).map (C : E →+* E[X]).toMonoidHom)).mpr hdvd
  have hmod_map : (f %ₘ g₁).map (algebraMap F E) = 0 := by
    rwa [Polynomial.map_modByMonic (algebraMap F E) hg₁_monic,
      Polynomial.modByMonic_eq_zero_iff_dvd (hg₁_monic.map (algebraMap F E))]
  have hmod : f %ₘ g₁ = 0 :=
    Polynomial.map_injective (algebraMap F E) (algebraMap F E).injective (by simpa using hmod_map)
  have hg₁_dvd : g₁ ∣ f := (Polynomial.modByMonic_eq_zero_iff_dvd hg₁_monic).mp hmod
  refine dvd_trans ?_ hg₁_dvd
  exact ⟨C g.leadingCoeff⁻¹, mul_comm _ _⟩

/-- Any cyclic code on `ZMod n` is uniquely determined by its defining set. -/
theorem eq_cyclicCodeOfDefiningSet_of_isCyclicCode [Field F] [Field E] [Algebra F E] [NeZero n]
    {α : E} (hα : IsPrimitiveRoot α n) (C : TauCeti.LinearCode F (ZMod n))
    (hC : TauCeti.IsCyclicCode (TauCeti.reindex C (ZMod.finEquiv n).toEquiv))
    (D : Finset (ZMod n)) (hD : (D : Set (ZMod n)) = cyclicDefiningSet α C) :
    C = cyclicCodeOfDefiningSet F α D := by
  classical
  let C' := TauCeti.reindex C (ZMod.finEquiv n).toEquiv
  let eQ := TauCeti.cyclicQuotLinearEquiv F n
  let Isub := C'.map eQ.toLinearMap
  have hX_mul : ∀ x ∈ Isub,
      Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) X * x ∈ Isub := by
    rintro _ ⟨v, hv, rfl⟩
    refine ⟨TauCeti.cyclicShift F n v, hC v hv, ?_⟩
    dsimp only [eQ]
    rw [LinearEquiv.coe_coe]
    exact TauCeti.cyclicQuotLinearEquiv_cyclicShift v
  have hpow_mul : ∀ (k : ℕ) {x}, x ∈ Isub →
      Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) (X ^ k) * x ∈ Isub := by
    intro k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      rw [pow_succ', map_mul, mul_assoc]
      exact hX_mul _ (ih hx)
  have hp_mul : ∀ (p : F[X]) {x}, x ∈ Isub →
      Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) p * x ∈ Isub := by
    intro p x hx
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
      rw [map_add, add_mul]
      exact Isub.add_mem ih₁ ih₂
    | monomial k a =>
      rw [← C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul,
        ← Ideal.Quotient.mkₐ_eq_mk F, map_smul, smul_mul_assoc, Ideal.Quotient.mkₐ_eq_mk]
      exact Isub.smul_mem a (hpow_mul k hx)
  let I : Ideal (F[X] ⧸ Ideal.span ({X ^ n - 1} : Set F[X])) :=
    { carrier := Isub
      zero_mem' := Isub.zero_mem
      add_mem' := Isub.add_mem
      smul_mem' := fun r {x} hx ↦ by
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
        exact hp_mul p hx }
  let J : Ideal F[X] := I.comap (Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])))
  let g : F[X] := Submodule.IsPrincipal.generator J
  have hg_span : J = Ideal.span {g} := (Submodule.IsPrincipal.span_singleton_generator J).symm
  have hXn_mem : X ^ n - 1 ∈ J := by
    change Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) (X ^ n - 1) ∈ I
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
    exact I.zero_mem
  have hg_dvd_Xn : g ∣ X ^ n - 1 := by
    rw [hg_span, Ideal.mem_span_singleton] at hXn_mem
    exact hXn_mem
  have hg0 : g ≠ 0 := by
    intro hg_eq
    rw [hg_eq, zero_dvd_iff] at hg_dvd_Xn
    have hmon : (X ^ n - 1 : F[X]).Monic := by
      simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne n)
    exact hmon.ne_zero hg_dvd_Xn
  have hmem_D_iff : ∀ a : ZMod n, a ∈ D ↔ aeval (α ^ a.val) g = 0 := by
    intro a
    rw [← Finset.mem_coe, hD, mem_cyclicDefiningSet_iff]
    constructor
    · intro ha
      have hg_mem_I : Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) g ∈ I :=
        Submodule.IsPrincipal.generator_mem J
      have hv_mem : TauCeti.polyToCodeword n (g %ₘ (X ^ n - 1)) ∈ C' := by
        obtain ⟨v, hv, hvx⟩ := hg_mem_I
        have hvx' : eQ v = Ideal.Quotient.mk (Ideal.span ({X ^ n - 1} : Set F[X])) g := hvx
        have hv_eq : eQ v = eQ (TauCeti.polyToCodeword n (g %ₘ (X ^ n - 1))) := by
          rw [hvx', ← TauCeti.cyclicQuotLinearEquiv_symm_apply_mk g]
          dsimp only [eQ]
          exact ((TauCeti.cyclicQuotLinearEquiv F n).apply_symm_apply _).symm
        exact (eQ.injective hv_eq) ▸ hv
      dsimp only [C'] at hv_mem
      rw [TauCeti.mem_reindex] at hv_mem
      obtain ⟨c, hc, hcv⟩ := hv_mem
      have heval_c := ha c hc
      have hcv' : c ∘ ZMod.finEquiv n = TauCeti.polyToCodeword n (g %ₘ (X ^ n - 1)) := funext hcv
      rw [← aeval_codewordToPoly_eq_evalCyclicWord, hcv'] at heval_c
      have hmod_poly :
          TauCeti.codewordToPoly (TauCeti.polyToCodeword n (g %ₘ (X ^ n - 1))) =
            g %ₘ (X ^ n - 1) := by
        have hmon : (X ^ n - 1 : F[X]).Monic := by
          simpa only [C_1] using monic_X_pow_sub_C (1 : F) (NeZero.ne n)
        have hdeg_lt : (g %ₘ (X ^ n - 1)).degree < (n : WithBot ℕ) := by
          have h := Polynomial.degree_modByMonic_lt g hmon
          rwa [← C_1, Polynomial.degree_X_pow_sub_C (NeZero.pos n)] at h
        exact TauCeti.codewordToPoly_polyToCodeword_of_degree_lt hdeg_lt
      rw [hmod_poly, Polynomial.modByMonic_eq_sub_mul_div g] at heval_c
      have hXn_zero : aeval (α ^ a.val) (X ^ n - 1 : F[X]) = 0 := by
        rw [map_sub, map_pow, aeval_X, map_one, ← pow_mul, mul_comm a.val n, pow_mul,
          hα.pow_eq_one, one_pow, sub_self]
      rw [map_sub, map_mul, hXn_zero, zero_mul, sub_zero] at heval_c
      exact heval_c
    · intro hg_root c hc
      have hmem_I : eQ (c ∘ ZMod.finEquiv n) ∈ I :=
        ⟨c ∘ ZMod.finEquiv n, TauCeti.mem_reindex.mpr ⟨c, hc, fun _ ↦ rfl⟩, rfl⟩
      have hmem_J : TauCeti.codewordToPoly (c ∘ ZMod.finEquiv n) ∈ J := hmem_I
      rw [hg_span, Ideal.mem_span_singleton] at hmem_J
      obtain ⟨q, hq⟩ := hmem_J
      rw [← aeval_codewordToPoly_eq_evalCyclicWord, hq, map_mul, hg_root, zero_mul]
  let P : E[X] := ∏ a ∈ D, (X - Polynomial.C (α ^ a.val))
  let Q : E[X] := ∏ a ∈ Dᶜ, (X - Polynomial.C (α ^ a.val))
  have hP_dvd_g : P ∣ g.map (algebraMap F E) := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
        (sub_ne_zero.mpr ((pow_val_injective_of_isPrimitiveRoot hα).ne hab)))) fun a ha ↦ ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]
    exact (hmem_D_iff a).mp ha
  obtain ⟨q, hq⟩ := hP_dvd_g
  have hPQ : P * Q = (X ^ n - 1 : E[X]) := by
    rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
    exact (X_pow_sub_one_eq_prod_linear hα).symm
  have hq_dvd_Q : q ∣ Q := by
    have hmul_dvd : P * q ∣ P * Q := by
      rw [← hq, hPQ]
      simpa using Polynomial.map_dvd (algebraMap F E) hg_dvd_Xn
    have hP0 : P ≠ 0 := (monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _).ne_zero
    exact (mul_dvd_mul_iff_left hP0).mp hmul_dvd
  have hq_deg0 : q.natDegree = 0 := by
    by_contra hne
    obtain ⟨a, ha, ha_root⟩ :=
      exists_root_of_dvd_prod_X_sub_C Dᶜ (fun z ↦ α ^ z.val) hq_dvd_Q (Nat.pos_of_ne_zero hne)
    have hg_root : aeval (α ^ a.val) g = 0 := by
      rw [aeval_def, ← eval_map, hq, eval_mul, ha_root, mul_zero]
    exact Finset.mem_compl.mp ha ((hmem_D_iff a).mpr hg_root)
  have hq_unit : IsUnit q := by
    have hq0 : q ≠ 0 := fun hq0 ↦ by
      have hmap0 : g.map (algebraMap F E) = 0 := by rw [hq, hq0, mul_zero]
      exact hg0 (Polynomial.map_injective (algebraMap F E) (algebraMap F E).injective
        (by simpa using hmap0))
    have hq_eq : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hq_deg0
    have hc0 : q.coeff 0 ≠ 0 := fun hc ↦ hq0 (by rw [hq_eq, hc, map_zero])
    rw [hq_eq]
    exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  ext c
  constructor
  · intro hc
    rw [mem_cyclicCodeOfDefiningSet_iff]
    intro a ha
    rw [← Finset.mem_coe, hD, mem_cyclicDefiningSet_iff] at ha
    exact ha c hc
  · intro hc
    have hc_root : ∀ a ∈ D, aeval (α ^ a.val) (TauCeti.codewordToPoly (c ∘ ZMod.finEquiv n)) = 0 :=
      fun a ha ↦ by
        rw [aeval_codewordToPoly_eq_evalCyclicWord]
        exact mem_cyclicCodeOfDefiningSet_iff.mp hc a ha
    have hP_dvd_c : P ∣ (TauCeti.codewordToPoly (c ∘ ZMod.finEquiv n)).map (algebraMap F E) := by
      refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
          (sub_ne_zero.mpr ((pow_val_injective_of_isPrimitiveRoot hα).ne hab)))) fun a ha ↦ ?_
      rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]
      exact hc_root a ha
    have hg_dvd_c : g ∣ TauCeti.codewordToPoly (c ∘ ZMod.finEquiv n) := by
      refine poly_dvd_of_map_dvd (E := E) hg0 ?_
      rw [hq, mul_comm P q]
      exact hq_unit.mul_left_dvd.mpr hP_dvd_c
    have hmem_J : TauCeti.codewordToPoly (c ∘ ZMod.finEquiv n) ∈ J := by
      rw [hg_span, Ideal.mem_span_singleton]
      exact hg_dvd_c
    have hmem_I : eQ (c ∘ ZMod.finEquiv n) ∈ I := hmem_J
    obtain ⟨v, hv, hvx⟩ := hmem_I
    have hvx' : eQ v = eQ (c ∘ ZMod.finEquiv n) := hvx
    have hv_eq : v = c ∘ ZMod.finEquiv n := eQ.injective hvx'
    dsimp only [C'] at hv
    rw [SetLike.mem_coe, hv_eq, TauCeti.mem_reindex] at hv
    obtain ⟨c', hc', hcc'⟩ := hv
    have hEq : c' = c := funext fun i ↦ by
      have := hcc' ((ZMod.finEquiv n).symm i)
      simpa using this
    exact hEq ▸ hc'

/-- Two cyclic codes on `ZMod n` with the same defining set are equal. -/
theorem eq_of_cyclicDefiningSet_eq [Field F] [Field E] [Algebra F E] [NeZero n]
    {α : E} (hα : IsPrimitiveRoot α n) {C₁ C₂ : TauCeti.LinearCode F (ZMod n)}
    (hC₁ : TauCeti.IsCyclicCode (TauCeti.reindex C₁ (ZMod.finEquiv n).toEquiv))
    (hC₂ : TauCeti.IsCyclicCode (TauCeti.reindex C₂ (ZMod.finEquiv n).toEquiv))
    (heq : cyclicDefiningSet α C₁ = cyclicDefiningSet α C₂) :
    C₁ = C₂ := by
  classical
  let D : Finset (ZMod n) := Finset.univ.filter (fun a : ZMod n ↦ a ∈ cyclicDefiningSet α C₁)
  have hD₁ : (D : Set (ZMod n)) = cyclicDefiningSet α C₁ := by ext a; simp [D]
  have hD₂ : (D : Set (ZMod n)) = cyclicDefiningSet α C₂ := hD₁.trans heq
  rw [eq_cyclicCodeOfDefiningSet_of_isCyclicCode hα C₁ hC₁ D hD₁,
    eq_cyclicCodeOfDefiningSet_of_isCyclicCode hα C₂ hC₂ D hD₂]

end CyclicQuotientIdeal

end Papers.arxiv_2401_16911
