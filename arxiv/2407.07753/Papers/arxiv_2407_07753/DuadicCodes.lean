module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Olatz Sanz Larrarte, Josu
   Etxezarreta Martinez, Antonio deMarti iOlius, Javier Oliva del Moral, Pedro Crespo Bofill,
   "Quantum CSS Duadic and Triadic Codes: New Insights and Properties", arXiv:2407.07753 (v1),
   https://arxiv.org/abs/2407.07753. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07753.CyclicDefiningSet

import PaperLib.InformationTheory.Coding.CyclicIdempotent

/-!
# Binary Duadic Codes and Their Fundamental Properties

This module formalizes the binary duadic code definitions and Theorem 2.3
in Section 2.1 of *Quantum CSS Duadic and Triadic Codes: New
Insights and Properties* (`arXiv:2407.07753v1`):

1. **$2$-splittings of $\mathbb{Z}/n\mathbb{Z}$ (`TwoSplitting`, `IsTwoSplitting`)**:
   Definition 1 (`\label{splitting def}`) partitioning $\mathbb{Z}/n\mathbb{Z}$ into nonempty
   disjoint unions $X, S_1, S_2$ of $2$-cyclotomic cosets with a multiplier $\mu_b$ swapping
   $S_1 \leftrightarrow S_2$ and fixing each $2$-cyclotomic coset in $X$, plus cardinality,
   parity, swap, negation, and a length-$7$ quadratic-residue witness.
2. **Even-like and odd-like codewords/codes with respect to $X$ (`IsEvenLikeWrt`,
   `IsEvenLikeCodeWrt`, `IsOddLikeCodeWrt`, `minOddLikeWeightWrt`)**: vanishing at $\alpha^s$
   for $s \in X$ and $d_o(C) = \min\{\mathrm{wt}(c) : c \in C \setminus D\}$.
3. **Odd-like and even-like binary duadic codes (`oddLikeDuadicCode₁`, `oddLikeDuadicCode₂`,
   `evenLikeDuadicCode₁`, `evenLikeDuadicCode₂`, `IsOddLikeDuadicCode`, `IsEvenLikeDuadicCode`)**:
   Definition 2 (`\label{D:duadic}`).
4. **Fundamental properties of binary duadic codes (Theorem 2.3)**:
   permutation equivalence via $\mu_b$, dimension formulas $(n \pm |X|)/2$, sum/intersection
   identities $C_1 + C_2 = \mathbb{F}_2^n$ and $D_1 \cap D_2 = \{0\}$, Euclidean dual
   characterizations under $\mu_{-1}$, and the bound $d_o(C_i)^2 \ge d(C_1 \cap C_2)$.
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2407_07753

/-! ### 1. $2$-splittings of $\mathbb{Z}/n\mathbb{Z}$ (Definition 1, `\label{splitting def}`) -/

/-- A **$2$-splitting** `(X, S₁, S₂)` of `ZMod n` given by the multiplier `μ_b` (Definition 1,
`\label{splitting def}`): `X`, `S₁`, `S₂` are nonempty pairwise disjoint unions of
$2$-cyclotomic cosets partitioning `ZMod n`, `Nat.Coprime n b`, `μ_b(S₁) = S₂`, `μ_b(S₂) = S₁`,
and `μ_b` preserves every $2$-cyclotomic coset `Z(s)` for `s ∈ X`. -/
@[ext]
structure TwoSplitting (n : ℕ) [NeZero n] where
  /-- Fixed union of $2$-cyclotomic cosets `X`. -/
  X : Finset (ZMod n)
  /-- First swapped union of $2$-cyclotomic cosets `S₁`. -/
  S₁ : Finset (ZMod n)
  /-- Second swapped union of $2$-cyclotomic cosets `S₂`. -/
  S₂ : Finset (ZMod n)
  /-- Multiplier parameter `b` coprime to `n`. -/
  b : ℕ
  isTwoCosetUnion_X : IsTwoCosetUnion n X
  isTwoCosetUnion_S₁ : IsTwoCosetUnion n S₁
  isTwoCosetUnion_S₂ : IsTwoCosetUnion n S₂
  union_eq_univ : X ∪ S₁ ∪ S₂ = Finset.univ
  nonempty_X : X.Nonempty
  nonempty_S₁ : S₁.Nonempty
  nonempty_S₂ : S₂.Nonempty
  disjoint_X_S₁ : Disjoint X S₁
  disjoint_X_S₂ : Disjoint X S₂
  disjoint_S₁_S₂ : Disjoint S₁ S₂
  coprime_b : Nat.Coprime n b
  image_S₁ : S₁.image ((b : ZMod n) * ·) = S₂
  image_S₂ : S₂.image ((b : ZMod n) * ·) = S₁
  image_coset_X : ∀ s ∈ X,
    (ZMod.cyclotomicCoset n 2 s).image ((b : ZMod n) * ·) = ZMod.cyclotomicCoset n 2 s

/-- Predicate stating that `(X, S₁, S₂)` is a $2$-splitting of `ZMod n` given by `μ_b`. -/
def IsTwoSplitting (n b : ℕ) [NeZero n] (X S₁ S₂ : Finset (ZMod n)) : Prop :=
  ∃ sp : TwoSplitting n, sp.b = b ∧ sp.X = X ∧ sp.S₁ = S₁ ∧ sp.S₂ = S₂

/-- Definitional characterization of `IsTwoSplitting`. -/
theorem isTwoSplitting_def (n b : ℕ) [NeZero n] (X S₁ S₂ : Finset (ZMod n)) :
    IsTwoSplitting n b X S₁ S₂ ↔
      ∃ sp : TwoSplitting n, sp.b = b ∧ sp.X = X ∧ sp.S₁ = S₁ ∧ sp.S₂ = S₂ := Iff.rfl

private lemma mul_b_injective {n b : ℕ} (hnb : Nat.Coprime n b) :
    Function.Injective (fun x : ZMod n ↦ (b : ZMod n) * x) := by
  let u := ZMod.unitOfCoprime b hnb.symm
  have hb : (b : ZMod n) = (u : ZMod n) := (ZMod.coe_unitOfCoprime b hnb.symm).symm
  intro x y hxy
  have h1 := congrArg (fun z : ZMod n ↦ ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * z) hxy
  dsimp only at h1
  rw [hb, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul,
    ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at h1
  exact h1

namespace TwoSplitting

/-- In any $2$-splitting `(X, S₁, S₂)`, `#S₁ = #S₂`. -/
theorem card_S₁_eq_card_S₂ {n : ℕ} [NeZero n] (sp : TwoSplitting n) : #sp.S₁ = #sp.S₂ := by
  rw [← sp.image_S₁, Finset.card_image_of_injective _ (mul_b_injective sp.coprime_b)]

/-- In any $2$-splitting `(X, S₁, S₂)` of `ZMod n`, `#X + 2 * #S₁ = n`. -/
theorem card_X_add_two_mul_card_S₁ {n : ℕ} [NeZero n] (sp : TwoSplitting n) :
    #sp.X + 2 * #sp.S₁ = n := by
  have hdisj₁ : Disjoint (sp.X ∪ sp.S₁) sp.S₂ :=
    Finset.disjoint_union_left.mpr ⟨sp.disjoint_X_S₂, sp.disjoint_S₁_S₂⟩
  have hcard : #(sp.X ∪ sp.S₁ ∪ sp.S₂) = n := by
    rw [sp.union_eq_univ, Finset.card_univ, ZMod.card]
  rw [Finset.card_union_of_disjoint hdisj₁, Finset.card_union_of_disjoint sp.disjoint_X_S₁,
    ← sp.card_S₁_eq_card_S₂] at hcard; omega

/-- When `n` is odd, `#sp.X` is odd. -/
theorem odd_card_X {n : ℕ} [NeZero n] (sp : TwoSplitting n) (hn : Odd n) : Odd #sp.X := by
  have hsum := sp.card_X_add_two_mul_card_S₁; rcases hn with ⟨k, rfl⟩; exact ⟨k - #sp.S₁, by omega⟩

/-- When `n` is odd, `2` divides `n + #sp.X`. -/
theorem two_dvd_add_card_X {n : ℕ} [NeZero n] (sp : TwoSplitting n) (hn : Odd n) :
    2 ∣ n + #sp.X := by
  have hsum := sp.card_X_add_two_mul_card_S₁; rcases hn with ⟨k, rfl⟩; omega

/-- When `n` is odd, `2` divides `n - #sp.X`. -/
theorem two_dvd_sub_card_X {n : ℕ} [NeZero n] (sp : TwoSplitting n) (hn : Odd n) :
    2 ∣ n - #sp.X := by
  have hsum := sp.card_X_add_two_mul_card_S₁; rcases hn with ⟨k, rfl⟩; omega

/-- For `s ∈ sp.X`, `(b : ZMod n) * s` lies in the $2$-cyclotomic coset of `s`. -/
theorem mul_mem_cyclotomicCoset_of_mem_X {n : ℕ} [NeZero n] (sp : TwoSplitting n)
    {s : ZMod n} (hs : s ∈ sp.X) : (sp.b : ZMod n) * s ∈ ZMod.cyclotomicCoset n 2 s := by
  rw [← sp.image_coset_X s hs]
  exact Finset.mem_image_of_mem _ (ZMod.self_mem_cyclotomicCoset n 2 s)

/-- Multiplication by `b` maps `sp.X` onto `sp.X`. -/
theorem image_X {n : ℕ} [NeZero n] (sp : TwoSplitting n) :
    sp.X.image ((sp.b : ZMod n) * ·) = sp.X := by
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
  · rcases Finset.mem_image.mp hy with ⟨s, hsX, rfl⟩
    exact (isTwoCosetUnion_def n sp.X).mp sp.isTwoCosetUnion_X s hsX
      (sp.mul_mem_cyclotomicCoset_of_mem_X hsX)
  · rw [Finset.card_image_of_injective _ (mul_b_injective sp.coprime_b)]

/-- Swapping `S₁` and `S₂` in a $2$-splitting produces another $2$-splitting given by `μ_b`. -/
def swap {n : ℕ} [NeZero n] (sp : TwoSplitting n) : TwoSplitting n where
  X := sp.X; S₁ := sp.S₂; S₂ := sp.S₁; b := sp.b
  isTwoCosetUnion_X := sp.isTwoCosetUnion_X
  isTwoCosetUnion_S₁ := sp.isTwoCosetUnion_S₂
  isTwoCosetUnion_S₂ := sp.isTwoCosetUnion_S₁
  union_eq_univ := by
    have hcomm : sp.X ∪ sp.S₂ ∪ sp.S₁ = sp.X ∪ sp.S₁ ∪ sp.S₂ := by
      rw [Finset.union_assoc, Finset.union_comm sp.S₂ sp.S₁, ← Finset.union_assoc]
    rw [hcomm, sp.union_eq_univ]
  nonempty_X := sp.nonempty_X; nonempty_S₁ := sp.nonempty_S₂; nonempty_S₂ := sp.nonempty_S₁
  disjoint_X_S₁ := sp.disjoint_X_S₂; disjoint_X_S₂ := sp.disjoint_X_S₁
  disjoint_S₁_S₂ := sp.disjoint_S₁_S₂.symm; coprime_b := sp.coprime_b
  image_S₁ := sp.image_S₂; image_S₂ := sp.image_S₁; image_coset_X := sp.image_coset_X

private lemma disjoint_neg_of_X {n : ℕ} [NeZero n] (sp : TwoSplitting n)
    (hXneg : sp.X.image (-·) = sp.X) {A : Finset (ZMod n)} (hdisj : Disjoint sp.X A) :
    Disjoint sp.X (A.image (-·)) := by
  rw [Finset.disjoint_left, ← hXneg]; intro x hxX hxA
  rcases Finset.mem_image.mp hxX with ⟨y, hyX, rfl⟩
  rcases Finset.mem_image.mp hxA with ⟨s, hsA, hys⟩
  exact Finset.disjoint_left.mp hdisj hyX (neg_injective hys ▸ hsA)

private lemma image_neg_mul_b {n : ℕ} (b : ℕ) (A : Finset (ZMod n)) :
    (A.image (-·)).image ((b : ZMod n) * ·) = (A.image ((b : ZMod n) * ·)).image (-·) := by
  ext y; simp only [Finset.mem_image]
  exact ⟨by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨(b : ZMod n) * s, ⟨s, hs, rfl⟩, by ring⟩,
    by rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; exact ⟨-s, ⟨s, hs, rfl⟩, by ring⟩⟩

/-- If `n` is odd and `-X = X`, then `(X, -S₁, -S₂)` is also a $2$-splitting given by `μ_b`. -/
def neg {n : ℕ} [NeZero n] (sp : TwoSplitting n) (hn : Odd n)
    (hXneg : sp.X.image (-·) = sp.X) : TwoSplitting n where
  X := sp.X; S₁ := sp.S₁.image (-·); S₂ := sp.S₂.image (-·); b := sp.b
  isTwoCosetUnion_X := sp.isTwoCosetUnion_X
  isTwoCosetUnion_S₁ := sp.isTwoCosetUnion_S₁.neg hn
  isTwoCosetUnion_S₂ := sp.isTwoCosetUnion_S₂.neg hn
  union_eq_univ := by
    ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, iff_true]
    have hmem : -x ∈ sp.X ∪ sp.S₁ ∪ sp.S₂ := by rw [sp.union_eq_univ]; exact Finset.mem_univ _
    simp only [Finset.mem_union] at hmem
    rcases hmem with (h1 | h2) | h3
    · left; left; rw [← hXneg]; exact Finset.mem_image.mpr ⟨-x, h1, neg_neg x⟩
    · left; right; exact ⟨-x, h2, neg_neg x⟩
    · right; exact ⟨-x, h3, neg_neg x⟩
  nonempty_X := sp.nonempty_X
  nonempty_S₁ := sp.nonempty_S₁.image _; nonempty_S₂ := sp.nonempty_S₂.image _
  disjoint_X_S₁ := disjoint_neg_of_X sp hXneg sp.disjoint_X_S₁
  disjoint_X_S₂ := disjoint_neg_of_X sp hXneg sp.disjoint_X_S₂
  disjoint_S₁_S₂ := by
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    rcases Finset.mem_image.mp hx₁ with ⟨s₁, hs₁, rfl⟩
    rcases Finset.mem_image.mp hx₂ with ⟨s₂, hs₂, h12⟩
    exact Finset.disjoint_left.mp sp.disjoint_S₁_S₂ hs₁ (neg_injective h12 ▸ hs₂)
  coprime_b := sp.coprime_b
  image_S₁ := by rw [image_neg_mul_b, sp.image_S₁]
  image_S₂ := by rw [image_neg_mul_b, sp.image_S₂]
  image_coset_X := sp.image_coset_X

end TwoSplitting

/-- Non-vacuity witness: `({0}, {1, 2, 4}, {3, 5, 6})` with multiplier `b = 3` is a $2$-splitting
of `ZMod 7`. -/
theorem nonempty_twoSplitting_seven : Nonempty (TwoSplitting 7) := by
  refine ⟨{
    X := {0}, S₁ := {1, 2, 4}, S₂ := {3, 5, 6}, b := 3
    isTwoCosetUnion_X := (isTwoCosetUnion_iff_mul_two (by decide : Odd 7) _).mpr (by decide)
    isTwoCosetUnion_S₁ := (isTwoCosetUnion_iff_mul_two (by decide : Odd 7) _).mpr (by decide)
    isTwoCosetUnion_S₂ := (isTwoCosetUnion_iff_mul_two (by decide : Odd 7) _).mpr (by decide)
    union_eq_univ := by decide, nonempty_X := by decide, nonempty_S₁ := by decide
    nonempty_S₂ := by decide, disjoint_X_S₁ := by decide, disjoint_X_S₂ := by decide
    disjoint_S₁_S₂ := by decide, coprime_b := by decide, image_S₁ := by decide
    image_S₂ := by decide
    image_coset_X := fun s hs ↦ by
      have hs0 : s = 0 := Finset.mem_singleton.mp hs
      subst hs0; rw [ZMod.cyclotomicCoset_zero]; decide }⟩

/-! ### 2. Even-like and odd-like codewords/codes wrt `X`, and `minOddLikeWeightWrt` -/

/-- A binary word `c : Fin n → ZMod 2` is **even-like with respect to `X`** (relative to `α`) if
`c(α ^ s.val) = 0` for every `s ∈ X`. -/
def IsEvenLikeWrt {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (α : E) (X : Finset (ZMod n)) (c : Fin n → ZMod 2) : Prop :=
  ∀ s ∈ X, Polynomial.aeval (α ^ s.val) (TauCeti.codewordToPoly c) = 0

/-- Definitional unfolding of `IsEvenLikeWrt`. -/
theorem isEvenLikeWrt_def {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (α : E) (X : Finset (ZMod n)) (c : Fin n → ZMod 2) :
    IsEvenLikeWrt α X c ↔
      ∀ s ∈ X, Polynomial.aeval (α ^ s.val) (TauCeti.codewordToPoly c) = 0 := Iff.rfl

/-- `IsEvenLikeWrt α X c` is equivalent to membership in `cyclicCodeOfDefiningSet α X`. -/
@[simp]
theorem isEvenLikeWrt_iff_mem_cyclicCodeOfDefiningSet {n : ℕ} {E : Type*} [Field E]
    [Algebra (ZMod 2) E] (α : E) (X : Finset (ZMod n)) (c : Fin n → ZMod 2) :
    IsEvenLikeWrt α X c ↔ c ∈ cyclicCodeOfDefiningSet α X := by
  rw [isEvenLikeWrt_def, mem_cyclicCodeOfDefiningSet]

/-- The zero word is even-like with respect to every `X`. -/
theorem isEvenLikeWrt_zero {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (α : E) (X : Finset (ZMod n)) : IsEvenLikeWrt α X 0 := by simp

/-- A binary linear code `C` is **even-like with respect to `X`** if every codeword of `C` is
even-like with respect to `X`. -/
def IsEvenLikeCodeWrt {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (α : E) (X : Finset (ZMod n)) (C : TauCeti.LinearCode (ZMod 2) (Fin n)) : Prop :=
  ∀ c ∈ C, IsEvenLikeWrt α X c

/-- `IsEvenLikeCodeWrt α X C` is equivalent to `C ≤ cyclicCodeOfDefiningSet α X`. -/
@[simp]
theorem isEvenLikeCodeWrt_iff_le_cyclicCodeOfDefiningSet {n : ℕ} {E : Type*} [Field E]
    [Algebra (ZMod 2) E] (α : E) (X : Finset (ZMod n))
    (C : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    IsEvenLikeCodeWrt α X C ↔ C ≤ cyclicCodeOfDefiningSet α X :=
  ⟨fun h c hc ↦ (isEvenLikeWrt_iff_mem_cyclicCodeOfDefiningSet α X c).mp (h c hc),
    fun h c hc ↦ (isEvenLikeWrt_iff_mem_cyclicCodeOfDefiningSet α X c).mpr (h hc)⟩

/-- Any defining-set code `cyclicCodeOfDefiningSet α A` with `X ⊆ A` is even-like wrt `X`. -/
theorem isEvenLikeCodeWrt_cyclicCodeOfDefiningSet_of_subset {n : ℕ} {E : Type*} [Field E]
    [Algebra (ZMod 2) E] (α : E) {X A : Finset (ZMod n)} (hXA : X ⊆ A) :
    IsEvenLikeCodeWrt α X (cyclicCodeOfDefiningSet α A) :=
  (isEvenLikeCodeWrt_iff_le_cyclicCodeOfDefiningSet α X _).mpr (cyclicCodeOfDefiningSet_anti α hXA)

/-- A binary linear code `C` is **odd-like with respect to `X`** if it is not even-like wrt `X`. -/
def IsOddLikeCodeWrt {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (α : E) (X : Finset (ZMod n)) (C : TauCeti.LinearCode (ZMod 2) (Fin n)) : Prop :=
  ¬ IsEvenLikeCodeWrt α X C

/-- Characterization of `IsOddLikeCodeWrt` as existence of an odd-like codeword in `C`. -/
@[simp]
theorem isOddLikeCodeWrt_iff {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (α : E) (X : Finset (ZMod n)) (C : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    IsOddLikeCodeWrt α X C ↔ ∃ c ∈ C, ¬ IsEvenLikeWrt α X c := by
  unfold IsOddLikeCodeWrt IsEvenLikeCodeWrt; push Not; rfl

/-- The **minimum odd-like weight** $d_o(C)$ of `C` with respect to `X`. -/
noncomputable def minOddLikeWeightWrt {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (α : E) (X : Finset (ZMod n)) (C : TauCeti.LinearCode (ZMod 2) (Fin n)) : ℕ :=
  sInf { w | ∃ c ∈ C, ¬ IsEvenLikeWrt α X c ∧ hammingNorm c = w }

/-- Definitional unfolding of `minOddLikeWeightWrt`. -/
theorem minOddLikeWeightWrt_def {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (α : E) (X : Finset (ZMod n)) (C : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    minOddLikeWeightWrt α X C =
      sInf { w | ∃ c ∈ C, ¬ IsEvenLikeWrt α X c ∧ hammingNorm c = w } := (rfl)

/-- Any odd-like codeword `c ∈ C` has weight at least `minOddLikeWeightWrt α X C`. -/
theorem minOddLikeWeightWrt_le {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {α : E} {X : Finset (ZMod n)} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {c : Fin n → ZMod 2} (hc : c ∈ C) (hodd : ¬ IsEvenLikeWrt α X c) :
    minOddLikeWeightWrt α X C ≤ hammingNorm c := Nat.sInf_le ⟨c, hc, hodd, rfl⟩

/-- When `C` is odd-like wrt `X`, some odd-like codeword in `C` attains `minOddLikeWeightWrt`. -/
theorem exists_not_isEvenLikeWrt_hammingNorm_eq_minOddLikeWeightWrt {n : ℕ} {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {α : E} {X : Finset (ZMod n)}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} (hodd : IsOddLikeCodeWrt α X C) :
    ∃ c ∈ C, ¬ IsEvenLikeWrt α X c ∧ hammingNorm c = minOddLikeWeightWrt α X C := by
  obtain ⟨c₀, hc₀, hodd₀⟩ := (isOddLikeCodeWrt_iff α X C).mp hodd
  have hne : { w | ∃ c ∈ C, ¬ IsEvenLikeWrt α X c ∧ hammingNorm c = w }.Nonempty :=
    ⟨hammingNorm c₀, c₀, hc₀, hodd₀, rfl⟩
  exact Nat.sInf_mem hne

/-- When `C` is odd-like with respect to `X`, `0 < minOddLikeWeightWrt α X C`. -/
theorem pos_minOddLikeWeightWrt {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {α : E} {X : Finset (ZMod n)} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    (hodd : IsOddLikeCodeWrt α X C) : 0 < minOddLikeWeightWrt α X C := by
  obtain ⟨c, _, hc_odd, hnorm⟩ := exists_not_isEvenLikeWrt_hammingNorm_eq_minOddLikeWeightWrt hodd
  rw [← hnorm, Nat.pos_iff_ne_zero]
  intro h0; rw [hammingNorm_eq_zero] at h0; subst h0
  exact hc_odd (isEvenLikeWrt_zero α X)

/-- Strict inclusion `cyclicCodeOfDefiningSet α (S₁ ∪ X) < cyclicCodeOfDefiningSet α S₁` when
`n` is odd, `S₁, X` are disjoint unions of $2$-cyclotomic cosets, and `X` is nonempty. -/
theorem cyclicCodeOfDefiningSet_union_lt {n : ℕ} (hn : Odd n) {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) {S₁ X : Finset (ZMod n)}
    (hS₁ : IsTwoCosetUnion n S₁) (hX : IsTwoCosetUnion n X)
    (hXne : X.Nonempty) (hdisj : Disjoint X S₁) :
    cyclicCodeOfDefiningSet α (S₁ ∪ X) < cyclicCodeOfDefiningSet α S₁ := by
  refine lt_of_le_of_ne (cyclicCodeOfDefiningSet_anti α Finset.subset_union_left) fun heq ↦ ?_
  have hsub : S₁ ∪ X ⊆ S₁ :=
    (cyclicCodeOfDefiningSet_subset_iff hn hα (hS₁.union hX) hS₁).mpr (le_of_eq heq.symm)
  obtain ⟨x, hx⟩ := hXne
  exact Finset.disjoint_left.mp hdisj hx ((Finset.subset_union_right.trans hsub) hx)

/-- `cyclicCodeOfDefiningSet α S₁` is odd-like wrt `X` when `n` is odd, `S₁, X` are disjoint
unions of $2$-cyclotomic cosets, and `X` is nonempty. -/
theorem isOddLikeCodeWrt_cyclicCodeOfDefiningSet {n : ℕ} (hn : Odd n) {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) {S₁ X : Finset (ZMod n)}
    (hS₁ : IsTwoCosetUnion n S₁) (hX : IsTwoCosetUnion n X)
    (hXne : X.Nonempty) (hdisj : Disjoint X S₁) :
    IsOddLikeCodeWrt α X (cyclicCodeOfDefiningSet α S₁) := by
  obtain ⟨c, hcC, hcD⟩ :=
    IsConcreteLE.exists_of_lt (cyclicCodeOfDefiningSet_union_lt hn hα hS₁ hX hXne hdisj)
  rw [isOddLikeCodeWrt_iff]
  refine ⟨c, hcC, fun hev ↦ hcD ?_⟩
  rw [cyclicCodeOfDefiningSet_union, Submodule.mem_inf]
  exact ⟨hcC, (isEvenLikeWrt_iff_mem_cyclicCodeOfDefiningSet α X c).mp hev⟩

/-- For `C = cyclicCodeOfDefiningSet α S₁` and `D = cyclicCodeOfDefiningSet α (S₁ ∪ X)`,
`minOddLikeWeightWrt α X C = sInf { w | ∃ c ∈ C, c ∉ D ∧ hammingNorm c = w }`. -/
theorem minOddLikeWeightWrt_eq_sInf_sdiff {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (α : E) (S₁ X : Finset (ZMod n)) :
    minOddLikeWeightWrt α X (cyclicCodeOfDefiningSet α S₁) =
      sInf { w | ∃ c ∈ cyclicCodeOfDefiningSet α S₁,
        c ∉ cyclicCodeOfDefiningSet α (S₁ ∪ X) ∧ hammingNorm c = w } := by
  rw [minOddLikeWeightWrt_def]; congr 1
  refine Set.ext fun w ↦ ?_
  simp only [Set.mem_ofPred_eq, cyclicCodeOfDefiningSet_union, Submodule.mem_inf,
    isEvenLikeWrt_iff_mem_cyclicCodeOfDefiningSet]
  exact ⟨fun ⟨c, hc, hnot, hw⟩ ↦ ⟨c, hc, fun ⟨_, hcX⟩ ↦ hnot hcX, hw⟩,
    fun ⟨c, hc, hnot, hw⟩ ↦ ⟨c, hc, fun hcX ↦ hnot ⟨hc, hcX⟩, hw⟩⟩

/-! ### 3. Odd-like and even-like binary duadic codes (Definition 2, `\label{D:duadic}`) -/

/-- First **odd-like duadic code** `C₁` of a $2$-splitting `(X, S₁, S₂)` (defining set `S₁`). -/
noncomputable def oddLikeDuadicCode₁ {n : ℕ} [NeZero n] (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] (α : E) :
    TauCeti.LinearCode (ZMod 2) (Fin n) := cyclicCodeOfDefiningSet α sp.S₁

/-- Second **odd-like duadic code** `C₂` of a $2$-splitting `(X, S₁, S₂)` (defining set `S₂`). -/
noncomputable def oddLikeDuadicCode₂ {n : ℕ} [NeZero n] (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] (α : E) :
    TauCeti.LinearCode (ZMod 2) (Fin n) := cyclicCodeOfDefiningSet α sp.S₂

/-- First **even-like duadic code** `D₁` of a $2$-splitting `(X, S₁, S₂)` (`S₁ ∪ X`). -/
noncomputable def evenLikeDuadicCode₁ {n : ℕ} [NeZero n] (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] (α : E) :
    TauCeti.LinearCode (ZMod 2) (Fin n) := cyclicCodeOfDefiningSet α (sp.S₁ ∪ sp.X)

/-- Second **even-like duadic code** `D₂` of a $2$-splitting `(X, S₁, S₂)` (`S₂ ∪ X`). -/
noncomputable def evenLikeDuadicCode₂ {n : ℕ} [NeZero n] (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] (α : E) :
    TauCeti.LinearCode (ZMod 2) (Fin n) := cyclicCodeOfDefiningSet α (sp.S₂ ∪ sp.X)

/-- Predicate characterizing **odd-like duadic codes** (Definition 2, `\label{D:duadic}`). -/
def IsOddLikeDuadicCode {n : ℕ} [NeZero n] {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (α : E) (C : TauCeti.LinearCode (ZMod 2) (Fin n)) : Prop :=
  ∃ sp : TwoSplitting n, C = oddLikeDuadicCode₁ sp α ∨ C = oddLikeDuadicCode₂ sp α

/-- Predicate characterizing **even-like duadic codes** (Definition 2, `\label{D:duadic}`). -/
def IsEvenLikeDuadicCode {n : ℕ} [NeZero n] {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (α : E) (D : TauCeti.LinearCode (ZMod 2) (Fin n)) : Prop :=
  ∃ sp : TwoSplitting n, D = evenLikeDuadicCode₁ sp α ∨ D = evenLikeDuadicCode₂ sp α

/-- Definitional unfolding of `oddLikeDuadicCode₁`. -/
theorem oddLikeDuadicCode₁_def {n : ℕ} [NeZero n] (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] (α : E) :
    oddLikeDuadicCode₁ sp α = cyclicCodeOfDefiningSet α sp.S₁ := (rfl)

/-- Definitional unfolding of `oddLikeDuadicCode₂`. -/
theorem oddLikeDuadicCode₂_def {n : ℕ} [NeZero n] (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] (α : E) :
    oddLikeDuadicCode₂ sp α = cyclicCodeOfDefiningSet α sp.S₂ := (rfl)

/-- Definitional unfolding of `evenLikeDuadicCode₁`. -/
theorem evenLikeDuadicCode₁_def {n : ℕ} [NeZero n] (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] (α : E) :
    evenLikeDuadicCode₁ sp α = cyclicCodeOfDefiningSet α (sp.S₁ ∪ sp.X) := (rfl)

/-- Definitional unfolding of `evenLikeDuadicCode₂`. -/
theorem evenLikeDuadicCode₂_def {n : ℕ} [NeZero n] (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] (α : E) :
    evenLikeDuadicCode₂ sp α = cyclicCodeOfDefiningSet α (sp.S₂ ∪ sp.X) := (rfl)

/-- `evenLikeDuadicCode₁ sp α < oddLikeDuadicCode₁ sp α`. -/
theorem evenLikeDuadicCode₁_lt_oddLikeDuadicCode₁ {n : ℕ} [NeZero n] (hn : Odd n)
    (sp : TwoSplitting n) {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {α : E} (hα : IsPrimitiveRoot α n) : evenLikeDuadicCode₁ sp α < oddLikeDuadicCode₁ sp α :=
  cyclicCodeOfDefiningSet_union_lt hn hα sp.isTwoCosetUnion_S₁ sp.isTwoCosetUnion_X
    sp.nonempty_X sp.disjoint_X_S₁

/-- `evenLikeDuadicCode₂ sp α < oddLikeDuadicCode₂ sp α`. -/
theorem evenLikeDuadicCode₂_lt_oddLikeDuadicCode₂ {n : ℕ} [NeZero n] (hn : Odd n)
    (sp : TwoSplitting n) {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {α : E} (hα : IsPrimitiveRoot α n) : evenLikeDuadicCode₂ sp α < oddLikeDuadicCode₂ sp α :=
  cyclicCodeOfDefiningSet_union_lt hn hα sp.isTwoCosetUnion_S₂ sp.isTwoCosetUnion_X
    sp.nonempty_X sp.disjoint_X_S₂

/-- `oddLikeDuadicCode₁ sp α` is odd-like with respect to `sp.X`. -/
theorem isOddLikeCodeWrt_oddLikeDuadicCode₁ {n : ℕ} [NeZero n] (hn : Odd n)
    (sp : TwoSplitting n) {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {α : E} (hα : IsPrimitiveRoot α n) : IsOddLikeCodeWrt α sp.X (oddLikeDuadicCode₁ sp α) :=
  isOddLikeCodeWrt_cyclicCodeOfDefiningSet hn hα sp.isTwoCosetUnion_S₁ sp.isTwoCosetUnion_X
    sp.nonempty_X sp.disjoint_X_S₁

/-- `oddLikeDuadicCode₂ sp α` is odd-like with respect to `sp.X`. -/
theorem isOddLikeCodeWrt_oddLikeDuadicCode₂ {n : ℕ} [NeZero n] (hn : Odd n)
    (sp : TwoSplitting n) {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {α : E} (hα : IsPrimitiveRoot α n) : IsOddLikeCodeWrt α sp.X (oddLikeDuadicCode₂ sp α) :=
  isOddLikeCodeWrt_cyclicCodeOfDefiningSet hn hα sp.isTwoCosetUnion_S₂ sp.isTwoCosetUnion_X
    sp.nonempty_X sp.disjoint_X_S₂

/-- `evenLikeDuadicCode₁ sp α` is even-like with respect to `sp.X`. -/
theorem isEvenLikeCodeWrt_evenLikeDuadicCode₁ {n : ℕ} [NeZero n] (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] (α : E) :
    IsEvenLikeCodeWrt α sp.X (evenLikeDuadicCode₁ sp α) :=
  isEvenLikeCodeWrt_cyclicCodeOfDefiningSet_of_subset α Finset.subset_union_right

/-- `evenLikeDuadicCode₂ sp α` is even-like with respect to `sp.X`. -/
theorem isEvenLikeCodeWrt_evenLikeDuadicCode₂ {n : ℕ} [NeZero n] (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] (α : E) :
    IsEvenLikeCodeWrt α sp.X (evenLikeDuadicCode₂ sp α) :=
  isEvenLikeCodeWrt_cyclicCodeOfDefiningSet_of_subset α Finset.subset_union_right

/-! ### 4. Fundamental properties of binary duadic codes (Theorem 2.3) -/

private lemma inv_image_of_mul_image_eq {n b : ℕ} (hnb : Nat.Coprime n b)
    {A B : Finset (ZMod n)} (hAB : A.image ((b : ZMod n) * ·) = B) :
    B.image ((((ZMod.unitOfCoprime b hnb.symm)⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) = A := by
  let u := ZMod.unitOfCoprime b hnb.symm
  have hb : (b : ZMod n) = (u : ZMod n) := (ZMod.coe_unitOfCoprime b hnb.symm).symm
  rw [← hAB]; ext x; simp only [Finset.mem_image]
  refine ⟨?_, fun hx ↦ ⟨(b : ZMod n) * x, ⟨x, hx, rfl⟩, ?_⟩⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    rw [hb, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]; exact ha
  · rw [hb, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- **Theorem 2.3 (1)**: `μ_b(C₁) = C₂`. -/
theorem map_multiplierLinearEquiv_oddLikeDuadicCode₁ {n : ℕ} [NeZero n] (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) :
    (oddLikeDuadicCode₁ sp α).map (multiplierLinearEquiv n sp.coprime_b).toLinearMap =
      oddLikeDuadicCode₂ sp α := by
  rw [oddLikeDuadicCode₁_def, oddLikeDuadicCode₂_def,
    map_multiplierLinearEquiv_cyclicCodeOfDefiningSet sp.coprime_b hα sp.S₁,
    inv_image_of_mul_image_eq sp.coprime_b sp.image_S₂]

/-- **Theorem 2.3 (1)**: `μ_b(C₂) = C₁`. -/
theorem map_multiplierLinearEquiv_oddLikeDuadicCode₂ {n : ℕ} [NeZero n] (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) :
    (oddLikeDuadicCode₂ sp α).map (multiplierLinearEquiv n sp.coprime_b).toLinearMap =
      oddLikeDuadicCode₁ sp α := by
  rw [oddLikeDuadicCode₂_def, oddLikeDuadicCode₁_def,
    map_multiplierLinearEquiv_cyclicCodeOfDefiningSet sp.coprime_b hα sp.S₂,
    inv_image_of_mul_image_eq sp.coprime_b sp.image_S₁]

/-- **Theorem 2.3 (1)**: `μ_b(D₁) = D₂`. -/
theorem map_multiplierLinearEquiv_evenLikeDuadicCode₁ {n : ℕ} [NeZero n] (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) :
    (evenLikeDuadicCode₁ sp α).map (multiplierLinearEquiv n sp.coprime_b).toLinearMap =
      evenLikeDuadicCode₂ sp α := by
  have hunion : (sp.S₂ ∪ sp.X).image ((sp.b : ZMod n) * ·) = sp.S₁ ∪ sp.X := by
    rw [Finset.image_union, sp.image_S₂, sp.image_X]
  rw [evenLikeDuadicCode₁_def, evenLikeDuadicCode₂_def,
    map_multiplierLinearEquiv_cyclicCodeOfDefiningSet sp.coprime_b hα (sp.S₁ ∪ sp.X),
    inv_image_of_mul_image_eq sp.coprime_b hunion]

/-- **Theorem 2.3 (1)**: `μ_b(D₂) = D₁`. -/
theorem map_multiplierLinearEquiv_evenLikeDuadicCode₂ {n : ℕ} [NeZero n] (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) :
    (evenLikeDuadicCode₂ sp α).map (multiplierLinearEquiv n sp.coprime_b).toLinearMap =
      evenLikeDuadicCode₁ sp α := by
  have hunion : (sp.S₁ ∪ sp.X).image ((sp.b : ZMod n) * ·) = sp.S₂ ∪ sp.X := by
    rw [Finset.image_union, sp.image_S₁, sp.image_X]
  rw [evenLikeDuadicCode₂_def, evenLikeDuadicCode₁_def,
    map_multiplierLinearEquiv_cyclicCodeOfDefiningSet sp.coprime_b hα (sp.S₂ ∪ sp.X),
    inv_image_of_mul_image_eq sp.coprime_b hunion]

/-- **Theorem 2.3 (1)**: `C₁` and `C₂` are permutation equivalent. -/
theorem isPermutationEquivalent_oddLikeDuadicCodes {n : ℕ} [NeZero n] (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) :
    TauCeti.IsPermutationEquivalent (oddLikeDuadicCode₁ sp α) (oddLikeDuadicCode₂ sp α) :=
  TauCeti.isPermutationEquivalent_iff.mpr
    ⟨multiplierPerm n sp.coprime_b, map_multiplierLinearEquiv_oddLikeDuadicCode₁ sp hα⟩

/-- **Theorem 2.3 (1)**: `D₁` and `D₂` are permutation equivalent. -/
theorem isPermutationEquivalent_evenLikeDuadicCodes {n : ℕ} [NeZero n] (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) :
    TauCeti.IsPermutationEquivalent (evenLikeDuadicCode₁ sp α) (evenLikeDuadicCode₂ sp α) :=
  TauCeti.isPermutationEquivalent_iff.mpr
    ⟨multiplierPerm n sp.coprime_b, map_multiplierLinearEquiv_evenLikeDuadicCode₁ sp hα⟩

/-- **Theorem 2.3 (2)**: `dim(C₁) = (n + #X) / 2`. -/
theorem finrank_oddLikeDuadicCode₁ {n : ℕ} [NeZero n] (hn : Odd n) (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) :
    Module.finrank (ZMod 2) (oddLikeDuadicCode₁ sp α) = (n + #sp.X) / 2 := by
  rw [oddLikeDuadicCode₁_def, finrank_cyclicCodeOfDefiningSet hn hα sp.isTwoCosetUnion_S₁]
  have hsum := sp.card_X_add_two_mul_card_S₁; omega

/-- **Theorem 2.3 (2)**: `dim(C₂) = (n + #X) / 2`. -/
theorem finrank_oddLikeDuadicCode₂ {n : ℕ} [NeZero n] (hn : Odd n) (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) :
    Module.finrank (ZMod 2) (oddLikeDuadicCode₂ sp α) = (n + #sp.X) / 2 := by
  rw [oddLikeDuadicCode₂_def, finrank_cyclicCodeOfDefiningSet hn hα sp.isTwoCosetUnion_S₂,
    ← sp.card_S₁_eq_card_S₂]; have hsum := sp.card_X_add_two_mul_card_S₁; omega

/-- **Theorem 2.3 (2)**: `dim(D₁) = (n - #X) / 2`. -/
theorem finrank_evenLikeDuadicCode₁ {n : ℕ} [NeZero n] (hn : Odd n) (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) :
    Module.finrank (ZMod 2) (evenLikeDuadicCode₁ sp α) = (n - #sp.X) / 2 := by
  rw [evenLikeDuadicCode₁_def,
    finrank_cyclicCodeOfDefiningSet hn hα (sp.isTwoCosetUnion_S₁.union sp.isTwoCosetUnion_X),
    Finset.card_union_of_disjoint sp.disjoint_X_S₁.symm]
  have hsum := sp.card_X_add_two_mul_card_S₁; omega

/-- **Theorem 2.3 (2)**: `dim(D₂) = (n - #X) / 2`. -/
theorem finrank_evenLikeDuadicCode₂ {n : ℕ} [NeZero n] (hn : Odd n) (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) :
    Module.finrank (ZMod 2) (evenLikeDuadicCode₂ sp α) = (n - #sp.X) / 2 := by
  rw [evenLikeDuadicCode₂_def,
    finrank_cyclicCodeOfDefiningSet hn hα (sp.isTwoCosetUnion_S₂.union sp.isTwoCosetUnion_X),
    Finset.card_union_of_disjoint sp.disjoint_X_S₂.symm, ← sp.card_S₁_eq_card_S₂]
  have hsum := sp.card_X_add_two_mul_card_S₁; omega

/-- **Theorem 2.3 (3)**: `C₁ + C₂ = ⊤` (`𝔽₂^n`). -/
theorem sup_oddLikeDuadicCodes {n : ℕ} [NeZero n] (hn : Odd n) (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) :
    oddLikeDuadicCode₁ sp α ⊔ oddLikeDuadicCode₂ sp α = ⊤ := by
  rw [oddLikeDuadicCode₁_def, oddLikeDuadicCode₂_def,
    ← cyclicCodeOfDefiningSet_inter hn hα sp.isTwoCosetUnion_S₁ sp.isTwoCosetUnion_S₂,
    Finset.disjoint_iff_inter_eq_empty.mp sp.disjoint_S₁_S₂, cyclicCodeOfDefiningSet_empty]

/-- **Theorem 2.3 (3)**: `D₁ ⊓ D₂ = ⊥` (`{0}`). -/
theorem inf_evenLikeDuadicCodes {n : ℕ} [NeZero n] (hn : Odd n) (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) :
    evenLikeDuadicCode₁ sp α ⊓ evenLikeDuadicCode₂ sp α = ⊥ := by
  have hunion : (sp.S₁ ∪ sp.X) ∪ (sp.S₂ ∪ sp.X) = Finset.univ := by
    calc (sp.S₁ ∪ sp.X) ∪ (sp.S₂ ∪ sp.X)
      _ = sp.X ∪ sp.S₁ ∪ sp.S₂ := by ext x; simp only [Finset.mem_union]; tauto
      _ = Finset.univ := sp.union_eq_univ
  rw [evenLikeDuadicCode₁_def, evenLikeDuadicCode₂_def, ← cyclicCodeOfDefiningSet_union,
    hunion, cyclicCodeOfDefiningSet_univ hn hα]

private lemma mem_X_or_S₁_or_S₂ {n : ℕ} [NeZero n] (sp : TwoSplitting n) (z : ZMod n) :
    z ∈ sp.X ∨ z ∈ sp.S₁ ∨ z ∈ sp.S₂ := by
  have hmem : z ∈ sp.X ∪ sp.S₁ ∪ sp.S₂ := by rw [sp.union_eq_univ]; exact Finset.mem_univ _
  simp only [Finset.mem_union] at hmem; tauto

private lemma sdiff_neg_union_S₁_X {n : ℕ} [NeZero n] (sp : TwoSplitting n) :
    Finset.univ \ (sp.S₁ ∪ sp.X).image (-·) = sp.S₂.image (-·) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_union]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · rcases mem_X_or_S₁_or_S₂ sp (-x) with hX | hS₁ | hS₂
    · exact absurd ⟨-x, Or.inr hX, neg_neg x⟩ hx
    · exact absurd ⟨-x, Or.inl hS₁, neg_neg x⟩ hx
    · exact ⟨-x, hS₂, neg_neg x⟩
  · rintro ⟨s₂, hs₂, rfl⟩ ⟨y, hyS₁ | hyX, hyx⟩
    · exact Finset.disjoint_left.mp sp.disjoint_S₁_S₂ (neg_injective hyx ▸ hyS₁) hs₂
    · exact Finset.disjoint_left.mp sp.disjoint_X_S₂ (neg_injective hyx ▸ hyX) hs₂

private lemma sdiff_neg_union_S₂_X {n : ℕ} [NeZero n] (sp : TwoSplitting n) :
    Finset.univ \ (sp.S₂ ∪ sp.X).image (-·) = sp.S₁.image (-·) := by
  simpa [TwoSplitting.swap] using sdiff_neg_union_S₁_X sp.swap

/-- **Theorem 2.3 (4)**: `Submodule.euclideanDual D₁` has defining set `-S₂`. -/
theorem euclideanDual_evenLikeDuadicCode₁ {n : ℕ} [NeZero n] (hn : Odd n) (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) :
    Submodule.euclideanDual (evenLikeDuadicCode₁ sp α) =
      cyclicCodeOfDefiningSet α (sp.S₂.image (-·)) := by
  rw [evenLikeDuadicCode₁_def,
    euclideanDual_cyclicCodeOfDefiningSet hn hα (sp.isTwoCosetUnion_S₁.union sp.isTwoCosetUnion_X),
    sdiff_neg_union_S₁_X]

/-- **Theorem 2.3 (4)**: `Submodule.euclideanDual D₂` has defining set `-S₁`. -/
theorem euclideanDual_evenLikeDuadicCode₂ {n : ℕ} [NeZero n] (hn : Odd n) (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) :
    Submodule.euclideanDual (evenLikeDuadicCode₂ sp α) =
      cyclicCodeOfDefiningSet α (sp.S₁.image (-·)) := by
  rw [evenLikeDuadicCode₂_def,
    euclideanDual_cyclicCodeOfDefiningSet hn hα (sp.isTwoCosetUnion_S₂.union sp.isTwoCosetUnion_X),
    sdiff_neg_union_S₂_X]

/-- Equivalence between `-S₁ = S₂` and `-S₂ = S₁`. -/
theorem neg_S₁_eq_S₂_iff {n : ℕ} [NeZero n] (sp : TwoSplitting n) :
    sp.S₁.image (-·) = sp.S₂ ↔ sp.S₂.image (-·) = sp.S₁ := by
  have hinv : ∀ A : Finset (ZMod n), (A.image (-·)).image (-·) = A := fun A ↦ by
    ext x; simp only [Finset.mem_image]
    exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; simpa using ha,
      fun hx ↦ ⟨-x, ⟨x, hx, rfl⟩, neg_neg x⟩⟩
  exact ⟨fun h ↦ by rw [← h, hinv], fun h ↦ by rw [← h, hinv]⟩

/-- Equivalence between `-S₁ = S₁` and `-S₂ = S₂` in any $2$-splitting. -/
theorem neg_S₁_eq_S₁_iff {n : ℕ} [NeZero n] (sp : TwoSplitting n) :
    sp.S₁.image (-·) = sp.S₁ ↔ sp.S₂.image (-·) = sp.S₂ := by
  have hcomm : ∀ A : Finset (ZMod n),
      (A.image ((sp.b : ZMod n) * ·)).image (-·) =
        (A.image (-·)).image ((sp.b : ZMod n) * ·) := fun A ↦ by
    ext y; simp only [Finset.mem_image]
    exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨-a, ⟨a, ha, rfl⟩, by ring⟩,
      by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨(sp.b : ZMod n) * a, ⟨a, ha, rfl⟩, by ring⟩⟩
  exact ⟨fun h₁ ↦ by rw [← sp.image_S₁, hcomm, h₁, sp.image_S₁],
    fun h₂ ↦ by rw [← sp.image_S₂, hcomm, h₂, sp.image_S₂]⟩

private lemma cyclicCodeOfDefiningSet_eq_iff {n : ℕ} (hn : Odd n) {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) {A B : Finset (ZMod n)}
    (hA : IsTwoCosetUnion n A) (hB : IsTwoCosetUnion n B) :
    cyclicCodeOfDefiningSet α A = cyclicCodeOfDefiningSet α B ↔ A = B :=
  ⟨fun h ↦ Finset.Subset.antisymm
      ((cyclicCodeOfDefiningSet_subset_iff hn hα hA hB).mpr (le_of_eq h.symm))
      ((cyclicCodeOfDefiningSet_subset_iff hn hα hB hA).mpr (le_of_eq h)),
    fun h ↦ by rw [h]⟩

/-- **Theorem 2.3 (4), first equivalence**: `μ_{-1}(S₁) = S₂` iff `D₁^⊥ = C₁` and `D₂^⊥ = C₂`. -/
theorem neg_S₁_eq_S₂_iff_euclideanDual_eq {n : ℕ} [NeZero n] (hn : Odd n) (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) :
    sp.S₁.image (-·) = sp.S₂ ↔
      Submodule.euclideanDual (evenLikeDuadicCode₁ sp α) = oddLikeDuadicCode₁ sp α ∧
      Submodule.euclideanDual (evenLikeDuadicCode₂ sp α) = oddLikeDuadicCode₂ sp α := by
  rw [euclideanDual_evenLikeDuadicCode₁ hn sp hα, euclideanDual_evenLikeDuadicCode₂ hn sp hα,
    oddLikeDuadicCode₁_def, oddLikeDuadicCode₂_def,
    cyclicCodeOfDefiningSet_eq_iff hn hα (sp.isTwoCosetUnion_S₂.neg hn) sp.isTwoCosetUnion_S₁,
    cyclicCodeOfDefiningSet_eq_iff hn hα (sp.isTwoCosetUnion_S₁.neg hn) sp.isTwoCosetUnion_S₂,
    neg_S₁_eq_S₂_iff]
  exact ⟨fun h ↦ ⟨h, h⟩, fun h ↦ h.1⟩

/-- **Theorem 2.3 (4), second equivalence**: `μ_{-1}(S₁) = S₁` iff `D₁^⊥ = C₂` and `D₂^⊥ = C₁`. -/
theorem neg_S₁_eq_S₁_iff_euclideanDual_eq {n : ℕ} [NeZero n] (hn : Odd n) (sp : TwoSplitting n)
    {E : Type*} [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) :
    sp.S₁.image (-·) = sp.S₁ ↔
      Submodule.euclideanDual (evenLikeDuadicCode₁ sp α) = oddLikeDuadicCode₂ sp α ∧
      Submodule.euclideanDual (evenLikeDuadicCode₂ sp α) = oddLikeDuadicCode₁ sp α := by
  rw [euclideanDual_evenLikeDuadicCode₁ hn sp hα, euclideanDual_evenLikeDuadicCode₂ hn sp hα,
    oddLikeDuadicCode₂_def, oddLikeDuadicCode₁_def,
    cyclicCodeOfDefiningSet_eq_iff hn hα (sp.isTwoCosetUnion_S₂.neg hn) sp.isTwoCosetUnion_S₂,
    cyclicCodeOfDefiningSet_eq_iff hn hα (sp.isTwoCosetUnion_S₁.neg hn) sp.isTwoCosetUnion_S₁,
    neg_S₁_eq_S₁_iff]
  exact ⟨fun h ↦ ⟨h, h⟩, fun h ↦ h.1⟩

private lemma union_S₁_S₂_eq_compl_X {n : ℕ} [NeZero n] (sp : TwoSplitting n) :
    sp.S₁ ∪ sp.S₂ = Finset.univ \ sp.X := by
  ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
  refine ⟨?_, fun hxX ↦ ?_⟩
  · rintro (hx₁ | hx₂) hxX
    · exact Finset.disjoint_left.mp sp.disjoint_X_S₁ hxX hx₁
    · exact Finset.disjoint_left.mp sp.disjoint_X_S₂ hxX hx₂
  · rcases mem_X_or_S₁_or_S₂ sp x with hX | h1 | h2
    · exact absurd hX hxX
    · exact Or.inl h1
    · exact Or.inr h2

/-- **Theorem 2.3 (4), third part**: `(D₁ + D₂)^⊥` and `C₁ ∩ C₂` are permutation equivalent. -/
theorem isPermutationEquivalent_euclideanDual_sup_evenLike_inf_oddLike {n : ℕ} [NeZero n]
    (hn : Odd n) (sp : TwoSplitting n) {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {α : E} (hα : IsPrimitiveRoot α n) :
    TauCeti.IsPermutationEquivalent
      (Submodule.euclideanDual (evenLikeDuadicCode₁ sp α ⊔ evenLikeDuadicCode₂ sp α))
      (oddLikeDuadicCode₁ sp α ⊓ oddLikeDuadicCode₂ sp α) := by
  have hinter : (sp.S₁ ∪ sp.X) ∩ (sp.S₂ ∪ sp.X) = sp.X := by
    ext x; simp only [Finset.mem_inter, Finset.mem_union]
    refine ⟨?_, fun hx ↦ ⟨Or.inr hx, Or.inr hx⟩⟩
    rintro ⟨hx₁ | hxX, hx₂ | hxX'⟩
    · exact absurd hx₂ (Finset.disjoint_left.mp sp.disjoint_S₁_S₂ hx₁)
    · exact hxX'
    · exact hxX
    · exact hxX
  have hsup : evenLikeDuadicCode₁ sp α ⊔ evenLikeDuadicCode₂ sp α =
      cyclicCodeOfDefiningSet α sp.X := by
    rw [evenLikeDuadicCode₁_def, evenLikeDuadicCode₂_def,
      ← cyclicCodeOfDefiningSet_inter hn hα (sp.isTwoCosetUnion_S₁.union sp.isTwoCosetUnion_X)
        (sp.isTwoCosetUnion_S₂.union sp.isTwoCosetUnion_X), hinter]
  have hinf : oddLikeDuadicCode₁ sp α ⊓ oddLikeDuadicCode₂ sp α =
      cyclicCodeOfDefiningSet α (Finset.univ \ sp.X) := by
    rw [oddLikeDuadicCode₁_def, oddLikeDuadicCode₂_def, ← cyclicCodeOfDefiningSet_union,
      union_S₁_S₂_eq_compl_X]
  have hneg_compl : (Finset.univ \ sp.X).image (-·) = Finset.univ \ sp.X.image (-·) := by
    ext x; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨s, hsX, rfl⟩ ⟨t, htX, hts⟩; exact hsX (neg_injective hts ▸ htX),
      fun hx ↦ ⟨-x, fun hnegX ↦ hx ⟨-x, hnegX, neg_neg x⟩, neg_neg x⟩⟩
  rw [hsup, euclideanDual_cyclicCodeOfDefiningSet hn hα sp.isTwoCosetUnion_X, hinf, ← hneg_compl]
  exact (isPermutationEquivalent_cyclicCodeOfDefiningSet_neg hn hα (Finset.univ \ sp.X)).symm

/-- **Theorem 2.3 (5), defining set of `C₁ ∩ C₂`**: `C₁ ⊓ C₂ = cyclicCodeOfDefiningSet α (univ \
X)`.
-/
theorem inf_oddLikeDuadicCodes_eq_cyclicCodeOfDefiningSet_compl_X {n : ℕ} [NeZero n]
    (sp : TwoSplitting n) {E : Type*} [Field E] [Algebra (ZMod 2) E] (α : E) :
    oddLikeDuadicCode₁ sp α ⊓ oddLikeDuadicCode₂ sp α =
      cyclicCodeOfDefiningSet α (Finset.univ \ sp.X) := by
  rw [oddLikeDuadicCode₁_def, oddLikeDuadicCode₂_def, ← cyclicCodeOfDefiningSet_union,
    union_S₁_S₂_eq_compl_X]

private lemma aeval_pow_two_pow_zmod_two {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (p : (ZMod 2)[X]) (x : E) (k : ℕ) :
    Polynomial.aeval (x ^ (2 ^ k)) p = (Polynomial.aeval x p) ^ (2 ^ k) := by
  have htwo : (2 : E) = 0 := by
    have h : algebraMap (ZMod 2) E (2 : ZMod 2) = algebraMap (ZMod 2) E 0 :=
      congrArg (algebraMap (ZMod 2) E) (by decide)
    simpa only [map_ofNat, map_zero] using h
  have hsq : ∀ a b : E, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b ↦ by linear_combination htwo * a * b
  have hstep : ∀ y : E, Polynomial.aeval (y ^ 2) p = (Polynomial.aeval y p) ^ 2 := fun y ↦ by
    refine Polynomial.induction_on' p (fun q r ihq ihr ↦ ?_) (fun m c ↦ ?_)
    · rw [map_add, map_add, hsq, ihq, ihr]
    · simp only [Polynomial.aeval_monomial, mul_pow, ← pow_mul, mul_comm m 2]
      have hc : c ^ 2 = c := by fin_cases c <;> rfl
      rw [← map_pow, hc]
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, hstep, ih, ← pow_mul, ← pow_succ]

private lemma multiplierLinearEquiv_eq_cyclicSubstWord {n : ℕ} [NeZero n] {b : ℕ}
    (hnb : Nat.Coprime n b) (c : Fin n → ZMod 2) :
    multiplierLinearEquiv n hnb c = TauCeti.cyclicSubstWord n b c := by
  ext j; obtain ⟨i, rfl⟩ := Equiv.surjective (multiplierPerm n hnb) j
  have hperm : multiplierPerm n hnb i = ⟨(b * (i : ℕ)) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := by
    ext; change ((b : ZMod n) * (i : ZMod n)).val = (b * (i : ℕ)) % n
    rw [← Nat.cast_mul, ZMod.val_natCast]
  rw [multiplierLinearEquiv_apply, Equiv.symm_apply_apply, hperm,
    TauCeti.cyclicSubstWord_apply_mul_mod hnb.symm c i]

private lemma polyToCodeword_mul_modByMonic_eq {n : ℕ} [NeZero n] (p q : (ZMod 2)[X]) :
    TauCeti.polyToCodeword n ((p * (q %ₘ (Polynomial.X ^ n - 1))) %ₘ (Polynomial.X ^ n - 1)) =
      TauCeti.polyToCodeword n ((p * q) %ₘ (Polynomial.X ^ n - 1)) := by
  have hmon : (Polynomial.X ^ n - 1 : (ZMod 2)[X]).Monic := by
    simpa only [Polynomial.C_1] using Polynomial.monic_X_pow_sub_C (1 : ZMod 2) (NeZero.ne n)
  congr 1; symm; refine Polynomial.modByMonic_eq_of_dvd_sub hmon ?_
  have hdvd : (Polynomial.X ^ n - 1 : (ZMod 2)[X]) ∣ q - q %ₘ (Polynomial.X ^ n - 1) := by
    simpa only [neg_sub] using dvd_neg.mpr (Polynomial.dvd_modByMonic_sub q _)
  have hsub : p * q - p * (q %ₘ (Polynomial.X ^ n - 1)) =
      p * (q - q %ₘ (Polynomial.X ^ n - 1)) := by ring
  rw [hsub]; exact dvd_mul_of_dvd_right hdvd p

private lemma aeval_codewordToPoly_mul_comp_modByMonic {n : ℕ} [NeZero n] {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n) (b : ℕ)
    (c : Fin n → ZMod 2) (t : ZMod n) :
    Polynomial.aeval (α ^ t.val) (TauCeti.codewordToPoly (TauCeti.polyToCodeword n
      ((TauCeti.codewordToPoly c * (TauCeti.codewordToPoly c).comp (Polynomial.X ^ b)) %ₘ
        (Polynomial.X ^ n - 1)))) =
      Polynomial.aeval (α ^ t.val) (TauCeti.codewordToPoly c) *
        Polynomial.aeval (α ^ ((b : ZMod n) * t).val) (TauCeti.codewordToPoly c) := by
  rw [TauCeti.codewordToPoly_polyToCodeword_mul_comp_modByMonic]
  obtain ⟨q, hq⟩ := TauCeti.X_pow_sub_one_dvd_mul_comp_sub_modByMonic (m := b) c
  have hev := congrArg (Polynomial.aeval (α ^ t.val)) hq
  have hroot : Polynomial.aeval (α ^ t.val) (Polynomial.X ^ n - 1 : (ZMod 2)[X]) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_one]
    rw [← pow_mul, mul_comm t.val n, pow_mul, hα.pow_eq_one, one_pow, sub_self]
  rw [map_sub, map_mul, Polynomial.aeval_comp, map_pow, Polynomial.aeval_X,
    map_mul, hroot, zero_mul, sub_eq_zero] at hev
  have hpow_b : (α ^ t.val) ^ b = α ^ ((b : ZMod n) * t).val := by
    have hmod : (t.val * b) % n = (((b : ZMod n) * t).val) % n := by
      rw [← ZMod.val_natCast, Nat.mod_eq_of_lt (((b : ZMod n) * t).val_lt)]
      congr 1; push_cast; rw [ZMod.natCast_zmod_val]; ring
    rw [← pow_mul, ← Nat.mod_add_div (t.val * b) n, ← Nat.mod_add_div (((b : ZMod n) * t).val) n,
      pow_add, pow_mul, hα.pow_eq_one, one_pow, mul_one,
      pow_add, pow_mul, hα.pow_eq_one, one_pow, mul_one, hmod]
  rw [← hev, hpow_b]

/-- **Theorem 2.3 (5) for `C₁`**: `d(C₁ ∩ C₂) ≤ d_o(C₁)^2`. -/
theorem hammingMinDist_inf_le_sq_minOddLikeWeight_one {n : ℕ} [NeZero n] (hn : Odd n)
    (sp : TwoSplitting n) {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {α : E} (hα : IsPrimitiveRoot α n) :
    Set.hammingMinDist ((oddLikeDuadicCode₁ sp α ⊓ oddLikeDuadicCode₂ sp α :
      TauCeti.LinearCode (ZMod 2) (Fin n)) : Set (Fin n → ZMod 2)) ≤
      (minOddLikeWeightWrt α sp.X (oddLikeDuadicCode₁ sp α)) ^ 2 := by
  obtain ⟨c, hcC₁, hc_odd, hnorm_c⟩ :=
    exists_not_isEvenLikeWrt_hammingNorm_eq_minOddLikeWeightWrt
      (isOddLikeCodeWrt_oddLikeDuadicCode₁ hn sp hα)
  have hcC₁_mem : ∀ s ∈ sp.S₁, Polynomial.aeval (α ^ s.val) (TauCeti.codewordToPoly c) = 0 := by
    rw [oddLikeDuadicCode₁_def, mem_cyclicCodeOfDefiningSet] at hcC₁; exact hcC₁
  let c' : Fin n → ZMod 2 := multiplierLinearEquiv n sp.coprime_b c
  let w : Fin n → ZMod 2 := TauCeti.polyToCodeword n
    ((TauCeti.codewordToPoly c * TauCeti.codewordToPoly c') %ₘ (Polynomial.X ^ n - 1))
  have hw_eq : w = TauCeti.polyToCodeword n ((TauCeti.codewordToPoly c *
      (TauCeti.codewordToPoly c).comp (Polynomial.X ^ sp.b)) %ₘ (Polynomial.X ^ n - 1)) := by
    dsimp only [w, c']
    rw [multiplierLinearEquiv_eq_cyclicSubstWord, TauCeti.codewordToPoly_cyclicSubstWord,
      polyToCodeword_mul_modByMonic_eq]
  have hw_mem : w ∈ oddLikeDuadicCode₁ sp α ⊓ oddLikeDuadicCode₂ sp α := by
    rw [hw_eq, oddLikeDuadicCode₁_def, oddLikeDuadicCode₂_def, ← cyclicCodeOfDefiningSet_union,
      mem_cyclicCodeOfDefiningSet]
    intro t ht; rw [aeval_codewordToPoly_mul_comp_modByMonic hα sp.b c t]
    rcases Finset.mem_union.mp ht with ht₁ | ht₂
    · rw [hcC₁_mem t ht₁, zero_mul]
    · have hbt : (sp.b : ZMod n) * t ∈ sp.S₁ := by
        rw [← sp.image_S₂]; exact Finset.mem_image_of_mem _ ht₂
      rw [hcC₁_mem _ hbt, mul_zero]
  have hw_ne : w ≠ 0 := by
    intro hw0; rw [isEvenLikeWrt_def] at hc_odd; push Not at hc_odd
    obtain ⟨s, hsX, hs_ne⟩ := hc_odd
    obtain ⟨k, hk⟩ := ZMod.mem_cyclotomicCoset.mp (sp.mul_mem_cyclotomicCoset_of_mem_X hsX)
    have hpow : α ^ ((sp.b : ZMod n) * s).val = (α ^ s.val) ^ (2 ^ k) := by
      have h2k : (((2 : ℕ) : ZMod n) ^ k).val = (2 ^ k) % n := by
        rw [← Nat.cast_pow, ZMod.val_natCast]
      have hval : ((sp.b : ZMod n) * s).val = (s.val * 2 ^ k) % n := by
        rw [hk, ZMod.val_mul, h2k, Nat.mul_mod_mod]
      calc α ^ ((sp.b : ZMod n) * s).val
        _ = α ^ ((s.val * 2 ^ k) % n) := by rw [hval]
        _ = α ^ ((s.val * 2 ^ k) % n) * (α ^ n) ^ (s.val * 2 ^ k / n) := by
            rw [hα.pow_eq_one, one_pow, mul_one]
        _ = α ^ (s.val * 2 ^ k) := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]
        _ = (α ^ s.val) ^ (2 ^ k) := pow_mul _ _ _
    have haev := aeval_codewordToPoly_mul_comp_modByMonic hα sp.b c s
    rw [← hw_eq, hw0, map_zero, map_zero, hpow, aeval_pow_two_pow_zmod_two] at haev
    exact mul_ne_zero hs_ne (pow_ne_zero (2 ^ k) hs_ne) haev.symm
  have hdist : Set.hammingMinDist ((oddLikeDuadicCode₁ sp α ⊓ oddLikeDuadicCode₂ sp α :
      TauCeti.LinearCode (ZMod 2) (Fin n)) : Set (Fin n → ZMod 2)) ≤ hammingNorm w := by
    rw [← hammingDist_zero_right]; exact Set.hammingMinDist_le hw_mem (Submodule.zero_mem _) hw_ne
  rw [hw_eq] at hdist
  exact hdist.trans ((TauCeti.hammingNorm_polyToCodeword_mul_comp_modByMonic_le c).trans
    (by rw [hnorm_c]))

/-- **Theorem 2.3 (5) for `C₂`**: `d(C₁ ∩ C₂) ≤ d_o(C₂)^2`. -/
theorem hammingMinDist_inf_le_sq_minOddLikeWeight_two {n : ℕ} [NeZero n] (hn : Odd n)
    (sp : TwoSplitting n) {E : Type*} [Field E] [Algebra (ZMod 2) E]
    {α : E} (hα : IsPrimitiveRoot α n) :
    Set.hammingMinDist ((oddLikeDuadicCode₁ sp α ⊓ oddLikeDuadicCode₂ sp α :
      TauCeti.LinearCode (ZMod 2) (Fin n)) : Set (Fin n → ZMod 2)) ≤
      (minOddLikeWeightWrt α sp.X (oddLikeDuadicCode₂ sp α)) ^ 2 := by
  have h1 : oddLikeDuadicCode₁ sp.swap α = oddLikeDuadicCode₂ sp α := by ext c; rfl
  have h2 : oddLikeDuadicCode₂ sp.swap α = oddLikeDuadicCode₁ sp α := by ext c; rfl
  have hX : sp.swap.X = sp.X := rfl
  have hswap : oddLikeDuadicCode₁ sp.swap α ⊓ oddLikeDuadicCode₂ sp.swap α =
      oddLikeDuadicCode₁ sp α ⊓ oddLikeDuadicCode₂ sp α := by rw [h1, h2, inf_comm]
  have h := hammingMinDist_inf_le_sq_minOddLikeWeight_one hn sp.swap hα
  rwa [hswap, h1, hX] at h

end Papers.arxiv_2407_07753
