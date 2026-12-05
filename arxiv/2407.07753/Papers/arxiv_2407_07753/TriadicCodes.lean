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
public import Papers.arxiv_2407_07753.QuantumCSS

/-!
# Quantum CSS Triadic Codes

This module formalizes Section 5 (`\label{S:Triadic}`) of *Quantum CSS Duadic and Triadic Codes:
New Insights and Properties* (`arXiv:2407.07753v1`), covering:

1. **3-splittings of $\mathbb{Z}/n\mathbb{Z}$ (`IsThreeSplitting`)**: partition into four unions of
   $2$-cyclotomic cosets $(X_\infty, X_0, X_1, X_2)$ where a multiplier $\mu_b$ cycles
   $X_0 \mapsto X_1 \mapsto X_2 \mapsto X_0$ and fixes every $2$-cyclotomic coset in $X_\infty$,
   together with $0 \in X_\infty$, $|X_0| = |X_1| = |X_2|$, $b^2 \not\equiv 1 \pmod n$,
   $\mu_{-1}(X_\infty) = X_\infty$, and closure under negation.
2. **Triadic codes (Definition 4)**: odd-like codes $C_1$ with defining set $X_i$ and even-like
   codes $C_2 \subset C_1$ with defining set $X_\infty \cup X_i \cup X_j$ ($i \ne j$).
3. **Properties of triadic codes (Proposition 2, `\label{P:Triadic properties}`)**: permutation
   equivalence under $\mu_b$, exact dimensions $\dim(C_1) = (2n + |X_\infty|)/3$ and
   $\dim(C_2) = (n - |X_\infty|)/3$, and dual triadic structure
   $(D_1, D_2) = (C_2^\perp, C_1^\perp)$ with $d(C_1 \setminus C_2) = d(D_1 \setminus D_2)$.
4. **Quantum CSS triadic codes (Theorem 5.1)**: construction of
   $[\![n, (n + 2|X_\infty|)/3, d(C_1 \setminus C_2)]\!]_2$ binary quantum stabilizer codes of rate
   $\ge 1/3$, and equality $d(C_1 \setminus C_2) = d(C_1)$ when $d(C_1)$ is odd.
5. **Concrete examples**: the $n = 43$ 3-splitting via $\mu_3$ (together with nonexistence of any
   2-splitting modulo $43$) and the $n = 31$ 3-splitting via $\mu_5$ yielding a
   $[\![31, 11, 5]\!]_2$ quantum triadic code.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_07753

open Finset Polynomial TauCeti

/-! ### 1. 3-Splittings of $\mathbb{Z}/n\mathbb{Z}$ (`\label{S:Triadic}`) -/

/-- A tuple `(XInf, X₀, X₁, X₂)` of subsets of `ZMod n` is a **3-splitting** given by the
multiplier `μ_b` (`\label{S:Triadic}`) if each piece is a union of $2$-cyclotomic cosets,
the four pieces partition `ZMod n` with `X₀, X₁, X₂` nonempty, `Nat.Coprime n b`, `μ_b` cycles
`X₀ ↦ X₁ ↦ X₂ ↦ X₀`, and `μ_b` fixes every $2$-cyclotomic coset contained in `XInf`. -/
structure IsThreeSplitting (n b : ℕ) (XInf X₀ X₁ X₂ : Finset (ZMod n)) : Prop where
  isTwoCosetUnion_XInf : IsTwoCosetUnion n XInf
  isTwoCosetUnion_X₀ : IsTwoCosetUnion n X₀
  isTwoCosetUnion_X₁ : IsTwoCosetUnion n X₁
  isTwoCosetUnion_X₂ : IsTwoCosetUnion n X₂
  covers : ∀ x : ZMod n, x ∈ XInf ∪ X₀ ∪ X₁ ∪ X₂
  disjoint_XInf_X₀ : Disjoint XInf X₀
  disjoint_XInf_X₁ : Disjoint XInf X₁
  disjoint_XInf_X₂ : Disjoint XInf X₂
  disjoint_X₀_X₁ : Disjoint X₀ X₁
  disjoint_X₀_X₂ : Disjoint X₀ X₂
  disjoint_X₁_X₂ : Disjoint X₁ X₂
  nonempty_X₀ : X₀.Nonempty
  nonempty_X₁ : X₁.Nonempty
  nonempty_X₂ : X₂.Nonempty
  coprime : Nat.Coprime n b
  image_X₀ : X₀.image ((b : ZMod n) * ·) = X₁
  image_X₁ : X₁.image ((b : ZMod n) * ·) = X₂
  image_X₂ : X₂.image ((b : ZMod n) * ·) = X₀
  fixes_XInf : ∀ s ∈ XInf,
    (ZMod.cyclotomicCoset n 2 s).image ((b : ZMod n) * ·) = ZMod.cyclotomicCoset n 2 s

namespace IsThreeSplitting

/-- In any 3-splitting given by `μ_b`, the multiplier cannot be an involution: `b ^ 2 ≠ 1` in
`ZMod n` (line 580). -/
theorem multiplier_sq_ne_one {n b : ℕ} {XInf X₀ X₁ X₂ : Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf X₀ X₁ X₂) :
    (b : ZMod n) ^ 2 ≠ 1 := by
  intro hsq
  obtain ⟨x, hx₀⟩ := h.nonempty_X₀
  have hx₁ : (b : ZMod n) * x ∈ X₁ := by
    rw [← h.image_X₀]; exact Finset.mem_image_of_mem _ hx₀
  have hx₂ : (b : ZMod n) * ((b : ZMod n) * x) ∈ X₂ := by
    rw [← h.image_X₁]; exact Finset.mem_image_of_mem _ hx₁
  have hx_eq : (b : ZMod n) * ((b : ZMod n) * x) = x := by
    rw [← mul_assoc, ← sq, hsq, one_mul]
  rw [hx_eq] at hx₂
  exact Finset.disjoint_left.mp h.disjoint_X₀_X₂ hx₀ hx₂

/-- Any modulus `n` admitting a 3-splitting is strictly positive. -/
theorem pos {n b : ℕ} {XInf X₀ X₁ X₂ : Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf X₀ X₁ X₂) :
    0 < n := by
  cases n with
  | zero =>
    have hb1 : b = 1 := (Nat.coprime_zero_left b).mp h.coprime
    have hsq : (b : ZMod 0) ^ 2 = 1 := by subst hb1; rfl
    exact absurd hsq h.multiplier_sq_ne_one
  | succ m => exact Nat.succ_pos m

/-- Any 3-splitting multiplier `b` satisfies `b ^ 2 % n ≠ 1`. -/
theorem b_sq_mod_ne_one {n b : ℕ} {XInf X₀ X₁ X₂ : Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf X₀ X₁ X₂) :
    b ^ 2 % n ≠ 1 := by
  have : NeZero n := ⟨h.pos.ne'⟩
  intro hmod
  apply h.multiplier_sq_ne_one
  have hcast : (((b ^ 2 % n : ℕ) : ZMod n)) = ((1 : ℕ) : ZMod n) := congrArg Nat.cast hmod
  rwa [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one] at hcast

/-- The four pieces of a 3-splitting cover `Finset.univ : Finset (ZMod n)`. -/
theorem union_eq_univ {n b : ℕ} [NeZero n] {XInf X₀ X₁ X₂ : Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf X₀ X₁ X₂) :
    XInf ∪ X₀ ∪ X₁ ∪ X₂ = Finset.univ :=
  Finset.eq_univ_of_forall h.covers

/-- `0` always belongs to `XInf` in any 3-splitting. -/
theorem zero_mem_XInf {n b : ℕ} {XInf X₀ X₁ X₂ : Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf X₀ X₁ X₂) :
    (0 : ZMod n) ∈ XInf := by
  have hcov := h.covers 0
  simp only [Finset.mem_union] at hcov
  rcases hcov with ((h0 | h0) | h0) | h0
  · exact h0
  · exfalso
    have h0' : (0 : ZMod n) ∈ X₁ := by
      rw [← h.image_X₀]
      exact Finset.mem_image.mpr ⟨0, h0, mul_zero _⟩
    exact Finset.disjoint_left.mp h.disjoint_X₀_X₁ h0 h0'
  · exfalso
    have h0' : (0 : ZMod n) ∈ X₂ := by
      rw [← h.image_X₁]
      exact Finset.mem_image.mpr ⟨0, h0, mul_zero _⟩
    exact Finset.disjoint_left.mp h.disjoint_X₁_X₂ h0 h0'
  · exfalso
    have h0' : (0 : ZMod n) ∈ X₀ := by
      rw [← h.image_X₂]
      exact Finset.mem_image.mpr ⟨0, h0, mul_zero _⟩
    exact Finset.disjoint_left.mp h.disjoint_X₀_X₂ h0' h0

private lemma mul_left_injective {n b : ℕ} {XInf X₀ X₁ X₂ : Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf X₀ X₁ X₂) :
    Function.Injective (fun x : ZMod n ↦ (b : ZMod n) * x) := by
  have : NeZero n := ⟨h.pos.ne'⟩
  have hu : IsUnit (b : ZMod n) := (ZMod.isUnit_iff_coprime b n).mpr h.coprime.symm
  exact hu.mul_right_injective

/-- In any 3-splitting, `#X₀ = #X₁`. -/
theorem card_X₀_eq_card_X₁ {n b : ℕ} {XInf X₀ X₁ X₂ : Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf X₀ X₁ X₂) :
    #X₀ = #X₁ := by
  rw [← h.image_X₀, Finset.card_image_of_injective _ h.mul_left_injective]

/-- In any 3-splitting, `#X₁ = #X₂`. -/
theorem card_X₁_eq_card_X₂ {n b : ℕ} {XInf X₀ X₁ X₂ : Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf X₀ X₁ X₂) :
    #X₁ = #X₂ := by
  rw [← h.image_X₁, Finset.card_image_of_injective _ h.mul_left_injective]

/-- Partition cardinality identity `#XInf + 3 * #X₀ = n`. -/
theorem card_partition {n b : ℕ} [NeZero n] {XInf X₀ X₁ X₂ : Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf X₀ X₁ X₂) :
    #XInf + 3 * #X₀ = n := by
  have h12 : Disjoint (XInf ∪ X₀) X₁ :=
    Finset.disjoint_union_left.mpr ⟨h.disjoint_XInf_X₁, h.disjoint_X₀_X₁⟩
  have h123 : Disjoint (XInf ∪ X₀ ∪ X₁) X₂ :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨h.disjoint_XInf_X₂, h.disjoint_X₀_X₂⟩, h.disjoint_X₁_X₂⟩
  have huniv := congrArg Finset.card h.union_eq_univ
  rw [Finset.card_union_of_disjoint h123, Finset.card_union_of_disjoint h12,
    Finset.card_union_of_disjoint h.disjoint_XInf_X₀, Finset.card_univ, ZMod.card,
    ← h.card_X₁_eq_card_X₂, ← h.card_X₀_eq_card_X₁] at huniv
  omega

/-- `μ_b` fixes `XInf` setwise: `XInf.image (b * ·) = XInf`. -/
theorem image_XInf {n b : ℕ} {XInf X₀ X₁ X₂ : Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf X₀ X₁ X₂) :
    XInf.image ((b : ZMod n) * ·) = XInf := by
  have : NeZero n := ⟨h.pos.ne'⟩
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_)
    (by rw [Finset.card_image_of_injective _ h.mul_left_injective])
  rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
  have hmem : (b : ZMod n) * s ∈ (ZMod.cyclotomicCoset n 2 s).image ((b : ZMod n) * ·) :=
    Finset.mem_image_of_mem _ (ZMod.self_mem_cyclotomicCoset n 2 s)
  rw [h.fixes_XInf s hs] at hmem
  exact (isTwoCosetUnion_def n XInf).mp h.isTwoCosetUnion_XInf s hs hmem

/-- `XInf` is invariant under negation: `XInf.image (-·) = XInf`. -/
theorem neg_XInf_eq {n b : ℕ} {XInf X₀ X₁ X₂ : Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf X₀ X₁ X₂) :
    XInf.image (-·) = XInf := by
  have : NeZero n := ⟨h.pos.ne'⟩
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_)
    (by rw [Finset.card_image_of_injective _ neg_injective])
  rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
  have hfix_neg : (ZMod.cyclotomicCoset n 2 (-s)).image ((b : ZMod n) * ·) =
      ZMod.cyclotomicCoset n 2 (-s) := by
    rw [ZMod.cyclotomicCoset_neg]
    have hcomm : ((ZMod.cyclotomicCoset n 2 s).image (-·)).image ((b : ZMod n) * ·) =
        ((ZMod.cyclotomicCoset n 2 s).image ((b : ZMod n) * ·)).image (-·) := by
      ext z; simp only [Finset.mem_image]
      exact ⟨by rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨(b : ZMod n) * t, ⟨t, ht, rfl⟩, by ring⟩,
        by rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨-t, ⟨t, ht, rfl⟩, by ring⟩⟩
    rw [hcomm, h.fixes_XInf s hs]
  have hb_neg_mem : (b : ZMod n) * (-s) ∈ ZMod.cyclotomicCoset n 2 (-s) := by
    rw [← hfix_neg]
    exact Finset.mem_image_of_mem _ (ZMod.self_mem_cyclotomicCoset n 2 (-s))
  have hcov := h.covers (-s)
  simp only [Finset.mem_union] at hcov
  rcases hcov with ((hns | hns) | hns) | hns
  · exact hns
  · exfalso
    have h1 : (b : ZMod n) * (-s) ∈ X₀ :=
      (isTwoCosetUnion_def n X₀).mp h.isTwoCosetUnion_X₀ (-s) hns hb_neg_mem
    have h2 : (b : ZMod n) * (-s) ∈ X₁ := by
      rw [← h.image_X₀]; exact Finset.mem_image_of_mem _ hns
    exact Finset.disjoint_left.mp h.disjoint_X₀_X₁ h1 h2
  · exfalso
    have h1 : (b : ZMod n) * (-s) ∈ X₁ :=
      (isTwoCosetUnion_def n X₁).mp h.isTwoCosetUnion_X₁ (-s) hns hb_neg_mem
    have h2 : (b : ZMod n) * (-s) ∈ X₂ := by
      rw [← h.image_X₁]; exact Finset.mem_image_of_mem _ hns
    exact Finset.disjoint_left.mp h.disjoint_X₁_X₂ h1 h2
  · exfalso
    have h1 : (b : ZMod n) * (-s) ∈ X₂ :=
      (isTwoCosetUnion_def n X₂).mp h.isTwoCosetUnion_X₂ (-s) hns hb_neg_mem
    have h2 : (b : ZMod n) * (-s) ∈ X₀ := by
      rw [← h.image_X₂]; exact Finset.mem_image_of_mem _ hns
    exact Finset.disjoint_left.mp h.disjoint_X₀_X₂ h2 h1

private lemma isTwoCosetUnion_neg_of_pos {n : ℕ} [NeZero n] {A : Finset (ZMod n)}
    (hA : IsTwoCosetUnion n A) : IsTwoCosetUnion n (A.image (-·)) := by
  rw [isTwoCosetUnion_def] at hA ⊢
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨s, hsA, rfl⟩
  rw [ZMod.cyclotomicCoset_neg]
  exact Finset.image_subset_image (hA s hsA)

private lemma disjoint_image_neg {n : ℕ} {A B : Finset (ZMod n)} (hAB : Disjoint A B) :
    Disjoint (A.image (-·)) (B.image (-·)) := by
  rw [Finset.disjoint_left] at hAB ⊢
  rintro _ ha hb
  rcases Finset.mem_image.mp ha with ⟨a, haA, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨b, hbB, hab⟩
  exact hAB haA (neg_injective hab ▸ hbB)

private lemma image_mul_image_neg {n b : ℕ} (A : Finset (ZMod n)) :
    (A.image (-·)).image ((b : ZMod n) * ·) = (A.image ((b : ZMod n) * ·)).image (-·) := by
  ext z; simp only [Finset.mem_image]
  exact ⟨by rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨(b : ZMod n) * t, ⟨t, ht, rfl⟩, by ring⟩,
    by rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨-t, ⟨t, ht, rfl⟩, by ring⟩⟩

/-- Negating the three cyclic components of a 3-splitting yields another 3-splitting given by the
same multiplier `μ_b` (used in Proposition 2(3) for dual triadic codes). -/
theorem neg {n b : ℕ} {XInf X₀ X₁ X₂ : Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf X₀ X₁ X₂) :
    IsThreeSplitting n b XInf (X₀.image (-·)) (X₁.image (-·)) (X₂.image (-·)) := by
  have : NeZero n := ⟨h.pos.ne'⟩
  refine
    { isTwoCosetUnion_XInf := h.isTwoCosetUnion_XInf
      isTwoCosetUnion_X₀ := isTwoCosetUnion_neg_of_pos h.isTwoCosetUnion_X₀
      isTwoCosetUnion_X₁ := isTwoCosetUnion_neg_of_pos h.isTwoCosetUnion_X₁
      isTwoCosetUnion_X₂ := isTwoCosetUnion_neg_of_pos h.isTwoCosetUnion_X₂
      covers := fun x ↦ ?_
      disjoint_XInf_X₀ := h.neg_XInf_eq ▸ disjoint_image_neg h.disjoint_XInf_X₀
      disjoint_XInf_X₁ := h.neg_XInf_eq ▸ disjoint_image_neg h.disjoint_XInf_X₁
      disjoint_XInf_X₂ := h.neg_XInf_eq ▸ disjoint_image_neg h.disjoint_XInf_X₂
      disjoint_X₀_X₁ := disjoint_image_neg h.disjoint_X₀_X₁
      disjoint_X₀_X₂ := disjoint_image_neg h.disjoint_X₀_X₂
      disjoint_X₁_X₂ := disjoint_image_neg h.disjoint_X₁_X₂
      nonempty_X₀ := h.nonempty_X₀.image _
      nonempty_X₁ := h.nonempty_X₁.image _
      nonempty_X₂ := h.nonempty_X₂.image _
      coprime := h.coprime
      image_X₀ := by rw [image_mul_image_neg, h.image_X₀]
      image_X₁ := by rw [image_mul_image_neg, h.image_X₁]
      image_X₂ := by rw [image_mul_image_neg, h.image_X₂]
      fixes_XInf := h.fixes_XInf }
  have hcov := h.covers (-x)
  simp only [Finset.mem_union] at hcov ⊢
  rcases hcov with ((hx | hx) | hx) | hx
  · left; left; left
    rw [← h.neg_XInf_eq]
    exact Finset.mem_image.mpr ⟨-x, hx, neg_neg x⟩
  · left; left; right; exact Finset.mem_image.mpr ⟨-x, hx, neg_neg x⟩
  · left; right; exact Finset.mem_image.mpr ⟨-x, hx, neg_neg x⟩
  · right; exact Finset.mem_image.mpr ⟨-x, hx, neg_neg x⟩

end IsThreeSplitting

/-! ### 2. Odd-Like and Even-Like Binary Triadic Codes (Definition 4, lines 581–583) -/

/-- Package three subsets `X₀, X₁, X₂ : Finset (ZMod n)` into a `Fin 3`-indexed family. -/
@[expose] def triadicBranch {n : ℕ} (X₀ X₁ X₂ : Finset (ZMod n)) : Fin 3 → Finset (ZMod n)
  | 0 => X₀
  | 1 => X₁
  | 2 => X₂

@[simp]
theorem triadicBranch_zero {n : ℕ} (X₀ X₁ X₂ : Finset (ZMod n)) :
    triadicBranch X₀ X₁ X₂ 0 = X₀ := rfl

@[simp]
theorem triadicBranch_one {n : ℕ} (X₀ X₁ X₂ : Finset (ZMod n)) :
    triadicBranch X₀ X₁ X₂ 1 = X₁ := rfl

@[simp]
theorem triadicBranch_two {n : ℕ} (X₀ X₁ X₂ : Finset (ZMod n)) :
    triadicBranch X₀ X₁ X₂ 2 = X₂ := rfl

/-- The **odd-like binary triadic code** (Definition 4) associated to branch `i : Fin 3`, having
defining set `X i`. -/
@[expose] noncomputable def oddLikeTriadicCode {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (α : E) (X : Fin 3 → Finset (ZMod n)) (i : Fin 3) :
    TauCeti.LinearCode (ZMod 2) (Fin n) :=
  cyclicCodeOfDefiningSet α (X i)

/-- Definitional expansion of `oddLikeTriadicCode`. -/
theorem oddLikeTriadicCode_def {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (α : E) (X : Fin 3 → Finset (ZMod n)) (i : Fin 3) :
    oddLikeTriadicCode α X i = cyclicCodeOfDefiningSet α (X i) := rfl

/-- The **even-like binary triadic code** (Definition 4) associated to distinct indices `i ≠ j` in
`Fin 3`, having defining set `XInf ∪ X i ∪ X j`. -/
@[expose] noncomputable def evenLikeTriadicCode {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (α : E) (XInf : Finset (ZMod n)) (X : Fin 3 → Finset (ZMod n)) (i j : Fin 3) :
    TauCeti.LinearCode (ZMod 2) (Fin n) :=
  cyclicCodeOfDefiningSet α (XInf ∪ X i ∪ X j)

/-- Definitional expansion of `evenLikeTriadicCode`. -/
theorem evenLikeTriadicCode_def {n : ℕ} {E : Type*} [Field E] [Algebra (ZMod 2) E]
    (α : E) (XInf : Finset (ZMod n)) (X : Fin 3 → Finset (ZMod n)) (i j : Fin 3) :
    evenLikeTriadicCode α XInf X i j = cyclicCodeOfDefiningSet α (XInf ∪ X i ∪ X j) := rfl

/-- Every even-like triadic code is contained in the corresponding odd-like triadic code:
`C₂ ≤ C₁`. -/
theorem evenLikeTriadicCode_le_oddLikeTriadicCode {n : ℕ} {E : Type*} [Field E]
    [Algebra (ZMod 2) E] (α : E) (XInf : Finset (ZMod n)) (X : Fin 3 → Finset (ZMod n))
    (i j : Fin 3) :
    evenLikeTriadicCode α XInf X i j ≤ oddLikeTriadicCode α X i :=
  cyclicCodeOfDefiningSet_anti α (Finset.subset_union_right.trans Finset.subset_union_left)

private lemma isTwoCosetUnion_branch {n b : ℕ} {XInf : Finset (ZMod n)}
    {X : Fin 3 → Finset (ZMod n)} (h : IsThreeSplitting n b XInf (X 0) (X 1) (X 2))
    (i : Fin 3) :
    IsTwoCosetUnion n (X i) := by
  fin_cases i
  · exact h.isTwoCosetUnion_X₀
  · exact h.isTwoCosetUnion_X₁
  · exact h.isTwoCosetUnion_X₂

private lemma disjoint_XInf_branch {n b : ℕ} {XInf : Finset (ZMod n)}
    {X : Fin 3 → Finset (ZMod n)} (h : IsThreeSplitting n b XInf (X 0) (X 1) (X 2))
    (i : Fin 3) :
    Disjoint XInf (X i) := by
  fin_cases i
  · exact h.disjoint_XInf_X₀
  · exact h.disjoint_XInf_X₁
  · exact h.disjoint_XInf_X₂

private lemma disjoint_branch_of_ne {n b : ℕ} {XInf : Finset (ZMod n)}
    {X : Fin 3 → Finset (ZMod n)} (h : IsThreeSplitting n b XInf (X 0) (X 1) (X 2))
    {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (X i) (X j) := by
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact h.disjoint_X₀_X₁
  · exact h.disjoint_X₀_X₂
  · exact h.disjoint_X₀_X₁.symm
  · exact h.disjoint_X₁_X₂
  · exact h.disjoint_X₀_X₂.symm
  · exact h.disjoint_X₁_X₂.symm

private lemma card_branch_eq {n b : ℕ} {XInf : Finset (ZMod n)}
    {X : Fin 3 → Finset (ZMod n)} (h : IsThreeSplitting n b XInf (X 0) (X 1) (X 2))
    (i : Fin 3) :
    #(X i) = #(X 0) := by
  fin_cases i
  · rfl
  · exact h.card_X₀_eq_card_X₁.symm
  · exact (h.card_X₀_eq_card_X₁.trans h.card_X₁_eq_card_X₂).symm

/-- For odd `n` and a primitive `n`-th root of unity `α`, `C₂ < C₁` strictly whenever `i ≠ j`. -/
theorem evenLikeTriadicCode_lt_oddLikeTriadicCode {n b : ℕ} (hn : Odd n) {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n)
    {XInf : Finset (ZMod n)} {X : Fin 3 → Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf (X 0) (X 1) (X 2)) (i j : Fin 3) :
    evenLikeTriadicCode α XInf X i j < oddLikeTriadicCode α X i := by
  refine lt_of_le_of_ne (evenLikeTriadicCode_le_oddLikeTriadicCode α XInf X i j) fun heq ↦ ?_
  rw [evenLikeTriadicCode_def, oddLikeTriadicCode_def] at heq
  have hsub : XInf ∪ X i ∪ X j ⊆ X i :=
    (cyclicCodeOfDefiningSet_subset_iff hn hα
      ((h.isTwoCosetUnion_XInf.union (isTwoCosetUnion_branch h i)).union
        (isTwoCosetUnion_branch h j))
      (isTwoCosetUnion_branch h i)).mpr heq.ge
  have h0_mem : (0 : ZMod n) ∈ X i :=
    hsub (Finset.mem_union_left _ (Finset.mem_union_left _ h.zero_mem_XInf))
  exact Finset.disjoint_left.mp (disjoint_XInf_branch h i) h.zero_mem_XInf h0_mem

/-! ### 3. Properties of Triadic Codes (Proposition 2, `\label{P:Triadic properties}`) -/

private lemma image_branch_mul {n b : ℕ} {XInf : Finset (ZMod n)}
    {X : Fin 3 → Finset (ZMod n)} (h : IsThreeSplitting n b XInf (X 0) (X 1) (X 2))
    (i : Fin 3) :
    (X i).image ((b : ZMod n) * ·) = X (i + 1) := by
  fin_cases i
  · exact h.image_X₀
  · exact h.image_X₁
  · exact h.image_X₂

private lemma image_unit_inv_of_image_mul_eq {n b : ℕ} (hnb : Nat.Coprime n b)
    {A B : Finset (ZMod n)} (hAB : A.image ((b : ZMod n) * ·) = B) :
    B.image ((((ZMod.unitOfCoprime b hnb.symm)⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) = A := by
  let u := ZMod.unitOfCoprime b hnb.symm
  have hinv_mul : ∀ s : ZMod n, (((u⁻¹ : (ZMod n)ˣ) : ZMod n) * ((b : ZMod n) * s)) = s := by
    intro s
    have hb : (b : ZMod n) = (u : ZMod n) := (ZMod.coe_unitOfCoprime b hnb.symm).symm
    rw [hb, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  rw [← hAB]
  ext s; simp only [Finset.mem_image]
  exact ⟨by rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; rw [hinv_mul]; exact ha,
    fun hs ↦ ⟨(b : ZMod n) * s, ⟨s, hs, rfl⟩, hinv_mul s⟩⟩

/-- **Proposition 2(1)** (odd-like case): applying the multiplier `μ_b` maps the odd-like triadic
code `C₁` for branch `i` onto the odd-like triadic code for branch `i - 1`. -/
theorem map_multiplierLinearEquiv_oddLikeTriadicCode {n b : ℕ} [NeZero n] {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n)
    {XInf : Finset (ZMod n)} {X : Fin 3 → Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf (X 0) (X 1) (X 2)) (i : Fin 3) :
    (oddLikeTriadicCode α X i).map (multiplierLinearEquiv n h.coprime).toLinearMap =
      oddLikeTriadicCode α X (i - 1) := by
  rw [oddLikeTriadicCode_def, oddLikeTriadicCode_def,
    map_multiplierLinearEquiv_cyclicCodeOfDefiningSet h.coprime hα (X i)]
  congr 1
  refine image_unit_inv_of_image_mul_eq h.coprime ?_
  rw [image_branch_mul h (i - 1), sub_add_cancel]

/-- **Proposition 2(1)** (even-like case): applying the multiplier `μ_b` maps the even-like triadic
code `C₂` for `(i, j)` onto the even-like triadic code for `(i - 1, j - 1)`. -/
theorem map_multiplierLinearEquiv_evenLikeTriadicCode {n b : ℕ} [NeZero n] {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n)
    {XInf : Finset (ZMod n)} {X : Fin 3 → Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf (X 0) (X 1) (X 2)) (i j : Fin 3) :
    (evenLikeTriadicCode α XInf X i j).map (multiplierLinearEquiv n h.coprime).toLinearMap =
      evenLikeTriadicCode α XInf X (i - 1) (j - 1) := by
  rw [evenLikeTriadicCode_def, evenLikeTriadicCode_def,
    map_multiplierLinearEquiv_cyclicCodeOfDefiningSet h.coprime hα (XInf ∪ X i ∪ X j)]
  congr 1
  refine image_unit_inv_of_image_mul_eq h.coprime ?_
  rw [Finset.image_union, Finset.image_union, h.image_XInf,
    image_branch_mul h (i - 1), image_branch_mul h (j - 1), sub_add_cancel, sub_add_cancel]

/-- **Proposition 2(1)** (permutation equivalence): `C₁` and `C₂` are permutation equivalent to
the shifted odd-like and even-like triadic codes at `i - 1` and `(i - 1, j - 1)`. -/
theorem isPermutationEquivalent_triadic_multiplier {n b : ℕ} [NeZero n] {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n)
    {XInf : Finset (ZMod n)} {X : Fin 3 → Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf (X 0) (X 1) (X 2)) (i j : Fin 3) :
    TauCeti.IsPermutationEquivalent (oddLikeTriadicCode α X i)
        (oddLikeTriadicCode α X (i - 1)) ∧
      TauCeti.IsPermutationEquivalent (evenLikeTriadicCode α XInf X i j)
        (evenLikeTriadicCode α XInf X (i - 1) (j - 1)) :=
  ⟨TauCeti.isPermutationEquivalent_iff.mpr
      ⟨multiplierPerm n h.coprime, map_multiplierLinearEquiv_oddLikeTriadicCode hα h i⟩,
    TauCeti.isPermutationEquivalent_iff.mpr
      ⟨multiplierPerm n h.coprime, map_multiplierLinearEquiv_evenLikeTriadicCode hα h i j⟩⟩

/-- **Proposition 2(2)** (odd-like dimension): `dim(C₁) = (2 * n + #XInf) / 3` with exact
divisibility `3 * dim(C₁) = 2 * n + #XInf`. -/
theorem finrank_oddLikeTriadicCode {n b : ℕ} (hn : Odd n) {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n)
    {XInf : Finset (ZMod n)} {X : Fin 3 → Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf (X 0) (X 1) (X 2)) (i : Fin 3) :
    3 * Module.finrank (ZMod 2) (oddLikeTriadicCode α X i) = 2 * n + #XInf ∧
      Module.finrank (ZMod 2) (oddLikeTriadicCode α X i) = (2 * n + #XInf) / 3 := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  rw [oddLikeTriadicCode_def, finrank_cyclicCodeOfDefiningSet hn hα (isTwoCosetUnion_branch h i),
    card_branch_eq h i]
  have hpart := h.card_partition
  omega

/-- **Proposition 2(2)** (even-like dimension): for `i ≠ j`, `dim(C₂) = (n - #XInf) / 3` with
exact divisibility `3 * dim(C₂) = n - #XInf`. -/
theorem finrank_evenLikeTriadicCode {n b : ℕ} (hn : Odd n) {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n)
    {XInf : Finset (ZMod n)} {X : Fin 3 → Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf (X 0) (X 1) (X 2)) {i j : Fin 3} (hij : i ≠ j) :
    3 * Module.finrank (ZMod 2) (evenLikeTriadicCode α XInf X i j) = n - #XInf ∧
      Module.finrank (ZMod 2) (evenLikeTriadicCode α XInf X i j) = (n - #XInf) / 3 := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hcos : IsTwoCosetUnion n (XInf ∪ X i ∪ X j) :=
    (h.isTwoCosetUnion_XInf.union (isTwoCosetUnion_branch h i)).union (isTwoCosetUnion_branch h j)
  have hdisj1 : Disjoint XInf (X i) := disjoint_XInf_branch h i
  have hdisj2 : Disjoint (XInf ∪ X i) (X j) :=
    Finset.disjoint_union_left.mpr ⟨disjoint_XInf_branch h j, disjoint_branch_of_ne h hij⟩
  rw [evenLikeTriadicCode_def, finrank_cyclicCodeOfDefiningSet hn hα hcos,
    Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1,
    card_branch_eq h i, card_branch_eq h j]
  have hpart := h.card_partition
  omega

private lemma fin3_third_ne {i j : Fin 3} (hij : i ≠ j) :
    -(i + j) ≠ i ∧ -(i + j) ≠ j := by
  fin_cases i <;> fin_cases j <;> simp at hij <;> decide

private lemma sdiff_branch_eq {n b : ℕ} [NeZero n] {XInf : Finset (ZMod n)}
    {X : Fin 3 → Finset (ZMod n)} (h : IsThreeSplitting n b XInf (X 0) (X 1) (X 2))
    {i j : Fin 3} (hij : i ≠ j) :
    Finset.univ \ X i = XInf ∪ X (-(i + j)) ∪ X j := by
  have hk := fin3_third_ne hij
  have hdisj : Disjoint (X i) (XInf ∪ X (-(i + j)) ∪ X j) := by
    refine Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨(disjoint_XInf_branch h i).symm, disjoint_branch_of_ne h hk.1.symm⟩,
      disjoint_branch_of_ne h hij⟩
  have huniv : X i ∪ (XInf ∪ X (-(i + j)) ∪ X j) = Finset.univ := by
    have hcov := h.union_eq_univ
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    have hx : x ∈ XInf ∪ X 0 ∪ X 1 ∪ X 2 := by rw [hcov]; exact Finset.mem_univ x
    simp only [Finset.mem_union] at hx
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> tauto
  rw [← huniv, Finset.union_sdiff_cancel_left hdisj]

private lemma sdiff_even_eq {n b : ℕ} [NeZero n] {XInf : Finset (ZMod n)}
    {X : Fin 3 → Finset (ZMod n)} (h : IsThreeSplitting n b XInf (X 0) (X 1) (X 2))
    {i j : Fin 3} (hij : i ≠ j) :
    Finset.univ \ (XInf ∪ X i ∪ X j) = X (-(i + j)) := by
  have hk := fin3_third_ne hij
  have hdisj : Disjoint (XInf ∪ X i ∪ X j) (X (-(i + j))) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨disjoint_XInf_branch h _, disjoint_branch_of_ne h hk.1.symm⟩,
      disjoint_branch_of_ne h hk.2.symm⟩
  have huniv : (XInf ∪ X i ∪ X j) ∪ X (-(i + j)) = Finset.univ := by
    have hcov := h.union_eq_univ
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    have hx : x ∈ XInf ∪ X 0 ∪ X 1 ∪ X 2 := by rw [hcov]; exact Finset.mem_univ x
    simp only [Finset.mem_union] at hx
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> tauto
  rw [← huniv, Finset.union_sdiff_cancel_left hdisj]

/-- **Proposition 2(3)** (dual triadic structure): for `i ≠ j` and `k = -(i + j)`, the
Euclidean duals `D₁ = C₂⊥` and `D₂ = C₁⊥` are the odd-like and even-like triadic codes for the
negated 3-splitting `(XInf, -X₀, -X₁, -X₂)` at `k` and `(k, j)`. -/
theorem euclideanDual_triadicCodes {n b : ℕ} (hn : Odd n) {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n)
    {XInf : Finset (ZMod n)} {X : Fin 3 → Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf (X 0) (X 1) (X 2)) {i j : Fin 3} (hij : i ≠ j) :
    Submodule.euclideanDual (evenLikeTriadicCode α XInf X i j) =
        oddLikeTriadicCode α (fun r ↦ (X r).image (-·)) (-(i + j)) ∧
      Submodule.euclideanDual (oddLikeTriadicCode α X i) =
        evenLikeTriadicCode α XInf (fun r ↦ (X r).image (-·)) (-(i + j)) j := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hneg : IsThreeSplitting n b XInf ((X 0).image (-·)) ((X 1).image (-·)) ((X 2).image (-·)) :=
    h.neg
  have hcos_even : IsTwoCosetUnion n (XInf ∪ X i ∪ X j) :=
    (h.isTwoCosetUnion_XInf.union (isTwoCosetUnion_branch h i)).union (isTwoCosetUnion_branch h j)
  refine ⟨?_, ?_⟩
  · rw [evenLikeTriadicCode_def, oddLikeTriadicCode_def,
      euclideanDual_cyclicCodeOfDefiningSet hn hα hcos_even]
    congr 1
    have himg : (XInf ∪ X i ∪ X j).image (-·) =
        XInf ∪ (X i).image (-·) ∪ (X j).image (-·) := by
      rw [Finset.image_union, Finset.image_union, h.neg_XInf_eq]
    rw [himg]
    exact @sdiff_even_eq n b _ XInf (fun r ↦ (X r).image (-·)) hneg i j hij
  · rw [oddLikeTriadicCode_def, evenLikeTriadicCode_def,
      euclideanDual_cyclicCodeOfDefiningSet hn hα (isTwoCosetUnion_branch h i)]
    congr 1
    exact @sdiff_branch_eq n b _ XInf (fun r ↦ (X r).image (-·)) hneg i j hij

private lemma relMinWeight_eq_of_perm_pair {n : ℕ}
    {C₁ C₂ D₁ D₂ : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hC : C₂ ≤ C₁) (hD : D₂ ≤ D₁)
    (e₁ : Fin n ≃ Fin n)
    (he₁ : C₁.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e₁.symm :
      (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) = D₁)
    (e₂ : Fin n ≃ Fin n)
    (he₂ : C₂.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e₂.symm :
      (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) = D₂) :
    relMinWeight (C₁ : Set (Fin n → ZMod 2)) (C₂ : Set (Fin n → ZMod 2)) =
      relMinWeight (D₁ : Set (Fin n → ZMod 2)) (D₂ : Set (Fin n → ZMod 2)) := by
  classical
  have hcard_perm : ∀ {A B : Submodule (ZMod 2) (Fin n → ZMod 2)} (e : Fin n ≃ Fin n),
      A.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm :
        (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) = B →
      ∀ w : ℕ, (Finset.univ.filter fun c : Fin n → ZMod 2 ↦ c ∈ A ∧ hammingNorm c = w).card =
        (Finset.univ.filter fun d : Fin n → ZMod 2 ↦ d ∈ B ∧ hammingNorm d = w).card := by
    intro A B e he w
    let φ := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm
    refine Finset.card_bij (fun c _ ↦ φ c) ?_ (fun _ _ _ _ h ↦ φ.injective h) ?_
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      refine ⟨?_, ?_⟩
      · rw [← he]; exact Submodule.mem_map_of_mem hc.1
      · exact (Equiv.hammingNorm_funLeft e.symm c).trans hc.2
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rw [← he, Submodule.mem_map] at hd
      obtain ⟨⟨c, hcA, rfl⟩, hwt⟩ := hd
      refine ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcA, ?_⟩, rfl⟩
      exact (Equiv.hammingNorm_funLeft e.symm c).symm.trans hwt
  have hsplit : ∀ {A B : Submodule (ZMod 2) (Fin n → ZMod 2)}, B ≤ A →
      ∀ w : ℕ,
        (Finset.univ.filter fun c : Fin n → ZMod 2 ↦ c ∈ A ∧ hammingNorm c = w).card =
          (Finset.univ.filter fun c : Fin n → ZMod 2 ↦ c ∈ B ∧ hammingNorm c = w).card +
          (Finset.univ.filter fun c : Fin n → ZMod 2 ↦
            c ∈ A ∧ c ∉ B ∧ hammingNorm c = w).card := by
    intro A B hBA w
    have hdisj : Disjoint
        (Finset.univ.filter fun c : Fin n → ZMod 2 ↦ c ∈ B ∧ hammingNorm c = w)
        (Finset.univ.filter fun c : Fin n → ZMod 2 ↦ c ∈ A ∧ c ∉ B ∧ hammingNorm c = w) := by
      rw [Finset.disjoint_filter]; intro c _ hcB hcAB; exact hcAB.2.1 hcB.1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext c
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hcA, hwt⟩
      by_cases hcB : c ∈ B
      · exact Or.inl ⟨hcB, hwt⟩
      · exact Or.inr ⟨hcA, hcB, hwt⟩
    · rintro (⟨hcB, hwt⟩ | ⟨hcA, _, hwt⟩)
      · exact ⟨hBA hcB, hwt⟩
      · exact ⟨hcA, hwt⟩
  rw [relMinWeight_def, relMinWeight_def]; congr 1; ext w
  have hc1 := hcard_perm e₁ he₁ w
  have hc2 := hcard_perm e₂ he₂ w
  have hsC := hsplit hC w
  have hsD := hsplit hD w
  have hdiff_card :
      (Finset.univ.filter fun c : Fin n → ZMod 2 ↦ c ∈ C₁ ∧ c ∉ C₂ ∧ hammingNorm c = w).card =
      (Finset.univ.filter fun d : Fin n → ZMod 2 ↦ d ∈ D₁ ∧ d ∉ D₂ ∧ hammingNorm d = w).card := by
    omega
  constructor
  · rintro ⟨c, hc₁, hc₂, rfl⟩
    have hpos : 0 < (Finset.univ.filter fun d : Fin n → ZMod 2 ↦
        d ∈ D₁ ∧ d ∉ D₂ ∧ hammingNorm d = hammingNorm c).card := by
      rw [← hdiff_card]
      exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc₁, hc₂, rfl⟩⟩
    obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    exact ⟨d, hd.1, hd.2.1, hd.2.2⟩
  · rintro ⟨d, hd₁, hd₂, rfl⟩
    have hpos : 0 < (Finset.univ.filter fun c : Fin n → ZMod 2 ↦
        c ∈ C₁ ∧ c ∉ C₂ ∧ hammingNorm c = hammingNorm d).card := by
      rw [hdiff_card]
      exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd₁, hd₂, rfl⟩⟩
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    exact ⟨c, hc.1, hc.2.1, hc.2.2⟩

private def shiftFin3 : ℕ → Fin 3
  | 0 => 0
  | r + 1 => shiftFin3 r + 1

private lemma shiftFin3_val (r : Fin 3) : shiftFin3 r.val = r := by
  fin_cases r <;> rfl

private lemma image_branch_pow_mul {n b : ℕ} {XInf : Finset (ZMod n)}
    {X : Fin 3 → Finset (ZMod n)} (h : IsThreeSplitting n b XInf (X 0) (X 1) (X 2))
    (r : ℕ) (i : Fin 3) :
    (X i).image (((b ^ r : ℕ) : ZMod n) * ·) = X (i + shiftFin3 r) := by
  induction r generalizing i with
  | zero => simp [shiftFin3]
  | succ r ih =>
    have hmul : (((b ^ (r + 1) : ℕ) : ZMod n) * ·) =
        ((b : ZMod n) * ·) ∘ (((b ^ r : ℕ) : ZMod n) * ·) := by
      ext x; simp [pow_succ', mul_assoc]
    rw [hmul, ← Finset.image_image, ih, image_branch_mul h]
    congr 1; simp [shiftFin3, add_assoc]

private lemma image_XInf_pow_mul {n b : ℕ} {XInf X₀ X₁ X₂ : Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf X₀ X₁ X₂) (r : ℕ) :
    XInf.image (((b ^ r : ℕ) : ZMod n) * ·) = XInf := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hmul : (((b ^ (r + 1) : ℕ) : ZMod n) * ·) =
        ((b : ZMod n) * ·) ∘ (((b ^ r : ℕ) : ZMod n) * ·) := by
      ext x; simp [pow_succ', mul_assoc]
    rw [hmul, ← Finset.image_image, ih, h.image_XInf]

private lemma image_unit_inv_comm_neg {n c : ℕ} (hnc : Nat.Coprime n c)
    (A : Finset (ZMod n)) :
    (A.image (-·)).image ((((ZMod.unitOfCoprime c hnc.symm)⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) =
      (A.image ((((ZMod.unitOfCoprime c hnc.symm)⁻¹ : (ZMod n)ˣ) : ZMod n) * ·)).image (-·) := by
  ext z; simp only [Finset.mem_image]
  exact ⟨by rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨_ * t, ⟨t, ht, rfl⟩, by ring⟩,
    by rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨-t, ⟨t, ht, rfl⟩, by ring⟩⟩

private lemma exists_neg_mul_pow {n b : ℕ} (hn : Odd n) (hnb : Nat.Coprime n b) (r : ℕ) :
    ∃ (c : ℕ) (hnc : Nat.Coprime n c),
      ∀ A : Finset (ZMod n),
        (A.image (((b ^ r : ℕ) : ZMod n) * ·)).image
            ((((ZMod.unitOfCoprime c hnc.symm)⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) =
          A.image (-·) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  rcases hn with ⟨m, rfl⟩
  let c : ℕ := 2 * m * b ^ r
  have hcop_2m : Nat.Coprime (2 * m + 1) (2 * m) :=
    Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (2 * m))
  have hnc : Nat.Coprime (2 * m + 1) c := hcop_2m.mul_right (hnb.pow_right r)
  have hc_cast : (c : ZMod (2 * m + 1)) = -((b ^ r : ℕ) : ZMod (2 * m + 1)) := by
    have h2m : ((2 * m : ℕ) : ZMod (2 * m + 1)) = -1 := by
      have h0 : ((2 * m : ℕ) : ZMod (2 * m + 1)) + 1 = 0 := by
        norm_cast; exact ZMod.natCast_self (2 * m + 1)
      exact eq_neg_of_add_eq_zero_left h0
    simp only [c, Nat.cast_mul, h2m, neg_one_mul]
  refine ⟨c, hnc, fun A ↦ image_unit_inv_of_image_mul_eq hnc ?_⟩
  ext z; simp only [Finset.mem_image, hc_cast]
  exact ⟨by rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, by ring⟩,
    by rintro ⟨t, ht, rfl⟩; exact ⟨-t, ⟨t, ht, rfl⟩, by ring⟩⟩

private lemma exists_neg_mul_branch_eq {n b : ℕ} (hn : Odd n)
    {XInf : Finset (ZMod n)} {X : Fin 3 → Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf (X 0) (X 1) (X 2)) (i k : Fin 3) :
    ∃ (c : ℕ) (hnc : Nat.Coprime n c),
      (X k).image ((((ZMod.unitOfCoprime c hnc.symm)⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) =
        (X i).image (-·) := by
  let r : Fin 3 := k - i
  obtain ⟨c, hnc, hpow⟩ := exists_neg_mul_pow hn h.coprime r.val
  refine ⟨c, hnc, ?_⟩
  have h1 := hpow (X i)
  rw [image_branch_pow_mul h r.val i, shiftFin3_val] at h1
  have hr : i + r = k := by simp [r]
  rwa [hr] at h1

private lemma exists_neg_mul_even_eq {n b : ℕ} (hn : Odd n)
    {XInf : Finset (ZMod n)} {X : Fin 3 → Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf (X 0) (X 1) (X 2)) {i j : Fin 3} (hij : i ≠ j) :
    ∃ (c : ℕ) (hnc : Nat.Coprime n c),
      (XInf ∪ X (-(i + j)) ∪ X j).image
        ((((ZMod.unitOfCoprime c hnc.symm)⁻¹ : (ZMod n)ˣ) : ZMod n) * ·) =
        (XInf ∪ X i ∪ X j).image (-·) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  let r : Fin 3 := j - i
  obtain ⟨c, hnc, hpow⟩ := exists_neg_mul_pow hn h.coprime r.val
  refine ⟨c, hnc, ?_⟩
  have h1 := hpow (XInf ∪ X i ∪ X j)
  rw [Finset.image_union (f := (((b ^ r.val : ℕ) : ZMod n) * ·)),
    Finset.image_union (f := (((b ^ r.val : ℕ) : ZMod n) * ·)),
    image_XInf_pow_mul h r.val,
    image_branch_pow_mul h r.val i, shiftFin3_val,
    image_branch_pow_mul h r.val j, shiftFin3_val] at h1
  have hr_i : i + r = j := by simp [r]
  have hr_j : j + r = -(i + j) := by
    fin_cases i <;> fin_cases j <;> simp at hij <;> decide
  rwa [hr_i, hr_j, Finset.union_right_comm] at h1

/-- **Proposition 2(3)** (relative minimum weight invariance): for any odd-like and even-like
triadic codes `C₁` and `C₂` (`i ≠ j`), `d(C₁ \ C₂) = d(C₂⊥ \ C₁⊥)`. -/
theorem relMinWeight_euclideanDual_triadic {n b : ℕ} (hn : Odd n) {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n)
    {XInf : Finset (ZMod n)} {X : Fin 3 → Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf (X 0) (X 1) (X 2)) {i j : Fin 3} (hij : i ≠ j) :
    relMinWeight (Submodule.euclideanDual (evenLikeTriadicCode α XInf X i j) :
        Set (Fin n → ZMod 2))
      (Submodule.euclideanDual (oddLikeTriadicCode α X i) : Set (Fin n → ZMod 2)) =
      relMinWeight (oddLikeTriadicCode α X i : Set (Fin n → ZMod 2))
        (evenLikeTriadicCode α XInf X i j : Set (Fin n → ZMod 2)) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hC : evenLikeTriadicCode α XInf X i j ≤ oddLikeTriadicCode α X i :=
    evenLikeTriadicCode_le_oddLikeTriadicCode α XInf X i j
  have hD : Submodule.euclideanDual (oddLikeTriadicCode α X i) ≤
      Submodule.euclideanDual (evenLikeTriadicCode α XInf X i j) :=
    Submodule.euclideanDual_antitone hC
  obtain ⟨hD₁, hD₂⟩ := euclideanDual_triadicCodes hn hα h hij
  obtain ⟨c₁, hnc₁, hc₁⟩ := exists_neg_mul_branch_eq hn h i (-(i + j))
  obtain ⟨c₂, hnc₂, hc₂⟩ := exists_neg_mul_even_eq hn h hij
  have hneg : ((fun x : ZMod n ↦ -x) ∘ fun x : ZMod n ↦ -x) = id := funext neg_neg
  have hmap₁ :
      (Submodule.euclideanDual (evenLikeTriadicCode α XInf X i j)).map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (multiplierPerm n hnc₁).symm :
          (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) =
        oddLikeTriadicCode α X i := by
    change (Submodule.euclideanDual (evenLikeTriadicCode α XInf X i j)).map
      (multiplierLinearEquiv n hnc₁).toLinearMap = oddLikeTriadicCode α X i
    rw [hD₁, oddLikeTriadicCode_def, oddLikeTriadicCode_def,
      map_multiplierLinearEquiv_cyclicCodeOfDefiningSet hnc₁ hα _,
      image_unit_inv_comm_neg hnc₁, hc₁, Finset.image_image, hneg, Finset.image_id]
  have hmap₂ :
      (Submodule.euclideanDual (oddLikeTriadicCode α X i)).map
        (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (multiplierPerm n hnc₂).symm :
          (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) =
        evenLikeTriadicCode α XInf X i j := by
    change (Submodule.euclideanDual (oddLikeTriadicCode α X i)).map
      (multiplierLinearEquiv n hnc₂).toLinearMap = evenLikeTriadicCode α XInf X i j
    rw [hD₂, evenLikeTriadicCode_def, evenLikeTriadicCode_def,
      map_multiplierLinearEquiv_cyclicCodeOfDefiningSet hnc₂ hα _]
    congr 1
    have hrew : XInf ∪ (X (-(i + j))).image (-·) ∪ (X j).image (-·) =
        (XInf ∪ X (-(i + j)) ∪ X j).image (-·) := by
      rw [Finset.image_union, Finset.image_union, h.neg_XInf_eq]
    rw [hrew, image_unit_inv_comm_neg hnc₂, hc₂, Finset.image_image, hneg, Finset.image_id]
  exact relMinWeight_eq_of_perm_pair hD hC
    (multiplierPerm n hnc₁) hmap₁ (multiplierPerm n hnc₂) hmap₂

/-! ### 4. Quantum CSS Triadic Codes (Theorem 5.1) -/

/-- Logical dimension identity `3 * ((n + 2 * #XInf) / 3) = n + 2 * #XInf` and rate bound
`n ≤ 3 * k` (`k / n ≥ 1 / 3`, line 634) for any 3-splitting of odd length `n`. -/
theorem triadic_logical_dim_properties {n b : ℕ} (hn : Odd n)
    {XInf X₀ X₁ X₂ : Finset (ZMod n)} (h : IsThreeSplitting n b XInf X₀ X₁ X₂) :
    3 * ((n + 2 * #XInf) / 3) = n + 2 * #XInf ∧
      n ≤ 3 * ((n + 2 * #XInf) / 3) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hpart := h.card_partition
  omega

/-- **Theorem 5.1**: for odd `n`, a primitive `n`-th root of unity `α`, and any
3-splitting `(XInf, X₀, X₁, X₂)`, applying the CSS construction to an odd-like and even-like
triadic code pair `(C₁, C₂)` (`i ≠ j`) produces a binary quantum stabilizer code with parameters
`[[n, (n + 2 * #XInf) / 3, d(C₁ \ C₂)]]_2`. -/
theorem triadic_isQuantumStabilizerCode {n b : ℕ} (hn : Odd n) {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n)
    {XInf : Finset (ZMod n)} {X : Fin 3 → Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf (X 0) (X 1) (X 2)) {i j : Fin 3} (hij : i ≠ j) :
    IsQuantumStabilizerCode
      (cssStabilizerGroup (oddLikeTriadicCode α X i) (evenLikeTriadicCode α XInf X i j))
      ((n + 2 * #XInf) / 3)
      (relMinWeight (oddLikeTriadicCode α X i : Set (Fin n → ZMod 2))
        (evenLikeTriadicCode α XInf X i j : Set (Fin n → ZMod 2))) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have hlt := evenLikeTriadicCode_lt_oddLikeTriadicCode hn hα h i j
  have hcss := css_isQuantumStabilizerCode hlt
  have hdim₁ := (finrank_oddLikeTriadicCode hn hα h i).1
  have hdim₂ := (finrank_evenLikeTriadicCode hn hα h hij).1
  have hpart := h.card_partition
  have hk_eq : Module.finrank (ZMod 2) (oddLikeTriadicCode α X i) -
      Module.finrank (ZMod 2) (evenLikeTriadicCode α XInf X i j) = (n + 2 * #XInf) / 3 := by
    omega
  rw [hk_eq, relMinWeight_euclideanDual_triadic hn hα h hij, min_self] at hcss
  exact hcss

/-- Every codeword `c` in an even-like triadic code `C₂` has even Hamming weight (because
`0 ∈ XInf` forces `c(1) = 0`, line 634). -/
theorem even_hammingNorm_of_mem_evenLikeTriadicCode {n b : ℕ} (hn : Odd n) {E : Type*} [Field E]
    [Algebra (ZMod 2) E] {α : E}
    {XInf : Finset (ZMod n)} {X : Fin 3 → Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf (X 0) (X 1) (X 2)) (i j : Fin 3)
    {c : Fin n → ZMod 2} (hc : c ∈ evenLikeTriadicCode α XInf X i j) :
    Even (hammingNorm c) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have h0_mem : (0 : ZMod n) ∈ XInf ∪ X i ∪ X j :=
    Finset.mem_union_left _ (Finset.mem_union_left _ h.zero_mem_XInf)
  rw [evenLikeTriadicCode_def, mem_cyclicCodeOfDefiningSet] at hc
  have haev := hc 0 h0_mem
  have hdeg : (TauCeti.codewordToPoly c).natDegree < n := TauCeti.natDegree_codewordToPoly_lt c
  rw [ZMod.val_zero, pow_zero, Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum_range' (algebraMap (ZMod 2) E) (x := 1) hdeg] at haev
  simp only [one_pow, mul_one, ← map_sum] at haev
  have hsum_range :
      ∑ k ∈ Finset.range n, (TauCeti.codewordToPoly c).coeff k = ∑ k : Fin n, c k := by
    symm
    refine Finset.sum_bij (fun (k : Fin n) _ ↦ k.val) (fun k _ ↦ Finset.mem_range.mpr k.isLt)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
      (fun k _ ↦ by simp [TauCeti.coeff_codewordToPoly])
  rw [hsum_range] at haev
  have hsum0 : ∑ k : Fin n, c k = 0 := (RingHom.injective (algebraMap (ZMod 2) E))
    (haev.trans (map_zero _).symm)
  have hsum_wt : (∑ k : Fin n, c k) = ((hammingNorm c : ℕ) : ZMod 2) := by
    rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hlt2 : (c k).val < 2 := (c k).isLt
    rcases (by omega : (c k).val = 0 ∨ (c k).val = 1) with h0 | h1
    · simp [ZMod.val_injective 2 (h0.trans (ZMod.val_zero).symm)]
    · simp [ZMod.val_injective 2 (h1.trans (ZMod.val_one 2).symm)]
  rw [hsum_wt, ZMod.natCast_eq_zero_iff] at hsum0
  exact even_iff_two_dvd.mpr hsum0

/-- When `d(C₁)` is odd, `d(C₁ \ C₂) = d(C₁)` because `C₂` contains only even-weight codewords
(line 634). -/
theorem relMinWeight_triadic_eq_hammingMinDist_of_odd {n b : ℕ} (hn : Odd n) {E : Type*}
    [Field E] [Algebra (ZMod 2) E] {α : E} (hα : IsPrimitiveRoot α n)
    {XInf : Finset (ZMod n)} {X : Fin 3 → Finset (ZMod n)}
    (h : IsThreeSplitting n b XInf (X 0) (X 1) (X 2)) (i j : Fin 3)
    (hodd : Odd (Set.hammingMinDist (oddLikeTriadicCode α X i : Set (Fin n → ZMod 2)))) :
    relMinWeight (oddLikeTriadicCode α X i : Set (Fin n → ZMod 2))
      (evenLikeTriadicCode α XInf X i j : Set (Fin n → ZMod 2)) =
      Set.hammingMinDist (oddLikeTriadicCode α X i : Set (Fin n → ZMod 2)) := by
  have hlt := evenLikeTriadicCode_lt_oddLikeTriadicCode hn hα h i j
  refine le_antisymm ?_ (hammingMinDist_le_relMinWeight hlt)
  have hne : (oddLikeTriadicCode α X i).toAddSubgroup ≠ ⊥ := by
    intro hbot
    have hC₁_bot : oddLikeTriadicCode α X i = ⊥ :=
      Submodule.ext fun x ↦ AddSubgroup.ext_iff.mp hbot x
    rw [hC₁_bot] at hlt
    exact not_lt_of_ge bot_le hlt
  obtain ⟨c, hc₁, _, hwt⟩ :=
    Set.exists_hammingNorm_eq_hammingMinDist
      (E := (oddLikeTriadicCode α X i).toAddSubgroup) hne
  have hwt' : hammingNorm c =
      Set.hammingMinDist (oddLikeTriadicCode α X i : Set (Fin n → ZMod 2)) := hwt
  have hc₂ : c ∉ evenLikeTriadicCode α XInf X i j := by
    intro hc₂
    have hev := even_hammingNorm_of_mem_evenLikeTriadicCode hn h i j hc₂
    rw [hwt'] at hev
    exact Nat.not_even_iff_odd.mpr hodd hev
  exact hwt' ▸ relMinWeight_le hc₁ hc₂


end Papers.arxiv_2407_07753
