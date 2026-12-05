module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nurdagül Anbar, Sadmir Kudin, Wilfried Meidl,
Enes Pasalic, and Alexandr Polujan, "Vectorial Negabent Concepts: Similarities, Differences, and
Generalizations", arXiv:2402.05677 (v1), https://arxiv.org/abs/2402.05677. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2402_05677.TraceSigma

import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Property `(𝒜_m)`, Monomial Involutions, and Maiorana–McFarland Inverse Sums

This module formalizes property `(𝒜_m)` for triples of permutations of an elementary abelian
`2`-group, the Mesnager–Cohen–Madore monomial involution construction, four-way trace inverse-sum
identities for Maiorana–McFarland bent components, and intended-domain existence witnesses over
finite extensions of `𝔽₂` of degree `m ≥ 3` (`arXiv:2402.05677v1`, Section 4).

## Main declarations

* `SatisfiesPropertyAm`, `satisfiesPropertyAm_def`, `satisfiesPropertyAm_iff`: property `(𝒜_m)`
  for three permutations `π₁, π₂, π₃` with `π₄ = π₁ + π₂ + π₃`.
* `one_le_of_sq_modEq_one`, `ne_zero_of_pow_succ_eq_one`, `involutive_mul_pow_of_sq_modEq_one`,
  `monomialInvolutionPerm`, `satisfiesPropertyAm_monomialInvolutionPerm`,
  `monomialInvolutionPerm_satisfiesPropertyAm`: monomial involutions `y ↦ αᵢ y^d` satisfying
  `(𝒜_m)`.
* `maioranaMcFarland_monomialInvolutionPerm_sum_eq_zero`,
  `trace_monomialInvolutionPerm_symm_sum_eq_zero_of_pow_sum_eq_zero`,
  `trace_monomialInvolutionPerm_symm_sum_eq_zero_of_pow_eq_one`,
  `trace_monomialInvolutionPerm_symm_sum_eq_zero`: four-way cancellation of Maiorana–McFarland
  components and their inverse-sum condition.
* `exists_monomialInvolutionPerm_satisfiesPropertyAm`,
  `exists_monomialInvolutionPerm_galoisField_two_three`: intended-domain inhabitation for every
  finite extension of `𝔽₂` of degree `m ≥ 3` and concretely on `GaloisField 2 3`.

## Source correspondence

* Section 4, Definition 4.1 & `\label{th:permutA_m2nd class}` (lines 1053–1065):
  `SatisfiesPropertyAm`, `monomialInvolutionPerm`, `satisfiesPropertyAm_monomialInvolutionPerm`,
  `monomialInvolutionPerm_satisfiesPropertyAm`, `exists_monomialInvolutionPerm_satisfiesPropertyAm`,
  `exists_monomialInvolutionPerm_galoisField_two_three`.
* Section 4, `\label{prop: nontrivial hi correct}` & Remark 4.8 (lines 1125–1153, 1194–1199):
  `maioranaMcFarland_monomialInvolutionPerm_sum_eq_zero`,
  `trace_monomialInvolutionPerm_symm_sum_eq_zero`,
  `trace_monomialInvolutionPerm_symm_sum_eq_zero_of_pow_eq_one`,
  `trace_monomialInvolutionPerm_symm_sum_eq_zero_of_pow_sum_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_05677

private lemma charP_two {E : Type*} [Field E] [Algebra (ZMod 2) E] : CharP E 2 :=
  charP_of_injective_algebraMap' (ZMod 2) 2

/-! ### 3. Property `(𝒜_m)`, Monomial Involutions, and Maiorana–McFarland Inverse Sums -/


/-- Three permutations `π₁, π₂, π₃` of an additive commutative group `α` satisfy property `(𝒜_m)`
if there exists a permutation `π₄` equal pointwise to `π₁ + π₂ + π₃` whose inverse equals
`π₁⁻¹ + π₂⁻¹ + π₃⁻¹`. -/
def SatisfiesPropertyAm {α : Type*} [AddCommGroup α] (π₁ π₂ π₃ : Equiv.Perm α) : Prop :=
  ∃ π₄ : Equiv.Perm α,
    (∀ y, π₄ y = π₁ y + π₂ y + π₃ y) ∧ (∀ y, π₄.symm y = π₁.symm y + π₂.symm y + π₃.symm y)

/-- Definitional unfolding of `SatisfiesPropertyAm`. -/
theorem satisfiesPropertyAm_def {α : Type*} [AddCommGroup α] (π₁ π₂ π₃ : Equiv.Perm α) :
    SatisfiesPropertyAm π₁ π₂ π₃ =
      ∃ π₄ : Equiv.Perm α,
        (∀ y, π₄ y = π₁ y + π₂ y + π₃ y) ∧
          (∀ y, π₄.symm y = π₁.symm y + π₂.symm y + π₃.symm y) := by
  rfl

@[simp, grind =]
theorem satisfiesPropertyAm_iff {α : Type*} [AddCommGroup α] {π₁ π₂ π₃ : Equiv.Perm α} :
    SatisfiesPropertyAm π₁ π₂ π₃ ↔
      ∃ π₄ : Equiv.Perm α,
        (∀ y, π₄ y = π₁ y + π₂ y + π₃ y) ∧
          (∀ y, π₄.symm y = π₁.symm y + π₂.symm y + π₃.symm y) := by
  rfl



section NonZeroPower

variable {E : Type*} [Field E]

/-- Any element `α` of a field with `α ^ (k + 1) = 1` is nonzero. -/
theorem ne_zero_of_pow_succ_eq_one {α : E} {k : ℕ} (hα : α ^ (k + 1) = 1) : α ≠ 0 := by
  intro h0
  rw [h0, zero_pow (Nat.succ_ne_zero k)] at hα
  exact zero_ne_one hα

end NonZeroPower

section ExponentPositivity

variable {E : Type*} [Field E] [Algebra (ZMod 2) E]

/-- When `3 ≤ [E : 𝔽₂]` and `d ^ 2 ≡ 1 [MOD (2 ^ [E : 𝔽₂] - 1)]`, the exponent `d` is strictly
positive (`1 ≤ d`). -/
theorem one_le_of_sq_modEq_one (hm : 3 ≤ Module.finrank (ZMod 2) E) {d : ℕ}
    (hd : d ^ 2 ≡ 1 [MOD (2 ^ Module.finrank (ZMod 2) E - 1)]) :
    1 ≤ d := by
  by_contra hd0
  have hd_eq : d = 0 := by omega
  subst hd_eq
  have hpow : 8 ≤ 2 ^ Module.finrank (ZMod 2) E :=
    Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hm)
  rw [Nat.ModEq, zero_pow two_ne_zero, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at hd
  omega

end ExponentPositivity

section PropertyAmAndMonomialInvolutions

variable {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]

/-- When `3 ≤ [E : 𝔽₂]` and `d ^ 2 ≡ 1 [MOD (2 ^ [E : 𝔽₂] - 1)]`, every `α : E` satisfying
`α ^ (d + 1) = 1` defines an involutive monomial map `y ↦ α * y ^ d` on `E`. -/
theorem involutive_mul_pow_of_sq_modEq_one (hm : 3 ≤ Module.finrank (ZMod 2) E) {d : ℕ}
    (hd : d ^ 2 ≡ 1 [MOD (2 ^ Module.finrank (ZMod 2) E - 1)]) {α : E}
    (hα : α ^ (d + 1) = 1) :
    Function.Involutive (fun y : E ↦ α * y ^ d) := by
  let _ := Fintype.ofFinite E
  have hd1 : 1 ≤ d := one_le_of_sq_modEq_one hm hd
  intro y
  dsimp only
  rcases eq_or_ne y 0 with rfl | hy
  · simp [zero_pow (by omega : d ≠ 0)]
  · rw [mul_pow, ← mul_assoc, ← pow_succ', hα, one_mul, ← pow_mul, ← sq]
    set M := 2 ^ Module.finrank (ZMod 2) E - 1
    have hpow : 8 ≤ 2 ^ Module.finrank (ZMod 2) E :=
      Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hm)
    have hM : 2 ≤ M := by omega
    have h1mod : 1 % M = 1 := Nat.mod_eq_of_lt (by omega)
    have hmod : d ^ 2 % M = 1 := by
      have hd' : d ^ 2 % M = 1 % M := hd
      rwa [h1mod] at hd'
    have hdiv : d ^ 2 = M * (d ^ 2 / M) + 1 := by
      have h := (Nat.div_add_mod (d ^ 2) M).symm
      omega
    have hyM : y ^ M = 1 := by
      dsimp only [M]
      rw [← card_eq_two_pow_finrank (E := E)]
      exact _root_.FiniteField.pow_card_sub_one_eq_one y hy
    rw [hdiv, pow_add, pow_mul, hyM, one_pow, one_mul, pow_one]

/-- Bundled permutation `Equiv.Perm E` defined by the involutive monomial `y ↦ α * y ^ d` when
`3 ≤ [E : 𝔽₂]`, `d ^ 2 ≡ 1 [MOD (2 ^ [E : 𝔽₂] - 1)]`, and `α ^ (d + 1) = 1`. -/
def monomialInvolutionPerm (hm : 3 ≤ Module.finrank (ZMod 2) E) {d : ℕ}
    (hd : d ^ 2 ≡ 1 [MOD (2 ^ Module.finrank (ZMod 2) E - 1)]) {α : E}
    (hα : α ^ (d + 1) = 1) : Equiv.Perm E :=
  (involutive_mul_pow_of_sq_modEq_one hm hd hα).toPerm (fun y : E ↦ α * y ^ d)

/-- Definitional unfolding of `monomialInvolutionPerm`. -/
theorem monomialInvolutionPerm_def (hm : 3 ≤ Module.finrank (ZMod 2) E) {d : ℕ}
    (hd : d ^ 2 ≡ 1 [MOD (2 ^ Module.finrank (ZMod 2) E - 1)]) {α : E}
    (hα : α ^ (d + 1) = 1) :
    monomialInvolutionPerm hm hd hα =
      (involutive_mul_pow_of_sq_modEq_one hm hd hα).toPerm (fun y : E ↦ α * y ^ d) := by
  rfl

@[simp, grind =]
theorem monomialInvolutionPerm_apply (hm : 3 ≤ Module.finrank (ZMod 2) E) {d : ℕ}
    (hd : d ^ 2 ≡ 1 [MOD (2 ^ Module.finrank (ZMod 2) E - 1)]) {α : E}
    (hα : α ^ (d + 1) = 1) (y : E) :
    monomialInvolutionPerm hm hd hα y = α * y ^ d := by
  rw [monomialInvolutionPerm_def, Function.Involutive.coe_toPerm]

/-- `monomialInvolutionPerm` is self-inverse (`π.symm = π`). -/
theorem monomialInvolutionPerm_symm (hm : 3 ≤ Module.finrank (ZMod 2) E) {d : ℕ}
    (hd : d ^ 2 ≡ 1 [MOD (2 ^ Module.finrank (ZMod 2) E - 1)]) {α : E}
    (hα : α ^ (d + 1) = 1) :
    (monomialInvolutionPerm hm hd hα).symm = monomialInvolutionPerm hm hd hα := by
  rw [monomialInvolutionPerm_def, Function.Involutive.toPerm_symm]

@[simp, grind =]
theorem monomialInvolutionPerm_symm_apply (hm : 3 ≤ Module.finrank (ZMod 2) E) {d : ℕ}
    (hd : d ^ 2 ≡ 1 [MOD (2 ^ Module.finrank (ZMod 2) E - 1)]) {α : E}
    (hα : α ^ (d + 1) = 1) (y : E) :
    (monomialInvolutionPerm hm hd hα).symm y = α * y ^ d := by
  rw [monomialInvolutionPerm_symm, monomialInvolutionPerm_apply]

/-- `monomialInvolutionPerm` is involutive on `E`. -/
theorem involutive_monomialInvolutionPerm (hm : 3 ≤ Module.finrank (ZMod 2) E) {d : ℕ}
    (hd : d ^ 2 ≡ 1 [MOD (2 ^ Module.finrank (ZMod 2) E - 1)]) {α : E}
    (hα : α ^ (d + 1) = 1) :
    Function.Involutive (monomialInvolutionPerm hm hd hα) := by
  rw [monomialInvolutionPerm_def]
  exact (involutive_mul_pow_of_sq_modEq_one hm hd hα).toPerm_involutive

/-- Any three monomial involution permutations `πᵢ(y) = αᵢ * y ^ d` (`i = 1, 2, 3`) over `E` with
`3 ≤ [E : 𝔽₂]`, `d ^ 2 ≡ 1 [MOD (2 ^ [E : 𝔽₂] - 1)]`, `αᵢ ^ (d + 1) = 1`, and
`(α₁ + α₂ + α₃) ^ (d + 1) = 1` satisfy property `(𝒜_m)`. -/
theorem satisfiesPropertyAm_monomialInvolutionPerm (hm : 3 ≤ Module.finrank (ZMod 2) E) {d : ℕ}
    (hd : d ^ 2 ≡ 1 [MOD (2 ^ Module.finrank (ZMod 2) E - 1)])
    {α₁ α₂ α₃ : E} (hα₁ : α₁ ^ (d + 1) = 1) (hα₂ : α₂ ^ (d + 1) = 1)
    (hα₃ : α₃ ^ (d + 1) = 1) (hα₄ : (α₁ + α₂ + α₃) ^ (d + 1) = 1) :
    SatisfiesPropertyAm
      (monomialInvolutionPerm hm hd hα₁)
      (monomialInvolutionPerm hm hd hα₂)
      (monomialInvolutionPerm hm hd hα₃) := by
  refine ⟨monomialInvolutionPerm hm hd hα₄, fun y ↦ ?_, fun y ↦ ?_⟩
  · simp only [monomialInvolutionPerm_apply]
    ring
  · simp only [monomialInvolutionPerm_symm_apply]
    ring

/-- Monomial involution construction of pairwise distinct `(𝒜_m)` triples: for `3 ≤ [E : 𝔽₂]`,
`d ^ 2 ≡ 1 [MOD (2 ^ [E : 𝔽₂] - 1)]`, and pairwise distinct `α₁, α₂, α₃ : E` satisfying
`α₁ ^ (d + 1) = 1`, `α₂ ^ (d + 1) = 1`, `α₃ ^ (d + 1) = 1`, and `(α₁ + α₂ + α₃) ^ (d + 1) = 1`,
the four monomial permutations `π₁, π₂, π₃, π₄` (`π₄ = π₁ + π₂ + π₃`) are pairwise distinct
involutions and `π₁, π₂, π₃` satisfy `SatisfiesPropertyAm`. -/
theorem monomialInvolutionPerm_satisfiesPropertyAm (hm : 3 ≤ Module.finrank (ZMod 2) E) {d : ℕ}
    (hd : d ^ 2 ≡ 1 [MOD (2 ^ Module.finrank (ZMod 2) E - 1)])
    {α₁ α₂ α₃ : E} (h12 : α₁ ≠ α₂) (h13 : α₁ ≠ α₃) (h23 : α₂ ≠ α₃)
    (hα₁ : α₁ ^ (d + 1) = 1) (hα₂ : α₂ ^ (d + 1) = 1)
    (hα₃ : α₃ ^ (d + 1) = 1) (hα₄ : (α₁ + α₂ + α₃) ^ (d + 1) = 1) :
    let π₁ := monomialInvolutionPerm hm hd hα₁
    let π₂ := monomialInvolutionPerm hm hd hα₂
    let π₃ := monomialInvolutionPerm hm hd hα₃
    let π₄ := monomialInvolutionPerm hm hd hα₄
    Function.Involutive π₁ ∧ Function.Involutive π₂ ∧ Function.Involutive π₃ ∧
      Function.Involutive π₄ ∧ List.Pairwise (· ≠ ·) [π₁, π₂, π₃, π₄] ∧
      SatisfiesPropertyAm π₁ π₂ π₃ := by
  have : CharP E 2 := charP_two
  dsimp only
  refine ⟨involutive_monomialInvolutionPerm hm hd hα₁,
    involutive_monomialInvolutionPerm hm hd hα₂,
    involutive_monomialInvolutionPerm hm hd hα₃,
    involutive_monomialInvolutionPerm hm hd hα₄, ?_,
    satisfiesPropertyAm_monomialInvolutionPerm hm hd hα₁ hα₂ hα₃ hα₄⟩
  have heval : ∀ {a b : E} (ha : a ^ (d + 1) = 1) (hb : b ^ (d + 1) = 1),
      monomialInvolutionPerm hm hd ha = monomialInvolutionPerm hm hd hb → a = b := by
    intro a b ha hb heq
    have h1 := DFunLike.congr_fun heq 1
    simpa only [monomialInvolutionPerm_apply, one_pow, mul_one] using h1
  have h14 : α₁ ≠ α₁ + α₂ + α₃ := by
    intro h
    apply h23
    have h0 : α₂ + α₃ = 0 := by linear_combination -h
    exact CharTwo.add_eq_zero.mp h0
  have h24 : α₂ ≠ α₁ + α₂ + α₃ := by
    intro h
    apply h13
    have h0 : α₁ + α₃ = 0 := by linear_combination -h
    exact CharTwo.add_eq_zero.mp h0
  have h34 : α₃ ≠ α₁ + α₂ + α₃ := by
    intro h
    apply h12
    have h0 : α₁ + α₂ = 0 := by linear_combination -h
    exact CharTwo.add_eq_zero.mp h0
  refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
    List.pairwise_cons.mpr ⟨by simp, List.Pairwise.nil⟩⟩⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun h ↦ h12 (heval hα₁ hα₂ h), fun h ↦ h13 (heval hα₁ hα₃ h),
      fun h ↦ h14 (heval hα₁ hα₄ h)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨fun h ↦ h23 (heval hα₂ hα₃ h), fun h ↦ h24 (heval hα₂ hα₄ h)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    exact fun h ↦ h34 (heval hα₃ hα₄ h)

/-- Pointwise four-way cancellation of Maiorana–McFarland Boolean bent components constructed from
a monomial `(𝒜_m)` quadruple `π₁, π₂, π₃, π₄` (`π₄ = π₁ + π₂ + π₃`) and trace monomials
`hᵢ(y) = Tr(αᵢ * y ^ k)` where `α₄ = α₁ + α₂ + α₃`. -/
theorem maioranaMcFarland_monomialInvolutionPerm_sum_eq_zero
    (hm : 3 ≤ Module.finrank (ZMod 2) E) {d : ℕ}
    (hd : d ^ 2 ≡ 1 [MOD (2 ^ Module.finrank (ZMod 2) E - 1)])
    {α₁ α₂ α₃ : E} (hα₁ : α₁ ^ (d + 1) = 1) (hα₂ : α₂ ^ (d + 1) = 1)
    (hα₃ : α₃ ^ (d + 1) = 1) (hα₄ : (α₁ + α₂ + α₃) ^ (d + 1) = 1)
    (k : ℕ) (x y : E) :
    let π₁ := monomialInvolutionPerm hm hd hα₁
    let π₂ := monomialInvolutionPerm hm hd hα₂
    let π₃ := monomialInvolutionPerm hm hd hα₃
    let π₄ := monomialInvolutionPerm hm hd hα₄
    (Algebra.trace (ZMod 2) E (x * π₁ y) + Algebra.trace (ZMod 2) E (α₁ * y ^ k)) +
      (Algebra.trace (ZMod 2) E (x * π₂ y) + Algebra.trace (ZMod 2) E (α₂ * y ^ k)) +
      (Algebra.trace (ZMod 2) E (x * π₃ y) + Algebra.trace (ZMod 2) E (α₃ * y ^ k)) +
      (Algebra.trace (ZMod 2) E (x * π₄ y) +
        Algebra.trace (ZMod 2) E ((α₁ + α₂ + α₃) * y ^ k)) = 0 := by
  have : CharP E 2 := charP_two
  dsimp only
  simp only [monomialInvolutionPerm_apply]
  have hsum :
      (x * (α₁ * y ^ d) + α₁ * y ^ k) + (x * (α₂ * y ^ d) + α₂ * y ^ k) +
          (x * (α₃ * y ^ d) + α₃ * y ^ k) +
          (x * ((α₁ + α₂ + α₃) * y ^ d) + (α₁ + α₂ + α₃) * y ^ k) = 0 := by
    have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
    linear_combination (α₁ * x * y ^ d + α₂ * x * y ^ d + α₃ * x * y ^ d +
      α₁ * y ^ k + α₂ * y ^ k + α₃ * y ^ k) * h2
  rw [← map_add, ← map_add, ← map_add, ← map_add, ← map_add, ← map_add, ← map_add, hsum,
    map_zero]

/-- General inverse-sum identity along monomial involutions: for any `k : ℕ` such that
`α₁ ^ (k + 1) + α₂ ^ (k + 1) + α₃ ^ (k + 1) + (α₁ + α₂ + α₃) ^ (k + 1) = 0` in `E`, setting
`hᵢ(y) = Tr(αᵢ * y ^ k)` gives `h₁(π₁⁻¹(y)) + h₂(π₂⁻¹(y)) + h₃(π₃⁻¹(y)) + h₄(π₄⁻¹(y)) = 0`
for all `y : E`. -/
theorem trace_monomialInvolutionPerm_symm_sum_eq_zero_of_pow_sum_eq_zero
    (hm : 3 ≤ Module.finrank (ZMod 2) E) {d : ℕ}
    (hd : d ^ 2 ≡ 1 [MOD (2 ^ Module.finrank (ZMod 2) E - 1)])
    {α₁ α₂ α₃ : E} (hα₁ : α₁ ^ (d + 1) = 1) (hα₂ : α₂ ^ (d + 1) = 1)
    (hα₃ : α₃ ^ (d + 1) = 1) (hα₄ : (α₁ + α₂ + α₃) ^ (d + 1) = 1)
    {k : ℕ} (hk : α₁ ^ (k + 1) + α₂ ^ (k + 1) + α₃ ^ (k + 1) + (α₁ + α₂ + α₃) ^ (k + 1) = 0)
    (y : E) :
    Algebra.trace (ZMod 2) E (α₁ * ((monomialInvolutionPerm hm hd hα₁).symm y) ^ k) +
      Algebra.trace (ZMod 2) E (α₂ * ((monomialInvolutionPerm hm hd hα₂).symm y) ^ k) +
      Algebra.trace (ZMod 2) E (α₃ * ((monomialInvolutionPerm hm hd hα₃).symm y) ^ k) +
      Algebra.trace (ZMod 2) E
        ((α₁ + α₂ + α₃) * ((monomialInvolutionPerm hm hd hα₄).symm y) ^ k) = 0 := by
  simp only [monomialInvolutionPerm_symm_apply, mul_pow, ← mul_assoc, ← pow_succ', ← map_add,
    ← add_mul, hk, zero_mul, map_zero]

/-- Specialization of `trace_monomialInvolutionPerm_symm_sum_eq_zero_of_pow_sum_eq_zero` when each
`αᵢ` (`i = 1, 2, 3, 4`) is a `(k + 1)`-st root of unity in `E`. -/
theorem trace_monomialInvolutionPerm_symm_sum_eq_zero_of_pow_eq_one
    (hm : 3 ≤ Module.finrank (ZMod 2) E) {d : ℕ}
    (hd : d ^ 2 ≡ 1 [MOD (2 ^ Module.finrank (ZMod 2) E - 1)])
    {α₁ α₂ α₃ : E} (hα₁ : α₁ ^ (d + 1) = 1) (hα₂ : α₂ ^ (d + 1) = 1)
    (hα₃ : α₃ ^ (d + 1) = 1) (hα₄ : (α₁ + α₂ + α₃) ^ (d + 1) = 1)
    {k : ℕ} (hk₁ : α₁ ^ (k + 1) = 1) (hk₂ : α₂ ^ (k + 1) = 1)
    (hk₃ : α₃ ^ (k + 1) = 1) (hk₄ : (α₁ + α₂ + α₃) ^ (k + 1) = 1) (y : E) :
    Algebra.trace (ZMod 2) E (α₁ * ((monomialInvolutionPerm hm hd hα₁).symm y) ^ k) +
      Algebra.trace (ZMod 2) E (α₂ * ((monomialInvolutionPerm hm hd hα₂).symm y) ^ k) +
      Algebra.trace (ZMod 2) E (α₃ * ((monomialInvolutionPerm hm hd hα₃).symm y) ^ k) +
      Algebra.trace (ZMod 2) E
        ((α₁ + α₂ + α₃) * ((monomialInvolutionPerm hm hd hα₄).symm y) ^ k) = 0 := by
  have : CharP E 2 := charP_two
  refine trace_monomialInvolutionPerm_symm_sum_eq_zero_of_pow_sum_eq_zero hm hd hα₁ hα₂ hα₃ hα₄
    ?_ y
  rw [hk₁, hk₂, hk₃, hk₄, CharTwo.add_self_eq_zero, zero_add, CharTwo.add_self_eq_zero]

/-- Specialization of `trace_monomialInvolutionPerm_symm_sum_eq_zero_of_pow_eq_one` at `k = d`:
for `hᵢ(y) = Tr(αᵢ * y ^ d)` (`i = 1, 2, 3, 4`),
`h₁(π₁⁻¹(y)) + h₂(π₂⁻¹(y)) + h₃(π₃⁻¹(y)) + h₄(π₄⁻¹(y)) = 0` for all `y : E`. -/
theorem trace_monomialInvolutionPerm_symm_sum_eq_zero
    (hm : 3 ≤ Module.finrank (ZMod 2) E) {d : ℕ}
    (hd : d ^ 2 ≡ 1 [MOD (2 ^ Module.finrank (ZMod 2) E - 1)])
    {α₁ α₂ α₃ : E} (hα₁ : α₁ ^ (d + 1) = 1) (hα₂ : α₂ ^ (d + 1) = 1)
    (hα₃ : α₃ ^ (d + 1) = 1) (hα₄ : (α₁ + α₂ + α₃) ^ (d + 1) = 1) (y : E) :
    Algebra.trace (ZMod 2) E (α₁ * ((monomialInvolutionPerm hm hd hα₁).symm y) ^ d) +
      Algebra.trace (ZMod 2) E (α₂ * ((monomialInvolutionPerm hm hd hα₂).symm y) ^ d) +
      Algebra.trace (ZMod 2) E (α₃ * ((monomialInvolutionPerm hm hd hα₃).symm y) ^ d) +
      Algebra.trace (ZMod 2) E
        ((α₁ + α₂ + α₃) * ((monomialInvolutionPerm hm hd hα₄).symm y) ^ d) = 0 :=
  trace_monomialInvolutionPerm_symm_sum_eq_zero_of_pow_eq_one
    hm hd hα₁ hα₂ hα₃ hα₄ hα₁ hα₂ hα₃ hα₄ y

/-- Intended-domain existence of pairwise distinct monomial involutions satisfying property
`(𝒜_m)` on every finite field `E` over `𝔽₂` of degree `[E : 𝔽₂] ≥ 3` (taking `d = 2 ^ [E : 𝔽₂] - 2`
and `α₁ = 1, α₂ = a, α₃ = a ^ d` for a multiplicative generator `a` of `Eˣ`). -/
theorem exists_monomialInvolutionPerm_satisfiesPropertyAm (hm : 3 ≤ Module.finrank (ZMod 2) E) :
    ∃ (d : ℕ) (hd : d ^ 2 ≡ 1 [MOD (2 ^ Module.finrank (ZMod 2) E - 1)])
      (α₁ α₂ α₃ : E) (hα₁ : α₁ ^ (d + 1) = 1) (hα₂ : α₂ ^ (d + 1) = 1)
      (hα₃ : α₃ ^ (d + 1) = 1) (hα₄ : (α₁ + α₂ + α₃) ^ (d + 1) = 1),
      α₁ ≠ α₂ ∧ α₁ ≠ α₃ ∧ α₂ ≠ α₃ ∧
        List.Pairwise (· ≠ ·)
          [monomialInvolutionPerm hm hd hα₁, monomialInvolutionPerm hm hd hα₂,
            monomialInvolutionPerm hm hd hα₃, monomialInvolutionPerm hm hd hα₄] ∧
        SatisfiesPropertyAm
          (monomialInvolutionPerm hm hd hα₁)
          (monomialInvolutionPerm hm hd hα₂)
          (monomialInvolutionPerm hm hd hα₃) := by
  classical
  let _ := Fintype.ofFinite E
  have : CharP E 2 := charP_two
  set n := Module.finrank (ZMod 2) E
  have hpow : 8 ≤ 2 ^ n :=
    Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hm)
  have hsq : (2 ^ n - 2) ^ 2 = 1 + (2 ^ n - 1) * (2 ^ n - 3) := by
    zify [show 1 ≤ 2 ^ n by omega, show 2 ≤ 2 ^ n by omega, show 3 ≤ 2 ^ n by omega]
    ring
  set M := 2 ^ n - 1
  set d := 2 ^ n - 2
  have hd_succ : d + 1 = M := by omega
  have hd_mod : d ^ 2 ≡ 1 [MOD M] := by
    change (2 ^ n - 2) ^ 2 % M = 1 % M
    rw [hsq, Nat.add_mul_mod_self_left]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  have hord : orderOf g = M := by
    rw [← Nat.card_zpowers g,
      (Subgroup.eq_top_iff' (Subgroup.zpowers g)).mpr hg, Subgroup.card_top,
      Nat.card_eq_fintype_card, Fintype.card_units, card_eq_two_pow_finrank (E := E)]
  have hord7 : 7 ≤ orderOf g := by omega
  have hgM : g ^ M = 1 := hord ▸ pow_orderOf_eq_one g
  have hgd_inv : g ^ d = g⁻¹ := by
    refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← pow_succ', hd_succ, hgM]
  let α₁ : E := 1
  let α₂ : E := (g : E)
  let α₃ : E := (g : E) ^ d
  have hpowM : ∀ {x : E}, x ≠ 0 → x ^ (d + 1) = 1 := by
    intro x hx
    rw [hd_succ]
    dsimp only [M]
    rw [← card_eq_two_pow_finrank (E := E)]
    exact _root_.FiniteField.pow_card_sub_one_eq_one x hx
  have hα₁ : α₁ ^ (d + 1) = 1 := one_pow (d + 1)
  have hα₂ : α₂ ^ (d + 1) = 1 := hpowM (Units.ne_zero g)
  have hα₃ : α₃ ^ (d + 1) = 1 := hpowM (pow_ne_zero d (Units.ne_zero g))
  have h12 : α₁ ≠ α₂ := by
    intro h
    have hg1 : g = 1 := Units.ext h.symm
    rw [hg1, orderOf_one] at hord7
    omega
  have h13 : α₁ ≠ α₃ := by
    intro h
    have hginv : g⁻¹ = 1 := by
      apply Units.ext
      rw [← hgd_inv, Units.val_pow_eq_pow_val]
      exact h.symm
    have hg1 : g = 1 := inv_eq_one.mp hginv
    rw [hg1, orderOf_one] at hord7
    omega
  have h23 : α₂ ≠ α₃ := by
    intro h
    have hgg : g = g⁻¹ := by
      apply Units.ext
      rw [← hgd_inv, Units.val_pow_eq_pow_val]
      exact h
    have hg2 : g ^ 2 = 1 := by
      rw [sq]
      nth_rw 2 [hgg]
      exact mul_inv_cancel g
    have hle : orderOf g ≤ 2 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hg2)
    omega
  have hα₄0 : α₁ + α₂ + α₃ ≠ 0 := by
    intro hsum
    have hinv_val : α₃ = ((g⁻¹ : Eˣ) : E) := by
      dsimp only [α₃]
      rw [← Units.val_pow_eq_pow_val, hgd_inv]
    have hquad : 1 + (g : E) + (g : E) ^ 2 = 0 := by
      have hm1 := congrArg (fun z : E ↦ z * (g : E)) hsum
      dsimp only [α₁, α₂] at hm1
      rw [hinv_val, Units.val_inv_eq_inv_val, zero_mul, add_mul, add_mul, one_mul,
        inv_mul_cancel₀ (Units.ne_zero g), ← sq] at hm1
      linear_combination hm1
    have hcube1 : (1 : E) + (g : E) ^ 3 = 0 := by
      have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
      linear_combination (1 + (g : E)) * hquad - ((g : E) + (g : E) ^ 2) * h2
    have hg3 : g ^ 3 = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact (CharTwo.add_eq_zero.mp hcube1).symm
    have hle : orderOf g ≤ 3 := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hg3)
    omega
  have hα₄ : (α₁ + α₂ + α₃) ^ (d + 1) = 1 := hpowM hα₄0
  have hmain := monomialInvolutionPerm_satisfiesPropertyAm hm hd_mod h12 h13 h23 hα₁ hα₂ hα₃ hα₄
  exact ⟨d, hd_mod, α₁, α₂, α₃, hα₁, hα₂, hα₃, hα₄, h12, h13, h23, hmain.2.2.2.2.1,
    hmain.2.2.2.2.2⟩

end PropertyAmAndMonomialInvolutions

/-- Concrete non-vacuity witness on `𝔽₈ = GaloisField 2 3`: there exist four pairwise distinct
involutive monomial permutations on `GaloisField 2 3` whose first three form a property `(𝒜_m)`
triple with fourth permutation equal to their sum. -/
theorem exists_monomialInvolutionPerm_galoisField_two_three :
    ∃ π₁ π₂ π₃ π₄ : Equiv.Perm (GaloisField 2 3),
      Function.Involutive π₁ ∧ Function.Involutive π₂ ∧ Function.Involutive π₃ ∧
        Function.Involutive π₄ ∧ List.Pairwise (· ≠ ·) [π₁, π₂, π₃, π₄] ∧
        SatisfiesPropertyAm π₁ π₂ π₃ := by
  have hm : 3 ≤ Module.finrank (ZMod 2) (GaloisField 2 3) := by
    rw [GaloisField.finrank 2 (by decide : 3 ≠ 0)]
  obtain ⟨d, hd, α₁, α₂, α₃, hα₁, hα₂, hα₃, hα₄, h12, h13, h23, _, _⟩ :=
    exists_monomialInvolutionPerm_satisfiesPropertyAm (E := GaloisField 2 3) hm
  have hmain := monomialInvolutionPerm_satisfiesPropertyAm hm hd h12 h13 h23 hα₁ hα₂ hα₃ hα₄
  exact ⟨_, _, _, _, hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1,
    hmain.2.2.2.2.2⟩


end Papers.arxiv_2402_05677
