module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, "Completeness of Finitely
   Weighted Kleene Algebra With Tests", arXiv:2407.07570, https://arxiv.org/abs/2407.07570, DOI:
   https://doi.org/10.1007/978-3-031-62687-6_14. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07570.GuardedStrings

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice

/-!
# Guarded Formal Power Series and Lemma 1 (`lem:Lan-sound`)

This module formalizes guarded formal power series `S⟨⟨Σ_Φ*⟩⟩`, rational guarded formal power
series `S^{rat}⟨⟨Σ_Φ*⟩⟩`, Lemma 1 (`lem:Lan-sound`), the standard guarded language interpretation
`𝒢`, and the injective pushforward `liftGuarded : S⟨⟨Σ_Φ*⟩⟩ → S⟨⟨(Σ ∪ Λ)*⟩⟩` from Section 4.1
(`main.tex:246-288`) of Igor Sedlár, *Completeness of Finitely Weighted Kleene Algebra With Tests*
(`arXiv:2407.07570`).

## Main definitions

* `GuardedSeries α Φ S`, `RationalGuardedSeries α Φ S`: guarded formal power series `S⟨⟨Σ_Φ*⟩⟩`
  and rational guarded formal power series `S^{rat}⟨⟨Σ_Φ*⟩⟩` (`main.tex:246-257`).
* `stdGuardedLang`, `stdGuardedLangRat`, `RationalGuardedSeriesValid`: standard guarded language
  interpretation `𝒢` (`main.tex:267-287`) and validity `S^{rat}⟨⟨Σ_Φ*⟩⟩ ⊨ e ≈ f`.
* `liftGuarded`: injective embedding of guarded series into `FPS (α ⊕ Lit Φ) S`.

## Main results

* `GuardedSeries.kleeneSAlgebraWithTestsOfIdem`,
  `RationalGuardedSeries.kleeneSAlgebraWithTestsOfIdem` (**Lemma 1**, `lem:Lan-sound`,
  `main.tex:262-264`): `S⟨⟨Σ_Φ*⟩⟩` and `S^{rat}⟨⟨Σ_Φ*⟩⟩` are Kleene `S`-algebras with tests for
  every finite additively idempotent copo-semiring `S` (in particular every finite copi-semiring).
* `liftGuarded_injective`, `liftGuarded_single`, `liftGuarded_one`: faithfulness of `liftGuarded`.
-/

public section

namespace Papers.arxiv_2407_07570

open scoped Computability

/-! ### Guarded Formal Power Series `S⟨⟨Σ_Φ*⟩⟩` (`main.tex:246-265`) -/

/-- A guarded formal power series `r : GuardedString α Φ → S` (`main.tex:247`). -/
@[ext]
structure GuardedSeries (α Φ S : Type*) where
  /-- Coefficient `r(σ)` of a guarded string `σ`. -/
  coeff : GuardedString α Φ → S

namespace GuardedSeries

section Semiring

variable {α Φ S : Type*} [CopoSemiring S]

/-- Zero guarded formal power series `0` (`main.tex:250`). -/
@[expose] def zero : GuardedSeries α Φ S := ⟨fun _ ↦ 0⟩

/-- Unit guarded formal power series `1` (`main.tex:249`). -/
@[expose] def one : GuardedSeries α Φ S := ⟨fun σ ↦ if σ.steps = [] then 1 else 0⟩

/-- Pointwise addition `(r₁ + r₂)(σ) = r₁(σ) + r₂(σ)` (`main.tex:251`). -/
@[expose] def add (r₁ r₂ : GuardedSeries α Φ S) : GuardedSeries α Φ S :=
  ⟨fun σ ↦ r₁.coeff σ + r₂.coeff σ⟩

/-- Fusion-product convolution `(r₁ · r₂)(σ) = ∑_{σ = v₁ ⋄ v₂} r₁(v₁) · r₂(v₂)`
(`main.tex:252`). -/
@[expose] def mul (r₁ r₂ : GuardedSeries α Φ S) : GuardedSeries α Φ S :=
  ⟨fun σ ↦ ∑ k ∈ Finset.range (σ.steps.length + 1),
    r₁.coeff (σ.takePrefix k) * r₂.coeff (σ.dropSuffix k)⟩

/-- Right scalar multiplication `(r ⊙ s)(σ) = r(σ) · s` (`main.tex:253`). -/
@[expose] def smulRight (r : GuardedSeries α Φ S) (s : S) : GuardedSeries α Φ S :=
  ⟨fun σ ↦ r.coeff σ * s⟩

/-- Single guarded-string monomial `s · σ`. -/
noncomputable def single (σ : GuardedString α Φ) (s : S) : GuardedSeries α Φ S :=
  ⟨fun τ ↦ by classical exact if τ = σ then s else 0⟩

/-- Characteristic test series `1_K` for a set of `Φ`-atoms `K ⊆ At(Φ)` (`main.tex:260`). -/
noncomputable def testSeries (K : Set (Atom Φ)) : GuardedSeries α Φ S :=
  ⟨fun σ ↦ by classical exact if σ.steps = [] ∧ σ.head ∈ K then 1 else 0⟩

/-- Predicate identifying the Boolean subalgebra `{ 1_K | K ⊆ At(Φ) }` (`main.tex:260`). -/
@[expose] def IsTest (r : GuardedSeries α Φ S) : Prop :=
  ∃ K : Set (Atom Φ), r = testSeries K

/-- Boolean complement on test series `1_K ↦ 1_{At(Φ) \ K}` (`main.tex:260`). -/
noncomputable def testCompl (r : GuardedSeries α Φ S) : GuardedSeries α Φ S :=
  ⟨fun σ ↦ by classical exact if σ.steps = [] ∧ r.coeff σ = 0 then 1 else 0⟩

/-- Associativity of guarded-series multiplication. -/
theorem mul_assoc_coeff (r₁ r₂ r₃ : GuardedSeries α Φ S) (σ : GuardedString α Φ) :
    (mul (mul r₁ r₂) r₃).coeff σ = (mul r₁ (mul r₂ r₃)).coeff σ := by
  classical
  let T : Finset (ℕ × ℕ) :=
    (Finset.range (σ.steps.length + 1) ×ˢ Finset.range (σ.steps.length + 1)).filter
      fun p ↦ p.1 ≤ p.2
  let f : ℕ × ℕ → S := fun p ↦
    r₁.coeff (σ.takePrefix p.1) * r₂.coeff ((σ.takePrefix p.2).dropSuffix p.1) *
      r₃.coeff (σ.dropSuffix p.2)
  have hLHS : (mul (mul r₁ r₂) r₃).coeff σ = ∑ p ∈ T, f p := by
    simp only [mul, Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun s ↦ (s.2, s.1)) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_range, GuardedString.takePrefix_steps] at hs
      have hlen : (σ.steps.take s.1).length = s.1 := List.length_take_of_le (by omega)
      rw [hlen] at hs
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro s₁ _ s₂ _ h
      have h1 : s₁.2 = s₂.2 := congrArg Prod.fst h
      have h2 : s₁.1 = s₂.1 := congrArg Prod.snd h
      cases s₁; cases s₂; simp_all only
    · intro p hp
      simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨⟨p.2, p.1⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, GuardedString.takePrefix_steps]
      have hlen : (σ.steps.take p.2).length = p.2 := List.length_take_of_le (by omega)
      rw [hlen]
      omega
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_range, GuardedString.takePrefix_steps] at hs
      have hlen : (σ.steps.take s.1).length = s.1 := List.length_take_of_le (by omega)
      rw [hlen] at hs
      simp only [f, GuardedString.takePrefix_takePrefix σ (Nat.le_of_lt_succ hs.2)]
  have hRHS : (mul r₁ (mul r₂ r₃)).coeff σ = ∑ p ∈ T, f p := by
    simp only [mul, Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun s ↦ (s.1, s.1 + s.2)) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_range, GuardedString.dropSuffix_steps,
        List.length_drop] at hs
      simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro s₁ _ s₂ _ h
      have h1 : s₁.1 = s₂.1 := congrArg Prod.fst h
      have h2 : s₁.1 + s₁.2 = s₂.1 + s₂.2 := congrArg Prod.snd h
      cases s₁; cases s₂
      dsimp only at h1 h2
      subst h1
      congr 1; omega
    · intro p hp
      simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨⟨p.1, p.2 - p.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range,
          GuardedString.dropSuffix_steps, List.length_drop]
        omega
      · ext
        · rfl
        · dsimp only; omega
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_range, GuardedString.dropSuffix_steps,
        List.length_drop] at hs
      simp only [f, mul_assoc, GuardedString.dropSuffix_dropSuffix]
      rw [GuardedString.dropSuffix_takePrefix σ (Nat.le_add_right s.1 s.2),
        Nat.add_sub_cancel_left]
  exact hLHS.trans hRHS.symm

instance : Semiring (GuardedSeries α Φ S) where
  zero := zero
  one := one
  add := add
  mul := mul
  add_assoc a b c := by ext σ; exact add_assoc _ _ _
  zero_add a := by ext σ; exact zero_add _
  add_zero a := by ext σ; exact add_zero _
  add_comm a b := by ext σ; exact add_comm _ _
  left_distrib a b c := by
    ext σ
    change ∑ k ∈ Finset.range (σ.steps.length + 1),
      a.coeff (σ.takePrefix k) * (b.coeff (σ.dropSuffix k) + c.coeff (σ.dropSuffix k)) = _
    simp only [mul_add, Finset.sum_add_distrib]
    rfl
  right_distrib a b c := by
    ext σ
    change ∑ k ∈ Finset.range (σ.steps.length + 1),
      (a.coeff (σ.takePrefix k) + b.coeff (σ.takePrefix k)) * c.coeff (σ.dropSuffix k) = _
    simp only [add_mul, Finset.sum_add_distrib]
    rfl
  zero_mul a := by
    ext σ
    change ∑ k ∈ Finset.range (σ.steps.length + 1), (0 : S) * a.coeff (σ.dropSuffix k) = 0
    simp only [zero_mul, Finset.sum_const_zero]
  mul_zero a := by
    ext σ
    change ∑ k ∈ Finset.range (σ.steps.length + 1), a.coeff (σ.takePrefix k) * (0 : S) = 0
    simp only [mul_zero, Finset.sum_const_zero]
  mul_assoc a b c := by ext σ; exact mul_assoc_coeff a b c σ
  one_mul a := by
    ext σ
    change ∑ k ∈ Finset.range (σ.steps.length + 1),
      (if (σ.takePrefix k).steps = [] then (1 : S) else 0) * a.coeff (σ.dropSuffix k) = a.coeff σ
    rw [Finset.sum_eq_single 0]
    · simp only [GuardedString.takePrefix_zero, GuardedString.ofAtom_steps, ↓reduceIte, one_mul,
        GuardedString.dropSuffix_zero]
    · intro k hk hne
      have hkpos : 0 < k := Nat.pos_of_ne_zero hne
      have hne' : (σ.takePrefix k).steps ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        simp only [GuardedString.takePrefix_steps, List.length_take, List.length_nil] at hlen
        have hkle : k ≤ σ.steps.length := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
        omega
      simp only [hne', ↓reduceIte, zero_mul]
    · intro h0; exact absurd (Finset.mem_range.2 (Nat.zero_lt_succ _)) h0
  mul_one a := by
    ext σ
    change ∑ k ∈ Finset.range (σ.steps.length + 1),
      a.coeff (σ.takePrefix k) * (if (σ.dropSuffix k).steps = [] then (1 : S) else 0) = a.coeff σ
    rw [Finset.sum_eq_single σ.steps.length]
    · simp only [GuardedString.dropSuffix_length, GuardedString.ofAtom_steps, ↓reduceIte, mul_one,
        GuardedString.takePrefix_length]
    · intro k hk hne
      have hklt : k < σ.steps.length :=
        lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.1 hk)) hne
      have hne' : (σ.dropSuffix k).steps ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        simp only [GuardedString.dropSuffix_steps, List.length_drop, List.length_nil] at hlen
        omega
      simp only [hne', ↓reduceIte, mul_zero]
    · intro hlen; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hlen
  nsmul k r := ⟨fun σ ↦ k • r.coeff σ⟩
  nsmul_zero r := by ext σ; exact zero_nsmul _
  nsmul_succ k r := by ext σ; exact succ_nsmul _ _
  npow n r := Nat.rec one (fun _ acc ↦ mul acc r) n
  npow_zero _ := rfl
  npow_succ _ _ := rfl

@[simp] theorem zero_coeff (σ : GuardedString α Φ) : (0 : GuardedSeries α Φ S).coeff σ = 0 := by rfl
@[simp] theorem one_coeff (σ : GuardedString α Φ) :
    (1 : GuardedSeries α Φ S).coeff σ = if σ.steps = [] then 1 else 0 := by rfl
@[simp] theorem add_coeff (r₁ r₂ : GuardedSeries α Φ S) (σ : GuardedString α Φ) :
    (r₁ + r₂).coeff σ = r₁.coeff σ + r₂.coeff σ := by rfl
@[simp] theorem mul_coeff (r₁ r₂ : GuardedSeries α Φ S) (σ : GuardedString α Φ) :
    (r₁ * r₂).coeff σ =
      ∑ k ∈ Finset.range (σ.steps.length + 1),
        r₁.coeff (σ.takePrefix k) * r₂.coeff (σ.dropSuffix k) := by rfl
@[simp] theorem smulRight_coeff (r : GuardedSeries α Φ S) (s : S) (σ : GuardedString α Φ) :
    (r.smulRight s).coeff σ = r.coeff σ * s := by rfl

/-- Coefficient of a monomial `single σ s` at `τ`. -/
theorem single_coeff (σ τ : GuardedString α Φ) (s : S) :
    (single σ s).coeff τ = by classical exact if τ = σ then s else 0 := by rfl

/-- Multiplication of two guarded monomials follows the partial fusion product `⋄`. -/
theorem single_mul_single (σ₁ σ₂ : GuardedString α Φ) (s₁ s₂ : S) :
    single σ₁ s₁ * single σ₂ s₂ =
      match σ₁.fusion σ₂ with
      | some σ => single σ (s₁ * s₂)
      | none => 0 := by
  classical
  ext τ
  rw [mul_coeff]
  cases hf : σ₁.fusion σ₂ with
  | none =>
    simp only [zero_coeff]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [single_coeff]
    by_cases h1 : τ.takePrefix k = σ₁
    · by_cases h2 : τ.dropSuffix k = σ₂
      · exfalso
        have hfus := GuardedString.fusion_takePrefix_dropSuffix τ k
        rw [h1, h2, hf] at hfus
        cases hfus
      · simp only [h2, ↓reduceIte, mul_zero]
    · simp only [h1, ↓reduceIte, zero_mul]
  | some σ =>
    simp only [single_coeff]
    have hsplit := GuardedString.eq_takePrefix_dropSuffix_of_fusion hf
    by_cases hτσ : τ = σ
    · rw [hτσ]
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single σ₁.steps.length]
      · simp only [← hsplit.2.1, ← hsplit.2.2, ↓reduceIte]
      · intro k hk hne
        by_cases h1 : σ.takePrefix k = σ₁
        · exfalso
          have hlen := congrArg (fun x : GuardedString α Φ ↦ x.steps.length) h1
          simp only [GuardedString.takePrefix_steps, List.length_take] at hlen
          have hklt : k ≤ σ.steps.length := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
          omega
        · simp only [h1, ↓reduceIte, zero_mul]
      · intro hm; exact absurd (Finset.mem_range.2 (by omega)) hm
    · simp only [hτσ, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases h1 : τ.takePrefix k = σ₁
      · by_cases h2 : τ.dropSuffix k = σ₂
        · exfalso
          have hfus := GuardedString.fusion_takePrefix_dropSuffix τ k
          rw [h1, h2, hf] at hfus
          exact hτσ (Option.some.inj hfus).symm
        · simp only [h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]

/-- Right scaling of a guarded monomial. -/
theorem single_smulRight (σ : GuardedString α Φ) (s t : S) :
    (single σ s).smulRight t = single σ (s * t) := by
  classical
  ext τ
  simp only [smulRight_coeff, single_coeff]
  split_ifs <;> simp only [zero_mul]

/-- Finite sum of `GuardedSeries` acts pointwise on coefficients. -/
theorem finset_sum_coeff {ι : Type*} (t : Finset ι) (f : ι → GuardedSeries α Φ S)
    (σ : GuardedString α Φ) :
    (∑ i ∈ t, f i).coeff σ = ∑ i ∈ t, (f i).coeff σ := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty, zero_coeff]
  | insert a t ha ih => simp only [Finset.sum_insert ha, add_coeff, ih]

/-- List sum of `GuardedSeries` acts pointwise on coefficients. -/
theorem list_sum_coeff (rs : List (GuardedSeries α Φ S)) (σ : GuardedString α Φ) :
    rs.sum.coeff σ = (rs.map (fun r ↦ r.coeff σ)).sum := by
  induction rs with
  | nil => simp only [List.sum_nil, zero_coeff, List.map_nil]
  | cons r rs ih => simp only [List.sum_cons, List.map_cons, add_coeff, ih]

/-- Left multiplication by a test series `testSeries K` filters on `σ.head ∈ K`. -/
theorem testSeries_mul_coeff (K : Set (Atom Φ)) (r : GuardedSeries α Φ S)
    (σ : GuardedString α Φ) :
    (testSeries K * r).coeff σ = by classical exact if σ.head ∈ K then r.coeff σ else 0 := by
  classical
  rw [mul_coeff, Finset.sum_eq_single 0]
  · simp only [GuardedString.takePrefix_zero, GuardedString.dropSuffix_zero, testSeries,
      GuardedString.ofAtom_steps, GuardedString.ofAtom_head, true_and]
    split_ifs <;> simp only [one_mul, zero_mul]
  · intro k hk hne
    have hkpos : 0 < k := Nat.pos_of_ne_zero hne
    have hne' : (σ.takePrefix k).steps ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [GuardedString.takePrefix_steps, List.length_take, List.length_nil] at hlen
      have hkle : k ≤ σ.steps.length := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
      omega
    simp only [testSeries, hne', false_and, ↓reduceIte, zero_mul]
  · intro h0; exact absurd (Finset.mem_range.2 (Nat.zero_lt_succ _)) h0

/-- Right multiplication by a test series `testSeries K` filters on `σ.tail ∈ K`. -/
theorem mul_testSeries_coeff (r : GuardedSeries α Φ S) (K : Set (Atom Φ))
    (σ : GuardedString α Φ) :
    (r * testSeries K).coeff σ = by classical exact if σ.tail ∈ K then r.coeff σ else 0 := by
  classical
  rw [mul_coeff, Finset.sum_eq_single σ.steps.length]
  · simp only [GuardedString.takePrefix_length, GuardedString.dropSuffix_length, testSeries,
      GuardedString.ofAtom_steps, GuardedString.ofAtom_head, true_and]
    split_ifs <;> simp only [mul_one, mul_zero]
  · intro k hk hne
    have hklt : k < σ.steps.length :=
      lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.1 hk)) hne
    have hne' : (σ.dropSuffix k).steps ≠ [] := by
      intro hnil
      have hlen := congrArg List.length hnil
      simp only [GuardedString.dropSuffix_steps, List.length_drop, List.length_nil] at hlen
      omega
    simp only [testSeries, hne', false_and, ↓reduceIte, mul_zero]
  · intro hm; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hm

/-- `testSeries ∅ = 0`. -/
theorem testSeries_empty : (testSeries (α := α) (S := S) (∅ : Set (Atom Φ))) = 0 := by
  classical
  ext σ; simp only [testSeries, Set.mem_empty_iff_false, and_false, ↓reduceIte, zero_coeff]

/-- `testSeries Set.univ = 1`. -/
theorem testSeries_univ : (testSeries (α := α) (S := S) (Set.univ : Set (Atom Φ))) = 1 := by
  classical
  ext σ; simp only [testSeries, Set.mem_univ, and_true, one_coeff]

/-- `testSeries K₁ + testSeries K₂ = testSeries (K₁ ∪ K₂)` when `S` is additively idempotent. -/
theorem testSeries_add (hidem : ∀ a : S, a + a = a) (K₁ K₂ : Set (Atom Φ)) :
    (testSeries (α := α) (S := S) K₁) + testSeries K₂ = testSeries (K₁ ∪ K₂) := by
  classical
  ext σ
  simp only [add_coeff, testSeries, Set.mem_union]
  by_cases hs : σ.steps = []
  · by_cases h1 : σ.head ∈ K₁ <;> by_cases h2 : σ.head ∈ K₂ <;>
      simp only [hs, h1, h2, and_self, and_false, or_true, or_false, ↓reduceIte,
        add_zero, zero_add, hidem 1]
  · simp only [hs, false_and, ↓reduceIte, add_zero]

/-- `testSeries K₁ * testSeries K₂ = testSeries (K₁ ∩ K₂)`. -/
theorem testSeries_mul (K₁ K₂ : Set (Atom Φ)) :
    (testSeries (α := α) (S := S) K₁) * testSeries K₂ = testSeries (K₁ ∩ K₂) := by
  classical
  ext σ
  rw [testSeries_mul_coeff]
  simp only [testSeries, Set.mem_inter_iff]
  by_cases h1 : σ.head ∈ K₁ <;> by_cases h2 : σ.head ∈ K₂ <;> by_cases hs : σ.steps = [] <;>
    simp only [h1, h2, hs, and_self, and_false, false_and, ↓reduceIte]

/-- `testCompl (testSeries K) = testSeries Kᶜ`. -/
theorem testCompl_testSeries (K : Set (Atom Φ)) :
    testCompl (testSeries (α := α) (S := S) K) = testSeries Kᶜ := by
  classical
  ext σ
  simp only [testCompl, testSeries, Set.mem_compl_iff]
  by_cases hs : σ.steps = []
  · by_cases h1 : (1 : S) = 0
    · split_ifs <;> simp only [h1]
    · by_cases hK : σ.head ∈ K
      · simp only [hs, hK, and_self, ↓reduceIte, h1, and_false, not_true_eq_false]
      · simp only [hs, hK, and_false, ↓reduceIte, and_self, not_false_eq_true]
  · simp only [hs, false_and, ↓reduceIte]

/-- A guarded polynomial has finite support (`main.tex:256`). -/
def IsPolynomial (r : GuardedSeries α Φ S) : Prop :=
  (Function.support r.coeff).Finite

/-- Monomials are polynomials. -/
theorem isPolynomial_single (σ : GuardedString α Φ) (s : S) : IsPolynomial (single σ s) := by
  classical
  refine (Set.finite_singleton σ).subset fun τ hτ ↦ ?_
  simp only [Function.mem_support, single_coeff] at hτ
  by_contra hne
  have hne' : τ ≠ σ := hne
  exact hτ (by simp only [hne', ↓reduceIte])

/-- `0` is a polynomial. -/
theorem isPolynomial_zero : IsPolynomial (0 : GuardedSeries α Φ S) := by
  have : Function.support (0 : GuardedSeries α Φ S).coeff = ∅ := by
    ext σ; simp only [Function.mem_support, zero_coeff, ne_eq, not_true_eq_false,
      Set.mem_empty_iff_false]
  rw [IsPolynomial, this]
  exact Set.finite_empty

/-- For finite `Φ`, every `testSeries K` is a polynomial. -/
theorem isPolynomial_testSeries [Finite Φ] (K : Set (Atom Φ)) :
    IsPolynomial (testSeries (α := α) (S := S) K) := by
  classical
  let _ : Fintype Φ := Fintype.ofFinite Φ
  have hfin : (Set.range (GuardedString.ofAtom (α := α) (Φ := Φ))).Finite := Set.finite_range _
  refine hfin.subset fun σ hσ ↦ ?_
  simp only [Function.mem_support, testSeries] at hσ
  by_cases hs : σ.steps = []
  · exact ⟨σ.head, GuardedString.ext rfl hs.symm⟩
  · exfalso; exact hσ (by simp only [hs, false_and, ↓reduceIte])

/-- For finite `Φ`, `1` is a polynomial. -/
theorem isPolynomial_one [Finite Φ] : IsPolynomial (1 : GuardedSeries α Φ S) := by
  rw [← testSeries_univ]
  exact isPolynomial_testSeries Set.univ

end Semiring

/-! ### Kleene `S`-Algebra With Tests on `GuardedSeries` & `RationalGuardedSeries` (`lem:Lan-sound`)
-/

section KleeneSAlgebraWithTests

variable {α Φ S : Type*} [CopoSemiring S] [Fintype S]

/-- Kleene star `r∗(σ) = ∑_{n ∈ ω} r^n(σ)` via `finSup` (`main.tex:254`). -/
noncomputable def kstar (r : GuardedSeries α Φ S) : GuardedSeries α Φ S :=
  ⟨fun σ ↦ finSup (fun n : ℕ ↦ (r ^ n).coeff σ)⟩

/-- Coefficient of `kstar r` at `σ`. -/
theorem kstar_coeff (r : GuardedSeries α Φ S) (σ : GuardedString α Φ) :
    (kstar r).coeff σ = finSup (fun n : ℕ ↦ (r ^ n).coeff σ) := by rfl

/-- `GuardedSeries α Φ S` is a Kleene `S`-algebra with tests for every finite additively idempotent
copo-semiring `S` (`main.tex:260-264`). -/
@[expose, instance_reducible]
noncomputable def kleeneSAlgebraWithTestsOfIdem (hidem : ∀ a : S, a + a = a) :
    KleeneSAlgebraWithTests S (GuardedSeries α Φ S) where
  toSemiring := inferInstance
  le r₁ r₂ := ∀ σ, r₁.coeff σ ≤ r₂.coeff σ
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ σ := (h₁ σ).trans (h₂ σ)
  le_antisymm _ _ h₁ h₂ := by ext σ; exact le_antisymm (h₁ σ) (h₂ σ)
  sup := (· + ·)
  le_sup_left a b σ := copo_le_add_right (a.coeff σ) (b.coeff σ)
  le_sup_right a b σ := copo_le_add_left (a.coeff σ) (b.coeff σ)
  sup_le _ _ _ ha hb σ := copo_add_le_of_idem hidem (ha σ) (hb σ)
  bot := 0
  bot_le _ _ := CopoSemiring.zero_le _
  add_eq_sup _ _ := rfl
  kstar := kstar
  one_le_kstar r σ := by
    rw [kstar_coeff]
    simpa only [pow_zero] using le_finSup (fun n : ℕ ↦ (r ^ n).coeff σ) 0
  mul_kstar_le_kstar r σ := by
    rw [mul_coeff, kstar_coeff]
    refine copo_sum_le_of_idem hidem fun k hk ↦ ?_
    rw [kstar_coeff, mul_finSup hidem]
    refine finSup_le hidem fun n ↦ ?_
    have hpow : (r ^ (n + 1)).coeff σ = (r * r ^ n).coeff σ := by rw [pow_succ']
    calc r.coeff (σ.takePrefix k) * (r ^ n).coeff (σ.dropSuffix k)
        ≤ (r * r ^ n).coeff σ := by
          rw [mul_coeff]
          exact copo_single_le_sum
            (f := fun j ↦ r.coeff (σ.takePrefix j) * (r ^ n).coeff (σ.dropSuffix j)) hk
      _ = (r ^ (n + 1)).coeff σ := hpow.symm
      _ ≤ finSup (fun m : ℕ ↦ (r ^ m).coeff σ) := le_finSup (fun m : ℕ ↦ (r ^ m).coeff σ) (n + 1)
  kstar_mul_le_kstar r σ := by
    rw [mul_coeff, kstar_coeff]
    refine copo_sum_le_of_idem hidem fun k hk ↦ ?_
    rw [kstar_coeff, finSup_mul hidem]
    refine finSup_le hidem fun n ↦ ?_
    have hpow : (r ^ (n + 1)).coeff σ = (r ^ n * r).coeff σ := by rw [pow_succ]
    calc (r ^ n).coeff (σ.takePrefix k) * r.coeff (σ.dropSuffix k)
        ≤ (r ^ n * r).coeff σ := by
          rw [mul_coeff]
          exact copo_single_le_sum
            (f := fun j ↦ (r ^ n).coeff (σ.takePrefix j) * r.coeff (σ.dropSuffix j)) hk
      _ = (r ^ (n + 1)).coeff σ := hpow.symm
      _ ≤ finSup (fun m : ℕ ↦ (r ^ m).coeff σ) := le_finSup (fun m : ℕ ↦ (r ^ m).coeff σ) (n + 1)
  mul_kstar_le_self r z h σ := by
    have hpow : ∀ n : ℕ, ∀ τ, (z * r ^ n).coeff τ ≤ z.coeff τ := by
      intro n
      induction n with
      | zero => intro τ; rw [pow_zero, mul_one]
      | succ n ih =>
        intro τ
        calc (z * r ^ (n + 1)).coeff τ = ((z * r ^ n) * r).coeff τ := by rw [pow_succ, mul_assoc]
          _ ≤ (z * r).coeff τ := by
            rw [mul_coeff, mul_coeff]
            exact copo_sum_le_sum fun k _ ↦ copo_mul_le_mul (ih (τ.takePrefix k)) le_rfl
          _ ≤ z.coeff τ := h τ
    rw [mul_coeff]
    refine copo_sum_le_of_idem hidem fun k hk ↦ ?_
    rw [kstar_coeff, mul_finSup hidem]
    refine finSup_le hidem fun n ↦ ?_
    have h1 : z.coeff (σ.takePrefix k) * (r ^ n).coeff (σ.dropSuffix k) ≤ (z * r ^ n).coeff σ := by
      rw [mul_coeff]
      exact copo_single_le_sum
        (f := fun j ↦ z.coeff (σ.takePrefix j) * (r ^ n).coeff (σ.dropSuffix j)) hk
    exact h1.trans (hpow n σ)
  kstar_mul_le_self r z h σ := by
    have hpow : ∀ n : ℕ, ∀ τ, (r ^ n * z).coeff τ ≤ z.coeff τ := by
      intro n
      induction n with
      | zero => intro τ; rw [pow_zero, one_mul]
      | succ n ih =>
        intro τ
        calc (r ^ (n + 1) * z).coeff τ = (r * (r ^ n * z)).coeff τ := by rw [pow_succ', mul_assoc]
          _ ≤ (r * z).coeff τ := by
            rw [mul_coeff, mul_coeff]
            exact copo_sum_le_sum fun k _ ↦ copo_mul_le_mul le_rfl (ih (τ.dropSuffix k))
          _ ≤ z.coeff τ := h τ
    rw [mul_coeff]
    refine copo_sum_le_of_idem hidem fun k hk ↦ ?_
    rw [kstar_coeff, finSup_mul hidem]
    refine finSup_le hidem fun n ↦ ?_
    have h1 : (r ^ n).coeff (σ.takePrefix k) * z.coeff (σ.dropSuffix k) ≤ (r ^ n * z).coeff σ := by
      rw [mul_coeff]
      exact copo_single_le_sum
        (f := fun j ↦ (r ^ n).coeff (σ.takePrefix j) * z.coeff (σ.dropSuffix j)) hk
    exact h1.trans (hpow n σ)
  sact := smulRight
  sact_add_left x y s := by ext σ; simp only [smulRight_coeff, add_coeff, add_mul]
  sact_zero_left s := by ext σ; simp only [smulRight_coeff, zero_coeff, zero_mul]
  sact_add_right x s t := by ext σ; simp only [smulRight_coeff, add_coeff, mul_add]
  sact_zero_right x := by ext σ; simp only [smulRight_coeff, zero_coeff, mul_zero]
  sact_one x := by ext σ; simp only [smulRight_coeff, mul_one]
  sact_mul x s t := by ext σ; simp only [smulRight_coeff, mul_assoc]
  mul_sact_eq_mul_right x y s := by
    ext σ
    simp only [smulRight_coeff, mul_coeff, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
  mul_sact_eq_mul_left x y s := by
    ext σ
    simp only [smulRight_coeff, mul_coeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, mul_comm (y.coeff (σ.dropSuffix k)) s, ← mul_assoc]
  one_sact_star_le s σ := by
    rw [smulRight_coeff, one_coeff, kstar_coeff]
    by_cases hs : σ.steps = []
    · simp only [hs, ↓reduceIte, one_mul]
      rw [← finSup_pow_eq_copoStar hidem s]
      refine finSup_mono hidem fun n ↦ ?_
      have hpow : ∀ m : ℕ, ((smulRight (1 : GuardedSeries α Φ S) s) ^ m) =
          (1 : GuardedSeries α Φ S).smulRight (s ^ m) := by
        intro m
        induction m with
        | zero =>
          ext τ
          simp only [pow_zero, smulRight_coeff, mul_one]
        | succ m ih =>
          rw [pow_succ, ih, pow_succ]
          ext τ
          rw [mul_coeff, Finset.sum_eq_single 0]
          · simp only [GuardedString.takePrefix_zero, GuardedString.dropSuffix_zero,
              smulRight_coeff, one_coeff, GuardedString.ofAtom_steps, ↓reduceIte, one_mul]
            split_ifs <;> simp only [one_mul, mul_zero, zero_mul]
          · intro k hk hne
            have hkpos : 0 < k := Nat.pos_of_ne_zero hne
            have hne' : (τ.takePrefix k).steps ≠ [] := by
              intro hnil
              have hlen := congrArg List.length hnil
              simp only [GuardedString.takePrefix_steps, List.length_take, List.length_nil] at hlen
              have hkle : k ≤ τ.steps.length := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
              omega
            simp only [smulRight_coeff, one_coeff, hne', ↓reduceIte, zero_mul]
          · intro h0; exact absurd (Finset.mem_range.2 (Nat.zero_lt_succ _)) h0
      rw [hpow n, smulRight_coeff, one_coeff]
      simp only [hs, ↓reduceIte, one_mul, le_refl]
    · simp only [hs, ↓reduceIte, zero_mul]
      exact CopoSemiring.zero_le _
  isTest := IsTest
  testCompl := testCompl
  isTest_zero := ⟨∅, testSeries_empty.symm⟩
  isTest_one := ⟨Set.univ, testSeries_univ.symm⟩
  isTest_add := by
    rintro a b ⟨K₁, rfl⟩ ⟨K₂, rfl⟩
    exact ⟨K₁ ∪ K₂, testSeries_add hidem K₁ K₂⟩
  isTest_mul := by
    rintro a b ⟨K₁, rfl⟩ ⟨K₂, rfl⟩
    exact ⟨K₁ ∩ K₂, testSeries_mul K₁ K₂⟩
  isTest_compl := by
    rintro a ⟨K, rfl⟩
    exact ⟨Kᶜ, testCompl_testSeries K⟩
  test_le_one := by
    rintro a ⟨K, rfl⟩ σ
    classical
    simp only [testSeries, one_coeff]
    by_cases hs : σ.steps = []
    · by_cases hK : σ.head ∈ K
      · simp only [hs, hK, and_self, ↓reduceIte, le_refl]
      · simp only [hs, hK, and_false, ↓reduceIte, CopoSemiring.zero_le]
    · simp only [hs, false_and, ↓reduceIte, le_refl]
  test_mul_idem := by
    rintro a ⟨K, rfl⟩
    rw [testSeries_mul, Set.inter_self]
  test_mul_compl := by
    rintro a ⟨K, rfl⟩
    rw [testCompl_testSeries, testSeries_mul, Set.inter_compl_self, testSeries_empty]
  test_add_compl := by
    rintro a ⟨K, rfl⟩
    rw [testCompl_testSeries, testSeries_add hidem, Set.union_compl_self, testSeries_univ]

/-- Canonical `KleeneSAlgebraWithTests` instance on `GuardedSeries α Φ S` for any finite
copi-semiring `S`. -/
noncomputable instance instKleeneSAlgebraWithTestsOfCopi {S' : Type*} [CopiSemiring S']
    [Fintype S'] : KleeneSAlgebraWithTests S' (GuardedSeries α Φ S') :=
  kleeneSAlgebraWithTestsOfIdem CopiSemiring.add_idem

/-- The set `S^{rat}⟨⟨Σ_Φ*⟩⟩` of rational guarded formal power series (`main.tex:256-257`). -/
inductive IsRational : GuardedSeries α Φ S → Prop where
  /-- Every polynomial is rational. -/
  | of_poly {r : GuardedSeries α Φ S} : IsPolynomial r → IsRational r
  /-- Closure under addition. -/
  | add {r₁ r₂ : GuardedSeries α Φ S} : IsRational r₁ → IsRational r₂ → IsRational (r₁ + r₂)
  /-- Closure under fusion-product multiplication. -/
  | mul {r₁ r₂ : GuardedSeries α Φ S} : IsRational r₁ → IsRational r₂ → IsRational (r₁ * r₂)
  /-- Closure under right scalar weighting. -/
  | smulRight {r : GuardedSeries α Φ S} (s : S) : IsRational r → IsRational (r.smulRight s)
  /-- Closure under Kleene star. -/
  | kstar {r : GuardedSeries α Φ S} : IsRational r → IsRational (kstar r)

end KleeneSAlgebraWithTests

end GuardedSeries

/-- The algebra `S^{rat}⟨⟨Σ_Φ*⟩⟩` of rational guarded formal power series (`main.tex:256-257`). -/
@[ext]
structure RationalGuardedSeries (α Φ S : Type*) [CopoSemiring S] [Fintype S] where
  /-- Underlying guarded formal power series. -/
  val : GuardedSeries α Φ S
  /-- Proof that `val` is rational. -/
  isRational : GuardedSeries.IsRational val

namespace RationalGuardedSeries

variable {α Φ S : Type*} [Finite Φ] [CopoSemiring S] [Fintype S]

/-- **Lemma 1 (`lem:Lan-sound`, `main.tex:262-264`)**: `S^{rat}⟨⟨Σ_Φ*⟩⟩` is a Kleene `S`-algebra
with tests for every finite additively idempotent copo-semiring `S` (and finite `Φ`). -/
@[expose, instance_reducible]
noncomputable def kleeneSAlgebraWithTestsOfIdem (hidem : ∀ a : S, a + a = a) :
    KleeneSAlgebraWithTests S (RationalGuardedSeries α Φ S) :=
  let _instG : KleeneSAlgebraWithTests S (GuardedSeries α Φ S) :=
    GuardedSeries.kleeneSAlgebraWithTestsOfIdem hidem
  { zero := ⟨0, .of_poly GuardedSeries.isPolynomial_zero⟩
    one := ⟨1, .of_poly GuardedSeries.isPolynomial_one⟩
    add := fun a b ↦ ⟨a.val + b.val, .add a.isRational b.isRational⟩
    mul := fun a b ↦ ⟨a.val * b.val, .mul a.isRational b.isRational⟩
    le := fun a b ↦ a.val ≤ b.val
    sup := fun a b ↦ ⟨a.val + b.val, .add a.isRational b.isRational⟩
    bot := ⟨0, .of_poly GuardedSeries.isPolynomial_zero⟩
    kstar := fun a ↦ ⟨GuardedSeries.kstar a.val, .kstar a.isRational⟩
    sact := fun a s ↦ ⟨a.val.smulRight s, .smulRight s a.isRational⟩
    nsmul := fun n a ↦ ⟨n • a.val, by
      induction n with
      | zero =>
        simpa only [zero_nsmul] using
          GuardedSeries.IsRational.of_poly GuardedSeries.isPolynomial_zero
      | succ n ih =>
        simpa only [succ_nsmul] using GuardedSeries.IsRational.add ih a.isRational⟩
    nsmul_zero := fun a ↦ RationalGuardedSeries.ext (zero_nsmul a.val)
    nsmul_succ := fun n a ↦ RationalGuardedSeries.ext (succ_nsmul a.val n)
    npow := fun n a ↦ ⟨a.val ^ n, by
      induction n with
      | zero =>
        simpa only [pow_zero] using GuardedSeries.IsRational.of_poly GuardedSeries.isPolynomial_one
      | succ n ih =>
        simpa only [pow_succ] using GuardedSeries.IsRational.mul ih a.isRational⟩
    npow_zero := fun a ↦ RationalGuardedSeries.ext (pow_zero a.val)
    npow_succ := fun n a ↦ RationalGuardedSeries.ext (pow_succ a.val n)
    add_assoc := fun a b c ↦ RationalGuardedSeries.ext (add_assoc a.val b.val c.val)
    zero_add := fun a ↦ RationalGuardedSeries.ext (zero_add a.val)
    add_zero := fun a ↦ RationalGuardedSeries.ext (add_zero a.val)
    add_comm := fun a b ↦ RationalGuardedSeries.ext (add_comm a.val b.val)
    left_distrib := fun a b c ↦ RationalGuardedSeries.ext (left_distrib a.val b.val c.val)
    right_distrib := fun a b c ↦ RationalGuardedSeries.ext (right_distrib a.val b.val c.val)
    zero_mul := fun a ↦ RationalGuardedSeries.ext (zero_mul a.val)
    mul_zero := fun a ↦ RationalGuardedSeries.ext (mul_zero a.val)
    mul_assoc := fun a b c ↦ RationalGuardedSeries.ext (mul_assoc a.val b.val c.val)
    one_mul := fun a ↦ RationalGuardedSeries.ext (one_mul a.val)
    mul_one := fun a ↦ RationalGuardedSeries.ext (mul_one a.val)
    le_refl := fun a ↦ le_refl a.val
    le_trans := fun a b c h₁ h₂ ↦ le_trans (a := a.val) h₁ h₂
    le_antisymm := fun a b h₁ h₂ ↦ RationalGuardedSeries.ext (le_antisymm h₁ h₂)
    le_sup_left := fun a b ↦ le_sup_left (a := a.val) (b := b.val)
    le_sup_right := fun a b ↦ le_sup_right (a := a.val) (b := b.val)
    sup_le := fun a b c ha hb ↦ sup_le (a := a.val) ha hb
    bot_le := fun a ↦ bot_le (a := a.val)
    add_eq_sup := fun _ _ ↦ rfl
    one_le_kstar := fun a ↦ one_le_kstar (a := a.val)
    mul_kstar_le_kstar := fun a ↦ mul_kstar_le_kstar (a := a.val)
    kstar_mul_le_kstar := fun a ↦ kstar_mul_le_kstar (a := a.val)
    mul_kstar_le_self := fun a b h ↦ mul_kstar_le_self (a := a.val) (b := b.val) h
    kstar_mul_le_self := fun a b h ↦ kstar_mul_le_self (a := a.val) (b := b.val) h
    sact_add_left := fun a b s ↦
      RationalGuardedSeries.ext (by ext σ; exact add_mul (a.val.coeff σ) (b.val.coeff σ) s)
    sact_zero_left := fun s ↦
      RationalGuardedSeries.ext (by ext σ; exact zero_mul s)
    sact_add_right := fun a s t ↦
      RationalGuardedSeries.ext (by ext σ; exact mul_add (a.val.coeff σ) s t)
    sact_zero_right := fun a ↦
      RationalGuardedSeries.ext (by ext σ; exact mul_zero (a.val.coeff σ))
    sact_one := fun a ↦
      RationalGuardedSeries.ext (by ext σ; simp only [GuardedSeries.smulRight_coeff, mul_one])
    sact_mul := fun a s t ↦
      RationalGuardedSeries.ext (by ext σ; simp only [GuardedSeries.smulRight_coeff, mul_assoc])
    mul_sact_eq_mul_right := fun a b s ↦
      RationalGuardedSeries.ext (KleeneSAlgebra.mul_sact_eq_mul_right a.val b.val s)
    mul_sact_eq_mul_left := fun a b s ↦
      RationalGuardedSeries.ext (KleeneSAlgebra.mul_sact_eq_mul_left a.val b.val s)
    one_sact_star_le := fun s ↦
      KleeneSAlgebra.one_sact_star_le (X := GuardedSeries α Φ S) s
    isTest := fun a ↦ GuardedSeries.IsTest a.val
    testCompl := fun a ↦ ⟨GuardedSeries.testCompl a.val, by
      refine .of_poly ?_
      classical
      let _ : Fintype Φ := Fintype.ofFinite Φ
      have hfin : (Set.range (GuardedString.ofAtom (α := α) (Φ := Φ))).Finite :=
        Set.finite_range _
      refine hfin.subset fun σ hσ ↦ ?_
      simp only [Function.mem_support, GuardedSeries.testCompl] at hσ
      by_cases hs : σ.steps = []
      · exact ⟨σ.head, GuardedString.ext rfl hs.symm⟩
      · exfalso; exact hσ (by simp only [hs, false_and, ↓reduceIte])⟩
    isTest_zero := KleeneSAlgebraWithTests.isTest_zero (S := S) (X := GuardedSeries α Φ S)
    isTest_one := KleeneSAlgebraWithTests.isTest_one (S := S) (X := GuardedSeries α Φ S)
    isTest_add := fun ha hb ↦
      KleeneSAlgebraWithTests.isTest_add (S := S) (X := GuardedSeries α Φ S) ha hb
    isTest_mul := fun ha hb ↦
      KleeneSAlgebraWithTests.isTest_mul (S := S) (X := GuardedSeries α Φ S) ha hb
    isTest_compl := fun ha ↦
      KleeneSAlgebraWithTests.isTest_compl (S := S) (X := GuardedSeries α Φ S) ha
    test_le_one := fun ha ↦
      KleeneSAlgebraWithTests.test_le_one (S := S) (X := GuardedSeries α Φ S) ha
    test_mul_idem := fun ha ↦
      RationalGuardedSeries.ext
        (KleeneSAlgebraWithTests.test_mul_idem (S := S) (X := GuardedSeries α Φ S) ha)
    test_mul_compl := fun ha ↦
      RationalGuardedSeries.ext
        (KleeneSAlgebraWithTests.test_mul_compl (S := S) (X := GuardedSeries α Φ S) ha)
    test_add_compl := fun ha ↦
      RationalGuardedSeries.ext
        (KleeneSAlgebraWithTests.test_add_compl (S := S) (X := GuardedSeries α Φ S) ha) }

/-- Canonical `KleeneSAlgebraWithTests` instance on `RationalGuardedSeries α Φ S` for any finite
copi-semiring `S` (**Lemma 1**, `lem:Lan-sound`). -/
noncomputable instance instKleeneSAlgebraWithTestsOfCopi {S' : Type*} [CopiSemiring S']
    [Fintype S'] : KleeneSAlgebraWithTests S' (RationalGuardedSeries α Φ S') :=
  kleeneSAlgebraWithTestsOfIdem CopiSemiring.add_idem

end RationalGuardedSeries

/-! ### Standard Guarded Language Interpretation `𝒢` (`main.tex:267-287`) -/

section StdGuardedAtoms

variable {α Φ S : Type*} [CopoSemiring S]

/-- Standard guarded action interpretation `𝒢(a) = 1_{ {G a H | G, H ∈ At(Φ)} }`
(`main.tex:269`). -/
noncomputable def stdGuardedAct (a : α) : GuardedSeries α Φ S :=
  ⟨fun σ ↦ by classical exact if ∃ H : Atom Φ, σ.steps = [(a, H)] then 1 else 0⟩

/-- Coefficient of `stdGuardedAct a` at `σ`. -/
theorem stdGuardedAct_coeff (a : α) (σ : GuardedString α Φ) :
    (stdGuardedAct (S := S) a).coeff σ =
      by classical exact if ∃ H : Atom Φ, σ.steps = [(a, H)] then 1 else 0 := by rfl

/-- Standard guarded atomic test interpretation `𝒢(p) = 1_{ {G | G ⊨ p} }` (`main.tex:271`). -/
noncomputable def stdGuardedTest (p : Φ) : GuardedSeries α Φ S :=
  GuardedSeries.testSeries { G : Atom Φ | G p = true }

/-- Characterization of `stdGuardedTest p` as `testSeries { G | G p = true }`. -/
theorem stdGuardedTest_eq (p : Φ) :
    stdGuardedTest (α := α) (S := S) p = GuardedSeries.testSeries { G : Atom Φ | G p = true } := by
  rfl

/-- `stdGuardedAct a` is a polynomial when `Φ` is finite. -/
theorem isPolynomial_stdGuardedAct [Finite Φ] (a : α) :
    GuardedSeries.IsPolynomial (stdGuardedAct (Φ := Φ) (S := S) a) := by
  classical
  let _ : Fintype Φ := Fintype.ofFinite Φ
  have hfin : (Set.range fun p : Atom Φ × Atom Φ ↦
      (⟨p.1, [(a, p.2)]⟩ : GuardedString α Φ)).Finite := Set.finite_range _
  refine hfin.subset fun σ hσ ↦ ?_
  simp only [Function.mem_support, stdGuardedAct] at hσ
  split_ifs at hσ with hex
  · obtain ⟨H, hH⟩ := hex
    exact ⟨(σ.head, H), GuardedString.ext rfl hH.symm⟩
  · exact absurd rfl hσ

/-- `stdGuardedTest p` is a polynomial when `Φ` is finite. -/
theorem isPolynomial_stdGuardedTest [Finite Φ] (p : Φ) :
    GuardedSeries.IsPolynomial (stdGuardedTest (α := α) (S := S) p) :=
  GuardedSeries.isPolynomial_testSeries { G : Atom Φ | G p = true }

/-- `stdGuardedTest p` is a test in `GuardedSeries α Φ S`. -/
theorem isTest_stdGuardedTest (p : Φ) :
    GuardedSeries.IsTest (stdGuardedTest (α := α) (S := S) p) :=
  ⟨{ G | G p = true }, rfl⟩

end StdGuardedAtoms

section StdGuardedLang

variable {α Φ S : Type*} [CopoSemiring S] [Fintype S]

/-- Standard guarded language interpretation `𝒢 : Exp(Σ, Φ, S) → S⟨⟨Σ_Φ*⟩⟩` (`main.tex:268`). -/
noncomputable def stdGuardedLang (hidem : ∀ a : S, a + a = a) (e : KATExp α Φ S) :
    GuardedSeries α Φ S :=
  let _inst : KleeneSAlgebraWithTests S (GuardedSeries α Φ S) :=
    GuardedSeries.kleeneSAlgebraWithTestsOfIdem hidem
  evalKAT (stdGuardedAct (α := α) (Φ := Φ) (S := S)) (stdGuardedTest (α := α) (Φ := Φ) (S := S)) e

/-- Characterization of `stdGuardedLang` as `evalKAT` in `GuardedSeries α Φ S`. -/
theorem stdGuardedLang_eq_evalKAT (hidem : ∀ a : S, a + a = a) (e : KATExp α Φ S) :
    stdGuardedLang hidem e =
      let _inst : KleeneSAlgebraWithTests S (GuardedSeries α Φ S) :=
        GuardedSeries.kleeneSAlgebraWithTestsOfIdem hidem
      evalKAT (stdGuardedAct (α := α) (Φ := Φ) (S := S))
        (stdGuardedTest (α := α) (Φ := Φ) (S := S)) e := by
  rfl

@[simp] theorem stdGuardedLang_act (hidem : ∀ a : S, a + a = a) (a : α) :
    stdGuardedLang hidem (.act a : KATExp α Φ S) = stdGuardedAct a := by
  let _inst : KleeneSAlgebraWithTests S (GuardedSeries α Φ S) :=
    GuardedSeries.kleeneSAlgebraWithTestsOfIdem hidem
  unfold stdGuardedLang
  exact evalKAT_act _ _ a

@[simp] theorem stdGuardedLang_sact (hidem : ∀ a : S, a + a = a) (e : KATExp α Φ S) (s : S) :
    stdGuardedLang hidem (.sact e s) = (stdGuardedLang hidem e).smulRight s := by
  let _inst : KleeneSAlgebraWithTests S (GuardedSeries α Φ S) :=
    GuardedSeries.kleeneSAlgebraWithTestsOfIdem hidem
  unfold stdGuardedLang
  exact evalKAT_sact _ _ e s

@[simp] theorem stdGuardedLang_add (hidem : ∀ a : S, a + a = a) (e f : KATExp α Φ S) :
    stdGuardedLang hidem (.add e f) = stdGuardedLang hidem e + stdGuardedLang hidem f := by
  let _inst : KleeneSAlgebraWithTests S (GuardedSeries α Φ S) :=
    GuardedSeries.kleeneSAlgebraWithTestsOfIdem hidem
  unfold stdGuardedLang
  exact evalKAT_add _ _ e f

@[simp] theorem stdGuardedLang_mul (hidem : ∀ a : S, a + a = a) (e f : KATExp α Φ S) :
    stdGuardedLang hidem (.mul e f) = stdGuardedLang hidem e * stdGuardedLang hidem f := by
  let _inst : KleeneSAlgebraWithTests S (GuardedSeries α Φ S) :=
    GuardedSeries.kleeneSAlgebraWithTestsOfIdem hidem
  unfold stdGuardedLang
  exact evalKAT_mul _ _ e f

@[simp] theorem stdGuardedLang_star (hidem : ∀ a : S, a + a = a) (e : KATExp α Φ S) :
    stdGuardedLang hidem (.star e) = GuardedSeries.kstar (stdGuardedLang hidem e) := by
  let _inst : KleeneSAlgebraWithTests S (GuardedSeries α Φ S) :=
    GuardedSeries.kleeneSAlgebraWithTestsOfIdem hidem
  unfold stdGuardedLang
  exact evalKAT_star _ _ e

/-- Standard guarded language interpretation of an atom expression `kaToKAT (G.toKAExp α S)` is
the unit monomial `single (ofAtom G) 1`. -/
theorem stdGuardedLang_atom [Fintype Φ] (hidem : ∀ a : S, a + a = a) (G : Atom Φ) :
    stdGuardedLang hidem (kaToKAT (G.toKAExp α S)) =
      GuardedSeries.single (GuardedString.ofAtom G) 1 := by
  classical
  let _inst : KleeneSAlgebraWithTests S (GuardedSeries α Φ S) :=
    GuardedSeries.kleeneSAlgebraWithTestsOfIdem hidem
  rw [stdGuardedLang_eq_evalKAT, evalKAT_atom_eq_evalAtomList]
  have hgen : ∀ l : List Φ,
      evalAtomList S (stdGuardedTest (α := α) (S := S)) G l =
        GuardedSeries.testSeries { H : Atom Φ | ∀ p ∈ l, H p = G p } := by
    intro l
    induction l with
    | nil =>
      simp only [evalAtomList_nil, List.not_mem_nil, false_implies, implies_true, Set.ofPred_true,
        GuardedSeries.testSeries_univ]
    | cons p l ih =>
      simp only [evalAtomList_cons, ih]
      have hlit :
          (if G p then stdGuardedTest (α := α) (S := S) p
            else KleeneSAlgebraWithTests.testCompl (S := S) (stdGuardedTest p)) =
          GuardedSeries.testSeries { H : Atom Φ | H p = G p } := by
        cases hGp : G p
        · simp only [Bool.false_eq_true, ↓reduceIte, stdGuardedTest]
          change GuardedSeries.testCompl (GuardedSeries.testSeries { H : Atom Φ | H p = true }) = _
          rw [GuardedSeries.testCompl_testSeries]
          congr 1; ext H; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Bool.not_eq_true]
        · simp only [↓reduceIte, stdGuardedTest]
      rw [hlit, GuardedSeries.testSeries_mul]
      congr 1
      ext H
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]
  rw [hgen (Atom.phiList Φ)]
  ext σ
  simp only [GuardedSeries.testSeries, GuardedSeries.single_coeff, Set.mem_ofPred_eq]
  have heq : (σ.steps = [] ∧ ∀ p ∈ Atom.phiList Φ, σ.head p = G p) ↔
      σ = GuardedString.ofAtom G := by
    constructor
    · rintro ⟨hs, hall⟩
      exact GuardedString.ext (funext fun p ↦ hall p (Atom.mem_phiList p)) hs
    · rintro rfl
      exact ⟨rfl, fun _ _ ↦ rfl⟩
  simp only [heq]

/-- Standard guarded language interpretation valued in `RationalGuardedSeries α Φ S`
(`main.tex:287`). -/
noncomputable def stdGuardedLangRat [Finite Φ] (hidem : ∀ a : S, a + a = a) (e : KATExp α Φ S) :
    RationalGuardedSeries α Φ S :=
  let _inst : KleeneSAlgebraWithTests S (RationalGuardedSeries α Φ S) :=
    RationalGuardedSeries.kleeneSAlgebraWithTestsOfIdem hidem
  evalKAT
    (fun a ↦ ⟨stdGuardedAct a, .of_poly (isPolynomial_stdGuardedAct a)⟩)
    (fun p ↦ ⟨stdGuardedTest p, .of_poly (isPolynomial_stdGuardedTest p)⟩) e

/-- Characterization of `stdGuardedLangRat` as `evalKAT` in `RationalGuardedSeries α Φ S`. -/
theorem stdGuardedLangRat_eq_evalKAT [Finite Φ] (hidem : ∀ a : S, a + a = a) (e : KATExp α Φ S) :
    stdGuardedLangRat hidem e =
      let _inst : KleeneSAlgebraWithTests S (RationalGuardedSeries α Φ S) :=
        RationalGuardedSeries.kleeneSAlgebraWithTestsOfIdem hidem
      evalKAT
        (fun a ↦ ⟨stdGuardedAct a, .of_poly (isPolynomial_stdGuardedAct a)⟩)
        (fun p ↦ ⟨stdGuardedTest p, .of_poly (isPolynomial_stdGuardedTest p)⟩) e := by
  rfl

/-- `(stdGuardedLangRat hidem e).val = stdGuardedLang hidem e`. -/
theorem stdGuardedLangRat_val [Finite Φ] (hidem : ∀ a : S, a + a = a) (e : KATExp α Φ S) :
    (stdGuardedLangRat hidem e).val = stdGuardedLang hidem e := by
  let _instG : KleeneSAlgebraWithTests S (GuardedSeries α Φ S) :=
    GuardedSeries.kleeneSAlgebraWithTestsOfIdem hidem
  let _instR : KleeneSAlgebraWithTests S (RationalGuardedSeries α Φ S) :=
    RationalGuardedSeries.kleeneSAlgebraWithTestsOfIdem hidem
  let hA : α → RationalGuardedSeries α Φ S :=
    fun a ↦ ⟨stdGuardedAct a, .of_poly (isPolynomial_stdGuardedAct a)⟩
  let hP : Φ → RationalGuardedSeries α Φ S :=
    fun p ↦ ⟨stdGuardedTest p, .of_poly (isPolynomial_stdGuardedTest p)⟩
  have htest : ∀ b : TestExp Φ,
      (evalTest S hP b).val = evalTest S (stdGuardedTest (α := α) (S := S)) b := by
    intro b
    induction b with
    | atom p => rw [evalTest_atom, evalTest_atom]
    | compl b ih =>
      rw [evalTest_compl, evalTest_compl]
      change GuardedSeries.testCompl (evalTest S hP b).val = _
      rw [ih]
      rfl
    | add b c ihb ihc =>
      rw [evalTest_add, evalTest_add]
      change (evalTest S hP b).val + (evalTest S hP c).val = _
      rw [ihb, ihc]
    | mul b c ihb ihc =>
      rw [evalTest_mul, evalTest_mul]
      change (evalTest S hP b).val * (evalTest S hP c).val = _
      rw [ihb, ihc]
    | zero => rw [evalTest_zero, evalTest_zero]; rfl
    | one => rw [evalTest_one, evalTest_one]; rfl
  rw [stdGuardedLangRat_eq_evalKAT, stdGuardedLang_eq_evalKAT]
  induction e with
  | act a => rw [evalKAT_act, evalKAT_act]
  | test b => rw [evalKAT_test, evalKAT_test]; exact htest b
  | sact e s ih =>
    rw [evalKAT_sact, evalKAT_sact]
    change (evalKAT hA hP e).val.smulRight s = _
    rw [ih]; rfl
  | add e f ihe ihf =>
    rw [evalKAT_add, evalKAT_add]
    change (evalKAT hA hP e).val + (evalKAT hA hP f).val = _
    rw [ihe, ihf]
  | mul e f ihe ihf =>
    rw [evalKAT_mul, evalKAT_mul]
    change (evalKAT hA hP e).val * (evalKAT hA hP f).val = _
    rw [ihe, ihf]
  | star e ih =>
    rw [evalKAT_star, evalKAT_star]
    change GuardedSeries.kstar (evalKAT hA hP e).val = _
    rw [ih]; rfl

/-- Equational validity `S^{rat}⟨⟨Σ_Φ*⟩⟩ ⊨ e ≈ f` (`main.tex:368`). -/
@[expose] def RationalGuardedSeriesValid [Finite Φ] (hidem : ∀ a : S, a + a = a)
    (e f : KATExp α Φ S) : Prop :=
  let _inst : KleeneSAlgebraWithTests S (RationalGuardedSeries α Φ S) :=
    RationalGuardedSeries.kleeneSAlgebraWithTestsOfIdem hidem
  ∀ (hA : α → RationalGuardedSeries α Φ S) (hP : Φ → RationalGuardedSeries α Φ S),
    (∀ p, KleeneSAlgebraWithTests.isTest (S := S) (hP p)) →
    evalKAT hA hP e = evalKAT hA hP f

end StdGuardedLang

/-! ### Lifting Guarded Formal Power Series into `FPS (α ⊕ Lit Φ) S` -/

section LiftGuarded

variable {α Φ S : Type*} [Fintype Φ] [CopoSemiring S]

/-- Embed a guarded formal power series `r : GuardedSeries α Φ S` as a formal power series over
`α ⊕ Lit Φ` supported on guarded-string words (`σ.toWord ↦ r(σ)`, `0` elsewhere). -/
noncomputable def liftGuarded (r : GuardedSeries α Φ S) : FPS (α ⊕ Lit Φ) S :=
  ⟨fun w ↦ by
    classical
    exact if h : ∃ σ : GuardedString α Φ, σ.toWord = w then
      r.coeff (Classical.choose h)
    else 0⟩

/-- On any guarded-string word `σ.toWord`, `liftGuarded r` recovers `r.coeff σ`. -/
@[simp] theorem liftGuarded_coeff_toWord (r : GuardedSeries α Φ S) (σ : GuardedString α Φ) :
    (liftGuarded r).coeff σ.toWord = r.coeff σ := by
  classical
  have hex : ∃ τ : GuardedString α Φ, τ.toWord = σ.toWord := ⟨σ, rfl⟩
  simp only [liftGuarded, hex, ↓reduceDIte]
  exact congrArg r.coeff (GuardedString.toWord_injective (Classical.choose_spec hex))

/-- Off the range of `GuardedString.toWord`, `liftGuarded r` vanishes. -/
theorem liftGuarded_coeff_not_mem (r : GuardedSeries α Φ S) {w : List (α ⊕ Lit Φ)}
    (hw : ∀ σ : GuardedString α Φ, σ.toWord ≠ w) :
    (liftGuarded r).coeff w = 0 := by
  classical
  have hnex : ¬∃ σ : GuardedString α Φ, σ.toWord = w := by
    rintro ⟨σ, hσ⟩
    exact hw σ hσ
  simp only [liftGuarded, hnex, ↓reduceDIte]

/-- `liftGuarded` is injective. -/
theorem liftGuarded_injective : Function.Injective (liftGuarded (α := α) (Φ := Φ) (S := S)) := by
  intro r₁ r₂ h
  ext σ
  have hc := congrArg (fun p : FPS (α ⊕ Lit Φ) S ↦ p.coeff σ.toWord) h
  simpa only [liftGuarded_coeff_toWord] using hc

/-- `liftGuarded 0 = 0`. -/
@[simp] theorem liftGuarded_zero : liftGuarded (0 : GuardedSeries α Φ S) = 0 := by
  classical
  ext w
  by_cases hex : ∃ σ : GuardedString α Φ, σ.toWord = w
  · obtain ⟨σ, rfl⟩ := hex
    simp only [liftGuarded_coeff_toWord, GuardedSeries.zero_coeff, FPS.zero_coeff]
  · rw [liftGuarded_coeff_not_mem _ (fun σ hσ ↦ hex ⟨σ, hσ⟩), FPS.zero_coeff]

/-- `liftGuarded` preserves addition. -/
@[simp] theorem liftGuarded_add (r₁ r₂ : GuardedSeries α Φ S) :
    liftGuarded (r₁ + r₂) = liftGuarded r₁ + liftGuarded r₂ := by
  classical
  ext w
  rw [FPS.add_coeff]
  by_cases hex : ∃ σ : GuardedString α Φ, σ.toWord = w
  · obtain ⟨σ, rfl⟩ := hex
    simp only [liftGuarded_coeff_toWord, GuardedSeries.add_coeff]
  · have hno : ∀ σ : GuardedString α Φ, σ.toWord ≠ w := fun σ hσ ↦ hex ⟨σ, hσ⟩
    rw [liftGuarded_coeff_not_mem _ hno, liftGuarded_coeff_not_mem _ hno,
      liftGuarded_coeff_not_mem _ hno, add_zero]

/-- `liftGuarded` preserves right scalar multiplication. -/
@[simp] theorem liftGuarded_smulRight (r : GuardedSeries α Φ S) (s : S) :
    liftGuarded (r.smulRight s) = (liftGuarded r).smulRight s := by
  classical
  ext w
  rw [FPS.smulRight_coeff]
  by_cases hex : ∃ σ : GuardedString α Φ, σ.toWord = w
  · obtain ⟨σ, rfl⟩ := hex
    simp only [liftGuarded_coeff_toWord, GuardedSeries.smulRight_coeff]
  · have hno : ∀ σ : GuardedString α Φ, σ.toWord ≠ w := fun σ hσ ↦ hex ⟨σ, hσ⟩
    rw [liftGuarded_coeff_not_mem _ hno, liftGuarded_coeff_not_mem _ hno, zero_mul]

/-- `liftGuarded` maps a guarded monomial `single σ s` to `FPS.single σ.toWord s`. -/
theorem liftGuarded_single (σ : GuardedString α Φ) (s : S) :
    liftGuarded (GuardedSeries.single σ s) = FPS.single σ.toWord s := by
  classical
  ext w
  rw [FPS.single_coeff]
  by_cases hex : ∃ τ : GuardedString α Φ, τ.toWord = w
  · obtain ⟨τ, rfl⟩ := hex
    rw [liftGuarded_coeff_toWord, GuardedSeries.single_coeff]
    by_cases hτ : τ = σ
    · subst hτ; simp only [↓reduceIte]
    · have hne : τ.toWord ≠ σ.toWord := fun h ↦ hτ (GuardedString.toWord_injective h)
      simp only [hτ, hne, ↓reduceIte]
  · have hno : ∀ τ : GuardedString α Φ, τ.toWord ≠ w := fun τ hτ ↦ hex ⟨τ, hτ⟩
    rw [liftGuarded_coeff_not_mem _ hno]
    have hne : w ≠ σ.toWord := fun h ↦ hno σ h.symm
    simp only [hne, ↓reduceIte]

/-- `liftGuarded` maps `1` to the sum of all atom monomials. -/
theorem liftGuarded_one [DecidableEq Φ] :
    liftGuarded (1 : GuardedSeries α Φ S) = ∑ G : Atom Φ, FPS.single (G.toWord α) 1 := by
  classical
  ext w
  rw [FPS.finset_sum_coeff]
  by_cases hex : ∃ σ : GuardedString α Φ, σ.toWord = w
  · obtain ⟨σ, rfl⟩ := hex
    rw [liftGuarded_coeff_toWord, GuardedSeries.one_coeff]
    cases hs : σ.steps with
    | nil =>
      have hσ : σ = GuardedString.ofAtom σ.head := GuardedString.ext rfl hs
      rw [hσ, GuardedString.toWord_ofAtom]
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single σ.head]
      · simp only [FPS.single_coeff, ↓reduceIte]
      · intro G _ hne
        have hne' : σ.head.toWord α ≠ G.toWord α := fun h ↦ hne (Atom.toWord_injective α h).symm
        simp only [FPS.single_coeff, hne', ↓reduceIte]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    | cons x xs =>
      simp only [reduceCtorEq, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun G _ ↦ ?_
      have hne : σ.toWord ≠ G.toWord α := by
        intro h
        rw [← GuardedString.toWord_ofAtom (α := α) G] at h
        have heq := GuardedString.toWord_injective h
        have hsteps := congrArg GuardedString.steps heq
        rw [hs] at hsteps
        cases hsteps
      simp only [FPS.single_coeff, hne, ↓reduceIte]
  · have hno : ∀ σ : GuardedString α Φ, σ.toWord ≠ w := fun σ hσ ↦ hex ⟨σ, hσ⟩
    rw [liftGuarded_coeff_not_mem _ hno]
    symm
    refine Finset.sum_eq_zero fun G _ ↦ ?_
    have hne : w ≠ G.toWord α := by
      intro h
      exact hno (GuardedString.ofAtom G) (by rw [GuardedString.toWord_ofAtom, h])
    simp only [FPS.single_coeff, hne, ↓reduceIte]

end LiftGuarded

end Papers.arxiv_2407_07570
