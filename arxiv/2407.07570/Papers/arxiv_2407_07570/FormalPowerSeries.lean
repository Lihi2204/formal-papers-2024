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

public import Papers.arxiv_2407_07570.KleeneSAlgebra

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Image
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Formal Power Series and Rational Weighted Languages

This module formalizes the formal power series `S⟨⟨Σ*⟩⟩` and rational power series
`S^{rat}⟨⟨Σ*⟩⟩` from Sections 2 and 2.1 (`main.tex:108-115, 163-176`) of Igor Sedlár,
*Completeness of Finitely Weighted Kleene Algebra With Tests* (`arXiv:2407.07570`).

## Main definitions

* `FPS α S`: formal power series `List α → S` with semiring operations, right scalar action `⊙`,
  and Kleene star `∗` (for finite idempotent copo-semirings, hence all finite copi-semirings).
* `IsRationalSeries`, `RationalSeries α S`: least subset of `FPS α S` containing all polynomials
  (finitely supported series) and closed under the rational operations (`0, 1, +, ·, ⊙, ∗`).
* `stdLang`, `stdLangRat`: standard language interpretation `ℒ : Exp(Σ, S) → S⟨⟨Σ*⟩⟩`
  (`main.tex:169`).
* `RationalSeriesValid`: equational validity `S^{rat}⟨⟨Σ*⟩⟩ ⊨ e ≈ f`.

## Main results

* `FPS.kleeneSAlgebraOfIdem`, `RationalSeries.kleeneSAlgebraOfIdem`: `S⟨⟨Σ*⟩⟩` and
  `S^{rat}⟨⟨Σ*⟩⟩` are Kleene `S`-algebras for every finite additively idempotent copo-semiring
  `S` (and in particular every finite copi-semiring).
* `exists_kaExp_stdLangRat_eq`: every rational series is `ℒ(e)` for some `e : KAExp α S`
  (`main.tex:175`).
* `truncThree_counterexample_non_idem`: counterexample on `TruncThree` witnessing that additive
  idempotence of `S` is necessary for `S^{rat}⟨⟨Σ*⟩⟩ ∈ KA(S)` and for `thm:EK` / `coro:EK` under
  Definition 1.
-/

public section

namespace Papers.arxiv_2407_07570

open scoped Computability

/-- A formal power series `r : List α → S` over alphabet `α` with coefficients in `S`
(`main.tex:109`). -/
@[ext]
structure FPS (α S : Type*) where
  /-- Coefficient `r(w)` of a word `w : List α`. -/
  coeff : List α → S

namespace FPS

section Semiring

variable {α S : Type*} [CopoSemiring S]

/-- Zero formal power series `0`. -/
@[expose] def zero : FPS α S := ⟨fun _ ↦ 0⟩

/-- Unit formal power series `1 = 1ε`. -/
@[expose] def one : FPS α S := ⟨fun w ↦ if w = [] then 1 else 0⟩

/-- Pointwise addition `(r₁ + r₂)(w) = r₁(w) + r₂(w)` (`main.tex:110`). -/
@[expose] def add (r₁ r₂ : FPS α S) : FPS α S := ⟨fun w ↦ r₁.coeff w + r₂.coeff w⟩

/-- Cauchy product `(r₁ · r₂)(w) = ∑_{w = w₁ w₂} r₁(w₁) · r₂(w₂)` (`main.tex:111`). -/
@[expose] def mul (r₁ r₂ : FPS α S) : FPS α S :=
  ⟨fun w ↦ ∑ k ∈ Finset.range (w.length + 1), r₁.coeff (w.take k) * r₂.coeff (w.drop k)⟩

/-- Right scalar multiplication `(r ⊙ s)(w) = r(w) · s`. -/
@[expose] def smulRight (r : FPS α S) (s : S) : FPS α S := ⟨fun w ↦ r.coeff w * s⟩

/-- Monomial series `sw` mapping `w ↦ s` and all other words to `0` (`main.tex:109`). -/
noncomputable def single (w : List α) (s : S) : FPS α S :=
  ⟨fun u ↦ by classical exact if u = w then s else 0⟩

/-- Associativity of the Cauchy product of formal power series. -/
theorem mul_assoc_coeff (r₁ r₂ r₃ : FPS α S) (w : List α) :
    (mul (mul r₁ r₂) r₃).coeff w = (mul r₁ (mul r₂ r₃)).coeff w := by
  classical
  let T : Finset (ℕ × ℕ) :=
    (Finset.range (w.length + 1) ×ˢ Finset.range (w.length + 1)).filter fun p ↦ p.1 ≤ p.2
  let f : ℕ × ℕ → S := fun p ↦
    r₁.coeff (w.take p.1) * r₂.coeff ((w.take p.2).drop p.1) * r₃.coeff (w.drop p.2)
  have hLHS : (mul (mul r₁ r₂) r₃).coeff w = ∑ p ∈ T, f p := by
    simp only [mul, Finset.sum_mul]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun s ↦ (s.2, s.1)) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_range] at hs
      have hlen : (w.take s.1).length = s.1 := List.length_take_of_le (by omega)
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
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
      have hlen : (w.take p.2).length = p.2 := List.length_take_of_le (by omega)
      rw [hlen]
      omega
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_range] at hs
      have hlen : (w.take s.1).length = s.1 := List.length_take_of_le (by omega)
      rw [hlen] at hs
      simp only [f, List.take_take, Nat.min_eq_left (Nat.le_of_lt_succ hs.2)]
  have hRHS : (mul r₁ (mul r₂ r₃)).coeff w = ∑ p ∈ T, f p := by
    simp only [mul, Finset.mul_sum]
    rw [Finset.sum_sigma']
    refine Finset.sum_nbij (fun s ↦ (s.1, s.1 + s.2)) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_range, List.length_drop] at hs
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
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range, List.length_drop]
        omega
      · ext
        · rfl
        · dsimp only; omega
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_range, List.length_drop] at hs
      simp only [f, mul_assoc, List.drop_drop]
      have htd : (w.take (s.1 + s.2)).drop s.1 = (w.drop s.1).take s.2 := by
        rw [List.drop_take]
        congr 1; omega
      rw [htd]
  exact hLHS.trans hRHS.symm

instance : Semiring (FPS α S) where
  zero := zero
  one := one
  add := add
  mul := mul
  add_assoc a b c := by ext w; exact add_assoc _ _ _
  zero_add a := by ext w; exact zero_add _
  add_zero a := by ext w; exact add_zero _
  add_comm a b := by ext w; exact add_comm _ _
  left_distrib a b c := by
    ext w
    change ∑ k ∈ Finset.range (w.length + 1), a.coeff (w.take k) * (b.coeff (w.drop k) +
      c.coeff (w.drop k)) = _
    simp only [mul_add, Finset.sum_add_distrib]
    rfl
  right_distrib a b c := by
    ext w
    change ∑ k ∈ Finset.range (w.length + 1), (a.coeff (w.take k) +
      b.coeff (w.take k)) * c.coeff (w.drop k) = _
    simp only [add_mul, Finset.sum_add_distrib]
    rfl
  zero_mul a := by
    ext w
    change ∑ k ∈ Finset.range (w.length + 1), (0 : S) * a.coeff (w.drop k) = 0
    simp only [zero_mul, Finset.sum_const_zero]
  mul_zero a := by
    ext w
    change ∑ k ∈ Finset.range (w.length + 1), a.coeff (w.take k) * (0 : S) = 0
    simp only [mul_zero, Finset.sum_const_zero]
  mul_assoc a b c := by ext w; exact mul_assoc_coeff a b c w
  one_mul a := by
    ext w
    change ∑ k ∈ Finset.range (w.length + 1),
      (if w.take k = [] then (1 : S) else 0) * a.coeff (w.drop k) = a.coeff w
    rw [Finset.sum_eq_single 0]
    · simp only [List.take_zero, ↓reduceIte, one_mul, List.drop_zero]
    · intro k hk hne
      have hkpos : 0 < k := Nat.pos_of_ne_zero hne
      have hw : w.take k ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        simp only [List.length_take, List.length_nil] at hlen
        have hklt : k ≤ w.length := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
        omega
      simp only [hw, ↓reduceIte, zero_mul]
    · intro h0; exact absurd (Finset.mem_range.2 (Nat.zero_lt_succ _)) h0
  mul_one a := by
    ext w
    change ∑ k ∈ Finset.range (w.length + 1),
      a.coeff (w.take k) * (if w.drop k = [] then (1 : S) else 0) = a.coeff w
    rw [Finset.sum_eq_single w.length]
    · simp only [List.drop_length, ↓reduceIte, mul_one, List.take_length]
    · intro k hk hne
      have hklt : k < w.length := lt_of_le_of_ne (Nat.le_of_lt_succ (Finset.mem_range.1 hk)) hne
      have hw : w.drop k ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        simp only [List.length_drop, List.length_nil] at hlen
        omega
      simp only [hw, ↓reduceIte, mul_zero]
    · intro hlen; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hlen
  nsmul k r := ⟨fun w ↦ k • r.coeff w⟩
  nsmul_zero r := by ext w; exact zero_nsmul _
  nsmul_succ k r := by ext w; exact succ_nsmul _ _
  npow n r := Nat.rec one (fun _ acc ↦ mul acc r) n
  npow_zero _ := rfl
  npow_succ _ _ := rfl

@[simp] theorem zero_coeff (w : List α) : (0 : FPS α S).coeff w = 0 := by rfl
@[simp] theorem one_coeff (w : List α) :
    (1 : FPS α S).coeff w = if w = [] then 1 else 0 := by rfl
@[simp] theorem add_coeff (r₁ r₂ : FPS α S) (w : List α) :
    (r₁ + r₂).coeff w = r₁.coeff w + r₂.coeff w := by rfl
@[simp] theorem mul_coeff (r₁ r₂ : FPS α S) (w : List α) :
    (r₁ * r₂).coeff w =
      ∑ k ∈ Finset.range (w.length + 1), r₁.coeff (w.take k) * r₂.coeff (w.drop k) := by rfl
@[simp] theorem smulRight_coeff (r : FPS α S) (s : S) (w : List α) :
    (r.smulRight s).coeff w = r.coeff w * s := by rfl

/-- Coefficient of a monomial `single w s` at `u`. -/
theorem single_coeff (w u : List α) (s : S) :
    (single w s).coeff u = by classical exact if u = w then s else 0 := by rfl

/-- Multiplication of two monomials concatenates words and multiplies weights. -/
theorem single_mul_single (w₁ w₂ : List α) (s₁ s₂ : S) :
    single w₁ s₁ * single w₂ s₂ = single (w₁ ++ w₂) (s₁ * s₂) := by
  classical
  ext u
  simp only [mul_coeff, single_coeff]
  by_cases hu : u = w₁ ++ w₂
  · subst hu
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single w₁.length]
    · simp only [List.take_left, List.drop_left, ↓reduceIte]
    · intro k hk hne
      by_cases htake : (w₁ ++ w₂).take k = w₁
      · have hlen := congrArg List.length htake
        simp only [List.length_take, List.length_append] at hlen
        have hk' : k < (w₁ ++ w₂).length + 1 := Finset.mem_range.1 hk
        simp only [List.length_append] at hk'
        exact absurd (by omega) hne
      · simp only [htake, ↓reduceIte, zero_mul]
    · intro hmem
      exact absurd (Finset.mem_range.2 (by simp only [List.length_append]; omega)) hmem
  · simp only [hu, ↓reduceIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases htake : u.take k = w₁
    · by_cases hdrop : u.drop k = w₂
      · exfalso; apply hu; rw [← List.take_append_drop k u, htake, hdrop]
      · simp only [hdrop, ↓reduceIte, mul_zero]
    · simp only [htake, ↓reduceIte, zero_mul]

/-- Right scaling of a monomial. -/
theorem single_smulRight (w : List α) (s t : S) :
    (single w s).smulRight t = single w (s * t) := by
  classical
  ext u
  simp only [smulRight_coeff, single_coeff]
  split_ifs <;> simp only [zero_mul]

/-- `single [] 1 = 1`. -/
theorem single_nil_one : (single ([] : List α) (1 : S)) = 1 := by
  classical
  ext u
  simp only [single_coeff, one_coeff]

/-- Finite sum of `FPS` acts pointwise on coefficients. -/
theorem finset_sum_coeff {ι : Type*} (t : Finset ι) (f : ι → FPS α S) (w : List α) :
    (∑ i ∈ t, f i).coeff w = ∑ i ∈ t, (f i).coeff w := by
  classical
  induction t using Finset.induction with
  | empty => simp only [Finset.sum_empty, zero_coeff]
  | insert a t ha ih => simp only [Finset.sum_insert ha, add_coeff, ih]

/-- List sum of `FPS` acts pointwise on coefficients. -/
theorem list_sum_coeff (rs : List (FPS α S)) (w : List α) :
    rs.sum.coeff w = (rs.map (fun r ↦ r.coeff w)).sum := by
  induction rs with
  | nil => simp only [List.sum_nil, zero_coeff, List.map_nil]
  | cons r rs ih => simp only [List.sum_cons, List.map_cons, add_coeff, ih]

/-- A polynomial in `S⟨⟨Σ*⟩⟩` is a formal power series with finite support (`main.tex:109`). -/
def IsPolynomial (r : FPS α S) : Prop :=
  (Function.support r.coeff).Finite

/-- Monomials have finite support and are therefore polynomials. -/
theorem isPolynomial_single (w : List α) (s : S) : IsPolynomial (single w s) := by
  classical
  refine (Set.finite_singleton w).subset fun u hu ↦ ?_
  simp only [Function.mem_support, single_coeff] at hu
  by_contra hne
  have hne' : u ≠ w := hne
  exact hu (by simp only [hne', ↓reduceIte])

/-- `0` is a polynomial. -/
theorem isPolynomial_zero : IsPolynomial (0 : FPS α S) := by
  have : Function.support (0 : FPS α S).coeff = ∅ := by
    ext w
    simp only [Function.mem_support, zero_coeff, ne_eq, not_true_eq_false,
      Set.mem_empty_iff_false]
  rw [IsPolynomial, this]
  exact Set.finite_empty

/-- `1` is a polynomial. -/
theorem isPolynomial_one : IsPolynomial (1 : FPS α S) := by
  rw [← single_nil_one]
  exact isPolynomial_single [] 1

end Semiring

/-! ### Kleene `S`-Algebra Structure on `FPS α S` (Idempotent Finite Copo-Semirings) -/

section KleeneSAlgebra

variable {α S : Type*} [CopoSemiring S] [Fintype S]

/-- Kleene star `r∗(w) = ∑_{n ∈ ω} r^n(w)` via `finSup` (`main.tex:114`). -/
noncomputable def kstar (r : FPS α S) : FPS α S :=
  ⟨fun w ↦ finSup (fun n : ℕ ↦ (r ^ n).coeff w)⟩

/-- Coefficient of `kstar r` at `w`. -/
theorem kstar_coeff (r : FPS α S) (w : List α) :
    (kstar r).coeff w = finSup (fun n : ℕ ↦ (r ^ n).coeff w) := by rfl

/-- `FPS α S` is a Kleene `S`-algebra whenever `S` is a finite additively idempotent
copo-semiring (`main.tex:163`). -/
@[expose, instance_reducible]
noncomputable def kleeneSAlgebraOfIdem (hidem : ∀ a : S, a + a = a) :
    KleeneSAlgebra S (FPS α S) where
  toSemiring := inferInstance
  le r₁ r₂ := ∀ w, r₁.coeff w ≤ r₂.coeff w
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁ h₂ w := (h₁ w).trans (h₂ w)
  le_antisymm _ _ h₁ h₂ := by ext w; exact le_antisymm (h₁ w) (h₂ w)
  sup := (· + ·)
  le_sup_left a b w := copo_le_add_right (a.coeff w) (b.coeff w)
  le_sup_right a b w := copo_le_add_left (a.coeff w) (b.coeff w)
  sup_le _ _ _ ha hb w := copo_add_le_of_idem hidem (ha w) (hb w)
  bot := 0
  bot_le _ _ := CopoSemiring.zero_le _
  add_eq_sup _ _ := rfl
  kstar := kstar
  one_le_kstar r w := by
    rw [kstar_coeff]
    simpa only [pow_zero] using le_finSup (fun n : ℕ ↦ (r ^ n).coeff w) 0
  mul_kstar_le_kstar r w := by
    rw [mul_coeff, kstar_coeff]
    refine copo_sum_le_of_idem hidem fun k hk ↦ ?_
    rw [kstar_coeff, mul_finSup hidem]
    refine finSup_le hidem fun n ↦ ?_
    have hpow : (r ^ (n + 1)).coeff w = (r * r ^ n).coeff w := by rw [pow_succ']
    calc r.coeff (w.take k) * (r ^ n).coeff (w.drop k)
        ≤ (r * r ^ n).coeff w := by
          rw [mul_coeff]
          exact copo_single_le_sum (f := fun j ↦ r.coeff (w.take j) * (r ^ n).coeff (w.drop j)) hk
      _ = (r ^ (n + 1)).coeff w := hpow.symm
      _ ≤ finSup (fun m : ℕ ↦ (r ^ m).coeff w) := le_finSup (fun m : ℕ ↦ (r ^ m).coeff w) (n + 1)
  kstar_mul_le_kstar r w := by
    rw [mul_coeff, kstar_coeff]
    refine copo_sum_le_of_idem hidem fun k hk ↦ ?_
    rw [kstar_coeff, finSup_mul hidem]
    refine finSup_le hidem fun n ↦ ?_
    have hpow : (r ^ (n + 1)).coeff w = (r ^ n * r).coeff w := by rw [pow_succ]
    calc (r ^ n).coeff (w.take k) * r.coeff (w.drop k)
        ≤ (r ^ n * r).coeff w := by
          rw [mul_coeff]
          exact copo_single_le_sum (f := fun j ↦ (r ^ n).coeff (w.take j) * r.coeff (w.drop j)) hk
      _ = (r ^ (n + 1)).coeff w := hpow.symm
      _ ≤ finSup (fun m : ℕ ↦ (r ^ m).coeff w) := le_finSup (fun m : ℕ ↦ (r ^ m).coeff w) (n + 1)
  mul_kstar_le_self r z h w := by
    have hpow : ∀ n : ℕ, ∀ u, (z * r ^ n).coeff u ≤ z.coeff u := by
      intro n
      induction n with
      | zero => intro u; rw [pow_zero, mul_one]
      | succ n ih =>
        intro u
        calc (z * r ^ (n + 1)).coeff u = ((z * r ^ n) * r).coeff u := by rw [pow_succ, mul_assoc]
          _ ≤ (z * r).coeff u := by
            rw [mul_coeff, mul_coeff]
            exact copo_sum_le_sum fun k _ ↦ copo_mul_le_mul (ih (u.take k)) le_rfl
          _ ≤ z.coeff u := h u
    rw [mul_coeff]
    refine copo_sum_le_of_idem hidem fun k hk ↦ ?_
    rw [kstar_coeff, mul_finSup hidem]
    refine finSup_le hidem fun n ↦ ?_
    have h1 : z.coeff (w.take k) * (r ^ n).coeff (w.drop k) ≤ (z * r ^ n).coeff w := by
      rw [mul_coeff]
      exact copo_single_le_sum (f := fun j ↦ z.coeff (w.take j) * (r ^ n).coeff (w.drop j)) hk
    exact h1.trans (hpow n w)
  kstar_mul_le_self r z h w := by
    have hpow : ∀ n : ℕ, ∀ u, (r ^ n * z).coeff u ≤ z.coeff u := by
      intro n
      induction n with
      | zero => intro u; rw [pow_zero, one_mul]
      | succ n ih =>
        intro u
        calc (r ^ (n + 1) * z).coeff u = (r * (r ^ n * z)).coeff u := by rw [pow_succ', mul_assoc]
          _ ≤ (r * z).coeff u := by
            rw [mul_coeff, mul_coeff]
            exact copo_sum_le_sum fun k _ ↦ copo_mul_le_mul le_rfl (ih (u.drop k))
          _ ≤ z.coeff u := h u
    rw [mul_coeff]
    refine copo_sum_le_of_idem hidem fun k hk ↦ ?_
    rw [kstar_coeff, finSup_mul hidem]
    refine finSup_le hidem fun n ↦ ?_
    have h1 : (r ^ n).coeff (w.take k) * z.coeff (w.drop k) ≤ (r ^ n * z).coeff w := by
      rw [mul_coeff]
      exact copo_single_le_sum (f := fun j ↦ (r ^ n).coeff (w.take j) * z.coeff (w.drop j)) hk
    exact h1.trans (hpow n w)
  sact := smulRight
  sact_add_left x y s := by ext w; simp only [smulRight_coeff, add_coeff, add_mul]
  sact_zero_left s := by ext w; simp only [smulRight_coeff, zero_coeff, zero_mul]
  sact_add_right x s t := by ext w; simp only [smulRight_coeff, add_coeff, mul_add]
  sact_zero_right x := by ext w; simp only [smulRight_coeff, zero_coeff, mul_zero]
  sact_one x := by ext w; simp only [smulRight_coeff, mul_one]
  sact_mul x s t := by ext w; simp only [smulRight_coeff, mul_assoc]
  mul_sact_eq_mul_right x y s := by
    ext w
    simp only [smulRight_coeff, mul_coeff, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
  mul_sact_eq_mul_left x y s := by
    ext w
    simp only [smulRight_coeff, mul_coeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, mul_comm (y.coeff (w.drop k)) s, ← mul_assoc]
  one_sact_star_le s w := by
    rw [smulRight_coeff, one_coeff, kstar_coeff]
    by_cases hw : w = []
    · subst hw
      simp only [↓reduceIte, one_mul]
      rw [← finSup_pow_eq_copoStar hidem s]
      refine finSup_mono hidem fun n ↦ ?_
      have hpow : ∀ m : ℕ, ((smulRight (1 : FPS α S) s) ^ m) = single [] (s ^ m) := by
        intro m
        induction m with
        | zero => rw [pow_zero, pow_zero, single_nil_one]
        | succ m ih =>
          rw [pow_succ, ih, pow_succ]
          have h1s : smulRight (1 : FPS α S) s = single [] s := by
            rw [← single_nil_one, single_smulRight, one_mul]
          rw [h1s, single_mul_single, List.nil_append]
      rw [hpow n, single_coeff]
      simp only [↓reduceIte, le_refl]
    · simp only [hw, ↓reduceIte, zero_mul]
      exact CopoSemiring.zero_le _

/-- For any finite copi-semiring `S`, `FPS α S` is canonically a Kleene `S`-algebra. -/
noncomputable instance instKleeneSAlgebraOfCopi {S' : Type*} [CopiSemiring S'] [Fintype S'] :
    KleeneSAlgebra S' (FPS α S') :=
  kleeneSAlgebraOfIdem CopiSemiring.add_idem

/-- The set `S^{rat}⟨⟨Σ*⟩⟩` of rational formal power series (`main.tex:114`). -/
inductive IsRationalSeries : FPS α S → Prop where
  /-- Every polynomial is rational. -/
  | of_poly {r : FPS α S} : IsPolynomial r → IsRationalSeries r
  /-- Rational series are closed under addition. -/
  | add {r₁ r₂ : FPS α S} : IsRationalSeries r₁ → IsRationalSeries r₂ → IsRationalSeries (r₁ + r₂)
  /-- Rational series are closed under Cauchy product. -/
  | mul {r₁ r₂ : FPS α S} : IsRationalSeries r₁ → IsRationalSeries r₂ → IsRationalSeries (r₁ * r₂)
  /-- Rational series are closed under right scalar multiplication. -/
  | smulRight {r : FPS α S} (s : S) : IsRationalSeries r → IsRationalSeries (r.smulRight s)
  /-- Rational series are closed under Kleene star. -/
  | kstar {r : FPS α S} : IsRationalSeries r → IsRationalSeries (kstar r)

end KleeneSAlgebra

end FPS

/-- The algebra `S^{rat}⟨⟨Σ*⟩⟩` of rational formal power series (`main.tex:114`). -/
@[ext]
structure RationalSeries (α S : Type*) [CopoSemiring S] [Fintype S] where
  /-- Underlying formal power series. -/
  val : FPS α S
  /-- Proof that `val` is rational. -/
  isRational : FPS.IsRationalSeries val

namespace RationalSeries

variable {α S : Type*} [CopoSemiring S] [Fintype S]

/-- `RationalSeries α S` inherits a `KleeneSAlgebra S` structure whenever `S` is additively
idempotent (`main.tex:163`). -/
@[instance_reducible]
noncomputable def kleeneSAlgebraOfIdem (hidem : ∀ a : S, a + a = a) :
    KleeneSAlgebra S (RationalSeries α S) :=
  let _instFPS : KleeneSAlgebra S (FPS α S) := FPS.kleeneSAlgebraOfIdem hidem
  { zero := ⟨0, .of_poly FPS.isPolynomial_zero⟩
    one := ⟨1, .of_poly FPS.isPolynomial_one⟩
    add := fun a b ↦ ⟨a.val + b.val, .add a.isRational b.isRational⟩
    mul := fun a b ↦ ⟨a.val * b.val, .mul a.isRational b.isRational⟩
    le := fun a b ↦ a.val ≤ b.val
    sup := fun a b ↦ ⟨a.val + b.val, .add a.isRational b.isRational⟩
    bot := ⟨0, .of_poly FPS.isPolynomial_zero⟩
    kstar := fun a ↦ ⟨FPS.kstar a.val, .kstar a.isRational⟩
    sact := fun a s ↦ ⟨a.val.smulRight s, .smulRight s a.isRational⟩
    nsmul := fun n a ↦ ⟨n • a.val, by
      induction n with
      | zero => simpa only [zero_nsmul] using FPS.IsRationalSeries.of_poly FPS.isPolynomial_zero
      | succ n ih => simpa only [succ_nsmul] using FPS.IsRationalSeries.add ih a.isRational⟩
    nsmul_zero := fun a ↦ RationalSeries.ext (zero_nsmul a.val)
    nsmul_succ := fun n a ↦ RationalSeries.ext (succ_nsmul a.val n)
    npow := fun n a ↦ ⟨a.val ^ n, by
      induction n with
      | zero => simpa only [pow_zero] using FPS.IsRationalSeries.of_poly FPS.isPolynomial_one
      | succ n ih => simpa only [pow_succ] using FPS.IsRationalSeries.mul ih a.isRational⟩
    npow_zero := fun a ↦ RationalSeries.ext (pow_zero a.val)
    npow_succ := fun n a ↦ RationalSeries.ext (pow_succ a.val n)
    add_assoc := fun a b c ↦ RationalSeries.ext (add_assoc a.val b.val c.val)
    zero_add := fun a ↦ RationalSeries.ext (zero_add a.val)
    add_zero := fun a ↦ RationalSeries.ext (add_zero a.val)
    add_comm := fun a b ↦ RationalSeries.ext (add_comm a.val b.val)
    left_distrib := fun a b c ↦ RationalSeries.ext (left_distrib a.val b.val c.val)
    right_distrib := fun a b c ↦ RationalSeries.ext (right_distrib a.val b.val c.val)
    zero_mul := fun a ↦ RationalSeries.ext (zero_mul a.val)
    mul_zero := fun a ↦ RationalSeries.ext (mul_zero a.val)
    mul_assoc := fun a b c ↦ RationalSeries.ext (mul_assoc a.val b.val c.val)
    one_mul := fun a ↦ RationalSeries.ext (one_mul a.val)
    mul_one := fun a ↦ RationalSeries.ext (mul_one a.val)
    le_refl := fun a ↦ le_refl a.val
    le_trans := fun a b c h₁ h₂ ↦ le_trans (a := a.val) h₁ h₂
    le_antisymm := fun a b h₁ h₂ ↦ RationalSeries.ext (le_antisymm h₁ h₂)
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
      RationalSeries.ext (by ext w; exact add_mul (a.val.coeff w) (b.val.coeff w) s)
    sact_zero_left := fun s ↦
      RationalSeries.ext (by ext w; exact zero_mul s)
    sact_add_right := fun a s t ↦
      RationalSeries.ext (by ext w; exact mul_add (a.val.coeff w) s t)
    sact_zero_right := fun a ↦
      RationalSeries.ext (by ext w; exact mul_zero (a.val.coeff w))
    sact_one := fun a ↦ RationalSeries.ext (by ext w; simp only [FPS.smulRight_coeff, mul_one])
    sact_mul := fun a s t ↦
      RationalSeries.ext (by ext w; simp only [FPS.smulRight_coeff, mul_assoc])
    mul_sact_eq_mul_right := fun a b s ↦
      RationalSeries.ext (KleeneSAlgebra.mul_sact_eq_mul_right a.val b.val s)
    mul_sact_eq_mul_left := fun a b s ↦
      RationalSeries.ext (KleeneSAlgebra.mul_sact_eq_mul_left a.val b.val s)
    one_sact_star_le := fun s ↦ KleeneSAlgebra.one_sact_star_le (X := FPS α S) s }

/-- For any finite copi-semiring `S`, `RationalSeries α S` is canonically a Kleene `S`-algebra. -/
noncomputable instance instKleeneSAlgebraOfCopi {S' : Type*} [CopiSemiring S'] [Fintype S'] :
    KleeneSAlgebra S' (RationalSeries α S') :=
  kleeneSAlgebraOfIdem CopiSemiring.add_idem

end RationalSeries

/-! ### Standard Language Interpretation `ℒ` and Surjectivity (`main.tex:169-176`) -/

section StdLang

variable {α S : Type*} [CopoSemiring S] [Fintype S]

/-- Standard language interpretation `ℒ : Exp(Σ, S) → S⟨⟨Σ*⟩⟩` (`main.tex:169`), defined for
any finite additively idempotent copo-semiring `S`. -/
noncomputable def stdLang (hidem : ∀ a : S, a + a = a) (e : KAExp α S) : FPS α S :=
  let _inst : KleeneSAlgebra S (FPS α S) := FPS.kleeneSAlgebraOfIdem hidem
  evalKA (fun a : α ↦ FPS.single [a] 1) e

/-- Characterization of `stdLang` as `evalKA` in `FPS α S`. -/
theorem stdLang_eq_evalKA (hidem : ∀ a : S, a + a = a) (e : KAExp α S) :
    stdLang hidem e =
      let _inst : KleeneSAlgebra S (FPS α S) := FPS.kleeneSAlgebraOfIdem hidem
      evalKA (fun a : α ↦ FPS.single [a] 1) e := by
  rfl

@[simp] theorem stdLang_char (hidem : ∀ a : S, a + a = a) (a : α) :
    stdLang hidem (.char a : KAExp α S) = FPS.single [a] 1 := by
  let _inst : KleeneSAlgebra S (FPS α S) := FPS.kleeneSAlgebraOfIdem hidem
  unfold stdLang
  exact evalKA_char (fun x : α ↦ FPS.single [x] (1 : S)) a

@[simp] theorem stdLang_sact (hidem : ∀ a : S, a + a = a) (e : KAExp α S) (s : S) :
    stdLang hidem (.sact e s) = (stdLang hidem e).smulRight s := by
  let _inst : KleeneSAlgebra S (FPS α S) := FPS.kleeneSAlgebraOfIdem hidem
  unfold stdLang
  exact evalKA_sact (fun x : α ↦ FPS.single [x] (1 : S)) e s

@[simp] theorem stdLang_add (hidem : ∀ a : S, a + a = a) (e f : KAExp α S) :
    stdLang hidem (.add e f) = stdLang hidem e + stdLang hidem f := by
  let _inst : KleeneSAlgebra S (FPS α S) := FPS.kleeneSAlgebraOfIdem hidem
  unfold stdLang
  exact evalKA_add (fun x : α ↦ FPS.single [x] (1 : S)) e f

@[simp] theorem stdLang_mul (hidem : ∀ a : S, a + a = a) (e f : KAExp α S) :
    stdLang hidem (.mul e f) = stdLang hidem e * stdLang hidem f := by
  let _inst : KleeneSAlgebra S (FPS α S) := FPS.kleeneSAlgebraOfIdem hidem
  unfold stdLang
  exact evalKA_mul (fun x : α ↦ FPS.single [x] (1 : S)) e f

@[simp] theorem stdLang_star (hidem : ∀ a : S, a + a = a) (e : KAExp α S) :
    stdLang hidem (.star e) = FPS.kstar (stdLang hidem e) := by
  let _inst : KleeneSAlgebra S (FPS α S) := FPS.kleeneSAlgebraOfIdem hidem
  unfold stdLang
  exact evalKA_star (fun x : α ↦ FPS.single [x] (1 : S)) e

@[simp] theorem stdLang_zero (hidem : ∀ a : S, a + a = a) :
    stdLang hidem (.zero : KAExp α S) = 0 := by
  let _inst : KleeneSAlgebra S (FPS α S) := FPS.kleeneSAlgebraOfIdem hidem
  unfold stdLang
  exact evalKA_zero (fun x : α ↦ FPS.single [x] (1 : S))

@[simp] theorem stdLang_one (hidem : ∀ a : S, a + a = a) :
    stdLang hidem (.one : KAExp α S) = 1 := by
  let _inst : KleeneSAlgebra S (FPS α S) := FPS.kleeneSAlgebraOfIdem hidem
  unfold stdLang
  exact evalKA_one (fun x : α ↦ FPS.single [x] (1 : S))

/-- Standard language interpretation valued in rational series `S^{rat}⟨⟨Σ*⟩⟩`. -/
noncomputable def stdLangRat (hidem : ∀ a : S, a + a = a) (e : KAExp α S) : RationalSeries α S :=
  let _inst : KleeneSAlgebra S (RationalSeries α S) := RationalSeries.kleeneSAlgebraOfIdem hidem
  evalKA (fun a : α ↦ ⟨FPS.single [a] 1, .of_poly (FPS.isPolynomial_single [a] 1)⟩) e

/-- Characterization of `stdLangRat` as `evalKA` in `RationalSeries α S`. -/
theorem stdLangRat_eq_evalKA (hidem : ∀ a : S, a + a = a) (e : KAExp α S) :
    stdLangRat hidem e =
      let _inst : KleeneSAlgebra S (RationalSeries α S) :=
        RationalSeries.kleeneSAlgebraOfIdem hidem
      evalKA (fun a : α ↦ ⟨FPS.single [a] 1, .of_poly (FPS.isPolynomial_single [a] 1)⟩) e := by
  rfl

/-- `(stdLangRat hidem e).val = stdLang hidem e`. -/
theorem stdLangRat_val (hidem : ∀ a : S, a + a = a) (e : KAExp α S) :
    (stdLangRat hidem e).val = stdLang hidem e := by
  let _instFPS : KleeneSAlgebra S (FPS α S) := FPS.kleeneSAlgebraOfIdem hidem
  let _instRat : KleeneSAlgebra S (RationalSeries α S) := RationalSeries.kleeneSAlgebraOfIdem hidem
  let hRat : α → RationalSeries α S :=
    fun a ↦ ⟨FPS.single [a] 1, .of_poly (FPS.isPolynomial_single [a] 1)⟩
  change (evalKA hRat e).val = stdLang hidem e
  induction e with
  | char a =>
    rw [evalKA_char, stdLang_char]
  | sact e s ih =>
    rw [evalKA_sact, stdLang_sact, ← ih]
    rfl
  | add e f ihe ihf =>
    rw [evalKA_add, stdLang_add, ← ihe, ← ihf]
    rfl
  | mul e f ihe ihf =>
    rw [evalKA_mul, stdLang_mul, ← ihe, ← ihf]
    rfl
  | star e ih =>
    rw [evalKA_star, stdLang_star, ← ih]
    rfl
  | zero =>
    rw [evalKA_zero, stdLang_zero]
    rfl
  | one =>
    rw [evalKA_one, stdLang_one]
    rfl

/-- Equational validity `S^{rat}⟨⟨Σ*⟩⟩ ⊨ e ≈ f` (`main.tex:166`). -/
@[expose] def RationalSeriesValid (hidem : ∀ a : S, a + a = a) (e f : KAExp α S) : Prop :=
  let _inst : KleeneSAlgebra S (RationalSeries α S) := RationalSeries.kleeneSAlgebraOfIdem hidem
  ∀ h : α → RationalSeries α S, evalKA h e = evalKA h f

/-- Expression representing a single word `w : List α`. -/
def wordToKAExp : List α → KAExp α S
  | [] => .one
  | a :: w => .mul (.char a) (wordToKAExp w)

/-- `stdLang` maps `wordToKAExp w` to the unit monomial `1w`. -/
theorem stdLang_wordToKAExp (hidem : ∀ a : S, a + a = a) (w : List α) :
    stdLang hidem (wordToKAExp (S := S) w) = FPS.single w 1 := by
  induction w with
  | nil =>
    simp only [wordToKAExp, stdLang_one, FPS.single_nil_one]
  | cons a w ih =>
    simp only [wordToKAExp, stdLang_mul, stdLang_char, ih, FPS.single_mul_single,
      List.singleton_append, one_mul]

private lemma list_sum_map_toList {β M : Type*} [AddCommMonoid M]
    (t : Finset β) (f : β → M) : (t.toList.map f).sum = ∑ x ∈ t, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- Every rational formal power series `r ∈ S^{rat}⟨⟨Σ*⟩⟩` is `ℒ(e)` for some `e : KAExp α S`
(`main.tex:175`, proof of Corollary 1). -/
theorem exists_kaExp_stdLangRat_eq (hidem : ∀ a : S, a + a = a) (r : RationalSeries α S) :
    ∃ e : KAExp α S, stdLangRat hidem e = r := by
  let _instFPS : KleeneSAlgebra S (FPS α S) := FPS.kleeneSAlgebraOfIdem hidem
  suffices ∀ s : FPS α S, FPS.IsRationalSeries s →
      ∃ e : KAExp α S, stdLang hidem e = s by
    obtain ⟨e, he⟩ := this r.val r.isRational
    exact ⟨e, RationalSeries.ext ((stdLangRat_val hidem e).trans he)⟩
  intro s hs
  induction hs with
  | @of_poly p hp =>
    classical
    let supp : Finset (List α) := hp.toFinset
    refine ⟨kaSum (supp.toList.map fun w ↦ KAExp.sact (wordToKAExp w) (p.coeff w)), ?_⟩
    have heval : stdLang hidem
        (kaSum (supp.toList.map fun w ↦ KAExp.sact (wordToKAExp w) (p.coeff w))) =
        ∑ w ∈ supp, FPS.single w (p.coeff w) := by
      unfold stdLang
      rw [evalKA_kaSum, List.map_map]
      have hmap : (supp.toList.map (evalKA (fun a : α ↦ FPS.single [a] (1 : S)) ∘
          fun w ↦ KAExp.sact (wordToKAExp w) (p.coeff w))) =
          supp.toList.map (fun w ↦ FPS.single w (p.coeff w)) := by
        refine List.map_congr_left fun w _ ↦ ?_
        simp only [Function.comp_apply, evalKA_sact]
        change (stdLang hidem (wordToKAExp (S := S) w)).smulRight (p.coeff w) =
          FPS.single w (p.coeff w)
        rw [stdLang_wordToKAExp hidem w, FPS.single_smulRight, one_mul]
      rw [hmap, list_sum_map_toList]
    rw [heval]
    ext u
    rw [FPS.finset_sum_coeff]
    by_cases hu : u ∈ supp
    · rw [Finset.sum_eq_single u]
      · simp only [FPS.single_coeff, ↓reduceIte]
      · intro w _ hne
        simp only [FPS.single_coeff, Ne.symm hne, ↓reduceIte]
      · intro h; exact absurd hu h
    · have hp0 : p.coeff u = 0 := by
        by_contra hne
        exact hu (hp.mem_toFinset.2 hne)
      rw [hp0]
      refine Finset.sum_eq_zero fun w hw ↦ ?_
      have hne : u ≠ w := fun h ↦ hu (h ▸ hw)
      simp only [FPS.single_coeff, hne, ↓reduceIte]
  | add _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨.add e₁ e₂, by rw [stdLang_add, he₁, he₂]⟩
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨.mul e₁ e₂, by rw [stdLang_mul, he₁, he₂]⟩
  | smulRight c _ ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨.sact e c, by rw [stdLang_sact, he]⟩
  | kstar _ ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨.star e, by rw [stdLang_star, he]⟩

end StdLang

/-- Substituting expressions `σ : α → KAExp β S` for letters in `e : KAExp α S`. -/
def substKAExp {α β S : Type*} (σ : α → KAExp β S) : KAExp α S → KAExp β S
  | .char a => σ a
  | .sact e s => .sact (substKAExp σ e) s
  | .add e f => .add (substKAExp σ e) (substKAExp σ f)
  | .mul e f => .mul (substKAExp σ e) (substKAExp σ f)
  | .star e => .star (substKAExp σ e)
  | .zero => .zero
  | .one => .one

/-- Evaluation of a substituted expression equals evaluation under the composed assignment. -/
theorem evalKA_substKAExp {α β S X : Type*} [CopoSemiring S] [Fintype S] [KleeneSAlgebra S X]
    (h : β → X) (σ : α → KAExp β S) (e : KAExp α S) :
    evalKA h (substKAExp σ e) = evalKA (fun a ↦ evalKA h (σ a)) e := by
  induction e with
  | char a => simp only [substKAExp, evalKA_char]
  | sact e s ih => simp only [substKAExp, evalKA_sact, ih]
  | add e f ihe ihf => simp only [substKAExp, evalKA_add, ihe, ihf]
  | mul e f ihe ihf => simp only [substKAExp, evalKA_mul, ihe, ihf]
  | star e ih => simp only [substKAExp, evalKA_star, ih]
  | zero => simp only [substKAExp, evalKA_zero]
  | one => simp only [substKAExp, evalKA_one]

/-! ### Source Note Counterexample: Necessity of Additive Idempotence of `S` (`main.tex:165-173`) -/

/-- Counterexample showing that for a non-idempotent finite copo-semiring (`TruncThree`),
`KA(S) ⊨ 1 + 1 ≈ 1` holds (every Kleene `S`-algebra is idempotent by Definition 1), whereas
`1 + 1 ≠ 1` in `S⟨⟨Σ*⟩⟩`, so `S^{rat}⟨⟨Σ*⟩⟩` is not a Kleene `S`-algebra and the literal
statement of `thm:EK` / `coro:EK` (`main.tex:165-173`) requires additive idempotence of `S`. -/
theorem truncThree_counterexample_non_idem :
    KAValid (α := Unit) TruncThree (.add .one .one) .one ∧
    ((1 : FPS Unit TruncThree) + 1) ≠ 1 := by
  refine ⟨?_, ?_⟩
  · intro X _ h
    simp only [evalKA_add, evalKA_one, add_idem]
  · intro h
    have hc := congrArg (fun r : FPS Unit TruncThree ↦ r.coeff []) h
    simp only [FPS.add_coeff, FPS.one_coeff, ↓reduceIte] at hc
    exact TruncThree.one_add_one_ne_one hc

end Papers.arxiv_2407_07570
