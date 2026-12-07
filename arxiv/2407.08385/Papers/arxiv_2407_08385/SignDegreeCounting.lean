module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Chandrima Kayal, Rajat
   Mittal, Manaswi Paraashar, Nitin Saurabh, "Approximate Degree Composition for Recursive
   Functions", arXiv:2407.08385, https://arxiv.org/abs/2407.08385. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08385.FullSignDegree
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting High Sign-Degree Functions and Recursive Composition (Theorems 5.8 & 5.9)

This module proves Theorems 5.8 and 5.9 of `arXiv:2407.08385` unconditionally under standard Lean
axioms:

* **Theorem 5.8 (`th: full sign degree`, Saks 1993 / Anthony 1995)**: via Cover's theorem for
  linear sign-pattern counting, all but a `2 / 2^{2^{n - 1}}` fraction of `n`-bit Boolean
  functions have sign degree strictly greater than `n / 5` (for `n ≥ 30`).
* **Theorem 5.9 (`th: recursive function composition`)**: for any `t`-bit Boolean function `h` with
  linear sign degree `deg_±(h) ≥ α t` (`α > 0`) and recursion depth `d ≥ 2`, both `f ∘ h^d` and
  `h^d ∘ g` satisfy approximate-degree composition up to a `t`-dependent factor.
-/

public section

namespace Papers.arxiv_2407_08385

open Finset Function Cslib Cslib.BitString Cslib.QueryComplexity
open scoped NNReal

/-! ### Theorem 5.8: Saks (1993) / Anthony (1995) — Almost all functions have high sign degree -/

/-- Cover's theorem for linear threshold / sign-pattern counting: a `d`-dimensional real subspace
`V ⊆ (α → ℝ)` can strictly sign-realize at most `2 * ∑_{j < d} (#S - 1).choose j` Boolean
functions on any nonempty finite set `S : Finset α`. -/
private theorem card_signPatterns_le {α : Type*} [Finite α] [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) (V : Submodule ℝ (α → ℝ))
    [DecidablePred fun f : S → Bool => ∃ p ∈ V, ∀ x : S, 0 < signVal (f x) * p x.1] :
    #{f : S → Bool | ∃ p ∈ V, ∀ x : S, 0 < signVal (f x) * p x.1} ≤
      2 * ∑ j ∈ range (Module.finrank ℝ V), (#S - 1).choose j := by
  classical
  -- Induct on `#S` generalizing `S` and `V`.
  obtain ⟨m, hm⟩ : ∃ m, #S = m + 1 := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.2 hS)
  induction m generalizing S V with
  | zero =>
    have hS1 : #S = 1 := hm
    obtain ⟨x₀, hx₀⟩ := card_eq_one.1 hS1
    rw [hS1, Nat.sub_self]
    rcases Nat.eq_zero_or_pos (Module.finrank ℝ V) with hV0 | hVpos
    · have hVbot : V = ⊥ := Submodule.finrank_eq_zero.1 hV0
      have hempty : (univ.filter fun f : S → Bool =>
          ∃ p ∈ V, ∀ x : S, 0 < signVal (f x) * p x.1) = ∅ := by
        rw [filter_eq_empty_iff]
        rintro f _ ⟨p, hp, hpos⟩
        rw [hVbot, Submodule.mem_bot] at hp
        have := hpos ⟨x₀, by simp [hx₀]⟩
        simp [hp] at this
      rw [hempty, card_empty]
      exact Nat.zero_le _
    · have hcard_all : #(univ : Finset (S → Bool)) = 2 := by
        simp [Fintype.card_pi, hS1]
      have hge1 : 1 ≤ ∑ j ∈ range (Module.finrank ℝ V), (0 : ℕ).choose j := by
        calc 1 = (0 : ℕ).choose 0 := by simp
          _ ≤ ∑ j ∈ range (Module.finrank ℝ V), (0 : ℕ).choose j :=
              single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 hVpos)
      calc #{f : S → Bool | ∃ p ∈ V, ∀ x : S, 0 < signVal (f x) * p x.1}
          ≤ #(univ : Finset (S → Bool)) := card_filter_le _ _
        _ = 2 := hcard_all
        _ ≤ 2 * ∑ j ∈ range (Module.finrank ℝ V), (0 : ℕ).choose j := by omega
  | succ m ih =>
    obtain ⟨x₀, hx₀⟩ := hS
    let S' : Finset α := S.erase x₀
    have hS'_card : #S' = m + 1 := by
      rw [card_erase_of_mem hx₀, hm]; omega
    have hS'_ne : S'.Nonempty := card_pos.1 (by omega)
    let ev : V →ₗ[ℝ] ℝ :=
      { toFun := fun p => p.1 x₀
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    -- If every `p ∈ V` vanishes at `x₀`, no sign pattern on `S` is realized.
    by_cases hev : LinearMap.ker ev = ⊤
    · have hempty : (univ.filter fun f : S → Bool =>
          ∃ p ∈ V, ∀ x : S, 0 < signVal (f x) * p x.1) = ∅ := by
        rw [filter_eq_empty_iff]
        rintro f _ ⟨p, hp, hpos⟩
        have hker : (⟨p, hp⟩ : V) ∈ LinearMap.ker ev := by rw [hev]; trivial
        have h0 : p x₀ = 0 := hker
        have := hpos ⟨x₀, hx₀⟩
        simp [h0] at this
      rw [hempty, card_empty]
      exact Nat.zero_le _
    · -- `ev` is nonzero, hence surjective onto `ℝ`, so `finrank (ker ev) + 1 = finrank V`.
      have hrange : LinearMap.range ev = ⊤ := by
        have hne0 : ∃ v : V, ev v ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hev
          rw [Submodule.eq_top_iff']
          intro v; exact hall v
        obtain ⟨v, hv⟩ := hne0
        rw [Submodule.eq_top_iff']
        intro c
        exact ⟨(c / ev v) • v, by simp [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
      have hrank : Module.finrank ℝ (LinearMap.ker ev) + 1 = Module.finrank ℝ V := by
        have h := LinearMap.finrank_range_add_finrank_ker ev
        rw [hrange, finrank_top, Module.finrank_self] at h
        omega
      let V₀ : Submodule ℝ (α → ℝ) := (LinearMap.ker ev).map V.subtype
      have hV0_rank : Module.finrank ℝ V₀ = Module.finrank ℝ V - 1 := by
        have hEq : Module.finrank ℝ V₀ = Module.finrank ℝ (LinearMap.ker ev) :=
          (Submodule.equivMapOfInjective V.subtype Subtype.val_injective
            (LinearMap.ker ev)).symm.finrank_eq
        omega
      -- Partition realized functions `A` on `S` by their restriction to `S'`.
      let res (f : S → Bool) : S' → Bool := fun y => f ⟨y.1, mem_of_mem_erase y.2⟩
      let A : Finset (S → Bool) :=
        univ.filter fun f => ∃ p ∈ V, ∀ x : S, 0 < signVal (f x) * p x.1
      let B : Finset (S' → Bool) :=
        univ.filter fun g => ∃ p ∈ V, ∀ y : S', 0 < signVal (g y) * p y.1
      let C : Finset (S' → Bool) :=
        univ.filter fun g => ∃ p ∈ V₀, ∀ y : S', 0 < signVal (g y) * p y.1
      -- Each fiber of `res` over `g` has size ≤ 2, and size = 2 forces `g ∈ C`.
      have hA_le : #A ≤ #B + #C := by
        have hfib : #A = ∑ g ∈ B, #(A.filter fun f => res f = g) := by
          rw [← card_biUnion]
          · congr 1
            ext f
            simp only [mem_biUnion, mem_filter]
            constructor
            · intro hf
              refine ⟨res f, mem_filter.2 ⟨mem_univ _, ?_⟩, hf, rfl⟩
              obtain ⟨p, hp, hpos⟩ := (mem_filter.1 hf).2
              exact ⟨p, hp, fun y => hpos ⟨y.1, mem_of_mem_erase y.2⟩⟩
            · rintro ⟨_, _, hf, _⟩; exact hf
          · intro g₁ _ g₂ _ hne
            simp only [Function.onFun, Finset.disjoint_left]
            intro f hf₁ hf₂
            exact hne ((mem_filter.1 hf₁).2.symm.trans (mem_filter.1 hf₂).2)
        have hfib_le (g : S' → Bool) (hg : g ∈ B) :
            #(A.filter fun f => res f = g) ≤ 1 + if g ∈ C then 1 else 0 := by
          have hcard_le2 : #(A.filter fun f => res f = g) ≤ 2 := by
            have hinj : Set.InjOn (fun f : S → Bool => f ⟨x₀, hx₀⟩)
                (A.filter fun f => res f = g : Set (S → Bool)) := by
              intro f₁ hf₁ f₂ hf₂ hval
              simp only [mem_coe, mem_filter] at hf₁ hf₂
              funext ⟨x, hx⟩
              by_cases hxx : x = x₀
              · subst hxx; exact hval
              · have hx' : x ∈ S' := mem_erase.2 ⟨hxx, hx⟩
                exact congr_fun (hf₁.2.trans hf₂.2.symm) ⟨x, hx'⟩
            calc #(A.filter fun f => res f = g)
                = #((A.filter fun f => res f = g).image fun f => f ⟨x₀, hx₀⟩) :=
                  (card_image_of_injOn hinj).symm
              _ ≤ #(univ : Finset Bool) := card_le_card (subset_univ _)
              _ = 2 := by simp
          by_cases hgC : g ∈ C
          · simp only [hgC, ↓reduceIte]; exact hcard_le2
          · simp only [hgC, ↓reduceIte, add_zero]
            by_contra hgt
            push Not at hgt
            obtain ⟨f₁, hf₁, f₂, hf₂, hne⟩ := one_lt_card.1 hgt
            simp only [mem_filter, mem_univ, true_and, A] at hf₁ hf₂
            have hdiff : f₁ ⟨x₀, hx₀⟩ ≠ f₂ ⟨x₀, hx₀⟩ := by
              intro heq
              apply hne
              funext ⟨x, hx⟩
              by_cases hxx : x = x₀
              · subst hxx; exact heq
              · exact congr_fun (hf₁.2.trans hf₂.2.symm) ⟨x, mem_erase.2 ⟨hxx, hx⟩⟩
            obtain ⟨p₁, hp₁, hpos₁⟩ := hf₁.1
            obtain ⟨p₂, hp₂, hpos₂⟩ := hf₂.1
            -- One of `p₁ x₀, p₂ x₀` is positive and the other is negative.
            have hpair : ∃ qpos ∈ V, ∃ qneg ∈ V,
                0 < qpos x₀ ∧ qneg x₀ < 0 ∧
                (∀ y : S', 0 < signVal (g y) * qpos y.1) ∧
                (∀ y : S', 0 < signVal (g y) * qneg y.1) := by
              cases hb1 : f₁ ⟨x₀, hx₀⟩ <;> cases hb2 : f₂ ⟨x₀, hx₀⟩
              · exact (hdiff (hb1.trans hb2.symm)).elim
              · refine ⟨p₁, hp₁, p₂, hp₂, ?_, ?_, ?_, ?_⟩
                · simpa [hb1] using hpos₁ ⟨x₀, hx₀⟩
                · simpa [hb2] using hpos₂ ⟨x₀, hx₀⟩
                · intro y; rw [← hf₁.2]; exact hpos₁ ⟨y.1, mem_of_mem_erase y.2⟩
                · intro y; rw [← hf₂.2]; exact hpos₂ ⟨y.1, mem_of_mem_erase y.2⟩
              · refine ⟨p₂, hp₂, p₁, hp₁, ?_, ?_, ?_, ?_⟩
                · simpa [hb2] using hpos₂ ⟨x₀, hx₀⟩
                · simpa [hb1] using hpos₁ ⟨x₀, hx₀⟩
                · intro y; rw [← hf₂.2]; exact hpos₂ ⟨y.1, mem_of_mem_erase y.2⟩
                · intro y; rw [← hf₁.2]; exact hpos₁ ⟨y.1, mem_of_mem_erase y.2⟩
              · exact (hdiff (hb1.trans hb2.symm)).elim
            obtain ⟨qp, hqp, qn, hqn, hqp0, hqn0, hqp_g, hqn_g⟩ := hpair
            let q : α → ℝ := (-qn x₀) • qp + (qp x₀) • qn
            have hqV : q ∈ V := V.add_mem (V.smul_mem _ hqp) (V.smul_mem _ hqn)
            have hq0 : q x₀ = 0 := by simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            have hqV0 : q ∈ V₀ := ⟨⟨q, hqV⟩, hq0, rfl⟩
            have hg_in_C : g ∈ C := by
              refine mem_filter.2 ⟨mem_univ g, q, hqV0, fun y => ?_⟩
              simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              have : signVal (g y) * (-qn x₀ * qp y.1 + qp x₀ * qn y.1) =
                  (-qn x₀) * (signVal (g y) * qp y.1) + qp x₀ * (signVal (g y) * qn y.1) := by ring
              rw [this]
              exact add_pos (mul_pos (by linarith) (hqp_g y)) (mul_pos hqp0 (hqn_g y))
            exact hgC hg_in_C
        calc #A = ∑ g ∈ B, #(A.filter fun f => res f = g) := hfib
          _ ≤ ∑ g ∈ B, (1 + if g ∈ C then 1 else 0) := sum_le_sum hfib_le
          _ = #B + ∑ g ∈ B, (if g ∈ C then 1 else 0) := by
              rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
          _ ≤ #B + ∑ g : S' → Bool, (if g ∈ C then 1 else 0) :=
              Nat.add_le_add_left (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) #B
          _ = #B + #C := by simp
      have hB_le := ih S' hS'_ne V hS'_card
      have hC_le := ih S' hS'_ne V₀ hS'_card
      rw [hS'_card, Nat.add_sub_cancel] at hB_le hC_le
      rw [hV0_rank] at hC_le
      rw [hm, Nat.add_sub_cancel]
      set d := Module.finrank ℝ V
      have hd1 : 1 ≤ d := by omega
      have hpascal :
          ∑ j ∈ range d, m.choose j + ∑ j ∈ range (d - 1), m.choose j =
            ∑ j ∈ range d, (m + 1).choose j := by
        obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
        rw [hd']
        simp only [Nat.add_sub_cancel]
        rw [sum_range_succ', sum_range_succ' (fun j => (m + 1).choose j)]
        simp only [Nat.choose_zero_right, Nat.choose_succ_succ]
        rw [show ∑ k ∈ range d', m.choose (k + 1) + 1 + ∑ j ∈ range d', m.choose j =
            (∑ k ∈ range d', m.choose (k + 1) + ∑ j ∈ range d', m.choose j) + 1 by omega,
          ← sum_add_distrib]
        congr 1
        exact sum_congr rfl fun _ _ => Nat.add_comm _ _
      calc #A ≤ #B + #C := hA_le
        _ ≤ 2 * ∑ j ∈ range d, m.choose j + 2 * ∑ j ∈ range (d - 1), m.choose j :=
            Nat.add_le_add hB_le hC_le
        _ = 2 * (∑ j ∈ range d, m.choose j + ∑ j ∈ range (d - 1), m.choose j) := by ring
        _ = 2 * ∑ j ∈ range d, (m + 1).choose j := by rw [hpascal]

/-- Elementary upper bound on the partial sum of binomial coefficients:
`∑_{j < M} k.choose j ≤ (k + 1) ^ M` for `k ≥ 1`. -/
private theorem sum_choose_le_pow {k : ℕ} (hk : 1 ≤ k) (M : ℕ) :
    ∑ j ∈ range M, k.choose j ≤ (k + 1) ^ M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, pow_succ]
    have hch : k.choose M ≤ k ^ M := by
      have hfac : k.descFactorial M = M.factorial * k.choose M :=
        Nat.descFactorial_eq_factorial_mul_choose k M
      have hdesc : k.descFactorial M ≤ k ^ M := Nat.descFactorial_le_pow k M
      have hfpos : 1 ≤ M.factorial := Nat.factorial_pos M
      nlinarith
    have hle : k ^ M ≤ (k + 1) ^ M := Nat.pow_le_pow_left (Nat.le_succ k) M
    have h2 : 2 ≤ k + 1 := by omega
    calc ∑ j ∈ range M, k.choose j + k.choose M
        ≤ (k + 1) ^ M + (k + 1) ^ M := Nat.add_le_add ih (hch.trans hle)
      _ = (k + 1) ^ M * 2 := by ring
      _ ≤ (k + 1) ^ M * (k + 1) := Nat.mul_le_mul_left _ h2

/-- Elementary binomial tail bound: `((∑_{k ≤ n/5} C(n, k)))^5 ≤ 16^n`. -/
private theorem sum_choose_fifth_pow_five_le (n : ℕ) :
    (∑ k ∈ range (n / 5 + 1), n.choose k) ^ 5 ≤ 16 ^ n := by
  have hreal : ((∑ k ∈ range (n / 5 + 1), n.choose k : ℕ) : ℝ) ^ 5 ≤ (16 : ℝ) ^ n := by
    set D := n / 5
    have hbinom : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (1 / 3 : ℝ) ^ k = (4 / 3 : ℝ) ^ n := by
      rw [show (4 / 3 : ℝ) ^ n = ((1 / 3 : ℝ) + 1) ^ n by norm_num, add_pow]
      exact sum_congr rfl fun k _ => by simp [mul_comm]
    have hsub : ∑ k ∈ range (D + 1), (n.choose k : ℝ) * (1 / 3 : ℝ) ^ D ≤ (4 / 3 : ℝ) ^ n := by
      calc ∑ k ∈ range (D + 1), (n.choose k : ℝ) * (1 / 3 : ℝ) ^ D
          ≤ ∑ k ∈ range (D + 1), (n.choose k : ℝ) * (1 / 3 : ℝ) ^ k :=
            sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one (by norm_num) (by norm_num)
                (Nat.lt_succ_iff.1 (mem_range.1 hk)))
              (Nat.cast_nonneg _)
        _ ≤ ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (1 / 3 : ℝ) ^ k :=
            sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => by positivity
        _ = (4 / 3 : ℝ) ^ n := hbinom
    have hM_le : ((∑ k ∈ range (D + 1), n.choose k : ℕ) : ℝ) ≤ (3 : ℝ) ^ D * (4 / 3 : ℝ) ^ n := by
      rw [← sum_mul] at hsub
      rw [Nat.cast_sum]
      have h3D : (0 : ℝ) < (3 : ℝ) ^ D := by positivity
      have := mul_le_mul_of_nonneg_left hsub h3D.le
      rw [← mul_assoc, mul_comm ((3 : ℝ) ^ D), mul_assoc, ← mul_pow] at this
      norm_num at this
      linarith
    calc ((∑ k ∈ range (D + 1), n.choose k : ℕ) : ℝ) ^ 5
        ≤ ((3 : ℝ) ^ D * (4 / 3 : ℝ) ^ n) ^ 5 := pow_le_pow_left₀ (by positivity) hM_le 5
      _ = (3 : ℝ) ^ (5 * D) * ((4 / 3 : ℝ) ^ 5) ^ n := by
          rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm D 5, Nat.mul_comm n 5]
      _ ≤ (3 : ℝ) ^ n * ((4 / 3 : ℝ) ^ 5) ^ n := by
          gcongr
          · norm_num
          · omega
      _ = (3 * (4 / 3 : ℝ) ^ 5) ^ n := (mul_pow _ _ n).symm
      _ ≤ (16 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) (by norm_num) n
  exact_mod_cast hreal

/-- Elementary polynomial-vs-exponential bound: `32 * n ^ 5 ≤ 2 ^ n` for all `n ≥ 30`. -/
private theorem thirty_two_mul_pow_five_le_two_pow {n : ℕ} (hn : 30 ≤ n) :
    32 * n ^ 5 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ' 2 k]
    have hstep : (k + 1) ^ 5 ≤ 2 * k ^ 5 := by
      have h1 : 5 * k ^ 4 + 10 * k ^ 3 + 10 * k ^ 2 + 5 * k + 1 ≤ k ^ 5 := by
        have h10k3 : 10 * k ^ 3 ≤ k ^ 4 := by
          rw [pow_succ]; nlinarith [Nat.pow_pos (n := 3) (by omega : 0 < k)]
        have h10k2 : 10 * k ^ 2 ≤ k ^ 4 :=
          (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right (by omega) (by decide))).trans h10k3
        have h5k : 5 * k + 1 ≤ k ^ 4 := (by nlinarith : 5 * k + 1 ≤ 10 * k ^ 2).trans h10k2
        have h30 : 30 * k ^ 4 ≤ k ^ 5 := by
          rw [pow_succ]; nlinarith [Nat.pow_pos (n := 4) (by omega : 0 < k)]
        omega
      have hexp : (k + 1) ^ 5 = k ^ 5 + (5 * k ^ 4 + 10 * k ^ 3 + 10 * k ^ 2 + 5 * k + 1) := by ring
      omega
    calc 32 * (k + 1) ^ 5 ≤ 32 * (2 * k ^ 5) := Nat.mul_le_mul_left 32 hstep
      _ = 2 * (32 * k ^ 5) := by ring
      _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih

/-- Theorem 5.8 (`th: full sign degree`, Saks 1993 / Anthony 1995), quantitative form: for every
`n ≥ 30`, the fraction of `n`-bit Boolean functions with `deg_±(f) ≤ n / 5` is at most
`2 / 2 ^ (2 ^ (n - 1))`. -/
theorem theorem_5_8_almost_all_high_sign_degree_bound {n : ℕ} (hn : 30 ≤ n) :
    (#{f : BooleanFunction n | signDegree f ≤ n / 5} : ℝ) / (2 ^ (2 ^ n) : ℝ) ≤
      2 / (2 : ℝ) ^ (2 ^ (n - 1)) := by
  classical
  set D := n / 5
  set M := ∑ k ∈ range (D + 1), n.choose k
  -- Bound `finrank (lowDegree ℝ (Fin n) D) ≤ M`.
  have hfinrank : Module.finrank ℝ (lowDegree ℝ (Fin n) D) ≤ M := by
    let gens : Finset (Finset (Fin n)) := univ.filter fun S : Finset (Fin n) => #S ≤ D
    have hgens_card : #gens = M := by
      have hbi : gens = (range (D + 1)).biUnion fun k =>
          univ.filter fun S : Finset (Fin n) => #S = k := by
        ext S; simp [gens]
      rw [hbi, card_biUnion]
      · refine sum_congr rfl fun k _ => ?_
        rw [show (univ.filter fun S : Finset (Fin n) => #S = k) =
            powersetCard k (univ : Finset (Fin n)) by ext S; simp,
          card_powersetCard, card_univ, Fintype.card_fin]
      · intro k₁ _ k₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro S h1 h2
        simp only [mem_filter, mem_univ, true_and] at h1 h2; exact hne (h1.symm.trans h2)
    have hspan : lowDegree ℝ (Fin n) D =
        Submodule.span ℝ ((fun S => monomial ℝ S) '' (gens : Set (Finset (Fin n)))) := by
      unfold lowDegree
      congr 1; ext p; simp [gens]
    rw [hspan]
    calc Module.finrank ℝ
          (Submodule.span ℝ ((fun S => monomial ℝ S) '' (gens : Set (Finset (Fin n)))))
        ≤ #((gens.image fun S => monomial ℝ S)) := by
          rw [← Finset.coe_image]
          exact (finrank_span_le_card _).trans (by simp)
      _ ≤ #gens := card_image_le
      _ = M := hgens_card
  -- Apply Cover's counting bound to `S = univ : Finset (BitString n)` and `V = lowDegree D`.
  have hcover : #{f : BooleanFunction n | signDegree f ≤ D} ≤ 2 ^ (n * M + 1) := by
    let U : Finset (BitString n) := univ
    let e : BooleanFunction n ≃ (U → Bool) :=
      { toFun := fun f x => f x.1
        invFun := fun g x => g ⟨x, mem_univ x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hcard_eq : #{f : BooleanFunction n | signDegree f ≤ D} ≤
        #{g : U → Bool |
          ∃ p ∈ lowDegree ℝ (Fin n) D, ∀ x : U, 0 < signVal (g x) * p x.1} := by
      have himg : (univ.filter fun f : BooleanFunction n => signDegree f ≤ D).image e ⊆
          univ.filter fun g : U → Bool =>
            ∃ p ∈ lowDegree ℝ (Fin n) D, ∀ x : U, 0 < signVal (g x) * p x.1 := by
        intro g hg
        obtain ⟨f, hf, rfl⟩ := mem_image.1 hg
        have hsd : signDegree f ≤ D := (mem_filter.1 hf).2
        obtain ⟨p, hp, hpos⟩ := exists_mem_lowDegree_signDegree f
        exact mem_filter.2 ⟨mem_univ _, p, lowDegree_mono hsd hp, fun x => hpos x.1⟩
      calc #{f : BooleanFunction n | signDegree f ≤ D}
          = #((univ.filter fun f : BooleanFunction n => signDegree f ≤ D).image e) :=
            (card_image_of_injective _ e.injective).symm
        _ ≤ _ := card_le_card himg
    have hcov := card_signPatterns_le U univ_nonempty (lowDegree ℝ (Fin n) D)
    have huniv : #U = 2 ^ n := by simp [U, BitString]
    rw [huniv] at hcov
    have h2n : 1 ≤ 2 ^ n - 1 := by
      have : 2 ≤ 2 ^ n :=
        le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
      omega
    have hsum_le : ∑ j ∈ range (Module.finrank ℝ (lowDegree ℝ (Fin n) D)), (2 ^ n - 1).choose j ≤
        (2 ^ n) ^ M := by
      calc ∑ j ∈ range (Module.finrank ℝ (lowDegree ℝ (Fin n) D)), (2 ^ n - 1).choose j
          ≤ ∑ j ∈ range M, (2 ^ n - 1).choose j :=
            sum_le_sum_of_subset_of_nonneg (range_mono hfinrank) fun _ _ _ => Nat.zero_le _
        _ ≤ (2 ^ n - 1 + 1) ^ M := sum_choose_le_pow h2n M
        _ = (2 ^ n) ^ M := by
            have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 two_pos
            rw [Nat.sub_add_cancel this]
    calc #{f : BooleanFunction n | signDegree f ≤ D}
        ≤ 2 * ∑ j ∈ range (Module.finrank ℝ (lowDegree ℝ (Fin n) D)), (2 ^ n - 1).choose j :=
          hcard_eq.trans hcov
      _ ≤ 2 * (2 ^ n) ^ M := Nat.mul_le_mul_left 2 hsum_le
      _ = 2 ^ (n * M + 1) := by rw [← pow_mul, pow_succ']
  -- Show `n * M ≤ 2 ^ (n - 1)` from `M^5 ≤ 16^n` and `32 * n^5 ≤ 2^n`.
  have hnM_le : n * M ≤ 2 ^ (n - 1) := by
    have hM5 : M ^ 5 ≤ 16 ^ n := sum_choose_fifth_pow_five_le n
    have h32 : 32 * n ^ 5 ≤ 2 ^ n := thirty_two_mul_pow_five_le_two_pow hn
    have hpow5 : (n * M) ^ 5 ≤ (2 ^ (n - 1)) ^ 5 := by
      have h1 : 32 * (n * M) ^ 5 ≤ 32 ^ n := by
        calc 32 * (n * M) ^ 5 = (32 * n ^ 5) * M ^ 5 := by ring
          _ ≤ 2 ^ n * 16 ^ n := Nat.mul_le_mul h32 hM5
          _ = 32 ^ n := by rw [← mul_pow]; norm_num
      have h2 : 32 ^ n = 32 * (2 ^ (n - 1)) ^ 5 := by
        calc 32 ^ n = (2 ^ 5) ^ n := by norm_num
          _ = 2 ^ (5 * n) := by rw [← pow_mul]
          _ = 2 ^ (5 + 5 * (n - 1)) := by congr 1; omega
          _ = 2 ^ 5 * 2 ^ (5 * (n - 1)) := by rw [pow_add]
          _ = 32 * (2 ^ (n - 1)) ^ 5 := by rw [← pow_mul, Nat.mul_comm 5]; norm_num
      omega
    by_contra hgt
    push Not at hgt
    have : (2 ^ (n - 1)) ^ 5 < (n * M) ^ 5 := Nat.pow_lt_pow_left hgt (by decide)
    omega
  have hcoverR : (#{f : BooleanFunction n | signDegree f ≤ D} : ℝ) ≤ (2 : ℝ) ^ (n * M + 1) := by
    exact_mod_cast hcover
  have h2n_eq : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    have hn1 : n = (n - 1) + 1 := by omega
    conv_lhs => rw [hn1, pow_succ]
    ring
  calc (#{f : BooleanFunction n | signDegree f ≤ D} : ℝ) / (2 ^ (2 ^ n) : ℝ)
      ≤ (2 : ℝ) ^ (n * M + 1) / (2 : ℝ) ^ (2 ^ n) := by gcongr
    _ ≤ (2 : ℝ) ^ (2 ^ (n - 1) + 1) / (2 : ℝ) ^ (2 ^ n) := by
        gcongr
        norm_num
    _ = 2 / (2 : ℝ) ^ (2 ^ (n - 1)) := by
        rw [h2n_eq, pow_add, pow_succ]
        have hpos : (2 : ℝ) ^ (2 ^ (n - 1)) ≠ 0 := by positivity
        field_simp [hpos]
        ring

/-- Theorem 5.8 (`th: full sign degree`, Saks 1993 / Anthony 1995), asymptotic form: as `n → ∞`,
the fraction of `n`-bit Boolean functions with `deg_±(f) > n / 5` tends to `1`. -/
theorem theorem_5_8_almost_all_high_sign_degree :
    Filter.Tendsto
      (fun n : ℕ => (#{f : BooleanFunction n | n / 5 < signDegree f} : ℝ) / (2 ^ (2 ^ n) : ℝ))
      Filter.atTop (nhds 1) := by
  classical
  have hbad : Filter.Tendsto
      (fun n : ℕ => (#{f : BooleanFunction n | signDegree f ≤ n / 5} : ℝ) / (2 ^ (2 ^ n) : ℝ))
      Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by
      have h1 : Filter.Tendsto (fun k : ℕ => (2 : ℝ) * (2⁻¹ : ℝ) ^ k) Filter.atTop (nhds (2 * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 2
      rw [mul_zero] at h1
      have hsub : Filter.Tendsto (fun n : ℕ => 2 ^ (n - 1)) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_mono (fun n => Nat.lt_two_pow_self.le)
          (Filter.tendsto_sub_atTop_nat 1)
      simpa only [Function.comp_def, inv_pow, div_eq_mul_inv] using h1.comp hsub)
    rw [Filter.eventually_atTop]
    refine ⟨30, fun n hn => ?_⟩
    rw [Real.norm_of_nonneg (by positivity)]
    exact theorem_5_8_almost_all_high_sign_degree_bound hn
  have heq : ∀ n : ℕ,
      (#{f : BooleanFunction n | n / 5 < signDegree f} : ℝ) / (2 ^ (2 ^ n) : ℝ) =
        1 - (#{f : BooleanFunction n | signDegree f ≤ n / 5} : ℝ) / (2 ^ (2 ^ n) : ℝ) := by
    intro n
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (BooleanFunction n)))
      (fun f => signDegree f ≤ n / 5)
    have hnot : (univ.filter fun f : BooleanFunction n => ¬signDegree f ≤ n / 5) =
        univ.filter fun f : BooleanFunction n => n / 5 < signDegree f := by
      ext f; simp [not_le]
    rw [hnot] at htot
    have huniv : (#(univ : Finset (BooleanFunction n)) : ℝ) = (2 ^ (2 ^ n) : ℝ) := by
      simp [BooleanFunction, BitString]
    have htotR : (#{f : BooleanFunction n | signDegree f ≤ n / 5} : ℝ) +
        (#{f : BooleanFunction n | n / 5 < signDegree f} : ℝ) = (2 ^ (2 ^ n) : ℝ) := by
      rw [← huniv, ← Nat.cast_add, htot]
    have hne : (2 ^ (2 ^ n) : ℝ) ≠ 0 := by positivity
    field_simp [hne]
    linarith
  simp_rw [heq]
  simpa using tendsto_const_nhds.sub hbad

/-! ### Theorem 5.9: Tight composition for recursive functions with full sign degree -/

/-- `recBool amp (d + 1)` equals `boolComp amp (recBool amp d)` up to `finCongr (pow_succ' t d)`. -/
theorem recBool_succ_eq_boolComp_left {t : ℕ} (amp : BooleanFunction t) (d : ℕ)
    (x : BitString (t ^ (d + 1))) :
    recBool amp (d + 1) x =
      boolComp amp (recBool amp d) (fun k => x (finCongr (pow_succ' t d).symm k)) := by
  induction d with
  | zero =>
    change amp (splitBlock (x : BitString (t ^ 0 * t)) ⟨0, Nat.one_pos⟩) =
      amp fun i => splitBlock (fun k => x (finCongr (pow_succ' t 0).symm k)) i ⟨0, Nat.one_pos⟩
    congr 1; funext i
    change x (finProdFinEquiv (⟨0, Nat.one_pos⟩, i)) =
      x (finCongr (pow_succ' t 0).symm (finProdFinEquiv (i, ⟨0, Nat.one_pos⟩)))
    congr 1; ext
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast]
    simp
  | succ d ih =>
    change recBool amp (d + 1) (fun i => amp (splitBlock x i)) = _
    rw [ih (fun i => amp (splitBlock x i))]
    simp only [boolComp_apply, recBool_succ]
    congr 1; funext a
    congr 1; funext b
    change amp (splitBlock x (finCongr (pow_succ' t d).symm (finProdFinEquiv (a, b)))) = _
    congr 1; funext l
    change x (finProdFinEquiv (finCongr (pow_succ' t d).symm (finProdFinEquiv (a, b)), l)) =
      x (finCongr (pow_succ' t (d + 1)).symm (finProdFinEquiv (a, finProdFinEquiv (b, l))))
    congr 1; ext
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast, pow_succ]
    ring

/-- Coordinate-bijection invariance of `approxDegree` for `boolComp` in the outer argument. -/
private theorem approxDegree_boolComp_left_of_equiv {n₁ n₂ m : ℕ} {f₁ : BooleanFunction n₁}
    {f₂ : BooleanFunction n₂} (e : Fin n₁ ≃ Fin n₂)
    (h : ∀ x : BitString n₁, f₁ x = f₂ (fun j => x (e.symm j)))
    (g : BooleanFunction m) (ε : ℝ≥0) :
    approxDegree ε (boolComp f₁ g) = approxDegree ε (boolComp f₂ g) := by
  let E : Fin (n₁ * m) ≃ Fin (n₂ * m) :=
    finProdFinEquiv.symm.trans ((e.prodCongr (Equiv.refl (Fin m))).trans finProdFinEquiv)
  have heq : boolComp f₁ g = fun x => boolComp f₂ g (fun k => x (E.symm k)) := by
    funext x
    simp only [boolComp_apply]
    rw [h]
    congr 1; funext j; congr 1; funext l
    change x (finProdFinEquiv (e.symm j, l)) = x (E.symm (finProdFinEquiv (j, l)))
    congr 1
    simp [E]
  rw [heq]
  exact approxDegree_comp_equiv (boolComp f₂ g) E.symm ε

/-- Coordinate-bijection invariance of `approxDegree` for `boolComp` in the inner argument. -/
private theorem approxDegree_boolComp_right_of_equiv {n m₁ m₂ : ℕ} (f : BooleanFunction n)
    {g₁ : BooleanFunction m₁} {g₂ : BooleanFunction m₂} (e : Fin m₁ ≃ Fin m₂)
    (h : ∀ x : BitString m₁, g₁ x = g₂ (fun j => x (e.symm j))) (ε : ℝ≥0) :
    approxDegree ε (boolComp f g₁) = approxDegree ε (boolComp f g₂) := by
  let E : Fin (n * m₁) ≃ Fin (n * m₂) :=
    finProdFinEquiv.symm.trans (((Equiv.refl (Fin n)).prodCongr e).trans finProdFinEquiv)
  have heq : boolComp f g₁ = fun x => boolComp f g₂ (fun k => x (E.symm k)) := by
    funext x
    simp only [boolComp_apply]
    congr 1; funext i
    rw [h]
    congr 1; funext l
    change x (finProdFinEquiv (i, e.symm l)) = x (E.symm (finProdFinEquiv (i, l)))
    congr 1
    simp [E]
  rw [heq]
  exact approxDegree_comp_equiv (boolComp f g₂) E.symm ε

/-- Theorem 5.9 (`th: recursive function composition`): When `amp_t` has linear sign degree
`deg_±(amp_t) ≥ α t` (`α > 0`), approximate degree composes WITHOUT polylog loss whenever
`t = Ω(log n)`:
1. Outer recursive: `adeg(amp_t^d) * adeg(g) ≤ C * adeg(amp_t^d ∘ g)` for `t ≥ clog₂(6 * t^d) + 1`.
2. Inner recursive: `adeg(f) * adeg(amp_t^d) ≤ C * adeg(f ∘ amp_t^d)` for `t ≥ clog₂(6 * n) + 1`. -/
theorem theorem_5_9_recursive_full_sign_degree_comp {α : ℝ} (hα : 0 < α) :
    ∃ C : ℕ, 0 < C ∧
      (∀ {t d m : ℕ}, 1 ≤ d → Nat.clog 2 (6 * t ^ d) + 1 ≤ t →
        ∀ (amp : BooleanFunction t) (g : BooleanFunction m),
          α * (t : ℝ) ≤ signDegree amp →
          approxDegree (1 / 3) (recBool amp d) * approxDegree (1 / 3) g ≤
            C * approxDegree (1 / 3) (boolComp (recBool amp d) g)) ∧
      (∀ {n t d : ℕ}, 1 ≤ n → 1 ≤ d → Nat.clog 2 (6 * n) + 1 ≤ t →
        ∀ (f : BooleanFunction n) (amp : BooleanFunction t),
          α * (t : ℝ) ≤ signDegree amp →
          approxDegree (1 / 3) f * approxDegree (1 / 3) (recBool amp d) ≤
            C * approxDegree (1 / 3) (boolComp f (recBool amp d))) := by
  obtain ⟨C₅₁, hC₅₁, hamp⟩ := lemma_5_1_full_sign_degree_amplifier hα
  obtain ⟨C_rob, hC_rob, hrob⟩ := theorem_2_6_robust_comp
  refine ⟨C₅₁ * C_rob, Nat.mul_pos hC₅₁ hC_rob, ?_, ?_⟩
  · intro t d m hd ht amp g hsd
    have ht1 : 1 ≤ t := by omega
    have htd_pos : 1 ≤ t ^ d := Nat.one_le_pow d t ht1
    have hsd_pos : 1 ≤ approxDegree (1 / 3) amp := by
      have h1 : 0 < α * (t : ℝ) := mul_pos hα (by exact_mod_cast ht1)
      have h2 : 1 ≤ signDegree amp := by
        have : (0 : ℝ) < (signDegree amp : ℝ) := h1.trans_le hsd
        exact_mod_cast this
      exact h2.trans (signDegree_le_approxDegree (by norm_num) amp)
    have hlow := hamp htd_pos ht (recBool amp d) amp g hsd
    have hassoc : approxDegree (1 / 3) (boolComp (recBool amp d) (boolComp amp g)) =
        approxDegree (1 / 3) (boolComp amp (boolComp (recBool amp d) g)) := by
      rw [approxDegree_boolComp_assoc (recBool amp d) amp g (1 / 3),
        approxDegree_boolComp_assoc amp (recBool amp d) g (1 / 3)]
      exact approxDegree_boolComp_left_of_equiv (finCongr (pow_succ' t d))
        (recBool_succ_eq_boolComp_left amp d) g (1 / 3)
    have hup := hrob amp (boolComp (recBool amp d) g)
    have hchain : approxDegree (1 / 3) (recBool amp d) * approxDegree (1 / 3) amp *
        approxDegree (1 / 3) g ≤
        (C₅₁ * C_rob) * approxDegree (1 / 3) amp *
          approxDegree (1 / 3) (boolComp (recBool amp d) g) := by
      calc approxDegree (1 / 3) (recBool amp d) * approxDegree (1 / 3) amp * approxDegree (1 / 3) g
          ≤ C₅₁ * approxDegree (1 / 3) (boolComp (recBool amp d) (boolComp amp g)) := hlow
        _ = C₅₁ * approxDegree (1 / 3) (boolComp amp (boolComp (recBool amp d) g)) := by rw [hassoc]
        _ ≤ C₅₁ * (C_rob * approxDegree (1 / 3) amp *
              approxDegree (1 / 3) (boolComp (recBool amp d) g)) := Nat.mul_le_mul_left _ hup
        _ = (C₅₁ * C_rob) * approxDegree (1 / 3) amp *
              approxDegree (1 / 3) (boolComp (recBool amp d) g) := by ring
    exact Nat.le_of_mul_le_mul_left
      (by simpa only [mul_left_comm, mul_assoc] using hchain) hsd_pos
  · intro n t d hn hd ht f amp hsd
    have ht1 : 1 ≤ t := by omega
    have hsd_pos : 1 ≤ approxDegree (1 / 3) amp := by
      have h1 : 0 < α * (t : ℝ) := mul_pos hα (by exact_mod_cast ht1)
      have h2 : 1 ≤ signDegree amp := by
        have : (0 : ℝ) < (signDegree amp : ℝ) := h1.trans_le hsd
        exact_mod_cast this
      exact h2.trans (signDegree_le_approxDegree (by norm_num) amp)
    have hlow := hamp hn ht f amp (recBool amp d) hsd
    have hassoc : approxDegree (1 / 3) (boolComp f (boolComp amp (recBool amp d))) =
        approxDegree (1 / 3) (boolComp (boolComp f (recBool amp d)) amp) := by
      rw [← approxDegree_boolComp_assoc f (recBool amp d) amp (1 / 3)]
      exact (approxDegree_boolComp_right_of_equiv f (finCongr (pow_succ' t d))
        (recBool_succ_eq_boolComp_left amp d) (1 / 3)).symm
    have hup := hrob (boolComp f (recBool amp d)) amp
    have hchain : approxDegree (1 / 3) f * approxDegree (1 / 3) amp *
        approxDegree (1 / 3) (recBool amp d) ≤
        (C₅₁ * C_rob) * approxDegree (1 / 3) (boolComp f (recBool amp d)) *
          approxDegree (1 / 3) amp := by
      calc approxDegree (1 / 3) f * approxDegree (1 / 3) amp * approxDegree (1 / 3) (recBool amp d)
          ≤ C₅₁ * approxDegree (1 / 3) (boolComp f (boolComp amp (recBool amp d))) := hlow
        _ = C₅₁ * approxDegree (1 / 3) (boolComp (boolComp f (recBool amp d)) amp) := by rw [hassoc]
        _ ≤ C₅₁ * (C_rob * approxDegree (1 / 3) (boolComp f (recBool amp d)) *
              approxDegree (1 / 3) amp) := Nat.mul_le_mul_left _ hup
        _ = (C₅₁ * C_rob) * approxDegree (1 / 3) (boolComp f (recBool amp d)) *
              approxDegree (1 / 3) amp := by ring
    exact Nat.le_of_mul_le_mul_right
      (by
        calc approxDegree (1 / 3) f * approxDegree (1 / 3) (recBool amp d) *
              approxDegree (1 / 3) amp
            = approxDegree (1 / 3) f * approxDegree (1 / 3) amp *
                approxDegree (1 / 3) (recBool amp d) := by ring
          _ ≤ (C₅₁ * C_rob) * approxDegree (1 / 3) (boolComp f (recBool amp d)) *
                approxDegree (1 / 3) amp := hchain) hsd_pos

end Papers.arxiv_2407_08385
