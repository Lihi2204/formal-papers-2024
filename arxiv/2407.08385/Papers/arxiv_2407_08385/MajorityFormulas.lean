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

public import Papers.arxiv_2407_08385.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Short monotone formulas for majority (Goldreich 2020 and Valiant 1984)

This module proves Theorems 2.11 and 2.12 of `arXiv:2407.08385` unconditionally under standard
Lean axioms via the probabilistic method on complete recursive trees:

* **Goldreich (2020)** (`theorem_2_11_goldreich_maj`): `Maj_n` is a projection of `Maj_3^d` for
  `d = O(log n)`.
* **Valiant (1984)** (`theorem_2_12_valiant_maj`): `Maj_n` is a projection of
  `(AND_2 ∘ OR_2)^d` for `d = O(log n)`.

## Main definitions

* `Papers.arxiv_2407_08385.bernoulliEvalProb`: acceptance probability of a Boolean function under
  i.i.d. `Bernoulli(p)` input bits.

## Main results

* `Papers.arxiv_2407_08385.theorem_2_11_goldreich_maj`: `Maj_n ≤_proj Maj_3^d` for
  `d ≤ 6 * Nat.clog 2 (n + 2) + 8`.
* `Papers.arxiv_2407_08385.theorem_2_12_valiant_maj`: `Maj_n ≤_proj (AND_2 ∘ OR_2)^d` for
  `d ≤ 10 * Nat.clog 2 (n + 2) + 12`.
-/

public section

namespace Papers.arxiv_2407_08385

open Finset Cslib Cslib.BitString

/-! ### Generic probabilistic amplification on complete `t`-ary trees -/

/-- Acceptance probability of a `t`-bit Boolean function `h` on i.i.d. `Bernoulli(p)` bits. -/
def bernoulliEvalProb {t : ℕ} (h : BooleanFunction t) (p : ℝ) : ℝ :=
  ∑ z : BitString t, (if h z then (1 : ℝ) else 0) *
    ∏ i : Fin t, if z i then p else 1 - p

/-- Number of leaf assignments `ω : Fin m → Fin N` on which `g (eval ω) = true` when a single
random choice returns `true` with fraction `p = #{a | c a = true} / N`. -/
private theorem count_eval_eq_bernoulli_prob {t N : ℕ} (hN : 0 < N) (h : BooleanFunction t)
    (c : Fin N → Bool) :
    (#{ω : Fin t → Fin N | h (fun i => c (ω i)) = true} : ℝ) / (N : ℝ) ^ t =
      bernoulliEvalProb h ((#{a : Fin N | c a = true} : ℝ) / N) := by
  classical
  set k : ℕ := #{a : Fin N | c a = true}
  have hk_false : #{a : Fin N | c a = false} = N - k := by
    have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin N)))
      (fun a => c a = true)
    simp only [Bool.not_eq_true, card_univ, Fintype.card_fin] at htot
    omega
  have hfiber (z : BitString t) :
      (#{ω : Fin t → Fin N | (fun i => c (ω i)) = z} : ℝ) =
        ∏ i : Fin t, if z i then (k : ℝ) else ((N : ℝ) - k) := by
    have hset : (univ.filter fun ω : Fin t → Fin N => (fun i => c (ω i)) = z) =
        Fintype.piFinset (fun i : Fin t => univ.filter fun a : Fin N => c a = z i) := by
      ext ω
      simp [Fintype.mem_piFinset, funext_iff]
    rw [hset, Fintype.card_piFinset, Nat.cast_prod]
    refine prod_congr rfl fun i _ => ?_
    cases hzi : z i
    · simp only [Bool.false_eq_true, ↓reduceIte, hk_false]
      have hkN : k ≤ N := (card_filter_le _ _).trans_eq (by simp)
      exact Nat.cast_sub hkN
    · simp only [↓reduceIte, k]
  have hpart : (#{ω : Fin t → Fin N | h (fun i => c (ω i)) = true} : ℝ) =
      ∑ z : BitString t, (if h z then (1 : ℝ) else 0) *
        (#{ω : Fin t → Fin N | (fun i => c (ω i)) = z} : ℝ) := by
    have hsum : ∑ ω : Fin t → Fin N, (if h (fun i => c (ω i)) = true then (1 : ℝ) else 0) =
        ∑ z : BitString t, ∑ ω ∈ univ.filter (fun ω : Fin t → Fin N => (fun i => c (ω i)) = z),
          (if h (fun i => c (ω i)) = true then (1 : ℝ) else 0) := by
      rw [← sum_fiberwise_of_maps_to (g := fun ω i => c (ω i)) (t := (univ : Finset (BitString t)))
        (fun _ _ => mem_univ _)]
    rw [card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    calc (∑ ω : Fin t → Fin N, if h (fun i => c (ω i)) = true then (1 : ℝ) else 0)
        = ∑ z : BitString t, ∑ ω ∈ univ.filter (fun ω : Fin t → Fin N => (fun i => c (ω i)) = z),
            (if h (fun i => c (ω i)) = true then (1 : ℝ) else 0) := hsum
      _ = ∑ z : BitString t, (if h z then (1 : ℝ) else 0) *
            (#{ω : Fin t → Fin N | (fun i => c (ω i)) = z} : ℝ) := by
          refine sum_congr rfl fun z _ => ?_
          have hcongr : ∑ ω ∈ univ.filter (fun ω : Fin t → Fin N => (fun i => c (ω i)) = z),
              (if h (fun i => c (ω i)) = true then (1 : ℝ) else 0) =
              ∑ _ω ∈ univ.filter (fun ω : Fin t → Fin N => (fun i => c (ω i)) = z),
              (if h z then (1 : ℝ) else 0) :=
            sum_congr rfl fun ω hω => by rw [(mem_filter.1 hω).2]
          rw [hcongr, sum_const, nsmul_eq_mul, mul_comm]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  rw [hpart, sum_div, bernoulliEvalProb]
  refine sum_congr rfl fun z _ => ?_
  rw [hfiber z, mul_div_assoc]
  congr 1
  rw [show (N : ℝ) ^ t = ∏ _i : Fin t, (N : ℝ) by simp, ← prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  cases z i
  · simp only [Bool.false_eq_true, ↓reduceIte]
    field_simp [hN0]
  · simp only [↓reduceIte]

/-- Iterating `recBool h d` on i.i.d. uniform leaf choices iterates `bernoulliEvalProb h`. -/
private theorem count_recBool_eq_iterate {t N : ℕ} (hN : 0 < N) (h : BooleanFunction t)
    (c : Fin N → Bool) (d : ℕ) :
    (#{ω : Fin (t ^ d) → Fin N | recBool h d (fun j => c (ω j)) = true} : ℝ) /
      (N : ℝ) ^ (t ^ d) =
      (bernoulliEvalProb h)^[d] ((#{a : Fin N | c a = true} : ℝ) / N) := by
  classical
  induction d generalizing N c with
  | zero =>
    simp only [Function.iterate_zero, id_eq, recBool_zero]
    have hcard : #{ω : Fin (t ^ 0) → Fin N | c (ω ⟨0, Nat.one_pos⟩) = true} =
        #{a : Fin N | c a = true} := by
      refine card_bij (fun ω _ => ω ⟨0, Nat.one_pos⟩) (fun ω hω => ?_)
        (fun ω₁ _ ω₂ _ h12 => ?_) (fun a ha => ?_)
      · simp only [mem_filter, mem_univ, true_and] at hω ⊢
        exact hω
      · funext i
        have hi : i = ⟨0, Nat.one_pos⟩ := Fin.ext (by
          change i.1 = 0
          have hlt : i.1 < 1 := Nat.pow_zero t ▸ i.2
          omega)
        rw [hi]; exact h12
      · simp only [mem_filter, mem_univ, true_and] at ha
        exact ⟨fun _ => a, by simp only [mem_filter, mem_univ, true_and]; exact ha, rfl⟩
    rw [show (N : ℝ) ^ (t ^ 0) = (N : ℝ) by rw [pow_zero, pow_one]]
    exact congrArg (fun m : ℕ => (m : ℝ) / (N : ℝ)) hcard
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    -- Group `Fin (t^(d+1)) → Fin N` into `Fin (t^d) → (Fin t → Fin N)` using `finProdFinEquiv`.
    let e : (Fin (t ^ (d + 1)) → Fin N) ≃ (Fin (t ^ d) → (Fin t → Fin N)) :=
      { toFun := fun ω i j => ω (finProdFinEquiv (i, j))
        invFun := fun ωs k => ωs (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
        left_inv := fun ω => funext fun k =>
          congrArg ω (finProdFinEquiv.apply_symm_apply (k : Fin (t ^ d * t)))
        right_inv := fun ωs => funext fun i => funext fun j => by simp }
    have hcard_eq : #{ω : Fin (t ^ (d + 1)) → Fin N |
        recBool h (d + 1) (fun k => c (ω k)) = true} =
        #{ωs : Fin (t ^ d) → (Fin t → Fin N) |
          recBool h d (fun i => h (fun j => c (ωs i j))) = true} := by
      refine card_nbij e (fun ω hω => ?_) (fun _ _ _ _ h12 => e.injective h12) (fun ωs hωs => ?_)
      · simp only [mem_coe, mem_filter, mem_univ, true_and] at hω ⊢
        exact hω
      · refine ⟨e.symm ωs, ?_, e.apply_symm_apply ωs⟩
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hωs ⊢
        change recBool h d (fun i => h (fun j => c (e.symm ωs (finProdFinEquiv (i, j))))) = true
        convert hωs using 2
        funext i
        congr 1
        funext j
        simp [e]
    -- Apply IH to `N' = N ^ t` and `c' : Fin (N ^ t) → Bool` encoding `h` on `Fin t → Fin N`!
    let fEquiv : (Fin t → Fin N) ≃ Fin (N ^ t) :=
      Fintype.equivFinOfCardEq (by simp)
    let c' : Fin (N ^ t) → Bool := fun a => h (fun j => c (fEquiv.symm a j))
    have hN' : 0 < N ^ t := Nat.pow_pos hN
    have hcard_c' : #{ωs : Fin (t ^ d) → (Fin t → Fin N) |
        recBool h d (fun i => h (fun j => c (ωs i j))) = true} =
        #{ω' : Fin (t ^ d) → Fin (N ^ t) | recBool h d (fun i => c' (ω' i)) = true} := by
      let e2 : (Fin (t ^ d) → (Fin t → Fin N)) ≃ (Fin (t ^ d) → Fin (N ^ t)) :=
        Equiv.piCongrRight fun _ => fEquiv
      refine card_nbij e2 (fun ωs hωs => ?_) (fun _ _ _ _ h12 => e2.injective h12)
        (fun ω' hω' => ?_)
      · simp only [mem_coe, mem_filter, mem_univ, true_and] at hωs ⊢
        simpa [e2, c'] using hωs
      · refine ⟨e2.symm ω', ?_, e2.apply_symm_apply ω'⟩
        simp only [mem_coe, mem_filter, mem_univ, true_and] at hω' ⊢
        simpa [e2, c'] using hω'
    have hc'_count : #{a : Fin (N ^ t) | c' a = true} =
        #{ω : Fin t → Fin N | h (fun j => c (ω j)) = true} := by
      refine card_nbij fEquiv.symm (fun a ha => ?_)
        (fun _ _ _ _ h12 => fEquiv.symm.injective h12) (fun ω hω => ?_)
      · simpa [c'] using ha
      · exact ⟨fEquiv ω, by simpa [c'] using hω, fEquiv.symm_apply_apply ω⟩
    rw [hcard_eq, hcard_c', pow_succ', pow_mul]
    have hih := ih hN' c'
    rw [Nat.cast_pow] at hih
    rw [hih, hc'_count, count_eval_eq_bernoulli_prob hN h c]

/-- Probabilistic method criterion: if there is a finite pool of `N ≥ 1` leaf substitutions
`choices : Fin N → Bool ⊕ Fin n` such that after `d` iterations of `bernoulliEvalProb h`, the
error probability on every `x ∈ {0,1}^n` is strictly less than `2^(-n)`, then `f ≤_proj h^d`. -/
private theorem isProjection_recBool_of_prob_lt {n t d N : ℕ} (hN : 0 < N)
    (f : BooleanFunction n) (h : BooleanFunction t) (choices : Fin N → Bool ⊕ Fin n)
    (herr : ∀ x : BitString n,
      (if f x then
        1 - (bernoulliEvalProb h)^[d]
          ((#{a : Fin N | Sum.elim id x (choices a) = true} : ℝ) / N)
      else
        (bernoulliEvalProb h)^[d]
          ((#{a : Fin N | Sum.elim id x (choices a) = true} : ℝ) / N)) < (2 : ℝ)⁻¹ ^ n) :
    IsProjection f (recBool h d) := by
  classical
  set M : ℝ := (N : ℝ) ^ (t ^ d)
  have hM : 0 < M := by positivity
  let bad (x : BitString n) (ω : Fin (t ^ d) → Fin N) : Prop :=
    recBool h d (fun j => Sum.elim id x (choices (ω j))) ≠ f x
  have hbad_x (x : BitString n) : (#{ω : Fin (t ^ d) →
    Fin N | bad x ω} : ℝ) < (2 : ℝ)⁻¹ ^ n * M := by
    have hprob := count_recBool_eq_iterate hN h (fun a => Sum.elim id x (choices a)) d
    have hlt := herr x
    rcases Bool.eq_false_or_eq_true (f x) with hfx | hfx
    · simp only [hfx, ↓reduceIte] at hlt
      have htot := card_filter_add_card_filter_not (s := (univ : Finset (Fin (t ^ d) → Fin N)))
        (fun ω => recBool h d (fun j => Sum.elim id x (choices (ω j))) = true)
      have hcard_univ : (#(univ : Finset (Fin (t ^ d) → Fin N)) : ℝ) = M := by
        simp [M]
      have heq : #{ω : Fin (t ^ d) → Fin N | bad x ω} =
          #{ω : Fin (t ^ d) →
            Fin N | ¬recBool h d (fun j => Sum.elim id x (choices (ω j))) = true} := by
        congr 1; ext ω; simp [bad, hfx]
      rw [heq]
      have hsub : (#{ω : Fin (t ^ d) → Fin N |
          ¬recBool h d (fun j => Sum.elim id x (choices (ω j))) = true} : ℝ) / M =
          1 - (#{ω : Fin (t ^ d) → Fin N |
            recBool h d (fun j => Sum.elim id x (choices (ω j))) = true} : ℝ) / M := by
        have htotR : (#{ω : Fin (t ^ d) → Fin N |
            recBool h d (fun j => Sum.elim id x (choices (ω j))) = true} : ℝ) +
          (#{ω : Fin (t ^ d) → Fin N |
            ¬recBool h d (fun j => Sum.elim id x (choices (ω j))) = true} : ℝ) = M := by
          rw [← hcard_univ, ← Nat.cast_add, htot]
        field_simp [hM.ne']
        linarith
      rw [← hprob, ← hsub, div_lt_iff₀ hM] at hlt
      exact hlt
    · simp only [hfx, Bool.false_eq_true, ↓reduceIte] at hlt
      have heq : #{ω : Fin (t ^ d) → Fin N | bad x ω} =
          #{ω : Fin (t ^ d) →
            Fin N | recBool h d (fun j => Sum.elim id x (choices (ω j))) = true} := by
        congr 1; ext ω; simp [bad, hfx]
      rw [heq]
      rw [← hprob, div_lt_iff₀ hM] at hlt
      exact hlt
  -- Sum over all `x : BitString n` and swap sums to find a good `ω`.
  have hsum_lt : ∑ ω : Fin (t ^ d) → Fin N, (#{x : BitString n | bad x ω} : ℝ) < M := by
    have hswap : ∑ ω : Fin (t ^ d) → Fin N, (#{x : BitString n | bad x ω} : ℝ) =
        ∑ x : BitString n, (#{ω : Fin (t ^ d) → Fin N | bad x ω} : ℝ) := by
      simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact sum_comm
    rw [hswap]
    calc ∑ x : BitString n, (#{ω : Fin (t ^ d) → Fin N | bad x ω} : ℝ)
        < ∑ _x : BitString n, (2 : ℝ)⁻¹ ^ n * M :=
          sum_lt_sum_of_nonempty univ_nonempty fun x _ => hbad_x x
      _ = (2 : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ n * M) := by simp [BitString]
      _ = M := by rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
  obtain ⟨ω₀, hω₀⟩ : ∃ ω₀ : Fin (t ^ d) → Fin N, #{x : BitString n | bad x ω₀} = 0 := by
    by_contra hall
    push Not at hall
    have hge : M ≤ ∑ ω : Fin (t ^ d) → Fin N, (#{x : BitString n | bad x ω} : ℝ) := by
      calc M = ∑ _ω : Fin (t ^ d) → Fin N, (1 : ℝ) := by simp [M]
        _ ≤ ∑ ω : Fin (t ^ d) → Fin N, (#{x : BitString n | bad x ω} : ℝ) :=
            sum_le_sum fun ω _ => by exact_mod_cast Nat.one_le_iff_ne_zero.2 (hall ω)
    linarith
  refine ⟨fun j => choices (ω₀ j), fun x => ?_⟩
  by_contra hne
  have hmem : x ∈ univ.filter (fun x => bad x ω₀) := mem_filter.2 ⟨mem_univ x, Ne.symm hne⟩
  rw [card_eq_zero] at hω₀
  simp [hω₀] at hmem

/-! ### Theorem 2.11: Goldreich's `Maj_3^d` construction for `Maj_n` -/

private theorem bernoulliEvalProb_maj3 (p : ℝ) :
    bernoulliEvalProb maj3 p = 3 * p ^ 2 - 2 * p ^ 3 := by
  unfold bernoulliEvalProb
  let e : BitString 3 ≃ Bool × Bool × Bool :=
    { toFun := fun z => (z 0, z 1, z 2)
      invFun := fun t => ![t.1, t.2.1, t.2.2]
      left_inv := fun z => funext fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  rw [Fintype.sum_equiv e _ (fun t =>
    (if ((t.1 && t.2.1) || (t.2.1 && t.2.2) || (t.1 && t.2.2)) then (1 : ℝ) else 0) *
      ((if t.1 then p else 1 - p) * (if t.2.1 then p else 1 - p) * (if t.2.2 then p else 1 - p)))
    (fun z => by simp [e, maj3_apply, Fin.prod_univ_three, mul_assoc])]
  simp [Fintype.sum_prod_type]
  ring

private theorem maj3_prob_symm (p : ℝ) :
    bernoulliEvalProb maj3 (1 - p) = 1 - bernoulliEvalProb maj3 p := by
  rw [bernoulliEvalProb_maj3, bernoulliEvalProb_maj3]; ring

private theorem maj3_prob_iterate_symm (d : ℕ) (p : ℝ) :
    (bernoulliEvalProb maj3)^[d] (1 - p) = 1 - (bernoulliEvalProb maj3)^[d] p := by
  induction d generalizing p with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, maj3_prob_symm, ih]

private theorem maj3_prob_mono {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    bernoulliEvalProb maj3 p ≤ bernoulliEvalProb maj3 q := by
  rw [bernoulliEvalProb_maj3, bernoulliEvalProb_maj3]
  have hfact : (3 * q ^ 2 - 2 * q ^ 3) - (3 * p ^ 2 - 2 * p ^ 3) =
      (q - p) * (3 * (q + p) - 2 * (q ^ 2 + q * p + p ^ 2)) := by ring
  have hpos : 0 ≤ 3 * (q + p) - 2 * (q ^ 2 + q * p + p ^ 2) := by
    have : 2 * (q ^ 2 + q * p + p ^ 2) ≤ 3 * (q + p) := by nlinarith
    linarith
  nlinarith

private theorem maj3_prob_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ bernoulliEvalProb maj3 p ∧ bernoulliEvalProb maj3 p ≤ 1 := by
  constructor
  · have := maj3_prob_mono le_rfl hp0 hp1
    simp only [bernoulliEvalProb_maj3] at this
    rw [bernoulliEvalProb_maj3]; linarith
  · have := maj3_prob_mono hp0 hp1 le_rfl
    simp only [bernoulliEvalProb_maj3] at this
    rw [bernoulliEvalProb_maj3]; linarith

private theorem maj3_prob_phase1 (d : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2) :
    (bernoulliEvalProb maj3)^[d] p ≤ 1 / 4 ∨
      (5 / 4 : ℝ) ^ d * (1 / 2 - p) ≤ 1 / 2 - (bernoulliEvalProb maj3)^[d] p := by
  induction d with
  | zero => right; simp
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    have hmem : ∀ k, 0 ≤ (bernoulliEvalProb maj3)^[k] p ∧
      (bernoulliEvalProb maj3)^[k] p ≤ 1 / 2 := by
      intro k
      induction k with
      | zero => exact ⟨hp0, hp⟩
      | succ k ihk =>
        rw [Function.iterate_succ_apply']
        refine ⟨(maj3_prob_mem_Icc ihk.1 (by linarith [ihk.2])).1, ?_⟩
        have := maj3_prob_mono ihk.1 ihk.2 (by norm_num : (1 / 2 : ℝ) ≤ 1)
        simp only [bernoulliEvalProb_maj3] at this
        rw [bernoulliEvalProb_maj3]; linarith
    set q := (bernoulliEvalProb maj3)^[d] p
    have hq0 : 0 ≤ q := (hmem d).1
    have hq1 : q ≤ 1 / 2 := (hmem d).2
    rcases le_or_gt q (1 / 4) with hq | hq
    · left
      have := maj3_prob_mono hq0 hq (by norm_num : (1 / 4 : ℝ) ≤ 1)
      simp only [bernoulliEvalProb_maj3] at this
      rw [bernoulliEvalProb_maj3]; linarith
    · rcases ih with hle | hgrow
      · linarith
      · right
        have hstep : (5 / 4 : ℝ) * (1 / 2 - q) ≤ 1 / 2 - bernoulliEvalProb maj3 q := by
          rw [bernoulliEvalProb_maj3]
          set δ := 1 / 2 - q
          have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
          have hδ1 : δ < 1 / 4 := by dsimp only [δ]; linarith
          have hid : 1 / 2 - (3 * q ^ 2 - 2 * q ^ 3) - (5 / 4) * δ =
              δ * (1 / 4 - 2 * δ ^ 2) := by dsimp only [δ]; ring
          have hpos : 0 ≤ δ * (1 / 4 - 2 * δ ^ 2) := by nlinarith
          linarith
        rw [pow_succ']
        calc (5 / 4 : ℝ) * (5 / 4 : ℝ) ^ d * (1 / 2 - p)
            = (5 / 4 : ℝ) * ((5 / 4 : ℝ) ^ d * (1 / 2 - p)) := by ring
          _ ≤ (5 / 4 : ℝ) * (1 / 2 - q) := by gcongr
          _ ≤ 1 / 2 - bernoulliEvalProb maj3 q := hstep

private theorem maj3_prob_phase2 (r : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 4) :
    0 ≤ (bernoulliEvalProb maj3)^[r] q ∧
      3 * (bernoulliEvalProb maj3)^[r] q ≤ (3 * q) ^ (2 ^ r) := by
  induction r with
  | zero => simp [hq0]
  | succ r ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    set u := (bernoulliEvalProb maj3)^[r] q
    have hu0 : 0 ≤ u := ih.1
    have hu_le : 3 * u ≤ (3 * q) ^ (2 ^ r) := ih.2
    have hq3 : 3 * q ≤ 1 := by linarith
    have hu1 : u ≤ 1 := by
      have : (3 * q) ^ (2 ^ r) ≤ 1 := pow_le_one₀ (by positivity) hq3
      linarith
    refine ⟨(maj3_prob_mem_Icc hu0 hu1).1, ?_⟩
    rw [bernoulliEvalProb_maj3]
    have hstep : 3 * (3 * u ^ 2 - 2 * u ^ 3) ≤ (3 * u) ^ 2 := by nlinarith
    exact hstep.trans (pow_le_pow_left₀ (by positivity) hu_le 2)

/-- Theorem 2.11 (`thm: Goldreich's Maj Constuction`, Goldreich 2020): `Maj_n` is a projection of
`Maj_3^d` for `d = O(log n)` (explicitly `d = 5 * Nat.clog 2 (n + 2) + 8`). -/
theorem theorem_2_11_goldreich_maj (n : ℕ) :
    ∃ d ≤ 5 * Nat.clog 2 (n + 2) + 8, IsProjection (majority n) (recBool maj3 d) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, by omega, fun _ => Sum.inl true, fun x => ?_⟩
    simp [majority, threshold_apply, recBool_zero]
  set N : ℕ := 2 * n + 1
  have hN : 0 < N := by omega
  set t : ℕ := (n + 1) / 2
  -- Leaf pool of size `2n + 1`: two copies of each variable `x_i`, plus one constant:
  -- `true` if `n` is even (`2 * t = n`) and `false` if `n` is odd (`2 * t = n + 1`).
  let choices : Fin N → Bool ⊕ Fin n := fun a =>
    if h : a.1 < 2 * n then Sum.inr ⟨a.1 / 2, by omega⟩
    else Sum.inl (decide (n % 2 = 0))
  have hcount (x : BitString n) :
      #{a : Fin N | Sum.elim id x (choices a) = true} =
        2 * weight x + if n % 2 = 0 then 1 else 0 := by
    have hsplit : (univ : Finset (Fin N)) =
        (univ.filter fun a : Fin N => a.1 < 2 * n) ∪
          {⟨2 * n, by omega⟩} := by
      ext a
      simp only [mem_univ, mem_union, mem_filter, true_and, mem_singleton, Fin.ext_iff, true_iff]
      have ha := a.2
      dsimp only [N] at ha
      omega
    have hdisj : Disjoint (univ.filter fun a : Fin N => a.1 < 2 * n) {⟨2 * n, by omega⟩} := by
      rw [disjoint_singleton_right, mem_filter]
      simp
    rw [filter_congr (s := univ) (fun _ _ => Iff.rfl)]
    have hcard_union : #{a : Fin N | Sum.elim id x (choices a) = true} =
        #((univ.filter fun a : Fin N => a.1 < 2 * n).filter
          fun a => Sum.elim id x (choices a) = true) +
        #(({⟨2 * n, by omega⟩} : Finset (Fin N)).filter
          fun a => Sum.elim id x (choices a) = true) := by
      have : (univ.filter fun a : Fin N => Sum.elim id x (choices a) = true) =
          ((univ.filter fun a : Fin N => a.1 < 2 * n).filter
            fun a => Sum.elim id x (choices a) = true) ∪
          (({⟨2 * n, by omega⟩} : Finset (Fin N)).filter
            fun a => Sum.elim id x (choices a) = true) := by
        rw [← filter_union, ← hsplit]
      rw [this, card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))]
    rw [hcard_union]
    have hlast : #(({⟨2 * n, by omega⟩} : Finset (Fin N)).filter
        fun a => Sum.elim id x (choices a) = true) = if n % 2 = 0 then 1 else 0 := by
      by_cases heven : n % 2 = 0
      · simp [choices, heven, filter_singleton]
      · simp [choices, heven, filter_singleton]
    have hmain : #((univ.filter fun a : Fin N => a.1 < 2 * n).filter
        fun a => Sum.elim id x (choices a) = true) = 2 * weight x := by
      have hbij : #((univ.filter fun a : Fin N => a.1 < 2 * n).filter
          fun a => Sum.elim id x (choices a) = true) =
          #{p : Fin n × Fin 2 | x p.1 = true} := by
        refine card_bij
          (fun a ha => (⟨a.1 / 2, by
            simp only [mem_filter, mem_univ, true_and] at ha; omega⟩,
            ⟨a.1 % 2, Nat.mod_lt _ two_pos⟩))
          (fun a ha => ?_) (fun a₁ ha₁ a₂ ha₂ h12 => ?_) (fun p hp => ?_)
        · simp only [mem_filter, mem_univ, true_and] at ha ⊢
          have hlt := ha.1
          simpa [choices, hlt] using ha.2
        · simp only [Prod.mk.injEq, Fin.ext_iff] at h12
          ext; omega
        · simp only [mem_filter, mem_univ, true_and] at hp
          refine ⟨⟨2 * p.1.1 + p.2.1, by omega⟩, ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and]
            refine ⟨by omega, ?_⟩
            have hlt : 2 * p.1.1 + p.2.1 < 2 * n := by omega
            have hdiv : (2 * p.1.1 + p.2.1) / 2 = p.1.1 := by omega
            simp [choices, hlt, hdiv, hp]
          · ext <;> simp <;> omega
      rw [hbij]
      have hprod : (univ.filter fun p : Fin n × Fin 2 => x p.1 = true) =
          (univ.filter fun i : Fin n => x i = true) ×ˢ (univ : Finset (Fin 2)) := by
        ext ⟨i, b⟩; simp
      rw [hprod, card_product, card_univ, Fintype.card_fin, ← weight, mul_comm]
    rw [hmain, hlast]
  -- Check probability separation from `1/2` by at least `1 / (2N) = 1 / (4n + 2)`.
  set d₁ : ℕ := 4 * Nat.clog 2 (n + 2) + 4
  set d₂ : ℕ := Nat.clog 2 (n + 2) + 4
  set d : ℕ := d₁ + d₂
  refine ⟨d, by omega, isProjection_recBool_of_prob_lt hN (majority n) maj3 choices fun x => ?_⟩
  set p : ℝ := (#{a : Fin N | Sum.elim id x (choices a) = true} : ℝ) / N
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 :=
    (div_le_one (by positivity)).2 (by exact_mod_cast (card_filter_le _ _).trans_eq (by simp))
  have hd1_pow : (n + 2 : ℝ) ≤ (5 / 4 : ℝ) ^ d₁ / 2 := by
    have h4 : (2 : ℝ) ≤ (5 / 4 : ℝ) ^ 4 := by norm_num
    have hclog : (n + 2 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (n + 2) := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    have hpow : (2 : ℝ) ^ Nat.clog 2 (n + 2) ≤ (5 / 4 : ℝ) ^ (4 * Nat.clog 2 (n + 2)) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) h4 _
    have h4' : (2 : ℝ) ≤ (5 / 4 : ℝ) ^ 4 := by norm_num
    have hmul : (5 / 4 : ℝ) ^ d₁ = (5 / 4 : ℝ) ^ (4 * Nat.clog 2 (n + 2)) * (5 / 4 : ℝ) ^ 4 := by
      dsimp only [d₁]; rw [pow_add]
    rw [hmul]
    nlinarith
  have hd2_pow : (3 / 4 : ℝ) ^ (2 ^ d₂) < 3 * (2 : ℝ)⁻¹ ^ n := by
    have hclog : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    have h2d2 : 3 * (n + 1) ≤ 2 ^ d₂ := by
      dsimp only [d₂]
      rw [pow_add]
      have : 16 * (n + 2) ≤ 2 ^ Nat.clog 2 (n + 2) * 2 ^ 4 := by nlinarith
      omega
    have h34 : (3 / 4 : ℝ) ^ 3 < 2⁻¹ := by norm_num
    calc (3 / 4 : ℝ) ^ (2 ^ d₂)
        ≤ (3 / 4 : ℝ) ^ (3 * (n + 1)) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h2d2
      _ = ((3 / 4 : ℝ) ^ 3) ^ (n + 1) := by rw [pow_mul]
      _ < (2⁻¹ : ℝ) ^ (n + 1) := pow_lt_pow_left₀ h34 (by positivity) (by omega)
      _ ≤ 3 * (2 : ℝ)⁻¹ ^ n := by
        rw [pow_succ]; nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹) n]
  have hmain_low {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2 - 1 / (2 * (N : ℝ))) :
      (bernoulliEvalProb maj3)^[d] q < (2 : ℝ)⁻¹ ^ n := by
    have hq_half : q ≤ 1 / 2 := by linarith [show (0 : ℝ) < 1 / (2 * (N : ℝ)) by positivity]
    have h1 : (bernoulliEvalProb maj3)^[d₁] q ≤ 1 / 4 := by
      rcases maj3_prob_phase1 d₁ hq0 hq_half with hle | hgrow
      · exact hle
      · exfalso
        have hgap : (1 : ℝ) / (2 * (N : ℝ)) ≤ 1 / 2 - q := by linarith
        have hNR : (N : ℝ) = 2 * (n : ℝ) + 1 := by exact_mod_cast rfl
        have hge : (1 / 2 : ℝ) < (5 / 4 : ℝ) ^ d₁ * (1 / (2 * (N : ℝ))) := by
          rw [mul_one_div, lt_div_iff₀ (by positivity)]
          nlinarith
        have hnonneg : 0 ≤ (bernoulliEvalProb maj3)^[d₁] q := by
          have : ∀ k, 0 ≤ (bernoulliEvalProb maj3)^[k] q ∧ (bernoulliEvalProb maj3)^[k] q ≤ 1 := by
            intro k
            induction k with
            | zero => simp only [Function.iterate_zero, id_eq]; exact ⟨hq0, by linarith⟩
            | succ k ihk => rw [Function.iterate_succ_apply']; exact maj3_prob_mem_Icc ihk.1 ihk.2
          exact (this d₁).1
        have hmul : (5 / 4 : ℝ) ^ d₁ * (1 / (2 * (N : ℝ))) ≤ (5 / 4 : ℝ) ^ d₁ * (1 / 2 - q) :=
          mul_le_mul_of_nonneg_left hgap (by positivity)
        linarith
    have h1_nonneg : 0 ≤ (bernoulliEvalProb maj3)^[d₁] q := by
      have : ∀ k, 0 ≤ (bernoulliEvalProb maj3)^[k] q ∧ (bernoulliEvalProb maj3)^[k] q ≤ 1 := by
        intro k
        induction k with
        | zero => simp only [Function.iterate_zero, id_eq]; exact ⟨hq0, by linarith⟩
        | succ k ihk => rw [Function.iterate_succ_apply']; exact maj3_prob_mem_Icc ihk.1 ihk.2
      exact (this d₁).1
    have h2 := (maj3_prob_phase2 d₂ h1_nonneg h1).2
    rw [show d = d₂ + d₁ by omega, Function.iterate_add_apply]
    have h3 : (3 * (bernoulliEvalProb maj3)^[d₁] q) ^ (2 ^ d₂) ≤ (3 / 4 : ℝ) ^ (2 ^ d₂) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    linarith
  cases hfx : majority n x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hwt : weight x < (n + 1) / 2 := by
      have := hfx
      rw [← Bool.not_eq_true, majority_eq_true_iff] at this
      omega
    have hcnt : #{a : Fin N | Sum.elim id x (choices a) = true} ≤ n := by
      rw [hcount x]
      split_ifs <;> omega
    have hp_le : p ≤ 1 / 2 - 1 / (2 * (N : ℝ)) := by
      have hcntR : (#{a : Fin N | Sum.elim id x (choices a) = true} : ℝ) ≤ n := by
        exact_mod_cast hcnt
      have hNR : (N : ℝ) = 2 * (n : ℝ) + 1 := by exact_mod_cast rfl
      dsimp only [p]
      rw [show (1 / 2 : ℝ) - 1 / (2 * (N : ℝ)) = (n : ℝ) / (N : ℝ) by
        rw [hNR]; field_simp; ring]
      exact div_le_div_of_nonneg_right hcntR (by positivity)
    exact hmain_low hp0 hp_le
  · simp only [↓reduceIte]
    rw [← maj3_prob_iterate_symm]
    have hwt : (n + 1) / 2 ≤ weight x := majority_eq_true_iff.1 hfx
    have hcnt : n + 1 ≤ #{a : Fin N | Sum.elim id x (choices a) = true} := by
      rw [hcount x]
      split_ifs <;> omega
    have h1p_le : 1 - p ≤ 1 / 2 - 1 / (2 * (N : ℝ)) := by
      have hcntR : (n : ℝ) + 1 ≤ (#{a : Fin N | Sum.elim id x (choices a) = true} : ℝ) := by
        exact_mod_cast hcnt
      have hNR : (N : ℝ) = 2 * (n : ℝ) + 1 := by exact_mod_cast rfl
      dsimp only [p]
      have hNpos : (0 : ℝ) < N := by positivity
      rw [show 1 - (#{a : Fin N | Sum.elim id x (choices a) = true} : ℝ) / (N : ℝ) =
          ((N : ℝ) - #{a : Fin N | Sum.elim id x (choices a) = true}) / (N : ℝ) by
        field_simp [hNpos.ne']]
      rw [show (1 / 2 : ℝ) - 1 / (2 * (N : ℝ)) = (n : ℝ) / (N : ℝ) by
        rw [hNR]; field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith) hNpos.le
    exact hmain_low (by linarith) h1p_le

/-! ### Theorem 2.12: Valiant's `(AND_2 ∘ OR_2)^d` construction for `Maj_n` -/

private theorem bernoulliEvalProb_andOr2 (p : ℝ) :
    bernoulliEvalProb andOr2 p = (2 * p - p ^ 2) ^ 2 := by
  unfold bernoulliEvalProb
  let e : BitString 4 ≃ (Bool × Bool) × (Bool × Bool) :=
    { toFun := fun z => ((z 0, z 1), (z 2, z 3))
      invFun := fun t => ![t.1.1, t.1.2, t.2.1, t.2.2]
      left_inv := fun z => funext fun i => by fin_cases i <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  rw [Fintype.sum_equiv e _ (fun t =>
    (if ((t.1.1 || t.1.2) && (t.2.1 || t.2.2)) then (1 : ℝ) else 0) *
      ((if t.1.1 then p else 1 - p) * (if t.1.2 then p else 1 - p) *
       (if t.2.1 then p else 1 - p) * (if t.2.2 then p else 1 - p)))
    (fun z => by simp [e, andOr2_apply, Fin.prod_univ_four, mul_assoc])]
  simp [Fintype.sum_prod_type]
  ring

/-- The unstable fixed point `φ = (3 - √5) / 2` of `p ↦ (2p - p^2)^2`. -/
private noncomputable def valiantPhi : ℝ := (3 - Real.sqrt 5) / 2

private theorem valiantPhi_sq : valiantPhi ^ 2 = 3 * valiantPhi - 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp only [valiantPhi]
  nlinarith

private theorem valiantPhi_fixed : bernoulliEvalProb andOr2 valiantPhi = valiantPhi := by
  rw [bernoulliEvalProb_andOr2]
  have hsq := valiantPhi_sq
  nlinarith

private theorem valiantPhi_bounds : (38 / 100 : ℝ) < valiantPhi ∧ valiantPhi < 39 / 100 := by
  dsimp only [valiantPhi]
  have hlo : (222 / 100 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hhi : Real.sqrt 5 < 224 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

private theorem andOr2_prob_mono {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq1 : q ≤ 1) :
    bernoulliEvalProb andOr2 p ≤ bernoulliEvalProb andOr2 q := by
  rw [bernoulliEvalProb_andOr2, bernoulliEvalProb_andOr2]
  have h1 : 0 ≤ 2 * p - p ^ 2 := by nlinarith
  have h2 : 2 * p - p ^ 2 ≤ 2 * q - q ^ 2 := by nlinarith
  nlinarith

private theorem andOr2_prob_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ bernoulliEvalProb andOr2 p ∧ bernoulliEvalProb andOr2 p ≤ 1 := by
  constructor
  · rw [bernoulliEvalProb_andOr2]; positivity
  · have := andOr2_prob_mono hp0 hp1 le_rfl
    simp only [bernoulliEvalProb_andOr2] at this
    rw [bernoulliEvalProb_andOr2]; linarith

/-- On `[1/4, 3/5]`, `F(p) - φ` expands by at least `6/5` per step around `φ = (3 - √5)/2`. -/
private theorem andOr2_expand_above {p : ℝ} (hp1 : valiantPhi ≤ p) (hp2 : p ≤ 3 / 5) :
    (6 / 5 : ℝ) * (p - valiantPhi) ≤ bernoulliEvalProb andOr2 p - valiantPhi := by
  rw [bernoulliEvalProb_andOr2]
  set φ := valiantPhi
  have hφ_sq : φ ^ 2 = 3 * φ - 1 := valiantPhi_sq
  have ⟨hφ_lo, hφ_hi⟩ := valiantPhi_bounds
  -- Exact quotient `((2p - p^2)^2 - (2φ - φ^2)^2) = (p - φ) * (2 - p - φ) * (2p - p^2 + 2φ - φ^2)`.
  have hfac : (2 * p - p ^ 2) ^ 2 - φ =
      (p - φ) * ((2 - p - φ) * (2 * p - p ^ 2 + (2 * φ - φ ^ 2))) := by
    have hfixed : (2 * φ - φ ^ 2) ^ 2 = φ := by nlinarith
    calc (2 * p - p ^ 2) ^ 2 - φ
        = (2 * p - p ^ 2) ^ 2 - (2 * φ - φ ^ 2) ^ 2 := by rw [hfixed]
      _ = (p - φ) * ((2 - p - φ) * (2 * p - p ^ 2 + (2 * φ - φ ^ 2))) := by ring
  rw [hfac]
  have h2φ : 2 * φ - φ ^ 2 = 1 - φ := by linarith
  have hslope : (6 / 5 : ℝ) ≤ (2 - p - φ) * (2 * p - p ^ 2 + (2 * φ - φ ^ 2)) := by
    rw [h2φ]
    have h1 : (2 : ℝ) - p - φ ≥ 101 / 100 := by linarith
    have h2 : 2 * p - p ^ 2 ≥ 2 * φ - φ ^ 2 := by nlinarith
    have h3 : 2 * p - p ^ 2 + (1 - φ) ≥ 2 * (1 - φ) := by linarith
    nlinarith
  nlinarith

private theorem andOr2_expand_below {p : ℝ} (hp1 : 1 / 4 ≤ p) (hp2 : p ≤ valiantPhi) :
    (6 / 5 : ℝ) * (valiantPhi - p) ≤ valiantPhi - bernoulliEvalProb andOr2 p := by
  rw [bernoulliEvalProb_andOr2]
  set φ := valiantPhi
  have hφ_sq : φ ^ 2 = 3 * φ - 1 := valiantPhi_sq
  have ⟨hφ_lo, hφ_hi⟩ := valiantPhi_bounds
  have hfac : φ - (2 * p - p ^ 2) ^ 2 =
      (φ - p) * ((2 - p - φ) * (2 * p - p ^ 2 + (2 * φ - φ ^ 2))) := by
    have hfixed : (2 * φ - φ ^ 2) ^ 2 = φ := by nlinarith
    calc φ - (2 * p - p ^ 2) ^ 2
        = (2 * φ - φ ^ 2) ^ 2 - (2 * p - p ^ 2) ^ 2 := by rw [hfixed]
      _ = (φ - p) * ((2 - p - φ) * (2 * p - p ^ 2 + (2 * φ - φ ^ 2))) := by ring
  rw [hfac]
  have h2φ : 2 * φ - φ ^ 2 = 1 - φ := by linarith
  have hslope : (6 / 5 : ℝ) ≤ (2 - p - φ) * (2 * p - p ^ 2 + (2 * φ - φ ^ 2)) := by
    rw [h2φ]
    have h1 : (2 : ℝ) - p - φ ≥ 122 / 100 := by linarith
    have h2 : 2 * p - p ^ 2 ≥ 7 / 16 := by nlinarith
    have h3 : 2 * p - p ^ 2 + (1 - φ) ≥ 7 / 16 + 61 / 100 := by linarith
    nlinarith
  nlinarith

private theorem andOr2_phase2_low (r : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 5) :
    0 ≤ (bernoulliEvalProb andOr2)^[r] q ∧
      4 * (bernoulliEvalProb andOr2)^[r] q ≤ (4 * q) ^ (2 ^ r) := by
  induction r with
  | zero => simp [hq0]
  | succ r ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    set u := (bernoulliEvalProb andOr2)^[r] q
    have hu0 : 0 ≤ u := ih.1
    have hu_le : 4 * u ≤ (4 * q) ^ (2 ^ r) := ih.2
    have hu1 : u ≤ 1 := by
      have : (4 * q) ^ (2 ^ r) ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
      linarith
    refine ⟨(andOr2_prob_mem_Icc hu0 hu1).1, ?_⟩
    rw [bernoulliEvalProb_andOr2]
    have hstep : 4 * (2 * u - u ^ 2) ^ 2 ≤ (4 * u) ^ 2 := by
      have hsq : 0 ≤ u ^ 2 := sq_nonneg u
      have hlo : 0 ≤ 2 * u - u ^ 2 := by nlinarith
      have hhi : 2 * u - u ^ 2 ≤ 2 * u := by linarith
      nlinarith
    exact hstep.trans (pow_le_pow_left₀ (by positivity) hu_le 2)

private theorem andOr2_phase2_high (r : ℕ) {p : ℝ} (hp : 3 / 5 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliEvalProb andOr2)^[r] p ≤ 1 ∧
      2 * (1 - (bernoulliEvalProb andOr2)^[r] p) ≤ (2 * (1 - p)) ^ (2 ^ r) := by
  induction r with
  | zero => simp [hp1]
  | succ r ih =>
    rw [Function.iterate_succ_apply', pow_succ, pow_mul]
    set u := (bernoulliEvalProb andOr2)^[r] p
    have hu1 : u ≤ 1 := ih.1
    have hu_le : 2 * (1 - u) ≤ (2 * (1 - p)) ^ (2 ^ r) := ih.2
    have hu0 : 0 ≤ u := by
      have : (2 * (1 - p)) ^ (2 ^ r) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      linarith
    refine ⟨(andOr2_prob_mem_Icc hu0 hu1).2, ?_⟩
    rw [bernoulliEvalProb_andOr2]
    set v := 1 - u
    have hv0 : 0 ≤ v := by linarith
    have hident : 1 - (2 * u - u ^ 2) ^ 2 = 2 * v ^ 2 - v ^ 4 := by dsimp only [v]; ring
    rw [hident]
    have hstep : 2 * (2 * v ^ 2 - v ^ 4) ≤ (2 * v) ^ 2 := by nlinarith [sq_nonneg v]
    exact hstep.trans (pow_le_pow_left₀ (by positivity) hu_le 2)

/-- Theorem 2.12 (`thm: Valiant MAJ construction`, Valiant 1984): `Maj_n` is a projection of
`(AND_2 ∘ OR_2)^d` for `d = O(log n)` (explicitly `d = 5 * Nat.clog 2 (n + 2) + 27`). -/
theorem theorem_2_12_valiant_maj (n : ℕ) :
    ∃ d ≤ 5 * Nat.clog 2 (n + 2) + 27, IsProjection (majority n) (recBool andOr2 d) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, by omega, fun _ => Sum.inl true, fun x => ?_⟩
    simp [majority, threshold_apply, recBool_zero]
  set N : ℕ := 8 * n + 8
  have hN : 0 < N := by omega
  set t : ℕ := (n + 1) / 2
  have ⟨hφ_lo, hφ_hi⟩ := valiantPhi_bounds
  -- Choose `a` copies of `true`, `2` copies of each variable `x_i`, and `N - 2n - a` copies of
  -- `false`.
  set a : ℕ := Nat.floor (valiantPhi * (N : ℝ) - (2 * t - 1 : ℝ) + 1 / 2)
  have ha_pos : 1 ≤ a := by
    have hlb : (1 : ℝ) ≤ valiantPhi * (N : ℝ) - (2 * t - 1 : ℝ) + 1 / 2 := by
      have hNR : (N : ℝ) = 8 * (n : ℝ) + 8 := by exact_mod_cast rfl
      have htR : (2 * t : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * t ≤ n + 1)
      nlinarith
    exact Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ _ by simpa using hlb)
  have ha_ub : 2 * n + a ≤ N := by
    have hub : valiantPhi * (N : ℝ) - (2 * t - 1 : ℝ) + 1 / 2 < (N - 2 * n : ℝ) := by
      have hNR : (N : ℝ) = 8 * (n : ℝ) + 8 := by exact_mod_cast rfl
      have htR : (n : ℝ) ≤ (2 * t : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * t)
      nlinarith
    have ha_le : (a : ℝ) ≤ valiantPhi * (N : ℝ) - (2 * t - 1 : ℝ) + 1 / 2 :=
      Nat.floor_le (by
        have hNR : (N : ℝ) = 8 * (n : ℝ) + 8 := by exact_mod_cast rfl
        have htR : (2 * t : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * t ≤ n + 1)
        nlinarith)
    have hlt : (a : ℝ) < (N : ℝ) - 2 * (n : ℝ) := by linarith
    have : (2 * n + a : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this.le
  let choices : Fin N → Bool ⊕ Fin n := fun idx =>
    if h1 : idx.1 < 2 * n then Sum.inr ⟨idx.1 / 2, by omega⟩
    else if idx.1 < 2 * n + a then Sum.inl true
    else Sum.inl false
  have hcount (x : BitString n) :
      #{idx : Fin N | Sum.elim id x (choices idx) = true} = 2 * weight x + a := by
    have hpart : (univ : Finset (Fin N)) =
        (univ.filter fun idx : Fin N => idx.1 < 2 * n) ∪
        ((univ.filter fun idx : Fin N => 2 * n ≤ idx.1 ∧ idx.1 < 2 * n + a) ∪
         (univ.filter fun idx : Fin N => 2 * n + a ≤ idx.1)) := by
      ext idx
      simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]
      have hidx := idx.2
      dsimp only [N] at hidx
      omega
    have hcount_var : #((univ.filter fun idx : Fin N => idx.1 < 2 * n).filter
        fun idx => Sum.elim id x (choices idx) = true) = 2 * weight x := by
      have hbij : #((univ.filter fun idx : Fin N => idx.1 < 2 * n).filter
          fun idx => Sum.elim id x (choices idx) = true) =
          #{p : Fin n × Fin 2 | x p.1 = true} := by
        refine card_bij
          (fun idx hidx => (⟨idx.1 / 2, by
            simp only [mem_filter, mem_univ, true_and] at hidx; omega⟩,
            ⟨idx.1 % 2, Nat.mod_lt _ two_pos⟩))
          (fun idx hidx => ?_) (fun i₁ _ i₂ _ h12 => ?_) (fun p hp => ?_)
        · simp only [mem_filter, mem_univ, true_and] at hidx ⊢
          have hlt := hidx.1
          simpa [choices, hlt] using hidx.2
        · simp only [Prod.mk.injEq, Fin.ext_iff] at h12
          ext; omega
        · simp only [mem_filter, mem_univ, true_and] at hp
          refine ⟨⟨2 * p.1.1 + p.2.1, by omega⟩, ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and]
            refine ⟨by omega, ?_⟩
            have hlt : 2 * p.1.1 + p.2.1 < 2 * n := by omega
            have hdiv : (2 * p.1.1 + p.2.1) / 2 = p.1.1 := by omega
            simp [choices, hlt, hdiv, hp]
          · ext <;> simp <;> omega
      rw [hbij]
      have hprod : (univ.filter fun p : Fin n × Fin 2 => x p.1 = true) =
          (univ.filter fun i : Fin n => x i = true) ×ˢ (univ : Finset (Fin 2)) := by
        ext ⟨i, b⟩; simp
      rw [hprod, card_product, card_univ, Fintype.card_fin, ← weight, mul_comm]
    have hcount_true : #((univ.filter fun idx : Fin N => 2 * n ≤ idx.1 ∧ idx.1 < 2 * n + a).filter
        fun idx => Sum.elim id x (choices idx) = true) = a := by
      have hsub : ((univ.filter fun idx : Fin N => 2 * n ≤ idx.1 ∧ idx.1 < 2 * n + a).filter
          fun idx => Sum.elim id x (choices idx) = true) =
          univ.filter fun idx : Fin N => 2 * n ≤ idx.1 ∧ idx.1 < 2 * n + a := by
        ext idx
        simp only [mem_filter, mem_univ, true_and, and_iff_left_iff_imp]
        rintro ⟨hge, hlt⟩
        have hnot : ¬idx.1 < 2 * n := by omega
        simp [choices, hnot, hlt]
      rw [hsub]
      trans #(range a)
      · refine card_bij (fun idx _ => idx.1 - 2 * n)
          (fun idx hidx => ?_) (fun i₁ hi₁ i₂ hi₂ h12 => ?_) (fun k hk => ?_)
        · simp only [mem_filter, mem_univ, true_and] at hidx
          exact mem_range.2 (by omega)
        · simp only [mem_filter, mem_univ, true_and] at hi₁ hi₂
          ext; omega
        · rw [mem_range] at hk
          refine ⟨⟨2 * n + k, by omega⟩, ?_, by dsimp only; omega⟩
          simp only [mem_filter, mem_univ, true_and]
          omega
      · exact card_range a
    have hcount_false : #((univ.filter fun idx : Fin N => 2 * n + a ≤ idx.1).filter
        fun idx => Sum.elim id x (choices idx) = true) = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro idx hidx
      simp only [mem_filter, mem_univ, true_and] at hidx
      have h1 : ¬idx.1 < 2 * n := by omega
      have h2 : ¬idx.1 < 2 * n + a := by omega
      simp [choices, h1, h2]
    have hd1 : Disjoint (univ.filter fun idx : Fin N => idx.1 < 2 * n)
        ((univ.filter fun idx : Fin N => 2 * n ≤ idx.1 ∧ idx.1 < 2 * n + a) ∪
         (univ.filter fun idx : Fin N => 2 * n + a ≤ idx.1)) := by
      rw [disjoint_left]; intro idx h1 h2
      simp only [mem_filter, mem_union, mem_univ, true_and] at h1 h2; omega
    have hd2 : Disjoint (univ.filter fun idx : Fin N => 2 * n ≤ idx.1 ∧ idx.1 < 2 * n + a)
        (univ.filter fun idx : Fin N => 2 * n + a ≤ idx.1) := by
      rw [disjoint_left]; intro idx h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2; omega
    have hfilt : (univ.filter fun idx : Fin N => Sum.elim id x (choices idx) = true) =
        ((univ.filter fun idx : Fin N => idx.1 < 2 * n).filter
          fun idx => Sum.elim id x (choices idx) = true) ∪
        (((univ.filter fun idx : Fin N => 2 * n ≤ idx.1 ∧ idx.1 < 2 * n + a).filter
          fun idx => Sum.elim id x (choices idx) = true) ∪
         ((univ.filter fun idx : Fin N => 2 * n + a ≤ idx.1).filter
          fun idx => Sum.elim id x (choices idx) = true)) := by
      rw [← filter_union, ← filter_union, ← hpart]
    rw [hfilt, card_union_of_disjoint (hd1.mono (filter_subset _ _) (by
      rw [← filter_union]; exact filter_subset _ _)),
      card_union_of_disjoint (hd2.mono (filter_subset _ _) (filter_subset _ _)),
      hcount_var, hcount_true, hcount_false, add_zero]
  -- Phase 1 (`d₁` steps) + 1 transition step + Phase 2 (`d₂` steps).
  set d₁ : ℕ := 4 * Nat.clog 2 (n + 2) + 20
  set d₂ : ℕ := Nat.clog 2 (n + 2) + 6
  set d : ℕ := d₁ + 1 + d₂
  refine ⟨d, by omega, isProjection_recBool_of_prob_lt hN (majority n) andOr2 choices fun x => ?_⟩
  set p : ℝ := (#{idx : Fin N | Sum.elim id x (choices idx) = true} : ℝ) / N
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := (div_le_one (by positivity)).2
    (by exact_mod_cast (card_filter_le _ _).trans_eq (by simp))
  have ha_le : (a : ℝ) ≤ valiantPhi * (N : ℝ) - (2 * t - 1 : ℝ) + 1 / 2 :=
    Nat.floor_le (by
      have hNR : (N : ℝ) = 8 * (n : ℝ) + 8 := by exact_mod_cast rfl
      have htR : (2 * t : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 * t ≤ n + 1)
      nlinarith)
  have ha_gt : valiantPhi * (N : ℝ) - (2 * t - 1 : ℝ) - 1 / 2 < (a : ℝ) := by
    have := Nat.lt_floor_add_one (valiantPhi * (N : ℝ) - (2 * t - 1 : ℝ) + 1 / 2)
    linarith
  have hd1_pow : 32 * (n + 2 : ℝ) ≤ (6 / 5 : ℝ) ^ d₁ := by
    have h4 : (2 : ℝ) ≤ (6 / 5 : ℝ) ^ 4 := by norm_num
    have hclog : (n + 2 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (n + 2) := by
      exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    have hpow : (2 : ℝ) ^ Nat.clog 2 (n + 2) ≤ (6 / 5 : ℝ) ^ (4 * Nat.clog 2 (n + 2)) := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) h4 _
    have h32 : (32 : ℝ) ≤ (6 / 5 : ℝ) ^ 20 := by
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ ((6 / 5 : ℝ) ^ 4) ^ 5 := pow_le_pow_left₀ (by norm_num) h4 5
        _ = (6 / 5 : ℝ) ^ 20 := by rw [← pow_mul]
    have hsplit : (6 / 5 : ℝ) ^ d₁ = (6 / 5 : ℝ) ^ (4 * Nat.clog 2 (n + 2)) * (6 / 5 : ℝ) ^ 20 := by
      dsimp only [d₁]; rw [pow_add]
    rw [hsplit]
    nlinarith
  have hd2_pow : (4 / 5 : ℝ) ^ (2 ^ d₂) < 2 * (2 : ℝ)⁻¹ ^ n := by
    have hclog : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
    have h2d2 : 4 * (n + 1) ≤ 2 ^ d₂ := by
      dsimp only [d₂]; rw [pow_add]
      have : 64 * (n + 2) ≤ 2 ^ Nat.clog 2 (n + 2) * 2 ^ 6 := by nlinarith
      omega
    have h45 : (4 / 5 : ℝ) ^ 4 < 2⁻¹ := by norm_num
    calc (4 / 5 : ℝ) ^ (2 ^ d₂)
        ≤ (4 / 5 : ℝ) ^ (4 * (n + 1)) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) h2d2
      _ = ((4 / 5 : ℝ) ^ 4) ^ (n + 1) := by rw [pow_mul]
      _ < (2⁻¹ : ℝ) ^ (n + 1) := pow_lt_pow_left₀ h45 (by positivity) (by omega)
      _ ≤ 2 * (2 : ℝ)⁻¹ ^ n := by
          rw [pow_succ]; nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹) n]
  have hiter_Icc (k : ℕ) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
      0 ≤ (bernoulliEvalProb andOr2)^[k] q ∧ (bernoulliEvalProb andOr2)^[k] q ≤ 1 := by
    induction k with
    | zero => exact ⟨hq0, hq1⟩
    | succ k ihk => rw [Function.iterate_succ_apply']; exact andOr2_prob_mem_Icc ihk.1 ihk.2
  have hphase1_low (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ valiantPhi) :
      (bernoulliEvalProb andOr2)^[k] q ≤ 1 / 4 ∨
        (6 / 5 : ℝ) ^ k * (valiantPhi - q) ≤ valiantPhi - (bernoulliEvalProb andOr2)^[k] q := by
    have hmem_all : ∀ m, 0 ≤ (bernoulliEvalProb andOr2)^[m] q ∧
        (bernoulliEvalProb andOr2)^[m] q ≤ valiantPhi := fun m => by
      induction m with
      | zero => exact ⟨hq0, hq⟩
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        refine ⟨(andOr2_prob_mem_Icc ihm.1 (by linarith [ihm.2])).1, ?_⟩
        have := andOr2_prob_mono ihm.1 ihm.2 (by linarith)
        rwa [valiantPhi_fixed] at this
    induction k with
    | zero => right; simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hmem := hmem_all k
      set u := (bernoulliEvalProb andOr2)^[k] q
      rcases le_or_gt u (1 / 4) with hu | hu
      · left
        have := andOr2_prob_mono hmem.1 hu (by norm_num : (1 / 4 : ℝ) ≤ 1)
        simp only [bernoulliEvalProb_andOr2] at this
        rw [bernoulliEvalProb_andOr2]; linarith
      · rcases ih with hle | hgrow
        · linarith
        · right
          have hstep := andOr2_expand_below hu.le hmem.2
          rw [pow_succ']
          calc (6 / 5 : ℝ) * (6 / 5 : ℝ) ^ k * (valiantPhi - q)
              = (6 / 5 : ℝ) * ((6 / 5 : ℝ) ^ k * (valiantPhi - q)) := by ring
            _ ≤ (6 / 5 : ℝ) * (valiantPhi - u) := by gcongr
            _ ≤ valiantPhi - bernoulliEvalProb andOr2 u := hstep
  have hphase1_high (k : ℕ) {q : ℝ} (hq : valiantPhi ≤ q) (hq1 : q ≤ 1) :
      3 / 5 ≤ (bernoulliEvalProb andOr2)^[k] q ∨
        (6 / 5 : ℝ) ^ k * (q - valiantPhi) ≤ (bernoulliEvalProb andOr2)^[k] q - valiantPhi := by
    have hmem_all : ∀ m, valiantPhi ≤ (bernoulliEvalProb andOr2)^[m] q ∧
        (bernoulliEvalProb andOr2)^[m] q ≤ 1 := fun m => by
      induction m with
      | zero => exact ⟨hq, hq1⟩
      | succ m ihm =>
        rw [Function.iterate_succ_apply']
        refine ⟨?_, (andOr2_prob_mem_Icc (by linarith [ihm.1]) ihm.2).2⟩
        have := andOr2_prob_mono (by linarith) ihm.1 ihm.2
        rwa [valiantPhi_fixed] at this
    induction k with
    | zero => right; simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have hmem := hmem_all k
      set u := (bernoulliEvalProb andOr2)^[k] q
      rcases le_or_gt (3 / 5) u with hu | hu
      · left
        have := andOr2_prob_mono (by norm_num : (0 : ℝ) ≤ 3 / 5) hu hmem.2
        simp only [bernoulliEvalProb_andOr2] at this
        rw [bernoulliEvalProb_andOr2]; linarith
      · rcases ih with hge | hgrow
        · linarith
        · right
          have hstep := andOr2_expand_above hmem.1 hu.le
          rw [pow_succ']
          calc (6 / 5 : ℝ) * (6 / 5 : ℝ) ^ k * (q - valiantPhi)
              = (6 / 5 : ℝ) * ((6 / 5 : ℝ) ^ k * (q - valiantPhi)) := by ring
            _ ≤ (6 / 5 : ℝ) * (u - valiantPhi) := by gcongr
            _ ≤ bernoulliEvalProb andOr2 u - valiantPhi := hstep
  have hNR : (N : ℝ) = 8 * (n : ℝ) + 8 := by exact_mod_cast rfl
  cases hfx : majority n x
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hwt : weight x ≤ t - 1 := by
      have := hfx
      rw [← Bool.not_eq_true, majority_eq_true_iff] at this
      omega
    have hgap : (1 : ℝ) / (2 * (N : ℝ)) ≤ valiantPhi - p := by
      have hcntR : (#{idx : Fin N | Sum.elim id x (choices idx) = true} : ℝ) =
          2 * (weight x : ℝ) + a := by exact_mod_cast hcount x
      have hwtR : 2 * (weight x : ℝ) ≤ 2 * (t : ℝ) - 2 := by
        have ht1 : 1 ≤ t := by omega
        have : 2 * weight x + 2 ≤ 2 * t := by omega
        have hcast : (2 * weight x + 2 : ℝ) ≤ (2 * t : ℝ) := by exact_mod_cast this
        linarith
      have hNpos : (0 : ℝ) < N := by positivity
      dsimp only [p]
      rw [hcntR, le_sub_iff_add_le]
      rw [show (1 : ℝ) / (2 * (N : ℝ)) + (2 * (weight x : ℝ) + a) / (N : ℝ) =
          (1 / 2 + 2 * (weight x : ℝ) + a) / (N : ℝ) by field_simp [hNpos.ne']; ring,
        div_le_iff₀ hNpos]
      linarith
    have hp_le_phi : p ≤ valiantPhi := by linarith [show (0 : ℝ) < 1 / (2 * (N : ℝ)) by positivity]
    have h1 : (bernoulliEvalProb andOr2)^[d₁] p ≤ 1 / 4 := by
      rcases hphase1_low d₁ hp0 hp_le_phi with hle | hgrow
      · exact hle
      · exfalso
        have hnonneg := (hiter_Icc d₁ p hp0 hp1).1
        have hprod : 1 < (6 / 5 : ℝ) ^ d₁ * (1 / (2 * (N : ℝ))) := by
          rw [mul_one_div, one_lt_div (by positivity)]
          nlinarith
        have hmul : (6 / 5 : ℝ) ^ d₁ * (1 / (2 * (N : ℝ))) ≤
            (6 / 5 : ℝ) ^ d₁ * (valiantPhi - p) :=
          mul_le_mul_of_nonneg_left hgap (by positivity)
        linarith
    have h1_0 : 0 ≤ (bernoulliEvalProb andOr2)^[d₁] p := (hiter_Icc d₁ p hp0 hp1).1
    -- One transition step maps `[0, 1/4]` into `[0, 1/5]`.
    have hstep : (bernoulliEvalProb andOr2)^[d₁ + 1] p ≤ 1 / 5 := by
      rw [Function.iterate_succ_apply']
      have := andOr2_prob_mono h1_0 h1 (by norm_num : (1 / 4 : ℝ) ≤ 1)
      simp only [bernoulliEvalProb_andOr2] at this
      rw [bernoulliEvalProb_andOr2]; linarith
    have hstep0 : 0 ≤ (bernoulliEvalProb andOr2)^[d₁ + 1] p := (hiter_Icc (d₁ + 1) p hp0 hp1).1
    have h2 := (andOr2_phase2_low d₂ hstep0 hstep).2
    rw [show d = d₂ + (d₁ + 1) by omega, Function.iterate_add_apply]
    have h3 : (4 * (bernoulliEvalProb andOr2)^[d₁ + 1] p) ^ (2 ^ d₂) ≤ (4 / 5 : ℝ) ^ (2 ^ d₂) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2⁻¹) n]
  · simp only [↓reduceIte]
    have hwt : t ≤ weight x := majority_eq_true_iff.1 hfx
    have hgap : (1 : ℝ) / (2 * (N : ℝ)) ≤ p - valiantPhi := by
      have hcntR : (#{idx : Fin N | Sum.elim id x (choices idx) = true} : ℝ) =
          2 * (weight x : ℝ) + a := by exact_mod_cast hcount x
      have hwtR : (2 * t : ℝ) ≤ 2 * (weight x : ℝ) := by
        exact_mod_cast (by omega : 2 * t ≤ 2 * weight x)
      dsimp only [p]
      rw [hcntR, le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      have : (1 / (2 * (N : ℝ)) + valiantPhi) * (N : ℝ) = 1 / 2 + valiantPhi * (N : ℝ) := by
        field_simp
      linarith
    have hphi_le_p : valiantPhi ≤ p := by linarith [show (0 : ℝ) < 1 / (2 * (N : ℝ)) by positivity]
    have h1 : 3 / 5 ≤ (bernoulliEvalProb andOr2)^[d₁] p := by
      rcases hphase1_high d₁ hphi_le_p hp1 with hge | hgrow
      · exact hge
      · exfalso
        have hle1 := (hiter_Icc d₁ p hp0 hp1).2
        have hprod : 1 < (6 / 5 : ℝ) ^ d₁ * (1 / (2 * (N : ℝ))) := by
          rw [mul_one_div, one_lt_div (by positivity)]
          nlinarith
        have hmul : (6 / 5 : ℝ) ^ d₁ * (1 / (2 * (N : ℝ))) ≤
            (6 / 5 : ℝ) ^ d₁ * (p - valiantPhi) :=
          mul_le_mul_of_nonneg_left hgap (by positivity)
        linarith
    have h1_le1 : (bernoulliEvalProb andOr2)^[d₁] p ≤ 1 := (hiter_Icc d₁ p hp0 hp1).2
    have hstep : 3 / 5 ≤ (bernoulliEvalProb andOr2)^[d₁ + 1] p := by
      rw [Function.iterate_succ_apply']
      have := andOr2_prob_mono (by norm_num : (0 : ℝ) ≤ 3 / 5) h1 h1_le1
      simp only [bernoulliEvalProb_andOr2] at this
      rw [bernoulliEvalProb_andOr2]; linarith
    have hstep1 : (bernoulliEvalProb andOr2)^[d₁ + 1] p ≤ 1 := (hiter_Icc (d₁ + 1) p hp0 hp1).2
    have h2 := (andOr2_phase2_high d₂ hstep hstep1).2
    rw [show d = d₂ + (d₁ + 1) by omega, Function.iterate_add_apply]
    have h3 : (2 * (1 - (bernoulliEvalProb andOr2)^[d₁ + 1] p)) ^ (2 ^ d₂) ≤
        (4 / 5 : ℝ) ^ (2 ^ d₂) :=
      pow_le_pow_left₀ (by linarith) (by linarith) _
    linarith

end Papers.arxiv_2407_08385
