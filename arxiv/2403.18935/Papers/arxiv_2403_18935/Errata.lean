module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Moltafet, Hamid R. Sadjadpour,
   Zouheir Rezki, "On the Semantic Security in the General Bounded Storage Model: A New Proof",
   arXiv:2403.18935, https://arxiv.org/abs/2403.18935. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18935.Discrepancy

import Mathlib.Data.ZMod.Basic

/-!
# Source Paper Errata and Counterexamples

Machine-checked counterexamples establishing the exact scope boundaries of the literal statements
in `arXiv:2403.18935v1` (`Main.tex`), proved under standard Lean
axioms on the canonical protocol carriers.

## Main declarations

- **Global-balance counterexample**:
  - `Papers.«arxiv-2403.18935».globalBalanceWitness`,
    `Papers.«arxiv-2403.18935».errata_lemma1_global_balance_counterexample`: disproves the
    literal global-$1/8$-balance discrepancy bound for every $n \ge 1$ ($m \ge 1$, $k = 2$).
- **Small-$n$ counting counterexample**:
  - `Papers.«arxiv-2403.18935».errata_lemma2_and_lemma3_small_n_counterexample`: disproves the
    unguarded cardinality and Gram-row bounds at $k = 5$, $n = 3$, $m = 1$ ($m < n$).
- **Multi-bit parity attack**:
  - `Papers.«arxiv-2403.18935».evenParity`, `Papers.«arxiv-2403.18935».oddParity`,
    `Papers.«arxiv-2403.18935».parityRecorder`: $600$-bit Phase-I storage at $n = 200$, $m = 199$,
    $k = 300$, $\beta = 600 \le 0.45 kn$.
  - `Papers.«arxiv-2403.18935».xorSum_even_shift`,
    `Papers.«arxiv-2403.18935».parityBitDecoder_correct`,
    `Papers.«arxiv-2403.18935».errata_prop1_and_thm1_multibit_counterexample`: deterministic
    recovery of $X_0$ from $\mathbf{X}^{-0}$ and distinguishing advantage $1$, disproving the
    unguarded multi-bit bounds under all standing assumptions.

## Source correspondence

- Lemma `\label{lemma-bou-dv}` (lines 288–294; proof lines 473–495):
  `errata_lemma1_global_balance_counterexample`.
- Lemmas `\label{boundongoodalpha}` and `\label{alphagooddelta}` (lines 301–318):
  `errata_lemma2_and_lemma3_small_n_counterexample`.
- Proposition `\label{bounded-lemma-1}` (lines 247–253) and Theorem `\label{Bounded-s-th}`
  (lines 207–212): `errata_prop1_and_thm1_multibit_counterexample`.
-/

public section

namespace Papers.arxiv_2403_18935

open MeasureTheory ProbabilityTheory

/-! ### Counterexample to Literal Global-Balance Discrepancy Bound -/

/-- Public random string in $\{0,1\}^{2n}$ whose first block consists entirely of ones (`true`)
and whose second block consists entirely of zeros (`false`). -/
def globalBalanceWitness (n : ℕ) : AlphaSpace 2 n :=
  fun j _ ↦ decide (j = 0)

theorem globalBalanceWitness_def (n : ℕ) :
    globalBalanceWitness n = fun j _ ↦ decide (j = 0) := by rfl

@[simp]
theorem globalBalanceWitness_apply (n : ℕ) (j : Fin 2) (t : Fin n) :
    globalBalanceWitness n j t = decide (j = 0) := by rfl

private lemma card_globalBalanceWitness_eq (b : Bool) (n : ℕ) :
    (Finset.univ.filter (fun p : Fin 2 × Fin n ↦
      globalBalanceWitness n p.1 p.2 = b)).card = n := by
  let j₀ : Fin 2 := if b then 0 else 1
  have hiff : ∀ (j : Fin 2) (t : Fin n), globalBalanceWitness n j t = b ↔ j = j₀ := by
    intro j t; fin_cases j <;> cases b <;> simp [j₀]
  trans (Finset.univ : Finset (Fin n)).card
  · refine Finset.card_bij (fun p _ ↦ p.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ hfst
      have h1 := (hiff p₁.1 p₁.2).mp (Finset.mem_filter.mp hp₁).2
      have h2 := (hiff p₂.1 p₂.2).mp (Finset.mem_filter.mp hp₂).2
      exact Prod.ext (h1.trans h2.symm) hfst
    · intro t _
      exact ⟨(j₀, t), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff j₀ t).mpr rfl⟩, rfl⟩
  · exact Finset.card_fin n

/-- Exact number of ones in `globalBalanceWitness n` is $n$. -/
theorem card_globalBalanceWitness_true (n : ℕ) :
    (Finset.univ.filter (fun p : Fin 2 × Fin n ↦
      globalBalanceWitness n p.1 p.2 = true)).card = n :=
  card_globalBalanceWitness_eq true n

/-- Exact number of zeros in `globalBalanceWitness n` is $n$. -/
theorem card_globalBalanceWitness_false (n : ℕ) :
    (Finset.univ.filter (fun p : Fin 2 × Fin n ↦
      globalBalanceWitness n p.1 p.2 = false)).card = n :=
  card_globalBalanceWitness_eq false n

/-- Global fraction of value `b` in `globalBalanceWitness n` is at least $1/8$ (in fact $1/2$). -/
theorem globalBalanceWitness_fraction {n : ℕ} [NeZero n] (b : Bool) :
    (1 / 8 : ℝ) ≤
      ((Finset.univ.filter (fun p : Fin 2 × Fin n ↦
        globalBalanceWitness n p.1 p.2 = b)).card : ℝ) / ((2 * n : ℕ) : ℝ) := by
  rw [card_globalBalanceWitness_eq]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  push_cast; rw [le_div_iff₀ (by positivity)]; linarith

/-- The discrepancy of `globalBalanceWitness n` attains its maximum $K = n^2$. -/
theorem discrepancy_globalBalanceWitness {n m : ℕ} [NeZero n] (i : Fin m) :
    discrepancy i (globalBalanceWitness n) = (numKeys 2 n : ℝ) := by
  rw [discrepancy_eq_prod, Fin.prod_univ_two]
  have h0 : ∑ t : Fin n, bitSign (globalBalanceWitness n 0 t) = -(n : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have h1 : ∑ t : Fin n, bitSign (globalBalanceWitness n 1 t) = (n : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  rw [h0, h1, abs_neg, abs_of_nonneg (Nat.cast_nonneg n), numKeys_def]; push_cast; ring

/-- Counterexample to the literal global-$1/8$-balance discrepancy inequality for every $n \ge 1$
(in particular every $n \ge 8$) and every message length $m \ge 1$ (`i : Fin m`) at $k = 2$:
`globalBalanceWitness n` has equal halves of ones and zeros, yet
$d(\underline{\nu}(i, \underline{\alpha})) = K > K \cdot 2^{-2/3}$. -/
theorem errata_lemma1_global_balance_counterexample {n m : ℕ} [NeZero n] (i : Fin m) :
    ∃ α : AlphaSpace 2 n,
      2 * n ≤ 8 * (Finset.univ.filter (fun p : Fin 2 × Fin n ↦ α p.1 p.2 = true)).card ∧
      2 * n ≤ 8 * (Finset.univ.filter (fun p : Fin 2 × Fin n ↦ α p.1 p.2 = false)).card ∧
      (numKeys 2 n : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) / 3) < discrepancy i α := by
  refine ⟨globalBalanceWitness n, ?_, ?_, ?_⟩
  · rw [card_globalBalanceWitness_true]; omega
  · rw [card_globalBalanceWitness_false]; omega
  · rw [discrepancy_globalBalanceWitness]
    have hKpos : (0 : ℝ) < (numKeys 2 n : ℝ) := by
      rw [numKeys_def]; exact Nat.cast_pos.mpr (pow_pos (NeZero.pos n) 2)
    have hrpow : (2 : ℝ) ^ (-(2 : ℝ) / 3) < 1 := by
      rw [← Real.rpow_zero (2 : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    simpa only [mul_one] using mul_lt_mul_of_pos_left hrpow hKpos

/-! ### Small-$n$ Counterexample to the Unguarded Counting and Gram-Row Bounds -/

private def nonConstTriples : Finset (Fin 3 → Bool) :=
  Finset.univ.filter (fun v ↦ ¬(v 0 = v 1 ∧ v 1 = v 2))

private lemma card_nonConstTriples : nonConstTriples.card = 6 := by decide

private def oneNonConstBlock (t : Fin 5) (b : Fin 4 → Bool) (v : Fin 3 → Bool) :
    AlphaSpace 5 3 :=
  fun j ↦
    if _ : j.1 = t.1 then v
    else if _ : j.1 < t.1 then fun _ ↦ b ⟨j.1, by omega⟩
    else fun _ ↦ b ⟨j.1 - 1, by omega⟩

private lemma oneNonConstBlock_const_of_ne {t j : Fin 5} (b : Fin 4 → Bool) (v : Fin 3 → Bool)
    (h : j ≠ t) : ∃ c : Bool, oneNonConstBlock t b v j = fun _ ↦ c := by
  have hne : j.1 ≠ t.1 := fun hval ↦ h (Fin.ext hval)
  by_cases hlt : j.1 < t.1
  · exact ⟨b ⟨j.1, by omega⟩, by ext s; simp [oneNonConstBlock, hne, hlt]⟩
  · exact ⟨b ⟨j.1 - 1, by omega⟩, by ext s; simp [oneNonConstBlock, hne, hlt]⟩

private lemma abs_sum_bitSign_const (c : Bool) : |∑ _ : Fin 3, bitSign c| = 3 := by
  rw [Fin.sum_univ_three]; cases c <;> norm_num

private lemma one_le_abs_sum_bitSign (v : Fin 3 → Bool) :
    (1 : ℝ) ≤ |∑ s : Fin 3, bitSign (v s)| := by
  rw [Fin.sum_univ_three]; cases v 0 <;> cases v 1 <;> cases v 2 <;> norm_num

private lemma oneNonConstBlock_mem_badDiscrepancySet
    (t : Fin 5) (b : Fin 4 → Bool) (v : Fin 3 → Bool) :
    oneNonConstBlock t b v ∈ badDiscrepancySet 5 3 (0 : Fin 1) := by
  rw [mem_badDiscrepancySet, discrepancy_eq_prod]
  have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin 5))
    (fun j ↦ |∑ s : Fin 3, bitSign (oneNonConstBlock t b v j s)|) (Finset.mem_univ t)
  have hconst : ∀ j ∈ Finset.univ.erase t,
      |∑ s : Fin 3, bitSign (oneNonConstBlock t b v j s)| = 3 := fun j hj ↦ by
    obtain ⟨c, hfn⟩ := oneNonConstBlock_const_of_ne b v (Finset.mem_erase.mp hj).1
    simp_rw [hfn]; exact abs_sum_bitSign_const c
  have hprod_ge : (81 : ℝ) ≤ ∏ j : Fin 5,
      |∑ s : Fin 3, bitSign (oneNonConstBlock t b v j s)| := by
    rw [← hsplit, Finset.prod_congr rfl hconst, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ, Fintype.card_fin]
    have ht := one_le_abs_sum_bitSign (oneNonConstBlock t b v t)
    norm_num at ht ⊢; nlinarith
  have hlt81 : (numKeys 5 3 : ℝ) * (2 : ℝ) ^ (-(5 : ℝ) / 3) < 81 := by
    rw [numKeys_def]; push_cast
    refine lt_of_pow_lt_pow_left₀ 3 (by positivity) ?_
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(5 : ℝ) / 3)) 3,
      ← Real.rpow_mul (by positivity),
      show (-(5 : ℝ) / 3) * (3 : ℕ) = -((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  exact lt_of_lt_of_le hlt81 hprod_ge

private lemma oneNonConstBlock_injOn :
    Set.InjOn
      (fun p : Fin 5 × (Fin 4 → Bool) × (Fin 3 → Bool) ↦ oneNonConstBlock p.1 p.2.1 p.2.2)
      (((Finset.univ : Finset (Fin 5)) ×ˢ
        ((Finset.univ : Finset (Fin 4 → Bool)) ×ˢ nonConstTriples) :
          Finset (Fin 5 × (Fin 4 → Bool) × (Fin 3 → Bool))) :
            Set (Fin 5 × (Fin 4 → Bool) × (Fin 3 → Bool))) := by
  rintro ⟨t₁, b₁, v₁⟩ h₁ ⟨t₂, b₂, v₂⟩ h₂ heq
  simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_univ, true_and,
    nonConstTriples, Finset.mem_filter] at h₁ h₂
  have ht : t₁ = t₂ := by
    by_contra hne
    have hrow := congrFun heq t₁; dsimp only at hrow
    have hleft : oneNonConstBlock t₁ b₁ v₁ t₁ = v₁ := by simp [oneNonConstBlock]
    obtain ⟨c, hright⟩ := oneNonConstBlock_const_of_ne b₂ v₂ hne
    rw [hleft, hright] at hrow; exact h₁ (by simp [hrow])
  subst ht
  have hv : v₁ = v₂ := by simpa [oneNonConstBlock] using congrFun heq t₁
  have hb : b₁ = b₂ := by
    ext i
    by_cases hi : i.1 < t₁.1
    · have hne : i.1 ≠ t₁.1 := by omega
      simpa [oneNonConstBlock, hne, hi] using congrFun (congrFun heq ⟨i.1, by omega⟩) 0
    · have hne : i.1 + 1 ≠ t₁.1 := by omega
      have hlt : ¬(i.1 + 1 < t₁.1) := by omega
      simpa [oneNonConstBlock, hne, hlt] using congrFun (congrFun heq ⟨i.1 + 1, by omega⟩) 0
  simp [hv, hb]

/-- At $k = 5$, $n = 3$, and $m = 1$, there are at least $480$ strings in
`badDiscrepancySet 5 3 0`. -/
theorem card_badDiscrepancySet_five_three_ge :
    480 ≤ (badDiscrepancySet 5 3 (0 : Fin 1)).card := by
  have hle : ((Finset.univ : Finset (Fin 5)) ×ˢ
        ((Finset.univ : Finset (Fin 4 → Bool)) ×ˢ nonConstTriples)).card ≤
      (badDiscrepancySet 5 3 (0 : Fin 1)).card :=
    Finset.card_le_card_of_injOn (fun p ↦ oneNonConstBlock p.1 p.2.1 p.2.2)
      (fun p _ ↦ oneNonConstBlock_mem_badDiscrepancySet p.1 p.2.1 p.2.2) oneNonConstBlock_injOn
  rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    card_nonConstTriples] at hle
  omega

/-- Small-$n$ counterexample disproving both the unguarded high-discrepancy cardinality bound and
the unguarded Gram-matrix row bound at $k = 5$, $n = 3$, and $m = 1$ (which satisfies $m < n$). -/
theorem errata_lemma2_and_lemma3_small_n_counterexample :
    (2 : ℝ) ^ ((544 : ℝ) / 1000 * (5 : ℕ) * (3 : ℕ)) <
        ((badDiscrepancySet 5 3 (0 : Fin 1)).card : ℝ) ∧
      ∀ j : Fin (numStrings 5 3),
        (2 : ℝ) ^ ((544 : ℝ) / 1000 * (5 : ℕ) * (3 : ℕ)) <
          ((Finset.univ.filter (fun j' : Fin (numStrings 5 3) ↦
            (numKeys 5 3 : ℝ) * (2 : ℝ) ^ (-(5 : ℝ) / 3) <
              |gramMatrixEnum (0 : Fin 1) j j'|)).card : ℝ) := by
  have hexp : (2 : ℝ) ^ ((544 : ℝ) / 1000 * (5 : ℕ) * (3 : ℕ)) < (2 : ℝ) ^ ((17 : ℝ) / 2) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have h480 : (2 : ℝ) ^ ((17 : ℝ) / 2) < (480 : ℝ) := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((17 : ℝ) / 2)) 2, ← Real.rpow_mul (by positivity),
      show ((17 : ℝ) / 2) * (2 : ℕ) = ((17 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hcard : (480 : ℝ) ≤ ((badDiscrepancySet 5 3 (0 : Fin 1)).card : ℝ) := by
    exact_mod_cast card_badDiscrepancySet_five_three_ge
  have hbad : (2 : ℝ) ^ ((544 : ℝ) / 1000 * (5 : ℕ) * (3 : ℕ)) <
      ((badDiscrepancySet 5 3 (0 : Fin 1)).card : ℝ) :=
    lt_of_lt_of_le (lt_trans hexp h480) hcard
  refine ⟨hbad, fun j ↦ ?_⟩
  rw [show (-(5 : ℝ) / 3) = -((5 : ℕ) : ℝ) / 3 by norm_num, card_gramMatrix_row_gt_eq]
  exact hbad

/-! ### Multi-Bit Parity Attack Against Bit Security and Semantic Security -/

private theorem bitSign_injective : Function.Injective bitSign := by
  intro a b h; cases a <;> cases b <;> simp at h ⊢ <;> norm_num at h

private theorem bitSign_xorSum {N : ℕ} (f : Fin N → Bool) :
    bitSign (xorSum f) = ∏ r : Fin N, bitSign (f r) := by
  induction N with
  | zero => simp
  | succ N ih => rw [xorSum_succ, ← bitSign_mul_bitSign, Fin.prod_univ_succ, ih]

/-- Permutation invariance of `xorSum` under any bijection `e : Fin N ≃ Fin N`. -/
theorem xorSum_comp_equiv {N : ℕ} (e : Fin N ≃ Fin N) (f : Fin N → Bool) :
    xorSum (f ∘ e) = xorSum f := by
  apply bitSign_injective; rw [bitSign_xorSum, bitSign_xorSum]
  exact Fintype.prod_equiv e _ _ (fun _ ↦ rfl)

/-- Commutativity of nested `xorSum` folds over `Fin N` and `Fin K`. -/
theorem xorSum_comm {N K : ℕ} (f : Fin N → Fin K → Bool) :
    xorSum (fun r ↦ xorSum (fun j ↦ f r j)) = xorSum (fun j ↦ xorSum (fun r ↦ f r j)) := by
  apply bitSign_injective; rw [bitSign_xorSum]; simp_rw [bitSign_xorSum]
  exact Finset.prod_comm

private theorem xorSum_const_false (N : ℕ) : xorSum (fun _ : Fin N ↦ false) = false := by
  induction N with
  | zero => rfl
  | succ N ih => rw [xorSum_succ, ih]; rfl

/-- Parity of the even-indexed entries $\bigoplus_{r=0}^{99} \alpha^{(j)}[2r]$ of block $j$. -/
def evenParity (α : AlphaSpace 300 200) (j : Fin 300) : Bool :=
  xorSum (fun r : Fin 100 ↦ α j ⟨2 * r.1, by omega⟩)

theorem evenParity_def (α : AlphaSpace 300 200) (j : Fin 300) :
    evenParity α j = xorSum (fun r : Fin 100 ↦ α j ⟨2 * r.1, by omega⟩) := by rfl

/-- Parity of the odd-indexed entries $\bigoplus_{r=0}^{99} \alpha^{(j)}[2r+1]$ of block $j$. -/
def oddParity (α : AlphaSpace 300 200) (j : Fin 300) : Bool :=
  xorSum (fun r : Fin 100 ↦ α j ⟨2 * r.1 + 1, by omega⟩)

theorem oddParity_def (α : AlphaSpace 300 200) (j : Fin 300) :
    oddParity α j = xorSum (fun r : Fin 100 ↦ α j ⟨2 * r.1 + 1, by omega⟩) := by rfl

/-- Phase-I recording function storing `evenParity α j` at index $2j$ and `oddParity α j` at
index $2j + 1$, using $\beta = 2k = 600$ bits. -/
def parityRecorder (α : AlphaSpace 300 200) : Fin (2 * 300) → Bool :=
  fun l ↦
    if l.1 % 2 = 0 then evenParity α ⟨l.1 / 2, by omega⟩
    else oddParity α ⟨l.1 / 2, by omega⟩

theorem parityRecorder_def (α : AlphaSpace 300 200) :
    parityRecorder α = fun l ↦
      if l.1 % 2 = 0 then evenParity α ⟨l.1 / 2, by omega⟩
      else oddParity α ⟨l.1 / 2, by omega⟩ := by rfl

@[simp]
theorem parityRecorder_even (α : AlphaSpace 300 200) (j : Fin 300) :
    parityRecorder α ⟨2 * j.1, by omega⟩ = evenParity α j := by
  rw [parityRecorder_def]
  simp only [Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2), Fin.eta]

@[simp]
theorem parityRecorder_odd (α : AlphaSpace 300 200) (j : Fin 300) :
    parityRecorder α ⟨2 * j.1 + 1, by omega⟩ = oddParity α j := by
  rw [parityRecorder_def]
  have hmod : (2 * j.1 + 1) % 2 ≠ 0 := by omega
  have hdiv : (2 * j.1 + 1) / 2 = j.1 := by omega
  simp only [hmod, ↓reduceIte, hdiv, Fin.eta]

/-- Even-step shift invariance modulo $200$: summing $\alpha^{(j)}[z + 2r \bmod 200]$ over
$r \in \mathrm{Fin}\, 100$ recovers `evenParity α j` when $z.\mathrm{val}$ is even and
`oddParity α j` when $z.\mathrm{val}$ is odd. -/
theorem xorSum_even_shift (α : AlphaSpace 300 200) (j : Fin 300) (z : ZMod 200) :
    xorSum (fun r : Fin 100 ↦
        α j ⟨(z + ((2 * r.1 : ℕ) : ZMod 200)).val, ZMod.val_lt _⟩) =
      if z.val % 2 = 0 then evenParity α j else oddParity α j := by
  let q : Fin 100 := ⟨z.val / 2, by have hz := ZMod.val_lt z; omega⟩
  let e : Fin 100 ≃ Fin 100 := Equiv.addLeft q
  have hval : ∀ r : Fin 100,
      (z + ((2 * r.1 : ℕ) : ZMod 200)).val = (z.val + 2 * r.1) % 200 := fun r ↦ by
    have hz : z = ((z.val : ℕ) : ZMod 200) := (ZMod.natCast_zmod_val z).symm
    conv_lhs => rw [hz, ← Nat.cast_add, ZMod.val_natCast]
  have heval : ∀ r : Fin 100, (e r).1 = (z.val / 2 + r.1) % 100 := fun r ↦ by
    simp only [e, q, Equiv.coe_addLeft, Fin.val_add]
  split_ifs with heven
  · rw [evenParity_def, ← xorSum_comp_equiv e (fun r : Fin 100 ↦ α j ⟨2 * r.1, by omega⟩)]
    congr 1; funext r; congr 2; rw [hval, heval]; omega
  · rw [oddParity_def, ← xorSum_comp_equiv e (fun r : Fin 100 ↦ α j ⟨2 * r.1 + 1, by omega⟩)]
    congr 1; funext r; congr 2; rw [hval, heval]; omega

/-- Phase-II key-parity aggregate computed from the recorded parities $\eta$ and secret key
$Z$. -/
def parityKeyMask (η : Fin (2 * 300) → Bool) (Z : KeySpace 300 200) : Bool :=
  xorSum (fun j : Fin 300 ↦
    if (Z j).val % 2 = 0 then η ⟨2 * j.1, by omega⟩ else η ⟨2 * j.1 + 1, by omega⟩)

theorem parityKeyMask_def (η : Fin (2 * 300) → Bool) (Z : KeySpace 300 200) :
    parityKeyMask η Z = xorSum (fun j : Fin 300 ↦
      if (Z j).val % 2 = 0 then η ⟨2 * j.1, by omega⟩ else η ⟨2 * j.1 + 1, by omega⟩) := by rfl

private lemma parityKeyMask_parityRecorder (α : AlphaSpace 300 200) (Z : KeySpace 300 200) :
    parityKeyMask (parityRecorder α) Z =
      xorSum (fun r : Fin 100 ↦ finalKeyBit α Z (⟨2 * r.1, by omega⟩ : Fin 199)) := by
  rw [parityKeyMask_def]
  have h1 : (fun j : Fin 300 ↦
      if (Z j).val % 2 = 0 then parityRecorder α ⟨2 * j.1, by omega⟩
      else parityRecorder α ⟨2 * j.1 + 1, by omega⟩) =
      fun j : Fin 300 ↦
        xorSum (fun r : Fin 100 ↦
          α j ⟨(Z j + ((2 * r.1 : ℕ) : ZMod 200)).val, ZMod.val_lt _⟩) := by
    funext j; rw [parityRecorder_even, parityRecorder_odd]
    exact (xorSum_even_shift α j (Z j)).symm
  rw [h1, ← xorSum_comm]; congr 1

/-- Phase-II bit-recovery decoder $B_2(\eta, Z, \mathbf{X}^{-0})$ recovering $X_0$ from the
stored parities $\eta$, the secret key $Z$, and the even coordinates $X_2, X_4, \dots, X_{198}$
of the punctured key $\mathbf{X}^{-0}$. -/
def parityBitDecoder (η : Fin (2 * 300) → Bool) (Z : KeySpace 300 200)
    (xMinus : {l : Fin 199 // l ≠ (0 : Fin 199)} → Bool) : Bool :=
  xor (parityKeyMask η Z) (xorSum (fun r : Fin 99 ↦
    xMinus ⟨⟨2 * (r.1 + 1), by omega⟩, Fin.ne_of_val_ne (by change 2 * (r.1 + 1) ≠ 0; omega)⟩))

theorem parityBitDecoder_def (η : Fin (2 * 300) → Bool) (Z : KeySpace 300 200)
    (xMinus : {l : Fin 199 // l ≠ (0 : Fin 199)} → Bool) :
    parityBitDecoder η Z xMinus = xor (parityKeyMask η Z) (xorSum (fun r : Fin 99 ↦
      xMinus ⟨⟨2 * (r.1 + 1), by omega⟩,
        Fin.ne_of_val_ne (by change 2 * (r.1 + 1) ≠ 0; omega)⟩)) := by rfl

/-- Exact deterministic recovery of $X_0$ by `parityBitDecoder` from `parityRecorder α` and the
punctured key $\mathbf{X}^{-0}$ for every $(\alpha, Z)$. -/
theorem parityBitDecoder_correct (α : AlphaSpace 300 200) (Z : KeySpace 300 200) :
    parityBitDecoder (parityRecorder α) Z (puncturedKey α Z (0 : Fin 199)) =
      finalKeyBit α Z (0 : Fin 199) := by
  rw [parityBitDecoder_def, parityKeyMask_parityRecorder, xorSum_succ]
  simp only [puncturedKey_apply, Fin.val_zero, mul_zero]
  have hzero : (⟨0, by omega⟩ : Fin 199) = (0 : Fin 199) := rfl
  have hrest : (fun r : Fin 99 ↦ finalKeyBit α Z (⟨2 * r.succ.1, by omega⟩ : Fin 199)) =
      (fun r : Fin 99 ↦ finalKeyBit α Z (⟨2 * (r.1 + 1), by omega⟩ : Fin 199)) := rfl
  rw [hzero, hrest, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- Phase-II semantic-security distinguisher $A_2(\eta, Z, \mathbf{C})$ computing $M_0$ via the
same even-coordinate parity cancellation. -/
def parityDistinguisher (η : Fin (2 * 300) → Bool) (Z : KeySpace 300 200)
    (C : Message 199) : Bool :=
  xor (parityKeyMask η Z) (xorSum (fun r : Fin 100 ↦ C ⟨2 * r.1, by omega⟩))

theorem parityDistinguisher_def (η : Fin (2 * 300) → Bool) (Z : KeySpace 300 200)
    (C : Message 199) :
    parityDistinguisher η Z C =
      xor (parityKeyMask η Z) (xorSum (fun r : Fin 100 ↦ C ⟨2 * r.1, by omega⟩)) := by rfl

private lemma parityDistinguisher_encrypt (M : Message 199)
    (α : AlphaSpace 300 200) (Z : KeySpace 300 200) :
    parityDistinguisher (parityRecorder α) Z (encrypt M α Z) =
      xorSum (fun r : Fin 100 ↦ M ⟨2 * r.1, by omega⟩) := by
  rw [parityDistinguisher_def, parityKeyMask_parityRecorder]
  simp only [encrypt_apply]
  rw [xorSum_xor, Bool.xor_left_comm, Bool.xor_self, Bool.xor_false]

/-- Plaintext zero vector $\mathbf{M}^0 = \mathbf{0} \in \{0,1\}^{199}$. -/
def counterexampleMsgZero : Message 199 := fun _ ↦ false

@[simp] theorem counterexampleMsgZero_apply (l : Fin 199) :
    counterexampleMsgZero l = false := by rfl

/-- Plaintext unit vector $\mathbf{M}^1 = (1, 0, \dots, 0) \in \{0,1\}^{199}$. -/
def counterexampleMsgOne : Message 199 := fun l ↦ decide (l.1 = 0)

@[simp] theorem counterexampleMsgOne_apply (l : Fin 199) :
    counterexampleMsgOne l = decide (l.1 = 0) := by rfl

private lemma parityDistinguisher_msgZero (α : AlphaSpace 300 200) (Z : KeySpace 300 200) :
    parityDistinguisher (parityRecorder α) Z (encrypt counterexampleMsgZero α Z) = false := by
  rw [parityDistinguisher_encrypt]
  have hfun : (fun r : Fin 100 ↦ counterexampleMsgZero ⟨2 * r.1, by omega⟩) = fun _ ↦ false :=
    funext fun r ↦ counterexampleMsgZero_apply _
  rw [hfun]; exact xorSum_const_false 100

private lemma parityDistinguisher_msgOne (α : AlphaSpace 300 200) (Z : KeySpace 300 200) :
    parityDistinguisher (parityRecorder α) Z (encrypt counterexampleMsgOne α Z) = true := by
  rw [parityDistinguisher_encrypt, xorSum_succ]
  have hfun : (fun r : Fin 99 ↦ counterexampleMsgOne ⟨2 * r.succ.1, by omega⟩) =
      fun _ ↦ false := by funext r; rw [counterexampleMsgOne_apply]; simp [Fin.val_succ]
  rw [hfun, xorSum_const_false, Bool.xor_false, counterexampleMsgOne_apply]; simp

/-- Multi-bit counterexample disproving the unguarded bit-security and semantic-security bounds
for $m \ge 2$ ($m < n$) under all standing hypotheses ($167 \le n$, $m < n$, $k = 300$,
$\beta = 600 \le 0.45 kn$). -/
theorem errata_prop1_and_thm1_multibit_counterexample :
    167 ≤ (200 : ℕ) ∧ (199 : ℕ) < 200 ∧
      ((600 : ℕ) : ℝ) ≤ (45 : ℝ) / 100 * 300 * 200 ∧
      (∃ (B₁ : AlphaSpace 300 200 → (Fin 600 → Bool))
          (B₂ : (Fin 600 → Bool) → KeySpace 300 200 →
            ({l : Fin 199 // l ≠ (0 : Fin 199)} → Bool) → Bool),
        (2 : ℝ) ^ (-(300 : ℝ) / 6) + (2 : ℝ) ^ (-(2 : ℝ) / 1000 * 300 * 200 + 1) <
          |(uniformProb (AlphaSpace 300 200 × KeySpace 300 200)).real
            {p | B₂ (B₁ p.1) p.2 (puncturedKey p.1 p.2 (0 : Fin 199)) =
              finalKeyBit p.1 p.2 (0 : Fin 199)} - 1 / 2|) ∧
      (∃ (M₀ M₁ : Message 199)
          (A₁ : AlphaSpace 300 200 → (Fin 600 → Bool))
          (A₂ : (Fin 600 → Bool) → KeySpace 300 200 → Message 199 → Bool),
        M₀ ≠ M₁ ∧
        (199 : ℝ) * ((2 : ℝ) ^ (-(300 : ℝ) / 6 + 1) +
            (2 : ℝ) ^ (-(2 : ℝ) / 1000 * 300 * 200 + 2)) <
          |(uniformProb (AlphaSpace 300 200 × KeySpace 300 200)).real
              {p | A₂ (A₁ p.1) p.2 (encrypt M₁ p.1 p.2) = true} -
            (uniformProb (AlphaSpace 300 200 × KeySpace 300 200)).real
              {p | A₂ (A₁ p.1) p.2 (encrypt M₀ p.1 p.2) = true}|) := by
  let Ω := AlphaSpace 300 200 × KeySpace 300 200
  have huniv_prob : (uniformProb Ω).real {p : Ω | True} = 1 := by
    rw [uniformProb_real_setOf]; simp only [Finset.filter_true, Finset.card_univ]
    exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hempty_prob : (uniformProb Ω).real {p : Ω | False} = 0 := by
    rw [uniformProb_real_setOf]
    simp only [Finset.filter_false, Finset.card_empty, Nat.cast_zero, zero_div]
  refine ⟨by omega, by omega, by norm_num, ?_, ?_⟩
  · refine ⟨parityRecorder, parityBitDecoder, ?_⟩
    have huniv : {p : Ω |
        parityBitDecoder (parityRecorder p.1) p.2 (puncturedKey p.1 p.2 (0 : Fin 199)) =
          finalKeyBit p.1 p.2 (0 : Fin 199)} = {p : Ω | True} := by
      ext p; simp only [Set.mem_ofPred_eq, iff_true]; exact parityBitDecoder_correct p.1 p.2
    rw [huniv, huniv_prob]; norm_num
  · refine ⟨counterexampleMsgZero, counterexampleMsgOne, parityRecorder,
      parityDistinguisher, ?_, ?_⟩
    · intro h
      have h0 := congrFun h 0
      rw [counterexampleMsgZero_apply, counterexampleMsgOne_apply] at h0; simp at h0
    · have hset1 : {p : Ω | parityDistinguisher (parityRecorder p.1) p.2
          (encrypt counterexampleMsgOne p.1 p.2) = true} = {p : Ω | True} := by
        ext p; simp only [Set.mem_ofPred_eq, iff_true]; exact parityDistinguisher_msgOne p.1 p.2
      have hset0 : {p : Ω | parityDistinguisher (parityRecorder p.1) p.2
          (encrypt counterexampleMsgZero p.1 p.2) = true} = {p : Ω | False} := by
        ext p; simp only [Set.mem_ofPred_eq, iff_false]; rw [parityDistinguisher_msgZero]; decide
      rw [hset1, hset0, huniv_prob, hempty_prob]; norm_num

end Papers.arxiv_2403_18935
