module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Verónica Becher, Olivier Carton, and Santiago Figueira, "Rauzy complexity and block entropy",
arXiv:2406.18383 (v2), https://arxiv.org/abs/2406.18383v2. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2406_18383.MainBounds

/-!
# Sharpness of the Main Rauzy Complexity and Block Entropy Bounds

Proof of `Proposition~\ref{prop:sharp}` and the combined statement of `Theorem~\ref{thm:main}`:
for every $\alpha \in [0, 1/2]$ and $\varepsilon > 0$, there exist $x, x' \in \mathbb{B}^\mathbb{N}$
with $\underline{\gamma}, \overline{\gamma}, \underline{\beta}, \overline{\beta}$ all equal to
$\alpha$ such that $\underline{h}(x) = \overline{h}(x) \le 2\alpha + \varepsilon$ (constructed
via periodic-phase Markov chains) and $\underline{h}(x') = \overline{h}(x') = \mathfrak{h}(\alpha)$
(constructed via Bernoulli generic sequences).

## Main declarations
- `prop_sharp`:
  sharpness of the lower and upper bounds for every $\alpha \in [0, 1/2]$ and $\varepsilon > 0$
  (`Proposition~\ref{prop:sharp}` and `Theorem~\ref{thm:main}`, item 2).
- `thm_main`:
  combined statement of `Theorem~\ref{thm:main}`.

## Source correspondence
In `rauzydim_R2.tex` (`arXiv:2406.18383v2`), Sections 1 and 4:
- `Theorem~\ref{thm:main}` (Section 1, lines 460–476; Section 4, lines 964–1046): `thm_main`.
- `Proposition~\ref{prop:sharp}` (Section 4, lines 1047–1098): `prop_sharp`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2406_18383

/-! ### 1. Upper-Bound Sharpness via Bernoulli Generic Sequences -/

section Sharpness

private lemma negMulLog2_mul {u v : ℝ} :
    negMulLog2 (u * v) = u * negMulLog2 v + v * negMulLog2 u := by
  rw [negMulLog2_def, negMulLog2_def, negMulLog2_def, Real.negMulLog_mul]
  ring

private lemma cylProb_bernoulliChain_append (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (w : List Bool) (b : Bool) :
    cylProb (bernoulliChain α h0 h1) (w ++ [b]) =
      cylProb (bernoulliChain α h0 h1) w * (if b then 1 - α else α) := by
  induction w with
  | nil =>
    rw [List.nil_append, cylProb_nil, one_mul, cylProb_bernoulliChain_cons, cylProb_nil, mul_one]
  | cons a ws ih =>
    rw [List.cons_append, cylProb_bernoulliChain_cons, cylProb_bernoulliChain_cons, ih]
    ring

private lemma sum_negMulLog2_cylProb_bernoulli (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) (k : ℕ) :
    ∑ a : Fin k → Bool,
        negMulLog2 (cylProb (bernoulliChain α h0 h1) (blockToWord a)) =
      (k : ℝ) * binaryEntropy α := by
  induction k with
  | zero =>
    have huniq : Unique (Fin 0 → Bool) := inferInstance
    rw [Finset.univ_unique, Finset.sum_singleton]
    have hnil : ∀ a : Fin 0 → Bool, blockToWord a = [] := fun a ↦ by simp [blockToWord_def]
    rw [hnil, cylProb_nil, negMulLog2_def, Real.negMulLog_one, zero_div, Nat.cast_zero, zero_mul]
  | succ m ih =>
    let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      { toFun := fun a ↦ (a 0, fun j : Fin m ↦ a j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun a ↦ by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun p ↦ by
          ext1
          · simp
          · funext j; simp }
    rw [← e.symm.sum_comp
      fun a : Fin (m + 1) → Bool ↦ negMulLog2 (cylProb (bernoulliChain α h0 h1) (blockToWord a))]
    rw [Fintype.sum_prod_type]
    have hcons : ∀ (b : Bool) (a₀ : Fin m → Bool),
        blockToWord (e.symm (b, a₀)) = b :: blockToWord a₀ := by
      intro b a₀
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      cases i with
      | zero => simp [blockToWord_def, e]
      | succ j => simp [blockToWord_def, e]
    have hterm : ∀ (b : Bool) (a₀ : Fin m → Bool),
        negMulLog2 (cylProb (bernoulliChain α h0 h1) (blockToWord (e.symm (b, a₀)))) =
          (if b then 1 - α else α) *
              negMulLog2 (cylProb (bernoulliChain α h0 h1) (blockToWord a₀)) +
            cylProb (bernoulliChain α h0 h1) (blockToWord a₀) *
              negMulLog2 (if b then 1 - α else α) := by
      intro b a₀
      rw [hcons b a₀, cylProb_bernoulliChain_cons, negMulLog2_mul]
    have hinner : ∀ b : Bool,
        (∑ a₀ : Fin m → Bool,
          negMulLog2 (cylProb (bernoulliChain α h0 h1) (blockToWord (e.symm (b, a₀))))) =
          (if b then 1 - α else α) * ((m : ℝ) * binaryEntropy α) +
            negMulLog2 (if b then 1 - α else α) := by
      intro b
      simp_rw [hterm b, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ih,
        sum_cylProb_blockToWord, one_mul]
    simp_rw [hinner, Fintype.sum_bool]
    have hsum_p : (if true then 1 - α else α) + (if false then 1 - α else α) = 1 := by
      simp
    have hbin : negMulLog2 (if true then 1 - α else α) + negMulLog2 (if false then 1 - α else α) =
        binaryEntropy α := by
      simp only [negMulLog2_def, binaryEntropy_def,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      simp [add_comm, add_div]
    calc ((if true then 1 - α else α) * ((m : ℝ) * binaryEntropy α) +
            negMulLog2 (if true then 1 - α else α)) +
          ((if false then 1 - α else α) * ((m : ℝ) * binaryEntropy α) +
            negMulLog2 (if false then 1 - α else α))
        = ((if true then 1 - α else α) + (if false then 1 - α else α)) *
              ((m : ℝ) * binaryEntropy α) +
            (negMulLog2 (if true then 1 - α else α) +
              negMulLog2 (if false then 1 - α else α)) := by ring
      _ = ((m + 1 : ℕ) : ℝ) * binaryEntropy α := by
          rw [hsum_p, one_mul, hbin, Nat.cast_add, Nat.cast_one]
          ring

private lemma prop_sharp_upper_witness {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) :
    ∃ x' : ℕ → Bool,
      lowerRauzyGamma x' = α ∧ upperRauzyGamma x' = α ∧
      lowerRauzyBeta x' = α ∧ upperRauzyBeta x' = α ∧
      lowerBlockEntropy x' = binaryEntropy α ∧ upperBlockEntropy x' = binaryEntropy α := by
  have h1 : α ≤ 1 := hα1.trans (by norm_num)
  let M := bernoulliChain α hα0 h1
  obtain ⟨x', hx'⟩ := exists_generic_seq M
  have hmin : α ≤ 1 - α := by linarith
  have hgamma_len : ∀ ℓ : ℕ, lowerRauzyGammaLen ℓ x' = α ∧ upperRauzyGammaLen ℓ x' = α := by
    intro ℓ
    have heq : (∑ w : Fin ℓ → Bool,
        min (cylProb M (blockToWord w ++ [false])) (cylProb M (blockToWord w ++ [true]))) = α := by
      have hterm : ∀ w : Fin ℓ → Bool,
          min (cylProb M (blockToWord w ++ [false])) (cylProb M (blockToWord w ++ [true])) =
            cylProb M (blockToWord w) * α := by
        intro w
        rw [cylProb_bernoulliChain_append α hα0 h1, cylProb_bernoulliChain_append α hα0 h1]
        simp only [ite_true]
        exact min_eq_left (mul_le_mul_of_nonneg_left hmin (cylProb_nonneg M _))
      simp_rw [hterm, ← Finset.sum_mul, sum_cylProb_blockToWord, one_mul]
    exact ⟨(hx'.lowerRauzyGammaLen_eq ℓ).trans heq, (hx'.upperRauzyGammaLen_eq ℓ).trans heq⟩
  have hbeta_len : ∀ ℓ : ℕ, lowerRauzyBetaLen ℓ x' = α ∧ upperRauzyBetaLen ℓ x' = α := by
    intro ℓ
    have heq : (∑ w : Fin ℓ → Bool,
        min (cylProb M (false :: blockToWord w)) (cylProb M (true :: blockToWord w))) = α := by
      have hterm : ∀ w : Fin ℓ → Bool,
          min (cylProb M (false :: blockToWord w)) (cylProb M (true :: blockToWord w)) =
            α * cylProb M (blockToWord w) := by
        intro w
        rw [cylProb_bernoulliChain_cons α hα0 h1, cylProb_bernoulliChain_cons α hα0 h1]
        simp only [ite_true]
        exact min_eq_left (mul_le_mul_of_nonneg_right hmin (cylProb_nonneg M _))
      simp_rw [hterm, ← Finset.mul_sum, sum_cylProb_blockToWord, mul_one]
    exact ⟨(hx'.lowerRauzyBetaLen_eq ℓ).trans heq, (hx'.upperRauzyBetaLen_eq ℓ).trans heq⟩
  have hent_len : ∀ k : ℕ, 1 ≤ k →
      lowerBlockEntropyLen k x' = binaryEntropy α ∧
        upperBlockEntropyLen k x' = binaryEntropy α := by
    intro k hk
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : (1 / (k : ℝ)) * ∑ a : Fin k → Bool, negMulLog2 (cylProb M (blockToWord a)) =
        binaryEntropy α := by
      rw [sum_negMulLog2_cylProb_bernoulli α hα0 h1 k, one_div, inv_mul_cancel_left₀ hk_ne]
    exact ⟨(hx'.lowerBlockEntropyLen_eq hk).trans heq,
      (hx'.upperBlockEntropyLen_eq hk).trans heq⟩
  refine ⟨x', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tendsto_nhds_unique (tendsto_lowerRauzyGammaLen x')
      ((tendsto_const_nhds (x := α)).congr fun ℓ ↦ (hgamma_len ℓ).1.symm)
  · exact tendsto_nhds_unique (tendsto_upperRauzyGammaLen x')
      ((tendsto_const_nhds (x := α)).congr fun ℓ ↦ (hgamma_len ℓ).2.symm)
  · exact tendsto_nhds_unique (tendsto_lowerRauzyBetaLen x')
      ((tendsto_const_nhds (x := α)).congr fun ℓ ↦ (hbeta_len ℓ).1.symm)
  · exact tendsto_nhds_unique (tendsto_upperRauzyBetaLen x')
      ((tendsto_const_nhds (x := α)).congr fun ℓ ↦ (hbeta_len ℓ).2.symm)
  · exact tendsto_nhds_unique ((tendsto_lowerBlockEntropyLen x').comp (tendsto_add_atTop_nat 1))
      ((tendsto_const_nhds (x := binaryEntropy α)).congr
        fun k ↦ (hent_len (k + 1) (by omega)).1.symm)
  · exact tendsto_nhds_unique ((tendsto_upperBlockEntropyLen x').comp (tendsto_add_atTop_nat 1))
      ((tendsto_const_nhds (x := binaryEntropy α)).congr
        fun k ↦ (hent_len (k + 1) (by omega)).2.symm)

/-! ### 2. Lower-Bound Sharpness via Periodic-Phase Markov Chains -/

private def sharpPhaseProb (q p : ℕ) (α' : ℝ) (s : Fin q) (b : Bool) : ℝ :=
  if s.1 < p then 1 / 2
  else if s.1 = p then (if b then α' else 1 - α')
  else (if b then 0 else 1)

private lemma sharpPhaseProb_nonneg {q p : ℕ} {α' : ℝ} (h0 : 0 ≤ α') (h1 : α' ≤ 1)
    (s : Fin q) (b : Bool) : 0 ≤ sharpPhaseProb q p α' s b := by
  dsimp only [sharpPhaseProb]
  split_ifs <;> linarith

private lemma sharpPhaseProb_sum_bool (q p : ℕ) (α' : ℝ) (s : Fin q) :
    sharpPhaseProb q p α' s false + sharpPhaseProb q p α' s true = 1 := by
  dsimp only [sharpPhaseProb]
  by_cases h1 : s.1 < p
  · rw [ite_eq_left h1, ite_eq_left h1]
    norm_num
  · by_cases h2 : s.1 = p
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      ring
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      norm_num

private lemma sharpPhaseProb_true_le_false {q p : ℕ} {α' : ℝ} (hh : α' ≤ 1 / 2) (s : Fin q) :
    sharpPhaseProb q p α' s true ≤ sharpPhaseProb q p α' s false := by
  dsimp only [sharpPhaseProb]
  by_cases h1 : s.1 < p
  · rw [ite_eq_left h1, ite_eq_left h1]
  · by_cases h2 : s.1 = p
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      linarith
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      norm_num

private def sharpChain (q p : ℕ) [NeZero q] (α' : ℝ) (h0 : 0 ≤ α') (h1 : α' ≤ 1) :
    LabeledMarkovChain (Fin q) where
  trans i b j := if j = i + 1 then sharpPhaseProb q p α' i b else 0
  trans_nonneg i b j := by
    split_ifs
    · exact sharpPhaseProb_nonneg h0 h1 i b
    · exact le_rfl
  trans_sum_one i := by
    rw [Fintype.sum_bool, add_comm]
    simp_rw [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact sharpPhaseProb_sum_bool q p α' i
  stat _ := (q : ℝ)⁻¹
  stat_nonneg _ := by positivity
  stat_sum_one := by
    have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hq]
  stat_stationary j := by
    have hstep : ∑ i : Fin q, ∑ b : Bool, (q : ℝ)⁻¹ *
        (if j = i + 1 then sharpPhaseProb q p α' i b else 0) =
        (q : ℝ)⁻¹ * ∑ i : Fin q, if j = i + 1 then (1 : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Fintype.sum_bool, add_comm, ← mul_add]
      congr 1
      split_ifs
      · exact sharpPhaseProb_sum_bool q p α' i
      · ring
    rw [hstep, Finset.sum_eq_single (j - 1)]
    · simp
    · intro i _ hne
      have hne' : j ≠ i + 1 := by
        intro heq
        apply hne
        rw [heq, add_sub_cancel_right]
      rw [ite_eq_right hne']
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim

private lemma sharpChain_trans (q p : ℕ) [NeZero q] (α' : ℝ) (h0 : 0 ≤ α') (h1 : α' ≤ 1)
    (i : Fin q) (b : Bool) (j : Fin q) :
    (sharpChain q p α' h0 h1).trans i b j =
      if j = i + 1 then sharpPhaseProb q p α' i b else 0 := rfl

private lemma sharpChain_stat (q p : ℕ) [NeZero q] (α' : ℝ) (h0 : 0 ≤ α') (h1 : α' ≤ 1)
    (s : Fin q) :
    (sharpChain q p α' h0 h1).stat s = (q : ℝ)⁻¹ := rfl

private def sharpWordWeight (q p : ℕ) [NeZero q] (α' : ℝ) (s : Fin q) : List Bool → ℝ
  | [] => 1
  | b :: ws => sharpPhaseProb q p α' s b * sharpWordWeight q p α' (s + 1) ws

private lemma sharpWordWeight_nonneg {q p : ℕ} [NeZero q] {α' : ℝ} (h0 : 0 ≤ α') (h1 : α' ≤ 1)
    (s : Fin q) (w : List Bool) : 0 ≤ sharpWordWeight q p α' s w := by
  induction w generalizing s with
  | nil => simp [sharpWordWeight]
  | cons b ws ih =>
    simp only [sharpWordWeight]
    exact mul_nonneg (sharpPhaseProb_nonneg h0 h1 s b) (ih (s + 1))

private lemma fin_add_one_add_ofNat (q : ℕ) [NeZero q] (s : Fin q) (k : ℕ) :
    s + 1 + Fin.ofNat q k = s + Fin.ofNat q (k + 1) := by
  ext
  simp [Fin.val_add]
  ring_nf

private lemma sharpWordWeight_append (q p : ℕ) [NeZero q] (α' : ℝ)
    (s : Fin q) (u v : List Bool) :
    sharpWordWeight q p α' s (u ++ v) =
      sharpWordWeight q p α' s u * sharpWordWeight q p α' (s + Fin.ofNat q u.length) v := by
  induction u generalizing s with
  | nil =>
    simp [sharpWordWeight]
  | cons b ws ih =>
    simp only [List.cons_append, sharpWordWeight, ih (s + 1), fin_add_one_add_ofNat,
      List.length_cons]
    ring

private lemma pathWeight_sharpChain (q p : ℕ) [NeZero q] (α' : ℝ) (h0 : 0 ≤ α') (h1 : α' ≤ 1)
    (s : Fin q) (w : List Bool) (t : Fin q) :
    pathWeight (sharpChain q p α' h0 h1) s w t =
      if t = s + Fin.ofNat q w.length then sharpWordWeight q p α' s w else 0 := by
  induction w generalizing s with
  | nil =>
    have h0' : Fin.ofNat q ([] : List Bool).length = 0 := rfl
    simp only [pathWeight_nil, sharpWordWeight, h0', add_zero]
    split_ifs with h1' h2' h2'
    · rfl
    · exact (h2' h1'.symm).elim
    · exact (h1' h2'.symm).elim
    · rfl
  | cons b ws ih =>
    rw [pathWeight_cons]
    simp_rw [ih, sharpChain_trans]
    rw [Finset.sum_eq_single (s + 1)]
    · simp only [ite_true, List.length_cons, fin_add_one_add_ofNat, sharpWordWeight]
      split_ifs <;> ring
    · intro r _ hne
      rw [ite_eq_right hne, zero_mul]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim

private lemma cylProb_sharpChain (q p : ℕ) [NeZero q] (α' : ℝ) (h0 : 0 ≤ α') (h1 : α' ≤ 1)
    (w : List Bool) :
    cylProb (sharpChain q p α' h0 h1) w =
      (q : ℝ)⁻¹ * ∑ s : Fin q, sharpWordWeight q p α' s w := by
  rw [cylProb_def]
  simp_rw [pathWeight_sharpChain, sharpChain_stat]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  simp

private lemma sharpWordWeight_blockToWord (q p : ℕ) [NeZero q] (α' : ℝ)
    (s : Fin q) {k : ℕ} (a : Fin k → Bool) :
    sharpWordWeight q p α' s (blockToWord a) =
      ∏ j : Fin k, sharpPhaseProb q p α' (s + Fin.ofNat q j.1) (a j) := by
  induction k generalizing s with
  | zero =>
    have hnil : blockToWord a = [] := by simp [blockToWord_def]
    simp [hnil, sharpWordWeight]
  | succ m ih =>
    have hcons : blockToWord a = a 0 :: blockToWord (fun j : Fin m ↦ a j.succ) := by
      refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
      cases i with
      | zero => simp [blockToWord_def]
      | succ j => simp [blockToWord_def]
    rw [hcons, sharpWordWeight, ih (s + 1), Fin.prod_univ_succ]
    have h0 : Fin.ofNat q (0 : Fin (m + 1)).1 = 0 := rfl
    rw [h0, add_zero]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [fin_add_one_add_ofNat]
    rfl

private lemma sharpChain_gamma_beta_eq (q p : ℕ) [NeZero q] (hp : p < q)
    (α' : ℝ) (h0 : 0 ≤ α') (hh : α' ≤ 1 / 2) (ℓ : ℕ) :
    let h1 : α' ≤ 1 := hh.trans (by norm_num)
    let M := sharpChain q p α' h0 h1
    (∑ w : Fin ℓ → Bool,
      min (cylProb M (blockToWord w ++ [false])) (cylProb M (blockToWord w ++ [true]))) =
      ((p : ℝ) / 2 + α') / (q : ℝ) ∧
    (∑ w : Fin ℓ → Bool,
      min (cylProb M (false :: blockToWord w)) (cylProb M (true :: blockToWord w))) =
      ((p : ℝ) / 2 + α') / (q : ℝ) := by
  dsimp only
  have h1 : α' ≤ 1 := hh.trans (by norm_num)
  let M := sharpChain q p α' h0 h1
  have hle_app : ∀ w : List Bool, cylProb M (w ++ [true]) ≤ cylProb M (w ++ [false]) := by
    intro w
    rw [cylProb_sharpChain, cylProb_sharpChain]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (by positivity)
    rw [sharpWordWeight_append, sharpWordWeight_append]
    simp only [sharpWordWeight, mul_one]
    exact mul_le_mul_of_nonneg_left (sharpPhaseProb_true_le_false hh _)
      (sharpWordWeight_nonneg h0 h1 s w)
  have hle_cons : ∀ w : List Bool, cylProb M (true :: w) ≤ cylProb M (false :: w) := by
    intro w
    rw [cylProb_sharpChain, cylProb_sharpChain]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ ?_) (by positivity)
    simp only [sharpWordWeight]
    exact mul_le_mul_of_nonneg_right (sharpPhaseProb_true_le_false hh s)
      (sharpWordWeight_nonneg h0 h1 (s + 1) w)
  have hgamma_sum : (∑ w : Fin ℓ → Bool,
      min (cylProb M (blockToWord w ++ [false])) (cylProb M (blockToWord w ++ [true]))) =
      cylProb M [true] := by
    have hterm : ∀ w : Fin ℓ → Bool,
        min (cylProb M (blockToWord w ++ [false])) (cylProb M (blockToWord w ++ [true])) =
          cylProb M (blockToWord w ++ [true]) :=
      fun w ↦ min_eq_right (hle_app (blockToWord w))
    simp_rw [hterm]
    exact sum_cylProb_prepend_blockToWord M [true] ℓ
  have hbeta_sum : (∑ w : Fin ℓ → Bool,
      min (cylProb M (false :: blockToWord w)) (cylProb M (true :: blockToWord w))) =
      cylProb M [true] := by
    have hterm : ∀ w : Fin ℓ → Bool,
        min (cylProb M (false :: blockToWord w)) (cylProb M (true :: blockToWord w)) =
          cylProb M ([true] ++ blockToWord w) :=
      fun w ↦ min_eq_right (hle_cons (blockToWord w))
    simp_rw [hterm]
    exact sum_cylProb_append_blockToWord M [true] ℓ
  have hcyl_true : cylProb M [true] = ((p : ℝ) / 2 + α') / (q : ℝ) := by
    rw [cylProb_sharpChain]
    have hsum : (∑ s : Fin q, sharpWordWeight q p α' s [true]) = (p : ℝ) / 2 + α' := by
      have hterm : ∀ s : Fin q, sharpWordWeight q p α' s [true] =
          (if s.1 < p then (1 / 2 : ℝ) else 0) + (if s.1 = p then α' else 0) := by
        intro s
        simp only [sharpWordWeight, mul_one, sharpPhaseProb]
        by_cases hlt : s.1 < p
        · have hne : s.1 ≠ p := Nat.ne_of_lt hlt
          simp [hlt, hne]
        · by_cases heq : s.1 = p
          · simp [heq]
          · simp [hlt, heq]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hcard1 : (∑ s : Fin q, if s.1 < p then (1 / 2 : ℝ) else 0) = (p : ℝ) / 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < p then (1 / 2 : ℝ) else 0) q,
          Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        have hflt : (Finset.range q).filter (· < p) = Finset.range p := by
          ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
        rw [hflt, Finset.card_range]
        ring
      have hcard2 : (∑ s : Fin q, if s.1 = p then α' else 0) = α' := by
        let pFin : Fin q := ⟨p, hp⟩
        rw [Finset.sum_eq_single pFin]
        · simp [pFin]
        · intro s _ hne
          have hne' : s.1 ≠ p := fun h ↦ hne (Fin.ext h)
          simp [hne']
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      rw [hcard1, hcard2]
    rw [hsum, inv_mul_eq_div]
  exact ⟨hgamma_sum.trans hcyl_true, hbeta_sum.trans hcyl_true⟩

private lemma sharpChain_sum_negMulLog2_le (q p k : ℕ) [NeZero q] (hk : 1 ≤ k) (hp : p < q)
    (α' : ℝ) (h0 : 0 ≤ α') (h1 : α' ≤ 1) :
    (1 / (k : ℝ)) *
        ∑ a : Fin k → Bool,
          negMulLog2 (cylProb (sharpChain q p α' h0 h1) (blockToWord a)) ≤
      Real.log (q : ℝ) / (Real.log 2 * (k : ℝ)) + ((p : ℝ) + binaryEntropy α') / (q : ℝ) := by
  let w : Fin q × (Fin k → Bool) → ℝ :=
    fun ω ↦ (q : ℝ)⁻¹ * sharpWordWeight q p α' ω.1 (blockToWord ω.2)
  have hw_nn : ∀ ω, 0 ≤ w ω := fun ω ↦
    mul_nonneg (by positivity) (sharpWordWeight_nonneg h0 h1 ω.1 (blockToWord ω.2))
  have hsum_block : ∀ s : Fin q,
      ∑ a : Fin k → Bool, sharpWordWeight q p α' s (blockToWord a) = 1 := by
    intro s
    simp_rw [sharpWordWeight_blockToWord]
    have hpi : Fintype.piFinset (fun _ : Fin k ↦ (Finset.univ : Finset Bool)) = Finset.univ := by
      ext a; simp
    have hprod :
        (∑ a : Fin k → Bool, ∏ j : Fin k, sharpPhaseProb q p α' (s + Fin.ofNat q j.1) (a j)) =
          ∏ j : Fin k, ∑ b : Bool, sharpPhaseProb q p α' (s + Fin.ofNat q j.1) b := by
      have h := Finset.prod_univ_sum (fun _ : Fin k ↦ (Finset.univ : Finset Bool))
        (fun (j : Fin k) (b : Bool) ↦ sharpPhaseProb q p α' (s + Fin.ofNat q j.1) b)
      rw [hpi] at h
      exact h.symm
    rw [hprod]
    refine Finset.prod_eq_one fun j _ ↦ ?_
    rw [Fintype.sum_bool, add_comm]
    exact sharpPhaseProb_sum_bool q p α' (s + Fin.ofNat q j.1)
  have hw_sum : ∑ ω : Fin q × (Fin k → Bool), ENNReal.ofReal (w ω) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ hw_nn ω, Fintype.sum_prod_type]
    have hsum1 : ∑ s : Fin q, ∑ a : Fin k → Bool, w (s, a) = 1 := by
      have hterm : ∀ s : Fin q, ∑ a : Fin k → Bool, w (s, a) = (q : ℝ)⁻¹ := by
        intro s
        simp only [w, ← Finset.mul_sum, hsum_block s, mul_one]
      simp_rw [hterm]
      have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hq]
    rw [hsum1, ENNReal.ofReal_one]
  let P : Measure (Fin q × (Fin k → Bool)) :=
    (PMF.ofFintype (fun ω ↦ ENNReal.ofReal (w ω)) hw_sum).toMeasure
  have _ : IsProbabilityMeasure P := inferInstance
  have hsing : ∀ (s : Fin q) (a : Fin k → Bool), P.real {(s, a)} = w (s, a) := by
    intro s a
    rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nn (s, a))]
  have hsnd_sing : ∀ a : Fin k → Bool,
      (P.map Prod.snd).real {a} = cylProb (sharpChain q p α' h0 h1) (blockToWord a) := by
    intro a
    rw [Measure.real, Measure.map_apply measurable_snd (measurableSet_singleton a),
      ← Measure.real]
    have hpre : Prod.snd ⁻¹' ({a} : Set (Fin k → Bool)) =
        ((Finset.univ.image fun s : Fin q ↦ (s, a) : Finset (Fin q × (Fin k → Bool))) :
          Set (Fin q × (Fin k → Bool))) := by
      ext ⟨s, b⟩
      simp [eq_comm]
    rw [hpre, Measure.real, ← sum_measure_singleton]
    have hinj : Function.Injective (fun s : Fin q ↦ (s, a)) := fun s₁ s₂ h ↦ (Prod.mk.inj h).1
    rw [Finset.sum_image (fun s₁ _ s₂ _ h ↦ hinj h),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _)]
    have hterm : ∀ s : Fin q, (P {(s, a)}).toReal = w (s, a) := fun s ↦ hsing s a
    simp_rw [hterm, w, ← Finset.mul_sum, cylProb_sharpChain]
  have hfst_ent : InformationTheory.shannonEntropyRVReal Prod.fst P ≤ Real.log (q : ℝ) := by
    rw [InformationTheory.shannonEntropyRVReal_def]
    simpa [Fintype.card_fin] using
      InformationTheory.shannonEntropyReal_le_log_card (P.map Prod.fst)
  have hcond_coord : ∀ j : Fin k,
      InformationTheory.condEntropyRVReal (fun ω ↦ ω.2 j) Prod.fst P / Real.log 2 =
        (q : ℝ)⁻¹ * ∑ s : Fin q, binaryEntropy (sharpPhaseProb q p α' s true) := by
    intro j
    let ρ : Measure (Bool × Fin q) := P.map fun ω ↦ (ω.2 j, ω.1)
    have hρ_sing : ∀ (b : Bool) (s : Fin q),
        ρ.real {(b, s)} = (q : ℝ)⁻¹ * sharpPhaseProb q p α' (s + Fin.ofNat q j.1) b := by
      intro b s
      let eSub : {a : Fin k → Bool // a j = b} ≃ ({r : Fin k // r ≠ j} → Bool) :=
        { toFun := fun ⟨a, _⟩ r ↦ a r.1
          invFun := fun g ↦ ⟨fun r ↦ if h : r = j then b else g ⟨r, h⟩, by simp⟩
          left_inv := fun ⟨a, ha⟩ ↦ by
            ext r
            dsimp only
            split_ifs with h
            · rw [h, ha]
            · rfl
          right_inv := fun g ↦ by
            funext ⟨r, hr⟩
            dsimp only
            rw [dite_eq_right hr] }
      have hpre : (fun ω : Fin q × (Fin k → Bool) ↦ (ω.2 j, ω.1)) ⁻¹' {(b, s)} =
          (((Finset.univ.filter fun a : Fin k → Bool ↦ a j = b).image
            fun a ↦ (s, a) : Finset (Fin q × (Fin k → Bool))) :
            Set (Fin q × (Fin k → Bool))) := by
        ext ⟨s', a⟩
        simp [eq_comm]
      rw [Measure.real, Measure.map_apply (measurable_snd.eval.prodMk measurable_fst)
        (measurableSet_singleton _), hpre, ← sum_measure_singleton,
        ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _),
        Finset.sum_image (fun a₁ _ a₂ _ h ↦ (Prod.mk.inj h).2)]
      have hterm : ∀ a : Fin k → Bool,
          (P {(s, a)}).toReal = (q : ℝ)⁻¹ * sharpWordWeight q p α' s (blockToWord a) :=
        fun a ↦ hsing s a
      simp_rw [hterm, ← Finset.mul_sum, sharpWordWeight_blockToWord]
      congr 1
      have hsub_sum :
          (∑ a ∈ Finset.univ.filter (fun a : Fin k → Bool ↦ a j = b),
            ∏ r : Fin k, sharpPhaseProb q p α' (s + Fin.ofNat q r.1) (a r)) =
          ∑ a : {a : Fin k → Bool // a j = b},
            ∏ r : Fin k, sharpPhaseProb q p α' (s + Fin.ofNat q r.1) (a.1 r) := by
        refine Finset.sum_bij (fun a ha ↦ ⟨a, (Finset.mem_filter.1 ha).2⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨a, ha⟩ _ ↦ ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ a, ha⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      rw [hsub_sum, ← eSub.symm.sum_comp]
      have hterm2 : ∀ g : ({r : Fin k // r ≠ j} → Bool),
          (∏ r : Fin k,
              sharpPhaseProb q p α' (s + Fin.ofNat q r.1) ((eSub.symm g).1 r)) =
            sharpPhaseProb q p α' (s + Fin.ofNat q j.1) b *
              ∏ r : {r : Fin k // r ≠ j},
                sharpPhaseProb q p α' (s + Fin.ofNat q r.1.1) (g r) := by
        intro g
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have hj_eq : (eSub.symm g).1 j = b := (eSub.symm g).2
        rw [hj_eq]
        congr 1
        refine Finset.prod_bij (fun (r : Fin k) hr ↦ ⟨r, (Finset.mem_erase.1 hr).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ by simpa using congrArg Subtype.val h)
          (fun ⟨r, hr⟩ _ ↦ ⟨r, Finset.mem_erase.2 ⟨hr, Finset.mem_univ r⟩, rfl⟩)
          fun r hr ↦ by
            have hne : r ≠ j := (Finset.mem_erase.1 hr).1
            simp [eSub, hne]
      simp_rw [hterm2, ← Finset.mul_sum]
      have hprod_rest :
          (∑ g : ({r : Fin k // r ≠ j} → Bool), ∏ r : {r : Fin k // r ≠ j},
            sharpPhaseProb q p α' (s + Fin.ofNat q r.1.1) (g r)) = 1 := by
        have hpi : Fintype.piFinset
            (fun _ : {r : Fin k // r ≠ j} ↦ (Finset.univ : Finset Bool)) = Finset.univ := by
          ext g; simp
        have hprod :
            (∑ g : ({r : Fin k // r ≠ j} → Bool), ∏ r : {r : Fin k // r ≠ j},
              sharpPhaseProb q p α' (s + Fin.ofNat q r.1.1) (g r)) =
              ∏ r : {r : Fin k // r ≠ j},
                ∑ c : Bool, sharpPhaseProb q p α' (s + Fin.ofNat q r.1.1) c := by
          have h := Finset.prod_univ_sum
            (fun _ : {r : Fin k // r ≠ j} ↦ (Finset.univ : Finset Bool))
            (fun (r : {r : Fin k // r ≠ j}) (c : Bool) ↦
              sharpPhaseProb q p α' (s + Fin.ofNat q r.1.1) c)
          rw [hpi] at h
          exact h.symm
        rw [hprod]
        refine Finset.prod_eq_one fun r _ ↦ ?_
        rw [Fintype.sum_bool, add_comm]
        exact sharpPhaseProb_sum_bool q p α' (s + Fin.ofNat q r.1.1)
      rw [hprod_rest, mul_one]
    have hρ_snd : ∀ s : Fin q, ρ.snd.real {s} = (q : ℝ)⁻¹ := by
      intro s
      have hun : Prod.snd ⁻¹' ({s} : Set (Fin q)) = {(false, s)} ∪ {(true, s)} := by
        ext ⟨b, s'⟩
        cases b <;> simp
      rw [Measure.real, Measure.snd_apply (measurableSet_singleton s), hun,
        measure_union (Set.disjoint_singleton.2 (by simp)) (measurableSet_singleton _),
        ENNReal.toReal_add (measure_ne_top ρ _) (measure_ne_top ρ _)]
      change ρ.real {(false, s)} + ρ.real {(true, s)} = (q : ℝ)⁻¹
      rw [hρ_sing false s, hρ_sing true s, ← mul_add, sharpPhaseProb_sum_bool, mul_one]
    rw [InformationTheory.condEntropyRVReal_def]
    change InformationTheory.condEntropyReal ρ / Real.log 2 = _
    rw [InformationTheory.condEntropyReal_def, Finset.sum_div]
    have hterm_s : ∀ s : Fin q,
        (∑ b : Bool, ρ.real {(b, s)} * Real.log (ρ.snd.real {s} / ρ.real {(b, s)})) /
          Real.log 2 =
        (q : ℝ)⁻¹ * binaryEntropy (sharpPhaseProb q p α' (s + Fin.ofNat q j.1) true) := by
      intro s
      rw [Fintype.sum_bool, add_comm]
      have hsum_p := sharpPhaseProb_sum_bool q p α' (s + Fin.ofNat q j.1)
      rw [hρ_sing false s, hρ_sing true s, hρ_snd s]
      have hq_pos : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.2 (NeZero.pos q))
      have hzero : ∀ b : Bool, (q : ℝ)⁻¹ * sharpPhaseProb q p α' (s + Fin.ofNat q j.1) b *
          Real.log ((q : ℝ)⁻¹ / ((q : ℝ)⁻¹ * sharpPhaseProb q p α' (s + Fin.ofNat q j.1) b)) =
          (q : ℝ)⁻¹ * Real.negMulLog (sharpPhaseProb q p α' (s + Fin.ofNat q j.1) b) := by
        intro b
        by_cases hb : sharpPhaseProb q p α' (s + Fin.ofNat q j.1) b = 0
        · simp only [hb, mul_zero, div_zero, Real.log_zero, Real.negMulLog_zero]
        · have hdiv : (q : ℝ)⁻¹ / ((q : ℝ)⁻¹ * sharpPhaseProb q p α' (s + Fin.ofNat q j.1) b) =
              1 / sharpPhaseProb q p α' (s + Fin.ofNat q j.1) b := by
            conv_lhs => arg 1; rw [← mul_one ((q : ℝ)⁻¹)]
            exact mul_div_mul_left 1 _ hq_pos.ne'
          rw [hdiv, one_div, Real.log_inv, Real.negMulLog]
          ring
      rw [hzero false, hzero true, ← mul_add, mul_div_assoc]
      congr 1
      have hsub_eq : sharpPhaseProb q p α' (s + Fin.ofNat q j.1) false =
          1 - sharpPhaseProb q p α' (s + Fin.ofNat q j.1) true := by linarith
      rw [hsub_eq, binaryEntropy_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, add_comm]
    simp_rw [hterm_s, ← Finset.mul_sum]
    congr 1
    let shift : Fin q ≃ Fin q := Equiv.addRight (Fin.ofNat q j.1)
    exact shift.sum_comp (fun s ↦ binaryEntropy (sharpPhaseProb q p α' s true))
  have hcond_le : InformationTheory.condEntropyRVReal Prod.snd Prod.fst P ≤
      ∑ j : Fin k, InformationTheory.condEntropyRVReal (fun ω ↦ ω.2 j) Prod.fst P := by
    have hsub : ∀ (m : ℕ) (hm : m ≤ k),
        InformationTheory.condEntropyRVReal
          (fun ω (r : Fin m) ↦ ω.2 ⟨r.1, r.2.trans_le hm⟩) Prod.fst P ≤
        ∑ r : Fin m,
          InformationTheory.condEntropyRVReal
            (fun ω ↦ ω.2 ⟨r.1, r.2.trans_le hm⟩) Prod.fst P := by
      intro m
      induction m with
      | zero =>
        intro hm
        have hconst : (fun (ω : Fin q × (Fin k → Bool)) (r : Fin 0) ↦
            ω.2 ⟨r.1, r.2.trans_le hm⟩) = fun _ ↦ Fin.elim0 := by
          funext ω r
          exact r.elim0
        rw [hconst, InformationTheory.condEntropyRVReal_const_left Fin.elim0
          measurable_fst.aemeasurable]
        simp
      | succ m ih =>
        intro hm
        let e : (Fin (m + 1) → Bool) ≃ᵐ (Bool × (Fin m → Bool)) :=
          { toFun := fun f ↦ (f (Fin.last m), fun r : Fin m ↦ f r.castSucc)
            invFun := fun p ↦ Fin.snoc p.2 p.1
            left_inv := fun f ↦ by
              funext r
              refine Fin.lastCases ?_ ?_ r <;> simp
            right_inv := fun p ↦ by
              ext1
              · simp
              · funext r; simp
            measurable_toFun := Measurable.of_discrete
            measurable_invFun := Measurable.of_discrete }
        let U₀ : Fin q × (Fin k → Bool) → Bool := fun ω ↦ ω.2 ⟨m, by omega⟩
        let V₀ : Fin q × (Fin k → Bool) → (Fin m → Bool) :=
          fun ω r ↦ ω.2 ⟨r.1, by omega⟩
        have hcomp : (fun ω (r : Fin (m + 1)) ↦ ω.2 ⟨r.1, r.2.trans_le hm⟩) =
            e.symm ∘ fun ω ↦ (U₀ ω, V₀ ω) := by
          funext ω r
          refine Fin.lastCases ?_ ?_ r
          · simp [e, U₀]
          · intro j
            simp [e, V₀]
        have hleft := InformationTheory.condEntropyRVReal_comp_equiv_left e.symm
          (U := fun ω ↦ (U₀ ω, V₀ ω)) (V := Prod.fst) (P := P)
          Measurable.of_discrete.aemeasurable measurable_fst.aemeasurable
        rw [hcomp, hleft, InformationTheory.condEntropyRVReal_prod_left
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
          measurable_fst.aemeasurable]
        have hdrop := InformationTheory.condEntropyRVReal_prod_right_le
          (U := U₀) (V := V₀) (W := Prod.fst) (P := P)
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
          measurable_fst.aemeasurable
        have ih' := ih (by omega : m ≤ k)
        rw [Fin.sum_univ_castSucc]
        have hsum_eq : ∑ x : Fin m,
            InformationTheory.condEntropyRVReal
              (fun ω ↦ ω.2 ⟨x.castSucc.1, x.castSucc.2.trans_le hm⟩) Prod.fst P =
            ∑ r : Fin m,
              InformationTheory.condEntropyRVReal
                (fun ω ↦ ω.2 ⟨r.1, r.2.trans_le (by omega : m ≤ k)⟩) Prod.fst P := rfl
        have hlast_eq : InformationTheory.condEntropyRVReal
              (fun ω ↦ ω.2 ⟨(Fin.last m).1, (Fin.last m).2.trans_le hm⟩) Prod.fst P =
            InformationTheory.condEntropyRVReal U₀ Prod.fst P := rfl
        rw [hsum_eq, hlast_eq]
        linarith
    exact hsub k le_rfl
  have hS_W : InformationTheory.shannonEntropyRVReal Prod.snd P ≤
      InformationTheory.shannonEntropyRVReal Prod.fst P +
        InformationTheory.condEntropyRVReal Prod.snd Prod.fst P := by
    have h1 := InformationTheory.shannonEntropyRVReal_prod_eq_left
      (U := Prod.snd) (V := Prod.fst) (P := P) measurable_snd.aemeasurable
      measurable_fst.aemeasurable
    have h2 := InformationTheory.shannonEntropyRVReal_prod_eq_right
      (U := Prod.snd) (V := Prod.fst) (P := P) measurable_snd.aemeasurable
      measurable_fst.aemeasurable
    have h3 := InformationTheory.condEntropyRVReal_nonneg Prod.fst Prod.snd P
    linarith
  have hsum_single : ∑ s : Fin q, binaryEntropy (sharpPhaseProb q p α' s true) =
      (p : ℝ) + binaryEntropy α' := by
    have hterm : ∀ s : Fin q, binaryEntropy (sharpPhaseProb q p α' s true) =
        (if s.1 < p then (1 : ℝ) else 0) + (if s.1 = p then binaryEntropy α' else 0) := by
      intro s
      dsimp only [sharpPhaseProb]
      by_cases hlt : s.1 < p
      · have hne : s.1 ≠ p := Nat.ne_of_lt hlt
        simp [hlt, hne]
      · by_cases heq : s.1 = p
        · simp [heq]
        · simp [hlt, heq]
    simp_rw [hterm, Finset.sum_add_distrib]
    have hcard1 : (∑ s : Fin q, if s.1 < p then (1 : ℝ) else 0) = (p : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < p then (1 : ℝ) else 0) q,
        Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hflt : (Finset.range q).filter (· < p) = Finset.range p := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hflt, Finset.card_range]
    have hcard2 : (∑ s : Fin q, if s.1 = p then binaryEntropy α' else 0) = binaryEntropy α' := by
      let pFin : Fin q := ⟨p, hp⟩
      rw [Finset.sum_eq_single pFin]
      · simp [pFin]
      · intro s _ hne
        have hne' : s.1 ≠ p := fun h ↦ hne (Fin.ext h)
        simp [hne']
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rw [hcard1, hcard2]
  have hcond_div : InformationTheory.condEntropyRVReal Prod.snd Prod.fst P / Real.log 2 ≤
      (k : ℝ) * (((p : ℝ) + binaryEntropy α') / (q : ℝ)) := by
    have h1 := div_le_div_of_nonneg_right hcond_le log_two_pos.le
    rw [Finset.sum_div] at h1
    simp_rw [hcond_coord, hsum_single, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, inv_mul_eq_div] at h1
    exact h1
  have hmain_div : InformationTheory.shannonEntropyRVReal Prod.snd P / Real.log 2 ≤
      Real.log (q : ℝ) / Real.log 2 + (k : ℝ) * (((p : ℝ) + binaryEntropy α') / (q : ℝ)) := by
    have h1 := div_le_div_of_nonneg_right hS_W log_two_pos.le
    have h2 := div_le_div_of_nonneg_right hfst_ent log_two_pos.le
    rw [add_div] at h1
    linarith
  have hlhs : ∑ a : Fin k → Bool,
      negMulLog2 (cylProb (sharpChain q p α' h0 h1) (blockToWord a)) =
      InformationTheory.shannonEntropyRVReal Prod.snd P / Real.log 2 := by
    rw [InformationTheory.shannonEntropyRVReal_def, InformationTheory.shannonEntropyReal_def,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [negMulLog2_def, hsnd_sing a]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  rw [hlhs, one_div, inv_mul_eq_div, div_le_iff₀ hk_pos]
  calc InformationTheory.shannonEntropyRVReal Prod.snd P / Real.log 2
      ≤ Real.log (q : ℝ) / Real.log 2 + (k : ℝ) * (((p : ℝ) + binaryEntropy α') / (q : ℝ)) :=
        hmain_div
    _ = (Real.log (q : ℝ) / (Real.log 2 * (k : ℝ)) + ((p : ℝ) + binaryEntropy α') / (q : ℝ)) *
          (k : ℝ) := by
        have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
        have hlog2_ne : Real.log 2 ≠ 0 := log_two_pos.ne'
        field_simp

/-! ### 3. Main Sharpness Proposition and Combined Main Theorem -/

/-- Sharpness of the bounds in `Theorem~\ref{thm:main}` across `[0, 1 / 2]`
(`Proposition~\ref{prop:sharp}` and `Theorem~\ref{thm:main}`, item 2). -/
theorem prop_sharp {α ε : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (hε : 0 < ε) :
    ∃ x x' : ℕ → Bool,
      (lowerRauzyGamma x = α ∧ upperRauzyGamma x = α ∧
        lowerRauzyBeta x = α ∧ upperRauzyBeta x = α) ∧
      (lowerRauzyGamma x' = α ∧ upperRauzyGamma x' = α ∧
        lowerRauzyBeta x' = α ∧ upperRauzyBeta x' = α) ∧
      (lowerBlockEntropy x = upperBlockEntropy x ∧ upperBlockEntropy x ≤ 2 * α + ε) ∧
      (lowerBlockEntropy x' = binaryEntropy α ∧ upperBlockEntropy x' = binaryEntropy α) := by
  obtain ⟨x', hx'_gL, hx'_gU, hx'_bL, hx'_bU, hx'_hL, hx'_hU⟩ :=
    prop_sharp_upper_witness hα0 hα1
  by_cases hhalf : α = 1 / 2
  · refine ⟨x', x', ⟨hx'_gL, hx'_gU, hx'_bL, hx'_bU⟩, ⟨hx'_gL, hx'_gU, hx'_bL, hx'_bU⟩, ?_,
      ⟨hx'_hL, hx'_hU⟩⟩
    have hh1 : binaryEntropy α = 1 := by rw [hhalf, binaryEntropy_two_inv]
    refine ⟨hx'_hL.trans hx'_hU.symm, ?_⟩
    rw [hx'_hU, hh1, hhalf]
    linarith
  · have hα_lt : α < 1 / 2 := lt_of_le_of_ne hα1 hhalf
    obtain ⟨q, h1q_lt⟩ := exists_nat_one_div_lt hε
    let q' : ℕ := q + 1
    have _ : NeZero q' := ⟨Nat.succ_ne_zero q⟩
    have hq'_pos : (0 : ℝ) < (q' : ℝ) := Nat.cast_pos.2 (Nat.succ_pos q)
    have hq'_lt : (1 : ℝ) / (q' : ℝ) < ε := by simpa [q', Nat.cast_add, Nat.cast_one] using h1q_lt
    let p : ℕ := ⌊2 * (q' : ℝ) * α⌋₊
    have h2qα_nn : 0 ≤ 2 * (q' : ℝ) * α := by positivity
    have hp_le : (p : ℝ) ≤ 2 * (q' : ℝ) * α := Nat.floor_le h2qα_nn
    have hlt_p1 : 2 * (q' : ℝ) * α < (p : ℝ) + 1 := Nat.lt_floor_add_one (2 * (q' : ℝ) * α)
    have hp_lt_q : p < q' := by
      have hreal : (p : ℝ) < (q' : ℝ) := by nlinarith
      exact_mod_cast hreal
    let α' : ℝ := (q' : ℝ) * α - (p : ℝ) / 2
    have hα'_nn : 0 ≤ α' := by dsimp only [α']; linarith
    have hα'_half : α' ≤ 1 / 2 := by dsimp only [α']; linarith
    have hα'_one : α' ≤ 1 := hα'_half.trans (by norm_num)
    have hα_eq : ((p : ℝ) / 2 + α') / (q' : ℝ) = α := by
      dsimp only [α']
      field_simp [hq'_pos.ne']
      ring
    let M := sharpChain q' p α' hα'_nn hα'_one
    obtain ⟨x, hx⟩ := exists_generic_seq M
    have hgamma_len : ∀ ℓ : ℕ, lowerRauzyGammaLen ℓ x = α ∧ upperRauzyGammaLen ℓ x = α := by
      intro ℓ
      have h1 := (sharpChain_gamma_beta_eq q' p hp_lt_q α' hα'_nn hα'_half ℓ).1
      rw [hα_eq] at h1
      exact ⟨(hx.lowerRauzyGammaLen_eq ℓ).trans h1, (hx.upperRauzyGammaLen_eq ℓ).trans h1⟩
    have hbeta_len : ∀ ℓ : ℕ, lowerRauzyBetaLen ℓ x = α ∧ upperRauzyBetaLen ℓ x = α := by
      intro ℓ
      have h1 := (sharpChain_gamma_beta_eq q' p hp_lt_q α' hα'_nn hα'_half ℓ).2
      rw [hα_eq] at h1
      exact ⟨(hx.lowerRauzyBetaLen_eq ℓ).trans h1, (hx.upperRauzyBetaLen_eq ℓ).trans h1⟩
    have hh_eq : lowerBlockEntropy x = upperBlockEntropy x := by
      have ht_low : Tendsto (fun k ↦ lowerBlockEntropyLen (k + 1) x) atTop
          (nhds (lowerBlockEntropy x)) :=
        (tendsto_lowerBlockEntropyLen x).comp (tendsto_add_atTop_nat 1)
      have ht_up : Tendsto (fun k ↦ lowerBlockEntropyLen (k + 1) x) atTop
          (nhds (upperBlockEntropy x)) := by
        refine ((tendsto_upperBlockEntropyLen x).comp (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
        change upperBlockEntropyLen (k + 1) x = lowerBlockEntropyLen (k + 1) x
        rw [hx.upperBlockEntropyLen_eq (Nat.le_add_left 1 k),
          hx.lowerBlockEntropyLen_eq (Nat.le_add_left 1 k)]
      exact tendsto_nhds_unique ht_low ht_up
    have hh_le : upperBlockEntropy x ≤ 2 * α + ε := by
      have hbd : ∀ k : ℕ, upperBlockEntropyLen (k + 1) x ≤
          Real.log (q' : ℝ) / (Real.log 2 * ((k + 1 : ℕ) : ℝ)) +
            ((p : ℝ) + binaryEntropy α') / (q' : ℝ) := by
        intro k
        rw [hx.upperBlockEntropyLen_eq (Nat.le_add_left 1 k)]
        exact sharpChain_sum_negMulLog2_le q' p (k + 1) (Nat.le_add_left 1 k) hp_lt_q α'
          hα'_nn hα'_one
      have ht_lhs : Tendsto (fun k ↦ upperBlockEntropyLen (k + 1) x) atTop
          (nhds (upperBlockEntropy x)) :=
        (tendsto_upperBlockEntropyLen x).comp (tendsto_add_atTop_nat 1)
      have ht_div : Tendsto (fun k : ℕ ↦
          Real.log (q' : ℝ) / (Real.log 2 * ((k + 1 : ℕ) : ℝ))) atTop (nhds 0) := by
        have hden : Tendsto (fun k : ℕ ↦ Real.log 2 * ((k : ℝ) + 1)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop log_two_pos
        simpa [Nat.cast_add, Nat.cast_one] using tendsto_const_nhds.div_atTop hden
      have ht_rhs : Tendsto (fun k : ℕ ↦
          Real.log (q' : ℝ) / (Real.log 2 * ((k + 1 : ℕ) : ℝ)) +
            ((p : ℝ) + binaryEntropy α') / (q' : ℝ)) atTop
          (nhds (((p : ℝ) + binaryEntropy α') / (q' : ℝ))) := by
        simpa only [zero_add] using ht_div.add tendsto_const_nhds
      have hlim : upperBlockEntropy x ≤ ((p : ℝ) + binaryEntropy α') / (q' : ℝ) :=
        le_of_tendsto_of_tendsto' ht_lhs ht_rhs hbd
      have h2α_eq : (p : ℝ) / (q' : ℝ) + 2 * α' / (q' : ℝ) = 2 * α := by
        rw [← hα_eq]
        ring
      have hbin_le : binaryEntropy α' / (q' : ℝ) ≤ 1 / (q' : ℝ) :=
        div_le_div_of_nonneg_right (binaryEntropy_le_one α') hq'_pos.le
      have h1 : ((p : ℝ) + binaryEntropy α') / (q' : ℝ) =
          (p : ℝ) / (q' : ℝ) + binaryEntropy α' / (q' : ℝ) := add_div _ _ _
      have h2 : 0 ≤ 2 * α' / (q' : ℝ) := by positivity
      linarith
    refine ⟨x, x', ⟨?_, ?_, ?_, ?_⟩, ⟨hx'_gL, hx'_gU, hx'_bL, hx'_bU⟩, ⟨hh_eq, hh_le⟩,
      ⟨hx'_hL, hx'_hU⟩⟩
    · exact tendsto_nhds_unique (tendsto_lowerRauzyGammaLen x)
        ((tendsto_const_nhds (x := α)).congr fun ℓ ↦ (hgamma_len ℓ).1.symm)
    · exact tendsto_nhds_unique (tendsto_upperRauzyGammaLen x)
        ((tendsto_const_nhds (x := α)).congr fun ℓ ↦ (hgamma_len ℓ).2.symm)
    · exact tendsto_nhds_unique (tendsto_lowerRauzyBetaLen x)
        ((tendsto_const_nhds (x := α)).congr fun ℓ ↦ (hbeta_len ℓ).1.symm)
    · exact tendsto_nhds_unique (tendsto_upperRauzyBetaLen x)
        ((tendsto_const_nhds (x := α)).congr fun ℓ ↦ (hbeta_len ℓ).2.symm)

/-- Combined main theorem relating Rauzy complexity and non-aligned block entropy, including
sharpness (`Theorem~\ref{thm:main}`). -/
theorem thm_main :
    (∀ x : ℕ → Bool,
      (2 * lowerRauzyGamma x ≤ lowerBlockEntropy x ∧
        lowerBlockEntropy x ≤ binaryEntropy (lowerRauzyGamma x)) ∧
      (2 * upperRauzyGamma x ≤ upperBlockEntropy x ∧
        upperBlockEntropy x ≤ binaryEntropy (upperRauzyGamma x)) ∧
      (2 * lowerRauzyBeta x ≤ lowerBlockEntropy x ∧
        lowerBlockEntropy x ≤ binaryEntropy (lowerRauzyBeta x)) ∧
      (2 * upperRauzyBeta x ≤ upperBlockEntropy x ∧
        upperBlockEntropy x ≤ binaryEntropy (upperRauzyBeta x))) ∧
    (∀ {α ε : ℝ}, 0 ≤ α → α ≤ 1 / 2 → 0 < ε →
      ∃ x x' : ℕ → Bool,
        (lowerRauzyGamma x = α ∧ upperRauzyGamma x = α ∧
          lowerRauzyBeta x = α ∧ upperRauzyBeta x = α) ∧
        (lowerRauzyGamma x' = α ∧ upperRauzyGamma x' = α ∧
          lowerRauzyBeta x' = α ∧ upperRauzyBeta x' = α) ∧
        (lowerBlockEntropy x = upperBlockEntropy x ∧ upperBlockEntropy x ≤ 2 * α + ε) ∧
        (lowerBlockEntropy x' = binaryEntropy α ∧ upperBlockEntropy x' = binaryEntropy α)) :=
  ⟨thm_main_part1, fun h0 h1 hε ↦ prop_sharp h0 h1 hε⟩

end Sharpness

end Papers.arxiv_2406_18383
