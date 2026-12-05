module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghal Gupta, Rachel Yun Zhang, "List
   Decoding Bounds for Binary Codes with Noiseless Feedback", arXiv:2410.01951 (v1),
   https://arxiv.org/abs/2410.01951. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2410_01951.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Coin-Game Order Statistics, Code Equivalence, and the Spencer-Winkler Protocol

This module develops the order-statistic API (`coinAt`, `posc`) for coin-game boards, proves the
single-step `{0, 1}` increment bound and multi-step `t' - t` bound on sorted coin positions,
establishes the exact equivalence between `(ℓ, r)`-list decodability of binary feedback encoders
and Bob winning the `(ℓ, r; 2^k, n)` coin game, and defines the Spencer-Winkler (`SW`)
parity-splitting coin game and feedback code family.

## Main declarations

* `Papers.arxiv_2410_01951.coinAt`, `Papers.arxiv_2410_01951.posc`: sorted coin permutation and
  sorted coin positions.
* `Papers.arxiv_2410_01951.claim_posc`, `Papers.arxiv_2410_01951.clm_one_per_step`: single-step
  `{0, 1}` increment and multi-step `t' - t` bound on sorted coin positions.
* `Papers.arxiv_2410_01951.isListDecodableProtocol_topDecoder_iff_bobWinsCoinGame`,
  `Papers.arxiv_2410_01951.exists_decoder_isListDecodable_iff_bobWinsCoinGame`: exact equivalence
  between `(ℓ, r)`-list decodability of a feedback encoder and Bob winning the `(ℓ, r; 2^k, n)`
  coin game.
* `Papers.arxiv_2410_01951.swOddRankedCoins`, `Papers.arxiv_2410_01951.swStep`,
  `Papers.arxiv_2410_01951.swBobStrategy`, `Papers.arxiv_2410_01951.swEncoder`,
  `Papers.arxiv_2410_01951.swFeedbackCode`: the Spencer-Winkler parity-splitting coin game and
  associated feedback code.

## Source correspondence

* `coingame.tex:35-42` (coin-game reformulation of feedback codes) →
  `encoderToBobStrategy`, `exists_decoder_isListDecodable_iff_bobWinsCoinGame`,
  `isListDecodableProtocol_topDecoder_iff_bobWinsCoinGame`
* `coingame.tex:61-70` (`pos_t`, `c_t`, `posc_t` notation) → `coinAt`, `posc`
* `SW-3.7.tex:7-11` (Protocol `\customlabel{prot:SW}`) → `swOddRankedCoins`, `swStep`,
  `swBobStrategy`, `swEncoder`, `swFeedbackCode`
* `SW-3.7.tex:38-43` → `claim_posc`, `claim_posc_sub_mem`
* `SW-large.tex:85-87` → `clm_one_per_step`
-/

public section

namespace Papers.arxiv_2410_01951

open Finset

/-! ### Section 1: Order Statistics (`coinAt`, `posc`) and Increment Bounds -/

/-- Permutation `c_t` sorting the `K` coins in nondecreasing order of their board positions,
breaking ties stably by coin index. -/
def coinAt {K : ℕ} (pos : Fin K → ℕ) : Equiv.Perm (Fin K) :=
  Tuple.sort pos

/-- Position `posc_t(i)` of the `(i + 1)`-th smallest coin on board `pos`. -/
def posc {K : ℕ} (pos : Fin K → ℕ) (i : Fin K) : ℕ :=
  pos (coinAt pos i)

theorem coinAt_def {K : ℕ} (pos : Fin K → ℕ) : coinAt pos = Tuple.sort pos := by rfl

theorem posc_def {K : ℕ} (pos : Fin K → ℕ) (i : Fin K) : posc pos i = pos (coinAt pos i) := by rfl

theorem pos_coinAt {K : ℕ} (pos : Fin K → ℕ) (i : Fin K) : pos (coinAt pos i) = posc pos i := by
  rfl

theorem posc_monotone {K : ℕ} (pos : Fin K → ℕ) : Monotone (posc pos) :=
  Tuple.monotone_sort pos

@[simp]
theorem posc_initPos {K : ℕ} (i : Fin K) : posc (initPos K) i = 0 := by simp [posc]

theorem sum_posc {K : ℕ} (pos : Fin K → ℕ) : ∑ i : Fin K, posc pos i = ∑ x : Fin K, pos x :=
  Equiv.sum_comp (coinAt pos) pos

/-- Galois connection between `posc` and cumulative coin counts: `posc pos i ≤ v` holds if and only
if strictly more than `i` coins have position at most `v`. -/
theorem posc_le_iff_lt_card_filter {K : ℕ} (pos : Fin K → ℕ) (i : Fin K) (v : ℕ) :
    posc pos i ≤ v ↔ i.val < #{x : Fin K | pos x ≤ v} := by
  have hcard : #{j : Fin K | posc pos j ≤ v} = #{x : Fin K | pos x ≤ v} := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun ⟨j, hj⟩ ↦ ⟨coinAt pos j, ?_⟩,
      fun ⟨x, hx⟩ ↦ ⟨(coinAt pos).symm x, ?_⟩, fun ⟨j, _⟩ ↦ by simp, fun ⟨x, _⟩ ↦ by simp⟩
    · simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact hj
    · simp only [mem_filter, mem_univ, true_and] at hx ⊢
      simpa [posc] using hx
  have hlt :=
    (Tuple.lt_card_le_iff_apply_le_of_monotone (j := i) (a := v) (posc_monotone pos)).symm
  rwa [hcard] at hlt

/-- If a subset `T` of coins all have position at most `v` and `i < T.card`, then
`posc pos i ≤ v`. -/
theorem posc_le_of_subset_le {K : ℕ} {pos : Fin K → ℕ} {T : Finset (Fin K)} {v : ℕ}
    (hT : ∀ x ∈ T, pos x ≤ v) {i : Fin K} (hi : i.val < T.card) :
    posc pos i ≤ v := by
  rw [posc_le_iff_lt_card_filter]
  refine hi.trans_le (card_le_card fun x hx ↦ ?_)
  simp [hT x hx]

/-- Pointwise monotonicity of `posc`: if `pos₁ x ≤ pos₂ x` for every coin `x`, then
`posc pos₁ i ≤ posc pos₂ i`. -/
theorem posc_mono_pos {K : ℕ} {pos₁ pos₂ : Fin K → ℕ} (h : ∀ x, pos₁ x ≤ pos₂ x) (i : Fin K) :
    posc pos₁ i ≤ posc pos₂ i := by
  rw [posc_le_iff_lt_card_filter]
  have hi : i.val < #{x : Fin K | pos₂ x ≤ posc pos₂ i} :=
    (posc_le_iff_lt_card_filter pos₂ i (posc pos₂ i)).mp le_rfl
  refine hi.trans_le (card_le_card fun x hx ↦ ?_)
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact (h x).trans hx

/-- Pointwise shift of `posc`: adding a constant `c` to every coin shifts `posc` by `c`. -/
theorem posc_add_const {K : ℕ} (pos : Fin K → ℕ) (c : ℕ) (i : Fin K) :
    posc (fun x ↦ pos x + c) i = posc pos i + c := by
  apply le_antisymm
  · rw [posc_le_iff_lt_card_filter]
    have hi := (posc_le_iff_lt_card_filter pos i (posc pos i)).mp le_rfl
    refine hi.trans_le (card_le_card fun x hx ↦ ?_)
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    omega
  · have hge_c : c ≤ posc (fun x ↦ pos x + c) i := by
      rw [posc_def]
      exact Nat.le_add_left c _
    by_cases h0 : posc pos i = 0
    · omega
    · by_contra! hlt
      have hi := (posc_le_iff_lt_card_filter (fun x ↦ pos x + c) i
        (posc (fun x ↦ pos x + c) i)).mp le_rfl
      have hle : #{x : Fin K | pos x + c ≤ posc (fun x ↦ pos x + c) i} ≤
          #{x : Fin K | pos x ≤ posc pos i - 1} := by
        refine card_le_card fun x hx ↦ ?_
        simp only [mem_filter, mem_univ, true_and] at hx ⊢
        omega
      have hnot : ¬ (posc pos i ≤ posc pos i - 1) := by omega
      rw [posc_le_iff_lt_card_filter] at hnot
      omega

/-- Order-statistic characterization of `EveWinsAtEnd` when `ℓ < K`. -/
theorem eveWinsAtEnd_iff_posc_le {K ℓ n : ℕ} {r : ℝ} (hℓ : ℓ < K) (pos : Fin K → ℕ) :
    EveWinsAtEnd ℓ r n pos ↔ (posc pos ⟨ℓ, hℓ⟩ : ℝ) ≤ r * (n : ℝ) := by
  rw [eveWinsAtEnd_def]
  by_cases hr : r * (n : ℝ) < 0
  · have hempty : #{x : Fin K | (pos x : ℝ) ≤ r * (n : ℝ)} = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro x _
      linarith [Nat.cast_nonneg (α := ℝ) (pos x)]
    rw [hempty]
    exact ⟨by omega, fun h ↦ absurd h (by linarith [Nat.cast_nonneg (α := ℝ) (posc pos ⟨ℓ, hℓ⟩)])⟩
  · push Not at hr
    let v : ℕ := ⌊r * (n : ℝ)⌋₊
    have hle_iff : ∀ m : ℕ, (m : ℝ) ≤ r * (n : ℝ) ↔ m ≤ v :=
      fun m ↦ (Nat.le_floor_iff hr).symm
    have hfilt : #{x : Fin K | (pos x : ℝ) ≤ r * (n : ℝ)} = #{x : Fin K | pos x ≤ v} := by
      congr 1; ext x; simp [hle_iff]
    rw [hfilt, hle_iff, posc_le_iff_lt_card_filter]
    change ℓ + 1 ≤ _ ↔ ℓ < _
    omega

/-- Order-statistic characterization of `BobWinsAtEnd` when `ℓ < K`. -/
theorem bobWinsAtEnd_iff_lt_posc {K ℓ n : ℕ} {r : ℝ} (hℓ : ℓ < K) (pos : Fin K → ℕ) :
    BobWinsAtEnd ℓ r n pos ↔ r * (n : ℝ) < (posc pos ⟨ℓ, hℓ⟩ : ℝ) := by
  rw [← not_eveWinsAtEnd_iff, eveWinsAtEnd_iff_posc_le hℓ, not_le]

/-- Single-step order-statistic increment bound: in one round of any coin game, the `(i + 1)`-th
smallest coin position increases by either `0` or `1`. -/
theorem claim_posc {K : ℕ} (pos : Fin K → ℕ) (S : Finset (Fin K)) (choice : Bool) (i : Fin K) :
    posc pos i ≤ posc (stepPos pos S choice) i ∧
      posc (stepPos pos S choice) i ≤ posc pos i + 1 := by
  refine ⟨posc_mono_pos (le_stepPos pos S choice) i, ?_⟩
  calc
    posc (stepPos pos S choice) i ≤ posc (fun x ↦ pos x + 1) i :=
      posc_mono_pos (stepPos_le_succ pos S choice) i
    _ = posc pos i + 1 := posc_add_const pos 1 i

/-- Set-membership form of `claim_posc`: `posc_{t+1}(i) - posc_t(i) ∈ {0, 1}`. -/
theorem claim_posc_sub_mem {K : ℕ} (pos : Fin K → ℕ) (S : Finset (Fin K)) (choice : Bool)
    (i : Fin K) :
    ((posc (stepPos pos S choice) i : ℤ) - (posc pos i : ℤ)) ∈ ({0, 1} : Set ℤ) := by
  have ⟨h₁, h₂⟩ := claim_posc pos S choice i
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-- Multi-step order-statistic increment bound: between rounds `t` and `t'` (`t ≤ t'`), the
`(i + 1)`-th smallest coin position increases by at most `t' - t`. -/
theorem clm_one_per_step {K n : ℕ} (bob : BobStrategy K n) (choices : Fin n → Bool)
    {t t' : Fin (n + 1)} (htt' : t ≤ t') (i : Fin K) :
    posc (playCoinGame bob choices t') i ≤
      posc (playCoinGame bob choices t) i + (t'.val - t.val) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp htt')
  have hsub : t'.val - t.val = d := by omega
  rw [hsub]
  clear hsub
  induction d generalizing t' with
  | zero =>
    have : t' = t := Fin.ext (by omega)
    simp [this]
  | succ d ih =>
    let u : Fin n := ⟨t.val + d, by omega⟩
    have hu_succ : u.succ = t' := Fin.ext (by simp [u, hd]; omega)
    rw [← hu_succ, playCoinGame_castSucc_succ]
    have hstep := (claim_posc (playCoinGame bob choices u.castSucc)
      (bob u (fun s ↦ choices ⟨s.val, s.isLt.trans u.isLt⟩)) (choices u) i).2
    have hprev := ih (t' := u.castSucc) (Fin.le_def.mpr (by simp [u])) (by simp [u])
    omega

/-- Monotonicity of `posc` across rounds of a coin game. -/
theorem posc_playCoinGame_mono {K n : ℕ} (bob : BobStrategy K n) (choices : Fin n → Bool)
    {t t' : Fin (n + 1)} (htt' : t ≤ t') (i : Fin K) :
    posc (playCoinGame bob choices t) i ≤ posc (playCoinGame bob choices t') i := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_def.mp htt')
  induction d generalizing t' with
  | zero =>
    have : t' = t := Fin.ext (by omega)
    simp [this]
  | succ d ih =>
    let u : Fin n := ⟨t.val + d, by omega⟩
    have hu_succ : u.succ = t' := Fin.ext (by simp [u, hd]; omega)
    rw [← hu_succ, playCoinGame_castSucc_succ]
    have hstep := (claim_posc (playCoinGame bob choices u.castSucc)
      (bob u (fun s ↦ choices ⟨s.val, s.isLt.trans u.isLt⟩)) (choices u) i).1
    exact (ih (t' := u.castSucc) (Fin.le_def.mpr (by simp [u])) (by simp [u])).trans hstep

/-! ### Section 2: Exact Equivalence Between Feedback Codes and Coin Games -/

/-- Canonical bijection between `k`-bit messages `Fin k → Bool` and the `2^k` coins `Fin (2^k)`. -/
noncomputable def msgEquivCoins (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Coin-game partition strategy induced by a `k`-bit feedback encoder `E`: at round `t`, given
Eve's prior choices `choices`, Bob reconstructs the received bits `s ↦ !(choices s)` and places
into `S_t` those coins whose message sends `true`. When `choices t = true` (received `false`), `S_t`
moves up by `1`; when `choices t = false` (received `true`), `S_tᶜ` moves up by `1`. -/
noncomputable def encoderToBobStrategy {k : ℕ} (E : FeedbackEncoder k) :
    BobStrategy (2 ^ k) E.rounds :=
  fun t choices ↦ univ.filter fun c ↦
    E.encode ((msgEquivCoins k).symm c) t (fun s ↦ !(choices s)) = true

/-- After all `E.rounds` rounds, the coin-game position of coin `msgEquivCoins k x` under `choices`
equals `corruptionCount E x (fun t ↦ !(choices t))`. -/
theorem playCoinGame_encoderToBobStrategy_eq_corruptionCount {k : ℕ} (E : FeedbackEncoder k)
    (choices : Fin E.rounds → Bool) (x : Fin k → Bool) :
    playCoinGame (encoderToBobStrategy E) choices (Fin.last E.rounds) (msgEquivCoins k x) =
      corruptionCount E x (fun t ↦ !(choices t)) := by
  have hprefix : ∀ u : Fin (E.rounds + 1),
      playCoinGame (encoderToBobStrategy E) choices u (msgEquivCoins k x) =
        #{t : Fin E.rounds | t.val < u.val ∧
          E.encode x t (fun s ↦ !(choices ⟨s.val, s.isLt.trans t.isLt⟩)) ≠ !(choices t)} := by
    intro u
    induction u using Fin.induction with
    | zero => simp
    | succ u ih =>
      rw [playCoinGame_castSucc_succ]
      have hstep : stepPos (playCoinGame (encoderToBobStrategy E) choices u.castSucc)
          (encoderToBobStrategy E u (fun s ↦ choices ⟨s.val, s.isLt.trans u.isLt⟩))
          (choices u) (msgEquivCoins k x) =
          playCoinGame (encoderToBobStrategy E) choices u.castSucc (msgEquivCoins k x) +
            if E.encode x u (fun s ↦ !(choices ⟨s.val, s.isLt.trans u.isLt⟩)) ≠ !(choices u)
            then 1 else 0 := by
        cases choices u <;> simp [encoderToBobStrategy, Equiv.symm_apply_apply]
      rw [hstep, ih]
      have hsplit :
          (univ.filter fun t : Fin E.rounds ↦ t.val < u.succ.val ∧
            E.encode x t (fun s ↦ !(choices ⟨s.val, s.isLt.trans t.isLt⟩)) ≠ !(choices t)) =
          (univ.filter fun t : Fin E.rounds ↦ t.val < u.val ∧
            E.encode x t (fun s ↦ !(choices ⟨s.val, s.isLt.trans t.isLt⟩)) ≠ !(choices t)) ∪
          (if E.encode x u (fun s ↦ !(choices ⟨s.val, s.isLt.trans u.isLt⟩)) ≠ !(choices u)
            then {u} else ∅) := by
        ext t
        simp only [mem_filter, mem_univ, true_and, Fin.val_succ, mem_union]
        by_cases htu : t = u
        · subst htu
          split_ifs with hne <;> simp [hne]
        · have hne_val : t.val ≠ u.val := Fin.val_ne_of_ne htu
          split_ifs with hne <;> simp [htu] <;> omega
      have hdisj : Disjoint
          (univ.filter fun t : Fin E.rounds ↦ t.val < u.val ∧
            E.encode x t (fun s ↦ !(choices ⟨s.val, s.isLt.trans t.isLt⟩)) ≠ !(choices t))
          (if E.encode x u (fun s ↦ !(choices ⟨s.val, s.isLt.trans u.isLt⟩)) ≠ !(choices u)
            then {u} else ∅) := by
        split_ifs <;> simp
      rw [hsplit, card_union_of_disjoint hdisj]
      simp only [Fin.val_castSucc]
      split_ifs <;> simp
  rw [hprefix (Fin.last E.rounds), corruptionCount_def]
  congr 1
  ext t
  simp

/-- Canonical optimal `ℓ`-list decoder associated with a feedback encoder `E`: given received
transcript `y`, Bob outputs the `min ℓ (2^k)` messages of smallest corruption count. -/
noncomputable def topCoinsDecoder {k : ℕ} (ℓ : ℕ) (E : FeedbackEncoder k)
    (y : Fin E.rounds → Bool) : List (Fin k → Bool) :=
  let pos : Fin (2 ^ k) → ℕ := fun c ↦ corruptionCount E ((msgEquivCoins k).symm c) y
  (List.finRange (min ℓ (2 ^ k))).map fun i ↦
    (msgEquivCoins k).symm (coinAt pos ⟨i.val, i.isLt.trans_le (Nat.min_le_right ℓ (2 ^ k))⟩)

@[simp]
theorem length_topCoinsDecoder_le {k : ℕ} (ℓ : ℕ) (E : FeedbackEncoder k)
    (y : Fin E.rounds → Bool) :
    (topCoinsDecoder ℓ E y).length ≤ ℓ := by
  simp [topCoinsDecoder]

/-- Exact equivalence: a feedback encoder `E` equipped with `topCoinsDecoder ℓ E` is `(ℓ, r)`-list
decodable if and only if Bob wins the `(ℓ, r; 2^k, E.rounds)` coin game under
`encoderToBobStrategy E`. -/
theorem isListDecodableProtocol_topDecoder_iff_bobWinsCoinGame {k ℓ : ℕ} {r : ℝ}
    (E : FeedbackEncoder k) :
    IsListDecodableProtocol ℓ r ⟨E, topCoinsDecoder ℓ E⟩ ↔
      BobWinsCoinGame ℓ r (encoderToBobStrategy E) := by
  rw [isListDecodableProtocol_iff_corruptionCount, bobWinsCoinGame_def]
  simp only [length_topCoinsDecoder_le, implies_true, true_and, bobWinsAtEnd_def]
  constructor
  · intro h choices
    let y : Fin E.rounds → Bool := fun t ↦ !(choices t)
    let S_low := univ.filter fun c : Fin (2 ^ k) ↦
      (playCoinGame (encoderToBobStrategy E) choices (Fin.last E.rounds) c : ℝ) ≤
        r * (E.rounds : ℝ)
    have hsub : S_low.image (msgEquivCoins k).symm ⊆ (topCoinsDecoder ℓ E y).toFinset := by
      intro x hx
      rw [mem_image] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      rw [mem_filter] at hc
      have hcorr : (corruptionCount E ((msgEquivCoins k).symm c) y : ℝ) ≤ r * (E.rounds : ℝ) := by
        have heq := playCoinGame_encoderToBobStrategy_eq_corruptionCount E choices
          ((msgEquivCoins k).symm c)
        rw [Equiv.apply_symm_apply] at heq
        simpa [y, ← heq] using hc.2
      exact List.mem_toFinset.mpr (h ((msgEquivCoins k).symm c) y hcorr)
    calc
      S_low.card = (S_low.image (msgEquivCoins k).symm).card :=
        (card_image_of_injective _ (msgEquivCoins k).symm.injective).symm
      _ ≤ (topCoinsDecoder ℓ E y).toFinset.card := card_le_card hsub
      _ ≤ (topCoinsDecoder ℓ E y).length := List.toFinset_card_le _
      _ ≤ ℓ := length_topCoinsDecoder_le ℓ E y
  · intro h x y hcorr
    let choices : Fin E.rounds → Bool := fun t ↦ !(y t)
    have hnot : (fun t ↦ !(choices t)) = y := by funext t; simp [choices]
    have hwin := h choices
    let pos : Fin (2 ^ k) → ℕ := fun c ↦ corruptionCount E ((msgEquivCoins k).symm c) y
    have hpos_eq : playCoinGame (encoderToBobStrategy E) choices (Fin.last E.rounds) = pos := by
      funext c
      have heq := playCoinGame_encoderToBobStrategy_eq_corruptionCount E choices
        ((msgEquivCoins k).symm c)
      simpa [pos, hnot] using heq
    rw [hpos_eq] at hwin
    let idx : Fin (2 ^ k) := (coinAt pos).symm (msgEquivCoins k x)
    have hidx_lt : idx.val < ℓ := by
      by_contra! hge
      have hle_posc : posc pos ⟨ℓ, idx.isLt.trans_le' hge⟩ ≤ pos (msgEquivCoins k x) := by
        have hmono := posc_monotone pos (a := ⟨ℓ, idx.isLt.trans_le' hge⟩) (b := idx) hge
        simpa [posc, idx] using hmono
      have hcard_gt : ℓ < #{c : Fin (2 ^ k) | (pos c : ℝ) ≤ r * (E.rounds : ℝ)} := by
        have hlt_nat := (posc_le_iff_lt_card_filter pos ⟨ℓ, idx.isLt.trans_le' hge⟩
          (pos (msgEquivCoins k x))).mp hle_posc
        refine hlt_nat.trans_le (card_le_card fun c hc ↦ ?_)
        simp only [mem_filter, mem_univ, true_and] at hc ⊢
        have hx_pos : (pos (msgEquivCoins k x) : ℝ) ≤ r * (E.rounds : ℝ) := by
          simpa [pos] using hcorr
        exact (Nat.cast_le.mpr hc).trans hx_pos
      omega
    unfold topCoinsDecoder
    rw [List.mem_map]
    refine ⟨⟨idx.val, lt_min hidx_lt idx.isLt⟩, List.mem_finRange _, ?_⟩
    change (msgEquivCoins k).symm (coinAt pos idx) = x
    simp [idx]

/-- A feedback encoder `E` admits *some* `(ℓ, r)`-list decoder if and only if Bob wins the
`(ℓ, r; 2^k, E.rounds)` coin game under `encoderToBobStrategy E`. -/
theorem exists_decoder_isListDecodable_iff_bobWinsCoinGame {k ℓ : ℕ} {r : ℝ}
    (E : FeedbackEncoder k) :
    (∃ decode, IsListDecodableProtocol ℓ r ⟨E, decode⟩) ↔
      BobWinsCoinGame ℓ r (encoderToBobStrategy E) := by
  constructor
  · rintro ⟨decode, hdec⟩
    rw [isListDecodableProtocol_iff_corruptionCount] at hdec
    rw [bobWinsCoinGame_def]
    intro choices
    rw [bobWinsAtEnd_def]
    let y : Fin E.rounds → Bool := fun t ↦ !(choices t)
    let S_low := univ.filter fun c : Fin (2 ^ k) ↦
      (playCoinGame (encoderToBobStrategy E) choices (Fin.last E.rounds) c : ℝ) ≤
        r * (E.rounds : ℝ)
    have hsub : S_low.image (msgEquivCoins k).symm ⊆ (decode y).toFinset := by
      intro x hx
      rw [mem_image] at hx
      obtain ⟨c, hc, rfl⟩ := hx
      rw [mem_filter] at hc
      have hcorr : (corruptionCount E ((msgEquivCoins k).symm c) y : ℝ) ≤ r * (E.rounds : ℝ) := by
        have heq := playCoinGame_encoderToBobStrategy_eq_corruptionCount E choices
          ((msgEquivCoins k).symm c)
        rw [Equiv.apply_symm_apply] at heq
        simpa [y, ← heq] using hc.2
      exact List.mem_toFinset.mpr (hdec.2 ((msgEquivCoins k).symm c) y hcorr)
    calc
      S_low.card = (S_low.image (msgEquivCoins k).symm).card :=
        (card_image_of_injective _ (msgEquivCoins k).symm.injective).symm
      _ ≤ (decode y).toFinset.card := card_le_card hsub
      _ ≤ (decode y).length := List.toFinset_card_le _
      _ ≤ ℓ := hdec.1 y
  · intro hwin
    exact ⟨topCoinsDecoder ℓ E,
      (isListDecodableProtocol_topDecoder_iff_bobWinsCoinGame E).mpr hwin⟩

/-! ### Section 3: The Spencer-Winkler (`SW`) Coin Game and Feedback Code -/

/-- Set of 1-indexed odd-ranked coins (`1, 3, 5, ...`, corresponding to 0-indexed `Even j.val`)
under `coinAt pos`. -/
def swOddRankedCoins {K : ℕ} (pos : Fin K → ℕ) : Finset (Fin K) :=
  univ.filter fun x ↦ Even ((coinAt pos).symm x).val

@[simp]
theorem mem_swOddRankedCoins {K : ℕ} (pos : Fin K → ℕ) (x : Fin K) :
    x ∈ swOddRankedCoins pos ↔ Even ((coinAt pos).symm x).val := by
  simp [swOddRankedCoins]

theorem coinAt_mem_swOddRankedCoins {K : ℕ} (pos : Fin K → ℕ) (j : Fin K) :
    coinAt pos j ∈ swOddRankedCoins pos ↔ Even j.val := by
  simp

/-- Single round of the Spencer-Winkler coin game: when `moveOdd = true`, the 1-indexed odd-ranked
coins (`1, 3, 5, ...`) move up by `1`; when `moveOdd = false`, the 1-indexed even-ranked coins
(`2, 4, 6, ...`) move up by `1`. -/
def swStep {K : ℕ} (pos : Fin K → ℕ) (moveOdd : Bool) : Fin K → ℕ :=
  stepPos pos (swOddRankedCoins pos) moveOdd

theorem swStep_def {K : ℕ} (pos : Fin K → ℕ) (moveOdd : Bool) :
    swStep pos moveOdd = stepPos pos (swOddRankedCoins pos) moveOdd := by rfl

@[simp]
theorem swStep_coinAt_true {K : ℕ} (pos : Fin K → ℕ) (j : Fin K) :
    swStep pos true (coinAt pos j) = posc pos j + if Even j.val then 1 else 0 := by
  simp [swStep, posc]

@[simp]
theorem swStep_coinAt_false {K : ℕ} (pos : Fin K → ℕ) (j : Fin K) :
    swStep pos false (coinAt pos j) = posc pos j + if ¬ Even j.val then 1 else 0 := by
  simp [swStep, posc]

/-- Trajectory of `t` rounds of the Spencer-Winkler coin game on `K` coins under an infinite or
finite move schedule `moveOdd : ℕ → Bool`. -/
def swTrajectory (K : ℕ) (moveOdd : ℕ → Bool) : ℕ → Fin K → ℕ
  | 0 => initPos K
  | t + 1 => swStep (swTrajectory K moveOdd t) (moveOdd t)

@[simp]
theorem swTrajectory_zero (K : ℕ) (moveOdd : ℕ → Bool) :
    swTrajectory K moveOdd 0 = initPos K := by rfl

@[simp]
theorem swTrajectory_succ (K : ℕ) (moveOdd : ℕ → Bool) (t : ℕ) :
    swTrajectory K moveOdd (t + 1) = swStep (swTrajectory K moveOdd t) (moveOdd t) := by rfl

/-- Bob's Spencer-Winkler partition strategy in an `n`-round coin game on `K` coins. -/
def swBobStrategy (K n : ℕ) : BobStrategy K n :=
  fun t choices ↦
    swOddRankedCoins (swTrajectory K (fun s ↦ if hs : s < t.val then choices ⟨s, hs⟩ else false)
      t.val)

/-- `playCoinGame` under `swBobStrategy K n` coincides round-by-round with `swTrajectory`. -/
theorem playCoinGame_swBobStrategy (K n : ℕ) (choices : Fin n → Bool) (u : Fin (n + 1)) :
    playCoinGame (swBobStrategy K n) choices u =
      swTrajectory K (fun s ↦ if hs : s < n then choices ⟨s, hs⟩ else false) u.val := by
  have htraj_congr : ∀ (m : ℕ) (f g : ℕ → Bool), (∀ s < m, f s = g s) →
      swTrajectory K f m = swTrajectory K g m := by
    intro m f g hfg
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [swTrajectory_succ, swTrajectory_succ, ih (fun s hs ↦ hfg s (by omega)),
        hfg m (Nat.lt_succ_self m)]
  induction u using Fin.induction with
  | zero => simp
  | succ u ih =>
    simp only [Fin.val_castSucc] at ih
    rw [playCoinGame_castSucc_succ, Fin.val_succ, swTrajectory_succ, ih]
    unfold swBobStrategy swStep
    have heq := htraj_congr u.val
      (fun s ↦ if hs : s < u.val then choices ⟨s, hs.trans u.isLt⟩ else false)
      (fun s ↦ if hs : s < n then choices ⟨s, hs⟩ else false)
      (fun s hs ↦ by simp [hs, hs.trans u.isLt])
    rw [heq]
    simp [u.isLt]

/-- Spencer-Winkler feedback encoder on `k`-bit messages over `n` rounds: Alice and Bob maintain the
coin-game board on `2^k` coins from the noiseless feedback bits and Alice transmits `true` iff her
coin lies in `swOddRankedCoins`. -/
@[expose] noncomputable def swEncoder (k n : ℕ) : FeedbackEncoder k where
  rounds := n
  encode := fun x t received ↦
    let pos := swTrajectory (2 ^ k)
      (fun s ↦ if hs : s < t.val then !(received ⟨s, hs⟩) else false) t.val
    decide (msgEquivCoins k x ∈ swOddRankedCoins pos)

@[simp]
theorem swEncoder_rounds (k n : ℕ) : (swEncoder k n).rounds = n := by rfl

@[simp]
theorem encoderToBobStrategy_swEncoder (k n : ℕ) :
    encoderToBobStrategy (swEncoder k n) = swBobStrategy (2 ^ k) n := by
  funext t choices
  ext c
  simp [encoderToBobStrategy, swEncoder, swBobStrategy]

/-- Spencer-Winkler `ℓ`-list feedback code family with blocklength schedule `n : ℕ → ℕ`, using
`swEncoder k (n k)` and the optimal `topCoinsDecoder ℓ`. -/
@[expose] noncomputable def swFeedbackCode (ℓ : ℕ) (n : ℕ → ℕ) : FeedbackCode where
  protocol := fun k ↦ ⟨swEncoder k (n k), topCoinsDecoder ℓ (swEncoder k (n k))⟩

@[simp]
theorem swFeedbackCode_rounds (ℓ : ℕ) (n : ℕ → ℕ) (k : ℕ) :
    ((swFeedbackCode ℓ n).protocol k).rounds = n k := by rfl

/-- `(ℓ, r)`-list decodability of `swFeedbackCode ℓ n` at message length `k` is equivalent to Bob
winning the `(ℓ, r; 2^k, n k)` Spencer-Winkler coin game. -/
theorem isListDecodableProtocol_swFeedbackCode_iff (ℓ : ℕ) (r : ℝ) (n : ℕ → ℕ) (k : ℕ) :
    IsListDecodableProtocol ℓ r ((swFeedbackCode ℓ n).protocol k) ↔
      BobWinsCoinGame ℓ r (swBobStrategy (2 ^ k) (n k)) := by
  rw [swFeedbackCode, isListDecodableProtocol_topDecoder_iff_bobWinsCoinGame,
    encoderToBobStrategy_swEncoder]
  rfl

end Papers.arxiv_2410_01951
