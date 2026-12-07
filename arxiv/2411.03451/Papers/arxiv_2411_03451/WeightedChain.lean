module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami,
   "Redundancy Is All You Need (for CSP Sparsification)", arXiv:2411.03451 (v2),
   https://arxiv.org/abs/2411.03451. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2411_03451.CodeSparsifier
public import Papers.arxiv_2411_03451.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chain-Length Lower Bound and Bounded-Ratio Weighted Sparsification (§5.1 & §5.3)

Formalization of the chain-code example (`example:chain` / Example 5.8), the chain-length lower
bound (`lem:wspr-cl-lb` / Lemma 5.9), and the bounded-ratio weighted code sparsification lemma
(`lem:rep-wspr` / Lemma 5.15) from §5.1 and §5.3 of `arXiv:2411.03451v2` (*Redundancy Is All You
Need (for CSP Sparsification)* by Joshua Brakensiek and Venkatesan Guruswami), proved under standard
Lean axioms.

## Main declarations

- `chainExampleCode`, `example_chain_code`, `example_chain_code_half_counterexample` (§5.1,
  `example:chain` / Example 5.8): chain code of length `m` with `CL(C) = m`, `NRD(C) = 1`, exact
  `wSPRFixed(C, i ↦ 2^(i+1), ε) = m` for `0 < ε < 1 / 3`, and a counterexample at `m = 3`,
  `ε = 9 / 20 < 1 / 2` admitting a 2-sparse `(w, ε)`-sparsifier.
- `clCode_le_wsprCode` (§5.1, `lem:wspr-cl-lb` / Lemma 5.9): `CL(C) ≤ wSPR(C, ε)` for all `C` and
  `ε ∈ (0, 1)`.
- `isWeightedCodeSparsifier_zero_outside`: zeroing weights outside `codeSupp C` preserves weighted
  `(w₀, ε)`-sparsifiers without increasing support size.
- `exists_wspr_zero_outside_of_ratio`, `wsprCodeFixed_le_of_bounded_ratio` (§5.3, `lem:rep-wspr` /
  Lemma 5.15): bounded-ratio weighted sparsification
  `wSPRFixed(C, w₀, ε) ≤ 125_000_000 * NRD(C) * log_2^7(4m) / ε^2` when `max w₀ / min w₀ ≤ m^3`.
-/

public section

namespace Papers.arxiv_2411_03451

open Finset
open scoped BigOperators

private lemma two_le_logb_four_mul_of_pos {m : ℕ} (hm : 1 ≤ m) :
    (2 : ℝ) ≤ Real.logb 2 (4 * (m : ℝ)) := by
  have hm_r : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have h4 : (2 : ℝ) = Real.logb 2 4 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; simp
  conv_lhs => rw [h4]
  exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) (by linarith)

/-! ### Section 1: Example Chain Code and Chain-Length Lower Bound (§5.1) -/

section ChainExampleAndLowerBound

/-- Prefix chain code `{1^k 0^{m-k} : 1 ≤ k ≤ m} ⊆ {0, 1}^m` (`example:chain` / Example 5.8,
§5.1). -/
def chainExampleCode (m : ℕ) : Finset (Fin m → Bool) :=
  Finset.univ.image fun k : Fin m ↦ fun j : Fin m ↦ decide (j.1 ≤ k.1)

@[simp] theorem mem_chainExampleCode {m : ℕ} {c : Fin m → Bool} :
    c ∈ chainExampleCode m ↔ ∃ k : Fin m, (fun j : Fin m ↦ decide (j.1 ≤ k.1)) = c := by
  simp [chainExampleCode]

private lemma chainExampleCode_clCode {m : ℕ} : clCode (chainExampleCode m) = m := by
  refine le_antisymm (by simpa using clCode_le_card (chainExampleCode m)) ?_
  let a : Fin m → Fin m := fun i ↦ ⟨m - 1 - i.1, by omega⟩
  let c : Fin m → Fin m → Bool := fun i j ↦ decide (j.1 ≤ (a i).1)
  have ha : Function.Injective a := fun i₁ i₂ h ↦ Fin.ext (by
    have hv := congr_arg Fin.val h; dsimp [a] at hv; omega)
  have hcC : ∀ i, c i ∈ chainExampleCode m := fun i ↦ mem_chainExampleCode.mpr ⟨a i, rfl⟩
  have hdiag : ∀ i, c i (a i) = true := fun i ↦ decide_eq_true (Nat.le_refl _)
  have htri : ∀ i j : Fin m, i < j → c j (a i) = false := fun i j hij ↦ by
    have hij_lt : i.1 < j.1 := hij
    exact decide_eq_false (by dsimp [a]; omega)
  exact (IsCodeChain.mk' ha hcC hdiag htri).le_clCode

private lemma chainExampleCode_nrdCode {m : ℕ} (hm : 1 ≤ m) :
    nrdCode (chainExampleCode m) = 1 := by
  refine le_antisymm (nrdCode_le_iff.mpr fun I hnr ↦ ?_)
    (le_nrdCode_iff.mpr ⟨{⟨0, hm⟩}, ?_, by simp⟩)
  · by_contra hgt
    have h1lt : 1 < #I := by omega
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp h1lt
    have horder : i₁.1 < i₂.1 ∨ i₂.1 < i₁.1 := by
      rcases lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with h | h <;>
        [exact Or.inl h; exact Or.inr h]
    rcases horder with hlt | hlt
    · obtain ⟨c, hc, hci⟩ := hnr i₂ hi₂
      obtain ⟨k, rfl⟩ := mem_chainExampleCode.mp hc
      have h2 := decide_eq_true_iff.mp ((hci i₂ hi₂).mpr rfl)
      have h1 : decide (i₁.1 ≤ k.1) = true := decide_eq_true (hlt.le.trans h2)
      exact hne ((hci i₁ hi₁).mp h1)
    · obtain ⟨c, hc, hci⟩ := hnr i₁ hi₁
      obtain ⟨k, rfl⟩ := mem_chainExampleCode.mp hc
      have h1 := decide_eq_true_iff.mp ((hci i₁ hi₁).mpr rfl)
      have h2 : decide (i₂.1 ≤ k.1) = true := decide_eq_true (hlt.le.trans h1)
      exact hne.symm ((hci i₂ hi₂).mp h2)
  · intro i hi
    rw [mem_singleton] at hi; subst hi
    refine ⟨fun j ↦ decide (j.1 ≤ 0), mem_chainExampleCode.mpr ⟨⟨0, hm⟩, rfl⟩, fun j hj ↦ ?_⟩
    rw [mem_singleton.mp hj]; simp

/-- Prefix chain code example (`example:chain` / Example 5.8, §5.1):
`C = {1^k 0^{m-k} : 1 ≤ k ≤ m}` has `CL(C) = m`, `NRD(C) = 1`, and for `w₀(i) = 2^(i+1)` and
`0 < ε < 1 / 3` satisfies `wSPRFixed(C, w₀, ε) = m` (so `wSPR(C, ε) = m`). -/
theorem example_chain_code {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 3) :
    clCode (chainExampleCode m) = m ∧ nrdCode (chainExampleCode m) = 1 ∧
      wsprCodeFixed (chainExampleCode m) (fun i : Fin m ↦ (2 : ℝ) ^ (i.1 + 1)) ε = m := by
  refine ⟨chainExampleCode_clCode, chainExampleCode_nrdCode hm, le_antisymm ?_ ?_⟩
  · simpa using wsprCodeFixed_le_card (chainExampleCode m)
      (fun i : Fin m ↦ (2 : ℝ) ^ (i.1 + 1)) ε
  · let w₀ : Fin m → ℝ := fun i ↦ (2 : ℝ) ^ (i.1 + 1)
    obtain ⟨w, hw, hcard⟩ := exists_isWeightedCodeSparsifier_eq_wsprCodeFixed (chainExampleCode m)
      (w₀ := w₀) (fun i ↦ by positivity) hε0.le
    rw [← hcard]
    have hinner_w₀ : ∀ k : Fin m,
        codeInner w₀ (fun j : Fin m ↦ decide (j.1 ≤ k.1)) = (2 : ℝ) ^ (k.1 + 2) - 2 := fun k ↦ by
      rw [codeInner_def]
      have hfilt : (∑ j : Fin m, if decide (j.1 ≤ k.1) then w₀ j else 0) =
          ∑ r ∈ Finset.range (k.1 + 1), (2 : ℝ) ^ (r + 1) := by
        rw [← Finset.sum_filter]
        refine sum_bij' (fun j _ ↦ j.1) (fun r hr ↦ ⟨r, by
            have := mem_range.mp hr; omega⟩) ?_ ?_ ?_ ?_ ?_
        · intro j hj
          have hj_le : j.1 ≤ k.1 := decide_eq_true_iff.mp (mem_filter.mp hj).2
          exact mem_range.mpr (by omega)
        · intro r hr
          have hr_lt : r < k.1 + 1 := mem_range.mp hr
          exact mem_filter.mpr ⟨Finset.mem_univ _, decide_eq_true (by dsimp; omega)⟩
        · intro j _; rfl
        · intro r _; rfl
        · intro j _; rfl
      rw [hfilt]
      induction k.1 with
      | zero => norm_num
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ]; ring
    have hall_nz : ∀ i : Fin m, w i ≠ 0 := fun i hwi0 ↦ by
      by_cases hi0 : i.1 = 0
      · let c0 : Fin m → Bool := fun j ↦ decide (j.1 ≤ 0)
        have hc0 : c0 ∈ chainExampleCode m := mem_chainExampleCode.mpr ⟨⟨0, hm⟩, rfl⟩
        have hw_c0 : codeInner w c0 = 0 := by
          rw [codeInner_def, Finset.sum_eq_zero]; intro j _
          by_cases hj0 : j.1 = 0
          · have hjeq : j = i := Fin.ext (hj0.trans hi0.symm)
            simp [c0, hjeq, hwi0]
          · have hfalse : c0 j = false := by
              simp only [c0, decide_eq_false_iff_not]; omega
            simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        have hw0_c0 := hinner_w₀ ⟨0, hm⟩
        have hlo := (hw.2 c0 hc0).1
        change (1 - ε) * codeInner w₀ (fun j ↦ decide (j.1 ≤ (⟨0, hm⟩ : Fin m).1)) ≤
          codeInner w c0 at hlo
        rw [hw0_c0, hw_c0] at hlo
        norm_num at hlo; linarith
      · have hip : i.1 - 1 < m := by omega
        let k0 : Fin m := ⟨i.1 - 1, hip⟩
        let ck : Fin m → Bool := fun j ↦ decide (j.1 ≤ k0.1)
        let ci : Fin m → Bool := fun j ↦ decide (j.1 ≤ i.1)
        have hck : ck ∈ chainExampleCode m := mem_chainExampleCode.mpr ⟨k0, rfl⟩
        have hci : ci ∈ chainExampleCode m := mem_chainExampleCode.mpr ⟨i, rfl⟩
        have hinner_eq : codeInner w ci = codeInner w ck := by
          rw [codeInner_def, codeInner_def]; refine sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j = i
          · subst hj
            have h1 : ci j = true := by simp only [ci, decide_eq_true_eq]; exact le_rfl
            have h2 : ck j = false := by
              simp only [ck, decide_eq_false_iff_not, k0]; omega
            simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, hwi0]
          · have hjne : j.1 ≠ i.1 := fun h ↦ hj (Fin.ext h)
            by_cases hle : j.1 ≤ k0.1
            · have h1 : ci j = true := by
                simp only [ci, decide_eq_true_eq]; dsimp [k0] at hle; omega
              have h2 : ck j = true := by simp only [ck, decide_eq_true_eq]; exact hle
              simp only [h1, h2, ↓reduceIte]
            · have h1 : ci j = false := by
                simp only [ci, decide_eq_false_iff_not]; dsimp [k0] at hle; omega
              have h2 : ck j = false := by simp only [ck, decide_eq_false_iff_not]; exact hle
              simp only [h1, h2, ↓reduceIte, Bool.false_eq_true]
        have hlo := (hw.2 ci hci).1
        have hhi := (hw.2 ck hck).2
        have hw0_ci := hinner_w₀ i
        have hw0_ck := hinner_w₀ k0
        have hk_eq : k0.1 + 2 = i.1 + 1 := by dsimp [k0]; omega
        rw [hw0_ci] at hlo; rw [hw0_ck, hk_eq] at hhi
        have hpow : (2 : ℝ) ^ (i.1 + 2) = 2 * (2 : ℝ) ^ (i.1 + 1) := by rw [pow_succ']
        have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (i.1 + 1) := one_le_pow₀ (by norm_num)
        nlinarith
    simp [weightSuppCard_def, filter_true_of_mem fun i _ ↦ hall_nz i]

/-- Counterexample to the `ε < 1 / 2` step for `w₀(i) = 2^i` in `example:chain` / Example 5.8 (§5.1,
`arxiv-v2.tex` line 1238): for `m = 3` and `ε = 9 / 20 < 1 / 2`, the weight function `![2, 6, 0]`
is a `(w₀, ε)`-sparsifier of support size `2 < 3`. -/
theorem example_chain_code_half_counterexample :
    (9 / 20 : ℝ) < 1 / 2 ∧
      wsprCodeFixed (chainExampleCode 3) (fun i : Fin 3 ↦ (2 : ℝ) ^ (i.1 + 1)) (9 / 20) ≤ 2 := by
  refine ⟨by norm_num, ?_⟩
  let w : Fin 3 → ℝ := ![2, 6, 0]
  have hw : IsWeightedCodeSparsifier (chainExampleCode 3)
      (fun i : Fin 3 ↦ (2 : ℝ) ^ (i.1 + 1)) (9 / 20) w := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [w], fun c hc ↦ ?_⟩
    obtain ⟨k, rfl⟩ := mem_chainExampleCode.mp hc
    fin_cases k <;> simp [codeInner_def, Fin.sum_univ_three, w] <;> norm_num
  have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ w i ≠ 0) = {0, 1} := by
    ext i; fin_cases i <;> simp [w]
  have hsupp : weightSuppCard w = 2 := by simp [weightSuppCard_def, hfilt]
  exact hsupp ▸ wsprCodeFixed_le_of_isWeightedCodeSparsifier hw

private lemma geom_sum_le_inv_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    ∑ k ∈ Finset.range n, r ^ k ≤ 1 / (1 - r) := by
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  have hid : (1 - r) * ∑ k ∈ Finset.range n, r ^ k = 1 - r ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [le_div_iff₀ hpos, mul_comm, hid]
  have : 0 ≤ r ^ n := pow_nonneg hr0 n
  linarith

/-- Weighted code sparsity is bounded below by chain length (`lem:wspr-cl-lb` / Lemma 5.9, §5.1):
for every Boolean code `C : Finset (ι → Bool)` and `ε ∈ (0, 1)`, `CL(C) ≤ wSPR(C, ε)`. -/
theorem clCode_le_wsprCode {ι : Type*} [Fintype ι] (C : Finset (ι → Bool))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) : clCode C ≤ wsprCode C ε := by
  classical
  rcases Nat.eq_zero_or_pos (clCode C) with h0 | hpos
  · rw [h0]; exact Nat.zero_le _
  · let ℓ := clCode C
    obtain ⟨a, c, hch⟩ :=
      (exists_isCodeChain_clCode C :
        ∃ a : Fin ℓ → ι, ∃ c : Fin ℓ → ι → Bool, IsCodeChain C ℓ a c)
    let lam : ℝ := 4 / (1 - ε)
    have hlam_gt4 : 4 < lam := by
      dsimp only [lam]
      have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
      have h1ε_lt1 : 1 - ε < 1 := by linarith
      exact (lt_div_iff₀ h1ε_pos).mpr (by linarith)
    have hlam_pos : 0 < lam := by linarith
    let w₀ : ι → ℝ := fun x ↦
      if h : ∃ i : Fin ℓ, a i = x then lam ^ (ℓ - h.choose.1) else 1 / (Fintype.card ι : ℝ)
    have hm_pos : 0 < Fintype.card ι := lt_of_lt_of_le hpos (clCode_le_card C)
    have hw₀_pos : ∀ x, 0 < w₀ x := fun x ↦ by
      dsimp only [w₀]; split_ifs
      · positivity
      · have : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hm_pos; positivity
    have hw₀_a : ∀ j : Fin ℓ, w₀ (a j) = lam ^ (ℓ - j.1) := fun j ↦ by
      have hex : ∃ i : Fin ℓ, a i = a j := ⟨j, rfl⟩
      simp only [w₀, hex, ↓reduceDIte]
      rw [hch.1 hex.choose_spec]
    have hinner_lb : ∀ i : Fin ℓ, lam ^ (ℓ - i.1) ≤ codeInner w₀ (c i) := fun i ↦ by
      rw [codeInner_def]
      calc lam ^ (ℓ - i.1) = if c i (a i) = true then w₀ (a i) else 0 := by
            simp [hw₀_a i, hch.2.2.2.1 i]
        _ ≤ ∑ x : ι, if c i x = true then w₀ x else 0 :=
            Finset.single_le_sum (f := fun x ↦ if c i x = true then w₀ x else 0)
              (fun x _ ↦ by split_ifs <;> [exact (hw₀_pos x).le; exact le_rfl]) (mem_univ (a i))
    have hinner_ub : ∀ i : Fin ℓ, codeInner w₀ (c i) ≤
        lam ^ (ℓ - i.1) / (1 - lam⁻¹) := fun i ↦ by
      rw [codeInner_def]
      let R : Finset ι := Finset.univ.image a
      have hsplit : ∑ x : ι, (if c i x then w₀ x else 0) =
          (∑ x ∈ R, if c i x then w₀ x else 0) +
            (∑ x ∈ Rᶜ, if c i x then w₀ x else 0) :=
        (Finset.sum_add_sum_compl R (fun x ↦ if c i x then w₀ x else 0)).symm
      have hsum_R_le : ∑ x ∈ R, (if c i x then w₀ x else 0) ≤
          ∑ j ∈ Finset.Ici i, lam ^ (ℓ - j.1) := by
        rw [Finset.sum_image (fun x _ y _ h ↦ hch.1 h)]
        have hs : ∑ j : Fin ℓ, (if c i (a j) then w₀ (a j) else 0) =
            ∑ j ∈ Finset.Ici i, (if c i (a j) then w₀ (a j) else 0) := by
          refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hnj ↦ ?_).symm
          have hjlt : j < i := lt_of_not_ge (fun hle ↦ hnj (Finset.mem_Ici.mpr hle))
          simp [hch.2.2.2.2 j i hjlt]
        rw [hs]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        by_cases hc : c i (a j) = true
        · simp [hc, hw₀_a j]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; positivity
      have hsum_Rc_le : ∑ x ∈ Rᶜ, (if c i x then w₀ x else 0) ≤ 1 := by
        calc ∑ x ∈ Rᶜ, (if c i x then w₀ x else 0)
            ≤ ∑ _x ∈ Rᶜ, (1 / (Fintype.card ι : ℝ)) := by
              refine Finset.sum_le_sum fun x hx ↦ ?_
              have hnot_ex : ¬ ∃ j : Fin ℓ, a j = x := fun ⟨j, hj⟩ ↦
                (Finset.mem_compl.mp hx) (hj ▸ mem_image_of_mem a (mem_univ j))
              have hwx : w₀ x = 1 / (Fintype.card ι : ℝ) := by simp [w₀, hnot_ex]
              by_cases hc : c i x = true
              · simp [hc, hwx]
              · simp [hc]
          _ = (#(Rᶜ) : ℝ) / (Fintype.card ι : ℝ) := by simp [div_eq_mul_inv]
          _ ≤ (Fintype.card ι : ℝ) / (Fintype.card ι : ℝ) := by
              gcongr; exact_mod_cast card_le_univ (Rᶜ)
          _ = 1 := div_self (Nat.cast_ne_zero.mpr hm_pos.ne')
      have hgeom : 1 + ∑ j ∈ Finset.Ici i, lam ^ (ℓ - j.1) ≤
          lam ^ (ℓ - i.1) / (1 - lam⁻¹) := by
        have hsum_eq : ∑ j ∈ Finset.Ici i, lam ^ (ℓ - j.1) =
            ∑ r ∈ Finset.range (ℓ - i.1), lam ^ (ℓ - i.1 - r) := by
          refine Finset.sum_bij' (fun j _ ↦ j.1 - i.1)
            (fun r hr ↦ ⟨i.1 + r, by have := mem_range.mp hr; omega⟩) ?_ ?_ ?_ ?_ ?_
          · intro j hj
            have hij : i ≤ j := Finset.mem_Ici.mp hj
            have hij' : i.1 ≤ j.1 := hij
            exact mem_range.mpr (by omega)
          · intro r _; exact Finset.mem_Ici.mpr (Fin.mk_le_mk.mpr (by omega))
          · intro j hj
            have hij : i ≤ j := Finset.mem_Ici.mp hj
            have hij' : i.1 ≤ j.1 := hij
            apply Fin.ext; dsimp; omega
          · intro r _; dsimp; omega
          · intro j hj
            have hij : i ≤ j := Finset.mem_Ici.mp hj
            have hij' : i.1 ≤ j.1 := hij
            congr 1; omega
        have hsplit0 : 1 + ∑ r ∈ Finset.range (ℓ - i.1), lam ^ (ℓ - i.1 - r) =
            ∑ r ∈ Finset.range (ℓ - i.1 + 1), lam ^ (ℓ - i.1) * (lam⁻¹) ^ r := by
          rw [Finset.sum_range_succ, show lam ^ (ℓ - i.1) * (lam⁻¹) ^ (ℓ - i.1) = 1 by
            rw [← mul_pow, mul_inv_cancel₀ hlam_pos.ne', one_pow], add_comm]
          congr 1
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr_lt : r < ℓ - i.1 := mem_range.mp hr
          rw [inv_pow]
          exact (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero r hlam_pos.ne')).mpr
            (by rw [← pow_add, show ℓ - i.1 - r + r = ℓ - i.1 by omega])
        rw [hsum_eq, hsplit0, ← Finset.mul_sum]
        calc lam ^ (ℓ - i.1) * ∑ r ∈ Finset.range (ℓ - i.1 + 1), (lam⁻¹) ^ r
            ≤ lam ^ (ℓ - i.1) * (1 / (1 - lam⁻¹)) :=
              mul_le_mul_of_nonneg_left (geom_sum_le_inv_sub (by positivity)
                (inv_lt_one_of_one_lt₀ (by linarith)) _) (by positivity)
          _ = lam ^ (ℓ - i.1) / (1 - lam⁻¹) := mul_one_div _ _
      linarith [hsplit, hsum_R_le, hsum_Rc_le, hgeom]
    refine le_trans ?_ (wsprCodeFixed_le_wsprCode C hw₀_pos ε)
    refine le_csInf (s := {k : ℕ | ∃ w : ι → ℝ, IsWeightedCodeSparsifier C w₀ ε w ∧
        weightSuppCard w = k}) ⟨_, _, isWeightedCodeSparsifier_self C
      (fun x ↦ (hw₀_pos x).le) hε0.le, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    let S : Finset ι := Finset.univ.filter fun x ↦ w x ≠ 0
    let Si : Fin ℓ → Finset ι := fun i ↦ S.filter fun x ↦ c i x = true
    have hsep : ∀ i : Fin ℓ, ∃ x ∈ Si i, ∀ j : Fin ℓ, i < j → x ∉ Si j := fun i ↦ by
      by_contra hcov
      push Not at hcov
      have h_inner_eq : ∀ k : Fin ℓ, codeInner w (c k) = ∑ x ∈ Si k, w x := fun k ↦ by
        rw [codeInner_def]
        have heq1 : (∑ x : ι, if c k x then w x else 0) =
            ∑ x ∈ Finset.univ.filter (fun x ↦ c k x = true), w x := by
          rw [Finset.sum_filter]
        rw [heq1]
        refine (Finset.sum_subset (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          fun x hx hnx ↦ ?_).symm
        simp only [S, mem_filter, mem_univ, true_and, not_and] at hx hnx
        exact by_contra fun hne ↦ hnx hne hx
      have hlo_i : 4 * lam ^ (ℓ - 1 - i.1) ≤ ∑ x ∈ Si i, w x := by
        have h1 : (1 - ε) * lam ^ (ℓ - i.1) ≤ codeInner w (c i) :=
          (mul_le_mul_of_nonneg_left (hinner_lb i) (by linarith)).trans (hw.2 (c i) (hch.2.2.1 i)).1
        have hpow : lam ^ (ℓ - i.1) = lam * lam ^ (ℓ - 1 - i.1) := by
          rw [← pow_succ', show ℓ - 1 - i.1 + 1 = ℓ - i.1 by omega]
        have h4 : (1 - ε) * lam = 4 := by
          dsimp only [lam]; field_simp [show (1 - ε) ≠ 0 by linarith]
        rw [hpow, ← mul_assoc, h4, h_inner_eq i] at h1
        exact h1
      have hsum_sub : ∑ x ∈ Si i, w x ≤ ∑ j ∈ Finset.Ioi i, ∑ x ∈ Si j, w x := by
        calc ∑ x ∈ Si i, w x
            ≤ ∑ x ∈ Si i, ∑ j ∈ Finset.Ioi i, (if x ∈ Si j then w x else 0) :=
              Finset.sum_le_sum fun x hx ↦ by
                obtain ⟨j, hj_gt, hxj⟩ := hcov x hx
                exact (Finset.single_le_sum (f := fun k ↦ if x ∈ Si k then w x else 0)
                  (fun k _ ↦ by split_ifs <;> [exact hw.1 x; exact le_rfl])
                  (Finset.mem_Ioi.mpr hj_gt)).trans_eq' (by simp [hxj])
          _ = ∑ j ∈ Finset.Ioi i, ∑ x ∈ Si i, (if x ∈ Si j then w x else 0) := Finset.sum_comm
          _ ≤ ∑ j ∈ Finset.Ioi i, ∑ x ∈ Si j, w x := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [← Finset.sum_filter]
              exact Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ (mem_filter.mp hx).2)
                fun x _ _ ↦ hw.1 x
      have hsum_w0 : ∑ j ∈ Finset.Ioi i, ∑ x ∈ Si j, w x ≤
          (1 + ε) / (1 - lam⁻¹) * ∑ j ∈ Finset.Ioi i, lam ^ (ℓ - j.1) := by
        have h1 : ∀ j ∈ Finset.Ioi i, ∑ x ∈ Si j, w x ≤
            (1 + ε) / (1 - lam⁻¹) * lam ^ (ℓ - j.1) := fun j _ ↦ by
          rw [← h_inner_eq j]
          calc codeInner w (c j) ≤ (1 + ε) * codeInner w₀ (c j) := (hw.2 (c j) (hch.2.2.1 j)).2
            _ ≤ (1 + ε) * (lam ^ (ℓ - j.1) / (1 - lam⁻¹)) :=
                mul_le_mul_of_nonneg_left (hinner_ub j) (by positivity)
            _ = (1 + ε) / (1 - lam⁻¹) * lam ^ (ℓ - j.1) := by ring
        exact (Finset.sum_le_sum h1).trans_eq (Finset.mul_sum _ _ _).symm
      have hsum_lam : ∑ j ∈ Finset.Ioi i, lam ^ (ℓ - j.1) ≤
          lam ^ (ℓ - 1 - i.1) / (1 - lam⁻¹) := by
        have hsum_eq : ∑ j ∈ Finset.Ioi i, lam ^ (ℓ - j.1) =
            ∑ r ∈ Finset.range (ℓ - 1 - i.1), lam ^ (ℓ - 1 - i.1 - r) := by
          refine Finset.sum_bij' (fun j _ ↦ j.1 - (i.1 + 1))
            (fun r hr ↦ ⟨i.1 + 1 + r, by have := mem_range.mp hr; omega⟩) ?_ ?_ ?_ ?_ ?_
          · intro j hj
            have hij : i < j := Finset.mem_Ioi.mp hj
            have hij' : i.1 < j.1 := hij
            exact mem_range.mpr (by omega)
          · intro r _; exact Finset.mem_Ioi.mpr (Fin.mk_lt_mk.mpr (by omega))
          · intro j hj
            have hij : i < j := Finset.mem_Ioi.mp hj
            have hij' : i.1 < j.1 := hij
            apply Fin.ext; dsimp; omega
          · intro r _; dsimp; omega
          · intro j hj
            have hij : i < j := Finset.mem_Ioi.mp hj
            have hij' : i.1 < j.1 := hij
            congr 1; omega
        have hmul_eq : ∑ r ∈ Finset.range (ℓ - 1 - i.1), lam ^ (ℓ - 1 - i.1 - r) =
            lam ^ (ℓ - 1 - i.1) * ∑ r ∈ Finset.range (ℓ - 1 - i.1), (lam⁻¹) ^ r := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hr_lt : r < ℓ - 1 - i.1 := mem_range.mp hr
          rw [inv_pow]
          exact (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero r hlam_pos.ne')).mpr
            (by rw [← pow_add, show ℓ - 1 - i.1 - r + r = ℓ - 1 - i.1 by omega])
        rw [hsum_eq, hmul_eq]
        calc lam ^ (ℓ - 1 - i.1) * ∑ r ∈ Finset.range (ℓ - 1 - i.1), (lam⁻¹) ^ r
            ≤ lam ^ (ℓ - 1 - i.1) * (1 / (1 - lam⁻¹)) :=
              mul_le_mul_of_nonneg_left (geom_sum_le_inv_sub (by positivity)
                (inv_lt_one_of_one_lt₀ (by linarith)) _) (by positivity)
          _ = lam ^ (ℓ - 1 - i.1) / (1 - lam⁻¹) := mul_one_div _ _
      have h1lam : 1 - lam⁻¹ = (3 + ε) / 4 := by dsimp only [lam]; field_simp; ring
      have h4_gt : (1 + ε) / (1 - lam⁻¹) ^ 2 < 4 := by
        rw [h1lam, div_pow, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      have hsub_ub : ∑ x ∈ Si i, w x ≤ (1 + ε) / (1 - lam⁻¹) ^ 2 * lam ^ (ℓ - 1 - i.1) := by
        have hpos_coef : 0 ≤ (1 + ε) / (1 - lam⁻¹) := by
          have : 0 < 1 - lam⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
          positivity
        calc ∑ x ∈ Si i, w x ≤ (1 + ε) / (1 - lam⁻¹) * ∑ j ∈ Finset.Ioi i, lam ^ (ℓ - j.1) :=
              hsum_sub.trans hsum_w0
          _ ≤ (1 + ε) / (1 - lam⁻¹) * (lam ^ (ℓ - 1 - i.1) / (1 - lam⁻¹)) :=
              mul_le_mul_of_nonneg_left hsum_lam hpos_coef
          _ = (1 + ε) / (1 - lam⁻¹) ^ 2 * lam ^ (ℓ - 1 - i.1) := by
              rw [mul_div_assoc', mul_div_right_comm, div_div, ← sq]
      have hstrict : (1 + ε) / (1 - lam⁻¹) ^ 2 * lam ^ (ℓ - 1 - i.1) < 4 * lam ^ (ℓ - 1 - i.1) :=
        mul_lt_mul_of_pos_right h4_gt (pow_pos hlam_pos _)
      linarith
    choose f hf_mem hf_not using hsep
    have hinj : Function.Injective f := fun i j hij ↦ by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact absurd (hij ▸ hf_mem j) (hf_not i j hlt)
      · rfl
      · exact absurd (hij.symm ▸ hf_mem i) (hf_not j i hgt)
    have hcard_le : ℓ ≤ #S := by
      have := Finset.card_le_card_of_injOn f (s := (Finset.univ : Finset (Fin ℓ)))
        (fun i _ ↦ mem_coe.mpr (mem_filter.mp (hf_mem i)).1) (fun i _ j _ h ↦ hinj h)
      simpa using this
    simpa [weightSuppCard_def, S] using hcard_le

end ChainExampleAndLowerBound

/-! ### Section 2: Zeroing Outside Code Support and Bounded-Ratio Weighted Lemma (§5.3) -/

section BoundedRatioWeighted

/-- Restricting a weighted `(w₀, ε)`-sparsifier `w` to `codeSupp C` yields a weighted
`(w₀, ε)`-sparsifier supported inside `codeSupp C` with no larger support size. -/
theorem isWeightedCodeSparsifier_zero_outside {ι : Type*} [Fintype ι]
    {C : Finset (ι → Bool)} {w₀ : ι → ℝ} {ε : ℝ} {w : ι → ℝ}
    (hw : IsWeightedCodeSparsifier C w₀ ε w) :
    ∃ w' : ι → ℝ, IsWeightedCodeSparsifier C w₀ ε w' ∧
      weightSuppCard w' ≤ weightSuppCard w ∧ ∀ i, i ∉ codeSupp C → w' i = 0 := by
  classical
  let w' : ι → ℝ := fun i ↦ if i ∈ codeSupp C then w i else 0
  have heq : ∀ c ∈ C, codeInner w' c = codeInner w c := fun c hc ↦ by
    rw [codeInner_def, codeInner_def]; refine sum_congr rfl fun i _ ↦ ?_
    by_cases hci : c i = true
    · have hi : i ∈ codeSupp C := mem_codeSupp.mpr ⟨c, hc, hci⟩
      simp only [w', hci, hi, ↓reduceIte]
    · simp [hci]
  refine ⟨w', ⟨fun i ↦ by dsimp [w']; split_ifs <;> [exact hw.1 i; exact le_rfl],
    fun c hc ↦ heq c hc ▸ hw.2 c hc⟩, ?_, fun i hi ↦ by simp only [w', hi, ↓reduceIte]⟩
  rw [weightSuppCard_def, weightSuppCard_def]
  exact card_le_card fun i hi ↦ by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    dsimp [w'] at hi
    split_ifs at hi with hmem
    · exact hi
    · exact absurd rfl hi

/-- Bounded-ratio weighted sparsification (`lem:rep-wspr` / Lemma 5.15, §5.3) with zero weights
outside `codeSupp C`: if `|ι| ≤ M` and `w_min ≤ w₀ i ≤ M^3 * w_min` everywhere, then `C` has a
`(w₀, ε)`-sparsifier supported in `codeSupp C` of support size
`≤ 125_000_000 * NRD(C) * log_2^7(4M) / ε^2`. -/
theorem exists_wspr_zero_outside_of_ratio {ι : Type*} [Fintype ι] (M : ℕ)
    (hm_pos : 1 ≤ Fintype.card ι) (hm_le : Fintype.card ι ≤ M) (C : Finset (ι → Bool))
    {w₀ : ι → ℝ} {w_min : ℝ} (hwmin_pos : 0 < w_min) (hw_lo : ∀ i, w_min ≤ w₀ i)
    (hw_hi : ∀ i, w₀ i ≤ (M : ℝ) ^ 3 * w_min) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ w : ι → ℝ, IsWeightedCodeSparsifier C w₀ ε w ∧ (∀ i, i ∉ codeSupp C → w i = 0) ∧
      (weightSuppCard w : ℝ) ≤
        125000000 * (nrdCode C : ℝ) * (Real.logb 2 (4 * (M : ℝ))) ^ 7 / ε ^ 2 := by
  classical
  have hM1 : 1 ≤ M := hm_pos.trans hm_le
  have hlogM_ge2 : 2 ≤ Real.logb 2 (4 * (M : ℝ)) := two_le_logb_four_mul_of_pos hM1
  by_cases hnrd0 : nrdCode C = 0
  · refine ⟨fun _ ↦ 0, ⟨fun _ ↦ le_rfl, fun c hc ↦ ?_⟩, fun _ _ ↦ rfl, ?_⟩
    · simp [nrdCode_eq_zero_iff.mp hnrd0 c hc]
    · simp [hnrd0]
  · have hnrd_pos : 1 ≤ nrdCode C := Nat.pos_of_ne_zero hnrd0
    have hnrd_r : (1 : ℝ) ≤ nrdCode C := Nat.one_le_cast.mpr hnrd_pos
    by_cases hε_small : ε ≤ 1 / (M : ℝ)
    · obtain ⟨w, hw, hw_le, hw_out⟩ := isWeightedCodeSparsifier_zero_outside
        (isWeightedCodeSparsifier_self C (fun i ↦ (hwmin_pos.trans_le (hw_lo i)).le) hε0.le)
      refine ⟨w, hw, hw_out, ?_⟩
      have hcard_le_M : (weightSuppCard w : ℝ) ≤ M :=
        Nat.cast_le.mpr ((weightSuppCard_le_card w).trans hm_le)
      have hM_le_eps : (M : ℝ) ≤ 1 / ε := by
        rw [le_div_iff₀ hε0]; exact (le_div_iff₀' (Nat.cast_pos.mpr hM1)).mp hε_small
      have hinv_eps : 1 / ε ≤ 1 / ε ^ 2 := by
        rw [div_le_div_iff₀ hε0 (sq_pos_of_pos hε0)]
        nlinarith
      have hlog7 : (1 : ℝ) ≤ (Real.logb 2 (4 * (M : ℝ))) ^ 7 :=
        one_le_pow₀ (by linarith)
      have hbig : (1 : ℝ) / ε ^ 2 ≤
          125000000 * (nrdCode C : ℝ) * (Real.logb 2 (4 * (M : ℝ))) ^ 7 / ε ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
        have : (1 : ℝ) ≤ 125000000 * (nrdCode C : ℝ) * (Real.logb 2 (4 * (M : ℝ))) ^ 7 := by
          nlinarith
        exact this
      exact hcard_le_M.trans (hM_le_eps.trans (hinv_eps.trans hbig))
    · push Not at hε_small
      have hM_eps : 1 / (M : ℝ) < ε := hε_small
      have hM_inv : 1 / ε < M := (div_lt_iff₀ hε0).mpr ((div_lt_iff₀'
        (Nat.cast_pos.mpr hM1)).mp hM_eps)
      let b : ι → ℕ := fun i ↦ Nat.floor (2 * w₀ i / (ε * w_min))
      have hb_ge2 : ∀ i : ι, 2 ≤ b i := fun i ↦ Nat.le_floor (by
        have h1 : 1 ≤ w₀ i / w_min := (one_le_div hwmin_pos).mpr (hw_lo i)
        have h2 : 2 ≤ 2 / ε := (le_div_iff₀ hε0).mpr (by linarith)
        calc (2 : ℝ) ≤ 2 / ε := h2
          _ = (2 / ε) * 1 := (mul_one _).symm
          _ ≤ (2 / ε) * (w₀ i / w_min) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * w₀ i / (ε * w_min) := by ring)
      have hb_pos : ∀ i : ι, 0 < b i := fun i ↦ by have := hb_ge2 i; omega
      have hb_le : ∀ i : ι, b i ≤ 2 * M ^ 4 := fun i ↦ by
        have hle_r : (b i : ℝ) ≤ 2 * w₀ i / (ε * w_min) := Nat.floor_le (by
          have := (hwmin_pos.trans_le (hw_lo i)).le; positivity)
        have hw_ratio : w₀ i / w_min ≤ (M : ℝ) ^ 3 := (div_le_iff₀ hwmin_pos).mpr (hw_hi i)
        have hw_nn : 0 ≤ w₀ i / w_min :=
          div_nonneg (hwmin_pos.trans_le (hw_lo i)).le hwmin_pos.le
        have h1 : 2 * w₀ i / (ε * w_min) = 2 * (1 / ε) * (w₀ i / w_min) := by ring
        have h2 : 2 * (1 / ε) * (w₀ i / w_min) ≤ 2 * (M : ℝ) * (M : ℝ) ^ 3 := by gcongr
        have h3 : (b i : ℝ) ≤ ((2 * M ^ 4 : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast h3
      let ι' := Σ i : ι, Fin (b i)
      let repWord : (ι → Bool) → (ι' → Bool) := fun c p ↦ c p.1
      let C_tilde : Finset (ι' → Bool) := C.image repWord
      have hcard_ι' : Fintype.card ι' = ∑ i : ι, b i := by
        simp [ι', Fintype.card_sigma]
      have hmtilde_pos : 1 ≤ Fintype.card ι' := by
        rw [hcard_ι']
        obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hm_pos
        exact Nat.lt_of_lt_of_le (hb_pos i₀)
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i₀))
      have hmtilde_le : Fintype.card ι' ≤ 2 * M ^ 5 := by
        rw [hcard_ι']
        calc ∑ i : ι, b i ≤ ∑ _i : ι, 2 * M ^ 4 := sum_le_sum fun i _ ↦ hb_le i
          _ = Fintype.card ι * (2 * M ^ 4) := by simp
          _ ≤ M * (2 * M ^ 4) := Nat.mul_le_mul_right _ hm_le
          _ = 2 * M ^ 5 := by ring
      have hnrd_tilde : nrdCode C_tilde ≤ nrdCode C := by
        refine nrdCode_le_iff.mpr fun I_tilde hnr ↦ ?_
        have hinj : Set.InjOn Sigma.fst (I_tilde : Set ι') := fun p hp q hq hfst ↦ by
          by_contra hne
          obtain ⟨ct, hct, hctp⟩ := hnr p hp
          obtain ⟨c, _, rfl⟩ := mem_image.mp hct
          have hp_t : c p.1 = true := (hctp p hp).mpr rfl
          have hq_t : c q.1 = true := hfst ▸ hp_t
          exact hne ((hctp q hq).mp hq_t).symm
        have hnrI : IsNonRedundantCode C (I_tilde.image Sigma.fst) := fun i hi ↦ by
          obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
          obtain ⟨ct, hct, hctp⟩ := hnr p hp
          obtain ⟨c, hcC, rfl⟩ := mem_image.mp hct
          refine ⟨c, hcC, fun i' hi' ↦ ?_⟩
          obtain ⟨p', hp', rfl⟩ := mem_image.mp hi'
          have h1 := hctp p' hp'
          exact ⟨fun ht ↦ congr_arg Sigma.fst (h1.mp ht), fun hEq ↦
            (h1.mpr (hinj hp' hp hEq))⟩
        rw [← card_image_of_injOn hinj]
        exact hnrI.card_le_nrdCode
      have hspr_tilde := sprCode_le_precise C_tilde (by positivity : 0 < ε / 2)
        (by linarith)
      obtain ⟨w_tilde, hw_tilde, hcard_wt⟩ :=
        exists_isCodeSparsifier_eq_sprCode C_tilde (ε := ε / 2) (by positivity)
      let α : ℝ := ε * w_min / 2
      have hα_pos : 0 < α := by positivity
      let w_raw : ι → ℝ := fun i ↦ α * ∑ j : Fin (b i), w_tilde ⟨i, j⟩
      have hham_rep : ∀ c : ι → Bool,
          (hammingWeight (repWord c) : ℝ) = ∑ i : ι, if c i then (b i : ℝ) else 0 := fun c ↦ by
        rw [hammingWeight_def, Finset.card_filter]; push_cast
        rw [Fintype.sum_sigma (fun p : ι' ↦ if repWord c p = true then (1 : ℝ) else 0)]
        refine sum_congr rfl fun i _ ↦ ?_
        cases hci : c i <;> simp [repWord, hci]
      have hinner_raw : ∀ c : ι → Bool,
          codeInner w_raw c = α * codeInner w_tilde (repWord c) := fun c ↦ by
        rw [codeInner_def, codeInner_def]
        have hsum_sig : ∑ p : ι', (if repWord c p then w_tilde p else 0) =
            ∑ i : ι, ∑ j : Fin (b i), if c i then w_tilde ⟨i, j⟩ else 0 :=
          Fintype.sum_sigma (fun p : ι' ↦ if repWord c p then w_tilde p else 0)
        rw [hsum_sig, Finset.mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        cases hci : c i <;> simp [w_raw]
      have hw_raw_approx : ∀ c : ι → Bool,
          (1 - ε / 2) * codeInner w₀ c ≤ α * (hammingWeight (repWord c) : ℝ) ∧
            α * (hammingWeight (repWord c) : ℝ) ≤ codeInner w₀ c := fun c ↦ by
        rw [hham_rep c, codeInner_def, Finset.mul_sum]
        have hterm : ∀ i : ι, (1 - ε / 2) * (if c i then w₀ i else 0) ≤
            α * (if c i then (b i : ℝ) else 0) ∧
            α * (if c i then (b i : ℝ) else 0) ≤ if c i then w₀ i else 0 := fun i ↦ by
          by_cases hci : c i = true
          · simp only [hci, ↓reduceIte]
            have hlt : 2 * w₀ i / (ε * w_min) - 1 < (b i : ℝ) := by
              have := Nat.lt_floor_add_one (2 * w₀ i / (ε * w_min)); linarith
            have hle : (b i : ℝ) ≤ 2 * w₀ i / (ε * w_min) := Nat.floor_le (by
              have := (hwmin_pos.trans_le (hw_lo i)).le; positivity)
            have hαb_lo : (1 - ε / 2) * w₀ i ≤ α * (b i : ℝ) := by
              have hw_min_le : α * 1 ≤ (ε / 2) * w₀ i := by
                dsimp only [α]; have := hw_lo i; nlinarith
              have hmul : α * (2 * w₀ i / (ε * w_min) - 1) ≤ α * (b i : ℝ) :=
                mul_le_mul_of_nonneg_left hlt.le hα_pos.le
              have halg : α * (2 * w₀ i / (ε * w_min) - 1) = w₀ i - α := by
                dsimp only [α]; field_simp [hε0.ne', hwmin_pos.ne']
              linarith
            have hαb_hi : α * (b i : ℝ) ≤ w₀ i := by
              calc α * (b i : ℝ) ≤ α * (2 * w₀ i / (ε * w_min)) :=
                    mul_le_mul_of_nonneg_left hle hα_pos.le
                _ = w₀ i := by dsimp only [α]; field_simp [hε0.ne', hwmin_pos.ne']
            exact ⟨hαb_lo, hαb_hi⟩
          · simp [hci]
        rw [Finset.mul_sum]
        exact ⟨Finset.sum_le_sum fun i _ ↦ (hterm i).1,
          Finset.sum_le_sum fun i _ ↦ (hterm i).2⟩
      have hw_raw_sp : IsWeightedCodeSparsifier C w₀ ε w_raw := by
        refine ⟨fun i ↦ mul_nonneg hα_pos.le (Finset.sum_nonneg fun j _ ↦ hw_tilde.1 ⟨i, j⟩),
          fun c hc ↦ ?_⟩
        rw [hinner_raw c]
        have htc := hw_tilde.2 (repWord c) (mem_image_of_mem repWord hc)
        have h0 := hw_raw_approx c
        have hw0_nn : 0 ≤ codeInner w₀ c :=
          codeInner_nonneg (fun i ↦ (hwmin_pos.trans_le (hw_lo i)).le) c
        constructor
        · calc (1 - ε) * codeInner w₀ c
              ≤ (1 - ε / 2) * ((1 - ε / 2) * codeInner w₀ c) := by nlinarith
            _ ≤ (1 - ε / 2) * (α * (hammingWeight (repWord c) : ℝ)) :=
                mul_le_mul_of_nonneg_left h0.1 (by linarith)
            _ ≤ α * codeInner w_tilde (repWord c) := by
                rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left htc.1 hα_pos.le
        · calc α * codeInner w_tilde (repWord c)
              ≤ (1 + ε / 2) * (α * (hammingWeight (repWord c) : ℝ)) := by
                rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left htc.2 hα_pos.le
            _ ≤ (1 + ε / 2) * codeInner w₀ c :=
                mul_le_mul_of_nonneg_left h0.2 (by linarith)
            _ ≤ (1 + ε) * codeInner w₀ c := by nlinarith
      obtain ⟨w, hw, hw_supp_le, hw_out⟩ := isWeightedCodeSparsifier_zero_outside hw_raw_sp
      refine ⟨w, hw, hw_out, ?_⟩
      have hsupp_raw : weightSuppCard w_raw ≤ weightSuppCard w_tilde := by
        rw [weightSuppCard_def, weightSuppCard_def]
        have hsub : (Finset.univ.filter fun i : ι ↦ w_raw i ≠ 0) ⊆
            (Finset.univ.filter fun p : ι' ↦ w_tilde p ≠ 0).image Sigma.fst := fun i hi ↦ by
          have hne : ∑ j : Fin (b i), w_tilde ⟨i, j⟩ ≠ 0 := fun h0 ↦
            (mem_filter.mp hi).2 (by simp [w_raw, h0])
          obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          exact mem_image.mpr ⟨⟨i, j⟩, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩
        exact (card_le_card hsub).trans card_image_le
      have hlog_tilde : Real.logb 2 (4 * (Fintype.card ι' : ℝ)) ≤
          5 * Real.logb 2 (4 * (M : ℝ)) := by
        have hle_r : 4 * (Fintype.card ι' : ℝ) ≤ (4 * (M : ℝ)) ^ 5 := by
          have h3 : 4 * Fintype.card ι' ≤ (4 * M) ^ 5 := by
            calc 4 * Fintype.card ι' ≤ 4 * (2 * M ^ 5) := Nat.mul_le_mul_left 4 hmtilde_le
              _ = 8 * M ^ 5 := by ring
              _ ≤ 1024 * M ^ 5 := Nat.mul_le_mul_right _ (by omega)
              _ = (4 * M) ^ 5 := by ring
          exact_mod_cast h3
        have hpos_r : 0 < 4 * (Fintype.card ι' : ℝ) := by positivity
        exact (Real.logb_le_logb_of_le (by norm_num) hpos_r hle_r).trans_eq
          (Real.logb_pow 2 (4 * (M : ℝ)) 5)
      have hlog_nn : 0 ≤ Real.logb 2 (4 * (Fintype.card ι' : ℝ)) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ 4 * Fintype.card ι'))
      calc (weightSuppCard w : ℝ)
          ≤ (weightSuppCard w_raw : ℝ) := Nat.cast_le.mpr hw_supp_le
        _ ≤ (weightSuppCard w_tilde : ℝ) := Nat.cast_le.mpr hsupp_raw
        _ = (sprCode C_tilde (ε / 2) : ℝ) := by rw [hcard_wt]
        _ ≤ 400 * (nrdCode C_tilde : ℝ) * (Real.logb 2 (4 * (Fintype.card ι' : ℝ))) ^ 7 /
              (ε / 2) ^ 2 := hspr_tilde
        _ ≤ 400 * (nrdCode C : ℝ) * (5 * Real.logb 2 (4 * (M : ℝ))) ^ 7 / (ε / 2) ^ 2 := by
            gcongr
        _ = 125000000 * (nrdCode C : ℝ) * (Real.logb 2 (4 * (M : ℝ))) ^ 7 / ε ^ 2 := by ring

/-- Weighted sparsifiability under bounded weight ratio (`lem:rep-wspr` / Lemma 5.15, §5.3): if
`max w₀ / min w₀ ≤ m^3`, then `wSPRFixed(C, w₀, ε) ≤ 125_000_000 * NRD(C) * log_2^7(4m) / ε^2`. -/
theorem wsprCodeFixed_le_of_bounded_ratio {ι : Type*} [Fintype ι] (C : Finset (ι → Bool))
    {w₀ : ι → ℝ} {w_min : ℝ} (hwmin_pos : 0 < w_min) (hw_lo : ∀ i, w_min ≤ w₀ i)
    (hw_hi : ∀ i, w₀ i ≤ (Fintype.card ι : ℝ) ^ 3 * w_min) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    (wsprCodeFixed C w₀ ε : ℝ) ≤
      125000000 * (nrdCode C : ℝ) * (Real.logb 2 (4 * (Fintype.card ι : ℝ))) ^ 7 / ε ^ 2 := by
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hm0 | hm_pos
  · have hle0 : wsprCodeFixed C w₀ ε = 0 :=
      Nat.eq_zero_of_le_zero ((wsprCodeFixed_le_card C w₀ ε).trans_eq hm0)
    have hnrd0 : nrdCode C = 0 :=
      Nat.eq_zero_of_le_zero ((nrdCode_le_card C).trans_eq hm0)
    simp [hle0, hnrd0]
  · obtain ⟨w, hw, _, hw_bound⟩ := exists_wspr_zero_outside_of_ratio (Fintype.card ι) hm_pos le_rfl
      C hwmin_pos hw_lo hw_hi hε0 hε1
    exact (Nat.cast_le.mpr (wsprCodeFixed_le_of_isWeightedCodeSparsifier hw)).trans hw_bound

end BoundedRatioWeighted

end Papers.arxiv_2411_03451
