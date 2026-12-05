module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Besselman, Mika Göös, Siyao Guo,
   Gilbert Maystre, Weiqiang Yuan, "Direct Sums for Parity Decision Trees", arXiv:2412.06552,
   https://arxiv.org/abs/2412.06552. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06552.Defs
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Find-First-One (`FFO_n`) via Noisy Binary Search in Parity Decision Trees

Self-contained formalization of `lemma:amplification_trick` (Section 6.2 and Appendix A.4 of
`arXiv:2412.06552`): the search problem `FFO_n : (Fin n → ZMod 2) → Option (Fin n)` has
randomized `α`-error parity decision tree complexity `R_α(FFO_n) ≤ O(log n + log(1/α))`.

The proof implements the classical Feige–Raghavan–Peleg–Upfal noisy binary search on a complete
binary tree of height `d = ⌈log₂(n + 1)⌉` augmented with leaf chains, using `4` independent random
parity queries per interval `NOR` test and an elementary exponential potential `2^{-Ψ}` whose
conditional expectation shrinks by a factor `≤ 11/16` at every step.

## Main definitions

* `firstOne`: `FFO_n(x)`, the index of the first `1` in `x : Fin n → ZMod 2` (or `none`).
* `noisyZeroTest`: `4`-query randomized parity `NOR` test on a prefix `[0, L)`.
* `ffoWalkTree`: randomized parity decision tree executing `T` steps of noisy binary search.

## Main results

* `amplification_trick`: for every `n : ℕ` and `α ∈ (0, 1]`,
  `R_α(FFO_n) ≤ 24 * (Real.logb 2 (n + 2) + Real.logb 2 (1 / α) + 3)`
  (`lemma:amplification_trick`).
-/

public section

namespace Papers.arxiv_2412_06552

open scoped BigOperators ENNReal NNReal
open Cslib.Probability

section FirstOneSearch

/-- `FFO_n`: returns `some i` for the smallest index `i : Fin n` with `x i = 1`, or `none` if
`x = 0`. -/
@[expose] def firstOne (n : ℕ) (x : Fin n → ZMod 2) : Option (Fin n) :=
  (List.finRange n).find? fun i => decide (x i = 1)

theorem firstOne_eq_none_iff {n : ℕ} {x : Fin n → ZMod 2} :
    firstOne n x = none ↔ ∀ i : Fin n, x i = 0 := by
  simp only [firstOne, List.find?_eq_none, List.mem_finRange, true_implies, decide_eq_true_eq]
  constructor
  · intro h i
    exact (zmod2_eq_zero_or_one (x i)).resolve_right (h i)
  · intro h i h1
    rw [h i] at h1
    exact (by decide : (0 : ZMod 2) ≠ 1) h1

theorem firstOne_eq_some_iff {n : ℕ} {x : Fin n → ZMod 2} {i : Fin n} :
    firstOne n x = some i ↔ x i = 1 ∧ ∀ j : Fin n, j < i → x j = 0 := by
  simp only [firstOne, List.find?_eq_some_iff_append]
  constructor
  · rintro ⟨hxi, xs, ys, hsplit, hbefore⟩
    have hxi1 : x i = 1 := of_decide_eq_true hxi
    refine ⟨hxi1, fun j hj => ?_⟩
    have hj_mem : j ∈ List.finRange n := List.mem_finRange j
    rw [hsplit] at hj_mem
    have hnd : (List.finRange n).Nodup := List.nodup_finRange n
    -- Since `List.finRange n` is strictly increasing, `j < i` implies `j ∈ xs`!
    have hsorted : (List.finRange n).Pairwise (· < ·) := by
      simpa using List.pairwise_lt_finRange n
    rw [hsplit] at hsorted
    have hj_xs : j ∈ xs := by
      simp only [List.mem_append, List.mem_cons] at hj_mem
      rcases hj_mem with h | rfl | hy
      · exact h
      · exact (lt_irrefl _ hj).elim
      · exfalso
        have hp := (List.pairwise_append.mp hsorted).2.1
        have hij : i < j := (List.pairwise_cons.mp hp).1 j hy
        exact lt_asymm hj hij
    have hnot1 : x j ≠ 1 := fun h1 => by simpa [h1] using hbefore j hj_xs
    exact (zmod2_eq_zero_or_one (x j)).resolve_right hnot1
  · rintro ⟨hxi, hprev⟩
    refine ⟨decide_eq_true hxi,
      (List.finRange n).take i.val, (List.finRange n).drop (i.val + 1), ?_, ?_⟩
    · have hget : (List.finRange n)[i.val]'(by simp) = i := by simp
      have hlen : i.val < (List.finRange n).length := by simp
      conv_lhs => rw [← List.take_append_drop i.val (List.finRange n)]
      rw [List.drop_eq_getElem_cons hlen, hget]
    · intro j hj
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hj
      have hlt : k < i.val := by
        have := List.length_take_le i.val (List.finRange n)
        omega
      have hkn : k < n := lt_trans hlt i.isLt
      have hget : ((List.finRange n).take i.val)[k]'hk = ⟨k, hkn⟩ := by
        rw [List.getElem_take]; simp
      rw [hget]
      have h0 : x ⟨k, hkn⟩ = 0 := hprev ⟨k, hkn⟩ hlt
      simp [h0]

/-- Integer target index of `FFO_n(x)`: equals `i.val` if `firstOne n x = some i`, else `n`. -/
private def targetIdx {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  match firstOne n x with
  | some i => i.val
  | none => n

private theorem targetIdx_le {n : ℕ} (x : Fin n → ZMod 2) : targetIdx x ≤ n := by
  simp only [targetIdx]
  cases h : firstOne n x with
  | none => exact le_rfl
  | some i => exact Nat.le_of_lt i.isLt

private theorem prefix_all_zero_iff_le_targetIdx {n : ℕ} (x : Fin n → ZMod 2) (L : ℕ)
    (hLn : L ≤ n) :
    (∀ j : Fin n, j.val < L → x j = 0) ↔ L ≤ targetIdx x := by
  simp only [targetIdx]
  cases h : firstOne n x with
  | none =>
    have hall := firstOne_eq_none_iff.mp h
    exact ⟨fun _ => hLn, fun _ j _ => hall j⟩
  | some i =>
    obtain ⟨hxi, hprev⟩ := firstOne_eq_some_iff.mp h
    constructor
    · intro hz
      by_contra! hlt
      have h0 := hz i hlt
      rw [hxi] at h0
      exact (by decide : (1 : ZMod 2) ≠ 0) h0
    · intro hle j hj
      dsimp only at hle
      exact hprev j (Fin.lt_def.mpr (lt_of_lt_of_le hj hle))

/-! ### Prefix Random Parity `NOR` Test -/

/-- Branching parity tree querying `r` fixed masks `s : Fin r → (Fin n → ZMod 2)`: takes `tZero`
if all `r` parities equal `0`, and `tOne` otherwise. -/
private def checkAllZeroTree {n : ℕ} {β : Type*} :
    ∀ {r : ℕ}, (Fin r → (Fin n → ZMod 2)) → ParityTree (Fin n) β → ParityTree (Fin n) β →
      ParityTree (Fin n) β
  | 0, _, tZero, _ => tZero
  | _ + 1, s, tZero, tOne =>
    ParityTree.node (s 0) (checkAllZeroTree (fun k => s k.succ) tZero tOne) tOne

private theorem depth_checkAllZeroTree_le {n r : ℕ} {β : Type*}
    (s : Fin r → (Fin n → ZMod 2)) (tZero tOne : ParityTree (Fin n) β) :
    (checkAllZeroTree s tZero tOne).depth ≤ r + max tZero.depth tOne.depth := by
  induction r with
  | zero => simp [checkAllZeroTree]
  | succ m ih =>
    simp only [checkAllZeroTree, ParityTree.depth_node]
    have h := ih (fun k => s k.succ)
    omega

private theorem eval_checkAllZeroTree {n r : ℕ} {β : Type*}
    (s : Fin r → (Fin n → ZMod 2)) (tZero tOne : ParityTree (Fin n) β) (x : Fin n → ZMod 2) :
    (checkAllZeroTree s tZero tOne).eval x =
      if ∀ k : Fin r, dotProduct (s k) x = 0 then tZero.eval x else tOne.eval x := by
  induction r with
  | zero => simp [checkAllZeroTree]
  | succ m ih =>
    simp only [checkAllZeroTree, ParityTree.eval_node, ih, Fin.forall_fin_succ]
    by_cases h0 : dotProduct (s 0) x = 0
    · simp [h0]
    · simp [h0]

/-- Mask a vector `s : Fin n → ZMod 2` to indices `< L`. -/
private def maskPrefix {n : ℕ} (L : ℕ) (s : Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun j => if j.val < L then s j else 0

/-- Randomized `4`-query parity `NOR` test on prefix `[0, L)`: branches to `cT_zero` if all `4`
independent random parities on `[0, L)` vanish, and to `cT_one` otherwise. -/
private noncomputable def noisyZeroTest {n : ℕ} {β : Type*} (L : ℕ)
    (cT_zero cT_one : RandParityTree (Fin n) β) : RandParityTree (Fin n) β :=
  cT_zero.bind fun T₀ =>
    cT_one.bind fun T₁ =>
      RandParityTree.ofPMF (PMF.uniformOfFintype (Fin 4 → (Fin n → ZMod 2))) fun s =>
        checkAllZeroTree (fun k => maskPrefix L (s k)) T₀ T₁

private theorem depth_noisyZeroTest_le {n : ℕ} {β : Type*} (L : ℕ)
    (cT_zero cT_one : RandParityTree (Fin n) β) :
    (noisyZeroTest L cT_zero cT_one).depth ≤ 4 + max cT_zero.depth cT_one.depth := by
  rw [RandParityTree.depth_le_iff]
  intro T hT
  rw [noisyZeroTest, RandParityTree.toPMF_bind, PMF.mem_support_bind_iff] at hT
  obtain ⟨T₀, hT₀, hT⟩ := hT
  rw [RandParityTree.toPMF_bind, PMF.mem_support_bind_iff] at hT
  obtain ⟨T₁, hT₁, hT⟩ := hT
  rw [RandParityTree.toPMF_ofPMF, PMF.mem_support_map_iff] at hT
  obtain ⟨s, _, rfl⟩ := hT
  have hd := depth_checkAllZeroTree_le (fun k => maskPrefix L (s k)) T₀ T₁
  have h0 := RandParityTree.le_depth hT₀
  have h1 := RandParityTree.le_depth hT₁
  omega

/-- Single uniform mask supported on `[0, L)` hits `dotProduct = 0` with probability `1` if `x` is
all `0` on `[0, L)`, and `1/2` if `x` has a `1` on `[0, L)`. -/
private theorem card_maskPrefix_dotProduct_zero {n : ℕ} (L : ℕ) (x : Fin n → ZMod 2)
    (h1 : ∃ j : Fin n, j.val < L ∧ x j = 1) :
    2 * (Finset.univ.filter fun s : Fin n → ZMod 2 =>
          dotProduct (maskPrefix L s) x = 0).card =
      Fintype.card (Fin n → ZMod 2) := by
  classical
  obtain ⟨j₀, hj₀L, hj₀1⟩ := h1
  let flip : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) := Equiv.addRight (Pi.single j₀ (1 : ZMod 2))
  have hdot_flip : ∀ s : Fin n → ZMod 2,
      dotProduct (maskPrefix L (flip s)) x = dotProduct (maskPrefix L s) x + 1 := fun s => by
    have hmask : maskPrefix L (flip s) = maskPrefix L s + Pi.single j₀ (1 : ZMod 2) := by
      ext j
      simp only [maskPrefix, flip, Equiv.coe_addRight, Pi.add_apply]
      by_cases hjj : j = j₀
      · subst hjj; simp [hj₀L]
      · simp [Pi.single_eq_of_ne hjj]
    rw [hmask, add_dotProduct, single_dotProduct, one_mul, hj₀1]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  set S₀ := Finset.univ.filter fun s : Fin n → ZMod 2 => dotProduct (maskPrefix L s) x = 0
  set S₁ := Finset.univ.filter fun s : Fin n → ZMod 2 => dotProduct (maskPrefix L s) x = 1
  have hbij : S₀.card = S₁.card := by
    refine Finset.card_bij (fun s _ => flip s) ?_ ?_ ?_
    · intro s hs
      simp only [S₀, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rw [hdot_flip, hs, zero_add]
    · intro a _ b _ hab; exact flip.injective hab
    · intro s hs
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨flip s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [hdot_flip, hs, h11]
      · ext j
        simp only [flip, Equiv.coe_addRight, Pi.add_apply]
        by_cases hjj : j = j₀
        · subst hjj; rcases zmod2_eq_zero_or_one (s j) with h | h <;> simp [h, h11]
        · simp [Pi.single_eq_of_ne hjj]
  have hdisj : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro s h0 h1'
    have e0 := (Finset.mem_filter.mp h0).2
    have e1 := (Finset.mem_filter.mp h1').2
    rw [e0] at e1; exact (by decide : (0 : ZMod 2) ≠ 1) e1
  have hunion : S₀ ∪ S₁ = Finset.univ := by
    ext s
    simp only [S₀, S₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact zmod2_eq_zero_or_one _
  have hsum : S₀.card + S₁.card = Fintype.card (Fin n → ZMod 2) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  omega

/-- Helper: expectation of `Φ(T.eval x)` over `noisyZeroTest L cT_zero cT_one`. -/
private theorem noisyZeroTest_expect {n : ℕ} {β : Type*} (L : ℕ)
    (cT_zero cT_one : RandParityTree (Fin n) β) (x : Fin n → ZMod 2) (Φ : β → ℝ) :
    ∑ T ∈ (noisyZeroTest L cT_zero cT_one).supportFinset,
        ((noisyZeroTest L cT_zero cT_one).toPMF T).toReal * Φ (T.eval x) =
      let p : ℝ := if ∀ j : Fin n, j.val < L → x j = 0 then 1 else 1 / 16
      p * (∑ T ∈ cT_zero.supportFinset, (cT_zero.toPMF T).toReal * Φ (T.eval x)) +
        (1 - p) * (∑ T ∈ cT_one.supportFinset, (cT_one.toPMF T).toReal * Φ (T.eval x)) := by
  classical
  -- First compute `E_{s}[Φ((checkAllZeroTree (maskPrefix L ∘ s) T₀ T₁).eval x)]` for fixed `T₀, T₁`
  have hinner : ∀ T₀ T₁ : ParityTree (Fin n) β,
      ∑ T ∈ (RandParityTree.ofPMF (PMF.uniformOfFintype (Fin 4 → (Fin n → ZMod 2)))
          (fun s => checkAllZeroTree (fun k => maskPrefix L (s k)) T₀ T₁)).supportFinset,
        ((RandParityTree.ofPMF (PMF.uniformOfFintype (Fin 4 → (Fin n → ZMod 2)))
          (fun s => checkAllZeroTree (fun k => maskPrefix L (s k)) T₀ T₁)).toPMF T).toReal *
          Φ (T.eval x) =
      (if ∀ j : Fin n, j.val < L → x j = 0 then (1 : ℝ) else 1 / 16) * Φ (T₀.eval x) +
        (1 - if ∀ j : Fin n, j.val < L → x j = 0 then (1 : ℝ) else 1 / 16) * Φ (T₁.eval x) := by
    intro T₀ T₁
    -- Push expectation back along `PMF.uniformOfFintype`
    set pU := PMF.uniformOfFintype (Fin 4 → (Fin n → ZMod 2))
    set g : (Fin 4 → (Fin n → ZMod 2)) → ParityTree (Fin n) β :=
      fun s => checkAllZeroTree (fun k => maskPrefix L (s k)) T₀ T₁
    have hpush :
        (∑ T ∈ (RandParityTree.ofPMF pU g).supportFinset,
            ((RandParityTree.ofPMF pU g).toPMF T).toReal * Φ (T.eval x)) =
          ∑ s : Fin 4 → (Fin n → ZMod 2), (pU s).toReal * Φ ((g s).eval x) := by
      have hpt : ∀ T : ParityTree (Fin n) β,
          ((RandParityTree.ofPMF pU g).toPMF T).toReal =
            ∑ s : Fin 4 → (Fin n → ZMod 2), if g s = T then (pU s).toReal else 0 := fun T => by
        rw [RandParityTree.toPMF_ofPMF, PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top])]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases h : g s = T
        · simp [h]
        · simp [h, Ne.symm h]
      simp_rw [hpt, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_eq_single (g s)]
      · simp
      · intro T _ hne; simp [Ne.symm hne]
      · intro hnot
        exfalso; apply hnot
        rw [RandParityTree.mem_supportFinset, RandParityTree.toPMF_ofPMF, PMF.mem_support_map_iff]
        exact ⟨s, by simp [pU, PMF.uniformOfFintype_apply], rfl⟩
    rw [hpush]
    simp_rw [g, eval_checkAllZeroTree, apply_ite Φ]
    by_cases hz : ∀ j : Fin n, j.val < L → x j = 0
    · have hz_t : (∀ j : Fin n, j.val < L → x j = 0) ↔ True := iff_true_intro hz
      simp only [hz_t, ↓reduceIte, sub_self, zero_mul, add_zero, one_mul]
      have hall : ∀ s : Fin 4 → (Fin n → ZMod 2), ∀ k : Fin 4,
          dotProduct (maskPrefix L (s k)) x = 0 := fun s k => by
        simp only [dotProduct, maskPrefix]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : j.val < L
        · simp [hj, hz j hj]
        · simp [hj]
      simp only [hall, forall_const, ↓reduceIte, ← Finset.sum_mul, PMF.sum_toReal, one_mul]
    · simp only [hz, ↓reduceIte]
      push Not at hz
      obtain ⟨j₀, hj₀L, hj₀ne⟩ := hz
      have hj₀1 : x j₀ = 1 := (zmod2_eq_zero_or_one _).resolve_left hj₀ne
      set S₀ := Finset.univ.filter fun u : Fin n → ZMod 2 => dotProduct (maskPrefix L u) x = 0
      set A := Finset.univ.filter fun s : Fin 4 → (Fin n → ZMod 2) =>
        ∀ k : Fin 4, dotProduct (maskPrefix L (s k)) x = 0
      have hcardA : A.card = S₀.card ^ 4 := by
        have heq : A = Fintype.piFinset fun _ : Fin 4 => S₀ := by
          ext s; simp [A, S₀, Fintype.mem_piFinset]
        rw [heq, Fintype.card_piFinset]
        simp
      have hcardS₀ := card_maskPrefix_dotProduct_zero L x ⟨j₀, hj₀L, hj₀1⟩
      have hcard_tot : (Fintype.card (Fin 4 → (Fin n → ZMod 2)) : ℝ) =
          (Fintype.card (Fin n → ZMod 2) : ℝ) ^ 4 := by
        simp
      have hprobA : (A.card : ℝ) / (Fintype.card (Fin 4 → (Fin n → ZMod 2)) : ℝ) = 1 / 16 := by
        rw [hcardA, Nat.cast_pow, hcard_tot]
        have hS₀R : (2 : ℝ) * (S₀.card : ℝ) = (Fintype.card (Fin n → ZMod 2) : ℝ) := by
          exact_mod_cast hcardS₀
        have hpos : (0 : ℝ) < (Fintype.card (Fin n → ZMod 2) : ℝ) := by
          exact_mod_cast Fintype.card_pos (α := Fin n → ZMod 2)
        rw [← hS₀R]
        have hSpos : (S₀.card : ℝ) ≠ 0 := by linarith
        field_simp [hSpos]
        ring
      have hsum_split :
          (∑ s : Fin 4 → (Fin n → ZMod 2), (pU s).toReal *
              if ∀ k : Fin 4, dotProduct (maskPrefix L (s k)) x = 0 then Φ (T₀.eval x)
              else Φ (T₁.eval x)) =
            (∑ s ∈ A, (pU s).toReal) * Φ (T₀.eval x) +
              (1 - ∑ s ∈ A, (pU s).toReal) * Φ (T₁.eval x) := by
        have h1 : (∑ s ∈ A, (pU s).toReal) + (∑ s ∈ Aᶜ, (pU s).toReal) = 1 := by
          rw [Finset.sum_add_sum_compl, PMF.sum_toReal]
        rw [← Finset.sum_add_sum_compl A]
        have hA_eq :
            (∑ s ∈ A, (pU s).toReal *
                if ∀ k : Fin 4, dotProduct (maskPrefix L (s k)) x = 0 then Φ (T₀.eval x)
                else Φ (T₁.eval x)) =
              (∑ s ∈ A, (pU s).toReal) * Φ (T₀.eval x) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s hs => by simp [(Finset.mem_filter.mp hs).2]
        have hAc_eq :
            (∑ s ∈ Aᶜ, (pU s).toReal *
                if ∀ k : Fin 4, dotProduct (maskPrefix L (s k)) x = 0 then Φ (T₀.eval x)
                else Φ (T₁.eval x)) =
              (∑ s ∈ Aᶜ, (pU s).toReal) * Φ (T₁.eval x) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hnot : ¬∀ k : Fin 4, dotProduct (maskPrefix L (s k)) x = 0 := by
            intro h; exact (Finset.mem_compl.mp hs) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          simp [hnot]
        rw [hA_eq, hAc_eq, show ∑ s ∈ Aᶜ, (pU s).toReal = 1 - ∑ s ∈ A, (pU s).toReal by linarith]
      have hmassA : (∑ s ∈ A, (pU s).toReal) = 1 / 16 := by
        have hunif : ∀ s : Fin 4 → (Fin n → ZMod 2),
            (pU s).toReal = (Fintype.card (Fin 4 → (Fin n → ZMod 2)) : ℝ)⁻¹ := fun s => by
          simp [pU, PMF.uniformOfFintype_apply]
        simp_rw [hunif, Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, hprobA]
      rw [hsum_split, hmassA]
  -- Now expand the two outer `RandParityTree.bind`s!
  have hbind : ∀ (cT : RandParityTree (Fin n) β)
      (g : ParityTree (Fin n) β → RandParityTree (Fin n) β) (F : ParityTree (Fin n) β → ℝ),
      ∑ T ∈ (cT.bind g).supportFinset, ((cT.bind g).toPMF T).toReal * F T =
        ∑ T₀ ∈ cT.supportFinset, (cT.toPMF T₀).toReal *
          ∑ T ∈ (g T₀).supportFinset, ((g T₀).toPMF T).toReal * F T := by
    intro cT g F
    have hpt : ∀ T : ParityTree (Fin n) β,
        ((cT.bind g).toPMF T).toReal =
          ∑ T₀ ∈ cT.supportFinset, (cT.toPMF T₀).toReal * ((g T₀).toPMF T).toReal := fun T => by
      rw [RandParityTree.toPMF_bind, PMF.bind_apply, tsum_eq_sum (s := cT.supportFinset)]
      · rw [ENNReal.toReal_sum (fun _ _ =>
          ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
        refine Finset.sum_congr rfl fun _ _ => ENNReal.toReal_mul
      · intro T₀ hT₀
        rw [RandParityTree.mem_supportFinset, PMF.mem_support_iff, not_not] at hT₀
        simp [hT₀]
    simp_rw [hpt, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T₀ hT₀ => ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    congr 1
    symm
    refine Finset.sum_subset (fun T hT => ?_) fun T _ hT => ?_
    · rw [RandParityTree.mem_supportFinset, RandParityTree.toPMF_bind, PMF.mem_support_bind_iff]
      exact ⟨T₀, (cT.mem_supportFinset T₀).mp hT₀, ((g T₀).mem_supportFinset T).mp hT⟩
    · rw [RandParityTree.mem_supportFinset, PMF.mem_support_iff, not_not] at hT
      simp [hT]
  simp only [noisyZeroTest]
  rw [hbind cT_zero _ (fun T => Φ (T.eval x))]
  simp_rw [hbind cT_one _ (fun T => Φ (T.eval x)), hinner]
  set p : ℝ := if ∀ j : Fin n, j.val < L → x j = 0 then 1 else 1 / 16
  have h1 : ∀ T₀ : ParityTree (Fin n) β,
      (∑ T₁ ∈ cT_one.supportFinset, (cT_one.toPMF T₁).toReal *
          (p * Φ (T₀.eval x) + (1 - p) * Φ (T₁.eval x))) =
        p * Φ (T₀.eval x) +
          (1 - p) * ∑ T₁ ∈ cT_one.supportFinset, (cT_one.toPMF T₁).toReal * Φ (T₁.eval x) := by
    intro T₀
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      RandParityTree.sum_supportFinset_toReal, one_mul]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [h1, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    RandParityTree.sum_supportFinset_toReal, one_mul]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => by ring

private theorem noisyZeroTest_pointwiseErr {n : ℕ} {β : Type*} (L : ℕ)
    (cT_zero cT_one : RandParityTree (Fin n) β) (f : (Fin n → ZMod 2) → β)
    (x : Fin n → ZMod 2) :
    (noisyZeroTest L cT_zero cT_one).pointwiseErr f x =
      (if ∀ j : Fin n, j.val < L → x j = 0 then (1 : ℝ) else 1 / 16) *
          cT_zero.pointwiseErr f x +
        (1 - if ∀ j : Fin n, j.val < L → x j = 0 then (1 : ℝ) else 1 / 16) *
          cT_one.pointwiseErr f x := by
  classical
  rw [RandParityTree.pointwiseErr_eq_sum, RandParityTree.pointwiseErr_eq_sum,
    RandParityTree.pointwiseErr_eq_sum]
  exact noisyZeroTest_expect L cT_zero cT_one x (fun b => if b = f x then 0 else 1)

/-! ### Extended Binary Tree Walk and Potential `Ψ` -/

/-- Binary value of a bit list `u` (big-endian: head is most significant bit). -/
private def bitsVal : List Bool → ℕ
  | [] => 0
  | b :: bs => bitsVal bs + if b then 2 ^ bs.length else 0

private theorem bitsVal_append_singleton (u : List Bool) (b : Bool) :
    bitsVal (u ++ [b]) = 2 * bitsVal u + if b then 1 else 0 := by
  induction u with
  | nil => simp [bitsVal]
  | cons c cs ih =>
    simp only [List.cons_append, bitsVal, List.length_append, List.length_singleton, ih,
      pow_succ]
    cases c <;> cases b <;> simp <;> omega

private theorem bitsVal_lt_pow (u : List Bool) : bitsVal u < 2 ^ u.length := by
  induction u with
  | nil => simp [bitsVal]
  | cons c cs ih =>
    simp only [bitsVal, List.length_cons, pow_succ]
    cases c <;> simp <;> omega

/-- Length-`d` big-endian binary encoding of `m < 2^d`. -/
private def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | d + 1, m => natToBits d (m / 2) ++ [decide (m % 2 = 1)]

private theorem length_natToBits (d m : ℕ) : (natToBits d m).length = d := by
  induction d generalizing m with
  | zero => rfl
  | succ d ih => simp [natToBits, ih]

private theorem bitsVal_natToBits (d m : ℕ) (hm : m < 2 ^ d) : bitsVal (natToBits d m) = m := by
  induction d generalizing m with
  | zero => simp [natToBits, bitsVal]; omega
  | succ d ih =>
    rw [natToBits, bitsVal_append_singleton, ih (m / 2) (by
      rw [pow_succ'] at hm; omega)]
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

/-- Left endpoint `lo(d, u) = bitsVal u * 2^(d - u.length)`. -/
private def intervalLo (d : ℕ) (u : List Bool) : ℕ :=
  bitsVal u * 2 ^ (d - u.length)

/-- Right endpoint `hi(d, u) = (bitsVal u + 1) * 2^(d - u.length)`. -/
private def intervalHi (d : ℕ) (u : List Bool) : ℕ :=
  (bitsVal u + 1) * 2 ^ (d - u.length)

/-- Midpoint `mid(d, u) = lo(d, u ++ [true])`. -/
private def intervalMid (d : ℕ) (u : List Bool) : ℕ :=
  intervalLo d (u ++ [true])

private theorem intervalLo_append_false {d : ℕ} {u : List Bool} (hu : u.length < d) :
    intervalLo d (u ++ [false]) = intervalLo d u := by
  simp only [intervalLo, bitsVal_append_singleton, Bool.false_eq_true, ↓reduceIte, add_zero,
    List.length_append, List.length_singleton]
  have heq : d - u.length = (d - (u.length + 1)) + 1 := by omega
  rw [heq, pow_succ]
  ring

private theorem intervalHi_append_false {d : ℕ} {u : List Bool} :
    intervalHi d (u ++ [false]) = intervalMid d u := by
  simp only [intervalHi, intervalMid, intervalLo, bitsVal_append_singleton, Bool.false_eq_true,
    ↓reduceIte, add_zero, List.length_append, List.length_singleton]

private theorem intervalHi_append_true {d : ℕ} {u : List Bool} (hu : u.length < d) :
    intervalHi d (u ++ [true]) = intervalHi d u := by
  simp only [intervalHi, bitsVal_append_singleton, ↓reduceIte, List.length_append,
    List.length_singleton]
  have heq : d - u.length = (d - (u.length + 1)) + 1 := by omega
  rw [heq, pow_succ]
  ring

private theorem intervalLo_le_mid {d : ℕ} {u : List Bool} (hu : u.length < d) :
    intervalLo d u < intervalMid d u ∧ intervalMid d u < intervalHi d u := by
  rw [← intervalLo_append_false hu, ← intervalHi_append_false, ← intervalHi_append_true hu]
  simp only [intervalLo, intervalHi, bitsVal_append_singleton, Bool.false_eq_true, ↓reduceIte,
    add_zero]
  have hpow : 0 < 2 ^ (d - (u ++ [false]).length) := by positivity
  have hlen : (u ++ [false]).length = (u ++ [true]).length := by simp
  rw [← hlen]
  constructor <;> nlinarith

/-- Prefix predicate characterized by `[lo, hi)`: for `m < 2^d` and `u.length ≤ d`,
`u <+: natToBits d m ↔ intervalLo d u ≤ m ∧ m < intervalHi d u`. -/
private theorem prefix_natToBits_iff {d m : ℕ} (hm : m < 2 ^ d) {u : List Bool}
    (hu : u.length ≤ d) :
    u <+: natToBits d m ↔ intervalLo d u ≤ m ∧ m < intervalHi d u := by
  -- Induction on `d - u.length`? Better: induction on `u` using `take`!
  have htake : ∀ (d' m' k : ℕ), m' < 2 ^ d' → k ≤ d' →
      bitsVal ((natToBits d' m').take k) = m' / 2 ^ (d' - k) := by
    intro d'
    induction d' with
    | zero =>
      intro m' k hm' hk
      have hk0 : k = 0 := by omega
      subst hk0; simp [natToBits, bitsVal]; omega
    | succ d' ih =>
      intro m' k hm' hk
      by_cases hkd : k = d' + 1
      · subst hkd
        rw [List.take_of_length_le (by rw [length_natToBits]), bitsVal_natToBits (d' + 1) m' hm']
        simp
      · have hk' : k ≤ d' := by omega
        rw [natToBits, List.take_append_of_le_length (by rw [length_natToBits]; exact hk')]
        rw [ih (m' / 2) k (by rw [pow_succ'] at hm'; omega) hk']
        have heq : d' + 1 - k = (d' - k) + 1 := by omega
        rw [heq, pow_succ', Nat.div_div_eq_div_mul]
  have hiff_take : u <+: natToBits d m ↔ (natToBits d m).take u.length = u := by
    constructor
    · rintro ⟨t, ht⟩; rw [← ht, List.take_left]
    · intro h
      refine ⟨(natToBits d m).drop u.length, ?_⟩
      conv_lhs => arg 1; rw [← h]
      exact List.take_append_drop u.length (natToBits d m)
  have hval_inj : ∀ {v₁ v₂ : List Bool}, v₁.length = v₂.length → bitsVal v₁ = bitsVal v₂ →
      v₁ = v₂ := by
    intro v₁
    induction v₁ with
    | nil => intro v₂ hl _; exact (List.length_eq_zero_iff.mp hl.symm).symm
    | cons a as ih =>
      intro v₂ hl hv
      cases v₂ with
      | nil => simp at hl
      | cons b bs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        simp only [bitsVal, hl] at hv
        have has := bitsVal_lt_pow as
        rw [hl] at has
        have hbs := bitsVal_lt_pow bs
        have hab : a = b := by
          cases a <;> cases b <;> simp at hv ⊢ <;> omega
        subst hab
        congr 1
        apply ih hl
        cases a <;> simp at hv <;> omega
  rw [hiff_take]
  have hlen_take : ((natToBits d m).take u.length).length = u.length := by
    rw [List.length_take, length_natToBits, min_eq_left hu]
  have hdiv := htake d m u.length hm hu
  constructor
  · intro h
    have hv : bitsVal u = m / 2 ^ (d - u.length) := by
      conv_lhs => rw [← h]
      exact hdiv
    simp only [intervalLo, intervalHi, hv]
    have hpow : 0 < 2 ^ (d - u.length) := by positivity
    constructor
    · exact Nat.div_mul_le_self m _
    · have := Nat.lt_div_mul_add (a := m) hpow
      nlinarith
  · rintro ⟨hlo, hhi⟩
    apply hval_inj hlen_take
    rw [hdiv]
    simp only [intervalLo, intervalHi] at hlo hhi
    have hpow : 0 < 2 ^ (d - u.length) := by positivity
    have hle : bitsVal u ≤ m / 2 ^ (d - u.length) := (Nat.le_div_iff_mul_le hpow).mpr hlo
    have hlt : m / 2 ^ (d - u.length) < bitsVal u + 1 := (Nat.div_lt_iff_lt_mul hpow).mpr hhi
    omega

/-- Longest common prefix length of two lists. -/
private def lcpLen {α : Type*} [DecidableEq α] : List α → List α → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => if a = b then 1 + lcpLen as bs else 0

private theorem lcpLen_le_left {α : Type*} [DecidableEq α] (u v : List α) :
    lcpLen u v ≤ u.length := by
  induction u generalizing v with
  | nil => simp [lcpLen]
  | cons a as ih =>
    cases v with
    | nil => simp [lcpLen]
    | cons b bs =>
      simp only [lcpLen, List.length_cons]
      split_ifs
      · have := ih bs; omega
      · omega

private theorem lcpLen_eq_length_iff {α : Type*} [DecidableEq α] (u v : List α) :
    lcpLen u v = u.length ↔ u <+: v := by
  induction u generalizing v with
  | nil => simp [lcpLen]
  | cons a as ih =>
    cases v with
    | nil => simp [lcpLen]
    | cons b bs =>
      simp only [lcpLen, List.length_cons]
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, List.cons_prefix_cons, true_and, ← ih bs]
        omega
      · simp [hab, List.cons_prefix_cons]

private theorem lcpLen_append_of_not_prefix {α : Type*} [DecidableEq α] {u v : List α}
    (h : ¬(u <+: v)) (c : α) : lcpLen (u ++ [c]) v = lcpLen u v := by
  induction u generalizing v with
  | nil => exact (h (List.nil_prefix)).elim
  | cons a as ih =>
    cases v with
    | nil => rfl
    | cons b bs =>
      simp only [List.cons_append, lcpLen]
      by_cases hab : a = b
      · subst hab
        have hnot : ¬(as <+: bs) := fun hs => h (List.cons_prefix_cons.mpr ⟨rfl, hs⟩)
        simp [ih hnot]
      · simp [hab]

private theorem lcpLen_dropLast_of_not_prefix {α : Type*} [DecidableEq α] {u v : List α}
    (h : ¬(u <+: v)) : lcpLen u.dropLast v = lcpLen u v := by
  have hne : u ≠ [] := fun heq => h (heq ▸ List.nil_prefix)
  have heq : u = u.dropLast ++ [u.getLast hne] := (List.dropLast_append_getLast hne).symm
  by_cases hp : u.dropLast <+: v
  · -- Wait: if `u.dropLast <+: v` and `¬(u <+: v)`, then `lcpLen u v = u.dropLast.length`!
    have h1 : lcpLen u.dropLast v = u.dropLast.length := (lcpLen_eq_length_iff _ _).mpr hp
    have h2 : lcpLen u v ≤ u.length := lcpLen_le_left u v
    have h3 : lcpLen u v ≠ u.length := fun he => h ((lcpLen_eq_length_iff _ _).mp he)
    have hlen : u.dropLast.length + 1 = u.length := by
      rw [List.length_dropLast]
      have := List.length_pos_of_ne_nil hne
      omega
    have hge : u.dropLast.length ≤ lcpLen u v := by
      -- `lcpLen` is monotone under prefix `u.dropLast <+: u`
      have hmono : ∀ (a b c : List α), a <+: b → lcpLen a c ≤ lcpLen b c := by
        intro a
        induction a with
        | nil => intros; simp [lcpLen]
        | cons x xs iha =>
          intro b c hab
          cases b with
          | nil => simp at hab
          | cons y ys =>
            obtain ⟨rfl, hxy⟩ := List.cons_prefix_cons.mp hab
            cases c with
            | nil => simp [lcpLen]
            | cons z zs =>
              simp only [lcpLen]
              split_ifs
              · have := iha ys zs hxy; omega
              · omega
      rw [← h1]
      exact hmono u.dropLast u v (List.dropLast_prefix u)
    omega
  · conv_rhs => rw [heq]
    exact (lcpLen_append_of_not_prefix hp _).symm

/-- Progress potential `Ψ(u, extra)` on the extended tree: equals `u.length + extra` on the leaf
chain `u = target`, and `2 * lcpLen(u, target) - (u.length + extra)` elsewhere. -/
private def walkPsi (target u : List Bool) (extra : ℕ) : ℤ :=
  if u = target then ((u.length + extra : ℕ) : ℤ)
  else 2 * (lcpLen u target : ℤ) - ((u.length + extra : ℕ) : ℤ)

/-- Step UP in the extended tree. -/
private def stepUp (u : List Bool) (extra : ℕ) : List Bool × ℕ :=
  if extra > 0 then (u, extra - 1) else (u.dropLast, 0)

/-- Construct the `T`-step randomized parity tree for `FFO_n` from state `(u, extra)`. -/
private noncomputable def ffoWalkTree (n d : ℕ) :
    ℕ → List Bool → ℕ → RandParityTree (Fin n) (Option (Fin n))
  | 0, u, _ =>
    let idx := intervalLo d u
    if h : idx < n then RandParityTree.pure (ParityTree.leaf (some ⟨idx, h⟩))
    else RandParityTree.pure (ParityTree.leaf none)
  | T + 1, u, extra =>
    let up := stepUp u extra
    let cUp := ffoWalkTree n d T up.1 up.2
    let cDown :=
      if u.length = d then ffoWalkTree n d T u (extra + 1)
      else
        let mid := intervalMid d u
        if mid ≤ n then
          noisyZeroTest mid (ffoWalkTree n d T (u ++ [true]) 0)
            (ffoWalkTree n d T (u ++ [false]) 0)
        else
          ffoWalkTree n d T (u ++ [false]) 0
    let lo := intervalLo d u
    let hi := intervalHi d u
    if lo ≤ n then
      if hi ≤ n then
        noisyZeroTest lo (noisyZeroTest hi cUp cDown) cUp
      else
        noisyZeroTest lo cDown cUp
    else
      cUp

private theorem depth_ffoWalkTree_le (n d T : ℕ) (u : List Bool) (extra : ℕ) :
    (ffoWalkTree n d T u extra).depth ≤ 12 * T := by
  induction T generalizing u extra with
  | zero =>
    simp only [ffoWalkTree, mul_zero]
    split_ifs <;> simp
  | succ T ih =>
    simp only [ffoWalkTree]
    set cUp := ffoWalkTree n d T (stepUp u extra).1 (stepUp u extra).2
    set cDown :=
      if u.length = d then ffoWalkTree n d T u (extra + 1)
      else if intervalMid d u ≤ n then
        noisyZeroTest (intervalMid d u) (ffoWalkTree n d T (u ++ [true]) 0)
          (ffoWalkTree n d T (u ++ [false]) 0)
      else ffoWalkTree n d T (u ++ [false]) 0
    have hup : cUp.depth ≤ 12 * T := ih (stepUp u extra).1 (stepUp u extra).2
    have hdown : cDown.depth ≤ 4 + 12 * T := by
      simp only [cDown]
      split_ifs
      · exact (ih u (extra + 1)).trans (by omega)
      · have h := depth_noisyZeroTest_le (intervalMid d u)
          (ffoWalkTree n d T (u ++ [true]) 0) (ffoWalkTree n d T (u ++ [false]) 0)
        have h1 := ih (u ++ [true]) 0
        have h2 := ih (u ++ [false]) 0
        omega
      · exact (ih (u ++ [false]) 0).trans (by omega)
    by_cases hlo : intervalLo d u ≤ n
    · simp only [hlo, ↓reduceIte]
      by_cases hhi : intervalHi d u ≤ n
      · simp only [hhi, ↓reduceIte]
        have h1 := depth_noisyZeroTest_le (intervalHi d u) cUp cDown
        have h2 := depth_noisyZeroTest_le (intervalLo d u)
          (noisyZeroTest (intervalHi d u) cUp cDown) cUp
        omega
      · simp only [hhi, ↓reduceIte]
        have h2 := depth_noisyZeroTest_le (intervalLo d u) cDown cUp
        omega
    · simp only [hlo, ↓reduceIte]
      omega

/-- Core potential contraction: for `n + 1 ≤ 2^d`, any valid state `(u, extra)` (`u.length ≤ d`,
`extra > 0 → u.length = d`), and any `x : Fin n → ZMod 2`, the pointwise error of
`ffoWalkTree n d T u extra` on `x` is at most `(2 : ℝ)^(d - Ψ(u, extra)) * (11 / 16)^T`. -/
private theorem ffoWalkTree_pointwiseErr_le {n d : ℕ} (hd : n + 1 ≤ 2 ^ d)
    (x : Fin n → ZMod 2) (T : ℕ) :
    ∀ (u : List Bool) (extra : ℕ), u.length ≤ d → (0 < extra → u.length = d) →
      (ffoWalkTree n d T u extra).pointwiseErr (firstOne n) x ≤
        (2 : ℝ) ^ ((d : ℤ) - walkPsi (natToBits d (targetIdx x)) u extra) * (11 / 16 : ℝ) ^ T := by
  classical
  set tgt := natToBits d (targetIdx x)
  have htgt_lt : targetIdx x < 2 ^ d := lt_of_le_of_lt (targetIdx_le x) (by omega)
  have hzpow_inc : ∀ k : ℤ,
      (2 : ℝ) ^ ((d : ℤ) - (k + 1)) = (1 / 2 : ℝ) * (2 : ℝ) ^ ((d : ℤ) - k) := by
    intro k
    have hsub : (d : ℤ) - (k + 1) = ((d : ℤ) - k) + (-1 : ℤ) := by omega
    rw [hsub, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]
    ring
  have hzpow_dec : ∀ k : ℤ, (2 : ℝ) ^ ((d : ℤ) - (k - 1)) = 2 * (2 : ℝ) ^ ((d : ℤ) - k) := by
    intro k
    have hsub : (d : ℤ) - (k - 1) = ((d : ℤ) - k) + (1 : ℤ) := by omega
    rw [hsub, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  induction T with
  | zero =>
    intro u extra hu hextra
    simp only [pow_zero, mul_one, ffoWalkTree]
    by_cases hpsi : (d : ℤ) < walkPsi tgt u extra
    · -- `walkPsi > d` forces `u = tgt`, hence `intervalLo d u = targetIdx x`, so error is `0`!
      have hu_eq : u = tgt := by
        by_contra hne
        simp only [walkPsi, hne, ↓reduceIte] at hpsi
        have h1 := lcpLen_le_left u tgt
        omega
      have hlo : intervalLo d u = targetIdx x := by
        rw [hu_eq, intervalLo, length_natToBits, Nat.sub_self, pow_zero, mul_one,
          bitsVal_natToBits d (targetIdx x) htgt_lt]
      have herr0_aux : ∀ (o : Option (Fin n)) (m : ℕ),
          firstOne n x = o → m = (match o with | some i => i.val | none => n) →
          (if h : m < n then
            RandParityTree.pure (ParityTree.leaf (some ⟨m, h⟩) : ParityTree (Fin n) _)
          else RandParityTree.pure (ParityTree.leaf none)).pointwiseErr (firstOne n) x = 0 := by
        intro o m ho hm
        subst hm
        cases o with
        | none =>
          simp only [lt_irrefl, ↓reduceDIte, RandParityTree.pointwiseErr_eq_sum]
          have hs : (RandParityTree.pure (ParityTree.leaf none :
              ParityTree (Fin n) (Option (Fin n)))).supportFinset = {ParityTree.leaf none} := by
            ext T; simp [RandParityTree.toPMF_pure]
          rw [hs, Finset.sum_singleton]
          simp [ParityTree.eval_leaf, ho]
        | some i =>
          simp only [i.isLt, ↓reduceDIte, RandParityTree.pointwiseErr_eq_sum]
          have hs : (RandParityTree.pure (ParityTree.leaf (some i) :
              ParityTree (Fin n) (Option (Fin n)))).supportFinset = {ParityTree.leaf (some i)} := by
            ext T; simp [RandParityTree.toPMF_pure]
          rw [hs, Finset.sum_singleton]
          simp [ParityTree.eval_leaf, ho]
      have herr0 :
          (if h : intervalLo d u < n then
            RandParityTree.pure (ParityTree.leaf (some ⟨intervalLo d u, h⟩) : ParityTree (Fin n) _)
          else RandParityTree.pure (ParityTree.leaf none)).pointwiseErr (firstOne n) x = 0 :=
        herr0_aux (firstOne n x) (intervalLo d u) rfl hlo
      rw [herr0]
      exact zpow_nonneg (by norm_num) _
    · -- `walkPsi ≤ d`, so `(2 : ℝ)^(d - walkPsi) ≥ 1 ≥ pointwiseErr`!
      have hle1 :
          (if h : intervalLo d u < n then
            RandParityTree.pure (ParityTree.leaf (some ⟨intervalLo d u, h⟩) : ParityTree (Fin n) _)
          else RandParityTree.pure (ParityTree.leaf none)).pointwiseErr (firstOne n) x ≤ 1 := by
        split_ifs <;> exact RandParityTree.pointwiseErr_le_one _ _ _
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((d : ℤ) - walkPsi tgt u extra) := by
        have hnn : (0 : ℤ) ≤ (d : ℤ) - walkPsi tgt u extra := by omega
        calc
          (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) := by simp
          _ ≤ (2 : ℝ) ^ ((d : ℤ) - walkPsi tgt u extra) :=
            zpow_le_zpow_right₀ (by norm_num) hnn
      exact hle1.trans hge1
  | succ T ih =>
    intro u extra hu hextra
    set ψ := walkPsi tgt u extra
    set B : ℝ := (2 : ℝ) ^ ((d : ℤ) - ψ) * (11 / 16 : ℝ) ^ T
    have hB_nn : 0 ≤ B := by positivity
    have htgt_len : tgt.length = d := length_natToBits d (targetIdx x)
    -- Bound for `stepUp u extra`
    have hup_valid : (stepUp u extra).1.length ≤ d ∧
        (0 < (stepUp u extra).2 → (stepUp u extra).1.length = d) := by
      simp only [stepUp]
      split_ifs with he
      · exact ⟨hu, fun _ => hextra he⟩
      · exact ⟨(List.length_dropLast.trans_le (Nat.sub_le _ _)).trans hu, fun h => by omega⟩
    have hup_ih := ih (stepUp u extra).1 (stepUp u extra).2 hup_valid.1 hup_valid.2
    have hup_psi_ge : ψ - 1 ≤ walkPsi tgt (stepUp u extra).1 (stepUp u extra).2 := by
      by_cases he : 0 < extra
      · have hsu : stepUp u extra = (u, extra - 1) := by simp [stepUp, he]
        rw [hsu]
        simp only [ψ, walkPsi]
        by_cases hut : u = tgt <;> simp only [hut, ↓reduceIte] <;> omega
      · have hsu : stepUp u extra = (u.dropLast, 0) := by simp [stepUp, he]
        have he0 : extra = 0 := by omega
        rw [hsu]
        simp only [ψ, walkPsi]
        by_cases hu0 : u = []
        · subst hu0
          by_cases hut : ([] : List Bool) = tgt
          · simp [← hut, he0]
          · simp [hut, he0]
        · have hdrop_len : u.dropLast.length + 1 = u.length := by
            rw [List.length_dropLast]; have := List.length_pos_of_ne_nil hu0; omega
          have hdrop_ne : u.dropLast ≠ tgt := fun h => by
            have := congr_arg List.length h; omega
          simp only [hdrop_ne, ↓reduceIte]
          by_cases hpre : u <+: tgt
          · have hpre' : u.dropLast <+: tgt := (List.dropLast_prefix u).trans hpre
            rw [(lcpLen_eq_length_iff u tgt).mpr hpre,
              (lcpLen_eq_length_iff u.dropLast tgt).mpr hpre']
            by_cases hut : u = tgt
            · subst hut; simp only [↓reduceIte]; omega
            · simp only [hut, ↓reduceIte]; omega
          · have hut : u ≠ tgt := fun h => hpre (h ▸ List.prefix_refl _)
            simp only [hut, ↓reduceIte, lcpLen_dropLast_of_not_prefix hpre]
            omega
    have hup_worst : (ffoWalkTree n d T (stepUp u extra).1 (stepUp u extra).2).pointwiseErr
        (firstOne n) x ≤ 2 * B := by
      refine hup_ih.trans ?_
      have hexp :
          (d : ℤ) - walkPsi tgt (stepUp u extra).1 (stepUp u extra).2 ≤ (d : ℤ) - (ψ - 1) := by
        omega
      have hz := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexp
      rw [hzpow_dec] at hz
      have hpow_nn : 0 ≤ (11 / 16 : ℝ) ^ T := by positivity
      calc
        (2 : ℝ) ^ ((d : ℤ) - walkPsi tgt (stepUp u extra).1 (stepUp u extra).2) * (11 / 16 : ℝ) ^ T
          ≤ (2 * (2 : ℝ) ^ ((d : ℤ) - ψ)) * (11 / 16 : ℝ) ^ T :=
            mul_le_mul_of_nonneg_right hz hpow_nn
        _ = 2 * B := by simp only [B]; ring
    -- Now split on whether `u <+: tgt`!
    by_cases hpre : u <+: tgt
    · -- Case A: `u` is a prefix of `tgt`, so `intervalLo d u ≤ targetIdx x < intervalHi d u`!
      have hrange := (prefix_natToBits_iff htgt_lt hu).mp hpre
      have hlo_le_n : intervalLo d u ≤ n := hrange.1.trans (targetIdx_le x)
      have hlo_zero : ∀ j : Fin n, j.val < intervalLo d u → x j = 0 :=
        (prefix_all_zero_iff_le_targetIdx x (intervalLo d u) hlo_le_n).mpr hrange.1
      have hlcp_u : lcpLen u tgt = u.length := (lcpLen_eq_length_iff u tgt).mpr hpre
      -- Bound the `cDown` branch!
      set cDown :=
        if u.length = d then ffoWalkTree n d T u (extra + 1)
        else if intervalMid d u ≤ n then
          noisyZeroTest (intervalMid d u) (ffoWalkTree n d T (u ++ [true]) 0)
            (ffoWalkTree n d T (u ++ [false]) 0)
        else ffoWalkTree n d T (u ++ [false]) 0
      have hcDown_le : cDown.pointwiseErr (firstOne n) x ≤ (11 / 16 : ℝ) * B ∧
          (u.length = d → cDown.pointwiseErr (firstOne n) x ≤ (1 / 2 : ℝ) * B) ∧
          (u.length < d → cDown.pointwiseErr (firstOne n) x ≤ (15 / 16 : ℝ) * ((1 / 2 : ℝ) * B) +
            (1 / 16 : ℝ) * (2 * B)) := by
        by_cases hlen : u.length = d
        · have hcd : cDown = ffoWalkTree n d T u (extra + 1) := by simp [cDown, hlen]
          have hut : u = tgt := by
            obtain ⟨t, ht⟩ := hpre
            have htl : t.length = 0 := by
              have := congr_arg List.length ht
              rw [List.length_append, hlen, htgt_len] at this; omega
            rw [List.length_eq_zero_iff.mp htl, List.append_nil] at ht
            exact ht
          have hpsi_inc : walkPsi tgt u (extra + 1) = ψ + 1 := by
            simp only [ψ, walkPsi, hut, ↓reduceIte]; omega
          have hbound : cDown.pointwiseErr (firstOne n) x ≤ (1 / 2 : ℝ) * B := by
            rw [hcd]
            refine (ih u (extra + 1) hu (fun _ => hlen)).trans_eq ?_
            rw [hpsi_inc, hzpow_inc]; simp only [B]; ring
          exact ⟨by linarith, fun _ => hbound, fun hlt => by omega⟩
        · have hlt : u.length < d := lt_of_le_of_ne hu hlen
          have hut : u ≠ tgt := fun h => hlen (by rw [h, htgt_len])
          have he0 : extra = 0 := by
            by_contra hne; exact hlen (hextra (Nat.pos_of_ne_zero hne))
          -- One of `u ++ [false]` and `u ++ [true]` is a prefix of `tgt`, the other is not!
          have hlen_f : (u ++ [false]).length ≤ d := by simp; omega
          have hlen_t : (u ++ [true]).length ≤ d := by simp; omega
          by_cases hright : intervalMid d u ≤ targetIdx x
          · -- Target is in the RIGHT half `u ++ [true]`!
            have hmid_le_n : intervalMid d u ≤ n := hright.trans (targetIdx_le x)
            have hcd : cDown = noisyZeroTest (intervalMid d u)
                (ffoWalkTree n d T (u ++ [true]) 0) (ffoWalkTree n d T (u ++ [false]) 0) := by
              simp [cDown, hlen, hmid_le_n]
            have hmid_zero : ∀ j : Fin n, j.val < intervalMid d u → x j = 0 :=
              (prefix_all_zero_iff_le_targetIdx x (intervalMid d u) hmid_le_n).mpr hright
            have hpre_t : u ++ [true] <+: tgt := by
              rw [prefix_natToBits_iff htgt_lt hlen_t, intervalHi_append_true hlt]
              exact ⟨hright, hrange.2⟩
            have hpsi_t : walkPsi tgt (u ++ [true]) 0 = ψ + 1 := by
              simp only [ψ, walkPsi, hut, ↓reduceIte, hlcp_u, he0]
              split_ifs <;>
                simp only [(lcpLen_eq_length_iff _ _).mpr hpre_t, List.length_append,
                  List.length_singleton] <;> omega
            have hbound : cDown.pointwiseErr (firstOne n) x ≤ (1 / 2 : ℝ) * B := by
              rw [hcd, noisyZeroTest_pointwiseErr]
              have hm_t : (∀ j : Fin n, j.val < intervalMid d u → x j = 0) ↔ True :=
                iff_true_intro hmid_zero
              simp only [hm_t, ↓reduceIte, sub_self, zero_mul, add_zero, one_mul]
              refine (ih (u ++ [true]) 0 hlen_t (by omega)).trans_eq ?_
              rw [hpsi_t, hzpow_inc]; simp only [B]; ring
            exact ⟨by linarith, fun h => (hlen h).elim, fun _ => by linarith⟩
          · -- Target is in the LEFT half `u ++ [false]`!
            push Not at hright
            have hpre_f : u ++ [false] <+: tgt := by
              rw [prefix_natToBits_iff htgt_lt hlen_f, intervalLo_append_false hlt,
                intervalHi_append_false]
              exact ⟨hrange.1, hright⟩
            have hnot_t : ¬(u ++ [true] <+: tgt) := fun ht => by
              have hlo_t := ((prefix_natToBits_iff htgt_lt hlen_t).mp ht).1
              change intervalMid d u ≤ targetIdx x at hlo_t
              omega
            have hpsi_f : walkPsi tgt (u ++ [false]) 0 = ψ + 1 := by
              simp only [ψ, walkPsi, hut, ↓reduceIte, hlcp_u, he0]
              split_ifs <;>
                simp only [(lcpLen_eq_length_iff _ _).mpr hpre_f, List.length_append,
                  List.length_singleton] <;> omega
            have hpsi_t : walkPsi tgt (u ++ [true]) 0 = ψ - 1 := by
              have ht_ne : u ++ [true] ≠ tgt := fun h => hnot_t (h ▸ List.prefix_refl _)
              have hlcp_t : lcpLen (u ++ [true]) tgt = u.length := by
                have h1 := lcpLen_le_left (u ++ [true]) tgt
                have h2 : lcpLen (u ++ [true]) tgt ≠ (u ++ [true]).length :=
                  fun he => hnot_t ((lcpLen_eq_length_iff _ _).mp he)
                have h3 : u.length ≤ lcpLen (u ++ [true]) tgt := by
                  have hmono : ∀ (a b c : List Bool), a <+: b → lcpLen a c ≤ lcpLen b c := by
                    intro a; induction a with
                    | nil => intros; simp [lcpLen]
                    | cons y ys iha =>
                      intro b c hab; cases b with
                      | nil => simp at hab
                      | cons z zs =>
                        obtain ⟨rfl, hys⟩ := List.cons_prefix_cons.mp hab
                        cases c with
                        | nil => simp [lcpLen]
                        | cons w ws =>
                          simp only [lcpLen]; split_ifs
                          · have := iha zs ws hys; omega
                          · omega
                  rw [← hlcp_u]
                  exact hmono u (u ++ [true]) tgt (List.prefix_append u [true])
                simp only [List.length_append, List.length_singleton] at h1 h2
                omega
              simp only [ψ, walkPsi, hut, ht_ne, ↓reduceIte, hlcp_u, hlcp_t, he0,
                List.length_append, List.length_singleton]
              omega
            have hf_le : (ffoWalkTree n d T (u ++ [false]) 0).pointwiseErr (firstOne n) x ≤
                (1 / 2 : ℝ) * B := by
              refine (ih (u ++ [false]) 0 hlen_f (by omega)).trans_eq ?_
              rw [hpsi_f, hzpow_inc]; simp only [B]; ring
            have ht_le : (ffoWalkTree n d T (u ++ [true]) 0).pointwiseErr (firstOne n) x ≤
                2 * B := by
              refine (ih (u ++ [true]) 0 hlen_t (by omega)).trans_eq ?_
              rw [hpsi_t, hzpow_dec]; simp only [B]; ring
            by_cases hmid_le_n : intervalMid d u ≤ n
            · have hcd : cDown = noisyZeroTest (intervalMid d u)
                  (ffoWalkTree n d T (u ++ [true]) 0) (ffoWalkTree n d T (u ++ [false]) 0) := by
                simp [cDown, hlen, hmid_le_n]
              have hmid_nz : ¬∀ j : Fin n, j.val < intervalMid d u → x j = 0 := fun hz => by
                have := (prefix_all_zero_iff_le_targetIdx x (intervalMid d u) hmid_le_n).mp hz
                omega
              have hbound : cDown.pointwiseErr (firstOne n) x ≤
                  (15 / 16 : ℝ) * ((1 / 2 : ℝ) * B) + (1 / 16 : ℝ) * (2 * B) := by
                rw [hcd, noisyZeroTest_pointwiseErr]
                simp only [hmid_nz, ↓reduceIte]
                linarith
              exact ⟨by linarith, fun h => (hlen h).elim, fun _ => hbound⟩
            · have hcd : cDown = ffoWalkTree n d T (u ++ [false]) 0 := by
                simp [cDown, hlen, hmid_le_n]
              rw [hcd]
              exact ⟨by linarith, fun h => (hlen h).elim, fun _ => by linarith⟩
      -- Now evaluate `ffoWalkTree n d (T + 1) u extra`!
      rw [ffoWalkTree]
      simp only [hlo_le_n, ↓reduceIte]
      have hlo_t : (∀ j : Fin n, j.val < intervalLo d u → x j = 0) ↔ True :=
        iff_true_intro hlo_zero
      by_cases hhi_le_n : intervalHi d u ≤ n
      · simp only [hhi_le_n, ↓reduceIte]
        have hhi_nz : ¬∀ j : Fin n, j.val < intervalHi d u → x j = 0 := fun hz => by
          have := (prefix_all_zero_iff_le_targetIdx x (intervalHi d u) hhi_le_n).mp hz
          omega
        rw [noisyZeroTest_pointwiseErr]
        simp only [hlo_t, ↓reduceIte, sub_self, zero_mul, add_zero, one_mul]
        rw [noisyZeroTest_pointwiseErr]
        simp only [hhi_nz, ↓reduceIte]
        -- Goal: `(1/16) * err(cUp) + (15/16) * err(cDown) ≤ (11/16) * B`
        have hstep_comb :
            (1 / 16 : ℝ) * (ffoWalkTree n d T (stepUp u extra).1 (stepUp u extra).2).pointwiseErr
                (firstOne n) x +
              (1 - 1 / 16 : ℝ) * cDown.pointwiseErr (firstOne n) x ≤ (11 / 16 : ℝ) * B := by
          by_cases hlen : u.length = d
          · have hd1 := hcDown_le.2.1 hlen
            linarith
          · have hd2 := hcDown_le.2.2 (lt_of_le_of_ne hu hlen)
            linarith
        calc
          (1 / 16 : ℝ) * (ffoWalkTree n d T (stepUp u extra).1 (stepUp u extra).2).pointwiseErr
              (firstOne n) x +
            (1 - 1 / 16 : ℝ) * cDown.pointwiseErr (firstOne n) x
            ≤ (11 / 16 : ℝ) * B := hstep_comb
          _ = (2 : ℝ) ^ ((d : ℤ) - ψ) * (11 / 16 : ℝ) ^ (T + 1) := by
                simp only [B, pow_succ]; ring
      · simp only [hhi_le_n, ↓reduceIte]
        rw [noisyZeroTest_pointwiseErr]
        simp only [hlo_t, ↓reduceIte, sub_self, zero_mul, add_zero, one_mul]
        calc
          cDown.pointwiseErr (firstOne n) x
            ≤ (11 / 16 : ℝ) * B := hcDown_le.1
          _ = (2 : ℝ) ^ ((d : ℤ) - ψ) * (11 / 16 : ℝ) ^ (T + 1) := by
                simp only [B, pow_succ]; ring
    · -- Case B: `u` is NOT a prefix of `tgt`, so `stepUp` increases `Ψ` by `+1`.
      have hut : u ≠ tgt := fun h => hpre (h ▸ List.prefix_refl _)
      have hup_psi_inc : walkPsi tgt (stepUp u extra).1 (stepUp u extra).2 = ψ + 1 := by
        by_cases he : 0 < extra
        · have hsu : stepUp u extra = (u, extra - 1) := by simp [stepUp, he]
          rw [hsu]
          simp only [ψ, walkPsi, hut, ↓reduceIte]
          omega
        · have hsu : stepUp u extra = (u.dropLast, 0) := by simp [stepUp, he]
          rw [hsu]
          have hu0 : u ≠ [] := fun h0 => hpre (h0 ▸ List.nil_prefix)
          have hdrop_len : u.dropLast.length + 1 = u.length := by
            rw [List.length_dropLast]; have := List.length_pos_of_ne_nil hu0; omega
          have hdrop_ne : u.dropLast ≠ tgt := fun h => by
            have := congr_arg List.length h; omega
          simp only [ψ, walkPsi, hut, hdrop_ne, ↓reduceIte, lcpLen_dropLast_of_not_prefix hpre]
          omega
      have hup_good :
          (ffoWalkTree n d T (stepUp u extra).1 (stepUp u extra).2).pointwiseErr (firstOne n) x ≤
            (1 / 2 : ℝ) * B := by
        refine hup_ih.trans_eq ?_
        rw [hup_psi_inc, hzpow_inc]; simp only [B]; ring
      set cDown :=
        if u.length = d then ffoWalkTree n d T u (extra + 1)
        else if intervalMid d u ≤ n then
          noisyZeroTest (intervalMid d u) (ffoWalkTree n d T (u ++ [true]) 0)
            (ffoWalkTree n d T (u ++ [false]) 0)
        else ffoWalkTree n d T (u ++ [false]) 0
      have hcDown_worst : cDown.pointwiseErr (firstOne n) x ≤ 2 * B := by
        by_cases hlen : u.length = d
        · have hcd : cDown = ffoWalkTree n d T u (extra + 1) := by simp [cDown, hlen]
          have hpsi_dec : walkPsi tgt u (extra + 1) = ψ - 1 := by
            simp only [ψ, walkPsi, hut, ↓reduceIte]; omega
          rw [hcd]
          refine (ih u (extra + 1) hu (fun _ => hlen)).trans_eq ?_
          rw [hpsi_dec, hzpow_dec]; simp only [B]; ring
        · have hlt : u.length < d := lt_of_le_of_ne hu hlen
          have he0 : extra = 0 := by
            by_contra hne; exact hlen (hextra (Nat.pos_of_ne_zero hne))
          have hchild : ∀ b : Bool,
              (ffoWalkTree n d T (u ++ [b]) 0).pointwiseErr (firstOne n) x ≤ 2 * B := fun b => by
            have hlen_b : (u ++ [b]).length ≤ d := by simp; omega
            have hb_ne : u ++ [b] ≠ tgt := fun h => hpre (h ▸ List.prefix_append u [b])
            have hpsi_b : walkPsi tgt (u ++ [b]) 0 = ψ - 1 := by
              simp only [ψ, walkPsi, hut, hb_ne, ↓reduceIte, lcpLen_append_of_not_prefix hpre b,
                he0, List.length_append, List.length_singleton]
              omega
            refine (ih (u ++ [b]) 0 hlen_b (by omega)).trans_eq ?_
            rw [hpsi_b, hzpow_dec]; simp only [B]; ring
          by_cases hmid : intervalMid d u ≤ n
          · have hcd : cDown = noisyZeroTest (intervalMid d u)
                (ffoWalkTree n d T (u ++ [true]) 0) (ffoWalkTree n d T (u ++ [false]) 0) := by
              simp [cDown, hlen, hmid]
            rw [hcd, noisyZeroTest_pointwiseErr]
            have h1 := hchild true
            have h2 := hchild false
            split_ifs <;> linarith
          · have hcd : cDown = ffoWalkTree n d T (u ++ [false]) 0 := by simp [cDown, hlen, hmid]
            rw [hcd]; exact hchild false
      have hnot_range : ¬(intervalLo d u ≤ targetIdx x ∧ targetIdx x < intervalHi d u) :=
        fun hr => hpre ((prefix_natToBits_iff htgt_lt hu).mpr hr)
      rw [ffoWalkTree]
      by_cases hlo_le_n : intervalLo d u ≤ n
      · simp only [hlo_le_n, ↓reduceIte]
        by_cases hlt_lo : targetIdx x < intervalLo d u
        · -- `x` has a `1` in `[0, lo)`, so `noisyZeroTest lo` rejects with prob `15/16`!
          have hlo_nz : ¬∀ j : Fin n, j.val < intervalLo d u → x j = 0 := fun hz => by
            have := (prefix_all_zero_iff_le_targetIdx x (intervalLo d u) hlo_le_n).mp hz
            omega
          by_cases hhi_le_n : intervalHi d u ≤ n
          · simp only [hhi_le_n, ↓reduceIte]
            rw [noisyZeroTest_pointwiseErr]
            simp only [hlo_nz, ↓reduceIte]
            rw [noisyZeroTest_pointwiseErr]
            have hmid_le :
                (if ∀ j : Fin n, j.val < intervalHi d u → x j = 0 then (1 : ℝ) else 1 / 16) *
                    (ffoWalkTree n d T (stepUp u extra).1 (stepUp u extra).2).pointwiseErr
                      (firstOne n) x +
                  (1 - if ∀ j : Fin n, j.val < intervalHi d u → x j = 0 then (1 : ℝ) else 1 / 16) *
                    cDown.pointwiseErr (firstOne n) x ≤ 2 * B := by
              split_ifs <;> linarith
            calc
              (1 / 16 : ℝ) *
                  ((if ∀ j : Fin n, j.val < intervalHi d u → x j = 0 then (1 : ℝ) else 1 / 16) *
                      (ffoWalkTree n d T (stepUp u extra).1 (stepUp u extra).2).pointwiseErr
                        (firstOne n) x +
                    (1 - if ∀ j : Fin n, j.val < intervalHi d u → x j = 0
                      then (1 : ℝ) else 1 / 16) *
                      cDown.pointwiseErr (firstOne n) x) +
                (1 - 1 / 16 : ℝ) *
                  (ffoWalkTree n d T (stepUp u extra).1 (stepUp u extra).2).pointwiseErr
                    (firstOne n) x
                ≤ (1 / 16 : ℝ) * (2 * B) + (15 / 16 : ℝ) * ((1 / 2 : ℝ) * B) := by linarith
              _ ≤ (11 / 16 : ℝ) * B := by linarith
              _ = (2 : ℝ) ^ ((d : ℤ) - ψ) * (11 / 16 : ℝ) ^ (T + 1) := by
                    simp only [B, pow_succ]; ring
          · simp only [hhi_le_n, ↓reduceIte]
            rw [noisyZeroTest_pointwiseErr]
            simp only [hlo_nz, ↓reduceIte]
            calc
              (1 / 16 : ℝ) * cDown.pointwiseErr (firstOne n) x +
                (1 - 1 / 16 : ℝ) *
                  (ffoWalkTree n d T (stepUp u extra).1 (stepUp u extra).2).pointwiseErr
                    (firstOne n) x
                ≤ (1 / 16 : ℝ) * (2 * B) + (15 / 16 : ℝ) * ((1 / 2 : ℝ) * B) := by linarith
              _ ≤ (11 / 16 : ℝ) * B := by linarith
              _ = (2 : ℝ) ^ ((d : ℤ) - ψ) * (11 / 16 : ℝ) ^ (T + 1) := by
                    simp only [B, pow_succ]; ring
        · -- `intervalHi d u ≤ targetIdx x ≤ n`, so `noisyZeroTest hi` returns `cUp` w.p. `1`!
          have hhi_le_tgt : intervalHi d u ≤ targetIdx x := by omega
          have hhi_le_n : intervalHi d u ≤ n := hhi_le_tgt.trans (targetIdx_le x)
          have hhi_zero : ∀ j : Fin n, j.val < intervalHi d u → x j = 0 :=
            (prefix_all_zero_iff_le_targetIdx x (intervalHi d u) hhi_le_n).mpr hhi_le_tgt
          have hhi_t : (∀ j : Fin n, j.val < intervalHi d u → x j = 0) ↔ True :=
            iff_true_intro hhi_zero
          simp only [hhi_le_n, ↓reduceIte]
          rw [noisyZeroTest_pointwiseErr, noisyZeroTest_pointwiseErr]
          simp only [hhi_t, ↓reduceIte, sub_self, zero_mul, add_zero, one_mul]
          have heq :
              (if ∀ j : Fin n, j.val < intervalLo d u → x j = 0 then (1 : ℝ) else 1 / 16) *
                  (ffoWalkTree n d T (stepUp u extra).1 (stepUp u extra).2).pointwiseErr
                    (firstOne n) x +
                (1 - if ∀ j : Fin n, j.val < intervalLo d u → x j = 0 then (1 : ℝ) else 1 / 16) *
                  (ffoWalkTree n d T (stepUp u extra).1 (stepUp u extra).2).pointwiseErr
                    (firstOne n) x =
                (ffoWalkTree n d T (stepUp u extra).1 (stepUp u extra).2).pointwiseErr
                  (firstOne n) x := by ring
          rw [heq]
          calc
            (ffoWalkTree n d T (stepUp u extra).1 (stepUp u extra).2).pointwiseErr (firstOne n) x
              ≤ (1 / 2 : ℝ) * B := hup_good
            _ ≤ (11 / 16 : ℝ) * B := by linarith
            _ = (2 : ℝ) ^ ((d : ℤ) - ψ) * (11 / 16 : ℝ) ^ (T + 1) := by
                  simp only [B, pow_succ]; ring
      · simp only [hlo_le_n, ↓reduceIte]
        calc
          (ffoWalkTree n d T (stepUp u extra).1 (stepUp u extra).2).pointwiseErr (firstOne n) x
            ≤ (1 / 2 : ℝ) * B := hup_good
          _ ≤ (11 / 16 : ℝ) * B := by linarith
          _ = (2 : ℝ) ^ ((d : ℤ) - ψ) * (11 / 16 : ℝ) ^ (T + 1) := by
                simp only [B, pow_succ]; ring

/-- **Lemma (`lemma:amplification_trick`)**: For every `n : ℕ` and every `α ∈ (0, 1]`,
`R_α(FFO_n) ≤ 24 * (log₂(n + 2) + log₂(1 / α) + 3)`. -/
theorem amplification_trick (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (randComplexity α (firstOne n) : ℝ) ≤
      24 * (Real.logb 2 (n + 2 : ℝ) + Real.logb 2 (1 / α) + 3) := by
  let d : ℕ := Nat.clog 2 (n + 1)
  have hd : n + 1 ≤ 2 ^ d := Nat.le_pow_clog (by norm_num) (n + 1)
  let kα : ℕ := Nat.ceil (Real.logb 2 (1 / α))
  let T : ℕ := 2 * (d + kα + 1)
  let cT := ffoWalkTree n d T [] 0
  have hcomp : cT.Computes α (firstOne n) := by
    rw [RandParityTree.computes_iff]
    intro x
    have hpsi0 : walkPsi (natToBits d (targetIdx x)) [] 0 = 0 := by
      simp only [walkPsi, lcpLen, List.length_nil, add_zero, Nat.cast_zero]
      split_ifs <;> norm_num
    have herr := ffoWalkTree_pointwiseErr_le hd x T [] 0 (by simp) (by omega)
    rw [hpsi0, sub_zero, zpow_natCast] at herr
    have hsq : ((11 / 16 : ℝ) ^ 2) ≤ (1 / 2 : ℝ) := by norm_num
    have hpow : (11 / 16 : ℝ) ^ T ≤ (1 / 2 : ℝ) ^ (d + kα + 1) := by
      rw [show T = 2 * (d + kα + 1) from rfl, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hsq _
    have hkα : Real.logb 2 (1 / α) ≤ (kα : ℝ) := Nat.le_ceil _
    have h2k : 1 / α ≤ (2 : ℝ) ^ kα := by
      have h1 : (2 : ℝ) ^ Real.logb 2 (1 / α) = 1 / α :=
        Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
      rw [← h1, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hkα
    have hbound : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (d + kα + 1) ≤ α := by
      have hsimp : (2 : ℝ) ^ d * (1 / 2 : ℝ) ^ (d + kα + 1) = ((2 : ℝ) ^ kα * 2)⁻¹ := by
        rw [one_div, inv_pow, pow_add, pow_add, pow_one]
        field_simp
      rw [hsimp]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ kα * 2 := by positivity
      rw [inv_le_comm₀ hpos hα0]
      have h1 : α⁻¹ = 1 / α := by rw [one_div]
      rw [h1]
      linarith
    exact herr.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans hbound)
  have hd_le : (randComplexity α (firstOne n) : ℝ) ≤ (12 * T : ℝ) := by
    have h1 : randComplexity α (firstOne n) ≤ cT.depth := randComplexity_le_depth hcomp
    have h2 : cT.depth ≤ 12 * T := depth_ffoWalkTree_le n d T [] 0
    exact_mod_cast h1.trans h2
  -- Bound `d ≤ log₂(n + 2) + 1` and `kα ≤ log₂(1 / α) + 1`
  have hd_log : (d : ℝ) ≤ Real.logb 2 (n + 2 : ℝ) + 1 := by
    by_cases hn0 : n = 0
    · subst hn0
      have hd0 : d = 0 := by simp [d]
      rw [hd0]; simp only [Nat.cast_zero, zero_add]
      have hlog : 0 ≤ Real.logb 2 (2 : ℝ) := Real.logb_nonneg (by norm_num) (by norm_num)
      linarith
    · have hprev : 2 ^ (d - 1) < n + 1 := by
        have hdpos : 0 < d := Nat.clog_pos (by norm_num) (by omega)
        by_contra! hge
        have hle := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hge
        omega
      have hlt : (2 : ℝ) ^ (d - 1) ≤ (n + 2 : ℝ) := by
        have : (2 ^ (d - 1) : ℕ) ≤ n + 2 := by omega
        exact_mod_cast this
      have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hlt
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
      have hsub : ((d - 1 : ℕ) : ℝ) ≥ (d : ℝ) - 1 := by
        cases d with
        | zero => norm_num
        | succ m => push_cast; linarith
      linarith
  have hkα_log : (kα : ℝ) ≤ Real.logb 2 (1 / α) + 1 := by
    have hnn : 0 ≤ Real.logb 2 (1 / α) :=
      Real.logb_nonneg (by norm_num) ((one_le_div hα0).mpr hα1)
    exact (Nat.ceil_lt_add_one hnn).le
  have hT_eq : (12 * T : ℝ) = 24 * ((d : ℝ) + (kα : ℝ) + 1) := by
    simp only [T]; push_cast; ring
  linarith

end FirstOneSearch

end Papers.arxiv_2412_06552
