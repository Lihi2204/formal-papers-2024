module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxime Flin, Parth Mittal, "$(\Delta + 1)$
   Vertex Coloring in $O(n)$ Communication", arXiv:2404.19081, https://arxiv.org/abs/2404.19081.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_19081.Defs
import Papers.arxiv_2404_19081.Prelims
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Algorithm 1: The $O(n \log \Delta)$ Expected-Communication Protocol

This module formalizes Section 4.1 (`main.tex:869-941`) of Flin and Mittal (2024):

* **Algorithm 1 (`alg:easy`, `main.tex:875-894`)**: `algEasy`, a zero-error public-coin protocol
  that samples a uniformly random vertex ordering `π : Equiv.Perm (Fin n)` and, for each vertex
  `v` in order, repeatedly tests uniformly random colors from `Fin (Δ + 1)` (2 bits per trial)
  until finding one unused by already-colored neighbors in both Alice's and Bob's graphs.
* **Remark 4.2 (`rem:non-disj`, `main.tex:937-940`)**: `algEasy_zeroError`, showing `algEasy` is
  zero-error even when Alice's and Bob's edge sets overlap (`ValidGraphOverlap`).
* **Lemma 4.1 (`lem:easy-alg`, `main.tex:896-935`)**: `lem_easy_alg_harmonic` and `lem_easy_alg`,
  showing expected communication is at most $2 n H_{\Delta + 1} = O(n \log \Delta)$.
-/

public section

namespace Papers.arxiv_2404_19081

open Cslib Cslib.Communication Cslib.Probability Finset
open scoped ENNReal

/-! ### `PMF` Expectation Helpers and Independent Vector Products -/

private theorem tsum_pmf_bind_mul {α β : Type*} (p : PMF α) (f : α → PMF β) (g : β → ℝ≥0∞) :
    ∑' b, p.bind f b * g b = ∑' a, p a * ∑' b, f a b * g b := by
  calc ∑' b, p.bind f b * g b
      = ∑' b, (∑' a, p a * f a b) * g b := by simp only [PMF.bind_apply]
    _ = ∑' b, ∑' a, p a * (f a b * g b) := by
        refine tsum_congr fun b => ?_
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun a => mul_assoc _ _ _
    _ = ∑' a, ∑' b, p a * (f a b * g b) := tsum_comm
    _ = ∑' a, p a * ∑' b, f a b * g b := tsum_congr fun _ => ENNReal.tsum_mul_left

private theorem tsum_pmf_map_mul {α β : Type*} (p : PMF α) (f : α → β) (g : β → ℝ≥0∞) :
    ∑' b, p.map f b * g b = ∑' a, p a * g (f a) := by
  classical
  simp only [PMF.map_apply]
  have h1 : ∀ b, (∑' a, if b = f a then p a else 0) * g b =
      ∑' a, (if b = f a then p a * g (f a) else 0) := by
    intro b
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun a => ?_
    split_ifs with h
    · subst h; rfl
    · simp
  simp_rw [h1]
  rw [tsum_comm]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (f a)]
  · simp
  · intro b hb; simp [hb]

private theorem tsum_pmf_const {α : Type*} (p : PMF α) (c : ℝ≥0∞) :
    ∑' a, p a * c = c := by
  rw [ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private theorem tsum_pmf_congr_support {α : Type*} (p : PMF α) {f g : α → ℝ≥0∞}
    (h : ∀ a ∈ p.support, f a = g a) :
    ∑' a, p a * f a = ∑' a, p a * g a := by
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [(PMF.apply_eq_zero_iff p a).mpr ha, zero_mul, zero_mul]

/-- Independent `n`-fold product distribution on `Fin n → α`, built via `Fin.snoc` without
requiring `[Fintype α]`. -/
private noncomputable def pmfVec {α : Type*} (p : PMF α) : (n : ℕ) → PMF (Fin n → α)
  | 0 => PMF.pure Fin.elim0
  | n + 1 => (pmfVec p n).bind fun xs => p.map fun x => Fin.snoc xs x

private theorem mem_support_pmfVec {α : Type*} (p : PMF α) :
    ∀ {n : ℕ} (v : Fin n → α), v ∈ (pmfVec p n).support → ∀ i : Fin n, v i ∈ p.support
  | 0, _, _, i => Fin.elim0 i
  | n + 1, v, hv, i => by
      simp only [pmfVec, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hv
      obtain ⟨xs, hxs, x, hx, rfl⟩ := hv
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hx
      · simpa using mem_support_pmfVec p xs hxs j

/-! ### Discrete Coupon-Collector Color Stream (`PMF (List (Fin (Δ + 1)))`) -/

/-- Geometric distribution on `ℕ` with failure probability `q < 1`: mass `q ^ j * (1 - q)`. -/
private noncomputable def geomPMF (q : ℝ≥0∞) (hq : q < 1) : PMF ℕ :=
  ⟨fun j => q ^ j * (1 - q), by
    have h1 : (1 - q) ≠ 0 := (tsub_pos_of_lt hq).ne'
    have h2 : (1 - q) ≠ ⊤ := ne_top_of_lt (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top)
    have hsum : ∑' j : ℕ, q ^ j * (1 - q) = 1 := by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.inv_mul_cancel h1 h2]
    have h := (CompleteLattice.summable (f := fun j : ℕ => q ^ j * (1 - q))).hasSum
    rwa [hsum] at h⟩

private theorem geomPMF_apply (q : ℝ≥0∞) (hq : q < 1) (j : ℕ) :
    geomPMF q hq j = q ^ j * (1 - q) := rfl

private theorem tsum_ite_lt (f : ℕ → ℝ≥0∞) (k : ℕ) :
    ∑' j : ℕ, (if k < j then f j else 0) = ∑' d : ℕ, f (k + 1 + d) := by
  symm
  have hinj : Function.Injective (fun d : ℕ => k + 1 + d) := fun a b h => by dsimp only at h; omega
  have h1 : ∑' d : ℕ, f (k + 1 + d) =
      ∑' d : ℕ, (if k < k + 1 + d then f (k + 1 + d) else 0) :=
    tsum_congr fun d => by split_ifs with h <;> [rfl; omega]
  rw [h1]
  refine Function.Injective.tsum_eq (α := ℝ≥0∞) (f := fun j => if k < j then f j else 0)
    hinj fun j hj => ?_
  have hlt : k < j := by
    by_contra h
    exact hj (by simp [h])
  exact ⟨j - (k + 1), by dsimp only; omega⟩

private theorem geomPMF_expect (q : ℝ≥0∞) (hq : q < 1) :
    ∑' j : ℕ, geomPMF q hq j * (j : ℝ≥0∞) = q * (1 - q)⁻¹ := by
  have hnat (j : ℕ) : (j : ℝ≥0∞) = ∑' k : ℕ, if k < j then (1 : ℝ≥0∞) else 0 := by
    rw [tsum_eq_sum (s := range j) fun k hk => ite_eq_right (by simpa [mem_range] using hk)]
    rw [sum_congr rfl fun k hk => ite_eq_left (mem_range.mp hk)]
    simp
  have h1 : (1 - q) ≠ 0 := (tsub_pos_of_lt hq).ne'
  have h2 : (1 - q) ≠ ⊤ := ne_top_of_lt (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top)
  have hgeom : ∑' d : ℕ, q ^ d * (1 - q) = 1 := by
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.inv_mul_cancel h1 h2]
  calc ∑' j : ℕ, geomPMF q hq j * (j : ℝ≥0∞)
      = ∑' j : ℕ, ∑' k : ℕ, if k < j then q ^ j * (1 - q) else 0 := by
        refine tsum_congr fun j => ?_
        rw [hnat j, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun k => by split_ifs <;> simp [geomPMF_apply]
    _ = ∑' k : ℕ, ∑' j : ℕ, if k < j then q ^ j * (1 - q) else 0 := tsum_comm
    _ = ∑' k : ℕ, ∑' d : ℕ, q ^ (k + 1 + d) * (1 - q) :=
        tsum_congr fun k => tsum_ite_lt (fun j => q ^ j * (1 - q)) k
    _ = ∑' k : ℕ, q ^ (k + 1) := by
        refine tsum_congr fun k => ?_
        have hfac : ∀ d, q ^ (k + 1 + d) * (1 - q) = q ^ (k + 1) * (q ^ d * (1 - q)) :=
          fun d => by rw [pow_add, mul_assoc]
        simp_rw [hfac, ENNReal.tsum_mul_left, hgeom, mul_one]
    _ = q * ∑' k : ℕ, q ^ k := by
        simp_rw [pow_succ', ENNReal.tsum_mul_left]
    _ = q * (1 - q)⁻¹ := by rw [ENNReal.tsum_geometric]

/-- `j` independent uniform draws from a nonempty finset `s`. -/
private noncomputable def uniformListPMF {α : Type*} (s : Finset α) (hs : s.Nonempty) :
    ℕ → PMF (List α)
  | 0 => PMF.pure []
  | j + 1 => (PMF.uniformOfFinset s hs).bind fun a =>
      (uniformListPMF s hs j).map fun l => a :: l

private theorem mem_support_uniformListPMF {α : Type*} (s : Finset α) (hs : s.Nonempty) :
    ∀ (j : ℕ) (l : List α), l ∈ (uniformListPMF s hs j).support →
      l.length = j ∧ ∀ a ∈ l, a ∈ s
  | 0, l, hl => by
      simp only [uniformListPMF, PMF.support_pure, Set.mem_singleton_iff] at hl
      subst hl
      exact ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
  | j + 1, l, hl => by
      simp only [uniformListPMF, PMF.mem_support_bind_iff, PMF.mem_support_map_iff,
        PMF.mem_support_uniformOfFinset_iff] at hl
      obtain ⟨a, ha, rest, hrest, rfl⟩ := hl
      obtain ⟨hlen, hmem⟩ := mem_support_uniformListPMF s hs j rest hrest
      refine ⟨by simp [hlen], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact hmem x hx'

private theorem card_sdiff_insert_lt {α : Type*} [DecidableEq α] [Fintype α]
    (seen : Finset α) {c : α} (hc : c ∈ (univ \ seen)) :
    (univ \ insert c seen).card < (univ \ seen).card := by
  refine card_lt_card ?_
  rw [ssubset_iff_of_subset]
  · exact ⟨c, hc, by simp⟩
  · intro x hx
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, not_or] at hx ⊢
    exact hx.2

/-- Recursive discrete `PMF` generating the exact coupon-collector prefix of i.i.d. uniform draws
from `Fin (Δ + 1)` stopped at the first moment all `Δ + 1` colors have appeared, starting after
already having seen the set `seen`. -/
private noncomputable def couponListPMF (Δ : ℕ) (seen : Finset (Fin (Δ + 1))) :
    PMF (List (Fin (Δ + 1))) :=
  if hr : (univ \ seen).Nonempty then
    let r := (univ \ seen).card
    have hr_pos : 0 < r := Finset.card_pos.mpr hr
    have hr_le : r ≤ Δ + 1 := by
      calc r ≤ (univ : Finset (Fin (Δ + 1))).card := card_le_univ _
        _ = Δ + 1 := by simp
    let q : ℝ≥0∞ := ((Δ + 1 - r : ℕ) : ℝ≥0∞) / ((Δ + 1 : ℕ) : ℝ≥0∞)
    have hq : q < 1 := by
      rw [ENNReal.div_lt_iff (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero Δ)))
        (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
      exact Nat.cast_lt.mpr (by omega)
    let prefixPMF : ℕ → PMF (List (Fin (Δ + 1))) := fun j =>
      if hs : seen.Nonempty then uniformListPMF seen hs j else PMF.pure []
    have : Nonempty (univ \ seen : Finset (Fin (Δ + 1))) := hr.coe_sort
    (geomPMF q hq).bind fun j =>
      (prefixPMF j).bind fun pre =>
        (PMF.uniformOfFintype (univ \ seen : Finset (Fin (Δ + 1)))).bind fun c =>
          (couponListPMF Δ (insert c.1 seen)).map fun rest =>
            pre ++ c.1 :: rest
  else
    PMF.pure []
termination_by (univ \ seen).card
decreasing_by exact card_sdiff_insert_lt seen c.2

private theorem mem_support_couponListPMF_aux (Δ : ℕ) :
    ∀ (m : ℕ) (seen : Finset (Fin (Δ + 1))), (univ \ seen).card = m →
      ∀ L ∈ (couponListPMF Δ seen).support, ∀ c : Fin (Δ + 1), c ∈ seen ∨ c ∈ L := by
  intro m
  induction m with
  | zero =>
      intro seen hm _ _ c
      left
      by_contra hc
      have : 0 < (univ \ seen).card := Finset.card_pos.mpr ⟨c, mem_sdiff.mpr ⟨mem_univ c, hc⟩⟩
      omega
  | succ m ih =>
      intro seen hm L hL c
      have hr : (univ \ seen).Nonempty := Finset.card_pos.mp (by omega)
      rw [couponListPMF, dite_eq_left hr] at hL
      simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hL
      obtain ⟨_, _, pre, _, cNew, _, rest, hrest, rfl⟩ := hL
      have hcard_ins : (univ \ insert cNew.1 seen).card = m := by
        have hsub : univ \ insert cNew.1 seen = (univ \ seen).erase cNew.1 := by
          ext x; simp
        rw [hsub, card_erase_of_mem cNew.2, hm, Nat.add_sub_cancel]
      rcases ih (insert cNew.1 seen) hcard_ins rest hrest c with hmem | hmem
      · rcases mem_insert.mp hmem with rfl | hseen
        · right; simp
        · left; exact hseen
      · right; simp [hmem]

private theorem mem_support_couponListPMF_empty (Δ : ℕ) {L : List (Fin (Δ + 1))}
    (hL : L ∈ (couponListPMF Δ ∅).support) (c : Fin (Δ + 1)) : c ∈ L := by
  rcases mem_support_couponListPMF_aux Δ _ ∅ rfl L hL c with h | h
  · exact absurd h (notMem_empty c)
  · exact h

/-- Number of elements inspected in `L` until (and including) the first color in `A`. -/
private def numTrials {Δ : ℕ} (A : Finset (Fin (Δ + 1))) : List (Fin (Δ + 1)) → ℕ
  | [] => 0
  | c :: rest => if c ∈ A then 1 else 1 + numTrials A rest

private theorem numTrials_append_of_disjoint {Δ : ℕ} (A : Finset (Fin (Δ + 1)))
    (pre : List (Fin (Δ + 1))) (hpre : ∀ x ∈ pre, x ∉ A)
    (c : Fin (Δ + 1)) (rest : List (Fin (Δ + 1))) :
    numTrials A (pre ++ c :: rest) =
      pre.length + if c ∈ A then 1 else 1 + numTrials A rest := by
  induction pre with
  | nil => simp [numTrials]
  | cons a l ih =>
      have ha : a ∉ A := hpre a (List.mem_cons_self ..)
      have hl : ∀ x ∈ l, x ∉ A := fun x hx => hpre x (List.mem_cons_of_mem a hx)
      simp only [List.cons_append, numTrials, ha, ↓reduceIte, List.length_cons, ih hl]
      omega

private theorem expected_numTrials_couponListPMF_aux (Δ : ℕ) :
    ∀ (r : ℕ) (seen A : Finset (Fin (Δ + 1))), (univ \ seen).card = r →
      A.Nonempty → Disjoint seen A →
      ∑' L, couponListPMF Δ seen L * (numTrials A L : ℝ≥0∞) =
        ((Δ + 1 : ℕ) : ℝ≥0∞) / (A.card : ℝ≥0∞) := by
  intro r
  induction r with
  | zero =>
      intro seen A hr hA hdisj
      obtain ⟨a, ha⟩ := hA
      have ha_not : a ∉ seen := Finset.disjoint_right.mp hdisj ha
      have : 0 < (univ \ seen).card := Finset.card_pos.mpr ⟨a, mem_sdiff.mpr ⟨mem_univ a, ha_not⟩⟩
      omega
  | succ r ih =>
      intro seen A hr_eq hA hdisj
      have hA_sub : A ⊆ univ \ seen := fun a ha =>
        mem_sdiff.mpr ⟨mem_univ a, Finset.disjoint_right.mp hdisj ha⟩
      have hk_pos : 0 < A.card := Finset.card_pos.mpr hA
      have hk_le : A.card ≤ r + 1 := hr_eq ▸ card_le_card hA_sub
      have hr_le : r + 1 ≤ Δ + 1 := by
        calc r + 1 = (univ \ seen).card := hr_eq.symm
          _ ≤ (univ : Finset (Fin (Δ + 1))).card := card_le_univ _
          _ = Δ + 1 := by simp
      have hr : (univ \ seen).Nonempty := Finset.card_pos.mp (by omega)
      let m : ℕ := Δ + 1
      let k : ℕ := A.card
      let q : ℝ≥0∞ := ((m - (r + 1) : ℕ) : ℝ≥0∞) / (m : ℝ≥0∞)
      have hq : q < 1 := by
        rw [ENNReal.div_lt_iff (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
          (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
        exact Nat.cast_lt.mpr (by omega)
      let prefixPMF : ℕ → PMF (List (Fin (Δ + 1))) := fun j =>
        if hs : seen.Nonempty then uniformListPMF seen hs j else PMF.pure []
      have : Nonempty (univ \ seen : Finset (Fin (Δ + 1))) := hr.coe_sort
      rw [couponListPMF, dite_eq_left hr]
      simp only [tsum_pmf_bind_mul, tsum_pmf_map_mul]
      have hinner (pre : List (Fin (Δ + 1))) (hpre : ∀ x ∈ pre, x ∉ A) :
          ∑' c : (univ \ seen : Finset (Fin (Δ + 1))),
            PMF.uniformOfFintype (univ \ seen : Finset (Fin (Δ + 1))) c *
              ∑' rest, couponListPMF Δ (insert c.1 seen) rest *
                (numTrials A (pre ++ c.1 :: rest) : ℝ≥0∞) =
          (pre.length : ℝ≥0∞) + 1 +
            (((r + 1 - k : ℕ) : ℝ≥0∞) / ((r + 1 : ℕ) : ℝ≥0∞)) *
              ((m : ℝ≥0∞) / (k : ℝ≥0∞)) := by
        have hstep_c (c : (univ \ seen : Finset (Fin (Δ + 1)))) :
            ∑' rest, couponListPMF Δ (insert c.1 seen) rest *
              (numTrials A (pre ++ c.1 :: rest) : ℝ≥0∞) =
            (pre.length : ℝ≥0∞) + 1 + if c.1 ∈ A then 0 else (m : ℝ≥0∞) / (k : ℝ≥0∞) := by
          have hrew (rest : List (Fin (Δ + 1))) :
              (numTrials A (pre ++ c.1 :: rest) : ℝ≥0∞) =
                ((pre.length : ℝ≥0∞) + 1) +
                  if c.1 ∈ A then 0 else (numTrials A rest : ℝ≥0∞) := by
            rw [numTrials_append_of_disjoint A pre hpre c.1 rest]
            split_ifs <;> push_cast <;> ring
          simp_rw [hrew, mul_add, tsum_add, tsum_pmf_const]
          congr 1
          split_ifs with hcA
          · simp
          · have hdisj' : Disjoint (insert c.1 seen) A :=
              Finset.disjoint_insert_left.mpr ⟨hcA, hdisj⟩
            have hcard' : (univ \ insert c.1 seen).card = r := by
              have hsub : univ \ insert c.1 seen = (univ \ seen).erase c.1 := by
                ext x; simp
              rw [hsub, card_erase_of_mem c.2, hr_eq, Nat.add_sub_cancel]
            exact ih (insert c.1 seen) A hcard' hA hdisj'
        simp_rw [hstep_c, mul_add, tsum_add, tsum_pmf_const]
        congr 1
        rw [tsum_fintype]
        simp_rw [PMF.uniformOfFintype_apply, Fintype.card_coe, hr_eq]
        rw [← mul_sum]
        have hsum_ite :
            ∑ c : (univ \ seen : Finset (Fin (Δ + 1))),
              (if c.1 ∈ A then (0 : ℝ≥0∞) else (m : ℝ≥0∞) / (k : ℝ≥0∞)) =
            ((r + 1 - k : ℕ) : ℝ≥0∞) * ((m : ℝ≥0∞) / (k : ℝ≥0∞)) := by
          have hrew_sum :
              ∑ c : (univ \ seen : Finset (Fin (Δ + 1))),
                (if c.1 ∈ A then (0 : ℝ≥0∞) else (m : ℝ≥0∞) / (k : ℝ≥0∞)) =
              ∑ _c ∈ (univ \ seen).filter (fun x => x ∉ A), ((m : ℝ≥0∞) / (k : ℝ≥0∞)) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
            refine sum_bij (fun c _ => c.1) (fun c hc => ?_) (fun _ _ _ _ h => Subtype.ext h)
              (fun x hx => ?_) (fun _ _ => rfl)
            · exact mem_filter.mpr ⟨c.2, (mem_filter.mp hc).2⟩
            · exact ⟨⟨x, (mem_filter.mp hx).1⟩,
                mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, rfl⟩
          rw [hrew_sum, sum_const, nsmul_eq_mul]
          have hcard_filt : ((univ \ seen).filter fun x => x ∉ A).card = r + 1 - k := by
            have heq : (univ \ seen).filter (fun x => x ∉ A) = (univ \ seen) \ A := by
              ext x; simp
            rw [heq, card_sdiff_of_subset hA_sub, hr_eq]
          rw [hcard_filt]
        rw [hsum_ite]
        simp only [div_eq_mul_inv]
        ring
      have hgeom_pre :
          ∑' j : ℕ, geomPMF q hq j *
            ∑' pre, prefixPMF j pre *
              ∑' c : (univ \ seen : Finset (Fin (Δ + 1))),
                PMF.uniformOfFintype (univ \ seen : Finset (Fin (Δ + 1))) c *
                  ∑' rest, couponListPMF Δ (insert c.1 seen) rest *
                    (numTrials A (pre ++ c.1 :: rest) : ℝ≥0∞) =
          ∑' j : ℕ, geomPMF q hq j *
            ((j : ℝ≥0∞) + 1 +
              (((r + 1 - k : ℕ) : ℝ≥0∞) / ((r + 1 : ℕ) : ℝ≥0∞)) *
                ((m : ℝ≥0∞) / (k : ℝ≥0∞))) := by
        refine tsum_pmf_congr_support (geomPMF q hq) fun j hj => ?_
        have hj_pre : ∀ pre ∈ (prefixPMF j).support,
            pre.length = j ∧ ∀ x ∈ pre, x ∉ A := by
          intro pre hpre
          by_cases hs : seen.Nonempty
          · simp only [prefixPMF, dite_eq_left hs] at hpre
            obtain ⟨hlen, hmem⟩ := mem_support_uniformListPMF seen hs j pre hpre
            exact ⟨hlen, fun x hx => Finset.disjoint_left.mp hdisj (hmem x hx)⟩
          · simp only [prefixPMF, dite_eq_right hs, PMF.support_pure, Set.mem_singleton_iff] at hpre
            subst hpre
            have hseen_empty : seen = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
            have hr_full : r + 1 = m := by
              rw [← hr_eq, hseen_empty, sdiff_empty, card_univ, Fintype.card_fin]
            have hq0 : q = 0 := by simp [q, hr_full]
            have hj0 : j = 0 := by
              by_contra hne
              rw [PMF.mem_support_iff, geomPMF_apply, hq0, zero_pow hne, zero_mul] at hj
              exact hj rfl
            exact ⟨hj0.symm, fun _ h => absurd h List.not_mem_nil⟩
        calc ∑' pre, prefixPMF j pre *
              ∑' c : (univ \ seen : Finset (Fin (Δ + 1))),
                PMF.uniformOfFintype (univ \ seen : Finset (Fin (Δ + 1))) c *
                  ∑' rest, couponListPMF Δ (insert c.1 seen) rest *
                    (numTrials A (pre ++ c.1 :: rest) : ℝ≥0∞)
            = ∑' pre, prefixPMF j pre *
                ((j : ℝ≥0∞) + 1 +
                  (((r + 1 - k : ℕ) : ℝ≥0∞) / ((r + 1 : ℕ) : ℝ≥0∞)) *
                    ((m : ℝ≥0∞) / (k : ℝ≥0∞))) := by
              refine tsum_pmf_congr_support (prefixPMF j) fun pre hpre => ?_
              obtain ⟨hlen, hdisj_pre⟩ := hj_pre pre hpre
              rw [hinner pre hdisj_pre, hlen]
          _ = (j : ℝ≥0∞) + 1 +
                (((r + 1 - k : ℕ) : ℝ≥0∞) / ((r + 1 : ℕ) : ℝ≥0∞)) *
                  ((m : ℝ≥0∞) / (k : ℝ≥0∞)) := tsum_pmf_const _ _
      have hmatch :
          ∑' j : ℕ, geomPMF (((Δ + 1 - (univ \ seen).card : ℕ) : ℝ≥0∞) / ((Δ + 1 : ℕ) : ℝ≥0∞))
              (by
                rw [ENNReal.div_lt_iff (Or.inl (Nat.cast_ne_zero.mpr (by omega)))
                  (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
                exact Nat.cast_lt.mpr (by omega)) j *
            ∑' pre, prefixPMF j pre *
              ∑' c : (univ \ seen : Finset (Fin (Δ + 1))),
                PMF.uniformOfFintype (univ \ seen : Finset (Fin (Δ + 1))) c *
                  ∑' rest, couponListPMF Δ (insert c.1 seen) rest *
                    (numTrials A (pre ++ c.1 :: rest) : ℝ≥0∞) =
          ∑' j : ℕ, geomPMF q hq j *
            ∑' pre, prefixPMF j pre *
              ∑' c : (univ \ seen : Finset (Fin (Δ + 1))),
                PMF.uniformOfFintype (univ \ seen : Finset (Fin (Δ + 1))) c *
                  ∑' rest, couponListPMF Δ (insert c.1 seen) rest *
                    (numTrials A (pre ++ c.1 :: rest) : ℝ≥0∞) := by
        refine tsum_congr fun j => ?_
        congr 1
        simp only [geomPMF_apply, q, m, hr_eq]
      change ∑' j : ℕ, geomPMF (((Δ + 1 - (univ \ seen).card : ℕ) : ℝ≥0∞) / ((Δ + 1 : ℕ) : ℝ≥0∞))
          _ j *
        ∑' pre, prefixPMF j pre *
          ∑' c : (univ \ seen : Finset (Fin (Δ + 1))),
            PMF.uniformOfFintype (univ \ seen : Finset (Fin (Δ + 1))) c *
              ∑' rest, couponListPMF Δ (insert c.1 seen) rest *
                (numTrials A (pre ++ c.1 :: rest) : ℝ≥0∞) =
        ((Δ + 1 : ℕ) : ℝ≥0∞) / (A.card : ℝ≥0∞)
      rw [hmatch, hgeom_pre]
      simp_rw [mul_add, tsum_add, tsum_pmf_const, geomPMF_expect q hq]
      have h1sub : 1 - q = ((r + 1 : ℕ) : ℝ≥0∞) / (m : ℝ≥0∞) := by
        refine ENNReal.sub_eq_of_eq_add (ne_top_of_lt (hq.trans ENNReal.one_lt_top)) ?_
        rw [← ENNReal.add_div, ← Nat.cast_add, Nat.add_sub_of_le hr_le,
          ENNReal.div_self (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _)]
      rw [h1sub]
      have hreal_eq :
          (((m - (r + 1) : ℕ) : ℝ) / (m : ℝ)) * (((r + 1 : ℕ) : ℝ) / (m : ℝ))⁻¹ + 1 +
            (((r + 1 - k : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ)) * ((m : ℝ) / (k : ℝ)) =
          (m : ℝ) / (k : ℝ) := by
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hr0 : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_sub hr_le, Nat.cast_sub hk_le]
        field_simp
        ring
      have hof := congrArg ENNReal.ofReal hreal_eq
      have hdiv_cast (a b : ℕ) (hb : 0 < b) :
          ENNReal.ofReal ((a : ℝ) / (b : ℝ)) = (a : ℝ≥0∞) / (b : ℝ≥0∞) := by
        rw [ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hb), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast]
      have hinv_div :
          ENNReal.ofReal ((((r + 1 : ℕ) : ℝ) / (m : ℝ))⁻¹) =
            (((r + 1 : ℕ) : ℝ≥0∞) / (m : ℝ≥0∞))⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (by positivity), hdiv_cast (r + 1) m (by omega)]
      rw [ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_add (by positivity) zero_le_one,
        ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity),
        hdiv_cast (m - (r + 1)) m (by omega), hinv_div, ENNReal.ofReal_one,
        hdiv_cast (r + 1 - k) (r + 1) (by omega), hdiv_cast m k hk_pos] at hof
      exact hof

private theorem expected_numTrials_couponListPMF (Δ : ℕ) (A : Finset (Fin (Δ + 1)))
    (hA : A.Nonempty) :
    ∑' L, couponListPMF Δ ∅ L * (numTrials A L : ℝ≥0∞) =
      ((Δ + 1 : ℕ) : ℝ≥0∞) / (A.card : ℝ≥0∞) :=
  expected_numTrials_couponListPMF_aux Δ _ ∅ A rfl hA (Finset.disjoint_empty_left A)

/-! ### Algorithm 1 (`alg:easy`, `main.tex:875-894`) -/

/-- Available colors for vertex `v` given ordering `π` and already-assigned colors `col` on
predecessors in `G_A ⊔ G_B`. -/
private noncomputable def availColors {n Δ : ℕ} (G_A G_B : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) (v : Fin n) (col : Fin n → Fin (Δ + 1)) :
    Finset (Fin (Δ + 1)) := by
  classical
  exact univ \ ((((G_A ⊔ G_B).neighborFinset v).filter fun u => π u < π v).image col)

private theorem mem_availColors_iff {n Δ : ℕ} (G_A G_B : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) (v : Fin n) (col : Fin n → Fin (Δ + 1)) (c : Fin (Δ + 1)) :
    c ∈ availColors G_A G_B π v col ↔
      ¬(∃ u, π u < π v ∧ G_A.Adj u v ∧ col u = c) ∧
      ¬(∃ u, π u < π v ∧ G_B.Adj u v ∧ col u = c) := by
  classical
  simp only [availColors, mem_sdiff, mem_univ, true_and, mem_image, mem_filter,
    SimpleGraph.mem_neighborFinset, SimpleGraph.sup_adj, not_exists, not_and]
  constructor
  · intro h
    refine ⟨fun u hlt hadj hcol => h u ⟨Or.inl hadj.symm, hlt⟩ hcol,
            fun u hlt hadj hcol => h u ⟨Or.inr hadj.symm, hlt⟩ hcol⟩
  · rintro ⟨hA, hB⟩ u ⟨hadj | hadj, hlt⟩ hcol
    · exact hA u hlt hadj.symm hcol
    · exact hB u hlt hadj.symm hcol

private theorem availSlack_le_card_availColors {n Δ : ℕ} (G_A G_B : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) (v : Fin n) (col : Fin n → Fin (Δ + 1)) :
    availSlack (G_A ⊔ G_B) Δ π v ≤ (availColors G_A G_B π v col).card := by
  classical
  rw [availSlack_eq, availColors, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    predDegree_eq_card_filter]
  exact Nat.sub_le_sub_left card_image_le _

/-- Single-vertex trial loop of Algorithm 1 (`step:one-shot`, `main.tex:882-891`): tests colors
from `L` in order; for each `c`, Alice sends 1 bit (used in `N_A(v)` before `v`?) and Bob sends
1 bit (used in `N_B(v)` before `v`?), stopping as soon as both send `false`. -/
private noncomputable def easyVertexProtocol {n Δ : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n)
    (col : Fin n → Fin (Δ + 1)) :
    List (Fin (Δ + 1)) →
      Protocol (SimpleGraph (Fin n)) (SimpleGraph (Fin n)) (Fin (Δ + 1))
  | [] => Protocol.output ⟨0, Nat.zero_lt_succ Δ⟩
  | c :: rest =>
      let sendA : SimpleGraph (Fin n) → Bool := fun G_A => by
        classical exact decide (∃ u, π u < π v ∧ G_A.Adj u v ∧ col u = c)
      let sendB : SimpleGraph (Fin n) → Bool := fun G_B => by
        classical exact decide (∃ u, π u < π v ∧ G_B.Adj u v ∧ col u = c)
      let recP := easyVertexProtocol π v col rest
      Protocol.alice sendA
        (Protocol.bob sendB (Protocol.output c) recP)
        (Protocol.bob sendB recP recP)

private theorem bitsSent_easyVertexProtocol {n Δ : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n)
    (col : Fin n → Fin (Δ + 1)) (G_A G_B : SimpleGraph (Fin n)) :
    ∀ L : List (Fin (Δ + 1)),
      bitsSent (easyVertexProtocol π v col L) G_A G_B =
        2 * numTrials (availColors G_A G_B π v col) L
  | [] => by simp [easyVertexProtocol, numTrials]
  | c :: rest => by
      classical
      have hA_iff : (decide (∃ u, π u < π v ∧ G_A.Adj u v ∧ col u = c) = false) ↔
          ¬(∃ u, π u < π v ∧ G_A.Adj u v ∧ col u = c) := decide_eq_false_iff_not
      have hB_iff : (decide (∃ u, π u < π v ∧ G_B.Adj u v ∧ col u = c) = false) ↔
          ¬(∃ u, π u < π v ∧ G_B.Adj u v ∧ col u = c) := decide_eq_false_iff_not
      simp only [easyVertexProtocol, bitsSent_alice, numTrials]
      cases hA : decide (∃ u, π u < π v ∧ G_A.Adj u v ∧ col u = c) <;>
        cases hB : decide (∃ u, π u < π v ∧ G_B.Adj u v ∧ col u = c)
      · have hc : c ∈ availColors G_A G_B π v col :=
          (mem_availColors_iff G_A G_B π v col c).mpr ⟨hA_iff.mp hA, hB_iff.mp hB⟩
        simp [hB, hc]
      · have hc : c ∉ availColors G_A G_B π v col := fun h =>
          (mem_availColors_iff G_A G_B π v col c).mp h |>.2 (of_decide_eq_true hB)
        simp only [Bool.cond_false, bitsSent_bob, hB, Bool.cond_true, hc, ↓reduceIte,
          bitsSent_easyVertexProtocol π v col G_A G_B rest]
        omega
      · have hc : c ∉ availColors G_A G_B π v col := fun h =>
          (mem_availColors_iff G_A G_B π v col c).mp h |>.1 (of_decide_eq_true hA)
        simp only [Bool.cond_true, bitsSent_bob, hB, Bool.cond_false, hc, ↓reduceIte,
          bitsSent_easyVertexProtocol π v col G_A G_B rest]
        omega
      · have hc : c ∉ availColors G_A G_B π v col := fun h =>
          (mem_availColors_iff G_A G_B π v col c).mp h |>.1 (of_decide_eq_true hA)
        simp only [Bool.cond_true, bitsSent_bob, hB, hc, ↓reduceIte,
          bitsSent_easyVertexProtocol π v col G_A G_B rest]
        omega

private theorem run_easyVertexProtocol_mem_avail {n Δ : ℕ} (π : Equiv.Perm (Fin n)) (v : Fin n)
    (col : Fin n → Fin (Δ + 1)) (G_A G_B : SimpleGraph (Fin n)) :
    ∀ L : List (Fin (Δ + 1)), (∃ c ∈ L, c ∈ availColors G_A G_B π v col) →
      (easyVertexProtocol π v col L).run G_A G_B ∈ availColors G_A G_B π v col
  | [], ⟨_, hc, _⟩ => absurd hc List.not_mem_nil
  | c :: rest, ⟨c', hc', hc'A⟩ => by
      classical
      simp only [easyVertexProtocol, Protocol.run_alice]
      cases hA : decide (∃ u, π u < π v ∧ G_A.Adj u v ∧ col u = c) <;>
        cases hB : decide (∃ u, π u < π v ∧ G_B.Adj u v ∧ col u = c)
      · have hc : c ∈ availColors G_A G_B π v col :=
          (mem_availColors_iff G_A G_B π v col c).mpr
            ⟨decide_eq_false_iff_not.mp hA, decide_eq_false_iff_not.mp hB⟩
        simpa [hB] using hc
      · have hc : c ∉ availColors G_A G_B π v col := fun h =>
          (mem_availColors_iff G_A G_B π v col c).mp h |>.2 (of_decide_eq_true hB)
        simp only [Bool.cond_false, Protocol.run_bob, hB, Bool.cond_true]
        rcases List.mem_cons.mp hc' with rfl | hrest
        · exact absurd hc'A hc
        · exact run_easyVertexProtocol_mem_avail π v col G_A G_B rest ⟨c', hrest, hc'A⟩
      · have hc : c ∉ availColors G_A G_B π v col := fun h =>
          (mem_availColors_iff G_A G_B π v col c).mp h |>.1 (of_decide_eq_true hA)
        simp only [Bool.cond_true, Protocol.run_bob, hB, Bool.cond_false]
        rcases List.mem_cons.mp hc' with rfl | hrest
        · exact absurd hc'A hc
        · exact run_easyVertexProtocol_mem_avail π v col G_A G_B rest ⟨c', hrest, hc'A⟩
      · have hc : c ∉ availColors G_A G_B π v col := fun h =>
          (mem_availColors_iff G_A G_B π v col c).mp h |>.1 (of_decide_eq_true hA)
        simp only [Bool.cond_true, Protocol.run_bob, hB]
        rcases List.mem_cons.mp hc' with rfl | hrest
        · exact absurd hc'A hc
        · exact run_easyVertexProtocol_mem_avail π v col G_A G_B rest ⟨c', hrest, hc'A⟩

/-- Prefix of Algorithm 1 coloring the first `k` vertices in order `π` using color lists `Ls`. -/
private noncomputable def easyPrefixProtocol {n Δ : ℕ} (π : Equiv.Perm (Fin n)) :
    (k : ℕ) → k ≤ n → (Fin k → List (Fin (Δ + 1))) →
      Protocol (SimpleGraph (Fin n)) (SimpleGraph (Fin n)) (Fin n → Fin (Δ + 1))
  | 0, _, _ => Protocol.output fun _ => ⟨0, Nat.zero_lt_succ Δ⟩
  | k + 1, hk, Ls =>
      (easyPrefixProtocol π k (Nat.le_of_succ_le hk) (Fin.init Ls)).bind fun col =>
        let v := π.symm ⟨k, hk⟩
        (easyVertexProtocol π v col (Ls (Fin.last k))).map fun c =>
          Function.update col v c

private theorem easyPrefixProtocol_proper {n Δ : ℕ} (π : Equiv.Perm (Fin n))
    (G_A G_B : SimpleGraph (Fin n)) (hvalid : ValidGraphOverlap Δ G_A G_B) :
    ∀ (k : ℕ) (hk : k ≤ n) (Ls : Fin k → List (Fin (Δ + 1))),
      (∀ (j : Fin k) (c : Fin (Δ + 1)), c ∈ Ls j) →
      ∀ u w : Fin n, (π u).1 < k → (π w).1 < k → (G_A ⊔ G_B).Adj u w →
        (easyPrefixProtocol π k hk Ls).run G_A G_B u ≠
          (easyPrefixProtocol π k hk Ls).run G_A G_B w
  | 0, _, _, _, _, _, hu, _, _ => absurd hu (Nat.not_lt_zero _)
  | k + 1, hk, Ls, hLs, u, w, hu, hw, hadj => by
      simp only [easyPrefixProtocol, Protocol.run_bind, Protocol.run_map]
      set col := (easyPrefixProtocol π k (Nat.le_of_succ_le hk) (Fin.init Ls)).run G_A G_B
      set v := π.symm ⟨k, hk⟩
      set c := (easyVertexProtocol π v col (Ls (Fin.last k))).run G_A G_B
      have hv : (π v).1 = k := by simp [v]
      have hc_avail : c ∈ availColors G_A G_B π v col := by
        have hpos : 0 < (availColors G_A G_B π v col).card := by
          have h1 := one_le_availSlack (hvalid.degree_le v) π
          have h2 := availSlack_le_card_availColors G_A G_B π v col
          omega
        obtain ⟨c0, hc0⟩ := Finset.card_pos.mp hpos
        exact run_easyVertexProtocol_mem_avail π v col G_A G_B (Ls (Fin.last k))
          ⟨c0, hLs (Fin.last k) c0, hc0⟩
      have hih := easyPrefixProtocol_proper π G_A G_B hvalid k (Nat.le_of_succ_le hk)
        (Fin.init Ls) (fun j c => hLs j.castSucc c)
      by_cases hu' : (π u).1 < k <;> by_cases hw' : (π w).1 < k
      · have huv : u ≠ v := fun h => by subst h; omega
        have hwv : w ≠ v := fun h => by subst h; omega
        rw [Function.update_of_ne huv, Function.update_of_ne hwv]
        exact hih u w hu' hw' hadj
      · have hwv : w = v := π.injective (Fin.ext (by rw [hv]; omega))
        have huv : u ≠ v := fun h => by subst h; omega
        subst hwv
        rw [Function.update_of_ne huv, Function.update_self]
        intro heq
        have hlt : π u < π v := Fin.lt_def.mpr (by rw [hv]; exact hu')
        obtain ⟨hA, hB⟩ := (mem_availColors_iff G_A G_B π v col c).mp hc_avail
        rcases hadj with hG_A | hG_B
        · exact hA ⟨u, hlt, hG_A, heq⟩
        · exact hB ⟨u, hlt, hG_B, heq⟩
      · have huv : u = v := π.injective (Fin.ext (by rw [hv]; omega))
        have hwv : w ≠ v := fun h => by subst h; omega
        subst huv
        rw [Function.update_self, Function.update_of_ne hwv]
        intro heq
        have hlt : π w < π v := Fin.lt_def.mpr (by rw [hv]; exact hw')
        obtain ⟨hA, hB⟩ := (mem_availColors_iff G_A G_B π v col c).mp hc_avail
        rcases hadj with hG_A | hG_B
        · exact hA ⟨w, hlt, hG_A.symm, heq.symm⟩
        · exact hB ⟨w, hlt, hG_B.symm, heq.symm⟩
      · have huv : u = v := π.injective (Fin.ext (by rw [hv]; omega))
        have hwv : w = v := π.injective (Fin.ext (by rw [hv]; omega))
        subst huv; subst hwv
        exact absurd hadj ((G_A ⊔ G_B).loopless.irrefl _)

/-- **Algorithm 1 (`alg:easy`, `main.tex:875-894`)**: zero-error public-coin protocol for
$(\Delta + 1)$-coloring that samples a uniform random ordering `π : Equiv.Perm (Fin n)` and
independent coupon-collector color streams for each step. -/
noncomputable def algEasy (n Δ : ℕ) :
    PublicCoin (SimpleGraph (Fin n)) (SimpleGraph (Fin n)) (Fin n → Fin (Δ + 1)) :=
  (PMF.uniformOfFintype (Equiv.Perm (Fin n))).bind fun π =>
    (pmfVec (couponListPMF Δ ∅) n).map fun Ls =>
      easyPrefixProtocol π n le_rfl Ls

/-- **Remark 4.2 (`rem:non-disj`, `main.tex:937-940`)**: Algorithm 1 is zero-error for
$(\Delta + 1)$-coloring even when Alice's and Bob's edge sets overlap (`ValidGraphOverlap`). -/
theorem algEasy_zeroError (n Δ : ℕ) :
    ZeroErrorSolves (algEasy n Δ) (ColoringRelOverlap n Δ) := by
  refine ZeroErrorSolves.mk fun p hp G_A _ G_B _ => ?_
  simp only [algEasy, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hp
  obtain ⟨π, _, Ls, hLs, rfl⟩ := hp
  refine ColoringRelOverlap.mk fun hvalid => IsProperColoring.mk fun u w hadj => ?_
  exact easyPrefixProtocol_proper π G_A G_B hvalid n le_rfl Ls
    (fun j c => mem_support_couponListPMF_empty Δ (mem_support_pmfVec _ Ls hLs j) c)
    u w (π u).2 (π w).2 hadj

/-- Specialization of `algEasy_zeroError` to edge-partitioned inputs `ColoringRel`. -/
theorem algEasy_zeroError_partition (n Δ : ℕ) :
    ZeroErrorSolves (algEasy n Δ) (ColoringRel n Δ) := by
  refine ZeroErrorSolves.mk fun p hp G_A _ G_B _ => ?_
  have h := (algEasy_zeroError n Δ).solves hp G_A trivial G_B trivial
  exact ColoringRel.mk fun hvalid => h.proper hvalid.toOverlap

/-! ### Lemma 4.1: Expected Communication Analysis (`lem:easy-alg`, `main.tex:896-935`) -/

private theorem expected_bitsSent_easyPrefix_le {n Δ : ℕ} (π : Equiv.Perm (Fin n))
    (G_A G_B : SimpleGraph (Fin n)) (hvalid : ValidGraphOverlap Δ G_A G_B) :
    ∀ (k : ℕ) (hk : k ≤ n),
      ∑' Ls, pmfVec (couponListPMF Δ ∅) k Ls *
        (bitsSent (easyPrefixProtocol π k hk Ls) G_A G_B : ℝ≥0∞) ≤
      ∑ j : Fin k,
        (2 : ℝ≥0∞) * (((Δ + 1 : ℕ) : ℝ≥0∞) /
          ((availSlack (G_A ⊔ G_B) Δ π (π.symm ⟨j.1, j.2.trans_le hk⟩) : ℕ) : ℝ≥0∞))
  | 0, _ => by
      simp [pmfVec, easyPrefixProtocol]
  | k + 1, hk => by
      simp only [pmfVec, tsum_pmf_bind_mul, tsum_pmf_map_mul]
      let v : Fin n := π.symm ⟨k, hk⟩
      have hstep (xs : Fin k → List (Fin (Δ + 1))) (L : List (Fin (Δ + 1))) :
          (bitsSent (easyPrefixProtocol π (k + 1) hk (Fin.snoc xs L)) G_A G_B : ℝ≥0∞) =
            (bitsSent (easyPrefixProtocol π k (Nat.le_of_succ_le hk) xs) G_A G_B : ℝ≥0∞) +
              (2 : ℝ≥0∞) * (numTrials (availColors G_A G_B π v
                ((easyPrefixProtocol π k (Nat.le_of_succ_le hk) xs).run G_A G_B)) L : ℝ≥0∞) := by
        simp only [easyPrefixProtocol, Fin.init_snoc, Fin.snoc_last, bitsSent_bind, bitsSent_map,
          bitsSent_easyVertexProtocol, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, v]
      simp_rw [hstep, mul_add, tsum_add, tsum_pmf_const]
      have htail (xs : Fin k → List (Fin (Δ + 1))) :
          ∑' L, couponListPMF Δ ∅ L *
              ((2 : ℝ≥0∞) * (numTrials (availColors G_A G_B π v
                ((easyPrefixProtocol π k (Nat.le_of_succ_le hk) xs).run G_A G_B)) L : ℝ≥0∞)) ≤
            (2 : ℝ≥0∞) * (((Δ + 1 : ℕ) : ℝ≥0∞) /
              ((availSlack (G_A ⊔ G_B) Δ π v : ℕ) : ℝ≥0∞)) := by
        set A := availColors G_A G_B π v
          ((easyPrefixProtocol π k (Nat.le_of_succ_le hk) xs).run G_A G_B)
        have hslack_pos : 1 ≤ availSlack (G_A ⊔ G_B) Δ π v :=
          one_le_availSlack (hvalid.degree_le v) π
        have hle_card : availSlack (G_A ⊔ G_B) Δ π v ≤ A.card :=
          availSlack_le_card_availColors G_A G_B π v _
        have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
        have hpull :
            ∑' L, couponListPMF Δ ∅ L * ((2 : ℝ≥0∞) * (numTrials A L : ℝ≥0∞)) =
              (2 : ℝ≥0∞) * ∑' L, couponListPMF Δ ∅ L * (numTrials A L : ℝ≥0∞) := by
          rw [← ENNReal.tsum_mul_left]
          exact tsum_congr fun L => by ring
        rw [hpull, expected_numTrials_couponListPMF Δ A hA_ne]
        exact mul_le_mul_of_nonneg_left
          (ENNReal.div_le_div_left (Nat.cast_le.mpr hle_card) _) zero_le
      have hsum_le :
          ∑' xs, pmfVec (couponListPMF Δ ∅) k xs *
              ((bitsSent (easyPrefixProtocol π k (Nat.le_of_succ_le hk) xs) G_A G_B : ℝ≥0∞) +
                ∑' L, couponListPMF Δ ∅ L * ((2 : ℝ≥0∞) *
                  (numTrials (availColors G_A G_B π v
                    ((easyPrefixProtocol π k (Nat.le_of_succ_le hk) xs).run G_A G_B)) L : ℝ≥0∞))) ≤
          ∑' xs, pmfVec (couponListPMF Δ ∅) k xs *
              ((bitsSent (easyPrefixProtocol π k (Nat.le_of_succ_le hk) xs) G_A G_B : ℝ≥0∞) +
                (2 : ℝ≥0∞) * (((Δ + 1 : ℕ) : ℝ≥0∞) /
                  ((availSlack (G_A ⊔ G_B) Δ π v : ℕ) : ℝ≥0∞))) :=
        tsum_le_tsum fun xs => mul_le_mul_of_nonneg_left (add_le_add_right (htail xs) _) zero_le
      refine hsum_le.trans ?_
      simp_rw [mul_add, tsum_add, tsum_pmf_const]
      rw [Fin.sum_univ_castSucc]
      exact add_le_add_left
        (expected_bitsSent_easyPrefix_le π G_A G_B hvalid k (Nat.le_of_succ_le hk)) _

/-- **Lemma 4.1 (exact harmonic form, `lem:easy-alg`, `main.tex:896-935`)**: Algorithm 1 uses at
most $2 n H_{\Delta + 1}$ bits of communication in expectation on every valid (possibly
overlapping) $(\Delta + 1)$-coloring instance. -/
theorem lem_easy_alg_harmonic {n Δ : ℕ} (G_A G_B : SimpleGraph (Fin n))
    (hvalid : ValidGraphOverlap Δ G_A G_B) :
    expectedBitsSent (algEasy n Δ) G_A G_B ≤
      ENNReal.ofReal (2 * (n : ℝ) * ∑ i ∈ Icc 1 (Δ + 1), (i : ℝ)⁻¹) := by
  set G := G_A ⊔ G_B
  have hpi_bound (π : Equiv.Perm (Fin n)) :
      ∑' Ls, pmfVec (couponListPMF Δ ∅) n Ls *
        (bitsSent (easyPrefixProtocol π n le_rfl Ls) G_A G_B : ℝ≥0∞) ≤
      ENNReal.ofReal (∑ v : Fin n, 2 * ((Δ + 1 : ℕ) : ℝ) / ((availSlack G Δ π v : ℕ) : ℝ)) := by
    have h1 := expected_bitsSent_easyPrefix_le π G_A G_B hvalid n le_rfl
    refine h1.trans (le_of_eq ?_)
    have hreindex :
        ∑ j : Fin n,
          (2 : ℝ≥0∞) * (((Δ + 1 : ℕ) : ℝ≥0∞) /
            ((availSlack G Δ π (π.symm ⟨j.1, j.2⟩) : ℕ) : ℝ≥0∞)) =
        ∑ v : Fin n,
          (2 : ℝ≥0∞) * (((Δ + 1 : ℕ) : ℝ≥0∞) / ((availSlack G Δ π v : ℕ) : ℝ≥0∞)) :=
      Fintype.sum_equiv π.symm _ _ fun j => rfl
    rw [hreindex, ENNReal.ofReal_sum_of_nonneg (fun v _ => by positivity)]
    refine sum_congr rfl fun v _ => ?_
    have hslack_pos : 0 < availSlack G Δ π v :=
      lt_of_lt_of_le Nat.zero_lt_one (one_le_availSlack (hvalid.degree_le v) π)
    rw [mul_div_assoc, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
      ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hslack_pos), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
  have hexp :
      expectedBitsSent (algEasy n Δ) G_A G_B ≤
        ENNReal.ofReal ((1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
          ∑ π : Equiv.Perm (Fin n),
            ∑ v : Fin n, 2 * ((Δ + 1 : ℕ) : ℝ) / ((availSlack G Δ π v : ℕ) : ℝ)) := by
    rw [algEasy, expectedBitsSent_bind_pmf]
    simp_rw [expectedBitsSent_map_pmf]
    have hle :
        ∑' π : Equiv.Perm (Fin n),
          PMF.uniformOfFintype (Equiv.Perm (Fin n)) π *
            ∑' Ls, pmfVec (couponListPMF Δ ∅) n Ls *
              (bitsSent (easyPrefixProtocol π n le_rfl Ls) G_A G_B : ℝ≥0∞) ≤
        ∑' π : Equiv.Perm (Fin n),
          PMF.uniformOfFintype (Equiv.Perm (Fin n)) π *
            ENNReal.ofReal
              (∑ v : Fin n, 2 * ((Δ + 1 : ℕ) : ℝ) / ((availSlack G Δ π v : ℕ) : ℝ)) :=
      tsum_le_tsum fun π => mul_le_mul_of_nonneg_left (hpi_bound π) zero_le
    refine hle.trans (le_of_eq ?_)
    rw [tsum_fintype]
    simp_rw [PMF.uniformOfFintype_apply]
    rw [← mul_sum]
    have hperm_pos : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n)) := by
      rw [Fintype.card_perm, Fintype.card_fin]
      exact Nat.cast_pos.mpr (Nat.factorial_pos n)
    rw [ENNReal.ofReal_mul (by positivity), one_div, ENNReal.ofReal_inv_of_pos hperm_pos,
      ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun π _ => sum_nonneg fun v _ => by positivity]
  refine hexp.trans (ENNReal.ofReal_le_ofReal ?_)
  have hvertex_bound (v : Fin n) :
      (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
          ∑ π : Equiv.Perm (Fin n), 2 * ((Δ + 1 : ℕ) : ℝ) / ((availSlack G Δ π v : ℕ) : ℝ) ≤
        2 * ∑ i ∈ Icc 1 (Δ + 1), (i : ℝ)⁻¹ := by
    have hrew :
        (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
            ∑ π : Equiv.Perm (Fin n), 2 * ((Δ + 1 : ℕ) : ℝ) / ((availSlack G Δ π v : ℕ) : ℝ) =
          (1 / (vertexDegree G v + 1 : ℝ)) *
            ∑ j ∈ range (vertexDegree G v + 1),
              2 * ((Δ + 1 : ℕ) : ℝ) / ((Δ + 1 - j : ℕ) : ℝ) := by
      simpa only [availSlack_eq] using
        avg_predDegree_perm_eq G v (fun j => 2 * ((Δ + 1 : ℕ) : ℝ) / ((Δ + 1 - j : ℕ) : ℝ))
    rw [hrew]
    have hdeg : vertexDegree G v ≤ Δ := hvalid.degree_le v
    have hreindex :
        ∑ j ∈ range (vertexDegree G v + 1), 2 * ((Δ + 1 : ℕ) : ℝ) / ((Δ + 1 - j : ℕ) : ℝ) =
          ∑ i ∈ Icc (Δ + 1 - vertexDegree G v) (Δ + 1),
            2 * ((Δ + 1 : ℕ) : ℝ) / (i : ℝ) := by
      refine sum_bij (fun j _ => Δ + 1 - j) (fun j hj => ?_) (fun a ha b hb hab => ?_)
        (fun i hi => ?_) (fun _ _ => rfl)
      · have := mem_range.mp hj; exact mem_Icc.mpr ⟨by omega, by omega⟩
      · have := mem_range.mp ha; have := mem_range.mp hb; omega
      · have := mem_Icc.mp hi
        exact ⟨Δ + 1 - i, mem_range.mpr (by omega), by omega⟩
    rw [hreindex]
    have havg := prop_avg_antitone_Icc (m := Δ + 1) (r := vertexDegree G v + 1)
      (by omega) (by omega)
      (f := fun i => 2 * ((Δ + 1 : ℕ) : ℝ) / (i : ℝ))
      fun i j hi hij _ => div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hi)
        (Nat.cast_le.mpr hij)
    have hlow : Δ + 1 + 1 - (vertexDegree G v + 1) = Δ + 1 - vertexDegree G v := by omega
    rw [hlow, Nat.cast_add, Nat.cast_one] at havg
    have havg' :
        (1 / ((vertexDegree G v : ℝ) + 1)) *
            ∑ i ∈ Icc (Δ + 1 - vertexDegree G v) (Δ + 1), 2 * ((Δ + 1 : ℕ) : ℝ) / (i : ℝ) ≤
          (1 / ((Δ + 1 : ℕ) : ℝ)) *
            ∑ i ∈ Icc 1 (Δ + 1), 2 * ((Δ + 1 : ℕ) : ℝ) / (i : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using havg
    refine havg'.trans (le_of_eq ?_)
    have hpos : ((Δ + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero Δ)
    simp_rw [div_eq_mul_inv]
    rw [← mul_sum]
    field_simp
  calc (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
          ∑ π : Equiv.Perm (Fin n),
            ∑ v : Fin n, 2 * ((Δ + 1 : ℕ) : ℝ) / ((availSlack G Δ π v : ℕ) : ℝ)
      = ∑ v : Fin n, (1 / (Fintype.card (Equiv.Perm (Fin n)) : ℝ)) *
          ∑ π : Equiv.Perm (Fin n), 2 * ((Δ + 1 : ℕ) : ℝ) / ((availSlack G Δ π v : ℕ) : ℝ) := by
        rw [sum_comm, mul_sum]
    _ ≤ ∑ _v : Fin n, 2 * ∑ i ∈ Icc 1 (Δ + 1), (i : ℝ)⁻¹ := sum_le_sum fun v _ => hvertex_bound v
    _ = 2 * (n : ℝ) * ∑ i ∈ Icc 1 (Δ + 1), (i : ℝ)⁻¹ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Elementary harmonic-number upper bound $H_m \le \ln m + 1$ for $m \ge 1$. -/
theorem harmonic_le_log_add_one {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ Icc 1 m, (i : ℝ)⁻¹ ≤ Real.log (m : ℝ) + 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hmpos
      · simp
      · have hsplit : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
          ext k; simp only [mem_Icc, mem_insert]; omega
        rw [hsplit, sum_insert (by simp)]
        have hih := ih hmpos
        have hstep : (((m + 1 : ℕ) : ℝ))⁻¹ ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
          have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hmpos
          have hm1R : (0 : ℝ) < (m + 1 : ℕ) := by positivity
          have hlog := Real.log_le_sub_one_of_pos (div_pos hmR hm1R)
          rw [Real.log_div hmR.ne' hm1R.ne'] at hlog
          have hrew : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(((m + 1 : ℕ) : ℝ))⁻¹ := by
            push_cast; field_simp; ring
          linarith
        linarith

/-- **Lemma 4.1 (`lem:easy-alg`, `main.tex:896-935`)**: Algorithm 1 uses $O(n \log \Delta)$ bits
of communication in expectation on every valid $(\Delta + 1)$-coloring instance with $\Delta \ge 2$
(even when $E_A$ and $E_B$ overlap). -/
theorem lem_easy_alg :
    ∃ C : ℝ, 0 < C ∧ ∀ (n Δ : ℕ) (G_A G_B : SimpleGraph (Fin n)),
      2 ≤ Δ → ValidGraphOverlap Δ G_A G_B →
      expectedBitsSent (algEasy n Δ) G_A G_B ≤ ENNReal.ofReal (C * (n : ℝ) * Real.log (Δ : ℝ)) := by
  refine ⟨8, by norm_num, fun n Δ G_A G_B hΔ hvalid => ?_⟩
  refine (lem_easy_alg_harmonic G_A G_B hvalid).trans (ENNReal.ofReal_le_ofReal ?_)
  have hH := harmonic_le_log_add_one (m := Δ + 1) (Nat.succ_pos Δ)
  have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogΔ : Real.log 2 ≤ Real.log (Δ : ℝ) :=
    Real.log_le_log zero_lt_two (by exact_mod_cast hΔ)
  have hlog_succ : Real.log ((Δ + 1 : ℕ) : ℝ) ≤ Real.log (2 * (Δ : ℝ)) := by
    refine Real.log_le_log (by positivity) ?_
    have : (Δ + 1 : ℝ) ≤ 2 * (Δ : ℝ) := by
      have : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
      linarith
    exact_mod_cast this
  rw [Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr (by omega))] at hlog_succ
  have hlog_bound : Real.log ((Δ + 1 : ℕ) : ℝ) + 1 ≤ 4 * Real.log (Δ : ℝ) := by
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hbound : ∑ i ∈ Icc 1 (Δ + 1), (i : ℝ)⁻¹ ≤ 4 * Real.log (Δ : ℝ) := hH.trans hlog_bound
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end Papers.arxiv_2404_19081
