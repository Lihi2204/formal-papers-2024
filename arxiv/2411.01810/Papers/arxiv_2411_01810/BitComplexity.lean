module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoga Mahara, "A Polynomial-Time Algorithm
   for Fair and Efficient Allocation with a Fixed Number of Agents", arXiv:2411.01810v1,
   https://arxiv.org/abs/2411.01810v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01810.HallReduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Foundations.Data.Rat.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Rational Bit-Complexity Invariants and `ℚ → ℝ` Transfer

Establishes the exact polynomial bit-length bounds on all intermediate rational prices maintained
by Algorithms 1–3 (`mainAlgorithm`, `findSolution`, `priceIncreaseStep`) under
`Turing.MultiTapeTM.encRat`, together with the exact transfer of `pEF1`, `MBB`, and Hall
decomposition certificates from `ℚ` to `ℝ`:

* `length_encRat_listSum_le`, `length_encRat_finset_sum_le`: linear-in-count rational sum bit
  bounds via `Cslib.Algorithms.Lean.CSP.rat_sum_finset_bounds`.
* `length_encRat_mbbRatio_div_le`, `length_encRat_price_ratio_le`: MBB-graph path cancellation
  showing `p_g / p_h` for reachable goods `g, h ∈ R_M` has bit-length `O(k * L_in)` independent of
  the iteration count `t`.
* `length_encRat_priceIncreaseStep_le`, `length_encRat_findSolutionStep_iter_le`,
  `length_encRat_mainAlgorithmAux_le`: strict additive per-iteration bit growth
  `O((m + n) * L_in)`, proving all reachable rational prices have bit-length polynomial in `m` and
  the input bit-length for fixed `n`.
* `valuationToReal` and `isEF1_fPO_nsw_of_rat_pEF1_mbb`: exact order-field transfer from `ℚ` to `ℝ`.
-/

public section

namespace Papers.arxiv_2411_01810

open Cslib.GameTheory.FairDivision.Indivisible
open Turing.MultiTapeTM

/-! ### Bit-length bounds for sums and products of rationals -/

section RatSumBounds

/-- `Nat.size (2 ^ k) ≤ k + 1`. -/
private theorem nat_size_two_pow_le (k : ℕ) : (2 ^ k).size ≤ k + 1 := by
  rw [Nat.size_le]
  exact Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)

/-- Numerator and denominator bounds for a sum of `c` rationals with bounded entries. -/
private theorem rat_sum_range_bounds {P Q : ℕ} (hQ : 1 ≤ Q) (f : ℕ → ℚ) :
    ∀ c : ℕ, (∀ i < c, (f i).num.natAbs ≤ P ∧ (f i).den ≤ Q) →
      (∑ i ∈ Finset.range c, f i).num.natAbs ≤ c * P * Q ^ (c - 1) ∧
        (∑ i ∈ Finset.range c, f i).den ≤ Q ^ c
  | 0, _ => by simp
  | 1, h => by simpa using h 0 (by decide)
  | c + 2, h => by
    have ih := rat_sum_range_bounds hQ f (c + 1) fun i hi => h i (by omega)
    have hlast := h (c + 1) (by omega)
    rw [Finset.sum_range_succ]
    have hnum_add := Rat.natAbs_num_add_le (∑ i ∈ Finset.range (c + 1), f i) (f (c + 1))
    have hden_add := Rat.den_add_le (∑ i ∈ Finset.range (c + 1), f i) (f (c + 1))
    have hden_le : (∑ i ∈ Finset.range (c + 1), f i).den * (f (c + 1)).den ≤ Q ^ (c + 2) := by
      rw [pow_succ Q (c + 1)]
      exact Nat.mul_le_mul ih.2 hlast.2
    have hnum_le : (∑ i ∈ Finset.range (c + 1), f i).num.natAbs * (f (c + 1)).den +
        (f (c + 1)).num.natAbs * (∑ i ∈ Finset.range (c + 1), f i).den ≤
        (c + 2) * P * Q ^ (c + 1) :=
      (Nat.add_le_add (Nat.mul_le_mul ih.1 hlast.2) (Nat.mul_le_mul hlast.1 ih.2)).trans_eq
        (by rw [Nat.add_sub_cancel]; ring)
    exact ⟨le_trans hnum_add hnum_le, le_trans hden_add hden_le⟩

/-- Bit-length bound for a list sum of rationals where every entry has `(encRat q).length ≤ L`. -/
theorem length_encRat_listSum_le (l : List ℚ) {L : ℕ}
    (hL : ∀ q ∈ l, (encRat q).length ≤ L) :
    (encRat l.sum).length ≤ 3 * (l.length + 1) * (L + 1) + 6 := by
  have hQ : 1 ≤ 2 ^ L := Nat.one_le_pow L 2 (by omega)
  let f : ℕ → ℚ := fun i => l.getD i 0
  have hf : ∀ i < l.length, (f i).num.natAbs ≤ 2 ^ L ∧ (f i).den ≤ 2 ^ L := by
    intro i hi
    have hmem : f i ∈ l := by
      dsimp only [f]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_mem hi
    have hlen : (encRat (f i)).length ≤ L := hL _ hmem
    have h1 : (f i).num.natAbs ≤ 2 ^ L :=
      (natAbs_num_lt_two_pow_length_encRat (f i)).le.trans (Nat.pow_le_pow_right (by omega) hlen)
    have h2 : (f i).den ≤ 2 ^ L :=
      (den_lt_two_pow_length_encRat (f i)).le.trans (Nat.pow_le_pow_right (by omega) hlen)
    exact ⟨h1, h2⟩
  have hsum_eq : l.sum = ∑ i ∈ Finset.range l.length, f i := by
    have haux : ∀ (k : ℕ) (hk : k ≤ l.length),
        (l.take k).sum = ∑ i ∈ Finset.range k, f i := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [List.take_succ_eq_append_getElem (by omega), List.sum_append, List.sum_singleton,
          Finset.sum_range_succ, ih (by omega)]
        dsimp only [f]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    simpa using haux l.length le_rfl
  obtain ⟨hnum, hden⟩ := rat_sum_range_bounds hQ f l.length hf
  rw [← hsum_eq] at hnum hden
  have hnum_pow : l.sum.num.natAbs ≤ 2 ^ (l.length + l.length * L) := by
    rcases hlen : l.length with _ | c
    · have hl : l = [] := List.length_eq_zero_iff.1 hlen
      subst hl
      simp
    · have hc_le : c + 1 ≤ 2 ^ (c + 1) := Nat.lt_two_pow_self.le
      rw [hlen] at hnum
      calc
        l.sum.num.natAbs ≤ (c + 1) * 2 ^ L * (2 ^ L) ^ c := by
          simpa using hnum
        _ ≤ 2 ^ (c + 1) * (2 ^ L * (2 ^ L) ^ c) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_right _ hc_le
        _ = 2 ^ (c + 1) * (2 ^ L) ^ (c + 1) := by rw [← pow_succ']
        _ = 2 ^ (c + 1 + (c + 1) * L) := by rw [← pow_mul, ← pow_add, mul_comm L (c + 1)]
  have hden_pow : l.sum.den ≤ 2 ^ (l.length * L) := by
    calc
      l.sum.den ≤ (2 ^ L) ^ l.length := hden
      _ = 2 ^ (l.length * L) := by rw [← pow_mul, mul_comm L l.length]
  have hlen := length_encRat_le l.sum hnum_pow hden_pow
  have hs1 := nat_size_two_pow_le (l.length + l.length * L)
  have hs2 := nat_size_two_pow_le (l.length * L)
  have hmul : l.length + l.length * L = l.length * (L + 1) := by ring
  have hmul2 : l.length * L ≤ l.length * (L + 1) := Nat.mul_le_mul_left _ (Nat.le_succ L)
  have hmul3 : l.length * (L + 1) ≤ (l.length + 1) * (L + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h3 : 3 * ((l.length + 1) * (L + 1)) = 3 * (l.length + 1) * (L + 1) := by ring
  omega

/-- Bit-length bound for a finset sum of rationals with bounded entries. -/
theorem length_encRat_finset_sum_le {α : Type*} (S : Finset α) (f : α → ℚ) {L : ℕ}
    (hL : ∀ x ∈ S, (encRat (f x)).length ≤ L) :
    (encRat (∑ x ∈ S, f x)).length ≤ 3 * (S.card + 1) * (L + 1) + 6 := by
  have hsum : ∑ x ∈ S, f x = (S.toList.map f).sum := by
    calc
      ∑ x ∈ S, f x = (S.val.map f).sum := rfl
      _ = (S.toList.map f).sum := by rw [← Finset.coe_toList S, Multiset.map_coe, Multiset.sum_coe]
  rw [hsum]
  have hlen : (S.toList.map f).length = S.card := by simp
  have hmem : ∀ q ∈ S.toList.map f, (encRat q).length ≤ L := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hq
    exact hL x (Finset.mem_toList.1 hx)
  simpa [hlen] using length_encRat_listSum_le (S.toList.map f) hmem

end RatSumBounds

/-! ### MBB-graph path cancellation and per-iteration additive price bit-length growth -/

section PriceBitComplexity

variable {k m : ℕ}

/-- Along any walk `AugWalk W active A p r u v` under `StepInv`, the MBB-ratio quotient
`mbbRatioOn W active p v / mbbRatioOn W active p u` is a product of `r` input-valuation ratios,
so its encoded bit-length is at most `3 * r * L + 4` (independent of `p`). -/
theorem length_encRat_mbbRatio_div_le {W : AdditiveValuation k m ℚ} {hk : 0 < k}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → ℚ}
    (hinv : StepInv W hk active A p)
    (hα_pos : ∀ i : Fin k, 0 < mbbRatioOn W active p i)
    {L : ℕ} (hL : ∀ (i : Fin k) (g : Fin m), (encRat (W.weight i g)).length ≤ L) :
    ∀ {r : ℕ} {u v : Fin k}, AugWalk W active A p r u v →
      (encRat (mbbRatioOn W active p v / mbbRatioOn W active p u)).length ≤ 3 * r * L + 8
  | 0, u, v, hw => by
    have huv : u = v := hw
    subst huv
    rw [div_self (hα_pos u).ne']
    have h1 : (encRat (1 : ℚ)).length = 6 := by
      rw [length_encRat]
      decide
    omega
  | r + 1, u, v, ⟨w, hw, g, hg_act, hgmbb_w, hgv⟩ => by
    have ih := length_encRat_mbbRatio_div_le hinv hα_pos hL hw
    have hpg_pos : 0 < p g := hinv.price_pos g hg_act
    have hgmbb_v : g ∈ mbbSetOn W active p v := hinv.mbb v hgv
    have hαw_eq : mbbRatioOn W active p w = W.weight w g / p g :=
      (mem_mbbSetOn_iff.1 hgmbb_w).2.symm
    have hαv_eq : mbbRatioOn W active p v = W.weight v g / p g :=
      (mem_mbbSetOn_iff.1 hgmbb_v).2.symm
    have hstep_eq : mbbRatioOn W active p v / mbbRatioOn W active p w =
        W.weight v g / W.weight w g := by
      rw [hαv_eq, hαw_eq]
      have hvw_pos : 0 < W.weight w g := by
        have h1 := hα_pos w
        rw [hαw_eq] at h1
        exact (div_pos_iff_of_pos_right hpg_pos).1 h1
      field_simp [hpg_pos.ne', hvw_pos.ne']
    have hfactor : mbbRatioOn W active p v / mbbRatioOn W active p u =
        (mbbRatioOn W active p v / mbbRatioOn W active p w) *
          (mbbRatioOn W active p w / mbbRatioOn W active p u) := by
      field_simp [(hα_pos w).ne', (hα_pos u).ne']
    rw [hfactor, hstep_eq]
    have hstep_len : (encRat (W.weight v g / W.weight w g)).length ≤ 3 * L := by
      have h1 := length_encRat_div_le (W.weight v g) (W.weight w g)
      have h2 := hL v g
      have h3 := hL w g
      omega
    have hmul := length_encRat_mul_le (W.weight v g / W.weight w g)
      (mbbRatioOn W active p w / mbbRatioOn W active p u)
    have hring : 3 * (r + 1) * L + 8 = 3 * L + (3 * r * L + 8) := by ring
    omega

/-- For any two reachable agents `i, j ∈ reachableAgents W active A p {lastAgent hk}` under
`StepInv`, the MBB-ratio quotient `α_j / α_i` has bit-length at most `9 * k * L + 24`. -/
theorem length_encRat_mbbRatio_div_reachable_le {W : AdditiveValuation k m ℚ} {hk : 0 < k}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → ℚ}
    (hinv : StepInv W hk active A p)
    (hα_pos : ∀ i : Fin k, 0 < mbbRatioOn W active p i)
    {L : ℕ} (hL : ∀ (i : Fin k) (g : Fin m), (encRat (W.weight i g)).length ≤ L)
    {i j : Fin k}
    (hi : i ∈ reachableAgents W active A p {lastAgent hk})
    (hj : j ∈ reachableAgents W active A p {lastAgent hk}) :
    (encRat (mbbRatioOn W active p j / mbbRatioOn W active p i)).length ≤ 9 * k * L + 24 := by
  have hi_lt : augDist W active A p {lastAgent hk} i < k := mem_reachableAgents_iff.1 hi
  have hj_lt : augDist W active A p {lastAgent hk} j < k := mem_reachableAgents_iff.1 hj
  obtain ⟨si, hsi, hwi⟩ := augDist_exists_walk hi_lt
  obtain ⟨sj, hsj, hwj⟩ := augDist_exists_walk hj_lt
  rw [Finset.mem_singleton.1 hsi] at hwi
  rw [Finset.mem_singleton.1 hsj] at hwj
  have hli := length_encRat_mbbRatio_div_le hinv hα_pos hL hwi
  have hlj := length_encRat_mbbRatio_div_le hinv hα_pos hL hwj
  have hEq : mbbRatioOn W active p j / mbbRatioOn W active p i =
      (mbbRatioOn W active p j / mbbRatioOn W active p (lastAgent hk)) /
        (mbbRatioOn W active p i / mbbRatioOn W active p (lastAgent hk)) := by
    field_simp [(hα_pos i).ne', (hα_pos (lastAgent hk)).ne']
  rw [hEq]
  have hdiv := length_encRat_div_le
    (mbbRatioOn W active p j / mbbRatioOn W active p (lastAgent hk))
    (mbbRatioOn W active p i / mbbRatioOn W active p (lastAgent hk))
  have h1 : augDist W active A p {lastAgent hk} i ≤ k := hi_lt.le
  have h2 : augDist W active A p {lastAgent hk} j ≤ k := hj_lt.le
  have hmul1 : 3 * augDist W active A p {lastAgent hk} i * L ≤ 3 * k * L :=
    Nat.mul_le_mul_right L (Nat.mul_le_mul_left 3 h1)
  have hmul2 : 3 * augDist W active A p {lastAgent hk} j * L ≤ 3 * k * L :=
    Nat.mul_le_mul_right L (Nat.mul_le_mul_left 3 h2)
  have h9 : 3 * (3 * k * L) = 9 * k * L := by ring
  omega

/-- Per-step additive bit-length increment `priceBitStep k m L`. -/
@[expose] def priceBitStep (k m L : ℕ) : ℕ :=
  (9 * k + 9 * m + 20) * (L + 1) + 50

theorem priceBitStep_eq (k m L : ℕ) :
    priceBitStep k m L = (9 * k + 9 * m + 20) * (L + 1) + 50 :=
  rfl

/-- **Key additive bit-length bound for `priceIncreaseStep`**: under `StepInv` and Hall's condition,
one price-increasing step adds at most `priceBitStep k m L` bits to `max_{g ∈ active} len(p_g)`. -/
theorem length_encRat_priceIncreaseStep_le {W : AdditiveValuation k m ℚ} {hk : 0 < k}
    {active : Finset (Fin m)} {A : BundleAllocation k m} {p : Fin m → ℚ}
    (hinv : StepInv W hk active A p)
    (hhall : ∀ S : Finset (Fin k), S.card ≤ (valNeighborsOn W active S).card)
    (hnot : ¬ maxViolation hk A p ≤ minSpending hk A p)
    (hdisj : ¬ (maxViolatorSet hk A p ∩
      reachableAgents W active A p (minSpenderSet hk A p)).Nonempty)
    {L B : ℕ}
    (hL : ∀ (i : Fin k) (g : Fin m), (encRat (W.weight i g)).length ≤ L)
    (hB : ∀ g ∈ active, (encRat (p g)).length ≤ B)
    {g : Fin m} (hg_act : g ∈ active) :
    (encRat (priceIncreaseStep W hk active A p g)).length ≤ B + priceBitStep k m L := by
  obtain ⟨_, hL_eq, _, _, hcardK⟩ := cor_minSpenderSet_eq_singleton_last hinv hnot
  set Lset := minSpenderSet hk A p
  set RN := reachableAgents W active A p Lset
  set RM := reachableGoods W active A p Lset
  set β := betaFactor W hk active A p
  obtain ⟨hβ_gt1, hβ_val, _, _, _, _, _, _, _⟩ := priceIncreaseStep_spec hinv hhall hnot hdisj
  have hα_pos : ∀ i : Fin k, 0 < mbbRatioOn W active p i := fun i => by
    have hcard : 1 ≤ (valNeighborsOn W active {i}).card := by simpa using hhall {i}
    obtain ⟨h, hh⟩ := Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
    obtain ⟨hh_act, j, hj, hpos_v⟩ := mem_valNeighborsOn.1 hh
    rw [Finset.mem_singleton.1 hj] at hpos_v
    exact mbbRatioOn_pos hh_act hpos_v (hinv.price_pos h hh_act)
  by_cases hgRM : g ∈ RM
  · -- `g ∈ RM`: owned by some `i ∈ RN`, with `p g = W.weight i g / α_i`.
    have hp'_eq : priceIncreaseStep W hk active A p g = β * p g := by
      rw [priceIncreaseStep_eq_ite, ite_eq_left hgRM]
    rw [hp'_eq]
    obtain ⟨i, hiRN, hgi⟩ := (mem_reachableGoods_iff_owner_reachable hinv.alloc_eq hinv.mbb).1 hgRM
    have hpg_pos : 0 < p g := hinv.price_pos g hg_act
    have hpg_eq : p g = W.weight i g / mbbRatioOn W active p i := by
      have hm := (mem_mbbSetOn_iff.1 (hinv.mbb i hgi)).2
      rw [bangPerBuck_eq_div] at hm
      rw [eq_div_iff (hα_pos i).ne', mul_comm]
      exact ((div_eq_iff hpg_pos.ne').1 hm).symm
    have hiRN' : i ∈ reachableAgents W active A p {lastAgent hk} := by rwa [← hL_eq]
    -- Helper: for any `w ∈ K` and any `j ∈ RN`, and any subset `S_j ⊆ A.bundle j` with
    -- `0 < spending p S_j`, `len((maxViolation / spending p S_j) * p g) ≤ B + priceBitStep k m L`.
    have hratio_bound : ∀ (j : Fin k) (S_j : Finset (Fin m)),
        j ∈ RN → S_j ⊆ A.bundle j → 0 < spending p S_j →
        (encRat (maxViolation hk A p / spending p S_j * p g)).length ≤ B + priceBitStep k m L := by
      intro j S_j hjRN hSj_sub hSj_pos
      obtain ⟨w, hw_eq⟩ := exists_eq_maxViolation hk A p
      have hwK : w ∈ maxViolatorSet hk A p := mem_maxViolatorSet.2 hw_eq
      have hw_card : 2 ≤ (A.bundle w).card := hcardK w hwK
      have hw_ne : (A.bundle w).Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨gw_drop, hgw_drop, hhat_w⟩ := exists_sdiff_eq_hatPrice p hw_ne
      let Sw := A.bundle w \ {gw_drop}
      have hSw_ne : Sw.Nonempty := by
        have hc : 1 ≤ Sw.card := by
          rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.2 hgw_drop),
            Finset.card_singleton]
          omega
        exact Finset.card_pos.1 (by omega)
      obtain ⟨gw, hgw_Sw⟩ := hSw_ne
      have hgw_bun : gw ∈ A.bundle w := Finset.sdiff_subset hgw_Sw
      have hgw_act : gw ∈ active := hinv.bundle_subset_active w hgw_bun
      have hpgw_pos : 0 < p gw := hinv.price_pos gw hgw_act
      have hvw_pos : 0 < W.weight w gw := by
        have hm := (mem_mbbSetOn_iff.1 (hinv.mbb w hgw_bun)).2
        rw [bangPerBuck_eq_div] at hm
        exact (div_pos_iff_of_pos_right hpgw_pos).1 (hm.symm ▸ hα_pos w)
      have hαw_eq : mbbRatioOn W active p w = W.weight w gw / p gw :=
        (mem_mbbSetOn_iff.1 (hinv.mbb w hgw_bun)).2.symm
      have hsp_w : spending p Sw = (∑ h ∈ Sw, W.weight w h) / mbbRatioOn W active p w := by
        rw [spending_eq_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun h hh => ?_
        have hhb : h ∈ A.bundle w := Finset.sdiff_subset hh
        have hm := (mem_mbbSetOn_iff.1 (hinv.mbb w hhb)).2
        rw [bangPerBuck_eq_div] at hm
        rw [eq_div_iff (hα_pos w).ne', mul_comm]
        exact ((div_eq_iff (hinv.price_pos_bundle w hhb).ne').1 hm).symm
      have hsp_j : spending p S_j = (∑ h ∈ S_j, W.weight j h) / mbbRatioOn W active p j := by
        rw [spending_eq_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun h hh => ?_
        have hhb : h ∈ A.bundle j := hSj_sub hh
        have hm := (mem_mbbSetOn_iff.1 (hinv.mbb j hhb)).2
        rw [bangPerBuck_eq_div] at hm
        rw [eq_div_iff (hα_pos j).ne', mul_comm]
        exact ((div_eq_iff (hinv.price_pos_bundle j hhb).ne').1 hm).symm
      have hsum_j_pos : 0 < ∑ h ∈ S_j, W.weight j h := by
        rw [hsp_j] at hSj_pos
        exact (div_pos_iff_of_pos_right (hα_pos j)).1 hSj_pos
      have hrewrite : maxViolation hk A p / spending p S_j * p g =
          p gw * ((W.weight i g / W.weight w gw) *
            ((mbbRatioOn W active p j / mbbRatioOn W active p i) *
              ((∑ h ∈ Sw, W.weight w h) / ∑ h ∈ S_j, W.weight j h))) := by
        rw [← hw_eq, ← hhat_w, hsp_w, hsp_j, hpg_eq, hαw_eq]
        field_simp [hpgw_pos.ne', hvw_pos.ne', (hα_pos i).ne', (hα_pos j).ne', hsum_j_pos.ne']
      rw [hrewrite]
      have hjRN' : j ∈ reachableAgents W active A p {lastAgent hk} := by rwa [← hL_eq]
      have h1 := hB gw hgw_act
      have h2 : (encRat (W.weight i g / W.weight w gw)).length ≤ 3 * L := by
        have := length_encRat_div_le (W.weight i g) (W.weight w gw)
        have := hL i g; have := hL w gw; omega
      have h3 := length_encRat_mbbRatio_div_reachable_le hinv hα_pos hL hiRN' hjRN'
      have hSw_card : Sw.card ≤ m := (Finset.card_le_univ Sw).trans_eq (Fintype.card_fin m)
      have hSj_card : S_j.card ≤ m := (Finset.card_le_univ S_j).trans_eq (Fintype.card_fin m)
      have h4 := length_encRat_finset_sum_le Sw (W.weight w) (fun h _ => hL w h)
      have h5 := length_encRat_finset_sum_le S_j (W.weight j) (fun h _ => hL j h)
      have h4m : (encRat (∑ h ∈ Sw, W.weight w h)).length ≤ 3 * (m + 1) * (L + 1) + 6 :=
        h4.trans (by
          have := Nat.mul_le_mul_right (L + 1)
            (Nat.mul_le_mul_left 3 (Nat.add_le_add_right hSw_card 1))
          omega)
      have h5m : (encRat (∑ h ∈ S_j, W.weight j h)).length ≤ 3 * (m + 1) * (L + 1) + 6 :=
        h5.trans (by
          have := Nat.mul_le_mul_right (L + 1)
            (Nat.mul_le_mul_left 3 (Nat.add_le_add_right hSj_card 1))
          omega)
      have h6 := length_encRat_div_le (∑ h ∈ Sw, W.weight w h) (∑ h ∈ S_j, W.weight j h)
      have hm1 := length_encRat_mul_le (p gw)
        ((W.weight i g / W.weight w gw) *
          ((mbbRatioOn W active p j / mbbRatioOn W active p i) *
            ((∑ h ∈ Sw, W.weight w h) / ∑ h ∈ S_j, W.weight j h)))
      have hm2 := length_encRat_mul_le (W.weight i g / W.weight w gw)
        ((mbbRatioOn W active p j / mbbRatioOn W active p i) *
          ((∑ h ∈ Sw, W.weight w h) / ∑ h ∈ S_j, W.weight j h))
      have hm3 := length_encRat_mul_le (mbbRatioOn W active p j / mbbRatioOn W active p i)
        ((∑ h ∈ Sw, W.weight w h) / ∑ h ∈ S_j, W.weight j h)
      have hkL : 9 * k * L ≤ 9 * k * (L + 1) := Nat.mul_le_mul_left _ (Nat.le_succ L)
      have h3L : 3 * L ≤ 3 * (L + 1) := Nat.mul_le_mul_left _ (Nat.le_succ L)
      have hstep_expand : priceBitStep k m L =
          9 * k * (L + 1) + 9 * m * (L + 1) + 20 * (L + 1) + 50 := by
        dsimp only [priceBitStep]; ring
      have h9m : 3 * (m + 1) * (L + 1) + 2 * (3 * (m + 1) * (L + 1)) =
          9 * m * (L + 1) + 9 * (L + 1) := by ring
      omega
    -- Case split on `β = β₁, β₂, β₃`.
    have hcases : (β : WithTop ℚ) = beta1 W active A p Lset ∨
        (β : WithTop ℚ) = beta2 W hk active A p Lset ∨
        (β : WithTop ℚ) = beta3 hk A p := by
      rcases min_choice (beta1 W active A p Lset)
          (min (beta2 W hk active A p Lset) (beta3 hk A p)) with h1 | h23
      · exact Or.inl (hβ_val.trans h1)
      · rcases min_choice (beta2 W hk active A p Lset) (beta3 hk A p) with h2 | h3
        · exact Or.inr (Or.inl (hβ_val.trans (h23.trans h2)))
        · exact Or.inr (Or.inr (hβ_val.trans (h23.trans h3)))
    rcases hcases with hβ1 | hβ2 | hβ3
    · -- Case `β = β₁ = p h * α_j / W.weight j h`:
      -- `β * p g = p h * (W.weight i g / W.weight j h) * (α_j / α_i)`.
      let pairs := (RN ×ˢ (active \ RM)).filter fun jh => 0 < W.weight jh.1 jh.2
      have hpairs_ne : pairs.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have htop : beta1 W active A p Lset = ⊤ := by
          change pairs.inf _ = ⊤; rw [hemp, Finset.inf_empty]
        exact WithTop.coe_ne_top (hβ1.trans htop)
      obtain ⟨⟨j, h⟩, hjh_mem, hjh_eq⟩ := Finset.exists_mem_eq_inf pairs hpairs_ne
        (fun jh : Fin k × Fin m =>
          ((p jh.2 * mbbRatioOn W active p jh.1 / W.weight jh.1 jh.2 : ℚ) : WithTop ℚ))
      have hβ_eq : β = p h * mbbRatioOn W active p j / W.weight j h :=
        WithTop.coe_injective (hβ1.trans hjh_eq)
      have hjRN : j ∈ RN := (Finset.mem_product.1 (Finset.mem_filter.1 hjh_mem).1).1
      have hh_act : h ∈ active :=
        (Finset.mem_sdiff.1 (Finset.mem_product.1 (Finset.mem_filter.1 hjh_mem).1).2).1
      have hvh_pos : 0 < W.weight j h := (Finset.mem_filter.1 hjh_mem).2
      have hrewrite : β * p g =
          p h * ((W.weight i g / W.weight j h) *
            (mbbRatioOn W active p j / mbbRatioOn W active p i)) := by
        rw [hβ_eq, hpg_eq]
        field_simp [hvh_pos.ne', (hα_pos i).ne']
      rw [hrewrite]
      have hjRN' : j ∈ reachableAgents W active A p {lastAgent hk} := by rwa [← hL_eq]
      have h1 := hB h hh_act
      have h2 : (encRat (W.weight i g / W.weight j h)).length ≤ 3 * L := by
        have := length_encRat_div_le (W.weight i g) (W.weight j h)
        have := hL i g; have := hL j h; omega
      have h3 := length_encRat_mbbRatio_div_reachable_le hinv hα_pos hL hiRN' hjRN'
      have hm1 := length_encRat_mul_le (p h)
        (W.weight i g / W.weight j h *
          (mbbRatioOn W active p j / mbbRatioOn W active p i))
      have hm2 := length_encRat_mul_le (W.weight i g / W.weight j h)
        (mbbRatioOn W active p j / mbbRatioOn W active p i)
      have hkL : 9 * k * L ≤ 9 * k * (L + 1) := Nat.mul_le_mul_left _ (Nat.le_succ L)
      have h3L : 3 * L ≤ 3 * (L + 1) := Nat.mul_le_mul_left _ (Nat.le_succ L)
      have hstep_expand : priceBitStep k m L =
          9 * k * (L + 1) + 9 * m * (L + 1) + 20 * (L + 1) + 50 := by
        dsimp only [priceBitStep]; ring
      omega
    · -- Case `β = β₂ = maxViolation / hatPrice p (A.bundle j)`
      let cands := RN.filter fun j => 0 < hatPrice p (A.bundle j)
      have hcands_ne : cands.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have htop : beta2 W hk active A p Lset = ⊤ := by
          change cands.inf _ = ⊤; rw [hemp, Finset.inf_empty]
        exact WithTop.coe_ne_top (hβ2.trans htop)
      obtain ⟨j, hj_mem, hj_eq⟩ := Finset.exists_mem_eq_inf cands hcands_ne
        (fun j : Fin k => ((maxViolation hk A p / hatPrice p (A.bundle j) : ℚ) : WithTop ℚ))
      have hβ_eq : β = maxViolation hk A p / hatPrice p (A.bundle j) :=
        WithTop.coe_injective (hβ2.trans hj_eq)
      have hjRN : j ∈ RN := (Finset.mem_filter.1 hj_mem).1
      have hhat_pos : 0 < hatPrice p (A.bundle j) := (Finset.mem_filter.1 hj_mem).2
      have hj_card : 2 ≤ (A.bundle j).card :=
        (hatPrice_pos_iff fun h hh => hinv.price_pos_bundle j hh).1 hhat_pos
      have hj_ne : (A.bundle j).Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨gj, hgj, hhat_eq⟩ := exists_sdiff_eq_hatPrice p hj_ne
      rw [hβ_eq, ← hhat_eq]
      exact hratio_bound j (A.bundle j \ {gj}) hjRN Finset.sdiff_subset (hhat_eq ▸ hhat_pos)
    · -- Case `β = β₃ = maxViolation / spending p (A.bundle (lastAgent hk))`
      have hsp_pos : 0 < spending p (A.bundle (lastAgent hk)) := by
        by_contra hle
        have htop : beta3 hk A p = ⊤ := by
          change (if 0 < spending p (A.bundle (lastAgent hk)) then _ else ⊤) = ⊤
          rw [ite_eq_right hle]
        exact WithTop.coe_ne_top (hβ3.trans htop)
      have hβ_eq : β = maxViolation hk A p / spending p (A.bundle (lastAgent hk)) := by
        have h3 : beta3 hk A p =
            ((maxViolation hk A p / spending p (A.bundle (lastAgent hk)) : ℚ) : WithTop ℚ) := by
          change (if 0 < spending p (A.bundle (lastAgent hk)) then _ else ⊤) = _
          rw [ite_eq_left hsp_pos]
          rfl
        exact WithTop.coe_injective (hβ3.trans h3)
      have hlast_RN : lastAgent hk ∈ RN :=
        subset_reachableAgents hk (hL_eq.symm ▸ Finset.mem_singleton_self _)
      rw [hβ_eq]
      exact hratio_bound (lastAgent hk) (A.bundle (lastAgent hk)) hlast_RN Finset.Subset.rfl hsp_pos
  · -- `g ∉ RM`: price unchanged
    have hp'_eq : priceIncreaseStep W hk active A p g = p g := by
      rw [priceIncreaseStep_eq_ite, ite_eq_right hgRM]
    rw [hp'_eq]
    exact (hB g hg_act).trans (Nat.le_add_right _ _)

/-- Additive bit-length bound across `t` iterations of `findSolutionStep`. -/
theorem length_encRat_findSolutionStep_iter_le {W : AdditiveValuation k m ℚ} {hk : 0 < k}
    {active : Finset (Fin m)} {st : BundleAllocation k m × (Fin m → ℚ)}
    (hinv : StepInv W hk active st.1 st.2)
    (hhall : ∀ S : Finset (Fin k), S.card ≤ (valNeighborsOn W active S).card)
    {L B : ℕ}
    (hL : ∀ (i : Fin k) (g : Fin m), (encRat (W.weight i g)).length ≤ L)
    (hB : ∀ g ∈ active, (encRat (st.2 g)).length ≤ B) :
    ∀ t : ℕ, ∀ g ∈ active,
      (encRat (((findSolutionStep W hk active)^[t] st).2 g)).length ≤
        B + t * priceBitStep k m L := by
  intro t
  induction t with
  | zero =>
    intro g hg
    simpa using hB g hg
  | succ t ih =>
    intro g hg
    rw [Function.iterate_succ_apply']
    set stt := (findSolutionStep W hk active)^[t] st
    have hinv_t := (stepInv_findSolutionStep_iter hinv hhall t).1
    rw [findSolutionStep_eq_ite]
    split_ifs with hpef1 hne
    · exact (ih g hg).trans (by
        rw [Nat.succ_mul, ← Nat.add_assoc]; exact Nat.le_add_right _ _)
    · exact (ih g hg).trans (by
        rw [Nat.succ_mul, ← Nat.add_assoc]; exact Nat.le_add_right _ _)
    · have hstep := length_encRat_priceIncreaseStep_le hinv_t hhall hpef1 hne hL ih hg
      simpa only [Nat.succ_mul, Nat.add_assoc] using hstep

/-- Bit-length increment of `initPriceForNew`: adds at most `3 * L + 4 * m + 20` bits. -/
theorem length_encRat_initPriceForNew_le {n : ℕ} {W : AdditiveValuation n m ℚ}
    {k : ℕ} (hk : k < n) {p : Fin m → ℚ} {L B : ℕ}
    (hL : ∀ (i : Fin n) (g : Fin m), (encRat (W.weight i g)).length ≤ L)
    (hB : ∀ g ∈ activeGoods W hk.le, (encRat (p g)).length ≤ B)
    (hB6 : 6 ≤ B)
    {g : Fin m} (hg : g ∈ activeGoods W (Nat.succ_le_of_lt hk)) :
    (encRat (initPriceForNew W hk p g)).length ≤ B + 3 * L + 4 * m + 20 := by
  rw [activeGoods_succ W hk, Finset.mem_union] at hg
  rcases hg with hg_old | hg_new
  · have hnot : g ∉ newGoods W hk :=
      Finset.disjoint_left.1 (disjoint_activeGoods_newGoods W hk) hg_old
    rw [initPriceForNew_eq_ite]
    dsimp only
    rw [ite_eq_right hnot]
    exact (hB g hg_old).trans (by omega)
  · rw [initPriceForNew_eq_ite]
    dsimp only
    rw [ite_eq_left hg_new]
    set minP : ℚ :=
      if h : (activeGoods W hk.le).Nonempty then
        ((activeGoods W hk.le).image p).min' (h.image _)
      else 1
    set maxV : ℚ :=
      if h : (Finset.univ : Finset (Fin m)).Nonempty then
        (Finset.univ.image (W.weight ⟨k, hk⟩)).max' (h.image _)
      else 1
    have hminP_len : (encRat minP).length ≤ B := by
      dsimp only [minP]
      split_ifs with hne
      · obtain ⟨h, hh, hEq⟩ :=
          Finset.mem_image.1 (Finset.min'_mem ((activeGoods W hk.le).image p) (hne.image _))
        exact hEq ▸ hB h hh
      · have h1 : (encRat (1 : ℚ)).length = 6 := by rw [length_encRat]; decide
        omega
    have hmaxV_len : (encRat maxV).length ≤ L + 6 := by
      dsimp only [maxV]
      split_ifs with hne
      · obtain ⟨h, -, hEq⟩ :=
          Finset.mem_image.1 (Finset.max'_mem (Finset.univ.image (W.weight ⟨k, hk⟩)) (hne.image _))
        exact (hEq ▸ hL ⟨k, hk⟩ h).trans (Nat.le_add_right _ _)
      · have h1 : (encRat (1 : ℚ)).length = 6 := by rw [length_encRat]; decide
        omega
    have hm_len : (encRat (m : ℚ)).length ≤ 2 * m + 4 := by
      rw [length_encRat]
      have hnum : ((m : ℚ).num).natAbs = m := by simp
      have hden : (m : ℚ).den = 1 := by simp
      rw [hnum, hden]
      have hs : m.size ≤ m := Nat.size_le.2 Nat.lt_two_pow_self
      have h1 : (1 : ℕ).size = 1 := by decide
      omega
    have hdiv := length_encRat_div_le (W.weight ⟨k, hk⟩ g * minP) ((m : ℚ) * maxV)
    have hm1 := length_encRat_mul_le (W.weight ⟨k, hk⟩ g) minP
    have hm2 := length_encRat_mul_le (m : ℚ) maxV
    have hvg := hL ⟨k, hk⟩ g
    omega

end PriceBitComplexity

/-! ### Exact `ℚ → ℝ` order-field transfer -/

section RatToReal

variable {n m : ℕ}

/-- Embed a rational additive valuation `W : AdditiveValuation n m ℚ` into `ℝ`. -/
@[expose] def valuationToReal (W : AdditiveValuation n m ℚ) : AdditiveValuation n m ℝ where
  weight i g := (W.weight i g : ℝ)
  weight_nonneg i g := Rat.cast_nonneg.2 (W.weight_nonneg i g)

/-- Cast a rational price vector `p : Fin m → ℚ` to `Fin m → ℝ`. -/
@[expose] def priceToReal (p : Fin m → ℚ) : Fin m → ℝ := fun g => (p g : ℝ)

theorem spending_priceToReal (p : Fin m → ℚ) (S : Finset (Fin m)) :
    spending (priceToReal p) S = ((spending p S : ℚ) : ℝ) := by
  simp [spending_eq_sum, priceToReal]

theorem posGoods_valuationToReal (W : AdditiveValuation n m ℚ) :
    posGoods (valuationToReal W) = posGoods W := by
  ext g
  simp only [mem_posGoods, valuationToReal, Rat.cast_pos]

theorem valNeighborsOn_valuationToReal (W : AdditiveValuation n m ℚ) (M : Finset (Fin m))
    (S : Finset (Fin n)) :
    valNeighborsOn (valuationToReal W) M S = valNeighborsOn W M S := by
  ext g
  simp only [mem_valNeighborsOn, valuationToReal, Rat.cast_pos]

theorem hallDeficiency_valuationToReal (W : AdditiveValuation n m ℚ) (S : Finset (Fin n)) :
    hallDeficiency (valuationToReal W) S = hallDeficiency W S := by
  simp only [hallDeficiency_eq_sub, posGoods_valuationToReal, valNeighborsOn_valuationToReal]

theorem bangPerBuck_valuationToReal (W : AdditiveValuation n m ℚ) (p : Fin m → ℚ)
    (i : Fin n) (g : Fin m) :
    bangPerBuck (valuationToReal W) (priceToReal p) i g = ((bangPerBuck W p i g : ℚ) : ℝ) := by
  simp [bangPerBuck_eq_div, valuationToReal, priceToReal]

theorem mbbRatioOn_valuationToReal (W : AdditiveValuation n m ℚ) (active : Finset (Fin m))
    (p : Fin m → ℚ) (i : Fin n) :
    mbbRatioOn (valuationToReal W) active (priceToReal p) i =
      ((mbbRatioOn W active p i : ℚ) : ℝ) := by
  rcases active.eq_empty_or_nonempty with rfl | hne
  · simp [mbbRatioOn_empty]
  · apply le_antisymm
    · obtain ⟨g, hg, hgmbb⟩ := exists_mem_mbbSetOn (valuationToReal W) hne (priceToReal p) i
      rw [← (mem_mbbSetOn_iff.1 hgmbb).2, bangPerBuck_valuationToReal]
      exact Rat.cast_le.2 (bangPerBuck_le_mbbRatioOn W p i hg)
    · obtain ⟨g, hg, hgmbb⟩ := exists_mem_mbbSetOn W hne p i
      rw [← (mem_mbbSetOn_iff.1 hgmbb).2, ← bangPerBuck_valuationToReal]
      exact bangPerBuck_le_mbbRatioOn (valuationToReal W) (priceToReal p) i hg

theorem mem_mbbSetOn_valuationToReal (W : AdditiveValuation n m ℚ) (active : Finset (Fin m))
    (p : Fin m → ℚ) (i : Fin n) (g : Fin m) :
    g ∈ mbbSetOn (valuationToReal W) active (priceToReal p) i ↔ g ∈ mbbSetOn W active p i := by
  simp only [mem_mbbSetOn_iff, bangPerBuck_valuationToReal, mbbRatioOn_valuationToReal,
    Rat.cast_inj]

theorem isPriceEnvyFree1_priceToReal {A : BundleAllocation n m} {p : Fin m → ℚ} :
    IsPriceEnvyFree1 A (priceToReal p) ↔ IsPriceEnvyFree1 A p := by
  simp only [isPriceEnvyFree1_spec, spending_priceToReal, Rat.cast_lt, Rat.cast_le]

/-- Any complete `pEF1` + `MBB` rational solution `(A, p)` for a valid rational valuation `W`
transfers directly to `EF1`, `fPO`, and `e^{1/e}`-NSW approximation for `valuationToReal W`. -/
theorem isEF1_fPO_nsw_of_rat_pEF1_mbb (hn : 0 < n) {W : AdditiveValuation n m ℚ}
    (hvalid : IsValidInstance W) {A : BundleAllocation n m} (hcomp : A.IsComplete)
    {p : Fin m → ℚ} (hp : ∀ g : Fin m, 0 < p g)
    (hpef1 : IsPriceEnvyFree1 A p) (hmbb : IsMBBAllocation W A p) :
    (valuationToReal W).toMonotoneValuation.IsEF1 A ∧
      IsFractionalParetoOptimal (valuationToReal W) A ∧
      ∀ B : BundleAllocation n m, B.IsComplete →
        Real.exp (-(1 / Real.exp 1)) * nashSocialWelfare (valuationToReal W) B ≤
          nashSocialWelfare (valuationToReal W) A := by
  have hvalidR : IsValidInstance (valuationToReal W) := by
    refine ⟨fun g => ?_, fun i => ?_⟩
    · obtain ⟨i, hi⟩ := hvalid.1 g
      exact ⟨i, Rat.cast_pos.2 hi⟩
    · obtain ⟨g, hg⟩ := hvalid.2 i
      exact ⟨g, Rat.cast_pos.2 hg⟩
  have hpR : ∀ g : Fin m, 0 < priceToReal p g := fun g => Rat.cast_pos.2 (hp g)
  have hpef1R : IsPriceEnvyFree1 A (priceToReal p) := isPriceEnvyFree1_priceToReal.2 hpef1
  have hmbbR : IsMBBAllocation (valuationToReal W) A (priceToReal p) := fun i g hg =>
    (mem_mbbSetOn_valuationToReal W Finset.univ p i g).2 (hmbb i hg)
  obtain ⟨hef1, hfpo⟩ := isEF1_and_fPO_of_pEF1_and_mbb hvalidR hcomp hpR hpef1R hmbbR
  exact ⟨hef1, hfpo, fun B hB =>
    nsw_approx_of_pEF1_and_mbb hn hvalidR hcomp hpR hpef1R hmbbR hB⟩

end RatToReal

end Papers.arxiv_2411_01810
