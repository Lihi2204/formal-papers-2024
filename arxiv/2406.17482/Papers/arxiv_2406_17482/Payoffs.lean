module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sougata Bose, Rasmus Ibsen-Jensen, David
   Purser, Patrick Totzke, Pierre Vandenhove, "The Power of Counting Steps in Quantitative
   Games", arXiv:2406.17482, https://arxiv.org/abs/2406.17482. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17482.Defs
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Quantitative Payoff Objectives: Borel Characterizations, Prefix-Independence, and Monotonicity

This module proves the structural properties of mean-payoff and total-payoff objectives used
throughout Bose et al. (`arXiv:2406.17482`):

- Exact equivalences between `EReal` `limsup`/`liminf` objectives and the Borel `Π₂⁰` / `Σ₂⁰`
  decompositions in Table 1, equation (1), and Appendix D.
- Prefix-independence of `MPsupge`, `TPsupinf`, and `TPinfminusinf`, and failure of
  prefix-independence for `TPsupge`.
- Openness and step-monotonicity of the sub-objectives `objMPsupGeOpen`, `objTPsupInfOpen`, and
  `objTPsupGeOpen`, together with equation (2) (`prefixPreorder_objTPsupGeOpen_iff`) and the
  length-independent monotonic decompositions of `TPsupinf` and `MPsupge`.
- Integer-weight equivalence `TPsupg = TPsup(≥ 1)` and positive scaling invariance.

## Main results

- `Papers.arxiv_2406_17482.mem_objMPsupGe_iff`, `mem_objTPsupInf_iff`,
  `mem_objTPsupGe_iff_open`, `mem_objTPinfGt_iff`, `mem_objTPinfGe_iff`.
- `Papers.arxiv_2406_17482.isPrefixIndependent_objMPsupGe`,
  `isPrefixIndependent_objTPsupInf`, `not_isPrefixIndependent_objTPsupGe`.
- `Papers.arxiv_2406_17482.isOpen_objMPsupGeOpen`, `isStepMonotonic_objMPsupGeOpen`,
  `isOpen_objTPsupInfOpen`, `isStepMonotonic_objTPsupInfOpen`,
  `isOpen_objTPsupGeOpen`, `isStepMonotonic_objTPsupGeOpen`,
  `prefixPreorder_objTPsupGeOpen_iff`.
- `Papers.arxiv_2406_17482.mem_objTPsupGt_int_iff`, `mem_objTPsupGt_scale`.

## References

- Sougata Bose, Rasmus Ibsen-Jensen, David Purser, Patrick Totzke, Pierre Vandenhove,
  *The Power of Counting Steps in Quantitative Games*, arXiv:2406.17482 (2024).
-/

public section

namespace Papers.arxiv_2406_17482

open Cslib Cslib.ωSequence Filter

/-! ### Helper Arithmetic and `EReal` `limsup`/`liminf` Criteria -/

private theorem ereal_coe_rat_le_iff (p q : ℚ) :
    ((p : ℝ) : EReal) ≤ ((q : ℝ) : EReal) ↔ p ≤ q := by
  exact_mod_cast Iff.rfl

private theorem ereal_coe_rat_lt_iff (p q : ℚ) :
    ((p : ℝ) : EReal) < ((q : ℝ) : EReal) ↔ p < q := by
  exact_mod_cast Iff.rfl

theorem tpPrefix_zero (w : ωSequence ℚ) : tpPrefix w 0 = 0 := by
  rw [tpPrefix_eq_tpWord_take, ωSequence.take_zero, tpWord_nil]

theorem tpPrefix_append_of_le (w : List ℚ) (u : ωSequence ℚ) {j : ℕ} (hj : j ≤ w.length) :
    tpPrefix (w ++ω u) j = tpWord (w.take j) := by
  rw [tpPrefix_eq_tpWord_take, ωSequence.take_append_of_le_length j w u hj]

theorem tpPrefix_append_add (w : List ℚ) (u : ωSequence ℚ) (r : ℕ) :
    tpPrefix (w ++ω u) (w.length + r) = tpWord w + tpPrefix u r := by
  rw [tpPrefix_eq_tpWord_take, ← ωSequence.append_take, tpWord_append, tpPrefix_eq_tpWord_take]

theorem tpPrefix_append_of_ge (w : List ℚ) (u : ωSequence ℚ) {j : ℕ} (hj : w.length ≤ j) :
    tpPrefix (w ++ω u) j = tpWord w + tpPrefix u (j - w.length) := by
  have h1 : w.length + (j - w.length) = j := Nat.add_sub_cancel' hj
  conv_lhs => rw [← h1]
  exact tpPrefix_append_add w u (j - w.length)

theorem mpPrefix_eq (w : ωSequence ℚ) (j : ℕ) :
    mpPrefix w j = tpPrefix w j / (j : ℚ) := by
  rw [mpPrefix_eq_mpWord_take, mpWord_eq_div, tpPrefix_eq_tpWord_take, ωSequence.length_take]

private theorem tpPrefix_const (c : ℚ) (n : ℕ) :
    tpPrefix (ωSequence.const c) n = (n : ℚ) * c := by
  rw [tpPrefix_eq_tpWord_take, tpWord_eq_sum]
  have hlist : (ωSequence.const c).take n = List.replicate n c := by
    apply List.ext_getElem
    · simp
    · intro k hk₁ _
      rw [ωSequence.take_get (n := n) (m := k) (a := ωSequence.const c) hk₁]
      simp [ωSequence.const]
  rw [hlist, List.sum_replicate, nsmul_eq_mul]

private theorem le_limsup_nat_rat_iff (u : ℕ → ℚ) (c : ℚ) :
    ((c : ℝ) : EReal) ≤ limsup (fun j : ℕ => ((u j : ℝ) : EReal)) atTop ↔
      ∀ m : ℕ, 1 ≤ m → ∀ i : ℕ, ∃ j : ℕ, i ≤ j ∧ c - 1 / (m : ℚ) ≤ u j := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  constructor
  · intro h m hm i
    have hlt : (((c - 1 / (m : ℚ) : ℚ) : ℝ) : EReal) < ((c : ℝ) : EReal) := by
      rw [ereal_coe_rat_lt_iff]
      have hm_q : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
      have : (0 : ℚ) < 1 / (m : ℚ) := div_pos one_pos hm_q
      linarith
    have hle : ((c : ℝ) : EReal) ≤ ⨆ j ≥ i, ((u j : ℝ) : EReal) := le_trans h (iInf_le _ i)
    have hlt' : (((c - 1 / (m : ℚ) : ℚ) : ℝ) : EReal) < ⨆ j ≥ i, ((u j : ℝ) : EReal) :=
      lt_of_lt_of_le hlt hle
    rcases lt_iSup_iff.1 hlt' with ⟨j, hj⟩
    rcases lt_iSup_iff.1 hj with ⟨hij, hju⟩
    exact ⟨j, hij, le_of_lt ((ereal_coe_rat_lt_iff _ _).1 hju)⟩
  · intro h
    refine le_iInf fun i => ?_
    refine le_of_forall_lt fun x hx => ?_
    cases x with
    | bot =>
      exact lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup₂_of_le i le_rfl le_rfl)
    | top =>
      exact absurd hx (not_lt_of_ge le_top)
    | coe r =>
      have hr : r < (c : ℝ) := EReal.coe_lt_coe_iff.1 hx
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hr)
      have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      rcases h (m + 1) hm1 i with ⟨j, hij, hju⟩
      have hrm : r < ((c - 1 / ((m + 1 : ℕ) : ℚ) : ℚ) : ℝ) := by
        push_cast
        linarith
      have hrju : (r : EReal) < ((u j : ℝ) : EReal) := by
        refine EReal.coe_lt_coe_iff.2 (lt_of_lt_of_le hrm ?_)
        exact_mod_cast hju
      exact lt_of_lt_of_le hrju (le_iSup₂_of_le j hij le_rfl)

private theorem lt_limsup_nat_rat_iff (u : ℕ → ℚ) (c : ℚ) :
    ((c : ℝ) : EReal) < limsup (fun j : ℕ => ((u j : ℝ) : EReal)) atTop ↔
      ∃ m : ℕ, 1 ≤ m ∧ ∀ i : ℕ, ∃ j : ℕ, i ≤ j ∧ c + 1 / (m : ℚ) ≤ u j := by
  constructor
  · intro h
    obtain ⟨r, hr1, hr2⟩ : ∃ r : ℝ, (c : ℝ) < r ∧ (r : EReal) <
        limsup (fun j : ℕ => ((u j : ℝ) : EReal)) atTop := by
      cases hL : limsup (fun j : ℕ => ((u j : ℝ) : EReal)) atTop with
      | bot =>
        rw [hL] at h
        exact absurd h (not_lt_of_ge bot_le)
      | top =>
        exact ⟨(c : ℝ) + 1, by linarith, EReal.coe_lt_top _⟩
      | coe s =>
        rw [hL] at h
        have hcs : (c : ℝ) < s := EReal.coe_lt_coe_iff.1 h
        exact ⟨((c : ℝ) + s) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hr1)
    refine ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), fun i => ?_⟩
    rw [Filter.limsup_eq_iInf_iSup_of_nat] at hr2
    have hlt' : (r : EReal) < ⨆ j ≥ i, ((u j : ℝ) : EReal) := lt_of_lt_of_le hr2 (iInf_le _ i)
    rcases lt_iSup_iff.1 hlt' with ⟨j, hj⟩
    rcases lt_iSup_iff.1 hj with ⟨hij, hju⟩
    have hrju : r < (u j : ℝ) := EReal.coe_lt_coe_iff.1 hju
    have hq : ((c + 1 / ((m + 1 : ℕ) : ℚ) : ℚ) : ℝ) < (u j : ℝ) := by
      push_cast
      linarith
    exact ⟨j, hij, le_of_lt (by exact_mod_cast hq)⟩
  · rintro ⟨m, hm, h⟩
    have h1 : (((c + 1 / (m : ℚ) : ℚ) : ℝ) : EReal) ≤
        limsup (fun j : ℕ => ((u j : ℝ) : EReal)) atTop := by
      rw [le_limsup_nat_rat_iff]
      intro k hk i
      rcases h i with ⟨j, hij, hju⟩
      refine ⟨j, hij, ?_⟩
      have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
      have : (0 : ℚ) ≤ 1 / (k : ℚ) := div_nonneg zero_le_one (le_of_lt hk_pos)
      linarith
    have hlt : ((c : ℝ) : EReal) < (((c + 1 / (m : ℚ) : ℚ) : ℝ) : EReal) := by
      rw [ereal_coe_rat_lt_iff]
      have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
      have : (0 : ℚ) < 1 / (m : ℚ) := div_pos one_pos hm_pos
      linarith
    exact lt_of_lt_of_le hlt h1

private theorem limsup_nat_rat_eq_top_iff (u : ℕ → ℚ) :
    limsup (fun j : ℕ => ((u j : ℝ) : EReal)) atTop = ⊤ ↔
      ∀ m : ℕ, 1 ≤ m → ∀ i : ℕ, ∃ j : ℕ, i ≤ j ∧ (m : ℚ) ≤ u j := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  constructor
  · intro h m _ i
    have htop : (⨆ j ≥ i, ((u j : ℝ) : EReal)) = ⊤ :=
      top_unique (h ▸ iInf_le _ i)
    have hlt : ((m : ℝ) : EReal) < ⨆ j ≥ i, ((u j : ℝ) : EReal) := by
      rw [htop]
      exact EReal.coe_lt_top _
    rcases lt_iSup_iff.1 hlt with ⟨j, hj⟩
    rcases lt_iSup_iff.1 hj with ⟨hij, hju⟩
    exact ⟨j, hij, le_of_lt (by exact_mod_cast EReal.coe_lt_coe_iff.1 hju)⟩
  · intro h
    refine eq_top_iff.2 (le_iInf fun i => le_of_forall_lt fun x hx => ?_)
    cases x with
    | top => exact absurd hx (lt_irrefl _)
    | bot => exact lt_of_lt_of_le (EReal.bot_lt_coe _) (le_iSup₂_of_le i le_rfl le_rfl)
    | coe r =>
      obtain ⟨m, hm⟩ := exists_nat_gt r
      rcases h (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) i with ⟨j, hij, hju⟩
      have hrm : (r : EReal) < ((u j : ℝ) : EReal) := by
        refine EReal.coe_lt_coe_iff.2 ?_
        have hju' : ((m + 1 : ℕ) : ℝ) ≤ (u j : ℝ) := by exact_mod_cast hju
        push_cast at hju'
        linarith
      exact lt_of_lt_of_le hrm (le_iSup₂_of_le j hij le_rfl)

private theorem le_liminf_nat_rat_iff (u : ℕ → ℚ) (c : ℚ) :
    ((c : ℝ) : EReal) ≤ liminf (fun j : ℕ => ((u j : ℝ) : EReal)) atTop ↔
      ∀ m : ℕ, 1 ≤ m → ∃ i : ℕ, ∀ j : ℕ, i ≤ j → c - 1 / (m : ℚ) ≤ u j := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat]
  constructor
  · intro h m hm
    have hlt : (((c - 1 / (m : ℚ) : ℚ) : ℝ) : EReal) < ((c : ℝ) : EReal) := by
      rw [ereal_coe_rat_lt_iff]
      have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
      have : (0 : ℚ) < 1 / (m : ℚ) := div_pos one_pos hm_pos
      linarith
    rcases lt_iSup_iff.1 (lt_of_lt_of_le hlt h) with ⟨i, hi⟩
    refine ⟨i, fun j hij => ?_⟩
    exact le_of_lt ((ereal_coe_rat_lt_iff _ _).1 (lt_of_lt_of_le hi (iInf₂_le j hij)))
  · intro h
    refine le_of_forall_lt fun x hx => ?_
    cases x with
    | top => exact absurd hx (not_lt_of_ge le_top)
    | bot =>
      rcases h 1 le_rfl with ⟨i, hi⟩
      refine lt_of_lt_of_le ?_ (le_iSup (fun n => ⨅ j ≥ n, ((u j : ℝ) : EReal)) i)
      refine lt_of_lt_of_le (EReal.bot_lt_coe ((c - 1 : ℚ) : ℝ)) (le_iInf₂ fun j hij => ?_)
      have hj := hi j hij
      simp only [Nat.cast_one, div_one] at hj
      exact (ereal_coe_rat_le_iff _ _).2 hj
    | coe r =>
      have hr : r < (c : ℝ) := EReal.coe_lt_coe_iff.1 hx
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hr)
      rcases h (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) with ⟨i, hi⟩
      refine lt_of_lt_of_le ?_ (le_iSup (fun n => ⨅ j ≥ n, ((u j : ℝ) : EReal)) i)
      have hrm : (r : EReal) < (((c - 1 / ((m + 1 : ℕ) : ℚ) : ℚ) : ℝ) : EReal) := by
        refine EReal.coe_lt_coe_iff.2 ?_
        push_cast
        linarith
      refine lt_of_lt_of_le hrm (le_iInf₂ fun j hij => ?_)
      exact (ereal_coe_rat_le_iff _ _).2 (hi j hij)

private theorem lt_liminf_nat_rat_iff (u : ℕ → ℚ) (c : ℚ) :
    ((c : ℝ) : EReal) < liminf (fun j : ℕ => ((u j : ℝ) : EReal)) atTop ↔
      ∃ m : ℕ, 1 ≤ m ∧ ∃ i : ℕ, ∀ j : ℕ, i ≤ j → c + 1 / (m : ℚ) ≤ u j := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat]
  constructor
  · intro h
    rcases lt_iSup_iff.1 h with ⟨i, hi⟩
    obtain ⟨r, hr1, hr2⟩ : ∃ r : ℝ, (c : ℝ) < r ∧
        (r : EReal) < ⨅ j ≥ i, ((u j : ℝ) : EReal) := by
      cases hI : ⨅ j ≥ i, ((u j : ℝ) : EReal) with
      | bot =>
        rw [hI] at hi
        exact absurd hi (not_lt_of_ge bot_le)
      | top =>
        exact ⟨(c : ℝ) + 1, by linarith, EReal.coe_lt_top _⟩
      | coe s =>
        rw [hI] at hi
        have hcs : (c : ℝ) < s := EReal.coe_lt_coe_iff.1 hi
        exact ⟨((c : ℝ) + s) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hr1)
    refine ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), i, fun j hij => ?_⟩
    have hlt : (r : EReal) < ((u j : ℝ) : EReal) := lt_of_lt_of_le hr2 (iInf₂_le j hij)
    have hru : r < (u j : ℝ) := EReal.coe_lt_coe_iff.1 hlt
    have hq : ((c + 1 / ((m + 1 : ℕ) : ℚ) : ℚ) : ℝ) < (u j : ℝ) := by
      push_cast
      linarith
    exact le_of_lt (by exact_mod_cast hq)
  · rintro ⟨m, hm, i, hi⟩
    have hlt : ((c : ℝ) : EReal) < (((c + 1 / (m : ℚ) : ℚ) : ℝ) : EReal) := by
      rw [ereal_coe_rat_lt_iff]
      have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
      have : (0 : ℚ) < 1 / (m : ℚ) := div_pos one_pos hm_pos
      linarith
    refine lt_of_lt_of_le hlt (le_iSup_of_le i (le_iInf₂ fun j hij => ?_))
    exact (ereal_coe_rat_le_iff _ _).2 (hi j hij)

private theorem bot_lt_liminf_nat_rat_iff (u : ℕ → ℚ) :
    (⊥ : EReal) < liminf (fun j : ℕ => ((u j : ℝ) : EReal)) atTop ↔
      ∃ m : ℕ, 1 ≤ m ∧ ∃ i : ℕ, ∀ j : ℕ, i ≤ j → -(m : ℚ) ≤ u j := by
  rw [Filter.liminf_eq_iSup_iInf_of_nat]
  constructor
  · intro h
    rcases lt_iSup_iff.1 h with ⟨i, hi⟩
    cases hI : ⨅ j ≥ i, ((u j : ℝ) : EReal) with
    | bot =>
      rw [hI] at hi
      exact absurd hi (lt_irrefl _)
    | top =>
      refine ⟨1, le_rfl, i, fun j hij => ?_⟩
      have htop : ((u j : ℝ) : EReal) = ⊤ := top_unique (hI ▸ iInf₂_le j hij)
      exact absurd htop (EReal.coe_ne_top _)
    | coe s =>
      obtain ⟨m, hm⟩ := exists_nat_gt (-s)
      refine ⟨m + 1, Nat.succ_le_succ (Nat.zero_le m), i, fun j hij => ?_⟩
      have hle : (s : EReal) ≤ ((u j : ℝ) : EReal) := hI ▸ iInf₂_le j hij
      have hsu : s ≤ (u j : ℝ) := EReal.coe_le_coe_iff.1 hle
      have hq : (-((m + 1 : ℕ) : ℚ) : ℝ) ≤ (u j : ℝ) := by
        push_cast
        linarith
      exact_mod_cast hq
  · rintro ⟨m, _, i, hi⟩
    refine lt_of_lt_of_le (EReal.bot_lt_coe ((-(m : ℚ) : ℚ) : ℝ))
      (le_iSup_of_le i (le_iInf₂ fun j hij => ?_))
    exact (ereal_coe_rat_le_iff (-(m : ℚ)) (u j)).2 (hi j hij)

/-! ### Borel `Π₂⁰` and `Σ₂⁰` Characterizations -/

/-- Table 1 & Appendix D characterization of `MPsupge`. -/
theorem mem_objMPsupGe_iff (w : ωSequence ℚ) :
    w ∈ objMPsupGe ↔ ∀ m : ℕ, 1 ≤ m → ∀ i : ℕ, 1 ≤ i → w ∈ objMPsupGeOpen m i := by
  rw [mem_objMPsupGe]
  have h0 : (0 : EReal) = (((0 : ℚ) : ℝ) : EReal) := by norm_num
  rw [h0, limsupMP_eq, le_limsup_nat_rat_iff]
  constructor
  · intro h m hm i hi
    rw [mem_objMPsupGeOpen_iff]
    rcases h m hm (i - 1) with ⟨j, hij, hju⟩
    refine ⟨j + 1, by omega, ?_⟩
    simpa [zero_sub, neg_div] using hju
  · intro h m hm i
    have hmem := h m hm (i + 1) (Nat.succ_le_succ (Nat.zero_le i))
    rw [mem_objMPsupGeOpen_iff] at hmem
    rcases hmem with ⟨j, hij, hju⟩
    refine ⟨j - 1, by omega, ?_⟩
    have hj : j - 1 + 1 = j := by omega
    rw [hj]
    simpa [zero_sub, neg_div] using hju

/-- Table 1 & Appendix D characterization of `TPsupinf`. -/
theorem mem_objTPsupInf_iff (w : ωSequence ℚ) :
    w ∈ objTPsupInf ↔ ∀ m : ℕ, 1 ≤ m → ∀ i : ℕ, 1 ≤ i → w ∈ objTPsupInfOpen m i := by
  rw [mem_objTPsupInf, limsupTP_eq, limsup_nat_rat_eq_top_iff]
  constructor
  · intro h m hm i hi
    rw [mem_objTPsupInfOpen_iff]
    rcases h m hm (i - 1) with ⟨j, hij, hju⟩
    exact ⟨j + 1, by omega, hju⟩
  · intro h m hm i
    have hmem := h m hm (i + 1) (Nat.succ_le_succ (Nat.zero_le i))
    rw [mem_objTPsupInfOpen_iff] at hmem
    rcases hmem with ⟨j, hij, hju⟩
    refine ⟨j - 1, by omega, ?_⟩
    have hj : j - 1 + 1 = j := by omega
    rwa [hj]

/-- Table 1 characterization of `TPsupge`. -/
theorem mem_objTPsupGe_iff (w : ωSequence ℚ) :
    w ∈ objTPsupGe ↔
      ∀ m : ℕ, 1 ≤ m → ∀ i : ℕ, 1 ≤ i → ∃ j : ℕ, i ≤ j ∧ (-(1 : ℚ) / (m : ℚ)) ≤ tpPrefix w j := by
  rw [mem_objTPsupGe]
  have h0 : (0 : EReal) = (((0 : ℚ) : ℝ) : EReal) := by norm_num
  rw [h0, limsupTP_eq, le_limsup_nat_rat_iff]
  constructor
  · intro h m hm i hi
    rcases h m hm (i - 1) with ⟨j, hij, hju⟩
    refine ⟨j + 1, by omega, ?_⟩
    simpa [zero_sub, neg_div] using hju
  · intro h m hm i
    rcases h m hm (i + 1) (Nat.succ_le_succ (Nat.zero_le i)) with ⟨j, hij, hju⟩
    refine ⟨j - 1, by omega, ?_⟩
    have hj : j - 1 + 1 = j := by omega
    rw [hj]
    simpa [zero_sub, neg_div] using hju

/-- Equation (1) (`main.tex:576`): `TPsupge = ⋂_{m ≥ 1} O_m`. -/
theorem mem_objTPsupGe_iff_open (w : ωSequence ℚ) :
    w ∈ objTPsupGe ↔ ∀ m : ℕ, 1 ≤ m → w ∈ objTPsupGeOpen m := by
  rw [mem_objTPsupGe_iff]
  constructor
  · intro h m hm
    rw [mem_objTPsupGeOpen_iff]
    exact h m hm m hm
  · intro h m hm i hi
    let k := max m i
    have hk1 : 1 ≤ k := le_trans hm (le_max_left m i)
    have hmem := h k hk1
    rw [mem_objTPsupGeOpen_iff] at hmem
    rcases hmem with ⟨j, hjk, hju⟩
    refine ⟨j, le_trans (le_max_right m i) hjk, le_trans ?_ hju⟩
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    have hmk : (m : ℚ) ≤ (k : ℚ) := by exact_mod_cast le_max_left m i
    have hdiv : (1 : ℚ) / (k : ℚ) ≤ (1 : ℚ) / (m : ℚ) := one_div_le_one_div_of_le hm_pos hmk
    have hneg₁ : -(1 : ℚ) / (m : ℚ) = -((1 : ℚ) / (m : ℚ)) := neg_div _ _
    have hneg₂ : -(1 : ℚ) / (k : ℚ) = -((1 : ℚ) / (k : ℚ)) := neg_div _ _
    linarith

/-- The open sets `O_m` (`objTPsupGeOpen m`) are decreasing in `m ≥ 1`. -/
theorem objTPsupGeOpen_antitone {m₁ m₂ : ℕ} (h1 : 1 ≤ m₁) (hle : m₁ ≤ m₂) :
    objTPsupGeOpen m₂ ⊆ objTPsupGeOpen m₁ := by
  intro w hw
  rw [mem_objTPsupGeOpen_iff] at hw ⊢
  rcases hw with ⟨j, hj, htp⟩
  refine ⟨j, le_trans hle hj, le_trans ?_ htp⟩
  have hm₁_pos : (0 : ℚ) < (m₁ : ℚ) := by exact_mod_cast (show 0 < m₁ by omega)
  have hm₁₂ : (m₁ : ℚ) ≤ (m₂ : ℚ) := by exact_mod_cast hle
  have hdiv : (1 : ℚ) / (m₂ : ℚ) ≤ (1 : ℚ) / (m₁ : ℚ) := one_div_le_one_div_of_le hm₁_pos hm₁₂
  have hneg₁ : -(1 : ℚ) / (m₁ : ℚ) = -((1 : ℚ) / (m₁ : ℚ)) := neg_div _ _
  have hneg₂ : -(1 : ℚ) / (m₂ : ℚ) = -((1 : ℚ) / (m₂ : ℚ)) := neg_div _ _
  linarith

/-- `objTPsupGeShift 0 = objTPsupGe`. -/
@[simp]
theorem objTPsupGeShift_zero : objTPsupGeShift 0 = objTPsupGe := by
  ext w
  rw [mem_objTPsupGeShift, mem_objTPsupGe]
  simp

/-- `objTPsupGeShift` is monotone in the initial weight `r`. -/
theorem objTPsupGeShift_mono {r₁ r₂ : ℚ} (h : r₁ ≤ r₂) :
    objTPsupGeShift r₁ ⊆ objTPsupGeShift r₂ := by
  intro w hw
  rw [mem_objTPsupGeShift] at hw ⊢
  have hr : ((r₁ : ℝ) : EReal) ≤ ((r₂ : ℝ) : EReal) := (ereal_coe_rat_le_iff _ _).2 h
  exact le_trans hw (add_le_add_left hr _)

/-- Characterization of `objTPsupGeShift r`. -/
theorem mem_objTPsupGeShift_iff (r : ℚ) (w : ωSequence ℚ) :
    w ∈ objTPsupGeShift r ↔
      ∀ m : ℕ, 1 ≤ m → ∀ i : ℕ, 1 ≤ i →
        ∃ j : ℕ, i ≤ j ∧ (-(1 : ℚ) / (m : ℚ)) ≤ r + tpPrefix w j := by
  rw [mem_objTPsupGeShift]
  have hneg : (0 : EReal) ≤ ((r : ℝ) : EReal) + limsupTP w ↔
      (((-r : ℚ) : ℝ) : EReal) ≤ limsupTP w := by
    cases hL : limsupTP w with
    | bot => simp
    | top => simp
    | coe s =>
      simp only [← EReal.coe_add, EReal.coe_nonneg, EReal.coe_le_coe_iff, Rat.cast_neg]
      constructor <;> intro h <;> linarith
  rw [hneg, limsupTP_eq, le_limsup_nat_rat_iff]
  constructor
  · intro h m hm i hi
    rcases h m hm (i - 1) with ⟨j, hij, hju⟩
    refine ⟨j + 1, by omega, ?_⟩
    have hnd : -(1 : ℚ) / (m : ℚ) = -((1 : ℚ) / (m : ℚ)) := neg_div _ _
    linarith
  · intro h m hm i
    rcases h m hm (i + 1) (Nat.succ_le_succ (Nat.zero_le i)) with ⟨j, hij, hju⟩
    refine ⟨j - 1, by omega, ?_⟩
    have hj : j - 1 + 1 = j := by omega
    rw [hj]
    have hnd : -(1 : ℚ) / (m : ℚ) = -((1 : ℚ) / (m : ℚ)) := neg_div _ _
    linarith

/-- Table 1 characterization of `TPinfg`. -/
theorem mem_objTPinfGt_iff (w : ωSequence ℚ) :
    w ∈ objTPinfGt ↔
      ∃ m : ℕ, 1 ≤ m ∧ ∃ i : ℕ, 1 ≤ i ∧ ∀ j : ℕ, i ≤ j → (1 : ℚ) / (m : ℚ) ≤ tpPrefix w j := by
  rw [mem_objTPinfGt]
  have h0 : (0 : EReal) = (((0 : ℚ) : ℝ) : EReal) := by norm_num
  rw [h0, liminfTP_eq, lt_liminf_nat_rat_iff]
  constructor
  · rintro ⟨m, hm, i, hi⟩
    refine ⟨m, hm, i + 1, Nat.succ_le_succ (Nat.zero_le i), fun j hij => ?_⟩
    have hj : j - 1 + 1 = j := by omega
    simpa [zero_add, hj] using hi (j - 1) (by omega)
  · rintro ⟨m, hm, i, hi1, hi⟩
    refine ⟨m, hm, i - 1, fun j hij => ?_⟩
    simpa [zero_add] using hi (j + 1) (by omega)

/-- Characterization of `TPinfge`. -/
theorem mem_objTPinfGe_iff (w : ωSequence ℚ) :
    w ∈ objTPinfGe ↔
      ∀ m : ℕ, 1 ≤ m → ∃ i : ℕ, 1 ≤ i ∧ ∀ j : ℕ, i ≤ j → -(1 : ℚ) / (m : ℚ) ≤ tpPrefix w j := by
  rw [mem_objTPinfGe]
  have h0 : (0 : EReal) = (((0 : ℚ) : ℝ) : EReal) := by norm_num
  rw [h0, liminfTP_eq, le_liminf_nat_rat_iff]
  constructor
  · intro h m hm
    rcases h m hm with ⟨i, hi⟩
    refine ⟨i + 1, Nat.succ_le_succ (Nat.zero_le i), fun j hij => ?_⟩
    have hj : j - 1 + 1 = j := by omega
    simpa [zero_sub, neg_div, hj] using hi (j - 1) (by omega)
  · intro h m hm
    rcases h m hm with ⟨i, hi1, hi⟩
    refine ⟨i - 1, fun j hij => ?_⟩
    simpa [zero_sub, neg_div] using hi (j + 1) (by omega)

/-- Table 1 characterization of `MPinfg`. -/
theorem mem_objMPinfGt_iff (w : ωSequence ℚ) :
    w ∈ objMPinfGt ↔
      ∃ m : ℕ, 1 ≤ m ∧ ∃ i : ℕ, 1 ≤ i ∧ ∀ j : ℕ, i ≤ j → (1 : ℚ) / (m : ℚ) ≤ mpPrefix w j := by
  rw [mem_objMPinfGt]
  have h0 : (0 : EReal) = (((0 : ℚ) : ℝ) : EReal) := by norm_num
  rw [h0, liminfMP_eq, lt_liminf_nat_rat_iff]
  constructor
  · rintro ⟨m, hm, i, hi⟩
    refine ⟨m, hm, i + 1, Nat.succ_le_succ (Nat.zero_le i), fun j hij => ?_⟩
    have hj : j - 1 + 1 = j := by omega
    simpa [zero_add, hj] using hi (j - 1) (by omega)
  · rintro ⟨m, hm, i, hi1, hi⟩
    refine ⟨m, hm, i - 1, fun j hij => ?_⟩
    simpa [zero_add] using hi (j + 1) (by omega)

/-- Table 1 characterization of `TPinfminusinf`. -/
theorem mem_objTPinfGtNegInf_iff (w : ωSequence ℚ) :
    w ∈ objTPinfGtNegInf ↔
      ∃ m : ℕ, 1 ≤ m ∧ ∃ i : ℕ, 1 ≤ i ∧ ∀ j : ℕ, i ≤ j → -(m : ℚ) ≤ tpPrefix w j := by
  rw [mem_objTPinfGtNegInf, liminfTP_eq, bot_lt_liminf_nat_rat_iff]
  constructor
  · rintro ⟨m, hm, i, hi⟩
    refine ⟨m, hm, i + 1, Nat.succ_le_succ (Nat.zero_le i), fun j hij => ?_⟩
    have hj : j - 1 + 1 = j := by omega
    simpa [hj] using hi (j - 1) (by omega)
  · rintro ⟨m, hm, i, hi1, hi⟩
    refine ⟨m, hm, i - 1, fun j hij => ?_⟩
    exact hi (j + 1) (by omega)

/-- Characterization of `TPsupg`. -/
theorem mem_objTPsupGt_iff (w : ωSequence ℚ) :
    w ∈ objTPsupGt ↔
      ∃ m : ℕ, 1 ≤ m ∧ ∀ i : ℕ, 1 ≤ i → ∃ j : ℕ, i ≤ j ∧ (1 : ℚ) / (m : ℚ) ≤ tpPrefix w j := by
  rw [mem_objTPsupGt]
  have h0 : (0 : EReal) = (((0 : ℚ) : ℝ) : EReal) := by norm_num
  rw [h0, limsupTP_eq, lt_limsup_nat_rat_iff]
  constructor
  · rintro ⟨m, hm, h⟩
    refine ⟨m, hm, fun i hi => ?_⟩
    rcases h (i - 1) with ⟨j, hij, hju⟩
    refine ⟨j + 1, by omega, ?_⟩
    simpa [zero_add] using hju
  · rintro ⟨m, hm, h⟩
    refine ⟨m, hm, fun i => ?_⟩
    rcases h (i + 1) (Nat.succ_le_succ (Nat.zero_le i)) with ⟨j, hij, hju⟩
    refine ⟨j - 1, by omega, ?_⟩
    have hj : j - 1 + 1 = j := by omega
    rw [hj]
    simpa [zero_add] using hju

/-- Characterization of `MPsupg`. -/
theorem mem_objMPsupGt_iff (w : ωSequence ℚ) :
    w ∈ objMPsupGt ↔
      ∃ m : ℕ, 1 ≤ m ∧ ∀ i : ℕ, 1 ≤ i → ∃ j : ℕ, i ≤ j ∧ (1 : ℚ) / (m : ℚ) ≤ mpPrefix w j := by
  rw [mem_objMPsupGt]
  have h0 : (0 : EReal) = (((0 : ℚ) : ℝ) : EReal) := by norm_num
  rw [h0, limsupMP_eq, lt_limsup_nat_rat_iff]
  constructor
  · rintro ⟨m, hm, h⟩
    refine ⟨m, hm, fun i hi => ?_⟩
    rcases h (i - 1) with ⟨j, hij, hju⟩
    refine ⟨j + 1, by omega, ?_⟩
    simpa [zero_add] using hju
  · rintro ⟨m, hm, h⟩
    refine ⟨m, hm, fun i => ?_⟩
    rcases h (i + 1) (Nat.succ_le_succ (Nat.zero_le i)) with ⟨j, hij, hju⟩
    refine ⟨j - 1, by omega, ?_⟩
    have hj : j - 1 + 1 = j := by omega
    rw [hj]
    simpa [zero_add] using hju

theorem objTPinfGt_subset_objTPinfGe : objTPinfGt ⊆ objTPinfGe := by
  intro w hw
  rw [mem_objTPinfGe]
  rw [mem_objTPinfGt] at hw
  exact le_of_lt hw

theorem objTPsupInf_subset_objTPsupGe : objTPsupInf ⊆ objTPsupGe := by
  intro w hw
  rw [mem_objTPsupGe]
  rw [mem_objTPsupInf] at hw
  rw [hw]
  exact le_top

/-! ### Prepending Behaviour and Prefix-Independence -/

private noncomputable def erealAddOrderIso (c : ℝ) : EReal ≃o EReal where
  toFun x := (c : EReal) + x
  invFun x := ((-c : ℝ) : EReal) + x
  left_inv x := by
    cases x with
    | bot => simp
    | top => simp
    | coe r =>
      change ((-(c : ℝ) : ℝ) : EReal) + ((c : EReal) + (r : EReal)) = (r : EReal)
      rw [← EReal.coe_add, ← EReal.coe_add]
      congr 1
      linarith
  right_inv x := by
    cases x with
    | bot => simp
    | top => simp
    | coe r =>
      change (c : EReal) + (((-(c : ℝ) : ℝ) : EReal) + (r : EReal)) = (r : EReal)
      rw [← EReal.coe_add, ← EReal.coe_add]
      congr 1
      linarith
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> simp [← EReal.coe_add]

private theorem limsup_nat_add_ereal (f : ℕ → EReal) (k : ℕ) :
    limsup (fun j => f (j + k)) atTop = limsup f atTop := by
  rw [Filter.limsup_eq_iInf_iSup_of_nat, Filter.limsup_eq_iInf_iSup_of_nat]
  apply le_antisymm
  · refine le_iInf fun n => ?_
    refine le_trans (iInf_le _ n) (iSup₂_le fun i hi => ?_)
    exact le_iSup₂_of_le (i + k) (by omega) le_rfl
  · refine le_iInf fun n => ?_
    refine le_trans (iInf_le _ (n + k)) (iSup₂_le fun i hi => ?_)
    refine le_iSup₂_of_le (i - k) (by omega) ?_
    have hk : i - k + k = i := by omega
    rw [hk]

/-- Shifting a total-payoff word by a finite prefix `w` adds `tpWord w` to `limsupTP`. -/
theorem limsupTP_append (w : List ℚ) (u : ωSequence ℚ) :
    limsupTP (w ++ω u) = ((tpWord w : ℝ) : EReal) + limsupTP u := by
  let e := erealAddOrderIso (tpWord w : ℝ)
  have h1 : limsupTP (w ++ω u) =
      limsup (fun j : ℕ => ((tpPrefix (w ++ω u) (j + w.length + 1) : ℝ) : EReal)) atTop := by
    rw [limsupTP_eq]
    simpa [Nat.add_right_comm] using
      (limsup_nat_add_ereal (fun j : ℕ => ((tpPrefix (w ++ω u) (j + 1) : ℝ) : EReal))
        w.length).symm
  rw [h1]
  have hfun : (fun j : ℕ => ((tpPrefix (w ++ω u) (j + w.length + 1) : ℝ) : EReal)) =
      fun j : ℕ => e ((tpPrefix u (j + 1) : ℝ) : EReal) := by
    funext j
    have hj : j + w.length + 1 = w.length + (j + 1) := by omega
    rw [hj, tpPrefix_append_add]
    change (((tpWord w + tpPrefix u (j + 1) : ℚ) : ℝ) : EReal) =
      ((tpWord w : ℝ) : EReal) + ((tpPrefix u (j + 1) : ℝ) : EReal)
    rw [← EReal.coe_add, Rat.cast_add]
  rw [hfun, Filter.limsup_eq_iInf_iSup_of_nat]
  change (⨅ n, ⨆ i ≥ n, e ((tpPrefix u (i + 1) : ℝ) : EReal)) = e (limsupTP u)
  rw [limsupTP_eq, Filter.limsup_eq_iInf_iSup_of_nat, OrderIso.map_iInf]
  congr 1
  ext n
  rw [OrderIso.map_iSup]
  congr 1
  ext i
  rw [OrderIso.map_iSup]

/-- Prepending a finite prefix `w` adds `tpWord w` to `objTPsupGeShift`. -/
theorem mem_objTPsupGeShift_append_iff (r : ℚ) (w : List ℚ) (u : ωSequence ℚ) :
    w ++ω u ∈ objTPsupGeShift r ↔ u ∈ objTPsupGeShift (r + tpWord w) := by
  rw [mem_objTPsupGeShift, mem_objTPsupGeShift, limsupTP_append]
  have hadd : (((r + tpWord w : ℚ) : ℝ) : EReal) =
      ((r : ℝ) : EReal) + ((tpWord w : ℝ) : EReal) := by
    rw [← EReal.coe_add, Rat.cast_add]
  rw [hadd, add_assoc]

/-- `TPsupinf` is prefix-independent. -/
theorem isPrefixIndependent_objTPsupInf : IsPrefixIndependent objTPsupInf := by
  rw [isPrefixIndependent_iff]
  intro w u
  rw [mem_objTPsupInf, mem_objTPsupInf, limsupTP_append]
  cases hL : limsupTP u with
  | bot => simp
  | top => simp
  | coe r => simp [← EReal.coe_add]

/-- `TPinfminusinf` is prefix-independent. -/
theorem isPrefixIndependent_objTPinfGtNegInf : IsPrefixIndependent objTPinfGtNegInf := by
  rw [isPrefixIndependent_iff]
  intro w u
  rw [mem_objTPinfGtNegInf_iff, mem_objTPinfGtNegInf_iff]
  constructor
  · rintro ⟨m, hm, i, hi1, hi⟩
    obtain ⟨K, hK⟩ := exists_nat_gt (|tpWord w| + (m : ℚ))
    refine ⟨K + 1, Nat.succ_le_succ (Nat.zero_le K), max i 1, le_max_right _ _, fun j hj => ?_⟩
    have hj' : i ≤ w.length + j := le_trans (le_max_left i 1) (le_trans hj (Nat.le_add_left j _))
    have h1 := hi (w.length + j) hj'
    rw [tpPrefix_append_add] at h1
    have hle : tpWord w ≤ |tpWord w| := le_abs_self _
    have hK' : |tpWord w| + (m : ℚ) < ((K + 1 : ℕ) : ℚ) := by
      push_cast; linarith
    linarith
  · rintro ⟨m, hm, i, hi1, hi⟩
    obtain ⟨K, hK⟩ := exists_nat_gt (|tpWord w| + (m : ℚ))
    refine ⟨K + 1, Nat.succ_le_succ (Nat.zero_le K), w.length + i, by omega, fun j hj => ?_⟩
    have hge : w.length ≤ j := by omega
    rw [tpPrefix_append_of_ge w u hge]
    have h1 := hi (j - w.length) (by omega)
    have hle : -|tpWord w| ≤ tpWord w := neg_abs_le _
    have hK' : |tpWord w| + (m : ℚ) < ((K + 1 : ℕ) : ℚ) := by
      push_cast; linarith
    linarith

/-- `MPsupge` is prefix-independent. -/
theorem isPrefixIndependent_objMPsupGe : IsPrefixIndependent objMPsupGe := by
  rw [isPrefixIndependent_iff]
  intro w u
  rw [mem_objMPsupGe_iff, mem_objMPsupGe_iff]
  constructor
  · intro h m hm i hi
    rw [mem_objMPsupGeOpen_iff]
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (m : ℚ) * |tpWord w| + 2 * (w.length : ℚ))
    let I := max (w.length + i) (w.length + N + 1)
    have hmem := h (2 * m) (by omega) I (by omega)
    rw [mem_objMPsupGeOpen_iff] at hmem
    rcases hmem with ⟨j, hjI, hmp⟩
    have hjw : w.length < j := by omega
    let r := j - w.length
    have hr_ge : i ≤ r := by omega
    have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (show 0 < r by omega)
    have hj_eq : w.length + r = j := Nat.add_sub_cancel' (le_of_lt hjw)
    have hj_pos : (0 : ℚ) < (j : ℚ) := by exact_mod_cast (show 0 < j by omega)
    rw [mpPrefix_eq, ← hj_eq, tpPrefix_append_add, hj_eq] at hmp
    refine ⟨r, hr_ge, ?_⟩
    rw [mpPrefix_eq]
    have hmul : (-(1 : ℚ) / ((2 * m : ℕ) : ℚ)) * (j : ℚ) ≤ tpWord w + tpPrefix u r := by
      rwa [le_div_iff₀ hj_pos] at hmp
    have hN_lt : 2 * (m : ℚ) * |tpWord w| + 2 * (w.length : ℚ) < (r : ℚ) := by
      have : (N : ℚ) < (r : ℚ) := by exact_mod_cast (show N < r by omega)
      linarith
    have hj_cast : (j : ℚ) = (w.length : ℚ) + (r : ℚ) := by exact_mod_cast hj_eq.symm
    rw [le_div_iff₀ hr_pos]
    have h2m : ((2 * m : ℕ) : ℚ) = 2 * (m : ℚ) := by push_cast; ring
    rw [h2m] at hmul
    have hkey : (-(1 : ℚ) / (m : ℚ)) * (r : ℚ) ≤
        (-(1 : ℚ) / (2 * (m : ℚ))) * (j : ℚ) - tpWord w := by
      rw [hj_cast]
      have hdiv_step : (-(1 : ℚ) / (2 * (m : ℚ))) * ((w.length : ℚ) + (r : ℚ)) -
          (-(1 : ℚ) / (m : ℚ)) * (r : ℚ) =
          ((r : ℚ) - (w.length : ℚ)) / (2 * (m : ℚ)) := by
        field_simp
        ring
      have hge1 : tpWord w ≤ ((r : ℚ) - (w.length : ℚ)) / (2 * (m : ℚ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hle : tpWord w ≤ |tpWord w| := le_abs_self _
        have hlen_nonneg : (0 : ℚ) ≤ (w.length : ℚ) := Nat.cast_nonneg _
        nlinarith
      linarith
    linarith
  · intro h m hm i hi
    rw [mem_objMPsupGeOpen_iff]
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (m : ℚ) * |tpWord w| + 2 * (w.length : ℚ))
    let I := max i (N + 1)
    have hmem := h (2 * m) (by omega) I (by omega)
    rw [mem_objMPsupGeOpen_iff] at hmem
    rcases hmem with ⟨r, hrI, hmp⟩
    have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (show 0 < r by omega)
    let j := w.length + r
    have hj_pos : (0 : ℚ) < (j : ℚ) := by exact_mod_cast (show 0 < j by omega)
    refine ⟨j, by omega, ?_⟩
    rw [mpPrefix_eq] at hmp ⊢
    rw [tpPrefix_append_add]
    have hmul : (-(1 : ℚ) / ((2 * m : ℕ) : ℚ)) * (r : ℚ) ≤ tpPrefix u r := by
      rwa [le_div_iff₀ hr_pos] at hmp
    have h2m : ((2 * m : ℕ) : ℚ) = 2 * (m : ℚ) := by push_cast; ring
    rw [h2m] at hmul
    have hj_cast : (j : ℚ) = (w.length : ℚ) + (r : ℚ) := by exact_mod_cast rfl
    have hN_lt : 2 * (m : ℚ) * |tpWord w| + 2 * (w.length : ℚ) < (r : ℚ) := by
      have : (N : ℚ) < (r : ℚ) := by exact_mod_cast (show N < r by omega)
      linarith
    have hneg_w : -|tpWord w| ≤ tpWord w := neg_abs_le _
    rw [le_div_iff₀ hj_pos]
    have hkey : (-(1 : ℚ) / (m : ℚ)) * (j : ℚ) ≤
        tpWord w + (-(1 : ℚ) / (2 * (m : ℚ))) * (r : ℚ) := by
      rw [hj_cast]
      have hdiff : (-(1 : ℚ) / (2 * (m : ℚ))) * (r : ℚ) -
          (-(1 : ℚ) / (m : ℚ)) * ((w.length : ℚ) + (r : ℚ)) =
          ((r : ℚ) + 2 * (w.length : ℚ)) / (2 * (m : ℚ)) := by
        field_simp
        ring
      have hge1 : |tpWord w| ≤ ((r : ℚ) + 2 * (w.length : ℚ)) / (2 * (m : ℚ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hlen_nonneg : (0 : ℚ) ≤ (w.length : ℚ) := Nat.cast_nonneg _
        nlinarith
      linarith
    linarith

/-- `TPsupge` is NOT prefix-independent (`main.tex:479`: `0^ω ∈ TPsupge`, `-1 · 0^ω ∉ TPsupge`). -/
theorem not_isPrefixIndependent_objTPsupGe : ¬ IsPrefixIndependent objTPsupGe := by
  rw [isPrefixIndependent_iff]
  intro hpi
  have h0 : ωSequence.const (0 : ℚ) ∈ objTPsupGe := by
    rw [mem_objTPsupGe_iff]
    intro m hm i hi
    refine ⟨i, le_rfl, ?_⟩
    rw [tpPrefix_const, mul_zero]
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    have : (0 : ℚ) ≤ (1 : ℚ) / (m : ℚ) := div_nonneg zero_le_one (le_of_lt hm_pos)
    have hneg : -(1 : ℚ) / (m : ℚ) = -((1 : ℚ) / (m : ℚ)) := neg_div _ _
    linarith
  have h1 : [(-1 : ℚ)] ++ω ωSequence.const (0 : ℚ) ∈ objTPsupGe := (hpi [-1] _).2 h0
  rw [mem_objTPsupGe_iff] at h1
  rcases h1 2 (by omega) 1 le_rfl with ⟨j, hj1, hle⟩
  have hge : [(-1 : ℚ)].length ≤ j := by simpa using hj1
  rw [tpPrefix_append_of_ge _ _ hge, tpPrefix_const, mul_zero, add_zero] at hle
  simp only [tpWord_cons, tpWord_nil, add_zero] at hle
  norm_num at hle

/-! ### Openness and Step-Monotonicity of Sub-Objectives -/

/-- `objTPsupGeOpen m` is open in the product topology on `ωSequence ℚ`. -/
theorem isOpen_objTPsupGeOpen (m : ℕ) : IsOpen (objTPsupGeOpen m) := by
  rw [ωSequence.isOpen_iff]
  intro w hw
  rw [mem_objTPsupGeOpen_iff] at hw
  rcases hw with ⟨j, hmj, htp⟩
  refine ⟨j, fun u => ?_⟩
  rw [mem_objTPsupGeOpen_iff]
  refine ⟨j, hmj, ?_⟩
  have hlen : (w.take j).length = j := ωSequence.length_take j w
  have heq : tpPrefix (w.take j ++ω u) j = tpPrefix w j := by
    rw [tpPrefix_append_of_le (w.take j) u (by omega), List.take_of_length_le (by omega),
      tpPrefix_eq_tpWord_take]
  rwa [heq]

/-- `objMPsupGeOpen m i` is open in the product topology on `ωSequence ℚ`. -/
theorem isOpen_objMPsupGeOpen (m i : ℕ) : IsOpen (objMPsupGeOpen m i) := by
  rw [ωSequence.isOpen_iff]
  intro w hw
  rw [mem_objMPsupGeOpen_iff] at hw
  rcases hw with ⟨j, hij, hmp⟩
  refine ⟨j, fun u => ?_⟩
  rw [mem_objMPsupGeOpen_iff]
  refine ⟨j, hij, ?_⟩
  have hlen : (w.take j).length = j := ωSequence.length_take j w
  have heq : mpPrefix (w.take j ++ω u) j = mpPrefix w j := by
    rw [mpPrefix_eq, mpPrefix_eq, tpPrefix_append_of_le (w.take j) u (by omega),
      List.take_of_length_le (by omega), tpPrefix_eq_tpWord_take]
  rwa [heq]

/-- `objTPsupInfOpen m i` is open in the product topology on `ωSequence ℚ`. -/
theorem isOpen_objTPsupInfOpen (m i : ℕ) : IsOpen (objTPsupInfOpen m i) := by
  rw [ωSequence.isOpen_iff]
  intro w hw
  rw [mem_objTPsupInfOpen_iff] at hw
  rcases hw with ⟨j, hij, htp⟩
  refine ⟨j, fun u => ?_⟩
  rw [mem_objTPsupInfOpen_iff]
  refine ⟨j, hij, ?_⟩
  have hlen : (w.take j).length = j := ωSequence.length_take j w
  have heq : tpPrefix (w.take j ++ω u) j = tpPrefix w j := by
    rw [tpPrefix_append_of_le (w.take j) u (by omega), List.take_of_length_le (by omega),
      tpPrefix_eq_tpWord_take]
  rwa [heq]

/-- Helper: characterize `AlreadySatisfies (objTPsupGeOpen m) w`. -/
theorem alreadySatisfies_objTPsupGeOpen_iff {m : ℕ} (hm : 1 ≤ m) (w : List ℚ) :
    AlreadySatisfies (objTPsupGeOpen m) w ↔
      ∃ j : ℕ, m ≤ j ∧ j ≤ w.length ∧ (-(1 : ℚ) / (m : ℚ)) ≤ tpWord (w.take j) := by
  rw [alreadySatisfies_iff]
  constructor
  · intro hall
    let M : ℚ := |tpWord w| + 2
    let u : ωSequence ℚ := ωSequence.const (-M)
    have hu_mem := hall u
    rw [mem_objTPsupGeOpen_iff] at hu_mem
    rcases hu_mem with ⟨j, hmj, htp⟩
    by_cases hle : j ≤ w.length
    · refine ⟨j, hmj, hle, ?_⟩
      rwa [tpPrefix_append_of_le w u hle] at htp
    · exfalso
      have hgt : w.length < j := Nat.lt_of_not_le hle
      rw [tpPrefix_append_of_ge w u (le_of_lt hgt), tpPrefix_const] at htp
      have hsub : (1 : ℚ) ≤ ((j - w.length : ℕ) : ℚ) := by
        exact_mod_cast (show 1 ≤ j - w.length by omega)
      have hM_pos : (0 : ℚ) ≤ M := by positivity
      have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
      have hdiv : -(1 : ℚ) ≤ -(1 : ℚ) / (m : ℚ) := by
        have h1m : (1 : ℚ) / (m : ℚ) ≤ 1 := by
          rw [div_le_one hm_pos]
          exact_mod_cast hm
        have hneg : -(1 : ℚ) / (m : ℚ) = -((1 : ℚ) / (m : ℚ)) := neg_div _ _
        linarith
      have hle_w : tpWord w ≤ |tpWord w| := le_abs_self _
      nlinarith
  · rintro ⟨j, hmj, hle, htp⟩ u
    rw [mem_objTPsupGeOpen_iff]
    refine ⟨j, hmj, ?_⟩
    rwa [tpPrefix_append_of_le w u hle]

/-- No word of length strictly less than `m` already satisfies `objTPsupGeOpen m`. -/
theorem not_alreadySatisfies_objTPsupGeOpen_of_length_lt {m : ℕ} (hm : 1 ≤ m) {w : List ℚ}
    (hlt : w.length < m) : ¬ AlreadySatisfies (objTPsupGeOpen m) w := by
  rw [alreadySatisfies_objTPsupGeOpen_iff hm]
  rintro ⟨j, hmj, hjw, _⟩
  omega

/-- Equation (2) (`main.tex:897`): exact characterization of `⪯_{O_m}` on equal-length words. -/
theorem prefixPreorder_objTPsupGeOpen_iff {m : ℕ} (hm : 1 ≤ m) {w₁ w₂ : List ℚ}
    (hlen : w₁.length = w₂.length) :
    PrefixPreorder (objTPsupGeOpen m) w₁ w₂ ↔
      AlreadySatisfies (objTPsupGeOpen m) w₂ ∨
        (¬ AlreadySatisfies (objTPsupGeOpen m) w₁ ∧ tpWord w₁ ≤ tpWord w₂) := by
  constructor
  · intro hpre
    by_cases h2 : AlreadySatisfies (objTPsupGeOpen m) w₂
    · exact Or.inl h2
    · refine Or.inr ⟨fun h1 => h2 (alreadySatisfies_of_prefixPreorder h1 hpre), ?_⟩
      by_contra hlt_tp
      push Not at hlt_tp
      let k : ℕ := max 1 (m - w₁.length)
      let M : ℚ := |tpWord w₁| + |tpWord w₂| + 2
      let x : ℚ := (-(1 : ℚ) / (m : ℚ)) - tpWord w₁ + ((k - 1 : ℕ) : ℚ) * M
      let pref : List ℚ := List.replicate (k - 1) (-M) ++ [x]
      let u : ωSequence ℚ := pref ++ω ωSequence.const (-M)
      have hpref_len : pref.length = k := by simp [pref]; omega
      have htp_pref : tpWord pref = (-(1 : ℚ) / (m : ℚ)) - tpWord w₁ := by
        dsimp only [pref]
        rw [tpWord_append, tpWord_eq_sum, tpWord_eq_sum, List.sum_replicate, nsmul_eq_mul,
          List.sum_singleton]
        dsimp only [x]
        ring
      have hw₁u : w₁ ++ω u ∈ objTPsupGeOpen m := by
        rw [mem_objTPsupGeOpen_iff]
        refine ⟨w₁.length + k, by omega, ?_⟩
        rw [tpPrefix_append_add, tpPrefix_append_of_le pref _ (by omega),
          List.take_of_length_le (by omega), htp_pref]
        linarith
      have hw₂u : w₂ ++ω u ∈ objTPsupGeOpen m := (prefixPreorder_iff _ _ _).1 hpre u hw₁u
      rw [mem_objTPsupGeOpen_iff] at hw₂u
      rcases hw₂u with ⟨j, hmj, htp⟩
      by_cases hjw : j ≤ w₂.length
      · apply h2
        rw [alreadySatisfies_objTPsupGeOpen_iff hm]
        refine ⟨j, hmj, hjw, ?_⟩
        rwa [tpPrefix_append_of_le w₂ u hjw] at htp
      · have hgt : w₂.length < j := Nat.lt_of_not_le hjw
        rw [tpPrefix_append_of_ge w₂ u (le_of_lt hgt)] at htp
        let r := j - w₂.length
        have hr_pos : 1 ≤ r := by omega
        by_cases hlt_k : r < k
        · have htk : u.take r = List.replicate r (-M) := by
            have hr_le : r ≤ pref.length := by omega
            rw [ωSequence.take_append_of_le_length r pref _ hr_le]
            simp only [pref]
            rw [List.take_append_of_le_length (by simp; omega), List.take_replicate,
              Nat.min_eq_left (by omega)]
          have hsum : tpPrefix u r = -(r : ℚ) * M := by
            rw [tpPrefix_eq_tpWord_take, tpWord_eq_sum, htk, List.sum_replicate, nsmul_eq_mul]
            ring
          rw [hsum] at htp
          have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
          have hdiv : -(1 : ℚ) ≤ -(1 : ℚ) / (m : ℚ) := by
            have h1m : (1 : ℚ) / (m : ℚ) ≤ 1 := by
              rw [div_le_one hm_pos]
              exact_mod_cast hm
            have hneg : -(1 : ℚ) / (m : ℚ) = -((1 : ℚ) / (m : ℚ)) := neg_div _ _
            linarith
          have hr1 : (1 : ℚ) ≤ (r : ℚ) := by exact_mod_cast hr_pos
          have hM_def : M = |tpWord w₁| + |tpWord w₂| + 2 := rfl
          have hM_nonneg : (0 : ℚ) ≤ M := by positivity
          have hw₁_nonneg : (0 : ℚ) ≤ |tpWord w₁| := abs_nonneg _
          have hw₂_le : tpWord w₂ ≤ |tpWord w₂| := le_abs_self _
          nlinarith
        · have hge_k : k ≤ r := Nat.le_of_not_lt hlt_k
          have hsum : tpPrefix u r = tpWord pref - ((r - k : ℕ) : ℚ) * M := by
            have h1 : pref.length ≤ r := by omega
            rw [tpPrefix_append_of_ge pref _ h1, hpref_len, tpPrefix_const]
            ring
          rw [hsum, htp_pref] at htp
          have hM_nonneg : (0 : ℚ) ≤ M := by positivity
          have hrk_nonneg : (0 : ℚ) ≤ ((r - k : ℕ) : ℚ) := Nat.cast_nonneg _
          nlinarith
  · rw [prefixPreorder_iff]
    rintro (h2 | ⟨h1, htp⟩) u hu
    · exact (alreadySatisfies_iff _ _).1 h2 u
    · rw [mem_objTPsupGeOpen_iff] at hu ⊢
      rcases hu with ⟨j, hmj, hjtp⟩
      by_cases hjw : j ≤ w₁.length
      · exfalso
        apply h1
        rw [alreadySatisfies_objTPsupGeOpen_iff hm]
        refine ⟨j, hmj, hjw, ?_⟩
        rwa [tpPrefix_append_of_le w₁ u hjw] at hjtp
      · have hgt : w₁.length < j := Nat.lt_of_not_le hjw
        refine ⟨j, hmj, ?_⟩
        rw [tpPrefix_append_of_ge w₁ u (le_of_lt hgt)] at hjtp
        rw [tpPrefix_append_of_ge w₂ u (by omega), ← hlen]
        linarith

/-- `objTPsupGeOpen m` is step-monotonic for `m ≥ 1`. -/
theorem isStepMonotonic_objTPsupGeOpen {m : ℕ} (hm : 1 ≤ m) :
    IsStepMonotonic (objTPsupGeOpen m) := by
  rw [isStepMonotonic_iff]
  intro w₁ w₂ hlen
  by_cases h2 : AlreadySatisfies (objTPsupGeOpen m) w₂
  · exact Or.inl ((prefixPreorder_objTPsupGeOpen_iff hm hlen).2 (Or.inl h2))
  · by_cases h1 : AlreadySatisfies (objTPsupGeOpen m) w₁
    · exact Or.inr ((prefixPreorder_objTPsupGeOpen_iff hm hlen.symm).2 (Or.inl h1))
    · rcases le_total (tpWord w₁) (tpWord w₂) with hle | hle
      · exact Or.inl ((prefixPreorder_objTPsupGeOpen_iff hm hlen).2 (Or.inr ⟨h1, hle⟩))
      · exact Or.inr ((prefixPreorder_objTPsupGeOpen_iff hm hlen.symm).2 (Or.inr ⟨h2, hle⟩))

/-- `objMPsupGeOpen m i` is step-monotonic for `i ≥ 1`. -/
theorem isStepMonotonic_objMPsupGeOpen (m : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    IsStepMonotonic (objMPsupGeOpen m i) := by
  rw [isStepMonotonic_iff]
  intro w₁ w₂ hlen
  have hstep : ∀ a b : List ℚ, a.length = b.length →
      (∃ j, i ≤ j ∧ j ≤ b.length ∧ (-(1 : ℚ) / (m : ℚ)) ≤ mpWord (b.take j)) ∨
      ((¬ ∃ j, i ≤ j ∧ j ≤ a.length ∧ (-(1 : ℚ) / (m : ℚ)) ≤ mpWord (a.take j)) ∧
        tpWord a ≤ tpWord b) →
      PrefixPreorder (objMPsupGeOpen m i) a b := by
    intro a b hab hcond
    rw [prefixPreorder_iff]
    intro u hu
    rw [mem_objMPsupGeOpen_iff] at hu ⊢
    rcases hcond with ⟨j, hij, hjb, hmp⟩ | ⟨hna, htp⟩
    · refine ⟨j, hij, ?_⟩
      rw [mpPrefix_eq, tpPrefix_append_of_le b u hjb]
      have hlen_tk : (b.take j).length = j := List.length_take_of_le hjb
      rw [mpWord_eq_div, hlen_tk] at hmp
      exact hmp
    · rcases hu with ⟨j, hij, hmp⟩
      by_cases hja : j ≤ a.length
      · exfalso
        apply hna
        refine ⟨j, hij, hja, ?_⟩
        rw [mpPrefix_eq, tpPrefix_append_of_le a u hja] at hmp
        have hlen_tk : (a.take j).length = j := List.length_take_of_le hja
        rw [mpWord_eq_div, hlen_tk]
        exact hmp
      · have hgt : a.length < j := Nat.lt_of_not_le hja
        refine ⟨j, hij, ?_⟩
        rw [mpPrefix_eq, tpPrefix_append_of_ge a u (le_of_lt hgt)] at hmp
        rw [mpPrefix_eq, tpPrefix_append_of_ge b u (by omega), ← hab]
        have hj_pos : (0 : ℚ) < (j : ℚ) := by exact_mod_cast (show 0 < j by omega)
        exact le_trans hmp (div_le_div_of_nonneg_right (by linarith) (le_of_lt hj_pos))
  by_cases h2 : ∃ j, i ≤ j ∧ j ≤ w₂.length ∧ (-(1 : ℚ) / (m : ℚ)) ≤ mpWord (w₂.take j)
  · exact Or.inl (hstep w₁ w₂ hlen (Or.inl h2))
  · by_cases h1 : ∃ j, i ≤ j ∧ j ≤ w₁.length ∧ (-(1 : ℚ) / (m : ℚ)) ≤ mpWord (w₁.take j)
    · exact Or.inr (hstep w₂ w₁ hlen.symm (Or.inl h1))
    · rcases le_total (tpWord w₁) (tpWord w₂) with hle | hle
      · exact Or.inl (hstep w₁ w₂ hlen (Or.inr ⟨h1, hle⟩))
      · exact Or.inr (hstep w₂ w₁ hlen.symm (Or.inr ⟨h2, hle⟩))

/-- `objTPsupInfOpen m i` is step-monotonic. -/
theorem isStepMonotonic_objTPsupInfOpen (m i : ℕ) :
    IsStepMonotonic (objTPsupInfOpen m i) := by
  rw [isStepMonotonic_iff]
  intro w₁ w₂ hlen
  have hstep : ∀ a b : List ℚ, a.length = b.length →
      (∃ j, i ≤ j ∧ j ≤ b.length ∧ (m : ℚ) ≤ tpWord (b.take j)) ∨
      ((¬ ∃ j, i ≤ j ∧ j ≤ a.length ∧ (m : ℚ) ≤ tpWord (a.take j)) ∧ tpWord a ≤ tpWord b) →
      PrefixPreorder (objTPsupInfOpen m i) a b := by
    intro a b hab hcond
    rw [prefixPreorder_iff]
    intro u hu
    rw [mem_objTPsupInfOpen_iff] at hu ⊢
    rcases hcond with ⟨j, hij, hjb, htp⟩ | ⟨hna, htp⟩
    · refine ⟨j, hij, ?_⟩
      rwa [tpPrefix_append_of_le b u hjb]
    · rcases hu with ⟨j, hij, hjtp⟩
      by_cases hja : j ≤ a.length
      · exfalso
        apply hna
        refine ⟨j, hij, hja, ?_⟩
        rwa [tpPrefix_append_of_le a u hja] at hjtp
      · have hgt : a.length < j := Nat.lt_of_not_le hja
        refine ⟨j, hij, ?_⟩
        rw [tpPrefix_append_of_ge a u (le_of_lt hgt)] at hjtp
        rw [tpPrefix_append_of_ge b u (by omega), ← hab]
        linarith
  by_cases h2 : ∃ j, i ≤ j ∧ j ≤ w₂.length ∧ (m : ℚ) ≤ tpWord (w₂.take j)
  · exact Or.inl (hstep w₁ w₂ hlen (Or.inl h2))
  · by_cases h1 : ∃ j, i ≤ j ∧ j ≤ w₁.length ∧ (m : ℚ) ≤ tpWord (w₁.take j)
    · exact Or.inr (hstep w₂ w₁ hlen.symm (Or.inl h1))
    · rcases le_total (tpWord w₁) (tpWord w₂) with hle | hle
      · exact Or.inl (hstep w₁ w₂ hlen (Or.inr ⟨h1, hle⟩))
      · exact Or.inr (hstep w₂ w₁ hlen.symm (Or.inr ⟨h2, hle⟩))

/-! ### Length-Independent Monotonic Decompositions for Acyclic Arenas -/

/-- Open sub-objective `{ w | ∃ j ≥ 1, TP(w_{\le j}) ≥ m }` for `TPsupinf`. -/
def objTPsupInfOpenOne (m : ℕ) : Set (ωSequence ℚ) :=
  objTPsupInfOpen m 1

theorem mem_objTPsupInfOpenOne_iff (m : ℕ) (w : ωSequence ℚ) :
    w ∈ objTPsupInfOpenOne m ↔ ∃ j : ℕ, 1 ≤ j ∧ (m : ℚ) ≤ tpPrefix w j :=
  mem_objTPsupInfOpen_iff m 1 w

theorem isOpen_objTPsupInfOpenOne (m : ℕ) : IsOpen (objTPsupInfOpenOne m) := by
  exact isOpen_objTPsupInfOpen m 1

theorem isLengthIndepMonotonic_objTPsupInfOpenOne (m : ℕ) :
    IsLengthIndepMonotonic (objTPsupInfOpenOne m) := by
  rw [isLengthIndepMonotonic_iff]
  intro w₁ w₂
  have hstep : ∀ a b : List ℚ,
      (∃ j, 1 ≤ j ∧ j ≤ b.length ∧ (m : ℚ) ≤ tpWord (b.take j)) ∨
      ((¬ ∃ j, 1 ≤ j ∧ j ≤ a.length ∧ (m : ℚ) ≤ tpWord (a.take j)) ∧ tpWord a ≤ tpWord b) →
      PrefixPreorder (objTPsupInfOpenOne m) a b := by
    intro a b hcond
    rw [prefixPreorder_iff]
    intro u hu
    rw [mem_objTPsupInfOpenOne_iff] at hu ⊢
    rcases hcond with ⟨j, hj1, hjb, htp⟩ | ⟨hna, htp⟩
    · refine ⟨j, hj1, ?_⟩
      rwa [tpPrefix_append_of_le b u hjb]
    · rcases hu with ⟨j, hj1, hjtp⟩
      by_cases hja : j ≤ a.length
      · exfalso
        apply hna
        refine ⟨j, hj1, hja, ?_⟩
        rwa [tpPrefix_append_of_le a u hja] at hjtp
      · have hgt : a.length < j := Nat.lt_of_not_le hja
        let r := j - a.length
        have hr1 : 1 ≤ r := by omega
        refine ⟨b.length + r, by omega, ?_⟩
        rw [tpPrefix_append_of_ge a u (le_of_lt hgt)] at hjtp
        rw [tpPrefix_append_add]
        linarith
  by_cases h2 : ∃ j, 1 ≤ j ∧ j ≤ w₂.length ∧ (m : ℚ) ≤ tpWord (w₂.take j)
  · exact Or.inl (hstep w₁ w₂ (Or.inl h2))
  · by_cases h1 : ∃ j, 1 ≤ j ∧ j ≤ w₁.length ∧ (m : ℚ) ≤ tpWord (w₁.take j)
    · exact Or.inr (hstep w₂ w₁ (Or.inl h1))
    · rcases le_total (tpWord w₁) (tpWord w₂) with hle | hle
      · exact Or.inl (hstep w₁ w₂ (Or.inr ⟨h1, hle⟩))
      · exact Or.inr (hstep w₂ w₁ (Or.inr ⟨h2, hle⟩))

theorem mem_objTPsupInf_iff_openOne (w : ωSequence ℚ) :
    w ∈ objTPsupInf ↔ ∀ m : ℕ, 1 ≤ m → w ∈ objTPsupInfOpenOne m := by
  rw [mem_objTPsupInf_iff]
  constructor
  · intro h m hm
    exact h m hm 1 le_rfl
  · intro h m hm i hi
    rw [mem_objTPsupInfOpen_iff]
    let M : ℚ := (Finset.range i).sup' ⟨0, Finset.mem_range.2 (by omega)⟩ (fun j => tpPrefix w j)
    obtain ⟨K, hK⟩ := exists_nat_gt (max (m : ℚ) M)
    have hK1 : 1 ≤ K + 1 := Nat.succ_le_succ (Nat.zero_le K)
    have hmem := h (K + 1) hK1
    rw [mem_objTPsupInfOpenOne_iff] at hmem
    rcases hmem with ⟨j, hj1, htp⟩
    have hji : i ≤ j := by
      by_contra hlt
      have hlt' : j < i := Nat.lt_of_not_le hlt
      have hleM : tpPrefix w j ≤ M :=
        Finset.le_sup' (fun k => tpPrefix w k) (Finset.mem_range.2 hlt')
      have hM_lt : M < ((K + 1 : ℕ) : ℚ) := by
        have : max (m : ℚ) M < (K : ℚ) := hK
        push_cast
        linarith [le_max_right (m : ℚ) M]
      linarith
    have hm_le : (m : ℚ) ≤ ((K + 1 : ℕ) : ℚ) := by
      have : max (m : ℚ) M < (K : ℚ) := hK
      push_cast
      linarith [le_max_left (m : ℚ) M]
    exact ⟨j, hji, le_trans hm_le htp⟩

/-- Shifted weighted total payoff `m · TP(w) + |w|` for a finite word `w`. -/
def weightedTP (m : ℕ) (w : List ℚ) : ℚ :=
  (m : ℚ) * tpWord w + (w.length : ℚ)

theorem weightedTP_eq (m : ℕ) (w : List ℚ) :
    weightedTP m w = (m : ℚ) * tpWord w + (w.length : ℚ) := by rfl

theorem weightedTP_append (m : ℕ) (w₁ w₂ : List ℚ) :
    weightedTP m (w₁ ++ w₂) = weightedTP m w₁ + weightedTP m w₂ := by
  simp only [weightedTP_eq, tpWord_append, List.length_append, Nat.cast_add]
  ring

/-- Open length-independently monotonic sub-objective for `MPsupge`:
`{ w | ∃ j ≥ 1, m · TP(w_{\le j}) + j ≥ K }`. -/
def objMPsupGeOpenWeighted (m K : ℕ) : Set (ωSequence ℚ) :=
  { w | ∃ j : ℕ, 1 ≤ j ∧ (K : ℚ) ≤ weightedTP m (w.take j) }

theorem mem_objMPsupGeOpenWeighted_iff (m K : ℕ) (w : ωSequence ℚ) :
    w ∈ objMPsupGeOpenWeighted m K ↔ ∃ j : ℕ, 1 ≤ j ∧ (K : ℚ) ≤ weightedTP m (w.take j) := by rfl

theorem isOpen_objMPsupGeOpenWeighted (m K : ℕ) : IsOpen (objMPsupGeOpenWeighted m K) := by
  rw [ωSequence.isOpen_iff]
  intro w hw
  rw [mem_objMPsupGeOpenWeighted_iff] at hw
  rcases hw with ⟨j, hj1, hle⟩
  refine ⟨j, fun u => ?_⟩
  rw [mem_objMPsupGeOpenWeighted_iff]
  refine ⟨j, hj1, ?_⟩
  have htk : (w.take j ++ω u).take j = w.take j := by
    rw [ωSequence.take_append_of_le_length j (w.take j) u (by simp)]
    exact List.take_of_length_le (by simp)
  rwa [htk]

theorem isLengthIndepMonotonic_objMPsupGeOpenWeighted (m K : ℕ) :
    IsLengthIndepMonotonic (objMPsupGeOpenWeighted m K) := by
  rw [isLengthIndepMonotonic_iff]
  intro w₁ w₂
  have hstep : ∀ a b : List ℚ,
      (∃ j, 1 ≤ j ∧ j ≤ b.length ∧ (K : ℚ) ≤ weightedTP m (b.take j)) ∨
      ((¬ ∃ j, 1 ≤ j ∧ j ≤ a.length ∧ (K : ℚ) ≤ weightedTP m (a.take j)) ∧
        weightedTP m a ≤ weightedTP m b) →
      PrefixPreorder (objMPsupGeOpenWeighted m K) a b := by
    intro a b hcond
    rw [prefixPreorder_iff]
    intro u hu
    rw [mem_objMPsupGeOpenWeighted_iff] at hu ⊢
    rcases hcond with ⟨j, hj1, hjb, hw⟩ | ⟨hna, hw⟩
    · refine ⟨j, hj1, ?_⟩
      rwa [ωSequence.take_append_of_le_length j b u hjb]
    · rcases hu with ⟨j, hj1, hju⟩
      by_cases hja : j ≤ a.length
      · exfalso
        apply hna
        refine ⟨j, hj1, hja, ?_⟩
        rwa [ωSequence.take_append_of_le_length j a u hja] at hju
      · have hgt : a.length < j := Nat.lt_of_not_le hja
        let r := j - a.length
        have hr1 : 1 ≤ r := by omega
        have hj_eq : a.length + r = j := Nat.add_sub_cancel' (le_of_lt hgt)
        rw [← hj_eq, ← ωSequence.append_take, weightedTP_append] at hju
        refine ⟨b.length + r, by omega, ?_⟩
        rw [← ωSequence.append_take, weightedTP_append]
        linarith
  by_cases h2 : ∃ j, 1 ≤ j ∧ j ≤ w₂.length ∧ (K : ℚ) ≤ weightedTP m (w₂.take j)
  · exact Or.inl (hstep w₁ w₂ (Or.inl h2))
  · by_cases h1 : ∃ j, 1 ≤ j ∧ j ≤ w₁.length ∧ (K : ℚ) ≤ weightedTP m (w₁.take j)
    · exact Or.inr (hstep w₂ w₁ (Or.inl h1))
    · rcases le_total (weightedTP m w₁) (weightedTP m w₂) with hle | hle
      · exact Or.inl (hstep w₁ w₂ (Or.inr ⟨h1, hle⟩))
      · exact Or.inr (hstep w₂ w₁ (Or.inr ⟨h2, hle⟩))

theorem mem_objMPsupGe_iff_openWeighted (w : ωSequence ℚ) :
    w ∈ objMPsupGe ↔ ∀ m : ℕ, 1 ≤ m → ∀ K : ℕ, 1 ≤ K → w ∈ objMPsupGeOpenWeighted m K := by
  rw [mem_objMPsupGe_iff]
  constructor
  · intro h m hm K hK
    rw [mem_objMPsupGeOpenWeighted_iff]
    have hmem := h (2 * m) (by omega) (2 * K) (by omega)
    rw [mem_objMPsupGeOpen_iff] at hmem
    rcases hmem with ⟨j, hj, hmp⟩
    refine ⟨j, by omega, ?_⟩
    rw [mpPrefix_eq] at hmp
    have hj_pos : (0 : ℚ) < (j : ℚ) := by exact_mod_cast (show 0 < j by omega)
    have hmul : (-(1 : ℚ) / ((2 * m : ℕ) : ℚ)) * (j : ℚ) ≤ tpPrefix w j := by
      rwa [le_div_iff₀ hj_pos] at hmp
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    have h2m : ((2 * m : ℕ) : ℚ) = 2 * (m : ℚ) := by push_cast; ring
    rw [h2m] at hmul
    have h1 : -((j : ℚ) / 2) ≤ (m : ℚ) * tpPrefix w j := by
      have : (m : ℚ) * ((-(1 : ℚ) / (2 * (m : ℚ))) * (j : ℚ)) = -((j : ℚ) / 2) := by
        field_simp
      nlinarith
    have hjK : (2 * (K : ℚ)) ≤ (j : ℚ) := by exact_mod_cast hj
    rw [weightedTP_eq, ← tpPrefix_eq_tpWord_take, ωSequence.length_take]
    linarith
  · intro h m hm i hi
    rw [mem_objMPsupGeOpen_iff]
    let M : ℚ := (Finset.range i).sup' ⟨0, Finset.mem_range.2 (by omega)⟩
      (fun j => weightedTP m (w.take j))
    obtain ⟨K, hK⟩ := exists_nat_gt (max (0 : ℚ) M)
    have hmem := h m hm (K + 1) (Nat.succ_le_succ (Nat.zero_le K))
    rw [mem_objMPsupGeOpenWeighted_iff] at hmem
    rcases hmem with ⟨j, hj1, hwj⟩
    have hji : i ≤ j := by
      by_contra hlt
      have hlt' : j < i := Nat.lt_of_not_le hlt
      have hleM : weightedTP m (w.take j) ≤ M :=
        Finset.le_sup' (fun k => weightedTP m (w.take k)) (Finset.mem_range.2 hlt')
      have hM_lt : M < ((K + 1 : ℕ) : ℚ) := by
        have : max (0 : ℚ) M < (K : ℚ) := hK
        push_cast
        linarith [le_max_right (0 : ℚ) M]
      linarith
    refine ⟨j, hji, ?_⟩
    rw [mpPrefix_eq]
    have hj_pos : (0 : ℚ) < (j : ℚ) := by exact_mod_cast (show 0 < j by omega)
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    have hpos : (0 : ℚ) ≤ weightedTP m (w.take j) := by
      have : (0 : ℚ) ≤ ((K + 1 : ℕ) : ℚ) := Nat.cast_nonneg _
      linarith
    rw [weightedTP_eq, ← tpPrefix_eq_tpWord_take, ωSequence.length_take] at hpos
    rw [le_div_iff₀ hj_pos]
    have hneg : (-(1 : ℚ) / (m : ℚ)) * (j : ℚ) * (m : ℚ) = -(j : ℚ) := by
      field_simp
    nlinarith

/-! ### Integer Weights and Positive Scaling (`main.tex:608-614`) -/

/-- Over integer weights, `TPsupg` coincides with `limsup TP ≥ 1` (`main.tex:609`). -/
theorem mem_objTPsupGt_int_iff (w : ωSequence ℤ) :
    w.map (Int.cast : ℤ → ℚ) ∈ objTPsupGt ↔ (1 : EReal) ≤ limsupTP (w.map (Int.cast : ℤ → ℚ)) := by
  have h1 : (1 : EReal) = (((1 : ℚ) : ℝ) : EReal) := by norm_num
  rw [mem_objTPsupGt_iff, h1, limsupTP_eq, le_limsup_nat_rat_iff]
  constructor
  · rintro ⟨m, hm, h⟩ k hk i
    rcases h (i + 1) (Nat.succ_le_succ (Nat.zero_le i)) with ⟨j, hij, htp⟩
    have hsum_int : ∃ z : ℤ, tpPrefix (w.map (Int.cast : ℤ → ℚ)) j = (z : ℚ) := by
      refine ⟨(w.take j).sum, ?_⟩
      rw [tpPrefix_eq_tpWord_take, tpWord_eq_sum, ← ωSequence.map_take]
      induction (w.take j) with
      | nil => simp only [List.map_nil, List.sum_nil, Int.cast_zero]
      | cons a l ih => simp only [List.map_cons, List.sum_cons, Int.cast_add, ih]
    rcases hsum_int with ⟨z, hz⟩
    rw [hz] at htp
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    have hz_pos : (0 : ℤ) < z := by
      have : (0 : ℚ) < (z : ℚ) := lt_of_lt_of_le (div_pos one_pos hm_pos) htp
      exact_mod_cast this
    have hz1 : (1 : ℚ) ≤ (z : ℚ) := by exact_mod_cast (show (1 : ℤ) ≤ z by omega)
    refine ⟨j - 1, by omega, ?_⟩
    have hj_eq : j - 1 + 1 = j := by omega
    rw [hj_eq, hz]
    have hk_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
    have : (0 : ℚ) ≤ 1 / (k : ℚ) := div_nonneg zero_le_one (le_of_lt hk_pos)
    linarith
  · intro h
    refine ⟨2, by omega, fun i hi => ?_⟩
    rcases h 2 (by omega) (i - 1) with ⟨j, hij, htp⟩
    refine ⟨j + 1, by omega, ?_⟩
    linarith

/-- Positive rational scaling preserves `TPsupg` (`main.tex:611`). -/
theorem mem_objTPsupGt_scale {D : ℚ} (hD : 0 < D) (w : ωSequence ℚ) :
    w ∈ objTPsupGt ↔ w.map (D * ·) ∈ objTPsupGt := by
  have htp_map : ∀ j : ℕ, tpPrefix (w.map (D * ·)) j = D * tpPrefix w j := by
    intro j
    rw [tpPrefix_eq_tpWord_take, tpPrefix_eq_tpWord_take, tpWord_eq_sum, tpWord_eq_sum,
      ← ωSequence.map_take]
    induction (w.take j) with
    | nil => simp
    | cons a l ih => simp [ih, mul_add]
  rw [mem_objTPsupGt_iff, mem_objTPsupGt_iff]
  constructor
  · rintro ⟨m, hm, h⟩
    obtain ⟨k, hk⟩ := exists_nat_gt ((m : ℚ) / D)
    refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), fun i hi => ?_⟩
    rcases h i hi with ⟨j, hij, htp⟩
    refine ⟨j, hij, ?_⟩
    rw [htp_map j]
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    have hk_pos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos k
    have h1 : (1 : ℚ) / ((k + 1 : ℕ) : ℚ) ≤ D / (m : ℚ) := by
      rw [div_le_div_iff₀ hk_pos hm_pos, one_mul]
      have hkm : (m : ℚ) / D < ((k + 1 : ℕ) : ℚ) := by
        push_cast; linarith
      have : (m : ℚ) < D * ((k + 1 : ℕ) : ℚ) := by
        rwa [div_lt_iff₀ hD, mul_comm] at hkm
      linarith
    have h2 : D / (m : ℚ) ≤ D * tpPrefix w j := by
      have : D * ((1 : ℚ) / (m : ℚ)) = D / (m : ℚ) := by ring
      rw [← this]
      exact mul_le_mul_of_nonneg_left htp (le_of_lt hD)
    exact le_trans h1 h2
  · rintro ⟨m, hm, h⟩
    obtain ⟨k, hk⟩ := exists_nat_gt ((m : ℚ) * D)
    refine ⟨k + 1, Nat.succ_le_succ (Nat.zero_le k), fun i hi => ?_⟩
    rcases h i hi with ⟨j, hij, htp⟩
    rw [htp_map j] at htp
    refine ⟨j, hij, ?_⟩
    have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
    have hk_pos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos k
    have h1 : (1 : ℚ) / ((k + 1 : ℕ) : ℚ) ≤ (1 : ℚ) / ((m : ℚ) * D) := by
      apply one_div_le_one_div_of_le (mul_pos hm_pos hD)
      push_cast; linarith
    have h2 : (1 : ℚ) / ((m : ℚ) * D) ≤ tpPrefix w j := by
      rw [div_le_iff₀ (mul_pos hm_pos hD)]
      have h3 : 1 ≤ (m : ℚ) * (D * tpPrefix w j) := by
        rwa [div_le_iff₀ hm_pos, mul_comm] at htp
      linarith
    exact le_trans h1 h2

end Papers.arxiv_2406_17482
