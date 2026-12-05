module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kosolobov, "Closed Repeats",
   arXiv:2410.00209, https://arxiv.org/abs/2410.00209. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import Mathlib.Data.Nat.Log

import CslibFrontier.Probability.HashFamily.Collisions
import CslibFrontier.Probability.UniversalHash
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Timed Binary Search and Static FKS Perfect Hash Dictionary

This internal module provides two foundational word-RAM building blocks for Section 5,
Applications 2 and 3 of Dmitry Kosolobov, "Closed Repeats" (`arXiv:2410.00209`):

1. `lowerBoundTime`: timed binary search on `[lo, hi)` in `Cslib.Algorithms.Lean.TimeM ℕ`
   agreeing with `Cslib.Algorithms.Lean.lowerBound` and running in `O(c · log(hi - lo))` time.
2. `StaticDict`: a static Fredman–Komlós–Szemerédi (FKS) perfect hash dictionary
   (`[FredmanKomlosSzemeredi1984]`) built from Carter–Wegman two-universal hashing modulo a prime
   `p > U` via `Cslib.Probability.IsTwoUniversal`
   (`CslibFrontier.Probability.HashFamily.Collisions`), using `O(k)` machine words and answering
   every `lookup` in `≤ 4` steps (`O(1)` time).

## Main definitions

* `Papers.arxiv_2410_00209.lowerBoundTime`: timed binary search on `[lo, hi)`.
* `Papers.arxiv_2410_00209.FKSBucket`, `Papers.arxiv_2410_00209.StaticDict`:
  static FKS perfect hash dictionary.
* `Papers.arxiv_2410_00209.StaticDict.build`, `StaticDict.lookup`, `StaticDict.wordSpace`.

## Main results

* `Papers.arxiv_2410_00209.lowerBoundTime_ret`, `lowerBoundTime_time_le`.
* `Papers.arxiv_2410_00209.StaticDict.lookup_time_le`: `≤ 4` steps worst-case lookup time.
* `Papers.arxiv_2410_00209.StaticDict.lookup_build_eq`: exact key-value lookup on `build`.
* `Papers.arxiv_2410_00209.StaticDict.wordSpace_build_le`: `O(k)` word-space bound.
-/

public section

namespace Papers.arxiv_2410_00209

open Cslib.Algorithms.Lean Cslib.Probability
open scoped BigOperators ENNReal

/-! ## Timed Binary Search (`Cslib.Algorithms.Lean.lowerBound`) -/

section TimedBinarySearch

/-- Timed binary search on `[lo, hi)`, mirroring `Cslib.Algorithms.Lean.lowerBound` and charging
each probe's cost in `TimeM ℕ`. -/
@[expose] def lowerBoundTime (f : ℕ → TimeM ℕ Bool) (lo hi : ℕ) : TimeM ℕ ℕ :=
  if _ : lo < hi then do
    let b ← f ((lo + hi) / 2)
    if b then lowerBoundTime f ((lo + hi) / 2 + 1) hi else lowerBoundTime f lo ((lo + hi) / 2)
  else
    pure lo
termination_by hi - lo
decreasing_by all_goals omega

theorem lowerBoundTime_ret (f : ℕ → TimeM ℕ Bool) (lo hi : ℕ) :
    (lowerBoundTime f lo hi).ret = lowerBound (fun m => (f m).ret) lo hi := by
  fun_induction lowerBoundTime f lo hi with
  | case1 lo hi hlt ihR ihL =>
    rw [lowerBound]
    simp only [hlt, ↓reduceDIte, TimeM.ret_bind]
    cases hb : (f ((lo + hi) / 2)).ret with
    | true => simpa [hb] using ihR
    | false => simpa [hb] using ihL
  | case2 lo hi hge =>
    rw [lowerBound]
    simp only [hge, ↓reduceDIte]
    rfl

private theorem nat_log_half_lt {d : ℕ} (hd : 2 ≤ d) :
    Nat.log 2 (d / 2) + 1 ≤ Nat.log 2 d := by
  have hpow : 2 ^ (Nat.log 2 (d / 2) + 1) ≤ d := by
    rw [pow_succ']
    have := Nat.pow_log_le_self 2 (show d / 2 ≠ 0 by omega)
    omega
  exact Nat.le_log_of_pow_le (by omega) hpow

theorem lowerBoundTime_time_le (f : ℕ → TimeM ℕ Bool) {lo hi c : ℕ}
    (hc : ∀ m, lo ≤ m → m < hi → (f m).time ≤ c) :
    (lowerBoundTime f lo hi).time ≤ if lo < hi then c * (Nat.log 2 (hi - lo) + 1) else 0 := by
  fun_induction lowerBoundTime f lo hi with
  | case1 lo hi hlt ihR ihL =>
    simp only [hlt, ↓reduceIte, TimeM.time_bind]
    have hfm : (f ((lo + hi) / 2)).time ≤ c := hc ((lo + hi) / 2) (by omega) (by omega)
    cases hb : (f ((lo + hi) / 2)).ret with
    | true =>
      simp only [↓reduceIte]
      have hrec := ihR fun m hm1 hm2 => hc m (by omega) hm2
      split_ifs at hrec with hsub
      · have hhalf : hi - ((lo + hi) / 2 + 1) ≤ (hi - lo) / 2 := by omega
        have hd2 : 2 ≤ hi - lo := by omega
        have hlog : Nat.log 2 (hi - ((lo + hi) / 2 + 1)) + 1 ≤ Nat.log 2 (hi - lo) :=
          le_trans (Nat.add_le_add_right (Nat.log_mono_right hhalf) 1) (nat_log_half_lt hd2)
        have hmul : c * (Nat.log 2 (hi - ((lo + hi) / 2 + 1)) + 1) ≤ c * Nat.log 2 (hi - lo) :=
          Nat.mul_le_mul_left c hlog
        have hexp : c * (Nat.log 2 (hi - lo) + 1) = c + c * Nat.log 2 (hi - lo) := by ring
        omega
      · have : c ≤ c * (Nat.log 2 (hi - lo) + 1) :=
          Nat.le_mul_of_pos_right c (Nat.succ_pos _)
        omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hrec := ihL fun m hm1 hm2 => hc m hm1 (by omega)
      split_ifs at hrec with hsub
      · have hhalf : (lo + hi) / 2 - lo ≤ (hi - lo) / 2 := by omega
        have hd2 : 2 ≤ hi - lo := by omega
        have hlog : Nat.log 2 ((lo + hi) / 2 - lo) + 1 ≤ Nat.log 2 (hi - lo) :=
          le_trans (Nat.add_le_add_right (Nat.log_mono_right hhalf) 1) (nat_log_half_lt hd2)
        have hmul : c * (Nat.log 2 ((lo + hi) / 2 - lo) + 1) ≤ c * Nat.log 2 (hi - lo) :=
          Nat.mul_le_mul_left c hlog
        have hexp : c * (Nat.log 2 (hi - lo) + 1) = c + c * Nat.log 2 (hi - lo) := by ring
        omega
      · have : c ≤ c * (Nat.log 2 (hi - lo) + 1) :=
          Nat.le_mul_of_pos_right c (Nat.succ_pos _)
        omega
  | case2 lo hi hge =>
    simp [hge, TimeM.time_pure]

theorem array_foldl_add_eq_sum {β : Type*} (a : Array β) (f : β → ℕ) (init : ℕ) :
    a.foldl (fun acc x => acc + f x) init = init + (a.toList.map f).sum := by
  rw [← Array.foldl_toList]
  generalize a.toList = l
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

end TimedBinarySearch

/-! ## Carter–Wegman Two-Universal Hashing and Static FKS Dictionary -/

section StaticFKSDictionary

/-- Carter–Wegman seed space `(a, b) ∈ (ZMod p) \ {0} × ZMod p`. -/
private abbrev CWSeed (p : ℕ) := { a : ZMod p // a ≠ 0 } × ZMod p

private theorem cwSeedNonempty {p : ℕ} [Fact (Nat.Prime p)] : Nonempty (CWSeed p) :=
  ⟨⟨⟨1, one_ne_zero⟩, 0⟩⟩

/-- Carter–Wegman hash function `h_{a,b}(x) = ((a * x + b).val) % m` on `ZMod p`. -/
private def cwHash (p m : ℕ) (hm : 0 < m) (s : CWSeed p) (x : ZMod p) : Fin m :=
  ⟨(s.1.1 * x + s.2).val % m, Nat.mod_lt _ hm⟩

private theorem cwHash_val_natCast {p m : ℕ} [NeZero p] (hm : 0 < m) (s : CWSeed p) (x : ℕ) :
    (cwHash p m hm s (x : ZMod p)).1 = ((s.1.1.val * x + s.2.val) % p) % m := by
  dsimp only [cwHash]
  congr 1
  rw [ZMod.val_add, ZMod.val_mul, ZMod.val_natCast]
  rw [Nat.mod_add_mod, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

/-- Carter–Wegman hashing over a prime field `ZMod p` is two-universal (`[CarterWegman1979]`). -/
private theorem cwHash_isTwoUniversal {p m : ℕ} [Fact (Nat.Prime p)] (hm : 0 < m) :
    have : Nonempty (CWSeed p) := cwSeedNonempty
    IsTwoUniversal (PMF.uniformOfFintype (CWSeed p)) (cwHash p m hm) := by
  have hp : Nat.Prime p := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have : Nonempty (CWSeed p) := cwSeedNonempty
  rw [isTwoUniversal_uniformOfFintype_iff]
  intro x y hxy
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  refine le_trans (b := (((Finset.univ : Finset (CWSeed p)).filter fun s =>
      cwHash p m hm s x = cwHash p m hm s y).card : ℝ) / (Fintype.card (CWSeed p) : ℝ))
    (le_of_eq ?_) ?_
  · congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp
  have hcard_seed : Fintype.card (CWSeed p) = (p - 1) * p := by
    rw [Fintype.card_prod, ZMod.card p]
    congr 1
    rw [Fintype.card_subtype_compl, ZMod.card p, Fintype.card_unique]
  let Scoll := (Finset.univ : Finset (CWSeed p)).filter fun s =>
    cwHash p m hm s x = cwHash p m hm s y
  let Pcoll := ((Finset.univ : Finset (ZMod p)).offDiag).filter fun uv =>
    uv.1.val % m = uv.2.val % m
  have hbij : Scoll.card = Pcoll.card := by
    apply Finset.card_bij (fun s _ => (s.1.1 * x + s.2, s.1.1 * y + s.2))
    · intro s hs
      have hceq := (Finset.mem_filter.mp hs).2
      have hval : (s.1.1 * x + s.2).val % m = (s.1.1 * y + s.2).val % m :=
        congrArg Fin.val hceq
      have hne : s.1.1 * x + s.2 ≠ s.1.1 * y + s.2 := by
        intro heq
        have h1 : s.1.1 * x = s.1.1 * y := add_right_cancel heq
        exact hxy (mul_left_cancel₀ s.1.2 h1)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩, hval⟩
    · intro s₁ _ s₂ _ heq
      obtain ⟨h1, h2⟩ := Prod.mk.inj heq
      have hdiff : (s₁.1.1 - s₂.1.1) * (x - y) = 0 := by
        have : s₁.1.1 * (x - y) = s₂.1.1 * (x - y) := by
          calc s₁.1.1 * (x - y) = (s₁.1.1 * x + s₁.2) - (s₁.1.1 * y + s₁.2) := by ring
            _ = (s₂.1.1 * x + s₂.2) - (s₂.1.1 * y + s₂.2) := by rw [h1, h2]
            _ = s₂.1.1 * (x - y) := by ring
        rw [sub_mul]
        exact sub_eq_zero.mpr this
      have ha : s₁.1.1 = s₂.1.1 := sub_eq_zero.mp
        ((mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hxy))
      have hb : s₁.2 = s₂.2 := by
        rw [ha] at h1
        exact add_left_cancel h1
      exact Prod.ext (Subtype.ext ha) hb
    · intro ⟨u, v⟩ huv
      obtain ⟨hoff, hmod⟩ := Finset.mem_filter.mp huv
      have hne : u ≠ v := (Finset.mem_offDiag.mp hoff).2.2
      let a : ZMod p := (u - v) * (x - y)⁻¹
      have ha : a ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hne) (inv_ne_zero (sub_ne_zero.mpr hxy))
      let b : ZMod p := u - a * x
      have hax : a * x + b = u := by dsimp only [b]; ring
      have hay : a * y + b = v := by
        dsimp only [a, b]
        have hxy0 : x - y ≠ 0 := sub_ne_zero.mpr hxy
        calc (u - v) * (x - y)⁻¹ * y + (u - (u - v) * (x - y)⁻¹ * x)
            = u - (u - v) * ((x - y)⁻¹ * (x - y)) := by ring
          _ = u - (u - v) * 1 := by rw [inv_mul_cancel₀ hxy0]
          _ = v := by ring
      refine ⟨(⟨a, ha⟩, b), ?_, Prod.ext hax hay⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.ext ?_⟩
      change (a * x + b).val % m = (a * y + b).val % m
      rw [hax, hay]
      exact hmod
  have hPcoll_le : Pcoll.card ≤ p * ((p - 1) / m) := by
    have hsplit : Pcoll = (Finset.univ : Finset (ZMod p)).biUnion fun u =>
        ((Finset.univ : Finset (ZMod p)).filter fun v => v ≠ u ∧ v.val % m = u.val % m).map
          ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨u, v⟩
      simp only [Pcoll, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_map]
      constructor
      · rintro ⟨huv, hmod⟩
        exact ⟨u, v, ⟨Ne.symm huv, hmod.symm⟩, rfl⟩
      · rintro ⟨u', v', ⟨hvu, hmod⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        exact ⟨Ne.symm hvu, hmod.symm⟩
    rw [hsplit, Finset.card_biUnion]
    · calc ∑ u : ZMod p,
            (((Finset.univ : Finset (ZMod p)).filter fun v => v ≠ u ∧ v.val % m = u.val % m).map
              ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩).card
          ≤ ∑ _u : ZMod p, (p - 1) / m := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [Finset.card_map]
            let T := (Finset.range ((p - 1) / m + 1)).erase (u.val / m)
            have hTcard : T.card = (p - 1) / m := by
              have hmem : u.val / m ∈ Finset.range ((p - 1) / m + 1) := by
                rw [Finset.mem_range]
                have hu_lt : u.val < p := ZMod.val_lt u
                have hdiv_le : u.val / m ≤ (p - 1) / m := Nat.div_le_div_right (by omega)
                omega
              dsimp only [T]
              rw [Finset.card_erase_of_mem hmem, Finset.card_range, Nat.add_sub_cancel]
            rw [← hTcard]
            refine Finset.card_le_card_of_injOn (fun v : ZMod p => v.val / m) ?_ ?_
            · intro v hv
              obtain ⟨hvu, hmod⟩ := (Finset.mem_filter.mp hv).2
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr ?_⟩
              · intro hdiv_eq
                dsimp only at hdiv_eq
                apply hvu
                apply ZMod.val_injective
                have h1 := Nat.div_add_mod v.val m
                have h2 := Nat.div_add_mod u.val m
                rw [hdiv_eq, hmod] at h1
                omega
              · dsimp only
                have hv_lt : v.val < p := ZMod.val_lt v
                have hdiv_le : v.val / m ≤ (p - 1) / m := Nat.div_le_div_right (by omega)
                omega
            · intro v₁ hv₁ v₂ hv₂ hdiv_eq
              dsimp only at hdiv_eq
              have hmod1 := (Finset.mem_filter.mp hv₁).2.2
              have hmod2 := (Finset.mem_filter.mp hv₂).2.2
              apply ZMod.val_injective
              have h1 := Nat.div_add_mod v₁.val m
              have h2 := Nat.div_add_mod v₂.val m
              rw [hdiv_eq, hmod1, ← hmod2] at h1
              omega
        _ = p * ((p - 1) / m) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card p, smul_eq_mul]
    · intro u₁ _ u₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      obtain ⟨v₁, _, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨v₂, _, heq⟩ := Finset.mem_map.mp hx₂
      exact hne (Prod.mk.inj heq).1.symm
  have hmul_nat : Scoll.card * m ≤ (p - 1) * p := by
    rw [hbij]
    calc Pcoll.card * m ≤ (p * ((p - 1) / m)) * m := Nat.mul_le_mul_right m hPcoll_le
      _ = p * (m * ((p - 1) / m)) := by ring
      _ ≤ p * (p - 1) := Nat.mul_le_mul_left p (Nat.mul_div_le (p - 1) m)
      _ = (p - 1) * p := Nat.mul_comm p (p - 1)
  have hseed_pos : (0 : ℝ) < (Fintype.card (CWSeed p) : ℝ) := by
    rw [hcard_seed]
    exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  rw [inv_eq_one_div, div_le_div_iff₀ hseed_pos hm_pos, one_mul, hcard_seed]
  exact_mod_cast hmul_nat

/-- If an event has outer measure `≤ 1 / 2` under a PMF, some outcome lies outside it. -/
private theorem exists_not_mem_of_toOuterMeasure_le_half {ι : Type*} (μ : PMF ι) {bad : Set ι}
    (hbad : μ.toOuterMeasure bad ≤ 2⁻¹) : ∃ i, i ∉ bad := by
  by_contra h
  push Not at h
  have huniv : bad = Set.univ := Set.eq_univ_of_forall h
  rw [huniv, PMF.toOuterMeasure_apply] at hbad
  have h1 : (∑' a, (Set.univ : Set ι).indicator μ a) = 1 := by
    simp
  rw [h1] at hbad
  have hlt : (2⁻¹ : ℝ≥0∞) < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
  exact not_lt_of_ge hbad hlt

private theorem exists_top_cwSeed {p m : ℕ} [Fact (Nat.Prime p)] (hm : 0 < m)
    (S : Finset (ZMod p)) (hSm : S.card ≤ m) :
    ∃ s : CWSeed p,
      ∑ j : Fin m, (S.filter fun x => cwHash p m hm s x = j).card ^ 2 ≤ 4 * S.card := by
  have : Nonempty (CWSeed p) := cwSeedNonempty
  have htu := cwHash_isTwoUniversal (p := p) hm
  have hbad := htu.toOuterMeasure_four_mul_lt_sum_card_filter_sq_le S (by simpa using hSm)
  obtain ⟨s, hs⟩ := exists_not_mem_of_toOuterMeasure_le_half _ hbad
  exact ⟨s, Nat.le_of_not_lt hs⟩

private theorem exists_inj_cwSeed {p m : ℕ} [Fact (Nat.Prime p)] (hm : 0 < m)
    (S : Finset (ZMod p)) (hSm : S.card ^ 2 ≤ m) :
    ∃ s : CWSeed p, Set.InjOn (cwHash p m hm s) S := by
  have : Nonempty (CWSeed p) := cwSeedNonempty
  have htu := cwHash_isTwoUniversal (p := p) hm
  have hbad := htu.toOuterMeasure_not_injOn_le S (by simpa using hSm)
  obtain ⟨s, hs⟩ := exists_not_mem_of_toOuterMeasure_le_half _ hbad
  exact ⟨s, Classical.not_not.mp hs⟩

/-! ### Abstracted Prime and Seed Selectors (Keeping `StaticDict.build` Lightweight) -/

private noncomputable def fksPrime (U : ℕ) : ℕ :=
  Classical.choose (Nat.exists_infinite_primes (max U 2 + 1))

private theorem fksPrime_prime (U : ℕ) : Nat.Prime (fksPrime U) :=
  (Classical.choose_spec (Nat.exists_infinite_primes (max U 2 + 1))).2

private theorem fksPrime_gt (U : ℕ) : U < fksPrime U := by
  have h := (Classical.choose_spec (Nat.exists_infinite_primes (max U 2 + 1))).1
  dsimp only [fksPrime]
  omega

private noncomputable def fksTopSeed {p m : ℕ} [Fact (Nat.Prime p)] (hm : 0 < m)
    (S : Finset (ZMod p)) (hSm : S.card ≤ m) : CWSeed p :=
  Classical.choose (exists_top_cwSeed hm S hSm)

private theorem fksTopSeed_spec {p m : ℕ} [Fact (Nat.Prime p)] (hm : 0 < m)
    (S : Finset (ZMod p)) (hSm : S.card ≤ m) :
    ∑ j : Fin m, (S.filter fun x => cwHash p m hm (fksTopSeed hm S hSm) x = j).card ^ 2 ≤
      4 * S.card :=
  Classical.choose_spec (exists_top_cwSeed hm S hSm)

private noncomputable def fksSubSeed {p m : ℕ} [Fact (Nat.Prime p)] (hm : 0 < m)
    (S : Finset (ZMod p)) (hSm : S.card ^ 2 ≤ m) : CWSeed p :=
  Classical.choose (exists_inj_cwSeed hm S hSm)

private theorem fksSubSeed_spec {p m : ℕ} [Fact (Nat.Prime p)] (hm : 0 < m)
    (S : Finset (ZMod p)) (hSm : S.card ^ 2 ≤ m) :
    Set.InjOn (cwHash p m hm (fksSubSeed hm S hSm)) S :=
  Classical.choose_spec (exists_inj_cwSeed hm S hSm)

/-- One secondary FKS bucket storing a Carter–Wegman seed `(a, b)` and a collision-free table. -/
structure FKSBucket (V : Type*) where
  /-- Multiplicative hash parameter `a ∈ [1, prime)`. -/
  a : ℕ
  /-- Additive hash parameter `b ∈ [0, prime)`. -/
  b : ℕ
  /-- Secondary hash table of size `b_j ^ 2`. -/
  table : Array (Option (ℕ × V))

/-- Static FKS perfect hash dictionary (`[FredmanKomlosSzemeredi1984]`) over `ℕ` keys `< U` with
`O(k)` words of space and `O(1)` worst-case lookup time. -/
structure StaticDict (V : Type*) where
  /-- Prime modulus `p > U`. -/
  prime : ℕ
  /-- Top-level multiplicative parameter `a`. -/
  a : ℕ
  /-- Top-level additive parameter `b`. -/
  b : ℕ
  /-- Array of secondary buckets. -/
  buckets : Array (FKSBucket V)

namespace StaticDict

variable {V : Type*}

/-- `O(1)` worst-case lookup in `StaticDict` (at most `4` steps in `TimeM ℕ`). -/
@[expose] def lookup (d : StaticDict V) (x : ℕ) : TimeM ℕ (Option V) :=
  if h1 : 0 < d.buckets.size then
    let j := ((d.a * x + d.b) % d.prime) % d.buckets.size
    let bkt := d.buckets[j]'(Nat.mod_lt _ h1)
    if h2 : 0 < bkt.table.size then
      let s := ((bkt.a * x + bkt.b) % d.prime) % bkt.table.size
      match bkt.table[s]'(Nat.mod_lt _ h2) with
      | some (k, v) => ⟨if k = x then some v else none, 4⟩
      | none => ⟨none, 4⟩
    else
      ⟨none, 2⟩
  else
    ⟨none, 1⟩

theorem lookup_time_le (d : StaticDict V) (x : ℕ) : (d.lookup x).time ≤ 4 := by
  unfold lookup
  by_cases h1 : 0 < d.buckets.size
  · simp only [h1, ↓reduceDIte]
    have hbkt_lt : ((d.a * x + d.b) % d.prime) % d.buckets.size < d.buckets.size :=
      Nat.mod_lt _ h1
    by_cases h2 : 0 < (d.buckets[((d.a * x + d.b) % d.prime) % d.buckets.size]'hbkt_lt).table.size
    · simp only [h2, ↓reduceDIte]
      generalize (d.buckets[((d.a * x + d.b) % d.prime) % d.buckets.size]'hbkt_lt).table[
        (((d.buckets[((d.a * x + d.b) % d.prime) % d.buckets.size]'hbkt_lt).a * x +
          (d.buckets[((d.a * x + d.b) % d.prime) % d.buckets.size]'hbkt_lt).b) % d.prime) %
        (d.buckets[((d.a * x + d.b) % d.prime) % d.buckets.size]'hbkt_lt).table.size]'(
          Nat.mod_lt _ h2) = slot
      cases slot with
      | none => exact le_rfl
      | some _ => exact le_rfl
    · simp only [h2, ↓reduceDIte]; decide
  · simp only [h1, ↓reduceDIte]; decide

/-- Word space of a `StaticDict`, charging `vSpace v` words for each stored value `v`, `2` words
per occupied slot, `1` word per empty slot, `3` header words per bucket, and `3` top-level words. -/
@[expose] def wordSpace (vSpace : V → ℕ) (d : StaticDict V) : ℕ :=
  3 + d.buckets.foldl (fun acc bkt =>
    acc + 3 + bkt.table.foldl (fun s e =>
      s + match e with | none => 1 | some (_, v) => 2 + vSpace v) 0) 0

/-- Direct placement of `entries` into a secondary table of size `m` indexed by `slot`. -/
private def fillTable (m : ℕ) (slot : ℕ → ℕ) (entries : List (ℕ × V)) :
    Array (Option (ℕ × V)) :=
  Array.ofFn fun i : Fin m => entries.find? fun p => decide (slot p.1 % m = i.1)

/-- Build one secondary bucket for top-level bucket index `j`. -/
private noncomputable def mkBucket {p m₁ : ℕ} [Fact (Nat.Prime p)] (hm : 0 < m₁)
    (entries : List (ℕ × V)) (S : Finset (ZMod p)) (s₁ : CWSeed p) (j : Fin m₁) : FKSBucket V :=
  let sub := entries.filter fun e => decide (((s₁.1.1.val * e.1 + s₁.2.val) % p) % m₁ = j.1)
  let Sj := S.filter fun z => cwHash p m₁ hm s₁ z = j
  if hSj : 0 < Sj.card then
    let m₂ := Sj.card ^ 2
    let s₂ := fksSubSeed (p := p) (m := m₂) (Nat.pow_pos hSj) Sj le_rfl
    { a := s₂.1.1.val
      b := s₂.2.val
      table := fillTable m₂ (fun x => (s₂.1.1.val * x + s₂.2.val) % p) sub }
  else
    { a := 1, b := 0, table := #[] }

/-- Construct a `StaticDict` for key-value pairs `entries` with keys `< U`. -/
noncomputable def build (U : ℕ) (entries : List (ℕ × V)) : StaticDict V :=
  let p := fksPrime U
  have : Fact (Nat.Prime p) := ⟨fksPrime_prime U⟩
  if hm : 0 < entries.length then
    let m₁ := entries.length
    let S : Finset (ZMod p) := (entries.map fun e => (e.1 : ZMod p)).toFinset
    have hSm : S.card ≤ m₁ := le_trans (List.toFinset_card_le _) (by simp [m₁])
    let s₁ := fksTopSeed (p := p) hm S hSm
    { prime := p
      a := s₁.1.1.val
      b := s₁.2.val
      buckets := Array.ofFn (mkBucket hm entries S s₁) }
  else
    { prime := p, a := 1, b := 0, buckets := #[] }

/-- Exactness of `StaticDict.lookup` on `StaticDict.build`: whenever `entries` has distinct keys
all `< U`, `(build U entries).lookup x` returns `some v` iff `(x, v) ∈ entries`. -/
theorem lookup_build_eq {U : ℕ} {entries : List (ℕ × V)}
    (hnodup : (entries.map Prod.fst).Nodup) (hbound : ∀ e ∈ entries, e.1 < U) (x : ℕ) :
    ((build U entries).lookup x).ret = (entries.find? fun e => decide (e.1 = x)).map Prod.snd := by
  unfold build
  dsimp only
  set p := fksPrime U
  have hp : Nat.Prime p := fksPrime_prime U
  have hp_gt : U < p := fksPrime_gt U
  have : Fact (Nat.Prime p) := ⟨hp⟩
  by_cases hm : 0 < entries.length
  · simp only [hm, ↓reduceDIte]
    set m₁ := entries.length
    set S : Finset (ZMod p) := (entries.map fun e => (e.1 : ZMod p)).toFinset
    have hSm : S.card ≤ m₁ := le_trans (List.toFinset_card_le _) (by simp [m₁])
    set s₁ := fksTopSeed (p := p) hm S hSm
    have hkey_inj : ∀ e₁ ∈ entries, ∀ e₂ ∈ entries,
        (e₁.1 : ZMod p) = (e₂.1 : ZMod p) → e₁ = e₂ := by
      intro e₁ h₁ e₂ h₂ hcast
      have h1lt : e₁.1 < p := lt_trans (hbound e₁ h₁) hp_gt
      have h2lt : e₂.1 < p := lt_trans (hbound e₂ h₂) hp_gt
      have hval : e₁.1 = e₂.1 := by
        have := congrArg ZMod.val hcast
        rwa [ZMod.val_natCast_of_lt h1lt, ZMod.val_natCast_of_lt h2lt] at this
      obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem h₁
      obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem h₂
      have hi : i₁ = i₂ := by
        have hpw := List.pairwise_iff_getElem.mp hnodup
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact (hpw i₁ i₂ (by simpa using hi₁) (by simpa using hi₂) hlt) (by simpa using hval)
        · exact (hpw i₂ i₁ (by simpa using hi₂) (by simpa using hi₁) hlt)
            (by simpa using hval.symm)
      subst hi; rfl
    unfold lookup
    dsimp only
    have hm_len : 0 < entries.length := hm
    simp only [Array.size_ofFn, Array.getElem_ofFn, hm_len, ↓reduceDIte]
    set j : Fin m₁ := ⟨((s₁.1.1.val * x + s₁.2.val) % p) % m₁, Nat.mod_lt _ hm⟩
    set sub := entries.filter fun e => decide (((s₁.1.1.val * e.1 + s₁.2.val) % p) % m₁ = j.1)
    set Sj := S.filter fun z => cwHash p m₁ hm s₁ z = j
    have hlookup_step : ∀ bkt : FKSBucket V, mkBucket hm entries S s₁ j = bkt →
        (if h2 : 0 < bkt.table.size then
          match bkt.table[((bkt.a * x + bkt.b) % p) % bkt.table.size]'(Nat.mod_lt _ h2) with
          | some (k, v) => if k = x then some v else none
          | none => none
        else none) = (entries.find? fun e => decide (e.1 = x)).map Prod.snd →
        (if h2 : 0 < (mkBucket hm entries S s₁ j).table.size then
          match (mkBucket hm entries S s₁ j).table[(((mkBucket hm entries S s₁ j).a * x +
              (mkBucket hm entries S s₁ j).b) % p) % (mkBucket hm entries S s₁ j).table.size]'(
                Nat.mod_lt _ h2) with
          | some (k, v) =>
              ({ ret := if k = x then some v else none, time := 4 } : TimeM ℕ (Option V))
          | none => ⟨none, 4⟩
        else ⟨none, 2⟩).ret = (entries.find? fun e => decide (e.1 = x)).map Prod.snd := by
      intro bkt hbk hres
      rw [hbk, ← hres]
      split_ifs with h2
      · cases bkt.table[((bkt.a * x + bkt.b) % p) % bkt.table.size]'(Nat.mod_lt _ h2) with
        | none => rfl
        | some kv => rfl
      · rfl
    cases hfind : entries.find? (fun e => decide (e.1 = x)) with
    | some e =>
      have he_mem : e ∈ entries := List.mem_of_find?_eq_some hfind
      have he_key : e.1 = x := by simpa using List.find?_some hfind
      have he_sub : e ∈ sub := List.mem_filter.mpr ⟨he_mem, by simp [he_key, j]⟩
      have he_Sj : (e.1 : ZMod p) ∈ Sj := by
        rw [Finset.mem_filter]
        refine ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨e, he_mem, rfl⟩), Fin.ext ?_⟩
        rw [cwHash_val_natCast, he_key]
      have hSj_pos : 0 < Sj.card := Finset.card_pos.mpr ⟨_, he_Sj⟩
      set m₂ := Sj.card ^ 2
      have hm₂ : 0 < m₂ := Nat.pow_pos hSj_pos
      set s₂ := fksSubSeed (p := p) (m := m₂) hm₂ Sj le_rfl
      have hs₂_inj : Set.InjOn (cwHash p m₂ hm₂ s₂) Sj := fksSubSeed_spec hm₂ Sj le_rfl
      have hbkt_eq : mkBucket hm entries S s₁ j =
          { a := s₂.1.1.val, b := s₂.2.val,
            table := fillTable m₂ (fun y => (s₂.1.1.val * y + s₂.2.val) % p) sub } := by
        have hSj' : 0 < (S.filter fun z => cwHash p m₁ hm s₁ z = j).card := hSj_pos
        unfold mkBucket
        simp only [hSj', ↓reduceDIte]
        rfl
      rw [← hfind]
      apply hlookup_step _ hbkt_eq
      rw [hfind]
      simp only [Option.map_some, fillTable, Array.size_ofFn, Array.getElem_ofFn, hm₂, ↓reduceDIte]
      set s := ((s₂.1.1.val * x + s₂.2.val) % p) % m₂
      have hsub_find : sub.find? (fun e' =>
          decide (((s₂.1.1.val * e'.1 + s₂.2.val) % p) % m₂ = s)) = some e := by
        cases hf : sub.find? (fun e' =>
            decide (((s₂.1.1.val * e'.1 + s₂.2.val) % p) % m₂ = s)) with
        | none =>
          have hno := List.find?_eq_none.mp hf e he_sub
          simp [he_key, s] at hno
        | some e' =>
          have he'_sub := List.mem_of_find?_eq_some hf
          have he'_mem := (List.mem_filter.mp he'_sub).1
          have he'_j : ((s₁.1.1.val * e'.1 + s₁.2.val) % p) % m₁ = j.1 := by
            simpa using (List.mem_filter.mp he'_sub).2
          have he'_Sj : (e'.1 : ZMod p) ∈ Sj := by
            rw [Finset.mem_filter]
            refine ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨e', he'_mem, rfl⟩), Fin.ext ?_⟩
            rw [cwHash_val_natCast]
            exact he'_j
          have he'_s : ((s₂.1.1.val * e'.1 + s₂.2.val) % p) % m₂ = s := by
            simpa using List.find?_some hf
          have hhash_eq : cwHash p m₂ hm₂ s₂ (e'.1 : ZMod p) =
              cwHash p m₂ hm₂ s₂ (e.1 : ZMod p) := by
            apply Fin.ext
            rw [cwHash_val_natCast, cwHash_val_natCast, he_key]
            exact he'_s
          rw [hkey_inj e' he'_mem e he_mem (hs₂_inj he'_Sj he_Sj hhash_eq)]
      rw [hsub_find]
      simp [he_key]
    | none =>
      have hno : ∀ e ∈ entries, e.1 ≠ x := by
        intro e he hkx
        have := List.find?_eq_none.mp hfind e he
        simp [hkx] at this
      rw [← hfind]
      by_cases hSj_pos : 0 < Sj.card
      · set m₂ := Sj.card ^ 2
        have hm₂ : 0 < m₂ := Nat.pow_pos hSj_pos
        set s₂ := fksSubSeed (p := p) (m := m₂) hm₂ Sj le_rfl
        have hbkt_eq : mkBucket hm entries S s₁ j =
            { a := s₂.1.1.val, b := s₂.2.val,
              table := fillTable m₂ (fun y => (s₂.1.1.val * y + s₂.2.val) % p) sub } := by
          have hSj' : 0 < (S.filter fun z => cwHash p m₁ hm s₁ z = j).card := hSj_pos
          unfold mkBucket
          simp only [hSj', ↓reduceDIte]
          rfl
        apply hlookup_step _ hbkt_eq
        rw [hfind]
        simp only [Option.map_none, fillTable, Array.size_ofFn, Array.getElem_ofFn, hm₂,
          ↓reduceDIte]
        cases hf : sub.find? (fun e' =>
            decide (((s₂.1.1.val * e'.1 + s₂.2.val) % p) % m₂ =
              ((s₂.1.1.val * x + s₂.2.val) % p) % m₂)) with
        | none => rfl
        | some e' =>
          have he'_mem := (List.mem_filter.mp (List.mem_of_find?_eq_some hf)).1
          have hne : e'.1 ≠ x := hno e' he'_mem
          simp [hne]
      · have hbkt_eq : mkBucket hm entries S s₁ j = { a := 1, b := 0, table := #[] } := by
          have hSj' : ¬ 0 < (S.filter fun z => cwHash p m₁ hm s₁ z = j).card := hSj_pos
          unfold mkBucket
          simp only [hSj', ↓reduceDIte]
        apply hlookup_step _ hbkt_eq
        rw [hfind]
        simp
  · have hempty : entries = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hempty
    simp [lookup]

/-- Helper: bound the slot cost of `fillTable m slot sub` by `m + ∑_{e ∈ sub} (1 + vSpace e.2)`. -/
private theorem fillTable_cost_le (vSpace : V → ℕ) (m : ℕ) (slot : ℕ → ℕ) {sub : List (ℕ × V)}
    (hsub_nodup : sub.Nodup) :
    (fillTable m slot sub).foldl
        (fun s e => s + match e with | none => 1 | some (_, v) => 2 + vSpace v) 0 ≤
      m + (sub.map fun e => 1 + vSpace e.2).sum := by
  classical
  rw [array_foldl_add_eq_sum, Nat.zero_add]
  simp only [fillTable, Array.toList_ofFn, List.map_ofFn, List.sum_ofFn, Function.comp_def]
  let f : Fin m → Option (ℕ × V) := fun i => sub.find? fun e => decide (slot e.1 % m = i.1)
  have hsplit : (∑ i : Fin m, match f i with | none => 1 | some (_, v) => 2 + vSpace v) =
      m + ∑ i : Fin m, match f i with | none => 0 | some (_, v) => 1 + vSpace v := by
    calc (∑ i : Fin m, match f i with | none => 1 | some (_, v) => 2 + vSpace v)
        = ∑ i : Fin m, (1 + match f i with | none => 0 | some (_, v) => 1 + vSpace v) :=
          Finset.sum_congr rfl fun i _ => by
            cases f i with
            | none => rfl
            | some p => change 2 + vSpace p.2 = 1 + (1 + vSpace p.2); omega
      _ = (∑ _i : Fin m, 1) +
            ∑ i : Fin m, match f i with | none => 0 | some (_, v) => 1 + vSpace v :=
          Finset.sum_add_distrib
      _ = m + ∑ i : Fin m, match f i with | none => 0 | some (_, v) => 1 + vSpace v := by
          simp
  rw [hsplit]
  apply Nat.add_le_add_left
  let occ := (Finset.univ : Finset (Fin m)).filter fun i => (f i).isSome
  have hsum_occ : (∑ i : Fin m, match f i with | none => 0 | some (_, v) => 1 + vSpace v) =
      ∑ i ∈ occ, match f i with | none => 0 | some (_, v) => 1 + vSpace v := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    cases hf : f i with
    | none => rfl
    | some e =>
      exfalso; apply hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hf]⟩
  rw [hsum_occ]
  have hinj_occ : ∀ i₁ ∈ occ, ∀ i₂ ∈ occ, f i₁ = f i₂ → i₁ = i₂ := by
    intro i₁ hi₁ i₂ _ heq
    have his := (Finset.mem_filter.mp hi₁).2
    cases hf₁ : f i₁ with
    | none => simp [hf₁] at his
    | some e =>
      have h1 : slot e.1 % m = i₁.1 := by simpa using List.find?_some hf₁
      have hf₂ : f i₂ = some e := heq.symm.trans hf₁
      have h2 : slot e.1 % m = i₂.1 := by simpa using List.find?_some hf₂
      exact Fin.ext (h1.symm.trans h2)
  have hsum_img : (∑ i ∈ occ, match f i with | none => 0 | some (_, v) => 1 + vSpace v) =
      ∑ o ∈ occ.image f, match o with | none => 0 | some (_, v) => 1 + vSpace v := by
    symm
    exact Finset.sum_image fun i₁ hi₁ i₂ hi₂ heq => hinj_occ i₁ hi₁ i₂ hi₂ heq
  rw [hsum_img]
  have hsub_img : occ.image f ⊆ sub.toFinset.image some := by
    intro o ho
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ho
    have his := (Finset.mem_filter.mp hi).2
    cases hf : f i with
    | none => simp [hf] at his
    | some e =>
      exact Finset.mem_image.mpr ⟨e, List.mem_toFinset.mpr (List.mem_of_find?_eq_some hf), rfl⟩
  calc ∑ o ∈ occ.image f, (match o with | none => 0 | some (_, v) => 1 + vSpace v)
      ≤ ∑ o ∈ sub.toFinset.image Option.some,
          (match o with | none => 0 | some (_, v) => 1 + vSpace v) :=
        Finset.sum_le_sum_of_subset hsub_img
    _ = ∑ e ∈ sub.toFinset, (1 + vSpace e.2) := by
        rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    _ = (sub.map fun e => 1 + vSpace e.2).sum := List.sum_toFinset _ hsub_nodup

/-- `O(k)` word-space bound for `StaticDict.build`: whenever `entries` has distinct keys `< U`,
`wordSpace vSpace (build U entries) ≤ 3 + 8 * entries.length + ∑ vSpace`. -/
theorem wordSpace_build_le (vSpace : V → ℕ) {U : ℕ} {entries : List (ℕ × V)}
    (hnodup : (entries.map Prod.fst).Nodup) :
    (build U entries).wordSpace vSpace ≤
      3 + 8 * entries.length + (entries.map fun e => vSpace e.2).sum := by
  unfold build
  dsimp only
  set p := fksPrime U
  have hp : Nat.Prime p := fksPrime_prime U
  have : Fact (Nat.Prime p) := ⟨hp⟩
  by_cases hm : 0 < entries.length
  · simp only [hm, ↓reduceDIte, wordSpace]
    set m₁ := entries.length
    set S : Finset (ZMod p) := (entries.map fun e => (e.1 : ZMod p)).toFinset
    have hSm : S.card ≤ m₁ := le_trans (List.toFinset_card_le _) (by simp [m₁])
    set s₁ := fksTopSeed (p := p) hm S hSm
    have hs₁_spec := fksTopSeed_spec (p := p) hm S hSm
    have hassoc :
        (Array.ofFn (mkBucket hm entries S s₁)).foldl
          (fun acc bkt => acc + 3 + bkt.table.foldl (fun s e =>
            s + match e with | none => 1 | some (_, v) => 2 + vSpace v) 0) 0 =
        (Array.ofFn (mkBucket hm entries S s₁)).foldl
          (fun acc bkt => acc + (3 + bkt.table.foldl (fun s e =>
            s + match e with | none => 1 | some (_, v) => 2 + vSpace v) 0)) 0 := by
      congr 1; funext acc bkt; omega
    rw [hassoc, array_foldl_add_eq_sum, Nat.zero_add, Array.toList_ofFn, List.map_ofFn,
      List.sum_ofFn]
    have hbucket_le : ∀ j : Fin m₁,
        3 + (mkBucket hm entries S s₁ j).table.foldl
            (fun s e => s + match e with | none => 1 | some (_, v) => 2 + vSpace v) 0 ≤
          3 + (S.filter fun z => cwHash p m₁ hm s₁ z = j).card ^ 2 +
            ((entries.filter fun e =>
              decide (((s₁.1.1.val * e.1 + s₁.2.val) % p) % m₁ = j.1)).map
                fun e => 1 + vSpace e.2).sum := by
      intro j
      unfold mkBucket
      dsimp only
      split_ifs with hSj
      · dsimp only
        have hsub_nodup : (entries.filter fun e =>
            decide (((s₁.1.1.val * e.1 + s₁.2.val) % p) % m₁ = j.1)).Nodup :=
          (hnodup.of_map Prod.fst).filter _
        rw [Nat.add_assoc]
        exact Nat.add_le_add_left (fillTable_cost_le vSpace _ _ hsub_nodup) 3
      · simp only [Array.foldl_empty]; omega
    have hpart_sum :
        (∑ j : Fin m₁,
          ((entries.filter fun e =>
            decide (((s₁.1.1.val * e.1 + s₁.2.val) % p) % m₁ = j.1)).map
              fun e => 1 + vSpace e.2).sum) =
        (entries.map fun e => 1 + vSpace e.2).sum := by
      have hgen : ∀ l : List (ℕ × V),
          (∑ j : Fin m₁,
            ((l.filter fun e =>
              decide (((s₁.1.1.val * e.1 + s₁.2.val) % p) % m₁ = j.1)).map
                fun e => 1 + vSpace e.2).sum) =
          (l.map fun e => 1 + vSpace e.2).sum := by
        intro l
        induction l with
        | nil => simp
        | cons e l ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons, ← ih]
          set j₀ : Fin m₁ := ⟨((s₁.1.1.val * e.1 + s₁.2.val) % p) % m₁, Nat.mod_lt _ hm⟩
          have hite : ∀ j : Fin m₁,
              ((if decide (((s₁.1.1.val * e.1 + s₁.2.val) % p) % m₁ = j.1) then
                e :: l.filter fun e' => decide (((s₁.1.1.val * e'.1 + s₁.2.val) % p) % m₁ = j.1)
              else l.filter fun e' => decide (((s₁.1.1.val * e'.1 + s₁.2.val) % p) % m₁ = j.1)).map
                fun e' => 1 + vSpace e'.2).sum =
              (if j = j₀ then 1 + vSpace e.2 else 0) +
                ((l.filter fun e' => decide (((s₁.1.1.val * e'.1 + s₁.2.val) % p) % m₁ = j.1)).map
                  fun e' => 1 + vSpace e'.2).sum := by
            intro j
            by_cases hjj : j = j₀
            · subst hjj; simp [j₀]
            · have hne : ((s₁.1.1.val * e.1 + s₁.2.val) % p) % m₁ ≠ j.1 := fun h =>
                hjj (Fin.ext h.symm)
              simp [hjj, hne]
          simp only [hite, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact hgen entries
    have hsum_1 : ∀ l : List (ℕ × V), (l.map fun e => 1 + vSpace e.2).sum =
        l.length + (l.map fun e => vSpace e.2).sum := by
      intro l
      induction l with
      | nil => simp
      | cons e l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega
    have htotal :
        (∑ j : Fin m₁, (3 + (mkBucket hm entries S s₁ j).table.foldl
            (fun s e => s + match e with | none => 1 | some (_, v) => 2 + vSpace v) 0)) ≤
          8 * m₁ + (entries.map fun e => vSpace e.2).sum := by
      calc ∑ j : Fin m₁, (3 + (mkBucket hm entries S s₁ j).table.foldl
              (fun s e => s + match e with | none => 1 | some (_, v) => 2 + vSpace v) 0)
          ≤ ∑ j : Fin m₁, (3 + (S.filter fun z => cwHash p m₁ hm s₁ z = j).card ^ 2 +
              ((entries.filter fun e =>
                decide (((s₁.1.1.val * e.1 + s₁.2.val) % p) % m₁ = j.1)).map
                  fun e => 1 + vSpace e.2).sum) :=
            Finset.sum_le_sum fun j _ => hbucket_le j
        _ = 3 * m₁ +
            (∑ j : Fin m₁, (S.filter fun z => cwHash p m₁ hm s₁ z = j).card ^ 2) +
            (∑ j : Fin m₁, ((entries.filter fun e =>
              decide (((s₁.1.1.val * e.1 + s₁.2.val) % p) % m₁ = j.1)).map
                fun e => 1 + vSpace e.2).sum) := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]
            omega
        _ ≤ 3 * m₁ + 4 * m₁ + (m₁ + (entries.map fun e => vSpace e.2).sum) := by
            rw [hpart_sum, hsum_1 entries]
            have hs₁_le : (∑ j : Fin m₁, (S.filter fun z => cwHash p m₁ hm s₁ z = j).card ^ 2) ≤
                4 * m₁ := le_trans hs₁_spec (Nat.mul_le_mul_left 4 hSm)
            omega
        _ = 8 * m₁ + (entries.map fun e => vSpace e.2).sum := by omega
    simp only [Function.comp_def]
    omega
  · simp only [hm, ↓reduceDIte, wordSpace, Array.foldl_empty]
    omega

end StaticDict

end StaticFKSDictionary

end Papers.arxiv_2410_00209
