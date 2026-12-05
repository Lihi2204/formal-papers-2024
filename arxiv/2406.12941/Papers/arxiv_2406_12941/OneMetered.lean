module

/- Source paper attribution (adapted work):
   Authors: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton.
   Title: "Metered Parking Functions", arXiv:2406.12941 (arXiv:2406.12941v1),
   https://arxiv.org/abs/2406.12941.
   Copyright (c) 2024 Spencer Daugherty, Pamela E. Harris, Ian Klein, Matt McClinton.
   Source paper license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode;
   see Section 5 for the disclaimer of warranties, provided without warranties).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   No endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2406_12941.Lace

/-!
# Enumerative Results for `1`-Metered Parking Functions

This module formalizes the enumerative theory of `1`-metered `(m, n)`-parking functions from
Section 3.1 of `arXiv:2406.12941v1`, proved under standard Lean axioms: last-spot equidistribution,
the second-order recurrence `mpf_{m+1,n}(1) = n · mpf_{m,n}(1) - mpf_{m-1,n}(1)`, identifications
with Lucas sequences `U_{m+1}(n, 1)` and Chebyshev polynomials of the second kind,
continued-fraction numerator and denominator interpretations, closed binomial-sum and Binet
formulas, and exact counts for `(m, 2)` and `(3, n)`.

## Main declarations

* `card_meteredParkingFunctions_one_last_eq`, `card_meteredParkingFunctions_one_last_spot`,
  `mpfCount_succ_one_add`, `mpfCount_succ_one_int`, `mpfCount_succ_one`.
* `mpfCount_one_eq_lucasU`, `mpfCount_one_eq_chebyshev_S`, `mpfCount_one_eq_chebyshev_U`,
  `oneMeteredContFract`, `mpfCount_one_pos`, `coprime_mpfCount_one`, `oneMeteredContFract_eq_div`,
  `num_oneMeteredContFract`, `den_oneMeteredContFract`, `num_oneMeteredContFract_diag`,
  `den_oneMeteredContFract_diag`, `mpfCount_one_eq_sum_choose`, `mpfCount_same_one_eq_sum_choose`,
  `binet_denom_add_ne_zero`, `binet_denom_sub_ne_zero`, `mpfCount_one_binet`.
* `mpfCount_two_right_add_two`, `mpfCount_two_right`, `mpfCount_two_right_of_two_lt`,
  `mpfCount_three_left`, `mpfCount_three_left_int`.

## Source correspondence

* `main.tex` (`arXiv:2406.12941v1`), Section 1 & Section 3.1: `\label{1m_last_spot_lemma}`,
  Binet corollary, continued-fraction
  remark, `\label{Prop:t1row3}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_12941

open Combinatorics

private lemma firstAvailableSpot_singleton_self_of_lt {n : ℕ} (p : Fin n) (hlt : p.1 + 1 < n) :
    firstAvailableSpot ({p} : Finset (Fin n)) p = some ⟨p.1 + 1, hlt⟩ := by
  rw [firstAvailableSpot_eq_some_iff]
  refine ⟨Nat.le_succ p.1, by simp only [Finset.mem_singleton, Fin.ext_iff]; omega,
    fun s hps hslt ↦ ?_⟩
  simp only [Finset.mem_singleton]
  exact Fin.ext (by have : p.1 ≤ s.1 := hps; have : s.1 < p.1 + 1 := hslt; omega)

private lemma firstAvailableSpot_singleton_self_of_eq {n : ℕ} (p : Fin n) (heq : p.1 + 1 = n) :
    firstAvailableSpot ({p} : Finset (Fin n)) p = none :=
  firstAvailableSpot_eq_none_iff.mpr fun s hps ↦ Finset.mem_singleton.mpr
    (Fin.ext (by have : p.1 ≤ s.1 := hps; have := s.2; omega))


/-! ### Last-spot equidistribution and the second-order recursion -/

private def lastSpotSet (m n : ℕ) (p : Fin n) : Finset (Fin m → Fin n) :=
  if hm : 1 ≤ m then
    (meteredParkingFunctions m n 1).filter fun α ↦
      meteredOutcome 1 α ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ = some p
  else ∅

private lemma lastSpotSet_of_one_le {m n : ℕ} (hm : 1 ≤ m) (p : Fin n) :
    lastSpotSet m n p =
      (meteredParkingFunctions m n 1).filter fun α ↦
        meteredOutcome 1 α ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ = some p := by
  simp [lastSpotSet, hm]

private lemma lastSpotSet_subset (m n : ℕ) (p : Fin n) :
    lastSpotSet m n p ⊆ meteredParkingFunctions m n 1 := by
  by_cases hm : 1 ≤ m
  · rw [lastSpotSet_of_one_le hm]; exact Finset.filter_subset _ _
  · simp [lastSpotSet, hm]

private lemma meteredOutcome_one_snoc_last {h n : ℕ} (hh : 1 ≤ h) {β : Fin h → Fin n}
    {q : Fin n} (hq : meteredOutcome 1 β ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩ = some q)
    (a : Fin n) :
    meteredOutcome 1 (Fin.snoc (α := fun _ ↦ Fin n) β a) (Fin.last h) =
      firstAvailableSpot {q} a := by
  rw [meteredOutcome_eq_firstAvailableSpot,
    meteredOccupiedBefore_one_meter (Fin.snoc (α := fun _ ↦ Fin n) β a) (by simp; omega)]
  let prev : Fin h := ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩
  have hprev_eq : (⟨(Fin.last h).1 - 1, by simp⟩ : Fin (h + 1)) = prev.castSucc :=
    Fin.ext (by simp [prev])
  rw [hprev_eq, ← meteredOutcome_castSucc, Fin.snoc_comp_castSucc, hq]
  simp

private lemma firstAvailableSpot_singleton_eq_some_cases {n : ℕ} {q a p : Fin n} (hp : 1 ≤ p.1) :
    firstAvailableSpot ({q} : Finset (Fin n)) a = some p ↔
      (a = p ∧ q ≠ p) ∨ (a = ⟨p.1 - 1, by omega⟩ ∧ q = ⟨p.1 - 1, by omega⟩) := by
  rw [firstAvailableSpot_eq_some_iff]
  simp only [Finset.mem_singleton]
  constructor
  · rintro ⟨hap, hpnq, hprev⟩
    rcases eq_or_lt_of_le hap with rfl | hlt
    · exact Or.inl ⟨rfl, Ne.symm hpnq⟩
    · have haq := hprev a le_rfl hlt; subst haq
      have hp_le : p.1 ≤ a.1 + 1 := by
        by_contra hgt
        let s : Fin n := ⟨a.1 + 1, by have := p.2; omega⟩
        have hs_eq : s = a := hprev s (Nat.le_succ a.1) (by change a.1 + 1 < p.1; omega)
        exact absurd (congrArg Fin.val hs_eq) (by simp [s])
      have ha_eq : a = ⟨p.1 - 1, by omega⟩ := Fin.ext (by have : a.1 ≤ p.1 := hap; dsimp; omega)
      exact Or.inr ⟨ha_eq, ha_eq⟩
  · rintro (⟨rfl, hqp⟩ | ⟨rfl, rfl⟩)
    · exact ⟨le_rfl, Ne.symm hqp, fun _ h1 h2 ↦ absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)⟩
    · refine ⟨by change p.1 - 1 ≤ p.1; omega,
        fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega, fun s hlo hhi ↦ Fin.ext ?_⟩
      have hlo' : p.1 - 1 ≤ s.1 := hlo
      have hhi' : s.1 < p.1 := hhi
      dsimp; omega

private lemma card_lastSpotSet_succ_add {h n : ℕ} (hh : 1 ≤ h) (p : Fin n) (hp : 1 ≤ p.1) :
    (lastSpotSet (h + 1) n p).card + (lastSpotSet h n p).card =
      mpfCount h n 1 + (lastSpotSet h n ⟨p.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.2⟩).card := by
  let p' : Fin n := ⟨p.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) p.2⟩
  let snocEmb (c : Fin n) : (Fin h → Fin n) ↪ (Fin (h + 1) → Fin n) :=
    ⟨fun β ↦ Fin.snoc (α := fun _ ↦ Fin n) β c, Fin.snoc_left_injective (α := fun _ ↦ Fin n) c⟩
  let A := (meteredParkingFunctions h n 1 \ lastSpotSet h n p).map (snocEmb p)
  let B := (lastSpotSet h n p').map (snocEmb p')
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun α hA hB ↦ by
    obtain ⟨β₁, _, rfl⟩ := Finset.mem_map.mp hA
    obtain ⟨β₂, _, heq⟩ := Finset.mem_map.mp hB
    have hp_eq : p' = p := by simpa [snocEmb] using congrFun heq (Fin.last h)
    have hv := congrArg Fin.val hp_eq; dsimp [p'] at hv; omega
  have hunion : lastSpotSet (h + 1) n p = A ∪ B := by
    ext α; rw [lastSpotSet_of_one_le (Nat.le_add_left 1 h)]
    simp only [Finset.mem_filter, mem_meteredParkingFunctions, Finset.mem_union, A, B,
      Finset.mem_map, Finset.mem_sdiff, lastSpotSet_of_one_le hh, snocEmb,
      Function.Embedding.coeFn_mk]
    have hlast_idx :
        (⟨h + 1 - 1, Nat.sub_lt (Nat.le_add_left 1 h) Nat.zero_lt_one⟩ : Fin (h + 1)) =
          Fin.last h := Fin.ext (by simp)
    rw [hlast_idx, isMeteredParkingFunction_castSucc_iff]
    constructor
    · rintro ⟨⟨hpref, _⟩, hout⟩
      let β := α ∘ Fin.castSucc
      have hα_snoc : α = Fin.snoc (α := fun _ ↦ Fin n) β (α (Fin.last h)) :=
        (Fin.snoc_init_self α).symm
      let q := meteredOutcomeSpot 1 β hpref ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩
      have hq := meteredOutcome_eq_some_meteredOutcomeSpot 1 β hpref
        ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩
      rw [hα_snoc, meteredOutcome_one_snoc_last hh hq (α (Fin.last h)),
        firstAvailableSpot_singleton_eq_some_cases hp] at hout
      rcases hout with ⟨ha_eq, hqp⟩ | ⟨ha_eq, hq_eq⟩
      · refine Or.inl ⟨β, ⟨hpref, fun ⟨_, hqp'⟩ ↦ hqp (Option.some.inj (hq.symm.trans hqp'))⟩, ?_⟩
        rw [hα_snoc, ha_eq]
      · exact Or.inr ⟨β, ⟨hpref, hq.trans (congrArg some hq_eq)⟩, by rw [hα_snoc, ha_eq]⟩
    · rintro (⟨β, ⟨hβ, hnot⟩, rfl⟩ | ⟨β, ⟨hβ, hq'⟩, rfl⟩)
      · have hq := meteredOutcome_eq_some_meteredOutcomeSpot 1 β hβ
          ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩
        have hout : meteredOutcome 1 (Fin.snoc (α := fun _ ↦ Fin n) β p) (Fin.last h) = some p :=
          (meteredOutcome_one_snoc_last hh hq p).trans
            ((firstAvailableSpot_singleton_eq_some_cases hp).mpr
              (Or.inl ⟨rfl, fun heq ↦ hnot ⟨hβ, heq ▸ hq⟩⟩))
        rw [Fin.snoc_comp_castSucc, hout]; exact ⟨⟨hβ, rfl⟩, rfl⟩
      · have hout : meteredOutcome 1 (Fin.snoc (α := fun _ ↦ Fin n) β p') (Fin.last h) = some p :=
          (meteredOutcome_one_snoc_last hh hq' p').trans
            ((firstAvailableSpot_singleton_eq_some_cases hp).mpr (Or.inr ⟨rfl, rfl⟩))
        rw [Fin.snoc_comp_castSucc, hout]; exact ⟨⟨hβ, rfl⟩, rfl⟩
  have hcard_union : (lastSpotSet (h + 1) n p).card =
      (meteredParkingFunctions h n 1 \ lastSpotSet h n p).card + (lastSpotSet h n p').card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]
  have hsdiff := Finset.card_sdiff_add_card_eq_card (lastSpotSet_subset h n p)
  rw [← mpfCount_def] at hsdiff; dsimp only [p'] at hcard_union; omega

private lemma mpfCount_succ_one_add_lastSpotSet {h n : ℕ} (hh : 1 ≤ h) (hn : 1 ≤ n) :
    mpfCount (h + 1) n 1 +
      (lastSpotSet h n ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩).card =
      n * mpfCount h n 1 := by
  let lastSpot : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let AllPairs := meteredParkingFunctions h n 1 ×ˢ (Finset.univ : Finset (Fin n))
  let BadPairs := lastSpotSet h n lastSpot ×ˢ ({lastSpot} : Finset (Fin n))
  have hBad_sub : BadPairs ⊆ AllPairs :=
    Finset.product_subset_product (lastSpotSet_subset h n lastSpot) (Finset.subset_univ _)
  have hbij : (meteredParkingFunctions (h + 1) n 1).card = (AllPairs \ BadPairs).card := by
    refine Finset.card_bij (fun α _ ↦ (α ∘ Fin.castSucc, α (Fin.last h))) (fun α hα ↦ ?_)
      (fun α₁ _ α₂ _ heq ↦ funext fun i ↦
        Fin.lastCases (Prod.mk.inj heq).2 (fun r ↦ congrFun (Prod.mk.inj heq).1 r) i)
      (fun ba hba ↦ ?_)
    · obtain ⟨hpref, hsome⟩ := isMeteredParkingFunction_castSucc_iff.mp
        (mem_meteredParkingFunctions.mp hα)
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨mem_meteredParkingFunctions.mpr hpref,
        Finset.mem_univ _⟩, fun hbad ↦ ?_⟩
      obtain ⟨hlast_set, ha_eq⟩ := Finset.mem_product.mp hbad
      rw [lastSpotSet_of_one_le hh] at hlast_set
      have hα_snoc : α = Fin.snoc (α := fun _ ↦ Fin n) (α ∘ Fin.castSucc) lastSpot := by
        rw [← Finset.mem_singleton.mp ha_eq]; exact (Fin.snoc_init_self α).symm
      rw [hα_snoc, meteredOutcome_one_snoc_last hh (Finset.mem_filter.mp hlast_set).2 lastSpot,
        firstAvailableSpot_singleton_self_of_eq lastSpot (by simp [lastSpot]; omega)] at hsome
      cases hsome
    · obtain ⟨hmem, hnot_bad⟩ := Finset.mem_sdiff.mp hba
      have hβ : IsMeteredParkingFunction 1 ba.1 :=
        mem_meteredParkingFunctions.mp (Finset.mem_product.mp hmem).1
      let α : Fin (h + 1) → Fin n := Fin.snoc ba.1 ba.2
      have hinit : α ∘ Fin.castSucc = ba.1 := Fin.snoc_comp_castSucc
      refine ⟨α, mem_meteredParkingFunctions.mpr (isMeteredParkingFunction_castSucc_iff.mpr
        ⟨hinit.symm ▸ hβ, ?_⟩), Prod.ext hinit (by simp [α])⟩
      let q := meteredOutcomeSpot 1 ba.1 hβ ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩
      have hq : meteredOutcome 1 ba.1 ⟨h - 1, Nat.sub_lt hh Nat.zero_lt_one⟩ = some q :=
        meteredOutcome_eq_some_meteredOutcomeSpot 1 ba.1 hβ _
      rw [meteredOutcome_one_snoc_last hh hq ba.2]
      by_cases hqa : ba.2 = q
      · have hlt : q.1 + 1 < n := by
          by_contra hge
          have hq_eq : q = lastSpot := Fin.ext (by have := q.2; dsimp [lastSpot]; omega)
          have hmem_last : ba.1 ∈ lastSpotSet h n lastSpot := by
            rw [lastSpotSet_of_one_le hh]
            exact Finset.mem_filter.mpr ⟨mem_meteredParkingFunctions.mpr hβ, hq_eq ▸ hq⟩
          exact hnot_bad (Finset.mem_product.mpr
            ⟨hmem_last, Finset.mem_singleton.mpr (hqa.trans hq_eq)⟩)
        rw [hqa, firstAvailableSpot_singleton_self_of_lt _ hlt]; rfl
      · have hsome : firstAvailableSpot ({q} : Finset (Fin n)) ba.2 = some ba.2 :=
          firstAvailableSpot_eq_some_iff.mpr ⟨le_rfl, Finset.mem_singleton.not.mpr hqa,
            fun _ h1 h2 ↦ absurd (lt_of_le_of_lt h1 h2) (lt_irrefl _)⟩
        rw [hsome]; rfl
  have hsdiff := Finset.card_sdiff_add_card_eq_card hBad_sub
  have hAll_card : AllPairs.card = n * mpfCount h n 1 := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mpfCount_def, mul_comm]
  have hBad_card : BadPairs.card = (lastSpotSet h n lastSpot).card := by
    rw [Finset.card_product, Finset.card_singleton, mul_one]
  dsimp only [lastSpot] at hBad_card; rw [mpfCount_def, hbij]; omega

private lemma card_lastSpotSet_one {n : ℕ} (p : Fin n) :
    (lastSpotSet 1 n p).card = 1 := by
  have heq : lastSpotSet 1 n p = {fun _ ↦ p} := by
    ext α
    rw [lastSpotSet_of_one_le (le_refl 1)]
    simp only [Finset.mem_filter, meteredParkingFunctions_one_left, Finset.mem_univ,
      true_and, Nat.sub_self, meteredOutcome_zero, Option.some.injEq, Finset.mem_singleton]
    exact ⟨fun h ↦ funext fun i ↦ (Fin.eq_zero i) ▸ h, fun h ↦ congrFun h 0⟩
  rw [heq, Finset.card_singleton]

/-- **Last-spot equidistribution for `1`-metered parking functions**: for `1 ≤ m` and spots
`j < k` in `Fin n` with `m - 1 ≤ j.1` (`m ≤ j < k ≤ n` in `1`-indexed coordinates), the number of
`1`-metered `(m, n)`-parking functions whose final car parks in spot `j` equals the number whose
final car parks in spot `k`. -/
theorem card_meteredParkingFunctions_one_last_eq {m n : ℕ} (hm : 1 ≤ m) {j k : Fin n}
    (hj : m - 1 ≤ j.1) (hjk : j < k) :
    ((meteredParkingFunctions m n 1).filter fun α ↦
      meteredOutcome 1 α ⟨m - 1, by omega⟩ = some j).card =
    ((meteredParkingFunctions m n 1).filter fun α ↦
      meteredOutcome 1 α ⟨m - 1, by omega⟩ = some k).card := by
  rw [← lastSpotSet_of_one_le hm j, ← lastSpotSet_of_one_le hm k]
  induction m generalizing j k with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => rw [card_lastSpotSet_one j, card_lastSpotSet_one k]
    | succ d' =>
      have hh : 1 ≤ d' + 1 := Nat.le_add_left 1 d'
      have hj1 : 1 ≤ j.1 := by omega
      have hk1 : 1 ≤ k.1 := le_of_lt (lt_of_le_of_lt hj1 hjk)
      have hrec_j := card_lastSpotSet_succ_add hh j hj1
      have hrec_k := card_lastSpotSet_succ_add hh k hk1
      have ih_top : (lastSpotSet (d' + 1) n j).card = (lastSpotSet (d' + 1) n k).card :=
        ih hh (j := j) (k := k) (by omega) hjk
      let j' : Fin n := ⟨j.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩
      let k' : Fin n := ⟨k.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
      have hjk' : j' < k' := by change j.1 - 1 < k.1 - 1; have : j.1 < k.1 := hjk; omega
      have ih_prev : (lastSpotSet (d' + 1) n j').card = (lastSpotSet (d' + 1) n k').card :=
        ih hh (j := j') (k := k') (by dsimp [j']; omega) hjk'
      dsimp only [j', k'] at ih_prev
      omega

/-- **Last-spot count at spot `n`**: for `1 ≤ m` and `m ≤ n`, exactly `mpfCount (m - 1) n 1`
elements of `meteredParkingFunctions m n 1` have their final car parked in spot `n - 1` (`n` in
`1`-indexed coordinates). -/
theorem card_meteredParkingFunctions_one_last_spot {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ((meteredParkingFunctions m n 1).filter fun α ↦
      meteredOutcome 1 α ⟨m - 1, by omega⟩ = some ⟨n - 1, by omega⟩).card =
    mpfCount (m - 1) n 1 := by
  rw [← lastSpotSet_of_one_le hm]
  rcases m with _ | _ | h
  · omega
  · rw [card_lastSpotSet_one, Nat.sub_self, mpfCount_zero_left]
  · have hh : 1 ≤ h + 1 := Nat.le_add_left 1 h
    let top : Fin n := ⟨n - 1, by omega⟩
    let prev : Fin n := ⟨n - 1 - 1, by omega⟩
    have hrec := card_lastSpotSet_succ_add hh top (by dsimp [top]; omega)
    have heq_spots : (lastSpotSet (h + 1) n prev).card = (lastSpotSet (h + 1) n top).card := by
      rw [lastSpotSet_of_one_le hh prev, lastSpotSet_of_one_le hh top]
      exact card_meteredParkingFunctions_one_last_eq hh (by dsimp [prev]; omega)
        (by change n - 1 - 1 < n - 1; omega)
    dsimp only [top, prev] at hrec heq_spots ⊢
    simp only [Nat.add_sub_cancel]
    omega

/-- **Additive second-order recursion for `1`-metered parking counts**: for `1 ≤ m` and `m ≤ n`,
`mpfCount (m + 1) n 1 + mpfCount (m - 1) n 1 = n * mpfCount m n 1`. -/
theorem mpfCount_succ_one_add {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    mpfCount (m + 1) n 1 + mpfCount (m - 1) n 1 = n * mpfCount m n 1 := by
  have hstep := mpfCount_succ_one_add_lastSpotSet hm (le_trans hm hmn)
  have hlast := card_meteredParkingFunctions_one_last_spot hm hmn
  rw [← lastSpotSet_of_one_le hm] at hlast
  omega

/-- **Integer second-order recursion for `1`-metered parking counts**: for `1 ≤ m` and `m ≤ n`,
`(mpfCount (m + 1) n 1 : ℤ) = n * mpfCount m n 1 - mpfCount (m - 1) n 1`. -/
theorem mpfCount_succ_one_int {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (mpfCount (m + 1) n 1 : ℤ) =
      (n : ℤ) * (mpfCount m n 1 : ℤ) - (mpfCount (m - 1) n 1 : ℤ) := by
  have h := congrArg (Nat.cast (R := ℤ)) (mpfCount_succ_one_add hm hmn)
  push_cast at h; linarith

/-- **Natural-number second-order recursion for `1`-metered parking counts**: for `1 ≤ m` and
`m ≤ n`, `mpfCount (m + 1) n 1 = n * mpfCount m n 1 - mpfCount (m - 1) n 1`. -/
theorem mpfCount_succ_one {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    mpfCount (m + 1) n 1 = n * mpfCount m n 1 - mpfCount (m - 1) n 1 := by
  have h := mpfCount_succ_one_add hm hmn; omega

/-! ### Lucas, Chebyshev, continued-fraction, binomial-sum, and Binet formulas -/

/-- **Lucas sequence representation**: for `m ≤ n + 1`, `mpfCount m n 1` equals the shifted
first-kind Lucas term `U_{m + 1}(n, 1)` over `ℤ`. -/
theorem mpfCount_one_eq_lucasU {m n : ℕ} (hmn : m ≤ n + 1) :
    (mpfCount m n 1 : ℤ) = LinearRecurrence.lucasU (n : ℤ) 1 (m + 1) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => rw [mpfCount_one_left, LinearRecurrence.lucasU_add_two (n : ℤ) 1 0]; simp
  | more k ih0 ih1 =>
    rw [mpfCount_succ_one_int (Nat.le_add_left 1 k) (by omega), Nat.add_sub_cancel,
      ih1 (by omega), ih0 (by omega), LinearRecurrence.lucasU_add_two (n : ℤ) 1 (k + 1)]
    ring

private lemma eval_chebyshev_S_eq_lucasU {R : Type*} [CommRing R] (x : R) (m : ℕ) :
    (Polynomial.Chebyshev.S R m).eval x = LinearRecurrence.lucasU x 1 (m + 1) := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one => rw [LinearRecurrence.lucasU_add_two x 1 0]; simp
  | more k ih0 ih1 =>
    have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; ring
    have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
    rw [hcast, Polynomial.Chebyshev.S_add_two, ← hcast1, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_X, ih1, ih0,
      LinearRecurrence.lucasU_add_two x 1 (k + 1)]
    ring

/-- **Rescaled Chebyshev `S` polynomial representation**: for `m ≤ n + 1`, `mpfCount m n 1` equals
`(Polynomial.Chebyshev.S ℤ m).eval (n : ℤ)`. -/
theorem mpfCount_one_eq_chebyshev_S {m n : ℕ} (hmn : m ≤ n + 1) :
    (mpfCount m n 1 : ℤ) = (Polynomial.Chebyshev.S ℤ m).eval (n : ℤ) := by
  rw [mpfCount_one_eq_lucasU hmn, eval_chebyshev_S_eq_lucasU]

/-- **Chebyshev polynomial of the second kind representation**: for `m ≤ n + 1`, `mpfCount m n 1`
equals `(Polynomial.Chebyshev.U ℚ m).eval ((n : ℚ) / 2)`. -/
theorem mpfCount_one_eq_chebyshev_U {m n : ℕ} (hmn : m ≤ n + 1) :
    (mpfCount m n 1 : ℚ) = (Polynomial.Chebyshev.U ℚ m).eval ((n : ℚ) / 2) := by
  have hint := congrArg (Int.cast (R := ℚ)) (mpfCount_one_eq_chebyshev_S hmn)
  simp only [Int.cast_natCast] at hint
  have halg := Polynomial.Chebyshev.algebraMap_eval_S (R := ℤ) (R' := ℚ) (n : ℤ) m
  simp only [eq_intCast, Int.cast_natCast] at halg
  rw [hint, halg, ← Polynomial.Chebyshev.S_comp_two_mul_X ℚ m, Polynomial.eval_comp]
  congr 1; simp [mul_div_cancel₀]

/-- Finite continued fraction `n - 1 / (n - 1 / (⋯))` terminating after `k` steps (`k ≥ 1`), with
convention `oneMeteredContFract n 0 = 1` and `oneMeteredContFract n 1 = n`. -/
def oneMeteredContFract (n : ℚ) : ℕ → ℚ
  | 0 => 1
  | 1 => n
  | k + 2 => n - 1 / oneMeteredContFract n (k + 1)

theorem oneMeteredContFract_def (n : ℚ) (k : ℕ) :
    oneMeteredContFract n k =
      match k with
      | 0 => 1
      | 1 => n
      | k + 2 => n - 1 / oneMeteredContFract n (k + 1) := by
  cases k with
  | zero => rfl
  | succ k => cases k <;> rfl

@[simp, grind =] theorem oneMeteredContFract_zero (n : ℚ) : oneMeteredContFract n 0 = 1 := rfl

@[simp, grind =] theorem oneMeteredContFract_one (n : ℚ) : oneMeteredContFract n 1 = n := rfl

@[simp, grind =]
theorem oneMeteredContFract_add_two (n : ℚ) (k : ℕ) :
    oneMeteredContFract n (k + 2) = n - 1 / oneMeteredContFract n (k + 1) := rfl

/-- For `2 ≤ n` and every `k : ℕ`, `0 < mpfCount k n 1`. -/
theorem mpfCount_one_pos {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : 0 < mpfCount k n 1 :=
  lt_of_lt_of_le (Nat.pow_pos (by omega)) (sub_pow_le_mpfCount k n 1)

private lemma mpfCount_one_pos_of_le {k n : ℕ} (hk : k ≤ n) : 0 < mpfCount k n 1 := by
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hkpos
  · simp
  · have hsub : (rectParkingFunctions k n).card ≤ mpfCount k n 1 :=
      Finset.card_le_card (rectParkingFunctions_subset_meteredParkingFunctions k n 1)
    have hpos : 0 < (rectParkingFunctions k n).card := by
      rw [card_rectParkingFunctions_of_pos hkpos hk]
      exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    exact lt_of_lt_of_le hpos hsub

/-- Consecutive terms `mpfCount k n 1` and `mpfCount (k - 1) n 1` are coprime for
`1 ≤ k ≤ n + 1`. -/
theorem coprime_mpfCount_one {k n : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n + 1) :
    Nat.Coprime (mpfCount k n 1) (mpfCount (k - 1) n 1) := by
  induction k with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => simp
    | succ d' =>
      have hm : 1 ≤ d' + 1 := Nat.le_add_left 1 d'
      have hrec := mpfCount_succ_one_add hm (by omega : d' + 1 ≤ n)
      have hih := ih hm (by omega)
      simp only [Nat.add_sub_cancel] at hih ⊢
      refine Nat.coprime_of_dvd' fun p _ hp1 hp2 ↦ ?_
      have hdvd_rhs : p ∣ n * mpfCount (d' + 1) n 1 := dvd_mul_of_dvd_right hp2 n
      have hdvd_prev : p ∣ mpfCount d' n 1 :=
        (Nat.dvd_add_right hp1).mp (hrec.symm ▸ hdvd_rhs)
      exact hih.gcd_eq_one ▸ Nat.dvd_gcd hp2 hdvd_prev

/-- **Continued-fraction ratio identity**: for `1 ≤ k ≤ n + 1`,
`oneMeteredContFract (n : ℚ) k = mpfCount k n 1 / mpfCount (k - 1) n 1`. -/
theorem oneMeteredContFract_eq_div {k n : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n + 1) :
    oneMeteredContFract (n : ℚ) k =
      (mpfCount k n 1 : ℚ) / (mpfCount (k - 1) n 1 : ℚ) := by
  induction k with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero => simp
    | succ d' =>
      have hm : 1 ≤ d' + 1 := Nat.le_add_left 1 d'
      rw [oneMeteredContFract_add_two, ih hm (by omega)]
      simp only [Nat.add_sub_cancel]
      have hpos_m : (mpfCount (d' + 1) n 1 : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt (mpfCount_one_pos_of_le (by omega)))
      have hpos_prev : (mpfCount d' n 1 : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt (mpfCount_one_pos_of_le (by omega)))
      have hrec := congrArg (Nat.cast (R := ℚ)) (mpfCount_succ_one_add hm (by omega : d' + 1 ≤ n))
      simp only [Nat.add_sub_cancel] at hrec
      push_cast at hrec; field_simp; linarith

/-- For `1 ≤ k ≤ n + 1`, the reduced numerator of `oneMeteredContFract (n : ℚ) k` is
`mpfCount k n 1`. -/
theorem num_oneMeteredContFract {k n : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n + 1) :
    (oneMeteredContFract (n : ℚ) k).num = (mpfCount k n 1 : ℤ) := by
  rw [oneMeteredContFract_eq_div hk1 hk]
  have hcast : ((mpfCount k n 1 : ℚ) / (mpfCount (k - 1) n 1 : ℚ)) =
      (((mpfCount k n 1 : ℤ) : ℚ) / ((mpfCount (k - 1) n 1 : ℤ) : ℚ)) := by simp
  rw [hcast]
  exact Rat.num_div_eq_of_coprime (Nat.cast_pos.mpr (mpfCount_one_pos_of_le (by omega)))
    (by simpa using coprime_mpfCount_one hk1 hk)

/-- For `1 ≤ k ≤ n + 1`, the reduced denominator of `oneMeteredContFract (n : ℚ) k` is
`mpfCount (k - 1) n 1`. -/
theorem den_oneMeteredContFract {k n : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n + 1) :
    (oneMeteredContFract (n : ℚ) k).den = mpfCount (k - 1) n 1 := by
  rw [oneMeteredContFract_eq_div hk1 hk]
  have hcast : ((mpfCount k n 1 : ℚ) / (mpfCount (k - 1) n 1 : ℚ)) =
      (((mpfCount k n 1 : ℤ) : ℚ) / ((mpfCount (k - 1) n 1 : ℤ) : ℚ)) := by simp
  rw [hcast]
  exact Int.ofNat.inj (Rat.den_div_eq_of_coprime
    (a := (mpfCount k n 1 : ℤ)) (b := (mpfCount (k - 1) n 1 : ℤ))
    (Nat.cast_pos.mpr (mpfCount_one_pos_of_le (by omega)))
    (by simpa using coprime_mpfCount_one hk1 hk))

/-- **Main-diagonal continued-fraction numerator interpretation**: for `1 ≤ n`, the reduced
numerator of the `n`-step continued fraction `oneMeteredContFract (n : ℚ) n` equals
`mpfCount n n 1`. -/
theorem num_oneMeteredContFract_diag {n : ℕ} (hn : 1 ≤ n) :
    (oneMeteredContFract (n : ℚ) n).num = (mpfCount n n 1 : ℤ) :=
  num_oneMeteredContFract hn (Nat.le_succ n)

/-- **Superdiagonal continued-fraction denominator interpretation**: for `1 ≤ n`, the reduced
denominator of the `n`-step continued fraction `oneMeteredContFract (n : ℚ) n` equals
`mpfCount (n - 1) n 1`. -/
theorem den_oneMeteredContFract_diag {n : ℕ} (hn : 1 ≤ n) :
    (oneMeteredContFract (n : ℚ) n).den = mpfCount (n - 1) n 1 :=
  den_oneMeteredContFract hn (Nat.le_succ n)

/-! #### Closed binomial-sum formula -/

private def binomSumOdd (d m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (m + 1), d ^ (m - k) * (2 * m + 1 - k).choose k

private def binomSumEven (d m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (m + 1), d ^ (m - k) * (2 * m - k).choose k

private lemma binomSumOdd_succ (d m : ℕ) :
    binomSumOdd d (m + 1) = binomSumEven d (m + 1) + binomSumOdd d m := by
  unfold binomSumOdd binomSumEven
  rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ' _ (m + 1)]
  simp only [Nat.sub_zero, Nat.choose_zero_right, mul_one]
  have hcongr :
      ∑ k ∈ Finset.range (m + 1),
          d ^ (m + 1 - (k + 1)) * (2 * (m + 1) + 1 - (k + 1)).choose (k + 1) =
        ∑ k ∈ Finset.range (m + 1),
          (d ^ (m + 1 - (k + 1)) * (2 * (m + 1) - (k + 1)).choose (k + 1) +
            d ^ (m - k) * (2 * m + 1 - k).choose k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.succ_sub_succ_eq_sub, show 2 * (m + 1) + 1 - (k + 1) = (2 * m + 1 - k) + 1 by omega,
        show 2 * (m + 1) - (k + 1) = 2 * m + 1 - k by omega, Nat.choose_succ_succ]
      ring
  rw [hcongr, Finset.sum_add_distrib]; ring

private lemma binomSumEven_succ (d m : ℕ) :
    binomSumEven d (m + 1) = d * binomSumOdd d m + binomSumEven d m := by
  unfold binomSumEven binomSumOdd
  rw [Finset.sum_range_succ' _ (m + 1)]
  simp only [Nat.sub_zero, Nat.choose_zero_right, mul_one]
  have hcongr :
      ∑ k ∈ Finset.range (m + 1), d ^ (m + 1 - (k + 1)) * (2 * (m + 1) - (k + 1)).choose (k + 1) =
        ∑ k ∈ Finset.range (m + 1),
          (d ^ (m - k) * (2 * m - k).choose (k + 1) + d ^ (m - k) * (2 * m - k).choose k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      have hk_le : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.succ_sub_succ_eq_sub, show 2 * (m + 1) - (k + 1) = (2 * m - k) + 1 by omega,
        Nat.choose_succ_succ]
      ring
  rw [hcongr, Finset.sum_add_distrib]
  have hshift :
      (∑ k ∈ Finset.range (m + 1), d ^ (m - k) * (2 * m - k).choose (k + 1)) + d ^ (m + 1) =
        d * ∑ k ∈ Finset.range (m + 1), d ^ (m - k) * (2 * m + 1 - k).choose k := by
    rw [Finset.sum_range_succ (fun k ↦ d ^ (m - k) * (2 * m - k).choose (k + 1)) m]
    have htop : (2 * m - m).choose (m + 1) = 0 := by
      rw [Nat.two_mul, Nat.add_sub_cancel]; exact Nat.choose_eq_zero_of_lt (Nat.lt_succ_self m)
    rw [htop, mul_zero, add_zero, Finset.sum_range_succ' _ m, mul_add, Finset.mul_sum]
    simp only [Nat.sub_zero, Nat.choose_zero_right, mul_one, ← pow_succ']
    refine congrArg (· + d ^ (m + 1)) (Finset.sum_congr rfl fun k hk ↦ ?_)
    have hk_lt : k < m := Finset.mem_range.mp hk
    rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ',
      show 2 * m + 1 - (k + 1) = 2 * m - k by omega, mul_assoc]
  omega

private lemma binomSumOdd_add_two (d r : ℕ) :
    binomSumOdd d (r + 2) + binomSumOdd d r = (d + 2) * binomSumOdd d (r + 1) := by
  have h1 := binomSumOdd_succ d r
  have h2 : binomSumOdd d (r + 2) = binomSumEven d (r + 2) + binomSumOdd d (r + 1) :=
    binomSumOdd_succ d (r + 1)
  have h3 : binomSumEven d (r + 2) = d * binomSumOdd d (r + 1) + binomSumEven d (r + 1) :=
    binomSumEven_succ d (r + 1)
  calc binomSumOdd d (r + 2) + binomSumOdd d r
      = d * binomSumOdd d (r + 1) + (binomSumEven d (r + 1) + binomSumOdd d r) +
          binomSumOdd d (r + 1) := by omega
    _ = d * binomSumOdd d (r + 1) + binomSumOdd d (r + 1) + binomSumOdd d (r + 1) := by rw [← h1]
    _ = (d + 2) * binomSumOdd d (r + 1) := by ring

/-- **Closed binomial-sum formula for `mpf_{m,n}(1)`**: for `2 ≤ n` and `m ≤ n + 1`,
`mpfCount m n 1 = ∑ k ∈ Finset.range (m + 1), (n - 2) ^ (m - k) * (2 * m + 1 - k).choose k`. -/
theorem mpfCount_one_eq_sum_choose {m n : ℕ} (hn : 2 ≤ n) (hmn : m ≤ n + 1) :
    mpfCount m n 1 =
      ∑ k ∈ Finset.range (m + 1), (n - 2) ^ (m - k) * (2 * m + 1 - k).choose k := by
  change mpfCount m n 1 = binomSumOdd (n - 2) m
  induction m using Nat.twoStepInduction with
  | zero => simp [binomSumOdd]
  | one =>
    simp only [binomSumOdd, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, pow_one, Nat.choose_zero_right, mul_one, Nat.sub_self, pow_zero, one_mul,
      mpfCount_one_left, show (2 * 1 + 1 - 1).choose 1 = 2 by decide]
    omega
  | more r ih0 ih1 =>
    have hrec_mpf := mpfCount_succ_one_add (m := r + 1) (n := n) (Nat.le_add_left 1 r) (by omega)
    have hrec_bin := binomSumOdd_add_two (n - 2) r
    rw [Nat.sub_add_cancel hn] at hrec_bin
    simp only [Nat.add_sub_cancel, show (r + 1) + 1 = r + 2 from rfl, ih0 (by omega),
      ih1 (by omega)] at hrec_mpf
    omega

/-- **Closed binomial-sum formula on the main diagonal `m = n`**: for `2 < n`,
`mpfCount n n 1 = ∑ k ∈ Finset.range (n + 1), (n - 2) ^ (n - k) * (2 * n + 1 - k).choose k`. -/
theorem mpfCount_same_one_eq_sum_choose {n : ℕ} (hn : 2 < n) :
    mpfCount n n 1 =
      ∑ k ∈ Finset.range (n + 1), (n - 2) ^ (n - k) * (2 * n + 1 - k).choose k :=
  mpfCount_one_eq_sum_choose (le_of_lt hn) (Nat.le_succ n)

/-- Closed binomial-sum formula on the main diagonal `m = n` including the boundary case `n = 2`. -/
theorem mpfCount_same_one_eq_sum_choose_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    mpfCount n n 1 =
      ∑ k ∈ Finset.range (n + 1), (n - 2) ^ (n - k) * (2 * n + 1 - k).choose k :=
  mpfCount_one_eq_sum_choose hn (Nat.le_succ n)

/-! #### Binet formula over `ℝ` (`m ≤ n + 1`, `2 < n`) -/

/-- For `2 < n`, the positive-branch Binet denominator `n * (n + √(n^2 - 4)) - 4` in `ℝ` is
nonzero (in fact strictly positive). -/
theorem binet_denom_add_ne_zero {n : ℕ} (hn : 2 < n) :
    (n : ℝ) * ((n : ℝ) + Real.sqrt ((n : ℝ) ^ 2 - 4)) - 4 ≠ 0 := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hs_nonneg : 0 ≤ Real.sqrt ((n : ℝ) ^ 2 - 4) := Real.sqrt_nonneg _
  nlinarith

/-- For `2 < n`, the negative-branch Binet denominator `n * (n - √(n^2 - 4)) - 4` in `ℝ` is
nonzero (in fact strictly negative). -/
theorem binet_denom_sub_ne_zero {n : ℕ} (hn : 2 < n) :
    (n : ℝ) * ((n : ℝ) - Real.sqrt ((n : ℝ) ^ 2 - 4)) - 4 ≠ 0 := by
  have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let x : ℝ := (n : ℝ)
  let s : ℝ := Real.sqrt (x ^ 2 - 4)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by dsimp [x]; nlinarith)
  have hsq : s ^ 2 = x ^ 2 - 4 := Real.sq_sqrt (by dsimp [x]; nlinarith)
  have hprod : (x - s) * (x + s) = 4 := by linear_combination -hsq
  have hx_add_pos : 0 < x + s := by dsimp [x]; linarith
  have hx_sub_pos : 0 < x - s := by nlinarith
  have hfac : x * (x - s) - 4 = -s * (x - s) := by linear_combination -hsq
  change x * (x - s) - 4 ≠ 0; rw [hfac]; nlinarith

private lemma intCast_lucasU_real (p q : ℤ) (k : ℕ) :
    ((LinearRecurrence.lucasU p q k : ℤ) : ℝ) = LinearRecurrence.lucasU (p : ℝ) (q : ℝ) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [LinearRecurrence.lucasU_add_two p q k, LinearRecurrence.lucasU_add_two (p : ℝ) (q : ℝ) k,
      Int.cast_sub, Int.cast_mul, Int.cast_mul, ih0, ih1]

/-- **Binet formula for `1`-metered `(m, n)`-parking counts**: for `m ≤ n + 1` and `2 < n`,
with `s = √(n^2 - 4)` in `ℝ`,
`mpfCount m n 1 = ((n(n + s) - 2) / (n(n + s) - 4)) * ((n + s) / 2)^m +
  ((n(n - s) - 2) / (n(n - s) - 4)) * ((n - s) / 2)^m`. -/
theorem mpfCount_one_binet {m n : ℕ} (hmn : m ≤ n + 1) (hn : 2 < n) :
    let s := Real.sqrt ((n : ℝ) ^ 2 - 4)
    (mpfCount m n 1 : ℝ) =
      (((n : ℝ) * ((n : ℝ) + s) - 2) / ((n : ℝ) * ((n : ℝ) + s) - 4)) *
          (((n : ℝ) + s) / 2) ^ m +
        (((n : ℝ) * ((n : ℝ) - s) - 2) / ((n : ℝ) * ((n : ℝ) - s) - 4)) *
          (((n : ℝ) - s) / 2) ^ m := by
  intro s
  let x : ℝ := (n : ℝ)
  have hn3 : (3 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hn
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by nlinarith)
  have hs_ne : s ≠ 0 := ne_of_gt hs_pos
  have hsq : s ^ 2 = x ^ 2 - 4 := Real.sq_sqrt (by nlinarith)
  let r₁ : ℝ := (x + s) / 2
  let r₂ : ℝ := (x - s) / 2
  have hsum : r₁ + r₂ = x := by dsimp [r₁, r₂]; ring
  have hprod : r₁ * r₂ = 1 := by dsimp [r₁, r₂]; linear_combination -hsq / 4
  have hdiff : r₁ - r₂ = s := by dsimp [r₁, r₂]; ring
  have hcast_mpf : (mpfCount m n 1 : ℝ) = LinearRecurrence.lucasU x 1 (m + 1) := by
    have h := congrArg (Int.cast (R := ℝ)) (mpfCount_one_eq_lucasU hmn)
    simp only [Int.cast_natCast] at h
    rw [h, intCast_lucasU_real]; simp [x]
  have hbinet_lucas : LinearRecurrence.lucasU x 1 (m + 1) = (r₁ ^ (m + 1) - r₂ ^ (m + 1)) / s := by
    have hsub := LinearRecurrence.sub_mul_lucasU_eq_sub_pow r₁ r₂ (m + 1)
    rw [hsum, hprod, hdiff] at hsub
    exact eq_div_of_mul_eq hs_ne (by rw [mul_comm]; exact hsub)
  have hc1 : (x * (x + s) - 2) / (x * (x + s) - 4) = r₁ / s := by
    rw [div_eq_div_iff (binet_denom_add_ne_zero hn) hs_ne]
    dsimp [r₁]; linear_combination (x / 2) * hsq
  have hc2 : (x * (x - s) - 2) / (x * (x - s) - 4) = -(r₂ / s) := by
    rw [← neg_div, div_eq_div_iff (binet_denom_sub_ne_zero hn) hs_ne]
    dsimp [r₂]; linear_combination -(x / 2) * hsq
  change (mpfCount m n 1 : ℝ) =
    ((x * (x + s) - 2) / (x * (x + s) - 4)) * r₁ ^ m +
      ((x * (x - s) - 2) / (x * (x - s) - 4)) * r₂ ^ m
  rw [hcast_mpf, hbinet_lucas, hc1, hc2, pow_succ, pow_succ]; ring

/-! ### Exact enumerations for `(m, 2)` and `(3, n)` -/

private lemma mpfCount_two_right_partition {k : ℕ} (hk : 1 ≤ k) :
    mpfCount k 2 1 = (lastSpotSet k 2 0).card + (lastSpotSet k 2 1).card := by
  have hunion : meteredParkingFunctions k 2 1 = lastSpotSet k 2 0 ∪ lastSpotSet k 2 1 := by
    ext α
    simp only [lastSpotSet_of_one_le hk, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hα ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    obtain ⟨p, hp⟩ : ∃ p : Fin 2,
        meteredOutcome 1 α ⟨k - 1, Nat.sub_lt hk Nat.zero_lt_one⟩ = some p :=
      ⟨_, meteredOutcome_eq_some_meteredOutcomeSpot 1 α (mem_meteredParkingFunctions.mp hα) _⟩
    fin_cases p
    · exact Or.inl ⟨hα, hp⟩
    · exact Or.inr ⟨hα, hp⟩
  have hdisj : Disjoint (lastSpotSet k 2 0) (lastSpotSet k 2 1) :=
    Finset.disjoint_left.mpr fun α h0 h1 ↦ by
      rw [lastSpotSet_of_one_le hk] at h0 h1
      exact absurd (Option.some.inj ((Finset.mem_filter.mp h0).2.symm.trans
        (Finset.mem_filter.mp h1).2)) (by decide)
  rw [mpfCount_def, hunion, Finset.card_union_of_disjoint hdisj]

/-- **Two-step doubling recurrence for `1`-metered `(m, 2)`-parking functions**: for `1 ≤ m`,
`mpfCount (m + 2) 2 1 = 2 * mpfCount m 2 1`. -/
theorem mpfCount_two_right_add_two {m : ℕ} (hm : 1 ≤ m) :
    mpfCount (m + 2) 2 1 = 2 * mpfCount m 2 1 := by
  have hp_m := mpfCount_two_right_partition hm
  have hs_m := mpfCount_succ_one_add_lastSpotSet (n := 2) hm (by decide)
  have hr_m := card_lastSpotSet_succ_add (n := 2) hm 1 (le_refl 1)
  have hs_m1 := mpfCount_succ_one_add_lastSpotSet (n := 2) (Nat.le_add_left 1 m) (by decide)
  have htop_eq : (⟨2 - 1, Nat.sub_lt (by decide : 1 ≤ 2) Nat.zero_lt_one⟩ : Fin 2) = 1 := rfl
  have hprev_eq : (⟨(1 : Fin 2).1 - 1, by decide⟩ : Fin 2) = 0 := rfl
  rw [htop_eq] at hs_m hs_m1; rw [hprev_eq] at hr_m
  change mpfCount (m + 2) 2 1 + _ = _ at hs_m1; omega

/-- **Exact closed formula for `1`-metered `(m, 2)`-parking counts (`1 ≤ m`)**:
`mpfCount m 2 1 = 2 ^ ((m + 1) / 2)` when `m` is odd and `3 * 2 ^ (m / 2 - 1)` when `m` is even. -/
theorem mpfCount_two_right {m : ℕ} (hm : 1 ≤ m) :
    mpfCount m 2 1 = if Odd m then 2 ^ ((m + 1) / 2) else 3 * 2 ^ (m / 2 - 1) := by
  induction m using Nat.twoStepInduction with
  | zero => omega
  | one => simp [show Odd 1 from ⟨0, rfl⟩]
  | more k ih0 _ =>
    rcases k with _ | k
    · simp [mpfCount_two_left (n := 2) (t := 1) (by decide) (by decide), show ¬ Odd 2 by decide]
    · have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
      change mpfCount (k + 3) 2 1 =
        if Odd (k + 3) then 2 ^ ((k + 3 + 1) / 2) else 3 * 2 ^ ((k + 3) / 2 - 1)
      rw [mpfCount_two_right_add_two hk1, ih0 hk1]
      by_cases hodd : Odd (k + 1)
      · obtain ⟨c, hc⟩ := hodd
        simp only [show Odd (k + 1) from ⟨c, hc⟩, show Odd (k + 3) from ⟨c + 1, by omega⟩,
          ↓reduceIte, show (k + 3 + 1) / 2 = (k + 1 + 1) / 2 + 1 by omega, pow_succ']
      · have hnot3 : ¬ Odd (k + 3) := fun ⟨c, hc⟩ ↦ by
          rcases c with _ | c; · omega
          · exact hodd ⟨c, by omega⟩
        obtain ⟨c, hc⟩ := Nat.not_odd_iff_even.mp hodd
        simp only [hodd, hnot3, ↓reduceIte, show (k + 1) / 2 = c by omega,
          show (k + 3) / 2 - 1 = c - 1 + 1 by omega, pow_succ']
        ring

/-- **Exact closed formula for `1`-metered `(m, 2)`-parking counts (`2 < m`)**. -/
theorem mpfCount_two_right_of_two_lt {m : ℕ} (hm : 2 < m) :
    mpfCount m 2 1 = if Odd m then 2 ^ ((m + 1) / 2) else 3 * 2 ^ (m / 2 - 1) :=
  mpfCount_two_right (by omega)

/-- **Integer `(3, n)` count of `1`-metered parking functions**: for `2 ≤ n`,
`(mpfCount 3 n 1 : ℤ) = n ^ 3 - 2 * n`. -/
theorem mpfCount_three_left_int {n : ℕ} (hn : 2 ≤ n) :
    (mpfCount 3 n 1 : ℤ) = (n : ℤ) ^ 3 - 2 * (n : ℤ) := by
  have hrec := mpfCount_succ_one_int (m := 2) (n := n) (by decide) hn
  simp only [Nat.reduceAdd, Nat.reduceSub, mpfCount_one_left,
    mpfCount_two_left (n := n) (t := 1) (by omega) (by decide)] at hrec
  have hsub : ((n ^ 2 - 1 : ℕ) : ℤ) = (n : ℤ) ^ 2 - 1 := by
    rw [Nat.cast_sub (by nlinarith : 1 ≤ n ^ 2)]; push_cast; ring
  rw [hsub] at hrec; linear_combination hrec

/-- **Exact `(3, n)` count of `1`-metered parking functions**: for `2 ≤ n`,
`mpfCount 3 n 1 = n ^ 3 - 2 * n`. -/
theorem mpfCount_three_left {n : ℕ} (hn : 2 ≤ n) :
    mpfCount 3 n 1 = n ^ 3 - 2 * n := by
  have hge : 2 * n ≤ n ^ 3 := by calc
    2 * n ≤ n * n ^ 2 := by nlinarith
    _ = n ^ 3 := by ring
  have hint : (mpfCount 3 n 1 : ℤ) = ((n ^ 3 - 2 * n : ℕ) : ℤ) := by
    rw [mpfCount_three_left_int hn, Nat.cast_sub hge]; push_cast; ring
  exact Nat.cast_inj.mp hint


end Papers.arxiv_2406_12941
