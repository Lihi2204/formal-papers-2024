module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ronald Fagin, Neil
   Immerman, Phokion Kolaitis, Jonathan Lenchner, Rik Sengupta, "On the Number of Quantifiers
   Needed to Define Boolean Functions", arXiv:2407.00688, https://arxiv.org/abs/2407.00688.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2407_00688.StringDefs
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Powerset

/-!
# Binary Strings: All-vs-All Atomic-Type Counting Lower Bound

This module proves the all-vs-all counting lower bound of Section 5 and Appendix B of
*On the Number of Quantifiers Needed to Define Boolean Functions* (`arXiv:2407.00688`):

## Main results

- `all_vs_all_lower` (Theorem `prop:all-vs-all lower bound`): for all sufficiently large `n`,
  there exists a nonempty strict subset `S ⊂ {0, 1}^n` such that every `τ_string`-sentence
  separating `(S, Sᶜ)` has at least `n / log₂ n` quantifiers.
-/

public section

namespace Papers.arxiv_2407_00688

open FirstOrder Language

/-! ### Theorem `prop:all-vs-all lower bound` (Exact Atomic-Type Counting) -/

/-- Exact recurrence for 2-colored strict weak orderings (2-colored ordered Bell numbers) of `r`
labeled elements: `T(0) = 1`, `T(r + 1) = ∑_{s = 1}^{r + 1} 2 * C(r + 1, s) * T(r + 1 - s)`. -/
private def coloredWeakOrderCount : ℕ → ℕ
  | 0 => 1
  | r + 1 =>
    ∑ s ∈ (Finset.Icc 1 (r + 1)).attach,
      have hs1 : 1 ≤ s.1 := (Finset.mem_Icc.1 s.2).1
      2 * Nat.choose (r + 1) s.1 * coloredWeakOrderCount (r + 1 - s.1)
termination_by r => r

private theorem coloredWeakOrderCount_zero : coloredWeakOrderCount 0 = 1 := by
  rw [coloredWeakOrderCount]

private theorem coloredWeakOrderCount_succ (r : ℕ) :
    coloredWeakOrderCount (r + 1) =
      ∑ s ∈ Finset.Icc 1 (r + 1),
        2 * Nat.choose (r + 1) s * coloredWeakOrderCount (r + 1 - s) := by
  rw [coloredWeakOrderCount]
  exact Finset.sum_attach (Finset.Icc 1 (r + 1))
    (fun s => 2 * Nat.choose (r + 1) s * coloredWeakOrderCount (r + 1 - s))

/-- Number of `τ_string`-atomic types on `m` pebbles (with `min < max`):
`4 * ∑_{a + b ≤ m} (m! / (a! b! (m - a - b)!)) * T(m - a - b)`. -/
private def stringAtomicTypeBound (m : ℕ) : ℕ :=
  4 * ∑ a ∈ Finset.range (m + 1),
    ∑ b ∈ Finset.range (m + 1 - a),
      Nat.choose m a * Nat.choose (m - a) b * coloredWeakOrderCount (m - a - b)

/-- A 2-colored strict weak ordering on a finite set `S : Finset α`: an ordered list of nonempty
disjoint colored blocks partitioning `S`. -/
private def ColoredWeakOrder.{u} {α : Type u} [DecidableEq α] (S : Finset α) : Type u :=
  { L : List (Finset α × Bool) //
    (∀ p ∈ L, p.1.Nonempty) ∧
    L.Pairwise (fun p q => Disjoint p.1 q.1) ∧
    L.foldr (fun p acc => p.1 ∪ acc) ∅ = S }

private theorem coloredWeakOrder_length_le {α : Type*} [DecidableEq α] {S : Finset α}
    (w : ColoredWeakOrder S) : w.1.length ≤ S.card := by
  rcases w with ⟨L, hne, hdisj, hunion⟩
  induction L generalizing S with
  | nil => simp
  | cons p rest ih =>
    simp only [List.foldr_cons] at hunion
    have hdisj_head : Disjoint p.1 (rest.foldr (fun q acc => q.1 ∪ acc) ∅) := by
      have hpw := (List.pairwise_cons.1 hdisj).1
      clear ih hunion hdisj hne
      induction rest with
      | nil => simp
      | cons q qs ih' =>
        simp only [List.foldr_cons, Finset.disjoint_union_right]
        exact ⟨hpw q List.mem_cons_self, ih' (fun x hx => hpw x (List.mem_cons_of_mem _ hx))⟩
    have hcard : S.card =
        p.1.card + (rest.foldr (fun (q : Finset α × Bool) acc => q.1 ∪ acc) ∅).card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj_head]
    have hp_pos : 1 ≤ p.1.card := Finset.card_pos.2 (hne p List.mem_cons_self)
    have hrec := ih (fun q hq => hne q (List.mem_cons_of_mem _ hq))
      (List.pairwise_cons.1 hdisj).2 rfl
    dsimp only at hrec
    simp only [List.length_cons]
    omega

private noncomputable instance instFintypeColoredWeakOrder {α : Type*} [DecidableEq α]
    (S : Finset α) : Fintype (ColoredWeakOrder S) := by
  classical
  let dom := { L : List (S.powerset × Bool) // L.length ≤ S.card }
  have hfin_dom : Finite dom := by
    have h1 : Finite (Σ k : Fin (S.card + 1), Fin k.val → S.powerset × Bool) := inferInstance
    refine Finite.of_injective
      (fun x : dom => (⟨⟨x.1.length, by omega⟩, fun i => x.1.get i⟩ :
        Σ k : Fin (S.card + 1), Fin k.val → S.powerset × Bool)) ?_
    intro x y h
    ext1
    have hsigma : ∀ {k₁ k₂ : Fin (S.card + 1)}
        {f₁ : Fin k₁.val → S.powerset × Bool} {f₂ : Fin k₂.val → S.powerset × Bool},
        (⟨k₁, f₁⟩ : Σ k : Fin (S.card + 1), Fin k.val → S.powerset × Bool) = ⟨k₂, f₂⟩ →
        k₁.val = k₂.val ∧ ∀ i (h1 : i < k₁.val) (h2 : i < k₂.val),
          f₁ ⟨i, h1⟩ = f₂ ⟨i, h2⟩ := by
      rintro k₁ k₂ f₁ f₂ heq
      cases heq
      exact ⟨rfl, fun _ _ _ => rfl⟩
    obtain ⟨hlen, hget⟩ := hsigma h
    exact List.ext_get hlen fun i h1 h2 => hget i h1 h2
  have hsub : ∀ (w : ColoredWeakOrder S) (p : Finset α × Bool), p ∈ w.1 → p.1 ⊆ S := by
    intro w p hp
    have hfold : ∀ (L : List (Finset α × Bool)) (p : Finset α × Bool),
        p ∈ L → p.1 ⊆ L.foldr (fun q acc => q.1 ∪ acc) ∅ := by
      intro L
      induction L with
      | nil => intro _ h; cases h
      | cons q qs ih =>
        intro p hp
        rcases List.mem_cons.1 hp with rfl | hp'
        · exact Finset.subset_union_left
        · exact (ih p hp').trans Finset.subset_union_right
    rw [← w.2.2.2]
    exact hfold w.1 p hp
  let toDom : ColoredWeakOrder S → dom := fun w =>
    ⟨w.1.pmap (fun p hp => (⟨p.1, Finset.mem_powerset.2 (hsub w p hp)⟩, p.2)) (fun _ hp => hp),
      by simpa using coloredWeakOrder_length_le w⟩
  have hinj : Function.Injective toDom := by
    intro x y h
    apply Subtype.ext
    have hlist : x.1.pmap _ _ = y.1.pmap _ _ := congrArg Subtype.val h
    have hmap := congrArg (List.map fun p : S.powerset × Bool => (p.1.1, p.2)) hlist
    simpa [List.map_pmap] using hmap
  let _ : Finite (ColoredWeakOrder S) := Finite.of_injective toDom hinj
  exact Fintype.ofFinite (ColoredWeakOrder S)

private theorem card_coloredWeakOrder_eq {α : Type*} [DecidableEq α] :
    ∀ (r : ℕ) (S : Finset α), S.card = r →
      Fintype.card (ColoredWeakOrder S) = coloredWeakOrderCount r := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro S hS
    cases r with
    | zero =>
      rw [coloredWeakOrderCount_zero]
      have hSempty : S = ∅ := Finset.card_eq_zero.1 hS
      subst hSempty
      have hunique : Unique (ColoredWeakOrder (∅ : Finset α)) :=
        { default := ⟨[], by simp, by simp, rfl⟩
          uniq := fun w => by
            apply Subtype.ext
            cases hL : w.1 with
            | nil => rfl
            | cons p rest =>
              have hne := w.2.1 p (hL ▸ List.mem_cons_self)
              have hu := w.2.2.2
              rw [hL, List.foldr_cons] at hu
              obtain ⟨x, hx⟩ := hne
              have : x ∈ (∅ : Finset α) := hu ▸ Finset.mem_union_left _ hx
              exact (Finset.notMem_empty x this).elim }
      exact Fintype.card_unique
    | succ r =>
      classical
      rw [coloredWeakOrderCount_succ]
      -- Biject `ColoredWeakOrder S` with `Σ B : S_ne, Bool × ColoredWeakOrder (S \ B.1)`.
      let S_ne : Finset (Finset α) := S.powerset.filter Finset.Nonempty
      let e : ColoredWeakOrder S ≃
          Σ B : S_ne, Bool × ColoredWeakOrder (S \ B.1) :=
        { toFun := fun w =>
            match hL : w.1 with
            | [] =>
              absurd (by
                have hu := w.2.2.2
                rw [hL, List.foldr_nil] at hu
                rw [← hu] at hS
                simp at hS)
                id
            | (B, c) :: rest =>
              have hBne : B.Nonempty := w.2.1 (B, c) (hL ▸ List.mem_cons_self)
              have hpw := List.pairwise_cons.1 (hL ▸ w.2.2.1)
              have hu : B ∪ rest.foldr (fun p acc => p.1 ∪ acc) ∅ = S := by
                have := w.2.2.2; rwa [hL, List.foldr_cons] at this
              have hBsub : B ⊆ S := hu ▸ Finset.subset_union_left
              have hdisj : Disjoint B (rest.foldr (fun p acc => p.1 ∪ acc) ∅) := by
                have hpw1 := hpw.1
                clear hu hBsub hL hpw
                induction rest with
                | nil => simp
                | cons q qs ih' =>
                  simp only [List.foldr_cons, Finset.disjoint_union_right]
                  exact ⟨hpw1 q List.mem_cons_self,
                    ih' (fun x hx => hpw1 x (List.mem_cons_of_mem _ hx))⟩
              have hrest_u : rest.foldr (fun p acc => p.1 ∪ acc) ∅ = S \ B := by
                rw [← hu, Finset.union_sdiff_cancel_left hdisj]
              ⟨⟨B, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hBsub, hBne⟩⟩, (c, ⟨rest,
                fun p hp => w.2.1 p (hL ▸ List.mem_cons_of_mem _ hp), hpw.2, hrest_u⟩)⟩
          invFun := fun ⟨⟨B, hBmem⟩, (c, w')⟩ =>
            have hBsub : B ⊆ S := Finset.mem_powerset.1 (Finset.mem_filter.1 hBmem).1
            have hBne : B.Nonempty := (Finset.mem_filter.1 hBmem).2
            ⟨(B, c) :: w'.1,
              fun p hp => by
                rcases List.mem_cons.1 hp with rfl | hp'
                · exact hBne
                · exact w'.2.1 p hp',
              List.pairwise_cons.2 ⟨fun q hq => by
                have hfold : ∀ (L : List (Finset α × Bool)) (q : Finset α × Bool),
                    q ∈ L → q.1 ⊆ L.foldr (fun p acc => p.1 ∪ acc) ∅ := by
                  intro L
                  induction L with
                  | nil => intro _ h; cases h
                  | cons p ps ih' =>
                    intro q hq'
                    rcases List.mem_cons.1 hq' with rfl | hq''
                    · exact Finset.subset_union_left
                    · exact (ih' q hq'').trans Finset.subset_union_right
                have hqsub : q.1 ⊆ S \ B := w'.2.2.2 ▸ hfold w'.1 q hq
                exact Finset.disjoint_left.2 fun x hxB hxq =>
                  (Finset.mem_sdiff.1 (hqsub hxq)).2 hxB, w'.2.2.1⟩,
              by
                simp only [List.foldr_cons, w'.2.2.2]
                exact Finset.union_sdiff_of_subset hBsub⟩
          left_inv := fun w => by
            rcases w with ⟨L, hne, hpw, hu⟩
            cases L with
            | nil =>
              rw [List.foldr_nil] at hu
              rw [← hu] at hS
              simp at hS
            | cons p rest =>
              rcases p with ⟨B, c⟩
              rfl
          right_inv := fun ⟨⟨B, hBmem⟩, (c, ⟨L, hL⟩)⟩ => rfl }
      rw [Fintype.card_congr e, Fintype.card_sigma]
      have hterm : ∀ B : S_ne,
          Fintype.card (Bool × ColoredWeakOrder (S \ B.1)) =
            2 * coloredWeakOrderCount (r + 1 - B.1.card) := fun B => by
        rw [Fintype.card_prod, Fintype.card_bool]
        have hBsub : B.1 ⊆ S := Finset.mem_powerset.1 (Finset.mem_filter.1 B.2).1
        have hBne : B.1.Nonempty := (Finset.mem_filter.1 B.2).2
        have hcard_sdiff : (S \ B.1).card = r + 1 - B.1.card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.2 hBsub, hS]
        have hlt : r + 1 - B.1.card < r + 1 := by
          have := Finset.card_pos.2 hBne; omega
        rw [ih _ hlt (S \ B.1) hcard_sdiff]
      simp_rw [hterm]
      -- Group the sum over `B` by `s = B.card ∈ Icc 1 (r + 1)`.
      rw [Finset.univ_eq_attach, Finset.sum_attach S_ne
        (fun B => 2 * coloredWeakOrderCount (r + 1 - B.card))]
      have hgroup : ∑ B ∈ S_ne, 2 * coloredWeakOrderCount (r + 1 - B.card) =
          ∑ s ∈ Finset.Icc 1 (r + 1),
            ∑ B ∈ S_ne.filter (fun B => B.card = s), 2 * coloredWeakOrderCount (r + 1 - s) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 1 (r + 1))
          (f := fun B => 2 * coloredWeakOrderCount (r + 1 - B.card))]
        · refine Finset.sum_congr rfl fun s _ =>
            Finset.sum_congr rfl fun B hB => by
              rw [(Finset.mem_filter.1 hB).2]
        · intro B hB
          obtain ⟨hpow, hne⟩ := Finset.mem_filter.1 hB
          have hle := Finset.card_le_card (Finset.mem_powerset.1 hpow)
          have hpos := Finset.card_pos.2 hne
          exact Finset.mem_Icc.2 ⟨hpos, by omega⟩
      rw [hgroup]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
      have hfilt : S_ne.filter (fun B => B.card = s) = S.powersetCard s := by
        ext B
        simp only [S_ne, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨hsub, _⟩, hcard⟩; exact ⟨hsub, hcard⟩
        · rintro ⟨hsub, hcard⟩
          exact ⟨⟨hsub, Finset.card_pos.1 (by omega)⟩, hcard⟩
      rw [hfilt, Finset.sum_const, Finset.card_powersetCard, hS, smul_eq_mul]
      ring

/-- Analytic bound `exp(2/5) ≤ 3/2`. -/
private theorem exp_two_fifths_le : Real.exp (2 / 5 : ℝ) ≤ 3 / 2 := by
  have hb := Real.exp_bound (x := (2 / 5 : ℝ)) (n := 4) (by norm_num) (by norm_num)
  have h1 := (abs_le.1 hb).2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h1
  norm_num at h1
  linarith

/-- Induction bound `T(r) ≤ r! / (2/5)^r` for all `r : ℕ`. -/
private theorem coloredWeakOrderCount_le (r : ℕ) :
    (coloredWeakOrderCount r : ℝ) ≤ (r.factorial : ℝ) / (2 / 5 : ℝ) ^ r := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    cases r with
    | zero => simp [coloredWeakOrderCount_zero]
    | succ r =>
      rw [coloredWeakOrderCount_succ]
      push_cast
      have hstep : ∀ s ∈ Finset.Icc 1 (r + 1),
          (2 : ℝ) * (Nat.choose (r + 1) s : ℝ) * (coloredWeakOrderCount (r + 1 - s) : ℝ) ≤
            ((r + 1).factorial : ℝ) / (2 / 5 : ℝ) ^ (r + 1) *
              (2 * ((2 / 5 : ℝ) ^ s / (s.factorial : ℝ))) := by
        intro s hs
        have hs1 : 1 ≤ s := (Finset.mem_Icc.1 hs).1
        have hsr : s ≤ r + 1 := (Finset.mem_Icc.1 hs).2
        have hih := ih (r + 1 - s) (by omega)
        have hch : (Nat.choose (r + 1) s : ℝ) * (s.factorial : ℝ) *
            ((r + 1 - s).factorial : ℝ) = ((r + 1).factorial : ℝ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsr
        have hpow : (2 / 5 : ℝ) ^ (r + 1) = (2 / 5 : ℝ) ^ s * (2 / 5 : ℝ) ^ (r + 1 - s) := by
          rw [← pow_add, Nat.add_sub_of_le hsr]
        have hs_pos : (0 : ℝ) < s.factorial := by positivity
        have hsub_pos : (0 : ℝ) < (r + 1 - s).factorial := by positivity
        have hch_eq : (Nat.choose (r + 1) s : ℝ) =
            ((r + 1).factorial : ℝ) / ((s.factorial : ℝ) * ((r + 1 - s).factorial : ℝ)) := by
          rw [eq_div_iff (by positivity)]; linarith
        calc (2 : ℝ) * (Nat.choose (r + 1) s : ℝ) * (coloredWeakOrderCount (r + 1 - s) : ℝ)
            ≤ (2 : ℝ) * (Nat.choose (r + 1) s : ℝ) *
                (((r + 1 - s).factorial : ℝ) / (2 / 5 : ℝ) ^ (r + 1 - s)) :=
              mul_le_mul_of_nonneg_left hih (by positivity)
          _ = ((r + 1).factorial : ℝ) / (2 / 5 : ℝ) ^ (r + 1) *
                (2 * ((2 / 5 : ℝ) ^ s / (s.factorial : ℝ))) := by
              rw [hch_eq, hpow]; field_simp
      have hsum_le := Finset.sum_le_sum hstep
      rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_le
      have hexp_tail : ∑ s ∈ Finset.Icc 1 (r + 1), (2 / 5 : ℝ) ^ s / (s.factorial : ℝ) ≤
          Real.exp (2 / 5) - 1 := by
        have hexp := Real.sum_le_exp_of_nonneg (x := (2 / 5 : ℝ)) (by norm_num) (r + 2)
        have hsplit : ∑ s ∈ Finset.range (r + 2), (2 / 5 : ℝ) ^ s / (s.factorial : ℝ) =
            1 + ∑ s ∈ Finset.Icc 1 (r + 1), (2 / 5 : ℝ) ^ s / (s.factorial : ℝ) := by
          rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < r + 2)]
          simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
          have hset : Finset.Ico 1 (r + 2) = Finset.Icc 1 (r + 1) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
          rw [hset]
        linarith
      have hfactor : 2 * ∑ s ∈ Finset.Icc 1 (r + 1), (2 / 5 : ℝ) ^ s / (s.factorial : ℝ) ≤ 1 := by
        have := exp_two_fifths_le; linarith
      calc ∑ s ∈ Finset.Icc 1 (r + 1),
              (2 : ℝ) * (Nat.choose (r + 1) s : ℝ) * (coloredWeakOrderCount (r + 1 - s) : ℝ)
          ≤ ((r + 1).factorial : ℝ) / (2 / 5 : ℝ) ^ (r + 1) *
              (2 * ∑ s ∈ Finset.Icc 1 (r + 1), (2 / 5 : ℝ) ^ s / (s.factorial : ℝ)) := hsum_le
        _ ≤ ((r + 1).factorial : ℝ) / (2 / 5 : ℝ) ^ (r + 1) * 1 :=
            mul_le_mul_of_nonneg_left hfactor (by positivity)
        _ = ((r + 1).factorial : ℝ) / (2 / 5 : ℝ) ^ (r + 1) := mul_one _

/-- Upper bound `stringAtomicTypeBound m ≤ 9 * m! / (2/5)^m`. -/
private theorem stringAtomicTypeBound_le_factorial (m : ℕ) :
    (stringAtomicTypeBound m : ℝ) ≤ 9 * ((m.factorial : ℝ) / (2 / 5 : ℝ) ^ m) := by
  unfold stringAtomicTypeBound
  push_cast
  have hinner : ∀ a ∈ Finset.range (m + 1),
      ∑ b ∈ Finset.range (m + 1 - a),
        (Nat.choose m a : ℝ) * (Nat.choose (m - a) b : ℝ) *
          (coloredWeakOrderCount (m - a - b) : ℝ) ≤
      ((m.factorial : ℝ) / (2 / 5 : ℝ) ^ m) * ((2 / 5 : ℝ) ^ a / (a.factorial : ℝ)) *
        (∑ b ∈ Finset.range (m + 1 - a), (2 / 5 : ℝ) ^ b / (b.factorial : ℝ)) := by
    intro a ha
    have ham : a ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have hbm : b ≤ m - a := by have := Finset.mem_range.1 hb; omega
    have hT := coloredWeakOrderCount_le (m - a - b)
    have hch1 : (Nat.choose m a : ℝ) * (a.factorial : ℝ) * ((m - a).factorial : ℝ) =
        (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial ham
    have hch2 : (Nat.choose (m - a) b : ℝ) * (b.factorial : ℝ) * ((m - a - b).factorial : ℝ) =
        ((m - a).factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hbm
    have hpow : (2 / 5 : ℝ) ^ m =
        (2 / 5 : ℝ) ^ a * (2 / 5 : ℝ) ^ b * (2 / 5 : ℝ) ^ (m - a - b) := by
      rw [← pow_add, ← pow_add]
      congr 1; omega
    have hprod_ch : (Nat.choose m a : ℝ) * (Nat.choose (m - a) b : ℝ) *
        ((m - a - b).factorial : ℝ) =
        (m.factorial : ℝ) / ((a.factorial : ℝ) * (b.factorial : ℝ)) := by
      rw [eq_div_iff (by positivity)]
      calc (Nat.choose m a : ℝ) * (Nat.choose (m - a) b : ℝ) * ((m - a - b).factorial : ℝ) *
            ((a.factorial : ℝ) * (b.factorial : ℝ))
          = (Nat.choose m a : ℝ) * (a.factorial : ℝ) *
              ((Nat.choose (m - a) b : ℝ) * (b.factorial : ℝ) * ((m - a - b).factorial : ℝ)) := by
            ring
        _ = (Nat.choose m a : ℝ) * (a.factorial : ℝ) * ((m - a).factorial : ℝ) := by rw [hch2]
        _ = (m.factorial : ℝ) := hch1
    calc (Nat.choose m a : ℝ) * (Nat.choose (m - a) b : ℝ) *
          (coloredWeakOrderCount (m - a - b) : ℝ)
        ≤ (Nat.choose m a : ℝ) * (Nat.choose (m - a) b : ℝ) *
            (((m - a - b).factorial : ℝ) / (2 / 5 : ℝ) ^ (m - a - b)) :=
          mul_le_mul_of_nonneg_left hT (by positivity)
      _ = ((Nat.choose m a : ℝ) * (Nat.choose (m - a) b : ℝ) * ((m - a - b).factorial : ℝ)) /
            (2 / 5 : ℝ) ^ (m - a - b) := by ring
      _ = ((m.factorial : ℝ) / (2 / 5 : ℝ) ^ m) * ((2 / 5 : ℝ) ^ a / (a.factorial : ℝ)) *
            ((2 / 5 : ℝ) ^ b / (b.factorial : ℝ)) := by
          rw [hprod_ch, hpow]; field_simp
  have h1 := Finset.sum_le_sum hinner
  have h2 : ∑ a ∈ Finset.range (m + 1),
        ((m.factorial : ℝ) / (2 / 5 : ℝ) ^ m) * ((2 / 5 : ℝ) ^ a / (a.factorial : ℝ)) *
          (∑ b ∈ Finset.range (m + 1 - a), (2 / 5 : ℝ) ^ b / (b.factorial : ℝ)) ≤
      ((m.factorial : ℝ) / (2 / 5 : ℝ) ^ m) * Real.exp (2 / 5) * Real.exp (2 / 5) := by
    have hstep : ∀ a ∈ Finset.range (m + 1),
        ((m.factorial : ℝ) / (2 / 5 : ℝ) ^ m) * ((2 / 5 : ℝ) ^ a / (a.factorial : ℝ)) *
          (∑ b ∈ Finset.range (m + 1 - a), (2 / 5 : ℝ) ^ b / (b.factorial : ℝ)) ≤
        ((m.factorial : ℝ) / (2 / 5 : ℝ) ^ m) * Real.exp (2 / 5) *
          ((2 / 5 : ℝ) ^ a / (a.factorial : ℝ)) := fun a _ => by
      have hexp := Real.sum_le_exp_of_nonneg (x := (2 / 5 : ℝ)) (by norm_num) (m + 1 - a)
      have hmul := mul_le_mul_of_nonneg_left hexp
        (show 0 ≤ ((m.factorial : ℝ) / (2 / 5 : ℝ) ^ m) * ((2 / 5 : ℝ) ^ a / (a.factorial : ℝ))
          by positivity)
      linarith
    calc _ ≤ ∑ a ∈ Finset.range (m + 1),
              ((m.factorial : ℝ) / (2 / 5 : ℝ) ^ m) * Real.exp (2 / 5) *
                ((2 / 5 : ℝ) ^ a / (a.factorial : ℝ)) := Finset.sum_le_sum hstep
      _ = ((m.factorial : ℝ) / (2 / 5 : ℝ) ^ m) * Real.exp (2 / 5) *
            ∑ a ∈ Finset.range (m + 1), (2 / 5 : ℝ) ^ a / (a.factorial : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ ((m.factorial : ℝ) / (2 / 5 : ℝ) ^ m) * Real.exp (2 / 5) * Real.exp (2 / 5) :=
          mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by norm_num) (m + 1))
            (by positivity)
  have hexp := exp_two_fifths_le
  have hsq : 4 * (Real.exp (2 / 5) * Real.exp (2 / 5)) ≤ 9 := by
    have hpos : 0 ≤ Real.exp (2 / 5) := (Real.exp_pos _).le
    nlinarith
  have hfac_nn : 0 ≤ (m.factorial : ℝ) / (2 / 5 : ℝ) ^ m := by positivity
  calc 4 * ∑ a ∈ Finset.range (m + 1), _ ≤
        4 * (((m.factorial : ℝ) / (2 / 5 : ℝ) ^ m) * Real.exp (2 / 5) * Real.exp (2 / 5)) :=
      mul_le_mul_of_nonneg_left (h1.trans h2) (by norm_num)
    _ = (4 * (Real.exp (2 / 5) * Real.exp (2 / 5))) * ((m.factorial : ℝ) / (2 / 5 : ℝ) ^ m) := by
      ring
    _ ≤ 9 * ((m.factorial : ℝ) / (2 / 5 : ℝ) ^ m) :=
      mul_le_mul_of_nonneg_right hsq hfac_nn

/-- Eventually `stringAtomicTypeBound m ≤ m^m / 2` for large `m`. -/
private theorem eventually_stringAtomicTypeBound_le_half_pow :
    ∃ K₀ : ℕ, 2 ≤ K₀ ∧ ∀ m ≥ K₀, 2 * stringAtomicTypeBound m ≤ m ^ m := by
  have he_gt : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hbase : (1 : ℝ) < (2 / 5 : ℝ) * Real.exp 1 := by linarith
  have hinv_lt : ((2 / 5 : ℝ) * Real.exp 1)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hbase
  have htend : Filter.Tendsto (fun m : ℕ => (m : ℝ) * (((2 / 5 : ℝ) * Real.exp 1)⁻¹) ^ m)
      Filter.atTop (nhds 0) := by
    simpa only [pow_one] using
      tendsto_pow_const_mul_const_pow_of_lt_one 1 (by positivity) hinv_lt
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1
    (htend.eventually (Metric.ball_mem_nhds 0 (show 0 < (1 : ℝ) / (18 * Real.exp 1) by positivity)))
  refine ⟨max 2 K, le_max_left _ _, fun m hm => ?_⟩
  have hm2 : 2 ≤ m := le_trans (le_max_left _ _) hm
  have hmK : K ≤ m := le_trans (le_max_right _ _) hm
  have hstirl : (m.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m := by
    have hanti := Stirling.stirlingSeq'_antitone (Nat.zero_le (m - 1))
    simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add,
      Nat.sub_add_cancel (by omega : 1 ≤ m), Stirling.stirlingSeq_one] at hanti
    rw [Stirling.stirlingSeq, div_le_iff₀ (by positivity)] at hanti
    have hsqrt : Real.exp 1 / Real.sqrt 2 * (Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) =
        Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m := by
      rw [Real.sqrt_mul (by norm_num)]
      have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
      field_simp
    linarith
  have hsqrt_le : Real.sqrt m ≤ m := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    calc Real.sqrt m ≤ Real.sqrt ((m : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = m := Real.sqrt_sq (Nat.cast_nonneg m)
  have hball := hK m hmK
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hball
  have hreal : (2 * stringAtomicTypeBound m : ℝ) ≤ (m : ℝ) ^ m := by
    have h1 := stringAtomicTypeBound_le_factorial m
    have hdiv : ((m : ℝ) / Real.exp 1) ^ m / (2 / 5 : ℝ) ^ m =
        (m : ℝ) ^ m * (((2 / 5 : ℝ) * Real.exp 1)⁻¹) ^ m := by
      rw [div_pow, inv_pow, div_div, mul_comm (Real.exp 1 ^ m), ← mul_pow, div_eq_mul_inv]
    have hsmall : 18 * Real.exp 1 * ((m : ℝ) * (((2 / 5 : ℝ) * Real.exp 1)⁻¹) ^ m) ≤ 1 := by
      have hpos : 0 < 18 * Real.exp 1 := by positivity
      have := (lt_div_iff₀' hpos).1 hball
      linarith
    calc (2 * stringAtomicTypeBound m : ℝ)
        ≤ 18 * ((m.factorial : ℝ) / (2 / 5 : ℝ) ^ m) := by linarith
      _ ≤ 18 * ((Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m) / (2 / 5 : ℝ) ^ m) := by
          gcongr
          calc (m.factorial : ℝ) ≤ Real.exp 1 * Real.sqrt m * ((m : ℝ) / Real.exp 1) ^ m := hstirl
            _ ≤ Real.exp 1 * (m : ℝ) * ((m : ℝ) / Real.exp 1) ^ m := by gcongr
      _ = (18 * Real.exp 1 * ((m : ℝ) * (((2 / 5 : ℝ) * Real.exp 1)⁻¹) ^ m)) * (m : ℝ) ^ m := by
          rw [mul_div_assoc, hdiv]; ring
      _ ≤ 1 * (m : ℝ) ^ m := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = (m : ℝ) ^ m := one_mul _
  exact_mod_cast hreal

/-- Canonical atomic-type profile of an `m`-pebbled `n`-bit string (`n ≥ 2`). -/
private structure StringAtomProfile (m : ℕ) where
  minBit : Bool
  maxBit : Bool
  loc : Fin m → Fin 3
  interior : ColoredWeakOrder (Finset.univ.filter fun i : Fin m => loc i = 1)

private noncomputable instance instFintypeStringAtomProfile (m : ℕ) :
    Fintype (StringAtomProfile m) := by
  let e : StringAtomProfile m ≃
      Bool × Bool × Σ loc : Fin m → Fin 3,
        ColoredWeakOrder (Finset.univ.filter fun i : Fin m => loc i = 1) :=
    { toFun := fun p => (p.minBit, p.maxBit, ⟨p.loc, p.interior⟩)
      invFun := fun ⟨b1, b2, ⟨loc, int⟩⟩ => ⟨b1, b2, loc, int⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.ofEquiv _ e.symm

private theorem card_stringAtomProfile (m : ℕ) :
    Fintype.card (StringAtomProfile m) = stringAtomicTypeBound m := by
  classical
  let e : StringAtomProfile m ≃
      Bool × Bool × Σ loc : Fin m → Fin 3,
        ColoredWeakOrder (Finset.univ.filter fun i : Fin m => loc i = 1) :=
    { toFun := fun p => (p.minBit, p.maxBit, ⟨p.loc, p.interior⟩)
      invFun := fun ⟨b1, b2, ⟨loc, int⟩⟩ => ⟨b1, b2, loc, int⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_sigma, ← mul_assoc]
  unfold stringAtomicTypeBound
  congr 1
  -- Biject `loc : Fin m → Fin 3` with pairs of disjoint finsets `(A, B)`.
  let eLoc : (Fin m → Fin 3) ≃
      Σ A : Finset (Fin m), { B : Finset (Fin m) // B ⊆ Finset.univ \ A } :=
    { toFun := fun loc =>
        ⟨Finset.univ.filter (fun i => loc i = 0),
          ⟨Finset.univ.filter (fun i => loc i = 2), fun i hi => by
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter] at hi ⊢
            omega⟩⟩
      invFun := fun ⟨A, ⟨B, _⟩⟩ i => if i ∈ A then 0 else if i ∈ B then 2 else 1
      left_inv := fun loc => by
        funext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        match h : loc i with
        | 0 => simp
        | 1 => simp
        | 2 => simp
      right_inv := fun ⟨A, ⟨B, hB⟩⟩ => by
        have hA : (Finset.univ.filter fun i =>
            (if i ∈ A then (0 : Fin 3) else if i ∈ B then 2 else 1) = 0) = A := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hAi : i ∈ A <;> by_cases hBi : i ∈ B <;> simp [hAi, hBi]
        have hB' : (Finset.univ.filter fun i =>
            (if i ∈ A then (0 : Fin 3) else if i ∈ B then 2 else 1) = 2) = B := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hAi : i ∈ A
          · have hnotB : i ∉ B := fun hb => (Finset.mem_sdiff.1 (hB hb)).2 hAi
            simp [hAi, hnotB]
          · by_cases hBi : i ∈ B <;> simp [hAi, hBi]
        refine Sigma.ext hA ?_
        rw [Subtype.heq_iff_coe_eq (fun _ => by dsimp only; rw [hA])]
        exact hB' }
  have hcard_int : ∀ loc : Fin m → Fin 3,
      Fintype.card (ColoredWeakOrder (Finset.univ.filter fun i : Fin m => loc i = 1)) =
        coloredWeakOrderCount (m - (eLoc loc).1.card - (eLoc loc).2.1.card) := fun loc => by
    apply card_coloredWeakOrder_eq
    have hdisj01 : Disjoint (Finset.univ.filter fun i : Fin m => loc i = 0)
        (Finset.univ.filter fun i : Fin m => loc i = 1) :=
      Finset.disjoint_filter.2 fun _ _ h0 h1 => by omega
    have hdisj012 : Disjoint ((Finset.univ.filter fun i : Fin m => loc i = 0) ∪
        (Finset.univ.filter fun i : Fin m => loc i = 1))
        (Finset.univ.filter fun i : Fin m => loc i = 2) :=
      Finset.disjoint_left.2 fun i hi h2 => by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi h2
        omega
    have hunion : (Finset.univ.filter fun i : Fin m => loc i = 0) ∪
        (Finset.univ.filter fun i : Fin m => loc i = 1) ∪
        (Finset.univ.filter fun i : Fin m => loc i = 2) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      match loc i with
      | 0 => simp
      | 1 => simp
      | 2 => simp
    have hsum : (Finset.univ.filter fun i : Fin m => loc i = 0).card +
        (Finset.univ.filter fun i : Fin m => loc i = 1).card +
        (Finset.univ.filter fun i : Fin m => loc i = 2).card = m := by
      rw [← Finset.card_union_of_disjoint hdisj01, ← Finset.card_union_of_disjoint hdisj012,
        hunion, Finset.card_univ, Fintype.card_fin]
    change (Finset.univ.filter fun i : Fin m => loc i = 1).card =
      m - (Finset.univ.filter fun i : Fin m => loc i = 0).card -
        (Finset.univ.filter fun i : Fin m => loc i = 2).card
    omega
  simp_rw [hcard_int]
  rw [Fintype.sum_equiv eLoc _ (fun p => coloredWeakOrderCount (m - p.1.card - p.2.1.card))
    (fun _ => rfl), Fintype.sum_sigma]
  have hinner : ∀ A : Finset (Fin m),
      ∑ B : { B : Finset (Fin m) // B ⊆ Finset.univ \ A },
        coloredWeakOrderCount (m - A.card - B.1.card) =
      ∑ b ∈ Finset.range (m + 1 - A.card),
        Nat.choose (m - A.card) b * coloredWeakOrderCount (m - A.card - b) := fun A => by
    let hbij : { B : Finset (Fin m) // B ⊆ Finset.univ \ A } ≃ (Finset.univ \ A).powerset :=
      { toFun := fun B => ⟨B.1, Finset.mem_powerset.2 B.2⟩
        invFun := fun B => ⟨B.1, Finset.mem_powerset.1 B.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv hbij
      (fun B => coloredWeakOrderCount (m - A.card - B.1.card))
      (fun B => coloredWeakOrderCount (m - A.card - B.1.card)) (fun _ => rfl)]
    rw [Finset.univ_eq_attach, Finset.sum_attach (Finset.univ \ A).powerset
      (fun B => coloredWeakOrderCount (m - A.card - B.card))]
    rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (m + 1 - A.card))]
    · refine Finset.sum_congr rfl fun b _ => ?_
      have hfilt : (Finset.univ \ A).powerset.filter (fun B => B.card = b) =
          (Finset.univ \ A).powersetCard b := by
        ext B; simp [Finset.mem_powerset, Finset.mem_powersetCard]
      rw [hfilt]
      have hconst : ∑ B ∈ (Finset.univ \ A).powersetCard b,
          coloredWeakOrderCount (m - A.card - B.card) =
          ∑ _B ∈ (Finset.univ \ A).powersetCard b,
            coloredWeakOrderCount (m - A.card - b) :=
        Finset.sum_congr rfl fun B hB => by rw [(Finset.mem_powersetCard.1 hB).2]
      rw [hconst, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.subset_univ A),
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro B hB
      have hle := Finset.card_le_card (Finset.mem_powerset.1 hB)
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 (Finset.subset_univ A),
        Finset.card_univ, Fintype.card_fin] at hle
      have hAm : A.card ≤ m := by simpa only [Fintype.card_fin] using A.card_le_univ
      exact Finset.mem_range.2 (by omega)
  simp_rw [hinner]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (m + 1))]
  · refine Finset.sum_congr rfl fun a _ => ?_
    have hfilt : (Finset.univ : Finset (Finset (Fin m))).filter (fun A => A.card = a) =
        (Finset.univ : Finset (Fin m)).powersetCard a := by
      ext A; simp [Finset.mem_powersetCard]
    rw [hfilt]
    have hconst : ∑ i ∈ (Finset.univ : Finset (Fin m)).powersetCard a,
        ∑ b ∈ Finset.range (m + 1 - i.card),
          (m - i.card).choose b * coloredWeakOrderCount (m - i.card - b) =
        ∑ _i ∈ (Finset.univ : Finset (Fin m)).powersetCard a,
          ∑ b ∈ Finset.range (m + 1 - a),
            (m - a).choose b * coloredWeakOrderCount (m - a - b) :=
      Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_powersetCard.1 hi).2]
    rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  · intro A _
    have hAm : A.card ≤ m := by simpa only [Fintype.card_fin] using A.card_le_univ
    exact Finset.mem_range.2 (by omega)

/-- Extract the `StringAtomProfile` of an `m`-pebbled `n`-bit string (`n ≥ 2`). -/
private noncomputable def extractProfile {n m : ℕ} (hn : 2 ≤ n) (w : Cslib.BitString n)
    (a : Fin m → Fin n) : StringAtomProfile m := by
  classical
  let loc : Fin m → Fin 3 := fun i =>
    if (a i).val = 0 then 0 else if (a i).val = n - 1 then 2 else 1
  let S_int : Finset (Fin m) := Finset.univ.filter fun i => loc i = 1
  let vals : List (Fin n) := (S_int.image a).sort (· ≤ ·)
  let blocks : List (Finset (Fin m) × Bool) :=
    vals.map fun v => (S_int.filter (fun i => a i = v), w v)
  refine ⟨w ⟨0, by omega⟩, w ⟨n - 1, by omega⟩, loc, ⟨blocks, ?_, ?_, ?_⟩⟩
  · intro p hp
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
    have hv' : v ∈ S_int.image a := (Finset.mem_sort (· ≤ ·)).1 hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hv'
    exact ⟨i, Finset.mem_filter.2 ⟨hi, rfl⟩⟩
  · have hnodup : vals.Nodup := Finset.sort_nodup (r := (· ≤ ·)) _
    rw [List.pairwise_map]
    exact hnodup.imp fun {v₁ v₂} hne => Finset.disjoint_left.2 fun i h1 h2 =>
      hne ((Finset.mem_filter.1 h1).2.symm.trans (Finset.mem_filter.1 h2).2)
  · ext i
    have hmem_foldr : ∀ (L : List (Fin n)),
        i ∈ (L.map fun v => (S_int.filter (fun j => a j = v), w v)).foldr
          (fun p acc => p.1 ∪ acc) ∅ ↔ ∃ v ∈ L, i ∈ S_int ∧ a i = v := fun L => by
      induction L with
      | nil => simp
      | cons v vs ih =>
        simp only [List.map_cons, List.foldr_cons, Finset.mem_union, Finset.mem_filter, ih,
          List.mem_cons]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨u, hu, h1, h2⟩)
          · exact ⟨v, Or.inl rfl, h1, h2⟩
          · exact ⟨u, Or.inr hu, h1, h2⟩
        · rintro ⟨u, rfl | hu, h1, h2⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ⟨u, hu, h1, h2⟩
    rw [hmem_foldr]
    constructor
    · rintro ⟨_, _, hi, _⟩; exact hi
    · intro hi
      exact ⟨a i, (Finset.mem_sort (· ≤ ·)).2 (Finset.mem_image_of_mem a hi), hi, rfl⟩

/-- Two `m`-pebbled `n`-bit strings (`n ≥ 2`) with the same `StringAtomProfile` form a
`MatchingPair`. -/
private theorem matchingPair_of_extractProfile_eq {n m : ℕ} (hn : 2 ≤ n)
    {w₁ w₂ : Cslib.BitString n} {a₁ a₂ : Fin m → Fin n}
    (h : extractProfile hn w₁ a₁ = extractProfile hn w₂ a₂) :
    MatchingPair (stringPebbled (by omega : 1 ≤ n) w₁ a₁)
      (stringPebbled (by omega : 1 ≤ n) w₂ a₂) := by
  classical
  have hmin : w₁ ⟨0, by omega⟩ = w₂ ⟨0, by omega⟩ := congrArg StringAtomProfile.minBit h
  have hmax : w₁ ⟨n - 1, by omega⟩ = w₂ ⟨n - 1, by omega⟩ := congrArg StringAtomProfile.maxBit h
  have hloc : (extractProfile hn w₁ a₁).loc = (extractProfile hn w₂ a₂).loc :=
    congrArg StringAtomProfile.loc h
  have hint : (extractProfile hn w₁ a₁).interior.1 = (extractProfile hn w₂ a₂).interior.1 := by
    have := congrArg (fun p => p.interior.1) h; exact this
  have hloc_i : ∀ i : Fin m,
      ((a₁ i).val = 0 ↔ (a₂ i).val = 0) ∧ ((a₁ i).val = n - 1 ↔ (a₂ i).val = n - 1) := fun i => by
    have hi := congrFun hloc i
    simp only [extractProfile] at hi
    split_ifs at hi <;> omega
  -- For any `i` with `loc i = 1`, its block index in `interior.1` uniquely determines its order
  -- and bit value!
  have hsorted : ∀ (w : Cslib.BitString n) (a : Fin m → Fin n),
      let S := Finset.univ.filter fun i : Fin m =>
        (if (a i).val = 0 then (0 : Fin 3) else if (a i).val = n - 1 then 2 else 1) = 1
      let vals := (S.image a).sort (· ≤ ·)
      ∀ (i j : Fin m), i ∈ S → j ∈ S →
        (a i < a j ↔ vals.idxOf (a i) < vals.idxOf (a j)) ∧
        (a i = a j ↔ vals.idxOf (a i) = vals.idxOf (a j)) := by
    intro w a S vals i j hi hj
    have hsort := Finset.pairwise_sort (S.image a) (· ≤ ·)
    have hnodup := Finset.sort_nodup (r := (· ≤ ·)) (S.image a)
    have hi_mem : a i ∈ vals := (Finset.mem_sort (· ≤ ·)).2 (Finset.mem_image_of_mem a hi)
    have hj_mem : a j ∈ vals := (Finset.mem_sort (· ≤ ·)).2 (Finset.mem_image_of_mem a hj)
    have hidx_i : vals.idxOf (a i) < vals.length := List.idxOf_lt_length_of_mem hi_mem
    have hidx_j : vals.idxOf (a j) < vals.length := List.idxOf_lt_length_of_mem hj_mem
    have hget_i : vals[vals.idxOf (a i)] = a i := List.getElem_idxOf hidx_i
    have hget_j : vals[vals.idxOf (a j)] = a j := List.getElem_idxOf hidx_j
    have hle_of_idx : ∀ p q : ℕ, (hp : p < vals.length) → (hq : q < vals.length) →
        p < q → vals[p] < vals[q] := fun p q hp hq hpq => by
      have hle := List.pairwise_iff_getElem.1 hsort p q hp hq hpq
      have hne : vals[p] ≠ vals[q] := fun heq => by
        have := (List.Nodup.getElem_inj_iff hnodup).1 heq; omega
      exact lt_of_le_of_ne hle hne
    constructor
    · constructor
      · intro hlt
        by_contra hge
        rcases eq_or_lt_of_le (not_lt.1 hge) with heq | hgt
        · have hval : vals[vals.idxOf (a i)] = vals[vals.idxOf (a j)] := by simp only [heq]
          rw [hget_i, hget_j] at hval; rw [hval] at hlt; exact lt_irrefl _ hlt
        · have := hle_of_idx _ _ hidx_j hidx_i hgt
          rw [hget_j, hget_i] at this; exact lt_asymm hlt this
      · intro hlt
        have := hle_of_idx _ _ hidx_i hidx_j hlt
        rwa [hget_i, hget_j] at this
    · constructor
      · intro heq; rw [heq]
      · intro heq
        have hval : vals[vals.idxOf (a i)] = vals[vals.idxOf (a j)] := by simp only [heq]
        rwa [hget_i, hget_j] at hval
  have hidx_eq : ∀ i : Fin m, (extractProfile hn w₁ a₁).loc i = 1 →
      let vals₁ := ((Finset.univ.filter fun j => (extractProfile hn w₁ a₁).loc j = 1).image a₁).sort
        (· ≤ ·)
      let vals₂ := ((Finset.univ.filter fun j => (extractProfile hn w₂ a₂).loc j = 1).image a₂).sort
        (· ≤ ·)
      vals₁.idxOf (a₁ i) = vals₂.idxOf (a₂ i) ∧ w₁ (a₁ i) = w₂ (a₂ i) := by
    intro i hi1 vals₁ vals₂
    have hi2 : (extractProfile hn w₂ a₂).loc i = 1 := by rw [← hloc]; exact hi1
    have hmem₁ : a₁ i ∈ vals₁ := (Finset.mem_sort (· ≤ ·)).2
      (Finset.mem_image_of_mem a₁ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1⟩))
    have hmem₂ : a₂ i ∈ vals₂ := (Finset.mem_sort (· ≤ ·)).2
      (Finset.mem_image_of_mem a₂ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi2⟩))
    let k₁ := vals₁.idxOf (a₁ i)
    let k₂ := vals₂.idxOf (a₂ i)
    have hk₁ : k₁ < vals₁.length := List.idxOf_lt_length_of_mem hmem₁
    have hk₂ : k₂ < vals₂.length := List.idxOf_lt_length_of_mem hmem₂
    have hlen_eq : vals₁.length = vals₂.length := by
      have := congrArg List.length hint
      simp only [extractProfile, List.length_map] at this
      exact this
    have hget_eq : ∀ t (ht₁ : t < vals₁.length) (ht₂ : t < vals₂.length),
        (Finset.univ.filter (fun j => (extractProfile hn w₁ a₁).loc j = 1)).filter
          (fun j => a₁ j = vals₁[t]) =
        (Finset.univ.filter (fun j => (extractProfile hn w₂ a₂).loc j = 1)).filter
          (fun j => a₂ j = vals₂[t]) ∧
        w₁ vals₁[t] = w₂ vals₂[t] := fun t ht₁ ht₂ => by
      have h1 : (extractProfile hn w₁ a₁).interior.1[t]'(by
            simp only [extractProfile, List.length_map]; exact ht₁) =
          (extractProfile hn w₂ a₂).interior.1[t]'(by
            simp only [extractProfile, List.length_map]; exact ht₂) := by
        simp only [hint]
      simp only [extractProfile, List.getElem_map, Prod.mk.injEq] at h1
      exact h1
    have hi_in_k₁ : i ∈ (Finset.univ.filter (fun j => (extractProfile hn w₂ a₂).loc j = 1)).filter
        (fun j => a₂ j = vals₂[k₁]'(by omega)) := by
      rw [← (hget_eq k₁ hk₁ (by omega)).1]
      refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1⟩, ?_⟩
      exact (List.getElem_idxOf hk₁).symm
    have ha₂_eq : a₂ i = vals₂[k₁]'(by omega) := (Finset.mem_filter.1 hi_in_k₁).2
    have hk_eq : k₁ = k₂ := by
      have hnodup₂ := Finset.sort_nodup (r := (· ≤ ·))
        ((Finset.univ.filter fun j => (extractProfile hn w₂ a₂).loc j = 1).image a₂)
      exact (List.Nodup.getElem_inj_iff hnodup₂).1
        (ha₂_eq.symm.trans (List.getElem_idxOf hk₂).symm)
    have hw_eq : w₁ (a₁ i) = w₂ (a₂ i) := by
      rw [← List.getElem_idxOf hk₁, ha₂_eq]
      exact (hget_eq k₁ hk₁ (by omega)).2
    exact ⟨hk_eq, hw_eq⟩
  have hbit_atom : ∀ x : Fin m ⊕ stringLang.Constants,
      StrBit (stringPebbled (by omega : 1 ≤ n) w₁ a₁)
        ((stringPebbled (by omega : 1 ≤ n) w₁ a₁).evalAtom x) ↔
      StrBit (stringPebbled (by omega : 1 ≤ n) w₂ a₂)
        ((stringPebbled (by omega : 1 ≤ n) w₂ a₂).evalAtom x) := fun x => by
    rcases x with i | c
    · rw [PebbledStructure.evalAtom_inl, PebbledStructure.evalAtom_inl]
      change w₁ (a₁ i) = true ↔ w₂ (a₂ i) = true
      by_cases h0 : (a₁ i).val = 0
      · have h0' := (hloc_i i).1.1 h0
        have he1 : a₁ i = ⟨0, by omega⟩ := Fin.ext h0
        have he2 : a₂ i = ⟨0, by omega⟩ := Fin.ext h0'
        rw [he1, he2, hmin]
      · by_cases hM : (a₁ i).val = n - 1
        · have hM' := (hloc_i i).2.1 hM
          have he1 : a₁ i = ⟨n - 1, by omega⟩ := Fin.ext hM
          have he2 : a₂ i = ⟨n - 1, by omega⟩ := Fin.ext hM'
          rw [he1, he2, hmax]
        · have h1 : (extractProfile hn w₁ a₁).loc i = 1 := by simp [extractProfile, h0, hM]
          rw [(hidx_eq i h1).2]
    · rw [PebbledStructure.evalAtom_inr, PebbledStructure.evalAtom_inr]
      cases c
      · change w₁ ⟨0, by omega⟩ = true ↔ w₂ ⟨0, by omega⟩ = true; rw [hmin]
      · change w₁ ⟨n - 1, by omega⟩ = true ↔ w₂ ⟨n - 1, by omega⟩ = true; rw [hmax]
  let ev₁ : Fin m ⊕ stringLang.Constants → Fin n :=
    fun x => (stringPebbled (by omega : 1 ≤ n) w₁ a₁).evalAtom x
  let ev₂ : Fin m ⊕ stringLang.Constants → Fin n :=
    fun x => (stringPebbled (by omega : 1 ≤ n) w₂ a₂).evalAtom x
  have hlt_atom : ∀ x y : Fin m ⊕ stringLang.Constants,
      ev₁ x < ev₁ y ↔ ev₂ x < ev₂ y := fun x y => by
    dsimp only [ev₁, ev₂]
    rcases x with i | c₁ <;> rcases y with j | c₂
    · rw [PebbledStructure.evalAtom_inl, PebbledStructure.evalAtom_inl,
        PebbledStructure.evalAtom_inl, PebbledStructure.evalAtom_inl]
      change a₁ i < a₁ j ↔ a₂ i < a₂ j
      by_cases hi0 : (a₁ i).val = 0 <;> by_cases hiM : (a₁ i).val = n - 1 <;>
        by_cases hj0 : (a₁ j).val = 0 <;> by_cases hjM : (a₁ j).val = n - 1
      all_goals
        try (have := (hloc_i i).1; have := (hloc_i i).2; have := (hloc_i j).1;
             have := (hloc_i j).2; have := (a₁ i).isLt; have := (a₁ j).isLt;
             have := (a₂ i).isLt; have := (a₂ j).isLt; rw [Fin.lt_def, Fin.lt_def]; omega)
      -- Both strictly interior (`loc = 1`):
      have hi1 : (extractProfile hn w₁ a₁).loc i = 1 := by simp [extractProfile, hi0, hiM]
      have hj1 : (extractProfile hn w₁ a₁).loc j = 1 := by simp [extractProfile, hj0, hjM]
      have hi2 : (extractProfile hn w₂ a₂).loc i = 1 := by rw [← hloc]; exact hi1
      have hj2 : (extractProfile hn w₂ a₂).loc j = 1 := by rw [← hloc]; exact hj1
      have hs1 := (hsorted w₁ a₁ i j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi1⟩)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj1⟩)).1
      have hs2 := (hsorted w₂ a₂ i j (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi2⟩)
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj2⟩)).1
      have h1 := (hidx_eq i hi1).1
      have h2 := (hidx_eq j hj1).1
      simp only [extractProfile] at h1 h2
      rw [hs1, hs2, h1, h2]
    · rw [PebbledStructure.evalAtom_inl, PebbledStructure.evalAtom_inr,
        PebbledStructure.evalAtom_inl, PebbledStructure.evalAtom_inr]
      cases c₂
      · change a₁ i < ⟨0, by omega⟩ ↔ a₂ i < ⟨0, by omega⟩
        rw [Fin.lt_def, Fin.lt_def]; simp
      · change a₁ i < ⟨n - 1, by omega⟩ ↔ a₂ i < ⟨n - 1, by omega⟩
        have := (hloc_i i).2; have := (a₁ i).isLt; have := (a₂ i).isLt
        rw [Fin.lt_def, Fin.lt_def]; dsimp; omega
    · rw [PebbledStructure.evalAtom_inr, PebbledStructure.evalAtom_inl,
        PebbledStructure.evalAtom_inr, PebbledStructure.evalAtom_inl]
      cases c₁
      · change ⟨0, by omega⟩ < a₁ j ↔ ⟨0, by omega⟩ < a₂ j
        have := (hloc_i j).1; have := (a₁ j).isLt; have := (a₂ j).isLt
        rw [Fin.lt_def, Fin.lt_def]; dsimp; omega
      · change ⟨n - 1, by omega⟩ < a₁ j ↔ ⟨n - 1, by omega⟩ < a₂ j
        have := (a₁ j).isLt; have := (a₂ j).isLt
        rw [Fin.lt_def, Fin.lt_def]; dsimp; omega
    · rw [PebbledStructure.evalAtom_inr, PebbledStructure.evalAtom_inr,
        PebbledStructure.evalAtom_inr, PebbledStructure.evalAtom_inr]
      cases c₁ <;> cases c₂ <;> rfl
  refine ⟨fun x y => ?_, fun R f => ?_⟩
  · change ev₁ x = ev₁ y ↔ ev₂ x = ev₂ y
    have h1 : ev₁ x = ev₁ y ↔ ¬ ev₁ x < ev₁ y ∧ ¬ ev₁ y < ev₁ x :=
      ⟨fun h => by rw [h]; exact ⟨lt_irrefl _, lt_irrefl _⟩,
        fun ⟨h1, h2⟩ => le_antisymm (not_lt.1 h2) (not_lt.1 h1)⟩
    have h2 : ev₂ x = ev₂ y ↔ ¬ ev₂ x < ev₂ y ∧ ¬ ev₂ y < ev₂ x :=
      ⟨fun h => by rw [h]; exact ⟨lt_irrefl _, lt_irrefl _⟩,
        fun ⟨h1, h2⟩ => le_antisymm (not_lt.1 h2) (not_lt.1 h1)⟩
    rw [h1, h2, hlt_atom x y, hlt_atom y x]
  · cases R with
    | lt => exact hlt_atom (f 0) (f 1)
    | bit => exact hbit_atom (f 0)

/-- Number of subsets of `{0, 1}^n` definable by a `τ_string`-sentence with at most `k`
quantifiers is at most `2 ^ (k + stringAtomicTypeBound k)` (for `n ≥ 2`). -/
private theorem card_separable_le {n k : ℕ} (hn : 2 ≤ n) :
    { S : Finset (Cslib.BitString n) |
      ∃ φ : stringLang.Sentence, quantifierCount φ ≤ k ∧
        Separates φ (stringBoardSet (by omega : 1 ≤ n) (S : Set (Cslib.BitString n)))
          (stringBoardSet (by omega : 1 ≤ n) ((S : Set (Cslib.BitString n))ᶜ)) }.ncard ≤
    2 ^ (k + stringAtomicTypeBound k) := by
  classical
  have hn1 : 1 ≤ n := by omega
  let Code := (Fin k → Quantifier) × (StringAtomProfile k → Bool)
  have hcardQ : Fintype.card Quantifier = 2 := by
    have eQ : Quantifier ≃ Bool :=
      { toFun := fun q => match q with | .ex => true | .all => false
        invFun := fun b => if b then .ex else .all
        left_inv := fun q => by cases q <;> rfl
        right_inv := fun b => by cases b <;> rfl }
    rw [Fintype.card_congr eQ, Fintype.card_bool]
  have hcode_card : Fintype.card Code = 2 ^ (k + stringAtomicTypeBound k) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, hcardQ, Fintype.card_fin,
      Fintype.card_bool, card_stringAtomProfile, pow_add]
  rw [← hcode_card]
  -- Map each separable `S` to a `(prefix, truthTable)` code that determines `S` uniquely.
  have hcode_exists : ∀ S : Finset (Cslib.BitString n),
      (∃ φ : stringLang.Sentence, quantifierCount φ ≤ k ∧
        Separates φ (stringBoardSet hn1 (S : Set _)) (stringBoardSet hn1 (S : Set _)ᶜ)) →
      ∃ c : Code, ∀ w : Cslib.BitString n,
        (w ∈ S ↔ RealizePrefix (List.ofFn c.1)
          (fun ys => c.2 (extractProfile hn w (ys ∘ Fin.cast (by simp))) = true)
          Fin.elim0) := by
    rintro S ⟨φ, hqc, hsep⟩
    have hms : MSGameWins stringLang k
        (stringBoardSet hn1 (S : Set _)) (stringBoardSet hn1 (S : Set _)ᶜ) :=
      (msGameWins_iff_exists_quantifierCount_le (L := stringLang)).2 ⟨φ, hqc, hsep⟩
    obtain ⟨P₀, hP₀_len, hwin₀⟩ := (msGameWins_iff_exists_pattern (L := stringLang)).1 hms
    let P : List Quantifier := P₀ ++ List.replicate (k - P₀.length) .ex
    have hPlen : P.length = k := by simp [P]; omega
    have hwin : SpoilerWinsWithPattern stringLang P
        (stringBoardSet hn1 (S : Set _)) (stringBoardSet hn1 (S : Set _)ᶜ) :=
      hwin₀.of_sublist (List.sublist_append_left P₀ _)
    obtain ⟨φ', hpre, hsep'⟩ :=
      (spoilerWinsWithPattern_iff_exists_hasPrefix (L := stringLang)).1 hwin
    obtain ⟨ψ, hψ_qf, hψ_iff⟩ := hpre.exists_realizePrefix
    let pf : Fin k → Quantifier := fun i => P.get (Fin.cast hPlen.symm i)
    have hofFn : List.ofFn pf = P := by
      refine List.ext_get (by simp [hPlen]) fun i h1 h2 => ?_
      simp [pf]
    let tbl : StringAtomProfile k → Bool := fun prof =>
      if ∃ (w : Cslib.BitString n) (ys : Fin k → Fin n),
          extractProfile hn w ys = prof ∧
          ((stringPebbled hn1 w ys).reind (Fin.cast (by omega : 0 + P.length = k))).Satisfies ψ
      then true else false
    refine ⟨(pf, tbl), fun w => ?_⟩
    have hsat_iff : (stringBoard hn1 w).Satisfies φ' ↔ w ∈ S := by
      constructor
      · intro hsat
        by_contra hnot
        exact hsep'.right ⟨w, hnot, rfl⟩ hsat
      · intro hw
        exact hsep'.left ⟨w, hw, rfl⟩
    let _ : stringLang.Structure (Fin n) := stringStructure hn1 w
    rw [← hsat_iff, PebbledStructure.satisfies_iff_realize]
    change @BoundedFormula.Realize stringLang (Fin n) (stringStructure hn1 w) Empty 0
      φ' Empty.elim Fin.elim0 ↔ _
    rw [@hψ_iff (Fin n) (stringStructure hn1 w) Empty.elim Fin.elim0]
    have hpred_eq : ∀ ys : Fin (0 + P.length) → Fin n,
        @BoundedFormula.Realize stringLang (Fin n) (stringStructure hn1 w) Empty (0 + P.length)
          ψ Empty.elim ys ↔
        tbl (extractProfile hn w (ys ∘ Fin.cast (by omega : k = 0 + P.length))) = true := by
      intro ys
      let ys' : Fin k → Fin n := ys ∘ Fin.cast (by omega : k = 0 + P.length)
      simp only [tbl, ite_eq_left_iff, Bool.false_eq_true, imp_false, not_not]
      constructor
      · intro hreal
        refine ⟨w, ys', rfl, ?_⟩
        rw [PebbledStructure.satisfies_iff_realize]
        have heq_ys : ys' ∘ Fin.cast (by omega : 0 + P.length = k) = ys := by
          funext i; simp [ys']
        change @BoundedFormula.Realize stringLang (Fin n) (stringStructure hn1 w) Empty
          (0 + P.length) ψ Empty.elim (ys' ∘ Fin.cast (by omega : 0 + P.length = k))
        rwa [heq_ys]
      · rintro ⟨w', ys₂, hprof, hsat₂⟩
        have hm := (matchingPair_of_extractProfile_eq hn hprof).symm
        have hm' := hm.reind (Fin.cast (by omega : 0 + P.length = k))
        have hsat₁ := (hm'.satisfies_iff_of_isQF hψ_qf).2 hsat₂
        rw [PebbledStructure.satisfies_iff_realize] at hsat₁
        have heq_ys : ys' ∘ Fin.cast (by omega : 0 + P.length = k) = ys := by
          funext i; simp [ys']
        change @BoundedFormula.Realize stringLang (Fin n) (stringStructure hn1 w) Empty
          (0 + P.length) ψ Empty.elim (ys' ∘ Fin.cast (by omega : 0 + P.length = k)) at hsat₁
        rwa [heq_ys] at hsat₁
    have hreal_congr : ∀ {P₁ P₂ : List Quantifier} (hP : P₁ = P₂)
        (R₁ : (Fin (0 + P₁.length) → Fin n) → Prop) (R₂ : (Fin (0 + P₂.length) → Fin n) → Prop),
        (∀ ys, R₁ ys ↔ R₂ (ys ∘ Fin.cast (by rw [hP]))) →
        (RealizePrefix P₁ R₁ Fin.elim0 ↔ RealizePrefix P₂ R₂ Fin.elim0) := by
      intro P₁ P₂ hP; subst hP
      intro R₁ R₂ hiff
      have hEq : R₁ = R₂ := by funext ys; exact propext (hiff ys)
      rw [hEq]
    refine hreal_congr hofFn.symm _ _ fun ys => ?_
    have hcomp : (ys ∘ Fin.cast (by rw [hofFn.symm])) ∘ Fin.cast (by simp) =
        ys ∘ Fin.cast (by omega : k = 0 + P.length) := by
      funext i; rfl
    rw [hcomp]
    exact hpred_eq ys
  let SepSet : Set (Finset (Cslib.BitString n)) :=
    { S | ∃ φ : stringLang.Sentence, quantifierCount φ ≤ k ∧
      Separates φ (stringBoardSet hn1 (S : Set _)) (stringBoardSet hn1 (S : Set _)ᶜ) }
  let _ : Fintype SepSet := (Set.toFinite SepSet).fintype
  have hncard_eq : SepSet.ncard = Fintype.card SepSet := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  change SepSet.ncard ≤ Fintype.card Code
  rw [hncard_eq]
  let encode : SepSet → Code := fun S => (hcode_exists S.1 S.2).choose
  refine Fintype.card_le_of_injective encode ?_
  intro S₁ S₂ heq
  apply Subtype.ext
  ext w
  rw [(hcode_exists S₁.1 S₁.2).choose_spec w, (hcode_exists S₂.1 S₂.2).choose_spec w]
  have hcongr : ∀ c₁ c₂ : Code, c₁ = c₂ →
      (RealizePrefix (List.ofFn c₁.1)
        (fun ys => c₁.2 (extractProfile hn w (ys ∘ Fin.cast (by simp))) = true) Fin.elim0 ↔
       RealizePrefix (List.ofFn c₂.1)
        (fun ys => c₂.2 (extractProfile hn w (ys ∘ Fin.cast (by simp))) = true) Fin.elim0) := by
    rintro c₁ _ rfl; rfl
  exact hcongr (encode S₁) (encode S₂) heq

/-- **Theorem `prop:all-vs-all lower bound` (Arbitrary vs. Arbitrary — Lower Bound)**: for all
sufficiently large `n`, there exists a nonempty strict subset `S ⊂ {0, 1}^n` such that every
`τ_string`-sentence separating `(S, Sᶜ)` has at least `n / log₂ n` quantifiers. -/
theorem all_vs_all_lower :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ {n : ℕ} (hn1 : 1 ≤ n), N ≤ n →
      ∃ S : Set (Cslib.BitString n), S.Nonempty ∧ Sᶜ.Nonempty ∧
        ∀ φ : stringLang.Sentence,
          Separates φ (stringBoardSet hn1 S) (stringBoardSet hn1 Sᶜ) →
          (n : ℝ) / Real.logb 2 n ≤ (quantifierCount φ : ℝ) := by
  obtain ⟨K₀, hK₀2, hK₀⟩ := eventually_stringAtomicTypeBound_le_half_pow
  let M₀ : ℕ := (Finset.range K₀).sup (fun j => j + stringAtomicTypeBound j)
  -- Pick `N` large enough that `M₀ < 2^N - 1` and `N + 1 < 2^(N - 1)` and `N ≥ 8`.
  let N : ℕ := max 8 (M₀ + 3)
  refine ⟨N, by omega, fun {n} hn1 hn => ?_⟩
  have hn8 : 8 ≤ n := le_trans (le_max_left _ _) hn
  have hnM : M₀ + 3 ≤ n := le_trans (le_max_right _ _) hn
  have hn2 : 2 ≤ n := by omega
  let k : ℕ := ⌈(n : ℝ) / Real.logb 2 n⌉₊ - 1
  -- Show `2 ^ (k + stringAtomicTypeBound k) < 2 ^ (2 ^ n) - 2`.
  have hlog2_pos : 0 < Real.logb 2 n :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hlog2_ge1 : (1 : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
    exact_mod_cast hn2
  have hk_lt_real : (k : ℝ) < (n : ℝ) / Real.logb 2 n := by
    have hpos : 1 ≤ ⌈(n : ℝ) / Real.logb 2 n⌉₊ :=
      Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (div_pos (by positivity) hlog2_pos)).ne'
    have hceil_lt : (⌈(n : ℝ) / Real.logb 2 n⌉₊ : ℝ) - 1 < (n : ℝ) / Real.logb 2 n := by
      have := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) / Real.logb 2 n by positivity)
      linarith
    have hk_eq : (k : ℝ) = (⌈(n : ℝ) / Real.logb 2 n⌉₊ : ℝ) - 1 := by
      simp only [k]; rw [Nat.cast_sub hpos, Nat.cast_one]
    linarith
  have hk_le_n : k ≤ n := by
    have h1 : (n : ℝ) / Real.logb 2 n ≤ n := div_le_self (Nat.cast_nonneg n) hlog2_ge1
    have h2 : (k : ℝ) < n := lt_of_lt_of_le hk_lt_real h1
    exact_mod_cast h2.le
  have h2n_gt : n + 2 < 2 ^ (n - 1) := by
    have haux : ∀ m ≥ 7, m + 3 < 2 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => rw [pow_succ]; omega
    have := haux (n - 1) (by omega)
    omega
  have hpow_sum : k + stringAtomicTypeBound k < 2 ^ n - 1 := by
    have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hn1]
    by_cases hk_small : k < K₀
    · have hle : k + stringAtomicTypeBound k ≤ M₀ :=
        Finset.le_sup (f := fun j => j + stringAtomicTypeBound j) (Finset.mem_range.2 hk_small)
      omega
    · have hkK : K₀ ≤ k := not_lt.1 hk_small
      have hT := hK₀ k hkK
      have hkk : k ^ k < 2 ^ n := by
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
        have hlog_le : Real.logb 2 k ≤ Real.logb 2 n :=
          Real.logb_le_logb_of_le (by norm_num) hk_pos (by exact_mod_cast hk_le_n)
        have hprod : Real.logb 2 k * (k : ℝ) < (n : ℝ) := by
          calc Real.logb 2 k * (k : ℝ) ≤ Real.logb 2 n * (k : ℝ) :=
                mul_le_mul_of_nonneg_right hlog_le hk_pos.le
            _ < Real.logb 2 n * ((n : ℝ) / Real.logb 2 n) :=
                mul_lt_mul_of_pos_left hk_lt_real hlog2_pos
            _ = n := mul_div_cancel₀ _ hlog2_pos.ne'
        have hrpow : (2 : ℝ) ^ (Real.logb 2 k * (k : ℝ)) < (2 : ℝ) ^ (n : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hprod
        rw [Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hk_pos,
          Real.rpow_natCast, Real.rpow_natCast] at hrpow
        exact_mod_cast hrpow
      omega
  -- Compare cardinality of separable subsets with `2^(2^n) - 2` nonempty strict subsets.
  classical
  let PropSub : Set (Finset (Cslib.BitString n)) := { S | S.Nonempty ∧ S ≠ Finset.univ }
  have hne_univ : (Finset.univ : Finset (Cslib.BitString n)) ≠ ∅ := by
    rw [ne_eq, Finset.univ_eq_empty_iff]
    exact not_isEmpty_of_nonempty _
  have hprop_card : PropSub.ncard = 2 ^ (2 ^ n) - 2 := by
    let _ : Fintype PropSub := (Set.toFinite PropSub).fintype
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
    have hcard_all : Fintype.card (Finset (Cslib.BitString n)) = 2 ^ (2 ^ n) := by
      rw [Fintype.card_finset, card_bitString]
    have hcard_comp : Fintype.card { S : Finset (Cslib.BitString n) //
        ¬ (S.Nonempty ∧ S ≠ Finset.univ) } = 2 := by
      have heq : { S : Finset (Cslib.BitString n) // ¬ (S.Nonempty ∧ S ≠ Finset.univ) } ≃ Bool :=
        { toFun := fun S => if S.1 = ∅ then false else true
          invFun := fun b => if b then ⟨Finset.univ, by simp⟩ else ⟨∅, by simp⟩
          left_inv := fun ⟨S, hS⟩ => by
            apply Subtype.ext
            by_cases h0 : S = ∅
            · simp [h0]
            · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.2 h0
              have hu : S = Finset.univ := by_contra fun hnu => hS ⟨hne, hnu⟩
              simp [hu, hne_univ]
          right_inv := fun b => by
            cases b
            · simp
            · simp [hne_univ] }
      rw [Fintype.card_congr heq, Fintype.card_bool]
    have hsum := Fintype.card_subtype_compl (fun S : Finset (Cslib.BitString n) =>
      S.Nonempty ∧ S ≠ Finset.univ)
    change Fintype.card { S : Finset (Cslib.BitString n) // S.Nonempty ∧ S ≠ Finset.univ } = _
    omega
  let SepSet : Set (Finset (Cslib.BitString n)) :=
    { S | ∃ φ : stringLang.Sentence, quantifierCount φ ≤ k ∧
      Separates φ (stringBoardSet hn1 (S : Set _)) (stringBoardSet hn1 (S : Set _)ᶜ) }
  have hsep_lt : SepSet.ncard < PropSub.ncard := by
    have h1 : SepSet.ncard ≤ 2 ^ (k + stringAtomicTypeBound k) :=
      card_separable_le (n := n) (k := k) hn2
    have h2 : 2 ^ (k + stringAtomicTypeBound k) ≤ 2 ^ (2 ^ n - 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (2 ^ n - 2) < 2 ^ (2 ^ n) - 2 := by
      have h2n4 : 4 ≤ 2 ^ n := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn2
      have hmul : 2 ^ (2 ^ n) = 4 * 2 ^ (2 ^ n - 2) := by
        have hsub : 2 ^ n = (2 ^ n - 2) + 2 := by omega
        calc 2 ^ (2 ^ n) = 2 ^ ((2 ^ n - 2) + 2) := congrArg (2 ^ ·) hsub
          _ = 4 * 2 ^ (2 ^ n - 2) := by rw [pow_add]; ring
      have hpos : 1 ≤ 2 ^ (2 ^ n - 2) := Nat.one_le_pow _ _ (by norm_num)
      omega
    rw [hprop_card]
    omega
  -- By pigeonhole, some `S ∈ PropSub` is NOT in `SepSet`!
  have hex_hard : ∃ S ∈ PropSub, S ∉ SepSet := by
    by_contra hall
    push Not at hall
    have hsub : PropSub ⊆ SepSet := hall
    have hle := Set.ncard_le_ncard hsub (Set.toFinite SepSet)
    omega
  obtain ⟨S, ⟨hSne, hSnu⟩, hhard⟩ := hex_hard
  refine ⟨(S : Set (Cslib.BitString n)), hSne, ?_, ?_⟩
  · have : ∃ w : Cslib.BitString n, w ∉ S := by
      by_contra hall
      push Not at hall
      exact hSnu (Finset.eq_univ_iff_forall.2 hall)
    obtain ⟨w, hw⟩ := this
    exact ⟨w, hw⟩
  · intro φ hsep
    by_contra hlt
    have hle_k : quantifierCount φ ≤ k := by
      have hlt_ceil : (quantifierCount φ : ℝ) < (⌈(n : ℝ) / Real.logb 2 n⌉₊ : ℝ) :=
        lt_of_lt_of_le (not_le.1 hlt) (Nat.le_ceil _)
      have hlt_nat : quantifierCount φ < ⌈(n : ℝ) / Real.logb 2 n⌉₊ := by exact_mod_cast hlt_ceil
      omega
    exact hhard ⟨φ, hle_k, hsep⟩

end Papers.arxiv_2407_00688
