module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhimanyu Pallavi Sudhir, Long Tran-Thanh,
   "Betting on what is neither verifiable nor falsifiable", arXiv:2402.14021,
   https://arxiv.org/abs/2402.14021. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Defs
public import Mathlib.Order.Monotone.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Continuous Piecewise-Linear Rational Demand Schedules

Foundational demand-schedule carrier for the VF-game prediction market (`def:vfmarket`,
Section 2) of *Betting on what is neither verifiable nor falsifiable* (`arXiv:2402.14021`):

1. **Piecewise-constant discontinuity witness (`piecewiseConstant_no_zero_example`)**: shows
   that literal piecewise-constant non-increasing step functions can jump across `0` without
   attaining an exact zero.
2. **Continuous piecewise-linear antitone rational schedules (`DemandSchedule`)**: antitone
   schedules on `[0, 1]` with `d(0) ≥ 0 ≥ d(1)`, supporting exact rational pointwise addition,
   mirror negation (`p ↦ -d(1 - p)`), exact `maxSell` and `maxBuyCost`, canonical exact
   symmetric equilibrium price `eqPrice d₁ d₂`, and explicit ramp builders (`buyRamp`,
   `sellRamp`, `buySellRamp`).

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2402_14021

/-! ### Part 1: Piecewise-Constant Discontinuity Witness -/

/-- Compiling witness motivating continuous piecewise-linear demand schedules:
a literal piecewise-constant non-increasing step function `f : ℚ → ℚ` with `f(0) > 0 > f(1)`
can jump across `0` without any `p ∈ [0, 1]` satisfying `f(p) = 0`. -/
theorem piecewiseConstant_no_zero_example :
    let f : ℚ → ℚ := fun p => if p ≤ 1 / 2 then 1 else -1
    Antitone f ∧ 0 < f 0 ∧ f 1 < 0 ∧ ∀ p : ℚ, f p ≠ 0 := by
  refine ⟨?_, by norm_num, by norm_num, ?_⟩
  · intro a b hab
    by_cases ha : a ≤ (1 : ℚ) / 2 <;> by_cases hb : b ≤ (1 : ℚ) / 2
    · simp only [ha, hb, ↓reduceIte, le_rfl]
    · simp only [ha, hb, ↓reduceIte]; norm_num
    · linarith
    · simp only [ha, hb, ↓reduceIte, le_rfl]
  · intro p
    by_cases hp : p ≤ (1 : ℚ) / 2
    · simp only [hp, ↓reduceIte]; norm_num
    · simp only [hp, ↓reduceIte]; norm_num

/-! ### Part 2: Continuous Piecewise-Linear Rational Demand Schedules -/

/-- Piecewise-linear evaluation of a knot list `[(x₀, y₀), ..., (xₘ, yₘ)]`, clamped outside
`[x₀, xₘ]`. -/
def evalKnots : List (ℚ × ℚ) → ℚ → ℚ
  | [], _ => 0
  | [(_, y)], _ => y
  | (x₁, y₁) :: (x₂, y₂) :: rest, p =>
    if p ≤ x₁ then y₁
    else if p ≤ x₂ then y₁ + (y₂ - y₁) * (p - x₁) / (x₂ - x₁)
    else evalKnots ((x₂, y₂) :: rest) p

/-- Linear zero crossing between `(x₁, y₁)` and `(x₂, y₂)`. -/
def segZero (x₁ y₁ x₂ y₂ : ℚ) : ℚ :=
  x₁ + y₁ * (x₂ - x₁) / (y₁ - y₂)

/-- Leftmost zero of a knot list on `[x₀, xₘ]`. -/
def pMinKnots : List (ℚ × ℚ) → ℚ
  | [] => 0
  | [(x, _)] => x
  | (x₁, y₁) :: (x₂, y₂) :: rest =>
    if y₁ ≤ 0 then x₁
    else if y₂ ≤ 0 then segZero x₁ y₁ x₂ y₂
    else pMinKnots ((x₂, y₂) :: rest)

/-- Rightmost zero of a knot list on `[x₀, xₘ]`. -/
def pMaxKnots : List (ℚ × ℚ) → ℚ
  | [] => 1
  | [(x, _)] => x
  | (x₁, y₁) :: (x₂, y₂) :: rest =>
    if y₂ < 0 then
      if y₁ ≤ 0 then x₁ else segZero x₁ y₁ x₂ y₂
    else pMaxKnots ((x₂, y₂) :: rest)

/-- Exact maximum of `p * eval p` over a single linear segment `[(x₁, y₁), (x₂, y₂)]`. -/
def segMaxCost (x₁ y₁ x₂ y₂ : ℚ) : ℚ :=
  if y₂ < y₁ then
    let pv := (y₁ * x₂ - y₂ * x₁) / (2 * (y₁ - y₂))
    if x₁ ≤ pv ∧ pv ≤ x₂ then
      pv * (y₁ + (y₂ - y₁) * (pv - x₁) / (x₂ - x₁))
    else max (x₁ * y₁) (x₂ * y₂)
  else max (x₁ * y₁) (x₂ * y₂)

/-- Maximum of `p * eval p` over all segments of a knot list. -/
def maxBuyCostKnots : List (ℚ × ℚ) → ℚ
  | [(x₁, y₁), (x₂, y₂)] => segMaxCost x₁ y₁ x₂ y₂
  | (x₁, y₁) :: (x₂, y₂) :: c :: rest =>
    max (segMaxCost x₁ y₁ x₂ y₂) (maxBuyCostKnots ((x₂, y₂) :: c :: rest))
  | _ => 0

/-- Merge two strictly sorted rational lists into a strictly sorted union without duplicates. -/
def mergeUnique : List ℚ → List ℚ → List ℚ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: mergeUnique xs (y :: ys)
    else if y < x then y :: mergeUnique (x :: xs) ys
    else x :: mergeUnique xs ys
termination_by xs ys => xs.length + ys.length

/-! #### Internal knot-list lemmas -/

private theorem pairwise_head_le_all {α : Type*} [LinearOrder α] {l : List α} (hl : l ≠ [])
    (hp : l.Pairwise (· < ·)) : ∀ x ∈ l, l.head hl ≤ x := by
  cases l with
  | nil => contradiction
  | cons a rest =>
    intro x hx
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_rfl
    · exact (hp.1 x hmem).le

private theorem pairwise_all_le_getLast {α : Type*} [LinearOrder α] {l : List α} (hl : l ≠ [])
    (hp : l.Pairwise (· < ·)) : ∀ x ∈ l, x ≤ l.getLast hl := by
  induction l with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_rfl
      · simp at hmem
    | cons b bs =>
      have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
      rw [List.pairwise_cons] at hp
      have hlast : (a :: b :: bs).getLast hl = (b :: bs).getLast hne := by simp
      rw [hlast]
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact (hp.1 _ (List.getLast_mem hne)).le
      · exact ih hne hp.2 x hmem

private theorem mem_fst_le_getLast {l : List (ℚ × ℚ)} (hl : l ≠ [])
    (hx : l.Pairwise (fun a b => a.1 < b.1)) {q : ℚ × ℚ} (hq : q ∈ l) :
    q.1 ≤ (l.getLast hl).1 := by
  have hmap : (l.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.mpr hx
  have hne' : l.map Prod.fst ≠ [] := by simp [hl]
  have h1 := pairwise_all_le_getLast hne' hmap q.1 (List.mem_map_of_mem hq)
  rwa [List.getLast_map] at h1

private theorem head_fst_le_mem {l : List (ℚ × ℚ)} (hl : l ≠ [])
    (hx : l.Pairwise (fun a b => a.1 < b.1)) {q : ℚ × ℚ} (hq : q ∈ l) :
    (l.head hl).1 ≤ q.1 := by
  have hmap : (l.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.mpr hx
  have hne' : l.map Prod.fst ≠ [] := by simp [hl]
  have h1 := pairwise_head_le_all hne' hmap q.1 (List.mem_map_of_mem hq)
  rwa [List.head_map] at h1

private theorem evalKnots_le_head (a : ℚ × ℚ) (rest : List (ℚ × ℚ)) {p : ℚ} (hp : p ≤ a.1) :
    evalKnots (a :: rest) p = a.2 := by
  cases rest with
  | nil => rfl
  | cons b bs => simp [evalKnots, hp]

private theorem evalKnots_ge_last {l : List (ℚ × ℚ)} (hl : l ≠ [])
    (hx : l.Pairwise (fun a b => a.1 < b.1)) {p : ℚ} (hp : (l.getLast hl).1 ≤ p) :
    evalKnots l p = (l.getLast hl).2 := by
  induction l with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b bs =>
      rw [List.pairwise_cons] at hx
      have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
      have hlast : (a :: b :: bs).getLast hl = (b :: bs).getLast hne := by simp
      rw [hlast] at hp ⊢
      have hab : a.1 < b.1 := hx.1 b (by simp)
      have hbl : b.1 ≤ ((b :: bs).getLast hne).1 := mem_fst_le_getLast hne hx.2 (by simp)
      have hpa : ¬ p ≤ a.1 := by linarith
      by_cases hpb : p ≤ b.1
      · have hpeq : p = b.1 := le_antisymm hpb (le_trans hbl hp)
        have hbeq : b.1 = ((b :: bs).getLast hne).1 := le_antisymm hbl (hpeq ▸ hp)
        have hbs : bs = [] := by
          cases bs with
          | nil => rfl
          | cons c cs =>
            rw [List.pairwise_cons] at hx
            have hbc : b.1 < ((b :: c :: cs).getLast hne).1 := by
              have hmem : (b :: c :: cs).getLast hne ∈ c :: cs := by simp
              exact hx.2.1 _ hmem
            linarith
        subst hbs
        simp only [evalKnots, hpa, hpb, ↓reduceIte, List.getLast_singleton]
        rw [hpeq]
        have hne0 : b.1 - a.1 ≠ 0 := by linarith
        field_simp; ring
      · simp only [evalKnots, hpa, hpb, ↓reduceIte]
        exact ih hne hx.2 hp

private theorem evalKnots_antitone {l : List (ℚ × ℚ)}
    (hx : l.Pairwise (fun a b => a.1 < b.1))
    (hy : l.Pairwise (fun a b => b.2 ≤ a.2)) :
    Antitone (evalKnots l) := by
  induction l with
  | nil => intro p q _; rfl
  | cons a rest ih =>
    cases rest with
    | nil => intro p q _; exact le_rfl
    | cons b bs =>
      rw [List.pairwise_cons] at hx hy
      have hab : a.1 < b.1 := hx.1 b (by simp)
      have hyab : b.2 ≤ a.2 := hy.1 b (by simp)
      have hih := ih hx.2 hy.2
      have hseg_le_a : ∀ r, a.1 ≤ r → r ≤ b.1 →
          a.2 + (b.2 - a.2) * (r - a.1) / (b.1 - a.1) ≤ a.2 := by
        intro r hr1 _
        have hpos : 0 < b.1 - a.1 := sub_pos.mpr hab
        have hnum : (b.2 - a.2) * (r - a.1) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hyab) (sub_nonneg.mpr hr1)
        have hdiv : (b.2 - a.2) * (r - a.1) / (b.1 - a.1) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hnum hpos.le
        linarith
      have hseg_ge_b : ∀ r, a.1 ≤ r → r ≤ b.1 →
          b.2 ≤ a.2 + (b.2 - a.2) * (r - a.1) / (b.1 - a.1) := by
        intro r _ hr2
        have hpos : 0 < b.1 - a.1 := sub_pos.mpr hab
        have hdiff : a.2 + (b.2 - a.2) * (r - a.1) / (b.1 - a.1) - b.2 =
            (a.2 - b.2) * (b.1 - r) / (b.1 - a.1) := by
          have hne : b.1 - a.1 ≠ 0 := hpos.ne'
          field_simp; ring
        have hnn : 0 ≤ (a.2 - b.2) * (b.1 - r) / (b.1 - a.1) :=
          div_nonneg (mul_nonneg (sub_nonneg.mpr hyab) (sub_nonneg.mpr hr2)) hpos.le
        linarith
      have hrest_le_b : ∀ q, b.1 ≤ q → evalKnots (b :: bs) q ≤ b.2 := by
        intro q hq
        calc evalKnots (b :: bs) q ≤ evalKnots (b :: bs) b.1 := hih hq
          _ = b.2 := evalKnots_le_head b bs le_rfl
      intro p q hpq
      simp only [evalKnots]
      by_cases hpa : p ≤ a.1
      · simp only [hpa, ↓reduceIte]
        by_cases hqa : q ≤ a.1
        · simp [hqa]
        · by_cases hqb : q ≤ b.1
          · simp only [hqa, hqb, ↓reduceIte]; exact hseg_le_a q (by linarith) hqb
          · simp only [hqa, hqb, ↓reduceIte]; exact le_trans (hrest_le_b q (by linarith)) hyab
      · have hqa : ¬ q ≤ a.1 := by linarith
        simp only [hpa, hqa, ↓reduceIte]
        by_cases hpb : p ≤ b.1
        · simp only [hpb, ↓reduceIte]
          by_cases hqb : q ≤ b.1
          · simp only [hqb, ↓reduceIte]
            have hpos : 0 < b.1 - a.1 := sub_pos.mpr hab
            have hmul : (b.2 - a.2) * (q - a.1) ≤ (b.2 - a.2) * (p - a.1) := by nlinarith
            have hdiv := div_le_div_of_nonneg_right hmul hpos.le
            linarith
          · simp only [hqb, ↓reduceIte]
            exact le_trans (hrest_le_b q (by linarith)) (hseg_ge_b p (by linarith) hpb)
        · have hqb : ¬ q ≤ b.1 := by linarith
          simp only [hpb, hqb, ↓reduceIte]
          exact hih hpq

private theorem evalKnots_mem {l : List (ℚ × ℚ)}
    (hx : l.Pairwise (fun a b => a.1 < b.1)) {xy : ℚ × ℚ} (hmem : xy ∈ l) :
    evalKnots l xy.1 = xy.2 := by
  induction l with
  | nil => simp at hmem
  | cons a rest ih =>
    cases rest with
    | nil =>
      rcases List.mem_cons.mp hmem with rfl | h'
      · rfl
      · simp at h'
    | cons b bs =>
      rw [List.pairwise_cons] at hx
      rcases List.mem_cons.mp hmem with rfl | h'
      · simp [evalKnots]
      · have hlt : a.1 < xy.1 := hx.1 xy h'
        have hnot : ¬ xy.1 ≤ a.1 := not_le.mpr hlt
        simp only [evalKnots, hnot, ↓reduceIte]
        by_cases hle : xy.1 ≤ b.1
        · rcases List.mem_cons.mp h' with rfl | h''
          · have hne : xy.1 - a.1 ≠ 0 := by linarith
            simp only [hle, ↓reduceIte]
            field_simp; ring
          · rw [List.pairwise_cons] at hx
            have hlt' : b.1 < xy.1 := hx.2.1 xy h''
            linarith
        · simp only [hle, ↓reduceIte]
          exact ih hx.2 h'

private theorem evalKnots_affine_on {l : List (ℚ × ℚ)} (hl : l ≠ [])
    (hx : l.Pairwise (fun a b => a.1 < b.1))
    {u v p : ℚ} (hlo : (l.head hl).1 ≤ u) (hhi : v ≤ (l.getLast hl).1)
    (huv : u < v) (hpu : u ≤ p) (hpv : p ≤ v)
    (hno : ∀ q ∈ l, q.1 ≤ u ∨ v ≤ q.1) :
    evalKnots l p =
      evalKnots l u + (evalKnots l v - evalKnots l u) * (p - u) / (v - u) := by
  induction l with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.head_cons, List.getLast_singleton] at hlo hhi
      linarith
    | cons b bs =>
      rw [List.pairwise_cons] at hx
      have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
      have hab : a.1 < b.1 := hx.1 b (by simp)
      have hlo' : a.1 ≤ u := by simpa using hlo
      rcases hno b (by simp) with hbu | hvb
      · -- `b.1 ≤ u`, so `a.1 < b.1 ≤ u ≤ p ≤ v`: recurse on `b :: bs`
        have hpa : ¬ p ≤ a.1 := by linarith
        have hua : ¬ u ≤ a.1 := by linarith
        have hva : ¬ v ≤ a.1 := by linarith
        have hvb_not : ¬ v ≤ b.1 := by linarith
        have hev_v : evalKnots (a :: b :: bs) v = evalKnots (b :: bs) v := by
          simp [evalKnots, hva, hvb_not]
        have hev_u : evalKnots (a :: b :: bs) u = evalKnots (b :: bs) u := by
          by_cases hub : u ≤ b.1
          · have hueq : u = b.1 := le_antisymm hub hbu
            simp only [evalKnots, hua, hub, ↓reduceIte]
            rw [hueq]
            have hne0 : b.1 - a.1 ≠ 0 := by linarith
            have : a.2 + (b.2 - a.2) * (b.1 - a.1) / (b.1 - a.1) = b.2 := by field_simp; ring
            rw [this, evalKnots_le_head b bs le_rfl]
          · simp [evalKnots, hua, hub]
        have hev_p : evalKnots (a :: b :: bs) p = evalKnots (b :: bs) p := by
          by_cases hpb : p ≤ b.1
          · have hpeq : p = b.1 := le_antisymm hpb (le_trans hbu hpu)
            simp only [evalKnots, hpa, hpb, ↓reduceIte]
            rw [hpeq]
            have hne0 : b.1 - a.1 ≠ 0 := by linarith
            have : a.2 + (b.2 - a.2) * (b.1 - a.1) / (b.1 - a.1) = b.2 := by field_simp; ring
            rw [this, evalKnots_le_head b bs le_rfl]
          · simp [evalKnots, hpa, hpb]
        rw [hev_p, hev_u, hev_v]
        exact ih hne hx.2 (by simpa using hbu) (by simpa using hhi)
          (fun q hq => hno q (List.mem_cons_of_mem a hq))
      · -- `a.1 ≤ u ≤ p ≤ v ≤ b.1`: pure linear algebra on `[a.1, b.1]`
        have hpb : p ≤ b.1 := le_trans hpv hvb
        have hub : u ≤ b.1 := le_trans (le_trans hpu hpv) hvb
        have hne_ab : b.1 - a.1 ≠ 0 := by linarith
        have hne_uv : v - u ≠ 0 := by linarith
        have eval_on : ∀ r, a.1 ≤ r → r ≤ b.1 →
            evalKnots (a :: b :: bs) r = a.2 + (b.2 - a.2) * (r - a.1) / (b.1 - a.1) := by
          intro r hr1 hr2
          by_cases hra : r ≤ a.1
          · have hreq : r = a.1 := le_antisymm hra hr1
            simp [evalKnots, hreq]
          · simp [evalKnots, hra, hr2]
        rw [eval_on p (le_trans hlo' hpu) hpb, eval_on u hlo' hub,
          eval_on v (le_trans hlo' huv.le) hvb]
        field_simp
        ring

private theorem evalKnots_append_singleton {l : List (ℚ × ℚ)} (hl : l ≠ [])
    (hx : l.Pairwise (fun a b => a.1 < b.1)) (v z : ℚ) (hv : (l.getLast hl).1 < v) (p : ℚ) :
    evalKnots (l ++ [(v, z)]) p =
      if p ≤ (l.getLast hl).1 then evalKnots l p
      else if p ≤ v then
        (l.getLast hl).2 + (z - (l.getLast hl).2) * (p - (l.getLast hl).1) /
          (v - (l.getLast hl).1)
      else z := by
  induction l with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.getLast_singleton, evalKnots]
      rfl
    | cons b bs =>
      rw [List.pairwise_cons] at hx
      have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
      have hlast : (a :: b :: bs).getLast hl = (b :: bs).getLast hne := by simp
      rw [hlast] at hv ⊢
      have hab : a.1 < b.1 := hx.1 b (by simp)
      have hbl : b.1 ≤ ((b :: bs).getLast hne).1 := mem_fst_le_getLast hne hx.2 (by simp)
      simp only [List.cons_append, evalKnots]
      by_cases hpa : p ≤ a.1
      · have hpl : p ≤ ((b :: bs).getLast hne).1 := by linarith
        simp [hpa, hpl]
      · by_cases hpb : p ≤ b.1
        · have hpl : p ≤ ((b :: bs).getLast hne).1 := le_trans hpb hbl
          simp [hpa, hpb, hpl]
        · simp only [hpa, hpb, ↓reduceIte]
          exact ih hne hx.2 hv

private theorem evalKnots_revNeg {l : List (ℚ × ℚ)} (hl : l ≠ [])
    (hx : l.Pairwise (fun a b => a.1 < b.1)) (p : ℚ) :
    evalKnots (l.reverse.map (fun xy => (1 - xy.1, -xy.2))) p = -evalKnots l (1 - p) := by
  induction l with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil => simp [evalKnots]
    | cons b bs =>
      rw [List.pairwise_cons] at hx
      have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
      have hab : a.1 < b.1 := hx.1 b (by simp)
      set rev := (b :: bs).reverse.map (fun xy => (1 - xy.1, -xy.2))
      have hrev_ne : rev ≠ [] := by simp [rev]
      have hrev_pw : rev.Pairwise (fun u w => u.1 < w.1) := by
        have h1 : (b :: bs).reverse.Pairwise (fun u w => w.1 < u.1) :=
          List.pairwise_reverse.mpr hx.2
        exact List.pairwise_map.mpr (h1.imp fun h => by linarith)
      have hrev_last : rev.getLast hrev_ne = (1 - b.1, -b.2) := by
        simp [rev]
      have heq_list : (a :: b :: bs).reverse.map (fun xy => (1 - xy.1, -xy.2)) =
          rev ++ [(1 - a.1, -a.2)] := by
        simp [rev]
      rw [heq_list, evalKnots_append_singleton hrev_ne hrev_pw (1 - a.1) (-a.2)
        (by rw [hrev_last]; linarith)]
      rw [hrev_last]
      simp only [evalKnots]
      by_cases hp1 : p ≤ 1 - b.1
      · have h1p_a : ¬ 1 - p ≤ a.1 := by linarith
        by_cases h1p_b : 1 - p ≤ b.1
        · have hpeq : p = 1 - b.1 := by linarith
          simp only [hp1, h1p_a, h1p_b, ↓reduceIte]
          rw [ih hne hx.2, hpeq, sub_sub_cancel, evalKnots_le_head b bs le_rfl]
          have hne0 : b.1 - a.1 ≠ 0 := by linarith
          field_simp; ring
        · simp only [hp1, h1p_a, h1p_b, ↓reduceIte]
          exact ih hne hx.2
      · by_cases hp2 : p ≤ 1 - a.1
        · have h1p_b : 1 - p ≤ b.1 := by linarith
          by_cases h1p_a : 1 - p ≤ a.1
          · have hpeq : p = 1 - a.1 := by linarith
            simp only [hp1, hp2, h1p_a, ↓reduceIte]
            rw [hpeq]
            have hne0 : 1 - a.1 - (1 - b.1) ≠ 0 := by linarith
            field_simp; ring
          · simp only [hp1, hp2, h1p_a, h1p_b, ↓reduceIte]
            have hne1 : 1 - a.1 - (1 - b.1) ≠ 0 := by linarith
            have hne2 : b.1 - a.1 ≠ 0 := by linarith
            field_simp; ring
        · have h1p_a : 1 - p ≤ a.1 := by linarith
          simp [hp1, hp2, h1p_a]

private theorem pMinKnots_spec {l : List (ℚ × ℚ)} (hl : l ≠ [])
    (hx : l.Pairwise (fun a b => a.1 < b.1))
    (hy : l.Pairwise (fun a b => b.2 ≤ a.2))
    (h0 : 0 ≤ (l.head hl).2) (h1 : (l.getLast hl).2 ≤ 0) :
    (l.head hl).1 ≤ pMinKnots l ∧ pMinKnots l ≤ (l.getLast hl).1 ∧
      ∀ p, (l.head hl).1 ≤ p → p ≤ (l.getLast hl).1 →
        (evalKnots l p ≤ 0 ↔ pMinKnots l ≤ p) := by
  induction l with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.head_cons, List.getLast_singleton, pMinKnots, evalKnots] at h0 h1 ⊢
      refine ⟨le_rfl, le_rfl, fun p hp1 hp2 => ?_⟩
      have : p = a.1 := le_antisymm hp2 hp1
      subst this
      simp [h1]
    | cons b bs =>
      rw [List.pairwise_cons] at hx hy
      have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
      have hab : a.1 < b.1 := hx.1 b (by simp)
      have hyab : b.2 ≤ a.2 := hy.1 b (by simp)
      have hlast : (a :: b :: bs).getLast hl = (b :: bs).getLast hne := by simp
      have hbl : b.1 ≤ ((b :: bs).getLast hne).1 := mem_fst_le_getLast hne hx.2 (by simp)
      simp only [List.head_cons, hlast] at h0 h1 ⊢
      simp only [pMinKnots]
      by_cases ha0 : a.2 ≤ 0
      · have haeq : a.2 = 0 := le_antisymm ha0 h0
        simp only [ha0, ↓reduceIte]
        refine ⟨le_rfl, le_trans hab.le hbl, fun p hpa _ => ?_⟩
        constructor
        · intro _; exact hpa
        · intro _
          have hant := evalKnots_antitone (List.pairwise_cons.mpr hx) (List.pairwise_cons.mpr hy)
          calc evalKnots (a :: b :: bs) p ≤ evalKnots (a :: b :: bs) a.1 := hant hpa
            _ = a.2 := evalKnots_le_head a (b :: bs) le_rfl
            _ = 0 := haeq
      · have ha_pos : 0 < a.2 := lt_of_not_ge ha0
        by_cases hb0 : b.2 ≤ 0
        · simp only [ha0, hb0, ↓reduceIte]
          have hden_pos : 0 < a.2 - b.2 := by linarith
          have hdx_pos : 0 < b.1 - a.1 := sub_pos.mpr hab
          have hz_ge : a.1 ≤ segZero a.1 a.2 b.1 b.2 := by
            unfold segZero
            have : 0 ≤ a.2 * (b.1 - a.1) / (a.2 - b.2) :=
              div_nonneg (mul_nonneg ha_pos.le hdx_pos.le) hden_pos.le
            linarith
          have hz_le : segZero a.1 a.2 b.1 b.2 ≤ b.1 := by
            unfold segZero
            have h1' : a.2 * (b.1 - a.1) ≤ (a.2 - b.2) * (b.1 - a.1) := by nlinarith
            have h2' : a.2 * (b.1 - a.1) / (a.2 - b.2) ≤ b.1 - a.1 :=
              (div_le_iff₀ hden_pos).mpr (by linarith)
            linarith
          refine ⟨hz_ge, le_trans hz_le hbl, fun p hpa _ => ?_⟩
          by_cases hpb : p ≤ b.1
          · by_cases hpa' : p ≤ a.1
            · have hpeq : p = a.1 := le_antisymm hpa' hpa
              subst hpeq
              simp only [evalKnots_le_head a (b :: bs) le_rfl]
              have hz_gt : a.1 < segZero a.1 a.2 b.1 b.2 := by
                unfold segZero
                have : 0 < a.2 * (b.1 - a.1) / (a.2 - b.2) :=
                  div_pos (mul_pos ha_pos hdx_pos) hden_pos
                linarith
              constructor <;> intro h <;> linarith
            · simp only [evalKnots, hpa', hpb, ↓reduceIte]
              have heq_lin : a.2 + (b.2 - a.2) * (p - a.1) / (b.1 - a.1) =
                  (a.2 - b.2) / (b.1 - a.1) * (segZero a.1 a.2 b.1 b.2 - p) := by
                unfold segZero
                have hne1 : b.1 - a.1 ≠ 0 := hdx_pos.ne'
                have hne2 : a.2 - b.2 ≠ 0 := hden_pos.ne'
                field_simp; ring
              rw [heq_lin]
              have hcoef : 0 < (a.2 - b.2) / (b.1 - a.1) := div_pos hden_pos hdx_pos
              constructor
              · intro hle
                have hsub : segZero a.1 a.2 b.1 b.2 - p ≤ 0 :=
                  nonpos_of_mul_nonpos_right hle hcoef
                linarith
              · intro hle
                exact mul_nonpos_of_nonneg_of_nonpos hcoef.le (sub_nonpos.mpr hle)
          · have hgt : b.1 < p := lt_of_not_ge hpb
            have hle_p : segZero a.1 a.2 b.1 b.2 ≤ p := le_trans hz_le hgt.le
            have hant := evalKnots_antitone hx.2 hy.2
            have hev_le : evalKnots (a :: b :: bs) p ≤ 0 := by
              have hpa' : ¬ p ≤ a.1 := by linarith
              simp only [evalKnots, hpa', hpb, ↓reduceIte]
              calc evalKnots (b :: bs) p ≤ evalKnots (b :: bs) b.1 := hant hgt.le
                _ = b.2 := evalKnots_le_head b bs le_rfl
                _ ≤ 0 := hb0
            exact ⟨fun _ => hle_p, fun _ => hev_le⟩
        · have hb_pos : 0 < b.2 := lt_of_not_ge hb0
          simp only [ha0, hb0, ↓reduceIte]
          obtain ⟨hz1, hz2, hzspec⟩ := ih hne hx.2 hy.2 hb_pos.le h1
          simp only [List.head_cons] at hz1 hzspec
          refine ⟨le_trans hab.le hz1, hz2, fun p hpa hplast => ?_⟩
          by_cases hpb : p ≤ b.1
          · have hlt_z : p < pMinKnots (b :: bs) := by
              by_cases hpeq : p = b.1
              · subst hpeq
                have hnot : ¬ evalKnots (b :: bs) b.1 ≤ 0 := by
                  rw [evalKnots_le_head b bs le_rfl]; linarith
                have hnot' : ¬ pMinKnots (b :: bs) ≤ b.1 :=
                  mt (hzspec b.1 le_rfl hbl).mpr hnot
                exact lt_of_not_ge hnot'
              · exact lt_of_lt_of_le (lt_of_le_of_ne hpb hpeq) hz1
            have hant := evalKnots_antitone (List.pairwise_cons.mpr hx) (List.pairwise_cons.mpr hy)
            have hev_pos : 0 < evalKnots (a :: b :: bs) p := by
              have hb_ev : evalKnots (a :: b :: bs) b.1 = b.2 :=
                evalKnots_mem (List.pairwise_cons.mpr hx) (by simp)
              have := hant hpb
              linarith
            constructor <;> intro h <;> linarith
          · have hpa' : ¬ p ≤ a.1 := by linarith
            simp only [evalKnots, hpa', hpb, ↓reduceIte]
            exact hzspec p (by linarith) hplast

private theorem pMaxKnots_spec {l : List (ℚ × ℚ)} (hl : l ≠ [])
    (hx : l.Pairwise (fun a b => a.1 < b.1))
    (hy : l.Pairwise (fun a b => b.2 ≤ a.2))
    (h0 : 0 ≤ (l.head hl).2) (h1 : (l.getLast hl).2 ≤ 0) :
    (l.head hl).1 ≤ pMaxKnots l ∧ pMaxKnots l ≤ (l.getLast hl).1 ∧
      ∀ p, (l.head hl).1 ≤ p → p ≤ (l.getLast hl).1 →
        (0 ≤ evalKnots l p ↔ p ≤ pMaxKnots l) := by
  induction l with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.head_cons, List.getLast_singleton, pMaxKnots, evalKnots] at h0 h1 ⊢
      refine ⟨le_rfl, le_rfl, fun p hp1 hp2 => ?_⟩
      have : p = a.1 := le_antisymm hp2 hp1
      subst this
      simp [h0]
    | cons b bs =>
      rw [List.pairwise_cons] at hx hy
      have hne : b :: bs ≠ [] := List.cons_ne_nil _ _
      have hab : a.1 < b.1 := hx.1 b (by simp)
      have hyab : b.2 ≤ a.2 := hy.1 b (by simp)
      have hlast : (a :: b :: bs).getLast hl = (b :: bs).getLast hne := by simp
      have hbl : b.1 ≤ ((b :: bs).getLast hne).1 := mem_fst_le_getLast hne hx.2 (by simp)
      simp only [List.head_cons, hlast] at h0 h1 ⊢
      simp only [pMaxKnots]
      by_cases hbneg : b.2 < 0
      · simp only [hbneg, ↓reduceIte]
        by_cases ha0 : a.2 ≤ 0
        · have haeq : a.2 = 0 := le_antisymm ha0 h0
          simp only [ha0, ↓reduceIte]
          refine ⟨le_rfl, le_trans hab.le hbl, fun p hpa _ => ?_⟩
          by_cases hpa' : p ≤ a.1
          · have hpeq : p = a.1 := le_antisymm hpa' hpa
            subst hpeq
            simp [evalKnots_le_head a (b :: bs) le_rfl, haeq]
          · have hgt : a.1 < p := lt_of_not_ge hpa'
            have hneg_ev : evalKnots (a :: b :: bs) p < 0 := by
              by_cases hpb : p ≤ b.1
              · simp only [evalKnots, hpa', hpb, ↓reduceIte, haeq, zero_add, sub_zero]
                have hnum : b.2 * (p - a.1) < 0 :=
                  mul_neg_of_neg_of_pos hbneg (sub_pos.mpr hgt)
                rw [div_eq_mul_inv]
                exact mul_neg_of_neg_of_pos hnum (inv_pos.mpr (sub_pos.mpr hab))
              · simp only [evalKnots, hpa', hpb, ↓reduceIte]
                have hant := evalKnots_antitone hx.2 hy.2
                have := hant (le_of_not_ge hpb)
                rw [evalKnots_le_head b bs le_rfl] at this
                linarith
            constructor <;> intro h <;> linarith
        · have ha_pos : 0 < a.2 := lt_of_not_ge ha0
          simp only [ha0, ↓reduceIte]
          have hden_pos : 0 < a.2 - b.2 := by linarith
          have hdx_pos : 0 < b.1 - a.1 := sub_pos.mpr hab
          have hz_ge : a.1 ≤ segZero a.1 a.2 b.1 b.2 := by
            unfold segZero
            have : 0 ≤ a.2 * (b.1 - a.1) / (a.2 - b.2) :=
              div_nonneg (mul_nonneg ha_pos.le hdx_pos.le) hden_pos.le
            linarith
          have hz_lt : segZero a.1 a.2 b.1 b.2 < b.1 := by
            unfold segZero
            have h1' : a.2 * (b.1 - a.1) < (a.2 - b.2) * (b.1 - a.1) := by nlinarith
            have h2' : a.2 * (b.1 - a.1) / (a.2 - b.2) < b.1 - a.1 :=
              (div_lt_iff₀ hden_pos).mpr (by linarith)
            linarith
          refine ⟨hz_ge, le_trans hz_lt.le hbl, fun p hpa _ => ?_⟩
          by_cases hpb : p ≤ b.1
          · by_cases hpa' : p ≤ a.1
            · have hpeq : p = a.1 := le_antisymm hpa' hpa
              subst hpeq
              simp [evalKnots_le_head a (b :: bs) le_rfl, ha_pos.le, hz_ge]
            · simp only [evalKnots, hpa', hpb, ↓reduceIte]
              have heq_lin : a.2 + (b.2 - a.2) * (p - a.1) / (b.1 - a.1) =
                  (a.2 - b.2) / (b.1 - a.1) * (segZero a.1 a.2 b.1 b.2 - p) := by
                unfold segZero
                have hne1 : b.1 - a.1 ≠ 0 := hdx_pos.ne'
                have hne2 : a.2 - b.2 ≠ 0 := hden_pos.ne'
                field_simp; ring
              rw [heq_lin]
              have hcoef : 0 < (a.2 - b.2) / (b.1 - a.1) := div_pos hden_pos hdx_pos
              constructor
              · intro hnn
                have hsub : 0 ≤ segZero a.1 a.2 b.1 b.2 - p :=
                  nonneg_of_mul_nonneg_right hnn hcoef
                linarith
              · intro hle
                exact mul_nonneg hcoef.le (sub_nonneg.mpr hle)
          · have hgt : b.1 < p := lt_of_not_ge hpb
            have hpa' : ¬ p ≤ a.1 := by linarith
            simp only [evalKnots, hpa', hpb, ↓reduceIte]
            have hant := evalKnots_antitone hx.2 hy.2
            have hev_neg : evalKnots (b :: bs) p < 0 := by
              have := hant hgt.le
              rw [evalKnots_le_head b bs le_rfl] at this
              linarith
            constructor <;> intro h <;> linarith
      · have hb_nn : 0 ≤ b.2 := le_of_not_gt hbneg
        simp only [hbneg, ↓reduceIte]
        obtain ⟨hz1, hz2, hzspec⟩ := ih hne hx.2 hy.2 hb_nn h1
        simp only [List.head_cons] at hz1 hzspec
        refine ⟨le_trans hab.le hz1, hz2, fun p hpa hplast => ?_⟩
        by_cases hpb : p ≤ b.1
        · have hant := evalKnots_antitone (List.pairwise_cons.mpr hx) (List.pairwise_cons.mpr hy)
          have hev_nn : 0 ≤ evalKnots (a :: b :: bs) p := by
            have hb_ev : evalKnots (a :: b :: bs) b.1 = b.2 :=
              evalKnots_mem (List.pairwise_cons.mpr hx) (by simp)
            have := hant hpb
            linarith
          exact ⟨fun _ => le_trans hpb hz1, fun _ => hev_nn⟩
        · have hpa' : ¬ p ≤ a.1 := by linarith
          simp only [evalKnots, hpa', hpb, ↓reduceIte]
          exact hzspec p (by linarith) hplast

private theorem segMaxCost_spec {x₁ y₁ x₂ y₂ : ℚ} (hx : x₁ < x₂) (hy : y₂ ≤ y₁) :
    (∀ p, x₁ ≤ p → p ≤ x₂ →
      p * (y₁ + (y₂ - y₁) * (p - x₁) / (x₂ - x₁)) ≤ segMaxCost x₁ y₁ x₂ y₂) ∧
    (∃ p, x₁ ≤ p ∧ p ≤ x₂ ∧
      p * (y₁ + (y₂ - y₁) * (p - x₁) / (x₂ - x₁)) = segMaxCost x₁ y₁ x₂ y₂) := by
  have hdx : 0 < x₂ - x₁ := sub_pos.mpr hx
  have hdx_ne : x₂ - x₁ ≠ 0 := hdx.ne'
  have val_x1 : x₁ * (y₁ + (y₂ - y₁) * (x₁ - x₁) / (x₂ - x₁)) = x₁ * y₁ := by simp
  have val_x2 : x₂ * (y₁ + (y₂ - y₁) * (x₂ - x₁) / (x₂ - x₁)) = x₂ * y₂ := by
    field_simp; ring
  unfold segMaxCost
  by_cases hlt : y₂ < y₁
  · simp only [hlt, ↓reduceIte]
    set pv := (y₁ * x₂ - y₂ * x₁) / (2 * (y₁ - y₂))
    have hdy : 0 < y₁ - y₂ := sub_pos.mpr hlt
    have hdy_ne : y₁ - y₂ ≠ 0 := hdy.ne'
    have hsq : ∀ p : ℚ,
        pv * (y₁ + (y₂ - y₁) * (pv - x₁) / (x₂ - x₁)) -
          p * (y₁ + (y₂ - y₁) * (p - x₁) / (x₂ - x₁)) =
        (y₁ - y₂) / (x₂ - x₁) * (p - pv) ^ 2 := by
      intro p
      dsimp only [pv]
      field_simp
      ring
    have hcoef : 0 ≤ (y₁ - y₂) / (x₂ - x₁) := div_nonneg hdy.le hdx.le
    by_cases hpv : x₁ ≤ pv ∧ pv ≤ x₂
    · simp only [hpv, and_self, ↓reduceIte]
      refine ⟨fun p _ _ => ?_, ⟨pv, hpv.1, hpv.2, rfl⟩⟩
      linarith [hsq p, mul_nonneg hcoef (sq_nonneg (p - pv))]
    · simp only [hpv, ↓reduceIte]
      have hside : pv < x₁ ∨ x₂ < pv := by by_contra h; push Not at h; exact hpv h
      refine ⟨fun p hp1 hp2 => ?_, ?_⟩
      · rcases hside with hleft | hright
        · have h2 := hsq x₁; rw [val_x1] at h2
          have hmul := mul_le_mul_of_nonneg_left (by nlinarith : (x₁ - pv) ^ 2 ≤ (p - pv) ^ 2) hcoef
          exact le_trans (by linarith [hsq p]) (le_max_left _ _)
        · have h2 := hsq x₂; rw [val_x2] at h2
          have hmul := mul_le_mul_of_nonneg_left (by nlinarith : (x₂ - pv) ^ 2 ≤ (p - pv) ^ 2) hcoef
          exact le_trans (by linarith [hsq p]) (le_max_right _ _)
      · by_cases hcmp : x₁ * y₁ ≤ x₂ * y₂
        · exact ⟨x₂, hx.le, le_rfl, by rw [val_x2, max_eq_right hcmp]⟩
        · exact ⟨x₁, le_rfl, hx.le, by rw [val_x1, max_eq_left (le_of_not_ge hcmp)]⟩
  · have hyeq : y₂ = y₁ := le_antisymm hy (le_of_not_gt hlt)
    subst hyeq
    simp only [hlt, ↓reduceIte, sub_self, zero_mul, zero_div, add_zero]
    refine ⟨fun p hp1 hp2 => ?_, ?_⟩
    · by_cases hy0 : 0 ≤ y₂
      · exact le_trans (mul_le_mul_of_nonneg_right hp2 hy0) (le_max_right _ _)
      · have : p * y₂ ≤ x₁ * y₂ := by nlinarith
        exact le_trans this (le_max_left _ _)
    · by_cases hcmp : x₁ * y₂ ≤ x₂ * y₂
      · exact ⟨x₂, hx.le, le_rfl, (max_eq_right hcmp).symm⟩
      · exact ⟨x₁, le_rfl, hx.le, (max_eq_left (le_of_not_ge hcmp)).symm⟩

private theorem maxBuyCostKnots_spec {l : List (ℚ × ℚ)} (hl : 2 ≤ l.length)
    (hx : l.Pairwise (fun a b => a.1 < b.1))
    (hy : l.Pairwise (fun a b => b.2 ≤ a.2)) :
    have hne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
    (∀ p, (l.head hne).1 ≤ p → p ≤ (l.getLast hne).1 →
      p * evalKnots l p ≤ maxBuyCostKnots l) ∧
    (∃ p, (l.head hne).1 ≤ p ∧ p ≤ (l.getLast hne).1 ∧
      p * evalKnots l p = maxBuyCostKnots l) := by
  induction l with
  | nil => simp at hl
  | cons a rest ih =>
    cases rest with
    | nil => simp at hl
    | cons b bs =>
      rw [List.pairwise_cons] at hx hy
      have hab : a.1 < b.1 := hx.1 b (by simp)
      have hyab : b.2 ≤ a.2 := hy.1 b (by simp)
      obtain ⟨hseg_le, ⟨p₀, hp₀1, hp₀2, hp₀eq⟩⟩ := segMaxCost_spec hab hyab
      have eval_on : ∀ r, a.1 ≤ r → r ≤ b.1 →
          evalKnots (a :: b :: bs) r = a.2 + (b.2 - a.2) * (r - a.1) / (b.1 - a.1) := by
        intro r hr1 hr2
        by_cases hra : r ≤ a.1
        · have hreq : r = a.1 := le_antisymm hra hr1
          simp [evalKnots, hreq]
        · simp [evalKnots, hra, hr2]
      cases bs with
      | nil =>
        simp only [maxBuyCostKnots, List.head_cons, List.getLast_cons_cons, List.getLast_singleton]
        refine ⟨fun p hp1 hp2 => ?_, ⟨p₀, hp₀1, hp₀2, ?_⟩⟩
        · rw [eval_on p hp1 hp2]; exact hseg_le p hp1 hp2
        · rw [eval_on p₀ hp₀1 hp₀2, hp₀eq]
      | cons c cs =>
        have hlen' : 2 ≤ (b :: c :: cs).length := by simp
        obtain ⟨htail_le, ⟨p₁, hp₁1, hp₁2, hp₁eq⟩⟩ := ih hlen' hx.2 hy.2
        have hne_tail : b :: c :: cs ≠ [] := List.cons_ne_nil _ _
        have hlast : (a :: b :: c :: cs).getLast (List.cons_ne_nil _ _) =
            (b :: c :: cs).getLast hne_tail := by simp
        have hbl : b.1 ≤ ((b :: c :: cs).getLast hne_tail).1 :=
          mem_fst_le_getLast hne_tail hx.2 (by simp)
        simp only [maxBuyCostKnots, List.head_cons, hlast]
        refine ⟨fun p hp1 hp2 => ?_, ?_⟩
        · by_cases hpb : p ≤ b.1
          · rw [eval_on p hp1 hpb]
            exact le_trans (hseg_le p hp1 hpb) (le_max_left _ _)
          · have hpa' : ¬ p ≤ a.1 := by linarith
            rw [evalKnots]
            simp only [hpa', hpb, ↓reduceIte]
            exact le_trans (htail_le p (by simpa using le_of_not_ge hpb) hp2) (le_max_right _ _)
        · by_cases hcmp : segMaxCost a.1 a.2 b.1 b.2 ≤ maxBuyCostKnots (b :: c :: cs)
          · refine ⟨p₁, le_trans hab.le (by simpa using hp₁1), hp₁2, ?_⟩
            have hev : evalKnots (a :: b :: c :: cs) p₁ = evalKnots (b :: c :: cs) p₁ := by
              by_cases hpb : p₁ ≤ b.1
              · have hpeq : p₁ = b.1 := le_antisymm hpb (by simpa using hp₁1)
                subst hpeq
                rw [@evalKnots_mem _ (List.pairwise_cons.mpr hx) b (by simp),
                  evalKnots_le_head b (c :: cs) le_rfl]
              · have hpa' : ¬ p₁ ≤ a.1 := by linarith
                simp [evalKnots, hpa', hpb]
            rw [hev, hp₁eq, max_eq_right hcmp]
          · refine ⟨p₀, hp₀1, le_trans hp₀2 hbl, ?_⟩
            rw [eval_on p₀ hp₀1 hp₀2, hp₀eq, max_eq_left (le_of_not_ge hcmp)]

/-! #### `DemandSchedule` Structure and Operations -/

/-- A continuous piecewise-linear antitone rational demand schedule on `[0, 1]` with
`d(0) ≥ 0 ≥ d(1)`, represented by its strictly increasing knot list `knots : List (ℚ × ℚ)`. -/
@[ext]
structure DemandSchedule where
  /-- Strictly increasing list of rational `(price, demand)` knots spanning `[0, 1]`. -/
  knots : List (ℚ × ℚ)
  nonempty : knots ≠ []
  head_x : (knots.head nonempty).1 = 0
  last_x : (knots.getLast nonempty).1 = 1
  x_strictMono : knots.Pairwise (fun a b => a.1 < b.1)
  y_antitone : knots.Pairwise (fun a b => b.2 ≤ a.2)
  head_y_nonneg : 0 ≤ (knots.head nonempty).2
  last_y_nonpos : (knots.getLast nonempty).2 ≤ 0

instance : DecidableEq DemandSchedule := fun a b =>
  decidable_of_iff (a.knots = b.knots)
    ⟨fun h => DemandSchedule.ext h, fun h => congrArg DemandSchedule.knots h⟩

/-- Evaluate a `DemandSchedule` at price `p : ℚ`. -/
def DemandSchedule.eval (d : DemandSchedule) (p : ℚ) : ℚ :=
  evalKnots d.knots p

theorem DemandSchedule.length_ge_two (d : DemandSchedule) : 2 ≤ d.knots.length := by
  cases hk : d.knots with
  | nil => exact absurd hk d.nonempty
  | cons a rest =>
    cases rest with
    | nil =>
      have h0 := d.head_x
      have h1 := d.last_x
      simp [hk] at h0 h1
      linarith
    | cons b bs => simp

theorem DemandSchedule.antitone (d : DemandSchedule) : Antitone d.eval :=
  evalKnots_antitone d.x_strictMono d.y_antitone

theorem DemandSchedule.eval_zero_nonneg (d : DemandSchedule) : 0 ≤ d.eval 0 := by
  unfold DemandSchedule.eval
  cases hk : d.knots with
  | nil => exact absurd hk d.nonempty
  | cons a rest =>
    have hx0 : a.1 = 0 := by simpa [hk] using d.head_x
    have hy0 : 0 ≤ a.2 := by simpa [hk] using d.head_y_nonneg
    rw [evalKnots_le_head a rest (by linarith)]
    exact hy0

theorem DemandSchedule.eval_one_nonpos (d : DemandSchedule) : d.eval 1 ≤ 0 := by
  unfold DemandSchedule.eval
  rw [evalKnots_ge_last d.nonempty d.x_strictMono (by rw [d.last_x])]
  exact d.last_y_nonpos

/-- Constant zero demand schedule. -/
def DemandSchedule.zero : DemandSchedule where
  knots := [(0, 0), (1, 0)]
  nonempty := List.cons_ne_nil _ _
  head_x := rfl
  last_x := rfl
  x_strictMono := by decide
  y_antitone := by decide
  head_y_nonneg := le_rfl
  last_y_nonpos := le_rfl

instance : Zero DemandSchedule := ⟨DemandSchedule.zero⟩

@[simp]
theorem DemandSchedule.eval_zero_schedule (p : ℚ) : (0 : DemandSchedule).eval p = 0 := by
  change evalKnots [(0, 0), (1, 0)] p = 0
  unfold evalKnots
  by_cases h0 : p ≤ 0
  · simp [h0]
  · by_cases h1 : p ≤ 1
    · simp [h0, h1]
    · simp [h0, h1, evalKnots]

/-- Mirror-negation of a demand schedule: `p ↦ -d(1 - p)`. -/
def DemandSchedule.negMirror (d : DemandSchedule) : DemandSchedule where
  knots := d.knots.reverse.map (fun xy => (1 - xy.1, -xy.2))
  nonempty := by simp [d.nonempty]
  head_x := by have h := d.last_x; simp [List.head_reverse, h]
  last_x := by have h := d.head_x; simp [List.getLast_reverse, h]
  x_strictMono := by
    have h1 := List.pairwise_reverse.mpr d.x_strictMono
    exact List.pairwise_map.mpr (h1.imp fun h => by linarith)
  y_antitone := by
    have h1 := List.pairwise_reverse.mpr d.y_antitone
    exact List.pairwise_map.mpr (h1.imp fun h => by linarith)
  head_y_nonneg := by have h := d.last_y_nonpos; simp [List.head_reverse]; linarith
  last_y_nonpos := by have h := d.head_y_nonneg; simp [List.getLast_reverse]; linarith

theorem DemandSchedule.eval_negMirror (d : DemandSchedule) (p : ℚ) :
    d.negMirror.eval p = -d.eval (1 - p) :=
  evalKnots_revNeg d.nonempty d.x_strictMono p

private theorem mem_mergeUnique {xs ys : List ℚ} {z : ℚ} :
    z ∈ mergeUnique xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  fun_induction mergeUnique xs ys with
  | case1 ys => simp
  | case2 x xs => simp
  | case3 x xs y ys hlt ih =>
    simp only [List.mem_cons, ih]
    tauto
  | case4 x xs y ys hnot hgt ih =>
    simp only [List.mem_cons, ih]
    tauto
  | case5 x xs y ys h1 h2 ih =>
    have hxy : x = y := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
    subst hxy
    simp only [List.mem_cons, ih]
    tauto

private theorem pairwise_mergeUnique {xs ys : List ℚ}
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) :
    (mergeUnique xs ys).Pairwise (· < ·) := by
  fun_induction mergeUnique xs ys with
  | case1 ys => exact hy
  | case2 x xs => exact hx
  | case3 x xs y ys hlt ih =>
    rw [List.pairwise_cons] at hx ⊢
    refine ⟨fun z hz => ?_, ih hx.2 hy⟩
    rw [mem_mergeUnique] at hz
    rcases hz with h1 | h2
    · exact hx.1 z h1
    · rcases List.mem_cons.mp h2 with rfl | h2'
      · exact hlt
      · rw [List.pairwise_cons] at hy
        exact lt_trans hlt (hy.1 z h2')
  | case4 x xs y ys hnot hgt ih =>
    rw [List.pairwise_cons] at hy ⊢
    refine ⟨fun z hz => ?_, ih hx hy.2⟩
    rw [mem_mergeUnique] at hz
    rcases hz with h1 | h2
    · rcases List.mem_cons.mp h1 with rfl | h1'
      · exact hgt
      · rw [List.pairwise_cons] at hx
        exact lt_trans hgt (hx.1 z h1')
    · exact hy.1 z h2
  | case5 x xs y ys h1 h2 ih =>
    have hxy : x = y := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
    subst hxy
    rw [List.pairwise_cons] at hx hy ⊢
    refine ⟨fun z hz => ?_, ih hx.2 hy.2⟩
    rw [mem_mergeUnique] at hz
    rcases hz with h1' | h2'
    · exact hx.1 z h1'
    · exact hy.1 z h2'

private theorem mergeUnique_knots_props (d₁ d₂ : DemandSchedule) :
    let xs := mergeUnique (d₁.knots.map Prod.fst) (d₂.knots.map Prod.fst)
    xs.Pairwise (· < ·) ∧ (0 : ℚ) ∈ xs ∧ (1 : ℚ) ∈ xs ∧
      ∀ hne : xs ≠ [], xs.head hne = 0 ∧ xs.getLast hne = 1 := by
  intro xs
  have hpw₁ : (d₁.knots.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.mpr d₁.x_strictMono
  have hpw₂ : (d₂.knots.map Prod.fst).Pairwise (· < ·) := List.pairwise_map.mpr d₂.x_strictMono
  have hpw : xs.Pairwise (· < ·) := pairwise_mergeUnique hpw₁ hpw₂
  have h0_mem : (0 : ℚ) ∈ xs := by
    rw [mem_mergeUnique]; left; rw [← d₁.head_x]
    exact List.mem_map_of_mem (List.head_mem d₁.nonempty)
  have h1_mem : (1 : ℚ) ∈ xs := by
    rw [mem_mergeUnique]; left; rw [← d₁.last_x]
    exact List.mem_map_of_mem (List.getLast_mem d₁.nonempty)
  refine ⟨hpw, h0_mem, h1_mem, fun hne => ⟨?_, ?_⟩⟩
  · refine le_antisymm (pairwise_head_le_all hne hpw 0 h0_mem) ?_
    have hm := List.head_mem hne
    rw [mem_mergeUnique] at hm
    rcases hm with h | h
    · obtain ⟨q, hq, heq⟩ := List.mem_map.mp h
      rw [← heq, ← d₁.head_x]; exact head_fst_le_mem d₁.nonempty d₁.x_strictMono hq
    · obtain ⟨q, hq, heq⟩ := List.mem_map.mp h
      rw [← heq, ← d₂.head_x]; exact head_fst_le_mem d₂.nonempty d₂.x_strictMono hq
  · refine le_antisymm ?_ (pairwise_all_le_getLast hne hpw 1 h1_mem)
    have hm := List.getLast_mem hne
    rw [mem_mergeUnique] at hm
    rcases hm with h | h
    · obtain ⟨q, hq, heq⟩ := List.mem_map.mp h
      rw [← heq, ← d₁.last_x]; exact mem_fst_le_getLast d₁.nonempty d₁.x_strictMono hq
    · obtain ⟨q, hq, heq⟩ := List.mem_map.mp h
      rw [← heq, ← d₂.last_x]; exact mem_fst_le_getLast d₂.nonempty d₂.x_strictMono hq

/-- Pointwise sum of two `DemandSchedule`s. -/
def DemandSchedule.add (d₁ d₂ : DemandSchedule) : DemandSchedule :=
  let xs := mergeUnique (d₁.knots.map Prod.fst) (d₂.knots.map Prod.fst)
  have hprops := mergeUnique_knots_props d₁ d₂
  have hxs_ne : xs ≠ [] := List.ne_nil_of_mem hprops.2.1
  have hhl : xs.head hxs_ne = 0 ∧ xs.getLast hxs_ne = 1 := hprops.2.2.2 hxs_ne
  { knots := xs.map (fun x => (x, d₁.eval x + d₂.eval x))
    nonempty := by simp [hxs_ne]
    head_x := by rw [List.head_map]; exact hhl.1
    last_x := by rw [List.getLast_map]; exact hhl.2
    x_strictMono := List.pairwise_map.mpr hprops.1
    y_antitone := List.pairwise_map.mpr (hprops.1.imp fun h =>
      add_le_add (d₁.antitone h.le) (d₂.antitone h.le))
    head_y_nonneg := by
      rw [List.head_map]; dsimp only; rw [hhl.1]
      exact add_nonneg d₁.eval_zero_nonneg d₂.eval_zero_nonneg
    last_y_nonpos := by
      rw [List.getLast_map]; dsimp only; rw [hhl.2]
      exact add_nonpos d₁.eval_one_nonpos d₂.eval_one_nonpos }

private theorem evalKnots_map_sum {xs : List ℚ} (hxs_ne : xs ≠ [])
    (hpw : xs.Pairwise (· < ·)) (d₁ d₂ : DemandSchedule)
    (hsub₁ : ∀ q ∈ d₁.knots, xs.head hxs_ne ≤ q.1 → q.1 ∈ xs)
    (hsub₂ : ∀ q ∈ d₂.knots, xs.head hxs_ne ≤ q.1 → q.1 ∈ xs)
    (hlo : 0 ≤ xs.head hxs_ne) (hhi : xs.getLast hxs_ne ≤ 1)
    {p : ℚ} (hp1 : xs.head hxs_ne ≤ p) (hp2 : p ≤ xs.getLast hxs_ne) :
    evalKnots (xs.map (fun x => (x, d₁.eval x + d₂.eval x))) p = d₁.eval p + d₂.eval p := by
  induction xs with
  | nil => contradiction
  | cons u rest ih =>
    cases rest with
    | nil =>
      simp only [List.head_cons, List.getLast_singleton] at hp1 hp2
      have hpeq : p = u := le_antisymm hp2 hp1
      subst hpeq
      simp [evalKnots]
    | cons v vs =>
      rw [List.pairwise_cons] at hpw
      have hne : v :: vs ≠ [] := List.cons_ne_nil _ _
      have huv : u < v := hpw.1 v (by simp)
      have hlo_u : 0 ≤ u := by simpa using hlo
      have hlast_eq : (u :: v :: vs).getLast hxs_ne = (v :: vs).getLast hne := by simp
      have hhi_v : v ≤ 1 := by
        have hv_le := pairwise_all_le_getLast hne hpw.2 v (by simp)
        rw [hlast_eq] at hhi
        exact le_trans hv_le hhi
      by_cases hpu : p ≤ u
      · have hpeq : p = u := le_antisymm hpu (by simpa using hp1)
        subst hpeq
        simp [evalKnots]
      · by_cases hpv : p ≤ v
        · simp only [List.map_cons, evalKnots, hpu, hpv, ↓reduceIte]
          have hno₁ : ∀ q ∈ d₁.knots, q.1 ≤ u ∨ v ≤ q.1 := by
            intro q hq
            by_cases hqu : q.1 ≤ u
            · exact Or.inl hqu
            · have hm := hsub₁ q hq (by simpa using le_of_not_ge hqu)
              rcases List.mem_cons.mp hm with heq | hm'
              · linarith
              · exact Or.inr (pairwise_head_le_all hne hpw.2 q.1 hm')
          have hno₂ : ∀ q ∈ d₂.knots, q.1 ≤ u ∨ v ≤ q.1 := by
            intro q hq
            by_cases hqu : q.1 ≤ u
            · exact Or.inl hqu
            · have hm := hsub₂ q hq (by simpa using le_of_not_ge hqu)
              rcases List.mem_cons.mp hm with heq | hm'
              · linarith
              · exact Or.inr (pairwise_head_le_all hne hpw.2 q.1 hm')
          have hev₁ := evalKnots_affine_on d₁.nonempty d₁.x_strictMono
            (by rw [d₁.head_x]; exact hlo_u) (by rw [d₁.last_x]; exact hhi_v)
            huv (by linarith) hpv hno₁
          have hev₂ := evalKnots_affine_on d₂.nonempty d₂.x_strictMono
            (by rw [d₂.head_x]; exact hlo_u) (by rw [d₂.last_x]; exact hhi_v)
            huv (by linarith) hpv hno₂
          change d₁.eval u + d₂.eval u +
              (d₁.eval v + d₂.eval v - (d₁.eval u + d₂.eval u)) * (p - u) / (v - u) =
              evalKnots d₁.knots p + evalKnots d₂.knots p
          rw [hev₁, hev₂]
          change d₁.eval u + d₂.eval u +
              (d₁.eval v + d₂.eval v - (d₁.eval u + d₂.eval u)) * (p - u) / (v - u) =
              (d₁.eval u + (d₁.eval v - d₁.eval u) * (p - u) / (v - u)) +
              (d₂.eval u + (d₂.eval v - d₂.eval u) * (p - u) / (v - u))
          have hne_uv : v - u ≠ 0 := by linarith
          field_simp; ring
        · simp only [List.map_cons, evalKnots, hpu, hpv, ↓reduceIte]
          have hsub₁' : ∀ q ∈ d₁.knots, (v :: vs).head hne ≤ q.1 → q.1 ∈ v :: vs := by
            intro q hq hqv
            simp only [List.head_cons] at hqv
            have hm := hsub₁ q hq (by simpa using le_trans huv.le hqv)
            rcases List.mem_cons.mp hm with heq | hm'
            · linarith
            · exact hm'
          have hsub₂' : ∀ q ∈ d₂.knots, (v :: vs).head hne ≤ q.1 → q.1 ∈ v :: vs := by
            intro q hq hqv
            simp only [List.head_cons] at hqv
            have hm := hsub₂ q hq (by simpa using le_trans huv.le hqv)
            rcases List.mem_cons.mp hm with heq | hm'
            · linarith
            · exact hm'
          exact ih hne hpw.2 hsub₁' hsub₂' (by simpa using le_trans hlo_u huv.le)
            (by simpa [hlast_eq] using hhi) (by simpa using le_of_not_ge hpv)
            (by simpa [hlast_eq] using hp2)

theorem DemandSchedule.eval_add (d₁ d₂ : DemandSchedule) (p : ℚ) :
    (d₁.add d₂).eval p = d₁.eval p + d₂.eval p := by
  have hprops := mergeUnique_knots_props d₁ d₂
  set xs := mergeUnique (d₁.knots.map Prod.fst) (d₂.knots.map Prod.fst) with hxs_def
  have hxs_ne : xs ≠ [] := List.ne_nil_of_mem hprops.2.1
  have hhl : xs.head hxs_ne = 0 ∧ xs.getLast hxs_ne = 1 := hprops.2.2.2 hxs_ne
  by_cases hp0 : p ≤ 0
  · have hcl : ∀ d : DemandSchedule, d.eval p = d.eval 0 := fun d => by
      unfold DemandSchedule.eval
      cases hk : d.knots with
      | nil => exact absurd hk d.nonempty
      | cons a rest =>
        have ha : a.1 = 0 := by simpa [hk] using d.head_x
        rw [evalKnots_le_head a rest (by linarith), evalKnots_le_head a rest (by linarith)]
    rw [hcl (d₁.add d₂), hcl d₁, hcl d₂]
    change evalKnots (xs.map (fun x => (x, d₁.eval x + d₂.eval x))) 0 = d₁.eval 0 + d₂.eval 0
    cases hxs : xs with
    | nil => exact absurd hxs hxs_ne
    | cons x rest =>
      have hx0 : x = 0 := by simpa [hxs] using hhl.1
      subst hx0
      exact evalKnots_le_head (0, d₁.eval 0 + d₂.eval 0) _ le_rfl
  · by_cases hp1 : 1 ≤ p
    · have hcl : ∀ d : DemandSchedule, d.eval p = d.eval 1 := fun d => by
        unfold DemandSchedule.eval
        rw [evalKnots_ge_last d.nonempty d.x_strictMono (by rw [d.last_x]; exact hp1),
          evalKnots_ge_last d.nonempty d.x_strictMono (by rw [d.last_x])]
      rw [hcl (d₁.add d₂), hcl d₁, hcl d₂]
      change evalKnots (xs.map (fun x => (x, d₁.eval x + d₂.eval x))) 1 = d₁.eval 1 + d₂.eval 1
      have hne_m : xs.map (fun x => (x, d₁.eval x + d₂.eval x)) ≠ [] := by simp [hxs_ne]
      rw [evalKnots_ge_last hne_m (List.pairwise_map.mpr hprops.1)
        (by rw [List.getLast_map]; exact hhl.2.le)]
      rw [List.getLast_map]; dsimp only; rw [hhl.2]
    · change evalKnots (xs.map (fun x => (x, d₁.eval x + d₂.eval x))) p = d₁.eval p + d₂.eval p
      exact evalKnots_map_sum hxs_ne hprops.1 d₁ d₂
        (fun q hq _ => mem_mergeUnique.mpr (Or.inl (List.mem_map_of_mem hq)))
        (fun q hq _ => mem_mergeUnique.mpr (Or.inr (List.mem_map_of_mem hq)))
        (by rw [hhl.1]) (by rw [hhl.2]) (by rw [hhl.1]; linarith) (by rw [hhl.2]; linarith)

/-- Sum a list of demand schedules. -/
def DemandSchedule.sumList (L : List DemandSchedule) : DemandSchedule :=
  L.foldr DemandSchedule.add 0

theorem DemandSchedule.eval_sumList (L : List DemandSchedule) (p : ℚ) :
    (DemandSchedule.sumList L).eval p = (L.map (fun d => d.eval p)).sum := by
  induction L with
  | nil => simp [DemandSchedule.sumList]
  | cons d rest ih =>
    change (d.add (DemandSchedule.sumList rest)).eval p =
      d.eval p + (rest.map (fun d => d.eval p)).sum
    rw [DemandSchedule.eval_add, ih]

/-- Leftmost zero `pMin d ∈ [0, 1]`. -/
def DemandSchedule.pMin (d : DemandSchedule) : ℚ := pMinKnots d.knots

/-- Rightmost zero `pMax d ∈ [0, 1]`. -/
def DemandSchedule.pMax (d : DemandSchedule) : ℚ := pMaxKnots d.knots

/-- Canonical zero midpoint `(pMin d + pMax d) / 2 ∈ [0, 1]`. -/
def DemandSchedule.zeroMidpoint (d : DemandSchedule) : ℚ := (d.pMin + d.pMax) / 2

theorem DemandSchedule.eval_le_zero_iff (d : DemandSchedule) {p : ℚ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    d.eval p ≤ 0 ↔ d.pMin ≤ p := by
  have hspec := pMinKnots_spec d.nonempty d.x_strictMono d.y_antitone
    d.head_y_nonneg d.last_y_nonpos
  rw [d.head_x, d.last_x] at hspec
  exact hspec.2.2 p hp0 hp1

theorem DemandSchedule.eval_nonneg_iff (d : DemandSchedule) {p : ℚ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ d.eval p ↔ p ≤ d.pMax := by
  have hspec := pMaxKnots_spec d.nonempty d.x_strictMono d.y_antitone
    d.head_y_nonneg d.last_y_nonpos
  rw [d.head_x, d.last_x] at hspec
  exact hspec.2.2 p hp0 hp1

theorem DemandSchedule.pMin_mem_Icc (d : DemandSchedule) : 0 ≤ d.pMin ∧ d.pMin ≤ 1 := by
  have hspec := pMinKnots_spec d.nonempty d.x_strictMono d.y_antitone
    d.head_y_nonneg d.last_y_nonpos
  rw [d.head_x, d.last_x] at hspec
  exact ⟨hspec.1, hspec.2.1⟩

theorem DemandSchedule.pMax_mem_Icc (d : DemandSchedule) : 0 ≤ d.pMax ∧ d.pMax ≤ 1 := by
  have hspec := pMaxKnots_spec d.nonempty d.x_strictMono d.y_antitone
    d.head_y_nonneg d.last_y_nonpos
  rw [d.head_x, d.last_x] at hspec
  exact ⟨hspec.1, hspec.2.1⟩

theorem DemandSchedule.pMin_le_pMax (d : DemandSchedule) : d.pMin ≤ d.pMax := by
  by_contra h
  have hlt : d.pMax < d.pMin := lt_of_not_ge h
  set m := (d.pMax + d.pMin) / 2 with hm_def
  have hm0 : 0 ≤ m := by linarith [d.pMin_mem_Icc.1, d.pMax_mem_Icc.1, hm_def]
  have hm1 : m ≤ 1 := by linarith [d.pMin_mem_Icc.2, d.pMax_mem_Icc.2, hm_def]
  have h1 : ¬ d.eval m ≤ 0 := by rw [d.eval_le_zero_iff hm0 hm1]; linarith [hm_def]
  have h2 : ¬ 0 ≤ d.eval m := by rw [d.eval_nonneg_iff hm0 hm1]; linarith [hm_def]
  linarith

theorem DemandSchedule.eval_eq_zero_iff (d : DemandSchedule) {p : ℚ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    d.eval p = 0 ↔ d.pMin ≤ p ∧ p ≤ d.pMax := by
  rw [le_antisymm_iff, d.eval_le_zero_iff hp0 hp1, d.eval_nonneg_iff hp0 hp1]

theorem DemandSchedule.zeroMidpoint_mem_Icc (d : DemandSchedule) :
    0 ≤ d.zeroMidpoint ∧ d.zeroMidpoint ≤ 1 := by
  unfold DemandSchedule.zeroMidpoint
  constructor <;> linarith [d.pMin_mem_Icc.1, d.pMin_mem_Icc.2, d.pMax_mem_Icc.1, d.pMax_mem_Icc.2]

theorem DemandSchedule.eval_zeroMidpoint (d : DemandSchedule) :
    d.eval d.zeroMidpoint = 0 := by
  rw [d.eval_eq_zero_iff d.zeroMidpoint_mem_Icc.1 d.zeroMidpoint_mem_Icc.2]
  unfold DemandSchedule.zeroMidpoint
  constructor <;> linarith [d.pMin_le_pMax]

theorem DemandSchedule.zeroMidpoint_mirror_eq {f g : DemandSchedule}
    (h : ∀ p, 0 ≤ p → p ≤ 1 → g.eval p = -f.eval (1 - p)) :
    g.zeroMidpoint = 1 - f.zeroMidpoint := by
  have hpMin : g.pMin = 1 - f.pMax := by
    apply le_antisymm
    · have h0 : 0 ≤ 1 - f.pMax := by linarith [f.pMax_mem_Icc.2]
      have h1 : 1 - f.pMax ≤ 1 := by linarith [f.pMax_mem_Icc.1]
      rw [← g.eval_le_zero_iff h0 h1, h _ h0 h1, sub_sub_cancel]
      have hf : f.eval f.pMax = 0 :=
        (f.eval_eq_zero_iff f.pMax_mem_Icc.1 f.pMax_mem_Icc.2).mpr ⟨f.pMin_le_pMax, le_rfl⟩
      linarith
    · have h0 : 0 ≤ 1 - g.pMin := by linarith [g.pMin_mem_Icc.2]
      have h1 : 1 - g.pMin ≤ 1 := by linarith [g.pMin_mem_Icc.1]
      have hg : g.eval g.pMin = 0 :=
        (g.eval_eq_zero_iff g.pMin_mem_Icc.1 g.pMin_mem_Icc.2).mpr ⟨le_rfl, g.pMin_le_pMax⟩
      have hf : 0 ≤ f.eval (1 - g.pMin) := by
        have := h g.pMin g.pMin_mem_Icc.1 g.pMin_mem_Icc.2
        linarith
      have hle := (f.eval_nonneg_iff h0 h1).mp hf
      linarith
  have hpMax : g.pMax = 1 - f.pMin := by
    apply le_antisymm
    · have h0 : 0 ≤ 1 - g.pMax := by linarith [g.pMax_mem_Icc.2]
      have h1 : 1 - g.pMax ≤ 1 := by linarith [g.pMax_mem_Icc.1]
      have hg : g.eval g.pMax = 0 :=
        (g.eval_eq_zero_iff g.pMax_mem_Icc.1 g.pMax_mem_Icc.2).mpr ⟨g.pMin_le_pMax, le_rfl⟩
      have hf : f.eval (1 - g.pMax) ≤ 0 := by
        have := h g.pMax g.pMax_mem_Icc.1 g.pMax_mem_Icc.2
        linarith
      have hle := (f.eval_le_zero_iff h0 h1).mp hf
      linarith
    · have h0 : 0 ≤ 1 - f.pMin := by linarith [f.pMin_mem_Icc.2]
      have h1 : 1 - f.pMin ≤ 1 := by linarith [f.pMin_mem_Icc.1]
      rw [← g.eval_nonneg_iff h0 h1, h _ h0 h1, sub_sub_cancel]
      have hf : f.eval f.pMin = 0 :=
        (f.eval_eq_zero_iff f.pMin_mem_Icc.1 f.pMin_mem_Icc.2).mpr ⟨le_rfl, f.pMin_le_pMax⟩
      linarith
  unfold DemandSchedule.zeroMidpoint
  linarith

/-- Canonical exact equilibrium price clearing `d₁(p) = d₂(1 - p)`. -/
def DemandSchedule.eqPrice (d₁ d₂ : DemandSchedule) : ℚ :=
  (d₁.add d₂.negMirror).zeroMidpoint

theorem DemandSchedule.eqPrice_mem_Icc (d₁ d₂ : DemandSchedule) :
    0 ≤ eqPrice d₁ d₂ ∧ eqPrice d₁ d₂ ≤ 1 :=
  (d₁.add d₂.negMirror).zeroMidpoint_mem_Icc

theorem DemandSchedule.eqPrice_spec (d₁ d₂ : DemandSchedule) :
    d₁.eval (eqPrice d₁ d₂) = d₂.eval (1 - eqPrice d₁ d₂) := by
  have h := (d₁.add d₂.negMirror).eval_zeroMidpoint
  rw [DemandSchedule.eval_add, DemandSchedule.eval_negMirror] at h
  unfold eqPrice
  linarith

theorem DemandSchedule.eqPrice_symm (d₁ d₂ : DemandSchedule) :
    eqPrice d₂ d₁ = 1 - eqPrice d₁ d₂ := by
  unfold eqPrice
  apply DemandSchedule.zeroMidpoint_mirror_eq
  intro p _ _
  rw [DemandSchedule.eval_add, DemandSchedule.eval_negMirror,
    DemandSchedule.eval_add, DemandSchedule.eval_negMirror, sub_sub_cancel]
  ring

/-! ### Exact Budget Quantities (`maxSell`, `maxBuyCost`) and Ramp Constructors -/

/-- Exact maximum sell volume `max_{p ∈ [0, 1]} (-d(p)) = -d(1)`. -/
def DemandSchedule.maxSell (d : DemandSchedule) : ℚ := -d.eval 1

theorem DemandSchedule.maxSell_nonneg (d : DemandSchedule) : 0 ≤ d.maxSell := by
  unfold DemandSchedule.maxSell
  linarith [d.eval_one_nonpos]

theorem DemandSchedule.neg_eval_le_maxSell (d : DemandSchedule) {p : ℚ} (hp1 : p ≤ 1) :
    -d.eval p ≤ d.maxSell := by
  unfold DemandSchedule.maxSell
  linarith [d.antitone hp1]

@[simp]
theorem DemandSchedule.maxSell_zero : (0 : DemandSchedule).maxSell = 0 := by
  simp [DemandSchedule.maxSell]

/-- Exact maximum purchase cost `max_{p ∈ [0, 1]} (p * d(p))` (rational). -/
def DemandSchedule.maxBuyCost (d : DemandSchedule) : ℚ := maxBuyCostKnots d.knots

theorem DemandSchedule.mul_eval_le_maxBuyCost (d : DemandSchedule) {p : ℚ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * d.eval p ≤ d.maxBuyCost := by
  have h := (maxBuyCostKnots_spec d.length_ge_two d.x_strictMono d.y_antitone).1
  rw [d.head_x, d.last_x] at h
  exact h p hp0 hp1

theorem DemandSchedule.exists_mul_eval_eq_maxBuyCost (d : DemandSchedule) :
    ∃ p : ℚ, 0 ≤ p ∧ p ≤ 1 ∧ p * d.eval p = d.maxBuyCost := by
  have h := (maxBuyCostKnots_spec d.length_ge_two d.x_strictMono d.y_antitone).2
  rw [d.head_x, d.last_x] at h
  exact h

theorem DemandSchedule.maxBuyCost_nonneg (d : DemandSchedule) : 0 ≤ d.maxBuyCost := by
  have h := d.mul_eval_le_maxBuyCost le_rfl zero_le_one
  simpa using h

theorem DemandSchedule.maxBuyCost_le_of_forall {d : DemandSchedule} {C : ℚ}
    (h : ∀ p : ℚ, 0 ≤ p → p ≤ 1 → p * d.eval p ≤ C) :
    d.maxBuyCost ≤ C := by
  obtain ⟨p, hp0, hp1, heq⟩ := d.exists_mul_eval_eq_maxBuyCost
  rw [← heq]
  exact h p hp0 hp1

@[simp]
theorem DemandSchedule.maxBuyCost_zero : (0 : DemandSchedule).maxBuyCost = 0 := by
  apply le_antisymm
  · exact DemandSchedule.maxBuyCost_le_of_forall fun p _ _ => by simp
  · exact DemandSchedule.maxBuyCost_nonneg 0

/-- Buy-only ramp schedule: buys `amt` for `p ≤ a`, drops linearly on `[a, b]`, `0` for `p ≥ b`. -/
def DemandSchedule.buyRamp (a b : ℚ) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (amt : ℚ) (hamt : 0 ≤ amt) : DemandSchedule where
  knots := [(0, amt), (a, amt), (b, 0), (1, 0)]
  nonempty := List.cons_ne_nil _ _
  head_x := rfl
  last_x := rfl
  x_strictMono := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      false_implies, forall_const, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    exact ⟨⟨ha, lt_trans ha hab, zero_lt_one⟩, ⟨hab, lt_trans hab hb⟩, hb⟩
  y_antitone := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      false_implies, forall_const, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    exact ⟨⟨le_rfl, hamt, hamt⟩, ⟨hamt, hamt⟩, le_rfl⟩
  head_y_nonneg := hamt
  last_y_nonpos := le_rfl

@[simp]
theorem DemandSchedule.knots_buyRamp (a b : ℚ) (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (amt : ℚ) (hamt : 0 ≤ amt) :
    (buyRamp a b ha hab hb amt hamt).knots = [(0, amt), (a, amt), (b, 0), (1, 0)] := by rfl

theorem DemandSchedule.eval_buyRamp_le {a b : ℚ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {amt : ℚ} (hamt : 0 ≤ amt) {p : ℚ} (hp : p ≤ a) :
    (buyRamp a b ha hab hb amt hamt).eval p = amt := by
  unfold DemandSchedule.eval buyRamp evalKnots
  by_cases h0 : p ≤ 0
  · simp [h0]
  · simp [h0, hp]

theorem DemandSchedule.eval_buyRamp_ge {a b : ℚ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {amt : ℚ} (hamt : 0 ≤ amt) {p : ℚ} (hp : b ≤ p) :
    (buyRamp a b ha hab hb amt hamt).eval p = 0 := by
  let d := buyRamp a b ha hab hb amt hamt
  have hb_ev : d.eval b = 0 := @evalKnots_mem _ d.x_strictMono (b, 0) (by simp [d, buyRamp])
  have h1_ev : d.eval 1 = 0 := @evalKnots_mem _ d.x_strictMono (1, 0) (by simp [d, buyRamp])
  by_cases hp1 : p ≤ 1
  · exact le_antisymm (hb_ev ▸ d.antitone hp) (h1_ev ▸ d.antitone hp1)
  · exact evalKnots_ge_last d.nonempty d.x_strictMono (by rw [d.last_x]; linarith)

theorem DemandSchedule.eval_buyRamp_nonneg {a b : ℚ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {amt : ℚ} (hamt : 0 ≤ amt) (p : ℚ) :
    0 ≤ (buyRamp a b ha hab hb amt hamt).eval p := by
  by_cases hp : p ≤ 1
  · have h := (buyRamp a b ha hab hb amt hamt).antitone hp
    have h1 : (buyRamp a b ha hab hb amt hamt).eval 1 = 0 :=
      eval_buyRamp_ge ha hab hb hamt hb.le
    linarith
  · rw [eval_buyRamp_ge ha hab hb hamt (by linarith)]

theorem DemandSchedule.maxSell_buyRamp {a b : ℚ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {amt : ℚ} (hamt : 0 ≤ amt) :
    (buyRamp a b ha hab hb amt hamt).maxSell = 0 := by
  unfold DemandSchedule.maxSell
  rw [eval_buyRamp_ge ha hab hb hamt hb.le, neg_zero]

theorem DemandSchedule.maxBuyCost_buyRamp_le {a b : ℚ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {amt : ℚ} (hamt : 0 ≤ amt) :
    (buyRamp a b ha hab hb amt hamt).maxBuyCost ≤ b * amt := by
  apply maxBuyCost_le_of_forall
  intro p hp0 _
  by_cases hpb : p ≤ b
  · have hev : (buyRamp a b ha hab hb amt hamt).eval p ≤ amt := by
      have h := (buyRamp a b ha hab hb amt hamt).antitone hp0
      have h0 : (buyRamp a b ha hab hb amt hamt).eval 0 = amt :=
        eval_buyRamp_le ha hab hb hamt ha.le
      linarith
    have hnn := eval_buyRamp_nonneg ha hab hb hamt p
    calc p * (buyRamp a b ha hab hb amt hamt).eval p
        ≤ b * (buyRamp a b ha hab hb amt hamt).eval p := mul_le_mul_of_nonneg_right hpb hnn
      _ ≤ b * amt := mul_le_mul_of_nonneg_left hev (by linarith)
  · rw [eval_buyRamp_ge ha hab hb hamt (by linarith), mul_zero]
    exact mul_nonneg (by linarith) hamt

/-- Combined buy-low / sell-high ramp schedule for Theorem 3.2 (`thm:convergence`):
buys `buyAmt` for `p ≤ a₁`, `0` on `[a₂, b₁]`, sells `sellAmt` for `p ≥ b₂`. -/
def DemandSchedule.buySellRamp (a₁ a₂ b₁ b₂ : ℚ)
    (h0 : 0 < a₁) (h1 : a₁ < a₂) (h2 : a₂ < b₁) (h3 : b₁ < b₂) (h4 : b₂ < 1)
    (buyAmt sellAmt : ℚ) (hb : 0 ≤ buyAmt) (hs : 0 ≤ sellAmt) : DemandSchedule where
  knots := [(0, buyAmt), (a₁, buyAmt), (a₂, 0), (b₁, 0), (b₂, -sellAmt), (1, -sellAmt)]
  nonempty := List.cons_ne_nil _ _
  head_x := rfl
  last_x := rfl
  x_strictMono := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      false_implies, forall_const, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    exact ⟨⟨h0, by linarith, by linarith, by linarith, zero_lt_one⟩,
      ⟨h1, by linarith, by linarith, by linarith⟩,
      ⟨h2, by linarith, by linarith⟩, ⟨h3, by linarith⟩, h4⟩
  y_antitone := by
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      false_implies, forall_const, forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
    exact ⟨⟨le_rfl, hb, hb, by linarith, by linarith⟩,
      ⟨hb, hb, by linarith, by linarith⟩,
      ⟨le_rfl, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, le_rfl⟩
  head_y_nonneg := hb
  last_y_nonpos := by simp only [List.getLast_cons_cons, List.getLast_singleton]; linarith

@[simp]
theorem DemandSchedule.knots_buySellRamp (a₁ a₂ b₁ b₂ : ℚ)
    (h0 : 0 < a₁) (h1 : a₁ < a₂) (h2 : a₂ < b₁) (h3 : b₁ < b₂) (h4 : b₂ < 1)
    (buyAmt sellAmt : ℚ) (hb : 0 ≤ buyAmt) (hs : 0 ≤ sellAmt) :
    (buySellRamp a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4 buyAmt sellAmt hb hs).knots =
      [(0, buyAmt), (a₁, buyAmt), (a₂, 0), (b₁, 0), (b₂, -sellAmt), (1, -sellAmt)] := by rfl

theorem DemandSchedule.eval_buySellRamp_le_a1 {a₁ a₂ b₁ b₂ : ℚ}
    (h0 : 0 < a₁) (h1 : a₁ < a₂) (h2 : a₂ < b₁) (h3 : b₁ < b₂) (h4 : b₂ < 1)
    {buyAmt sellAmt : ℚ} (hb : 0 ≤ buyAmt) (hs : 0 ≤ sellAmt) {p : ℚ} (hp : p ≤ a₁) :
    (buySellRamp a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4 buyAmt sellAmt hb hs).eval p = buyAmt := by
  unfold DemandSchedule.eval buySellRamp evalKnots
  by_cases hp0 : p ≤ 0
  · simp [hp0]
  · simp [hp0, hp]

theorem DemandSchedule.eval_buySellRamp_mid {a₁ a₂ b₁ b₂ : ℚ}
    (h0 : 0 < a₁) (h1 : a₁ < a₂) (h2 : a₂ < b₁) (h3 : b₁ < b₂) (h4 : b₂ < 1)
    {buyAmt sellAmt : ℚ} (hb : 0 ≤ buyAmt) (hs : 0 ≤ sellAmt)
    {p : ℚ} (hp1 : a₂ ≤ p) (hp2 : p ≤ b₁) :
    (buySellRamp a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4 buyAmt sellAmt hb hs).eval p = 0 := by
  let d := buySellRamp a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4 buyAmt sellAmt hb hs
  have ha2 : d.eval a₂ = 0 := @evalKnots_mem _ d.x_strictMono (a₂, 0) (by simp [d, buySellRamp])
  have hb1 : d.eval b₁ = 0 := @evalKnots_mem _ d.x_strictMono (b₁, 0) (by simp [d, buySellRamp])
  exact le_antisymm (ha2 ▸ d.antitone hp1) (hb1 ▸ d.antitone hp2)

theorem DemandSchedule.eval_buySellRamp_ge_b2 {a₁ a₂ b₁ b₂ : ℚ}
    (h0 : 0 < a₁) (h1 : a₁ < a₂) (h2 : a₂ < b₁) (h3 : b₁ < b₂) (h4 : b₂ < 1)
    {buyAmt sellAmt : ℚ} (hb : 0 ≤ buyAmt) (hs : 0 ≤ sellAmt) {p : ℚ} (hp : b₂ ≤ p) :
    (buySellRamp a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4 buyAmt sellAmt hb hs).eval p = -sellAmt := by
  let d := buySellRamp a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4 buyAmt sellAmt hb hs
  have hb2 : d.eval b₂ = -sellAmt :=
    @evalKnots_mem _ d.x_strictMono (b₂, -sellAmt) (by simp [d, buySellRamp])
  have h1' : d.eval 1 = -sellAmt :=
    @evalKnots_mem _ d.x_strictMono (1, -sellAmt) (by simp [d, buySellRamp])
  by_cases hp1 : p ≤ 1
  · exact le_antisymm (hb2 ▸ d.antitone hp) (h1' ▸ d.antitone hp1)
  · exact evalKnots_ge_last d.nonempty d.x_strictMono (by rw [d.last_x]; linarith)

theorem DemandSchedule.maxSell_buySellRamp {a₁ a₂ b₁ b₂ : ℚ}
    (h0 : 0 < a₁) (h1 : a₁ < a₂) (h2 : a₂ < b₁) (h3 : b₁ < b₂) (h4 : b₂ < 1)
    {buyAmt sellAmt : ℚ} (hb : 0 ≤ buyAmt) (hs : 0 ≤ sellAmt) :
    (buySellRamp a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4 buyAmt sellAmt hb hs).maxSell = sellAmt := by
  unfold DemandSchedule.maxSell
  rw [eval_buySellRamp_ge_b2 h0 h1 h2 h3 h4 hb hs h4.le, neg_neg]

theorem DemandSchedule.maxBuyCost_buySellRamp_le {a₁ a₂ b₁ b₂ : ℚ}
    (h0 : 0 < a₁) (h1 : a₁ < a₂) (h2 : a₂ < b₁) (h3 : b₁ < b₂) (h4 : b₂ < 1)
    {buyAmt sellAmt : ℚ} (hb : 0 ≤ buyAmt) (hs : 0 ≤ sellAmt) :
    (buySellRamp a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4 buyAmt sellAmt hb hs).maxBuyCost ≤ a₂ * buyAmt := by
  let d := buySellRamp a₁ a₂ b₁ b₂ h0 h1 h2 h3 h4 buyAmt sellAmt hb hs
  apply maxBuyCost_le_of_forall
  intro p hp0 _
  have ha2 : d.eval a₂ = 0 := @evalKnots_mem _ d.x_strictMono (a₂, 0) (by simp [d, buySellRamp])
  by_cases hp : p ≤ a₂
  · have hle : d.eval p ≤ buyAmt := by
      have h := d.antitone hp0
      have h0' : d.eval 0 = buyAmt := eval_buySellRamp_le_a1 h0 h1 h2 h3 h4 hb hs h0.le
      linarith
    have hnn : 0 ≤ d.eval p := by have h := d.antitone hp; linarith
    calc p * d.eval p ≤ a₂ * d.eval p := mul_le_mul_of_nonneg_right hp hnn
      _ ≤ a₂ * buyAmt := mul_le_mul_of_nonneg_left hle (by linarith)
  · have hnp : d.eval p ≤ 0 := by have h := d.antitone (le_of_not_ge hp); linarith
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hp0 hnp) (mul_nonneg (by linarith) hb)

end Papers.arxiv_2402_14021
