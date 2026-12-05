module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Zheng, "Rainbow Combinatorial Lines
   in Hypercubes", arXiv:2410.12192, https://arxiv.org/abs/2410.12192. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12192.GeneralBounds

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Exact 3-Hypercube Values `ah(3, 2) = 5` and `ah(3, 3) = 11`

This module formalizes the exact values `ah(3, 2) = 5` and `ah(3, 3) = 11` of Section 4 of
Michael Zheng's preprint *"Rainbow Combinatorial Lines in Hypercubes"* (`arXiv:2410.12192`),
together with minimal-coloring line-independence and coordinate-sum-modulo-3 lemmas for
`Fin n → Fin 3`.

## Main declarations

- `Papers.arxiv_2410_12192.isRainbowFree_iff_no_two_nonDom_on_line`: a minimal-type coloring of
  `[3]^n` is rainbow-free if and only if no line contains two distinct non-dominant points.
- `Papers.arxiv_2410_12192.line_coord_sum_Fin3` and
  `Papers.arxiv_2410_12192.line_coord_sum_mod_three_inj`: coordinate-sum modulo 3 along
  combinatorial lines in `[3]^n`.
- `Papers.arxiv_2410_12192.rf4Coloring` and `Papers.arxiv_2410_12192.three_two_exact`:
  rainbow-free 4-coloring of `[3]^2` (Figure 1) and `ah(3, 2) = 5`.
- `Papers.arxiv_2410_12192.rf10Pattern1Set`, `Papers.arxiv_2410_12192.rf10Pattern2Set`,
  `Papers.arxiv_2410_12192.rf10Coloring1`, `Papers.arxiv_2410_12192.rf10Coloring2`, and
  `Papers.arxiv_2410_12192.three_three_exact`: the two parity-sum 10-colorings of `[3]^3`
  (Figure 2) and `ah(3, 3) = 11`.

## Source correspondence

Corresponds to `Anti_Hales_Jewett_Hypercubes.tex`
(`arXiv:2410.12192`):
- Section 4 values (`Anti_Hales_Jewett_Hypercubes.tex:130-144`, Figures 1--2):
  `three_two_exact`, `three_three_exact`.

## Formalization Notes

None in this module (`Anti_Hales_Jewett_Hypercubes.tex:130-144`).
-/

public section

namespace Papers.arxiv_2410_12192

open Combinatorics

/-! ### 1. Minimal Coloring and Line-Sum Helpers -/

private lemma fin3_mem_pair_of_ne {a b x₁ x₂ : Fin 3} (hab : a ≠ b) (hx : x₁ ≠ x₂) :
    (a = x₁ ∨ a = x₂) ∨ (b = x₁ ∨ b = x₂) := by
  omega

/-- A coloring on `Fin n → Fin 3` in which every color `c ≠ dom` occurs at most once is
rainbow-free if and only if no combinatorial line contains two distinct non-dominant points. -/
theorem isRainbowFree_iff_no_two_nonDom_on_line {n : ℕ} {κ : Type*}
    {C : (Fin n → Fin 3) → κ} {dom : κ}
    (huniq : ∀ c : κ, c ≠ dom → ∀ v₁ v₂ : Fin n → Fin 3, C v₁ = c → C v₂ = c → v₁ = v₂) :
    IsRainbowFree C ↔
      ∀ l : Line (Fin 3) (Fin n), ∀ x₁ x₂ : Fin 3, x₁ ≠ x₂ →
        C (l x₁) ≠ dom → C (l x₂) = dom := by
  constructor
  · intro hCrf l x₁ x₂ hne hx₁
    by_contra hx₂
    apply hCrf l
    intro a b hab
    by_contra hne_ab
    rcases fin3_mem_pair_of_ne hne_ab hne with (rfl | rfl) | (rfl | rfl)
    · exact hne_ab (l.apply_injective (huniq _ hx₁ _ _ rfl hab.symm))
    · exact hne_ab (l.apply_injective (huniq _ hx₂ _ _ rfl hab.symm))
    · exact hne_ab (l.apply_injective (huniq _ hx₁ _ _ rfl hab)).symm
    · exact hne_ab (l.apply_injective (huniq _ hx₂ _ _ rfl hab)).symm
  · intro h l hl
    have hatMostOne : ∀ x y : Fin 3, C (l x) = dom → C (l y) = dom → x = y :=
      fun x y hx hy ↦ hl (hx.trans hy.symm)
    by_cases h0 : C (l 0) = dom
    · have h1 : C (l 1) ≠ dom := fun h1 ↦ absurd (hatMostOne 0 1 h0 h1) (by decide)
      have h2 : C (l 2) ≠ dom := fun h2 ↦ absurd (hatMostOne 0 2 h0 h2) (by decide)
      exact h2 (h l 1 2 (by decide) h1)
    · by_cases h1 : C (l 1) = dom
      · have h2 : C (l 2) ≠ dom := fun h2 ↦ absurd (hatMostOne 1 2 h1 h2) (by decide)
        exact h2 (h l 0 2 (by decide) h0)
      · exact h1 (h l 0 1 (by decide) h0)

/-- Line-sum evaluation modulo 3 along any combinatorial line in `Fin n → Fin 3`: writing `m`
for the number of wildcard coordinates and `c` for the sum of fixed coordinates, `l x` has
coordinate sum `m * x.1 + c`. -/
theorem line_coord_sum_Fin3 {n : ℕ} (l : Line (Fin 3) (Fin n)) :
    let W := Finset.univ.filter (fun i : Fin n ↦ l.idxFun i = none)
    let c := ∑ i : Fin n, match l.idxFun i with | none => 0 | some a => a.1
    1 ≤ W.card ∧ W.card ≤ n ∧
      ∀ x : Fin 3, (∑ i : Fin n, (l x i).1) = W.card * x.1 + c := by
  dsimp only
  refine ⟨?_, ?_, fun x ↦ ?_⟩
  · obtain ⟨i, hi⟩ := l.proper
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  · calc (Finset.univ.filter (fun i : Fin n ↦ l.idxFun i = none)).card
        ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
      _ = n := Finset.card_fin n
  · have hpt : ∀ i : Fin n, (l x i).1 =
        (if l.idxFun i = none then x.1 else 0) +
          (match l.idxFun i with | none => 0 | some a => a.1) := by
      intro i
      cases h : l.idxFun i with
      | none => simp [Line.coe_apply, h]
      | some a => simp [Line.coe_apply, h]
    have hite : ∀ i : Fin n, (if l.idxFun i = none then x.1 else 0) =
        if i ∈ Finset.univ.filter (fun j : Fin n ↦ l.idxFun j = none) then x.1 else 0 :=
      fun i ↦ by simp
    rw [Finset.sum_congr rfl (fun i _ ↦ hpt i), Finset.sum_add_distrib,
      Finset.sum_congr rfl (fun i _ ↦ hite i), Finset.sum_ite_mem, Finset.univ_inter]
    simp

/-- When the number of wildcard coordinates of a line `l` in `Fin n → Fin 3` is not divisible
by `3`, the coordinate sum modulo `3` is injective along `l`. -/
theorem line_coord_sum_mod_three_inj {n : ℕ} (l : Line (Fin 3) (Fin n))
    (hndvd : (Finset.univ.filter (fun i : Fin n ↦ l.idxFun i = none)).card % 3 ≠ 0) :
    ∀ x₁ x₂ : Fin 3, (∑ i : Fin n, (l x₁ i).1) % 3 = (∑ i : Fin n, (l x₂ i).1) % 3 →
      x₁ = x₂ := by
  intro x₁ x₂ hmod
  obtain ⟨_, _, hsum⟩ := line_coord_sum_Fin3 l
  rw [hsum x₁, hsum x₂] at hmod
  set m : ℕ := (Finset.univ.filter (fun i : Fin n ↦ l.idxFun i = none)).card
  set c : ℕ := ∑ i : Fin n, match l.idxFun i with | none => 0 | some a => a.1
  have hm : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
  have hmod1 : (m * x₁.1 + c) % 3 = ((m % 3) * x₁.1 + c) % 3 := by
    rw [hm, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]; simp [Nat.add_mod]
  have hmod2 : (m * x₂.1 + c) % 3 = ((m % 3) * x₂.1 + c) % 3 := by
    rw [hm, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]; simp [Nat.add_mod]
  rw [hmod1, hmod2] at hmod
  have hrem : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hrem with h1 | h2
  · rw [h1, Nat.one_mul, Nat.one_mul] at hmod
    fin_cases x₁ <;> fin_cases x₂ <;> omega
  · rw [h2] at hmod
    fin_cases x₁ <;> fin_cases x₂ <;> omega

/-! ### 2. Coordinate Constructors and Exact `[3]^2` / `[3]^3` Values -/

/-- Construct a 2-tuple in `Fin 2 → Fin 3`. -/
def vec2 (x₀ x₁ : Fin 3) : Fin 2 → Fin 3 := fun i ↦ if i = 0 then x₀ else x₁

/-- Definitional equality for `vec2`. -/
theorem vec2_def (x₀ x₁ : Fin 3) : vec2 x₀ x₁ = fun i ↦ if i = 0 then x₀ else x₁ := by
  unfold vec2; rfl

@[simp]
theorem vec2_zero (x₀ x₁ : Fin 3) : vec2 x₀ x₁ 0 = x₀ := by
  rw [vec2_def]; simp

@[simp]
theorem vec2_one (x₀ x₁ : Fin 3) : vec2 x₀ x₁ 1 = x₁ := by
  rw [vec2_def]; simp

@[simp]
theorem vec2_eta (v : Fin 2 → Fin 3) : vec2 (v 0) (v 1) = v := by
  ext i; fin_cases i <;> simp

@[simp]
theorem vec2_eq_iff (a b c d : Fin 3) : vec2 a b = vec2 c d ↔ a = c ∧ b = d := by
  constructor
  · intro h; exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Construct a 3-tuple in `Fin 3 → Fin 3`. -/
def vec3 (x₀ x₁ x₂ : Fin 3) : Fin 3 → Fin 3 :=
  fun i ↦ match i with | 0 => x₀ | 1 => x₁ | 2 => x₂

/-- Definitional equality for `vec3`. -/
theorem vec3_def (x₀ x₁ x₂ : Fin 3) :
    vec3 x₀ x₁ x₂ = fun i ↦ match i with | 0 => x₀ | 1 => x₁ | 2 => x₂ := by
  unfold vec3; rfl

@[simp]
theorem vec3_zero (x₀ x₁ x₂ : Fin 3) : vec3 x₀ x₁ x₂ 0 = x₀ := by
  rw [vec3_def]

@[simp]
theorem vec3_one (x₀ x₁ x₂ : Fin 3) : vec3 x₀ x₁ x₂ 1 = x₁ := by
  rw [vec3_def]

@[simp]
theorem vec3_two (x₀ x₁ x₂ : Fin 3) : vec3 x₀ x₁ x₂ 2 = x₂ := by
  rw [vec3_def]

@[simp]
theorem vec3_eta (v : Fin 3 → Fin 3) : vec3 (v 0) (v 1) (v 2) = v := by
  ext i; fin_cases i <;> simp

@[simp]
theorem vec3_eq_iff (a₁ a₂ a₃ b₁ b₂ b₃ : Fin 3) :
    vec3 a₁ a₂ a₃ = vec3 b₁ b₂ b₃ ↔ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1,
      by simpa using congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

theorem insertNth_zero_vec2 (x₀ x₁ x₂ : Fin 3) :
    Fin.insertNth (α := fun _ ↦ Fin 3) 0 x₀ (vec2 x₁ x₂) = vec3 x₀ x₁ x₂ := by
  funext i
  fin_cases i <;> rfl

/-- Explicit rainbow-free 4-coloring of `[3]^2` with singleton points `{(0,0), (1,2), (2,1)}` and
dominant color `3`. -/
def rf4Coloring (v : Fin 2 → Fin 3) : Fin 4 :=
  if ((v 0).1 + (v 1).1) % 3 = 0 then ⟨(v 0).1, by omega⟩ else 3

/-- Definitional equality for `rf4Coloring`. -/
theorem rf4Coloring_def (v : Fin 2 → Fin 3) :
    rf4Coloring v = if ((v 0).1 + (v 1).1) % 3 = 0 then ⟨(v 0).1, by omega⟩ else 3 := by
  unfold rf4Coloring; rfl

theorem rf4Coloring_surjective : Function.Surjective rf4Coloring := by
  intro y
  fin_cases y
  · exact ⟨vec2 0 0, by simp [rf4Coloring_def]⟩
  · exact ⟨vec2 1 2, by simp [rf4Coloring_def]⟩
  · exact ⟨vec2 2 1, by simp [rf4Coloring_def]⟩
  · exact ⟨vec2 0 1, by simp [rf4Coloring_def]⟩

theorem rf4Coloring_isRainbowFree : IsRainbowFree rf4Coloring := by
  have huniq : ∀ c : Fin 4, c ≠ 3 → ∀ v₁ v₂ : Fin 2 → Fin 3,
      rf4Coloring v₁ = c → rf4Coloring v₂ = c → v₁ = v₂ := by
    intro c hc v₁ v₂ h1 h2
    rw [rf4Coloring_def] at h1 h2
    split_ifs at h1 h2 with hm1 hm2
    · have h0 : (v₁ 0).1 = (v₂ 0).1 := by simpa using congrArg Fin.val (h1.trans h2.symm)
      have := (v₁ 1).2; have := (v₂ 1).2
      have h1' : (v₁ 1).1 = (v₂ 1).1 := by omega
      ext i
      fin_cases i
      · exact h0
      · exact h1'
    · exact absurd h2.symm hc
    · exact absurd h1.symm hc
    · exact absurd h1.symm hc
  rw [isRainbowFree_iff_no_two_nonDom_on_line huniq]
  intro l x₁ x₂ hne hx₁
  by_contra hx₂
  have hs₁ : ((l x₁ 0).1 + (l x₁ 1).1) % 3 = 0 := by
    by_contra h
    exact hx₁ (by rw [rf4Coloring_def]; split_ifs; rfl)
  have hs₂ : ((l x₂ 0).1 + (l x₂ 1).1) % 3 = 0 := by
    by_contra h
    exact hx₂ (by rw [rf4Coloring_def]; split_ifs; rfl)
  obtain ⟨h1, h2, _⟩ := line_coord_sum_Fin3 l
  have hndvd : (Finset.univ.filter (fun i : Fin 2 ↦ l.idxFun i = none)).card % 3 ≠ 0 := by omega
  have hsum1 : ∑ i : Fin 2, (l x₁ i).1 = (l x₁ 0).1 + (l x₁ 1).1 := Fin.sum_univ_two _
  have hsum2 : ∑ i : Fin 2, (l x₂ i).1 = (l x₂ 0).1 + (l x₂ 1).1 := Fin.sum_univ_two _
  exact hne (line_coord_sum_mod_three_inj l hndvd x₁ x₂ (by rw [hsum1, hsum2, hs₁, hs₂]))

theorem not_isAntiHalesJewett_three_two_four : ¬ IsAntiHalesJewett 3 2 4 :=
  not_isAntiHalesJewett_iff.mpr ⟨rf4Coloring, rf4Coloring_surjective, rf4Coloring_isRainbowFree⟩

/-- Exact value `ah(3, 2) = 5` (Section 4). -/
theorem three_two_exact : antiHalesJewett 3 2 = 5 :=
  antiHalesJewett_eq_of_le_of_not_isAntiHalesJewett (by omega)
    (three_hypercube_bounds (n := 2) (by omega)).2 not_isAntiHalesJewett_three_two_four

/-- Non-dominant singleton set of Pattern 1 on `[3]^3`: points with coordinate sum `≡ 2 (mod 3)`.
-/
def rf10Pattern1Set : Finset (Fin 3 → Fin 3) :=
  Finset.univ.filter (fun v ↦ ((v 0).1 + (v 1).1 + (v 2).1) % 3 = 2)

/-- Non-dominant singleton set of Pattern 2 on `[3]^3`: points with coordinate sum `≡ 1 (mod 3)`.
-/
def rf10Pattern2Set : Finset (Fin 3 → Fin 3) :=
  Finset.univ.filter (fun v ↦ ((v 0).1 + (v 1).1 + (v 2).1) % 3 = 1)

theorem rf10Pattern1Set_def :
    rf10Pattern1Set = Finset.univ.filter (fun v ↦ ((v 0).1 + (v 1).1 + (v 2).1) % 3 = 2) := by
  unfold rf10Pattern1Set; rfl

theorem rf10Pattern2Set_def :
    rf10Pattern2Set = Finset.univ.filter (fun v ↦ ((v 0).1 + (v 1).1 + (v 2).1) % 3 = 1) := by
  unfold rf10Pattern2Set; rfl

@[simp]
theorem mem_rf10Pattern1Set {v : Fin 3 → Fin 3} :
    v ∈ rf10Pattern1Set ↔ ((v 0).1 + (v 1).1 + (v 2).1) % 3 = 2 := by
  rw [rf10Pattern1Set_def, Finset.mem_filter]; simp

@[simp]
theorem mem_rf10Pattern2Set {v : Fin 3 → Fin 3} :
    v ∈ rf10Pattern2Set ↔ ((v 0).1 + (v 1).1 + (v 2).1) % 3 = 1 := by
  rw [rf10Pattern2Set_def, Finset.mem_filter]; simp

theorem rf10Pattern1Set_ne_rf10Pattern2Set : rf10Pattern1Set ≠ rf10Pattern2Set := by
  intro h
  have hmem : vec3 0 0 2 ∈ rf10Pattern1Set := by simp
  rw [h, mem_rf10Pattern2Set] at hmem
  simp at hmem

/-- Explicit Pattern 1 rainbow-free 10-coloring of `[3]^3`. -/
def rf10Coloring1 (v : Fin 3 → Fin 3) : Fin 10 :=
  if ((v 0).1 + (v 1).1 + (v 2).1) % 3 = 2 then ⟨(v 0).1 * 3 + (v 1).1, by omega⟩ else 9

/-- Explicit Pattern 2 rainbow-free 10-coloring of `[3]^3`. -/
def rf10Coloring2 (v : Fin 3 → Fin 3) : Fin 10 :=
  if ((v 0).1 + (v 1).1 + (v 2).1) % 3 = 1 then ⟨(v 0).1 * 3 + (v 1).1, by omega⟩ else 9

theorem rf10Coloring1_def (v : Fin 3 → Fin 3) :
    rf10Coloring1 v =
      if ((v 0).1 + (v 1).1 + (v 2).1) % 3 = 2 then
        ⟨(v 0).1 * 3 + (v 1).1, by omega⟩
      else 9 := by
  unfold rf10Coloring1; rfl

theorem rf10Coloring2_def (v : Fin 3 → Fin 3) :
    rf10Coloring2 v =
      if ((v 0).1 + (v 1).1 + (v 2).1) % 3 = 1 then
        ⟨(v 0).1 * 3 + (v 1).1, by omega⟩
      else 9 := by
  unfold rf10Coloring2; rfl

private lemma isRainbowFree_threeCube_mod3 {r : ℕ} (hr1 : r = 1 ∨ r = 2)
    {κ : Type*} {C : (Fin 3 → Fin 3) → κ} {dom : κ}
    (hsupp : ∀ v : Fin 3 → Fin 3, C v ≠ dom → ((v 0).1 + (v 1).1 + (v 2).1) % 3 = r)
    (huniq : ∀ c : κ, c ≠ dom → ∀ v₁ v₂ : Fin 3 → Fin 3, C v₁ = c → C v₂ = c → v₁ = v₂) :
    IsRainbowFree C := by
  rw [isRainbowFree_iff_no_two_nonDom_on_line huniq]
  intro l x₁ x₂ hne hx₁
  by_contra hx₂
  have hs₁ := hsupp (l x₁) hx₁
  have hs₂ := hsupp (l x₂) hx₂
  obtain ⟨h1, h2, _⟩ := line_coord_sum_Fin3 l
  set W := Finset.univ.filter (fun i : Fin 3 ↦ l.idxFun i = none)
  by_cases hW3 : W.card = 3
  · have hWuniv : W = Finset.univ := Finset.eq_univ_of_card W (by simp [hW3])
    have hall : ∀ i : Fin 3, l.idxFun i = none := fun i ↦ by
      have hi : i ∈ W := by rw [hWuniv]; exact Finset.mem_univ i
      exact (Finset.mem_filter.mp hi).2
    have hsum0 : (l x₁ 0).1 + (l x₁ 1).1 + (l x₁ 2).1 = 3 * x₁.1 := by
      rw [l.apply_none x₁ 0 (hall 0), l.apply_none x₁ 1 (hall 1), l.apply_none x₁ 2 (hall 2)]
      omega
    omega
  · have hndvd : W.card % 3 ≠ 0 := by omega
    have hs3_1 : ∑ i : Fin 3, (l x₁ i).1 = (l x₁ 0).1 + (l x₁ 1).1 + (l x₁ 2).1 := by
      rw [Fin.sum_univ_three, add_assoc]
    have hs3_2 : ∑ i : Fin 3, (l x₂ i).1 = (l x₂ 0).1 + (l x₂ 1).1 + (l x₂ 2).1 := by
      rw [Fin.sum_univ_three, add_assoc]
    exact hne (line_coord_sum_mod_three_inj l hndvd x₁ x₂ (by rw [hs3_1, hs3_2, hs₁, hs₂]))

private lemma rf10_surj_aux (r : ℕ) (hr : r < 3) (y : Fin 10) :
    ∃ v : Fin 3 → Fin 3,
      (if ((v 0).1 + (v 1).1 + (v 2).1) % 3 = r then
        (⟨(v 0).1 * 3 + (v 1).1, by omega⟩ : Fin 10)
      else 9) = y := by
  by_cases hy : y.1 < 9
  · let a : Fin 3 := ⟨y.1 / 3, by omega⟩
    let b : Fin 3 := ⟨y.1 % 3, by omega⟩
    let c : Fin 3 := ⟨(r + 6 - a.1 - b.1) % 3, Nat.mod_lt _ (by omega)⟩
    refine ⟨vec3 a b c, ?_⟩
    have hmod : (a.1 + b.1 + c.1) % 3 = r := by dsimp [a, b, c]; omega
    simp only [vec3_zero, vec3_one, vec3_two, hmod, ↓reduceIte]
    exact Fin.ext (by dsimp [a, b]; omega)
  · have hy9 : y = 9 := Fin.ext (by omega)
    subst hy9
    let c₀ : Fin 3 := ⟨(r + 1) % 3, Nat.mod_lt _ (by omega)⟩
    refine ⟨vec3 0 0 c₀, ?_⟩
    have hmod : c₀.1 % 3 ≠ r := by dsimp [c₀]; omega
    simp [hmod]

theorem rf10Coloring1_surjective : Function.Surjective rf10Coloring1 := by
  intro y
  obtain ⟨v, hv⟩ := rf10_surj_aux 2 (by omega) y
  exact ⟨v, by simpa [rf10Coloring1_def] using hv⟩

theorem rf10Coloring2_surjective : Function.Surjective rf10Coloring2 := by
  intro y
  obtain ⟨v, hv⟩ := rf10_surj_aux 1 (by omega) y
  exact ⟨v, by simpa [rf10Coloring2_def] using hv⟩

private lemma rf10_uniq_aux {r : ℕ} {C : (Fin 3 → Fin 3) → Fin 10}
    (hdef : ∀ v, C v =
      if ((v 0).1 + (v 1).1 + (v 2).1) % 3 = r then ⟨(v 0).1 * 3 + (v 1).1, by omega⟩ else 9) :
    ∀ c : Fin 10, c ≠ 9 → ∀ v₁ v₂ : Fin 3 → Fin 3, C v₁ = c → C v₂ = c → v₁ = v₂ := by
  intro c hc v₁ v₂ h1 h2
  rw [hdef] at h1 h2
  split_ifs at h1 h2 with m1 m2
  · have hv : (v₁ 0).1 * 3 + (v₁ 1).1 = (v₂ 0).1 * 3 + (v₂ 1).1 := by
      simpa using congrArg Fin.val (h1.trans h2.symm)
    have := (v₁ 0).2; have := (v₁ 1).2; have := (v₁ 2).2
    have := (v₂ 0).2; have := (v₂ 1).2; have := (v₂ 2).2
    have h0 : (v₁ 0).1 = (v₂ 0).1 := by omega
    have h1' : (v₁ 1).1 = (v₂ 1).1 := by omega
    have h2' : (v₁ 2).1 = (v₂ 2).1 := by omega
    ext i
    fin_cases i
    · exact h0
    · exact h1'
    · exact h2'
  · exact absurd h2.symm hc
  · exact absurd h1.symm hc
  · exact absurd h1.symm hc

theorem rf10Coloring1_isRainbowFree : IsRainbowFree rf10Coloring1 := by
  refine isRainbowFree_threeCube_mod3 (Or.inr rfl) (fun v hv ↦ ?_)
    (rf10_uniq_aux rf10Coloring1_def)
  rw [rf10Coloring1_def] at hv
  by_contra h
  simp [h] at hv

theorem rf10Coloring2_isRainbowFree : IsRainbowFree rf10Coloring2 := by
  refine isRainbowFree_threeCube_mod3 (Or.inl rfl) (fun v hv ↦ ?_)
    (rf10_uniq_aux rf10Coloring2_def)
  rw [rf10Coloring2_def] at hv
  by_contra h
  simp [h] at hv

theorem not_isAntiHalesJewett_three_three_ten : ¬ IsAntiHalesJewett 3 3 10 :=
  not_isAntiHalesJewett_iff.mpr
    ⟨rf10Coloring1, rf10Coloring1_surjective, rf10Coloring1_isRainbowFree⟩

/-- Exact value `ah(3, 3) = 11` (Section 4). -/
theorem three_three_exact : antiHalesJewett 3 3 = 11 :=
  antiHalesJewett_eq_of_le_of_not_isAntiHalesJewett (by omega)
    (three_hypercube_bounds (n := 3) (by omega)).2 not_isAntiHalesJewett_three_three_ten

end Papers.arxiv_2410_12192
