module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Mu, Volkmar Welker, "Total positivity
   and two inequalities by Athanasiadis and Tzanaki", arXiv:2404.03500 (arXiv:2404.03500v1),
   https://arxiv.org/abs/2404.03500. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.RefinedEulerian

import Mathlib.Tactic.FinCases

/-!
# Bóna–Ehrenborg Labeled Paths and Bijection for Refined Eulerian Numbers

Formalization under standard Lean axioms of the Bóna–Ehrenborg labeled northeast path bijection
(`main.tex` lines 473–553) from Section 3 of Lili Mu and Volkmar Welker, *Total positivity and two
inequalities by Athanasiadis and Tzanaki* (`arXiv:2404.03500v1`).

## Main declarations

* `Papers.«arxiv-2404.03500».StepDir`, `Papers.«arxiv-2404.03500».LabeledPath`
* `Papers.«arxiv-2404.03500».prefixStandardization`, `Papers.«arxiv-2404.03500».bonaEhrenborgFun`
* `Papers.«arxiv-2404.03500».bonaEhrenborgEquiv`,
  `Papers.«arxiv-2404.03500».bonaEhrenborgEquiv_perm243165`
* `Papers.«arxiv-2404.03500».descentCount_eq_northCount`,
  `Papers.«arxiv-2404.03500».last_val_add_iff_end_label`,
  `Papers.«arxiv-2404.03500».last_val_eq_sub_iff_end_label`
* `Papers.«arxiv-2404.03500».labeledPathSet`,
  `Papers.«arxiv-2404.03500».map_bonaEhrenborgEquiv_refinedEulerianSet`,
  `Papers.«arxiv-2404.03500».bonaEhrenborgSubEquiv`,
  `Papers.«arxiv-2404.03500».card_labeledPathSet`

## Source correspondence

* `main.tex` lines 473–533, Definition of `P(d)` (`(L1)`–`(L3)`), Figure 1 (`\label{squ11}`), and
  Theorem 3.2 (`Ψ : S_d → P(d)`): `StepDir`, `LabeledPath`, `prefixStandardization`,
  `bonaEhrenborgEquiv`, `bonaEhrenborgEquiv_perm243165`.
* `main.tex` lines 535–553, Equations (4) (`\label{des}`) and (5) (`\label{last}`), `P(d, i, j)`,
  and Corollary 3.3: `descentCount_eq_northCount`, `descentCount_eq_iff_northCount_eq`,
  `last_val_add_iff_end_label`, `last_val_eq_sub_iff_end_label`, `labeledPathSet`,
  `map_bonaEhrenborgEquiv_refinedEulerianSet`, `bonaEhrenborgSubEquiv`, `card_labeledPathSet`.

-/

@[expose] public section

namespace Papers.arxiv_2404_03500

/-! ### 3. Bóna–Ehrenborg labeled paths `P(d)` and bijection `Ψ : S_d ≃ P(d)` -/


section BonaEhrenborgPaths

/-- Step direction on the integer lattice: `east` (`E`, `(1, 0)`) or `north` (`N`, `(0, 1)`). -/
inductive StepDir : Type
  | east
  | north
  deriving DecidableEq, Repr

/-- Finite type instance for `StepDir`. -/
instance StepDir.instFintype : Fintype StepDir where
  elems := {StepDir.east, StepDir.north}
  complete x := by cases x <;> simp

/-- A **Bóna–Ehrenborg labeled northeast path** of length `d` in `P(d)` (`main.tex` lines
474–482): a `d`-tuple of steps `(a_r, u_r) ∈ {E, N} × {1, 2, ...}` (`0 ≤ r < d`, corresponding to
`1`-based `1 ≤ i ≤ d` via `i = r + 1`) satisfying `(L1)` `a_0 = E` and `u_0 = 1`, `(L2)`
`a_r = a_{r+1} → u_{r+1} ≤ u_r`, and `(L3)` `a_r ≠ a_{r+1} → u_r + u_{r+1} ≤ r + 2`. -/
@[ext]
structure LabeledPath (d : ℕ) : Type where
  /-- Step direction `a_r ∈ {E, N}` at `0`-based index `r`. -/
  dir : Fin d → StepDir
  /-- Positive integer step label `u_r ≥ 1` at `0`-based index `r`. -/
  label : Fin d → ℕ
  /-- Positivity of every step label (`u_r ≥ 1`). -/
  pos_label : ∀ r : Fin d, 1 ≤ label r
  /-- Initial step condition `(L1)`: `a_0 = E` and `u_0 = 1` when `0 < d`. -/
  l1 : ∀ h : 0 < d, dir ⟨0, h⟩ = StepDir.east ∧ label ⟨0, h⟩ = 1
  /-- Consecutive equal-direction weakly decreasing label condition `(L2)`. -/
  l2 : ∀ r : Fin d, ∀ h : r.val + 1 < d,
    dir r = dir ⟨r.val + 1, h⟩ → label ⟨r.val + 1, h⟩ ≤ label r
  /-- Turn-step label sum bound `(L3)`. -/
  l3 : ∀ r : Fin d, ∀ h : r.val + 1 < d,
    dir r ≠ dir ⟨r.val + 1, h⟩ → label r + label ⟨r.val + 1, h⟩ ≤ r.val + 2

namespace LabeledPath

/-- Every label `u_r` in a Bóna–Ehrenborg labeled path satisfies `label r ≤ r.val + 1`. -/
theorem label_le_succ {d : ℕ} (P : LabeledPath d) (r : Fin d) : P.label r ≤ r.val + 1 := by
  rcases r with ⟨k, hk⟩
  induction k with
  | zero =>
    have h0 := (P.l1 hk).2
    simpa using h0.le
  | succ m ih =>
    have hprev := ih (Nat.lt_of_succ_lt hk)
    change P.label ⟨m, Nat.lt_of_succ_lt hk⟩ ≤ m + 1 at hprev
    change P.label ⟨m + 1, hk⟩ ≤ m + 1 + 1
    by_cases hdir : P.dir ⟨m, Nat.lt_of_succ_lt hk⟩ = P.dir ⟨m + 1, hk⟩
    · have hl2 := P.l2 ⟨m, Nat.lt_of_succ_lt hk⟩ hk hdir
      have hidx : (⟨(⟨m, Nat.lt_of_succ_lt hk⟩ : Fin d).val + 1, hk⟩ : Fin d) = ⟨m + 1, hk⟩ := rfl
      rw [hidx] at hl2
      omega
    · have hl3 := P.l3 ⟨m, Nat.lt_of_succ_lt hk⟩ hk hdir
      have hpos := P.pos_label ⟨m, Nat.lt_of_succ_lt hk⟩
      have hidx : (⟨(⟨m, Nat.lt_of_succ_lt hk⟩ : Fin d).val + 1, hk⟩ : Fin d) = ⟨m + 1, hk⟩ := rfl
      rw [hidx] at hl3
      change P.label ⟨m, Nat.lt_of_succ_lt hk⟩ + P.label ⟨m + 1, hk⟩ ≤ m + 2 at hl3
      omega

/-- Every label `u_r` in a Bóna–Ehrenborg labeled path satisfies `label r ≤ d`. -/
theorem label_le_dim {d : ℕ} (P : LabeledPath d) (r : Fin d) : P.label r ≤ d :=
  le_trans (P.label_le_succ r) r.isLt

/-- Number of north (`N`) steps in a labeled path `P : LabeledPath d`. -/
def northCount {d : ℕ} (P : LabeledPath d) : ℕ :=
  (Finset.univ.filter fun r : Fin d ↦ P.dir r = StepDir.north).card

/-- Definitional expansion of `LabeledPath.northCount`. -/
theorem northCount_def {d : ℕ} (P : LabeledPath d) :
    P.northCount = (Finset.univ.filter fun r : Fin d ↦ P.dir r = StepDir.north).card := rfl

/-- Decidable equality for `LabeledPath d`. -/
instance instDecidableEq (d : ℕ) : DecidableEq (LabeledPath d) := fun P Q ↦
  if h : P.dir = Q.dir ∧ P.label = Q.label then
    isTrue (LabeledPath.ext h.1 h.2)
  else
    isFalse fun hpq ↦ h ⟨congrArg LabeledPath.dir hpq, congrArg LabeledPath.label hpq⟩

/-- Finite type instance for `LabeledPath d`. -/
instance instFintype (d : ℕ) : Fintype (LabeledPath d) :=
  let S := { f : Fin d → StepDir × Fin (d + 1) //
    (∀ r : Fin d, 1 ≤ (f r).2.val) ∧
    (∀ h : 0 < d, f ⟨0, h⟩ = (StepDir.east, ⟨1, Nat.succ_lt_succ h⟩)) ∧
    (∀ r : Fin d, ∀ h : r.val + 1 < d,
      (f r).1 = (f ⟨r.val + 1, h⟩).1 → (f ⟨r.val + 1, h⟩).2.val ≤ (f r).2.val) ∧
    (∀ r : Fin d, ∀ h : r.val + 1 < d,
      (f r).1 ≠ (f ⟨r.val + 1, h⟩).1 → (f r).2.val + (f ⟨r.val + 1, h⟩).2.val ≤ r.val + 2) }
  Fintype.ofEquiv S
    { toFun := fun x ↦
        { dir := fun r ↦ (x.1 r).1
          label := fun r ↦ (x.1 r).2.val
          pos_label := x.2.1
          l1 := fun h ↦
            ⟨congrArg Prod.fst (x.2.2.1 h), congrArg Fin.val (congrArg Prod.snd (x.2.2.1 h))⟩
          l2 := x.2.2.2.1
          l3 := x.2.2.2.2 }
      invFun := fun P ↦
        ⟨fun r ↦ (P.dir r, ⟨P.label r, Nat.lt_succ_of_le (P.label_le_dim r)⟩),
          fun r ↦ P.pos_label r,
          fun h ↦ Prod.ext (P.l1 h).1 (Fin.ext (P.l1 h).2),
          fun r h hdir ↦ P.l2 r h hdir,
          fun r h hdir ↦ P.l3 r h hdir⟩
      left_inv := fun ⟨_, _, _, _, _⟩ ↦ Subtype.ext (funext fun _ ↦ Prod.ext rfl (Fin.ext rfl))
      right_inv := fun _ ↦ LabeledPath.ext rfl rfl }

end LabeledPath

/-- 1-based standardization rank `τ_{r + 1} ∈ {1, ..., r + 1}` of `σ r` among the prefix values
`{σ 0, ..., σ r}` (`main.tex` lines 494–496). -/
def prefixStandardization {d : ℕ} (σ : Equiv.Perm (Fin d)) (r : Fin d) : ℕ :=
  1 + (Finset.univ.filter fun ℓ : Fin d ↦ ℓ.val < r.val ∧ σ ℓ < σ r).card

/-- Definitional equation for `prefixStandardization`. -/
theorem prefixStandardization_def {d : ℕ} (σ : Equiv.Perm (Fin d)) (r : Fin d) :
    prefixStandardization σ r =
      1 + (Finset.univ.filter fun ℓ : Fin d ↦ ℓ.val < r.val ∧ σ ℓ < σ r).card := rfl

/-- At `r = 0`, `prefixStandardization σ 0 = 1`. -/
@[simp, grind =]
theorem prefixStandardization_zero {d : ℕ} (σ : Equiv.Perm (Fin d)) (h : 0 < d) :
    prefixStandardization σ ⟨0, h⟩ = 1 := by
  simp [prefixStandardization_def]

/-- Lower bound `1 ≤ prefixStandardization σ r`. -/
theorem one_le_prefixStandardization {d : ℕ} (σ : Equiv.Perm (Fin d)) (r : Fin d) :
    1 ≤ prefixStandardization σ r :=
  Nat.le_add_right 1 _

/-- Upper bound `prefixStandardization σ r ≤ r.val + 1`. -/
theorem prefixStandardization_le {d : ℕ} (σ : Equiv.Perm (Fin d)) (r : Fin d) :
    prefixStandardization σ r ≤ r.val + 1 := by
  have hsub : (Finset.univ.filter fun ℓ : Fin d ↦ ℓ.val < r.val ∧ σ ℓ < σ r) ⊆ Finset.Iio r := by
    intro ℓ hℓ
    rw [Finset.mem_filter] at hℓ
    exact Finset.mem_Iio.mpr hℓ.2.1
  have hcard : (Finset.univ.filter fun ℓ : Fin d ↦ ℓ.val < r.val ∧ σ ℓ < σ r).card ≤ r.val := by
    calc
      (Finset.univ.filter fun ℓ : Fin d ↦ ℓ.val < r.val ∧ σ ℓ < σ r).card
          ≤ (Finset.Iio r).card := Finset.card_le_card hsub
      _ = r.val := Fin.card_Iio r
  rw [prefixStandardization_def]
  omega

/-- At the last index `r = ⟨d - 1, _⟩`, `prefixStandardization σ r` equals `(σ r).val + 1`. -/
theorem prefixStandardization_last {d : ℕ} (hd : 0 < d) (σ : Equiv.Perm (Fin d)) :
    prefixStandardization σ ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ =
      (σ ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩).val + 1 := by
  let r : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  have hflt : (Finset.univ.filter fun ℓ : Fin d ↦ ℓ.val < r.val ∧ σ ℓ < σ r) =
      (Finset.Iio (σ r)).map σ.symm.toEmbedding := by
    ext ℓ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Finset.mem_Iio,
      Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨_, hlt⟩
      exact ⟨σ ℓ, hlt, σ.symm_apply_apply ℓ⟩
    · rintro ⟨y, hy, rfl⟩
      refine ⟨?_, ?_⟩
      · have hne : σ.symm y ≠ r := fun h ↦ by
          have := congrArg σ h
          rw [σ.apply_symm_apply] at this
          exact ne_of_lt hy this
        have hlt_d : (σ.symm y).val < d := (σ.symm y).isLt
        have hne_val : (σ.symm y).val ≠ d - 1 := fun h ↦ hne (Fin.ext h)
        change (σ.symm y).val < d - 1
        omega
      · simpa using hy
  rw [prefixStandardization_def, hflt, Finset.card_map, Fin.card_Iio]
  change 1 + (σ r).val = (σ r).val + 1
  omega

/-- Strict prefix monotonicity of `prefixStandardization` comparing consecutive steps
`r` and `r + 1`. -/
private lemma prefixStandardization_consecutive {d : ℕ} (σ : Equiv.Perm (Fin d))
    (r : Fin d) (hr : r.val + 1 < d) :
    let r' : Fin d := ⟨r.val + 1, hr⟩
    (σ r' < σ r → prefixStandardization σ r' ≤ prefixStandardization σ r) ∧
    (σ r < σ r' → prefixStandardization σ r < prefixStandardization σ r') := by
  intro r'
  let S : Finset (Fin d) := Finset.univ.filter fun ℓ : Fin d ↦ ℓ.val < r.val ∧ σ ℓ < σ r
  let S' : Finset (Fin d) := Finset.univ.filter fun ℓ : Fin d ↦ ℓ.val < r'.val ∧ σ ℓ < σ r'
  constructor
  · intro hdesc
    have hsub : S' ⊆ S := by
      intro ℓ hℓ
      rw [Finset.mem_filter] at hℓ ⊢
      have hℓ1 : ℓ.val < r.val + 1 := hℓ.2.1
      have hℓ2 : σ ℓ < σ r' := hℓ.2.2
      have hℓ_le : ℓ.val ≤ r.val := Nat.lt_succ_iff.mp hℓ1
      have hne : ℓ ≠ r := fun h ↦ not_lt_of_gt hdesc (h ▸ hℓ2)
      exact ⟨Finset.mem_univ _, lt_of_le_of_ne hℓ_le fun hv ↦ hne (Fin.ext hv),
        lt_trans hℓ2 hdesc⟩
    have hcard := Finset.card_le_card hsub
    change 1 + S'.card ≤ 1 + S.card
    omega
  · intro hasc
    have hsub : S ⊆ S' := by
      intro ℓ hℓ
      rw [Finset.mem_filter] at hℓ ⊢
      exact ⟨Finset.mem_univ _, Nat.lt_succ_of_lt hℓ.2.1, lt_trans hℓ.2.2 hasc⟩
    have hmem : r ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_self r.val, hasc⟩
    have hnot : r ∉ S := fun h ↦ lt_irrefl r.val (Finset.mem_filter.mp h).2.1
    have hcard := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hnot (h ▸ hmem)⟩)
    change 1 + S.card < 1 + S'.card
    omega

/-- Forward map `Ψ : Equiv.Perm (Fin d) → LabeledPath d` from Bóna–Ehrenborg (`main.tex` lines
487–502). -/
def bonaEhrenborgFun {d : ℕ} (σ : Equiv.Perm (Fin d)) : LabeledPath d where
  dir r :=
    if h : r.val = 0 then StepDir.east
    else if σ r < σ ⟨r.val - 1, by omega⟩ then StepDir.north else StepDir.east
  label r :=
    if h : r.val = 0 then 1
    else if σ r < σ ⟨r.val - 1, by omega⟩ then prefixStandardization σ r
    else r.val + 2 - prefixStandardization σ r
  pos_label r := by
    split_ifs
    · exact le_rfl
    · exact one_le_prefixStandardization σ r
    · have hle := prefixStandardization_le σ r
      omega
  l1 h := by simp
  l2 r hr hdir := by
    have hr1 : r.val + 1 ≠ 0 := Nat.succ_ne_zero r.val
    have heq_prev : (⟨r.val + 1 - 1, by omega⟩ : Fin d) = r := Fin.ext (Nat.add_sub_cancel r.val 1)
    have hcons := prefixStandardization_consecutive σ r hr
    have hdir_r' : (if h : (⟨r.val + 1, hr⟩ : Fin d).val = 0 then StepDir.east
        else if σ ⟨r.val + 1, hr⟩ < σ ⟨(⟨r.val + 1, hr⟩ : Fin d).val - 1, by omega⟩ then
          StepDir.north else StepDir.east) =
        if σ ⟨r.val + 1, hr⟩ < σ r then StepDir.north else StepDir.east := by
      rw [dite_eq_right hr1]
      dsimp only
      rw [heq_prev]
    have hlbl_r' : (if h : (⟨r.val + 1, hr⟩ : Fin d).val = 0 then 1
        else if σ ⟨r.val + 1, hr⟩ < σ ⟨(⟨r.val + 1, hr⟩ : Fin d).val - 1, by omega⟩ then
          prefixStandardization σ ⟨r.val + 1, hr⟩
        else (⟨r.val + 1, hr⟩ : Fin d).val + 2 - prefixStandardization σ ⟨r.val + 1, hr⟩) =
        if σ ⟨r.val + 1, hr⟩ < σ r then prefixStandardization σ ⟨r.val + 1, hr⟩
        else r.val + 3 - prefixStandardization σ ⟨r.val + 1, hr⟩ := by
      rw [dite_eq_right hr1]
      dsimp only
      rw [heq_prev]
    change (if h : r.val = 0 then StepDir.east
        else if σ r < σ ⟨r.val - 1, by omega⟩ then StepDir.north else StepDir.east) =
        (if h : (⟨r.val + 1, hr⟩ : Fin d).val = 0 then StepDir.east
        else if σ ⟨r.val + 1, hr⟩ < σ ⟨(⟨r.val + 1, hr⟩ : Fin d).val - 1, by omega⟩ then
          StepDir.north else StepDir.east) at hdir
    change (if h : (⟨r.val + 1, hr⟩ : Fin d).val = 0 then 1
        else if σ ⟨r.val + 1, hr⟩ < σ ⟨(⟨r.val + 1, hr⟩ : Fin d).val - 1, by omega⟩ then
          prefixStandardization σ ⟨r.val + 1, hr⟩
        else (⟨r.val + 1, hr⟩ : Fin d).val + 2 - prefixStandardization σ ⟨r.val + 1, hr⟩) ≤
        if h : r.val = 0 then 1
        else if σ r < σ ⟨r.val - 1, by omega⟩ then prefixStandardization σ r
        else r.val + 2 - prefixStandardization σ r
    rw [hdir_r'] at hdir
    rw [hlbl_r']
    by_cases hr0 : r.val = 0
    · have hdir_r : (if h : r.val = 0 then StepDir.east
          else if σ r < σ ⟨r.val - 1, by omega⟩ then StepDir.north else StepDir.east) =
          StepDir.east := dite_eq_left hr0
      have hlbl_r : (if h : r.val = 0 then 1
          else if σ r < σ ⟨r.val - 1, by omega⟩ then prefixStandardization σ r
          else r.val + 2 - prefixStandardization σ r) = 1 := dite_eq_left hr0
      rw [hdir_r] at hdir
      rw [hlbl_r]
      by_cases hdesc : σ ⟨r.val + 1, hr⟩ < σ r
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdesc h] at hdir
        cases hdir
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdesc]
        have hasc : σ r < σ ⟨r.val + 1, hr⟩ := lt_of_le_of_ne (not_lt.mp hdesc) fun h ↦ by
          have := Fin.ext_iff.mp (σ.injective h)
          dsimp at this
          omega
        have hlt := hcons.2 hasc
        have hr_eq : r = ⟨0, lt_trans (Nat.zero_lt_succ r.val) hr⟩ := Fin.ext hr0
        have hr0_std : prefixStandardization σ r = 1 := by
          rw [hr_eq, prefixStandardization_zero]
        omega
    · have hdir_r : (if h : r.val = 0 then StepDir.east
          else if σ r < σ ⟨r.val - 1, by omega⟩ then StepDir.north else StepDir.east) =
          if σ r < σ ⟨r.val - 1, by omega⟩ then StepDir.north else StepDir.east :=
        dite_eq_right hr0
      have hlbl_r : (if h : r.val = 0 then 1
          else if σ r < σ ⟨r.val - 1, by omega⟩ then prefixStandardization σ r
          else r.val + 2 - prefixStandardization σ r) =
          if σ r < σ ⟨r.val - 1, by omega⟩ then prefixStandardization σ r
          else r.val + 2 - prefixStandardization σ r := dite_eq_right hr0
      rw [hdir_r] at hdir
      rw [hlbl_r]
      by_cases h1 : σ r < σ ⟨r.val - 1, by omega⟩ <;> by_cases h2 : σ ⟨r.val + 1, hr⟩ < σ r
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        exact hcons.1 h2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2] at hdir
        cases hdir
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h] at hdir
        cases hdir
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        have hasc : σ r < σ ⟨r.val + 1, hr⟩ := lt_of_le_of_ne (not_lt.mp h2) fun h ↦ by
          have := Fin.ext_iff.mp (σ.injective h)
          dsimp at this
          omega
        have hlt := hcons.2 hasc
        omega
  l3 r hr hdir := by
    have hr1 : r.val + 1 ≠ 0 := Nat.succ_ne_zero r.val
    have heq_prev : (⟨r.val + 1 - 1, by omega⟩ : Fin d) = r := Fin.ext (Nat.add_sub_cancel r.val 1)
    have hcons := prefixStandardization_consecutive σ r hr
    have hdir_r' : (if h : (⟨r.val + 1, hr⟩ : Fin d).val = 0 then StepDir.east
        else if σ ⟨r.val + 1, hr⟩ < σ ⟨(⟨r.val + 1, hr⟩ : Fin d).val - 1, by omega⟩ then
          StepDir.north else StepDir.east) =
        if σ ⟨r.val + 1, hr⟩ < σ r then StepDir.north else StepDir.east := by
      rw [dite_eq_right hr1]
      dsimp only
      rw [heq_prev]
    have hlbl_r' : (if h : (⟨r.val + 1, hr⟩ : Fin d).val = 0 then 1
        else if σ ⟨r.val + 1, hr⟩ < σ ⟨(⟨r.val + 1, hr⟩ : Fin d).val - 1, by omega⟩ then
          prefixStandardization σ ⟨r.val + 1, hr⟩
        else (⟨r.val + 1, hr⟩ : Fin d).val + 2 - prefixStandardization σ ⟨r.val + 1, hr⟩) =
        if σ ⟨r.val + 1, hr⟩ < σ r then prefixStandardization σ ⟨r.val + 1, hr⟩
        else r.val + 3 - prefixStandardization σ ⟨r.val + 1, hr⟩ := by
      rw [dite_eq_right hr1]
      dsimp only
      rw [heq_prev]
    change (if h : r.val = 0 then StepDir.east
        else if σ r < σ ⟨r.val - 1, by omega⟩ then StepDir.north else StepDir.east) ≠
        (if h : (⟨r.val + 1, hr⟩ : Fin d).val = 0 then StepDir.east
        else if σ ⟨r.val + 1, hr⟩ < σ ⟨(⟨r.val + 1, hr⟩ : Fin d).val - 1, by omega⟩ then
          StepDir.north else StepDir.east) at hdir
    change (if h : r.val = 0 then 1
        else if σ r < σ ⟨r.val - 1, by omega⟩ then prefixStandardization σ r
        else r.val + 2 - prefixStandardization σ r) +
        (if h : (⟨r.val + 1, hr⟩ : Fin d).val = 0 then 1
        else if σ ⟨r.val + 1, hr⟩ < σ ⟨(⟨r.val + 1, hr⟩ : Fin d).val - 1, by omega⟩ then
          prefixStandardization σ ⟨r.val + 1, hr⟩
        else (⟨r.val + 1, hr⟩ : Fin d).val + 2 - prefixStandardization σ ⟨r.val + 1, hr⟩) ≤
        r.val + 2
    rw [hdir_r'] at hdir
    rw [hlbl_r']
    by_cases hr0 : r.val = 0
    · have hdir_r : (if h : r.val = 0 then StepDir.east
          else if σ r < σ ⟨r.val - 1, by omega⟩ then StepDir.north else StepDir.east) =
          StepDir.east := dite_eq_left hr0
      have hlbl_r : (if h : r.val = 0 then 1
          else if σ r < σ ⟨r.val - 1, by omega⟩ then prefixStandardization σ r
          else r.val + 2 - prefixStandardization σ r) = 1 := dite_eq_left hr0
      rw [hdir_r] at hdir
      rw [hlbl_r]
      by_cases hdesc : σ ⟨r.val + 1, hr⟩ < σ r
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdesc h]
        have hle1 := hcons.1 hdesc
        have hr_eq : r = ⟨0, lt_trans (Nat.zero_lt_succ r.val) hr⟩ := Fin.ext hr0
        have hr0_std : prefixStandardization σ r = 1 := by
          rw [hr_eq, prefixStandardization_zero]
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hdesc] at hdir
        exact absurd rfl hdir
    · have hdir_r : (if h : r.val = 0 then StepDir.east
          else if σ r < σ ⟨r.val - 1, by omega⟩ then StepDir.north else StepDir.east) =
          if σ r < σ ⟨r.val - 1, by omega⟩ then StepDir.north else StepDir.east :=
        dite_eq_right hr0
      have hlbl_r : (if h : r.val = 0 then 1
          else if σ r < σ ⟨r.val - 1, by omega⟩ then prefixStandardization σ r
          else r.val + 2 - prefixStandardization σ r) =
          if σ r < σ ⟨r.val - 1, by omega⟩ then prefixStandardization σ r
          else r.val + 2 - prefixStandardization σ r := dite_eq_right hr0
      rw [hdir_r] at hdir
      rw [hlbl_r]
      by_cases h1 : σ r < σ ⟨r.val - 1, by omega⟩ <;> by_cases h2 : σ ⟨r.val + 1, hr⟩ < σ r
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h] at hdir
        exact absurd rfl hdir
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2]
        have hasc : σ r < σ ⟨r.val + 1, hr⟩ := lt_of_le_of_ne (not_lt.mp h2) fun h ↦ by
          have := Fin.ext_iff.mp (σ.injective h)
          dsimp at this
          omega
        have hlt := hcons.2 hasc
        have hle1 := prefixStandardization_le σ r
        have hle2 := prefixStandardization_le σ ⟨r.val + 1, hr⟩
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_left_iff.mpr fun h ↦ absurd h2 h]
        have hle := hcons.1 h2
        have hle1 := prefixStandardization_le σ r
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
          ite_eq_right_iff.mpr fun h ↦ absurd h h2] at hdir
        exact absurd rfl hdir

/-- Definitional formula for `(bonaEhrenborgFun σ).dir r`. -/
theorem bonaEhrenborgFun_dir_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (r : Fin d) :
    (bonaEhrenborgFun σ).dir r =
      if _h : r.val = 0 then StepDir.east
      else if σ r < σ ⟨r.val - 1, by omega⟩ then StepDir.north else StepDir.east := rfl

/-- Definitional formula for `(bonaEhrenborgFun σ).label r`. -/
theorem bonaEhrenborgFun_label_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (r : Fin d) :
    (bonaEhrenborgFun σ).label r =
      if _h : r.val = 0 then 1
      else if σ r < σ ⟨r.val - 1, by omega⟩ then prefixStandardization σ r
      else r.val + 2 - prefixStandardization σ r := rfl

/-- Inverse construction: given a valid step `(a, u)` at index `m + 1` (encoding the rank `τ ∈ Fin
(m + 2)` of the new final element), prepend/snoc it to a permutation on `Fin (m + 1)`. -/
private def invStepRank (m : ℕ) (a : StepDir) (u : ℕ) : ℕ :=
  match a with
  | StepDir.north => u - 1
  | StepDir.east => m + 2 - u

private lemma invStepRank_lt {m : ℕ} {a : StepDir} {u : ℕ} (hu1 : 1 ≤ u) (hu2 : u ≤ m + 2) :
    invStepRank m a u < m + 2 := by
  cases a <;> dsimp [invStepRank] <;> omega

private noncomputable def snocRank {n : ℕ} (y : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.ofBijective (Fin.snoc (α := fun _ ↦ Fin (n + 1)) (y.succAbove ∘ τ) y) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b ↦ ?_, rfl⟩
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a
    · refine Fin.lastCases (fun _ ↦ rfl) (fun b' h ↦ ?_) b
      rw [Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply] at h
      exact absurd h.symm (Fin.succAbove_ne y (τ b'))
    · refine Fin.lastCases (fun h ↦ ?_) (fun b' h ↦ ?_) b
      · rw [Fin.snoc_castSucc, Fin.snoc_last, Function.comp_apply] at h
        exact absurd h (Fin.succAbove_ne y (τ a'))
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Function.comp_apply, Function.comp_apply,
          Fin.succAbove_right_inj] at h
        rw [τ.injective h]

private lemma snocRank_castSucc {n : ℕ} (y : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) (a : Fin n) :
    snocRank y τ a.castSucc = y.succAbove (τ a) := by
  simp [snocRank]

private lemma snocRank_last {n : ℕ} (y : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    snocRank y τ (Fin.last n) = y := by
  simp [snocRank]

/-- Prefix restriction of a labeled path `P : LabeledPath (m + 1)` to `LabeledPath m`. -/
private def initPath {m : ℕ} (P : LabeledPath (m + 1)) : LabeledPath m where
  dir r := P.dir r.castSucc
  label r := P.label r.castSucc
  pos_label r := P.pos_label r.castSucc
  l1 h := P.l1 (Nat.lt_succ_of_lt h)
  l2 r hr hdir := P.l2 r.castSucc (Nat.lt_succ_of_lt hr) hdir
  l3 r hr hdir := P.l3 r.castSucc (Nat.lt_succ_of_lt hr) hdir

/-- Inverse map `LabeledPath d → Equiv.Perm (Fin d)` built recursively by peeling off the last
step `d` and inserting `y = τ_d - 1` via `snocRank`. -/
private noncomputable def bonaEhrenborgInv : (d : ℕ) → LabeledPath d → Equiv.Perm (Fin d)
  | 0, _ => 1
  | 1, _ => 1
  | m + 2, P =>
    let y : Fin (m + 2) :=
      ⟨invStepRank m (P.dir (Fin.last (m + 1))) (P.label (Fin.last (m + 1))),
        invStepRank_lt (P.pos_label (Fin.last (m + 1))) (P.label_le_dim (Fin.last (m + 1)))⟩
    snocRank y (bonaEhrenborgInv (m + 1) (initPath P))

private lemma bonaEhrenborgFun_initPath {m : ℕ} (σ : Equiv.Perm (Fin (m + 2)))
    (y : Fin (m + 2)) (τ : Equiv.Perm (Fin (m + 1))) (hsnoc : σ = snocRank y τ) :
    initPath (bonaEhrenborgFun σ) = bonaEhrenborgFun τ := by
  ext r
  · by_cases hr0 : r.val = 0
    · simp only [initPath, bonaEhrenborgFun, Fin.val_castSucc]
      rw [dite_eq_left hr0, dite_eq_left hr0]
    · simp only [initPath, bonaEhrenborgFun, Fin.val_castSucc]
      rw [dite_eq_right hr0, dite_eq_right hr0]
      have hcast1 : (⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ : Fin (m + 2)) = r.castSucc := rfl
      have hcast2 : (⟨r.val - 1, by omega⟩ : Fin (m + 2)) =
          (⟨r.val - 1, by omega⟩ : Fin (m + 1)).castSucc := rfl
      have hcmp_iff :
          (σ r.castSucc < σ ⟨r.val - 1, by omega⟩) ↔ (τ r < τ ⟨r.val - 1, by omega⟩) := by
        rw [hcast2, hsnoc, snocRank_castSucc, snocRank_castSucc, Fin.succAbove_lt_succAbove_iff]
      by_cases hcmp : τ r < τ ⟨r.val - 1, by omega⟩
      · have hcmp' : σ r.castSucc < σ ⟨r.val - 1, by omega⟩ := hcmp_iff.mpr hcmp
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcmp' h,
          ite_eq_left_iff.mpr fun h ↦ absurd hcmp h]
      · have hcmp' : ¬ σ r.castSucc < σ ⟨r.val - 1, by omega⟩ := fun h ↦ hcmp (hcmp_iff.mp h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcmp',
          ite_eq_right_iff.mpr fun h ↦ absurd h hcmp]
  · by_cases hr0 : r.val = 0
    · simp only [initPath, bonaEhrenborgFun, Fin.val_castSucc]
      rw [dite_eq_left hr0, dite_eq_left hr0]
    · have hstd : prefixStandardization σ r.castSucc = prefixStandardization τ r := by
        rw [prefixStandardization_def, prefixStandardization_def]
        congr 1
        refine Finset.card_bij (fun ℓ hℓ ↦ ⟨ℓ.val, by
          have hℓr : ℓ.val < r.castSucc.val := (Finset.mem_filter.mp hℓ).2.1
          change ℓ.val < r.val at hℓr
          omega⟩)
          (fun ℓ hℓ ↦ ?_) (fun ℓ₁ _ ℓ₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun ℓ' hℓ' ↦ ?_)
        · rw [Finset.mem_filter] at hℓ ⊢
          have hℓr : ℓ.val < r.val := hℓ.2.1
          let ℓ' : Fin (m + 1) := ⟨ℓ.val, by omega⟩
          have hℓeq : ℓ = ℓ'.castSucc := Fin.ext rfl
          refine ⟨Finset.mem_univ _, hℓr, ?_⟩
          rw [hℓeq, hsnoc, snocRank_castSucc, snocRank_castSucc,
            Fin.succAbove_lt_succAbove_iff] at hℓ
          exact hℓ.2.2
        · rw [Finset.mem_filter] at hℓ'
          refine ⟨ℓ'.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ'.2.1, ?_⟩,
            Fin.ext rfl⟩
          rw [hsnoc, snocRank_castSucc, snocRank_castSucc, Fin.succAbove_lt_succAbove_iff]
          exact hℓ'.2.2
      simp only [initPath, bonaEhrenborgFun, Fin.val_castSucc]
      rw [dite_eq_right hr0, dite_eq_right hr0]
      have hcast2 : (⟨r.val - 1, by omega⟩ : Fin (m + 2)) =
          (⟨r.val - 1, by omega⟩ : Fin (m + 1)).castSucc := rfl
      have hcmp_iff :
          (σ r.castSucc < σ ⟨r.val - 1, by omega⟩) ↔ (τ r < τ ⟨r.val - 1, by omega⟩) := by
        rw [hcast2, hsnoc, snocRank_castSucc, snocRank_castSucc, Fin.succAbove_lt_succAbove_iff]
      by_cases hcmp : τ r < τ ⟨r.val - 1, by omega⟩
      · have hcmp' : σ r.castSucc < σ ⟨r.val - 1, by omega⟩ := hcmp_iff.mpr hcmp
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcmp' h,
          ite_eq_left_iff.mpr fun h ↦ absurd hcmp h, hstd]
      · have hcmp' : ¬ σ r.castSucc < σ ⟨r.val - 1, by omega⟩ := fun h ↦ hcmp (hcmp_iff.mp h)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcmp',
          ite_eq_right_iff.mpr fun h ↦ absurd h hcmp, hstd]

private lemma bonaEhrenborgInv_left_inv :
    ∀ (d : ℕ) (σ : Equiv.Perm (Fin d)), bonaEhrenborgInv d (bonaEhrenborgFun σ) = σ
  | 0, σ => Subsingleton.elim _ _
  | 1, σ => Subsingleton.elim _ _
  | m + 2, σ => by
    let y : Fin (m + 2) := σ (Fin.last (m + 1))
    let f : Fin (m + 1) → Fin (m + 1) := fun a ↦
      ⟨if y.val < (σ a.castSucc).val then (σ a.castSucc).val - 1 else (σ a.castSucc).val, by
        have hlt : (σ a.castSucc).val < m + 2 := (σ a.castSucc).isLt
        have hne : σ a.castSucc ≠ y := fun h ↦ by
          have ha := Fin.ext_iff.mp (σ.injective h)
          exact Fin.castSucc_ne_last a (Fin.ext ha)
        have hne_val : (σ a.castSucc).val ≠ y.val := fun h ↦ hne (Fin.ext h)
        split_ifs <;> omega⟩
    have hbij : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun a b hab ↦ ?_, rfl⟩
      have hval := congrArg Fin.val hab
      dsimp [f] at hval
      have hnea : (σ a.castSucc).val ≠ y.val := fun h ↦
        Fin.castSucc_ne_last a (Fin.ext (Fin.ext_iff.mp (σ.injective (Fin.ext h))))
      have hneb : (σ b.castSucc).val ≠ y.val := fun h ↦
        Fin.castSucc_ne_last b (Fin.ext (Fin.ext_iff.mp (σ.injective (Fin.ext h))))
      have heqσ : σ a.castSucc = σ b.castSucc := Fin.ext (by split_ifs at hval <;> omega)
      exact Fin.castSucc_injective _ (σ.injective heqσ)
    let τ : Equiv.Perm (Fin (m + 1)) := Equiv.ofBijective f hbij
    have hsnoc : σ = snocRank y τ := by
      ext r
      refine Fin.lastCases ?_ (fun a ↦ ?_) r
      · rw [snocRank_last]
      · rw [snocRank_castSucc]
        have hτa : τ a = f a := rfl
        rw [hτa]
        by_cases hlt : y.val < (σ a.castSucc).val
        · have hle : y ≤ (f a).castSucc := by
            rw [Fin.le_def]
            dsimp [f]
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
            omega
          rw [Fin.succAbove_of_le_castSucc _ _ hle]
          apply Eq.symm
          change (f a).val + 1 = (σ a.castSucc).val
          dsimp [f]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
          omega
        · have hcast_lt : (f a).castSucc < y := by
            rw [Fin.lt_def]
            dsimp [f]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
            have hne : σ a.castSucc ≠ y := fun h ↦
              Fin.castSucc_ne_last a (Fin.ext (Fin.ext_iff.mp (σ.injective h)))
            have hne_val : (σ a.castSucc).val ≠ y.val := fun h ↦ hne (Fin.ext h)
            change (σ a.castSucc).val < y.val
            omega
          rw [Fin.succAbove_of_castSucc_lt _ _ hcast_lt]
          apply Eq.symm
          change (f a).val = (σ a.castSucc).val
          dsimp [f]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
    have hlast_std : prefixStandardization σ (Fin.last (m + 1)) = y.val + 1 := by
      have hflt := prefixStandardization_last (Nat.succ_pos (m + 1)) σ
      have heq_last : (⟨m + 2 - 1, Nat.sub_lt (Nat.succ_pos (m + 1)) Nat.one_pos⟩ :
          Fin (m + 2)) = Fin.last (m + 1) := Fin.ext (Nat.add_sub_cancel (m + 1) 1)
      rw [heq_last] at hflt
      exact hflt
    have hdir_last : (bonaEhrenborgFun σ).dir (Fin.last (m + 1)) =
        if y < σ ⟨m, by omega⟩ then StepDir.north else StepDir.east := by
      simp [bonaEhrenborgFun, y]
    have hlbl_last : (bonaEhrenborgFun σ).label (Fin.last (m + 1)) =
        if y < σ ⟨m, by omega⟩ then y.val + 1 else m + 3 - (y.val + 1) := by
      change (if h : (Fin.last (m + 1)).val = 0 then 1
          else if σ (Fin.last (m + 1)) < σ ⟨(Fin.last (m + 1)).val - 1, by omega⟩ then
            prefixStandardization σ (Fin.last (m + 1))
          else (Fin.last (m + 1)).val + 2 - prefixStandardization σ (Fin.last (m + 1))) = _
      have hne0 : (Fin.last (m + 1)).val ≠ 0 := by simp
      have hprev : (⟨(Fin.last (m + 1)).val - 1, by omega⟩ : Fin (m + 2)) = ⟨m, by omega⟩ :=
        Fin.ext (by simp)
      rw [dite_eq_right hne0, hprev, hlast_std]
      rfl
    have hy_rec : (⟨invStepRank m ((bonaEhrenborgFun σ).dir (Fin.last (m + 1)))
        ((bonaEhrenborgFun σ).label (Fin.last (m + 1))),
        invStepRank_lt ((bonaEhrenborgFun σ).pos_label (Fin.last (m + 1)))
          ((bonaEhrenborgFun σ).label_le_dim (Fin.last (m + 1)))⟩ : Fin (m + 2)) = y := by
      apply Fin.ext
      dsimp only
      rw [hdir_last, hlbl_last]
      have hylt : y.val < m + 2 := y.isLt
      by_cases hcmp : y < σ ⟨m, by omega⟩
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcmp h, ite_eq_left_iff.mpr fun h ↦ absurd hcmp h]
        dsimp [invStepRank]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcmp, ite_eq_right_iff.mpr fun h ↦ absurd h hcmp]
        change invStepRank m StepDir.east (m + 3 - (y.val + 1)) = y.val
        dsimp [invStepRank]
        omega
    rw [bonaEhrenborgInv, hy_rec, bonaEhrenborgFun_initPath σ y τ hsnoc,
      bonaEhrenborgInv_left_inv (m + 1) τ, ← hsnoc]

private lemma bonaEhrenborgInv_right_inv :
    ∀ (d : ℕ) (P : LabeledPath d), bonaEhrenborgFun (bonaEhrenborgInv d P) = P
  | 0, P => LabeledPath.ext (funext fun r ↦ r.elim0) (funext fun r ↦ r.elim0)
  | 1, P => by
    ext r
    · have hr0 : r = ⟨0, Nat.one_pos⟩ := Subsingleton.elim _ _
      subst hr0
      rw [(P.l1 Nat.one_pos).1]
      simp [bonaEhrenborgFun]
    · have hr0 : r = ⟨0, Nat.one_pos⟩ := Subsingleton.elim _ _
      subst hr0
      rw [(P.l1 Nat.one_pos).2]
      simp [bonaEhrenborgFun]
  | m + 2, P => by
    let y : Fin (m + 2) :=
      ⟨invStepRank m (P.dir (Fin.last (m + 1))) (P.label (Fin.last (m + 1))),
        invStepRank_lt (P.pos_label (Fin.last (m + 1))) (P.label_le_dim (Fin.last (m + 1)))⟩
    let τ : Equiv.Perm (Fin (m + 1)) := bonaEhrenborgInv (m + 1) (initPath P)
    let σ : Equiv.Perm (Fin (m + 2)) := snocRank y τ
    have hσ_def : bonaEhrenborgInv (m + 2) P = σ := rfl
    have ih := bonaEhrenborgInv_right_inv (m + 1) (initPath P)
    have hinit : initPath (bonaEhrenborgFun σ) = initPath P := by
      rw [bonaEhrenborgFun_initPath σ y τ rfl, ih]
    have hlast_std : prefixStandardization σ (Fin.last (m + 1)) = y.val + 1 := by
      have hflt := prefixStandardization_last (Nat.succ_pos (m + 1)) σ
      have heq_last : (⟨m + 2 - 1, Nat.sub_lt (Nat.succ_pos (m + 1)) Nat.one_pos⟩ :
          Fin (m + 2)) = Fin.last (m + 1) := Fin.ext (Nat.add_sub_cancel (m + 1) 1)
      rw [heq_last] at hflt
      rw [hflt, snocRank_last]
    let prevIdx : Fin (m + 2) := (Fin.last m).castSucc
    have hprev_val : (τ (Fin.last m)).val + 1 =
        if P.dir prevIdx = StepDir.north then P.label prevIdx
        else m + 2 - P.label prevIdx := by
      have hτ_dir : (bonaEhrenborgFun τ).dir (Fin.last m) = P.dir prevIdx := by
        have := congrArg (fun Q : LabeledPath (m + 1) ↦ Q.dir (Fin.last m)) ih
        exact this
      have hτ_lbl : (bonaEhrenborgFun τ).label (Fin.last m) = P.label prevIdx := by
        have := congrArg (fun Q : LabeledPath (m + 1) ↦ Q.label (Fin.last m)) ih
        exact this
      have hτ_std : prefixStandardization τ (Fin.last m) = (τ (Fin.last m)).val + 1 := by
        have hflt := prefixStandardization_last (Nat.succ_pos m) τ
        have heq_last : (⟨m + 1 - 1, Nat.sub_lt (Nat.succ_pos m) Nat.one_pos⟩ :
            Fin (m + 1)) = Fin.last m := Fin.ext (Nat.add_sub_cancel m 1)
        rwa [heq_last] at hflt
      by_cases hm0 : m = 0
      · subst hm0
        have hl1 := P.l1 (Nat.succ_pos 1)
        have hprev0 : prevIdx = ⟨0, Nat.succ_pos 1⟩ := rfl
        have hdir0 : P.dir prevIdx = StepDir.east := hprev0 ▸ hl1.1
        have hlbl0 : P.label prevIdx = 1 := hprev0 ▸ hl1.2
        have hτ0 : (τ (Fin.last 0)).val = 0 := Nat.lt_one_iff.mp (τ (Fin.last 0)).isLt
        rw [hdir0, hlbl0, hτ0]
        simp
      · have hdir_eq : (bonaEhrenborgFun τ).dir (Fin.last m) =
            if τ (Fin.last m) < τ ⟨m - 1, by omega⟩ then StepDir.north else StepDir.east := by
          change (if h : (Fin.last m).val = 0 then StepDir.east
              else if τ (Fin.last m) < τ ⟨(Fin.last m).val - 1, by omega⟩ then
                StepDir.north else StepDir.east) = _
          have hne0 : (Fin.last m).val ≠ 0 := by simp [hm0]
          have hprev : (⟨(Fin.last m).val - 1, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
            Fin.ext (by simp)
          rw [dite_eq_right hne0, hprev]
        have hlbl_eq : (bonaEhrenborgFun τ).label (Fin.last m) =
            if τ (Fin.last m) < τ ⟨m - 1, by omega⟩ then prefixStandardization τ (Fin.last m)
            else m + 2 - prefixStandardization τ (Fin.last m) := by
          change (if h : (Fin.last m).val = 0 then 1
              else if τ (Fin.last m) < τ ⟨(Fin.last m).val - 1, by omega⟩ then
                prefixStandardization τ (Fin.last m)
              else (Fin.last m).val + 2 - prefixStandardization τ (Fin.last m)) = _
          have hne0 : (Fin.last m).val ≠ 0 := by simp [hm0]
          have hprev : (⟨(Fin.last m).val - 1, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ :=
            Fin.ext (by simp)
          rw [dite_eq_right hne0, hprev]
          rfl
        rw [hτ_dir] at hdir_eq
        rw [hτ_lbl, hτ_std] at hlbl_eq
        by_cases hcmp : τ (Fin.last m) < τ ⟨m - 1, by omega⟩
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcmp h] at hdir_eq hlbl_eq
          rw [hdir_eq, hlbl_eq]
          simp
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcmp] at hdir_eq hlbl_eq
          rw [hdir_eq, hlbl_eq]
          simp only [reduceCtorEq, ↓reduceIte]
          have hle : (τ (Fin.last m)).val < m + 1 := (τ (Fin.last m)).isLt
          omega
    have hdesc_iff : y < y.succAbove (τ (Fin.last m)) ↔
        P.dir (Fin.last (m + 1)) = StepDir.north := by
      have hcmp : y < y.succAbove (τ (Fin.last m)) ↔ y.val ≤ (τ (Fin.last m)).val := by
        by_cases hlt : (τ (Fin.last m)).castSucc < y
        · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
          have h1 : ¬ y < (τ (Fin.last m)).castSucc := not_lt.mpr hlt.le
          have h2 : ¬ y.val ≤ (τ (Fin.last m)).val := by
            simp only [Fin.lt_def, Fin.val_castSucc] at hlt
            omega
          exact iff_of_false h1 h2
        · have hge : y ≤ (τ (Fin.last m)).castSucc := not_lt.mp hlt
          rw [Fin.succAbove_of_le_castSucc _ _ hge]
          have h1 : y < (τ (Fin.last m)).succ := lt_of_le_of_lt hge Fin.castSucc_lt_succ
          have h2 : y.val ≤ (τ (Fin.last m)).val := by simpa [Fin.le_def] using hge
          exact iff_of_true h1 h2
      rw [hcmp]
      have hP1 := P.pos_label prevIdx
      have hP2 := P.pos_label (Fin.last (m + 1))
      have hQ1 := P.label_le_dim prevIdx
      have hQ2 := P.label_le_dim (Fin.last (m + 1))
      have hprev_eq : (⟨prevIdx.val + 1, Nat.lt_succ_self (m + 1)⟩ : Fin (m + 2)) =
          Fin.last (m + 1) := Fin.ext rfl
      have hprev_val_eq : prevIdx.val = m := Fin.val_castSucc (Fin.last m)
      have hP1_le : P.label prevIdx ≤ m + 1 := by
        simpa [hprev_val_eq] using P.label_le_succ prevIdx
      by_cases ha : P.dir (Fin.last (m + 1)) = StepDir.north <;>
        by_cases hb : P.dir prevIdx = StepDir.north
      · have hl2 := hprev_eq ▸ P.l2 prevIdx (Nat.lt_succ_self (m + 1)) (hb.trans ha.symm)
        have hτv : (τ (Fin.last m)).val = P.label prevIdx - 1 := by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h] at hprev_val
          omega
        have hy_v : y.val = P.label (Fin.last (m + 1)) - 1 := by
          dsimp [y, invStepRank]
          rw [ha]
        simp only [ha, iff_true, hy_v, hτv]
        change P.label (Fin.last (m + 1)) ≤ P.label prevIdx at hl2
        omega
      · have hne : P.dir prevIdx ≠ P.dir (Fin.last (m + 1)) := fun h ↦ hb (h.trans ha)
        have hl3 := hprev_eq ▸ P.l3 prevIdx (Nat.lt_succ_self (m + 1)) hne
        have hτv : (τ (Fin.last m)).val = m + 1 - P.label prevIdx := by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb] at hprev_val
          omega
        have hy_v : y.val = P.label (Fin.last (m + 1)) - 1 := by
          dsimp [y, invStepRank]
          rw [ha]
        simp only [ha, iff_true, hy_v, hτv]
        change P.label prevIdx + P.label (Fin.last (m + 1)) ≤ prevIdx.val + 2 at hl3
        omega
      · have hne : P.dir prevIdx ≠ P.dir (Fin.last (m + 1)) := fun h ↦ ha (h.symm.trans hb)
        have hl3 := hprev_eq ▸ P.l3 prevIdx (Nat.lt_succ_self (m + 1)) hne
        have hτv : (τ (Fin.last m)).val = P.label prevIdx - 1 := by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hb h] at hprev_val
          omega
        have hy_v : y.val = m + 2 - P.label (Fin.last (m + 1)) := by
          dsimp [y, invStepRank]
          cases hda : P.dir (Fin.last (m + 1)) <;> simp_all
        simp only [ha, iff_false, hy_v, hτv]
        change P.label prevIdx + P.label (Fin.last (m + 1)) ≤ prevIdx.val + 2 at hl3
        omega
      · have hdeq : P.dir prevIdx = P.dir (Fin.last (m + 1)) := by
          cases hda : P.dir (Fin.last (m + 1)) <;> cases hdb : P.dir prevIdx <;> simp_all
        have hl2 := hprev_eq ▸ P.l2 prevIdx (Nat.lt_succ_self (m + 1)) hdeq
        have hτv : (τ (Fin.last m)).val = m + 1 - P.label prevIdx := by
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hb] at hprev_val
          omega
        have hy_v : y.val = m + 2 - P.label (Fin.last (m + 1)) := by
          dsimp [y, invStepRank]
          cases hda : P.dir (Fin.last (m + 1)) <;> simp_all
        simp only [ha, iff_false, hy_v, hτv]
        change P.label (Fin.last (m + 1)) ≤ P.label prevIdx at hl2
        omega
    rw [hσ_def]
    ext r
    · refine Fin.lastCases ?_ (fun a ↦ ?_) r
      · have hdir_last : (bonaEhrenborgFun σ).dir (Fin.last (m + 1)) =
            if y < y.succAbove (τ (Fin.last m)) then StepDir.north else StepDir.east := by
          change (if h : (Fin.last (m + 1)).val = 0 then StepDir.east
              else if σ (Fin.last (m + 1)) < σ ⟨(Fin.last (m + 1)).val - 1, by omega⟩ then
                StepDir.north else StepDir.east) = _
          have hne0 : (Fin.last (m + 1)).val ≠ 0 := by simp
          have h2 : (⟨(Fin.last (m + 1)).val - 1, by omega⟩ : Fin (m + 2)) =
              (Fin.last m).castSucc := Fin.ext (by simp)
          rw [dite_eq_right hne0, h2, snocRank_last, snocRank_castSucc]
        rw [hdir_last]
        by_cases hN : P.dir (Fin.last (m + 1)) = StepDir.north
        · rw [hN, ite_eq_left_iff.mpr fun h ↦ absurd (hdesc_iff.mpr hN) h]
        · have hE : P.dir (Fin.last (m + 1)) = StepDir.east := by
            cases hda : P.dir (Fin.last (m + 1)) <;> simp_all
          rw [hE, ite_eq_right_iff.mpr fun h ↦ absurd (hdesc_iff.mp h) hN]
      · have h := congrArg (fun Q : LabeledPath (m + 1) ↦ Q.dir a) hinit
        simpa [initPath] using h
    · refine Fin.lastCases ?_ (fun a ↦ ?_) r
      · have hlbl_last : (bonaEhrenborgFun σ).label (Fin.last (m + 1)) =
            if y < y.succAbove (τ (Fin.last m)) then y.val + 1 else m + 3 - (y.val + 1) := by
          change (if h : (Fin.last (m + 1)).val = 0 then 1
              else if σ (Fin.last (m + 1)) < σ ⟨(Fin.last (m + 1)).val - 1, by omega⟩ then
                prefixStandardization σ (Fin.last (m + 1))
              else (Fin.last (m + 1)).val + 2 - prefixStandardization σ (Fin.last (m + 1))) = _
          have hne0 : (Fin.last (m + 1)).val ≠ 0 := by simp
          have h2 : (⟨(Fin.last (m + 1)).val - 1, by omega⟩ : Fin (m + 2)) =
              (Fin.last m).castSucc := Fin.ext (by simp)
          rw [dite_eq_right hne0, h2, snocRank_last, snocRank_castSucc, hlast_std]
          rfl
        rw [hlbl_last]
        have hP2 := P.pos_label (Fin.last (m + 1))
        have hQ2 := P.label_le_dim (Fin.last (m + 1))
        by_cases hN : P.dir (Fin.last (m + 1)) = StepDir.north
        · have hy_v : y.val = P.label (Fin.last (m + 1)) - 1 := by
            dsimp [y, invStepRank]
            rw [hN]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (hdesc_iff.mpr hN) h, hy_v]
          omega
        · have hE : P.dir (Fin.last (m + 1)) = StepDir.east := by
            cases hda : P.dir (Fin.last (m + 1)) <;> simp_all
          have hy_v : y.val = m + 2 - P.label (Fin.last (m + 1)) := by
            dsimp [y, invStepRank]
            rw [hE]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd (hdesc_iff.mp h) hN, hy_v]
          omega
      · have h := congrArg (fun Q : LabeledPath (m + 1) ↦ Q.label a) hinit
        simpa [initPath] using h

theorem bonaEhrenborgFun_bijective (d : ℕ) :
    Function.Bijective (bonaEhrenborgFun (d := d)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨bonaEhrenborgInv d, bonaEhrenborgInv_left_inv d, bonaEhrenborgInv_right_inv d⟩

/-- **Theorem 3.2 (`[BE00]`, `main.tex` line 531)**: the Bóna–Ehrenborg map `Ψ : S_d → P(d)` is
a bijection (`Equiv.Perm (Fin d) ≃ LabeledPath d`). -/
noncomputable def bonaEhrenborgEquiv (d : ℕ) : Equiv.Perm (Fin d) ≃ LabeledPath d :=
  Equiv.ofBijective bonaEhrenborgFun (bonaEhrenborgFun_bijective d)

@[simp]
theorem coe_bonaEhrenborgEquiv (d : ℕ) :
    ⇑(bonaEhrenborgEquiv d) = bonaEhrenborgFun := rfl

/-- Benchmark check (`\label{squ11}`, Figure 1, `main.tex` lines 504–529): the image of the
permutation `243165` (`![1, 3, 2, 0, 5, 4]` on `Fin 6`) under `bonaEhrenborgEquiv 6` has steps
`(E, 1), (E, 1), (N, 2), (N, 1), (E, 1), (N, 5)`. -/
theorem bonaEhrenborgEquiv_perm243165 :
    let σ : Equiv.Perm (Fin 6) := Equiv.ofBijective ![1, 3, 2, 0, 5, 4] (by decide)
    (fun r : Fin 6 ↦ ((bonaEhrenborgEquiv 6 σ).dir r, (bonaEhrenborgEquiv 6 σ).label r)) =
      ![(StepDir.east, 1), (StepDir.east, 1), (StepDir.north, 2),
        (StepDir.north, 1), (StepDir.east, 1), (StepDir.north, 5)] := by
  intro σ
  have h0 : (bonaEhrenborgFun σ).dir 0 = StepDir.east ∧ (bonaEhrenborgFun σ).label 0 = 1 := by
    refine ⟨?_, ?_⟩ <;> simp [bonaEhrenborgFun]
  have h1 : (bonaEhrenborgFun σ).dir 1 = StepDir.east ∧ (bonaEhrenborgFun σ).label 1 = 1 := by
    have hcmp : ¬ σ 1 < σ 0 := by change ¬ (3 : Fin 6) < 1; decide
    have hstd : prefixStandardization σ 1 = 2 := by
      rw [prefixStandardization_def]
      have hflt : (Finset.univ.filter fun ℓ : Fin 6 ↦ ℓ.val < (1 : Fin 6).val ∧ σ ℓ < σ 1) =
          {0} := by
        ext ℓ
        fin_cases ℓ <;> simp [σ]
      rw [hflt, Finset.card_singleton]
    simp [bonaEhrenborgFun, hcmp, hstd]
  have h2 : (bonaEhrenborgFun σ).dir 2 = StepDir.north ∧ (bonaEhrenborgFun σ).label 2 = 2 := by
    have hcmp : σ 2 < σ 1 := by change (2 : Fin 6) < 3; decide
    have hstd : prefixStandardization σ 2 = 2 := by
      rw [prefixStandardization_def]
      have hflt : (Finset.univ.filter fun ℓ : Fin 6 ↦ ℓ.val < (2 : Fin 6).val ∧ σ ℓ < σ 2) =
          {0} := by
        ext ℓ
        fin_cases ℓ <;> simp [σ]
      rw [hflt, Finset.card_singleton]
    simp [bonaEhrenborgFun, hcmp, hstd]
  have h3 : (bonaEhrenborgFun σ).dir 3 = StepDir.north ∧ (bonaEhrenborgFun σ).label 3 = 1 := by
    have hcmp : σ 3 < σ 2 := by change (0 : Fin 6) < 2; decide
    have hstd : prefixStandardization σ 3 = 1 := by
      rw [prefixStandardization_def]
      have hflt : (Finset.univ.filter fun ℓ : Fin 6 ↦ ℓ.val < (3 : Fin 6).val ∧ σ ℓ < σ 3) =
          ∅ := by
        ext ℓ
        fin_cases ℓ <;> simp [σ]
      rw [hflt, Finset.card_empty]
    simp [bonaEhrenborgFun, hcmp, hstd]
  have h4 : (bonaEhrenborgFun σ).dir 4 = StepDir.east ∧ (bonaEhrenborgFun σ).label 4 = 1 := by
    have hcmp : ¬ σ 4 < σ 3 := by change ¬ (5 : Fin 6) < 0; decide
    have hstd : prefixStandardization σ 4 = 5 := by
      rw [prefixStandardization_def]
      have hflt : (Finset.univ.filter fun ℓ : Fin 6 ↦ ℓ.val < (4 : Fin 6).val ∧ σ ℓ < σ 4) =
          {0, 1, 2, 3} := by
        ext ℓ
        fin_cases ℓ <;>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, σ, Equiv.ofBijective_apply] <;>
          decide
      rw [hflt]
      decide
    simp [bonaEhrenborgFun, hcmp, hstd]
  have h5 : (bonaEhrenborgFun σ).dir 5 = StepDir.north ∧ (bonaEhrenborgFun σ).label 5 = 5 := by
    have hcmp : σ 5 < σ 4 := by change (4 : Fin 6) < 5; decide
    have hstd : prefixStandardization σ 5 = 5 := by
      rw [prefixStandardization_def]
      have hflt : (Finset.univ.filter fun ℓ : Fin 6 ↦ ℓ.val < (5 : Fin 6).val ∧ σ ℓ < σ 5) =
          {0, 1, 2, 3} := by
        ext ℓ
        fin_cases ℓ <;>
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, σ, Equiv.ofBijective_apply] <;>
          decide
      rw [hflt]
      decide
    simp [bonaEhrenborgFun, hcmp, hstd]
  ext r
  · fin_cases r <;> simp [h0.1, h1.1, h2.1, h3.1, h4.1, h5.1]
  · fin_cases r <;> simp [h0.2, h1.2, h2.2, h3.2, h4.2, h5.2]

/-- **Equation (4) (`\label{des}`, `main.tex` lines 539–540)**: the number of descents of `σ`
equals the number of north steps `'N'` in `bonaEhrenborgEquiv d σ`. -/
theorem descentCount_eq_northCount {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    σ.descentCount = (bonaEhrenborgEquiv d σ).northCount := by
  rcases d with _ | m
  · simp [LabeledPath.northCount_def]
  · rw [Equiv.Perm.descentCount_succ_eq_card_filter, LabeledPath.northCount_def,
      coe_bonaEhrenborgEquiv]
    refine Finset.card_bij (fun a _ ↦ a.succ) (fun a ha ↦ ?_)
      (fun a₁ _ a₂ _ h ↦ Fin.succ_injective _ h) (fun r hr ↦ ?_)
    · rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      change (if h : (a.succ : Fin (m + 1)).val = 0 then StepDir.east
          else if σ a.succ < σ ⟨(a.succ : Fin (m + 1)).val - 1, by omega⟩ then
            StepDir.north else StepDir.east) = StepDir.north
      have hne0 : (a.succ : Fin (m + 1)).val ≠ 0 := Nat.succ_ne_zero a.val
      have heq : (⟨(a.succ : Fin (m + 1)).val - 1, by omega⟩ : Fin (m + 1)) = a.castSucc :=
        Fin.ext (Nat.add_sub_cancel a.val 1)
      rw [dite_eq_right hne0, heq, ite_eq_left_iff.mpr fun h ↦ absurd ha.2 h]
    · rw [Finset.mem_filter] at hr
      by_cases hr0 : r.val = 0
      · have hdir0 : (bonaEhrenborgFun σ).dir r = StepDir.east := by
          change (if h : r.val = 0 then StepDir.east
              else if σ r < σ ⟨r.val - 1, by omega⟩ then StepDir.north else StepDir.east) = _
          rw [dite_eq_left hr0]
        rw [hdir0] at hr
        exact absurd hr.2 (by decide)
      · let a : Fin m := ⟨r.val - 1, by omega⟩
        have har : a.succ = r := Fin.ext (by dsimp [a]; omega)
        have ha_cast : a.castSucc = ⟨r.val - 1, by omega⟩ := Fin.ext rfl
        have hdesc : σ r < σ a.castSucc := by
          have hr' := hr.2
          change (if h : r.val = 0 then StepDir.east
              else if σ r < σ ⟨r.val - 1, by omega⟩ then StepDir.north else StepDir.east) =
              StepDir.north at hr'
          rw [dite_eq_right hr0] at hr'
          by_cases hcmp : σ r < σ ⟨r.val - 1, by omega⟩
          · exact ha_cast ▸ hcmp
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcmp] at hr'
            cases hr'
        refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, har ▸ hdesc⟩, har⟩

/-- Equivalence form of Equation (4) (`\label{des}`). -/
theorem descentCount_eq_iff_northCount_eq {d i : ℕ} (σ : Equiv.Perm (Fin d)) :
    σ.descentCount = i ↔ (bonaEhrenborgEquiv d σ).northCount = i := by
  rw [descentCount_eq_northCount]

/-- **Equation (5) (`\label{last}`, `main.tex` lines 543–545, additive index form)**: for `d ≥ 1`
and `j : ℕ`, `(σ ⟨d - 1, _⟩).val + j + 1 = d` iff the final label of `bonaEhrenborgEquiv d σ`
equals `if (bonaEhrenborgEquiv d σ).dir ⟨d - 1, _⟩ = StepDir.north then d - j else j + 1`. -/
theorem last_val_add_iff_end_label {d : ℕ} (hd : 0 < d) (j : ℕ) (σ : Equiv.Perm (Fin d)) :
    (σ ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩).val + j + 1 = d ↔
      (bonaEhrenborgEquiv d σ).label ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ =
        if (bonaEhrenborgEquiv d σ).dir ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = StepDir.north then
          d - j
        else
          j + 1 := by
  let r : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  change (σ r).val + j + 1 = d ↔ _
  rcases d with _ | m
  · omega
  · rcases eq_or_ne m 0 with rfl | hm0
    · have hr0 : r = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt)
      have h0 : (σ r).val = 0 := Nat.lt_one_iff.mp (σ r).isLt
      have hl1 := (bonaEhrenborgEquiv 1 σ).l1 Nat.one_pos
      have hdir : (bonaEhrenborgEquiv 1 σ).dir r = StepDir.east := hr0 ▸ hl1.1
      have hlbl : (bonaEhrenborgEquiv 1 σ).label r = 1 := hr0 ▸ hl1.2
      rw [h0, hdir, hlbl]
      simp only [reduceCtorEq, ↓reduceIte]
      omega
    · have hr_ne0 : r.val ≠ 0 := by change m + 1 - 1 ≠ 0; omega
      have hr_std : prefixStandardization σ r = (σ r).val + 1 :=
        prefixStandardization_last hd σ
      have hr_val : r.val = m := Nat.add_sub_cancel m 1
      have hσ_lt : (σ r).val < m + 1 := (σ r).isLt
      change _ ↔
        (if h : r.val = 0 then 1
          else if σ r < σ ⟨r.val - 1, by omega⟩ then prefixStandardization σ r
          else r.val + 2 - prefixStandardization σ r) =
        if (if h : r.val = 0 then StepDir.east
            else if σ r < σ ⟨r.val - 1, by omega⟩ then StepDir.north else StepDir.east) =
            StepDir.north then m + 1 - j else j + 1
      rw [dite_eq_right hr_ne0, dite_eq_right hr_ne0, hr_std]
      by_cases hcmp : σ r < σ ⟨r.val - 1, by omega⟩
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hcmp h,
          ite_eq_left_iff.mpr fun h ↦ absurd hcmp h,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        omega
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hcmp,
          ite_eq_right_iff.mpr fun h ↦ absurd h hcmp,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by decide), hr_val]
        omega

/-- **Equation (5) (`\label{last}`, `main.tex` lines 543–545, `d - 1 - j` form)**: for `j < d`,
`(σ ⟨d - 1, _⟩).val = d - 1 - j` iff the final label equals `d - j` (when `a_d = N`) or `j + 1`
(when `a_d = E`). -/
theorem last_val_eq_sub_iff_end_label {d j : ℕ} (hj : j < d) (σ : Equiv.Perm (Fin d)) :
    (σ ⟨d - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le j) hj) Nat.one_pos⟩).val = d - 1 - j ↔
      (bonaEhrenborgEquiv d σ).label
          ⟨d - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le j) hj) Nat.one_pos⟩ =
        if (bonaEhrenborgEquiv d σ).dir
            ⟨d - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le j) hj) Nat.one_pos⟩ =
            StepDir.north then
          d - j
        else
          j + 1 := by
  have hd : 0 < d := lt_of_le_of_lt (Nat.zero_le j) hj
  rw [← last_val_add_iff_end_label hd j σ]
  omega

/-- The finset `P(d, i, j) ⊆ P(d)` (`main.tex` line 547): labeled paths in `P(d)` with `i` north
steps whose final label equals `d - j` if `dir ⟨d - 1, _⟩ = north` and `j + 1` if `dir ⟨d - 1, _⟩ =
east` (and empty when `d = 0`). Automatically empty whenever `i ≥ d` or `j ≥ d`. -/
def labeledPathSet (d i j : ℕ) : Finset (LabeledPath d) :=
  if hd : 0 < d then
    Finset.univ.filter fun P : LabeledPath d ↦
      P.northCount = i ∧
        P.label ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ =
          if P.dir ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = StepDir.north then d - j else j + 1
  else
    ∅

/-- Definitional expansion of `labeledPathSet`. -/
theorem labeledPathSet_def (d i j : ℕ) :
    labeledPathSet d i j =
      if hd : 0 < d then
        Finset.univ.filter fun P : LabeledPath d ↦
          P.northCount = i ∧
            P.label ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ =
              if P.dir ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = StepDir.north then d - j else j + 1
      else
        ∅ := rfl

@[simp, grind =]
theorem labeledPathSet_zero (i j : ℕ) : labeledPathSet 0 i j = ∅ := rfl

theorem mem_labeledPathSet_iff {d i j : ℕ} {P : LabeledPath d} :
    P ∈ labeledPathSet d i j ↔
      P.northCount = i ∧
        ∃ hd : 0 < d,
          P.label ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ =
            if P.dir ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩ = StepDir.north then
              d - j
            else
              j + 1 := by
  rw [labeledPathSet_def]
  split_ifs with hd
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, hd, h2⟩, fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩⟩
  · simp [hd]

/-- **Corollary 3.3 (image form, `main.tex` lines 550–553)**: `bonaEhrenborgEquiv d` maps
`Equiv.Perm.refinedEulerianSet d i j` onto `labeledPathSet d i j` for all `d, i, j : ℕ`. -/
theorem map_bonaEhrenborgEquiv_refinedEulerianSet (d i j : ℕ) :
    (Equiv.Perm.refinedEulerianSet d i j).map (bonaEhrenborgEquiv d).toEmbedding =
      labeledPathSet d i j := by
  rcases d with _ | m
  · simp
  · ext P
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, Equiv.Perm.mem_refinedEulerianSet_iff,
      mem_labeledPathSet_iff]
    constructor
    · rintro ⟨σ, ⟨hdes, hd, hlast⟩, rfl⟩
      exact ⟨(descentCount_eq_iff_northCount_eq σ).mp hdes, hd,
        (last_val_add_iff_end_label hd j σ).mp hlast⟩
    · rintro ⟨hnorth, hd, hlbl⟩
      refine ⟨(bonaEhrenborgEquiv (m + 1)).symm P, ⟨?_, hd, ?_⟩,
        (bonaEhrenborgEquiv (m + 1)).apply_symm_apply P⟩
      · rw [descentCount_eq_iff_northCount_eq, (bonaEhrenborgEquiv (m + 1)).apply_symm_apply]
        exact hnorth
      · rw [last_val_add_iff_end_label hd j, (bonaEhrenborgEquiv (m + 1)).apply_symm_apply]
        exact hlbl

/-- **Corollary 3.3 (bijection form)**: `bonaEhrenborgEquiv d` restricts to an equivalence
`↥(Equiv.Perm.refinedEulerianSet d i j) ≃ ↥(labeledPathSet d i j)` for all `d, i, j : ℕ`. -/
noncomputable def bonaEhrenborgSubEquiv (d i j : ℕ) :
    ↥(Equiv.Perm.refinedEulerianSet d i j) ≃ ↥(labeledPathSet d i j) where
  toFun σ := ⟨bonaEhrenborgEquiv d σ.1, by
    rw [← map_bonaEhrenborgEquiv_refinedEulerianSet]
    exact Finset.mem_map.mpr ⟨σ.1, σ.2, rfl⟩⟩
  invFun P := ⟨(bonaEhrenborgEquiv d).symm P.1, by
    have hmem : P.1 ∈ (Equiv.Perm.refinedEulerianSet d i j).map
        (bonaEhrenborgEquiv d).toEmbedding := by
      rw [map_bonaEhrenborgEquiv_refinedEulerianSet]
      exact P.2
    rw [Finset.mem_map] at hmem
    obtain ⟨σ, hσ, hσP⟩ := hmem
    simp only [Equiv.toEmbedding_apply] at hσP
    have heq : (bonaEhrenborgEquiv d).symm P.1 = σ := by
      rw [← hσP, Equiv.symm_apply_apply]
    exact heq ▸ hσ⟩
  left_inv σ := Subtype.ext ((bonaEhrenborgEquiv d).symm_apply_apply σ.1)
  right_inv P := Subtype.ext ((bonaEhrenborgEquiv d).apply_symm_apply P.1)

/-- Cardinality of `P(d, i, j)` equals `A(d, i, j)` for all `d, i, j : ℕ`. -/
@[simp, grind =]
theorem card_labeledPathSet (d i j : ℕ) :
    (labeledPathSet d i j).card = d.refinedEulerianNumber i j := by
  rw [← map_bonaEhrenborgEquiv_refinedEulerianSet, Finset.card_map,
    Nat.refinedEulerianNumber_def]

end BonaEhrenborgPaths

end Papers.arxiv_2404_03500
