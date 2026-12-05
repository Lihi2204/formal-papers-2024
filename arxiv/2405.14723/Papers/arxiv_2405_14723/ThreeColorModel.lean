module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, David Sivakoff, "Competing
   deterministic growth models in two dimensions", arXiv:2405.14723,
   https://arxiv.org/abs/2405.14723v1, DOI: https://doi.org/10.1214/25-ejp1424. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2405_14723.ProbabilityCouplings

/-!
# Three-Color Competing Growth Model (`r = 1`), Product Measures, and Two-Stage Coupling

Formalizes Section 5 (lines 1223-1255, 1310-1322) of `arxiv-2405.14723` (*Competing
deterministic growth models in two dimensions*, Janko Gravner and David Sivakoff) using standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Site states & permutation tie-breaking (`SiteColor3AndTies`)**: `SiteColor3`,
   `SiteColor.toSiteColor3`, `chooseColor3`, `perm3ToCoin`, and exact tie fairness counts (`6`
   total, `3` per color in 2-way ties, `2` per color in 3-way ties).
2. **Three-color growth dynamics (`GrowthDynamics3`)**: `growthTick3`, `stateAt3`, eventual
   predicates, `stateAt3_mono_time`, speed-of-light box locality `stateAt3_eqOn_rectBox_of_agree`,
   translation equivariance, product measurability, and causal green chains
   `exists_color3_chain_of_stateAt3_eq_green`.
3. **Product & uniform tie measures (`ProductMeasures3`)**: `siteColor3Law`,
   `initConfig3Measure`, `uniformPerm3Measure`, `tiePerm3Measure`, `growth3Measure`, and
   translation measure preservation.
4. **Two-stage `(R, B)`-then-`G` coupling & 2-color bridge (`TwoStage3AndComparison`)**:
   `redBlueThenGreenCombine`, `map_redBlueThenGreenCombine_eq_initConfig3Measure`,
   `map_perm3ToCoin_tiePerm3Measure`, `stateAt3_eq_toSiteColor3_stateAt_of_comp`,
   `stateAt3_eq_toSiteColor3_stateAt_of_no_green`, and `exists_stateAt3_tie_and_green_witness`.

## Source correspondence

Corresponds to `main.tex` (Section 5, lines 1223-1255 and
1310-1322).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_14723

open MeasureTheory ProbabilityTheory
open scoped ENNReal

section SiteColor3AndTies

/-- State of a lattice site in the three-color growth model on `ℤ × ℤ`. -/
inductive SiteColor3 : Type | blue | empty | red | green deriving DecidableEq, Repr

/-- `SiteColor3` has four elements (`blue`, `empty`, `red`, `green`). -/
instance : Fintype SiteColor3 := ⟨{.blue, .empty, .red, .green}, fun c ↦ by cases c <;> simp⟩

/-- Cardinality of `SiteColor3`. -/
@[simp] lemma card_siteColor3 : Fintype.card SiteColor3 = 4 := by decide

/-- Canonical embedding of 2-color site states `SiteColor` into `SiteColor3`. -/
def SiteColor.toSiteColor3 : SiteColor → SiteColor3
  | .blue => .blue | .empty => .empty | .red => .red

lemma SiteColor.toSiteColor3_def (c : SiteColor) :
    c.toSiteColor3 = match c with | .blue => .blue | .empty => .empty | .red => .red := by rfl
@[simp, grind =] lemma SiteColor.toSiteColor3_blue : SiteColor.blue.toSiteColor3 = .blue := by rfl
@[simp, grind =] lemma SiteColor.toSiteColor3_empty :
    SiteColor.empty.toSiteColor3 = .empty := by rfl
@[simp, grind =] lemma SiteColor.toSiteColor3_red : SiteColor.red.toSiteColor3 = .red := by rfl
lemma SiteColor.toSiteColor3_injective : Function.Injective SiteColor.toSiteColor3 :=
  fun a b h ↦ by cases a <;> cases b <;> cases h <;> rfl
@[simp] lemma SiteColor.toSiteColor3_inj {a b : SiteColor} :
    a.toSiteColor3 = b.toSiteColor3 ↔ a = b := SiteColor.toSiteColor3_injective.eq_iff
@[simp] lemma SiteColor.toSiteColor3_eq_blue_iff {c : SiteColor} :
    c.toSiteColor3 = .blue ↔ c = .blue := by cases c <;> decide
@[simp] lemma SiteColor.toSiteColor3_eq_empty_iff {c : SiteColor} :
    c.toSiteColor3 = .empty ↔ c = .empty := by cases c <;> decide
@[simp] lemma SiteColor.toSiteColor3_eq_red_iff {c : SiteColor} :
    c.toSiteColor3 = .red ↔ c = .red := by cases c <;> decide
@[simp] lemma SiteColor.toSiteColor3_ne_green (c : SiteColor) :
    c.toSiteColor3 ≠ .green := by cases c <;> decide

/-- Interpretation of `Fin 3` priority labels (`0 ↦ blue`, `1 ↦ red`, `2 ↦ green`). -/
def fin3ToSiteColor3 : Fin 3 → SiteColor3 | 0 => .blue | 1 => .red | 2 => .green
@[simp] lemma fin3ToSiteColor3_zero : fin3ToSiteColor3 0 = .blue := by rfl
@[simp] lemma fin3ToSiteColor3_one : fin3ToSiteColor3 1 = .red := by rfl
@[simp] lemma fin3ToSiteColor3_two : fin3ToSiteColor3 2 = .green := by rfl
lemma fin3ToSiteColor3_ne_empty (i : Fin 3) : fin3ToSiteColor3 i ≠ .empty := by
  fin_cases i <;> decide
lemma fin3ToSiteColor3_injective : Function.Injective fin3ToSiteColor3 := by
  intro i j h; fin_cases i <;> fin_cases j <;> cases h <;> rfl

/-- Active-color indicator for `Fin 3` labels from `(hasB, hasR, hasG)`. -/
def colorActive3 (hasB hasR hasG : Bool) : Fin 3 → Bool | 0 => hasB | 1 => hasR | 2 => hasG
@[simp] lemma colorActive3_zero (hasB hasR hasG : Bool) :
    colorActive3 hasB hasR hasG 0 = hasB := by rfl
@[simp] lemma colorActive3_one (hasB hasR hasG : Bool) :
    colorActive3 hasB hasR hasG 1 = hasR := by rfl
@[simp] lemma colorActive3_two (hasB hasR hasG : Bool) :
    colorActive3 hasB hasR hasG 2 = hasG := by rfl

/-- Tie-breaking rule: scans `π 0`, `π 1`, `π 2` in priority order and selects the first active
color from `(hasB, hasR, hasG)`, returning `.empty` if none is active. -/
def chooseColor3 (hasB hasR hasG : Bool) (π : Equiv.Perm (Fin 3)) : SiteColor3 :=
  if colorActive3 hasB hasR hasG (π 0) then fin3ToSiteColor3 (π 0)
  else if colorActive3 hasB hasR hasG (π 1) then fin3ToSiteColor3 (π 1)
  else if colorActive3 hasB hasR hasG (π 2) then fin3ToSiteColor3 (π 2)
  else .empty

lemma chooseColor3_def (hasB hasR hasG : Bool) (π : Equiv.Perm (Fin 3)) :
    chooseColor3 hasB hasR hasG π =
      if colorActive3 hasB hasR hasG (π 0) then fin3ToSiteColor3 (π 0)
      else if colorActive3 hasB hasR hasG (π 1) then fin3ToSiteColor3 (π 1)
      else if colorActive3 hasB hasR hasG (π 2) then fin3ToSiteColor3 (π 2)
      else .empty := by rfl

/-- Projection of a 3-color tie permutation to a 2-color coin: `true` iff `.red` (`1`) has
higher priority than `.blue` (`0`). -/
def perm3ToCoin (π : Equiv.Perm (Fin 3)) : Bool := decide (π.symm 1 < π.symm 0)

lemma perm3ToCoin_def (π : Equiv.Perm (Fin 3)) :
    perm3ToCoin π = decide (π.symm 1 < π.symm 0) := by rfl

private lemma perm_fin3_mem_cases (π : Equiv.Perm (Fin 3)) (k : Fin 3) :
    π 0 = k ∨ π 1 = k ∨ π 2 = k := by
  have hi : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases hi (π.symm k) with h | h | h
  · exact Or.inl (by simpa [h] using π.apply_symm_apply k)
  · exact Or.inr (Or.inl (by simpa [h] using π.apply_symm_apply k))
  · exact Or.inr (Or.inr (by simpa [h] using π.apply_symm_apply k))

@[simp] lemma chooseColor3_false_false_false (π : Equiv.Perm (Fin 3)) :
    chooseColor3 false false false π = .empty := by
  have h : ∀ i : Fin 3, colorActive3 false false false i = false := by decide
  rw [chooseColor3_def]; simp [h]

private lemma chooseColor3_singleton_active {hasB hasR hasG : Bool} (k : Fin 3)
    (hk : colorActive3 hasB hasR hasG k = true)
    (hother : ∀ j : Fin 3, j ≠ k → colorActive3 hasB hasR hasG j = false)
    (π : Equiv.Perm (Fin 3)) : chooseColor3 hasB hasR hasG π = fin3ToSiteColor3 k := by
  rw [chooseColor3_def]
  rcases perm_fin3_mem_cases π k with h0 | h1 | h2
  · simp [h0, hk]
  · have h0k : π 0 ≠ k := fun h ↦ absurd (π.injective (h.trans h1.symm)) (by decide)
    simp [hother (π 0) h0k, h1, hk]
  · have h0k : π 0 ≠ k := fun h ↦ absurd (π.injective (h.trans h2.symm)) (by decide)
    have h1k : π 1 ≠ k := fun h ↦ absurd (π.injective (h.trans h2.symm)) (by decide)
    simp [hother (π 0) h0k, hother (π 1) h1k, h2, hk]

@[simp] lemma chooseColor3_true_false_false (π : Equiv.Perm (Fin 3)) :
    chooseColor3 true false false π = .blue :=
  chooseColor3_singleton_active 0 rfl (fun j hj ↦ by fin_cases j <;> simp_all) π
@[simp] lemma chooseColor3_false_true_false (π : Equiv.Perm (Fin 3)) :
    chooseColor3 false true false π = .red :=
  chooseColor3_singleton_active 1 rfl (fun j hj ↦ by fin_cases j <;> simp_all) π
@[simp] lemma chooseColor3_false_false_true (π : Equiv.Perm (Fin 3)) :
    chooseColor3 false false true π = .green :=
  chooseColor3_singleton_active 2 rfl (fun j hj ↦ by fin_cases j <;> simp_all) π

@[simp] lemma chooseColor3_true_true_false (π : Equiv.Perm (Fin 3)) :
    chooseColor3 true true false π = if perm3ToCoin π then .red else .blue := by
  rw [chooseColor3_def, perm3ToCoin_def]
  have hsymm : ∀ i j : Fin 3, π i = j ↔ π.symm j = i :=
    fun i j ↦ ⟨fun h ↦ π.symm_apply_eq.mpr h.symm, fun h ↦ (π.symm_apply_eq.mp h).symm⟩
  match h0 : π 0 with
  | 0 => simp [(hsymm 0 0).mp h0]
  | 1 =>
    have hne : π.symm 0 ≠ 0 := fun h ↦ by
      have := (hsymm 0 0).mpr h; rw [h0] at this; exact absurd this (by decide)
    simp [(hsymm 0 1).mp h0, Fin.pos_of_ne_zero hne]
  | 2 =>
    have h12 : π 1 ≠ 2 := fun h ↦ absurd (π.injective (h.trans h0.symm)) (by decide)
    match h1 : π 1 with
    | 0 =>
      have h2 : π 2 = 1 := by rcases perm_fin3_mem_cases π 1 with ha | hb | hc <;> simp_all
      simp [(hsymm 1 0).mp h1, (hsymm 2 1).mp h2]
    | 1 =>
      have h2 : π 2 = 0 := by rcases perm_fin3_mem_cases π 0 with ha | hb | hc <;> simp_all
      simp [(hsymm 1 1).mp h1, (hsymm 2 0).mp h2]
    | 2 => exact absurd h1 h12

lemma chooseColor3_false_right (hasB hasR : Bool) (π : Equiv.Perm (Fin 3)) :
    chooseColor3 hasB hasR false π =
      if hasB then (if hasR then (if perm3ToCoin π then .red else .blue) else .blue)
      else if hasR then .red else .empty := by
  cases hasB <;> cases hasR <;> simp

lemma chooseColor3_eq_empty_iff {hasB hasR hasG : Bool} {π : Equiv.Perm (Fin 3)} :
    chooseColor3 hasB hasR hasG π = .empty ↔
      hasB = false ∧ hasR = false ∧ hasG = false := by
  refine ⟨fun h ↦ ?_, fun ⟨hb, hr, hg⟩ ↦ by subst hb hr hg; simp⟩
  rw [chooseColor3_def] at h
  split_ifs at h with h0 h1 h2
  · exact absurd h (fin3ToSiteColor3_ne_empty _)
  · exact absurd h (fin3ToSiteColor3_ne_empty _)
  · exact absurd h (fin3ToSiteColor3_ne_empty _)
  · have hf : ∀ k : Fin 3, colorActive3 hasB hasR hasG k = false := fun k ↦ by
      rcases perm_fin3_mem_cases π k with rfl | rfl | rfl
      · simp [h0]
      · simp [h1]
      · simp [h2]
    exact ⟨hf 0, hf 1, hf 2⟩

private lemma colorActive3_of_chooseColor3_eq {hasB hasR hasG : Bool} {π : Equiv.Perm (Fin 3)}
    {k : Fin 3} (h : chooseColor3 hasB hasR hasG π = fin3ToSiteColor3 k) :
    colorActive3 hasB hasR hasG k = true := by
  rw [chooseColor3_def] at h
  split_ifs at h with h0 h1 h2
  · rwa [← fin3ToSiteColor3_injective h]
  · rwa [← fin3ToSiteColor3_injective h]
  · rwa [← fin3ToSiteColor3_injective h]
  · exact absurd h.symm (fin3ToSiteColor3_ne_empty k)

lemma hasB_of_chooseColor3_eq_blue {hasB hasR hasG : Bool} {π : Equiv.Perm (Fin 3)}
    (h : chooseColor3 hasB hasR hasG π = .blue) : hasB = true :=
  colorActive3_of_chooseColor3_eq (k := 0) h

lemma hasR_of_chooseColor3_eq_red {hasB hasR hasG : Bool} {π : Equiv.Perm (Fin 3)}
    (h : chooseColor3 hasB hasR hasG π = .red) : hasR = true :=
  colorActive3_of_chooseColor3_eq (k := 1) h

lemma hasG_of_chooseColor3_eq_green {hasB hasR hasG : Bool} {π : Equiv.Perm (Fin 3)}
    (h : chooseColor3 hasB hasR hasG π = .green) : hasG = true :=
  colorActive3_of_chooseColor3_eq (k := 2) h

private lemma card_perm_fin3 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
  rw [Fintype.card_perm, Fintype.card_fin]; decide

private lemma chooseColor3_mul_swap {hasB hasR hasG : Bool} {a b : Fin 3}
    (hact : colorActive3 hasB hasR hasG a = colorActive3 hasB hasR hasG b)
    (π : Equiv.Perm (Fin 3)) :
    chooseColor3 hasB hasR hasG (Equiv.swap a b * π) =
      Equiv.swap (fin3ToSiteColor3 a) (fin3ToSiteColor3 b) (chooseColor3 hasB hasR hasG π) := by
  have hcol : ∀ i : Fin 3,
      colorActive3 hasB hasR hasG (Equiv.swap a b i) = colorActive3 hasB hasR hasG i := fun i ↦ by
    by_cases hia : i = a
    · subst hia; simp [hact]
    · by_cases hib : i = b
      · subst hib; simp [hact]
      · simp [Equiv.swap_apply_of_ne_of_ne hia hib]
  have hfin : ∀ i : Fin 3,
      fin3ToSiteColor3 (Equiv.swap a b i) =
        Equiv.swap (fin3ToSiteColor3 a) (fin3ToSiteColor3 b) (fin3ToSiteColor3 i) := fun i ↦ by
    by_cases hia : i = a
    · subst hia; simp
    · by_cases hib : i = b
      · subst hib; simp
      · rw [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ hia (fin3ToSiteColor3_injective h))
          (fun h ↦ hib (fin3ToSiteColor3_injective h))]
  have hemp : Equiv.swap (fin3ToSiteColor3 a) (fin3ToSiteColor3 b) .empty = .empty :=
    Equiv.swap_apply_of_ne_of_ne (fin3ToSiteColor3_ne_empty a).symm
      (fin3ToSiteColor3_ne_empty b).symm
  simp only [chooseColor3_def, Equiv.Perm.mul_apply, hcol, hfin]
  split_ifs <;> [rfl; rfl; rfl; exact hemp.symm]

private lemma card_perm3_equiv {hasB hasR hasG : Bool} {a b : Fin 3}
    (hact : colorActive3 hasB hasR hasG a = colorActive3 hasB hasR hasG b) :
    Fintype.card {π : Equiv.Perm (Fin 3) | chooseColor3 hasB hasR hasG π = fin3ToSiteColor3 a} =
      Fintype.card {π : Equiv.Perm (Fin 3) |
        chooseColor3 hasB hasR hasG π = fin3ToSiteColor3 b} := by
  classical
  refine Fintype.card_congr
    { toFun := fun ⟨π, hπ⟩ ↦ ⟨Equiv.swap a b * π, by
        simpa [chooseColor3_mul_swap hact π] using
          congrArg (Equiv.swap (fin3ToSiteColor3 a) (fin3ToSiteColor3 b)) hπ⟩
      invFun := fun ⟨π, hπ⟩ ↦ ⟨Equiv.swap a b * π, by
        have h := chooseColor3_mul_swap hact π
        rw [hπ, Equiv.swap_apply_right] at h; exact h⟩
      left_inv := fun ⟨π, _⟩ ↦ by ext i; simp
      right_inv := fun ⟨π, _⟩ ↦ by ext i; simp }

private lemma card_perm3_pair {hasB hasR hasG : Bool} {a b : Fin 3} (hab : a ≠ b)
    (hact : colorActive3 hasB hasR hasG a = colorActive3 hasB hasR hasG b)
    (hmem : ∀ π : Equiv.Perm (Fin 3),
      chooseColor3 hasB hasR hasG π = fin3ToSiteColor3 a ∨
      chooseColor3 hasB hasR hasG π = fin3ToSiteColor3 b) :
    Fintype.card
        {π : Equiv.Perm (Fin 3) | chooseColor3 hasB hasR hasG π = fin3ToSiteColor3 a} = 3 ∧
      Fintype.card {π : Equiv.Perm (Fin 3) |
        chooseColor3 hasB hasR hasG π = fin3ToSiteColor3 b} = 3 := by
  classical
  have hne : fin3ToSiteColor3 a ≠ fin3ToSiteColor3 b := fun h ↦ hab (fin3ToSiteColor3_injective h)
  have heq := card_perm3_equiv hact
  have hpart :
      Fintype.card {π : Equiv.Perm (Fin 3) | chooseColor3 hasB hasR hasG π = fin3ToSiteColor3 a} +
        Fintype.card {π : Equiv.Perm (Fin 3) |
          chooseColor3 hasB hasR hasG π = fin3ToSiteColor3 b} = 6 := by
    rw [← card_perm_fin3, ← Fintype.card_sum]; symm
    refine Fintype.card_congr
      { toFun := fun π ↦ if h : chooseColor3 hasB hasR hasG π = fin3ToSiteColor3 a
          then Sum.inl ⟨π, h⟩ else Sum.inr ⟨π, (hmem π).resolve_left h⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun π ↦ by dsimp only; split_ifs <;> rfl
        right_inv := by
          rintro (⟨π, h⟩ | ⟨π, h⟩) <;> dsimp only <;> split_ifs with h'
          · rfl
          · exact absurd h h'
          · exact absurd (h'.symm.trans h) hne
          · rfl }
  omega

private lemma chooseColor3_mem_triple {hasB hasR hasG : Bool}
    (ha : hasB = true ∨ hasR = true ∨ hasG = true) (π : Equiv.Perm (Fin 3)) :
    chooseColor3 hasB hasR hasG π = .blue ∨
    chooseColor3 hasB hasR hasG π = .red ∨
    chooseColor3 hasB hasR hasG π = .green := by
  have hne : chooseColor3 hasB hasR hasG π ≠ .empty := fun h ↦ by
    rcases chooseColor3_eq_empty_iff.mp h with ⟨rfl, rfl, rfl⟩; simp at ha
  cases hc : chooseColor3 hasB hasR hasG π <;> simp_all

lemma card_chooseColor3_true_true_false_blue :
    Fintype.card {π : Equiv.Perm (Fin 3) | chooseColor3 true true false π = .blue} = 3 := by
  refine (card_perm3_pair (hasB := true) (hasR := true) (hasG := false) (a := 0) (b := 1)
    (by decide) rfl fun π ↦ ?_).1
  rcases chooseColor3_mem_triple (hasB := true) (hasR := true) (hasG := false) (Or.inl rfl) π
    with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (hasG_of_chooseColor3_eq_green h) (by decide)

lemma card_chooseColor3_true_true_false_red :
    Fintype.card {π : Equiv.Perm (Fin 3) | chooseColor3 true true false π = .red} = 3 := by
  refine (card_perm3_pair (hasB := true) (hasR := true) (hasG := false) (a := 0) (b := 1)
    (by decide) rfl fun π ↦ ?_).2
  rcases chooseColor3_mem_triple (hasB := true) (hasR := true) (hasG := false) (Or.inl rfl) π
    with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (hasG_of_chooseColor3_eq_green h) (by decide)

lemma card_chooseColor3_true_false_true_blue :
    Fintype.card {π : Equiv.Perm (Fin 3) | chooseColor3 true false true π = .blue} = 3 := by
  refine (card_perm3_pair (hasB := true) (hasR := false) (hasG := true) (a := 0) (b := 2)
    (by decide) rfl fun π ↦ ?_).1
  rcases chooseColor3_mem_triple (hasB := true) (hasR := false) (hasG := true) (Or.inl rfl) π
    with h | h | h
  · exact Or.inl h
  · exact absurd (hasR_of_chooseColor3_eq_red h) (by decide)
  · exact Or.inr h

lemma card_chooseColor3_true_false_true_green :
    Fintype.card {π : Equiv.Perm (Fin 3) | chooseColor3 true false true π = .green} = 3 := by
  refine (card_perm3_pair (hasB := true) (hasR := false) (hasG := true) (a := 0) (b := 2)
    (by decide) rfl fun π ↦ ?_).2
  rcases chooseColor3_mem_triple (hasB := true) (hasR := false) (hasG := true) (Or.inl rfl) π
    with h | h | h
  · exact Or.inl h
  · exact absurd (hasR_of_chooseColor3_eq_red h) (by decide)
  · exact Or.inr h

lemma card_chooseColor3_false_true_true_red :
    Fintype.card {π : Equiv.Perm (Fin 3) | chooseColor3 false true true π = .red} = 3 := by
  refine (card_perm3_pair (hasB := false) (hasR := true) (hasG := true) (a := 1) (b := 2)
    (by decide) rfl fun π ↦ ?_).1
  rcases chooseColor3_mem_triple (hasB := false) (hasR := true) (hasG := true)
    (Or.inr (Or.inl rfl)) π with h | h | h
  · exact absurd (hasB_of_chooseColor3_eq_blue h) (by decide)
  · exact Or.inl h
  · exact Or.inr h

lemma card_chooseColor3_false_true_true_green :
    Fintype.card {π : Equiv.Perm (Fin 3) | chooseColor3 false true true π = .green} = 3 := by
  refine (card_perm3_pair (hasB := false) (hasR := true) (hasG := true) (a := 1) (b := 2)
    (by decide) rfl fun π ↦ ?_).2
  rcases chooseColor3_mem_triple (hasB := false) (hasR := true) (hasG := true)
    (Or.inr (Or.inl rfl)) π with h | h | h
  · exact absurd (hasB_of_chooseColor3_eq_blue h) (by decide)
  · exact Or.inl h
  · exact Or.inr h

private lemma card_chooseColor3_true_true_true_all :
    Fintype.card {π : Equiv.Perm (Fin 3) | chooseColor3 true true true π = .blue} = 2 ∧
    Fintype.card {π : Equiv.Perm (Fin 3) | chooseColor3 true true true π = .red} = 2 ∧
    Fintype.card {π : Equiv.Perm (Fin 3) | chooseColor3 true true true π = .green} = 2 := by
  classical
  have heq01 := card_perm3_equiv (hasB := true) (hasR := true) (hasG := true)
    (a := 0) (b := 1) rfl
  have heq02 := card_perm3_equiv (hasB := true) (hasR := true) (hasG := true)
    (a := 0) (b := 2) rfl
  have hsum :
      Fintype.card {π : Equiv.Perm (Fin 3) | chooseColor3 true true true π = .blue} +
      Fintype.card {π : Equiv.Perm (Fin 3) | chooseColor3 true true true π = .red} +
      Fintype.card {π : Equiv.Perm (Fin 3) | chooseColor3 true true true π = .green} = 6 := by
    rw [← card_perm_fin3, add_assoc, ← Fintype.card_sum, ← Fintype.card_sum]; symm
    refine Fintype.card_congr
      { toFun := fun π ↦
          if hb : chooseColor3 true true true π = .blue then Sum.inl ⟨π, hb⟩
          else if hr : chooseColor3 true true true π = .red then Sum.inr (Sum.inl ⟨π, hr⟩)
          else Sum.inr (Sum.inr ⟨π,
            (chooseColor3_mem_triple (Or.inl rfl) π).resolve_left hb |>.resolve_left hr⟩)
        invFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
        left_inv := fun π ↦ by dsimp only; split_ifs <;> rfl
        right_inv := by
          rintro (⟨π, h⟩ | ⟨π, h⟩ | ⟨π, h⟩) <;> dsimp only [Sum.elim] <;> split_ifs with hb hr
          · rfl
          · exact absurd h hb
          · exact absurd h hb
          · exact absurd (h.symm.trans hb) (by decide)
          · rfl
          · exact absurd h hr
          · exact absurd (h.symm.trans hb) (by decide)
          · exact absurd (h.symm.trans hr) (by decide)
          · rfl }
  simp only [fin3ToSiteColor3_zero, fin3ToSiteColor3_one, fin3ToSiteColor3_two] at heq01 heq02
  omega

lemma card_chooseColor3_true_true_true_blue :
    Fintype.card {π : Equiv.Perm (Fin 3) | chooseColor3 true true true π = .blue} = 2 :=
  card_chooseColor3_true_true_true_all.1
lemma card_chooseColor3_true_true_true_red :
    Fintype.card {π : Equiv.Perm (Fin 3) | chooseColor3 true true true π = .red} = 2 :=
  card_chooseColor3_true_true_true_all.2.1
lemma card_chooseColor3_true_true_true_green :
    Fintype.card {π : Equiv.Perm (Fin 3) | chooseColor3 true true true π = .green} = 2 :=
  card_chooseColor3_true_true_true_all.2.2

lemma card_perm3ToCoin_true :
    Fintype.card {π : Equiv.Perm (Fin 3) | perm3ToCoin π = true} = 3 := by
  classical
  have hEq : {π : Equiv.Perm (Fin 3) | perm3ToCoin π = true} =
      {π : Equiv.Perm (Fin 3) | chooseColor3 true true false π = .red} := by
    ext π; simp [chooseColor3_true_true_false]
  exact (Fintype.card_congr ⟨fun ⟨π, h⟩ ↦ ⟨π, hEq ▸ h⟩, fun ⟨π, h⟩ ↦ ⟨π, hEq.symm ▸ h⟩,
    fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩).trans card_chooseColor3_true_true_false_red

lemma card_perm3ToCoin_false :
    Fintype.card {π : Equiv.Perm (Fin 3) | perm3ToCoin π = false} = 3 := by
  classical
  have hEq : {π : Equiv.Perm (Fin 3) | perm3ToCoin π = false} =
      {π : Equiv.Perm (Fin 3) | chooseColor3 true true false π = .blue} := by
    ext π; simp [chooseColor3_true_true_false]
  exact (Fintype.card_congr ⟨fun ⟨π, h⟩ ↦ ⟨π, hEq ▸ h⟩, fun ⟨π, h⟩ ↦ ⟨π, hEq.symm ▸ h⟩,
    fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩).trans card_chooseColor3_true_true_false_blue

end SiteColor3AndTies

section GrowthDynamics3

/-- Discrete measurable space structure on `SiteColor3`. -/
instance : MeasurableSpace SiteColor3 := ⊤
/-- Every singleton in `SiteColor3` is measurable. -/
instance : MeasurableSingletonClass SiteColor3 := ⟨fun _ ↦ trivial⟩
/-- Every subset of `SiteColor3` is measurable. -/
instance : DiscreteMeasurableSpace SiteColor3 := ⟨fun _ ↦ trivial⟩

/-- Scoped discrete measurable space structure on `Equiv.Perm (Fin 3)`. -/
scoped instance instMeasurableSpacePermFin3 : MeasurableSpace (Equiv.Perm (Fin 3)) := ⊤
/-- Every singleton in `Equiv.Perm (Fin 3)` is measurable. -/
scoped instance instMeasurableSingletonClassPermFin3 :
    MeasurableSingletonClass (Equiv.Perm (Fin 3)) := ⟨fun _ ↦ trivial⟩
/-- Every subset of `Equiv.Perm (Fin 3)` is measurable. -/
scoped instance instDiscreteMeasurableSpacePermFin3 :
    DiscreteMeasurableSpace (Equiv.Perm (Fin 3)) := ⟨fun _ ↦ trivial⟩

/-- Single-step deterministic 3-color update rule (`r = 1`) at site `x`. -/
def growthTick3 (B R G : Finset (ℤ × ℤ)) (tie : ℤ × ℤ → Equiv.Perm (Fin 3))
    (σ : ℤ × ℤ → SiteColor3) (x : ℤ × ℤ) : SiteColor3 :=
  if σ x ≠ .empty then σ x
  else chooseColor3 (decide (∃ b ∈ B, σ (x + b) = .blue))
    (decide (∃ u ∈ R, σ (x + u) = .red)) (decide (∃ g ∈ G, σ (x + g) = .green)) (tie x)

lemma growthTick3_def (B R G : Finset (ℤ × ℤ)) (tie : ℤ × ℤ → Equiv.Perm (Fin 3))
    (σ : ℤ × ℤ → SiteColor3) (x : ℤ × ℤ) :
    growthTick3 B R G tie σ x =
      if σ x ≠ .empty then σ x
      else chooseColor3 (decide (∃ b ∈ B, σ (x + b) = .blue))
        (decide (∃ u ∈ R, σ (x + u) = .red))
        (decide (∃ g ∈ G, σ (x + g) = .green)) (tie x) := by rfl

lemma growthTick3_of_ne_empty {B R G : Finset (ℤ × ℤ)} {tie : ℤ × ℤ → Equiv.Perm (Fin 3)}
    {σ : ℤ × ℤ → SiteColor3} {x : ℤ × ℤ} (hx : σ x ≠ .empty) :
    growthTick3 B R G tie σ x = σ x := by
  rw [growthTick3_def, ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
@[simp] lemma growthTick3_of_blue {B R G : Finset (ℤ × ℤ)} {tie : ℤ × ℤ → Equiv.Perm (Fin 3)}
    {σ : ℤ × ℤ → SiteColor3} {x : ℤ × ℤ} (hx : σ x = .blue) :
    growthTick3 B R G tie σ x = .blue := by rw [growthTick3_of_ne_empty (by simp [hx]), hx]
@[simp] lemma growthTick3_of_red {B R G : Finset (ℤ × ℤ)} {tie : ℤ × ℤ → Equiv.Perm (Fin 3)}
    {σ : ℤ × ℤ → SiteColor3} {x : ℤ × ℤ} (hx : σ x = .red) :
    growthTick3 B R G tie σ x = .red := by rw [growthTick3_of_ne_empty (by simp [hx]), hx]
@[simp] lemma growthTick3_of_green {B R G : Finset (ℤ × ℤ)} {tie : ℤ × ℤ → Equiv.Perm (Fin 3)}
    {σ : ℤ × ℤ → SiteColor3} {x : ℤ × ℤ} (hx : σ x = .green) :
    growthTick3 B R G tie σ x = .green := by rw [growthTick3_of_ne_empty (by simp [hx]), hx]

lemma growthTick3_of_empty {B R G : Finset (ℤ × ℤ)} {tie : ℤ × ℤ → Equiv.Perm (Fin 3)}
    {σ : ℤ × ℤ → SiteColor3} {x : ℤ × ℤ} (hx : σ x = .empty) :
    growthTick3 B R G tie σ x =
      chooseColor3 (decide (∃ b ∈ B, σ (x + b) = .blue))
        (decide (∃ u ∈ R, σ (x + u) = .red))
        (decide (∃ g ∈ G, σ (x + g) = .green)) (tie x) := by
  rw [growthTick3_def, ite_eq_right_iff.mpr (fun h ↦ absurd hx h)]

lemma growthTick3_eq_empty_iff {B R G : Finset (ℤ × ℤ)} {tie : ℤ × ℤ → Equiv.Perm (Fin 3)}
    {σ : ℤ × ℤ → SiteColor3} {x : ℤ × ℤ} :
    growthTick3 B R G tie σ x = .empty ↔
      σ x = .empty ∧ (∀ b ∈ B, σ (x + b) ≠ .blue) ∧
        (∀ u ∈ R, σ (x + u) ≠ .red) ∧ (∀ g ∈ G, σ (x + g) ≠ .green) := by
  cases hx : σ x
  · simp [growthTick3_of_blue hx]
  · rw [growthTick3_of_empty hx, chooseColor3_eq_empty_iff]; simp [decide_eq_false_iff_not]
  · simp [growthTick3_of_red hx]
  · simp [growthTick3_of_green hx]

lemma growthTick3_eq_green_imp {B R G : Finset (ℤ × ℤ)} {tie : ℤ × ℤ → Equiv.Perm (Fin 3)}
    {σ : ℤ × ℤ → SiteColor3} {x : ℤ × ℤ} (h : growthTick3 B R G tie σ x = .green) :
    σ x = .green ∨ (σ x = .empty ∧ ∃ g ∈ G, σ (x + g) = .green) := by
  cases hx : σ x
  · rw [growthTick3_of_blue hx] at h; cases h
  · rw [growthTick3_of_empty hx] at h
    exact Or.inr ⟨rfl, of_decide_eq_true (hasG_of_chooseColor3_eq_green h)⟩
  · rw [growthTick3_of_red hx] at h; cases h
  · exact Or.inl rfl

/-- Discrete-time 3-color growth configuration `stateAt3 B R G ω tie t`. -/
def stateAt3 (B R G : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor3)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) : ℕ → ℤ × ℤ → SiteColor3
  | 0 => ω
  | t + 1 => growthTick3 B R G tie (stateAt3 B R G ω tie t)

lemma stateAt3_def (B R G : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor3)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) :
    stateAt3 B R G ω tie 0 = ω ∧
      ∀ t : ℕ, stateAt3 B R G ω tie (t + 1) = growthTick3 B R G tie (stateAt3 B R G ω tie t) := by
  exact ⟨rfl, fun _ ↦ rfl⟩
@[simp] lemma stateAt3_zero (B R G : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor3)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) : stateAt3 B R G ω tie 0 = ω := by rfl
@[simp] lemma stateAt3_succ (B R G : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor3)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) (t : ℕ) :
    stateAt3 B R G ω tie (t + 1) = growthTick3 B R G tie (stateAt3 B R G ω tie t) := by rfl

/-- Nonempty sites remain permanently frozen for all later discrete times `t ≥ s`. -/
theorem stateAt3_mono_time {B R G : Finset (ℤ × ℤ)} {ω : ℤ × ℤ → SiteColor3}
    {tie : ℤ × ℤ → Equiv.Perm (Fin 3)} {s t : ℕ} (hst : s ≤ t) {x : ℤ × ℤ}
    (hne : stateAt3 B R G ω tie s x ≠ .empty) :
    stateAt3 B R G ω tie t x = stateAt3 B R G ω tie s x := by
  induction t with
  | zero => have hs : s = 0 := Nat.eq_zero_of_le_zero hst; subst hs; rfl
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hst with rfl | hlt
    · rfl
    · have ihk := ih (Nat.lt_succ_iff.mp hlt)
      rw [stateAt3_succ, growthTick3_of_ne_empty (ihk.symm ▸ hne), ihk]

/-- Site `x` is eventually blue in the 3-color model. -/
def eventuallyBlue3 (B R G : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor3)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) (x : ℤ × ℤ) : Prop :=
  ∃ t : ℕ, stateAt3 B R G ω tie t x = .blue
/-- Site `x` is eventually red in the 3-color model. -/
def eventuallyRed3 (B R G : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor3)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) (x : ℤ × ℤ) : Prop :=
  ∃ t : ℕ, stateAt3 B R G ω tie t x = .red
/-- Site `x` is eventually green in the 3-color model. -/
def eventuallyGreen3 (B R G : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor3)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) (x : ℤ × ℤ) : Prop :=
  ∃ t : ℕ, stateAt3 B R G ω tie t x = .green
/-- Site `x` remains empty for all time `t : ℕ` in the 3-color model. -/
def foreverEmpty3 (B R G : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor3)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) (x : ℤ × ℤ) : Prop :=
  ∀ t : ℕ, stateAt3 B R G ω tie t x = .empty
/-- Site `x` is eventually nonempty in the 3-color model. -/
def eventuallyNonempty3 (B R G : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor3)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) (x : ℤ × ℤ) : Prop :=
  ∃ t : ℕ, stateAt3 B R G ω tie t x ≠ .empty

lemma eventuallyBlue3_def (B R G : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor3)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) (x : ℤ × ℤ) :
    eventuallyBlue3 B R G ω tie x ↔ ∃ t : ℕ, stateAt3 B R G ω tie t x = .blue := by rfl
lemma eventuallyRed3_def (B R G : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor3)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) (x : ℤ × ℤ) :
    eventuallyRed3 B R G ω tie x ↔ ∃ t : ℕ, stateAt3 B R G ω tie t x = .red := by rfl
lemma eventuallyGreen3_def (B R G : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor3)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) (x : ℤ × ℤ) :
    eventuallyGreen3 B R G ω tie x ↔ ∃ t : ℕ, stateAt3 B R G ω tie t x = .green := by rfl
lemma foreverEmpty3_def (B R G : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor3)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) (x : ℤ × ℤ) :
    foreverEmpty3 B R G ω tie x ↔ ∀ t : ℕ, stateAt3 B R G ω tie t x = .empty := by rfl
lemma eventuallyNonempty3_def (B R G : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor3)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) (x : ℤ × ℤ) :
    eventuallyNonempty3 B R G ω tie x ↔ ∃ t : ℕ, stateAt3 B R G ω tie t x ≠ .empty := by rfl

lemma foreverEmpty3_iff_not_eventuallyNonempty3 (B R G : Finset (ℤ × ℤ))
    (ω : ℤ × ℤ → SiteColor3) (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) (x : ℤ × ℤ) :
    foreverEmpty3 B R G ω tie x ↔ ¬ eventuallyNonempty3 B R G ω tie x := by
  simp [foreverEmpty3_def, eventuallyNonempty3_def]

lemma eventuallyNonempty3_iff_or (B R G : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor3)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) (x : ℤ × ℤ) :
    eventuallyNonempty3 B R G ω tie x ↔
      eventuallyBlue3 B R G ω tie x ∨ eventuallyRed3 B R G ω tie x ∨
        eventuallyGreen3 B R G ω tie x := by
  refine ⟨fun ⟨t, ht⟩ ↦ ?_, ?_⟩
  · cases hc : stateAt3 B R G ω tie t x
    · exact Or.inl ⟨t, hc⟩
    · exact absurd hc ht
    · exact Or.inr (Or.inl ⟨t, hc⟩)
    · exact Or.inr (Or.inr ⟨t, hc⟩)
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩) <;> exact ⟨t, by simp [ht]⟩

private lemma stateAt3_color_unique {B R G : Finset (ℤ × ℤ)} {ω : ℤ × ℤ → SiteColor3}
    {tie : ℤ × ℤ → Equiv.Perm (Fin 3)} {t₁ t₂ : ℕ} {x : ℤ × ℤ} {c₁ c₂ : SiteColor3}
    (hc₁ : c₁ ≠ .empty) (hc₂ : c₂ ≠ .empty)
    (h1 : stateAt3 B R G ω tie t₁ x = c₁) (h2 : stateAt3 B R G ω tie t₂ x = c₂) : c₁ = c₂ := by
  have hm1 := stateAt3_mono_time (le_max_left t₁ t₂) (by rw [h1]; exact hc₁)
  have hm2 := stateAt3_mono_time (le_max_right t₁ t₂) (by rw [h2]; exact hc₂)
  rw [h1] at hm1; rw [h2] at hm2; exact hm1.symm.trans hm2

lemma not_eventuallyBlue3_and_eventuallyGreen3 {B R G : Finset (ℤ × ℤ)}
    {ω : ℤ × ℤ → SiteColor3} {tie : ℤ × ℤ → Equiv.Perm (Fin 3)} {x : ℤ × ℤ} :
    ¬ (eventuallyBlue3 B R G ω tie x ∧ eventuallyGreen3 B R G ω tie x) := by
  rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  exact absurd (stateAt3_color_unique (by decide) (by decide) h1 h2) (by decide)

lemma not_eventuallyRed3_and_eventuallyGreen3 {B R G : Finset (ℤ × ℤ)}
    {ω : ℤ × ℤ → SiteColor3} {tie : ℤ × ℤ → Equiv.Perm (Fin 3)} {x : ℤ × ℤ} :
    ¬ (eventuallyRed3 B R G ω tie x ∧ eventuallyGreen3 B R G ω tie x) := by
  rintro ⟨⟨_, h1⟩, ⟨_, h2⟩⟩
  exact absurd (stateAt3_color_unique (by decide) (by decide) h1 h2) (by decide)

/-- Maximum `ℓ∞` coordinate radius of a finite lattice neighborhood `S : Finset (ℤ × ℤ)`. -/
def maxBound (S : Finset (ℤ × ℤ)) : ℕ := S.sup fun v ↦ max v.1.natAbs v.2.natAbs
lemma maxBound_def (S : Finset (ℤ × ℤ)) :
    maxBound S = S.sup fun v ↦ max v.1.natAbs v.2.natAbs := by rfl
lemma maxBound_le_iff {S : Finset (ℤ × ℤ)} {M : ℕ} :
    maxBound S ≤ M ↔ ∀ v ∈ S, v.1.natAbs ≤ M ∧ v.2.natAbs ≤ M := by
  simp [maxBound_def, Finset.sup_le_iff, max_le_iff]
lemma subset_rectBox_maxBound (S : Finset (ℤ × ℤ)) :
    S ⊆ rectBox (-(maxBound S : ℤ)) (maxBound S) (-(maxBound S : ℤ)) (maxBound S) := by
  intro v hv; have hle := maxBound_le_iff.mp le_rfl v hv; rw [mem_rectBox_iff]; omega

/-- Speed-of-light box locality for `stateAt3` under explicit coordinate bounds `dx, dy`. -/
lemma stateAt3_eqOn_rectBox_of_bounds {B R G : Finset (ℤ × ℤ)} {dx dy : ℕ}
    (hBRG : B ∪ R ∪ G ⊆ rectBox (-(dx : ℤ)) dx (-(dy : ℤ)) dy)
    {ω₁ ω₂ : ℤ × ℤ → SiteColor3} {tie₁ tie₂ : ℤ × ℤ → Equiv.Perm (Fin 3)} :
    ∀ (t : ℕ) (xLo xHi yLo yHi : ℤ),
      (∀ z ∈ rectBox (xLo - ((t * dx : ℕ) : ℤ)) (xHi + ((t * dx : ℕ) : ℤ))
          (yLo - ((t * dy : ℕ) : ℤ)) (yHi + ((t * dy : ℕ) : ℤ)),
        ω₁ z = ω₂ z ∧ tie₁ z = tie₂ z) →
      ∀ x ∈ rectBox xLo xHi yLo yHi,
        stateAt3 B R G ω₁ tie₁ t x = stateAt3 B R G ω₂ tie₂ t x
  | 0, xLo, xHi, yLo, yHi, hagree, x, hx => by
    simpa [stateAt3_zero] using (hagree x (by simpa using hx)).1
  | t + 1, xLo, xHi, yLo, yHi, hagree, x, hx => by
    have ih := stateAt3_eqOn_rectBox_of_bounds hBRG t (xLo - (dx : ℤ)) (xHi + (dx : ℤ))
      (yLo - (dy : ℤ)) (yHi + (dy : ℤ)) fun z hz ↦ hagree z (by
        rw [mem_rectBox_iff] at hz ⊢; simp only [Nat.add_one_mul, Nat.cast_add] at hz ⊢; omega)
    have hstep : stateAt3 B R G ω₁ tie₁ t x = stateAt3 B R G ω₂ tie₂ t x :=
      ih x (rectBox_subset_rectBox (by omega) (by omega) (by omega) (by omega) hx)
    have hxm := mem_rectBox_iff.mp hx
    have hxt : tie₁ x = tie₂ x := (hagree x (rectBox_subset_rectBox (by omega) (by omega)
      (by omega) (by omega) hx)).2
    have hB : (∃ b ∈ B, stateAt3 B R G ω₁ tie₁ t (x + b) = .blue) ↔
        (∃ b ∈ B, stateAt3 B R G ω₂ tie₂ t (x + b) = .blue) :=
      exists_congr fun b ↦ and_congr_right fun hb ↦ by
        have hbm := mem_rectBox_iff.mp
          (hBRG (Finset.mem_union_left G (Finset.mem_union_left R hb)))
        rw [ih (x + b) (by rw [mem_rectBox_iff]; simp; omega)]
    have hR : (∃ u ∈ R, stateAt3 B R G ω₁ tie₁ t (x + u) = .red) ↔
        (∃ u ∈ R, stateAt3 B R G ω₂ tie₂ t (x + u) = .red) :=
      exists_congr fun u ↦ and_congr_right fun hu ↦ by
        have hum := mem_rectBox_iff.mp
          (hBRG (Finset.mem_union_left G (Finset.mem_union_right B hu)))
        rw [ih (x + u) (by rw [mem_rectBox_iff]; simp; omega)]
    have hG : (∃ g ∈ G, stateAt3 B R G ω₁ tie₁ t (x + g) = .green) ↔
        (∃ g ∈ G, stateAt3 B R G ω₂ tie₂ t (x + g) = .green) :=
      exists_congr fun g ↦ and_congr_right fun hg ↦ by
        have hgm := mem_rectBox_iff.mp (hBRG (Finset.mem_union_right _ hg))
        rw [ih (x + g) (by rw [mem_rectBox_iff]; simp; omega)]
    simp only [stateAt3_succ, growthTick3_def, hstep, hxt, hB, hR, hG]

/-- Speed-of-light box locality on `rectBox xLo xHi yLo yHi` for `stateAt3` at step `t` with
radius `t * maxBound (B ∪ R ∪ G)`. -/
theorem stateAt3_eqOn_rectBox_of_agree (B R G : Finset (ℤ × ℤ))
    {ω₁ ω₂ : ℤ × ℤ → SiteColor3} {tie₁ tie₂ : ℤ × ℤ → Equiv.Perm (Fin 3)}
    {t : ℕ} {xLo xHi yLo yHi : ℤ}
    (hagree : ∀ z ∈ rectBox (xLo - ((t * maxBound (B ∪ R ∪ G) : ℕ) : ℤ))
        (xHi + ((t * maxBound (B ∪ R ∪ G) : ℕ) : ℤ))
        (yLo - ((t * maxBound (B ∪ R ∪ G) : ℕ) : ℤ))
        (yHi + ((t * maxBound (B ∪ R ∪ G) : ℕ) : ℤ)),
      ω₁ z = ω₂ z ∧ tie₁ z = tie₂ z) :
    ∀ x ∈ rectBox xLo xHi yLo yHi,
      stateAt3 B R G ω₁ tie₁ t x = stateAt3 B R G ω₂ tie₂ t x :=
  stateAt3_eqOn_rectBox_of_bounds (subset_rectBox_maxBound (B ∪ R ∪ G)) t xLo xHi yLo yHi hagree

/-- Pointwise speed-of-light box locality around a single site `x` for `stateAt3`. -/
theorem stateAt3_eq_of_agree_on_box (B R G : Finset (ℤ × ℤ))
    {ω₁ ω₂ : ℤ × ℤ → SiteColor3} {tie₁ tie₂ : ℤ × ℤ → Equiv.Perm (Fin 3)}
    {t : ℕ} {x : ℤ × ℤ}
    (hagree : ∀ z ∈ rectBox (x.1 - ((t * maxBound (B ∪ R ∪ G) : ℕ) : ℤ))
        (x.1 + ((t * maxBound (B ∪ R ∪ G) : ℕ) : ℤ))
        (x.2 - ((t * maxBound (B ∪ R ∪ G) : ℕ) : ℤ))
        (x.2 + ((t * maxBound (B ∪ R ∪ G) : ℕ) : ℤ)),
      ω₁ z = ω₂ z ∧ tie₁ z = tie₂ z) :
    stateAt3 B R G ω₁ tie₁ t x = stateAt3 B R G ω₂ tie₂ t x :=
  stateAt3_eqOn_rectBox_of_agree B R G hagree x (by rw [mem_rectBox_iff]; omega)

/-- Lattice translation equivariance of `stateAt3`. -/
theorem stateAt3_translate (B R G : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor3)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) (v : ℤ × ℤ) :
    ∀ (t : ℕ) (x : ℤ × ℤ),
      stateAt3 B R G (fun z ↦ ω (z + v)) (fun z ↦ tie (z + v)) t x =
        stateAt3 B R G ω tie t (x + v)
  | 0, _ => rfl
  | t + 1, x => by
    have ih := stateAt3_translate B R G ω tie v t
    simp only [stateAt3_succ, growthTick3_def, ih, add_right_comm]

lemma eventuallyBlue3_translate_iff (B R G : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor3)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) (v x : ℤ × ℤ) :
    eventuallyBlue3 B R G (fun z ↦ ω (z + v)) (fun z ↦ tie (z + v)) x ↔
      eventuallyBlue3 B R G ω tie (x + v) := by
  simp only [eventuallyBlue3_def, stateAt3_translate]
lemma eventuallyRed3_translate_iff (B R G : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor3)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) (v x : ℤ × ℤ) :
    eventuallyRed3 B R G (fun z ↦ ω (z + v)) (fun z ↦ tie (z + v)) x ↔
      eventuallyRed3 B R G ω tie (x + v) := by
  simp only [eventuallyRed3_def, stateAt3_translate]
lemma eventuallyGreen3_translate_iff (B R G : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor3)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) (v x : ℤ × ℤ) :
    eventuallyGreen3 B R G (fun z ↦ ω (z + v)) (fun z ↦ tie (z + v)) x ↔
      eventuallyGreen3 B R G ω tie (x + v) := by
  simp only [eventuallyGreen3_def, stateAt3_translate]
lemma foreverEmpty3_translate_iff (B R G : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor3)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) (v x : ℤ × ℤ) :
    foreverEmpty3 B R G (fun z ↦ ω (z + v)) (fun z ↦ tie (z + v)) x ↔
      foreverEmpty3 B R G ω tie (x + v) := by
  simp only [foreverEmpty3_def, stateAt3_translate]
lemma eventuallyNonempty3_translate_iff (B R G : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor3)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) (v x : ℤ × ℤ) :
    eventuallyNonempty3 B R G (fun z ↦ ω (z + v)) (fun z ↦ tie (z + v)) x ↔
      eventuallyNonempty3 B R G ω tie (x + v) := by
  simp only [eventuallyNonempty3_def, stateAt3_translate]

private lemma measurable_of_factors_finset3 (S : Finset (ℤ × ℤ))
    {f : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) → SiteColor3}
    (hf : ∃ g : (↥S → SiteColor3 × Equiv.Perm (Fin 3)) → SiteColor3,
      ∀ p, f p = g (fun z ↦ (p.1 z.1, p.2 z.1))) : Measurable f := by
  rcases hf with ⟨g, hg⟩
  rw [show f = g ∘ fun p (z : ↥S) ↦ (p.1 z.1, p.2 z.1) from funext hg]
  have hg_m : Measurable g := fun s _ ↦ (Set.toFinite (g ⁻¹' s)).countable.measurableSet
  exact hg_m.comp (measurable_pi_iff.mpr fun (z : ↥S) ↦
    ((measurable_pi_apply z.1).comp measurable_fst).prodMk
      ((measurable_pi_apply z.1).comp measurable_snd))

/-- Time-`t` site color `(ω, tie) ↦ stateAt3 B R G ω tie t x` is measurable. -/
theorem measurable_stateAt3 (B R G : Finset (ℤ × ℤ)) (t : ℕ) (x : ℤ × ℤ) :
    Measurable fun p : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) ↦
      stateAt3 B R G p.1 p.2 t x := by
  classical
  let rad : ℤ := ((t * maxBound (B ∪ R ∪ G) : ℕ) : ℤ)
  let S := rectBox (x.1 - rad) (x.1 + rad) (x.2 - rad) (x.2 + rad)
  refine measurable_of_factors_finset3 S ⟨fun q ↦ stateAt3 B R G
    (fun z ↦ if h : z ∈ S then (q ⟨z, h⟩).1 else .empty)
    (fun z ↦ if h : z ∈ S then (q ⟨z, h⟩).2 else 1) t x, fun p ↦ ?_⟩
  exact stateAt3_eq_of_agree_on_box B R G fun z hz ↦ by
    have hz' : z ∈ S := hz; exact ⟨by simp [hz'], by simp [hz']⟩

lemma measurableSet_stateAt3_eq (B R G : Finset (ℤ × ℤ)) (t : ℕ) (x : ℤ × ℤ) (c : SiteColor3) :
    MeasurableSet {p : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) |
      stateAt3 B R G p.1 p.2 t x = c} :=
  (measurableSet_singleton c).preimage (measurable_stateAt3 B R G t x)

lemma measurableSet_eventuallyBlue3 (B R G : Finset (ℤ × ℤ)) (x : ℤ × ℤ) :
    MeasurableSet {p : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) |
      eventuallyBlue3 B R G p.1 p.2 x} := by
  rw [show {p : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) |
      eventuallyBlue3 B R G p.1 p.2 x} =
      ⋃ t : ℕ, {p | stateAt3 B R G p.1 p.2 t x = .blue} by ext p; simp [eventuallyBlue3_def]]
  exact MeasurableSet.iUnion fun t ↦ measurableSet_stateAt3_eq B R G t x .blue

lemma measurableSet_eventuallyRed3 (B R G : Finset (ℤ × ℤ)) (x : ℤ × ℤ) :
    MeasurableSet {p : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) |
      eventuallyRed3 B R G p.1 p.2 x} := by
  rw [show {p : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) |
      eventuallyRed3 B R G p.1 p.2 x} =
      ⋃ t : ℕ, {p | stateAt3 B R G p.1 p.2 t x = .red} by ext p; simp [eventuallyRed3_def]]
  exact MeasurableSet.iUnion fun t ↦ measurableSet_stateAt3_eq B R G t x .red

lemma measurableSet_eventuallyGreen3 (B R G : Finset (ℤ × ℤ)) (x : ℤ × ℤ) :
    MeasurableSet {p : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) |
      eventuallyGreen3 B R G p.1 p.2 x} := by
  rw [show {p : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) |
      eventuallyGreen3 B R G p.1 p.2 x} =
      ⋃ t : ℕ, {p | stateAt3 B R G p.1 p.2 t x = .green} by ext p; simp [eventuallyGreen3_def]]
  exact MeasurableSet.iUnion fun t ↦ measurableSet_stateAt3_eq B R G t x .green

lemma measurableSet_eventuallyNonempty3 (B R G : Finset (ℤ × ℤ)) (x : ℤ × ℤ) :
    MeasurableSet {p : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) |
      eventuallyNonempty3 B R G p.1 p.2 x} := by
  rw [show {p : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) |
      eventuallyNonempty3 B R G p.1 p.2 x} =
      {p | eventuallyBlue3 B R G p.1 p.2 x} ∪ {p | eventuallyRed3 B R G p.1 p.2 x} ∪
        {p | eventuallyGreen3 B R G p.1 p.2 x} by
    ext p; simp [eventuallyNonempty3_iff_or, or_assoc]]
  exact ((measurableSet_eventuallyBlue3 B R G x).union
    (measurableSet_eventuallyRed3 B R G x)).union (measurableSet_eventuallyGreen3 B R G x)

lemma measurableSet_foreverEmpty3 (B R G : Finset (ℤ × ℤ)) (x : ℤ × ℤ) :
    MeasurableSet {p : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) |
      foreverEmpty3 B R G p.1 p.2 x} := by
  rw [show {p : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) |
      foreverEmpty3 B R G p.1 p.2 x} = {p | eventuallyNonempty3 B R G p.1 p.2 x}ᶜ by
    ext p; exact foreverEmpty3_iff_not_eventuallyNonempty3 B R G p.1 p.2 x]
  exact (measurableSet_eventuallyNonempty3 B R G x).compl

/-- Backward causal green chain of length `≤ t` in `G` whenever `stateAt3 B R G ω tie t x =
.green`. -/
theorem exists_color3_chain_of_stateAt3_eq_green {B R G : Finset (ℤ × ℤ)}
    {ω : ℤ × ℤ → SiteColor3} {tie : ℤ × ℤ → Equiv.Perm (Fin 3)} :
    ∀ (t : ℕ) (x : ℤ × ℤ), stateAt3 B R G ω tie t x = .green →
      ∃ (γ : List (ℤ × ℤ)) (hγ : γ ≠ []),
        ω (γ.head hγ) = .green ∧ γ.getLast hγ = x ∧
        γ.IsChain (fun u v ↦ u - v ∈ G) ∧ γ.length - 1 ≤ t ∧
        ∃ ts : Fin γ.length → ℕ,
          ts ⟨0, List.length_pos_iff_ne_nil.mpr hγ⟩ = 0 ∧ StrictMono ts ∧
          (∀ i : Fin γ.length, ts i ≤ t) ∧
          (∀ i : Fin γ.length, stateAt3 B R G ω tie (ts i) (γ[i]) = .green) ∧
          (∀ i : Fin γ.length, ∀ s : ℕ, s < ts i → stateAt3 B R G ω tie s (γ[i]) = .empty) ∧
          (∀ z ∈ γ, ∀ s : ℕ, stateAt3 B R G ω tie s z ≠ .blue ∧ stateAt3 B R G ω tie s z ≠ .red)
  | t, x, hx => by
    classical
    induction t using Nat.strong_induction_on generalizing x with
    | ind t ih =>
      have hex : ∃ m : ℕ, stateAt3 B R G ω tie m x = .green := ⟨t, hx⟩
      let k := Nat.find hex
      have hk_green : stateAt3 B R G ω tie k x = .green := Nat.find_spec hex
      have hk_le : k ≤ t := Nat.find_le hx
      have hx_nbr : ∀ s : ℕ,
          stateAt3 B R G ω tie s x ≠ .blue ∧ stateAt3 B R G ω tie s x ≠ .red := fun s ↦
        ⟨fun hb ↦ absurd (stateAt3_color_unique (by decide) (by decide) hb hk_green) (by decide),
         fun hr ↦ absurd (stateAt3_color_unique (by decide) (by decide) hr hk_green) (by decide)⟩
      rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
      · have hωx : ω x = .green := by simpa [hk0] using hk_green
        refine ⟨[x], List.cons_ne_nil x [], by simpa using hωx, by simp,
          List.isChain_singleton x, by simp, fun _ ↦ 0, rfl, ?_, fun _ ↦ Nat.zero_le t,
          fun _ ↦ by simpa using hωx, fun _ _ hs ↦ absurd hs (Nat.not_lt_zero _),
          fun z hz s ↦ by rw [List.mem_singleton] at hz; subst hz; exact hx_nbr s⟩
        intro i j hij
        have hi0 : i.1 < 1 := i.2
        have hj0 : j.1 < 1 := j.2
        have hij' : i.1 < j.1 := Fin.lt_def.mp hij
        omega
      · have hk1_ne : stateAt3 B R G ω tie (k - 1) x ≠ .green :=
          Nat.find_min hex (Nat.sub_lt hk_pos zero_lt_one)
        have hstep : growthTick3 B R G tie (stateAt3 B R G ω tie (k - 1)) x = .green := by
          rw [← stateAt3_succ, Nat.sub_add_cancel hk_pos]; exact hk_green
        rcases growthTick3_eq_green_imp hstep with h_prev | ⟨h_emp, g, hgG, hg_green⟩
        · exact absurd h_prev hk1_ne
        · obtain ⟨γ', hγ', hhead', hlast', hch', hlen', ts', ht0', htmono', htb', htgreen',
            htemp', hnbr'⟩ := ih (k - 1) (lt_of_lt_of_le (Nat.sub_lt hk_pos zero_lt_one) hk_le)
            (x + g) hg_green
          let γ := γ' ++ [x]
          have hγ : γ ≠ [] := List.append_ne_nil_of_right_ne_nil γ' (List.cons_ne_nil x [])
          let ts : Fin γ.length → ℕ :=
            fun i ↦ if hi : i.1 < γ'.length then ts' ⟨i.1, hi⟩ else k
          have hlen_pos : 0 < γ'.length := List.length_pos_iff_ne_nil.mpr hγ'
          have hγ_last : ∀ i : Fin γ.length, ¬ i.1 < γ'.length → γ[i] = x := fun i hi ↦ by
            have := i.2; simp only [γ, List.length_append, List.length_singleton] at this
            have hi_eq : i.1 = γ'.length := by omega
            change (γ' ++ [x])[i.1] = x; rw [List.getElem_append_right (by omega)]; simp [hi_eq]
          refine ⟨γ, hγ, ?_, ?_, ?_, ?_, ts, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simpa [γ, List.head_append_of_ne_nil hγ'] using hhead'
          · simp [γ]
          · rw [List.isChain_iff_getElem]; intro i hi
            have hi' : i + 1 < γ'.length + 1 := by simpa [γ] using hi
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi') with hlt | _
            · simpa [γ, List.getElem_append_left (Nat.lt_of_succ_lt hlt),
                List.getElem_append_left hlt] using (List.isChain_iff_getElem.mp hch') i hlt
            · have hi_lt : i < γ'.length := by omega
              rw [List.getElem_append_left hi_lt, List.getElem_append_right (by omega)]
              simp only [show i + 1 - γ'.length = 0 by omega, List.getElem_singleton]
              have hgl : γ'[i] = γ'.getLast hγ' := by rw [List.getLast_eq_getElem]; congr 1; omega
              rw [hgl, hlast']; simpa [add_sub_cancel_left] using hgG
          · have : γ.length = γ'.length + 1 := by simp [γ]
            omega
          · dsimp only [ts]; simp [hlen_pos, ht0']
          · intro i j hij; dsimp only [ts]
            have hij' : i.1 < j.1 := Fin.lt_def.mp hij
            by_cases hj : j.1 < γ'.length
            · simp only [lt_trans hij' hj, hj, ↓reduceDIte]
              exact htmono' (Fin.mk_lt_mk.mpr hij')
            · have := j.2; simp only [γ, List.length_append, List.length_singleton] at this
              have hi : i.1 < γ'.length := by omega
              simp only [hi, hj, ↓reduceDIte]
              exact lt_of_le_of_lt (htb' ⟨i.1, hi⟩) (Nat.sub_lt hk_pos zero_lt_one)
          · intro i; dsimp only [ts]; split_ifs with hi
            · exact le_trans (htb' ⟨i.1, hi⟩) (le_trans (Nat.sub_le k 1) hk_le)
            · exact hk_le
          · intro i; dsimp only [ts]; by_cases hi : i.1 < γ'.length
            · simp only [hi, ↓reduceDIte]; simpa [γ, List.getElem_append_left hi]
                using htgreen' ⟨i.1, hi⟩
            · simp only [hi, ↓reduceDIte, hγ_last i hi]; exact hk_green
          · intro i s hs_lt; dsimp only [ts] at hs_lt ⊢
            by_cases hi : i.1 < γ'.length
            · simp only [hi, ↓reduceDIte] at hs_lt ⊢
              simpa [γ, List.getElem_append_left hi] using htemp' ⟨i.1, hi⟩ s hs_lt
            · simp only [hi, ↓reduceDIte] at hs_lt ⊢; rw [hγ_last i hi]
              by_contra hne
              have hm := stateAt3_mono_time (Nat.le_sub_one_of_lt hs_lt) hne
              rw [h_emp] at hm; exact absurd hm.symm hne
          · intro z hz s; rcases List.mem_append.mp hz with hz' | hz_sing
            · exact hnbr' z hz' s
            · rw [List.mem_singleton] at hz_sing; subst hz_sing; exact hx_nbr s

end GrowthDynamics3

section ProductMeasures3

/-- Single-site initial law assigning `pb` to `.blue`, `pr` to `.red`, `pg` to `.green`, and
`1 - pb - pr - pg` to `.empty`. -/
noncomputable def siteColor3Law (pb pr pg : ℝ) : Measure SiteColor3 :=
  ENNReal.ofReal pb • Measure.dirac .blue + ENNReal.ofReal pr • Measure.dirac .red +
    ENNReal.ofReal pg • Measure.dirac .green +
    ENNReal.ofReal (1 - pb - pr - pg) • Measure.dirac .empty

lemma siteColor3Law_def (pb pr pg : ℝ) :
    siteColor3Law pb pr pg =
      ENNReal.ofReal pb • Measure.dirac .blue + ENNReal.ofReal pr • Measure.dirac .red +
        ENNReal.ofReal pg • Measure.dirac .green +
        ENNReal.ofReal (1 - pb - pr - pg) • Measure.dirac .empty := by rfl

@[simp] lemma siteColor3Law_blue (pb pr pg : ℝ) :
    siteColor3Law pb pr pg {.blue} = ENNReal.ofReal pb := by simp [siteColor3Law_def]
@[simp] lemma siteColor3Law_red (pb pr pg : ℝ) :
    siteColor3Law pb pr pg {.red} = ENNReal.ofReal pr := by simp [siteColor3Law_def]
@[simp] lemma siteColor3Law_green (pb pr pg : ℝ) :
    siteColor3Law pb pr pg {.green} = ENNReal.ofReal pg := by simp [siteColor3Law_def]
@[simp] lemma siteColor3Law_empty (pb pr pg : ℝ) :
    siteColor3Law pb pr pg {.empty} = ENNReal.ofReal (1 - pb - pr - pg) := by
  simp [siteColor3Law_def]

lemma ext_measure_siteColor3 {μ ν : Measure SiteColor3} (hb : μ {.blue} = ν {.blue})
    (hr : μ {.red} = ν {.red}) (hg : μ {.green} = ν {.green}) (he : μ {.empty} = ν {.empty}) :
    μ = ν := by
  classical
  ext s _
  have hs : s = ⋃ c ∈ s.toFinset, ({c} : Set SiteColor3) := by ext c; simp
  rw [hs, measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun c _ ↦ measurableSet_singleton c),
    measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun c _ ↦ measurableSet_singleton c)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_; cases c <;> simp [hb, hr, hg, he]

lemma siteColor3Law_univ {pb pr pg : ℝ} (hb : 0 ≤ pb) (hr : 0 ≤ pr) (hg : 0 ≤ pg)
    (hsum : pb + pr + pg ≤ 1) : siteColor3Law pb pr pg Set.univ = 1 := by
  rw [siteColor3Law_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hb hr, ← ENNReal.ofReal_add (add_nonneg hb hr) hg,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg hb hr) hg) (by linarith)]
  rw [show pb + pr + pg + (1 - pb - pr - pg) = 1 from by ring, ENNReal.ofReal_one]

lemma isProbabilityMeasure_siteColor3Law {pb pr pg : ℝ} (hb : 0 ≤ pb) (hr : 0 ≤ pr)
    (hg : 0 ≤ pg) (hsum : pb + pr + pg ≤ 1) : IsProbabilityMeasure (siteColor3Law pb pr pg) :=
  ⟨siteColor3Law_univ hb hr hg hsum⟩

/-- I.i.d. product measure on `ℤ × ℤ → SiteColor3` with marginals `siteColor3Law pb pr pg`. -/
noncomputable def initConfig3Measure (pb pr pg : ℝ) : Measure (ℤ × ℤ → SiteColor3) :=
  Measure.infinitePi fun _ ↦ siteColor3Law pb pr pg

lemma initConfig3Measure_def (pb pr pg : ℝ) :
    initConfig3Measure pb pr pg = Measure.infinitePi fun _ ↦ siteColor3Law pb pr pg := by rfl

lemma isProbabilityMeasure_initConfig3Measure {pb pr pg : ℝ} (hb : 0 ≤ pb) (hr : 0 ≤ pr)
    (hg : 0 ≤ pg) (hsum : pb + pr + pg ≤ 1) :
    IsProbabilityMeasure (initConfig3Measure pb pr pg) := by
  have := isProbabilityMeasure_siteColor3Law hb hr hg hsum
  rw [initConfig3Measure_def]; infer_instance

/-- Uniform probability measure on `Equiv.Perm (Fin 3)` assigning `1 / 6` to each element. -/
noncomputable def uniformPerm3Measure : Measure (Equiv.Perm (Fin 3)) :=
  ((6 : ℝ≥0∞)⁻¹) • Measure.count

lemma uniformPerm3Measure_def : uniformPerm3Measure = ((6 : ℝ≥0∞)⁻¹) • Measure.count := by rfl

@[simp] lemma uniformPerm3Measure_singleton (π : Equiv.Perm (Fin 3)) :
    uniformPerm3Measure {π} = (6 : ℝ≥0∞)⁻¹ := by
  rw [uniformPerm3Measure_def, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

lemma uniformPerm3Measure_apply (s : Set (Equiv.Perm (Fin 3))) :
    uniformPerm3Measure s = (s.ncard : ℝ≥0∞) * (6 : ℝ≥0∞)⁻¹ := by
  rw [uniformPerm3Measure_def, smul_apply, smul_eq_mul, mul_comm,
    Measure.count_apply_finite s (Set.toFinite s), Set.ncard_eq_toFinset_card s (Set.toFinite s)]

instance instIsProbabilityMeasureUniformPerm3Measure :
    IsProbabilityMeasure uniformPerm3Measure := by
  constructor
  rw [uniformPerm3Measure_apply, Set.ncard_univ, Nat.card_eq_fintype_card, card_perm_fin3,
    Nat.cast_ofNat, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

/-- I.i.d. uniform permutation tie-breaking field on `ℤ × ℤ → Equiv.Perm (Fin 3)`. -/
noncomputable def tiePerm3Measure : Measure (ℤ × ℤ → Equiv.Perm (Fin 3)) :=
  Measure.infinitePi fun _ ↦ uniformPerm3Measure

lemma tiePerm3Measure_def :
    tiePerm3Measure = Measure.infinitePi fun _ ↦ uniformPerm3Measure := by rfl

instance instIsProbabilityMeasureTiePerm3Measure : IsProbabilityMeasure tiePerm3Measure := by
  rw [tiePerm3Measure_def]; infer_instance

/-- Joint product probability measure `(initConfig3Measure pb pr pg).prod tiePerm3Measure`. -/
noncomputable def growth3Measure (pb pr pg : ℝ) :
    Measure ((ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3))) :=
  (initConfig3Measure pb pr pg).prod tiePerm3Measure

lemma growth3Measure_def (pb pr pg : ℝ) :
    growth3Measure pb pr pg = (initConfig3Measure pb pr pg).prod tiePerm3Measure := by rfl

lemma isProbabilityMeasure_growth3Measure {pb pr pg : ℝ} (hb : 0 ≤ pb) (hr : 0 ≤ pr)
    (hg : 0 ≤ pg) (hsum : pb + pr + pg ≤ 1) :
    IsProbabilityMeasure (growth3Measure pb pr pg) := by
  have := isProbabilityMeasure_initConfig3Measure hb hr hg hsum
  rw [growth3Measure_def]; infer_instance

lemma measurePreserving_translate_growth3Measure {pb pr pg : ℝ} (hb : 0 ≤ pb) (hr : 0 ≤ pr)
    (hg : 0 ≤ pg) (hsum : pb + pr + pg ≤ 1) (v : ℤ × ℤ) :
    MeasurePreserving (fun u : (ℤ × ℤ → SiteColor3) × (ℤ × ℤ → Equiv.Perm (Fin 3)) ↦
        (fun z ↦ u.1 (z + v), fun z ↦ u.2 (z + v)))
      (growth3Measure pb pr pg) (growth3Measure pb pr pg) := by
  have := isProbabilityMeasure_siteColor3Law hb hr hg hsum
  have := isProbabilityMeasure_initConfig3Measure hb hr hg hsum
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := Equiv.addRight v
  have h1 : MeasurePreserving (fun ω : ℤ × ℤ → SiteColor3 ↦ fun z ↦ ω (z + v))
      (initConfig3Measure pb pr pg) (initConfig3Measure pb pr pg) := by
    refine ⟨measurable_pi_iff.mpr fun z ↦ measurable_pi_apply (z + v), ?_⟩
    rw [initConfig3Measure_def, show (fun ω : ℤ × ℤ → SiteColor3 ↦ fun z ↦ ω (z + v)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ SiteColor3) e.symm) by
      ext ω z; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e]]
    exact Measure.infinitePi_map_piCongrLeft (fun _ ↦ siteColor3Law pb pr pg) e.symm
  have h2 : MeasurePreserving (fun tie : ℤ × ℤ → Equiv.Perm (Fin 3) ↦ fun z ↦ tie (z + v))
      tiePerm3Measure tiePerm3Measure := by
    refine ⟨measurable_pi_iff.mpr fun z ↦ measurable_pi_apply (z + v), ?_⟩
    rw [tiePerm3Measure_def, show (fun tie : ℤ × ℤ → Equiv.Perm (Fin 3) ↦ fun z ↦ tie (z + v)) =
        ⇑(MeasurableEquiv.piCongrLeft (fun _ ↦ Equiv.Perm (Fin 3)) e.symm) by
      ext tie z; simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, e]]
    exact Measure.infinitePi_map_piCongrLeft (fun _ ↦ uniformPerm3Measure) e.symm
  rw [growth3Measure_def]; exact h1.prod h2

end ProductMeasures3

section TwoStage3AndComparison

open unitInterval

/-- Two-stage `(R, B)`-then-`G` configuration map (`main.tex` lines 1310-1313): keeps `.blue`
and `.red` from `ωRB`, and upgrades `.empty` sites to `.green` iff `βG z = true`. -/
def redBlueThenGreenCombine (ωRB : ℤ × ℤ → SiteColor) (βG : ℤ × ℤ → Bool) (z : ℤ × ℤ) :
    SiteColor3 :=
  match ωRB z with | .blue => .blue | .red => .red | .empty => if βG z then .green else .empty

lemma redBlueThenGreenCombine_def (ωRB : ℤ × ℤ → SiteColor) (βG : ℤ × ℤ → Bool) (z : ℤ × ℤ) :
    redBlueThenGreenCombine ωRB βG z =
      match ωRB z with
      | .blue => .blue | .red => .red | .empty => if βG z then .green else .empty := by rfl

@[simp, grind =] lemma redBlueThenGreenCombine_apply (ωRB : ℤ × ℤ → SiteColor)
    (βG : ℤ × ℤ → Bool) (z : ℤ × ℤ) :
    redBlueThenGreenCombine ωRB βG z =
      match ωRB z with
      | .blue => .blue | .red => .red | .empty => if βG z then .green else .empty := by rfl

lemma redBlueThenGreenCombine_eq_toSiteColor3_of_false {ωRB : ℤ × ℤ → SiteColor}
    {βG : ℤ × ℤ → Bool} {z : ℤ × ℤ} (h : βG z = false) :
    redBlueThenGreenCombine ωRB βG z = (ωRB z).toSiteColor3 := by
  cases hc : ωRB z <;> simp [h, hc]

lemma redBlueThenGreenCombine_eq_toSiteColor3_of_ne_green {ωRB : ℤ × ℤ → SiteColor}
    {βG : ℤ × ℤ → Bool} {z : ℤ × ℤ} (h : redBlueThenGreenCombine ωRB βG z ≠ .green) :
    redBlueThenGreenCombine ωRB βG z = (ωRB z).toSiteColor3 := by
  cases hc : ωRB z <;> cases hb : βG z <;> simp_all

private def combineSite3 (b : SiteColor × Bool) : SiteColor3 :=
  match b.1 with | .blue => .blue | .red => .red | .empty => if b.2 then .green else .empty

lemma measurable_redBlueThenGreenCombine :
    Measurable (fun u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) ↦
      redBlueThenGreenCombine u.1 u.2) := by
  refine measurable_pi_iff.mpr fun z ↦ ?_
  change Measurable fun u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) ↦ combineSite3 (u.1 z, u.2 z)
  exact (measurable_of_countable combineSite3).comp
    (((measurable_pi_apply z).comp measurable_fst).prodMk
      ((measurable_pi_apply z).comp measurable_snd))

private lemma map_redBlueThenGreenSite_eq {q'U : unitInterval} {p q : ℝ} (hp : 0 ≤ p)
    (hp2 : 2 * p < 1) (hq'U : (q'U : ℝ) = q / (1 - 2 * p)) :
    ((siteColorLaw p p).prod (bernoulliMeasure true false q'U)).map combineSite3 =
      siteColor3Law p p q := by
  have := isProbabilityMeasure_siteColorLaw hp hp (by linarith)
  have hmf : Measurable combineSite3 := measurable_of_countable combineSite3
  have h12p : 0 < 1 - 2 * p := sub_pos.mpr hp2
  refine ext_measure_siteColor3 ?_ ?_ ?_ ?_
  · have hpre : combineSite3 ⁻¹' {.blue} = ({SiteColor.blue} : Set SiteColor) ×ˢ Set.univ := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [combineSite3]
    rw [Measure.map_apply hmf (measurableSet_singleton SiteColor3.blue), hpre, Measure.prod_prod,
      measure_univ, mul_one, siteColorLaw_blue, siteColor3Law_blue]
  · have hpre : combineSite3 ⁻¹' {.red} = ({SiteColor.red} : Set SiteColor) ×ˢ Set.univ := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [combineSite3]
    rw [Measure.map_apply hmf (measurableSet_singleton SiteColor3.red), hpre, Measure.prod_prod,
      measure_univ, mul_one, siteColorLaw_red, siteColor3Law_red]
  · have hpre : combineSite3 ⁻¹' {.green} =
        ({SiteColor.empty} : Set SiteColor) ×ˢ ({true} : Set Bool) := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [combineSite3]
    rw [Measure.map_apply hmf (measurableSet_singleton SiteColor3.green), hpre, Measure.prod_prod,
      siteColorLaw_empty, bernoulliMeasure_apply_of_mem_of_notMem q'U
        (measurableSet_singleton true) rfl (by simp), siteColor3Law_green,
      ← ENNReal.ofReal_coe_nnreal, coe_toNNReal, hq'U,
      ← ENNReal.ofReal_mul (by linarith), show 1 - p - p = 1 - 2 * p from by ring,
      mul_div_cancel₀ _ h12p.ne']
  · have hpre : combineSite3 ⁻¹' {.empty} =
        ({SiteColor.empty} : Set SiteColor) ×ˢ ({false} : Set Bool) := by
      ext ⟨a, b⟩; cases a <;> cases b <;> simp [combineSite3]
    rw [Measure.map_apply hmf (measurableSet_singleton SiteColor3.empty), hpre, Measure.prod_prod,
      siteColorLaw_empty, bernoulliMeasure_apply_of_notMem_of_mem q'U
        (measurableSet_singleton false) (by simp) rfl, siteColor3Law_empty,
      ← ENNReal.ofReal_coe_nnreal, coe_toNNReal, coe_symm_eq, hq'U,
      ← ENNReal.ofReal_mul (by linarith), show 1 - p - p = 1 - 2 * p from by ring, mul_one_sub,
      mul_div_cancel₀ _ h12p.ne']

/-- Two-stage `(R, B)`-then-`G` coupling: pushing forward
`(initConfigMeasure p p).prod (bernoulliHomMeasure (ℤ × ℤ) q'U)` with `q'U = q / (1 - 2 * p)`
by `redBlueThenGreenCombine` yields `initConfig3Measure p p q`. -/
theorem map_redBlueThenGreenCombine_eq_initConfig3Measure {q'U : unitInterval} {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 2 * p + q ≤ 1) (hp2 : 2 * p < 1)
    (hq'U : (q'U : ℝ) = q / (1 - 2 * p)) :
    ((initConfigMeasure p p).prod (bernoulliHomMeasure (ℤ × ℤ) q'U)).map
        (fun u ↦ redBlueThenGreenCombine u.1 u.2) = initConfig3Measure p p q := by
  classical
  have := isProbabilityMeasure_siteColorLaw hp hp (by linarith)
  have := isProbabilityMeasure_initConfigMeasure hp hp (by linarith)
  have := isProbabilityMeasure_siteColor3Law hp hp hq (by linarith)
  rw [initConfig3Measure_def]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [Measure.map_apply measurable_redBlueThenGreenCombine
    (MeasurableSet.pi s.countable_toSet fun _ _ ↦ ht _)]
  let r : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) → (↥s → SiteColor) × (↥s → Bool) :=
    Prod.map s.restrict s.restrict
  let E : Set ((↥s → SiteColor) × (↥s → Bool)) :=
    {v | ∀ i : ↥s, combineSite3 (v.1 i, v.2 i) ∈ t i.1}
  have hpre : (fun u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) ↦
      redBlueThenGreenCombine u.1 u.2) ⁻¹' Set.pi (↑s) t = r ⁻¹' E := by
    ext u; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_ofPred_eq,
      r, E, combineSite3, redBlueThenGreenCombine_apply]
    exact ⟨fun h i ↦ h i.1 i.2, fun h z hz ↦ h ⟨z, hz⟩⟩
  rw [hpre, ← Measure.map_apply ((Finset.measurable_restrict s).prodMap
      (Finset.measurable_restrict s)) (Set.toFinite E).countable.measurableSet]
  have hmap_r : ((initConfigMeasure p p).prod (bernoulliHomMeasure (ℤ × ℤ) q'U)).map r =
      (Measure.pi fun _ : ↥s ↦ siteColorLaw p p).prod
        (Measure.pi fun _ : ↥s ↦ bernoulliMeasure true false q'U) := by
    dsimp only [r]
    rw [← Measure.map_prod_map _ _ (Finset.measurable_restrict s) (Finset.measurable_restrict s),
      initConfigMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
      Measure.infinitePi_map_restrict, Measure.infinitePi_map_restrict]
  rw [hmap_r, show E = ⋃ v ∈ E.toFinset, ({v} : Set ((↥s → SiteColor) × (↥s → Bool))) by
      ext v; simp,
    measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun v _ ↦ measurableSet_singleton v)]
  have hsing : ∀ v : (↥s → SiteColor) × (↥s → Bool),
      ((Measure.pi fun _ : ↥s ↦ siteColorLaw p p).prod
          (Measure.pi fun _ : ↥s ↦ bernoulliMeasure true false q'U)) {v} =
        ∏ i : ↥s, siteColorLaw p p {v.1 i} * bernoulliMeasure true false q'U {v.2 i} := by
    intro v
    rw [show ({v} : Set _) = {v.1} ×ˢ {v.2} from by ext ⟨a, b⟩; simp, Measure.prod_prod,
      Measure.pi_singleton, Measure.pi_singleton, ← Finset.prod_mul_distrib]
  simp_rw [hsing]
  let e : ((↥s → SiteColor) × (↥s → Bool)) ≃ (↥s → SiteColor × Bool) :=
    ⟨fun v i ↦ (v.1 i, v.2 i), fun w ↦ (fun i ↦ (w i).1, fun i ↦ (w i).2),
     fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
  have hsum_e :
      (∑ v ∈ E.toFinset,
          ∏ i : ↥s, siteColorLaw p p {v.1 i} * bernoulliMeasure true false q'U {v.2 i}) =
        ∑ w ∈ Fintype.piFinset (fun i : ↥s ↦
            Finset.univ.filter (fun ab : SiteColor × Bool ↦ combineSite3 ab ∈ t i.1)),
          ∏ i : ↥s, siteColorLaw p p {(w i).1} * bernoulliMeasure true false q'U {(w i).2} :=
    Finset.sum_nbij e
      (fun v hv ↦ Fintype.mem_piFinset.mpr fun i ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Set.mem_toFinset.mp hv) i⟩)
      (fun _ _ _ _ h ↦ e.injective h)
      (fun w hw ↦ ⟨e.symm w, Set.mem_toFinset.mpr fun i ↦
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hw i)).2, e.apply_symm_apply w⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_e, ← Finset.prod_univ_sum (f := fun (i : ↥s) (ab : SiteColor × Bool) ↦
    siteColorLaw p p {ab.1} * bernoulliMeasure true false q'U {ab.2}),
    Finset.prod_coe_sort s (fun z ↦ ∑ ab ∈ Finset.univ.filter (fun ab : SiteColor × Bool ↦
      combineSite3 ab ∈ t z), siteColorLaw p p {ab.1} * bernoulliMeasure true false q'U {ab.2})]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← map_redBlueThenGreenSite_eq hp hp2 hq'U,
    Measure.map_apply (measurable_of_countable combineSite3) (ht i)]
  have hpre_i : combineSite3 ⁻¹' t i =
      ⋃ ab ∈ Finset.univ.filter (fun ab : SiteColor × Bool ↦ combineSite3 ab ∈ t i),
        ({ab} : Set (SiteColor × Bool)) := by ext ⟨a, b⟩; simp
  conv_rhs => rw [hpre_i]
  rw [measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun ab _ ↦ measurableSet_singleton ab)]
  refine Finset.sum_congr rfl fun ab _ ↦ ?_
  rw [show ({ab} : Set (SiteColor × Bool)) = {ab.1} ×ˢ {ab.2} from by ext ⟨x, y⟩; simp,
    Measure.prod_prod]

/-- Joint two-stage pushforward with `tiePerm3Measure` onto `growth3Measure p p q`. -/
theorem map_redBlueThenGreenCombine_prod_eq_growth3Measure {q'U : unitInterval} {p q : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 2 * p + q ≤ 1) (hp2 : 2 * p < 1)
    (hq'U : (q'U : ℝ) = q / (1 - 2 * p)) :
    (((initConfigMeasure p p).prod (bernoulliHomMeasure (ℤ × ℤ) q'U)).prod tiePerm3Measure).map
        (fun w ↦ (redBlueThenGreenCombine w.1.1 w.1.2, w.2)) = growth3Measure p p q := by
  have := isProbabilityMeasure_initConfigMeasure hp hp (by linarith)
  rw [show (fun w : ((ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool)) × (ℤ × ℤ → Equiv.Perm (Fin 3)) ↦
        (redBlueThenGreenCombine w.1.1 w.1.2, w.2)) =
      Prod.map (fun u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Bool) ↦
        redBlueThenGreenCombine u.1 u.2) id from rfl,
    ← Measure.map_prod_map _ _ measurable_redBlueThenGreenCombine measurable_id, Measure.map_id,
    map_redBlueThenGreenCombine_eq_initConfig3Measure hp hq hpq hp2 hq'U, growth3Measure_def]

private lemma map_perm3ToCoin_uniformPerm3Measure :
    uniformPerm3Measure.map perm3ToCoin = bernoulliMeasure true false fairCoinProb := by
  have hm : Measurable perm3ToCoin := measurable_of_countable perm3ToCoin
  have h36 : (3 : ℝ≥0∞) * (6 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    rw [show (6 : ℝ≥0∞) = 3 * 2 from by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  refine eq_bernoulliMeasure (fun s _ ht hf ↦ ?_) (fun s _ ht hf ↦ ?_)
    (fun s _ ht hf ↦ ?_) (fun s _ ht hf ↦ ?_)
  · rw [show s = Set.univ from by ext b; cases b <;> simp [ht, hf],
      Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]
  · rw [show s = {true} from by ext b; cases b <;> simp [ht, hf],
      Measure.map_apply hm (measurableSet_singleton true)]
    rw [show perm3ToCoin ⁻¹' {true} = {π : Equiv.Perm (Fin 3) | perm3ToCoin π = true} from rfl,
      uniformPerm3Measure_apply, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      card_perm3ToCoin_true, ENNReal.coe_nnreal_eq, coe_toNNReal, coe_fairCoinProb,
      show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num; exact h36
  · rw [show s = {false} from by ext b; cases b <;> simp [ht, hf],
      Measure.map_apply hm (measurableSet_singleton false)]
    rw [show perm3ToCoin ⁻¹' {false} = {π : Equiv.Perm (Fin 3) | perm3ToCoin π = false} from rfl,
      uniformPerm3Measure_apply, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
      card_perm3ToCoin_false, ENNReal.coe_nnreal_eq, coe_toNNReal, coe_symm_eq, coe_fairCoinProb,
      show (1 - 1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num; exact h36
  · rw [show s = ∅ from by ext b; cases b <;> simp [ht, hf], measure_empty]

/-- Projecting the uniform permutation tie field via `perm3ToCoin` yields `fairCoinMeasure`. -/
theorem map_perm3ToCoin_tiePerm3Measure :
    tiePerm3Measure.map (fun tie z ↦ perm3ToCoin (tie z)) = fairCoinMeasure := by
  rw [tiePerm3Measure_def, Measure.infinitePi_map_pi _ (fun _ ↦ measurable_of_countable _)]
  simp_rw [map_perm3ToCoin_uniformPerm3Measure]
  rw [fairCoinMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def]

/-- Pushing `(initConfigMeasure p q).prod tiePerm3Measure` forward by `perm3ToCoin` yields the
2-color `growthMeasure p q`. -/
theorem map_perm3ToCoin_prod_eq_growthMeasure {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q ≤ 1) :
    ((initConfigMeasure p q).prod tiePerm3Measure).map
        (fun u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Equiv.Perm (Fin 3)) ↦
          (u.1, fun z ↦ perm3ToCoin (u.2 z))) = growthMeasure p q := by
  have := isProbabilityMeasure_initConfigMeasure hp hq hpq
  have hm_coin :
      Measurable (fun tie : ℤ × ℤ → Equiv.Perm (Fin 3) ↦ fun z ↦ perm3ToCoin (tie z)) :=
    measurable_pi_iff.mpr fun z ↦
      (measurable_of_countable perm3ToCoin).comp (measurable_pi_apply z)
  rw [show (fun u : (ℤ × ℤ → SiteColor) × (ℤ × ℤ → Equiv.Perm (Fin 3)) ↦
        (u.1, fun z ↦ perm3ToCoin (u.2 z))) =
      Prod.map id (fun tie z ↦ perm3ToCoin (tie z)) from rfl,
    ← Measure.map_prod_map _ _ measurable_id hm_coin, Measure.map_id,
    map_perm3ToCoin_tiePerm3Measure, growthMeasure_def]

lemma stateJustBefore_one_succ (B R : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (t : ℕ) :
    stateJustBefore B R 1 ω coin ((t + 1 : ℕ) : ℝ) = stateAt B R 1 ω coin (t : ℝ) := by
  classical
  rw [stateJustBefore_def, stateAt_def]; congr 1
  apply ((eventTimes_pairwise_lt 1 ((t + 1 : ℕ) : ℝ)).filter _).eq_of_mem_iff
    (eventTimes_pairwise_lt 1 (t : ℝ))
  intro τ
  simp only [List.mem_filter, decide_eq_true_eq, mem_eventTimes_iff_le one_pos,
    show ∀ u, isRedTick 1 u ↔ isBlueTick u from fun u ↦ by simp [isRedTick_def, isBlueTick_def],
    or_self]
  constructor
  · rintro ⟨⟨_, ⟨n, hn, rfl⟩⟩, hlt⟩
    have hn_lt : n < t + 1 := by exact_mod_cast hlt
    exact ⟨by exact_mod_cast Nat.lt_succ_iff.mp hn_lt, ⟨n, hn, rfl⟩⟩
  · rintro ⟨hle, ⟨n, hn, rfl⟩⟩
    have hn_le : n ≤ t := by exact_mod_cast hle
    exact ⟨⟨by exact_mod_cast le_trans hn_le (Nat.le_succ t), ⟨n, hn, rfl⟩⟩,
      by exact_mod_cast Nat.lt_succ_of_le hn_le⟩

lemma stateAt_one_succ (B R : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor)
    (coin : ℤ × ℤ → Bool) (t : ℕ) :
    stateAt B R 1 ω coin ((t + 1 : ℕ) : ℝ) =
      growthTick B R 1 coin ((t + 1 : ℕ) : ℝ) (stateAt B R 1 ω coin (t : ℝ)) := by
  rw [stateAt_eq_growthTick_stateJustBefore B R one_pos, stateJustBefore_one_succ]

/-- Global `(q = 0)` comparison: with no initial green sites, `stateAt3` coincides at all
integer times `t : ℕ` with the embedded 2-color process `stateAt` under `perm3ToCoin`. -/
theorem stateAt3_eq_toSiteColor3_stateAt_of_comp (B R G : Finset (ℤ × ℤ))
    (ω2 : ℤ × ℤ → SiteColor) (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) :
    ∀ (t : ℕ) (x : ℤ × ℤ),
      stateAt3 B R G (SiteColor.toSiteColor3 ∘ ω2) tie t x =
        (stateAt B R 1 ω2 (fun z ↦ perm3ToCoin (tie z)) t x).toSiteColor3
  | 0, x => by simp [stateAt3_zero, stateAt_zero]
  | t + 1, x => by
    have hσ := stateAt3_eq_toSiteColor3_stateAt_of_comp B R G ω2 tie t
    rw [stateAt3_succ, stateAt_one_succ, growthTick3_def, growthTick_def]
    classical
    have hB_eq : (∃ b ∈ B, stateAt3 B R G (SiteColor.toSiteColor3 ∘ ω2) tie t (x + b) = .blue) ↔
        (∃ b ∈ B, stateAt B R 1 ω2 (fun z ↦ perm3ToCoin (tie z)) (t : ℝ) (x + b) = .blue) :=
      exists_congr fun b ↦ and_congr_right fun _ ↦ by simp [hσ (x + b)]
    have hR_eq : (∃ u ∈ R, stateAt3 B R G (SiteColor.toSiteColor3 ∘ ω2) tie t (x + u) = .red) ↔
        (∃ u ∈ R, stateAt B R 1 ω2 (fun z ↦ perm3ToCoin (tie z)) (t : ℝ) (x + u) = .red) :=
      exists_congr fun u ↦ and_congr_right fun _ ↦ by simp [hσ (x + u)]
    have hG_false :
        ¬ ∃ g ∈ G, stateAt3 B R G (SiteColor.toSiteColor3 ∘ ω2) tie t (x + g) = .green := by
      rintro ⟨g, _, hg⟩; rw [hσ (x + g)] at hg; exact SiteColor.toSiteColor3_ne_green _ hg
    have hbt : isBlueTick ((t + 1 : ℕ) : ℝ) := isBlueTick_nat (Nat.succ_pos t)
    have hrt : isRedTick 1 ((t + 1 : ℕ) : ℝ) := by simpa using isRedTick_nat 1 (Nat.succ_pos t)
    cases hx : stateAt B R 1 ω2 (fun z ↦ perm3ToCoin (tie z)) (t : ℝ) x
    · simp [hσ x, hx]
    · have hB_dec :
          decide (∃ b ∈ B, stateAt3 B R G (SiteColor.toSiteColor3 ∘ ω2) tie t (x + b) = .blue) =
          decide (∃ b ∈ B,
            stateAt B R 1 ω2 (fun z ↦ perm3ToCoin (tie z)) (t : ℝ) (x + b) = .blue) :=
        decide_eq_decide.mpr hB_eq
      have hR_dec :
          decide (∃ u ∈ R, stateAt3 B R G (SiteColor.toSiteColor3 ∘ ω2) tie t (x + u) = .red) =
          decide (∃ u ∈ R,
            stateAt B R 1 ω2 (fun z ↦ perm3ToCoin (tie z)) (t : ℝ) (x + u) = .red) :=
        decide_eq_decide.mpr hR_eq
      simp only [hσ x, hx, SiteColor.toSiteColor3_empty, ne_eq, not_true_eq_false, ↓reduceIte,
        hB_dec, hR_dec, decide_eq_false hG_false, chooseColor3_false_right, hbt, hrt, true_and]
      split_ifs <;> simp_all
    · simp [hσ x, hx]

/-- Finite-horizon speed-of-light 2-color comparison: if `ω3 z = (ω2 z).toSiteColor3` on the
`(B ∪ R ∪ G)` `T`-step box around `x`, then `stateAt3` and `(stateAt ...).toSiteColor3` agree at
`x` for all `t ≤ T`. -/
theorem stateAt3_eq_toSiteColor3_stateAt_of_no_green (B R G : Finset (ℤ × ℤ))
    (ω3 : ℤ × ℤ → SiteColor3) (ω2 : ℤ × ℤ → SiteColor)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) (T : ℕ) (x : ℤ × ℤ)
    (hagree : ∀ z ∈ rectBox (x.1 - ((T * maxBound (B ∪ R ∪ G) : ℕ) : ℤ))
        (x.1 + ((T * maxBound (B ∪ R ∪ G) : ℕ) : ℤ))
        (x.2 - ((T * maxBound (B ∪ R ∪ G) : ℕ) : ℤ))
        (x.2 + ((T * maxBound (B ∪ R ∪ G) : ℕ) : ℤ)), ω3 z = (ω2 z).toSiteColor3) :
    ∀ t ≤ T, stateAt3 B R G ω3 tie t x =
      (stateAt B R 1 ω2 (fun z ↦ perm3ToCoin (tie z)) t x).toSiteColor3 := by
  intro t ht
  have hmul : t * maxBound (B ∪ R ∪ G) ≤ T * maxBound (B ∪ R ∪ G) := Nat.mul_le_mul_right _ ht
  rw [stateAt3_eq_of_agree_on_box B R G (ω₂ := SiteColor.toSiteColor3 ∘ ω2) (tie₂ := tie)
    fun z hz ↦ ⟨hagree z (rectBox_subset_rectBox (by omega) (by omega) (by omega) (by omega) hz),
      rfl⟩]
  exact stateAt3_eq_toSiteColor3_stateAt_of_comp B R G ω2 tie t x

/-- Rectangular finite-horizon 2-color comparison on `rectBox xLo xHi yLo yHi`. -/
theorem stateAt3_eqOn_rectBox_toSiteColor3_stateAt_of_no_green (B R G : Finset (ℤ × ℤ))
    (ω3 : ℤ × ℤ → SiteColor3) (ω2 : ℤ × ℤ → SiteColor)
    (tie : ℤ × ℤ → Equiv.Perm (Fin 3)) (T : ℕ) (xLo xHi yLo yHi : ℤ)
    (hagree : ∀ z ∈ rectBox (xLo - ((T * maxBound (B ∪ R ∪ G) : ℕ) : ℤ))
        (xHi + ((T * maxBound (B ∪ R ∪ G) : ℕ) : ℤ))
        (yLo - ((T * maxBound (B ∪ R ∪ G) : ℕ) : ℤ))
        (yHi + ((T * maxBound (B ∪ R ∪ G) : ℕ) : ℤ)), ω3 z = (ω2 z).toSiteColor3) :
    ∀ t ≤ T, ∀ x ∈ rectBox xLo xHi yLo yHi,
      stateAt3 B R G ω3 tie t x =
        (stateAt B R 1 ω2 (fun z ↦ perm3ToCoin (tie z)) t x).toSiteColor3 := by
  intro t ht x hx
  have hmul : t * maxBound (B ∪ R ∪ G) ≤ T * maxBound (B ∪ R ∪ G) := Nat.mul_le_mul_right _ ht
  rw [stateAt3_eqOn_rectBox_of_agree B R G (ω₂ := SiteColor.toSiteColor3 ∘ ω2) (tie₂ := tie)
    (fun z hz ↦ ⟨hagree z (rectBox_subset_rectBox (by omega) (by omega) (by omega) (by omega) hz),
      rfl⟩) x hx]
  exact stateAt3_eq_toSiteColor3_stateAt_of_comp B R G ω2 tie t x

/-- Non-vacuity witness verifying concrete 3-color growth (`B = {±e₁}`, `R = {±e₂}`,
`G = {±e₁, ±e₂}`), exact 3-way tie resolution, and 2/3-way tie counts. -/
theorem exists_stateAt3_tie_and_green_witness :
    ∃ (B R G : Finset (ℤ × ℤ)) (ω : ℤ × ℤ → SiteColor3)
      (tie₁ tie₂ tie₃ : ℤ × ℤ → Equiv.Perm (Fin 3)),
      ω (0, 0) = .empty ∧
      stateAt3 B R G ω tie₁ 1 (0, 0) = .blue ∧
      stateAt3 B R G ω tie₂ 1 (0, 0) = .red ∧
      stateAt3 B R G ω tie₃ 1 (0, 0) = .green ∧
      stateAt3 B R G ω tie₃ 2 (0, -2) = .green ∧
      Fintype.card {π : Equiv.Perm (Fin 3) | chooseColor3 true true true π = .green} = 2 ∧
      Fintype.card {π : Equiv.Perm (Fin 3) | chooseColor3 false true true π = .green} = 3 := by
  let B : Finset (ℤ × ℤ) := {unitE1, -unitE1}
  let R : Finset (ℤ × ℤ) := {unitE2, -unitE2}
  let G : Finset (ℤ × ℤ) := {unitE1, -unitE1, unitE2, -unitE2}
  let ω : ℤ × ℤ → SiteColor3 := fun z ↦
    if z = (1, 0) then .blue else if z = (0, 1) then .red
    else if z = (0, -1) then .green else .empty
  let tie₁ : ℤ × ℤ → Equiv.Perm (Fin 3) := fun _ ↦ 1
  let tie₂ : ℤ × ℤ → Equiv.Perm (Fin 3) := fun _ ↦ Equiv.swap 0 1
  let tie₃ : ℤ × ℤ → Equiv.Perm (Fin 3) := fun _ ↦ Equiv.swap 0 2
  have hb0 : ∃ b ∈ B, ω ((0, 0) + b) = .blue :=
    ⟨unitE1, Finset.mem_insert_self _ _, by simp [ω, unitE1_def]⟩
  have hr0 : ∃ u ∈ R, ω ((0, 0) + u) = .red :=
    ⟨unitE2, Finset.mem_insert_self _ _, by simp [ω, unitE2_def]⟩
  have hg0 : ∃ g ∈ G, ω ((0, 0) + g) = .green := ⟨-unitE2, by simp [G], by simp [ω, unitE2_def]⟩
  have h0_e : ω (0, 0) = .empty := by simp [ω]
  have h02_e : ω (0, -2) = .empty := by simp [ω]
  have h1_02 : stateAt3 B R G ω tie₃ 1 (0, -2) = .green := by
    have hnb : ¬ ∃ b ∈ B, ω ((0, -2) + b) = .blue := by
      rintro ⟨b, hb, hcb⟩; rcases Finset.mem_insert.mp hb with rfl | hb'
      · simp [ω, unitE1_def] at hcb
      · rw [Finset.mem_singleton] at hb'; subst hb'; simp [ω, unitE1_def] at hcb
    have hnr : ¬ ∃ u ∈ R, ω ((0, -2) + u) = .red := by
      rintro ⟨u, hu, hcr⟩; rcases Finset.mem_insert.mp hu with rfl | hu'
      · simp [ω, unitE2_def] at hcr
      · rw [Finset.mem_singleton] at hu'; subst hu'; simp [ω, unitE2_def] at hcr
    rw [stateAt3_succ, stateAt3_zero, growthTick3_of_empty h02_e, decide_eq_false hnb,
      decide_eq_false hnr, decide_eq_true ⟨unitE2, by simp [G], by simp [ω, unitE2_def]⟩]
    exact chooseColor3_false_false_true (tie₃ (0, -2))
  exact ⟨B, R, G, ω, tie₁, tie₂, tie₃, h0_e,
    by rw [stateAt3_succ, stateAt3_zero, growthTick3_of_empty h0_e]; simp [hb0, hr0, hg0,
      chooseColor3_def, tie₁],
    by rw [stateAt3_succ, stateAt3_zero, growthTick3_of_empty h0_e]; simp [hb0, hr0, hg0,
      chooseColor3_def, tie₂],
    by rw [stateAt3_succ, stateAt3_zero, growthTick3_of_empty h0_e]; simp [hb0, hr0, hg0,
      chooseColor3_def, tie₃],
    by rw [stateAt3_succ, growthTick3_of_green h1_02],
    card_chooseColor3_true_true_true_green, card_chooseColor3_false_true_true_green⟩

end TwoStage3AndComparison

end Papers.arxiv_2405_14723
