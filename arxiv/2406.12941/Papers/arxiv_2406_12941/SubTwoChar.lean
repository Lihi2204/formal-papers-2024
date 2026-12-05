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

public import Papers.arxiv_2406_12941.Basic
public import Papers.arxiv_2406_12941.ValidFirstEntries

/-!
# Characterization of `(m - 2)`-Metered Parking Functions via Parking Shuffles

This module formalizes the characterization of `(m - 2)`-metered `(m, n)`-parking functions in terms
of rectangular `(m, n)`-parking function shuffles from Section 4 of `arXiv:2406.12941v1`, proved
under standard Lean axioms. Under an `(m - 2)`-step meter (`2 < m ≤ n + 1`), the first `m - 1` cars
park classically while car `0` vacates spot `α 0` right before car `m - 1` arrives; decomposing
`midCars α = (α 1, …, α (m - 2))` via `parkingShuffles` identifies the two highest unoccupied spots
`k` and `j`, characterizing `MPF_{m, n}(m - 2)` by inequalities on `(α 0, α (m - 1))`.

## Main declarations

* `example67`, `classicalOutcome_example67`, `meteredOutcome_four_example67`,
  `mem_meteredParkingFunctions_example67`: worked `(6, 7)` outcome comparison under `t = 4`.
* `initCars`, `midCars`, `initCars_eq_prependFirst`, `eq_of_mem_parkingShuffles`,
  `length_belowSubseq_of_mem_parkingShuffles_sub_one`,
  `length_belowSubseq_midCars_of_mem_parkingShuffles`: subword extractors and shuffle uniqueness.
* `isMeteredParkingFunction_sub_two_iff_initCars`,
  `isMeteredParkingFunction_sub_two_iff_of_parkingShuffles`,
  `isMeteredParkingFunction_sub_two_iff`: shuffle-parameter and unconditional characterizations of
  `MPF_{m, n}(m - 2)` for `2 < m ≤ n + 1`.

## Source correspondence

* `main.tex` (`arXiv:2406.12941v1`), Section 4:
  `(6, 7)` outcome comparison (`example67`) and `\label{thm:chartmtwo}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_12941

open Combinatorics

/-! ### Worked `(6, 7)` outcome comparison and prefix/middle subword extractors -/

/-- Zero-indexed `(6, 7)` preference tuple `![2, 3, 0, 0, 3, 1]` representing the one-indexed
sequence `(3, 4, 1, 1, 4, 2)` from Section 4 of `arXiv:2406.12941v1`. -/
def example67 : Fin 6 → Fin 7 := ![2, 3, 0, 0, 3, 1]

/-- Definitional unfolding of `example67`. -/
theorem example67_def : example67 = (![2, 3, 0, 0, 3, 1] : Fin 6 → Fin 7) := rfl

/-- Classical sequential outcome of `example67` on `7` spots (one-indexed `(3, 4, 1, 2, 5, 6)`). -/
theorem classicalOutcome_example67 :
    classicalOutcome example67 = ![some 2, some 3, some 0, some 1, some 4, some 5] := by
  funext i; fin_cases i <;> decide

/-- Under a `4`-step meter on `7` spots, car `0` vacates spot `2` before car `5` arrives, giving
outcome `![some 2, some 3, some 0, some 1, some 4, some 2]` (one-indexed `(3, 4, 1, 2, 5, 3)`). -/
theorem meteredOutcome_four_example67 :
    meteredOutcome 4 example67 = ![some 2, some 3, some 0, some 1, some 4, some 2] := by
  funext i; fin_cases i <;> decide

/-- `example67` belongs to `meteredParkingFunctions 6 7 4`. -/
theorem mem_meteredParkingFunctions_example67 : example67 ∈ meteredParkingFunctions 6 7 4 := by
  rw [mem_meteredParkingFunctions, isMeteredParkingFunction_iff, meteredOutcome_four_example67]
  intro i; fin_cases i <;> rfl

/-- Prefix subword `(α 0, …, α (m - 2))` of the first `m - 1` cars of `α : Fin m → Fin n`. -/
def initCars {m n : ℕ} (α : Fin m → Fin n) : Fin (m - 1) → Fin n := fun i ↦ α ⟨i.1, by omega⟩

/-- Definitional unfolding of `initCars`. -/
theorem initCars_def {m n : ℕ} (α : Fin m → Fin n) : initCars α = fun i ↦ α ⟨i.1, by omega⟩ := rfl

@[simp, grind =]
theorem initCars_apply {m n : ℕ} (α : Fin m → Fin n) (i : Fin (m - 1)) :
    initCars α i = α ⟨i.1, by omega⟩ := rfl

/-- Middle subword `(α 1, …, α (m - 2))` of cars `1` through `m - 2` of `α : Fin m → Fin n`. -/
def midCars {m n : ℕ} (α : Fin m → Fin n) : Fin (m - 2) → Fin n := fun i ↦ α ⟨i.1 + 1, by omega⟩

/-- Definitional unfolding of `midCars`. -/
theorem midCars_def {m n : ℕ} (α : Fin m → Fin n) :
    midCars α = fun i ↦ α ⟨i.1 + 1, by omega⟩ := rfl

@[simp, grind =]
theorem midCars_apply {m n : ℕ} (α : Fin m → Fin n) (i : Fin (m - 2)) :
    midCars α i = α ⟨i.1 + 1, by omega⟩ := rfl

/-- For `2 ≤ m`, `initCars α` decomposes as `prependFirst` of `α 0` onto `midCars α`. -/
theorem initCars_eq_prependFirst {m n : ℕ} (hm : 2 ≤ m) (α : Fin m → Fin n) :
    initCars α = prependFirst (by omega : 1 ≤ m - 1) (α ⟨0, by omega⟩) (midCars α) := by
  funext i; rw [initCars_apply, prependFirst_def]; dsimp only
  split_ifs with h0
  · exact congrArg α (Fin.ext h0)
  · rw [midCars_apply]; exact congrArg α (Fin.ext (by dsimp; omega))

/-- Shuffle-spot uniqueness: a tuple `w : Fin (m - 1) → Fin n` belongs to `parkingShuffles m n k`
for at most one `k : ℕ`. -/
theorem eq_of_mem_parkingShuffles {m n k₁ k₂ : ℕ} {w : Fin (m - 1) → Fin n}
    (h₁ : w ∈ parkingShuffles m n k₁) (h₂ : w ∈ parkingShuffles m n k₂) : k₁ = k₂ := by
  have hsh₁ := mem_parkingShuffles.mp h₁; have hsh₂ := mem_parkingShuffles.mp h₂
  have hmn : m ≤ n := le_of_isParkingShuffle hsh₁
  obtain ⟨hm, hk₁_lo, hk₁_hi, _⟩ := hsh₁; obtain ⟨_, hk₂_lo, hk₂_hi, _⟩ := hsh₂
  let q₁ : Fin n := ⟨k₁ - 1, by omega⟩; let q₂ : Fin n := ⟨k₂ - 1, by omega⟩
  have hA₁ := (validFirstEntries_eq_Iic_iff_mem_parkingShuffles hm hmn w q₁).mpr
    ((show q₁.1 + 1 = k₁ by dsimp [q₁]; omega) ▸ h₁)
  have hA₂ := (validFirstEntries_eq_Iic_iff_mem_parkingShuffles hm hmn w q₂).mpr
    ((show q₂.1 + 1 = k₂ by dsimp [q₂]; omega) ▸ h₂)
  have hIic : Finset.Iic q₁ = Finset.Iic q₂ := hA₁.symm.trans hA₂
  have hv := congrArg Fin.val (le_antisymm
    (Finset.mem_Iic.mp (hIic ▸ Finset.mem_Iic.mpr le_rfl))
    (Finset.mem_Iic.mp (hIic.symm ▸ Finset.mem_Iic.mpr le_rfl)))
  dsimp only [q₁, q₂] at hv; omega

/-- When `w ∈ parkingShuffles (m - 1) n k`, `(belowSubseq k w).length = m + k - 1 - n - 1`. -/
theorem length_belowSubseq_of_mem_parkingShuffles_sub_one {m n k : ℕ} {w : Fin (m - 2) → Fin n}
    (hw : w ∈ parkingShuffles (m - 1) n k) :
    (belowSubseq k w).length = m + k - 1 - n - 1 := by
  have hm1 : 1 ≤ m - 1 := (isParkingShuffle_iff.mp (mem_parkingShuffles.mp hw)).1
  have hlen := length_belowSubseq_of_mem_parkingShuffles hw; omega

/-- Specialization of `length_belowSubseq_of_mem_parkingShuffles_sub_one` to `midCars α`. -/
theorem length_belowSubseq_midCars_of_mem_parkingShuffles {m n k : ℕ} {α : Fin m → Fin n}
    (hmid : midCars α ∈ parkingShuffles (m - 1) n k) :
    (belowSubseq k (midCars α)).length = m + k - 1 - n - 1 :=
  length_belowSubseq_of_mem_parkingShuffles_sub_one hmid

/-! ### Occupancy commutativity and unoccupied-spot structure of parking shuffles -/

private lemma mem_option_elim_singleton {β : Type*} {o : Option β} {p : β} :
    p ∈ o.elim (∅ : Finset β) singleton ↔ o = some p := by
  cases o <;> simp [eq_comm]

private lemma firstAvailableSpot_insert_of_lt {n : ℕ} {occ : Finset (Fin n)} {p b : Fin n}
    (hpb : p < b) :
    firstAvailableSpot (insert p occ) b = firstAvailableSpot occ b := by
  cases h : firstAvailableSpot occ b with
  | none =>
    rw [firstAvailableSpot_eq_none_iff] at h ⊢; exact fun s hbs ↦ Finset.mem_insert_of_mem (h s hbs)
  | some q =>
    obtain ⟨hbq, hqnot, hprev⟩ := firstAvailableSpot_eq_some_iff.mp h
    have hqne : q ≠ p := ne_of_gt (lt_of_lt_of_le hpb hbq)
    exact firstAvailableSpot_eq_some_iff.mpr ⟨hbq, by simp [hqne, hqnot],
      fun s hbs hsq ↦ Finset.mem_insert_of_mem (hprev s hbs hsq)⟩

private lemma firstAvailableSpot_eq_of_mem_Ico {n : ℕ} {occ : Finset (Fin n)} {a b : Fin n}
    (hab : a ≤ b) (hmem : ∀ s : Fin n, a ≤ s → s < b → s ∈ occ) :
    firstAvailableSpot occ a = firstAvailableSpot occ b := by
  cases h : firstAvailableSpot occ b with
  | none =>
    rw [firstAvailableSpot_eq_none_iff] at h ⊢
    exact fun s has ↦ if hsb : s < b then hmem s has hsb else h s (le_of_not_gt hsb)
  | some q =>
    obtain ⟨hbq, hqnot, hprev⟩ := firstAvailableSpot_eq_some_iff.mp h
    exact firstAvailableSpot_eq_some_iff.mpr ⟨hab.trans hbq, hqnot, fun s has hsq ↦
      if hsb : s < b then hmem s has hsb else hprev s (le_of_not_gt hsb) hsq⟩

private def parkStep {n : ℕ} (O : Finset (Fin n)) (u : Fin n) : Finset (Fin n) :=
  O ∪ (firstAvailableSpot O u).elim ∅ singleton

private lemma parkStep_eq_of_eq_none {n : ℕ} {O : Finset (Fin n)} {u : Fin n}
    (h : firstAvailableSpot O u = none) : parkStep O u = O := by simp [parkStep, h]

private lemma parkStep_eq_insert_of_eq_some {n : ℕ} {O : Finset (Fin n)} {u p : Fin n}
    (h : firstAvailableSpot O u = some p) : parkStep O u = insert p O := by
  ext x; simp [parkStep, h]

private lemma parkStep_comm_of_le {n : ℕ} (O : Finset (Fin n)) {a b : Fin n} (hab : a ≤ b) :
    parkStep (parkStep O a) b = parkStep (parkStep O b) a := by
  cases ha : firstAvailableSpot O a with
  | none =>
    have hb : firstAvailableSpot O b = none := firstAvailableSpot_eq_none_iff.mpr fun s hbs ↦
      firstAvailableSpot_eq_none_iff.mp ha s (hab.trans hbs)
    rw [parkStep_eq_of_eq_none ha, parkStep_eq_of_eq_none hb, parkStep_eq_of_eq_none ha]
  | some pa =>
    obtain ⟨hapa, hpa_not, hpa_prev⟩ := firstAvailableSpot_eq_some_iff.mp ha
    rw [parkStep_eq_insert_of_eq_some ha]
    by_cases hpab : pa < b
    · have hb_ins := firstAvailableSpot_insert_of_lt (occ := O) hpab
      cases hb : firstAvailableSpot O b with
      | none =>
        rw [parkStep_eq_of_eq_none (hb_ins.trans hb), parkStep_eq_of_eq_none hb,
          parkStep_eq_insert_of_eq_some ha]
      | some pb =>
        obtain ⟨hbpb, _, _⟩ := firstAvailableSpot_eq_some_iff.mp hb
        have hpane : pa ≠ pb := ne_of_lt (lt_of_lt_of_le hpab hbpb)
        have ha_ins : firstAvailableSpot (insert pb O) a = some pa :=
          firstAvailableSpot_eq_some_iff.mpr ⟨hapa, by simp [hpane, hpa_not],
            fun s has hspa ↦ Finset.mem_insert_of_mem (hpa_prev s has hspa)⟩
        rw [parkStep_eq_insert_of_eq_some (hb_ins.trans hb), parkStep_eq_insert_of_eq_some hb,
          parkStep_eq_insert_of_eq_some ha_ins, Finset.insert_comm]
    · have hbpa : b ≤ pa := le_of_not_gt hpab
      have hb : firstAvailableSpot O b = some pa := firstAvailableSpot_eq_some_iff.mpr
        ⟨hbpa, hpa_not, fun s hbs hspa ↦ hpa_prev s (hab.trans hbs) hspa⟩
      rw [parkStep_eq_insert_of_eq_some hb]
      have hab_eq : firstAvailableSpot (insert pa O) a = firstAvailableSpot (insert pa O) b :=
        firstAvailableSpot_eq_of_mem_Ico hab fun s has hsb ↦
          Finset.mem_insert_of_mem (hpa_prev s has (lt_of_lt_of_le hsb hbpa))
      simp [parkStep, hab_eq]

private lemma parkStep_comm {n : ℕ} (O : Finset (Fin n)) (u v : Fin n) :
    parkStep (parkStep O u) v = parkStep (parkStep O v) u :=
  (le_total u v).elim (parkStep_comm_of_le O) fun hvu ↦ (parkStep_comm_of_le O hvu).symm

private def parkSetList {n : ℕ} : Finset (Fin n) → List (Fin n) → Finset (Fin n)
  | O, [] => O
  | O, u :: L => parkSetList (parkStep O u) L

private lemma parkSetList_append {n : ℕ} (O : Finset (Fin n)) (L₁ L₂ : List (Fin n)) :
    parkSetList O (L₁ ++ L₂) = parkSetList (parkSetList O L₁) L₂ := by
  induction L₁ generalizing O with
  | nil => rfl
  | cons u L₁ ih => exact ih (parkStep O u)

private lemma parkSetList_perm {n : ℕ} {L₁ L₂ : List (Fin n)} (hp : L₁.Perm L₂)
    (O : Finset (Fin n)) : parkSetList O L₁ = parkSetList O L₂ := by
  induction hp generalizing O with
  | nil => rfl
  | cons u _ ih => exact ih (parkStep O u)
  | swap u v L => simp only [parkSetList, parkStep_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ O).trans (ih₂ O)

private lemma mem_parkSetList_iff_of_lt {n : ℕ} {O : Finset (Fin n)} {v : List (Fin n)} {s : Fin n}
    (hv : ∀ y ∈ v, s < y) : s ∈ parkSetList O v ↔ s ∈ O := by
  induction v generalizing O with
  | nil => rfl
  | cons y v ih =>
    simp only [parkSetList]; rw [ih (fun z hz ↦ hv z (List.mem_cons_of_mem y hz))]
    have hsy : s < y := hv y List.mem_cons_self
    cases hy : firstAvailableSpot O y with
    | none => rw [parkStep_eq_of_eq_none hy]
    | some p =>
      rw [parkStep_eq_insert_of_eq_some hy, Finset.mem_insert]
      simp [ne_of_lt (lt_of_lt_of_le hsy (le_of_firstAvailableSpot_eq_some hy))]

private def classicalOccupiedAll {m n : ℕ} (x : Fin m → Fin n) : Finset (Fin n) :=
  Finset.univ.biUnion fun i : Fin m ↦ (classicalOutcome x i).elim ∅ singleton

private lemma mem_classicalOccupiedAll {m n : ℕ} {x : Fin m → Fin n} {p : Fin n} :
    p ∈ classicalOccupiedAll x ↔ ∃ i : Fin m, classicalOutcome x i = some p := by
  simp [classicalOccupiedAll, mem_option_elim_singleton]

private lemma classicalOccupiedAll_belowTuple_congr {r n k d₁ d₂ : ℕ} (w : Fin r → Fin n)
    (hd₁ : (belowSubseq k w).length = d₁) (hd₂ : (belowSubseq k w).length = d₂) :
    classicalOccupiedAll (belowTuple k w hd₁) = classicalOccupiedAll (belowTuple k w hd₂) := by
  cases hd₁.symm.trans hd₂; rfl

private lemma isRectParkingFunction_belowTuple_congr {r n k d₁ d₂ : ℕ} (w : Fin r → Fin n)
    (hd₁ : (belowSubseq k w).length = d₁) (hd₂ : (belowSubseq k w).length = d₂) :
    IsRectParkingFunction (belowTuple k w hd₁) ↔ IsRectParkingFunction (belowTuple k w hd₂) := by
  cases hd₁.symm.trans hd₂; rfl

private lemma ofFn_eq_ofFn_castSucc_append {β : Type*} {m : ℕ} (f : Fin (m + 1) → β) :
    List.ofFn f = List.ofFn (f ∘ Fin.castSucc) ++ [f (Fin.last m)] := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.ofFn_succ, ih (fun i ↦ f i.succ), List.ofFn_succ, List.cons_append]; rfl

private lemma classicalOccupiedAll_eq_parkSetList {m n : ℕ} (x : Fin m → Fin n) :
    classicalOccupiedAll x = parkSetList ∅ (List.ofFn x) := by
  induction m with
  | zero => ext p; simp [classicalOccupiedAll, parkSetList]
  | succ m ih =>
    rw [ofFn_eq_ofFn_castSucc_append, parkSetList_append, ← ih (x ∘ Fin.castSucc)]
    simp only [parkSetList]
    have hocc_last : classicalOccupiedBefore x (Fin.last m) =
        classicalOccupiedAll (x ∘ Fin.castSucc) := by
      ext p; simp only [mem_classicalOccupiedBefore, mem_classicalOccupiedAll]
      refine ⟨fun ⟨k, hk, hkp⟩ ↦ ⟨⟨k.1, hk⟩, ?_⟩, fun ⟨r, hrp⟩ ↦ ⟨r.castSucc, r.2,
        (classicalOutcome_castLE (Nat.le_succ m) x r).symm.trans hrp⟩⟩
      have hc := classicalOutcome_castLE (Nat.le_succ m) x ⟨k.1, hk⟩
      rwa [show Fin.castLE (Nat.le_succ m) ⟨k.1, hk⟩ = k from Fin.ext rfl, hkp] at hc
    have hout_last : classicalOutcome x (Fin.last m) =
        firstAvailableSpot (classicalOccupiedAll (x ∘ Fin.castSucc)) (x (Fin.last m)) := by
      rw [classicalOutcome_eq_firstAvailableSpot, hocc_last]
    ext p; simp only [mem_classicalOccupiedAll, parkStep, Finset.mem_union,
      mem_option_elim_singleton, ← hout_last]
    refine ⟨fun ⟨i, hip⟩ ↦ Fin.lastCases (fun hlast ↦ Or.inr hlast)
        (fun r hr ↦ Or.inl ⟨r, (classicalOutcome_castLE (Nat.le_succ m) x r).trans hr⟩) i hip, ?_⟩
    rintro (⟨r, hrp⟩ | hlast)
    · exact ⟨r.castSucc, (classicalOutcome_castLE (Nat.le_succ m) x r).symm.trans hrp⟩
    · exact ⟨Fin.last m, hlast⟩

private lemma cons_perm_append_singleton {β : Type*} (a : β) (L : List β) :
    (a :: L).Perm (L ++ [a]) := by
  induction L with
  | nil => exact List.Perm.refl [a]
  | cons b L ih => exact (List.Perm.swap b a L).trans (ih.cons b)

private lemma classicalOccupiedAll_prependFirst {m n : ℕ} (hm : 1 ≤ m) (a₁ : Fin n)
    (w : Fin (m - 1) → Fin n) :
    classicalOccupiedAll (prependFirst hm a₁ w) = parkStep (classicalOccupiedAll w) a₁ := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  have hofFn : List.ofFn (prependFirst hm a₁ w) = a₁ :: List.ofFn w := by
    rw [List.ofFn_succ]; exact congrArg₂ List.cons (prependFirst_zero hm a₁ w)
      (congrArg List.ofFn (funext fun i ↦ prependFirst_succ hm a₁ w i))
  rw [classicalOccupiedAll_eq_parkSetList, hofFn,
    parkSetList_perm (cons_perm_append_singleton a₁ (List.ofFn w)),
    parkSetList_append, ← classicalOccupiedAll_eq_parkSetList]; rfl

private lemma perm_of_mem_shuffleWords {β : Type*} {u v z : List β}
    (hz : z ∈ List.shuffleWords u v) : z.Perm (u ++ v) := by
  induction u generalizing v z with
  | nil => simp only [List.shuffleWords_nil_left, List.mem_singleton] at hz; subst hz; rfl
  | cons a u ihu =>
    induction v generalizing z with
    | nil => simp only [List.shuffleWords_nil_right, List.mem_singleton] at hz; subst hz; simp
    | cons b v ihv =>
      rw [List.shuffleWords_cons_cons, List.mem_append, List.mem_map, List.mem_map] at hz
      rcases hz with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
      · exact (ihu hw).cons a
      · exact ((ihv hw).cons b).trans List.perm_middle.symm

private lemma classicalOutcome_postcomp_castLE {d k' n : ℕ} (hkn : k' ≤ n) {α : Fin d → Fin k'}
    (hα : IsRectParkingFunction α) (i : Fin d) :
    classicalOutcome (Fin.castLE hkn ∘ α) i = (classicalOutcome α i).map (Fin.castLE hkn) := by
  have hall := (forall_classicalOutcome_isSome_iff_isRectParkingFunction α).mpr hα
  induction hd : i.1 using Nat.strong_induction_on generalizing i with
  | _ r ih =>
    subst hd; obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (hall i)
    obtain ⟨hαp, hp_not, hp_prev⟩ := classicalOutcome_eq_some_iff.mp hp
    have hocc_iff : ∀ s : Fin n, s ∈ classicalOccupiedBefore (Fin.castLE hkn ∘ α) i ↔
        ∃ t : Fin k', Fin.castLE hkn t = s ∧ t ∈ classicalOccupiedBefore α i := fun s ↦ by
      rw [mem_classicalOccupiedBefore]; refine ⟨fun ⟨c, hci, hcs⟩ ↦ ?_, fun ⟨t, ht_eq, ht_mem⟩ ↦ ?_⟩
      · rw [ih c.1 hci c rfl] at hcs; obtain ⟨t, hct, ht_eq⟩ := Option.map_eq_some_iff.mp hcs
        exact ⟨t, ht_eq, mem_classicalOccupiedBefore.mpr ⟨c, hci, hct⟩⟩
      · subst ht_eq; obtain ⟨c, hci, hct⟩ := mem_classicalOccupiedBefore.mp ht_mem
        exact ⟨c, hci, by rw [ih c.1 hci c rfl, hct]; rfl⟩
    rw [hp, Option.map_some]
    refine classicalOutcome_eq_some_iff.mpr ⟨Fin.le_def.mpr hαp, ?_, fun s has hsp ↦ ?_⟩
    · rw [hocc_iff]; rintro ⟨t, ht_eq, ht_mem⟩
      exact hp_not (Fin.castLE_injective hkn ht_eq ▸ ht_mem)
    · exact (hocc_iff s).mpr ⟨⟨s.1, lt_trans (Fin.lt_def.mp hsp) p.2⟩, Fin.ext rfl,
        hp_prev _ (Fin.le_def.mp has) (Fin.lt_def.mp hsp)⟩

private lemma mem_classicalOccupiedAll_lt_of_mem_parkingShuffles {m' n k : ℕ}
    {w : Fin (m' - 1) → Fin n} (hw : w ∈ parkingShuffles m' n k) (s : Fin (k - 1)) :
    (⟨s.1, lt_of_lt_of_le s.2 ((Nat.sub_le k 1).trans
      (isParkingShuffle_iff.mp (mem_parkingShuffles.mp hw)).2.2.1)⟩ : Fin n) ∈
        classicalOccupiedAll w ↔
      s ∈ classicalOccupiedAll (belowTuple k w (length_belowSubseq_of_mem_parkingShuffles hw)) := by
  obtain ⟨_, _, hkn, _, α, β, hα, _, hshuf⟩ := isParkingShuffle_iff.mp (mem_parkingShuffles.mp hw)
  have hbt : belowTuple k w (length_belowSubseq_of_mem_parkingShuffles hw) = α :=
    List.ofFn_injective ((ofFn_belowTuple k w _).trans
      (belowSubseq_eq_ofFn_of_mem_shuffleWords hkn hshuf))
  let emb₁ : Fin (k - 1) → Fin n := Fin.castLE ((Nat.sub_le k 1).trans hkn)
  have hpark : parkSetList ∅ (List.ofFn fun i ↦ (⟨(α i).1, by omega⟩ : Fin n)) =
      classicalOccupiedAll (emb₁ ∘ α) := (classicalOccupiedAll_eq_parkSetList (emb₁ ∘ α)).symm
  let v := List.ofFn fun i : Fin (n - k) ↦ (⟨(β i).1 + k, by omega⟩ : Fin n)
  rw [hbt, classicalOccupiedAll_eq_parkSetList w,
    parkSetList_perm (perm_of_mem_shuffleWords hshuf), parkSetList_append, hpark]
  have hv_gt : ∀ y ∈ v, emb₁ s < y := fun y hy ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    exact Fin.lt_def.mpr (by have := s.2; dsimp [emb₁]; omega)
  change emb₁ s ∈ parkSetList (classicalOccupiedAll (emb₁ ∘ α)) v ↔ s ∈ classicalOccupiedAll α
  rw [mem_parkSetList_iff_of_lt hv_gt, mem_classicalOccupiedAll, mem_classicalOccupiedAll]
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, hi⟩ ↦
    ⟨i, by rw [classicalOutcome_postcomp_castLE ((Nat.sub_le k 1).trans hkn) hα i, hi]; rfl⟩⟩
  rw [classicalOutcome_postcomp_castLE ((Nat.sub_le k 1).trans hkn) hα i] at hi
  obtain ⟨t, hit, ht_eq⟩ := Option.map_eq_some_iff.mp hi
  exact ⟨i, Fin.castLE_injective _ ht_eq ▸ hit⟩

/-! ### Stepwise `(m - 2)`-metered reduction and characterization theorems -/

private lemma isMeteredParkingFunction_sub_two_iff_initCars {m n : ℕ} (hm : 2 < m)
    (α : Fin m → Fin n) :
    IsMeteredParkingFunction (m - 2) α ↔ IsRectParkingFunction (initCars α) ∧
      ∃ s : Fin n, α ⟨m - 1, by omega⟩ ≤ s ∧
        s ∉ (classicalOccupiedAll (initCars α)).erase (α ⟨0, by omega⟩) := by
  have hcast_eq : initCars α = α ∘ Fin.castLE (by omega : m - 1 ≤ m) := rfl
  have hclass_init : meteredOutcome (m - 2) (initCars α) = classicalOutcome (initCars α) :=
    meteredOutcome_eq_classicalOutcome_of_le (by omega : (m - 1) - 1 ≤ m - 2) (initCars α)
  have hprefix_out : ∀ r : Fin (m - 1),
      meteredOutcome (m - 2) α ⟨r.1, by omega⟩ = classicalOutcome (initCars α) r := fun r ↦ by
    have hc := meteredOutcome_castLE (m - 2) (by omega : m - 1 ≤ m) α r
    rw [← hcast_eq, hclass_init] at hc; exact hc.symm
  let lastCar : Fin m := ⟨m - 1, by omega⟩
  have hocc_last : ∀ _ : IsRectParkingFunction (initCars α), meteredOccupiedBefore (m - 2) α
      lastCar = (classicalOccupiedAll (initCars α)).erase (α ⟨0, by omega⟩) := fun _ ↦ by
    let c₀ : Fin (m - 1) := ⟨0, by omega⟩
    have hc₀_out : classicalOutcome (initCars α) c₀ = some (α ⟨0, by omega⟩) :=
      classicalOutcome_zero (initCars α) (by omega)
    ext p; simp only [mem_meteredOccupiedBefore, Finset.mem_erase, mem_classicalOccupiedAll]
    refine ⟨fun ⟨k, hk_lt, hk_win, hkp⟩ ↦ ?_, fun ⟨hp_ne, r, hr_out⟩ ↦ ?_⟩
    · dsimp only [lastCar] at hk_lt hk_win; let r : Fin (m - 1) := ⟨k.1, hk_lt⟩
      have hr_out : classicalOutcome (initCars α) r = some p :=
        (hprefix_out r).symm.trans (show meteredOutcome (m - 2) α ⟨r.1, by omega⟩ = some p from hkp)
      refine ⟨fun hp_eq ↦ ?_, r, hr_out⟩
      have hv := congrArg Fin.val (classicalOutcome_injective_of_eq_some hr_out (hp_eq ▸ hc₀_out))
      dsimp only [r, c₀] at hv; omega
    · have hr_ne : r.1 ≠ 0 := fun hr0 ↦ hp_ne (Option.some.inj
        ((show r = c₀ from Fin.ext hr0) ▸ hr_out |>.symm.trans hc₀_out))
      exact ⟨⟨r.1, by omega⟩, r.2, by dsimp [lastCar]; omega, (hprefix_out r).trans hr_out⟩
  refine ⟨fun hα ↦ ?_, fun ⟨hrect, hex⟩ ↦ ?_⟩
  · have hrect : IsRectParkingFunction (initCars α) :=
      (forall_classicalOutcome_isSome_iff_isRectParkingFunction (initCars α)).mp fun r ↦ by
        rw [← hprefix_out r]; exact hα ⟨r.1, by omega⟩
    exact ⟨hrect, hocc_last hrect ▸ meteredOutcome_isSome_iff.mp (hα lastCar)⟩
  · rw [isMeteredParkingFunction_iff]; intro i
    by_cases hi : i.1 < m - 1
    · rw [show i = ⟨i.1, by omega⟩ from Fin.ext rfl, hprefix_out ⟨i.1, hi⟩]
      exact (forall_classicalOutcome_isSome_iff_isRectParkingFunction (initCars α)).mpr
        hrect ⟨i.1, hi⟩
    · rwa [show i = lastCar from Fin.ext (by dsimp [lastCar]; omega),
        meteredOutcome_isSome_iff, hocc_last hrect]

/-- **Shuffle characterization of `(m - 2)`-metered `(m, n)`-parking functions**:
for `2 < m ≤ n + 1` and `α : Fin m → Fin n` with `midCars α ∈ Sh_{m - 1}(k - 1, n - k)` and `j`
equal to the shuffle parameter of its `< k` subsequence when `m ≤ n` (and `j = 0` when `m = n + 1`),
`α` is an `(m - 2)`-metered `(m, n)`-parking function if and only if either `a_1 ≤ j ∧ a_m ≤ k` or
`j < a_1 ≤ k ∧ a_m ≤ a_1` (where `a_1 = (α 0).1 + 1` and `a_m = (α (m - 1)).1 + 1`). -/
theorem isMeteredParkingFunction_sub_two_iff_of_parkingShuffles {m n k j : ℕ} (hm : 2 < m)
    (hmn : m ≤ n + 1) {α : Fin m → Fin n} (hmid : midCars α ∈ parkingShuffles (m - 1) n k)
    (hj : if m ≤ n then
        belowTuple k (midCars α) (length_belowSubseq_midCars_of_mem_parkingShuffles hmid) ∈
          parkingShuffles (m + k - 1 - n) (k - 1) j else j = 0) :
    IsMeteredParkingFunction (m - 2) α ↔
      ((α ⟨0, by omega⟩).1 + 1 ≤ j ∧ (α ⟨m - 1, by omega⟩).1 + 1 ≤ k) ∨
        (j < (α ⟨0, by omega⟩).1 + 1 ∧ (α ⟨0, by omega⟩).1 + 1 ≤ k ∧
          (α ⟨m - 1, by omega⟩).1 + 1 ≤ (α ⟨0, by omega⟩).1 + 1) := by
  set a₁ : Fin n := α ⟨0, by omega⟩; set aₘ : Fin n := α ⟨m - 1, by omega⟩; let w := midCars α
  obtain ⟨hm1, hk1, hkn, hsum_k, _⟩ := isParkingShuffle_iff.mp (mem_parkingShuffles.mp hmid)
  let k₀ : Fin n := ⟨k - 1, by omega⟩
  have hk₀_val : k₀.1 = k - 1 := rfl; have hk₀_succ : k₀.1 + 1 = k := by omega
  have hA_w : validFirstEntries hm1 w = Finset.Iic k₀ :=
    (validFirstEntries_eq_Iic_iff_mem_parkingShuffles hm1 (by omega : m - 1 ≤ n) w k₀).mpr
      (hk₀_succ ▸ hmid)
  have hrect_iff : IsRectParkingFunction (initCars α) ↔ a₁ ≤ k₀ := by
    rw [initCars_eq_prependFirst (by omega : 2 ≤ m) α, ← mem_validFirstEntries, hA_w,
      Finset.mem_Iic]
  rw [isMeteredParkingFunction_sub_two_iff_initCars hm α, hrect_iff]
  by_cases hle_n : m ≤ n
  · simp only [hle_n, ↓reduceIte] at hj
    obtain ⟨_, hj1, hjk1, _, _⟩ := isParkingShuffle_iff.mp (mem_parkingShuffles.mp hj)
    let j₀ : Fin n := ⟨j - 1, by omega⟩; let j' : Fin (k - 1) := ⟨j - 1, by omega⟩
    have hj₀_val : j₀.1 = j - 1 := rfl; have hj'_succ : j'.1 + 1 = j := by dsimp [j']; omega
    have hj₀_lt_k₀ : j₀ < k₀ := Fin.lt_def.mpr (by omega)
    obtain ⟨_, hk₀_unocc_f, hgt_k₀_f⟩ :=
      (mem_parkingShuffles_iff_classicalOutcome hm1 (by omega : m - 1 ≤ n) w k₀).mp
        (hk₀_succ ▸ hmid)
    have hk₀_not_Ow : k₀ ∉ classicalOccupiedAll w := by
      rw [mem_classicalOccupiedAll]; push Not; exact hk₀_unocc_f
    have hgt_k₀_Ow : ∀ s : Fin n, k₀ < s → s ∈ classicalOccupiedAll w :=
      fun s hs ↦ mem_classicalOccupiedAll.mpr (hgt_k₀_f s hs)
    let bt := belowTuple k w (length_belowSubseq_midCars_of_mem_parkingShuffles hmid)
    obtain ⟨_, hj'_unocc_f, hgt_j'_f⟩ :=
      (mem_parkingShuffles_iff_classicalOutcome (by omega : 1 ≤ m + k - 1 - n)
        (by omega : m + k - 1 - n ≤ k - 1) bt j').mp (hj'_succ ▸ hj)
    have hbt_occ := classicalOccupiedAll_belowTuple_congr w
      (length_belowSubseq_midCars_of_mem_parkingShuffles hmid)
      (length_belowSubseq_of_mem_parkingShuffles hmid)
    have hj₀_not_Ow : j₀ ∉ classicalOccupiedAll w := fun hj₀_in ↦ by
      have hmem := (mem_classicalOccupiedAll_lt_of_mem_parkingShuffles hmid j').mp hj₀_in
      rw [← hbt_occ, mem_classicalOccupiedAll] at hmem; obtain ⟨i, hi⟩ := hmem
      exact hj'_unocc_f i hi
    have hbetw_Ow : ∀ s : Fin n, j₀ < s → s < k₀ → s ∈ classicalOccupiedAll w := fun s hjs hsk ↦ by
      let t : Fin (k - 1) := ⟨s.1, Fin.lt_def.mp hsk⟩
      have ht_in : t ∈ classicalOccupiedAll bt :=
        mem_classicalOccupiedAll.mpr (hgt_j'_f t (Fin.lt_def.mpr (Fin.lt_def.mp hjs)))
      rw [hbt_occ] at ht_in
      exact (mem_classicalOccupiedAll_lt_of_mem_parkingShuffles hmid t).mpr ht_in
    rw [initCars_eq_prependFirst (by omega : 2 ≤ m) α, classicalOccupiedAll_prependFirst hm1 a₁ w]
    by_cases ha₁j : a₁ ≤ j₀
    · have ha₁k : a₁ ≤ k₀ := ha₁j.trans (le_of_lt hj₀_lt_k₀)
      have hsub : classicalOccupiedAll w ⊆ Finset.univ.erase j₀ := fun s hs ↦
        Finset.mem_erase.mpr ⟨fun heq ↦ hj₀_not_Ow (heq ▸ hs), Finset.mem_univ s⟩
      have herase_j₀ : firstAvailableSpot (Finset.univ.erase j₀) a₁ = some j₀ :=
        firstAvailableSpot_eq_some_iff.mpr ⟨ha₁j, Finset.notMem_erase j₀ _,
          fun s _ hslt ↦ Finset.mem_erase.mpr ⟨ne_of_lt hslt, Finset.mem_univ s⟩⟩
      obtain ⟨p, hp_spot, hp_le⟩ := exists_le_of_subset_of_firstAvailableSpot_eq_some hsub herase_j₀
      rw [parkStep_eq_insert_of_eq_some hp_spot]
      have hk₀_not_er : k₀ ∉ (insert p (classicalOccupiedAll w)).erase a₁ := by
        rw [Finset.mem_erase, Finset.mem_insert]; rintro ⟨_, rfl | hk_in⟩
        exacts [not_lt_of_ge hp_le hj₀_lt_k₀, hk₀_not_Ow hk_in]
      have hgt_er : ∀ s : Fin n, k₀ < s → s ∈ (insert p (classicalOccupiedAll w)).erase a₁ :=
        fun s hks ↦ Finset.mem_erase.mpr
          ⟨ne_of_gt (lt_of_le_of_lt ha₁k hks), Finset.mem_insert_of_mem (hgt_k₀_Ow s hks)⟩
      have hex_iff : (∃ s : Fin n, aₘ ≤ s ∧ s ∉ (insert p (classicalOccupiedAll w)).erase a₁) ↔
          aₘ ≤ k₀ :=
        ⟨fun ⟨s, hms, hs_not⟩ ↦ le_of_not_gt fun hks ↦ hs_not (hgt_er s (lt_of_lt_of_le hks hms)),
          fun hmk ↦ ⟨k₀, hmk, hk₀_not_er⟩⟩
      rw [hex_iff]; have ha₁j_val : a₁.1 ≤ j - 1 := Fin.le_def.mp ha₁j
      refine ⟨fun ⟨_, hmk⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨_, _⟩ ↦ ⟨ha₁k, Fin.le_def.mpr (by omega)⟩)
        fun ⟨_, _⟩ ↦ by omega⟩
      have hmk_val : aₘ.1 ≤ k - 1 := Fin.le_def.mp hmk; exact Or.inl ⟨by omega, by omega⟩
    · have hj_lt_a₁ : j₀ < a₁ := lt_of_not_ge ha₁j; have hj_lt_val : j - 1 < a₁.1 := hj_lt_a₁
      by_cases ha₁k : a₁ ≤ k₀
      · have hspot_k₀ : firstAvailableSpot (classicalOccupiedAll w) a₁ = some k₀ :=
          firstAvailableSpot_eq_some_iff.mpr ⟨ha₁k, hk₀_not_Ow,
            fun s has hsk ↦ hbetw_Ow s (lt_of_lt_of_le hj_lt_a₁ has) hsk⟩
        rw [parkStep_eq_insert_of_eq_some hspot_k₀]
        have hgt_a₁_er : ∀ s : Fin n, a₁ < s →
            s ∈ (insert k₀ (classicalOccupiedAll w)).erase a₁ := fun s has ↦ by
          refine Finset.mem_erase.mpr ⟨ne_of_gt has, ?_⟩
          rcases lt_trichotomy s k₀ with hsk | rfl | hks
          · exact Finset.mem_insert_of_mem (hbetw_Ow s (lt_trans hj_lt_a₁ has) hsk)
          · exact Finset.mem_insert_self k₀ _
          · exact Finset.mem_insert_of_mem (hgt_k₀_Ow s hks)
        have hex_iff : (∃ s : Fin n, aₘ ≤ s ∧ s ∉ (insert k₀ (classicalOccupiedAll w)).erase a₁) ↔
            aₘ ≤ a₁ :=
          ⟨fun ⟨s, hms, hs_not⟩ ↦
            le_of_not_gt fun has ↦ hs_not (hgt_a₁_er s (lt_of_lt_of_le has hms)),
            fun hma ↦ ⟨a₁, hma, Finset.notMem_erase a₁ _⟩⟩
        rw [hex_iff]; have ha₁k_val : a₁.1 ≤ k - 1 := Fin.le_def.mp ha₁k
        refine ⟨fun ⟨_, hma⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨_, _⟩ ↦ by omega)
          fun ⟨_, _, _⟩ ↦ ⟨ha₁k, Fin.le_def.mpr (by omega)⟩⟩
        have hma_val : aₘ.1 ≤ a₁.1 := Fin.le_def.mp hma; exact Or.inr ⟨by omega, by omega, by omega⟩
      · have hk_lt_val : k - 1 < a₁.1 := Fin.lt_def.mp (lt_of_not_ge ha₁k)
        exact ⟨fun ⟨h, _⟩ ↦ absurd h ha₁k,
          fun h ↦ h.elim (fun ⟨_, _⟩ ↦ by omega) fun ⟨_, _, _⟩ ↦ by omega⟩
  · simp only [hle_n, ↓reduceIte] at hj; subst hj; have hm1_eq : m - 1 = n := by omega
    by_cases ha₁k : a₁ ≤ k₀
    · have hrect : IsRectParkingFunction (initCars α) := hrect_iff.mpr ha₁k
      have huniv : classicalOccupiedAll (initCars α) = Finset.univ := by
        ext s; simp only [mem_classicalOccupiedAll, Finset.mem_univ, iff_true]
        let x : Fin n → Fin n := initCars α ∘ Fin.cast hm1_eq.symm
        have hx_pf : IsParkingFunction x := (isRectParkingFunction_same_iff x).mp
          (isRectParkingFunction_comp_injective (Fin.cast_injective hm1_eq.symm) hrect)
        obtain ⟨i, hi⟩ := exists_classicalOutcome_eq_some_of_isParkingFunction x hx_pf s
        refine ⟨Fin.cast hm1_eq.symm i, ?_⟩
        have hcongr : classicalOutcome x i =
            classicalOutcome (initCars α) (Fin.cast hm1_eq.symm i) := by
          clear hi hx_pf; cases hm1_eq; rfl
        exact hcongr.symm.trans hi
      rw [huniv]
      have hex_iff : (∃ s : Fin n, aₘ ≤ s ∧ s ∉ (Finset.univ : Finset (Fin n)).erase a₁) ↔
          aₘ ≤ a₁ := by
        refine ⟨fun ⟨s, hms, hs_not⟩ ↦ ?_, fun hma ↦ ⟨a₁, hma, Finset.notMem_erase a₁ _⟩⟩
        have hsa : s = a₁ := by_contra fun hne ↦ hs_not (Finset.mem_erase.mpr ⟨hne, by simp⟩)
        exact hsa ▸ hms
      rw [hex_iff]; have ha₁k_val : a₁.1 ≤ k - 1 := Fin.le_def.mp ha₁k
      refine ⟨fun ⟨_, hma⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨_, _⟩ ↦ by omega)
        fun ⟨_, _, _⟩ ↦ ⟨ha₁k, Fin.le_def.mpr (by omega)⟩⟩
      have hma_val : aₘ.1 ≤ a₁.1 := Fin.le_def.mp hma
      exact Or.inr ⟨Nat.succ_pos a₁.1, by omega, by omega⟩
    · have hk_lt_val : k - 1 < a₁.1 := Fin.lt_def.mp (lt_of_not_ge ha₁k)
      exact ⟨fun ⟨h, _⟩ ↦ absurd h ha₁k,
        fun h ↦ h.elim (fun ⟨_, _⟩ ↦ by omega) fun ⟨_, _, _⟩ ↦ by omega⟩

/-- **Unconditional shuffle characterization of `(m - 2)`-metered `(m, n)`-parking functions**:
for `2 < m ≤ n + 1`, `α ∈ MPF_{m, n}(m - 2)` iff there exist (unique) parameters `k, j : ℕ` placing
`midCars α` in `parkingShuffles (m - 1) n k`, its `< k` subsequence in
`parkingShuffles (m + k - 1 - n) (k - 1) j` when `m ≤ n` (`j = 0` when `m = n + 1`), and
`(α 0, α (m - 1))` in the valid end-car region. -/
theorem isMeteredParkingFunction_sub_two_iff {m n : ℕ} (hm : 2 < m) (hmn : m ≤ n + 1)
    (α : Fin m → Fin n) :
    IsMeteredParkingFunction (m - 2) α ↔
      ∃ (k j : ℕ) (hmid : midCars α ∈ parkingShuffles (m - 1) n k),
        (if m ≤ n then
          belowTuple k (midCars α) (length_belowSubseq_midCars_of_mem_parkingShuffles hmid) ∈
            parkingShuffles (m + k - 1 - n) (k - 1) j else j = 0) ∧
        (((α ⟨0, by omega⟩).1 + 1 ≤ j ∧ (α ⟨m - 1, by omega⟩).1 + 1 ≤ k) ∨
          (j < (α ⟨0, by omega⟩).1 + 1 ∧ (α ⟨0, by omega⟩).1 + 1 ≤ k ∧
            (α ⟨m - 1, by omega⟩).1 + 1 ≤ (α ⟨0, by omega⟩).1 + 1)) := by
  refine ⟨fun hα ↦ ?_, fun ⟨k, j, hmid, hj, hcond⟩ ↦
    (isMeteredParkingFunction_sub_two_iff_of_parkingShuffles hm hmn hmid hj).mpr hcond⟩
  have hrect_init : IsRectParkingFunction (initCars α) :=
    (isMeteredParkingFunction_sub_two_iff_initCars hm α).mp hα |>.1
  have hmid_rect : IsRectParkingFunction (midCars α) := by
    have hinj : Function.Injective (fun i : Fin (m - 2) ↦ (⟨i.1 + 1, by omega⟩ : Fin (m - 1))) :=
      fun a b h ↦ Fin.ext (Nat.add_right_cancel (congrArg Fin.val h))
    have hcomp : (initCars α ∘ fun i : Fin (m - 2) ↦ ⟨i.1 + 1, by omega⟩) = midCars α :=
      funext fun _ ↦ rfl
    exact hcomp ▸ isRectParkingFunction_comp_injective hinj hrect_init
  obtain ⟨k₀, hmid_k₀, _⟩ := existsUnique_mem_parkingShuffles (by omega : 1 ≤ m - 1)
    (by omega : m - 1 ≤ n) (mem_rectParkingFunctions.mpr hmid_rect)
  by_cases hle_n : m ≤ n
  · obtain ⟨_, hk1, hkn, hsum_k, _⟩ := isParkingShuffle_iff.mp (mem_parkingShuffles.mp hmid_k₀)
    have hbt_rect : belowTuple (k₀.1 + 1) (midCars α)
        (length_belowSubseq_midCars_of_mem_parkingShuffles hmid_k₀) ∈
          rectParkingFunctions (m + (k₀.1 + 1) - 1 - n - 1) (k₀.1 + 1 - 1) :=
      mem_rectParkingFunctions.mpr ((isRectParkingFunction_belowTuple_congr (midCars α)
        (length_belowSubseq_midCars_of_mem_parkingShuffles hmid_k₀)
        (length_belowSubseq_of_mem_parkingShuffles hmid_k₀)).mpr
          (mem_rectParkingFunctions.mp (belowTuple_mem_rectParkingFunctions hmid_k₀)))
    obtain ⟨j₀, hj₀_mem, _⟩ := existsUnique_mem_parkingShuffles
      (by omega : 1 ≤ m + (k₀.1 + 1) - 1 - n)
      (by omega : m + (k₀.1 + 1) - 1 - n ≤ k₀.1 + 1 - 1) hbt_rect
    have hj_cond : (if m ≤ n then belowTuple (k₀.1 + 1) (midCars α)
          (length_belowSubseq_midCars_of_mem_parkingShuffles hmid_k₀) ∈
          parkingShuffles (m + (k₀.1 + 1) - 1 - n) (k₀.1 + 1 - 1) (j₀.1 + 1)
        else j₀.1 + 1 = 0) := by simp only [hle_n, ↓reduceIte]; exact hj₀_mem
    exact ⟨k₀.1 + 1, j₀.1 + 1, hmid_k₀, hj_cond,
      (isMeteredParkingFunction_sub_two_iff_of_parkingShuffles hm hmn hmid_k₀ hj_cond).mp hα⟩
  · have hj_cond : (if m ≤ n then belowTuple (k₀.1 + 1) (midCars α)
          (length_belowSubseq_midCars_of_mem_parkingShuffles hmid_k₀) ∈
          parkingShuffles (m + (k₀.1 + 1) - 1 - n) (k₀.1 + 1 - 1) 0
        else (0 : ℕ) = 0) := by simp only [hle_n, ↓reduceIte]
    exact ⟨k₀.1 + 1, 0, hmid_k₀, hj_cond,
      (isMeteredParkingFunction_sub_two_iff_of_parkingShuffles hm hmn hmid_k₀ hj_cond).mp hα⟩

end Papers.arxiv_2406_12941
