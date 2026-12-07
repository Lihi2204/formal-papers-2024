module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Papers.arxiv_2407_07051.GridCliqueGadget

import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Excluded Grid Theorem Helper: `GridCrossing`

Internal graph-minor stage supporting the Excluded Grid Theorem for `Papers.arxiv_2407_07051`
under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_07051.ExcludedGrid

open SimpleGraph

open scoped Finset

/-! ### Erdős–Szekeres monotone subsequence theorem and finite two-color Ramsey theorem -/

section ErdosSzekeresAndRamsey

/-- **Erdős–Szekeres theorem**: any sequence of length `a * b + 1` in a linear order contains
either a weakly increasing subsequence of length `a + 1` or a strictly decreasing subsequence
of length `b + 1`. -/
theorem exists_monotone_or_strictAnti_subseq {α : Type*} [LinearOrder α] {a b : ℕ}
    (f : Fin (a * b + 1) → α) :
    (∃ g : Fin (a + 1) → Fin (a * b + 1), StrictMono g ∧ Monotone (f ∘ g)) ∨
    (∃ g : Fin (b + 1) → Fin (a * b + 1), StrictMono g ∧ StrictAnti (f ∘ g)) := by
  classical
  let incSet (i : Fin (a * b + 1)) : Finset ℕ :=
    (Finset.range (a * b + 2)).filter fun l ↦
      ∃ (hl : 0 < l) (g : Fin l → Fin (a * b + 1)),
        StrictMono g ∧ Monotone (f ∘ g) ∧ g ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ = i
  let decSet (i : Fin (a * b + 1)) : Finset ℕ :=
    (Finset.range (a * b + 2)).filter fun l ↦
      ∃ (hl : 0 < l) (g : Fin l → Fin (a * b + 1)),
        StrictMono g ∧ StrictAnti (f ∘ g) ∧ g ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ = i
  have h1_inc (i : Fin (a * b + 1)) : 1 ∈ incSet i := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.zero_lt_one,
      fun _ ↦ i, fun x y hxy ↦ by omega, fun x y _ ↦ le_rfl, rfl⟩
  have h1_dec (i : Fin (a * b + 1)) : 1 ∈ decSet i := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.zero_lt_one,
      fun _ ↦ i, fun x y hxy ↦ by omega, fun x y hxy ↦ by omega, rfl⟩
  let incLen (i : Fin (a * b + 1)) : ℕ := (incSet i).max' ⟨1, h1_inc i⟩
  let decLen (i : Fin (a * b + 1)) : ℕ := (decSet i).max' ⟨1, h1_dec i⟩
  have hinc_pos (i : Fin (a * b + 1)) : 1 ≤ incLen i := Finset.le_max' _ 1 (h1_inc i)
  have hdec_pos (i : Fin (a * b + 1)) : 1 ≤ decLen i := Finset.le_max' _ 1 (h1_dec i)
  by_cases hA : ∃ i, a + 1 ≤ incLen i
  · left
    obtain ⟨i, hi⟩ := hA
    obtain ⟨-, hl, g, hg_sm, hg_m, -⟩ :=
      Finset.mem_filter.mp (Finset.max'_mem (incSet i) ⟨1, h1_inc i⟩)
    let castFin : Fin (a + 1) → Fin (incLen i) := fun x ↦ ⟨x.val, lt_of_lt_of_le x.isLt hi⟩
    exact ⟨g ∘ castFin, fun x y hxy ↦ hg_sm hxy, fun x y hxy ↦ hg_m hxy⟩
  · by_cases hB : ∃ i, b + 1 ≤ decLen i
    · right
      obtain ⟨i, hi⟩ := hB
      obtain ⟨-, hl, g, hg_sm, hg_a, -⟩ :=
        Finset.mem_filter.mp (Finset.max'_mem (decSet i) ⟨1, h1_dec i⟩)
      let castFin : Fin (b + 1) → Fin (decLen i) := fun x ↦ ⟨x.val, lt_of_lt_of_le x.isLt hi⟩
      exact ⟨g ∘ castFin, fun x y hxy ↦ hg_sm hxy, fun x y hxy ↦ hg_a hxy⟩
    · exfalso
      push Not at hA hB
      let pair (i : Fin (a * b + 1)) : Fin a × Fin b :=
        (⟨incLen i - 1, by have := hinc_pos i; have := hA i; omega⟩,
         ⟨decLen i - 1, by have := hdec_pos i; have := hB i; omega⟩)
      have hcard : Fintype.card (Fin a × Fin b) < Fintype.card (Fin (a * b + 1)) := by
        simp [Fintype.card_prod]
      obtain ⟨i, j, hij_ne, hp_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt pair hcard
      wlog hij : i < j generalizing i j
      · exact this j i hij_ne.symm hp_eq.symm (lt_of_le_of_ne (not_lt.mp hij) hij_ne.symm)
      have hinc_eq : incLen i = incLen j := by
        have h1 : incLen i - 1 = incLen j - 1 :=
          congrArg (fun p : Fin a × Fin b ↦ p.1.val) hp_eq
        have := hinc_pos i; have := hinc_pos j; omega
      have hdec_eq : decLen i = decLen j := by
        have h2 : decLen i - 1 = decLen j - 1 :=
          congrArg (fun p : Fin a × Fin b ↦ p.2.val) hp_eq
        have := hdec_pos i; have := hdec_pos j; omega
      rcases le_or_gt (f i) (f j) with hf_le | hf_gt
      · obtain ⟨-, hl, g, hg_sm, hg_m, hg_last⟩ :=
          Finset.mem_filter.mp (Finset.max'_mem (incSet i) ⟨1, h1_inc i⟩)
        let l := incLen i
        let g' : Fin (l + 1) → Fin (a * b + 1) := fun x ↦
          if hx : x.val < l then g ⟨x.val, hx⟩ else j
        have hg'_sm : StrictMono g' := by
          intro x y hxy
          by_cases hx : x.val < l <;> by_cases hy : y.val < l
          · simp only [g', hx, hy, ↓reduceDIte]; exact hg_sm hxy
          · simp only [g', hx, hy, ↓reduceDIte]
            have hle : g ⟨x.val, hx⟩ ≤ g ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ :=
              hg_sm.monotone (show (⟨x.val, hx⟩ : Fin l) ≤ ⟨l - 1, _⟩ by
                change x.val ≤ l - 1; omega)
            exact lt_of_le_of_lt (hle.trans_eq hg_last) hij
          · omega
          · omega
        have hg'_m : Monotone (f ∘ g') := by
          intro x y hxy
          by_cases hx : x.val < l <;> by_cases hy : y.val < l
          · simp only [Function.comp_apply, g', hx, hy, ↓reduceDIte]; exact hg_m hxy
          · simp only [Function.comp_apply, g', hx, hy, ↓reduceDIte]
            have hle : f (g ⟨x.val, hx⟩) ≤ f (g ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩) :=
              hg_m (show (⟨x.val, hx⟩ : Fin l) ≤ ⟨l - 1, _⟩ by change x.val ≤ l - 1; omega)
            exact (hle.trans_eq (congrArg f hg_last)).trans hf_le
          · omega
          · simp only [Function.comp_apply, g', hx, hy, ↓reduceDIte]; exact le_rfl
        have hlt_len : l + 1 < a * b + 2 := by
          have hinj : Fintype.card (Fin (l + 1)) ≤ Fintype.card (Fin (a * b + 1)) :=
            Fintype.card_le_of_injective g' hg'_sm.injective
          simp only [Fintype.card_fin] at hinj; omega
        have hmem_j : l + 1 ∈ incSet j := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_len, Nat.succ_pos l, g', hg'_sm,
            hg'_m, ?_⟩
          simp [g']
        have hle_j : l + 1 ≤ incLen j := Finset.le_max' (incSet j) (l + 1) hmem_j
        omega
      · obtain ⟨_, hl, g, hg_sm, hg_a, hg_last⟩ :=
          Finset.mem_filter.mp (Finset.max'_mem (decSet i) ⟨1, h1_dec i⟩)
        let l := decLen i
        let g' : Fin (l + 1) → Fin (a * b + 1) := fun x ↦
          if hx : x.val < l then g ⟨x.val, hx⟩ else j
        have hg'_sm : StrictMono g' := by
          intro x y hxy
          by_cases hx : x.val < l <;> by_cases hy : y.val < l
          · simp only [g', hx, hy, ↓reduceDIte]; exact hg_sm hxy
          · simp only [g', hx, hy, ↓reduceDIte]
            have hle : g ⟨x.val, hx⟩ ≤ g ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩ :=
              hg_sm.monotone (show (⟨x.val, hx⟩ : Fin l) ≤ ⟨l - 1, _⟩ by
                change x.val ≤ l - 1; omega)
            exact lt_of_le_of_lt (hle.trans_eq hg_last) hij
          · omega
          · omega
        have hg'_a : StrictAnti (f ∘ g') := by
          intro x y hxy
          by_cases hx : x.val < l <;> by_cases hy : y.val < l
          · simp only [Function.comp_apply, g', hx, hy, ↓reduceDIte]; exact hg_a hxy
          · simp only [Function.comp_apply, g', hx, hy, ↓reduceDIte]
            have hge : f (g ⟨l - 1, Nat.sub_lt hl Nat.zero_lt_one⟩) ≤ f (g ⟨x.val, hx⟩) :=
              hg_a.antitone (show (⟨x.val, hx⟩ : Fin l) ≤ ⟨l - 1, _⟩ by
                change x.val ≤ l - 1; omega)
            exact lt_of_lt_of_le hf_gt ((congrArg f hg_last).symm.trans_le hge)
          · omega
          · omega
        have hlt_len : l + 1 < a * b + 2 := by
          have hinj : Fintype.card (Fin (l + 1)) ≤ Fintype.card (Fin (a * b + 1)) :=
            Fintype.card_le_of_injective g' hg'_sm.injective
          simp only [Fintype.card_fin] at hinj; omega
        have hmem_j : l + 1 ∈ decSet j := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_len, Nat.succ_pos l, g', hg'_sm,
            hg'_a, ?_⟩
          simp [g']
        have hle_j : l + 1 ≤ decLen j := Finset.le_max' (decSet j) (l + 1) hmem_j
        omega

/-- Injective form of the Erdős–Szekeres theorem: every injective sequence of length `a * b + 1`
contains either a strictly increasing subsequence of length `a + 1` or a strictly decreasing
subsequence of length `b + 1`. -/
theorem exists_strictMono_or_strictAnti_subseq_of_injective {α : Type*} [LinearOrder α] {a b : ℕ}
    {f : Fin (a * b + 1) → α} (hf : Function.Injective f) :
    (∃ g : Fin (a + 1) → Fin (a * b + 1), StrictMono g ∧ StrictMono (f ∘ g)) ∨
    (∃ g : Fin (b + 1) → Fin (a * b + 1), StrictMono g ∧ StrictAnti (f ∘ g)) := by
  rcases exists_monotone_or_strictAnti_subseq f with ⟨g, hg, hm⟩ | hdec
  · exact Or.inl ⟨g, hg, hm.strictMono_of_injective (hf.comp hg.injective)⟩
  · exact Or.inr hdec

/-- Explicit upper bound for the two-color finite Ramsey number. -/
@[expose] def ramseyNumber : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | 1, _ + 1 => 1
  | _ + 2, 1 => 1
  | s + 2, t + 2 => ramseyNumber (s + 1) (t + 2) + ramseyNumber (s + 2) (t + 1)

private lemma one_le_ramseyNumber {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    1 ≤ ramseyNumber s t := by
  induction s generalizing t with
  | zero => omega
  | succ s ihs =>
    cases s with
    | zero =>
      cases t with
      | zero => omega
      | succ t => simp [ramseyNumber]
    | succ s =>
      cases t with
      | zero => omega
      | succ t =>
        cases t with
        | zero => simp [ramseyNumber]
        | succ t =>
          have hrec : ramseyNumber (s + 2) (t + 2) =
              ramseyNumber (s + 1) (t + 2) + ramseyNumber (s + 2) (t + 1) := by
            simp [ramseyNumber]
          have h1 : 1 ≤ ramseyNumber (s + 1) (t + 2) := ihs (by omega) (by omega)
          rw [show s + 1 + 1 = s + 2 from rfl, show t + 1 + 1 = t + 2 from rfl, hrec]
          omega

private lemma exists_monochromatic_of_ramseyNumber_aux.{u} :
    ∀ (n s t : ℕ), s + t ≤ n →
      ∀ {ι : Type u} [Fintype ι] (c : ι → ι → Bool),
        (∀ x y, c x y = c y x) → ramseyNumber s t ≤ Fintype.card ι →
        (∃ S : Finset ι, #S = s ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y = true) ∨
        (∃ T : Finset ι, #T = t ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x y = false) := by
  intro n
  induction n with
  | zero =>
    intro s t hst ι _ c _ _
    have hs : s = 0 := by omega
    subst hs
    exact Or.inl ⟨∅, rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | succ n ih =>
    intro s t hst ι _ c hsym hcard
    classical
    match s, t with
    | 0, _ => exact Or.inl ⟨∅, rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | _, 0 => exact Or.inr ⟨∅, rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    | 1, t + 1 =>
      have h1 : ramseyNumber 1 (t + 1) = 1 := by simp [ramseyNumber]
      have hpos : 0 < Fintype.card ι := by omega
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
      exact Or.inl ⟨{v}, Finset.card_singleton v, fun x hx y hy hne ↦
        (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim⟩
    | s + 2, 1 =>
      have h1 : ramseyNumber (s + 2) 1 = 1 := by simp [ramseyNumber]
      have hpos : 0 < Fintype.card ι := by omega
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
      exact Or.inr ⟨{v}, Finset.card_singleton v, fun x hx y hy hne ↦
        (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim⟩
    | s + 2, t + 2 =>
      have hr_pos : 1 ≤ ramseyNumber (s + 2) (t + 2) :=
        one_le_ramseyNumber (by omega) (by omega)
      have hpos : 0 < Fintype.card ι := lt_of_lt_of_le hr_pos hcard
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp hpos
      let rest : Finset ι := Finset.univ.erase v
      let red : Finset ι := rest.filter fun x ↦ c v x = true
      let blue : Finset ι := rest.filter fun x ↦ c v x = false
      have hsum : #red + #blue = Fintype.card ι - 1 := by
        have hdisj : Disjoint red blue := by
          refine Finset.disjoint_left.mpr fun x hxr hxb ↦ ?_
          have h1 := (Finset.mem_filter.mp hxr).2
          have h2 := (Finset.mem_filter.mp hxb).2
          rw [h1] at h2; cases h2
        have hunion : red ∪ blue = rest := by
          ext x; simp only [red, blue, Finset.mem_union, Finset.mem_filter]
          cases hcvx : c v x <;> simp
        rw [← Finset.card_union_of_disjoint hdisj, hunion,
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
      have hrec : ramseyNumber (s + 2) (t + 2) =
          ramseyNumber (s + 1) (t + 2) + ramseyNumber (s + 2) (t + 1) := by
        simp [ramseyNumber]
      by_cases hred : ramseyNumber (s + 1) (t + 2) ≤ #red
      · have hcard_red : ramseyNumber (s + 1) (t + 2) ≤ Fintype.card {x // x ∈ red} := by
          simpa using hred
        rcases ih (s + 1) (t + 2) (by omega) (fun x y : {x // x ∈ red} ↦ c x.1 y.1)
            (fun x y ↦ hsym x.1 y.1) hcard_red with ⟨S, hScard, hS⟩ | ⟨T, hTcard, hT⟩
        · have hv_not : v ∉ S.map ⟨Subtype.val, Subtype.val_injective⟩ := by
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
            rintro ⟨x, hx⟩ - hxv
            exact (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1 hxv
          refine Or.inl ⟨insert v (S.map ⟨Subtype.val, Subtype.val_injective⟩), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hv_not, Finset.card_map, hScard]
          · intro x hx y hy hne
            rcases Finset.mem_insert.mp hx with hxv | hxS <;>
              rcases Finset.mem_insert.mp hy with hyv | hyS
            · exact (hne (hxv.trans hyv.symm)).elim
            · obtain ⟨⟨y', hy'⟩, -, rfl⟩ := Finset.mem_map.mp hyS
              rw [hxv]; exact (Finset.mem_filter.mp hy').2
            · obtain ⟨⟨x', hx'⟩, -, rfl⟩ := Finset.mem_map.mp hxS
              rw [hyv, hsym]; exact (Finset.mem_filter.mp hx').2
            · obtain ⟨⟨x', hx'⟩, hxS', rfl⟩ := Finset.mem_map.mp hxS
              obtain ⟨⟨y', hy'⟩, hyS', rfl⟩ := Finset.mem_map.mp hyS
              exact hS ⟨x', hx'⟩ hxS' ⟨y', hy'⟩ hyS' (fun heq ↦ hne (congrArg Subtype.val heq))
        · refine Or.inr ⟨T.map ⟨Subtype.val, Subtype.val_injective⟩,
            by rw [Finset.card_map, hTcard], fun x hx y hy hne ↦ ?_⟩
          obtain ⟨⟨x', hx'⟩, hxT, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨⟨y', hy'⟩, hyT, rfl⟩ := Finset.mem_map.mp hy
          exact hT ⟨x', hx'⟩ hxT ⟨y', hy'⟩ hyT (fun heq ↦ hne (congrArg Subtype.val heq))
      · have hblue : ramseyNumber (s + 2) (t + 1) ≤ #blue := by omega
        have hcard_blue : ramseyNumber (s + 2) (t + 1) ≤ Fintype.card {x // x ∈ blue} := by
          simpa using hblue
        rcases ih (s + 2) (t + 1) (by omega) (fun x y : {x // x ∈ blue} ↦ c x.1 y.1)
            (fun x y ↦ hsym x.1 y.1) hcard_blue with ⟨S, hScard, hS⟩ | ⟨T, hTcard, hT⟩
        · refine Or.inl ⟨S.map ⟨Subtype.val, Subtype.val_injective⟩,
            by rw [Finset.card_map, hScard], fun x hx y hy hne ↦ ?_⟩
          obtain ⟨⟨x', hx'⟩, hxS, rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨⟨y', hy'⟩, hyS, rfl⟩ := Finset.mem_map.mp hy
          exact hS ⟨x', hx'⟩ hxS ⟨y', hy'⟩ hyS (fun heq ↦ hne (congrArg Subtype.val heq))
        · have hv_not : v ∉ T.map ⟨Subtype.val, Subtype.val_injective⟩ := by
            simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
            rintro ⟨x, hx⟩ - hxv
            exact (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1 hxv
          refine Or.inr ⟨insert v (T.map ⟨Subtype.val, Subtype.val_injective⟩), ?_, ?_⟩
          · rw [Finset.card_insert_of_notMem hv_not, Finset.card_map, hTcard]
          · intro x hx y hy hne
            rcases Finset.mem_insert.mp hx with hxv | hxT <;>
              rcases Finset.mem_insert.mp hy with hyv | hyT
            · exact (hne (hxv.trans hyv.symm)).elim
            · obtain ⟨⟨y', hy'⟩, -, rfl⟩ := Finset.mem_map.mp hyT
              rw [hxv]; exact (Finset.mem_filter.mp hy').2
            · obtain ⟨⟨x', hx'⟩, -, rfl⟩ := Finset.mem_map.mp hxT
              rw [hyv, hsym]; exact (Finset.mem_filter.mp hx').2
            · obtain ⟨⟨x', hx'⟩, hxT', rfl⟩ := Finset.mem_map.mp hxT
              obtain ⟨⟨y', hy'⟩, hyT', rfl⟩ := Finset.mem_map.mp hyT
              exact hT ⟨x', hx'⟩ hxT' ⟨y', hy'⟩ hyT' (fun heq ↦ hne (congrArg Subtype.val heq))

/-- **Two-color finite Ramsey theorem**: for any symmetric `Bool`-coloring of pairs on a finite
type `ι` of cardinality at least `ramseyNumber s t`, there is either a `true`-monochromatic subset
of size `s` or a `false`-monochromatic subset of size `t`. -/
theorem exists_monochromatic_of_ramseyNumber {s t : ℕ} {ι : Type*} [Fintype ι]
    (c : ι → ι → Bool) (hsym : ∀ x y, c x y = c y x)
    (hcard : ramseyNumber s t ≤ Fintype.card ι) :
    (∃ S : Finset ι, #S = s ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → c x y = true) ∨
    (∃ T : Finset ι, #T = t ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → c x y = false) :=
  exists_monochromatic_of_ramseyNumber_aux (s + t) s t le_rfl c hsym hcard

end ErdosSzekeresAndRamsey

/-! ### Ordered crossing paths to rectangular grid minors -/

section CrossingPathsGridMinor

variable {V : Type*}

private lemma connected_induce_segment {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    (G.induce {z : V | ∃ t, a ≤ t ∧ t ≤ b ∧ p.getVert t = z}).Connected := by
  let S : Set V := {z : V | ∃ t, a ≤ t ∧ t ≤ b ∧ p.getVert t = z}
  have hmem (t : ℕ) (ht1 : a ≤ t) (ht2 : t ≤ b) : p.getVert t ∈ S := ⟨t, ht1, ht2, rfl⟩
  have hreach (t : ℕ) (ht1 : a ≤ t) (ht2 : t ≤ b) :
      (G.induce S).Reachable ⟨p.getVert a, hmem a le_rfl hab⟩ ⟨p.getVert t, hmem t ht1 ht2⟩ := by
    induction t with
    | zero =>
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero ht1
      subst ha0; exact Reachable.refl _
    | succ t ih =>
      by_cases hta : a ≤ t
      · have hadj : G.Adj (p.getVert t) (p.getVert (t + 1)) :=
          p.adj_getVert_succ (by omega)
        have hadjS : (G.induce S).Adj ⟨p.getVert t, hmem t hta (by omega)⟩
            ⟨p.getVert (t + 1), hmem (t + 1) ht1 ht2⟩ := hadj
        exact (ih hta (by omega)).trans hadjS.reachable
      · have heq : a = t + 1 := by omega
        subst heq; exact Reachable.refl _
  refine (connected_iff _).mpr ⟨fun ⟨x, tx, htx1, htx2, hx⟩ ⟨y, ty, hty1, hty2, hy⟩ ↦ ?_,
    ⟨⟨p.getVert a, hmem a le_rfl hab⟩⟩⟩
  have rx : (G.induce S).Reachable ⟨p.getVert a, hmem a le_rfl hab⟩ ⟨x, tx, htx1, htx2, hx⟩ := by
    convert hreach tx htx1 htx2 using 1; exact Subtype.ext hx.symm
  have ry : (G.induce S).Reachable ⟨p.getVert a, hmem a le_rfl hab⟩ ⟨y, ty, hty1, hty2, hy⟩ := by
    convert hreach ty hty1 hty2 using 1; exact Subtype.ext hy.symm
  exact rx.symm.trans ry

private lemma connected_induce_union_of_inter_nonempty {G : SimpleGraph V} {S₁ S₂ : Set V}
    (h₁ : (G.induce S₁).Connected) (h₂ : (G.induce S₂).Connected)
    (hint : (S₁ ∩ S₂).Nonempty) :
    (G.induce (S₁ ∪ S₂)).Connected := by
  obtain ⟨w, hw₁, hw₂⟩ := hint
  let ι₁ : G.induce S₁ →g G.induce (S₁ ∪ S₂) :=
    { toFun := fun x ↦ ⟨x.1, Or.inl x.2⟩, map_rel' := fun h ↦ h }
  let ι₂ : G.induce S₂ →g G.induce (S₁ ∪ S₂) :=
    { toFun := fun x ↦ ⟨x.1, Or.inr x.2⟩, map_rel' := fun h ↦ h }
  have htoW (x : ↥(S₁ ∪ S₂)) :
      (G.induce (S₁ ∪ S₂)).Reachable ⟨w, Or.inl hw₁⟩ x := by
    rcases x with ⟨v, hv₁ | hv₂⟩
    · exact (h₁.preconnected ⟨w, hw₁⟩ ⟨v, hv₁⟩).map ι₁
    · exact (h₂.preconnected ⟨w, hw₂⟩ ⟨v, hv₂⟩).map ι₂
  exact (connected_iff _).mpr ⟨fun x y ↦ (htoW x).symm.trans (htoW y), ⟨⟨w, Or.inl hw₁⟩⟩⟩

private lemma getVert_inj_of_isPath {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) {i j : ℕ} (hi : i ≤ p.length) (hj : j ≤ p.length)
    (heq : p.getVert i = p.getVert j) : i = j := by
  have hlen : p.support.length = p.length + 1 := Walk.length_support p
  have hi' : i < p.support.length := by omega
  have hj' : j < p.support.length := by omega
  have hgi : p.support[i]'hi' = p.getVert i := (Walk.getVert_eq_support_getElem p hi).symm
  have hgj : p.support[j]'hj' = p.getVert j := (Walk.getVert_eq_support_getElem p hj).symm
  have hfin : (⟨i, hi'⟩ : Fin p.support.length) = ⟨j, hj'⟩ :=
    (List.nodup_iff_injective_getElem.mp hp.support_nodup) (by
      change p.support[i]'hi' = p.support[j]'hj'
      rw [hgi, hgj, heq])
  exact congrArg Fin.val hfin

/-- Given `r` pairwise vertex-disjoint horizontal paths `H` and `r` pairwise vertex-disjoint
vertical paths `Q` in `G` such that every `H i` meets every `Q j`, and the intersections along each
`H i` (resp. `Q j`) occur in strictly increasing order of `j` (resp. `i`), the `r × r` square grid
is a minor of `G`. -/
theorem isMinor_rectGridGraph_of_orderedCrossingPaths {G : SimpleGraph V} {r : ℕ}
    {hu hv : Fin r → V} (H : ∀ i, G.Walk (hu i) (hv i))
    {qu qv : Fin r → V} (Q : ∀ j, G.Walk (qu j) (qv j))
    (hH_path : ∀ i, (H i).IsPath) (hQ_path : ∀ j, (Q j).IsPath)
    (hH_disj : Pairwise fun i₁ i₂ ↦ (H i₁).support.Disjoint (H i₂).support)
    (hQ_disj : Pairwise fun j₁ j₂ ↦ (Q j₁).support.Disjoint (Q j₂).support)
    (hmeet : ∀ i j, ∃ v, v ∈ (H i).support ∧ v ∈ (Q j).support)
    (hH_ord : ∀ i {j₁ j₂ : Fin r}, j₁ < j₂ →
      ∀ {t₁ t₂ : ℕ}, t₁ ≤ (H i).length → t₂ ≤ (H i).length →
        (H i).getVert t₁ ∈ (Q j₁).support → (H i).getVert t₂ ∈ (Q j₂).support → t₁ < t₂)
    (hQ_ord : ∀ j {i₁ i₂ : Fin r}, i₁ < i₂ →
      ∀ {s₁ s₂ : ℕ}, s₁ ≤ (Q j).length → s₂ ≤ (Q j).length →
        (Q j).getVert s₁ ∈ (H i₁).support → (Q j).getVert s₂ ∈ (H i₂).support → s₁ < s₂) :
    IsMinor (squareGridGraph r) G := by
  classical
  have hH_ex (i j : Fin r) : ∃ t, t ≤ (H i).length ∧ (H i).getVert t ∈ (Q j).support := by
    obtain ⟨v, hvH, hvQ⟩ := hmeet i j
    obtain ⟨t, rfl, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hvH
    exact ⟨t, ht, hvQ⟩
  have hQ_ex (i j : Fin r) : ∃ s, s ≤ (Q j).length ∧ (Q j).getVert s ∈ (H i).support := by
    obtain ⟨v, hvH, hvQ⟩ := hmeet i j
    obtain ⟨s, rfl, hs⟩ := Walk.mem_support_iff_exists_getVert.mp hvQ
    exact ⟨s, hs, hvH⟩
  let hStart (i j : Fin r) : ℕ := Nat.find (hH_ex i j)
  let qStart (i j : Fin r) : ℕ := Nat.find (hQ_ex i j)
  have hStart_spec (i j : Fin r) :
      hStart i j ≤ (H i).length ∧ (H i).getVert (hStart i j) ∈ (Q j).support :=
    Nat.find_spec (hH_ex i j)
  have qStart_spec (i j : Fin r) :
      qStart i j ≤ (Q j).length ∧ (Q j).getVert (qStart i j) ∈ (H i).support :=
    Nat.find_spec (hQ_ex i j)
  have hStart_le (i j : Fin r) {t : ℕ} (ht : t ≤ (H i).length)
      (hm : (H i).getVert t ∈ (Q j).support) :
      hStart i j ≤ t := Nat.find_min' (hH_ex i j) ⟨ht, hm⟩
  have qStart_le (i j : Fin r) {s : ℕ} (hs : s ≤ (Q j).length)
      (hm : (Q j).getVert s ∈ (H i).support) :
      qStart i j ≤ s := Nat.find_min' (hQ_ex i j) ⟨hs, hm⟩
  have hStart_lt (i : Fin r) {j₁ j₂ : Fin r} (hj : j₁ < j₂) : hStart i j₁ < hStart i j₂ :=
    hH_ord i hj (hStart_spec i j₁).1 (hStart_spec i j₂).1 (hStart_spec i j₁).2 (hStart_spec i j₂).2
  have qStart_lt (j : Fin r) {i₁ i₂ : Fin r} (hi : i₁ < i₂) : qStart i₁ j < qStart i₂ j :=
    hQ_ord j hi (qStart_spec i₁ j).1 (qStart_spec i₂ j).1 (qStart_spec i₁ j).2 (qStart_spec i₂ j).2
  let hEnd (i j : Fin r) : ℕ :=
    if hj : j.val + 1 < r then hStart i ⟨j.val + 1, hj⟩ - 1 else (H i).length
  let qEnd (i j : Fin r) : ℕ :=
    if hi : i.val + 1 < r then qStart ⟨i.val + 1, hi⟩ j - 1 else (Q j).length
  have hStart_le_hEnd (i j : Fin r) : hStart i j ≤ hEnd i j := by
    dsimp [hEnd]
    split_ifs with hj
    · have hlt := hStart_lt i (show j < ⟨j.val + 1, hj⟩ from Nat.lt_succ_self j.val)
      omega
    · exact (hStart_spec i j).1
  have hEnd_le_len (i j : Fin r) : hEnd i j ≤ (H i).length := by
    dsimp [hEnd]
    split_ifs with hj
    · exact (Nat.sub_le _ _).trans (hStart_spec i ⟨j.val + 1, hj⟩).1
    · exact le_rfl
  have qStart_le_qEnd (i j : Fin r) : qStart i j ≤ qEnd i j := by
    dsimp [qEnd]
    split_ifs with hi
    · have hlt := qStart_lt j (show i < ⟨i.val + 1, hi⟩ from Nat.lt_succ_self i.val)
      omega
    · exact (qStart_spec i j).1
  have qEnd_le_len (i j : Fin r) : qEnd i j ≤ (Q j).length := by
    dsimp [qEnd]
    split_ifs with hi
    · exact (Nat.sub_le _ _).trans (qStart_spec ⟨i.val + 1, hi⟩ j).1
    · exact le_rfl
  let HSeg (i j : Fin r) : Set V :=
    {z : V | ∃ t, hStart i j ≤ t ∧ t ≤ hEnd i j ∧ (H i).getVert t = z}
  let QSeg (i j : Fin r) : Set V :=
    {z : V | ∃ s, qStart i j ≤ s ∧ s ≤ qEnd i j ∧ (Q j).getVert s = z}
  let B (p : Fin r × Fin r) : Set V := HSeg p.1 p.2 ∪ QSeg p.1 p.2
  have hHSeg_sub (i j : Fin r) : HSeg i j ⊆ {v | v ∈ (H i).support} := by
    rintro z ⟨t, -, -, rfl⟩; exact Walk.getVert_mem_support _ _
  have hQSeg_sub (i j : Fin r) : QSeg i j ⊆ {v | v ∈ (Q j).support} := by
    rintro z ⟨s, -, -, rfl⟩; exact Walk.getVert_mem_support _ _
  have hmem_HSeg_of_inter (i j : Fin r) {v : V} (hvH : v ∈ (H i).support)
      (hvQ : v ∈ (Q j).support) : v ∈ HSeg i j := by
    obtain ⟨t, rfl, ht⟩ := Walk.mem_support_iff_exists_getVert.mp hvH
    refine ⟨t, hStart_le i j ht hvQ, ?_, rfl⟩
    dsimp [hEnd]
    split_ifs with hj
    · have hlt := hH_ord i (show j < ⟨j.val + 1, hj⟩ from Nat.lt_succ_self j.val)
        ht (hStart_spec i ⟨j.val + 1, hj⟩).1 hvQ (hStart_spec i ⟨j.val + 1, hj⟩).2
      omega
    · exact ht
  have hmem_QSeg_of_inter (i j : Fin r) {v : V} (hvH : v ∈ (H i).support)
      (hvQ : v ∈ (Q j).support) : v ∈ QSeg i j := by
    obtain ⟨s, rfl, hs⟩ := Walk.mem_support_iff_exists_getVert.mp hvQ
    refine ⟨s, qStart_le i j hs hvH, ?_, rfl⟩
    dsimp [qEnd]
    split_ifs with hi
    · have hlt := hQ_ord j (show i < ⟨i.val + 1, hi⟩ from Nat.lt_succ_self i.val)
        hs (qStart_spec ⟨i.val + 1, hi⟩ j).1 hvH (qStart_spec ⟨i.val + 1, hi⟩ j).2
      omega
    · exact hs
  have hHSeg_eq_col {i j j' : Fin r} {v : V} (hv : v ∈ HSeg i j) (hvQ : v ∈ (Q j').support) :
      j = j' := by
    obtain ⟨t, ht1, ht2, rfl⟩ := hv
    have ht_len : t ≤ (H i).length := ht2.trans (hEnd_le_len i j)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hj1 : j.val + 1 < r := lt_of_le_of_lt hlt j'.isLt
      have h1 : hEnd i j = hStart i ⟨j.val + 1, hj1⟩ - 1 := by simp [hEnd, hj1]
      have hpos : hStart i j < hStart i ⟨j.val + 1, hj1⟩ :=
        hStart_lt i (show j < ⟨j.val + 1, hj1⟩ from Nat.lt_succ_self j.val)
      have h2 : hStart i ⟨j.val + 1, hj1⟩ ≤ t := by
        rcases eq_or_lt_of_le (show (⟨j.val + 1, hj1⟩ : Fin r) ≤ j' from hlt) with heq | hlt'
        · subst heq; exact hStart_le i _ ht_len hvQ
        · exact (hH_ord i hlt' (hStart_spec i _).1 ht_len (hStart_spec i _).2 hvQ).le
      omega
    · have hlt' := hH_ord i hgt ht_len (hStart_spec i j).1 hvQ (hStart_spec i j).2
      omega
  have hQSeg_eq_row {i i' j : Fin r} {v : V} (hv : v ∈ QSeg i j) (hvH : v ∈ (H i').support) :
      i = i' := by
    obtain ⟨s, hs1, hs2, rfl⟩ := hv
    have hs_len : s ≤ (Q j).length := hs2.trans (qEnd_le_len i j)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hi1 : i.val + 1 < r := lt_of_le_of_lt hlt i'.isLt
      have h1 : qEnd i j = qStart ⟨i.val + 1, hi1⟩ j - 1 := by simp [qEnd, hi1]
      have hpos : qStart i j < qStart ⟨i.val + 1, hi1⟩ j :=
        qStart_lt j (show i < ⟨i.val + 1, hi1⟩ from Nat.lt_succ_self i.val)
      have h2 : qStart ⟨i.val + 1, hi1⟩ j ≤ s := by
        rcases eq_or_lt_of_le (show (⟨i.val + 1, hi1⟩ : Fin r) ≤ i' from hlt) with heq | hlt'
        · subst heq; exact qStart_le _ j hs_len hvH
        · exact (hQ_ord j hlt' (qStart_spec _ j).1 hs_len (qStart_spec _ j).2 hvH).le
      omega
    · have hlt' := hQ_ord j hgt hs_len (qStart_spec i j).1 hvH (qStart_spec i j).2
      omega
  refine (isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨i, j⟩
    obtain ⟨v, hvH, hvQ⟩ := hmeet i j
    exact ⟨v, Or.inl (hmem_HSeg_of_inter i j hvH hvQ)⟩
  · rintro ⟨i, j⟩
    obtain ⟨v, hvH, hvQ⟩ := hmeet i j
    exact connected_induce_union_of_inter_nonempty
      (connected_induce_segment (H i) (hStart_le_hEnd i j) (hEnd_le_len i j))
      (connected_induce_segment (Q j) (qStart_le_qEnd i j) (qEnd_le_len i j))
      ⟨v, hmem_HSeg_of_inter i j hvH hvQ, hmem_QSeg_of_inter i j hvH hvQ⟩
  · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hne
    refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    rcases hv₁ with hvH₁ | hvQ₁ <;> rcases hv₂ with hvH₂ | hvQ₂
    · by_cases hi : i₁ = i₂
      · subst hi
        have hj : j₁ ≠ j₂ := fun h ↦ hne (Prod.ext rfl h)
        obtain ⟨t₁, ht₁a, ht₁b, htv₁⟩ := hvH₁
        obtain ⟨t₂, ht₂a, ht₂b, htv₂⟩ := hvH₂
        dsimp only at ht₁a ht₁b ht₂a ht₂b htv₁ htv₂
        have ht_eq : t₁ = t₂ := getVert_inj_of_isPath (hH_path i₁)
          (ht₁b.trans (hEnd_le_len i₁ j₁)) (ht₂b.trans (hEnd_le_len i₁ j₂))
          (htv₁.trans htv₂.symm)
        subst ht_eq
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · have hj1 : j₁.val + 1 < r := lt_of_le_of_lt hlt j₂.isLt
          have h1 : hEnd i₁ j₁ = hStart i₁ ⟨j₁.val + 1, hj1⟩ - 1 := by simp [hEnd, hj1]
          have hpos : hStart i₁ j₁ < hStart i₁ ⟨j₁.val + 1, hj1⟩ :=
            hStart_lt i₁ (show j₁ < ⟨j₁.val + 1, hj1⟩ from Nat.lt_succ_self j₁.val)
          have h2 : hStart i₁ ⟨j₁.val + 1, hj1⟩ ≤ hStart i₁ j₂ := by
            rcases eq_or_lt_of_le (show (⟨j₁.val + 1, hj1⟩ : Fin r) ≤ j₂ from hlt) with heq | hlt'
            · subst heq; exact le_rfl
            · exact (hStart_lt i₁ hlt').le
          omega
        · have hj2 : j₂.val + 1 < r := lt_of_le_of_lt hgt j₁.isLt
          have h1 : hEnd i₁ j₂ = hStart i₁ ⟨j₂.val + 1, hj2⟩ - 1 := by simp [hEnd, hj2]
          have hpos : hStart i₁ j₂ < hStart i₁ ⟨j₂.val + 1, hj2⟩ :=
            hStart_lt i₁ (show j₂ < ⟨j₂.val + 1, hj2⟩ from Nat.lt_succ_self j₂.val)
          have h2 : hStart i₁ ⟨j₂.val + 1, hj2⟩ ≤ hStart i₁ j₁ := by
            rcases eq_or_lt_of_le (show (⟨j₂.val + 1, hj2⟩ : Fin r) ≤ j₁ from hgt) with heq | hlt'
            · subst heq; exact le_rfl
            · exact (hStart_lt i₁ hlt').le
          omega
      · exact hH_disj hi (hHSeg_sub i₁ j₁ hvH₁) (hHSeg_sub i₂ j₂ hvH₂)
    · have hj : j₁ = j₂ := hHSeg_eq_col hvH₁ (hQSeg_sub i₂ j₂ hvQ₂)
      have hi : i₂ = i₁ := hQSeg_eq_row hvQ₂ (hHSeg_sub i₁ j₁ hvH₁)
      exact hne (Prod.ext hi.symm hj)
    · have hi : i₁ = i₂ := hQSeg_eq_row hvQ₁ (hHSeg_sub i₂ j₂ hvH₂)
      have hj : j₂ = j₁ := hHSeg_eq_col hvH₂ (hQSeg_sub i₁ j₁ hvQ₁)
      exact hne (Prod.ext hi hj.symm)
    · by_cases hj : j₁ = j₂
      · subst hj
        have hi : i₁ ≠ i₂ := fun h ↦ hne (Prod.ext h rfl)
        obtain ⟨s₁, hs₁a, hs₁b, hsv₁⟩ := hvQ₁
        obtain ⟨s₂, hs₂a, hs₂b, hsv₂⟩ := hvQ₂
        dsimp only at hs₁a hs₁b hs₂a hs₂b hsv₁ hsv₂
        have hs_eq : s₁ = s₂ := getVert_inj_of_isPath (hQ_path j₁)
          (hs₁b.trans (qEnd_le_len i₁ j₁)) (hs₂b.trans (qEnd_le_len i₂ j₁))
          (hsv₁.trans hsv₂.symm)
        subst hs_eq
        rcases lt_or_gt_of_ne hi with hlt | hgt
        · have hi1 : i₁.val + 1 < r := lt_of_le_of_lt hlt i₂.isLt
          have h1 : qEnd i₁ j₁ = qStart ⟨i₁.val + 1, hi1⟩ j₁ - 1 := by simp [qEnd, hi1]
          have hpos : qStart i₁ j₁ < qStart ⟨i₁.val + 1, hi1⟩ j₁ :=
            qStart_lt j₁ (show i₁ < ⟨i₁.val + 1, hi1⟩ from Nat.lt_succ_self i₁.val)
          have h2 : qStart ⟨i₁.val + 1, hi1⟩ j₁ ≤ qStart i₂ j₁ := by
            rcases eq_or_lt_of_le (show (⟨i₁.val + 1, hi1⟩ : Fin r) ≤ i₂ from hlt) with heq | hlt'
            · subst heq; exact le_rfl
            · exact (qStart_lt j₁ hlt').le
          omega
        · have hi2 : i₂.val + 1 < r := lt_of_le_of_lt hgt i₁.isLt
          have h1 : qEnd i₂ j₁ = qStart ⟨i₂.val + 1, hi2⟩ j₁ - 1 := by simp [qEnd, hi2]
          have hpos : qStart i₂ j₁ < qStart ⟨i₂.val + 1, hi2⟩ j₁ :=
            qStart_lt j₁ (show i₂ < ⟨i₂.val + 1, hi2⟩ from Nat.lt_succ_self i₂.val)
          have h2 : qStart ⟨i₂.val + 1, hi2⟩ j₁ ≤ qStart i₁ j₁ := by
            rcases eq_or_lt_of_le (show (⟨i₂.val + 1, hi2⟩ : Fin r) ≤ i₁ from hgt) with heq | hlt'
            · subst heq; exact le_rfl
            · exact (qStart_lt j₁ hlt').le
          omega
      · exact hQ_disj hj (hQSeg_sub i₁ j₁ hvQ₁) (hQSeg_sub i₂ j₂ hvQ₂)
  · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hadj
    have hcases :
        (i₁ = i₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val)) ∨
        (j₁ = j₂ ∧ (i₁.val + 1 = i₂.val ∨ i₂.val + 1 = i₁.val)) :=
      (squareGridGraph_adj_iff (i₁, j₁) (i₂, j₂)).mp hadj
    have hedge_right (i : Fin r) (j₁ j₂ : Fin r) (hsucc : j₁.val + 1 = j₂.val) :
        ∃ x ∈ B (i, j₁), ∃ y ∈ B (i, j₂), G.Adj x y := by
      have hj1 : j₁.val + 1 < r := hsucc ▸ j₂.isLt
      have hj2_eq : (⟨j₁.val + 1, hj1⟩ : Fin r) = j₂ := Fin.ext hsucc
      have hpos : hStart i j₁ < hStart i j₂ :=
        hStart_lt i (show j₁ < j₂ from by change j₁.val < j₂.val; omega)
      have hEnd_eq : hEnd i j₁ = hStart i j₂ - 1 := by simp [hEnd, hj1, hj2_eq]
      have hlt_len : hEnd i j₁ < (H i).length := by
        have := (hStart_spec i j₂).1; omega
      have hnext : hEnd i j₁ + 1 = hStart i j₂ := by omega
      refine ⟨(H i).getVert (hEnd i j₁), Or.inl ⟨hEnd i j₁, hStart_le_hEnd i j₁, le_rfl, rfl⟩,
        (H i).getVert (hStart i j₂), Or.inl ⟨hStart i j₂, le_rfl, hStart_le_hEnd i j₂, rfl⟩, ?_⟩
      simpa [hnext] using (H i).adj_getVert_succ hlt_len
    have hedge_down (j : Fin r) (i₁ i₂ : Fin r) (hsucc : i₁.val + 1 = i₂.val) :
        ∃ x ∈ B (i₁, j), ∃ y ∈ B (i₂, j), G.Adj x y := by
      have hi1 : i₁.val + 1 < r := hsucc ▸ i₂.isLt
      have hi2_eq : (⟨i₁.val + 1, hi1⟩ : Fin r) = i₂ := Fin.ext hsucc
      have hpos : qStart i₁ j < qStart i₂ j :=
        qStart_lt j (show i₁ < i₂ from by change i₁.val < i₂.val; omega)
      have qEnd_eq : qEnd i₁ j = qStart i₂ j - 1 := by simp [qEnd, hi1, hi2_eq]
      have hlt_len : qEnd i₁ j < (Q j).length := by
        have := (qStart_spec i₂ j).1; omega
      have hnext : qEnd i₁ j + 1 = qStart i₂ j := by omega
      refine ⟨(Q j).getVert (qEnd i₁ j), Or.inr ⟨qEnd i₁ j, qStart_le_qEnd i₁ j, le_rfl, rfl⟩,
        (Q j).getVert (qStart i₂ j), Or.inr ⟨qStart i₂ j, le_rfl, qStart_le_qEnd i₂ j, rfl⟩, ?_⟩
      simpa [hnext] using (Q j).adj_getVert_succ hlt_len
    rcases hcases with ⟨rfl, h | h⟩ | ⟨rfl, h | h⟩
    · exact hedge_right i₁ j₁ j₂ h
    · obtain ⟨x, hx, y, hy, hxy⟩ := hedge_right i₁ j₂ j₁ h
      exact ⟨y, hy, x, hx, hxy.symm⟩
    · exact hedge_down j₁ i₁ i₂ h
    · obtain ⟨x, hx, y, hy, hxy⟩ := hedge_down j₁ i₂ i₁ h
      exact ⟨y, hy, x, hx, hxy.symm⟩

end CrossingPathsGridMinor

end Papers.arxiv_2407_07051.ExcludedGrid
