module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steve Butler, Kimberly Hadaway,
   Victoria Lenius, Preston Martens, and Marshall Moats, "Lucky cars and lucky spots in parking
   functions", arXiv:2412.07873 (v1), https://arxiv.org/abs/2412.07873. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2412_07873.LuckySpotReduction

import PaperLib.Combinatorics.ParkingFunction.Excess
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prefix Truncation and Master Column-Sum Formula for Lucky Spots

Prefix truncation (`luckyPrefixCount`), failing-word inclusion-exclusion (`card_failingWords`,
`validSpotWords_card_rat`), and the master closed-form column-sum identity
`luckySpotCount_master_rat` expressing `(m + 1) ^ (m + 1) * luckySpotCount n ⟨m, _⟩` in terms of
`luckyPrefixCount` (cf. Steve Butler, Kimberly Hadaway, Victoria Lenius, Preston Martens, and
Marshall Moats, *Lucky cars and lucky spots in parking functions*, `lucky.tex`,
`arXiv:2412.07873v1`, Section 3, lines 304–311).

## Main declarations

- `Papers.arxiv_2412_07873.luckyPrefixCount`: number of `(m + 1)`-car preference words making spot
  `m` lucky.
- `Papers.arxiv_2412_07873.luckySpotCount_master_rat`: master closed-form identity for
  `(m + 1) ^ (m + 1) * luckySpotCount n ⟨m, _⟩`.

## Source correspondence

Anchored to `lucky.tex` (`arXiv:2412.07873v1`, Section 3, lines 304–311).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_07873

open Combinatorics

/-! ### Prefix truncation and failing-word decomposition -/

section PrefixCounting

/-- Number of `(m + 1)`-car preference words `p : Fin (m + 1) → Fin (m + 1)` for which the last
spot `m` is lucky. -/
@[expose, nolint defsWithUnderscore] def luckyPrefixCount (m : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin (m + 1) → Fin (m + 1) ↦ hasLuckyLastSpot m (m + 1) p).card

/-- Definitional unfolding of `Papers.arxiv_2412_07873.luckyPrefixCount`. -/
theorem luckyPrefixCount_eq_card (m : ℕ) :
    luckyPrefixCount m =
      (Finset.univ.filter fun p : Fin (m + 1) → Fin (m + 1) ↦
        hasLuckyLastSpot m (m + 1) p).card := rfl

private theorem mem_parkPrefixOccupied_last_of_ge {m ℓ : ℕ} (hmℓ : m + 1 ≤ ℓ)
    (w : Fin ℓ → Fin (m + 1)) :
    ⟨m, Nat.lt_succ_self m⟩ ∈ parkPrefixOccupied w (m + 1) := by
  by_contra hnot
  have hnot_r : ∀ r ≤ m + 1, ⟨m, Nat.lt_succ_self m⟩ ∉ parkPrefixOccupied w r := fun r hr hmem ↦
    hnot (parkPrefixOccupied_mono w hr hmem)
  have hcard : ∀ r ≤ m + 1, (parkPrefixOccupied w r).card = r := by
    intro r hr
    induction r with
    | zero => simp
    | succ r ih =>
      simp only [parkPrefixOccupied_succ, (by omega : r < ℓ), ↓reduceDIte]
      have hm_avail : ⟨m, Nat.lt_succ_self m⟩ ∈ Finset.univ.filter fun k : Fin (m + 1) ↦
          w ⟨r, by omega⟩ ≤ k ∧ k ∉ parkPrefixOccupied w r := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hnot_r r (by omega)⟩
        exact Fin.le_def.mpr (Nat.le_of_lt_succ (w ⟨r, by omega⟩).isLt)
      let avail := Finset.univ.filter fun k : Fin (m + 1) ↦
        w ⟨r, by omega⟩ ≤ k ∧ k ∉ parkPrefixOccupied w r
      have hne : avail.Nonempty := ⟨⟨m, Nat.lt_succ_self m⟩, hm_avail⟩
      let k := avail.min' hne
      have hk_mem := Finset.mem_filter.mp (Finset.min'_mem avail hne)
      have hk : parkOutcome w ⟨r, by omega⟩ = some k :=
        (parkOutcome_eq_some_iff w ⟨r, by omega⟩ k).mpr ⟨hk_mem.2.2, hk_mem.2.1, fun j hle hlt ↦ by
          by_contra hj_not
          exact not_lt.mpr (avail.min'_le j
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle, hj_not⟩)) hlt⟩
      rw [hk]
      have hknot : k ∉ parkPrefixOccupied w r :=
        ((parkOutcome_eq_some_iff w ⟨r, by omega⟩ k).mp hk).1
      rw [Finset.card_insert_of_notMem hknot, ih (by omega)]
  have hsub : parkPrefixOccupied w (m + 1) ⊆
      Finset.univ.erase (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) := fun p hp ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hnot (heq ▸ hp), Finset.mem_univ _⟩
  have hle := Finset.card_le_card hsub
  rw [hcard (m + 1) le_rfl, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin] at hle
  omega

private theorem parkPrefixOccupied_take_eq {m ℓ : ℕ} (hmℓ : m + 1 ≤ ℓ)
    (w : Fin ℓ → Fin (m + 1)) (r : ℕ) (hr : r ≤ m + 1) :
    parkPrefixOccupied w r =
      parkPrefixOccupied (fun a : Fin (m + 1) ↦ w ⟨a.1, by omega⟩) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [parkPrefixOccupied_succ, (by omega : r < ℓ), (by omega : r < m + 1), ↓reduceDIte]
    have hprev := ih (by omega)
    let w' : Fin (m + 1) → Fin (m + 1) := fun a ↦ w ⟨a.1, by omega⟩
    have hpo : parkOutcome w ⟨r, by omega⟩ = parkOutcome w' ⟨r, by omega⟩ := by
      have hw_eq : w ⟨r, by omega⟩ = w' ⟨r, by omega⟩ := rfl
      cases h1 : parkOutcome w ⟨r, by omega⟩ with
      | some k =>
        have hspec := (parkOutcome_eq_some_iff w ⟨r, by omega⟩ k).mp h1
        symm
        rw [parkOutcome_eq_some_iff]
        refine ⟨hprev ▸ hspec.1, hw_eq ▸ hspec.2.1, fun j hle hlt ↦ ?_⟩
        exact hprev ▸ hspec.2.2 j (hw_eq ▸ hle) hlt
      | none =>
        symm; by_contra hne
        obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hne
        have hspec := (parkOutcome_eq_some_iff w' ⟨r, by omega⟩ k).mp hk
        have h1' : parkOutcome w ⟨r, by omega⟩ = some k :=
          (parkOutcome_eq_some_iff w ⟨r, by omega⟩ k).mpr
            ⟨hprev.symm ▸ hspec.1, hw_eq.symm ▸ hspec.2.1,
              fun j hle hlt ↦ hprev.symm ▸ hspec.2.2 j (hw_eq.symm ▸ hle) hlt⟩
        rw [h1] at h1'; cases h1'
    rw [hpo, hprev]

private theorem hasLuckyLastSpot_iff_take {m ℓ : ℕ} (hmℓ : m + 1 ≤ ℓ)
    (w : Fin ℓ → Fin (m + 1)) :
    hasLuckyLastSpot m ℓ w ↔
      hasLuckyLastSpot m (m + 1) (fun a : Fin (m + 1) ↦ w ⟨a.1, by omega⟩) := by
  constructor
  · rintro ⟨r, hwr, hnot⟩
    have hr_lt : r.1 < m + 1 := by
      by_contra hge
      have hge' : m + 1 ≤ r.1 := not_lt.mp hge
      exact hnot (parkPrefixOccupied_mono w hge' (mem_parkPrefixOccupied_last_of_ge hmℓ w))
    refine ⟨⟨r.1, hr_lt⟩, hwr, ?_⟩
    rw [← parkPrefixOccupied_take_eq hmℓ w r.1 (by omega)]
    exact hnot
  · rintro ⟨a, hwa, hnot⟩
    refine ⟨⟨a.1, by omega⟩, hwa, ?_⟩
    rw [parkPrefixOccupied_take_eq hmℓ w a.1 (by omega)]
    exact hnot

private theorem card_filter_hasLuckyLastSpot {m ℓ : ℕ} (hmℓ : m + 1 ≤ ℓ) :
    (Finset.univ.filter fun w : Fin ℓ → Fin (m + 1) ↦ hasLuckyLastSpot m ℓ w).card =
      luckyPrefixCount m * (m + 1) ^ (ℓ - (m + 1)) := by
  classical
  let e : (Fin ℓ → Fin (m + 1)) ≃
      (Fin (m + 1) → Fin (m + 1)) × (Fin (ℓ - (m + 1)) → Fin (m + 1)) :=
    { toFun w := (fun a ↦ w ⟨a.1, by omega⟩, fun b ↦ w ⟨b.1 + (m + 1), by omega⟩)
      invFun pq r :=
        if hr : r.1 < m + 1 then pq.1 ⟨r.1, hr⟩ else pq.2 ⟨r.1 - (m + 1), by omega⟩
      left_inv w := funext fun r ↦ by
        dsimp only; split_ifs with h
        · rfl
        · congr 1; apply Fin.ext; dsimp only; omega
      right_inv pq := by
        rcases pq with ⟨p, q⟩; ext1 <;> funext x <;> dsimp only
        · simp only [x.isLt, ↓reduceDIte]
        · have hnot : ¬ (x.1 + (m + 1) < m + 1) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; apply Fin.ext; dsimp only; omega }
  have heq :
      (Finset.univ.filter fun w : Fin ℓ → Fin (m + 1) ↦ hasLuckyLastSpot m ℓ w).card =
        ((Finset.univ.filter fun p : Fin (m + 1) → Fin (m + 1) ↦
            hasLuckyLastSpot m (m + 1) p) ×ˢ
          (Finset.univ : Finset (Fin (ℓ - (m + 1)) → Fin (m + 1)))).card := by
    refine Finset.card_equiv e fun w ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true, e,
      Equiv.coe_fn_mk]
    exact hasLuckyLastSpot_iff_take hmℓ w
  rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]
  rfl

private theorem parkPrefixOccupied_parkingFunction_lt {k : ℕ} (p : Fin k → Fin k)
    (hp : IsParkingFunction p) (m : ℕ) (hm : m < k) :
    ∃ c : Fin k, parkOutcome p ⟨m, hm⟩ = some c :=
  Option.isSome_iff_exists.mp
    (isPartialParkingFunction_iff.mp ((isPartialParkingFunction_iff_isParkingFunction p).mpr hp)
      ⟨m, hm⟩)

private theorem parkPrefixOccupied_split_sub {ℓ m k₀ : ℕ} (hk₀ : k₀ < m)
    (S : Finset (Fin ℓ)) (hS : S.card = k₀)
    (p : Fin k₀ → Fin k₀) (hp : IsParkingFunction p)
    (q : Fin (ℓ - k₀) → Fin ((m - k₀ - 1) + 1)) :
    let eS := S.orderIsoOfFin hS
    let eC := (Finset.univ \ S).orderIsoOfFin (card_compl_fin S hS)
    let w : Fin ℓ → Fin (m + 1) := fun r ↦
      if hr : r ∈ S then ⟨(p (eS.symm ⟨r, hr⟩)).1, by
        have := (p (eS.symm ⟨r, hr⟩)).isLt; omega⟩
      else ⟨(q (eC.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩⟩)).1 + (k₀ + 1), by
        have := (q (eC.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩⟩)).isLt; omega⟩
    ∀ r ≤ ℓ,
      (∀ t : Fin k₀, ⟨t.1, by omega⟩ ∈ parkPrefixOccupied w r ↔
        t ∈ parkPrefixOccupied p (Finset.univ.filter fun u : Fin k₀ ↦ (eS u).1.1 < r).card) ∧
      (⟨k₀, by omega⟩ ∉ parkPrefixOccupied w r) ∧
      (∀ t : Fin ((m - k₀ - 1) + 1), ⟨t.1 + (k₀ + 1), by omega⟩ ∈ parkPrefixOccupied w r ↔
        t ∈ parkPrefixOccupied q
          (Finset.univ.filter fun v : Fin (ℓ - k₀) ↦ (eC v).1.1 < r).card) := by
  intro eS eC w r hr
  induction r with
  | zero =>
    have h0S : (Finset.univ.filter fun u : Fin k₀ ↦ (eS u).1.1 < 0).card = 0 := by simp
    have h0C : (Finset.univ.filter fun v : Fin (ℓ - k₀) ↦ (eC v).1.1 < 0).card = 0 := by simp
    rw [h0S, h0C, parkPrefixOccupied_zero, parkPrefixOccupied_zero, parkPrefixOccupied_zero]
    simp
  | succ r ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih (by omega)
    have hr_lt : r < ℓ := by omega
    let idx : Fin ℓ := ⟨r, hr_lt⟩
    simp only [parkPrefixOccupied_succ w r, hr_lt, ↓reduceDIte]
    by_cases hidx : idx ∈ S
    · let u₀ := eS.symm ⟨idx, hidx⟩
      have hu₀_eq : (eS u₀).1 = idx := congrArg Subtype.val (eS.apply_symm_apply ⟨idx, hidx⟩)
      have hcntS_old : (Finset.univ.filter fun u : Fin k₀ ↦ (eS u).1.1 < r).card = u₀.1 := by
        have hset : (Finset.univ.filter fun u : Fin k₀ ↦ (eS u).1.1 < r) = Finset.Iio u₀ := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
          have h1 : (eS u).1.1 < idx.1 ↔ eS u < eS u₀ := by
            have hu1 : (eS u₀).1.1 = idx.1 := congrArg Fin.val hu₀_eq
            rw [← hu1]; rfl
          exact h1.trans eS.lt_iff_lt
        rw [hset, Fin.card_Iio]
      have hcntS_new :
          (Finset.univ.filter fun u : Fin k₀ ↦ (eS u).1.1 < r + 1).card = u₀.1 + 1 := by
        have hset : (Finset.univ.filter fun u : Fin k₀ ↦ (eS u).1.1 < r + 1) =
            insert u₀ (Finset.univ.filter fun u : Fin k₀ ↦ (eS u).1.1 < r) := by
          ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hlt
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
            · exact Or.inr h
            · refine Or.inl (eS.injective (Subtype.ext (Fin.ext ?_)))
              have hu1 : (eS u₀).1.1 = r := congrArg Fin.val hu₀_eq
              omega
          · rintro (rfl | h)
            · rw [hu₀_eq]; exact Nat.lt_succ_self r
            · exact Nat.lt_succ_of_lt h
        have hnot : u₀ ∉ Finset.univ.filter fun u : Fin k₀ ↦ (eS u).1.1 < r := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; rw [hu₀_eq]
        rw [hset, Finset.card_insert_of_notMem hnot, hcntS_old]
      have hcntC_same : (Finset.univ.filter fun v : Fin (ℓ - k₀) ↦ (eC v).1.1 < r + 1) =
          Finset.univ.filter fun v : Fin (ℓ - k₀) ↦ (eC v).1.1 < r := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hlt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · exact h
          · exfalso
            have hv_eq : (eC v).1 = idx := Fin.ext h
            exact (Finset.mem_sdiff.mp (hv_eq ▸ (eC v).2)).2 hidx
        · exact Nat.lt_succ_of_lt
      simp only [hcntS_new, hcntC_same, parkPrefixOccupied_succ p u₀.1, u₀.isLt, ↓reduceDIte]
      obtain ⟨c, hc⟩ := parkPrefixOccupied_parkingFunction_lt p hp u₀.1 u₀.isLt
      have hspec_p := (parkOutcome_eq_some_iff p u₀ c).mp hc
      have hih1 : ∀ t : Fin k₀,
          ⟨t.1, by omega⟩ ∈ parkPrefixOccupied w r ↔ t ∈ parkPrefixOccupied p u₀.1 :=
        fun t ↦ by simpa [hcntS_old] using ih1 t
      have hpo_w : parkOutcome w idx = some ⟨c.1, by omega⟩ := by
        rw [parkOutcome_eq_some_iff]
        have hw_idx : w idx = ⟨(p u₀).1, by omega⟩ := by simp [w, hidx, u₀]
        refine ⟨fun hmem ↦ hspec_p.1 ((hih1 c).mp hmem),
          by rw [hw_idx]; exact hspec_p.2.1, fun j hxij hjc ↦ ?_⟩
        have hjk : j.1 < k₀ := by
          have : j.1 < c.1 := hjc
          omega
        let tj : Fin k₀ := ⟨j.1, hjk⟩
        refine (hih1 tj).mpr (hspec_p.2.2 tj ?_ hjc)
        rw [hw_idx] at hxij; exact hxij
      rw [hpo_w, hc]
      refine ⟨fun t ↦ ?_, fun hmem ↦ ?_, fun t ↦ ?_⟩
      · simp only [Finset.mem_insert]
        have hteq : (⟨t.1, by omega⟩ : Fin (m + 1)) = ⟨c.1, by omega⟩ ↔ t = c := by
          constructor <;> intro h <;> exact Fin.ext (by
            have := congrArg Fin.val h; simpa using this)
        rw [hteq]
        exact or_congr_right (hih1 t)
      · rw [Finset.mem_insert] at hmem
        rcases hmem with h | h
        · have := congrArg Fin.val h; dsimp only at this; omega
        · exact ih2 h
      · rw [Finset.mem_insert]
        constructor
        · rintro (h | h)
          · have := congrArg Fin.val h; dsimp only at this; omega
          · exact (ih3 t).mp h
        · intro ht; exact Or.inr ((ih3 t).mpr ht)
    · have hidxC : idx ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hidx⟩
      let v₀ := eC.symm ⟨idx, hidxC⟩
      have hv₀_eq : (eC v₀).1 = idx := congrArg Subtype.val (eC.apply_symm_apply ⟨idx, hidxC⟩)
      have hcntC_old : (Finset.univ.filter fun v : Fin (ℓ - k₀) ↦ (eC v).1.1 < r).card = v₀.1 := by
        have hset : (Finset.univ.filter fun v : Fin (ℓ - k₀) ↦ (eC v).1.1 < r) = Finset.Iio v₀ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
          have h1 : (eC v).1.1 < idx.1 ↔ eC v < eC v₀ := by
            have hv1 : (eC v₀).1.1 = idx.1 := congrArg Fin.val hv₀_eq
            rw [← hv1]; rfl
          exact h1.trans eC.lt_iff_lt
        rw [hset, Fin.card_Iio]
      have hcntC_new : (Finset.univ.filter fun v : Fin (ℓ - k₀) ↦ (eC v).1.1 < r + 1).card =
          v₀.1 + 1 := by
        have hset : (Finset.univ.filter fun v : Fin (ℓ - k₀) ↦ (eC v).1.1 < r + 1) =
            insert v₀ (Finset.univ.filter fun v : Fin (ℓ - k₀) ↦ (eC v).1.1 < r) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro hlt
            rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
            · exact Or.inr h
            · refine Or.inl (eC.injective (Subtype.ext (Fin.ext ?_)))
              have hv1 : (eC v₀).1.1 = r := congrArg Fin.val hv₀_eq
              omega
          · rintro (rfl | h)
            · rw [hv₀_eq]; exact Nat.lt_succ_self r
            · exact Nat.lt_succ_of_lt h
        have hnot : v₀ ∉ Finset.univ.filter fun v : Fin (ℓ - k₀) ↦ (eC v).1.1 < r := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]; rw [hv₀_eq]
        rw [hset, Finset.card_insert_of_notMem hnot, hcntC_old]
      have hcntS_same : (Finset.univ.filter fun u : Fin k₀ ↦ (eS u).1.1 < r + 1) =
          Finset.univ.filter fun u : Fin k₀ ↦ (eS u).1.1 < r := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hlt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
          · exact h
          · exfalso
            have hu_eq : (eS u).1 = idx := Fin.ext h
            exact hidx (hu_eq ▸ (eS u).2)
        · exact Nat.lt_succ_of_lt
      simp only [hcntS_same, hcntC_new, parkPrefixOccupied_succ q v₀.1, v₀.isLt, ↓reduceDIte]
      have hw_idx : w idx = ⟨(q v₀).1 + (k₀ + 1), by have := (q v₀).isLt; omega⟩ := by
        simp [w, hidx, v₀]
      have hih3_v : ∀ t : Fin ((m - k₀ - 1) + 1),
          ⟨t.1 + (k₀ + 1), by omega⟩ ∈ parkPrefixOccupied w r ↔
            t ∈ parkPrefixOccupied q v₀.1 := by
        intro t; simpa [hcntC_old] using ih3 t
      cases hpo_q : parkOutcome q v₀ with
      | none =>
        have hnone_ge : ∀ t : Fin ((m - k₀ - 1) + 1),
            q v₀ ≤ t → t ∈ parkPrefixOccupied q v₀.1 := by
          intro t hle; by_contra hnot
          let avail := Finset.univ.filter fun j : Fin ((m - k₀ - 1) + 1) ↦
            q v₀ ≤ j ∧ j ∉ parkPrefixOccupied q v₀.1
          have hne : avail.Nonempty := ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle, hnot⟩⟩
          let d₀ := avail.min' hne
          have hd₀_mem := Finset.mem_filter.mp (Finset.min'_mem avail hne)
          have hsome : parkOutcome q v₀ = some d₀ :=
            (parkOutcome_eq_some_iff q v₀ d₀).mpr ⟨hd₀_mem.2.2, hd₀_mem.2.1, fun j hlej hltj ↦ by
              by_contra hj_not
              exact not_lt.mpr (avail.min'_le j
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlej, hj_not⟩)) hltj⟩
          rw [hpo_q] at hsome; cases hsome
        have hpo_w_none : parkOutcome w idx = none := by
          by_contra hne
          obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hne
          have hspec := (parkOutcome_eq_some_iff w idx d).mp hd
          have hge : k₀ + 1 ≤ d.1 := by
            have := hspec.2.1; rw [hw_idx] at this; change (q v₀).1 + (k₀ + 1) ≤ d.1 at this; omega
          let td : Fin ((m - k₀ - 1) + 1) := ⟨d.1 - (k₀ + 1), by omega⟩
          have htd_eq : (⟨td.1 + (k₀ + 1), by omega⟩ : Fin (m + 1)) = d := Fin.ext (by
            dsimp [td]; omega)
          have htd_occ := hnone_ge td (by
            have := hspec.2.1; rw [hw_idx] at this; change (q v₀).1 + (k₀ + 1) ≤ d.1 at this
            change (q v₀).1 ≤ d.1 - (k₀ + 1); omega)
          exact hspec.1 (htd_eq ▸ (hih3_v td).mpr htd_occ)
        have hpo_w_none' : parkOutcome w ⟨r, hr_lt⟩ = none := hpo_w_none
        rw [hpo_w_none']
        exact ⟨ih1, ih2, fun t ↦ by simpa [hcntC_old] using ih3 t⟩
      | some d₀ =>
        have hspec_q := (parkOutcome_eq_some_iff q v₀ d₀).mp hpo_q
        have hpo_w : parkOutcome w idx = some ⟨d₀.1 + (k₀ + 1), by omega⟩ := by
          rw [parkOutcome_eq_some_iff]
          refine ⟨fun hmem ↦ hspec_q.1 ((hih3_v d₀).mp hmem),
            by rw [hw_idx]; change (q v₀).1 + (k₀ + 1) ≤ d₀.1 + (k₀ + 1)
               exact Nat.add_le_add_right hspec_q.2.1 _,
            fun j hxij hjd ↦ ?_⟩
          have hj_ge : k₀ + 1 ≤ j.1 := by
            rw [hw_idx] at hxij; change (q v₀).1 + (k₀ + 1) ≤ j.1 at hxij; omega
          let tj : Fin ((m - k₀ - 1) + 1) :=
            ⟨j.1 - (k₀ + 1), by have : j.1 < d₀.1 + (k₀ + 1) := hjd; omega⟩
          have htj_eq : (⟨tj.1 + (k₀ + 1), by omega⟩ : Fin (m + 1)) = j := Fin.ext (by
            dsimp [tj]; omega)
          exact htj_eq ▸ (hih3_v tj).mpr (hspec_q.2.2 tj
            (by rw [hw_idx] at hxij; change (q v₀).1 + (k₀ + 1) ≤ j.1 at hxij
                change (q v₀).1 ≤ j.1 - (k₀ + 1); omega)
            (by change j.1 - (k₀ + 1) < d₀.1; have : j.1 < d₀.1 + (k₀ + 1) := hjd; omega))
        rw [hpo_w]
        refine ⟨fun t ↦ ?_, fun hmem ↦ ?_, fun t ↦ ?_⟩
        · rw [Finset.mem_insert]
          constructor
          · rintro (h | h)
            · have := congrArg Fin.val h; dsimp only at this; omega
            · exact (ih1 t).mp h
          · intro ht; exact Or.inr ((ih1 t).mpr ht)
        · rw [Finset.mem_insert] at hmem
          rcases hmem with h | h
          · have := congrArg Fin.val h; dsimp only at this; omega
          · exact ih2 h
        · simp only [Finset.mem_insert]
          have hteq : (⟨t.1 + (k₀ + 1), by omega⟩ : Fin (m + 1)) =
              ⟨d₀.1 + (k₀ + 1), by omega⟩ ↔ t = d₀ := by
            constructor <;> intro h <;> exact Fin.ext (by
              have hv := congrArg Fin.val h; simpa using hv)
          rw [hteq]
          exact or_congr_right (hih3_v t)

private theorem isParkingFunction_of_prefCountOK_lt {k : ℕ} (p : Fin k → Fin k)
    (hp : ∀ j : Fin k, j.1 + 1 ≤ (Finset.univ.filter fun u : Fin k ↦ (p u).1 ≤ j.1).card) :
    IsParkingFunction p := by
  rw [isParkingFunction_iff_card_lt_ge]
  intro t ht
  rcases Nat.eq_zero_or_pos t with rfl | ht_pos
  · omega
  · have hlt := hp ⟨t - 1, by omega⟩
    have h1 : (⟨t - 1, by omega⟩ : Fin k).1 = t - 1 := rfl
    rw [h1] at hlt
    have hset : (Finset.univ.filter fun u : Fin k ↦ (p u).1 < t) =
        Finset.univ.filter fun u : Fin k ↦ (p u).1 ≤ t - 1 := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hset]; omega

private def isFirstFail (m ℓ : ℕ) (k₀ : Fin m) (w : Fin ℓ → Fin (m + 1)) : Prop :=
  (Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 ≤ k₀.1).card ≤ k₀.1 ∧
    ∀ j : Fin m, j < k₀ → j.1 + 1 ≤ (Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 ≤ j.1).card

private instance instDecidableIsFirstFail (m ℓ : ℕ) (k₀ : Fin m)
    (w : Fin ℓ → Fin (m + 1)) : Decidable (isFirstFail m ℓ k₀ w) :=
  inferInstanceAs (Decidable (
    (Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 ≤ k₀.1).card ≤ k₀.1 ∧
      ∀ j : Fin m, j < k₀ → j.1 + 1 ≤ (Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 ≤ j.1).card))

private theorem exists_unique_isFirstFail {m ℓ : ℕ} (hmℓ : m + 1 ≤ ℓ)
    {w : Fin ℓ → Fin (m + 1)} (hfail : ¬ prefCountOK m ℓ w) :
    ∃! k₀ : Fin m, isFirstFail m ℓ k₀ w := by
  let F : Finset (Fin m) := Finset.univ.filter fun k : Fin m ↦
    (Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 ≤ k.1).card ≤ k.1
  have hF : F.Nonempty := by
    rw [prefCountOK_iff] at hfail
    push Not at hfail
    obtain ⟨k, hk⟩ := hfail
    have hkm : k.1 < m := by
      by_contra hge
      have hkeq : k.1 = m := by have := k.isLt; omega
      have hcard : (Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 ≤ k.1).card = ℓ := by
        rw [Finset.filter_true_of_mem (fun r _ ↦ by have := (w r).isLt; omega),
          Finset.card_univ, Fintype.card_fin]
      omega
    exact ⟨⟨k.1, hkm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change (Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 ≤ k.1).card ≤ k.1; omega⟩⟩
  let k₀ := F.min' hF
  refine ⟨k₀, ⟨(Finset.mem_filter.mp (Finset.min'_mem F hF)).2, fun j hj ↦ ?_⟩, fun k₁ hk₁ ↦ ?_⟩
  · by_contra hnot
    exact not_le_of_gt hj (Finset.min'_le F j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
  · rcases lt_trichotomy k₁ k₀ with hlt | rfl | hgt
    · have hk₁_notF : k₁ ∉ F := fun hmem ↦ not_le_of_gt hlt (Finset.min'_le F k₁ hmem)
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hk₁_notF
      have hk₁1 : (Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 ≤ k₁.1).card ≤ k₁.1 := hk₁.1
      omega
    · rfl
    · have hk₁_ge := hk₁.2 k₀ hgt
      have hk₀_le := (Finset.mem_filter.mp (Finset.min'_mem F hF)).2
      dsimp only [k₀] at hk₁_ge
      omega

private theorem orderIsoOfFin_val_congr {n k : ℕ} {S T : Finset (Fin n)}
    (hS : S.card = k) (hT : T.card = k) (hST : S = T) (u : Fin k) :
    (S.orderIsoOfFin hS u).1 = (T.orderIsoOfFin hT u).1 := by
  subst hST; rfl

private theorem card_failingWords_at {m ℓ : ℕ} (hmℓ : m + 1 ≤ ℓ) (k₀ : Fin m) :
    (Finset.univ.filter fun w : Fin ℓ → Fin (m + 1) ↦
        hasLuckyLastSpot m ℓ w ∧ isFirstFail m ℓ k₀ w).card =
      ℓ.choose k₀.1 * (parkingFunctions k₀.1).card *
        luckyPrefixCount (m - k₀.1 - 1) * (m - k₀.1) ^ (ℓ - m) := by
  classical
  let s := Finset.univ.filter fun w : Fin ℓ → Fin (m + 1) ↦
    hasLuckyLastSpot m ℓ w ∧ isFirstFail m ℓ k₀ w
  let Qset := Finset.univ.filter fun q : Fin (ℓ - k₀.1) → Fin ((m - k₀.1 - 1) + 1) ↦
    hasLuckyLastSpot (m - k₀.1 - 1) (ℓ - k₀.1) q
  let t := (Finset.univ : Finset (Fin ℓ)).powersetCard k₀.1 ×ˢ (parkingFunctions k₀.1 ×ˢ Qset)
  have ht_card : t.card = ℓ.choose k₀.1 * (parkingFunctions k₀.1).card *
      luckyPrefixCount (m - k₀.1 - 1) * (m - k₀.1) ^ (ℓ - m) := by
    have hQ : Qset.card = luckyPrefixCount (m - k₀.1 - 1) * (m - k₀.1) ^ (ℓ - m) := by
      have hmℓ' : (m - k₀.1 - 1) + 1 ≤ ℓ - k₀.1 := by have := k₀.isLt; omega
      have hm1 : (m - k₀.1 - 1) + 1 = m - k₀.1 := by have := k₀.isLt; omega
      have hm2 : ℓ - k₀.1 - ((m - k₀.1 - 1) + 1) = ℓ - m := by have := k₀.isLt; omega
      calc Qset.card
          = luckyPrefixCount (m - k₀.1 - 1) * ((m - k₀.1 - 1) + 1) ^
              (ℓ - k₀.1 - ((m - k₀.1 - 1) + 1)) :=
            card_filter_hasLuckyLastSpot (m := m - k₀.1 - 1) (ℓ := ℓ - k₀.1) hmℓ'
        _ = luckyPrefixCount (m - k₀.1 - 1) * (m - k₀.1) ^ (ℓ - m) := by rw [hm2, hm1]
    rw [Finset.card_product, Finset.card_product, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, hQ]
    ring
  rw [← ht_card]
  have hS_card_fn : ∀ {w : Fin ℓ → Fin (m + 1)}, isFirstFail m ℓ k₀ w →
      (Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 < k₀.1).card = k₀.1 := by
    intro w hw
    rcases Nat.eq_zero_or_pos k₀.1 with h0 | hpos
    · exact (Finset.card_eq_zero.mpr
        (Finset.filter_eq_empty_iff.mpr fun r _ ↦ by omega)).trans h0.symm
    · let k' : Fin m := ⟨k₀.1 - 1, by omega⟩
      have hk'_ge := hw.2 k' (Fin.lt_def.mpr (by dsimp [k']; omega))
      have hsub : (Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 ≤ k'.1) =
          Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 < k₀.1 := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, k']; omega
      have hsub2 : (Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 < k₀.1) ⊆
          Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 ≤ k₀.1 :=
        fun r hr ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.le_of_lt ((Finset.mem_filter.mp hr).2)⟩
      have hle2 := Finset.card_le_card hsub2
      rw [hsub] at hk'_ge
      have h1 : k'.1 + 1 = k₀.1 := by dsimp [k']; omega
      have hk₀1 := hw.1
      omega
  have hnot_eq_fn : ∀ {w : Fin ℓ → Fin (m + 1)} (hw : isFirstFail m ℓ k₀ w) (r : Fin ℓ),
      (w r).1 ≠ k₀.1 := by
    intro w hw r hr_eq
    let S := Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 < k₀.1
    have hsub : S ⊆ Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 ≤ k₀.1 :=
      fun r hr ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Nat.le_of_lt ((Finset.mem_filter.mp hr).2)⟩
    have heq_set : S = Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 ≤ k₀.1 :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hS_card_fn hw]; exact hw.1)
    have hr_mem : r ∈ S := heq_set ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have := (Finset.mem_filter.mp hr_mem).2; omega
  refine Finset.card_bij
    (s := s) (t := t)
    (fun w hw ↦
      let hw_mem := Finset.mem_filter.mp hw |>.2
      let S := Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 < k₀.1
      let hSc := hS_card_fn hw_mem.2
      let eS := S.orderIsoOfFin hSc
      let eC := (Finset.univ \ S).orderIsoOfFin (card_compl_fin S hSc)
      let p : Fin k₀.1 → Fin k₀.1 := fun u ↦
        ⟨(w (eS u).1).1, (Finset.mem_filter.mp (eS u).2).2⟩
      let q : Fin (ℓ - k₀.1) → Fin ((m - k₀.1 - 1) + 1) := fun v ↦
        ⟨(w (eC v).1).1 - (k₀.1 + 1), by
          have hnotS := (Finset.mem_sdiff.mp (eC v).2).2
          have hge : k₀.1 ≤ (w (eC v).1).1 := by
            by_contra hlt
            exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩)
          have hne := hnot_eq_fn hw_mem.2 (eC v).1
          have hlt := (w (eC v).1).isLt
          have hkm := k₀.isLt
          omega⟩
      (S, p, q))
    (fun w hw ↦ by
      dsimp only
      have hw_mem := (Finset.mem_filter.mp hw).2
      let S := Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 < k₀.1
      have hSc : S.card = k₀.1 := hS_card_fn hw_mem.2
      let eS := S.orderIsoOfFin hSc
      let eC := (Finset.univ \ S).orderIsoOfFin (card_compl_fin S hSc)
      let p : Fin k₀.1 → Fin k₀.1 := fun u ↦
        ⟨(w (eS u).1).1, (Finset.mem_filter.mp (eS u).2).2⟩
      let q : Fin (ℓ - k₀.1) → Fin ((m - k₀.1 - 1) + 1) := fun v ↦
        ⟨(w (eC v).1).1 - (k₀.1 + 1), by
          have hnotS := (Finset.mem_sdiff.mp (eC v).2).2
          have hge : k₀.1 ≤ (w (eC v).1).1 := by
            by_contra hlt
            exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩)
          have hne := hnot_eq_fn hw_mem.2 (eC v).1
          have hlt := (w (eC v).1).isLt
          have hkm := k₀.isLt
          omega⟩
      have hp_pf : IsParkingFunction p := by
        refine isParkingFunction_of_prefCountOK_lt p fun j ↦ ?_
        have hj_ge := hw_mem.2.2 ⟨j.1, by have := j.isLt; have := k₀.isLt; omega⟩
          (Fin.lt_def.mpr j.isLt)
        have hcard_eq : (Finset.univ.filter fun u : Fin k₀.1 ↦ (p u).1 ≤ j.1).card =
            (Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 ≤ j.1).card := by
          refine Finset.card_bij (fun u _ ↦ (eS u).1)
            (fun u hu ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩)
            (fun _ _ _ _ h ↦ eS.injective (Subtype.ext h))
            (fun r hr ↦ by
              have hr_lt : (w r).1 ≤ j.1 := (Finset.mem_filter.mp hr).2
              have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                have := j.isLt; omega⟩
              refine ⟨eS.symm ⟨r, hrS⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
                congrArg Subtype.val (eS.apply_symm_apply _)⟩
              dsimp [p]; rw [congrArg Subtype.val (eS.apply_symm_apply _)]; exact hr_lt)
        have hj1 : (⟨j.1, by have := j.isLt; have := k₀.isLt; omega⟩ : Fin m).1 = j.1 := rfl
        rw [hj1] at hj_ge; omega
      have hw_eq : w = fun r ↦
          if hr : r ∈ S then ⟨(p (eS.symm ⟨r, hr⟩)).1, by
            have := (p (eS.symm ⟨r, hr⟩)).isLt; have := k₀.isLt; omega⟩
          else ⟨(q (eC.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩⟩)).1 + (k₀.1 + 1), by
            have := (q (eC.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩⟩)).isLt
            have := k₀.isLt; omega⟩ := by
        funext r; apply Fin.ext; split_ifs with hr
        · exact congrArg (fun z ↦ (w z.1).1) (eS.apply_symm_apply ⟨r, hr⟩).symm
        · dsimp [q]
          have hrC : r ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩
          have heq : (eC (eC.symm ⟨r, hrC⟩)).1 = r := congrArg Subtype.val (eC.apply_symm_apply _)
          have hnotS := (Finset.mem_sdiff.mp (eC (eC.symm ⟨r, hrC⟩)).2).2
          have hge : k₀.1 ≤ (w (eC (eC.symm ⟨r, hrC⟩)).1).1 := by
            by_contra hlt
            exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩)
          have hne := hnot_eq_fn hw_mem.2 (eC (eC.symm ⟨r, hrC⟩)).1
          rw [heq] at hge hne ⊢; omega
      have hsplit := parkPrefixOccupied_split_sub k₀.isLt S hSc p hp_pf q
      have hq_lucky : hasLuckyLastSpot (m - k₀.1 - 1) (ℓ - k₀.1) q := by
        obtain ⟨r, hwr, hnot⟩ := hw_mem.1
        have hr_notS : r ∉ S := fun hrS ↦ by
          have := (Finset.mem_filter.mp hrS).2; have := k₀.isLt; omega
        have hrC : r ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr_notS⟩
        let v₀ := eC.symm ⟨r, hrC⟩
        have hv₀_eq : (eC v₀).1 = r := congrArg Subtype.val (eC.apply_symm_apply ⟨r, hrC⟩)
        refine ⟨v₀, ?_, ?_⟩
        · dsimp [q]; rw [hv₀_eq, hwr]; have := k₀.isLt; omega
        · intro hmem
          have hcntC : (Finset.univ.filter fun v : Fin (ℓ - k₀.1) ↦ (eC v).1.1 < r.1).card =
              v₀.1 :=
            card_filter_lt_orderIso_self (Finset.univ \ S) (card_compl_fin S hSc) hrC
          have hm' : (m - k₀.1 - 1) + (k₀.1 + 1) = m := by have := k₀.isLt; omega
          have hocc := (hsplit r.1 (le_of_lt r.2)).2.2 ⟨m - k₀.1 - 1, Nat.lt_succ_self _⟩
          rw [← hw_eq, hcntC] at hocc
          have hmem' := hocc.mpr hmem
          have hfin : (⟨(m - k₀.1 - 1) + (k₀.1 + 1), by have := k₀.isLt; omega⟩ : Fin (m + 1)) =
              ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hm'
          rw [hfin] at hmem'
          exact hnot hmem'
      exact Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩,
        Finset.mem_product.mpr ⟨mem_parkingFunctions.mpr hp_pf,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq_lucky⟩⟩⟩)
    (fun w₁ hw₁ w₂ hw₂ heq ↦ by
      have hw₁_mem := (Finset.mem_filter.mp hw₁).2
      have hw₂_mem := (Finset.mem_filter.mp hw₂).2
      let S₁ := Finset.univ.filter fun r : Fin ℓ ↦ (w₁ r).1 < k₀.1
      let S₂ := Finset.univ.filter fun r : Fin ℓ ↦ (w₂ r).1 < k₀.1
      have hS₁₂ : S₁ = S₂ := congrArg Prod.fst heq
      have hp_eq := congrArg (fun x ↦ x.2.1) heq
      have hq_eq := congrArg (fun x ↦ x.2.2) heq
      have hSc₁ : S₁.card = k₀.1 := hS_card_fn hw₁_mem.2
      have hSc₂ : S₂.card = k₀.1 := hS_card_fn hw₂_mem.2
      let eS₁ := S₁.orderIsoOfFin hSc₁
      let eS₂ := S₂.orderIsoOfFin hSc₂
      let eC₁ := (Finset.univ \ S₁).orderIsoOfFin (card_compl_fin S₁ hSc₁)
      let eC₂ := (Finset.univ \ S₂).orderIsoOfFin (card_compl_fin S₂ hSc₂)
      funext r; apply Fin.ext
      by_cases hr₁ : r ∈ S₁
      · have hr₂ : r ∈ S₂ := hS₁₂ ▸ hr₁
        let u := eS₁.symm ⟨r, hr₁⟩
        have hu1 : (eS₁ u).1 = r := congrArg Subtype.val (eS₁.apply_symm_apply ⟨r, hr₁⟩)
        have hu2 : (eS₂ u).1 = r := by
          have hc := orderIsoOfFin_val_congr hSc₁ hSc₂ hS₁₂ u
          exact hc.symm.trans hu1
        have hp_u := congrArg Fin.val (congrFun hp_eq u)
        dsimp only at hp_u
        rw [hu1, hu2] at hp_u
        exact hp_u
      · have hr₂ : r ∉ S₂ := fun h ↦ hr₁ (hS₁₂ ▸ h)
        have hrC₁ : r ∈ Finset.univ \ S₁ := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr₁⟩
        let v := eC₁.symm ⟨r, hrC₁⟩
        have hv1 : (eC₁ v).1 = r := congrArg Subtype.val (eC₁.apply_symm_apply ⟨r, hrC₁⟩)
        have hv2 : (eC₂ v).1 = r := by
          have hc := orderIsoOfFin_val_congr (card_compl_fin S₁ hSc₁) (card_compl_fin S₂ hSc₂)
            (by rw [hS₁₂]) v
          exact hc.symm.trans hv1
        have hq_v := congrArg Fin.val (congrFun hq_eq v)
        dsimp only at hq_v
        rw [hv1, hv2] at hq_v
        have hge₁ : k₀.1 + 1 ≤ (w₁ r).1 := by
          have hge : k₀.1 ≤ (w₁ r).1 := by
            by_contra hlt; exact hr₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩)
          have hne := hnot_eq_fn hw₁_mem.2 r
          omega
        have hge₂ : k₀.1 + 1 ≤ (w₂ r).1 := by
          have hge : k₀.1 ≤ (w₂ r).1 := by
            by_contra hlt; exact hr₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hlt⟩)
          have hne := hnot_eq_fn hw₂_mem.2 r
          omega
        omega)
    (fun ⟨S, p, q⟩ hmem ↦ by
      rcases Finset.mem_product.mp hmem with ⟨hS_mem, hpq_mem⟩
      rcases Finset.mem_product.mp hpq_mem with ⟨hp_mem, hq_mem⟩
      have hSc : S.card = k₀.1 := (Finset.mem_powersetCard.mp hS_mem).2
      have hp_pf : IsParkingFunction p := mem_parkingFunctions.mp hp_mem
      have hq_lucky : hasLuckyLastSpot (m - k₀.1 - 1) (ℓ - k₀.1) q :=
        (Finset.mem_filter.mp hq_mem).2
      let eS := S.orderIsoOfFin hSc
      let eC := (Finset.univ \ S).orderIsoOfFin (card_compl_fin S hSc)
      let w : Fin ℓ → Fin (m + 1) := fun r ↦
        if hr : r ∈ S then ⟨(p (eS.symm ⟨r, hr⟩)).1, by
          have := (p (eS.symm ⟨r, hr⟩)).isLt; have := k₀.isLt; omega⟩
        else ⟨(q (eC.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩⟩)).1 + (k₀.1 + 1), by
          have := (q (eC.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr⟩⟩)).isLt
          have := k₀.isLt; omega⟩
      have hsplit := parkPrefixOccupied_split_sub k₀.isLt S hSc p hp_pf q
      have hw_lucky : hasLuckyLastSpot m ℓ w := by
        obtain ⟨v₀, hqv, hnot⟩ := hq_lucky
        let r := (eC v₀).1
        have hr_notS : r ∉ S := (Finset.mem_sdiff.mp (eC v₀).2).2
        have hm' : (m - k₀.1 - 1) + (k₀.1 + 1) = m := by have := k₀.isLt; omega
        refine ⟨r, ?_, ?_⟩
        · have hrC' : r ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr_notS⟩
          have hw_r : w r = ⟨(q (eC.symm ⟨r, hrC'⟩)).1 + (k₀.1 + 1), by
              have := (q (eC.symm ⟨r, hrC'⟩)).isLt
              have := k₀.isLt; omega⟩ := by
            dsimp [w]; split_ifs
            rfl
          rw [hw_r]
          have hsymm : eC.symm ⟨r, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr_notS⟩⟩ = v₀ :=
            eC.symm_apply_apply v₀
          change (q (eC.symm _)).1 + (k₀.1 + 1) = m
          rw [hsymm, hqv]; omega
        · intro hmem
          have hfin : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) =
              ⟨(m - k₀.1 - 1) + (k₀.1 + 1), by have := k₀.isLt; omega⟩ := Fin.ext hm'.symm
          rw [hfin] at hmem
          have hocc := (hsplit r.1 (le_of_lt r.2)).2.2 ⟨m - k₀.1 - 1, Nat.lt_succ_self _⟩
          have hcntC : (Finset.univ.filter fun v : Fin (ℓ - k₀.1) ↦ (eC v).1.1 < r.1).card =
              v₀.1 :=
            (card_filter_lt_orderIso_self (Finset.univ \ S) (card_compl_fin S hSc)
              (eC v₀).2).trans (congrArg Fin.val (eC.symm_apply_apply v₀))
          rw [hcntC] at hocc
          exact hnot (hocc.mp hmem)
      have hw_ff : isFirstFail m ℓ k₀ w := by
        refine ⟨?_, fun j hj ↦ ?_⟩
        · have hsub : (Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 ≤ k₀.1) = S := by
            ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hr : r ∈ S
            · refine ⟨fun _ ↦ hr, fun _ ↦ ?_⟩
              dsimp [w]; split_ifs
              exact Nat.le_of_lt (p _).isLt
            · refine ⟨fun hle ↦ ?_, fun h ↦ absurd h hr⟩
              exfalso; dsimp [w] at hle; split_ifs at hle
              change _ + (k₀.1 + 1) ≤ k₀.1 at hle; omega
          rw [hsub, hSc]
        · have hp_le : j.1 + 1 ≤ (Finset.univ.filter fun u : Fin k₀.1 ↦ (p u).1 ≤ j.1).card := by
            have hj_lt : j.1 < k₀.1 := Fin.lt_def.mp hj
            have := (isParkingFunction_iff_card_lt_ge p).mp hp_pf (j.1 + 1) (by omega)
            have hset : (Finset.univ.filter fun u : Fin k₀.1 ↦ (p u).1 < j.1 + 1) =
                Finset.univ.filter fun u : Fin k₀.1 ↦ (p u).1 ≤ j.1 := by
              ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            rwa [hset] at this
          have hle_w : (Finset.univ.filter fun u : Fin k₀.1 ↦ (p u).1 ≤ j.1).card ≤
              (Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 ≤ j.1).card := by
            refine Finset.card_le_card_of_injOn (fun u ↦ (eS u).1) (fun u hu ↦ ?_)
              (fun _ _ _ _ h ↦ eS.injective (Subtype.ext h))
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            dsimp [w]; split_ifs with h
            · change (p (eS.symm (eS u))).1 ≤ j.1
              rw [eS.symm_apply_apply u]
              exact (Finset.mem_filter.mp hu).2
            · exact absurd (eS u).2 h
          omega
      have hS_fin : (Finset.univ.filter fun r : Fin ℓ ↦ (w r).1 < k₀.1) = S := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hr : r ∈ S
        · refine ⟨fun _ ↦ hr, fun _ ↦ ?_⟩
          dsimp [w]; split_ifs
          exact (p _).isLt
        · refine ⟨fun hlt ↦ ?_, fun h ↦ absurd h hr⟩
          exfalso; dsimp [w] at hlt; split_ifs at hlt
          change _ + (k₀.1 + 1) < k₀.1 at hlt; omega
      refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_lucky, hw_ff⟩, ?_⟩
      dsimp only
      refine Prod.ext hS_fin (Prod.ext ?_ ?_)
      · funext u; apply Fin.ext; dsimp only
        have hc := orderIsoOfFin_val_congr (hS_card_fn hw_ff) hSc hS_fin u
        rw [hc]; dsimp [w]; split_ifs with h
        · change (p (eS.symm (eS u))).1 = (p u).1
          rw [eS.symm_apply_apply u]
        · exact absurd (eS u).2 h
      · funext v; apply Fin.ext; dsimp only
        have hc := orderIsoOfFin_val_congr (card_compl_fin _ (hS_card_fn hw_ff))
          (card_compl_fin S hSc) (by rw [hS_fin]) v
        rw [hc]; dsimp [w]
        have hr_notS := (Finset.mem_sdiff.mp (eC v).2).2
        split_ifs with h
        · exact absurd h hr_notS
        · have hsymm : eC.symm ⟨(eC v).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr_notS⟩⟩ = v :=
            eC.symm_apply_apply v
          change (q (eC.symm ⟨(eC v).1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hr_notS⟩⟩)).1 +
            (k₀.1 + 1) - (k₀.1 + 1) = (q v).1
          rw [hsymm]; omega)

private theorem card_failingWords {m ℓ : ℕ} (hmℓ : m + 1 ≤ ℓ) :
    (Finset.univ.filter fun w : Fin ℓ → Fin (m + 1) ↦
        hasLuckyLastSpot m ℓ w ∧ ¬ prefCountOK m ℓ w).card =
      ∑ k₀ : Fin m, ℓ.choose k₀.1 * (parkingFunctions k₀.1).card *
        luckyPrefixCount (m - k₀.1 - 1) * (m - k₀.1) ^ (ℓ - m) := by
  classical
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m))
      (fun k₀ ↦ Finset.univ.filter fun w : Fin ℓ → Fin (m + 1) ↦
        hasLuckyLastSpot m ℓ w ∧ isFirstFail m ℓ k₀ w) := fun k₁ _ k₂ _ hne ↦
    Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      have h1 := (Finset.mem_filter.mp hw₁).2.2
      have h2 := (Finset.mem_filter.mp hw₂).2.2
      have hnot : ¬ prefCountOK m ℓ w := fun hok ↦ by
        have hok1 := hok ⟨k₁.1, by have := k₁.isLt; omega⟩
        have hk1 : (⟨k₁.1, by have := k₁.isLt; omega⟩ : Fin (m + 1)).1 = k₁.1 := rfl
        rw [hk1] at hok1
        have := h1.1
        omega
      obtain ⟨k, _, huniq⟩ := exists_unique_isFirstFail hmℓ hnot
      exact hne ((huniq k₁ h1).trans (huniq k₂ h2).symm)
  have hunion :
      (Finset.univ.filter fun w : Fin ℓ → Fin (m + 1) ↦
          hasLuckyLastSpot m ℓ w ∧ ¬ prefCountOK m ℓ w) =
        (Finset.univ : Finset (Fin m)).biUnion
          (fun k₀ ↦ Finset.univ.filter fun w : Fin ℓ → Fin (m + 1) ↦
            hasLuckyLastSpot m ℓ w ∧ isFirstFail m ℓ k₀ w) := by
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hlucky, hfail⟩
      obtain ⟨k₀, hk₀, _⟩ := exists_unique_isFirstFail hmℓ hfail
      exact ⟨k₀, hlucky, hk₀⟩
    · rintro ⟨k₀, hlucky, hff⟩
      refine ⟨hlucky, fun hok ↦ ?_⟩
      have hok0 := hok ⟨k₀.1, by have := k₀.isLt; omega⟩
      have hk0 : (⟨k₀.1, by have := k₀.isLt; omega⟩ : Fin (m + 1)).1 = k₀.1 := rfl
      rw [hk0] at hok0
      have := hff.1
      omega
  rw [hunion, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun k₀ _ ↦ card_failingWords_at hmℓ k₀

private theorem validSpotWords_card_rat {m ℓ : ℕ} (hmℓ : m + 1 ≤ ℓ) :
    ((validSpotWords m ℓ).card : ℚ) =
      (luckyPrefixCount m : ℚ) * ((m : ℚ) + 1) ^ (ℓ - (m + 1)) -
        ∑ k₀ ∈ Finset.range m,
          (ℓ.choose k₀ : ℚ) * ((k₀ : ℚ) + 1) ^ ((k₀ : ℤ) - 1) *
            (luckyPrefixCount (m - k₀ - 1) : ℚ) * ((m : ℚ) - (k₀ : ℚ)) ^ (ℓ - m) := by
  have hdisj : Disjoint (validSpotWords m ℓ)
      (Finset.univ.filter fun w : Fin ℓ → Fin (m + 1) ↦
        hasLuckyLastSpot m ℓ w ∧ ¬ prefCountOK m ℓ w) :=
    Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
      (Finset.mem_filter.mp hw₂).2.2 (Finset.mem_filter.mp hw₁).2.2
  have hunion :
      validSpotWords m ℓ ∪
          (Finset.univ.filter fun w : Fin ℓ → Fin (m + 1) ↦
            hasLuckyLastSpot m ℓ w ∧ ¬ prefCountOK m ℓ w) =
        Finset.univ.filter fun w : Fin ℓ → Fin (m + 1) ↦ hasLuckyLastSpot m ℓ w := by
    ext w; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_validSpotWords]
    tauto
  have hcard_nat :
      (validSpotWords m ℓ).card +
          (Finset.univ.filter fun w : Fin ℓ → Fin (m + 1) ↦
            hasLuckyLastSpot m ℓ w ∧ ¬ prefCountOK m ℓ w).card =
        luckyPrefixCount m * (m + 1) ^ (ℓ - (m + 1)) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_filter_hasLuckyLastSpot hmℓ]
  have hq := congrArg (Nat.cast (R := ℚ)) hcard_nat
  rw [Nat.cast_add, card_failingWords hmℓ,
    Fin.sum_univ_eq_sum_range (fun k₀ : ℕ ↦ ℓ.choose k₀ * (parkingFunctions k₀).card *
      luckyPrefixCount (m - k₀ - 1) * (m - k₀) ^ (ℓ - m)),
    Nat.cast_sum] at hq
  have hsum :
      ∑ k₀ ∈ Finset.range m, ((ℓ.choose k₀ * (parkingFunctions k₀).card *
          luckyPrefixCount (m - k₀ - 1) * (m - k₀) ^ (ℓ - m) : ℕ) : ℚ) =
        ∑ k₀ ∈ Finset.range m,
          (ℓ.choose k₀ : ℚ) * ((k₀ : ℚ) + 1) ^ ((k₀ : ℤ) - 1) *
            (luckyPrefixCount (m - k₀ - 1) : ℚ) * ((m : ℚ) - (k₀ : ℚ)) ^ (ℓ - m) := by
    refine Finset.sum_congr rfl fun k₀ hk₀ ↦ ?_
    have hk₀m : k₀ < m := Finset.mem_range.mp hk₀
    have hk_pow : (((parkingFunctions k₀).card : ℕ) : ℚ) = ((k₀ : ℚ) + 1) ^ ((k₀ : ℤ) - 1) := by
      rw [card_parkingFunctions]; push_cast
      rcases Nat.eq_zero_or_pos k₀ with rfl | hk_pos
      · simp
      · rw [← zpow_natCast, Nat.cast_sub hk_pos]; push_cast; rfl
    push_cast
    rw [hk_pow, Nat.cast_sub (by omega : k₀ ≤ m)]
  rw [hsum] at hq
  push_cast at hq
  linarith [hq]

/-- Master closed-form column-sum identity expressing `(m + 1) ^ (m + 1) * luckySpotCount n ⟨m, _⟩`
for any `m + 1 ≤ n` in terms of `luckyPrefixCount`. -/
theorem luckySpotCount_master_rat {n m : ℕ} (hm : m + 1 ≤ n) :
    ((m : ℚ) + 1) ^ (m + 1) * (luckySpotCount n ⟨m, by omega⟩ : ℚ) =
      (luckyPrefixCount m : ℚ) * ((n : ℚ) + 1) ^ (n - 1) -
      ((n : ℚ) - (m : ℚ)) ^ (n - m) *
        ((luckyPrefixCount m : ℚ) *
          ∑ ℓ ∈ Finset.range m,
            (n.choose ℓ : ℚ) * ((ℓ : ℚ) - (m : ℚ)) * ((m : ℚ) + 1) ^ ℓ *
              ((n : ℚ) - (m : ℚ)) ^ (m - 1 - ℓ) -
          ∑ k₀ ∈ Finset.range m,
            ((k₀ : ℚ) + 1) ^ ((k₀ : ℤ) - 1) * (luckyPrefixCount (m - k₀ - 1) : ℚ) *
              ((m : ℚ) + 1) ^ (m + 1) *
              ∑ ℓ ∈ Finset.Ico k₀ m,
                (n.choose ℓ : ℚ) * (ℓ.choose k₀ : ℚ) * ((ℓ : ℚ) - (m : ℚ)) *
                  ((m : ℚ) - (k₀ : ℚ)) ^ ((ℓ : ℤ) - (m : ℤ)) *
                  ((n : ℚ) - (m : ℚ)) ^ (m - 1 - ℓ)) := by
  let a : ℚ := (n : ℚ) - (m : ℚ)
  have ha_pos : 0 < a := by dsimp [a]; exact sub_pos.mpr (by exact_mod_cast (by omega : m < n))
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have hsum_Icc :
      a * (((m : ℚ) + 1) ^ (m + 1) * (luckySpotCount n ⟨m, by omega⟩ : ℚ)) =
        ∑ ℓ ∈ Finset.Icc (m + 1) n,
          (n.choose ℓ : ℚ) * ((ℓ : ℚ) - (m : ℚ)) * ((m : ℚ) + 1) ^ (m + 1) *
            ((validSpotWords m ℓ).card : ℚ) * a ^ (n - ℓ) := by
    rw [luckySpotCount_eq_sum_validSpotWords hm, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓm : m + 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    have hℓn : ℓ ≤ n := (Finset.mem_Icc.mp hℓ).2
    have ha' : ((n : ℚ) - ((m + 1 : ℕ) : ℚ) + 1) = a := by dsimp [a]; push_cast; ring
    push_cast
    rw [card_partialParkingFunctions_rat (by omega : n - ℓ ≤ n - (m + 1)),
      show n - (m + 1) + 1 - (n - ℓ) = ℓ - m by omega,
      Nat.cast_sub (by omega : m ≤ ℓ), Nat.cast_sub hm, ha',
      show (((n - ℓ : ℕ) : ℤ) - 1) = -1 + ((n - ℓ : ℕ) : ℤ) by ring,
      zpow_add₀ ha_ne, zpow_neg_one, zpow_natCast]
    field_simp [ha_ne]
  let g_main : ℕ → ℚ := fun ℓ ↦
    (luckyPrefixCount m : ℚ) * ((n.choose ℓ : ℚ) * ((ℓ : ℚ) - (m : ℚ)) * ((m : ℚ) + 1) ^ ℓ *
      a ^ (n - ℓ))
  let g_corr : ℕ → ℕ → ℚ := fun k₀ ℓ ↦
    ((k₀ : ℚ) + 1) ^ ((k₀ : ℤ) - 1) * (luckyPrefixCount (m - k₀ - 1) : ℚ) *
      ((m : ℚ) + 1) ^ (m + 1) / ((m : ℚ) - (k₀ : ℚ)) ^ (m - k₀) *
      ((n.choose ℓ : ℚ) * (ℓ.choose k₀ : ℚ) * ((ℓ : ℚ) - (m : ℚ)) *
        ((m : ℚ) - (k₀ : ℚ)) ^ (ℓ - k₀) * a ^ (n - ℓ))
  have hterm_split : ∀ ℓ ∈ Finset.Icc (m + 1) n,
      (n.choose ℓ : ℚ) * ((ℓ : ℚ) - (m : ℚ)) * ((m : ℚ) + 1) ^ (m + 1) *
        ((validSpotWords m ℓ).card : ℚ) * a ^ (n - ℓ) =
      g_main ℓ - ∑ k₀ ∈ Finset.range m, g_corr k₀ ℓ := by
    intro ℓ hℓ
    have hℓm : m + 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
    rw [validSpotWords_card_rat hℓm, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · dsimp [g_main]
      have hpow : ((m : ℚ) + 1) ^ (m + 1) * ((m : ℚ) + 1) ^ (ℓ - (m + 1)) =
          ((m : ℚ) + 1) ^ ℓ := by
        rw [← pow_add, Nat.add_sub_cancel' hℓm]
      calc (n.choose ℓ : ℚ) * ((ℓ : ℚ) - (m : ℚ)) * ((m : ℚ) + 1) ^ (m + 1) *
              ((luckyPrefixCount m : ℚ) * ((m : ℚ) + 1) ^ (ℓ - (m + 1))) * a ^ (n - ℓ)
          = (luckyPrefixCount m : ℚ) * ((n.choose ℓ : ℚ) * ((ℓ : ℚ) - (m : ℚ)) *
              (((m : ℚ) + 1) ^ (m + 1) * ((m : ℚ) + 1) ^ (ℓ - (m + 1))) * a ^ (n - ℓ)) := by ring
        _ = g_main ℓ := by dsimp [g_main]; rw [hpow]
    · refine Finset.sum_congr rfl fun k₀ hk₀ ↦ ?_
      have hk₀m : k₀ < m := Finset.mem_range.mp hk₀
      have hmk_ne : (m : ℚ) - (k₀ : ℚ) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ k₀))
      have hpow_mk : ((m : ℚ) - (k₀ : ℚ)) ^ (ℓ - k₀) / ((m : ℚ) - (k₀ : ℚ)) ^ (m - k₀) =
          ((m : ℚ) - (k₀ : ℚ)) ^ (ℓ - m) := by
        rw [div_eq_iff (pow_ne_zero _ hmk_ne), ← pow_add,
          show ℓ - m + (m - k₀) = ℓ - k₀ by omega]
      dsimp [g_corr]
      calc (n.choose ℓ : ℚ) * ((ℓ : ℚ) - (m : ℚ)) * ((m : ℚ) + 1) ^ (m + 1) *
              ((ℓ.choose k₀ : ℚ) * ((k₀ : ℚ) + 1) ^ ((k₀ : ℤ) - 1) *
                (luckyPrefixCount (m - k₀ - 1) : ℚ) * ((m : ℚ) - (k₀ : ℚ)) ^ (ℓ - m)) *
              a ^ (n - ℓ)
          = ((k₀ : ℚ) + 1) ^ ((k₀ : ℤ) - 1) * (luckyPrefixCount (m - k₀ - 1) : ℚ) *
              ((m : ℚ) + 1) ^ (m + 1) *
              ((n.choose ℓ : ℚ) * (ℓ.choose k₀ : ℚ) * ((ℓ : ℚ) - (m : ℚ)) *
                ((m : ℚ) - (k₀ : ℚ)) ^ (ℓ - m) * a ^ (n - ℓ)) := by ring
        _ = ((k₀ : ℚ) + 1) ^ ((k₀ : ℤ) - 1) * (luckyPrefixCount (m - k₀ - 1) : ℚ) *
              ((m : ℚ) + 1) ^ (m + 1) / ((m : ℚ) - (k₀ : ℚ)) ^ (m - k₀) *
              ((n.choose ℓ : ℚ) * (ℓ.choose k₀ : ℚ) * ((ℓ : ℚ) - (m : ℚ)) *
                ((m : ℚ) - (k₀ : ℚ)) ^ (ℓ - k₀) * a ^ (n - ℓ)) := by
            rw [← hpow_mk]; ring
  rw [Finset.sum_congr rfl hterm_split, Finset.sum_sub_distrib, Finset.sum_comm] at hsum_Icc
  have hrange_split : ∀ (f : ℕ → ℚ),
      ∑ ℓ ∈ Finset.Icc (m + 1) n, f ℓ =
        ∑ ℓ ∈ Finset.range (n + 1), f ℓ - ∑ ℓ ∈ Finset.range (m + 1), f ℓ := fun f ↦ by
    have hIcc : Finset.Icc (m + 1) n = Finset.Ico (m + 1) (n + 1) := by
      ext ℓ; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [hIcc]
    have hm1 : m + 1 ≤ n + 1 := by omega
    linarith [Finset.sum_range_add_sum_Ico f hm1]
  have hmain_full : ∑ ℓ ∈ Finset.range (n + 1), g_main ℓ =
      (luckyPrefixCount m : ℚ) * (a * ((n : ℚ) + 1) ^ (n - 1)) := by
    have hsplit : ∑ ℓ ∈ Finset.range (n + 1), g_main ℓ =
        (luckyPrefixCount m : ℚ) *
          (∑ ℓ ∈ Finset.range (n + 1),
            (ℓ : ℚ) * (n.choose ℓ : ℚ) * ((m : ℚ) + 1) ^ ℓ * a ^ (n - ℓ) -
          (m : ℚ) * ∑ ℓ ∈ Finset.range (n + 1),
            (n.choose ℓ : ℚ) * ((m : ℚ) + 1) ^ ℓ * a ^ (n - ℓ)) := by
      rw [mul_sub]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      dsimp [g_main]; ring
    rw [hsplit, binom_weighted_sum_rat (by omega : 1 ≤ n), binom_sum_rat]
    have hbase : (m : ℚ) + 1 + a = (n : ℚ) + 1 := by dsimp [a]; ring
    have hpow : ((n : ℚ) + 1) ^ n = ((n : ℚ) + 1) * ((n : ℚ) + 1) ^ (n - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    rw [hbase, hpow]
    dsimp [a]; ring
  have hmain_head : ∑ ℓ ∈ Finset.range (m + 1), g_main ℓ =
      a * (a ^ (n - m) * ((luckyPrefixCount m : ℚ) *
        ∑ ℓ ∈ Finset.range m,
          (n.choose ℓ : ℚ) * ((ℓ : ℚ) - (m : ℚ)) * ((m : ℚ) + 1) ^ ℓ * a ^ (m - 1 - ℓ))) := by
    rw [Finset.sum_range_succ, show g_main m = 0 by dsimp [g_main]; simp, add_zero,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓm : ℓ < m := Finset.mem_range.mp hℓ
    have hpow : a * (a ^ (n - m) * a ^ (m - 1 - ℓ)) = a ^ (n - ℓ) := by
      rw [← pow_add, ← pow_succ', show n - m + (m - 1 - ℓ) + 1 = n - ℓ by omega]
    dsimp [g_main]
    rw [← hpow]; ring
  have hcorr_sum : ∀ k₀ ∈ Finset.range m,
      ∑ ℓ ∈ Finset.Icc (m + 1) n, g_corr k₀ ℓ =
        -(a * (a ^ (n - m) *
          (((k₀ : ℚ) + 1) ^ ((k₀ : ℤ) - 1) * (luckyPrefixCount (m - k₀ - 1) : ℚ) *
            ((m : ℚ) + 1) ^ (m + 1) *
            ∑ ℓ ∈ Finset.Ico k₀ m,
              (n.choose ℓ : ℚ) * (ℓ.choose k₀ : ℚ) * ((ℓ : ℚ) - (m : ℚ)) *
                ((m : ℚ) - (k₀ : ℚ)) ^ ((ℓ : ℤ) - (m : ℤ)) * a ^ (m - 1 - ℓ)))) := fun k₀ hk₀ ↦ by
    have hk₀m : k₀ < m := Finset.mem_range.mp hk₀
    have hfull0 : ∑ ℓ ∈ Finset.range (n + 1), g_corr k₀ ℓ = 0 := by
      have hfac : ∑ ℓ ∈ Finset.range (n + 1), g_corr k₀ ℓ =
          (((k₀ : ℚ) + 1) ^ ((k₀ : ℤ) - 1) * (luckyPrefixCount (m - k₀ - 1) : ℚ) *
            ((m : ℚ) + 1) ^ (m + 1) / ((m : ℚ) - (k₀ : ℚ)) ^ (m - k₀)) *
          ∑ ℓ ∈ Finset.range (n + 1),
            (n.choose ℓ : ℚ) * (ℓ.choose k₀ : ℚ) * ((ℓ : ℚ) - (m : ℚ)) *
              ((m : ℚ) - (k₀ : ℚ)) ^ (ℓ - k₀) * a ^ (n - ℓ) := by
        rw [Finset.mul_sum]
      rw [hfac, binom_choose_weighted_cancel_rat hk₀m hm, mul_zero]
    rw [hrange_split (g_corr k₀), hfull0, zero_sub]
    congr 1
    rw [Finset.sum_range_succ, show g_corr k₀ m = 0 by dsimp [g_corr]; simp, add_zero,
      ← Finset.sum_range_add_sum_Ico (g_corr k₀) (by omega : k₀ ≤ m)]
    have hzero : ∑ ℓ ∈ Finset.range k₀, g_corr k₀ ℓ = 0 :=
      Finset.sum_eq_zero fun ℓ hℓ ↦ by
        dsimp [g_corr]
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hℓ)]; simp
    rw [hzero, zero_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓk : k₀ ≤ ℓ := (Finset.mem_Ico.mp hℓ).1
    have hℓm : ℓ < m := (Finset.mem_Ico.mp hℓ).2
    have hmk_ne : (m : ℚ) - (k₀ : ℚ) ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (by omega : m ≠ k₀))
    have hpow_a : a * (a ^ (n - m) * a ^ (m - 1 - ℓ)) = a ^ (n - ℓ) := by
      rw [← pow_add, ← pow_succ', show n - m + (m - 1 - ℓ) + 1 = n - ℓ by omega]
    have hzpow : ((m : ℚ) - (k₀ : ℚ)) ^ ((ℓ : ℤ) - (m : ℤ)) =
        ((m : ℚ) - (k₀ : ℚ)) ^ (ℓ - k₀) / ((m : ℚ) - (k₀ : ℚ)) ^ (m - k₀) := by
      rw [eq_div_iff (pow_ne_zero _ hmk_ne), ← zpow_natCast, ← zpow_natCast,
        ← zpow_add₀ hmk_ne]
      congr 1; omega
    dsimp [g_corr]
    rw [← hpow_a, hzpow]; ring
  rw [hrange_split g_main, hmain_full, hmain_head, Finset.sum_congr rfl hcorr_sum] at hsum_Icc
  simp only [Finset.sum_neg_distrib, sub_neg_eq_add] at hsum_Icc
  have hfactor : ∑ k₀ ∈ Finset.range m,
      a * (a ^ (n - m) *
        (((k₀ : ℚ) + 1) ^ ((k₀ : ℤ) - 1) * (luckyPrefixCount (m - k₀ - 1) : ℚ) *
          ((m : ℚ) + 1) ^ (m + 1) *
          ∑ ℓ ∈ Finset.Ico k₀ m,
            (n.choose ℓ : ℚ) * (ℓ.choose k₀ : ℚ) * ((ℓ : ℚ) - (m : ℚ)) *
              ((m : ℚ) - (k₀ : ℚ)) ^ ((ℓ : ℤ) - (m : ℤ)) * a ^ (m - 1 - ℓ))) =
      a * (a ^ (n - m) *
        ∑ k₀ ∈ Finset.range m,
          ((k₀ : ℚ) + 1) ^ ((k₀ : ℤ) - 1) * (luckyPrefixCount (m - k₀ - 1) : ℚ) *
            ((m : ℚ) + 1) ^ (m + 1) *
            ∑ ℓ ∈ Finset.Ico k₀ m,
              (n.choose ℓ : ℚ) * (ℓ.choose k₀ : ℚ) * ((ℓ : ℚ) - (m : ℚ)) *
                ((m : ℚ) - (k₀ : ℚ)) ^ ((ℓ : ℤ) - (m : ℤ)) * a ^ (m - 1 - ℓ)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
  rw [hfactor] at hsum_Icc
  have hcancel : a * (((m : ℚ) + 1) ^ (m + 1) * (luckySpotCount n ⟨m, by omega⟩ : ℚ)) =
      a * ((luckyPrefixCount m : ℚ) * ((n : ℚ) + 1) ^ (n - 1) -
        a ^ (n - m) * ((luckyPrefixCount m : ℚ) *
          ∑ ℓ ∈ Finset.range m,
            (n.choose ℓ : ℚ) * ((ℓ : ℚ) - (m : ℚ)) * ((m : ℚ) + 1) ^ ℓ * a ^ (m - 1 - ℓ) -
          ∑ k₀ ∈ Finset.range m,
            ((k₀ : ℚ) + 1) ^ ((k₀ : ℤ) - 1) * (luckyPrefixCount (m - k₀ - 1) : ℚ) *
              ((m : ℚ) + 1) ^ (m + 1) *
              ∑ ℓ ∈ Finset.Ico k₀ m,
                (n.choose ℓ : ℚ) * (ℓ.choose k₀ : ℚ) * ((ℓ : ℚ) - (m : ℚ)) *
                  ((m : ℚ) - (k₀ : ℚ)) ^ ((ℓ : ℤ) - (m : ℤ)) * a ^ (m - 1 - ℓ))) := by
    linarith [hsum_Icc]
  exact mul_left_cancel₀ ha_ne hcancel

end PrefixCounting

end Papers.arxiv_2412_07873
