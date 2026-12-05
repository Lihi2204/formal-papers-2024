module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Walzer, Marvin Williams, "A Simple
   yet Exact Analysis of the MultiQueue", arXiv:2410.08714, https://arxiv.org/abs/2410.08714.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_08714.ConcreteModel
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2410_08714.CylinderInvariant
import Papers.arxiv_2410_08714.JumpDecomposition

/-!
# Exact Coupling Between the Concrete σ-MultiQueue and the Gap Markov Chain

This module proves that the gap process `gapState` of the concrete `σ`-MultiQueue constructed in
`ConcreteModel.lean` evolves with exact transition kernel `multiQueueKernel σ`:

* `map_gapState_eq_pow_comp`: at every step `s`, the law of `gapState · s` under
  `multiQueueMeasure σ` equals `((multiQueueKernel σ) ^ s) ∘ₘ initGapMeasure n`.
* `map_gapState_choice_eq_prod`: at every step `s`, the pair `(gapState · s, choice s)` has
  product law `((multiQueueMeasure σ).map (gapState · s)).prod σ.toMeasure`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2410_08714

/-! ### Deterministic trajectory of revealed states -/

/-- Under `HasInfiniteQueues c`, `i ↦ c (topElem c deleted i)` is a bijection on `Fin n`. -/
private theorem HasInfiniteQueues.bijective_assign_topElem {n : ℕ} {c : ℕ → Fin n}
    (hc : HasInfiniteQueues c) (deleted : Finset ℕ) :
    Function.Bijective (fun i : Fin n => c (topElem c deleted i)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro i₁ i₂ h
  dsimp only at h
  have h1 := (hc.topElem_spec deleted i₁).2
  have h2 := (hc.topElem_spec deleted i₂).2
  rw [h] at h1
  exact (hc.strictMono_topElem deleted).injective (h1.symm.trans h2)

/-- The canonical revealed state of `(c, ch)` at step `s` (for `HasInfiniteQueues c`). -/
private def revealedAt {n : ℕ} (c ch : ℕ → Fin n) (s : ℕ) (hc : HasInfiniteQueues c) :
    RevealedState n where
  deleted := (deletedSet c ch s).image (fun x => (x, c x))
  tops := topElemSeq c ch s
  perm := Equiv.ofBijective (fun i => c (topElemSeq c ch s i))
    (by rw [topElemSeq_eq]; exact hc.bijective_assign_topElem (deletedSet c ch s))

/-- `delElems (revealedAt c ch s hc) = deletedSet c ch s`. -/
private theorem delElems_revealedAt {n : ℕ} (c ch : ℕ → Fin n) (s : ℕ)
    (hc : HasInfiniteQueues c) :
    delElems (revealedAt c ch s hc) = deletedSet c ch s := by
  rw [delElems_eq]
  ext x
  simp [revealedAt]

/-- For `c ∈ cylinderSet R` with `HasInfiniteQueues c` and `IsValidRevealed R`,
`topElem c (delElems R) = R.tops`. -/
private theorem HasInfiniteQueues.topElem_of_mem_cylinderSet {n : ℕ} [NeZero n]
    {c : ℕ → Fin n} (hc : HasInfiniteQueues c) {R : RevealedState n} (hR : IsValidRevealed R)
    (hmem : c ∈ cylinderSet R) :
    topElem c (delElems R) = R.tops := by
  classical
  rw [mem_cylinderSet_iff] at hmem
  have hq : ∀ i : Fin n, queueTop c (delElems R) (R.perm i) = R.tops i := by
    intro i
    apply le_antisymm
    · exact hc.queueTop_le (delElems R) (hmem.2.1 i) (hR.tops_not_del i)
    · by_contra hlt
      have hspec := hc.queueTop_mem (delElems R) (R.perm i)
      exact hmem.2.2 i _ (by omega) hspec.2 hspec.1
  have himg : Finset.univ.image (queueTop c (delElems R)) = Finset.univ.image R.tops := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, rfl⟩
      exact ⟨R.perm.symm q, by rw [← hq, Equiv.apply_symm_apply]⟩
    · rintro ⟨i, rfl⟩
      exact ⟨R.perm i, hq i⟩
  have hmono1 : StrictMono (topElem c (delElems R)) := hc.strictMono_topElem (delElems R)
  have hmono2 : StrictMono R.tops := hR.strictMono_tops
  have hrange : Set.range (topElem c (delElems R)) = Set.range R.tops := by
    ext x
    simp only [Set.mem_range]
    have h1 : (∃ i, topElem c (delElems R) i = x) ↔
        x ∈ Finset.univ.image (queueTop c (delElems R)) := by
      constructor
      · rintro ⟨i, rfl⟩; exact hc.topElem_mem_image (delElems R) i
      · exact fun hx => hc.exists_topElem_eq (delElems R) hx
    rw [h1, himg]
    simp
  have haux : ∀ k (hk : k < n), topElem c (delElems R) ⟨k, hk⟩ = R.tops ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      apply le_antisymm
      · obtain ⟨j, hj⟩ : ∃ j : Fin n, topElem c (delElems R) j = R.tops ⟨k, hk⟩ :=
          Set.mem_range.mp (hrange.symm ▸ Set.mem_range_self _)
        have hjk : k ≤ j.1 := by
          by_contra hlt
          have := ih j.1 (by omega) j.2
          rw [this] at hj
          have := hmono2.injective hj
          have : j.1 = k := congrArg Fin.val this
          omega
        rw [← hj]
        exact hmono1.monotone (Fin.le_iff_val_le_val.mpr hjk)
      · obtain ⟨j, hj⟩ : ∃ j : Fin n, R.tops j = topElem c (delElems R) ⟨k, hk⟩ :=
          Set.mem_range.mp (hrange ▸ Set.mem_range_self _)
        have hjk : k ≤ j.1 := by
          by_contra hlt
          have := ih j.1 (by omega) j.2
          rw [← this] at hj
          have := hmono1.injective hj
          have : j.1 = k := congrArg Fin.val this
          omega
        rw [← hj]
        exact hmono2.monotone (Fin.le_iff_val_le_val.mpr hjk)
  funext i
  exact haux i.1 i.2

/-- Every `revealedAt c ch s hc` is valid, contains `c`, and has `gapOf = gapState`. -/
private theorem revealedAt_props {n : ℕ} [NeZero n] (c ch : ℕ → Fin n) (s : ℕ)
    (hc : HasInfiniteQueues c) :
    IsValidRevealed (revealedAt c ch s hc) ∧
      c ∈ cylinderSet (revealedAt c ch s hc) ∧
      gapOf (revealedAt c ch s hc) = gapState c ch s := by
  have hdel_lt : ∀ s : ℕ, ∀ x ∈ deletedSet c ch s,
      x < topElemSeq c ch s ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
    intro s
    induction s with
    | zero => intro x hx; simp at hx
    | succ s ih =>
      have htop_le : ∀ q : Fin n, queueTop c (deletedSet c ch s) q ≤
          queueTop c (deletedSet c ch (s + 1)) q := by
        intro q
        have hmem := hc.queueTop_mem (deletedSet c ch (s + 1)) q
        refine hc.queueTop_le (deletedSet c ch s) hmem.1 (fun h => ?_)
        apply hmem.2
        have hx := Finset.mem_insert_of_mem (b := topElem c (deletedSet c ch s) (ch s)) h
        rwa [← deletedSet_succ] at hx
      have hlast_le :
          topElemSeq c ch s ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ ≤
            topElemSeq c ch (s + 1) ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
        obtain ⟨q, _, hq⟩ := Finset.mem_image.mp
          (hc.topElem_mem_image (deletedSet c ch s)
            ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩)
        have h1 : queueTop c (deletedSet c ch (s + 1)) q ∈
            Finset.univ.image (queueTop c (deletedSet c ch (s + 1))) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ q)
        obtain ⟨j, hj⟩ : ∃ j : Fin n,
            topElemSeq c ch (s + 1) j = queueTop c (deletedSet c ch (s + 1)) q := by
          rw [topElemSeq_eq]; exact hc.exists_topElem_eq (deletedSet c ch (s + 1)) h1
        calc
          topElemSeq c ch s ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
              = queueTop c (deletedSet c ch s) q := by rw [topElemSeq_eq, hq]
          _ ≤ queueTop c (deletedSet c ch (s + 1)) q := htop_le q
          _ = topElemSeq c ch (s + 1) j := hj.symm
          _ ≤ topElemSeq c ch (s + 1) ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
              rw [topElemSeq_eq]
              exact (hc.strictMono_topElem _).monotone (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
      intro x hx
      rw [deletedSet_succ, Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · by_cases hilt : (ch s).1 < n - 1
        · calc
            topElem c (deletedSet c ch s) (ch s)
                < topElem c (deletedSet c ch s) ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
                  hc.strictMono_topElem (deletedSet c ch s) (Fin.mk_lt_mk.mpr hilt)
            _ = topElemSeq c ch s ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
                  rw [topElemSeq_eq]
            _ ≤ topElemSeq c ch (s + 1) ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := hlast_le
        · have heq : ch s = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [heq]
          set t := topElem c (deletedSet c ch s) ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
          have hspec := hc.topElem_spec (deletedSet c ch s)
            ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩
          have hmem' := hc.queueTop_mem (deletedSet c ch (s + 1)) (c t)
          have hne : queueTop c (deletedSet c ch (s + 1)) (c t) ≠ t := by
            intro h
            have hnot_s := hmem'.2
            rw [h, deletedSet_succ, heq] at hnot_s
            exact hnot_s (Finset.mem_insert_self _ _)
          have hle : t ≤ queueTop c (deletedSet c ch (s + 1)) (c t) := by
            have htop_ct := htop_le (c t)
            rwa [hspec.2] at htop_ct
          have hlt : t < queueTop c (deletedSet c ch (s + 1)) (c t) := lt_of_le_of_ne hle hne.symm
          obtain ⟨j, hj⟩ : ∃ j : Fin n,
              topElemSeq c ch (s + 1) j = queueTop c (deletedSet c ch (s + 1)) (c t) := by
            rw [topElemSeq_eq]
            exact hc.exists_topElem_eq (deletedSet c ch (s + 1))
              (Finset.mem_image_of_mem _ (Finset.mem_univ (c t)))
          calc
            t < topElemSeq c ch (s + 1) j := hj ▸ hlt
            _ ≤ topElemSeq c ch (s + 1) ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ := by
                rw [topElemSeq_eq]
                exact (hc.strictMono_topElem _).monotone
                  (Fin.le_iff_val_le_val.mpr (by dsimp; omega))
      · exact lt_of_lt_of_le (ih x hx) hlast_le
  have hvalid : IsValidRevealed (revealedAt c ch s hc) := by
    refine ⟨by dsimp only [revealedAt]; rw [topElemSeq_eq]; exact hc.strictMono_topElem _,
      ?_, ?_, ?_⟩
    · intro p hp q hq hpq
      simp only [revealedAt, Finset.mem_image] at hp hq
      obtain ⟨x, _, rfl⟩ := hp
      obtain ⟨y, _, rfl⟩ := hq
      dsimp only at hpq
      subst hpq; rfl
    · intro i
      rw [delElems_revealedAt]
      dsimp only [revealedAt]
      rw [topElemSeq_eq]
      exact (hc.topElem_spec (deletedSet c ch s) i).1
    · intro p hp
      simp only [revealedAt, Finset.mem_image] at hp
      obtain ⟨x, hx, rfl⟩ := hp
      exact hdel_lt s x hx
  have hmem : c ∈ cylinderSet (revealedAt c ch s hc) := by
    rw [mem_cylinderSet_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      simp only [revealedAt, Finset.mem_image] at hp
      obtain ⟨x, _, rfl⟩ := hp; rfl
    · intro i; rfl
    · intro i x hxi hxnd hcx
      rw [delElems_revealedAt] at hxnd
      have hspec := hc.topElem_spec (deletedSet c ch s) i
      have hle := hc.queueTop_le (deletedSet c ch s) hcx hxnd
      dsimp only [revealedAt] at hxi
      change queueTop c (deletedSet c ch s) (c (topElemSeq c ch s i)) ≤ x at hle
      rw [topElemSeq_eq] at hxi hle
      rw [hspec.2] at hle
      omega
  have hgap : gapOf (revealedAt c ch s hc) = gapState c ch s := by
    funext i
    rw [gapOf_apply, gapState_apply, topRank_eq, topRank_eq, delElems_revealedAt]
    dsimp only [revealedAt]
    have hlt : topElemSeq c ch s ⟨i.1, by omega⟩ < topElemSeq c ch s ⟨i.1 + 1, by omega⟩ := by
      rw [topElemSeq_eq]
      exact hc.strictMono_topElem (deletedSet c ch s) (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    have hnotdel : topElemSeq c ch s ⟨i.1, by omega⟩ ∉ deletedSet c ch s := by
      rw [topElemSeq_eq]
      exact (hc.topElem_spec (deletedSet c ch s) ⟨i.1, by omega⟩).1
    have hunion :
        (Finset.range (topElemSeq c ch s ⟨i.1 + 1, by omega⟩)).filter (· ∉ deletedSet c ch s) =
          insert (topElemSeq c ch s ⟨i.1, by omega⟩)
            (((Finset.range (topElemSeq c ch s ⟨i.1, by omega⟩)).filter
                (· ∉ deletedSet c ch s)) ∪
              ((Finset.Ioo (topElemSeq c ch s ⟨i.1, by omega⟩)
                (topElemSeq c ch s ⟨i.1 + 1, by omega⟩)).filter
                (· ∉ deletedSet c ch s))) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_union,
        Finset.mem_Ioo]
      constructor
      · rintro ⟨hx, hxd⟩
        rcases lt_trichotomy x (topElemSeq c ch s ⟨i.1, by omega⟩) with h1 | hEq | h2
        · exact Or.inr (Or.inl ⟨h1, hxd⟩)
        · exact Or.inl hEq
        · exact Or.inr (Or.inr ⟨⟨h2, hx⟩, hxd⟩)
      · rintro (rfl | ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩)
        · exact ⟨hlt, hnotdel⟩
        · exact ⟨h1.trans hlt, h2⟩
        · exact ⟨h2, h3⟩
    have hnotmem : topElemSeq c ch s ⟨i.1, by omega⟩ ∉
        ((Finset.range (topElemSeq c ch s ⟨i.1, by omega⟩)).filter (· ∉ deletedSet c ch s)) ∪
          ((Finset.Ioo (topElemSeq c ch s ⟨i.1, by omega⟩)
            (topElemSeq c ch s ⟨i.1 + 1, by omega⟩)).filter (· ∉ deletedSet c ch s)) := by
      simp
    have hdisj : Disjoint
        ((Finset.range (topElemSeq c ch s ⟨i.1, by omega⟩)).filter (· ∉ deletedSet c ch s))
        ((Finset.Ioo (topElemSeq c ch s ⟨i.1, by omega⟩)
          (topElemSeq c ch s ⟨i.1 + 1, by omega⟩)).filter (· ∉ deletedSet c ch s)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioo] at hx1 hx2
      omega
    rw [hunion, Finset.card_insert_of_notMem hnotmem, Finset.card_union_of_disjoint hdisj]
    omega
  exact ⟨hvalid, hmem, hgap⟩

/-- One-step characterization: `revealedAt c ch (s + 1) hc` is `nextRevealed` of
`revealedAt c ch s hc` for the unique landing `(k, y)`. -/
private theorem revealedAt_succ_eq_nextRevealed {n : ℕ} [NeZero n] (c ch : ℕ → Fin n) (s : ℕ)
    (hc : HasInfiniteQueues c) :
    ∃ (k : Fin n) (hik : (ch s).1 ≤ k.1) (y : ℕ),
      (revealedAt c ch s hc).tops k < y ∧
      (∀ h : k.1 + 1 < n, y < (revealedAt c ch s hc).tops ⟨k.1 + 1, h⟩) ∧
      y ∉ delElems (revealedAt c ch s hc) ∧
      revealedAt c ch (s + 1) hc = nextRevealed (revealedAt c ch s hc) (ch s) k hik y := by
  let R := revealedAt c ch s hc
  have hR := (revealedAt_props c ch s hc).1
  let i := ch s
  let y := queueTop c (deletedSet c ch (s + 1)) (R.perm i)
  have hy_mem := hc.queueTop_mem (deletedSet c ch (s + 1)) (R.perm i)
  have hy_nd_succ : y ∉ deletedSet c ch (s + 1) := hy_mem.2
  have hy_nd : y ∉ delElems R := by
    rw [delElems_revealedAt]
    intro h; apply hy_nd_succ; rw [deletedSet_succ]; exact Finset.mem_insert_of_mem h
  have hy_ne_i : y ≠ R.tops i := by
    intro h; apply hy_nd_succ
    rw [h, deletedSet_succ]
    change topElemSeq c ch s i ∈ insert (topElem c (deletedSet c ch s) (ch s)) (deletedSet c ch s)
    rw [topElemSeq_eq]
    exact Finset.mem_insert_self _ _
  have hy_gt_i : R.tops i < y := by
    have hle : R.tops i ≤ y := by
      have hspec := hc.topElem_spec (deletedSet c ch s) i
      change topElemSeq c ch s i ≤ y
      rw [topElemSeq_eq, ← hspec.2]
      have hy1 : c y = c (topElem c (deletedSet c ch s) i) := by
        have := hy_mem.1
        change c y = c (topElemSeq c ch s i) at this
        rwa [topElemSeq_eq] at this
      exact hc.queueTop_le (deletedSet c ch s) hy1 (by rwa [← delElems_revealedAt c ch s hc])
    exact lt_of_le_of_ne hle hy_ne_i.symm
  have hy_ne_tops : ∀ j : Fin n, R.tops j ≠ y := by
    intro j hj
    by_cases hji : j = i
    · subst hji; exact hy_ne_i hj.symm
    · have hc1 : c (R.tops j) = R.perm j := rfl
      rw [hj, hy_mem.1] at hc1
      exact hji (R.perm.injective hc1.symm)
  have hnonempty : (Finset.univ.filter fun t : Fin n => R.tops t < y).Nonempty :=
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_gt_i⟩⟩
  let k := (Finset.univ.filter fun t : Fin n => R.tops t < y).max' hnonempty
  have hk_lo : R.tops k < y := (Finset.mem_filter.mp (Finset.max'_mem _ hnonempty)).2
  have hik : i.1 ≤ k.1 := Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_gt_i⟩)
  have hk_hi : ∀ h : k.1 + 1 < n, y < R.tops ⟨k.1 + 1, h⟩ := by
    intro h
    have hnot : (⟨k.1 + 1, h⟩ : Fin n) ∉ Finset.univ.filter (fun t : Fin n => R.tops t < y) := by
      intro hmem
      have hle : k.1 + 1 ≤ k.1 := Finset.le_max' _ _ hmem
      omega
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
    have hne := hy_ne_tops ⟨k.1 + 1, h⟩
    omega
  refine ⟨k, hik, y, hk_lo, hk_hi, hy_nd, ?_⟩
  let R' := nextRevealed R i k hik y
  have hR' : IsValidRevealed R' := nextRevealed_valid hR i k hik y hk_lo hk_hi hy_nd
  have hdel_eq : R'.deleted = (revealedAt c ch (s + 1) hc).deleted := by
    ext ⟨x, q⟩
    rw [show R'.deleted = insert (R.tops i, R.perm i) R.deleted from
      nextRevealed_deleted R i k hik y]
    simp only [R, revealedAt, deletedSet_succ, Finset.mem_insert, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩)
      · exact ⟨topElemSeq c ch s (ch s), Or.inl (congrFun (topElemSeq_eq c ch s) (ch s)), rfl, rfl⟩
      · exact ⟨a, Or.inr ha, rfl, rfl⟩
    · rintro ⟨a, rfl | ha, rfl, rfl⟩
      · exact Or.inl ⟨(congrFun (topElemSeq_eq c ch s) (ch s)).symm, by
          change c (topElem c (deletedSet c ch s) (ch s)) = c (topElemSeq c ch s (ch s))
          rw [topElemSeq_eq]⟩
      · exact Or.inr ⟨a, ha, rfl, rfl⟩
  have hc_mem_R' : c ∈ cylinderSet R' := by
    rw [mem_cylinderSet_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rw [hdel_eq] at hp
      simp only [revealedAt, Finset.mem_image] at hp
      obtain ⟨x, _, rfl⟩ := hp; rfl
    · intro j
      rw [show R'.tops j = _ from nextRevealed_tops R i k hik y j,
        show R'.perm j = _ from nextRevealed_perm R i k hik y j]
      split_ifs with h1 h2 h3
      · rfl
      · rfl
      · exact hy_mem.1
      · rfl
    · intro j x hxj hxnd' hcx
      have hxnd_succ : x ∉ deletedSet c ch (s + 1) := by
        rw [delElems_nextRevealed, delElems_revealedAt] at hxnd'
        rwa [deletedSet_succ, ← topElemSeq_eq]
      have hxnd_s : x ∉ deletedSet c ch s := fun h => by
        apply hxnd_succ; rw [deletedSet_succ]; exact Finset.mem_insert_of_mem h
      have hmemR := (mem_cylinderSet_iff _ _).mp (revealedAt_props c ch s hc).2.1
      rw [show R'.tops j = _ from nextRevealed_tops R i k hik y j] at hxj
      rw [show R'.perm j = _ from nextRevealed_perm R i k hik y j] at hcx
      split_ifs at hxj hcx with h1 h2 h3
      · exact hmemR.2.2 j x hxj (by rwa [delElems_revealedAt]) hcx
      · exact hmemR.2.2 ⟨j.1 + 1, by omega⟩ x hxj (by rwa [delElems_revealedAt]) hcx
      · have hle := hc.queueTop_le (deletedSet c ch (s + 1)) hcx hxnd_succ
        omega
      · exact hmemR.2.2 j x hxj (by rwa [delElems_revealedAt]) hcx
  have htops_eq : topElemSeq c ch (s + 1) = R'.tops := by
    have hde : delElems R' = deletedSet c ch (s + 1) := by
      rw [delElems_nextRevealed, delElems_revealedAt, deletedSet_succ, ← topElemSeq_eq]
      rfl
    rw [topElemSeq_eq, ← hde]
    exact hc.topElem_of_mem_cylinderSet hR' hc_mem_R'
  cases hR'_eq : R' with
  | mk d' t' p' =>
    have hR'_rhs : nextRevealed R i k hik y = { deleted := d', tops := t', perm := p' } := hR'_eq
    rw [hR'_rhs]
    dsimp only [revealedAt]
    congr 1
    · change (revealedAt c ch (s + 1) hc).deleted = d'
      rw [← hdel_eq, hR'_eq]
    · rw [htops_eq, hR'_eq]
    · refine Equiv.ext fun j => ?_
      change c (topElemSeq c ch (s + 1) j) = p' j
      rw [htops_eq, hR'_eq]
      have := ((mem_cylinderSet_iff _ _).mp hc_mem_R').2.1 j
      rwa [hR'_eq] at this

/-- Key trajectory-cylinder uniqueness: for any fixed choice sequence `ch` and step `s`, if `c₀`
and `c` both have infinite queues and `c ∈ cylinderSet (revealedAt c₀ ch s hc₀)`, then
`revealedAt c ch s hc = revealedAt c₀ ch s hc₀`. -/
private theorem revealedAt_eq_of_mem_cylinderSet {n : ℕ} [NeZero n] (ch : ℕ → Fin n) :
    ∀ s : ℕ, ∀ {c₀ c : ℕ → Fin n} (hc₀ : HasInfiniteQueues c₀) (hc : HasInfiniteQueues c),
      c ∈ cylinderSet (revealedAt c₀ ch s hc₀) →
      revealedAt c ch s hc = revealedAt c₀ ch s hc₀
  | 0, c₀, c, hc₀, hc, hmem => by
    have hR₀ := (revealedAt_props c₀ ch 0 hc₀).1
    have htops : topElemSeq c ch 0 = (revealedAt c₀ ch 0 hc₀).tops := by
      have hde : delElems (revealedAt c₀ ch 0 hc₀) = ∅ := by
        rw [delElems_revealedAt, deletedSet_zero]
      have := hc.topElem_of_mem_cylinderSet hR₀ hmem
      rw [topElemSeq_eq, deletedSet_zero]
      rwa [hde] at this
    cases hR : revealedAt c₀ ch 0 hc₀ with
    | mk d₀ t₀ p₀ =>
      dsimp only [revealedAt]
      congr 1
      · have hd0 : d₀ = (deletedSet c₀ ch 0).image (fun x => (x, c₀ x)) :=
          congrArg RevealedState.deleted hR.symm
        rw [hd0, deletedSet_zero, deletedSet_zero]
        simp
      · rw [htops, hR]
      · refine Equiv.ext fun j => ?_
        change c (topElemSeq c ch 0 j) = p₀ j
        rw [htops, hR]
        have := ((mem_cylinderSet_iff _ _).mp hmem).2.1 j
        rwa [hR] at this
  | s + 1, c₀, c, hc₀, hc, hmem => by
    obtain ⟨k, hik, y, hlo, _, _, hsucc⟩ := revealedAt_succ_eq_nextRevealed c₀ ch s hc₀
    have hR₀ := (revealedAt_props c₀ ch s hc₀).1
    have hmem_s : c ∈ cylinderSet (revealedAt c₀ ch s hc₀) := by
      rw [hsucc] at hmem
      exact cylinderSet_nextRevealed_subset hR₀ (ch s) k hik y hlo hmem
    have hprev := revealedAt_eq_of_mem_cylinderSet ch s hc₀ hc hmem_s
    have hdel_s : deletedSet c ch s = deletedSet c₀ ch s := by
      rw [← delElems_revealedAt c ch s hc, hprev, delElems_revealedAt]
    have htop_s : topElemSeq c ch s = topElemSeq c₀ ch s := by
      change (revealedAt c ch s hc).tops = (revealedAt c₀ ch s hc₀).tops
      rw [hprev]
    have hdel_succ : deletedSet c ch (s + 1) = deletedSet c₀ ch (s + 1) := by
      rw [deletedSet_succ, deletedSet_succ, ← topElemSeq_eq, ← topElemSeq_eq, hdel_s, htop_s]
    have hR₁ := (revealedAt_props c₀ ch (s + 1) hc₀).1
    have htops : topElemSeq c ch (s + 1) = (revealedAt c₀ ch (s + 1) hc₀).tops := by
      rw [topElemSeq_eq, hdel_succ, ← delElems_revealedAt c₀ ch (s + 1) hc₀]
      exact hc.topElem_of_mem_cylinderSet hR₁ hmem
    cases hR : revealedAt c₀ ch (s + 1) hc₀ with
    | mk d₁ t₁ p₁ =>
      dsimp only [revealedAt]
      congr 1
      · have hd0 : d₁ = (deletedSet c₀ ch (s + 1)).image (fun x => (x, c₀ x)) :=
          congrArg RevealedState.deleted hR.symm
        rw [hd0, hdel_succ]
        refine Finset.image_congr fun x hx => ?_
        have hpx : (x, c₀ x) ∈ (revealedAt c₀ ch (s + 1) hc₀).deleted :=
          Finset.mem_image_of_mem _ hx
        have hcx : c x = c₀ x := ((mem_cylinderSet_iff _ _).mp hmem).1 (x, c₀ x) hpx
        rw [hcx]
      · rw [htops, hR]
      · refine Equiv.ext fun j => ?_
        change c (topElemSeq c ch (s + 1) j) = p₁ j
        rw [htops, hR]
        have := ((mem_cylinderSet_iff _ _).mp hmem).2.1 j
        rwa [hR] at this

/-- Measurability of `{c | HasInfiniteQueues c}`. -/
private theorem measurableSet_hasInfiniteQueues (n : ℕ) :
    MeasurableSet {c : ℕ → Fin n | HasInfiniteQueues c} := by
  have hset : {c : ℕ → Fin n | HasInfiniteQueues c} =
      ⋂ q : Fin n, ⋂ M : ℕ, ⋃ x : ℕ, ⋃ (_ : M ≤ x), (fun c : ℕ → Fin n => c x) ⁻¹' {q} := by
    ext c
    simp [hasInfiniteQueues_iff]
  rw [hset]
  exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun M =>
    MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun _ =>
      (measurable_pi_apply x) (MeasurableSet.singleton q)

/-- Set of revealed states reachable at step `s` under choice sequence `ch`. -/
private def Reachable {n : ℕ} (ch : ℕ → Fin n) (s : ℕ) : Set (RevealedState n) :=
  {R | ∃ (c : ℕ → Fin n) (hc : HasInfiniteQueues c), revealedAt c ch s hc = R}

/-- Interval-membership condition for a candidate new top `y` in interval `k` after deleting `i`. -/
private def InInt {n : ℕ} (R : RevealedState n) (i k : Fin n) (y : ℕ) : Prop :=
  i.1 ≤ k.1 ∧ R.tops k < y ∧ (∀ h : k.1 + 1 < n, y < R.tops ⟨k.1 + 1, h⟩) ∧ y ∉ delElems R

/-- Matching condition that landing at `(k, y)` produces target gap state `d'`. -/
private def NextMatch {n : ℕ} (R : RevealedState n) (i k : Fin n) (y : ℕ) (d' : State n) : Prop :=
  ∃ h : InInt R i k y, gapOf (nextRevealed R i k h.1 y) = d'

/-- Exact deterministic one-step transition formula on `initAssignMeasure n` for fixed `ch`:
`initAssignMeasure n {c | gapState c ch (s + 1) = d'} =
  ∑' d, initAssignMeasure n {c | gapState c ch s = d} * multiQueueStepFrom n d (ch s) d'`. -/
private theorem initAssignMeasure_gapState_succ {n : ℕ} [NeZero n] (ch : ℕ → Fin n) (s : ℕ)
    (d' : State n) :
    initAssignMeasure n {c | gapState c ch (s + 1) = d'} =
      ∑' d : State n,
        initAssignMeasure n {c | gapState c ch s = d} * multiQueueStepFrom n d (ch s) d' := by
  classical
  let i := ch s
  have hstep_R : ∀ R : RevealedState n, R ∈ Reachable ch s →
      initAssignMeasure n (cylinderSet R ∩ {c | gapState c ch (s + 1) = d'}) =
        initAssignMeasure n (cylinderSet R) * multiQueueStepFrom n (gapOf R) i d' := by
    rintro R ⟨c₀, hc₀, rfl⟩
    let R₀ := revealedAt c₀ ch s hc₀
    have hR₀ := (revealedAt_props c₀ ch s hc₀).1
    let off : Fin n → ℕ → ℕ := fun k y =>
      ((Finset.Ioo (R₀.tops k) y).filter (· ∉ delElems R₀)).card
    let cell : Fin n → ℕ → Set (ℕ → Fin n) := fun k y =>
      if h : NextMatch R₀ i k y d' then cylinderSet (nextRevealed R₀ i k h.choose.1 y) else ∅
    have hae_eq :
        cylinderSet R₀ ∩ {c | gapState c ch (s + 1) = d'} =ᵐ[initAssignMeasure n]
          ⋃ (k : Fin n), ⋃ (y : ℕ), cell k y := by
      filter_upwards [ae_hasInfiniteQueues n] with c hc
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨hmem, hgap⟩
        have hreq : revealedAt c ch s hc = R₀ :=
          revealedAt_eq_of_mem_cylinderSet ch s hc₀ hc hmem
        obtain ⟨k, hik, y, hlo, hhi, hynd, hsucc⟩ := revealedAt_succ_eq_nextRevealed c ch s hc
        rw [hreq] at hlo hhi hynd hsucc
        have hIn : InInt R₀ i k y := ⟨hik, hlo, hhi, hynd⟩
        have hgap' : gapOf (nextRevealed R₀ i k hik y) = d' := by
          rw [← hsucc, (revealedAt_props c ch (s + 1) hc).2.2, hgap]
        have hm : NextMatch R₀ i k y d' := ⟨hIn, hgap'⟩
        refine ⟨k, y, ?_⟩
        dsimp only [cell]
        simp only [hm, ↓reduceDIte]
        rw [← hsucc]
        exact (revealedAt_props c ch (s + 1) hc).2.1
      · rintro ⟨k, y, hy⟩
        dsimp only [cell] at hy
        split_ifs at hy with h
        · obtain ⟨hik, hlo, hhi, hynd⟩ := h.choose
          have hgap' : gapOf (nextRevealed R₀ i k hik y) = d' := h.choose_spec
          have hmem₀ : c ∈ cylinderSet R₀ :=
            cylinderSet_nextRevealed_subset hR₀ i k hik y hlo hy
          have hreq : revealedAt c ch s hc = R₀ :=
            revealedAt_eq_of_mem_cylinderSet ch s hc₀ hc hmem₀
          have hdel_s : deletedSet c ch s = delElems R₀ := by
            rw [← delElems_revealedAt c ch s hc, hreq]
          have htop_s : topElemSeq c ch s = R₀.tops := by
            change (revealedAt c ch s hc).tops = R₀.tops; rw [hreq]
          have hdel_succ : deletedSet c ch (s + 1) =
              delElems (nextRevealed R₀ i k hik y) := by
            rw [delElems_nextRevealed, deletedSet_succ, ← topElemSeq_eq, hdel_s, htop_s]
          have hR' := nextRevealed_valid hR₀ i k hik y hlo hhi hynd
          have htop_succ : topElemSeq c ch (s + 1) = (nextRevealed R₀ i k hik y).tops := by
            rw [topElemSeq_eq, hdel_succ]; exact hc.topElem_of_mem_cylinderSet hR' hy
          have hgap_eq : gapState c ch (s + 1) = gapOf (nextRevealed R₀ i k hik y) := by
            rw [← (revealedAt_props c ch (s + 1) hc).2.2]
            funext j
            rw [gapOf_apply, gapOf_apply, delElems_revealedAt, hdel_succ]
            dsimp only [revealedAt]
            rw [htop_succ]
          exact ⟨hmem₀, hgap_eq.trans hgap'⟩
        · exact hy.elim
    have hdisj_ky : ∀ k₁ k₂ : Fin n, ∀ y₁ y₂ : ℕ,
        ∀ (h₁ : InInt R₀ i k₁ y₁) (h₂ : InInt R₀ i k₂ y₂), (k₁, y₁) ≠ (k₂, y₂) →
        Disjoint (cylinderSet (nextRevealed R₀ i k₁ h₁.1 y₁))
          (cylinderSet (nextRevealed R₀ i k₂ h₂.1 y₂)) := by
      intro k₁ k₂ y₁ y₂ h₁ h₂ hne
      rw [Set.disjoint_left]
      intro c hc1 hc2
      rw [mem_cylinderSet_iff] at hc1 hc2
      by_cases hy_eq : y₁ = y₂
      · subst hy_eq
        have hk_ne : k₁ ≠ k₂ := fun h => hne (by rw [h])
        by_cases hlt : k₁.1 < k₂.1
        · have h1 := h₁.2.2.1 (by omega)
          have h2 : R₀.tops ⟨k₁.1 + 1, by omega⟩ ≤ R₀.tops k₂ :=
            hR₀.strictMono_tops.monotone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
          have h3 := h₂.2.1
          omega
        · have hgt : k₂.1 < k₁.1 := lt_of_le_of_ne (by omega) (fun h => hk_ne (Fin.ext h.symm))
          have h1 := h₂.2.2.1 (by omega)
          have h2 : R₀.tops ⟨k₂.1 + 1, by omega⟩ ≤ R₀.tops k₁ :=
            hR₀.strictMono_tops.monotone (Fin.le_iff_val_le_val.mpr (by dsimp only; omega))
          have h3 := h₁.2.1
          omega
      · have hcontra : ∀ (k₁ k₂ : Fin n) (y₁ y₂ : ℕ)
            (h₁ : InInt R₀ i k₁ y₁) (h₂ : InInt R₀ i k₂ y₂), y₁ < y₂ →
            c ∈ cylinderSet (nextRevealed R₀ i k₁ h₁.1 y₁) →
            c ∈ cylinderSet (nextRevealed R₀ i k₂ h₂.1 y₂) → False := by
          intro k₁ k₂ y₁ y₂ h₁ h₂ hlt hc1' hc2'
          rw [mem_cylinderSet_iff] at hc1' hc2'
          have h1 : c y₁ = R₀.perm i := by
            have := hc1'.2.1 k₁
            rw [nextRevealed_tops, nextRevealed_perm] at this
            have ha : ¬ k₁.1 < i.1 := not_lt.mpr h₁.1
            simp only [ha, lt_irrefl, ↓reduceIte, ↓reduceDIte] at this
            exact this
          have hy1_nd' : y₁ ∉ delElems (nextRevealed R₀ i k₂ h₂.1 y₂) := by
            rw [delElems_nextRevealed, Finset.mem_insert]
            rintro (rfl | hdel)
            · have hle : R₀.tops i ≤ R₀.tops k₁ := hR₀.strictMono_tops.monotone h₁.1
              have hlt1 := h₁.2.1
              omega
            · exact h₁.2.2.2 hdel
          have h2 : c y₁ ≠ R₀.perm i := by
            have ha : ¬ k₂.1 < i.1 := not_lt.mpr h₂.1
            have := hc2'.2.2 k₂ y₁ (by
              rw [nextRevealed_tops]
              simp only [ha, lt_irrefl, ↓reduceIte, ↓reduceDIte]
              exact hlt) hy1_nd'
            rw [nextRevealed_perm] at this
            simp only [ha, lt_irrefl, ↓reduceIte, ↓reduceDIte] at this
            exact this
          exact h2 h1
        rw [← mem_cylinderSet_iff] at hc1 hc2
        rcases lt_or_gt_of_ne hy_eq with hlt | hlt
        · exact hcontra k₁ k₂ y₁ y₂ h₁ h₂ hlt hc1 hc2
        · exact hcontra k₂ k₁ y₂ y₁ h₂ h₁ hlt hc2 hc1
    have hmeas_cell : ∀ k y, MeasurableSet (cell k y) := by
      intro k y
      dsimp only [cell]
      split_ifs with h
      · exact measurableSet_cylinderSet
          (nextRevealed_valid hR₀ i k h.choose.1 y h.choose.2.1 h.choose.2.2.1 h.choose.2.2.2)
      · exact MeasurableSet.empty
    rw [measure_congr hae_eq, measure_iUnion]
    · rw [tsum_fintype, multiQueueStepFrom_eq_sum_jumpWeight, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [measure_iUnion]
      · rw [← ENNReal.tsum_mul_left]
        by_cases hik : i.1 ≤ k.1
        · have h_off_valid : ∀ y, InInt R₀ i k y → ValidJump (gapOf R₀) i k (off k y) := by
            intro y hy
            rw [validJump_iff]
            refine ⟨hik, fun hk_lt => ?_⟩
            rw [gapOf_apply]
            dsimp only [off]
            refine Finset.card_lt_card ⟨?_, ?_⟩
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_Ioo] at hx ⊢
              exact ⟨⟨hx.1.1, hx.1.2.trans (hy.2.2.1 (by omega))⟩, hx.2⟩
            · intro hsub
              have hmem : y ∈ (Finset.Ioo (R₀.tops ⟨k.1, by omega⟩)
                  (R₀.tops ⟨k.1 + 1, by omega⟩)).filter (· ∉ delElems R₀) := by
                simp only [Finset.mem_filter, Finset.mem_Ioo]
                exact ⟨⟨hy.2.1, hy.2.2.1 (by omega)⟩, hy.2.2.2⟩
              have := hsub hmem
              simp at this
          have h_off_inj : ∀ y₁ y₂, InInt R₀ i k y₁ → InInt R₀ i k y₂ →
              off k y₁ = off k y₂ → y₁ = y₂ := by
            intro y₁ y₂ h₁ h₂ heq
            by_contra hne
            wlog hlt : y₁ < y₂ generalizing y₁ y₂
            · exact this y₂ y₁ h₂ h₁ heq.symm (Ne.symm hne) (by omega)
            · have hcard_lt : off k y₁ < off k y₂ := by
                refine Finset.card_lt_card ⟨?_, ?_⟩
                · intro x hx
                  simp only [Finset.mem_filter, Finset.mem_Ioo] at hx ⊢
                  exact ⟨⟨hx.1.1, hx.1.2.trans hlt⟩, hx.2⟩
                · intro hsub
                  have hmem : y₁ ∈ (Finset.Ioo (R₀.tops k) y₂).filter (· ∉ delElems R₀) := by
                    simp [h₁.2.1, hlt, h₁.2.2.2]
                  have := hsub hmem
                  simp at this
              omega
          have h_off_surj : ∀ m, ValidJump (gapOf R₀) i k m →
              ∃ y, InInt R₀ i k y ∧ off k y = m := by
            intro m hm
            rw [validJump_iff] at hm
            by_cases hk_lt : k.1 < n - 1
            · let S := (Finset.Ioo (R₀.tops ⟨k.1, by omega⟩)
                (R₀.tops ⟨k.1 + 1, by omega⟩)).filter (· ∉ delElems R₀)
              have hm_lt : m < S.card := by
                have := hm.2 hk_lt; rwa [gapOf_apply] at this
              let y := S.orderEmbOfFin rfl ⟨m, hm_lt⟩
              have hyS : y ∈ S := Finset.orderEmbOfFin_mem S rfl ⟨m, hm_lt⟩
              simp only [S, Finset.mem_filter, Finset.mem_Ioo] at hyS
              have hIn : InInt R₀ i k y := ⟨hik, hyS.1.1, fun _ => hyS.1.2, hyS.2⟩
              refine ⟨y, hIn, ?_⟩
              have hfilt : (Finset.Ioo (R₀.tops k) y).filter (· ∉ delElems R₀) =
                  (Finset.univ.filter fun t : Fin S.card => t.1 < m).image
                    (S.orderEmbOfFin rfl) := by
                ext x
                simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_image, Finset.mem_univ,
                  true_and]
                constructor
                · rintro ⟨⟨h1, h2⟩, h3⟩
                  have hxS : x ∈ S := by
                    simp only [S, Finset.mem_filter, Finset.mem_Ioo]
                    exact ⟨⟨h1, h2.trans hyS.1.2⟩, h3⟩
                  have hmem_set : x ∈ Set.range (S.orderEmbOfFin rfl) := by
                    rw [Finset.range_orderEmbOfFin]; exact hxS
                  obtain ⟨t, ht⟩ := hmem_set
                  refine ⟨t, ?_, ht⟩
                  by_contra hge
                  have := (S.orderEmbOfFin rfl).monotone (Fin.le_iff_val_le_val.mpr
                    (by dsimp only; omega : (⟨m, hm_lt⟩ : Fin S.card).1 ≤ t.1))
                  change y ≤ S.orderEmbOfFin rfl t at this
                  omega
                · rintro ⟨t, htm, rfl⟩
                  have htS := Finset.orderEmbOfFin_mem S rfl t
                  simp only [S, Finset.mem_filter, Finset.mem_Ioo] at htS
                  have hlt : S.orderEmbOfFin rfl t < y :=
                    (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr htm)
                  exact ⟨⟨htS.1.1, hlt⟩, htS.2⟩
              unfold off
              rw [hfilt, Finset.card_image_of_injective _ (S.orderEmbOfFin rfl).injective]
              have hbij : (Finset.univ.filter fun t : Fin S.card => t.1 < m).image Fin.val =
                  Finset.range m := by
                ext a
                simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.mem_range]
                constructor
                · rintro ⟨t, ht, rfl⟩; exact ht
                · intro ha; exact ⟨⟨a, ha.trans hm_lt⟩, ha, rfl⟩
              rw [← Finset.card_image_of_injective _ Fin.val_injective, hbij, Finset.card_range]
            · have hk_eq : k = ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
                Fin.ext (by dsimp only; omega)
              let y := R₀.tops k + 1 + m
              have hgt_del : ∀ x, R₀.tops k < x → x ∉ delElems R₀ := by
                intro x hx hmem
                rw [delElems_eq] at hmem
                obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmem
                have hltp : p.1 < R₀.tops ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.one_pos⟩ :=
                  hR₀.del_lt_last p hp
                rw [← hk_eq] at hltp
                omega
              refine ⟨y, ⟨hik, by omega, fun h => by omega, hgt_del y (by omega)⟩, ?_⟩
              unfold off
              have hfilt : (Finset.Ioo (R₀.tops k) y).filter (· ∉ delElems R₀) =
                  Finset.Ioo (R₀.tops k) y := by
                rw [Finset.filter_eq_self]
                intro x hx; exact hgt_del x (Finset.mem_Ioo.mp hx).1
              rw [hfilt, Nat.card_Ioo]
              omega
          let fY : ℕ → ℝ≥0∞ := fun y => initAssignMeasure n (cell k y)
          let fM : ℕ → ℝ≥0∞ := fun m =>
            initAssignMeasure n (cylinderSet R₀) *
              (if ValidJump (gapOf R₀) i k m ∧ jumpState (gapOf R₀) i k m = d' then
                jumpWeight (gapOf R₀) i k m else 0)
          change ∑' y : ℕ, fY y = ∑' m : ℕ, fM m
          have hsumY : ∑' y : ℕ, fY y = ∑' y : ({y : ℕ | InInt R₀ i k y} : Set ℕ), fY y.1 :=
            (tsum_subtype_eq_of_support_subset (s := {y : ℕ | InInt R₀ i k y}) (fun y hy => by
              by_contra hnot
              apply hy
              have hnm : ¬ NextMatch R₀ i k y d' := fun h => hnot h.choose
              simp [fY, cell, hnm])).symm
          have hsumM : ∑' m : ℕ, fM m =
              ∑' m : ({m : ℕ | ValidJump (gapOf R₀) i k m} : Set ℕ), fM m.1 :=
            (tsum_subtype_eq_of_support_subset (s := {m : ℕ | ValidJump (gapOf R₀) i k m})
              (fun m hm => by
                by_contra hnot
                simp only [Set.mem_ofPred_eq] at hnot
                apply hm; simp [fM, hnot])).symm
          rw [hsumY, hsumM]
          let e : ({y : ℕ | InInt R₀ i k y} : Set ℕ) ≃
              ({m : ℕ | ValidJump (gapOf R₀) i k m} : Set ℕ) :=
            Equiv.ofBijective (fun y => ⟨off k y.1, h_off_valid y.1 y.2⟩)
              ⟨fun y₁ y₂ h => Subtype.ext (h_off_inj y₁.1 y₂.1 y₁.2 y₂.2 (congrArg Subtype.val h)),
               fun m => by
                 obtain ⟨y, hy, hyeq⟩ := h_off_surj m.1 m.2
                 exact ⟨⟨y, hy⟩, Subtype.ext hyeq⟩⟩
          rw [← e.tsum_eq]
          refine tsum_congr fun ⟨y, hy⟩ => ?_
          dsimp only [fY, fM, cell]
          have he : (e ⟨y, hy⟩).1 = off k y := rfl
          rw [he]
          have hval : ValidJump (gapOf R₀) i k (off k y) := h_off_valid y hy
          have hgap_eq : gapOf (nextRevealed R₀ i k hy.1 y) =
              jumpState (gapOf R₀) i k (off k y) :=
            gapOf_nextRevealed hR₀ i k hy.1 y hy.2.1 hy.2.2.1 hy.2.2.2
          by_cases hjeq : jumpState (gapOf R₀) i k (off k y) = d'
          · have hg' : gapOf (nextRevealed R₀ i k hy.1 y) = d' := hgap_eq.trans hjeq
            have hnm : NextMatch R₀ i k y d' := ⟨hy, hg'⟩
            simp only [hnm, ↓reduceDIte, hval, hjeq, and_self, ↓reduceIte]
            exact initAssignMeasure_nextRevealed hR₀ i k hy.1 y hy.2.1 hy.2.2.1 hy.2.2.2
          · have hnm : ¬ NextMatch R₀ i k y d' := fun h => hjeq (hgap_eq.symm.trans h.choose_spec)
            simp [hnm, hjeq]
        · have hL : ∀ y : ℕ, initAssignMeasure n (cell k y) = 0 := fun y => by
            have hnm : ¬ NextMatch R₀ i k y d' := fun h => hik h.choose.1
            simp [cell, hnm]
          have hR : ∀ m : ℕ,
              initAssignMeasure n (cylinderSet R₀) *
                (if ValidJump (gapOf R₀) i k m ∧ jumpState (gapOf R₀) i k m = d' then
                  jumpWeight (gapOf R₀) i k m else 0) = 0 := fun m => by
            have hnv : ¬ ValidJump (gapOf R₀) i k m := fun h => hik ((validJump_iff _ _ _ _).mp h).1
            simp [hnv]
          rw [tsum_eq_zero_iff.mpr hL, tsum_eq_zero_iff.mpr hR]
      · intro y₁ y₂ hne
        dsimp only [Function.onFun, cell]
        split_ifs with h1 h2
        · exact hdisj_ky k k y₁ y₂ h1.choose h2.choose (by simp [hne])
        · exact Set.disjoint_empty _
        · exact Set.empty_disjoint _
        · exact Set.empty_disjoint _
      · exact hmeas_cell k
    · intro k₁ k₂ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_iUnion_left]
      intro y₁
      rw [Set.disjoint_iUnion_right]
      intro y₂
      dsimp only [cell]
      split_ifs with h1 h2
      · exact hdisj_ky k₁ k₂ y₁ y₂ h1.choose h2.choose (by simp [hne])
      · exact Set.disjoint_empty _
      · exact Set.empty_disjoint _
      · exact Set.empty_disjoint _
    · intro k; exact MeasurableSet.iUnion (hmeas_cell k)
  -- Partition any measurable set `E` by `R ∈ Reachable ch s` on the full-measure set `InfQ`
  let InfQ : Set (ℕ → Fin n) := {c | HasInfiniteQueues c}
  have hmeas_InfQ : MeasurableSet InfQ := measurableSet_hasInfiniteQueues n
  have hae_inter_InfQ : ∀ A : Set (ℕ → Fin n), A ∩ InfQ =ᵐ[initAssignMeasure n] A := fun A => by
    filter_upwards [ae_hasInfiniteQueues n] with c hc
    simp [InfQ, hc]
  have hpart_s : ∀ E : Set (ℕ → Fin n), MeasurableSet E →
      initAssignMeasure n E =
        ∑' R : ({R : RevealedState n | R ∈ Reachable ch s} : Set (RevealedState n)),
          initAssignMeasure n (cylinderSet R.1 ∩ E) := by
    intro E hE
    have hae : E =ᵐ[initAssignMeasure n]
        ⋃ R : ({R : RevealedState n | R ∈ Reachable ch s} : Set (RevealedState n)),
          (cylinderSet R.1 ∩ E ∩ InfQ) := by
      filter_upwards [ae_hasInfiniteQueues n] with c hc
      simp only [Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro hcE
        exact ⟨⟨revealedAt c ch s hc, ⟨c, hc, rfl⟩⟩, ⟨(revealedAt_props c ch s hc).2.1, hcE⟩, hc⟩
      · rintro ⟨_, ⟨_, hcE⟩, _⟩; exact hcE
    rw [measure_congr hae, measure_iUnion]
    · refine tsum_congr fun R => measure_congr (hae_inter_InfQ _)
    · intro R₁ R₂ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro c ⟨⟨hc1, _⟩, hcInf⟩ ⟨⟨hc2, _⟩, _⟩
      obtain ⟨c₁, hc₁, hEq1⟩ := R₁.2
      obtain ⟨c₂, hc₂, hEq2⟩ := R₂.2
      have h1 : revealedAt c ch s hcInf = R₁.1 := by
        rw [← hEq1]; exact revealedAt_eq_of_mem_cylinderSet ch s hc₁ hcInf (hEq1 ▸ hc1)
      have h2 : revealedAt c ch s hcInf = R₂.1 := by
        rw [← hEq2]; exact revealedAt_eq_of_mem_cylinderSet ch s hc₂ hcInf (hEq2 ▸ hc2)
      exact hne (Subtype.ext (h1.symm.trans h2))
    · intro R
      obtain ⟨c₀, hc₀, hEq⟩ := R.2
      have hvalid : IsValidRevealed R.1 := hEq ▸ (revealedAt_props c₀ ch s hc₀).1
      exact ((measurableSet_cylinderSet hvalid).inter hE).inter hmeas_InfQ
  -- Helper: on `cylinderSet R` (`R ∈ Reachable ch s`), `gapState c ch s = gapOf R` a.e.
  have hcyl_gap : ∀ (R : RevealedState n), R ∈ Reachable ch s → ∀ d : State n,
      initAssignMeasure n (cylinderSet R ∩ {c | gapState c ch s = d}) =
        if gapOf R = d then initAssignMeasure n (cylinderSet R) else 0 := by
    rintro R ⟨c₀, hc₀, rfl⟩ d
    by_cases hgd : gapOf (revealedAt c₀ ch s hc₀) = d
    · simp only [hgd, ↓reduceIte]
      refine measure_congr ?_
      filter_upwards [ae_hasInfiniteQueues n] with c hc
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hmem
      have hreq := revealedAt_eq_of_mem_cylinderSet ch s hc₀ hc hmem
      rw [← (revealedAt_props c ch s hc).2.2, hreq, hgd]
    · simp only [hgd, ↓reduceIte]
      have hae0 : cylinderSet (revealedAt c₀ ch s hc₀) ∩ {c | gapState c ch s = d} =ᵐ[
          initAssignMeasure n] (∅ : Set (ℕ → Fin n)) := by
        filter_upwards [ae_hasInfiniteQueues n] with c hc
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and]
        intro hmem hgap
        have hreq := revealedAt_eq_of_mem_cylinderSet ch s hc₀ hc hmem
        apply hgd
        rw [← hreq, (revealedAt_props c ch s hc).2.2, hgap]
      rw [measure_congr hae0, measure_empty]
  have hmeas_succ : MeasurableSet {c : ℕ → Fin n | gapState c ch (s + 1) = d'} :=
    (measurable_gapState_assign ch (s + 1)) (MeasurableSet.singleton d')
  have hmeas_cur : ∀ d : State n, MeasurableSet {c : ℕ → Fin n | gapState c ch s = d} := fun d =>
    (measurable_gapState_assign ch s) (MeasurableSet.singleton d)
  rw [hpart_s _ hmeas_succ]
  calc
    ∑' R : ({R : RevealedState n | R ∈ Reachable ch s} : Set (RevealedState n)),
        initAssignMeasure n (cylinderSet R.1 ∩ {c | gapState c ch (s + 1) = d'})
      = ∑' R : ({R : RevealedState n | R ∈ Reachable ch s} : Set (RevealedState n)),
          initAssignMeasure n (cylinderSet R.1) * multiQueueStepFrom n (gapOf R.1) i d' :=
        tsum_congr fun R => hstep_R R.1 R.2
    _ = ∑' R : ({R : RevealedState n | R ∈ Reachable ch s} : Set (RevealedState n)),
          ∑' d : State n,
            if gapOf R.1 = d then
              initAssignMeasure n (cylinderSet R.1) * multiQueueStepFrom n d i d'
            else 0 := by
        refine tsum_congr fun R => ?_
        rw [tsum_eq_single (gapOf R.1)]
        · simp
        · intro d hd; simp [Ne.symm hd]
    _ = ∑' d : State n,
          ∑' R : ({R : RevealedState n | R ∈ Reachable ch s} : Set (RevealedState n)),
            if gapOf R.1 = d then
              initAssignMeasure n (cylinderSet R.1) * multiQueueStepFrom n d i d'
            else 0 := tsum_comm
    _ = ∑' d : State n,
          (∑' R : ({R : RevealedState n | R ∈ Reachable ch s} : Set (RevealedState n)),
            if gapOf R.1 = d then initAssignMeasure n (cylinderSet R.1) else 0) *
              multiQueueStepFrom n d i d' := by
        refine tsum_congr fun d => ?_
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun R => by split_ifs <;> simp
    _ = ∑' d : State n,
          initAssignMeasure n {c | gapState c ch s = d} * multiQueueStepFrom n d i d' := by
        refine tsum_congr fun d => ?_
        congr 1
        rw [hpart_s _ (hmeas_cur d)]
        exact tsum_congr fun R => (hcyl_gap R.1 R.2 d).symm

/-! ### Finite-prefix independence on `choiceSeqMeasure σ` -/

/-- Under the i.i.d. product measure `choiceSeqMeasure σ`, any function `F` depending only on the
first `s` coordinates `ch 0, …, ch (s - 1)` is independent of `ch s`. -/
private theorem lintegral_choiceSeq_prefix_mul {n : ℕ} [NeZero n] (σ : PMF (Fin n)) (s : ℕ)
    (F : (ℕ → Fin n) → ℝ≥0∞) (hF : ∀ ch₁ ch₂, (∀ t < s, ch₁ t = ch₂ t) → F ch₁ = F ch₂)
    (G : Fin n → ℝ≥0∞) :
    ∫⁻ ch, F ch * G (ch s) ∂(choiceSeqMeasure σ) =
      (∫⁻ ch, F ch ∂(choiceSeqMeasure σ)) * (∑ i : Fin n, σ i * G i) := by
  classical
  let ext : (Fin s → Fin n) → (ℕ → Fin n) := fun a t =>
    if ht : t < s then a ⟨t, ht⟩ else ⟨0, NeZero.pos n⟩
  let P : (Fin s → Fin n) → Set (ℕ → Fin n) := fun a =>
    Set.pi (Finset.range s : Set ℕ) (fun t => if ht : t < s then {a ⟨t, ht⟩} else Set.univ)
  let Q : (Fin s → Fin n) → Fin n → Set (ℕ → Fin n) := fun a i =>
    Set.pi (Finset.range (s + 1) : Set ℕ)
      (fun t => if ht : t < s then {a ⟨t, ht⟩} else if t = s then {i} else Set.univ)
  have hmeas_P : ∀ a, MeasurableSet (P a) := fun a =>
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => MeasurableSet.of_discrete
  have hmeas_Q : ∀ a i, MeasurableSet (Q a i) := fun a i =>
    MeasurableSet.pi (Finset.countable_toSet _) fun _ _ => MeasurableSet.of_discrete
  have hP_mem : ∀ (a : Fin s → Fin n) (ch : ℕ → Fin n),
      ch ∈ P a ↔ (fun t : Fin s => ch t.1) = a := by
    intro a ch
    simp only [P, Set.mem_pi, Finset.mem_coe, Finset.mem_range, funext_iff]
    constructor
    · intro h t
      have ht := h t.1 t.2
      simpa [t.2] using ht
    · intro h t ht
      simp only [ht, ↓reduceDIte, Set.mem_singleton_iff]
      exact h ⟨t, ht⟩
  have hQ_mem : ∀ (a : Fin s → Fin n) (i : Fin n) (ch : ℕ → Fin n),
      ch ∈ Q a i ↔ (fun t : Fin s => ch t.1) = a ∧ ch s = i := by
    intro a i ch
    simp only [Q, Set.mem_pi, Finset.mem_coe, Finset.mem_range, funext_iff]
    constructor
    · intro h
      refine ⟨fun t => ?_, ?_⟩
      · have ht := h t.1 (Nat.lt_succ_of_lt t.2); simpa [t.2] using ht
      · have hs := h s (Nat.lt_succ_self s); simpa [lt_irrefl] using hs
    · rintro ⟨ha, hs⟩ t ht
      by_cases hts : t < s
      · simp only [hts, ↓reduceDIte, Set.mem_singleton_iff]; exact ha ⟨t, hts⟩
      · have hteq : t = s := by omega
        simp only [hts, ↓reduceDIte]
        simp only [hteq, ↓reduceIte, Set.mem_singleton_iff]
        exact hs
  have hμQ : ∀ a i, choiceSeqMeasure σ (Q a i) = choiceSeqMeasure σ (P a) * σ i := by
    intro a i
    rw [choiceSeqMeasure_eq_infinitePi,
      Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete,
      Measure.infinitePi_pi _ fun _ _ => MeasurableSet.of_discrete,
      Finset.prod_range_succ]
    congr 1
    · refine Finset.prod_congr rfl fun t ht => ?_
      have hts : t < s := Finset.mem_range.mp ht
      simp [hts]
    · simp only [lt_irrefl, ↓reduceDIte, ↓reduceIte]
      exact PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton i)
  have hF_eq : ∀ ch, F ch = ∑ a : Fin s → Fin n, (P a).indicator (fun _ => F (ext a)) ch := by
    intro ch
    let a₀ : Fin s → Fin n := fun t => ch t.1
    rw [Finset.sum_eq_single a₀]
    · rw [Set.indicator_of_mem ((hP_mem a₀ ch).mpr rfl)]
      exact hF ch (ext a₀) (fun t ht => by simp [ext, a₀, ht])
    · intro a _ ha
      exact Set.indicator_of_notMem (fun h => ha ((hP_mem a ch).mp h).symm) _
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hFG_eq : ∀ ch, F ch * G (ch s) =
      ∑ a : Fin s → Fin n, ∑ i : Fin n,
        (Q a i).indicator (fun _ => F (ext a) * G i) ch := by
    intro ch
    let a₀ : Fin s → Fin n := fun t => ch t.1
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single (ch s)]
      · rw [Set.indicator_of_mem ((hQ_mem a₀ (ch s) ch).mpr ⟨rfl, rfl⟩)]
        congr 1
        exact hF ch (ext a₀) (fun t ht => by simp [ext, a₀, ht])
      · intro i _ hi
        exact Set.indicator_of_notMem (fun h => hi ((hQ_mem a₀ i ch).mp h).2.symm) _
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro a _ ha
      refine Finset.sum_eq_zero fun i _ => ?_
      exact Set.indicator_of_notMem (fun h => ha ((hQ_mem a i ch).mp h).1.symm) _
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hIntF : ∫⁻ ch, F ch ∂(choiceSeqMeasure σ) =
      ∑ a : Fin s → Fin n, F (ext a) * choiceSeqMeasure σ (P a) := by
    have hfun : F = fun ch => ∑ a : Fin s → Fin n, (P a).indicator (fun _ => F (ext a)) ch :=
      funext hF_eq
    conv_lhs => rw [hfun]
    rw [lintegral_finsetSum _ (fun a _ => measurable_const.indicator (hmeas_P a))]
    refine Finset.sum_congr rfl fun a _ => lintegral_indicator_const (hmeas_P a) _
  have hIntFG : ∫⁻ ch, F ch * G (ch s) ∂(choiceSeqMeasure σ) =
      ∑ a : Fin s → Fin n, ∑ i : Fin n,
        (F (ext a) * G i) * (choiceSeqMeasure σ (P a) * σ i) := by
    have hfun : (fun ch => F ch * G (ch s)) =
        fun ch => ∑ a : Fin s → Fin n, ∑ i : Fin n,
          (Q a i).indicator (fun _ => F (ext a) * G i) ch := funext hFG_eq
    conv_lhs => rw [hfun]
    rw [lintegral_finsetSum _ (fun a _ =>
      Finset.measurable_sum _ fun i _ => measurable_const.indicator (hmeas_Q a i))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [lintegral_finsetSum _ (fun i _ => measurable_const.indicator (hmeas_Q a i))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [lintegral_indicator_const (hmeas_Q a i), hμQ]
  rw [hIntFG, hIntF, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-! ### Exact coupling theorems -/

/-- Two measures on a countable discrete space agree iff they agree on all singletons. -/
private theorem measure_eq_of_singleton {α : Type*} [MeasurableSpace α] [Countable α]
    [DiscreteMeasurableSpace α] {μ ν : Measure α} (h : ∀ x : α, μ {x} = ν {x}) :
    μ = ν := by
  ext S _
  rw [← Set.biUnion_of_singleton S,
    measure_biUnion (Set.to_countable S) (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
      (fun _ _ => MeasurableSet.of_discrete),
    measure_biUnion (Set.to_countable S) (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy)
      (fun _ _ => MeasurableSet.of_discrete)]
  exact tsum_congr fun x => h x.1

/-- Measurability of `ch ↦ initAssignMeasure n {c | gapState c ch s = d}` (depends on prefix
`Fin s → Fin n`). -/
private theorem measurable_assign_prob {n : ℕ} [NeZero n] (s : ℕ) (d : State n) :
    Measurable (fun ch : ℕ → Fin n => initAssignMeasure n {c | gapState c ch s = d}) := by
  let ext : (Fin s → Fin n) → (ℕ → Fin n) := fun a t =>
    if ht : t < s then a ⟨t, ht⟩ else ⟨0, NeZero.pos n⟩
  have hfact : (fun ch : ℕ → Fin n => initAssignMeasure n {c | gapState c ch s = d}) =
      (fun a : Fin s → Fin n => initAssignMeasure n {c | gapState c (ext a) s = d}) ∘
        (fun ch (t : Fin s) => ch t.1) := by
    funext ch
    dsimp only [Function.comp_apply]
    congr 1
    ext c
    simp only [Set.mem_ofPred_eq]
    rw [gapState_congr_ch c ch (ext fun t : Fin s => ch t.1) s (fun t ht => by simp [ext, ht])]
  rw [hfact]
  exact (measurable_of_countable _).comp (measurable_pi_iff.mpr fun t => measurable_pi_apply t.1)

/-- At every step `s`, the law of `gapState ω.1 ω.2 s` under `multiQueueMeasure σ` equals
`((multiQueueKernel σ) ^ s) ∘ₘ initGapMeasure n`. -/
theorem map_gapState_eq_pow_comp {n : ℕ} [NeZero n] (σ : PMF (Fin n)) (s : ℕ) :
    (multiQueueMeasure σ).map (fun ω => gapState ω.1 ω.2 s) =
      ((multiQueueKernel σ) ^ s) ∘ₘ initGapMeasure n := by
  induction s with
  | zero =>
    refine measure_eq_of_singleton fun d => ?_
    rw [pow_zero]
    change ((multiQueueMeasure σ).map (fun ω => gapState ω.1 ω.2 0)) {d} =
      (Kernel.id ∘ₘ initGapMeasure n) {d}
    rw [Measure.id_comp,
      Measure.map_apply (measurable_gapState 0) (MeasurableSet.singleton d),
      initGapMeasure_eq_map,
      Measure.map_apply (measurable_gapState_assign _ 0) (MeasurableSet.singleton d)]
    have hset : (fun ω : (ℕ → Fin n) × (ℕ → Fin n) => gapState ω.1 ω.2 0) ⁻¹' {d} =
        ((fun c : ℕ → Fin n => gapState c (fun _ => ⟨0, NeZero.pos n⟩) 0) ⁻¹' {d}) ×ˢ Set.univ := by
      ext ⟨c, ch⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Set.mem_univ, and_true]
      rw [gapState_congr_ch c ch (fun _ => ⟨0, NeZero.pos n⟩) 0 (fun t ht => by omega)]
    rw [hset, multiQueueMeasure_eq_prod, Measure.prod_prod, measure_univ, mul_one]
  | succ s ih =>
    refine measure_eq_of_singleton fun d' => ?_
    rw [Measure.map_apply (measurable_gapState (s + 1)) (MeasurableSet.singleton d')]
    have hpre_succ : MeasurableSet
        ((fun ω : (ℕ → Fin n) × (ℕ → Fin n) => gapState ω.1 ω.2 (s + 1)) ⁻¹' {d'}) :=
      (measurable_gapState (s + 1)) (MeasurableSet.singleton d')
    rw [multiQueueMeasure_eq_prod, Measure.prod_apply_symm hpre_succ]
    have hinner : ∀ ch : ℕ → Fin n,
        initAssignMeasure n ((fun c => (c, ch)) ⁻¹'
            ((fun ω : (ℕ → Fin n) × (ℕ → Fin n) => gapState ω.1 ω.2 (s + 1)) ⁻¹' {d'})) =
          ∑' d : State n,
            initAssignMeasure n {c | gapState c ch s = d} * multiQueueStepFrom n d (ch s) d' :=
      fun ch => initAssignMeasure_gapState_succ ch s d'
    simp_rw [hinner]
    rw [lintegral_tsum
      (f := fun d ch =>
        initAssignMeasure n {c | gapState c ch s = d} * multiQueueStepFrom n d (ch s) d')
      (fun d => ((measurable_assign_prob s d).mul
        ((measurable_of_countable (fun i : Fin n => multiQueueStepFrom n d i d')).comp
          (measurable_pi_apply s))).aemeasurable)]
    have hstep_term : ∀ d : State n,
        (∫⁻ ch, initAssignMeasure n {c | gapState c ch s = d} *
            multiQueueStepFrom n d (ch s) d' ∂(choiceSeqMeasure σ)) =
          ((multiQueueMeasure σ).map (fun ω => gapState ω.1 ω.2 s)) {d} *
            (multiQueueKernel σ d) {d'} := by
      intro d
      rw [lintegral_choiceSeq_prefix_mul σ s
        (fun ch => initAssignMeasure n {c | gapState c ch s = d})
        (fun ch₁ ch₂ h => by
          congr 1; ext c; simp only [Set.mem_ofPred_eq]; rw [gapState_congr_ch c ch₁ ch₂ s h])
        (fun i => multiQueueStepFrom n d i d')]
      congr 1
      · rw [Measure.map_apply (measurable_gapState s) (MeasurableSet.singleton d),
          multiQueueMeasure_eq_prod,
          Measure.prod_apply_symm ((measurable_gapState s) (MeasurableSet.singleton d))]
        rfl
      · rw [multiQueueKernel_eq_ofPMF, Kernel.ofPMF_apply, PMF.toMeasure_apply_singleton _ _
          (MeasurableSet.singleton d'), multiQueueStep_eq_bind, PMF.bind_apply, tsum_fintype]
    simp_rw [hstep_term, ih]
    -- Rewrite RHS `((multiQueueKernel σ) ^ (s + 1) ∘ₘ initGapMeasure n) {d'}`
    have hpow :
        (multiQueueKernel σ) ^ (s + 1) = (multiQueueKernel σ) ∘ₖ ((multiQueueKernel σ) ^ s) :=
      pow_succ' (multiQueueKernel σ) s
    rw [hpow, ← Measure.comp_assoc]
    change _ = ((((multiQueueKernel σ) ^ s) ∘ₘ initGapMeasure n).bind (multiQueueKernel σ)) {d'}
    rw [Measure.bind_apply (MeasurableSet.singleton d') (Kernel.aemeasurable _)]
    have hlint :
        ∫⁻ d, (multiQueueKernel σ d) {d'} ∂(((multiQueueKernel σ) ^ s) ∘ₘ initGapMeasure n) =
          ∑' d : State n,
            (((multiQueueKernel σ) ^ s) ∘ₘ initGapMeasure n) {d} *
              (multiQueueKernel σ d) {d'} := by
      rw [lintegral_countable']
      refine tsum_congr fun d => mul_comm _ _
    exact hlint.symm

/-- At every step `s`, the pair `(gapState s, choice s)` has product distribution
`((multiQueueMeasure σ).map (gapState s)).prod σ.toMeasure`. -/
theorem map_gapState_choice_eq_prod {n : ℕ} [NeZero n] (σ : PMF (Fin n)) (s : ℕ) :
    (multiQueueMeasure σ).map (fun ω => (gapState ω.1 ω.2 s, ω.2 s)) =
      ((multiQueueMeasure σ).map (fun ω => gapState ω.1 ω.2 s)).prod σ.toMeasure := by
  have hm : Measurable (fun ω : (ℕ → Fin n) × (ℕ → Fin n) => (gapState ω.1 ω.2 s, ω.2 s)) :=
    (measurable_gapState s).prodMk ((measurable_pi_apply s).comp measurable_snd)
  refine measure_eq_of_singleton fun ⟨d, i⟩ => ?_
  have hpre : MeasurableSet
      ((fun ω : (ℕ → Fin n) × (ℕ → Fin n) => (gapState ω.1 ω.2 s, ω.2 s)) ⁻¹' {(d, i)}) :=
    hm (MeasurableSet.singleton (d, i))
  rw [Measure.map_apply hm (MeasurableSet.singleton (d, i)),
    multiQueueMeasure_eq_prod, Measure.prod_apply_symm hpre]
  have hinner : ∀ ch : ℕ → Fin n,
      initAssignMeasure n ((fun c => (c, ch)) ⁻¹'
          ((fun ω : (ℕ → Fin n) × (ℕ → Fin n) => (gapState ω.1 ω.2 s, ω.2 s)) ⁻¹' {(d, i)})) =
        initAssignMeasure n {c | gapState c ch s = d} * (if ch s = i then 1 else 0) := by
    intro ch
    by_cases hch : ch s = i
    · simp only [hch, ↓reduceIte, mul_one]
      congr 1; ext c
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, hch, and_true,
        Set.mem_ofPred_eq]
    · simp only [hch, ↓reduceIte, mul_zero]
      have hemp : ((fun c => (c, ch)) ⁻¹'
          ((fun ω : (ℕ → Fin n) × (ℕ → Fin n) => (gapState ω.1 ω.2 s, ω.2 s)) ⁻¹' {(d, i)})) =
          ∅ := by
        ext c
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, hch, and_false,
          Set.mem_empty_iff_false]
      rw [hemp, measure_empty]
  rw [lintegral_congr hinner,
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton i)]
  rw [lintegral_choiceSeq_prefix_mul σ s
    (fun ch => initAssignMeasure n {c | gapState c ch s = d})
    (fun ch₁ ch₂ h => by
      congr 1; ext c; simp only [Set.mem_ofPred_eq]; rw [gapState_congr_ch c ch₁ ch₂ s h])
    (fun j => if j = i then 1 else 0)]
  congr 1
  · rw [Measure.map_apply (measurable_gapState s) (MeasurableSet.singleton d),
      Measure.prod_apply_symm ((measurable_gapState s) (MeasurableSet.singleton d))]
    rfl
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact (h (Finset.mem_univ _)).elim

end Papers.arxiv_2410_08714
