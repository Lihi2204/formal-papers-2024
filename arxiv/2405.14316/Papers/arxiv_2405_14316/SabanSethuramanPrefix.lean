module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Sebastian
   Homrighausen, "Estimating the Expected Social Welfare and Cost of Random Serial
   Dictatorship", arXiv:2405.14316, https://arxiv.org/abs/2405.14316. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14316.SabanSethuramanCore
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Saban–Sethuraman (2015) Prefix Expansion, Blocks, and Item-Membership Lemmas

This module proves the first half of the Saban–Sethuraman (2015) combinatorial reduction for
Section 3 of Caragiannis and Homrighausen (arXiv:2405.14316, `main.tex:222-227`):

1. **Cross-size prefix invariance & factorial-polynomial expansion**
   (`ss_prefix_invariance`, `rsdLotteryEntry_isRsdProfileTable_eq`):
   `rsdLotteryEntry (isRsdProfileTable m E d k M, 0, 0) =
      ∑ s < A_cnt, ssPrefixCoeff m E d k s * (A_cnt - 1 - s + M₀ + M)!`.
2. **Item-membership characterizations** (`mem_ssActivePrefix_itemQ_iff`,
   `mem_ssActivePrefix_itemRealTop_iff`, `mem_ssActivePrefix_itemRealHalf_iff`,
   `mem_ssActivePrefix_itemPadTop_iff`, `mem_ssActivePrefix_itemPadHalf_iff`).
3. **Vertex blocks and single-block counting** (`vertexPairs`, `vertexBlock`, `blockElem`,
   `vertexBlock_disjoint_of_isIndepSet`, `IsValidBlockOrder`, `card_isValidBlockOrder_mul`).
-/

public section

namespace Papers.arxiv_2405_14316

open Cslib.Complexity Cslib.GameTheory.RandomAssignment Finset

/-! ### Part 1: Active Prefixes, Cross-Size Invariance, and Factorial Expansion -/

/-- An injective prefix of length `s` of active agents other than `a* = 0`. -/
abbrev ActivePrefix (A_cnt s : ℕ) :=
  {τ : Fin s → Fin A_cnt // Function.Injective τ ∧ ∀ t : Fin s, (τ t).val ≠ 0}

/-- Predicate that a permutation `σ` has prefix `(τ(0), …, τ(s-1), 0)`. -/
@[expose] def HasPrefix {A_cnt s N : ℕ} (τ : ActivePrefix A_cnt s)
    (σ : Equiv.Perm (Fin N)) : Prop :=
  (∀ t : Fin s, ∃ ht : t.val < N, (σ ⟨t.val, ht⟩).val = (τ.1 t).val) ∧
    ∃ hs : s < N, (σ ⟨s, hs⟩).val = 0

/-- A prefix `τ` of length `s` is good if there exists `M` and a permutation `σ` extending `(τ, 0)`
such that `a* = 0` receives `o* = 0` in `isRsdProfileTable m E d k M`. -/
@[expose] def IsGoodPrefix (m : ℕ) (E : List (ℕ × ℕ)) (d k s : ℕ)
    (τ : ActivePrefix (ssActiveCount m E d) s) : Prop :=
  ∃ (M : ℕ) (σ : Equiv.Perm (Fin (isRsdProfileTable m E d k M).length)),
    HasPrefix τ σ ∧
      (serialDictatorship (profileOfTable (isRsdProfileTable m E d k M)) σ
        ⟨0, by rw [isRsdProfileTable_length]; simp [ssTotalSize_eq, ssActiveCount_eq]⟩).val = 0

/-- Number of good active-agent prefixes of length `s` (independent of `M`). -/
@[expose] noncomputable def ssPrefixCoeff (m : ℕ) (E : List (ℕ × ℕ)) (d k s : ℕ) : ℕ :=
  (@Finset.filter (ActivePrefix (ssActiveCount m E d) s) (IsGoodPrefix m E d k s)
    (Classical.decPred _) Finset.univ).card

lemma ssPrefixCoeff_eq_card_filter (m : ℕ) (E : List (ℕ × ℕ)) (d k s : ℕ)
    [DecidablePred (IsGoodPrefix m E d k s)] :
    ssPrefixCoeff m E d k s =
      (Finset.univ.filter fun τ : ActivePrefix (ssActiveCount m E d) s ↦
        IsGoodPrefix m E d k s τ).card := by
  unfold ssPrefixCoeff
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- Every agent's rank of an item in `ssActivePrefix` is identical across all `M`. -/
lemma ssRank_eq_idxOf_of_mem {m : ℕ} {E : List (ℕ × ℕ)} {d k M : ℕ}
    (a x : Fin (isRsdProfileTable m E d k M).length)
    (hx : x.val ∈ ssActivePrefix m E d k a.val) :
    ((profileOfTable (isRsdProfileTable m E d k M) a).symm x).val =
      (ssActivePrefix m E d k a.val).idxOf x.val := by
  have hP := isRsdProfileTable_valid m E d k M
  rw [profileOfTable_symm_apply_val hP]
  have hrow : (isRsdProfileTable m E d k M)[a.val] =
      completeRow (ssTotalSize m E d k M) (ssActivePrefix m E d k a.val) :=
    isRsdProfileTable_getElem m E d k M a.val a.isLt
  rw [hrow, completeRow_idxOf_of_mem hx]

/-- Rank-below-`o*` characterization directly on `Fin (isRsdProfileTable m E d k M).length`. -/
lemma ssRank_lt_zero_iff {m : ℕ} {E : List (ℕ × ℕ)} {d k M : ℕ}
    (a x : Fin (isRsdProfileTable m E d k M).length) :
    let oStar : Fin (isRsdProfileTable m E d k M).length :=
      ⟨0, by rw [isRsdProfileTable_length]; simp [ssTotalSize_eq, ssActiveCount_eq]⟩
    ((profileOfTable (isRsdProfileTable m E d k M) a).symm x).val <
        ((profileOfTable (isRsdProfileTable m E d k M) a).symm oStar).val ↔
      x.val ∈ ssActivePrefix m E d k a.val ∧ x.val ≠ 0 := by
  intro oStar
  have hlen := isRsdProfileTable_length m E d k M
  have h := ssActivePrefix_rank_lt_zero_iff m E d k M ⟨a.val, hlen ▸ a.isLt⟩
    ⟨x.val, hlen ▸ x.isLt⟩
  simpa [Fin.eta] using h

/-- Cross-size prefix invariance: if `σ₁` (for `M₁`) and `σ₂` (for `M₂`) share the same prefix
`(τ, 0)` and `a*` receives `o*` under `σ₁`, then EVERY agent at slot `u ≤ s` receives the EXACT
same item index under `σ₂` as under `σ₁`. -/
lemma ss_prefix_invariance {m : ℕ} {E : List (ℕ × ℕ)} {d k s M₁ M₂ : ℕ}
    {τ : ActivePrefix (ssActiveCount m E d) s}
    {σ₁ : Equiv.Perm (Fin (isRsdProfileTable m E d k M₁).length)}
    {σ₂ : Equiv.Perm (Fin (isRsdProfileTable m E d k M₂).length)}
    (h1 : HasPrefix τ σ₁) (h2 : HasPrefix τ σ₂)
    (hwin1 : (serialDictatorship (profileOfTable (isRsdProfileTable m E d k M₁)) σ₁
      ⟨0, by rw [isRsdProfileTable_length]; simp [ssTotalSize_eq, ssActiveCount_eq]⟩).val = 0) :
    ∀ (u : ℕ) (hu : u ≤ s),
      (serialDictatorship (profileOfTable (isRsdProfileTable m E d k M₂)) σ₂
        (σ₂ ⟨u, lt_of_le_of_lt hu h2.2.1⟩)).val =
      (serialDictatorship (profileOfTable (isRsdProfileTable m E d k M₁)) σ₁
        (σ₁ ⟨u, lt_of_le_of_lt hu h1.2.1⟩)).val := by
  let P₁ := isRsdProfileTable m E d k M₁
  let P₂ := isRsdProfileTable m E d k M₂
  let p₁ := profileOfTable P₁
  let p₂ := profileOfTable P₂
  have hlen₁ : P₁.length = ssTotalSize m E d k M₁ := isRsdProfileTable_length m E d k M₁
  have hlen₂ : P₂.length = ssTotalSize m E d k M₂ := isRsdProfileTable_length m E d k M₂
  let aStar₁ : Fin P₁.length :=
    ⟨0, by rw [hlen₁]; simp [ssTotalSize_eq, ssActiveCount_eq]⟩
  let aStar₂ : Fin P₂.length :=
    ⟨0, by rw [hlen₂]; simp [ssTotalSize_eq, ssActiveCount_eq]⟩
  have hpos1 : σ₁.symm aStar₁ = ⟨s, h1.2.1⟩ :=
    σ₁.symm_apply_eq.mpr (Fin.ext h1.2.2.symm)
  have hslot_eq : ∀ (u : ℕ) (hu : u ≤ s),
      (σ₁ ⟨u, lt_of_le_of_lt hu h1.2.1⟩).val = (σ₂ ⟨u, lt_of_le_of_lt hu h2.2.1⟩).val := by
    intro u hu
    rcases lt_or_eq_of_le hu with hlt | rfl
    · exact (h1.1 ⟨u, hlt⟩).2.trans (h2.1 ⟨u, hlt⟩).2.symm
    · exact h1.2.2.trans h2.2.2.symm
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro hu
    have hu1 : u < P₁.length := lt_of_le_of_lt hu h1.2.1
    have hu2 : u < P₂.length := lt_of_le_of_lt hu h2.2.1
    let i₁ := σ₁ ⟨u, hu1⟩
    let i₂ := σ₂ ⟨u, hu2⟩
    have hi_eq : i₁.val = i₂.val := hslot_eq u hu
    let x₁ := serialDictatorship p₁ σ₁ i₁
    let x₂ := serialDictatorship p₂ σ₂ i₂
    have hx1_mem : x₁.val ∈ ssActivePrefix m E d k i₁.val := by
      rcases lt_or_eq_of_le hu with hlt | rfl
      · have hrank_le : ((p₁ i₁).symm x₁).val ≤ ((p₁ i₁).symm aStar₁).val := by
          have hsd_a : serialDictatorship p₁ σ₁ aStar₁ = aStar₁ := Fin.ext hwin1
          have hpos_lt : (σ₁.symm i₁).val < (σ₁.symm aStar₁).val := by
            simp [i₁, hpos1, hlt]
          have hle := serialDictatorship_rank_le_of_lt p₁ σ₁ hpos_lt
          rw [hsd_a] at hle
          exact hle
        have hne : x₁ ≠ aStar₁ := by
          intro hEq
          have hsd_a : serialDictatorship p₁ σ₁ aStar₁ = aStar₁ := Fin.ext hwin1
          have hinj := (serialDictatorship p₁ σ₁).injective (hEq.trans hsd_a.symm)
          have := congrArg (fun a ↦ (σ₁.symm a).val) hinj
          simp [i₁, hpos1] at this
          omega
        have hlt_rk : ((p₁ i₁).symm x₁).val < ((p₁ i₁).symm aStar₁).val :=
          lt_of_le_of_ne hrank_le fun hEq ↦ hne ((p₁ i₁).symm.injective (Fin.ext hEq))
        exact ((ssRank_lt_zero_iff i₁ x₁).mp hlt_rk).1
      · have hi1_eq : i₁ = aStar₁ := Fin.ext h1.2.2
        have hx1_eq : x₁.val = 0 := by simpa [x₁, hi1_eq] using hwin1
        rw [hx1_eq]
        exact zero_mem_ssActivePrefix m E d k i₁.val
    have hx1_lt2 : x₁.val < P₂.length := by
      have hcore := (ssActivePrefix_nodup_and_bounds (m := m) (E := E) (d := d) (k := k)
        (a := i₁.val)).2 x₁.val hx1_mem
      have hle := ssCoreItemCount_le_ssTotalSize m E d k M₂
      omega
    let x₁' : Fin P₂.length := ⟨x₁.val, hx1_lt2⟩
    have hx1_mem2 : x₁'.val ∈ ssActivePrefix m E d k i₂.val := hi_eq ▸ hx1_mem
    have hrank1_eq : ((p₁ i₁).symm x₁).val = (ssActivePrefix m E d k i₁.val).idxOf x₁.val :=
      ssRank_eq_idxOf_of_mem i₁ x₁ hx1_mem
    have hrank2_x1 : ((p₂ i₂).symm x₁').val = (ssActivePrefix m E d k i₁.val).idxOf x₁.val := by
      rw [ssRank_eq_idxOf_of_mem i₂ x₁' hx1_mem2, hi_eq]
    by_contra hne_val
    have hne2 : x₂ ≠ x₁' := fun h ↦ hne_val (congrArg Fin.val h)
    rcases lt_or_gt_of_ne (fun h ↦ hne2 ((p₂ i₂).symm.injective (Fin.ext h))) with hlt2 | hgt2
    · have hx2_mem2 : x₂.val ∈ ssActivePrefix m E d k i₂.val := by
        by_contra hnot
        have hP2 := isRsdProfileTable_valid m E d k M₂
        rw [profileOfTable_symm_apply_val hP2, profileOfTable_symm_apply_val hP2] at hlt2
        have hrow2 : P₂[i₂.val] =
            completeRow (ssTotalSize m E d k M₂) (ssActivePrefix m E d k i₂.val) :=
          isRsdProfileTable_getElem m E d k M₂ i₂.val i₂.isLt
        rw [hrow2] at hlt2
        have hgt := completeRow_idxOf_lt_of_mem_not_mem (N := ssTotalSize m E d k M₂) hx1_mem2 hnot
        omega
      have hx2_mem1 : x₂.val ∈ ssActivePrefix m E d k i₁.val := hi_eq.symm ▸ hx2_mem2
      have hx2_lt1 : x₂.val < P₁.length := by
        have hcore := (ssActivePrefix_nodup_and_bounds (m := m) (E := E) (d := d) (k := k)
          (a := i₁.val)).2 x₂.val hx2_mem1
        have hle := ssCoreItemCount_le_ssTotalSize m E d k M₁
        omega
      let x₂' : Fin P₁.length := ⟨x₂.val, hx2_lt1⟩
      have hlt1 : (p₁ i₁).symm x₂' < (p₁ i₁).symm x₁ := by
        change ((p₁ i₁).symm x₂').val < ((p₁ i₁).symm x₁).val
        rw [ssRank_eq_idxOf_of_mem i₁ x₂' hx2_mem1, hrank1_eq]
        rw [ssRank_eq_idxOf_of_mem i₂ x₂ hx2_mem2, hrank2_x1, ← hi_eq] at hlt2
        exact hlt2
      obtain ⟨j₁, hj₁_lt, hj₁_eq⟩ := serialDictatorship_taken_before p₁ σ₁ hlt1
      have hv_lt : (σ₁.symm j₁).val < u := by simpa [i₁] using hj₁_lt
      let v := (σ₁.symm j₁).val
      have hv_le : v ≤ s := by omega
      have hih := ih v hv_lt hv_le
      have hj1_apply : σ₁ ⟨v, lt_of_le_of_lt hv_le h1.2.1⟩ = j₁ := by simp [v]
      rw [hj1_apply, hj₁_eq] at hih
      have hsd_eq : serialDictatorship p₂ σ₂ (σ₂ ⟨v, lt_of_le_of_lt hv_le h2.2.1⟩) = x₂ :=
        Fin.ext hih
      have hinj := (serialDictatorship p₂ σ₂).injective hsd_eq
      have hpos_eq := congrArg (fun a ↦ (σ₂.symm a).val) hinj
      simp [i₂] at hpos_eq
      omega
    · obtain ⟨j₂, hj₂_lt, hj₂_eq⟩ := serialDictatorship_taken_before p₂ σ₂ hgt2
      have hv_lt : (σ₂.symm j₂).val < u := by simpa [i₂] using hj₂_lt
      let v := (σ₂.symm j₂).val
      have hv_le : v ≤ s := by omega
      have hih := ih v hv_lt hv_le
      have hj2_apply : σ₂ ⟨v, lt_of_le_of_lt hv_le h2.2.1⟩ = j₂ := by simp [v]
      rw [hj2_apply, hj₂_eq] at hih
      have hsd_eq : serialDictatorship p₁ σ₁ (σ₁ ⟨v, lt_of_le_of_lt hv_le h1.2.1⟩) = x₁ :=
        Fin.ext hih.symm
      have hinj := (serialDictatorship p₁ σ₁).injective hsd_eq
      have hpos_eq := congrArg (fun a ↦ (σ₁.symm a).val) hinj
      simp [i₁] at hpos_eq
      omega

/-- Every permutation extending a good prefix `τ` assigns `o* = 0` to `a* = 0`. -/
lemma isGoodPrefix_iff_forall {m : ℕ} {E : List (ℕ × ℕ)} {d k s M : ℕ}
    (τ : ActivePrefix (ssActiveCount m E d) s)
    (σ : Equiv.Perm (Fin (isRsdProfileTable m E d k M).length)) (hpre : HasPrefix τ σ) :
    IsGoodPrefix m E d k s τ ↔
      (serialDictatorship (profileOfTable (isRsdProfileTable m E d k M)) σ
        ⟨0, by rw [isRsdProfileTable_length]; simp [ssTotalSize_eq, ssActiveCount_eq]⟩).val =
          0 := by
  constructor
  · rintro ⟨M₁, σ₁, h1, hwin1⟩
    have hinv := ss_prefix_invariance h1 hpre hwin1 s (le_refl s)
    have hσ1 : σ₁ ⟨s, h1.2.1⟩ =
        ⟨0, by rw [isRsdProfileTable_length]; simp [ssTotalSize_eq, ssActiveCount_eq]⟩ :=
      Fin.ext h1.2.2
    have hσ2 : σ ⟨s, hpre.2.1⟩ =
        ⟨0, by rw [isRsdProfileTable_length]; simp [ssTotalSize_eq, ssActiveCount_eq]⟩ :=
      Fin.ext hpre.2.2
    rw [hσ1, hσ2] at hinv
    exact hinv.trans hwin1
  · intro hwin
    exact ⟨M, σ, hpre, hwin⟩

/-- If `a* = 0` receives `o* = 0` under `σ`, then NO dummy agent can appear before `a*`, so
`(σ.symm 0).val < ssActiveCount m E d` and every earlier agent is active and nonzero. -/
lemma ss_no_dummy_before_aStar {m : ℕ} {E : List (ℕ × ℕ)} {d k M : ℕ}
    (σ : Equiv.Perm (Fin (isRsdProfileTable m E d k M).length))
    (hwin : (serialDictatorship (profileOfTable (isRsdProfileTable m E d k M)) σ
      ⟨0, by rw [isRsdProfileTable_length]; simp [ssTotalSize_eq, ssActiveCount_eq]⟩).val = 0) :
    let aStar : Fin (isRsdProfileTable m E d k M).length :=
      ⟨0, by rw [isRsdProfileTable_length]; simp [ssTotalSize_eq, ssActiveCount_eq]⟩
    (∀ t : Fin (isRsdProfileTable m E d k M).length,
        t.val < (σ.symm aStar).val → (σ t).val < ssActiveCount m E d ∧ (σ t).val ≠ 0) ∧
      (σ.symm aStar).val < ssActiveCount m E d := by
  intro aStar
  have hlen := isRsdProfileTable_length m E d k M
  have hact : ∀ t : Fin (isRsdProfileTable m E d k M).length,
      t.val < (σ.symm aStar).val → (σ t).val < ssActiveCount m E d ∧ (σ t).val ≠ 0 := by
    intro t ht
    refine ⟨?_, ?_⟩
    · by_contra hge
      have hge' : ssActiveCount m E d ≤ (σ t).val := by omega
      have htop := ssDummy_top_eq_zero m E d k M ⟨(σ t).val, hlen ▸ (σ t).isLt⟩ hge'
      have hle := serialDictatorship_rank_le_of_lt (profileOfTable (isRsdProfileTable m E d k M)) σ
        (j := σ t) (i := aStar) (by simpa using ht)
      have hsd_a : serialDictatorship (profileOfTable (isRsdProfileTable m E d k M)) σ aStar =
          aStar := Fin.ext hwin
      rw [hsd_a] at hle
      have hrk0 : ((profileOfTable (isRsdProfileTable m E d k M) (σ t)).symm aStar).val = 0 := by
        simpa [Fin.eta] using htop
      have hrk_le : ((profileOfTable (isRsdProfileTable m E d k M) (σ t)).symm
          (serialDictatorship (profileOfTable (isRsdProfileTable m E d k M)) σ (σ t))).val ≤ 0 :=
        hrk0 ▸ hle
      have hrk_eq : ((profileOfTable (isRsdProfileTable m E d k M) (σ t)).symm
          (serialDictatorship (profileOfTable (isRsdProfileTable m E d k M)) σ (σ t))) =
          (profileOfTable (isRsdProfileTable m E d k M) (σ t)).symm aStar :=
        Fin.ext (by omega)
      have hsd_eq := (profileOfTable (isRsdProfileTable m E d k M) (σ t)).symm.injective hrk_eq
      have hinj := (serialDictatorship (profileOfTable (isRsdProfileTable m E d k M)) σ).injective
        (hsd_eq.trans hsd_a.symm)
      have hpos := congrArg (fun x ↦ (σ.symm x).val) hinj
      simp at hpos
      omega
    · intro h0
      have heq : σ t = aStar := Fin.ext h0
      have hpos := congrArg (fun x ↦ (σ.symm x).val) heq
      simp at hpos
      omega
  refine ⟨hact, ?_⟩
  have hinj_card : (σ.symm aStar).val ≤ ssActiveCount m E d - 1 := by
    let S : Finset (Fin (isRsdProfileTable m E d k M).length) :=
      Finset.univ.filter fun t ↦ t.val < (σ.symm aStar).val
    let T : Finset ℕ := (Finset.range (ssActiveCount m E d)).erase 0
    have hS_card : S.card = (σ.symm aStar).val := by
      have hbij : S.card = (Finset.range (σ.symm aStar).val).card := by
        refine Finset.card_bij (fun (t : Fin (isRsdProfileTable m E d k M).length) _ ↦ t.val)
          ?_ ?_ ?_
        · intro t ht; exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
        · intro t₁ _ t₂ _ h; exact Fin.ext h
        · intro b hb
          have hblt : b < (σ.symm aStar).val := Finset.mem_range.mp hb
          exact ⟨⟨b, hblt.trans (σ.symm aStar).isLt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblt⟩, rfl⟩
      simpa using hbij
    have hT_card : T.card = ssActiveCount m E d - 1 := by
      have h0 : 0 ∈ Finset.range (ssActiveCount m E d) := by simp [ssActiveCount_eq]
      rw [Finset.card_erase_of_mem h0, Finset.card_range]
    have hle : S.card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun t ↦ (σ t).val) ?_ ?_
      · intro t ht
        have h := hact t (Finset.mem_filter.mp ht).2
        exact Finset.mem_erase.mpr ⟨h.2, Finset.mem_range.mpr h.1⟩
      · intro t₁ _ t₂ _ h
        exact σ.injective (Fin.ext h)
    omega
  have hpos : 0 < ssActiveCount m E d := by simp [ssActiveCount_eq]
  omega

/-- Number of permutations `σ : Equiv.Perm (Fin N)` having a fixed injective prefix `τ` of length
`s` followed by `0` at slot `s` is exactly `(N - 1 - s)!`. -/
lemma card_perms_with_prefix {A_cnt s N : ℕ} (hA : A_cnt ≤ N) (hs : s < A_cnt)
    (τ : ActivePrefix A_cnt s) [DecidablePred (HasPrefix (N := N) τ)] :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ HasPrefix τ σ).card =
      Nat.factorial (N - 1 - s) := by
  classical
  have hsN : s < N := lt_of_lt_of_le hs hA
  let fixedDom : Finset (Fin N) := Finset.univ.filter fun t ↦ t.val ≤ s
  let fixedCod : Finset (Fin N) :=
    insert ⟨0, by omega⟩ (Finset.univ.image fun t : Fin s ↦ ⟨(τ.1 t).val, (τ.1 t).isLt.trans_le hA⟩)
  have hdom_card : fixedDom.card = s + 1 := by
    have hbij : fixedDom.card = (Finset.range (s + 1)).card := by
      refine Finset.card_bij (fun (t : Fin N) _ ↦ t.val) ?_ ?_ ?_
      · intro t ht; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ht).2)
      · intro t₁ _ t₂ _ h; exact Fin.ext h
      · intro b hb
        have hblt : b < s + 1 := Finset.mem_range.mp hb
        exact ⟨⟨b, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, rfl⟩
    simpa using hbij
  have hcod_card : fixedCod.card = s + 1 := by
    let imgFn : Fin s → Fin N := fun t ↦ ⟨(τ.1 t).val, (τ.1 t).isLt.trans_le hA⟩
    have h0not : (⟨0, by omega⟩ : Fin N) ∉ Finset.univ.image imgFn := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists, imgFn]
      intro t hEq
      exact τ.2.2 t (congrArg Fin.val hEq)
    have himg : (Finset.univ.image imgFn).card = s := by
      rw [Finset.card_image_of_injective Finset.univ (f := imgFn) (fun t₁ t₂ h ↦
        τ.2.1 (Fin.ext (by simpa [imgFn] using congrArg Fin.val h)))]
      simp
    change (insert ⟨0, by omega⟩ (Finset.univ.image imgFn)).card = s + 1
    rw [Finset.card_insert_of_notMem h0not, himg]
  let remDom : Finset (Fin N) := fixedDomᶜ
  let remCod : Finset (Fin N) := fixedCodᶜ
  have hremDom : Fintype.card remDom = N - 1 - s := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hdom_card]
    omega
  have hremCod : Fintype.card remCod = N - 1 - s := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hcod_card]
    omega
  let eDom : Fin (N - 1 - s) ≃ remDom := (Fintype.equivFinOfCardEq hremDom).symm
  let eCod : Fin (N - 1 - s) ≃ remCod := (Fintype.equivFinOfCardEq hremCod).symm
  have hcard_eq : (Finset.univ.filter fun σ : Equiv.Perm (Fin N) ↦ HasPrefix τ σ).card =
      Fintype.card (remDom ≃ remCod) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun σ hσ ↦
        have hpre : HasPrefix τ σ := (Finset.mem_filter.mp hσ).2
        have hmaps : ∀ x : remDom, σ x.1 ∈ remCod := by
          intro x
          rw [Finset.mem_compl]
          intro hmem
          have hx_gt : s < x.1.val := by
            have := Finset.mem_compl.mp x.2
            simp only [fixedDom, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
            exact this
          simp only [fixedCod, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
            true_and] at hmem
          rcases hmem with h0 | ⟨t, ht⟩
          · have hσs : σ ⟨s, hsN⟩ = ⟨0, by omega⟩ := Fin.ext hpre.2.2
            have hinj := σ.injective (h0.trans hσs.symm)
            have hval := congrArg Fin.val hinj; dsimp only at hval; omega
          · have hσt : σ ⟨t.val, lt_trans t.isLt hsN⟩ = ⟨(τ.1 t).val, (τ.1 t).isLt.trans_le hA⟩ :=
              Fin.ext (hpre.1 t).2
            have hinj := σ.injective (ht.symm.trans hσt.symm)
            have hval := congrArg Fin.val hinj; dsimp only at hval; omega
        Equiv.ofBijective (fun x : remDom ↦ ⟨σ x.1, hmaps x⟩)
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨fun x₁ x₂ h ↦ Subtype.ext (σ.injective (congrArg Subtype.val h)),
             hremDom.trans hremCod.symm⟩))
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro σ₁ hσ₁ σ₂ hσ₂ hEq
      have h1 := (Finset.mem_filter.mp hσ₁).2
      have h2 := (Finset.mem_filter.mp hσ₂).2
      ext x
      by_cases hx : x.val ≤ s
      · rcases lt_or_eq_of_le hx with hlt | heq
        · exact (h1.1 ⟨x.val, hlt⟩).2.trans (h2.1 ⟨x.val, hlt⟩).2.symm
        · have hx' : x = ⟨s, hsN⟩ := Fin.ext heq
          rw [hx']; exact h1.2.2.trans h2.2.2.symm
      · have hxrem : x ∈ remDom := by
          simp only [remDom, fixedDom, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
            true_and, not_le]; omega
        exact congrArg (fun e ↦ (e ⟨x, hxrem⟩).1.val) hEq
    · intro e _
      let f : Fin N → Fin N := fun x ↦
        if hlt : x.val < s then ⟨(τ.1 ⟨x.val, hlt⟩).val, (τ.1 ⟨x.val, hlt⟩).isLt.trans_le hA⟩
        else if _ : x.val = s then ⟨0, by omega⟩
        else (e ⟨x, by
          simp only [remDom, fixedDom, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
            true_and, not_le]; omega⟩).1
      have hmem_rem : ∀ x : Fin N, ¬x.val < s → x.val ≠ s → x ∈ remDom := fun x hlt hne ↦ by
        simp only [remDom, fixedDom, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
          true_and, not_le]; omega
      have hfinj : Function.Injective f := by
        intro x₁ x₂ hf
        dsimp only [f] at hf
        by_cases h1 : x₁.val < s
        · by_cases h2 : x₂.val < s
          · simp only [h1, h2, ↓reduceDIte] at hf
            have hval := congrArg Fin.val hf
            dsimp only at hval
            have hτ : τ.1 ⟨x₁.val, h1⟩ = τ.1 ⟨x₂.val, h2⟩ := Fin.ext hval
            have hidx := congrArg Fin.val (τ.2.1 hτ)
            dsimp only at hidx
            exact Fin.ext hidx
          · by_cases h2s : x₂.val = s
            · simp only [h1, h2, ↓reduceDIte] at hf
              simp only [h2s, ↓reduceDIte] at hf
              exact absurd (congrArg Fin.val hf) (τ.2.2 ⟨x₁.val, h1⟩)
            · simp only [h1, h2, ↓reduceDIte] at hf
              simp only [h2s, ↓reduceDIte] at hf
              exfalso
              have hnot := Finset.mem_compl.mp (e ⟨x₂, hmem_rem x₂ h2 h2s⟩).2
              apply hnot; rw [← hf]
              exact Finset.mem_insert_of_mem
                (Finset.mem_image.mpr ⟨⟨x₁.val, h1⟩, Finset.mem_univ _, rfl⟩)
        · by_cases h1s : x₁.val = s
          · by_cases h2 : x₂.val < s
            · simp only [h1, h2, ↓reduceDIte] at hf
              simp only [h1s, ↓reduceDIte] at hf
              exact absurd (congrArg Fin.val hf.symm) (τ.2.2 ⟨x₂.val, h2⟩)
            · by_cases h2s : x₂.val = s
              · exact Fin.ext (h1s.trans h2s.symm)
              · simp only [h1, h2, ↓reduceDIte] at hf
                simp only [h1s, h2s, ↓reduceDIte] at hf
                exfalso
                have hnot := Finset.mem_compl.mp (e ⟨x₂, hmem_rem x₂ h2 h2s⟩).2
                apply hnot; rw [← hf]
                exact Finset.mem_insert_self _ _
          · by_cases h2 : x₂.val < s
            · simp only [h1, h2, ↓reduceDIte] at hf
              simp only [h1s, ↓reduceDIte] at hf
              exfalso
              have hnot := Finset.mem_compl.mp (e ⟨x₁, hmem_rem x₁ h1 h1s⟩).2
              apply hnot; rw [hf]
              exact Finset.mem_insert_of_mem
                (Finset.mem_image.mpr ⟨⟨x₂.val, h2⟩, Finset.mem_univ _, rfl⟩)
            · by_cases h2s : x₂.val = s
              · simp only [h1, h2, ↓reduceDIte] at hf
                simp only [h1s, h2s, ↓reduceDIte] at hf
                exfalso
                have hnot := Finset.mem_compl.mp (e ⟨x₁, hmem_rem x₁ h1 h1s⟩).2
                apply hnot; rw [hf]
                exact Finset.mem_insert_self _ _
              · simp only [h1, h2, ↓reduceDIte] at hf
                simp only [h1s, h2s, ↓reduceDIte] at hf
                exact congrArg Subtype.val (e.injective (Subtype.ext hf))
      let σ : Equiv.Perm (Fin N) :=
        Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
      have hpre : HasPrefix τ σ := by
        refine ⟨fun t ↦ ⟨lt_trans t.isLt hsN, ?_⟩, hsN, ?_⟩
        · change (f ⟨t.val, _⟩).val = (τ.1 t).val; simp [f, t.isLt]
        · change (f ⟨s, hsN⟩).val = 0; simp [f]
      refine ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpre⟩, ?_⟩
      ext x
      have hx_gt : s < x.1.val := by
        have := Finset.mem_compl.mp x.2
        simp only [fixedDom, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at this
        exact this
      have hnotlt : ¬x.1.val < s := by omega
      have hne : x.1.val ≠ s := by omega
      change (f x.1).val = (e x).1.val
      simp [f, hnotlt, hne]
  rw [hcard_eq]
  have hequiv : (remDom ≃ remCod) ≃ Equiv.Perm (Fin (N - 1 - s)) :=
    Equiv.equivCongr eDom.symm eCod.symm
  rw [Fintype.card_congr hequiv, Fintype.card_perm, Fintype.card_fin]

/-- Exact factorial-polynomial expansion of `rsdLotteryEntry (isRsdProfileTable m E d k M, 0, 0)`
as a function of `M : ℕ` (`main.tex:222-227`, Saban–Sethuraman 2015). -/
theorem rsdLotteryEntry_isRsdProfileTable_eq (m : ℕ) (E : List (ℕ × ℕ)) (d k M : ℕ) :
    rsdLotteryEntry (isRsdProfileTable m E d k M, 0, 0) =
      ∑ s ∈ Finset.range (ssActiveCount m E d),
        ssPrefixCoeff m E d k s *
          Nat.factorial (ssActiveCount m E d - 1 - s + ssBaseDummy E k + M) := by
  classical
  let P := isRsdProfileTable m E d k M
  have hP := isRsdProfileTable_valid m E d k M
  have hlen := isRsdProfileTable_length m E d k M
  have hpos : 0 < P.length := by rw [hlen]; simp [ssTotalSize_eq, ssActiveCount_eq]
  let aStar : Fin P.length := ⟨0, hpos⟩
  have hlhs : rsdLotteryEntry (P, 0, 0) =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin P.length) ↦
        (serialDictatorship (profileOfTable P) σ aStar).val = 0).card := by
    have hsum := rsdLotteryEntry_eq_sum_indicator hP aStar aStar
    change rsdLotteryEntry (P, aStar.val, aStar.val) = _
    simp only [Fin.ext_iff, Finset.sum_boole, Nat.cast_id] at hsum
    exact hsum
  rw [hlhs]
  let Win := Finset.univ.filter fun σ : Equiv.Perm (Fin P.length) ↦
    (serialDictatorship (profileOfTable P) σ aStar).val = 0
  have hpart : Win.card =
      ∑ s ∈ Finset.range (ssActiveCount m E d),
        ∑ τ ∈ Finset.univ.filter (fun τ : ActivePrefix (ssActiveCount m E d) s ↦
          IsGoodPrefix m E d k s τ),
          (Finset.univ.filter fun σ : Equiv.Perm (Fin P.length) ↦ HasPrefix τ σ).card := by
    simp_rw [← Finset.card_sigma]
    symm
    refine Finset.card_bij (fun x _ ↦ x.2.2) ?_ ?_ ?_
    · rintro ⟨s, τ, σ⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range] at hx
      have hwin := (isGoodPrefix_iff_forall τ σ hx.2.2).mp hx.2.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwin⟩
    · rintro ⟨s₁, τ₁, σ₁⟩ hx₁ ⟨s₂, τ₂, σ₂⟩ hx₂ hEq
      change σ₁ = σ₂ at hEq
      subst hEq
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range] at hx₁ hx₂
      have hs_eq : s₁ = s₂ := by
        have h1 : σ₁ ⟨s₁, hx₁.2.2.2.1⟩ = aStar := Fin.ext hx₁.2.2.2.2
        have h2 : σ₁ ⟨s₂, hx₂.2.2.2.1⟩ = aStar := Fin.ext hx₂.2.2.2.2
        have hval := congrArg Fin.val (σ₁.injective (h1.trans h2.symm))
        dsimp only at hval
        exact hval
      subst hs_eq
      have hτ_eq : τ₁ = τ₂ := by
        apply Subtype.ext; funext t
        exact Fin.ext ((hx₁.2.2.1 t).2.symm.trans (hx₂.2.2.1 t).2)
      subst hτ_eq; rfl
    · intro σ hσ
      have hwin := (Finset.mem_filter.mp hσ).2
      obtain ⟨hact, hs_lt⟩ := ss_no_dummy_before_aStar σ hwin
      let s := (σ.symm aStar).val
      have hs_lt_P : s < P.length := (σ.symm aStar).isLt
      let τ : ActivePrefix (ssActiveCount m E d) s :=
        ⟨fun t ↦ ⟨(σ ⟨t.val, t.isLt.trans hs_lt_P⟩).val, (hact _ t.isLt).1⟩,
          fun t₁ t₂ h ↦ by
            have hval := congrArg Fin.val h; dsimp only at hval
            have hidx := congrArg Fin.val (σ.injective (Fin.ext hval))
            dsimp only at hidx
            exact Fin.ext hidx,
          fun t ↦ (hact _ t.isLt).2⟩
      have hpre : HasPrefix τ σ := ⟨fun t ↦ ⟨t.isLt.trans hs_lt_P, rfl⟩,
        hs_lt_P, by simp [s, aStar]⟩
      have hgood : IsGoodPrefix m E d k s τ := (isGoodPrefix_iff_forall τ σ hpre).mpr hwin
      refine ⟨⟨s, τ, σ⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      exact ⟨hs_lt, hgood, hpre⟩
  rw [hpart]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs_lt : s < ssActiveCount m E d := Finset.mem_range.mp hs
  have hA_le : ssActiveCount m E d ≤ P.length := by rw [hlen]; simp only [ssTotalSize_eq]; omega
  have hsub_eq : P.length - 1 - s = ssActiveCount m E d - 1 - s + ssBaseDummy E k + M := by
    rw [hlen]; simp only [ssTotalSize_eq]; omega
  calc ∑ τ ∈ Finset.univ.filter (fun τ : ActivePrefix (ssActiveCount m E d) s ↦
          IsGoodPrefix m E d k s τ),
        (Finset.univ.filter fun σ : Equiv.Perm (Fin P.length) ↦ HasPrefix τ σ).card
      = ∑ _τ ∈ Finset.univ.filter (fun τ : ActivePrefix (ssActiveCount m E d) s ↦
          IsGoodPrefix m E d k s τ),
        Nat.factorial (ssActiveCount m E d - 1 - s + ssBaseDummy E k + M) := by
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [← hsub_eq]
          exact card_perms_with_prefix hA_le hs_lt τ
    _ = ssPrefixCoeff m E d k s *
          Nat.factorial (ssActiveCount m E d - 1 - s + ssBaseDummy E k + M) := by
          simp [ssPrefixCoeff_eq_card_filter]

/-! ### Part 2: Vertex Blocks and Single-Block Counting Bijection -/

/-- Ordered pairs `(firstAgent, secondAgent)` of edge agents associated with vertex `v < m`. -/
@[expose] def vertexPairs (m : ℕ) (E : List (ℕ × ℕ)) (d v : ℕ) : List (ℕ × ℕ) :=
  let realP := ((List.range E.length).filter fun e ↦
      (E.getD e (0, 0)).1 == v || (E.getD e (0, 0)).2 == v).map fun e ↦
    if (E.getD e (0, 0)).1 == v then
      (1 + m + 2 * e + 1, 1 + m + 2 * e)
    else
      (1 + m + 2 * e, 1 + m + 2 * e + 1)
  let owners := padOwners m E d
  let padP := ((List.range owners.length).filter fun p ↦ owners.getD p 0 == v).map fun p ↦
    (1 + m + 2 * E.length + 2 * p, 1 + m + 2 * E.length + 2 * p + 1)
  realP ++ padP

lemma vertexPairs_eq (m : ℕ) (E : List (ℕ × ℕ)) (d v : ℕ) :
    vertexPairs m E d v =
      (((List.range E.length).filter fun e ↦
          (E.getD e (0, 0)).1 == v || (E.getD e (0, 0)).2 == v).map fun e ↦
        if (E.getD e (0, 0)).1 == v then
          (1 + m + 2 * e + 1, 1 + m + 2 * e)
        else
          (1 + m + 2 * e, 1 + m + 2 * e + 1)) ++
      (((List.range (padOwners m E d).length).filter fun p ↦
          (padOwners m E d).getD p 0 == v).map fun p ↦
        (1 + m + 2 * E.length + 2 * p, 1 + m + 2 * E.length + 2 * p + 1)) :=
  rfl

lemma vertexPairs_length {m : ℕ} {E : List (ℕ × ℕ)} {d v : ℕ}
    (hG : ValidGraph m E d) (hv : v < m) :
    (vertexPairs m E d v).length = d := by
  have h1 := vertexHalfEdges_length (k := 0) hG hv
  simp only [vertexPairs, vertexHalfEdges_eq, List.length_append, List.length_map] at h1 ⊢
  exact h1

/-- All `2 * d + 1` active agents belonging to vertex `v < m`: the `2 * d` edge agents from
`vertexPairs m E d v` followed by the vertex agent `1 + v`. -/
@[expose] def vertexBlockList (m : ℕ) (E : List (ℕ × ℕ)) (d v : ℕ) : List ℕ :=
  (vertexPairs m E d v).flatMap (fun p ↦ [p.1, p.2]) ++ [1 + v]

lemma vertexBlockList_eq (m : ℕ) (E : List (ℕ × ℕ)) (d v : ℕ) :
    vertexBlockList m E d v = (vertexPairs m E d v).flatMap (fun p ↦ [p.1, p.2]) ++ [1 + v] :=
  rfl

lemma vertexBlockList_length {m : ℕ} {E : List (ℕ × ℕ)} {d v : ℕ}
    (hG : ValidGraph m E d) (hv : v < m) :
    (vertexBlockList m E d v).length = 2 * d + 1 := by
  unfold vertexBlockList
  rw [List.length_append, List.length_flatMap, List.length_singleton]
  have hmap : ((vertexPairs m E d v).map fun p ↦ ([p.1, p.2] : List ℕ).length).sum =
      2 * (vertexPairs m E d v).length := by
    induction (vertexPairs m E d v) with
    | nil => simp
    | cons a l ih => simp; omega
  rw [hmap, vertexPairs_length hG hv]

lemma vertexBlockList_bounds {m : ℕ} {E : List (ℕ × ℕ)} {d v : ℕ} (hv : v < m) :
    ∀ x ∈ vertexBlockList m E d v, 0 < x ∧ x < ssActiveCount m E d := by
  intro x hx
  simp only [vertexBlockList, vertexPairs, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_filter, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
    ssActiveCount_eq] at hx ⊢
  rcases hx with ⟨p, (⟨e, ⟨he, _⟩, rfl⟩ | ⟨q, ⟨hq, _⟩, rfl⟩), hxp⟩ | rfl
  · split_ifs at hxp <;> rcases hxp with rfl | rfl <;> omega
  · rcases hxp with rfl | rfl <;> omega
  · omega

lemma vertexBlockList_nodup {m : ℕ} {E : List (ℕ × ℕ)} {d v : ℕ} (hv : v < m) :
    (vertexBlockList m E d v).Nodup := by
  have hflat : ((vertexPairs m E d v).flatMap (fun p ↦ [p.1, p.2])).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun p hp ↦ ?_, ?_⟩
    · simp only [vertexPairs, List.mem_append, List.mem_map, List.mem_filter,
        List.mem_range] at hp
      rcases hp with ⟨e, _, rfl⟩ | ⟨q, _, rfl⟩
      · split_ifs <;> simp
      · simp
    · have hreal_nd : (((List.range E.length).filter fun e ↦
          (E.getD e (0, 0)).1 == v || (E.getD e (0, 0)).2 == v).map fun e ↦
        if (E.getD e (0, 0)).1 == v then
          (1 + m + 2 * e + 1, 1 + m + 2 * e)
        else (1 + m + 2 * e, 1 + m + 2 * e + 1)).Pairwise
          (fun p₁ p₂ ↦ List.Disjoint [p₁.1, p₁.2] [p₂.1, p₂.2]) := by
        rw [List.pairwise_map]
        refine (List.pairwise_lt_range.filter _).imp ?_
        intro e₁ e₂ hlt x hx₁ hx₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
        split_ifs at hx₁ hx₂ <;> rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> omega
      have hpad_nd : (((List.range (padOwners m E d).length).filter fun p ↦
          (padOwners m E d).getD p 0 == v).map fun p ↦
        (1 + m + 2 * E.length + 2 * p, 1 + m + 2 * E.length + 2 * p + 1)).Pairwise
          (fun p₁ p₂ ↦ List.Disjoint [p₁.1, p₁.2] [p₂.1, p₂.2]) := by
        rw [List.pairwise_map]
        refine (List.pairwise_lt_range.filter _).imp ?_
        intro p₁ p₂ hlt x hx₁ hx₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> omega
      unfold vertexPairs
      refine List.pairwise_append.mpr ⟨hreal_nd, hpad_nd, fun p₁ hp₁ p₂ hp₂ x hx₁ hx₂ ↦ ?_⟩
      simp only [List.mem_map, List.mem_filter, List.mem_range] at hp₁ hp₂
      rcases hp₁ with ⟨e, ⟨he, _⟩, rfl⟩
      rcases hp₂ with ⟨q, ⟨hq, _⟩, rfl⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
      split_ifs at hx₁ <;> rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> omega
  refine List.nodup_append.mpr ⟨hflat, List.nodup_singleton _, fun x hx y hy hEq ↦ ?_⟩
  subst hEq
  rw [List.mem_singleton.mp hy] at hx
  simp only [vertexPairs, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_filter,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with ⟨p, (⟨e, _, rfl⟩ | ⟨q, _, rfl⟩), hp⟩
  · split_ifs at hp <;> rcases hp with h | h <;> omega
  · rcases hp with h | h <;> omega

/-- The `Finset` of `2 * d + 1` active agents in `Fin (ssActiveCount m E d)` for vertex `v`. -/
@[expose] def vertexBlock (m : ℕ) (E : List (ℕ × ℕ)) (d : ℕ) (v : Fin m) :
    Finset (Fin (ssActiveCount m E d)) :=
  Finset.univ.filter fun a ↦ a.val ∈ vertexBlockList m E d v.val

lemma mem_vertexBlock_iff {m : ℕ} {E : List (ℕ × ℕ)} {d : ℕ} {v : Fin m}
    {a : Fin (ssActiveCount m E d)} :
    a ∈ vertexBlock m E d v ↔ a.val ∈ vertexBlockList m E d v.val := by
  simp [vertexBlock]

/-- Bijection `Fin (2 * d + 1) ≃ vertexBlock m E d v` sending `2*r ↦ first(v, r)`,
`2*r + 1 ↦ second(v, r)`, and `2*d ↦ u_v`. -/
noncomputable def blockElem {m : ℕ} {E : List (ℕ × ℕ)} {d : ℕ} (hG : ValidGraph m E d) (v : Fin m) :
    Fin (2 * d + 1) ≃ vertexBlock m E d v :=
  let L := vertexBlockList m E d v.val
  have hlen : L.length = 2 * d + 1 := vertexBlockList_length hG v.isLt
  have hnd : L.Nodup := vertexBlockList_nodup v.isLt
  have hbnd := vertexBlockList_bounds (m := m) (E := E) (d := d) v.isLt
  let f : Fin (2 * d + 1) → vertexBlock m E d v := fun j ↦
    let x := L[j.val]'(by omega)
    have hmem : x ∈ L := List.getElem_mem _
    ⟨⟨x, (hbnd x hmem).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩⟩
  Equiv.ofBijective f
    ⟨fun j₁ j₂ hEq ↦ by
      have hval : L[j₁.val]'(by omega) = L[j₂.val]'(by omega) :=
        congrArg (fun a ↦ a.1.val) hEq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hval),
     fun a ↦ by
      have hmem : a.1.val ∈ L := (Finset.mem_filter.mp a.2).2
      have hidx : L.idxOf a.1.val < 2 * d + 1 := by
        have := List.idxOf_lt_length_of_mem hmem; omega
      refine ⟨⟨L.idxOf a.1.val, hidx⟩, Subtype.ext (Fin.ext ?_)⟩
      exact List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)⟩

lemma vertexBlock_card {m : ℕ} {E : List (ℕ × ℕ)} {d : ℕ}
    (hG : ValidGraph m E d) (v : Fin m) :
    (vertexBlock m E d v).card = 2 * d + 1 := by
  have := Fintype.card_congr (blockElem hG v)
  simpa using this.symm

/-- First element of the `r`-th ordered pair of edge agents for vertex `v`. -/
@[expose] noncomputable def pairFirst {m : ℕ} {E : List (ℕ × ℕ)} {d : ℕ} (hG : ValidGraph m E d)
    (v : Fin m) (r : Fin d) : Fin (ssActiveCount m E d) :=
  (blockElem hG v ⟨2 * r.val, by have := r.isLt; omega⟩).1

/-- Second element of the `r`-th ordered pair of edge agents for vertex `v`. -/
@[expose] noncomputable def pairSecond {m : ℕ} {E : List (ℕ × ℕ)} {d : ℕ} (hG : ValidGraph m E d)
    (v : Fin m) (r : Fin d) : Fin (ssActiveCount m E d) :=
  (blockElem hG v ⟨2 * r.val + 1, by have := r.isLt; omega⟩).1

lemma pairFirst_mem {m : ℕ} {E : List (ℕ × ℕ)} {d : ℕ} (hG : ValidGraph m E d)
    (v : Fin m) (r : Fin d) : pairFirst hG v r ∈ vertexBlock m E d v :=
  (blockElem hG v ⟨2 * r.val, by have := r.isLt; omega⟩).2

lemma pairSecond_mem {m : ℕ} {E : List (ℕ × ℕ)} {d : ℕ} (hG : ValidGraph m E d)
    (v : Fin m) (r : Fin d) : pairSecond hG v r ∈ vertexBlock m E d v :=
  (blockElem hG v ⟨2 * r.val + 1, by have := r.isLt; omega⟩).2

lemma blockElem_last_val {m : ℕ} {E : List (ℕ × ℕ)} {d : ℕ}
    (hG : ValidGraph m E d) (v : Fin m) :
    ((blockElem hG v ⟨2 * d, by omega⟩).1).val = 1 + v.val := by
  change (vertexBlockList m E d v.val)[2 * d]'(by rw [vertexBlockList_length hG v.isLt]; omega) =
    1 + v.val
  unfold vertexBlockList
  have hflat_len : ((vertexPairs m E d v.val).flatMap (fun p ↦ [p.1, p.2])).length = 2 * d := by
    have h := vertexBlockList_length hG v.isLt
    simp only [vertexBlockList, List.length_append, List.length_singleton] at h
    omega
  rw [List.getElem_append_right (by omega)]
  simp [hflat_len]

lemma blockElem_pair_vals {m : ℕ} {E : List (ℕ × ℕ)} {d : ℕ}
    (hG : ValidGraph m E d) (v : Fin m) (r : Fin d) :
    (pairFirst hG v r).val = ((vertexPairs m E d v.val)[r.val]'(by
        rw [vertexPairs_length hG v.isLt]; exact r.isLt)).1 ∧
    (pairSecond hG v r).val = ((vertexPairs m E d v.val)[r.val]'(by
        rw [vertexPairs_length hG v.isLt]; exact r.isLt)).2 := by
  have hget : ∀ (l : List (ℕ × ℕ)) (i : ℕ) (hi : i < l.length),
      (l.flatMap (fun p ↦ [p.1, p.2]))[2 * i]'(by
        have hlen : (l.flatMap (fun p ↦ [p.1, p.2])).length = 2 * l.length := by
          induction l with | nil => simp | cons a t ih => simp; omega
        omega) = (l[i]'hi).1 ∧
      (l.flatMap (fun p ↦ [p.1, p.2]))[2 * i + 1]'(by
        have hlen : (l.flatMap (fun p ↦ [p.1, p.2])).length = 2 * l.length := by
          induction l with | nil => simp | cons a t ih => simp; omega
        omega) = (l[i]'hi).2 := by
    intro l
    induction l with
    | nil => intro i hi; simp at hi
    | cons a t ih =>
      intro i hi
      cases i with
      | zero => simp
      | succ i =>
        have hi' : i < t.length := by simpa using hi
        have hrec := ih i hi'
        simpa [show 2 * (i + 1) = 2 * i + 2 by omega,
          show 2 * (i + 1) + 1 = 2 * i + 1 + 2 by omega] using hrec
  have hr' : r.val < (vertexPairs m E d v.val).length := by
    rw [vertexPairs_length hG v.isLt]; exact r.isLt
  have hflat_len : ((vertexPairs m E d v.val).flatMap (fun p ↦ [p.1, p.2])).length = 2 * d := by
    have h := vertexBlockList_length hG v.isLt
    simp only [vertexBlockList, List.length_append, List.length_singleton] at h
    omega
  constructor
  · change (vertexBlockList m E d v.val)[2 * r.val]'(by
      rw [vertexBlockList_length hG v.isLt]; omega) = _
    unfold vertexBlockList
    rw [List.getElem_append_left (by omega)]
    exact (hget _ r.val hr').1
  · change (vertexBlockList m E d v.val)[2 * r.val + 1]'(by
      rw [vertexBlockList_length hG v.isLt]; omega) = _
    unfold vertexBlockList
    rw [List.getElem_append_left (by omega)]
    exact (hget _ r.val hr').2

/-- For an independent set `U`, the vertex blocks `{vertexBlock m E d v | v ∈ U}` are pairwise
disjoint. -/
lemma vertexBlock_disjoint_of_isIndepSet {m : ℕ} {E : List (ℕ × ℕ)} {d : ℕ}
    (hG : ValidGraph m E d) {U : Finset (Fin m)} (hU : IsIndepSet m E U)
    {v₁ v₂ : Fin m} (hv₁ : v₁ ∈ U) (hv₂ : v₂ ∈ U) (hne : v₁ ≠ v₂) :
    Disjoint (vertexBlock m E d v₁) (vertexBlock m E d v₂) := by
  rw [Finset.disjoint_left]
  intro a ha₁ ha₂
  have hm₁ := (Finset.mem_filter.mp ha₁).2
  have hm₂ := (Finset.mem_filter.mp ha₂).2
  simp only [vertexBlockList, vertexPairs, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_filter, List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
    Bool.or_eq_true, beq_iff_eq] at hm₁ hm₂
  rcases hm₁ with ⟨p₁, (⟨e₁, ⟨he₁, hinc₁⟩, rfl⟩ | ⟨q₁, ⟨hq₁, hown₁⟩, rfl⟩), hp₁⟩ | h1
  · rcases hm₂ with ⟨p₂, (⟨e₂, ⟨he₂, hinc₂⟩, rfl⟩ | ⟨q₂, ⟨hq₂, hown₂⟩, rfl⟩), hp₂⟩ | h2
    · have he_eq : e₁ = e₂ := by
        split_ifs at hp₁ hp₂ <;> rcases hp₁ with h1 | h1 <;> rcases hp₂ with h2 | h2 <;> omega
      subst he_eq
      have hmemE : E[e₁]'he₁ ∈ E := List.getElem_mem he₁
      have hgetE : E.getD e₁ (0, 0) = E[e₁]'he₁ := by simp [List.getD_eq_getElem?_getD, he₁]
      rw [hgetE] at hinc₁ hinc₂
      have hbnd := hG.bounds (E[e₁]'he₁) hmemE
      rcases hinc₁ with h11 | h12 <;> rcases hinc₂ with h21 | h22
      · exact hne (Fin.ext (h11.symm.trans h21))
      · refine hU (E[e₁]'he₁) hmemE ⟨by omega, hbnd.2, ?_, ?_⟩
        · convert hv₁ using 1; exact Fin.ext h11
        · convert hv₂ using 1; exact Fin.ext h22
      · refine hU (E[e₁]'he₁) hmemE ⟨by omega, hbnd.2, ?_, ?_⟩
        · convert hv₂ using 1; exact Fin.ext h21
        · convert hv₁ using 1; exact Fin.ext h12
      · exact hne (Fin.ext (h12.symm.trans h22))
    · split_ifs at hp₁ <;> rcases hp₁ with h1 | h1 <;> rcases hp₂ with h2 | h2 <;> omega
    · split_ifs at hp₁ <;> rcases hp₁ with h1 | h1 <;> omega
  · rcases hm₂ with ⟨p₂, (⟨e₂, ⟨he₂, _⟩, rfl⟩ | ⟨q₂, ⟨hq₂, hown₂⟩, rfl⟩), hp₂⟩ | h2
    · split_ifs at hp₂ <;> rcases hp₁ with h1 | h1 <;> rcases hp₂ with h2 | h2 <;> omega
    · have hq_eq : q₁ = q₂ := by rcases hp₁ with h1 | h1 <;> rcases hp₂ with h2 | h2 <;> omega
      subst hq_eq
      exact hne (Fin.ext (hown₁.symm.trans hown₂))
    · rcases hp₁ with h1 | h1 <;> omega
  · rcases hm₂ with ⟨p₂, (⟨e₂, ⟨he₂, _⟩, rfl⟩ | ⟨q₂, ⟨hq₂, _⟩, rfl⟩), hp₂⟩ | h2
    · split_ifs at hp₂ <;> rcases hp₂ with h2 | h2 <;> omega
    · rcases hp₂ with h2 | h2 <;> omega
    · exact hne (Fin.ext (by omega))

/-- Valid relative order on a single `(2*d + 1)`-element block: each pair `(2*r, 2*r + 1)` appears
in order, and the vertex element `2*d` appears last. -/
@[expose] def IsValidBlockOrder (d : ℕ) (ρ : Equiv.Perm (Fin (2 * d + 1))) : Prop :=
  (∀ r : Fin d, (ρ.symm ⟨2 * r.val, by omega⟩).val < (ρ.symm ⟨2 * r.val + 1, by omega⟩).val) ∧
    (∀ j : Fin (2 * d), (ρ.symm ⟨j.val, by omega⟩).val < (ρ.symm ⟨2 * d, by omega⟩).val)

private lemma isValidBlockOrder_last_eq {d : ℕ} {ρ : Equiv.Perm (Fin (2 * d + 1))} :
    (∀ j : Fin (2 * d), (ρ.symm ⟨j.val, by omega⟩).val < (ρ.symm ⟨2 * d, by omega⟩).val) ↔
      ρ.symm ⟨2 * d, by omega⟩ = ⟨2 * d, by omega⟩ := by
  constructor
  · intro hall
    by_contra hne
    have hne_val : (ρ ⟨2 * d, by omega⟩).val ≠ 2 * d := by
      intro hEq
      have h1 : ρ ⟨2 * d, by omega⟩ = ⟨2 * d, by omega⟩ := Fin.ext hEq
      have h2 := congrArg ρ.symm h1
      simp at h2
      exact hne h2.symm
    have hj_lt : (ρ ⟨2 * d, by omega⟩).val < 2 * d := by
      have := (ρ ⟨2 * d, by omega⟩).isLt; omega
    have hcontr := hall ⟨(ρ ⟨2 * d, by omega⟩).val, hj_lt⟩
    simp only [Fin.eta, Equiv.symm_apply_apply] at hcontr
    have := (ρ.symm ⟨2 * d, by omega⟩).isLt; omega
  · intro heq j
    rw [heq]
    have hne : (ρ.symm ⟨j.val, by have := j.isLt; omega⟩).val ≠ 2 * d := by
      intro hEq
      have h1 : ρ.symm ⟨j.val, by have := j.isLt; omega⟩ = ρ.symm ⟨2 * d, by omega⟩ := by
        rw [heq]; exact Fin.ext hEq
      have hval := congrArg Fin.val (ρ.symm.injective h1)
      dsimp only at hval
      have := j.isLt; omega
    have := (ρ.symm ⟨j.val, by have := j.isLt; omega⟩).isLt
    change (ρ.symm ⟨j.val, by have := j.isLt; omega⟩).val < 2 * d
    omega

/-- Involution swapping pair `(2*r, 2*r + 1)` whenever `flip r = true`. -/
private def pairSwap (d : ℕ) (flip : Fin d → Bool) : Equiv.Perm (Fin (2 * d)) where
  toFun x :=
    if flip ⟨x.val / 2, by have := x.isLt; omega⟩ then
      if hm : x.val % 2 = 0 then ⟨x.val + 1, by have := x.isLt; omega⟩
      else ⟨x.val - 1, by have := x.isLt; omega⟩
    else x
  invFun x :=
    if flip ⟨x.val / 2, by have := x.isLt; omega⟩ then
      if hm : x.val % 2 = 0 then ⟨x.val + 1, by have := x.isLt; omega⟩
      else ⟨x.val - 1, by have := x.isLt; omega⟩
    else x
  left_inv x := by
    apply Fin.ext
    dsimp only
    by_cases hf : flip ⟨x.val / 2, by omega⟩ = true
    · simp only [hf, ↓reduceIte]
      by_cases hm : x.val % 2 = 0
      · simp only [hm, ↓reduceDIte]
        have hdiv : (x.val + 1) / 2 = x.val / 2 := by omega
        have hmod : (x.val + 1) % 2 ≠ 0 := by omega
        have hf' : flip ⟨(x.val + 1) / 2, by omega⟩ = true := by
          convert hf using 2; exact Fin.ext hdiv
        simp only [hf', hmod, ↓reduceIte, ↓reduceDIte]; omega
      · simp only [hm, ↓reduceDIte]
        have hdiv : (x.val - 1) / 2 = x.val / 2 := by omega
        have hmod : (x.val - 1) % 2 = 0 := by omega
        have hf' : flip ⟨(x.val - 1) / 2, by omega⟩ = true := by
          convert hf using 2; exact Fin.ext hdiv
        simp only [hf', hmod, ↓reduceIte, ↓reduceDIte]; omega
    · simp [hf]
  right_inv x := by
    apply Fin.ext
    dsimp only
    by_cases hf : flip ⟨x.val / 2, by omega⟩ = true
    · simp only [hf, ↓reduceIte]
      by_cases hm : x.val % 2 = 0
      · simp only [hm, ↓reduceDIte]
        have hdiv : (x.val + 1) / 2 = x.val / 2 := by omega
        have hmod : (x.val + 1) % 2 ≠ 0 := by omega
        have hf' : flip ⟨(x.val + 1) / 2, by omega⟩ = true := by
          convert hf using 2; exact Fin.ext hdiv
        simp only [hf', hmod, ↓reduceIte, ↓reduceDIte]; omega
      · simp only [hm, ↓reduceDIte]
        have hdiv : (x.val - 1) / 2 = x.val / 2 := by omega
        have hmod : (x.val - 1) % 2 = 0 := by omega
        have hf' : flip ⟨(x.val - 1) / 2, by omega⟩ = true := by
          convert hf using 2; exact Fin.ext hdiv
        simp only [hf', hmod, ↓reduceIte, ↓reduceDIte]; omega
    · simp [hf]

/-- Exact single-block counting identity:
`#{ρ : Perm (Fin (2*d + 1)) | IsValidBlockOrder d ρ} * ((2*d + 1) * 2^d) = (2*d + 1)!`. -/
lemma card_isValidBlockOrder_mul (d : ℕ) [DecidablePred (IsValidBlockOrder d)] :
    (Finset.univ.filter (IsValidBlockOrder d)).card * ((2 * d + 1) * 2 ^ d) =
      Nat.factorial (2 * d + 1) := by
  classical
  let GoodPairs : Equiv.Perm (Fin (2 * d)) → Prop := fun ρ' ↦
    ∀ r : Fin d, (ρ'.symm ⟨2 * r.val, by omega⟩).val < (ρ'.symm ⟨2 * r.val + 1, by omega⟩).val
  have hstep1 : (Finset.univ.filter (IsValidBlockOrder d)).card =
      (Finset.univ.filter GoodPairs).card := by
    let restrictPerm : (ρ : Equiv.Perm (Fin (2 * d + 1))) →
        ρ ⟨2 * d, by omega⟩ = ⟨2 * d, by omega⟩ → Equiv.Perm (Fin (2 * d)) := fun ρ hlast ↦
      let f : Fin (2 * d) → Fin (2 * d) := fun x ↦
        ⟨(ρ ⟨x.val, by have := x.isLt; omega⟩).val, by
          have hne : (ρ ⟨x.val, by have := x.isLt; omega⟩).val ≠ 2 * d := fun h ↦ by
            have hinj := ρ.injective ((Fin.ext h).trans hlast.symm)
            have hval := congrArg Fin.val hinj
            dsimp only at hval
            have := x.isLt; omega
          have := (ρ ⟨x.val, by have := x.isLt; omega⟩).isLt; omega⟩
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨fun a b h ↦ by
          have hval := congrArg Fin.val h
          dsimp only [f] at hval
          have hρ_eq : ρ ⟨a.val, by have := a.isLt; omega⟩ =
              ρ ⟨b.val, by have := b.isLt; omega⟩ := Fin.ext hval
          have hinj := congrArg Fin.val (ρ.injective hρ_eq)
          dsimp only at hinj
          exact Fin.ext hinj,
         rfl⟩)
    refine Finset.card_bij
      (fun ρ hρ ↦ restrictPerm ρ
        (ρ.symm_apply_eq.mp (isValidBlockOrder_last_eq.mp (Finset.mem_filter.mp hρ).2.2)).symm)
      ?_ ?_ ?_
    · intro ρ hρ
      have hval := (Finset.mem_filter.mp hρ).2
      have hlast_symm : ρ.symm ⟨2 * d, by omega⟩ = ⟨2 * d, by omega⟩ :=
        isValidBlockOrder_last_eq.mp hval.2
      have hlast : ρ ⟨2 * d, by omega⟩ = ⟨2 * d, by omega⟩ :=
        (ρ.symm_apply_eq.mp hlast_symm).symm
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ ?_⟩
      have hsymm : ∀ (y : Fin (2 * d)),
          ((restrictPerm ρ hlast).symm y).val = (ρ.symm ⟨y.val, by omega⟩).val := by
        intro y
        have hlt : (ρ.symm ⟨y.val, by omega⟩).val < 2 * d := by
          have := hval.2 y; rw [hlast_symm] at this; exact this
        have h1 : restrictPerm ρ hlast ⟨(ρ.symm ⟨y.val, by omega⟩).val, hlt⟩ = y := by
          apply Fin.ext
          change (ρ ⟨(ρ.symm ⟨y.val, by omega⟩).val, _⟩).val = y.val
          simp
        exact congrArg Fin.val ((restrictPerm ρ hlast).symm_apply_eq.mpr h1.symm)
      rw [hsymm, hsymm]
      exact hval.1 r
    · intro ρ₁ hρ₁ ρ₂ hρ₂ hEq
      have hlast₁ : ρ₁ ⟨2 * d, by omega⟩ = ⟨2 * d, by omega⟩ :=
        (ρ₁.symm_apply_eq.mp (isValidBlockOrder_last_eq.mp (Finset.mem_filter.mp hρ₁).2.2)).symm
      have hlast₂ : ρ₂ ⟨2 * d, by omega⟩ = ⟨2 * d, by omega⟩ :=
        (ρ₂.symm_apply_eq.mp (isValidBlockOrder_last_eq.mp (Finset.mem_filter.mp hρ₂).2.2)).symm
      ext x
      by_cases hx : x.val < 2 * d
      · exact congrArg (fun e ↦ (e ⟨x.val, hx⟩).val) hEq
      · have hx' : x = ⟨2 * d, by omega⟩ := Fin.ext (show x.val = 2 * d by have := x.isLt; omega)
        rw [hx', hlast₁, hlast₂]
    · intro ρ' hρ'
      let f : Fin (2 * d + 1) → Fin (2 * d + 1) := fun x ↦
        if hx : x.val < 2 * d then ⟨(ρ' ⟨x.val, hx⟩).val, by omega⟩ else ⟨2 * d, by omega⟩
      have hfinj : Function.Injective f := by
        intro a b h
        dsimp only [f] at h
        split_ifs at h with ha hb hb
        · have hval := congrArg Fin.val h; dsimp only at hval
          have hinj := congrArg Fin.val (ρ'.injective (Fin.ext hval))
          dsimp only at hinj; exact Fin.ext hinj
        · have := (ρ' ⟨a.val, ha⟩).isLt
          have hval := congrArg Fin.val h; dsimp only at hval; omega
        · have := (ρ' ⟨b.val, hb⟩).isLt
          have hval := congrArg Fin.val h; dsimp only at hval; omega
        · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
      let ρ : Equiv.Perm (Fin (2 * d + 1)) :=
        Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩)
      have hlast : ρ.symm ⟨2 * d, by omega⟩ = ⟨2 * d, by omega⟩ :=
        ρ.symm_apply_eq.mpr (Fin.ext (by change 2 * d = (f ⟨2 * d, by omega⟩).val; simp [f]))
      have hsymm : ∀ (y : Fin (2 * d)),
          (ρ.symm ⟨y.val, by omega⟩).val = (ρ'.symm y).val := by
        intro y
        have h1 : ρ ⟨(ρ'.symm y).val, by omega⟩ = ⟨y.val, by omega⟩ := by
          apply Fin.ext
          change (f ⟨(ρ'.symm y).val, _⟩).val = y.val
          simp [f, (ρ'.symm y).isLt]
        exact congrArg Fin.val (ρ.symm_apply_eq.mpr h1.symm)
      refine ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ ?_,
        isValidBlockOrder_last_eq.mpr hlast⟩, ?_⟩
      · have h1 := hsymm ⟨2 * r.val, by have := r.isLt; omega⟩
        have h2 := hsymm ⟨2 * r.val + 1, by have := r.isLt; omega⟩
        dsimp only at h1 h2
        rw [h1, h2]; exact (Finset.mem_filter.mp hρ').2 r
      · ext x; change (f ⟨x.val, _⟩).val = (ρ' x).val; simp [f, x.isLt]
  have hstep2 : (Finset.univ.filter GoodPairs).card * 2 ^ d = Nat.factorial (2 * d) := by
    let e : {ρ' : Equiv.Perm (Fin (2 * d)) // GoodPairs ρ'} × (Fin d → Bool) ≃
        Equiv.Perm (Fin (2 * d)) :=
      { toFun := fun p ↦ p.1.1.trans (pairSwap d p.2)
        invFun := fun π ↦
          let fl : Fin d → Bool := fun r ↦
            decide ((π.symm ⟨2 * r.val + 1, by omega⟩).val < (π.symm ⟨2 * r.val, by omega⟩).val)
          (⟨π.trans (pairSwap d fl), fun r ↦ by
            have h0 : (pairSwap d fl).symm ⟨2 * r.val, by have := r.isLt; omega⟩ =
                if fl r then ⟨2 * r.val + 1, by have := r.isLt; omega⟩
                else ⟨2 * r.val, by have := r.isLt; omega⟩ := by
              apply Fin.ext
              change (if fl ⟨2 * r.val / 2, _⟩ then
                if hm : (2 * r.val) % 2 = 0 then (⟨2 * r.val + 1, _⟩ : Fin (2 * d))
                else ⟨2 * r.val - 1, _⟩ else ⟨2 * r.val, _⟩).val = _
              have hdiv : (⟨2 * r.val / 2, by have := r.isLt; omega⟩ : Fin d) = r :=
                Fin.ext (by dsimp only; omega)
              have hm0 : (2 * r.val) % 2 = 0 := by omega
              rw [hdiv]; simp only [hm0, ↓reduceDIte]
            have h1 : (pairSwap d fl).symm ⟨2 * r.val + 1, by have := r.isLt; omega⟩ =
                if fl r then ⟨2 * r.val, by have := r.isLt; omega⟩
                else ⟨2 * r.val + 1, by have := r.isLt; omega⟩ := by
              apply Fin.ext
              change (if fl ⟨(2 * r.val + 1) / 2, _⟩ then
                if hm : (2 * r.val + 1) % 2 = 0 then (⟨2 * r.val + 1 + 1, _⟩ : Fin (2 * d))
                else ⟨2 * r.val + 1 - 1, _⟩ else ⟨2 * r.val + 1, _⟩).val = _
              have hdiv : (⟨(2 * r.val + 1) / 2, by have := r.isLt; omega⟩ : Fin d) = r :=
                Fin.ext (by dsimp only; omega)
              have hmod : (2 * r.val + 1) % 2 ≠ 0 := by omega
              rw [hdiv]; simp only [hmod, ↓reduceDIte]; cases fl r <;> simp
            simp only [Equiv.symm_trans_apply, h0, h1]
            by_cases hlt : (π.symm ⟨2 * r.val + 1, by have := r.isLt; omega⟩).val <
                (π.symm ⟨2 * r.val, by have := r.isLt; omega⟩).val
            · have hfl : fl r = true := decide_eq_true hlt
              simp only [hfl, ↓reduceIte]; exact hlt
            · have hfl : fl r = false := decide_eq_false hlt
              simp only [hfl, Bool.false_eq_true, ↓reduceIte]
              have hne : (π.symm ⟨2 * r.val, by have := r.isLt; omega⟩).val ≠
                  (π.symm ⟨2 * r.val + 1, by have := r.isLt; omega⟩).val := fun h ↦ by
                have hval := congrArg Fin.val (π.symm.injective (Fin.ext h))
                dsimp only at hval; omega
              omega⟩, fl)
        left_inv := by
          rintro ⟨⟨ρ', hgood⟩, flip⟩
          have hfl_eq : (fun r : Fin d ↦
              decide (((ρ'.trans (pairSwap d flip)).symm ⟨2 * r.val + 1, by omega⟩).val <
                ((ρ'.trans (pairSwap d flip)).symm ⟨2 * r.val, by omega⟩).val)) = flip := by
            funext r
            have h0 : (pairSwap d flip).symm ⟨2 * r.val, by have := r.isLt; omega⟩ =
                if flip r then ⟨2 * r.val + 1, by have := r.isLt; omega⟩
                else ⟨2 * r.val, by have := r.isLt; omega⟩ := by
              apply Fin.ext
              change (if flip ⟨2 * r.val / 2, _⟩ then
                if hm : (2 * r.val) % 2 = 0 then (⟨2 * r.val + 1, _⟩ : Fin (2 * d))
                else ⟨2 * r.val - 1, _⟩ else ⟨2 * r.val, _⟩).val = _
              have hdiv : (⟨2 * r.val / 2, by have := r.isLt; omega⟩ : Fin d) = r :=
                Fin.ext (by dsimp only; omega)
              have hm0 : (2 * r.val) % 2 = 0 := by omega
              rw [hdiv]; simp only [hm0, ↓reduceDIte]
            have h1 : (pairSwap d flip).symm ⟨2 * r.val + 1, by have := r.isLt; omega⟩ =
                if flip r then ⟨2 * r.val, by have := r.isLt; omega⟩
                else ⟨2 * r.val + 1, by have := r.isLt; omega⟩ := by
              apply Fin.ext
              change (if flip ⟨(2 * r.val + 1) / 2, _⟩ then
                if hm : (2 * r.val + 1) % 2 = 0 then (⟨2 * r.val + 1 + 1, _⟩ : Fin (2 * d))
                else ⟨2 * r.val + 1 - 1, _⟩ else ⟨2 * r.val + 1, _⟩).val = _
              have hdiv : (⟨(2 * r.val + 1) / 2, by have := r.isLt; omega⟩ : Fin d) = r :=
                Fin.ext (by dsimp only; omega)
              have hmod : (2 * r.val + 1) % 2 ≠ 0 := by omega
              rw [hdiv]; simp only [hmod, ↓reduceDIte]; cases flip r <;> simp
            simp only [Equiv.symm_trans_apply, h0, h1]
            cases hfr : flip r
            · simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt]
              exact le_of_lt (hgood r)
            · simp only [↓reduceIte, decide_eq_true_eq]
              exact hgood r
          apply Prod.ext
          · apply Subtype.ext; dsimp only; rw [hfl_eq]; ext x
            simp only [Equiv.trans_apply]
            exact congrArg Fin.val ((pairSwap d flip).left_inv (ρ' x))
          · exact hfl_eq
        right_inv := by
          intro π; ext x; simp only [Equiv.trans_apply]
          let fl : Fin d → Bool := fun r ↦
            decide ((π.symm ⟨2 * r.val + 1, by omega⟩).val < (π.symm ⟨2 * r.val, by omega⟩).val)
          exact congrArg Fin.val ((pairSwap d fl).left_inv (π x)) }
    have hc := Fintype.card_congr e
    simpa [Fintype.card_subtype, Fintype.card_perm] using hc
  rw [hstep1, Nat.factorial_succ]
  calc (Finset.univ.filter GoodPairs).card * ((2 * d + 1) * 2 ^ d)
      = (2 * d + 1) * ((Finset.univ.filter GoodPairs).card * 2 ^ d) := by ring
    _ = (2 * d + 1) * Nat.factorial (2 * d) := by rw [hstep2]

end Papers.arxiv_2405_14316
