module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy J. Healey, Roberto Paroni, Phoebus
   Rosakis, "Sharp-interface limits for brittle fracture via the inverse-deformation
   formulation", arXiv:2403.00838, https://arxiv.org/abs/2403.00838. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00838.SharpInterfaceLimit

/-!
# Alternating-Value Partitions for Piecewise-Constant Functions (Section 3)

This module normalizes `{0, 1}`-valued functions in `PC(0, λ)` into strictly increasing
partitions `0 = t₀ < t₁ < ⋯ < tₘ = λ` with alternating cell values `c i ∈ {0, 1}`
(`c i ≠ c (i + 1)`) and exact jump count `#D(u) = m - 1`
(`exists_alternating_partition_of_pc_zero_one`), together with interval integration of step
functions (`intervalIntegral_stepFun`).

## Main declarations

* `Papers.«arxiv-2403.00838».stepFun`: piecewise-constant function associated with a partition
  `0 = t₀ < t₁ < ⋯ < tₘ = λ` and cell values `c : Fin m → ℝ`.
* `Papers.«arxiv-2403.00838».stepFun_eq_of_mem_Ioo`: cellwise evaluation of `stepFun`.
* `Papers.«arxiv-2403.00838».exists_alternating_partition_of_pc_zero_one`: normalization of any
  `{0, 1}`-valued function in `PC(0, λ)` to an alternating partition with `jumpCount lam u = m - 1`.
* `Papers.«arxiv-2403.00838».intervalIntegral_stepFun`: interval integral of `stepFun t c` across
  the first `k ≤ m` cells.

## Source correspondence

In `paper_jmps_5.tex`:
* Section 3, `\label{eq9}` and `\label{prop2}` (lines 442–467):
  `exists_alternating_partition_of_pc_zero_one`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2403_00838

/-- Step function on `ℝ` taking value `c i` on `(t i, t (i + 1))` and `0` elsewhere. -/
def stepFun {m : ℕ} (t : Fin (m + 1) → ℝ) (c : Fin m → ℝ) (y : ℝ) : ℝ := by
  classical
  exact if h : ∃ i : Fin m, y ∈ Ioo (t i.castSucc) (t i.succ) then
    c h.choose
  else
    0

/-- Unfolding identity for `stepFun`. -/
theorem stepFun_def {m : ℕ} (t : Fin (m + 1) → ℝ) (c : Fin m → ℝ) (y : ℝ) :
    stepFun t c y = by
      classical
      exact if h : ∃ i : Fin m, y ∈ Ioo (t i.castSucc) (t i.succ) then
        c h.choose
      else
        0 := rfl

/-- Evaluation of `stepFun t c` on the open cell `(t i, t (i + 1))`. -/
theorem stepFun_eq_of_mem_Ioo {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : StrictMono t)
    (c : Fin m → ℝ) (i : Fin m) {y : ℝ} (hy : y ∈ Ioo (t i.castSucc) (t i.succ)) :
    stepFun t c y = c i := by
  classical
  have hex : ∃ j : Fin m, y ∈ Ioo (t j.castSucc) (t j.succ) := ⟨i, hy⟩
  unfold stepFun
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  congr 1
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : t hex.choose.succ ≤ t i.castSucc :=
      ht.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hlt)))
    linarith [hex.choose_spec.2, hy.1]
  · have hle : t i.succ ≤ t hex.choose.castSucc :=
      ht.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp hgt)))
    linarith [hex.choose_spec.1, hy.2]

private lemma merge_adjacent_equal_cells_rec :
    ∀ (m : ℕ) {a b : ℝ} {u : ℝ → ℝ} {t : Fin (m + 1) → ℝ} {c : Fin m → ℝ},
      0 < m → StrictMono t → t 0 = a → t (Fin.last m) = b →
      (∀ i : Fin m, c i = 0 ∨ c i = 1) →
      (∀ i : Fin m, u =ᵐ[volume.restrict (Ioo (t i.castSucc) (t i.succ))] fun _ ↦ c i) →
      ∃ (m' : ℕ) (t' : Fin (m' + 1) → ℝ) (c' : Fin m' → ℝ),
        0 < m' ∧ StrictMono t' ∧ t' 0 = a ∧ t' (Fin.last m') = b ∧
        (∀ i : Fin m', c' i = 0 ∨ c' i = 1) ∧
        (∀ i : Fin (m' - 1), c' ⟨i.1, by omega⟩ ≠ c' ⟨i.1 + 1, by omega⟩) ∧
        ∀ i : Fin m', u =ᵐ[volume.restrict (Ioo (t' i.castSucc) (t' i.succ))] fun _ ↦ c' i
  | 0, _, _, _, _, _, hm0, _, _, _, _, _ => absurd hm0 (lt_irrefl 0)
  | 1, a, b, u, t, c, _, ht, hta, htb, hc01, hu =>
    ⟨1, t, c, zero_lt_one, ht, hta, htb, hc01, fun i ↦ Fin.elim0 i, hu⟩
  | m' + 2, a, b, u, t, c, _, ht, hta, htb, hc01, hu => by
    by_cases halt : ∀ i : Fin (m' + 1), c ⟨i.1, by omega⟩ ≠ c ⟨i.1 + 1, by omega⟩
    · exact ⟨m' + 2, t, c, by omega, ht, hta, htb, hc01, halt, hu⟩
    · push Not at halt
      obtain ⟨idx, hidx_eq⟩ := halt
      let t₁ : Fin (m' + 2) → ℝ := fun j ↦
        if hj : j.1 ≤ idx.1 then t ⟨j.1, by omega⟩ else t ⟨j.1 + 1, by omega⟩
      let c₁ : Fin (m' + 1) → ℝ := fun i ↦
        if hi : i.1 ≤ idx.1 then c ⟨i.1, by omega⟩ else c ⟨i.1 + 1, by omega⟩
      have ht₁_mono : StrictMono t₁ := by
        intro i j hij
        have hij' : i.1 < j.1 := Fin.lt_def.mp hij
        dsimp [t₁]
        split_ifs with hi hj hj'
        · exact ht (Fin.mk_lt_mk.mpr hij')
        · exact ht (Fin.mk_lt_mk.mpr (by omega))
        · omega
        · exact ht (Fin.mk_lt_mk.mpr (by omega))
      have ht₁_0 : t₁ 0 = a := by
        have hle : (0 : Fin (m' + 2)).1 ≤ idx.1 := Nat.zero_le _
        simp only [t₁, hle, ↓reduceDIte]
        exact hta
      have ht₁_last : t₁ (Fin.last (m' + 1)) = b := by
        have hnot : ¬(Fin.last (m' + 1)).1 ≤ idx.1 := by dsimp [Fin.last]; omega
        simp only [t₁, hnot, ↓reduceDIte]
        exact htb
      have hc₁_01 : ∀ i : Fin (m' + 1), c₁ i = 0 ∨ c₁ i = 1 := by
        intro i; dsimp [c₁]; split_ifs <;> exact hc01 _
      have hu₁ : ∀ i : Fin (m' + 1),
          u =ᵐ[volume.restrict (Ioo (t₁ i.castSucc) (t₁ i.succ))] fun _ ↦ c₁ i := by
        intro i
        rcases lt_trichotomy i.1 idx.1 with hlt | heq | hgt
        · have hiL : i.1 ≤ idx.1 := hlt.le
          have hiR : i.1 + 1 ≤ idx.1 := by omega
          simp only [t₁, c₁, Fin.val_castSucc, Fin.val_succ, hiL, hiR, ↓reduceDIte]
          exact hu ⟨i.1, by omega⟩
        · have hiL : i.1 ≤ idx.1 := le_of_eq heq
          have hiR : ¬i.1 + 1 ≤ idx.1 := by omega
          simp only [t₁, c₁, Fin.val_castSucc, Fin.val_succ, hiL, hiR, ↓reduceDIte]
          let iL : Fin (m' + 2) := ⟨idx.1, by omega⟩
          let iR : Fin (m' + 2) := ⟨idx.1 + 1, by omega⟩
          have hL_eq : (⟨i.1, by omega⟩ : Fin (m' + 3)) = iL.castSucc := by
            ext; simp [Fin.castSucc, iL, heq]
          have hR_eq : (⟨i.1 + 1 + 1, by omega⟩ : Fin (m' + 3)) = iR.succ := by
            ext; simp [Fin.succ, iR, heq]
          have hc_eq : (⟨i.1, by omega⟩ : Fin (m' + 2)) = iL := by ext; exact heq
          rw [hL_eq, hR_eq, hc_eq]
          let mid : ℝ := t iL.succ
          have hmid_eq : mid = t iR.castSucc := rfl
          have huL := hu iL
          have huR := hu iR
          rw [← hidx_eq] at huR
          have hsplit : Ioo (t iL.castSucc) (t iR.succ) ⊆
              Ioo (t iL.castSucc) mid ∪ ({mid} ∪ Ioo mid (t iR.succ)) := by
            intro x hx
            rcases lt_trichotomy x mid with h1 | rfl | h2
            · exact Or.inl ⟨hx.1, h1⟩
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨h2, hx.2⟩)
          have hunion : u =ᵐ[volume.restrict
              (Ioo (t iL.castSucc) mid ∪ ({mid} ∪ Ioo mid (t iR.succ)))] fun _ ↦ c iL := by
            change ∀ᵐ x ∂volume.restrict
              (Ioo (t iL.castSucc) mid ∪ ({mid} ∪ Ioo mid (t iR.succ))), u x = c iL
            rw [ae_iff]
            have h1 : volume.restrict (Ioo (t iL.castSucc) mid) {x | ¬u x = c iL} = 0 :=
              ae_iff.mp huL
            have h2 : volume.restrict ({mid}) {x | ¬u x = c iL} = 0 := by simp
            have huR' : u =ᵐ[volume.restrict (Ioo mid (t iR.succ))] fun _ ↦ c iL := by
              rw [hmid_eq]; exact huR
            have h3 : volume.restrict (Ioo mid (t iR.succ)) {x | ¬u x = c iL} = 0 :=
              ae_iff.mp huR'
            have hsub2 : volume.restrict ({mid} ∪ Ioo mid (t iR.succ)) {x | ¬u x = c iL} = 0 := by
              refine le_antisymm ((Measure.restrict_union_le _ _ _).trans ?_) bot_le
              rw [FunLike.coe_add, Pi.add_apply, h2, h3, add_zero]
            refine le_antisymm ((Measure.restrict_union_le _ _ _).trans ?_) bot_le
            rw [FunLike.coe_add, Pi.add_apply, h1, hsub2, add_zero]
          exact ae_restrict_of_ae_restrict_of_subset hsplit hunion
        · have hiL : ¬i.1 ≤ idx.1 := not_le.mpr hgt
          have hiR : ¬i.1 + 1 ≤ idx.1 := by omega
          simp only [t₁, c₁, Fin.val_castSucc, Fin.val_succ, hiL, hiR, ↓reduceDIte]
          exact hu ⟨i.1 + 1, by omega⟩
      exact merge_adjacent_equal_cells_rec (m' + 1) (Nat.succ_pos m') ht₁_mono ht₁_0 ht₁_last
        hc₁_01 hu₁

/-- Any interior point `y ∈ (t 0, t m) \ range t` lies in a unique open partition cell
`(t i, t (i + 1))`. -/
theorem exists_cell_of_not_range {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : StrictMono t)
    {y : ℝ} (hy0 : t 0 < y) (hym : y < t (Fin.last m)) (hnot : ∀ j : Fin (m + 1), y ≠ t j) :
    ∃ i : Fin m, y ∈ Ioo (t i.castSucc) (t i.succ) := by
  induction m with
  | zero =>
    exfalso
    have h0l : (0 : Fin 1) = Fin.last 0 := rfl
    rw [h0l] at hy0
    linarith
  | succ m' ih =>
    let last' : Fin (m' + 1) := Fin.last m'
    by_cases hlt : y < t last'.castSucc
    · let t' : Fin (m' + 1) → ℝ := fun j ↦ t j.castSucc
      have ht' : StrictMono t' := fun a b hab ↦ ht hab
      obtain ⟨i', hi'⟩ := ih ht' hy0 hlt (fun j ↦ hnot j.castSucc)
      exact ⟨i'.castSucc, hi'⟩
    · have hgt : t last'.castSucc < y :=
        lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (hnot last'.castSucc))
      have hlast_succ : last'.succ = Fin.last (m' + 1) := Fin.succ_last m'
      exact ⟨Fin.last m', ⟨hgt, hlast_succ ▸ hym⟩⟩

/-- Normalize any `{0, 1}`-valued function `u ∈ PC(0, λ)` into a strictly increasing partition
`0 = t₀ < t₁ < ⋯ < tₘ = λ` with alternating cell values `c i ∈ {0, 1}` (`c i ≠ c (i + 1)`),
satisfying `u = stepFun t c` a.e. on `(0, λ)` and `jumpCount lam u = m - 1`. -/
theorem exists_alternating_partition_of_pc_zero_one {lam : ℝ} {u : ℝ → ℝ}
    (hPC : IsPiecewiseConstantOnInterval lam u)
    (h01 : ∀ᵐ y ∂volume.restrict (Ioo 0 lam), u y = 0 ∨ u y = 1) :
    ∃ (m : ℕ) (t : Fin (m + 1) → ℝ) (c : Fin m → ℝ),
      0 < m ∧ StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = lam ∧
      (∀ i : Fin m, c i = 0 ∨ c i = 1) ∧
      (∀ i : Fin (m - 1), c ⟨i.1, by omega⟩ ≠ c ⟨i.1 + 1, by omega⟩) ∧
      (∀ i : Fin m, u =ᵐ[volume.restrict (Ioo (t i.castSucc) (t i.succ))] fun _ ↦ c i) ∧
      u =ᵐ[volume.restrict (Ioo 0 lam)] stepFun t c ∧
      jumpCount lam u = m - 1 := by
  obtain ⟨m₀, t₀, c₀, hm₀, ht₀, ht₀0, ht₀m, hu₀⟩ := hPC
  have hc₀_01 : ∀ i : Fin m₀, c₀ i = 0 ∨ c₀ i = 1 := by
    intro i
    have hsub : Ioo (t₀ i.castSucc) (t₀ i.succ) ⊆ Ioo 0 lam := fun x hx ↦
      ⟨lt_of_le_of_lt (ht₀0 ▸ ht₀.monotone (Fin.zero_le _)) hx.1,
       lt_of_lt_of_le hx.2 (ht₀m ▸ ht₀.monotone (Fin.le_last _))⟩
    have hne : NeZero (volume.restrict (Ioo (t₀ i.castSucc) (t₀ i.succ))) := by
      refine ⟨fun h0 ↦ ?_⟩
      have hvol := congrArg (· Set.univ) h0
      simp [Real.volume_Ioo] at hvol
      linarith [ht₀ i.castSucc_lt_succ]
    have hae := (hu₀ i).and (ae_restrict_of_ae_restrict_of_subset hsub h01)
    obtain ⟨y, hyc, hy01⟩ := Filter.Eventually.exists hae
    dsimp only at hyc
    rw [← hyc]
    exact hy01
  obtain ⟨m, t, c, hm, ht, ht0, htm, hc01, hcalt, hu⟩ :=
    merge_adjacent_equal_cells_rec m₀ hm₀ ht₀ ht₀0 ht₀m hc₀_01 hu₀
  have hae_step : u =ᵐ[volume.restrict (Ioo 0 lam)] stepFun t c := by
    have hcover : Ioo 0 lam ⊆
        (⋃ i : Fin m, Ioo (t i.castSucc) (t i.succ)) ∪ Set.range t := by
      intro y hy
      by_cases hmem : y ∈ Set.range t
      · exact Or.inr hmem
      · have hnot : ∀ j : Fin (m + 1), y ≠ t j := fun j hj ↦ hmem ⟨j, hj.symm⟩
        obtain ⟨i, hi⟩ :=
          exists_cell_of_not_range ht (ht0 ▸ hy.1) (htm ▸ hy.2) hnot
        exact Or.inl (Set.mem_iUnion.mpr ⟨i, hi⟩)
    have hnull_range : volume (Set.range t) = 0 :=
      (Set.countable_range t).measure_zero volume
    have hnull_union : volume.restrict
        ((⋃ i : Fin m, Ioo (t i.castSucc) (t i.succ)) ∪ Set.range t)
        {y | ¬u y = stepFun t c y} = 0 := by
      refine le_antisymm ((Measure.restrict_union_le _ _ _).trans ?_) bot_le
      rw [FunLike.coe_add, Pi.add_apply]
      have h1 : volume.restrict (⋃ i : Fin m, Ioo (t i.castSucc) (t i.succ))
          {y | ¬u y = stepFun t c y} = 0 := by
        rw [Measure.restrict_apply' (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo)]
        have hinter : {y | ¬u y = stepFun t c y} ∩ ⋃ i : Fin m, Ioo (t i.castSucc) (t i.succ) =
            ⋃ i ∈ (Finset.univ : Finset (Fin m)),
              ({y | ¬u y = stepFun t c y} ∩ Ioo (t i.castSucc) (t i.succ)) := by
          ext y; simp
        rw [hinter]
        refine le_antisymm ((measure_biUnion_finset_le _ _).trans ?_) bot_le
        refine Finset.sum_nonpos fun i _ ↦ ?_
        refine le_of_eq ?_
        rw [← Measure.restrict_apply' measurableSet_Ioo, ← ae_iff]
        refine (hu i).trans ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
        exact (stepFun_eq_of_mem_Ioo ht c i hy).symm
      have h2 : volume.restrict (Set.range t) {y | ¬u y = stepFun t c y} = 0 :=
        Measure.restrict_zero_set hnull_range ▸ rfl
      rw [h1, h2, add_zero]
    change ∀ᵐ y ∂volume.restrict (Ioo 0 lam), u y = stepFun t c y
    rw [ae_iff]
    exact le_antisymm ((Measure.restrict_mono hcover le_rfl _).trans hnull_union.le) bot_le
  have hjump_set : jumpSet lam u =
      Set.range (fun i : Fin (m - 1) ↦ t ⟨i.1 + 1, by omega⟩) := by
    refine Subset.antisymm (jumpSet_subset_interior_breakpoints ht ht0 htm hu) ?_
    rintro _ ⟨i, rfl⟩
    exact mem_jumpSet_of_adjacent_ne ht ht0 htm hu i (hcalt i)
  have hjump_cnt : jumpCount lam u = m - 1 := by
    rw [jumpCount_def, hjump_set, Set.ncard_range_of_injective]
    · simp
    · intro a b hab
      have heq := ht.injective hab
      ext
      have : a.1 + 1 = b.1 + 1 := congrArg Fin.val heq
      omega
  exact ⟨m, t, c, hm, ht, ht0, htm, hc01, hcalt, hu, hae_step, hjump_cnt⟩

/-- Interval integral of `stepFun t c` across the first `k ≤ m` partition cells. -/
theorem intervalIntegral_stepFun {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : StrictMono t)
    (c : Fin m → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ m),
      IntervalIntegrable (stepFun t c) volume (t 0) (t ⟨k, Nat.lt_succ_of_le hk⟩) ∧
      (∫ y in (t 0)..(t ⟨k, Nat.lt_succ_of_le hk⟩), stepFun t c y) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k),
          c i * (t i.succ - t i.castSucc)
  | 0, _ => by
    have hemp : Finset.univ.filter (fun i : Fin m ↦ i.1 < 0) = ∅ := by ext i; simp
    exact ⟨IntervalIntegrable.refl, by simp⟩
  | k' + 1, hk => by
    obtain ⟨hint_prev, heq_prev⟩ := intervalIntegral_stepFun ht c k' (Nat.le_of_succ_le hk)
    let idx : Fin m := ⟨k', Nat.lt_of_succ_le hk⟩
    have hae_cell : (fun _ : ℝ ↦ c idx) =ᵐ[volume.restrict (uIoc (t idx.castSucc) (t idx.succ))]
        stepFun t c := by
      have hle := ht.monotone idx.castSucc_le_succ
      rw [uIoc_of_le hle]
      change ∀ᵐ y ∂volume.restrict (Ioc (t idx.castSucc) (t idx.succ)), c idx = stepFun t c y
      rw [ae_iff]
      have hsub : {y | ¬c idx = stepFun t c y} ∩ Ioc (t idx.castSucc) (t idx.succ) ⊆
          {t idx.succ} := by
        intro y hy
        rcases eq_or_lt_of_le hy.2.2 with rfl | hlt
        · exact rfl
        · exfalso; exact hy.1 (stepFun_eq_of_mem_Ioo ht c idx ⟨hy.2.1, hlt⟩).symm
      rw [Measure.restrict_apply' measurableSet_Ioc]
      exact le_antisymm ((measure_mono hsub).trans (by simp)) bot_le
    have hint_cell : IntervalIntegrable (stepFun t c) volume (t idx.castSucc) (t idx.succ) :=
      (intervalIntegrable_const (c := c idx)).congr_ae hae_cell
    have heq_cell : (∫ y in (t idx.castSucc)..(t idx.succ), stepFun t c y) =
        c idx * (t idx.succ - t idx.castSucc) := by
      rw [← intervalIntegral.integral_congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mp hae_cell)]
      simp [smul_eq_mul, mul_comm]
    have hsplit_fin : Finset.univ.filter (fun i : Fin m ↦ i.1 < k' + 1) =
        insert idx (Finset.univ.filter (fun i : Fin m ↦ i.1 < k')) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, idx]
      omega
    have hcast_eq : (⟨k', Nat.lt_succ_of_lt (Nat.lt_of_succ_le hk)⟩ : Fin (m + 1)) =
        idx.castSucc := rfl
    have hsucc_eq : (⟨k' + 1, Nat.lt_succ_of_le hk⟩ : Fin (m + 1)) = idx.succ := rfl
    rw [hcast_eq] at hint_prev heq_prev
    rw [hsucc_eq]
    refine ⟨hint_prev.trans hint_cell, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_prev hint_cell,
      heq_prev, heq_cell, hsplit_fin, Finset.sum_insert (by simp [idx])]
    ring

end Papers.arxiv_2403_00838
