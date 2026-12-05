module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00078.FiniteComponentsTheorem6

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Splitting-Free `k`-Stable and `k`-Clear Intervals (`(S1)`–`(S5)` and `(C1)`–`(C3)`)

This module formalizes the preliminary interval-stability and clearness machinery for Theorem 7 in
Section 6 (`paper-ids-bcy.tex:3842–4072`) of `arXiv:2404.00078` (*Irreversible and dissipative
systems*, J. Beck, W. W. L. Chen, Y. Yang):

- **Splitting points and `k`-stable intervals** (`splittingPoints`, `IsKStable`, `(S1)`–`(S5)`,
  eqs. `(6.18)`–`(6.20)`): finite splitting set `Q = ∂B ∪ {0}`, rigid translation of `circleRot α`
  iterates on `k`-stable open intervals, finite `k`-stable subdivision `(S4)` of any open interval
  in `[0, 1)`, and sheet transition mappings `sheetMapStep` (`σ_I`) and `sheetMap` (`σ_{k, I}`).
- **`k`-clear intervals** (`IsKClear`, `(C1)`–`(C3)`, eq. `(6.21)`): existence of `k`-clear
  subintervals inside any `k`-stable interval for irrational `α`, and forward orbit avoidance of
  sheets outside `Set.range (sheetMap P α k I)`.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal Topology

section StableIntervals

/-- The finite set `Q = ∂B ∪ {0}` (`paper-ids-bcy.tex:3862`) of splitting points in `[0, 1]`. -/
def splittingPoints {Sq : Type*} (P : DissipativeSystem Sq) : Set ℝ :=
  insert (0 : ℝ) (frontier P.barrierSet)

lemma splittingPoints_def {Sq : Type*} (P : DissipativeSystem Sq) :
    splittingPoints P = insert (0 : ℝ) (frontier P.barrierSet) := by rfl

lemma finite_splittingPoints {Sq : Type*} (P : DissipativeSystem Sq) :
    (splittingPoints P).Finite :=
  P.barrierFiniteUnion.finite_frontier.insert 0

private lemma Ioo_bounds_of_subset_Ico {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ Ico 0 1) :
    0 ≤ a ∧ b ≤ 1 ∧ Ioo a b ⊆ Ioo 0 1 := by
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  rcases hsub hmid with ⟨hm0, _⟩
  have ha0 : 0 ≤ a := by
    by_contra! hlt
    have hx : a / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
    linarith [(hsub hx).1]
  have hb1 : b ≤ 1 := by
    by_contra! hgt
    have hx : (max a 1 + b) / 2 ∈ Ioo a b :=
      ⟨by linarith [le_max_left a 1], by linarith [max_lt hab hgt]⟩
    have hx1 := (hsub hx).2
    linarith [le_max_right a 1]
  exact ⟨ha0, hb1, fun y hy ↦ ⟨lt_of_le_of_lt ha0 hy.1, lt_of_lt_of_le hy.2 hb1⟩⟩

private lemma circleRot_image_Ioo_of_zero_notMem (α : ℝ) {a b : ℝ} (hab : a < b)
    (h0 : (0 : ℝ) ∉ circleRot α '' Ioo a b) :
    let m : ℤ := ⌊(a + b) / 2 + α⌋
    let δ : ℝ := α - (m : ℝ)
    (∀ y ∈ Ioo a b, ⌊y + α⌋ = m ∧ circleRot α y = y + δ) ∧
      circleRot α '' Ioo a b = Ioo (a + δ) (b + δ) ∧
      Ioo (a + δ) (b + δ) ⊆ Ioo 0 1 := by
  intro m δ
  have hx_mid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hfl_eq : ∀ y ∈ Ioo a b, ⌊y + α⌋ = m := fun y hy ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (⌊y + α⌋ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
      have h1 : y + α < (m : ℝ) := lt_of_lt_of_le (Int.lt_floor_add_one (y + α)) hle
      have h2 : (m : ℝ) ≤ (a + b) / 2 + α := Int.floor_le _
      rcases eq_or_lt_of_le h2 with heq | hlt2
      · refine h0 ⟨(a + b) / 2, hx_mid, ?_⟩
        rw [circleRot_def, ← heq, Int.fract_intCast]
      · have hy₀ : (m : ℝ) - α ∈ Ioo a b := ⟨by linarith [hy.1], by linarith [hx_mid.2]⟩
        refine h0 ⟨(m : ℝ) - α, hy₀, ?_⟩
        rw [circleRot_def, sub_add_cancel, Int.fract_intCast]
    · let m' : ℤ := ⌊y + α⌋
      have hle : (m : ℝ) + 1 ≤ (m' : ℝ) := by exact_mod_cast hgt
      have h1 : ((a + b) / 2 + α) < (m' : ℝ) :=
        lt_of_lt_of_le (Int.lt_floor_add_one ((a + b) / 2 + α)) hle
      have h2 : (m' : ℝ) ≤ y + α := Int.floor_le _
      rcases eq_or_lt_of_le h2 with heq | hlt2
      · refine h0 ⟨y, hy, ?_⟩
        rw [circleRot_def, ← heq, Int.fract_intCast]
      · have hy₀ : (m' : ℝ) - α ∈ Ioo a b := ⟨by linarith [hx_mid.1], by linarith [hy.2]⟩
        refine h0 ⟨(m' : ℝ) - α, hy₀, ?_⟩
        rw [circleRot_def, sub_add_cancel, Int.fract_intCast]
  have hval : ∀ y ∈ Ioo a b, ⌊y + α⌋ = m ∧ circleRot α y = y + δ := fun y hy ↦ by
    have hf := hfl_eq y hy
    refine ⟨hf, ?_⟩
    rw [circleRot_def, Int.fract, hf]; dsimp only [δ]; ring
  have himg : circleRot α '' Ioo a b = Ioo (a + δ) (b + δ) := by
    ext z; simp only [mem_image, mem_Ioo]
    refine ⟨fun ⟨y, hy, hyz⟩ ↦ ?_, fun hz ↦ ⟨z - δ, ⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩⟩
    · rw [← hyz, (hval y hy).2]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    · rw [(hval (z - δ) ⟨by linarith [hz.1], by linarith [hz.2]⟩).2]; ring
  refine ⟨hval, himg, fun z hz ↦ ?_⟩
  rw [← himg] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  exact ⟨lt_of_le_of_ne (circleRot_mem_Ico α y).1 (fun h ↦ h0 ⟨y, hy, h.symm⟩),
    (circleRot_mem_Ico α y).2⟩

/-- An open interval `I = (a, b) ⊆ [0, 1)` is `k`-stable (`paper-ids-bcy.tex:3867–3875`) if
`g^j(I) ∩ Q = ∅` for every `0 ≤ j ≤ k`. -/
def IsKStable {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (k : ℕ) (I : Set ℝ) : Prop :=
  (∃ a b : ℝ, a < b ∧ I = Ioo a b ∧ I ⊆ Ico 0 1) ∧
    ∀ j ≤ k, Disjoint ((circleRot α)^[j] '' I) (splittingPoints P)

lemma isKStable_def {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (k : ℕ) (I : Set ℝ) :
    IsKStable P α k I ↔
      (∃ a b : ℝ, a < b ∧ I = Ioo a b ∧ I ⊆ Ico 0 1) ∧
        ∀ j ≤ k, Disjoint ((circleRot α)^[j] '' I) (splittingPoints P) := by rfl

lemma IsKStable.nonempty {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ} {k : ℕ} {I : Set ℝ}
    (h : IsKStable P α k I) : I.Nonempty := by
  rcases h.1 with ⟨a, b, hab, rfl, _⟩
  exact nonempty_Ioo.mpr hab

lemma IsKStable.subset_Ioo {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ} {k : ℕ} {I : Set ℝ}
    (h : IsKStable P α k I) : I ⊆ Ioo 0 1 := by
  rcases h.1 with ⟨a, b, hab, rfl, hsub⟩
  exact (Ioo_bounds_of_subset_Ico hab hsub).2.2

lemma IsKStable.subset_Ico {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ} {k : ℕ} {I : Set ℝ}
    (h : IsKStable P α k I) : I ⊆ Ico 0 1 :=
  h.subset_Ioo.trans Ioo_subset_Ico_self

/-- Property `(S1)` (`paper-ids-bcy.tex:3880–3881`): any nonempty open subinterval `I' = (a', b')`
of a `k`-stable interval `I''` is `k`-stable. -/
theorem IsKStable.mono_Ioo {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ} {k : ℕ} {I'' : Set ℝ}
    (h : IsKStable P α k I'') {a' b' : ℝ} (hab' : a' < b') (hsub : Ioo a' b' ⊆ I'') :
    IsKStable P α k (Ioo a' b') :=
  ⟨⟨a', b', hab', rfl, hsub.trans h.subset_Ico⟩,
    fun j hj ↦ (h.2 j hj).mono_left (image_mono hsub)⟩

/-- Property `(S2)` (`paper-ids-bcy.tex:3883–3884`): if `I` is `k`-stable and `j ≤ k`, then `I` is
`j`-stable. -/
theorem IsKStable.of_le {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ} {j k : ℕ} {I : Set ℝ}
    (hjk : j ≤ k) (h : IsKStable P α k I) : IsKStable P α j I :=
  ⟨h.1, fun i hi ↦ h.2 i (hi.trans hjk)⟩

/-- Rigid translation on iterates of a `k`-stable interval `I = Ioo a b`: for every `j ≤ k`,
`(circleRot α)^[j]` acts on `I` as addition of a constant `δ`, sending `I` onto an open subinterval
of `(0, 1)` of the same length `b - a`. -/
lemma IsKStable.iterate_rigid_translation {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ} {k : ℕ}
    {a b : ℝ} (hab : a < b) (h : IsKStable P α k (Ioo a b)) :
    ∀ j ≤ k, ∃ δ : ℝ,
      (∀ y ∈ Ioo a b, (circleRot α)^[j] y = y + δ) ∧
      (circleRot α)^[j] '' Ioo a b = Ioo (a + δ) (b + δ) ∧
      Ioo (a + δ) (b + δ) ⊆ Ioo 0 1 := by
  intro j hj
  induction j with
  | zero =>
    exact ⟨0, fun y _ ↦ by simp, by simp, by simpa using h.subset_Ioo⟩
  | succ j ih =>
    obtain ⟨δ₀, hval₀, himg₀, _⟩ := ih (Nat.le_of_succ_le hj)
    have h0_not : (0 : ℝ) ∉ circleRot α '' Ioo (a + δ₀) (b + δ₀) := by
      rw [← himg₀, ← image_comp, ← Function.iterate_succ']
      exact fun h0 ↦ disjoint_left.mp (h.2 (j + 1) hj) h0 (mem_insert 0 _)
    let m : ℤ := ⌊(a + δ₀ + (b + δ₀)) / 2 + α⌋
    let δ₁ : ℝ := α - (m : ℝ)
    obtain ⟨hval₁, himg₁, hsub₁⟩ := circleRot_image_Ioo_of_zero_notMem α
      (by linarith : a + δ₀ < b + δ₀) h0_not
    change (∀ y ∈ Ioo (a + δ₀) (b + δ₀), ⌊y + α⌋ = m ∧ circleRot α y = y + δ₁) at hval₁
    change circleRot α '' Ioo (a + δ₀) (b + δ₀) = Ioo (a + δ₀ + δ₁) (b + δ₀ + δ₁) at himg₁
    change Ioo (a + δ₀ + δ₁) (b + δ₀ + δ₁) ⊆ Ioo 0 1 at hsub₁
    refine ⟨δ₀ + δ₁, fun y hy ↦ ?_, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hval₀ y hy,
        (hval₁ (y + δ₀) ⟨by linarith [hy.1], by linarith [hy.2]⟩).2]; ring
    · rw [Function.iterate_succ', image_comp, himg₀, himg₁, add_assoc, add_assoc]
    · rwa [← add_assoc a δ₀ δ₁, ← add_assoc b δ₀ δ₁]

/-- Every `j`-th iterate (`j ≤ k`) of a `k`-stable interval `I` is a nonempty open subinterval of
`(0, 1)`. -/
lemma IsKStable.iterate_eq_Ioo {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ} {k : ℕ} {I : Set ℝ}
    (h : IsKStable P α k I) {j : ℕ} (hj : j ≤ k) :
    ∃ a' b' : ℝ, a' < b' ∧ (circleRot α)^[j] '' I = Ioo a' b' ∧ Ioo a' b' ⊆ Ioo 0 1 := by
  rcases h.1 with ⟨a, b, hab, rfl, _⟩
  obtain ⟨δ, _, himg, hsub⟩ := h.iterate_rigid_translation hab j hj
  exact ⟨a + δ, b + δ, by linarith, himg, hsub⟩

/-- Property `(S3)` (`paper-ids-bcy.tex:3886–3887`): if `1 ≤ k` and `I` is `k`-stable, then
`circleRot α '' I` is `(k - 1)`-stable. -/
theorem IsKStable.circleRot_image {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ} {k : ℕ}
    {I : Set ℝ} (hk : 1 ≤ k) (h : IsKStable P α k I) :
    IsKStable P α (k - 1) (circleRot α '' I) := by
  obtain ⟨a', b', hab', himg, hsub'⟩ := h.iterate_eq_Ioo (j := 1) hk
  rw [Function.iterate_one] at himg
  refine ⟨⟨a', b', hab', himg, himg ▸ hsub'.trans Ioo_subset_Ico_self⟩, fun j hj ↦ ?_⟩
  rw [← image_comp, ← Function.iterate_succ]
  exact h.2 (j + 1) (by omega)

/-- Generalized `(S4)`: for any nonempty open interval `(a, b) ⊆ [0, 1)`, any `k : ℕ`, and any
additional finite set `E ⊆ ℝ` to avoid, there exists a finite strictly increasing partition
`a = x_0 < x_1 < ... < x_n = b` (`1 ≤ n`) such that each subinterval `(x_ℓ, x_{ℓ+1})` is `k`-stable
and its first `k` iterates under `circleRot α` are disjoint from `E`. -/
theorem exists_kStable_partition_avoiding {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (k : ℕ)
    {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ Ico 0 1) {E : Set ℝ} (hE : E.Finite) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (x : Fin (n + 1) → ℝ),
      x 0 = a ∧ x (Fin.last n) = b ∧ StrictMono x ∧
      (∀ ℓ : Fin n, IsKStable P α k (Ioo (x ℓ.castSucc) (x ℓ.succ)) ∧
        ∀ j ≤ k, Disjoint ((circleRot α)^[j] '' Ioo (x ℓ.castSucc) (x ℓ.succ)) E) ∧
      Ioo a b \ (⋃ ℓ : Fin n, Ioo (x ℓ.castSucc) (x ℓ.succ)) ⊆ Set.range x := by
  classical
  let Q_ext : Set ℝ := splittingPoints P ∪ E
  have hQ_fin : Q_ext.Finite := (finite_splittingPoints P).union hE
  have hbad_j_fin (j : ℕ) : { y ∈ Ioo a b | (circleRot α)^[j] y ∈ Q_ext }.Finite := by
    have hinj : Set.InjOn ((circleRot α)^[j]) { y ∈ Ioo a b | (circleRot α)^[j] y ∈ Q_ext } :=
      ((circleRot_iterate_injOn_Ico α j).mono hsub).mono fun _ hy ↦ hy.1
    exact (hQ_fin.subset (by rintro _ ⟨y, hy, rfl⟩; exact hy.2)).of_finite_image hinj
  let Bad : Set ℝ := ⋃ j ∈ Finset.range (k + 1), { y ∈ Ioo a b | (circleRot α)^[j] y ∈ Q_ext }
  have hBad_fin : Bad.Finite := (Finset.finite_toSet _).biUnion fun j _ ↦ hbad_j_fin j
  have hBad_sub : Bad ⊆ Ioo a b := iUnion₂_subset fun _ _ _ hy ↦ hy.1
  let Pts : Set ℝ := insert a (insert b Bad)
  have hPts_fin : Pts.Finite := (hBad_fin.insert b).insert a
  let S : Finset ℝ := hPts_fin.toFinset
  have haS : a ∈ S := hPts_fin.mem_toFinset.mpr (Or.inl rfl)
  have hbS : b ∈ S := hPts_fin.mem_toFinset.mpr (Or.inr (Or.inl rfl))
  have hcard2 : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨a, haS, b, hbS, hab.ne⟩
  let n : ℕ := S.card - 1
  have hn1 : 1 ≤ n := by omega
  have hcard_eq : S.card = n + 1 := by omega
  let emb := S.orderEmbOfFin hcard_eq
  let x : Fin (n + 1) → ℝ := fun i ↦ emb i
  have hx_mono : StrictMono x := emb.strictMono
  have hS_bounds : ∀ z ∈ S, a ≤ z ∧ z ≤ b := fun z hz ↦ by
    rcases hPts_fin.mem_toFinset.mp hz with rfl | rfl | hzB
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
    · exact ⟨(hBad_sub hzB).1.le, (hBad_sub hzB).2.le⟩
  have hx_mem : ∀ i : Fin (n + 1), x i ∈ S := fun i ↦ S.orderEmbOfFin_mem hcard_eq i
  have hrange : Set.range x = (S : Set ℝ) := Finset.range_orderEmbOfFin S hcard_eq
  obtain ⟨i_a, hi_a⟩ : ∃ i, x i = a := Set.mem_range.mp (hrange.symm ▸ Finset.mem_coe.mpr haS)
  obtain ⟨i_b, hi_b⟩ : ∃ i, x i = b := Set.mem_range.mp (hrange.symm ▸ Finset.mem_coe.mpr hbS)
  have hx0 : x 0 = a := le_antisymm
    (hi_a ▸ hx_mono.monotone (Fin.zero_le i_a))
    (hS_bounds (x 0) (hx_mem 0)).1
  have hxl : x (Fin.last n) = b := le_antisymm
    (hS_bounds (x (Fin.last n)) (hx_mem (Fin.last n))).2
    (hi_b ▸ hx_mono.monotone (Fin.le_last i_b))
  have hsub_ab (ℓ : Fin n) : Ioo (x ℓ.castSucc) (x ℓ.succ) ⊆ Ioo a b := fun y hy ↦
    ⟨lt_of_le_of_lt (hx0 ▸ hx_mono.monotone (Fin.zero_le ℓ.castSucc)) hy.1,
     lt_of_lt_of_le hy.2 (hxl ▸ hx_mono.monotone (Fin.le_last ℓ.succ))⟩
  have hno_S (ℓ : Fin n) {y : ℝ} (hy : y ∈ Ioo (x ℓ.castSucc) (x ℓ.succ)) : y ∉ S := fun hyS ↦ by
    obtain ⟨i, rfl⟩ : y ∈ Set.range x := hrange.symm ▸ Finset.mem_coe.mpr hyS
    have h1 := Fin.lt_def.mp (hx_mono.lt_iff_lt.mp hy.1)
    have h2 := Fin.lt_def.mp (hx_mono.lt_iff_lt.mp hy.2)
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  refine ⟨n, hn1, x, hx0, hxl, hx_mono, fun ℓ ↦ ?_, fun y ⟨hy_ab, hy_not⟩ ↦ ?_⟩
  · have hlt_ℓ : x ℓ.castSucc < x ℓ.succ := hx_mono ℓ.castSucc_lt_succ
    have hdisj_Q (j : ℕ) (hj : j ≤ k) :
        Disjoint ((circleRot α)^[j] '' Ioo (x ℓ.castSucc) (x ℓ.succ)) Q_ext := by
      refine disjoint_left.mpr ?_
      rintro _ ⟨y, hy, rfl⟩ hmemQ
      refine hno_S ℓ hy ?_
      exact hPts_fin.mem_toFinset.mpr (Or.inr (Or.inr (mem_biUnion
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) ⟨hsub_ab ℓ hy, hmemQ⟩)))
    refine ⟨⟨⟨x ℓ.castSucc, x ℓ.succ, hlt_ℓ, rfl, (hsub_ab ℓ).trans hsub⟩,
      fun j hj ↦ (hdisj_Q j hj).mono_right subset_union_left⟩,
      fun j hj ↦ (hdisj_Q j hj).mono_right subset_union_right⟩
  · by_contra hy_nrange
    have hgt0 : x 0 < y := hx0 ▸ hy_ab.1
    have hlt_last : y < x (Fin.last n) := hxl ▸ hy_ab.2
    let idxSet : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ x i ≤ y
    have hidx_ne : idxSet.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt0.le⟩⟩
    let i₀ : Fin (n + 1) := idxSet.max' hidx_ne
    have hi₀_le : x i₀ ≤ y := (Finset.mem_filter.mp (idxSet.max'_mem hidx_ne)).2
    have hi₀_lt : x i₀ < y := lt_of_le_of_ne hi₀_le fun heq ↦ hy_nrange ⟨i₀, heq⟩
    have hi₀_ne_last : i₀ ≠ Fin.last n := fun heq ↦ by
      have hxl_lt : x (Fin.last n) < y := by rwa [← heq]
      exact lt_irrefl _ (hxl_lt.trans hlt_last)
    let ℓ : Fin n := ⟨i₀.1, lt_of_le_of_ne (Fin.is_le i₀) fun h ↦ hi₀_ne_last (Fin.ext h)⟩
    have hcast : ℓ.castSucc = i₀ := Fin.ext rfl
    have hy_lt_succ : y < x ℓ.succ := by
      by_contra! hle
      have hmem_s : ℓ.succ ∈ idxSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
      have hmax : ℓ.succ ≤ i₀ := idxSet.le_max' ℓ.succ hmem_s
      rw [← hcast] at hmax
      exact (not_le_of_gt ℓ.castSucc_lt_succ) hmax
    exact hy_not (mem_iUnion.mpr ⟨ℓ, hcast ▸ hi₀_lt, hy_lt_succ⟩)

/-- Property `(S4)` (`paper-ids-bcy.tex:3889–3898`): every open interval `I = (a, b) ⊆ [0, 1)`
admits a finite partition `a = x_0 < x_1 < ... < x_n = b` (`1 ≤ n`) into `k`-stable open
subintervals `(x_{ℓ-1}, x_ℓ)`. -/
theorem exists_kStable_partition {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (k : ℕ)
    {a b : ℝ} (hab : a < b) (hsub : Ioo a b ⊆ Ico 0 1) :
    ∃ (n : ℕ) (_ : 1 ≤ n) (x : Fin (n + 1) → ℝ),
      x 0 = a ∧ x (Fin.last n) = b ∧ StrictMono x ∧
      (∀ ℓ : Fin n, IsKStable P α k (Ioo (x ℓ.castSucc) (x ℓ.succ))) ∧
      Ioo a b \ (⋃ ℓ : Fin n, Ioo (x ℓ.castSucc) (x ℓ.succ)) ⊆ Set.range x := by
  obtain ⟨n, hn, x, hx0, hxl, hmono, hst, hdiff⟩ :=
    exists_kStable_partition_avoiding P α k hab hsub Set.finite_empty
  exact ⟨n, hn, x, hx0, hxl, hmono, fun ℓ ↦ (hst ℓ).1, hdiff⟩

/-- Midpoint `(inf I + sup I) / 2` of a bounded interval `I ⊆ ℝ`. -/
noncomputable def intervalMid (I : Set ℝ) : ℝ := (sInf I + sSup I) / 2

private lemma intervalMid_Ioo {a b : ℝ} (hab : a < b) :
    intervalMid (Ioo a b) = (a + b) / 2 ∧ intervalMid (Ioo a b) ∈ Ioo a b := by
  have hmid : intervalMid (Ioo a b) = (a + b) / 2 := by
    rw [intervalMid, csInf_Ioo hab, csSup_Ioo hab]
  exact ⟨hmid, hmid ▸ ⟨by linarith, by linarith⟩⟩

/-- Single-step sheet mapping `σ_I : M → M` (`paper-ids-bcy.tex:3900–3920`, eq. `(6.18)`). -/
noncomputable def sheetMapStep {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (I : Set ℝ)
    (c : Sq) : Sq :=
  (P.dissipativeEdgeMap α (c, intervalMid I)).1

lemma sheetMapStep_def {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (I : Set ℝ) (c : Sq) :
    sheetMapStep P α I c = (P.dissipativeEdgeMap α (c, intervalMid I)).1 := by rfl

/-- Iterated `k`-step sheet mapping `σ_{k, I} : M → M` (`paper-ids-bcy.tex:3960–3965`), defined as
`σ_{g^{k-1}(I)} ∘ ⋯ ∘ σ_{g(I)} ∘ σ_I`. -/
noncomputable def sheetMap {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) :
    ℕ → Set ℝ → Sq → Sq
  | 0, _, c => c
  | k + 1, I, c => sheetMap P α k (circleRot α '' I) (sheetMapStep P α I c)

@[simp]
lemma sheetMap_zero {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (I : Set ℝ) (c : Sq) :
    sheetMap P α 0 I c = c := by rfl

lemma sheetMap_succ {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (k : ℕ) (I : Set ℝ)
    (c : Sq) :
    sheetMap P α (k + 1) I c = sheetMap P α k (circleRot α '' I) (sheetMapStep P α I c) := by rfl

@[simp]
lemma sheetMap_one {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (I : Set ℝ) (c : Sq) :
    sheetMap P α 1 I c = sheetMapStep P α I c := by rfl

private lemma mem_iff_of_Ioo_disjoint_frontier {u v : ℝ} {S : Set ℝ}
    (hdisj : Disjoint (Ioo u v) (frontier S)) {z₁ z₂ : ℝ}
    (hz₁ : z₁ ∈ Ioo u v) (hz₂ : z₂ ∈ Ioo u v) : z₁ ∈ S ↔ z₂ ∈ S := by
  have hpre : IsPreconnected (Ioo u v) := isPreconnected_Ioo
  have hcov : Ioo u v ⊆ interior S ∪ (closure S)ᶜ := fun z hz ↦ by
    by_cases hzS : z ∈ S
    · exact Or.inl (by_contra fun hni ↦ disjoint_left.mp hdisj hz ⟨subset_closure hzS, hni⟩)
    · exact Or.inr fun hcl ↦ disjoint_left.mp hdisj hz
        ⟨hcl, fun hi ↦ hzS (interior_subset hi)⟩
  have hd_open : Disjoint (Ioo u v ∩ interior S) (Ioo u v ∩ (closure S)ᶜ) :=
    disjoint_left.mpr fun _ h1 h2 ↦ h2.2 (subset_closure (interior_subset h1.2))
  have hiff (w₁ w₂ : ℝ) (hw₁ : w₁ ∈ Ioo u v) (hw₂ : w₂ ∈ Ioo u v) (hm₁ : w₁ ∈ S) : w₂ ∈ S := by
    by_contra hm₂
    have hw₁_int : w₁ ∈ interior S :=
      (hcov hw₁).resolve_right fun hnc ↦ hnc (subset_closure hm₁)
    have hw₂_cmp : w₂ ∈ (closure S)ᶜ :=
      (hcov hw₂).resolve_left fun hi ↦ hm₂ (interior_subset hi)
    obtain ⟨z, hzI, hz_both⟩ := hpre (interior S) (closure S)ᶜ isOpen_interior
      isClosed_closure.isOpen_compl hcov ⟨w₁, hw₁, hw₁_int⟩ ⟨w₂, hw₂, hw₂_cmp⟩
    exact disjoint_left.mp hd_open ⟨hzI, hz_both.1⟩ ⟨hzI, hz_both.2⟩
  exact ⟨hiff z₁ z₂ hz₁ hz₂, hiff z₂ z₁ hz₂ hz₁⟩

/-- Property `(S5)` and equation `(6.18)` (`paper-ids-bcy.tex:3900–3920`): if `I` is `1`-stable,
then `P.dissipativeEdgeMap α (c, y) = (sheetMapStep P α I c, circleRot α y)` for every `c` and
`y ∈ I`. -/
theorem dissipativeEdgeMap_eq_sheetMapStep {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ}
    {I : Set ℝ} (h : IsKStable P α 1 I) (c : Sq) {y : ℝ} (hy : y ∈ I) :
    P.dissipativeEdgeMap α (c, y) = (sheetMapStep P α I c, circleRot α y) := by
  rcases h.1 with ⟨a, b, hab, rfl, _⟩
  have hmid := (intervalMid_Ioo hab).2
  have h0_not : (0 : ℝ) ∉ circleRot α '' Ioo a b := fun h0 ↦
    disjoint_left.mp (h.2 1 le_rfl) (by simpa using h0) (mem_insert 0 _)
  obtain ⟨hval, himg, _⟩ := circleRot_image_Ioo_of_zero_notMem α hab h0_not
  have hfl_y := (hval y hy).1
  have hfl_m := (hval (intervalMid (Ioo a b)) hmid).1
  have hdisj_fr : Disjoint (Ioo (a + (α - (⌊(a + b) / 2 + α⌋ : ℝ)))
      (b + (α - (⌊(a + b) / 2 + α⌋ : ℝ)))) (frontier P.barrierSet) := by
    rw [← himg]
    exact (h.2 1 le_rfl).mono_right (subset_insert 0 _)
  have hy_img : circleRot α y ∈ Ioo (a + (α - (⌊(a + b) / 2 + α⌋ : ℝ)))
      (b + (α - (⌊(a + b) / 2 + α⌋ : ℝ))) := himg ▸ mem_image_of_mem _ hy
  have hm_img : circleRot α (intervalMid (Ioo a b)) ∈ Ioo (a + (α - (⌊(a + b) / 2 + α⌋ : ℝ)))
      (b + (α - (⌊(a + b) / 2 + α⌋ : ℝ))) := himg ▸ mem_image_of_mem _ hmid
  have hbar_iff := mem_iff_of_Ioo_disjoint_frontier hdisj_fr hy_img hm_img
  rw [sheetMapStep_def, DissipativeSystem.dissipativeEdgeMap_def, edgeMapWith_def,
    edgeMapWith_def, hfl_y, hfl_m, ← circleRot_def α y, ← circleRot_def α (intervalMid (Ioo a b))]
  refine Prod.ext ?_ rfl
  classical
  simp only [DissipativeSystem.edgeTarget_def, hbar_iff]

/-- Pointwise form of equation `(6.20)` and the Remark (`paper-ids-bcy.tex:3971–3985`): if `I` is
`k`-stable, then `(P.dissipativeEdgeMap α)^[k] (c, y) = (sheetMap P α k I c, (circleRot α)^[k] y)`
for every `c` and every `y ∈ I`. -/
theorem dissipativeEdgeMap_iterate_eq_sheetMap {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ}
    {k : ℕ} {I : Set ℝ} (h : IsKStable P α k I) (c : Sq) {y : ℝ} (hy : y ∈ I) :
    (P.dissipativeEdgeMap α)^[k] (c, y) = (sheetMap P α k I c, (circleRot α)^[k] y) := by
  induction k generalizing I c y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      dissipativeEdgeMap_eq_sheetMapStep (h.of_le (Nat.succ_pos k)) c hy,
      sheetMap_succ, ih (h.circleRot_image (Nat.succ_pos k)) _ (mem_image_of_mem _ hy)]

/-- Set-image form of equation `(6.20)` (`paper-ids-bcy.tex:3971–3975`): for `k`-stable `I` and
every sheet `c`, `f^k({c} × I) = {σ_{k, I}(c)} × g^k(I)`. -/
theorem dissipativeEdgeMap_iterate_image_eq_sheetMap {Sq : Type*} {P : DissipativeSystem Sq}
    {α : ℝ} {k : ℕ} {I : Set ℝ} (h : IsKStable P α k I) (c : Sq) :
    (P.dissipativeEdgeMap α)^[k] '' ({c} ×ˢ I) =
      {sheetMap P α k I c} ×ˢ ((circleRot α)^[k] '' I) := by
  ext ⟨c', z⟩
  simp only [mem_image, mem_prod, mem_singleton_iff, Prod.exists]
  refine ⟨fun ⟨_, y, ⟨rfl, hy⟩, heq⟩ ↦ ?_, fun ⟨hc', y, hy, hz⟩ ↦ ?_⟩
  · rw [dissipativeEdgeMap_iterate_eq_sheetMap h c hy] at heq
    exact ⟨(Prod.ext_iff.mp heq).1.symm, y, hy, (Prod.ext_iff.mp heq).2⟩
  · exact ⟨c, y, ⟨rfl, hy⟩, by
      rw [dissipativeEdgeMap_iterate_eq_sheetMap h c hy, hc', hz]⟩

/-- Subset invariance of `sheetMap`: if `I' ⊆ I` are both `k`-stable, then
`sheetMap P α k I' = sheetMap P α k I`. -/
lemma sheetMap_eq_of_subset {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ} {k : ℕ} {I' I : Set ℝ}
    (h' : IsKStable P α k I') (h : IsKStable P α k I) (hsub : I' ⊆ I) :
    sheetMap P α k I' = sheetMap P α k I := by
  obtain ⟨y₀, hy₀⟩ := h'.nonempty
  funext c
  have e₁ := congrArg Prod.fst (dissipativeEdgeMap_iterate_eq_sheetMap h' c hy₀)
  have e₂ := congrArg Prod.fst (dissipativeEdgeMap_iterate_eq_sheetMap h c (hsub hy₀))
  dsimp only at e₁ e₂
  exact e₁.symm.trans e₂

/-- Composition law `σ_{k₁ + k₂, I} = σ_{k₂, g^{k₁}(I)} ∘ σ_{k₁, I}` (`paper-ids-bcy.tex:4244`). -/
lemma sheetMap_add {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ} {k₁ k₂ : ℕ} {I : Set ℝ}
    (h : IsKStable P α (k₁ + k₂) I) (c : Sq) :
    sheetMap P α (k₁ + k₂) I c =
      sheetMap P α k₂ ((circleRot α)^[k₁] '' I) (sheetMap P α k₁ I c) := by
  obtain ⟨y₀, hy₀⟩ := h.nonempty
  have hk₁ : IsKStable P α k₁ I := h.of_le (Nat.le_add_right k₁ k₂)
  have hk₂ : IsKStable P α k₂ ((circleRot α)^[k₁] '' I) := by
    obtain ⟨a', b', hab', himg, hsub'⟩ := h.iterate_eq_Ioo (Nat.le_add_right k₁ k₂)
    refine ⟨⟨a', b', hab', himg, himg ▸ hsub'.trans Ioo_subset_Ico_self⟩, fun j hj ↦ ?_⟩
    rw [← image_comp, ← Function.iterate_add]
    exact h.2 (j + k₁) (by omega)
  have e₁ := dissipativeEdgeMap_iterate_eq_sheetMap h c hy₀
  have e₂ : (P.dissipativeEdgeMap α)^[k₁ + k₂] (c, y₀) =
      (sheetMap P α k₂ ((circleRot α)^[k₁] '' I) (sheetMap P α k₁ I c),
       (circleRot α)^[k₂] ((circleRot α)^[k₁] y₀)) := by
    rw [add_comm k₁ k₂, Function.iterate_add_apply,
      dissipativeEdgeMap_iterate_eq_sheetMap hk₁ c hy₀,
      dissipativeEdgeMap_iterate_eq_sheetMap hk₂ _ (mem_image_of_mem _ hy₀)]
  rw [e₁] at e₂
  exact (Prod.ext_iff.mp e₂).1

end StableIntervals

section ClearIntervals

/-- An open interval `I = (a, b) ⊆ [0, 1)` is `k`-clear (`paper-ids-bcy.tex:3987–3996`) if `I` is
`k`-stable and `I, g(I), ..., g^k(I)` are pairwise disjoint. -/
def IsKClear {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (k : ℕ) (I : Set ℝ) : Prop :=
  IsKStable P α k I ∧
    Pairwise fun i j : Fin (k + 1) ↦
      Disjoint ((circleRot α)^[i.1] '' I) ((circleRot α)^[j.1] '' I)

lemma isKClear_def {Sq : Type*} (P : DissipativeSystem Sq) (α : ℝ) (k : ℕ) (I : Set ℝ) :
    IsKClear P α k I ↔
      IsKStable P α k I ∧
        Pairwise fun i j : Fin (k + 1) ↦
          Disjoint ((circleRot α)^[i.1] '' I) ((circleRot α)^[j.1] '' I) := by rfl

/-- Property `(C1)` (`paper-ids-bcy.tex:3999–4012`): for irrational `α`, every `k`-stable interval
`I` contains a `k`-clear open subinterval `I' ⊆ I` (with identical `sheetMap`). -/
theorem exists_kClear_subset {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ} (hα : Irrational α)
    {k : ℕ} {I : Set ℝ} (h : IsKStable P α k I) :
    ∃ I' : Set ℝ, I' ⊆ I ∧ IsKClear P α k I' ∧ sheetMap P α k I' = sheetMap P α k I := by
  classical
  rcases h.1 with ⟨a, b, hab, rfl, _⟩
  let x₀ : ℝ := (a + b) / 2
  have hx₀ : x₀ ∈ Ioo a b := ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
  have hx₀_Ico : x₀ ∈ Ico 0 1 := h.subset_Ico hx₀
  by_cases hk0 : k = 0
  · subst hk0
    exact ⟨Ioo a b, Subset.rfl, ⟨h, fun i j hij ↦ (hij (Fin.ext (by omega))).elim⟩, rfl⟩
  · let Pairs : Finset (Fin (k + 1) × Fin (k + 1)) :=
      (Finset.univ ×ˢ Finset.univ).filter fun p ↦ p.1 ≠ p.2
    have hPairs_ne : Pairs.Nonempty := ⟨(0, ⟨1, by omega⟩),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
        fun heq ↦ by simp [Fin.ext_iff] at heq⟩⟩
    let gapFn (p : Fin (k + 1) × Fin (k + 1)) : ℝ :=
      |(circleRot α)^[p.1.1] x₀ - (circleRot α)^[p.2.1] x₀|
    have hdist_pos : ∀ p ∈ Pairs, 0 < gapFn p := fun p hp ↦ by
      have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      refine abs_sub_pos.mpr fun heq ↦ hne (Fin.ext ?_)
      by_contra hij
      have hm_ne : ((p.1.1 : ℤ) - (p.2.1 : ℤ)) ≠ 0 := by omega
      rw [circleRot_iterate_eq_fract α p.1.1 hx₀_Ico,
        circleRot_iterate_eq_fract α p.2.1 hx₀_Ico] at heq
      have hlin : (((p.1.1 : ℤ) - (p.2.1 : ℤ)) : ℝ) * α =
          ((⌊x₀ + (p.1.1 : ℝ) * α⌋ - ⌊x₀ + (p.2.1 : ℝ) * α⌋ : ℤ) : ℝ) := by
        rw [Int.fract, Int.fract] at heq
        push_cast
        linarith
      let q_rat : ℚ :=
        ((⌊x₀ + (p.1.1 : ℝ) * α⌋ - ⌊x₀ + (p.2.1 : ℝ) * α⌋ : ℤ) : ℚ) /
          (((p.1.1 : ℤ) - (p.2.1 : ℤ)) : ℚ)
      have hrat : α = (q_rat : ℝ) := by
        have hnz : (((p.1.1 : ℤ) - (p.2.1 : ℤ)) : ℝ) ≠ 0 := by exact_mod_cast hm_ne
        dsimp only [q_rat]
        push_cast
        exact eq_div_of_mul_eq hnz (by simpa [mul_comm] using hlin)
      exact hα.ne_rat q_rat hrat
    let r : ℝ := Pairs.inf' hPairs_ne gapFn
    have hr_pos : 0 < r := (Finset.lt_inf'_iff hPairs_ne).mpr hdist_pos
    let r' : ℝ := min ((b - a) / 4) (r / 3)
    have hr'_pos : 0 < r' := lt_min (by linarith) (by positivity)
    let I' : Set ℝ := Ioo (x₀ - r') (x₀ + r')
    have hI'_sub : I' ⊆ Ioo a b := fun y hy ↦
      ⟨by dsimp only [I', x₀] at hy; linarith [hy.1, min_le_left ((b - a) / 4) (r / 3)],
       by dsimp only [I', x₀] at hy; linarith [hy.2, min_le_left ((b - a) / 4) (r / 3)]⟩
    have hI'_st : IsKStable P α k I' := h.mono_Ioo (by linarith) hI'_sub
    refine ⟨I', hI'_sub, ⟨hI'_st, fun i j hij ↦ disjoint_left.mpr ?_⟩,
      sheetMap_eq_of_subset hI'_st h hI'_sub⟩
    rintro z ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, heq⟩
    obtain ⟨δ₁, hval₁, _, _⟩ := h.iterate_rigid_translation hab i.1 (Fin.is_le i)
    obtain ⟨δ₂, hval₂, _, _⟩ := h.iterate_rigid_translation hab j.1 (Fin.is_le j)
    have hr_le : r ≤ gapFn (i, j) :=
      Finset.inf'_le gapFn (Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ i, Finset.mem_univ j⟩, hij⟩)
    dsimp only [gapFn] at hr_le
    rw [hval₁ x₀ hx₀, hval₂ x₀ hx₀] at hr_le
    rw [hval₁ y₁ (hI'_sub hy₁), hval₂ y₂ (hI'_sub hy₂)] at heq
    have hd1 : |y₁ - x₀| < r / 3 := abs_sub_lt_iff.mpr
      ⟨by linarith [hy₁.2, min_le_right ((b - a) / 4) (r / 3)],
       by linarith [hy₁.1, min_le_right ((b - a) / 4) (r / 3)]⟩
    have hd2 : |y₂ - x₀| < r / 3 := abs_sub_lt_iff.mpr
      ⟨by linarith [hy₂.2, min_le_right ((b - a) / 4) (r / 3)],
       by linarith [hy₂.1, min_le_right ((b - a) / 4) (r / 3)]⟩
    have hdiff_eq : (x₀ + δ₁) - (x₀ + δ₂) = (x₀ - y₁) + (y₂ - x₀) := by linarith [heq]
    have htri : |(x₀ + δ₁) - (x₀ + δ₂)| ≤ |y₁ - x₀| + |y₂ - x₀| := by
      rw [hdiff_eq, ← abs_neg (y₁ - x₀), neg_sub]
      exact abs_add_le _ _
    linarith

/-- Property `(C2)` and equation `(6.21)` (`paper-ids-bcy.tex:4013–4043`): if `I` is `k`-clear and
`c' ∉ Set.range (sheetMap P α k I)`, then for every `c` and every `j : ℕ`,
`f^j({c} × I) ∩ ({c'} × g^k(I)) = ∅`. -/
theorem disjoint_iterate_of_not_mem_range_sheetMap {Sq : Type*} {P : DissipativeSystem Sq} {α : ℝ}
    {k : ℕ} {I : Set ℝ} (h : IsKClear P α k I) {c' : Sq}
    (hc' : c' ∉ Set.range (sheetMap P α k I)) (c : Sq) (j : ℕ) :
    Disjoint ((P.dissipativeEdgeMap α)^[j] '' ({c} ×ˢ I))
      ({c'} ×ˢ ((circleRot α)^[k] '' I)) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨⟨c₁, y⟩, ⟨hc₁, hyI⟩, rfl⟩ ⟨hc'_eq, hk_mem⟩
  dsimp only at hc₁ hyI
  rw [mem_singleton_iff.mp hc₁] at hc'_eq hk_mem
  replace hc'_eq : ((P.dissipativeEdgeMap α)^[j] (c, y)).1 = c' := mem_singleton_iff.mp hc'_eq
  have hsnd : (circleRot α)^[j] y ∈ (circleRot α)^[k] '' I := by
    rwa [← dissipativeEdgeMap_iterate_snd_eq P α j (c, y)]
  have hk_le_j : k ≤ j := by
    by_contra! hlt
    have hij : (⟨j, by omega⟩ : Fin (k + 1)) ≠ ⟨k, Nat.lt_succ_self k⟩ := by
      simp [Fin.ext_iff, hlt.ne]
    exact disjoint_left.mp (h.2 hij) (mem_image_of_mem _ hyI) hsnd
  let q₃ := (P.dissipativeEdgeMap α)^[j - k] (c, y)
  have hq₃_eq : (P.dissipativeEdgeMap α)^[k] q₃ = (P.dissipativeEdgeMap α)^[j] (c, y) := by
    dsimp only [q₃]
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hk_le_j]
  obtain ⟨z, hzI, hz_eq⟩ := hk_mem
  have hq₃_snd_Ico : q₃.2 ∈ Ico 0 1 :=
    dissipativeEdgeMap_iterate_snd_mem_Ico P α (j - k) (h.1.subset_Ico hyI)
  have hq₃_rot : (circleRot α)^[k] q₃.2 = (circleRot α)^[k] z := by
    rw [← dissipativeEdgeMap_iterate_snd_eq P α k q₃, hq₃_eq]; exact hz_eq.symm
  have hq₃_mem : q₃.2 ∈ I := by
    rwa [circleRot_iterate_injOn_Ico α k hq₃_snd_Ico (h.1.subset_Ico hzI) hq₃_rot]
  have hstep := dissipativeEdgeMap_iterate_eq_sheetMap h.1 q₃.1 hq₃_mem
  rw [Prod.eta, hq₃_eq] at hstep
  exact hc' ⟨q₃.1, (congrArg Prod.fst hstep).symm.trans hc'_eq⟩

/-- Property `(C3)` (`paper-ids-bcy.tex:4045–4072`): if `I` is `k`-clear,
`c₁ ∈ Set.range (sheetMap P α k I)`, and `c₂ ∉ Set.range (sheetMap P α k I)`, then for every
`j : ℕ`, `f^j({c₁} × g^k(I)) ∩ ({c₂} × g^k(I)) = ∅`. -/
theorem disjoint_iterate_image_of_mem_not_mem_range_sheetMap {Sq : Type*}
    {P : DissipativeSystem Sq} {α : ℝ} {k : ℕ} {I : Set ℝ} (h : IsKClear P α k I) {c₁ c₂ : Sq}
    (hc₁ : c₁ ∈ Set.range (sheetMap P α k I)) (hc₂ : c₂ ∉ Set.range (sheetMap P α k I))
    (j : ℕ) :
    Disjoint ((P.dissipativeEdgeMap α)^[j] '' ({c₁} ×ˢ ((circleRot α)^[k] '' I)))
      ({c₂} ×ˢ ((circleRot α)^[k] '' I)) := by
  obtain ⟨c₀, rfl⟩ := hc₁
  rw [← dissipativeEdgeMap_iterate_image_eq_sheetMap h.1 c₀, ← image_comp,
    ← Function.iterate_add]
  exact disjoint_iterate_of_not_mem_range_sheetMap h hc₂ c₀ (j + k)

end ClearIntervals

end Papers.arxiv_2404_00078
