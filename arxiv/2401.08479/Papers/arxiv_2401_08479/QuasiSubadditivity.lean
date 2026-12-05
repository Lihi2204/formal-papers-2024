module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maik Gröger, Sascha Troscheit, "On
   continuum real trees of circle maps and their graphs", arXiv:2401.08479,
   https://arxiv.org/abs/2401.08479. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08479.VariationContent

/-!
# Quasi-Subadditivity of $(p, r)$-Variation and Upper Variation Content

Formalizes the Section 4 quasi-subadditivity remark (`ContinuumTreeDuals.tex`, lines 1154–1169,
eq. `\eqref{eq:quasinorm}`) from Gröger and Troscheit (*On continuum real trees of circle maps and
their graphs*, `arXiv:2401.08479`) under standard Lean axioms.

Because finite-scale quasi-subadditivity fails at scale $r / 2$ for every fixed constant (see
`ErrataWitnesses.lean`), this module establishes the sharp repaired $4^p$ bounds at scale $r / 4$
and the resulting relaxed triangle inequality for upper variation content on both `[0, 1]` and
`UnitAddCircle`:

- `discretisedPVariationOn_add_le`, `upperVariationContentOn_add_le`: interval versions on
  `[0, 1]`.
- `discretisedPVariation_add_le`, `upperVariationContent_add_le`: circle-map versions on
  `C(UnitAddCircle, ℝ)`.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2401_08479

/-! ### 1. Discretised $(p, r)$-Variation Quasi-Subadditivity on `[0, 1]` and `UnitAddCircle` -/

/-- Quasi-subadditivity of $(p, r)$-variation on `[0, 1]` (`ContinuumTreeDuals.tex`,
lines 1154–1169): for continuous `g₁, g₂` on `[0, 1]`, `1 ≤ p`, and `0 < r`,
$V_r^p(g_1 + g_2) \le 4^p (V_{r/4}^p(g_1) + V_{r/4}^p(g_2))$. -/
theorem discretisedPVariationOn_add_le {p r : ℝ} (hp : 1 ≤ p) (hr : 0 < r) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Icc 0 1)) (hg₂ : ContinuousOn g₂ (Icc 0 1)) :
    discretisedPVariationOn p r (g₁ + g₂) ≤
      4 ^ p * (discretisedPVariationOn p (r / 4) g₁ + discretisedPVariationOn p (r / 4) g₂) := by
  have hcont_sum : ContinuousOn (g₁ + g₂) (Icc 0 1) := hg₁.add hg₂
  have hex := hasDiscretisedStepPartition_iff.mp
    (exists_hasDiscretisedStepPartition_of_continuousOn hr hcont_sum)
  set n := discretisedStepCount r (g₁ + g₂)
  obtain ⟨x, hx_mono, hx_step⟩ := hex
  let S₁ := (Finset.univ : Finset (Fin n)).filter fun i ↦
    r / 2 ≤ |g₁ (x i.succ).1 - g₁ (x i.castSucc).1|
  let S₂ := (Finset.univ : Finset (Fin n)).filter fun i ↦
    r / 2 ≤ |g₂ (x i.succ).1 - g₂ (x i.castSucc).1|
  have hunion : (Finset.univ : Finset (Fin n)) ⊆ S₁ ∪ S₂ := by
    intro i _
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    have hstep := hx_step i
    simp only [Pi.add_apply] at hstep
    have htri : r ≤ |g₁ (x i.succ).1 - g₁ (x i.castSucc).1| +
        |g₂ (x i.succ).1 - g₂ (x i.castSucc).1| := by
      have heq : (g₁ (x i.succ).1 + g₂ (x i.succ).1) - (g₁ (x i.castSucc).1 + g₂ (x i.castSucc).1) =
          (g₁ (x i.succ).1 - g₁ (x i.castSucc).1) + (g₂ (x i.succ).1 - g₂ (x i.castSucc).1) := by
        ring
      rw [← hstep, heq]
      exact abs_add_le _ _
    by_cases h1 : r / 2 ≤ |g₁ (x i.succ).1 - g₁ (x i.castSucc).1|
    · exact Or.inl ⟨Finset.mem_univ i, h1⟩
    · push Not at h1
      exact Or.inr ⟨Finset.mem_univ i, by linarith⟩
  have hcard_le : n ≤ S₁.card + S₂.card := by
    calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
      _ ≤ (S₁ ∪ S₂).card := Finset.card_le_card hunion
      _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
  have hbound_S : ∀ (g : ℝ → ℝ) (hg : ContinuousOn g (Icc 0 1)),
      ((Finset.univ : Finset (Fin n)).filter fun i ↦
        r / 2 ≤ |g (x i.succ).1 - g (x i.castSucc).1|).card ≤
      discretisedStepCount (r / 4) g := by
    intro g hg
    let S := (Finset.univ : Finset (Fin n)).filter fun i ↦
      r / 2 ≤ |g (x i.succ).1 - g (x i.castSucc).1|
    let e : Fin S.card ↪o Fin n := S.orderEmbOfFin rfl
    have he_var : ∀ j : Fin S.card, r / 2 ≤ |g (x (e j).succ).1 - g (x (e j).castSucc).1| :=
      fun j ↦ (Finset.mem_filter.mp (S.orderEmbOfFin_mem rfl j)).2
    have hpart := exists_exact_half_step_of_disjoint_intervals hg (half_pos hr)
      (fun j ↦ x (e j).castSucc) (fun j ↦ x (e j).succ)
      (fun j ↦ Subtype.coe_le_coe.mpr (hx_mono.monotone (Fin.castSucc_le_succ _)))
      (fun j hj ↦ by
        have hlt : e j < e ⟨j.1 + 1, hj⟩ := e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))
        exact Subtype.coe_le_coe.mpr (hx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)))
      he_var
    rw [show r / 4 = (r / 2) / 2 by ring]
    exact hpart.le_discretisedStepCount (half_pos (half_pos hr)) hg
  have hn_bound : n ≤ discretisedStepCount (r / 4) g₁ + discretisedStepCount (r / 4) g₂ :=
    hcard_le.trans (Nat.add_le_add (hbound_S g₁ hg₁) (hbound_S g₂ hg₂))
  have hr_eq : r ^ p = 4 ^ p * (r / 4) ^ p := by
    calc r ^ p = (4 * (r / 4)) ^ p := by ring_nf
      _ = 4 ^ p * (r / 4) ^ p := Real.mul_rpow (by norm_num) (by positivity)
  rw [discretisedPVariationOn_def, discretisedPVariationOn_def, discretisedPVariationOn_def]
  have hp_nonneg : 0 ≤ p := zero_le_one.trans hp
  calc (n : ℝ) * r ^ p
      ≤ ((discretisedStepCount (r / 4) g₁ + discretisedStepCount (r / 4) g₂ : ℕ) : ℝ) *
          (4 ^ p * (r / 4) ^ p) := by
        rw [hr_eq]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn_bound) (by positivity)
    _ = 4 ^ p * ((discretisedStepCount (r / 4) g₁ : ℝ) * (r / 4) ^ p +
          (discretisedStepCount (r / 4) g₂ : ℝ) * (r / 4) ^ p) := by
        push_cast
        ring

private lemma card_circleShift_filter_le_discretisedStepCount_quarter
    (f : C(UnitAddCircle, ℝ)) (a₀ : UnitAddCircle) {r : ℝ} (hr : 0 < r)
    {n : ℕ} {x : Fin (n + 1) → Icc (0 : ℝ) 1} (hx_mono : StrictMono x) :
    ((Finset.univ : Finset (Fin n)).filter fun i ↦
        r / 2 ≤ |f (a₀ + ((x i.succ).1 : UnitAddCircle)) -
          f (a₀ + ((x i.castSucc).1 : UnitAddCircle))|).card ≤
      discretisedStepCount (r / 4) (circleExcursion f) := by
  classical
  let g := circleExcursion f
  have hg := isExcursion_circleExcursion f
  obtain ⟨δ, hδ, hδ_eq⟩ := AddCircle.eq_coe_Ico (p := (1 : ℝ)) (a₀ - circleMinPoint f)
  have hshift_eq : ∀ t : ℝ, f (a₀ + (t : UnitAddCircle)) - f (circleMinPoint f) = g (δ + t) := by
    intro t
    have hadd : circleMinPoint f + ((δ + t : ℝ) : UnitAddCircle) = a₀ + (t : UnitAddCircle) := by
      rw [AddCircle.coe_add, hδ_eq]; abel
    simp only [g, circleExcursion_def, hadd]
  have hdiff_eq : ∀ s t : ℝ,
      f (a₀ + (t : UnitAddCircle)) - f (a₀ + (s : UnitAddCircle)) = g (δ + t) - g (δ + s) := by
    intro s t; linarith [hshift_eq t, hshift_eq s]
  have hper_sub : ∀ t : ℝ, g (δ + t - 1) = g (δ + t) := fun t ↦ by
    have hp := circleExcursion_periodic f (δ + t - 1)
    dsimp [g] at hp ⊢
    simpa [sub_add_cancel] using hp.symm
  let S := (Finset.univ : Finset (Fin n)).filter fun i ↦
    r / 2 ≤ |f (a₀ + ((x i.succ).1 : UnitAddCircle)) -
      f (a₀ + ((x i.castSucc).1 : UnitAddCircle))|
  let a₀f : Fin n → Icc (0 : ℝ) 1 := fun i ↦
    if h1 : (x i.succ).1 ≤ 1 - δ then
      ⟨δ + (x i.castSucc).1, by linarith [hδ.1, (x i.castSucc).2.1],
        by linarith [Subtype.coe_le_coe.mpr (hx_mono.monotone (Fin.castSucc_le_succ i))]⟩
    else if h2 : 1 - δ ≤ (x i.castSucc).1 then
      ⟨δ + (x i.castSucc).1 - 1, by linarith, by linarith [hδ.2, (x i.castSucc).2.2]⟩
    else if _ : r / 2 ≤ g (δ + (x i.succ).1 - 1) then
      ⟨0, left_mem_Icc.mpr zero_le_one⟩
    else
      ⟨δ + (x i.castSucc).1, by linarith [hδ.1, (x i.castSucc).2.1], by linarith⟩
  let b₀f : Fin n → Icc (0 : ℝ) 1 := fun i ↦
    if h1 : (x i.succ).1 ≤ 1 - δ then
      ⟨δ + (x i.succ).1, by linarith [hδ.1, (x i.succ).2.1], by linarith⟩
    else if h2 : 1 - δ ≤ (x i.castSucc).1 then
      ⟨δ + (x i.succ).1 - 1,
        by linarith [Subtype.coe_le_coe.mpr (hx_mono.monotone (Fin.castSucc_le_succ i))],
        by linarith [hδ.2, (x i.succ).2.2]⟩
    else if _ : r / 2 ≤ g (δ + (x i.succ).1 - 1) then
      ⟨δ + (x i.succ).1 - 1, by linarith, by linarith [hδ.2, (x i.succ).2.2]⟩
    else
      ⟨1, right_mem_Icc.mpr zero_le_one⟩
  have hab_lt : ∀ i : Fin n, (a₀f i).1 < (b₀f i).1 := fun i ↦ by
    have hxi : (x i.castSucc).1 < (x i.succ).1 := hx_mono Fin.castSucc_lt_succ
    dsimp only [a₀f, b₀f]
    split_ifs <;> linarith
  have hdisj : ∀ i j : Fin n, i < j →
      (b₀f i).1 ≤ (a₀f j).1 ∨ (b₀f j).1 ≤ (a₀f i).1 := fun i j hij ↦ by
    have hij_x : (x i.succ).1 ≤ (x j.castSucc).1 :=
      Subtype.coe_le_coe.mpr (hx_mono.monotone (Fin.succ_le_castSucc_iff.mpr hij))
    have hxi : (x i.castSucc).1 < (x i.succ).1 := hx_mono Fin.castSucc_lt_succ
    have hxj : (x j.castSucc).1 < (x j.succ).1 := hx_mono Fin.castSucc_lt_succ
    have hxi0 := (x i.castSucc).2.1
    have hxj1 := (x j.succ).2.2
    dsimp only [a₀f, b₀f]
    split_ifs with hi1 hj1 hj2 hj1 hj2 hj3 hj1 hj2 hj3 <;>
      first | (left; linarith) | (right; linarith)
  have hvar : ∀ i ∈ S, r / 2 ≤ |g (b₀f i).1 - g (a₀f i).1| := fun i hi ↦ by
    have hS_i := (Finset.mem_filter.mp hi).2
    rw [hdiff_eq] at hS_i
    dsimp only [a₀f, b₀f]
    split_ifs with h1 h2 h3
    · exact hS_i
    · rw [hper_sub, hper_sub]; exact hS_i
    · dsimp only [g]
      rw [hg.zero_eq, sub_zero,
        abs_of_nonneg (hg.nonneg ⟨by linarith, by linarith [hδ.2, (x i.succ).2.2]⟩)]
      exact h3
    · have hgu_nonneg : 0 ≤ g (δ + (x i.castSucc).1) :=
        hg.nonneg ⟨by linarith [hδ.1, (x i.castSucc).2.1], by linarith⟩
      have hgv_nonneg : 0 ≤ g (δ + (x i.succ).1 - 1) :=
        hg.nonneg ⟨by linarith, by linarith [hδ.2, (x i.succ).2.2]⟩
      rw [hper_sub] at h3
      have hgv_eq : g (δ + (x i.succ).1 - 1) = g (δ + (x i.succ).1) := hper_sub _
      have hmax : |g (δ + (x i.succ).1) - g (δ + (x i.castSucc).1)| ≤
          max (g (δ + (x i.succ).1)) (g (δ + (x i.castSucc).1)) := by
        rcases le_total (g (δ + (x i.castSucc).1)) (g (δ + (x i.succ).1)) with hle | hle
        · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
          exact (sub_le_self _ hgu_nonneg).trans (le_max_left _ _)
        · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
          exact le_trans (by linarith [hgv_eq ▸ hgv_nonneg]) (le_max_right _ _)
      have hgu_ge : r / 2 ≤ g (δ + (x i.castSucc).1) := by
        rcases le_max_iff.mp (hS_i.trans hmax) with hgv | hgu
        · exact absurd hgv (hgv_eq ▸ h3)
        · exact hgu
      dsimp only [g]
      rw [hg.one_eq, zero_sub, abs_neg, abs_of_nonneg hgu_nonneg]
      exact hgu_ge
  have ha_inj : Set.InjOn (fun i ↦ (a₀f i).1) (S : Set (Fin n)) := fun i _ j _ heq ↦ by
    dsimp only at heq
    rcases lt_trichotomy i j with hij | rfl | hji
    · rcases hdisj i j hij with hle | hle <;> linarith [hab_lt i, hab_lt j]
    · rfl
    · rcases hdisj j i hji with hle | hle <;> linarith [hab_lt i, hab_lt j]
  let X : Finset ℝ := S.image (fun i ↦ (a₀f i).1)
  have hX_card : X.card = S.card := Finset.card_image_of_injOn ha_inj
  let e : Fin S.card ↪o ℝ := X.orderEmbOfFin hX_card
  have hmem_e : ∀ j : Fin S.card, ∃ i ∈ S, (a₀f i).1 = e j := fun j ↦
    Finset.mem_image.mp (X.orderEmbOfFin_mem hX_card j)
  let idx : Fin S.card → Fin n := fun j ↦ (hmem_e j).choose
  have hidx_mem : ∀ j : Fin S.card, idx j ∈ S := fun j ↦ (hmem_e j).choose_spec.1
  have hidx_eq : ∀ j : Fin S.card, (a₀f (idx j)).1 = e j := fun j ↦ (hmem_e j).choose_spec.2
  have hpart := exists_exact_half_step_of_disjoint_intervals hg.continuousOn (half_pos hr)
    (fun j ↦ a₀f (idx j)) (fun j ↦ b₀f (idx j)) (fun j ↦ (hab_lt (idx j)).le)
    (fun j hj ↦ by
      let j' : Fin S.card := ⟨j.1 + 1, hj⟩
      have he_lt : (a₀f (idx j)).1 < (a₀f (idx j')).1 := by
        rw [hidx_eq j, hidx_eq j']
        exact e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))
      have hne : idx j ≠ idx j' := fun heq ↦ he_lt.ne (congrArg (fun k ↦ (a₀f k).1) heq)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rcases hdisj (idx j) (idx j') hlt with hle | hle
        · exact hle
        · exact absurd ((hab_lt (idx j')).trans_le hle) he_lt.asymm
      · rcases hdisj (idx j') (idx j) hgt with hle | hle
        · exact absurd ((hab_lt (idx j')).trans_le hle) he_lt.asymm
        · exact hle)
    fun j ↦ hvar (idx j) (hidx_mem j)
  rw [show r / 4 = (r / 2) / 2 by ring]
  exact hpart.le_discretisedStepCount (half_pos (half_pos hr)) hg.continuousOn

/-- Quasi-subadditivity of circle $(p, r)$-variation (`ContinuumTreeDuals.tex`, lines 1154–1169):
for continuous circle maps `f₁, f₂ : C(UnitAddCircle, ℝ)`, `1 ≤ p`, and `0 < r`,
$V_r^p(f_1 + f_2) \le 4^p (V_{r/4}^p(f_1) + V_{r/4}^p(f_2))$. -/
theorem discretisedPVariation_add_le {p r : ℝ} (hp : 1 ≤ p) (hr : 0 < r)
    (f₁ f₂ : C(UnitAddCircle, ℝ)) :
    discretisedPVariation p r (f₁ + f₂) ≤
      4 ^ p * (discretisedPVariation p (r / 4) f₁ + discretisedPVariation p (r / 4) f₂) := by
  have hcont := (isExcursion_circleExcursion (f₁ + f₂)).continuousOn
  set n := discretisedStepCount r (circleExcursion (f₁ + f₂))
  obtain ⟨x, hx_mono, hx_step⟩ := hasDiscretisedStepPartition_iff.mp
    (exists_hasDiscretisedStepPartition_of_continuousOn hr hcont)
  let a₀ := circleMinPoint (f₁ + f₂)
  let S₁ := (Finset.univ : Finset (Fin n)).filter fun i ↦
    r / 2 ≤ |f₁ (a₀ + ((x i.succ).1 : UnitAddCircle)) -
      f₁ (a₀ + ((x i.castSucc).1 : UnitAddCircle))|
  let S₂ := (Finset.univ : Finset (Fin n)).filter fun i ↦
    r / 2 ≤ |f₂ (a₀ + ((x i.succ).1 : UnitAddCircle)) -
      f₂ (a₀ + ((x i.castSucc).1 : UnitAddCircle))|
  have hunion : (Finset.univ : Finset (Fin n)) ⊆ S₁ ∪ S₂ := fun i _ ↦ by
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    have hstep := hx_step i
    have hdiff : circleExcursion (f₁ + f₂) (x i.succ).1 -
        circleExcursion (f₁ + f₂) (x i.castSucc).1 =
        (f₁ (a₀ + ((x i.succ).1 : UnitAddCircle)) -
          f₁ (a₀ + ((x i.castSucc).1 : UnitAddCircle))) +
        (f₂ (a₀ + ((x i.succ).1 : UnitAddCircle)) -
          f₂ (a₀ + ((x i.castSucc).1 : UnitAddCircle))) := by
      simp only [circleExcursion_def, a₀, ContinuousMap.add_apply]; ring
    have htri : r ≤
        |f₁ (a₀ + ((x i.succ).1 : UnitAddCircle)) -
          f₁ (a₀ + ((x i.castSucc).1 : UnitAddCircle))| +
        |f₂ (a₀ + ((x i.succ).1 : UnitAddCircle)) -
          f₂ (a₀ + ((x i.castSucc).1 : UnitAddCircle))| := by
      rw [← hstep, hdiff]
      exact abs_add_le _ _
    by_cases h1 : r / 2 ≤ |f₁ (a₀ + ((x i.succ).1 : UnitAddCircle)) -
        f₁ (a₀ + ((x i.castSucc).1 : UnitAddCircle))|
    · exact Or.inl ⟨Finset.mem_univ i, h1⟩
    · push Not at h1
      exact Or.inr ⟨Finset.mem_univ i, by linarith⟩
  have hcard_le : n ≤ S₁.card + S₂.card :=
    (Finset.card_fin n).symm.trans_le
      ((Finset.card_le_card hunion).trans (Finset.card_union_le _ _))
  have hn_bound : n ≤ discretisedStepCount (r / 4) (circleExcursion f₁) +
      discretisedStepCount (r / 4) (circleExcursion f₂) :=
    hcard_le.trans (Nat.add_le_add
      (card_circleShift_filter_le_discretisedStepCount_quarter f₁ a₀ hr hx_mono)
      (card_circleShift_filter_le_discretisedStepCount_quarter f₂ a₀ hr hx_mono))
  have hr_eq : r ^ p = 4 ^ p * (r / 4) ^ p := by
    calc r ^ p = (4 * (r / 4)) ^ p := by ring_nf
      _ = 4 ^ p * (r / 4) ^ p := Real.mul_rpow (by norm_num) (by positivity)
  have hp_nonneg : 0 ≤ p := zero_le_one.trans hp
  simp only [discretisedPVariation_def, discretisedPVariationOn_def]
  calc (n : ℝ) * r ^ p
      ≤ ((discretisedStepCount (r / 4) (circleExcursion f₁) +
          discretisedStepCount (r / 4) (circleExcursion f₂) : ℕ) : ℝ) *
          (4 ^ p * (r / 4) ^ p) := by
        rw [hr_eq]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn_bound) (by positivity)
    _ = 4 ^ p * ((discretisedStepCount (r / 4) (circleExcursion f₁) : ℝ) * (r / 4) ^ p +
          (discretisedStepCount (r / 4) (circleExcursion f₂) : ℝ) * (r / 4) ^ p) := by
        push_cast; ring

/-! ### 2. Relaxed Triangle Inequality for Upper Variation Content -/

private lemma limsup_comp_nhdsGT_le {h : ℝ → ℝ≥0∞} {φ : ℝ → ℝ}
    (hφ : Tendsto φ (𝓝[>] 0) (𝓝[>] 0)) :
    Filter.limsup (fun r ↦ h (φ r)) (𝓝[>] 0) ≤ Filter.limsup h (𝓝[>] 0) := by
  refine le_of_forall_gt fun c hc ↦ ?_
  obtain ⟨c', hlim_c', hc'_c⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hc
  exact (limsup_le_of_le (by isBoundedDefault)
    ((hφ.eventually (eventually_lt_of_limsup_lt hlim_c' (by isBoundedDefault))).mono
      fun _ hx ↦ hx.le)).trans_lt hc'_c

private lemma limsup_add_nhdsGT_le (a b : ℝ → ℝ≥0∞) :
    Filter.limsup (fun r ↦ a r + b r) (𝓝[>] 0) ≤
      Filter.limsup a (𝓝[>] 0) + Filter.limsup b (𝓝[>] 0) := by
  refine le_of_forall_gt fun c hc ↦ ?_
  set A := Filter.limsup a (𝓝[>] 0)
  set B := Filter.limsup b (𝓝[>] 0)
  have hA_top : A ≠ ⊤ := by intro htop; rw [htop, top_add] at hc; exact not_top_lt hc
  have hB_top : B ≠ ⊤ := by intro htop; rw [htop, add_top] at hc; exact not_top_lt hc
  set δ : ℝ≥0∞ := c - (A + B)
  have hδ_pos : 0 < δ := tsub_pos_of_lt hc
  obtain ⟨δ', hδ'_pos, hδ'_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hδ_pos
  have hδ2_pos : 0 < (δ' : ℝ≥0∞) / 2 := ENNReal.div_pos hδ'_pos.ne' (by norm_num)
  have hevA :=
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right hA_top hδ2_pos.ne') (by isBoundedDefault)
  have hevB :=
    eventually_lt_of_limsup_lt (ENNReal.lt_add_right hB_top hδ2_pos.ne') (by isBoundedDefault)
  have hle_sum : Filter.limsup (fun r ↦ a r + b r) (𝓝[>] 0) ≤
      (A + (δ' : ℝ≥0∞) / 2) + (B + (δ' : ℝ≥0∞) / 2) := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hevA, hevB] with r hrA hrB
    exact add_le_add hrA.le hrB.le
  refine hle_sum.trans_lt ?_
  calc (A + (δ' : ℝ≥0∞) / 2) + (B + (δ' : ℝ≥0∞) / 2)
      = (A + B) + ((δ' : ℝ≥0∞) / 2 + (δ' : ℝ≥0∞) / 2) := by ac_rfl
    _ = (A + B) + (δ' : ℝ≥0∞) := by rw [ENNReal.add_halves]
    _ < (A + B) + δ := ENNReal.add_lt_add_left (ENNReal.add_lt_top.mpr ⟨hA_top.lt_top,
          hB_top.lt_top⟩).ne hδ'_lt
    _ = c := add_tsub_cancel_of_le hc.le

private lemma limsup_ofReal_quasi_add_le {p : ℝ} {F₁₂ F₁ F₂ : ℝ → ℝ}
    (hnn₁ : ∀ r > 0, 0 ≤ F₁ r) (hnn₂ : ∀ r > 0, 0 ≤ F₂ r)
    (hpt : ∀ r > 0, F₁₂ r ≤ 4 ^ p * (F₁ (r / 4) + F₂ (r / 4))) :
    Filter.limsup (fun r ↦ ENNReal.ofReal (F₁₂ r)) (𝓝[>] 0) ≤
      ENNReal.ofReal (4 ^ p) *
        (Filter.limsup (fun r ↦ ENNReal.ofReal (F₁ r)) (𝓝[>] 0) +
          Filter.limsup (fun r ↦ ENNReal.ofReal (F₂ r)) (𝓝[>] 0)) := by
  have hφ4 : Tendsto (fun r : ℝ ↦ r / 4) (𝓝[>] 0) (𝓝[>] 0) := by
    have h0 : Tendsto (fun r : ℝ ↦ r / 4) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).div_const (4 : ℝ)
    exact tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ div_pos hr (by norm_num)⟩
  have hψ4 : Tendsto (fun r : ℝ ↦ 4 * r) (𝓝[>] 0) (𝓝[>] 0) := by
    have h0 : Tendsto (fun r : ℝ ↦ 4 * r) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (4 : ℝ)
    exact tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ mul_pos (by norm_num) hr⟩
  have hcomp_eq : ∀ F : ℝ → ℝ,
      Filter.limsup (fun r ↦ ENNReal.ofReal (F (r / 4))) (𝓝[>] 0) =
        Filter.limsup (fun r ↦ ENNReal.ofReal (F r)) (𝓝[>] 0) := fun F ↦ by
    refine le_antisymm
      (limsup_comp_nhdsGT_le (h := fun r ↦ ENNReal.ofReal (F r)) hφ4) ?_
    have h1 := limsup_comp_nhdsGT_le (h := fun r ↦ ENNReal.ofReal (F (r / 4))) hψ4
    simpa [mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using h1
  have hpoint : ∀ r ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (F₁₂ r) ≤
        ENNReal.ofReal (4 ^ p) * ENNReal.ofReal (F₁ (r / 4)) +
          ENNReal.ofReal (4 ^ p) * ENNReal.ofReal (F₂ (r / 4)) := fun r (hr : 0 < r) ↦ by
    have h4nn : 0 ≤ (4 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
    calc ENNReal.ofReal (F₁₂ r)
        ≤ ENNReal.ofReal (4 ^ p * (F₁ (r / 4) + F₂ (r / 4))) := ENNReal.ofReal_le_ofReal (hpt r hr)
      _ = ENNReal.ofReal (4 ^ p) *
            (ENNReal.ofReal (F₁ (r / 4)) + ENNReal.ofReal (F₂ (r / 4))) := by
          rw [ENNReal.ofReal_mul h4nn, ENNReal.ofReal_add (hnn₁ _ (by positivity))
            (hnn₂ _ (by positivity))]
      _ = ENNReal.ofReal (4 ^ p) * ENNReal.ofReal (F₁ (r / 4)) +
            ENNReal.ofReal (4 ^ p) * ENNReal.ofReal (F₂ (r / 4)) := mul_add _ _ _
  have hconst_mul : ∀ a : ℝ → ℝ≥0∞,
      Filter.limsup (fun r ↦ ENNReal.ofReal (4 ^ p) * a r) (𝓝[>] 0) ≤
        ENNReal.ofReal (4 ^ p) * Filter.limsup a (𝓝[>] 0) := fun a ↦ by
    rcases eq_or_ne (ENNReal.ofReal (4 ^ p)) 0 with hc0 | hc_ne
    · simp [hc0]
    · refine le_of_forall_gt fun y hy ↦ ?_
      obtain ⟨c', hlim_c', hc'_y⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hy
      have hlt : Filter.limsup a (𝓝[>] 0) < (c' : ℝ≥0∞) / ENNReal.ofReal (4 ^ p) := by
        rw [ENNReal.lt_div_iff_mul_lt (Or.inl hc_ne) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact hlim_c'
      have hev := eventually_lt_of_limsup_lt hlt (by isBoundedDefault)
      exact (limsup_le_of_le (by isBoundedDefault)
        (hev.mono fun r hr ↦
          (mul_le_mul_of_nonneg_left hr.le bot_le).trans ENNReal.mul_div_le)).trans_lt hc'_y
  rw [mul_add]
  refine (limsup_le_limsup (eventually_nhdsWithin_of_forall hpoint)).trans ?_
  refine (limsup_add_nhdsGT_le _ _).trans ?_
  rw [← hcomp_eq F₁, ← hcomp_eq F₂]
  exact add_le_add (hconst_mul _) (hconst_mul _)

/-- Relaxed triangle inequality (quasi-subadditivity) for upper variation content on `[0, 1]`:
$\overline{V}^p(g_1 + g_2) \le 4^p (\overline{V}^p(g_1) + \overline{V}^p(g_2))$. -/
theorem upperVariationContentOn_add_le {p : ℝ} (hp : 1 ≤ p) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ContinuousOn g₁ (Icc 0 1)) (hg₂ : ContinuousOn g₂ (Icc 0 1)) :
    upperVariationContentOn p (g₁ + g₂) ≤
      ENNReal.ofReal (4 ^ p) * (upperVariationContentOn p g₁ + upperVariationContentOn p g₂) := by
  simp only [upperVariationContentOn_def]
  exact limsup_ofReal_quasi_add_le
    (fun r hr ↦ discretisedPVariationOn_nonneg hr.le g₁)
    (fun r hr ↦ discretisedPVariationOn_nonneg hr.le g₂)
    fun r hr ↦ discretisedPVariationOn_add_le hp hr hg₁ hg₂

/-- Relaxed triangle inequality (quasi-subadditivity) for circle upper variation content
(`ContinuumTreeDuals.tex`, eq. `\eqref{eq:quasinorm}`):
$\overline{V}^p(f_1 + f_2) \le 4^p (\overline{V}^p(f_1) + \overline{V}^p(f_2))$. -/
theorem upperVariationContent_add_le {p : ℝ} (hp : 1 ≤ p)
    (f₁ f₂ : C(UnitAddCircle, ℝ)) :
    upperVariationContent p (f₁ + f₂) ≤
      ENNReal.ofReal (4 ^ p) * (upperVariationContent p f₁ + upperVariationContent p f₂) := by
  simp only [upperVariationContent_def]
  exact limsup_ofReal_quasi_add_le
    (fun r hr ↦ discretisedPVariation_nonneg hr.le f₁)
    (fun r hr ↦ discretisedPVariation_nonneg hr.le f₂)
    fun r hr ↦ discretisedPVariation_add_le hp hr f₁ f₂

end Papers.arxiv_2401_08479
