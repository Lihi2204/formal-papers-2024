module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Trí Minh Lê and Sebastián Tapia-García, "On (discounted) global Eikonal equations in metric
spaces", arXiv:2410.00530 (v1), https://arxiv.org/abs/2410.00530. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/


public import Papers.arxiv_2410_00530.GlobalSlope

import TauCeti.Topology.MetricSpace.Ekeland

/-!
# Extended-Real Ekeland Variational Principle, Descent Sequences, and Thibault–Zagrodny Lemma

This module establishes the extended-real Ekeland variational principle on complete metric spaces,
vanishing infimum of the local and global slopes for lower semicontinuous functions bounded below,
iterated Ekeland global-slope descent sequences, density of the global-slope domain in the
effective domain, and the Thibault–Zagrodny liminf criterion, following Section 2 of Lê and
Tapia-García (`arXiv:2410.00530v1`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.00530».ekeland_ereal`: extended-real Ekeland variational principle on
  complete metric spaces.
- `Papers.«arxiv-2410.00530».iInf_descendingSlope_eq_zero_and_iInf_globalSlope_eq_zero_ereal`,
  `Papers.«arxiv-2410.00530».iInf_descendingSlope_eq_zero_and_iInf_globalSlope_eq_zero`: vanishing
  infimum of local and global slopes on complete metric spaces.
- `Papers.«arxiv-2410.00530».exists_ekeland_descent_seq`,
  `Papers.«arxiv-2410.00530».exists_globalSlope_tendsto_zero_tsum_lt_top`,
  `Papers.«arxiv-2410.00530».exists_tendsto_dom_globalSlope_le`,
  `Papers.«arxiv-2410.00530».dom_subset_closure_dom_globalSlope`: global-slope descent sequences
  and domain density.
- `Papers.«arxiv-2410.00530».liminf_eq_iInf_of_tendsto_globalSlope_zero`,
  `Papers.«arxiv-2410.00530».liminf_eq_iInf_of_tendsto_globalSlopeENN_zero`,
  `Papers.«arxiv-2410.00530».liminf_eq_iInf_of_tendsto_globalSlope_coe_zero`: Thibault–Zagrodny
  liminf criterion.

## Source correspondence

Formalizes `main.tex` (`arXiv:2410.00530v1`):
- Section 2 (`\label{sec: preliminaries}`): unlabelled Ekeland inf-slope proposition (lines
  372–378), Proposition `\label{prop.AC-seq}`, Remark `\label{Ekeland.rmk}`, Proposition
  `\label{prop.TZ}`.

## Formalization notes

None.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_00530

section PrivateHelpers

variable {X : Type*} [MetricSpace X]

private lemma toENNReal_sub_self {a : EReal} (ha : a ≠ ⊤) : (a - a).toENNReal = 0 := by
  induction a using EReal.rec with
  | bot => simp [sub_eq_add_neg]
  | coe r => simp
  | top => exact (ha rfl).elim


private lemma lowerSemicontinuous_coe_ennreal {u : X → ℝ≥0∞} (hu : LowerSemicontinuous u) :
    LowerSemicontinuous (fun y ↦ (u y : EReal)) := by
  rw [lowerSemicontinuous_iff]; intro x; rw [lowerSemicontinuousAt_iff]; intro a ha
  induction a using EReal.rec with
  | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe_ennreal _
  | top => exact absurd ha (not_lt_of_ge le_top)
  | coe r =>
    by_cases hr : r < 0
    · exact Eventually.of_forall fun y ↦
        (EReal.coe_lt_coe_iff.2 hr).trans_le (EReal.coe_ennreal_nonneg (u y))
    · push Not at hr
      have hr' : (ENNReal.ofReal r : EReal) = (r : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hr]
      have ha' : ENNReal.ofReal r < u x := by
        rwa [← hr', EReal.coe_ennreal_lt_coe_ennreal_iff] at ha
      filter_upwards [(lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hu x))
        (ENNReal.ofReal r) ha'] with y hy
      rwa [← hr', EReal.coe_ennreal_lt_coe_ennreal_iff]

private lemma lowerSemicontinuous_coe_real {u : X → ℝ} (hu : LowerSemicontinuous u) :
    LowerSemicontinuous (fun y ↦ (u y : EReal)) := by
  rw [lowerSemicontinuous_iff]; intro x; rw [lowerSemicontinuousAt_iff]; intro a ha
  induction a using EReal.rec with
  | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact absurd ha (not_lt_of_ge le_top)
  | coe r =>
    filter_upwards [(lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hu x)) r
      (EReal.coe_lt_coe_iff.1 ha)] with y hy
    exact EReal.coe_lt_coe_iff.2 hy


end PrivateHelpers

section Complete

variable {X : Type*} [MetricSpace X] [CompleteSpace X]

/-! ### Extended-real Ekeland variational principle and slope consequences -/

/-- Extended-real Ekeland variational principle: on a complete metric space, for a lower
semicontinuous function `u : X → EReal` bounded below by a real constant, any `ε > 0`, and any
`x` with `u x ≠ ⊤`, there exists `y` with `u y ≠ ⊤` improving `u` by at least `ε * dist y x`,
strictly minimizing `z ↦ u z + ε * dist z y`, and having `globalSlope u y ≤ ENNReal.ofReal ε`. -/
theorem ekeland_ereal {u : X → EReal} (hu : LowerSemicontinuous u)
    (hbdd : ∃ m : ℝ, ∀ z, (m : EReal) ≤ u z) {ε : ℝ} (hε : 0 < ε) {x : X} (hx : u x ≠ ⊤) :
    ∃ y : X, u y ≠ ⊤ ∧
      u y + ((ε * dist y x : ℝ) : EReal) ≤ u x ∧
      (∀ z, z ≠ y → u y < u z + ((ε * dist z y : ℝ) : EReal)) ∧
      globalSlope u y ≤ ENNReal.ofReal ε := by
  obtain ⟨m, hm⟩ := hbdd
  have hbot (z : X) : u z ≠ ⊥ := ((EReal.bot_lt_coe m).trans_le (hm z)).ne'
  have hux_eq : ((u x).toReal : EReal) = u x := EReal.coe_toReal hx (hbot x)
  let Y : Set X := {z : X | u z + ((ε * dist z x : ℝ) : EReal) ≤ u x}
  have hxY : x ∈ Y := by simp [Y]
  have hY_ne_top : ∀ z ∈ Y, u z ≠ ⊤ := fun z hz htop ↦ by
    simp only [Y, mem_ofPred_eq, htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hz
    exact hx (top_unique hz)
  have hY_closed : IsClosed Y := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro z hz
    simp only [Y, mem_compl_iff, mem_ofPred_eq, not_le] at hz
    obtain ⟨t, ht1, ht2⟩ : ∃ t : ℝ, (u x).toReal - ε * dist z x < t ∧ (t : EReal) < u z := by
      by_cases huz : u z = ⊤
      · exact ⟨(u x).toReal - ε * dist z x + 1, by linarith, huz ▸ EReal.coe_lt_top _⟩
      · have huz_eq : ((u z).toReal : EReal) = u z := EReal.coe_toReal huz (hbot z)
        have hlt : (u x).toReal - ε * dist z x < (u z).toReal := by
          rw [← huz_eq, ← hux_eq, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hz; linarith
        refine ⟨((u x).toReal - ε * dist z x + (u z).toReal) / 2, by linarith, ?_⟩
        exact huz_eq ▸ EReal.coe_lt_coe_iff.2 (by simp; linarith)
    have hcont : Continuous (fun w : X ↦ (u x).toReal - ε * dist w x) :=
      continuous_const.sub (continuous_const.mul (continuous_id.dist continuous_const))
    filter_upwards [(lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hu z)) _ ht2,
      (hcont.tendsto z).eventually (gt_mem_nhds ht1)] with w hw1 hw2
    simp only [Y, mem_compl_iff, mem_ofPred_eq, not_le]
    by_cases huw : u w = ⊤
    · rw [huw, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), ← hux_eq]; exact EReal.coe_lt_top _
    · have huw_eq : ((u w).toReal : EReal) = u w := EReal.coe_toReal huw (hbot w)
      have hw1' : t < (u w).toReal := EReal.coe_lt_coe_iff.1 (huw_eq.symm ▸ hw1)
      rw [← huw_eq, ← hux_eq, ← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith
  have : CompleteSpace Y := hY_closed.isComplete.completeSpace_coe
  have hφ_lsc : LowerSemicontinuous (fun z : Y ↦ (u z.1).toReal) := by
    rw [lowerSemicontinuous_iff]; intro z; rw [lowerSemicontinuousAt_iff]; intro a ha
    have ha' : (a : EReal) < u z.1 :=
      EReal.coe_toReal (hY_ne_top z.1 z.2) (hbot z.1) ▸ EReal.coe_lt_coe_iff.2 ha
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      ((lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hu z.1)) _ ha')] with w hw
    exact EReal.coe_lt_coe_iff.1 (EReal.coe_toReal (hY_ne_top w.1 w.2) (hbot w.1) ▸ hw)
  have hφ_bdd : BddBelow (range fun z : Y ↦ (u z.1).toReal) := ⟨m, by
    rintro _ ⟨z, rfl⟩
    exact EReal.coe_le_coe_iff.1 ((EReal.coe_toReal (hY_ne_top z.1 z.2) (hbot z.1)).symm ▸ hm z.1)⟩
  obtain ⟨y, hy_le, hy_lt⟩ :=
    hφ_lsc.exists_add_mul_dist_le_and_lt_add_mul_dist hφ_bdd hε ⟨x, hxY⟩
  have hy_ne_top : u y.1 ≠ ⊤ := hY_ne_top y.1 y.2
  have huy_eq : ((u y.1).toReal : EReal) = u y.1 := EReal.coe_toReal hy_ne_top (hbot y.1)
  have hy_le_ereal : u y.1 + ((ε * dist y.1 x : ℝ) : EReal) ≤ u x := by
    rw [← huy_eq, ← hux_eq, ← EReal.coe_add, EReal.coe_le_coe_iff]; exact hy_le
  have hstrict : ∀ z, z ≠ y.1 → u y.1 < u z + ((ε * dist z y.1 : ℝ) : EReal) := by
    intro z hzy
    by_cases huz : u z = ⊤
    · rw [huz, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), ← huy_eq]; exact EReal.coe_lt_top _
    · have huz_eq : ((u z).toReal : EReal) = u z := EReal.coe_toReal huz (hbot z)
      rw [← huy_eq, ← huz_eq, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      by_cases hzY : z ∈ Y
      · exact hy_lt ⟨z, hzY⟩ (fun h ↦ hzy (congrArg Subtype.val h))
      · simp only [Y, mem_ofPred_eq, not_le] at hzY
        have hzY' : (u x).toReal < (u z).toReal + ε * dist z x := by
          rwa [← huz_eq, ← hux_eq, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hzY
        have htri := dist_triangle z y.1 x
        have hmul : ε * dist z x ≤ ε * dist z y.1 + ε * dist y.1 x := by nlinarith
        have hy_real : (u y.1).toReal + ε * dist y.1 x ≤ (u x).toReal := hy_le
        linarith
  refine ⟨y.1, hy_ne_top, hy_le_ereal, hstrict, (globalSlope_le_iff hy_ne_top).2 fun z ↦ ?_⟩
  by_cases hzy : z = y.1
  · subst hzy; simp [toENNReal_sub_self hy_ne_top]
  · by_cases huz : u z = ⊤
    · simp [huz, sub_eq_add_neg]
    · have huz_eq : ((u z).toReal : EReal) = u z := EReal.coe_toReal huz (hbot z)
      have hz' := hstrict z hzy
      rw [← huy_eq, ← huz_eq, ← EReal.coe_add, EReal.coe_lt_coe_iff, dist_comm] at hz'
      rw [← huy_eq, ← huz_eq, ← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist,
        ← ENNReal.ofReal_mul hε.le]
      exact ENNReal.ofReal_le_ofReal (by linarith)

/-- On a complete metric space, any proper lower semicontinuous function `u : X → EReal` bounded
below by a real constant has vanishing infimum of both its local descending slope and its global
slope. -/
theorem iInf_descendingSlope_eq_zero_and_iInf_globalSlope_eq_zero_ereal {u : X → EReal}
    (hu : LowerSemicontinuous u) (hproper : ∃ x, u x ≠ ⊤)
    (hbdd : ∃ m : ℝ, ∀ x, (m : EReal) ≤ u x) :
    (⨅ x, TauCeti.descendingSlope u x) = 0 ∧ (⨅ x, globalSlope u x) = 0 := by
  have hG : (⨅ x, globalSlope u x) = 0 := by
    by_contra hne; obtain ⟨x₀, hx₀⟩ := hproper
    by_cases htop : (⨅ x, globalSlope u x) = ⊤
    · obtain ⟨y, _, _, _, hy⟩ := ekeland_ereal hu hbdd zero_lt_one hx₀
      exact ENNReal.ofReal_ne_top (top_unique (htop ▸ (iInf_le _ y).trans hy))
    · have hc : 0 < (⨅ x, globalSlope u x).toReal := ENNReal.toReal_pos hne htop
      obtain ⟨y, _, _, _, hy⟩ := ekeland_ereal hu hbdd (half_pos hc) hx₀
      have hle : ENNReal.ofReal (⨅ x, globalSlope u x).toReal ≤
          ENNReal.ofReal ((⨅ x, globalSlope u x).toReal / 2) := by
        rw [ENNReal.ofReal_toReal htop]; exact (iInf_le _ y).trans hy
      linarith [(ENNReal.ofReal_le_ofReal_iff (half_pos hc).le).1 hle]
  exact ⟨le_antisymm ((iInf_mono (descendingSlope_le_globalSlope u)).trans_eq hG) bot_le, hG⟩

/-- On a nonempty complete metric space, any lower semicontinuous function `u : X → ℝ` bounded
below has vanishing infimum of both its local descending slope and its global slope. -/
theorem iInf_descendingSlope_eq_zero_and_iInf_globalSlope_eq_zero [Nonempty X] {u : X → ℝ}
    (hu : LowerSemicontinuous u) (hbdd : BddBelow (range u)) :
    (⨅ x, TauCeti.descendingSlope (fun y ↦ (u y : EReal)) x) = 0 ∧
      (⨅ x, globalSlope (fun y ↦ (u y : EReal)) x) = 0 := by
  obtain ⟨m, hm⟩ := hbdd
  exact iInf_descendingSlope_eq_zero_and_iInf_globalSlope_eq_zero_ereal
    (lowerSemicontinuous_coe_real hu) ⟨Classical.arbitrary X, EReal.coe_ne_top _⟩
    ⟨m, fun x ↦ EReal.coe_le_coe_iff.2 (hm (mem_range_self x))⟩

/-! ### Global-slope descent sequences and density of the slope domain -/

/-- Starting from any `x` with finite global slope and any `σ ∈ (0, 1)`, an iterated Ekeland
construction produces a sequence `z : ℕ → X` with `z 0 = x`, finite global slopes tending to `0`,
finite weighted step length `∑' n, G[u](z n) * d(z n, z (n + 1)) < ⊤`, and step-by-step energy
dissipation `(1 - σ) * G[u](z n) * d(z n, z (n + 1)) ≤ u (z n) - u (z (n + 1))`. -/
theorem exists_ekeland_descent_seq {u : X → EReal} (hu : LowerSemicontinuous u)
    (hbdd : ∃ m : ℝ, ∀ y, (m : EReal) ≤ u y) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {x : X} (hx : globalSlope u x ≠ ⊤) :
    ∃ z : ℕ → X,
      z 0 = x ∧ (∀ n, globalSlope u (z n) ≠ ⊤) ∧ (∀ n, u (z n) ≠ ⊤) ∧
      Tendsto (fun n ↦ globalSlope u (z n)) atTop (𝓝 0) ∧
      (∑' n, globalSlope u (z n) * edist (z n) (z (n + 1))) < ⊤ ∧
      (∀ n, ENNReal.ofReal (1 - σ) * globalSlope u (z n) * edist (z n) (z (n + 1)) ≤
        (u (z n) - u (z (n + 1))).toENNReal) ∧
      (∀ n, (1 - σ) * (globalSlope u (z n)).toReal * dist (z n) (z (n + 1)) ≤
        (u (z n)).toReal - (u (z (n + 1))).toReal) := by
  classical
  obtain ⟨m, hm⟩ := hbdd
  have hbot (y : X) : u y ≠ ⊥ := ((EReal.bot_lt_coe m).trans_le (hm y)).ne'
  have hx_dom : u x ≠ ⊤ := ne_top_of_globalSlope_ne_top hx
  let r : ℝ := 1 - σ / 2
  have hr0 : 0 < r := by change 0 < 1 - σ / 2; linarith
  have hr1 : r < 1 := by change 1 - σ / 2 < 1; linarith
  let E₀ : ℝ := (globalSlope u x).toReal + 1
  have hE₀ : 0 < E₀ := by positivity
  let ε : ℕ → ℝ := fun n ↦ r ^ n * E₀
  have hε_pos (n : ℕ) : 0 < ε n := mul_pos (pow_pos hr0 n) hE₀
  let ϱ : ℕ → ℝ := fun n ↦ (1 - 3 * σ / 4) * ε n
  have hϱ_pos (n : ℕ) : 0 < ϱ n := mul_pos (by linarith) (hε_pos n)
  have hϱ_le (n : ℕ) : ϱ n ≤ ε (n + 1) := by
    have hstep : 1 - 3 * σ / 4 ≤ r := by change 1 - 3 * σ / 4 ≤ 1 - σ / 2; linarith
    calc (1 - 3 * σ / 4) * (r ^ n * E₀) ≤ r * (r ^ n * E₀) :=
          mul_le_mul_of_nonneg_right hstep (hε_pos n).le
      _ = r ^ (n + 1) * E₀ := by ring
  have hσ_le_ϱ (n : ℕ) : (1 - σ) * ε n ≤ ϱ n :=
    mul_le_mul_of_nonneg_right (by linarith) (hε_pos n).le
  let step : ℕ → X → X := fun n y ↦
    if hy : u y ≠ ⊤ then (ekeland_ereal hu ⟨m, hm⟩ (hϱ_pos n) hy).choose else x
  let z : ℕ → X := fun n ↦ Nat.rec x step n
  have hz_zero : z 0 = x := rfl
  have hz_step {n : ℕ} (hy : u (z n) ≠ ⊤) :
      z (n + 1) = (ekeland_ereal hu ⟨m, hm⟩ (hϱ_pos n) hy).choose :=
    dite_eq_left_of_eq_true (eq_true hy)
  have hz_inv (n : ℕ) : u (z n) ≠ ⊤ ∧ globalSlope u (z n) ≤ ENNReal.ofReal (ε n) := by
    induction n with
    | zero =>
      refine ⟨hx_dom, ?_⟩
      rw [hz_zero, ← ENNReal.ofReal_toReal hx]
      exact ENNReal.ofReal_le_ofReal (by simp [ε, E₀])
    | succ n ih =>
      have hspec := (ekeland_ereal hu ⟨m, hm⟩ (hϱ_pos n) ih.1).choose_spec
      rw [← hz_step ih.1] at hspec
      exact ⟨hspec.1, hspec.2.2.2.trans (ENNReal.ofReal_le_ofReal (hϱ_le n))⟩
  have hz_dom (n : ℕ) : u (z n) ≠ ⊤ := (hz_inv n).1
  have hz_slope_ne_top (n : ℕ) : globalSlope u (z n) ≠ ⊤ :=
    ((hz_inv n).2.trans_lt ENNReal.ofReal_lt_top).ne
  have hz_dissip_real (n : ℕ) :
      (1 - σ) * (globalSlope u (z n)).toReal * dist (z n) (z (n + 1)) ≤
        (u (z n)).toReal - (u (z (n + 1))).toReal := by
    have hspec := (ekeland_ereal hu ⟨m, hm⟩ (hϱ_pos n) (hz_dom n)).choose_spec
    rw [← hz_step (hz_dom n)] at hspec
    have h1 := hspec.2.1
    rw [← EReal.coe_toReal (hz_dom (n + 1)) (hbot _), ← EReal.coe_toReal (hz_dom n) (hbot _),
      ← EReal.coe_add, EReal.coe_le_coe_iff, dist_comm] at h1
    have hslope_le : (globalSlope u (z n)).toReal ≤ ε n := by
      have h' := (hz_inv n).2
      rw [← ENNReal.ofReal_toReal (hz_slope_ne_top n)] at h'
      exact (ENNReal.ofReal_le_ofReal_iff (hε_pos n).le).1 h'
    have hmul1 : (1 - σ) * (globalSlope u (z n)).toReal ≤ ϱ n :=
      (mul_le_mul_of_nonneg_left hslope_le (by linarith)).trans (hσ_le_ϱ n)
    nlinarith [dist_nonneg (x := z n) (y := z (n + 1))]
  have hz_dissip_enn (n : ℕ) :
      ENNReal.ofReal (1 - σ) * globalSlope u (z n) * edist (z n) (z (n + 1)) ≤
        (u (z n) - u (z (n + 1))).toENNReal := by
    rw [← EReal.coe_toReal (hz_dom n) (hbot _), ← EReal.coe_toReal (hz_dom (n + 1)) (hbot _),
      ← EReal.coe_sub, EReal.real_coe_toENNReal, ← ENNReal.ofReal_toReal (hz_slope_ne_top n),
      edist_dist, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_mul (mul_nonneg (by linarith) ENNReal.toReal_nonneg)]
    exact ENNReal.ofReal_le_ofReal (hz_dissip_real n)
  have hz_tendsto : Tendsto (fun n ↦ globalSlope u (z n)) atTop (𝓝 0) := by
    have hε_lim : Tendsto ε atTop (𝓝 0) := by
      simpa [ε] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const E₀
    have hofReal_lim : Tendsto (fun n ↦ ENNReal.ofReal (ε n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hε_lim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal_lim
      (fun _ ↦ bot_le) (fun n ↦ (hz_inv n).2)
  have hz_tsum : (∑' n, globalSlope u (z n) * edist (z n) (z (n + 1))) < ⊤ := by
    have htele (N : ℕ) : ∑ k ∈ Finset.range N, ((u (z k)).toReal - (u (z (k + 1))).toReal) =
        (u (z 0)).toReal - (u (z N)).toReal := by
      induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; ring
    have h1mσ : 0 < 1 - σ := by linarith
    let B : ℝ := ((u x).toReal - m) / (1 - σ)
    have hsum_le (N : ℕ) :
        ∑ k ∈ Finset.range N, globalSlope u (z k) * edist (z k) (z (k + 1)) ≤
          ENNReal.ofReal B := by
      have hstep : (1 - σ) * ∑ k ∈ Finset.range N,
          (globalSlope u (z k)).toReal * dist (z k) (z (k + 1)) ≤ (u x).toReal - m := by
        rw [Finset.mul_sum]
        calc ∑ k ∈ Finset.range N,
            (1 - σ) * ((globalSlope u (z k)).toReal * dist (z k) (z (k + 1)))
            = ∑ k ∈ Finset.range N,
                (1 - σ) * (globalSlope u (z k)).toReal * dist (z k) (z (k + 1)) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ ∑ k ∈ Finset.range N, ((u (z k)).toReal - (u (z (k + 1))).toReal) :=
              Finset.sum_le_sum fun k _ ↦ hz_dissip_real k
          _ = (u (z 0)).toReal - (u (z N)).toReal := htele N
          _ ≤ (u x).toReal - m := by
              have hzN_ge : m ≤ (u (z N)).toReal := EReal.coe_le_coe_iff.1
                ((EReal.coe_toReal (hz_dom N) (hbot (z N))).symm ▸ hm (z N))
              rw [hz_zero]; linarith
      have heq : ∑ k ∈ Finset.range N, globalSlope u (z k) * edist (z k) (z (k + 1)) =
          ENNReal.ofReal (∑ k ∈ Finset.range N,
            (globalSlope u (z k)).toReal * dist (z k) (z (k + 1))) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg dist_nonneg)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hz_slope_ne_top k),
          edist_dist]
      exact heq ▸ ENNReal.ofReal_le_ofReal ((le_div_iff₀' h1mσ).2 hstep)
    rw [ENNReal.tsum_eq_iSup_nat]
    exact (iSup_le hsum_le).trans_lt ENNReal.ofReal_lt_top
  exact ⟨z, hz_zero, hz_slope_ne_top, hz_dom, hz_tendsto, hz_tsum, hz_dissip_enn, hz_dissip_real⟩

/-- On a complete metric space, every proper lower semicontinuous function `u : X → EReal`
bounded below by a real constant admits a sequence `z : ℕ → X` with `globalSlope u (z n) → 0` and
`∑' n, globalSlope u (z n) * edist (z n) (z (n + 1)) < ⊤`. -/
theorem exists_globalSlope_tendsto_zero_tsum_lt_top {u : X → EReal}
    (hu : LowerSemicontinuous u) (hproper : ∃ x, u x ≠ ⊤)
    (hbdd : ∃ m : ℝ, ∀ x, (m : EReal) ≤ u x) :
    ∃ z : ℕ → X, Tendsto (fun n ↦ globalSlope u (z n)) atTop (𝓝 0) ∧
      (∑' n, globalSlope u (z n) * edist (z n) (z (n + 1))) < ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hproper
  obtain ⟨y, _, _, _, hy_slope⟩ := ekeland_ereal hu hbdd zero_lt_one hx₀
  obtain ⟨z, _, _, _, hlim, hsum, _, _⟩ :=
    exists_ekeland_descent_seq hu hbdd (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) (hy_slope.trans_lt ENNReal.ofReal_lt_top).ne
  exact ⟨z, hlim, hsum⟩

/-- Specialization of `exists_globalSlope_tendsto_zero_tsum_lt_top` to proper lower semicontinuous
functions `u : X → ℝ≥0∞`. -/
theorem exists_globalSlopeENN_tendsto_zero_tsum_lt_top {u : X → ℝ≥0∞}
    (hu : LowerSemicontinuous u) (hproper : ∃ x, u x ≠ ⊤) :
    ∃ z : ℕ → X, Tendsto (fun n ↦ globalSlopeENN u (z n)) atTop (𝓝 0) ∧
      (∑' n, globalSlopeENN u (z n) * edist (z n) (z (n + 1))) < ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hproper
  simp only [globalSlopeENN_def]
  exact exists_globalSlope_tendsto_zero_tsum_lt_top (lowerSemicontinuous_coe_ennreal hu)
    ⟨x₀, mt EReal.coe_ennreal_eq_top_iff.1 hx₀⟩ ⟨0, fun y ↦ EReal.coe_ennreal_nonneg (u y)⟩

/-- On a complete metric space, for a lower semicontinuous function `u : X → EReal` bounded below
by a real constant, every `x` in the effective domain `u x ≠ ⊤` is approximated by a sequence
`z : ℕ → X` in `{y | globalSlope u y ≠ ⊤}` with `z n → x`, `u (z n) ≤ u x`, and
`u (z n) → u x`. -/
theorem exists_tendsto_dom_globalSlope_le {u : X → EReal}
    (hu : LowerSemicontinuous u) (hbdd : ∃ m : ℝ, ∀ y, (m : EReal) ≤ u y)
    {x : X} (hx : u x ≠ ⊤) :
    ∃ z : ℕ → X, (∀ n, globalSlope u (z n) ≠ ⊤) ∧ Tendsto z atTop (𝓝 x) ∧
      (∀ n, u (z n) ≤ u x) ∧ Tendsto (u ∘ z) atTop (𝓝 (u x)) := by
  obtain ⟨m, hm⟩ := hbdd
  have hbot (y : X) : u y ≠ ⊥ := ((EReal.bot_lt_coe m).trans_le (hm y)).ne'
  have hstep (n : ℕ) : ∃ y : X, u y ≠ ⊤ ∧
      u y + ((((n : ℝ) + 1) * dist y x : ℝ) : EReal) ≤ u x ∧
      globalSlope u y ≤ ENNReal.ofReal ((n : ℝ) + 1) := by
    obtain ⟨y, hy1, hy2, _, hy4⟩ :=
      ekeland_ereal hu ⟨m, hm⟩ (by positivity : (0 : ℝ) < (n : ℝ) + 1) hx
    exact ⟨y, hy1, hy2, hy4⟩
  choose z hz_dom hz_le_dist hz_slope using hstep
  have hz_slope_ne (n : ℕ) : globalSlope u (z n) ≠ ⊤ :=
    ((hz_slope n).trans_lt ENNReal.ofReal_lt_top).ne
  have hz_le (n : ℕ) : u (z n) ≤ u x := by
    have hnonneg : (0 : EReal) ≤ ((((n : ℝ) + 1) * dist (z n) x : ℝ) : EReal) :=
      EReal.coe_nonneg.2 (mul_nonneg (by positivity) dist_nonneg)
    calc u (z n) = u (z n) + 0 := (add_zero _).symm
      _ ≤ u (z n) + ((((n : ℝ) + 1) * dist (z n) x : ℝ) : EReal) :=
          add_le_add_right hnonneg (u (z n))
      _ ≤ u x := hz_le_dist n
  have hz_lim : Tendsto z atTop (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hux_eq : ((u x).toReal : EReal) = u x := EReal.coe_toReal hx (hbot x)
    have hdist_le (n : ℕ) : dist (z n) x ≤ ((u x).toReal - m) * (1 / ((n : ℝ) + 1)) := by
      have h1 := hz_le_dist n
      rw [← EReal.coe_toReal (hz_dom n) (hbot (z n)), ← hux_eq, ← EReal.coe_add,
        EReal.coe_le_coe_iff] at h1
      have hm_le : m ≤ (u (z n)).toReal :=
        EReal.coe_le_coe_iff.1 ((EReal.coe_toReal (hz_dom n) (hbot (z n))).symm ▸ hm (z n))
      rw [mul_one_div, le_div_iff₀' (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; linarith
    exact squeeze_zero (fun _ ↦ dist_nonneg) hdist_le
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((u x).toReal - m))
  refine ⟨z, hz_slope_ne, hz_lim, hz_le, tendsto_order.2 ⟨fun a ha ↦ ?_,
    fun b hb ↦ Eventually.of_forall fun n ↦ (hz_le n).trans_lt hb⟩⟩
  exact hz_lim.eventually ((lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hu x)) a ha)

/-- On a complete metric space, for any lower semicontinuous function `u : X → EReal` bounded below
by a real constant, the effective domain `{x | u x ≠ ⊤}` is contained in the closure of the domain
`{x | globalSlope u x ≠ ⊤}` of its global slope. -/
theorem dom_subset_closure_dom_globalSlope {u : X → EReal}
    (hu : LowerSemicontinuous u) (hbdd : ∃ m : ℝ, ∀ y, (m : EReal) ≤ u y) :
    {x | u x ≠ ⊤} ⊆ closure {x | globalSlope u x ≠ ⊤} := by
  intro x hx
  obtain ⟨z, hz_slope, hz_lim, _, _⟩ := exists_tendsto_dom_globalSlope_le hu hbdd hx
  exact mem_closure_of_tendsto hz_lim (Eventually.of_forall hz_slope)

end Complete

section ThibaultZagrodny

variable {X : Type*} [MetricSpace X]

/-! ### Thibault–Zagrodny liminf criterion -/

/-- Thibault–Zagrodny liminf lemma: on any metric space, if `u : X → EReal` avoids `⊥` and a
sequence `x : ℕ → X` satisfies `globalSlope u (x n) → 0` (which in particular forces `u` to be
proper) and `∑' n, globalSlope u (x (n + 1)) * edist (x n) (x (n + 1)) < ⊤`, then
`liminf (u ∘ x) atTop = ⨅ y, u y`. -/
theorem liminf_eq_iInf_of_tendsto_globalSlope_zero {u : X → EReal}
    (hbot : ∀ y, u y ≠ ⊥) {x : ℕ → X}
    (hslope : Tendsto (fun n ↦ globalSlope u (x n)) atTop (𝓝 0))
    (hsum : (∑' n, globalSlope u (x (n + 1)) * edist (x n) (x (n + 1))) < ⊤) :
    liminf (u ∘ x) atTop = ⨅ y, u y := by
  refine le_antisymm ?_
    (by rw [liminf_eq]; exact le_sSup (Eventually.of_forall fun n ↦ iInf_le u (x n)))
  by_contra! h_lt; obtain ⟨y, hy_lt⟩ := iInf_lt_iff.1 h_lt
  have huy_eq : ((u y).toReal : EReal) = u y := EReal.coe_toReal hy_lt.ne_top (hbot y)
  obtain ⟨b, hb1, hb2⟩ :
      ∃ b : ℝ, (u y).toReal < b ∧ (b : EReal) < liminf (u ∘ x) atTop := by
    induction hlim : liminf (u ∘ x) atTop using EReal.rec with
    | bot => rw [hlim] at hy_lt; exact absurd hy_lt not_lt_bot
    | coe r =>
      rw [hlim, ← huy_eq, EReal.coe_lt_coe_iff] at hy_lt
      exact ⟨((u y).toReal + r) / 2, by linarith, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    | top => exact ⟨(u y).toReal + 1, by linarith, EReal.coe_lt_top _⟩
  let δ : ℝ := b - (u y).toReal
  have hδ : 0 < δ := sub_pos.2 hb1
  have hev_b : ∀ᶠ n in atTop, (b : EReal) < u (x n) := by
    rw [liminf_eq, lt_sSup_iff] at hb2; obtain ⟨a, ha_ev, hba⟩ := hb2
    exact ha_ev.mono fun _ hn ↦ hba.trans_le hn
  obtain ⟨N_b, hN_b⟩ := eventually_atTop.1 hev_b
  obtain ⟨N_s, hN_s⟩ := eventually_atTop.1 (hslope.eventually (gt_mem_nhds zero_lt_one))
  let f : ℕ → ℝ≥0∞ := fun k ↦ globalSlope u (x (k + 1)) * edist (x k) (x (k + 1))
  let S : ℝ≥0∞ := ∑' k, f k
  let ε' : ℝ≥0∞ := ENNReal.ofReal (δ / 2)
  have hε'_pos : 0 < ε' := ENNReal.ofReal_pos.2 (half_pos hδ)
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℕ, ∀ n ≥ M₀, ∑ k ∈ Finset.Ico M₀ n, f k ≤ ε' := by
    rcases eq_or_ne S 0 with hS0 | hS0
    · exact ⟨0, fun n _ ↦ (sum_le_tsum (Finset.Ico 0 n)).trans (hS0.le.trans bot_le)⟩
    · have hiSup : S - ε' < ⨆ M, ∑ k ∈ Finset.range M, f k := by
        rw [← ENNReal.tsum_eq_iSup_nat]; exact ENNReal.sub_lt_self hsum.ne hS0 hε'_pos.ne'
      obtain ⟨M₀, hM₀_lt⟩ := lt_iSup_iff.1 hiSup
      refine ⟨M₀, fun n hn ↦ ?_⟩
      have hpart_ne_top : (∑ k ∈ Finset.range M₀, f k) ≠ ⊤ :=
        ((sum_le_tsum (Finset.range M₀)).trans_lt hsum).ne
      refine (ENNReal.add_le_add_iff_left hpart_ne_top).1 ?_
      rw [Finset.sum_range_add_sum_Ico _ hn]
      exact (sum_le_tsum (Finset.range n)).trans (tsub_le_iff_right.1 hM₀_lt.le)
  let N₁ : ℕ := max N_b (max N_s M₀)
  have hN₁_b : ∀ n ≥ N₁, (b : EReal) < u (x n) := fun n hn ↦ hN_b n ((le_max_left _ _).trans hn)
  have hN₁_s : ∀ n ≥ N₁, globalSlope u (x n) < 1 := fun n hn ↦
    hN_s n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  have hN₁_sum : ∀ n ≥ N₁, ∑ k ∈ Finset.Ico N₁ n, f k ≤ ε' := fun n hn ↦ by
    have hM₀_le : M₀ ≤ N₁ := (le_max_right _ _).trans (le_max_right _ _)
    exact (Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left hM₀_le)).trans
      (hM₀ n (hM₀_le.trans hn))
  have hn_props : ∀ n ≥ N₁, u (x n) ≠ ⊤ ∧ globalSlope u (x n) ≠ ⊤ ∧
      0 < dist (x n) y ∧ δ ≤ (globalSlope u (x n)).toReal * dist (x n) y := fun n hn ↦ by
    have hsl : globalSlope u (x n) ≠ ⊤ := (hN₁_s n hn).ne_top
    have hud : u (x n) ≠ ⊤ := ne_top_of_globalSlope_ne_top hsl
    have huxn_eq : ((u (x n)).toReal : EReal) = u (x n) := EReal.coe_toReal hud (hbot (x n))
    have hbn : b < (u (x n)).toReal := EReal.coe_lt_coe_iff.1 (huxn_eq.symm ▸ hN₁_b n hn)
    have hne_xy : x n ≠ y := fun hxy ↦ by rw [hxy] at hbn; linarith
    have hsub_le := toENNReal_sub_le_globalSlope_mul_edist u (x n) y
    rw [← huxn_eq, ← huy_eq, ← EReal.coe_sub, EReal.real_coe_toENNReal,
      ← ENNReal.ofReal_toReal hsl, edist_dist,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at hsub_le
    have hreal_le :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg dist_nonneg)).1 hsub_le
    exact ⟨hud, hsl, dist_pos.2 hne_xy, by change b - (u y).toReal ≤ _; linarith⟩
  have hquot_sum : ∀ m ≥ N₁,
      ∑ k ∈ Finset.Ico N₁ m, dist (x k) (x (k + 1)) / dist (x (k + 1)) y ≤ 1 / 2 := fun m hmN ↦ by
    have hfk_ne_top : ∀ k ≥ N₁, f k ≠ ⊤ := fun k hk ↦
      ENNReal.mul_ne_top (hn_props (k + 1) (by omega)).2.1 (edist_ne_top _ _)
    have hsum_real : ∑ k ∈ Finset.Ico N₁ m, (f k).toReal ≤ δ / 2 := by
      have heq : ∑ k ∈ Finset.Ico N₁ m, f k =
          ENNReal.ofReal (∑ k ∈ Finset.Ico N₁ m, (f k).toReal) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)]
        exact Finset.sum_congr rfl fun k hk ↦
          (ENNReal.ofReal_toReal (hfk_ne_top k (Finset.mem_Ico.1 hk).1)).symm
      exact (ENNReal.ofReal_le_ofReal_iff (half_pos hδ).le).1 (heq ▸ hN₁_sum m hmN)
    have hterm : ∀ k ∈ Finset.Ico N₁ m,
        δ * (dist (x k) (x (k + 1)) / dist (x (k + 1)) y) ≤ (f k).toReal := fun k hk ↦ by
      have hk1 : N₁ ≤ k + 1 := by have := (Finset.mem_Ico.1 hk).1; omega
      obtain ⟨_, _, hpos1, hδ_le1⟩ := hn_props (k + 1) hk1
      have hdiv : δ / dist (x (k + 1)) y ≤ (globalSlope u (x (k + 1))).toReal :=
        (div_le_iff₀ hpos1).2 hδ_le1
      have hfk_eq : (f k).toReal = (globalSlope u (x (k + 1))).toReal * dist (x k) (x (k + 1)) := by
        simp only [f, ENNReal.toReal_mul, edist_dist, ENNReal.toReal_ofReal dist_nonneg]
      rw [hfk_eq]
      calc δ * (dist (x k) (x (k + 1)) / dist (x (k + 1)) y)
          = (δ / dist (x (k + 1)) y) * dist (x k) (x (k + 1)) := by ring
        _ ≤ (globalSlope u (x (k + 1))).toReal * dist (x k) (x (k + 1)) :=
            mul_le_mul_of_nonneg_right hdiv dist_nonneg
    have hmul_sum : δ * ∑ k ∈ Finset.Ico N₁ m,
        dist (x k) (x (k + 1)) / dist (x (k + 1)) y ≤ δ / 2 := by
      rw [Finset.mul_sum]; exact (Finset.sum_le_sum hterm).trans hsum_real
    nlinarith
  have htele_dist : ∀ j ≥ N₁,
      dist (x j) y - dist (x N₁) y ≤ ∑ k ∈ Finset.Ico N₁ j, dist (x k) (x (k + 1)) := by
    intro j hj; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    induction d with
    | zero => simp
    | succ d ih =>
      have hle : N₁ ≤ N₁ + d := Nat.le_add_right N₁ d
      rw [Nat.add_succ, Finset.sum_Ico_succ_top hle]
      have h1 := dist_triangle (x (N₁ + d + 1)) (x (N₁ + d)) y
      rw [dist_comm (x (N₁ + d + 1)) (x (N₁ + d))] at h1
      linarith [ih hle]
  have hdist_bdd : ∀ n ≥ N₁, dist (x n) y ≤ 2 * dist (x N₁) y := fun n hn ↦ by
    obtain ⟨j, hj_mem, hj_max⟩ :=
      Finset.exists_max_image (Finset.Icc N₁ n) (fun i ↦ dist (x i) y) (Finset.nonempty_Icc.2 hn)
    obtain ⟨hj_ge, _⟩ := Finset.mem_Icc.1 hj_mem
    have hj_pos : 0 < dist (x j) y := (hn_props j hj_ge).2.2.1
    have hsum_le_half : ∑ k ∈ Finset.Ico N₁ j, dist (x k) (x (k + 1)) ≤ dist (x j) y / 2 := by
      have h1 : (∑ k ∈ Finset.Ico N₁ j, dist (x k) (x (k + 1))) / dist (x j) y ≤ 1 / 2 := by
        rw [div_eq_mul_inv, Finset.sum_mul]
        refine (Finset.sum_le_sum fun k hk ↦ ?_).trans (hquot_sum j hj_ge)
        obtain ⟨hk_ge, hk_lt⟩ := Finset.mem_Ico.1 hk
        rw [← div_eq_mul_inv]
        exact div_le_div_of_nonneg_left dist_nonneg (hn_props (k + 1) (by omega)).2.2.1
          (hj_max (k + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩))
      exact (div_le_iff₀ hj_pos).1 h1 |>.trans_eq (by ring)
    have hj_bound : dist (x j) y ≤ 2 * dist (x N₁) y := by linarith [htele_dist j hj_ge]
    exact (hj_max n (Finset.mem_Icc.2 ⟨hn, le_rfl⟩)).trans hj_bound
  let R : ℝ := 2 * dist (x N₁) y + 1
  have hR : 0 < R := by positivity
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    (hslope.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 (div_pos hδ hR))))
  let m := max N₁ N₂
  obtain ⟨_, hslm, _, hδ_lem⟩ := hn_props m (le_max_left _ _)
  have hsl_real : (globalSlope u (x m)).toReal ≤ δ / R := by
    have hle := (hN₂ m (le_max_right _ _)).le
    rw [← ENNReal.ofReal_toReal hslm] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (div_pos hδ hR).le).1 hle
  have hcontr : δ < δ :=
    calc δ ≤ (globalSlope u (x m)).toReal * dist (x m) y := hδ_lem
      _ ≤ (δ / R) * (2 * dist (x N₁) y) :=
          mul_le_mul hsl_real (hdist_bdd m (le_max_left _ _)) dist_nonneg (div_pos hδ hR).le
      _ < (δ / R) * R := mul_lt_mul_of_pos_left (by change _ < 2 * dist (x N₁) y + 1; linarith)
          (div_pos hδ hR)
      _ = δ := div_mul_cancel₀ δ hR.ne'
  exact lt_irrefl δ hcontr

/-- Thibault–Zagrodny liminf lemma for extended nonnegative functions `u : X → ℝ≥0∞`. -/
theorem liminf_eq_iInf_of_tendsto_globalSlopeENN_zero {u : X → ℝ≥0∞} {x : ℕ → X}
    (hslope : Tendsto (fun n ↦ globalSlopeENN u (x n)) atTop (𝓝 0))
    (hsum : (∑' n, globalSlopeENN u (x (n + 1)) * edist (x n) (x (n + 1))) < ⊤) :
    liminf (u ∘ x) atTop = ⨅ y, u y := by
  simp only [globalSlopeENN_def] at hslope hsum
  have hEReal := liminf_eq_iInf_of_tendsto_globalSlope_zero
    (u := fun y ↦ (u y : EReal)) (fun y ↦ EReal.coe_ennreal_ne_bot (u y)) hslope hsum
  apply EReal.coe_ennreal_injective
  have hiInf : ((⨅ y, u y : ℝ≥0∞) : EReal) = ⨅ y, (u y : EReal) := by
    refine le_antisymm (le_iInf fun y ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 (iInf_le u y)) ?_
    have h0 : (0 : EReal) ≤ ⨅ y, (u y : EReal) := le_iInf fun y ↦ EReal.coe_ennreal_nonneg (u y)
    lift (⨅ y, (u y : EReal)) to ℝ≥0∞ using h0 with c hc
    rw [EReal.coe_ennreal_le_coe_ennreal_iff]
    exact le_iInf fun y ↦ EReal.coe_ennreal_le_coe_ennreal_iff.1
      (hc ▸ iInf_le (fun z ↦ (u z : EReal)) y)
  have hliminf : ((liminf (u ∘ x) atTop : ℝ≥0∞) : EReal) =
      liminf ((fun y ↦ (u y : EReal)) ∘ x) atTop := by
    rw [liminf_eq, liminf_eq]; simp only [Function.comp_apply]
    refine le_antisymm ?_ ?_
    · have h0 : (0 : EReal) ≤ sSup {a : EReal | ∀ᶠ n in atTop, a ≤ (u (x n) : EReal)} :=
        le_sSup (Eventually.of_forall fun n ↦ EReal.coe_ennreal_nonneg (u (x n)))
      set E := sSup {a : EReal | ∀ᶠ n in atTop, a ≤ (u (x n) : EReal)}
      lift E to ℝ≥0∞ using h0 with c hc
      rw [EReal.coe_ennreal_le_coe_ennreal_iff]
      exact sSup_le fun b hb ↦ EReal.coe_ennreal_le_coe_ennreal_iff.1
        (hc ▸ le_sSup (hb.mono fun n hn ↦ EReal.coe_ennreal_le_coe_ennreal_iff.2 hn))
    · refine sSup_le fun a ha ↦ ?_
      by_cases ha0 : a ≤ 0
      · exact ha0.trans (EReal.coe_ennreal_nonneg _)
      · push Not at ha0; lift a to ℝ≥0∞ using ha0.le with c
        rw [EReal.coe_ennreal_le_coe_ennreal_iff]
        exact le_sSup (ha.mono fun n hn ↦ EReal.coe_ennreal_le_coe_ennreal_iff.1 hn)
  rw [hliminf, hiInf]; exact hEReal

/-- Thibault–Zagrodny liminf lemma for real-valued functions `u : X → ℝ` bounded below. -/
theorem liminf_eq_iInf_of_tendsto_globalSlope_coe_zero {u : X → ℝ}
    (hbdd : BddBelow (range u)) {x : ℕ → X}
    (hslope : Tendsto (fun n ↦ globalSlope (fun y ↦ (u y : EReal)) (x n)) atTop (𝓝 0))
    (hsum : (∑' n, globalSlope (fun y ↦ (u y : EReal)) (x (n + 1)) *
      edist (x n) (x (n + 1))) < ⊤) : liminf (u ∘ x) atTop = ⨅ y, u y := by
  have hEReal := liminf_eq_iInf_of_tendsto_globalSlope_zero
    (u := fun y ↦ (u y : EReal)) (fun y ↦ EReal.coe_ne_bot (u y)) hslope hsum
  have : Nonempty X := ⟨x 0⟩; obtain ⟨m, hm⟩ := hbdd
  have hiInf : ((⨅ y, u y : ℝ) : EReal) = ⨅ y, (u y : EReal) := by
    refine le_antisymm (le_iInf fun y ↦ EReal.coe_le_coe_iff.2 (ciInf_le ⟨m, hm⟩ y)) ?_
    have hm' : (m : EReal) ≤ ⨅ y, (u y : EReal) :=
      le_iInf fun y ↦ EReal.coe_le_coe_iff.2 (hm (mem_range_self y))
    have htop' : (⨅ y, (u y : EReal)) < ⊤ :=
      (iInf_le (fun y ↦ (u y : EReal)) (x 0)).trans_lt (EReal.coe_lt_top _)
    have hI : ((⨅ y, (u y : EReal)).toReal : EReal) = ⨅ y, (u y : EReal) :=
      EReal.coe_toReal htop'.ne (((EReal.bot_lt_coe m).trans_le hm').ne')
    rw [← hI, EReal.coe_le_coe_iff]
    exact le_ciInf fun y ↦ EReal.coe_le_coe_iff.1 (hI ▸ iInf_le (fun z ↦ (u z : EReal)) y)
  let A : Set ℝ := {a : ℝ | ∀ᶠ n in atTop, a ≤ u (x n)}
  have hS_ne : A.Nonempty := ⟨m, Eventually.of_forall fun n ↦ hm (mem_range_self (x n))⟩
  have hS_ub : ∀ a ∈ A, a ≤ ⨅ y, u y := fun a ha ↦ EReal.coe_le_coe_iff.1 (hiInf ▸ hEReal ▸
    (by rw [liminf_eq]; exact le_sSup (ha.mono fun n hn ↦ EReal.coe_le_coe_iff.2 hn)))
  have hS_bdd : BddAbove A := ⟨⨅ y, u y, hS_ub⟩
  rw [liminf_eq]; simp only [Function.comp_apply]; change sSup A = ⨅ y, u y
  refine le_antisymm (csSup_le hS_ne hS_ub) ?_; by_contra! hlt
  let c : ℝ := (sSup A + ⨅ y, u y) / 2
  have hc1 : sSup A < c := by change sSup A < (sSup A + ⨅ y, u y) / 2; linarith
  have hc2 : (c : EReal) < liminf ((fun y ↦ (u y : EReal)) ∘ x) atTop := by
    rw [hEReal, ← hiInf, EReal.coe_lt_coe_iff]; change (sSup A + ⨅ y, u y) / 2 < ⨅ y, u y; linarith
  rw [liminf_eq, lt_sSup_iff] at hc2; obtain ⟨e, he_ev, hce⟩ := hc2
  exact (not_le_of_gt hc1)
    (le_csSup hS_bdd (he_ev.mono fun _ hn ↦ EReal.coe_le_coe_iff.1 (hce.le.trans hn)))

end ThibaultZagrodny

end Papers.arxiv_2410_00530
