module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Peter Ashwin, Julian Newman and Raphael Römer, "Contrasting chaotic and stochastic forcing: tipping
windows and attractor crises", arXiv:2405.11680 (v1), https://arxiv.org/abs/2405.11680. Original
paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2405_11680/README.md. -/

public import Mathlib.Order.Hom.Set
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Order.MonotoneContinuity
public import Papers.arxiv_2405_11680.UnforcedMap

/-!
# Autonomous Fixed-Point Branches and Global Iteration Limits (`arXiv:2405.11680v1`)

This module formalizes the three continuous monotone fixed-point branches $a^+_\beta$, $a^-_\beta$,
and $r_\beta$ of $f_\beta(x) = \alpha\arctan(x) + \beta$ ($\alpha > 1$), the symmetric fixed point
$a_0 = a^+_0$, their global autonomous forward-iteration limits, and the auxiliary contracting map
$\varphi(x) = f_\beta(x^* + x) - f_\beta(x^*)$ from Section 3 and Appendix A of Ashwin, Newman,
and Römer (`arXiv:2405.11680v1`).

## Main declarations

* `fixedGapIciOrderIso`, `negFixedGapIccOrderIso`: order isomorphisms inverting `fixedGap α`.
* `unforcedAttrPlus`, `unforcedAttrMinus`, `unforcedRepeller`, `symAttrPt`: fixed-point branches
  $a^+_\beta$, $a^-_\beta$, $r_\beta$, and $a_0$.
* `continuousOn_unforcedAttrPlus`, `continuousOn_unforcedAttrMinus`,
  `continuousOn_unforcedRepeller`: continuity and strict monotonicity/antitonicity on domains.
* `tendsto_iterate_unforcedMap_of_ge`, `tendsto_iterate_unforcedMap_gt_critParam`,
  `tendsto_iterate_unforcedMap_Ioi_repeller`, `tendsto_iterate_unforcedMap_Iio_repeller`,
  `tendsto_iterate_unforcedMap_top_eq_unforcedAttrPlus`,
  `tendsto_iterate_unforcedMap_bot_eq_unforcedAttrMinus`: autonomous forward-iteration convergence.
* `auxPhi`, `tendsto_iterate_auxPhi_zero`: auxiliary contraction $\varphi^n(x) \to 0$.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped Topology

namespace Papers.arxiv_2405_11680

/-! ### Order-isomorphism inversion of `fixedGap` and branch definitions -/

private lemma exists_fixedGap_eq_Ici (α : ℝ) {β : ℝ} (hβ : -critParam α ≤ β) :
    ∃ x : Set.Ici (critPt α), fixedGap α x.1 = β := by
  rcases eq_or_lt_of_le hβ with rfl | hlt
  · exact ⟨⟨critPt α, le_rfl⟩, fixedGap_critPt α⟩
  · obtain ⟨R, hR⟩ := tendsto_atTop_atTop.mp (tendsto_fixedGap_atTop α) β
    let M := max R (critPt α)
    have hxM : critPt α ≤ M := le_max_right R (critPt α)
    have hRM : fixedGap α (critPt α) ≤ β := by rw [fixedGap_critPt]; linarith
    have hMR : β ≤ fixedGap α M := hR M (le_max_left R (critPt α))
    obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hxM
      (continuous_fixedGap α).continuousOn ⟨hRM, hMR⟩
    exact ⟨⟨x, hx_mem.1⟩, hx_eq⟩

lemma image_fixedGap_Ici {α : ℝ} (hα : 1 < α) :
    fixedGap α '' Set.Ici (critPt α) = Set.Ici (-critParam α) := by
  ext β
  simp only [mem_image, mem_Ici]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← fixedGap_critPt α]
    exact (strictMonoOn_fixedGap_Ici hα).monotoneOn le_rfl hx hx
  · intro hβ
    obtain ⟨⟨x, hx⟩, hfx⟩ := exists_fixedGap_eq_Ici α hβ
    exact ⟨x, hx, hfx⟩

/-- Order isomorphism `fixedGap α : [x^*, ∞) ≃o [-β^*, ∞)`. -/
noncomputable def fixedGapIciOrderIso {α : ℝ} (hα : 1 < α) :
    Set.Ici (critPt α) ≃o Set.Ici (-critParam α) :=
  (StrictMonoOn.orderIso (fixedGap α) (Set.Ici (critPt α))
    (strictMonoOn_fixedGap_Ici hα)).trans (Set.orderIsoOfEq _ _ (image_fixedGap_Ici hα))

private lemma exists_fixedGap_eq_Icc {α : ℝ} (hα : 1 < α)
    {β : ℝ} (hβ : β ∈ Set.Icc (-critParam α) (critParam α)) :
    ∃ x ∈ Set.Icc (-critPt α) (critPt α), fixedGap α x = β := by
  have hx_le : -critPt α ≤ critPt α := by linarith [critPt_pos hα]
  have hmem : β ∈ Set.Icc (fixedGap α (critPt α)) (fixedGap α (-critPt α)) := by
    rw [fixedGap_critPt, fixedGap_neg_critPt]
    exact hβ
  exact intermediate_value_Icc' hx_le (continuous_fixedGap α).continuousOn hmem

private lemma neg_fixedGap_mem_Icc {α : ℝ} (hα : 1 < α)
    {x : ℝ} (hx : x ∈ Set.Icc (-critPt α) (critPt α)) :
    -fixedGap α x ∈ Set.Icc (-critParam α) (critParam α) := by
  have h1 : fixedGap α (critPt α) ≤ fixedGap α x :=
    (strictAntiOn_fixedGap_Icc hα).antitoneOn hx ⟨by linarith [critPt_pos hα], le_rfl⟩ hx.2
  have h2 : fixedGap α x ≤ fixedGap α (-critPt α) :=
    (strictAntiOn_fixedGap_Icc hα).antitoneOn ⟨le_rfl, by linarith [critPt_pos hα]⟩ hx hx.1
  rw [fixedGap_critPt] at h1
  rw [fixedGap_neg_critPt] at h2
  exact ⟨by linarith, by linarith⟩

private lemma exists_neg_fixedGap_eq_Icc {α : ℝ} (hα : 1 < α)
    (y : Set.Icc (-critParam α) (critParam α)) :
    ∃ x : Set.Icc (-critPt α) (critPt α), -fixedGap α x.1 = y.1 := by
  obtain ⟨hy1, hy2⟩ := y.2
  obtain ⟨x, hx_mem, hx_eq⟩ :=
    exists_fixedGap_eq_Icc hα (β := -y.1) ⟨by linarith, by linarith⟩
  exact ⟨⟨x, hx_mem⟩, by linarith⟩

lemma image_neg_fixedGap_Icc {α : ℝ} (hα : 1 < α) :
    (fun x ↦ -fixedGap α x) '' Set.Icc (-critPt α) (critPt α) =
      Set.Icc (-critParam α) (critParam α) := by
  ext y
  simp only [mem_image, mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact neg_fixedGap_mem_Icc hα hx
  · intro hy
    obtain ⟨⟨x, hx⟩, hfx⟩ := exists_neg_fixedGap_eq_Icc hα ⟨y, hy⟩
    exact ⟨x, hx, hfx⟩

/-- Order isomorphism `-fixedGap α : [-x^*, x^*] ≃o [-β^*, β^*]`. -/
noncomputable def negFixedGapIccOrderIso {α : ℝ} (hα : 1 < α) :
    Set.Icc (-critPt α) (critPt α) ≃o Set.Icc (-critParam α) (critParam α) :=
  (StrictMonoOn.orderIso (fun x ↦ -fixedGap α x) (Set.Icc (-critPt α) (critPt α))
    (fun _ hx _ hy hxy ↦ neg_lt_neg (strictAntiOn_fixedGap_Icc hα hx hy hxy))).trans
    (Set.orderIsoOfEq _ _ (image_neg_fixedGap_Icc hα))

/-- Upper stable fixed-point branch $a^+_\beta \in [x^*, \infty)$ for
$\beta \in [-\beta^*, \infty)$. -/
noncomputable def unforcedAttrPlus (α β : ℝ) : ℝ :=
  if hα : 1 < α then
    ((fixedGapIciOrderIso hα).symm ⟨max β (-critParam α), le_max_right _ _⟩).1
  else 0

private lemma unforcedAttrPlus_eq {α : ℝ} (hα : 1 < α) (β : ℝ) :
    unforcedAttrPlus α β =
      ((fixedGapIciOrderIso hα).symm ⟨max β (-critParam α), le_max_right _ _⟩).1 := by
  rw [unforcedAttrPlus, dite_eq_left]

/-- Lower stable fixed-point branch $a^-_\beta \in (-\infty, -x^*]$ for
$\beta \in (-\infty, \beta^*]$, obtained by reflection symmetry $a^-_\beta = -a^+_{-\beta}$. -/
noncomputable def unforcedAttrMinus (α β : ℝ) : ℝ :=
  -unforcedAttrPlus α (-β)

/-- Definitional unfolding of `unforcedAttrMinus`. -/
lemma unforcedAttrMinus_def (α β : ℝ) :
    unforcedAttrMinus α β = -unforcedAttrPlus α (-β) := rfl

/-- Unstable repelling fixed-point branch $r_\beta \in [-x^*, x^*]$ for
$\beta \in [-\beta^*, \beta^*]$. -/
noncomputable def unforcedRepeller (α β : ℝ) : ℝ :=
  if hα : 1 < α then
    ((negFixedGapIccOrderIso hα).symm
      ⟨max (-critParam α) (min (-β) (critParam α)),
        ⟨le_max_left _ _, max_le (by linarith [critParam_pos hα]) (min_le_right _ _)⟩⟩).1
  else 0

private lemma unforcedRepeller_eq {α : ℝ} (hα : 1 < α) (β : ℝ) :
    unforcedRepeller α β =
      ((negFixedGapIccOrderIso hα).symm
        ⟨max (-critParam α) (min (-β) (critParam α)),
          ⟨le_max_left _ _, max_le (by linarith [critParam_pos hα]) (min_le_right _ _)⟩⟩).1 := by
  rw [unforcedRepeller, dite_eq_left]

/-- Symmetric positive fixed point $a_0 = a^+_0 > x^*$ of $f_0(x) = \alpha \arctan(x)$. -/
noncomputable def symAttrPt (α : ℝ) : ℝ := unforcedAttrPlus α 0

/-- Definitional unfolding of `symAttrPt`. -/
lemma symAttrPt_def (α : ℝ) : symAttrPt α = unforcedAttrPlus α 0 := rfl

lemma unforcedAttrMinus_eq_neg_unforcedAttrPlus (α β : ℝ) :
    unforcedAttrMinus α β = -unforcedAttrPlus α (-β) := rfl

lemma unforcedAttrPlus_eq_neg_unforcedAttrMinus (α β : ℝ) :
    unforcedAttrPlus α β = -unforcedAttrMinus α (-β) := by
  simp [unforcedAttrMinus_def]

lemma critPt_le_unforcedAttrPlus {α : ℝ} (hα : 1 < α) (β : ℝ) :
    critPt α ≤ unforcedAttrPlus α β := by
  rw [unforcedAttrPlus_eq hα]
  exact ((fixedGapIciOrderIso hα).symm _).2

lemma unforcedMap_unforcedAttrPlus {α β : ℝ} (hα : 1 < α) (hβ : -critParam α ≤ β) :
    unforcedMap α β (unforcedAttrPlus α β) = unforcedAttrPlus α β := by
  have hgap : fixedGap α (unforcedAttrPlus α β) = β := by
    rw [unforcedAttrPlus_eq hα]
    have hmax : (⟨max β (-critParam α), le_max_right _ _⟩ : Set.Ici (-critParam α)) =
        ⟨β, hβ⟩ := Subtype.ext (max_eq_left hβ)
    rw [hmax]
    exact congrArg Subtype.val ((fixedGapIciOrderIso hα).apply_symm_apply ⟨β, hβ⟩)
  rw [fixedGap_def] at hgap
  rw [unforcedMap_def]
  linarith

lemma unforcedAttrPlus_unique {α β x : ℝ} (hα : 1 < α) (hβ : -critParam α ≤ β)
    (hx : critPt α ≤ x) (hfix : unforcedMap α β x = x) :
    x = unforcedAttrPlus α β := by
  have hfx : fixedGap α x = β := by
    rw [unforcedMap_def] at hfix
    rw [fixedGap_def]
    linarith
  have hfa : fixedGap α (unforcedAttrPlus α β) = β := by
    have hfix' := unforcedMap_unforcedAttrPlus hα hβ
    rw [unforcedMap_def] at hfix'
    rw [fixedGap_def]
    linarith
  exact (strictMonoOn_fixedGap_Ici hα).injOn hx
    (critPt_le_unforcedAttrPlus hα β) (hfx.trans hfa.symm)

@[simp]
lemma unforcedAttrPlus_neg_critParam {α : ℝ} (hα : 1 < α) :
    unforcedAttrPlus α (-critParam α) = critPt α := by
  symm
  refine unforcedAttrPlus_unique hα le_rfl le_rfl ?_
  rw [unforcedMap_def, critParam_def]
  ring

lemma critPt_lt_unforcedAttrPlus {α β : ℝ} (hα : 1 < α) (hβ : -critParam α < β) :
    critPt α < unforcedAttrPlus α β := by
  refine lt_of_le_of_ne (critPt_le_unforcedAttrPlus hα β) fun heq ↦ hβ.ne' ?_
  have hfix := unforcedMap_unforcedAttrPlus hα hβ.le
  rw [← heq, unforcedMap_def] at hfix
  rw [critParam_def]
  linarith

lemma unforcedAttrPlus_lt_top_range {α β : ℝ} (hα : 1 < α) (hβ : -critParam α ≤ β) :
    unforcedAttrPlus α β < α * (Real.pi / 2) + β := by
  calc unforcedAttrPlus α β
      = unforcedMap α β (unforcedAttrPlus α β) := (unforcedMap_unforcedAttrPlus hα hβ).symm
    _ = α * Real.arctan (unforcedAttrPlus α β) + β := unforcedMap_def _ _ _
    _ < α * (Real.pi / 2) + β := by
        nlinarith [Real.arctan_lt_pi_div_two (unforcedAttrPlus α β)]

lemma strictMonoOn_unforcedAttrPlus {α : ℝ} (hα : 1 < α) :
    StrictMonoOn (unforcedAttrPlus α) (Set.Ici (-critParam α)) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have h1 : fixedGap α (unforcedAttrPlus α β₁) = β₁ := by
    have hfix := unforcedMap_unforcedAttrPlus hα hβ₁
    rw [unforcedMap_def] at hfix
    rw [fixedGap_def]
    linarith
  have h2 : fixedGap α (unforcedAttrPlus α β₂) = β₂ := by
    have hfix := unforcedMap_unforcedAttrPlus hα hβ₂
    rw [unforcedMap_def] at hfix
    rw [fixedGap_def]
    linarith
  by_contra hnot
  have hle : unforcedAttrPlus α β₂ ≤ unforcedAttrPlus α β₁ := le_of_not_gt hnot
  have hle' := (strictMonoOn_fixedGap_Ici hα).monotoneOn
    (critPt_le_unforcedAttrPlus hα β₂) (critPt_le_unforcedAttrPlus hα β₁) hle
  linarith

lemma monotoneOn_unforcedAttrPlus {α : ℝ} (hα : 1 < α) :
    MonotoneOn (unforcedAttrPlus α) (Set.Ici (-critParam α)) :=
  (strictMonoOn_unforcedAttrPlus hα).monotoneOn

/-- `unforcedAttrPlus α` is continuous on $[-\beta^*, \infty)$. -/
theorem continuousOn_unforcedAttrPlus {α : ℝ} (hα : 1 < α) :
    ContinuousOn (unforcedAttrPlus α) (Set.Ici (-critParam α)) := by
  have hcont_inv : Continuous ((fixedGapIciOrderIso hα).symm) :=
    (fixedGapIciOrderIso hα).symm.monotone.continuous_of_surjective
      (fixedGapIciOrderIso hα).symm.surjective
  have hcont_clamp : Continuous (fun β : ℝ ↦
      ((fixedGapIciOrderIso hα).symm ⟨max β (-critParam α), le_max_right _ _⟩).1) :=
    continuous_subtype_val.comp (hcont_inv.comp
      ((continuous_id.max continuous_const).subtype_mk _))
  have heq : EqOn (unforcedAttrPlus α)
      (fun β : ℝ ↦ ((fixedGapIciOrderIso hα).symm ⟨max β (-critParam α), le_max_right _ _⟩).1)
      (Set.Ici (-critParam α)) := fun β _ ↦ unforcedAttrPlus_eq hα β
  exact hcont_clamp.continuousOn.congr heq

lemma unforcedAttrMinus_le_neg_critPt {α : ℝ} (hα : 1 < α) (β : ℝ) :
    unforcedAttrMinus α β ≤ -critPt α := by
  rw [unforcedAttrMinus_def, neg_le_neg_iff]
  exact critPt_le_unforcedAttrPlus hα (-β)

lemma unforcedAttrMinus_lt_neg_critPt {α β : ℝ} (hα : 1 < α) (hβ : β < critParam α) :
    unforcedAttrMinus α β < -critPt α := by
  rw [unforcedAttrMinus_def, neg_lt_neg_iff]
  exact critPt_lt_unforcedAttrPlus hα (by linarith)

lemma bot_range_lt_unforcedAttrMinus {α β : ℝ} (hα : 1 < α) (hβ : β ≤ critParam α) :
    -α * (Real.pi / 2) + β < unforcedAttrMinus α β := by
  have h := unforcedAttrPlus_lt_top_range hα (by linarith : -critParam α ≤ -β)
  rw [unforcedAttrMinus_def]
  linarith

lemma unforcedMap_unforcedAttrMinus {α β : ℝ} (hα : 1 < α) (hβ : β ≤ critParam α) :
    unforcedMap α β (unforcedAttrMinus α β) = unforcedAttrMinus α β := by
  rw [unforcedAttrMinus_def, unforcedMap_neg,
    unforcedMap_unforcedAttrPlus hα (by linarith : -critParam α ≤ -β)]

lemma unforcedAttrMinus_unique {α β x : ℝ} (hα : 1 < α) (hβ : β ≤ critParam α)
    (hx : x ≤ -critPt α) (hfix : unforcedMap α β x = x) :
    x = unforcedAttrMinus α β := by
  have h1 : -x = unforcedAttrPlus α (-β) := by
    refine unforcedAttrPlus_unique hα (by linarith) (by linarith) ?_
    rw [← neg_neg x, unforcedMap_neg, neg_neg] at hfix
    linarith
  rw [unforcedAttrMinus_def]
  linarith

@[simp]
lemma unforcedAttrMinus_critParam {α : ℝ} (hα : 1 < α) :
    unforcedAttrMinus α (critParam α) = -critPt α := by
  rw [unforcedAttrMinus_def, unforcedAttrPlus_neg_critParam hα]

lemma strictMonoOn_unforcedAttrMinus {α : ℝ} (hα : 1 < α) :
    StrictMonoOn (unforcedAttrMinus α) (Set.Iic (critParam α)) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have h1 : -critParam α ≤ -β₂ := neg_le_neg (mem_Iic.mp hβ₂)
  have h2 : -critParam α ≤ -β₁ := neg_le_neg (mem_Iic.mp hβ₁)
  rw [unforcedAttrMinus_def, unforcedAttrMinus_def, neg_lt_neg_iff]
  exact strictMonoOn_unforcedAttrPlus hα h1 h2 (neg_lt_neg hlt)

lemma monotoneOn_unforcedAttrMinus {α : ℝ} (hα : 1 < α) :
    MonotoneOn (unforcedAttrMinus α) (Set.Iic (critParam α)) :=
  (strictMonoOn_unforcedAttrMinus hα).monotoneOn

/-- `unforcedAttrMinus α` is continuous on $(-\infty, \beta^*]$. -/
theorem continuousOn_unforcedAttrMinus {α : ℝ} (hα : 1 < α) :
    ContinuousOn (unforcedAttrMinus α) (Set.Iic (critParam α)) := by
  have h1 : ContinuousOn (fun β : ℝ ↦ unforcedAttrPlus α (-β)) (Set.Iic (critParam α)) :=
    (continuousOn_unforcedAttrPlus hα).comp continuous_neg.continuousOn fun β hβ ↦ by
      simp [mem_Iic.mp hβ]
  exact h1.neg

lemma unforcedRepeller_mem_Icc {α : ℝ} (hα : 1 < α) (β : ℝ) :
    unforcedRepeller α β ∈ Set.Icc (-critPt α) (critPt α) := by
  rw [unforcedRepeller_eq hα]
  exact ((negFixedGapIccOrderIso hα).symm _).2

lemma unforcedMap_unforcedRepeller {α β : ℝ} (hα : 1 < α)
    (hβ : β ∈ Set.Icc (-critParam α) (critParam α)) :
    unforcedMap α β (unforcedRepeller α β) = unforcedRepeller α β := by
  have hnegβ : -β ∈ Set.Icc (-critParam α) (critParam α) :=
    ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  have hclamp : max (-critParam α) (min (-β) (critParam α)) = -β := by
    rw [min_eq_left hnegβ.2, max_eq_right hnegβ.1]
  have hgap : -fixedGap α (unforcedRepeller α β) = -β := by
    rw [unforcedRepeller_eq hα]
    have hsub : (⟨max (-critParam α) (min (-β) (critParam α)),
        ⟨le_max_left _ _, max_le (by linarith [critParam_pos hα]) (min_le_right _ _)⟩⟩ :
        Set.Icc (-critParam α) (critParam α)) = ⟨-β, hnegβ⟩ := Subtype.ext hclamp
    rw [hsub]
    exact congrArg Subtype.val ((negFixedGapIccOrderIso hα).apply_symm_apply ⟨-β, hnegβ⟩)
  rw [fixedGap_def] at hgap
  rw [unforcedMap_def]
  linarith

lemma unforcedRepeller_unique {α β x : ℝ} (hα : 1 < α)
    (hβ : β ∈ Set.Icc (-critParam α) (critParam α))
    (hx : x ∈ Set.Icc (-critPt α) (critPt α))
    (hfix : unforcedMap α β x = x) :
    x = unforcedRepeller α β := by
  have hfx : fixedGap α x = β := by
    rw [unforcedMap_def] at hfix
    rw [fixedGap_def]
    linarith
  have hfr : fixedGap α (unforcedRepeller α β) = β := by
    have hfix' := unforcedMap_unforcedRepeller hα hβ
    rw [unforcedMap_def] at hfix'
    rw [fixedGap_def]
    linarith
  exact (strictAntiOn_fixedGap_Icc hα).injOn hx
    (unforcedRepeller_mem_Icc hα β) (hfx.trans hfr.symm)

@[simp]
lemma unforcedRepeller_neg_critParam {α : ℝ} (hα : 1 < α) :
    unforcedRepeller α (-critParam α) = critPt α := by
  symm
  refine unforcedRepeller_unique hα ⟨le_rfl, by linarith [critParam_pos hα]⟩
    ⟨by linarith [critPt_pos hα], le_rfl⟩ ?_
  rw [unforcedMap_def, critParam_def]
  ring

@[simp]
lemma unforcedRepeller_critParam {α : ℝ} (hα : 1 < α) :
    unforcedRepeller α (critParam α) = -critPt α := by
  symm
  refine unforcedRepeller_unique hα ⟨by linarith [critParam_pos hα], le_rfl⟩
    ⟨le_rfl, by linarith [critPt_pos hα]⟩ ?_
  rw [unforcedMap_def, Real.arctan_neg, critParam_def]
  ring

@[simp]
lemma unforcedRepeller_zero {α : ℝ} (hα : 1 < α) :
    unforcedRepeller α 0 = 0 := by
  have hb := (critParam_pos hα).le
  have hx := (critPt_pos hα).le
  symm
  refine unforcedRepeller_unique hα ⟨by linarith, hb⟩ ⟨by linarith, hx⟩ ?_
  simp [unforcedMap_def]

lemma unforcedRepeller_neg {α β : ℝ} (hα : 1 < α)
    (hβ : β ∈ Set.Icc (-critParam α) (critParam α)) :
    unforcedRepeller α (-β) = -unforcedRepeller α β := by
  have hβ' : -β ∈ Set.Icc (-critParam α) (critParam α) :=
    ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  have hr := unforcedRepeller_mem_Icc hα β
  refine (unforcedRepeller_unique hα hβ' ⟨by linarith [hr.2], by linarith [hr.1]⟩ ?_).symm
  simp only [unforcedMap_neg, neg_neg, unforcedMap_unforcedRepeller hα hβ]

lemma strictAntiOn_unforcedRepeller {α : ℝ} (hα : 1 < α) :
    StrictAntiOn (unforcedRepeller α) (Set.Icc (-critParam α) (critParam α)) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have h1 : fixedGap α (unforcedRepeller α β₁) = β₁ := by
    have hfix := unforcedMap_unforcedRepeller hα hβ₁
    rw [unforcedMap_def] at hfix
    rw [fixedGap_def]
    linarith
  have h2 : fixedGap α (unforcedRepeller α β₂) = β₂ := by
    have hfix := unforcedMap_unforcedRepeller hα hβ₂
    rw [unforcedMap_def] at hfix
    rw [fixedGap_def]
    linarith
  by_contra hnot
  have hle : unforcedRepeller α β₁ ≤ unforcedRepeller α β₂ := le_of_not_gt hnot
  have hge := (strictAntiOn_fixedGap_Icc hα).antitoneOn
    (unforcedRepeller_mem_Icc hα β₁) (unforcedRepeller_mem_Icc hα β₂) hle
  linarith

lemma antitoneOn_unforcedRepeller {α : ℝ} (hα : 1 < α) :
    AntitoneOn (unforcedRepeller α) (Set.Icc (-critParam α) (critParam α)) :=
  (strictAntiOn_unforcedRepeller hα).antitoneOn

lemma unforcedRepeller_lt_critPt {α β : ℝ} (hα : 1 < α)
    (hβ1 : -critParam α < β) (hβ2 : β ≤ critParam α) :
    unforcedRepeller α β < critPt α := by
  rw [← unforcedRepeller_neg_critParam hα]
  exact strictAntiOn_unforcedRepeller hα ⟨le_rfl, by linarith [critParam_pos hα]⟩
    ⟨hβ1.le, hβ2⟩ hβ1

lemma neg_critPt_lt_unforcedRepeller {α β : ℝ} (hα : 1 < α)
    (hβ1 : -critParam α ≤ β) (hβ2 : β < critParam α) :
    -critPt α < unforcedRepeller α β := by
  rw [← unforcedRepeller_critParam hα]
  exact strictAntiOn_unforcedRepeller hα ⟨hβ1, hβ2.le⟩
    ⟨by linarith [critParam_pos hα], le_rfl⟩ hβ2

lemma unforcedRepeller_le_unforcedAttrPlus {α β : ℝ} (hα : 1 < α) :
    unforcedRepeller α β ≤ unforcedAttrPlus α β :=
  (unforcedRepeller_mem_Icc hα β).2.trans (critPt_le_unforcedAttrPlus hα β)

lemma unforcedRepeller_lt_unforcedAttrPlus {α β : ℝ} (hα : 1 < α)
    (hβ : -critParam α < β) :
    unforcedRepeller α β < unforcedAttrPlus α β :=
  lt_of_le_of_lt (unforcedRepeller_mem_Icc hα β).2 (critPt_lt_unforcedAttrPlus hα hβ)

lemma unforcedAttrMinus_lt_unforcedRepeller {α β : ℝ} (hα : 1 < α)
    (hβ : β < critParam α) :
    unforcedAttrMinus α β < unforcedRepeller α β :=
  lt_of_lt_of_le (unforcedAttrMinus_lt_neg_critPt hα hβ) (unforcedRepeller_mem_Icc hα β).1

lemma critPt_lt_symAttrPt {α : ℝ} (hα : 1 < α) : critPt α < symAttrPt α :=
  critPt_lt_unforcedAttrPlus hα (neg_lt_zero.mpr (critParam_pos hα))

lemma symAttrPt_pos {α : ℝ} (hα : 1 < α) : 0 < symAttrPt α :=
  (critPt_pos hα).trans (critPt_lt_symAttrPt hα)

@[simp]
lemma unforcedMap_zero_symAttrPt {α : ℝ} (hα : 1 < α) :
    unforcedMap α 0 (symAttrPt α) = symAttrPt α :=
  unforcedMap_unforcedAttrPlus hα (by linarith [critParam_pos hα])

@[simp]
lemma unforcedAttrMinus_zero (α : ℝ) :
    unforcedAttrMinus α 0 = -symAttrPt α := by
  simp [unforcedAttrMinus_def, symAttrPt_def]

/-- `unforcedRepeller α` is continuous on $[-\beta^*, \beta^*]$. -/
theorem continuousOn_unforcedRepeller {α : ℝ} (hα : 1 < α) :
    ContinuousOn (unforcedRepeller α) (Set.Icc (-critParam α) (critParam α)) := by
  have hcont_inv : Continuous ((negFixedGapIccOrderIso hα).symm) :=
    (negFixedGapIccOrderIso hα).symm.monotone.continuous_of_surjective
      (negFixedGapIccOrderIso hα).symm.surjective
  have hcont_clamp : Continuous (fun β : ℝ ↦
      ((negFixedGapIccOrderIso hα).symm
        ⟨max (-critParam α) (min (-β) (critParam α)),
          ⟨le_max_left _ _, max_le (by linarith [critParam_pos hα]) (min_le_right _ _)⟩⟩).1) :=
    continuous_subtype_val.comp (hcont_inv.comp
      ((continuous_const.max (continuous_neg.min continuous_const)).subtype_mk _))
  exact hcont_clamp.continuousOn.congr fun β _ ↦ unforcedRepeller_eq hα β

/-! ### Dynamics and iteration limits of the unforced family $f_\beta$ -/

lemma sub_self_eq_beta_sub_fixedGap (α β x : ℝ) :
    unforcedMap α β x - x = β - fixedGap α x := by
  rw [unforcedMap_def, fixedGap_def]
  ring

/-- For $\beta \ge -\beta^*$ and $x \ge a^+_\beta$, $a^+_\beta \le f_\beta(x) \le x$. -/
lemma unforcedMap_le_self_of_ge {α β x : ℝ} (hα : 1 < α) (hβ : -critParam α ≤ β)
    (hx : unforcedAttrPlus α β ≤ x) :
    unforcedAttrPlus α β ≤ unforcedMap α β x ∧ unforcedMap α β x ≤ x := by
  have ha_ge : critPt α ≤ unforcedAttrPlus α β := critPt_le_unforcedAttrPlus hα β
  have hx_ge : critPt α ≤ x := ha_ge.trans hx
  have hmono : unforcedAttrPlus α β ≤ unforcedMap α β x := by
    calc unforcedAttrPlus α β = unforcedMap α β (unforcedAttrPlus α β) :=
          (unforcedMap_unforcedAttrPlus hα hβ).symm
      _ ≤ unforcedMap α β x := (strictMono_unforcedMap (by linarith) β).monotone hx
  have hgap : β ≤ fixedGap α x := by
    have hfa : fixedGap α (unforcedAttrPlus α β) = β := by
      have hfix := unforcedMap_unforcedAttrPlus hα hβ
      rw [unforcedMap_def] at hfix
      rw [fixedGap_def]
      linarith
    rw [← hfa]
    exact (strictMonoOn_fixedGap_Ici hα).monotoneOn ha_ge hx_ge hx
  exact ⟨hmono, by linarith [sub_self_eq_beta_sub_fixedGap α β x]⟩

/-- For $\beta > -\beta^*$ and $x^* \le x < a^+_\beta$, $x < f_\beta(x) < a^+_\beta$. -/
lemma self_lt_unforcedMap_of_Ico {α β x : ℝ} (hα : 1 < α)
    (hx1 : critPt α ≤ x) (hx2 : x < unforcedAttrPlus α β) :
    x < unforcedMap α β x ∧ unforcedMap α β x < unforcedAttrPlus α β := by
  have hβ : -critParam α ≤ β := by
    by_contra hlt
    push Not at hlt
    have heq : unforcedAttrPlus α β = critPt α := by
      rw [unforcedAttrPlus_eq hα]
      have hmax : max β (-critParam α) = -critParam α := max_eq_right hlt.le
      rw [show (⟨max β (-critParam α), le_max_right _ _⟩ : Set.Ici (-critParam α)) =
          ⟨-critParam α, le_rfl⟩ from Subtype.ext hmax]
      have ha : (fixedGapIciOrderIso hα).symm ⟨-critParam α, le_rfl⟩ = ⟨critPt α, le_rfl⟩ := by
        apply (fixedGapIciOrderIso hα).injective
        rw [(fixedGapIciOrderIso hα).apply_symm_apply]
        exact Subtype.ext (fixedGap_critPt α).symm
      exact congrArg Subtype.val ha
    linarith
  have hfa : fixedGap α (unforcedAttrPlus α β) = β := by
    have hfix := unforcedMap_unforcedAttrPlus hα hβ
    rw [unforcedMap_def] at hfix
    rw [fixedGap_def]
    linarith
  have hgap : fixedGap α x < β := by
    rw [← hfa]
    exact strictMonoOn_fixedGap_Ici hα hx1 (critPt_le_unforcedAttrPlus hα β) hx2
  have hlt1 : x < unforcedMap α β x := by linarith [sub_self_eq_beta_sub_fixedGap α β x]
  have hlt2 : unforcedMap α β x < unforcedAttrPlus α β := by
    calc unforcedMap α β x < unforcedMap α β (unforcedAttrPlus α β) :=
          strictMono_unforcedMap (by linarith) β hx2
      _ = unforcedAttrPlus α β := unforcedMap_unforcedAttrPlus hα hβ
  exact ⟨hlt1, hlt2⟩

/-- For $-\beta^* < \beta \le \beta^*$ and $r_\beta < x < a^+_\beta$,
$x < f_\beta(x) < a^+_\beta$. -/
lemma self_lt_unforcedMap_of_repeller_lt {α β x : ℝ} (hα : 1 < α)
    (hβ1 : -critParam α < β) (hβ2 : β ≤ critParam α)
    (hx1 : unforcedRepeller α β < x) (hx2 : x < unforcedAttrPlus α β) :
    x < unforcedMap α β x ∧ unforcedMap α β x < unforcedAttrPlus α β := by
  rcases le_or_gt (critPt α) x with hx_ge | hx_lt
  · exact self_lt_unforcedMap_of_Ico hα hx_ge hx2
  · have hlt2 : unforcedMap α β x < unforcedAttrPlus α β :=
      (strictMono_unforcedMap (by linarith) β hx2).trans_eq
        (unforcedMap_unforcedAttrPlus hα hβ1.le)
    have hfr : fixedGap α (unforcedRepeller α β) = β := by
      have hfix := unforcedMap_unforcedRepeller hα ⟨hβ1.le, hβ2⟩
      rw [unforcedMap_def] at hfix
      rw [fixedGap_def]
      linarith
    have hgap : fixedGap α x < β := by
      rw [← hfr]
      exact strictAntiOn_fixedGap_Icc hα (unforcedRepeller_mem_Icc hα β)
        ⟨(unforcedRepeller_mem_Icc hα β).1.trans hx1.le, hx_lt.le⟩ hx1
    exact ⟨by linarith [sub_self_eq_beta_sub_fixedGap α β x], hlt2⟩

/-- For $\beta > \beta^*$ and every $x \in \mathbb{R}$ with $x < a^+_\beta$,
$x < f_\beta(x) < a^+_\beta$. -/
lemma self_lt_unforcedMap_of_gt_critParam {α β x : ℝ} (hα : 1 < α) (hβ : critParam α < β)
    (hx : x < unforcedAttrPlus α β) :
    x < unforcedMap α β x ∧ unforcedMap α β x < unforcedAttrPlus α β := by
  have hβ_ge : -critParam α ≤ β := by linarith [critParam_pos hα]
  have hlt2 : unforcedMap α β x < unforcedAttrPlus α β := by
    calc unforcedMap α β x < unforcedMap α β (unforcedAttrPlus α β) :=
          strictMono_unforcedMap (by linarith) β hx
      _ = unforcedAttrPlus α β := unforcedMap_unforcedAttrPlus hα hβ_ge
  rcases le_or_gt (critPt α) x with hx_ge | hx_lt
  · exact ⟨(self_lt_unforcedMap_of_Ico hα hx_ge hx).1, hlt2⟩
  · have hgap_le : fixedGap α x ≤ critParam α := by
      rcases le_or_gt (-critPt α) x with hx_neg | hx_neg
      · rw [← fixedGap_neg_critPt α]
        exact (strictAntiOn_fixedGap_Icc hα).antitoneOn
          ⟨le_rfl, by linarith [critPt_pos hα]⟩ ⟨hx_neg, hx_lt.le⟩ hx_neg
      · rw [← fixedGap_neg_critPt α]
        exact (strictMonoOn_fixedGap_Iic hα).monotoneOn hx_neg.le le_rfl hx_neg.le
    exact ⟨by linarith [sub_self_eq_beta_sub_fixedGap α β x], hlt2⟩

private lemma unforcedMap_fix_of_tendsto_iterate {α β x L : ℝ}
    (hL : Tendsto (fun n : ℕ ↦ (unforcedMap α β)^[n] x) atTop (𝓝 L)) :
    unforcedMap α β L = L := by
  have hshift : Tendsto (fun n : ℕ ↦ (unforcedMap α β)^[n + 1] x) atTop (𝓝 L) :=
    (tendsto_add_atTop_iff_nat 1).mpr hL
  have hcont : Tendsto (fun n : ℕ ↦ unforcedMap α β ((unforcedMap α β)^[n] x)) atTop
      (𝓝 (unforcedMap α β L)) :=
    ((continuous_unforcedMap α).comp
      (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp hL
  exact tendsto_nhds_unique hcont
    (hshift.congr fun n ↦ iterate_succ_apply' (unforcedMap α β) n x)

/-- For every $\beta \ge -\beta^*$ and $x \ge a^+_\beta$, the iterates $f_\beta^n(x)$ decrease
monotonically to $a^+_\beta$ as $n \to \infty$. -/
theorem tendsto_iterate_unforcedMap_of_ge {α β x : ℝ} (hα : 1 < α) (hβ : -critParam α ≤ β)
    (hx : unforcedAttrPlus α β ≤ x) :
    Tendsto (fun n : ℕ ↦ (unforcedMap α β)^[n] x) atTop (𝓝 (unforcedAttrPlus α β)) := by
  have hinv : ∀ n : ℕ, unforcedAttrPlus α β ≤ (unforcedMap α β)^[n] x := by
    intro n
    induction n with
    | zero => exact hx
    | succ k ih =>
      rw [iterate_succ_apply']
      exact (unforcedMap_le_self_of_ge hα hβ ih).1
  have hanti : Antitone (fun n : ℕ ↦ (unforcedMap α β)^[n] x) := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    rw [iterate_succ_apply']
    exact (unforcedMap_le_self_of_ge hα hβ (hinv n)).2
  have hbdd : BddBelow (Set.range (fun n : ℕ ↦ (unforcedMap α β)^[n] x)) :=
    ⟨unforcedAttrPlus α β, by rintro _ ⟨n, rfl⟩; exact hinv n⟩
  set L := ⨅ n : ℕ, (unforcedMap α β)^[n] x
  have hL : Tendsto (fun n : ℕ ↦ (unforcedMap α β)^[n] x) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hanti hbdd
  have hL_ge : critPt α ≤ L :=
    (critPt_le_unforcedAttrPlus hα β).trans (le_ciInf hinv)
  rw [unforcedAttrPlus_unique hα hβ hL_ge (unforcedMap_fix_of_tendsto_iterate hL)] at hL
  exact hL

/-- For $-\beta^* < \beta \le \beta^*$ and $x > r_\beta$, $f_\beta^n(x) \to a^+_\beta$. -/
theorem tendsto_iterate_unforcedMap_Ioi_repeller {α β x : ℝ} (hα : 1 < α)
    (hβ1 : -critParam α < β) (hβ2 : β ≤ critParam α) (hx : unforcedRepeller α β < x) :
    Tendsto (fun n : ℕ ↦ (unforcedMap α β)^[n] x) atTop (𝓝 (unforcedAttrPlus α β)) := by
  rcases le_or_gt (unforcedAttrPlus α β) x with hx_ge | hx_lt
  · exact tendsto_iterate_unforcedMap_of_ge hα hβ1.le hx_ge
  · have hinv : ∀ n : ℕ,
        unforcedRepeller α β < (unforcedMap α β)^[n] x ∧
          (unforcedMap α β)^[n] x ≤ unforcedAttrPlus α β := by
      intro n
      induction n with
      | zero => exact ⟨hx, hx_lt.le⟩
      | succ k ih =>
        rw [iterate_succ_apply']
        refine ⟨?_, ?_⟩
        · calc unforcedRepeller α β
              = unforcedMap α β (unforcedRepeller α β) :=
                (unforcedMap_unforcedRepeller hα ⟨hβ1.le, hβ2⟩).symm
            _ < unforcedMap α β ((unforcedMap α β)^[k] x) :=
                strictMono_unforcedMap (by linarith) β ih.1
        · calc unforcedMap α β ((unforcedMap α β)^[k] x)
              ≤ unforcedMap α β (unforcedAttrPlus α β) :=
                (strictMono_unforcedMap (by linarith) β).monotone ih.2
            _ = unforcedAttrPlus α β := unforcedMap_unforcedAttrPlus hα hβ1.le
    have hmono : Monotone (fun n : ℕ ↦ (unforcedMap α β)^[n] x) := by
      refine monotone_nat_of_le_succ fun n ↦ ?_
      rw [iterate_succ_apply']
      rcases eq_or_lt_of_le (hinv n).2 with heq | hlt
      · rw [heq, unforcedMap_unforcedAttrPlus hα hβ1.le]
      · exact (self_lt_unforcedMap_of_repeller_lt hα hβ1 hβ2 (hinv n).1 hlt).1.le
    have hbdd : BddAbove (Set.range (fun n : ℕ ↦ (unforcedMap α β)^[n] x)) :=
      ⟨unforcedAttrPlus α β, by rintro _ ⟨n, rfl⟩; exact (hinv n).2⟩
    set L := ⨆ n : ℕ, (unforcedMap α β)^[n] x
    have hL : Tendsto (fun n : ℕ ↦ (unforcedMap α β)^[n] x) atTop (𝓝 L) :=
      tendsto_atTop_ciSup hmono hbdd
    have hL_gt : unforcedRepeller α β < L := lt_of_lt_of_le hx (le_ciSup hbdd 0)
    have hL_fix := unforcedMap_fix_of_tendsto_iterate hL
    have hL_ge_crit : critPt α ≤ L := by
      by_contra hlt
      push Not at hlt
      have h1 := (self_lt_unforcedMap_of_repeller_lt hα hβ1 hβ2 hL_gt
        (hlt.trans (critPt_lt_unforcedAttrPlus hα hβ1))).1
      linarith
    rw [unforcedAttrPlus_unique hα hβ1.le hL_ge_crit hL_fix] at hL
    exact hL

/-- For $-\beta^* \le \beta < \beta^*$ and $x < r_\beta$, $f_\beta^n(x) \to a^-_\beta$. -/
theorem tendsto_iterate_unforcedMap_Iio_repeller {α β x : ℝ} (hα : 1 < α)
    (hβ1 : -critParam α ≤ β) (hβ2 : β < critParam α) (hx : x < unforcedRepeller α β) :
    Tendsto (fun n : ℕ ↦ (unforcedMap α β)^[n] x) atTop (𝓝 (unforcedAttrMinus α β)) := by
  have hneg : ∀ n : ℕ, (unforcedMap α β)^[n] x = -(unforcedMap α (-β))^[n] (-x) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', ih, unforcedMap_neg, iterate_succ_apply']
  simp_rw [hneg, unforcedAttrMinus_def]
  have hr : unforcedRepeller α (-β) < -x := by
    rw [unforcedRepeller_neg hα ⟨hβ1, hβ2.le⟩]
    linarith
  exact (tendsto_iterate_unforcedMap_Ioi_repeller hα (by linarith) (by linarith) hr).neg

/-- For every $\beta > \beta^*$ and every $x \in \mathbb{R}$, the iterates $f_\beta^n(x)$ converge
to the unique global fixed point $a^+_\beta$ as $n \to \infty$. -/
theorem tendsto_iterate_unforcedMap_of_gt_critParam {α β : ℝ} (hα : 1 < α)
    (hβ : critParam α < β) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (unforcedMap α β)^[n] x) atTop (𝓝 (unforcedAttrPlus α β)) := by
  have hβ_ge : -critParam α ≤ β := by linarith [critParam_pos hα]
  rcases le_or_gt (unforcedAttrPlus α β) x with hx | hx
  · exact tendsto_iterate_unforcedMap_of_ge hα hβ_ge hx
  · have hinv : ∀ n : ℕ, (unforcedMap α β)^[n] x ≤ unforcedAttrPlus α β := by
      intro n
      induction n with
      | zero => exact hx.le
      | succ k ih =>
        rw [iterate_succ_apply']
        calc unforcedMap α β ((unforcedMap α β)^[k] x)
            ≤ unforcedMap α β (unforcedAttrPlus α β) :=
              (strictMono_unforcedMap (by linarith) β).monotone ih
          _ = unforcedAttrPlus α β := unforcedMap_unforcedAttrPlus hα hβ_ge
    have hmono : Monotone (fun n : ℕ ↦ (unforcedMap α β)^[n] x) := by
      refine monotone_nat_of_le_succ fun n ↦ ?_
      rw [iterate_succ_apply']
      rcases eq_or_lt_of_le (hinv n) with heq | hlt
      · rw [heq, unforcedMap_unforcedAttrPlus hα hβ_ge]
      · exact (self_lt_unforcedMap_of_gt_critParam hα hβ hlt).1.le
    have hbdd : BddAbove (Set.range (fun n : ℕ ↦ (unforcedMap α β)^[n] x)) :=
      ⟨unforcedAttrPlus α β, by rintro _ ⟨n, rfl⟩; exact hinv n⟩
    set L := ⨆ n : ℕ, (unforcedMap α β)^[n] x
    have hL : Tendsto (fun n : ℕ ↦ (unforcedMap α β)^[n] x) atTop (𝓝 L) :=
      tendsto_atTop_ciSup hmono hbdd
    have hL_fix := unforcedMap_fix_of_tendsto_iterate hL
    have hL_ge : critPt α ≤ L := by
      by_contra hlt
      have h1 := (self_lt_unforcedMap_of_gt_critParam hα hβ
        ((lt_of_not_ge hlt).trans_le (critPt_le_unforcedAttrPlus hα β))).1
      linarith
    rw [unforcedAttrPlus_unique hα hβ_ge hL_ge hL_fix] at hL
    exact hL

/-- For every $\beta < -\beta^*$ and every $x \in \mathbb{R}$, the iterates $f_\beta^n(x)$ converge
to the unique global fixed point $a^-_\beta$ as $n \to \infty$. -/
theorem tendsto_iterate_unforcedMap_of_lt_neg_critParam {α β : ℝ} (hα : 1 < α)
    (hβ : β < -critParam α) (x : ℝ) :
    Tendsto (fun n : ℕ ↦ (unforcedMap α β)^[n] x) atTop (𝓝 (unforcedAttrMinus α β)) := by
  have hneg : ∀ n : ℕ, (unforcedMap α β)^[n] x = -(unforcedMap α (-β))^[n] (-x) := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [iterate_succ_apply', ih, unforcedMap_neg, iterate_succ_apply']
  simp_rw [hneg, unforcedAttrMinus_def]
  exact (tendsto_iterate_unforcedMap_of_gt_critParam hα (by linarith) (-x)).neg

/-- For $\beta \ge -\beta^*$, iterating $f_\beta$ from $f_\beta(+\infty)$ converges to $a^+_\beta$.
-/
theorem tendsto_iterate_unforcedMap_top_eq_unforcedAttrPlus {α β : ℝ} (hα : 1 < α)
    (hβ : -critParam α ≤ β) :
    Tendsto (fun n : ℕ ↦ (unforcedMap α β)^[n] (extFiberMap α β ⊤))
      atTop (𝓝 (unforcedAttrPlus α β)) := by
  rw [extFiberMap_top]
  exact tendsto_iterate_unforcedMap_of_ge hα hβ (unforcedAttrPlus_lt_top_range hα hβ).le

/-- For $\beta \le \beta^*$, iterating $f_\beta$ from $f_\beta(-\infty)$ converges to $a^-_\beta$.
-/
theorem tendsto_iterate_unforcedMap_bot_eq_unforcedAttrMinus {α β : ℝ} (hα : 1 < α)
    (hβ : β ≤ critParam α) :
    Tendsto (fun n : ℕ ↦ (unforcedMap α β)^[n] (extFiberMap α β ⊥))
      atTop (𝓝 (unforcedAttrMinus α β)) := by
  have hneg : ∀ n : ℕ, (unforcedMap α β)^[n] (extFiberMap α β ⊥) =
      -((unforcedMap α (-β))^[n] (extFiberMap α (-β) ⊤)) := by
    intro n
    have h0 : extFiberMap α β ⊥ = -extFiberMap α (-β) ⊤ := by
      simp [extFiberMap_bot, extFiberMap_top]
      ring
    rw [h0]
    induction n with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', ih, unforcedMap_neg, iterate_succ_apply']
  simp_rw [hneg, unforcedAttrMinus_def]
  exact (tendsto_iterate_unforcedMap_top_eq_unforcedAttrPlus hα (by linarith)).neg

/-! ### Auxiliary contracting map $\varphi$ -/

/-- Auxiliary map $\varphi(x) = \alpha \arctan(x^* + x) - \alpha \arctan(x^*) =
f_\beta(x^* + x) - f_\beta(x^*)$ on $[0, \infty)$. -/
noncomputable def auxPhi (α x : ℝ) : ℝ :=
  α * Real.arctan (critPt α + x) - α * Real.arctan (critPt α)

/-- Definitional unfolding of `auxPhi`. -/
lemma auxPhi_def (α x : ℝ) :
    auxPhi α x = α * Real.arctan (critPt α + x) - α * Real.arctan (critPt α) := rfl

lemma auxPhi_eq_unforcedMap_sub (α β x : ℝ) :
    auxPhi α x = unforcedMap α β (critPt α + x) - unforcedMap α β (critPt α) := by
  simp [auxPhi_def, unforcedMap_def]

lemma monotone_auxPhi {α : ℝ} (hα : 0 < α) : Monotone (auxPhi α) := fun _ _ h ↦ by
  simp only [auxPhi_def, sub_le_sub_iff_right]
  exact mul_le_mul_of_nonneg_left (Real.arctan_strictMono.monotone (by linarith)) hα.le

@[simp]
lemma auxPhi_zero (α : ℝ) : auxPhi α 0 = 0 := by
  simp [auxPhi_def]

lemma auxPhi_nonneg {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) : 0 ≤ auxPhi α x := by
  simpa using monotone_auxPhi hα hx

lemma unforcedMap_neg_critParam_critPt {α : ℝ} (hα : 1 < α) :
    unforcedMap α (-critParam α) (critPt α) = critPt α := by
  simpa [unforcedAttrPlus_neg_critParam hα] using unforcedMap_unforcedAttrPlus hα le_rfl

lemma iterate_auxPhi_eq {α : ℝ} (hα : 1 < α) (x : ℝ) (n : ℕ) :
    (auxPhi α)^[n] x = (unforcedMap α (-critParam α))^[n] (critPt α + x) - critPt α := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply', ih]
    have heq : critPt α + ((unforcedMap α (-critParam α))^[k] (critPt α + x) - critPt α) =
        (unforcedMap α (-critParam α))^[k] (critPt α + x) := by ring
    rw [auxPhi_eq_unforcedMap_sub α (-critParam α), heq, unforcedMap_neg_critParam_critPt hα]

/-- Extended-real one-step image of $+\infty$ under $\varphi$, namely
$\varphi(\infty) = \alpha \frac{\pi}{2} - \alpha \arctan(x^*) > 0$. -/
noncomputable def auxPhiTop (α : ℝ) : ℝ :=
  α * (Real.pi / 2) - α * Real.arctan (critPt α)

/-- Definitional unfolding of `auxPhiTop`. -/
lemma auxPhiTop_def (α : ℝ) :
    auxPhiTop α = α * (Real.pi / 2) - α * Real.arctan (critPt α) := rfl

lemma auxPhiTop_pos {α : ℝ} (hα : 0 < α) : 0 < auxPhiTop α := by
  rw [auxPhiTop_def]
  nlinarith [Real.arctan_lt_pi_div_two (critPt α)]

lemma auxPhi_le_auxPhiTop {α : ℝ} (hα : 0 < α) (x : ℝ) : auxPhi α x ≤ auxPhiTop α := by
  rw [auxPhi_def, auxPhiTop_def]
  nlinarith [Real.arctan_lt_pi_div_two (critPt α + x)]

/-- For every $x \ge 0$, $\varphi^n(x) \to 0$ as $n \to \infty$. -/
theorem tendsto_iterate_auxPhi_zero {α x : ℝ} (hα : 1 < α) (hx : 0 ≤ x) :
    Tendsto (fun n : ℕ ↦ (auxPhi α)^[n] x) atTop (𝓝 0) := by
  simp_rw [iterate_auxPhi_eq hα x]
  have hx' : unforcedAttrPlus α (-critParam α) ≤ critPt α + x := by
    rw [unforcedAttrPlus_neg_critParam hα]
    linarith
  have ht := tendsto_iterate_unforcedMap_of_ge hα le_rfl hx'
  rw [unforcedAttrPlus_neg_critParam hα] at ht
  simpa using ht.sub_const (critPt α)

/-- For $n \ge 1$, the shifted $\varphi^n(\infty) = \varphi^{n-1}(\varphi(\infty)) \to 0$. -/
theorem tendsto_iterate_auxPhiTop_zero {α : ℝ} (hα : 1 < α) :
    Tendsto (fun n : ℕ ↦ (auxPhi α)^[n] (auxPhiTop α)) atTop (𝓝 0) :=
  tendsto_iterate_auxPhi_zero hα (auxPhiTop_pos (by linarith)).le

end Papers.arxiv_2405_11680
