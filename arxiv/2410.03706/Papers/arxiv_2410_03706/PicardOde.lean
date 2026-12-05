module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Krame Kadurha, "Topological
   Foundations of Reinforcement Learning", arXiv:2410.03706 (v1),
   https://arxiv.org/abs/2410.03706. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.ExistUnique
public import Papers.arxiv_2410_03706.ContractionMappings

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Picard–Lindelöf Theorem and ODE Iteration

Formalization of compiled Chapter 2, Section 2.3 (`chapter1.tex`
lines 245–335) of *Topological Foundations of Reinforcement Learning* (`arXiv:2410.03706v1`) under
standard Lean axioms (`introduction.tex` compiles as Chapter 1 in `main.tex`, so `chapter1.tex`
compiles as Chapter 2 with `[subsection]` numbering).

## Main declarations

- `ivp_hasDerivWithinAt_iff_picard_Icc`, `picard_lindelof_open_domain`,
  `peanoBranch_ne_zero_on_Icc`: Volterra integral equivalence, open-domain Picard–Lindelöf, and
  Peano non-uniqueness branch without Lipschitz continuity.
- `PicardBall`, `picardBallOp`, `picardBallFixedPoint`, `picard_ball_convergence_and_uniqueness`,
  `tendsto_iterate_picardBallOp`, `apriori_dist_picardBallOp_le`,
  `aposteriori_dist_picardBallOp_succ_le`, `not_contractingWith_picardBallOp_boundary`: Picard ball
  ($hL < 1$ convergence from $y_0$ or any $g_0$, error bounds, and $hL = 1$ boundary witness).
- `exampleOdeSol`, `exampleOdePicardOp`, `exampleOdeSolC`, `not_isContractive_exampleOdePicardOp`,
  `abs_iterate_exampleOdePicardOp_sub_le`, `contractingWith_iterate_four_exampleOdePicardOp`,
  `tendsto_iterate_exampleOdePicardOp`, `eqOn_exampleOdeSol_Icc_zero_four`: Example 2.3.3 IVP
  $x'(t) = \frac{1}{2}x(t) - t$, factorial iterate bound on $[0, 4]$, $T^{[4]}$ contraction, and
  global iterate convergence.

## Source correspondence

Compiled Chapter 2, Section 2.3 (`chapter1.tex:245–335`, `arXiv:2410.03706v1`):
- IVP–Volterra equivalence:
  `ivp_hasDerivWithinAt_iff_picard_Icc`.
- Theorem 2.3.1 (open-domain Picard–Lindelöf): `picard_lindelof_open_domain`, `peanoField`,
  `peanoBranch`, `peanoBranch_ne_zero_on_Icc`.
- Proposition 2.3.2: `picardRect`, `PicardBall`, `picardBallCenter`, `picardBallOp`,
  `dist_picardBallOp_le_mul`, `contractingWith_picardBallOp`, `picardBallSeq`,
  `picard_ball_convergence_and_uniqueness`, `tendsto_iterate_picardBallOp`,
  `apriori_dist_picardBallOp_le`, `aposteriori_dist_picardBallOp_succ_le`,
  `not_contractingWith_picardBallOp_boundary`.
- Example 2.3.3: `exampleOdeSol`,
  `hasDerivAt_exampleOdeSol`, `eq_exampleOdeSol_of_ivp`, `eqOn_exampleOdeSol_Icc_zero_four`,
  `exampleOdePicardOp`, `exampleOdeSolC`, `isFixedPt_exampleOdePicardOp_exampleOdeSolC`,
  `not_isContractive_exampleOdePicardOp`, `abs_iterate_exampleOdePicardOp_sub_le`,
  `contractingWith_iterate_four_exampleOdePicardOp`, `tendsto_iterate_exampleOdePicardOp`.

## Formalization Notes

1. Thm. 2.3.1: $F(x, y) = 2\sqrt{|y|}$ admits both $0$ and $\max(x, 0)^2$ at $(0, 0)$; local
   Lipschitz continuity in $y$ restores uniqueness.
2. Prop. 2.3.2: at $x_0 = y_0 = 0$, $a = b = c = L = h = 1$ ($hL = 1$),
   $F(x, y) = y$ gives $d(T(1), T(0)) = 1 = d(1, 0)$; strict $hL < 1$ yields (i)–(iii).
   See `README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2410_03706

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped NNReal Topology

/-! ### Section 2.3: ODE Initial Value Problems, Picard–Lindelöf, and Picard Ball Operator -/

/-- Equivalence between the differential IVP $y'(x) = F(x, y(x))$ on $I = [x_0 - h, x_0 + h]$ with
$y(x_0) = y_0$ and the Volterra integral equation $y(x) = y_0 + \int_{x_0}^x F(t, y(t))\,dt$. -/
theorem ivp_hasDerivWithinAt_iff_picard_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} {x₀ h : ℝ} {y₀ : E} {s : Set E} {y : ℝ → E} (hh : 0 < h)
    (hF : ContinuousOn (uncurry F) (Icc (x₀ - h) (x₀ + h) ×ˢ s))
    (hy : ContinuousOn y (Icc (x₀ - h) (x₀ + h))) (hmem : ∀ x ∈ Icc (x₀ - h) (x₀ + h), y x ∈ s) :
    (y x₀ = y₀ ∧
      ∀ x ∈ Icc (x₀ - h) (x₀ + h), HasDerivWithinAt y (F x (y x)) (Icc (x₀ - h) (x₀ + h)) x) ↔
      ∀ x ∈ Icc (x₀ - h) (x₀ + h), y x = ODE.picard F x₀ y₀ y x := by
  have hx₀ : x₀ ∈ Icc (x₀ - h) (x₀ + h) := ⟨by linarith, by linarith⟩
  refine ⟨fun ⟨hy₀, hy'⟩ x hx ↦ ?_, fun hpic ↦ ⟨by rw [hpic x₀ hx₀, ODE.picard_apply₀],
    fun x hx ↦ (ODE.hasDerivWithinAt_picard_Icc hx₀ hF hy hmem y₀ hx).congr_of_mem hpic hx⟩⟩
  have hsub : uIcc x₀ x ⊆ Icc (x₀ - h) (x₀ + h) := uIcc_subset_Icc hx₀ hx
  have heq := ODE.picard_eq_of_hasDerivAt (hF.mono (prod_subset_prod_left hsub))
    (fun t ht ↦ (hy' t (hsub ht)).mono hsub) (fun t ht ↦ hmem t (hsub ht))
  rwa [hy₀, eq_comm] at heq

private lemma hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {a b t : ℝ} (ht : t ∈ Ico a b) (h : HasDerivWithinAt f f' (Icc a b) t) :
    HasDerivWithinAt f f' (Ici t) t :=
  h.mono_of_mem_nhdsWithin <|
    mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)))
      fun _ hu ↦ ⟨ht.1.trans hu.1, hu.2.le⟩

private lemma hasDerivWithinAt_Iic_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {a b t : ℝ} (ht : t ∈ Ioc a b) (h : HasDerivWithinAt f f' (Icc a b) t) :
    HasDerivWithinAt f f' (Iic t) t :=
  h.mono_of_mem_nhdsWithin <|
    mem_of_superset (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1)))
      fun _ hu ↦ ⟨hu.2.le, hu.1.trans ht.2⟩

private lemma coe_projIcc_of_mem {a b : ℝ} (hle : a ≤ b) {t : ℝ} (ht : t ∈ Icc a b) :
    (projIcc a b hle t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem hle ht)

private lemma eqOn_Icc_of_local_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {x₀ ε a : ℝ} {y₀ : E} {K : ℝ≥0} {y yStar : ℝ → E} (hε : 0 < ε) (ha : 0 < a)
    (hlip : ∀ x ∈ Icc (x₀ - ε) (x₀ + ε), LipschitzOnWith K (F x) (closedBall y₀ a))
    (hyStar₀ : yStar x₀ = y₀) (hyStar_ball : ∀ x ∈ Icc (x₀ - ε) (x₀ + ε), dist (yStar x) y₀ ≤ a / 2)
    (hyStar' : ∀ x ∈ Icc (x₀ - ε) (x₀ + ε),
      HasDerivWithinAt yStar (F x (yStar x)) (Icc (x₀ - ε) (x₀ + ε)) x)
    (hy₀ : y x₀ = y₀) (hy' : ∀ x ∈ Icc (x₀ - ε) (x₀ + ε),
      HasDerivWithinAt y (F x (y x)) (Icc (x₀ - ε) (x₀ + ε)) x) :
    EqOn y yStar (Icc (x₀ - ε) (x₀ + ε)) := by
  have hle : x₀ - ε ≤ x₀ + ε := by linarith
  have hy_cont := HasDerivWithinAt.continuousOn hy'
  have hyStar_cont := HasDerivWithinAt.continuousOn hyStar'
  let yExt : ℝ → E := fun t ↦ y (projIcc (x₀ - ε) (x₀ + ε) hle t)
  have hyExt_cont : Continuous yExt := hy_cont.comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun t ↦ (projIcc (x₀ - ε) (x₀ + ε) hle t).2
  have hyStar_mem : ∀ x ∈ Icc (x₀ - ε) (x₀ + ε), yStar x ∈ closedBall y₀ a :=
    fun x hx ↦ mem_closedBall.mpr ((hyStar_ball x hx).trans (by linarith))
  have uniq_r : ∀ b' ≤ x₀ + ε, (∀ t ∈ Ico x₀ b', y t ∈ closedBall y₀ a) →
      EqOn y yStar (Icc x₀ b') := fun b' hb' hmem ↦ by
    have hsub : Icc x₀ b' ⊆ Icc (x₀ - ε) (x₀ + ε) := fun t ht ↦ ⟨by linarith [ht.1], ht.2.trans hb'⟩
    exact ODE_solution_unique_of_mem_Icc_right (s := fun _ ↦ closedBall y₀ a)
      (fun t ht ↦ hlip t (hsub (Ico_subset_Icc_self ht))) (hy_cont.mono hsub)
      (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc ht
        ((hy' t (hsub (Ico_subset_Icc_self ht))).mono hsub)) hmem (hyStar_cont.mono hsub)
      (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc ht
        ((hyStar' t (hsub (Ico_subset_Icc_self ht))).mono hsub))
      (fun t ht ↦ hyStar_mem t (hsub (Ico_subset_Icc_self ht))) (hy₀.trans hyStar₀.symm)
  have uniq_l : ∀ a' ≥ x₀ - ε, (∀ t ∈ Ioc a' x₀, y t ∈ closedBall y₀ a) →
      EqOn y yStar (Icc a' x₀) := fun a' ha' hmem ↦ by
    have hsub : Icc a' x₀ ⊆ Icc (x₀ - ε) (x₀ + ε) := fun t ht ↦ ⟨ha'.trans ht.1, by linarith [ht.2]⟩
    exact ODE_solution_unique_of_mem_Icc_left (s := fun _ ↦ closedBall y₀ a)
      (fun t ht ↦ hlip t (hsub (Ioc_subset_Icc_self ht))) (hy_cont.mono hsub)
      (fun t ht ↦ hasDerivWithinAt_Iic_of_Icc ht
        ((hy' t (hsub (Ioc_subset_Icc_self ht))).mono hsub)) hmem (hyStar_cont.mono hsub)
      (fun t ht ↦ hasDerivWithinAt_Iic_of_Icc ht
        ((hyStar' t (hsub (Ioc_subset_Icc_self ht))).mono hsub))
      (fun t ht ↦ hyStar_mem t (hsub (Ioc_subset_Icc_self ht))) (hy₀.trans hyStar₀.symm)
  have hright_mem : ∀ t ∈ Icc x₀ (x₀ + ε), y t ∈ closedBall y₀ a := by
    intro t₁ ht₁; by_contra hnot; rw [mem_closedBall, not_le] at hnot
    let B : Set ℝ := Icc x₀ t₁ ∩ {t | a ≤ dist (yExt t) y₀}
    have hB_cl : IsClosed B :=
      isClosed_Icc.inter (isClosed_le continuous_const (hyExt_cont.dist continuous_const))
    have ht₁_I : t₁ ∈ Icc (x₀ - ε) (x₀ + ε) := ⟨by linarith [ht₁.1], ht₁.2⟩
    have ht₁_B : t₁ ∈ B := ⟨⟨ht₁.1, le_rfl⟩, by
      dsimp only [mem_ofPred_eq, yExt]; rw [coe_projIcc_of_mem hle ht₁_I]; exact hnot.le⟩
    have hB_bdd : BddBelow B := ⟨x₀, fun t ht ↦ ht.1.1⟩
    let tStar := sInf B
    have htStar_B : tStar ∈ B := hB_cl.closure_eq ▸ csInf_mem_closure ⟨t₁, ht₁_B⟩ hB_bdd
    have htStar_I : tStar ∈ Icc (x₀ - ε) (x₀ + ε) :=
      ⟨by linarith [htStar_B.1.1], htStar_B.1.2.trans ht₁.2⟩
    have ha_le : a ≤ dist (y tStar) y₀ := by
      have h2 : a ≤ dist (yExt tStar) y₀ := htStar_B.2
      dsimp only [yExt] at h2; rwa [coe_projIcc_of_mem hle htStar_I] at h2
    have heq := uniq_r tStar htStar_I.2 fun t ht ↦ by
      have ht_I : t ∈ Icc (x₀ - ε) (x₀ + ε) := ⟨by linarith [ht.1], ht.2.le.trans htStar_I.2⟩
      rw [mem_closedBall]; by_contra hgt
      have htB : t ∈ B := ⟨⟨ht.1, ht.2.le.trans htStar_B.1.2⟩, by
        dsimp only [mem_ofPred_eq, yExt]; rw [coe_projIcc_of_mem hle ht_I]; exact le_of_not_ge hgt⟩
      exact absurd (csInf_le hB_bdd htB) (not_le.mpr ht.2)
    linarith [heq ⟨htStar_B.1.1, le_rfl⟩ ▸ hyStar_ball tStar htStar_I]
  have hleft_mem : ∀ t ∈ Icc (x₀ - ε) x₀, y t ∈ closedBall y₀ a := by
    intro t₁ ht₁; by_contra hnot; rw [mem_closedBall, not_le] at hnot
    let B : Set ℝ := Icc t₁ x₀ ∩ {t | a ≤ dist (yExt t) y₀}
    have hB_cl : IsClosed B :=
      isClosed_Icc.inter (isClosed_le continuous_const (hyExt_cont.dist continuous_const))
    have ht₁_I : t₁ ∈ Icc (x₀ - ε) (x₀ + ε) := ⟨ht₁.1, by linarith [ht₁.2]⟩
    have ht₁_B : t₁ ∈ B := ⟨⟨le_rfl, ht₁.2⟩, by
      dsimp only [mem_ofPred_eq, yExt]; rw [coe_projIcc_of_mem hle ht₁_I]; exact hnot.le⟩
    have hB_bdd : BddAbove B := ⟨x₀, fun t ht ↦ ht.1.2⟩
    let tStar := sSup B
    have htStar_B : tStar ∈ B := hB_cl.closure_eq ▸ csSup_mem_closure ⟨t₁, ht₁_B⟩ hB_bdd
    have htStar_I : tStar ∈ Icc (x₀ - ε) (x₀ + ε) :=
      ⟨ht₁.1.trans htStar_B.1.1, by linarith [htStar_B.1.2]⟩
    have ha_le : a ≤ dist (y tStar) y₀ := by
      have h2 : a ≤ dist (yExt tStar) y₀ := htStar_B.2
      dsimp only [yExt] at h2; rwa [coe_projIcc_of_mem hle htStar_I] at h2
    have heq := uniq_l tStar htStar_I.1 fun t ht ↦ by
      have ht_I : t ∈ Icc (x₀ - ε) (x₀ + ε) := ⟨htStar_I.1.trans ht.1.le, by linarith [ht.2]⟩
      rw [mem_closedBall]; by_contra hgt
      have htB : t ∈ B := ⟨⟨htStar_B.1.1.trans ht.1.le, ht.2⟩, by
        dsimp only [mem_ofPred_eq, yExt]; rw [coe_projIcc_of_mem hle ht_I]; exact le_of_not_ge hgt⟩
      exact absurd (le_csSup hB_bdd htB) (not_le.mpr ht.1)
    linarith [heq ⟨le_rfl, htStar_B.1.2⟩ ▸ hyStar_ball tStar htStar_I]
  rw [← Icc_union_Icc_eq_Icc (by linarith : x₀ - ε ≤ x₀) (by linarith : x₀ ≤ x₀ + ε)]
  exact EqOn.union (uniq_l (x₀ - ε) le_rfl fun t ht ↦ hleft_mem t (Ioc_subset_Icc_self ht))
    (uniq_r (x₀ + ε) le_rfl fun t ht ↦ hright_mem t (Ico_subset_Icc_self ht))

/-- Repaired Picard–Lindelöf theorem on open $D \subseteq \mathbb{R} \times \mathbb{R}^n$ under
continuity on $D$ and local Lipschitz continuity in $y$ near $(x_0, y_0)$. -/
theorem picard_lindelof_open_domain {n : ℕ} {D : Set (ℝ × (Fin n → ℝ))}
    {F : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : ℝ} {y₀ : Fin n → ℝ}
    (hD : IsOpen D) (hxy₀ : (x₀, y₀) ∈ D) (hF : ContinuousOn (uncurry F) D)
    (hlip : ∃ r > (0 : ℝ), ∃ τ > (0 : ℝ), ∃ K : ℝ≥0,
      ∀ x ∈ Icc (x₀ - τ) (x₀ + τ), LipschitzOnWith K (F x) (closedBall y₀ r)) :
    ∃ ε > (0 : ℝ), ∃ yStar : ℝ → (Fin n → ℝ),
      Icc (x₀ - ε) (x₀ + ε) ×ˢ {y₀} ⊆ D ∧ yStar x₀ = y₀ ∧
      (∀ x ∈ Icc (x₀ - ε) (x₀ + ε),
        (x, yStar x) ∈ D ∧
          HasDerivWithinAt yStar (F x (yStar x)) (Icc (x₀ - ε) (x₀ + ε)) x) ∧
      ∀ y : ℝ → (Fin n → ℝ), y x₀ = y₀ →
        (∀ x ∈ Icc (x₀ - ε) (x₀ + ε),
          HasDerivWithinAt y (F x (y x)) (Icc (x₀ - ε) (x₀ + ε)) x) →
        EqOn y yStar (Icc (x₀ - ε) (x₀ + ε)) := by
  obtain ⟨r, hr, τ, hτ, K, hK⟩ := hlip
  have hnhds : D ∩ uncurry F ⁻¹' ball (F x₀ y₀) 1 ∈ 𝓝 (x₀, y₀) :=
    inter_mem (hD.mem_nhds hxy₀)
      ((hF.continuousAt (hD.mem_nhds hxy₀)).preimage_mem_nhds (ball_mem_nhds _ zero_lt_one))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ₂ : ℝ := δ / 2; have hδ₂ : 0 < δ₂ := half_pos hδ
  have hcyl : ∀ x y, |x - x₀| ≤ δ₂ → dist y y₀ ≤ δ₂ →
      (x, y) ∈ D ∧ ‖F x y‖ ≤ ‖F x₀ y₀‖ + 1 := fun x y hx hy ↦ by
    have hxy_ball : (x, y) ∈ ball (x₀, y₀) δ := by
      rw [mem_ball, Prod.dist_eq, Real.dist_eq]
      exact max_lt (hx.trans_lt (half_lt_self hδ)) (hy.trans_lt (half_lt_self hδ))
    have hmem := hball hxy_ball
    have hd : ‖F x y - F x₀ y₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hmem.2
    exact ⟨hmem.1, by linarith [norm_le_norm_sub_add (F x y) (F x₀ y₀)]⟩
  let a : ℝ := min δ₂ r; have ha : 0 < a := lt_min hδ₂ hr
  let aHalf : ℝ≥0 := ⟨a / 2, (half_pos ha).le⟩
  let M : ℝ≥0 := ⟨‖F x₀ y₀‖ + 1, by positivity⟩
  have hM_pos : (0 : ℝ) < M := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  let ε : ℝ := min (min δ₂ τ) ((a / 2) / M)
  have hε : 0 < ε := lt_min (lt_min hδ₂ hτ) (div_pos (half_pos ha) hM_pos)
  have hε_δ₂ : ε ≤ δ₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hε_τ : ε ≤ τ := (min_le_left _ _).trans (min_le_right _ _)
  have ha_δ₂ : a ≤ δ₂ := min_le_left _ _; have ha_r : a ≤ r := min_le_right _ _
  let t₀ : Icc (x₀ - ε) (x₀ + ε) := ⟨x₀, ⟨by linarith, by linarith⟩⟩
  have hpl : IsPicardLindelof F t₀ y₀ aHalf 0 M K :=
    { lipschitzOnWith := fun t ht ↦ (hK t ⟨by linarith [ht.1], by linarith [ht.2]⟩).mono
        (closedBall_subset_closedBall (by change a / 2 ≤ r; linarith))
      continuousOn := fun y hy ↦ hF.comp (Continuous.continuousOn (by fun_prop)) fun t ht ↦
        (hcyl t y (abs_sub_le_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
          ((mem_closedBall.mp hy).trans (by change a / 2 ≤ δ₂; linarith))).1
      norm_le := fun t ht y hy ↦
        (hcyl t y (abs_sub_le_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
          ((mem_closedBall.mp hy).trans (by change a / 2 ≤ δ₂; linarith))).2
      mul_max_le := by
        change (M : ℝ) * max (x₀ + ε - x₀) (x₀ - (x₀ - ε)) ≤ a / 2 - (0 : ℝ)
        rw [add_sub_cancel_left, sub_sub_cancel, max_self, sub_zero]
        exact (mul_le_mul_of_nonneg_left (min_le_right _ _) M.2).trans_eq
          (mul_div_cancel₀ _ hM_pos.ne') }
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hpl (mem_closedBall_self le_rfl)
  let yStar : ℝ → (Fin n → ℝ) := α.compProj
  have hyStar₀ : yStar x₀ = y₀ := by
    change α.compProj t₀ = y₀; rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀]
  have hyStar_ball : ∀ x ∈ Icc (x₀ - ε) (x₀ + ε), dist (yStar x) y₀ ≤ a / 2 :=
    fun x _ ↦ mem_closedBall.mp (α.compProj_mem_closedBall hpl.mul_max_le)
  have hyStar' : ∀ x ∈ Icc (x₀ - ε) (x₀ + ε),
      HasDerivWithinAt yStar (F x (yStar x)) (Icc (x₀ - ε) (x₀ + ε)) x := fun x hx ↦
    (ODE.hasDerivWithinAt_picard_Icc t₀.2 hpl.continuousOn_uncurry
      α.continuous_compProj.continuousOn
      (fun _ _ ↦ α.compProj_mem_closedBall hpl.mul_max_le) y₀ hx).congr_of_mem
      (fun t ht ↦ by
        change α.compProj t = ODE.picard F t₀ y₀ α.compProj t
        nth_rw 1 [← hα]; rw [ODE.FunSpace.compProj_of_mem ht, ODE.FunSpace.next_apply]) hx
  refine ⟨ε, hε, yStar, ?_, hyStar₀, fun x hx ↦ ⟨?_, hyStar' x hx⟩, fun y hy₀ hy' ↦ ?_⟩
  · rintro ⟨x, y⟩ hmem; rcases mem_prod.mp hmem with ⟨hx, hy⟩
    dsimp only at hx hy; rw [mem_singleton_iff] at hy; rw [hy]
    exact (hcyl x y₀ (abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (by simpa using hδ₂.le)).1
  · exact (hcyl x (yStar x) (abs_sub_le_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      ((hyStar_ball x hx).trans (by linarith))).1
  · exact eqOn_Icc_of_local_lipschitz hε ha
      (fun x hx ↦ (hK x ⟨by linarith [hx.1], by linarith [hx.2]⟩).mono
        (closedBall_subset_closedBall ha_r)) hyStar₀ hyStar_ball hyStar' hy₀ hy'

/-- Autonomous continuous vector field $F(x, y) = 2\sqrt{|y|}$ on $\mathbb{R}^2$. -/
def peanoField : ℝ → ℝ → ℝ := fun _ y ↦ 2 * Real.sqrt |y|

@[simp] lemma peanoField_apply (x y : ℝ) : peanoField x y = 2 * Real.sqrt |y| := (rfl)

/-- Nonzero $C^1$ solution branch $y(x) = \max(x, 0)^2$ to $y' = 2\sqrt{|y|}$, $y(0) = 0$. -/
def peanoBranch (x : ℝ) : ℝ := if 0 ≤ x then x ^ 2 else 0

@[simp] lemma peanoBranch_zero : peanoBranch 0 = 0 := by simp [peanoBranch]

/-- Global continuity of the uncurried Peano vector field $(x, y) \mapsto 2\sqrt{|y|}$. -/
theorem continuous_uncurry_peanoField : Continuous (uncurry peanoField) := by
  change Continuous fun p : ℝ × ℝ ↦ 2 * Real.sqrt |p.2|; fun_prop

/-- Global differentiability of `peanoBranch`: $y'(x) = 2\sqrt{|y(x)|}$ on $\mathbb{R}$. -/
theorem hasDerivAt_peanoBranch (x : ℝ) :
    HasDerivAt peanoBranch (peanoField x (peanoBranch x)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have heq : peanoBranch =ᶠ[𝓝 x] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hx) fun u hu ↦ by simp [peanoBranch, not_le.mpr hu]
    rw [show peanoField x (peanoBranch x) = 0 by simp [peanoBranch, not_le.mpr hx]]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq heq
  · have hright : HasDerivWithinAt peanoBranch 0 (Ici 0) 0 := by
      have hpow : HasDerivWithinAt (fun u : ℝ ↦ u ^ 2) 0 (Ici 0) 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt
      exact hpow.congr_of_mem (fun u hu ↦ by simp [peanoBranch, mem_Ici.mp hu]) self_mem_Ici
    have hleft : HasDerivWithinAt peanoBranch 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Iic (0 : ℝ)) (0 : ℝ)).congr_of_mem
        (fun u hu ↦ by
          rcases eq_or_lt_of_le hu with rfl | hlt <;> simp [peanoBranch, not_le.mpr, *])
        self_mem_Iic
    have hunion : HasDerivWithinAt peanoBranch 0 (Iic 0 ∪ Ici 0) 0 := hleft.union hright
    rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion; simpa [peanoBranch] using hunion
  · have heq : peanoBranch =ᶠ[𝓝 x] fun u : ℝ ↦ u ^ 2 :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hx) fun u hu ↦ by
        simp [peanoBranch, (mem_Ioi.mp hu).le]
    rw [show peanoField x (peanoBranch x) = 2 * x by simp [peanoBranch, hx.le, Real.sqrt_sq hx.le]]
    have hpow : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    exact hpow.congr_of_eventuallyEq heq

/-- Non-uniqueness counterexample on open $D = \mathbb{R}^2$ without Lipschitz continuity. -/
theorem peanoBranch_ne_zero_on_Icc {ε : ℝ} (hε : 0 < ε) :
    IsOpen (univ : Set (ℝ × ℝ)) ∧ ContinuousOn (uncurry peanoField) univ ∧
      ((0 : ℝ), (0 : ℝ)) ∈ (univ : Set (ℝ × ℝ)) ∧
      ((fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 ∧ ∀ x ∈ Icc (-ε) ε,
        HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) (peanoField x 0) (Icc (-ε) ε) x) ∧
      (peanoBranch 0 = 0 ∧ ∀ x ∈ Icc (-ε) ε,
        HasDerivWithinAt peanoBranch (peanoField x (peanoBranch x)) (Icc (-ε) ε) x) ∧
      peanoBranch ε = ε ^ 2 ∧ peanoBranch ε ≠ 0 ∧
      ¬ EqOn peanoBranch (fun _ : ℝ ↦ (0 : ℝ)) (Icc (-ε) ε) := by
  have hpeano_ε : peanoBranch ε = ε ^ 2 := by simp [peanoBranch, hε.le]
  have hne : peanoBranch ε ≠ 0 := hpeano_ε ▸ pow_ne_zero 2 hε.ne'
  refine ⟨isOpen_univ, continuous_uncurry_peanoField.continuousOn, trivial,
    ⟨rfl, fun x _ ↦ by simpa [peanoField] using (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt⟩,
    ⟨peanoBranch_zero, fun x _ ↦ (hasDerivAt_peanoBranch x).hasDerivWithinAt⟩,
    hpeano_ε, hne, fun heq ↦ hne (heq ⟨by linarith, le_rfl⟩)⟩

/-- Closed rectangle $S = \{(x, w) \in \mathbb{R}^2 : |x - x_0| \le a,\; |w - y_0| \le b\}$. -/
def picardRect (x₀ y₀ a b : ℝ) : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - x₀| ≤ a ∧ |p.2 - y₀| ≤ b}

@[simp] lemma mem_picardRect_iff {x₀ y₀ a b x y : ℝ} :
    (x, y) ∈ picardRect x₀ y₀ a b ↔ |x - x₀| ≤ a ∧ |y - y₀| ≤ b := Iff.rfl

lemma picardRect_eq_prod_Icc (x₀ y₀ a b : ℝ) :
    picardRect x₀ y₀ a b = Icc (x₀ - a) (x₀ + a) ×ˢ Icc (y₀ - b) (y₀ + b) := by
  ext ⟨x, y⟩; simp only [mem_picardRect_iff, mem_prod, mem_Icc, abs_sub_le_iff]
  constructor <;> rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Closed ball of radius $b$ centered at constant $y_0$ in $C([x_0 - h, x_0 + h], \mathbb{R})$. -/
def PicardBall (x₀ y₀ h b : ℝ) : Set C(Icc (x₀ - h) (x₀ + h), ℝ) :=
  closedBall (ContinuousMap.const (Icc (x₀ - h) (x₀ + h)) y₀) b

lemma mem_picardBall_iff {x₀ y₀ h b : ℝ} {g : C(Icc (x₀ - h) (x₀ + h), ℝ)} :
    g ∈ PicardBall x₀ y₀ h b ↔
      dist g (ContinuousMap.const (Icc (x₀ - h) (x₀ + h)) y₀) ≤ b := by
  simp [PicardBall]

/-- `PicardBall x₀ y₀ h b` is a complete metric space. -/
theorem completeSpace_picardBall (x₀ y₀ h b : ℝ) : CompleteSpace (PicardBall x₀ y₀ h b) :=
  (isClosed_closedBall : IsClosed (PicardBall x₀ y₀ h b)).completeSpace_coe

/-- Constant initial function $x \mapsto y_0$ in `PicardBall x₀ y₀ h b` for $b \ge 0$. -/
def picardBallCenter (x₀ y₀ h : ℝ) {b : ℝ} (hb : 0 ≤ b) : PicardBall x₀ y₀ h b :=
  ⟨ContinuousMap.const (Icc (x₀ - h) (x₀ + h)) y₀, by rw [mem_picardBall_iff]; simp [hb]⟩

@[simp] lemma picardBallCenter_apply (x₀ y₀ h : ℝ) {b : ℝ} (hb : 0 ≤ b)
    (x : Icc (x₀ - h) (x₀ + h)) : (picardBallCenter x₀ y₀ h hb).1 x = y₀ := (rfl)

private lemma mem_picardRect_of_picardBall {x₀ y₀ a b h : ℝ} (hha : h ≤ a)
    (g : PicardBall x₀ y₀ h b) {t : ℝ} (ht : t ∈ Icc (x₀ - h) (x₀ + h)) :
    (t, g.1 ⟨t, ht⟩) ∈ picardRect x₀ y₀ a b := by
  rw [mem_picardRect_iff]
  refine ⟨(abs_sub_le_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans hha, ?_⟩
  have hdist := ContinuousMap.dist_apply_le_dist (f := g.1)
    (g := ContinuousMap.const (Icc (x₀ - h) (x₀ + h)) y₀) ⟨t, ht⟩
  simpa only [Real.dist_eq, ContinuousMap.const_apply] using hdist.trans (mem_picardBall_iff.mp g.2)

private lemma continuousOn_picard_sub {x₀ y₀ a b h : ℝ} {F : ℝ → ℝ → ℝ} (hha : h ≤ a)
    (hF_cont : ContinuousOn (uncurry F) (picardRect x₀ y₀ a b)) :
    ContinuousOn (uncurry F) (Icc (x₀ - h) (x₀ + h) ×ˢ Icc (y₀ - b) (y₀ + b)) := by
  rw [picardRect_eq_prod_Icc] at hF_cont
  exact hF_cont.mono (prod_subset_prod_left fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/-- Picard integral operator $T(g)(x) = y_0 + \int_{x_0}^x F(t, g(t))\,dt$ on `PicardBall`. -/
def picardBallOp {x₀ y₀ a b c h : ℝ} {F : ℝ → ℝ → ℝ} (hh : 0 < h) (hha : h ≤ a) (hc : 0 ≤ c)
    (hhcb : h * c ≤ b) (hF_cont : ContinuousOn (uncurry F) (picardRect x₀ y₀ a b))
    (hF_bound : ∀ x y, (x, y) ∈ picardRect x₀ y₀ a b → |F x y| ≤ c)
    (g : PicardBall x₀ y₀ h b) : PicardBall x₀ y₀ h b := by
  have hle : x₀ - h ≤ x₀ + h := by linarith
  have hx₀ : x₀ ∈ Icc (x₀ - h) (x₀ + h) := ⟨by linarith, by linarith⟩
  let gExt : ℝ → ℝ := fun t ↦ g.1 (projIcc (x₀ - h) (x₀ + h) hle t)
  have hgExt_mem : ∀ t ∈ Icc (x₀ - h) (x₀ + h), gExt t ∈ Icc (y₀ - b) (y₀ + b) := fun t ht ↦ by
    have hrect := mem_picardRect_of_picardBall hha g ht
    rw [picardRect_eq_prod_Icc, mem_prod] at hrect
    simpa only [gExt, projIcc_of_mem hle ht] using hrect.2
  have hderiv := fun (x : ℝ) (hx : x ∈ Icc (x₀ - h) (x₀ + h)) ↦ ODE.hasDerivWithinAt_picard_Icc
    hx₀ (continuousOn_picard_sub hha hF_cont)
    (g.1.continuous.comp continuous_projIcc).continuousOn hgExt_mem y₀ hx
  refine ⟨⟨fun x ↦ ODE.picard F x₀ y₀ gExt x.1,
    (HasDerivWithinAt.continuousOn hderiv).comp_continuous continuous_subtype_val fun x ↦ x.2⟩, ?_⟩
  rw [mem_picardBall_iff, ContinuousMap.dist_le (by nlinarith : 0 ≤ b)]; intro x
  change dist (y₀ + ∫ t in x₀..x.1, F t (gExt t)) y₀ ≤ b
  rw [Real.dist_eq, add_sub_cancel_left, ← Real.norm_eq_abs]
  have hbound : ∀ t ∈ uIoc x₀ x.1, ‖F t (gExt t)‖ ≤ c := fun t ht ↦ by
    have ht_I : t ∈ Icc (x₀ - h) (x₀ + h) := uIcc_subset_Icc hx₀ x.2 (uIoc_subset_uIcc ht)
    rw [Real.norm_eq_abs]; exact hF_bound t (gExt t) (by
      simpa only [gExt, projIcc_of_mem hle ht_I] using mem_picardRect_of_picardBall hha g ht_I)
  have hx_le : |x.1 - x₀| ≤ h := abs_sub_le_iff.mpr ⟨by linarith [x.2.2], by linarith [x.2.1]⟩
  exact ((intervalIntegral.norm_integral_le_of_norm_le_const hbound).trans
    (mul_le_mul_of_nonneg_left hx_le hc)).trans (by linarith)

lemma picardBallOp_apply {x₀ y₀ a b c h : ℝ} {F : ℝ → ℝ → ℝ} (hh : 0 < h) (hha : h ≤ a)
    (hc : 0 ≤ c) (hhcb : h * c ≤ b) (hF_cont : ContinuousOn (uncurry F) (picardRect x₀ y₀ a b))
    (hF_bound : ∀ x y, (x, y) ∈ picardRect x₀ y₀ a b → |F x y| ≤ c)
    (g : PicardBall x₀ y₀ h b) (x : Icc (x₀ - h) (x₀ + h)) :
    (picardBallOp hh hha hc hhcb hF_cont hF_bound g).1 x =
      y₀ + ∫ t in x₀..x.1, F t (g.1 (projIcc (x₀ - h) (x₀ + h) (by linarith) t)) := (rfl)

/-- Lipschitz bound $d(Tg, Tg_1) \le (hL)\,d(g, g_1)$ on `PicardBall` for all $L \ge 0$. -/
theorem dist_picardBallOp_le_mul {x₀ y₀ a b c h L : ℝ} {F : ℝ → ℝ → ℝ}
    (hh : 0 < h) (hha : h ≤ a) (hc : 0 ≤ c) (hhcb : h * c ≤ b) (hL : 0 ≤ L)
    (hF_cont : ContinuousOn (uncurry F) (picardRect x₀ y₀ a b))
    (hF_bound : ∀ x y, (x, y) ∈ picardRect x₀ y₀ a b → |F x y| ≤ c)
    (hF_lip : ∀ x y₁ y₂, (x, y₁) ∈ picardRect x₀ y₀ a b →
      (x, y₂) ∈ picardRect x₀ y₀ a b → |F x y₁ - F x y₂| ≤ L * |y₁ - y₂|)
    (g g₁ : PicardBall x₀ y₀ h b) :
    dist (picardBallOp hh hha hc hhcb hF_cont hF_bound g)
      (picardBallOp hh hha hc hhcb hF_cont hF_bound g₁) ≤ (h * L) * dist g g₁ := by
  have hle : x₀ - h ≤ x₀ + h := by linarith
  have hx₀ : x₀ ∈ Icc (x₀ - h) (x₀ + h) := ⟨by linarith, by linarith⟩
  rw [Subtype.dist_eq, ContinuousMap.dist_le (by positivity)]; intro x
  rw [picardBallOp_apply, picardBallOp_apply, Real.dist_eq, add_sub_add_left_eq_sub]
  let gExt : ℝ → ℝ := fun t ↦ g.1 (projIcc (x₀ - h) (x₀ + h) hle t)
  let g₁Ext : ℝ → ℝ := fun t ↦ g₁.1 (projIcc (x₀ - h) (x₀ + h) hle t)
  have hint : ∀ u : PicardBall x₀ y₀ h b,
      IntervalIntegrable (fun t ↦ F t (u.1 (projIcc (x₀ - h) (x₀ + h) hle t))) volume x₀ x.1 :=
    fun u ↦ ((hF_cont.comp
      ((continuous_id.prodMk (u.1.continuous.comp continuous_projIcc)).continuousOn) fun t ht ↦ by
        change (t, u.1 (projIcc (x₀ - h) (x₀ + h) hle t)) ∈ picardRect x₀ y₀ a b
        rw [projIcc_of_mem hle ht]; exact mem_picardRect_of_picardBall hha u ht).mono
      (uIcc_subset_Icc hx₀ x.2)).intervalIntegrable
  rw [← intervalIntegral.integral_sub (hint g) (hint g₁), ← Real.norm_eq_abs]
  have hpt : ∀ t ∈ uIoc x₀ x.1, ‖F t (gExt t) - F t (g₁Ext t)‖ ≤ L * dist g g₁ := fun t ht ↦ by
    have ht_I : t ∈ Icc (x₀ - h) (x₀ + h) := uIcc_subset_Icc hx₀ x.2 (uIoc_subset_uIcc ht)
    rw [Real.norm_eq_abs]
    have hl := hF_lip t (g.1 ⟨t, ht_I⟩) (g₁.1 ⟨t, ht_I⟩)
      (mem_picardRect_of_picardBall hha g ht_I) (mem_picardRect_of_picardBall hha g₁ ht_I)
    simp only [gExt, g₁Ext, projIcc_of_mem hle ht_I]
    refine hl.trans (mul_le_mul_of_nonneg_left ?_ hL); rw [← Real.dist_eq, Subtype.dist_eq]
    exact ContinuousMap.dist_apply_le_dist (f := g.1) (g := g₁.1) ⟨t, ht_I⟩
  have hx_le : |x.1 - x₀| ≤ h := abs_sub_le_iff.mpr ⟨by linarith [x.2.2], by linarith [x.2.1]⟩
  exact ((intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans
    (mul_le_mul_of_nonneg_left hx_le (by positivity))).trans_eq (by ring)

/-- Under $hL < 1$, `picardBallOp` is a Banach contraction with constant $k = hL$. -/
theorem contractingWith_picardBallOp {x₀ y₀ a b c h L : ℝ} {F : ℝ → ℝ → ℝ}
    (hh : 0 < h) (hha : h ≤ a) (hc : 0 ≤ c) (hhcb : h * c ≤ b) (hL : 0 ≤ L) (hhL : h * L < 1)
    (hF_cont : ContinuousOn (uncurry F) (picardRect x₀ y₀ a b))
    (hF_bound : ∀ x y, (x, y) ∈ picardRect x₀ y₀ a b → |F x y| ≤ c)
    (hF_lip : ∀ x y₁ y₂, (x, y₁) ∈ picardRect x₀ y₀ a b →
      (x, y₂) ∈ picardRect x₀ y₀ a b → |F x y₁ - F x y₂| ≤ L * |y₁ - y₂|) :
    ContractingWith ⟨h * L, by positivity⟩ (picardBallOp hh hha hc hhcb hF_cont hF_bound) :=
  ⟨hhL, LipschitzWith.of_dist_le_mul fun g g₁ ↦
    dist_picardBallOp_le_mul hh hha hc hhcb hL hF_cont hF_bound hF_lip g g₁⟩

/-- Sequence of Picard iterates $y_n = T^{[n]}(y_0)$ in `PicardBall x₀ y₀ h b`. -/
def picardBallSeq {x₀ y₀ a b c h : ℝ} {F : ℝ → ℝ → ℝ} (hh : 0 < h) (hha : h ≤ a) (hc : 0 ≤ c)
    (hhcb : h * c ≤ b) (hF_cont : ContinuousOn (uncurry F) (picardRect x₀ y₀ a b))
    (hF_bound : ∀ x y, (x, y) ∈ picardRect x₀ y₀ a b → |F x y| ≤ c) (n : ℕ) :
    PicardBall x₀ y₀ h b :=
  (picardBallOp hh hha hc hhcb hF_cont hF_bound)^[n]
    (picardBallCenter x₀ y₀ h (by nlinarith : 0 ≤ b))

@[simp] lemma picardBallSeq_zero {x₀ y₀ a b c h : ℝ} {F : ℝ → ℝ → ℝ} (hh : 0 < h) (hha : h ≤ a)
    (hc : 0 ≤ c) (hhcb : h * c ≤ b) (hF_cont : ContinuousOn (uncurry F) (picardRect x₀ y₀ a b))
    (hF_bound : ∀ x y, (x, y) ∈ picardRect x₀ y₀ a b → |F x y| ≤ c) :
    picardBallSeq hh hha hc hhcb hF_cont hF_bound 0 =
      picardBallCenter x₀ y₀ h (by nlinarith : 0 ≤ b) := (rfl)

/-- Repaired rectangle Picard–Lindelöf proposition under $hL < 1$: convergence of $y_n \to y_\ast$,
existence/uniqueness on $[x_0 - h, x_0 + h]$ in $S$, and sup-norm error bounds ($k = hL$). -/
theorem picard_ball_convergence_and_uniqueness {x₀ y₀ a b c h L : ℝ} {F : ℝ → ℝ → ℝ}
    (hh : 0 < h) (hha : h ≤ a) (hc : 0 ≤ c) (hhcb : h * c ≤ b) (hL : 0 ≤ L) (hhL : h * L < 1)
    (hF_cont : ContinuousOn (uncurry F) (picardRect x₀ y₀ a b))
    (hF_bound : ∀ x y, (x, y) ∈ picardRect x₀ y₀ a b → |F x y| ≤ c)
    (hF_lip : ∀ x y₁ y₂, (x, y₁) ∈ picardRect x₀ y₀ a b →
      (x, y₂) ∈ picardRect x₀ y₀ a b → |F x y₁ - F x y₂| ≤ L * |y₁ - y₂|) :
    ∃ yStar : PicardBall x₀ y₀ h b,
      let ySeq := picardBallSeq hh hha hc hhcb hF_cont hF_bound
      let yStarExt : ℝ → ℝ := fun t ↦ yStar.1 (projIcc (x₀ - h) (x₀ + h) (by linarith) t)
      Tendsto (fun n ↦ (ySeq n).1) atTop (𝓝 yStar.1) ∧
      IsFixedPt (picardBallOp hh hha hc hhcb hF_cont hF_bound) yStar ∧
      (yStarExt x₀ = y₀ ∧
        (∀ x ∈ Icc (x₀ - h) (x₀ + h), yStarExt x = ODE.picard F x₀ y₀ yStarExt x) ∧
        (∀ x ∈ Icc (x₀ - h) (x₀ + h), (x, yStarExt x) ∈ picardRect x₀ y₀ a b ∧
          HasDerivWithinAt yStarExt (F x (yStarExt x)) (Icc (x₀ - h) (x₀ + h)) x)) ∧
      (∀ y : ℝ → ℝ, y x₀ = y₀ → (∀ x ∈ Icc (x₀ - h) (x₀ + h),
        (x, y x) ∈ picardRect x₀ y₀ a b ∧
          HasDerivWithinAt y (F x (y x)) (Icc (x₀ - h) (x₀ + h)) x) →
        ∀ x : Icc (x₀ - h) (x₀ + h), y x.1 = yStar.1 x) ∧
      (∀ n : ℕ, ‖(ySeq n).1 - yStar.1‖ ≤
        (h * L) ^ n / (1 - h * L) * ‖(ySeq 1).1 - (ySeq 0).1‖) ∧
      (∀ n : ℕ, ‖(ySeq (n + 1)).1 - yStar.1‖ ≤
        (h * L) / (1 - h * L) * ‖(ySeq (n + 1)).1 - (ySeq n).1‖) := by
  have hb : 0 ≤ b := by nlinarith
  have hle : x₀ - h ≤ x₀ + h := by linarith
  have hx₀ : x₀ ∈ Icc (x₀ - h) (x₀ + h) := ⟨by linarith, by linarith⟩
  have : CompleteSpace (PicardBall x₀ y₀ h b) := completeSpace_picardBall x₀ y₀ h b
  let y₀Ball : PicardBall x₀ y₀ h b := picardBallCenter x₀ y₀ h hb
  have : Nonempty (PicardBall x₀ y₀ h b) := ⟨y₀Ball⟩
  have hK := contractingWith_picardBallOp hh hha hc hhcb hL hhL hF_cont hF_bound hF_lip
  let T := picardBallOp hh hha hc hhcb hF_cont hF_bound
  let yStar : PicardBall x₀ y₀ h b := ContractingWith.fixedPoint T hK
  have hfix : IsFixedPt T yStar := hK.fixedPoint_isFixedPt
  let yStarExt : ℝ → ℝ := fun t ↦ yStar.1 (projIcc (x₀ - h) (x₀ + h) hle t)
  have hF_sub := continuousOn_picard_sub hha hF_cont
  have hyStarExt_mem : ∀ x ∈ Icc (x₀ - h) (x₀ + h), yStarExt x ∈ Icc (y₀ - b) (y₀ + b) :=
    fun x hx ↦ by
      have hrect := mem_picardRect_of_picardBall hha yStar hx
      rw [picardRect_eq_prod_Icc, mem_prod] at hrect
      simpa only [yStarExt, projIcc_of_mem hle hx] using hrect.2
  have hpic : ∀ x ∈ Icc (x₀ - h) (x₀ + h), yStarExt x = ODE.picard F x₀ y₀ yStarExt x :=
    fun x hx ↦ by
      have happ := congrArg (fun u : PicardBall x₀ y₀ h b ↦ u.1 ⟨x, hx⟩) hfix.eq.symm
      simpa only [yStarExt, projIcc_of_mem hle hx, T, picardBallOp_apply, ODE.picard_apply]
        using happ
  have hivp := (ivp_hasDerivWithinAt_iff_picard_Icc hh hF_sub
    (yStar.1.continuous.comp continuous_projIcc).continuousOn hyStarExt_mem).mpr hpic
  refine ⟨yStar, (continuous_subtype_val.tendsto yStar).comp
    (hK.tendsto_iterate_fixedPoint y₀Ball), hfix, ⟨hivp.1, hpic, fun x hx ↦ ⟨by
      simpa only [yStarExt, projIcc_of_mem hle hx] using mem_picardRect_of_picardBall hha yStar hx,
      hivp.2 x hx⟩⟩, ?_, ?_, ?_⟩
  · intro y hy₀ hy'
    have hy_cont := HasDerivWithinAt.continuousOn fun x hx ↦ (hy' x hx).2
    have hy_mem : ∀ x ∈ Icc (x₀ - h) (x₀ + h), y x ∈ Icc (y₀ - b) (y₀ + b) := fun x hx ↦ by
      have hrect := (hy' x hx).1; rw [picardRect_eq_prod_Icc, mem_prod] at hrect; exact hrect.2
    have hy_pic := (ivp_hasDerivWithinAt_iff_picard_Icc hh hF_sub hy_cont hy_mem).mp
      ⟨hy₀, fun x hx ↦ (hy' x hx).2⟩
    let yBall : PicardBall x₀ y₀ h b :=
      ⟨⟨fun x ↦ y x.1, hy_cont.comp_continuous continuous_subtype_val fun x ↦ x.2⟩, by
        rw [mem_picardBall_iff, ContinuousMap.dist_le hb]; exact fun x ↦ ((hy' x.1 x.2).1).2⟩
    have hyBall_fix : IsFixedPt T yBall := by
      ext x; rw [picardBallOp_apply]
      have hcongr : EqOn (fun t ↦ F t (yBall.1 (projIcc (x₀ - h) (x₀ + h) hle t)))
          (fun t ↦ F t (y t)) (uIcc x₀ x.1) := fun t ht ↦ by
        change F t (y (projIcc (x₀ - h) (x₀ + h) hle t)) = F t (y t)
        rw [coe_projIcc_of_mem hle (uIcc_subset_Icc hx₀ x.2 ht)]
      change y₀ + ∫ t in x₀..x.1, F t (yBall.1 (projIcc (x₀ - h) (x₀ + h) hle t)) = y x.1
      rw [intervalIntegral.integral_congr hcongr, ← ODE.picard_apply, ← hy_pic x.1 x.2]
    exact fun x ↦ congrArg (fun u : PicardBall x₀ y₀ h b ↦ u.1 x) (hK.fixedPoint_unique hyBall_fix)
  · intro n
    have hap := apriori_dist_iterate_le hK y₀Ball n
    rwa [Subtype.dist_eq, dist_eq_norm, dist_comm y₀Ball, Subtype.dist_eq, dist_eq_norm] at hap
  · intro n
    have hapo := aposteriori_dist_iterate_succ_le hK y₀Ball n
    rwa [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm] at hapo

/-- Unique fixed point $y_\ast$ of `picardBallOp` in `PicardBall x₀ y₀ h b` under $hL < 1$. -/
def picardBallFixedPoint {x₀ y₀ a b c h L : ℝ} {F : ℝ → ℝ → ℝ} (hh : 0 < h) (hha : h ≤ a)
    (hc : 0 ≤ c) (hhcb : h * c ≤ b) (hL : 0 ≤ L) (hhL : h * L < 1)
    (hF_cont : ContinuousOn (uncurry F) (picardRect x₀ y₀ a b))
    (hF_bound : ∀ x y, (x, y) ∈ picardRect x₀ y₀ a b → |F x y| ≤ c)
    (hF_lip : ∀ x y₁ y₂, (x, y₁) ∈ picardRect x₀ y₀ a b →
      (x, y₂) ∈ picardRect x₀ y₀ a b → |F x y₁ - F x y₂| ≤ L * |y₁ - y₂|) :
    PicardBall x₀ y₀ h b :=
  let _ : CompleteSpace (PicardBall x₀ y₀ h b) := completeSpace_picardBall x₀ y₀ h b
  let _ : Nonempty (PicardBall x₀ y₀ h b) := ⟨picardBallCenter x₀ y₀ h (by nlinarith)⟩
  ContractingWith.fixedPoint (picardBallOp hh hha hc hhcb hF_cont hF_bound)
    (contractingWith_picardBallOp hh hha hc hhcb hL hhL hF_cont hF_bound hF_lip)

/-- Under $hL < 1$, Picard iteration $T^{[n]}(g_0)$ starting from *any* continuous initial
function $g_0 \in \mathrm{PicardBall}(x_0, y_0, h, b)$ converges to `picardBallFixedPoint`. -/
theorem tendsto_iterate_picardBallOp {x₀ y₀ a b c h L : ℝ} {F : ℝ → ℝ → ℝ}
    (hh : 0 < h) (hha : h ≤ a) (hc : 0 ≤ c) (hhcb : h * c ≤ b) (hL : 0 ≤ L) (hhL : h * L < 1)
    (hF_cont : ContinuousOn (uncurry F) (picardRect x₀ y₀ a b))
    (hF_bound : ∀ x y, (x, y) ∈ picardRect x₀ y₀ a b → |F x y| ≤ c)
    (hF_lip : ∀ x y₁ y₂, (x, y₁) ∈ picardRect x₀ y₀ a b →
      (x, y₂) ∈ picardRect x₀ y₀ a b → |F x y₁ - F x y₂| ≤ L * |y₁ - y₂|)
    (g₀ : PicardBall x₀ y₀ h b) :
    let T := picardBallOp hh hha hc hhcb hF_cont hF_bound
    let yStar := picardBallFixedPoint hh hha hc hhcb hL hhL hF_cont hF_bound hF_lip
    Tendsto (fun n ↦ (T^[n] g₀).1) atTop (𝓝 yStar.1) := by
  have : CompleteSpace (PicardBall x₀ y₀ h b) := completeSpace_picardBall x₀ y₀ h b
  have : Nonempty (PicardBall x₀ y₀ h b) := ⟨picardBallCenter x₀ y₀ h (by nlinarith)⟩
  have hK := contractingWith_picardBallOp hh hha hc hhcb hL hhL hF_cont hF_bound hF_lip
  exact (continuous_subtype_val.tendsto _).comp (hK.tendsto_iterate_fixedPoint g₀)

/-- A priori error estimate $\|T^{[n]}(g_0) - y_\ast\|_\infty \le \frac{(hL)^n}{1 - hL}
\|T(g_0) - g_0\|_\infty$ for any initial function $g_0 \in \mathrm{PicardBall}(x_0, y_0, h, b)$. -/
theorem apriori_dist_picardBallOp_le {x₀ y₀ a b c h L : ℝ} {F : ℝ → ℝ → ℝ}
    (hh : 0 < h) (hha : h ≤ a) (hc : 0 ≤ c) (hhcb : h * c ≤ b) (hL : 0 ≤ L) (hhL : h * L < 1)
    (hF_cont : ContinuousOn (uncurry F) (picardRect x₀ y₀ a b))
    (hF_bound : ∀ x y, (x, y) ∈ picardRect x₀ y₀ a b → |F x y| ≤ c)
    (hF_lip : ∀ x y₁ y₂, (x, y₁) ∈ picardRect x₀ y₀ a b →
      (x, y₂) ∈ picardRect x₀ y₀ a b → |F x y₁ - F x y₂| ≤ L * |y₁ - y₂|)
    (g₀ : PicardBall x₀ y₀ h b) (n : ℕ) :
    let T := picardBallOp hh hha hc hhcb hF_cont hF_bound
    let yStar := picardBallFixedPoint hh hha hc hhcb hL hhL hF_cont hF_bound hF_lip
    ‖(T^[n] g₀).1 - yStar.1‖ ≤ (h * L) ^ n / (1 - h * L) * ‖(T g₀).1 - g₀.1‖ := by
  have : CompleteSpace (PicardBall x₀ y₀ h b) := completeSpace_picardBall x₀ y₀ h b
  have : Nonempty (PicardBall x₀ y₀ h b) := ⟨picardBallCenter x₀ y₀ h (by nlinarith)⟩
  have hK := contractingWith_picardBallOp hh hha hc hhcb hL hhL hF_cont hF_bound hF_lip
  have hap := apriori_dist_iterate_le hK g₀ n
  rwa [Subtype.dist_eq, dist_eq_norm, dist_comm g₀, Subtype.dist_eq, dist_eq_norm] at hap

/-- A posteriori error estimate $\|T^{[n+1]}(g_0) - y_\ast\|_\infty \le \frac{hL}{1 - hL}
\|T^{[n+1]}(g_0) - T^{[n]}(g_0)\|_\infty$ for any initial function
$g_0 \in \mathrm{PicardBall}(x_0, y_0, h, b)$. -/
theorem aposteriori_dist_picardBallOp_succ_le {x₀ y₀ a b c h L : ℝ} {F : ℝ → ℝ → ℝ}
    (hh : 0 < h) (hha : h ≤ a) (hc : 0 ≤ c) (hhcb : h * c ≤ b) (hL : 0 ≤ L) (hhL : h * L < 1)
    (hF_cont : ContinuousOn (uncurry F) (picardRect x₀ y₀ a b))
    (hF_bound : ∀ x y, (x, y) ∈ picardRect x₀ y₀ a b → |F x y| ≤ c)
    (hF_lip : ∀ x y₁ y₂, (x, y₁) ∈ picardRect x₀ y₀ a b →
      (x, y₂) ∈ picardRect x₀ y₀ a b → |F x y₁ - F x y₂| ≤ L * |y₁ - y₂|)
    (g₀ : PicardBall x₀ y₀ h b) (n : ℕ) :
    let T := picardBallOp hh hha hc hhcb hF_cont hF_bound
    let yStar := picardBallFixedPoint hh hha hc hhcb hL hhL hF_cont hF_bound hF_lip
    ‖(T^[n + 1] g₀).1 - yStar.1‖ ≤
      (h * L) / (1 - h * L) * ‖(T^[n + 1] g₀).1 - (T^[n] g₀).1‖ := by
  have : CompleteSpace (PicardBall x₀ y₀ h b) := completeSpace_picardBall x₀ y₀ h b
  have : Nonempty (PicardBall x₀ y₀ h b) := ⟨picardBallCenter x₀ y₀ h (by nlinarith)⟩
  have hK := contractingWith_picardBallOp hh hha hc hhcb hL hhL hF_cont hF_bound hF_lip
  have hapo := aposteriori_dist_iterate_succ_le hK g₀ n
  rwa [Subtype.dist_eq, dist_eq_norm, Subtype.dist_eq, dist_eq_norm] at hapo

/-- Boundary counterexample at $hL = 1$ ($x_0 = y_0 = 0$, $a = b = c = L = h = 1$, $F(x, y) = y$):
$d(T(1), T(0)) = 1 = d(1, 0) \neq 0$ on `PicardBall 0 0 1 1`, so $T$ is not a contraction. -/
theorem not_contractingWith_picardBallOp_boundary :
    let F : ℝ → ℝ → ℝ := fun _ y ↦ y
    have hh : (0 : ℝ) < 1 := zero_lt_one; have hha : (1 : ℝ) ≤ 1 := le_rfl
    have hc : (0 : ℝ) ≤ 1 := zero_le_one; have hhcb : (1 : ℝ) * 1 ≤ 1 := by norm_num
    have hF_cont : ContinuousOn (uncurry F) (picardRect 0 0 1 1) := continuous_snd.continuousOn
    have hF_bound : ∀ x y, (x, y) ∈ picardRect 0 0 1 1 → |F x y| ≤ 1 :=
      fun _ _ hxy ↦ by simpa [F] using hxy.2
    let T := picardBallOp hh hha hc hhcb hF_cont hF_bound
    (∀ x y₁ y₂, (x, y₁) ∈ picardRect 0 0 1 1 → (x, y₂) ∈ picardRect 0 0 1 1 →
      |F x y₁ - F x y₂| ≤ 1 * |y₁ - y₂|) ∧ ((1 : ℝ) * 1 ≤ 1) ∧
    (∃ g₁ g₂ : PicardBall 0 0 1 1, g₁ ≠ g₂ ∧ dist g₁ g₂ = 1 ∧ dist (T g₁) (T g₂) = 1) ∧
    ¬ IsContractive T ∧ ¬ ∃ K : ℝ≥0, ContractingWith K T := by
  intro F hh hha hc hhcb hF_cont hF_bound T
  have hF_lip : ∀ x y₁ y₂, (x, y₁) ∈ picardRect 0 0 1 1 → (x, y₂) ∈ picardRect 0 0 1 1 →
      |F x y₁ - F x y₂| ≤ 1 * |y₁ - y₂| := fun _ _ _ _ _ ↦ by simp [F]
  let I : Set ℝ := Icc ((0 : ℝ) - 1) ((0 : ℝ) + 1)
  let xOne : I := ⟨1, ⟨by norm_num, by norm_num⟩⟩
  let g₁ : PicardBall 0 0 1 1 := ⟨ContinuousMap.const I 1, by
    rw [mem_picardBall_iff, ContinuousMap.dist_le zero_le_one]; intro _; norm_num⟩
  let g₂ : PicardBall 0 0 1 1 := picardBallCenter 0 0 1 zero_le_one
  have hdist_g : dist g₁ g₂ = 1 := le_antisymm
    (by rw [Subtype.dist_eq, ContinuousMap.dist_le zero_le_one]
        intro _; norm_num [g₁, g₂, picardBallCenter])
    (by simpa [Subtype.dist_eq, g₁, g₂, picardBallCenter] using
          ContinuousMap.dist_apply_le_dist (f := g₁.1) (g := g₂.1) xOne)
  have hg_ne : g₁ ≠ g₂ := fun heq ↦ by rw [heq, dist_self] at hdist_g; norm_num at hdist_g
  have hdist_Tg : dist (T g₁) (T g₂) = 1 := le_antisymm
    (by simpa [T, hdist_g] using
          dist_picardBallOp_le_mul hh hha hc hhcb zero_le_one hF_cont hF_bound hF_lip g₁ g₂)
    (by have hlow := ContinuousMap.dist_apply_le_dist (f := (T g₁).1) (g := (T g₂).1) xOne
        have hT1 : (T g₁).1 xOne = 1 := by simp [T, picardBallOp_apply, F, g₁, xOne]
        have hT2 : (T g₂).1 xOne = 0 := by
          simp [T, picardBallOp_apply, F, g₂, picardBallCenter, xOne]
        rw [hT1, hT2] at hlow; simpa [Subtype.dist_eq] using hlow)
  have hnot_contractive : ¬ IsContractive T :=
    fun hcontr ↦ by linarith [isContractive_iff.mp hcontr g₁ g₂ hg_ne]
  exact ⟨hF_lip, by norm_num, ⟨g₁, g₂, hg_ne, hdist_g, hdist_Tg⟩, hnot_contractive,
    fun ⟨K, hK⟩ ↦ hnot_contractive (IsContractive.of_contractingWith hK)⟩

/-! ### Example 2.3.3: Exact Solution, Uniqueness, and Global Picard Iteration on $[0, 4]$ -/

/-- Exact closed-form solution $x(t) = 2t + 4 - 4e^{t/2}$ to $x'(t) = \frac{1}{2}x(t) - t$,
$x(0) = 0$. -/
def exampleOdeSol (t : ℝ) : ℝ := 2 * t + 4 - 4 * Real.exp (t / 2)

lemma exampleOdeSol_def (t : ℝ) : exampleOdeSol t = 2 * t + 4 - 4 * Real.exp (t / 2) := (rfl)

/-- Initial condition $x(0) = 0$ for `exampleOdeSol`. -/
@[simp] theorem exampleOdeSol_zero : exampleOdeSol 0 = 0 := by simp [exampleOdeSol]

/-- Global differential equation check: `exampleOdeSol` satisfies
$x'(t) = \frac{1}{2}x(t) - t$ for every $t \in \mathbb{R}$. -/
theorem hasDerivAt_exampleOdeSol (t : ℝ) :
    HasDerivAt exampleOdeSol ((1 / 2 : ℝ) * exampleOdeSol t - t) t := by
  have hlin : HasDerivAt (fun u : ℝ ↦ 2 * u + 4) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).add_const (4 : ℝ)
  have hexp : HasDerivAt (fun u : ℝ ↦ 4 * Real.exp (u / 2)) (2 * Real.exp (t / 2)) t := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u / 2) (1 / 2 : ℝ) t := by
      simpa using (hasDerivAt_id t).div_const (2 : ℝ)
    convert h1.exp.const_mul (4 : ℝ) using 1; ring
  have hsub : HasDerivAt exampleOdeSol (2 - 2 * Real.exp (t / 2)) t :=
    (hlin.sub hexp).congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by simp [exampleOdeSol])
  convert hsub using 1; rw [exampleOdeSol_def]; ring

private lemma lipschitzWith_exampleOdeField (t : ℝ) :
    LipschitzWith (1 / 2 : ℝ≥0) (fun x : ℝ ↦ (1 / 2 : ℝ) * x - t) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  change |(1 / 2 : ℝ) * x₁ - t - ((1 / 2 : ℝ) * x₂ - t)| ≤ (1 / 2 : ℝ) * |x₁ - x₂|
  rw [show (1 / 2 : ℝ) * x₁ - t - ((1 / 2 : ℝ) * x₂ - t) = (1 / 2 : ℝ) * (x₁ - x₂) by ring,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Global uniqueness on $\mathbb{R}$ for $y(0) = 0$, $y'(t) = \frac{1}{2}y(t) - t$. -/
theorem eq_exampleOdeSol_of_ivp {y : ℝ → ℝ} (hy₀ : y 0 = 0)
    (hy : ∀ t : ℝ, HasDerivAt y ((1 / 2 : ℝ) * y t - t) t) : y = exampleOdeSol :=
  ODE_solution_unique_univ (s := fun _ ↦ univ)
    (fun t ↦ (lipschitzWith_exampleOdeField t).lipschitzOnWith)
    (fun t ↦ ⟨hy t, trivial⟩) (fun t ↦ ⟨hasDerivAt_exampleOdeSol t, trivial⟩)
    (hy₀.trans exampleOdeSol_zero.symm)

/-- Interval uniqueness on $[0, 4]$ for $y(0) = 0$, $y'(t) = \frac{1}{2}y(t) - t$. -/
theorem eqOn_exampleOdeSol_Icc_zero_four {y : ℝ → ℝ} (hy₀ : y 0 = 0)
    (hy : ∀ t ∈ Icc (0 : ℝ) 4, HasDerivWithinAt y ((1 / 2 : ℝ) * y t - t) (Icc (0 : ℝ) 4) t) :
    EqOn y exampleOdeSol (Icc (0 : ℝ) 4) :=
  ODE_solution_unique lipschitzWith_exampleOdeField (HasDerivWithinAt.continuousOn hy)
    (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc ht (hy t (Ico_subset_Icc_self ht)))
    (HasDerivWithinAt.continuousOn fun t _ ↦ (hasDerivAt_exampleOdeSol t).hasDerivWithinAt)
    (fun t _ ↦ (hasDerivAt_exampleOdeSol t).hasDerivWithinAt)
    (hy₀.trans exampleOdeSol_zero.symm)

/-- Picard operator $(Tg)(t) = \int_0^t \left(\frac{1}{2}g(u) - u\right)\,du$ for Example 2.3.3
on $C([0, 4], \mathbb{R})$. -/
def exampleOdePicardOp (g : C(Icc (0 : ℝ) 4, ℝ)) : C(Icc (0 : ℝ) 4, ℝ) :=
  let F : ℝ → ℝ → ℝ := fun u y ↦ (1 / 2 : ℝ) * y - u
  let h04 : (0 : ℝ) ≤ 4 := by norm_num
  let gExt : ℝ → ℝ := fun u ↦ g (projIcc 0 4 h04 u)
  have hx₀ : (0 : ℝ) ∈ Icc (0 : ℝ) 4 := ⟨le_rfl, h04⟩
  have hF_cont : ContinuousOn (uncurry F) (Icc (0 : ℝ) 4 ×ˢ univ) :=
    ((continuous_const.mul continuous_snd).sub continuous_fst).continuousOn
  have hgExt_cont : Continuous gExt := g.continuous.comp (@continuous_projIcc ℝ _ 0 4 h04 _ _)
  have hderiv : ∀ x ∈ Icc (0 : ℝ) 4,
      HasDerivWithinAt (fun t ↦ ODE.picard F 0 0 gExt t) (F x (gExt x)) (Icc (0 : ℝ) 4) x :=
    fun x hx ↦ ODE.hasDerivWithinAt_picard_Icc hx₀ hF_cont hgExt_cont.continuousOn
      (fun _ _ ↦ trivial) 0 hx
  have hcont_pic : Continuous fun t : Icc (0 : ℝ) 4 ↦ ODE.picard F 0 0 gExt t.1 :=
    (HasDerivWithinAt.continuousOn hderiv).comp_continuous continuous_subtype_val fun x ↦ x.2
  have hcont : Continuous fun t : Icc (0 : ℝ) 4 ↦ ∫ u in (0 : ℝ)..t.1, F u (gExt u) := by
    simpa only [ODE.picard_apply, zero_add] using hcont_pic
  ⟨fun t ↦ ∫ u in (0 : ℝ)..t.1, F u (gExt u), hcont⟩

lemma exampleOdePicardOp_apply (g : C(Icc (0 : ℝ) 4, ℝ)) (t : Icc (0 : ℝ) 4) :
    exampleOdePicardOp g t =
      ∫ u in (0 : ℝ)..t.1, ((1 / 2 : ℝ) * g (projIcc 0 4 (by norm_num) u) - u) := (rfl)

/-- Restriction of the exact solution `exampleOdeSol` to $C([0, 4], \mathbb{R})$. -/
def exampleOdeSolC : C(Icc (0 : ℝ) 4, ℝ) :=
  ⟨fun t ↦ exampleOdeSol t.1,
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_exampleOdeSol x).continuousAt).comp continuous_subtype_val⟩

@[simp] lemma exampleOdeSolC_apply (t : Icc (0 : ℝ) 4) :
    exampleOdeSolC t = exampleOdeSol t.1 := (rfl)

/-- `exampleOdeSolC` is a fixed point of `exampleOdePicardOp` on $[0, 4]$. -/
theorem isFixedPt_exampleOdePicardOp_exampleOdeSolC :
    IsFixedPt exampleOdePicardOp exampleOdeSolC := by
  ext t; rw [exampleOdePicardOp_apply, exampleOdeSolC_apply]
  have hcongr : EqOn (fun u ↦ (1 / 2 : ℝ) * exampleOdeSolC (projIcc 0 4 (by norm_num) u) - u)
      (fun u ↦ (1 / 2 : ℝ) * exampleOdeSol u - u) (uIcc 0 t.1) := fun u hu ↦ by
    have huI : u ∈ Icc (0 : ℝ) 4 := uIcc_subset_Icc ⟨le_rfl, by norm_num⟩ t.2 hu
    simp only [exampleOdeSolC_apply, coe_projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 4) huI]
  rw [intervalIntegral.integral_congr hcongr]
  have hsol_cont : Continuous exampleOdeSol :=
    continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_exampleOdeSol u).continuousAt
  have hint : IntervalIntegrable (fun u ↦ (1 / 2 : ℝ) * exampleOdeSol u - u) volume 0 t.1 :=
    ((continuous_const.mul hsol_cont).sub continuous_id).intervalIntegrable 0 t.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_exampleOdeSol u) hint
  simpa [exampleOdeSol_zero] using hftc

/-- Although Picard iteration on $[0, 4]$ converges to `exampleOdeSolC` (Figure `fig:EDOwithBCP`),
`exampleOdePicardOp` itself is **not** a one-step contraction in the sup-norm on $[0, 4]$ because
$hL = 4 \cdot \frac{1}{2} = 2 > 1$: $\|T(1) - T(0)\|_\infty = 2 > 1 = \|1 - 0\|_\infty$. -/
theorem not_isContractive_exampleOdePicardOp : ¬ IsContractive exampleOdePicardOp := by
  intro hcontr
  let g₁ : C(Icc (0 : ℝ) 4, ℝ) := ContinuousMap.const _ 1
  let g₀ : C(Icc (0 : ℝ) 4, ℝ) := ContinuousMap.const _ 0
  let t₀ : Icc (0 : ℝ) 4 := ⟨0, ⟨le_rfl, by norm_num⟩⟩
  let t₄ : Icc (0 : ℝ) 4 := ⟨4, ⟨by norm_num, le_rfl⟩⟩
  have hne : g₁ ≠ g₀ := fun heq ↦ by
    have h0 := ContinuousMap.congr_fun heq t₀
    norm_num [g₁, g₀] at h0
  have hdist_g : dist g₁ g₀ = 1 := le_antisymm
    (by rw [ContinuousMap.dist_le zero_le_one]; intro _; norm_num [g₁, g₀])
    (by simpa [g₁, g₀] using ContinuousMap.dist_apply_le_dist (f := g₁) (g := g₀) t₀)
  have hdiff : dist (exampleOdePicardOp g₁ t₄) (exampleOdePicardOp g₀ t₄) = 2 := by
    rw [exampleOdePicardOp_apply, exampleOdePicardOp_apply, Real.dist_eq]
    have hi1 : IntervalIntegrable (fun u : ℝ ↦ (1 / 2 : ℝ) * 1 - u) volume 0 4 :=
      (continuous_const.sub continuous_id).intervalIntegrable 0 4
    have hi0 : IntervalIntegrable (fun u : ℝ ↦ (1 / 2 : ℝ) * 0 - u) volume 0 4 :=
      (continuous_const.sub continuous_id).intervalIntegrable 0 4
    have hsub : (∫ u in (0 : ℝ)..4, ((1 / 2 : ℝ) * 1 - u)) -
        (∫ u in (0 : ℝ)..4, ((1 / 2 : ℝ) * 0 - u)) = ∫ _u in (0 : ℝ)..4, (1 / 2 : ℝ) := by
      rw [← intervalIntegral.integral_sub hi1 hi0]
      refine intervalIntegral.integral_congr fun u _ ↦ by ring
    change |(∫ u in (0 : ℝ)..4, ((1 / 2 : ℝ) * 1 - u)) -
      (∫ u in (0 : ℝ)..4, ((1 / 2 : ℝ) * 0 - u))| = 2
    rw [hsub, intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hlow := hdiff.symm.le.trans
    (ContinuousMap.dist_apply_le_dist (f := exampleOdePicardOp g₁) (g := exampleOdePicardOp g₀) t₄)
  linarith [isContractive_iff.mp hcontr g₁ g₀ hne]

/-- Factorial iterate bound on $[0, 4]$ for Example 2.3.3:
$|(T^{[n]} g)(t) - (T^{[n]} g_1)(t)| \le \frac{(t / 2)^n}{n!}\,\|g - g_1\|_\infty$ for every
$n \in \mathbb{N}$ and $t \in [0, 4]$. -/
theorem abs_iterate_exampleOdePicardOp_sub_le (g g₁ : C(Icc (0 : ℝ) 4, ℝ)) (n : ℕ)
    (t : Icc (0 : ℝ) 4) :
    |(exampleOdePicardOp^[n] g) t - (exampleOdePicardOp^[n] g₁) t| ≤
      (t.1 / 2) ^ n / (n.factorial : ℝ) * dist g g₁ := by
  induction n generalizing t with
  | zero =>
    simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := g) (g := g₁) t
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', exampleOdePicardOp_apply,
      exampleOdePicardOp_apply]
    let gₙ := exampleOdePicardOp^[n] g
    let g₁ₙ := exampleOdePicardOp^[n] g₁
    have hint : ∀ u : C(Icc (0 : ℝ) 4, ℝ), IntervalIntegrable
        (fun s ↦ (1 / 2 : ℝ) * u (projIcc 0 4 (by norm_num) s) - s) volume 0 t.1 :=
      fun u ↦ (((continuous_const.mul (u.continuous.comp continuous_projIcc)).sub
        continuous_id).intervalIntegrable 0 t.1)
    rw [← intervalIntegral.integral_sub (hint gₙ) (hint g₁ₙ)]
    have hsub_eq : EqOn
        (fun s ↦ ((1 / 2 : ℝ) * gₙ (projIcc 0 4 (by norm_num) s) - s) -
          ((1 / 2 : ℝ) * g₁ₙ (projIcc 0 4 (by norm_num) s) - s))
        (fun s ↦ (1 / 2 : ℝ) * (gₙ (projIcc 0 4 (by norm_num) s) -
          g₁ₙ (projIcc 0 4 (by norm_num) s)))
        (uIcc 0 t.1) := fun s _ ↦ by ring
    rw [intervalIntegral.integral_congr hsub_eq, ← Real.norm_eq_abs]
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun s ↦ (1 / 2 : ℝ) * (gₙ (projIcc 0 4 (by norm_num) s) -
        g₁ₙ (projIcc 0 4 (by norm_num) s)))
      (a := 0) (b := t.1) t.2.1
    have hcont_l : Continuous fun s : ℝ ↦ ‖(1 / 2 : ℝ) *
        (gₙ (projIcc 0 4 (by norm_num) s) - g₁ₙ (projIcc 0 4 (by norm_num) s))‖ :=
      (continuous_const.mul ((gₙ.continuous.comp continuous_projIcc).sub
        (g₁ₙ.continuous.comp continuous_projIcc))).norm
    have hcont_r : Continuous fun s : ℝ ↦
        (1 / 2 : ℝ) * ((s / 2) ^ n / (n.factorial : ℝ) * dist g g₁) := by fun_prop
    have hmono := intervalIntegral.integral_mono_on (μ := volume) t.2.1
      (hcont_l.intervalIntegrable 0 t.1) (hcont_r.intervalIntegrable 0 t.1) fun s hs ↦ by
      have hsI : s ∈ Icc (0 : ℝ) 4 := ⟨hs.1, hs.2.trans t.2.2⟩
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
        projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 4) hsI]
      exact mul_le_mul_of_nonneg_left (ih ⟨s, hsI⟩) (by norm_num)
    have hderiv : ∀ s : ℝ, HasDerivAt
        (fun u : ℝ ↦ (u / 2) ^ (n + 1) / ((n + 1).factorial : ℝ) * dist g g₁)
        ((1 / 2 : ℝ) * ((s / 2) ^ n / (n.factorial : ℝ) * dist g g₁)) s := fun s ↦ by
      have hpow : HasDerivAt (fun u : ℝ ↦ (u / 2) ^ (n + 1))
          (((n + 1 : ℕ) : ℝ) * (s / 2) ^ n * (1 / 2)) s := by
        simpa using ((hasDerivAt_id' s).div_const (2 : ℝ)).fun_pow (n + 1)
      have hdiv := (hpow.div_const ((n + 1).factorial : ℝ)).mul_const (dist g g₁)
      convert hdiv using 1
      have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [hfac]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hfn : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
      (hcont_r.intervalIntegrable 0 t.1)
    have hzero : ((0 : ℝ) / 2) ^ (n + 1) / ((n + 1).factorial : ℝ) * dist g g₁ = 0 := by
      simp [zero_pow (Nat.succ_ne_zero n)]
    rw [hftc, hzero, sub_zero] at hmono
    exact hnorm.trans hmono

/-- While `exampleOdePicardOp` is not a one-step contraction on $[0, 4]$, its fourth iterate
`exampleOdePicardOp^[4]` is a Banach contraction with constant $K = \frac{2^4}{4!} = \frac{2}{3}$.
-/
theorem contractingWith_iterate_four_exampleOdePicardOp :
    ContractingWith (2 / 3 : ℝ≥0) (exampleOdePicardOp^[4]) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun g g₁ ↦ ?_⟩
  rw [ContinuousMap.dist_le (by positivity)]; intro t
  rw [Real.dist_eq]
  refine (abs_iterate_exampleOdePicardOp_sub_le g g₁ 4 t).trans ?_
  have ht2 : t.1 / 2 ≤ 2 := by linarith [t.2.2]
  have hpow : (t.1 / 2) ^ 4 ≤ (2 : ℝ) ^ 4 :=
    pow_le_pow_left₀ (by linarith [t.2.1]) ht2 4
  have hnum : (t.1 / 2) ^ 4 / ((4).factorial : ℝ) ≤ (2 : ℝ) / 3 := by
    have hle := div_le_div_of_nonneg_right hpow (by positivity : (0 : ℝ) ≤ ((4).factorial : ℝ))
    norm_num [Nat.factorial] at hle ⊢; exact hle
  exact mul_le_mul_of_nonneg_right hnum dist_nonneg

/-- Global convergence on $[0, 4]$ (cf. Figure `fig:EDOwithBCP`): starting from **any** continuous
initial function $g_0 \in C([0, 4], \mathbb{R})$, the Picard iterates
`exampleOdePicardOp^[n] g₀` converge uniformly on $[0, 4]$ to the exact solution
`exampleOdeSolC`. -/
theorem tendsto_iterate_exampleOdePicardOp (g₀ : C(Icc (0 : ℝ) 4, ℝ)) :
    Tendsto (fun n ↦ exampleOdePicardOp^[n] g₀) atTop (𝓝 exampleOdeSolC) := by
  have hK := contractingWith_iterate_four_exampleOdePicardOp
  have hfix : ContractingWith.fixedPoint (exampleOdePicardOp^[4]) hK = exampleOdeSolC :=
    (hK.fixedPoint_unique (isFixedPt_exampleOdePicardOp_exampleOdeSolC.iterate 4)).symm
  rw [Metric.tendsto_atTop]; intro ε hε
  let C : ℝ := ∑ r ∈ Finset.range 4,
    dist (exampleOdePicardOp^[r] g₀) ((exampleOdePicardOp^[4]) (exampleOdePicardOp^[r] g₀))
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ dist_nonneg
  have hlim : Tendsto (fun m : ℕ ↦ ((2 / 3 : ℝ) ^ m / (1 - 2 / 3)) * C) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (2 / 3 : ℝ) < 1)).div_const (1 - 2 / 3 : ℝ)).mul_const C
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε))
  refine ⟨4 * M, fun n hn ↦ ?_⟩
  have hq : M ≤ n / 4 := by omega
  have hr : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  have hdecomp : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  have hstep : exampleOdePicardOp^[n] g₀ =
      (exampleOdePicardOp^[4])^[n / 4] (exampleOdePicardOp^[n % 4] g₀) := by
    conv_lhs => rw [hdecomp]
    rw [Function.iterate_add_apply, Function.iterate_mul]
  rw [hstep, ← hfix]
  have hap := apriori_dist_iterate_le hK (exampleOdePicardOp^[n % 4] g₀) (n / 4)
  have hleC : dist (exampleOdePicardOp^[n % 4] g₀)
      ((exampleOdePicardOp^[4]) (exampleOdePicardOp^[n % 4] g₀)) ≤ C :=
    Finset.single_le_sum (f := fun r ↦ dist (exampleOdePicardOp^[r] g₀)
      ((exampleOdePicardOp^[4]) (exampleOdePicardOp^[r] g₀)))
      (fun _ _ ↦ dist_nonneg) (Finset.mem_range.mpr hr)
  refine (hap.trans ?_).trans_lt (hM (n / 4) hq)
  simpa using mul_le_mul_of_nonneg_left hleC (by positivity)

end Papers.arxiv_2410_03706

end
end
