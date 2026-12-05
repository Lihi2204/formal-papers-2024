module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong T. M. Chu, Meixia Lin, Kim-Chuan Toh,
   "Wasserstein distributionally robust optimization and its tractable regularization
   formulations", arXiv:2402.03942, https://arxiv.org/abs/2402.03942. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03942.Defs
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Minimax Interchange on Wasserstein Ambiguity Balls

This module formalizes the minimax interchange theorem on Wasserstein ambiguity balls from
Section 5 of *Wasserstein distributionally robust optimization and its tractable regularization
formulations* by Hong T. M. Chu, Meixia Lin, and Kim-Chuan Toh (`arXiv:2402.03942`), in Lean with
standard axioms.

1. **One-dimensional Ky Fan / Sion minimax theorem (`IsConcavelikeOn`)**: for any set `S : Set X`
   and compact real interval `Set.Icc a b` (`a ≤ b`), a function `F : X → ℝ → ℝ` that is
   concavelike on `S × Set.Icc a b` and convex and lower semicontinuous in `t ∈ Set.Icc a b`
   for each `x ∈ S` satisfies minimax equality in `EReal` unconditionally and (for nonempty `S`)
   in `ℝ` under boundedness in `x`.
2. **Minimax interchange on Wasserstein ambiguity balls**: treating `wassersteinDiscrepancy d r` as
   a cost function on `ProbabilityMeasure Z`, localizing the `t`-infimum via coercivity and weak
   Lipschitz continuity at `{P₀}` yields the repaired `sup`-`inf` exchange theorem on
   `wassersteinBall d r P₀.toMeasure δ`.
3. **Counterexample to unrepaired global concavelikeness**: a four-point metric-space
   counterexample showing that concavelikeness on all of `ProbabilityMeasure Z × ℝ` does not imply
   minimax equality on `wassersteinBall d r P₀.toMeasure δ`.

## Main declarations

- `Papers.arxiv_2402_03942.IsConcavelikeOn`,
  `Papers.arxiv_2402_03942.iSup₂_iInf₂_Icc_eq_iInf₂_iSup₂_of_isConcavelikeOn`,
  `Papers.arxiv_2402_03942.sSup_sInf_Icc_eq_sInf_sSup_of_isConcavelikeOn`,
  `Papers.arxiv_2402_03942.sSup_sInf_Icc_eq_sInf_sSup_of_isConcavelikeOn_of_abs_sub_le`.
- `Papers.arxiv_2402_03942.IsCoerciveReal`,
  `Papers.arxiv_2402_03942.bddBelow_range_of_mem_wassersteinBall`,
  `Papers.arxiv_2402_03942.bddAbove_image_wassersteinBall`,
  `Papers.arxiv_2402_03942.bddAbove_sInf_range_wassersteinBall`,
  `Papers.arxiv_2402_03942.bddBelow_range_sSup_wassersteinBall`,
  `Papers.arxiv_2402_03942.sSup_iInf_eq_iInf_sSup_wassersteinBall`,
  `Papers.arxiv_2402_03942.iSup₂_iInf_eq_iInf_iSup₂_wassersteinBall`.
- `Papers.arxiv_2402_03942.fin4CounterexampleCost`,
  `Papers.arxiv_2402_03942.fin4CounterexampleMetric`,
  `Papers.arxiv_2402_03942.fin4CounterexampleObj`,
  `Papers.arxiv_2402_03942.exists_counterexample_unrepaired_exchange`.

## Source correspondence

- Section 5 (lines 1291–1296): diagonal vanishing `wassersteinDiscrepancy_self_eq_zero` from
  `Papers.arxiv_2402_03942.Defs` and weak Lipschitz property on `ProbabilityMeasure Z`.
- Section 5, Theorem 5.1 (`\label{thm:exchange}`, lines 1297–1360):
  `sSup_iInf_eq_iInf_sSup_wassersteinBall`, `iSup₂_iInf_eq_iInf_iSup₂_wassersteinBall`, via the
  one-dimensional Sion–Ky Fan theorem `sSup_sInf_Icc_eq_sInf_sSup_of_isConcavelikeOn`.

## Formalization Notes

In `arXiv:2402.03942`, Section 5, Theorem 5.1 assumes that
`\mathcal{F}` is concavelike on `\mathcal{P}(\mathcal{Z}) \times \mathbb{R}`, whereas the proof
applies Sion's minimax theorem on the restricted Wasserstein ambiguity ball
`\{\mathbb{P} \in \mathcal{P}(\mathcal{Z}) \mid`
`\mathcal{W}_{d,r}(\mathbb{P}, \mathbb{P}_N) \leq \delta\}` and the compact interval
`[t_N - \Delta_N, t_N + \Delta_N]`. Concavelikeness on the full space
`\mathcal{P}(\mathcal{Z}) \times \mathbb{R}` does not imply concavelikeness on the ambiguity
ball because a dominating distribution `\mathbb{P}` in the concavelike condition may lie outside
the ball. The four-point metric-space counterexample `exists_counterexample_unrepaired_exchange`
satisfies all stated hypotheses of Theorem 5.1 on `\mathcal{P}(\mathcal{Z}) \times \mathbb{R}`
while producing a strict minimax gap (`\leq 4/5` versus `\geq 1`). Restricting concavelikeness
to the ambiguity ball repairs the statement (`sSup_iInf_eq_iInf_sSup_wassersteinBall`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2402_03942

/-! ### 1. One-dimensional Ky Fan / Sion minimax theorem -/

section OneDimMinimax

/-- A function `F : X → ℝ → ℝ` is **concavelike on `S × T`** if for any `x₁, x₂ ∈ S` and
`ν ∈ Set.Icc 0 1`, there exists `x ∈ S` dominating `ν * F x₁ t + (1 - ν) * F x₂ t` uniformly
across all `t ∈ T`. -/
def IsConcavelikeOn {X : Type*} (S : Set X) (T : Set ℝ) (F : X → ℝ → ℝ) : Prop :=
  ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ ν ∈ Set.Icc (0 : ℝ) 1, ∃ x ∈ S, ∀ t ∈ T,
    ν * F x₁ t + (1 - ν) * F x₂ t ≤ F x t

/-- Definitional equation for `IsConcavelikeOn`. -/
theorem isConcavelikeOn_def {X : Type*} (S : Set X) (T : Set ℝ) (F : X → ℝ → ℝ) :
    IsConcavelikeOn S T F =
      (∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ ν ∈ Set.Icc (0 : ℝ) 1, ∃ x ∈ S, ∀ t ∈ T,
        ν * F x₁ t + (1 - ν) * F x₂ t ≤ F x t) := rfl

/-- Characterization of `IsConcavelikeOn`. -/
@[simp, grind =]
theorem isConcavelikeOn_iff {X : Type*} {S : Set X} {T : Set ℝ} {F : X → ℝ → ℝ} :
    IsConcavelikeOn S T F ↔
      ∀ x₁ ∈ S, ∀ x₂ ∈ S, ∀ ν ∈ Set.Icc (0 : ℝ) 1, ∃ x ∈ S, ∀ t ∈ T,
        ν * F x₁ t + (1 - ν) * F x₂ t ≤ F x t := Iff.rfl

/-- Antitonicity of `IsConcavelikeOn` in the target domain `T`. -/
theorem IsConcavelikeOn.mono_target {X : Type*} {S : Set X} {T T' : Set ℝ} (hTT' : T' ⊆ T)
    {F : X → ℝ → ℝ} (hF : IsConcavelikeOn S T F) : IsConcavelikeOn S T' F :=
  fun x₁ hx₁ x₂ hx₂ ν hν ↦
    let ⟨x, hx, hle⟩ := hF x₁ hx₁ x₂ hx₂ ν hν
    ⟨x, hx, fun t ht ↦ hle t (hTT' ht)⟩

private lemma coe_sSup_image_eq_iSup₂ {α : Type*} {S : Set α} (hS : S.Nonempty) {f : α → ℝ}
    (hbdd : BddAbove (f '' S)) : ((sSup (f '' S) : ℝ) : EReal) = ⨆ x ∈ S, (f x : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.2 (le_csSup hbdd ⟨x, hx, rfl⟩))
  have hSne : (f '' S).Nonempty := Set.Nonempty.image f hS
  obtain ⟨u, hu⟩ := hbdd
  obtain ⟨x₀, hx₀⟩ := hS
  set M : EReal := ⨆ x ∈ S, (f x : EReal)
  have hM_top : M ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top u)
      (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.2 (hu ⟨x, hx, rfl⟩))
  have hM_bot : M ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot _)
      (le_iSup₂ (f := fun x _ ↦ (f x : EReal)) x₀ hx₀)
  rw [← EReal.coe_toReal hM_top hM_bot, EReal.coe_le_coe_iff]
  refine csSup_le hSne ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hM_top hM_bot]
  exact le_iSup₂ (f := fun x _ ↦ (f x : EReal)) x hx

private lemma coe_sInf_image_eq_iInf₂ {α : Type*} {S : Set α} (hS : S.Nonempty) {f : α → ℝ}
    (hbdd : BddBelow (f '' S)) : ((sInf (f '' S) : ℝ) : EReal) = ⨅ x ∈ S, (f x : EReal) := by
  refine le_antisymm (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.2 (csInf_le hbdd ⟨x, hx, rfl⟩)) ?_
  have hSne : (f '' S).Nonempty := Set.Nonempty.image f hS
  obtain ⟨l, hl⟩ := hbdd
  obtain ⟨x₀, hx₀⟩ := hS
  set M : EReal := ⨅ x ∈ S, (f x : EReal)
  have hM_bot : M ≠ ⊥ :=
    ne_bot_of_le_ne_bot (EReal.coe_ne_bot l)
      (le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.2 (hl ⟨x, hx, rfl⟩))
  have hM_top : M ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _)
      (iInf₂_le (f := fun x _ ↦ (f x : EReal)) x₀ hx₀)
  rw [← EReal.coe_toReal hM_top hM_bot, EReal.coe_le_coe_iff]
  refine le_csInf hSne ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal hM_top hM_bot]
  exact iInf₂_le (f := fun x _ ↦ (f x : EReal)) x hx

private lemma coe_sInf_range_eq_iInf {α : Type*} [Nonempty α] {f : α → ℝ}
    (hbdd : BddBelow (Set.range f)) :
    ((sInf (Set.range f) : ℝ) : EReal) = ⨅ x, (f x : EReal) := by
  have himg : f '' Set.univ = Set.range f := Set.image_univ
  have h := coe_sInf_image_eq_iInf₂ Set.univ_nonempty (by rwa [himg])
  simpa [himg] using h

private lemma pairwise_nonempty_sublevel_of_isConcavelikeOn {X : Type*} {S : Set X}
    {a b : ℝ} (hab : a ≤ b) {F : X → ℝ → ℝ}
    (hconc : IsConcavelikeOn S (Set.Icc a b) F)
    (hconv : ∀ x ∈ S, ConvexOn ℝ (Set.Icc a b) (F x))
    {c c' : ℝ} (hc'c : c' < c)
    (hle : ∀ x ∈ S, ⨅ t ∈ Set.Icc a b, (F x t : EReal) < (c' : EReal))
    {x₁ x₂ : X} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) :
    ((Set.Icc a b ∩ F x₁ ⁻¹' Set.Iic c) ∩ (Set.Icc a b ∩ F x₂ ⁻¹' Set.Iic c)).Nonempty := by
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  let U : Set (ℝ × ℝ) := Set.Iio c ×ˢ Set.Iio c
  let C : Set (ℝ × ℝ) := {p : ℝ × ℝ | ∃ t ∈ Set.Icc a b, F x₁ t ≤ p.1 ∧ F x₂ t ≤ p.2}
  have hU_open : IsOpen U := isOpen_Iio.prod isOpen_Iio
  have hU_conv : Convex ℝ U := (convex_Iio c).prod (convex_Iio c)
  have hC_conv : Convex ℝ C := by
    rintro p ⟨tp, htp, hp1, hp2⟩ q ⟨tq, htq, hq1, hq2⟩ α β hα hβ hsum
    refine ⟨α * tp + β * tq, convex_Icc a b htp htq hα hβ hsum, ?_, ?_⟩
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      have h1 : F x₁ (α * tp + β * tq) ≤ α * F x₁ tp + β * F x₁ tq := by
        simpa only [smul_eq_mul] using (hconv x₁ hx₁).2 htp htq hα hβ hsum
      nlinarith
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have h2 : F x₂ (α * tp + β * tq) ≤ α * F x₂ tp + β * F x₂ tq := by
        simpa only [smul_eq_mul] using (hconv x₂ hx₂).2 htp htq hα hβ hsum
      nlinarith
  have hdisj : Disjoint U C := by
    rw [Set.disjoint_left]
    rintro ⟨p1, p2⟩ ⟨hp1, hp2⟩ ⟨t, ht, ht1, ht2⟩
    have hmem : t ∈ (Set.Icc a b ∩ F x₁ ⁻¹' Set.Iic c) ∩ (Set.Icc a b ∩ F x₂ ⁻¹' Set.Iic c) :=
      ⟨⟨ht, ht1.trans hp1.le⟩, ⟨ht, ht2.trans hp2.le⟩⟩
    rw [h_empty] at hmem
    exact hmem
  obtain ⟨f, u, hUf, hCf⟩ := geometric_hahn_banach_open hU_conv hU_open hC_conv hdisj
  let α₁ : ℝ := f (1, 0)
  let α₂ : ℝ := f (0, 1)
  have hf_eval : ∀ y₁ y₂ : ℝ, f (y₁, y₂) = y₁ * α₁ + y₂ * α₂ := fun y₁ y₂ ↦ by
    have hdecomp : (y₁, y₂) = y₁ • ((1 : ℝ), (0 : ℝ)) + y₂ • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hα₁_nonneg : 0 ≤ α₁ := by
    by_contra! hlt
    let y₁ : ℝ := min (c - 1) ((u - (c - 1) * α₂) / α₁ - 1)
    have hyU : (y₁, c - 1) ∈ U := ⟨(min_le_left _ _).trans_lt (sub_one_lt c), sub_one_lt c⟩
    have hfy : y₁ * α₁ + (c - 1) * α₂ < u := by simpa [hf_eval] using hUf (y₁, c - 1) hyU
    have hy_lt : y₁ < (u - (c - 1) * α₂) / α₁ := (min_le_right _ _).trans_lt (sub_one_lt _)
    have hmul : u - (c - 1) * α₂ < y₁ * α₁ := by
      have hm := mul_lt_mul_of_neg_right hy_lt hlt
      rwa [div_mul_cancel₀ _ hlt.ne] at hm
    linarith
  have hα₂_nonneg : 0 ≤ α₂ := by
    by_contra! hlt
    let y₂ : ℝ := min (c - 1) ((u - (c - 1) * α₁) / α₂ - 1)
    have hyU : (c - 1, y₂) ∈ U := ⟨sub_one_lt c, (min_le_left _ _).trans_lt (sub_one_lt c)⟩
    have hfy : (c - 1) * α₁ + y₂ * α₂ < u := by simpa [hf_eval] using hUf (c - 1, y₂) hyU
    have hy_lt : y₂ < (u - (c - 1) * α₁) / α₂ := (min_le_right _ _).trans_lt (sub_one_lt _)
    have hmul : u - (c - 1) * α₁ < y₂ * α₂ := by
      have hm := mul_lt_mul_of_neg_right hy_lt hlt
      rwa [div_mul_cancel₀ _ hlt.ne] at hm
    linarith
  have hu₀ : (c', c') ∈ U := ⟨hc'c, hc'c⟩
  have hq₀ : (F x₁ a, F x₂ a) ∈ C := ⟨a, left_mem_Icc.2 hab, le_rfl, le_rfl⟩
  have h_pos_sum : 0 < α₁ + α₂ := by
    refine lt_of_le_of_ne (add_nonneg hα₁_nonneg hα₂_nonneg) fun hzero ↦ ?_
    have hα1 : α₁ = 0 := by linarith
    have hα2 : α₂ = 0 := by linarith
    have hlt := lt_of_lt_of_le (hUf _ hu₀) (hCf _ hq₀)
    simp only [hf_eval, hα1, hα2, mul_zero, add_zero, lt_self_iff_false] at hlt
  let ν : ℝ := α₁ / (α₁ + α₂)
  have hν : ν ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hα₁_nonneg h_pos_sum.le, div_le_one_of_le₀ (by linarith) h_pos_sum.le⟩
  obtain ⟨x, hxS, hx_dom⟩ := hconc x₁ hx₁ x₂ hx₂ ν hν
  have hlt_x := hle x hxS
  rw [iInf_lt_iff] at hlt_x
  obtain ⟨t_star, ht_star⟩ := hlt_x
  rw [iInf_lt_iff] at ht_star
  obtain ⟨ht_mem, hF_lt⟩ := ht_star
  rw [EReal.coe_lt_coe_iff] at hF_lt
  have hsep := lt_of_lt_of_le (hUf (c', c') hu₀)
    (hCf (F x₁ t_star, F x₂ t_star) ⟨t_star, ht_mem, le_rfl, le_rfl⟩)
  rw [hf_eval, hf_eval] at hsep
  have h1ν : 1 - ν = α₂ / (α₁ + α₂) := by dsimp [ν]; field_simp [h_pos_sum.ne']; ring
  have hdiv : c' < ν * F x₁ t_star + (1 - ν) * F x₂ t_star := by
    rw [show ν * F x₁ t_star + (1 - ν) * F x₂ t_star =
        (F x₁ t_star * α₁ + F x₂ t_star * α₂) / (α₁ + α₂) by rw [h1ν]; dsimp [ν]; ring]
    exact (lt_div_iff₀ h_pos_sum).2 (by linarith)
  linarith [hx_dom t_star ht_mem]

private lemma finite_inter_convex_closed_Icc {X : Type*} {S : Set X} {a b : ℝ} (hab : a ≤ b)
    (K : X → Set ℝ) (hK_sub : ∀ x ∈ S, K x ⊆ Set.Icc a b) (hK_ne : ∀ x ∈ S, (K x).Nonempty)
    (hK_closed : ∀ x ∈ S, IsClosed (K x)) (hK_conv : ∀ x ∈ S, Convex ℝ (K x))
    (hK_pair : ∀ x₁ ∈ S, ∀ x₂ ∈ S, (K x₁ ∩ K x₂).Nonempty) (u : Finset S) :
    (Set.Icc a b ∩ ⋂ x ∈ u, K x.1).Nonempty := by
  rcases u.eq_empty_or_nonempty with rfl | hu
  · exact ⟨a, left_mem_Icc.2 hab, by simp⟩
  · let t_max : ℝ := u.sup' hu fun x ↦ sInf (K x.1)
    let t_min : ℝ := u.inf' hu fun x ↦ sSup (K x.1)
    have hK_bddB : ∀ x : S, BddBelow (K x.1) := fun x ↦ bddBelow_Icc.mono (hK_sub x.1 x.2)
    have hK_bddA : ∀ x : S, BddAbove (K x.1) := fun x ↦ bddAbove_Icc.mono (hK_sub x.1 x.2)
    have h_le : t_max ≤ t_min := by
      refine Finset.sup'_le hu _ fun x _ ↦ Finset.le_inf' hu _ fun y _ ↦ ?_
      obtain ⟨t, ht_x, ht_y⟩ := hK_pair x.1 x.2 y.1 y.2
      exact (csInf_le (hK_bddB x) ht_x).trans (le_csSup (hK_bddA y) ht_y)
    have h_mem_u : ∀ x ∈ u, t_max ∈ K x.1 := fun x hx ↦ by
      have hinf_mem := (hK_closed x.1 x.2).csInf_mem (hK_ne x.1 x.2) (hK_bddB x)
      have hsup_mem := (hK_closed x.1 x.2).csSup_mem (hK_ne x.1 x.2) (hK_bddA x)
      have ht_in : t_max ∈ Set.Icc (sInf (K x.1)) (sSup (K x.1)) :=
        ⟨Finset.le_sup' (fun z : S ↦ sInf (K z.1)) hx,
          h_le.trans (Finset.inf'_le (fun z : S ↦ sSup (K z.1)) hx)⟩
      exact (hK_conv x.1 x.2).ordConnected.out hinf_mem hsup_mem ht_in
    obtain ⟨x₀, hx₀⟩ := hu
    exact ⟨t_max, hK_sub x₀.1 x₀.2 (h_mem_u x₀ hx₀), Set.mem_iInter₂.2 h_mem_u⟩

/-- **One-dimensional Ky Fan / Sion minimax theorem (`EReal` form)**: for any set `S : Set X`,
interval `Set.Icc a b` (`a ≤ b`), and `F : X → ℝ → ℝ` that is concavelike on `S × Set.Icc a b`
and convex and lower semicontinuous on `Set.Icc a b` for each `x ∈ S`,
`⨆ x ∈ S, ⨅ t ∈ Set.Icc a b, (F x t : EReal) = ⨅ t ∈ Set.Icc a b, ⨆ x ∈ S, (F x t : EReal)`. -/
theorem iSup₂_iInf₂_Icc_eq_iInf₂_iSup₂_of_isConcavelikeOn {X : Type*} {S : Set X}
    {a b : ℝ} (hab : a ≤ b) {F : X → ℝ → ℝ}
    (hconc : IsConcavelikeOn S (Set.Icc a b) F)
    (hconv : ∀ x ∈ S, ConvexOn ℝ (Set.Icc a b) (F x))
    (hlsc : ∀ x ∈ S, LowerSemicontinuousOn (F x) (Set.Icc a b)) :
    (⨆ x ∈ S, ⨅ t ∈ Set.Icc a b, (F x t : EReal)) =
      ⨅ t ∈ Set.Icc a b, ⨆ x ∈ S, (F x t : EReal) := by
  refine le_antisymm
    (iSup₂_le fun x hx ↦ le_iInf₂ fun t ht ↦ iInf₂_le_of_le t ht (le_iSup₂_of_le x hx le_rfl)) ?_
  set M : EReal := ⨆ x ∈ S, ⨅ t ∈ Set.Icc a b, (F x t : EReal)
  by_cases hM_top : M = ⊤
  · rw [hM_top]; exact le_top
  by_contra! h_lt
  obtain ⟨c, hMc, hca⟩ := EReal.exists_between_coe_real h_lt
  obtain ⟨c', hMc', hc'c⟩ := EReal.exists_between_coe_real hMc
  rw [EReal.coe_lt_coe_iff] at hc'c
  let K : X → Set ℝ := fun x ↦ Set.Icc a b ∩ F x ⁻¹' Set.Iic c
  have hle_x : ∀ x ∈ S, ⨅ t ∈ Set.Icc a b, (F x t : EReal) < (c' : EReal) := fun x hx ↦
    lt_of_le_of_lt (le_iSup₂ (f := fun x _ ↦ ⨅ t ∈ Set.Icc a b, (F x t : EReal)) x hx) hMc'
  have hK_ne : ∀ x ∈ S, (K x).Nonempty := fun x hx ↦ by
    have hlt := hle_x x hx
    rw [iInf_lt_iff] at hlt
    obtain ⟨t, ht⟩ := hlt
    rw [iInf_lt_iff] at ht
    obtain ⟨ht_mem, hFt⟩ := ht
    rw [EReal.coe_lt_coe_iff] at hFt
    exact ⟨t, ht_mem, (hFt.trans hc'c).le⟩
  have hK_closed : ∀ x ∈ S, IsClosed (K x) := fun x hx ↦
    ((hlsc x hx).isCompact_inter_preimage_Iic isCompact_Icc c).isClosed
  have hK_conv : ∀ x ∈ S, Convex ℝ (K x) := fun x hx ↦ (hconv x hx).convex_le c
  have hK_pair : ∀ x₁ ∈ S, ∀ x₂ ∈ S, (K x₁ ∩ K x₂).Nonempty := fun x₁ hx₁ x₂ hx₂ ↦
    pairwise_nonempty_sublevel_of_isConcavelikeOn hab hconc hconv hc'c hle_x hx₁ hx₂
  have hfin := finite_inter_convex_closed_Icc hab K (fun _ _ ↦ Set.inter_subset_left) hK_ne
    hK_closed hK_conv hK_pair
  obtain ⟨t_star, ht_Icc, ht_inter⟩ :=
    isCompact_Icc.inter_iInter_nonempty (fun x : S ↦ K x.1) (fun x ↦ hK_closed x.1 x.2) hfin
  have hsup_le : ⨆ x ∈ S, (F x t_star : EReal) ≤ (c : EReal) := by
    refine iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.2 ?_
    exact (Set.mem_iInter.1 ht_inter ⟨x, hx⟩).2
  have hinf_le : ⨅ t ∈ Set.Icc a b, ⨆ x ∈ S, (F x t : EReal) ≤ (c : EReal) :=
    (iInf₂_le (f := fun t _ ↦ ⨆ x ∈ S, (F x t : EReal)) t_star ht_Icc).trans hsup_le
  exact (lt_of_lt_of_le hca hinf_le).false

/-- **One-dimensional Ky Fan / Sion minimax theorem (`ℝ` form)**: under the hypotheses of
`iSup₂_iInf₂_Icc_eq_iInf₂_iSup₂_of_isConcavelikeOn` for a nonempty `S : Set X` together with
pointwise upper boundedness in `x ∈ S`, `sSup` over `S` and `sInf` over `Set.Icc a b` commute in
`ℝ`. -/
theorem sSup_sInf_Icc_eq_sInf_sSup_of_isConcavelikeOn {X : Type*} {S : Set X}
    (hS : S.Nonempty) {a b : ℝ} (hab : a ≤ b) {F : X → ℝ → ℝ}
    (hconc : IsConcavelikeOn S (Set.Icc a b) F)
    (hconv : ∀ x ∈ S, ConvexOn ℝ (Set.Icc a b) (F x))
    (hlsc : ∀ x ∈ S, LowerSemicontinuousOn (F x) (Set.Icc a b))
    (hbdd : ∀ t ∈ Set.Icc a b, BddAbove ((fun x ↦ F x t) '' S)) :
    sSup ((fun x ↦ sInf (F x '' Set.Icc a b)) '' S) =
      sInf ((fun t ↦ sSup ((fun x ↦ F x t) '' S)) '' Set.Icc a b) := by
  have hIcc_ne : (Set.Icc a b).Nonempty := ⟨a, left_mem_Icc.2 hab⟩
  have hbdd_inf_above : BddAbove ((fun x ↦ sInf (F x '' Set.Icc a b)) '' S) := by
    obtain ⟨U, hU⟩ := hbdd a (left_mem_Icc.2 hab)
    refine ⟨U, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hbdd_x : BddBelow (F x '' Set.Icc a b) := (hlsc x hx).bddBelow_of_isCompact isCompact_Icc
    exact (csInf_le hbdd_x ⟨a, left_mem_Icc.2 hab, rfl⟩).trans (hU ⟨x, hx, rfl⟩)
  have hbdd_sup_below : BddBelow ((fun t ↦ sSup ((fun x ↦ F x t) '' S)) '' Set.Icc a b) := by
    obtain ⟨x₀, hx₀⟩ := hS
    have hbdd_x₀ : BddBelow (F x₀ '' Set.Icc a b) :=
      (hlsc x₀ hx₀).bddBelow_of_isCompact isCompact_Icc
    refine ⟨sInf (F x₀ '' Set.Icc a b), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact (csInf_le hbdd_x₀ ⟨t, ht, rfl⟩).trans (le_csSup (hbdd t ht) ⟨x₀, hx₀, rfl⟩)
  apply EReal.coe_injective
  rw [coe_sSup_image_eq_iSup₂ hS hbdd_inf_above,
    coe_sInf_image_eq_iInf₂ hIcc_ne hbdd_sup_below]
  have hLHS : (⨆ x ∈ S, ((sInf (F x '' Set.Icc a b) : ℝ) : EReal)) =
      ⨆ x ∈ S, ⨅ t ∈ Set.Icc a b, (F x t : EReal) :=
    iSup_congr fun x ↦ iSup_congr fun hx ↦
      coe_sInf_image_eq_iInf₂ hIcc_ne ((hlsc x hx).bddBelow_of_isCompact isCompact_Icc)
  have hRHS : (⨅ t ∈ Set.Icc a b, ((sSup ((fun x ↦ F x t) '' S) : ℝ) : EReal)) =
      ⨅ t ∈ Set.Icc a b, ⨆ x ∈ S, (F x t : EReal) :=
    iInf_congr fun t ↦ iInf_congr fun ht ↦ coe_sSup_image_eq_iSup₂ hS (hbdd t ht)
  rw [hLHS, hRHS]
  exact iSup₂_iInf₂_Icc_eq_iInf₂_iSup₂_of_isConcavelikeOn hab hconc hconv hlsc

/-- Specialization of `sSup_sInf_Icc_eq_sInf_sSup_of_isConcavelikeOn` when `F` has uniformly bounded
oscillation relative to a base point `x₀ ∈ S`. -/
theorem sSup_sInf_Icc_eq_sInf_sSup_of_isConcavelikeOn_of_abs_sub_le {X : Type*} {S : Set X}
    (hS : S.Nonempty) {a b : ℝ} (hab : a ≤ b) {F : X → ℝ → ℝ}
    (hconc : IsConcavelikeOn S (Set.Icc a b) F)
    (hconv : ∀ x ∈ S, ConvexOn ℝ (Set.Icc a b) (F x))
    (hlsc : ∀ x ∈ S, LowerSemicontinuousOn (F x) (Set.Icc a b))
    (hosc : ∃ x₀ ∈ S, ∃ L : ℝ, ∀ x ∈ S, ∀ t ∈ Set.Icc a b, |F x t - F x₀ t| ≤ L) :
    sSup ((fun x ↦ sInf (F x '' Set.Icc a b)) '' S) =
      sInf ((fun t ↦ sSup ((fun x ↦ F x t) '' S)) '' Set.Icc a b) := by
  obtain ⟨x₀, _, L, hL⟩ := hosc
  refine sSup_sInf_Icc_eq_sInf_sSup_of_isConcavelikeOn hS hab hconc hconv hlsc fun t ht ↦ ?_
  refine ⟨F x₀ t + L, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  linarith [(abs_le.1 (hL x hx t ht)).2]

end OneDimMinimax

/-! ### 2. Repaired minimax interchange on Wasserstein ambiguity balls -/

section WassersteinMinimax

/-- A real function `g : ℝ → ℝ` is **coercive** (`IsCoerciveReal g`) if `g t → +∞` along
`Filter.cocompact ℝ`, equivalently along both `Filter.atTop` and `Filter.atBot`. -/
def IsCoerciveReal (g : ℝ → ℝ) : Prop :=
  Tendsto g (Filter.cocompact ℝ) Filter.atTop

/-- Definitional equation for `IsCoerciveReal`. -/
theorem isCoerciveReal_def (g : ℝ → ℝ) :
    IsCoerciveReal g = Tendsto g (Filter.cocompact ℝ) Filter.atTop := rfl

/-- Characterization of `IsCoerciveReal` in terms of `atTop` and `atBot`. -/
@[simp, grind =]
theorem isCoerciveReal_iff {g : ℝ → ℝ} :
    IsCoerciveReal g ↔
      Tendsto g Filter.atTop Filter.atTop ∧ Tendsto g Filter.atBot Filter.atTop := by
  rw [isCoerciveReal_def, cocompact_eq_atBot_atTop, tendsto_sup, and_comm]

/-- A coercive lower semicontinuous function `g : ℝ → ℝ` attains a global minimum on `ℝ`. -/
theorem exists_isMin_of_lowerSemicontinuous_of_isCoerciveReal {g : ℝ → ℝ}
    (hg_lsc : LowerSemicontinuous g) (hg_coer : IsCoerciveReal g) :
    ∃ t₀ : ℝ, ∀ t : ℝ, g t₀ ≤ g t := by
  rw [isCoerciveReal_iff] at hg_coer
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (hg_coer.1 (eventually_ge_atTop (g 0)))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.1 (hg_coer.2 (eventually_ge_atTop (g 0)))
  let R : ℝ := max (abs R₁) (abs R₂)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-R) R := by
    have hRnn : 0 ≤ R := (abs_nonneg R₁).trans (le_max_left _ _)
    exact ⟨by linarith, hRnn⟩
  obtain ⟨t₀, _, ht₀_min⟩ :=
    (hg_lsc.lowerSemicontinuousOn (Set.Icc (-R) R)).exists_isMinOn ⟨0, h0_mem⟩ isCompact_Icc
  refine ⟨t₀, fun t ↦ ?_⟩
  by_cases ht : t ∈ Set.Icc (-R) R
  · exact ht₀_min ht
  · refine (ht₀_min h0_mem).trans ?_
    simp only [Set.mem_Icc, not_and, not_le] at ht
    by_cases hleft : -R ≤ t
    · have hR1_le : R₁ ≤ R := (le_abs_self R₁).trans (le_max_left _ _)
      exact hR₁ t (hR1_le.trans (ht hleft).le)
    · have hlt : t < -R := lt_of_not_ge hleft
      have hnegR2 : -R ≤ R₂ := by linarith [neg_abs_le R₂, le_max_right (abs R₁) (abs R₂)]
      exact hR₂ t (hlt.le.trans hnegR2)

private lemma abs_sub_le_of_isWeakLipschitzAt_prob {Z : Type*} [MeasurableSpace Z]
    {d : Z → Z → ℝ≥0∞} {r : ℝ} {P₀ : ProbabilityMeasure Z} {δ L_F : ℝ} (hδ : 0 ≤ δ)
    (hLF : 0 ≤ L_F) {F : ProbabilityMeasure Z → ℝ → ℝ}
    (hLip : ∀ t : ℝ, IsWeakLipschitzAt
      (fun P Q : ProbabilityMeasure Z ↦ wassersteinDiscrepancy d r P.toMeasure Q.toMeasure)
      {P₀} L_F (fun P ↦ F P t))
    {P : ProbabilityMeasure Z} (hP : P ∈ wassersteinBall d r P₀.toMeasure δ) (t : ℝ) :
    |F P t - F P₀ t| ≤ L_F * δ := by
  have hb := (hLip t).bound (Set.mem_singleton P₀) P
  have hle : ENNReal.ofReal |F P t - F P₀ t| ≤ ENNReal.ofReal (L_F * δ) := by
    refine hb.trans ?_
    rw [ENNReal.ofReal_mul hLF]
    exact mul_le_mul_right hP _
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hLF hδ)).1 hle

private lemma exists_compact_reduction_of_wassersteinBall {Z : Type*} [MeasurableSpace Z]
    {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ} (hr : 1 ≤ r)
    {P₀ : ProbabilityMeasure Z} {δ L_F : ℝ} (hδ : 0 < δ) (hLF : 0 < L_F)
    {F : ProbabilityMeasure Z → ℝ → ℝ}
    (hP : ∀ P ∈ wassersteinBall d r P₀.toMeasure δ,
      ConvexOn ℝ Set.univ (F P) ∧ IsCoerciveReal (F P) ∧ LowerSemicontinuous (F P))
    (hLip : ∀ t : ℝ, IsWeakLipschitzAt
      (fun P Q : ProbabilityMeasure Z ↦ wassersteinDiscrepancy d r P.toMeasure Q.toMeasure)
      {P₀} L_F (fun P ↦ F P t)) :
    ∃ t₀ Δ : ℝ, 0 < Δ ∧ ∀ P ∈ wassersteinBall d r P₀.toMeasure δ,
      (∀ t : ℝ, F P t₀ ≤ F P t ∨ t ∈ Set.Icc (t₀ - Δ) (t₀ + Δ)) ∧
      (∃ t_min ∈ Set.Icc (t₀ - Δ) (t₀ + Δ), ∀ t : ℝ, F P t_min ≤ F P t) := by
  have hP₀_mem : P₀ ∈ wassersteinBall d r P₀.toMeasure δ := self_mem_wassersteinBall hd hr P₀ δ
  obtain ⟨_, hP₀_coer, hP₀_lsc⟩ := hP P₀ hP₀_mem
  obtain ⟨t₀, _⟩ := exists_isMin_of_lowerSemicontinuous_of_isCoerciveReal hP₀_lsc hP₀_coer
  rw [isCoerciveReal_iff] at hP₀_coer
  let target : ℝ := F P₀ t₀ + 3 * L_F * δ
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.1 (hP₀_coer.1 (eventually_ge_atTop target))
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.1 (hP₀_coer.2 (eventually_ge_atTop target))
  let Δ : ℝ := max (abs (R₁ - t₀)) (abs (R₂ - t₀)) + 1
  have hΔ : 0 < Δ := by positivity
  refine ⟨t₀, Δ, hΔ, fun P hP_mem ↦ ?_⟩
  have h_out : ∀ t ∉ Set.Icc (t₀ - Δ) (t₀ + Δ), F P t₀ ≤ F P t := fun t ht_not ↦ by
    have h1 := abs_sub_le_of_isWeakLipschitzAt_prob hδ.le hLF.le hLip hP_mem t
    have h2 := abs_sub_le_of_isWeakLipschitzAt_prob hδ.le hLF.le hLip hP_mem t₀
    have hFP₀_t : target ≤ F P₀ t := by
      simp only [Set.mem_Icc, not_and, not_le] at ht_not
      by_cases hleft : t₀ - Δ ≤ t
      · have hgt : t₀ + Δ < t := ht_not hleft
        have hR1_le : R₁ ≤ t₀ + Δ := by
          dsimp [Δ]; linarith [le_abs_self (R₁ - t₀), le_max_left (abs (R₁ - t₀)) (abs (R₂ - t₀))]
        exact hR₁ t (hR1_le.trans hgt.le)
      · have hlt : t < t₀ - Δ := lt_of_not_ge hleft
        have hR2_le : t₀ - Δ ≤ R₂ := by
          dsimp [Δ]
          linarith [neg_abs_le (R₂ - t₀), le_max_right (abs (R₁ - t₀)) (abs (R₂ - t₀))]
        exact hR₂ t (hlt.le.trans hR2_le)
    have hlow : F P₀ t - L_F * δ ≤ F P t := by linarith [(abs_le.1 h1).1]
    have hhigh : F P t₀ ≤ F P₀ t₀ + L_F * δ := by linarith [(abs_le.1 h2).2]
    dsimp [target] at hFP₀_t
    linarith [mul_pos hLF hδ]
  have hIcc_ne : (Set.Icc (t₀ - Δ) (t₀ + Δ)).Nonempty := ⟨t₀, by linarith, by linarith⟩
  obtain ⟨_, _, hP_lsc⟩ := hP P hP_mem
  obtain ⟨t_min, ht_min_mem, ht_min_le⟩ :=
    (hP_lsc.lowerSemicontinuousOn (Set.Icc (t₀ - Δ) (t₀ + Δ))).exists_isMinOn hIcc_ne isCompact_Icc
  have h_global : ∀ t : ℝ, F P t_min ≤ F P t := fun t ↦ by
    by_cases ht : t ∈ Set.Icc (t₀ - Δ) (t₀ + Δ)
    · exact ht_min_le ht
    · exact (ht_min_le ⟨by linarith, by linarith⟩).trans (h_out t ht)
  refine ⟨fun t ↦ ?_, t_min, ht_min_mem, h_global⟩
  by_cases ht : t ∈ Set.Icc (t₀ - Δ) (t₀ + Δ)
  · exact Or.inr ht
  · exact Or.inl (h_out t ht)

/-- Every `P ∈ wassersteinBall d r P₀.toMeasure δ` has `BddBelow (Set.range (F P))` under
coercivity and lower semicontinuity. -/
theorem bddBelow_range_of_mem_wassersteinBall {Z : Type*} [MeasurableSpace Z]
    {d : Z → Z → ℝ≥0∞} {r : ℝ} {P₀ : ProbabilityMeasure Z} {δ : ℝ}
    {F : ProbabilityMeasure Z → ℝ → ℝ}
    (hP : ∀ P ∈ wassersteinBall d r P₀.toMeasure δ,
      ConvexOn ℝ Set.univ (F P) ∧ IsCoerciveReal (F P) ∧ LowerSemicontinuous (F P))
    {P : ProbabilityMeasure Z} (hP_mem : P ∈ wassersteinBall d r P₀.toMeasure δ) :
    BddBelow (Set.range (F P)) := by
  obtain ⟨_, hcoer, hlsc⟩ := hP P hP_mem
  obtain ⟨t_min, ht_min⟩ := exists_isMin_of_lowerSemicontinuous_of_isCoerciveReal hlsc hcoer
  refine ⟨F P t_min, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact ht_min t

/-- For every `t : ℝ`, `(fun P ↦ F P t) '' wassersteinBall d r P₀.toMeasure δ` is bounded above
under weak Lipschitz continuity at `{P₀}`. -/
theorem bddAbove_image_wassersteinBall {Z : Type*} [MeasurableSpace Z]
    {d : Z → Z → ℝ≥0∞} {r : ℝ} {P₀ : ProbabilityMeasure Z} {δ : ℝ} (hδ : 0 ≤ δ)
    {L_F : ℝ} (hLF : 0 ≤ L_F) {F : ProbabilityMeasure Z → ℝ → ℝ}
    (hLip : ∀ t : ℝ, IsWeakLipschitzAt
      (fun P Q : ProbabilityMeasure Z ↦ wassersteinDiscrepancy d r P.toMeasure Q.toMeasure)
      {P₀} L_F (fun P ↦ F P t)) (t : ℝ) :
    BddAbove ((fun P ↦ F P t) '' wassersteinBall d r P₀.toMeasure δ) := by
  refine ⟨F P₀ t + L_F * δ, ?_⟩
  rintro _ ⟨P, hP_mem, rfl⟩
  have h1 := abs_sub_le_of_isWeakLipschitzAt_prob hδ hLF hLip hP_mem t
  linarith [(abs_le.1 h1).2]

/-- The set of infima `(fun P ↦ sInf (Set.range (F P))) '' wassersteinBall d r P₀.toMeasure δ` is
bounded above under coercivity, lower semicontinuity, and weak Lipschitz continuity at `{P₀}`. -/
theorem bddAbove_sInf_range_wassersteinBall {Z : Type*} [MeasurableSpace Z]
    {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ} (hr : 1 ≤ r)
    {P₀ : ProbabilityMeasure Z} {δ : ℝ} (hδ : 0 < δ) {L_F : ℝ} (hLF : 0 < L_F)
    {F : ProbabilityMeasure Z → ℝ → ℝ}
    (hP : ∀ P ∈ wassersteinBall d r P₀.toMeasure δ,
      ConvexOn ℝ Set.univ (F P) ∧ IsCoerciveReal (F P) ∧ LowerSemicontinuous (F P))
    (hLip : ∀ t : ℝ, IsWeakLipschitzAt
      (fun P Q : ProbabilityMeasure Z ↦ wassersteinDiscrepancy d r P.toMeasure Q.toMeasure)
      {P₀} L_F (fun P ↦ F P t)) :
    BddAbove
      ((fun P ↦ sInf (Set.range (F P))) '' wassersteinBall d r P₀.toMeasure δ) := by
  obtain ⟨t₀, _, _, _⟩ := exists_compact_reduction_of_wassersteinBall hd hr hδ hLF hP hLip
  refine ⟨F P₀ t₀ + L_F * δ, ?_⟩
  rintro _ ⟨P, hP_mem, rfl⟩
  have hbdd := bddBelow_range_of_mem_wassersteinBall hP hP_mem
  have h1 := abs_sub_le_of_isWeakLipschitzAt_prob hδ.le hLF.le hLip hP_mem t₀
  exact (csInf_le hbdd ⟨t₀, rfl⟩).trans (by linarith [(abs_le.1 h1).2])

/-- The range of `t ↦ sSup ((fun P ↦ F P t) '' wassersteinBall d r P₀.toMeasure δ)` is bounded
below under coercivity, lower semicontinuity, and weak Lipschitz continuity at `{P₀}`. -/
theorem bddBelow_range_sSup_wassersteinBall {Z : Type*} [MeasurableSpace Z]
    {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ} (hr : 1 ≤ r)
    {P₀ : ProbabilityMeasure Z} {δ : ℝ} (hδ : 0 ≤ δ) {L_F : ℝ} (hLF : 0 ≤ L_F)
    {F : ProbabilityMeasure Z → ℝ → ℝ}
    (hP : ∀ P ∈ wassersteinBall d r P₀.toMeasure δ,
      ConvexOn ℝ Set.univ (F P) ∧ IsCoerciveReal (F P) ∧ LowerSemicontinuous (F P))
    (hLip : ∀ t : ℝ, IsWeakLipschitzAt
      (fun P Q : ProbabilityMeasure Z ↦ wassersteinDiscrepancy d r P.toMeasure Q.toMeasure)
      {P₀} L_F (fun P ↦ F P t)) :
    BddBelow
      (Set.range fun t : ℝ ↦ sSup ((fun P ↦ F P t) '' wassersteinBall d r P₀.toMeasure δ)) := by
  have hP₀_mem : P₀ ∈ wassersteinBall d r P₀.toMeasure δ := self_mem_wassersteinBall hd hr P₀ δ
  obtain ⟨_, hcoer, hlsc⟩ := hP P₀ hP₀_mem
  obtain ⟨t₀, ht₀⟩ := exists_isMin_of_lowerSemicontinuous_of_isCoerciveReal hlsc hcoer
  refine ⟨F P₀ t₀, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hbdd := bddAbove_image_wassersteinBall hδ hLF hLip t
  exact (ht₀ t).trans (le_csSup hbdd ⟨P₀, hP₀_mem, rfl⟩)

/-- **Repaired `sup`-`inf` exchange on a Wasserstein ambiguity ball (`ℝ` form)**:
assuming `F` is concavelike on `wassersteinBall d r P₀.toMeasure δ × Set.univ`, convex, coercive,
and lower semicontinuous in `t` on the ball, and uniformly weak Lipschitz at `{P₀}`,
`sup_{P ∈ B} inf_t F P t = inf_t sup_{P ∈ B} F P t`. -/
theorem sSup_iInf_eq_iInf_sSup_wassersteinBall {Z : Type*} [MeasurableSpace Z]
    {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ} (hr : 1 ≤ r)
    {P₀ : ProbabilityMeasure Z} {δ : ℝ} (hδ : 0 < δ) {L_F : ℝ} (hLF : 0 < L_F)
    {F : ProbabilityMeasure Z → ℝ → ℝ}
    (hconc : IsConcavelikeOn (wassersteinBall d r P₀.toMeasure δ) Set.univ F)
    (hP : ∀ P ∈ wassersteinBall d r P₀.toMeasure δ,
      ConvexOn ℝ Set.univ (F P) ∧ IsCoerciveReal (F P) ∧ LowerSemicontinuous (F P))
    (hLip : ∀ t : ℝ, IsWeakLipschitzAt
      (fun P Q : ProbabilityMeasure Z ↦ wassersteinDiscrepancy d r P.toMeasure Q.toMeasure)
      {P₀} L_F (fun P ↦ F P t)) :
    sSup ((fun P ↦ sInf (Set.range (F P))) '' wassersteinBall d r P₀.toMeasure δ) =
      sInf (Set.range fun t : ℝ ↦
        sSup ((fun P ↦ F P t) '' wassersteinBall d r P₀.toMeasure δ)) := by
  let B := wassersteinBall d r P₀.toMeasure δ
  have hB_ne : B.Nonempty := nonempty_wassersteinBall hd hr P₀ δ
  have h_le : sSup ((fun P ↦ sInf (Set.range (F P))) '' B) ≤
      sInf (Set.range fun t : ℝ ↦ sSup ((fun P ↦ F P t) '' B)) := by
    refine csSup_le (Set.Nonempty.image _ hB_ne) ?_
    rintro _ ⟨P, hP_mem, rfl⟩
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    exact (csInf_le (bddBelow_range_of_mem_wassersteinBall hP hP_mem) ⟨t, rfl⟩).trans
      (le_csSup (bddAbove_image_wassersteinBall hδ.le hLF.le hLip t) ⟨P, hP_mem, rfl⟩)
  obtain ⟨t₀, Δ, hΔ, hred⟩ :=
    exists_compact_reduction_of_wassersteinBall hd hr hδ hLF hP hLip
  have hab : t₀ - Δ ≤ t₀ + Δ := by linarith
  have hsSup_Icc :
      sSup ((fun P ↦ sInf (F P '' Set.Icc (t₀ - Δ) (t₀ + Δ))) '' B) =
        sInf ((fun t ↦ sSup ((fun P ↦ F P t) '' B)) '' Set.Icc (t₀ - Δ) (t₀ + Δ)) :=
    sSup_sInf_Icc_eq_sInf_sSup_of_isConcavelikeOn hB_ne hab
      (hconc.mono_target (Set.subset_univ _))
      (fun P hP_mem ↦ (hP P hP_mem).1.subset (Set.subset_univ _) (convex_Icc _ _))
      (fun P hP_mem ↦ (hP P hP_mem).2.2.lowerSemicontinuousOn _)
      (fun t _ ↦ bddAbove_image_wassersteinBall hδ.le hLF.le hLip t)
  have h_inf_eq : ∀ P ∈ B,
      sInf (Set.range (F P)) = sInf (F P '' Set.Icc (t₀ - Δ) (t₀ + Δ)) := fun P hP_mem ↦ by
    obtain ⟨_, t_min, ht_min_mem, ht_min_le⟩ := hred P hP_mem
    have h1 : IsLeast (Set.range (F P)) (F P t_min) :=
      ⟨⟨t_min, rfl⟩, by rintro _ ⟨t, rfl⟩; exact ht_min_le t⟩
    have h2 : IsLeast (F P '' Set.Icc (t₀ - Δ) (t₀ + Δ)) (F P t_min) :=
      ⟨⟨t_min, ht_min_mem, rfl⟩, by rintro _ ⟨t, _, rfl⟩; exact ht_min_le t⟩
    exact h1.csInf_eq.trans h2.csInf_eq.symm
  have hLHS_eq :
      sSup ((fun P ↦ sInf (Set.range (F P))) '' B) =
        sSup ((fun P ↦ sInf (F P '' Set.Icc (t₀ - Δ) (t₀ + Δ))) '' B) := by
    congr 1
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨P, hP_mem, rfl⟩; exact ⟨P, hP_mem, (h_inf_eq P hP_mem).symm⟩
    · rintro ⟨P, hP_mem, rfl⟩; exact ⟨P, hP_mem, h_inf_eq P hP_mem⟩
  have h_ge :
      sInf (Set.range fun t : ℝ ↦ sSup ((fun P ↦ F P t) '' B)) ≤
        sSup ((fun P ↦ sInf (Set.range (F P))) '' B) := by
    rw [hLHS_eq, hsSup_Icc]
    have hIcc_ne : (Set.Icc (t₀ - Δ) (t₀ + Δ)).Nonempty := ⟨t₀, by linarith, by linarith⟩
    exact csInf_le_csInf (bddBelow_range_sSup_wassersteinBall hd hr hδ.le hLF.le hP hLip)
      (Set.Nonempty.image _ hIcc_ne) (Set.image_subset_range _ _)
  exact le_antisymm h_le h_ge

/-- **Repaired `sup`-`inf` exchange on a Wasserstein ambiguity ball (`EReal` form)**. -/
theorem iSup₂_iInf_eq_iInf_iSup₂_wassersteinBall {Z : Type*} [MeasurableSpace Z]
    {d : Z → Z → ℝ≥0∞} (hd : IsCostFunction d) {r : ℝ} (hr : 1 ≤ r)
    {P₀ : ProbabilityMeasure Z} {δ : ℝ} (hδ : 0 < δ) {L_F : ℝ} (hLF : 0 < L_F)
    {F : ProbabilityMeasure Z → ℝ → ℝ}
    (hconc : IsConcavelikeOn (wassersteinBall d r P₀.toMeasure δ) Set.univ F)
    (hP : ∀ P ∈ wassersteinBall d r P₀.toMeasure δ,
      ConvexOn ℝ Set.univ (F P) ∧ IsCoerciveReal (F P) ∧ LowerSemicontinuous (F P))
    (hLip : ∀ t : ℝ, IsWeakLipschitzAt
      (fun P Q : ProbabilityMeasure Z ↦ wassersteinDiscrepancy d r P.toMeasure Q.toMeasure)
      {P₀} L_F (fun P ↦ F P t)) :
    (⨆ P ∈ wassersteinBall d r P₀.toMeasure δ, ⨅ t : ℝ, (F P t : EReal)) =
      ⨅ t : ℝ, ⨆ P ∈ wassersteinBall d r P₀.toMeasure δ, (F P t : EReal) := by
  let B := wassersteinBall d r P₀.toMeasure δ
  have hB_ne : B.Nonempty := nonempty_wassersteinBall hd hr P₀ δ
  have h_eq := sSup_iInf_eq_iInf_sSup_wassersteinBall hd hr hδ hLF hconc hP hLip
  have h_eq_ereal := congrArg (fun x : ℝ ↦ (x : EReal)) h_eq
  rw [coe_sSup_image_eq_iSup₂ hB_ne
        (bddAbove_sInf_range_wassersteinBall hd hr hδ hLF hP hLip),
      coe_sInf_range_eq_iInf
        (bddBelow_range_sSup_wassersteinBall hd hr hδ.le hLF.le hP hLip)] at h_eq_ereal
  have hLHS : (⨆ P ∈ B, ((sInf (Set.range (F P)) : ℝ) : EReal)) =
      ⨆ P ∈ B, ⨅ t : ℝ, (F P t : EReal) :=
    iSup_congr fun P ↦ iSup_congr fun hP_mem ↦
      coe_sInf_range_eq_iInf (bddBelow_range_of_mem_wassersteinBall hP hP_mem)
  have hRHS : (⨅ t : ℝ, ((sSup ((fun P ↦ F P t) '' B) : ℝ) : EReal)) =
      ⨅ t : ℝ, ⨆ P ∈ B, (F P t : EReal) :=
    iInf_congr fun t ↦
      coe_sSup_image_eq_iSup₂ hB_ne (bddAbove_image_wassersteinBall hδ.le hLF.le hLip t)
  rwa [hLHS, hRHS] at h_eq_ereal

end WassersteinMinimax

/-! ### 3. Four-point metric-space counterexample to unrepaired global-concavelike exchange -/

section CounterexampleUnrepairedExchange

/-- Real-valued distance matrix on `Fin 4` separating atom `3` by `100`, `0` from `{1, 2}` by
`1`, and `1` from `2` by `2`. -/
def fin4DistReal (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if i = 3 ∨ j = 3 then 100
  else if i = 0 ∨ j = 0 then 1
  else 2

/-- Extended-real metric cost on `Fin 4` used in the counterexample to global concavelikeness. -/
def fin4CounterexampleCost (i j : Fin 4) : ℝ≥0∞ :=
  ENNReal.ofReal (fin4DistReal i j)

/-- Definitional equation for `fin4CounterexampleCost`. -/
theorem fin4CounterexampleCost_def (i j : Fin 4) :
    fin4CounterexampleCost i j = ENNReal.ofReal (fin4DistReal i j) := rfl

/-- Genuine `MetricSpace (Fin 4)` structure inducing `fin4CounterexampleCost` as its `edist`. -/
@[instance_reducible]
def fin4CounterexampleMetric : MetricSpace (Fin 4) :=
  MetricSpace.ofDistTopology fin4DistReal
    (by intro i; fin_cases i <;> simp [fin4DistReal])
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [fin4DistReal])
    (by intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [fin4DistReal] <;>
          norm_num)
    (by
      intro s
      refine ⟨fun _ x hx ↦ ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩, fun _ ↦ isOpen_discrete s⟩
      have hyx : y = x := by
        fin_cases x <;> fin_cases y <;> simp [fin4DistReal] at hy ⊢ <;> norm_num at hy
      exact hyx ▸ hx)
    (by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [fin4DistReal] at h ⊢)

/-- `fin4CounterexampleCost` coincides with the `edist` of `fin4CounterexampleMetric`. -/
theorem fin4CounterexampleCost_eq_edist (i j : Fin 4) :
    fin4CounterexampleCost i j = @edist (Fin 4) fin4CounterexampleMetric.toEDist i j := by
  rw [fin4CounterexampleCost_def, @edist_dist (Fin 4) fin4CounterexampleMetric.toPseudoMetricSpace]
  rfl

/-- `fin4CounterexampleCost` is a valid cost function on `Fin 4`. -/
theorem isCostFunction_fin4CounterexampleCost : IsCostFunction fin4CounterexampleCost :=
  ⟨measurable_of_countable _, fun i ↦ by fin_cases i <;> simp [fin4CounterexampleCost_def,
    fin4DistReal]⟩

/-- Empirical center `P_N = δ_0` on `Fin 4`. -/
def fin4CounterexampleCenter : Measure (Fin 4) :=
  MeasureTheory.finiteProbMeasure (fun _ : Fin 1 ↦ (0 : Fin 4)) (fun _ ↦ 1)

/-- `fin4CounterexampleCenter` equals `Measure.dirac 0`. -/
@[simp, grind =]
theorem fin4CounterexampleCenter_eq_dirac :
    fin4CounterexampleCenter = Measure.dirac (0 : Fin 4) := by
  simp [fin4CounterexampleCenter, MeasureTheory.finiteProbMeasure_def]

/-- Objective function on `ProbabilityMeasure (Fin 4) × ℝ` exhibiting a minimax gap when
concavelikeness holds only via the distant atom `δ_3` outside the Wasserstein ball. -/
def fin4CounterexampleObj (P : ProbabilityMeasure (Fin 4)) (t : ℝ) : ℝ :=
  let p₁ : ℝ := P.toMeasure.real {(1 : Fin 4)}
  let p₂ : ℝ := P.toMeasure.real {(2 : Fin 4)}
  let p₃ : ℝ := P.toMeasure.real {(3 : Fin 4)}
  (1 - p₁ ^ 2 - p₂ ^ 2) * |t| + p₁ ^ 2 * |t - 1| + p₂ ^ 2 * |t + 1| + 5 * p₃

/-- Definitional equation for `fin4CounterexampleObj`. -/
theorem fin4CounterexampleObj_def (P : ProbabilityMeasure (Fin 4)) (t : ℝ) :
    fin4CounterexampleObj P t =
      (1 - P.toMeasure.real {(1 : Fin 4)} ^ 2 - P.toMeasure.real {(2 : Fin 4)} ^ 2) * |t| +
        P.toMeasure.real {(1 : Fin 4)} ^ 2 * |t - 1| +
        P.toMeasure.real {(2 : Fin 4)} ^ 2 * |t + 1| +
        5 * P.toMeasure.real {(3 : Fin 4)} := rfl

private lemma fin4_prob_sum (P : ProbabilityMeasure (Fin 4)) :
    P.toMeasure.real {(0 : Fin 4)} + P.toMeasure.real {(1 : Fin 4)} +
      P.toMeasure.real {(2 : Fin 4)} + P.toMeasure.real {(3 : Fin 4)} = 1 := by
  have huniv : (Set.univ : Set (Fin 4)) = ⋃ k : Fin 4, ({k} : Set (Fin 4)) := by ext k; simp
  have hdisj : Pairwise fun i j : Fin 4 ↦ Disjoint ({i} : Set (Fin 4)) {j} := fun _ _ hij ↦
    Set.disjoint_singleton.2 hij
  have hsum : P.toMeasure.real Set.univ = ∑ k : Fin 4, P.toMeasure.real {k} := by
    rw [huniv]; exact measureReal_iUnion_fintype hdisj fun k ↦ measurableSet_singleton k
  rw [probReal_univ, Fin.sum_univ_four] at hsum
  linarith

private lemma fin4_wasserstein_dirac_zero (P : ProbabilityMeasure (Fin 4)) :
    wassersteinDiscrepancy fin4CounterexampleCost 1 P.toMeasure (Measure.dirac (0 : Fin 4)) =
      ENNReal.ofReal (P.toMeasure.real {(1 : Fin 4)} + P.toMeasure.real {(2 : Fin 4)} +
        100 * P.toMeasure.real {(3 : Fin 4)}) := by
  rw [wassersteinDiscrepancy_dirac_right P.toMeasure (0 : Fin 4) 1
    isCostFunction_fin4CounterexampleCost.measurable]
  simp only [ENNReal.rpow_one, div_self one_ne_zero]
  have hsum : ∫⁻ z : Fin 4, fin4CounterexampleCost z 0 ∂P.toMeasure =
      ∑ k : Fin 4, fin4CounterexampleCost k 0 * P.toMeasure {k} := by rw [lintegral_fintype]
  rw [hsum, Fin.sum_univ_four]
  have hp0 : fin4CounterexampleCost 0 0 = 0 := by simp [fin4CounterexampleCost_def, fin4DistReal]
  have hp1 : fin4CounterexampleCost 1 0 = ENNReal.ofReal 1 := by
    simp [fin4CounterexampleCost_def, fin4DistReal]
  have hp2 : fin4CounterexampleCost 2 0 = ENNReal.ofReal 1 := by
    simp [fin4CounterexampleCost_def, fin4DistReal]
  have hp3 : fin4CounterexampleCost 3 0 = ENNReal.ofReal 100 := by
    simp [fin4CounterexampleCost_def, fin4DistReal]
  rw [hp0, hp1, hp2, hp3, zero_mul, zero_add]
  have htoReal : ∀ k : Fin 4, P.toMeasure {k} = ENNReal.ofReal (P.toMeasure.real {k}) := fun k ↦ by
    rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top P.toMeasure {k})]
  rw [htoReal 1, htoReal 2, htoReal 3]
  have h1 : 0 ≤ P.toMeasure.real {(1 : Fin 4)} := measureReal_nonneg
  have h2 : 0 ≤ P.toMeasure.real {(2 : Fin 4)} := measureReal_nonneg
  have h3 : 0 ≤ P.toMeasure.real {(3 : Fin 4)} := measureReal_nonneg
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), one_mul, one_mul,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]

private lemma fin4Obj_le_dirac3 (P : ProbabilityMeasure (Fin 4)) (t : ℝ) :
    fin4CounterexampleObj P t ≤ |t| + 5 := by
  rw [fin4CounterexampleObj_def]
  set p₀ := P.toMeasure.real {(0 : Fin 4)}
  set p₁ := P.toMeasure.real {(1 : Fin 4)}
  set p₂ := P.toMeasure.real {(2 : Fin 4)}
  set p₃ := P.toMeasure.real {(3 : Fin 4)}
  have hp0 : 0 ≤ p₀ := measureReal_nonneg
  have hp1 : 0 ≤ p₁ := measureReal_nonneg
  have hp2 : 0 ≤ p₂ := measureReal_nonneg
  have hp3 : 0 ≤ p₃ := measureReal_nonneg
  have hsum : p₀ + p₁ + p₂ + p₃ = 1 := fin4_prob_sum P
  have htri1 : |t - 1| ≤ |t| + 1 := by simpa [sub_eq_add_neg] using abs_add_le t (-1)
  have htri2 : |t + 1| ≤ |t| + 1 := by simpa using abs_add_le t 1
  have hpoly : p₁ ^ 2 + p₂ ^ 2 + 5 * p₃ ≤ 5 :=
    by nlinarith [sq_nonneg (p₁ + p₂), mul_nonneg (by linarith : 0 ≤ 1 - p₃) (by linarith :
      0 ≤ 4 + p₃)]
  nlinarith [sq_nonneg p₁, sq_nonneg p₂]

private lemma fin4Obj_sInf_le (P : ProbabilityMeasure (Fin 4))
    (hP_mem : P ∈ wassersteinBall fin4CounterexampleCost 1 fin4CounterexampleCenter 1) :
    sInf (Set.range (fin4CounterexampleObj P)) ≤ 4 / 5 := by
  have hW :
      wassersteinDiscrepancy fin4CounterexampleCost 1 P.toMeasure (Measure.dirac (0 : Fin 4)) ≤
        ENNReal.ofReal 1 := by
    rw [← fin4CounterexampleCenter_eq_dirac]; exact hP_mem
  rw [fin4_wasserstein_dirac_zero P] at hW
  have hW_real := (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 hW
  set p₀ := P.toMeasure.real {(0 : Fin 4)}
  set p₁ := P.toMeasure.real {(1 : Fin 4)}
  set p₂ := P.toMeasure.real {(2 : Fin 4)}
  set p₃ := P.toMeasure.real {(3 : Fin 4)}
  have hp0 : 0 ≤ p₀ := measureReal_nonneg
  have hp1 : 0 ≤ p₁ := measureReal_nonneg
  have hp2 : 0 ≤ p₂ := measureReal_nonneg
  have hp3 : 0 ≤ p₃ := measureReal_nonneg
  have hsum : p₀ + p₁ + p₂ + p₃ = 1 := fin4_prob_sum P
  have hbdd_F : BddBelow (Set.range (fin4CounterexampleObj P)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, rfl⟩
    rw [fin4CounterexampleObj_def]
    have hc0 : 0 ≤ 1 - p₁ ^ 2 - p₂ ^ 2 := by nlinarith [sq_nonneg (p₁ + p₂)]
    positivity
  have hF0 : fin4CounterexampleObj P 0 = p₁ ^ 2 + p₂ ^ 2 + 5 * p₃ := by
    simp [fin4CounterexampleObj_def, p₁, p₂, p₃]
  have hF1 : fin4CounterexampleObj P 1 = 1 - p₁ ^ 2 + p₂ ^ 2 + 5 * p₃ := by
    simp only [fin4CounterexampleObj_def, p₁, p₂, p₃, abs_one, sub_self, abs_zero, mul_zero,
      add_zero]
    norm_num; ring
  have hFm1 : fin4CounterexampleObj P (-1) = 1 + p₁ ^ 2 - p₂ ^ 2 + 5 * p₃ := by
    simp only [fin4CounterexampleObj_def, p₁, p₂, p₃]
    norm_num; ring
  by_cases hp1_big : 4 / 5 ≤ p₁
  · exact (csInf_le hbdd_F ⟨1, rfl⟩).trans (by rw [hF1]; nlinarith)
  · by_cases hp2_big : 4 / 5 ≤ p₂
    · exact (csInf_le hbdd_F ⟨-1, rfl⟩).trans (by rw [hFm1]; nlinarith)
    · refine (csInf_le hbdd_F ⟨0, rfl⟩).trans ?_
      rw [hF0]
      by_cases hp1_half : p₁ ≤ 1 / 2
      · by_cases hp2_half : p₂ ≤ 1 / 2
        · nlinarith
        · have : p₁ ≤ 1 - p₂ := by linarith
          nlinarith [mul_nonneg (by linarith : 0 ≤ 4 / 5 - p₂) (by linarith : 0 ≤ p₂ - 1 / 5)]
      · have : p₂ ≤ 1 - p₁ := by linarith
        nlinarith [mul_nonneg (by linarith : 0 ≤ 4 / 5 - p₁) (by linarith : 0 ≤ p₁ - 1 / 5)]

private lemma le_sSup_fin4Obj (t : ℝ) :
    1 ≤ sSup ((fun P ↦ fin4CounterexampleObj P t) ''
      wassersteinBall fin4CounterexampleCost 1 fin4CounterexampleCenter 1) := by
  let P₁ : ProbabilityMeasure (Fin 4) := ⟨Measure.dirac (1 : Fin 4), inferInstance⟩
  let P₂ : ProbabilityMeasure (Fin 4) := ⟨Measure.dirac (2 : Fin 4), inferInstance⟩
  have hP₁_eq : P₁.toMeasure = Measure.dirac (1 : Fin 4) := rfl
  have hP₂_eq : P₂.toMeasure = Measure.dirac (2 : Fin 4) := rfl
  have hP₁_mem : P₁ ∈ wassersteinBall fin4CounterexampleCost 1 fin4CounterexampleCenter 1 := by
    rw [mem_wassersteinBall_iff, fin4CounterexampleCenter_eq_dirac, hP₁_eq,
      wassersteinDiscrepancy_dirac_dirac 1 0 le_rfl
        isCostFunction_fin4CounterexampleCost.measurable]
    simp [fin4CounterexampleCost_def, fin4DistReal]
  have hP₂_mem : P₂ ∈ wassersteinBall fin4CounterexampleCost 1 fin4CounterexampleCenter 1 := by
    rw [mem_wassersteinBall_iff, fin4CounterexampleCenter_eq_dirac, hP₂_eq,
      wassersteinDiscrepancy_dirac_dirac 2 0 le_rfl
        isCostFunction_fin4CounterexampleCost.measurable]
    simp [fin4CounterexampleCost_def, fin4DistReal]
  have hbdd_t : BddAbove ((fun P ↦ fin4CounterexampleObj P t) ''
      wassersteinBall fin4CounterexampleCost 1 fin4CounterexampleCenter 1) := by
    refine ⟨|t| + 5, ?_⟩
    rintro _ ⟨P, _, rfl⟩
    exact fin4Obj_le_dirac3 P t
  rcases le_total 0 t with ht | ht
  · refine le_trans ?_ (le_csSup hbdd_t ⟨P₂, hP₂_mem, rfl⟩)
    dsimp only
    have hval : fin4CounterexampleObj P₂ t = |t + 1| := by
      rw [fin4CounterexampleObj_def, hP₂_eq]; simp
    rw [hval, abs_of_nonneg (by linarith)]; linarith
  · refine le_trans ?_ (le_csSup hbdd_t ⟨P₁, hP₁_mem, rfl⟩)
    dsimp only
    have hval : fin4CounterexampleObj P₁ t = |t - 1| := by
      rw [fin4CounterexampleObj_def, hP₁_eq]; simp
    rw [hval, abs_of_nonpos (by linarith)]; linarith

/-- **Four-point metric-space counterexample to unrepaired global-concavelike exchange**:
there exists a finite metric space `Fin 4` with cost function `d` (from a `MetricSpace (Fin 4)`),
an empirical distribution `P_N`, and an objective `F : ProbabilityMeasure (Fin 4) → ℝ → ℝ`
satisfying global concavelikeness on `Set.univ × Set.univ`, convexity/coercivity/lower
semicontinuity in `t` for every `P`, and `(1, W_{d,1})`-weak Lipschitzness at `{P_N}`, while
the `sup`-`inf` over `wassersteinBall d 1 P_N 1` is at most `4 / 5` and the `inf`-`sup` is at
least `1`. -/
theorem exists_counterexample_unrepaired_exchange :
    ∃ (d : Fin 4 → Fin 4 → ℝ≥0∞) (m : MetricSpace (Fin 4))
      (P_N : ProbabilityMeasure (Fin 4)) (F : ProbabilityMeasure (Fin 4) → ℝ → ℝ),
      (∀ i j, d i j = @edist (Fin 4) m.toEDist i j) ∧
      IsCostFunction d ∧
      IsConcavelikeOn Set.univ Set.univ F ∧
      (∀ P : ProbabilityMeasure (Fin 4),
        ConvexOn ℝ Set.univ (F P) ∧ IsCoerciveReal (F P) ∧ LowerSemicontinuous (F P)) ∧
      (∀ t : ℝ, IsWeakLipschitzAt
        (fun P Q : ProbabilityMeasure (Fin 4) ↦ wassersteinDiscrepancy d 1 P.toMeasure Q.toMeasure)
        {P_N} 1 (fun P ↦ F P t)) ∧
      sSup ((fun P ↦ sInf (Set.range (F P))) '' wassersteinBall d 1 P_N.toMeasure 1) ≤ 4 / 5 ∧
      1 ≤ sInf (Set.range fun t : ℝ ↦
        sSup ((fun P ↦ F P t) '' wassersteinBall d 1 P_N.toMeasure 1)) ∧
      sSup ((fun P ↦ sInf (Set.range (F P))) '' wassersteinBall d 1 P_N.toMeasure 1) <
        sInf (Set.range fun t : ℝ ↦
          sSup ((fun P ↦ F P t) '' wassersteinBall d 1 P_N.toMeasure 1)) := by
  let P_N : ProbabilityMeasure (Fin 4) := ⟨fin4CounterexampleCenter, by
    rw [fin4CounterexampleCenter_eq_dirac]; infer_instance⟩
  have hPN_mem : P_N ∈ wassersteinBall fin4CounterexampleCost 1 P_N.toMeasure 1 :=
    self_mem_wassersteinBall isCostFunction_fin4CounterexampleCost le_rfl P_N 1
  have hLHS : sSup ((fun P ↦ sInf (Set.range (fin4CounterexampleObj P))) ''
      wassersteinBall fin4CounterexampleCost 1 P_N.toMeasure 1) ≤ 4 / 5 := by
    refine csSup_le ⟨sInf (Set.range (fin4CounterexampleObj P_N)), P_N, hPN_mem, rfl⟩ ?_
    rintro _ ⟨P, hP_mem, rfl⟩
    exact fin4Obj_sInf_le P hP_mem
  have hRHS : 1 ≤ sInf (Set.range fun t : ℝ ↦
      sSup ((fun P ↦ fin4CounterexampleObj P t) ''
        wassersteinBall fin4CounterexampleCost 1 P_N.toMeasure 1)) := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨t, rfl⟩
    exact le_sSup_fin4Obj t
  refine ⟨fin4CounterexampleCost, fin4CounterexampleMetric, P_N, fin4CounterexampleObj,
    fin4CounterexampleCost_eq_edist, isCostFunction_fin4CounterexampleCost, ?_, ?_, ?_,
    hLHS, hRHS, by linarith⟩
  · let P₃ : ProbabilityMeasure (Fin 4) := ⟨Measure.dirac (3 : Fin 4), inferInstance⟩
    have hP₃_eq : P₃.toMeasure = Measure.dirac (3 : Fin 4) := rfl
    have hP₃_val : ∀ t : ℝ, fin4CounterexampleObj P₃ t = |t| + 5 := fun t ↦ by
      rw [fin4CounterexampleObj_def, hP₃_eq]; simp
    intro P₁ _ P₂ _ ν hν
    refine ⟨P₃, Set.mem_univ _, fun t _ ↦ ?_⟩
    have h1 := mul_le_mul_of_nonneg_left ((fin4Obj_le_dirac3 P₁ t).trans_eq (hP₃_val t).symm) hν.1
    have h2 := mul_le_mul_of_nonneg_left ((fin4Obj_le_dirac3 P₂ t).trans_eq (hP₃_val t).symm)
      (sub_nonneg.2 hν.2)
    linarith
  · intro P
    set p₁ := P.toMeasure.real {(1 : Fin 4)}
    set p₂ := P.toMeasure.real {(2 : Fin 4)}
    set p₃ := P.toMeasure.real {(3 : Fin 4)}
    have hp0 : 0 ≤ P.toMeasure.real {(0 : Fin 4)} := measureReal_nonneg
    have hp1 : 0 ≤ p₁ := measureReal_nonneg
    have hp2 : 0 ≤ p₂ := measureReal_nonneg
    have hp3 : 0 ≤ p₃ := measureReal_nonneg
    have hsum := fin4_prob_sum P
    have hc0 : 0 ≤ 1 - p₁ ^ 2 - p₂ ^ 2 := by nlinarith [sq_nonneg (p₁ + p₂)]
    have hconv_abs : ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t|) :=
      ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
        simp only [smul_eq_mul]
        exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])⟩
    have hconv_sub : ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t - 1|) :=
      ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
        simpa only [smul_eq_mul, (by linarith : a * x + b * y - 1 = a * (x - 1) + b * (y - 1))]
          using hconv_abs.2 (Set.mem_univ (x - 1)) (Set.mem_univ (y - 1)) ha hb hab⟩
    have hconv_add : ConvexOn ℝ Set.univ (fun t : ℝ ↦ |t + 1|) :=
      ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
        simpa only [smul_eq_mul, (by linarith : a * x + b * y + 1 = a * (x + 1) + b * (y + 1))]
          using hconv_abs.2 (Set.mem_univ (x + 1)) (Set.mem_univ (y + 1)) ha hb hab⟩
    have hconv_F : ConvexOn ℝ Set.univ (fin4CounterexampleObj P) := by
      have hsmul := ((hconv_abs.smul hc0).add (hconv_sub.smul (sq_nonneg p₁))).add
        (hconv_add.smul (sq_nonneg p₂))
      convert hsmul.add (convexOn_const (5 * p₃) (convex_univ : Convex ℝ Set.univ)) using 1
      ext t; simp [fin4CounterexampleObj_def, p₁, p₂, p₃, smul_eq_mul]
    have hcont_F : Continuous (fin4CounterexampleObj P) := by
      change Continuous fun t : ℝ ↦
        (1 - p₁ ^ 2 - p₂ ^ 2) * |t| + p₁ ^ 2 * |t - 1| + p₂ ^ 2 * |t + 1| + 5 * p₃
      fun_prop
    have hlow_F : ∀ t : ℝ, |t| - 1 ≤ fin4CounterexampleObj P t := fun t ↦ by
      rw [fin4CounterexampleObj_def]
      have h1 : |t| - 1 ≤ |t - 1| := by
        have h := abs_sub_abs_le_abs_sub t 1; rw [abs_one] at h; linarith
      have h2 : |t| - 1 ≤ |t + 1| := by
        have h := abs_sub_abs_le_abs_sub t (-1)
        rw [abs_neg, abs_one, sub_neg_eq_add] at h; linarith
      have hsq : p₁ ^ 2 + p₂ ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg p₁, sq_nonneg p₂]
    have hcoer_F : IsCoerciveReal (fin4CounterexampleObj P) := by
      rw [isCoerciveReal_iff]
      have ht_top : Tendsto (fun t : ℝ ↦ |t| - 1) atTop atTop :=
        tendsto_atTop_add_const_right _ (-1) tendsto_abs_atTop_atTop
      have ht_bot : Tendsto (fun t : ℝ ↦ |t| - 1) atBot atTop :=
        tendsto_atTop_add_const_right _ (-1) tendsto_abs_atBot_atTop
      exact ⟨tendsto_atTop_mono hlow_F ht_top, tendsto_atTop_mono hlow_F ht_bot⟩
    exact ⟨hconv_F, hcoer_F, hcont_F.lowerSemicontinuous⟩
  · intro t
    refine ⟨zero_le_one, fun Q hQ P ↦ ?_⟩
    rw [Set.mem_singleton_iff.1 hQ, ENNReal.ofReal_one, one_mul]
    change ENNReal.ofReal |fin4CounterexampleObj P t - fin4CounterexampleObj P_N t| ≤
      wassersteinDiscrepancy fin4CounterexampleCost 1 P.toMeasure P_N.toMeasure
    have hPN_eq : P_N.toMeasure = Measure.dirac (0 : Fin 4) := fin4CounterexampleCenter_eq_dirac
    rw [hPN_eq, fin4_wasserstein_dirac_zero P]
    refine ENNReal.ofReal_le_ofReal ?_
    have hFPN : fin4CounterexampleObj P_N t = |t| := by
      rw [fin4CounterexampleObj_def, hPN_eq]; simp
    rw [hFPN, fin4CounterexampleObj_def]
    set p₁ := P.toMeasure.real {(1 : Fin 4)}
    set p₂ := P.toMeasure.real {(2 : Fin 4)}
    set p₃ := P.toMeasure.real {(3 : Fin 4)}
    have hp0 : 0 ≤ P.toMeasure.real {(0 : Fin 4)} := measureReal_nonneg
    have hp1 : 0 ≤ p₁ := measureReal_nonneg
    have hp2 : 0 ≤ p₂ := measureReal_nonneg
    have hp3 : 0 ≤ p₃ := measureReal_nonneg
    have hsum := fin4_prob_sum P
    rw [show (1 - p₁ ^ 2 - p₂ ^ 2) * |t| + p₁ ^ 2 * |t - 1| + p₂ ^ 2 * |t + 1| + 5 * p₃ - |t| =
        p₁ ^ 2 * (|t - 1| - |t|) + p₂ ^ 2 * (|t + 1| - |t|) + 5 * p₃ by ring]
    have ha1 : |(|t - 1| - |t|)| ≤ 1 := by
      have h := abs_abs_sub_abs_le_abs_sub (t - 1) t
      rwa [show t - 1 - t = -1 by ring, abs_neg, abs_one] at h
    have ha2 : |(|t + 1| - |t|)| ≤ 1 := by
      have h := abs_abs_sub_abs_le_abs_sub (t + 1) t
      rwa [show t + 1 - t = 1 by ring, abs_one] at h
    have htri : |p₁ ^ 2 * (|t - 1| - |t|) + p₂ ^ 2 * (|t + 1| - |t|) + 5 * p₃| ≤
        p₁ ^ 2 * |(|t - 1| - |t|)| + p₂ ^ 2 * |(|t + 1| - |t|)| + 5 * p₃ := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg (by positivity) hp3)]
      gcongr
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg p₁), abs_of_nonneg (sq_nonneg p₂)]
    have hp1_sq : p₁ ^ 2 ≤ p₁ := by nlinarith
    have hp2_sq : p₂ ^ 2 ≤ p₂ := by nlinarith
    nlinarith [sq_nonneg p₁, sq_nonneg p₂]

end CounterexampleUnrepairedExchange

end Papers.arxiv_2402_03942
