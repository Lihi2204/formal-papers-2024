module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Bielawski, Łukasz Cholewa, Fryderyk
   Falniowski, "The emergence of chaos in population game dynamics induced by comparisons",
   arXiv:2412.06037, https://arxiv.org/abs/2412.06037. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06037.Settings

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Perturbed Pairwise Proportional Imitation Chaos (`arXiv:2412.06037`)

Formalization of Section 5 and Appendix C of Jakub Bielawski, Łukasz Cholewa, and Fryderyk
Falniowski, *The emergence of chaos in population game dynamics induced by comparisons*
(`arXiv:2412.06037`, `revchaos-rev2.tex`): symmetric imitative chaos at Nash equilibrium $1/2$,
the perturbed pairwise proportional imitation (PPI) protocol, extremal bimodal/trimodal structure,
self-mapping parameter region $\Delta_p$, explicit step-size thresholds for Li--Yorke chaos and
all minimal periods across every $2 \times 2$ anti-coordination game, and stability/repelling
regimes of the interior Nash equilibrium.

## Main declarations

- **Symmetric imitative chaos at $p = 1/2$**:
  `GameTheory.antiCoordEqProb_eq_half_iff`, `GameTheory.imitUpdateMap_chaos_at_half`.
- **Perturbed PPI protocol and parameter domain $\Delta_p$**:
  `GameTheory.perturbedPpiRate` (`_def`, `_zero_zero`, `_zero_one`, `_one_zero`, `_one_one`,
  `_zero_one_eq`, `_one_zero_eq`), `GameTheory.isImitativeProtocol_perturbedPpiRate`,
  `GameTheory.imitUpdateMap_perturbedPpiRate_eq`, `GameTheory.perturbedPpiDelta` (`_def`,
  `mem_perturbedPpiDelta_iff`, `perturbedPpiDelta_dualMatrix_iff`).
- **Extremal map, interval maps, and $p \in (0, 1/2]$ chaos**:
  `GameTheory.perturbedPpiMax_properties`, `GameTheory.perturbedPpi_interval_map`,
  `GameTheory.perturbedPpiThresholdLtHalf` (`_def`, `_mem_Ioo`),
  `GameTheory.prop_perturbedPPI_chaos_of_le_half`, `GameTheory.prop_perturbedPPI_chaos_lt_half`.
- **Dual regime $p \in (1/2, 1)$ and main theorem**:
  `GameTheory.perturbedPpiDualMap` (`_def`, `_zero`, `_one`, `_eq_imitUpdateMap`),
  `GameTheory.prop_perturbedPPI_chaos_gt_half`, `GameTheory.theorem_perturbedPPIchaos`.
- **Stability and repelling equilibrium regimes**:
  `GameTheory.perturbedPpi_derivWithin_at_eq`, `GameTheory.prop_dynamics_PPI`,
  `GameTheory.cor_perturbed_PPI_repelling`.

## Source correspondence (`revchaos-rev2.tex`, `arXiv:2412.06037`, Section 5 & Appendix C)

- `\label{thm:imitation12}`: `GameTheory.antiCoordEqProb_eq_half_iff`,
  `GameTheory.imitUpdateMap_chaos_at_half`.
- `\eqref{eq:PPI_cond_imit_rates_pert}`–`\eqref{eq:PPI_map_pert}`, $\Delta_p$:
  `GameTheory.perturbedPpiRate`, `GameTheory.isImitativeProtocol_perturbedPpiRate`,
  `GameTheory.imitUpdateMap_perturbedPpiRate_eq`, `GameTheory.perturbedPpiDelta`.
- `\label{prop:f_max}`, `\label{cor:PPI_interval_map}`:
  `GameTheory.perturbedPpiMax_properties`, `GameTheory.perturbedPpi_interval_map`.
- `\label{Thm2:step2}`: `GameTheory.perturbedPpiThresholdLtHalf`,
  `GameTheory.prop_perturbedPPI_chaos_of_le_half`, `GameTheory.prop_perturbedPPI_chaos_lt_half`.
- `\label{Thm2:step3}`, `\eqref{thm2:step3:update_map}`: `GameTheory.perturbedPpiDualMap`,
  `GameTheory.perturbedPpiDelta_dualMatrix_iff`, `GameTheory.prop_perturbedPPI_chaos_gt_half`.
- `\label{thm:perturbedPPIchaos}`: `GameTheory.theorem_perturbedPPIchaos`.
- `\label{prop:dynamics_PPI}`, `\label{cor:perturbed_PPI_repelling}`:
  `GameTheory.perturbedPpi_derivWithin_at_eq`, `GameTheory.prop_dynamics_PPI`,
  `GameTheory.cor_perturbed_PPI_repelling`.

-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2412_06037

namespace GameTheory

section Helpers

private lemma continuousOn_imitUpdateMap_Icc {M : Matrix (Fin 2) (Fin 2) ℝ}
    {r : Fin 2 → Fin 2 → ℝ → ℝ} (hr : IsImitativeProtocol M r) (δ : ℝ) :
    ContinuousOn (imitUpdateMap r δ) (Icc (0 : ℝ) 1) := by
  obtain ⟨_, h10⟩ := hr.lipschitzOnWith 1 0
  obtain ⟨_, h01⟩ := hr.lipschitzOnWith 0 1
  have hc : ContinuousOn (fun x : ℝ ↦ x * (1 + δ * (1 - x) * (r 1 0 x - r 0 1 x)))
      (Icc 0 1) :=
    continuousOn_id.mul (continuousOn_const.add ((continuousOn_const.mul
      (continuousOn_const.sub continuousOn_id)).mul (h10.continuousOn.sub h01.continuousOn)))
  exact hc.congr fun x _ ↦ imitUpdateMap_def r δ x

private lemma isLocalMax_of_strictMonoOn_strictAntiOn {f : ℝ → ℝ} {u a v : ℝ}
    (hua : u < a) (hav : a < v)
    (hmono : StrictMonoOn f (Icc u a)) (hanti : StrictAntiOn f (Icc a v)) :
    IsLocalMax f a :=
  Filter.eventually_of_mem (Ioo_mem_nhds hua hav) fun _ hx ↦ (le_or_gt _ a).elim
    (fun h ↦ hmono.monotoneOn ⟨hx.1.le, h⟩ ⟨hua.le, le_rfl⟩ h)
    (fun h ↦ hanti.antitoneOn ⟨le_rfl, hav.le⟩ ⟨h.le, hx.2.le⟩ h.le)

private lemma isLocalMin_of_strictAntiOn_strictMonoOn {f : ℝ → ℝ} {u a v : ℝ}
    (hua : u < a) (hav : a < v)
    (hanti : StrictAntiOn f (Icc u a)) (hmono : StrictMonoOn f (Icc a v)) :
    IsLocalMin f a :=
  Filter.eventually_of_mem (Ioo_mem_nhds hua hav) fun _ hx ↦ (le_or_gt _ a).elim
    (fun h ↦ hanti.antitoneOn ⟨hx.1.le, h⟩ ⟨hua.le, le_rfl⟩ h)
    (fun h ↦ hmono.monotoneOn ⟨le_rfl, hav.le⟩ ⟨h.le, hx.2.le⟩ h.le)

private lemma strictAntiOn_Icc_trans {f : ℝ → ℝ} {a b c : ℝ}
    (hab : StrictAntiOn f (Icc a b)) (hbc : StrictAntiOn f (Icc b c)) :
    StrictAntiOn f (Icc a c) := fun x hx y hy hxy ↦ by
  rcases le_total y b with hyb | hby
  · exact hab ⟨hx.1, hxy.le.trans hyb⟩ ⟨hx.1.trans hxy.le, hyb⟩ hxy
  · rcases le_total x b with hxb | hbx
    · rcases eq_or_lt_of_le hxb with rfl | hxb_lt
      · exact hbc ⟨le_rfl, hx.2⟩ ⟨hby, hy.2⟩ hxy
      · rcases eq_or_lt_of_le hby with rfl | hby_lt
        · exact hab ⟨hx.1, hxb_lt.le⟩ ⟨hy.1, le_rfl⟩ hxy
        · exact (hbc ⟨le_rfl, hby.trans hy.2⟩ ⟨hby, hy.2⟩ hby_lt).trans
            (hab ⟨hx.1, hxb⟩ ⟨hx.1.trans hxb, le_rfl⟩ hxb_lt)
    · exact hbc ⟨hbx, hx.2⟩ ⟨hby, hy.2⟩ hxy

private lemma strictMonoOn_Icc_of_hasDerivAt_pos {f g g' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hfg : ∀ x ∈ Ioo a b, f x = g x)
    (hg : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x) (hpos : ∀ x ∈ Ioo a b, 0 < g' x) :
    StrictMonoOn f (Icc a b) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := g') (convex_Icc a b) hf
    (fun x hx ↦ ?_) (fun x hx ↦ by rw [interior_Icc] at hx; exact hpos x hx)
  rw [interior_Icc] at hx
  exact ((hg x hx).hasDerivWithinAt).congr
    (fun y hy ↦ by rw [interior_Icc] at hy; exact hfg y hy) (hfg x hx)

private lemma strictAntiOn_Icc_of_hasDerivAt_neg {f g g' : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Icc a b)) (hfg : ∀ x ∈ Ioo a b, f x = g x)
    (hg : ∀ x ∈ Ioo a b, HasDerivAt g (g' x) x) (hneg : ∀ x ∈ Ioo a b, g' x < 0) :
    StrictAntiOn f (Icc a b) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := g') (convex_Icc a b) hf
    (fun x hx ↦ ?_) (fun x hx ↦ by rw [interior_Icc] at hx; exact hneg x hx)
  rw [interior_Icc] at hx
  exact ((hg x hx).hasDerivWithinAt).congr
    (fun y hy ↦ by rw [interior_Icc] at hy; exact hfg y hy) (hfg x hx)

end Helpers

/-! ### Section 5 (Part 1): Symmetric imitative chaos at Nash equilibrium $1/2$ -/

section SymmetricImitativeHalf

/-- For a $2 \times 2$ anti-coordination matrix $M$, `antiCoordEqProb M = 1 / 2` iff
$M_{11} - M_{01} = M_{00} - M_{10}$. -/
theorem antiCoordEqProb_eq_half_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M) :
    antiCoordEqProb M = 1 / 2 ↔ M 1 1 - M 0 1 = M 0 0 - M 1 0 := by
  obtain ⟨hac, hdb⟩ := isAntiCoordMatrix_iff.mp hM
  have hden : M 1 0 - M 0 0 + M 0 1 - M 1 1 ≠ 0 := by linarith
  rw [antiCoordEqProb_def]
  exact ⟨fun heq ↦ by rw [div_eq_iff hden] at heq; linarith,
    fun heq ↦ by rw [div_eq_iff hden]; linarith⟩

private lemma sym_half_delta_star {r : Fin 2 → Fin 2 → ℝ → ℝ}
    (hcont : ContinuousOn (fun x ↦ r 1 0 x - r 0 1 x) (Icc (0 : ℝ) (1 / 2)))
    (hpos : ∀ x ∈ Ico (0 : ℝ) (1 / 2), 0 < r 1 0 x - r 0 1 x)
    (hzero : r 1 0 (1 / 2) - r 0 1 (1 / 2) = 0) :
    ∃ δ_star > 0, ∃ z_l ∈ Ioo (0 : ℝ) (1 / 2),
      imitUpdateMap r δ_star z_l = 1 ∧
      ∀ x ∈ Icc (0 : ℝ) (1 / 2), imitUpdateMap r δ_star x ≤ 1 := by
  let g : ℝ → ℝ := fun x ↦ x * (1 - x) * (r 1 0 x - r 0 1 x)
  let I : Set ℝ := Icc (0 : ℝ) (1 / 2)
  have hI_ne : I.Nonempty := ⟨0, by norm_num, by norm_num⟩
  have hF_eq : ∀ δ x : ℝ, imitUpdateMap r δ x = x + δ * g x := fun δ x ↦ by
    rw [imitUpdateMap_def]; dsimp only [g]; ring
  have hg_cont : ContinuousOn g I :=
    (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul hcont
  have hF_cont : ∀ δ : ℝ, ContinuousOn (imitUpdateMap r δ) I := fun δ ↦
    (continuousOn_id.add (continuousOn_const.mul hg_cont)).congr fun x _ ↦ hF_eq δ x
  let Φ : ℝ → ℝ := fun δ ↦ sSup (imitUpdateMap r δ '' I)
  have hΦ_bdd : ∀ δ : ℝ, BddAbove (imitUpdateMap r δ '' I) := fun δ ↦
    (isCompact_Icc.image_of_continuousOn (hF_cont δ)).bddAbove
  obtain ⟨xm, _, hxm⟩ := isCompact_Icc.exists_isMaxOn hI_ne hg_cont.abs
  let B : ℝ := |g xm|; have hB1 : 0 < B + 1 := by positivity
  have hΦ_side : ∀ δ₁ δ₂ : ℝ, Φ δ₁ ≤ Φ δ₂ + B * |δ₁ - δ₂| := fun δ₁ δ₂ ↦ by
    refine csSup_le (hI_ne.image _) fun _ ⟨x, hx, hy⟩ ↦ ?_
    have h1 := le_csSup (hΦ_bdd δ₂) (mem_image_of_mem (imitUpdateMap r δ₂) hx)
    have h2 : (δ₁ - δ₂) * g x ≤ B * |δ₁ - δ₂| := (le_abs_self _).trans <| (abs_mul _ _).trans_le
      <| (mul_le_mul_of_nonneg_left (isMaxOn_iff.mp hxm x hx) (abs_nonneg _)).trans_eq
        (mul_comm _ _)
    have hdiff : imitUpdateMap r δ₁ x - imitUpdateMap r δ₂ x = (δ₁ - δ₂) * g x := by
      rw [hF_eq, hF_eq]; ring
    linarith [hy]
  have hΦ_cont : Continuous Φ := Metric.continuous_iff.mpr fun δ ε hε ↦ by
    refine ⟨ε / (B + 1), div_pos hε hB1, fun δ' hlt ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hlt ⊢
    have h12 := hΦ_side δ' δ; have h21 := hΦ_side δ δ'; rw [abs_sub_comm] at h21
    have hbd : B * |δ' - δ| ≤ B * (ε / (B + 1)) :=
      mul_le_mul_of_nonneg_left (abs_lt.mpr hlt).le (abs_nonneg _)
    have hlt' := mul_lt_mul_of_pos_right (lt_add_one B) (div_pos hε hB1)
    rw [mul_div_cancel₀ ε hB1.ne'] at hlt'
    exact ⟨by linarith [hbd.trans_lt hlt'], by linarith [hbd.trans_lt hlt']⟩
  have hΦ0 : Φ 0 = 1 / 2 := le_antisymm
    (csSup_le (hI_ne.image _) fun _ ⟨x, hx, hy⟩ ↦ by
      rw [← hy, hF_eq, zero_mul, add_zero]; exact hx.2)
    (le_csSup (hΦ_bdd 0) ⟨1 / 2, ⟨by norm_num, le_rfl⟩, by rw [hF_eq, zero_mul, add_zero]⟩)
  have hgqtr : 0 < g (1 / 4) :=
    mul_pos (mul_pos (by norm_num) (by norm_num)) (hpos (1 / 4) (by norm_num))
  let Δ : ℝ := 1 / g (1 / 4) + 1
  have hΦΔ : 1 < Φ Δ := by
    have hval : imitUpdateMap r Δ (1 / 4) = 5 / 4 + g (1 / 4) := by
      rw [hF_eq]; dsimp only [Δ]; field_simp [hgqtr.ne']; ring
    exact (by linarith : 1 < 5 / 4 + g (1 / 4)).trans_le
      (hval ▸ le_csSup (hΦ_bdd Δ) (mem_image_of_mem _ ⟨by norm_num, by norm_num⟩))
  obtain ⟨δ_star, hδs_mem, hΦδs⟩ := intermediate_value_Icc
    (by positivity : (0 : ℝ) ≤ Δ) hΦ_cont.continuousOn ⟨by linarith, hΦΔ.le⟩
  have hδs_pos : 0 < δ_star := hδs_mem.1.lt_of_ne fun h0 ↦ by
    have := hΦδs; rw [← h0, hΦ0] at this; norm_num at this
  obtain ⟨z_l, hz_l_mem, hz_l_max⟩ := isCompact_Icc.exists_isMaxOn hI_ne (hF_cont δ_star)
  have hFz_l : imitUpdateMap r δ_star z_l = 1 := le_antisymm
    (hΦδs ▸ le_csSup (hΦ_bdd δ_star) (mem_image_of_mem _ hz_l_mem))
    (hΦδs ▸ csSup_le (hI_ne.image _) fun _ ⟨x, hx, hy⟩ ↦ hy ▸ isMaxOn_iff.mp hz_l_max x hx)
  refine ⟨δ_star, hδs_pos, z_l, ⟨hz_l_mem.1.lt_of_ne fun h0 ↦ ?_,
    hz_l_mem.2.lt_of_ne fun hhalf ↦ ?_⟩, hFz_l, fun x hx ↦ hFz_l ▸ isMaxOn_iff.mp hz_l_max x hx⟩
  · have := hFz_l; rw [← h0, imitUpdateMap_def] at this; norm_num at this
  · have h1 := hFz_l; rw [hhalf, hF_eq] at h1
    dsimp only [g] at h1; rw [hzero, mul_zero, mul_zero, add_zero] at h1; norm_num at h1

/-- **Symmetric imitative chaos at equilibrium $1/2$**: for any $2 \times 2$ anti-coordination
matrix $M$ with $M_{11} - M_{01} = M_{00} - M_{10}$ and any imitative protocol $r$ satisfying
$r_{01}(x) + r_{01}(1 - x) = r_{10}(x) + r_{10}(1 - x)$ on $[0, 1]$, there exist
$0 < \delta_0 < \delta^*$ such that for all $\delta \in (\delta_0, \delta^*]$,
`imitUpdateMap r δ` maps $[0, 1]$ continuously onto $[0, 1]$, realizes every minimal period
$n \ge 1$, is Li--Yorke chaotic on $[0, 1]$, and has topological entropy at least $(\log 2) / 3$,
while for every $\delta > \delta^*$ it fails to map $[0, 1]$ into $[0, 1]$. -/
theorem imitUpdateMap_chaos_at_half {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (heq : M 1 1 - M 0 1 = M 0 0 - M 1 0) {r : Fin 2 → Fin 2 → ℝ → ℝ}
    (hr : IsImitativeProtocol M r)
    (hsym : ∀ x ∈ Icc (0 : ℝ) 1, r 0 1 x + r 0 1 (1 - x) = r 1 0 x + r 1 0 (1 - x)) :
    ∃ δ₀ δ_star : ℝ, 0 < δ₀ ∧ δ₀ < δ_star ∧
      (∀ δ ∈ Ioc δ₀ δ_star, MapsTo (imitUpdateMap r δ) (Icc 0 1) (Icc 0 1) ∧
        imitUpdateMap r δ '' Icc 0 1 = Icc 0 1 ∧ ContinuousOn (imitUpdateMap r δ) (Icc 0 1) ∧
        (∀ n : ℕ, 1 ≤ n →
          ∃ z ∈ Icc (0 : ℝ) 1, Function.minimalPeriod (imitUpdateMap r δ) z = n) ∧
        _root_.Dynamics.IsLiYorkeChaoticOn (imitUpdateMap r δ) (Icc 0 1) ∧
        ((Real.log 2 / 3 : ℝ) : EReal) ≤
          _root_.Dynamics.coverEntropy (imitUpdateMap r δ) (Icc 0 1)) ∧
      (∀ δ > δ_star, ¬ MapsTo (imitUpdateMap r δ) (Icc 0 1) (Icc 0 1)) := by
  have hp : antiCoordEqProb M = 1 / 2 := (antiCoordEqProb_eq_half_iff hM).mpr heq
  let h : ℝ → ℝ := fun x ↦ r 1 0 x - r 0 1 x
  let g : ℝ → ℝ := fun x ↦ x * (1 - x) * h x
  have hI_sub : Icc (0 : ℝ) (1 / 2) ⊆ Icc 0 1 := Icc_subset_Icc_right (by norm_num)
  have hF_eq : ∀ δ x : ℝ, imitUpdateMap r δ x = x + δ * g x := fun δ x ↦ by
    rw [imitUpdateMap_def]; dsimp only [g, h]; ring
  have hF_sym : ∀ δ : ℝ, ∀ x ∈ Icc (0 : ℝ) 1,
      imitUpdateMap r δ (1 - x) = 1 - imitUpdateMap r δ x := fun δ x hx ↦ by
    have hh : h (1 - x) = -h x := by have hs := hsym x hx; dsimp only [h]; linarith
    rw [hF_eq, hF_eq]; dsimp only [g]; rw [hh]; ring
  have hh_pos : ∀ x ∈ Ico (0 : ℝ) (1 / 2), 0 < h x := fun x hx ↦ by
    have hlt := hr.r01_lt_r10_of_lt hM ⟨hx.1, hx.2.le.trans (by norm_num)⟩ (hp ▸ hx.2)
    dsimp only [h]; linarith
  have hh_zero : h (1 / 2) = 0 := by
    have he := hr.r10_eq_r01_at_eq hM ⟨by norm_num, by norm_num⟩ hp.symm; dsimp only [h]; linarith
  have hg_nonneg : ∀ x ∈ Icc (0 : ℝ) (1 / 2), 0 ≤ g x := fun x hx ↦
    (eq_or_lt_of_le hx.2).elim (fun h1 ↦ by dsimp only [g]; rw [h1, hh_zero, mul_zero])
      fun hlt ↦ mul_nonneg (mul_nonneg hx.1 (by linarith [hx.2])) (hh_pos x ⟨hx.1, hlt⟩).le
  obtain ⟨_, h10⟩ := hr.lipschitzOnWith 1 0; obtain ⟨_, h01⟩ := hr.lipschitzOnWith 0 1
  have hh_cont : ContinuousOn h (Icc 0 1) := h10.continuousOn.sub h01.continuousOn
  obtain ⟨δ_star, hδs_pos, z_l, hz_l_Ioo, hFz_l, hle_max⟩ :=
    sym_half_delta_star (hh_cont.mono hI_sub) hh_pos hh_zero
  have hz_l_mem : z_l ∈ Icc (0 : ℝ) (1 / 2) := Ioo_subset_Icc_self hz_l_Ioo
  have hgt_not_mapsTo : ∀ δ > δ_star, ¬ MapsTo (imitUpdateMap r δ) (Icc 0 1) (Icc 0 1) := by
    intro δ hδ hmaps
    have hgz_l : 0 < g z_l := mul_pos (mul_pos hz_l_Ioo.1 (by linarith [hz_l_Ioo.2]))
      (hh_pos z_l ⟨hz_l_Ioo.1.le, hz_l_Ioo.2⟩)
    have h1 : 1 < imitUpdateMap r δ z_l := by
      rw [hF_eq δ z_l]; have := hFz_l; rw [hF_eq δ_star z_l] at this; nlinarith
    exact h1.not_ge (hmaps (hI_sub hz_l_mem)).2
  have hle_mapsTo : ∀ δ ∈ Icc 0 δ_star, MapsTo (imitUpdateMap r δ) (Icc 0 1) (Icc 0 1) := by
    have hhalf : ∀ δ ∈ Icc 0 δ_star, ∀ y ∈ Icc (0 : ℝ) (1 / 2),
        imitUpdateMap r δ y ∈ Icc (0 : ℝ) 1 := fun δ hδ y hy ↦ by
      have hge0 : 0 ≤ imitUpdateMap r δ y := by rw [hF_eq]; nlinarith [hy.1, hδ.1, hg_nonneg y hy]
      have hle_s : imitUpdateMap r δ y ≤ imitUpdateMap r δ_star y := by
        rw [hF_eq, hF_eq]; linarith [mul_le_mul_of_nonneg_right hδ.2 (hg_nonneg y hy)]
      exact ⟨hge0, hle_s.trans (hle_max y hy)⟩
    intro δ hδ x hx
    rcases le_total x (1 / 2) with hx_le | hx_ge
    · exact hhalf δ hδ x ⟨hx.1, hx_le⟩
    · have h1x := hhalf δ hδ (1 - x) ⟨sub_nonneg.mpr hx.2, by linarith⟩
      rw [← sub_sub_cancel 1 x, hF_sym δ (1 - x) (hI_sub ⟨sub_nonneg.mpr hx.2, by linarith⟩)]
      exact ⟨sub_nonneg.mpr h1x.2, sub_le_self 1 h1x.1⟩
  let z_r : ℝ := 1 - z_l
  have hFz_r : imitUpdateMap r δ_star z_r = 0 := by
    rw [show z_r = 1 - z_l from rfl, hF_sym δ_star z_l (hI_sub hz_l_mem), hFz_l]; norm_num
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hh_clamp : Continuous (fun x ↦ h (clamp x)) := hh_cont.comp_continuous
    (continuous_const.max (continuous_const.min continuous_id))
    fun _ ↦ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let G : ℝ → ℝ → ℝ := fun δ x ↦ x + δ * (x * (1 - x) * h (clamp x))
  have hG_eq : ∀ δ, ∀ x ∈ Icc (0 : ℝ) 1, G δ x = imitUpdateMap r δ x := fun δ x hx ↦ by
    have hc : clamp x = x := by simp only [clamp, min_eq_right hx.2, max_eq_right hx.1]
    dsimp only [G]; rw [hc, ← hF_eq]
  have hG_cont : Continuous (fun p : ℝ × ℝ ↦ G p.1 p.2) := continuous_snd.add
    (continuous_fst.mul ((continuous_snd.mul (continuous_const.sub continuous_snd)).mul
      (hh_clamp.comp continuous_snd)))
  have hG2_at : G δ_star (G δ_star z_l) = 1 := by
    rw [hG_eq δ_star z_l (hI_sub hz_l_mem), hFz_l, hG_eq δ_star 1 ⟨zero_le_one, le_rfl⟩, hF_eq]
    simp [g]
  have hcF : ∀ y : ℝ, Continuous (fun δ ↦ imitUpdateMap r δ y) := fun y ↦ by
    simp_rw [hF_eq]; exact continuous_const.add (continuous_id.mul continuous_const)
  have hcont3 : Continuous (fun δ ↦ G δ (G δ z_l)) :=
    hG_cont.comp (continuous_id.prodMk (hG_cont.comp (continuous_id.prodMk continuous_const)))
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.continuousAt_iff.mp (hcF z_l).continuousAt (1 - z_r)
    (by linarith [hz_l_Ioo.1])
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.continuousAt_iff.mp (hcF z_r).continuousAt z_l hz_l_Ioo.1
  obtain ⟨ε₃, hε₃, hball₃⟩ := Metric.continuousAt_iff.mp hcont3.continuousAt (1 - z_r)
    (by linarith [hz_l_Ioo.1])
  let η_rad : ℝ := min (min ε₁ ε₂) ε₃
  let δ₀ : ℝ := max (δ_star / 2) (δ_star - η_rad / 2)
  have hη_pos : 0 < η_rad := lt_min (lt_min hε₁ hε₂) hε₃
  have hδ₀_pos : 0 < δ₀ := lt_of_lt_of_le (half_pos hδs_pos) (le_max_left _ _)
  refine ⟨δ₀, δ_star, hδ₀_pos, max_lt (half_lt_self hδs_pos) (by linarith), fun δ hδ ↦ ?_,
    hgt_not_mapsTo⟩
  have hmaps := hle_mapsTo δ ⟨(hδ₀_pos.trans hδ.1).le, hδ.2⟩
  have hcont := continuousOn_imitUpdateMap_Icc hr δ
  have hiv := intermediate_value_Icc zero_le_one hcont
  rw [show imitUpdateMap r δ 0 = 0 by rw [hF_eq]; simp [g],
    show imitUpdateMap r δ 1 = 1 by rw [hF_eq]; simp [g]] at hiv
  have himg := Subset.antisymm (mapsTo_iff_image_subset.mp hmaps) hiv
  have hdist : dist δ δ_star < η_rad := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hδ.2)]
    linarith [hδ.1, le_max_right (δ_star / 2) (δ_star - η_rad / 2)]
  have hFl_gt : z_r < imitUpdateMap r δ z_l := by
    have hd := hball₁ (hdist.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    rw [Real.dist_eq, hFz_l, abs_lt] at hd; linarith
  have hFr_lt : imitUpdateMap r δ z_r < z_l := by
    have hd := hball₂ (hdist.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq, hFz_r, abs_lt] at hd; linarith
  have hF2_gt : z_r < (imitUpdateMap r δ)^[2] z_l := by
    have hd := hball₃ (hdist.trans_le (min_le_right _ _))
    rw [Real.dist_eq, hG2_at, abs_lt] at hd
    have heq2 : (imitUpdateMap r δ)^[2] z_l = G δ (G δ z_l) := by
      change imitUpdateMap r δ (imitUpdateMap r δ z_l) = G δ (G δ z_l)
      rw [hG_eq δ z_l (hI_sub hz_l_mem), hG_eq δ _ (hmaps (hI_sub hz_l_mem))]
    linarith
  obtain ⟨hper, hchaos, hent⟩ := Dynamics.chaos_and_all_periods_of_chaos_cond hcont hmaps
    hz_l_Ioo.1.le (by dsimp only [z_r]; linarith [hz_l_Ioo.2]) (by linarith [hz_l_Ioo.1])
    hF2_gt (Or.inl ⟨hFr_lt, hFl_gt⟩)
  exact ⟨hmaps, himg, hcont, hper, hchaos, hent⟩

end SymmetricImitativeHalf

/-! ### Section 5 (Part 2): Perturbed PPI protocol and parameter region $\Delta_p$ -/

section PerturbedPpiProtocol

/-- Perturbed pairwise proportional imitation (PPI) conditional imitation rates with multipliers
$\eta, \xi$: $r_{01}(x) = \eta \cdot \mathrm{ppiRate}(M, 0, 1, x)$,
$r_{10}(x) = \xi \cdot \mathrm{ppiRate}(M, 1, 0, x)$, and $0$ on diagonal entries. -/
def perturbedPpiRate (M : Matrix (Fin 2) (Fin 2) ℝ) (η ξ : ℝ) (i j : Fin 2) (x : ℝ) : ℝ :=
  if i = 0 ∧ j = 1 then η * ppiRate M 0 1 x
  else if i = 1 ∧ j = 0 then ξ * ppiRate M 1 0 x
  else 0

/-- Definitional equality for `GameTheory.perturbedPpiRate`. -/
theorem perturbedPpiRate_def (M : Matrix (Fin 2) (Fin 2) ℝ) (η ξ : ℝ) (i j : Fin 2) (x : ℝ) :
    perturbedPpiRate M η ξ i j x =
      if i = 0 ∧ j = 1 then η * ppiRate M 0 1 x
      else if i = 1 ∧ j = 0 then ξ * ppiRate M 1 0 x
      else 0 := rfl

/-- Diagonal $(0, 0)$ evaluation of `GameTheory.perturbedPpiRate`. -/
@[simp, grind =]
theorem perturbedPpiRate_zero_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (η ξ x : ℝ) :
    perturbedPpiRate M η ξ 0 0 x = 0 := rfl

/-- Strategy $A \to B$ evaluation of `GameTheory.perturbedPpiRate`. -/
@[simp, grind =]
theorem perturbedPpiRate_zero_one (M : Matrix (Fin 2) (Fin 2) ℝ) (η ξ x : ℝ) :
    perturbedPpiRate M η ξ 0 1 x = η * ppiRate M 0 1 x := rfl

/-- Strategy $B \to A$ evaluation of `GameTheory.perturbedPpiRate`. -/
@[simp, grind =]
theorem perturbedPpiRate_one_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (η ξ x : ℝ) :
    perturbedPpiRate M η ξ 1 0 x = ξ * ppiRate M 1 0 x := rfl

/-- Diagonal $(1, 1)$ evaluation of `GameTheory.perturbedPpiRate`. -/
@[simp, grind =]
theorem perturbedPpiRate_one_one (M : Matrix (Fin 2) (Fin 2) ℝ) (η ξ x : ℝ) :
    perturbedPpiRate M η ξ 1 1 x = 0 := rfl

/-- Explicit positive-part formula for `perturbedPpiRate M η ξ 0 1 x` when $M$ is an
anti-coordination matrix. -/
theorem perturbedPpiRate_zero_one_eq {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (η ξ x : ℝ) :
    perturbedPpiRate M η ξ 0 1 x =
      η * max (((M 0 1 - M 1 1) / antiCoordEqProb M) * (x - antiCoordEqProb M)) 0 := by
  rw [perturbedPpiRate_zero_one, ppiRate_apply, coordPayoff_sub_eq hM]

/-- Explicit positive-part formula for `perturbedPpiRate M η ξ 1 0 x` when $M$ is an
anti-coordination matrix. -/
theorem perturbedPpiRate_one_zero_eq {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (η ξ x : ℝ) :
    perturbedPpiRate M η ξ 1 0 x =
      ξ * max (((M 0 1 - M 1 1) / antiCoordEqProb M) * (antiCoordEqProb M - x)) 0 := by
  rw [perturbedPpiRate_one_zero, ppiRate_apply,
    show coordPayoff M 0 x - coordPayoff M 1 x = -(coordPayoff M 1 x - coordPayoff M 0 x) by ring,
    coordPayoff_sub_eq hM, ← mul_neg, neg_sub]

/-- For any positive multipliers $\eta, \xi > 0$ and any $2 \times 2$ matrix $M$,
`perturbedPpiRate M η ξ` forms an imitative revision protocol for $M$. -/
theorem isImitativeProtocol_perturbedPpiRate (M : Matrix (Fin 2) (Fin 2) ℝ)
    {η ξ : ℝ} (hη : 0 < η) (hξ : 0 < ξ) :
    IsImitativeProtocol M (perturbedPpiRate M η ξ) := by
  have hppi := isImitativeProtocol_ppiRate M
  rw [isImitativeProtocol_iff_fin_two]
  refine ⟨fun i j x hx ↦ ?_, fun i j ↦ ?_, fun x _ ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
      perturbedPpiRate_zero_zero, perturbedPpiRate_zero_one, perturbedPpiRate_one_zero,
      perturbedPpiRate_one_one]
    · exact le_rfl
    · exact mul_nonneg hη.le (hppi.nonneg 0 1 hx)
    · exact mul_nonneg hξ.le (hppi.nonneg 1 0 hx)
    · exact le_rfl
  · have mul_lip : ∀ {f : ℝ → ℝ} {c : ℝ} {K : NNReal}, LipschitzOnWith K f (Icc (0 : ℝ) 1) →
        LipschitzOnWith (‖c‖₊ * K) (fun x ↦ c * f x) (Icc (0 : ℝ) 1) := by
      intro f c K hf x hx y hy
      have hsub := hf hx hy
      simp only [edist_dist, Real.dist_eq, ← mul_sub, abs_mul] at hsub ⊢
      rw [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.coe_mul, ← Real.norm_eq_abs, ← coe_nnNorm,
        ENNReal.ofReal_coe_nnreal, mul_assoc]
      exact mul_le_mul_of_nonneg_left hsub (by positivity)
    fin_cases i <;> fin_cases j
    · exact ⟨0, fun x _ y _ ↦ by simp⟩
    · obtain ⟨K, hK⟩ := hppi.lipschitzOnWith 0 1; exact ⟨‖η‖₊ * K, mul_lip hK⟩
    · obtain ⟨K, hK⟩ := hppi.lipschitzOnWith 1 0; exact ⟨‖ξ‖₊ * K, mul_lip hK⟩
    · exact ⟨0, fun x _ y _ ↦ by simp⟩
  · simp only [perturbedPpiRate_one_zero, perturbedPpiRate_zero_one, ppiRate_apply]
    set d := coordPayoff M 1 x - coordPayoff M 0 x
    rw [show coordPayoff M 0 x - coordPayoff M 1 x = -d by ring]
    rcases le_total 0 d with hd | hd
    · rw [max_eq_right (neg_nonpos.mpr hd), max_eq_left hd, mul_zero]
      exact ⟨⟨fun _ ↦ mul_nonneg hη.le hd, fun _ ↦ by linarith⟩,
        ⟨fun hle ↦ by rw [le_antisymm (by linarith) hd, mul_zero], fun _ ↦ by nlinarith⟩⟩
    · rw [max_eq_left (neg_nonneg.mpr hd), max_eq_right hd, mul_zero]
      exact ⟨⟨fun hle ↦ by rw [le_antisymm hd (by linarith), neg_zero, mul_zero],
        fun _ ↦ by nlinarith⟩,
        ⟨fun _ ↦ mul_nonneg hξ.le (neg_nonneg.mpr hd), fun _ ↦ by linarith⟩⟩

/-- Piecewise closed form of `imitUpdateMap (perturbedPpiRate M η ξ) δ x` for an
anti-coordination matrix $M$. -/
theorem imitUpdateMap_perturbedPpiRate_eq {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (η ξ δ x : ℝ) :
    let p := antiCoordEqProb M
    let bd := M 0 1 - M 1 1
    imitUpdateMap (perturbedPpiRate M η ξ) δ x =
      if x < p then x * (1 + δ * ξ * (bd / p) * (1 - x) * (p - x))
      else x * (1 - δ * η * (bd / p) * (1 - x) * (x - p)) := by
  have hK : 0 < (M 0 1 - M 1 1) / antiCoordEqProb M :=
    div_pos (sub_pos.mpr (isAntiCoordMatrix_iff.mp hM).2) (antiCoordEqProb_mem_Ioo hM).1
  rw [imitUpdateMap_def, perturbedPpiRate_one_zero_eq hM, perturbedPpiRate_zero_one_eq hM]
  dsimp only; split_ifs with hlt
  · rw [max_eq_left (mul_nonneg hK.le (sub_nonneg.mpr hlt.le)),
      max_eq_right (mul_nonpos_of_nonneg_of_nonpos hK.le (sub_nonpos.mpr hlt.le)),
      mul_zero, sub_zero]; ring
  · have hge := not_lt.mp hlt
    rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hK.le (sub_nonpos.mpr hge)),
      max_eq_left (mul_nonneg hK.le (sub_nonneg.mpr hge)), mul_zero, zero_sub]; ring

/-- Parameter domain $\Delta_p$ of triples $(\eta, \xi, \delta) \in (0, \infty)^2 \times (0, 1]$
satisfying $\eta \le \frac{4p}{(1-p)^2(M_{01}-M_{11})}$ and $\xi \le \frac{4}{p(M_{01}-M_{11})}$.
-/
noncomputable def perturbedPpiDelta (M : Matrix (Fin 2) (Fin 2) ℝ) : Set (ℝ × ℝ × ℝ) :=
  let p := antiCoordEqProb M
  let bd := M 0 1 - M 1 1
  {t | 0 < t.1 ∧ t.1 ≤ 4 * p / ((1 - p) ^ 2 * bd) ∧
       0 < t.2.1 ∧ t.2.1 ≤ 4 / (p * bd) ∧
       0 < t.2.2 ∧ t.2.2 ≤ 1}

/-- Definitional equality for `GameTheory.perturbedPpiDelta`. -/
theorem perturbedPpiDelta_def (M : Matrix (Fin 2) (Fin 2) ℝ) :
    perturbedPpiDelta M =
      let p := antiCoordEqProb M
      let bd := M 0 1 - M 1 1
      {t | 0 < t.1 ∧ t.1 ≤ 4 * p / ((1 - p) ^ 2 * bd) ∧
           0 < t.2.1 ∧ t.2.1 ≤ 4 / (p * bd) ∧
           0 < t.2.2 ∧ t.2.2 ≤ 1} := rfl

/-- Membership characterization for `GameTheory.perturbedPpiDelta`. -/
@[simp, grind =]
theorem mem_perturbedPpiDelta_iff {M : Matrix (Fin 2) (Fin 2) ℝ} {t : ℝ × ℝ × ℝ} :
    t ∈ perturbedPpiDelta M ↔
      0 < t.1 ∧ t.1 ≤ 4 * antiCoordEqProb M / ((1 - antiCoordEqProb M) ^ 2 * (M 0 1 - M 1 1)) ∧
      0 < t.2.1 ∧ t.2.1 ≤ 4 / (antiCoordEqProb M * (M 0 1 - M 1 1)) ∧
      0 < t.2.2 ∧ t.2.2 ≤ 1 := Iff.rfl

private lemma antiCoordEqProb_cross_mul {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M) :
    antiCoordEqProb M * (M 1 0 - M 0 0) = (1 - antiCoordEqProb M) * (M 0 1 - M 1 1) := by
  obtain ⟨hac, hdb⟩ := isAntiCoordMatrix_iff.mp hM
  rw [antiCoordEqProb_def]; field_simp [(by linarith : M 1 0 - M 0 0 + M 0 1 - M 1 1 ≠ 0)]; ring

private lemma dualMatrix_bound_eta {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M) :
    4 * antiCoordEqProb (dualMatrix M) /
      ((1 - antiCoordEqProb (dualMatrix M)) ^ 2 * (dualMatrix M 0 1 - dualMatrix M 1 1)) =
      4 / (antiCoordEqProb M * (M 0 1 - M 1 1)) := by
  obtain ⟨hac, hdb⟩ := isAntiCoordMatrix_iff.mp hM
  have hp := antiCoordEqProb_mem_Ioo hM
  have hcross := antiCoordEqProb_cross_mul hM
  rw [antiCoordEqProb_dualMatrix hM, dualMatrix_apply, dualMatrix_apply]
  simp only [show (1 - 0 : Fin 2) = 1 by decide, show (1 - 1 : Fin 2) = 0 by decide,
    sub_sub_cancel]
  field_simp [hp.1.ne', (by linarith : M 0 1 - M 1 1 ≠ 0), (by linarith : M 1 0 - M 0 0 ≠ 0)]
  nlinarith [hcross]

private lemma dualMatrix_bound_xi {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M) :
    4 / (antiCoordEqProb (dualMatrix M) * (dualMatrix M 0 1 - dualMatrix M 1 1)) =
      4 * antiCoordEqProb M / ((1 - antiCoordEqProb M) ^ 2 * (M 0 1 - M 1 1)) := by
  obtain ⟨hac, hdb⟩ := isAntiCoordMatrix_iff.mp hM
  have hp := antiCoordEqProb_mem_Ioo hM
  have hcross := antiCoordEqProb_cross_mul hM
  rw [antiCoordEqProb_dualMatrix hM, dualMatrix_apply, dualMatrix_apply]
  simp only [show (1 - 0 : Fin 2) = 1 by decide, show (1 - 1 : Fin 2) = 0 by decide]
  field_simp [(by linarith [hp.2] : 1 - antiCoordEqProb M ≠ 0),
    (by linarith : M 0 1 - M 1 1 ≠ 0), (by linarith : M 1 0 - M 0 0 ≠ 0)]
  nlinarith [hcross]

/-- Parameter-domain duality under strategy swap `dualMatrix`:
$(\eta, \xi, \delta) \in \Delta_{\widetilde{p}}$ iff $(\xi, \eta, \delta) \in \Delta_p$. -/
theorem perturbedPpiDelta_dualMatrix_iff {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (η ξ δ : ℝ) :
    (η, ξ, δ) ∈ perturbedPpiDelta (dualMatrix M) ↔ (ξ, η, δ) ∈ perturbedPpiDelta M := by
  simp only [mem_perturbedPpiDelta_iff, dualMatrix_bound_eta hM, dualMatrix_bound_xi hM]; tauto

end PerturbedPpiProtocol

/-! ### Section 5 (Part 3): Extremal map and interval self-maps for $p \in (0, 1/2]$ -/

section MaximalAndIntervalMap

private noncomputable def ppiMaxBranch (c x p : ℝ) : ℝ :=
  x + c * (x * x * x - (p + 1) * (x * x) + p * x)

private lemma hasDerivAt_ppiMaxBranch (c p x : ℝ) :
    HasDerivAt (fun t ↦ ppiMaxBranch c t p)
      (1 + c * (3 * x ^ 2 - 2 * (p + 1) * x + p)) x := by
  have hx := hasDerivAt_id x; have hx2 := hx.mul hx
  have hpoly := ((hx2.mul hx).sub (hx2.const_mul (p + 1))).add (hx.const_mul p)
  convert hx.add (hpoly.const_mul c) using 1
  · ext t; simp only [ppiMaxBranch, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, id_eq]
  · simp only [Pi.mul_apply, id_eq]; ring

private lemma ppiMax_left_eq {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    {δ x : ℝ} (hx : x ≤ antiCoordEqProb M) :
    let p := antiCoordEqProb M
    let η := 4 * p / ((1 - p) ^ 2 * (M 0 1 - M 1 1))
    let ξ := 4 / (p * (M 0 1 - M 1 1))
    imitUpdateMap (perturbedPpiRate M η ξ) δ x = ppiMaxBranch (4 * δ / p ^ 2) x p := by
  obtain ⟨_, hdb⟩ := isAntiCoordMatrix_iff.mp hM; have hp := antiCoordEqProb_mem_Ioo hM
  dsimp only; rw [imitUpdateMap_perturbedPpiRate_eq hM]; dsimp only [ppiMaxBranch]
  split_ifs with hlt
  · field_simp [(by linarith : M 0 1 - M 1 1 ≠ 0), hp.1.ne']; ring
  · rw [le_antisymm hx (not_lt.mp hlt)]; ring

private lemma ppiMax_right_eq {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    {δ x : ℝ} (hx : antiCoordEqProb M ≤ x) :
    let p := antiCoordEqProb M
    let η := 4 * p / ((1 - p) ^ 2 * (M 0 1 - M 1 1))
    let ξ := 4 / (p * (M 0 1 - M 1 1))
    imitUpdateMap (perturbedPpiRate M η ξ) δ x = ppiMaxBranch (4 * δ / (1 - p) ^ 2) x p := by
  obtain ⟨_, hdb⟩ := isAntiCoordMatrix_iff.mp hM; have hp := antiCoordEqProb_mem_Ioo hM
  dsimp only; rw [imitUpdateMap_perturbedPpiRate_eq hM]; dsimp only [ppiMaxBranch]
  split_ifs with hlt
  · exact absurd hx hlt.not_ge
  · field_simp [(by linarith : M 0 1 - M 1 1 ≠ 0), hp.1.ne',
      (by linarith [hp.2] : 1 - antiCoordEqProb M ≠ 0)]; ring

/-- **Extremal perturbed PPI map**: for an anti-coordination matrix $M$ with interior Nash
equilibrium $p \in (0, 1/2]$ and maximal multipliers
$\eta = \frac{4p}{(1-p)^2 (M_{01} - M_{11})}$, $\xi = \frac{4}{p(M_{01} - M_{11})}$ at $\delta = 1$,
`imitUpdateMap (perturbedPpiRate M η ξ) 1` maps $[0, 1]$ continuously onto $[0, 1]$, attains local
max $1$ at $p/2$ and local min $0$ at $(p+1)/2$, is strictly decreasing on $[p/2, (p+1)/2]$ when
$1/5 \le p$, and has an interior local max at $(p+1)/6 \in (p, (p+1)/2)$ when $p < 1/5$. -/
theorem perturbedPpiMax_properties {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (hp : antiCoordEqProb M ∈ Ioc (0 : ℝ) (1 / 2)) :
    let p := antiCoordEqProb M
    let η := 4 * p / ((1 - p) ^ 2 * (M 0 1 - M 1 1))
    let ξ := 4 / (p * (M 0 1 - M 1 1))
    let F_max := imitUpdateMap (perturbedPpiRate M η ξ) 1
    F_max '' Icc 0 1 = Icc 0 1 ∧ ContinuousOn F_max (Icc 0 1) ∧
    StrictMonoOn F_max (Icc 0 (p / 2)) ∧ StrictAntiOn F_max (Icc (p / 2) p) ∧
    IsLocalMax F_max (p / 2) ∧ F_max (p / 2) = 1 ∧
    IsLocalMin F_max ((p + 1) / 2) ∧ StrictMonoOn F_max (Icc ((p + 1) / 2) 1) ∧
    F_max ((p + 1) / 2) = 0 ∧
    (1 / 5 ≤ p → StrictAntiOn F_max (Icc (p / 2) ((p + 1) / 2))) ∧
    (p < 1 / 5 → p < (p + 1) / 6 ∧ (p + 1) / 6 < (p + 1) / 2 ∧
      StrictMonoOn F_max (Icc p ((p + 1) / 6)) ∧
      StrictAntiOn F_max (Icc ((p + 1) / 6) ((p + 1) / 2)) ∧
      IsLocalMax F_max ((p + 1) / 6)) := by
  intro p η ξ F_max
  obtain ⟨_, hdb⟩ := isAntiCoordMatrix_iff.mp hM
  have hp_pos : 0 < p := hp.1; have hp_le_half : p ≤ 1 / 2 := hp.2
  have h1p_pos : 0 < 1 - p := by linarith
  have hbd_pos : 0 < M 0 1 - M 1 1 := sub_pos.mpr hdb
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hξ_pos : 0 < ξ := by dsimp only [ξ]; positivity
  have hcont : ContinuousOn F_max (Icc 0 1) :=
    continuousOn_imitUpdateMap_Icc (isImitativeProtocol_perturbedPpiRate M hη_pos hξ_pos) 1
  have hF_left : ∀ x : ℝ, x ≤ p → F_max x = ppiMaxBranch (4 * 1 / p ^ 2) x p := fun x hx ↦ by
    dsimp only [F_max, η, ξ, p]; exact ppiMax_left_eq hM hx
  have hF_right : ∀ x : ℝ, p ≤ x → F_max x = ppiMaxBranch (4 * 1 / (1 - p) ^ 2) x p :=
    fun x hx ↦ by dsimp only [F_max, η, ξ, p]; exact ppiMax_right_eq hM hx
  let dL : ℝ → ℝ := fun x ↦ 12 * (x - p / 2) * (x - (p + 4) / 6) / p ^ 2
  let dR : ℝ → ℝ := fun x ↦ 12 * (x - (p + 1) / 6) * (x - (p + 1) / 2) / (1 - p) ^ 2
  have hdL : ∀ x : ℝ, HasDerivAt (fun t ↦ ppiMaxBranch (4 * 1 / p ^ 2) t p) (dL x) x := fun x ↦ by
    convert hasDerivAt_ppiMaxBranch (4 * 1 / p ^ 2) p x using 1
    dsimp only [dL]; field_simp [hp_pos.ne']; ring
  have hdR : ∀ x : ℝ, HasDerivAt (fun t ↦ ppiMaxBranch (4 * 1 / (1 - p) ^ 2) t p) (dR x) x :=
    fun x ↦ by
      convert hasDerivAt_ppiMaxBranch (4 * 1 / (1 - p) ^ 2) p x using 1
      dsimp only [dR]; field_simp [h1p_pos.ne']; ring
  have hmono_L1 : StrictMonoOn F_max (Icc 0 (p / 2)) :=
    strictMonoOn_Icc_of_hasDerivAt_pos (hcont.mono (Icc_subset_Icc le_rfl (by linarith)))
      (fun x hx ↦ hF_left x (by linarith [hx.2])) (fun x _ ↦ hdL x) fun x hx ↦
      div_pos (mul_pos_of_neg_of_neg (by nlinarith [hx.2]) (by linarith [hx.2, hp_le_half]))
        (sq_pos_of_pos hp_pos)
  have hanti_L2 : StrictAntiOn F_max (Icc (p / 2) p) :=
    strictAntiOn_Icc_of_hasDerivAt_neg (hcont.mono (Icc_subset_Icc (by linarith) (by linarith)))
      (fun x hx ↦ hF_left x hx.2.le) (fun x _ ↦ hdL x) fun x hx ↦ div_neg_of_neg_of_pos
        (mul_neg_of_pos_of_neg (by nlinarith [hx.1]) (by linarith [hx.2, hp_le_half]))
        (sq_pos_of_pos hp_pos)
  have hlmax_zl : IsLocalMax F_max (p / 2) :=
    isLocalMax_of_strictMonoOn_strictAntiOn (by linarith) (by linarith) hmono_L1 hanti_L2
  have hF_zl : F_max (p / 2) = 1 := by
    rw [hF_left (p / 2) (by linarith), ppiMaxBranch]; field_simp [hp_pos.ne']; ring
  have hmono_R2 : StrictMonoOn F_max (Icc ((p + 1) / 2) 1) :=
    strictMonoOn_Icc_of_hasDerivAt_pos (hcont.mono (Icc_subset_Icc (by linarith) le_rfl))
      (fun x hx ↦ hF_right x (by linarith [hx.1])) (fun x _ ↦ hdR x) fun x hx ↦
      div_pos (mul_pos (by nlinarith [hx.1, hp_pos]) (by linarith [hx.1])) (sq_pos_of_pos h1p_pos)
  have hF_zr : F_max ((p + 1) / 2) = 0 := by
    rw [hF_right ((p + 1) / 2) (by linarith), ppiMaxBranch]; field_simp [h1p_pos.ne']; ring
  have hcase1 : 1 / 5 ≤ p → StrictAntiOn F_max (Icc (p / 2) ((p + 1) / 2)) := fun hp15 ↦
    strictAntiOn_Icc_trans hanti_L2 <|
      strictAntiOn_Icc_of_hasDerivAt_neg (hcont.mono (Icc_subset_Icc hp_pos.le (by linarith)))
        (fun x hx ↦ hF_right x hx.1.le) (fun x _ ↦ hdR x) fun x hx ↦ div_neg_of_neg_of_pos
          (mul_neg_of_pos_of_neg (by nlinarith [hx.1, hp15]) (by linarith [hx.2]))
          (sq_pos_of_pos h1p_pos)
  have hcase2 : p < 1 / 5 → p < (p + 1) / 6 ∧ (p + 1) / 6 < (p + 1) / 2 ∧
      StrictMonoOn F_max (Icc p ((p + 1) / 6)) ∧
      StrictAntiOn F_max (Icc ((p + 1) / 6) ((p + 1) / 2)) ∧ IsLocalMax F_max ((p + 1) / 6) := by
    intro hp15
    have hpxp : p < (p + 1) / 6 := by linarith
    have hxpr : (p + 1) / 6 < (p + 1) / 2 := by linarith
    have hmono_xp : StrictMonoOn F_max (Icc p ((p + 1) / 6)) :=
      strictMonoOn_Icc_of_hasDerivAt_pos (hcont.mono (Icc_subset_Icc hp_pos.le (by linarith)))
        (fun x hx ↦ hF_right x hx.1.le) (fun x _ ↦ hdR x) fun x hx ↦
        div_pos (mul_pos_of_neg_of_neg (by nlinarith [hx.2]) (by linarith [hx.2]))
          (sq_pos_of_pos h1p_pos)
    have hanti_xp : StrictAntiOn F_max (Icc ((p + 1) / 6) ((p + 1) / 2)) :=
      strictAntiOn_Icc_of_hasDerivAt_neg (hcont.mono (Icc_subset_Icc (by linarith) (by linarith)))
        (fun x hx ↦ hF_right x (hpxp.le.trans hx.1.le)) (fun x _ ↦ hdR x) fun x hx ↦
        div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by nlinarith [hx.1]) (by linarith [hx.2]))
          (sq_pos_of_pos h1p_pos)
    exact ⟨hpxp, hxpr, hmono_xp, hanti_xp,
      isLocalMax_of_strictMonoOn_strictAntiOn hpxp hxpr hmono_xp hanti_xp⟩
  have hlmin_zr : IsLocalMin F_max ((p + 1) / 2) := (le_or_gt (1 / 5 : ℝ) p).elim
    (fun h ↦ isLocalMin_of_strictAntiOn_strictMonoOn (by linarith) (by linarith) (hcase1 h)
      hmono_R2)
    (fun h ↦ let ⟨_, hxpr, _, ha, _⟩ := hcase2 h
      isLocalMin_of_strictAntiOn_strictMonoOn hxpr (by linarith) ha hmono_R2)
  have himg : F_max '' Icc 0 1 = Icc 0 1 := by
    have hmaps : MapsTo F_max (Icc 0 1) (Icc 0 1) := fun x hx ↦ by
      rcases le_total x p with hxp | hpx
      · have hfac : x * x * x - (p + 1) * (x * x) + p * x = x * (1 - x) * (p - x) := by ring
        have hrem := mul_nonneg (by positivity : 0 ≤ 4 * 1 / p ^ 2)
          (mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (sub_nonneg.mpr hxp))
        refine ⟨by rw [hF_left x hxp, ppiMaxBranch, hfac]; linarith [hx.1, hrem], ?_⟩
        rw [← hF_zl]; exact (le_total x (p / 2)).elim
          (fun h ↦ hmono_L1.monotoneOn ⟨hx.1, h⟩ ⟨by linarith, le_rfl⟩ h)
          (fun h ↦ hanti_L2.antitoneOn ⟨le_rfl, by linarith⟩ ⟨h, hxp⟩ h)
      · have hfac : x * x * x - (p + 1) * (x * x) + p * x = -(x * (1 - x) * (x - p)) := by ring
        have hrem := mul_nonneg (by positivity : 0 ≤ 4 * 1 / (1 - p) ^ 2)
          (mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (sub_nonneg.mpr hpx))
        refine ⟨?_, by rw [hF_right x hpx, ppiMaxBranch, hfac]; linarith [hx.2, hrem]⟩
        rcases le_total ((p + 1) / 2) x with hzx | hxz
        · rw [← hF_zr]; exact hmono_R2.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hzx, hx.2⟩ hzx
        · rcases le_or_gt (1 / 5 : ℝ) p with hp15 | hp15
          · rw [← hF_zr]
            exact (hcase1 hp15).antitoneOn ⟨by linarith, hxz⟩ ⟨by linarith, le_rfl⟩ hxz
          · obtain ⟨_, _, hmono_xp, hanti_xp, _⟩ := hcase2 hp15
            rcases le_total x ((p + 1) / 6) with hxxp | hxpx
            · have h0p : 0 ≤ F_max p := by
                rw [hF_right p le_rfl, ppiMaxBranch]
                linarith [show p * p * p - (p + 1) * (p * p) + p * p = 0 by ring]
              exact h0p.trans (hmono_xp.monotoneOn ⟨le_rfl, by linarith⟩ ⟨hpx, hxxp⟩ hpx)
            · rw [← hF_zr]; exact hanti_xp.antitoneOn ⟨hxpx, hxz⟩ ⟨by linarith, le_rfl⟩ hxz
    have hiv := intermediate_value_Icc zero_le_one hcont
    rw [show F_max 0 = 0 by rw [hF_left 0 hp_pos.le, ppiMaxBranch]; ring,
      show F_max 1 = 1 by rw [hF_right 1 (by linarith), ppiMaxBranch]; ring] at hiv
    exact Subset.antisymm (mapsTo_iff_image_subset.mp hmaps) hiv
  exact ⟨himg, hcont, hmono_L1, hanti_L2, hlmax_zl, hF_zl, hlmin_zr, hmono_R2, hF_zr,
    hcase1, hcase2⟩

/-- **Perturbed PPI interval self-map**: for any $2 \times 2$ anti-coordination matrix $M$ with
$p \in (0, 1/2]$ and any $(\eta, \xi, \delta) \in \Delta_p$, the map
`imitUpdateMap (perturbedPpiRate M η ξ) δ` maps $[0, 1]$ continuously onto $[0, 1]$. -/
theorem perturbedPpi_interval_map {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (hp : antiCoordEqProb M ∈ Ioc (0 : ℝ) (1 / 2)) {η ξ δ : ℝ}
    (ht : (η, ξ, δ) ∈ perturbedPpiDelta M) :
    imitUpdateMap (perturbedPpiRate M η ξ) δ '' Icc 0 1 = Icc 0 1 ∧
    MapsTo (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) (Icc 0 1) ∧
    ContinuousOn (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) := by
  rw [mem_perturbedPpiDelta_iff] at ht; dsimp only at ht
  obtain ⟨hη_pos, hη_le, hξ_pos, hξ_le, hδ_pos, hδ_le⟩ := ht
  obtain ⟨himg_max, _, _⟩ := perturbedPpiMax_properties hM hp
  set p := antiCoordEqProb M; set bd := M 0 1 - M 1 1
  set η_max := 4 * p / ((1 - p) ^ 2 * bd); set ξ_max := 4 / (p * bd)
  have hK : 0 < bd / p := div_pos (sub_pos.mpr (isAntiCoordMatrix_iff.mp hM).2) hp.1
  have hmaps : MapsTo (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) (Icc 0 1) := by
    intro x hx
    have hFmax_mem : imitUpdateMap (perturbedPpiRate M η_max ξ_max) 1 x ∈ Icc (0 : ℝ) 1 := by
      rw [← himg_max]; exact mem_image_of_mem _ hx
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    rw [imitUpdateMap_perturbedPpiRate_eq hM] at hFmax_mem ⊢
    rcases lt_or_ge x p with hlt | hge
    · have hlt' : x < antiCoordEqProb M := hlt; simp only [hlt', ↓reduceIte] at hFmax_mem ⊢
      have hfac := mul_nonneg (mul_nonneg (mul_nonneg hx.1 hK.le) h1x) (sub_nonneg.mpr hlt.le)
      have h1 := mul_nonneg (mul_nonneg hδ_pos.le hξ_pos.le) hfac
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul hδ_le hξ_le hξ_pos.le zero_le_one) hfac
      rw [show x * (1 + δ * ξ * (bd / p) * (1 - x) * (p - x)) =
        x + δ * ξ * (x * (bd / p) * (1 - x) * (p - x)) by ring]
      rw [show x * (1 + 1 * ξ_max * ((M 0 1 - M 1 1) / antiCoordEqProb M) * (1 - x) *
        (antiCoordEqProb M - x)) = x + 1 * ξ_max * (x * (bd / p) * (1 - x) * (p - x)) by ring]
        at hFmax_mem
      exact ⟨by linarith [hx.1], by linarith [hFmax_mem.2]⟩
    · have hge' : ¬ x < antiCoordEqProb M := not_lt.mpr hge
      simp only [hge', ↓reduceIte] at hFmax_mem ⊢
      have hfac := mul_nonneg (mul_nonneg (mul_nonneg hx.1 hK.le) h1x) (sub_nonneg.mpr hge)
      have h1 := mul_nonneg (mul_nonneg hδ_pos.le hη_pos.le) hfac
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul hδ_le hη_le hη_pos.le zero_le_one) hfac
      rw [show x * (1 - δ * η * (bd / p) * (1 - x) * (x - p)) =
        x - δ * η * (x * (bd / p) * (1 - x) * (x - p)) by ring]
      rw [show x * (1 - 1 * η_max * ((M 0 1 - M 1 1) / antiCoordEqProb M) * (1 - x) *
        (x - antiCoordEqProb M)) = x - 1 * η_max * (x * (bd / p) * (1 - x) * (x - p)) by ring]
        at hFmax_mem
      exact ⟨by linarith [hFmax_mem.1], by linarith [hx.2]⟩
  have hcont :=
    continuousOn_imitUpdateMap_Icc (isImitativeProtocol_perturbedPpiRate M hη_pos hξ_pos) δ
  have hiv := intermediate_value_Icc zero_le_one hcont
  rw [show imitUpdateMap (perturbedPpiRate M η ξ) δ 0 = 0 by rw [imitUpdateMap_def]; simp,
    show imitUpdateMap (perturbedPpiRate M η ξ) δ 1 = 1 by rw [imitUpdateMap_def]; simp] at hiv
  exact ⟨Subset.antisymm (mapsTo_iff_image_subset.mp hmaps) hiv, hmaps, hcont⟩

end MaximalAndIntervalMap

/-! ### Section 5 (Part 4): Proposition for $p \in (0, 1/2)$ and $p \in (0, 1/2]$ -/

section StepTwoChaos

/-- Explicit step-size threshold $\delta_p = \max\left(\frac{1}{p+1},
\frac{1}{8}\left(p + 3 + \sqrt{\frac{-p^3 - 4p^2 - 13p + 34}{2 - p}}\right)\right)$. -/
noncomputable def perturbedPpiThresholdLtHalf (p : ℝ) : ℝ :=
  max (1 / (p + 1)) ((p + 3 + Real.sqrt ((-p ^ 3 - 4 * p ^ 2 - 13 * p + 34) / (2 - p))) / 8)

/-- Definitional equality for `GameTheory.perturbedPpiThresholdLtHalf`. -/
theorem perturbedPpiThresholdLtHalf_def (p : ℝ) :
    perturbedPpiThresholdLtHalf p =
      max (1 / (p + 1)) ((p + 3 + Real.sqrt ((-p ^ 3 - 4 * p ^ 2 - 13 * p + 34) / (2 - p))) / 8) :=
  rfl

private lemma threshold_discriminant_props {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    let D := (-p ^ 3 - 4 * p ^ 2 - 13 * p + 34) / (2 - p)
    0 < D ∧ D < (5 - p) ^ 2 ∧
    ∀ δ : ℝ, (8 * δ - (p + 3)) ^ 2 - D =
      16 * (4 * δ ^ 2 - (p + 3) * δ - (1 - p) / (2 - p)) := by
  have hp_pos : 0 < p := hp.1; have h2p : 0 < 2 - p := by linarith [hp.2]
  have h1p : 0 < 1 - p := by linarith [hp.2]
  let D := (-p ^ 3 - 4 * p ^ 2 - 13 * p + 34) / (2 - p)
  have hD_eq : D = (p + 3) ^ 2 + 16 * (1 - p) / (2 - p) := by
    dsimp only [D]; field_simp [h2p.ne']; ring
  have hdiff : (5 - p) ^ 2 - D = 16 * (1 - p) ^ 2 / (2 - p) := by
    dsimp only [D]; field_simp [h2p.ne']; ring
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  have hdiff_pos : 0 < 16 * (1 - p) ^ 2 / (2 - p) := by positivity
  exact ⟨hD_pos, by change D < (5 - p) ^ 2; linarith, fun δ ↦ by field_simp [h2p.ne']; ring⟩

/-- For every $p \in (0, 1)$, the threshold `perturbedPpiThresholdLtHalf p` lies strictly in
$(0, 1)$. -/
theorem perturbedPpiThresholdLtHalf_mem_Ioo {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    perturbedPpiThresholdLtHalf p ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hD_pos, hD_lt, _⟩ := threshold_discriminant_props hp
  have hsqrt_lt : Real.sqrt ((-p ^ 3 - 4 * p ^ 2 - 13 * p + 34) / (2 - p)) < 5 - p := by
    simpa [Real.sqrt_sq (by linarith [hp.2] : 0 ≤ 5 - p)] using Real.sqrt_lt_sqrt hD_pos.le hD_lt
  rw [perturbedPpiThresholdLtHalf_def]
  exact ⟨lt_of_lt_of_le (div_pos zero_lt_one (by linarith [hp.1])) (le_max_left _ _),
    max_lt ((div_lt_one (by linarith [hp.1])).mpr (by linarith [hp.1])) (by linarith)⟩

private lemma ppiMax_one_sub_right {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    {δ y : ℝ} (hy : antiCoordEqProb M ≤ y) :
    let p := antiCoordEqProb M
    let η := 4 * p / ((1 - p) ^ 2 * (M 0 1 - M 1 1))
    let ξ := 4 / (p * (M 0 1 - M 1 1))
    1 - imitUpdateMap (perturbedPpiRate M η ξ) δ y =
      (1 - y) * (1 + 4 * δ / (1 - p) ^ 2 * y * (y - p)) := by
  have hp := antiCoordEqProb_mem_Ioo hM
  dsimp only; rw [ppiMax_right_eq hM hy, ppiMaxBranch]
  field_simp [(by linarith [hp.2] : 1 - antiCoordEqProb M ≠ 0)]; ring

/-- For any $2 \times 2$ anti-coordination matrix $M$ with $p \in (0, 1/2]$ and maximal
multipliers, every $\delta \in (\mathrm{perturbedPpiThresholdLtHalf}(p), 1]$ yields a continuous
interval self-map of $[0, 1]$ with periodic orbits of every minimal period $n \ge 1$, Li--Yorke
chaos on $[0, 1]$, and topological entropy at least $(\log 2) / 3$. -/
theorem prop_perturbedPPI_chaos_of_le_half {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (hp : antiCoordEqProb M ∈ Ioc (0 : ℝ) (1 / 2)) :
    let p := antiCoordEqProb M
    let η := 4 * p / ((1 - p) ^ 2 * (M 0 1 - M 1 1))
    let ξ := 4 / (p * (M 0 1 - M 1 1))
    ∀ δ ∈ Ioc (perturbedPpiThresholdLtHalf p) 1,
      MapsTo (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) (Icc 0 1) ∧
      ContinuousOn (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) ∧
      (∀ n : ℕ, 1 ≤ n →
        ∃ z ∈ Icc (0 : ℝ) 1,
          Function.minimalPeriod (imitUpdateMap (perturbedPpiRate M η ξ) δ) z = n) ∧
      _root_.Dynamics.IsLiYorkeChaoticOn (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) ∧
      ((Real.log 2 / 3 : ℝ) : EReal) ≤
        _root_.Dynamics.coverEntropy (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) := by
  intro p η ξ δ hδ
  have hp_pos : 0 < p := hp.1; have hp01 : p ∈ Ioo (0 : ℝ) 1 := ⟨hp.1, hp.2.trans_lt (by norm_num)⟩
  have hδ_pos : 0 < δ := (perturbedPpiThresholdLtHalf_mem_Ioo hp01).1.trans hδ.1
  have h1p_pos : 0 < 1 - p := by linarith [hp.2]
  have hbd_pos : 0 < M 0 1 - M 1 1 := sub_pos.mpr (isAntiCoordMatrix_iff.mp hM).2
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hξ_pos : 0 < ξ := by dsimp only [ξ]; positivity
  obtain ⟨_, hmaps, hcont⟩ := perturbedPpi_interval_map hM hp
    ((mem_perturbedPpiDelta_iff).mpr ⟨hη_pos, le_rfl, hξ_pos, le_rfl, hδ_pos, hδ.2⟩)
  let F := imitUpdateMap (perturbedPpiRate M η ξ) δ
  let z_l : ℝ := p / 2; let z_r : ℝ := (p + 1) / 2
  have hδ_1 : 1 / (p + 1) < δ := lt_of_le_of_lt (le_max_left _ _) hδ.1
  have hδ_2 : 1 / (2 - p) < δ :=
    ((div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith [hp.2]))).trans_lt hδ_1
  have hδ_3 : (p + 3 + Real.sqrt ((-p ^ 3 - 4 * p ^ 2 - 13 * p + 34) / (2 - p))) / 8 < δ :=
    lt_of_le_of_lt (le_max_right _ _) hδ.1
  have hFz_r : F z_r < z_l := by
    have hval : F z_r = (p + 1) / 2 * (1 - δ) := by
      dsimp only [F, η, ξ, p, z_r]; rw [ppiMax_right_eq hM (by linarith [hp.2]), ppiMaxBranch]
      field_simp [(by linarith [hp.2] : 1 - antiCoordEqProb M ≠ 0)]; ring
    have hsub_eq : (p + 1) / 2 * (1 - 1 / (p + 1)) = z_l := by
      dsimp only [z_l]; field_simp [(by linarith : p + 1 ≠ 0)]; ring
    linarith [mul_lt_mul_of_pos_left (by linarith : 1 - δ < 1 - 1 / (p + 1))
      (by linarith : 0 < (p + 1) / 2)]
  have hFz_l_val : F z_l = p / 2 + δ * (1 - p / 2) := by
    dsimp only [F, η, ξ, p, z_l]; rw [ppiMax_left_eq hM (by linarith), ppiMaxBranch]
    field_simp [hp.1.ne']; ring
  have hFz_l : z_r < F z_l := by
    have hmul : 1 / (2 - p) * (1 - p / 2) = 1 / 2 := by
      field_simp [(by linarith [hp.2] : 2 - p ≠ 0)]
    have hlt := mul_lt_mul_of_pos_right hδ_2 (by linarith [hp.2] : 0 < 1 - p / 2)
    dsimp only [z_r]; linarith [hFz_l_val]
  have hFz_l_mem : F z_l ∈ Icc p 1 := ⟨by dsimp only [z_r] at hFz_l; linarith [hp.2],
    (hmaps ⟨by dsimp only [z_l]; linarith, by dsimp only [z_l]; linarith [hp.2]⟩).2⟩
  have hF2_gt : z_r < F^[2] z_l := by
    set y := F z_l
    have hy1_eq : 1 - F y = (1 - y) * (1 + 4 * δ / (1 - p) ^ 2 * y * (y - p)) := by
      dsimp only [F, η, ξ, p]; exact ppiMax_one_sub_right hM hFz_l_mem.1
    have hy_prod_le : y * (y - p) ≤ 1 - p := by
      nlinarith [hp.1.le.trans hFz_l_mem.1, hFz_l_mem.2, sub_nonneg.mpr hFz_l_mem.1]
    have h1 := mul_le_mul_of_nonneg_left hy_prod_le (by positivity : 0 ≤ 4 * δ / (1 - p) ^ 2)
    have h2 : 4 * δ / (1 - p) ^ 2 * (1 - p) = 4 * δ / (1 - p) := by field_simp [h1p_pos.ne']
    have hcoeff_le : 1 + 4 * δ / (1 - p) ^ 2 * y * (y - p) ≤ 1 + 4 * δ / (1 - p) := by linarith
    have hbound : 1 - F y ≤ (1 + 4 * δ / (1 - p)) * (1 - y) := by
      rw [hy1_eq]; linarith [mul_le_mul_of_nonneg_left hcoeff_le (sub_nonneg.mpr hFz_l_mem.2)]
    obtain ⟨hD_pos, _, hD_id⟩ := threshold_discriminant_props hp01
    have hsq : (-p ^ 3 - 4 * p ^ 2 - 13 * p + 34) / (2 - p) < (8 * δ - (p + 3)) ^ 2 := by
      simpa [Real.sq_sqrt hD_pos.le] using sq_lt_sq'
        (by linarith [Real.sqrt_nonneg ((-p ^ 3 - 4 * p ^ 2 - 13 * p + 34) / (2 - p))])
        (by linarith : Real.sqrt ((-p ^ 3 - 4 * p ^ 2 - 13 * p + 34) / (2 - p)) < 8 * δ - (p + 3))
    have hquad_pos : 0 < 4 * δ ^ 2 - (p + 3) * δ - (1 - p) / (2 - p) := by linarith [hD_id δ]
    have h2p_pos : 0 < 2 - p := by linarith [hp.2]
    have hgap : (1 - p) / 2 - (1 + 4 * δ / (1 - p)) * (1 - y) =
        (2 - p) / (2 * (1 - p)) * (4 * δ ^ 2 - (p + 3) * δ - (1 - p) / (2 - p)) := by
      rw [hFz_l_val]; field_simp [h1p_pos.ne', h2p_pos.ne']; ring
    have hpos_gap := hgap ▸ mul_pos (div_pos h2p_pos (by linarith)) hquad_pos
    have h1zr : 1 - z_r = (1 - p) / 2 := by dsimp only [z_r]; ring
    change z_r < F y; linarith
  obtain ⟨hper, hchaos, hent⟩ := Dynamics.chaos_and_all_periods_of_chaos_cond hcont hmaps
    (by dsimp only [z_l]; linarith) (by dsimp only [z_l, z_r]; linarith)
    (by dsimp only [z_r]; linarith [hp.2]) hF2_gt (Or.inl ⟨hFz_r, hFz_l⟩)
  exact ⟨hmaps, hcont, hper, hchaos, hent⟩

/-- For any $2 \times 2$ anti-coordination matrix $M$ with $p \in (0, 1/2)$ and maximal
multipliers, there exists $\delta_p \in (0, 1)$ such that every $\delta \in (\delta_p, 1]$ yields a
continuous self-map of $[0, 1]$ with all minimal periods $n \ge 1$, Li--Yorke chaos on $[0, 1]$,
and topological entropy at least $(\log 2) / 3$. -/
theorem prop_perturbedPPI_chaos_lt_half {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (hp : antiCoordEqProb M ∈ Ioo (0 : ℝ) (1 / 2)) :
    let p := antiCoordEqProb M
    let η := 4 * p / ((1 - p) ^ 2 * (M 0 1 - M 1 1))
    let ξ := 4 / (p * (M 0 1 - M 1 1))
    ∃ δ_p ∈ Ioo (0 : ℝ) 1, ∀ δ ∈ Ioc δ_p 1,
      MapsTo (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) (Icc 0 1) ∧
      ContinuousOn (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) ∧
      (∀ n : ℕ, 1 ≤ n →
        ∃ z ∈ Icc (0 : ℝ) 1,
          Function.minimalPeriod (imitUpdateMap (perturbedPpiRate M η ξ) δ) z = n) ∧
      _root_.Dynamics.IsLiYorkeChaoticOn (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) ∧
      ((Real.log 2 / 3 : ℝ) : EReal) ≤
        _root_.Dynamics.coverEntropy (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) :=
  ⟨perturbedPpiThresholdLtHalf (antiCoordEqProb M),
    perturbedPpiThresholdLtHalf_mem_Ioo ⟨hp.1, hp.2.trans (by norm_num)⟩,
    prop_perturbedPPI_chaos_of_le_half hM ⟨hp.1, hp.2.le⟩⟩

end StepTwoChaos

/-! ### Section 5 (Part 5): Dual regime $p \in (1/2, 1)$ and general existence theorem -/

section DualRegimeAndMainTheorem

/-- Dual-regime perturbed PPI update map with swapped multipliers $(\xi, \eta)$ matching games
with interior Nash equilibrium $\widetilde{p} \in (1/2, 1)$. -/
noncomputable def perturbedPpiDualMap (M : Matrix (Fin 2) (Fin 2) ℝ) (η ξ δ x : ℝ) : ℝ :=
  let p := antiCoordEqProb M
  let bd := M 0 1 - M 1 1
  if x < p then x * (1 + δ * η * (bd / p) * (1 - x) * (p - x))
  else x * (1 - δ * ξ * (bd / p) * (1 - x) * (x - p))

/-- Definitional equality for `GameTheory.perturbedPpiDualMap`. -/
theorem perturbedPpiDualMap_def (M : Matrix (Fin 2) (Fin 2) ℝ) (η ξ δ x : ℝ) :
    perturbedPpiDualMap M η ξ δ x =
      let p := antiCoordEqProb M
      let bd := M 0 1 - M 1 1
      if x < p then x * (1 + δ * η * (bd / p) * (1 - x) * (p - x))
      else x * (1 - δ * ξ * (bd / p) * (1 - x) * (x - p)) := rfl

/-- Evaluation of `GameTheory.perturbedPpiDualMap` at $x = 0$. -/
@[simp]
theorem perturbedPpiDualMap_zero (M : Matrix (Fin 2) (Fin 2) ℝ) (η ξ δ : ℝ) :
    perturbedPpiDualMap M η ξ δ 0 = 0 := by
  rw [perturbedPpiDualMap_def]; dsimp only; split_ifs <;> rw [zero_mul]

/-- Evaluation of `GameTheory.perturbedPpiDualMap` at $x = 1$. -/
@[simp]
theorem perturbedPpiDualMap_one (M : Matrix (Fin 2) (Fin 2) ℝ) (η ξ δ : ℝ) :
    perturbedPpiDualMap M η ξ δ 1 = 1 := by
  rw [perturbedPpiDualMap_def]; dsimp only; split_ifs <;> ring

/-- Agreement of `perturbedPpiDualMap M η ξ δ` with `imitUpdateMap (perturbedPpiRate M ξ η) δ`
on any anti-coordination matrix $M$. -/
theorem perturbedPpiDualMap_eq_imitUpdateMap {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) (η ξ δ x : ℝ) :
    perturbedPpiDualMap M η ξ δ x = imitUpdateMap (perturbedPpiRate M ξ η) δ x := by
  rw [perturbedPpiDualMap_def, imitUpdateMap_perturbedPpiRate_eq hM]

private lemma imit_perturbedPpiRate_dualMatrix_sym {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) (η ξ x : ℝ) :
    perturbedPpiRate M ξ η 1 0 x - perturbedPpiRate M ξ η 0 1 x =
      perturbedPpiRate (dualMatrix M) η ξ 0 1 (1 - x) -
        perturbedPpiRate (dualMatrix M) η ξ 1 0 (1 - x) := by
  have hp := antiCoordEqProb_mem_Ioo hM
  have hcross := antiCoordEqProb_cross_mul hM
  have hratio : (dualMatrix M 0 1 - dualMatrix M 1 1) / antiCoordEqProb (dualMatrix M) =
      (M 0 1 - M 1 1) / antiCoordEqProb M := by
    rw [antiCoordEqProb_dualMatrix hM, dualMatrix_apply, dualMatrix_apply]
    simp only [show (1 - 0 : Fin 2) = 1 by decide, show (1 - 1 : Fin 2) = 0 by decide]
    field_simp [(by linarith [hp.2] : 1 - antiCoordEqProb M ≠ 0), hp.1.ne']; linarith [hcross]
  rw [perturbedPpiRate_one_zero_eq hM, perturbedPpiRate_zero_one_eq hM,
    perturbedPpiRate_zero_one_eq (isAntiCoordMatrix_dualMatrix hM),
    perturbedPpiRate_one_zero_eq (isAntiCoordMatrix_dualMatrix hM),
    hratio, antiCoordEqProb_dualMatrix hM,
    show 1 - x - (1 - antiCoordEqProb M) = antiCoordEqProb M - x by ring,
    show 1 - antiCoordEqProb M - (1 - x) = x - antiCoordEqProb M by ring]

private lemma exists_simplex_minimalPeriod_of_imitUpdateMap {r : Fin 2 → Fin 2 → ℝ → ℝ} {δ : ℝ}
    (hmaps : MapsTo (imitUpdateMap r δ) (Icc 0 1) (Icc 0 1))
    (hper : ∀ n : ℕ, 1 ≤ n →
      ∃ z ∈ Icc (0 : ℝ) 1, Function.minimalPeriod (imitUpdateMap r δ) z = n) :
    ∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
      Function.minimalPeriod
        (simplexUpdateMap (imitativeSwitchRate r) δ
          (fun x hx ↦ (updateMap_imitativeSwitchRate _ _ x).symm ▸ hmaps hx)) σ = n := by
  intro n hn; obtain ⟨z, hz, hmz⟩ := hper n hn
  let hmaps' : MapsTo (updateMap (imitativeSwitchRate r) δ) (Icc 0 1) (Icc 0 1) :=
    fun x hx ↦ (updateMap_imitativeSwitchRate _ _ x).symm ▸ hmaps hx
  let G := simplexUpdateMap (imitativeSwitchRate r) δ hmaps'
  have hiter : ∀ m : ℕ,
      G^[m] (toSimplex z hz) = toSimplex ((imitUpdateMap r δ)^[m] z) ((hmaps.iterate m) hz) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, show G (toSimplex ((imitUpdateMap r δ)^[m] z)
        ((hmaps.iterate m) hz)) = simplexUpdateMap (imitativeSwitchRate r) δ hmaps' _ from rfl,
        simplexUpdateMap_def, toSimplex_eq_iff, toSimplex_weights_zero,
        updateMap_imitativeSwitchRate]
      exact (Function.iterate_succ_apply' (imitUpdateMap r δ) m z).symm
  refine ⟨toSimplex z hz, (Function.minimalPeriod_eq_minimalPeriod_iff.mpr fun m ↦ ?_).trans hmz⟩
  change G^[m] (toSimplex z hz) = toSimplex z hz ↔ (imitUpdateMap r δ)^[m] z = z
  rw [hiter m, toSimplex_eq_iff]

/-- For any $2 \times 2$ anti-coordination matrix $M$ with $\widetilde{p} \in (1/2, 1)$ and dual
multipliers $\xi = \frac{4\widetilde{p}}{(1 - \widetilde{p})^2 (M_{01} - M_{11})}$,
$\eta = \frac{4}{\widetilde{p}(M_{01} - M_{11})}$, there exists $\delta_{\widetilde{p}} \in (0, 1)$
such that every $\delta \in (\delta_{\widetilde{p}}, 1]$ yields a continuous self-map
`perturbedPpiDualMap M η ξ δ` of $[0, 1]$ with all minimal periods $n \ge 1$, Li--Yorke chaos
on $[0, 1]$, and topological entropy at least $(\log 2) / 3$. -/
theorem prop_perturbedPPI_chaos_gt_half {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (hp : antiCoordEqProb M ∈ Ioo (1 / 2 : ℝ) 1) :
    let p_tilde := antiCoordEqProb M
    let ξ := 4 * p_tilde / ((1 - p_tilde) ^ 2 * (M 0 1 - M 1 1))
    let η := 4 / (p_tilde * (M 0 1 - M 1 1))
    ∃ δ_p ∈ Ioo (0 : ℝ) 1, ∀ δ ∈ Ioc δ_p 1,
      MapsTo (perturbedPpiDualMap M η ξ δ) (Icc 0 1) (Icc 0 1) ∧
      ContinuousOn (perturbedPpiDualMap M η ξ δ) (Icc 0 1) ∧
      (∀ n : ℕ, 1 ≤ n →
        ∃ z ∈ Icc (0 : ℝ) 1, Function.minimalPeriod (perturbedPpiDualMap M η ξ δ) z = n) ∧
      _root_.Dynamics.IsLiYorkeChaoticOn (perturbedPpiDualMap M η ξ δ) (Icc 0 1) ∧
      ((Real.log 2 / 3 : ℝ) : EReal) ≤
        _root_.Dynamics.coverEntropy (perturbedPpiDualMap M η ξ δ) (Icc 0 1) := by
  intro p_tilde ξ η
  have hp' : antiCoordEqProb (dualMatrix M) ∈ Ioo (0 : ℝ) (1 / 2) := by
    rw [antiCoordEqProb_dualMatrix hM]; exact ⟨by linarith [hp.2], by linarith [hp.1]⟩
  obtain ⟨δ_p, hδ_mem, hchaos_dual⟩ :=
    prop_perturbedPPI_chaos_lt_half (isAntiCoordMatrix_dualMatrix hM) hp'
  rw [dualMatrix_bound_eta hM, dualMatrix_bound_xi hM] at hchaos_dual
  refine ⟨δ_p, hδ_mem, fun δ hδ ↦ ?_⟩
  obtain ⟨hmaps_d, hcont_d, hper_d, hly_d, _⟩ := hchaos_dual δ hδ
  obtain ⟨_, hmaps_c, hcont_fn, hly_fn, hper_fn, _, _⟩ := Dynamics.imit_symmetry_conjugacy
    (fun x _ ↦ imit_perturbedPpiRate_dualMatrix_sym hM η ξ x) hmaps_d
  have hfun_eq : imitUpdateMap (perturbedPpiRate M ξ η) δ = perturbedPpiDualMap M η ξ δ :=
    funext fun x ↦ (perturbedPpiDualMap_eq_imitUpdateMap hM η ξ δ x).symm
  have hmaps := hfun_eq ▸ hmaps_c
  have hcont := hfun_eq ▸ hcont_fn hcont_d
  have hper := hfun_eq ▸ hper_fn hper_d
  obtain ⟨z3, hz3, hmp3⟩ := hper 3 (by decide)
  obtain ⟨hent, _⟩ :=
    _root_.Dynamics.le_coverEntropy_and_isLiYorkeChaoticOn_of_minimalPeriod_three_of_mapsTo
      hcont hmaps hz3 hmp3
  exact ⟨hmaps, hcont, hper, hfun_eq ▸ hly_fn hly_d, hent⟩

/-- **Chaos for perturbed PPI in every $2 \times 2$ anti-coordination game**: there exist positive
multipliers $\eta, \xi > 0$ and $\delta_0 \in (0, 1)$ such that for every
$\delta \in (\delta_0, 1]$, `perturbedPpiRate M η ξ` is an imitative protocol inducing a continuous
self-map of $[0, 1]$ with all minimal periods $n \ge 1$ (on both $[0, 1]$ and
`Convexity.StdSimplex ℝ (Fin 2)`), Li--Yorke chaos on $[0, 1]$, and topological entropy at least
$(\log 2) / 3$. -/
theorem theorem_perturbedPPIchaos {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M) :
    ∃ η > 0, ∃ ξ > 0, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ δ ∈ Ioc δ₀ 1,
      IsImitativeProtocol M (perturbedPpiRate M η ξ) ∧
      (∃ hmaps : MapsTo (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) (Icc 0 1),
        ContinuousOn (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
          Function.minimalPeriod (imitUpdateMap (perturbedPpiRate M η ξ) δ) z = n) ∧
        _root_.Dynamics.IsLiYorkeChaoticOn (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) ∧
        ((Real.log 2 / 3 : ℝ) : EReal) ≤
          _root_.Dynamics.coverEntropy (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) ∧
        (∀ n : ℕ, 1 ≤ n → ∃ σ : Convexity.StdSimplex ℝ (Fin 2),
          Function.minimalPeriod
            (simplexUpdateMap (imitativeSwitchRate (perturbedPpiRate M η ξ)) δ
              (fun x hx ↦ (updateMap_imitativeSwitchRate _ _ x).symm ▸ hmaps hx)) σ = n)) := by
  have hp := antiCoordEqProb_mem_Ioo hM
  have hp_pos : 0 < antiCoordEqProb M := hp.1
  have h1p_pos : 0 < 1 - antiCoordEqProb M := sub_pos.mpr hp.2
  have hbd_pos : 0 < M 0 1 - M 1 1 := sub_pos.mpr (isAntiCoordMatrix_iff.mp hM).2
  let η : ℝ := 4 * antiCoordEqProb M / ((1 - antiCoordEqProb M) ^ 2 * (M 0 1 - M 1 1))
  let ξ : ℝ := 4 / (antiCoordEqProb M * (M 0 1 - M 1 1))
  have hη_pos : 0 < η := by dsimp only [η]; positivity
  have hξ_pos : 0 < ξ := by dsimp only [ξ]; positivity
  rcases le_or_gt (antiCoordEqProb M) (1 / 2) with hle | hgt
  · have hres := prop_perturbedPPI_chaos_of_le_half hM ⟨hp.1, hle⟩
    refine ⟨η, hη_pos, ξ, hξ_pos, perturbedPpiThresholdLtHalf (antiCoordEqProb M),
      perturbedPpiThresholdLtHalf_mem_Ioo hp, fun δ hδ ↦ ?_⟩
    obtain ⟨hmaps, hcont, hper, hly, hent⟩ := hres δ hδ
    exact ⟨isImitativeProtocol_perturbedPpiRate M hη_pos hξ_pos, hmaps, hcont, hper, hly, hent,
      exists_simplex_minimalPeriod_of_imitUpdateMap hmaps hper⟩
  · obtain ⟨δ_p, hδ_mem, hres⟩ := prop_perturbedPPI_chaos_gt_half hM ⟨hgt, hp.2⟩
    refine ⟨η, hη_pos, ξ, hξ_pos, δ_p, hδ_mem, fun δ hδ ↦ ?_⟩
    have hfun : perturbedPpiDualMap M ξ η δ = imitUpdateMap (perturbedPpiRate M η ξ) δ :=
      funext fun x ↦ perturbedPpiDualMap_eq_imitUpdateMap hM ξ η δ x
    have hres' := hres δ hδ
    rw [hfun] at hres'
    obtain ⟨hmaps, hcont, hper, hly, hent⟩ := hres'
    exact ⟨isImitativeProtocol_perturbedPpiRate M hη_pos hξ_pos, hmaps, hcont, hper, hly, hent,
      exists_simplex_minimalPeriod_of_imitUpdateMap hmaps hper⟩

end DualRegimeAndMainTheorem

/-! ### Section 5 (Part 6): One-sided derivatives and repelling equilibrium regimes -/

section EquilibriumStability

private lemma hasDerivWithinAt_ppiMax_branch {F : ℝ → ℝ} {p c L : ℝ} {s : Set ℝ}
    (hs_not : p ∉ s) (hFp : F p = p) (hF : ∀ x ∈ s, F x = ppiMaxBranch c x p)
    (hL : 1 - c * p * (1 - p) = L) : HasDerivWithinAt F L s p := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.sdiff_singleton_eq_self hs_not]
  let g : ℝ → ℝ := fun x ↦ 1 - c * x * (1 - x)
  have hg_cont : ContinuousAt g p := by dsimp only [g]; fun_prop
  have hg_tend : Tendsto g (𝓝[s] p) (𝓝 L) := by
    convert hg_cont.tendsto.mono_left nhdsWithin_le_nhds using 2; exact hL.symm
  refine hg_tend.congr' (Eventually.mono self_mem_nhdsWithin fun x hx ↦ ?_)
  have hne : x ≠ p := fun h ↦ hs_not (h ▸ hx)
  rw [slope_def_field, hFp, hF x hx]; dsimp only [g, ppiMaxBranch]
  field_simp [sub_ne_zero.mpr hne]; ring

/-- One-sided derivatives of the maximally perturbed PPI update map at the interior Nash
equilibrium $p$: left derivative $1 - 4\delta(1 - p)/p$ and right derivative
$1 - 4\delta p/(1 - p)$. -/
theorem perturbedPpi_derivWithin_at_eq {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (δ : ℝ) :
    let p := antiCoordEqProb M
    let η := 4 * p / ((1 - p) ^ 2 * (M 0 1 - M 1 1))
    let ξ := 4 / (p * (M 0 1 - M 1 1))
    let F := imitUpdateMap (perturbedPpiRate M η ξ) δ
    HasDerivWithinAt F (1 - 4 * δ * (1 - p) / p) (Iio p) p ∧
    HasDerivWithinAt F (1 - 4 * δ * p / (1 - p)) (Ioi p) p := by
  intro p η ξ F
  have hp := antiCoordEqProb_mem_Ioo hM
  have hFp : F p = p := by
    dsimp only [F, η, ξ, p]; rw [ppiMax_right_eq hM le_rfl, ppiMaxBranch]; ring
  exact ⟨hasDerivWithinAt_ppiMax_branch self_notMem_Iio hFp
      (fun _ hx ↦ ppiMax_left_eq hM hx.le) (by dsimp only [p]; field_simp [hp.1.ne']),
    hasDerivWithinAt_ppiMax_branch self_notMem_Ioi hFp
      (fun _ hx ↦ ppiMax_right_eq hM hx.le)
      (by dsimp only [p]; field_simp [(by linarith [hp.2] : 1 - antiCoordEqProb M ≠ 0)])⟩

private lemma left_deriv_lt_neg_one {p δ : ℝ} (hp : 0 < p) (hp1 : p < 1)
    (hδ : p / (2 * (1 - p)) < δ) : 1 - 4 * δ * (1 - p) / p < -1 := by
  have h1 : p < 2 * δ * (1 - p) := by
    linarith [(div_lt_iff₀ (by linarith : 0 < 2 * (1 - p))).mp hδ]
  rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hp]; linarith

private lemma isRepelling_of_one_third_lt_le_half {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) {p : ℝ} (hp_eq : antiCoordEqProb M = p)
    (hp13 : 1 / 3 < p) (hp12 : p ≤ 1 / 2) {δ : ℝ} (hδ : (1 - p) / (2 * p) < δ) :
    let η := 4 * p / ((1 - p) ^ 2 * (M 0 1 - M 1 1))
    let ξ := 4 / (p * (M 0 1 - M 1 1))
    Dynamics.IsRepellingFixedPtOn (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) p := by
  have hp_pos : 0 < p := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  have hp01 : antiCoordEqProb M ∈ Ioo (0 : ℝ) 1 := by rw [hp_eq]; exact ⟨hp_pos, by linarith⟩
  have hF_fix : imitUpdateMap (perturbedPpiRate M (4 * p / ((1 - p) ^ 2 * (M 0 1 - M 1 1)))
      (4 / (p * (M 0 1 - M 1 1)))) δ p = p := by
    rw [← hp_eq, ppiMax_right_eq hM le_rfl, ppiMaxBranch]; ring
  obtain ⟨hL, hR⟩ := perturbedPpi_derivWithin_at_eq hM δ
  rw [hp_eq] at hL hR
  have hL_lt := left_deriv_lt_neg_one hp_pos (by linarith)
    (((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by nlinarith)).trans_lt hδ)
  have hR_lt : 1 - 4 * δ * p / (1 - p) < -1 := by
    have h1 : 1 - p < 2 * δ * p := by linarith [(div_lt_iff₀ (by linarith : 0 < 2 * p)).mp hδ]
    rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ h1p_pos]; linarith
  exact Dynamics.isRepellingFixedPtOn_Icc_of_derivWithin_lt_neg_one (hp_eq ▸ hp01) hF_fix hL hR
    hL_lt hR_lt

/-- Stability regimes of the interior Nash equilibrium $p \in (0, 1/2)$ under the maximally
perturbed PPI map:
(1) for $p \in (1/3, 1/2)$, $(1 - p)/(2p) \in (0, 1)$ and $p$ is repelling on $[0, 1]$ for all
$\delta \in ((1 - p)/(2p), 1]$;
(2) for $p \in (0, 1/3]$, $p/(2(1 - p)) \in (0, 1)$ and the left derivative is $< -1$ for all
$\delta \in (p/(2(1 - p)), 1]$, while the right derivative has absolute value $\le 1$ for every
$\delta \in (0, 1]$. -/
theorem prop_dynamics_PPI {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (hp : antiCoordEqProb M ∈ Ioo (0 : ℝ) (1 / 2)) :
    let p := antiCoordEqProb M
    let η := 4 * p / ((1 - p) ^ 2 * (M 0 1 - M 1 1))
    let ξ := 4 / (p * (M 0 1 - M 1 1))
    (p ∈ Ioo (1 / 3 : ℝ) (1 / 2) →
      (1 - p) / (2 * p) ∈ Ioo (0 : ℝ) 1 ∧
      ∀ δ ∈ Ioc ((1 - p) / (2 * p)) 1,
        Dynamics.IsRepellingFixedPtOn
          (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) p) ∧
    (p ∈ Ioc (0 : ℝ) (1 / 3) →
      p / (2 * (1 - p)) ∈ Ioo (0 : ℝ) 1 ∧
      (∀ δ ∈ Ioc (p / (2 * (1 - p))) 1, 1 - 4 * δ * (1 - p) / p < -1) ∧
      (∀ δ ∈ Ioc (0 : ℝ) 1, |1 - 4 * δ * p / (1 - p)| ≤ 1)) := by
  intro p η ξ
  have hp_pos : 0 < p := hp.1
  have h1p_pos : 0 < 1 - p := by linarith [hp.2]
  refine ⟨fun hp13 ↦ ?_, fun hp03 ↦ ?_⟩
  · refine ⟨⟨div_pos h1p_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith [hp13.1])⟩,
      fun δ hδ ↦ isRepelling_of_one_third_lt_le_half hM rfl hp13.1 hp.2.le hδ.1⟩
  · refine ⟨⟨div_pos hp_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith [hp03.2])⟩,
      fun δ hδ ↦ left_deriv_lt_neg_one hp_pos (by linarith [hp.2]) hδ.1, fun δ hδ ↦ ?_⟩
    have hnonneg : 0 ≤ 4 * δ * p / (1 - p) :=
      div_nonneg (mul_nonneg (by linarith [hδ.1]) hp_pos.le) h1p_pos.le
    have hle2 : 4 * δ * p / (1 - p) ≤ 2 := by rw [div_le_iff₀ h1p_pos]; nlinarith [hδ.2, hp03.2]
    rw [abs_le]; exact ⟨by linarith, by linarith⟩

private lemma cor_perturbed_PPI_repelling_le_half {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsAntiCoordMatrix M) (hp : antiCoordEqProb M ∈ Ioc (1 / 3 : ℝ) (1 / 2)) :
    ∃ η > 0, ∃ ξ > 0, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ δ ∈ Ioc δ₀ 1,
      IsImitativeProtocol M (perturbedPpiRate M η ξ) ∧
      MapsTo (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) (Icc 0 1) ∧
      ContinuousOn (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) ∧
      (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
        Function.minimalPeriod (imitUpdateMap (perturbedPpiRate M η ξ) δ) z = n) ∧
      _root_.Dynamics.IsLiYorkeChaoticOn (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) ∧
      ((Real.log 2 / 3 : ℝ) : EReal) ≤
        _root_.Dynamics.coverEntropy (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) ∧
      Dynamics.IsRepellingFixedPtOn
        (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) (antiCoordEqProb M) := by
  set q := antiCoordEqProb M; set η := 4 * q / ((1 - q) ^ 2 * (M 0 1 - M 1 1))
  set ξ := 4 / (q * (M 0 1 - M 1 1))
  have hq_pos : 0 < q := by linarith [hp.1]
  have h1q_pos : 0 < 1 - q := by linarith [hp.2]
  have hbd_pos : 0 < M 0 1 - M 1 1 := sub_pos.mpr (isAntiCoordMatrix_iff.mp hM).2
  have hη_pos : 0 < η := by positivity
  have hξ_pos : 0 < ξ := by positivity
  have hthr := perturbedPpiThresholdLtHalf_mem_Ioo ⟨hq_pos, hp.2.trans_lt (by norm_num)⟩
  have hrep_thr : (1 - q) / (2 * q) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos h1q_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith [hp.1])⟩
  let δ₀ : ℝ := max (perturbedPpiThresholdLtHalf q) ((1 - q) / (2 * q))
  have hchaos := prop_perturbedPPI_chaos_of_le_half hM ⟨hq_pos, hp.2⟩
  refine ⟨η, hη_pos, ξ, hξ_pos, δ₀, ⟨lt_of_lt_of_le hthr.1 (le_max_left _ _),
    max_lt hthr.2 hrep_thr.2⟩, fun δ hδ ↦ ?_⟩
  obtain ⟨hmaps, hcont, hper, hly, hent⟩ := hchaos δ ⟨lt_of_le_of_lt (le_max_left _ _) hδ.1, hδ.2⟩
  exact ⟨isImitativeProtocol_perturbedPpiRate M hη_pos hξ_pos, hmaps, hcont, hper, hly, hent,
    isRepelling_of_one_third_lt_le_half hM rfl hp.1 hp.2 (lt_of_le_of_lt (le_max_right _ _) hδ.1)⟩

/-- **Chaotic perturbed PPI with repelling Nash equilibrium**: for any $2 \times 2$
anti-coordination matrix $M$ whose interior Nash equilibrium lies in $(1/3, 2/3)$, there exist
positive multipliers $\eta, \xi > 0$ and $\delta_0 \in (0, 1)$ such that for every
$\delta \in (\delta_0, 1]$, `perturbedPpiRate M η ξ` is an imitative protocol inducing a
continuous interval self-map of $[0, 1]$ with all minimal periods $n \ge 1$, Li--Yorke chaos on
$[0, 1]$, topological entropy at least $(\log 2) / 3$, and repelling interior Nash equilibrium
`antiCoordEqProb M`. -/
theorem cor_perturbed_PPI_repelling {M : Matrix (Fin 2) (Fin 2) ℝ} (hM : IsAntiCoordMatrix M)
    (hp : antiCoordEqProb M ∈ Ioo (1 / 3 : ℝ) (2 / 3)) :
    ∃ η > 0, ∃ ξ > 0, ∃ δ₀ ∈ Ioo (0 : ℝ) 1, ∀ δ ∈ Ioc δ₀ 1,
      IsImitativeProtocol M (perturbedPpiRate M η ξ) ∧
      MapsTo (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) (Icc 0 1) ∧
      ContinuousOn (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) ∧
      (∀ n : ℕ, 1 ≤ n → ∃ z ∈ Icc (0 : ℝ) 1,
        Function.minimalPeriod (imitUpdateMap (perturbedPpiRate M η ξ) δ) z = n) ∧
      _root_.Dynamics.IsLiYorkeChaoticOn (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) ∧
      ((Real.log 2 / 3 : ℝ) : EReal) ≤
        _root_.Dynamics.coverEntropy (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) ∧
      Dynamics.IsRepellingFixedPtOn
        (imitUpdateMap (perturbedPpiRate M η ξ) δ) (Icc 0 1) (antiCoordEqProb M) := by
  rcases le_or_gt (antiCoordEqProb M) (1 / 2) with hle | hgt
  · exact cor_perturbed_PPI_repelling_le_half hM ⟨hp.1, hle⟩
  · have hp' : antiCoordEqProb (dualMatrix M) ∈ Ioc (1 / 3 : ℝ) (1 / 2) := by
      rw [antiCoordEqProb_dualMatrix hM]; exact ⟨by linarith [hp.2], by linarith [hgt]⟩
    obtain ⟨η', hη', ξ', hξ', δ₀, hδ₀_mem, hres⟩ :=
      cor_perturbed_PPI_repelling_le_half (isAntiCoordMatrix_dualMatrix hM) hp'
    refine ⟨ξ', hξ', η', hη', δ₀, hδ₀_mem, fun δ hδ ↦ ?_⟩
    obtain ⟨_, hmaps_d, hcont_d, hper_d, hly_d, _, hrep_d⟩ := hres δ hδ
    obtain ⟨_, hmaps, hcont_fn, hly_fn, hper_fn, hrep_fn, _⟩ := Dynamics.imit_symmetry_conjugacy
      (fun x _ ↦ imit_perturbedPpiRate_dualMatrix_sym hM η' ξ' x) hmaps_d
    have hcont := hcont_fn hcont_d; have hper := hper_fn hper_d
    have hrep := hrep_fn (antiCoordEqProb (dualMatrix M)) hrep_d
    rw [antiCoordEqProb_dualMatrix hM, sub_sub_cancel] at hrep
    obtain ⟨z3, hz3, hmp3⟩ := hper 3 (by decide)
    obtain ⟨hent, _⟩ :=
      _root_.Dynamics.le_coverEntropy_and_isLiYorkeChaoticOn_of_minimalPeriod_three_of_mapsTo
        hcont hmaps hz3 hmp3
    exact ⟨isImitativeProtocol_perturbedPpiRate M hξ' hη', hmaps, hcont, hper, hly_fn hly_d, hent,
      hrep⟩

end EquilibriumStability

end GameTheory

end Papers.arxiv_2412_06037
