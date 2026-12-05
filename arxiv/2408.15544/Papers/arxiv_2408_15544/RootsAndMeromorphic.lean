module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Molla Basir Ahamed, Rajesh Hossain, "Sharp
   radius of concavity for certain classes of analytic functions", arXiv:2408.15544,
   https://arxiv.org/abs/2408.15544v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15544.Defs

import Mathlib.Analysis.Complex.RemovableSingularity
import TauCeti.Analysis.Complex.Conformal.LocalDegree

/-!
# Open-Interval Root Characterizations and Meromorphic Concave Classes

This module formalizes least-root and unique-root characterizations on open intervals $(a, b)$
together with the normalized meromorphic classes $\mathcal{A}(p)$, $\mathcal{S}(p)$, and
$\mathrm{Co}(p)$, the meromorphic Koebe extremal $k_p \in \mathrm{Co}(p)$, and the meromorphic
radius of concavity $R_{\mathrm{Co}(p)}$ for *Sharp radius of concavity for certain classes of
analytic functions* (M. B. Ahamed and R. Hossain, `arXiv:2408.15544v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2408_15544.exists_isLeast_root_Ioo`,
  `Papers.arxiv_2408_15544.existsUnique_root_Ioo_of_strictAntiOn`,
  `Papers.arxiv_2408_15544.exists_unique_isLeast_root_Ioo_of_strictAntiOn`,
  `Papers.arxiv_2408_15544.exists_unique_isLeast_root_Ioo_of_mul_strictAntiOn`,
  `Papers.arxiv_2408_15544.exists_unique_isLeast_root_Ioo_quadratic`: reusable existence,
  least-root, uniqueness, and sign-splitting theorems on open intervals $(a, b)$.
- `Papers.arxiv_2408_15544.meromorphicKoebe`,
  `Papers.arxiv_2408_15544.IsMeromorphicNormalized`,
  `Papers.arxiv_2408_15544.IsMeromorphicSchlicht`,
  `Papers.arxiv_2408_15544.meromorphicConcavityRaw`,
  `Papers.arxiv_2408_15544.IsMeromorphicConcave`,
  `Papers.arxiv_2408_15544.IsMeromorphicConcaveAtRadius`,
  `Papers.arxiv_2408_15544.radiusOfConcavityMeromorphic`: the meromorphic classes
  $\mathcal{A}(p)$, $\mathcal{S}(p)$, and $\mathrm{Co}(p)$, the meromorphic Koebe extremal
  $k_p \in \mathrm{Co}(p)$ (`isMeromorphicSchlicht_meromorphicKoebe`,
  `meromorphicConcavityRaw_meromorphicKoebe`, `isMeromorphicConcave_meromorphicKoebe`), and the
  meromorphic radius of concavity $R_{\mathrm{Co}(p)}$.

## Source correspondence

In `main.tex` (Section 1, lines 120–148):

- `\label{Eq-1.1}` (meromorphic Koebe map $k_p \in \mathcal{S}(p)$ and classes $\mathcal{A}(p)$,
  $\mathcal{S}(p)$): `meromorphicKoebe`, `IsMeromorphicNormalized`,
  `isMeromorphicNormalized_iff_exists_principalPart`, `IsMeromorphicSchlicht`,
  `isMeromorphicSchlicht_meromorphicKoebe`.
- `\label{Eq-1.2}` (Pfaltzgraff–Pinchuk characterization of $\mathrm{Co}(p)$):
  `meromorphicConcavityRaw`, `IsMeromorphicConcave`, `meromorphicConcavityRaw_meromorphicKoebe`,
  `isMeromorphicConcave_meromorphicKoebe`.
- `\label{Def-1.1}` (meromorphic radius of concavity $R_{\mathrm{Co}(p)}$):
  `IsMeromorphicConcaveAtRadius`, `radiusOfConcavityMeromorphic`,
  `radiusOfConcavityMeromorphic_meromorphicKoebe`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2408_15544

private lemma one_sub_ne_zero_of_norm_lt_one {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h0
  have hw1 : w = 1 := (sub_eq_zero.mp h0).symm
  rw [hw1, norm_one] at hw
  exact lt_irrefl 1 hw

private lemma deriv_and_deriv_deriv_of_hasDerivAt {Ω : Set ℂ} (hΩ : IsOpen Ω)
    (f f' f'' : ℂ → ℂ) (hf' : ∀ w ∈ Ω, HasDerivAt f (f' w) w)
    (hf'' : ∀ w ∈ Ω, HasDerivAt f' (f'' w) w) {z : ℂ} (hz : z ∈ Ω) :
    deriv f z = f' z ∧ deriv (deriv f) z = f'' z := by
  have heq : Set.EqOn (deriv f) f' Ω := fun w hw ↦ (hf' w hw).deriv
  exact ⟨heq hz, ((heq.eventuallyEq_of_mem (hΩ.mem_nhds hz)).deriv_eq).trans (hf'' z hz).deriv⟩

/-! ### Reusable least-root and unique-root characterizations on open intervals -/

/-- **Least-root existence theorem on `Set.Ioo a b`.** If `Φ : ℝ → ℝ` is continuous on
`Set.Ico a b` with `0 < Φ a` and `Φ c ≤ 0` for some `c ∈ Set.Ioo a b`, then
`{r ∈ Set.Ioo a b | Φ r = 0}` has a least element `r₀ ∈ Set.Ioo a b`, and `0 < Φ r` for every
`r ∈ Set.Ico a r₀`. -/
theorem exists_isLeast_root_Ioo {a b : ℝ} {Φ : ℝ → ℝ}
    (hcont : ContinuousOn Φ (Set.Ico a b)) (ha : 0 < Φ a)
    (hc : ∃ c ∈ Set.Ioo a b, Φ c ≤ 0) :
    ∃ r₀ ∈ Set.Ioo a b, IsLeast {r ∈ Set.Ioo a b | Φ r = 0} r₀ ∧
      ∀ r ∈ Set.Ico a r₀, 0 < Φ r := by
  obtain ⟨c, hc_mem, hΦc⟩ := hc
  let Z : Set ℝ := {r ∈ Set.Ioo a b | Φ r = 0}
  have hZ_bdd : BddBelow Z := ⟨a, fun _ hr ↦ hr.1.1.le⟩
  have hcc : ContinuousOn Φ (Set.Icc a c) :=
    hcont.mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt hc_mem.2⟩
  obtain ⟨r₁, hr₁, hΦr₁⟩ := intermediate_value_Icc' hc_mem.1.le hcc ⟨hΦc, ha.le⟩
  have hr₁_Z : r₁ ∈ Z :=
    ⟨⟨lt_of_le_of_ne hr₁.1 fun h ↦ ha.ne' (h ▸ hΦr₁), hr₁.2.trans_lt hc_mem.2⟩, hΦr₁⟩
  have hZ_ne : Z.Nonempty := ⟨r₁, hr₁_Z⟩
  let r₀ : ℝ := sInf Z
  have hr₀_ge : a ≤ r₀ := le_csInf hZ_ne fun _ hr ↦ hr.1.1.le
  have hr₀_lt_b : r₀ < b := (csInf_le hZ_bdd hr₁_Z).trans_lt hr₁_Z.1.2
  have hr₀_Ico : r₀ ∈ Set.Ico a b := ⟨hr₀_ge, hr₀_lt_b⟩
  have hΦr₀ : Φ r₀ = 0 := by
    by_contra hne
    have hcw : ContinuousWithinAt Φ (Set.Ico a b) r₀ := hcont r₀ hr₀_Ico
    rw [Metric.continuousWithinAt_iff] at hcw
    obtain ⟨δ, hδ, hball⟩ := hcw ‖Φ r₀‖ (norm_pos_iff.mpr hne)
    obtain ⟨z, hz, hz_lt⟩ := exists_lt_of_csInf_lt hZ_ne (lt_add_of_pos_right r₀ hδ)
    have hz_ge : r₀ ≤ z := csInf_le hZ_bdd hz
    have hdist : dist z r₀ < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz_ge)]
      linarith
    have hlt := hball ⟨hz.1.1.le, hz.1.2⟩ hdist
    rw [hz.2, Real.dist_eq, zero_sub, abs_neg, Real.norm_eq_abs] at hlt
    exact lt_irrefl _ hlt
  have hr₀_gt_a : a < r₀ := lt_of_le_of_ne hr₀_ge fun h ↦ ha.ne' (h ▸ hΦr₀)
  have hr₀_Z : r₀ ∈ Z := ⟨⟨hr₀_gt_a, hr₀_lt_b⟩, hΦr₀⟩
  have hleast : IsLeast Z r₀ := ⟨hr₀_Z, fun _ hz ↦ csInf_le hZ_bdd hz⟩
  refine ⟨r₀, hr₀_Z.1, hleast, fun r hr ↦ ?_⟩
  by_contra hnp
  push Not at hnp
  rcases eq_or_lt_of_le hr.1 with rfl | hgt
  · linarith
  · have hcc' : ContinuousOn Φ (Set.Icc a r) :=
      hcont.mono fun x hx ↦ ⟨hx.1, hx.2.trans_lt (hr.2.trans hr₀_lt_b)⟩
    obtain ⟨z, hz, hΦz⟩ := intermediate_value_Icc' hgt.le hcc' ⟨hnp, ha.le⟩
    have hz_gt : a < z := lt_of_le_of_ne hz.1 fun h ↦ ha.ne' (h ▸ hΦz)
    have hz_Z : z ∈ Z := ⟨⟨hz_gt, hz.2.trans_lt (hr.2.trans hr₀_lt_b)⟩, hΦz⟩
    linarith [hleast.2 hz_Z, hz.2, hr.2]

/-- Least-root existence theorem when `Φ` is continuous on the closed interval `Set.Icc a b` with
`0 < Φ a` and `Φ b < 0`. -/
theorem exists_isLeast_root_Ioo_of_Icc {a b : ℝ} {Φ : ℝ → ℝ}
    (hab : a < b) (hcont : ContinuousOn Φ (Set.Icc a b)) (ha : 0 < Φ a) (hb : Φ b < 0) :
    ∃ r₀ ∈ Set.Ioo a b, IsLeast {r ∈ Set.Ioo a b | Φ r = 0} r₀ ∧
      ∀ r ∈ Set.Ico a r₀, 0 < Φ r := by
  have hcw : ContinuousWithinAt Φ (Set.Icc a b) b := hcont b ⟨hab.le, le_rfl⟩
  rw [Metric.continuousWithinAt_iff] at hcw
  obtain ⟨δ, hδ, hball⟩ := hcw (-Φ b) (neg_pos.mpr hb)
  let c : ℝ := max ((a + b) / 2) (b - δ / 2)
  have hc_Ioo : c ∈ Set.Ioo a b :=
    ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
  have hdist : dist c b < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hc_Ioo.2)]
    linarith [le_max_right ((a + b) / 2) (b - δ / 2)]
  have hc_neg : Φ c ≤ 0 := by
    have hlt := hball ⟨hc_Ioo.1.le, hc_Ioo.2.le⟩ hdist
    rw [Real.dist_eq, abs_lt] at hlt
    linarith [hlt.2]
  exact exists_isLeast_root_Ioo (hcont.mono Set.Ico_subset_Icc_self) ha ⟨c, hc_Ioo, hc_neg⟩

/-- Least-root existence theorem when `Φ` is continuous on `Set.Ico a b`, `0 < Φ a`, and
`Tendsto Φ (𝓝[<] b) atBot`. -/
theorem exists_isLeast_root_Ioo_of_tendsto_atBot {a b : ℝ} {Φ : ℝ → ℝ}
    (hab : a < b) (hcont : ContinuousOn Φ (Set.Ico a b)) (ha : 0 < Φ a)
    (hbot : Tendsto Φ (𝓝[<] b) atBot) :
    ∃ r₀ ∈ Set.Ioo a b, IsLeast {r ∈ Set.Ioo a b | Φ r = 0} r₀ ∧
      ∀ r ∈ Set.Ico a r₀, 0 < Φ r := by
  have hmem : Set.Ioo a b ∩ {r : ℝ | Φ r ≤ 0} ∈ 𝓝[<] b :=
    Filter.inter_mem (Ioo_mem_nhdsLT hab) (hbot.eventually (eventually_le_atBot 0))
  obtain ⟨c, hc_Ioo, hΦc⟩ := Filter.nonempty_of_mem hmem
  exact exists_isLeast_root_Ioo hcont ha ⟨c, hc_Ioo, hΦc⟩

/-- **Unique-root and sign-splitting theorem for strictly decreasing functions.** If `Φ` is
continuous and strictly decreasing on `Set.Ico a b` with `0 < Φ a` and `Φ c ≤ 0` for
some `c ∈ Set.Ioo a b`, then `Φ` has a unique root `r₀ ∈ Set.Ioo a b` (which is also the least
root), with `0 < Φ r` on `Set.Ico a r₀` and `Φ r < 0` on `Set.Ioo r₀ b`. -/
theorem exists_unique_isLeast_root_Ioo_of_strictAntiOn {a b : ℝ} {Φ : ℝ → ℝ}
    (hcont : ContinuousOn Φ (Set.Ico a b))
    (hanti : StrictAntiOn Φ (Set.Ico a b)) (ha : 0 < Φ a)
    (hc : ∃ c ∈ Set.Ioo a b, Φ c ≤ 0) :
    ∃ r₀ ∈ Set.Ioo a b, IsLeast {r ∈ Set.Ioo a b | Φ r = 0} r₀ ∧
      (∀ r ∈ Set.Ioo a b, Φ r = 0 ↔ r = r₀) ∧
      (∀ r ∈ Set.Ico a r₀, 0 < Φ r) ∧
      ∀ r ∈ Set.Ioo r₀ b, Φ r < 0 := by
  obtain ⟨r₀, hr₀, hleast, hpos⟩ := exists_isLeast_root_Ioo hcont ha hc
  have hr₀_Ico : r₀ ∈ Set.Ico a b := ⟨hr₀.1.le, hr₀.2⟩
  have hneg : ∀ r ∈ Set.Ioo r₀ b, Φ r < 0 := fun r hr ↦ by
    have hlt := hanti hr₀_Ico ⟨(hr₀.1.trans hr.1).le, hr.2⟩ hr.1
    rwa [hleast.1.2] at hlt
  refine ⟨r₀, hr₀, hleast, fun r hr ↦ ⟨fun h0 ↦ ?_, fun h ↦ h ▸ hleast.1.2⟩, hpos, hneg⟩
  rcases lt_trichotomy r r₀ with hlt | rfl | hgt
  · exact absurd h0 (hpos r ⟨hr.1.le, hlt⟩).ne'
  · rfl
  · exact absurd h0 (hneg r ⟨hgt, hr.2⟩).ne

/-- `ExistsUnique` form of `exists_unique_isLeast_root_Ioo_of_strictAntiOn`. -/
theorem existsUnique_root_Ioo_of_strictAntiOn {a b : ℝ} {Φ : ℝ → ℝ}
    (hcont : ContinuousOn Φ (Set.Ico a b))
    (hanti : StrictAntiOn Φ (Set.Ico a b)) (ha : 0 < Φ a)
    (hc : ∃ c ∈ Set.Ioo a b, Φ c ≤ 0) :
    ∃! r₀, r₀ ∈ Set.Ioo a b ∧ Φ r₀ = 0 := by
  obtain ⟨r₀, hr₀, hleast, huniq, -, -⟩ :=
    exists_unique_isLeast_root_Ioo_of_strictAntiOn hcont hanti ha hc
  exact ⟨r₀, ⟨hr₀, hleast.1.2⟩, fun r hr ↦ (huniq r hr.1).mp hr.2⟩

/-- **Factored unique-root theorem.** If `Φ r = w r * ψ r` on `Set.Ico a b` with `0 < w r`, `ψ`
continuous and strictly decreasing on `Set.Ico a b`, `0 < Φ a`, and `Φ c ≤ 0` for some
`c ∈ Set.Ioo a b`, then `Φ` has a unique root `r₀ ∈ Set.Ioo a b` (also the least root), with
`0 < Φ r` on `Set.Ico a r₀` and `Φ r < 0` on `Set.Ioo r₀ b`. -/
theorem exists_unique_isLeast_root_Ioo_of_mul_strictAntiOn {a b : ℝ} {Φ w ψ : ℝ → ℝ}
    (hfactor : ∀ r ∈ Set.Ico a b, Φ r = w r * ψ r)
    (hw : ∀ r ∈ Set.Ico a b, 0 < w r)
    (hcont : ContinuousOn ψ (Set.Ico a b))
    (hanti : StrictAntiOn ψ (Set.Ico a b)) (ha : 0 < Φ a)
    (hc : ∃ c ∈ Set.Ioo a b, Φ c ≤ 0) :
    ∃ r₀ ∈ Set.Ioo a b, IsLeast {r ∈ Set.Ioo a b | Φ r = 0} r₀ ∧
      (∀ r ∈ Set.Ioo a b, Φ r = 0 ↔ r = r₀) ∧
      (∀ r ∈ Set.Ico a r₀, 0 < Φ r) ∧
      ∀ r ∈ Set.Ioo r₀ b, Φ r < 0 := by
  obtain ⟨c, hc_mem, hΦc⟩ := hc
  have ha_Ico : a ∈ Set.Ico a b := ⟨le_rfl, hc_mem.1.trans hc_mem.2⟩
  have hψa : 0 < ψ a := by
    have h1 := ha
    rw [hfactor a ha_Ico] at h1
    exact (mul_pos_iff_of_pos_left (hw a ha_Ico)).mp h1
  have hc_Ico : c ∈ Set.Ico a b := ⟨hc_mem.1.le, hc_mem.2⟩
  have hψc : ψ c ≤ 0 := by
    rw [hfactor c hc_Ico] at hΦc
    exact nonpos_of_mul_nonpos_right hΦc (hw c hc_Ico)
  obtain ⟨r₀, hr₀, hleastψ, huniqψ, hposψ, hnegψ⟩ :=
    exists_unique_isLeast_root_Ioo_of_strictAntiOn hcont hanti hψa ⟨c, hc_mem, hψc⟩
  have hzero_iff : ∀ r ∈ Set.Ico a b, Φ r = 0 ↔ ψ r = 0 := fun r hr ↦ by
    simp [hfactor r hr, (hw r hr).ne']
  have hZ_eq : {r ∈ Set.Ioo a b | Φ r = 0} = {r ∈ Set.Ioo a b | ψ r = 0} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hr ↦ hzero_iff r ⟨hr.1.le, hr.2⟩
  refine ⟨r₀, hr₀, hZ_eq ▸ hleastψ,
    fun r hr ↦ (hzero_iff r ⟨hr.1.le, hr.2⟩).trans (huniqψ r hr),
    fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hr_Ico : r ∈ Set.Ico a b := ⟨hr.1, hr.2.trans hr₀.2⟩
    rw [hfactor r hr_Ico]
    exact mul_pos (hw r hr_Ico) (hposψ r hr)
  · have hr_Ico : r ∈ Set.Ico a b := ⟨(hr₀.1.trans hr.1).le, hr.2⟩
    rw [hfactor r hr_Ico]
    exact mul_neg_of_pos_of_neg (hw r hr_Ico) (hnegψ r hr)

/-- **Quadratic unique-root and sign-splitting theorem.** Every real quadratic polynomial
`Φ r = c₂ * r ^ 2 + c₁ * r + c₀` satisfying `0 < Φ a` and `Φ b < 0` on `a < b` has a unique root
`r₀ ∈ Set.Ioo a b` (which is also the least root), with `0 < Φ r` on `Set.Ico a r₀` and
`Φ r < 0` on `Set.Ioc r₀ b`. -/
theorem exists_unique_isLeast_root_Ioo_quadratic {a b c₂ c₁ c₀ : ℝ} (hab : a < b)
    (ha : 0 < c₂ * a ^ 2 + c₁ * a + c₀) (hb : c₂ * b ^ 2 + c₁ * b + c₀ < 0) :
    let Φ : ℝ → ℝ := fun r ↦ c₂ * r ^ 2 + c₁ * r + c₀
    ∃ r₀ ∈ Set.Ioo a b, IsLeast {r ∈ Set.Ioo a b | Φ r = 0} r₀ ∧
      (∀ r ∈ Set.Ioo a b, Φ r = 0 ↔ r = r₀) ∧
      (∀ r ∈ Set.Ico a r₀, 0 < Φ r) ∧
      ∀ r ∈ Set.Ioc r₀ b, Φ r < 0 := by
  intro Φ
  have hcont : Continuous Φ :=
    ((continuous_const.mul (continuous_pow 2)).add (continuous_const.mul continuous_id)).add
      continuous_const
  obtain ⟨r₀, hr₀, hleast, hpos⟩ := exists_isLeast_root_Ioo_of_Icc hab hcont.continuousOn ha hb
  have hno_other : ∀ r ∈ Set.Ioo a b, Φ r = 0 → r = r₀ := by
    intro r hr hΦr
    rcases eq_or_lt_of_le (hleast.2 ⟨hr, hΦr⟩) with rfl | hlt
    · rfl
    · have hΦr₀ : Φ r₀ = 0 := hleast.1.2
      have hlag : ∀ x : ℝ, (r - r₀) * Φ x =
          (r - x) * Φ r₀ + (x - r₀) * Φ r + (r - r₀) * c₂ * (x - r₀) * (x - r) := fun x ↦ by
        dsimp [Φ]
        ring
      have hla := hlag a
      have hlb := hlag b
      rw [hΦr₀, hΦr, mul_zero, mul_zero, add_zero, zero_add] at hla hlb
      have hprod : ((r - r₀) * Φ a) * ((r - r₀) * Φ b) < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hlt) ha)
          (mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hb)
      rw [hla, hlb] at hprod
      have h1 : 0 < (a - r₀) * (a - r) :=
        mul_pos_of_neg_of_neg (sub_neg.mpr hr₀.1) (sub_neg.mpr hr.1)
      have h2 : 0 < (b - r₀) * (b - r) := mul_pos (sub_pos.mpr hr₀.2) (sub_pos.mpr hr.2)
      have hnn : 0 ≤ ((r - r₀) * c₂ * (a - r₀) * (a - r)) *
          ((r - r₀) * c₂ * (b - r₀) * (b - r)) := by
        calc 0 ≤ ((r - r₀) * c₂) ^ 2 * ((a - r₀) * (a - r)) * ((b - r₀) * (b - r)) :=
              mul_nonneg (mul_nonneg (sq_nonneg _) h1.le) h2.le
          _ = _ := by ring
      linarith
  have hneg : ∀ r ∈ Set.Ioc r₀ b, Φ r < 0 := by
    intro r hr
    rcases lt_or_eq_of_le hr.2 with hrb | rfl
    · by_contra hnn
      push Not at hnn
      obtain ⟨z, hz, hΦz⟩ := intermediate_value_Icc' hrb.le hcont.continuousOn ⟨hb.le, hnn⟩
      have hz_Ioo : z ∈ Set.Ioo a b :=
        ⟨hr₀.1.trans (lt_of_lt_of_le hr.1 hz.1),
          lt_of_le_of_ne hz.2 fun h ↦ hb.ne (h ▸ hΦz)⟩
      linarith [hno_other z hz_Ioo hΦz, hz.1, hr.1]
    · exact hb
  exact ⟨r₀, hr₀, hleast, fun r hr ↦ ⟨hno_other r hr, fun h ↦ h ▸ hleast.1.2⟩, hpos, hneg⟩

/-! ### Meromorphic schlicht class $\mathcal{S}(p)$, extremal $k_p$, and class $\mathrm{Co}(p)$ -/

/-- The extremal meromorphic Koebe function $k_p(z) = -p z / ((z - p)(1 - p z))$. -/
noncomputable def meromorphicKoebe (p : ℝ) (z : ℂ) : ℂ :=
  -(p : ℂ) * z / ((z - (p : ℂ)) * (1 - (p : ℂ) * z))

/-- Function-level unfolding of `meromorphicKoebe`. -/
theorem meromorphicKoebe_def (p : ℝ) :
    meromorphicKoebe p = fun z ↦ -(p : ℂ) * z / ((z - (p : ℂ)) * (1 - (p : ℂ) * z)) := by rfl

/-- Pointwise evaluation formula for `meromorphicKoebe`. -/
@[simp, grind =]
theorem meromorphicKoebe_apply (p : ℝ) (z : ℂ) :
    meromorphicKoebe p z = -(p : ℂ) * z / ((z - (p : ℂ)) * (1 - (p : ℂ) * z)) := by rfl

/-- `meromorphicKoebe p` vanishes at the origin. -/
theorem meromorphicKoebe_zero (p : ℝ) : meromorphicKoebe p 0 = 0 := by simp [meromorphicKoebe_apply]

/-- Normalized meromorphic class $\mathcal{A}(p)$ ($p \in (0, 1)$) on `Metric.ball (0 : ℂ) 1`:
functions complex differentiable on $B(0, 1) \setminus \{p\}$ with a simple pole of nonzero residue
at $p$, normalized by $f(0) = 0$ and $f'(0) = 1$. -/
def IsMeromorphicNormalized (p : ℝ) (f : ℂ → ℂ) : Prop :=
  p ∈ Set.Ioo 0 1 ∧
    DifferentiableOn ℂ f (Metric.ball 0 1 \ {(p : ℂ)}) ∧
    (∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun z ↦ (z - (p : ℂ)) * f z) (𝓝[≠] (p : ℂ)) (𝓝 c)) ∧
    f 0 = 0 ∧ deriv f 0 = 1

/-- Definitional unfolding of `IsMeromorphicNormalized`. -/
theorem isMeromorphicNormalized_def (p : ℝ) (f : ℂ → ℂ) :
    IsMeromorphicNormalized p f ↔
      p ∈ Set.Ioo 0 1 ∧
        DifferentiableOn ℂ f (Metric.ball 0 1 \ {(p : ℂ)}) ∧
        (∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun z ↦ (z - (p : ℂ)) * f z) (𝓝[≠] (p : ℂ)) (𝓝 c)) ∧
        f 0 = 0 ∧ deriv f 0 = 1 := by rfl

/-- Simp characterization of `IsMeromorphicNormalized`. -/
@[simp, grind =]
theorem isMeromorphicNormalized_iff {p : ℝ} {f : ℂ → ℂ} :
    IsMeromorphicNormalized p f ↔
      p ∈ Set.Ioo 0 1 ∧
        DifferentiableOn ℂ f (Metric.ball 0 1 \ {(p : ℂ)}) ∧
        (∃ c : ℂ, c ≠ 0 ∧ Tendsto (fun z ↦ (z - (p : ℂ)) * f z) (𝓝[≠] (p : ℂ)) (𝓝 c)) ∧
        f 0 = 0 ∧ deriv f 0 = 1 := by rfl

/-- Principal-part characterization of `IsMeromorphicNormalized`: `f ∈ A(p)` if and only if
`p ∈ (0, 1)`, `f 0 = 0`, `deriv f 0 = 1`, and `f(z) = c / (z - p) + g(z)` on
`Metric.ball 0 1 \ {(p : ℂ)}` for some nonzero `c : ℂ` and `g` holomorphic on `Metric.ball 0 1`. -/
theorem isMeromorphicNormalized_iff_exists_principalPart {p : ℝ} {f : ℂ → ℂ} :
    IsMeromorphicNormalized p f ↔
      p ∈ Set.Ioo 0 1 ∧
        (∃ c : ℂ, c ≠ 0 ∧ ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball 0 1) ∧
          ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {(p : ℂ)}, f z = c / (z - (p : ℂ)) + g z) ∧
        f 0 = 0 ∧ deriv f 0 = 1 := by
  refine ⟨fun ⟨hp, hdiff, ⟨c, hc, hlim⟩, h0, hd0⟩ ↦ ⟨hp, ?_, h0, hd0⟩,
    fun ⟨hp, ⟨c, hc, g, hg, heq⟩, h0, hd0⟩ ↦ ⟨hp, ?_, ?_, h0, hd0⟩⟩
  · have hp_ball : (p : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hp.1.le]
      exact hp.2
    have hp_nhds : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (p : ℂ) := isOpen_ball.mem_nhds hp_ball
    let F : ℂ → ℂ := Function.update (fun z ↦ (z - (p : ℂ)) * f z) (p : ℂ) c
    have hF_diff_sdiff : DifferentiableOn ℂ F (Metric.ball 0 1 \ {(p : ℂ)}) :=
      ((differentiableOn_id.sub (differentiableOn_const (p : ℂ))).mul hdiff).congr
        fun z hz ↦ Function.update_of_ne hz.2 _ _
    have hF_cont : ContinuousAt F (p : ℂ) := continuousAt_update_same.mpr hlim
    have hF_diff : DifferentiableOn ℂ F (Metric.ball 0 1) :=
      (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hp_nhds).mp
        ⟨hF_diff_sdiff, hF_cont⟩
    refine ⟨c, hc, dslope F (p : ℂ), (Complex.differentiableOn_dslope hp_nhds).mpr hF_diff,
      fun z hz ↦ ?_⟩
    have hzp : z - (p : ℂ) ≠ 0 := sub_ne_zero.mpr hz.2
    have hsl := sub_smul_dslope F (p : ℂ) z
    dsimp only [F] at hsl
    rw [smul_eq_mul, Function.update_of_ne hz.2, Function.update_self] at hsl
    rw [div_add' _ _ _ hzp, eq_div_iff hzp]
    linear_combination -hsl
  · have hdiv : DifferentiableOn ℂ (fun z : ℂ ↦ c / (z - (p : ℂ)))
        (Metric.ball 0 1 \ {(p : ℂ)}) :=
      (differentiableOn_const c).div
        (differentiableOn_id.sub (differentiableOn_const (p : ℂ)))
        fun _ hz ↦ sub_ne_zero.mpr hz.2
    exact (hdiv.add (hg.mono sdiff_subset)).congr heq
  · have hp_ball : (p : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hp.1.le]
      exact hp.2
    have hg_cont : ContinuousAt g (p : ℂ) :=
      (hg.differentiableAt (isOpen_ball.mem_nhds hp_ball)).continuousAt
    have hsub_t : Tendsto (fun z : ℂ ↦ z - (p : ℂ)) (𝓝[≠] (p : ℂ))
        (𝓝 ((p : ℂ) - (p : ℂ))) :=
      ((continuous_id'.sub continuous_const).continuousAt).tendsto.mono_left nhdsWithin_le_nhds
    rw [sub_self] at hsub_t
    have hlim_add : Tendsto (fun z : ℂ ↦ c + (z - (p : ℂ)) * g z) (𝓝[≠] (p : ℂ)) (𝓝 c) := by
      simpa using tendsto_const_nhds.add (hsub_t.mul (hg_cont.tendsto.mono_left nhdsWithin_le_nhds))
    refine ⟨c, hc, hlim_add.congr' ?_⟩
    filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hp_ball), self_mem_nhdsWithin]
      with z hz hne
    have hzp : z - (p : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    rw [heq z ⟨hz, hne⟩]
    field_simp [hzp]

/-- Congruence of `IsMeromorphicNormalized p` under agreement on `Metric.ball 0 1 \ {(p : ℂ)}`. -/
theorem IsMeromorphicNormalized.congr {p : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsMeromorphicNormalized p f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1 \ {(p : ℂ)})) :
    IsMeromorphicNormalized p f₂ := by
  obtain ⟨hp, hdiff, ⟨c, hc, hlim⟩, h0, hd0⟩ := hf
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 \ {(p : ℂ)} :=
    ⟨mem_ball_self one_pos,
      fun h ↦ hp.1.ne (Complex.ofReal_eq_zero.mp (mem_singleton_iff.mp h).symm).symm⟩
  have hp_ball : (p : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hp.1.le]
    exact hp.2
  have hopen : IsOpen (Metric.ball (0 : ℂ) 1 \ {(p : ℂ)}) := isOpen_ball.sdiff isClosed_singleton
  refine ⟨hp, hdiff.congr heq.symm, ⟨c, hc, hlim.congr' ?_⟩,
    (heq h0_mem).symm.trans h0,
    (heq.eventuallyEq_of_mem (hopen.mem_nhds h0_mem)).deriv_eq.symm.trans hd0⟩
  filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hp_ball), self_mem_nhdsWithin]
    with z hz hne
  rw [heq ⟨hz, hne⟩]

/-- Normalized meromorphic schlicht class $\mathcal{S}(p)$: functions in `IsMeromorphicNormalized p`
that are injective on `Metric.ball 0 1 \ {(p : ℂ)}`. -/
def IsMeromorphicSchlicht (p : ℝ) (f : ℂ → ℂ) : Prop :=
  IsMeromorphicNormalized p f ∧ Set.InjOn f (Metric.ball 0 1 \ {(p : ℂ)})

/-- Definitional unfolding of `IsMeromorphicSchlicht`. -/
theorem isMeromorphicSchlicht_def (p : ℝ) (f : ℂ → ℂ) :
    IsMeromorphicSchlicht p f ↔
      IsMeromorphicNormalized p f ∧ Set.InjOn f (Metric.ball 0 1 \ {(p : ℂ)}) := by rfl

/-- Simp characterization of `IsMeromorphicSchlicht`. -/
@[simp, grind =]
theorem isMeromorphicSchlicht_iff {p : ℝ} {f : ℂ → ℂ} :
    IsMeromorphicSchlicht p f ↔
      IsMeromorphicNormalized p f ∧ Set.InjOn f (Metric.ball 0 1 \ {(p : ℂ)}) := by rfl

/-- Every `f` in `IsMeromorphicSchlicht p` has nonvanishing derivative throughout
`Metric.ball 0 1 \ {(p : ℂ)}`. -/
theorem IsMeromorphicSchlicht.deriv_ne_zero {p : ℝ} {f : ℂ → ℂ}
    (hf : IsMeromorphicSchlicht p f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {(p : ℂ)}) :
    deriv f z ≠ 0 :=
  TauCeti.deriv_ne_zero_of_injOn hf.1.2.1 (isOpen_ball.sdiff isClosed_singleton) hf.2 hz

private lemma deriv_meromorphicKoebe_and_second (p : ℝ) {z : ℂ}
    (hzp : z ≠ (p : ℂ)) (h1pz : 1 - (p : ℂ) * z ≠ 0) :
    deriv (meromorphicKoebe p) z =
        (p : ℂ) ^ 2 * (1 - z ^ 2) / ((z - (p : ℂ)) * (1 - (p : ℂ) * z)) ^ 2 ∧
      deriv (deriv (meromorphicKoebe p)) z =
        ((-2 * (p : ℂ) ^ 2 * z) * ((z - (p : ℂ)) * (1 - (p : ℂ) * z)) ^ 2 -
          (p : ℂ) ^ 2 * (1 - z ^ 2) *
            (2 * ((z - (p : ℂ)) * (1 - (p : ℂ) * z)) * (1 + (p : ℂ) ^ 2 - 2 * (p : ℂ) * z))) /
            (((z - (p : ℂ)) * (1 - (p : ℂ) * z)) ^ 2) ^ 2 := by
  let D : ℂ → ℂ := fun w ↦ (w - (p : ℂ)) * (1 - (p : ℂ) * w)
  let Ω : Set ℂ := {w : ℂ | w ≠ (p : ℂ) ∧ 1 - (p : ℂ) * w ≠ 0}
  have hΩ : IsOpen Ω :=
    isOpen_ne.inter (isOpen_ne.preimage (continuous_const.sub (continuous_const.mul continuous_id)))
  have hD_deriv : ∀ w : ℂ, HasDerivAt D (1 + (p : ℂ) ^ 2 - 2 * (p : ℂ) * w) w := fun w ↦ by
    have h1 : HasDerivAt (fun u : ℂ ↦ u - (p : ℂ)) 1 w := (hasDerivAt_id w).sub_const _
    have h2 : HasDerivAt (fun u : ℂ ↦ 1 - (p : ℂ) * u) (-(p : ℂ)) w := by
      simpa using ((hasDerivAt_id w).const_mul (p : ℂ)).const_sub 1
    exact (h1.mul h2).congr_deriv (by ring)
  exact deriv_and_deriv_deriv_of_hasDerivAt (Ω := Ω) hΩ (meromorphicKoebe p)
    (fun w ↦ (p : ℂ) ^ 2 * (1 - w ^ 2) / D w ^ 2)
    (fun w ↦ ((-2 * (p : ℂ) ^ 2 * w) * D w ^ 2 -
      (p : ℂ) ^ 2 * (1 - w ^ 2) * (2 * D w * (1 + (p : ℂ) ^ 2 - 2 * (p : ℂ) * w))) / (D w ^ 2) ^ 2)
    (fun w hw ↦ by
      have hDw : D w ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hw.1) hw.2
      have hnum : HasDerivAt (fun u : ℂ ↦ -(p : ℂ) * u) (-(p : ℂ)) w := by
        simpa using (hasDerivAt_id w).const_mul (-(p : ℂ))
      refine (hnum.fun_div (hD_deriv w) hDw).congr_deriv ?_
      dsimp [D]
      congr 1
      ring)
    (fun w hw ↦ by
      have hDw : D w ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hw.1) hw.2
      have hN : HasDerivAt (fun u : ℂ ↦ (p : ℂ) ^ 2 * (1 - u ^ 2)) (-2 * (p : ℂ) ^ 2 * w) w :=
        (((hasDerivAt_pow 2 w).const_sub 1).const_mul ((p : ℂ) ^ 2)).congr_deriv (by ring)
      have hE : HasDerivAt (fun u : ℂ ↦ D u ^ 2)
          (2 * D w * (1 + (p : ℂ) ^ 2 - 2 * (p : ℂ) * w)) w :=
        ((hD_deriv w).pow 2).congr_deriv (by ring)
      exact hN.fun_div hE (pow_ne_zero 2 hDw))
    ⟨hzp, h1pz⟩

private lemma one_sub_pole_mul_ne_zero {p : ℝ} (hp : p ∈ Set.Ioo 0 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - (p : ℂ) * z ≠ 0 := by
  refine one_sub_ne_zero_of_norm_lt_one ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.1.le]
  nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz, hp.1, hp.2]

/-- For every `p ∈ Set.Ioo 0 1`, `meromorphicKoebe p` belongs to `IsMeromorphicNormalized p`. -/
theorem isMeromorphicNormalized_meromorphicKoebe {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    IsMeromorphicNormalized p (meromorphicKoebe p) := by
  have hden : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {(p : ℂ)},
      (z - (p : ℂ)) * (1 - (p : ℂ) * z) ≠ 0 :=
    fun z hz ↦ mul_ne_zero (sub_ne_zero.mpr hz.2) (one_sub_pole_mul_ne_zero hp hz.1)
  have hdiff : DifferentiableOn ℂ (meromorphicKoebe p) (Metric.ball 0 1 \ {(p : ℂ)}) :=
    ((differentiableOn_const _).mul differentiableOn_id).div
      ((differentiableOn_id.sub (differentiableOn_const _)).mul
        ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))) hden
  have h1p2 : 1 - p ^ 2 ≠ 0 := by nlinarith [hp.1, hp.2]
  have h1p2C : 1 - (p : ℂ) * (p : ℂ) ≠ 0 := by
    have hcast : 1 - (p : ℂ) * (p : ℂ) = ((1 - p ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast]
    exact_mod_cast h1p2
  have hres_ne : (-(p ^ 2 / (1 - p ^ 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hp.1.ne') h1p2)
  have hcont_at : ContinuousAt (fun z : ℂ ↦ -(p : ℂ) * z / (1 - (p : ℂ) * z)) (p : ℂ) :=
    ((continuous_const.mul continuous_id).continuousAt).div
      ((continuous_const.sub (continuous_const.mul continuous_id)).continuousAt) h1p2C
  have hlim : Tendsto (fun z ↦ (z - (p : ℂ)) * meromorphicKoebe p z) (𝓝[≠] (p : ℂ))
      (𝓝 ((-(p ^ 2 / (1 - p ^ 2) : ℝ) : ℂ))) := by
    have hval : -(p : ℂ) * (p : ℂ) / (1 - (p : ℂ) * (p : ℂ)) =
        (-(p ^ 2 / (1 - p ^ 2) : ℝ) : ℂ) := by
      push_cast
      ring
    refine (hval ▸ hcont_at.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hne
    have hzp : z - (p : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    rw [meromorphicKoebe_apply]
    by_cases h1pz : 1 - (p : ℂ) * z = 0
    · simp [h1pz]
    · field_simp [hzp, h1pz]
  have hd0 : deriv (meromorphicKoebe p) 0 = 1 := by
    have hp0 : (0 : ℂ) ≠ (p : ℂ) := by exact_mod_cast hp.1.ne
    rw [(deriv_meromorphicKoebe_and_second p hp0 (by simp)).1]
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.1.ne'
    field_simp [hpC]
    ring
  exact ⟨hp, hdiff, ⟨_, hres_ne, hlim⟩, meromorphicKoebe_zero p, hd0⟩

/-- For every `p ∈ Set.Ioo 0 1`, `meromorphicKoebe p` belongs to the meromorphic schlicht class
`IsMeromorphicSchlicht p` ($\mathcal{S}(p)$). -/
theorem isMeromorphicSchlicht_meromorphicKoebe {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    IsMeromorphicSchlicht p (meromorphicKoebe p) := by
  refine ⟨isMeromorphicNormalized_meromorphicKoebe hp, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_⟩
  have hd₁ : (z₁ - (p : ℂ)) * (1 - (p : ℂ) * z₁) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hz₁.2) (one_sub_pole_mul_ne_zero hp hz₁.1)
  have hd₂ : (z₂ - (p : ℂ)) * (1 - (p : ℂ) * z₂) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hz₂.2) (one_sub_pole_mul_ne_zero hp hz₂.1)
  rw [meromorphicKoebe_apply, meromorphicKoebe_apply, div_eq_div_iff hd₁ hd₂] at heq
  have hfac : (p : ℂ) ^ 2 * (z₁ - z₂) * (1 - z₁ * z₂) = 0 := by linear_combination heq
  have hp2 : (p : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.1.ne')
  have hprod : 1 - z₁ * z₂ ≠ 0 := by
    refine one_sub_ne_zero_of_norm_lt_one ?_
    rw [norm_mul]
    nlinarith [norm_nonneg z₁, norm_nonneg z₂, mem_ball_zero_iff.mp hz₁.1,
      mem_ball_zero_iff.mp hz₂.1]
  rcases mul_eq_zero.mp hfac with h12 | h3
  · exact sub_eq_zero.mp ((mul_eq_zero.mp h12).resolve_left hp2)
  · exact absurd h3 hprod

/-- The raw meromorphic concavity expression
$$P_f(z) = -\left(1 + z \frac{f''(z)}{f'(z)} + \frac{z + p}{z - p} -
\frac{1 + p z}{1 - p z}\right)$$
away from the simple pole $z = p$. -/
noncomputable def meromorphicConcavityRaw (p : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(1 + z * (deriv (deriv f) z / deriv f z) + (z + (p : ℂ)) / (z - (p : ℂ)) -
    (1 + (p : ℂ) * z) / (1 - (p : ℂ) * z))

/-- Function-level unfolding of `meromorphicConcavityRaw`. -/
theorem meromorphicConcavityRaw_def (p : ℝ) (f : ℂ → ℂ) :
    meromorphicConcavityRaw p f = fun z ↦
      -(1 + z * (deriv (deriv f) z / deriv f z) + (z + (p : ℂ)) / (z - (p : ℂ)) -
        (1 + (p : ℂ) * z) / (1 - (p : ℂ) * z)) := by rfl

/-- Pointwise evaluation formula for `meromorphicConcavityRaw`. -/
@[simp, grind =]
theorem meromorphicConcavityRaw_apply (p : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    meromorphicConcavityRaw p f z =
      -(1 + z * (deriv (deriv f) z / deriv f z) + (z + (p : ℂ)) / (z - (p : ℂ)) -
        (1 + (p : ℂ) * z) / (1 - (p : ℂ) * z)) := by rfl

/-- Congruence of `meromorphicConcavityRaw` on any open set `Ω`. -/
theorem meromorphicConcavityRaw_congr_of_isOpen {Ω : Set ℂ} (hΩ : IsOpen Ω) {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ Ω) (p : ℝ) :
    Set.EqOn (meromorphicConcavityRaw p f₁) (meromorphicConcavityRaw p f₂) Ω := by
  have hd : Set.EqOn (deriv f₁) (deriv f₂) Ω :=
    fun _ hz ↦ (heq.eventuallyEq_of_mem (hΩ.mem_nhds hz)).deriv_eq
  intro z hz
  rw [meromorphicConcavityRaw_apply, meromorphicConcavityRaw_apply, hd hz,
    (hd.eventuallyEq_of_mem (hΩ.mem_nhds hz)).deriv_eq]

/-- Exact evaluation `meromorphicConcavityRaw p (meromorphicKoebe p) z = (1 + z ^ 2) / (1 - z ^ 2)`
on `Metric.ball 0 1 \ {(p : ℂ)}` for `p ∈ Set.Ioo 0 1`. -/
theorem meromorphicConcavityRaw_meromorphicKoebe {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {(p : ℂ)}) :
    meromorphicConcavityRaw p (meromorphicKoebe p) z = (1 + z ^ 2) / (1 - z ^ 2) := by
  have hzp : z - (p : ℂ) ≠ 0 := sub_ne_zero.mpr hz.2
  have h1pz : 1 - (p : ℂ) * z ≠ 0 := one_sub_pole_mul_ne_zero hp hz.1
  obtain ⟨hd1, hd2⟩ := deriv_meromorphicKoebe_and_second p hz.2 h1pz
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.1.ne'
  have hlt : ‖z ^ 2‖ < 1 := by
    rw [norm_pow]
    nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz.1]
  have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_ne_zero_of_norm_lt_one hlt
  have h1zp : 1 - z * (p : ℂ) ≠ 0 := by
    convert h1pz using 2
    ring
  rw [meromorphicConcavityRaw_apply, hd1, hd2]
  field_simp [hpC, hzp, h1pz, h1zp, h1z2]
  ring

/-- Meromorphic concave class $\mathrm{Co}(p)$ via Pfaltzgraff–Pinchuk's analytic characterization
(`\label{Eq-1.2}`, `main.tex:L131-L141`): `f ∈ S(p)` together with a holomorphic extension `P` of
`meromorphicConcavityRaw p f` across `p` on `Metric.ball 0 1` having strictly positive real part,
`P 0 = 1`, and `P p = (1 + p ^ 2) / (1 - p ^ 2)`. -/
def IsMeromorphicConcave (p : ℝ) (f : ℂ → ℂ) : Prop :=
  IsMeromorphicSchlicht p f ∧
    ∃ P : ℂ → ℂ, DifferentiableOn ℂ P (Metric.ball 0 1) ∧
      Set.EqOn P (meromorphicConcavityRaw p f) (Metric.ball 0 1 \ {(p : ℂ)}) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (P z).re) ∧
      P 0 = 1 ∧ P (p : ℂ) = (((1 + p ^ 2) / (1 - p ^ 2) : ℝ) : ℂ)

/-- Definitional unfolding of `IsMeromorphicConcave`. -/
theorem isMeromorphicConcave_def (p : ℝ) (f : ℂ → ℂ) :
    IsMeromorphicConcave p f ↔
      IsMeromorphicSchlicht p f ∧
        ∃ P : ℂ → ℂ, DifferentiableOn ℂ P (Metric.ball 0 1) ∧
          Set.EqOn P (meromorphicConcavityRaw p f) (Metric.ball 0 1 \ {(p : ℂ)}) ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (P z).re) ∧
          P 0 = 1 ∧ P (p : ℂ) = (((1 + p ^ 2) / (1 - p ^ 2) : ℝ) : ℂ) := by rfl

/-- Simp characterization of `IsMeromorphicConcave`. -/
@[simp, grind =]
theorem isMeromorphicConcave_iff {p : ℝ} {f : ℂ → ℂ} :
    IsMeromorphicConcave p f ↔
      IsMeromorphicSchlicht p f ∧
        ∃ P : ℂ → ℂ, DifferentiableOn ℂ P (Metric.ball 0 1) ∧
          Set.EqOn P (meromorphicConcavityRaw p f) (Metric.ball 0 1 \ {(p : ℂ)}) ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < (P z).re) ∧
          P 0 = 1 ∧ P (p : ℂ) = (((1 + p ^ 2) / (1 - p ^ 2) : ℝ) : ℂ) := by rfl

/-- For every `p ∈ Set.Ioo 0 1`, `meromorphicKoebe p` belongs to `IsMeromorphicConcave p`
($k_p \in \mathrm{Co}(p)$). -/
theorem isMeromorphicConcave_meromorphicKoebe {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    IsMeromorphicConcave p (meromorphicKoebe p) := by
  have hz2_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_pow]
    nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
  have h1z2 : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - z ^ 2 ≠ 0 :=
    fun z hz ↦ one_sub_ne_zero_of_norm_lt_one (mem_ball_zero_iff.mp (hz2_ball z hz))
  have hp_val : ((1 : ℂ) + (p : ℂ) ^ 2) / (1 - (p : ℂ) ^ 2) =
      (((1 + p ^ 2) / (1 - p ^ 2) : ℝ) : ℂ) := by
    push_cast
    rfl
  refine ⟨isMeromorphicSchlicht_meromorphicKoebe hp, fun z : ℂ ↦ (1 + z ^ 2) / (1 - z ^ 2),
    ((differentiableOn_const 1).add (differentiableOn_id.pow 2)).div
      ((differentiableOn_const 1).sub (differentiableOn_id.pow 2)) h1z2,
    fun z hz ↦ (meromorphicConcavityRaw_meromorphicKoebe hp hz).symm,
    fun z hz ↦ ?_, by norm_num, hp_val⟩
  have hlt : ‖z ^ 2‖ < 1 := mem_ball_zero_iff.mp (hz2_ball z hz)
  exact (div_pos (sub_pos.mpr hlt) (by linarith [norm_nonneg (z ^ 2)])).trans_le
    (Complex.re_one_add_div_one_sub_ge (hz2_ball z hz))

/-- The disc-complement meromorphic Möbius map $m_p(z) = -p z / (z - p)$, which maps
$\mathbb{D} \setminus \{p\}$ conformally onto the exterior of a closed disc. -/
noncomputable def meromorphicMoebius (p : ℝ) (z : ℂ) : ℂ :=
  -(p : ℂ) * z / (z - (p : ℂ))

/-- Function-level unfolding of `meromorphicMoebius`. -/
theorem meromorphicMoebius_def (p : ℝ) :
    meromorphicMoebius p = fun z ↦ -(p : ℂ) * z / (z - (p : ℂ)) := by rfl

/-- Pointwise evaluation formula for `meromorphicMoebius`. -/
@[simp, grind =]
theorem meromorphicMoebius_apply (p : ℝ) (z : ℂ) :
    meromorphicMoebius p z = -(p : ℂ) * z / (z - (p : ℂ)) := by rfl

/-- `meromorphicMoebius p` vanishes at the origin. -/
theorem meromorphicMoebius_zero (p : ℝ) : meromorphicMoebius p 0 = 0 := by
  simp [meromorphicMoebius_apply]

private lemma deriv_meromorphicMoebius_and_second (p : ℝ) {z : ℂ} (hzp : z ≠ (p : ℂ)) :
    deriv (meromorphicMoebius p) z = (p : ℂ) ^ 2 / (z - (p : ℂ)) ^ 2 ∧
      deriv (deriv (meromorphicMoebius p)) z = -2 * (p : ℂ) ^ 2 / (z - (p : ℂ)) ^ 3 := by
  refine deriv_and_deriv_deriv_of_hasDerivAt (Ω := {w : ℂ | w ≠ (p : ℂ)}) isOpen_ne
    (meromorphicMoebius p) (fun w ↦ (p : ℂ) ^ 2 / (w - (p : ℂ)) ^ 2)
    (fun w ↦ -2 * (p : ℂ) ^ 2 / (w - (p : ℂ)) ^ 3) ?_ ?_ hzp
  · intro w hw
    have hw_sub : w - (p : ℂ) ≠ 0 := sub_ne_zero.mpr hw
    have hnum : HasDerivAt (fun u : ℂ ↦ -(p : ℂ) * u) (-(p : ℂ)) w := by
      simpa using (hasDerivAt_id' w).const_mul (-(p : ℂ))
    refine (hnum.fun_div ((hasDerivAt_id' w).sub_const (p : ℂ)) hw_sub).congr_deriv ?_
    congr 1
    ring
  · intro w hw
    have hw_sub : w - (p : ℂ) ≠ 0 := sub_ne_zero.mpr hw
    have hsq : HasDerivAt (fun u : ℂ ↦ (u - (p : ℂ)) ^ 2) (2 * (w - (p : ℂ))) w :=
      (((hasDerivAt_id' w).sub_const (p : ℂ)).pow 2).congr_deriv (by ring)
    refine ((hasDerivAt_const w ((p : ℂ) ^ 2)).fun_div hsq (pow_ne_zero 2 hw_sub)).congr_deriv ?_
    field_simp [hw_sub]
    ring

/-- For every `p ∈ Set.Ioo 0 1`, `meromorphicMoebius p` belongs to `IsMeromorphicNormalized p`. -/
theorem isMeromorphicNormalized_meromorphicMoebius {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    IsMeromorphicNormalized p (meromorphicMoebius p) := by
  have hden : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {(p : ℂ)}, z - (p : ℂ) ≠ 0 :=
    fun _ hz ↦ sub_ne_zero.mpr hz.2
  have hdiff : DifferentiableOn ℂ (meromorphicMoebius p) (Metric.ball 0 1 \ {(p : ℂ)}) :=
    ((differentiableOn_const _).mul differentiableOn_id).div
      (differentiableOn_id.sub (differentiableOn_const _)) hden
  have hres_ne : (-(p ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast neg_ne_zero.mpr (pow_ne_zero 2 hp.1.ne')
  have hcont_at : ContinuousAt (fun z : ℂ ↦ -(p : ℂ) * z) (p : ℂ) :=
    (continuous_const.mul continuous_id).continuousAt
  have hlim : Tendsto (fun z ↦ (z - (p : ℂ)) * meromorphicMoebius p z) (𝓝[≠] (p : ℂ))
      (𝓝 ((-(p ^ 2 : ℝ) : ℂ))) := by
    have hval : -(p : ℂ) * (p : ℂ) = (-(p ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    refine (hval ▸ hcont_at.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hne
    have hzp : z - (p : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    rw [meromorphicMoebius_apply]
    field_simp [hzp]
  have hd0 : deriv (meromorphicMoebius p) 0 = 1 := by
    have hp0 : (0 : ℂ) ≠ (p : ℂ) := by exact_mod_cast hp.1.ne
    rw [(deriv_meromorphicMoebius_and_second p hp0).1]
    have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.1.ne'
    field_simp [hpC]
    ring
  exact ⟨hp, hdiff, ⟨_, hres_ne, hlim⟩, meromorphicMoebius_zero p, hd0⟩

/-- For every `p ∈ Set.Ioo 0 1`, `meromorphicMoebius p` belongs to `IsMeromorphicSchlicht p`. -/
theorem isMeromorphicSchlicht_meromorphicMoebius {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    IsMeromorphicSchlicht p (meromorphicMoebius p) := by
  refine ⟨isMeromorphicNormalized_meromorphicMoebius hp, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_⟩
  have hd₁ : z₁ - (p : ℂ) ≠ 0 := sub_ne_zero.mpr hz₁.2
  have hd₂ : z₂ - (p : ℂ) ≠ 0 := sub_ne_zero.mpr hz₂.2
  rw [meromorphicMoebius_apply, meromorphicMoebius_apply, div_eq_div_iff hd₁ hd₂] at heq
  have hfac : (p : ℂ) ^ 2 * (z₁ - z₂) = 0 := by linear_combination heq
  have hp2 : (p : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast hp.1.ne')
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hp2)

/-- Exact evaluation of `meromorphicConcavityRaw p (meromorphicMoebius p) z` as
`(1 + p * z) / (1 - p * z)` away from `z = p` for `p ∈ Set.Ioo 0 1`. -/
theorem meromorphicConcavityRaw_meromorphicMoebius {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1 \ {(p : ℂ)}) :
    meromorphicConcavityRaw p (meromorphicMoebius p) z =
      (1 + (p : ℂ) * z) / (1 - (p : ℂ) * z) := by
  have hzp : z - (p : ℂ) ≠ 0 := sub_ne_zero.mpr hz.2
  have h1pz : 1 - (p : ℂ) * z ≠ 0 := one_sub_pole_mul_ne_zero hp hz.1
  obtain ⟨hd1, hd2⟩ := deriv_meromorphicMoebius_and_second p hz.2
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.1.ne'
  rw [meromorphicConcavityRaw_apply, hd1, hd2]
  field_simp [hpC, hzp, h1pz]
  ring

/-- For every `p ∈ Set.Ioo 0 1`, `meromorphicMoebius p` belongs to `IsMeromorphicConcave p`
($m_p \in \mathrm{Co}(p)$). -/
theorem isMeromorphicConcave_meromorphicMoebius {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    IsMeromorphicConcave p (meromorphicMoebius p) := by
  have hpz_ball : ∀ z ∈ Metric.ball (0 : ℂ) 1, (p : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.1.le]
    nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz, hp.1, hp.2]
  have h1pz : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - (p : ℂ) * z ≠ 0 :=
    fun z hz ↦ one_sub_pole_mul_ne_zero hp hz
  have hp_val : ((1 : ℂ) + (p : ℂ) * (p : ℂ)) / (1 - (p : ℂ) * (p : ℂ)) =
      (((1 + p ^ 2) / (1 - p ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  refine ⟨isMeromorphicSchlicht_meromorphicMoebius hp,
    fun z : ℂ ↦ (1 + (p : ℂ) * z) / (1 - (p : ℂ) * z),
    ((differentiableOn_const 1).add ((differentiableOn_const (p : ℂ)).mul differentiableOn_id)).div
      ((differentiableOn_const 1).sub ((differentiableOn_const (p : ℂ)).mul differentiableOn_id))
      h1pz,
    fun z hz ↦ (meromorphicConcavityRaw_meromorphicMoebius hp hz).symm,
    fun z hz ↦ ?_, by norm_num, hp_val⟩
  have hlt : ‖(p : ℂ) * z‖ < 1 := mem_ball_zero_iff.mp (hpz_ball z hz)
  exact (div_pos (sub_pos.mpr hlt) (by linarith [norm_nonneg ((p : ℂ) * z)])).trans_le
    (Complex.re_one_add_div_one_sub_ge (hpz_ball z hz))

/-- Guarded meromorphic concavity predicate on `Metric.ball (0 : ℂ) r` (`\label{Def-1.1}`,
`main.tex:L142-L148`): `deriv f` is nonvanishing on `Metric.ball 0 r \ {(p : ℂ)}` and
`meromorphicConcavityRaw p f` admits a holomorphic extension across `p` (when `p < r`) to all of
`Metric.ball 0 r` with strictly positive real part. -/
def IsMeromorphicConcaveAtRadius (p : ℝ) (f : ℂ → ℂ) (r : ℝ) : Prop :=
  (∀ z ∈ Metric.ball (0 : ℂ) r \ {(p : ℂ)}, deriv f z ≠ 0) ∧
    ∃ P : ℂ → ℂ, DifferentiableOn ℂ P (Metric.ball 0 r) ∧
      Set.EqOn P (meromorphicConcavityRaw p f) (Metric.ball 0 r \ {(p : ℂ)}) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, 0 < (P z).re

/-- Definitional unfolding of `IsMeromorphicConcaveAtRadius`. -/
theorem isMeromorphicConcaveAtRadius_def (p : ℝ) (f : ℂ → ℂ) (r : ℝ) :
    IsMeromorphicConcaveAtRadius p f r ↔
      (∀ z ∈ Metric.ball (0 : ℂ) r \ {(p : ℂ)}, deriv f z ≠ 0) ∧
        ∃ P : ℂ → ℂ, DifferentiableOn ℂ P (Metric.ball 0 r) ∧
          Set.EqOn P (meromorphicConcavityRaw p f) (Metric.ball 0 r \ {(p : ℂ)}) ∧
          ∀ z ∈ Metric.ball (0 : ℂ) r, 0 < (P z).re := by rfl

/-- Simp characterization of `IsMeromorphicConcaveAtRadius`. -/
@[simp, grind =]
theorem isMeromorphicConcaveAtRadius_iff {p : ℝ} {f : ℂ → ℂ} {r : ℝ} :
    IsMeromorphicConcaveAtRadius p f r ↔
      (∀ z ∈ Metric.ball (0 : ℂ) r \ {(p : ℂ)}, deriv f z ≠ 0) ∧
        ∃ P : ℂ → ℂ, DifferentiableOn ℂ P (Metric.ball 0 r) ∧
          Set.EqOn P (meromorphicConcavityRaw p f) (Metric.ball 0 r \ {(p : ℂ)}) ∧
          ∀ z ∈ Metric.ball (0 : ℂ) r, 0 < (P z).re := by rfl

/-- Monotonicity of `IsMeromorphicConcaveAtRadius` with respect to decreasing radius. -/
theorem IsMeromorphicConcaveAtRadius.mono {p : ℝ} {f : ℂ → ℂ} {r₁ r₂ : ℝ}
    (hf : IsMeromorphicConcaveAtRadius p f r₂) (hr : r₁ ≤ r₂) :
    IsMeromorphicConcaveAtRadius p f r₁ := by
  obtain ⟨hdf, P, hPdiff, hPeq, hPre⟩ := hf
  exact ⟨fun z hz ↦ hdf z ⟨Metric.ball_subset_ball hr hz.1, hz.2⟩,
    P, hPdiff.mono (Metric.ball_subset_ball hr),
    fun z hz ↦ hPeq ⟨Metric.ball_subset_ball hr hz.1, hz.2⟩,
    fun z hz ↦ hPre z (Metric.ball_subset_ball hr hz)⟩

/-- Below the pole (`r ≤ p` with `p ∈ Set.Ioo 0 1`), `IsMeromorphicConcaveAtRadius p f r` for a
function holomorphic on `Metric.ball 0 r` reduces directly to `deriv f z ≠ 0` and
`0 < (meromorphicConcavityRaw p f z).re` on `Metric.ball 0 r`. -/
theorem isMeromorphicConcaveAtRadius_iff_of_le_pole {p r : ℝ} {f : ℂ → ℂ}
    (hp : p ∈ Set.Ioo 0 1) (hr : r ≤ p) (hf : DifferentiableOn ℂ f (Metric.ball 0 r)) :
    IsMeromorphicConcaveAtRadius p f r ↔
      ∀ z ∈ Metric.ball (0 : ℂ) r, deriv f z ≠ 0 ∧ 0 < (meromorphicConcavityRaw p f z).re := by
  have hsdiff : Metric.ball (0 : ℂ) r \ {(p : ℂ)} = Metric.ball (0 : ℂ) r := by
    ext z
    simp only [Set.mem_sdiff, mem_singleton_iff, and_iff_left_iff_imp]
    intro hz hzp
    have hlt := mem_ball_zero_iff.mp hz
    rw [hzp, Complex.norm_real, Real.norm_of_nonneg hp.1.le] at hlt
    linarith
  refine ⟨fun ⟨hdf, P, _, hPeq, hPre⟩ z hz ↦ ?_, fun h ↦ ?_⟩
  · rw [hsdiff] at hdf hPeq
    exact ⟨hdf z hz, hPeq hz ▸ hPre z hz⟩
  · rw [isMeromorphicConcaveAtRadius_iff, hsdiff]
    have hdf : ∀ z ∈ Metric.ball (0 : ℂ) r, deriv f z ≠ 0 := fun z hz ↦ (h z hz).1
    have hd1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 r) := hf.deriv isOpen_ball
    have hd2 : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 r) := hd1.deriv isOpen_ball
    have hzp : ∀ z ∈ Metric.ball (0 : ℂ) r, z - (p : ℂ) ≠ 0 := fun z hz h0 ↦ by
      have hlt := mem_ball_zero_iff.mp hz
      rw [sub_eq_zero.mp h0, Complex.norm_real, Real.norm_of_nonneg hp.1.le] at hlt
      linarith
    have h1pz : ∀ z ∈ Metric.ball (0 : ℂ) r, 1 - (p : ℂ) * z ≠ 0 :=
      fun z hz ↦ one_sub_pole_mul_ne_zero hp (Metric.ball_subset_ball (hr.trans hp.2.le) hz)
    have hraw_diff : DifferentiableOn ℂ (meromorphicConcavityRaw p f) (Metric.ball 0 r) :=
      ((((differentiableOn_const 1).add (differentiableOn_id.mul (hd2.div hd1 hdf))).add
        ((differentiableOn_id.add (differentiableOn_const _)).div
          (differentiableOn_id.sub (differentiableOn_const _)) hzp)).sub
        (((differentiableOn_const 1).add ((differentiableOn_const _).mul differentiableOn_id)).div
          ((differentiableOn_const 1).sub ((differentiableOn_const _).mul differentiableOn_id))
          h1pz)).neg
    exact ⟨hdf, meromorphicConcavityRaw p f, hraw_diff, Set.eqOn_refl _ _, fun z hz ↦ (h z hz).2⟩

/-- Every `f` in `IsMeromorphicConcave p` satisfies `IsMeromorphicConcaveAtRadius p f 1`. -/
theorem IsMeromorphicConcave.isMeromorphicConcaveAtRadius_one {p : ℝ} {f : ℂ → ℂ}
    (hf : IsMeromorphicConcave p f) : IsMeromorphicConcaveAtRadius p f 1 := by
  obtain ⟨hs, P, hPdiff, hPeq, hPre, -, -⟩ := hf
  exact ⟨fun _ hz ↦ hs.deriv_ne_zero hz, P, hPdiff, hPeq, hPre⟩

/-- The meromorphic radius of concavity $R_{\mathrm{Co}(p)}(\mathcal{F})$ of a family
`F : Set (ℂ → ℂ)` on `(0, 1]` (`\label{Def-1.1}`, `main.tex:L142-L148`). -/
noncomputable def radiusOfConcavityMeromorphic (p : ℝ) (F : Set (ℂ → ℂ)) : ℝ :=
  sSup {r : ℝ | r ∈ Set.Ioc 0 1 ∧ ∀ f ∈ F, IsMeromorphicConcaveAtRadius p f r}

/-- Definitional formula for `radiusOfConcavityMeromorphic`. -/
theorem radiusOfConcavityMeromorphic_def (p : ℝ) (F : Set (ℂ → ℂ)) :
    radiusOfConcavityMeromorphic p F =
      sSup {r : ℝ | r ∈ Set.Ioc 0 1 ∧ ∀ f ∈ F, IsMeromorphicConcaveAtRadius p f r} := by rfl

/-- The set of admissible meromorphic concavity radii in `Set.Ioc 0 1` is bounded above by `1`. -/
theorem bddAbove_meromorphicConcavityRadii (p : ℝ) (F : Set (ℂ → ℂ)) :
    BddAbove {r : ℝ | r ∈ Set.Ioc 0 1 ∧ ∀ f ∈ F, IsMeromorphicConcaveAtRadius p f r} :=
  ⟨1, fun _ hr ↦ hr.1.2⟩

/-- `radiusOfConcavityMeromorphic p F` is always nonnegative. -/
theorem radiusOfConcavityMeromorphic_nonneg (p : ℝ) (F : Set (ℂ → ℂ)) :
    0 ≤ radiusOfConcavityMeromorphic p F :=
  Real.sSup_nonneg fun _ hr ↦ hr.1.1.le

/-- `radiusOfConcavityMeromorphic p F` never exceeds `1`. -/
theorem radiusOfConcavityMeromorphic_le_one (p : ℝ) (F : Set (ℂ → ℂ)) :
    radiusOfConcavityMeromorphic p F ≤ 1 :=
  Real.sSup_le (fun _ hr ↦ hr.1.2) zero_le_one

/-- Lower bound for `radiusOfConcavityMeromorphic` from any admissible radius `r ∈ Set.Ioc 0 1`. -/
theorem le_radiusOfConcavityMeromorphic {p r : ℝ} {F : Set (ℂ → ℂ)}
    (hr : r ∈ Set.Ioc 0 1) (hF : ∀ f ∈ F, IsMeromorphicConcaveAtRadius p f r) :
    r ≤ radiusOfConcavityMeromorphic p F :=
  le_csSup (bddAbove_meromorphicConcavityRadii p F) ⟨hr, hF⟩

/-- Antitonicity of `radiusOfConcavityMeromorphic` under inclusion `F₁ ⊆ F₂`. -/
theorem radiusOfConcavityMeromorphic_anti {p : ℝ} {F₁ F₂ : Set (ℂ → ℂ)} (hsub : F₁ ⊆ F₂) :
    radiusOfConcavityMeromorphic p F₂ ≤ radiusOfConcavityMeromorphic p F₁ := by
  let S₁ := {r : ℝ | r ∈ Set.Ioc 0 1 ∧ ∀ f ∈ F₁, IsMeromorphicConcaveAtRadius p f r}
  let S₂ := {r : ℝ | r ∈ Set.Ioc 0 1 ∧ ∀ f ∈ F₂, IsMeromorphicConcaveAtRadius p f r}
  rcases S₂.eq_empty_or_nonempty with hemp | hne
  · change sSup S₂ ≤ radiusOfConcavityMeromorphic p F₁
    rw [hemp, Real.sSup_empty]
    exact radiusOfConcavityMeromorphic_nonneg p F₁
  · exact csSup_le_csSup (bddAbove_meromorphicConcavityRadii p F₁) hne
      fun _ hr ↦ ⟨hr.1, fun f hf ↦ hr.2 f (hsub hf)⟩

/-- Benchmark evaluation: for every `p ∈ Set.Ioo 0 1`, `{meromorphicKoebe p}` has meromorphic
radius of concavity `1`. -/
theorem radiusOfConcavityMeromorphic_meromorphicKoebe {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    radiusOfConcavityMeromorphic p {meromorphicKoebe p} = 1 := by
  refine le_antisymm (radiusOfConcavityMeromorphic_le_one p _)
    (le_radiusOfConcavityMeromorphic ⟨zero_lt_one, le_rfl⟩ fun f hf ↦ ?_)
  rw [mem_singleton_iff.mp hf]
  exact (isMeromorphicConcave_meromorphicKoebe hp).isMeromorphicConcaveAtRadius_one

end Papers.arxiv_2408_15544
