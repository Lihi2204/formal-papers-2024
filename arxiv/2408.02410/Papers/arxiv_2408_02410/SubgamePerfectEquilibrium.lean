module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hana Krakovská, Rudolf Hanel, and Mark Broom,
"Fairness in Multi-Proposer-Multi-Responder Ultimatum Game", arXiv:2408.02410 (v1, 2024-08-05),
https://arxiv.org/abs/2408.02410. Original paper copyright (c) 2024 Hana Krakovská, Rudolf Hanel,
and Mark Broom, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors or licensor is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2408_02410.GeneralESS
public import Papers.arxiv_2408_02410.GeneralProposer

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Implicit Calculus Bridges and General $(K, L)$ Subgame-Perfect Nash Equilibrium

Formalization of the implicit-function first- and second-derivative bridges for the responder ESS
map $s \mapsto p^*(s)$ and the headline general $(K, L)$ subgame-perfect Nash equilibrium (SPNE)
existence and uniqueness theorems (`arXiv:2408.02410v1`, `main.tex` lines 305–362 and
`supplementary.tex` lines 303–496):
- exact implicit differentiation of $s' \mapsto C(s')$, $s' \mapsto p^*(s')$, and proposer $i$'s
  stage-1 payoff $x \mapsto \Pi_{P,i}((s_{-i}, x), \sigma_{\mathrm{ESS}}(s_{-i}, x))$ via
  `HasDerivAt`, connecting `proposerFirstDerivAt` and `proposerSecondDerivAt` directly to `deriv`
  and `deriv ∘ deriv`;
- strict global unilateral best-response optimality of $s^*(K, L)$ (`equilibriumOffer K L`) across
  all $x \in [0, 1]$ (including corner/kink regimes where $p_i^* = 0$ or $p_i^* = 1$);
- necessity via Fermat's interior extremum theorem showing that every non-zero SPNE under ESS
  responder play is interior, satisfies `IsInteriorProposerStationary`, and equals
  `fun _ ↦ equilibriumOffer K L`;
- complete characterization and uniqueness of `IsSubgamePerfectEquilibrium` under
  `responderESSContingentStrategy K L`, with equilibrium payoffs matching
  `equilibriumProposerPayoff K L` and `equilibriumResponderPayoff K L`.

## Main declarations

- `Papers.arxiv_2408_02410.proposerFirstDerivAt`,
  `Papers.arxiv_2408_02410.hasDerivAt_proposerPayoff_update`,
  `Papers.arxiv_2408_02410.hasDerivAt_deriv_proposerPayoff_update`,
  `Papers.arxiv_2408_02410.deriv_deriv_proposerPayoff_equilibriumOffer`: implicit-function
  `HasDerivAt` bridges for first and second proposer payoff derivatives.
- `Papers.arxiv_2408_02410.equilibriumOffer_proposerPayoff_eq`,
  `Papers.arxiv_2408_02410.equilibriumOffer_responderPayoff_eq`,
  `Papers.arxiv_2408_02410.proposerPayoff_update_equilibriumOffer_lt`,
  `Papers.arxiv_2408_02410.isSubgamePerfectEquilibrium_equilibriumOffer_of_ess`,
  `Papers.arxiv_2408_02410.isSubgamePerfectEquilibrium_equilibriumOffer`: global $[0, 1]$
  sufficiency and closed-form equilibrium payoff evaluations.
- `Papers.arxiv_2408_02410.isInteriorProposerStationary_of_isSubgamePerfectEquilibrium`,
  `Papers.arxiv_2408_02410.isSubgamePerfectEquilibrium_nonzero_iff`,
  `Papers.arxiv_2408_02410.isSubgamePerfectEquilibrium_responderESSContingentStrategy_iff`,
  `Papers.arxiv_2408_02410.existsUnique_isSubgamePerfectEquilibrium`: necessity, characterization,
  and uniqueness of the general $(K, L)$ subgame-perfect Nash equilibrium.

## Source correspondence

Anchored to `main.tex` (`\label{sec:generalPR}`, lines 305–362) and `supplementary.tex`
(`\label{app:subs_symmetry}`, lines
303–496).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_02410

/-! ### 1. Implicit-Function `HasDerivAt` Bridges for Proposer Payoffs -/

section ImplicitProposerCalculus

/-- Exact first derivative $\frac{\partial \Pi_{P,i}}{\partial s_i}$ (`supplementary.tex`
eqs. (29) and (34)) along proposer $i$'s offer under interior responder ESS play. -/
noncomputable def proposerFirstDerivAt (K L : ℕ) (s p : Fin K → ℝ) (C : ℝ) (i : Fin K) : ℝ :=
  let g : Fin K → ℝ := fun j ↦ -1 / propCurvatureWeight L (p j)
  let H : ℝ := ∑ j : Fin K, g j / s j
  (g i * C / (s i ^ 2 * H)) *
    ((g i / s i - H) * ((L : ℝ) * (1 - p i) ^ (L - 1) - C) - p i)

/-- Definitional equality for `proposerFirstDerivAt`. -/
theorem proposerFirstDerivAt_def (K L : ℕ) (s p : Fin K → ℝ) (C : ℝ) (i : Fin K) :
    proposerFirstDerivAt K L s p C i =
      let g : Fin K → ℝ := fun j ↦ -1 / propCurvatureWeight L (p j)
      let H : ℝ := ∑ j : Fin K, g j / s j
      (g i * C / (s i ^ 2 * H)) *
        ((g i / s i - H) * ((L : ℝ) * (1 - p i) ^ (L - 1) - C) - p i) := rfl

private lemma hasDerivAt_responderESS_on_nhds {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {s : Fin K → ℝ} (hs : s ∈ offerSet K) (hne : s ≠ 0) {i : Fin K} (hsi : s i ∈ Set.Ioo 0 1)
    (hp_pos : ∀ j : Fin K, 0 < responderESSVector K L s j) :
    ∃ U : Set ℝ, IsOpen U ∧ s i ∈ U ∧ U ⊆ Set.Ioo 0 1 ∧
      ∀ x ∈ U,
        let s' := Function.update s i x
        let p' := responderESSVector K L s'
        let C' := responderESSConstant K L s'
        let g : Fin K → ℝ := fun j ↦ -1 / propCurvatureWeight L (p' j)
        let H : ℝ := ∑ j : Fin K, g j / s' j
        let dC : ℝ := (1 / H) * (g i * C' / x ^ 2)
        (∀ j : Fin K, 0 < s' j) ∧
        (∀ j : Fin K, p' j ∈ Set.Ioo 0 1) ∧
        0 < C' ∧
        (∀ j : Fin K, s' j * symmWeightFn L (p' j) = C') ∧
        HasDerivAt (fun z ↦ responderESSConstant K L (Function.update s i z)) dC x ∧
        (∀ j : Fin K, j ≠ i →
          HasDerivAt (fun z ↦ responderESSVector K L (Function.update s i z) j)
            ((g j / s j) * dC) x) ∧
        HasDerivAt (fun z ↦ responderESSVector K L (Function.update s i z) i)
          ((g i / x) * dC - g i * C' / x ^ 2) x ∧
        HasDerivAt (fun z ↦ proposerPayoff (Function.update s i z)
          (responderESSContingentStrategy K L (Function.update s i z)) i)
          (proposerFirstDerivAt K L s' p' C' i) x := by
  set p0 := responderESSVector K L s
  set C0 := responderESSConstant K L s
  have hp0_mem := responderESSVector_mem_simplexSet hK hL hs hne
  obtain ⟨hC0_pos, hcomp0⟩ := responderESSVector_complementarity hK hL hs hne
  have hrel0 : ∀ j : Fin K, s j * symmWeightFn L (p0 j) = C0 := fun j ↦ by
    rcases hcomp0 j with ⟨h0, _⟩ | ⟨_, heq⟩
    · linarith [hp_pos j]
    · exact heq
  have hp0_Ioo : ∀ j : Fin K, p0 j ∈ Set.Ioo 0 1 := by
    intro j
    obtain ⟨k, hkj⟩ : ∃ k : Fin K, k ≠ j := by
      by_cases hj0 : j.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ hj0 (congrArg Fin.val h).symm⟩
    have hpair : p0 j + p0 k ≤ ∑ m, p0 m := by
      rw [← Finset.sum_pair hkj.symm]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ ↦ hp0_mem.1 m
    exact ⟨hp_pos j, by linarith [hp0_mem.2, hp_pos k]⟩
  have hs_pos : ∀ j : Fin K, 0 < s j := fun j ↦ by
    by_contra hle0
    have hsj0 : s j = 0 := le_antisymm (not_lt.mp hle0) (mem_offerSet_iff.mp hs j).1
    have h0 := hrel0 j; rw [hsj0, zero_mul] at h0; linarith
  have hratio0 : ∀ j : Fin K, C0 / s j ∈ Set.Ioo 1 (L : ℝ) := fun j ↦ by
    have heq : C0 / s j = symmWeightFn L (p0 j) := by
      rw [← hrel0 j, mul_div_cancel_left₀ _ (hs_pos j).ne']
    rw [heq]
    have h1 : symmWeightFn L 1 < symmWeightFn L (p0 j) :=
      symmWeightFn_strictAntiOn hL ⟨(hp0_Ioo j).1.le, (hp0_Ioo j).2.le⟩ ⟨zero_le_one, le_rfl⟩
        (hp0_Ioo j).2
    have h2 : symmWeightFn L (p0 j) < symmWeightFn L 0 :=
      symmWeightFn_strictAntiOn hL ⟨le_rfl, zero_le_one⟩ ⟨(hp0_Ioo j).1.le, (hp0_Ioo j).2.le⟩
        (hp0_Ioo j).1
    rw [symmWeightFn_one (by omega)] at h1
    rw [symmWeightFn_zero] at h2
    exact ⟨h1, h2⟩
  let Ψ : ℝ → ℝ := fun c ↦ 1 - ∑ j ∈ Finset.univ.erase i, clampedInvSymmWeight L (c / s j)
  let Φ : ℝ → ℝ := fun c ↦ c / symmWeightFn L (Ψ c)
  let q : ℝ → Fin K → ℝ :=
    fun c ↦ Function.update (fun j ↦ clampedInvSymmWeight L (c / s j)) i (Ψ c)
  have hΨ_C0 : Ψ C0 = p0 i := by
    have hcongr : ∑ j ∈ Finset.univ.erase i, clampedInvSymmWeight L (C0 / s j) =
        ∑ j ∈ Finset.univ.erase i, p0 j :=
      Finset.sum_congr rfl fun j _ ↦ by
        have heq : C0 / s j = symmWeightFn L (p0 j) := by
          rw [← hrel0 j, mul_div_cancel_left₀ _ (hs_pos j).ne']
        rw [heq, clampedInvSymmWeight_symmWeightFn hL ⟨(hp0_Ioo j).1.le, (hp0_Ioo j).2.le⟩]
    dsimp only [Ψ]
    rw [hcongr]
    have htot := Finset.add_sum_erase Finset.univ p0 (Finset.mem_univ i)
    linarith [hp0_mem.2]
  have hΦ_C0 : Φ C0 = s i := by
    dsimp only [Φ]
    rw [hΨ_C0, ← hrel0 i,
      mul_div_cancel_right₀ _ (symmWeightFn_bounds hL ⟨(hp0_Ioo i).1.le, (hp0_Ioo i).2.le⟩).2.2.ne']
  have hΨ_deriv : ∀ c : ℝ,
      (∀ j ∈ Finset.univ.erase i, c / s j ∈ Set.Ioo 1 (L : ℝ)) →
      HasDerivAt Ψ
        (-∑ j ∈ Finset.univ.erase i, (-1 / propCurvatureWeight L (q c j)) / s j) c := by
    intro c hcj
    have hsum : HasDerivAt (fun c' ↦ ∑ j ∈ Finset.univ.erase i, clampedInvSymmWeight L (c' / s j))
        (∑ j ∈ Finset.univ.erase i,
          (-1 / propCurvatureWeight L (clampedInvSymmWeight L (c / s j))) * (1 / s j)) c :=
      HasDerivAt.fun_sum fun j hj ↦ by
        have hlin : HasDerivAt (fun c' : ℝ ↦ c' / s j) (1 / s j) c :=
          (hasDerivAt_id' c).div_const (s j)
        have hinv := hasDerivAt_clampedInvSymmWeight hL (hcj j hj)
        exact hinv.comp c hlin
    refine ((hasDerivAt_const c (1 : ℝ)).sub hsum).congr_deriv ?_
    rw [zero_sub]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [q, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    ring
  have hΦ_deriv : ∀ c : ℝ, 0 < c →
      (∀ j ∈ Finset.univ.erase i, c / s j ∈ Set.Ioo 1 (L : ℝ)) →
      Ψ c ∈ Set.Ioo 0 1 →
      let x := Φ c
      let s' := Function.update s i x
      let g : Fin K → ℝ := fun j ↦ -1 / propCurvatureWeight L (q c j)
      let H : ℝ := ∑ j : Fin K, g j / s' j
      HasDerivAt Φ ((x ^ 2 * H) / (g i * c)) c ∧ 0 < (x ^ 2 * H) / (g i * c) := by
    intro c hc_pos hcj hΨc
    dsimp only
    have hqi_eq : q c i = Ψ c := by simp [q]
    have hf_pos : 0 < symmWeightFn L (Ψ c) :=
      (symmWeightFn_bounds hL ⟨hΨc.1.le, hΨc.2.le⟩).2.2
    have hx_pos : 0 < Φ c := div_pos hc_pos hf_pos
    have hcurv_pos : ∀ j : Fin K, 0 < propCurvatureWeight L (q c j) := fun j ↦ by
      by_cases hji : j = i
      · subst hji; rw [hqi_eq]; exact (propCurvatureWeight_bounds hL ⟨hΨc.1.le, hΨc.2.le⟩).2
      · simp only [q, Function.update_of_ne hji]
        have hj_mem := hcj j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        exact (propCurvatureWeight_bounds hL
          (clampedInvSymmWeight_spec hL hj_mem.1.le hj_mem.2.le).1).2
    have hg_neg : ∀ j : Fin K, -1 / propCurvatureWeight L (q c j) < 0 := fun j ↦
      div_neg_of_neg_of_pos (by norm_num) (hcurv_pos j)
    have hs'_pos : ∀ j : Fin K, 0 < Function.update s i (Φ c) j := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simpa using hx_pos
      · simpa [hji] using hs_pos j
    set g : Fin K → ℝ := fun j ↦ -1 / propCurvatureWeight L (q c j)
    set s' : Fin K → ℝ := Function.update s i (Φ c)
    set H : ℝ := ∑ j : Fin K, g j / s' j
    have hH_neg : H < 0 :=
      Finset.sum_neg (fun j _ ↦ div_neg_of_neg_of_pos (hg_neg j) (hs'_pos j))
        ⟨i, Finset.mem_univ i⟩
    have hpos_der : 0 < ((Φ c) ^ 2 * H) / (g i * c) :=
      div_pos_of_neg_of_neg
        (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hx_pos.ne') hH_neg)
        (mul_neg_of_neg_of_pos (hg_neg i) hc_pos)
    have hdΨ := hΨ_deriv c hcj
    have hdfΨ : HasDerivAt (fun c' ↦ symmWeightFn L (Ψ c'))
        ((-propCurvatureWeight L (Ψ c)) * (-∑ j ∈ Finset.univ.erase i, g j / s j)) c :=
      (hasDerivAt_symmWeightFn hL (Ψ c)).comp c hdΨ
    have hdΦ := (hasDerivAt_id c).div hdfΨ hf_pos.ne'
    refine ⟨hdΦ.congr_deriv ?_, hpos_der⟩
    have hH_split : H = g i / Φ c + ∑ j ∈ Finset.univ.erase i, g j / s j := by
      dsimp only [H, s']
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ g j / Function.update s i (Φ c) j)
        (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hgi_val : g i = -1 / propCurvatureWeight L (Ψ c) := by dsimp [g]; rw [hqi_eq]
    have hcurv_i_ne : propCurvatureWeight L (Ψ c) ≠ 0 :=
      (propCurvatureWeight_bounds hL ⟨hΨc.1.le, hΨc.2.le⟩).2.ne'
    have hΦ_def : Φ c = c / symmWeightFn L (Ψ c) := rfl
    dsimp only [id]
    rw [hH_split, hgi_val, hΦ_def, hqi_eq]
    field_simp [hf_pos.ne', hc_pos.ne', hcurv_i_ne]
    ring
  have hev_ratio : ∀ᶠ c in nhds C0, ∀ j ∈ Finset.univ.erase i, c / s j ∈ Set.Ioo 1 (L : ℝ) := by
    rw [Finset.eventually_all]
    intro j _
    exact (isOpen_Ioo.preimage (continuous_id.div_const (s j))).eventually_mem (hratio0 j)
  have hΨ_cont_C0 : ContinuousAt Ψ C0 :=
    (hΨ_deriv C0 fun j _ ↦ hratio0 j).continuousAt
  have hev_Ψ : ∀ᶠ c in nhds C0, Ψ c ∈ Set.Ioo 0 1 :=
    hΨ_cont_C0.eventually (isOpen_Ioo.eventually_mem (hΨ_C0 ▸ hp0_Ioo i))
  have hΦ_cont_C0 : ContinuousAt Φ C0 :=
    (hΦ_deriv C0 hC0_pos (fun j _ ↦ hratio0 j) (hΨ_C0 ▸ hp0_Ioo i)).1.continuousAt
  have hev_Φ : ∀ᶠ c in nhds C0, Φ c ∈ Set.Ioo 0 1 :=
    hΦ_cont_C0.eventually (isOpen_Ioo.eventually_mem (hΦ_C0 ▸ hsi))
  have hev_all : ∀ᶠ c in nhds C0,
      0 < c ∧ (∀ j ∈ Finset.univ.erase i, c / s j ∈ Set.Ioo 1 (L : ℝ)) ∧
        Ψ c ∈ Set.Ioo 0 1 ∧ Φ c ∈ Set.Ioo 0 1 :=
    (isOpen_Ioi.eventually_mem hC0_pos).and (hev_ratio.and (hev_Ψ.and hev_Φ))
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.eventually_nhds_iff_ball.mp hev_all
  set δ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hIcc_sub : Set.Icc (C0 - δ) (C0 + δ) ⊆ Metric.ball C0 r := by
    intro c hc
    dsimp only [δ] at hc
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hq_ess : ∀ c ∈ Metric.ball C0 r,
      responderESSVector K L (Function.update s i (Φ c)) = q c ∧
        responderESSConstant K L (Function.update s i (Φ c)) = c ∧
        ∀ j : Fin K, q c j ∈ Set.Ioo 0 1 := by
    intro c hc
    obtain ⟨hc_pos, hcj, hΨc, hΦc⟩ := hr_ball c hc
    set s' := Function.update s i (Φ c)
    have hs'_mem : s' ∈ offerSet K := by
      rw [mem_offerSet_iff]; intro j
      by_cases hji : j = i
      · subst hji; simpa [s'] using ⟨hΦc.1.le, hΦc.2.le⟩
      · simpa [s', hji] using mem_offerSet_iff.mp hs j
    have hs'_ne : s' ≠ 0 := by
      intro h0
      have hi0 := congr_fun h0 i
      simp only [s', Function.update_self, Pi.zero_apply] at hi0
      linarith [hΦc.1]
    have hq_Ioo : ∀ j : Fin K, q c j ∈ Set.Ioo 0 1 := by
      intro j
      by_cases hji : j = i
      · subst hji; simpa [q] using hΨc
      · simp only [q, Function.update_of_ne hji]
        have hj_mem := hcj j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        have hpos : clampedInvSymmWeight L (L : ℝ) < clampedInvSymmWeight L (c / s j) :=
          clampedInvSymmWeight_strictAntiOn hL ⟨hj_mem.1.le, hj_mem.2.le⟩
            ⟨by exact_mod_cast (by omega : 1 ≤ L), le_rfl⟩ hj_mem.2
        have hlt1 : clampedInvSymmWeight L (c / s j) < clampedInvSymmWeight L 1 :=
          clampedInvSymmWeight_strictAntiOn hL
            ⟨le_rfl, by exact_mod_cast (by omega : 1 ≤ L)⟩ ⟨hj_mem.1.le, hj_mem.2.le⟩ hj_mem.1
        rw [clampedInvSymmWeight_eq_zero_of_ge hL le_rfl] at hpos
        have hc1 : clampedInvSymmWeight L 1 = 1 := by
          simpa only [symmWeightFn_one (by omega : 1 ≤ L)] using
            clampedInvSymmWeight_symmWeightFn hL (x := 1) ⟨zero_le_one, le_rfl⟩
        rw [hc1] at hlt1
        exact ⟨hpos, hlt1⟩
    have hq_mem : q c ∈ simplexSet K := by
      refine ⟨fun j ↦ (hq_Ioo j).1.le, ?_⟩
      rw [← Finset.add_sum_erase Finset.univ (q c) (Finset.mem_univ i)]
      have herase : ∑ j ∈ Finset.univ.erase i, q c j =
          ∑ j ∈ Finset.univ.erase i, clampedInvSymmWeight L (c / s j) :=
        Finset.sum_congr rfl fun j hj ↦ by
          simp only [q, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      simp only [q, Function.update_self] at herase ⊢
      rw [herase]; dsimp [Ψ]; ring
    have hrel_c : ∀ j : Fin K, s' j * symmWeightFn L (q c j) = c := by
      intro j
      by_cases hji : j = i
      · subst hji
        simp only [s', q, Function.update_self, Φ]
        exact div_mul_cancel₀ c (symmWeightFn_bounds hL ⟨hΨc.1.le, hΨc.2.le⟩).2.2.ne'
      · simp only [s', q, Function.update_of_ne hji]
        have hj_mem := hcj j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
        rw [(clampedInvSymmWeight_spec hL hj_mem.1.le hj_mem.2.le).2,
          mul_div_cancel₀ _ (hs_pos j).ne']
    have hess : GameTheory.IsMultiplayerESSOn (simplexSet K)
        (multiResponderSubgamePayoff K L s') (q c) :=
      (isMultiplayerESSOn_offerSet_iff hK hL hs'_mem hs'_ne).mpr
        ⟨hq_mem, c, hc_pos, fun j ↦ Or.inr ⟨(hq_Ioo j).1, hrel_c j⟩⟩
    have hvec := (eq_responderESSVector_of_isMultiplayerESSOn hK hL hs'_mem hs'_ne hess).symm
    have hconst : responderESSConstant K L s' = c := by
      rw [responderESSConstant_def, hvec,
        show (∑ j : Fin K, q c j * (s' j * symmWeightFn L (q c j))) = ∑ j : Fin K, q c j * c from
          Finset.sum_congr rfl fun j _ ↦ by rw [hrel_c j],
        ← Finset.sum_mul, hq_mem.2, one_mul]
    exact ⟨hvec, hconst, hq_Ioo⟩
  have hΦ_contOn : ContinuousOn Φ (Set.Icc (C0 - δ) (C0 + δ)) := by
    intro c hc
    obtain ⟨hc_pos, hcj, hΨc, _⟩ := hr_ball c (hIcc_sub hc)
    exact (hΦ_deriv c hc_pos hcj hΨc).1.continuousAt.continuousWithinAt
  have hΦ_strictMono : StrictMonoOn Φ (Set.Icc (C0 - δ) (C0 + δ)) := by
    intro c₁ hc₁ c₂ hc₂ hlt
    obtain ⟨hc₁_pos, hcj₁, hΨc₁, _⟩ := hr_ball c₁ (hIcc_sub hc₁)
    obtain ⟨_, hcj₂, hΨc₂, _⟩ := hr_ball c₂ (hIcc_sub hc₂)
    have hΨ_le : Ψ c₁ ≤ Ψ c₂ := by
      dsimp only [Ψ]
      refine sub_le_sub_left (Finset.sum_le_sum fun j hj ↦ ?_) 1
      exact clampedInvSymmWeight_antitoneOn hL (hcj₁ j hj).1.le (hcj₂ j hj).1.le
        (div_le_div_of_nonneg_right hlt.le (hs_pos j).le)
    have hf₂_pos : 0 < symmWeightFn L (Ψ c₂) :=
      (symmWeightFn_bounds hL ⟨hΨc₂.1.le, hΨc₂.2.le⟩).2.2
    have hf_ge : symmWeightFn L (Ψ c₂) ≤ symmWeightFn L (Ψ c₁) := by
      rcases eq_or_lt_of_le hΨ_le with heq | hstrict
      · rw [heq]
      · exact (symmWeightFn_strictAntiOn hL ⟨hΨc₁.1.le, hΨc₁.2.le⟩ ⟨hΨc₂.1.le, hΨc₂.2.le⟩
          hstrict).le
    have hdiv1 : c₁ / symmWeightFn L (Ψ c₁) ≤ c₁ / symmWeightFn L (Ψ c₂) :=
      div_le_div_of_nonneg_left hc₁_pos.le hf₂_pos hf_ge
    have hdiv2 : c₁ / symmWeightFn L (Ψ c₂) < c₂ / symmWeightFn L (Ψ c₂) :=
      div_lt_div_of_pos_right hlt hf₂_pos
    exact hdiv1.trans_lt hdiv2
  set U := Set.Ioo (Φ (C0 - δ)) (Φ (C0 + δ))
  have hC0_mem_Icc : C0 ∈ Set.Icc (C0 - δ) (C0 + δ) := ⟨by linarith, by linarith⟩
  have hleft_mem : C0 - δ ∈ Set.Icc (C0 - δ) (C0 + δ) := ⟨le_rfl, by linarith⟩
  have hright_mem : C0 + δ ∈ Set.Icc (C0 - δ) (C0 + δ) := ⟨by linarith, le_rfl⟩
  have hsi_mem_U : s i ∈ U := by
    rw [← hΦ_C0]
    exact ⟨hΦ_strictMono hleft_mem hC0_mem_Icc (by linarith),
      hΦ_strictMono hC0_mem_Icc hright_mem (by linarith)⟩
  have hU_sub : U ⊆ Set.Ioo 0 1 := by
    intro x hx
    have hlo := (hr_ball (C0 - δ) (hIcc_sub hleft_mem)).2.2.2.1
    have hhi := (hr_ball (C0 + δ) (hIcc_sub hright_mem)).2.2.2.2
    exact ⟨hlo.trans hx.1, hx.2.trans hhi⟩
  let γ : ℝ → ℝ := fun z ↦ responderESSConstant K L (Function.update s i z)
  have hγ_inv : ∀ z ∈ U,
      γ z ∈ Set.Ioo (C0 - δ) (C0 + δ) ∧ Φ (γ z) = z ∧
        responderESSVector K L (Function.update s i z) = q (γ z) ∧
        ∀ j : Fin K, q (γ z) j ∈ Set.Ioo 0 1 := by
    intro z hz
    obtain ⟨c, hc_Icc, hΦc_eq⟩ := intermediate_value_Icc (by linarith : C0 - δ ≤ C0 + δ)
      hΦ_contOn ⟨hz.1.le, hz.2.le⟩
    have hc_Ioo : c ∈ Set.Ioo (C0 - δ) (C0 + δ) := by
      dsimp only [U] at hz
      refine ⟨lt_of_le_of_ne hc_Icc.1 ?_, lt_of_le_of_ne hc_Icc.2 ?_⟩
      · intro heq; rw [heq, hΦc_eq] at hz; exact hz.1.false
      · intro heq; rw [← heq, hΦc_eq] at hz; exact hz.2.false
    obtain ⟨hvec, hconst, hq_Ioo⟩ := hq_ess c (hIcc_sub hc_Icc)
    rw [hΦc_eq] at hvec hconst
    dsimp only [γ]
    rw [hconst]
    exact ⟨hc_Ioo, hΦc_eq, hvec, hq_Ioo⟩
  have hγ_cont : ∀ z ∈ U, ContinuousAt γ z := by
    intro z hz
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨hc_Ioo, hΦc_eq, _, _⟩ := hγ_inv z hz
    set c := γ z
    let η := min (ε / 2) (min (c - (C0 - δ)) ((C0 + δ) - c))
    have hη_pos : 0 < η :=
      lt_min (half_pos hε) (lt_min (sub_pos.mpr hc_Ioo.1) (sub_pos.mpr hc_Ioo.2))
    have hc_sub_mem : c - η ∈ Set.Icc (C0 - δ) (C0 + δ) := by
      have h1 : η ≤ c - (C0 - δ) := (min_le_right _ _).trans (min_le_left _ _)
      exact ⟨by linarith, by linarith [hc_Ioo.2]⟩
    have hc_add_mem : c + η ∈ Set.Icc (C0 - δ) (C0 + δ) := by
      have h2 : η ≤ (C0 + δ) - c := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hc_Ioo.1], by linarith⟩
    have hc_mem : c ∈ Set.Icc (C0 - δ) (C0 + δ) := ⟨hc_Ioo.1.le, hc_Ioo.2.le⟩
    have hΦ_lt : Φ (c - η) < z := by
      rw [← hΦc_eq]; exact hΦ_strictMono hc_sub_mem hc_mem (by linarith)
    have hΦ_gt : z < Φ (c + η) := by
      rw [← hΦc_eq]; exact hΦ_strictMono hc_mem hc_add_mem (by linarith)
    have hV_nhds : U ∩ Set.Ioo (Φ (c - η)) (Φ (c + η)) ∈ nhds z :=
      (isOpen_Ioo.inter isOpen_Ioo).mem_nhds ⟨hz, hΦ_lt, hΦ_gt⟩
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hV_nhds
    refine ⟨ρ, hρ_pos, fun z' hz' ↦ ?_⟩
    obtain ⟨hz'_U, hz'_Ioo⟩ := hρ_sub hz'
    obtain ⟨hc'_Ioo, hΦc'_eq, _, _⟩ := hγ_inv z' hz'_U
    have hc'_mem : γ z' ∈ Set.Icc (C0 - δ) (C0 + δ) := ⟨hc'_Ioo.1.le, hc'_Ioo.2.le⟩
    have hlo : c - η < γ z' := by
      by_contra hle
      have := hΦ_strictMono.monotoneOn hc'_mem hc_sub_mem (not_lt.mp hle)
      linarith [hz'_Ioo.1, hΦc'_eq]
    have hhi : γ z' < c + η := by
      by_contra hge
      have := hΦ_strictMono.monotoneOn hc_add_mem hc'_mem (not_lt.mp hge)
      linarith [hz'_Ioo.2, hΦc'_eq]
    have hη_le : η ≤ ε / 2 := min_le_left _ _
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  refine ⟨U, isOpen_Ioo, hsi_mem_U, hU_sub, fun x hx ↦ ?_⟩
  dsimp only
  obtain ⟨hc_Ioo, hΦc_eq, hvec_x, hq_Ioo_x⟩ := hγ_inv x hx
  set c := γ x
  have hc_ball : c ∈ Metric.ball C0 r := hIcc_sub ⟨hc_Ioo.1.le, hc_Ioo.2.le⟩
  obtain ⟨hc_pos, hcj, hΨc, _⟩ := hr_ball c hc_ball
  set s' := Function.update s i x
  set p' := responderESSVector K L s'
  have hp'_eq : p' = q c := hvec_x
  have hx_Ioo := hU_sub hx
  have hs'_pos : ∀ j : Fin K, 0 < s' j := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa [s'] using hx_Ioo.1
    · simpa [s', hji] using hs_pos j
  have hp'_Ioo : ∀ j : Fin K, p' j ∈ Set.Ioo 0 1 := fun j ↦ hp'_eq ▸ hq_Ioo_x j
  have hs'_mem : s' ∈ offerSet K := by
    rw [mem_offerSet_iff]; intro j
    by_cases hji : j = i
    · subst hji; simpa [s'] using ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩
    · simpa [s', hji] using mem_offerSet_iff.mp hs j
  have hs'_ne : s' ≠ 0 := by
    intro h0; have := congr_fun h0 i; simp [s'] at this; linarith [hx_Ioo.1]
  obtain ⟨_, hcomp'⟩ := responderESSVector_complementarity hK hL hs'_mem hs'_ne
  have hrel' : ∀ j : Fin K, s' j * symmWeightFn L (p' j) = c := fun j ↦ by
    rcases hcomp' j with ⟨h0, _⟩ | ⟨_, heq⟩
    · linarith [(hp'_Ioo j).1]
    · exact heq
  set g : Fin K → ℝ := fun j ↦ -1 / propCurvatureWeight L (p' j)
  set H : ℝ := ∑ j : Fin K, g j / s' j
  set dC : ℝ := (1 / H) * (g i * c / x ^ 2)
  have hcurv_pos : ∀ j : Fin K, 0 < propCurvatureWeight L (p' j) := fun j ↦
    (propCurvatureWeight_bounds hL ⟨(hp'_Ioo j).1.le, (hp'_Ioo j).2.le⟩).2
  have hg_neg : ∀ j : Fin K, g j < 0 := fun j ↦
    div_neg_of_neg_of_pos (by norm_num) (hcurv_pos j)
  have hH_neg : H < 0 :=
    Finset.sum_neg (fun j _ ↦ div_neg_of_neg_of_pos (hg_neg j) (hs'_pos j))
      ⟨i, Finset.mem_univ i⟩
  obtain ⟨hdΦ_raw, _⟩ := hΦ_deriv c hc_pos hcj hΨc
  have hdΦ : HasDerivAt Φ ((x ^ 2 * H) / (g i * c)) c := by
    refine hdΦ_raw.congr_deriv ?_
    dsimp only [H, g, s']
    simp only [hp'_eq, hΦc_eq]
  have hdΦ_ne : (x ^ 2 * H) / (g i * c) ≠ 0 := by
    have hnum : x ^ 2 * H < 0 := mul_neg_of_pos_of_neg (sq_pos_of_ne_zero hx_Ioo.1.ne') hH_neg
    have hden : g i * c < 0 := mul_neg_of_neg_of_pos (hg_neg i) hc_pos
    exact (div_pos_of_neg_of_neg hnum hden).ne'
  have hΦγ_ev : ∀ᶠ z in nhds x, Φ (γ z) = z := by
    filter_upwards [isOpen_Ioo.eventually_mem hx] with z hz
    exact (hγ_inv z hz).2.1
  have hdγ : HasDerivAt γ dC x := by
    refine (HasDerivAt.of_local_left_inverse (hγ_cont x hx) hdΦ hdΦ_ne hΦγ_ev).congr_deriv ?_
    dsimp only [dC]
    field_simp [hx_Ioo.1.ne', hH_neg.ne, (hg_neg i).ne, hc_pos.ne']
  have hdpj : ∀ j : Fin K, j ≠ i →
      HasDerivAt (fun z ↦ responderESSVector K L (Function.update s i z) j)
        ((g j / s j) * dC) x := by
    intro j hji
    have hj_mem := hcj j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
    have hcomp_j : HasDerivAt (fun z ↦ clampedInvSymmWeight L (γ z / s j))
        ((-1 / propCurvatureWeight L (clampedInvSymmWeight L (c / s j))) * (dC / s j)) x := by
      have hlin : HasDerivAt (fun z ↦ γ z / s j) (dC / s j) x := hdγ.div_const (s j)
      have hinv := hasDerivAt_clampedInvSymmWeight hL hj_mem
      exact hinv.comp x hlin
    have hev_j : ∀ᶠ z in nhds x,
        responderESSVector K L (Function.update s i z) j =
          clampedInvSymmWeight L (γ z / s j) := by
      filter_upwards [isOpen_Ioo.eventually_mem hx] with z hz
      rw [(hγ_inv z hz).2.2.1]
      simp only [q, Function.update_of_ne hji]
    have hqj_eq : clampedInvSymmWeight L (c / s j) = p' j := by
      rw [hp'_eq]; simp only [q, Function.update_of_ne hji]
    refine (hcomp_j.congr_of_eventuallyEq hev_j).congr_deriv ?_
    rw [hqj_eq]; dsimp only [g]; ring
  have hdpi : HasDerivAt (fun z ↦ responderESSVector K L (Function.update s i z) i)
      ((g i / x) * dC - g i * c / x ^ 2) x := by
    have hsum_er : HasDerivAt
        (fun z ↦ ∑ j ∈ Finset.univ.erase i, responderESSVector K L (Function.update s i z) j)
        (∑ j ∈ Finset.univ.erase i, (g j / s j) * dC) x :=
      HasDerivAt.fun_sum fun j hj ↦ hdpj j (Finset.ne_of_mem_erase hj)
    have hev_i : ∀ᶠ z in nhds x,
        responderESSVector K L (Function.update s i z) i =
          1 - ∑ j ∈ Finset.univ.erase i, responderESSVector K L (Function.update s i z) j := by
      filter_upwards [isOpen_Ioo.eventually_mem hx] with z hz
      have hz_Ioo := hU_sub hz
      have hsz_mem : Function.update s i z ∈ offerSet K := by
        rw [mem_offerSet_iff]; intro j
        by_cases hji : j = i
        · subst hji; simpa using ⟨hz_Ioo.1.le, hz_Ioo.2.le⟩
        · simpa [hji] using mem_offerSet_iff.mp hs j
      have hsz_ne : Function.update s i z ≠ 0 := by
        intro h0; have := congr_fun h0 i; simp at this; linarith [hz_Ioo.1]
      have hpz_mem := responderESSVector_mem_simplexSet hK hL hsz_mem hsz_ne
      have htot := Finset.add_sum_erase Finset.univ
        (responderESSVector K L (Function.update s i z)) (Finset.mem_univ i)
      linarith [hpz_mem.2]
    have hH_split : H = g i / x + ∑ j ∈ Finset.univ.erase i, g j / s j := by
      dsimp only [H, s']
      rw [← Finset.add_sum_erase Finset.univ (fun j ↦ g j / Function.update s i x j)
        (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    refine (((hasDerivAt_const x (1 : ℝ)).sub hsum_er).congr_of_eventuallyEq hev_i).congr_deriv ?_
    rw [zero_sub, ← Finset.sum_mul,
      show ∑ j ∈ Finset.univ.erase i, g j / s j = H - g i / x by linarith [hH_split]]
    dsimp only [dC]
    field_simp [hx_Ioo.1.ne', hH_neg.ne]
    ring
  have hdpay : HasDerivAt (fun z ↦ proposerPayoff (Function.update s i z)
      (responderESSContingentStrategy K L (Function.update s i z)) i)
      (proposerFirstDerivAt K L s' p' c i) x := by
    have hev_pay : ∀ᶠ z in nhds x,
        proposerPayoff (Function.update s i z)
          (responderESSContingentStrategy K L (Function.update s i z)) i =
        1 - (1 - responderESSVector K L (Function.update s i z) i) ^ L -
          γ z * responderESSVector K L (Function.update s i z) i := by
      filter_upwards [isOpen_Ioo.eventually_mem hx] with z hz
      have hz_Ioo := hU_sub hz
      set sz := Function.update s i z
      set pz := responderESSVector K L sz
      have hsz_mem : sz ∈ offerSet K := by
        rw [mem_offerSet_iff]; intro j
        by_cases hji : j = i
        · subst hji; simpa [sz] using ⟨hz_Ioo.1.le, hz_Ioo.2.le⟩
        · simpa [sz, hji] using mem_offerSet_iff.mp hs j
      have hsz_ne : sz ≠ 0 := by
        intro h0; have := congr_fun h0 i; simp [sz] at this; linarith [hz_Ioo.1]
      obtain ⟨_, _, hpz_eq, hqz_Ioo⟩ := hγ_inv z hz
      have hpzi_pos : 0 < pz i := by
        dsimp only [pz, sz]; rw [hpz_eq]; exact (hqz_Ioo i).1
      obtain ⟨_, hcompz⟩ := responderESSVector_complementarity hK hL hsz_mem hsz_ne
      have hrelz : z * symmWeightFn L (pz i) = γ z := by
        rcases hcompz i with ⟨h0, _⟩ | ⟨_, heq⟩
        · linarith
        · simpa only [sz, Function.update_self] using heq
      have hsymmz : symmWeightFn L (pz i) = (1 - (1 - pz i) ^ L) / pz i := by
        simp [symmWeightFn_def, hpzi_pos.ne']
      have hmulz : z * (1 - (1 - pz i) ^ L) = γ z * pz i := by
        calc
          z * (1 - (1 - pz i) ^ L)
            = (z * ((1 - (1 - pz i) ^ L) / pz i)) * pz i := by
                field_simp [hpzi_pos.ne']
          _ = γ z * pz i := by rw [← hsymmz, hrelz]
      rw [proposerPayoff_apply]
      simp only [sz, Function.update_self, responderESSContingentStrategy_apply,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      change (1 - z) * (1 - (1 - pz i) ^ L) = 1 - (1 - pz i) ^ L - γ z * pz i
      linarith
    have h1p : HasDerivAt (fun z ↦ 1 - (1 - responderESSVector K L (Function.update s i z) i) ^ L)
        (0 - (L : ℝ) * (1 - p' i) ^ (L - 1) *
          (0 - ((g i / x) * dC - g i * c / x ^ 2))) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_const x (1 : ℝ)).sub hdpi).fun_pow L)
    have hCp : HasDerivAt
        (fun z ↦ γ z * responderESSVector K L (Function.update s i z) i)
        (dC * p' i + c * ((g i / x) * dC - g i * c / x ^ 2)) x :=
      hdγ.mul hdpi
    refine ((h1p.sub hCp).congr_of_eventuallyEq hev_pay).congr_deriv ?_
    have hs'i : s' i = x := Function.update_self i x s
    change _ = (g i * c / (s' i ^ 2 * H)) *
      ((g i / s' i - H) * ((L : ℝ) * (1 - p' i) ^ (L - 1) - c) - p' i)
    rw [hs'i]
    dsimp only [dC]
    field_simp [hx_Ioo.1.ne', hH_neg.ne]
    ring
  exact ⟨hs'_pos, hp'_Ioo, hc_pos, hrel', hdγ, hdpj, hdpi, hdpay⟩

/-- **Implicit-function `HasDerivAt` bridge (first derivative)**: for $K \ge 2$, $L \ge 2$, any
offer profile $s \in [0, 1]^K \setminus \{0\}$ with $s_i \in (0, 1)$ and interior responder ESS
($\forall j,\, p_j^*(s) > 0$), proposer $i$'s stage-1 payoff under `responderESSContingentStrategy`
is differentiable at $s_i$ with derivative `proposerFirstDerivAt`. -/
theorem hasDerivAt_proposerPayoff_update {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {s : Fin K → ℝ} (hs : s ∈ offerSet K) (hne : s ≠ 0) {i : Fin K} (hsi : s i ∈ Set.Ioo 0 1)
    (hp_pos : ∀ j : Fin K, 0 < responderESSVector K L s j) :
    HasDerivAt (fun x ↦ proposerPayoff (Function.update s i x)
        (responderESSContingentStrategy K L (Function.update s i x)) i)
      (proposerFirstDerivAt K L s (responderESSVector K L s) (responderESSConstant K L s) i)
      (s i) := by
  obtain ⟨U, _, hsi_U, _, hU⟩ := hasDerivAt_responderESS_on_nhds hK hL hs hne hsi hp_pos
  have hd := (hU (s i) hsi_U).2.2.2.2.2.2.2
  rwa [Function.update_eq_self] at hd

/-- **Implicit-function `HasDerivAt` bridge (second derivative)**: at any interior proposer
stationary profile $(s, p^*(s), C(s))$ (`IsInteriorProposerStationary`), the first derivative
`deriv (fun x ↦ proposerPayoff (Function.update s i x) (responderESSContingentStrategy ...) i)`
is differentiable at $s_i$ with derivative equal to `proposerSecondDerivAt`. -/
theorem hasDerivAt_deriv_proposerPayoff_update {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {s : Fin K → ℝ} (hs : s ∈ offerSet K) (hne : s ≠ 0) {i : Fin K} (hsi : s i ∈ Set.Ioo 0 1)
    (hstat : IsInteriorProposerStationary K L s
      (responderESSVector K L s) (responderESSConstant K L s)) :
    HasDerivAt
      (deriv fun x ↦ proposerPayoff (Function.update s i x)
        (responderESSContingentStrategy K L (Function.update s i x)) i)
      (proposerSecondDerivAt K L s (responderESSVector K L s) (responderESSConstant K L s) i)
      (s i) := by
  set p := responderESSVector K L s
  set C := responderESSConstant K L s
  obtain ⟨hs_pos, _, hp_pos, _, _, hfoc⟩ := hstat
  obtain ⟨U, hU_open, hsi_U, _, hU⟩ :=
    hasDerivAt_responderESS_on_nhds hK hL hs hne hsi hp_pos
  obtain ⟨_, hp_Ioo, _, _, hdC, hdpj, hdpi, _⟩ := hU (s i) hsi_U
  rw [Function.update_eq_self] at hp_Ioo hdC hdpj hdpi
  set g : Fin K → ℝ := fun j ↦ -1 / propCurvatureWeight L (p j)
  set g' : Fin K → ℝ := fun j ↦
    propCurvatureWeightDeriv L (p j) / (propCurvatureWeight L (p j)) ^ 2
  set H : ℝ := ∑ j : Fin K, g j / s j
  set dC_dsi : ℝ := (1 / H) * (g i * C / s i ^ 2)
  set dpi_dsi : ℝ := (g i / s i) * dC_dsi - g i * C / s i ^ 2
  set dpj_dsi : Fin K → ℝ := fun j ↦ (g j / s j) * dC_dsi
  let pz : ℝ → Fin K → ℝ := fun z ↦ responderESSVector K L (Function.update s i z)
  let Cz : ℝ → ℝ := fun z ↦ responderESSConstant K L (Function.update s i z)
  let gz : ℝ → Fin K → ℝ := fun z j ↦ -1 / propCurvatureWeight L (pz z j)
  let Hz : ℝ → ℝ := fun z ↦ gz z i / z + ∑ j ∈ Finset.univ.erase i, gz z j / s j
  let pref : ℝ → ℝ := fun z ↦ (gz z i * Cz z) / (z ^ 2 * Hz z)
  let fi : ℝ → ℝ := fun z ↦
    -(∑ j ∈ Finset.univ.erase i,
        (gz z j / s j) * ((L : ℝ) * (1 - pz z i) ^ (L - 1) - Cz z)) - pz z i
  have hev_deriv : ∀ᶠ z in nhds (s i),
      (deriv fun x ↦ proposerPayoff (Function.update s i x)
        (responderESSContingentStrategy K L (Function.update s i x)) i) z = pref z * fi z := by
    filter_upwards [hU_open.mem_nhds hsi_U] with z hz
    rw [(hU z hz).2.2.2.2.2.2.2.deriv, proposerFirstDerivAt_def]
    dsimp only [pref, fi, Hz, gz, pz, Cz]
    have hHz_eq : (∑ j : Fin K, (-1 / propCurvatureWeight L (pz z j)) / Function.update s i z j) =
        (-1 / propCurvatureWeight L (pz z i)) / z +
          ∑ j ∈ Finset.univ.erase i, (-1 / propCurvatureWeight L (pz z j)) / s j := by
      rw [← Finset.add_sum_erase Finset.univ
        (fun j ↦ (-1 / propCurvatureWeight L (pz z j)) / Function.update s i z j)
        (Finset.mem_univ i), Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    simp only [Function.update_self]
    rw [hHz_eq, ← Finset.sum_mul]
    ring
  have hcurv_pos : ∀ j : Fin K, 0 < propCurvatureWeight L (p j) := fun j ↦
    (propCurvatureWeight_bounds hL ⟨(hp_Ioo j).1.le, (hp_Ioo j).2.le⟩).2
  have hg_neg : ∀ j : Fin K, g j < 0 := fun j ↦
    div_neg_of_neg_of_pos (by norm_num) (hcurv_pos j)
  have hH_neg : H < 0 :=
    Finset.sum_neg (fun j _ ↦ div_neg_of_neg_of_pos (hg_neg j) (hs_pos j))
      ⟨i, Finset.mem_univ i⟩
  have hdgz_j : ∀ j ∈ Finset.univ.erase i,
      HasDerivAt (fun z ↦ gz z j) (g' j * dpj_dsi j) (s i) := by
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hdcurv := (hasDerivAt_propCurvatureWeight hL (pz (s i) j)).comp (s i) (hdpj j hji)
    have hquot := (hasDerivAt_const (s i) (-1 : ℝ)).div hdcurv
      (by simp [p, (hcurv_pos j).ne'])
    refine hquot.congr_deriv ?_
    simp only [Function.comp_apply, pz, Function.update_eq_self, p, g', dpj_dsi]
    ring
  have hdgz_i : HasDerivAt (fun z ↦ gz z i) (g' i * dpi_dsi) (s i) := by
    have hdcurv := (hasDerivAt_propCurvatureWeight hL (pz (s i) i)).comp (s i) hdpi
    have hquot := (hasDerivAt_const (s i) (-1 : ℝ)).div hdcurv
      (by simp [p, (hcurv_pos i).ne'])
    refine hquot.congr_deriv ?_
    simp only [Function.comp_apply, pz, Function.update_eq_self, p, g']
    ring
  have hHz_si : Hz (s i) = H := by
    dsimp only [Hz, gz, pz, H, g, p]
    simp only [Function.update_eq_self]
    exact Finset.add_sum_erase Finset.univ (fun j ↦ (-1 / propCurvatureWeight L (p j)) / s j)
      (Finset.mem_univ i)
  have hdHz : DifferentiableAt ℝ Hz (s i) :=
    (hdgz_i.div (hasDerivAt_id (s i)) hsi.1.ne').differentiableAt.add
      (HasDerivAt.fun_sum fun j hj ↦ (hdgz_j j hj).div_const (s j)).differentiableAt
  have hdpref_diff : DifferentiableAt ℝ pref (s i) := by
    have hnum : DifferentiableAt ℝ (fun z ↦ gz z i * Cz z) (s i) :=
      (hdgz_i.mul hdC).differentiableAt
    have hden : DifferentiableAt ℝ (fun z ↦ z ^ 2 * Hz z) (s i) :=
      (((hasDerivAt_id (s i)).fun_pow 2).differentiableAt).mul hdHz
    have hden_ne : (s i) ^ 2 * Hz (s i) ≠ 0 := by
      rw [hHz_si]; exact mul_ne_zero (pow_ne_zero 2 hsi.1.ne') hH_neg.ne
    exact hnum.div hden hden_ne
  have hdLC : HasDerivAt (fun z ↦ (L : ℝ) * (1 - pz z i) ^ (L - 1) - Cz z)
      (-(L : ℝ) * ((L : ℝ) - 1) * (1 - p i) ^ (L - 2) * dpi_dsi - dC_dsi) (s i) := by
    have h1p := (hasDerivAt_const (s i) (1 : ℝ)).sub hdpi
    have hpow := (h1p.fun_pow (L - 1)).const_mul (L : ℝ)
    refine (hpow.sub hdC).congr_deriv ?_
    simp only [Pi.sub_apply, Function.update_eq_self, p]
    have hsub : L - 1 - 1 = L - 2 := by omega
    have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
    rw [hsub, hcast]
    ring
  have hd_term : ∀ j ∈ Finset.univ.erase i,
      HasDerivAt (fun z ↦ (gz z j / s j) * ((L : ℝ) * (1 - pz z i) ^ (L - 1) - Cz z))
        ((g' j / s j) * dpj_dsi j * ((L : ℝ) * (1 - p i) ^ (L - 1) - C) +
          (g j / s j) *
            (-(L : ℝ) * ((L : ℝ) - 1) * (1 - p i) ^ (L - 2) * dpi_dsi - dC_dsi)) (s i) := by
    intro j hj
    have h1 := ((hdgz_j j hj).div_const (s j)).congr_deriv (by
      ring : g' j * dpj_dsi j / s j = (g' j / s j) * dpj_dsi j)
    refine (h1.mul hdLC).congr_deriv ?_
    simp only [gz, pz, Cz, Function.update_eq_self, g, p, C]
  have hdfi : HasDerivAt fi
      (-(∑ j ∈ Finset.univ.erase i,
          (g' j / s j) * dpj_dsi j * ((L : ℝ) * (1 - p i) ^ (L - 1) - C)) -
        (∑ j ∈ Finset.univ.erase i,
          (g j / s j) *
            (-(L : ℝ) * ((L : ℝ) - 1) * (1 - p i) ^ (L - 2) * dpi_dsi - dC_dsi)) -
        dpi_dsi) (s i) := by
    have hsum := HasDerivAt.fun_sum hd_term
    refine (hsum.neg.sub hdpi).congr_deriv ?_
    rw [Finset.sum_add_distrib]
    ring
  have hfi_si : fi (s i) = 0 := by
    dsimp only [fi, gz, pz, Cz]
    simp only [Function.update_eq_self]
    have hH_split : g i / s i + ∑ j ∈ Finset.univ.erase i, g j / s j = H :=
      Finset.add_sum_erase Finset.univ (fun j ↦ g j / s j) (Finset.mem_univ i)
    have hfoc_i := hfoc i
    change (g i / s i - H) * ((L : ℝ) * (1 - p i) ^ (L - 1) - C) - p i = 0 at hfoc_i
    rw [← Finset.sum_mul]
    have her : ∑ j ∈ Finset.univ.erase i, (-1 / propCurvatureWeight L (p j)) / s j =
        H - g i / s i := by
      dsimp only [g] at hH_split; linarith
    rw [her]
    linarith [hfoc_i]
  have hpref_si : pref (s i) = g i * C / (s i ^ 2 * H) := by
    dsimp only [pref]; rw [hHz_si]; simp [gz, pz, Cz, g, p, C]
  have hprod := hdpref_diff.hasDerivAt.mul hdfi
  refine (hprod.congr_of_eventuallyEq hev_deriv).congr_deriv ?_
  rw [hfi_si, mul_zero, zero_add, hpref_si, proposerSecondDerivAt_def]

/-- **Complete calculus evaluation at `equilibriumOffer K L`**: for all $K \ge 2$, $L \ge 2$, and
proposer $i \in \mathrm{Fin}\,K$, along unilateral offer deviations from
`s_eq = fun _ ↦ equilibriumOffer K L` under `responderESSContingentStrategy K L`, the first
derivative vanishes at `equilibriumOffer K L` and the second derivative equals
`proposerSecondDerivAt` and is strictly negative. -/
theorem deriv_deriv_proposerPayoff_equilibriumOffer {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (i : Fin K) :
    let s_eq : Fin K → ℝ := fun _ ↦ equilibriumOffer K L
    let ψ : ℝ → ℝ := fun x ↦
      proposerPayoff (Function.update s_eq i x)
        (responderESSContingentStrategy K L (Function.update s_eq i x)) i
    deriv ψ (equilibriumOffer K L) = 0 ∧
      deriv (deriv ψ) (equilibriumOffer K L) =
        proposerSecondDerivAt K L s_eq (fun _ ↦ 1 / (K : ℝ))
          (equilibriumOffer K L * symmWeightFn L (1 / (K : ℝ))) i ∧
      deriv (deriv ψ) (equilibriumOffer K L) < 0 := by
  intro s_eq ψ
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hs_Ioo := equilibriumOffer_mem_Ioo hK hL
  have hs_mem : s_eq ∈ offerSet K := mem_offerSet_iff.mpr fun _ ↦ ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩
  have hs_ne : s_eq ≠ 0 := fun h0 ↦ hs_Ioo.1.ne' (congr_fun h0 ⟨0, by omega⟩)
  have hp_eq : responderESSVector K L s_eq = fun _ ↦ 1 / (K : ℝ) :=
    responderESSVector_const hK hL hs_Ioo.1 hs_Ioo.2.le
  have hC_eq : responderESSConstant K L s_eq =
      equilibriumOffer K L * symmWeightFn L (1 / (K : ℝ)) := by
    rw [responderESSConstant_def, hp_eq]
    dsimp only [s_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      mul_one_div_cancel hK_pos.ne', one_mul]
  have hstat0 := isInteriorProposerStationary_equilibriumOffer hK hL
  have hstat : IsInteriorProposerStationary K L s_eq
      (responderESSVector K L s_eq) (responderESSConstant K L s_eq) := by
    rwa [hp_eq, hC_eq]
  have hd1 := hasDerivAt_proposerPayoff_update hK hL hs_mem hs_ne (i := i) hs_Ioo hstat.2.2.1
  have hd1_zero : proposerFirstDerivAt K L s_eq
      (responderESSVector K L s_eq) (responderESSConstant K L s_eq) i = 0 := by
    dsimp only [proposerFirstDerivAt]
    rw [hstat.2.2.2.2.2 i, mul_zero]
  have hderiv1 : deriv ψ (equilibriumOffer K L) = 0 := by
    have hd := hd1.deriv
    dsimp only [s_eq] at hd
    rw [hd, hd1_zero]
  have hd2 := hasDerivAt_deriv_proposerPayoff_update hK hL hs_mem hs_ne (i := i) hs_Ioo hstat
  have hderiv2 : deriv (deriv ψ) (equilibriumOffer K L) =
      proposerSecondDerivAt K L s_eq (fun _ ↦ 1 / (K : ℝ))
        (equilibriumOffer K L * symmWeightFn L (1 / (K : ℝ))) i := by
    have hd := hd2.deriv
    dsimp only [s_eq] at hd
    rwa [hp_eq, hC_eq] at hd
  exact ⟨hderiv1, hderiv2, hderiv2 ▸ proposerSecondDerivAt_equilibriumOffer_neg hK hL i⟩

end ImplicitProposerCalculus

/-! ### 2. General $(K, L)$ Subgame-Perfect Nash Equilibrium Existence & Uniqueness -/

section GeneralSubgamePerfectEquilibrium

/-- Expected payoff of each proposer $i \in \mathrm{Fin}\,K$ at `(fun _ ↦ equilibriumOffer K L,
responderESSContingentStrategy K L)` equals `equilibriumProposerPayoff K L` (`main.tex`
eq. (14)). -/
theorem equilibriumOffer_proposerPayoff_eq {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) (i : Fin K) :
    proposerPayoff (fun _ ↦ equilibriumOffer K L)
      (responderESSContingentStrategy K L (fun _ ↦ equilibriumOffer K L)) i =
      equilibriumProposerPayoff K L := by
  have hs_Ioo := equilibriumOffer_mem_Ioo hK hL
  rw [proposerPayoff_apply]
  simp only [responderESSContingentStrategy_apply,
    responderESSVector_const hK hL hs_Ioo.1 hs_Ioo.2.le, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, equilibriumProposerPayoff_def]

/-- Expected payoff of each responder $l \in \mathrm{Fin}\,L$ at `(fun _ ↦ equilibriumOffer K L,
responderESSContingentStrategy K L)` equals `equilibriumResponderPayoff K L` (`main.tex`
eq. (14)). -/
theorem equilibriumOffer_responderPayoff_eq {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) (l : Fin L) :
    responderPayoff (fun _ ↦ equilibriumOffer K L)
      (responderESSContingentStrategy K L (fun _ ↦ equilibriumOffer K L)) l =
      equilibriumResponderPayoff K L := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hs_Ioo := equilibriumOffer_mem_Ioo hK hL
  have hp_eq := responderESSVector_const hK hL hs_Ioo.1 hs_Ioo.2.le
  rw [responderPayoff_apply]
  have hw : ∀ j : Fin K,
      responderWeight (responderESSContingentStrategy K L (fun _ ↦ equilibriumOffer K L)) l j =
        symmWeightFn L (1 / (K : ℝ)) / (L : ℝ) := fun j ↦ by
    rw [responderESSContingentStrategy_def, hp_eq, eq_div_iff hL_pos.ne', mul_comm]
    exact responderWeight_const_eq (fun _ : Fin K ↦ 1 / (K : ℝ)) l j
  simp_rw [hw, responderESSContingentStrategy_apply, hp_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsymm : symmWeightFn L (1 / (K : ℝ)) = (K : ℝ) * (1 - (1 - 1 / (K : ℝ)) ^ L) := by
    rw [symmWeightFn_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by positivity)]
    field_simp [hK_pos.ne']
  rw [hsymm, equilibriumResponderPayoff_def]
  field_simp [hK_pos.ne', hL_pos.ne']

private noncomputable def eqDevAux (K L : ℕ) (p : ℝ) : ℝ :=
  1 - (1 - p) ^ L - equilibriumOffer K L * p * symmWeightFn L ((1 - p) / ((K : ℝ) - 1))

private noncomputable def eqDevAuxDeriv (K L : ℕ) (p : ℝ) : ℝ :=
  (L : ℝ) * (1 - p) ^ (L - 1) -
    equilibriumOffer K L *
      ∑ m ∈ Finset.range L,
        ((1 - (1 - p) / ((K : ℝ) - 1)) ^ m +
          ((m : ℝ) / ((K : ℝ) - 1)) * p * (1 - (1 - p) / ((K : ℝ) - 1)) ^ (m - 1))

private lemma hasDerivAt_eqDevAux {K L : ℕ} (hK : 2 ≤ K) (p : ℝ) :
    HasDerivAt (eqDevAux K L) (eqDevAuxDeriv K L p) p := by
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hfun : eqDevAux K L = fun t ↦
      1 - (1 - t) ^ L - equilibriumOffer K L *
        ∑ m ∈ Finset.range L, t * (1 - (1 - t) / ((K : ℝ) - 1)) ^ m := by
    ext t
    simp only [eqDevAux, symmWeightFn_eq_sum_range, Finset.mul_sum, mul_assoc]
  have hw : HasDerivAt (fun t : ℝ ↦ 1 - (1 - t) / ((K : ℝ) - 1)) (1 / ((K : ℝ) - 1)) p := by
    refine ((hasDerivAt_const p (1 : ℝ)).sub
      (((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).div_const
        ((K : ℝ) - 1))).congr_deriv ?_
    ring
  have hsum : HasDerivAt
      (fun t ↦ ∑ m ∈ Finset.range L, t * (1 - (1 - t) / ((K : ℝ) - 1)) ^ m)
      (∑ m ∈ Finset.range L,
        (1 * (1 - (1 - p) / ((K : ℝ) - 1)) ^ m +
          p * ((m : ℝ) * (1 - (1 - p) / ((K : ℝ) - 1)) ^ (m - 1) * (1 / ((K : ℝ) - 1))))) p :=
    HasDerivAt.fun_sum fun m _ ↦ (hasDerivAt_id p).mul (hw.fun_pow m)
  have h1p : HasDerivAt (fun t : ℝ ↦ 1 - (1 - t) ^ L)
      (0 - (L : ℝ) * (1 - p) ^ (L - 1) * (0 - 1)) p :=
    (hasDerivAt_const p (1 : ℝ)).sub
      (((hasDerivAt_const p (1 : ℝ)).sub (hasDerivAt_id p)).fun_pow L)
  rw [hfun]
  refine (h1p.sub (hsum.const_mul (equilibriumOffer K L))).congr_deriv ?_
  dsimp only [eqDevAuxDeriv]
  have hcongr :
      (∑ m ∈ Finset.range L,
        (1 * (1 - (1 - p) / ((K : ℝ) - 1)) ^ m +
          p * ((m : ℝ) * (1 - (1 - p) / ((K : ℝ) - 1)) ^ (m - 1) * (1 / ((K : ℝ) - 1))))) =
      ∑ m ∈ Finset.range L,
        ((1 - (1 - p) / ((K : ℝ) - 1)) ^ m +
          ((m : ℝ) / ((K : ℝ) - 1)) * p * (1 - (1 - p) / ((K : ℝ) - 1)) ^ (m - 1)) :=
    Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hcongr]
  ring

private lemma eqDevAuxDeriv_strictAntiOn {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) :
    StrictAntiOn (eqDevAuxDeriv K L) (Set.Icc 0 1) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hs_pos := (equilibriumOffer_mem_Ioo hK hL).1
  have hw₁_nn : 0 ≤ 1 - (1 - p₁) / ((K : ℝ) - 1) := by
    have hnum : 0 ≤ ((K : ℝ) - 2) + p₁ := by linarith [hp₁.1]
    have heq : 1 - (1 - p₁) / ((K : ℝ) - 1) = (((K : ℝ) - 2) + p₁) / ((K : ℝ) - 1) := by
      field_simp [hKm1_pos.ne']; ring
    rw [heq]; exact div_nonneg hnum hKm1_pos.le
  have hw_le : 1 - (1 - p₁) / ((K : ℝ) - 1) ≤ 1 - (1 - p₂) / ((K : ℝ) - 1) :=
    sub_le_sub_left (div_le_div_of_nonneg_right (sub_le_sub_left hlt.le 1) hKm1_pos.le) 1
  have hsum_le :
      (∑ m ∈ Finset.range L,
        ((1 - (1 - p₁) / ((K : ℝ) - 1)) ^ m +
          ((m : ℝ) / ((K : ℝ) - 1)) * p₁ * (1 - (1 - p₁) / ((K : ℝ) - 1)) ^ (m - 1))) ≤
      ∑ m ∈ Finset.range L,
        ((1 - (1 - p₂) / ((K : ℝ) - 1)) ^ m +
          ((m : ℝ) / ((K : ℝ) - 1)) * p₂ * (1 - (1 - p₂) / ((K : ℝ) - 1)) ^ (m - 1)) := by
    refine Finset.sum_le_sum fun m _ ↦ add_le_add (pow_le_pow_left₀ hw₁_nn hw_le m) ?_
    have hm_nn : 0 ≤ (m : ℝ) / ((K : ℝ) - 1) := div_nonneg (Nat.cast_nonneg m) hKm1_pos.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left hlt.le hm_nn)
      (pow_le_pow_left₀ hw₁_nn hw_le (m - 1)) (pow_nonneg hw₁_nn (m - 1))
      (mul_nonneg hm_nn hp₂.1)
  have hpow_lt : (L : ℝ) * (1 - p₂) ^ (L - 1) < (L : ℝ) * (1 - p₁) ^ (L - 1) :=
    mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ (sub_lt_sub_left hlt 1) (sub_nonneg.mpr hp₂.2) (by omega : L - 1 ≠ 0))
      hL_pos
  have hmul_le := mul_le_mul_of_nonneg_left hsum_le hs_pos.le
  dsimp only [eqDevAuxDeriv]
  linarith

private lemma eqDevAux_lt_of_ne {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) {p : ℝ}
    (hp : p ∈ Set.Icc 0 1) (hne : p ≠ 1 / (K : ℝ)) :
    eqDevAux K L p < eqDevAux K L (1 / (K : ℝ)) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  set p0 : ℝ := 1 / (K : ℝ)
  have hp0_Icc : p0 ∈ Set.Icc 0 1 :=
    ⟨by positivity, (div_le_one hK_pos).mpr (by exact_mod_cast (by omega : 1 ≤ K))⟩
  have harg_p0 : (1 - p0) / ((K : ℝ) - 1) = p0 := by
    dsimp only [p0]; field_simp [hK_pos.ne', hKm1_pos.ne']
  have hd0_alt : HasDerivAt (eqDevAux K L)
      ((L : ℝ) * (1 - p0) ^ (L - 1) -
        equilibriumOffer K L *
          (symmWeightFn L p0 + (p0 / ((K : ℝ) - 1)) * propCurvatureWeight L p0)) p0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) / ((K : ℝ) - 1)) (-1 / ((K : ℝ) - 1)) p0 := by
      refine (((hasDerivAt_const p0 (1 : ℝ)).sub (hasDerivAt_id p0)).div_const
        ((K : ℝ) - 1)).congr_deriv ?_
      ring
    have hsymm : HasDerivAt (fun t : ℝ ↦ symmWeightFn L ((1 - t) / ((K : ℝ) - 1)))
        ((-propCurvatureWeight L p0) * (-1 / ((K : ℝ) - 1))) p0 := by
      have hraw := (hasDerivAt_symmWeightFn hL ((1 - p0) / ((K : ℝ) - 1))).comp p0 hlin
      exact hraw.congr_deriv (by rw [harg_p0])
    have hprod : HasDerivAt (fun t : ℝ ↦ equilibriumOffer K L * t *
        symmWeightFn L ((1 - t) / ((K : ℝ) - 1)))
        ((equilibriumOffer K L * 1) * symmWeightFn L ((1 - p0) / ((K : ℝ) - 1)) +
          (equilibriumOffer K L * p0) * ((-propCurvatureWeight L p0) * (-1 / ((K : ℝ) - 1)))) p0 :=
      ((hasDerivAt_id p0).const_mul (equilibriumOffer K L)).mul hsymm
    have h1p : HasDerivAt (fun t : ℝ ↦ 1 - (1 - t) ^ L)
        (0 - (L : ℝ) * (1 - p0) ^ (L - 1) * (0 - 1)) p0 :=
      (hasDerivAt_const p0 (1 : ℝ)).sub
        (((hasDerivAt_const p0 (1 : ℝ)).sub (hasDerivAt_id p0)).fun_pow L)
    refine (h1p.sub hprod).congr_deriv ?_
    rw [harg_p0]; ring
  have hd0_zero : eqDevAuxDeriv K L p0 = 0 := by
    rw [(hasDerivAt_eqDevAux hK p0).unique hd0_alt]
    have hstat := (isInteriorProposerStationary_equilibriumOffer hK hL).2.2.2.2.2 ⟨0, by omega⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hstat
    have hs_pos := (equilibriumOffer_mem_Ioo hK hL).1
    have hf_pos := (propCurvatureWeight_bounds hL hp0_Icc).2
    dsimp only [p0] at hstat ⊢
    generalize (L : ℝ) * (1 - 1 / (K : ℝ)) ^ (L - 1) = A at hstat ⊢
    generalize equilibriumOffer K L = sStar at hstat hs_pos ⊢
    generalize propCurvatureWeight L (1 / (K : ℝ)) = f0 at hstat hf_pos ⊢
    generalize symmWeightFn L (1 / (K : ℝ)) = w0 at hstat ⊢
    have hmul := congrArg (· * (sStar * f0 / ((K : ℝ) - 1))) hstat
    rw [zero_mul] at hmul
    field_simp [hs_pos.ne', hf_pos.ne', hKm1_pos.ne', hK_pos.ne'] at hmul ⊢
    linarith
  have hcont : Continuous (eqDevAux K L) :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_eqDevAux hK t).continuousAt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : StrictMonoOn (eqDevAux K L) (Set.Icc 0 p0) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 p0) hcont.continuousOn fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hasDerivAt_eqDevAux hK t).deriv, ← hd0_zero]
      exact eqDevAuxDeriv_strictAntiOn hK hL ⟨ht.1.le, ht.2.le.trans hp0_Icc.2⟩ hp0_Icc ht.2
    exact hmono ⟨hp.1, hlt.le⟩ ⟨hp0_Icc.1, le_rfl⟩ hlt
  · have hanti : StrictAntiOn (eqDevAux K L) (Set.Icc p0 1) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc p0 1) hcont.continuousOn fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hasDerivAt_eqDevAux hK t).deriv, ← hd0_zero]
      exact eqDevAuxDeriv_strictAntiOn hK hL hp0_Icc ⟨hp0_Icc.1.trans ht.1.le, ht.2.le⟩ ht.1
    exact hanti ⟨le_rfl, hp0_Icc.2⟩ ⟨hgt.le, hp.2⟩ hgt

/-- **Strict global unilateral best-response optimality of `equilibriumOffer K L`**: for all
$K \ge 2$, $L \ge 2$, proposer $i \in \mathrm{Fin}\,K$, and any unilateral offer deviation
$x \in [0, 1]$ with $x \ne \mathrm{equilibriumOffer}\,K\,L$, proposer $i$ obtains strictly lower
expected payoff under `responderESSContingentStrategy K L` than at the symmetric equilibrium
`fun _ ↦ equilibriumOffer K L`. -/
theorem proposerPayoff_update_equilibriumOffer_lt {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    (i : Fin K) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hne : x ≠ equilibriumOffer K L) :
    let s_eq : Fin K → ℝ := fun _ ↦ equilibriumOffer K L
    proposerPayoff (Function.update s_eq i x)
      (responderESSContingentStrategy K L (Function.update s_eq i x)) i <
      proposerPayoff s_eq (responderESSContingentStrategy K L s_eq) i := by
  intro s_eq
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hKm1_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  set sStar := equilibriumOffer K L
  have hs_Ioo := equilibriumOffer_mem_Ioo hK hL
  rw [equilibriumOffer_proposerPayoff_eq hK hL i]
  have heq_p0 : eqDevAux K L (1 / (K : ℝ)) = equilibriumProposerPayoff K L := by
    dsimp only [eqDevAux]
    have harg : (1 - 1 / (K : ℝ)) / ((K : ℝ) - 1) = 1 / (K : ℝ) := by
      field_simp [hK_pos.ne', hKm1_pos.ne']
    have hsymm : 1 / (K : ℝ) * symmWeightFn L (1 / (K : ℝ)) = 1 - (1 - 1 / (K : ℝ)) ^ L := by
      rw [symmWeightFn_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by positivity)]
      field_simp [hK_pos.ne']
    rw [harg, mul_assoc, hsymm, equilibriumProposerPayoff_def]
    ring
  set s' := Function.update s_eq i x
  obtain ⟨j₀, hj₀i⟩ : ∃ j₀ : Fin K, j₀ ≠ i := by
    by_cases hi0 : i.1 = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ hi0 (congrArg Fin.val h).symm⟩
  have hs'_mem : s' ∈ offerSet K := by
    rw [mem_offerSet_iff]; intro j
    by_cases hji : j = i
    · subst hji; simpa [s'] using hx
    · simpa [s', s_eq, hji] using ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩
  have hs'_ne : s' ≠ 0 := by
    intro h0
    have hj0 := congr_fun h0 j₀
    simp only [s', s_eq, Function.update_of_ne hj₀i, Pi.zero_apply] at hj0
    linarith [hs_Ioo.1]
  set q := responderESSVector K L s'
  set C' := responderESSConstant K L s'
  have hq_mem := responderESSVector_mem_simplexSet hK hL hs'_mem hs'_ne
  obtain ⟨hC'_pos, hcomp⟩ := responderESSVector_complementarity hK hL hs'_mem hs'_ne
  have hq_le1 : ∀ j : Fin K, q j ≤ 1 := fun j ↦
    apply_le_one_of_mem_subSimplex (simplexSet_subset_subSimplex K hq_mem) j
  have hq_eq_other : ∀ j₁ j₂ : Fin K, j₁ ≠ i → j₂ ≠ i → q j₁ = q j₂ := by
    suffices hno_lt : ∀ j₁ j₂ : Fin K, j₁ ≠ i → j₂ ≠ i → ¬ q j₁ < q j₂ by
      intro j₁ j₂ hj₁ hj₂
      rcases lt_trichotomy (q j₁) (q j₂) with hlt | heq | hgt
      · exact absurd hlt (hno_lt j₁ j₂ hj₁ hj₂)
      · exact heq
      · exact absurd hgt (hno_lt j₂ j₁ hj₂ hj₁)
    intro j₁ j₂ hj₁ hj₂ hlt
    have hqj₂_pos : 0 < q j₂ := (hq_mem.1 j₁).trans_lt hlt
    have hC'_j₂ : sStar * symmWeightFn L (q j₂) = C' := by
      rcases hcomp j₂ with ⟨h0, _⟩ | ⟨_, heq⟩
      · linarith
      · simpa only [s', s_eq, Function.update_of_ne hj₂] using heq
    have hC'_j₁ : sStar * symmWeightFn L (q j₁) ≤ C' := by
      rcases hcomp j₁ with ⟨h0, hle⟩ | ⟨_, heq⟩
      · dsimp only [q]; rw [h0]; simpa only [s', s_eq, Function.update_of_ne hj₁] using hle
      · have heq' : sStar * symmWeightFn L (q j₁) = C' := by
          simpa only [s', s_eq, Function.update_of_ne hj₁, q] using heq
        exact heq'.le
    have hf_lt : symmWeightFn L (q j₂) < symmWeightFn L (q j₁) :=
      symmWeightFn_strictAntiOn hL ⟨hq_mem.1 j₁, hq_le1 j₁⟩ ⟨hq_mem.1 j₂, hq_le1 j₂⟩ hlt
    have hmul_lt := mul_lt_mul_of_pos_left hf_lt hs_Ioo.1
    linarith
  set p := q i
  have hp_Icc : p ∈ Set.Icc 0 1 := ⟨hq_mem.1 i, hq_le1 i⟩
  have hqj_val : ∀ j : Fin K, j ≠ i → q j = (1 - p) / ((K : ℝ) - 1) := by
    intro j hji
    have hcard : (Finset.univ.erase i).card = K - 1 := by
      have h := Finset.card_erase_add_one (Finset.mem_univ i)
      rw [Finset.card_univ, Fintype.card_fin] at h; omega
    have herase : ∑ k ∈ Finset.univ.erase i, q k = ((K : ℝ) - 1) * q j := by
      have hcongr : ∑ k ∈ Finset.univ.erase i, q k = ∑ _k ∈ Finset.univ.erase i, q j :=
        Finset.sum_congr rfl fun k hk ↦ hq_eq_other k j (Finset.ne_of_mem_erase hk) hji
      rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ K),
        Nat.cast_one]
    have htot := Finset.add_sum_erase Finset.univ q (Finset.mem_univ i)
    rw [hq_mem.2] at htot
    rw [eq_div_iff hKm1_pos.ne', mul_comm]
    dsimp only [p]; linarith
  have hpay_eq : proposerPayoff s' (responderESSContingentStrategy K L s') i =
      (1 - x) * (1 - (1 - p) ^ L) := by
    rw [proposerPayoff_apply]
    simp only [s', Function.update_self, responderESSContingentStrategy_apply,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, p, q]
  rw [hpay_eq]
  rcases eq_or_lt_of_le hp_Icc.1 with hp0 | hp_pos
  · rw [← hp0, sub_zero, one_pow, sub_self, mul_zero]
    exact (equilibriumProposerPayoff_mem_Ioo hK hL).1
  · rcases eq_or_lt_of_le hp_Icc.2 with hp1 | hp_lt1
    · rw [hp1, sub_self, zero_pow (by omega : L ≠ 0), sub_zero, mul_one]
      have hC'_i : x = C' := by
        rcases hcomp i with ⟨h0, _⟩ | ⟨_, heq⟩
        · linarith
        · simpa only [s', Function.update_self, q, p, hp1, symmWeightFn_one (by omega : 1 ≤ L),
            mul_one] using heq
      have hqj₀_zero : q j₀ = 0 := by rw [hqj_val j₀ hj₀i, hp1, sub_self, zero_div]
      have hC'_j₀ : sStar * (L : ℝ) ≤ C' := by
        rcases hcomp j₀ with ⟨_, hle⟩ | ⟨hpos, _⟩
        · simpa only [s', s_eq, Function.update_of_ne hj₀i, symmWeightFn_zero] using hle
        · linarith [hqj₀_zero]
      have hle_aux : 1 - x ≤ eqDevAux K L 1 := by
        dsimp only [eqDevAux]
        simp only [sub_self, zero_pow (by omega : L ≠ 0), zero_div, symmWeightFn_zero, mul_one]
        linarith
      have h1_ne : (1 : ℝ) ≠ 1 / (K : ℝ) := by
        intro h1
        have : (K : ℝ) = 1 := by field_simp [hK_pos.ne'] at h1; linarith
        have hK2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        linarith
      exact hle_aux.trans_lt (heq_p0 ▸ eqDevAux_lt_of_ne hK hL ⟨zero_le_one, le_rfl⟩ h1_ne)
    · have hqj₀_pos : 0 < q j₀ := by
        rw [hqj_val j₀ hj₀i]; exact div_pos (sub_pos.mpr hp_lt1) hKm1_pos
      have hC'_i : x * symmWeightFn L p = C' := by
        rcases hcomp i with ⟨h0, _⟩ | ⟨_, heq⟩
        · linarith
        · simpa only [s', Function.update_self, q, p] using heq
      have hC'_j₀ : sStar * symmWeightFn L ((1 - p) / ((K : ℝ) - 1)) = C' := by
        rcases hcomp j₀ with ⟨h0, _⟩ | ⟨_, heq⟩
        · linarith
        · simpa only [s', s_eq, Function.update_of_ne hj₀i, ← hqj_val j₀ hj₀i] using heq
      have hp_ne : p ≠ 1 / (K : ℝ) := by
        intro hpeq
        have harg : (1 - p) / ((K : ℝ) - 1) = p := by
          rw [hpeq]; field_simp [hK_pos.ne', hKm1_pos.ne']
        rw [harg] at hC'_j₀
        have hf_ne := (symmWeightFn_bounds hL hp_Icc).2.2.ne'
        exact hne (mul_right_cancel₀ hf_ne (hC'_i.trans hC'_j₀.symm))
      have hpay_aux : (1 - x) * (1 - (1 - p) ^ L) = eqDevAux K L p := by
        have hsymm_p : p * symmWeightFn L p = 1 - (1 - p) ^ L := by
          rw [symmWeightFn_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp_pos.ne']
          field_simp [hp_pos.ne']
        have hx_mul : x * (1 - (1 - p) ^ L) =
            sStar * p * symmWeightFn L ((1 - p) / ((K : ℝ) - 1)) := by
          calc
            x * (1 - (1 - p) ^ L)
              = (x * symmWeightFn L p) * p := by rw [← hsymm_p]; ring
            _ = (sStar * symmWeightFn L ((1 - p) / ((K : ℝ) - 1))) * p := by
                rw [hC'_i, ← hC'_j₀]
            _ = sStar * p * symmWeightFn L ((1 - p) / ((K : ℝ) - 1)) := by ring
        dsimp only [eqDevAux]
        linarith
      rw [hpay_aux, ← heq_p0]
      exact eqDevAux_lt_of_ne hK hL hp_Icc hp_ne

/-- **General $(K, L)$ SPNE sufficiency (any ESS-playing responder strategy)**: for all $K \ge 2$
and $L \ge 2$, if $\sigma$ plays a responder subgame Nash equilibrium at $s' = 0$ and plays the
unique multiplayer ESS `responderESSVector K L s'` on every nonzero subgame $s' \in [0, 1]^K$,
then `(fun _ ↦ equilibriumOffer K L, σ)` is an extensive-form subgame-perfect Nash equilibrium. -/
theorem isSubgamePerfectEquilibrium_equilibriumOffer_of_ess {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {σ : (Fin K → ℝ) → Fin L → Fin K → ℝ}
    (h0 : IsResponderSubgameNashWithReject 0 (σ 0))
    (hess : ∀ s' ∈ offerSet K, s' ≠ 0 → ∀ l : Fin L, σ s' l = responderESSVector K L s') :
    IsSubgamePerfectEquilibrium (fun _ ↦ equilibriumOffer K L) σ := by
  have hs_Ioo := equilibriumOffer_mem_Ioo hK hL
  set s_eq : Fin K → ℝ := fun _ ↦ equilibriumOffer K L
  have hs_eq_mem : s_eq ∈ offerSet K := mem_offerSet_iff.mpr fun _ ↦ ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩
  have hs_eq_ne : s_eq ≠ 0 := fun h ↦ hs_Ioo.1.ne' (congr_fun h ⟨0, by omega⟩)
  rw [isSubgamePerfectEquilibrium_iff]
  refine ⟨fun s' hs' ↦ ?_, hs_eq_mem, fun i x hx ↦ ?_⟩
  · by_cases hs'0 : s' = 0
    · subst hs'0; exact h0
    · have hσ_eq : σ s' = responderESSContingentStrategy K L s' :=
        funext fun l ↦ hess s' hs' hs'0 l
      rw [hσ_eq]
      exact isResponderSubgameNashWithReject_responderESSContingentStrategy hK hL hs'
  · obtain ⟨j₀, hj₀i⟩ : ∃ j₀ : Fin K, j₀ ≠ i := by
      by_cases hi0 : i.1 = 0
      · exact ⟨⟨1, by omega⟩, fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)⟩
      · exact ⟨⟨0, by omega⟩, fun h ↦ hi0 (congrArg Fin.val h).symm⟩
    have hupd_mem : Function.update s_eq i x ∈ offerSet K := by
      rw [mem_offerSet_iff]; intro j
      by_cases hji : j = i
      · subst hji; simpa using hx
      · simpa [s_eq, hji] using ⟨hs_Ioo.1.le, hs_Ioo.2.le⟩
    have hupd_ne : Function.update s_eq i x ≠ 0 := by
      intro h
      have hj0 := congr_fun h j₀
      simp only [s_eq, Function.update_of_ne hj₀i, Pi.zero_apply] at hj0
      linarith [hs_Ioo.1]
    have hσ_upd : σ (Function.update s_eq i x) =
        responderESSContingentStrategy K L (Function.update s_eq i x) :=
      funext fun l ↦ hess _ hupd_mem hupd_ne l
    have hσ_eq : σ s_eq = responderESSContingentStrategy K L s_eq :=
      funext fun l ↦ hess _ hs_eq_mem hs_eq_ne l
    rw [hσ_upd, hσ_eq]
    by_cases hxe : x = equilibriumOffer K L
    · subst hxe
      have hself : Function.update s_eq i (equilibriumOffer K L) = s_eq :=
        Function.update_eq_self i s_eq
      rw [hself]
    · exact (proposerPayoff_update_equilibriumOffer_lt hK hL i hx hxe).le

/-- **Headline General $(K, L)$ SPNE Existence Theorem**: for all $K \ge 2$ proposers and $L \ge 2$
responders, `(fun _ ↦ equilibriumOffer K L, responderESSContingentStrategy K L)` is an
extensive-form subgame-perfect Nash equilibrium (`IsSubgamePerfectEquilibrium`). -/
theorem isSubgamePerfectEquilibrium_equilibriumOffer {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) :
    IsSubgamePerfectEquilibrium (fun _ ↦ equilibriumOffer K L)
      (responderESSContingentStrategy K L) :=
  isSubgamePerfectEquilibrium_equilibriumOffer_of_ess hK hL
    (isResponderSubgameNashWithReject_responderESSContingentStrategy hK hL
      (mem_offerSet_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩))
    fun _ _ _ _ ↦ rfl

private lemma exists_pos_proposerPayoff_update_ess {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {s : Fin K → ℝ} (hs : s ∈ offerSet K) (i : Fin K) :
    ∃ x ∈ Set.Ioo (0 : ℝ) 1,
      0 < proposerPayoff (Function.update s i x)
        (responderESSContingentStrategy K L (Function.update s i x)) i := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hp0_Icc : 1 / (K : ℝ) ∈ Set.Icc 0 1 :=
    ⟨by positivity, (div_le_one hK_pos).mpr (by exact_mod_cast (by omega : 1 ≤ K))⟩
  have hf_pos := (symmWeightFn_bounds hL hp0_Icc).2.2
  have hf_lt_L : symmWeightFn L (1 / (K : ℝ)) < (L : ℝ) := by
    rw [← symmWeightFn_zero L]
    exact symmWeightFn_strictAntiOn hL ⟨le_rfl, zero_le_one⟩ hp0_Icc (by positivity)
  let x₀ : ℝ := (symmWeightFn L (1 / (K : ℝ)) + (L : ℝ)) / (2 * (L : ℝ))
  have hx₀_Ioo : x₀ ∈ Set.Ioo (0 : ℝ) 1 := by
    dsimp only [x₀]
    refine ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
  set s' := Function.update s i x₀
  have hs'_mem : s' ∈ offerSet K := by
    rw [mem_offerSet_iff]; intro j
    by_cases hji : j = i
    · subst hji; simpa [s'] using ⟨hx₀_Ioo.1.le, hx₀_Ioo.2.le⟩
    · simpa [s', hji] using mem_offerSet_iff.mp hs j
  have hs'_ne : s' ≠ 0 := by
    intro h0; have := congr_fun h0 i; simp [s'] at this; linarith [hx₀_Ioo.1]
  set q := responderESSVector K L s'
  set C' := responderESSConstant K L s'
  have hq_mem := responderESSVector_mem_simplexSet hK hL hs'_mem hs'_ne
  obtain ⟨_, hcomp⟩ := responderESSVector_complementarity hK hL hs'_mem hs'_ne
  have hqi_pos : 0 < q i := by
    by_contra hle0
    have hqi0 : q i = 0 := le_antisymm (not_lt.mp hle0) (hq_mem.1 i)
    have hC'_lo : x₀ * (L : ℝ) ≤ C' := by
      rcases hcomp i with ⟨_, hle⟩ | ⟨hpos, _⟩
      · simpa only [s', Function.update_self, symmWeightFn_zero] using hle
      · linarith
    obtain ⟨j₀, hj₀_ge⟩ : ∃ j₀ : Fin K, 1 / (K : ℝ) ≤ q j₀ := by
      by_contra hall; push Not at hall
      have hlt_sum : ∑ j : Fin K, q j < ∑ _j : Fin K, (1 / (K : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty ⟨i, Finset.mem_univ i⟩ fun j _ ↦ hall j
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hK_pos.ne'] at hlt_sum
      linarith [hq_mem.2]
    have hqj₀_pos : 0 < q j₀ := (by positivity : (0 : ℝ) < 1 / (K : ℝ)).trans_le hj₀_ge
    have hqj₀_le1 : q j₀ ≤ 1 :=
      apply_le_one_of_mem_subSimplex (simplexSet_subset_subSimplex K hq_mem) j₀
    have hC'_hi : C' = s' j₀ * symmWeightFn L (q j₀) := by
      rcases hcomp j₀ with ⟨h0, _⟩ | ⟨_, heq⟩
      · linarith
      · exact heq.symm
    have hf_le : symmWeightFn L (q j₀) ≤ symmWeightFn L (1 / (K : ℝ)) :=
      (symmWeightFn_strictAntiOn hL).antitoneOn hp0_Icc ⟨hqj₀_pos.le, hqj₀_le1⟩ hj₀_ge
    have hs'j₀_le1 : s' j₀ ≤ 1 := (mem_offerSet_iff.mp hs'_mem j₀).2
    have hfj₀_pos := (symmWeightFn_bounds hL ⟨hqj₀_pos.le, hqj₀_le1⟩).2.2
    have hC'_le : C' ≤ symmWeightFn L (1 / (K : ℝ)) := by
      calc
        C' = s' j₀ * symmWeightFn L (q j₀) := hC'_hi
        _ ≤ 1 * symmWeightFn L (q j₀) := mul_le_mul_of_nonneg_right hs'j₀_le1 hfj₀_pos.le
        _ ≤ symmWeightFn L (1 / (K : ℝ)) := by linarith
    have hx₀L : x₀ * (L : ℝ) = (symmWeightFn L (1 / (K : ℝ)) + (L : ℝ)) / 2 := by
      dsimp only [x₀]; field_simp [hL_pos.ne']
    linarith
  refine ⟨x₀, hx₀_Ioo, ?_⟩
  rw [proposerPayoff_apply]
  simp only [Function.update_self, responderESSContingentStrategy_apply,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hqi_le1 : q i ≤ 1 :=
    apply_le_one_of_mem_subSimplex (simplexSet_subset_subSimplex K hq_mem) i
  have hpow_lt1 : (1 - q i) ^ L < 1 :=
    pow_lt_one₀ (sub_nonneg.mpr hqi_le1) (by linarith) (by omega : L ≠ 0)
  exact mul_pos (sub_pos.mpr hx₀_Ioo.2) (sub_pos.mpr hpow_lt1)

/-- **SPNE Necessity Theorem**: for $K \ge 2$ and $L \ge 2$, every nonzero offer profile $s \ne 0$
forming a subgame-perfect Nash equilibrium `(s, σ)` against an ESS-playing responder strategy
$\sigma$ lies strictly in $(0, 1)^K$, induces strictly positive responder ESS probabilities
$p_i^*(s) > 0$, and satisfies `IsInteriorProposerStationary`. -/
theorem isInteriorProposerStationary_of_isSubgamePerfectEquilibrium {K L : ℕ}
    (hK : 2 ≤ K) (hL : 2 ≤ L) {s : Fin K → ℝ} (hne : s ≠ 0)
    {σ : (Fin K → ℝ) → Fin L → Fin K → ℝ}
    (hess : ∀ s' ∈ offerSet K, s' ≠ 0 → ∀ l : Fin L, σ s' l = responderESSVector K L s')
    (hspne : IsSubgamePerfectEquilibrium s σ) :
    (∀ i : Fin K, s i ∈ Set.Ioo 0 1) ∧
      IsInteriorProposerStationary K L s
        (responderESSVector K L s) (responderESSConstant K L s) := by
  obtain ⟨_, hs, hopt⟩ := isSubgamePerfectEquilibrium_iff.mp hspne
  set p := responderESSVector K L s
  set C := responderESSConstant K L s
  have hp_mem := responderESSVector_mem_simplexSet hK hL hs hne
  obtain ⟨hC_pos, hcomp⟩ := responderESSVector_complementarity hK hL hs hne
  have hσ_s : σ s = responderESSContingentStrategy K L s := funext fun l ↦ hess s hs hne l
  have hpay_pos : ∀ i : Fin K, 0 < proposerPayoff s (responderESSContingentStrategy K L s) i := by
    intro i
    obtain ⟨x₀, hx₀_Ioo, hx₀_pos⟩ := exists_pos_proposerPayoff_update_ess hK hL hs i
    have hupd_mem : Function.update s i x₀ ∈ offerSet K := by
      rw [mem_offerSet_iff]; intro j
      by_cases hji : j = i
      · subst hji; simpa using ⟨hx₀_Ioo.1.le, hx₀_Ioo.2.le⟩
      · simpa [hji] using mem_offerSet_iff.mp hs j
    have hupd_ne : Function.update s i x₀ ≠ 0 := by
      intro h0; have := congr_fun h0 i; simp at this; linarith [hx₀_Ioo.1]
    have hσ_upd : σ (Function.update s i x₀) =
        responderESSContingentStrategy K L (Function.update s i x₀) :=
      funext fun l ↦ hess _ hupd_mem hupd_ne l
    have hle := hopt i x₀ ⟨hx₀_Ioo.1.le, hx₀_Ioo.2.le⟩
    rw [hσ_upd, hσ_s] at hle
    exact hx₀_pos.trans_le hle
  have hp_le1 : ∀ i : Fin K, p i ≤ 1 := fun i ↦
    apply_le_one_of_mem_subSimplex (simplexSet_subset_subSimplex K hp_mem) i
  have hp_pos : ∀ i : Fin K, 0 < p i := by
    intro i
    by_contra hle0
    have hpi0 : p i = 0 := le_antisymm (not_lt.mp hle0) (hp_mem.1 i)
    have hp_val := hpay_pos i
    rw [proposerPayoff_apply] at hp_val
    simp only [responderESSContingentStrategy_apply, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hp_val
    change 0 < (1 - s i) * (1 - (1 - p i) ^ L) at hp_val
    rw [hpi0, sub_zero, one_pow, sub_self, mul_zero] at hp_val
    exact hp_val.false
  have hrel : ∀ i : Fin K, s i * symmWeightFn L (p i) = C := fun i ↦ by
    rcases hcomp i with ⟨h0, _⟩ | ⟨_, heq⟩
    · linarith [hp_pos i]
    · exact heq
  have hs_Ioo : ∀ i : Fin K, s i ∈ Set.Ioo 0 1 := by
    intro i
    have hpos : 0 < s i := by
      by_contra hle0
      have hsi0 : s i = 0 := le_antisymm (not_lt.mp hle0) (mem_offerSet_iff.mp hs i).1
      have h0 := hrel i; rw [hsi0, zero_mul] at h0; linarith
    have hlt1 : s i < 1 := by
      by_contra hge1
      have hsi1 : s i = 1 := le_antisymm (mem_offerSet_iff.mp hs i).2 (not_lt.mp hge1)
      have hp_val := hpay_pos i
      rw [proposerPayoff_apply, hsi1, sub_self, zero_mul] at hp_val
      exact hp_val.false
    exact ⟨hpos, hlt1⟩
  refine ⟨hs_Ioo, fun i ↦ (hs_Ioo i).1, hp_mem, hp_pos, hC_pos, hrel, fun i ↦ ?_⟩
  let ψ : ℝ → ℝ := fun x ↦ proposerPayoff (Function.update s i x)
    (responderESSContingentStrategy K L (Function.update s i x)) i
  have hloc : IsLocalMax ψ (s i) := by
    filter_upwards [isOpen_Ioo.eventually_mem (hs_Ioo i)] with x hx
    have hupd_mem : Function.update s i x ∈ offerSet K := by
      rw [mem_offerSet_iff]; intro j
      by_cases hji : j = i
      · subst hji; simpa using ⟨hx.1.le, hx.2.le⟩
      · simpa [hji] using mem_offerSet_iff.mp hs j
    have hupd_ne : Function.update s i x ≠ 0 := by
      intro h0; have := congr_fun h0 i; simp at this; linarith [hx.1]
    have hσ_upd : σ (Function.update s i x) =
        responderESSContingentStrategy K L (Function.update s i x) :=
      funext fun l ↦ hess _ hupd_mem hupd_ne l
    have hle := hopt i x ⟨hx.1.le, hx.2.le⟩
    rw [hσ_upd, hσ_s] at hle
    simpa only [ψ, Function.update_eq_self] using hle
  have hderiv := hasDerivAt_proposerPayoff_update hK hL hs hne (hs_Ioo i) hp_pos
  have hzero := hloc.hasDerivAt_eq_zero hderiv
  rw [proposerFirstDerivAt_def] at hzero
  set g : Fin K → ℝ := fun j ↦ -1 / propCurvatureWeight L (p j)
  set H : ℝ := ∑ j : Fin K, g j / s j
  have hg_neg : ∀ j : Fin K, g j < 0 := fun j ↦
    div_neg_of_neg_of_pos (by norm_num)
      (propCurvatureWeight_bounds hL ⟨(hp_pos j).le, hp_le1 j⟩).2
  have hH_neg : H < 0 :=
    Finset.sum_neg (fun j _ ↦ div_neg_of_neg_of_pos (hg_neg j) (hs_Ioo j).1)
      ⟨i, Finset.mem_univ i⟩
  have hpre_pos : 0 < g i * C / (s i ^ 2 * H) :=
    div_pos_of_neg_of_neg
      (mul_neg_of_neg_of_pos (hg_neg i) hC_pos)
      (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (hs_Ioo i).1.ne') hH_neg)
  exact (mul_eq_zero.mp hzero).resolve_left hpre_pos.ne'

/-- **General $(K, L)$ Nonzero SPNE Characterization**: for $K \ge 2$, $L \ge 2$, any contingent
responder strategy $\sigma$ playing a subgame Nash equilibrium at $0$ and the unique multiplayer ESS
on every nonzero subgame $s' \in [0, 1]^K$, and any nonzero offer profile $s \ne 0$, `(s, σ)` is a
subgame-perfect Nash equilibrium if and only if `s = fun _ ↦ equilibriumOffer K L`. -/
theorem isSubgamePerfectEquilibrium_nonzero_iff {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L)
    {σ : (Fin K → ℝ) → Fin L → Fin K → ℝ}
    (h0 : IsResponderSubgameNashWithReject 0 (σ 0))
    (hess : ∀ s' ∈ offerSet K, s' ≠ 0 → ∀ l : Fin L, σ s' l = responderESSVector K L s')
    {s : Fin K → ℝ} (hne : s ≠ 0) :
    IsSubgamePerfectEquilibrium s σ ↔ s = fun _ ↦ equilibriumOffer K L := by
  refine ⟨fun hspne ↦ ?_, fun hs_eq ↦ hs_eq ▸
    isSubgamePerfectEquilibrium_equilibriumOffer_of_ess hK hL h0 hess⟩
  have hstat := (isInteriorProposerStationary_of_isSubgamePerfectEquilibrium hK hL hne hess hspne).2
  exact ((isInteriorProposerStationary_iff hK hL).mp hstat).1

/-- **Headline General $(K, L)$ SPNE Equivalence Theorem**: for all $K \ge 2$ proposers, $L \ge 2$
responders, and any stage-1 offer profile $s : \mathrm{Fin}\,K \to \mathbb{R}$ (including $s = 0$),
`(s, responderESSContingentStrategy K L)` is an extensive-form subgame-perfect Nash equilibrium if
and only if `s = fun _ ↦ equilibriumOffer K L` (`main.tex` eq. (13)). -/
theorem isSubgamePerfectEquilibrium_responderESSContingentStrategy_iff {K L : ℕ}
    (hK : 2 ≤ K) (hL : 2 ≤ L) {s : Fin K → ℝ} :
    IsSubgamePerfectEquilibrium s (responderESSContingentStrategy K L) ↔
      s = fun _ ↦ equilibriumOffer K L := by
  by_cases hs0 : s = 0
  · subst hs0
    refine ⟨fun hspne ↦ ?_, fun h0 ↦ ?_⟩
    · exfalso
      obtain ⟨_, hs_mem, hopt⟩ := isSubgamePerfectEquilibrium_iff.mp hspne
      obtain ⟨x₀, hx₀_Ioo, hx₀_pos⟩ :=
        exists_pos_proposerPayoff_update_ess hK hL hs_mem ⟨0, by omega⟩
      have hle := hopt ⟨0, by omega⟩ x₀ ⟨hx₀_Ioo.1.le, hx₀_Ioo.2.le⟩
      have h0_pay : proposerPayoff (0 : Fin K → ℝ)
          (responderESSContingentStrategy K L 0) ⟨0, by omega⟩ = 0 := by
        simp [proposerPayoff_apply]
      rw [h0_pay] at hle
      linarith
    · exfalso
      exact (equilibriumOffer_mem_Ioo hK hL).1.ne' (congr_fun h0 ⟨0, by omega⟩).symm
  · exact isSubgamePerfectEquilibrium_nonzero_iff hK hL
      (isResponderSubgameNashWithReject_responderESSContingentStrategy hK hL
        (mem_offerSet_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩))
      (fun _ _ _ _ ↦ rfl) hs0

/-- **Headline General $(K, L)$ SPNE Existence and Uniqueness Theorem**: for all $K \ge 2$ proposers
and $L \ge 2$ responders, there exists a **unique** offer profile $s : \mathrm{Fin}\,K \to
\mathbb{R}$ forming a subgame-perfect Nash equilibrium with `responderESSContingentStrategy K L`,
namely `s = fun _ ↦ equilibriumOffer K L`. -/
theorem existsUnique_isSubgamePerfectEquilibrium {K L : ℕ} (hK : 2 ≤ K) (hL : 2 ≤ L) :
    ∃! s : Fin K → ℝ, IsSubgamePerfectEquilibrium s (responderESSContingentStrategy K L) :=
  ⟨fun _ ↦ equilibriumOffer K L, isSubgamePerfectEquilibrium_equilibriumOffer hK hL,
    fun _ hs ↦ (isSubgamePerfectEquilibrium_responderESSContingentStrategy_iff hK hL).mp hs⟩

end GeneralSubgamePerfectEquilibrium

end Papers.arxiv_2408_02410
