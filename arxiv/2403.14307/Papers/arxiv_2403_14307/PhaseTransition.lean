module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alberici, Pierluigi Contucci,
   Emanuele Mingione, Filippo Zimmaro, "Ferromagnetic Ising Model on multiregular random
   graphs", arXiv:2403.14307 (v1), https://arxiv.org/abs/2403.14307v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2403_14307.SpectralPhase
public import Papers.arxiv_2403_14307.ThermodynamicLimit

import Mathlib.Analysis.Analytic.IsolatedZeros
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# High-Temperature Uniqueness, Zero-Field Phase Transition, and Figure 1 Witness

Proves Theorem `main: high temperatures`, Theorem `main: phase transition`, non-analyticity of
the spontaneous magnetization at $\beta_c = \mathrm{artanh}(\rho(\bar{\boldsymbol{M}})^{-1})$,
and constructs a concrete 3-class joint non-vacuity witness from Figure 1 of
Alberici–Contucci–Mingione–Zimmaro (`arXiv:2403.14307v1`, `Draft2.tex` Sections 2 and 4.1).

## Main declarations
- Theorem `main: high temperatures` (`Draft2.tex:245–253`, `1176–1196`): `bp_unique_of_highTemp`,
  `main_highTemp_magnetization_convergence`, `main_highTemp_magnetization_convergence_toReal`,
  `main_highTemp_classAvgMagnetization_convergence`, `main_highTemp_avgMagnetization_convergence`.
- Theorem `main: phase transition` (`Draft2.tex:329–349`, `1199–1241`):
  `spontaneousMagnetization`, `spontaneousMagnetization_def`,
  `tendsto_spontaneousMagnetization_limit`, `main_phaseTransition_subcritical`,
  `main_phaseTransition_supercritical`, `main_phaseTransition`,
  `spontaneousMagnetization_not_analyticAt_criticalBeta`.
- Figure 1 intended-domain witness (`Draft2.tex:109–114`): `fig1K`, `fig1Alpha`, `fig1K_apply`,
  `fig1Alpha_apply`, `fig1_feasible`, `fig1_admissible_20`, `fig1_nonempty_kRegularGraphs_20`,
  `fig1_classDeg_ge_two`, `fig1_not_simplyCyclic`, `fig1_unweightedSpectralRadius_ge`,
  `fig1_unweightedSpectralRadius_gt_one`, `fig1_joint_nonvacuity`.

## Source correspondence (`Draft2.tex`, `arXiv:2403.14307v1`)
- Figure 1 (`Draft2.tex:109–114`): `fig1K`, `fig1Alpha`, and associated witnesses.
- Theorem `main: high temperatures` (`Draft2.tex:245–253`, proof L1176–1196):
  `bp_unique_of_highTemp`, `main_highTemp_magnetization_convergence`,
  `main_highTemp_avgMagnetization_convergence`.
- Theorem `main: phase transition` (`Draft2.tex:329–349`, proof L1199–1241):
  `spontaneousMagnetization`, `main_phaseTransition_subcritical`,
  `main_phaseTransition_supercritical`, `main_phaseTransition`,
  `spontaneousMagnetization_not_analyticAt_criticalBeta`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2403_14307

open Finset Filter Matrix MeasureTheory ProbabilityTheory Set SimpleGraph
open scoped ENNReal Topology

/-! ### 1. Theorem `main: high temperatures` (Arbitrary External Fields) -/

section HighTemperatureLimit

/-- High-temperature uniqueness and global convergence from arbitrary extended-real boundary fields
and arbitrary real initializations when $\rho(\boldsymbol{M}) < 1$ (`Draft2.tex:252`). -/
theorem bp_unique_of_highTemp {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {β : Matrix (Fin n) (Fin n) ℝ} {h : Fin n → ℝ}
    (hβ : ∀ a b, 0 ≤ β a b) (hρ : nonBacktrackingSpectralRadius k β < 1) :
    let zBar := bpLimit k β h (fun _ ↦ ⊤)
    IsBPFixedPoint k β h zBar ∧
    (∃! z : EdgeIdx k → ℝ, IsBPFixedPoint k β h z) ∧
    (∀ hStar : EdgeIdx k → EReal,
      Filter.Tendsto (fun s ↦ bpIterReal k β h hStar s) Filter.atTop (nhds zBar)) ∧
    (∀ z₀ : EdgeIdx k → ℝ,
      Filter.Tendsto (fun s ↦ (bpStep k β h)^[s] z₀) Filter.atTop (nhds zBar)) := by
  obtain ⟨hbot_eq_top, huniq, hconv⟩ := bp_unique_of_spectralRadius_lt_one k h hβ hρ
  dsimp only
  rw [← hbot_eq_top]
  refine ⟨isBPFixedPoint_bpLimit_bot k h hβ, huniq, hconv, fun z₀ ↦ ?_⟩
  simpa only [iterate_bpStep_eq_bpIterReal] using hconv (fun e ↦ ((z₀ e - h e.1.1 : ℝ) : EReal))

/-- **Theorem `main: high temperatures`** (`Draft2.tex:245–253`): when $\rho(\boldsymbol{M}) < 1$,
for **arbitrary** external fields $\boldsymbol{h} \in \mathbb{R}^n$, every single-spin magnetization
$\langle \sigma_i \rangle_{G_N}$ ($i \in C_a$) converges in $L^r(\mathbb{P})$ ($r \ge 1$) to
`rootMagnetization k β h (bpLimit k β h (fun _ ↦ ⊤)) a`. -/
theorem main_highTemp_magnetization_convergence {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} (h : Fin n → ℝ)
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hρ : nonBacktrackingSpectralRadius k β < 1) (a : Fin n) (idx : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun N ↦ eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (if hlt : idx < classCard α N a then
            graphMagnetization Sigma.fst G β h ⟨a, ⟨idx, hlt⟩⟩ else 0) -
          rootMagnetization k β h (bpLimit k β h (fun _ ↦ ⊤)) a)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N))
      (admissibleFilter k α) (nhds 0) := by
  let zBar := bpLimit k β h (fun _ ↦ ⊤)
  let L : ℝ := rootMagnetization k β h zBar a
  let S : (N : ℕ) → Finset (SimpleGraph (VertexSet α N)) := fun N ↦ kRegularGraphs k α N
  let X : (N : ℕ) → SimpleGraph (VertexSet α N) → ℝ := fun N G ↦
    if hlt : idx < classCard α N a then graphMagnetization Sigma.fst G β h ⟨a, ⟨idx, hlt⟩⟩ else 0
  have hconv := (bp_unique_of_highTemp (h := h) hβ.nonneg hρ).2.2.1
  have hcont := (continuous_rootMagnetization k β h a).tendsto zBar
  have ht_bot : Filter.Tendsto
      (fun t : ℕ ↦ rootMagnetization k β h (bpIterReal k β h (fun _ ↦ ⊥) (t - 1)) a)
      Filter.atTop (nhds L) :=
    (hcont.comp (hconv (fun _ ↦ ⊥))).comp (Filter.tendsto_sub_atTop_nat 1)
  have ht_top : Filter.Tendsto
      (fun t : ℕ ↦ rootMagnetization k β h (bpIterReal k β h (fun _ ↦ ⊤) (t - 1)) a)
      Filter.atTop (nhds L) :=
    (hcont.comp (hconv (fun _ ↦ ⊤))).comp (Filter.tendsto_sub_atTop_nat 1)
  have hX_bd : ∀ᶠ N in admissibleFilter k α, ∀ G ∈ S N, |X N G| ≤ 1 :=
    Filter.Eventually.of_forall fun N G _ ↦ by
      dsimp only [X]; split_ifs
      · exact abs_graphMagnetization_le_one Sigma.fst G β h _
      · norm_num
  have hL_bd : |L| ≤ 1 := by
    dsimp only [L]; rw [rootMagnetization_def]; exact (abs_tanh_lt_one _).le
  refine tendsto_eLpNorm_uniformFinsetMeasure_of_good_eLpNorm S X L r hr
    (eventually_nonempty_kRegularGraphs hf) hX_bd hL_bd fun ε hε ↦ ?_
  have hev_t : ∀ᶠ t : ℕ in Filter.atTop,
      2 ≤ t ∧
      |rootMagnetization k β h (bpIterReal k β h (fun _ ↦ ⊥) (t - 1)) a - L| ≤ ε ∧
      |rootMagnetization k β h (bpIterReal k β h (fun _ ↦ ⊤) (t - 1)) a - L| ≤ ε :=
    (Filter.eventually_ge_atTop 2).and
      ((ht_bot.eventually (Metric.closedBall_mem_nhds L hε)).and
        (ht_top.eventually (Metric.closedBall_mem_nhds L hε)))
  obtain ⟨t, ht2, hbot_le, htop_le⟩ := hev_t.exists
  let Good : (N : ℕ) → SimpleGraph (VertexSet α N) → Prop := fun N G ↦
    ∃ hi : idx < classCard α N a, (ballGraph G ⟨a, ⟨idx, hi⟩⟩ t).IsTree
  refine ⟨Good, Filter.Eventually.of_forall fun N G hGS hGgood ↦ ?_, ?_⟩
  · obtain ⟨hi, hTree⟩ := hGgood
    have hGreg : IsKRegularGraph k α N G := mem_kRegularGraphs.mp hGS
    have hX_eq : X N G = graphMagnetization Sigma.fst G β h ⟨a, ⟨idx, hi⟩⟩ := dite_eq_left hi
    have hbounds := fkg_ball_magnetization_bounds Sigma.fst G hβ h ⟨a, ⟨idx, hi⟩⟩ t
    have hbot_eq := ballGraph_pinned_magnetization_minus_of_isTree hGreg hf.k_ne_zero_iff hβ.symm h
      ⟨a, ⟨idx, hi⟩⟩ ht2 hTree
    have htop_eq := ballGraph_pinned_magnetization_plus_of_isTree hGreg hf.k_ne_zero_iff hβ.symm h
      ⟨a, ⟨idx, hi⟩⟩ ht2 hTree
    have hlo : L - ε ≤ X N G := by
      have := (abs_le.mp (by simpa [Real.dist_eq] using hbot_le)).1
      linarith [hbounds.1, hbot_eq]
    have hhi : X N G ≤ L + ε := by
      have := (abs_le.mp (by simpa [Real.dist_eq] using htop_le)).2
      linarith [hbounds.2, htop_eq]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact tendsto_prob_ball_isTree hf a idx t

/-- Real-valued `eLpNorm.toReal` form of `main_highTemp_magnetization_convergence`. -/
theorem main_highTemp_magnetization_convergence_toReal {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} (h : Fin n → ℝ)
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hρ : nonBacktrackingSpectralRadius k β < 1) (a : Fin n) (idx : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun N ↦ (eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (if hlt : idx < classCard α N a then
            graphMagnetization Sigma.fst G β h ⟨a, ⟨idx, hlt⟩⟩ else 0) -
          rootMagnetization k β h (bpLimit k β h (fun _ ↦ ⊤)) a)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N)).toReal)
      (admissibleFilter k α) (nhds 0) :=
  (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
    (main_highTemp_magnetization_convergence h hf hβ hρ a idx hr)

/-- High-temperature class-average magnetization convergence in $L^r(\mathbb{P})$ for arbitrary
external fields. -/
theorem main_highTemp_classAvgMagnetization_convergence {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} (h : Fin n → ℝ)
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hρ : nonBacktrackingSpectralRadius k β < 1) (a : Fin n) {r : ℝ} (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun N ↦ eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ i : Fin (classCard α N a),
            graphMagnetization Sigma.fst G β h ⟨a, i⟩) -
          (α a : ℝ) * rootMagnetization k β h (bpLimit k β h (fun _ ↦ ⊤)) a)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N))
      (admissibleFilter k α) (nhds 0) :=
  classAvgMagnetization_tendsto_of_single hf hr a
    (main_highTemp_magnetization_convergence h hf hβ hρ a 0 hr)

/-- High-temperature macroscopic average magnetization convergence in $L^r(\mathbb{P})$ for
arbitrary external fields (`Draft2.tex:245–253`). -/
theorem main_highTemp_avgMagnetization_convergence {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ} (h : Fin n → ℝ)
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hρ : nonBacktrackingSpectralRadius k β < 1) {r : ℝ} (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun N ↦ eLpNorm
        (fun G : SimpleGraph (VertexSet α N) ↦
          (N : ℝ)⁻¹ * (∑ v : VertexSet α N, graphMagnetization Sigma.fst G β h v) -
          ∑ a : Fin n, (α a : ℝ) * rootMagnetization k β h (bpLimit k β h (fun _ ↦ ⊤)) a)
        (ENNReal.ofReal r) (randomKRegularMeasure k α N))
      (admissibleFilter k α) (nhds 0) :=
  avgMagnetization_tendsto_of_classAvg hr
    fun a ↦ main_highTemp_classAvgMagnetization_convergence h hf hβ hρ a hr

end HighTemperatureLimit

/-! ### 2. Theorem `main: phase transition` and Non-Analyticity at $\beta_c$ -/

section PhaseTransition

/-- Zero-field spontaneous magnetization $S_a(\boldsymbol{\beta}) := \lim_{h \to 0^+}
\bar{m}_a(\boldsymbol{\beta}, h)$ (`Draft2.tex:335`, Eq. `eq: spontaneous`). -/
@[expose] noncomputable def spontaneousMagnetization {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) (a : Fin n) : ℝ :=
  Filter.limUnder (𝓝[>] (0 : ℝ))
    (fun h₀ ↦ rootMagnetization k β (fun _ ↦ h₀) (bpLimit k β (fun _ ↦ h₀) (fun _ ↦ ⊤)) a)

/-- Definitional unfolding of `spontaneousMagnetization`. -/
theorem spontaneousMagnetization_def {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    (β : Matrix (Fin n) (Fin n) ℝ) (a : Fin n) :
    spontaneousMagnetization k β a =
      Filter.limUnder (𝓝[>] (0 : ℝ))
        (fun h₀ ↦ rootMagnetization k β (fun _ ↦ h₀)
          (bpLimit k β (fun _ ↦ h₀) (fun _ ↦ ⊤)) a) := rfl

private lemma monotone_bpLimit_homog_field {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ a b, 0 ≤ β a b) :
    Monotone (fun h₀ : ℝ ↦ bpLimit k β (fun _ ↦ h₀) (fun _ ↦ ⊤)) := fun h₁ h₂ hle ↦
  bpLimit_field_mono k hβ (fun _ ↦ hle) (fun _ ↦ ⊤)
    (tendsto_bpIterReal_top k (fun _ ↦ h₁) hβ)
    (tendsto_bpIterReal_top k (fun _ ↦ h₂) hβ)

private lemma exists_rightLimit_bpLimit_homog {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ)
    {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ a b, 0 ≤ β a b) :
    ∃ zTilde : EdgeIdx k → ℝ,
      Filter.Tendsto (fun h₀ : ℝ ↦ bpLimit k β (fun _ ↦ h₀) (fun _ ↦ ⊤))
        (𝓝[>] (0 : ℝ)) (nhds zTilde) ∧
      IsBPFixedPoint k β 0 zTilde ∧
      bpLimit k β 0 (fun _ ↦ ⊤) ≤ zTilde := by
  have hmono := monotone_bpLimit_homog_field k hβ
  let zTilde : EdgeIdx k → ℝ := fun e ↦
    sInf ((fun h₀ : ℝ ↦ bpLimit k β (fun _ ↦ h₀) (fun _ ↦ ⊤) e) '' Set.Ioi 0)
  have ht : Filter.Tendsto (fun h₀ : ℝ ↦ bpLimit k β (fun _ ↦ h₀) (fun _ ↦ ⊤))
      (𝓝[>] (0 : ℝ)) (nhds zTilde) := by
    rw [tendsto_pi_nhds]; intro e
    exact Monotone.tendsto_nhdsGT (fun _ _ hle ↦ hmono hle e) (0 : ℝ)
  have hfp : IsBPFixedPoint k β 0 zTilde := by
    rw [isBPFixedPoint_iff]; intro e
    have hlhs : Filter.Tendsto (fun h₀ : ℝ ↦ bpLimit k β (fun _ ↦ h₀) (fun _ ↦ ⊤) e)
        (𝓝[>] (0 : ℝ)) (nhds (zTilde e)) := (tendsto_pi_nhds.mp ht e)
    have hid : Filter.Tendsto (fun h₀ : ℝ ↦ h₀) (𝓝[>] (0 : ℝ)) (nhds (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hstep : Filter.Tendsto
        (fun h₀ : ℝ ↦ bpStep k β (fun _ ↦ h₀) (bpLimit k β (fun _ ↦ h₀) (fun _ ↦ ⊤)) e)
        (𝓝[>] (0 : ℝ)) (nhds (bpStep k β 0 zTilde e)) := by
      simp_rw [bpStep_def, Pi.zero_apply]
      refine hid.add (tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun c _ ↦ ?_)
      by_cases hc : k c e.1.1 ≠ 0
      · simp_rw [dite_eq_left hc]
        exact tendsto_const_nhds.mul
          ((continuous_cavityF (β e.1.1 c)).continuousAt.tendsto.comp
            (tendsto_pi_nhds.mp ht ⟨(c, e.1.1), hc⟩))
      · simp_rw [dite_eq_right hc]; exact tendsto_const_nhds
    have heq_fn :
        (fun h₀ : ℝ ↦ bpLimit k β (fun _ ↦ h₀) (fun _ ↦ ⊤) e) =
        fun h₀ ↦ bpStep k β (fun _ ↦ h₀) (bpLimit k β (fun _ ↦ h₀) (fun _ ↦ ⊤)) e :=
      funext fun h₀ ↦
        ((isBPFixedPoint_iff k β (fun _ ↦ h₀)).mp
          (isBPFixedPoint_bpLimit_top k (fun _ ↦ h₀) hβ) e).symm
    exact tendsto_nhds_unique (heq_fn ▸ hstep) hlhs
  have hge : bpLimit k β 0 (fun _ ↦ ⊤) ≤ zTilde := fun e ↦
    ge_of_tendsto (f := fun h₀ : ℝ ↦ bpLimit k β (fun _ ↦ h₀) (fun _ ↦ ⊤) e)
      (tendsto_pi_nhds.mp ht e) <| by
      filter_upwards [self_mem_nhdsWithin] with h₀ hh₀
      exact hmono (le_of_lt (Set.mem_Ioi.mp hh₀)) e
  exact ⟨zTilde, ht, hfp, hge⟩

private lemma tendsto_rootCavity_homog {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {β : Matrix (Fin n) (Fin n) ℝ} {zTilde : EdgeIdx k → ℝ}
    (hzTilde : Filter.Tendsto (fun h₀ : ℝ ↦ bpLimit k β (fun _ ↦ h₀) (fun _ ↦ ⊤))
      (𝓝[>] (0 : ℝ)) (nhds zTilde)) (a : Fin n) :
    Filter.Tendsto
      (fun h₀ : ℝ ↦ rootCavity k β (fun _ ↦ h₀) (bpLimit k β (fun _ ↦ h₀) (fun _ ↦ ⊤)) a)
      (𝓝[>] (0 : ℝ)) (nhds (rootCavity k β 0 zTilde a)) := by
  have hid : Filter.Tendsto (fun h₀ : ℝ ↦ h₀) (𝓝[>] (0 : ℝ)) (nhds (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  simp_rw [rootCavity_def, Pi.zero_apply]
  refine hid.add (tendsto_finsetSum (Finset.univ : Finset (Fin n)) fun c _ ↦ ?_)
  by_cases hc : k c a ≠ 0
  · simp_rw [dite_eq_left hc]
    exact tendsto_const_nhds.mul
      ((continuous_cavityF (β a c)).continuousAt.tendsto.comp
        (tendsto_pi_nhds.mp hzTilde ⟨(c, a), hc⟩))
  · simp_rw [dite_eq_right hc]; exact tendsto_const_nhds

/-- Existence and exact characterization of the right-hand limit defining
`spontaneousMagnetization` (`Draft2.tex:1205–1218`). -/
theorem tendsto_spontaneousMagnetization_limit {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ a b, 0 ≤ β a b) (a : Fin n) :
    Filter.Tendsto
      (fun h₀ : ℝ ↦ rootMagnetization k β (fun _ ↦ h₀)
        (bpLimit k β (fun _ ↦ h₀) (fun _ ↦ ⊤)) a)
      (𝓝[>] (0 : ℝ)) (nhds (spontaneousMagnetization k β a)) := by
  obtain ⟨zTilde, hzTilde, _, _⟩ := exists_rightLimit_bpLimit_homog k hβ
  have ht : Filter.Tendsto
      (fun h₀ : ℝ ↦ rootMagnetization k β (fun _ ↦ h₀)
        (bpLimit k β (fun _ ↦ h₀) (fun _ ↦ ⊤)) a)
      (𝓝[>] (0 : ℝ)) (nhds (rootMagnetization k β 0 zTilde a)) :=
    Real.continuous_tanh.continuousAt.tendsto.comp (tendsto_rootCavity_homog hzTilde a)
  simpa only [spontaneousMagnetization_def, ht.limUnder_eq] using ht

/-- **Theorem `main: phase transition`, subcritical zero-field regime** (`Draft2.tex:340`,
`1220`): when $\rho(\boldsymbol{M}) < 1$, $S_a(\boldsymbol{\beta}) = 0$. -/
theorem main_phaseTransition_subcritical {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {β : Matrix (Fin n) (Fin n) ℝ} (hβ : ∀ a b, 0 ≤ β a b)
    (hρ : nonBacktrackingSpectralRadius k β < 1) (a : Fin n) :
    spontaneousMagnetization k β a = 0 := by
  obtain ⟨zTilde, hzTilde, hfp, _⟩ := exists_rightLimit_bpLimit_homog k hβ
  obtain ⟨_, huniq, _⟩ := bp_zero_fields_subcritical hβ hρ
  have hz0 : zTilde = 0 := huniq.unique hfp (isBPFixedPoint_zero_zero β)
  have hcav : Filter.Tendsto
      (fun h₀ : ℝ ↦ rootCavity k β (fun _ ↦ h₀) (bpLimit k β (fun _ ↦ h₀) (fun _ ↦ ⊤)) a)
      (𝓝[>] (0 : ℝ)) (nhds 0) := by
    have hlim0 : rootCavity k β 0 zTilde a = 0 := by
      rw [hz0, rootCavity_def, Pi.zero_apply, zero_add]
      exact Finset.sum_eq_zero fun c _ ↦ by
        split_ifs <;> simp [cavityF_zero_right]
    conv_rhs => rw [← hlim0]
    exact tendsto_rootCavity_homog hzTilde a
  have ht : Filter.Tendsto
      (fun h₀ : ℝ ↦ rootMagnetization k β (fun _ ↦ h₀)
        (bpLimit k β (fun _ ↦ h₀) (fun _ ↦ ⊤)) a)
      (𝓝[>] (0 : ℝ)) (nhds 0) := by
    simpa only [Function.comp_def, rootMagnetization_def, Real.tanh_zero] using
      Real.continuous_tanh.continuousAt.tendsto.comp hcav
  exact ht.limUnder_eq

/-- **Theorem `main: phase transition`, supercritical zero-field regime** (`Draft2.tex:341`,
`1222–1241`): when $\rho(\boldsymbol{M}) > 1$ (with $k_a \ge 2$ and $\mathcal{G}$ not simply
cyclic), $S_a(\boldsymbol{\beta}) = \tanh(\sum_{c \in \mathcal{E}_a} k_{ac}
F_{\beta_{ac}}(\bar{z}_c^{(a)+})) > 0$. -/
theorem main_phaseTransition_supercritical {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ}
    {α : Fin n → ℚ} {β : Matrix (Fin n) (Fin n) ℝ}
    (hf : IsFeasibleMultiregular k α) (hβ : IsFerromagneticCoupling k β)
    (hdeg : ∀ a : Fin n, 2 ≤ classDeg k a) (hnc : ¬ IsSimplyCyclic k)
    (hρ : 1 < nonBacktrackingSpectralRadius k β) (a : Fin n) :
    spontaneousMagnetization k β a =
      rootMagnetization k β 0 (bpLimit k β 0 (fun _ ↦ ⊤)) a ∧
    0 < spontaneousMagnetization k β a := by
  let zPos : EdgeIdx k → ℝ := bpLimit k β 0 (fun _ ↦ ⊤)
  obtain ⟨_, hzPos_pos, _, _, _, _, _, _, huniq_nn, _, hmag_pos⟩ :=
    bp_zero_fields_supercritical hf hβ hdeg hnc hρ
  obtain ⟨zTilde, hzTilde, hfp, hge⟩ := exists_rightLimit_bpLimit_homog k hβ.nonneg
  have hzTilde_pos : ∀ e, 0 < zTilde e := fun e ↦ (hzPos_pos e).trans_le (hge e)
  have hzTilde_ne : zTilde ≠ 0 := by
    obtain ⟨e₀⟩ := hf.nonempty_edgeIdx
    exact fun h0 ↦ (hzTilde_pos e₀).ne' (congrFun h0 e₀)
  have hz_eq : zTilde = zPos := huniq_nn zTilde (fun e ↦ (hzTilde_pos e).le) hzTilde_ne hfp
  have hcav : Filter.Tendsto
      (fun h₀ : ℝ ↦ rootCavity k β (fun _ ↦ h₀) (bpLimit k β (fun _ ↦ h₀) (fun _ ↦ ⊤)) a)
      (𝓝[>] (0 : ℝ)) (nhds (rootCavity k β 0 zPos a)) := by
    rw [← hz_eq]
    exact tendsto_rootCavity_homog hzTilde a
  have ht : Filter.Tendsto
      (fun h₀ : ℝ ↦ rootMagnetization k β (fun _ ↦ h₀)
        (bpLimit k β (fun _ ↦ h₀) (fun _ ↦ ⊤)) a)
      (𝓝[>] (0 : ℝ)) (nhds (rootMagnetization k β 0 zPos a)) :=
    Real.continuous_tanh.continuousAt.tendsto.comp hcav
  have hS_eq : spontaneousMagnetization k β a = rootMagnetization k β 0 zPos a := ht.limUnder_eq
  exact ⟨hS_eq, hS_eq ▸ hmag_pos a⟩

/-- **Theorem `main: phase transition`** (`Draft2.tex:329–346`): under $k_a \ge 2$ and $\mathcal{G}$
not simply cyclic, for every $h_0 > 0$ the single-spin magnetization converges in $L^r(\mathbb{P})$
to $\bar{m}_a(\boldsymbol{\beta}, h_0)$, its $h_0 \to 0^+$ limit defines
$S_a(\boldsymbol{\beta})$, and $S_a(\boldsymbol{\beta}) = 0$ for $\rho(\boldsymbol{M}) < 1$ while
$S_a(\boldsymbol{\beta}) = \bar{m}_a(\boldsymbol{\beta}, 0; \bar{\boldsymbol{z}}^+) > 0$ for
$\rho(\boldsymbol{M}) > 1$. -/
theorem main_phaseTransition {n : ℕ} {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    {β : Matrix (Fin n) (Fin n) ℝ} (hf : IsFeasibleMultiregular k α)
    (hβ : IsFerromagneticCoupling k β) (hdeg : ∀ a : Fin n, 2 ≤ classDeg k a)
    (hnc : ¬ IsSimplyCyclic k) (a : Fin n) :
    (∀ (h₀ : ℝ), 0 < h₀ → ∀ (idx : ℕ) {r : ℝ}, 1 ≤ r →
      Filter.Tendsto
        (fun N ↦ (eLpNorm
          (fun G : SimpleGraph (VertexSet α N) ↦
            (if hlt : idx < classCard α N a then
              graphMagnetization Sigma.fst G β (fun _ ↦ h₀) ⟨a, ⟨idx, hlt⟩⟩ else 0) -
            rootMagnetization k β (fun _ ↦ h₀)
              (bpLimit k β (fun _ ↦ h₀) (fun _ ↦ ⊤)) a)
          (ENNReal.ofReal r) (randomKRegularMeasure k α N)).toReal)
        (admissibleFilter k α) (nhds 0)) ∧
    Filter.Tendsto
      (fun h₀ : ℝ ↦ rootMagnetization k β (fun _ ↦ h₀)
        (bpLimit k β (fun _ ↦ h₀) (fun _ ↦ ⊤)) a)
      (𝓝[>] (0 : ℝ)) (nhds (spontaneousMagnetization k β a)) ∧
    (nonBacktrackingSpectralRadius k β < 1 → spontaneousMagnetization k β a = 0) ∧
    (1 < nonBacktrackingSpectralRadius k β →
      spontaneousMagnetization k β a =
        rootMagnetization k β 0 (bpLimit k β 0 (fun _ ↦ ⊤)) a ∧
      0 < spontaneousMagnetization k β a) :=
  ⟨fun _ hh₀ idx _ hr ↦
      main_magnetization_convergence hf hβ (Or.inl fun _ ↦ hh₀) a idx hr,
    tendsto_spontaneousMagnetization_limit hβ.nonneg a,
    fun hρ ↦ main_phaseTransition_subcritical hβ.nonneg hρ a,
    fun hρ ↦ main_phaseTransition_supercritical hf hβ hdeg hnc hρ a⟩

private lemma isFerromagneticCoupling_const {n : ℕ} (k : Matrix (Fin n) (Fin n) ℕ) {β₀ : ℝ}
    (hβ₀ : 0 < β₀) : IsFerromagneticCoupling k (Matrix.of fun _ _ ↦ β₀) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ hβ₀, fun _ _ ↦ hβ₀.le⟩

/-- **Non-analyticity at the critical inverse temperature** (`Draft2.tex:348`): for homogeneous
couplings $\beta_{ab} \equiv \beta_0$ with $k_a \ge 2$, $\mathcal{G}$ not simply cyclic, and
$\rho(\bar{\boldsymbol{M}}) > 1$, the spontaneous magnetization $\beta_0 \mapsto
S_a(\beta_0)$ is not real-analytic at $\beta_c = \mathrm{artanh}(\rho(\bar{\boldsymbol{M}})^{-1})$.
-/
theorem spontaneousMagnetization_not_analyticAt_criticalBeta {n : ℕ}
    {k : Matrix (Fin n) (Fin n) ℕ} {α : Fin n → ℚ}
    (hf : IsFeasibleMultiregular k α) (hdeg : ∀ a : Fin n, 2 ≤ classDeg k a)
    (hnc : ¬ IsSimplyCyclic k) (hρ : 1 < unweightedSpectralRadius k) (a : Fin n) :
    ¬ AnalyticAt ℝ (fun β₀ : ℝ ↦ spontaneousMagnetization k (Matrix.of fun _ _ ↦ β₀) a)
        (Real.artanh (unweightedSpectralRadius k)⁻¹) := by
  let βc : ℝ := Real.artanh (unweightedSpectralRadius k)⁻¹
  let S : ℝ → ℝ := fun β₀ ↦ spontaneousMagnetization k (Matrix.of fun _ _ ↦ β₀) a
  intro hAn
  have ⟨hβc_pos, hρ_crit, _, _⟩ := criticalBeta_eq_artanh hf hρ
  have hρ_pos : 0 < unweightedSpectralRadius k := zero_lt_one.trans hρ
  have hspec_crit : Real.tanh βc * unweightedSpectralRadius k = 1 := by
    rw [← nonBacktrackingSpectralRadius_const_coupling k hβc_pos.le]; exact hρ_crit
  rcases hAn.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hzero
    let β₀ : ℝ := βc + δ / 2
    have hβ₀_pos : 0 < β₀ := by dsimp only [β₀]; linarith
    have hdist : dist β₀ βc < δ := by
      rw [Real.dist_eq, show β₀ - βc = δ / 2 by ring, abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos
    have hS0 : S β₀ = 0 := hδ hdist
    have hρ_gt : 1 < nonBacktrackingSpectralRadius k (Matrix.of fun _ _ ↦ β₀) := by
      rw [nonBacktrackingSpectralRadius_const_coupling k hβ₀_pos.le, ← hspec_crit]
      exact mul_lt_mul_of_pos_right
        (Real.tanh_strictMono (show βc < β₀ by dsimp only [β₀]; linarith)) hρ_pos
    have hSpos := (main_phaseTransition_supercritical hf (isFerromagneticCoupling_const k hβ₀_pos)
      hdeg hnc hρ_gt a).2
    exact hSpos.ne' hS0
  · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne
    obtain ⟨δ, hδ_pos, hδ⟩ := hne
    let β₀ : ℝ := max (βc / 2) (βc - δ / 2)
    have hβ₀_pos : 0 < β₀ := lt_of_lt_of_le (half_pos hβc_pos) (le_max_left _ _)
    have hβ₀_lt : β₀ < βc := max_lt (half_lt_self hβc_pos) (by linarith)
    have hdist : dist β₀ βc < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hβ₀_lt)]
      have hge : βc - δ / 2 ≤ β₀ := le_max_right _ _
      linarith
    have hSne : S β₀ ≠ 0 := hδ hdist hβ₀_lt.ne
    have hρ_lt : nonBacktrackingSpectralRadius k (Matrix.of fun _ _ ↦ β₀) < 1 := by
      rw [nonBacktrackingSpectralRadius_const_coupling k hβ₀_pos.le, ← hspec_crit]
      exact mul_lt_mul_of_pos_right (Real.tanh_strictMono hβ₀_lt) hρ_pos
    have hS0 : S β₀ = 0 := main_phaseTransition_subcritical
      (fun _ _ ↦ hβ₀_pos.le) hρ_lt a
    exact hSne hS0

end PhaseTransition

/-! ### 3. Figure 1 Intended-Domain Joint Non-Vacuity Witness (`n = 3`) -/

section Figure1Witness

/-- 3-class degree matrix from Figure 1 (`Draft2.tex:109–113`):
$k = \begin{pmatrix} 0 & 2 & 0 \\ 1 & 1 & 1 \\ 0 & 2 & 2 \end{pmatrix}$. -/
@[expose] def fig1K : Matrix (Fin 3) (Fin 3) ℕ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 1 => 2
    | 1, 0 => 1
    | 1, 1 => 1
    | 1, 2 => 1
    | 2, 1 => 2
    | 2, 2 => 2
    | _, _ => 0

/-- 3-class proportion vector from Figure 1 (`Draft2.tex:113`):
$\boldsymbol{\alpha} = (1/4, 1/2, 1/4)$. -/
@[expose] def fig1Alpha : Fin 3 → ℚ := fun i ↦
  match i.1 with
  | 0 => 1 / 4
  | 1 => 1 / 2
  | _ => 1 / 4

@[simp] theorem fig1K_apply (i j : Fin 3) :
    fig1K i j = match i.1, j.1 with
      | 0, 1 => 2
      | 1, 0 => 1
      | 1, 1 => 1
      | 1, 2 => 1
      | 2, 1 => 2
      | 2, 2 => 2
      | _, _ => 0 := rfl

@[simp] theorem fig1Alpha_apply (i : Fin 3) :
    fig1Alpha i = match i.1 with | 0 => 1 / 4 | 1 => 1 / 2 | _ => 1 / 4 := rfl

/-- The Figure 1 parameters `(fig1K, fig1Alpha)` satisfy `IsFeasibleMultiregular`. -/
theorem fig1_feasible : IsFeasibleMultiregular fig1K fig1Alpha := by
  refine ⟨⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [fig1K_apply],
    fun i j ↦ ?_⟩, fun a ↦ by fin_cases a <;> norm_num,
    by simp [Fin.sum_univ_three]; norm_num,
    fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num⟩
  let _ : Quiver (Fin 3) := (fig1K.map (Nat.cast : ℕ → ℝ)).toQuiver
  have e01 : (0 : Fin 3) ⟶ 1 := PLift.up (by norm_num [fig1K_apply])
  have e10 : (1 : Fin 3) ⟶ 0 := PLift.up (by norm_num [fig1K_apply])
  have e11 : (1 : Fin 3) ⟶ 1 := PLift.up (by norm_num [fig1K_apply])
  have e12 : (1 : Fin 3) ⟶ 2 := PLift.up (by norm_num [fig1K_apply])
  have e21 : (2 : Fin 3) ⟶ 1 := PLift.up (by norm_num [fig1K_apply])
  have e22 : (2 : Fin 3) ⟶ 2 := PLift.up (by norm_num [fig1K_apply])
  fin_cases i <;> fin_cases j
  · exact ⟨Quiver.Path.nil.cons e01 |>.cons e10, by simp⟩
  · exact ⟨Quiver.Path.nil.cons e01, by simp⟩
  · exact ⟨Quiver.Path.nil.cons e01 |>.cons e12, by simp⟩
  · exact ⟨Quiver.Path.nil.cons e10, by simp⟩
  · exact ⟨Quiver.Path.nil.cons e11, by simp⟩
  · exact ⟨Quiver.Path.nil.cons e12, by simp⟩
  · exact ⟨Quiver.Path.nil.cons e21 |>.cons e10, by simp⟩
  · exact ⟨Quiver.Path.nil.cons e21, by simp⟩
  · exact ⟨Quiver.Path.nil.cons e22, by simp⟩

/-- The size $N = 20$ from Figure 1 (`Draft2.tex:113`) is admissible for `(fig1K, fig1Alpha)`. -/
theorem fig1_admissible_20 : IsAdmissibleN fig1K fig1Alpha 20 := by
  have hcard0 : classCard fig1Alpha 20 0 = 5 := by norm_num [classCard_def, fig1Alpha_apply]
  have hcard1 : classCard fig1Alpha 20 1 = 10 := by norm_num [classCard_def, fig1Alpha_apply]
  have hcard2 : classCard fig1Alpha 20 2 = 5 := by norm_num [classCard_def, fig1Alpha_apply]
  refine ⟨by norm_num, fun a ↦ by fin_cases a <;> norm_num, fun a ↦ ?_⟩
  fin_cases a
  · change Even (classCard fig1Alpha 20 0 * fig1K 0 0); rw [hcard0, fig1K_apply]; decide
  · change Even (classCard fig1Alpha 20 1 * fig1K 1 1); rw [hcard1, fig1K_apply]; decide
  · change Even (classCard fig1Alpha 20 2 * fig1K 2 2); rw [hcard2, fig1K_apply]; decide

/-- Explicit simple `fig1K`-regular graphs on $N = 20$ vertices exist. -/
theorem fig1_nonempty_kRegularGraphs_20 : (kRegularGraphs fig1K fig1Alpha 20).Nonempty := by
  have hcard0 : classCard fig1Alpha 20 0 = 5 := by norm_num [classCard_def, fig1Alpha_apply]
  have hcard1 : classCard fig1Alpha 20 1 = 10 := by norm_num [classCard_def, fig1Alpha_apply]
  have hcard2 : classCard fig1Alpha 20 2 = 5 := by norm_num [classCard_def, fig1Alpha_apply]
  exact nonempty_kRegularGraphs_of_bounds
    (fun a b ↦ fig1_admissible_20.balance (fun c ↦ (fig1_feasible.alpha_pos c).le)
      fig1_feasible.detailed_balance a b)
    fig1_admissible_20.2.2
    (fun a ↦ by fin_cases a <;> simp [hcard0, hcard1, hcard2])
    (fun a b _ ↦ by fin_cases a <;> fin_cases b <;> simp [hcard0, hcard1, hcard2])

/-- Every vertex class in Figure 1 has total degree at least $2$ ($k_0 = 2, k_1 = 3, k_2 = 4$). -/
theorem fig1_classDeg_ge_two (a : Fin 3) : 2 ≤ classDeg fig1K a := by
  fin_cases a <;> simp [classDeg_def, Fin.sum_univ_three]

/-- The Figure 1 class graph is not simply cyclic (witnessed by the self-loop $k_{11} = 1$). -/
theorem fig1_not_simplyCyclic : ¬ IsSimplyCyclic fig1K := by
  rintro ⟨σ, hdir, _⟩
  generalize ha : σ.symm 1 = a
  have hpos : 0 < fig1K (σ a) (σ a) := by
    rw [← ha, Equiv.apply_symm_apply]; simp
  rcases (hdir a a).mp hpos with hplus | hminus
  · rw [isPlusAdj_def] at hplus; fin_cases a <;> simp at hplus
  · rw [isMinusAdj_def] at hminus; fin_cases a <;> simp at hminus

/-- Quantitative lower bound $\rho(\bar{\boldsymbol{M}}) \ge 3 / 2$ for Figure 1. -/
theorem fig1_unweightedSpectralRadius_ge : (3 / 2 : ℝ) ≤ unweightedSpectralRadius fig1K := by
  have _ : Nonempty (EdgeIdx fig1K) := fig1_feasible.nonempty_edgeIdx
  let w : EdgeIdx fig1K → ℝ := fun e ↦ if e.1.1 = 0 then 1 else 2
  have hw_nn : ∀ e : EdgeIdx fig1K, 0 ≤ w e := fun e ↦ by dsimp only [w]; split_ifs <;> norm_num
  have hw_ne : w ≠ 0 := by
    intro h0; exact absurd (congrFun h0 ⟨(0, 1), by decide⟩) (by simp [w])
  have hlow : ((3 / 2 : ℝ) • w) ≤ unweightedNonBacktrackingMatrix fig1K *ᵥ w := fun e ↦ by
    rcases e with ⟨⟨a, b⟩, hab⟩
    rw [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
    have hsum :
        (∑ e' : EdgeIdx fig1K, unweightedNonBacktrackingMatrix fig1K ⟨(a, b), hab⟩ e' * w e') =
        ∑ c : Fin 3, if hc : fig1K c a ≠ 0 then
          ((fig1K a c - if b = c then 1 else 0 : ℕ) : ℝ) * w ⟨(c, a), hc⟩ else 0 := by
      simp_rw [unweightedNonBacktrackingMatrix_def, ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_bij_ne_zero (fun e' _ _ ↦ e'.1.1) (fun _ _ _ ↦ Finset.mem_univ _)
        (fun e₁ h₁ _ e₂ h₂ _ hfst ↦ Subtype.ext (Prod.ext hfst
          ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)))
        (fun c _ hne ↦ by
          have hc : fig1K c a ≠ 0 := fun h0 ↦ hne (dite_eq_right (not_not.mpr h0))
          exact ⟨⟨(c, a), hc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
            by rw [dite_eq_left hc] at hne; exact hne, rfl⟩)
        (fun e' h' _ ↦ by
          have heq : a = e'.1.2 := (Finset.mem_filter.mp h').2
          have hc : fig1K e'.1.1 a ≠ 0 := heq.symm ▸ e'.2
          have hsub : (⟨(e'.1.1, a), hc⟩ : EdgeIdx fig1K) = e' :=
            Subtype.ext (Prod.ext rfl heq)
          rw [dite_eq_left hc, hsub])
    rw [hsum, Fin.sum_univ_three]
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl hab
      | (dsimp only [w]; norm_num [fig1K_apply])
  have hle := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec
    (unweightedNonBacktrackingMatrix_nonneg fig1K) hw_nn hw_ne hlow
  obtain ⟨r, hr_nn, hρM, _, _, _, _⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (unweightedNonBacktrackingMatrix_nonneg fig1K)
  rw [unweightedSpectralRadius_def, hρM, ENNReal.toReal_ofReal hr_nn]
  rw [hρM] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hr_nn).mp hle

/-- The unweighted non-backtracking spectral radius of Figure 1 satisfies
$\rho(\bar{\boldsymbol{M}}) > 1$. -/
theorem fig1_unweightedSpectralRadius_gt_one : 1 < unweightedSpectralRadius fig1K := by
  linarith [fig1_unweightedSpectralRadius_ge]

private lemma two_thirds_lt_tanh_one : (2 / 3 : ℝ) < Real.tanh 1 := by
  have h1 : (7 / 6 : ℝ) < Real.exp (1 / 6) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 6 : ℝ) ≠ 0)]
  have h6 : (7 / 6 : ℝ) ^ 6 < Real.exp (1 / 6) ^ 6 :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have hexp1 : (5 / 2 : ℝ) < Real.exp 1 := by
    have he : Real.exp (1 / 6) ^ 6 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he] at h6
    exact (show (5 / 2 : ℝ) < (7 / 6 : ℝ) ^ 6 by norm_num).trans h6
  have hexp2 : (6 : ℝ) < Real.exp 2 := by
    have h2 : (5 / 2 : ℝ) ^ 2 < Real.exp 1 ^ 2 :=
      pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
    have he : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [he] at h2
    exact (show (6 : ℝ) < (5 / 2 : ℝ) ^ 2 by norm_num).trans h2
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hden : (0 : ℝ) < (Real.exp 1 + (Real.exp 1)⁻¹) / 2 := by positivity
  have h2eq : Real.exp 1 * Real.exp 1 = Real.exp 2 := by rw [← Real.exp_add, one_add_one_eq_two]
  rw [lt_div_iff₀ hden]
  field_simp [hpos.ne']
  nlinarith [mul_inv_cancel₀ hpos.ne']

/-- Joint intended-domain non-vacuity witness on Figure 1 (`n = 3`, $N = 20$ admissible,
$k_a \ge 2$, non-simply-cyclic, $\rho(\bar{\boldsymbol{M}}) > 1$): verifies Case (ii) positive-field
convergence (`h = ![1, 0, 0]`), subcritical high-temperature convergence
(`β = 1/4`, `h = ![-1, 0, 1]`), supercritical phase transition (`β = 1`), and non-analyticity
at $\beta_c$. -/
theorem fig1_joint_nonvacuity :
    let βSub : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ ↦ (1 / 4 : ℝ)
    let βSup : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let hCase2 : Fin 3 → ℝ := ![1, 0, 0]
    let hMixed : Fin 3 → ℝ := ![-1, 0, 1]
    IsFeasibleMultiregular fig1K fig1Alpha ∧
    IsAdmissibleN fig1K fig1Alpha 20 ∧
    (kRegularGraphs fig1K fig1Alpha 20).Nonempty ∧
    IsPositiveFieldRegime fig1K hCase2 ∧
    nonBacktrackingSpectralRadius fig1K βSub < 1 ∧
    1 < nonBacktrackingSpectralRadius fig1K βSup ∧
    spontaneousMagnetization fig1K βSub 0 = 0 ∧
    (∀ a : Fin 3, 0 < spontaneousMagnetization fig1K βSup a) ∧
    (∀ a : Fin 3, ¬ AnalyticAt ℝ
      (fun β₀ : ℝ ↦ spontaneousMagnetization fig1K (Matrix.of fun _ _ ↦ β₀) a)
      (Real.artanh (unweightedSpectralRadius fig1K)⁻¹)) ∧
    (∀ a : Fin 3, Filter.Tendsto
      (fun N ↦ (eLpNorm
        (fun G : SimpleGraph (VertexSet fig1Alpha N) ↦
          (N : ℝ)⁻¹ * (∑ i : Fin (classCard fig1Alpha N a),
            graphMagnetization Sigma.fst G βSup hCase2 ⟨a, i⟩) -
          (fig1Alpha a : ℝ) *
            rootMagnetization fig1K βSup hCase2 (bpLimit fig1K βSup hCase2 (fun _ ↦ ⊤)) a)
        (ENNReal.ofReal 2) (randomKRegularMeasure fig1K fig1Alpha N)).toReal)
      (admissibleFilter fig1K fig1Alpha) (nhds 0)) ∧
    Filter.Tendsto
      (fun N ↦ eLpNorm
        (fun G : SimpleGraph (VertexSet fig1Alpha N) ↦
          (N : ℝ)⁻¹ * (∑ v : VertexSet fig1Alpha N,
            graphMagnetization Sigma.fst G βSub hMixed v) -
          ∑ a : Fin 3, (fig1Alpha a : ℝ) *
            rootMagnetization fig1K βSub hMixed (bpLimit fig1K βSub hMixed (fun _ ↦ ⊤)) a)
        (ENNReal.ofReal 2) (randomKRegularMeasure fig1K fig1Alpha N))
      (admissibleFilter fig1K fig1Alpha) (nhds 0) := by
  let βSub : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ ↦ (1 / 4 : ℝ)
  let βSup : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  let hCase2 : Fin 3 → ℝ := ![1, 0, 0]
  let hMixed : Fin 3 → ℝ := ![-1, 0, 1]
  have hCase2_reg : IsPositiveFieldRegime fig1K hCase2 := by
    refine Or.inr ⟨fun a ↦ by fin_cases a <;> norm_num [hCase2],
      ⟨0, by norm_num [hCase2]⟩, fig1_classDeg_ge_two⟩
  have hρ_le_three : unweightedSpectralRadius fig1K ≤ 3 := by
    have hsup : Finset.univ.sup' (Finset.univ_nonempty_iff.mpr fig1_feasible.nonempty_fin)
        (classDeg fig1K) ≤ 4 :=
      (Finset.sup'_le_iff _ _).mpr fun a _ ↦ by
        fin_cases a <;> simp [classDeg_def, Fin.sum_univ_three]
    have hbd := (unweightedSpectralRadius_bounds fig1_feasible).2
    have hnat : ((Finset.univ.sup' (Finset.univ_nonempty_iff.mpr fig1_feasible.nonempty_fin)
        (classDeg fig1K) - 1 : ℕ) : ℝ) ≤ 3 := by
      exact_mod_cast (show _ - 1 ≤ 3 by omega)
    exact hbd.trans hnat
  have hρ_sub : nonBacktrackingSpectralRadius fig1K βSub < 1 := by
    rw [nonBacktrackingSpectralRadius_const_coupling fig1K (by norm_num)]
    have htanh_le : Real.tanh (1 / 4 : ℝ) ≤ 1 / 4 := Real.tanh_le_self (by norm_num)
    nlinarith [unweightedSpectralRadius_nonneg fig1K]
  have hρ_sup : 1 < nonBacktrackingSpectralRadius fig1K βSup := by
    rw [nonBacktrackingSpectralRadius_const_coupling fig1K zero_le_one]
    nlinarith [two_thirds_lt_tanh_one, fig1_unweightedSpectralRadius_ge]
  refine ⟨fig1_feasible, fig1_admissible_20, fig1_nonempty_kRegularGraphs_20, hCase2_reg, hρ_sub,
    hρ_sup, main_phaseTransition_subcritical (fun _ _ ↦ by dsimp only [βSub]; norm_num) hρ_sub 0,
    fun a ↦ (main_phaseTransition_supercritical fig1_feasible
      (isFerromagneticCoupling_const fig1K one_pos) fig1_classDeg_ge_two fig1_not_simplyCyclic
      hρ_sup a).2,
    fun a ↦ spontaneousMagnetization_not_analyticAt_criticalBeta fig1_feasible
      fig1_classDeg_ge_two fig1_not_simplyCyclic fig1_unweightedSpectralRadius_gt_one a,
    fun a ↦ main_classAvgMagnetization_convergence_toReal fig1_feasible
      (isFerromagneticCoupling_const fig1K one_pos) hCase2_reg a (by norm_num),
    main_highTemp_avgMagnetization_convergence hMixed fig1_feasible
      (isFerromagneticCoupling_const fig1K (by norm_num)) hρ_sub (by norm_num)⟩

end Figure1Witness

end Papers.arxiv_2403_14307
