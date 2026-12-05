module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyang Li, "Critical site percolation
   and cutsets", arXiv:2410.22152, https://arxiv.org/abs/2410.22152, DOI:
   https://doi.org/10.1214/25-ecp679. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2410_22152.Sharpness

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Boundary-Functional Threshold, Kahn Vertex-Cut Characterization, and Unbounded-Degree Witness

Under standard Lean axioms, this module integrates the Margulis–Russo finite-box differential
inequality to establish quantitative supercritical percolation lower bounds, proves the boundary
functional characterization $p_c^{\mathrm{site}}(G) = \tilde{p}_c(G)$, resolves Kahn's vertex-cut
characterization $p_{\mathrm{cut}, V}'(G) = p_c^{\mathrm{site}}(G)$ for Bernoulli site percolation
on arbitrary locally finite connected infinite graphs without bounded-degree assumptions, and
constructs a concrete unbounded-degree locally finite connected infinite tree with nontrivial
critical threshold $0 < p_{\mathrm{cut}, V}'(G) = p_c^{\mathrm{site}}(G) < 1$ (`arXiv:2410.22152`,
Section 2).

## Main declarations

- `Papers.arxiv_2410_22152.one_sub_div_rpow_le_siteTheta`: differential-inequality integration
  lower bound $1 - ((1 - p) / (1 - p_1))^c \le \theta_G^{\mathrm{site}}(p, w)$ whenever
  $c \le \inf_{S \ni w} \varphi_{p_1}^w(S)$.
- `Papers.arxiv_2410_22152.tildeSiteCritProb`,
  `Papers.arxiv_2410_22152.exists_siteTheta_ge_of_tildeSiteCritProb_lt`,
  `Papers.arxiv_2410_22152.siteMeasure_siteGlobalInfEvent_eq_one_of_tildeSiteCritProb_lt`,
  `Papers.arxiv_2410_22152.siteTheta_eq_zero_of_lt_tildeSiteCritProb`,
  `Papers.arxiv_2410_22152.siteCritProbInf_eq_tildeSiteCritProb`: boundary-functional critical
  parameter $\tilde{p}_c(G)$, quantitative supercritical bound, subcritical vanishing, and
  identification $p_c^{\mathrm{site}}(G) = \tilde{p}_c(G)$.
- `Papers.arxiv_2410_22152.one_sub_div_rpow_le_siteTheta_of_vertexCutCritProb_lt`,
  `Papers.arxiv_2410_22152.vertexCutCritProb_eq_siteCritProbInf`,
  `Papers.arxiv_2410_22152.vertexCutCritProb_eq_siteCritProb`: quantitative supercritical bound
  above $p_{\mathrm{cut}, V}'(G)$ and Kahn's identity
  $p_{\mathrm{cut}, V}'(G) = p_c^{\mathrm{site}}(G)$.
- `Papers.arxiv_2410_22152.binaryTreeGraph`,
  `Papers.arxiv_2410_22152.unboundedDegreeTreeGraph`,
  `Papers.arxiv_2410_22152.exists_unbounded_degree_nontrivial_vertexCutCritProb`: concrete
  unbounded-degree locally finite connected infinite graph witnessing
  $0 < p_{\mathrm{cut}, V}'(G) = p_c^{\mathrm{site}}(G) < 1$.

## Source correspondence

- `percLP.tex`:
  - Section 2, Lemma 2.5 (`\label{l71}`, lines 313–329 and
    415–463): `tildeSiteCritProb`, `exists_siteTheta_ge_of_tildeSiteCritProb_lt`,
    `siteMeasure_siteGlobalInfEvent_eq_one_of_tildeSiteCritProb_lt`,
    `siteTheta_eq_zero_of_lt_tildeSiteCritProb`, and `siteCritProbInf_eq_tildeSiteCritProb`.
  - Section 2, Question 2.2 (`\label{q01}`, lines 271–274) and Theorem 2.3 (`\label{t03}`, lines
    276–280 and 467–483): `one_sub_div_rpow_le_siteTheta_of_vertexCutCritProb_lt`,
    `vertexCutCritProb_eq_siteCritProbInf`, and `vertexCutCritProb_eq_siteCritProb`.

## Formalization Notes

None in the results formalized in this module.
-/

@[expose] public section

namespace Papers.arxiv_2410_22152

open SimpleGraph MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

variable {V : Type*}

/-! ### 1. Integration of the Margulis–Russo Differential Inequality -/

/-- Every vertex $v$ lies in the vertex interior of its closed radius-$1$ ball
`graphBallFinset G v 1`. -/
theorem self_mem_vertexInterior_graphBallFinset_one (G : SimpleGraph V) [G.LocallyFinite]
    (v : V) : v ∈ vertexInterior G (graphBallFinset G v 1 : Set V) := by
  rw [mem_vertexInterior]
  refine ⟨Finset.mem_coe.mpr (self_mem_graphBallFinset G v 1), fun w hadj ↦ ?_⟩
  exact Finset.mem_coe.mpr (mem_graphBallFinset_iff_reachable_and_dist_le.mpr
    ⟨hadj.reachable, G.dist_le (Walk.cons hadj Walk.nil)⟩)

private lemma one_sub_div_rpow_le_siteBoxExitProb {G : SimpleGraph V} [G.LocallyFinite]
    {p₁ p : unitInterval} (hlt : (p₁ : ℝ) < (p : ℝ)) (hp₁ : (p₁ : ℝ) < 1) (hp : (p : ℝ) < 1)
    {c : ℝ} (hc : 0 < c) {Λ : Finset V} {w : V} (hw : w ∈ Λ)
    (hphi : c ≤ sInf ((fun S : Finset V ↦ sitePhi G p₁ S w) '' {S : Finset V | w ∈ S})) :
    1 - ((1 - (p : ℝ)) / (1 - (p₁ : ℝ))) ^ c ≤ siteBoxExitProb G Λ w (p : ℝ) := by
  have hp₁0 : 0 < (p₁ : ℝ) := lt_of_le_of_ne p₁.2.1 fun h0 ↦ hc.not_ge <| by
    have hp₁_zero : p₁ = 0 := Subtype.ext h0.symm
    subst hp₁_zero
    exact hphi.trans ((sInf_image_sitePhi_le G 0 (self_mem_graphBallFinset G w 1)).trans
      (sitePhi_zero_of_mem_vertexInterior (self_mem_vertexInterior_graphBallFinset_one G w)).le)
  have h1p₁ : 0 < 1 - (p₁ : ℝ) := sub_pos.mpr hp₁
  have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp
  let f : ℝ → ℝ := siteBoxExitProb G Λ w
  let g : ℝ → ℝ := fun s ↦ (1 - f s) * (1 - s) ^ (-c)
  have hsub_Icc : Set.Icc (p₁ : ℝ) (p : ℝ) ⊆ Set.Icc 0 1 :=
    fun _ hs ↦ ⟨hp₁0.le.trans hs.1, hs.2.trans p.2.2⟩
  have hf_cont : ContinuousOn f (Set.Icc (p₁ : ℝ) (p : ℝ)) :=
    (continuousOn_siteBoxExitProb G Λ w).mono hsub_Icc
  have hrpow_cont : ContinuousOn (fun s : ℝ ↦ (1 - s) ^ (-c)) (Set.Icc (p₁ : ℝ) (p : ℝ)) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
      Or.inl (sub_pos.mpr (lt_of_le_of_lt hs.2 hp)).ne'
  have hg_cont : ContinuousOn g (Set.Icc (p₁ : ℝ) (p : ℝ)) :=
    (continuousOn_const.sub hf_cont).mul hrpow_cont
  have hg_deriv : ∀ s ∈ Set.Ioo (p₁ : ℝ) (p : ℝ),
      ∃ g' : ℝ, HasDerivAt g g' s ∧ g' ≤ 0 := by
    intro s hs
    have hs0 : 0 < s := hp₁0.trans hs.1
    have hs1 : s < 1 := lt_of_lt_of_le hs.2 hp.le
    have h1s : 0 < 1 - s := sub_pos.mpr hs1
    let qs : unitInterval := ⟨s, hs0.le, hs1.le⟩
    have hf_hd : HasDerivAt f (deriv f s) s :=
      (differentiableAt_siteBoxExitProb G Λ w (p := qs) hs0 hs1).hasDerivAt
    have hrpow_hd : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (-c))
        ((-c * (1 - s) ^ (-c - 1)) * (0 - 1)) s :=
      (Real.hasDerivAt_rpow_const (Or.inl h1s.ne')).comp s
        ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s))
    refine ⟨_, ((hasDerivAt_const s (1 : ℝ)).sub hf_hd).mul hrpow_hd, ?_⟩
    have hphi_qs : c ≤ sInf ((fun S : Finset V ↦ sitePhi G qs S w) '' {S : Finset V | w ∈ S}) :=
      hphi.trans <| le_csInf (nonempty_image_sitePhi G qs w) <| by
        rintro _ ⟨S, hwS, rfl⟩
        exact (sInf_image_sitePhi_le G p₁ hwS).trans
          (sitePhi_mono G (Subtype.mk_le_mk.mpr hs.1.le) S w)
    have hfs_eq : f s = (G.siteMeasure qs).real (siteBoxExitEvent G Λ w) :=
      siteBoxExitProb_coe G Λ w qs
    have h1fs_nonneg : 0 ≤ 1 - f s := hfs_eq ▸ sub_nonneg.mpr measureReal_le_one
    have hderiv_ge := deriv_siteBoxExitProb_ge (G := G) (p := qs) hs0 hs1 hw
    change 1 / (1 - s) *
        sInf ((fun S : Finset V ↦ sitePhi G qs S w) '' {S : Finset V | w ∈ S}) *
        (1 - (G.siteMeasure qs).real (siteBoxExitEvent G Λ w)) ≤
      deriv f s at hderiv_ge
    rw [← hfs_eq] at hderiv_ge
    have hc_le_deriv : 1 / (1 - s) * c * (1 - f s) ≤ deriv f s :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hphi_qs (one_div_nonneg.mpr h1s.le))
        h1fs_nonneg).trans hderiv_ge
    have hrpow_sub : (1 - s) ^ (-c - 1) = (1 - s) ^ (-c) / (1 - s) := by
      rw [Real.rpow_sub h1s, Real.rpow_one]
    have hrew : (0 - deriv f s) * (1 - s) ^ (-c) +
        (1 - f s) * ((-c * (1 - s) ^ (-c - 1)) * (0 - 1)) =
      (1 - s) ^ (-c) * (1 / (1 - s) * c * (1 - f s) - deriv f s) := by
      rw [hrpow_sub]; ring
    dsimp only [Pi.sub_apply]
    rw [hrew]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg h1s.le (-c))
      (sub_nonpos.mpr hc_le_deriv)
  have hg_anti : AntitoneOn g (Set.Icc (p₁ : ℝ) (p : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc (p₁ : ℝ) (p : ℝ)) hg_cont
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        exact (hg_deriv s hs).choose_spec.1.differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        obtain ⟨g', hg', hle0⟩ := hg_deriv s hs; rwa [hg'.deriv])
  have hgp_le : g (p : ℝ) ≤ g (p₁ : ℝ) := hg_anti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt.le
  have hfp₁_nonneg : 0 ≤ f (p₁ : ℝ) := by
    change 0 ≤ siteBoxExitProb G Λ w (p₁ : ℝ); rw [siteBoxExitProb_coe]; exact measureReal_nonneg
  have hg_p₁_le : g (p₁ : ℝ) ≤ (1 - (p₁ : ℝ)) ^ (-c) :=
    mul_le_of_le_one_left (Real.rpow_nonneg h1p₁.le (-c)) (by linarith)
  have hprod_le := mul_le_mul_of_nonneg_right (hgp_le.trans hg_p₁_le) (Real.rpow_nonneg h1p.le c)
  have hlhs : g (p : ℝ) * (1 - (p : ℝ)) ^ c = 1 - f (p : ℝ) := by
    dsimp only [g]; rw [mul_assoc, ← Real.rpow_add h1p, neg_add_cancel, Real.rpow_zero, mul_one]
  have hrhs : (1 - (p₁ : ℝ)) ^ (-c) * (1 - (p : ℝ)) ^ c =
      ((1 - (p : ℝ)) / (1 - (p₁ : ℝ))) ^ c := by
    rw [Real.rpow_neg h1p₁.le, inv_mul_eq_div, ← Real.div_rpow h1p.le h1p₁.le]
  rw [hlhs, hrhs] at hprod_le; linarith

/-- **Integrated Margulis–Russo lower bound**: on any locally finite graph $G$, if
$p_1 \le p < 1$, $c > 0$, and $c \le \inf_{S \ni w} \varphi_{p_1}^w(S)$, then
$1 - \bigl(\frac{1 - p}{1 - p_1}\bigr)^c \le \theta_G^{\mathrm{site}}(p, w)$. -/
theorem one_sub_div_rpow_le_siteTheta {G : SimpleGraph V} [G.LocallyFinite]
    {p₁ p : unitInterval} (hle : p₁ ≤ p) (hp₁ : (p₁ : ℝ) < 1) (hp : (p : ℝ) < 1) {c : ℝ}
    (hc : 0 < c) {w : V}
    (hphi : c ≤ sInf ((fun S : Finset V ↦ sitePhi G p₁ S w) '' {S : Finset V | w ∈ S})) :
    1 - ((1 - (p : ℝ)) / (1 - (p₁ : ℝ))) ^ c ≤ G.siteTheta p w := by
  have h1p₁ : 0 < 1 - (p₁ : ℝ) := sub_pos.mpr hp₁
  rcases eq_or_lt_of_le (Subtype.mk_le_mk.mp hle) with heq | hlt
  · rw [← heq, div_self h1p₁.ne', Real.one_rpow, sub_self, G.siteTheta_def]
    exact measureReal_nonneg
  · refine ge_of_tendsto (tendsto_siteMeasure_real_siteBoxExitEvent_graphBallFinset G p w)
      (Eventually.of_forall fun n ↦ ?_)
    rw [← siteBoxExitProb_coe]
    exact one_sub_div_rpow_le_siteBoxExitProb hlt hp₁ hp hc (self_mem_graphBallFinset G w n) hphi

/-! ### 2. Boundary-Functional Critical Parameter $\tilde{p}_c(G)$ and Phase Characterization -/

/-- Boundary-functional critical parameter
$\tilde{p}_c(G) := \sup\bigl\{p \in [0, 1] \;\big|\; \exists \varepsilon_0 > 0,\; \forall v \in V,\;
\exists S \subseteq V \text{ finite},\; v \in S^\circ \land \varphi_p^v(S) \le
1 - \varepsilon_0\bigr\}$. -/
noncomputable def tildeSiteCritProb (G : SimpleGraph V) [G.LocallyFinite] : ℝ :=
  sSup ((Subtype.val : unitInterval → ℝ) ''
    {p : unitInterval | ∃ ε₀ > (0 : ℝ), ∀ v : V,
      ∃ S : Finset V, v ∈ vertexInterior G (S : Set V) ∧ sitePhi G p S v ≤ 1 - ε₀})

/-- Definitional expansion of `tildeSiteCritProb`. -/
theorem tildeSiteCritProb_def (G : SimpleGraph V) [G.LocallyFinite] :
    tildeSiteCritProb G =
      sSup ((Subtype.val : unitInterval → ℝ) ''
        {p : unitInterval | ∃ ε₀ > (0 : ℝ), ∀ v : V,
          ∃ S : Finset V, v ∈ vertexInterior G (S : Set V) ∧ sitePhi G p S v ≤ 1 - ε₀}) := rfl

/-- The subcritical parameter set defining `tildeSiteCritProb G` is nonempty (containing $0$). -/
theorem nonempty_tildeSiteCritProb_set (G : SimpleGraph V) [G.LocallyFinite] :
    {p : unitInterval | ∃ ε₀ > (0 : ℝ), ∀ v : V,
      ∃ S : Finset V, v ∈ vertexInterior G (S : Set V) ∧ sitePhi G p S v ≤ 1 - ε₀}.Nonempty := by
  refine ⟨0, 1 / 2, by norm_num, fun v ↦ ⟨graphBallFinset G v 1,
    self_mem_vertexInterior_graphBallFinset_one G v, ?_⟩⟩
  rw [sitePhi_zero_of_mem_vertexInterior (self_mem_vertexInterior_graphBallFinset_one G v)]
  norm_num

/-- The real image of the parameter set in `tildeSiteCritProb G` is bounded above by $1$. -/
theorem bddAbove_image_tildeSiteCritProb_set (G : SimpleGraph V) [G.LocallyFinite] :
    BddAbove ((Subtype.val : unitInterval → ℝ) ''
      {p : unitInterval | ∃ ε₀ > (0 : ℝ), ∀ v : V,
        ∃ S : Finset V, v ∈ vertexInterior G (S : Set V) ∧ sitePhi G p S v ≤ 1 - ε₀}) :=
  bddAbove_Icc.mono (Subtype.coe_image_subset _ _)

/-- For every locally finite graph $G$, `tildeSiteCritProb G ∈ [0, 1]`. -/
theorem tildeSiteCritProb_mem_Icc (G : SimpleGraph V) [G.LocallyFinite] :
    tildeSiteCritProb G ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tildeSiteCritProb_def]; obtain ⟨p₀, hp₀⟩ := nonempty_tildeSiteCritProb_set G
  exact ⟨p₀.2.1.trans (le_csSup (bddAbove_image_tildeSiteCritProb_set G) ⟨p₀, hp₀, rfl⟩),
    csSup_le ⟨(p₀ : ℝ), p₀, hp₀, rfl⟩ (by rintro _ ⟨q, _, rfl⟩; exact q.2.2)⟩

/-- **Quantitative supercritical bound above `tildeSiteCritProb`**: on any locally finite infinite
connected graph $G$, for every $p > \tilde{p}_c(G)$ and $\varepsilon > 0$ there exists a vertex
$w \in V$ such that
$1 - \bigl(\frac{1 - p}{1 - \tilde{p}_c(G)}\bigr)^{1 - \varepsilon} \le
\theta_G^{\mathrm{site}}(p, w)$. -/
theorem exists_siteTheta_ge_of_tildeSiteCritProb_lt {G : SimpleGraph V} [G.LocallyFinite]
    [Infinite V] (hG : G.Connected) {p : unitInterval} (hp : tildeSiteCritProb G < (p : ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : V, 1 - ((1 - (p : ℝ)) / (1 - tildeSiteCritProb G)) ^ (1 - ε) ≤ G.siteTheta p w := by
  set t₀ : ℝ := tildeSiteCritProb G
  have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) 1 := tildeSiteCritProb_mem_Icc G
  have h1t₀ : 0 < 1 - t₀ := sub_pos.mpr (lt_of_lt_of_le hp p.2.2)
  rcases eq_or_lt_of_le p.2.2 with hp1 | hp_lt1
  · obtain ⟨w⟩ := hG.nonempty
    have hp_eq : p = 1 := Subtype.ext hp1
    subst hp_eq
    refine ⟨w, ?_⟩; rw [siteTheta_one hG w]
    linarith [Real.rpow_nonneg (by simp : (0 : ℝ) ≤ (1 - ((1 : unitInterval) : ℝ)) / (1 - t₀))
      (1 - ε)]
  · have h1p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt1
    have hr₀_pos : 0 < (1 - (p : ℝ)) / (1 - t₀) := div_pos h1p h1t₀
    have hr₀_lt1 : (1 - (p : ℝ)) / (1 - t₀) < 1 := (div_lt_one h1t₀).mpr (by linarith)
    rcases le_or_gt 1 ε with hε1 | hε_lt1
    · obtain ⟨w⟩ := hG.nonempty
      refine ⟨w, ?_⟩
      have h1_le : (1 : ℝ) ≤ ((1 - (p : ℝ)) / (1 - t₀)) ^ (1 - ε) :=
        (Real.rpow_zero ((1 - (p : ℝ)) / (1 - t₀))).symm.le.trans
          (Real.rpow_le_rpow_of_exponent_ge hr₀_pos hr₀_lt1.le (sub_nonpos.mpr hε1))
      have hθ_nn : 0 ≤ G.siteTheta p w := by rw [G.siteTheta_def]; exact measureReal_nonneg
      linarith
    · let ε₁ : ℝ := ε / 2
      have hε₁_pos : 0 < ε₁ := by positivity
      have hc_pos : 0 < 1 - ε₁ := by dsimp only [ε₁]; linarith
      let F : ℝ → ℝ := fun t ↦ ((1 - (p : ℝ)) / (1 - t)) ^ (1 - ε₁)
      have hF_lt : F t₀ < ((1 - (p : ℝ)) / (1 - t₀)) ^ (1 - ε) :=
        Real.rpow_lt_rpow_of_exponent_gt hr₀_pos hr₀_lt1 (by dsimp only [ε₁]; linarith)
      have hF_cont : ContinuousAt F t₀ :=
        (continuousAt_const.div (continuousAt_const.sub continuousAt_id) h1t₀.ne').rpow_const
          (Or.inl hr₀_pos.ne')
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp
        (hF_cont.eventually (gt_mem_nhds hF_lt))
      let s₁ : ℝ := t₀ + min (δ / 2) (((p : ℝ) - t₀) / 2)
      have hstep_pos : 0 < min (δ / 2) (((p : ℝ) - t₀) / 2) :=
        lt_min (half_pos hδ_pos) (half_pos (sub_pos.mpr hp))
      have ht₀_lt_s₁ : t₀ < s₁ := lt_add_of_pos_right t₀ hstep_pos
      have hs₁_lt_p : s₁ < (p : ℝ) := by
        have := min_le_right (δ / 2) (((p : ℝ) - t₀) / 2); dsimp only [s₁]; linarith
      have hs₁_dist : dist s₁ t₀ < δ := by
        have := min_le_left (δ / 2) (((p : ℝ) - t₀) / 2)
        rw [Real.dist_eq, show s₁ - t₀ = min (δ / 2) (((p : ℝ) - t₀) / 2) by dsimp [s₁]; ring,
          abs_of_pos hstep_pos]
        linarith
      have hFs₁_le : F s₁ ≤ ((1 - (p : ℝ)) / (1 - t₀)) ^ (1 - ε) := (hδ hs₁_dist).le
      let p₁ : unitInterval := ⟨s₁, ht₀_mem.1.trans ht₀_lt_s₁.le, hs₁_lt_p.le.trans p.2.2⟩
      have hp₁_not : p₁ ∉ {q : unitInterval | ∃ ε₀ > (0 : ℝ), ∀ v : V,
          ∃ S : Finset V, v ∈ vertexInterior G (S : Set V) ∧ sitePhi G q S v ≤ 1 - ε₀} :=
        fun hmem ↦ ht₀_lt_s₁.not_ge
          (le_csSup (bddAbove_image_tildeSiteCritProb_set G) ⟨p₁, hmem, rfl⟩)
      simp only [Set.mem_ofPred_eq] at hp₁_not; push Not at hp₁_not
      obtain ⟨w, hw_all⟩ := hp₁_not ε₁ hε₁_pos
      have hphi_w : 1 - ε₁ ≤
          sInf ((fun S : Finset V ↦ sitePhi G p₁ S w) '' {S : Finset V | w ∈ S}) := by
        refine le_csInf (nonempty_image_sitePhi G p₁ w) ?_
        rintro _ ⟨S, _, rfl⟩; dsimp only
        by_cases hwInt : w ∈ vertexInterior G (S : Set V)
        · exact (hw_all S hwInt).le
        · rw [sitePhi_of_notMem_vertexInterior p₁ hwInt]; linarith
      have hθ_ge := one_sub_div_rpow_le_siteTheta (Subtype.mk_le_mk.mpr hs₁_lt_p.le)
        (hs₁_lt_p.trans hp_lt1) hp_lt1 hc_pos hphi_w
      exact ⟨w, (sub_le_sub_left hFs₁_le 1).trans hθ_ge⟩

/-- **Supercritical almost-sure infinite cluster above `tildeSiteCritProb`**: on a locally finite
infinite connected graph $G$, if $p > \tilde{p}_c(G)$, then an infinite open site cluster exists
almost surely. -/
theorem siteMeasure_siteGlobalInfEvent_eq_one_of_tildeSiteCritProb_lt {G : SimpleGraph V}
    [G.LocallyFinite] [Infinite V] (hG : G.Connected) {p : unitInterval}
    (hp : tildeSiteCritProb G < (p : ℝ)) : G.siteMeasure p G.siteGlobalInfEvent = 1 := by
  obtain ⟨w, hw⟩ :=
    exists_siteTheta_ge_of_tildeSiteCritProb_lt hG hp (by norm_num : (0 : ℝ) < 1 / 2)
  have h1t₀ : 0 < 1 - tildeSiteCritProb G := sub_pos.mpr (lt_of_lt_of_le hp p.2.2)
  have hr_nn : 0 ≤ (1 - (p : ℝ)) / (1 - tildeSiteCritProb G) :=
    div_nonneg (sub_nonneg.mpr p.2.2) h1t₀.le
  have hrpow_lt1 : ((1 - (p : ℝ)) / (1 - tildeSiteCritProb G)) ^ (1 - (1 / 2 : ℝ)) < 1 :=
    Real.rpow_lt_one hr_nn ((div_lt_one h1t₀).mpr (by linarith)) (by norm_num)
  exact (siteMeasure_siteGlobalInfEvent_eq_one_iff_siteTheta_pos hG p w).mpr (by linarith)

/-- Real-valued probability form of
`siteMeasure_siteGlobalInfEvent_eq_one_of_tildeSiteCritProb_lt`. -/
theorem siteMeasure_real_siteGlobalInfEvent_eq_one_of_tildeSiteCritProb_lt {G : SimpleGraph V}
    [G.LocallyFinite] [Infinite V] (hG : G.Connected) {p : unitInterval}
    (hp : tildeSiteCritProb G < (p : ℝ)) : (G.siteMeasure p).real G.siteGlobalInfEvent = 1 := by
  rw [measureReal_def, siteMeasure_siteGlobalInfEvent_eq_one_of_tildeSiteCritProb_lt hG hp,
    ENNReal.toReal_one]

/-- On every locally finite infinite connected graph $G$,
$p_c^{\mathrm{site}}(G) \le \tilde{p}_c(G)$. -/
theorem siteCritProbInf_le_tildeSiteCritProb {G : SimpleGraph V} [G.LocallyFinite] [Infinite V]
    (hG : G.Connected) : siteCritProbInf G ≤ tildeSiteCritProb G := by
  by_contra! hlt
  have ht_mem := tildeSiteCritProb_mem_Icc G; have hc_mem := siteCritProbInf_mem_Icc G
  let m : ℝ := (tildeSiteCritProb G + siteCritProbInf G) / 2
  let q : unitInterval := ⟨m, ⟨by dsimp [m]; linarith [ht_mem.1, hc_mem.1],
    by dsimp [m]; linarith [ht_mem.2, hc_mem.2]⟩⟩
  have h1 := siteMeasure_siteGlobalInfEvent_eq_one_of_tildeSiteCritProb_lt hG
    (p := q) (by change _ < m; dsimp [m]; linarith)
  have h0 := siteMeasure_siteGlobalInfEvent_eq_zero_of_lt_siteCritProbInf hG
    (p := q) (by change m < _; dsimp [m]; linarith)
  exact zero_ne_one (h0.symm.trans h1)

/-- Uniform boundary-functional contraction implies vanishing infinite-cluster probability:
if $\exists \varepsilon_0 > 0$ such that every vertex $v$ admits a finite set $S$ with
$v \in S^\circ$ and $\varphi_p^v(S) \le 1 - \varepsilon_0$, then $\theta_G^{\mathrm{site}}(p, v) =
0$ for all $v \in V$. -/
theorem siteTheta_eq_zero_of_exists_sitePhi_le_one_sub {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.Connected) {p : unitInterval}
    (h : ∃ ε₀ > (0 : ℝ), ∀ u : V,
      ∃ S : Finset V, u ∈ vertexInterior G (S : Set V) ∧ sitePhi G p S u ≤ 1 - ε₀)
    (v : V) : G.siteTheta p v = 0 := by
  obtain ⟨ε₀, hε₀, hS⟩ := h; obtain ⟨Sv, _, hphi_v⟩ := hS v
  have h1ε_nn : 0 ≤ 1 - ε₀ := (sitePhi_nonneg G p Sv v).trans hphi_v
  have hpow : ∀ n : ℕ, ∀ u : V, G.siteTheta p u ≤ (1 - ε₀) ^ n := fun n ↦ by
    induction n with
    | zero => intro u; rw [pow_zero, G.siteTheta_def]; exact measureReal_le_one
    | succ n ih =>
      intro u; obtain ⟨Su, huInt, hphi_u⟩ := hS u
      refine (siteTheta_le_sum_siteSubgraphReachSetEvent_mul_siteTheta hG p huInt).trans ?_
      refine (Finset.sum_le_sum fun y _ ↦
        mul_le_mul_of_nonneg_left (ih y) measureReal_nonneg).trans ?_
      rw [← Finset.sum_mul, ← sitePhi_of_mem_vertexInterior p huInt, pow_succ']
      exact mul_le_mul_of_nonneg_right hphi_u (pow_nonneg h1ε_nn n)
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one h1ε_nn (by linarith : 1 - ε₀ < 1)
  exact le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ hpow n v)
    (by rw [G.siteTheta_def]; exact measureReal_nonneg)

/-- On every locally finite infinite connected graph $G$,
$\tilde{p}_c(G) \le p_c^{\mathrm{site}}(G)$. -/
theorem tildeSiteCritProb_le_siteCritProbInf {G : SimpleGraph V} [G.LocallyFinite] [Infinite V]
    (hG : G.Connected) : tildeSiteCritProb G ≤ siteCritProbInf G := by
  rw [tildeSiteCritProb_def]
  refine csSup_le ((nonempty_tildeSiteCritProb_set G).image _) ?_
  rintro _ ⟨p, hp, rfl⟩
  exact le_siteCritProbInf_of_forall_siteTheta_eq_zero hG
    (siteTheta_eq_zero_of_exists_sitePhi_le_one_sub hG hp)

/-- **Boundary-functional characterization of `siteCritProbInf`**: on every locally finite infinite
connected graph $G$, $p_c^{\mathrm{site}}(G) = \tilde{p}_c(G)$. -/
theorem siteCritProbInf_eq_tildeSiteCritProb {G : SimpleGraph V} [G.LocallyFinite] [Infinite V]
    (hG : G.Connected) : siteCritProbInf G = tildeSiteCritProb G :=
  le_antisymm (siteCritProbInf_le_tildeSiteCritProb hG) (tildeSiteCritProb_le_siteCritProbInf hG)

/-- Vertex-based form of `siteCritProbInf_eq_tildeSiteCritProb`:
`G.siteCritProb v = tildeSiteCritProb G`. -/
theorem siteCritProb_eq_tildeSiteCritProb {G : SimpleGraph V} [G.LocallyFinite] [Infinite V]
    (hG : G.Connected) (v : V) : G.siteCritProb v = tildeSiteCritProb G :=
  (siteCritProbInf_eq_siteCritProb hG v).symm.trans (siteCritProbInf_eq_tildeSiteCritProb hG)

/-- **Subcritical local vanishing below `tildeSiteCritProb`**: on a locally finite infinite
connected graph $G$, if $p < \tilde{p}_c(G)$, then $\theta_G^{\mathrm{site}}(p, v) = 0$ for every
$v \in V$. -/
theorem siteTheta_eq_zero_of_lt_tildeSiteCritProb {G : SimpleGraph V} [G.LocallyFinite]
    [Infinite V] (hG : G.Connected) {p : unitInterval} (hp : (p : ℝ) < tildeSiteCritProb G)
    (v : V) : G.siteTheta p v = 0 := by
  rw [← siteCritProbInf_eq_tildeSiteCritProb hG] at hp
  exact siteTheta_eq_zero_of_lt_siteCritProbInf hG hp v

/-- **Subcritical global vanishing below `tildeSiteCritProb`**: on a locally finite infinite
connected graph $G$, if $p < \tilde{p}_c(G)$, then almost surely no infinite open site cluster
exists. -/
theorem siteMeasure_siteGlobalInfEvent_eq_zero_of_lt_tildeSiteCritProb {G : SimpleGraph V}
    [G.LocallyFinite] [Infinite V] (hG : G.Connected) {p : unitInterval}
    (hp : (p : ℝ) < tildeSiteCritProb G) : G.siteMeasure p G.siteGlobalInfEvent = 0 := by
  rw [← siteCritProbInf_eq_tildeSiteCritProb hG] at hp
  exact siteMeasure_siteGlobalInfEvent_eq_zero_of_lt_siteCritProbInf hG hp

/-! ### 3. Kahn's Vertex-Cut Characterization $p_{\mathrm{cut}, V}'(G) = p_c^{\mathrm{site}}(G)$ -/

/-- Above `vertexCutCritProb G x`, the infimum of `vertexCutSum G p x` over all vertex cutsets
separating $x$ from $\infty$ is strictly positive. -/
theorem sInf_vertexCutSum_pos_of_vertexCutCritProb_lt {G : SimpleGraph V} (x : V)
    {p : unitInterval} (hp : vertexCutCritProb G x < (p : ℝ)) :
    0 < sInf (vertexCutSum G p x '' {K : Set V | IsVertexCutsetSeparatingInfinity G x K}) := by
  refine lt_of_le_of_ne (sInf_vertexCutSum_nonneg G p x) fun h0 ↦ hp.not_ge ?_
  rw [vertexCutCritProb_def]
  exact le_csSup (bddAbove_image_vertexCutSum_eq_zero G x) ⟨p, h0.symm, rfl⟩

/-- The infimum of `vertexCutSum G p x` over vertex cutsets separating $x$ from $\infty$ is bounded
above by $\inf_{S \ni x} \varphi_p^x(S)$. -/
theorem sInf_vertexCutSum_le_sInf_sitePhi (G : SimpleGraph V) [G.LocallyFinite] (p : unitInterval)
    (x : V) :
    sInf (vertexCutSum G p x '' {K : Set V | IsVertexCutsetSeparatingInfinity G x K}) ≤
      sInf ((fun S : Finset V ↦ sitePhi G p S x) '' {S : Finset V | x ∈ S}) := by
  refine le_csInf (nonempty_image_sitePhi G p x) ?_
  rintro _ ⟨S, hxS, rfl⟩
  exact (csInf_le (bddBelow_image_vertexCutSum G p x)
    ⟨(finiteInternalBoundary G S : Set V),
      isVertexCutsetSeparatingInfinity_finiteInternalBoundary hxS, rfl⟩).trans
    (vertexCutSum_finiteInternalBoundary_le_sitePhi p hxS)

/-- **Quantitative supercritical bound above `vertexCutCritProb`**: on any locally finite infinite
connected graph $G$, whenever $p_{\mathrm{cut}, V}'(G, x) < p_2 < p_1$,
$1 - \bigl(\frac{1 - p_1}{1 - p_2}\bigr)^c \le \theta_G^{\mathrm{site}}(p_1, x)$ where
$c := \inf_K \sum_{v \in K} \mathbb{P}_{p_2}(A(x, v, K)) > 0$. -/
theorem one_sub_div_rpow_le_siteTheta_of_vertexCutCritProb_lt {G : SimpleGraph V}
    [G.LocallyFinite] [Infinite V] (hG : G.Connected) (x : V) {p₂ p₁ : unitInterval}
    (hp₂ : vertexCutCritProb G x < (p₂ : ℝ)) (hp₂p₁ : (p₂ : ℝ) < (p₁ : ℝ)) :
    1 - ((1 - (p₁ : ℝ)) / (1 - (p₂ : ℝ))) ^
        sInf (vertexCutSum G p₂ x '' {K : Set V | IsVertexCutsetSeparatingInfinity G x K}) ≤
      G.siteTheta p₁ x := by
  set c : ℝ := sInf (vertexCutSum G p₂ x '' {K : Set V | IsVertexCutsetSeparatingInfinity G x K})
  have hc_pos : 0 < c := sInf_vertexCutSum_pos_of_vertexCutCritProb_lt x hp₂
  have hp₂_lt1 : (p₂ : ℝ) < 1 := lt_of_lt_of_le hp₂p₁ p₁.2.2
  rcases eq_or_lt_of_le p₁.2.2 with hp₁_eq1 | hp₁_lt1
  · have hp₁_one : p₁ = 1 := Subtype.ext hp₁_eq1; subst hp₁_one
    rw [siteTheta_one hG x]
    linarith [Real.rpow_nonneg (by simp : (0 : ℝ) ≤ (1 - ((1 : unitInterval) : ℝ)) / (1 - (p₂ : ℝ)))
      c]
  · exact one_sub_div_rpow_le_siteTheta (Subtype.mk_le_mk.mpr hp₂p₁.le) hp₂_lt1 hp₁_lt1 hc_pos
      (sInf_vertexCutSum_le_sInf_sitePhi G p₂ x)

/-- Supercritical percolation above `vertexCutCritProb`: on a locally finite infinite connected
graph $G$, if $p_{\mathrm{cut}, V}'(G, x) < p_1$, then $\theta_G^{\mathrm{site}}(p_1, x) > 0$. -/
theorem siteTheta_pos_of_vertexCutCritProb_lt {G : SimpleGraph V} [G.LocallyFinite] [Infinite V]
    (hG : G.Connected) (x : V) {p₁ : unitInterval} (hp₁ : vertexCutCritProb G x < (p₁ : ℝ)) :
    0 < G.siteTheta p₁ x := by
  have hvc_mem := vertexCutCritProb_mem_Icc G x
  let m : ℝ := (vertexCutCritProb G x + (p₁ : ℝ)) / 2
  let p₂ : unitInterval := ⟨m, ⟨by dsimp [m]; linarith [hvc_mem.1, p₁.2.1],
    by dsimp [m]; linarith [hvc_mem.2, p₁.2.2]⟩⟩
  have hp₂ : vertexCutCritProb G x < (p₂ : ℝ) := by change _ < m; dsimp [m]; linarith
  have hp₂p₁ : (p₂ : ℝ) < (p₁ : ℝ) := by change m < _; dsimp [m]; linarith
  have hc_pos := sInf_vertexCutSum_pos_of_vertexCutCritProb_lt x hp₂
  have h1p₂ : 0 < 1 - (p₂ : ℝ) := sub_pos.mpr (lt_of_lt_of_le hp₂p₁ p₁.2.2)
  have hr_nn : 0 ≤ (1 - (p₁ : ℝ)) / (1 - (p₂ : ℝ)) := div_nonneg (sub_nonneg.mpr p₁.2.2) h1p₂.le
  have hrpow_lt1 := Real.rpow_lt_one hr_nn ((div_lt_one h1p₂).mpr (by linarith)) hc_pos
  linarith [one_sub_div_rpow_le_siteTheta_of_vertexCutCritProb_lt hG x hp₂ hp₂p₁]

/-- On every locally finite infinite connected graph $G$,
$p_c^{\mathrm{site}}(G) \le p_{\mathrm{cut}, V}'(G, x)$. -/
theorem siteCritProbInf_le_vertexCutCritProb {G : SimpleGraph V} [G.LocallyFinite] [Infinite V]
    (hG : G.Connected) (x : V) : siteCritProbInf G ≤ vertexCutCritProb G x := by
  by_contra! hlt
  have hvc_mem := vertexCutCritProb_mem_Icc G x
  have hc_mem := siteCritProbInf_mem_Icc G
  let m : ℝ := (vertexCutCritProb G x + siteCritProbInf G) / 2
  let q : unitInterval := ⟨m, ⟨by dsimp [m]; linarith [hvc_mem.1, hc_mem.1],
    by dsimp [m]; linarith [hvc_mem.2, hc_mem.2]⟩⟩
  have hq_gt : vertexCutCritProb G x < (q : ℝ) := by change _ < m; dsimp [m]; linarith
  have hq_lt : (q : ℝ) < siteCritProbInf G := by change m < _; dsimp [m]; linarith
  exact hq_lt.not_ge
    (siteCritProbInf_le_of_siteTheta_pos hG (siteTheta_pos_of_vertexCutCritProb_lt hG x hq_gt))

/-- **Kahn's vertex-cut characterization of critical site percolation**: for Bernoulli site
percolation on every locally finite connected infinite graph $G$ and every vertex $x \in V$,
$p_{\mathrm{cut}, V}'(G, x) = p_c^{\mathrm{site}}(G)$. -/
theorem vertexCutCritProb_eq_siteCritProbInf {G : SimpleGraph V} [G.LocallyFinite] [Infinite V]
    (hG : G.Connected) (x : V) :
    vertexCutCritProb G x = siteCritProbInf G :=
  le_antisymm (vertexCutCritProb_le_siteCritProbInf hG x)
    (siteCritProbInf_le_vertexCutCritProb hG x)

/-- Vertex-based form of `vertexCutCritProb_eq_siteCritProbInf`: for any vertices $x, v \in V$,
`vertexCutCritProb G x = G.siteCritProb v`. -/
theorem vertexCutCritProb_eq_siteCritProb {G : SimpleGraph V} [G.LocallyFinite] [Infinite V]
    (hG : G.Connected) (x v : V) :
    vertexCutCritProb G x = G.siteCritProb v :=
  (vertexCutCritProb_eq_siteCritProbInf hG x).trans (siteCritProbInf_eq_siteCritProb hG v)

/-- Equality of `vertexCutCritProb` and `tildeSiteCritProb` on every locally finite connected
infinite graph. -/
theorem vertexCutCritProb_eq_tildeSiteCritProb {G : SimpleGraph V} [G.LocallyFinite] [Infinite V]
    (hG : G.Connected) (x : V) :
    vertexCutCritProb G x = tildeSiteCritProb G :=
  (vertexCutCritProb_eq_siteCritProbInf hG x).trans (siteCritProbInf_eq_tildeSiteCritProb hG)

/-! ### 4. Intended-Domain Witness: Unbounded-Degree Tree with $0 < p_{\mathrm{cut}, V}' < 1$ -/

/-- Rooted binary tree on finite Boolean words `List Bool`, where each word `u` has children
`true :: u` and `false :: u`. -/
def binaryTreeGraph : SimpleGraph (List Bool) where
  Adj u v := (∃ b : Bool, v = b :: u) ∨ (∃ b : Bool, u = b :: v)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨b, hb⟩ | ⟨b, hb⟩ <;>
      { have hlen := congrArg List.length hb; simp at hlen }⟩

/-- Adjacency characterization for `binaryTreeGraph`. -/
@[simp, grind =]
theorem binaryTreeGraph_adj {u v : List Bool} :
    binaryTreeGraph.Adj u v ↔ (∃ b : Bool, v = b :: u) ∨ (∃ b : Bool, u = b :: v) := Iff.rfl

/-- `binaryTreeGraph` is locally finite (every vertex has at most $3$ neighbors). -/
noncomputable instance instLocallyFiniteBinaryTreeGraph : binaryTreeGraph.LocallyFinite :=
  fun u ↦ @Fintype.ofFinite _ <|
    (({true :: u, false :: u, u.tail} : Finset (List Bool)).finite_toSet).subset fun v hv ↦ by
      rw [mem_neighborSet, binaryTreeGraph_adj] at hv
      rcases hv with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · cases b <;> simp
      · simp

private lemma binaryTreeGraph_reachable_nil :
    ∀ u : List Bool, binaryTreeGraph.Reachable [] u
  | [] => .refl []
  | b :: u => (binaryTreeGraph_reachable_nil u).trans (Adj.reachable (Or.inl ⟨b, rfl⟩))

/-- `binaryTreeGraph` is connected. -/
theorem binaryTreeGraph_connected : binaryTreeGraph.Connected :=
  Connected.mk fun u v ↦
    (binaryTreeGraph_reachable_nil u).symm.trans (binaryTreeGraph_reachable_nil v)

private lemma binaryTreeGraph_adj_cons (b : Bool) (u : List Bool) :
    binaryTreeGraph.Adj u (b :: u) := Or.inl ⟨b, rfl⟩

private def binaryTreeWalk : ∀ u : List Bool, binaryTreeGraph.Walk [] u
  | [] => .nil
  | b :: u => (binaryTreeWalk u).concat (binaryTreeGraph_adj_cons b u)

private lemma length_binaryTreeWalk : ∀ u : List Bool, (binaryTreeWalk u).length = u.length
  | [] => rfl
  | b :: u => by rw [binaryTreeWalk, Walk.length_concat, length_binaryTreeWalk u, List.length_cons]

private lemma mem_support_binaryTreeWalk_iff :
    ∀ {u z : List Bool}, z ∈ (binaryTreeWalk u).support ↔ z <:+ u
  | [], z => by simp [binaryTreeWalk]
  | b :: u, z => by
    rw [binaryTreeWalk, Walk.support_concat, List.mem_append, List.mem_singleton,
      mem_support_binaryTreeWalk_iff]
    refine ⟨?_, ?_⟩
    · rintro (⟨pre, rfl⟩ | rfl)
      · exact ⟨b :: pre, rfl⟩
      · exact List.suffix_refl _
    · rintro ⟨pre, hpre⟩
      cases pre with
      | nil => simp only [List.nil_append] at hpre; exact Or.inr hpre
      | cons b' pre' =>
        simp only [List.cons_append, List.cons.injEq] at hpre
        exact Or.inl ⟨pre', hpre.2⟩

private lemma isPath_binaryTreeWalk : ∀ u : List Bool, (binaryTreeWalk u).IsPath
  | [] => .nil
  | b :: u => by
    rw [Walk.isPath_def, binaryTreeWalk, Walk.support_concat, List.nodup_append]
    refine ⟨(isPath_binaryTreeWalk u).support_nodup, List.nodup_singleton _, fun z hz w hw heq ↦ ?_⟩
    rw [List.mem_singleton] at hw
    subst hw heq
    have hlen := (mem_support_binaryTreeWalk_iff.mp hz).length_le
    simp at hlen

private lemma eq_of_isSuffix_of_length_eq {a b y : List Bool} (ha : a <:+ y) (hb : b <:+ y)
    (hlen : a.length = b.length) : a = b := by
  obtain ⟨pa, rfl⟩ := ha; obtain ⟨pb, hpb⟩ := hb
  have hp_len : pb.length = pa.length := by
    have := congrArg List.length hpb; simp only [List.length_append] at this; omega
  have hdrop : (pb ++ b).drop pb.length = (pa ++ a).drop pa.length := by rw [hpb, hp_len]
  simpa using hdrop.symm

private noncomputable def treeMinCut (S : Finset (List Bool)) :
    ℕ → List Bool → Finset (List Bool)
  | 0, u => {u}
  | fuel + 1, u => by
    classical exact
      if u ∈ vertexInterior binaryTreeGraph (S : Set (List Bool)) then
        treeMinCut S fuel (true :: u) ∪ treeMinCut S fuel (false :: u)
      else
        {u}

private def isTreeMinCutMem (S : Finset (List Bool)) (u y : List Bool) : Prop :=
  y ∈ finiteInternalBoundary binaryTreeGraph S ∧ u <:+ y ∧
    ∀ z : List Bool, z <:+ y → z ≠ y → u.length ≤ z.length →
      z ∈ vertexInterior binaryTreeGraph (S : Set (List Bool))

private lemma treeMinCut_spec (S : Finset (List Bool)) :
    ∀ (fuel : ℕ) (u : List Bool), u ∈ S → (∀ z ∈ S, z.length < u.length + fuel) →
      (∀ y ∈ treeMinCut S fuel u, isTreeMinCutMem S u y) ∧
      ∑ y ∈ treeMinCut S fuel u, ((1 / 2 : ℝ) ^ y.length) = (1 / 2 : ℝ) ^ u.length
  | 0, u, huS, hbound => absurd (hbound u huS) (by omega)
  | fuel + 1, u, huS, hbound => by
    classical
    by_cases huInt : u ∈ vertexInterior binaryTreeGraph (S : Set (List Bool))
    · have hcut_eq : treeMinCut S (fuel + 1) u =
          treeMinCut S fuel (true :: u) ∪ treeMinCut S fuel (false :: u) := by
        simp [treeMinCut, huInt]
      have hchild_mem : ∀ b : Bool, b :: u ∈ S := fun b ↦
        Finset.mem_coe.mp ((mem_vertexInterior.mp huInt).2 (b :: u) (Or.inl ⟨b, rfl⟩))
      have hchild_bd : ∀ (b : Bool) (z : List Bool),
          z ∈ S → z.length < (b :: u).length + fuel := fun b z hz ↦ by
        have := hbound z hz; simp only [List.length_cons]; omega
      obtain ⟨hspec_t, hsum_t⟩ :=
        treeMinCut_spec S fuel (true :: u) (hchild_mem true) (hchild_bd true)
      obtain ⟨hspec_f, hsum_f⟩ :=
        treeMinCut_spec S fuel (false :: u) (hchild_mem false) (hchild_bd false)
      have hdisj : Disjoint (treeMinCut S fuel (true :: u)) (treeMinCut S fuel (false :: u)) :=
        Finset.disjoint_left.mpr fun y hyt hyf ↦ by
          have heq := eq_of_isSuffix_of_length_eq (hspec_t y hyt).2.1 (hspec_f y hyf).2.1 rfl
          simp at heq
      have hbranch : ∀ (b : Bool),
          (∀ w ∈ treeMinCut S fuel (b :: u), isTreeMinCutMem S (b :: u) w) →
          ∀ y ∈ treeMinCut S fuel (b :: u), isTreeMinCutMem S u y := fun b hsp y hyb ↦ by
        obtain ⟨hyB, hsuf_bu, hanc⟩ := hsp y hyb
        have hsuf_step : u <:+ b :: u := ⟨[b], rfl⟩
        have hsuf_u : u <:+ y := hsuf_step.trans hsuf_bu
        refine ⟨hyB, hsuf_u, fun z hzy hzny hlen ↦ ?_⟩
        rcases eq_or_lt_of_le hlen with hlen_eq | hlen_lt
        · exact eq_of_isSuffix_of_length_eq hzy hsuf_u hlen_eq.symm ▸ huInt
        · exact hanc z hzy hzny hlen_lt
      rw [hcut_eq]
      refine ⟨fun y hy ↦ (Finset.mem_union.mp hy).elim (hbranch true hspec_t y)
        (hbranch false hspec_f y), ?_⟩
      rw [Finset.sum_union hdisj, hsum_t, hsum_f]; simp only [List.length_cons, pow_succ]; ring
    · rw [show treeMinCut S (fuel + 1) u = {u} by simp [treeMinCut, huInt]]
      refine ⟨fun y hy ↦ ?_, by simp⟩
      rcases Finset.mem_singleton.mp hy with rfl
      exact ⟨mem_sdiff_vertexInterior_iff_mem_finiteInternalBoundary.mp ⟨huS, huInt⟩,
        List.suffix_refl y, fun z hzu hzne hlen ↦ absurd
          (eq_of_isSuffix_of_length_eq hzu (List.suffix_refl y) (le_antisymm hzu.length_le hlen))
          hzne⟩

private lemma pow_length_succ_le_siteMeasure_real_local {W : Type*} {G : SimpleGraph W}
    (p : unitInterval) {u v : W} {w : G.Walk u v} (hw : w.IsPath) {E : Set (W → Bool)}
    (hsub : ∀ ω : W → Bool, (∀ z ∈ w.support, ω z = true) → ω ∈ E) :
    (p : ℝ) ^ (w.length + 1) ≤ (G.siteMeasure p).real E := by
  have hinj : Function.Injective (fun j : Fin w.support.length ↦ w.support[j]) := fun _ _ hij ↦
    Fin.ext (hw.support_nodup.getElem_inj_iff.mp hij)
  have hle := precomp_bernoulliHomMeasure_real_le hinj p (B := E)
    (measurableSet_singleton (fun _ : Fin w.support.length ↦ true)) fun ω hω ↦ hsub ω fun z hz ↦ by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hz; exact congrFun hω ⟨j, hj⟩
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton] at hle
  simpa [Walk.length_support, ← G.siteMeasure_def] using hle

/-- On `binaryTreeGraph` at $p = 1/2$, every finite vertex set $S$ containing the root `[]`
satisfies $1 \le \varphi_{1/2}^{[]}(S)$. -/
theorem one_le_sitePhi_binaryTreeGraph_half {S : Finset (List Bool)} (hS : [] ∈ S) :
    1 ≤ sitePhi binaryTreeGraph ⟨1 / 2, by norm_num, by norm_num⟩ S [] := by
  let p₀ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  by_cases hInt : ([] : List Bool) ∈ vertexInterior binaryTreeGraph (S : Set (List Bool))
  · let fuel : ℕ := S.sup List.length + 1
    have hbound : ∀ z ∈ S, z.length < ([] : List Bool).length + fuel := fun z hz ↦ by
      simpa [fuel] using Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hz)
    obtain ⟨hspec, hsum⟩ := treeMinCut_spec S fuel [] hS hbound
    rw [sitePhi_of_mem_vertexInterior p₀ hInt,
      show (1 : ℝ) = ∑ y ∈ treeMinCut S fuel [], (1 / 2 : ℝ) ^ y.length by simpa using hsum.symm]
    refine (Finset.sum_le_sum fun y hy ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun y hy ↦ (hspec y hy).1)
        fun _ _ _ ↦ measureReal_nonneg)
    obtain ⟨hyB, _, hanc⟩ := hspec y hy
    have hyNotInt := (mem_sdiff_vertexInterior_iff_mem_finiteInternalBoundary.mpr hyB).2
    cases y with
    | nil => exact absurd hInt hyNotInt
    | cons b u =>
      have hadj_uy : binaryTreeGraph.Adj u (b :: u) := Or.inl ⟨b, rfl⟩
      simpa [p₀, length_binaryTreeWalk] using
        pow_length_succ_le_siteMeasure_real_local p₀ (isPath_binaryTreeWalk u)
          (E := siteSubgraphReachSetEvent binaryTreeGraph
            (vertexInterior binaryTreeGraph (S : Set (List Bool))) []
            (binaryTreeGraph.neighborSet (b :: u)))
          fun ω hω ↦ ⟨u, hadj_uy.symm, binaryTreeWalk u, fun z hz ↦ by
            have hzu : z <:+ u := mem_support_binaryTreeWalk_iff.mp hz
            have hzne : z ≠ b :: u := fun heq ↦ by
              have := hzu.length_le; rw [heq] at this; simp at this
            exact ⟨hanc z (hzu.trans ⟨[b], rfl⟩) hzne (Nat.zero_le _), hω z hz⟩⟩
  · rw [sitePhi_of_notMem_vertexInterior p₀ hInt]

/-- Critical site percolation probability on `binaryTreeGraph` is at most $1 / 2$. -/
theorem siteCritProbInf_binaryTreeGraph_le_half :
    siteCritProbInf binaryTreeGraph ≤ 1 / 2 := by
  by_contra! hlt
  let m : ℝ := (1 / 2 + siteCritProbInf binaryTreeGraph) / 2
  have hm_gt_half : (1 / 2 : ℝ) < m := by dsimp [m]; linarith
  have hm_lt_crit : m < siteCritProbInf binaryTreeGraph := by dsimp [m]; linarith
  have hm_lt1 : m < 1 := lt_of_lt_of_le hm_lt_crit (siteCritProbInf_mem_Icc binaryTreeGraph).2
  let p₁ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let pm : unitInterval := ⟨m, by linarith, hm_lt1.le⟩
  have hphi : (1 : ℝ) ≤
      sInf ((fun S : Finset (List Bool) ↦ sitePhi binaryTreeGraph p₁ S []) '' {S | [] ∈ S}) := by
    refine le_csInf (nonempty_image_sitePhi binaryTreeGraph p₁ []) ?_
    rintro _ ⟨S, hS, rfl⟩; exact one_le_sitePhi_binaryTreeGraph_half hS
  have hθ := one_sub_div_rpow_le_siteTheta (G := binaryTreeGraph) (p₁ := p₁) (p := pm)
    (Subtype.mk_le_mk.mpr hm_gt_half.le) (by change (1 / 2 : ℝ) < 1; norm_num) hm_lt1
    zero_lt_one hphi
  have hpos : 0 < binaryTreeGraph.siteTheta pm [] := by
    have hr : 1 - ((1 - (pm : ℝ)) / (1 - (p₁ : ℝ))) ^ (1 : ℝ) = 2 * m - 1 := by
      change 1 - ((1 - m) / (1 - (1 / 2 : ℝ))) ^ (1 : ℝ) = 2 * m - 1; rw [Real.rpow_one]; ring
    linarith
  have hcrit_le := siteCritProbInf_le_of_siteTheta_pos binaryTreeGraph_connected hpos
  change siteCritProbInf binaryTreeGraph ≤ m at hcrit_le; linarith

/-- Vertex type for `unboundedDegreeTreeGraph`: a binary-tree backbone `List Bool` together with
$n$ degree-$1$ leaves attached to `List.replicate n true` for each $n \in \mathbb{N}$. -/
abbrev UnboundedTreeVert : Type := List Bool ⊕ Σ n : ℕ, Fin n

/-- Concrete locally finite connected infinite tree of unbounded vertex degree obtained from
`binaryTreeGraph` by attaching $n$ degree-$1$ leaves to `List.replicate n true` for each
$n \in \mathbb{N}$. -/
def unboundedDegreeTreeGraph : SimpleGraph UnboundedTreeVert where
  Adj x y :=
    match x, y with
    | Sum.inl u, Sum.inl v => binaryTreeGraph.Adj u v
    | Sum.inl u, Sum.inr ⟨n, _⟩ => u = List.replicate n true
    | Sum.inr ⟨n, _⟩, Sum.inl u => u = List.replicate n true
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨fun x h ↦ by
    cases x with
    | inl u => exact binaryTreeGraph.loopless.irrefl u h
    | inr _ => exact h⟩

/-- Backbone-to-backbone adjacency in `unboundedDegreeTreeGraph`. -/
@[simp, grind =]
theorem unboundedDegreeTreeGraph_adj_inl_inl {u v : List Bool} :
    unboundedDegreeTreeGraph.Adj (Sum.inl u) (Sum.inl v) ↔ binaryTreeGraph.Adj u v := Iff.rfl

/-- Backbone-to-leaf adjacency in `unboundedDegreeTreeGraph`. -/
@[simp, grind =]
theorem unboundedDegreeTreeGraph_adj_inl_inr {u : List Bool} {n : ℕ} {i : Fin n} :
    unboundedDegreeTreeGraph.Adj (Sum.inl u) (Sum.inr ⟨n, i⟩) ↔ u = List.replicate n true :=
  Iff.rfl

/-- Leaf-to-backbone adjacency in `unboundedDegreeTreeGraph`. -/
@[simp, grind =]
theorem unboundedDegreeTreeGraph_adj_inr_inl {n : ℕ} {i : Fin n} {u : List Bool} :
    unboundedDegreeTreeGraph.Adj (Sum.inr ⟨n, i⟩) (Sum.inl u) ↔ u = List.replicate n true :=
  Iff.rfl

/-- No two attached leaves are adjacent in `unboundedDegreeTreeGraph`. -/
@[simp]
theorem not_unboundedDegreeTreeGraph_adj_inr_inr {s t : Σ n : ℕ, Fin n} :
    ¬ unboundedDegreeTreeGraph.Adj (Sum.inr s) (Sum.inr t) := id

/-- `unboundedDegreeTreeGraph` is locally finite: every backbone word `u` has at most
$3 + |u|$ neighbors, and every attached leaf has degree $1$. -/
noncomputable instance instLocallyFiniteUnboundedDegreeTreeGraph :
    unboundedDegreeTreeGraph.LocallyFinite := fun x ↦ by
  classical
  cases x with
  | inl u =>
    let backbone : Finset UnboundedTreeVert :=
      ({true :: u, false :: u, u.tail} : Finset (List Bool)).image Sum.inl
    let leaves : Finset UnboundedTreeVert :=
      (Finset.univ : Finset (Fin u.length)).image fun i ↦ Sum.inr ⟨u.length, i⟩
    refine @Fintype.ofFinite _ ((backbone ∪ leaves).finite_toSet.subset fun y hy ↦ ?_)
    rw [mem_neighborSet] at hy
    cases y with
    | inl v =>
      refine Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v, ?_, rfl⟩))
      rcases unboundedDegreeTreeGraph_adj_inl_inl.mp hy with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · cases b <;> simp
      · simp
    | inr s =>
      obtain ⟨n, i⟩ := s; rw [unboundedDegreeTreeGraph_adj_inl_inr] at hy
      have hn : u.length = n := by rw [hy, List.length_replicate]
      subst hn
      exact Finset.mem_coe.mpr
        (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩))
  | inr s =>
    obtain ⟨n, _⟩ := s
    refine @Fintype.ofFinite _
      (({Sum.inl (List.replicate n true)} : Finset UnboundedTreeVert).finite_toSet.subset
        fun y hy ↦ ?_)
    rw [mem_neighborSet] at hy
    cases y with
    | inl u => simp [unboundedDegreeTreeGraph_adj_inr_inl.mp hy]
    | inr _ => exact False.elim hy

/-- `UnboundedTreeVert` is infinite. -/
instance instInfiniteUnboundedTreeVert : Infinite UnboundedTreeVert :=
  Infinite.of_injective (fun n : ℕ ↦ (Sum.inl (List.replicate n true) : UnboundedTreeVert))
    fun _ _ h ↦ by injection h with h'; simpa using congrArg List.length h'

private lemma unboundedDegreeTreeGraph_reachable_inl :
    ∀ u : List Bool, unboundedDegreeTreeGraph.Reachable (Sum.inl []) (Sum.inl u)
  | [] => .refl _
  | b :: u => (unboundedDegreeTreeGraph_reachable_inl u).trans
      (Adj.reachable (unboundedDegreeTreeGraph_adj_inl_inl.mpr (Or.inl ⟨b, rfl⟩)))

private lemma unboundedDegreeTreeGraph_reachable_root :
    ∀ x : UnboundedTreeVert, unboundedDegreeTreeGraph.Reachable (Sum.inl []) x
  | Sum.inl u => unboundedDegreeTreeGraph_reachable_inl u
  | Sum.inr ⟨n, i⟩ => (unboundedDegreeTreeGraph_reachable_inl (List.replicate n true)).trans
      (Adj.reachable (unboundedDegreeTreeGraph_adj_inl_inr (i := i).mpr rfl))

/-- `unboundedDegreeTreeGraph` is connected. -/
theorem unboundedDegreeTreeGraph_connected : unboundedDegreeTreeGraph.Connected :=
  Connected.mk fun x y ↦
    (unboundedDegreeTreeGraph_reachable_root x).symm.trans
      (unboundedDegreeTreeGraph_reachable_root y)

/-- `unboundedDegreeTreeGraph` has unbounded vertex degree: for every $\Delta \in \mathbb{N}$,
`Sum.inl (List.replicate (\Delta + 1) true)` has degree strictly greater than $\Delta$. -/
theorem unboundedDegreeTreeGraph_unbounded_degree (Δ : ℕ) :
    ∃ v : UnboundedTreeVert, Δ < unboundedDegreeTreeGraph.degree v := by
  classical
  let v : UnboundedTreeVert := Sum.inl (List.replicate (Δ + 1) true)
  let leafImg : Finset UnboundedTreeVert :=
    (Finset.univ : Finset (Fin (Δ + 1))).image fun i ↦ Sum.inr ⟨Δ + 1, i⟩
  have hsub : leafImg ⊆ unboundedDegreeTreeGraph.neighborFinset v := fun y hy ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy; simp [v]
  have hcard : leafImg.card = Δ + 1 := by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ by
      injection h with h'; exact eq_of_heq (Sigma.mk.inj h').2]
    simp
  have hle : Δ + 1 ≤ unboundedDegreeTreeGraph.degree v := by
    rw [← card_neighborFinset_eq_degree, ← hcard]; exact Finset.card_le_card hsub
  exact ⟨v, by omega⟩

private def unboundedProj : UnboundedTreeVert → List Bool
  | Sum.inl u => u
  | Sum.inr ⟨n, _⟩ => List.replicate n true

private lemma mem_support_of_suffix_walk {a : List Bool} :
    ∀ {x y : UnboundedTreeVert} (q : unboundedDegreeTreeGraph.Walk x y),
      ¬ (a <:+ unboundedProj x) → a <:+ unboundedProj y → Sum.inl a ∈ q.support
  | _, _, .nil, hnx, hy => absurd hy hnx
  | x, _, @Walk.cons _ _ _ z _ hadj rest, hnx, hy => by
    by_cases hz : a <:+ unboundedProj z
    · cases x with
      | inl u₁ =>
        cases z with
        | inl u₂ =>
          dsimp only [unboundedProj] at hnx hz
          rcases (unboundedDegreeTreeGraph_adj_inl_inl.mp hadj) with ⟨b, hb⟩ | ⟨b, hb⟩
          · obtain ⟨pre, hpre⟩ := hz
            cases pre with
            | nil =>
              simp only [List.nil_append] at hpre; rw [hpre]
              exact Walk.support_cons hadj rest ▸ List.mem_cons_of_mem _ rest.start_mem_support
            | cons b' pre' =>
              rw [hb, List.cons_append, List.cons.injEq] at hpre
              exact absurd ⟨pre', hpre.2⟩ hnx
          · obtain ⟨pre, hpre⟩ := hz
            exact absurd ⟨b :: pre, by rw [hb, List.cons_append, hpre]⟩ hnx
        | inr s =>
          obtain ⟨n, _⟩ := s; dsimp only [unboundedProj] at hnx hz
          exact absurd (unboundedDegreeTreeGraph_adj_inl_inr.mp hadj ▸ hz) hnx
      | inr s =>
        obtain ⟨n, _⟩ := s
        cases z with
        | inl u₂ =>
          dsimp only [unboundedProj] at hnx hz
          exact absurd (unboundedDegreeTreeGraph_adj_inr_inl.mp hadj ▸ hz) hnx
        | inr _ => exact False.elim hadj
    · exact Walk.support_cons hadj rest ▸
        List.mem_cons_of_mem _ (mem_support_of_suffix_walk rest hz hy)

private noncomputable def unboundedLevelFinset (n : ℕ) : Finset UnboundedTreeVert := by
  classical exact (Finset.univ : Finset (Fin n → Bool)).image fun f ↦ Sum.inl (List.ofFn f)

private lemma mem_unboundedLevelFinset_iff {n : ℕ} {x : UnboundedTreeVert} :
    x ∈ unboundedLevelFinset n ↔ ∃ u : List Bool, u.length = n ∧ x = Sum.inl u := by
  classical
  simp only [unboundedLevelFinset, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨List.ofFn f, List.length_ofFn, hf.symm⟩, ?_⟩
  rintro ⟨u, hlen, rfl⟩
  exact ⟨fun i ↦ u[i.1]'(by omega),
    congrArg Sum.inl (List.ext_getElem (by simp [hlen]) fun _ _ _ ↦ by simp)⟩

private lemma card_unboundedLevelFinset_le (n : ℕ) : (unboundedLevelFinset n).card ≤ 2 ^ n := by
  classical exact Finset.card_image_le.trans (by simp)

private lemma isVertexCutsetSeparatingInfinity_unboundedLevelFinset (n : ℕ) :
    IsVertexCutsetSeparatingInfinity unboundedDegreeTreeGraph (Sum.inl [])
      (unboundedLevelFinset n : Set UnboundedTreeVert) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact fun r _ hr0 ↦ ⟨0, Finset.mem_coe.mpr (mem_unboundedLevelFinset_iff.mpr ⟨[], rfl, hr0⟩)⟩
  · intro r hr hr0
    let lowBackbone : Finset UnboundedTreeVert :=
      (Finset.range n).biUnion fun m ↦ unboundedLevelFinset m
    let lowLeaves : Finset UnboundedTreeVert :=
      (Finset.range n).biUnion fun m ↦
        (Finset.univ : Finset (Fin m)).image fun i ↦ Sum.inr ⟨m, i⟩
    let below : Finset UnboundedTreeVert := lowBackbone ∪ lowLeaves
    have mem_below_iff : ∀ x : UnboundedTreeVert, x ∈ below ↔ (unboundedProj x).length < n :=
      fun x ↦ by
        cases x with
        | inl u =>
          dsimp only [unboundedProj]; rw [Finset.mem_union]
          refine ⟨?_, fun hu ↦ Or.inl ?_⟩
          · rintro (hB | hL)
            · simp only [lowBackbone, Finset.mem_biUnion, Finset.mem_range,
                mem_unboundedLevelFinset_iff, Sum.inl.injEq] at hB
              obtain ⟨m, hm, _, hlen, rfl⟩ := hB; omega
            · simp [lowLeaves] at hL
          · simp only [lowBackbone, Finset.mem_biUnion, Finset.mem_range,
              mem_unboundedLevelFinset_iff, Sum.inl.injEq]
            exact ⟨u.length, hu, u, rfl, rfl⟩
        | inr s =>
          obtain ⟨k, i⟩ := s; dsimp only [unboundedProj]
          rw [List.length_replicate, Finset.mem_union]
          refine ⟨?_, fun hk ↦ Or.inr ?_⟩
          · rintro (hB | hL)
            · simp [lowBackbone, mem_unboundedLevelFinset_iff] at hB
            · simp only [lowLeaves, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
                Finset.mem_univ, true_and, Sum.inr.injEq, Sigma.mk.inj_iff] at hL
              obtain ⟨m, hm, _, rfl, _⟩ := hL; exact hm
          · simp only [lowLeaves, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
              Finset.mem_univ, true_and, Sum.inr.injEq, Sigma.mk.inj_iff]
            exact ⟨k, hk, i, rfl, HEq.rfl⟩
    obtain ⟨N, hN⟩ := Ray.eventually_notMem_of_finite ⟨r, hr⟩ below.finite_toSet
    have hex : ∃ k : ℕ, r k ∉ below := ⟨N, fun h ↦ hN N le_rfl (Finset.mem_coe.mpr h)⟩
    let m : ℕ := Nat.find hex
    have hm_not : r m ∉ below := Nat.find_spec hex
    have hr0_mem : r 0 ∈ below := by rw [hr0, mem_below_iff]; simpa [unboundedProj] using hn_pos
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ hm_not (hm0 ▸ hr0_mem)
    have hprev_mem : r (m - 1) ∈ below :=
      not_not.mp (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos))
    have hadj : unboundedDegreeTreeGraph.Adj (r (m - 1)) (r m) := by
      simpa only [Nat.sub_add_cancel hm_pos] using hr.2 (m - 1)
    rw [mem_below_iff] at hprev_mem hm_not
    refine ⟨m, Finset.mem_coe.mpr (mem_unboundedLevelFinset_iff.mpr ?_)⟩
    cases h1 : r (m - 1) with
    | inl u =>
      rw [h1] at hprev_mem hadj
      cases h2 : r m with
      | inl v =>
        rw [h2] at hm_not hadj; dsimp only [unboundedProj] at hprev_mem hm_not
        refine ⟨v, ?_, rfl⟩
        rcases unboundedDegreeTreeGraph_adj_inl_inl.mp hadj with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
          { simp only [List.length_cons] at hprev_mem hm_not ⊢; omega }
      | inr s =>
        obtain ⟨k, _⟩ := s; rw [h2, unboundedDegreeTreeGraph_adj_inl_inr] at hadj
        rw [h2] at hm_not; dsimp only [unboundedProj] at hprev_mem hm_not
        exact absurd (hadj ▸ hprev_mem) hm_not
    | inr s =>
      obtain ⟨k, _⟩ := s; rw [h1] at hprev_mem hadj
      cases h2 : r m with
      | inl u =>
        rw [h2, unboundedDegreeTreeGraph_adj_inr_inl] at hadj
        rw [h2] at hm_not; dsimp only [unboundedProj] at hprev_mem hm_not
        exact absurd hprev_mem (hadj ▸ hm_not)
      | inr _ => rw [h2] at hadj; exact False.elim hadj

/-- On `unboundedDegreeTreeGraph`, the vertex-cut critical probability satisfies
$1 / 4 \le p_{\mathrm{cut}, V}'(\mathrm{unboundedDegreeTreeGraph}, \mathrm{Sum.inl}\ [])$. -/
theorem quarter_le_vertexCutCritProb_unboundedDegreeTreeGraph :
    (1 / 4 : ℝ) ≤ vertexCutCritProb unboundedDegreeTreeGraph (Sum.inl []) := by
  let q : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have hsInf0 : sInf (vertexCutSum unboundedDegreeTreeGraph q (Sum.inl []) ''
      {K : Set UnboundedTreeVert |
        IsVertexCutsetSeparatingInfinity unboundedDegreeTreeGraph (Sum.inl []) K}) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (sInf_vertexCutSum_nonneg unboundedDegreeTreeGraph q (Sum.inl []))
    rw [zero_add]; obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    have hKn := isVertexCutsetSeparatingInfinity_unboundedLevelFinset n
    have hsum_le : vertexCutSum unboundedDegreeTreeGraph q (Sum.inl [])
        (unboundedLevelFinset n : Set UnboundedTreeVert) ≤ (1 / 2 : ℝ) ^ n := by
      rw [vertexCutSum_coe_finset]
      have hterm : ∀ v ∈ unboundedLevelFinset n,
          (unboundedDegreeTreeGraph.siteMeasure q).real
            (vertexCutArmEvent unboundedDegreeTreeGraph (Sum.inl [])
              (unboundedLevelFinset n : Set UnboundedTreeVert) v) ≤ (q : ℝ) ^ (n + 1) := by
        intro v hv; obtain ⟨u, hlen, rfl⟩ := mem_unboundedLevelFinset_iff.mp hv
        let anc : Fin (n + 1) → UnboundedTreeVert := fun k ↦ Sum.inl (u.drop k.1)
        have hanc_inj : Function.Injective anc := fun i j hij ↦ by
          injection hij with hdrop
          have hlen_eq := congrArg List.length hdrop
          simp only [List.length_drop, hlen] at hlen_eq; exact Fin.ext (by omega)
        let req : Set (UnboundedTreeVert → Bool) := {ω | ∀ k : Fin (n + 1), ω (anc k) = true}
        have hsub : vertexCutArmEvent unboundedDegreeTreeGraph (Sum.inl [])
            (unboundedLevelFinset n : Set UnboundedTreeVert) (Sum.inl u) ⊆ req := by
          rintro ω ⟨w, _, hw⟩ k; refine (hw (anc k) ?_).1; dsimp only [anc]
          by_cases hk_nil : u.drop k.1 = []
          · rw [hk_nil]; exact w.start_mem_support
          · exact mem_support_of_suffix_walk w
              (fun hsuf ↦ hk_nil (List.suffix_nil.mp hsuf)) (List.drop_suffix k.1 u)
        have hpre : req =
            (fun ω : UnboundedTreeVert → Bool ↦ fun k : Fin (n + 1) ↦ ω (anc k)) ⁻¹'
              {fun _ ↦ true} := by ext ω; simp [req, funext_iff]
        have hreq_eq :
            (unboundedDegreeTreeGraph.siteMeasure q).real req = (q : ℝ) ^ (n + 1) := by
          rw [unboundedDegreeTreeGraph.siteMeasure_def, hpre,
            ← map_measureReal_apply
              (Measurable.of_eval fun k : Fin (n + 1) ↦ measurable_pi_apply (anc k))
              (measurableSet_singleton _),
            map_precomp_bernoulliHomMeasure hanc_inj q, bernoulliHomMeasure_def,
            bernoulliProdMeasure_real_singleton]
          simp
        exact (measureReal_mono hsub (measure_ne_top _ _)).trans hreq_eq.le
      have hcard : ((unboundedLevelFinset n).card : ℝ) ≤ (2 : ℝ) ^ n := by
        exact_mod_cast card_unboundedLevelFinset_le n
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right hcard (pow_nonneg q.2.1 (n + 1))).trans ?_
      have hval : (2 : ℝ) ^ n * (q : ℝ) ^ (n + 1) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n := by
        change (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ (n + 1) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ n
        rw [pow_succ', ← mul_assoc, mul_comm ((2 : ℝ) ^ n) (1 / 4 : ℝ), mul_assoc, ← mul_pow]
        norm_num
      rw [hval]; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n by positivity]
    exact (csInf_le (bddBelow_image_vertexCutSum unboundedDegreeTreeGraph q (Sum.inl []))
      ⟨_, hKn, rfl⟩).trans (hsum_le.trans hn.le)
  rw [vertexCutCritProb_def]
  exact le_csSup (bddAbove_image_vertexCutSum_eq_zero unboundedDegreeTreeGraph (Sum.inl []))
    ⟨q, hsInf0, rfl⟩

/-- On `unboundedDegreeTreeGraph`, `0 < vertexCutCritProb unboundedDegreeTreeGraph (Sum.inl [])`. -/
theorem vertexCutCritProb_unboundedDegreeTreeGraph_pos :
    0 < vertexCutCritProb unboundedDegreeTreeGraph (Sum.inl []) :=
  lt_of_lt_of_le (by norm_num) quarter_le_vertexCutCritProb_unboundedDegreeTreeGraph

/-- On `unboundedDegreeTreeGraph`, `siteCritProbInf unboundedDegreeTreeGraph ≤ 1 / 2`. -/
theorem siteCritProbInf_unboundedDegreeTreeGraph_le_half :
    siteCritProbInf unboundedDegreeTreeGraph ≤ 1 / 2 := by
  have : Countable (List Bool) :=
    binaryTreeGraph_connected.countable_of_forall_countable_neighborSet
      fun _ ↦ (Set.toFinite _).countable
  let embHom : binaryTreeGraph →g unboundedDegreeTreeGraph := ⟨Sum.inl, fun h ↦ h⟩
  have hle := embHom.siteCritProb_le_of_injective Sum.inl_injective []
  rw [siteCritProbInf_eq_siteCritProb unboundedDegreeTreeGraph_connected (Sum.inl [])]
  exact hle.trans ((siteCritProbInf_eq_siteCritProb binaryTreeGraph_connected []).symm.trans_le
    siteCritProbInf_binaryTreeGraph_le_half)

/-- On `unboundedDegreeTreeGraph`, `siteCritProbInf unboundedDegreeTreeGraph < 1`. -/
theorem siteCritProbInf_unboundedDegreeTreeGraph_lt_one :
    siteCritProbInf unboundedDegreeTreeGraph < 1 :=
  lt_of_le_of_lt siteCritProbInf_unboundedDegreeTreeGraph_le_half (by norm_num)

/-- **Intended-domain non-vacuity witness**: there exists a locally finite connected infinite graph
of unbounded vertex degree satisfying
$0 < p_{\mathrm{cut}, V}'(G, x) = p_c^{\mathrm{site}}(G) < 1$. -/
theorem exists_unbounded_degree_nontrivial_vertexCutCritProb :
    ∃ (W : Type) (G : SimpleGraph W) (hloc : G.LocallyFinite) (_ : Infinite W) (x : W),
      G.Connected ∧
        (∀ Δ : ℕ, ∃ v : W, Δ < @SimpleGraph.degree W G v (hloc v)) ∧
        0 < vertexCutCritProb G x ∧
        vertexCutCritProb G x = siteCritProbInf G ∧
        siteCritProbInf G < 1 :=
  ⟨UnboundedTreeVert, unboundedDegreeTreeGraph, instLocallyFiniteUnboundedDegreeTreeGraph,
    instInfiniteUnboundedTreeVert, Sum.inl [], unboundedDegreeTreeGraph_connected,
    unboundedDegreeTreeGraph_unbounded_degree, vertexCutCritProb_unboundedDegreeTreeGraph_pos,
    vertexCutCritProb_eq_siteCritProbInf unboundedDegreeTreeGraph_connected (Sum.inl []),
    siteCritProbInf_unboundedDegreeTreeGraph_lt_one⟩

end Papers.arxiv_2410_22152
