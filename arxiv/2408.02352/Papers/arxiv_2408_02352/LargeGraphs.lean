module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Riccardo Bonetto, Hildeberto Jardón-Kojakhmetov, Christian Kuehn, "Networks of Pendula with
Diffusive Interactions", arXiv:2408.02352 (v1), https://arxiv.org/abs/2408.02352. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2408.02352/README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.ConnectivityBounds
public import Papers.arxiv_2408_02352.SynchronySpectrum
public import Papers.arxiv_2408_02352.System

import PaperLib.Combinatorics.SpectralGraph.HypercubeLaplacian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Nat

/-!
# Large-Graph Bifurcation Intervals, Edge-Connectivity, and Analytic Network Examples

Formalization of the large-graph spectral enclosure, linear edge-connectivity stability,
edge-connectivity cut characterization, asymptotic path/complete graph families, and analytic
small-network critical values from Section 4 (`sections/large_n.tex`) and Section 5
(`sections/simulations.tex`) of Bonetto, Jardón-Kojakhmetov, and Kuehn, *Networks of Pendula with
Diffusive Interactions* (`arXiv:2408.02352v1`).

## Main declarations

- **Spectral and edge-connectivity critical-parameter enclosures**:
  `Papers.arxiv_2408_02352.pathGraph_five_critKappa_gt_paper_endpoint`,
  `Papers.arxiv_2408_02352.pathGraph_five_critKappa_not_mem_paper_interval`,
  `Papers.arxiv_2408_02352.pathGraph_five_doubleWell_critKappa_gt`,
  `Papers.arxiv_2408_02352.critKappa_mem_Icc_sharp`,
  `Papers.arxiv_2408_02352.critKappa_mem_Icc_spectral`,
  `Papers.arxiv_2408_02352.critKappa_mem_Icc_edgeConnectivity`.
- **Linear edge-connectivity boundedness**:
  `Papers.arxiv_2408_02352.tendsto_bifurcation_interval_bounded_of_linear_edgeConnectivity`.
- **Behzad–Chartrand cut characterization**:
  `Papers.arxiv_2408_02352.complete_four_edgeConnectivity_ne_one_counterexample`,
  `Papers.arxiv_2408_02352.behzad_chartrand_ge_iff`,
  `Papers.arxiv_2408_02352.behzad_chartrand_eq_iff`.
- **Asymptotic path and complete graph families**:
  `Papers.arxiv_2408_02352.pathGraph_edgeConnectivity_eq_one`,
  `Papers.arxiv_2408_02352.pathGraph_maxCritKappa_tendsto_atTop`,
  `Papers.arxiv_2408_02352.pathGraph_minCritKappa_tendsto`,
  `Papers.arxiv_2408_02352.completeGraph_edgeConnectivity_eq`,
  `Papers.arxiv_2408_02352.completeGraph_critKappa_eq`,
  `Papers.arxiv_2408_02352.completeGraph_critKappa_tendsto_zero`.
- **Analytic small-network examples ($K_2$, $K_3$, $P_3$)**:
  `Papers.arxiv_2408_02352.doubleWell_critKappa_eq`,
  `Papers.arxiv_2408_02352.complete_two_doubleWell_critKappa`,
  `Papers.arxiv_2408_02352.complete_three_doubleWell_critKappa`,
  `Papers.arxiv_2408_02352.mem_spectrum_lapMatrix_pathGraph_three_iff`,
  `Papers.arxiv_2408_02352.pathGraph_three_doubleWell_critKappa`.

## Source correspondence

From `sections/large_n.tex`:
- Proposition 7 (`\label{prop:intervals}`, `\label{eq:interval}`):
  `Papers.arxiv_2408_02352.pathGraph_five_critKappa_gt_paper_endpoint`,
  `Papers.arxiv_2408_02352.pathGraph_five_critKappa_not_mem_paper_interval`,
  `Papers.arxiv_2408_02352.pathGraph_five_doubleWell_critKappa_gt`,
  `Papers.arxiv_2408_02352.critKappa_mem_Icc_sharp`,
  `Papers.arxiv_2408_02352.critKappa_mem_Icc_spectral`,
  `Papers.arxiv_2408_02352.critKappa_mem_Icc_edgeConnectivity`.
- Lemma 4 (unlabelled in TeX, lines 23–25):
  `Papers.arxiv_2408_02352.tendsto_bifurcation_interval_bounded_of_linear_edgeConnectivity`.
- Theorem 2 (Behzad–Chartrand edge-cut characterization, lines 29–31):
  `Papers.arxiv_2408_02352.complete_four_edgeConnectivity_ne_one_counterexample`,
  `Papers.arxiv_2408_02352.behzad_chartrand_ge_iff`,
  `Papers.arxiv_2408_02352.behzad_chartrand_eq_iff`.
- Asymptotic path and complete graph examples (lines 33–39):
  `Papers.arxiv_2408_02352.pathGraph_edgeConnectivity_eq_one`,
  `Papers.arxiv_2408_02352.pathGraph_maxCritKappa_tendsto_atTop`,
  `Papers.arxiv_2408_02352.pathGraph_minCritKappa_tendsto`,
  `Papers.arxiv_2408_02352.completeGraph_edgeConnectivity_eq`,
  `Papers.arxiv_2408_02352.completeGraph_critKappa_eq`,
  `Papers.arxiv_2408_02352.completeGraph_critKappa_tendsto_zero`.

From `sections/simulations.tex`:
- Double-well critical coupling formula (lines 9–13):
  `Papers.arxiv_2408_02352.doubleWell_critKappa_eq`.
- Two-node complete graph $K_2$ (line 64):
  `Papers.arxiv_2408_02352.complete_two_doubleWell_critKappa`.
- Three-node complete graph $K_3$ and path graph $P_3$ (line 100):
  `Papers.arxiv_2408_02352.complete_three_doubleWell_critKappa`,
  `Papers.arxiv_2408_02352.mem_spectrum_lapMatrix_pathGraph_three_iff`,
  `Papers.arxiv_2408_02352.pathGraph_three_doubleWell_critKappa`.
-/

@[expose] public section

namespace Papers.arxiv_2408_02352

open Filter
open scoped Topology

/-! ### 1. Critical Bifurcation Parameter and Spectral Enclosure -/

section SpectralEnclosure

private lemma critKappa_eq_mul_inv (c lam : ℝ) :
    critKappa c lam = (-1 / (2 * c)) * lam⁻¹ := by
  rw [critKappa_def]
  ring

private lemma neg_one_div_two_mul_pos {c : ℝ} (hc : c < 0) : 0 < -1 / (2 * c) :=
  div_pos_of_neg_of_neg (by norm_num) (by linarith)

private lemma mem_Icc_algebraicConnectivity_maxLapEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {lam : ℝ}
    (hlam : lam ∈ spectrum ℝ (Γ.lapMatrix ℝ)) (hlam_ne : lam ≠ 0) :
    Γ.algebraicConnectivity ≤ lam ∧ lam ≤ Γ.maxLapEigenvalue := by
  let hH := Γ.isHermitian_lapMatrix ℝ
  rw [hH.spectrum_real_eq_range_eigenvalues] at hlam
  obtain ⟨i, rfl⟩ := hlam
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let k : Fin (Fintype.card V) := (e.symm i).rev
  have hk_eq : Γ.ascLapEigenvalue k = hH.eigenvalues i := by
    rw [Γ.ascLapEigenvalue_apply]
    simp [k, Matrix.IsHermitian.eigenvalues, e]
  have hk_ne_zero : k.val ≠ 0 := by
    intro hk0
    have hk_eq0 : k = ⟨0, Fintype.card_pos⟩ := Fin.ext hk0
    rw [hk_eq0, Γ.ascLapEigenvalue_zero] at hk_eq
    exact hlam_ne hk_eq.symm
  have h1_le : (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card V)) ≤ k := by
    change 1 ≤ k.val
    omega
  have hk_le : k ≤ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by
    change k.val ≤ Fintype.card V - 1
    exact Nat.le_sub_one_of_lt k.isLt
  constructor
  · rw [← hk_eq, ← Γ.ascLapEigenvalue_one_eq_algebraicConnectivity]
    exact Γ.ascLapEigenvalue_mono h1_le
  · rw [← hk_eq, ← Γ.ascLapEigenvalue_last_eq_maxLapEigenvalue]
    exact Γ.ascLapEigenvalue_mono hk_le

/-- Errata counterexample to the stated right endpoint of the bifurcation interval: on the
connected $5$-vertex path graph $P_5$ ($N = 5$, $\kappa' = 1$), for every $c < 0$ the critical
value at the algebraic connectivity strictly exceeds $-\frac{1}{2c} \cdot \frac{5}{2 \cdot 1}$. -/
theorem pathGraph_five_critKappa_gt_paper_endpoint {c : ℝ} (hc : c < 0) :
    -1 / (2 * c) * ((5 : ℝ) / (2 * 1)) <
      critKappa c (SimpleGraph.pathGraph 5).algebraicConnectivity := by
  have hlt := SimpleGraph.pathGraph_five_algebraicConnectivity_lt_two_div_card
  rw [SimpleGraph.edgeConnectivity_pathGraph_five] at hlt
  have hlt' : (SimpleGraph.pathGraph 5).algebraicConnectivity < 2 / 5 := by
    simpa using hlt
  have hpos : 0 < (SimpleGraph.pathGraph 5).algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected (SimpleGraph.pathGraph 5)).mpr
      (SimpleGraph.connected_pathGraph.mpr (by decide))
  have hinv : (5 : ℝ) / (2 * 1) < ((SimpleGraph.pathGraph 5).algebraicConnectivity)⁻¹ := by
    have h := (inv_lt_inv₀ (by norm_num : (0 : ℝ) < 2 / 5) hpos).mpr hlt'
    linarith [show ((2 / 5 : ℝ))⁻¹ = (5 : ℝ) / (2 * 1) by norm_num]
  rw [critKappa_eq_mul_inv]
  exact mul_lt_mul_of_pos_left hinv (neg_one_div_two_mul_pos hc)

/-- Errata counterexample showing that for every $c < 0$, the critical bifurcation value of $P_5$
at its algebraic connectivity does not belong to the paper's stated interval
$-\frac{1}{2c} \cdot [\frac{1}{5}, \frac{5}{2 \cdot 1}]$. -/
theorem pathGraph_five_critKappa_not_mem_paper_interval {c : ℝ} (hc : c < 0) :
    critKappa c (SimpleGraph.pathGraph 5).algebraicConnectivity ∉
      Set.Icc (-1 / (2 * c) * (1 / (5 : ℝ))) (-1 / (2 * c) * ((5 : ℝ) / (2 * 1))) := by
  intro hmem
  exact not_lt_of_ge hmem.2 (pathGraph_five_critKappa_gt_paper_endpoint hc)

/-- Specialization of the $P_5$ counterexample to `doubleWellInteraction` ($c_{10} = -1$):
$\kappa^{\mathrm{crit}}(-1, a(P_5)) > 5/4$. -/
theorem pathGraph_five_doubleWell_critKappa_gt :
    (5 / 4 : ℝ) <
      critKappa doubleWellInteraction.c10 (SimpleGraph.pathGraph 5).algebraicConnectivity := by
  have h := pathGraph_five_critKappa_gt_paper_endpoint
    (c := doubleWellInteraction.c10) (by rw [doubleWellInteraction_c10]; norm_num)
  rw [doubleWellInteraction_c10] at h ⊢
  linarith [show -1 / (2 * (-1 : ℝ)) * ((5 : ℝ) / (2 * 1)) = 5 / 4 by norm_num]

/-- Sharp spectral enclosure of critical bifurcation values: for a connected finite nontrivial
simple graph $\Gamma$, $c < 0$, and any nonzero Laplacian eigenvalue $\lambda$,
$\kappa^{\mathrm{crit}}(c, \lambda) \in
[-1 / (2 c \lambda_{\max}),\, -1 / (2 c a(\Gamma))]$, with left endpoint at least
$-1 / (2 c |V|)$. -/
theorem critKappa_mem_Icc_sharp {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (hconn : Γ.Connected) {c lam : ℝ} (hc : c < 0)
    (hlam : lam ∈ spectrum ℝ (Γ.lapMatrix ℝ)) (hlam_ne : lam ≠ 0) :
    critKappa c lam ∈
      Set.Icc (-1 / (2 * c * Γ.maxLapEigenvalue)) (-1 / (2 * c * Γ.algebraicConnectivity)) ∧
      -1 / (2 * c * (Fintype.card V : ℝ)) ≤ -1 / (2 * c * Γ.maxLapEigenvalue) := by
  have ⟨hlo, hhi⟩ := mem_Icc_algebraicConnectivity_maxLapEigenvalue Γ hlam hlam_ne
  have ha_pos : 0 < Γ.algebraicConnectivity :=
    (SimpleGraph.algebraicConnectivity_pos_iff_connected Γ).mpr hconn
  have hlam_pos : 0 < lam := lt_of_lt_of_le ha_pos hlo
  have hmax_pos : 0 < Γ.maxLapEigenvalue := lt_of_lt_of_le hlam_pos hhi
  have hmax_le : Γ.maxLapEigenvalue ≤ (Fintype.card V : ℝ) := Γ.maxLapEigenvalue_le_card
  have hc_pos : 0 < -1 / (2 * c) := neg_one_div_two_mul_pos hc
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [critKappa_eq_mul_inv, show -1 / (2 * c * Γ.maxLapEigenvalue) =
      (-1 / (2 * c)) * (Γ.maxLapEigenvalue)⁻¹ by ring]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hmax_pos hlam_pos).mpr hhi) hc_pos.le
  · rw [critKappa_eq_mul_inv, show -1 / (2 * c * Γ.algebraicConnectivity) =
      (-1 / (2 * c)) * (Γ.algebraicConnectivity)⁻¹ by ring]
    exact mul_le_mul_of_nonneg_left ((inv_le_inv₀ hlam_pos ha_pos).mpr hlo) hc_pos.le
  · rw [show -1 / (2 * c * (Fintype.card V : ℝ)) = (-1 / (2 * c)) * (Fintype.card V : ℝ)⁻¹ by ring,
      show -1 / (2 * c * Γ.maxLapEigenvalue) = (-1 / (2 * c)) * (Γ.maxLapEigenvalue)⁻¹ by ring]
    exact mul_le_mul_of_nonneg_left
      ((inv_le_inv₀ (Nat.cast_pos.mpr Fintype.card_pos) hmax_pos).mpr hmax_le) hc_pos.le

/-- Exact spectral enclosure of critical bifurcation values: for a connected finite nontrivial
simple graph $\Gamma$, $c < 0$, and any nonzero Laplacian eigenvalue $\lambda$,
$\kappa^{\mathrm{crit}}(c, \lambda) \in [-1 / (2 c |V|),\, -1 / (2 c a(\Gamma))]$. -/
theorem critKappa_mem_Icc_spectral {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (hconn : Γ.Connected) {c lam : ℝ} (hc : c < 0)
    (hlam : lam ∈ spectrum ℝ (Γ.lapMatrix ℝ)) (hlam_ne : lam ≠ 0) :
    critKappa c lam ∈
      Set.Icc (-1 / (2 * c * (Fintype.card V : ℝ))) (-1 / (2 * c * Γ.algebraicConnectivity)) := by
  have ⟨hmem, hleft⟩ := critKappa_mem_Icc_sharp Γ hconn hc hlam hlam_ne
  exact ⟨hleft.trans hmem.1, hmem.2⟩

/-- Repaired universal edge-connectivity enclosure of critical bifurcation values: for a connected
finite nontrivial simple graph $\Gamma$, $c < 0$, and any nonzero Laplacian eigenvalue $\lambda$,
$\kappa^{\mathrm{crit}}(c, \lambda) \in
[-1 / (2 c |V|),\, -\frac{1}{2c} \cdot 36 (|V| / \kappa')^3]$. -/
theorem critKappa_mem_Icc_edgeConnectivity {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] (hconn : Γ.Connected) {c lam : ℝ} (hc : c < 0)
    (hlam : lam ∈ spectrum ℝ (Γ.lapMatrix ℝ)) (hlam_ne : lam ≠ 0) :
    critKappa c lam ∈
      Set.Icc (-1 / (2 * c * (Fintype.card V : ℝ)))
        (-1 / (2 * c) * (36 * ((Fintype.card V : ℝ) / (Γ.edgeConnectivity.toNat : ℝ)) ^ 3)) := by
  have hspec := critKappa_mem_Icc_spectral Γ hconn hc hlam hlam_ne
  refine ⟨hspec.1, hspec.2.trans ?_⟩
  have h1_le_ec : (1 : ℕ∞) ≤ Γ.edgeConnectivity :=
    SimpleGraph.isEdgeConnected_iff_le_edgeConnectivity.mp
      (SimpleGraph.isEdgeConnected_one.mpr hconn.preconnected)
  have h1_le_toNat : 1 ≤ Γ.edgeConnectivity.toNat := by
    have hcoe : (1 : ℕ∞) ≤ (Γ.edgeConnectivity.toNat : ℕ∞) := by
      rwa [SimpleGraph.coe_toNat_edgeConnectivity Γ]
    exact Nat.cast_le.mp hcoe
  have hk_pos : (0 : ℝ) < (Γ.edgeConnectivity.toNat : ℝ) := Nat.cast_pos.mpr h1_le_toNat
  have hN_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcube_pos :
      (0 : ℝ) < ((Γ.edgeConnectivity.toNat : ℝ) / (Fintype.card V : ℝ)) ^ 3 / 36 := by
    positivity
  have ha_ge : ((Γ.edgeConnectivity.toNat : ℝ) / (Fintype.card V : ℝ)) ^ 3 / 36 ≤
      Γ.algebraicConnectivity := SimpleGraph.algebraicConnectivity_ge_cube_ratio_edgeConnectivity Γ
  have ha_pos : 0 < Γ.algebraicConnectivity := lt_of_lt_of_le hcube_pos ha_ge
  have hinv : (Γ.algebraicConnectivity)⁻¹ ≤
      36 * ((Fintype.card V : ℝ) / (Γ.edgeConnectivity.toNat : ℝ)) ^ 3 := by
    have h := (inv_le_inv₀ ha_pos hcube_pos).mpr ha_ge
    have hid : (((Γ.edgeConnectivity.toNat : ℝ) / (Fintype.card V : ℝ)) ^ 3 / 36)⁻¹ =
        36 * ((Fintype.card V : ℝ) / (Γ.edgeConnectivity.toNat : ℝ)) ^ 3 := by
      field_simp
    rwa [hid] at h
  rw [show -1 / (2 * c * Γ.algebraicConnectivity) =
    (-1 / (2 * c)) * (Γ.algebraicConnectivity)⁻¹ by ring]
  exact mul_le_mul_of_nonneg_left hinv (neg_one_div_two_mul_pos hc).le

end SpectralEnclosure

/-! ### 2. Linear Edge-Connectivity Boundedness in the Large-Graph Limit -/

section LinearEdgeConnectivity

/-- If a sequence of finite nontrivial simple graphs $\Gamma_n$ has linearly growing
edge-connectivity $\alpha |V_n| \le k_n$ with $\alpha > 0$ and $|V_n| \to \infty$, then for every
$c < 0$: (a) all nonzero critical bifurcation values lie in the uniform finite interval
$[0,\, -\frac{1}{2c} \cdot \frac{36}{\alpha^3}]$ independent of $n$, and (b) the lower spectral
enclosure endpoint $-1 / (2 c |V_n|)$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_bifurcation_interval_bounded_of_linear_edgeConnectivity
    (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nontrivial (V n)]
    (Γ : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (Γ n).Adj]
    {c α : ℝ} (hc : c < 0) (hα : 0 < α) {k : ℕ → ℕ}
    (hconn : ∀ n, (Γ n).IsEdgeConnected (k n))
    (hlin : ∀ n, α * (Fintype.card (V n) : ℝ) ≤ (k n : ℝ))
    (hcard : Tendsto (fun n ↦ (Fintype.card (V n) : ℝ)) atTop atTop) :
    (∀ n, ∀ lam ∈ spectrum ℝ ((Γ n).lapMatrix ℝ), lam ≠ 0 →
      critKappa c lam ∈ Set.Icc (0 : ℝ) (-1 / (2 * c) * (36 / α ^ 3))) ∧
      Tendsto (fun n ↦ -1 / (2 * c * (Fintype.card (V n) : ℝ))) atTop (nhds 0) := by
  have hc_pos : 0 < -1 / (2 * c) := neg_one_div_two_mul_pos hc
  constructor
  · intro n lam hlam hlam_ne
    have hgap : α ^ 3 / 36 ≤ (Γ n).algebraicConnectivity :=
      SimpleGraph.algebraicConnectivity_ge_of_edgeConnectivity_linear (Γ n) (hlin n) (hconn n)
    have hlo : (Γ n).algebraicConnectivity ≤ lam :=
      (mem_Icc_algebraicConnectivity_maxLapEigenvalue (Γ n) hlam hlam_ne).1
    have hcube_pos : 0 < α ^ 3 / 36 := by positivity
    have hlam_pos : 0 < lam := lt_of_lt_of_le hcube_pos (hgap.trans hlo)
    rw [critKappa_eq_mul_inv]
    constructor
    · exact mul_nonneg hc_pos.le (inv_nonneg.mpr hlam_pos.le)
    · have hinv : lam⁻¹ ≤ 36 / α ^ 3 := by
        have h := (inv_le_inv₀ hlam_pos hcube_pos).mpr (hgap.trans hlo)
        have hid : (α ^ 3 / 36)⁻¹ = 36 / α ^ 3 := by field_simp
        rwa [hid] at h
      exact mul_le_mul_of_nonneg_left hinv hc_pos.le
  · have hlim : Tendsto (fun n ↦ (-1 / (2 * c)) / (Fintype.card (V n) : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hcard
    refine hlim.congr fun n ↦ ?_
    ring

end LinearEdgeConnectivity

/-! ### 3. Behzad–Chartrand Edge-Connectivity Cut Characterization -/

section BehzadChartrand

/-- Errata counterexample showing that the absence of cuts of size $< M$ does not imply
$\kappa' = M$: in $K_4$ with $M = 1$, every proper nonempty vertex subset has edge boundary of size
at least $1$, yet $\kappa'(K_4) = 3 \ne 1$. -/
theorem complete_four_edgeConnectivity_ne_one_counterexample :
    (∀ S : Finset (Fin 4), S.Nonempty → Sᶜ.Nonempty →
      1 ≤ ((⊤ : SimpleGraph (Fin 4)).edgeBoundaryFinset S).card) ∧
      (⊤ : SimpleGraph (Fin 4)).edgeConnectivity = 3 ∧
      (⊤ : SimpleGraph (Fin 4)).edgeConnectivity ≠ 1 := by
  have hec : (⊤ : SimpleGraph (Fin 4)).edgeConnectivity = 3 := by
    simpa using SimpleGraph.edgeConnectivity_top (V := Fin 4)
  refine ⟨?_, hec, by rw [hec]; decide⟩
  refine SimpleGraph.le_edgeConnectivity_iff_forall_card_edgeBoundaryFinset.mp ?_
  rw [hec]
  decide

/-- Repaired Behzad–Chartrand lower-bound characterization: a finite simple graph $\Gamma$ has
edge-connectivity $\kappa'(\Gamma) \ge M$ if and only if there is no nonempty proper vertex subset
with edge boundary of size strictly less than $M$. -/
theorem behzad_chartrand_ge_iff {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (M : ℕ) :
    (M : ℕ∞) ≤ Γ.edgeConnectivity ↔
      ¬ ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ (Γ.edgeBoundaryFinset S).card < M := by
  rw [SimpleGraph.le_edgeConnectivity_iff_forall_card_edgeBoundaryFinset]
  push Not
  rfl

/-- Repaired Behzad–Chartrand exact characterization: a finite simple graph $\Gamma$ has
edge-connectivity $\kappa'(\Gamma) = M$ if and only if no nonempty proper vertex subset has edge
boundary of size $< M$ and some nonempty proper vertex subset has edge boundary of size exactly
$M$. -/
theorem behzad_chartrand_eq_iff {V : Type*} [Fintype V] [DecidableEq V] (Γ : SimpleGraph V)
    [DecidableRel Γ.Adj] (M : ℕ) :
    Γ.edgeConnectivity = (M : ℕ∞) ↔
      (¬ ∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ (Γ.edgeBoundaryFinset S).card < M) ∧
        (∃ S : Finset V, S.Nonempty ∧ Sᶜ.Nonempty ∧ (Γ.edgeBoundaryFinset S).card = M) := by
  rw [SimpleGraph.edgeConnectivity_eq_iff]
  push Not
  rfl

end BehzadChartrand

/-! ### 4. Asymptotic Examples: Path Graphs $P_N$ and Complete Graphs $K_N$ -/

section AsymptoticExamples

/-- Every path graph $P_N$ with $N \ge 2$ has edge-connectivity $\kappa'(P_N) = 1$. -/
theorem pathGraph_edgeConnectivity_eq_one {N : ℕ} (hN : 2 ≤ N) :
    (SimpleGraph.pathGraph N).edgeConnectivity = 1 :=
  SimpleGraph.edgeConnectivity_pathGraph hN

/-- For path graphs $P_N$ and any $c < 0$, the largest critical bifurcation value
$\kappa^{\mathrm{crit}}(c, a(P_N))$ diverges to $+\infty$ as $N \to \infty$. -/
theorem pathGraph_maxCritKappa_tendsto_atTop {c : ℝ} (hc : c < 0) :
    Tendsto (fun N ↦ critKappa c (SimpleGraph.pathGraph N).algebraicConnectivity)
      atTop atTop := by
  have hpi_div : Tendsto (fun N : ℕ ↦ Real.pi / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcos : Tendsto (fun N : ℕ ↦ 2 - 2 * Real.cos (Real.pi / (N : ℝ))) atTop (nhds 0) := by
    have h1 := ((Real.continuous_cos.tendsto 0).comp hpi_div).const_mul (2 : ℝ)
    have h2 : Tendsto (fun N : ℕ ↦ (2 : ℝ) - 2 * Real.cos (Real.pi / (N : ℝ))) atTop
        (nhds ((2 : ℝ) - 2 * Real.cos 0)) := tendsto_const_nhds.sub h1
    simpa [Real.cos_zero] using h2
  have ha_zero :
      Tendsto (fun N ↦ (SimpleGraph.pathGraph N).algebraicConnectivity) atTop (nhds 0) := by
    refine hcos.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    exact (SimpleGraph.algebraicConnectivity_pathGraph_eq_two_sub_two_cos hN).symm
  have ha_pos : ∀ᶠ N in atTop, (0 : ℝ) < (SimpleGraph.pathGraph N).algebraicConnectivity := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
    exact (SimpleGraph.algebraicConnectivity_pos_iff_connected (SimpleGraph.pathGraph N)).mpr
      (SimpleGraph.connected_pathGraph.mpr (by omega))
  have ha_nhdsGT : Tendsto (fun N ↦ (SimpleGraph.pathGraph N).algebraicConnectivity) atTop
      (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha_zero ha_pos
  have hinv : Tendsto (fun N ↦ ((SimpleGraph.pathGraph N).algebraicConnectivity)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp ha_nhdsGT
  have hmul := hinv.const_mul_atTop (neg_one_div_two_mul_pos hc)
  refine hmul.congr fun N ↦ (critKappa_eq_mul_inv c _).symm

/-- For path graphs $P_N$ and any $c < 0$, the smallest critical bifurcation value
$\kappa^{\mathrm{crit}}(c, \lambda_{\max}(P_N))$ converges to $-1 / (8 c)$ as $N \to \infty$. -/
theorem pathGraph_minCritKappa_tendsto {c : ℝ} (hc : c < 0) :
    Tendsto (fun N ↦ critKappa c (SimpleGraph.pathGraph N).maxLapEigenvalue)
      atTop (nhds (-1 / (8 * c))) := by
  have hpi_div : Tendsto (fun N : ℕ ↦ Real.pi / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hmax : Tendsto (fun N ↦ (SimpleGraph.pathGraph N).maxLapEigenvalue) atTop (nhds 4) := by
    have hcos : Tendsto (fun N : ℕ ↦ 2 + 2 * Real.cos (Real.pi / (N : ℝ))) atTop (nhds 4) := by
      have h1 := ((Real.continuous_cos.tendsto 0).comp hpi_div).const_mul (2 : ℝ)
      have h2 : Tendsto (fun N : ℕ ↦ (2 : ℝ) + 2 * Real.cos (Real.pi / (N : ℝ))) atTop
          (nhds ((2 : ℝ) + 2 * Real.cos 0)) := tendsto_const_nhds.add h1
      rw [Real.cos_zero, show (2 : ℝ) + 2 * 1 = 4 by norm_num] at h2
      exact h2
    refine hcos.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    rw [SimpleGraph.maxLapEigenvalue_pathGraph hN]
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hN
    have harg : Real.pi * ((N - 1 : ℕ) : ℝ) / (N : ℝ) = Real.pi - Real.pi / (N : ℝ) := by
      rw [hsub]
      field_simp
    rw [harg, Real.cos_pi_sub]
    ring
  have hden : Tendsto (fun N ↦ 2 * c * (SimpleGraph.pathGraph N).maxLapEigenvalue) atTop
      (nhds (8 * c)) := by
    simpa [show 2 * c * 4 = 8 * c by ring] using hmax.const_mul (2 * c)
  have h8c_ne : 8 * c ≠ 0 := by linarith
  have hdiv := tendsto_const_nhds (x := (-1 : ℝ)).div hden h8c_ne
  exact hdiv.congr fun N ↦ (critKappa_def c _).symm

/-- Every complete graph $K_N$ with $N \ge 2$ has edge-connectivity $\kappa'(K_N) = N - 1$. -/
theorem completeGraph_edgeConnectivity_eq {N : ℕ} (hN : 2 ≤ N) :
    (⊤ : SimpleGraph (Fin N)).edgeConnectivity = (N - 1 : ℕ) := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  simpa using SimpleGraph.edgeConnectivity_top (V := Fin N)

/-- For every complete graph $K_N$ ($N \ge 2$) and $c \in \mathbb{R}$, every nonzero Laplacian
eigenvalue yields the identical critical bifurcation value
$\kappa^{\mathrm{crit}}(c, \lambda) = -1 / (2 c N)$. -/
theorem completeGraph_critKappa_eq {N : ℕ} (hN : 2 ≤ N) (c : ℝ) {lam : ℝ}
    (hlam : lam ∈ spectrum ℝ ((⊤ : SimpleGraph (Fin N)).lapMatrix ℝ)) (hlam_ne : lam ≠ 0) :
    critKappa c lam = -1 / (2 * c * (N : ℝ)) := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.mpr hN
  have hmem := (SimpleGraph.mem_spectrum_lapMatrix_top_iff (V := Fin N) lam).mp hlam
  have hlam_eq : lam = (N : ℝ) := by
    simpa using hmem.resolve_left hlam_ne
  rw [hlam_eq, critKappa_def]

/-- For complete graphs $K_N$ and any $c \in \mathbb{R}$, the common critical bifurcation value
$-1 / (2 c N)$ converges to $0$ as $N \to \infty$. -/
theorem completeGraph_critKappa_tendsto_zero (c : ℝ) :
    Tendsto (fun N : ℕ ↦ -1 / (2 * c * (N : ℝ))) atTop (nhds 0) := by
  have hlim : Tendsto (fun N : ℕ ↦ (-1 / (2 * c)) / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine hlim.congr fun N ↦ ?_
  ring

end AsymptoticExamples

/-! ### 5. Analytic Examples with the Double-Well Interaction -/

section ConcreteExamples

/-- For the double-well interaction $G(x, y) = \frac{1}{4} - x^2 + x^4$ ($c_{10} = -1$), the
critical bifurcation value simplifies to $\kappa^{\mathrm{crit}} = 1 / (2 \lambda)$. -/
theorem doubleWell_critKappa_eq (lam : ℝ) :
    critKappa doubleWellInteraction.c10 lam = 1 / (2 * lam) := by
  rw [critKappa_def, doubleWellInteraction_c10]
  have h : 2 * (-1 : ℝ) * lam = -(2 * lam) := by ring
  rw [h, neg_div_neg_eq]

/-- Two-node complete graph $K_2$ with double-well interaction: the unique nonzero Laplacian
eigenvalue is $2$, giving the unique critical bifurcation value $\kappa^{\mathrm{crit}} = 1/4$. -/
theorem complete_two_doubleWell_critKappa :
    (2 : ℝ) ∈ spectrum ℝ ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ) ∧
      (∀ lam ∈ spectrum ℝ ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ), lam ≠ 0 →
        lam = 2 ∧ critKappa doubleWellInteraction.c10 lam = 1 / 4) ∧
      critKappa doubleWellInteraction.c10 2 = 1 / 4 := by
  have h2_mem : (2 : ℝ) ∈ spectrum ℝ ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ) := by
    rw [SimpleGraph.mem_spectrum_lapMatrix_top_iff]
    right; simp
  have hval : critKappa doubleWellInteraction.c10 2 = 1 / 4 := by
    rw [doubleWell_critKappa_eq]; norm_num
  refine ⟨h2_mem, ?_, hval⟩
  intro lam hlam hlam_ne
  have hlam_eq : lam = 2 := by
    simpa using ((SimpleGraph.mem_spectrum_lapMatrix_top_iff (V := Fin 2) lam).mp hlam).resolve_left
      hlam_ne
  exact ⟨hlam_eq, hlam_eq ▸ hval⟩

/-- Three-node complete graph $K_3$ with double-well interaction: the unique nonzero Laplacian
eigenvalue is $3$, giving the unique critical bifurcation value $\kappa^{\mathrm{crit}} = 1/6$. -/
theorem complete_three_doubleWell_critKappa :
    (3 : ℝ) ∈ spectrum ℝ ((⊤ : SimpleGraph (Fin 3)).lapMatrix ℝ) ∧
      (∀ lam ∈ spectrum ℝ ((⊤ : SimpleGraph (Fin 3)).lapMatrix ℝ), lam ≠ 0 →
        lam = 3 ∧ critKappa doubleWellInteraction.c10 lam = 1 / 6) ∧
      critKappa doubleWellInteraction.c10 3 = 1 / 6 := by
  have h3_mem : (3 : ℝ) ∈ spectrum ℝ ((⊤ : SimpleGraph (Fin 3)).lapMatrix ℝ) := by
    rw [SimpleGraph.mem_spectrum_lapMatrix_top_iff]
    right; simp
  have hval : critKappa doubleWellInteraction.c10 3 = 1 / 6 := by
    rw [doubleWell_critKappa_eq]; norm_num
  refine ⟨h3_mem, ?_, hval⟩
  intro lam hlam hlam_ne
  have hlam_eq : lam = 3 := by
    simpa using ((SimpleGraph.mem_spectrum_lapMatrix_top_iff (V := Fin 3) lam).mp hlam).resolve_left
      hlam_ne
  exact ⟨hlam_eq, hlam_eq ▸ hval⟩

/-- Complete real Laplacian spectrum of the $3$-vertex path graph $P_3$: its eigenvalues are
precisely $0$, $1$, and $3$. -/
theorem mem_spectrum_lapMatrix_pathGraph_three_iff (lam : ℝ) :
    lam ∈ spectrum ℝ ((SimpleGraph.pathGraph 3).lapMatrix ℝ) ↔ lam = 0 ∨ lam = 1 ∨ lam = 3 := by
  rw [SimpleGraph.mem_spectrum_lapMatrix_pathGraph_iff]
  have h0 : 2 - 2 * Real.cos (Real.pi * ((0 : Fin 3) : ℝ) / (3 : ℝ)) = 0 := by
    simp [Real.cos_zero]
  have h1 : 2 - 2 * Real.cos (Real.pi * ((1 : Fin 3) : ℝ) / (3 : ℝ)) = 1 := by
    norm_num [Real.cos_pi_div_three]
  have h2 : 2 - 2 * Real.cos (Real.pi * ((2 : Fin 3) : ℝ) / (3 : ℝ)) = 3 := by
    have harg : Real.pi * ((2 : Fin 3) : ℝ) / (3 : ℝ) = Real.pi - Real.pi / 3 := by
      norm_num; ring
    rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr h2)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, h0.symm⟩
    · exact ⟨1, h1.symm⟩
    · exact ⟨2, h2.symm⟩

/-- Three-node path graph $P_3$ with double-well interaction: the nonzero Laplacian eigenvalues are
precisely $1$ and $3$, giving the two distinct critical bifurcation values
$\kappa^{\mathrm{crit}} = 1/2$ and $\kappa^{\mathrm{crit}} = 1/6$. -/
theorem pathGraph_three_doubleWell_critKappa :
    (1 : ℝ) ∈ spectrum ℝ ((SimpleGraph.pathGraph 3).lapMatrix ℝ) ∧
      (3 : ℝ) ∈ spectrum ℝ ((SimpleGraph.pathGraph 3).lapMatrix ℝ) ∧
      (∀ lam ∈ spectrum ℝ ((SimpleGraph.pathGraph 3).lapMatrix ℝ), lam ≠ 0 →
        (lam = 1 ∨ lam = 3) ∧
          (critKappa doubleWellInteraction.c10 lam = 1 / 2 ∨
            critKappa doubleWellInteraction.c10 lam = 1 / 6)) ∧
      critKappa doubleWellInteraction.c10 1 = 1 / 2 ∧
      critKappa doubleWellInteraction.c10 3 = 1 / 6 := by
  have h1_mem : (1 : ℝ) ∈ spectrum ℝ ((SimpleGraph.pathGraph 3).lapMatrix ℝ) := by
    rw [mem_spectrum_lapMatrix_pathGraph_three_iff]; right; left; rfl
  have h3_mem : (3 : ℝ) ∈ spectrum ℝ ((SimpleGraph.pathGraph 3).lapMatrix ℝ) := by
    rw [mem_spectrum_lapMatrix_pathGraph_three_iff]; right; right; rfl
  have hval1 : critKappa doubleWellInteraction.c10 1 = 1 / 2 := by
    rw [doubleWell_critKappa_eq]; norm_num
  have hval3 : critKappa doubleWellInteraction.c10 3 = 1 / 6 := by
    rw [doubleWell_critKappa_eq]; norm_num
  refine ⟨h1_mem, h3_mem, ?_, hval1, hval3⟩
  intro lam hlam hlam_ne
  rw [mem_spectrum_lapMatrix_pathGraph_three_iff] at hlam
  rcases hlam with rfl | rfl | rfl
  · exact False.elim (hlam_ne rfl)
  · exact ⟨Or.inl rfl, Or.inl hval1⟩
  · exact ⟨Or.inr rfl, Or.inr hval3⟩

end ConcreteExamples

end Papers.arxiv_2408_02352
