module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Nascimento, R. Sanchis, D. Ungaretti,
   "Percolation with random one-dimensional reinforcements", arXiv:2406.08614,
   https://arxiv.org/abs/2406.08614, DOI: https://doi.org/10.1016/j.spa.2025.104704. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2406_08614.Defs
public import Papers.arxiv_2406_08614.StackCones
public import Papers.arxiv_2406_08614.StackExploration
public import Papers.arxiv_2406_08614.StackSymmetry
import PaperLib.Probability.Percolation.CorrelationInequality
import PaperLib.Probability.Percolation.PhaseDichotomy
import PaperLib.Probability.Percolation.QuasiTransitiveSharpness
import PaperLib.Probability.Percolation.SubcriticalDecay
/-!
# The Stack Model: Theorem 2 and Growth Corollaries (`arxiv-2406.08614`, Sections 2 & 4)
Formalization of finite-cylinder blockade persistence, Theorem 2,
critical-curve invariance, exponential and polynomial ball-growth corollaries (lines 422–423), and
concrete `[Nontrivial]` witnesses of A. Nascimento, R. Sanchis, and D. Ungaretti,
*Percolation with random one-dimensional reinforcements*
(`main.tex`, lines 361–424 and 633–811).
## Main declarations
- `inhomBondTheta_cylinder_eq_zero`: quenched non-percolation on deterministic finite cylinders
  `F ×ˢ Set.univ` for all `p < p_c(G □ hasse ℤ)` and `q < 1`.
- `inhomBondTheta_stack_eq_zero_ae_of_integrable_log_ball`,
  `inhomBondTheta_stack_eq_zero_forall_ae_of_integrable_log_ball`: Theorem 2,
  `θ^{R(Λ)}(p, q) = 0` almost surely under `E[log |B_G(X)|] < ∞`.
- `bondCritProb_le_inhomCritProbCurve_stack_ae_of_integrable_log_ball`,
  `inhomCritProbCurve_stack_eq_bondCritProb_ae_of_integrable_log_ball`: critical-curve invariance.
- `inhomBondTheta_stack_eq_zero_ae_of_integrable`,
  `inhomBondTheta_stack_eq_zero_ae_of_poly_growth`: exponential-growth (`E[X] < ∞`) and
  polynomial-growth (`E[log X] < ∞`) corollaries.
- `exists_nontrivial_stack_subcritical_witness`,
  `exists_nontrivial_stack_heavy_tail_witness`: non-vacuity and heavy-tailed St. Petersburg
  witnesses on `hasse ℤ □ hasse ℤ`.
## Source correspondence
- `main.tex`: `\label{teo:stack}` (lines 408–423 and 733–810):
  `inhomBondTheta_stack_eq_zero_ae_of_integrable_log_ball`,
  `inhomBondTheta_stack_eq_zero_forall_ae_of_integrable_log_ball`,
  `inhomCritProbCurve_stack_eq_bondCritProb_ae_of_integrable_log_ball`,
  `inhomBondTheta_stack_eq_zero_ae_of_integrable`,
  `inhomBondTheta_stack_eq_zero_ae_of_poly_growth`.
## Formalization notes
- Line 638 (`\label{lema:stackAk}` / `\label{teo:stack}`): the proof assumes $X$ is unbounded,
  whereas `\label{teo:stack}` only assumes $E \log |B_G(X)| < \infty$ (permitting bounded $X$).
  Bounded $X$ is handled without extra hypotheses via `inhomBondTheta_cylinder_eq_zero`.
- Line 215 / `\label{eq:pcqcurve}`: for `StackRegion`, `(o, 0)` lies in `B_0` (`Λ 0 ≥ 1`), so
  `θ^{R(Λ)}(p, 0) = 0` identically at `q = 0` and `p_c^{R(Λ)}(0) = 1`; the critical-curve
  equality `p_c^{R(Λ)}(q) = p_c(G □ hasse ℤ)` holds on `(p_c, 1)` (with `≥ p_c` for all `q < 1`).
## Formalization Notes
None for Theorem 2 itself; intermediate Section 4 proof-step discrepancies
(`\label{connection}` and `\label{eq:T+}`) are documented with counterexamples and sharp repairs
in `StackCones.lean`, `StackExploration.lean`, and `README.md#formalization-notes`.
-/
@[expose] public section
namespace Papers.arxiv_2406_08614
open MeasureTheory ProbabilityTheory Filter SimpleGraph
open scoped ENNReal Topology
section StackTheorem
/-- **Finite-Cylinder Persistence (`\theta^{F \times \mathbb{Z}}(p, q) = 0`)**: if `G` is
locally finite, connected, and quasi-transitive, `F ⊆ V` is finite, `p < p_c(G □ hasse ℤ)`, and
`q < 1`, then `inhomBondTheta (G □ hasse ℤ) (F ×ˢ Set.univ) p q (o, 0) = 0`. -/
theorem inhomBondTheta_cylinder_eq_zero {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (hconn : G.Connected) (hqt : G.IsQuasiTransitive) (o : V) {F : Set V} (hF : F.Finite)
    {p q : unitInterval} (hp : (p : ℝ) < (G □ hasse ℤ).bondCritProb (o, 0)) (hq : (q : ℝ) < 1) :
    inhomBondTheta (G □ hasse ℤ) (F ×ˢ Set.univ) p q (o, 0) = 0 := by
  classical
  have _ : Countable V := hconn.countable_of_locallyFinite
  have hconn_prod : (G □ hasse ℤ).Connected := hconn.boxProd connected_hasse_int
  have hqt_prod : (G □ hasse ℤ).IsQuasiTransitive := hqt.boxProd isQuasiTransitive_hasse_int
  obtain ⟨c, hc, hdecay⟩ := exists_subcritical_bondTwoPoint_exp_decay_of_isQuasiTransitive
    (G □ hasse ℤ) hconn_prod hqt_prod (o, 0) hp
  obtain ⟨c_G, hc_G, hball⟩ := exists_exp_growth_of_isQuasiTransitive G hqt
  let R₀ : ℕ := hF.toFinset.sup (G.dist o)
  have hF_sub : F ⊆ G.metricBall o R₀ := fun v hv ↦ by
    rw [mem_metricBall_iff, ← (hconn o v).coe_dist_eq_edist]
    exact Nat.cast_le.mpr (Finset.le_sup (f := G.dist o) (hF.mem_toFinset.mpr hv))
  let R_box : Set (V × ℤ) := G.metricBall o R₀ ×ˢ Set.univ
  suffices h0 : inhomBondTheta (G □ hasse ℤ) R_box p q (o, 0) = 0 by
    by_cases hpq : p ≤ q
    · exact le_antisymm ((inhomBondTheta_mono_region (G □ hasse ℤ)
        (Set.prod_mono hF_sub Set.Subset.rfl) hpq (o, 0)).trans_eq h0)
        (by rw [inhomBondTheta_def]; exact measureReal_nonneg)
    · have hqp : q ≤ p := le_of_not_ge hpq
      exact le_antisymm ((inhomBondTheta_mono_q (G □ hasse ℤ) (F ×ˢ Set.univ) p hqp (o, 0)).trans
        (by rw [inhomBondTheta_same]
            exact (SimpleGraph.bondTheta_eq_zero_of_lt_bondCritProb
              (G □ hasse ℤ) hconn_prod hp (o, 0)).le))
        (by rw [inhomBondTheta_def]; exact measureReal_nonneg)
  let Λ₀ : ℤ → ℕ+ := fun _ ↦ 1
  let ψ : ℝ → ℝ := fun y ↦ (R₀ : ℝ) + (c / (2 * c_G)) * max y 0
  have hψ_mono : Monotone ψ := fun _ _ h ↦
    add_le_add le_rfl (mul_le_mul_of_nonneg_left (max_le_max_right 0 h)
      (div_nonneg hc.le (mul_nonneg zero_le_two hc_G.le)))
  have hψ_tend : Tendsto ψ atTop atTop :=
    tendsto_const_nhds.add_atTop
      ((tendsto_atTop_mono (fun y ↦ le_max_left y 0) tendsto_id).const_mul_atTop
        (div_pos hc (mul_pos (by norm_num) hc_G)))
  have hsum : Summable (fun m : ℕ ↦
      ((realMetricBall G o (ψ (((m + 1 : ℕ) : ℝ) + (0 : ℕ)))).ncard : ℝ) *
        Real.exp (-c * ((m + 1 : ℕ) : ℝ))) := by
    have hgeom : Summable (fun m : ℕ ↦
        Real.exp (c_G * (R₀ : ℝ)) * (Real.exp (-(c / 2))) ^ (m + 1)) :=
      ((summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (by linarith))).comp_injective Nat.succ_injective).mul_left _
    refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    have hball_m := hball o (ψ (((m + 1 : ℕ) : ℝ) + (0 : ℕ))) (by
      dsimp [ψ]; exact add_nonneg (Nat.cast_nonneg _)
        (mul_nonneg (div_nonneg hc.le (mul_nonneg (by norm_num) hc_G.le)) (le_max_right _ _)))
    calc ((realMetricBall G o (ψ (((m + 1 : ℕ) : ℝ) + (0 : ℕ)))).ncard : ℝ) *
            Real.exp (-c * ((m + 1 : ℕ) : ℝ))
        ≤ Real.exp (c_G * ψ (((m + 1 : ℕ) : ℝ) + (0 : ℕ))) *
            Real.exp (-c * ((m + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hball_m (Real.exp_pos _).le
      _ = Real.exp (c_G * (R₀ : ℝ)) * (Real.exp (-(c / 2))) ^ (m + 1) := by
          dsimp [ψ]
          rw [Nat.cast_zero, add_zero, max_eq_left (by positivity)]
          simp only [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; field_simp; push_cast; ring
  set S : ℝ := ∑' m : ℕ,
    ((realMetricBall G o (ψ (((m + 1 : ℕ) : ℝ) + (0 : ℕ)))).ncard : ℝ) *
      Real.exp (-c * ((m + 1 : ℕ) : ℝ))
  have htend0 :
      Tendsto (fun l₀ : ℕ ↦ Real.exp (-2 * c * ((l₀ : ℝ) - 1)) * S ^ 2) atTop (nhds 0) := by
    have hlin : Tendsto (fun l₀ : ℕ ↦ -2 * c * ((l₀ : ℝ) - 1)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith)
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [zero_mul, Function.comp_def] using
      (Real.tendsto_exp_atBot.comp hlin).mul_const (S ^ 2)
  obtain ⟨l₀, hl₀_half, hl₀_ge1⟩ :=
    (((tendsto_order.mp htend0).2 (1 / 2) (by norm_num)).and (eventually_ge_atTop 1)).exists
  have hcone_le : ∀ k : ℤ, ((G □ hasse ℤ).bondMeasure p).real
      {ω | ∃ u ∈ stackUpCone G o ψ 0 l₀ Λ₀ k, ∃ w ∈ stackDownCone G o ψ 0 l₀ Λ₀ k,
        ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w} ≤ 1 / 2 := fun k ↦
    (bondMeasure_real_stackCone_conn_le G o hconn hc hdecay hψ_mono hsum hl₀_ge1 Λ₀ k).trans
      hl₀_half.le
  let M_b : ℕ := max R₀ l₀
  have hp1 : (p : ℝ) < 1 := lt_of_lt_of_le hp ((G □ hasse ℤ).bondCritProb_mem_Icc (o, 0)).2
  let qmax : unitInterval := ⟨max (p : ℝ) (q : ℝ), le_max_of_le_left p.2.1, max_le p.2.2 q.2.2⟩
  have hqmax_lt1 : (qmax : ℝ) < 1 := max_lt hp1 hq
  have hq_le_qmax : q ≤ qmax := le_max_right (p : ℝ) (q : ℝ)
  let δ : ℝ := (1 / 2 : ℝ) * (1 - (qmax : ℝ)) ^ stackBoxEdgeCount G o M_b
  have hδ_pos : 0 < δ := mul_pos (by norm_num) (pow_pos (sub_pos.mpr hqmax_lt1) _)
  have hR_le : (R₀ : ℝ) ≤ ψ (((0 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) + 1) := by
    dsimp [ψ]; exact le_add_of_nonneg_right (mul_nonneg
      (div_nonneg hc.le (mul_nonneg zero_le_two hc_G.le)) (le_max_right _ _))
  have hdisconn_all : ∀ (k : ℤ),
      δ ≤ (inhomBondMeasure (G □ hasse ℤ) R_box p q).real
        {ω | ¬ ∃ u ∈ stackUpCone G o ψ 0 l₀ Λ₀ k,
          ∃ w ∈ stackDownCone G o ψ 0 l₀ Λ₀ k,
          ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w} := fun k ↦ by
    let B := box G o (stackCenter Λ₀ k) (R₀ ⊔ l₀ : ℕ)
    let U := stackUpCone G o ψ 0 l₀ Λ₀ k
    let W := stackDownCone G o ψ 0 l₀ Λ₀ k
    have hR : R_box ⊆ B ∪ U ∪ W := by
      rintro ⟨v, z⟩ ⟨hv, _⟩
      by_cases hz_up : stackCenter Λ₀ k + (l₀ : ℤ) ≤ z
      · refine Or.inl (Or.inr ((mem_stackUpCone G o).mpr ⟨0, ?_, by simpa using hz_up⟩))
        exact realMetricBall_mono G hR_le ((realMetricBall_natCast G o R₀).symm ▸ hv)
      · by_cases hz_dn : z ≤ stackCenter Λ₀ k - (l₀ : ℤ)
        · refine Or.inr ((mem_stackDownCone G o).mpr ⟨0, ?_, by simpa using hz_dn⟩)
          exact realMetricBall_mono G hR_le ((realMetricBall_natCast G o R₀).symm ▸ hv)
        · refine Or.inl (Or.inl ((mem_box_natCast G).mpr
            ⟨G.metricBall_mono (le_max_left R₀ l₀) hv, ?_, ?_⟩)) <;>
            · have : l₀ ≤ R₀ ⊔ l₀ := le_max_right _ _; omega
    have hlift := inhomBondMeasure_real_disconn_inter_closed_ge (G □ hasse ℤ) hR
      (disjoint_stackUpCone_stackDownCone G o ψ 0 hl₀_ge1 Λ₀ k)
      (not_adj_stackUpCone_stackDownCone G o ψ 0 hl₀_ge1 Λ₀ k) p qmax
    let E_B : Set (G □ hasse ℤ).edgeSet := {e | ∃ x ∈ e.1, x ∈ B}
    have hEB_fin : E_B.Finite := by
      have h1 : (Subtype.val '' E_B).Finite := by
        refine (finite_incidentEdges_box G o (stackCenter Λ₀ k) (M_b : ℝ)).subset ?_
        rintro _ ⟨⟨e_val, he⟩, hx, rfl⟩; exact ⟨he, hx⟩
      exact h1.of_finite_image Subtype.val_injective.injOn
    have hcard_le : E_B.ncard ≤ stackBoxEdgeCount G o M_b := by
      let E_big : Set (Sym2 (V × ℤ)) :=
        {e ∈ (G □ hasse ℤ).edgeSet | ∃ u ∈ e, u ∈ box G o (stackCenter Λ₀ k) (2 * (M_b : ℝ))}
      let E_zero : Set (Sym2 (V × ℤ)) :=
        {e ∈ (G □ hasse ℤ).edgeSet | ∃ u ∈ e, u ∈ box G o 0 (2 * (M_b : ℝ))}
      have h1 : E_B.ncard ≤ E_big.ncard := by
        rw [← Set.ncard_image_of_injective E_B Subtype.val_injective]
        refine Set.ncard_le_ncard (fun e he ↦ ?_) (finite_incidentEdges_box _ _ _ _)
        rcases he with ⟨⟨e_val, he_mem⟩, ⟨x, hx, hxB⟩, rfl⟩
        exact ⟨he_mem, x, hx, box_mono G (by linarith [Nat.cast_nonneg (α := ℝ) M_b]) hxB⟩
      let φ := verticalShiftIso G (stackCenter Λ₀ k)
      have himg : Sym2.map φ '' E_zero = E_big := by
        ext e; simp only [Set.mem_image, E_zero, E_big, Set.mem_sep_iff]
        constructor
        · rintro ⟨e₀, ⟨he₀, u, hue₀, hubox⟩, rfl⟩
          induction e₀ using Sym2.ind with | _ x y =>
          refine ⟨(G □ hasse ℤ).mem_edgeSet.mpr (φ.map_rel_iff.mpr
            ((G □ hasse ℤ).mem_edgeSet.mp he₀)), φ u, ?_, ?_⟩
          · rcases Sym2.mem_iff.mp hue₀ with rfl | rfl <;> simp
          · have hsh := verticalShiftIso_image_box G (stackCenter Λ₀ k) o 0 (2 * (M_b : ℝ))
            rw [zero_add] at hsh; rw [← hsh]; exact ⟨u, hubox, rfl⟩
        · rintro ⟨he, u, hue, hubox⟩
          induction e using Sym2.ind with | _ x y =>
          refine ⟨s(φ.symm x, φ.symm y), ⟨(G □ hasse ℤ).mem_edgeSet.mpr
            (φ.symm.map_rel_iff.mpr ((G □ hasse ℤ).mem_edgeSet.mp he)), φ.symm u, ?_, ?_⟩, ?_⟩
          · rcases Sym2.mem_iff.mp hue with rfl | rfl <;> simp
          · have hsh := verticalShiftIso_image_box G (-(stackCenter Λ₀ k)) o
              (stackCenter Λ₀ k) (2 * (M_b : ℝ))
            rw [add_neg_cancel] at hsh; rw [← hsh, ← verticalShiftIso_symm]; exact ⟨u, hubox, rfl⟩
          · simp
      rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective φ.injective)] at h1; exact h1
    have hF_ge : (1 - (qmax : ℝ)) ^ stackBoxEdgeCount G o M_b ≤
        (inhomBondMeasure (G □ hasse ℤ) R_box p qmax).real {ω | ∀ e ∈ E_B, ω e = false} :=
      (pow_le_pow_of_le_one (sub_nonneg.mpr qmax.2.2) (sub_le_self 1 qmax.2.1) hcard_le).trans
        (inhomBondMeasure_real_closed_set_ge_of_le (G □ hasse ℤ) R_box (le_max_left _ _) hEB_fin)
    let D : Set ((G □ hasse ℤ).edgeSet → Bool) :=
      {ω | ¬ ∃ u ∈ U, ∃ w ∈ W, ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w}
    have hmD : MeasurableSet D := by
      rw [show D = (⋃ (u : V × ℤ) (_ : u ∈ U) (w : V × ℤ) (_ : w ∈ W),
          (G □ hasse ℤ).bondConnEvent u w)ᶜ by ext ω; simp [D, bondConnEvent_def]]
      exact (MeasurableSet.iUnion fun u ↦ MeasurableSet.iUnion fun _ ↦
        MeasurableSet.iUnion fun w ↦ MeasurableSet.iUnion fun _ ↦
          (G □ hasse ℤ).measurableSet_bondConnEvent u w).compl
    have hD_ge : (1 / 2 : ℝ) ≤ ((G □ hasse ℤ).bondMeasure p).real D := by
      have hc1 := probReal_compl_eq_one_sub (μ := (G □ hasse ℤ).bondMeasure p) hmD
      have hDc : Dᶜ = {ω | ∃ u ∈ U, ∃ w ∈ W, ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w} := by
        ext ω; simp [D]
      have hck := hcone_le k; rw [← hDc] at hck; linarith
    have hqmax_res : δ ≤ (inhomBondMeasure (G □ hasse ℤ) R_box p qmax).real D := by
      calc δ = (1 - (qmax : ℝ)) ^ stackBoxEdgeCount G o M_b * (1 / 2 : ℝ) := by dsimp [δ]; ring
        _ ≤ (inhomBondMeasure (G □ hasse ℤ) R_box p qmax).real {ω | ∀ e ∈ E_B, ω e = false} *
              ((G □ hasse ℤ).bondMeasure p).real D :=
            mul_le_mul hF_ge hD_ge (by norm_num) measureReal_nonneg
        _ ≤ (inhomBondMeasure (G □ hasse ℤ) R_box p qmax).real
              (D ∩ {ω | ∀ e ∈ E_B, ω e = false}) := hlift
        _ ≤ (inhomBondMeasure (G □ hasse ℤ) R_box p qmax).real D :=
            measureReal_mono Set.inter_subset_left
    have hanti : (inhomBondMeasure (G □ hasse ℤ) R_box p qmax).real D ≤
        (inhomBondMeasure (G □ hasse ℤ) R_box p q).real D := by
      have hup : IsUpperSet Dᶜ := fun ω₁ ω₂ hle h₁ ↦ by
        simp only [D, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at h₁ ⊢
        obtain ⟨u, hu, w, hw, ⟨walk⟩⟩ := h₁
        exact ⟨u, hu, w, hw, ⟨walk.mapLe ((G □ hasse ℤ).bondOpenGraph_mono hle)⟩⟩
      have hmono := bernoulliProdMeasure_real_mono_of_isUpperSet
        (inhomBondProfile_le_right (G □ hasse ℤ) R_box p hq_le_qmax) hup hmD.compl
      rw [← inhomBondMeasure_def, ← inhomBondMeasure_def] at hmono
      have hc1 := probReal_compl_eq_one_sub (μ := inhomBondMeasure (G □ hasse ℤ) R_box p qmax)
        hmD.compl
      have hc2 := probReal_compl_eq_one_sub (μ := inhomBondMeasure (G □ hasse ℤ) R_box p q)
        hmD.compl
      simpa using show (inhomBondMeasure (G □ hasse ℤ) R_box p qmax).real Dᶜᶜ ≤
        (inhomBondMeasure (G □ hasse ℤ) R_box p q).real Dᶜᶜ by linarith
    exact hqmax_res.trans hanti
  have hae_pos := ae_exists_stackDownCone_disconn_of_infinite G o hconn hψ_tend hl₀_ge1 Λ₀ R_box
    (good := fun _ ↦ True) (fun M ↦ ⟨M, le_rfl, trivial⟩) hδ_pos (fun k _ ↦ hdisconn_all (k : ℤ))
  have hae_neg := ae_exists_stackUpCone_disconn_of_infinite G o hconn hψ_tend hl₀_ge1 Λ₀ R_box
    (good := fun _ ↦ True) (fun M ↦ ⟨M, le_rfl, trivial⟩) hδ_pos
    (fun k _ ↦ hdisconn_all (-(k : ℤ)) |>.trans (measureReal_mono fun _ h ⟨u, hu, w, hw, hr⟩ ↦
      h ⟨w, hw, u, hu, hr.symm⟩))
  refine inhomBondTheta_eq_zero_of_ae_finite_reinforced G hconn o R_box hp ?_
  filter_upwards [hae_pos, hae_neg] with ω ⟨k₁, hk₁, _, hdis₁⟩ ⟨k₂, hk₂, _, hdis₂⟩
  let Z_hi : ℤ := stackCenter Λ₀ (k₁ : ℤ) + (l₀ : ℤ)
  let Z_lo : ℤ := stackCenter Λ₀ (-(k₂ : ℤ)) - (l₀ : ℤ)
  let V_slab : Set (V × ℤ) := G.metricBall o R₀ ×ˢ Set.Icc Z_lo Z_hi
  have hV_fin : V_slab.Finite := (G.finite_metricBall o R₀).prod (Set.finite_Icc Z_lo Z_hi)
  let E₀ : Set (G □ hasse ℤ).edgeSet := {e | ∃ x ∈ e.1, x ∈ V_slab}
  have hE₀ : E₀.Finite := by
    have h1 : (Subtype.val '' E₀).Finite := by
      refine (finite_incidentEdges_of_finite (G □ hasse ℤ) hV_fin).subset ?_
      rintro _ ⟨⟨e_val, he⟩, hx, rfl⟩; exact ⟨he, hx⟩
    exact h1.of_finite_image Subtype.val_injective.injOn
  refine ⟨E₀, hE₀, fun e heR hreach ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x, x ∈ e.1 := Sym2.ind (fun u _ ↦ ⟨u, Sym2.mem_mk_left u _⟩) e.1
  have hx_mem : x₀ ∈ V_slab := by
    have hxR : x₀ ∈ R_box := heR x₀ hx₀
    have h0_in_down : (o, (0 : ℤ)) ∈ stackDownCone G o ψ 0 l₀ Λ₀ (k₁ : ℤ) := by
      refine (mem_stackDownCone G o).mpr ⟨0, self_mem_realMetricBall G o (by
        dsimp [ψ]; exact add_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (div_nonneg hc.le (mul_nonneg (by norm_num) hc_G.le))
            (le_max_right _ _))), ?_⟩
      have hZ_ge : 2 * (k₁ : ℤ) ≤ stackCenter Λ₀ (k₁ : ℤ) := by
        have := stackCenter_sub_ge Λ₀ (show (0 : ℤ) ≤ (k₁ : ℤ) by omega); simp at this; omega
      have : (l₀ : ℤ) ≤ (k₁ : ℤ) := by exact_mod_cast hk₁
      omega
    have h0_in_up : (o, (0 : ℤ)) ∈ stackUpCone G o ψ 0 l₀ Λ₀ (-(k₂ : ℤ)) := by
      refine (mem_stackUpCone G o).mpr ⟨0, self_mem_realMetricBall G o (by
        dsimp [ψ]; exact add_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (div_nonneg hc.le (mul_nonneg (by norm_num) hc_G.le))
            (le_max_right _ _))), ?_⟩
      have hZ_le : stackCenter Λ₀ (-(k₂ : ℤ)) ≤ -2 * (k₂ : ℤ) := by
        have := stackCenter_sub_ge Λ₀ (show (-(k₂ : ℤ)) ≤ (0 : ℤ) by omega); simp at this; omega
      have : (l₀ : ℤ) ≤ (k₂ : ℤ) := by exact_mod_cast hk₂
      omega
    have hr0 := hreach x₀ hx₀
    have hnot_hi : ¬ Z_hi ≤ x₀.2 := fun hge ↦ hdis₁ ⟨x₀, (mem_stackUpCone G o).mpr ⟨0,
      realMetricBall_mono G hR_le ((realMetricBall_natCast G o R₀).symm ▸ hxR.1),
      by simpa [Z_hi] using hge⟩, (o, 0), h0_in_down, hr0.symm⟩
    have hnot_lo : ¬ x₀.2 ≤ Z_lo := fun hle ↦ hdis₂ ⟨x₀, (mem_stackDownCone G o).mpr ⟨0,
      realMetricBall_mono G hR_le ((realMetricBall_natCast G o R₀).symm ▸ hxR.1),
      by simpa [Z_lo] using hle⟩, (o, 0), h0_in_up, hr0.symm⟩
    exact ⟨hxR.1, by omega, by omega⟩
  exact ⟨x₀, hx₀, hx_mem⟩
/-- **Theorem 2** for the Stack Model: on any locally finite, connected,
infinite, quasi-transitive graph `G` with root `o : V`, if `E[log |B_G(X)|] < ∞`, then for every
subcritical `p < p_c(G □ hasse ℤ)` and every `q ∈ [0, 1)`, almost every Stack environment `Λ`
has `inhomBondTheta (G □ hasse ℤ) (stackRegion G o Λ) p q (o, 0) = 0`. -/
theorem inhomBondTheta_stack_eq_zero_ae_of_integrable_log_ball {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] [Infinite V] (hconn : G.Connected) (hqt : G.IsQuasiTransitive) (o : V)
    {μ : Measure ℕ+} [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ+ ↦ Real.log ((G.metricBall o (k : ℕ)).ncard : ℝ)) μ)
    {p q : unitInterval} (hp : (p : ℝ) < (G □ hasse ℤ).bondCritProb (o, 0)) (hq : (q : ℝ) < 1) :
    ∀ᵐ Λ ∂(envMeasure μ),
      inhomBondTheta (G □ hasse ℤ) (stackRegion G o Λ) p q (o, 0) = 0 := by
  have _ : Countable V := hconn.countable_of_locallyFinite
  by_cases hbdd : ∃ M : ℕ, ∀ᵐ k : ℕ+ ∂μ, (k : ℕ) ≤ M
  · obtain ⟨M, hM⟩ := hbdd
    have hae_all : ∀ᵐ Λ ∂(envMeasure μ), ∀ n : ℤ, (Λ n : ℕ) ≤ M := by
      refine ae_all_iff.mpr fun n ↦ ?_
      rw [ae_iff]
      change (envMeasure μ) ((fun Λ : ℤ → ℕ+ ↦ Λ n) ⁻¹' {k : ℕ+ | ¬ (k : ℕ) ≤ M}) = 0
      rw [← Measure.map_apply (measurable_pi_apply n) .of_discrete, envMeasure_def,
        Measure.infinitePi_map_eval]
      exact ae_iff.mp hM
    have hcyl := inhomBondTheta_cylinder_eq_zero G hconn hqt o (G.finite_metricBall o M) hp hq
    filter_upwards [hae_all] with Λ hΛ
    have hsub : stackRegion G o Λ ⊆ G.metricBall o M ×ˢ Set.univ := by
      rintro ⟨v, z⟩ hu; rw [mem_stackRegion] at hu; obtain ⟨n, hn⟩ := hu; rw [mem_stackBox] at hn
      exact ⟨G.metricBall_mono (hΛ n) hn.1, Set.mem_univ _⟩
    by_cases hpq : p ≤ q
    · exact le_antisymm ((inhomBondTheta_mono_region (G □ hasse ℤ) hsub hpq (o, 0)).trans_eq hcyl)
        (by rw [inhomBondTheta_def]; exact measureReal_nonneg)
    · have hqp : q ≤ p := le_of_not_ge hpq
      exact le_antisymm ((inhomBondTheta_mono_q (G □ hasse ℤ) (stackRegion G o Λ) p hqp (o,
          0)).trans
        (by rw [inhomBondTheta_same]
            exact (SimpleGraph.bondTheta_eq_zero_of_lt_bondCritProb
              (G □ hasse ℤ) (hconn.boxProd connected_hasse_int) hp (o, 0)).le))
        (by rw [inhomBondTheta_def]; exact measureReal_nonneg)
  · push Not at hbdd
    obtain ⟨c, φ, ψ, hc, hdecay, hφ_mono, hφ_nn, hψ_mono, hψ_nn, hψ_tend, hφ_int, hφψ, hsum⟩ :=
      exists_stackPhi_of_integrable_log_ball G o hconn hqt hint hp
    set L := stackMinCutoff μ φ
    obtain ⟨M₀, hM₀, hprop2⟩ := exists_stack_disconn_ge_of_summable G o hconn hc hdecay
      hψ_mono (hsum L)
    have hex_l₀ : ∃ l₀ : ℕ, M₀ ≤ l₀ ∧ 0 < μ.real {m : ℕ+ | l₀ ≤ (m : ℕ) ∧ (m : ℕ) ≤ 2 * l₀} := by
      have hnot_all : ¬ ∀ᵐ k : ℕ+ ∂μ, (k : ℕ) < M₀ := fun hle ↦
        hbdd M₀ (hle.mono fun k hk ↦ not_lt.mpr hk.le)
      have hpos_ge : 0 < μ {k : ℕ+ | M₀ ≤ (k : ℕ)} := by
        by_contra h0
        have h0' : μ {k : ℕ+ | M₀ ≤ (k : ℕ)} = 0 := le_antisymm (not_lt.mp h0) bot_le
        exact hnot_all (ae_iff.mpr (by simpa [not_lt] using h0'))
      have hex_pt : ∃ k : ℕ+, M₀ ≤ (k : ℕ) ∧ 0 < μ {k} := by
        by_contra! hall
        have hnull : μ {k : ℕ+ | M₀ ≤ (k : ℕ)} = 0 := by
          rw [← Set.biUnion_of_singleton {k : ℕ+ | M₀ ≤ (k : ℕ)}]
          exact (measure_biUnion_null_iff (Set.to_countable _)).mpr fun k hk ↦
            le_antisymm (hall k hk) bot_le
        exact hpos_ge.ne' hnull
      obtain ⟨k₀, hk₀_ge, hk₀_pos⟩ := hex_pt
      refine ⟨(k₀ : ℕ), hk₀_ge, ?_⟩
      have hreal_pos : 0 < μ.real {k₀} := by
        rw [measureReal_def]; exact ENNReal.toReal_pos hk₀_pos.ne' (measure_ne_top μ _)
      exact hreal_pos.trans_le (measureReal_mono fun m hm ↦ by
        rw [Set.mem_singleton_iff.mp hm]; exact ⟨le_rfl, by omega⟩)
    obtain ⟨l₀, hl₀_M, hl₀_pos⟩ := hex_l₀
    have hl₀1 : 1 ≤ l₀ := hM₀.trans hl₀_M
    have hφ_nn' : ∀ m : ℕ+, 0 ≤ φ (m : ℝ) := fun m ↦ hφ_nn (m : ℝ)
    have hφψ' : ∀ (m : ℕ+) {y : ℝ}, 0 ≤ y → φ (m : ℝ) ≤ y → (m : ℝ) ≤ ψ y :=
      fun m _ hy hle ↦ (hφψ (m : ℕ) hy).mpr hle
    have hA_pos' : 0 < (envMeasure μ).real (stackGoodEvent ψ (stackMinCutoff μ φ) l₀ 0) :=
      envMeasure_real_stackGoodEvent_pos μ hφ_nn' hφ_int hφψ' hl₀_pos 0
    filter_upwards [ae_infinite_stackGoodEvent_both_sides μ hA_pos'] with Λ ⟨hinf_pos, hinf_neg⟩
    let δ : ℝ := (1 / 2 : ℝ) * (1 - (q : ℝ)) ^ stackBoxEdgeCount G o l₀
    obtain ⟨k_any, _, hk_any⟩ := hinf_pos 0
    have hδ_pos : 0 < δ := (hprop2 hl₀_M hq (k_any : ℤ) hk_any).1
    have hdisconn_pos : ∀ k : ℕ, Λ ∈ stackGoodEvent ψ L l₀ (k : ℤ) →
        δ ≤ (inhomBondMeasure (G □ hasse ℤ) (stackRegion G o Λ) p q).real
          {ω | ¬ ∃ u ∈ stackUpCone G o ψ L l₀ Λ (k : ℤ),
            ∃ w ∈ stackDownCone G o ψ L l₀ Λ (k : ℤ),
            ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w} := fun k hk ↦
      (hprop2 hl₀_M hq (k : ℤ) hk).2.1
    have hdisconn_neg : ∀ k : ℕ, Λ ∈ stackGoodEvent ψ L l₀ (-(k : ℤ)) →
        δ ≤ (inhomBondMeasure (G □ hasse ℤ) (stackRegion G o Λ) p q).real
          {ω | ¬ ∃ u ∈ stackDownCone G o ψ L l₀ Λ (-(k : ℤ)),
            ∃ w ∈ stackUpCone G o ψ L l₀ Λ (-(k : ℤ)),
            ((G □ hasse ℤ).bondOpenGraph ω).Reachable u w} := fun k hk ↦
      (hprop2 hl₀_M hq (-(k : ℤ)) hk).2.1.trans (measureReal_mono fun _ h ⟨u, hu, w, hw, hr⟩ ↦
        h ⟨w, hw, u, hu, hr.symm⟩)
    have hae_pos := ae_exists_stackDownCone_disconn_of_infinite G o hconn hψ_tend hl₀1 Λ
      (stackRegion G o Λ) hinf_pos hδ_pos hdisconn_pos
    have hae_neg := ae_exists_stackUpCone_disconn_of_infinite G o hconn hψ_tend hl₀1 Λ
      (stackRegion G o Λ) hinf_neg hδ_pos hdisconn_neg
    refine inhomBondTheta_eq_zero_of_ae_finite_reinforced G hconn o (stackRegion G o Λ) hp ?_
    filter_upwards [hae_pos, hae_neg] with ω ⟨k₁, hk₁, hgood₁, hdis₁⟩ ⟨k₂, hk₂, hgood₂, hdis₂⟩
    let S_idx : Finset ℤ := Finset.Icc (-(k₂ : ℤ)) (k₁ : ℤ)
    let V_mid : Set (V × ℤ) := ⋃ n ∈ S_idx, stackBox G o Λ n
    have hV_mid_fin : V_mid.Finite :=
      S_idx.finite_toSet.biUnion fun n _ ↦ finite_box G o (stackCenter Λ n) (Λ n : ℝ)
    let E₀ : Set (G □ hasse ℤ).edgeSet := {e | ∃ x ∈ e.1, x ∈ V_mid}
    have hE₀ : E₀.Finite := by
      have h1 : (Subtype.val '' E₀).Finite := by
        refine (finite_incidentEdges_of_finite (G □ hasse ℤ) hV_mid_fin).subset ?_
        rintro _ ⟨⟨e_val, he⟩, hx, rfl⟩; exact ⟨he, hx⟩
      exact h1.of_finite_image Subtype.val_injective.injOn
    refine ⟨E₀, hE₀, fun e heR hreach ↦ ?_⟩
    obtain ⟨x₀, hx₀⟩ : ∃ x, x ∈ e.1 := Sym2.ind (fun u _ ↦ ⟨u, Sym2.mem_mk_left u _⟩) e.1
    have hxR : x₀ ∈ stackRegion G o Λ := heR x₀ hx₀
    rw [mem_stackRegion] at hxR; obtain ⟨n, hn⟩ := hxR
    have h0_in_down : (o, (0 : ℤ)) ∈ stackDownCone G o ψ L l₀ Λ (k₁ : ℤ) := by
      refine (mem_stackDownCone G o).mpr ⟨0, self_mem_realMetricBall G o (hψ_nn _), ?_⟩
      have hZ_ge : 2 * (k₁ : ℤ) ≤ stackCenter Λ (k₁ : ℤ) := by
        have := stackCenter_sub_ge Λ (show (0 : ℤ) ≤ (k₁ : ℤ) by omega); simp at this; omega
      have : (l₀ : ℤ) ≤ (k₁ : ℤ) := by exact_mod_cast hk₁
      omega
    have h0_in_up : (o, (0 : ℤ)) ∈ stackUpCone G o ψ L l₀ Λ (-(k₂ : ℤ)) := by
      refine (mem_stackUpCone G o).mpr ⟨0, self_mem_realMetricBall G o (hψ_nn _), ?_⟩
      have hZ_le : stackCenter Λ (-(k₂ : ℤ)) ≤ -2 * (k₂ : ℤ) := by
        have := stackCenter_sub_ge Λ (show (-(k₂ : ℤ)) ≤ (0 : ℤ) by omega); simp at this; omega
      have : (l₀ : ℤ) ≤ (k₂ : ℤ) := by exact_mod_cast hk₂
      omega
    have hr0 := hreach x₀ hx₀
    have hn_le : n ≤ (k₁ : ℤ) := by
      by_contra! hgt
      have hx_up : x₀ ∈ stackUpCone G o ψ L l₀ Λ (k₁ : ℤ) :=
        stackUpperRegion_subset_stackUpCone G o hgood₁
          ((mem_stackUpperRegion G o Λ).mpr ⟨n, hgt, hn⟩)
      exact hdis₁ ⟨x₀, hx_up, (o, 0), h0_in_down, hr0.symm⟩
    have hn_ge : -(k₂ : ℤ) ≤ n := by
      by_contra! hlt
      have hx_dn : x₀ ∈ stackDownCone G o ψ L l₀ Λ (-(k₂ : ℤ)) :=
        stackLowerRegion_subset_stackDownCone G o hgood₂
          ((mem_stackLowerRegion G o Λ).mpr ⟨n, hlt, hn⟩)
      exact hdis₂ ⟨x₀, hx_dn, (o, 0), h0_in_up, hr0.symm⟩
    exact ⟨x₀, hx₀, Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hn_ge, hn_le⟩) hn⟩
/-- Simultaneous-parameter **Theorem 2** for the Stack Model:
almost every Stack environment `Λ` satisfies
`inhomBondTheta (G □ hasse ℤ) (stackRegion G o Λ) p q (o, 0) = 0` simultaneously for all
`p < p_c(G □ hasse ℤ)` and all `q ∈ [0, 1)`. -/
theorem inhomBondTheta_stack_eq_zero_forall_ae_of_integrable_log_ball {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] [Infinite V] (hconn : G.Connected)
    (hqt : G.IsQuasiTransitive) (o : V) {μ : Measure ℕ+} [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ+ ↦ Real.log ((G.metricBall o (k : ℕ)).ncard : ℝ)) μ) :
    ∀ᵐ Λ ∂(envMeasure μ), ∀ p q : unitInterval,
      (p : ℝ) < (G □ hasse ℤ).bondCritProb (o, 0) → (q : ℝ) < 1 →
        inhomBondTheta (G □ hasse ℤ) (stackRegion G o Λ) p q (o, 0) = 0 := by
  have _ : Countable V := hconn.countable_of_locallyFinite
  set pc := (G □ hasse ℤ).bondCritProb (o, 0)
  by_cases hpc0 : pc = 0
  · refine ae_of_all _ fun Λ p q hp _ ↦ ?_
    have : (0 : ℝ) ≤ (p : ℝ) := p.2.1
    change (p : ℝ) < pc at hp
    linarith
  · have hpc_pos : 0 < pc :=
      lt_of_le_of_ne ((G □ hasse ℤ).bondCritProb_mem_Icc (o, 0)).1 (Ne.symm hpc0)
    let p_n : ℕ → unitInterval := fun n ↦
      ⟨max 0 (pc - 1 / ((n : ℝ) + 1)), le_max_left _ _,
        max_le zero_le_one (by
          linarith [((G □ hasse ℤ).bondCritProb_mem_Icc (o, 0)).2,
            show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])⟩
    let q_m : ℕ → unitInterval := fun m ↦
      ⟨1 - 1 / ((m : ℝ) + 2), by
        have hle : 1 / ((m : ℝ) + 2) ≤ 1 :=
          div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
        linarith,
        by linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]⟩
    have hp_lt : ∀ n : ℕ, (p_n n : ℝ) < pc := fun n ↦ by
      change max 0 (pc - 1 / ((n : ℝ) + 1)) < pc
      exact max_lt hpc_pos (sub_lt_self pc (by positivity))
    have hq_lt : ∀ m : ℕ, (q_m m : ℝ) < 1 := fun m ↦ by
      change 1 - 1 / ((m : ℝ) + 2) < 1
      linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 2) by positivity]
    have hae : ∀ᵐ Λ ∂(envMeasure μ), ∀ nm : ℕ × ℕ,
        inhomBondTheta (G □ hasse ℤ) (stackRegion G o Λ) (p_n nm.1) (q_m nm.2) (o, 0) = 0 :=
      ae_all_iff.mpr fun ⟨n, m⟩ ↦
        inhomBondTheta_stack_eq_zero_ae_of_integrable_log_ball G hconn hqt o hint
          (hp_lt n) (hq_lt m)
    filter_upwards [hae] with Λ hΛ p q hp hq
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hp)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hq)
    have hpn : p ≤ p_n n := Subtype.coe_le_coe.mp (le_max_of_le_right (by linarith))
    have hqm : q ≤ q_m m := by
      have hm2 : 1 / ((m : ℝ) + 2) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      exact Subtype.coe_le_coe.mp (by change (q : ℝ) ≤ 1 - 1 / ((m : ℝ) + 2); linarith)
    have hle : inhomBondTheta (G □ hasse ℤ) (stackRegion G o Λ) p q (o, 0) ≤ 0 :=
      (inhomBondTheta_mono_p (G □ hasse ℤ) (stackRegion G o Λ) hpn q (o, 0)).trans
        ((inhomBondTheta_mono_q (G □ hasse ℤ) (stackRegion G o Λ) (p_n n) hqm (o, 0)).trans_eq
          (hΛ ⟨n, m⟩))
    exact le_antisymm hle (by rw [inhomBondTheta_def]; exact measureReal_nonneg)
/-- Critical curve lower bound `p_c(G □ hasse ℤ) ≤ p_c^{R(Λ)}(q)` almost surely under
`E[log |B_G(X)|] < ∞` for all `q ∈ [0, 1)`. -/
theorem bondCritProb_le_inhomCritProbCurve_stack_ae_of_integrable_log_ball {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] [Infinite V] (hconn : G.Connected)
    (hqt : G.IsQuasiTransitive) (o : V) {μ : Measure ℕ+} [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ+ ↦ Real.log ((G.metricBall o (k : ℕ)).ncard : ℝ)) μ)
    {q : unitInterval} (hq : (q : ℝ) < 1) :
    ∀ᵐ Λ ∂(envMeasure μ),
      (G □ hasse ℤ).bondCritProb (o, 0) ≤
        inhomCritProbCurve (G □ hasse ℤ) (stackRegion G o Λ) (o, 0) q := by
  let seq : ℕ → ℝ := fun n ↦
    max 0 ((G □ hasse ℤ).bondCritProb (o, 0) - 1 / ((n : ℝ) + 1))
  have hseq_mem : ∀ n : ℕ, seq n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨le_max_left _ _, max_le zero_le_one (by
      linarith [((G □ hasse ℤ).bondCritProb_mem_Icc (o, 0)).2,
        show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])⟩
  let p_n : ℕ → unitInterval := fun n ↦ ⟨seq n, hseq_mem n⟩
  have h_ae : ∀ᵐ Λ ∂(envMeasure μ), ∀ n : ℕ,
      ((p_n n : ℝ) < (G □ hasse ℤ).bondCritProb (o, 0) →
        inhomBondTheta (G □ hasse ℤ) (stackRegion G o Λ) (p_n n) q (o, 0) = 0) := by
    refine ae_all_iff.mpr fun n ↦ ?_
    by_cases hlt : (p_n n : ℝ) < (G □ hasse ℤ).bondCritProb (o, 0)
    · filter_upwards [inhomBondTheta_stack_eq_zero_ae_of_integrable_log_ball G hconn hqt o
        hint hlt hq] with Λ hΛ _
      exact hΛ
    · exact ae_of_all _ fun _ h ↦ absurd h hlt
  filter_upwards [h_ae] with Λ hΛ
  set pc := (G □ hasse ℤ).bondCritProb (o, 0)
  set I := (Subtype.val : unitInterval → ℝ) ''
    {p : unitInterval | inhomBondTheta (G □ hasse ℤ) (stackRegion G o Λ) p q (o, 0) = 0}
  have hI_bdd : BddAbove I := bddAbove_Icc.mono (Subtype.coe_image_subset _ _)
  rw [inhomCritProbCurve_def]
  by_cases hpc0 : pc = 0
  · rw [hpc0]; exact (inhomCritProbCurve_mem_Icc _ _ _ _).1
  · have hpc_pos : 0 < pc := lt_of_le_of_ne ((G □ hasse ℤ).bondCritProb_mem_Icc (o, 0)).1
      (Ne.symm hpc0)
    have h_le_sSup : ∀ n : ℕ, 1 / ((n : ℝ) + 1) < pc → (p_n n : ℝ) ≤ sSup I := fun n _ ↦ by
      have hlt : (p_n n : ℝ) < pc := by
        change max 0 (pc - 1 / ((n : ℝ) + 1)) < pc
        exact max_lt hpc_pos (sub_lt_self pc (by positivity))
      exact le_csSup hI_bdd ⟨p_n n, hΛ n hlt, rfl⟩
    have htend : Tendsto (fun n : ℕ ↦ (p_n n : ℝ)) atTop (nhds pc) := by
      have hsub : Tendsto (fun n : ℕ ↦ pc - 1 / ((n : ℝ) + 1)) atTop (nhds pc) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (nhds 0))
      have hmax : Tendsto (fun n : ℕ ↦ max 0 (pc - 1 / ((n : ℝ) + 1))) atTop (nhds (max 0 pc)) :=
        (continuous_const.max continuous_id).continuousAt.tendsto.comp hsub
      have heq0 : max 0 pc = pc := max_eq_right ((G □ hasse ℤ).bondCritProb_mem_Icc (o, 0)).1
      simpa [p_n, seq, heq0] using hmax
    have hev : ∀ᶠ n in atTop, (p_n n : ℝ) ≤ sSup I := by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpc_pos
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ h_le_sSup n ?_⟩
      calc 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        _ < pc := hN
    exact le_of_tendsto htend hev
/-- Critical curve equality `p_c^{R(Λ)}(q) = p_c(G □ hasse ℤ)` almost surely under
`E[log |B_G(X)|] < ∞` whenever `p_c(G □ hasse ℤ) < q < 1` (at `q = 0`, `θ^{R(Λ)}(p, 0) = 0` for
all `p` because `(o, 0)` is enclosed in `B_0`). -/
theorem inhomCritProbCurve_stack_eq_bondCritProb_ae_of_integrable_log_ball {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] [Infinite V] (hconn : G.Connected)
    (hqt : G.IsQuasiTransitive) (o : V) {μ : Measure ℕ+} [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ+ ↦ Real.log ((G.metricBall o (k : ℕ)).ncard : ℝ)) μ)
    {q : unitInterval} (hpc_lt : (G □ hasse ℤ).bondCritProb (o, 0) < (q : ℝ)) (hq : (q : ℝ) < 1) :
    ∀ᵐ Λ ∂(envMeasure μ),
      inhomCritProbCurve (G □ hasse ℤ) (stackRegion G o Λ) (o, 0) q =
        (G □ hasse ℤ).bondCritProb (o, 0) := by
  have _ : Countable V := hconn.countable_of_locallyFinite
  have hconn_prod : (G □ hasse ℤ).Connected := hconn.boxProd connected_hasse_int
  filter_upwards [bondCritProb_le_inhomCritProbCurve_stack_ae_of_integrable_log_ball
    G hconn hqt o hint hq] with Λ hle
  refine le_antisymm ?_ hle
  rw [inhomCritProbCurve_def]
  set I := (Subtype.val : unitInterval → ℝ) ''
    {p : unitInterval | inhomBondTheta (G □ hasse ℤ) (stackRegion G o Λ) p q (o, 0) = 0}
  rcases I.eq_empty_or_nonempty with hI | hne
  · rw [hI, Real.sSup_empty]; exact ((G □ hasse ℤ).bondCritProb_mem_Icc (o, 0)).1
  · refine csSup_le hne ?_
    rintro _ ⟨p, hp0, rfl⟩
    by_contra! hgt
    have hpos : 0 < inhomBondTheta (G □ hasse ℤ) (stackRegion G o Λ) p q (o, 0) := by
      by_cases hpq : p ≤ q
      · calc 0 < (G □ hasse ℤ).bondTheta p (o, 0) :=
              (G □ hasse ℤ).bondTheta_pos_of_bondCritProb_lt hconn_prod hgt (o, 0)
          _ = inhomBondTheta (G □ hasse ℤ) ∅ p q (o, 0) := (inhomBondTheta_empty _ _ _ _).symm
          _ ≤ inhomBondTheta (G □ hasse ℤ) (stackRegion G o Λ) p q (o, 0) :=
              inhomBondTheta_mono_region _ (Set.empty_subset _) hpq (o, 0)
      · have hqp : q ≤ p := le_of_not_ge hpq
        calc 0 < (G □ hasse ℤ).bondTheta q (o, 0) :=
              (G □ hasse ℤ).bondTheta_pos_of_bondCritProb_lt hconn_prod hpc_lt (o, 0)
          _ = inhomBondTheta (G □ hasse ℤ) (stackRegion G o Λ) q q (o, 0) :=
              (inhomBondTheta_same _ _ _ _).symm
          _ ≤ inhomBondTheta (G □ hasse ℤ) (stackRegion G o Λ) p q (o, 0) :=
              inhomBondTheta_mono_p _ _ hqp q (o, 0)
    change inhomBondTheta (G □ hasse ℤ) (stackRegion G o Λ) p q (o, 0) = 0 at hp0
    linarith
/-- **Exponential-Growth Stack Corollary (lines 422)**: for any locally finite, connected,
infinite, quasi-transitive graph `G`, if `E[X] < ∞`, then `θ^{Λ}(p, q) = 0` almost surely for all
`p < p_c(G □ hasse ℤ)` and `q < 1`. -/
theorem inhomBondTheta_stack_eq_zero_ae_of_integrable {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] [Infinite V] (hconn : G.Connected) (hqt : G.IsQuasiTransitive) (o : V)
    {μ : Measure ℕ+} [IsProbabilityMeasure μ]
    (hint : Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ)
    {p q : unitInterval} (hp : (p : ℝ) < (G □ hasse ℤ).bondCritProb (o, 0)) (hq : (q : ℝ) < 1) :
    ∀ᵐ Λ ∂(envMeasure μ),
      inhomBondTheta (G □ hasse ℤ) (stackRegion G o Λ) p q (o, 0) = 0 := by
  obtain ⟨c_G, hc_G, hball⟩ := exists_exp_growth_of_isQuasiTransitive G hqt
  have hlog_int : Integrable (fun k : ℕ+ ↦ Real.log ((G.metricBall o (k : ℕ)).ncard : ℝ)) μ := by
    refine (hint.const_mul c_G).mono' (Measurable.of_discrete).aestronglyMeasurable
      (ae_of_all _ fun k ↦ ?_)
    have hpos : (1 : ℝ) ≤ ((G.metricBall o (k : ℕ)).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos (G.finite_metricBall o (k : ℕ))).mpr
        ⟨o, G.self_mem_metricBall o (k : ℕ)⟩
    have hle : Real.log ((G.metricBall o (k : ℕ)).ncard : ℝ) ≤ c_G * (k : ℝ) := by
      rw [Real.log_le_iff_le_exp (by positivity), ← realMetricBall_natCast]
      exact hball o (k : ℝ) (Nat.cast_nonneg _)
    change ‖Real.log ((G.metricBall o (k : ℕ)).ncard : ℝ)‖ ≤ c_G * (k : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hpos)]
    exact hle
  exact inhomBondTheta_stack_eq_zero_ae_of_integrable_log_ball G hconn hqt o hlog_int hp hq
/-- **Polynomial-Growth Stack Corollary (line 423)**: if `|B_G(n)| ≤ C * n ^ d` and
`E[log X] < ∞`, then `θ^{Λ}(p, q) = 0` almost surely for all `p < p_c(G □ hasse ℤ)` and `q < 1`. -/
theorem inhomBondTheta_stack_eq_zero_ae_of_poly_growth {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] [Infinite V] (hconn : G.Connected) (hqt : G.IsQuasiTransitive) (o : V)
    {C : ℝ} {d : ℕ} (hC : 0 < C)
    (hpoly : ∀ n : ℕ, 1 ≤ n → ((G.metricBall o n).ncard : ℝ) ≤ C * (n : ℝ) ^ d)
    {μ : Measure ℕ+} [IsProbabilityMeasure μ]
    (hlog : Integrable (fun k : ℕ+ ↦ Real.log (k : ℝ)) μ)
    {p q : unitInterval} (hp : (p : ℝ) < (G □ hasse ℤ).bondCritProb (o, 0)) (hq : (q : ℝ) < 1) :
    ∀ᵐ Λ ∂(envMeasure μ),
      inhomBondTheta (G □ hasse ℤ) (stackRegion G o Λ) p q (o, 0) = 0 := by
  have hlog_int : Integrable (fun k : ℕ+ ↦ Real.log ((G.metricBall o (k : ℕ)).ncard : ℝ)) μ := by
    have hbound : Integrable (fun k : ℕ+ ↦ Real.log C + (d : ℝ) * Real.log (k : ℝ)) μ :=
      (integrable_const (Real.log C)).add (hlog.const_mul (d : ℝ))
    refine hbound.mono' (Measurable.of_discrete).aestronglyMeasurable
      (ae_of_all _ fun k ↦ ?_)
    have h1 : (1 : ℝ) ≤ ((G.metricBall o (k : ℕ)).ncard : ℝ) := by
      exact_mod_cast (Set.ncard_pos (G.finite_metricBall o (k : ℕ))).mpr
        ⟨o, G.self_mem_metricBall o (k : ℕ)⟩
    have hle : Real.log ((G.metricBall o (k : ℕ)).ncard : ℝ) ≤
        Real.log C + (d : ℝ) * Real.log (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
      calc Real.log ((G.metricBall o (k : ℕ)).ncard : ℝ)
          ≤ Real.log (C * (k : ℝ) ^ d) := Real.log_le_log (by positivity) (hpoly (k : ℕ) k.pos)
        _ = Real.log C + (d : ℝ) * Real.log (k : ℝ) := by
            rw [Real.log_mul hC.ne' (pow_ne_zero d (by positivity)), Real.log_pow]
    have hnn_log : 0 ≤ Real.log ((G.metricBall o (k : ℕ)).ncard : ℝ) := Real.log_nonneg h1
    change ‖Real.log ((G.metricBall o (k : ℕ)).ncard : ℝ)‖ ≤ Real.log C + (d : ℝ) * Real.log (k : ℝ)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn_log]; exact hle
  exact inhomBondTheta_stack_eq_zero_ae_of_integrable_log_ball G hconn hqt o hlog_int hp hq
/-- `[Nontrivial]` Stack-model subcritical persistence witness on `hasse ℤ □ hasse ℤ` (i.e. `ℤ²`)
with deterministic unit radii `Measure.dirac 1`, `p = 1 / 4 < p_c(ℤ²)` (`≥ 1 / 3`), and
supercritical reinforcement `q = 9 / 10`: almost surely `θ^{Λ}(p, q) = 0`. -/
theorem exists_nontrivial_stack_subcritical_witness :
    ∃ (μ : Measure ℕ+) (_ : IsProbabilityMeasure μ) (p q : unitInterval),
      (p : ℝ) < (hasse ℤ □ hasse ℤ).bondCritProb (0, 0) ∧ (p : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1 ∧
      ∀ᵐ Λ ∂(envMeasure μ),
        inhomBondTheta ((hasse ℤ) □ (hasse ℤ)) (stackRegion (hasse ℤ) 0 Λ) p q (0, 0) = 0 := by
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨9 / 10, by norm_num, by norm_num⟩
  have hdeg : ∀ x : ℤ × ℤ, (hasse ℤ □ hasse ℤ).degree x ≤ 4 := fun x ↦ by
    let S : Finset (ℤ × ℤ) := {(x.1 + 1, x.2), (x.1 - 1, x.2), (x.1, x.2 + 1), (x.1, x.2 - 1)}
    have hsub : (hasse ℤ □ hasse ℤ).neighborFinset x ⊆ S := by
      intro y hy
      rw [mem_neighborFinset, boxProd_adj, adj_hasse_int_iff, adj_hasse_int_iff] at hy
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff]
      rcases hy with ⟨h1 | h1, h2⟩ | ⟨h2 | h2, h1⟩ <;> omega
    have hScard : S.card ≤ 4 := by
      dsimp only [S]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))))
    rw [← (hasse ℤ □ hasse ℤ).card_neighborFinset_eq_degree]
    exact (Finset.card_le_card hsub).trans hScard
  have hpc_ge : (1 : ℝ) / 3 ≤ (hasse ℤ □ hasse ℤ).bondCritProb (0, 0) := by
    have h := SimpleGraph.one_div_sub_one_le_bondCritProb_of_locallyFinite
      (hasse ℤ □ hasse ℤ) hdeg (by norm_num : 2 ≤ 4) (0, 0)
    norm_num at h; exact h
  have hp_lt : (p : ℝ) < (hasse ℤ □ hasse ℤ).bondCritProb (0, 0) :=
    lt_of_lt_of_le (by norm_num [p]) hpc_ge
  refine ⟨Measure.dirac 1, inferInstance, p, q, hp_lt, by norm_num [p, q], by norm_num [q], ?_⟩
  exact inhomBondTheta_stack_eq_zero_ae_of_integrable (hasse ℤ) connected_hasse_int
    isQuasiTransitive_hasse_int 0 (integrable_dirac (by simp)) hp_lt (by norm_num [q])
/-- `[Nontrivial]` heavy-tailed unbounded Stack-model witness (`E[X] = ∞` yet `E[log |B_Z(X)|] <
∞`):
under the St. Petersburg law `∑ 2^{-(n+1)} δ_{2^n}` on `ℕ+`, `¬ Integrable X μ` while
`E[log X] < ∞`, and on `hasse ℤ`, `θ^{Λ}(1/4, 9/10) = 0` almost surely. -/
theorem exists_nontrivial_stack_heavy_tail_witness :
    ∃ (μ : Measure ℕ+) (_ : IsProbabilityMeasure μ) (p q : unitInterval),
      ¬ Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ ∧
      Integrable (fun k : ℕ+ ↦ Real.log ((hasse ℤ |>.metricBall 0 (k : ℕ)).ncard : ℝ)) μ ∧
      (p : ℝ) < (hasse ℤ □ hasse ℤ).bondCritProb (0, 0) ∧ (q : ℝ) < 1 ∧
      ∀ᵐ Λ ∂(envMeasure μ),
        inhomBondTheta ((hasse ℤ) □ (hasse ℤ)) (stackRegion (hasse ℤ) 0 Λ) p q (0, 0) = 0 := by
  let pt : ℕ → ℕ+ := fun n ↦ ⟨2 ^ n, pow_pos (by decide) n⟩
  let μ : Measure ℕ+ := Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac (pt n)
  have hprob : IsProbabilityMeasure μ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, mul_one]; simp_rw [pow_succ']
    have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
        ← ENNReal.ofReal_sub _ (by norm_num)]
      norm_num
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, hsub]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩
  have hnot_int : ¬ Integrable (fun k : ℕ+ ↦ (k : ℝ)) μ := fun hint ↦ by
    have hlt := hint.hasFiniteIntegral; rw [HasFiniteIntegral, lintegral_sum_measure] at hlt
    have hterm : ∀ n : ℕ, ∫⁻ k : ℕ+, ‖(k : ℝ)‖ₑ
        ∂(((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac (pt n)) = (2 : ℝ≥0∞)⁻¹ := fun n ↦ by
      rw [lintegral_smul_measure, lintegral_dirac' _ .of_discrete, smul_eq_mul,
        Real.eNorm_of_nonneg (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        show ((pt n : ℕ) : ℝ≥0∞) = (2 : ℝ≥0∞) ^ n by simp [pt], pow_succ',
        mul_assoc (2 : ℝ≥0∞)⁻¹, mul_comm ((2 : ℝ≥0∞)⁻¹ ^ n), ← mul_pow,
        ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, mul_one]
    simp_rw [hterm] at hlt; rw [ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)] at hlt
    exact lt_irrefl ⊤ hlt
  have hball_le : ∀ n : ℕ, ((hasse ℤ).metricBall 0 n).ncard ≤ 2 * n + 1 := fun n ↦ by
    have hsub : (hasse ℤ).metricBall 0 n ⊆ (Finset.Icc (-(n : ℤ)) (n : ℤ) : Finset ℤ) := by
      intro z hz; rw [mem_metricBall_iff, ← (connected_hasse_int 0 z).coe_dist_eq_edist,
        dist_hasse_int, Nat.cast_le] at hz
      simp only [Finset.mem_coe, Finset.mem_Icc]; omega
    calc ((hasse ℤ).metricBall 0 n).ncard
        ≤ ((Finset.Icc (-(n : ℤ)) (n : ℤ) : Finset ℤ) : Set ℤ).ncard :=
          Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = (Finset.Icc (-(n : ℤ)) (n : ℤ)).card := Set.ncard_coe_finset _
      _ = 2 * n + 1 := by simp [Int.card_Icc]; omega
  have hlog_int : Integrable (fun k : ℕ+ ↦
      Real.log (((hasse ℤ).metricBall 0 (k : ℕ)).ncard : ℝ)) μ := by
    refine ⟨(Measurable.of_discrete).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_sum_measure]
    have hterm : ∀ n : ℕ, ∫⁻ k : ℕ+,
        ‖Real.log (((hasse ℤ).metricBall 0 (k : ℕ)).ncard : ℝ)‖ₑ
        ∂(((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) • Measure.dirac (pt n)) ≤
        ((n : ℝ≥0∞) + 2) * ((2 : ℝ≥0∞)⁻¹ ^ (n + 1)) := fun n ↦ by
      rw [lintegral_smul_measure, lintegral_dirac' _ .of_discrete, smul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ bot_le
      have h1 : (1 : ℝ) ≤ (((hasse ℤ).metricBall 0 (pt n : ℕ)).ncard : ℝ) := by
        exact_mod_cast (Set.ncard_pos ((hasse ℤ).finite_metricBall 0 (pt n : ℕ))).mpr
          ⟨0, (hasse ℤ).self_mem_metricBall 0 (pt n : ℕ)⟩
      rw [Real.eNorm_of_nonneg (Real.log_nonneg h1)]
      have hle_real : Real.log (((hasse ℤ).metricBall 0 (pt n : ℕ)).ncard : ℝ) ≤ (n : ℝ) + 2 := by
        have hball_r : (((hasse ℤ).metricBall 0 (pt n : ℕ)).ncard : ℝ) ≤ 2 * (2 : ℝ) ^ n + 1 := by
          have := hball_le (pt n : ℕ)
          exact_mod_cast this.trans (by simp [pt])
        have hle_pow : 2 * (2 : ℝ) ^ n + 1 ≤ (2 : ℝ) ^ (n + 2) := by
          have hp2 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
          rw [pow_succ, pow_succ]; linarith
        have hlt_exp : Real.log (((hasse ℤ).metricBall 0 (pt n : ℕ)).ncard : ℝ) ≤
            (n + 2 : ℝ) * Real.log 2 := by
          calc Real.log (((hasse ℤ).metricBall 0 (pt n : ℕ)).ncard : ℝ)
              ≤ Real.log ((2 : ℝ) ^ (n + 2)) :=
                Real.log_le_log (by positivity) (hball_r.trans hle_pow)
            _ = ((n + 2 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (n + 2)
            _ = (n + 2 : ℝ) * Real.log 2 := by push_cast; ring
        have hlog2 : Real.log 2 ≤ 1 := by
          have h2e : (2 : ℝ) < Real.exp 1 :=
              by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
          exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h2e |>.le
        nlinarith [show (0 : ℝ) ≤ (n : ℝ) + 2 by positivity]
      calc ENNReal.ofReal (Real.log (((hasse ℤ).metricBall 0 (pt n : ℕ)).ncard : ℝ))
          ≤ ENNReal.ofReal ((n : ℝ) + 2) := ENNReal.ofReal_le_ofReal hle_real
        _ = (n : ℝ≥0∞) + 2 := by norm_cast
    have hsum_top : (∑' n : ℕ, ((n : ℝ≥0∞) + 2) * ((2 : ℝ≥0∞)⁻¹ ^ (n + 1))) < ⊤ := by
      have hreal_sum : Summable (fun n : ℕ ↦ ((n : ℝ) + 2) * (1 / 2 : ℝ) ^ (n + 1)) := by
        have hs := (summable_pow_mul_geometric_of_norm_lt_one 1
          (by norm_num : ‖(1 / 2 : ℝ)‖ < 1))
        have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) ^ (n + 1)) := by
          refine hs.mul_right (1 / 2 : ℝ) |>.congr fun n ↦ ?_; rw [pow_succ']; ring
        have h2 : Summable (fun n : ℕ ↦ 2 * (1 / 2 : ℝ) ^ (n + 1)) :=
          (summable_geometric_two.comp_injective Nat.succ_injective).mul_left 2
        exact (h1.add h2).congr fun n ↦ by ring
      have hne := hreal_sum.tsum_ofReal_ne_top
      rw [lt_top_iff_ne_top]
      convert hne using 1; refine tsum_congr fun n ↦ ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]
      norm_cast; simp
    exact lt_of_le_of_lt (tsum_le_tsum hterm) hsum_top
  obtain ⟨_, _, p, q, hp_lt, _, hq_lt, _⟩ := exists_nontrivial_stack_subcritical_witness
  exact ⟨μ, hprob, p, q, hnot_int, hlog_int, hp_lt, hq_lt,
    inhomBondTheta_stack_eq_zero_ae_of_integrable_log_ball (hasse ℤ) connected_hasse_int
      isQuasiTransitive_hasse_int 0 hlog_int hp_lt hq_lt⟩
end StackTheorem
end Papers.arxiv_2406_08614
