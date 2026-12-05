module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianlong Yu, "On the log-hyperconvexity
   index of pseudoconvex Hölder domains in C^n", arXiv:2402.05047,
   https://arxiv.org/abs/2402.05047. Original paper copyright (c) 2025 Tianlong Yu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5 of CC BY 4.0, see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author or copyright holders is implied. See
   Papers/arxiv_2402_05047/README.md. -/

public import Papers.arxiv_2402_05047.GlobalPatching
public import Papers.arxiv_2402_05047.RichbergPatching

/-!
# Log-Hyperconvexity Index of Pseudoconvex Hölder Domains and Boundary-Collar Exhaustions

This module completes the formalization of Theorem 1 and Sections 1–2 of Tianlong Yu, *On the
log-hyperconvexity index of pseudoconvex Hölder domains in $\mathbb{C}^n$* (`arXiv:2402.05047`):

1. **Main boundary-collar exhaustion & positive index**
   (`exists_collar_doubleLog_exhaustion_and_pos_logHyperconvexityIndex`,
   `logHyperconvexityIndex_pos_of_hasHolderBoundary`, `isHyperconvex_of_hasHolderBoundary`):
   every nonempty bounded pseudoconvex domain $\Omega \subseteq \mathbb{C}^n$ with Hölder boundary
   admits $\tau > 0$, $\delta \in (0, e^{-2})$, $M_1, M_2 > 0$, and a continuous negative
   plurisubharmonic exhaustion function $w$ on $\Omega$ satisfying the two-sided
   double-logarithmic boundary estimate on the collar $\{z \in \Omega \mid
   d_\Omega(z) < \delta\}$, yielding `IsLogHyperconvexExponent Ω τ`,
   `0 < logHyperconvexityIndex Ω`, and `IsHyperconvex Ω`.
2. **Global double-logarithmic estimate under small inradius**
   (`exists_global_doubleLog_exhaustion_of_infDist_le`): when additionally
   $\sup_{z \in \Omega} d_\Omega(z) \le \delta_{\max} < e^{-1}$, the estimate
   extends globally to all $z \in \Omega$.
3. **Intended-domain witness & source erratum counterexample**
   (`exists_theorem_one_intended_domain_witness`,
   `counterexample_global_doubleLog_estimate_ball_half`,
   `counterexample_global_doubleLog_estimate_negative_ball_half`): verifies joint satisfiability of
   all hypotheses on Euclidean balls of radius `< exp (-1)`, and constructs an explicit
   counterexample on `Metric.ball (0 : EuclideanSpace ℂ (Fin n)) (1 / 2)` ($1 \le n$) showing that
   `\label{eq:2.41}` cannot hold for all $z \in \Omega$ when $\sup_{z \in \Omega} d_\Omega(z) \ge
   e^{-1}$.

## Main declarations

* `Papers.arxiv_2402_05047.exists_collar_doubleLog_exhaustion_and_pos_logHyperconvexityIndex`:
  Theorem 1 boundary-collar double-logarithmic exhaustion, positivity of
  `Complex.logHyperconvexityIndex`, and `Complex.IsHyperconvex`.
* `Papers.arxiv_2402_05047.exists_global_doubleLog_exhaustion_of_infDist_le`: global form of
  `\label{eq:2.41}` on all of $\Omega$ when $\sup_{z \in \Omega} d_\Omega(z) < e^{-1}$.
* `Papers.arxiv_2402_05047.logHyperconvexityIndex_pos_of_hasHolderBoundary`,
  `Papers.arxiv_2402_05047.isHyperconvex_of_hasHolderBoundary`: standalone corollaries answering
  Chen–Zheng's log-hyperconvexity index question.
* `Papers.arxiv_2402_05047.exists_theorem_one_intended_domain_witness`,
  `Papers.arxiv_2402_05047.counterexample_global_doubleLog_estimate_ball_half`,
  `Papers.arxiv_2402_05047.counterexample_global_doubleLog_estimate_negative_ball_half`:
  joint intended-domain satisfiability witness and source erratum counterexamples.

## Source correspondence

* `log-hyper.tex` (`arXiv:2402.05047`):
  - Definition 1 (`lines 56–62`): `Complex.IsLogHyperconvexExponent`,
    `Complex.logHyperconvexityIndex`.
  - Theorem 1 (`lines 66–72`) & Section 2 (`lines 254–259`):
    `exists_collar_doubleLog_exhaustion_and_pos_logHyperconvexityIndex`,
    `exists_global_doubleLog_exhaustion_of_infDist_le`,
    `logHyperconvexityIndex_pos_of_hasHolderBoundary`, `isHyperconvex_of_hasHolderBoundary`.

## Formalization Notes

See `README.md#formalization-notes` (Item 1) regarding global validity of `\label{eq:2.41}`
beyond a boundary collar when $\sup_{z \in \Omega} d_\Omega(z) \ge e^{-1}$, witnessed by
`counterexample_global_doubleLog_estimate_ball_half` and
`counterexample_global_doubleLog_estimate_negative_ball_half`.
-/

public section

open Complex Filter Metric Set
open scoped Topology

namespace Papers.arxiv_2402_05047

section MainTheorems

private lemma isBounded_ne_univ {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hbdd : Bornology.IsBounded Ω) :
    Ω ≠ Set.univ := by
  obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : EuclideanSpace ℂ (Fin n))
  let M : ℝ := max 1 (R + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  intro huniv
  have hmem : (M : ℂ) • imagNormal hn ∈ Metric.ball 0 R := hR (huniv ▸ mem_univ _)
  rw [mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos,
    norm_imagNormal, mul_one] at hmem
  linarith [le_max_right 1 (R + 1)]

private lemma isCompact_inter_infDist_ge {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) {r : ℝ} (hr : 0 < r) :
    IsCompact {z ∈ Ω | r ≤ Metric.infDist z (frontier Ω)} := by
  have heq : {z ∈ Ω | r ≤ Metric.infDist z (frontier Ω)} =
      closure Ω ∩ {z | r ≤ Metric.infDist z (frontier Ω)} := by
    ext z
    simp only [Set.mem_ofPred_eq, mem_inter_iff]
    refine ⟨fun ⟨hz, hle⟩ ↦ ⟨subset_closure hz, hle⟩, fun ⟨hz_cl, hle⟩ ↦ ⟨?_, hle⟩⟩
    rw [closure_eq_interior_union_frontier, hΩ.interior_eq] at hz_cl
    rcases hz_cl with hz | hz_fr
    · exact hz
    · linarith [Metric.infDist_zero_of_mem hz_fr]
  rw [heq]
  exact (Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure).inter_right
    (isClosed_Ici.preimage (Metric.continuous_infDist_pt (frontier Ω)))

private lemma isCompact_sublevel_of_infDist_lower_bound {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {w : EuclideanSpace ℂ (Fin n) → ℝ} (hw_cont : ContinuousOn w Ω)
    (hsub : ∀ c : ℝ, c < 0 → ∃ r_c : ℝ, 0 < r_c ∧
      ∀ z ∈ Ω, w z ≤ c → r_c ≤ Metric.infDist z (frontier Ω)) :
    ∀ c : ℝ, c < 0 → IsCompact {z ∈ Ω | w z ≤ c} := by
  intro c hc
  obtain ⟨r_c, hr_pos, hrc⟩ := hsub c hc
  have hK_cpt : IsCompact {z ∈ Ω | r_c ≤ Metric.infDist z (frontier Ω)} :=
    isCompact_inter_infDist_ge hΩ hbdd hr_pos
  have hsub_K : {z ∈ Ω | w z ≤ c} ⊆ {z ∈ Ω | r_c ≤ Metric.infDist z (frontier Ω)} :=
    fun z ⟨hzΩ, hwc⟩ ↦ ⟨hzΩ, hrc z hzΩ hwc⟩
  have hclosed : IsClosed {z ∈ Ω | w z ≤ c} := by
    refine closure_subset_iff_isClosed.mp fun z hz_cl ↦ ?_
    have hzK : z ∈ {z ∈ Ω | r_c ≤ Metric.infDist z (frontier Ω)} :=
      hK_cpt.isClosed.closure_subset_iff.mpr hsub_K hz_cl
    have hne_nhds : (𝓝[{z ∈ Ω | w z ≤ c}] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
    exact ⟨hzK.1, le_of_tendsto
      ((hw_cont.continuousAt (hΩ.mem_nhds hzK.1)).tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ (hw : _ ∈ {z ∈ Ω | w z ≤ c}) ↦ hw.2)⟩
  exact hK_cpt.of_isClosed_subset hclosed hsub_K

/-- **Theorem 1 (boundary-collar exhaustion, positive log-hyperconvexity index, and
hyperconvexity).** Every nonempty bounded pseudoconvex domain $\Omega \subseteq \mathbb{C}^n$ with
Hölder boundary admits $\tau > 0$, $\delta \in (0, e^{-2})$, $M_1, M_2 > 0$, and a continuous
strictly negative plurisubharmonic exhaustion function $w$ on $\Omega$ satisfying `\label{eq:2.41}`
on the boundary collar $\{z \in \Omega \mid d_\Omega(z) < \delta\}$, proving
`IsLogHyperconvexExponent Ω τ`, `0 < logHyperconvexityIndex Ω`, and `IsHyperconvex Ω`. -/
theorem exists_collar_doubleLog_exhaustion_and_pos_logHyperconvexityIndex
    {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_psc : IsPseudoconvex Ω)
    (hΩ_hold : HasHolderBoundary Ω) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ δ ∈ Set.Ioo (0 : ℝ) (Real.exp (-2)),
      ∃ M₁ : ℝ, 0 < M₁ ∧ ∃ M₂ : ℝ, 0 < M₂ ∧ ∃ w : EuclideanSpace ℂ (Fin n) → ℝ,
        ContinuousOn w Ω ∧ IsPlurisubharmonicOn (fun z ↦ (w z : EReal)) Ω ∧
        (∀ z ∈ Ω, w z < 0) ∧
        (∀ c : ℝ, c < 0 → IsCompact {z ∈ Ω | w z ≤ c}) ∧
        (∀ z ∈ Ω, Metric.infDist z (frontier Ω) < δ →
          -M₁ / ((-Real.log (Metric.infDist z (frontier Ω))) ^ τ *
              Real.log (-Real.log (Metric.infDist z (frontier Ω)))) ≤ w z ∧
            w z ≤ -M₂ / ((-Real.log (Metric.infDist z (frontier Ω))) ^ τ *
              Real.log (-Real.log (Metric.infDist z (frontier Ω))))) ∧
        IsLogHyperconvexExponent Ω τ ∧ 0 < logHyperconvexityIndex Ω ∧ IsHyperconvex Ω := by
  let hn : 1 ≤ n := hΩ_hold.one_le_dim
  have hΩ_open : IsOpen Ω := hΩ_psc.isOpen
  have hΩ_proper : Ω ≠ Set.univ := isBounded_ne_univ hn hΩ_bdd
  have hd_pos : ∀ z ∈ Ω, 0 < Metric.infDist z (frontier Ω) := fun z hz ↦
    (infDist_frontier_eq_infDist_compl_of_isOpen hΩ_open hΩ_proper hz).2
  have hd_cont : ContinuousOn (fun z ↦ Metric.infDist z (frontier Ω)) Ω :=
    (Metric.continuous_infDist_pt (frontier Ω)).continuousOn
  obtain ⟨δ_col, t_max, γ, τ₀, C₄, w_fam, hδ_col, ht_max, hγ, hτ₀, hC₄,
    hw_cont, hw_psh, hw_bounds⟩ := exists_collar_richberg_family hΩ_ne hΩ_bdd hΩ_psc hΩ_hold
  obtain ⟨τ, hτ, δ, ⟨hδ0, hδ_min⟩, M₁, hM₁, M₂, hM₂, w, hw_glob_cont, hw_glob_psh,
    hw_glob_neg, hcollar, hsub⟩ :=
    exists_globalLogLogPatch hΩ_open hd_cont hd_pos hδ_col ht_max hγ hτ₀ hC₄
      hw_cont hw_psh hw_bounds
  have hcpt : ∀ c : ℝ, c < 0 → IsCompact {z ∈ Ω | w z ≤ c} :=
    isCompact_sublevel_of_infDist_lower_bound hΩ_open hΩ_bdd hw_glob_cont hsub
  obtain ⟨hadm, hpos_idx⟩ :=
    isLogHyperconvexExponent_of_collar_logLog_bound hd_pos hw_glob_cont hw_glob_psh hw_glob_neg
      hτ hδ0 hM₁ fun z hz hdz ↦ (hcollar z hz hdz).1
  have hhyp : IsHyperconvex Ω :=
    isHyperconvex_of_logHyperconvexityIndex_pos hn hΩ_open hΩ_bdd hΩ_ne hpos_idx
  exact ⟨τ, hτ, δ, ⟨hδ0, hδ_min.trans_le (min_le_right _ _)⟩, M₁, hM₁, M₂, hM₂, w,
    hw_glob_cont, hw_glob_psh, hw_glob_neg, hcpt, hcollar, hadm, hpos_idx, hhyp⟩

/-- **Global small-inradius Theorem 1.** When a nonempty bounded pseudoconvex
domain $\Omega \subseteq \mathbb{C}^n$ with Hölder boundary additionally satisfies
$\sup_{z \in \Omega} d_\Omega(z) \le \delta_{\max} < e^{-1}$, the two-sided double-logarithmic
estimate holds globally for all $z \in \Omega$. -/
theorem exists_global_doubleLog_exhaustion_of_infDist_le
    {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_psc : IsPseudoconvex Ω)
    (hΩ_hold : HasHolderBoundary Ω)
    (hδ_max : ∃ δ_max < Real.exp (-1), ∀ z ∈ Ω, Metric.infDist z (frontier Ω) ≤ δ_max) :
    ∃ τ : ℝ, 0 < τ ∧ ∃ M₁ : ℝ, 0 < M₁ ∧ ∃ M₂ : ℝ, 0 < M₂ ∧
      ∃ w : EuclideanSpace ℂ (Fin n) → ℝ,
        ContinuousOn w Ω ∧ IsPlurisubharmonicOn (fun z ↦ (w z : EReal)) Ω ∧
        (∀ z ∈ Ω, w z < 0) ∧
        (∀ c : ℝ, c < 0 → IsCompact {z ∈ Ω | w z ≤ c}) ∧
        ∀ z ∈ Ω,
          -M₁ / ((-Real.log (Metric.infDist z (frontier Ω))) ^ τ *
              Real.log (-Real.log (Metric.infDist z (frontier Ω)))) ≤ w z ∧
            w z ≤ -M₂ / ((-Real.log (Metric.infDist z (frontier Ω))) ^ τ *
              Real.log (-Real.log (Metric.infDist z (frontier Ω)))) := by
  let hn : 1 ≤ n := hΩ_hold.one_le_dim
  have hΩ_open : IsOpen Ω := hΩ_psc.isOpen
  have hΩ_proper : Ω ≠ Set.univ := isBounded_ne_univ hn hΩ_bdd
  have hd_pos : ∀ z ∈ Ω, 0 < Metric.infDist z (frontier Ω) := fun z hz ↦
    (infDist_frontier_eq_infDist_compl_of_isOpen hΩ_open hΩ_proper hz).2
  obtain ⟨δ_max, hδ_max_lt, hδ_max_le⟩ := hδ_max
  obtain ⟨τ, hτ, δ, ⟨hδ0, hδ_exp2⟩, M₁, hM₁, M₂, hM₂, w, hw_cont, hw_psh, hw_neg, hcpt,
    hcollar, _, _, _⟩ :=
    exists_collar_doubleLog_exhaustion_and_pos_logHyperconvexityIndex hΩ_ne hΩ_bdd hΩ_psc hΩ_hold
  have hδ_lt_exp1 : δ < Real.exp (-1) := hδ_exp2.trans (Real.exp_lt_exp.mpr (by norm_num))
  let K_int : Set (EuclideanSpace ℂ (Fin n)) := {z ∈ Ω | δ ≤ Metric.infDist z (frontier Ω)}
  have hK_cpt : IsCompact K_int := isCompact_inter_infDist_ge hΩ_open hΩ_bdd hδ0
  have hint_bds : ∃ K_lo : ℝ, 0 < K_lo ∧ ∃ κ_hi : ℝ, 0 < κ_hi ∧
      ∀ z ∈ Ω, δ ≤ Metric.infDist z (frontier Ω) → -K_lo ≤ w z ∧ w z ≤ -κ_hi := by
    rcases K_int.eq_empty_or_nonempty with hK_empty | hK_ne
    · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun z hz hge ↦ ?_⟩
      have hmem : z ∈ K_int := ⟨hz, hge⟩
      rw [hK_empty] at hmem
      exact hmem.elim
    · obtain ⟨z_min, hz_min_mem, hz_min⟩ :=
        hK_cpt.exists_isMinOn hK_ne (hw_cont.mono fun _ hz ↦ hz.1)
      obtain ⟨z_max, hz_max_mem, hz_max⟩ :=
        hK_cpt.exists_isMaxOn hK_ne (hw_cont.mono fun _ hz ↦ hz.1)
      let K_lo : ℝ := max (-w z_min) 1
      let κ_hi : ℝ := -w z_max
      have hK_lo_pos : 0 < K_lo := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      have hκ_hi_pos : 0 < κ_hi := neg_pos.mpr (hw_neg z_max hz_max_mem.1)
      refine ⟨K_lo, hK_lo_pos, κ_hi, hκ_hi_pos, fun z hz hge ↦ ?_⟩
      have hmem : z ∈ K_int := ⟨hz, hge⟩
      have h1 : w z_min ≤ w z := isMinOn_iff.mp hz_min z hmem
      have h2 : w z ≤ w z_max := isMaxOn_iff.mp hz_max z hmem
      exact ⟨by linarith [le_max_left (-w z_min) 1], by linarith⟩
  obtain ⟨K_lo, hK_lo, κ_hi, hκ_hi, hint⟩ := hint_bds
  obtain ⟨M₁', hM₁', M₂', hM₂', hglobal⟩ :=
    exists_global_bounds_of_le_exp_neg_one hτ hδ0 hδ_lt_exp1 hδ_max_lt hM₁ hM₂ hK_lo hκ_hi
      hd_pos hδ_max_le hcollar hint
  exact ⟨τ, hτ, M₁', hM₁', M₂', hM₂', w, hw_cont, hw_psh, hw_neg, hcpt, hglobal⟩

/-- **Positivity of the log-hyperconvexity index.** Every nonempty bounded pseudoconvex domain
$\Omega \subseteq \mathbb{C}^n$ with Hölder boundary satisfies `0 < logHyperconvexityIndex Ω`. -/
theorem logHyperconvexityIndex_pos_of_hasHolderBoundary
    {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_psc : IsPseudoconvex Ω)
    (hΩ_hold : HasHolderBoundary Ω) :
    0 < logHyperconvexityIndex Ω := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpos, _⟩ :=
    exists_collar_doubleLog_exhaustion_and_pos_logHyperconvexityIndex hΩ_ne hΩ_bdd hΩ_psc hΩ_hold
  exact hpos

/-- **Hyperconvexity of pseudoconvex Hölder domains.** Every nonempty bounded pseudoconvex domain
$\Omega \subseteq \mathbb{C}^n$ with Hölder boundary is hyperconvex. -/
theorem isHyperconvex_of_hasHolderBoundary
    {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_psc : IsPseudoconvex Ω)
    (hΩ_hold : HasHolderBoundary Ω) :
    IsHyperconvex Ω := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhyp⟩ :=
    exists_collar_doubleLog_exhaustion_and_pos_logHyperconvexityIndex hΩ_ne hΩ_bdd hΩ_psc hΩ_hold
  exact hhyp

end MainTheorems

section WitnessesAndErrata

private lemma one_fourth_le_exp_neg_one : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2)]
  have hmul := mul_self_le_mul_self (by norm_num) h1
  rw [← Real.exp_add] at hmul
  norm_num at hmul ⊢
  exact hmul

private lemma exp_neg_one_le_four_ninths : Real.exp (-1) ≤ 4 / 9 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2)]
  have hmul := mul_self_le_mul_self (by norm_num) h1
  rw [← Real.exp_add] at hmul
  norm_num at hmul
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 4) hmul
  rw [← Real.exp_neg] at hinv
  norm_num at hinv
  exact hinv

private lemma infDist_frontier_ball_radial {n : ℕ} (hn : 1 ≤ n) {R t : ℝ} (hR : 0 < R)
    (ht0 : 0 ≤ t) (htR : t < R) :
    Metric.infDist ((t : ℂ) • imagNormal hn)
        (frontier (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) R)) = R - t := by
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) := by
    refine ⟨⟨0, imagNormal hn, fun h ↦ ?_⟩⟩
    have hn0 := congrArg norm h.symm
    simp [norm_imagNormal hn] at hn0
  rw [frontier_ball (0 : EuclideanSpace ℂ (Fin n)) hR.ne']
  let q : EuclideanSpace ℂ (Fin n) := (R : ℂ) • imagNormal hn
  have hq_sph : q ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) R := by
    dsimp only [q]
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR, norm_imagNormal, mul_one]
  have hdist_q : dist ((t : ℂ) • imagNormal hn) q = R - t := by
    have hsub : (t : ℂ) • imagNormal hn - q = ((-(R - t) : ℝ) : ℂ) • imagNormal hn := by
      dsimp only [q]
      rw [← sub_smul]
      push_cast
      ring_nf
    rw [dist_eq_norm, hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (neg_neg_of_pos (sub_pos.mpr htR)), neg_neg, norm_imagNormal, mul_one]
  refine le_antisymm ((Metric.infDist_le_dist_of_mem hq_sph).trans_eq hdist_q) ?_
  refine (Metric.le_infDist ⟨q, hq_sph⟩).mpr fun x hx ↦ ?_
  rw [mem_sphere_zero_iff_norm] at hx
  have htri : ‖x‖ ≤ ‖(t : ℂ) • imagNormal hn‖ + ‖x - (t : ℂ) • imagNormal hn‖ :=
    norm_le_insert' x ((t : ℂ) • imagNormal hn)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0, norm_imagNormal,
    mul_one] at htri
  rw [dist_comm, dist_eq_norm]
  linarith

/-- **Joint intended-domain non-vacuity witness.** For every $n \ge 1$, the Euclidean ball
`Metric.ball (0 : EuclideanSpace ℂ (Fin n)) (1 / 5)` jointly satisfies every hypothesis of both
`exists_collar_doubleLog_exhaustion_and_pos_logHyperconvexityIndex` and
`exists_global_doubleLog_exhaustion_of_infDist_le` (giving an explicit global double-logarithmic
exhaustion and `0 < logHyperconvexityIndex Ω`). -/
theorem exists_theorem_one_intended_domain_witness {n : ℕ} (hn : 1 ≤ n) :
    let Ω : Set (EuclideanSpace ℂ (Fin n)) := Metric.ball 0 (1 / 5)
    Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ IsPseudoconvex Ω ∧ HasHolderBoundary Ω ∧
      (∃ δ_max < Real.exp (-1), ∀ z ∈ Ω, Metric.infDist z (frontier Ω) ≤ δ_max) ∧
      0 < logHyperconvexityIndex Ω ∧ IsHyperconvex Ω := by
  intro Ω
  have hne : Ω.Nonempty := ⟨0, mem_ball_self (by norm_num)⟩
  have hbdd : Bornology.IsBounded Ω := isBounded_ball
  have hpsc : IsPseudoconvex Ω := isPseudoconvex_ball_euclideanSpace 0 (by norm_num)
  have hhold : HasHolderBoundary Ω := hasHolderBoundary_ball hn (by norm_num)
  have hδ_max : ∃ δ_max < Real.exp (-1), ∀ z ∈ Ω, Metric.infDist z (frontier Ω) ≤ δ_max := by
    refine ⟨1 / 5, lt_of_lt_of_le (by norm_num) one_fourth_le_exp_neg_one, fun z hz ↦ ?_⟩
    by_cases hz0 : z = 0
    · subst hz0
      have h0 := infDist_frontier_ball_radial hn (by norm_num : (0 : ℝ) < 1 / 5) le_rfl
        (by norm_num)
      dsimp only [Ω]
      simpa using h0.le
    · have : Nontrivial (EuclideanSpace ℂ (Fin n)) := by
        refine ⟨⟨0, imagNormal hn, fun h ↦ ?_⟩⟩
        have hn0 := congrArg norm h.symm
        simp [norm_imagNormal hn] at hn0
      rw [frontier_ball (0 : EuclideanSpace ℂ (Fin n)) (by norm_num)]
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hz_lt : ‖z‖ < 1 / 5 := mem_ball_zero_iff.mp hz
      let c : ℝ := (1 / 5 : ℝ) / ‖z‖
      have hc_pos : 0 < c := by dsimp only [c]; positivity
      let qz : EuclideanSpace ℂ (Fin n) := c • z
      have hqz_sph : qz ∈ Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) (1 / 5) := by
        dsimp only [qz]
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
        dsimp only [c]
        exact div_mul_cancel₀ _ hz_pos.ne'
      have hdist : dist z qz = 1 / 5 - ‖z‖ := by
        have hsub : z - qz = (1 - c) • z := by
          dsimp only [qz]
          rw [sub_smul, one_smul]
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs]
        have h1c_le : 1 - c ≤ 0 := by
          dsimp only [c]
          rw [sub_nonpos, one_le_div hz_pos]
          exact hz_lt.le
        rw [abs_of_nonpos h1c_le, neg_sub, sub_mul, one_mul]
        dsimp only [c]
        rw [div_mul_cancel₀ _ hz_pos.ne']
      refine (Metric.infDist_le_dist_of_mem hqz_sph).trans (hdist.trans_le ?_)
      linarith [norm_nonneg z]
  exact ⟨hne, hbdd, hpsc, hhold, hδ_max,
    logHyperconvexityIndex_pos_of_hasHolderBoundary hne hbdd hpsc hhold,
    isHyperconvex_of_hasHolderBoundary hne hbdd hpsc hhold⟩

/-- **Source erratum counterexample (`log-hyper.tex:254–257`).** For every
$n \ge 1$, `Ω = Metric.ball (0 : EuclideanSpace ℂ (Fin n)) (1 / 2)` satisfies every standing
assumption of Theorem 1 (`Ω.Nonempty`, `Bornology.IsBounded Ω`, `IsPseudoconvex Ω`, and
`HasHolderBoundary Ω`), yet for every $\tau, M_1 > 0$ and every continuous function $w$ on
$\Omega$, there exists a point $z \in \Omega$ with $e^{-1} < d_\Omega(z) < 1 / 2$ (strictly
negative nonzero denominator) where the lower bound of `\label{eq:2.41}` fails. -/
theorem counterexample_global_doubleLog_estimate_ball_half {n : ℕ} (hn : 1 ≤ n) :
    let Ω : Set (EuclideanSpace ℂ (Fin n)) := Metric.ball 0 (1 / 2)
    Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ IsPseudoconvex Ω ∧ HasHolderBoundary Ω ∧
      ∀ {τ M₁ : ℝ} {w : EuclideanSpace ℂ (Fin n) → ℝ},
        0 < τ → 0 < M₁ → ContinuousOn w Ω →
        ∃ z ∈ Ω, Real.exp (-1) < Metric.infDist z (frontier Ω) ∧
          Metric.infDist z (frontier Ω) < 1 / 2 ∧
          w z < -M₁ / ((-Real.log (Metric.infDist z (frontier Ω))) ^ τ *
            Real.log (-Real.log (Metric.infDist z (frontier Ω)))) := by
  intro Ω
  have hne : Ω.Nonempty := ⟨0, mem_ball_self (by norm_num)⟩
  have hbdd : Bornology.IsBounded Ω := isBounded_ball
  have hpsc : IsPseudoconvex Ω := isPseudoconvex_ball_euclideanSpace 0 (by norm_num)
  have hhold : HasHolderBoundary Ω := hasHolderBoundary_ball hn (by norm_num)
  refine ⟨hne, hbdd, hpsc, hhold, fun {τ M₁ w} hτ hM₁ hw_cont ↦ ?_⟩
  have hexp_lt_half : Real.exp (-1) < 1 / 2 :=
    exp_neg_one_le_four_ninths.trans_lt (by norm_num)
  let r₀ : ℝ := 1 / 2 - Real.exp (-1)
  have hr₀_pos : 0 < r₀ := sub_pos.mpr hexp_lt_half
  have hr₀_le : r₀ ≤ 1 / 4 := by
    dsimp only [r₀]
    linarith [one_fourth_le_exp_neg_one]
  let z₀ : EuclideanSpace ℂ (Fin n) := (r₀ : ℂ) • imagNormal hn
  let K : Set (EuclideanSpace ℂ (Fin n)) := Metric.closedBall z₀ (r₀ / 2)
  have hK_sub : K ⊆ Ω := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    have hdz : ‖z - z₀‖ ≤ r₀ / 2 := mem_closedBall_iff_norm.mp hz
    have hz₀_norm : ‖z₀‖ = r₀ := by
      dsimp only [z₀]
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr₀_pos, norm_imagNormal,
        mul_one]
    have htri : ‖z‖ ≤ ‖z₀‖ + ‖z - z₀‖ := norm_le_insert' z z₀
    linarith
  have hK_cpt : IsCompact K := isCompact_closedBall z₀ (r₀ / 2)
  have hK_ne : K.Nonempty := ⟨z₀, mem_closedBall_self (half_pos hr₀_pos).le⟩
  obtain ⟨z_max, _, hz_max⟩ := hK_cpt.exists_isMaxOn hK_ne (hw_cont.mono hK_sub)
  let M : ℝ := max (w z_max) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlog_r₀_pos : 0 < Real.log (1 + r₀ / 2) := Real.log_pos (by linarith)
  let η : ℝ := min (1 / 4) (min (Real.log (1 + r₀ / 2) / 2) (M₁ / (4 * M)))
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (half_pos hlog_r₀_pos) (by positivity))
  have hη_le_quarter : η ≤ 1 / 4 := min_le_left _ _
  have hη_lt_log : η < Real.log (1 + r₀ / 2) :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hlog_r₀_pos)
  have hη_le_M : η ≤ M₁ / (4 * M) := (min_le_right _ _).trans (min_le_right _ _)
  let d_η : ℝ := Real.exp (-1 + η)
  have hd_η_gt : Real.exp (-1) < d_η := Real.exp_lt_exp.mpr (by linarith)
  have hd_η_lt : d_η < Real.exp (-1) + r₀ / 2 := by
    have hexp_η : Real.exp η < 1 + r₀ / 2 := by
      have h := Real.exp_lt_exp.mpr hη_lt_log
      rwa [Real.exp_log (by linarith)] at h
    have heq : d_η = Real.exp (-1) * Real.exp η := Real.exp_add (-1) η
    have hmul : Real.exp (-1) * Real.exp η < Real.exp (-1) * (1 + r₀ / 2) :=
      mul_lt_mul_of_pos_left hexp_η (Real.exp_pos _)
    nlinarith [Real.exp_pos (-1), hexp_lt_half]
  let t : ℝ := 1 / 2 - d_η
  have ht_pos : 0 < t := by
    have hr₀_eq : r₀ = 1 / 2 - Real.exp (-1) := rfl
    dsimp only [t]
    linarith
  have ht_lt_half : t < 1 / 2 := by dsimp [t]; linarith [Real.exp_pos (-1 + η)]
  let z_η : EuclideanSpace ℂ (Fin n) := (t : ℂ) • imagNormal hn
  have hz_η_mem_K : z_η ∈ K := by
    rw [mem_closedBall_iff_norm]
    have hsub : z_η - z₀ = ((t - r₀ : ℝ) : ℂ) • imagNormal hn := by
      dsimp only [z_η, z₀]
      rw [← sub_smul]
      push_cast
      ring_nf
    rw [hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_imagNormal, mul_one]
    have hdiff : t - r₀ = Real.exp (-1) - d_η := by dsimp [t, r₀]; ring
    rw [hdiff, abs_of_neg (sub_neg.mpr hd_η_gt)]
    linarith
  have hz_η_mem_Ω : z_η ∈ Ω := hK_sub hz_η_mem_K
  have hd_eq : Metric.infDist z_η (frontier Ω) = d_η := by
    dsimp only [Ω, z_η]
    simpa [t] using infDist_frontier_ball_radial hn (by norm_num : (0 : ℝ) < 1 / 2) ht_pos.le
      ht_lt_half
  have hw_le_M : w z_η ≤ M :=
    (isMaxOn_iff.mp hz_max z_η hz_η_mem_K).trans (le_max_left _ _)
  have h1η_pos : 0 < 1 - η := by linarith
  have h1η_lt1 : 1 - η < 1 := by linarith
  have hnlog_eq : -Real.log d_η = 1 - η := by
    dsimp only [d_η]
    rw [Real.log_exp]
    ring
  have hrpow_le1 : (1 - η) ^ τ ≤ 1 := Real.rpow_le_one h1η_pos.le h1η_lt1.le hτ.le
  have hrpow_pos : 0 < (1 - η) ^ τ := Real.rpow_pos_of_pos h1η_pos τ
  have hlog_neg : Real.log (1 - η) < 0 := Real.log_neg h1η_pos h1η_lt1
  have hneg_log_le : -Real.log (1 - η) ≤ 2 * η := by
    have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1η_pos)
    rw [Real.log_inv] at h1
    have hinv_sub : (1 - η)⁻¹ - 1 = η / (1 - η) := by field_simp [h1η_pos.ne']; ring
    have hdiv_le : η / (1 - η) ≤ η / (1 / 2) :=
      div_le_div_of_nonneg_left hη_pos.le (by norm_num) (by linarith)
    linarith
  have hden_neg : (1 - η) ^ τ * Real.log (1 - η) < 0 := mul_neg_of_pos_of_neg hrpow_pos hlog_neg
  have hneg_den_le : -((1 - η) ^ τ * Real.log (1 - η)) ≤ 2 * η := by
    have h1 : -Real.log (1 - η) ≤ 2 * η := hneg_log_le
    have h2 : (1 - η) ^ τ * (-Real.log (1 - η)) ≤ 1 * (2 * η) :=
      mul_le_mul hrpow_le1 h1 (neg_pos.mpr hlog_neg).le zero_le_one
    linarith
  have hneg_den_pos : 0 < -((1 - η) ^ τ * Real.log (1 - η)) := neg_pos.mpr hden_neg
  have hfrac_gt : M < -M₁ / ((1 - η) ^ τ * Real.log (1 - η)) := by
    have heq_neg : -M₁ / ((1 - η) ^ τ * Real.log (1 - η)) =
        M₁ / -((1 - η) ^ τ * Real.log (1 - η)) := by
      rw [neg_div, ← div_neg]
    rw [heq_neg, lt_div_iff₀ hneg_den_pos]
    have hprod_le : M * (2 * η) ≤ M₁ / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hη_le_M hM_pos.le
      have hsimp : M * (M₁ / (4 * M)) = M₁ / 4 := by field_simp [hM_pos.ne']
      linarith
    have hM_mul_le : M * -((1 - η) ^ τ * Real.log (1 - η)) ≤ M * (2 * η) :=
      mul_le_mul_of_nonneg_left hneg_den_le hM_pos.le
    linarith
  refine ⟨z_η, hz_η_mem_Ω, hd_eq ▸ hd_η_gt, hd_eq ▸ by dsimp [r₀] at hd_η_lt; linarith, ?_⟩
  rw [hd_eq, hnlog_eq]
  linarith

/-- **Source erratum counterexample for negative functions (`log-hyper.tex:254–257`).** On `Ω =
Metric.ball (0 : EuclideanSpace ℂ (Fin n)) (1 / 2)` ($1 \le n$),
at the origin $z = 0 \in \Omega$ we have $d_\Omega(0) = 1 / 2 \in (e^{-1}, 1)$, so for every
$\tau \in \mathbb{R}$, $M_1 > 0$, and $w(0) \le 0$, the denominator
$(-\log d_\Omega(0))^\tau \log(-\log d_\Omega(0))$ is strictly negative and the lower bound of
`\label{eq:2.41}` is strictly positive, contradicting $w(0) \le 0$. -/
theorem counterexample_global_doubleLog_estimate_negative_ball_half {n : ℕ} (hn : 1 ≤ n)
    {τ M₁ : ℝ} (hM₁ : 0 < M₁) {w : EuclideanSpace ℂ (Fin n) → ℝ}
    (hw0 : w 0 ≤ 0) :
    let Ω : Set (EuclideanSpace ℂ (Fin n)) := Metric.ball 0 (1 / 2)
    (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω ∧
      w 0 < -M₁ / ((-Real.log (Metric.infDist 0 (frontier Ω))) ^ τ *
        Real.log (-Real.log (Metric.infDist 0 (frontier Ω)))) := by
  intro Ω
  have h0_mem : (0 : EuclideanSpace ℂ (Fin n)) ∈ Ω := mem_ball_self (by norm_num)
  have hd0 : Metric.infDist 0 (frontier Ω) = 1 / 2 := by
    dsimp only [Ω]
    simpa using infDist_frontier_ball_radial hn (by norm_num : (0 : ℝ) < 1 / 2) le_rfl (by norm_num)
  have hlog_eq : -Real.log (1 / 2 : ℝ) = Real.log 2 := by
    rw [one_div, Real.log_inv, neg_neg]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h2_lt_exp : (2 : ℝ) < Real.exp 1 := by
      have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2)]
      have hmul := mul_self_le_mul_self (by norm_num) h1
      rw [← Real.exp_add] at hmul
      norm_num at hmul
      linarith
    simpa using Real.log_lt_log zero_lt_two h2_lt_exp
  have hden_neg : (Real.log 2) ^ τ * Real.log (Real.log 2) < 0 :=
    mul_neg_of_pos_of_neg (Real.rpow_pos_of_pos hlog2_pos τ) (Real.log_neg hlog2_pos hlog2_lt1)
  have hfrac_pos : 0 < -M₁ / ((Real.log 2) ^ τ * Real.log (Real.log 2)) := by
    rw [neg_div, ← div_neg]
    exact div_pos hM₁ (neg_pos.mpr hden_neg)
  refine ⟨h0_mem, ?_⟩
  rw [hd0, hlog_eq]
  linarith

end WitnessesAndErrata

end Papers.arxiv_2402_05047
