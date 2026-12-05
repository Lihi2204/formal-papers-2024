module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuping Gao, Songling Shan, Guanghui Wang,
   "Vertex‐Distinguishing and Sum‐Distinguishing Edge Coloring of Regular Graphs",
   arXiv:2412.05352v1, https://arxiv.org/abs/2412.05352, DOI: https://doi.org/10.1002/jgt.70049.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.CompleteDistinguishing
public import Papers.arxiv_2412_05352.EngineStep3
public import Papers.arxiv_2412_05352.EngineStep45
public import Papers.arxiv_2412_05352.InitialStepVD
public import Papers.arxiv_2412_05352.RecoloringSD

/-!
# Vertex-Distinguishing and Sum-Distinguishing Edge Coloring of Dense Regular Graphs

This module assembles the unified six-step proof of Theorem 1.2 (`\label{thm}`) of Gao, Shan, and
Wang (`arXiv:2412.05352v1`) under standard Lean axioms, together with the paper's cited complete-
graph benchmark (`\label{prop2}`), bipartite chromatic-index interface (`\label{konig}`),
confirmation of the Burris–Schelp conjecture (`\label{conj1-3}`) on the dense even-order regular
graphs of Theorem 1.2(i), and an intended-domain non-complete regular graph witness (`G ≠ ⊤`)
jointly inhabiting all hypotheses of both branches of Theorem 1.2.

## Main declarations

- `Papers.«arxiv-2412.05352».chromaticNumber_lineGraph_eq_maxDegree_of_isBipartite`: König's
  theorem (`\label{konig}`) stated directly for `G.IsBipartite`.
- `Papers.«arxiv-2412.05352».vdChromaticIndex_and_sdChromaticIndex_complete`: Mahéo–Saclé theorem
  (`\label{prop2}`) on complete graphs of order `n ≥ 3`.
- `Papers.«arxiv-2412.05352».exists_regular_precoloring_extension`: unified Steps 1–5 multigraph
  precoloring-completion engine of Section 3.
- `Papers.«arxiv-2412.05352».vdChromaticIndex_eq_add_two_of_dense_regular` and
  `Papers.«arxiv-2412.05352».exists_threshold_vdChromaticIndex_eq_add_two`: Theorem 1.2(i)
  (`\label{thm}`(i), explicit threshold and existential `n₀` forms).
- `Papers.«arxiv-2412.05352».burrisSchelpConjectureFor_of_dense_regular`: confirmation of
  Conjecture 1.1 (`\label{conj1-3}`, `SimpleGraph.BurrisSchelpConjectureFor`) for dense even-order
  regular graphs.
- `Papers.«arxiv-2412.05352».sdChromaticIndex_eq_add_two_of_two_thirds_regular` and
  `Papers.«arxiv-2412.05352».exists_threshold_sdChromaticIndex_eq_add_two`: Theorem 1.2(ii)
  (`\label{thm}`(ii), explicit threshold and existential `n₀` forms).
- `Papers.«arxiv-2412.05352».vdChromaticIndex_and_sdChromaticIndex_regular`: combined two-part
  statement of Theorem 1.2 (`\label{thm}`).
- `Papers.«arxiv-2412.05352».cocktailPartyGraph` and
  `Papers.«arxiv-2412.05352».cocktailPartyGraph_vd_and_sd`: non-complete `(2 * m - 2)`-regular
  graph on `Fin (2 * m)` jointly satisfying all hypotheses of Theorem 1.2(i) and (ii).

## Source correspondence

- `arxiv.tex`: Conjecture 1.1 (`\label{conj1-3}`, lines 162–163),
  Theorem 1.2 (`\label{thm}`, lines 171–179), Theorem 1.3 (`\label{prop2}`, lines 188–194),
  Theorem 2.2 (`\label{konig}`, lines 227–229), and Section 3 synthesis (lines 410–429, 755–1050).
-/

public section

namespace Papers.arxiv_2412_05352

universe u

open Finset Set SimpleGraph
open scoped Graph

/-! ### 1. Bipartite Chromatic Index and Complete-Graph Benchmarks -/

/-- König's edge-coloring theorem on finite bipartite simple graphs: `χ'(G) = Δ(G)`. -/
theorem chromaticNumber_lineGraph_eq_maxDegree_of_isBipartite {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hbip : G.IsBipartite) :
    G.lineGraph.chromaticNumber = (G.maxDegree : ℕ∞) :=
  hbip.chromaticNumber_lineGraph_eq_maxDegree

/-- Mahéo–Saclé theorem for complete graphs `⊤` on `n = Fintype.card V ≥ 3` vertices: both
`χ'_{vd}(K_V)` and `χ'_{sd}(K_V)` equal `n` when `n` is odd and `n + 1` when `n` is even. -/
theorem vdChromaticIndex_and_sdChromaticIndex_complete {V : Type u} [Fintype V]
    (hcard : 3 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).vdChromaticIndex =
      (if Odd (Fintype.card V) then (Fintype.card V : ℕ∞) else (Fintype.card V + 1 : ℕ∞)) ∧
    (⊤ : SimpleGraph V).sdChromaticIndex =
      (if Odd (Fintype.card V) then (Fintype.card V : ℕ∞) else (Fintype.card V + 1 : ℕ∞)) :=
  ⟨vdChromaticIndex_top hcard, sdChromaticIndex_top hcard⟩

private lemma degree_top_eq_card_sub_one {V : Type u} [Fintype V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] (v : V) :
    (⊤ : SimpleGraph V).degree v = Fintype.card V - 1 := by
  classical
  have hnb : (⊤ : SimpleGraph V).neighborFinset v = Finset.univ.erase v := by
    ext w; simp [eq_comm]
  rw [← (⊤ : SimpleGraph V).card_neighborFinset_eq_degree, hnb,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma vd_and_sd_eq_add_two_of_eq_top {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hcard : 4 ≤ Fintype.card V) (heven : Even (Fintype.card V))
    (hreg : G.IsRegularOfDegree d) (htop : G = ⊤) :
    G.vdChromaticIndex = (d + 2 : ℕ∞) ∧ G.sdChromaticIndex = (d + 2 : ℕ∞) := by
  subst htop
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩ := hne
  have hd_eq : d = Fintype.card V - 1 := by
    have h1 := hreg v₀
    rw [degree_top_eq_card_sub_one v₀] at h1
    exact h1.symm
  have hd2 : (Fintype.card V + 1 : ℕ∞) = (d + 2 : ℕ∞) := by
    have hn : Fintype.card V + 1 = d + 2 := by omega
    exact_mod_cast hn
  have hnot_odd : ¬ Odd (Fintype.card V) := Nat.not_odd_iff_even.mpr heven
  have hcard3 : 3 ≤ Fintype.card V := by omega
  refine ⟨?_, ?_⟩
  · simp [vdChromaticIndex_top hcard3, hnot_odd, hd2]
  · simp [sdChromaticIndex_top hcard3, hnot_odd, hd2]

/-! ### 2. Unified Multigraph Precoloring-Completion Engine (Steps 1–5) -/

/-- Unified regular precoloring-completion engine: given a loopless `dstar`-regular multigraph
`Gstar` on `2 * m` vertices (`m ≥ engineThreshold ε`, `dstar ≥ (1 + ε) * m`) that is simple outside
an edge subset `E_Q` of maximum vertex incidence at most `3`, any proper `P`-valued precoloring
`φ₀` of `E_Q` (`|P| = dstar`) using each color at most `4` times and at most `dstar / 2 + 20`
colors in total extends to a proper `P`-valued edge coloring of all of `Gstar`. -/
theorem exists_regular_precoloring_extension {ε : ℝ} (hε0 : 0 < ε) {m dstar : ℕ}
    (hm : engineThreshold ε ≤ m) (hdstar : (1 + ε) * (m : ℝ) ≤ (dstar : ℝ))
    {V β : Type*} [Fintype V] (hcardV : Fintype.card V = 2 * m)
    (Gstar : Graph V β) [Gstar.Loopless] [Finite E(Gstar)]
    (hV : V(Gstar) = Set.univ) (hreg : ∀ v : V, Gstar.incidenceCount v = dstar)
    (E_Q : Finset E(Gstar))
    (hSimpleOut : ∀ e₁ e₂ : E(Gstar), e₁ ∉ E_Q → e₂ ∉ E_Q →
      ∀ x y : V, Gstar.IsLink e₁.1 x y → Gstar.IsLink e₂.1 x y → e₁ = e₂)
    (hdegQ : ∀ v : V, (by classical exact (E_Q.filter fun e ↦ Gstar.Inc e.1 v).card) ≤ 3)
    (P : Finset ℕ) (hcardP : P.card = dstar) (φ₀ : E_Q → ℕ)
    (hφ₀_mem : ∀ e : E_Q, φ₀ e ∈ P)
    (hφ₀_proper : ∀ e₁ e₂ : E_Q, ∀ v : V, e₁ ≠ e₂ →
      Gstar.Inc e₁.1.1 v → Gstar.Inc e₂.1.1 v → φ₀ e₁ ≠ φ₀ e₂)
    (hφ₀_mult : ∀ c : ℕ, (Finset.univ.filter fun e : E_Q ↦ φ₀ e = c).card ≤ 4)
    (hφ₀_range : (Finset.univ.image φ₀).card ≤ dstar / 2 + 20) :
    ∃ φ : Gstar.EdgeColoring ℕ,
      (∀ e : E(Gstar), φ e ∈ P) ∧ (∀ e : E_Q, φ e.1 = φ₀ e) := by
  classical
  let _ : Fintype E(Gstar) := Fintype.ofFinite E(Gstar)
  obtain ⟨A, B, hdisj, hunion, hAcard, hBcard, hdegAB, hEA_eq_EB⟩ :=
    exists_step1_equitable_bipartition hm hcardV Gstar hV hreg E_Q hSimpleOut hdegQ
  obtain ⟨C₂, hC₂_sub, hC₂_card, _, c₀, φ₂, hc₀_val, hφ₂_prop, hφ₂_some, _, hφ₂_eq9, hφ₂_sum⟩ :=
    exists_step2_balanced_extension hε0 hm hdstar hcardV Gstar hV hdisj hunion hdegAB
      E_Q hSimpleOut hdegQ P hcardP φ₀ hφ₀_mem hφ₀_proper hφ₀_mult hφ₀_range
  have hc₀_mult (α : C₂) : (Finset.univ.filter fun e : E_Q ↦ c₀ e = α).card ≤ 4 := by
    have heq : (Finset.univ.filter fun e : E_Q ↦ c₀ e = α) =
        (Finset.univ.filter fun e : E_Q ↦ φ₀ e = α.1) := by
      ext e; simp [Subtype.ext_iff, hc₀_val]
    rw [heq]; exact hφ₀_mult α.1
  obtain ⟨φ₃, hφ₃_prop, hφ₃_pm, hR_card_eq, hRA_lt, hrDeg₃, hcolCross₃⟩ :=
    exists_step3_perfect_matchings hε0 hm hdstar hcardV Gstar hV hdisj hunion hAcard hBcard
      hdegAB hEA_eq_EB E_Q hSimpleOut hC₂_card c₀ hc₀_mult φ₂ hφ₂_prop hφ₂_some hφ₂_eq9 hφ₂_sum
  have hncard_rDeg (S : Finset V) (v : V) :
      Set.ncard {e : E(Gstar) | e ∈ uncoloredInternal Gstar S φ₃ ∧ Gstar.Inc e.1 v} =
        rDeg Gstar S φ₃ v := by
    rw [rDeg_def, ← Set.ncard_coe_finset]
    congr 1; ext e; simp
  have hncard_cross (v : V) :
      Set.ncard {e : E(Gstar) |
          e ∈ crossEdges Gstar A B ∧ Gstar.Inc e.1 v ∧ (φ₃ e).isSome} =
        coloredCrossDeg Gstar A B φ₃ v := by
    rw [coloredCrossDeg_def, ← Set.ncard_coe_finset]
    congr 1; ext e; simp
  exact exists_step4_and_step5_completion hε0 hm hdstar Gstar hreg hdisj hunion hAcard hBcard
    hdegAB E_Q hSimpleOut P hcardP φ₀ hC₂_sub hC₂_card c₀ hc₀_val φ₃ hφ₃_prop hφ₃_pm
    (fun _ ↦ mem_uncoloredInternal) (fun _ ↦ mem_uncoloredInternal) hR_card_eq hRA_lt
    (fun v ↦ by rw [hncard_rDeg]; exact (hrDeg₃ v).1)
    (fun v ↦ by rw [hncard_rDeg]; exact (hrDeg₃ v).2)
    (fun v ↦ by rw [hncard_cross]; exact hcolCross₃ v)

private lemma twenty_le_engineThreshold (ε : ℝ) : 20 ≤ engineThreshold ε := by
  have h : (210 * 4 ^ 8) ^ 3 + 1 ≤ engineThreshold ε :=
    partition_bound_le_of_engineThreshold (le_rfl : engineThreshold ε ≤ engineThreshold ε)
  omega

/-! ### 3. Main Results: Vertex-Distinguishing and Sum-Distinguishing Chromatic Index -/

/-- Explicit-threshold vertex-distinguishing theorem: for any `ε > 0`, every `d`-regular graph `G`
on an even number `n = Fintype.card V ≥ 2 * engineThreshold ε` of vertices with
`d ≥ (1 + ε) * n / 2` satisfies `χ'_{vd}(G) = d + 2`. -/
theorem vdChromaticIndex_eq_add_two_of_dense_regular {ε : ℝ} (hε0 : 0 < ε)
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hn : 2 * engineThreshold ε ≤ Fintype.card V) (heven : Even (Fintype.card V))
    (hd : (1 + ε) * (Fintype.card V : ℝ) / 2 ≤ (d : ℝ)) (hreg : G.IsRegularOfDegree d) :
    G.vdChromaticIndex = (d + 2 : ℕ∞) := by
  have h20 : 20 ≤ engineThreshold ε := twenty_le_engineThreshold ε
  by_cases htop : G = ⊤
  · exact (vd_and_sd_eq_add_two_of_eq_top (by omega) heven hreg htop).1
  · obtain ⟨m, hm_eq⟩ := heven
    have hcardV : Fintype.card V = 2 * m := by omega
    have hm : engineThreshold ε ≤ m := by omega
    have hm20 : 20 ≤ m := le_trans h20 hm
    have hd_m_real : (1 + ε) * (m : ℝ) ≤ (d : ℝ) := by
      rw [hcardV] at hd; push_cast at hd; linarith
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hεm_pos : 0 < ε * (m : ℝ) := mul_pos hε0 hm_pos
    have hm_le_d : m ≤ d := by exact_mod_cast (show (m : ℝ) ≤ (d : ℝ) by linarith)
    have hd1 : 1 ≤ d := by omega
    have hlow : (d + 2 : ℕ∞) ≤ G.vdChromaticIndex :=
      G.add_two_le_vdChromaticIndex_of_isRegularOfDegree hreg hd1 htop
    have hdstar : (1 + ε) * (m : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by push_cast; linarith
    obtain ⟨Gstar, hLoop, hFinE, hDecE, E_Q, φ₀, hV, hregS, hSimpleOut, hdegQ,
        hφ₀_mem, hφ₀_proper, hφ₀_mult, hφ₀_range, hcont⟩ :=
      exists_vd_augmented_setup hcardV hm20 hm_le_d G hreg
    let _ : Gstar.Loopless := hLoop
    let _ : Fintype E(Gstar) := hFinE
    let _ : DecidableEq E(Gstar) := hDecE
    have hcardP : (Finset.Icc 1 (d + 2)).card = d + 2 := by simp
    obtain ⟨φ, hφ_mem, hφ_ext⟩ :=
      exists_regular_precoloring_extension hε0 hm hdstar hcardV Gstar hV hregS E_Q hSimpleOut
        hdegQ (Finset.Icc 1 (d + 2)) hcardP φ₀ hφ₀_mem hφ₀_proper hφ₀_mult hφ₀_range
    obtain ⟨ψ, hψ⟩ := hcont φ hφ_mem hφ_ext
    have hup : G.vdChromaticIndex ≤ (d + 2 : ℕ∞) := by
      simpa using vdChromaticIndex_le_of_isVDEdgeKColoring hψ
    exact le_antisymm hup hlow

/-- Existential-threshold vertex-distinguishing theorem: for any `ε > 0`, there exists `n₀ : ℕ`
such that every `d`-regular graph `G` on an even number `n ≥ n₀` of vertices with
`d ≥ (1 + ε) * n / 2` satisfies `χ'_{vd}(G) = d + 2`. -/
theorem exists_threshold_vdChromaticIndex_eq_add_two {ε : ℝ} (hε0 : 0 < ε) :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
      n₀ ≤ Fintype.card V →
      Even (Fintype.card V) →
      (1 + ε) * (Fintype.card V : ℝ) / 2 ≤ (d : ℝ) →
      G.IsRegularOfDegree d →
      G.vdChromaticIndex = (d + 2 : ℕ∞) :=
  ⟨2 * engineThreshold ε, fun {_} _ G _ {_} hn heven hd hreg ↦
    vdChromaticIndex_eq_add_two_of_dense_regular hε0 G hn heven hd hreg⟩

/-- Confirmation of the Burris–Schelp conjecture (`G.BurrisSchelpConjectureFor`) on all dense
even-order regular graphs covered by `vdChromaticIndex_eq_add_two_of_dense_regular`. -/
theorem burrisSchelpConjectureFor_of_dense_regular {ε : ℝ} (hε0 : 0 < ε)
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hn : 2 * engineThreshold ε ≤ Fintype.card V) (heven : Even (Fintype.card V))
    (hd : (1 + ε) * (Fintype.card V : ℝ) / 2 ≤ (d : ℝ)) (hreg : G.IsRegularOfDegree d) :
    G.BurrisSchelpConjectureFor := by
  by_cases htop : G = ⊤
  · subst htop; exact burrisSchelpConjectureFor_top
  · rw [burrisSchelpConjectureFor_iff_le]
    intro _
    have h20 : 20 ≤ engineThreshold ε := twenty_le_engineThreshold ε
    have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      have : 0 < Fintype.card V := by omega
      positivity
    have hd_pos_real : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (by positivity) hd
    have hd1 : 1 ≤ d := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by
      intro hd0; rw [hd0, Nat.cast_zero] at hd_pos_real; exact lt_irrefl 0 hd_pos_real))
    have hbs : d + 2 ≤ G.burrisSchelpBound :=
      G.add_two_le_burrisSchelpBound_of_isRegularOfDegree hreg hd1 htop
    rw [vdChromaticIndex_eq_add_two_of_dense_regular hε0 G hn heven hd hreg]
    have hle : (d + 2 : ℕ) ≤ G.burrisSchelpBound + 1 := by omega
    exact_mod_cast hle

/-- Explicit-threshold sum-distinguishing theorem: every `d`-regular graph `G` on an even number
`n = Fintype.card V ≥ 2 * engineThreshold (1 / 3)` of vertices with `d ≥ 2 * n / 3` satisfies
`χ'_{sd}(G) = d + 2`. -/
theorem sdChromaticIndex_eq_add_two_of_two_thirds_regular
    {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hn : 2 * engineThreshold (1 / 3) ≤ Fintype.card V) (heven : Even (Fintype.card V))
    (hd : 2 * (Fintype.card V : ℝ) / 3 ≤ (d : ℝ)) (hreg : G.IsRegularOfDegree d) :
    G.sdChromaticIndex = (d + 2 : ℕ∞) := by
  have h20 : 20 ≤ engineThreshold (1 / 3) := twenty_le_engineThreshold (1 / 3)
  by_cases htop : G = ⊤
  · exact (vd_and_sd_eq_add_two_of_eq_top (by omega) heven hreg htop).2
  · obtain ⟨m, hm_eq⟩ := heven
    have hcardV : Fintype.card V = 2 * m := by omega
    have hm : engineThreshold (1 / 3) ≤ m := by omega
    have hm20 : 20 ≤ m := le_trans h20 hm
    have hd_2m : (2 : ℝ) * (2 * m : ℝ) / 3 ≤ (d : ℝ) := by
      rw [hcardV] at hd; push_cast at hd ⊢; linarith
    have hdstar : (1 + (1 : ℝ) / 3) * (m : ℝ) ≤ (d : ℝ) := by linarith
    have hd1 : 1 ≤ d := by
      have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      exact_mod_cast (show (1 : ℝ) ≤ (d : ℝ) by linarith)
    have hlow : (d + 2 : ℕ∞) ≤ G.sdChromaticIndex :=
      G.add_two_le_sdChromaticIndex_of_isRegularOfDegree hreg hd1 htop
    obtain ⟨hLoop, hFinE, hDecE, E_Q, P, φ₀, hV, hregS, hSimpleOut, hdegQ, hcardP,
        hφ₀_mem, hφ₀_proper, hφ₀_mult, hφ₀_range, hcont⟩ :=
      exists_sd_precoloring_setup hcardV hm20 hd_2m G hreg
    let _ : (Graph.ofSimpleGraph G).Loopless := hLoop
    let _ : Fintype E(Graph.ofSimpleGraph G) := hFinE
    let _ : DecidableEq E(Graph.ofSimpleGraph G) := hDecE
    obtain ⟨φ, hφ_mem, hφ_ext⟩ :=
      exists_regular_precoloring_extension (by norm_num : (0 : ℝ) < 1 / 3) hm hdstar hcardV
        (Graph.ofSimpleGraph G) hV hregS E_Q hSimpleOut hdegQ P hcardP φ₀
        hφ₀_mem hφ₀_proper hφ₀_mult hφ₀_range
    obtain ⟨ψ, hψ⟩ := hcont φ hφ_mem hφ_ext
    have hup : G.sdChromaticIndex ≤ (d + 2 : ℕ∞) := by
      simpa using sdChromaticIndex_le_of_isSDEdgeKColoring hψ
    exact le_antisymm hup hlow

/-- Existential-threshold sum-distinguishing theorem: there exists `n₀ : ℕ` such that every
`d`-regular graph `G` on an even number `n ≥ n₀` of vertices with `d ≥ 2 * n / 3` satisfies
`χ'_{sd}(G) = d + 2`. -/
theorem exists_threshold_sdChromaticIndex_eq_add_two :
    ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
      n₀ ≤ Fintype.card V →
      Even (Fintype.card V) →
      2 * (Fintype.card V : ℝ) / 3 ≤ (d : ℝ) →
      G.IsRegularOfDegree d →
      G.sdChromaticIndex = (d + 2 : ℕ∞) :=
  ⟨2 * engineThreshold (1 / 3), fun {_} _ G _ {_} hn heven hd hreg ↦
    sdChromaticIndex_eq_add_two_of_two_thirds_regular G hn heven hd hreg⟩

/-- Combined main theorem on vertex-distinguishing and sum-distinguishing chromatic indices of
sufficiently large even-order dense regular graphs:
(i) for any `0 < ε < 1`, there exists `n₀ ∈ ℕ` such that every `d`-regular graph `G` on an even
number `n ≥ n₀` of vertices with `d ≥ (1 + ε) * n / 2` satisfies `χ'_{vd}(G) = d + 2`;
(ii) there exists `n₀ ∈ ℕ` such that every `d`-regular graph `G` on an even number `n ≥ n₀` of
vertices with `d ≥ 2 * n / 3` satisfies `χ'_{sd}(G) = d + 2`. -/
theorem vdChromaticIndex_and_sdChromaticIndex_regular :
    (∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
        n₀ ≤ Fintype.card V →
        Even (Fintype.card V) →
        (1 + ε) * (Fintype.card V : ℝ) / 2 ≤ (d : ℝ) →
        G.IsRegularOfDegree d →
        G.vdChromaticIndex = (d + 2 : ℕ∞)) ∧
    (∃ n₀ : ℕ, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
      n₀ ≤ Fintype.card V →
      Even (Fintype.card V) →
      2 * (Fintype.card V : ℝ) / 3 ≤ (d : ℝ) →
      G.IsRegularOfDegree d →
      G.sdChromaticIndex = (d + 2 : ℕ∞)) :=
  ⟨fun _ hε0 _ ↦ exists_threshold_vdChromaticIndex_eq_add_two hε0,
    exists_threshold_sdChromaticIndex_eq_add_two⟩

/-! ### 4. Intended-Domain Non-Complete Joint Inhabitation (`cocktailPartyGraph`) -/

/-- The cocktail party graph `K_{2m} \ M` on `Fin (2 * m)`: two vertices are adjacent iff they are
distinct and do not belong to the same consecutive pair `{2q, 2q + 1}`. For `m ≥ 2` it is a
non-complete `(2 * m - 2)`-regular simple graph on `2 * m` vertices. -/
def cocktailPartyGraph (m : ℕ) : SimpleGraph (Fin (2 * m)) where
  Adj u v := u ≠ v ∧ u.val / 2 ≠ v.val / 2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem cocktailPartyGraph_adj {m : ℕ} {u v : Fin (2 * m)} :
    (cocktailPartyGraph m).Adj u v ↔ u ≠ v ∧ u.val / 2 ≠ v.val / 2 := Iff.rfl

/-- Decidable adjacency relation on `cocktailPartyGraph m`. -/
instance instDecidableRelCocktailPartyGraphAdj (m : ℕ) :
    DecidableRel (cocktailPartyGraph m).Adj :=
  fun _ _ ↦ decidable_of_iff _ cocktailPartyGraph_adj.symm

private def cocktailMate {m : ℕ} (u : Fin (2 * m)) : Fin (2 * m) :=
  ⟨if u.val % 2 = 0 then u.val + 1 else u.val - 1, by
    have := u.isLt; split_ifs <;> omega⟩

private lemma cocktailMate_ne {m : ℕ} (u : Fin (2 * m)) : cocktailMate u ≠ u := by
  intro h
  have hv := congrArg Fin.val h
  dsimp [cocktailMate] at hv
  have := u.isLt
  split_ifs at hv <;> omega

private lemma div_two_eq_iff {m : ℕ} (u v : Fin (2 * m)) :
    u.val / 2 = v.val / 2 ↔ v = u ∨ v = cocktailMate u := by
  refine ⟨fun hdiv ↦ ?_, fun h ↦ ?_⟩
  · by_cases hvu : v = u
    · exact Or.inl hvu
    · right; apply Fin.ext; dsimp [cocktailMate]
      have hne : v.val ≠ u.val := Fin.val_ne_of_ne hvu
      split_ifs <;> omega
  · rcases h with rfl | rfl
    · rfl
    · dsimp [cocktailMate]; split_ifs <;> omega

/-- The cocktail party graph on `Fin (2 * m)` (`1 ≤ m`) is `(2 * m - 2)`-regular and
non-complete. -/
theorem isRegularOfDegree_and_ne_top_cocktailPartyGraph {m : ℕ} (hm : 1 ≤ m) :
    (cocktailPartyGraph m).IsRegularOfDegree (2 * m - 2) ∧ cocktailPartyGraph m ≠ ⊤ := by
  refine ⟨fun u ↦ ?_, fun htop ↦ ?_⟩
  · have hnb : (cocktailPartyGraph m).neighborFinset u =
        (Finset.univ.erase u).erase (cocktailMate u) := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, cocktailPartyGraph_adj, Finset.mem_erase,
        Finset.mem_univ, and_true, ne_eq]
      rw [div_two_eq_iff u v, not_or]
      tauto
    rw [← (cocktailPartyGraph m).card_neighborFinset_eq_degree, hnb,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨cocktailMate_ne u, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
    omega
  · let u₀ : Fin (2 * m) := ⟨0, by omega⟩
    let u₁ : Fin (2 * m) := ⟨1, by omega⟩
    have hadj_top : (⊤ : SimpleGraph (Fin (2 * m))).Adj u₀ u₁ := by simp [u₀, u₁]
    rw [← htop] at hadj_top
    exact hadj_top.2 (by simp [u₀, u₁])

/-- Concrete non-complete intended-domain witness: for every `m ≥ engineThreshold (1 / 3)`,
`cocktailPartyGraph m` on `Fin (2 * m)` jointly satisfies `G ≠ ⊤`, evenness, regularity of degree
`d = 2 * m - 2`, `d ≥ (1 + 1 / 3) * (2 * m) / 2`, and `d ≥ 2 * (2 * m) / 3`, and evaluates both
`χ'_{vd}(G) = 2 * m` and `χ'_{sd}(G) = 2 * m` (`= d + 2`). -/
theorem cocktailPartyGraph_vd_and_sd {m : ℕ} (hm : engineThreshold (1 / 3) ≤ m) :
    cocktailPartyGraph m ≠ ⊤ ∧
    (cocktailPartyGraph m).IsRegularOfDegree (2 * m - 2) ∧
    (cocktailPartyGraph m).vdChromaticIndex = (2 * m : ℕ∞) ∧
    (cocktailPartyGraph m).sdChromaticIndex = (2 * m : ℕ∞) ∧
    (cocktailPartyGraph m).BurrisSchelpConjectureFor := by
  have hm20 : 20 ≤ m := le_trans (twenty_le_engineThreshold (1 / 3)) hm
  obtain ⟨hreg, hne⟩ := isRegularOfDegree_and_ne_top_cocktailPartyGraph (by omega : 1 ≤ m)
  have hcard : Fintype.card (Fin (2 * m)) = 2 * m := Fintype.card_fin (2 * m)
  have hn : 2 * engineThreshold (1 / 3) ≤ Fintype.card (Fin (2 * m)) := by rw [hcard]; omega
  have heven : Even (Fintype.card (Fin (2 * m))) := by rw [hcard]; exact ⟨m, by omega⟩
  have hd_23 : 2 * (Fintype.card (Fin (2 * m)) : ℝ) / 3 ≤ ((2 * m - 2 : ℕ) : ℝ) := by
    rw [hcard]
    have hnat : 4 * m ≤ 3 * (2 * m - 2) := by omega
    have hR : (4 * m : ℝ) ≤ 3 * ((2 * m - 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hR ⊢; linarith
  have hd_13 : (1 + (1 : ℝ) / 3) * (Fintype.card (Fin (2 * m)) : ℝ) / 2 ≤
      ((2 * m - 2 : ℕ) : ℝ) := by linarith
  have hd2_eq : ((2 * m - 2 : ℕ) + 2 : ℕ∞) = (2 * m : ℕ∞) := by
    have : (2 * m - 2) + 2 = 2 * m := by omega
    exact_mod_cast this
  have hvd := vdChromaticIndex_eq_add_two_of_dense_regular (by norm_num : (0 : ℝ) < 1 / 3)
    (cocktailPartyGraph m) hn heven hd_13 hreg
  have hsd := sdChromaticIndex_eq_add_two_of_two_thirds_regular
    (cocktailPartyGraph m) hn heven hd_23 hreg
  have hbs := burrisSchelpConjectureFor_of_dense_regular (by norm_num : (0 : ℝ) < 1 / 3)
    (cocktailPartyGraph m) hn heven hd_13 hreg
  rw [hd2_eq] at hvd hsd
  exact ⟨hne, hreg, hvd, hsd, hbs⟩

end Papers.arxiv_2412_05352
