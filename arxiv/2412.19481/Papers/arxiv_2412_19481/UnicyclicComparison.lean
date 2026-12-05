module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunmeng Liu, Changjiang Bu, "A tensor's
   spectral bound on the clique number", arXiv:2412.19481v1 (arXiv:2412.19481),
   https://arxiv.org/abs/2412.19481v1, DOI: https://doi.org/10.1016/j.disc.2025.114694. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import PaperLib.Combinatorics.SimpleGraph.PendantPruning
public import Papers.arxiv_2412_19481.MainBounds

import PaperLib.Combinatorics.SimpleGraph.CycleSpace
import PaperLib.Combinatorics.SpectralGraph.Nosal

/-!
# Unicyclic Girth-3 Spectral Comparison and Clique-Counting Corollary

Section 3 consequences of the clique-number spectral bound for Chunmeng Liu and Changjiang Bu,
*A tensor's spectral bound on the clique number* (`arXiv:2412.19481v1`,
`1.tex`), establishing Nikiforov's (2002) adjacency spectral
inequality, uniqueness of the `3`-clique and `ρ_3(F) = 1` for unicyclic
graphs of girth `3`, the comparison between Nikiforov's clique-number lower bound and the
`3`-clique tensor bound witnessed on
`SimpleGraph.pawGraph`, and the spectral derivation of Erdős's (1962) clique-counting bound
(`\cite{Erdos_1962}`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_19481.nikiforov_2002_adjSpectralRadius_sq_le`
- `Papers.arxiv_2412_19481.cliqueFinset_three_eq_singleton_of_isUnicyclic_girth_three`
- `Papers.arxiv_2412_19481.cliqueSpectralRadius_three_eq_one_of_isUnicyclic_girth_three`
- `Papers.arxiv_2412_19481.unicyclic_girth_three_nikiforov_vs_cliqueTensor`
- `Papers.arxiv_2412_19481.remark1_pawGraph_witness`
- `Papers.arxiv_2412_19481.erdos_1962_cliqueCount_le_from_cliqueSpectralRadius`

## Source correspondence

Corresponds to `1.tex` (`arXiv:2412.19481v1`):
- Section 3, Remark (`\label{equ niki_2002}`, `lines 363–366`):
  `nikiforov_2002_adjSpectralRadius_sq_le`
- Section 3, Remark (`\label{inequ niki}` & `\label{inequ our}`, `lines 367–379`):
  `cliqueFinset_three_eq_singleton_of_isUnicyclic_girth_three`,
  `cliqueSpectralRadius_three_eq_one_of_isUnicyclic_girth_three`,
  `unicyclic_girth_three_nikiforov_vs_cliqueTensor`, `remark1_pawGraph_witness`
- Section 3, Remark (`\cite{Erdos_1962}`, `lines 380–389`):
  `erdos_1962_cliqueCount_le_from_cliqueSpectralRadius`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_19481

open SimpleGraph
open scoped Finset

/-! ### 1. Nikiforov's (2002) Spectral Clique-Number Bound -/

/-- **Nikiforov's (2002) clique-number spectral inequality**: deduced from
`cliqueSpectralRadius_le_cliqueNum_bound` at `t = 2` via
`cliqueTensor_two_and_cliqueSpectralRadius_two`, every nonempty finite simple graph `G` satisfies
`G.adjSpectralRadius ^ 2 ≤ 2 * #(G.cliqueFinset 2) * ((ω(G) - 1) / ω(G))`. -/
theorem nikiforov_2002_adjSpectralRadius_sq_le {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius ^ 2 ≤
      2 * (#(G.cliqueFinset 2) : ℝ) * (((G.cliqueNum : ℝ) - 1) / (G.cliqueNum : ℝ)) := by
  have h2 := cliqueSpectralRadius_le_cliqueNum_bound G (t := 2) (by omega)
  rw [(cliqueTensor_two_and_cliqueSpectralRadius_two G).2] at h2
  simp only [Nat.cast_ofNat] at h2
  have hω1 : 1 ≤ G.cliqueNum := Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
  have hω_pos : (0 : ℝ) < G.cliqueNum := Nat.cast_pos.mpr hω1
  have hsq := pow_le_pow_left₀ G.adjSpectralRadius_nonneg h2 2
  have hch : (G.cliqueNum.choose 2 : ℝ) = (G.cliqueNum : ℝ) * ((G.cliqueNum : ℝ) - 1) / 2 := by
    rw [Nat.choose_two_right, Nat.cast_div G.cliqueNum.even_mul_pred_self.two_dvd (by norm_num),
      Nat.cast_mul, Nat.cast_sub hω1, Nat.cast_one]
    norm_num
  have hhalf1 :
      ((G.cliqueNum.choose 2 : ℝ) ^ (1 / (2 : ℝ))) ^ 2 = (G.cliqueNum.choose 2 : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hhalf2 :
      ((#(G.cliqueFinset 2) : ℝ) ^ (((2 : ℝ) - 1) / (2 : ℝ))) ^ 2 = (#(G.cliqueFinset 2) : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hpow :
      (((2 : ℝ) / (G.cliqueNum : ℝ)) * ((G.cliqueNum.choose 2 : ℝ) ^ (1 / (2 : ℝ))) *
          (#(G.cliqueFinset 2) : ℝ) ^ (((2 : ℝ) - 1) / (2 : ℝ))) ^ 2 =
        2 * (#(G.cliqueFinset 2) : ℝ) * (((G.cliqueNum : ℝ) - 1) / (G.cliqueNum : ℝ)) := by
    rw [mul_pow, mul_pow, hhalf1, hhalf2, hch]
    field_simp [hω_pos.ne']
  linarith [hsq, hpow]

/-! ### 2. Unicyclic Girth-3 Graphs and the Paw Witness -/

private lemma triangle_of_walk_length_three {V : Type*} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) (hlen : c.length = 3) :
    ∃ a b d : V, a ≠ b ∧ b ≠ d ∧ a ≠ d ∧ G.Adj a b ∧ G.Adj b d ∧ G.Adj d a ∧
      (∀ e : Sym2 V, e ∈ (SimpleCycle.ofWalk c hc).edges ↔
        e = s(a, b) ∨ e = s(b, d) ∨ e = s(d, a)) := by
  cases c with
  | nil => simp at hlen
  | @cons _ v₁ _ h₁ q₁ =>
    cases q₁ with
    | nil => simp at hlen
    | @cons _ v₂ _ h₂ q₂ =>
      cases q₂ with
      | nil => simp at hlen
      | @cons _ v₃ _ h₃ q₃ =>
        cases q₃ with
        | nil =>
          refine ⟨u, v₁, v₂, h₁.ne, h₂.ne, h₃.ne.symm, h₁, h₂, h₃, fun e ↦ ?_⟩
          simp [SimpleCycle.mem_edges_ofWalk_iff]
        | cons _ _ => simp [Walk.length_cons] at hlen

/-- Every unicyclic finite simple graph `F` of girth `3` contains a unique `3`-clique. -/
theorem cliqueFinset_three_eq_singleton_of_isUnicyclic_girth_three {V : Type*} [Fintype V]
    [DecidableEq V] {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.IsUnicyclic)
    (hg : F.girth = 3) :
    ∃ s : Finset V, F.cliqueFinset 3 = {s} := by
  obtain ⟨u₀, c₀, hc₀, hlen₀⟩ := exists_girth_eq_length.mpr hF.not_isAcyclic
  obtain ⟨a₀, b₀, d₀, ha₀b₀, hb₀d₀, ha₀d₀, h1₀, h2₀, h3₀, hed₀⟩ :=
    triangle_of_walk_length_three hc₀ (by linarith)
  let γ₀ := SimpleCycle.ofWalk c₀ hc₀
  let s₀ : Finset V := {a₀, b₀, d₀}
  have hs₀ : s₀ ∈ F.cliqueFinset 3 := by
    refine mem_cliqueFinset_iff.mpr ⟨fun x hx y hy hxy ↦ ?_, ?_⟩
    · simp only [s₀, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      exacts [absurd rfl hxy, h1₀, h3₀.symm, h1₀.symm, absurd rfl hxy, h2₀,
        h3₀, h2₀.symm, absurd rfl hxy]
    · rw [Finset.card_insert_of_notMem (by simp [ha₀b₀, ha₀d₀]), Finset.card_pair hb₀d₀]
  refine ⟨s₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨hs₀, fun s hs ↦ ?_⟩⟩
  have hs' := mem_cliqueFinset_iff.mp hs
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := Finset.card_eq_three.mp hs'.card_eq
  have h1 : F.Adj a b := hs'.isClique (by simp) (by simp) hab
  have h2 : F.Adj b d := hs'.isClique (by simp) (by simp) hbd
  have h3 : F.Adj d a := hs'.isClique (by simp) (by simp) had.symm
  let w : F.Walk a a := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))
  have hw : w.IsCycle :=
    { edges_nodup := by
        simp only [w, Walk.edges_cons, Walk.edges_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, Sym2.eq_iff, not_or, List.nodup_nil,
          true_and, not_false_eq_true, and_true]
        repeat' apply And.intro
        all_goals first | exact had | exact hbd | exact hab.symm | (intro h; simp_all)
      ne_nil := by simp [w]
      support_nodup := by
        simp only [w, Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
          List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
          not_false_eq_true, and_true]
        exact ⟨⟨hbd, hab.symm⟩, had.symm⟩ }
  obtain ⟨_, _, huniq⟩ := hF.existsUnique_simpleCycle
  have hγ : SimpleCycle.ofWalk w hw = γ₀ := (huniq _ trivial).trans (huniq γ₀ trivial).symm
  have hsub_s : ∀ x ∈ ({a, b, d} : Finset V), ∃ e ∈ γ₀.edges, x ∈ e := fun x hx ↦ by
    have hed : ∀ e : Sym2 V, e ∈ γ₀.edges ↔ e ∈ w.edges := fun e ↦ by
      rw [← hγ, SimpleCycle.mem_edges_ofWalk_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h <;> rw [h]
    · exact ⟨s(a, b), (hed _).mpr (by simp [w]), Sym2.mem_mk_left a b⟩
    · exact ⟨s(b, d), (hed _).mpr (by simp [w]), Sym2.mem_mk_left b d⟩
    · exact ⟨s(d, a), (hed _).mpr (by simp [w]), Sym2.mem_mk_left d a⟩
  have hsub_s₀ : ∀ e ∈ γ₀.edges, ∀ x ∈ e, x ∈ s₀ := fun e he x hx ↦ by
    rcases (hed₀ e).mp he with rfl | rfl | rfl
    all_goals
      simp only [Sym2.mem_iff, s₀, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> simp
  have hcard3 : ({a, b, d} : Finset V).card = s₀.card := by
    rw [hs'.card_eq, (mem_cliqueFinset_iff.mp hs₀).card_eq]
  exact Finset.eq_of_subset_of_card_le (fun x hx ↦ by
    obtain ⟨e, he, hxe⟩ := hsub_s x hx; exact hsub_s₀ e he x hxe) hcard3.ge

/-- Every unicyclic finite simple graph `F` of girth `3` has `3`-clique spectral radius `1`. -/
theorem cliqueSpectralRadius_three_eq_one_of_isUnicyclic_girth_three {V : Type*} [Fintype V]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.IsUnicyclic) (hg : F.girth = 3) :
    F.cliqueSpectralRadius 3 = 1 := by
  classical
  obtain ⟨s, hs⟩ := cliqueFinset_three_eq_singleton_of_isUnicyclic_girth_three hF hg
  rw [F.cliqueSpectralRadius_def]
  exact (F.tCliqueHypergraph_isUniform 3).spectralRadius_eq_one_of_edgeFinset_singleton
    (by omega : 2 ≤ 3) (by rw [F.edgeFinset_tCliqueHypergraph 3, hs])

/-- **Unicyclic girth-3 spectral clique-number comparison**: for every unicyclic finite simple graph
`F` of girth `3`, `2 ≤ F.adjSpectralRadius`, Nikiforov's bound yields
`1 + 2 / (#(F.cliqueFinset 2) - 2) ≤ F.cliqueNum`, the `3`-clique spectral bound gives
`F.cliqueSpectralRadius 3 = 1` and `3 ≤ F.cliqueNum`, and the latter is strictly tighter whenever
`3 < #(F.cliqueFinset 2)`. -/
theorem unicyclic_girth_three_nikiforov_vs_cliqueTensor {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] (hF : F.IsUnicyclic) (hg : F.girth = 3) :
    2 ≤ F.adjSpectralRadius ∧
      (1 : ℝ) + 2 / ((#(F.cliqueFinset 2) : ℝ) - 2) ≤ (F.cliqueNum : ℝ) ∧
      F.cliqueSpectralRadius 3 = 1 ∧ 3 ≤ F.cliqueNum ∧
      (3 < #(F.cliqueFinset 2) → (1 : ℝ) + 2 / ((#(F.cliqueFinset 2) : ℝ) - 2) < 3) := by
  obtain ⟨s, hs⟩ := cliqueFinset_three_eq_singleton_of_isUnicyclic_girth_three hF hg
  have hs_mem : s ∈ F.cliqueFinset 3 := by simp [hs]
  have hs' := mem_cliqueFinset_iff.mp hs_mem
  have hnot_cf : ¬ F.CliqueFree 3 := fun hcf ↦ hcf s hs'
  have : Nonempty V := by
    obtain ⟨v, _⟩ := Finset.card_pos.mp (hs'.card_eq.symm ▸ by decide : 0 < s.card)
    exact ⟨v⟩
  have hρ2 : 2 ≤ F.adjSpectralRadius := two_le_adjSpectralRadius_of_not_cliqueFree_three hnot_cf
  have hρ3 : F.cliqueSpectralRadius 3 = 1 :=
    cliqueSpectralRadius_three_eq_one_of_isUnicyclic_girth_three hF hg
  have hniki : (1 : ℝ) + 2 / ((#(F.cliqueFinset 2) : ℝ) - 2) ≤ (F.cliqueNum : ℝ) := by
    have hE3 : 3 ≤ #(F.cliqueFinset 2) := by
      rw [F.card_cliqueFinset_two]
      exact three_le_card_edgeFinset_of_not_cliqueFree_three hnot_cf
    have hE3_r : (3 : ℝ) ≤ #(F.cliqueFinset 2) := by exact_mod_cast hE3
    have hsub_pos : (0 : ℝ) < (#(F.cliqueFinset 2) : ℝ) - 2 := by linarith
    have hω_pos : (0 : ℝ) < F.cliqueNum :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero F.cliqueNum_ne_zero_of_finite)
    have hsq_le := nikiforov_2002_adjSpectralRadius_sq_le F
    have h4_le : (4 : ℝ) ≤ F.adjSpectralRadius ^ 2 := by nlinarith
    have h4_bnd : (4 : ℝ) ≤
        2 * (#(F.cliqueFinset 2) : ℝ) * (((F.cliqueNum : ℝ) - 1) / (F.cliqueNum : ℝ)) :=
      h4_le.trans hsq_le
    have hmul : 4 * (F.cliqueNum : ℝ) ≤
        2 * (#(F.cliqueFinset 2) : ℝ) * ((F.cliqueNum : ℝ) - 1) := by
      have h := mul_le_mul_of_nonneg_right h4_bnd hω_pos.le
      rwa [mul_assoc, div_mul_cancel₀ _ hω_pos.ne'] at h
    have hle_div : (#(F.cliqueFinset 2) : ℝ) ≤
        (F.cliqueNum : ℝ) * ((#(F.cliqueFinset 2) : ℝ) - 2) := by linarith
    have hdiv_le : (#(F.cliqueFinset 2) : ℝ) / ((#(F.cliqueFinset 2) : ℝ) - 2) ≤
        (F.cliqueNum : ℝ) := (div_le_iff₀ hsub_pos).mpr hle_div
    have heq_one : (1 : ℝ) + 2 / ((#(F.cliqueFinset 2) : ℝ) - 2) =
        (#(F.cliqueFinset 2) : ℝ) / ((#(F.cliqueFinset 2) : ℝ) - 2) := by
      field_simp [hsub_pos.ne']
      ring
    rw [heq_one]
    exact hdiv_le
  have hω3 : 3 ≤ F.cliqueNum := by
    by_contra! hlt
    have hbnd := cliqueSpectralRadius_le_cliqueNum_bound F (t := 3) (by omega)
    rw [hρ3, Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero,
      Real.zero_rpow (by norm_num : (1 / ((3 : ℕ) : ℝ)) ≠ 0), mul_zero, zero_mul] at hbnd
    linarith
  have hcmp : 3 < #(F.cliqueFinset 2) → (1 : ℝ) + 2 / ((#(F.cliqueFinset 2) : ℝ) - 2) < 3 := by
    intro hlt
    have h4 : (4 : ℝ) ≤ #(F.cliqueFinset 2) := by exact_mod_cast hlt
    have hpos : (0 : ℝ) < (#(F.cliqueFinset 2) : ℝ) - 2 := by linarith
    have hdiv_lt : 2 / ((#(F.cliqueFinset 2) : ℝ) - 2) < 2 := by
      rw [div_lt_iff₀ hpos]; linarith
    linarith
  exact ⟨hρ2, hniki, hρ3, hω3, hcmp⟩

private lemma card_edgeFinset_pawGraph : #pawGraph.edgeFinset = 4 := by decide

private lemma isUnicyclic_pawGraph : pawGraph.IsUnicyclic := by
  refine ⟨⟨fun u v ↦ ?_⟩, by rw [card_edgeFinset_pawGraph, Fintype.card_fin]⟩
  have h2 : ∀ x : Fin 4, pawGraph.Reachable x 2 := fun x ↦ by
    fin_cases x
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact Reachable.refl 2
    · exact Adj.reachable (by decide)
  exact (h2 u).trans (h2 v).symm

private lemma girth_pawGraph : pawGraph.girth = 3 := by
  refine le_antisymm ?_ (three_le_girth isUnicyclic_pawGraph.not_isAcyclic)
  let c : pawGraph.Walk 0 0 :=
    Walk.cons (by decide : pawGraph.Adj 0 1)
      (Walk.cons (by decide : pawGraph.Adj 1 2)
        (Walk.cons (by decide : pawGraph.Adj 2 0) Walk.nil))
  have hc : c.IsCycle :=
    { edges_nodup := by decide
      ne_nil := by decide
      support_nodup := by decide }
  exact hc.girth_le_length

private lemma cliqueNum_pawGraph : pawGraph.cliqueNum = 3 := by
  have hcmp := unicyclic_girth_three_nikiforov_vs_cliqueTensor pawGraph isUnicyclic_pawGraph
    girth_pawGraph
  refine le_antisymm ?_ hcmp.2.2.2.1
  by_contra! hgt
  obtain ⟨K, hK⟩ := pawGraph.exists_isNClique_cliqueNum
  have hcard4 : K.card = 4 := by
    have hle : K.card ≤ 4 := by simpa using Finset.card_le_univ K
    rw [hK.card_eq] at hle ⊢; omega
  have hdec : ∀ K' : Finset (Fin 4),
      ¬ (∀ a ∈ K', ∀ b ∈ K', a ≠ b → pawGraph.Adj a b) ∨ #K' ≠ 4 := by
    decide
  exact (hdec K).elim (fun h ↦ h fun _ ha _ hb ↦ hK.isClique ha hb) (fun h ↦ h hcard4)

/-- **Unicyclic girth-3 spectral separation witness**: the paw graph (`SimpleGraph.pawGraph` on
`Fin 4`) is unicyclic of girth `3` with `3 < #(pawGraph.cliqueFinset 2)`,
`pawGraph.cliqueSpectralRadius 3 = 1`, `pawGraph.cliqueNum = 3`, and Nikiforov's lower bound
`1 + 2 / (#(pawGraph.cliqueFinset 2) - 2) = 2 < 3`. -/
theorem remark1_pawGraph_witness :
    pawGraph.IsUnicyclic ∧ pawGraph.girth = 3 ∧ 3 < #(pawGraph.cliqueFinset 2) ∧
      pawGraph.cliqueSpectralRadius 3 = 1 ∧ pawGraph.cliqueNum = 3 ∧
      (1 : ℝ) + 2 / ((#(pawGraph.cliqueFinset 2) : ℝ) - 2) = 2 ∧
      (1 : ℝ) + 2 / ((#(pawGraph.cliqueFinset 2) : ℝ) - 2) < 3 := by
  have hcard2 : #(pawGraph.cliqueFinset 2) = 4 := by
    rw [pawGraph.card_cliqueFinset_two, card_edgeFinset_pawGraph]
  refine ⟨isUnicyclic_pawGraph, girth_pawGraph, by omega,
    cliqueSpectralRadius_three_eq_one_of_isUnicyclic_girth_three isUnicyclic_pawGraph
      girth_pawGraph,
    cliqueNum_pawGraph, ?_, ?_⟩
  · rw [hcard2]; norm_num
  · rw [hcard2]; norm_num

/-! ### 3. Erdős's (1962) Clique-Counting Bound via Clique Spectral Radius -/

private lemma choose_div_rpow_le_of_le {ω r t : ℕ} (hω : 1 ≤ ω) (hr : 1 ≤ r) (hωr : ω ≤ r)
    (ht : 1 ≤ t) :
    ((ω.choose t : ℝ) ^ (1 / (t : ℝ))) / (ω : ℝ) ≤
      ((r.choose t : ℝ) ^ (1 / (t : ℝ))) / (r : ℝ) := by
  have hω_pos : (0 : ℝ) < ω := Nat.cast_pos.mpr hω
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hpow_le : (ω.choose t : ℝ) / (ω : ℝ) ^ t ≤ (r.choose t : ℝ) / (r : ℝ) ^ t := by
    by_cases htω : t ≤ ω
    · have htr : t ≤ r := htω.trans hωr
      have hrep : ∀ k : ℕ, 1 ≤ k → t ≤ k → (k.choose t : ℝ) / (k : ℝ) ^ t =
          (1 / (t.factorial : ℝ)) * ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ)) := by
        intro k hk htk
        have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hfac_ne : (t.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t)
        have hdesc : (k.descFactorial t : ℝ) = ∏ i ∈ Finset.range t, ((k : ℝ) - (i : ℝ)) := by
          rw [Nat.descFactorial_eq_prod_range]
          push_cast
          exact Finset.prod_congr rfl fun i hi ↦ by
            rw [Nat.cast_sub (by have := Finset.mem_range.mp hi; omega)]
        have hmul : (∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ))) * (k : ℝ) ^ t =
            ∏ i ∈ Finset.range t, ((k : ℝ) - (i : ℝ)) := by
          rw [show (k : ℝ) ^ t = ∏ _i ∈ Finset.range t, (k : ℝ) by simp, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ ↦ by field_simp [hk_ne]
        have hch : (k.choose t : ℝ) * (t.factorial : ℝ) = (k.descFactorial t : ℝ) := by
          exact_mod_cast (mul_comm (k.choose t) t.factorial).trans
            (Nat.descFactorial_eq_factorial_mul_choose k t).symm
        calc (k.choose t : ℝ) / (k : ℝ) ^ t
            = ((k.choose t : ℝ) * (t.factorial : ℝ)) / ((t.factorial : ℝ) * (k : ℝ) ^ t) := by
                field_simp [hk_ne, hfac_ne]
          _ = ((∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ))) * (k : ℝ) ^ t) /
                ((t.factorial : ℝ) * (k : ℝ) ^ t) := by rw [hch, hdesc, hmul]
          _ = (1 / (t.factorial : ℝ)) * ∏ i ∈ Finset.range t, (1 - (i : ℝ) / (k : ℝ)) := by
                field_simp [hk_ne, hfac_ne]
      rw [hrep ω hω htω, hrep r hr htr]
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ ?_ ?_) (by positivity)
      · intro i hi
        have hiω : (i : ℝ) ≤ (ω : ℝ) := by exact_mod_cast (Finset.mem_range.mp hi).le.trans htω
        linarith [div_le_one_of_le₀ hiω hω_pos.le]
      · intro i _; gcongr
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_div]
      positivity
  have hrpow := Real.rpow_le_rpow (div_nonneg (Nat.cast_nonneg _) (pow_nonneg hω_pos.le t))
    hpow_le (by positivity : (0 : ℝ) ≤ 1 / (t : ℝ))
  rw [Real.div_rpow (Nat.cast_nonneg _) (pow_nonneg hω_pos.le t),
    Real.div_rpow (Nat.cast_nonneg _) (pow_nonneg hr_pos.le t),
    ← Real.rpow_natCast (ω : ℝ) t, ← Real.rpow_mul hω_pos.le,
    ← Real.rpow_natCast (r : ℝ) t, ← Real.rpow_mul hr_pos.le,
    mul_one_div_cancel ht_pos.ne', Real.rpow_one, Real.rpow_one] at hrpow
  exact hrpow

/-- **Erdős's (1962) clique-counting bound via clique spectral radius**: deduced from
`card_cliqueFinset_le_and_eq_of_tCliqueDegree_const` and `cliqueSpectralRadius_le_cliqueNum_bound`,
every `K_{r+1}`-free finite simple graph `F'` (`1 ≤ r`, `1 ≤ t`) satisfies the intermediate
spectral-counting inequality and `#(F'.cliqueFinset t) ≤ (|V| ^ t / r ^ t) * C(r, t)`. -/
theorem erdos_1962_cliqueCount_le_from_cliqueSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    (F' : SimpleGraph V) [DecidableRel F'.Adj] {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t)
    (hcf : F'.CliqueFree (r + 1)) :
    (#(F'.cliqueFinset t) : ℝ) ≤
        ((Fintype.card V : ℝ) / (t : ℝ)) * ((t : ℝ) / (r : ℝ)) * (r.choose t : ℝ) ^ (1 / (t : ℝ)) *
          (#(F'.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) ∧
      (#(F'.cliqueFinset t) : ℝ) ≤ ((Fintype.card V : ℝ) ^ t / (r : ℝ) ^ t) * (r.choose t : ℝ) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hfirst : (#(F'.cliqueFinset t) : ℝ) ≤
      ((Fintype.card V : ℝ) / (t : ℝ)) * ((t : ℝ) / (r : ℝ)) * (r.choose t : ℝ) ^ (1 / (t : ℝ)) *
        (#(F'.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) := by
    rcases isEmpty_or_nonempty V with hV | hV
    · have h0 : F'.cliqueFinset t = ∅ := Finset.eq_empty_of_forall_notMem fun s hs ↦ by
        obtain ⟨v, _⟩ := Finset.card_pos.mp ((mem_cliqueFinset_iff.mp hs).card_eq.symm ▸ ht)
        exact IsEmpty.false v
      simp only [h0, Finset.card_empty, Nat.cast_zero]
      positivity
    · have hcnt := (card_cliqueFinset_le_and_eq_of_tCliqueDegree_const F' ht).1
      have hspec := cliqueSpectralRadius_le_cliqueNum_bound F' ht
      have hω1 : 1 ≤ F'.cliqueNum := Nat.pos_of_ne_zero F'.cliqueNum_ne_zero_of_finite
      have hωr : F'.cliqueNum ≤ r := by
        by_contra! hgt
        obtain ⟨K, hK⟩ := F'.exists_isNClique_cliqueNum
        obtain ⟨S, hSK, hSc⟩ :=
          Finset.exists_subset_card_eq (by rw [hK.card_eq]; omega : r + 1 ≤ K.card)
        exact hcf S ⟨hK.isClique.subset (Finset.coe_subset.mpr hSK), hSc⟩
      have hmono := choose_div_rpow_le_of_le hω1 hr hωr ht
      have hspec_r : F'.cliqueSpectralRadius t ≤
          ((t : ℝ) / (r : ℝ)) * (r.choose t : ℝ) ^ (1 / (t : ℝ)) *
            (#(F'.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) := by
        have hmul_t :
            ((t : ℝ) / (F'.cliqueNum : ℝ)) * ((F'.cliqueNum.choose t : ℝ) ^ (1 / (t : ℝ))) ≤
              ((t : ℝ) / (r : ℝ)) * ((r.choose t : ℝ) ^ (1 / (t : ℝ))) := by
          have h := mul_le_mul_of_nonneg_left hmono ht_pos.le
          simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using h
        calc F'.cliqueSpectralRadius t
            ≤ ((t : ℝ) / (F'.cliqueNum : ℝ)) * ((F'.cliqueNum.choose t : ℝ) ^ (1 / (t : ℝ))) *
                (#(F'.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) := hspec
          _ ≤ ((t : ℝ) / (r : ℝ)) * ((r.choose t : ℝ) ^ (1 / (t : ℝ))) *
                (#(F'.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) :=
              mul_le_mul_of_nonneg_right hmul_t (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      calc (#(F'.cliqueFinset t) : ℝ)
          ≤ ((Fintype.card V : ℝ) / (t : ℝ)) * F'.cliqueSpectralRadius t := hcnt
        _ ≤ ((Fintype.card V : ℝ) / (t : ℝ)) * (((t : ℝ) / (r : ℝ)) *
              (r.choose t : ℝ) ^ (1 / (t : ℝ)) *
              (#(F'.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ))) :=
            mul_le_mul_of_nonneg_left hspec_r (by positivity)
        _ = ((Fintype.card V : ℝ) / (t : ℝ)) * ((t : ℝ) / (r : ℝ)) *
              (r.choose t : ℝ) ^ (1 / (t : ℝ)) *
              (#(F'.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) := by ring
  refine ⟨hfirst, ?_⟩
  rcases Nat.eq_zero_or_pos #(F'.cliqueFinset t) with hc0 | hc_pos
  · simp only [hc0, Nat.cast_zero]
    positivity
  · have hc_pos_r : (0 : ℝ) < #(F'.cliqueFinset t) := Nat.cast_pos.mpr hc_pos
    have hpow_pos : (0 : ℝ) < (#(F'.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) :=
      Real.rpow_pos_of_pos hc_pos_r _
    have hdiv : ((#(F'.cliqueFinset t) : ℝ) ^ (1 / (t : ℝ))) ≤
        ((Fintype.card V : ℝ) / (r : ℝ)) * (r.choose t : ℝ) ^ (1 / (t : ℝ)) := by
      have hsplit : (#(F'.cliqueFinset t) : ℝ) =
          (#(F'.cliqueFinset t) : ℝ) ^ (1 / (t : ℝ)) *
            (#(F'.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) := by
        rw [← Real.rpow_add hc_pos_r,
          show 1 / (t : ℝ) + ((t : ℝ) - 1) / (t : ℝ) = 1 by field_simp [ht_pos.ne']; ring,
          Real.rpow_one]
      have h1 : (#(F'.cliqueFinset t) : ℝ) ^ (1 / (t : ℝ)) *
            (#(F'.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) ≤
          (((Fintype.card V : ℝ) / (r : ℝ)) * (r.choose t : ℝ) ^ (1 / (t : ℝ))) *
            (#(F'.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) := by
        calc (#(F'.cliqueFinset t) : ℝ) ^ (1 / (t : ℝ)) *
              (#(F'.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ))
            = (#(F'.cliqueFinset t) : ℝ) := hsplit.symm
          _ ≤ ((Fintype.card V : ℝ) / (t : ℝ)) * ((t : ℝ) / (r : ℝ)) *
                (r.choose t : ℝ) ^ (1 / (t : ℝ)) *
                (#(F'.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) := hfirst
          _ = (((Fintype.card V : ℝ) / (r : ℝ)) * (r.choose t : ℝ) ^ (1 / (t : ℝ))) *
                (#(F'.cliqueFinset t) : ℝ) ^ (((t : ℝ) - 1) / (t : ℝ)) := by
              rw [mul_assoc ((Fintype.card V : ℝ) / (t : ℝ) * ((t : ℝ) / (r : ℝ))),
                div_mul_div_cancel₀ ht_pos.ne', mul_assoc]
      exact le_of_mul_le_mul_right h1 hpow_pos
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) hdiv t
    rw [← Real.rpow_natCast _ t, ← Real.rpow_mul (Nat.cast_nonneg _),
      one_div_mul_cancel ht_pos.ne', Real.rpow_one, mul_pow, div_pow,
      ← Real.rpow_natCast ((r.choose t : ℝ) ^ (1 / (t : ℝ))) t,
      ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel ht_pos.ne', Real.rpow_one] at hpow
    exact hpow

end Papers.arxiv_2412_19481
