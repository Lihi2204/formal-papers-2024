module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Filipovski, Darko Dimitrov, Martin
   Knor, and Riste Škrekovski, "Some results on $\sigma_{t}$-irregularity", arXiv:2411.04881 (v1),
   https://arxiv.org/abs/2411.04881. Original paper copyright (c) 2024 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralTuran
public import PaperLib.Combinatorics.SpectralGraph.VertexEnergy
public import Papers.arxiv_2411_04881.PreliminaryLemmas

/-!
# Triangle-Free Extremal Bounds and Graph Energy Applications

Formalization of Subsections 3.1 and 3.2 of *Some results on $\sigma_t$-irregularity*
(`arXiv:2411.04881v1`) by S. Filipovski, D. Dimitrov, M. Knor, and R. Škrekovski.

## Source correspondence

- Subsection 3.1 (`\label{vtoraa}`, `main.tex:485-486`, `\eqref{sig}`,
  `\eqref{sig1}`): `CliqueFree.sigmaTotalIrregularity_le`,
  `CliqueFree.sigmaTotalIrregularity_eq_iff_isCompleteBipartite`,
  `Connected.sigmaTotalIrregularity_eq_iff_isCompleteBipartite`,
  `sigmaTotalIrregularity_completeBipartiteGraph`,
  `CliqueFree.sigmaTotalIrregularity_le_star_of_card_le_nine`,
  `Connected.sigmaTotalIrregularity_le_star_of_card_le_seven`,
  `CliqueFree.sigmaTotalIrregularity_le_of_card_eq_ten`,
  `CliqueFree.sigmaTotalIrregularity_le_of_card_eq_eleven`,
  `IsCompleteBipartite.sigmaTotalIrregularity_le_max_floor_ceil`,
  `completeBipartite_max_floor_or_ceil`, `IsCompleteBipartite.sigmaTotalIrregularity_div_two_le`,
  `floor_mul_ceil_div_two_lt_sigmaTotalIrregularity_floor_ceil`,
  `floor_mul_ceil_div_two_lt_sigmaTotalIrregularity_ceil_floor`.
- Subsection 3.2 (`\label{četvrtaa}`, `\eqref{imp}`, `\eqref{en}`, `\eqref{in}`,
  `\eqref{energy}`, Remark 15): `Connected.two_add_sq_mul_sqrt_degree_le`,
  `Connected.two_div_sqrt_mul_sum_sqrt_degree_add_le_two`,
  `Connected.sum_sqrt_degree_add_sigmaTotalIrregularity_le`,
  `Connected.sigmaTotalIrregularity_le_of_minDegree_maxDegree`, `vertexEnergy_le_sqrt_degree`,
  `energy_le_sum_sqrt_degree`, `Connected.energy_le_sqrt_sub_sigmaTotalIrregularity`,
  `Connected.energySigmaCorrection_pos_iff_not_isRegular`, `strictAnti_energySigmaBound`.

## Formalization Notes

None.
-/

public section
open scoped Finset

namespace Papers.arxiv_2411_04881

/-- Scoped decidability of adjacency on `completeBipartiteGraph α β`. -/
scoped instance instDecidableRelCompleteBipartiteGraphAdj (α β : Type*) :
    DecidableRel (completeBipartiteGraph α β).Adj :=
  fun u v ↦ decidable_of_iff ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) (by simp)

/-! ### 1. Triangle-Free Upper Bound and Complete-Bipartite Equality Characterization -/

section TriangleFreeBound
variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- For every finite triangle-free graph `G`, $\sigma_t(G) \le |E(G)|(|V|^2 - 4|E(G)|)$. -/
theorem CliqueFree.sigmaTotalIrregularity_le (hcf : G.CliqueFree 3) :
    G.sigmaTotalIrregularity ≤
      (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) ^ 2 - 4 * (#G.edgeFinset : ℝ)) := by
  have hsq := hcf.sum_sq_degree_le (by decide : 1 ≤ 2)
  rw [← G.firstZagrebIndex_eq_sum_degree_sq] at hsq
  have := mul_le_mul_of_nonneg_left (show G.firstZagrebIndex ≤ (#G.edgeFinset : ℝ) *
    (Fintype.card V : ℝ) by linarith) (Nat.cast_nonneg (Fintype.card V))
  rw [sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub]; linarith

private lemma isCompleteBipartite_sigmaTotalIrregularity_eq (hG : G.IsCompleteBipartite) :
    G.sigmaTotalIrregularity =
      (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) ^ 2 - 4 * (#G.edgeFinset : ℝ)) := by
  have hM1 := (hG.cliqueFree_three.sum_sq_degree_eq_card_edgeFinset_mul_card_iff_isCompleteBipartite
    hG.card_edgeFinset_pos).mpr hG
  rw [sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub,
    G.firstZagrebIndex_eq_sum_degree_sq, hM1]; ring

/-- On a triangle-free graph `G` with `0 < #G.edgeFinset`, equality holds iff complete bipartite. -/
theorem CliqueFree.sigmaTotalIrregularity_eq_iff_isCompleteBipartite (hcf : G.CliqueFree 3)
    (hE : 0 < #G.edgeFinset) : G.sigmaTotalIrregularity =
      (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) ^ 2 - 4 * (#G.edgeFinset : ℝ)) ↔
      G.IsCompleteBipartite := by
  refine ⟨fun heq ↦ ?_, isCompleteBipartite_sigmaTotalIrregularity_eq⟩
  obtain ⟨e, _⟩ := Finset.card_pos.mp hE; have : Nonempty V := e.ind fun u _ ↦ ⟨u⟩
  have hnpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub] at heq
  exact (hcf.sum_sq_degree_eq_card_edgeFinset_mul_card_iff_isCompleteBipartite hE).mp
    (by rw [← G.firstZagrebIndex_eq_sum_degree_sq]; nlinarith)

private lemma card_edgeFinset_pos_of_connected_of_nontrivial [Nontrivial V] (hconn : G.Connected) :
    0 < #G.edgeFinset := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V; obtain ⟨p⟩ := hconn u v
  cases p with | nil => exact (huv rfl).elim | cons h _ =>
    exact Finset.card_pos.mpr ⟨s(u, _), G.mem_edgeFinset.mpr h⟩

/-- On a nontrivial connected triangle-free `G`, equality holds iff `G.IsCompleteBipartite`. -/
theorem Connected.sigmaTotalIrregularity_eq_iff_isCompleteBipartite [Nontrivial V]
    (hconn : G.Connected) (hcf : G.CliqueFree 3) : G.sigmaTotalIrregularity =
      (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) ^ 2 - 4 * (#G.edgeFinset : ℝ)) ↔
      G.IsCompleteBipartite :=
  CliqueFree.sigmaTotalIrregularity_eq_iff_isCompleteBipartite hcf
    (card_edgeFinset_pos_of_connected_of_nontrivial hconn)

/-- Unconditional equality characterization on any finite triangle-free graph `G`. -/
theorem CliqueFree.sigmaTotalIrregularity_eq_iff_eq_bot_or_isCompleteBipartite
    (hcf : G.CliqueFree 3) : G.sigmaTotalIrregularity =
      (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) ^ 2 - 4 * (#G.edgeFinset : ℝ)) ↔
      G = ⊥ ∨ G.IsCompleteBipartite := by
  rcases Nat.eq_zero_or_pos #G.edgeFinset with hE0 | hEpos
  · obtain rfl : G = ⊥ := by
      ext u v; simp only [SimpleGraph.bot_adj, iff_false]
      exact fun h ↦ Nat.ne_of_gt (Finset.card_pos.mpr ⟨s(u, v), G.mem_edgeFinset.mpr h⟩) hE0
    rw [SimpleGraph.sigmaTotalIrregularity_congr_decidable (⊥ : SimpleGraph V) _ _,
      SimpleGraph.sigmaTotalIrregularity_bot]; simp [hE0]
  · exact ⟨fun h ↦ Or.inr ((CliqueFree.sigmaTotalIrregularity_eq_iff_isCompleteBipartite hcf
      hEpos).mp h), fun h ↦ h.elim (fun heq ↦ by subst heq; simp at hEpos)
      isCompleteBipartite_sigmaTotalIrregularity_eq⟩

/-- Isomorphism equality characterization on any finite triangle-free graph `G`. -/
theorem CliqueFree.sigmaTotalIrregularity_eq_iff_exists_iso_completeBipartiteGraph
    (hcf : G.CliqueFree 3) : G.sigmaTotalIrregularity =
      (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) ^ 2 - 4 * (#G.edgeFinset : ℝ)) ↔
      ∃ a b : ℕ, a + b = Fintype.card V ∧
        Nonempty (G ≃g completeBipartiteGraph (Fin a) (Fin b)) := by
  rw [CliqueFree.sigmaTotalIrregularity_eq_iff_eq_bot_or_isCompleteBipartite hcf]; refine ⟨?_, ?_⟩
  · rintro (rfl | hcb)
    · exact ⟨Fintype.card V, 0, Nat.add_zero _, ⟨{
        toEquiv := (Fintype.equivFin V).trans (Equiv.sumEmpty (Fin (Fintype.card V)) (Fin 0)).symm
        map_rel_iff' := fun {u v} ↦ by simp }⟩⟩
    · obtain ⟨a, b, _, _, ⟨e⟩⟩ :=
        (SimpleGraph.isCompleteBipartite_iff_exists_iso_completeBipartiteGraph G).mp hcb
      exact ⟨a, b, by simpa using (Fintype.card_congr e.toEquiv).symm, ⟨e⟩⟩
  · rintro ⟨a, b, _, ⟨e⟩⟩
    by_cases hab : 0 < a ∧ 0 < b
    · have := Fin.pos_iff_nonempty.mp hab.1; have := Fin.pos_iff_nonempty.mp hab.2
      exact Or.inr (e.isCompleteBipartite_iff.mpr
        SimpleGraph.isCompleteBipartite_completeBipartiteGraph)
    · refine Or.inl (by
        ext u v
        simp only [SimpleGraph.bot_adj, iff_false, ← e.map_rel_iff]
        rcases e u with x | y <;> rcases e v with x' | y'
        · simp
        · exact fun _ ↦ hab ⟨Fin.pos x, Fin.pos y'⟩
        · exact fun _ ↦ hab ⟨Fin.pos x', Fin.pos y⟩
        · simp)

end TriangleFreeBound

/-! ### 2. Complete Bipartite Closed Form and Small-Order Triangle-Free Extremality -/

section SmallOrderTriangleFree

private def completeBipartiteSwapIso (α β : Type*) :
    completeBipartiteGraph α β ≃g completeBipartiteGraph β α where
  toEquiv := Equiv.sumComm α β
  map_rel_iff' := fun {u v} ↦ by rcases u with x | y <;> rcases v with x' | y' <;> simp [and_comm]

private lemma degree_completeBipartiteGraph_inl {α β : Type*} [Fintype α] [Fintype β]
    [DecidableRel (completeBipartiteGraph α β).Adj] (x : α) :
    (completeBipartiteGraph α β).degree (Sum.inl x) = Fintype.card β := by
  classical
  rw [← (completeBipartiteGraph α β).card_neighborFinset_eq_degree,
    show (completeBipartiteGraph α β).neighborFinset (Sum.inl x) =
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ by ext z; rcases z with z | z <;> simp,
    Finset.card_map, Finset.card_univ]

/-- Closed-form $\sigma_t$-irregularity of `completeBipartiteGraph α β`. -/
theorem sigmaTotalIrregularity_completeBipartiteGraph_card (α β : Type*) [Fintype α] [Fintype β]
    [DecidableRel (completeBipartiteGraph α β).Adj] :
    (completeBipartiteGraph α β).sigmaTotalIrregularity =
      (Fintype.card α : ℝ) * (Fintype.card β : ℝ) *
        ((Fintype.card α : ℝ) - (Fintype.card β : ℝ)) ^ 2 := by
  have hdR : ∀ y : β, (completeBipartiteGraph α β).degree (Sum.inr y) = Fintype.card α := by
    intro y
    simpa [completeBipartiteSwapIso] using ((completeBipartiteSwapIso α β).degree_eq
      (Sum.inr y)).symm.trans (degree_completeBipartiteGraph_inl (α := β) (β := α) y)
  have h2 := (completeBipartiteGraph α β).two_mul_sigmaTotalIrregularity_eq_sum_pairs
  simp_rw [Fintype.sum_sum_type, degree_completeBipartiteGraph_inl, hdR, sub_self] at h2
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
    zero_add, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  linarith [show (Fintype.card α : ℝ) * ((Fintype.card β : ℝ) *
      ((Fintype.card β : ℝ) - (Fintype.card α : ℝ)) ^ 2) + (Fintype.card β : ℝ) *
      ((Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - (Fintype.card β : ℝ)) ^ 2) =
    2 * ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) *
      ((Fintype.card α : ℝ) - (Fintype.card β : ℝ)) ^ 2) by ring]

/-- Closed-form $\sigma_t$-irregularity of `completeBipartiteGraph (Fin a) (Fin b)`. -/
theorem sigmaTotalIrregularity_completeBipartiteGraph (a b : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj] :
    (completeBipartiteGraph (Fin a) (Fin b)).sigmaTotalIrregularity =
      (a : ℝ) * (b : ℝ) * ((a : ℝ) - (b : ℝ)) ^ 2 := by
  simpa using sigmaTotalIrregularity_completeBipartiteGraph_card (Fin a) (Fin b)

/-- Star maximization of `sigmaTotalIrregularity` among `K_{a, b}` for `2 ≤ n ≤ 9`. -/
theorem sigmaTotalIrregularity_completeBipartiteGraph_le_star_of_le_nine {n a b : ℕ}
    (hn2 : 2 ≤ n) (hn9 : n ≤ 9) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = n) :
    (completeBipartiteGraph (Fin a) (Fin b)).sigmaTotalIrregularity ≤
      (completeBipartiteGraph (Fin 1) (Fin (n - 1))).sigmaTotalIrregularity ∧
      ((completeBipartiteGraph (Fin a) (Fin b)).sigmaTotalIrregularity =
        (completeBipartiteGraph (Fin 1) (Fin (n - 1))).sigmaTotalIrregularity ↔ a = 1 ∨ b = 1) := by
  rw [sigmaTotalIrregularity_completeBipartiteGraph, sigmaTotalIrregularity_completeBipartiteGraph]
  have : a ≤ n - 1 := by omega
  obtain rfl : b = n - a := by omega
  interval_cases n <;> interval_cases a <;> norm_num

/-- Complete bipartite maximum `576` on `n = 10` vertices, attained by `K_{1, 9}` and `K_{2, 8}`. -/
theorem sigmaTotalIrregularity_completeBipartiteGraph_ten_le {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = 10) :
    (completeBipartiteGraph (Fin a) (Fin b)).sigmaTotalIrregularity ≤ 576 ∧
      ((completeBipartiteGraph (Fin a) (Fin b)).sigmaTotalIrregularity = 576 ↔
        (a = 1 ∧ b = 9) ∨ (a = 9 ∧ b = 1) ∨ (a = 2 ∧ b = 8) ∨ (a = 8 ∧ b = 2)) := by
  rw [sigmaTotalIrregularity_completeBipartiteGraph]
  have : a ≤ 9 := by omega
  obtain rfl : b = 10 - a := by omega
  interval_cases a <;> norm_num

/-- Complete bipartite maximum `882` on `n = 11` vertices, uniquely attained by `K_{2, 9}`. -/
theorem sigmaTotalIrregularity_completeBipartiteGraph_eleven_le {a b : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b = 11) :
    (completeBipartiteGraph (Fin a) (Fin b)).sigmaTotalIrregularity ≤ 882 ∧
      ((completeBipartiteGraph (Fin a) (Fin b)).sigmaTotalIrregularity = 882 ↔
        (a = 2 ∧ b = 9) ∨ (a = 9 ∧ b = 2)) := by
  rw [sigmaTotalIrregularity_completeBipartiteGraph]
  have : a ≤ 10 := by omega
  obtain rfl : b = 11 - a := by omega
  interval_cases a <;> norm_num

private def smallM1Ub (n Δ k m : ℕ) : ℕ :=
  let μ := min Δ (n - Δ); let remT := 2 * m - k - Δ; let sbase := min (Δ * remT) (remT * remT)
  let sumR2 := if n - Δ - 1 = 2 ∧ Δ ≤ remT then min sbase (Δ * Δ + (remT - Δ) ^ 2) else sbase
  min (((μ + 1) * k - Δ * μ) + Δ * Δ + sumR2) (m * n)

private def smallOrderCheck (n target : ℕ) : Bool :=
  (List.range n).all fun Δ ↦
    let μ := min Δ (n - Δ); let maxR := if 2 ≤ n - Δ then (n - Δ - 1) * (n - Δ - 2) / 2 else 0
    (List.range (Δ * μ - Δ + 1)).all fun dk ↦ (List.range (maxR + 1)).all fun r ↦
      let k := Δ + dk; let m := k + r
      if (n - Δ - 1) * Δ < 2 * m - k - Δ then true
      else let u := smallM1Ub n Δ k m
        decide (n * u ≤ target + 4 * m * m ∧
          ((4 ≤ n ∨ n - 1 ≤ m) → n * u = target + 4 * m * m → u = m * n))

private lemma smallOrderCheck_spec {n target Δ k m : ℕ} (hchk : smallOrderCheck n target = true)
    (hΔ : Δ < n) (hk_lo : Δ ≤ k) (hk_hi : k ≤ Δ * min Δ (n - Δ)) (hkm : k ≤ m)
    (hr : m - k ≤ if 2 ≤ n - Δ then (n - Δ - 1) * (n - Δ - 2) / 2 else 0)
    (hrem : 2 * m - k - Δ ≤ (n - Δ - 1) * Δ) :
    n * smallM1Ub n Δ k m ≤ target + 4 * m * m ∧
      ((4 ≤ n ∨ n - 1 ≤ m) → n * smallM1Ub n Δ k m = target + 4 * m * m →
        smallM1Ub n Δ k m = m * n) := by
  have h1 := (List.all_eq_true.mp hchk) Δ (List.mem_range.mpr hΔ)
  have h2 := (List.all_eq_true.mp h1) (k - Δ)
    (List.mem_range.mpr (by have := Nat.sub_le_sub_right hk_hi Δ; omega))
  have h3 := (List.all_eq_true.mp h2) (m - k) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le hk_lo, Nat.add_sub_of_le hkm, not_lt.mpr hrem, ↓reduceIte,
    decide_eq_true_eq] using h3

private lemma smallOrderCheck_le_nine :
    (List.range 8).all (fun d ↦ smallOrderCheck (d + 2) ((d + 1) * d ^ 2)) = true := by decide
private lemma smallOrderCheck_ten : smallOrderCheck 10 576 = true := by decide
private lemma smallOrderCheck_eleven : smallOrderCheck 11 882 = true := by decide

private lemma sum_sq_le_sq_sum_finset {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∑ x ∈ s, f x ^ 2 ≤ (∑ x ∈ s, f x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]; nlinarith [Nat.zero_le (f a * ∑ x ∈ s, f x)]

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma cliqueFree_three_small_order_bound (hcf : G.CliqueFree 3) (hn2 : 2 ≤ Fintype.card V)
    {target : ℕ} (hchk : smallOrderCheck (Fintype.card V) target = true) :
    G.sigmaTotalIrregularity ≤ (target : ℝ) ∧
      ((4 ≤ Fintype.card V ∨ Fintype.card V - 1 ≤ #G.edgeFinset) →
        G.sigmaTotalIrregularity = (target : ℝ) → G.sigmaTotalIrregularity =
          (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) ^ 2 - 4 * (#G.edgeFinset : ℝ))) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w, hw_deg⟩ := G.exists_maximal_degree_vertex
  obtain ⟨n, hn_eq⟩ : ∃ x, Fintype.card V = x := ⟨_, rfl⟩
  obtain ⟨Δ, hΔ_eq⟩ : ∃ x, G.maxDegree = x := ⟨_, rfl⟩
  obtain ⟨m, hm_eq⟩ : ∃ x, #G.edgeFinset = x := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ x, G.neighborFinset w = x := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ x, Finset.univ \ S = x := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ x, T.erase w = x := ⟨_, rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ x, min Δ (n - Δ) = x := ⟨_, rfl⟩
  have hw : G.degree w = Δ := hw_deg.symm.trans hΔ_eq
  have hΔlt : Δ < n := hΔ_eq ▸ hn_eq ▸ G.maxDegree_lt_card_verts
  have hwT : w ∈ T := hT ▸ Finset.mem_sdiff.mpr
    ⟨Finset.mem_univ w, hS ▸ G.notMem_neighborFinset_self w⟩
  have hcardS : #S = Δ := by rw [← hS, G.card_neighborFinset_eq_degree, hw]
  have hcardT : #T = n - Δ := by
    rw [← hT, Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hn_eq, hcardS]
  have hcardR : #R = n - Δ - 1 := by rw [← hR, Finset.card_erase_of_mem hwT, hcardT]
  have hdegS : ∀ u ∈ S, 1 ≤ G.degree u ∧ G.degree u ≤ μ ∧ G.neighborFinset u ⊆ T := fun u hu ↦ by
    have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp (hS ▸ hu)
    have hsub : G.neighborFinset u ⊆ T := fun z hz ↦ hT ▸ Finset.mem_sdiff.mpr
      ⟨Finset.mem_univ z, fun hzS ↦ hcf {w, u, z} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨hwu, (G.mem_neighborFinset w z).mp (hS ▸ hzS), (G.mem_neighborFinset u z).mp hz⟩)⟩
    refine ⟨hwu.degree_pos_right, hμ ▸ le_min (hΔ_eq ▸ G.degree_le_maxDegree u) ?_, hsub⟩
    rw [← G.card_neighborFinset_eq_degree]; exact (Finset.card_le_card hsub).trans hcardT.le
  obtain ⟨k, hk_eq⟩ : ∃ x, ∑ u ∈ S, G.degree u = x := ⟨_, rfl⟩
  have hk_lo : Δ ≤ k := hk_eq ▸ hcardS ▸ Finset.card_eq_sum_ones S ▸
    Finset.sum_le_sum fun u hu ↦ (hdegS u hu).1
  have hk_hi : k ≤ Δ * μ := (hk_eq ▸ Finset.sum_le_sum fun u hu ↦ (hdegS u hu).2.1).trans
    (by rw [Finset.sum_const, hcardS, smul_eq_mul])
  have hsumS2 : ∑ u ∈ S, G.degree u ^ 2 ≤ (μ + 1) * k - Δ * μ := by
    have hs := Finset.sum_le_sum fun u hu ↦ show G.degree u ^ 2 + μ ≤ (μ + 1) * G.degree u by
      have : 0 ≤ ((G.degree u : ℤ) - 1) * ((μ : ℤ) - G.degree u) :=
        mul_nonneg (by have := (hdegS u hu).1; omega) (by have := (hdegS u hu).2.1; omega)
      zify; nlinarith
    rw [Finset.sum_add_distrib, Finset.sum_const, hcardS, smul_eq_mul, ← Finset.mul_sum,
      hk_eq] at hs
    exact Nat.le_sub_of_add_le hs
  have huniv_part : ∀ f : V → ℕ, ∑ x : V, f x = (∑ u ∈ S, f u) + f w + ∑ v ∈ R, f v := fun f ↦ by
    rw [← Finset.union_sdiff_of_subset (Finset.subset_univ S),
      Finset.sum_union disjoint_sdiff_self_right, hT, ← Finset.add_sum_erase _ _ hwT, hR, add_assoc]
  have h2m : 2 * m = k + Δ + ∑ v ∈ R, G.degree v := by
    have hs := G.sum_degrees_eq_twice_card_edges
    rw [huniv_part (fun x ↦ G.degree x), hk_eq, hw, hm_eq] at hs; exact hs.symm
  have hcross : ∑ v ∈ R, #(G.neighborFinset v ∩ S) = k - Δ := by
    have hST : ∑ y ∈ T, #(G.neighborFinset y ∩ S) = k := by
      have h1 : ∀ y : V, #(G.neighborFinset y ∩ S) = ∑ u ∈ S, if G.Adj y u then 1 else 0 :=
        fun y ↦ by rw [← Finset.card_filter]; congr 1; ext u; simp [and_comm]
      have h2 : ∀ u ∈ S, G.degree u = ∑ y ∈ T, if G.Adj y u then 1 else 0 := fun u hu ↦ by
        rw [← G.card_neighborFinset_eq_degree, ← Finset.card_filter]; congr 1; ext y
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, G.adj_comm]
        exact ⟨fun h ↦ ⟨(hdegS u hu).2.2 ((G.mem_neighborFinset u y).mpr h), h⟩, fun h ↦ h.2⟩
      simp_rw [h1]; rw [Finset.sum_comm, ← hk_eq]; exact (Finset.sum_congr rfl h2).symm
    rw [← Finset.add_sum_erase _ _ hwT, hR, hS, Finset.inter_self, hcardS] at hST; omega
  have hr_ub : m - k ≤ if 2 ≤ n - Δ then (n - Δ - 1) * (n - Δ - 2) / 2 else 0 := by
    have hs := Finset.sum_le_sum fun v (hv : v ∈ R) ↦ show G.degree v ≤
        #(G.neighborFinset v ∩ S) + if 2 ≤ n - Δ then n - Δ - 2 else 0 by
      have hle1 : G.degree v ≤ #(G.neighborFinset v ∩ S) + #(R.erase v) := by
        rw [← G.card_neighborFinset_eq_degree]
        refine (Finset.card_le_card (t := (G.neighborFinset v ∩ S) ∪ (R.erase v)) fun z hz ↦
          ?_).trans (Finset.card_union_le _ _)
        by_cases hzS : z ∈ S; · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hzS⟩)
        · rw [← hR, ← hT] at hv ⊢
          refine Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨(G.ne_of_adj
            ((G.mem_neighborFinset v z).mp hz)).symm, Finset.mem_erase.mpr ⟨fun hzw ↦ ?_,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzS⟩⟩⟩)
          rw [hzw] at hz; exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hv).2).2
            (hS ▸ (G.mem_neighborFinset w v).mpr ((G.mem_neighborFinset v w).mp hz).symm)
      refine hle1.trans (Nat.add_le_add_left ?_ _)
      rw [Finset.card_erase_of_mem hv, hcardR]; split_ifs <;> omega
    rw [Finset.sum_add_distrib, hcross, Finset.sum_const, hcardR, smul_eq_mul] at hs
    split_ifs at hs ⊢ <;> omega
  have hsumR_lo : k - Δ ≤ ∑ v ∈ R, G.degree v := hcross ▸ Finset.sum_le_sum fun v _ ↦ by
    rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_le_card Finset.inter_subset_left
  have hremT_eq : ∑ v ∈ R, G.degree v = 2 * m - k - Δ := by omega
  have hremT_ub : 2 * m - k - Δ ≤ (n - Δ - 1) * Δ := (hremT_eq ▸ Finset.sum_le_sum fun v _ ↦
    hΔ_eq ▸ G.degree_le_maxDegree v).trans (by rw [Finset.sum_const, hcardR, smul_eq_mul])
  have hsumR2_base : ∑ v ∈ R, G.degree v ^ 2 ≤
      min (Δ * (2 * m - k - Δ)) ((2 * m - k - Δ) * (2 * m - k - Δ)) := by
    refine le_min ?_ (by rw [← sq, ← hremT_eq]; exact sum_sq_le_sq_sum_finset R _)
    rw [← hremT_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun v _ ↦ ?_
    rw [sq, Nat.mul_comm]; exact Nat.mul_le_mul_right _ (hΔ_eq ▸ G.degree_le_maxDegree v)
  have hsumR2_r2 : n - Δ - 1 = 2 ∧ Δ ≤ 2 * m - k - Δ →
      ∑ v ∈ R, G.degree v ^ 2 ≤ Δ * Δ + (2 * m - k - Δ - Δ) ^ 2 := fun ⟨hR2, hle⟩ ↦ by
    obtain ⟨z₁, z₂, hz12, hReq⟩ := Finset.card_eq_two.mp (hcardR.trans hR2)
    rw [hReq, Finset.sum_pair hz12] at hremT_eq ⊢
    have h1 := hΔ_eq ▸ G.degree_le_maxDegree z₁; have h2 := hΔ_eq ▸ G.degree_le_maxDegree z₂
    have : 0 ≤ ((Δ : ℤ) - G.degree z₁) * ((Δ : ℤ) - G.degree z₂) :=
      mul_nonneg (by omega) (by omega)
    zify [hle]; nlinarith
  have hM1_nat : ∑ x : V, G.degree x ^ 2 ≤ m * n := by
    have hsq := hcf.sum_sq_degree_le (by decide : 1 ≤ 2); rw [hn_eq, hm_eq] at hsq
    exact_mod_cast (by push_cast; linarith :
      ((∑ x : V, G.degree x ^ 2 : ℕ) : ℝ) ≤ ((m * n : ℕ) : ℝ))
  obtain ⟨s2, hs2_eq⟩ : ∃ x, (∑ x : V, G.degree x ^ 2) = x := ⟨_, rfl⟩
  have hs2_le : s2 ≤ smallM1Ub n Δ k m := by
    rw [← hs2_eq, smallM1Ub, hμ]; refine le_min (by
      rw [huniv_part (fun x ↦ G.degree x ^ 2), hw, sq]
      refine Nat.add_le_add (Nat.add_le_add hsumS2 le_rfl) ?_
      split_ifs with hc; exacts [le_min hsumR2_base (hsumR2_r2 hc), hsumR2_base]) hM1_nat
  obtain ⟨hub_le, hub_eq⟩ := smallOrderCheck_spec (hn_eq ▸ hchk) hΔlt hk_lo (hμ ▸ hk_hi)
    (by omega) hr_ub hremT_ub
  have hns2_le : n * s2 ≤ target + 4 * m * m := (Nat.mul_le_mul_left n hs2_le).trans hub_le
  have hsig_eq : G.sigmaTotalIrregularity = (n : ℝ) * s2 - 4 * (m : ℝ) ^ 2 := by
    rw [sigmaTotalIrregularity_eq_card_mul_firstZagrebIndex_sub,
      G.firstZagrebIndex_eq_sum_degree_sq, hn_eq, hm_eq, ← hs2_eq]; push_cast; rfl
  have hns2_real : (n : ℝ) * s2 ≤ target + 4 * (m : ℝ) ^ 2 := by
    have hr : ((n * s2 : ℕ) : ℝ) ≤ ((target + 4 * m * m : ℕ) : ℝ) := Nat.cast_le.mpr hns2_le
    push_cast at hr; linarith only [hr, show (m : ℝ) ^ 2 = m * m by ring]
  rw [hn_eq, hm_eq]
  refine ⟨by linarith only [hsig_eq, hns2_real], fun hcond heq ↦ ?_⟩
  have heq_nat : n * s2 = target + 4 * m * m := by
    have hr : ((n * s2 : ℕ) : ℝ) = ((target + 4 * m * m : ℕ) : ℝ) := by
      push_cast; linarith only [hsig_eq, heq, show (m : ℝ) ^ 2 = m * m by ring]
    exact Nat.cast_injective hr
  have hn_pos : 0 < n := hn_eq ▸ Nat.lt_of_lt_of_le (by decide : 0 < 2) hn2
  have hmul_le : n * s2 ≤ n * smallM1Ub n Δ k m := Nat.mul_le_mul_left n hs2_le
  have hub_eq_target : n * smallM1Ub n Δ k m = target + 4 * m * m :=
    le_antisymm hub_le (heq_nat ▸ hmul_le)
  have hs2_eq_ub : s2 = smallM1Ub n Δ k m :=
    Nat.eq_of_mul_eq_mul_left hn_pos (le_antisymm hmul_le (hub_eq_target ▸ heq_nat.symm.le))
  rw [hsig_eq, hs2_eq_ub, hub_eq hcond hub_eq_target]; push_cast; ring

private lemma star_sigma_cast_of_two_le {n : ℕ} (hn2 : 2 ≤ n) :
    (completeBipartiteGraph (Fin 1) (Fin (n - 1))).sigmaTotalIrregularity =
      (((n - 1) * (n - 2) ^ 2 : ℕ) : ℝ) := by
  rw [sigmaTotalIrregularity_completeBipartiteGraph, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hn2]; push_cast; ring

private lemma smallOrderCheck_star_of_le_nine {n : ℕ} (hn2 : 2 ≤ n) (hn9 : n ≤ 9) :
    smallOrderCheck n ((n - 1) * (n - 2) ^ 2) = true := by
  have h := (List.all_eq_true.mp smallOrderCheck_le_nine) (n - 2) (List.mem_range.mpr (by omega))
  simpa only [Nat.sub_add_cancel hn2, show n - 2 + 1 = n - 1 by omega] using h

/-- For `2 ≤ Fintype.card V ≤ 9`, every triangle-free graph `G` satisfies
$\sigma_t(G) \le \sigma_t(K_{1, |V| - 1})$. -/
theorem CliqueFree.sigmaTotalIrregularity_le_star_of_card_le_nine (hcf : G.CliqueFree 3)
    (hn2 : 2 ≤ Fintype.card V) (hn9 : Fintype.card V ≤ 9) : G.sigmaTotalIrregularity ≤
      (completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))).sigmaTotalIrregularity := by
  rw [star_sigma_cast_of_two_le hn2]
  exact (cliqueFree_three_small_order_bound hcf hn2 (smallOrderCheck_star_of_le_nine hn2 hn9)).1

/-- On `2 ≤ Fintype.card V ≤ 9` vertices, a connected triangle-free graph `G` attains
$\sigma_t(G) = \sigma_t(K_{1, |V| - 1})$ iff `G ≃g K_{1, |V| - 1}`. -/
theorem Connected.sigmaTotalIrregularity_eq_star_iff_of_card_le_nine (hconn : G.Connected)
    (hcf : G.CliqueFree 3) (hn2 : 2 ≤ Fintype.card V) (hn9 : Fintype.card V ≤ 9) :
    G.sigmaTotalIrregularity =
      (completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))).sigmaTotalIrregularity ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))) := by
  refine ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ e.sigmaTotalIrregularity_eq⟩
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn2
  have hcond : 4 ≤ Fintype.card V ∨ Fintype.card V - 1 ≤ #G.edgeFinset := by
    rcases le_or_gt 4 (Fintype.card V) with h4 | _; · exact Or.inl h4
    · have hsum : Fintype.card V ≤ 2 * #G.edgeFinset := by
        rw [← G.sum_degrees_eq_twice_card_edges]
        refine (show Fintype.card V = ∑ _u : V, 1 by simp).trans_le (Finset.sum_le_sum fun u _ ↦ ?_)
        obtain ⟨v, hvu⟩ := exists_ne u; obtain ⟨p⟩ := hconn u v
        cases p with | nil => exact (hvu rfl).elim | cons h _ => exact h.degree_pos_left
      exact Or.inr (by omega)
  have hrig := (cliqueFree_three_small_order_bound hcf hn2
    (smallOrderCheck_star_of_le_nine hn2 hn9)).2 hcond (heq.trans (star_sigma_cast_of_two_le hn2))
  obtain ⟨a, b, ha, hb, ⟨e⟩⟩ :=
    (SimpleGraph.isCompleteBipartite_iff_exists_iso_completeBipartiteGraph G).mp
      ((Connected.sigmaTotalIrregularity_eq_iff_isCompleteBipartite hconn hcf).mp hrig)
  have hab : a + b = Fintype.card V := by simpa using (Fintype.card_congr e.toEquiv).symm
  rcases (sigmaTotalIrregularity_completeBipartiteGraph_le_star_of_le_nine hn2 hn9 ha hb hab).2.mp
    (e.sigmaTotalIrregularity_eq.symm.trans heq) with rfl | rfl
  · obtain rfl : b = Fintype.card V - 1 := by omega
    exact ⟨e⟩
  · obtain rfl : a = Fintype.card V - 1 := by omega
    exact ⟨e.trans (completeBipartiteSwapIso _ _)⟩

/-- Star maximization across connected triangle-free graphs on `2 ≤ Fintype.card V ≤ 7` vertices. -/
theorem Connected.sigmaTotalIrregularity_le_star_of_card_le_seven (hconn : G.Connected)
    (hcf : G.CliqueFree 3) (hn2 : 2 ≤ Fintype.card V) (hn7 : Fintype.card V ≤ 7) :
    G.sigmaTotalIrregularity ≤
      (completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))).sigmaTotalIrregularity ∧
      (G.sigmaTotalIrregularity =
        (completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))).sigmaTotalIrregularity ↔
        Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1)))) :=
  ⟨CliqueFree.sigmaTotalIrregularity_le_star_of_card_le_nine hcf hn2 (by omega),
    Connected.sigmaTotalIrregularity_eq_star_iff_of_card_le_nine hconn hcf hn2 (by omega)⟩

private lemma cliqueFree_eq_isCompleteBipartite_of_small_eq (hcf : G.CliqueFree 3)
    {target : ℕ} (htarg : 0 < target) (hn4 : 4 ≤ Fintype.card V)
    (hchk : smallOrderCheck (Fintype.card V) target = true)
    (heq : G.sigmaTotalIrregularity = target) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = Fintype.card V ∧
      Nonempty (G ≃g completeBipartiteGraph (Fin a) (Fin b)) := by
  have hrig := (cliqueFree_three_small_order_bound hcf (by omega) hchk).2 (Or.inl hn4) heq
  have hE : 0 < #G.edgeFinset := by
    by_contra h0; rw [heq, show #G.edgeFinset = 0 by omega] at hrig; norm_num at hrig
    have : (0 : ℝ) < target := by exact_mod_cast htarg
    linarith
  obtain ⟨a, b, ha, hb, ⟨e⟩⟩ :=
    (SimpleGraph.isCompleteBipartite_iff_exists_iso_completeBipartiteGraph G).mp
      ((CliqueFree.sigmaTotalIrregularity_eq_iff_isCompleteBipartite hcf hE).mp hrig)
  exact ⟨a, b, ha, hb, by simpa using (Fintype.card_congr e.toEquiv).symm, ⟨e⟩⟩

/-- On `10` vertices, every triangle-free graph satisfies $\sigma_t(G) \le 576$, with equality iff
`G ≃g K_{1, 9}` or `G ≃g K_{2, 8}`. -/
theorem CliqueFree.sigmaTotalIrregularity_le_of_card_eq_ten (hcf : G.CliqueFree 3)
    (hn : Fintype.card V = 10) : G.sigmaTotalIrregularity ≤ 576 ∧ (G.sigmaTotalIrregularity = 576 ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin 9)) ∨
        Nonempty (G ≃g completeBipartiteGraph (Fin 2) (Fin 8))) := by
  have hchk : smallOrderCheck (Fintype.card V) 576 = true := hn ▸ smallOrderCheck_ten
  refine ⟨by simpa using (cliqueFree_three_small_order_bound hcf (by omega) hchk).1,
    ⟨fun heq ↦ ?_, fun h ↦ ?_⟩⟩
  · obtain ⟨a, b, ha, hb, hab, ⟨e⟩⟩ :=
      cliqueFree_eq_isCompleteBipartite_of_small_eq hcf (by omega) (by omega) hchk heq
    rcases (sigmaTotalIrregularity_completeBipartiteGraph_ten_le ha hb (by omega)).2.mp
      (e.sigmaTotalIrregularity_eq.symm.trans heq) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [Or.inl ⟨e⟩, Or.inl ⟨e.trans (completeBipartiteSwapIso _ _)⟩,
      Or.inr ⟨e⟩, Or.inr ⟨e.trans (completeBipartiteSwapIso _ _)⟩]
  · rcases h with h1 | h1 <;> obtain ⟨e⟩ := h1 <;>
      (rw [e.sigmaTotalIrregularity_eq, sigmaTotalIrregularity_completeBipartiteGraph]; norm_num)

/-- On `11` vertices, every triangle-free graph satisfies $\sigma_t(G) \le 882$, with equality iff
`G ≃g K_{2, 9}`. -/
theorem CliqueFree.sigmaTotalIrregularity_le_of_card_eq_eleven (hcf : G.CliqueFree 3)
    (hn : Fintype.card V = 11) : G.sigmaTotalIrregularity ≤ 882 ∧ (G.sigmaTotalIrregularity = 882 ↔
      Nonempty (G ≃g completeBipartiteGraph (Fin 2) (Fin 9))) := by
  have hchk : smallOrderCheck (Fintype.card V) 882 = true := hn ▸ smallOrderCheck_eleven
  refine ⟨by simpa using (cliqueFree_three_small_order_bound hcf (by omega) hchk).1,
    ⟨fun heq ↦ ?_, fun ⟨e⟩ ↦ ?_⟩⟩
  · obtain ⟨a, b, ha, hb, hab, ⟨e⟩⟩ :=
      cliqueFree_eq_isCompleteBipartite_of_small_eq hcf (by omega) (by omega) hchk heq
    rcases (sigmaTotalIrregularity_completeBipartiteGraph_eleven_le ha hb (by omega)).2.mp
      (e.sigmaTotalIrregularity_eq.symm.trans heq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨e⟩, ⟨e.trans (completeBipartiteSwapIso _ _)⟩]
  · rw [e.sigmaTotalIrregularity_eq, sigmaTotalIrregularity_completeBipartiteGraph]; norm_num

end SmallOrderTriangleFree

/-! ### 3. Extremal and Balanced Complete Bipartite Graphs ($n \ge 7$) -/

section ExtremalCompleteBipartite

/-- Lower critical root $\frac{n(2 - \sqrt{2})}{4}$ for complete bipartite irregularity. -/
noncomputable def bipartiteLowerRoot (n : ℕ) : ℝ := (n : ℝ) * (2 - Real.sqrt 2) / 4
/-- Definitional expansion of `bipartiteLowerRoot`. -/
theorem bipartiteLowerRoot_def (n : ℕ) :
    bipartiteLowerRoot n = (n : ℝ) * (2 - Real.sqrt 2) / 4 := by rfl

/-- Upper critical root $\frac{n(2 + \sqrt{2})}{4}$ for complete bipartite irregularity. -/
noncomputable def bipartiteUpperRoot (n : ℕ) : ℝ := (n : ℝ) * (2 + Real.sqrt 2) / 4
/-- Definitional expansion of `bipartiteUpperRoot`. -/
theorem bipartiteUpperRoot_def (n : ℕ) :
    bipartiteUpperRoot n = (n : ℝ) * (2 + Real.sqrt 2) / 4 := by rfl

/-- Exact sum identity `bipartiteLowerRoot n + bipartiteUpperRoot n = n`. -/
theorem bipartiteLowerRoot_add_bipartiteUpperRoot (n : ℕ) :
    bipartiteLowerRoot n + bipartiteUpperRoot n = (n : ℝ) := by
  rw [bipartiteLowerRoot_def, bipartiteUpperRoot_def]; ring

private lemma floor_add_ceil_sub_nat (n : ℕ) (x : ℝ) : ⌊x⌋ + ⌈(n : ℝ) - x⌉ = (n : ℤ) := by
  have : ⌈(n : ℝ) - x⌉ = (n : ℤ) - ⌊x⌋ := Int.ceil_eq_iff.mpr
    ⟨by have := Int.lt_floor_add_one x; push_cast; linarith,
      by have := Int.floor_le x; push_cast; linarith⟩
  omega

/-- Floor-ceiling partition identity `⌊bipartiteLowerRoot n⌋ + ⌈bipartiteUpperRoot n⌉ = n`. -/
theorem floor_bipartiteLowerRoot_add_ceil_bipartiteUpperRoot (n : ℕ) :
    ⌊bipartiteLowerRoot n⌋ + ⌈bipartiteUpperRoot n⌉ = (n : ℤ) :=
  (show bipartiteUpperRoot n = (n : ℝ) - bipartiteLowerRoot n by
    linarith [bipartiteLowerRoot_add_bipartiteUpperRoot n]) ▸ floor_add_ceil_sub_nat n _

/-- Ceiling-floor partition identity `⌈bipartiteLowerRoot n⌉ + ⌊bipartiteUpperRoot n⌋ = n`. -/
theorem ceil_bipartiteLowerRoot_add_floor_bipartiteUpperRoot (n : ℕ) :
    ⌈bipartiteLowerRoot n⌉ + ⌊bipartiteUpperRoot n⌋ = (n : ℤ) := by
  rw [show bipartiteLowerRoot n = (n : ℝ) - bipartiteUpperRoot n by
    linarith [bipartiteLowerRoot_add_bipartiteUpperRoot n], add_comm]
  exact floor_add_ceil_sub_nat n (bipartiteUpperRoot n)

/-- Strict root ordering $0 < r_-(n) < \frac{n}{4} < \frac{n}{2} < \frac{3n}{4} < r_+(n) < n$. -/
theorem bipartiteRoot_strict_bounds {n : ℕ} (hn : 1 ≤ n) :
    0 < bipartiteLowerRoot n ∧ bipartiteLowerRoot n < (n : ℝ) / 4 ∧
      (n : ℝ) / 4 < (n : ℝ) / 2 ∧ (n : ℝ) / 2 < 3 * (n : ℝ) / 4 ∧
      3 * (n : ℝ) / 4 < bipartiteUpperRoot n ∧ bipartiteUpperRoot n < (n : ℝ) := by
  have : (0 : ℝ) < n := by positivity
  have : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [bipartiteLowerRoot_def, bipartiteUpperRoot_def]
  exact ⟨by nlinarith, by nlinarith, by linarith, by linarith, by nlinarith, by nlinarith⟩

/-- For `7 ≤ n`, the lower critical root satisfies `1 < bipartiteLowerRoot n`. -/
theorem one_lt_bipartiteLowerRoot {n : ℕ} (hn : 7 ≤ n) : 1 < bipartiteLowerRoot n := by
  have hn7 : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : ((n : ℝ) * Real.sqrt 2) ^ 2 < (2 * n - 4) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith
  rw [bipartiteLowerRoot_def]; nlinarith [Real.sqrt_nonneg 2]

/-- Floor and ceiling bounds on `bipartiteLowerRoot n` and `bipartiteUpperRoot n` for `7 ≤ n`. -/
theorem bipartiteRoot_floor_ceil_bounds {n : ℕ} (hn : 7 ≤ n) :
    1 ≤ ⌊bipartiteLowerRoot n⌋ ∧ ⌈bipartiteLowerRoot n⌉ ≤ ⌈(n : ℝ) / 4⌉ ∧
      ⌊3 * (n : ℝ) / 4⌋ ≤ ⌊bipartiteUpperRoot n⌋ ∧ ⌈bipartiteUpperRoot n⌉ < (n : ℤ) := by
  have hb := bipartiteRoot_strict_bounds (by omega : 1 ≤ n)
  have hsum := floor_bipartiteLowerRoot_add_ceil_bipartiteUpperRoot n
  have hfl1 : 1 ≤ ⌊bipartiteLowerRoot n⌋ :=
    Int.le_floor.mpr (by exact_mod_cast (one_lt_bipartiteLowerRoot hn).le)
  exact ⟨hfl1, Int.ceil_mono hb.2.1.le, Int.floor_mono hb.2.2.2.2.1.le, by omega⟩

/-- Quartic objective polynomial $f_n(x) = x(n - x)(2x - n)^2$. -/
def bipartitePoly (n : ℕ) (x : ℝ) : ℝ := x * ((n : ℝ) - x) * (2 * x - (n : ℝ)) ^ 2
/-- Definitional expansion of `bipartitePoly`. -/
theorem bipartitePoly_def (n : ℕ) (x : ℝ) :
    bipartitePoly n x = x * ((n : ℝ) - x) * (2 * x - (n : ℝ)) ^ 2 := by rfl

/-- Quartic expansion and completed-square representation of `bipartitePoly n x`. -/
theorem bipartitePoly_eq_quartic_and_completed_sq (n : ℕ) (x : ℝ) :
    bipartitePoly n x =
      -4 * x ^ 4 + 8 * (n : ℝ) * x ^ 3 - 5 * (n : ℝ) ^ 2 * x ^ 2 + (n : ℝ) ^ 3 * x ∧
      bipartitePoly n x =
      (n : ℝ) ^ 4 / 16 - (2 * (x - (n : ℝ) / 2) ^ 2 - (n : ℝ) ^ 2 / 4) ^ 2 := by
  rw [bipartitePoly_def]; exact ⟨by ring, by ring⟩

/-- Symmetry `bipartitePoly n (n - x) = bipartitePoly n x`. -/
theorem bipartitePoly_sub (n : ℕ) (x : ℝ) :
    bipartitePoly n ((n : ℝ) - x) = bipartitePoly n x := by
  rw [bipartitePoly_def, bipartitePoly_def]; ring

/-- Exact factorization of the formal first derivative of `bipartitePoly n`. -/
theorem bipartitePoly_deriv_factorization (n : ℕ) (x : ℝ) :
    -16 * x ^ 3 + 24 * (n : ℝ) * x ^ 2 - 10 * (n : ℝ) ^ 2 * x + (n : ℝ) ^ 3 =
      -8 * (2 * x - (n : ℝ)) * (x - bipartiteLowerRoot n) * (x - bipartiteUpperRoot n) := by
  rw [bipartiteLowerRoot_def, bipartiteUpperRoot_def]
  linear_combination -((n : ℝ) ^ 2 * (2 * x - n) / 2) * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))

/-- Interval monotonicity of `bipartitePoly n` across its four critical subintervals of `[0, n]`. -/
theorem bipartitePoly_interval_monotonicity (n : ℕ) :
    MonotoneOn (bipartitePoly n) (Set.Icc 0 (bipartiteLowerRoot n)) ∧
      AntitoneOn (bipartitePoly n) (Set.Icc (bipartiteLowerRoot n) ((n : ℝ) / 2)) ∧
      MonotoneOn (bipartitePoly n) (Set.Icc ((n : ℝ) / 2) (bipartiteUpperRoot n)) ∧
      AntitoneOn (bipartitePoly n) (Set.Icc (bipartiteUpperRoot n) (n : ℝ)) := by
  have hr_sq : 2 * (bipartiteLowerRoot n - n / 2) ^ 2 = (n : ℝ) ^ 2 / 4 := by
    rw [bipartiteLowerRoot_def]
    linear_combination ((n : ℝ) ^ 2 / 8) * (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  have hr_le : bipartiteLowerRoot n ≤ n / 2 := by
    rw [bipartiteLowerRoot_def]
    nlinarith [Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2), Nat.cast_nonneg (α := ℝ) n]
  have hmono1 : MonotoneOn (bipartitePoly n) (Set.Icc 0 (bipartiteLowerRoot n)) := fun x hx y hy
      _ ↦ by
    rw [(bipartitePoly_eq_quartic_and_completed_sq n x).2,
      (bipartitePoly_eq_quartic_and_completed_sq n y).2]
    nlinarith [hx.2, hy.2, hr_sq, hr_le,
      show 2 * (y - n / 2) ^ 2 ≤ 2 * (x - n / 2) ^ 2 by nlinarith [hx.2, hy.2, hr_le],
      show (n : ℝ) ^ 2 / 4 ≤ 2 * (y - n / 2) ^ 2 by nlinarith [hx.2, hy.2, hr_sq, hr_le]]
  have hanti1 : AntitoneOn (bipartitePoly n) (Set.Icc (bipartiteLowerRoot n) ((n : ℝ) / 2)) :=
    fun x hx y hy _ ↦ by
      rw [(bipartitePoly_eq_quartic_and_completed_sq n x).2,
        (bipartitePoly_eq_quartic_and_completed_sq n y).2]
      nlinarith [hx.1, hx.2, hy.2, hr_sq, hr_le,
        show 2 * (y - n / 2) ^ 2 ≤ 2 * (x - n / 2) ^ 2 by nlinarith [hx.2, hy.2],
        show 2 * (x - n / 2) ^ 2 ≤ (n : ℝ) ^ 2 / 4 by nlinarith [hx.1, hx.2, hr_sq, hr_le]]
  have hsum := bipartiteLowerRoot_add_bipartiteUpperRoot n
  refine ⟨hmono1, hanti1, fun x hx y hy _ ↦ ?_, fun x hx y hy _ ↦ ?_⟩ <;>
    rw [← bipartitePoly_sub n x, ← bipartitePoly_sub n y]
  · exact hanti1 ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
      (by linarith)
  · exact hmono1 ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
      (by linarith)

private lemma sigma_completeBipartite_eq_poly {n a b : ℕ} (hab : a + b = n) :
    (completeBipartiteGraph (Fin a) (Fin b)).sigmaTotalIrregularity =
      bipartitePoly n ((min a b : ℕ) : ℝ) := by
  rw [sigmaTotalIrregularity_completeBipartiteGraph, bipartitePoly_def]
  have hab' : (a : ℝ) + b = n := by exact_mod_cast hab
  rcases le_total a b with hle | hle
  · rw [min_eq_left hle, show (b : ℝ) = n - a by linarith]; ring
  · rw [min_eq_right hle, show (a : ℝ) = n - b by linarith]; ring

private lemma toNat_cast_eq {z : ℤ} (hz : 0 ≤ z) : (z.toNat : ℤ) = z ∧ ((z.toNat : ℕ) : ℝ) = z :=
  ⟨Int.toNat_of_nonneg hz, by exact_mod_cast Int.toNat_of_nonneg hz⟩

/-- Floor/ceiling complete bipartite maximization on `n = Fintype.card V ≥ 7` vertices. -/
theorem IsCompleteBipartite.sigmaTotalIrregularity_le_max_floor_ceil {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 7 ≤ Fintype.card V)
    (hG : G.IsCompleteBipartite) :
    let n := Fintype.card V
    let a₁ := ⌊bipartiteLowerRoot n⌋.toNat; let b₁ := ⌈bipartiteUpperRoot n⌉.toNat
    let a₂ := ⌈bipartiteLowerRoot n⌉.toNat; let b₂ := ⌊bipartiteUpperRoot n⌋.toNat
    0 < a₁ ∧ 0 < b₁ ∧ a₁ + b₁ = n ∧ 0 < a₂ ∧ 0 < b₂ ∧ a₂ + b₂ = n ∧
      (completeBipartiteGraph (Fin a₁) (Fin b₁)).sigmaTotalIrregularity =
        (⌊bipartiteLowerRoot n⌋ : ℝ) * (⌈bipartiteUpperRoot n⌉ : ℝ) *
          ((⌈bipartiteUpperRoot n⌉ : ℝ) - (⌊bipartiteLowerRoot n⌋ : ℝ)) ^ 2 ∧
      (completeBipartiteGraph (Fin a₂) (Fin b₂)).sigmaTotalIrregularity =
        (⌈bipartiteLowerRoot n⌉ : ℝ) * (⌊bipartiteUpperRoot n⌋ : ℝ) *
          ((⌊bipartiteUpperRoot n⌋ : ℝ) - (⌈bipartiteLowerRoot n⌉ : ℝ)) ^ 2 ∧
      G.sigmaTotalIrregularity ≤
        max (completeBipartiteGraph (Fin a₁) (Fin b₁)).sigmaTotalIrregularity
          (completeBipartiteGraph (Fin a₂) (Fin b₂)).sigmaTotalIrregularity := by
  dsimp only; set n := Fintype.card V
  obtain ⟨hfl_lo, hcl_ub, hfu_ge, _⟩ := bipartiteRoot_floor_ceil_bounds hn
  have hsum1 := floor_bipartiteLowerRoot_add_ceil_bipartiteUpperRoot n
  have hsum2 := ceil_bipartiteLowerRoot_add_floor_bipartiteUpperRoot n
  have hfc_lo := Int.floor_le_ceil (bipartiteLowerRoot n)
  have hfc_hi := Int.floor_le_ceil (bipartiteUpperRoot n)
  have h34_gt : ⌈(n : ℝ) / 4⌉ ≤ ⌊3 * (n : ℝ) / 4⌋ := by
    have : ⌈(n : ℝ) / 4⌉ - 1 < ⌊3 * (n : ℝ) / 4⌋ := by
      have : (7 : ℝ) ≤ n := by exact_mod_cast hn
      exact_mod_cast (by linarith [Int.ceil_lt_add_one ((n : ℝ) / 4),
        Int.lt_floor_add_one (3 * (n : ℝ) / 4)] : (⌈(n : ℝ) / 4⌉ : ℝ) - 1 < ⌊3 * (n : ℝ) / 4⌋)
    omega
  set a₁ := ⌊bipartiteLowerRoot n⌋.toNat; set b₁ := ⌈bipartiteUpperRoot n⌉.toNat
  set a₂ := ⌈bipartiteLowerRoot n⌉.toNat; set b₂ := ⌊bipartiteUpperRoot n⌋.toNat
  obtain ⟨ha1_z, ha1_c⟩ := toNat_cast_eq (by omega : 0 ≤ ⌊bipartiteLowerRoot n⌋)
  obtain ⟨hb1_z, hb1_c⟩ := toNat_cast_eq (by omega : 0 ≤ ⌈bipartiteUpperRoot n⌉)
  obtain ⟨ha2_z, ha2_c⟩ := toNat_cast_eq (by omega : 0 ≤ ⌈bipartiteLowerRoot n⌉)
  obtain ⟨hb2_z, hb2_c⟩ := toNat_cast_eq (by omega : 0 ≤ ⌊bipartiteUpperRoot n⌋)
  have hab1 : a₁ + b₁ = n := by omega
  have hab2 : a₂ + b₂ = n := by omega
  refine ⟨by omega, by omega, hab1, by omega, by omega, hab2,
    by rw [sigmaTotalIrregularity_completeBipartiteGraph, ha1_c, hb1_c]; ring,
    by rw [sigmaTotalIrregularity_completeBipartiteGraph, ha2_c, hb2_c]; ring, ?_⟩
  obtain ⟨a, b, _, _, ⟨e⟩⟩ :=
    (SimpleGraph.isCompleteBipartite_iff_exists_iso_completeBipartiteGraph G).mp hG
  have hab : a + b = n := by simpa [n] using (Fintype.card_congr e.toEquiv).symm
  rw [e.sigmaTotalIrregularity_eq, sigma_completeBipartite_eq_poly hab,
    sigma_completeBipartite_eq_poly hab1, sigma_completeBipartite_eq_poly hab2,
    min_eq_left (by omega : a₁ ≤ b₁), min_eq_left (by omega : a₂ ≤ b₂)]
  set s := min a b; obtain ⟨hmono, hanti, -, -⟩ := bipartitePoly_interval_monotonicity n
  rcases le_or_gt (s : ℝ) (bipartiteLowerRoot n) with hs_lo | hs_hi
  · refine le_max_of_le_left (hmono ⟨Nat.cast_nonneg s, hs_lo⟩
      ⟨Nat.cast_nonneg a₁, ha1_c ▸ Int.floor_le _⟩ ?_)
    rw [ha1_c]; exact_mod_cast Int.le_floor.mpr (by exact_mod_cast hs_lo)
  · have hs_ge : (a₂ : ℝ) ≤ s := by
      rw [ha2_c]; exact_mod_cast Int.ceil_le.mpr (by exact_mod_cast hs_hi.le)
    have h2s : 2 * (s : ℝ) ≤ n := by exact_mod_cast (show 2 * s ≤ n by omega)
    exact le_max_of_le_right
      (hanti ⟨ha2_c ▸ Int.le_ceil _, by linarith⟩ ⟨hs_hi.le, by linarith⟩ hs_ge)

/-- Disjunctive extremal form across all complete bipartite graphs on `V` for `7 ≤ |V|`. -/
theorem completeBipartite_max_floor_or_ceil (V : Type*) [Fintype V] (hn : 7 ≤ Fintype.card V) :
    let n := Fintype.card V
    (∀ G : SimpleGraph V, ∀ [DecidableRel G.Adj], G.IsCompleteBipartite →
      G.sigmaTotalIrregularity ≤ (completeBipartiteGraph (Fin ⌊bipartiteLowerRoot n⌋.toNat)
        (Fin ⌈bipartiteUpperRoot n⌉.toNat)).sigmaTotalIrregularity) ∨
    (∀ G : SimpleGraph V, ∀ [DecidableRel G.Adj], G.IsCompleteBipartite →
      G.sigmaTotalIrregularity ≤ (completeBipartiteGraph (Fin ⌈bipartiteLowerRoot n⌉.toNat)
        (Fin ⌊bipartiteUpperRoot n⌋.toNat)).sigmaTotalIrregularity) := by
  dsimp only
  rcases le_total
    (completeBipartiteGraph (Fin ⌈bipartiteLowerRoot (Fintype.card V)⌉.toNat)
      (Fin ⌊bipartiteUpperRoot (Fintype.card V)⌋.toNat)).sigmaTotalIrregularity
    (completeBipartiteGraph (Fin ⌊bipartiteLowerRoot (Fintype.card V)⌋.toNat)
      (Fin ⌈bipartiteUpperRoot (Fintype.card V)⌉.toNat)).sigmaTotalIrregularity with hle | hle
  · exact Or.inl fun G _ hG ↦ (IsCompleteBipartite.sigmaTotalIrregularity_le_max_floor_ceil hn
      hG).2.2.2.2.2.2.2.2.trans (max_eq_left hle).le
  · exact Or.inr fun G _ hG ↦ (IsCompleteBipartite.sigmaTotalIrregularity_le_max_floor_ceil hn
      hG).2.2.2.2.2.2.2.2.trans (max_eq_right hle).le

/-- Closed form of $K_{\lfloor n/2 \rfloor, \lceil n/2 \rceil}$ for even and odd `n`. -/
theorem sigmaTotalIrregularity_completeBipartiteGraph_div_two (n : ℕ) :
    (Even n →
      (completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))).sigmaTotalIrregularity = 0) ∧
    (Odd n → (completeBipartiteGraph (Fin (n / 2)) (Fin ((n + 1) / 2))).sigmaTotalIrregularity =
      (⌊(n : ℝ) / 2⌋ : ℝ) * (⌈(n : ℝ) / 2⌉ : ℝ)) := by
  rw [sigmaTotalIrregularity_completeBipartiteGraph]; refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · subst hk; rw [show (k + k) / 2 = k by omega, show (k + k + 1) / 2 = k by omega]; ring
  · subst hk
    have hfl : ⌊((2 * k + 1 : ℕ) : ℝ) / 2⌋ = (k : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hcl : ⌈((2 * k + 1 : ℕ) : ℝ) / 2⌉ = (k : ℤ) + 1 :=
      Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [show (2 * k + 1) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega, hfl, hcl]
    push_cast; ring

/-- Balanced complete bipartite minimization across all complete bipartite graphs on `V`. -/
theorem IsCompleteBipartite.sigmaTotalIrregularity_div_two_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsCompleteBipartite) :
    (completeBipartiteGraph (Fin (Fintype.card V / 2))
      (Fin ((Fintype.card V + 1) / 2))).sigmaTotalIrregularity ≤ G.sigmaTotalIrregularity ∧
      (G.sigmaTotalIrregularity = (completeBipartiteGraph (Fin (Fintype.card V / 2))
        (Fin ((Fintype.card V + 1) / 2))).sigmaTotalIrregularity ↔
        Nonempty (G ≃g completeBipartiteGraph (Fin (Fintype.card V / 2))
          (Fin ((Fintype.card V + 1) / 2)))) := by
  set n := Fintype.card V
  obtain ⟨a, b, ha, hb, ⟨e⟩⟩ :=
    (SimpleGraph.isCompleteBipartite_iff_exists_iso_completeBipartiteGraph G).mp hG
  have hab : a + b = n := by simpa [n] using (Fintype.card_congr e.toEquiv).symm
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have h0 := (sigmaTotalIrregularity_completeBipartiteGraph_div_two n).1 ⟨k, hk⟩
    refine ⟨h0 ▸ G.sigmaTotalIrregularity_nonneg, ⟨fun heq ↦ ?_, fun ⟨f⟩ ↦
      f.sigmaTotalIrregularity_eq⟩⟩
    rw [h0, e.sigmaTotalIrregularity_eq, sigmaTotalIrregularity_completeBipartiteGraph] at heq
    have ha_pos : (0 : ℝ) < a := by positivity
    have hb_pos : (0 : ℝ) < b := by positivity
    have : a = b := Nat.cast_injective (R := ℝ) (sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp heq).resolve_left (mul_ne_zero ha_pos.ne' hb_pos.ne'))))
    obtain rfl : a = n / 2 := by omega
    obtain rfl : b = (n + 1) / 2 := by omega
    exact ⟨e⟩
  · set s := min a b; have hs_pos : 1 ≤ s := le_min ha hb; have hs_le : s ≤ k := by omega
    have hG_eq : G.sigmaTotalIrregularity =
        ((s * (2 * k + 1 - s) * (2 * k + 1 - 2 * s) ^ 2 : ℕ) : ℝ) := by
      rw [e.sigmaTotalIrregularity_eq, sigma_completeBipartite_eq_poly hab,
        show min a b = s from rfl, bipartitePoly_def, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sub (by omega), Nat.cast_sub (by omega), hk]; push_cast; ring
    have hmin_eq : (completeBipartiteGraph (Fin (n / 2))
        (Fin ((n + 1) / 2))).sigmaTotalIrregularity = ((k * (k + 1) : ℕ) : ℝ) := by
      rw [sigmaTotalIrregularity_completeBipartiteGraph, show n / 2 = k by omega,
        show (n + 1) / 2 = k + 1 by omega]; push_cast; ring
    rcases eq_or_lt_of_le hs_le with hsk | hslt
    · have heq_val : G.sigmaTotalIrregularity = (completeBipartiteGraph (Fin (n / 2))
          (Fin ((n + 1) / 2))).sigmaTotalIrregularity := by
        rw [hG_eq, hmin_eq, hsk, show 2 * k + 1 - k = k + 1 by omega,
          show 2 * k + 1 - 2 * k = 1 by omega]; norm_num
      refine ⟨heq_val.ge, ⟨fun _ ↦ ?_, fun ⟨f⟩ ↦ f.sigmaTotalIrregularity_eq⟩⟩
      rcases le_total a b with hle | hle
      · have : s = a := min_eq_left hle
        obtain rfl : a = n / 2 := by omega
        obtain rfl : b = (n + 1) / 2 := by omega
        exact ⟨e⟩
      · have : s = b := min_eq_right hle
        obtain rfl : b = n / 2 := by omega
        obtain rfl : a = (n + 1) / 2 := by omega
        exact ⟨e.trans (completeBipartiteSwapIso _ _)⟩
    · have hgap : (completeBipartiteGraph (Fin (n / 2))
          (Fin ((n + 1) / 2))).sigmaTotalIrregularity < G.sigmaTotalIrregularity := by
        rw [hmin_eq, hG_eq]; norm_cast
        zify [show s ≤ 2 * k + 1 by omega, show 2 * s ≤ 2 * k + 1 by omega]
        have h1 : (k : ℤ) < s * (2 * k + 1 - 2 * s) ^ 2 := by
          linarith [show 4 * ((s : ℤ) * ((k : ℤ) - s) ^ 2) + (4 * s - 1) * (k - s) =
              s * (2 * k + 1 - 2 * s) ^ 2 - k by ring,
            show (0 : ℤ) ≤ (s : ℤ) * ((k : ℤ) - s) ^ 2 by positivity,
            show (0 : ℤ) < (4 * (s : ℤ) - 1) * (k - s) by nlinarith]
        have : (k : ℤ) + 1 < 2 * k + 1 - s := by omega
        nlinarith [mul_lt_mul_of_pos_right h1 (by omega : (0 : ℤ) < k + 1)]
      exact ⟨hgap.le, ⟨fun heq ↦ (hgap.ne' heq).elim, fun ⟨f⟩ ↦
        (hgap.ne' f.sigmaTotalIrregularity_eq).elim⟩⟩

private lemma floor_mul_ceil_lt_of_sandwich {n : ℕ} (hn : 7 ≤ n) {a b : ℤ}
    (ha1 : 1 ≤ a) (ha2 : a ≤ ⌈(n : ℝ) / 4⌉) (hb1 : ⌊3 * (n : ℝ) / 4⌋ ≤ b) :
    (⌊(n : ℝ) / 2⌋ : ℝ) * (⌈(n : ℝ) / 2⌉ : ℝ) <
      (completeBipartiteGraph (Fin a.toNat) (Fin b.toNat)).sigmaTotalIrregularity := by
  have hceil4 : 4 * ⌈(n : ℝ) / 4⌉ < (n : ℤ) + 4 := by
    exact_mod_cast (by linarith [Int.ceil_lt_add_one ((n : ℝ) / 4)] :
      4 * (⌈(n : ℝ) / 4⌉ : ℝ) < n + 4)
  have hfl34 : 3 * (n : ℤ) - 4 < 4 * ⌊3 * (n : ℝ) / 4⌋ := by
    exact_mod_cast (by linarith [Int.lt_floor_add_one (3 * (n : ℝ) / 4)] :
      3 * (n : ℝ) - 4 < 4 * ⌊3 * (n : ℝ) / 4⌋)
  have hcl2 : 2 * ⌈(n : ℝ) / 2⌉ < (n : ℤ) + 2 := by
    exact_mod_cast (by linarith [Int.ceil_lt_add_one ((n : ℝ) / 2)] :
      2 * (⌈(n : ℝ) / 2⌉ : ℝ) < n + 2)
  have hfl_ub : 2 * (⌊(n : ℝ) / 2⌋ : ℝ) ≤ n := by linarith [Int.floor_le ((n : ℝ) / 2)]
  have hcl_ub : 2 * (⌈(n : ℝ) / 2⌉ : ℝ) ≤ n + 1 := by
    exact_mod_cast (show 2 * ⌈(n : ℝ) / 2⌉ ≤ (n : ℤ) + 1 by omega)
  have hfl_nn : (0 : ℝ) ≤ ⌊(n : ℝ) / 2⌋ := by
    exact_mod_cast Int.floor_nonneg.mpr (by positivity : (0 : ℝ) ≤ n / 2)
  have hcl_nn : (0 : ℝ) ≤ ⌈(n : ℝ) / 2⌉ := by
    exact_mod_cast Int.ceil_nonneg (by positivity : (0 : ℝ) ≤ n / 2)
  have ha1' : (1 : ℝ) ≤ a := by exact_mod_cast ha1
  have hb_lo : 3 * (n : ℝ) - 3 ≤ 4 * b := by exact_mod_cast (show 3 * (n : ℤ) - 3 ≤ 4 * b by omega)
  have hba_lo : 2 * (n : ℝ) - 6 ≤ 4 * ((b : ℝ) - a) := by
    exact_mod_cast (show 2 * (n : ℤ) - 6 ≤ 4 * (b - a) by omega)
  set t : ℝ := (n : ℝ) - 7; have ht : 0 ≤ t := sub_nonneg.mpr (by exact_mod_cast hn)
  have hrhs := mul_le_mul (show (3 * t + 18) / 4 ≤ (a : ℝ) * b by nlinarith)
    (show ((t + 4) / 2) ^ 2 ≤ ((a : ℝ) - b) ^ 2 by nlinarith) (by positivity) (by nlinarith)
  have hlhs : (⌊(n : ℝ) / 2⌋ : ℝ) * ⌈(n : ℝ) / 2⌉ ≤ (t + 7) * (t + 8) / 4 := by nlinarith
  have hpos : 0 < (3 * t ^ 3 + 38 * t ^ 2 + 132 * t + 64) / 16 := by positivity
  rw [sigmaTotalIrregularity_completeBipartiteGraph, (toNat_cast_eq (by omega : 0 ≤ a)).2,
    (toNat_cast_eq (by omega : 0 ≤ b)).2]
  linarith [show (3 * t + 18) / 4 * ((t + 4) / 2) ^ 2 - (t + 7) * (t + 8) / 4 =
    (3 * t ^ 3 + 38 * t ^ 2 + 132 * t + 64) / 16 by ring]

/-- Strict separation of $K_{\lfloor r_-(n) \rfloor, \lceil r_+(n) \rceil}$ from
$\lfloor n/2 \rfloor \lceil n/2 \rceil$ for `7 ≤ n`. -/
theorem floor_mul_ceil_div_two_lt_sigmaTotalIrregularity_floor_ceil {n : ℕ} (hn : 7 ≤ n) :
    (⌊(n : ℝ) / 2⌋ : ℝ) * (⌈(n : ℝ) / 2⌉ : ℝ) <
      (completeBipartiteGraph (Fin ⌊bipartiteLowerRoot n⌋.toNat)
        (Fin ⌈bipartiteUpperRoot n⌉.toNat)).sigmaTotalIrregularity := by
  obtain ⟨h1, h2, h3, _⟩ := bipartiteRoot_floor_ceil_bounds hn
  exact floor_mul_ceil_lt_of_sandwich hn h1 (le_trans (Int.floor_le_ceil _) h2)
    (le_trans h3 (Int.floor_le_ceil _))

/-- Strict separation of $K_{\lceil r_-(n) \rceil, \lfloor r_+(n) \rfloor}$ from
$\lfloor n/2 \rfloor \lceil n/2 \rceil$ for `7 ≤ n`. -/
theorem floor_mul_ceil_div_two_lt_sigmaTotalIrregularity_ceil_floor {n : ℕ} (hn : 7 ≤ n) :
    (⌊(n : ℝ) / 2⌋ : ℝ) * (⌈(n : ℝ) / 2⌉ : ℝ) <
      (completeBipartiteGraph (Fin ⌈bipartiteLowerRoot n⌉.toNat)
        (Fin ⌊bipartiteUpperRoot n⌋.toNat)).sigmaTotalIrregularity := by
  obtain ⟨h1, h2, h3, _⟩ := bipartiteRoot_floor_ceil_bounds hn
  exact floor_mul_ceil_lt_of_sandwich hn (le_trans h1 (Int.floor_le_ceil _)) h2 h3

end ExtremalCompleteBipartite

/-! ### 4. Application in Graph Energy -/

section GraphEnergyApplication
variable {V : Type*} [Fintype V]

private lemma one_le_degree_of_connected [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (u : V) : 1 ≤ G.degree u := by
  obtain ⟨v, hvu⟩ := exists_ne u; obtain ⟨p⟩ := hG u v
  cases p with | nil => exact (hvu rfl).elim | cons hadj _ => exact hadj.degree_pos_left

/-- On any nontrivial connected graph `G`, $|V|\sqrt{\delta(G)} > 0$. -/
theorem Connected.card_mul_sqrt_minDegree_pos [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    0 < (Fintype.card V : ℝ) * Real.sqrt (G.minDegree : ℝ) := by
  obtain ⟨u, hu⟩ := G.exists_minimal_degree_vertex
  have hδ : (1 : ℝ) ≤ G.minDegree := hu ▸ by exact_mod_cast one_le_degree_of_connected hG u
  exact mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Real.sqrt_pos.mpr (by linarith))

/-- Vertexwise strengthened AM-GM inequality on a nontrivial connected graph `G`. -/
theorem Connected.two_add_sq_mul_sqrt_degree_le [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) (u : V) :
    let n : ℝ := Fintype.card V; let m : ℝ := #G.edgeFinset; let d : ℝ := G.degree u
    (2 + (n * d - 2 * m) ^ 2 / (2 * (n ^ 2 * d ^ 2 + 4 * m ^ 2))) *
      Real.sqrt (d / (2 * m * n)) ≤ d / (2 * m) + 1 / n := by
  dsimp only; set n : ℝ := (Fintype.card V : ℝ); set m : ℝ := (#G.edgeFinset : ℝ)
  set d : ℝ := (G.degree u : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 0 < m := Nat.cast_pos.mpr (card_edgeFinset_pos_of_connected_of_nontrivial hG)
  have hd : 0 < d := Nat.cast_pos.mpr (one_le_degree_of_connected hG u)
  have hmul := mul_le_mul_of_nonneg_right (two_add_sq_sub_div_le_sqrt_div_add_sqrt_div
    (by positivity : 0 < d / (2 * m)) (by positivity : 0 < 1 / n))
    (Real.sqrt_nonneg (d / (2 * m) * (1 / n)))
  rw [show (Real.sqrt ((d / (2 * m)) / (1 / n)) + Real.sqrt ((1 / n) / (d / (2 * m)))) *
      Real.sqrt (d / (2 * m) * (1 / n)) = d / (2 * m) + 1 / n by
      rw [add_mul, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
        show d / (2 * m) / (1 / n) * (d / (2 * m) * (1 / n)) = (d / (2 * m)) ^ 2 by field_simp,
        show (1 / n) / (d / (2 * m)) * (d / (2 * m) * (1 / n)) = (1 / n) ^ 2 by field_simp,
        Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)],
    show (d / (2 * m) - 1 / n) ^ 2 / (2 * ((d / (2 * m)) ^ 2 + (1 / n) ^ 2)) =
      (n * d - 2 * m) ^ 2 / (2 * (n ^ 2 * d ^ 2 + 4 * m ^ 2)) by field_simp; ring,
    show d / (2 * m) * (1 / n) = d / (2 * m * n) by field_simp] at hmul
  exact hmul

/-- Summed degree-spread inequality on a nontrivial connected graph `G`. -/
theorem Connected.two_div_sqrt_mul_sum_sqrt_degree_add_le_two [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    let n : ℝ := Fintype.card V; let m : ℝ := #G.edgeFinset
    let δ : ℝ := G.minDegree; let Δ : ℝ := G.maxDegree
    (2 / Real.sqrt (2 * m * n)) * (∑ u : V, Real.sqrt (G.degree u : ℝ)) +
      Real.sqrt (δ / (2 * m * n)) * (n ^ 2 / (2 * (n ^ 2 * Δ ^ 2 + 4 * m ^ 2))) *
        (∑ u : V, ((G.degree u : ℝ) - 2 * m / n) ^ 2) ≤ 2 := by
  dsimp only; set n : ℝ := (Fintype.card V : ℝ); set m : ℝ := (#G.edgeFinset : ℝ)
  set δ : ℝ := (G.minDegree : ℝ); set Δ : ℝ := (G.maxDegree : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 0 < m := Nat.cast_pos.mpr (card_edgeFinset_pos_of_connected_of_nontrivial hG)
  have hdeg : ∑ u : V, (G.degree u : ℝ) = 2 * m := by
    dsimp only [m]; exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hsum_rhs : ∑ _u : V, ((G.degree _u : ℝ) / (2 * m) + 1 / n) = 2 := by
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      hdeg]; change 2 * m / (2 * m) + n * (1 / n) = 2; field_simp; norm_num
  have hsum := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ show
      (2 / Real.sqrt (2 * m * n)) * Real.sqrt (G.degree u : ℝ) + Real.sqrt (δ / (2 * m * n)) *
        (n ^ 2 / (2 * (n ^ 2 * Δ ^ 2 + 4 * m ^ 2))) * ((G.degree u : ℝ) - 2 * m / n) ^ 2 ≤
      (G.degree u : ℝ) / (2 * m) + 1 / n by
    set d : ℝ := (G.degree u : ℝ)
    have hsqrt := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (G.minDegree_le_degree u)) (by positivity : 0 ≤ 2 * m * n))
    have hfrac : n ^ 2 / (2 * (n ^ 2 * Δ ^ 2 + 4 * m ^ 2)) * (d - 2 * m / n) ^ 2 ≤
        (n * d - 2 * m) ^ 2 / (2 * (n ^ 2 * d ^ 2 + 4 * m ^ 2)) := by
      have hle : d ≤ Δ := Nat.cast_le.mpr (G.degree_le_maxDegree u)
      rw [div_mul_eq_mul_div, show n ^ 2 * (d - 2 * m / n) ^ 2 = (n * d - 2 * m) ^ 2 by field_simp]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by gcongr)
    have h2s : (2 / Real.sqrt (2 * m * n)) * Real.sqrt d = 2 * Real.sqrt (d / (2 * m * n)) := by
      rw [Real.sqrt_div (Nat.cast_nonneg _)]; ring
    have := mul_le_mul hsqrt hfrac (by positivity) (Real.sqrt_nonneg _)
    have hstep := Connected.two_add_sq_mul_sqrt_degree_le hG u; dsimp only at hstep; linarith
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_rhs] at hsum; exact hsum

/-- Summed degree-square-root and $\sigma_t$-irregularity bound on a nontrivial connected `G`. -/
theorem Connected.sum_sqrt_degree_add_sigmaTotalIrregularity_le [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    let n : ℝ := Fintype.card V; let m : ℝ := #G.edgeFinset
    let δ : ℝ := G.minDegree; let Δ : ℝ := G.maxDegree
    (∑ u : V, Real.sqrt (G.degree u : ℝ)) +
      n * Real.sqrt δ * G.sigmaTotalIrregularity / (4 * (n ^ 2 * Δ ^ 2 + 4 * m ^ 2)) ≤
      Real.sqrt (2 * m * n) := by
  dsimp only; set n : ℝ := (Fintype.card V : ℝ); set m : ℝ := (#G.edgeFinset : ℝ)
  set δ : ℝ := (G.minDegree : ℝ); set Δ : ℝ := (G.maxDegree : ℝ)
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hm : 0 < m := Nat.cast_pos.mpr (card_edgeFinset_pos_of_connected_of_nontrivial hG)
  have hsqrt_pos : 0 < Real.sqrt (2 * m * n) := Real.sqrt_pos.mpr (by positivity)
  have hin := Connected.two_div_sqrt_mul_sum_sqrt_degree_add_le_two hG; dsimp only at hin
  have hvar : ∑ u : V, ((G.degree u : ℝ) - 2 * m / n) ^ 2 = G.sigmaTotalIrregularity / n := by
    have h2 := G.sigmaTotalIrregularity_eq_card_sq_mul_degreeVariance
    rw [degreeVariance_eq_sum_sub_div G] at h2
    change G.sigmaTotalIrregularity = n ^ 2 *
      ((∑ u : V, ((G.degree u : ℝ) - 2 * m / n) ^ 2) / n) at h2
    field_simp at h2 ⊢; linarith
  have hmul := mul_le_mul_of_nonneg_left hin (show 0 ≤ Real.sqrt (2 * m * n) / 2 by positivity)
  rw [hvar, Real.sqrt_div (Nat.cast_nonneg G.minDegree), show Real.sqrt (2 * m * n) / 2 *
      ((2 / Real.sqrt (2 * m * n)) * (∑ u : V, Real.sqrt (G.degree u : ℝ)) +
        Real.sqrt δ / Real.sqrt (2 * m * n) * (n ^ 2 / (2 * (n ^ 2 * Δ ^ 2 + 4 * m ^ 2))) *
          (G.sigmaTotalIrregularity / n)) = (∑ u : V, Real.sqrt (G.degree u : ℝ)) +
        n * Real.sqrt δ * G.sigmaTotalIrregularity / (4 * (n ^ 2 * Δ ^ 2 + 4 * m ^ 2)) by
    field_simp; ring] at hmul
  linarith

/-- Upper bound on $\sigma_t(G)$ in terms of $|V|$, $|E(G)|$, $\delta(G)$, and $\Delta(G)$. -/
theorem Connected.sigmaTotalIrregularity_le_of_minDegree_maxDegree [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    let n : ℝ := Fintype.card V; let m : ℝ := #G.edgeFinset
    let δ : ℝ := G.minDegree; let Δ : ℝ := G.maxDegree
    G.sigmaTotalIrregularity ≤
      4 * (Real.sqrt (2 * m * n) - n * Real.sqrt δ) * (n ^ 2 * Δ ^ 2 + 4 * m ^ 2) /
        (n * Real.sqrt δ) := by
  dsimp only; set n : ℝ := (Fintype.card V : ℝ); set m : ℝ := (#G.edgeFinset : ℝ)
  set δ : ℝ := (G.minDegree : ℝ); set Δ : ℝ := (G.maxDegree : ℝ)
  have hden_pos : 0 < n * Real.sqrt δ := Connected.card_mul_sqrt_minDegree_pos hG
  have hm : 0 < m := Nat.cast_pos.mpr (card_edgeFinset_pos_of_connected_of_nontrivial hG)
  have hQ_pos : 0 < 4 * (n ^ 2 * Δ ^ 2 + 4 * m ^ 2) := by positivity
  have hsum_ge : n * Real.sqrt δ ≤ ∑ u : V, Real.sqrt (G.degree u : ℝ) :=
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] : n * Real.sqrt δ = ∑ _u : V,
      Real.sqrt δ).trans_le (Finset.sum_le_sum fun u _ ↦
        Real.sqrt_le_sqrt (Nat.cast_le.mpr (G.minDegree_le_degree u)))
  have hin := Connected.sum_sqrt_degree_add_sigmaTotalIrregularity_le hG; dsimp only at hin
  have hfrac : n * Real.sqrt δ * G.sigmaTotalIrregularity / (4 * (n ^ 2 * Δ ^ 2 + 4 * m ^ 2)) ≤
      Real.sqrt (2 * m * n) - n * Real.sqrt δ := by linarith
  rw [div_le_iff₀ hQ_pos] at hfrac; rw [le_div_iff₀ hden_pos]; linarith

/-- Vertexwise Arizmendi-Juárez-Romero upper bound $\mathcal{E}_G(v) \le \sqrt{d(v)}$. -/
theorem vertexEnergy_le_sqrt_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.vertexEnergy v ≤ Real.sqrt (G.degree v : ℝ) := by
  classical
  set S := ((G.adjMatrix ℝ).charpoly).roots.toFinset
  have hsum1 : ∑ θ ∈ S, G.spectralProj θ v v = 1 := by
    have h := congrArg (fun M : Matrix V V ℝ ↦ M v v) G.sum_spectralProj_eq_one
    rw [Matrix.sum_apply] at h; simpa using h
  have hsum2 : ∑ θ ∈ S, θ ^ 2 * G.spectralProj θ v v = (G.degree v : ℝ) := by
    have hpow := congrArg (fun M : Matrix V V ℝ ↦ M v v)
      (G.sum_pow_smul_spectralProj_eq_adjMatrix_pow 2)
    rw [Matrix.sum_apply] at hpow; simp only [Matrix.smul_apply, smul_eq_mul] at hpow; rw [hpow]
    simpa only [sq] using G.adjMatrix_mul_self_apply_self (α := ℝ) v
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun θ ↦ |θ| * Real.sqrt (G.spectralProj θ v v))
    (fun θ ↦ Real.sqrt (G.spectralProj θ v v))
  rw [show ∑ θ ∈ S, (|θ| * Real.sqrt (G.spectralProj θ v v)) * Real.sqrt (G.spectralProj θ v v) =
        G.vertexEnergy v by
      rw [G.vertexEnergy_eq_sum_spectralProj]; exact Finset.sum_congr rfl fun θ _ ↦ by
        simp [mul_assoc, Real.mul_self_sqrt (G.spectralProj_diag_nonneg θ v)],
    show ∑ θ ∈ S, (|θ| * Real.sqrt (G.spectralProj θ v v)) ^ 2 = (G.degree v : ℝ) by
      rw [← hsum2]; exact Finset.sum_congr rfl fun θ _ ↦ by
        simp [mul_pow, sq_abs, Real.sq_sqrt (G.spectralProj_diag_nonneg θ v)],
    show ∑ θ ∈ S, (Real.sqrt (G.spectralProj θ v v)) ^ 2 = 1 by
      rw [← hsum1]; exact Finset.sum_congr rfl fun θ _ ↦ by
        simp [Real.sq_sqrt (G.spectralProj_diag_nonneg θ v)], mul_one] at hcs
  exact Real.le_sqrt_of_sq_le hcs

/-- **Arizmendi-Juárez-Romero energy bound**: $\mathcal{E}(G) \le \sum_{v \in V} \sqrt{d(v)}$. -/
theorem energy_le_sum_sqrt_degree [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.energy ≤ ∑ v : V, Real.sqrt (G.degree v : ℝ) :=
  G.sum_vertexEnergy_eq_energy ▸ Finset.sum_le_sum fun v _ ↦ vertexEnergy_le_sqrt_degree G v

/-- Sharpened McClelland upper bound on $\mathcal{E}(G)$ in terms of $\sigma_t(G)$. -/
theorem Connected.energy_le_sqrt_sub_sigmaTotalIrregularity [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    let n : ℝ := Fintype.card V; let m : ℝ := #G.edgeFinset
    let δ : ℝ := G.minDegree; let Δ : ℝ := G.maxDegree
    G.energy ≤ Real.sqrt (2 * m * n) -
      n * Real.sqrt δ * G.sigmaTotalIrregularity / (4 * (n ^ 2 * Δ ^ 2 + 4 * m ^ 2)) := by
  have := energy_le_sum_sqrt_degree G
  have hin := Connected.sum_sqrt_degree_add_sigmaTotalIrregularity_le hG
  dsimp only at hin ⊢; linarith

/-- Nonnegativity of the $\sigma_t$ energy correction term and McClelland's bound. -/
theorem energySigmaCorrection_nonneg [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    let n : ℝ := Fintype.card V; let m : ℝ := #G.edgeFinset
    let δ : ℝ := G.minDegree; let Δ : ℝ := G.maxDegree
    0 ≤ n * Real.sqrt δ * G.sigmaTotalIrregularity / (4 * (n ^ 2 * Δ ^ 2 + 4 * m ^ 2)) ∧
      G.energy ≤ Real.sqrt (2 * m * n) :=
  ⟨div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    G.sigmaTotalIrregularity_nonneg) (by positivity),
    G.energy_le_sqrt_two_mul_card_edgeFinset_mul_card⟩

/-- Strict positivity of the $\sigma_t$ correction term iff `¬ G.IsRegular`. -/
theorem Connected.energySigmaCorrection_pos_iff_not_isRegular [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    let n : ℝ := Fintype.card V; let m : ℝ := #G.edgeFinset
    let δ : ℝ := G.minDegree; let Δ : ℝ := G.maxDegree
    (0 < n * Real.sqrt δ * G.sigmaTotalIrregularity / (4 * (n ^ 2 * Δ ^ 2 + 4 * m ^ 2)) ↔
      ¬ G.IsRegular) ∧
      (∀ [DecidableEq V], ¬ G.IsRegular → G.energy < Real.sqrt (2 * m * n)) := by
  dsimp only; set n : ℝ := (Fintype.card V : ℝ); set m : ℝ := (#G.edgeFinset : ℝ)
  set δ : ℝ := (G.minDegree : ℝ); set Δ : ℝ := (G.maxDegree : ℝ)
  have hm : 0 < m := Nat.cast_pos.mpr (card_edgeFinset_pos_of_connected_of_nontrivial hG)
  have hpos_iff : 0 < n * Real.sqrt δ * G.sigmaTotalIrregularity /
      (4 * (n ^ 2 * Δ ^ 2 + 4 * m ^ 2)) ↔ ¬ G.IsRegular := by
    rw [div_pos_iff_of_pos_right (by positivity),
      mul_pos_iff_of_pos_left (Connected.card_mul_sqrt_minDegree_pos hG), lt_iff_le_and_ne,
      and_iff_right G.sigmaTotalIrregularity_nonneg, ne_comm, not_iff_not,
      G.sigmaTotalIrregularity_eq_zero_iff_isRegular]
  refine ⟨hpos_iff, fun hreg ↦ ?_⟩
  have hcorr := hpos_iff.mpr hreg
  have hbound := Connected.energy_le_sqrt_sub_sigmaTotalIrregularity hG
  dsimp only at hbound; linarith

/-- Strict antitonicity of the sharpened energy upper bound in `σ`. -/
theorem strictAnti_energySigmaBound {n m δ Δ : ℝ} (hn : 0 < n) (hm : 0 < m) (hδ : 0 < δ) :
    StrictAnti (fun σ : ℝ ↦
      Real.sqrt (2 * m * n) - n * Real.sqrt δ * σ / (4 * (n ^ 2 * Δ ^ 2 + 4 * m ^ 2))) := by
  intro σ₁ σ₂ hlt
  have hmul := mul_lt_mul_of_pos_left hlt (div_pos (mul_pos hn (Real.sqrt_pos.mpr hδ))
    (by positivity) : 0 < n * Real.sqrt δ / (4 * (n ^ 2 * Δ ^ 2 + 4 * m ^ 2)))
  linarith [show n * Real.sqrt δ * σ₁ / (4 * (n ^ 2 * Δ ^ 2 + 4 * m ^ 2)) =
      n * Real.sqrt δ / (4 * (n ^ 2 * Δ ^ 2 + 4 * m ^ 2)) * σ₁ by ring,
    show n * Real.sqrt δ * σ₂ / (4 * (n ^ 2 * Δ ^ 2 + 4 * m ^ 2)) =
      n * Real.sqrt δ / (4 * (n ^ 2 * Δ ^ 2 + 4 * m ^ 2)) * σ₂ by ring]

end GraphEnergyApplication

end Papers.arxiv_2411_04881
