/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, Lihua Feng, Yuejian Peng, "A
   spectral Lovász-Simonovits theorem", arXiv:2408.01709, https://arxiv.org/abs/2408.01709.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_01709.Defs

import PaperLib.Combinatorics.SimpleGraph.Energy
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Spectral Triangle Bounds, Stability, Edge Rotation, and Bipartition Counting

Formalizes the real adjacency trace identities (`trace_adjMatrix_eq_zero`, `trace_adjMatrix_sq_eq`,
`trace_adjMatrix_cube_eq`), Lemma 3.4 (the Bollobás–Nikiforov–Cioabă–Feng–Tait–Zhang–Ning–Zhai
spectral triangle bound together with its sharp equality characterization and counterexample for
isolated vertices), Theorem 3.5 (triangle supersaturation for graphs far from bipartite),
Theorem 3.6 (effective spectral stability for graphs with few triangles), Lemma 5.1 (strict
spectral radius increase under edge rotation), Lemma 5.2 (degree-square sum bound), and shared
bipartition triangle-counting lemmas for `arxiv-2408.01709`, proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_01709

open SimpleGraph Finset
open scoped Matrix

private lemma isNClique_three {V : Type*} [DecidableEq V] {G : SimpleGraph V} {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : G.Adj b c) : G.IsNClique 3 {a, b, c} := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hab
    · exact hac
    · exact hab.symm
    · exact absurd rfl hxy
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact absurd rfl hxy
  · rw [Finset.card_insert_of_notMem (by simp [G.ne_of_adj hab, G.ne_of_adj hac]),
      Finset.card_insert_of_notMem (by simp [G.ne_of_adj hbc]), Finset.card_singleton]

/-! ### 1. Trace Identities and Spectral Triangle Bound (Lemma 3.4) -/

section SpectralTriangleBound

variable {V : Type*}

/-- Predicate stating that `G` is a complete bipartite graph on a bipartition `(S, T)` of `V`
(every vertex belongs to `S ∪ T`). -/
def IsCompleteBipartiteGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ S T : Finset V, IsBipartition S T ∧
    ∀ u v : V, G.Adj u v ↔ (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)

/-- Definitional unfolding of `IsCompleteBipartiteGraph`. -/
theorem isCompleteBipartiteGraph_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsCompleteBipartiteGraph G ↔
      ∃ S T : Finset V, IsBipartition S T ∧
        ∀ u v : V, G.Adj u v ↔ (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S) := by
  rfl

/-- Predicate stating that `G` is a complete bipartite graph on disjoint sets `S, T ⊆ V` plus
isolated vertices outside `S ∪ T`. -/
def IsCompleteBipartitePlusIsolated (G : SimpleGraph V) : Prop :=
  ∃ S T : Finset V, Disjoint S T ∧
    ∀ u v : V, G.Adj u v ↔ (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)

/-- Definitional unfolding of `IsCompleteBipartitePlusIsolated`. -/
theorem isCompleteBipartitePlusIsolated_def (G : SimpleGraph V) :
    IsCompleteBipartitePlusIsolated G ↔
      ∃ S T : Finset V, Disjoint S T ∧
        ∀ u v : V, G.Adj u v ↔ (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S) := by
  rfl

/-- The trace of the real adjacency matrix of a finite simple graph is `0`. -/
theorem trace_adjMatrix_eq_zero [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix.trace (G.adjMatrix ℝ) = 0 :=
  SimpleGraph.trace_adjMatrix ℝ G

private lemma card_edgeFinset_induce_neighborFinset [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (G.induce (G.neighborFinset u : Set V)).edgeFinset.card = G.vertexCliqueCount 3 u := by
  classical
  rw [G.vertexCliqueCount_three_eq_card_edgeFinset_induce u]
  let e : {x // x ∈ (G.neighborFinset u : Set V)} ≃ {x // x ∈ G.neighborSet u} :=
    ⟨fun x ↦ ⟨x.1, (G.mem_neighborFinset u x.1).mp x.2⟩,
      fun x ↦ ⟨x.1, (G.mem_neighborFinset u x.1).mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine Finset.card_bij (fun x _ ↦ Sym2.map e x) ?_
    (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h) ?_
  · intro x hx; induction x using Sym2.ind with | _ a b =>
      change s(e a, e b) ∈ (G.induce (G.neighborSet u)).edgeFinset
      exact (G.induce (G.neighborSet u)).mem_edgeFinset.mpr
        ((G.induce (G.neighborFinset u : Set V)).mem_edgeFinset.mp hx)
  · intro y hy; induction y using Sym2.ind with | _ a b =>
      refine ⟨s(e.symm a, e.symm b), ?_, by change s(e (e.symm a), e (e.symm b)) = s(a, b); simp⟩
      exact (G.induce (G.neighborFinset u : Set V)).mem_edgeFinset.mpr
        ((G.induce (G.neighborSet u)).mem_edgeFinset.mp hy)

variable [Fintype V] [DecidableEq V]

/-- The trace of `(G.adjMatrix ℝ) ^ 2` equals `2 * e(G)`. -/
theorem trace_adjMatrix_sq_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix.trace ((G.adjMatrix ℝ) ^ 2) = 2 * (G.edgeFinset.card : ℝ) :=
  SimpleGraph.trace_adjMatrix_sq_eq_two_mul_card_edgeFinset G ℝ

/-- The trace of `(G.adjMatrix ℝ) ^ 3` equals `6 * t(G)`. -/
theorem trace_adjMatrix_cube_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix.trace ((G.adjMatrix ℝ) ^ 3) = 6 * (G.triangleCount : ℝ) := by
  classical
  have hdiag : ∀ u : V, ((G.adjMatrix ℝ) ^ 3) u u = 2 * (G.vertexCliqueCount 3 u : ℝ) := by
    intro u
    rw [pow_succ, pow_two, Matrix.mul_apply]
    have h1 : ∀ w : V, ((G.adjMatrix ℝ * G.adjMatrix ℝ) u w) * G.adjMatrix ℝ w u =
        ∑ v : V, G.adjMatrix ℝ u v * G.adjMatrix ℝ v w * G.adjMatrix ℝ w u := fun w ↦ by
      rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_congr rfl fun w _ ↦ h1 w, Finset.sum_comm]
    have h2 : ∀ v : V, (∑ w : V, G.adjMatrix ℝ u v * G.adjMatrix ℝ v w * G.adjMatrix ℝ w u) =
        if G.Adj u v then (G.degreeIn (G.neighborFinset u) v : ℝ) else 0 := fun v ↦ by
      by_cases huv : G.Adj u v
      · simp only [huv, ↓reduceIte, SimpleGraph.adjMatrix_apply, one_mul]
        have hterm : ∀ w : V,
            (if G.Adj v w then (1 : ℝ) else 0) * (if G.Adj w u then (1 : ℝ) else 0) =
              if w ∈ G.neighborFinsetIn (G.neighborFinset u) v then (1 : ℝ) else 0 := fun w ↦ by
          simp only [SimpleGraph.mem_neighborFinsetIn, SimpleGraph.mem_neighborFinset,
            G.adj_comm (u := w) (v := u)]
          by_cases hvw : G.Adj v w <;> by_cases huw : G.Adj u w <;> simp [hvw, huw]
        rw [Finset.sum_congr rfl fun w _ ↦ hterm w, Finset.sum_boole, SimpleGraph.degreeIn_def]
        congr 2; ext w; simp
      · simp [huv, SimpleGraph.adjMatrix_apply]
    rw [Finset.sum_congr rfl fun v _ ↦ h2 v, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun v ↦ G.Adj u v) = G.neighborFinset u := by
      ext v; simp [SimpleGraph.mem_neighborFinset]
    rw [hfilt]
    have hnat : ∑ v ∈ G.neighborFinset u, G.degreeIn (G.neighborFinset u) v =
        2 * G.vertexCliqueCount 3 u := by
      rw [G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce,
        card_edgeFinset_induce_neighborFinset G u]
    exact_mod_cast hnat
  change ∑ u : V, ((G.adjMatrix ℝ) ^ 3) u u = 6 * (G.triangleCount : ℝ)
  simp only [hdiag, ← Finset.mul_sum]
  have hsum : (∑ u : V, (G.vertexCliqueCount 3 u : ℝ)) = 3 * (G.triangleCount : ℝ) := by
    exact_mod_cast G.sum_vertexCliqueCount_three_eq
  rw [hsum]; ring

/-- The sum of all adjacency eigenvalues of `G` is `0`. -/
theorem sum_adjEigenvalues_eq_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i = 0 :=
  SimpleGraph.sum_adjEigenvalues_eq_zero G

/-- The sum of squares of adjacency eigenvalues of `G` equals `2 * e(G)`. -/
theorem sum_adjEigenvalues_sq_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 = 2 * (G.edgeFinset.card : ℝ) :=
  SimpleGraph.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset G

/-- The sum of cubes of adjacency eigenvalues of `G` equals `6 * t(G)`. -/
theorem sum_adjEigenvalues_cube_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 3 = 6 * (G.triangleCount : ℝ) := by
  have hsum : ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 3 =
      ∑ v : V, G.isHermitian_adjMatrix_real.eigenvalues v ^ 3 := by
    refine Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) _ _
      fun i ↦ ?_
    rw [SimpleGraph.adjEigenvalues_def,
      G.isHermitian_adjMatrix_real.eigenvalues_apply_equivOfCardEq]
  have htr : ((G.adjMatrix ℝ) ^ 3).trace =
      ∑ v : V, G.isHermitian_adjMatrix_real.eigenvalues v ^ 3 := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      G.isHermitian_adjMatrix_real.trace_pow_eq_sum_eigenvalues_pow 3
  rw [hsum, ← htr, trace_adjMatrix_cube_eq G]

private lemma abs_adjEigenvalues_le_adjSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) :
    |G.adjEigenvalues i| ≤ G.adjSpectralRadius := by
  have : Nonempty V := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero (Fin.pos i).ne')
  have heq : G.spectralRadius = G.adjSpectralRadius := by
    rw [SimpleGraph.spectralRadius_eq_adjEigenvalues_zero,
      SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero]
  rw [← heq]
  exact SimpleGraph.abs_adjEigenvalues_le_spectralRadius G i

/-- Spectral triangle lower bound (Lemma 3.4): for every finite simple graph `G`,
`t(G) ≥ λ(G) * (λ(G)^2 - e(G)) / 3`. -/
theorem triangleCount_ge_spectral_bound (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius * (G.adjSpectralRadius ^ 2 - (G.edgeFinset.card : ℝ)) / 3 ≤
      (G.triangleCount : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [SimpleGraph.adjSpectralRadius_isEmpty]; simp
  · let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
    set lam : ℝ := G.adjSpectralRadius
    have hlam0 : G.adjEigenvalues i₀ = lam :=
      (SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero G).symm
    have hcube := sum_adjEigenvalues_cube_eq G
    have hsq := sum_adjEigenvalues_sq_eq G
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hlam0] at hcube hsq
    have hterm : ∀ i ∈ Finset.univ.erase i₀,
        -(lam * G.adjEigenvalues i ^ 2) ≤ G.adjEigenvalues i ^ 3 := fun i _ ↦ by
      have hge : 0 ≤ G.adjEigenvalues i + lam := by
        linarith [(abs_le.mp (abs_adjEigenvalues_le_adjSpectralRadius G i)).1]
      nlinarith [sq_nonneg (G.adjEigenvalues i)]
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum
    have hmul : lam * (lam ^ 2 + ∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i ^ 2) =
        lam * (2 * (G.edgeFinset.card : ℝ)) := congrArg (lam * ·) hsq
    linarith

omit [Fintype V] [DecidableEq V] in
private lemma cliqueFree_three_of_completeBipartitePlusIsolated {G : SimpleGraph V}
    {S T : Finset V} (hdisj : Disjoint S T)
    (hadj : ∀ u v : V, G.Adj u v ↔ (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)) :
    G.CliqueFree 3 := by
  classical
  intro t ⟨hcl, hcard⟩
  rw [Finset.card_eq_three] at hcard
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := hcard
  have h1 := (hadj a b).mp (hcl (by simp) (by simp) hab)
  have h2 := (hadj a c).mp (hcl (by simp) (by simp) hac)
  have h3 := (hadj b c).mp (hcl (by simp) (by simp) hbc)
  rcases h1 with ⟨haS, hbT⟩ | ⟨haT, hbS⟩
  · rcases h2 with ⟨_, hcT⟩ | ⟨haT, _⟩
    · rcases h3 with ⟨hbS, _⟩ | ⟨_, hcS⟩
      · exact Finset.disjoint_right.mp hdisj hbT hbS
      · exact Finset.disjoint_right.mp hdisj hcT hcS
    · exact Finset.disjoint_left.mp hdisj haS haT
  · rcases h2 with ⟨haS, _⟩ | ⟨_, hcS⟩
    · exact Finset.disjoint_right.mp hdisj haT haS
    · rcases h3 with ⟨_, hcT⟩ | ⟨hbT, _⟩
      · exact Finset.disjoint_left.mp hdisj hcS hcT
      · exact Finset.disjoint_left.mp hdisj hbS hbT

omit [DecidableEq V] in
private lemma card_edgeFinset_of_completeBipartitePlusIsolated {G : SimpleGraph V}
    [DecidableRel G.Adj] {S T : Finset V} (hdisj : Disjoint S T)
    (hadj : ∀ u v : V, G.Adj u v ↔ (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)) :
    G.edgeFinset.card = S.card * T.card := by
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ ↦ s(p.1, p.2)) ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hadj]
    exact Or.inl (Finset.mem_product.mp hp)
  · rintro ⟨u₁, v₁⟩ hp₁ ⟨u₂, v₂⟩ hp₂ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (Finset.mem_product.mp hp₂).2
        (Finset.disjoint_left.mp hdisj (Finset.mem_product.mp hp₁).1)
  · intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, hadj] at he
      rcases he with ⟨huS, hvT⟩ | ⟨huT, hvS⟩
      · exact ⟨(u, v), Finset.mem_product.mpr ⟨huS, hvT⟩, rfl⟩
      · exact ⟨(v, u), Finset.mem_product.mpr ⟨hvS, huT⟩, Sym2.eq_swap⟩

private lemma neighborFinset_of_completeBipartitePlusIsolated {G : SimpleGraph V}
    [DecidableRel G.Adj] {S T : Finset V} (hdisj : Disjoint S T)
    (hadj : ∀ u v : V, G.Adj u v ↔ (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)) (z : V) :
    G.neighborFinset z = if z ∈ S then T else if z ∈ T then S else ∅ := by
  ext w
  by_cases hzS : z ∈ S
  · simp [hzS, Finset.disjoint_left.mp hdisj hzS, SimpleGraph.mem_neighborFinset, hadj]
  · by_cases hzT : z ∈ T
    · simp [hzS, hzT, SimpleGraph.mem_neighborFinset, hadj]
    · simp [hzS, hzT, SimpleGraph.mem_neighborFinset, hadj]

omit [DecidableEq V] in
private lemma adjSpectralRadius_of_completeBipartitePlusIsolated {G : SimpleGraph V}
    [DecidableRel G.Adj] {S T : Finset V} (hdisj : Disjoint S T)
    (hadj : ∀ u v : V, G.Adj u v ↔ (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)) :
    G.adjSpectralRadius = Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
  classical
  by_cases hST : S.Nonempty ∧ T.Nonempty
  · rcases hST with ⟨⟨u₀, hu₀⟩, ⟨v₀, hv₀⟩⟩
    have : Nonempty V := ⟨u₀⟩
    set a : ℝ := (S.card : ℝ)
    set b : ℝ := (T.card : ℝ)
    have ha : 0 < a := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u₀, hu₀⟩)
    have hb : 0 < b := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v₀, hv₀⟩)
    have hle : Real.sqrt (a * b) ≤ G.adjSpectralRadius := by
      let x : V → ℝ := fun z ↦ if z ∈ S then Real.sqrt b else if z ∈ T then Real.sqrt a else 0
      have hx_ne : x ≠ 0 := Function.ne_iff.mpr ⟨u₀, by simp [x, hu₀, (Real.sqrt_pos.mpr hb).ne']⟩
      have heig : G.adjMatrix ℝ *ᵥ x = Real.sqrt (a * b) • x := by
        ext z
        rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
          neighborFinset_of_completeBipartitePlusIsolated hdisj hadj z]
        by_cases hzS : z ∈ S
        · simp only [hzS, ↓reduceIte, x]
          have hval : ∀ w ∈ T, (if w ∈ S then Real.sqrt b else if w ∈ T then Real.sqrt a else 0) =
              Real.sqrt a := fun w hw ↦ by simp [hw, Finset.disjoint_right.mp hdisj hw]
          rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul,
            Real.sqrt_mul ha.le, mul_assoc, Real.mul_self_sqrt hb.le, mul_comm]
        · by_cases hzT : z ∈ T
          · simp only [hzS, hzT, ↓reduceIte, x]
            have hval : ∀ w ∈ S,
                (if w ∈ S then Real.sqrt b else if w ∈ T then Real.sqrt a else 0) =
                  Real.sqrt b := fun w hw ↦ by simp [hw]
            rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul,
              Real.sqrt_mul ha.le, mul_comm (Real.sqrt a) (Real.sqrt b), mul_assoc,
              Real.mul_self_sqrt ha.le, mul_comm]
          · simp [hzS, hzT, x]
      refine G.le_adjSpectralRadius_of_dotProduct_mulVec hx_ne ?_
      rw [heig, dotProduct_smul, smul_eq_mul]
    have hge : G.adjSpectralRadius ≤ Real.sqrt (a * b) := by
      obtain ⟨y, _, hy1, heig⟩ := G.exists_unit_nonneg_eigenvector_adjSpectralRadius
      have hquad : G.adjSpectralRadius = 2 * (∑ u ∈ S, y u) * (∑ v ∈ T, y v) := by
        have h1 : y ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) = G.adjSpectralRadius := by
          rw [heig, dotProduct_smul, smul_eq_mul, hy1, mul_one]
        rw [← h1, dotProduct_adjMatrix_mulVec_eq]
        have hsplit : ∑ z : V, y z * ∑ w ∈ G.neighborFinset z, y w =
            ∑ z ∈ S ∪ T, y z * ∑ w ∈ G.neighborFinset z, y w := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
          rw [Finset.mem_union] at hz; push Not at hz
          rw [neighborFinset_of_completeBipartitePlusIsolated hdisj hadj z]
          simp [hz.1, hz.2]
        rw [hsplit, Finset.sum_union hdisj]
        have hS : ∑ z ∈ S, y z * ∑ w ∈ G.neighborFinset z, y w =
            (∑ u ∈ S, y u) * (∑ v ∈ T, y v) := by
          have hc : ∀ z ∈ S, y z * ∑ w ∈ G.neighborFinset z, y w = y z * ∑ v ∈ T, y v :=
            fun z hz ↦ by
              rw [neighborFinset_of_completeBipartitePlusIsolated hdisj hadj z]; simp [hz]
          rw [Finset.sum_congr rfl hc, ← Finset.sum_mul]
        have hT : ∑ z ∈ T, y z * ∑ w ∈ G.neighborFinset z, y w =
            (∑ v ∈ T, y v) * (∑ u ∈ S, y u) := by
          have hc : ∀ z ∈ T, y z * ∑ w ∈ G.neighborFinset z, y w = y z * ∑ u ∈ S, y u :=
            fun z hz ↦ by
              rw [neighborFinset_of_completeBipartitePlusIsolated hdisj hadj z]
              simp [hz, Finset.disjoint_right.mp hdisj hz]
          rw [Finset.sum_congr rfl hc, ← Finset.sum_mul]
        rw [hS, hT]; ring
      set A : ℝ := ∑ u ∈ S, y u ^ 2
      set B : ℝ := ∑ v ∈ T, y v ^ 2
      have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hAB_le : A + B ≤ 1 := by
        calc
          A + B = ∑ z ∈ S ∪ T, y z ^ 2 := (Finset.sum_union hdisj).symm
          _ ≤ ∑ z : V, y z ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
          _ = y ⬝ᵥ y := by simp [dotProduct, sq]
          _ = 1 := hy1
      have hprod : ((∑ u ∈ S, y u) * (∑ v ∈ T, y v)) ^ 2 ≤ (a * b) * (A * B) := by
        calc
          ((∑ u ∈ S, y u) * (∑ v ∈ T, y v)) ^ 2
              = (∑ u ∈ S, y u) ^ 2 * (∑ v ∈ T, y v) ^ 2 := by ring
          _ ≤ (a * A) * (b * B) := mul_le_mul (sq_sum_le_card_mul_sum_sq S y)
                (sq_sum_le_card_mul_sum_sq T y) (sq_nonneg _) (mul_nonneg ha.le hA)
          _ = (a * b) * (A * B) := by ring
      have hsq : G.adjSpectralRadius ^ 2 ≤ (Real.sqrt (a * b)) ^ 2 := by
        rw [Real.sq_sqrt (mul_nonneg ha.le hb.le), hquad]
        have h4AB : 4 * (A * B) ≤ 1 := by nlinarith [sq_nonneg (A - B)]
        nlinarith [mul_nonneg ha.le hb.le]
      exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
    exact le_antisymm hge hle
  · have hbot : G = ⊥ := by
      ext u v; simp only [bot_adj, iff_false, hadj]
      rintro (⟨huS, hvT⟩ | ⟨huT, hvS⟩)
      · exact hST ⟨⟨u, huS⟩, ⟨v, hvT⟩⟩
      · exact hST ⟨⟨v, hvS⟩, ⟨u, huT⟩⟩
    have hsr : G.adjSpectralRadius = (⊥ : SimpleGraph V).adjSpectralRadius :=
      SimpleGraph.Iso.adjSpectralRadius_eq ⟨Equiv.refl V, by intro u v; rw [hbot]; rfl⟩
    rw [hsr, SimpleGraph.adjSpectralRadius_bot]
    have hzero : S.card = 0 ∨ T.card = 0 := by
      by_contra h; push Not at h
      exact hST ⟨Finset.card_pos.mp (Nat.pos_of_ne_zero h.1),
        Finset.card_pos.mp (Nat.pos_of_ne_zero h.2)⟩
    rcases hzero with h | h <;> simp [h]

/-- Sharp equality characterization for Lemma 3.4: equality holds in `t(G) ≥ λ(λ^2 - m)/3` if and
only if `G` is a complete bipartite graph plus (possibly zero) isolated vertices. -/
theorem triangleCount_eq_spectral_bound_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.triangleCount : ℝ) =
        G.adjSpectralRadius * (G.adjSpectralRadius ^ 2 - (G.edgeFinset.card : ℝ)) / 3 ↔
      IsCompleteBipartitePlusIsolated G := by
  constructor
  · intro heq
    by_cases hlam0 : G.adjSpectralRadius = 0
    · refine ⟨∅, ∅, Finset.disjoint_empty_left _, fun u v ↦ ?_⟩
      simp only [Finset.notMem_empty, and_self, or_self, iff_false]
      intro huv
      have hm : G.edgeFinset.card = 0 := by
        rcases isEmpty_or_nonempty V with hV | hV
        · exact IsEmpty.elim hV u
        · have hsr : G.spectralRadius = 0 := by
            rw [SimpleGraph.spectralRadius_eq_adjEigenvalues_zero,
              ← SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero, hlam0]
          exact (SimpleGraph.spectralRadius_eq_zero_iff_card_edgeFinset_eq_zero G).mp hsr
      have hpos : 0 < G.edgeFinset.card := Finset.card_pos.mpr ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩
      omega
    · have hlam_pos : 0 < G.adjSpectralRadius :=
        lt_of_le_of_ne G.adjSpectralRadius_nonneg (Ne.symm hlam0)
      have hneV : Nonempty V := by
        by_contra h; rw [not_nonempty_iff] at h
        exact hlam0 (SimpleGraph.adjSpectralRadius_isEmpty G)
      let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
      set lam : ℝ := G.adjSpectralRadius
      have hlam_i0 : G.adjEigenvalues i₀ = lam :=
        (SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero G).symm
      have hcube := sum_adjEigenvalues_cube_eq G
      have hsq := sum_adjEigenvalues_sq_eq G
      have hsum0 := sum_adjEigenvalues_eq_zero G
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hlam_i0] at hcube hsq hsum0
      have hsum_zero : ∑ i ∈ Finset.univ.erase i₀,
          G.adjEigenvalues i ^ 2 * (G.adjEigenvalues i + lam) = 0 := by
        have hexp : ∑ i ∈ Finset.univ.erase i₀,
            G.adjEigenvalues i ^ 2 * (G.adjEigenvalues i + lam) =
            (∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i ^ 3) +
              lam * (∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i ^ 2) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        have hmul : lam * (lam ^ 2 + ∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i ^ 2) =
            lam * (2 * (G.edgeFinset.card : ℝ)) := congrArg (lam * ·) hsq
        rw [hexp]; linarith
      have hterm_nn : ∀ i ∈ Finset.univ.erase i₀,
          0 ≤ G.adjEigenvalues i ^ 2 * (G.adjEigenvalues i + lam) := fun i _ ↦
        mul_nonneg (sq_nonneg _)
          (by linarith [(abs_le.mp (abs_adjEigenvalues_le_adjSpectralRadius G i)).1])
      have hzero_or_neg : ∀ i ∈ Finset.univ.erase i₀,
          G.adjEigenvalues i = 0 ∨ G.adjEigenvalues i = -lam := fun i hi ↦ by
        rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero i hi) with
          hsq0 | hadd0
        · exact Or.inl (sq_eq_zero_iff.mp hsq0)
        · exact Or.inr (by linarith)
      let Z : Finset (Fin (Fintype.card V)) :=
        (Finset.univ.erase i₀).filter fun i ↦ G.adjEigenvalues i = -lam
      have hsum_erase : ∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i = -(Z.card : ℝ) * lam := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i₀)
          (fun i ↦ G.adjEigenvalues i = -lam)]
        have h1 : ∑ i ∈ Z, G.adjEigenvalues i = -(Z.card : ℝ) * lam := by
          rw [Finset.sum_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2,
            Finset.sum_const, nsmul_eq_mul]; ring
        have h2 : ∑ i ∈ (Finset.univ.erase i₀).filter (fun i ↦ ¬ G.adjEigenvalues i = -lam),
            G.adjEigenvalues i = 0 :=
          Finset.sum_eq_zero fun i hi ↦
            (hzero_or_neg i (Finset.mem_filter.mp hi).1).resolve_right (Finset.mem_filter.mp hi).2
        change (∑ i ∈ Z, G.adjEigenvalues i) + _ = -(Z.card : ℝ) * lam
        rw [h1, h2, add_zero]
      have hZcard : Z.card = 1 := by exact_mod_cast (show (Z.card : ℝ) = 1 by nlinarith)
      obtain ⟨i₁, hZeq⟩ := Finset.card_eq_one.mp hZcard
      have hi1_mem : i₁ ∈ Z := by rw [hZeq]; exact Finset.mem_singleton_self i₁
      have hi1_ne : i₁ ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_filter.mp hi1_mem).1).1
      have hlam_i1 : G.adjEigenvalues i₁ = -lam := (Finset.mem_filter.mp hi1_mem).2
      have hother_zero : ∀ i : Fin (Fintype.card V), i ≠ i₀ → i ≠ i₁ → G.adjEigenvalues i = 0 :=
        fun i hi0 hi1 ↦ by
          have hi_er : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ i⟩
          rcases hzero_or_neg i hi_er with h0 | hneg
          · exact h0
          · have : i ∈ Z := Finset.mem_filter.mpr ⟨hi_er, hneg⟩
            rw [hZeq, Finset.mem_singleton] at this; exact absurd this hi1
      have htf : G.CliqueFree 3 := by
        rw [← SimpleGraph.triangleCount_eq_zero_iff]
        have hcube_zero : ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 3 = 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi1_ne, Finset.mem_univ i₁⟩)]
          have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, G.adjEigenvalues i ^ 3 = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              rw [hother_zero i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                (Finset.mem_erase.mp hi).1]; ring
          rw [hlam_i0, hlam_i1, hrest]; ring
        have hreal : (G.triangleCount : ℝ) = 0 := by linarith [sum_adjEigenvalues_cube_eq G]
        exact_mod_cast hreal
      have hrank : (G.adjMatrix ℝ).rank = 2 := by
        classical
        rw [SimpleGraph.rank_adjMatrix_eq_card_filter_adjEigenvalues_ne_zero G]
        have hfilt : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
            G.adjEigenvalues i ≠ 0) = {i₀, i₁} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          refine ⟨fun hne ↦ by by_contra h; push Not at h; exact hne (hother_zero i h.1 h.2), ?_⟩
          rintro (rfl | rfl)
          · rw [hlam_i0]; exact hlam_pos.ne'
          · rw [hlam_i1]; linarith
        rw [hfilt, Finset.card_pair hi1_ne.symm]
      have hm_pos : 0 < G.edgeFinset.card := by
        have hsr : 0 < G.spectralRadius := by
          rw [SimpleGraph.spectralRadius_eq_adjEigenvalues_zero,
            ← SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero]
          exact hlam_pos
        exact (SimpleGraph.spectralRadius_pos_iff_card_edgeFinset_pos G).mp hsr
      obtain ⟨e, he⟩ := Finset.card_pos.mp hm_pos
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := G.mem_edgeFinset.mp he
        set A : Matrix V V ℝ := G.adjMatrix ℝ
        have hcol_mem : ∀ x : V, (fun y ↦ A x y) ∈ LinearMap.range A.mulVecLin := fun x ↦ by
          refine ⟨Pi.single x 1, ?_⟩
          ext y
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec_single, Pi.smul_apply,
            Matrix.col_apply, MulOpposite.op_one, one_smul, A]
          exact ((G.isSymm_adjMatrix (α := ℝ)).apply y x).symm
        let R := LinearMap.range A.mulVecLin
        let ru : R := ⟨fun y ↦ A u y, hcol_mem u⟩
        let rv : R := ⟨fun y ↦ A v y, hcol_mem v⟩
        have hli : LinearIndependent ℝ ![ru, rv] := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hval : ∀ y : V, c 0 * A u y + c 1 * A v y = 0 := fun y ↦ by
            simpa [Fin.sum_univ_two, ru, rv, smul_eq_mul] using
              congrFun (congrArg Subtype.val hc) y
          have hc0 : c 0 = 0 := by simpa [A, huv] using hval v
          have hc1 : c 1 = 0 := by simpa [A, huv.symm] using hval u
          intro j; fin_cases j <;> assumption
        have hspan_top : Submodule.span ℝ (Set.range ![ru, rv]) = ⊤ :=
          Submodule.eq_top_of_finrank_eq
            (by rw [finrank_span_eq_card hli, Fintype.card_fin]; exact hrank.symm)
        have hrow_eq : ∀ x y : V, A x y = A x v * A u y + A x u * A v y := by
          intro x
          have hx_mem : (⟨fun y ↦ A x y, hcol_mem x⟩ : R) ∈
              Submodule.span ℝ (Set.range ![ru, rv]) := hspan_top ▸ Submodule.mem_top
          rw [Submodule.mem_span_range_iff_exists_fun] at hx_mem
          obtain ⟨c, hc⟩ := hx_mem
          have hxy : ∀ y : V, A x y = c 0 * A u y + c 1 * A v y := fun y ↦ by
            simpa [Fin.sum_univ_two, ru, rv, smul_eq_mul] using
              (congrFun (congrArg Subtype.val hc) y).symm
          have hc0 : c 0 = A x v := by have := hxy v; simp [A, huv] at this; exact this.symm
          have hc1 : c 1 = A x u := by have := hxy u; simp [A, huv.symm] at this; exact this.symm
          intro y; rw [hxy y, hc0, hc1]
        let S : Finset V := G.neighborFinset v
        let T : Finset V := G.neighborFinset u
        have hdisj : Disjoint S T := Finset.disjoint_left.mpr fun w hwS hwT ↦
          htf {u, v, w} (isNClique_three huv ((G.mem_neighborFinset u w).mp hwT)
            ((G.mem_neighborFinset v w).mp hwS))
        refine ⟨S, T, hdisj, fun x y ↦ ?_⟩
        have hformula := hrow_eq x y
        simp only [A, SimpleGraph.adjMatrix_apply] at hformula
        have hxS : x ∈ S ↔ G.Adj x v := by
          rw [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
        have hxT : x ∈ T ↔ G.Adj x u := by
          rw [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
        rw [hxS, hxT, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]
        by_cases h1 : G.Adj x v <;> by_cases h2 : G.Adj u y <;>
          by_cases h3 : G.Adj x u <;> by_cases h4 : G.Adj v y <;>
          by_cases h5 : G.Adj x y <;>
          simp only [h1, h2, h3, h4, h5, ↓reduceIte, mul_one, mul_zero,
            add_zero, zero_add] at hformula
        all_goals first | (simp [h1, h2, h3, h4, h5]; done) | norm_num at hformula
  · rintro ⟨S, T, hdisj, hadj⟩
    have htri : G.triangleCount = 0 :=
      (SimpleGraph.triangleCount_eq_zero_iff G).mpr
        (cliqueFree_three_of_completeBipartitePlusIsolated hdisj hadj)
    rw [htri, card_edgeFinset_of_completeBipartitePlusIsolated hdisj hadj,
      adjSpectralRadius_of_completeBipartitePlusIsolated hdisj hadj]
    push_cast
    rw [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]; ring

/-- Counterexample showing that equality in Lemma 3.4 does not force `G` to be a complete bipartite
graph without isolated vertices: `K_{1,1} ⊔ K_1` on `Fin 3` attains equality in Lemma 3.4 yet is
not a complete bipartite graph on `Fin 3`. -/
theorem spectral_bound_eq_counterexample :
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj),
      (G.triangleCount : ℝ) =
        G.adjSpectralRadius * (G.adjSpectralRadius ^ 2 - (G.edgeFinset.card : ℝ)) / 3 ∧
      ¬ IsCompleteBipartiteGraph G := by
  let G : SimpleGraph (Fin 3) :=
    { Adj := fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
      symm := ⟨fun _ _ h ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h2, h1⟩
        · exact Or.inl ⟨h2, h1⟩⟩
      loopless := ⟨fun u h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩ }
  let dG : DecidableRel G.Adj := fun u v ↦
    inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)))
  refine ⟨G, dG, ?_, ?_⟩
  · rw [triangleCount_eq_spectral_bound_iff]
    refine ⟨{0}, {1}, by decide, fun u v ↦ ?_⟩
    simp [G]
  · rintro ⟨S, T, hST, hadj⟩
    have h01 : G.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
    rcases (hadj 0 1).mp h01 with ⟨h0S, h1T⟩ | ⟨h0T, h1S⟩
    · rcases hST.mem_or_mem 2 with h2S | h2T
      · have h := (hadj 2 1).mpr (Or.inl ⟨h2S, h1T⟩); simp [G] at h
      · have h := (hadj 0 2).mpr (Or.inl ⟨h0S, h2T⟩); simp [G] at h
    · rcases hST.mem_or_mem 2 with h2S | h2T
      · have h := (hadj 2 0).mpr (Or.inl ⟨h2S, h0T⟩); simp [G] at h
      · have h := (hadj 1 2).mpr (Or.inl ⟨h1S, h2T⟩); simp [G] at h

/-- When `λ(G) ≥ n / 2` and equality holds in Lemma 3.4, `n` is even and `G` is a balanced
complete bipartite graph `K_{n/2, n/2}` (with no isolated vertices). -/
theorem isCompleteBipartiteGraph_of_spectral_bound_eq_of_ge_half [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hlam : (Fintype.card V : ℝ) / 2 ≤ G.adjSpectralRadius)
    (heq : (G.triangleCount : ℝ) =
      G.adjSpectralRadius * (G.adjSpectralRadius ^ 2 - (G.edgeFinset.card : ℝ)) / 3) :
    Even (Fintype.card V) ∧ IsCompleteBipartiteGraph G ∧
      (∃ S T : Finset V, IsBipartition S T ∧
        S.card = Fintype.card V / 2 ∧ T.card = Fintype.card V / 2 ∧
        ∀ u v : V, G.Adj u v ↔ (u ∈ S ∧ v ∈ T) ∨ (u ∈ T ∧ v ∈ S)) ∧
      (G.edgeFinset.card : ℝ) = (Fintype.card V : ℝ) ^ 2 / 4 ∧
      (G.minDegree : ℝ) = (Fintype.card V : ℝ) / 2 ∧
      (G.maxDegree : ℝ) = (Fintype.card V : ℝ) / 2 := by
  obtain ⟨S, T, hdisj, hadj⟩ := (triangleCount_eq_spectral_bound_iff G).mp heq
  have hsr := adjSpectralRadius_of_completeBipartitePlusIsolated hdisj hadj
  have hedge := card_edgeFinset_of_completeBipartitePlusIsolated hdisj hadj
  have hsq : ((Fintype.card V : ℝ) / 2) ^ 2 ≤ (S.card : ℝ) * (T.card : ℝ) := by
    have h2 : ((Fintype.card V : ℝ) / 2) ^ 2 ≤ (Real.sqrt ((S.card : ℝ) * (T.card : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by rwa [← hsr]) 2
    rwa [Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))] at h2
  have hsum_le : S.card + T.card ≤ Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_univ _
  have hsum_le_r : (S.card : ℝ) + (T.card : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hsum_le
  have hST_eq : S.card = T.card := by
    exact_mod_cast (show (S.card : ℝ) = (T.card : ℝ) by
      nlinarith [sq_nonneg ((S.card : ℝ) - (T.card : ℝ)),
        sq_nonneg ((Fintype.card V : ℝ) - ((S.card : ℝ) + (T.card : ℝ)))])
  have hsum_eq : S.card + T.card = Fintype.card V := by
    exact_mod_cast (show (S.card : ℝ) + (T.card : ℝ) = (Fintype.card V : ℝ) by
      nlinarith [sq_nonneg ((S.card : ℝ) - (T.card : ℝ))])
  have hpart : IsBipartition S T := by
    rw [isBipartition_iff]
    exact ⟨hdisj, Finset.eq_univ_of_card _ (by rw [Finset.card_union_of_disjoint hdisj, hsum_eq])⟩
  have hScard : S.card = Fintype.card V / 2 := by omega
  have hTcard : T.card = Fintype.card V / 2 := by omega
  have hdeg : ∀ v : V, G.degree v = Fintype.card V / 2 := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
      neighborFinset_of_completeBipartitePlusIsolated hdisj hadj v]
    rcases hpart.mem_or_mem v with hvS | hvT
    · simp [hvS, hTcard]
    · simp [hvT, Finset.disjoint_right.mp hdisj hvT, hScard]
  have hmin : G.minDegree = Fintype.card V / 2 := by
    obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex; rw [hv₀, hdeg v₀]
  have hmax : G.maxDegree = Fintype.card V / 2 := by
    obtain ⟨v₁, hv₁⟩ := G.exists_maximal_degree_vertex; rw [hv₁, hdeg v₁]
  have hhalf_r : ((Fintype.card V / 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) / 2 := by
    have h2 : (2 : ℝ) * ((Fintype.card V / 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast (show 2 * (Fintype.card V / 2) = Fintype.card V by omega)
    linarith
  refine ⟨⟨S.card, by omega⟩, ⟨S, T, hpart, hadj⟩, ⟨S, T, hpart, hScard, hTcard, hadj⟩,
    ?_, by rw [hmin, hhalf_r], by rw [hmax, hhalf_r]⟩
  rw [hedge, hScard, hTcard]; push_cast; rw [hhalf_r]; ring

end SpectralTriangleBound

/-! ### 2. Triangle Supersaturation for Graphs Far from Bipartite (Theorem 3.5) -/

section FarFromBipartiteTriangles

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `G` is `ε`-far from being bipartite, then `t(G) ≥ n / 6 * (e(G) + ε - n^2 / 4)`. -/
theorem triangleCount_ge_of_isFarFromBipartite (G : SimpleGraph V) [DecidableRel G.Adj]
    {ε : ℝ} (hfar : IsFarFromBipartite G ε) :
    (Fintype.card V : ℝ) / 6 * ((G.edgeFinset.card : ℝ) + ε - (Fintype.card V : ℝ) ^ 2 / 4) ≤
      (G.triangleCount : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  · classical
    set n : ℝ := (Fintype.card V : ℝ)
    set m : ℝ := (G.edgeFinset.card : ℝ)
    have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
    have hstep : ∀ v : V,
        m + ε - 2 * ((G.induce (G.neighborFinset v : Set V)).edgeFinset.card : ℝ) ≤
          ∑ w ∈ (G.neighborFinset v)ᶜ, (G.degree w : ℝ) := by
      intro v
      set Nv : Finset V := G.neighborFinset v
      set Cv : Finset V := Nvᶜ
      have hpart : IsBipartition Nv Cv := SimpleGraph.isBipartition_compl Nv
      have hε := hfar.le_induce_add_induce hpart
      have hsum_deg : ∑ w ∈ Cv, (G.degree w : ℝ) =
          2 * ((G.induce (Cv : Set V)).edgeFinset.card : ℝ) + (G.cutEdgeCount Cv Nv : ℝ) := by
        have hnat : ∑ w ∈ Cv, G.degree w =
            2 * (G.induce (Cv : Set V)).edgeFinset.card + G.cutEdgeCount Cv Nv := by
          rw [Finset.sum_congr rfl fun w _ ↦ (hpart.symm.degreeIn_add_degreeIn w).symm,
            Finset.sum_add_distrib, G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce Cv,
            G.cutEdgeCount_eq_sum_degreeIn_left Cv Nv]
        exact_mod_cast hnat
      have hedge_split : (G.cutEdgeCount Cv Nv : ℝ) +
          ((G.induce (Nv : Set V)).edgeFinset.card : ℝ) +
          ((G.induce (Cv : Set V)).edgeFinset.card : ℝ) = m := by
        have hnat := G.cutEdgeCount_add_induce_eq_card_edgeFinset hpart
        rw [G.cutEdgeCount_comm Nv Cv] at hnat
        change _ = (G.edgeFinset.card : ℝ); exact_mod_cast hnat
      linarith
    have hlower : n * m + n * ε - 6 * (G.triangleCount : ℝ) ≤
        ∑ v : V, ∑ w ∈ (G.neighborFinset v)ᶜ, (G.degree w : ℝ) := by
      have hsum_le := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hstep v
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at hsum_le
      have htri : ∑ v : V, ((G.induce (G.neighborFinset v : Set V)).edgeFinset.card : ℝ) =
          3 * (G.triangleCount : ℝ) := by
        have hnat : ∑ v : V, (G.induce (G.neighborFinset v : Set V)).edgeFinset.card =
            3 * G.triangleCount := by
          rw [← G.sum_vertexCliqueCount_three_eq]
          exact Finset.sum_congr rfl fun v _ ↦ card_edgeFinset_induce_neighborFinset G v
        exact_mod_cast hnat
      linarith
    have htot_deg : ∑ w : V, (G.degree w : ℝ) = 2 * m := by
      change _ = 2 * (G.edgeFinset.card : ℝ)
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    have hupper : ∑ v : V, ∑ w ∈ (G.neighborFinset v)ᶜ, (G.degree w : ℝ) =
        2 * m * n - ∑ w : V, (G.degree w : ℝ) ^ 2 := by
      have h1 : ∀ v : V, ∑ w ∈ (G.neighborFinset v)ᶜ, (G.degree w : ℝ) =
          2 * m - ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ) := fun v ↦ by
        linarith [Finset.sum_add_sum_compl (G.neighborFinset v) (fun w ↦ (G.degree w : ℝ))]
      rw [Finset.sum_congr rfl fun v _ ↦ h1 v, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      have hswap : ∑ v : V, ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ) =
          ∑ w : V, (G.degree w : ℝ) ^ 2 := by
        have hrew : ∀ v : V, ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ) =
            ∑ w : V, if G.Adj v w then (G.degree w : ℝ) else 0 := fun v ↦ by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext w; simp [SimpleGraph.mem_neighborFinset]
        rw [Finset.sum_congr rfl fun v _ ↦ hrew v, Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        have hcomm : ∀ v : V, (if G.Adj v w then (G.degree w : ℝ) else 0) =
            if G.Adj w v then (G.degree w : ℝ) else 0 := fun v ↦ by
          simp [SimpleGraph.adj_comm]
        rw [Finset.sum_congr rfl fun v _ ↦ hcomm v, ← Finset.sum_filter]
        have hfilt : Finset.univ.filter (fun v ↦ G.Adj w v) = G.neighborFinset w := by
          ext v; simp [SimpleGraph.mem_neighborFinset]
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree]; ring
      rw [hswap]; ring
    have hcs : (2 * m) ^ 2 ≤ n * ∑ w : V, (G.degree w : ℝ) ^ 2 := by
      simpa [htot_deg, n] using
        sq_sum_le_card_mul_sum_sq Finset.univ (fun w : V ↦ (G.degree w : ℝ))
    have hquad : 2 * m * n - n ^ 3 / 4 ≤ 4 * m ^ 2 / n := by
      rw [le_div_iff₀ hn_pos]; nlinarith [sq_nonneg (2 * m - n ^ 2 / 2)]
    have hcs_div : 4 * m ^ 2 / n ≤ ∑ w : V, (G.degree w : ℝ) ^ 2 := by
      rw [div_le_iff₀ hn_pos]; linarith
    linarith

end FarFromBipartiteTriangles

/-! ### 3. Effective Spectral Stability for Graphs with Few Triangles (Theorem 3.6) -/

section SpectralStability

variable {V : Type*}

private lemma degreeIn_le_card_edgeFinset_induce (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} {v : V} (hv : v ∈ S) :
    G.degreeIn S v ≤ (G.induce (S : Set V)).edgeFinset.card := by
  classical
  rw [G.degreeIn_eq_degree_induce hv, ← SimpleGraph.card_incidenceFinset_eq_degree]
  exact Finset.card_le_card (SimpleGraph.incidenceFinset_subset _ _)

private lemma card_sub_degreeIn_le_missing (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} {v : V} (hv : v ∈ A) :
    (B.card : ℝ) - (G.degreeIn B v : ℝ) ≤
      (A.card : ℝ) * (B.card : ℝ) - (G.cutEdgeCount A B : ℝ) := by
  have hsum_miss : ∑ u ∈ A, ((B.card : ℝ) - (G.degreeIn B u : ℝ)) =
      (A.card : ℝ) * (B.card : ℝ) - (G.cutEdgeCount A B : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hcut : ∑ u ∈ A, (G.degreeIn B u : ℝ) = (G.cutEdgeCount A B : ℝ) := by
      exact_mod_cast (G.cutEdgeCount_eq_sum_degreeIn_left A B).symm
    rw [hcut]
  rw [← hsum_miss]
  refine Finset.single_le_sum (f := fun u ↦ (B.card : ℝ) - (G.degreeIn B u : ℝ)) (fun u _ ↦ ?_) hv
  have : (G.degreeIn B u : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast G.degreeIn_le_card B u
  linarith

variable [Fintype V] [DecidableEq V]

/-- Effective spectral stability for graphs with few triangles (Theorem 3.6):
if `λ(G) ≥ n / 2` and `t(G) ≤ k * n / 2` with `1 ≤ k`, then `e(G) > n^2 / 4 - 3k`, `G` admits
a nearly balanced bipartition `(S, T)` with `e(S, T) ≥ n^2 / 4 - 9k`, and
`n / 2 - 12k ≤ δ(G) ≤ λ(G) ≤ Δ(G) ≤ n / 2 + 9k`. -/
theorem spectral_stability_few_triangles [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℝ} (hk : 1 ≤ k)
    (hlam : (Fintype.card V : ℝ) / 2 ≤ G.adjSpectralRadius)
    (htri : (G.triangleCount : ℝ) ≤ k * (Fintype.card V : ℝ) / 2) :
    ((Fintype.card V : ℝ) ^ 2 / 4 - 3 * k < (G.edgeFinset.card : ℝ)) ∧
    (∃ S T : Finset V, IsBipartition S T ∧
      (Fintype.card V : ℝ) ^ 2 / 4 - 9 * k ≤ (G.cutEdgeCount S T : ℝ) ∧
      (Fintype.card V : ℝ) / 2 - 3 * Real.sqrt k ≤ (S.card : ℝ) ∧
      (S.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 + 3 * Real.sqrt k ∧
      (Fintype.card V : ℝ) / 2 - 3 * Real.sqrt k ≤ (T.card : ℝ) ∧
      (T.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 + 3 * Real.sqrt k) ∧
    ((Fintype.card V : ℝ) / 2 - 12 * k ≤ (G.minDegree : ℝ) ∧
      (G.minDegree : ℝ) ≤ G.adjSpectralRadius ∧
      G.adjSpectralRadius ≤ (G.maxDegree : ℝ) ∧
      (G.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) / 2 + 9 * k) := by
  set n : ℝ := (Fintype.card V : ℝ)
  set m : ℝ := (G.edgeFinset.card : ℝ)
  set lam : ℝ := G.adjSpectralRadius
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_le : Real.sqrt k ≤ k :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt (by linarith)]; nlinarith) (by linarith)
  have hsqrt_nn : 0 ≤ Real.sqrt k := Real.sqrt_nonneg k
  rcases (triangleCount_ge_spectral_bound G).eq_or_lt with heq | hstrict
  · obtain ⟨_, _, ⟨S, T, hST, hScard, hTcard, hadj⟩, hm_eq, hmin_eq, hmax_eq⟩ :=
      isCompleteBipartiteGraph_of_spectral_bound_eq_of_ge_half G hlam heq.symm
    have hhalf_r : ((Fintype.card V / 2 : ℕ) : ℝ) = n / 2 := by
      have hsum := hST.card_add_card; rw [hScard, hTcard] at hsum
      have h2 : (2 : ℝ) * ((Fintype.card V / 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) := by
        exact_mod_cast (show 2 * (Fintype.card V / 2) = Fintype.card V by omega)
      linarith
    have hcut_eq : (G.cutEdgeCount S T : ℝ) = n ^ 2 / 4 := by
      have h1 : G.cutEdgeCount S T = S.card * T.card := by
        rw [G.cutEdgeCount_eq_sum_degreeIn_left]
        have hd : ∀ u ∈ S, G.degreeIn T u = T.card := fun u hu ↦ by
          rw [SimpleGraph.degreeIn_def]
          have hf : G.neighborFinsetIn T u = T := by
            ext w; simp only [SimpleGraph.mem_neighborFinsetIn, hadj]
            exact ⟨And.left, fun hw ↦ ⟨hw, Or.inl ⟨hu, hw⟩⟩⟩
          rw [hf]
        rw [Finset.sum_congr rfl hd, Finset.sum_const, smul_eq_mul]
      rw [h1, hScard, hTcard]; push_cast; rw [hhalf_r]; ring
    refine ⟨by linarith, ⟨S, T, hST, by linarith, ?_, ?_, ?_, ?_⟩,
      by linarith, minDegree_le_adjSpectralRadius G, adjSpectralRadius_le_maxDegree G, by linarith⟩
    · rw [hScard, hhalf_r]; linarith
    · rw [hScard, hhalf_r]; linarith
    · rw [hTcard, hhalf_r]; linarith
    · rw [hTcard, hhalf_r]; linarith
  · have hlam_pos : 0 < lam := by linarith
    have hm_gt : n ^ 2 / 4 - 3 * k < m := by
      have h1 : lam ^ 2 - 3 * (G.triangleCount : ℝ) / lam < m := by
        have hdiv : lam ^ 2 - m < 3 * (G.triangleCount : ℝ) / lam := by
          rw [lt_div_iff₀ hlam_pos]; linarith
        linarith
      have h2 : 3 * (G.triangleCount : ℝ) / lam ≤ 6 * (G.triangleCount : ℝ) / n := by
        rw [div_le_div_iff₀ hlam_pos hn_pos]
        nlinarith [Nat.cast_nonneg (α := ℝ) G.triangleCount]
      have h3 : 6 * (G.triangleCount : ℝ) / n ≤ 3 * k := by rw [div_le_iff₀ hn_pos]; linarith
      have hlam_sq : n ^ 2 / 4 ≤ lam ^ 2 := by nlinarith
      linarith
    have hnot_far : ¬ IsFarFromBipartite G (6 * k) := fun hfar ↦ by
      have h35 := triangleCount_ge_of_isFarFromBipartite G hfar
      have hgt : k * n / 2 < n / 6 * (m + 6 * k - n ^ 2 / 4) := by nlinarith
      linarith
    obtain ⟨S, T, hST, hST_ind⟩ :=
      exists_isBipartition_induce_add_lt_of_not_isFarFromBipartite hnot_far
    have hcut_gt : n ^ 2 / 4 - 9 * k < (G.cutEdgeCount S T : ℝ) := by
      have hsplit : (G.cutEdgeCount S T : ℝ) +
          ((G.induce (S : Set V)).edgeFinset.card : ℝ) +
          ((G.induce (T : Set V)).edgeFinset.card : ℝ) = (G.edgeFinset.card : ℝ) := by
        exact_mod_cast G.cutEdgeCount_add_induce_eq_card_edgeFinset hST
      linarith
    have hcut_le_prod : (G.cutEdgeCount S T : ℝ) ≤ (S.card : ℝ) * (T.card : ℝ) := by
      have hnat : G.cutEdgeCount S T ≤ S.card * T.card := by
        rw [G.cutEdgeCount_eq_sum_degreeIn_left]
        calc
          ∑ u ∈ S, G.degreeIn T u ≤ ∑ _u ∈ S, T.card :=
            Finset.sum_le_sum fun u _ ↦ G.degreeIn_le_card T u
          _ = S.card * T.card := by simp
      exact_mod_cast hnat
    have hST_sum : (S.card : ℝ) + (T.card : ℝ) = n := by
      change _ = (Fintype.card V : ℝ); exact_mod_cast hST.card_add_card
    have hS_sq : ((S.card : ℝ) - n / 2) ^ 2 ≤ (3 * Real.sqrt k) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ k)]; nlinarith
    have hS_abs : |(S.card : ℝ) - n / 2| ≤ 3 * Real.sqrt k := by
      rw [← sq_abs] at hS_sq; exact le_of_sq_le_sq hS_sq (by linarith)
    have hS_lo : n / 2 - 3 * Real.sqrt k ≤ (S.card : ℝ) := by linarith [(abs_le.mp hS_abs).1]
    have hS_hi : (S.card : ℝ) ≤ n / 2 + 3 * Real.sqrt k := by linarith [(abs_le.mp hS_abs).2]
    have hT_lo : n / 2 - 3 * Real.sqrt k ≤ (T.card : ℝ) := by linarith
    have hT_hi : (T.card : ℝ) ≤ n / 2 + 3 * Real.sqrt k := by linarith
    have hmiss_le : (S.card : ℝ) * (T.card : ℝ) - (G.cutEdgeCount S T : ℝ) ≤ 9 * k := by
      nlinarith [sq_nonneg ((S.card : ℝ) - (T.card : ℝ))]
    have hmin_ge : n / 2 - 12 * k ≤ (G.minDegree : ℝ) := by
      obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex; rw [hv₀]
      have hdeg_split : (G.degree v₀ : ℝ) = (G.degreeIn S v₀ : ℝ) + (G.degreeIn T v₀ : ℝ) := by
        exact_mod_cast (hST.degreeIn_add_degreeIn v₀).symm
      rcases hST.mem_or_mem v₀ with hvS | hvT
      · linarith [card_sub_degreeIn_le_missing G (B := T) hvS,
          Nat.cast_nonneg (α := ℝ) (G.degreeIn S v₀)]
      · have hm0 := card_sub_degreeIn_le_missing G (B := S) hvT
        rw [G.cutEdgeCount_comm T S] at hm0
        linarith [Nat.cast_nonneg (α := ℝ) (G.degreeIn T v₀)]
    have hmax_le : (G.maxDegree : ℝ) ≤ n / 2 + 9 * k := by
      obtain ⟨v₁, hv₁⟩ := G.exists_maximal_degree_vertex; rw [hv₁]
      have hdeg_split : (G.degree v₁ : ℝ) = (G.degreeIn S v₁ : ℝ) + (G.degreeIn T v₁ : ℝ) := by
        exact_mod_cast (hST.degreeIn_add_degreeIn v₁).symm
      rcases hST.mem_or_mem v₁ with hvS | hvT
      · have h1 : (G.degreeIn S v₁ : ℝ) ≤ ((G.induce (S : Set V)).edgeFinset.card : ℝ) := by
          exact_mod_cast degreeIn_le_card_edgeFinset_induce G hvS
        have h2 : (G.degreeIn T v₁ : ℝ) ≤ (T.card : ℝ) := by
          exact_mod_cast G.degreeIn_le_card T v₁
        linarith [Nat.cast_nonneg (α := ℝ) (G.induce (T : Set V)).edgeFinset.card]
      · have h1 : (G.degreeIn T v₁ : ℝ) ≤ ((G.induce (T : Set V)).edgeFinset.card : ℝ) := by
          exact_mod_cast degreeIn_le_card_edgeFinset_induce G hvT
        have h2 : (G.degreeIn S v₁ : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast G.degreeIn_le_card S v₁
        linarith [Nat.cast_nonneg (α := ℝ) (G.induce (S : Set V)).edgeFinset.card]
    refine ⟨hm_gt, ⟨S, T, hST, hcut_gt.le, hS_lo, hS_hi, hT_lo, hT_hi⟩,
      hmin_ge, minDegree_le_adjSpectralRadius G, adjSpectralRadius_le_maxDegree G, hmax_le⟩

end SpectralStability

/-! ### 4. Edge Rotation Spectral Increase (Lemma 5.1) and Degree-Square Bound (Lemma 5.2) -/

section EdgeRotationAndDegreeSquare

variable {V : Type*}

/-- The graph obtained from `G` by rotating edges `{s(v, w) | w ∈ W}` from `v` to `u`, deleting
edges between `v` and `W` and adding edges between `u` and `W` (excluding self-loops). -/
def edgeRotate (G : SimpleGraph V) (u v : V) (W : Finset V) : SimpleGraph V where
  Adj x y :=
    (G.Adj x y ∧ ¬ ((x = v ∧ y ∈ W) ∨ (y = v ∧ x ∈ W))) ∨
      ((x = u ∧ y ∈ W ∧ y ≠ u) ∨ (y = u ∧ x ∈ W ∧ x ≠ u))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hadj, hnot⟩ | (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact Or.inl ⟨hadj.symm, fun hc ↦ hnot hc.symm⟩
    · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)
    · exact Or.inr (Or.inl ⟨h1, h2, h3⟩)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨hadj, _⟩ | (⟨rfl, _, hne⟩ | ⟨rfl, _, hne⟩)
    · exact G.loopless.irrefl x hadj
    · exact hne rfl
    · exact hne rfl⟩

/-- Decidability of adjacency for `edgeRotate`. -/
instance instDecidableRelEdgeRotate [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (W : Finset V) : DecidableRel (edgeRotate G u v W).Adj :=
  fun x y ↦ inferInstanceAs (Decidable
    ((G.Adj x y ∧ ¬ ((x = v ∧ y ∈ W) ∨ (y = v ∧ x ∈ W))) ∨
      ((x = u ∧ y ∈ W ∧ y ≠ u) ∨ (y = u ∧ x ∈ W ∧ x ≠ u))))

/-- Adjacency characterization of `edgeRotate`. -/
@[simp]
theorem edgeRotate_adj (G : SimpleGraph V) (u v : V) (W : Finset V) (x y : V) :
    (edgeRotate G u v W).Adj x y ↔
      (G.Adj x y ∧ ¬ ((x = v ∧ y ∈ W) ∨ (y = v ∧ x ∈ W))) ∨
        ((x = u ∧ y ∈ W ∧ y ≠ u) ∨ (y = u ∧ x ∈ W ∧ x ≠ u)) := by
  rfl

variable [Fintype V] [DecidableEq V]

/-- Strict spectral radius increase under edge rotation (Lemma 5.1): if `G` is connected, `x` is
a Perron vector of `G` with `x v ≤ x u`, and `W` is a nonempty subset of `N(v) \ (N(u) ∪ {u})`,
then rotating the edges from `v` to `u` strictly increases the adjacency spectral radius. -/
theorem adjSpectralRadius_lt_of_edgeRotation (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {u v : V} {W : Finset V} (hWne : W.Nonempty)
    (hW : ∀ w ∈ W, G.Adj v w ∧ ¬ G.Adj u w ∧ w ≠ u)
    {x : V → ℝ} (hx_nn : ∀ z, 0 ≤ x z) (hx_ne : x ≠ 0)
    (heig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (hxv_le : x v ≤ x u) :
    G.adjSpectralRadius < (edgeRotate G u v W).adjSpectralRadius := by
  have : Nonempty V := hconn.nonempty
  have hx_pos : ∀ z : V, 0 < x z := hconn.pos_of_adjMatrix_mulVec_eq_smul hx_nn hx_ne heig
  obtain ⟨w₀, hw₀⟩ := hWne
  have huv : u ≠ v := by rintro rfl; exact (hW w₀ hw₀).2.1 (hW w₀ hw₀).1
  have huW : u ∉ W := fun h ↦ (hW u h).2.2 rfl
  have hvW : v ∉ W := fun h ↦ G.loopless.irrefl v (hW v h).1
  set G' : SimpleGraph V := edgeRotate G u v W
  have hrow_u : (G'.adjMatrix ℝ *ᵥ x) u - (G.adjMatrix ℝ *ᵥ x) u = ∑ w ∈ W, x w := by
    rw [adjMatrix_mulVec_apply, adjMatrix_mulVec_apply]
    have hN : G'.neighborFinset u = G.neighborFinset u ∪ W := by
      ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, G', edgeRotate_adj]
      constructor
      · rintro (⟨h1, _⟩ | (⟨_, h2, _⟩ | ⟨_, h2, _⟩))
        · exact Or.inl h1
        · exact Or.inr h2
        · exact absurd h2 huW
      · rintro (h1 | h2)
        · exact Or.inl ⟨h1, fun h ↦ h.elim (fun ⟨h', _⟩ ↦ huv h') (fun ⟨_, h'⟩ ↦ huW h')⟩
        · exact Or.inr (Or.inl ⟨trivial, h2, (hW y h2).2.2⟩)
    have hdisj : Disjoint (G.neighborFinset u) W := Finset.disjoint_left.mpr fun y hyN hyW ↦
      (hW y hyW).2.1 ((G.mem_neighborFinset u y).mp hyN)
    rw [hN, Finset.sum_union hdisj]; ring
  have hrow_v : (G'.adjMatrix ℝ *ᵥ x) v - (G.adjMatrix ℝ *ᵥ x) v = -(∑ w ∈ W, x w) := by
    rw [adjMatrix_mulVec_apply, adjMatrix_mulVec_apply]
    have hN : G'.neighborFinset v = G.neighborFinset v \ W := by
      ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_sdiff, G', edgeRotate_adj]
      constructor
      · rintro (⟨h1, hnot⟩ | (⟨h1, _, _⟩ | ⟨_, h2, _⟩))
        · exact ⟨h1, fun hyW ↦ hnot (Or.inl ⟨trivial, hyW⟩)⟩
        · exact absurd h1.symm huv
        · exact absurd h2 hvW
      · rintro ⟨h1, hyW⟩
        exact Or.inl ⟨h1, fun h ↦ h.elim (fun ⟨_, h'⟩ ↦ hyW h') (fun ⟨_, h'⟩ ↦ hvW h')⟩
    have hsub : W ⊆ G.neighborFinset v := fun w hw ↦ (G.mem_neighborFinset v w).mpr (hW w hw).1
    rw [hN]; linarith [Finset.sum_sdiff hsub (f := x)]
  have hrow_W : ∀ w ∈ W, (G'.adjMatrix ℝ *ᵥ x) w - (G.adjMatrix ℝ *ᵥ x) w = x u - x v := by
    intro w hw
    rw [adjMatrix_mulVec_apply, adjMatrix_mulVec_apply]
    have hw_ne_u : w ≠ u := (hW w hw).2.2
    have hw_ne_v : w ≠ v := (G.ne_of_adj (hW w hw).1).symm
    have hN : G'.neighborFinset w = insert u ((G.neighborFinset w).erase v) := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, G',
        edgeRotate_adj]
      constructor
      · rintro (⟨h1, hnot⟩ | (⟨h1, _, _⟩ | ⟨rfl, _, _⟩))
        · exact Or.inr ⟨fun h ↦ hnot (Or.inr ⟨h, hw⟩), h1⟩
        · exact absurd h1 hw_ne_u
        · exact Or.inl rfl
      · rintro (rfl | ⟨hyv, h1⟩)
        · exact Or.inr (Or.inr ⟨rfl, hw, hw_ne_u⟩)
        · exact Or.inl ⟨h1, fun h ↦ h.elim (fun ⟨h', _⟩ ↦ hw_ne_v h') (fun ⟨h', _⟩ ↦ hyv h')⟩
    have hu_notMem : u ∉ (G.neighborFinset w).erase v := by
      simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, not_and]
      intro _ hadj; exact (hW w hw).2.1 hadj.symm
    rw [hN, Finset.sum_insert hu_notMem]
    linarith [Finset.add_sum_erase (G.neighborFinset w) x
      ((G.mem_neighborFinset w v).mpr (hW w hw).1.symm)]
  have hrow_other : ∀ z : V, z ≠ u → z ≠ v → z ∉ W →
      (G'.adjMatrix ℝ *ᵥ x) z - (G.adjMatrix ℝ *ᵥ x) z = 0 := by
    intro z hzu hzv hzW
    rw [adjMatrix_mulVec_apply, adjMatrix_mulVec_apply]
    have hN : G'.neighborFinset z = G.neighborFinset z := by
      ext y; simp only [SimpleGraph.mem_neighborFinset, G', edgeRotate_adj]
      constructor
      · rintro (⟨h1, _⟩ | (⟨h1, _, _⟩ | ⟨_, h2, _⟩))
        · exact h1
        · exact absurd h1 hzu
        · exact absurd h2 hzW
      · intro h1
        exact Or.inl ⟨h1, fun h ↦ h.elim (fun ⟨h', _⟩ ↦ hzv h') (fun ⟨_, h'⟩ ↦ hzW h')⟩
    rw [hN, sub_self]
  have hquad_diff : x ⬝ᵥ (G'.adjMatrix ℝ *ᵥ x) - x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
      2 * ∑ w ∈ W, x w * (x u - x v) := by
    have hsub : x ⬝ᵥ (G'.adjMatrix ℝ *ᵥ x) - x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
        ∑ z : V, x z * ((G'.adjMatrix ℝ *ᵥ x) z - (G.adjMatrix ℝ *ᵥ x) z) := by
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hsub]
    let S : Finset V := insert u (insert v W)
    have hsupp : ∑ z : V, x z * ((G'.adjMatrix ℝ *ᵥ x) z - (G.adjMatrix ℝ *ᵥ x) z) =
        ∑ z ∈ S, x z * ((G'.adjMatrix ℝ *ᵥ x) z - (G.adjMatrix ℝ *ᵥ x) z) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun z _ hz ↦ ?_
      simp only [S, Finset.mem_insert, not_or] at hz
      rw [hrow_other z hz.1 hz.2.1 hz.2.2, mul_zero]
    rw [hsupp, Finset.sum_insert (by simp [huv, huW]), Finset.sum_insert hvW, hrow_u, hrow_v]
    have hWsum : ∑ w ∈ W, x w * ((G'.adjMatrix ℝ *ᵥ x) w - (G.adjMatrix ℝ *ᵥ x) w) =
        ∑ w ∈ W, x w * (x u - x v) := Finset.sum_congr rfl fun w hw ↦ by rw [hrow_W w hw]
    have huv_sum : x u * ∑ w ∈ W, x w + x v * -∑ w ∈ W, x w = ∑ w ∈ W, x w * (x u - x v) := by
      rw [mul_neg, ← sub_eq_add_neg, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ ↦ by ring
    rw [hWsum]; linarith
  have hdiff_nn : 0 ≤ x ⬝ᵥ (G'.adjMatrix ℝ *ᵥ x) - x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) := by
    rw [hquad_diff]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun w _ ↦
      mul_nonneg (hx_pos w).le (sub_nonneg.mpr hxv_le))
  have hquad_G : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) = G.adjSpectralRadius * (x ⬝ᵥ x) := by
    rw [heig, dotProduct_smul, smul_eq_mul]
  have hle : G.adjSpectralRadius ≤ G'.adjSpectralRadius :=
    G'.le_adjSpectralRadius_of_dotProduct_mulVec hx_ne (by linarith)
  refine lt_of_le_of_ne hle fun heq_lam ↦ ?_
  have heq_lam' : G.adjSpectralRadius = G'.adjSpectralRadius := heq_lam
  have hquad_eq : x ⬝ᵥ (G'.adjMatrix ℝ *ᵥ x) = G'.adjSpectralRadius * (x ⬝ᵥ x) := by
    have hupper := G'.adjSpectralRadius_dotProduct_mulVec_le x
    rw [heq_lam'] at hquad_G; linarith
  have hsymm := G'.isSymm_adjMatrix (α := ℝ)
  have hmax_eq : G'.adjSpectralRadius = hsymm.maxEigenvalue := G'.adjSpectralRadius_eq_maxEigenvalue
  rw [hmax_eq] at hquad_eq
  have heig' : G'.adjMatrix ℝ *ᵥ x = G'.adjSpectralRadius • x := by
    rw [hmax_eq]; exact hsymm.mulVec_eq_maxEigenvalue_smul_of_dotProduct hquad_eq
  have hzero_u : (G'.adjMatrix ℝ *ᵥ x) u - (G.adjMatrix ℝ *ᵥ x) u = 0 := by
    rw [heig', heig, heq_lam', sub_self]
  rw [hrow_u] at hzero_u
  linarith [Finset.sum_pos (fun w _ ↦ hx_pos w) ⟨w₀, hw₀⟩]

omit [DecidableEq V] in
/-- Degree-square sum bound (Lemma 5.2): for every finite simple graph `G`,
`∑ v, d(v)^2 ≤ e(G)^2 + e(G)`. -/
theorem sum_degree_sq_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, G.degree v ^ 2 ≤ G.edgeFinset.card ^ 2 + G.edgeFinset.card := by
  classical
  have h1 : ∑ d : G.Dart, G.degree d.fst = ∑ v : V, G.degree v ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset V))
      (g := fun d : G.Dart ↦ d.fst) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2],
      Finset.sum_const, smul_eq_mul, sq]
    have hcard : (Finset.univ.filter fun d : G.Dart ↦ d.fst = v).card = G.degree v := by
      rw [G.dart_fst_fiber v, Finset.card_image_of_injective]
      · rw [Finset.card_univ, SimpleGraph.card_neighborSet_eq_degree]
      · intro a b hab; exact Subtype.ext (congrArg (fun d : G.Dart ↦ d.snd) hab)
    rw [hcard]
  have h2 : ∑ d : G.Dart, G.degree d.snd = ∑ d : G.Dart, G.degree d.fst :=
    Fintype.sum_equiv (Function.Involutive.toPerm (fun d : G.Dart ↦ d.symm)
      (fun d ↦ d.symm_symm)) _ _ fun _ ↦ rfl
  have hdart_le : ∀ d : G.Dart, G.degree d.fst + G.degree d.snd ≤ G.edgeFinset.card + 1 := by
    intro d
    have hne : d.fst ≠ d.snd := G.ne_of_adj d.adj
    rw [← G.card_incidenceFinset_eq_degree d.fst, ← G.card_incidenceFinset_eq_degree d.snd,
      ← Finset.card_union_add_card_inter]
    have hunion : (G.incidenceFinset d.fst ∪ G.incidenceFinset d.snd).card ≤ G.edgeFinset.card :=
      Finset.card_le_card (Finset.union_subset (G.incidenceFinset_subset _)
        (G.incidenceFinset_subset _))
    have hinter : (G.incidenceFinset d.fst ∩ G.incidenceFinset d.snd).card ≤ 1 := by
      have hsub : G.incidenceFinset d.fst ∩ G.incidenceFinset d.snd ⊆ {s(d.fst, d.snd)} := by
        intro e' he'
        rw [Finset.mem_inter, SimpleGraph.mem_incidenceFinset,
          SimpleGraph.mem_incidenceFinset] at he'
        rw [Finset.mem_singleton]
        induction e' using Sym2.ind with | _ a b =>
          simp only [SimpleGraph.incidenceSet, Set.mem_ofPred_eq, Sym2.mem_iff] at he'
          rcases he'.1.2 with rfl | rfl <;> rcases he'.2.2 with h | h
          · exact absurd h.symm hne
          · rw [h]
          · rw [h, Sym2.eq_swap]
          · exact absurd h.symm hne
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  have hcard_dart : Fintype.card G.Dart = 2 * G.edgeFinset.card := by
    rw [G.dart_card_eq_sum_degrees, G.sum_degrees_eq_twice_card_edges]
  have hsum_le : 2 * ∑ v : V, G.degree v ^ 2 ≤ 2 * (G.edgeFinset.card ^ 2 + G.edgeFinset.card) := by
    calc
      2 * ∑ v : V, G.degree v ^ 2 = ∑ d : G.Dart, (G.degree d.fst + G.degree d.snd) := by
        rw [Finset.sum_add_distrib, h2, h1, two_mul]
      _ ≤ ∑ _d : G.Dart, (G.edgeFinset.card + 1) := Finset.sum_le_sum fun d _ ↦ hdart_le d
      _ = Fintype.card G.Dart * (G.edgeFinset.card + 1) := by simp
      _ = 2 * (G.edgeFinset.card ^ 2 + G.edgeFinset.card) := by rw [hcard_dart]; ring
  omega

end EdgeRotationAndDegreeSquare

/-! ### 5. Shared Bipartition Triangle-Counting Lemmas -/

section BipartitionTriangles

variable {V : Type*} [DecidableEq V]

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not s s p),
    Finset.filter_union_filter_not_eq]

omit [DecidableEq V] in
private lemma card_missingCrossEdges (G : SimpleGraph V) [DecidableRel G.Adj]
    (S T : Finset V) :
    ((S ×ˢ T).filter fun q ↦ ¬ G.Adj q.1 q.2).card =
      S.card * T.card - G.cutEdgeCount S T := by
  classical
  have hpresent : ((S ×ˢ T).filter fun q ↦ G.Adj q.1 q.2).card = G.cutEdgeCount S T := by
    rw [G.cutEdgeCount_eq_sum_degreeIn_left]
    have hfib : ((S ×ˢ T).filter fun q ↦ G.Adj q.1 q.2).card =
        ∑ u ∈ S, (((S ×ˢ T).filter fun q ↦ G.Adj q.1 q.2).filter fun q ↦ q.1 = u).card := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := S)]
      intro q hq; exact (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
    rw [hfib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [SimpleGraph.degreeIn_def]
    refine Finset.card_bij (fun q _ ↦ q.2) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      rw [SimpleGraph.mem_neighborFinsetIn, ← hq.2]; exact ⟨hq.1.1.2, hq.1.2⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      simp only [Finset.mem_filter] at hq₁ hq₂
      exact Prod.ext (hq₁.2.trans hq₂.2.symm) heq
    · intro w hw
      rw [SimpleGraph.mem_neighborFinsetIn] at hw
      exact ⟨(u, w), by simp [hu, hw.1, hw.2], rfl⟩
  have htot := card_filter_add_card_filter_not (S ×ˢ T) (fun q : V × V ↦ G.Adj q.1 q.2)
  rw [hpresent, Finset.card_product] at htot; omega

private lemma card_badPairs_le (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    (((G.induce (A : Set V)).edgeFinset ×ˢ B).filter
        fun p ↦ ¬ ∀ x ∈ p.1.toFinset, G.Adj x.1 p.2).card ≤
      (G.induce (A : Set V)).edgeFinset.card *
        ((A ×ˢ B).filter fun q ↦ ¬ G.Adj q.1 q.2).card := by
  classical
  set E_A := (G.induce (A : Set V)).edgeFinset
  set M := (A ×ˢ B).filter fun q ↦ ¬ G.Adj q.1 q.2
  set bad := (E_A ×ˢ B).filter fun p ↦ ¬ ∀ x ∈ p.1.toFinset, G.Adj x.1 p.2
  rw [← Finset.card_product]
  have hex : ∀ p ∈ bad, ∃ x ∈ p.1.toFinset, ¬ G.Adj x.1 p.2 := fun p hp ↦ by
    have hnot := (Finset.mem_filter.mp hp).2; push Not at hnot; exact hnot
  let f : Sym2 {x // x ∈ (A : Set V)} × V → Sym2 {x // x ∈ (A : Set V)} × (V × V) :=
    fun p ↦ if hp : p ∈ bad then (p.1, ((hex p hp).choose.1, p.2)) else (p.1, (p.2, p.2))
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro p hp
    have hp' : p ∈ bad := hp
    have hfp : f p = (p.1, ((hex p hp').choose.1, p.2)) := by simp [f, hp']
    change f p ∈ E_A ×ˢ M; rw [hfp]
    refine Finset.mem_product.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp').1).1, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨(hex p hp').choose.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).2⟩,
      (hex p hp').choose_spec.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hp₁' : p₁ ∈ bad := hp₁
    have hp₂' : p₂ ∈ bad := hp₂
    have hf1 : f p₁ = (p₁.1, ((hex p₁ hp₁').choose.1, p₁.2)) := by simp [f, hp₁']
    have hf2 : f p₂ = (p₂.1, ((hex p₂ hp₂').choose.1, p₂.2)) := by simp [f, hp₂']
    rw [hf1, hf2, Prod.mk.injEq, Prod.mk.injEq] at heq
    exact Prod.ext heq.1 heq.2.2

variable [Fintype V]

private lemma card_goodPairs_le_filter_two (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hdisj : Disjoint A B) :
    (((G.induce (A : Set V)).edgeFinset ×ˢ B).filter
        fun p ↦ ∀ x ∈ p.1.toFinset, G.Adj x.1 p.2).card ≤
      ((G.cliqueFinset 3).filter fun t ↦ (t ∩ A).card = 2 ∧ (t ∩ B).card = 1).card := by
  classical
  set E_A := (G.induce (A : Set V)).edgeFinset
  set good := (E_A ×ˢ B).filter fun p ↦ ∀ x ∈ p.1.toFinset, G.Adj x.1 p.2
  let φ : Sym2 {x // x ∈ (A : Set V)} × V → Finset V :=
    fun p ↦ insert p.2 (p.1.toFinset.image Subtype.val)
  have hinterB : ∀ p ∈ good, φ p ∩ B = {p.2} := by
    rintro ⟨e, w⟩ hp
    have hwB : w ∈ B := (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    ext z
    simp only [φ, Finset.mem_inter, Finset.mem_insert, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | ⟨x, _, rfl⟩, hzB⟩
      · rfl
      · exact absurd hzB (Finset.disjoint_left.mp hdisj x.2)
    · rintro rfl; exact ⟨Or.inl rfl, hwB⟩
  have hinterA : ∀ p ∈ good, φ p ∩ A = p.1.toFinset.image Subtype.val := by
    rintro ⟨e, w⟩ hp
    have hwA : w ∉ A := Finset.disjoint_right.mp hdisj
      (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    ext z; simp only [φ, Finset.mem_inter, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨rfl | h, hzA⟩
      · exact absurd hzA hwA
      · exact h
    · rintro ⟨x, hx, rfl⟩; exact ⟨Or.inr ⟨x, hx, rfl⟩, x.2⟩
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · rintro ⟨e, w⟩ hp
    have hp' : (e, w) ∈ good := hp
    have hB_eq := hinterB (e, w) hp'
    have hA_eq := hinterA (e, w) hp'
    simp only [good, Finset.mem_filter, Finset.mem_product] at hp'
    rcases hp' with ⟨⟨he, _⟩, hadj_w⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : G.Adj a.1 b.1 := (G.induce (A : Set V)).mem_edgeFinset.mp he
      have hne_ab : a.1 ≠ b.1 := G.ne_of_adj hab
      have hwa : G.Adj a.1 w := hadj_w a (by simp [Sym2.mem_toFinset])
      have hwb : G.Adj b.1 w := hadj_w b (by simp [Sym2.mem_toFinset])
      have hset : φ (s(a, b), w) = {w, a.1, b.1} := by
        ext z
        simp only [φ, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
          Sym2.mem_toFinset, Sym2.mem_iff]
        constructor
        · rintro (rfl | ⟨_, rfl | rfl, rfl⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr ⟨a, Or.inl rfl, rfl⟩
          · exact Or.inr ⟨b, Or.inr rfl, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff]
      refine ⟨hset ▸ isNClique_three hwa.symm hwb.symm hab, ?_,
        by rw [hB_eq, Finset.card_singleton]⟩
      rw [hA_eq, Finset.card_image_of_injective _ Subtype.val_injective]
      have hne_ab' : a ≠ b := fun h ↦ hne_ab (congrArg Subtype.val h)
      rw [show s(a, b).toFinset = {a, b} from by ext z; simp [Sym2.mem_toFinset],
        Finset.card_pair hne_ab']
  · rintro ⟨e₁, w₁⟩ hp₁ ⟨e₂, w₂⟩ hp₂ heq
    have hw_eq : w₁ = w₂ := by
      have h := congrArg (· ∩ B) heq
      rw [hinterB (e₁, w₁) hp₁, hinterB (e₂, w₂) hp₂, Finset.singleton_inj] at h; exact h
    have hA_eq : e₁.toFinset = e₂.toFinset := by
      have h := congrArg (· ∩ A) heq
      rw [hinterA (e₁, w₁) hp₁, hinterA (e₂, w₂) hp₂] at h
      exact Finset.image_injective Subtype.val_injective h
    have he_eq : e₁ = e₂ := by
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
        have h1 : a₁ ∈ s(a₂, b₂) := by
          rw [← Sym2.mem_toFinset, ← hA_eq, Sym2.mem_toFinset]; exact Sym2.mem_mk_left _ _
        have h2 : b₁ ∈ s(a₂, b₂) := by
          rw [← Sym2.mem_toFinset, ← hA_eq, Sym2.mem_toFinset]; exact Sym2.mem_mk_right _ _
        have hne1 : a₁ ≠ b₁ := fun h ↦ (G.induce (A : Set V)).loopless.irrefl a₁
          (h ▸ (G.induce (A : Set V)).mem_edgeFinset.mp (Finset.mem_product.mp
            (Finset.mem_filter.mp hp₁).1).1)
        rw [Sym2.mem_iff] at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact absurd rfl hne1
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hne1
    exact Prod.ext he_eq hw_eq

private lemma card_filter_cliqueFinset_two_one_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} (hAB : IsBipartition A B) (hall : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    ((G.cliqueFinset 3).filter fun t ↦ (t ∩ A).card = 2 ∧ (t ∩ B).card = 1).card =
      (G.induce (A : Set V)).edgeFinset.card * B.card := by
  classical
  have hle : (G.induce (A : Set V)).edgeFinset.card * B.card ≤
      ((G.cliqueFinset 3).filter fun t ↦ (t ∩ A).card = 2 ∧ (t ∩ B).card = 1).card := by
    have hgood_eq : ((G.induce (A : Set V)).edgeFinset ×ˢ B).filter
        (fun p ↦ ∀ x ∈ p.1.toFinset, G.Adj x.1 p.2) =
        (G.induce (A : Set V)).edgeFinset ×ˢ B :=
      Finset.filter_true_of_mem fun p hp x _ ↦ hall x.1 x.2 p.2 (Finset.mem_product.mp hp).2
    have h1 := card_goodPairs_le_filter_two G hAB.1
    rw [hgood_eq, Finset.card_product] at h1; exact h1
  have hge : ((G.cliqueFinset 3).filter fun t ↦ (t ∩ A).card = 2 ∧ (t ∩ B).card = 1).card ≤
      (G.induce (A : Set V)).edgeFinset.card * B.card := by
    rw [← Finset.card_product]
    set S21 := (G.cliqueFinset 3).filter fun t ↦ (t ∩ A).card = 2 ∧ (t ∩ B).card = 1
    have hsub : S21 ⊆ ((G.induce (A : Set V)).edgeFinset ×ˢ B).image
        (fun p ↦ insert p.2 (p.1.toFinset.image Subtype.val)) := by
      intro t ht
      simp only [S21, Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff] at ht
      obtain ⟨⟨hcl, _⟩, hA2, hB1⟩ := ht
      obtain ⟨a, b, hab, htab⟩ := Finset.card_eq_two.mp hA2
      obtain ⟨w, htw⟩ := Finset.card_eq_one.mp hB1
      have ha : a ∈ t ∩ A := by rw [htab]; simp
      have hb : b ∈ t ∩ A := by rw [htab]; simp
      have hw : w ∈ t ∩ B := by rw [htw]; simp
      rw [Finset.mem_inter] at ha hb hw
      refine Finset.mem_image.mpr ⟨(s(⟨a, ha.2⟩, ⟨b, hb.2⟩), w),
        Finset.mem_product.mpr ⟨(G.induce (A : Set V)).mem_edgeFinset.mpr (hcl ha.1 hb.1 hab),
          hw.2⟩, ?_⟩
      ext x
      simp only [Finset.mem_insert, Finset.mem_image, Sym2.mem_toFinset, Sym2.mem_iff]
      constructor
      · rintro (rfl | ⟨y, rfl | rfl, rfl⟩)
        · exact hw.1
        · exact ha.1
        · exact hb.1
      · intro hx
        rcases hAB.mem_or_mem x with hxA | hxB
        · have hmem : x ∈ t ∩ A := Finset.mem_inter.mpr ⟨hx, hxA⟩
          rw [htab, Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with hxa | hxb
          · exact Or.inr ⟨⟨a, ha.2⟩, Or.inl rfl, hxa.symm⟩
          · exact Or.inr ⟨⟨b, hb.2⟩, Or.inr rfl, hxb.symm⟩
        · have hmem : x ∈ t ∩ B := Finset.mem_inter.mpr ⟨hx, hxB⟩
          rw [htw, Finset.mem_singleton] at hmem; exact Or.inl hmem
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  exact le_antisymm hge hle

private lemma card_filter_cliqueFinset_subset_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) :
    ((G.cliqueFinset 3).filter fun t ↦ (t ∩ A).card = 3).card =
      (G.induce (A : Set V)).triangleCount := by
  classical
  rw [SimpleGraph.triangleCount_def]; symm
  refine Finset.card_bij (fun t _ ↦ t.image Subtype.val) ?_
    (fun _ _ _ _ h ↦ Finset.image_injective Subtype.val_injective h) ?_
  · intro t ht
    obtain ⟨hcl, hcard⟩ := SimpleGraph.mem_cliqueFinset_iff.mp ht
    simp only [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff]
    refine ⟨⟨?_, by rw [Finset.card_image_of_injective _ Subtype.val_injective, hcard]⟩, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy
      exact hcl ha hb (fun h ↦ hxy (congrArg Subtype.val h))
    · have hinter : t.image Subtype.val ∩ A = t.image Subtype.val :=
        Finset.inter_eq_left.mpr fun x hx ↦ by
          obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx; exact a.2
      rw [hinter, Finset.card_image_of_injective _ Subtype.val_injective, hcard]
  · intro t ht
    simp only [Finset.mem_filter, SimpleGraph.mem_cliqueFinset_iff] at ht
    obtain ⟨⟨hcl, hcard⟩, hinter_card⟩ := ht
    have htA : t ⊆ A :=
      Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega))
    let emb : {x // x ∈ t} ↪ {x // x ∈ (A : Set V)} :=
      ⟨fun x ↦ ⟨x.1, htA x.2⟩, fun a b h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    let t' : Finset {x // x ∈ (A : Set V)} := t.attach.map emb
    refine ⟨t', ?_, ?_⟩
    · rw [SimpleGraph.mem_cliqueFinset_iff]
      refine ⟨?_, by simp [t', hcard]⟩
      intro a ha b hb hab
      simp only [t', emb, Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and] at ha hb
      obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
      have hxa : a.1 ∈ (t : Set V) := by rw [← congrArg Subtype.val hx]; exact x.2
      have hyb : b.1 ∈ (t : Set V) := by rw [← congrArg Subtype.val hy]; exact y.2
      exact hcl hxa hyb (fun h ↦ hab (Subtype.ext h))
    · ext x
      simp only [t', emb, Finset.mem_image, Finset.mem_map, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact y.2
      · intro hx; exact ⟨⟨x, htA hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩

/-- Triangle count lower bound from a bipartition `(S, T)`: letting `k = e(S) + e(T)` and
`r = |S| * |T| - e(S, T)` be the number of missing cross-edges,
`t(G) ≥ k * min(|S|, |T|) - r * k`. -/
theorem bipartition_triangleCount_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (hST : IsBipartition S T) :
    let k : ℕ :=
      (G.induce (S : Set V)).edgeFinset.card + (G.induce (T : Set V)).edgeFinset.card
    let r : ℕ := S.card * T.card - G.cutEdgeCount S T
    (k : ℝ) * (min S.card T.card : ℝ) - (r : ℝ) * (k : ℝ) ≤ (G.triangleCount : ℝ) := by
  classical
  dsimp only
  set E_S := (G.induce (S : Set V)).edgeFinset
  set E_T := (G.induce (T : Set V)).edgeFinset
  let goodS := (E_S ×ˢ T).filter fun p ↦ ∀ x ∈ p.1.toFinset, G.Adj x.1 p.2
  let badS := (E_S ×ˢ T).filter fun p ↦ ¬ ∀ x ∈ p.1.toFinset, G.Adj x.1 p.2
  let goodT := (E_T ×ˢ S).filter fun p ↦ ∀ x ∈ p.1.toFinset, G.Adj x.1 p.2
  let badT := (E_T ×ˢ S).filter fun p ↦ ¬ ∀ x ∈ p.1.toFinset, G.Adj x.1 p.2
  have hsplitS : goodS.card + badS.card = E_S.card * T.card := by
    simpa [goodS, badS, Finset.card_product] using card_filter_add_card_filter_not (E_S ×ˢ T)
      (fun p : Sym2 {x // x ∈ (S : Set V)} × V ↦ ∀ x ∈ p.1.toFinset, G.Adj x.1 p.2)
  have hsplitT : goodT.card + badT.card = E_T.card * S.card := by
    simpa [goodT, badT, Finset.card_product] using card_filter_add_card_filter_not (E_T ×ˢ S)
      (fun p : Sym2 {x // x ∈ (T : Set V)} × V ↦ ∀ x ∈ p.1.toFinset, G.Adj x.1 p.2)
  have hbadS : badS.card ≤ E_S.card * (S.card * T.card - G.cutEdgeCount S T) := by
    simpa [badS, E_S, card_missingCrossEdges G S T] using card_badPairs_le G S T
  have hbadT : badT.card ≤ E_T.card * (S.card * T.card - G.cutEdgeCount S T) := by
    have h := card_badPairs_le G T S
    rw [card_missingCrossEdges G T S, G.cutEdgeCount_comm T S, mul_comm T.card S.card] at h
    exact h
  have htri_ge : goodS.card + goodT.card ≤ G.triangleCount := by
    rw [SimpleGraph.triangleCount_def]
    let C21 := (G.cliqueFinset 3).filter fun t ↦ (t ∩ S).card = 2 ∧ (t ∩ T).card = 1
    let C12 := (G.cliqueFinset 3).filter fun t ↦ (t ∩ T).card = 2 ∧ (t ∩ S).card = 1
    have hdisj : Disjoint C21 C12 := Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
      simp only [C21, C12, Finset.mem_filter] at ht1 ht2; omega
    calc
      goodS.card + goodT.card ≤ C21.card + C12.card :=
        Nat.add_le_add (card_goodPairs_le_filter_two G hST.1)
          (card_goodPairs_le_filter_two G hST.1.symm)
      _ = (C21 ∪ C12).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (G.cliqueFinset 3).card := Finset.card_le_card
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hmin_le : (E_S.card + E_T.card) * min S.card T.card ≤
      E_S.card * T.card + E_T.card * S.card := by
    have h1 := Nat.mul_le_mul_left E_S.card (min_le_right S.card T.card)
    have h2 := Nat.mul_le_mul_left E_T.card (min_le_left S.card T.card)
    rw [Nat.add_mul]; omega
  have hnat_bound : (E_S.card + E_T.card) * min S.card T.card ≤
      G.triangleCount + (S.card * T.card - G.cutEdgeCount S T) * (E_S.card + E_T.card) := by
    have hbad_sum : badS.card + badT.card ≤
        (S.card * T.card - G.cutEdgeCount S T) * (E_S.card + E_T.card) := by
      rw [mul_add]; linarith [Nat.add_le_add hbadS hbadT]
    omega
  have hr_bound : (((E_S.card + E_T.card : ℕ) : ℝ) * ((min S.card T.card : ℕ) : ℝ)) ≤
      (G.triangleCount : ℝ) +
        ((S.card * T.card - G.cutEdgeCount S T : ℕ) : ℝ) * ((E_S.card + E_T.card : ℕ) : ℝ) := by
    exact_mod_cast hnat_bound
  push_cast at hr_bound ⊢; linarith

/-- Exact triangle count when `G` is complete between parts `S` and `T` of a bipartition:
`t(G) = e(S) * |T| + e(T) * |S| + t(G[S]) + t(G[T])`. -/
theorem bipartition_triangleCount_eq_of_completeBetween (G : SimpleGraph V) [DecidableRel G.Adj]
    {S T : Finset V} (hST : IsBipartition S T)
    (hcomp : G.cutEdgeCount S T = S.card * T.card) :
    G.triangleCount =
      (G.induce (S : Set V)).edgeFinset.card * T.card +
      (G.induce (T : Set V)).edgeFinset.card * S.card +
      (G.induce (S : Set V)).triangleCount +
      (G.induce (T : Set V)).triangleCount := by
  classical
  have hall_adj : ∀ u ∈ S, ∀ v ∈ T, G.Adj u v := by
    have hMe : ((S ×ˢ T).filter fun q ↦ ¬ G.Adj q.1 q.2) = ∅ :=
      Finset.card_eq_zero.mp (by rw [card_missingCrossEdges, hcomp, Nat.sub_self])
    intro u hu v hv; by_contra hnot
    have hmem : (u, v) ∈ (S ×ˢ T).filter fun q ↦ ¬ G.Adj q.1 q.2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hnot⟩
    rw [hMe] at hmem; exact Finset.notMem_empty _ hmem
  have hsum_inter : ∀ t ∈ G.cliqueFinset 3, (t ∩ S).card + (t ∩ T).card = 3 := fun t ht ↦ by
    have hunion : (t ∩ S) ∪ (t ∩ T) = t := by
      rw [← Finset.inter_union_distrib_left, hST.2, Finset.inter_univ]
    have hdisj : Disjoint (t ∩ S) (t ∩ T) :=
      hST.1.mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_union_of_disjoint hdisj, hunion, (SimpleGraph.mem_cliqueFinset_iff.mp ht).2]
  let C (k : ℕ) : Finset (Finset V) := (G.cliqueFinset 3).filter fun t ↦ (t ∩ S).card = k
  have hpart_tri : G.triangleCount = (C 0).card + (C 1).card + (C 2).card + (C 3).card := by
    rw [SimpleGraph.triangleCount_def]
    have hfib : (G.cliqueFinset 3).card = ∑ k ∈ Finset.range 4, (C k).card := by
      rw [← Finset.card_eq_sum_card_fiberwise (f := fun t ↦ (t ∩ S).card) (t := Finset.range 4)]
      intro t ht; simp only [Finset.mem_coe, Finset.mem_range] at ht ⊢
      have := hsum_inter t ht; omega
    rw [hfib, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
  have hC2_eq : C 2 = (G.cliqueFinset 3).filter fun t ↦ (t ∩ S).card = 2 ∧ (t ∩ T).card = 1 := by
    ext t; simp only [C, Finset.mem_filter]
    exact ⟨fun ⟨ht, h⟩ ↦ ⟨ht, h, by have := hsum_inter t ht; omega⟩, fun ⟨ht, h, _⟩ ↦ ⟨ht, h⟩⟩
  have hC1_eq : C 1 = (G.cliqueFinset 3).filter fun t ↦ (t ∩ T).card = 2 ∧ (t ∩ S).card = 1 := by
    ext t; simp only [C, Finset.mem_filter]
    exact ⟨fun ⟨ht, h⟩ ↦ ⟨ht, by have := hsum_inter t ht; omega, h⟩, fun ⟨ht, _, h⟩ ↦ ⟨ht, h⟩⟩
  have hC0_eq : C 0 = (G.cliqueFinset 3).filter fun t ↦ (t ∩ T).card = 3 := by
    ext t; simp only [C, Finset.mem_filter]
    exact ⟨fun ⟨ht, h⟩ ↦ ⟨ht, by have := hsum_inter t ht; omega⟩,
      fun ⟨ht, h⟩ ↦ ⟨ht, by have := hsum_inter t ht; omega⟩⟩
  rw [hpart_tri, hC2_eq, hC1_eq, hC0_eq,
    card_filter_cliqueFinset_two_one_eq G hST hall_adj,
    card_filter_cliqueFinset_two_one_eq G hST.symm (fun v hv u hu ↦ (hall_adj u hu v hv).symm),
    card_filter_cliqueFinset_subset_eq G S,
    card_filter_cliqueFinset_subset_eq G T]
  omega

end BipartitionTriangles

end Papers.arxiv_2408_01709
