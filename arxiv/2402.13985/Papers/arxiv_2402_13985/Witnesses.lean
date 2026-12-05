module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, Majd Khoury, "On
   Distributed Computation of the Minimum Triangle Edge Transversal", arXiv:2402.13985,
   https://arxiv.org/abs/2402.13985. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13985.CongestLowerBound
public import Papers.arxiv_2402_13985.HypergraphApprox
public import Papers.arxiv_2402_13985.LocalApprox
public import Papers.arxiv_2402_13985.LocalLowerBound

import Mathlib.Tactic.NormNum

/-!
# Formalization-Note Counterexamples & Non-Degenerate Domain Witnesses

This module supplies:
1. Compiling counterexample theorems (under standard Lean axioms) backing every item in
   `Papers/arxiv_2402_13985/README.md` (`## Formalization Notes`):
   - `triangleRingRaw_zero_unique_mtet` and `triangleRingRaw_two_unique_mtet`: the literal even-`t`
     definition of a `t`-ring of triangles (`main.tex:239-243`, Claim 2 at `main.tex:264-267`)
     admits a unique MTET at `t = 0` and `t = 2`, showing the sharp threshold `4 ≤ t` in
     `triangleRing_exactly_two_mtets`.
   - `cliqueMu_one_not_lt` and `cliqueMu_two_not_ge`: Claim 4 (`clm:max_edges_bounds`,
     `main.tex:360-362`) fails at `n = 1` (`μ₁ = 0 ≮ 0`) and `n = 2` (`μ₂ = 0 < 1/6`), showing the
     sharp threshold `3 ≤ n` in `cliqueMu_bounds`.
   - Together with `literalRing20Graph_triangle_card` (`Ring20Gadget.lean`), which proves the
     literal edge list at `main.tex:448` yields `18` triangles rather than `20`.
2. Non-degenerate intended-domain joint-hypothesis non-vacuity witnesses for all headline theorems
   and structures (Theorems 1–5, Lemma 1, Corollaries 1–2, Observations 1–2, Claims 1–11).
-/

public section

namespace Papers.arxiv_2402_13985

/-! ### 1. Formalization-Note Counterexamples -/

section FormalizationNoteCounterexamples

/-- **Counterexample for Claim 2 at `t = 0`** (`clm:ring_of_triangles_opt`, `main.tex:264-267`):
`0` is even and the edgeless graph on `Fin 1` vacuously satisfies `IsTriangleRingRaw _ 0`, yet it
has a unique MTET (`∅`) rather than two. -/
theorem triangleRingRaw_zero_unique_mtet :
    IsTriangleRingRaw (⊥ : SimpleGraph (Fin 1)) 0 ∧
    Even 0 ∧
    ∀ S : Finset (Sym2 (Fin 1)),
      IsMinTriangleEdgeTransversal (⊥ : SimpleGraph (Fin 1)) S ↔ S = ∅ := by
  refine ⟨?_, ⟨0, rfl⟩, ?_⟩
  · rw [isTriangleRingRaw_iff]
    have hemp_cl : (⊥ : SimpleGraph (Fin 1)).cliqueFinset 3 = ∅ := by
      ext t
      simp only [SimpleGraph.mem_cliqueFinset_iff, Finset.notMem_empty, iff_false]
      intro hcl
      have hle : t.card ≤ Fintype.card (Fin 1) := Finset.card_le_univ t
      rw [hcl.2, Fintype.card_fin] at hle
      omega
    refine ⟨⟨0, rfl⟩, by rw [hemp_cl]; rfl, ?_⟩
    have hne : ∀ c : {c : Finset (Fin 1) // c ∈ (⊥ : SimpleGraph (Fin 1)).cliqueFinset 3},
        False := fun c => (Finset.notMem_empty c.1) ((Finset.ext_iff.mp hemp_cl c.1).mp c.2)
    let e0 : Fin 0 ≃ {c : Finset (Fin 1) // c ∈ (⊥ : SimpleGraph (Fin 1)).cliqueFinset 3} :=
      { toFun := Fin.elim0
        invFun := fun c => (hne c).elim
        left_inv := fun i => Fin.elim0 i
        right_inv := fun c => (hne c).elim }
    exact ⟨e0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  · intro S
    have hemp : IsTriangleEdgeTransversal (⊥ : SimpleGraph (Fin 1)) ∅ := by
      rw [isTriangleEdgeTransversal_iff]
      refine ⟨fun _ h => absurd h (Finset.notMem_empty _), fun t hcl => ?_⟩
      have hle : t.card ≤ Fintype.card (Fin 1) := Finset.card_le_univ t
      rw [hcl.2, Fintype.card_fin] at hle
      omega
    constructor
    · intro hS
      have hle := hS.card_le hemp
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    · rintro rfl
      rw [isMinTriangleEdgeTransversal_iff]
      exact ⟨hemp, fun _ _ => Nat.zero_le _⟩

/-- The `4`-vertex diamond graph (`K₄` minus edge `{2, 3}`): two triangles `{0, 1, 2}` and
`{0, 1, 3}` sharing the single edge `{0, 1}`. -/
@[expose] def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ (u = 2 ∧ v = 3) ∧ ¬ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun ⟨h1, h2⟩ => h.2.2 ⟨h2, h1⟩,
    fun ⟨h1, h2⟩ => h.2.1 ⟨h2, h1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelDiamondGraphAdj : DecidableRel diamondGraph.Adj := fun u v => by
  unfold diamondGraph; infer_instance

/-- **Counterexample for Claim 2 at `t = 2`** (`clm:ring_of_triangles_opt`, `main.tex:264-267`):
`diamondGraph` satisfies `IsTriangleRingRaw diamondGraph 2` with `Even 2`, yet `{s(0, 1)}` is its
unique MTET rather than there being two distinct MTETs. Thus the threshold `4 ≤ t` in
`triangleRing_exactly_two_mtets` is sharp. -/
theorem triangleRingRaw_two_unique_mtet :
    IsTriangleRingRaw diamondGraph 2 ∧
    Even 2 ∧
    ∀ S : Finset (Sym2 (Fin 4)),
      IsMinTriangleEdgeTransversal diamondGraph S ↔ S = {s((0 : Fin 4), 1)} := by
  have hT0 : diamondGraph.IsNClique 3 ({0, 1, 2} : Finset (Fin 4)) := by decide
  have hT1 : diamondGraph.IsNClique 3 ({0, 1, 3} : Finset (Fin 4)) := by decide
  have hcl_eq : diamondGraph.cliqueFinset 3 = {{0, 1, 2}, {0, 1, 3}} := by decide
  have htet01 : IsTriangleEdgeTransversal diamondGraph {s((0 : Fin 4), 1)} := by
    rw [isTriangleEdgeTransversal_iff_finset]
    refine ⟨by decide, fun t ht => ?_⟩
    rw [hcl_eq] at ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> exact ⟨s(0, 1), by simp, by decide⟩
  refine ⟨?_, ⟨1, rfl⟩, ?_⟩
  · rw [isTriangleRingRaw_iff]
    refine ⟨⟨1, rfl⟩, by rw [hcl_eq]; decide, ?_⟩
    have h0mem : ({0, 1, 2} : Finset (Fin 4)) ∈ diamondGraph.cliqueFinset 3 :=
      SimpleGraph.mem_cliqueFinset_iff.mpr hT0
    have h1mem : ({0, 1, 3} : Finset (Fin 4)) ∈ diamondGraph.cliqueFinset 3 :=
      SimpleGraph.mem_cliqueFinset_iff.mpr hT1
    let T : Fin 2 ≃ {c : Finset (Fin 4) // c ∈ diamondGraph.cliqueFinset 3} :=
      { toFun := fun i => if i = 0 then ⟨{0, 1, 2}, h0mem⟩ else ⟨{0, 1, 3}, h1mem⟩
        invFun := fun c => if c.1 = {0, 1, 2} then 0 else 1
        left_inv := fun i => by
          have hne : ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 1, 2} := by decide
          fin_cases i <;> simp [hne]
        right_inv := fun c => by
          have hne : ({0, 1, 3} : Finset (Fin 4)) ≠ {0, 1, 2} := by decide
          have hm : c.1 ∈ ({{0, 1, 2}, {0, 1, 3}} : Finset (Finset (Fin 4))) := hcl_eq ▸ c.2
          rw [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h <;> apply Subtype.ext <;> simp [h, hne] }
    refine ⟨T, ?_, ?_⟩
    · intro i
      refine ⟨s((0 : Fin 4), 1), by decide, ?_, ?_⟩ <;> fin_cases i <;> simp [T]
    · intro i j hij1 hij2 hij3
      fin_cases i <;> fin_cases j <;> simp_all
  · intro S
    constructor
    · intro hS
      have hcard_le : S.card ≤ 1 := hS.card_le htet01
      obtain ⟨e, heS, hcov0⟩ := hS.isTET.covers hT0
      have hS_eq : S = {e} := by
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp
          (le_antisymm hcard_le (Finset.card_pos.mpr ⟨e, heS⟩))
        rw [ha] at heS ⊢
        rw [Finset.mem_singleton.mp heS]
      subst hS_eq
      obtain ⟨e', he'S, hcov1⟩ := hS.isTET.covers hT1
      have he' : e' = e := Finset.mem_singleton.mp he'S
      subst e'
      have he_adj : e ∈ diamondGraph.edgeSet := hS.isTET.subset_edgeSet e (by simp)
      have he01 : e = s((0 : Fin 4), 1) := by
        induction e using Sym2.ind with
        | _ u v =>
          rw [edgeCoversTriangle_mk_iff] at hcov0 hcov1
          have huv : u ≠ v := diamondGraph.ne_of_adj he_adj
          fin_cases u <;> fin_cases v <;> simp_all [Sym2.eq_swap]
      rw [he01]
    · rintro rfl
      rw [isMinTriangleEdgeTransversal_iff]
      refine ⟨htet01, fun S' hS' => ?_⟩
      obtain ⟨e, heS', _⟩ := hS'.covers hT0
      exact Finset.card_pos.mpr ⟨e, heS'⟩

/-- **Counterexample for Claim 4 at `n = 1`** (`clm:max_edges_bounds`, `main.tex:360-362`):
`μ₁ = 0`, which violates the literal strict inequality `μₙ < n - 1` (`0 < 0` is false). -/
theorem cliqueMu_one_not_lt : cliqueMu 1 = 0 ∧ ¬ (cliqueMu 1 < 1 - 1) := by
  have h0 : cliqueMu 1 = 0 := by
    rw [cliqueMu_of_pos (by omega)]
    have hmtet : ∀ S : Finset (Sym2 (Fin 1)),
        IsMinTriangleEdgeTransversal (⊤ : SimpleGraph (Fin 1)) S → S = ∅ := by
      intro S hS
      have hemp : IsTriangleEdgeTransversal (⊤ : SimpleGraph (Fin 1)) ∅ := by
        rw [isTriangleEdgeTransversal_iff]
        refine ⟨fun _ h => absurd h (Finset.notMem_empty _), fun t hcl => ?_⟩
        have hle : t.card ≤ Fintype.card (Fin 1) := Finset.card_le_univ t
        rw [hcl.2, Fintype.card_fin] at hle
        omega
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hS.card_le hemp))
    obtain ⟨S, hS, hcard⟩ := exists_mtet_card_incidentIn_eq (⊤ : SimpleGraph (Fin 1)) (0 : Fin 1)
    rw [hmtet S hS] at hcard
    simpa using hcard.symm
  exact ⟨h0, by omega⟩

/-- **Counterexample for Claim 4 at `n = 2`** (`clm:max_edges_bounds`, `main.tex:360-362`):
`μ₂ = 0`, which violates the literal lower bound `μₙ ≥ (n - 1) / 6` (`0 ≥ 1 / 6` is false).
Together with `cliqueMu_one_not_lt`, this confirms the threshold `3 ≤ n` in `cliqueMu_bounds` is
sharp. -/
theorem cliqueMu_two_not_ge :
    cliqueMu 2 = 0 ∧ ¬ (((2 - 1 : ℝ) / 6) ≤ (cliqueMu 2 : ℝ)) := by
  have h0 : cliqueMu 2 = 0 := by
    rw [cliqueMu_of_pos (by omega)]
    have hmtet : ∀ S : Finset (Sym2 (Fin 2)),
        IsMinTriangleEdgeTransversal (⊤ : SimpleGraph (Fin 2)) S → S = ∅ := by
      intro S hS
      have hemp : IsTriangleEdgeTransversal (⊤ : SimpleGraph (Fin 2)) ∅ := by
        rw [isTriangleEdgeTransversal_iff]
        refine ⟨fun _ h => absurd h (Finset.notMem_empty _), fun t hcl => ?_⟩
        have hle : t.card ≤ Fintype.card (Fin 2) := Finset.card_le_univ t
        rw [hcl.2, Fintype.card_fin] at hle
        omega
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hS.card_le hemp))
    obtain ⟨S, hS, hcard⟩ := exists_mtet_card_incidentIn_eq (⊤ : SimpleGraph (Fin 2)) (0 : Fin 2)
    rw [hmtet S hS] at hcard
    simpa using hcard.symm
  refine ⟨h0, ?_⟩
  rw [h0]
  norm_num

end FormalizationNoteCounterexamples

/-! ### 2. Non-Degenerate Intended-Domain Witnesses -/

section NonDegenerateWitnesses

/-- Non-degenerate witness on `K₄` (`⊤ : SimpleGraph (Fin 4)`): `mtetNum K₄ = 2`,
`{s(0, 1), s(2, 3)}` is an MTET preserved under vertex permutations (Observation 1, Claim 3,
Corollary 1), and Claim 4 holds with `cliqueMu 4 = 1`. -/
theorem witness_clique_K4 :
    let K4 : SimpleGraph (Fin 4) := ⊤
    let S : Finset (Sym2 (Fin 4)) := {s(0, 1), s(2, 3)}
    IsMinTriangleEdgeTransversal K4 S ∧
    mtetNum K4 = 2 ∧
    IsWellDefinedEdgeMap K4 (Equiv.swap 0 1) S ∧
    IsMinTriangleEdgeTransversal K4 (edgeMap (Equiv.swap 0 1) S) ∧
    ((4 - 1 : ℝ) / 6 ≤ (cliqueMu 4 : ℝ) ∧ cliqueMu 4 < 4 - 1) := by
  intro K4 S
  have htet : IsTriangleEdgeTransversal K4 S := by
    rw [isTriangleEdgeTransversal_iff_finset]
    decide
  have hlb : ∀ T : Finset (Sym2 (Fin 4)), IsTriangleEdgeTransversal K4 T → 2 ≤ T.card := by
    intro T hT
    have h4 : (K4.cliqueFinset 3).card = 4 := by decide
    have hdeg : ∀ e ∈ T, (K4.cliqueFinset 3 |>.filter fun t => EdgeCoversTriangle e t).card ≤
      2 := by
      intro e he
      have hadj : e ∈ K4.edgeSet := hT.subset_edgeSet e he
      induction e using Sym2.ind with
      | _ u v =>
        have hne : u ≠ v := K4.ne_of_adj hadj
        fin_cases u <;> fin_cases v <;> first | exact absurd rfl hne | decide
    have hle := card_cliqueFinset_le_mul_of_tet hT hdeg
    rw [h4] at hle
    omega
  have hmin : IsMinTriangleEdgeTransversal K4 S := by
    rw [isMinTriangleEdgeTransversal_iff]
    refine ⟨htet, fun T hT => ?_⟩
    have hcard : S.card = 2 := by decide
    rw [hcard]
    exact hlb T hT
  have hnum : mtetNum K4 = 2 := by
    have hcard : S.card = 2 := by decide
    exact (isMinTriangleEdgeTransversal_iff_card_eq.mp hmin).2.symm.trans hcard
  refine ⟨hmin, hnum,
    (completeGraph_edgeMap_wellDefined (Equiv.swap 0 1) S htet.subset_edgeSet).1,
    completeGraph_edgeMap_isMTET (Equiv.swap 0 1) hmin, ?_⟩
  have h := cliqueMu_bounds (n := 4) (by omega)
  norm_num at h ⊢
  exact h

/-- Non-degenerate witness on `triangleLine 3` (`8` vertices, `6` triangles, unique MTET of size
`3`) and `localLBGraph1 3` (`10` vertices, diameter `≤ 4`), certifying Claim 1 and the Theorem 1
graph family. -/
theorem witness_triangleLine_and_localLB :
    ((triangleLine 3).cliqueFinset 3).card = 6 ∧
    (∀ S, IsMinTriangleEdgeTransversal (triangleLine 3) S ↔ S = triangleLineOptSet 3) ∧
    (triangleLineOptSet 3).card = 3 ∧
    (∀ S, IsMinTriangleEdgeTransversal (localLBGraph1 3) S ↔ S = localLBGraph1OptSet 3) ∧
    (localLBGraph1 3).diam ≤ 4 :=
  ⟨card_cliqueFinset_triangleLine 3, (triangleLine_unique_mtet 3).1, card_triangleLineOptSet 3,
    (localLBGraph1_unique_mtet (m := 3) (by omega)).1, localLBGraph1_diam_le (by omega)⟩

/-- Non-degenerate witness on `ring20Graph` (`20` vertices, `20` triangles, two distinct MTETs of
size `10`, cut size `6`) and `disjGraph 2` / `mtetLBGraphFamily 2` (certifying Claim 2, Claims 5–8,
Corollary 2, Lemma 1, and the Theorem 4–5 graph family). -/
theorem witness_ring20_and_congestLB :
    IsTriangleRing ring20Graph 20 ∧
    mtetNum ring20Graph = 10 ∧
    ring20EvenMTET ≠ ring20OddMTET ∧
    mtetNum (disjGraph 2 (fun _ => true) (fun _ => true)) = lbTarget 2 ∧
    mtetNum (disjGraph 2 (fun _ => false) (fun _ => false)) ≠ lbTarget 2 ∧
    (mtetLBGraphFamily 2 (by omega)).cutEdges.card = 12 * Nat.clog 2 (cliqueMu 3 + 1) := by
  have hne : ring20EvenMTET ≠ ring20OddMTET := by
    intro h
    have h1 := ring20EvenMTET_mem_terminals.1
    rw [h] at h1
    exact ring20OddMTET_mem_terminals.2.2.1 h1
  have hndisj : Cslib.Communication.disjointness
      (ι := Fin ((cliqueMu 3 + 1) * (cliqueMu 3 + 1)))
      (fun _ => true) (fun _ => true) = false := by
    simp only [Cslib.Communication.disjointness, decide_eq_false_iff_not, not_forall]
    exact ⟨⟨0, by positivity⟩, by decide⟩
  have hdisj : Cslib.Communication.disjointness
      (ι := Fin ((cliqueMu 3 + 1) * (cliqueMu 3 + 1)))
      (fun _ => false) (fun _ => false) = true := by
    simp [Cslib.Communication.disjointness]
  refine ⟨ring20_isTriangleRing, ring20_mtetNum, hne, ?_, ?_, mtetLBGraphFamily_cut_card (by omega)⟩
  · exact (disjGraph_mtetNum_eq_iff_not_disj (by omega) _ _).mpr hndisj
  · intro h
    have hf := (disjGraph_mtetNum_eq_iff_not_disj (by omega) _ _).mp h
    rw [hdisj] at hf
    exact Bool.noConfusion hf

/-- Non-degenerate witness instantiating **Theorem 2** (`local_mtet_one_plus_eps_approx` and
`local_weighted_mtet_one_plus_eps_approx`) and `rgDecomp_isNetworkDecomposition` on `K₄` with
`b = 3`, `W = 2`, `ε = 1`. -/
theorem witness_localApprox_K4 :
    let K4 : SimpleGraph (Fin 4) := ⊤
    (∃ (c cid : Fin 4 → ℕ), IsNetworkDecomposition K4 4 (6 * 3 ^ 3) c cid) ∧
    (∃ (S : Finset (Sym2 (Fin 4))),
      IsTriangleEdgeTransversal K4 S ∧ (S.card : ℝ) ≤ (1 + 1) * (mtetNum K4 : ℝ)) ∧
    (∃ (S : Finset (Sym2 (Fin 4))),
      IsTriangleEdgeTransversal K4 S ∧
      ∀ OPT : Finset (Sym2 (Fin 4)), IsTriangleEdgeTransversal K4 OPT →
        (natEdgeWeight (fun _ => 2) S : ℝ) ≤ (1 + 1) * (natEdgeWeight (fun _ => 2) OPT : ℝ)) := by
  intro K4
  have hid : Function.Injective (Fin.val : Fin 4 → ℕ) := Fin.val_injective
  have hid_lt : ∀ v : Fin 4, v.val < 2 ^ 3 := fun v => by omega
  refine ⟨⟨rgDecompColor 3 K4 Fin.val, rgDecompCid 3 K4 Fin.val,
      rgDecomp_isNetworkDecomposition (by omega) K4 hid hid_lt⟩, ?_, ?_⟩
  · obtain ⟨_, _, P, T, _, hP⟩ := local_mtet_one_plus_eps_approx.{0} 3 (by omega) (ε :=
    1) (by norm_num)
    exact ⟨selectedEdges K4 Fin.val (P.run K4 Fin.val (fun _ => ()) T), hP K4 Fin.val hid hid_lt⟩
  · obtain ⟨_, _, P, T, _, hP⟩ :=
      local_weighted_mtet_one_plus_eps_approx.{0} 3 2 (by omega) (ε := 1) (by norm_num)
    exact ⟨selectedEdges K4 Fin.val (P.run K4 Fin.val (fun _ _ => 2) T),
      hP K4 Fin.val hid hid_lt (fun _ => 2) (fun _ _ => by omega) (fun _ _ => le_rfl)
        (fun _ _ => 2) (fun _ _ _ => rfl)⟩

/-- Non-degenerate witness instantiating **Observation 2**, **Claims 9–11**, and **Theorem 3**
(`LOCAL` & `CONGEST`, `3`-approx & `(3 + ε)`-approx) on `K₄` and its `3`-uniform reduced hypergraph
`reducedHypergraph K₄` (`6` vertices, `4` hyperedges, `mhvcNum = 2`). -/
theorem witness_hypergraph_and_theorem3_K4 :
    let K4 : SimpleGraph (Fin 4) := ⊤
    (reducedHypergraph K4).IsUniform 3 ∧
    (reducedHypergraph K4).mhvcNum = 2 ∧
    (∃ S : Finset (Sym2 (Fin 4)), IsTriangleEdgeTransversal K4 S ∧ S.card ≤ 3 * mtetNum K4) ∧
    (∃ S : Finset (Sym2 (Fin 4)),
      IsTriangleEdgeTransversal K4 S ∧ (S.card : ℝ) ≤ (3 + 1) * (mtetNum K4 : ℝ)) ∧
    (∃ (B : ℕ) (S : Finset (Sym2 (Fin 4))),
      B ≤ 2 * 2 + 10 ∧ IsTriangleEdgeTransversal K4 S ∧ S.card ≤ 3 * mtetNum K4) ∧
    (∃ (B : ℕ) (S : Finset (Sym2 (Fin 4))),
      B ≤ max (2 + 1) (pdMsgBits 1 (1 / (3 + 1))) ∧
      IsTriangleEdgeTransversal K4 S ∧ (S.card : ℝ) ≤ (3 + 1) * (mtetNum K4 : ℝ)) := by
  intro K4
  have hid : Function.Injective (Fin.val : Fin 4 → ℕ) := Fin.val_injective
  have hid_lt : ∀ v : Fin 4, v.val < 2 ^ 2 := fun v => by omega
  have hdeg : ∀ v : Fin 4, (K4.neighborFinset v).card ≤ 4 := fun v =>
    (Finset.card_le_univ _).trans (by simp)
  have hε_ge : (2 : ℝ) ^ (-(1 : ℝ) * ((2 : ℕ) : ℝ) ^ (99 / 100 : ℝ)) ≤ 1 := by
    have hneg : -(1 : ℝ) * ((2 : ℕ) : ℝ) ^ (99 / 100 : ℝ) ≤ 0 := by
      have : (0 : ℝ) ≤ ((2 : ℕ) : ℝ) ^ (99 / 100 : ℝ) := by positivity
      linarith
    calc (2 : ℝ) ^ (-(1 : ℝ) * ((2 : ℕ) : ℝ) ^ (99 / 100 : ℝ))
        ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hneg
      _ = 1 := Real.rpow_zero 2
  have hclog4 : Nat.clog 2 4 = 2 := by decide
  refine ⟨reducedHypergraph_isUniform K4, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reducedHypergraph_mhvcNum_eq_mtetNum K4]
    exact witness_clique_K4.2.1
  · obtain ⟨_, _, P, T, _, hP⟩ := local_mtet_three_approx.{0} 2
    exact ⟨selectedEdges K4 Fin.val (P.run K4 Fin.val (fun _ => ()) T), hP K4 Fin.val hid hid_lt⟩
  · obtain ⟨_, _, P, T, _, hP⟩ :=
      local_mtet_three_plus_eps_approx.{0} 2 le_rfl (c := 1) (ε := 1) le_rfl (by norm_num) hε_ge
    exact ⟨selectedEdges K4 Fin.val (P.run K4 Fin.val (fun _ => ()) T), hP K4 Fin.val hid hid_lt⟩
  · obtain ⟨_, B, P, T, hB, _, hP⟩ := congest_mtet_three_approx.{0} 2 4 (by omega) (by norm_num)
    exact ⟨B, selectedEdges K4 Fin.val (P.run K4 Fin.val (fun _ => ()) T), hB,
      hP K4 hdeg Fin.val hid hid_lt⟩
  · have hε_ge' : (2 : ℝ) ^ (-(1 : ℝ) * ((Nat.clog 2 4 : ℕ) : ℝ) ^ (99 / 100 : ℝ)) ≤ 1 := by
      simpa [hclog4] using hε_ge
    obtain ⟨_, B, P, T, hB, _, hP⟩ :=
      congest_mtet_three_plus_eps_approx.{0} 2 4 le_rfl (c := 1) (ε :=
        1) le_rfl (by norm_num) hε_ge'
    exact ⟨B, selectedEdges K4 Fin.val (P.run K4 Fin.val (fun _ => ()) T), hB,
      hP K4 hdeg Fin.val hid hid_lt⟩

end NonDegenerateWitnesses

end Papers.arxiv_2402_13985
