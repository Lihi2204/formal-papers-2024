module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Grigorescu, Young-San Lin, Maoyuan
   Song, "A Simple Learning-Augmented Algorithm for Online Packing with Concave Objectives",
   arXiv:2406.03574 (v1), https://arxiv.org/abs/2406.03574. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_03574.ThroughputBN
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Online Throughput Maximization: Causality, Corollary 8, and Erratum Witness

This module builds on `ThroughputBN.lean` to establish horizon-agnostic request-prefix causality
for both `bnThroughputRawSol` and `switchingSol` on `ThroughputMaxInstance`, proves Corollary 8
(`arXiv_applications.tex:106–108`) in both packed and raw graph-flow forms, logs the literal
Equation (5) sign typo refutation (`arXiv_applications.tex:99`), and provides concrete `Fin 3`
undirected and directed non-vacuity witnesses under standard Lean axioms.

## Source correspondence

* Raw graph-flow equivalence (`arXiv_applications.tex:93–103`):
  `rawReqLoad_extendActiveFlow`, `totalThroughput_extendActiveFlow`,
  `rawEdgeLoad_extendActiveFlow_active`, `rawEdgeLoad_extendActiveFlow_inactive`,
  `isThroughputVFeasible_extendActiveFlow_iff`, `zero_of_isThroughputVFeasible_of_not_active`,
  `restrictActiveFlow_isVFeasible`, `totalThroughput_eq_f_restrictActiveFlow`,
  `rawOpt_eq_toPackingProblem_opt`, `bnThroughputRawSol_isVFeasible`.
* Request-prefix causality (`arXiv_applications.tex:90–108`):
  `pathCast`, `bnThroughputSol_horizon_eq_of_req_prefix_eq`,
  `throughput_switchingSol_horizon_eq_of_req_prefix_eq`.
* Corollary 8 (`arXiv_applications.tex:106–108`):
  `cor_online_throughput_maximization`, `cor_online_throughput_maximization_raw`.
* Equation (5) erratum check (`arXiv_applications.tex:99`) and concrete witnesses:
  `literal_eq5_throughput_nonpositive`, `benchmarkThroughputUndir`,
  `benchmarkThroughputUndir_witness`, `benchmarkDirDigraph`, `benchmarkThroughputDir`,
  `benchmarkThroughputDir_witness`.
-/

public section

namespace Papers.arxiv_2406_03574

open Matrix Finset

namespace ThroughputMaxInstance

variable {V : Type*} {n : ℕ}

/-! ### Raw Graph-Flow Equivalence Between `ThroughputMaxInstance` and `toPackingProblem` -/

private theorem sum_activePath_eq_sum_path_of_zero [Finite V] (T : ThroughputMaxInstance V n)
    (j : Fin n) (f : T.G.Path (T.requests j).1 (T.requests j).2 → ℝ)
    (hf0 : ∀ p, ¬ (∀ e, T.G.memEdge e p → 0 < T.c e) → f p = 0) :
    (∑ k : Fin (activePathCard T.G T.c (T.requests j)),
        f ((activePathEquiv T.G T.c (T.requests j)).symm k).1) =
      let _inst := Fintype.ofFinite (T.G.Path (T.requests j).1 (T.requests j).2)
      ∑ p : T.G.Path (T.requests j).1 (T.requests j).2, f p := by
  classical
  let _instP := Fintype.ofFinite (T.G.Path (T.requests j).1 (T.requests j).2)
  change (∑ k : Fin (activePathCard T.G T.c (T.requests j)),
      f ((activePathEquiv T.G T.c (T.requests j)).symm k).1) =
    ∑ p : T.G.Path (T.requests j).1 (T.requests j).2, f p
  rw [← sum_filter_add_sum_filter_not univ
    (fun p : T.G.Path (T.requests j).1 (T.requests j).2 => ∀ e, T.G.memEdge e p → 0 < T.c e)]
  have hz : (∑ p ∈ univ.filter (fun p : T.G.Path (T.requests j).1 (T.requests j).2 =>
      ¬ ∀ e, T.G.memEdge e p → 0 < T.c e), f p) = 0 :=
    sum_eq_zero fun p hp => hf0 p (mem_filter.mp hp).2
  rw [hz, add_zero]
  refine sum_bij (fun k _ => ((activePathEquiv T.G T.c (T.requests j)).symm k).1)
    (fun k _ => mem_filter.mpr ⟨mem_univ _,
      ((activePathEquiv T.G T.c (T.requests j)).symm k).2⟩) ?_ ?_ (fun _ _ => rfl)
  · intro k₁ _ k₂ _ heq
    exact (activePathEquiv T.G T.c (T.requests j)).symm.injective (Subtype.ext heq)
  · intro p hp
    have hp_act : ∀ e, T.G.memEdge e p → 0 < T.c e := (mem_filter.mp hp).2
    refine ⟨activePathEquiv T.G T.c (T.requests j) ⟨p, hp_act⟩, mem_univ _, ?_⟩
    simp only [Equiv.symm_apply_apply]

private theorem restrictActiveFlow_finSigmaFinEquiv [Finite V] (T : ThroughputMaxInstance V n)
    (y : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ)
    (j : Fin n) (k : Fin (activePathCard T.G T.c (T.requests j))) :
    T.restrictActiveFlow y (finSigmaFinEquiv ⟨j, k⟩) =
      y j ((activePathEquiv T.G T.c (T.requests j)).symm k).1 := by
  let jk0 : (j' : Fin n) × Fin (activePathCard T.G T.c (T.requests j')) := ⟨j, k⟩
  change T.restrictActiveFlow y (finSigmaFinEquiv jk0) = _
  rw [T.restrictActiveFlow_apply]
  generalize hm : finSigmaFinEquiv.symm (finSigmaFinEquiv jk0) = jk
  have hjk : jk = jk0 := hm ▸ Equiv.symm_apply_apply _ _
  subst hjk
  rfl

theorem rawReqLoad_extendActiveFlow [Finite V] (T : ThroughputMaxInstance V n)
    (x : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ) (j : Fin n) :
    T.rawReqLoad (T.extendActiveFlow x) j = T.reqLoad x j := by
  rw [T.rawReqLoad_def, T.reqLoad_def]
  symm
  rw [← T.sum_activePath_eq_sum_path_of_zero j (T.extendActiveFlow x j) fun p hp =>
    T.extendActiveFlow_of_not_active x j p hp]
  refine sum_congr rfl fun k _ => ?_
  let p := (activePathEquiv T.G T.c (T.requests j)).symm k
  rw [T.extendActiveFlow_of_active x j p.1 p.2, Equiv.apply_symm_apply]

theorem totalThroughput_extendActiveFlow [Finite V] (T : ThroughputMaxInstance V n)
    (x : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ) :
    T.totalThroughput (T.extendActiveFlow x) = T.toPackingProblem.f x := by
  rw [T.totalThroughput_def, toPackingProblem_f, linearPackingObj_apply,
    ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  rw [T.rawReqLoad_extendActiveFlow x j, T.reqLoad_def]

theorem rawEdgeLoad_extendActiveFlow_active [Finite V] (T : ThroughputMaxInstance V n)
    (x : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ)
    (eIdx : Fin (activeEdgeCard T.G T.c)) :
    T.rawEdgeLoad (T.extendActiveFlow x) ((activeEdgeEquiv T.G T.c).symm eIdx).1 =
      T.edgeLoad x eIdx := by
  classical
  rw [T.rawEdgeLoad_def, T.edgeLoad_eq_sum, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  rw [← T.sum_activePath_eq_sum_path_of_zero j
    (fun p => @ite ℝ (T.G.memEdge ((activeEdgeEquiv T.G T.c).symm eIdx).1 p)
      (Classical.propDecidable _) (T.extendActiveFlow x j p) 0)
    (fun p hp => by simp [T.extendActiveFlow_of_not_active x j p hp])]
  refine sum_congr rfl fun k _ => ?_
  let p := (activePathEquiv T.G T.c (T.requests j)).symm k
  have hmem :
      T.G.memEdge ((activeEdgeEquiv T.G T.c).symm eIdx).1 p.1 ↔
        T.memActiveEdge (finSigmaFinEquiv ⟨j, k⟩) eIdx :=
    (T.memActiveEdge_finSigmaFinEquiv j k eIdx).symm
  have hval : T.extendActiveFlow x j p.1 = x (finSigmaFinEquiv ⟨j, k⟩) := by
    rw [T.extendActiveFlow_of_active x j p.1 p.2, Equiv.apply_symm_apply]
  change @ite ℝ (T.G.memEdge ((activeEdgeEquiv T.G T.c).symm eIdx).1 p.1)
      (Classical.propDecidable _) (T.extendActiveFlow x j p.1) 0 =
    if T.memActiveEdge (finSigmaFinEquiv ⟨j, k⟩) eIdx then x (finSigmaFinEquiv ⟨j, k⟩) else 0
  by_cases hm : T.G.memEdge ((activeEdgeEquiv T.G T.c).symm eIdx).1 p.1
  · have hm' : T.memActiveEdge (finSigmaFinEquiv ⟨j, k⟩) eIdx := hmem.mp hm
    simp only [hm, hm', ↓reduceIte, hval]
  · have hm' : ¬ T.memActiveEdge (finSigmaFinEquiv ⟨j, k⟩) eIdx := fun h => hm (hmem.mpr h)
    simp only [hm, hm', ↓reduceIte]

theorem rawEdgeLoad_extendActiveFlow_inactive [Finite V] (T : ThroughputMaxInstance V n)
    (x : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ)
    {e : T.G.Edge} (he : ¬ 0 < T.c e) :
    T.rawEdgeLoad (T.extendActiveFlow x) e = 0 := by
  classical
  rw [T.rawEdgeLoad_def]
  refine sum_eq_zero fun j _ => ?_
  let _ := Fintype.ofFinite (T.G.Path (T.requests j).1 (T.requests j).2)
  refine sum_eq_zero fun p _ => ?_
  by_cases hm : T.G.memEdge e p
  · have hna : ¬ ∀ e', T.G.memEdge e' p → 0 < T.c e' := fun h => he (h e hm)
    simp only [hm, T.extendActiveFlow_of_not_active x j p hna, ↓reduceIte]
  · simp only [hm, ↓reduceIte]

theorem isThroughputVFeasible_extendActiveFlow_iff [Finite V] (T : ThroughputMaxInstance V n)
    (β : ℝ) (x : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ) :
    T.IsThroughputVFeasible β (T.extendActiveFlow x) ↔
      T.toPackingProblem.IsVFeasible β x := by
  rw [T.isThroughputVFeasible_iff, T.isVFeasible_toPackingProblem_iff]
  constructor
  · rintro ⟨hx0, hreq, hedge⟩
    refine ⟨fun col => ?_, fun j => ?_, fun eIdx => ?_⟩
    · let jk := finSigmaFinEquiv.symm col
      let p := (activePathEquiv T.G T.c (T.requests jk.1)).symm jk.2
      have hact := T.extendActiveFlow_of_active x jk.1 p.1 p.2
      have hcol :
          finSigmaFinEquiv ⟨jk.1, activePathEquiv T.G T.c (T.requests jk.1) ⟨p.1, p.2⟩⟩ =
            col := by
        simp [jk, p]
      rw [hcol] at hact
      rw [← hact]
      exact hx0 jk.1 p.1
    · rw [← T.rawReqLoad_extendActiveFlow x j]
      exact hreq j
    · rw [← T.rawEdgeLoad_extendActiveFlow_active x eIdx, T.edgeCap_def eIdx]
      exact hedge ((activeEdgeEquiv T.G T.c).symm eIdx).1
  · rintro ⟨hx0, hreq, hedge⟩
    refine ⟨fun j p => ?_, fun j => ?_, fun e => ?_⟩
    · by_cases hp : ∀ e, T.G.memEdge e p → 0 < T.c e
      · rw [T.extendActiveFlow_of_active x j p hp]
        exact hx0 _
      · rw [T.extendActiveFlow_of_not_active x j p hp]
    · rw [T.rawReqLoad_extendActiveFlow x j]
      exact hreq j
    · by_cases he : 0 < T.c e
      · let eIdx := activeEdgeEquiv T.G T.c ⟨e, he⟩
        have he_eq : ((activeEdgeEquiv T.G T.c).symm eIdx).1 = e := by
          simp [eIdx]
        rw [← he_eq, T.rawEdgeLoad_extendActiveFlow_active x eIdx, ← T.edgeCap_def eIdx]
        exact hedge eIdx
      · have hc0 : T.c e = 0 := le_antisymm (not_lt.mp he) (T.c_nonneg e)
        rw [T.rawEdgeLoad_extendActiveFlow_inactive x he, hc0, mul_zero]

theorem zero_of_isThroughputVFeasible_of_not_active [Finite V] (T : ThroughputMaxInstance V n)
    {β : ℝ} {y : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ}
    (hy : T.IsThroughputVFeasible β y) (j : Fin n)
    (p : T.G.Path (T.requests j).1 (T.requests j).2)
    (hp : ¬ ∀ e, T.G.memEdge e p → 0 < T.c e) :
    y j p = 0 := by
  classical
  push Not at hp
  rcases hp with ⟨e, hmem, hce⟩
  have hc0 : T.c e = 0 := le_antisymm hce (T.c_nonneg e)
  have hedge := hy.rawEdgeLoad_le e
  rw [hc0, mul_zero, T.rawEdgeLoad_def] at hedge
  have hinner_nonneg : ∀ j' : Fin n,
      0 ≤ (let _inst := Fintype.ofFinite (T.G.Path (T.requests j').1 (T.requests j').2);
        ∑ q : T.G.Path (T.requests j').1 (T.requests j').2,
          @ite ℝ (T.G.memEdge e q) (Classical.propDecidable _) (y j' q) 0) := fun j' =>
    let _inst := Fintype.ofFinite (T.G.Path (T.requests j').1 (T.requests j').2)
    sum_nonneg fun q _ => by split_ifs; exacts [hy.nonneg j' q, le_refl 0]
  have h_le_outer :
      (let _inst := Fintype.ofFinite (T.G.Path (T.requests j).1 (T.requests j).2);
        ∑ q : T.G.Path (T.requests j).1 (T.requests j).2,
          @ite ℝ (T.G.memEdge e q) (Classical.propDecidable _) (y j q) 0) ≤
        ∑ j' : Fin n,
          (let _inst := Fintype.ofFinite (T.G.Path (T.requests j').1 (T.requests j').2);
            ∑ q : T.G.Path (T.requests j').1 (T.requests j').2,
              @ite ℝ (T.G.memEdge e q) (Classical.propDecidable _) (y j' q) 0) :=
    single_le_sum (fun j' _ => hinner_nonneg j') (mem_univ j)
  have h_le_inner : y j p ≤
      (let _inst := Fintype.ofFinite (T.G.Path (T.requests j).1 (T.requests j).2);
        ∑ q : T.G.Path (T.requests j).1 (T.requests j).2,
          @ite ℝ (T.G.memEdge e q) (Classical.propDecidable _) (y j q) 0) := by
    let _instP := Fintype.ofFinite (T.G.Path (T.requests j).1 (T.requests j).2)
    have hsingle := single_le_sum
      (f := fun q => @ite ℝ (T.G.memEdge e q) (Classical.propDecidable _) (y j q) 0)
      (fun q _ => by split_ifs; exacts [hy.nonneg j q, le_refl 0]) (mem_univ p)
    simpa only [hmem, ↓reduceIte] using hsingle
  have hy_le0 : y j p ≤ 0 := (h_le_inner.trans h_le_outer).trans hedge
  linarith [hy.nonneg j p]

private theorem extendActiveFlow_restrictActiveFlow_eq [Finite V] (T : ThroughputMaxInstance V n)
    {β : ℝ} {y : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ}
    (hy : T.IsThroughputVFeasible β y) :
    T.extendActiveFlow (T.restrictActiveFlow y) = y := by
  ext j p
  by_cases hp : ∀ e, T.G.memEdge e p → 0 < T.c e
  · rw [T.extendActiveFlow_of_active _ j p hp, T.restrictActiveFlow_finSigmaFinEquiv,
      Equiv.symm_apply_apply]
  · rw [T.extendActiveFlow_of_not_active _ j p hp,
      T.zero_of_isThroughputVFeasible_of_not_active hy j p hp]

theorem restrictActiveFlow_isVFeasible [Finite V] (T : ThroughputMaxInstance V n)
    {β : ℝ} {y : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ}
    (hy : T.IsThroughputVFeasible β y) :
    T.toPackingProblem.IsVFeasible β (T.restrictActiveFlow y) := by
  rw [← T.isThroughputVFeasible_extendActiveFlow_iff]
  rwa [T.extendActiveFlow_restrictActiveFlow_eq hy]

theorem totalThroughput_eq_f_restrictActiveFlow [Finite V] (T : ThroughputMaxInstance V n)
    {β : ℝ} {y : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ}
    (hy : T.IsThroughputVFeasible β y) :
    T.totalThroughput y = T.toPackingProblem.f (T.restrictActiveFlow y) := by
  rw [← T.totalThroughput_extendActiveFlow, T.extendActiveFlow_restrictActiveFlow_eq hy]

theorem rawOpt_eq_toPackingProblem_opt [Finite V] (T : ThroughputMaxInstance V n) :
    T.rawOpt = T.toPackingProblem.opt := by
  rw [T.rawOpt_def, PackingProblem.opt_def]
  refine congrArg sSup (Set.ext fun r => ⟨?_, ?_⟩)
  · rintro ⟨y, hy, rfl⟩
    refine ⟨T.restrictActiveFlow y, ?_,
      (T.totalThroughput_eq_f_restrictActiveFlow hy.to_isThroughputVFeasible).symm⟩
    rw [PackingProblem.mem_feasibleSet_iff, T.toPackingProblem.isFeasible_def]
    exact T.restrictActiveFlow_isVFeasible hy.to_isThroughputVFeasible
  · rintro ⟨x, hx, rfl⟩
    rw [PackingProblem.mem_feasibleSet_iff, T.toPackingProblem.isFeasible_def] at hx
    exact ⟨T.extendActiveFlow x,
      (T.isThroughputFeasible_def _).mpr
        ((T.isThroughputVFeasible_extendActiveFlow_iff 1 x).mpr hx),
      T.totalThroughput_extendActiveFlow x⟩

private theorem bnThroughputRawSol_eq_extendActiveFlow [Finite V] (T : ThroughputMaxInstance V n) :
    T.bnThroughputRawSol = T.extendActiveFlow T.bnThroughputSol :=
  funext fun j => funext fun p => T.bnThroughputRawSol_apply j p

theorem bnThroughputRawSol_isVFeasible [Finite V] (T : ThroughputMaxInstance V n) :
    T.IsThroughputVFeasible (throughputBeta (activeEdgeCard T.G T.c)) T.bnThroughputRawSol := by
  rw [T.bnThroughputRawSol_eq_extendActiveFlow]
  exact (T.isThroughputVFeasible_extendActiveFlow_iff _ _).mpr T.bnThroughputSol_isVFeasible

/-! ### Horizon-Agnostic Request-Prefix Causality -/

/-- Transport a simple `RoutingGraph` path along an equality of endpoint pairs `st₁ = st₂`. -/
@[expose] def pathCast {V : Type*} {G : RoutingGraph V} {st₁ st₂ : V × V}
    (h : st₁ = st₂) (p : G.Path st₁.1 st₁.2) : G.Path st₂.1 st₂.2 :=
  (congrArg Prod.snd h) ▸ (congrArg Prod.fst h) ▸ p

@[simp]
theorem memEdge_pathCast {V : Type*} {G : RoutingGraph V} {st₁ st₂ : V × V}
    (h : st₁ = st₂) (p : G.Path st₁.1 st₁.2) (e : G.Edge) :
    G.memEdge e (pathCast h p) ↔ G.memEdge e p := by
  subst h
  rfl

private theorem activePathEquiv_pathCast_val [Finite V] {G : RoutingGraph V} {c : G.Edge → ℝ}
    {st₁ st₂ : V × V} (h : st₁ = st₂) (p : G.Path st₁.1 st₁.2)
    (hp₁ : ∀ e, G.memEdge e p → 0 < c e)
    (hp₂ : ∀ e, G.memEdge e (pathCast h p) → 0 < c e) :
    (activePathEquiv G c st₁ ⟨p, hp₁⟩).val =
      (activePathEquiv G c st₂ ⟨pathCast h p, hp₂⟩).val := by
  subst h
  rfl

private theorem finSigmaFinEquiv_lt_of_fst_lt {m : ℕ} (r : Fin m → ℕ)
    {j₁ j₂ : Fin m} (hjj : j₁.val < j₂.val) (k₁ : Fin (r j₁)) (k₂ : Fin (r j₂)) :
    (finSigmaFinEquiv ⟨j₁, k₁⟩ : ℕ) < (finSigmaFinEquiv ⟨j₂, k₂⟩ : ℕ) := by
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  have hk₁ : k₁.val < r j₁ := k₁.isLt
  let f : Fin j₂ → ℕ := fun i => r (Fin.castLE j₂.isLt.le i)
  let t₀ : Fin j₂ := ⟨j₁.val, hjj⟩
  let emb : Fin j₁ ↪ Fin j₂ :=
    ⟨fun a => ⟨a.val, Nat.lt_trans a.isLt hjj⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  have hmap : (∑ i : Fin j₁, r (Fin.castLE j₁.isLt.le i)) =
      ∑ i ∈ (univ : Finset (Fin j₁)).map emb, f i := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun a _ => congrArg r (Fin.ext rfl)
  have hsub : (univ : Finset (Fin j₁)).map emb ⊆ univ.erase t₀ := by
    intro x hx
    rcases mem_map.mp hx with ⟨a, _, rfl⟩
    exact mem_erase.mpr ⟨Fin.ne_of_val_ne (Nat.ne_of_lt a.isLt), mem_univ _⟩
  have hsum_le : ∑ i ∈ (univ : Finset (Fin j₁)).map emb, f i ≤ ∑ i ∈ univ.erase t₀, f i :=
    Finset.sum_le_sum_of_subset hsub
  have hsplit := Finset.add_sum_erase univ f (mem_univ t₀)
  have hft₀ : f t₀ = r j₁ := rfl
  calc
    (∑ i : Fin j₁, r (Fin.castLE j₁.isLt.le i)) + k₁.val
      < (∑ i : Fin j₁, r (Fin.castLE j₁.isLt.le i)) + r j₁ := Nat.add_lt_add_left hk₁ _
    _ = (∑ i ∈ (univ : Finset (Fin j₁)).map emb, f i) + f t₀ := congrArg₂ (· + ·) hmap hft₀.symm
    _ ≤ (∑ i ∈ univ.erase t₀, f i) + f t₀ := Nat.add_le_add_right hsum_le (f t₀)
    _ = ∑ i : Fin j₂, f i := by rw [add_comm, hsplit]
    _ ≤ (∑ i : Fin j₂, f i) + k₂.val := Nat.le_add_right _ _

private theorem finSigmaFinEquiv_symm_prefix_eq {n₁ n₂ : ℕ}
    {r₁ : Fin n₁ → ℕ} {r₂ : Fin n₂ → ℕ} {J : ℕ} (hJ₁ : J < n₁) (hJ₂ : J < n₂)
    (hr : ∀ t (ht₁ : t < n₁) (ht₂ : t < n₂), t ≤ J → r₁ ⟨t, ht₁⟩ = r₂ ⟨t, ht₂⟩)
    {k : ℕ} (hk₁ : k < r₁ ⟨J, hJ₁⟩)
    (p₁ : (j : Fin n₁) × Fin (r₁ j))
    (hp₁ : (finSigmaFinEquiv p₁ : ℕ) ≤ (finSigmaFinEquiv ⟨⟨J, hJ₁⟩, ⟨k, hk₁⟩⟩ : ℕ)) :
    p₁.1.val ≤ J ∧
      ∃ p₂ : (j : Fin n₂) × Fin (r₂ j),
        p₂.1.val = p₁.1.val ∧ p₂.2.val = p₁.2.val ∧
        (finSigmaFinEquiv p₂ : ℕ) = (finSigmaFinEquiv p₁ : ℕ) := by
  have hj_le : p₁.1.val ≤ J := by
    by_contra hlt
    have hgt : J < p₁.1.val := Nat.lt_of_not_ge hlt
    have hlt_eq := finSigmaFinEquiv_lt_of_fst_lt r₁ (j₁ := ⟨J, hJ₁⟩) (j₂ := p₁.1)
      hgt ⟨k, hk₁⟩ p₁.2
    exact Nat.not_le_of_gt hlt_eq hp₁
  have hj_lt₂ : p₁.1.val < n₂ := Nat.lt_of_le_of_lt hj_le hJ₂
  have hrp : r₁ p₁.1 = r₂ ⟨p₁.1.val, hj_lt₂⟩ := by
    have h := hr p₁.1.val p₁.1.isLt hj_lt₂ hj_le
    simpa only [Fin.eta] using h
  let p₂ : (j : Fin n₂) × Fin (r₂ j) := ⟨⟨p₁.1.val, hj_lt₂⟩, ⟨p₁.2.val, hrp ▸ p₁.2.isLt⟩⟩
  refine ⟨hj_le, p₂, rfl, rfl, ?_⟩
  rw [finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
  have hsum : (∑ i : Fin p₂.1, r₂ (Fin.castLE p₂.1.isLt.le i)) =
      ∑ i : Fin p₁.1, r₁ (Fin.castLE p₁.1.isLt.le i) := by
    refine sum_bij (fun i _ => ⟨i.val, i.isLt⟩) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · exact fun _ _ _ _ h => Fin.ext (Fin.mk.inj h)
    · exact fun b _ => ⟨⟨b.val, b.isLt⟩, mem_univ _, Fin.ext rfl⟩
    · intro i _
      have hi_le : i.val ≤ J := (Nat.lt_of_lt_of_le i.isLt hj_le).le
      exact (hr i.val (Nat.lt_trans i.isLt p₁.1.isLt) (Nat.lt_trans i.isLt hj_lt₂) hi_le).symm
  exact congrArg (· + p₁.2.val) hsum

private theorem memEdge_activePath_congr [Finite V] {G : RoutingGraph V} {c : G.Edge → ℝ}
    {st₁ st₂ : V × V} (hst : st₁ = st₂)
    {k₁ : Fin (activePathCard G c st₁)} {k₂ : Fin (activePathCard G c st₂)}
    (hk : k₁.val = k₂.val) (e : G.Edge) :
    G.memEdge e ((activePathEquiv G c st₁).symm k₁).1 ↔
      G.memEdge e ((activePathEquiv G c st₂).symm k₂).1 := by
  subst hst
  have hkeq : k₁ = k₂ := Fin.ext hk
  subst hkeq
  rfl

private theorem memActiveEdge_eq_of_req_eq [Finite V] {G : RoutingGraph V} {c : G.Edge → ℝ}
    {hc : ∀ e, 0 ≤ c e} {n₁ n₂ : ℕ} {req₁ : Fin n₁ → V × V} {req₂ : Fin n₂ → V × V}
    {j₁ : Fin n₁} {j₂ : Fin n₂} (hreq : req₁ j₁ = req₂ j₂)
    {k₁ : Fin (activePathCard G c (req₁ j₁))} {k₂ : Fin (activePathCard G c (req₂ j₂))}
    (hk : k₁.val = k₂.val) (eIdx : Fin (activeEdgeCard G c)) :
    let T₁ : ThroughputMaxInstance V n₁ := ⟨G, c, hc, req₁⟩
    let T₂ : ThroughputMaxInstance V n₂ := ⟨G, c, hc, req₂⟩
    T₁.memActiveEdge (finSigmaFinEquiv ⟨j₁, k₁⟩) eIdx ↔
      T₂.memActiveEdge (finSigmaFinEquiv ⟨j₂, k₂⟩) eIdx := by
  intro T₁ T₂
  rw [T₁.memActiveEdge_finSigmaFinEquiv j₁ k₁ eIdx,
    T₂.memActiveEdge_finSigmaFinEquiv j₂ k₂ eIdx]
  exact memEdge_activePath_congr hreq hk ((activeEdgeEquiv G c).symm eIdx).1

private theorem memActiveEdge_eq_of_symm_eq [Finite V] {G : RoutingGraph V} {c : G.Edge → ℝ}
    {hc : ∀ e, 0 ≤ c e} {n₁ n₂ : ℕ} {req₁ : Fin n₁ → V × V} {req₂ : Fin n₂ → V × V}
    (c₁ : Fin (∑ j : Fin n₁, activePathCard G c (req₁ j)))
    (c₂ : Fin (∑ j : Fin n₂, activePathCard G c (req₂ j)))
    (hreq : req₁ (finSigmaFinEquiv.symm c₁).1 = req₂ (finSigmaFinEquiv.symm c₂).1)
    (hk : (finSigmaFinEquiv.symm c₁).2.val = (finSigmaFinEquiv.symm c₂).2.val)
    (eIdx : Fin (activeEdgeCard G c)) :
    ({ G := G, c := c, c_nonneg := hc, requests := req₁ } :
        ThroughputMaxInstance V n₁).memActiveEdge c₁ eIdx ↔
      ({ G := G, c := c, c_nonneg := hc, requests := req₂ } :
        ThroughputMaxInstance V n₂).memActiveEdge c₂ eIdx := by
  have hc₁ : c₁ = finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm c₁).1, (finSigmaFinEquiv.symm c₁).2⟩ :=
    (Equiv.apply_symm_apply finSigmaFinEquiv c₁).symm
  have hc₂ : c₂ = finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm c₂).1, (finSigmaFinEquiv.symm c₂).2⟩ :=
    (Equiv.apply_symm_apply finSigmaFinEquiv c₂).symm
  conv_lhs => rw [hc₁]
  conv_rhs => rw [hc₂]
  exact memActiveEdge_eq_of_req_eq hreq hk eIdx

private theorem dite_choose_congr {R₁ R₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hR : R₁ = R₂) (hg : g₁ = g₂)
    (hp₁ : ∀ _h₁ : 0 < R₁ ∧ g₁ 0 < 1, ¬ g₁ R₁ ≤ 1 → ∃ t, (0 ≤ t ∧ t ≤ R₁) ∧ g₁ t = 1)
    (hp₂ : ∀ _h₂ : 0 < R₂ ∧ g₂ 0 < 1, ¬ g₂ R₂ ≤ 1 → ∃ t, (0 ≤ t ∧ t ≤ R₂) ∧ g₂ t = 1) :
    (have := Classical.propDecidable;
      if h : 0 < R₁ ∧ g₁ 0 < 1 then
        if _hR : g₁ R₁ ≤ 1 then R₁ else Classical.choose (hp₁ h _hR)
      else 0) =
    (have := Classical.propDecidable;
      if h : 0 < R₂ ∧ g₂ 0 < 1 then
        if _hR : g₂ R₂ ≤ 1 then R₂ else Classical.choose (hp₂ h _hR)
      else 0) := by
  subst hR; subst hg; rfl

private theorem bnPrefixSol_stable [Finite V] (T : ThroughputMaxInstance V n)
    (c : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)))
    {s : ℕ} (hs : c.val < s) : T.bnPrefixSol s c = T.bnPrefixSol (c.val + 1) c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hs)
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ]
    by_cases hlt : c.val + 1 + d < ∑ j : Fin n, activePathCard T.G T.c (T.requests j)
    · rw [T.bnPrefixSol_succ_of_lt hlt]
      have hne : c ≠ ⟨c.val + 1 + d, hlt⟩ := fun h => by
        have hval := congrArg Fin.val h
        dsimp at hval
        omega
      rw [Function.update_of_ne hne]
      exact ih (by omega)
    · rw [T.bnPrefixSol_succ_of_not_lt hlt]
      exact ih (by omega)

end ThroughputMaxInstance

open ThroughputMaxInstance

/-- Horizon-agnostic request-prefix causality of `bnThroughputRawSol`: on a fixed network `(G, c)`,
the online Buchbinder–Naor routing decision for request `J` along path `p` depends only on the
arriving requests `0, ..., J`, independently of future requests `> J` or the unknown horizon. -/
theorem bnThroughputSol_horizon_eq_of_req_prefix_eq {V : Type*} [Finite V] {n₁ n₂ : ℕ}
    {G : RoutingGraph V} {c : G.Edge → ℝ} (hc : ∀ e, 0 ≤ c e)
    {req₁ : Fin n₁ → V × V} {req₂ : Fin n₂ → V × V}
    {J : ℕ} (hJ₁ : J < n₁) (hJ₂ : J < n₂)
    (hreq : ∀ t (ht₁ : t < n₁) (ht₂ : t < n₂), t ≤ J → req₁ ⟨t, ht₁⟩ = req₂ ⟨t, ht₂⟩)
    (p : G.Path (req₁ ⟨J, hJ₁⟩).1 (req₁ ⟨J, hJ₁⟩).2) :
    let T₁ : ThroughputMaxInstance V n₁ := ⟨G, c, hc, req₁⟩
    let T₂ : ThroughputMaxInstance V n₂ := ⟨G, c, hc, req₂⟩
    T₁.bnThroughputRawSol ⟨J, hJ₁⟩ p =
      T₂.bnThroughputRawSol ⟨J, hJ₂⟩ (pathCast (hreq J hJ₁ hJ₂ le_rfl) p) := by
  classical
  intro T₁ T₂
  have hJeq : req₁ ⟨J, hJ₁⟩ = req₂ ⟨J, hJ₂⟩ := hreq J hJ₁ hJ₂ le_rfl
  by_cases hact : ∀ e, G.memEdge e p → 0 < c e
  · have hact₂ : ∀ e, G.memEdge e (pathCast hJeq p) → 0 < c e := fun e he =>
      hact e ((memEdge_pathCast hJeq p e).mp he)
    have hr : ∀ t (ht₁ : t < n₁) (ht₂ : t < n₂), t ≤ J →
        activePathCard G c (req₁ ⟨t, ht₁⟩) = activePathCard G c (req₂ ⟨t, ht₂⟩) := by
      intro t ht₁ ht₂ htle; rw [hreq t ht₁ ht₂ htle]
    let k₁ : Fin (activePathCard G c (req₁ ⟨J, hJ₁⟩)) :=
      activePathEquiv G c (req₁ ⟨J, hJ₁⟩) ⟨p, hact⟩
    let k₂ : Fin (activePathCard G c (req₂ ⟨J, hJ₂⟩)) :=
      activePathEquiv G c (req₂ ⟨J, hJ₂⟩) ⟨pathCast hJeq p, hact₂⟩
    have hk_eq : k₁.val = k₂.val :=
      activePathEquiv_pathCast_val hJeq p hact hact₂
    let col₁ : Fin (∑ j : Fin n₁, activePathCard G c (req₁ j)) :=
      finSigmaFinEquiv ⟨⟨J, hJ₁⟩, k₁⟩
    let col₂ : Fin (∑ j : Fin n₂, activePathCard G c (req₂ j)) :=
      finSigmaFinEquiv ⟨⟨J, hJ₂⟩, k₂⟩
    have hcol_eq : col₁.val = col₂.val := by
      have ⟨_, q₂, hq1, hq2, hqeq⟩ :=
        finSigmaFinEquiv_symm_prefix_eq
          (r₁ := fun t => activePathCard G c (req₁ t))
          (r₂ := fun t => activePathCard G c (req₂ t))
          hJ₁ hJ₂ hr k₁.isLt (⟨⟨J, hJ₁⟩, k₁⟩ : (j : Fin n₁) × Fin (activePathCard G c (req₁ j)))
          (le_refl _)
      have hqp : q₂ = (⟨⟨J, hJ₂⟩, k₂⟩ : (j : Fin n₂) × Fin (activePathCard G c (req₂ j))) := by
        rcases q₂ with ⟨j₂, k2'⟩
        have hj : j₂ = ⟨J, hJ₂⟩ := Fin.ext hq1
        subst hj
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (hq2.trans hk_eq)))
      rw [← hqeq, hqp]
    have hpref : ∀ sStep ≤ col₁.val + 1,
        ∀ (c₁ : Fin (∑ j : Fin n₁, activePathCard G c (req₁ j)))
          (c₂ : Fin (∑ j : Fin n₂, activePathCard G c (req₂ j))),
          c₁.val = c₂.val → T₁.bnPrefixSol sStep c₁ = T₂.bnPrefixSol sStep c₂ := by
      intro sStep
      induction sStep with
      | zero =>
        intro _ c₁ c₂ _
        rw [T₁.bnPrefixSol_zero, T₂.bnPrefixSol_zero]
        rfl
      | succ sStep ih =>
        intro hs_le c₁ c₂ hc_eq
        have hs_le_col₁ : sStep ≤ col₁.val := Nat.le_of_lt_succ hs_le
        have hs_lt₁ : sStep < ∑ j : Fin n₁, activePathCard G c (req₁ j) :=
          Nat.lt_of_le_of_lt hs_le_col₁ col₁.isLt
        have hs_lt₂ : sStep < ∑ j : Fin n₂, activePathCard G c (req₂ j) :=
          Nat.lt_of_le_of_lt (hs_le_col₁.trans_eq hcol_eq) col₂.isLt
        have ih' := ih (Nat.le_of_succ_le hs_le)
        rw [T₁.bnPrefixSol_succ_of_lt hs_lt₁, T₂.bnPrefixSol_succ_of_lt hs_lt₂]
        let sc₁ : Fin (∑ j : Fin n₁, activePathCard G c (req₁ j)) := ⟨sStep, hs_lt₁⟩
        let sc₂ : Fin (∑ j : Fin n₂, activePathCard G c (req₂ j)) := ⟨sStep, hs_lt₂⟩
        have hsc_le : (finSigmaFinEquiv (finSigmaFinEquiv.symm sc₁) : ℕ) ≤ col₁.val := by
          rw [Equiv.apply_symm_apply]; exact hs_le_col₁
        have ⟨hj_le_sc, p₂, hp2j, hp2k, hp2eq⟩ :=
          finSigmaFinEquiv_symm_prefix_eq
            (r₁ := fun t => activePathCard G c (req₁ t))
            (r₂ := fun t => activePathCard G c (req₂ t))
            hJ₁ hJ₂ hr k₁.isLt (finSigmaFinEquiv.symm sc₁) hsc_le
        have hsc2_eq : finSigmaFinEquiv.symm sc₂ = p₂ := by
          apply finSigmaFinEquiv.injective; apply Fin.ext
          rw [Equiv.apply_symm_apply] at hp2eq ⊢; exact hp2eq.symm
        have hp_j_eq :
            (finSigmaFinEquiv.symm sc₂).1.val = (finSigmaFinEquiv.symm sc₁).1.val := by
          rw [hsc2_eq]; exact hp2j
        have hp_k_eq :
            (finSigmaFinEquiv.symm sc₂).2.val = (finSigmaFinEquiv.symm sc₁).2.val := by
          rw [hsc2_eq]; exact hp2k
        have hsc_req :
            req₁ (finSigmaFinEquiv.symm sc₁).1 = req₂ (finSigmaFinEquiv.symm sc₂).1 := by
          have h := hreq (finSigmaFinEquiv.symm sc₁).1.val (finSigmaFinEquiv.symm sc₁).1.isLt
            (Nat.lt_of_le_of_lt hj_le_sc hJ₂) hj_le_sc
          have hmk1 : (⟨(finSigmaFinEquiv.symm sc₁).1.val,
            (finSigmaFinEquiv.symm sc₁).1.isLt⟩ : Fin n₁) = (finSigmaFinEquiv.symm sc₁).1 :=
            Fin.ext rfl
          have hmk2 : (⟨(finSigmaFinEquiv.symm sc₁).1.val,
            Nat.lt_of_le_of_lt hj_le_sc hJ₂⟩ : Fin n₂) = (finSigmaFinEquiv.symm sc₂).1 :=
            Fin.ext hp_j_eq.symm
          rwa [hmk1, hmk2] at h
        have hzero₁ := (T₁.bnPrefixSol_invariant sStep).1
        have hzero₂ := (T₂.bnPrefixSol_invariant sStep).1
        have hcol_prefix_match :
            ∀ (a₁ : Fin (∑ j : Fin n₁, activePathCard G c (req₁ j))), a₁.val < sStep →
              ∃ a₂ : Fin (∑ j : Fin n₂, activePathCard G c (req₂ j)),
                a₂.val = a₁.val ∧ a₂.val < sStep ∧
                (finSigmaFinEquiv.symm a₁).1.val ≤ J ∧
                (finSigmaFinEquiv.symm a₂).1.val = (finSigmaFinEquiv.symm a₁).1.val ∧
                (finSigmaFinEquiv.symm a₂).2.val = (finSigmaFinEquiv.symm a₁).2.val ∧
                req₁ (finSigmaFinEquiv.symm a₁).1 = req₂ (finSigmaFinEquiv.symm a₂).1 ∧
                T₁.bnPrefixSol sStep a₁ = T₂.bnPrefixSol sStep a₂ := by
          intro a₁ ha₁
          have ha_le : (finSigmaFinEquiv (finSigmaFinEquiv.symm a₁) : ℕ) ≤ col₁.val := by
            rw [Equiv.apply_symm_apply]; exact Nat.le_trans ha₁.le hs_le_col₁
          have ⟨hja, q₂, hqj, hqk, hqeq⟩ :=
            finSigmaFinEquiv_symm_prefix_eq
              (r₁ := fun t => activePathCard G c (req₁ t))
              (r₂ := fun t => activePathCard G c (req₂ t))
              hJ₁ hJ₂ hr k₁.isLt (finSigmaFinEquiv.symm a₁) ha_le
          let a₂ : Fin (∑ j : Fin n₂, activePathCard G c (req₂ j)) :=
            ⟨a₁.val, Nat.lt_trans ha₁ hs_lt₂⟩
          have ha2_eq : finSigmaFinEquiv.symm a₂ = q₂ := by
            apply finSigmaFinEquiv.injective; apply Fin.ext
            rw [Equiv.apply_symm_apply] at hqeq ⊢; exact hqeq.symm
          have ha_j_eq : (finSigmaFinEquiv.symm a₂).1.val = (finSigmaFinEquiv.symm a₁).1.val := by
            rw [ha2_eq]; exact hqj
          have ha_k_eq : (finSigmaFinEquiv.symm a₂).2.val = (finSigmaFinEquiv.symm a₁).2.val := by
            rw [ha2_eq]; exact hqk
          have ha_req :
              req₁ (finSigmaFinEquiv.symm a₁).1 = req₂ (finSigmaFinEquiv.symm a₂).1 := by
            have h := hreq (finSigmaFinEquiv.symm a₁).1.val (finSigmaFinEquiv.symm a₁).1.isLt
              (Nat.lt_of_le_of_lt hja hJ₂) hja
            have hmk1 : (⟨(finSigmaFinEquiv.symm a₁).1.val,
              (finSigmaFinEquiv.symm a₁).1.isLt⟩ : Fin n₁) = (finSigmaFinEquiv.symm a₁).1 :=
              Fin.ext rfl
            have hmk2 : (⟨(finSigmaFinEquiv.symm a₁).1.val,
              Nat.lt_of_le_of_lt hja hJ₂⟩ : Fin n₂) = (finSigmaFinEquiv.symm a₂).1 :=
              Fin.ext ha_j_eq.symm
            rwa [hmk1, hmk2] at h
          exact ⟨a₂, rfl, ha₁, hja, ha_j_eq, ha_k_eq, ha_req, ih' a₁ a₂ rfl⟩
        have hreq_eq :
            T₁.reqLoad (T₁.bnPrefixSol sStep) (finSigmaFinEquiv.symm sc₁).1 =
              T₂.reqLoad (T₂.bnPrefixSol sStep) (finSigmaFinEquiv.symm sc₂).1 := by
          rw [T₁.reqLoad_eq_sum_univ, T₂.reqLoad_eq_sum_univ]
          conv_lhs =>
            rw [← sum_filter_add_sum_filter_not univ (fun a : Fin _ => a.val < sStep)]
          conv_rhs =>
            rw [← sum_filter_add_sum_filter_not univ (fun a : Fin _ => a.val < sStep)]
          have hz1 : (∑ a ∈ univ.filter (fun a : Fin _ => ¬ a.val < sStep),
              if (finSigmaFinEquiv.symm a).1 = (finSigmaFinEquiv.symm sc₁).1 then
                T₁.bnPrefixSol sStep a else 0) = 0 := by
            refine sum_eq_zero fun a ha => ?_
            rw [hzero₁ a (Nat.le_of_not_lt (mem_filter.mp ha).2), ite_self]
          have hz2 : (∑ a ∈ univ.filter (fun a : Fin _ => ¬ a.val < sStep),
              if (finSigmaFinEquiv.symm a).1 = (finSigmaFinEquiv.symm sc₂).1 then
                T₂.bnPrefixSol sStep a else 0) = 0 := by
            refine sum_eq_zero fun a ha => ?_
            rw [hzero₂ a (Nat.le_of_not_lt (mem_filter.mp ha).2), ite_self]
          rw [hz1, hz2, add_zero, add_zero]
          refine sum_bij (fun a₁ ha₁ =>
              ⟨a₁.val, Nat.lt_trans (mem_filter.mp ha₁).2 hs_lt₂⟩) ?_ ?_ ?_ ?_
          · intro a₁ ha₁; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha₁).2⟩
          · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
          · intro a₂ ha₂
            have ha₂' := (mem_filter.mp ha₂).2
            exact ⟨⟨a₂.val, Nat.lt_trans ha₂' hs_lt₁⟩,
              mem_filter.mpr ⟨mem_univ _, ha₂'⟩, Fin.ext rfl⟩
          · intro a₁ ha₁
            obtain ⟨a₂, ha2_val, _, _, haj, _, _, hx⟩ :=
              hcol_prefix_match a₁ (mem_filter.mp ha₁).2
            have ha₂_eq : a₂ = ⟨a₁.val, Nat.lt_trans (mem_filter.mp ha₁).2 hs_lt₂⟩ :=
              Fin.ext ha2_val
            have heq_iff :
                ((finSigmaFinEquiv.symm a₁).1 = (finSigmaFinEquiv.symm sc₁).1) ↔
                  ((finSigmaFinEquiv.symm a₂).1 = (finSigmaFinEquiv.symm sc₂).1) := by
              simp only [Fin.ext_iff, haj, hp_j_eq]
            change (if (finSigmaFinEquiv.symm a₁).1 = (finSigmaFinEquiv.symm sc₁).1 then
                T₁.bnPrefixSol sStep a₁ else 0) =
              if (finSigmaFinEquiv.symm ⟨a₁.val, _⟩).1 = (finSigmaFinEquiv.symm sc₂).1 then
                T₂.bnPrefixSol sStep ⟨a₁.val, _⟩ else 0
            rw [← ha₂_eq]
            simp only [heq_iff, hx]
        have hedge_eq : ∀ eIdx : Fin (activeEdgeCard G c),
            T₁.edgeLoad (T₁.bnPrefixSol sStep) eIdx =
              T₂.edgeLoad (T₂.bnPrefixSol sStep) eIdx := by
          intro eIdx
          rw [T₁.edgeLoad_eq_sum, T₂.edgeLoad_eq_sum]
          conv_lhs =>
            rw [← sum_filter_add_sum_filter_not univ (fun a : Fin _ => a.val < sStep)]
          conv_rhs =>
            rw [← sum_filter_add_sum_filter_not univ (fun a : Fin _ => a.val < sStep)]
          have hz1 : (∑ a ∈ univ.filter (fun a : Fin _ => ¬ a.val < sStep),
              if T₁.memActiveEdge a eIdx then T₁.bnPrefixSol sStep a else 0) = 0 := by
            refine sum_eq_zero fun a ha => ?_
            rw [hzero₁ a (Nat.le_of_not_lt (mem_filter.mp ha).2), ite_self]
          have hz2 : (∑ a ∈ univ.filter (fun a : Fin _ => ¬ a.val < sStep),
              if T₂.memActiveEdge a eIdx then T₂.bnPrefixSol sStep a else 0) = 0 := by
            refine sum_eq_zero fun a ha => ?_
            rw [hzero₂ a (Nat.le_of_not_lt (mem_filter.mp ha).2), ite_self]
          rw [hz1, hz2, add_zero, add_zero]
          refine sum_bij (fun a₁ ha₁ =>
              ⟨a₁.val, Nat.lt_trans (mem_filter.mp ha₁).2 hs_lt₂⟩) ?_ ?_ ?_ ?_
          · intro a₁ ha₁; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha₁).2⟩
          · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
          · intro a₂ ha₂
            have ha₂' := (mem_filter.mp ha₂).2
            exact ⟨⟨a₂.val, Nat.lt_trans ha₂' hs_lt₁⟩,
              mem_filter.mpr ⟨mem_univ _, ha₂'⟩, Fin.ext rfl⟩
          · intro a₁ ha₁
            obtain ⟨a₂, ha2_val, _, _, _, hak, hareq, hx⟩ :=
              hcol_prefix_match a₁ (mem_filter.mp ha₁).2
            have ha₂_eq : a₂ = ⟨a₁.val, Nat.lt_trans (mem_filter.mp ha₁).2 hs_lt₂⟩ :=
              Fin.ext ha2_val
            have hmem : T₁.memActiveEdge a₁ eIdx ↔ T₂.memActiveEdge a₂ eIdx :=
              memActiveEdge_eq_of_symm_eq (hc := hc) a₁ a₂ hareq hak.symm eIdx
            change (if T₁.memActiveEdge a₁ eIdx then T₁.bnPrefixSol sStep a₁ else 0) =
              if T₂.memActiveEdge ⟨a₁.val, _⟩ eIdx then
                T₂.bnPrefixSol sStep ⟨a₁.val, _⟩ else 0
            rw [← ha₂_eq]
            simp only [hmem, hx]
        have hcost_eq : ∀ u : ℝ,
            T₁.throughputPathDualCost (T₁.edgeLoad (T₁.bnPrefixSol sStep)) sc₁ u =
              T₂.throughputPathDualCost (T₂.edgeLoad (T₂.bnPrefixSol sStep)) sc₂ u := by
          intro u
          rw [T₁.throughputPathDualCost_eq_sum, T₂.throughputPathDualCost_eq_sum]
          refine sum_bij (fun eIdx _ => eIdx) (fun eIdx he => ?_) (fun _ _ _ _ h => h)
            (fun eIdx he => ⟨eIdx, ?_, rfl⟩) (fun eIdx _ => ?_)
          · exact mem_filter.mpr ⟨mem_univ _,
              (memActiveEdge_eq_of_symm_eq (hc := hc) sc₁ sc₂ hsc_req hp_k_eq.symm eIdx).mp
                (mem_filter.mp he).2⟩
          · exact mem_filter.mpr ⟨mem_univ _,
              (memActiveEdge_eq_of_symm_eq (hc := hc) sc₁ sc₂ hsc_req hp_k_eq.symm eIdx).mpr
                (mem_filter.mp he).2⟩
          · have hL := hedge_eq eIdx
            rw [hL, edgeCap_congr_req req₁ req₂ eIdx, throughputEdgeDual_congr_req req₁ req₂ eIdx]
        have hstep_alloc :
            T₁.bnStepAlloc (T₁.bnPrefixSol sStep) sc₁ =
              T₂.bnStepAlloc (T₂.bnPrefixSol sStep) sc₂ := by
          rw [T₁.bnStepAlloc_def, T₂.bnStepAlloc_def]
          have hR_eq :
              1 - T₁.reqLoad (T₁.bnPrefixSol sStep) (finSigmaFinEquiv.symm sc₁).1 =
                1 - T₂.reqLoad (T₂.bnPrefixSol sStep) (finSigmaFinEquiv.symm sc₂).1 :=
            congrArg (1 - ·) hreq_eq
          have hg_eq :
              T₁.throughputPathDualCost (T₁.edgeLoad (T₁.bnPrefixSol sStep)) sc₁ =
                T₂.throughputPathDualCost (T₂.edgeLoad (T₂.bnPrefixSol sStep)) sc₂ :=
            funext hcost_eq
          exact dite_choose_congr hR_eq hg_eq
            (fun h hR => T₁.exists_throughputPathDualCost_eq_one
              (T₁.edgeLoad (T₁.bnPrefixSol sStep)) sc₁ (le_of_lt h.1) (le_of_lt h.2)
              (le_of_not_ge hR))
            (fun h hR => T₂.exists_throughputPathDualCost_eq_one
              (T₂.edgeLoad (T₂.bnPrefixSol sStep)) sc₂ (le_of_lt h.1) (le_of_lt h.2)
              (le_of_not_ge hR))
        by_cases hc_hit : c₁ = sc₁
        · have hc_hit2 : c₂ = sc₂ := Fin.ext (by rw [← hc_eq, hc_hit])
          rw [hc_hit, hc_hit2, Function.update_self, Function.update_self, hstep_alloc]
        · have hc_ne2 : c₂ ≠ sc₂ := fun h => hc_hit (Fin.ext (by rw [hc_eq, h]))
          rw [Function.update_of_ne hc_hit, Function.update_of_ne hc_ne2]
          exact ih' c₁ c₂ hc_eq
    have hbn_eq : T₁.bnThroughputSol col₁ = T₂.bnThroughputSol col₂ := by
      rw [T₁.bnThroughputSol_def, T₂.bnThroughputSol_def]
      rw [T₁.bnPrefixSol_stable col₁ col₁.isLt, T₂.bnPrefixSol_stable col₂ col₂.isLt, ← hcol_eq]
      exact hpref (col₁.val + 1) (le_refl _) col₁ col₂ hcol_eq
    rw [T₁.bnThroughputRawSol_apply, T₂.bnThroughputRawSol_apply,
      T₁.extendActiveFlow_of_active _ _ _ hact, T₂.extendActiveFlow_of_active _ _ _ hact₂]
    exact hbn_eq
  · have hnot₂ : ¬ ∀ e, G.memEdge e (pathCast hJeq p) → 0 < c e := fun h =>
      hact fun e he => h e ((memEdge_pathCast hJeq p e).mpr he)
    rw [T₁.bnThroughputRawSol_apply, T₂.bnThroughputRawSol_apply,
      T₁.extendActiveFlow_of_not_active _ _ _ hact, T₂.extendActiveFlow_of_not_active _ _ _ hnot₂]

/-- Request-level horizon-agnostic causality of the switching algorithm on `ThroughputMaxInstance`:
for two request sequences on a fixed network `(G, c)` sharing the prefix `requests 0, ..., J`,
if the online subroutine vectors `xO₁, xO₂` agree at `(J, p)` and the advice vectors `x'₁, x'₂`
agree on all columns up to `(J, p)`, then the switching flow allocation on path `p` of request `J`
agrees independently of future requests or total horizons `n₁, n₂`. -/
theorem throughput_switchingSol_horizon_eq_of_req_prefix_eq {V : Type*} [Finite V] {n₁ n₂ : ℕ}
    {G : RoutingGraph V} {c : G.Edge → ℝ} (hc : ∀ e, 0 ≤ c e) {β : ℝ} (hβ : 0 ≤ β)
    {req₁ : Fin n₁ → V × V} {req₂ : Fin n₂ → V × V}
    {J : ℕ} (hJ₁ : J < n₁) (hJ₂ : J < n₂)
    (hreq : ∀ t (ht₁ : t < n₁) (ht₂ : t < n₂), t ≤ J → req₁ ⟨t, ht₁⟩ = req₂ ⟨t, ht₂⟩)
    (p : G.Path (req₁ ⟨J, hJ₁⟩).1 (req₁ ⟨J, hJ₁⟩).2)
    {xO₁ : Fin (∑ j : Fin n₁, activePathCard G c (req₁ j)) → ℝ}
    {xO₂ : Fin (∑ j : Fin n₂, activePathCard G c (req₂ j)) → ℝ}
    {x'₁ : Fin (∑ j : Fin n₁, activePathCard G c (req₁ j)) → ℝ}
    {x'₂ : Fin (∑ j : Fin n₂, activePathCard G c (req₂ j)) → ℝ}
    (hxO : ∀ (hp₁ : ∀ e, G.memEdge e p → 0 < c e)
        (hp₂ : ∀ e, G.memEdge e (pathCast (hreq J hJ₁ hJ₂ le_rfl) p) → 0 < c e),
      xO₁ (finSigmaFinEquiv (⟨⟨J, hJ₁⟩, activePathEquiv G c (req₁ ⟨J, hJ₁⟩) ⟨p, hp₁⟩⟩ :
          (j : Fin n₁) × Fin (activePathCard G c (req₁ j)))) =
        xO₂ (finSigmaFinEquiv (⟨⟨J, hJ₂⟩, activePathEquiv G c (req₂ ⟨J, hJ₂⟩)
            ⟨pathCast (hreq J hJ₁ hJ₂ le_rfl) p, hp₂⟩⟩ :
          (j : Fin n₂) × Fin (activePathCard G c (req₂ j)))))
    (hx' : ∀ c₁ c₂, c₁.val = c₂.val →
      (∀ hp₁ : ∀ e, G.memEdge e p → 0 < c e,
        c₁.val ≤ (finSigmaFinEquiv (⟨⟨J, hJ₁⟩,
            activePathEquiv G c (req₁ ⟨J, hJ₁⟩) ⟨p, hp₁⟩⟩ :
          (j : Fin n₁) × Fin (activePathCard G c (req₁ j))) : ℕ)) →
      x'₁ c₁ = x'₂ c₂) :
    let T₁ : ThroughputMaxInstance V n₁ := ⟨G, c, hc, req₁⟩
    let T₂ : ThroughputMaxInstance V n₂ := ⟨G, c, hc, req₂⟩
    T₁.extendActiveFlow (T₁.toPackingProblem.switchingSol β xO₁ x'₁) ⟨J, hJ₁⟩ p =
      T₂.extendActiveFlow (T₂.toPackingProblem.switchingSol β xO₂ x'₂) ⟨J, hJ₂⟩
        (pathCast (hreq J hJ₁ hJ₂ le_rfl) p) := by
  classical
  intro T₁ T₂
  have hJeq : req₁ ⟨J, hJ₁⟩ = req₂ ⟨J, hJ₂⟩ := hreq J hJ₁ hJ₂ le_rfl
  by_cases hact : ∀ e, G.memEdge e p → 0 < c e
  · have hact₂ : ∀ e, G.memEdge e (pathCast hJeq p) → 0 < c e := fun e he =>
      hact e ((memEdge_pathCast hJeq p e).mp he)
    have hr : ∀ t (ht₁ : t < n₁) (ht₂ : t < n₂), t ≤ J →
        activePathCard G c (req₁ ⟨t, ht₁⟩) = activePathCard G c (req₂ ⟨t, ht₂⟩) := by
      intro t ht₁ ht₂ htle; rw [hreq t ht₁ ht₂ htle]
    let k₁ : Fin (activePathCard G c (req₁ ⟨J, hJ₁⟩)) :=
      activePathEquiv G c (req₁ ⟨J, hJ₁⟩) ⟨p, hact⟩
    let k₂ : Fin (activePathCard G c (req₂ ⟨J, hJ₂⟩)) :=
      activePathEquiv G c (req₂ ⟨J, hJ₂⟩) ⟨pathCast hJeq p, hact₂⟩
    have hk_eq : k₁.val = k₂.val :=
      activePathEquiv_pathCast_val hJeq p hact hact₂
    let col₁ : Fin (∑ j : Fin n₁, activePathCard G c (req₁ j)) :=
      finSigmaFinEquiv ⟨⟨J, hJ₁⟩, k₁⟩
    let col₂ : Fin (∑ j : Fin n₂, activePathCard G c (req₂ j)) :=
      finSigmaFinEquiv ⟨⟨J, hJ₂⟩, k₂⟩
    have hcol_eq : col₁.val = col₂.val := by
      have ⟨_, q₂, hq1, hq2, hqeq⟩ :=
        finSigmaFinEquiv_symm_prefix_eq
          (r₁ := fun t => activePathCard G c (req₁ t))
          (r₂ := fun t => activePathCard G c (req₂ t))
          hJ₁ hJ₂ hr k₁.isLt (⟨⟨J, hJ₁⟩, k₁⟩ : (j : Fin n₁) × Fin (activePathCard G c (req₁ j)))
          (le_refl _)
      have hqp : q₂ = (⟨⟨J, hJ₂⟩, k₂⟩ : (j : Fin n₂) × Fin (activePathCard G c (req₂ j))) := by
        rcases q₂ with ⟨j₂, k2'⟩
        have hj : j₂ = ⟨J, hJ₂⟩ := Fin.ext hq1
        subst hj
        exact Sigma.ext rfl (heq_of_eq (Fin.ext (hq2.trans hk_eq)))
      rw [← hqeq, hqp]
    have hprefix_match :
        ∀ (c₁ : Fin (∑ j : Fin n₁, activePathCard G c (req₁ j))), c₁.val ≤ col₁.val →
          ∃ c₂ : Fin (∑ j : Fin n₂, activePathCard G c (req₂ j)),
            c₂.val = c₁.val ∧ c₂.val ≤ col₂.val ∧
            (finSigmaFinEquiv.symm c₁).1.val ≤ J ∧
            (finSigmaFinEquiv.symm c₂).1.val = (finSigmaFinEquiv.symm c₁).1.val ∧
            (finSigmaFinEquiv.symm c₂).2.val = (finSigmaFinEquiv.symm c₁).2.val ∧
            req₁ (finSigmaFinEquiv.symm c₁).1 = req₂ (finSigmaFinEquiv.symm c₂).1 ∧
            x'₁ c₁ = x'₂ c₂ := by
      intro c₁ hc₁
      have hc_le : (finSigmaFinEquiv (finSigmaFinEquiv.symm c₁) : ℕ) ≤ col₁.val := by
        rw [Equiv.apply_symm_apply]; exact hc₁
      have ⟨hj, q₂, hqj, hqk, hqeq⟩ :=
        finSigmaFinEquiv_symm_prefix_eq
          (r₁ := fun t => activePathCard G c (req₁ t))
          (r₂ := fun t => activePathCard G c (req₂ t))
          hJ₁ hJ₂ hr k₁.isLt (finSigmaFinEquiv.symm c₁) hc_le
      let c₂ : Fin (∑ j : Fin n₂, activePathCard G c (req₂ j)) :=
        ⟨c₁.val, Nat.lt_of_le_of_lt (hc₁.trans_eq hcol_eq) col₂.isLt⟩
      have hc2_eq : finSigmaFinEquiv.symm c₂ = q₂ := by
        apply finSigmaFinEquiv.injective; apply Fin.ext
        rw [Equiv.apply_symm_apply] at hqeq ⊢; exact hqeq.symm
      have hc_j_eq : (finSigmaFinEquiv.symm c₂).1.val = (finSigmaFinEquiv.symm c₁).1.val := by
        rw [hc2_eq]; exact hqj
      have hc_k_eq : (finSigmaFinEquiv.symm c₂).2.val = (finSigmaFinEquiv.symm c₁).2.val := by
        rw [hc2_eq]; exact hqk
      have hc_req : req₁ (finSigmaFinEquiv.symm c₁).1 = req₂ (finSigmaFinEquiv.symm c₂).1 := by
        have h := hreq (finSigmaFinEquiv.symm c₁).1.val (finSigmaFinEquiv.symm c₁).1.isLt
          (Nat.lt_of_le_of_lt hj hJ₂) hj
        have hmk1 : (⟨(finSigmaFinEquiv.symm c₁).1.val,
          (finSigmaFinEquiv.symm c₁).1.isLt⟩ : Fin n₁) = (finSigmaFinEquiv.symm c₁).1 :=
          Fin.ext rfl
        have hmk2 : (⟨(finSigmaFinEquiv.symm c₁).1.val,
          Nat.lt_of_le_of_lt hj hJ₂⟩ : Fin n₂) = (finSigmaFinEquiv.symm c₂).1 :=
          Fin.ext hc_j_eq.symm
        rwa [hmk1, hmk2] at h
      exact ⟨c₂, rfl, hc₁.trans_eq hcol_eq, hj, hc_j_eq, hc_k_eq, hc_req,
        hx' c₁ c₂ rfl (fun _ => hc₁)⟩
    have hpref_inl_le : ∀ j₁ : Fin n₁, ∀ j₂ : Fin n₂, j₁.val = j₂.val → j₁.val ≤ J →
        prefixLoad T₁.constraintMatrix x'₁ col₁ (finSumFinEquiv (Sum.inl j₁)) =
          prefixLoad T₂.constraintMatrix x'₂ col₂ (finSumFinEquiv (Sum.inl j₂)) := by
      intro j₁ j₂ hj_eq _
      rw [prefixLoad_apply, prefixLoad_apply]
      refine sum_bij (fun c₁ hc₁ =>
          ⟨c₁.val, Nat.lt_of_le_of_lt
            ((Fin.le_def.mp (mem_filter.mp hc₁).2).trans_eq hcol_eq) col₂.isLt⟩)
        ?_ ?_ ?_ ?_
      · intro c₁ hc₁
        exact mem_filter.mpr
          ⟨mem_univ _, Fin.le_def.mpr ((Fin.le_def.mp (mem_filter.mp hc₁).2).trans_eq hcol_eq)⟩
      · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro c₂ hc₂
        have hle := (Fin.le_def.mp (mem_filter.mp hc₂).2).trans_eq hcol_eq.symm
        exact ⟨⟨c₂.val, Nat.lt_of_le_of_lt hle col₁.isLt⟩,
          mem_filter.mpr ⟨mem_univ _, Fin.le_def.mpr hle⟩, Fin.ext rfl⟩
      · intro c₁ hc₁
        obtain ⟨c₂, hc2_val, _, _, hcj, _, _, hx⟩ := hprefix_match c₁ (mem_filter.mp hc₁).2
        have hc₂_eq : c₂ = ⟨c₁.val, Nat.lt_of_le_of_lt
            ((Fin.le_def.mp (mem_filter.mp hc₁).2).trans_eq hcol_eq) col₂.isLt⟩ :=
          Fin.ext hc2_val
        have hjeq : ((finSigmaFinEquiv.symm c₁).1 = j₁) ↔
            ((finSigmaFinEquiv.symm c₂).1 = j₂) := by
          simp only [Fin.ext_iff, hcj, hj_eq]
        rw [T₁.constraintMatrix_inl, T₂.constraintMatrix_inl, ← hc₂_eq]
        simp only [hjeq, hx]
    have hpref_inl_gt : ∀ {n : ℕ} (T : ThroughputMaxInstance V n)
        (col : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j))),
        (finSigmaFinEquiv.symm col).1.val ≤ J →
        ∀ (x' : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ)
          (j : Fin n), J < j.val →
        prefixLoad T.constraintMatrix x' col (finSumFinEquiv (Sum.inl j)) = 0 := by
      intro n T col hcol_fst x' j hj
      rw [prefixLoad_apply]
      refine sum_eq_zero fun a ha => ?_
      have ha_le : (finSigmaFinEquiv (finSigmaFinEquiv.symm a) : ℕ) ≤
          (finSigmaFinEquiv (finSigmaFinEquiv.symm col) : ℕ) := by
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact (mem_filter.mp ha).2
      have hfst_le : (finSigmaFinEquiv.symm a).1.val ≤ (finSigmaFinEquiv.symm col).1.val := by
        by_contra hlt
        have hgt := finSigmaFinEquiv_lt_of_fst_lt
          (fun j => activePathCard T.G T.c (T.requests j))
          (Nat.lt_of_not_ge hlt)
          (finSigmaFinEquiv.symm col).2 (finSigmaFinEquiv.symm a).2
        exact Nat.not_le_of_gt hgt ha_le
      have hne : (finSigmaFinEquiv.symm a).1 ≠ j := fun h => by omega
      rw [T.constraintMatrix_inl]
      simp only [hne, ↓reduceIte, zero_mul]
    have hpref_inr : ∀ eIdx : Fin (activeEdgeCard G c),
        prefixLoad T₁.constraintMatrix x'₁ col₁ (finSumFinEquiv (Sum.inr eIdx)) =
          prefixLoad T₂.constraintMatrix x'₂ col₂ (finSumFinEquiv (Sum.inr eIdx)) := by
      intro eIdx
      rw [prefixLoad_apply, prefixLoad_apply]
      refine sum_bij (fun c₁ hc₁ =>
          ⟨c₁.val, Nat.lt_of_le_of_lt
            ((Fin.le_def.mp (mem_filter.mp hc₁).2).trans_eq hcol_eq) col₂.isLt⟩)
        ?_ ?_ ?_ ?_
      · intro c₁ hc₁
        exact mem_filter.mpr
          ⟨mem_univ _, Fin.le_def.mpr ((Fin.le_def.mp (mem_filter.mp hc₁).2).trans_eq hcol_eq)⟩
      · intro _ _ _ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro c₂ hc₂
        have hle := (Fin.le_def.mp (mem_filter.mp hc₂).2).trans_eq hcol_eq.symm
        exact ⟨⟨c₂.val, Nat.lt_of_le_of_lt hle col₁.isLt⟩,
          mem_filter.mpr ⟨mem_univ _, Fin.le_def.mpr hle⟩, Fin.ext rfl⟩
      · intro c₁ hc₁
        obtain ⟨c₂, hc2_val, _, _, _, hck, hcreq, hx⟩ := hprefix_match c₁ (mem_filter.mp hc₁).2
        have hc₂_eq : c₂ = ⟨c₁.val, Nat.lt_of_le_of_lt
            ((Fin.le_def.mp (mem_filter.mp hc₁).2).trans_eq hcol_eq) col₂.isLt⟩ :=
          Fin.ext hc2_val
        have hmem : T₁.memActiveEdge c₁ eIdx ↔ T₂.memActiveEdge c₂ eIdx :=
          memActiveEdge_eq_of_symm_eq (hc := hc) c₁ c₂ hcreq hck.symm eIdx
        rw [T₁.constraintMatrix_inr_eq_ite, T₂.constraintMatrix_inr_eq_ite, ← hc₂_eq]
        simp only [hmem, hx]
    have hfst1 : (finSigmaFinEquiv.symm col₁).1.val ≤ J := by
      dsimp only [col₁]; rw [Equiv.symm_apply_apply]
    have hfst2 : (finSigmaFinEquiv.symm col₂).1.val ≤ J := by
      dsimp only [col₂]; rw [Equiv.symm_apply_apply]
    have hpref_iff :
        T₁.toPackingProblem.IsPrefixFeasible β x'₁ col₁ ↔
          T₂.toPackingProblem.IsPrefixFeasible β x'₂ col₂ := by
      simp only [PackingProblem.isPrefixFeasible_iff, ThroughputMaxInstance.toPackingProblem_A,
        ThroughputMaxInstance.toPackingProblem_b]
      constructor
      · intro h row₂
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective row₂
        cases s with
        | inl j₂ =>
          rw [T₂.capacityVec_inl]
          by_cases hj₂ : j₂.val ≤ J
          · have hj₁ : j₂.val < n₁ := Nat.lt_of_le_of_lt hj₂ hJ₁
            have h1 := h (finSumFinEquiv (Sum.inl ⟨j₂.val, hj₁⟩))
            rw [hpref_inl_le ⟨j₂.val, hj₁⟩ j₂ rfl hj₂, T₁.capacityVec_inl] at h1
            exact h1
          · rw [hpref_inl_gt T₂ col₂ hfst2 x'₂ j₂ (Nat.lt_of_not_ge hj₂)]
            exact mul_nonneg hβ zero_le_one
        | inr eIdx =>
          have h1 := h (finSumFinEquiv (Sum.inr eIdx))
          rw [hpref_inr eIdx, T₁.capacityVec_inr] at h1
          rw [T₂.capacityVec_inr, ← edgeCap_congr_req req₁ req₂ eIdx]
          exact h1
      · intro h row₁
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective row₁
        cases s with
        | inl j₁ =>
          rw [T₁.capacityVec_inl]
          by_cases hj₁ : j₁.val ≤ J
          · have hj₂ : j₁.val < n₂ := Nat.lt_of_le_of_lt hj₁ hJ₂
            have h2 := h (finSumFinEquiv (Sum.inl ⟨j₁.val, hj₂⟩))
            rw [← hpref_inl_le j₁ ⟨j₁.val, hj₂⟩ rfl hj₁, T₂.capacityVec_inl] at h2
            exact h2
          · rw [hpref_inl_gt T₁ col₁ hfst1 x'₁ j₁ (Nat.lt_of_not_ge hj₁)]
            exact mul_nonneg hβ zero_le_one
        | inr eIdx =>
          have h2 := h (finSumFinEquiv (Sum.inr eIdx))
          rw [← hpref_inr eIdx, T₂.capacityVec_inr] at h2
          rw [T₁.capacityVec_inr, edgeCap_congr_req req₁ req₂ eIdx]
          exact h2
    have hx'k : x'₁ col₁ = x'₂ col₂ :=
      hx' col₁ col₂ hcol_eq (fun _ => le_refl _)
    have hxOk : xO₁ col₁ = xO₂ col₂ := hxO hact hact₂
    have hsw :
        T₁.toPackingProblem.switchingSol β xO₁ x'₁ col₁ =
          T₂.toPackingProblem.switchingSol β xO₂ x'₂ col₂ := by
      simp only [PackingProblem.switchingSol_apply]
      by_cases h1 : T₁.toPackingProblem.IsPrefixFeasible β x'₁ col₁
      · have h2 : T₂.toPackingProblem.IsPrefixFeasible β x'₂ col₂ := hpref_iff.mp h1
        simp only [h1, h2, ↓reduceIte, hxOk, hx'k]
      · have h2 : ¬ T₂.toPackingProblem.IsPrefixFeasible β x'₂ col₂ := fun h => h1 (hpref_iff.mpr h)
        simp only [h1, h2, ↓reduceIte, hxOk]
    rw [T₁.extendActiveFlow_of_active _ _ _ hact, T₂.extendActiveFlow_of_active _ _ _ hact₂]
    exact hsw
  · have hnot₂ : ¬ ∀ e, G.memEdge e (pathCast hJeq p) → 0 < c e := fun h =>
      hact fun e he => h e ((memEdge_pathCast hJeq p e).mpr he)
    rw [T₁.extendActiveFlow_of_not_active _ _ _ hact,
      T₂.extendActiveFlow_of_not_active _ _ _ hnot₂]

/-! ### Corollary 8 (Packed and Raw Graph-Flow Forms) -/

/-- Learning-augmented Corollary 8 (`arXiv_applications.tex:106–108`) on `T.toPackingProblem`:
for any network `T : ThroughputMaxInstance V n` (`[Fintype V]`, directed or undirected) and any
non-negative advice `x' >= 0`, combining `switchingSol` with `bnThroughputSol` gives a
`(2, β)`-consistent, `4`-robust (`O(1)`-robust), and `(3β / 2)`-feasible (`O(log |V|)`-feasible)
algorithm, where `β = throughputBeta (activeEdgeCard T.G T.c) <= max(1, 4 ln(1 + |V|))`. -/
theorem cor_online_throughput_maximization {V : Type*} [Fintype V] {n : ℕ}
    (T : ThroughputMaxInstance V n)
    {x' : Fin (∑ j : Fin n, activePathCard T.G T.c (T.requests j)) → ℝ} (hx' : 0 ≤ x') :
    T.toPackingProblem.IsConsistentRobustFeasible
        2 (throughputBeta (activeEdgeCard T.G T.c)) 4
        (3 * throughputBeta (activeEdgeCard T.G T.c) / 2) x'
        (T.toPackingProblem.switchingSol (throughputBeta (activeEdgeCard T.G T.c))
          T.bnThroughputSol x') ∧
      throughputBeta (activeEdgeCard T.G T.c) ≤
        max 1 (4 * Real.log (1 + (Fintype.card V : ℝ))) := by
  have hmain :=
    T.toPackingProblem.switchingSol_isConsistentRobustFeasible
      T.bnThroughputSol_isCompetitiveFeasible hx'
  have hmain' :
      T.toPackingProblem.IsConsistentRobustFeasible
        2 (throughputBeta (activeEdgeCard T.G T.c)) 4
        (3 * throughputBeta (activeEdgeCard T.G T.c) / 2) x'
        (T.toPackingProblem.switchingSol (throughputBeta (activeEdgeCard T.G T.c))
          T.bnThroughputSol x') := by
    convert hmain using 2
    norm_num
  exact ⟨hmain', throughputBeta_le_vertex_log T.G T.c⟩

/-- Raw graph-flow Corollary 8 (`arXiv_applications.tex:106–108`) stated directly in terms of
Equation (5) path-flow feasibility (`IsThroughputVFeasible`), `totalThroughput`, and `rawOpt` on all
simple paths and edges (including zero-capacity edges) of `T.G`. -/
theorem cor_online_throughput_maximization_raw {V : Type*} [Fintype V] {n : ℕ}
    (T : ThroughputMaxInstance V n)
    (y' : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ)
    (hy' : ∀ j p, 0 ≤ y' j p) :
    let β := throughputBeta (activeEdgeCard T.G T.c)
    let ySw := T.extendActiveFlow
      (T.toPackingProblem.switchingSol β T.bnThroughputSol (T.restrictActiveFlow y'))
    (0 ≤ β ∧ β ≤ max 1 (4 * Real.log (1 + (Fintype.card V : ℝ)))) ∧
      T.IsThroughputVFeasible (3 * β / 2) ySw ∧
      T.rawOpt / 4 ≤ T.totalThroughput ySw ∧
      (∀ yStar, T.IsThroughputFeasible yStar →
        T.totalThroughput yStar / 4 ≤ T.totalThroughput ySw) ∧
      (T.IsThroughputVFeasible β y' → T.totalThroughput y' / 2 ≤ T.totalThroughput ySw) := by
  dsimp only
  let β := throughputBeta (activeEdgeCard T.G T.c)
  let x' := T.restrictActiveFlow y'
  have hx' : 0 ≤ x' := T.restrictActiveFlow_nonneg hy'
  have hcor := cor_online_throughput_maximization T hx'
  have hcr := hcor.1
  rw [PackingProblem.isConsistentRobustFeasible_iff] at hcr
  rcases hcr with ⟨_, _, _, _, hfeas_x, hrob_opt, hcons_x⟩
  let xSw := T.toPackingProblem.switchingSol β T.bnThroughputSol x'
  have hpos : HasPositiveColEntry T.toPackingProblem.A := by
    rw [T.toPackingProblem_A]
    exact T.hasPositiveColEntry_constraintMatrix
  have hbdd : BddAbove (T.toPackingProblem.f '' T.toPackingProblem.feasibleSet) :=
    T.toPackingProblem.bddAbove_image_feasibleSet_of_hasPositiveColEntry hpos
  refine ⟨⟨zero_le_throughputBeta _, hcor.2⟩,
    (T.isThroughputVFeasible_extendActiveFlow_iff _ xSw).mpr hfeas_x, ?_, ?_, ?_⟩
  · rw [T.totalThroughput_extendActiveFlow, T.rawOpt_eq_toPackingProblem_opt]
    exact hrob_opt
  · intro yStar hyStar
    rw [T.totalThroughput_extendActiveFlow,
      T.totalThroughput_eq_f_restrictActiveFlow hyStar.to_isThroughputVFeasible]
    have hxStar : T.toPackingProblem.IsFeasible (T.restrictActiveFlow yStar) :=
      (T.toPackingProblem.isFeasible_def _).mpr
        (T.restrictActiveFlow_isVFeasible hyStar.to_isThroughputVFeasible)
    have hle_opt : T.toPackingProblem.f (T.restrictActiveFlow yStar) ≤ T.toPackingProblem.opt :=
      T.toPackingProblem.le_opt_of_isFeasible hbdd hxStar
    have hdiv : T.toPackingProblem.f (T.restrictActiveFlow yStar) / 4 ≤
        T.toPackingProblem.opt / 4 :=
      div_le_div_of_nonneg_right hle_opt (by norm_num)
    exact hdiv.trans hrob_opt
  · intro hy'V
    rw [T.totalThroughput_extendActiveFlow,
      T.totalThroughput_eq_f_restrictActiveFlow hy'V]
    exact hcons_x (T.restrictActiveFlow_isVFeasible hy'V)

/-! ### Source Erratum Witness and Concrete Undirected/Directed Witnesses -/

/-- Literal Equation (5) erratum check (`arXiv_applications.tex:99` prints `x_{j, P} <= 0` for the
non-negativity constraint `x_{j, P} >= 0`): any path flow satisfying `x j p <= 0` for all `j, p`
has non-positive total throughput `<= 0`. -/
theorem literal_eq5_throughput_nonpositive {V : Type*} [Finite V] {n : ℕ}
    (T : ThroughputMaxInstance V n)
    {x : ∀ j : Fin n, T.G.Path (T.requests j).1 (T.requests j).2 → ℝ}
    (hx : ∀ j p, x j p ≤ 0) :
    T.totalThroughput x ≤ 0 := by
  classical
  rw [T.totalThroughput_def]
  refine sum_nonpos fun j _ => ?_
  rw [T.rawReqLoad_def]
  let _inst := Fintype.ofFinite (T.G.Path (T.requests j).1 (T.requests j).2)
  exact sum_nonpos fun p _ => hx j p

private noncomputable def singlePathFlow {V : Type*} (T : ThroughputMaxInstance V 1)
    (p₀ : T.G.Path (T.requests 0).1 (T.requests 0).2) (j : Fin 1)
    (p : T.G.Path (T.requests j).1 (T.requests j).2) : ℝ :=
  have := Classical.propDecidable
  if hj : j = 0 then if (hj ▸ p) = p₀ then 1 else 0 else 0

private theorem singlePathFlow_witness {V : Type*} [Finite V] (T : ThroughputMaxInstance V 1)
    (p₀ : T.G.Path (T.requests 0).1 (T.requests 0).2)
    (hcap : ∀ e, T.G.memEdge e p₀ → 1 ≤ T.c e) :
    let y := singlePathFlow T p₀
    let β := throughputBeta (activeEdgeCard T.G T.c)
    let ySw := T.extendActiveFlow
      (T.toPackingProblem.switchingSol β T.bnThroughputSol (T.restrictActiveFlow y))
    T.IsThroughputFeasible y ∧
      T.rawOpt = 1 ∧
      0 < T.rawOpt ∧
      T.IsThroughputVFeasible (3 * β / 2) ySw ∧
      T.rawOpt / 4 ≤ T.totalThroughput ySw ∧
      T.totalThroughput y / 2 ≤ T.totalThroughput ySw := by
  classical
  dsimp only
  let y := singlePathFlow T p₀
  have hy0 : ∀ j p, 0 ≤ y j p := fun j p => by
    dsimp [y, singlePathFlow]; split_ifs <;> norm_num
  have hy_zero : ∀ p : T.G.Path (T.requests 0).1 (T.requests 0).2,
      y 0 p = if p = p₀ then (1 : ℝ) else 0 := by
    intro p
    dsimp [y, singlePathFlow]
    simp only [↓reduceDIte]
  have hreq_y : T.rawReqLoad y 0 = 1 := by
    rw [T.rawReqLoad_def]
    let _inst := Fintype.ofFinite (T.G.Path (T.requests 0).1 (T.requests 0).2)
    have hsum : (∑ p : T.G.Path (T.requests 0).1 (T.requests 0).2, y 0 p) =
        ∑ p : T.G.Path (T.requests 0).1 (T.requests 0).2, if p = p₀ then (1 : ℝ) else 0 :=
      sum_congr rfl fun p _ => hy_zero p
    rw [hsum, Finset.sum_ite_eq']
    simp
  have hy_feas : T.IsThroughputFeasible y := by
    rw [T.isThroughputFeasible_iff]
    refine ⟨hy0, fun j => by fin_cases j; exact le_of_eq hreq_y, fun e => ?_⟩
    rw [T.rawEdgeLoad_def, Fin.sum_univ_one]
    let _inst := Fintype.ofFinite (T.G.Path (T.requests 0).1 (T.requests 0).2)
    have hsum :
        (∑ p : T.G.Path (T.requests 0).1 (T.requests 0).2,
          @ite ℝ (T.G.memEdge e p) (Classical.propDecidable _) (y 0 p) 0) =
        @ite ℝ (T.G.memEdge e p₀) (Classical.propDecidable _) 1 0 := by
      have hterm :
          (∑ p : T.G.Path (T.requests 0).1 (T.requests 0).2,
            @ite ℝ (T.G.memEdge e p) (Classical.propDecidable _) (y 0 p) 0) =
          ∑ p : T.G.Path (T.requests 0).1 (T.requests 0).2,
            if p = p₀ then @ite ℝ (T.G.memEdge e p₀) (Classical.propDecidable _) 1 0 else 0 := by
        refine sum_congr rfl fun p _ => ?_
        rw [hy_zero p]
        by_cases hp : p = p₀
        · subst hp; simp
        · simp [hp]
      rw [hterm, Finset.sum_ite_eq']
      simp
    rw [hsum]
    split_ifs with he
    · exact hcap e he
    · exact T.c_nonneg e
  have htot_y : T.totalThroughput y = 1 := by
    rw [T.totalThroughput_def, Fin.sum_univ_one]
    exact hreq_y
  have hopt_le : T.rawOpt ≤ 1 := by
    rw [T.rawOpt_def]
    refine csSup_le ⟨0, 0, T.isThroughputFeasible_iff _ |>.mpr
        ⟨fun _ _ => le_refl 0, fun _ => by rw [T.rawReqLoad_zero]; exact zero_le_one,
          fun e => by rw [T.rawEdgeLoad_zero]; exact T.c_nonneg e⟩,
      T.totalThroughput_zero⟩ ?_
    rintro r ⟨z, hz, rfl⟩
    rw [T.totalThroughput_def, Fin.sum_univ_one]
    exact hz.rawReqLoad_le 0
  have hopt_ge : 1 ≤ T.rawOpt := by
    rw [T.rawOpt_def]
    have hbdd : BddAbove { r : ℝ | ∃ x, T.IsThroughputFeasible x ∧ T.totalThroughput x = r } := by
      refine ⟨1, ?_⟩
      rintro r ⟨z, hz, rfl⟩
      rw [T.totalThroughput_def, Fin.sum_univ_one]
      exact hz.rawReqLoad_le 0
    exact le_csSup hbdd ⟨y, hy_feas, htot_y⟩
  have hopt_eq : T.rawOpt = 1 := le_antisymm hopt_le hopt_ge
  let _instV := Fintype.ofFinite V
  have hraw := cor_online_throughput_maximization_raw T y hy0
  have hbeta_ge : 1 ≤ throughputBeta (activeEdgeCard T.G T.c) := one_le_throughputBeta _
  have hy_v : T.IsThroughputVFeasible (throughputBeta (activeEdgeCard T.G T.c)) y :=
    ThroughputMaxInstance.IsThroughputVFeasible.mk' hy_feas.nonneg
      (fun j => (hy_feas.rawReqLoad_le j).trans hbeta_ge)
      (fun e => (hy_feas.rawEdgeLoad_le e).trans (by
        simpa using mul_le_mul_of_nonneg_right hbeta_ge (T.c_nonneg e)))
  exact ⟨hy_feas, hopt_eq, hopt_eq ▸ zero_lt_one, hraw.2.1, hraw.2.2.1, hraw.2.2.2.2 hy_v⟩

/-- Concrete undirected `Fin 3` throughput instance (`K_3`) with capacity `1` on `{0, 1}` and
`{1, 2}` and zero capacity on the direct edge `{0, 2}`, and one request `(0, 2)`. -/
def benchmarkThroughputUndir : ThroughputMaxInstance (Fin 3) 1 where
  G := .undirected (⊤ : SimpleGraph (Fin 3))
  c := fun e => if e.1 = s(0, 2) then 0 else 1
  c_nonneg := fun e => by split_ifs <;> norm_num
  requests := fun _ => (0, 2)

/-- Non-vacuity and erratum-contrast witness for undirected `RoutingGraph (Fin 3)`:
true Equation (5) admits total throughput `1 = rawOpt > 0` (witnessing `x_{j,P} >= 0` against
`literal_eq5_throughput_nonpositive`), and raw Corollary 8 holds on all paths and edges including
the zero-capacity edge `{0, 2}`. -/
theorem benchmarkThroughputUndir_witness :
    let β := throughputBeta (activeEdgeCard benchmarkThroughputUndir.G benchmarkThroughputUndir.c)
    ∃ y : ∀ j : Fin 1, benchmarkThroughputUndir.G.Path
        (benchmarkThroughputUndir.requests j).1 (benchmarkThroughputUndir.requests j).2 → ℝ,
      let ySw := benchmarkThroughputUndir.extendActiveFlow
        (benchmarkThroughputUndir.toPackingProblem.switchingSol β
          benchmarkThroughputUndir.bnThroughputSol (benchmarkThroughputUndir.restrictActiveFlow y))
      benchmarkThroughputUndir.IsThroughputFeasible y ∧
        benchmarkThroughputUndir.rawOpt = 1 ∧
        0 < benchmarkThroughputUndir.rawOpt ∧
        benchmarkThroughputUndir.IsThroughputVFeasible (3 * β / 2) ySw ∧
        benchmarkThroughputUndir.rawOpt / 4 ≤ benchmarkThroughputUndir.totalThroughput ySw ∧
        benchmarkThroughputUndir.totalThroughput y / 2 ≤
          benchmarkThroughputUndir.totalThroughput ySw := by
  have hG : benchmarkThroughputUndir.G = .undirected (⊤ : SimpleGraph (Fin 3)) := rfl
  have hreq : benchmarkThroughputUndir.requests 0 = (0, 2) := rfl
  let w : (⊤ : SimpleGraph (Fin 3)).Walk 0 2 :=
    SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
      (SimpleGraph.Walk.cons (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2) .nil)
  have hw : w.IsPath := by
    rw [SimpleGraph.Walk.isPath_def]
    simp [w]
  let pRaw : (RoutingGraph.undirected (⊤ : SimpleGraph (Fin 3))).Path 0 2 := ⟨w, hw⟩
  let p₀ : benchmarkThroughputUndir.G.Path
      (benchmarkThroughputUndir.requests 0).1 (benchmarkThroughputUndir.requests 0).2 := pRaw
  have hcap : ∀ e, benchmarkThroughputUndir.G.memEdge e p₀ → 1 ≤ benchmarkThroughputUndir.c e := by
    intro e he
    have he' : e.1 ∈ w.edges := he
    dsimp only [w] at he'
    simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
      List.mem_cons, List.not_mem_nil, or_false] at he'
    have hne : e.1 ≠ s(0, 2) := by
      rcases he' with h01 | h12
      · rw [h01]; decide
      · rw [h12]; decide
    dsimp only [benchmarkThroughputUndir]
    simp [hne]
  exact ⟨singlePathFlow benchmarkThroughputUndir p₀,
    singlePathFlow_witness benchmarkThroughputUndir p₀ hcap⟩

/-- Concrete directed `Fin 3` $3$-cycle digraph `0 -> 1 -> 2 -> 0`. -/
def benchmarkDirDigraph : Digraph (Fin 3) where
  Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0)

/-- Concrete directed `Fin 3` throughput instance on `benchmarkDirDigraph` with capacity `0` on
`(2, 0)`, capacity `1` on `(0, 1)` and `(1, 2)`, and request `(0, 2)`. -/
def benchmarkThroughputDir : ThroughputMaxInstance (Fin 3) 1 where
  G := .directed benchmarkDirDigraph
  c := fun e => if e.1 = (2, 0) then 0 else 1
  c_nonneg := fun e => by split_ifs <;> norm_num
  requests := fun _ => (0, 2)

/-- Non-vacuity witness for directed `RoutingGraph (Fin 3)`: feasible directed flow of value `1`
along `0 -> 1 -> 2`, `rawOpt = 1 > 0`, and raw Corollary 8. -/
theorem benchmarkThroughputDir_witness :
    let β := throughputBeta (activeEdgeCard benchmarkThroughputDir.G benchmarkThroughputDir.c)
    ∃ y : ∀ j : Fin 1, benchmarkThroughputDir.G.Path
        (benchmarkThroughputDir.requests j).1 (benchmarkThroughputDir.requests j).2 → ℝ,
      let ySw := benchmarkThroughputDir.extendActiveFlow
        (benchmarkThroughputDir.toPackingProblem.switchingSol β
          benchmarkThroughputDir.bnThroughputSol (benchmarkThroughputDir.restrictActiveFlow y))
      benchmarkThroughputDir.IsThroughputFeasible y ∧
        benchmarkThroughputDir.rawOpt = 1 ∧
        0 < benchmarkThroughputDir.rawOpt ∧
        benchmarkThroughputDir.IsThroughputVFeasible (3 * β / 2) ySw ∧
        benchmarkThroughputDir.rawOpt / 4 ≤ benchmarkThroughputDir.totalThroughput ySw ∧
        benchmarkThroughputDir.totalThroughput y / 2 ≤
          benchmarkThroughputDir.totalThroughput ySw := by
  let w01 : TauCeti.ArrowWalk benchmarkDirDigraph.AdjHom 0 1 :=
    (TauCeti.ArrowWalk.nil 0).cons ⟨Or.inl ⟨rfl, rfl⟩⟩
  let w012 : TauCeti.ArrowWalk benchmarkDirDigraph.AdjHom 0 2 :=
    w01.cons ⟨Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  have hw : w012.IsPath := by
    rw [TauCeti.ArrowWalk.isPath_def]
    simp only [w012, w01, TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
      List.concat_eq_append]
    decide
  let p₀ : benchmarkThroughputDir.G.Path
      (benchmarkThroughputDir.requests 0).1 (benchmarkThroughputDir.requests 0).2 := ⟨w012, hw⟩
  have hcap : ∀ e, benchmarkThroughputDir.G.memEdge e p₀ → 1 ≤ benchmarkThroughputDir.c e := by
    intro e he
    have ha : ∃ a ∈ w012.arrows, (a.1, a.2.1) = e.1 := he
    rcases ha with ⟨a, ha, hae⟩
    simp only [w012, w01, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil,
      List.nil_append, List.mem_append, List.mem_singleton] at ha
    dsimp only [benchmarkThroughputDir]
    rcases ha with rfl | rfl
    · rw [← hae]; split_ifs with hs
      · exact absurd hs (by decide)
      · exact le_rfl
    · rw [← hae]; split_ifs with hs
      · exact absurd hs (by decide)
      · exact le_rfl
  exact ⟨singlePathFlow benchmarkThroughputDir p₀,
    singlePathFlow_witness benchmarkThroughputDir p₀ hcap⟩

end Papers.arxiv_2406_03574
