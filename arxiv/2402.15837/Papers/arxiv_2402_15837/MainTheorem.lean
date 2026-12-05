module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Bandyapadhyay, Jie Xue, "An $O(n \log
   n)$-Time Approximation Scheme for Geometric Many-to-Many Matching", arXiv:2402.15837,
   https://arxiv.org/abs/2402.15837. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2402_15837.ApproxNearestForeign
public import Papers.arxiv_2402_15837.Defs
public import Papers.arxiv_2402_15837.FirstReduction
public import Papers.arxiv_2402_15837.LocalPartition
public import Papers.arxiv_2402_15837.SecondReduction
public import Papers.arxiv_2402_15837.SortedSubset
public import Papers.arxiv_2402_15837.Subproblem
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main Theorem: $O(n \log n)$-Time PTAS for Geometric Many-to-Many Matching (Section 3.4)

This module assembles all components of Bandyapadhyay–Xue (`arXiv:2402.15837`, Section 3.4,
`main.tex:711-740`) to prove **Theorem 1 (`thm-main`, `main.tex:188-190`)**:

For any fixed dimension `d : ℕ`, any `L_p`-norm (`1 ≤ p ≤ ∞`, including all real `p ≥ 1` and the
Euclidean norm `p = 2`), and any approximation parameter `ε > 0`, `manyToManyMatchingAlgo` computes
in `O_{d,ε}(n log n)` time a `(1 + ε)`-approximate geometric many-to-many matching (minimum-weight
bichromatic edge cover) for every `n`-point colored input `I` in which every point has a foreign
neighbor.

## Main definitions

- `scaledAnnPenalty`: scaled approximate penalty `φ'(x) = dist(x, ann(x)) / (1 + δ)` induced by a
  `(1 + δ)`-approximate nearest foreign neighbor map `ann`.
- `mainTimeConst`: explicit `O_{d,ε}(1)` time constant combining `anfnConst`, `buildSortedSubset`,
  `firstReductionConst`, `secondReductionConst`, and `subproblemConst`.
- `manyToManyMatchingAlgo`: the complete `O_{d,ε}(n log n)`-time `(1 + ε)`-approximation algorithm
  combining Lemmas 2, 5, 9, 12, and 17.

## Main results

- `geometric_many_to_many_matching_ptas` (**Theorem 1**, uniform across all `p : ℝ≥0∞` with
  `1 ≤ p`).
- `geometric_many_to_many_matching_ptas_real_lp` (**Theorem 1**, specialized to real `p ≥ 1`).
- `geometric_many_to_many_matching_ptas_euclidean` (**Theorem 1**, Euclidean `L_2` case).
- `geometric_many_to_many_matching_costIsBigO`: formal `Cslib.CostIsBigO` `O(n log n)` bound.
- `geometric_many_to_many_matching_witness`: unconditional non-degenerate 2D 3-color 4-point
  Euclidean witness inhabiting all standing hypotheses with strictly positive optimum.
-/

public section

namespace Papers.arxiv_2402_15837

open Cslib Cslib.Algorithms.Lean
open scoped ENNReal BigOperators

section MainAlgorithm

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Type*}

/-- Scaled approximate penalty `φ'(x) = dist(x, ann(x)) / (1 + δ)` on `I.toFinset`
(`main.tex:720-721`). Matches `completeToCover_approx_spec` definitionally. -/
public noncomputable def scaledAnnPenalty (I : IndexedPointSet d p C) (δ : ℝ)
    (ann : Fin I.size → Fin I.size) : LpPoint d p → ℝ := by
  classical
  exact fun x =>
    if h : ∃ i : Fin I.size, I.pt i = x then
      dist x (I.pt (ann h.choose)) / (1 + δ)
    else 0

/-- Lift a local edge list on a `SortedSubset` to global point indices in `Fin n`. -/
private def liftLocalEdges {d n : ℕ} (sub : SortedSubset d n) (hsz : sub.pts.size = sub.size)
    (E_loc : List (Fin sub.size × Fin sub.size)) : List (Fin n × Fin n) :=
  E_loc.map fun uv =>
    (sub.pts[uv.1.1]'(by rw [hsz]; exact uv.1.2), sub.pts[uv.2.1]'(by rw [hsz]; exact uv.2.2))

omit [Fact (1 ≤ p)] in
private theorem edgesOfIndexList_liftLocalEdges (I : IndexedPointSet d p C)
    (sub : SortedSubset d I.size) (hsz : sub.pts.size = sub.size)
    (E_loc : List (Fin sub.size × Fin sub.size)) :
    edgesOfIndexList I (liftLocalEdges sub hsz E_loc) =
      edgesOfLocalList I rfl sub hsz E_loc := by
  ext e
  rw [mem_edgesOfIndexList_iff, mem_edgesOfLocalList_iff]
  constructor
  · rintro ⟨ij, hij, rfl⟩
    simp only [liftLocalEdges, List.mem_map] at hij
    obtain ⟨uv, huv, rfl⟩ := hij
    exact ⟨uv, huv, by simp only [localPt_eq]; rfl⟩
  · rintro ⟨uv, huv, rfl⟩
    refine ⟨(sub.pts[uv.1.1]'(by rw [hsz]; exact uv.1.2),
        sub.pts[uv.2.1]'(by rw [hsz]; exact uv.2.2)),
      List.mem_map.mpr ⟨uv, huv, rfl⟩, ?_⟩
    simp only [localPt_eq]; rfl

/-- Explicit `O_{d,ε}(1)` time constant for **Theorem 1 (`thm-main`, `main.tex:188-190`)**. -/
public noncomputable def mainTimeConst (d : ℕ) (ε : ℝ) : ℕ :=
  let ε' := min (ε / 2) 1
  let δ := ε' / 44
  let C_sub := subproblemConst d ε'
  let C_sec := secondReductionConst d ε' C_sub
  let C_fir := firstReductionConst d ε' C_sec
  anfnConst d δ + (d + 1) + C_fir + 5

/-- **Algorithm for Theorem 1 (`thm-main`, `main.tex:188-190, 711-740`)**:
Given a colored point set `I` in `ℝ^d` (`L_p`-norm) and `ε > 0`, sets `ε' = min (ε/2) 1` and
`δ = ε'/44`, computes `(1 + δ)`-approximate nearest foreign neighbors via Lemma 2, solves the
penalized problem to within `(1 + ε')` via Lemmas 5, 9, and 12, and completes the edge set to a
full bichromatic edge cover via Lemma 17. -/
public noncomputable def manyToManyMatchingAlgo (I : IndexedPointSet d p C) (ε : ℝ) :
    TimeM ℕ (List (Fin I.size × Fin I.size)) := do
  let ε' := min (ε / 2) 1
  let δ := ε' / 44
  let ann ← approxNearestForeignAlgo I δ
  let pen' := scaledAnnPenalty I δ ann
  let sub ← buildSortedSubset I pen'
  if hsz : sub.pts.size = sub.size then
    let subAlgo : ∀ R : SortedSubset d I.size, TimeM ℕ (List (Fin R.size × Fin R.size)) :=
      fun R =>
        if hszR : R.pts.size = R.size then
          secondReductionAlgo I rfl pen' ε' R hszR (fun Q =>
            if hszQ : Q.pts.size = Q.size then subproblemAlgo I rfl pen' ε' Q hszQ else pure [])
        else pure []
    let E_loc ← firstReductionAlgo I rfl pen' ε' sub hsz subAlgo
    TimeM.tick E_loc.length
    let E_glob := liftLocalEdges sub hsz E_loc
    completeToCover ann E_glob
  else
    pure []

omit [Fact (1 ≤ p)] in
private theorem isApproxPenalty_scaledAnnPenalty (I : IndexedPointSet d p C) {δ : ℝ} (hδ : 0 ≤ δ)
    (ann : Fin I.size → Fin I.size)
    (hann : ∀ i : Fin I.size,
      IsApproxNearestForeign I.toFinset I.cl (1 + δ) (I.pt i) (I.pt (ann i))) :
    IsApproxPenalty I.toFinset I.cl δ (scaledAnnPenalty I δ ann) := by
  classical
  let annPt (x : LpPoint d p) : LpPoint d p :=
    if h : ∃ i : Fin I.size, I.pt i = x then I.pt (ann h.choose) else x
  have hannPt : ∀ x ∈ I.toFinset, IsApproxNearestForeign I.toFinset I.cl (1 + δ) x (annPt x) := by
    intro x hx
    obtain ⟨i, rfl⟩ := (I.mem_toFinset_iff x).mp hx
    have hex : ∃ j : Fin I.size, I.pt j = I.pt i := ⟨i, rfl⟩
    have hch : hex.choose = i := I.pt_injective hex.choose_spec
    simpa only [annPt, dite_eq_left hex, hch] using hann i
  have hpen := isApproxPenalty_of_approxNearestForeign hδ hannPt
  rw [isApproxPenalty_iff] at hpen ⊢
  intro x hx
  have hex : ∃ j : Fin I.size, I.pt j = x := (I.mem_toFinset_iff x).mp hx
  have heq : scaledAnnPenalty I δ ann x = dist x (annPt x) / (1 + δ) := by
    simp only [scaledAnnPenalty, annPt, dite_eq_left hex]
  rw [heq]
  exact hpen x hx

/-- **Theorem 1 (`thm-main`, `main.tex:188-190`)**:
For any fixed dimension `d : ℕ`, any `L_p`-norm (`1 ≤ p ≤ ∞`), and any `ε > 0`,
`manyToManyMatchingAlgo I ε` computes a valid geometric many-to-many matching (bichromatic edge
cover) of `I.toFinset` whose total edge weight is at most `(1 + ε) · origOpt I.toFinset I.cl`, in
`≤ mainTimeConst d ε * (n * Nat.clog 2 n + n + 1)` time steps (`O_{d,ε}(n log n)`). -/
theorem geometric_many_to_many_matching_ptas (I : IndexedPointSet d p C) {ε : ℝ} (hε : 0 < ε)
    (hfn : HasForeignNeighbor I.toFinset I.cl) :
    let res := manyToManyMatchingAlgo I ε
    IsEdgeCover I.toFinset I.cl (edgesOfIndexList I res.ret) ∧
    edgeCost (edgesOfIndexList I res.ret) ≤ (1 + ε) * origOpt I.toFinset I.cl ∧
    res.time ≤ mainTimeConst d ε * (I.size * Nat.clog 2 I.size + I.size + 1) := by
  classical
  let ε' := min (ε / 2) 1
  have hε'_pos : 0 < ε' := lt_min (by linarith) zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right _ _
  have hε'_le_half : ε' ≤ ε / 2 := min_le_left _ _
  let δ := ε' / 44
  have hδ_pos : 0 < δ := by positivity
  have hδ_nn : 0 ≤ δ := hδ_pos.le
  have hδ_le : δ ≤ ε' / 44 := le_rfl
  let anfnRes := approxNearestForeignAlgo I δ
  have hanfn := approxNearestForeignAlgo_spec I hδ_pos hfn
  let ann := anfnRes.ret
  let pen' := scaledAnnPenalty I δ ann
  have hpen : IsApproxPenalty I.toFinset I.cl δ pen' :=
    isApproxPenalty_scaledAnnPenalty I hδ_nn ann hanfn.1
  let buildRes := buildSortedSubset I pen'
  have hbuild := buildSortedSubset_spec I pen'
  let sub := buildRes.ret
  have hsub : IsValidSortedSubset I rfl pen' sub := hbuild.1
  have hfull : sub.toFinset I rfl = I.toFinset := hbuild.2.1
  have hsub_sz_eq : sub.size = I.size := by
    rw [← hsub.card_toFinset, hfull, I.card_toFinset]
  let subAlgoQ : ∀ Q : SortedSubset d I.size, TimeM ℕ (List (Fin Q.size × Fin Q.size)) :=
    fun Q =>
      if hszQ : Q.pts.size = Q.size then subproblemAlgo I rfl pen' ε' Q hszQ else pure []
  let subAlgoR : ∀ R : SortedSubset d I.size, TimeM ℕ (List (Fin R.size × Fin R.size)) :=
    fun R =>
      if hszR : R.pts.size = R.size then
        secondReductionAlgo I rfl pen' ε' R hszR subAlgoQ
      else pure []
  have hQ_ok : ∀ (Q : SortedSubset d I.size) (hQ : IsValidSortedSubset I rfl pen' Q),
      0 < Q.size →
      boxSide (Q.toFinset I rfl) ≤
        2 * (secondGridSteps d ε' : ℝ) * (3 / ε') ^ firstGridWidth ε' *
          minPen (Q.toFinset I rfl) pen' →
      let r := subAlgoQ Q
      r.time ≤ subproblemConst d ε' * Q.size ∧
      r.ret.length ≤ Q.size ∧
      IsNodupLocalEdges r.ret ∧
      edgesOfLocalList I rfl Q hQ.size_eq r.ret ⊆ edgeSet (Q.toFinset I rfl) I.cl ∧
      penCost (Q.toFinset I rfl) pen' (edgesOfLocalList I rfl Q hQ.size_eq r.ret) ≤
        (1 + ε' / 5) * penOpt (Q.toFinset I rfl) I.cl pen' := by
    intro Q hQ hQm hbox
    simp only [subAlgoQ, dite_eq_left hQ.size_eq]
    exact subproblemAlgo_spec I rfl hε'_pos hε'_le1 hfn hδ_nn hδ_le hpen Q hQ hQm hbox
  have hR_ok : ∀ (R : SortedSubset d I.size) (hR : IsValidSortedSubset I rfl pen' R),
      0 < R.size →
      phiRatio (R.toFinset I rfl) pen' ≤ (3 / ε') ^ firstGridWidth ε' →
      let r := subAlgoR R
      r.time ≤ secondReductionConst d ε' (subproblemConst d ε') * R.size ∧
      r.ret.length ≤ R.size ∧
      IsNodupLocalEdges r.ret ∧
      edgesOfLocalList I rfl R hR.size_eq r.ret ⊆ edgeSet (R.toFinset I rfl) I.cl ∧
      penCost (R.toFinset I rfl) pen' (edgesOfLocalList I rfl R hR.size_eq r.ret) ≤
        (1 + ε' / 2) * penOpt (R.toFinset I rfl) I.cl pen' := by
    intro R hR _ hratio
    simp only [subAlgoR, dite_eq_left hR.size_eq]
    exact secondReductionAlgo_spec I rfl hε'_pos hε'_le1 hfn hδ_nn hpen R hR hratio subAlgoQ
      (subproblemConst d ε') hQ_ok
  let firRes := firstReductionAlgo I rfl pen' ε' sub hsub.size_eq subAlgoR
  have hfir := firstReductionAlgo_spec I rfl hε'_pos hε'_le1 hfn hδ_nn hpen sub hsub hfull
    subAlgoR (secondReductionConst d ε' (subproblemConst d ε')) hR_ok
  let E_loc := firRes.ret
  let E_glob := liftLocalEdges sub hsub.size_eq E_loc
  have hE_eq : edgesOfIndexList I E_glob = edgesOfLocalList I rfl sub hsub.size_eq E_loc :=
    edgesOfIndexList_liftLocalEdges I sub hsub.size_eq E_loc
  have hE_sub : edgesOfIndexList I E_glob ⊆ edgeSet I.toFinset I.cl := by
    rw [hE_eq]; exact hfir.2.2.2.1
  let compRes := completeToCover ann E_glob
  have hcomp := completeToCover_approx_spec I hδ_nn ann hanfn.1 E_glob hE_sub
  have halgo_eq : manyToManyMatchingAlgo I ε =
      (do
        let _ ← anfnRes
        let _ ← buildRes
        let _ ← firRes
        TimeM.tick E_loc.length
        compRes) := by
    unfold manyToManyMatchingAlgo
    change (do
      let ann' ← anfnRes
      let pen'' := scaledAnnPenalty I δ ann'
      let sub' ← buildSortedSubset I pen''
      if hsz : sub'.pts.size = sub'.size then
        let subAlgo : ∀ R : SortedSubset d I.size, TimeM ℕ (List (Fin R.size × Fin R.size)) :=
          fun R =>
            if hszR : R.pts.size = R.size then
              secondReductionAlgo I rfl pen'' ε' R hszR (fun Q =>
                if hszQ : Q.pts.size = Q.size then
                  subproblemAlgo I rfl pen'' ε' Q hszQ
                else pure [])
            else pure []
        let E_loc' ← firstReductionAlgo I rfl pen'' ε' sub' hsz subAlgo
        TimeM.tick E_loc'.length
        completeToCover ann' (liftLocalEdges sub' hsz E_loc')
      else pure []) = _
    apply TimeM.ext
    · simp only [TimeM.ret_bind]
      change (if hsz : sub.pts.size = sub.size then
          (do
            let E_loc' ← firstReductionAlgo I rfl pen' ε' sub hsz subAlgoR
            TimeM.tick E_loc'.length
            completeToCover ann (liftLocalEdges sub hsz E_loc'))
        else pure []).ret = compRes.ret
      rw [dite_eq_left hsub.size_eq]
      simp only [TimeM.ret_bind, firRes, E_loc, E_glob, compRes]
    · simp only [TimeM.time_bind, TimeM.time_tick]
      congr 1; congr 1
      change (if hsz : sub.pts.size = sub.size then
          (do
            let E_loc' ← firstReductionAlgo I rfl pen' ε' sub hsz subAlgoR
            TimeM.tick E_loc'.length
            completeToCover ann (liftLocalEdges sub hsz E_loc'))
        else pure []).time = firRes.time + (E_loc.length + compRes.time)
      rw [dite_eq_left hsub.size_eq]
      simp only [TimeM.time_bind, TimeM.time_tick, firRes, E_loc, E_glob, compRes]
  refine ⟨?_, ?_, ?_⟩
  · rw [halgo_eq]; simp only [TimeM.ret_bind]; exact hcomp.1
  · rw [halgo_eq]; simp only [TimeM.ret_bind]
    have hcomp_cost : edgeCost (edgesOfIndexList I compRes.ret) ≤
        (1 + δ) * penCost I.toFinset pen' (edgesOfIndexList I E_glob) := hcomp.2.1
    have hfir_cost : penCost I.toFinset pen' (edgesOfIndexList I E_glob) ≤
        (1 + ε') * penOpt I.toFinset I.cl pen' := by
      rw [hE_eq]; exact hfir.2.2.2.2
    have hopt_le : penOpt I.toFinset I.cl pen' ≤ origOpt I.toFinset I.cl :=
      penOpt_le_origOpt hfn pen'
    have hopt_nn : 0 ≤ origOpt I.toFinset I.cl := by
      have hpen_nn : ∀ x ∈ I.toFinset, 0 ≤ pen' x := fun x hx => (hpen.pos hfn hδ_nn hx).le
      exact (penOpt_nonneg hpen_nn).trans hopt_le
    have hmul : (1 + δ) * (1 + ε') ≤ 1 + ε := by nlinarith
    calc edgeCost (edgesOfIndexList I compRes.ret)
        ≤ (1 + δ) * penCost I.toFinset pen' (edgesOfIndexList I E_glob) := hcomp_cost
      _ ≤ (1 + δ) * ((1 + ε') * penOpt I.toFinset I.cl pen') :=
          mul_le_mul_of_nonneg_left hfir_cost (by linarith)
      _ = (1 + δ) * (1 + ε') * penOpt I.toFinset I.cl pen' := by ring
      _ ≤ (1 + δ) * (1 + ε') * origOpt I.toFinset I.cl :=
          mul_le_mul_of_nonneg_left hopt_le (by positivity)
      _ ≤ (1 + ε) * origOpt I.toFinset I.cl :=
          mul_le_mul_of_nonneg_right hmul hopt_nn
  · rw [halgo_eq]
    simp only [TimeM.time_bind, TimeM.time_tick]
    set C_fir := firstReductionConst d ε' (secondReductionConst d ε' (subproblemConst d ε'))
    set M := I.size * Nat.clog 2 I.size + I.size + 1
    have ht1 : anfnRes.time ≤ anfnConst d δ * M := hanfn.2
    have ht2 : buildRes.time ≤ (d + 1) * (I.size * Nat.clog 2 I.size) + I.size := hbuild.2.2
    have ht3 : firRes.time ≤ C_fir * I.size := by
      calc firRes.time ≤ C_fir * sub.size := hfir.1
        _ = C_fir * I.size := by rw [hsub_sz_eq]
    have hlen_loc : E_loc.length ≤ I.size := by
      calc E_loc.length ≤ sub.size := hfir.2.1
        _ = I.size := hsub_sz_eq
    have hlen_glob : E_glob.length = E_loc.length := List.length_map _
    have ht5 : compRes.time = 2 * I.size + E_glob.length := hcomp.2.2
    have h_nlog_le : I.size * Nat.clog 2 I.size ≤ M := by omega
    have h_n_le : I.size ≤ M := by omega
    have h_d1 : (d + 1) * (I.size * Nat.clog 2 I.size) ≤ (d + 1) * M :=
      Nat.mul_le_mul_left _ h_nlog_le
    have h_cfir : (C_fir + 5) * I.size ≤ (C_fir + 5) * M :=
      Nat.mul_le_mul_left _ h_n_le
    have hconst_eq : mainTimeConst d ε = anfnConst d δ + (d + 1) + C_fir + 5 := rfl
    rw [hconst_eq]
    have hlin : (anfnConst d δ + (d + 1) + C_fir + 5) * M =
        anfnConst d δ * M + (d + 1) * M + (C_fir + 5) * M := by ring
    have hlin2 : (C_fir + 5) * I.size = C_fir * I.size + 5 * I.size := by ring
    omega

/-- **Theorem 1 (real `L_p` specialization, `p ≥ 1`, `main.tex:188-190`)**:
For any fixed dimension `d : ℕ`, any real exponent `p ≥ 1`, and any `ε > 0`, geometric
many-to-many matching in `ℝ^d` under the `L_p`-norm admits an `O_{d,ε}(n log n)`-time
`(1 + ε)`-approximation scheme. -/
theorem geometric_many_to_many_matching_ptas_real_lp {d : ℕ} {p : ℝ} (hp : 1 ≤ p) {C : Type*}
    (I : IndexedPointSet d (ENNReal.ofReal p) C) {ε : ℝ} (hε : 0 < ε)
    (hfn : HasForeignNeighbor I.toFinset I.cl) :
    have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
    let res := manyToManyMatchingAlgo I ε
    IsEdgeCover I.toFinset I.cl (edgesOfIndexList I res.ret) ∧
    edgeCost (edgesOfIndexList I res.ret) ≤ (1 + ε) * origOpt I.toFinset I.cl ∧
    res.time ≤ mainTimeConst d ε * (I.size * Nat.clog 2 I.size + I.size + 1) := by
  have : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
  exact geometric_many_to_many_matching_ptas I hε hfn

/-- **Theorem 1 (Euclidean `L_2` specialization, `main.tex:188-190`)**:
For any fixed dimension `d : ℕ` and `ε > 0`, Euclidean geometric many-to-many matching in `ℝ^d`
admits an `O_{d,ε}(n log n)`-time `(1 + ε)`-approximation scheme. -/
theorem geometric_many_to_many_matching_ptas_euclidean {d : ℕ} {C : Type*}
    (I : IndexedPointSet d 2 C) {ε : ℝ} (hε : 0 < ε)
    (hfn : HasForeignNeighbor I.toFinset I.cl) :
    let res := manyToManyMatchingAlgo I ε
    IsEdgeCover I.toFinset I.cl (edgesOfIndexList I res.ret) ∧
    edgeCost (edgesOfIndexList I res.ret) ≤ (1 + ε) * origOpt I.toFinset I.cl ∧
    res.time ≤ mainTimeConst d ε * (I.size * Nat.clog 2 I.size + I.size + 1) :=
  geometric_many_to_many_matching_ptas I hε hfn

end MainAlgorithm

section AsymptoticAndWitness

private theorem nat_clog_two_le_log_div_add_one {n : ℕ} (hn : 4 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ Real.log n / Real.log 2 + 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  set k := ⌊Real.log n / Real.log 2⌋₊ + 1
  have hk_gt : Real.log n / Real.log 2 < (k : ℝ) := by
    have := Nat.lt_floor_add_one (Real.log n / Real.log 2)
    simpa [k] using this
  have hlog_lt : Real.log n < (k : ℝ) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp hk_gt
  have h2pow : Real.log ((2 : ℝ) ^ k) = (k : ℝ) * Real.log 2 := Real.log_pow 2 k
  have hn_lt_pow : (n : ℝ) < ((2 ^ k : ℕ) : ℝ) := by
    have hexp := Real.exp_lt_exp.mpr (h2pow ▸ hlog_lt)
    rw [Real.exp_log hn_pos, Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)] at hexp
    exact_mod_cast hexp
  have hclog_le : Nat.clog 2 n ≤ k :=
    (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr (by exact_mod_cast hn_lt_pow.le)
  have hfl_le : (⌊Real.log n / Real.log 2⌋₊ : ℝ) ≤ Real.log n / Real.log 2 :=
    Nat.floor_le (div_nonneg hlogn_nn hlog2_pos.le)
  have hk_le : (k : ℝ) ≤ Real.log n / Real.log 2 + 1 := by
    simp only [k, Nat.cast_add, Nat.cast_one]; linarith
  exact (Nat.cast_le.mpr hclog_le).trans hk_le

/-- **Formal `Cslib.CostIsBigO` bound for Theorem 1 (`main.tex:188-190`)**:
Over all valid instances (where every point has a foreign neighbor), the time complexity of
`manyToManyMatchingAlgo` is `O(n log n)` in the sense of `Cslib.CostIsBigO`. -/
theorem geometric_many_to_many_matching_costIsBigO {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {C : Type*}
    {ε : ℝ} (hε : 0 < ε) :
    CostIsBigO Filter.atTop (fun n : ℕ => (n : ℝ) * Real.log n)
      (fun I : { I : IndexedPointSet d p C // HasForeignNeighbor I.toFinset I.cl } => I.1.size)
      (fun I => (manyToManyMatchingAlgo I.1 ε).time) := by
  let K := mainTimeConst d ε
  let F : ℕ → ℕ := fun n => K * (n * Nat.clog 2 n + n + 1)
  have hF_mono : Monotone F := by
    intro a b hab
    exact Nat.mul_le_mul_left K
      (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul hab (Nat.clog_mono_right 2 hab)) hab) 1)
  have hO : (fun n : ℕ => (F n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) * Real.log n) := by
    refine Asymptotics.IsBigO.of_bound ((K : ℝ) * (4 / Real.log 2)) ?_
    rw [Filter.eventually_atTop]
    refine ⟨4, fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn_ge2
    have h1_le_ratio : 1 ≤ Real.log n / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2_le
    have hclog := nat_clog_two_le_log_div_add_one hn
    have hF_nn : (0 : ℝ) ≤ (F n : ℝ) := Nat.cast_nonneg _
    have hnlog_nn : 0 ≤ (n : ℝ) * Real.log n := mul_nonneg hn_pos.le (hlog2_pos.le.trans hlog2_le)
    rw [Real.norm_of_nonneg hF_nn, Real.norm_of_nonneg hnlog_nn]
    have hF_cast : (F n : ℝ) = (K : ℝ) * ((n : ℝ) * (Nat.clog 2 n : ℝ) + (n : ℝ) + 1) := by
      simp [F]
    rw [hF_cast]
    have hinner : (n : ℝ) * (Nat.clog 2 n : ℝ) + (n : ℝ) + 1 ≤
        (4 / Real.log 2) * ((n : ℝ) * Real.log n) := by
      have h1 : (n : ℝ) * (Nat.clog 2 n : ℝ) ≤
          (1 / Real.log 2) * ((n : ℝ) * Real.log n) + (n : ℝ) := by
        have h1' := mul_le_mul_of_nonneg_left hclog hn_pos.le
        have h2 : (n : ℝ) * (Real.log n / Real.log 2 + 1) =
            (1 / Real.log 2) * ((n : ℝ) * Real.log n) + (n : ℝ) := by ring
        linarith
      have h3 : (n : ℝ) ≤ (1 / Real.log 2) * ((n : ℝ) * Real.log n) := by
        have h3' := mul_le_mul_of_nonneg_left h1_le_ratio hn_pos.le
        have h3'' : (n : ℝ) * (Real.log n / Real.log 2) =
            (1 / Real.log 2) * ((n : ℝ) * Real.log n) := by ring
        linarith
      have h4 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      have h4mul : (4 / Real.log 2) * ((n : ℝ) * Real.log n) =
          4 * ((1 / Real.log 2) * ((n : ℝ) * Real.log n)) := by ring
      linarith
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg _
    calc (K : ℝ) * ((n : ℝ) * (Nat.clog 2 n : ℝ) + (n : ℝ) + 1)
        ≤ (K : ℝ) * ((4 / Real.log 2) * ((n : ℝ) * Real.log n)) :=
          mul_le_mul_of_nonneg_left hinner hK_nn
      _ = (K : ℝ) * (4 / Real.log 2) * ((n : ℝ) * Real.log n) := by ring
  exact CostIsBigO.of_le_nat hF_mono hO fun I =>
    (geometric_many_to_many_matching_ptas I.1 hε I.2).2.2

/-- **Unconditional non-degenerate joint-hypothesis witness for Theorem 1**:
Constructs a concrete 4-point, 3-color, 2D Euclidean instance `I` (`p₀ = (0,0)` color 0,
`p₁ = (1,0)` color 1, `p₂ = (0,2)` color 2, `p₃ = (3,1)` color 0) satisfying
`HasForeignNeighbor I.toFinset I.cl` and `0 < origOpt I.toFinset I.cl`, and instantiates
`geometric_many_to_many_matching_ptas` at `ε = 1/2`. -/
theorem geometric_many_to_many_matching_witness :
    ∃ (I : IndexedPointSet 2 2 (Fin 3)),
      I.size = 4 ∧
      HasForeignNeighbor I.toFinset I.cl ∧
      0 < origOpt I.toFinset I.cl ∧
      let res := manyToManyMatchingAlgo I (1 / 2)
      IsEdgeCover I.toFinset I.cl (edgesOfIndexList I res.ret) ∧
      edgeCost (edgesOfIndexList I res.ret) ≤ (3 / 2 : ℝ) * origOpt I.toFinset I.cl ∧
      res.time ≤ mainTimeConst 2 (1 / 2) * (4 * Nat.clog 2 4 + 4 + 1) := by
  classical
  let q0 : LpPoint 2 2 := WithLp.toLp 2 ![0, 0]
  let q1 : LpPoint 2 2 := WithLp.toLp 2 ![1, 0]
  let q2 : LpPoint 2 2 := WithLp.toLp 2 ![0, 2]
  let q3 : LpPoint 2 2 := WithLp.toLp 2 ![3, 1]
  have h01 : q0 ≠ q1 := fun h => by
    have := congrArg (fun x : LpPoint 2 2 => x.ofLp 0) h; norm_num [q0, q1] at this
  have h02 : q0 ≠ q2 := fun h => by
    have := congrArg (fun x : LpPoint 2 2 => x.ofLp 1) h; norm_num [q0, q2] at this
  have h03 : q0 ≠ q3 := fun h => by
    have := congrArg (fun x : LpPoint 2 2 => x.ofLp 0) h; norm_num [q0, q3] at this
  have h12 : q1 ≠ q2 := fun h => by
    have := congrArg (fun x : LpPoint 2 2 => x.ofLp 0) h; norm_num [q1, q2] at this
  have h13 : q1 ≠ q3 := fun h => by
    have := congrArg (fun x : LpPoint 2 2 => x.ofLp 0) h; norm_num [q1, q3] at this
  have h23 : q2 ≠ q3 := fun h => by
    have := congrArg (fun x : LpPoint 2 2 => x.ofLp 0) h; norm_num [q2, q3] at this
  let cl : LpPoint 2 2 → Fin 3 := fun x =>
    if x = q1 then 1 else if x = q2 then 2 else 0
  have hcl0 : cl q0 = 0 := by simp [cl, h01, h02]
  have hcl1 : cl q1 = 1 := by simp [cl]
  have hcl2 : cl q2 = 2 := by simp [cl, h12.symm]
  have hcl3 : cl q3 = 0 := by simp [cl, h13.symm, h23.symm]
  let I : IndexedPointSet 2 2 (Fin 3) :=
    { pts := #[q0, q1, q2, q3]
      nodup := by simp [h01, h02, h03, h12, h13, h23]
      cl := cl }
  have hsz : I.size = 4 := by rw [I.size_eq_pts_size]; rfl
  have hmem0 : q0 ∈ I.toFinset := by
    have h := I.pt_mem_toFinset ⟨0, by rw [hsz]; decide⟩
    rwa [I.pt_eq_getElem] at h
  have hmem1 : q1 ∈ I.toFinset := by
    have h := I.pt_mem_toFinset ⟨1, by rw [hsz]; decide⟩
    rwa [I.pt_eq_getElem] at h
  have hfn : HasForeignNeighbor I.toFinset I.cl := by
    rw [hasForeignNeighbor_iff]
    intro x hx
    by_cases hx1 : x = q1
    · subst hx1
      exact ⟨q0, hmem0, by simp [I, hcl0, hcl1]⟩
    · by_cases hx2 : x = q2
      · subst hx2
        exact ⟨q0, hmem0, by simp [I, hcl0, hcl2]⟩
      · exact ⟨q1, hmem1, by simp [I, cl, hx1, hx2]⟩
  have hopt_pos : 0 < origOpt I.toFinset I.cl := by
    obtain ⟨E, hEcov, hEcost⟩ := exists_isEdgeCover_eq_origOpt hfn
    obtain ⟨hEsub, hEend⟩ := isEdgeCover_iff.mp hEcov
    rw [← hEcost]
    have h0ep : q0 ∈ endpoints E := by rw [hEend]; exact hmem0
    obtain ⟨e, heE, _⟩ := mem_endpoints_iff.mp h0ep
    have he_pos : 0 < edgeLen e := by
      have heS := hEsub heE
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet_iff] at heS
        rw [edgeLen_mk]
        exact dist_pos.mpr fun hxy => heS.2.2 (congrArg I.cl hxy)
    have hle : edgeLen e ≤ edgeCost E := by
      rw [edgeCost_eq_sum]
      exact Finset.single_le_sum (f := edgeLen (d := 2) (p := 2))
        (fun e' _ => edgeLen_nonneg e') heE
    linarith
  have hmain := geometric_many_to_many_matching_ptas I (by norm_num : (0 : ℝ) < 1 / 2) hfn
  refine ⟨I, hsz, hfn, hopt_pos, hmain.1, ?_, ?_⟩
  · have h32 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    rw [← h32]; exact hmain.2.1
  · simpa [hsz] using hmain.2.2

end AsymptoticAndWitness

end Papers.arxiv_2402_15837
