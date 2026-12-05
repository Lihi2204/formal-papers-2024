module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, "Extending Stable and
   Popular Matching Algorithms from Bipartite to Arbitrary Instances", arXiv:2409.16173,
   https://arxiv.org/abs/2409.16173. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16173.Defs
public import Papers.arxiv_2409_16173.PopularBasics
public import Papers.arxiv_2409_16173.TanAlgorithm
public import Papers.arxiv_2409_16173.PopularCritical
public import CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian

import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Section 3.3 (Part 2): LP Duality Reduction and Corollary 1 (`MaxW-fPRI`)

Formalizes the linear-programming duality reduction from `MaxW-fPRI` to `Crit-fPRI` and
**Corollary 1** of Gergely Csáji, *Extending Stable and Popular Matching Algorithms from
Bipartite to Arbitrary Instances* (`arXiv:2409.16173`, `main.tex:559-593, 667-670`):

- `IsDualFeasible`, `IsOptimalDual`, `matchingWeight_le_dualSum`: dual LP and weak duality
  (`main.tex:565-583`).
- `exists_optimal_dual_and_maxWeight`: strong LP duality over `ℝ` via
  `Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg` (`CslibFrontier`).
- `isMaxWeightMatching_iff_tight_and_critical`: complementary slackness equivalence between
  maximum-weight fractional-matchings and critical fractional-matchings supported on tight edges
  `E' = {e | y*_u + y*_v = ω(e)}` with critical vertices `C = {v | y*_v > 0}` (`main.tex:585-591`).
- `corollary1_maxWeight_of_dual_and_stable` & `corollary1_maxWeight_popular`: **Corollary 1**
  (`main.tex:668-670`): every finite strict roommates instance with real edge weights `ω` admits a
  half-integral extra-popular (hence popular) maximum-weight fractional-matching.
- `hungarianHalfDual` & `hungarianHalfDual_isOptimalDual`: constructive half-integral optimal LP
  dual for integer edge weights `ω : E → ℤ` via `Cslib.Algorithms.Lean.MaxFlow.hungarian`
  (`hungarian_correct`), feeding directly into polynomial-time computability in `PolyTime.lean`.
-/

public section

namespace Papers.arxiv_2409_16173

open Combinatorics

universe u v

/-! ### Dual LP, Strong Duality, and Complementary Slackness (`main.tex:565-593`) -/

section LPDuality

variable {V : Type u} {E : Type v}

/-- Dual LP feasibility for maximum-weight fractional-matching (`main.tex:577-583`):
`y_v ≥ 0` for all `v ∈ V` and `y_u + y_w ≥ ω(e)` for every edge `e = (u, w)`. -/
structure IsDualFeasible (G : Multigraph V E) (ω : E → ℝ) (y : V → ℝ) : Prop where
  /-- Nonnegativity of dual variables (`y_v ≥ 0`). -/
  nonneg : ∀ v, 0 ≤ y v
  /-- Edge cover constraints (`y_u + y_w ≥ ω(e)`). -/
  cover : ∀ e u w, G.IsLink e u w → ω e ≤ y u + y w

/-- Optimal dual solution `y*` (`main.tex:585`): dual feasible and attained by some
fractional-matching `M₀` with `matchingWeight ω M₀ = ∑ v, y*(v)`. -/
structure IsOptimalDual [Fintype V] [Fintype E] (G : Multigraph V E) (ω : E → ℝ)
    (y : V → ℝ) : Prop extends IsDualFeasible G ω y where
  /-- Existence of a primal fractional-matching achieving `∑ v, y v`. -/
  exists_attaining : ∃ M₀ : E → ℝ, IsFractionalMatching G M₀ ∧
    matchingWeight ω M₀ = ∑ v : V, y v

/-- Incidence matrix `A_{v, e} = 1` if `e` is incident to `v`, else `0`. -/
private noncomputable def incMatrix (G : Multigraph V E) : Matrix V E ℝ := by
  classical
  exact fun v e => if G.Inc e v then 1 else 0

private lemma incMatrix_mulVec [Fintype E] (G : Multigraph V E) (M : E → ℝ) (v : V) :
    Matrix.mulVec (incMatrix G) M v = vertexLoad G M v := by
  classical
  simp only [Matrix.mulVec, dotProduct, incMatrix, vertexLoad_eq, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext e; simp [mem_incEdges]

private lemma vecMul_incMatrix [Fintype V] {G : Multigraph V E} (hG : G.IsLoopless)
    (y : V → ℝ) {e : E} {u w : V} (hlink : G.IsLink e u w) :
    Matrix.vecMul y (incMatrix G) e = y u + y w := by
  classical
  simp only [Matrix.vecMul, dotProduct, incMatrix]
  have hsub : (Finset.univ.filter fun v : V => G.Inc e v) = {u, w} := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Multigraph.inc_iff, hlink.ends_eq, Sym2.mem_iff]
  have hsum : ∑ v : V, y v * (if G.Inc e v then (1 : ℝ) else 0) =
      ∑ v ∈ Finset.univ.filter (fun v : V => G.Inc e v), y v := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
  rw [hsum, hsub, Finset.sum_pair (hG.ne_of_isLink hlink)]

/-- Slack identity relating dual sum and primal weight:
`(∑ v, y v) - matchingWeight ω M = ∑ v, y v * (1 - load_M(v)) + ∑ e, ((y ᵥ* A) e - ω e) * M e`. -/
private lemma dual_primal_slack_identity [Fintype V] [Fintype E] (G : Multigraph V E)
    (ω : E → ℝ) (y : V → ℝ) (M : E → ℝ) :
    (∑ v : V, y v) - matchingWeight ω M =
      (∑ v : V, y v * (1 - vertexLoad G M v)) +
      (∑ e : E, (Matrix.vecMul y (incMatrix G) e - ω e) * M e) := by
  have hbi : ∑ v : V, y v * vertexLoad G M v =
      ∑ e : E, Matrix.vecMul y (incMatrix G) e * M e := by
    simp_rw [← incMatrix_mulVec G M]
    simpa [dotProduct] using Matrix.dotProduct_mulVec y (incMatrix G) M
  rw [matchingWeight_eq]
  have h1 : ∑ v : V, y v * (1 - vertexLoad G M v) =
      (∑ v : V, y v) - ∑ v : V, y v * vertexLoad G M v := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have h2 : ∑ e : E, (Matrix.vecMul y (incMatrix G) e - ω e) * M e =
      (∑ e : E, Matrix.vecMul y (incMatrix G) e * M e) - ∑ e : E, ω e * M e := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => by ring
  linarith

/-- **Weak LP duality** for maximum-weight fractional-matching (`main.tex:567-583`). -/
theorem matchingWeight_le_dualSum [Fintype V] [Fintype E] {G : Multigraph V E} (hG : G.IsLoopless)
    {ω : E → ℝ} {y : V → ℝ} {M : E → ℝ}
    (hM : IsFractionalMatching G M) (hy : IsDualFeasible G ω y) :
    matchingWeight ω M ≤ ∑ v : V, y v := by
  have hid := dual_primal_slack_identity G ω y M
  have h1 : 0 ≤ ∑ v : V, y v * (1 - vertexLoad G M v) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (hy.nonneg v) (sub_nonneg.mpr (hM.vertexLoad_le_one v))
  have h2 : 0 ≤ ∑ e : E, (Matrix.vecMul y (incMatrix G) e - ω e) * M e := by
    refine Finset.sum_nonneg fun e _ => ?_
    obtain ⟨u, w, hlink⟩ := G.exists_isLink e
    rw [vecMul_incMatrix hG y hlink]
    exact mul_nonneg (sub_nonneg.mpr (hy.cover e u w hlink)) (hM.nonneg e)
  linarith

/-- **Strong LP duality** for maximum-weight fractional-matching over `ℝ` (`main.tex:585`),
proved via `Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg` (`CslibFrontier`). -/
theorem exists_optimal_dual_and_maxWeight [Fintype V] [Fintype E] {G : Multigraph V E}
    (hG : G.IsLoopless) (ω : E → ℝ) :
    ∃ (M₀ : E → ℝ) (y : V → ℝ),
      IsMaxWeightMatching G ω M₀ ∧ IsOptimalDual G ω y ∧
      matchingWeight ω M₀ = ∑ v : V, y v := by
  let A := incMatrix G
  let b : V → ℝ := fun _ => 1
  have hP : ∃ x : E → ℝ, 0 ≤ x ∧ Matrix.mulVec A x ≤ b := by
    refine ⟨0, le_refl 0, fun v => ?_⟩
    rw [incMatrix_mulVec]
    have h0 : vertexLoad G (0 : E → ℝ) v = 0 := by simp [vertexLoad_eq]
    rw [h0]; norm_num [b]
  have hD : ∃ y : V → ℝ, 0 ≤ y ∧ ω ≤ Matrix.vecMul y A := by
    let B : ℝ := ∑ e : E, max (ω e) 0
    have hB_nn : 0 ≤ B := Finset.sum_nonneg fun e _ => le_max_right _ _
    refine ⟨fun _ => B, fun _ => hB_nn, fun e => ?_⟩
    obtain ⟨u, w, hlink⟩ := G.exists_isLink e
    rw [vecMul_incMatrix hG (fun _ => B) hlink]
    have hle : max (ω e) 0 ≤ B :=
      Finset.single_le_sum (fun x _ => le_max_right (ω x) 0) (Finset.mem_univ e)
    linarith [le_max_left (ω e) 0]
  obtain ⟨val, ⟨⟨M₀, ⟨hM₀_nn, hM₀_le⟩, hM₀_val⟩, _⟩, ⟨⟨y, ⟨hy_nn, hy_ge⟩, hy_val⟩, _⟩⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg A b ω hP hD
  have hM₀_frac : IsFractionalMatching G M₀ :=
    ⟨hM₀_nn, fun v => by rw [← incMatrix_mulVec]; exact hM₀_le v⟩
  have hy_feas : IsDualFeasible G ω y :=
    ⟨hy_nn, fun e u w hlink => by
      have := hy_ge e
      rwa [vecMul_incMatrix hG y hlink] at this⟩
  have heq : matchingWeight ω M₀ = ∑ v : V, y v := by
    rw [matchingWeight_eq]
    have h1 : ∑ e : E, ω e * M₀ e = ω ⬝ᵥ M₀ := rfl
    have h2 : ∑ v : V, y v = y ⬝ᵥ b := by simp [dotProduct, b]
    dsimp only at hM₀_val hy_val
    rw [h1, h2, hM₀_val, hy_val]
  have hM₀_max : IsMaxWeightMatching G ω M₀ :=
    ⟨hM₀_frac, fun N hN => heq ▸ matchingWeight_le_dualSum hG hN hy_feas⟩
  exact ⟨M₀, y, hM₀_max, ⟨hy_feas, ⟨M₀, hM₀_frac, heq⟩⟩, heq⟩

/-- Tight-edge predicate `y*(u) + y*(w) = ω(e)` (`main.tex:588`). -/
@[expose] def isTightEdge (G : Multigraph V E) (ω : E → ℝ) (y : V → ℝ) (e : E) : Prop :=
  ∀ u w, G.IsLink e u w → y u + y w = ω e

/-- Characterization of tight edges `y u + y w = ω e` across all incident endpoint pairs. -/
theorem isTightEdge_iff (G : Multigraph V E) (ω : E → ℝ) (y : V → ℝ) (e : E) :
    isTightEdge G ω y e ↔ ∀ u w, G.IsLink e u w → y u + y w = ω e := by rfl

/-- Subtype of tight edges `E' := {e ∈ E | y*_u + y*_v = ω(e)}` (`main.tex:588`). -/
abbrev TightEdge (G : Multigraph V E) (ω : E → ℝ) (y : V → ℝ) :=
  { e : E // isTightEdge G ω y e }

/-- Critical vertex set `C := {v ∈ V | y*_v > 0}` induced by an optimal dual `y*`
(`main.tex:588`). -/
noncomputable def critVertices [Fintype V] (y : V → ℝ) : Finset V := by
  classical
  exact Finset.univ.filter fun v => 0 < y v

theorem mem_critVertices [Fintype V] {y : V → ℝ} {v : V} :
    v ∈ critVertices y ↔ 0 < y v := by
  classical
  simp [critVertices]

/-- **Complementary slackness characterization (`main.tex:586-591`)**: given an optimal dual `y*`,
a fractional-matching `M` has maximum weight iff every positive edge of `M` is tight and `M`
saturates every vertex in `critVertices y*`. -/
theorem isMaxWeightMatching_iff_tight_and_critical [Fintype V] [Fintype E]
    {G : Multigraph V E} (hG : G.IsLoopless) {ω : E → ℝ} {y : V → ℝ}
    (hy : IsOptimalDual G ω y) {M : E → ℝ} (hM : IsFractionalMatching G M) :
    IsMaxWeightMatching G ω M ↔
      (∀ e, 0 < M e → isTightEdge G ω y e) ∧ IsCriticalMatching G (critVertices y) M := by
  obtain ⟨M₀, hM₀_frac, hM₀_eq⟩ := hy.exists_attaining
  have hmax_iff : IsMaxWeightMatching G ω M ↔ matchingWeight ω M = ∑ v : V, y v := by
    constructor
    · intro hmax
      exact le_antisymm (matchingWeight_le_dualSum hG hM hy.toIsDualFeasible)
        (hM₀_eq ▸ hmax.max_weight M₀ hM₀_frac)
    · intro heq
      exact ⟨hM, fun N hN => heq ▸ matchingWeight_le_dualSum hG hN hy.toIsDualFeasible⟩
  rw [hmax_iff]
  have hid := dual_primal_slack_identity G ω y M
  have hterm1 : ∀ v : V, 0 ≤ y v * (1 - vertexLoad G M v) := fun v =>
    mul_nonneg (hy.nonneg v) (sub_nonneg.mpr (hM.vertexLoad_le_one v))
  have hterm2 : ∀ e : E, 0 ≤ (Matrix.vecMul y (incMatrix G) e - ω e) * M e := fun e => by
    obtain ⟨u, w, hlink⟩ := G.exists_isLink e
    rw [vecMul_incMatrix hG y hlink]
    exact mul_nonneg (sub_nonneg.mpr (hy.cover e u w hlink)) (hM.nonneg e)
  constructor
  · intro heq
    have h1nn : 0 ≤ ∑ v : V, y v * (1 - vertexLoad G M v) :=
      Finset.sum_nonneg fun v _ => hterm1 v
    have h2nn : 0 ≤ ∑ e : E, (Matrix.vecMul y (incMatrix G) e - ω e) * M e :=
      Finset.sum_nonneg fun e _ => hterm2 e
    have hsum1 : ∑ v : V, y v * (1 - vertexLoad G M v) = 0 := by linarith
    have hsum2 : ∑ e : E, (Matrix.vecMul y (incMatrix G) e - ω e) * M e = 0 := by linarith
    have hz1 := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hterm1 v)).mp hsum1
    have hz2 := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => hterm2 e)).mp hsum2
    refine ⟨fun e hMe u w hlink => ?_, ⟨hM, fun v hv => ?_⟩⟩
    · have hze := hz2 e (Finset.mem_univ e)
      rw [vecMul_incMatrix hG y hlink] at hze
      rcases mul_eq_zero.mp hze with hsub | hM0
      · linarith
      · linarith
    · have hzv := hz1 v (Finset.mem_univ v)
      have hyv : 0 < y v := mem_critVertices.mp hv
      rcases mul_eq_zero.mp hzv with hy0 | h1
      · linarith
      · rw [isSaturated_iff]; linarith
  · rintro ⟨htight, hcrit⟩
    have hsum1 : ∑ v : V, y v * (1 - vertexLoad G M v) = 0 := by
      refine Finset.sum_eq_zero fun v _ => ?_
      rcases eq_or_lt_of_le (hy.nonneg v) with h0 | hpos
      · rw [← h0, zero_mul]
      · have hsat := (isSaturated_iff G M v).mp (hcrit.saturates v (mem_critVertices.mpr hpos))
        rw [hsat]; ring
    have hsum2 : ∑ e : E, (Matrix.vecMul y (incMatrix G) e - ω e) * M e = 0 := by
      refine Finset.sum_eq_zero fun e _ => ?_
      rcases eq_or_lt_of_le (hM.nonneg e) with h0 | hpos
      · rw [← h0, mul_zero]
      · obtain ⟨u, w, hlink⟩ := G.exists_isLink e
        rw [vecMul_incMatrix hG y hlink, htight e hpos u w hlink]; ring
    linarith

/-- Restricted strict roommates instance on the tight subgraph `E'` (`main.tex:588`). -/
def tightInstance (I : StrictRoommatesInstance V E) (ω : E → ℝ) (y : V → ℝ) :
    StrictRoommatesInstance V (TightEdge I.graph ω y) where
  graph := copyMultigraph I.graph Subtype.val
  loopless := copyMultigraph_isLoopless I.loopless Subtype.val
  pref v e := I.pref v e.1
  pref_nonneg v e he := I.pref_nonneg v e.1 ((copyMultigraph_inc I.graph Subtype.val e v).mp he)
  prefEmpty := I.prefEmpty
  prefEmpty_nonpos := I.prefEmpty_nonpos
  pref_strict v e₁ e₂ h1 h2 hne :=
    I.pref_strict v e₁.1 e₂.1 ((copyMultigraph_inc I.graph Subtype.val e₁ v).mp h1)
      ((copyMultigraph_inc I.graph Subtype.val e₂ v).mp h2) (fun h => hne (Subtype.ext h))
  prefEmpty_lt_pref v e he :=
    I.prefEmpty_lt_pref v e.1 ((copyMultigraph_inc I.graph Subtype.val e v).mp he)

theorem tightInstance_isLink (I : StrictRoommatesInstance V E) (ω : E → ℝ) (y : V → ℝ)
    {e : TightEdge I.graph ω y} {u w : V} :
    (tightInstance I ω y).graph.IsLink e u w ↔ I.graph.IsLink e.1 u w :=
  copyMultigraph_isLink I.graph Subtype.val e u w

theorem tightInstance_pref_eq (I : StrictRoommatesInstance V E) (ω : E → ℝ) (y : V → ℝ)
    (v : V) (e : TightEdge I.graph ω y) :
    (tightInstance I ω y).pref v e = I.pref v e.1 := by rfl

/-- Zero-extension of a matching on the tight subgraph `E'` back to `E`. -/
noncomputable def extendTight (G : Multigraph V E) (ω : E → ℝ) (y : V → ℝ)
    (M' : TightEdge G ω y → ℝ) : E → ℝ := by
  classical
  exact fun e => if h : isTightEdge G ω y e then M' ⟨e, h⟩ else 0

theorem extendTight_of_tight {G : Multigraph V E} {ω : E → ℝ} {y : V → ℝ}
    (M' : TightEdge G ω y → ℝ) {e : E} (h : isTightEdge G ω y e) :
    extendTight G ω y M' e = M' ⟨e, h⟩ := by
  classical simp [extendTight, h]

theorem extendTight_of_not_tight {G : Multigraph V E} {ω : E → ℝ} {y : V → ℝ}
    (M' : TightEdge G ω y → ℝ) {e : E} (h : ¬ isTightEdge G ω y e) :
    extendTight G ω y M' e = 0 := by
  classical simp [extendTight, h]

/-- Restriction of a matching on `E` to the tight subgraph `E'`. -/
def restrictTight (G : Multigraph V E) (ω : E → ℝ) (y : V → ℝ) (M : E → ℝ) :
    TightEdge G ω y → ℝ :=
  fun e => M e.1

private lemma extendTight_eq_metaProjection
    {G : Multigraph V E} {ω : E → ℝ} {y : V → ℝ} [Fintype (TightEdge G ω y)]
    (M' : TightEdge G ω y → ℝ) :
    extendTight G ω y M' = metaProjection Subtype.val M' := by
  classical
  funext e
  rw [metaProjection_eq]
  unfold extendTight
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨e, h⟩ : TightEdge G ω y)]
    · intro c hc hne
      exact absurd (Subtype.ext (Finset.mem_filter.mp hc).2) hne
    · intro hnot
      exact absurd (by simp : (⟨e, h⟩ : TightEdge G ω y) ∈ Finset.univ.filter fun x => x.1 = e) hnot
  · exact (Finset.sum_eq_zero fun c hc => by
      have heq : c.1 = e := (Finset.mem_filter.mp hc).2
      exact absurd (heq ▸ c.2) h).symm

private lemma vertexLoad_restrictTight [Fintype E]
    {G : Multigraph V E} {ω : E → ℝ} {y : V → ℝ} [Fintype (TightEdge G ω y)]
    {M : E → ℝ}
    (hsupp : ∀ e, 0 < M e → isTightEdge G ω y e) (hnn : ∀ e, 0 ≤ M e) (v : V) :
    vertexLoad (copyMultigraph G Subtype.val) (restrictTight G ω y M) v = vertexLoad G M v := by
  have heq : M = extendTight G ω y (restrictTight G ω y M) := by
    classical
    funext e
    unfold extendTight restrictTight
    split_ifs with h
    · rfl
    · by_contra hne
      exact h (hsupp e (lt_of_le_of_ne (hnn e) (Ne.symm hne)))
  conv_rhs => rw [heq, extendTight_eq_metaProjection]
  rw [vertexLoad_metaProjection]

private lemma tight_pairing_restrict [Fintype V] [Fintype E]
    {I : StrictRoommatesInstance V E} {ω : E → ℝ} {y : V → ℝ}
    [Fintype (TightEdge I.graph ω y)]
    {M' N' : TightEdge I.graph ω y → ℝ}
    {φ : V → Option E → Option E → ℝ}
    (hφ : IsSensiblePairing I.graph (extendTight I.graph ω y M') (extendTight I.graph ω y N') φ) :
    let φ' : V → Option (TightEdge I.graph ω y) → Option (TightEdge I.graph ω y) → ℝ :=
      fun w x z => φ w (x.map Subtype.val) (z.map Subtype.val)
    IsSensiblePairing (tightInstance I ω y).graph M' N' φ' ∧
    (tightInstance I ω y).deltaPairing φ' = I.deltaPairing φ := by
  classical
  let G' := (tightInstance I ω y).graph
  let M := extendTight I.graph ω y M'
  let N := extendTight I.graph ω y N'
  let φ' : V → Option (TightEdge I.graph ω y) → Option (TightEdge I.graph ω y) → ℝ :=
    fun w x z => φ w (x.map Subtype.val) (z.map Subtype.val)
  have hM_zero : ∀ e, ¬ isTightEdge I.graph ω y e → M e = 0 := fun e h => by
    simp only [M, extendTight, h, ↓reduceDIte]
  have hN_zero : ∀ e, ¬ isTightEdge I.graph ω y e → N e = 0 := fun e h => by
    simp only [N, extendTight, h, ↓reduceDIte]
  have hφ_zero_L : ∀ w e, I.graph.Inc e w → ¬ isTightEdge I.graph ω y e →
      ∀ z ∈ optIncEdges I.graph w, φ w (some e) z = 0 := by
    intro w e he hnt
    have hsum := hφ.row_edge w e ((mem_incEdges I.graph).mpr he)
    change _ = M e at hsum
    rw [hM_zero e hnt] at hsum
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun z hz => hφ.nonneg w (some e) ((some_mem_optIncEdges I.graph).mpr he) z hz)).mp hsum
  have hφ_zero_R : ∀ w f, I.graph.Inc f w → ¬ isTightEdge I.graph ω y f →
      ∀ x ∈ optIncEdges I.graph w, φ w x (some f) = 0 := by
    intro w f hf hnt
    have hsum := hφ.col_edge w f ((mem_incEdges I.graph).mpr hf)
    change _ = N f at hsum
    rw [hN_zero f hnt] at hsum
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun x hx => hφ.nonneg w x hx (some f) ((some_mem_optIncEdges I.graph).mpr hf))).mp hsum
  -- Express tight-edge sums via `Finset.sum_bij`.
  have hsum_inc_eq : ∀ (w : V) (g : E → ℝ),
      (∀ e, I.graph.Inc e w → ¬ isTightEdge I.graph ω y e → g e = 0) →
      ∑ c ∈ incEdges G' w, g c.1 = ∑ e ∈ incEdges I.graph w, g e := by
    intro w g hzero
    rw [← Finset.sum_filter_of_ne (p := isTightEdge I.graph ω y)
      (fun e he hne => by by_contra hnt; exact hne (hzero e ((mem_incEdges I.graph).mp he) hnt))]
    refine Finset.sum_bij (fun c _ => c.1)
      (fun c hc => Finset.mem_filter.mpr
        ⟨(mem_incEdges I.graph).mpr
          ((copyMultigraph_inc I.graph Subtype.val c w).mp ((mem_incEdges G').mp hc)), c.2⟩)
      (fun a _ b _ h => Subtype.ext h)
      (fun e he => by
        obtain ⟨heI, het⟩ := Finset.mem_filter.mp he
        exact ⟨⟨e, het⟩, (mem_incEdges G').mpr
          ((copyMultigraph_inc I.graph Subtype.val ⟨e, het⟩ w).mpr ((mem_incEdges I.graph).mp heI)),
          rfl⟩)
      (fun _ _ => rfl)
  have hsum_opt : ∀ (w : V) (g : Option E → ℝ),
      (∀ e, I.graph.Inc e w → ¬ isTightEdge I.graph ω y e → g (some e) = 0) →
      ∑ x ∈ optIncEdges G' w, g (x.map Subtype.val) = ∑ x ∈ optIncEdges I.graph w, g x := by
    intro w g hzero
    rw [sum_optIncEdges, sum_optIncEdges]
    dsimp only [Option.map_none, Option.map_some]
    congr 1
    exact hsum_inc_eq w (fun e => g (some e)) hzero
  have hloadM : ∀ w, vertexLoad G' M' w = vertexLoad I.graph M w := fun w => by
    change vertexLoad (copyMultigraph I.graph Subtype.val) M' w = _
    rw [← vertexLoad_metaProjection I.graph Subtype.val M', ← extendTight_eq_metaProjection]
  have hloadN : ∀ w, vertexLoad G' N' w = vertexLoad I.graph N w := fun w => by
    change vertexLoad (copyMultigraph I.graph Subtype.val) N' w = _
    rw [← vertexLoad_metaProjection I.graph Subtype.val N', ← extendTight_eq_metaProjection]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro w x hx z hz
    refine hφ.nonneg w (x.map Subtype.val) ?_ (z.map Subtype.val) ?_
    · cases x with
      | none => exact none_mem_optIncEdges _ _
      | some c =>
        exact (some_mem_optIncEdges I.graph).mpr
          ((copyMultigraph_inc I.graph Subtype.val c w).mp ((some_mem_optIncEdges G').mp hx))
    · cases z with
      | none => exact none_mem_optIncEdges _ _
      | some c =>
        exact (some_mem_optIncEdges I.graph).mpr
          ((copyMultigraph_inc I.graph Subtype.val c w).mp ((some_mem_optIncEdges G').mp hz))
  · intro w c hc
    have hinc : I.graph.Inc c.1 w :=
      (copyMultigraph_inc I.graph Subtype.val c w).mp ((mem_incEdges G').mp hc)
    have h1 := hsum_opt w (fun z => φ w (some c.1) z) (fun f hf hnt =>
      hφ_zero_R w f hf hnt (some c.1) ((some_mem_optIncEdges I.graph).mpr hinc))
    change ∑ z ∈ optIncEdges G' w, φ w (some c.1) (z.map Subtype.val) = M' c
    rw [h1, hφ.row_edge w c.1 ((mem_incEdges I.graph).mpr hinc)]
    simp only [extendTight, c.2, ↓reduceDIte]
  · intro w c hc
    have hinc : I.graph.Inc c.1 w :=
      (copyMultigraph_inc I.graph Subtype.val c w).mp ((mem_incEdges G').mp hc)
    have h1 := hsum_opt w (fun x => φ w x (some c.1)) (fun e he hnt =>
      hφ_zero_L w e he hnt (some c.1) ((some_mem_optIncEdges I.graph).mpr hinc))
    change ∑ x ∈ optIncEdges G' w, φ w (x.map Subtype.val) (some c.1) = N' c
    rw [h1, hφ.col_edge w c.1 ((mem_incEdges I.graph).mpr hinc)]
    simp only [extendTight, c.2, ↓reduceDIte]
  · intro w hpos
    change 0 < ∑ z ∈ optIncEdges G' w, φ w none (z.map Subtype.val) at hpos
    rw [hsum_opt w (fun z => φ w none z) (fun f hf hnt =>
      hφ_zero_R w f hf hnt none (none_mem_optIncEdges I.graph w))] at hpos
    change vertexLoad G' M' w < 1
    rw [hloadM w]; exact hφ.sens3 w hpos
  · intro w hpos
    change 0 < ∑ x ∈ optIncEdges G' w, φ w (x.map Subtype.val) none at hpos
    rw [hsum_opt w (fun x => φ w x none) (fun e he hnt =>
      hφ_zero_L w e he hnt none (none_mem_optIncEdges I.graph w))] at hpos
    change vertexLoad G' N' w < 1
    rw [hloadN w]; exact hφ.sens4 w hpos
  · intro c u w hlink
    exact hφ.sens5 c.1 u w ((copyMultigraph_isLink I.graph Subtype.val c u w).mp hlink)
  · simp only [StrictRoommatesInstance.deltaPairing_eq, StrictRoommatesInstance.voteOfPairing_eq]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hvote_eq : ∀ x ∈ optIncEdges G' w, ∀ z ∈ optIncEdges G' w,
        (tightInstance I ω y).vote w x z = I.vote w (x.map Subtype.val) (z.map Subtype.val) := by
      intro x hx z hz
      cases x with
      | none =>
        cases z with
        | none => simp [StrictRoommatesInstance.vote_self]
        | some c => simp [StrictRoommatesInstance.vote_none_some]
      | some c₁ =>
        cases z with
        | none => simp [StrictRoommatesInstance.vote_some_none]
        | some c₂ =>
          dsimp only [Option.map_some]
          rcases lt_trichotomy (I.pref w c₁.1) (I.pref w c₂.1) with hlt | heq | hgt
          · rw [(tightInstance I ω y).vote_eq_neg_one_of_lt hlt,
              I.vote_eq_neg_one_of_lt hlt]
          · have hinc1 : I.graph.Inc c₁.1 w :=
              (copyMultigraph_inc I.graph Subtype.val c₁ w).mp ((some_mem_optIncEdges G').mp hx)
            have hinc2 : I.graph.Inc c₂.1 w :=
              (copyMultigraph_inc I.graph Subtype.val c₂ w).mp ((some_mem_optIncEdges G').mp hz)
            have hc_eq : c₁ = c₂ := Subtype.ext (by
              by_contra hne; exact I.pref_strict w c₁.1 c₂.1 hinc1 hinc2 hne heq)
            subst hc_eq; simp [StrictRoommatesInstance.vote_self]
          · rw [(tightInstance I ω y).vote_eq_one_of_lt hgt, I.vote_eq_one_of_lt hgt]
    calc
      ∑ x ∈ optIncEdges G' w, ∑ z ∈ optIncEdges G' w,
          φ w (x.map Subtype.val) (z.map Subtype.val) * (tightInstance I ω y).vote w x z
        = ∑ x ∈ optIncEdges G' w, ∑ z ∈ optIncEdges G' w,
            φ w (x.map Subtype.val) (z.map Subtype.val) *
              I.vote w (x.map Subtype.val) (z.map Subtype.val) :=
          Finset.sum_congr rfl fun x hx =>
            Finset.sum_congr rfl fun z hz => by rw [hvote_eq x hx z hz]
      _ = ∑ x ∈ optIncEdges I.graph w, ∑ z ∈ optIncEdges I.graph w, φ w x z * I.vote w x z := by
          have hinner : ∀ x ∈ optIncEdges G' w,
              ∑ z ∈ optIncEdges G' w,
                φ w (x.map Subtype.val) (z.map Subtype.val) *
                  I.vote w (x.map Subtype.val) (z.map Subtype.val) =
              ∑ z ∈ optIncEdges I.graph w,
                φ w (x.map Subtype.val) z * I.vote w (x.map Subtype.val) z := by
            intro x hx
            refine hsum_opt w (fun z => φ w (x.map Subtype.val) z * I.vote w (x.map Subtype.val) z)
              fun f hf hnt => ?_
            have hxI : x.map Subtype.val ∈ optIncEdges I.graph w := by
              cases x with
              | none => exact none_mem_optIncEdges _ _
              | some c =>
                exact (some_mem_optIncEdges I.graph).mpr
                  ((copyMultigraph_inc I.graph Subtype.val c w).mp
                    ((some_mem_optIncEdges G').mp hx))
            rw [hφ_zero_R w f hf hnt _ hxI, zero_mul]
          rw [Finset.sum_congr rfl hinner]
          refine hsum_opt w (fun x => ∑ z ∈ optIncEdges I.graph w, φ w x z * I.vote w x z)
            fun e he hnt => Finset.sum_eq_zero fun z hz => by
              rw [hφ_zero_L w e he hnt z hz, zero_mul]

/-- **Corollary 1 (`MaxW-fPRI`, parameterized by any optimal dual `y*` and any stable half-matching
`M'` of the `Crit-fPRI` instance on the tight subgraph, `main.tex:668-670`)**:
extending `metaProjection critCopyProj M'` by `0` outside the tight subgraph yields a half-integral
extra-popular (hence popular) maximum-weight fractional-matching of `I`. -/
theorem corollary1_maxWeight_of_dual_and_stable [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E) (ω : E → ℝ) {y : V → ℝ}
    (hy : IsOptimalDual I.graph ω y)
    [Fintype (TightEdge I.graph ω y)]
    {orient : TightEdge I.graph ω y → V}
    (horient : ∀ e, (tightInstance I ω y).graph.Inc e (orient e))
    {M' : CritCopy (tightInstance I ω y).graph (critVertices y) orient → ℝ}
    [Fintype (CritCopy (tightInstance I ω y).graph (critVertices y) orient)]
    (hM'_half : IsHalfMatching
      (critCopyInstance (tightInstance I ω y) (critVertices y) orient).graph M')
    (hM'_stab : RoommatesInstance.IsWeaklyStable
      (critCopyInstance (tightInstance I ω y) (critVertices y) orient).toRoommatesInstance M') :
    let M := extendTight I.graph ω y (metaProjection critCopyProj M')
    IsHalfMatching I.graph M ∧
    I.IsExtraPopularMaxWeight ω M ∧
    I.IsPopularMaxWeight ω M := by
  classical
  let I' := tightInstance I ω y
  let C := critVertices y
  -- Existence of a critical fractional-matching on the tight subgraph from `hy.exists_attaining`.
  have hex_crit : ∃ N₀, IsCriticalMatching I'.graph C N₀ := by
    obtain ⟨M₀, hM₀_frac, hM₀_eq⟩ := hy.exists_attaining
    have hM₀_max : IsMaxWeightMatching I.graph ω M₀ :=
      ⟨hM₀_frac, fun N hN => hM₀_eq ▸ matchingWeight_le_dualSum I.loopless hN hy.toIsDualFeasible⟩
    have ⟨htight, hcrit⟩ :=
      (isMaxWeightMatching_iff_tight_and_critical I.loopless hy hM₀_frac).mp hM₀_max
    refine ⟨restrictTight I.graph ω y M₀,
      ⟨fun e => hM₀_frac.nonneg e.1, fun v => ?_⟩, fun v hv => ?_⟩
    · change vertexLoad (copyMultigraph I.graph Subtype.val) (restrictTight I.graph ω y M₀) v ≤ 1
      rw [vertexLoad_restrictTight htight hM₀_frac.nonneg v]
      exact hM₀_frac.vertexLoad_le_one v
    · rw [isSaturated_iff]
      change vertexLoad (copyMultigraph I.graph Subtype.val) (restrictTight I.graph ω y M₀) v = 1
      rw [vertexLoad_restrictTight htight hM₀_frac.nonneg v]
      exact (isSaturated_iff I.graph M₀ v).mp (hcrit.saturates v hv)
  obtain ⟨hMT_half, hMT_extra, _⟩ :=
    thm_popcrit_of_stable I' C horient hM'_half hM'_stab hex_crit
  let MT := metaProjection critCopyProj M'
  let M := extendTight I.graph ω y MT
  have hM_half : IsHalfMatching I.graph M := by
    rw [show M = metaProjection Subtype.val MT from extendTight_eq_metaProjection MT]
    exact isHalfMatching_metaProjection I.graph Subtype.val hMT_half
  have hM_max : IsMaxWeightMatching I.graph ω M := by
    rw [isMaxWeightMatching_iff_tight_and_critical I.loopless hy hM_half.toFractional]
    refine ⟨fun e hpos => ?_, ⟨hM_half.toFractional, fun v hv => ?_⟩⟩
    · by_contra hnt
      simp only [M, extendTight, hnt, ↓reduceDIte] at hpos; linarith
    · rw [show M = metaProjection Subtype.val MT from extendTight_eq_metaProjection MT,
        isSaturated_metaProjection_iff]
      exact hMT_extra.toCritical.saturates v hv
  have hM_extra : I.IsExtraPopularMaxWeight ω M := by
    refine ⟨hM_max, fun N hN φ hφ => ?_⟩
    have ⟨hN_tight, hN_crit⟩ :=
      (isMaxWeightMatching_iff_tight_and_critical I.loopless hy hN.toFractional).mp hN
    let NT := restrictTight I.graph ω y N
    have hN_eq : N = extendTight I.graph ω y NT := by
      funext e; unfold extendTight NT restrictTight
      split_ifs with h
      · rfl
      · by_contra hne
        exact h (hN_tight e (lt_of_le_of_ne (hN.toFractional.nonneg e) (Ne.symm hne)))
    have hNT_crit : IsCriticalMatching I'.graph C NT := by
      refine ⟨⟨fun e => hN.toFractional.nonneg e.1, fun v => ?_⟩, fun v hv => ?_⟩
      · change vertexLoad (copyMultigraph I.graph Subtype.val) NT v ≤ 1
        rw [vertexLoad_restrictTight hN_tight hN.toFractional.nonneg v]
        exact hN.toFractional.vertexLoad_le_one v
      · rw [isSaturated_iff]
        change vertexLoad (copyMultigraph I.graph Subtype.val) NT v = 1
        rw [vertexLoad_restrictTight hN_tight hN.toFractional.nonneg v]
        exact (isSaturated_iff I.graph N v).mp (hN_crit.saturates v hv)
    have hφ_ext : IsSensiblePairing I.graph (extendTight I.graph ω y MT)
        (extendTight I.graph ω y NT) φ := by rwa [← hN_eq]
    obtain ⟨hφ', hdelta_eq⟩ := tight_pairing_restrict hφ_ext
    rw [← hdelta_eq]
    exact hMT_extra.margin_nonneg NT hNT_crit _ hφ'
  exact ⟨hM_half, hM_extra, hM_extra.isPopularMaxWeight⟩

/-- **Corollary 1 (`MaxW-fPRI`, `main.tex:668-670`)**: every finite strict roommates instance with
real edge weights `ω` admits a half-integral extra-popular (hence popular) maximum-weight
fractional-matching. See `PolyTime.lean` for polynomial-time computability on integer weights. -/
theorem corollary1_maxWeight_popular [Fintype V] [Fintype E]
    (I : StrictRoommatesInstance V E) (ω : E → ℝ) :
    ∃ M : E → ℝ,
      IsHalfMatching I.graph M ∧
      I.IsExtraPopularMaxWeight ω M ∧
      I.IsPopularMaxWeight ω M := by
  classical
  obtain ⟨_, y, _, hy, _⟩ := exists_optimal_dual_and_maxWeight I.loopless ω
  let I' := tightInstance I ω y
  let orient : TightEdge I.graph ω y → V := fun e => (I'.graph.exists_isLink e).choose
  have horient : ∀ e, I'.graph.Inc e (orient e) := fun e =>
    inc_left_of_isLink (I'.graph.exists_isLink e).choose_spec.choose_spec
  let J := critCopyInstance I' (critVertices y) orient
  let M' := tanHalfMatching J
  exact ⟨extendTight I.graph ω y (metaProjection critCopyProj M'),
    corollary1_maxWeight_of_dual_and_stable I ω hy horient
      (tanHalfMatching_isHalfMatching J) (tanHalfMatching_isWeaklyStable J)⟩

end LPDuality

/-! ### Constructive Optimal LP Dual for Integer Weights via CslibFrontier Hungarian Algorithm -/

section ConstructiveHungarianDual

open Cslib.Algorithms.Lean.MaxFlow

/-- Maximum nonnegative integer edge weight between vertices `u` and `w` in `G` (`0` if none or
all negative). -/
noncomputable def maxWeightBetween {n : ℕ} {E : Type v} [Fintype E]
    (G : Multigraph (Fin n) E) (ω : E → ℤ) (u w : Fin n) : ℤ := by
  classical
  exact (Finset.univ.filter fun e : E => G.IsLink e u w).fold max 0 ω

/-- Symmetric integer bipartite cost matrix `c(u, w) = -maxWeightBetween G ω u w ≤ 0` for
computing a half-integral optimal LP dual via the Hungarian algorithm. -/
noncomputable def symCostMatrix {n : ℕ} {E : Type v} [Fintype E]
    (G : Multigraph (Fin n) E) (ω : E → ℤ) (p : Fin n × Fin n) : ℤ :=
  -maxWeightBetween G ω p.1 p.2

theorem symCostMatrix_eq {n : ℕ} {E : Type v} [Fintype E]
    (G : Multigraph (Fin n) E) (ω : E → ℤ) (u w : Fin n) :
    symCostMatrix G ω (u, w) = -maxWeightBetween G ω u w := by rfl

/-- Constructive half-integral LP dual `y*(u) = -(y_H(u) + z_H(u)) / 2` produced by running
`Cslib.Algorithms.Lean.MaxFlow.hungarian` on `symCostMatrix G ω`. -/
noncomputable def hungarianHalfDual {n : ℕ} {E : Type v} [Fintype E]
    (G : Multigraph (Fin n) E) (ω : E → ℤ) (u : Fin n) : ℝ :=
  -(((hungarian (symCostMatrix G ω)).y u + (hungarian (symCostMatrix G ω)).z u : ℤ) : ℝ) / 2

theorem hungarianHalfDual_eq {n : ℕ} {E : Type v} [Fintype E]
    (G : Multigraph (Fin n) E) (ω : E → ℤ) (u : Fin n) :
    hungarianHalfDual G ω u =
      -(((hungarian (symCostMatrix G ω)).y u + (hungarian (symCostMatrix G ω)).z u : ℤ) : ℝ) / 2 :=
  by rfl

theorem maxWeightBetween_eq_of_bounds {n : ℕ} {E : Type v} [Fintype E]
    (G : Multigraph (Fin n) E) (ω : E → ℤ) (u w : Fin n) {m : ℤ}
    (h0 : 0 ≤ m) (hge : ∀ e : E, G.IsLink e u w → ω e ≤ m)
    (hle : m = 0 ∨ ∃ e : E, G.IsLink e u w ∧ m = ω e) :
    maxWeightBetween G ω u w = m := by
  classical
  have h1 : maxWeightBetween G ω u w ≤ m := by
    unfold maxWeightBetween
    have hmem : ∀ e ∈ Finset.univ.filter (fun e : E => G.IsLink e u w), ω e ≤ m :=
      fun e he => hge e (Finset.mem_filter.mp he).2
    generalize Finset.univ.filter (fun e : E => G.IsLink e u w) = S at hmem ⊢
    induction S using Finset.induction with
    | empty => simpa using h0
    | insert a s ha ih =>
      rw [Finset.fold_insert ha]
      exact max_le (hmem a (Finset.mem_insert_self ..))
        (ih fun e he => hmem e (Finset.mem_insert_of_mem he))
  have h2 : m ≤ maxWeightBetween G ω u w := by
    rcases hle with rfl | ⟨e, hlink, rfl⟩
    · unfold maxWeightBetween
      induction (Finset.univ.filter fun e : E => G.IsLink e u w) using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_trans ih (le_max_right _ _)
    · unfold maxWeightBetween
      have hmem : e ∈ Finset.univ.filter (fun x : E => G.IsLink x u w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlink⟩
      generalize Finset.univ.filter (fun x : E => G.IsLink x u w) = S at hmem ⊢
      induction S using Finset.induction with
      | empty => exact absurd hmem (Finset.notMem_empty _)
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]
        rcases Finset.mem_insert.mp hmem with rfl | hs
        · exact le_max_left _ _
        · exact le_trans (ih hs) (le_max_right _ _)
  exact le_antisymm h1 h2

private lemma zero_le_maxWeightBetween {n : ℕ} {E : Type v} [Fintype E]
    (G : Multigraph (Fin n) E) (ω : E → ℤ) (u w : Fin n) :
    0 ≤ maxWeightBetween G ω u w := by
  classical
  unfold maxWeightBetween
  induction (Finset.univ.filter fun e : E => G.IsLink e u w) using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_trans ih (le_max_right _ _)

private lemma le_maxWeightBetween_of_isLink {n : ℕ} {E : Type v} [Fintype E]
    {G : Multigraph (Fin n) E} {ω : E → ℤ} {e : E} {u w : Fin n} (h : G.IsLink e u w) :
    ω e ≤ maxWeightBetween G ω u w := by
  classical
  unfold maxWeightBetween
  have hmem : e ∈ Finset.univ.filter (fun x : E => G.IsLink x u w) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  generalize hs : (Finset.univ.filter fun x : E => G.IsLink x u w) = S at hmem ⊢
  clear hs
  induction S using Finset.induction with
  | empty => exact absurd hmem (Finset.notMem_empty _)
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.mp hmem with rfl | hs
    · exact le_max_left _ _
    · exact le_trans (ih hs) (le_max_right _ _)

private lemma maxWeightBetween_symm {n : ℕ} {E : Type v} [Fintype E]
    (G : Multigraph (Fin n) E) (ω : E → ℤ) (u w : Fin n) :
    maxWeightBetween G ω u w = maxWeightBetween G ω w u := by
  classical
  unfold maxWeightBetween
  congr 1; ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

private lemma maxWeightBetween_diag {n : ℕ} {E : Type v} [Fintype E]
    {G : Multigraph (Fin n) E} (hG : G.IsLoopless) (ω : E → ℤ) (u : Fin n) :
    maxWeightBetween G ω u u = 0 := by
  classical
  unfold maxWeightBetween
  have hempty : (Finset.univ.filter fun e : E => G.IsLink e u u) = ∅ := by
    ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro h; exact hG.ne_of_isLink h rfl
  rw [hempty]; rfl

private lemma exists_edge_of_maxWeightBetween_pos {n : ℕ} {E : Type v} [Fintype E]
    {G : Multigraph (Fin n) E} {ω : E → ℤ} {u w : Fin n} (hpos : 0 < maxWeightBetween G ω u w) :
    ∃ e : E, G.IsLink e u w ∧ ω e = maxWeightBetween G ω u w := by
  classical
  unfold maxWeightBetween at hpos ⊢
  generalize hs : (Finset.univ.filter fun e : E => G.IsLink e u w) = S at hpos ⊢
  have hmem_link : ∀ e ∈ S, G.IsLink e u w := fun e he => by
    rw [← hs] at he; exact (Finset.mem_filter.mp he).2
  clear hs
  revert hpos hmem_link
  induction S using Finset.induction with
  | empty => intro hpos _; simp at hpos
  | insert a s ha ih =>
    intro hpos hmem_link
    rw [Finset.fold_insert ha] at hpos ⊢
    rcases le_total (ω a) (s.fold max 0 ω) with hle | hge
    · rw [max_eq_right hle] at hpos ⊢
      obtain ⟨e, he_link, he_eq⟩ := ih hpos (fun x hx => hmem_link x (Finset.mem_insert_of_mem hx))
      exact ⟨e, he_link, he_eq⟩
    · rw [max_eq_left hge]
      exact ⟨a, hmem_link a (Finset.mem_insert_self _ _), rfl⟩

/-- **Correctness of the Hungarian half-integral LP dual**: for any loopless multigraph on `Fin n`
and integer edge weights `ω : E → ℤ`, `hungarianHalfDual G ω` is an optimal dual solution to the
maximum-weight fractional-matching LP. -/
theorem hungarianHalfDual_isOptimalDual {n : ℕ} {E : Type v} [Fintype E]
    {G : Multigraph (Fin n) E} (hG : G.IsLoopless) (ω : E → ℤ) :
    IsOptimalDual G (fun e => (ω e : ℝ)) (hungarianHalfDual G ω) := by
  classical
  let c := symCostMatrix G ω
  let res := hungarian c
  obtain ⟨hmin, hfeas, hcost⟩ := hungarian_correct c
  obtain ⟨σ, hM_eq⟩ := exists_eq_permMatching hmin.1
  have hdual_feas : IsDualFeasible G (fun e => (ω e : ℝ)) (hungarianHalfDual G ω) := by
    refine ⟨fun u => ?_, fun e u w hlink => ?_⟩
    · have hle : res.y u + res.z u ≤ c (u, u) := hfeas u u rfl
      have h0 : c (u, u) = 0 := by simp [c, symCostMatrix, maxWeightBetween_diag hG]
      have hint : res.y u + res.z u ≤ 0 := by omega
      have hreal : ((res.y u + res.z u : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hint
      unfold hungarianHalfDual; dsimp only [res, c] at hreal ⊢; linarith
    · have h1 : res.y u + res.z w ≤ c (u, w) := hfeas u w rfl
      have h2 : res.y w + res.z u ≤ c (w, u) := hfeas w u rfl
      have hw1 : ω e ≤ maxWeightBetween G ω u w := le_maxWeightBetween_of_isLink hlink
      have hw2 : maxWeightBetween G ω w u = maxWeightBetween G ω u w :=
        maxWeightBetween_symm G ω w u
      have hsum : (res.y u + res.z u) + (res.y w + res.z w) ≤ -2 * ω e := by
        dsimp only [c, symCostMatrix] at h1 h2; omega
      have hreal : (((res.y u + res.z u : ℤ) : ℝ) + ((res.y w + res.z w : ℤ) : ℝ)) ≤
          -2 * (ω e : ℝ) := by exact_mod_cast hsum
      unfold hungarianHalfDual; dsimp only [res, c] at hreal ⊢; linarith
  -- Construct primal attaining half-matching `M₀` from permutation `σ`.
  let chosen (u : Fin n) : Option E :=
    if h : 0 < maxWeightBetween G ω u (σ u) then
      some (exists_edge_of_maxWeightBetween_pos h).choose
    else none
  have hchosen_spec : ∀ u e, chosen u = some e →
      G.IsLink e u (σ u) ∧ ω e = maxWeightBetween G ω u (σ u) := by
    intro u e h
    dsimp only [chosen] at h
    split_ifs at h with hpos
    have heq := Option.some.inj h; subst heq
    exact (exists_edge_of_maxWeightBetween_pos hpos).choose_spec
  let M₀ : E → ℝ := fun e => ∑ u : Fin n, if chosen u = some e then (1 / 2 : ℝ) else 0
  have hM₀_nn : ∀ e, 0 ≤ M₀ e := fun e =>
    Finset.sum_nonneg fun u _ => by split_ifs <;> norm_num
  have hM₀_load : ∀ w : Fin n, vertexLoad G M₀ w ≤ 1 := by
    intro w
    rw [vertexLoad_eq]
    dsimp only [M₀]
    rw [Finset.sum_comm]
    have hinner : ∀ u : Fin n,
        ∑ e ∈ incEdges G w, (if chosen u = some e then (1 / 2 : ℝ) else 0) ≤
          if u = w ∨ u = σ.symm w then (1 / 2 : ℝ) else 0 := by
      intro u
      cases hcu : chosen u with
      | none => simp only [reduceCtorEq, ↓reduceIte, Finset.sum_const_zero]; split_ifs <;> norm_num
      | some e =>
        have hlink := (hchosen_spec u e hcu).1
        by_cases hw : G.Inc e w
        · have hmem : w ∈ G.ends e := (Multigraph.inc_iff G).mp hw
          rw [hlink.ends_eq, Sym2.mem_iff] at hmem
          have hor : u = w ∨ u = σ.symm w := by
            rcases hmem with rfl | rfl
            · left; rfl
            · right; exact (σ.symm_apply_apply u).symm
          rw [Finset.sum_eq_single e]
          · simp [hor]
          · intro e' _ hne; simp [Ne.symm hne]
          · intro hnot; exact absurd ((mem_incEdges G).mpr hw) hnot
        · have hz : ∑ e' ∈ incEdges G w, (if some e = some e' then (1 / 2 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun e' he' => ?_
            have hne : e ≠ e' := fun h => hw (h ▸ (mem_incEdges G).mp he')
            simp [hne]
          rw [hz]; split_ifs <;> norm_num
    calc
      ∑ u : Fin n, ∑ e ∈ incEdges G w, (if chosen u = some e then (1 / 2 : ℝ) else 0)
        ≤ ∑ u : Fin n, (if u = w ∨ u = σ.symm w then (1 / 2 : ℝ) else 0) :=
          Finset.sum_le_sum fun u _ => hinner u
      _ ≤ ∑ u : Fin n, ((if u = w then (1 / 2 : ℝ) else 0) +
            (if u = σ.symm w then (1 / 2 : ℝ) else 0)) :=
          Finset.sum_le_sum fun u _ => by
            by_cases h1 : u = w <;> by_cases h2 : u = σ.symm w <;>
              simp [h1, h2] <;> split_ifs <;> norm_num
      _ = 1 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
          simp; norm_num
  have hM₀_wt : matchingWeight (fun e => (ω e : ℝ)) M₀ = ∑ u : Fin n, hungarianHalfDual G ω u := by
    rw [matchingWeight_eq]
    dsimp only [M₀]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrow : ∀ u : Fin n,
        ∑ e : E, (ω e : ℝ) * (if chosen u = some e then (1 / 2 : ℝ) else 0) =
          -((c (u, σ u) : ℤ) : ℝ) / 2 := by
      intro u
      cases hcu : chosen u with
      | none =>
        have hle0 : maxWeightBetween G ω u (σ u) ≤ 0 := by
          dsimp only [chosen] at hcu
          split_ifs at hcu with hpos
          exact not_lt.mp hpos
        have heq0 : maxWeightBetween G ω u (σ u) = 0 :=
          le_antisymm hle0 (zero_le_maxWeightBetween G ω u (σ u))
        simp [c, symCostMatrix, heq0]
      | some e =>
        have hwe := (hchosen_spec u e hcu).2
        rw [Finset.sum_eq_single e]
        · simp only [↓reduceIte, c, symCostMatrix, hwe, Int.cast_neg]; ring
        · intro e' _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ e) h
    simp_rw [hrow]
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    have hcost' : ∑ u : Fin n, c (u, σ u) = ∑ u : Fin n, res.y u + ∑ v : Fin n, res.z v := by
      rw [← matchingCost_permMatching c σ, ← hM_eq]; exact hcost
    have hreal : (∑ u : Fin n, ((c (u, σ u) : ℤ) : ℝ)) =
        (∑ u : Fin n, ((res.y u : ℤ) : ℝ)) + (∑ v : Fin n, ((res.z v : ℤ) : ℝ)) := by
      exact_mod_cast hcost'
    unfold hungarianHalfDual
    dsimp only [res, c] at hreal ⊢
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    simp_rw [Int.cast_add]
    rw [Finset.sum_add_distrib, ← hreal]
  exact ⟨hdual_feas, ⟨M₀, ⟨hM₀_nn, hM₀_load⟩, hM₀_wt⟩⟩

end ConstructiveHungarianDual

/-! ### Counterexample to Literal Item 5 of Claim `claim:popmax-cases` (`main.tex:637`) -/

section ClaimPopmaxC5Counterexample

/-- 4-vertex path graph `P_4` (`0 - 1 - 2 - 3`) used to refute literal item 5 of Claim
`claim:popmax-cases` (`main.tex:637`). -/
def popmaxC5Graph : Multigraph (Fin 4) (Fin 3) where
  ends
    | 0 => s(0, 1)
    | 1 => s(1, 2)
    | 2 => s(2, 3)

/-- Strict preference valuations on `P_4`: `1` prefers `e_0` to `e_1`, and `2` prefers `e_2` to
`e_1`. -/
def popmaxC5Pref : Fin 4 → Fin 3 → ℝ
  | 0, 0 => 1
  | 1, 0 => 2
  | 1, 1 => 1
  | 2, 1 => 1
  | 2, 2 => 2
  | 3, 2 => 1
  | _, _ => 0

/-- Strict roommates instance on `P_4` witnessing the sign typo in literal item 5 of Claim
`claim:popmax-cases` (`main.tex:637`). -/
def popmaxC5Instance : StrictRoommatesInstance (Fin 4) (Fin 3) where
  graph := popmaxC5Graph
  loopless := by
    rw [Multigraph.isLoopless_iff]
    intro e; fin_cases e <;> simp [popmaxC5Graph]
  pref := popmaxC5Pref
  pref_nonneg := by
    intro w e _; fin_cases w <;> fin_cases e <;> norm_num [popmaxC5Pref]
  prefEmpty := fun _ => 0
  prefEmpty_nonpos := fun _ => le_refl 0
  pref_strict := by
    intro w e₁ e₂ h1 h2 hne
    rw [Multigraph.inc_iff] at h1 h2
    fin_cases w <;> fin_cases e₁ <;> fin_cases e₂ <;> simp_all [popmaxC5Graph, popmaxC5Pref]
  prefEmpty_lt_pref := by
    intro w e he
    rw [Multigraph.inc_iff] at he
    fin_cases w <;> fin_cases e <;> simp_all [popmaxC5Graph, popmaxC5Pref]

/-- Edge orientation on `P_4` for `claim_popmax_c5_literal_counterexample`. -/
def popmaxC5Orient : Fin 3 → Fin 4
  | 0 => 0
  | 1 => 2
  | 2 => 2

private lemma popmaxC5Orient_inc (e : Fin 3) : popmaxC5Graph.Inc e (popmaxC5Orient e) := by
  rw [Multigraph.inc_iff]
  match e with
  | 0 | 1 | 2 => simp [popmaxC5Graph, popmaxC5Orient]

private lemma incEdges_popmaxC5 (v : Fin 4) :
    incEdges popmaxC5Graph v =
      match v with
      | 0 => {0}
      | 1 => {0, 1}
      | 2 => {1, 2}
      | 3 => {2} := by
  ext e; rw [mem_incEdges]
  match v with
  | 0 | 1 | 2 | 3 => fin_cases e <;> simp [popmaxC5Graph, Multigraph.inc_iff]

/-- **Counterexample to literal item 5 of Claim `claim:popmax-cases` (`main.tex:637`)**:
on `P_4` with critical set `C = {1}`, there exist a weakly stable half-matching `M'` of
`critCopyInstance`, a critical matching `N = {e₁}`, a sensible pairing `φ` between
`M = metaProjection M' = {e₀, e₂}` and `N` with `φ_0(e₀, ∅) > 0`, and a positive copy `c₀` of
`e₀` in `M'` having `critLevel popmaxC5Orient 1 c₀ = -1 < 0` (refuting literal "at least `0`",
and confirming the repaired bound `≤ 0` of `claim_popmax_c5` and `main.tex:653`). -/
theorem claim_popmax_c5_literal_counterexample :
    let C : Finset (Fin 4) := {1}
    ∃ (M' : CritCopy popmaxC5Instance.graph C popmaxC5Orient → ℝ)
      (_ : Fintype (CritCopy popmaxC5Instance.graph C popmaxC5Orient))
      (N : Fin 3 → ℝ) (φ : Fin 4 → Option (Fin 3) → Option (Fin 3) → ℝ),
      IsHalfMatching (critCopyInstance popmaxC5Instance C popmaxC5Orient).graph M' ∧
      (critCopyInstance popmaxC5Instance C popmaxC5Orient).toRoommatesInstance.IsWeaklyStable M' ∧
      IsCriticalMatching popmaxC5Instance.graph C N ∧
      IsSensiblePairing popmaxC5Instance.graph (metaProjection critCopyProj M') N φ ∧
      0 < φ 0 (some 0) none ∧
      ∃ c₀ : CritCopy popmaxC5Instance.graph C popmaxC5Orient,
        c₀.1.1 = 0 ∧ 0 < M' c₀ ∧ critLevel popmaxC5Orient 1 c₀ = -1 := by
  classical
  let C : Finset (Fin 4) := {1}
  have hCcard : C.card = 1 := Finset.card_singleton 1
  have horient : ∀ e, popmaxC5Instance.graph.Inc e (popmaxC5Orient e) := popmaxC5Orient_inc
  have he0 : popmaxC5Instance.graph.IsLink 0 0 1 := by
    simp [popmaxC5Instance, popmaxC5Graph, Multigraph.isLink_iff]
  have he1 : popmaxC5Instance.graph.IsLink 1 1 2 := by
    simp [popmaxC5Instance, popmaxC5Graph, Multigraph.isLink_iff]
  have he2 : popmaxC5Instance.graph.IsLink 2 2 3 := by
    simp [popmaxC5Instance, popmaxC5Graph, Multigraph.isLink_iff]
  obtain ⟨c0, hc0_e, hc0_l0, hc0_l1⟩ := exists_critCopy_with_level popmaxC5Instance.loopless
    horient he0 (r := 1) (by rw [hCcard]; omega) (by rw [hCcard]; omega) (fun h => by omega)
    (fun _ => Finset.mem_singleton_self 1)
  obtain ⟨c2, hc2_e, hc2_l2, hc2_l3⟩ := exists_critCopy_with_level popmaxC5Instance.loopless
    horient he2 (r := 0) (by rw [hCcard]; omega) (by rw [hCcard]; omega) (fun h => by omega)
    (fun h => by omega)
  let M' : CritCopy popmaxC5Instance.graph C popmaxC5Orient → ℝ :=
    fun c => if c = c0 ∨ c = c2 then 1 else 0
  have hM'_c0 : M' c0 = 1 := by simp [M']
  have hM'_c2 : M' c2 = 1 := by simp [M']
  have hM'_nn : ∀ c, 0 ≤ M' c := fun c => by dsimp only [M']; split_ifs <;> norm_num
  have hload' : ∀ v : Fin 4,
      vertexLoad (critCopyInstance popmaxC5Instance C popmaxC5Orient).graph M' v = 1 := by
    intro v
    rw [vertexLoad_eq]
    have hc0_inc : ∀ w, (critCopyInstance popmaxC5Instance C popmaxC5Orient).graph.Inc c0 w ↔
        w = 0 ∨ w = 1 := fun w => by
      rw [critCopyInstance_inc, hc0_e, Multigraph.inc_iff]
      simp [popmaxC5Instance, popmaxC5Graph]
    have hc2_inc : ∀ w, (critCopyInstance popmaxC5Instance C popmaxC5Orient).graph.Inc c2 w ↔
        w = 2 ∨ w = 3 := fun w => by
      rw [critCopyInstance_inc, hc2_e, Multigraph.inc_iff]
      simp [popmaxC5Instance, popmaxC5Graph]
    match v with
    | 0 | 1 =>
      rw [Finset.sum_eq_single c0]
      · exact hM'_c0
      · intro c hc hne
        have hnot2 : c ≠ c2 := by
          intro rfl
          have := (hc2_inc _).mp ((mem_incEdges _).mp hc)
          rcases this with h | h <;> exact absurd h (by decide)
        simp [M', hne, hnot2]
      · intro hnot
        exact absurd ((mem_incEdges _).mpr ((hc0_inc _).mpr (by omega))) hnot
    | 2 | 3 =>
      rw [Finset.sum_eq_single c2]
      · exact hM'_c2
      · intro c hc hne
        have hnot0 : c ≠ c0 := by
          intro rfl
          have := (hc0_inc _).mp ((mem_incEdges _).mp hc)
          rcases this with h | h <;> exact absurd h (by decide)
        simp [M', hne, hnot0]
      · intro hnot
        exact absurd ((mem_incEdges _).mpr ((hc2_inc _).mpr (by omega))) hnot
  have hM'_frac : IsFractionalMatching
      (critCopyInstance popmaxC5Instance C popmaxC5Orient).graph M' :=
    ⟨hM'_nn, fun v => le_of_eq (hload' v)⟩
  have hM'_half : IsHalfMatching
      (critCopyInstance popmaxC5Instance C popmaxC5Orient).graph M' :=
    ⟨hM'_frac, fun c => by dsimp only [M']; split_ifs <;> simp⟩
  have hM'_stab : RoommatesInstance.IsWeaklyStable
      (critCopyInstance popmaxC5Instance C popmaxC5Orient).toRoommatesInstance M' := by
    refine ⟨hM'_frac, fun c hblk => ?_⟩
    obtain ⟨_, u, w, hlink', hu_lt, hw_lt⟩ := (RoommatesInstance.isBlockingEdge_iff ..).mp hblk
    have hlink : popmaxC5Instance.graph.IsLink c.1.1 u w :=
      (critCopyInstance_isLink popmaxC5Instance C popmaxC5Orient).mp hlink'
    have hcb := critLevel_bounds u c
    have hcbw := critLevel_bounds w c
    have hc0_w : ∀ v : Fin 4, (v = 0 ∨ v = 1) →
        (critCopyInstance popmaxC5Instance C popmaxC5Orient).toRoommatesInstance.worstPref M' v =
          (critCopyInstance popmaxC5Instance C popmaxC5Orient).pref v c0 := by
      intro v hv
      have hinc0 : (critCopyInstance popmaxC5Instance C popmaxC5Orient).graph.Inc c0 v := by
        rw [critCopyInstance_inc, hc0_e, Multigraph.inc_iff]
        rcases hv with rfl | rfl <;> simp [popmaxC5Instance, popmaxC5Graph]
      exact RoommatesInstance.worstPref_eq_of_edge_eq_one
        (critCopyInstance popmaxC5Instance C popmaxC5Orient).toRoommatesInstance
        hM'_frac hinc0 hM'_c0
    have hc2_w : ∀ v : Fin 4, (v = 2 ∨ v = 3) →
        (critCopyInstance popmaxC5Instance C popmaxC5Orient).toRoommatesInstance.worstPref M' v =
          (critCopyInstance popmaxC5Instance C popmaxC5Orient).pref v c2 := by
      intro v hv
      have hinc2 : (critCopyInstance popmaxC5Instance C popmaxC5Orient).graph.Inc c2 v := by
        rw [critCopyInstance_inc, hc2_e, Multigraph.inc_iff]
        rcases hv with rfl | rfl <;> simp [popmaxC5Instance, popmaxC5Graph]
      exact RoommatesInstance.worstPref_eq_of_edge_eq_one
        (critCopyInstance popmaxC5Instance C popmaxC5Orient).toRoommatesInstance
        hM'_frac hinc2 hM'_c2
    match hce : c.1.1 with
    | 0 =>
      rw [hce] at hlink
      have hlev0 : critLevel popmaxC5Orient 0 c ≤ 1 := by
        have := (critLevel_bounds 0 c).2; rw [hCcard] at this; exact this
      have h0_imp :
          (critCopyInstance popmaxC5Instance C popmaxC5Orient).toRoommatesInstance.worstPref M' 0 <
            (critCopyInstance popmaxC5Instance C popmaxC5Orient).pref 0 c → False := by
        intro hlt
        rw [hc0_w 0 (Or.inl rfl)] at hlt
        have hlev_le := critCopyInstance_level_le_of_pref_le popmaxC5Instance C popmaxC5Orient
          (le_of_lt hlt)
        have hlev_eq : critLevel popmaxC5Orient 0 c0 = critLevel popmaxC5Orient 0 c := by omega
        have heq_c : c0 = c := critCopy_eq_of_edge_level (by rw [hc0_e, hce]) hlev_eq
        exact lt_irrefl _ (heq_c ▸ hlt)
      rcases Sym2.eq_iff.mp (hlink.ends_eq.symm.trans he0.ends_eq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h0_imp hu_lt
      · exact h0_imp hw_lt
    | 1 =>
      rw [hce] at hlink
      have h12 : ∀ a b : Fin 4, a = 1 → b = 2 →
          (critCopyInstance popmaxC5Instance C popmaxC5Orient).toRoommatesInstance.worstPref M' a <
            (critCopyInstance popmaxC5Instance C popmaxC5Orient).pref a c →
          (critCopyInstance popmaxC5Instance C popmaxC5Orient).toRoommatesInstance.worstPref M' b <
            (critCopyInstance popmaxC5Instance C popmaxC5Orient).pref b c → False := by
        rintro _ _ rfl rfl h1 h2
        rw [hc0_w 1 (Or.inr rfl)] at h1
        rw [hc2_w 2 (Or.inl rfl)] at h2
        have hcl_link : popmaxC5Instance.graph.IsLink c.1.1 1 2 := hce.symm ▸ he1
        have hopp := critLevel_otherEnd popmaxC5Instance.loopless horient hcl_link
        have hlev2_nn : 0 ≤ critLevel popmaxC5Orient 2 c :=
          critLevel_nonneg_of_notMem_C popmaxC5Instance.loopless horient hcl_link.symm (by decide)
        have hlev2_le : critLevel popmaxC5Orient 2 c ≤ 1 := by
          have := (critLevel_bounds 2 c).2; rw [hCcard] at this; exact this
        have h2_ge := critCopyInstance_level_le_of_pref_le popmaxC5Instance C popmaxC5Orient
          (le_of_lt h2)
        by_cases h2z : critLevel popmaxC5Orient 2 c = 0
        · have hple := critCopyInstance_pref_le_of_same_level popmaxC5Instance C popmaxC5Orient
            (h2z.trans hc2_l2.symm) (le_of_lt h2)
          rw [hc2_e, hce] at hple; norm_num [popmaxC5Instance, popmaxC5Pref] at hple
        · have h1eq : critLevel popmaxC5Orient 1 c = critLevel popmaxC5Orient 1 c0 := by omega
          have hple := critCopyInstance_pref_le_of_same_level popmaxC5Instance C popmaxC5Orient
            h1eq (le_of_lt h1)
          rw [hc0_e, hce] at hple; norm_num [popmaxC5Instance, popmaxC5Pref] at hple
      rcases Sym2.eq_iff.mp (hlink.ends_eq.symm.trans he1.ends_eq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h12 1 2 rfl rfl hu_lt hw_lt
      · exact h12 1 2 rfl rfl hw_lt hu_lt
    | 2 =>
      rw [hce] at hlink
      have h2eq : critLevel popmaxC5Orient 2 c = 0 := by
        have hcl : popmaxC5Instance.graph.IsLink c.1.1 2 3 := hce.symm ▸ he2
        have h2nn := critLevel_nonneg_of_notMem_C popmaxC5Instance.loopless horient hcl (by decide)
        have h3nn := critLevel_nonneg_of_notMem_C popmaxC5Instance.loopless horient hcl.symm
          (by decide)
        have hopp := critLevel_otherEnd popmaxC5Instance.loopless horient hcl
        omega
      have h2_imp :
          (critCopyInstance popmaxC5Instance C popmaxC5Orient).toRoommatesInstance.worstPref M' 2 <
            (critCopyInstance popmaxC5Instance C popmaxC5Orient).pref 2 c → False := by
        intro hlt
        rw [hc2_w 2 (Or.inl rfl)] at hlt
        have heq_c : c2 = c := critCopy_eq_of_edge_level (v := 2) (by rw [hc2_e, hce]) (by omega)
        exact lt_irrefl _ (heq_c ▸ hlt)
      rcases Sym2.eq_iff.mp (hlink.ends_eq.symm.trans he2.ends_eq) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h2_imp hu_lt
      · exact h2_imp hw_lt
  have hM_eq : ∀ e : Fin 3,
      metaProjection critCopyProj M' e = match e with | 0 => 1 | 1 => 0 | 2 => 1 := by
    intro e
    rw [metaProjection_eq]
    match e with
    | 0 =>
      rw [Finset.sum_eq_single c0]
      · exact hM'_c0
      · intro c hc hne
        have hnot2 : c ≠ c2 := fun h => by
          have h1 := (Finset.mem_filter.mp hc).2
          rw [h] at h1; change c2.1.1 = 0 at h1; rw [hc2_e] at h1; exact absurd h1 (by decide)
        simp [M', hne, hnot2]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ c0, hc0_e⟩) h
    | 1 =>
      refine Finset.sum_eq_zero fun c hc => ?_
      have h1 := (Finset.mem_filter.mp hc).2
      have hnot0 : c ≠ c0 := fun h => by
        rw [h] at h1; change c0.1.1 = 1 at h1; rw [hc0_e] at h1; exact absurd h1 (by decide)
      have hnot2 : c ≠ c2 := fun h => by
        rw [h] at h1; change c2.1.1 = 1 at h1; rw [hc2_e] at h1; exact absurd h1 (by decide)
      simp [M', hnot0, hnot2]
    | 2 =>
      rw [Finset.sum_eq_single c2]
      · exact hM'_c2
      · intro c hc hne
        have hnot0 : c ≠ c0 := fun h => by
          have h1 := (Finset.mem_filter.mp hc).2
          rw [h] at h1; change c0.1.1 = 2 at h1; rw [hc0_e] at h1; exact absurd h1 (by decide)
        simp [M', hne, hnot0]
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ c2, hc2_e⟩) h
  let N : Fin 3 → ℝ := fun e => match e with | 0 => 0 | 1 => 1 | 2 => 0
  have hN_load : ∀ v : Fin 4, vertexLoad popmaxC5Graph N v = match v with
      | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 := by
    intro v; rw [vertexLoad_eq, incEdges_popmaxC5]
    match v with
    | 0 => simp [N]
    | 1 => rw [Finset.sum_pair (by decide)]; norm_num [N]
    | 2 => rw [Finset.sum_pair (by decide)]; norm_num [N]
    | 3 => simp [N]
  have hN_crit : IsCriticalMatching popmaxC5Instance.graph C N := by
    refine ⟨⟨fun e => by match e with | 0 | 1 | 2 => norm_num [N], fun v => ?_⟩, fun v hv => ?_⟩
    · change vertexLoad popmaxC5Graph N v ≤ 1
      rw [hN_load]; match v with | 0 | 1 | 2 | 3 => norm_num
    · rcases Finset.mem_singleton.mp hv with rfl
      rw [isSaturated_iff]; change vertexLoad popmaxC5Graph N 1 = 1; rw [hN_load]
  let φ : Fin 4 → Option (Fin 3) → Option (Fin 3) → ℝ := fun w x y =>
    match w, x, y with
    | 0, some 0, none => 1
    | 1, some 0, some 1 => 1
    | 2, some 2, some 1 => 1
    | 3, some 2, none => 1
    | _, _, _ => 0
  have hφ : IsSensiblePairing popmaxC5Instance.graph (metaProjection critCopyProj M') N φ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro w x _ y _
      match w, x, y with
      | 0, some 0, none | 1, some 0, some 1 | 2, some 2, some 1 | 3, some 2, none =>
        norm_num [φ]
      | 0, none, _ | 0, some 0, some _ | 0, some 1, _ | 0, some 2, _
      | 1, none, _ | 1, some 0, none | 1, some 0, some 0 | 1, some 0, some 2
      | 1, some 1, _ | 1, some 2, _
      | 2, none, _ | 2, some 0, _ | 2, some 1, _ | 2, some 2, none | 2, some 2, some 0
      | 2, some 2, some 2
      | 3, none, _ | 3, some 0, _ | 3, some 1, _ | 3, some 2, some _ =>
        norm_num [φ]
    · intro w e he
      change e ∈ incEdges popmaxC5Graph w at he
      change ∑ y ∈ optIncEdges popmaxC5Graph w, φ w (some e) y =
        metaProjection critCopyProj M' e
      rw [sum_optIncEdges, incEdges_popmaxC5, hM_eq e]
      rw [incEdges_popmaxC5] at he
      match w with
      | 0 => rcases Finset.mem_singleton.mp he with rfl; simp [φ]
      | 1 =>
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;>
          simp [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), φ]
      | 2 =>
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;>
          simp [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), φ]
      | 3 => rcases Finset.mem_singleton.mp he with rfl; simp [φ]
    · intro w e he
      change e ∈ incEdges popmaxC5Graph w at he
      change ∑ x ∈ optIncEdges popmaxC5Graph w, φ w x (some e) = N e
      rw [sum_optIncEdges, incEdges_popmaxC5]
      rw [incEdges_popmaxC5] at he
      match w with
      | 0 => rcases Finset.mem_singleton.mp he with rfl; simp [φ, N]
      | 1 =>
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;>
          simp [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), φ, N]
      | 2 =>
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;>
          simp [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), φ, N]
      | 3 => rcases Finset.mem_singleton.mp he with rfl; simp [φ, N]
    · intro w hpos
      change 0 < ∑ y ∈ optIncEdges popmaxC5Graph w, φ w none y at hpos
      rw [sum_optIncEdges, incEdges_popmaxC5] at hpos
      match w with
      | 0 => simp [φ] at hpos
      | 1 => simp [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), φ] at hpos
      | 2 => simp [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), φ] at hpos
      | 3 => simp [φ] at hpos
    · intro w hpos
      change 0 < ∑ x ∈ optIncEdges popmaxC5Graph w, φ w x none at hpos
      change vertexLoad popmaxC5Graph N w < 1
      rw [sum_optIncEdges, incEdges_popmaxC5] at hpos
      rw [hN_load]
      match w with
      | 0 => norm_num
      | 1 => simp [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), φ] at hpos
      | 2 => simp [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), φ] at hpos
      | 3 => norm_num
    · intro e u w _
      have hz : ∀ v : Fin 4, ∀ a : Fin 3, φ v (some a) (some a) = 0 := fun v a => by
        match v, a with
        | 0, 0 | 0, 1 | 0, 2 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 => rfl
      rw [hz u e, hz w e]
  exact ⟨M', inferInstance, N, φ, hM'_half, hM'_stab, hN_crit, hφ, by norm_num [φ],
    ⟨c0, hc0_e, by rw [hM'_c0]; norm_num, hc0_l1⟩⟩

end ClaimPopmaxC5Counterexample

end Papers.arxiv_2409_16173
