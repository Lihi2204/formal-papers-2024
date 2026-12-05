module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Mashghdoust, Stephane Durocher,
   "Hyperplane Distance Depth", arXiv:2411.06114, https://arxiv.org/abs/2411.06114. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06114.Defs
public import Papers.arxiv_2411_06114.RealRAM
public import Papers.arxiv_2411_06114.RealRAMLinAlg
public import Papers.arxiv_2411_06114.ExactMedian
public import Papers.arxiv_2411_06114.DiscrepancyHalving
public import Papers.arxiv_2411_06114.SimplexTester

import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Real-RAM Vertex Enumeration and Pulling Triangulation in `Δ_d`

Implements standard `d`-simplex halfspaces `simplexBounds d`, exact real-RAM vertex enumeration
`rAllVertices`, and recursive pulling triangulation `rTriangulatePolytope` for bounded convex
polytopes contained in `Δ_d`.

## Main definitions

- `simplexBounds`, `inStdSimplex`, `inPolytope`: standard `d`-simplex halfspaces and polytopes.
- `rAllVertices`: exact real-RAM vertex enumeration via `kSublists d (List.finRange L.length)`.
- `rTriangulatePolytope`: recursive pulling triangulation producing affinely independent simplices.

## Main results

- `exists_mem_rAllVertices`: every nonempty bounded polytope in `Δ_d` contains an enumerated vertex.
- `ramEval_rTriangulatePolytope_valid`: every emitted simplex is nonempty, has `≤ k + 1` vertices
  inside the polytope, and is affinely independent.
- `ramEval_rTriangulatePolytope_covers`: the emitted simplices cover the entire polytope.
- `ramEval_rTriangulatePolytope_length_le`, `ramSteps_rTriangulatePolytope_le`: count and step
  bounds.
-/

public section

namespace Papers.arxiv_2411_06114

/-! ### Standard `d`-Simplex `Δ_d` and Bounded Polytopes -/

/-- The `d + 1` defining halfspace functionals `1 - ∑ x_j ≥ 0` and `x_j ≥ 0` of `Δ_d`. -/
public def simplexBounds (d : ℕ) : List (AffineFunc d) :=
  ⟨WithLp.toLp 2 (fun _ => -1), -1⟩ ::
    (List.finRange d).map (fun j => ⟨WithLp.toLp 2 (fun i => if i = j then 1 else 0), 0⟩)

public theorem length_simplexBounds (d : ℕ) : (simplexBounds d).length = d + 1 := by
  simp [simplexBounds]

/-- Membership predicate for the closed standard `d`-simplex `Δ_d`. -/
public def inStdSimplex {d : ℕ} (x : Point d) : Prop :=
  (∀ j : Fin d, 0 ≤ x j) ∧ ∑ j : Fin d, x j ≤ 1

/-- Coordinate characterization of membership in the standard `d`-simplex `Δ_d`. -/
public theorem inStdSimplex_coords_iff {d : ℕ} (x : Point d) :
    inStdSimplex x ↔ (∀ j : Fin d, 0 ≤ x j) ∧ ∑ j : Fin d, x j ≤ 1 :=
  Iff.rfl

/-- The interior point `(1/(d+2), ..., 1/(d+2))` strictly satisfies every halfspace of `Δ_d`. -/
public theorem simplexBounds_eval_interior_pos (d : ℕ) :
    ∀ g ∈ simplexBounds d, 0 < g.eval (WithLp.toLp 2 (fun _ => 1 / ((d + 2 : ℕ) : ℝ))) := by
  intro g hg
  unfold simplexBounds at hg
  rw [List.mem_cons] at hg
  rcases hg with rfl | hm
  · simp only [AffineFunc.eval_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hsum : ∑ _i : Fin d, 1 / ((d + 2 : ℕ) : ℝ) * (-1 : ℝ) =
        -((d : ℝ) / ((d : ℝ) + 2)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [hsum]
    have hden : (0 : ℝ) < (d : ℝ) + 2 := by positivity
    have hlt : (d : ℝ) / ((d : ℝ) + 2) < 1 := (div_lt_one hden).mpr (by linarith)
    linarith
  · rw [List.mem_map] at hm
    obtain ⟨j, _, rfl⟩ := hm
    simp only [AffineFunc.eval_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sub_zero]
    rw [Finset.sum_eq_single j]
    · simp only [Nat.cast_add, Nat.cast_ofNat, one_div, ↓reduceIte, mul_one, inv_pos]
      positivity
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ j) h

public theorem inStdSimplex_iff {d : ℕ} (x : Point d) :
    inStdSimplex x ↔ ∀ g ∈ simplexBounds d, 0 ≤ g.eval x := by
  unfold inStdSimplex simplexBounds
  constructor
  · rintro ⟨hnn, hsum⟩ g hg
    rw [List.mem_cons] at hg
    rcases hg with rfl | hmem
    · simp only [AffineFunc.eval_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      have hrew : ∑ i : Fin d, x i * (-1 : ℝ) = -(∑ i : Fin d, x i) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _; ring
      rw [hrew]; linarith
    · rw [List.mem_map] at hmem
      obtain ⟨j, _, rfl⟩ := hmem
      simp only [AffineFunc.eval_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sub_zero]
      rw [Finset.sum_eq_single j]
      · simp [hnn j]
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ j) h
  · intro hall
    constructor
    · intro j
      have hj := hall ⟨WithLp.toLp 2 (fun i => if i = j then 1 else 0), 0⟩
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
      simp only [AffineFunc.eval_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        sub_zero] at hj
      rw [Finset.sum_eq_single j] at hj
      · simpa using hj
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ j) h
    · have h0 := hall ⟨WithLp.toLp 2 (fun _ => -1), -1⟩ (List.mem_cons_self ..)
      simp only [AffineFunc.eval_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h0
      have hrew : ∑ i : Fin d, x i * (-1 : ℝ) = -(∑ i : Fin d, x i) := by
        rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _; ring
      rw [hrew] at h0
      linarith

/-- Key ray-exit lemma: every nonzero vector `u ∈ ℝ^d` has strictly negative inner product with
at least one bounding normal of `Δ_d`. -/
private lemma exists_simplexBound_inner_neg {d : ℕ} {u : Point d} (hu : u ≠ 0) :
    ∃ g ∈ simplexBounds d, inner ℝ g.normal u < 0 := by
  by_contra hall
  push Not at hall
  have hnn : ∀ j : Fin d, 0 ≤ u j := by
    intro j
    have hj := hall ⟨WithLp.toLp 2 (fun i => if i = j then 1 else 0), 0⟩
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩))
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hj
    rw [Finset.sum_eq_single j] at hj
    · simpa using hj
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ j) h
  have hsum : ∑ i : Fin d, u i ≤ 0 := by
    have h0 := hall ⟨WithLp.toLp 2 (fun _ => -1), -1⟩ (List.mem_cons_self ..)
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h0
    have hrew : ∑ i : Fin d, u i * (-1 : ℝ) = -(∑ i : Fin d, u i) := by
      rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hrew] at h0
    linarith
  have hsum0 : ∑ i : Fin d, u i = 0 :=
    le_antisymm hsum (Finset.sum_nonneg fun i _ => hnn i)
  have hu0 : u = 0 := by
    ext j
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i)).mp hsum0 j (Finset.mem_univ j)
  exact hu hu0

/-- Polytope defined by linear equalities `L_eq` and linear inequalities `L_ineq`. -/
public def inPolytope {d : ℕ} (L_eq L_ineq : List (AffineFunc d)) (x : Point d) : Prop :=
  (∀ g ∈ L_eq, g.eval x = 0) ∧ (∀ g ∈ L_ineq, 0 ≤ g.eval x)

/-- Characterization of membership in `inPolytope L_eq L_ineq`. -/
public theorem inPolytope_iff {d : ℕ} (L_eq L_ineq : List (AffineFunc d)) (x : Point d) :
    inPolytope L_eq L_ineq x ↔ (∀ g ∈ L_eq, g.eval x = 0) ∧ (∀ g ∈ L_ineq, 0 ≤ g.eval x) :=
  Iff.rfl

/-- Shared finite-minimum ray-exit step over `L_ineq`. -/
private lemma exists_min_ray_hit {d : ℕ} (L_ineq : List (AffineFunc d)) (x u : Point d)
    (hex : ∃ g ∈ L_ineq, inner ℝ g.normal u < 0) :
    ∃ gStar ∈ L_ineq,
      inner ℝ gStar.normal u < 0 ∧
      ∀ g ∈ L_ineq, inner ℝ g.normal u < 0 →
        gStar.eval x / (-inner ℝ gStar.normal u) ≤ g.eval x / (-inner ℝ g.normal u) := by
  induction L_ineq with
  | nil => obtain ⟨_, h, _⟩ := hex; simp at h
  | cons g rest ih =>
    by_cases hg : inner ℝ g.normal u < 0
    · by_cases hrest : ∃ g' ∈ rest, inner ℝ g'.normal u < 0
      · obtain ⟨gR, hgR_mem, hgR_neg, hgR_min⟩ := ih hrest
        by_cases hle : g.eval x / (-inner ℝ g.normal u) ≤ gR.eval x / (-inner ℝ gR.normal u)
        · refine ⟨g, List.mem_cons_self .., hg, fun g' hg' hneg' => ?_⟩
          rw [List.mem_cons] at hg'
          rcases hg' with rfl | hm
          · exact le_rfl
          · exact le_trans hle (hgR_min g' hm hneg')
        · refine ⟨gR, List.mem_cons_of_mem _ hgR_mem, hgR_neg, fun g' hg' hneg' => ?_⟩
          rw [List.mem_cons] at hg'
          rcases hg' with rfl | hm
          · exact le_of_not_ge hle
          · exact hgR_min g' hm hneg'
      · push Not at hrest
        refine ⟨g, List.mem_cons_self .., hg, fun g' hg' hneg' => ?_⟩
        rw [List.mem_cons] at hg'
        rcases hg' with rfl | hm
        · exact le_rfl
        · exact absurd hneg' (not_lt.mpr (hrest g' hm))
    · have hrest : ∃ g' ∈ rest, inner ℝ g'.normal u < 0 := by
        obtain ⟨g', hg', hneg'⟩ := hex
        rw [List.mem_cons] at hg'
        rcases hg' with rfl | hm
        · exact absurd hneg' hg
        · exact ⟨g', hm, hneg'⟩
      obtain ⟨gR, hgR_mem, hgR_neg, hgR_min⟩ := ih hrest
      refine ⟨gR, List.mem_cons_of_mem _ hgR_mem, hgR_neg, fun g' hg' hneg' => ?_⟩
      rw [List.mem_cons] at hg'
      rcases hg' with rfl | hm
      · exact absurd hneg' hg
      · exact hgR_min g' hm hneg'

/-! ### Exact Real-RAM Vertex Enumeration `rAllVertices` -/

/-- One fold step of `rAllVertices`: solve the `d × d` system for index sublist `idxSub`. -/
private def rVertexStep {d : ℕ} (L : List (AffineFunc d)) (acc : List (Point d))
    (idxSub : List (Fin L.length)) : RealRAM (List (Point d)) :=
  if hlen : idxSub.length = d then do
    let M : Fin d → Fin d → ℝ := fun r j =>
      let idx := idxSub[r.1]'(by have := r.2; omega)
      (L[idx.1]'idx.2).normal j
    let b : Fin d → ℝ := fun r =>
      let idx := idxSub[r.1]'(by have := r.2; omega)
      (L[idx.1]'idx.2).offset
    let opt ← rSolveSquare M b
    match opt with
    | some v => pure (v :: acc)
    | none => pure acc
  else
    pure acc

/-- Enumerate all unique intersection vertices of `d`-element index sublists of `L` in `RealRAM`. -/
public def rAllVertices (d : ℕ) (L : List (AffineFunc d)) : RealRAM (List (Point d)) :=
  rFoldl (rVertexStep L) [] (kSublists d (List.finRange L.length))

public theorem ramSteps_rAllVertices_le (d : ℕ) (L : List (AffineFunc d)) :
    ramSteps (rAllVertices d L) ≤ L.length.choose d * (d * (2 * d * d + 6 * d + 2) + 1) := by
  unfold rAllVertices
  have hlen_k : (kSublists d (List.finRange L.length)).length = L.length.choose d := by
    rw [length_kSublists, List.length_finRange]
  rw [← hlen_k]
  apply ramSteps_rFoldl_le
  intro acc idxSub
  unfold rVertexStep
  split_ifs with hlen
  · simp only [ramSteps_bind]
    have h1 := ramSteps_rSolveSquare_le
      (fun (r : Fin d) (j : Fin d) =>
        let idx := idxSub[r.1]'(by have := r.2; omega)
        (L[idx.1]'idx.2).normal j)
      (fun (r : Fin d) =>
        let idx := idxSub[r.1]'(by have := r.2; omega)
        (L[idx.1]'idx.2).offset)
    cases ramEval (rSolveSquare _ _) <;> simp only [ramSteps_pure, add_zero] <;> omega
  · simp

public theorem ramEval_rAllVertices_length_le (d : ℕ) (L : List (AffineFunc d)) :
    (ramEval (rAllVertices d L)).length ≤ L.length.choose d := by
  unfold rAllVertices
  rw [ramEval_rFoldl]
  have hlen_k : (kSublists d (List.finRange L.length)).length = L.length.choose d := by
    rw [length_kSublists, List.length_finRange]
  rw [← hlen_k]
  have hgen : ∀ (acc : List (Point d)) (subs : List (List (Fin L.length))),
      (subs.foldl (fun a s => ramEval (rVertexStep L a s)) acc).length ≤
        acc.length + subs.length := by
    intro acc subs
    induction subs generalizing acc with
    | nil => simp
    | cons s rest ih =>
      simp only [List.foldl_cons, List.length_cons]
      have hstep : (ramEval (rVertexStep L acc s)).length ≤ acc.length + 1 := by
        unfold rVertexStep
        split_ifs with hlen
        · simp only [ramEval_bind]
          cases ramEval (rSolveSquare _ _) <;> simp
        · simp
      have h1 := ih (ramEval (rVertexStep L acc s))
      omega
  simpa using hgen [] (kSublists d (List.finRange L.length))

private lemma mem_rAllVertices_of_idxSub {d : ℕ} {L : List (AffineFunc d)}
    {idxSub : List (Fin L.length)} (hsub : idxSub ∈ kSublists d (List.finRange L.length))
    {x : Point d} (hlen : idxSub.length = d)
    (hind : RowsLinearIndependent (fun (r : Fin d) (j : Fin d) =>
      let idx := idxSub[r.1]'(by have := r.2; omega)
      (L[idx.1]'idx.2).normal j))
    (hzero : ∀ r : Fin d,
      let idx := idxSub[r.1]'(by have := r.2; omega)
      (L[idx.1]'idx.2).eval x = 0) :
    x ∈ ramEval (rAllVertices d L) := by
  unfold rAllVertices
  rw [ramEval_rFoldl]
  let M : Fin d → Fin d → ℝ := fun r j =>
    let idx := idxSub[r.1]'(by have := r.2; omega)
    (L[idx.1]'idx.2).normal j
  let b : Fin d → ℝ := fun r =>
    let idx := idxSub[r.1]'(by have := r.2; omega)
    (L[idx.1]'idx.2).offset
  have hsolve : ramEval (rSolveSquare M b) = some x := by
    obtain ⟨v, hv_eq, hv_sol⟩ := ramEval_rSolveSquare_of_rowsIndep (b := b) hind
    have hdiff : ∀ r : Fin d, ∑ j : Fin d, M r j * (v j - x j) = 0 := by
      intro r
      have hx0 := hzero r
      simp only [AffineFunc.eval_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hx0
      have hx_sum : ∑ j : Fin d, M r j * x j = b r := by
        have hcomm : ∑ j : Fin d, x j * M r j = ∑ j : Fin d, M r j * x j := by
          apply Finset.sum_congr rfl; intro j _; ring
        dsimp only [M, b] at hcomm ⊢
        linarith
      have hsub_sum : ∑ j : Fin d, M r j * (v j - x j) =
          (∑ j : Fin d, M r j * v j) - (∑ j : Fin d, M r j * x j) := by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro j _; ring
      rw [hsub_sum, hv_sol r, hx_sum, sub_self]
    have h0 := eq_zero_of_rowsLinearIndependent hind hdiff
    have hvx : v = x := by
      ext j
      have := congrFun h0 j
      dsimp at this
      linarith
    rwa [hvx] at hv_eq
  have hgen : ∀ (acc : List (Point d)) (subs : List (List (Fin L.length))),
      (x ∈ acc ∨ idxSub ∈ subs) →
      x ∈ subs.foldl (fun a s => ramEval (rVertexStep L a s)) acc := by
    intro acc subs
    induction subs generalizing acc with
    | nil =>
      rintro (h | h)
      · exact h
      · simp at h
    | cons s rest ih =>
      intro hor
      simp only [List.foldl_cons]
      have hpres : ∀ y ∈ acc, y ∈ ramEval (rVertexStep L acc s) := by
        intro y hy
        unfold rVertexStep
        split_ifs with hs
        · simp only [ramEval_bind]
          cases ramEval (rSolveSquare _ _) <;> simp [hy]
        · simpa using hy
      rcases hor with hacc | hmem
      · exact ih _ (Or.inl (hpres x hacc))
      · rw [List.mem_cons] at hmem
        rcases hmem with rfl | htail
        · apply ih _ (Or.inl ?_)
          unfold rVertexStep
          simp only [hlen, ↓reduceDIte, ramEval_bind]
          change x ∈ ramEval (match ramEval (rSolveSquare M b) with
            | some v => pure (v :: acc)
            | none => pure acc)
          rw [hsolve]
          simp
        · exact ih _ (Or.inr htail)
  exact hgen [] (kSublists d (List.finRange L.length)) (Or.inr hsub)

/-- Every nonempty bounded polytope inside `Δ_d` defined by constraints from `L` contains at least
one vertex enumerated by `rAllVertices d L`. -/
public theorem exists_mem_rAllVertices {d : ℕ} {L L_eq L_ineq : List (AffineFunc d)}
    (hstd : ∀ g ∈ simplexBounds d, g ∈ L_ineq)
    (heq_sub : ∀ g ∈ L_eq, g ∈ L) (hineq_sub : ∀ g ∈ L_ineq, g ∈ L)
    {x₀ : Point d} (hx₀ : inPolytope L_eq L_ineq x₀) :
    ∃ v ∈ ramEval (rAllVertices d L), inPolytope L_eq L_ineq v := by
  classical
  let activeSpan : Point d → Submodule ℝ (Point d) := fun x =>
    Submodule.span ℝ {u : Point d | ∃ g ∈ L, g.eval x = 0 ∧ g.normal = u}
  have hind : ∀ (m : ℕ) (x : Point d), inPolytope L_eq L_ineq x →
      d - Module.finrank ℝ (activeSpan x) ≤ m →
      ∃ v ∈ ramEval (rAllVertices d L), inPolytope L_eq L_ineq v := by
    intro m
    induction m with
    | zero =>
      intro x hx hfr0
      have hfr_le : Module.finrank ℝ (activeSpan x) ≤ d := by
        have := Submodule.finrank_le (activeSpan x)
        rwa [finrank_euclideanSpace_fin] at this
      have hfr_eq : Module.finrank ℝ (activeSpan x) = d := by omega
      have htop : activeSpan x = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rwa [finrank_euclideanSpace_fin]
      let I : Set (Fin L.length) := {i : Fin L.length | (L[i.1]'i.2).eval x = 0}
      let v : Fin L.length → Point d := fun i => (L[i.1]'i.2).normal
      have hvI : v '' I = {u : Point d | ∃ g ∈ L, g.eval x = 0 ∧ g.normal = u} := by
        ext u
        simp only [Set.mem_image, Set.mem_ofPred_eq, I, v]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact ⟨L[i.1]'i.2, List.getElem_mem i.2, hi, rfl⟩
        · rintro ⟨g, hg, h0, rfl⟩
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
          exact ⟨⟨k, hk⟩, h0, rfl⟩
      obtain ⟨b, hbI, _, hspan_b, hb_li⟩ :=
        exists_linearIndepOn_extension (K := ℝ) (v := v) (s := ∅) (t := I)
          (linearIndepOn_empty ℝ v) (Set.empty_subset I)
      have hb_top : Submodule.span ℝ (v '' b) = ⊤ := by
        rw [eq_top_iff, ← htop]
        exact Submodule.span_le.mpr (hvI ▸ hspan_b)
      have hb_card : b.toFinset.card = d := by
        have hrange : Set.range (fun i : b => v i.1) = v '' b := by ext y; simp
        have hfr := finrank_span_eq_card hb_li
        rw [hrange, hb_top, finrank_top, finrank_euclideanSpace_fin] at hfr
        have : Fintype.card b = b.toFinset.card := (Set.toFinset_card b).symm
        omega
      obtain ⟨idxSub, hidx_mem, hidx_fin⟩ :=
        exists_kSublists_of_subset (List.nodup_finRange L.length)
          (fun a _ => List.mem_finRange a) hb_card
      have hidx_len : idxSub.length = d := mem_kSublists_length hidx_mem
      have hidx_nd : idxSub.Nodup :=
        (List.nodup_finRange L.length).sublist (mem_kSublists_sublist hidx_mem)
      have hsub_zero : ∀ r : Fin d,
          let idx := idxSub[r.1]'(by have := r.2; omega)
          (L[idx.1]'idx.2).eval x = 0 := by
        intro r
        have hmem_b : idxSub[r.1]'(by have := r.2; omega) ∈ b := by
          have : idxSub[r.1]'(by have := r.2; omega) ∈ idxSub.toFinset :=
            List.mem_toFinset.mpr (List.getElem_mem _)
          rw [hidx_fin, Set.mem_toFinset] at this
          exact this
        exact hbI hmem_b
      have hsub_ind : RowsLinearIndependent (fun (r : Fin d) (j : Fin d) =>
          let idx := idxSub[r.1]'(by have := r.2; omega)
          (L[idx.1]'idx.2).normal j) := by
        rw [rowsLinearIndependent_iff]
        intro c hc
        let f : Fin d → b := fun r => ⟨idxSub[r.1]'(by have := r.2; omega), by
          have : idxSub[r.1]'(by have := r.2; omega) ∈ idxSub.toFinset :=
            List.mem_toFinset.mpr (List.getElem_mem _)
          rw [hidx_fin, Set.mem_toFinset] at this
          exact this⟩
        have hf_inj : Function.Injective f := by
          intro r₁ r₂ hEq
          have h1 : idxSub[r₁.1]'(by have := r₁.2; omega) =
              idxSub[r₂.1]'(by have := r₂.2; omega) :=
            congrArg Subtype.val hEq
          exact Fin.ext ((List.Nodup.getElem_inj_iff hidx_nd).mp h1)
        have hli_sub : LinearIndependent ℝ (fun r : Fin d => v (f r).1) := hb_li.comp f hf_inj
        have hsum0 : ∑ r : Fin d, c r • v (f r).1 = 0 := by
          ext j
          rw [WithLp.ofLp_sum, Finset.sum_apply, PiLp.zero_apply, ← hc j]
          apply Finset.sum_congr rfl; intro r _
          simp [PiLp.smul_apply, smul_eq_mul, v, f]
        funext r
        exact (Fintype.linearIndependent_iff.mp hli_sub) c hsum0 r
      exact ⟨x, mem_rAllVertices_of_idxSub hidx_mem hidx_len hsub_ind hsub_zero, hx⟩
    | succ m' ih =>
      intro x hx hfr_le
      by_cases hfull : d - Module.finrank ℝ (activeSpan x) ≤ m'
      · exact ih x hx hfull
      · have hfr_lt : Module.finrank ℝ (activeSpan x) < d := by omega
        have horth_pos : 0 < Module.finrank ℝ (activeSpan x)ᗮ := by
          have hsum := Submodule.finrank_add_finrank_orthogonal (activeSpan x)
          rw [finrank_euclideanSpace_fin] at hsum
          omega
        have horth_ne : (activeSpan x)ᗮ ≠ ⊥ := by
          intro hbot; rw [hbot, finrank_bot] at horth_pos; omega
        obtain ⟨u, hu_orth, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot horth_ne
        have hu_active : ∀ g ∈ L, g.eval x = 0 → inner ℝ g.normal u = 0 := by
          intro g hg h0
          exact ((Submodule.mem_orthogonal (activeSpan x) u).mp hu_orth) g.normal
            (Submodule.subset_span ⟨g, hg, h0, rfl⟩)
        obtain ⟨g₀, hg₀_std, hg₀_neg⟩ := exists_simplexBound_inner_neg hu_ne
        obtain ⟨gStar, hgStar_mem, hgStar_neg, hgStar_min⟩ :=
          exists_min_ray_hit L_ineq x u ⟨g₀, hstd g₀ hg₀_std, hg₀_neg⟩
        set t : ℝ := gStar.eval x / (-inner ℝ gStar.normal u)
        have ht_nn : 0 ≤ t := div_nonneg (hx.2 gStar hgStar_mem) (by linarith)
        set x' : Point d := x + t • u
        have heval_x' : ∀ g : AffineFunc d, g.eval x' = g.eval x + t * inner ℝ g.normal u := by
          intro g; simp only [AffineFunc.eval_eq, x', inner_add_right, inner_smul_right]; ring
        have hx'_in : inPolytope L_eq L_ineq x' := by
          refine ⟨fun g hg => ?_, fun g hg => ?_⟩
          · rw [heval_x', hx.1 g hg, hu_active g (heq_sub g hg) (hx.1 g hg)]; ring
          · rw [heval_x']
            by_cases hneg : inner ℝ g.normal u < 0
            · have hle := hgStar_min g hg hneg
              have hden : 0 < -inner ℝ g.normal u := by linarith
              have hmul : t * (-inner ℝ g.normal u) ≤ g.eval x := (le_div_iff₀ hden).mp hle
              linarith
            · nlinarith [hx.2 g hg]
        have hgStar_zero : gStar.eval x' = 0 := by
          rw [heval_x']
          have hne : inner ℝ gStar.normal u ≠ 0 := by linarith
          dsimp [t]; field_simp [hne]; ring
        have hsub_span : activeSpan x ≤ activeSpan x' := by
          apply Submodule.span_mono
          rintro w ⟨g, hg, h0, rfl⟩
          refine ⟨g, hg, ?_, rfl⟩
          rw [heval_x', h0, hu_active g hg h0]; ring
        have hstrict : activeSpan x < activeSpan x' := by
          refine lt_of_le_of_ne hsub_span ?_
          intro hEq
          have hmem : gStar.normal ∈ activeSpan x := by
            rw [hEq]
            exact Submodule.subset_span ⟨gStar, hineq_sub gStar hgStar_mem, hgStar_zero, rfl⟩
          have h0 : inner ℝ gStar.normal u = 0 :=
            ((Submodule.mem_orthogonal (activeSpan x) u).mp hu_orth) _ hmem
          linarith
        have hfr_inc : Module.finrank ℝ (activeSpan x) < Module.finrank ℝ (activeSpan x') :=
          Submodule.finrank_lt_finrank_of_lt hstrict
        exact ih x' hx'_in (by omega)
  exact hind d x₀ hx₀ (Nat.sub_le _ _)

/-! ### Recursive Pulling Triangulation `rTriangulatePolytope` -/

/-- Test `inPolytope L_eq L_ineq x` in `RealRAM`. -/
private def rInPolytope {d : ℕ} (L_eq L_ineq : List (AffineFunc d)) (x : Point d) :
    RealRAM Bool := do
  let okEq ← rFoldl (fun ok g =>
    if !ok then pure false
    else do
      let v ← rEvalAffine g x
      rEq v 0) true L_eq
  if !okEq then
    pure false
  else
    rFoldl (fun ok g =>
      if !ok then pure false
      else do
        let v ← rEvalAffine g x
        rLe 0 v) true L_ineq

private lemma ramSteps_rInPolytope_le {d : ℕ} (L_eq L_ineq : List (AffineFunc d)) (x : Point d) :
    ramSteps (rInPolytope L_eq L_ineq x) ≤ (L_eq.length + L_ineq.length) * (2 * d + 3) := by
  unfold rInPolytope
  simp only [ramSteps_bind]
  have h1 : ramSteps (rFoldl (fun ok g =>
      if !ok then pure false else do let v ← rEvalAffine g x; rEq v 0) true L_eq) ≤
      L_eq.length * (2 * d + 3) := by
    apply ramSteps_rFoldl_le
    intro ok g
    split_ifs
    · simp
    · simp only [ramSteps_bind, ramSteps_rEvalAffine, ramSteps_rEq]; omega
  have h2 : ramSteps (rFoldl (fun ok g =>
      if !ok then pure false else do let v ← rEvalAffine g x; rLe 0 v) true L_ineq) ≤
      L_ineq.length * (2 * d + 3) := by
    apply ramSteps_rFoldl_le
    intro ok g
    split_ifs
    · simp
    · simp only [ramSteps_bind, ramSteps_rEvalAffine, ramSteps_rLe]; omega
  have heq : (L_eq.length + L_ineq.length) * (2 * d + 3) =
      L_eq.length * (2 * d + 3) + L_ineq.length * (2 * d + 3) := by ring
  split_ifs
  · simp only [ramSteps_pure, add_zero]; omega
  · omega

private lemma ramEval_rFoldl_and {α : Type} (P : α → RealRAM Bool) :
    ∀ (ls : List α) (init : Bool),
      ramEval (rFoldl (fun ok a => if !ok then pure false else P a) init ls) = true ↔
        init = true ∧ ∀ a ∈ ls, ramEval (P a) = true
  | [], init => by rw [ramEval_rFoldl]; simp
  | a :: rest, init => by
      rw [ramEval_rFoldl, List.foldl_cons, ← ramEval_rFoldl, ramEval_rFoldl_and P rest]
      cases init with
      | false =>
        simp only [Bool.not_false, ↓reduceIte, ramEval_pure, Bool.false_eq_true, false_and]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
        constructor
        · rintro ⟨ha, hrest⟩ x hx
          rw [List.mem_cons] at hx
          rcases hx with rfl | hm
          · exact ha
          · exact hrest x hm
        · intro hall
          exact ⟨hall a (List.mem_cons_self ..), fun x hx => hall x (List.mem_cons_of_mem _ hx)⟩

private lemma ramEval_rInPolytope_iff {d : ℕ} (L_eq L_ineq : List (AffineFunc d)) (x : Point d) :
    ramEval (rInPolytope L_eq L_ineq x) = true ↔ inPolytope L_eq L_ineq x := by
  unfold rInPolytope inPolytope
  simp only [ramEval_bind]
  have h1 := ramEval_rFoldl_and (fun g => do let v ← rEvalAffine g x; rEq v 0) L_eq true
  have h2 := ramEval_rFoldl_and (fun g => do let v ← rEvalAffine g x; rLe 0 v) L_ineq true
  cases heq1 : ramEval (rFoldl (fun ok g =>
      if !ok then pure false else do let v ← rEvalAffine g x; rEq v 0) true L_eq) with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, ramEval_pure, Bool.false_eq_true, false_iff]
    intro h
    have ht : true = true ∧ ∀ g ∈ L_eq,
        ramEval (do let v ← rEvalAffine g x; rEq v 0) = true := by
      refine ⟨rfl, fun g hg => ?_⟩
      simp only [ramEval_bind, ramEval_rEvalAffine, ramEval_rEq_eq_true]
      exact h.1 g hg
    rw [← h1] at ht
    rw [heq1] at ht; simp at ht
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [h2]
    have heq_all : ∀ g ∈ L_eq, g.eval x = 0 := by
      intro g hg
      have := (h1.mp heq1).2 g hg
      simpa only [ramEval_bind, ramEval_rEvalAffine, ramEval_rEq_eq_true] using this
    constructor
    · intro ⟨_, hineq⟩
      refine ⟨heq_all, fun g hg => ?_⟩
      have := hineq g hg
      simpa only [ramEval_bind, ramEval_rEvalAffine, ramEval_rLe_eq_true] using this
    · intro ⟨_, hineq⟩
      refine ⟨rfl, fun g hg => ?_⟩
      simp only [ramEval_bind, ramEval_rEvalAffine, ramEval_rLe_eq_true]
      exact hineq g hg

/-- Filter `V` to vertices belonging to `inPolytope L_eq L_ineq`. -/
private def rFilterInPolytope {d : ℕ} (L_eq L_ineq : List (AffineFunc d)) (V : List (Point d)) :
    RealRAM (List (Point d)) :=
  rFoldl (fun acc v => do
    let ok ← rInPolytope L_eq L_ineq v
    pure (if ok then v :: acc else acc)) [] V

private lemma ramSteps_rFilterInPolytope_le {d : ℕ} (L_eq L_ineq : List (AffineFunc d))
    (V : List (Point d)) :
    ramSteps (rFilterInPolytope L_eq L_ineq V) ≤
      V.length * ((L_eq.length + L_ineq.length) * (2 * d + 3)) := by
  unfold rFilterInPolytope
  apply ramSteps_rFoldl_le
  intro acc v
  simp only [ramSteps_bind, ramSteps_pure, add_zero]
  exact ramSteps_rInPolytope_le L_eq L_ineq v

private lemma ramEval_rFilterInPolytope_spec {d : ℕ} (L_eq L_ineq : List (AffineFunc d))
    (V : List (Point d)) :
    (ramEval (rFilterInPolytope L_eq L_ineq V)).length ≤ V.length ∧
    ∀ v : Point d, v ∈ ramEval (rFilterInPolytope L_eq L_ineq V) ↔
      v ∈ V ∧ inPolytope L_eq L_ineq v := by
  unfold rFilterInPolytope
  rw [ramEval_rFoldl]
  have hgen : ∀ (acc ls : List (Point d)),
      let out := ls.foldl (fun a v =>
        if ramEval (rInPolytope L_eq L_ineq v) then v :: a else a) acc
      out.length ≤ acc.length + ls.length ∧
      ∀ v, v ∈ out ↔ v ∈ acc ∨ (v ∈ ls ∧ inPolytope L_eq L_ineq v) := by
    intro acc ls
    induction ls generalizing acc with
    | nil => simp
    | cons x rest ih =>
      simp only [List.foldl_cons, List.length_cons]
      split_ifs with hx
      · obtain ⟨hlen, hmem⟩ := ih (x :: acc)
        have hxp : inPolytope L_eq L_ineq x := (ramEval_rInPolytope_iff L_eq L_ineq x).mp hx
        refine ⟨by simp at hlen ⊢; omega, fun v => ?_⟩
        rw [hmem, List.mem_cons, List.mem_cons]
        constructor
        · rintro ((rfl | ha) | ⟨hr, hp⟩)
          · exact Or.inr ⟨Or.inl rfl, hxp⟩
          · exact Or.inl ha
          · exact Or.inr ⟨Or.inr hr, hp⟩
        · rintro (ha | ⟨rfl | hr, hp⟩)
          · exact Or.inl (Or.inr ha)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨hr, hp⟩
      · obtain ⟨hlen, hmem⟩ := ih acc
        have hxp : ¬ inPolytope L_eq L_ineq x := by
          intro h; exact hx ((ramEval_rInPolytope_iff L_eq L_ineq x).mpr h)
        refine ⟨by omega, fun v => ?_⟩
        rw [hmem, List.mem_cons]
        constructor
        · rintro (ha | ⟨hr, hp⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨Or.inr hr, hp⟩
        · rintro (ha | ⟨rfl | hr, hp⟩)
          · exact Or.inl ha
          · exact absurd hp hxp
          · exact Or.inr ⟨hr, hp⟩
  have hfn : (fun a (v : Point d) => ramEval (do
      let ok ← rInPolytope L_eq L_ineq v
      pure (if ok then v :: a else a))) =
      (fun a v => if ramEval (rInPolytope L_eq L_ineq v) then v :: a else a) := by
    funext a v; simp
  rw [hfn]
  obtain ⟨hlen, hmem⟩ := hgen [] V
  simpa using And.intro hlen hmem

/-- Recursive pulling triangulation of a bounded polytope `inPolytope L_eq L_ineq` of codimension
at least `d - k`, returning vertex lists of affinely independent simplices. -/
public def rTriangulatePolytope {d : ℕ} :
    ℕ → List (AffineFunc d) → List (AffineFunc d) → List (Point d) →
      RealRAM (List (List (Point d)))
  | 0, L_eq, L_ineq, V => do
    let vp ← rFilterInPolytope L_eq L_ineq V
    match vp with
    | [] => pure []
    | v₀ :: _ => pure [[v₀]]
  | k + 1, L_eq, L_ineq, V => do
    let vp ← rFilterInPolytope L_eq L_ineq V
    match vp with
    | [] => pure []
    | v₀ :: _ =>
      let facets ← rTriangulateFacets k v₀ L_eq L_ineq vp L_ineq
      pure ([v₀] :: facets)
where
  rTriangulateFacets (k : ℕ) (v₀ : Point d) (L_eq L_ineq : List (AffineFunc d))
      (vp : List (Point d)) : List (AffineFunc d) → RealRAM (List (List (Point d)))
    | [] => pure []
    | g :: rest => do
      let tail ← rTriangulateFacets k v₀ L_eq L_ineq vp rest
      let val ← rEvalAffine g v₀
      let le0 ← rLe val 0
      if le0 then
        pure tail
      else do
        let sub ← rTriangulatePolytope k (g :: L_eq) L_ineq vp
        pure (sub.map (v₀ :: ·) ++ tail)

public theorem ramEval_rTriangulatePolytope_length_le {d : ℕ} :
    ∀ (k : ℕ) (L_eq L_ineq : List (AffineFunc d)) (V : List (Point d)),
      (ramEval (rTriangulatePolytope k L_eq L_ineq V)).length ≤ (L_ineq.length + 1) ^ k
  | 0, L_eq, L_ineq, V => by
      simp only [rTriangulatePolytope, ramEval_bind, pow_zero]
      cases ramEval (rFilterInPolytope L_eq L_ineq V) <;> simp
  | k + 1, L_eq, L_ineq, V => by
      rw [rTriangulatePolytope, ramEval_bind]
      cases hvp : ramEval (rFilterInPolytope L_eq L_ineq V) with
      | nil => simp
      | cons v₀ rest =>
        simp only [ramEval_bind, ramEval_pure, List.length_cons]
        have hfac : ∀ gs : List (AffineFunc d),
            (ramEval (rTriangulatePolytope.rTriangulateFacets k v₀ L_eq L_ineq
              (v₀ :: rest) gs)).length ≤ gs.length * (L_ineq.length + 1) ^ k := by
          intro gs
          induction gs with
          | nil => simp [rTriangulatePolytope.rTriangulateFacets]
          | cons g tail ih =>
            simp only [rTriangulatePolytope.rTriangulateFacets, ramEval_bind, List.length_cons]
            have hexp : (tail.length + 1) * (L_ineq.length + 1) ^ k =
                (L_ineq.length + 1) ^ k + tail.length * (L_ineq.length + 1) ^ k := by ring
            split_ifs
            · simp only [ramEval_pure]; omega
            · simp only [ramEval_bind, ramEval_pure, List.length_append, List.length_map]
              have hsub := ramEval_rTriangulatePolytope_length_le k (g :: L_eq) L_ineq (v₀ :: rest)
              omega
        have h1 := hfac L_ineq
        have hpow : 1 + L_ineq.length * (L_ineq.length + 1) ^ k ≤
            (L_ineq.length + 1) ^ (k + 1) := by
          have h1le : 1 ≤ (L_ineq.length + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
          rw [pow_succ']
          have : (L_ineq.length + 1) * (L_ineq.length + 1) ^ k =
              (L_ineq.length + 1) ^ k + L_ineq.length * (L_ineq.length + 1) ^ k := by ring
          omega
        omega

public theorem ramSteps_rTriangulatePolytope_le {d : ℕ} :
    ∀ (k : ℕ) (L_eq L_ineq : List (AffineFunc d)) (V : List (Point d)),
      ramSteps (rTriangulatePolytope k L_eq L_ineq V) ≤
        (L_ineq.length + 1) ^ k *
          ((V.length + L_ineq.length + 1) *
            ((L_eq.length + k + L_ineq.length + 1) * (2 * d + 3)))
  | 0, L_eq, L_ineq, V => by
      simp only [rTriangulatePolytope, ramSteps_bind, pow_zero, one_mul, add_zero]
      have hfil := ramSteps_rFilterInPolytope_le L_eq L_ineq V
      have hle : V.length * ((L_eq.length + L_ineq.length) * (2 * d + 3)) ≤
          (V.length + L_ineq.length + 1) * ((L_eq.length + L_ineq.length + 1) * (2 * d + 3)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
      cases ramEval (rFilterInPolytope L_eq L_ineq V) <;>
        simp only [ramSteps_pure, add_zero] <;> omega
  | k + 1, L_eq, L_ineq, V => by
      rw [rTriangulatePolytope, ramSteps_bind]
      have hfil := ramSteps_rFilterInPolytope_le L_eq L_ineq V
      set C := (V.length + L_ineq.length + 1) *
        ((L_eq.length + (k + 1) + L_ineq.length + 1) * (2 * d + 3))
      cases hvp : ramEval (rFilterInPolytope L_eq L_ineq V) with
      | nil =>
        simp only [ramSteps_pure, add_zero]
        have h1 : V.length * ((L_eq.length + L_ineq.length) * (2 * d + 3)) ≤ C :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
        have h2 : 1 ≤ (L_ineq.length + 1) ^ (k + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
        calc
          ramSteps (rFilterInPolytope L_eq L_ineq V) ≤ C := le_trans hfil h1
          _ = 1 * C := (one_mul C).symm
          _ ≤ (L_ineq.length + 1) ^ (k + 1) * C := Nat.mul_le_mul_right C h2
      | cons v₀ rest =>
        simp only [ramSteps_bind, ramSteps_pure, add_zero]
        have hvp_len : rest.length + 1 ≤ V.length := by
          have := (ramEval_rFilterInPolytope_spec L_eq L_ineq V).1
          rw [hvp, List.length_cons] at this
          exact this
        have hfac : ∀ gs : List (AffineFunc d),
            ramSteps (rTriangulatePolytope.rTriangulateFacets k v₀ L_eq L_ineq (v₀ :: rest) gs) ≤
              gs.length * ((2 * d + 3) + (L_ineq.length + 1) ^ k * C) := by
          intro gs
          induction gs with
          | nil => simp [rTriangulatePolytope.rTriangulateFacets]
          | cons g tail ih =>
            simp only [rTriangulatePolytope.rTriangulateFacets, ramSteps_bind,
              ramSteps_rEvalAffine, ramSteps_rLe, List.length_cons]
            set U := (2 * d + 3) + (L_ineq.length + 1) ^ k * C
            have hexp : (tail.length + 1) * U = U + tail.length * U := by ring
            split_ifs
            · simp only [ramSteps_pure, add_zero]; omega
            · simp only [ramSteps_bind, ramSteps_pure, add_zero]
              have hsub := ramSteps_rTriangulatePolytope_le k (g :: L_eq) L_ineq (v₀ :: rest)
              simp only [List.length_cons] at hsub
              have hC_le : (rest.length + 1 + L_ineq.length + 1) *
                  ((L_eq.length + 1 + k + L_ineq.length + 1) * (2 * d + 3)) ≤ C := by
                dsimp [C]
                have hlen_eq : L_eq.length + 1 + k + L_ineq.length + 1 =
                    L_eq.length + (k + 1) + L_ineq.length + 1 := by omega
                rw [hlen_eq]
                exact Nat.mul_le_mul_right _ (by omega)
              have hsub' := le_trans hsub (Nat.mul_le_mul_left _ hC_le)
              omega
        have hfold := hfac L_ineq
        have hfil_plus : ramSteps (rFilterInPolytope L_eq L_ineq V) +
            L_ineq.length * (2 * d + 3) ≤ C := by
          have hmul : V.length * ((L_eq.length + L_ineq.length) * (2 * d + 3)) ≤
              V.length * ((L_eq.length + (k + 1) + L_ineq.length + 1) * (2 * d + 3)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
          have hmul2 : L_ineq.length * (2 * d + 3) ≤
              L_ineq.length * ((L_eq.length + (k + 1) + L_ineq.length + 1) * (2 * d + 3)) := by
            calc
              L_ineq.length * (2 * d + 3) = L_ineq.length * (1 * (2 * d + 3)) := by ring
              _ ≤ L_ineq.length * ((L_eq.length + (k + 1) + L_ineq.length + 1) * (2 * d + 3)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
          have hsum_le :
              V.length * ((L_eq.length + (k + 1) + L_ineq.length + 1) * (2 * d + 3)) +
              L_ineq.length * ((L_eq.length + (k + 1) + L_ineq.length + 1) * (2 * d + 3)) ≤ C := by
            dsimp [C]
            have : (V.length + L_ineq.length) *
                ((L_eq.length + (k + 1) + L_ineq.length + 1) * (2 * d + 3)) =
                V.length * ((L_eq.length + (k + 1) + L_ineq.length + 1) * (2 * d + 3)) +
                L_ineq.length * ((L_eq.length + (k + 1) + L_ineq.length + 1) * (2 * d + 3)) := by
              ring
            rw [← this]
            exact Nat.mul_le_mul_right _ (by omega)
          omega
        have hpow_le : C + L_ineq.length * ((L_ineq.length + 1) ^ k * C) ≤
            (L_ineq.length + 1) ^ (k + 1) * C := by
          have h1le : 1 ≤ (L_ineq.length + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
          calc
            C + L_ineq.length * ((L_ineq.length + 1) ^ k * C)
                = (1 + L_ineq.length * (L_ineq.length + 1) ^ k) * C := by ring
            _ ≤ ((L_ineq.length + 1) ^ k + L_ineq.length * (L_ineq.length + 1) ^ k) * C :=
                  Nat.mul_le_mul_right C (by omega)
            _ = (L_ineq.length + 1) ^ (k + 1) * C := by rw [pow_succ']; ring
        have hdist : L_ineq.length * ((2 * d + 3) + (L_ineq.length + 1) ^ k * C) =
            L_ineq.length * (2 * d + 3) + L_ineq.length * ((L_ineq.length + 1) ^ k * C) := by ring
        omega

/-- Adding a point `v₀` with `g.eval v₀ > 0` to an affinely independent list lying on `{g = 0}`
preserves affine independence. -/
private lemma affineIndependent_cons_of_eval_pos {d : ℕ} {g : AffineFunc d} {v₀ : Point d}
    (hv₀ : 0 < g.eval v₀) {W : List (Point d)} (hW_zero : ∀ w ∈ W, g.eval w = 0)
    (hind : AffineIndependent ℝ (fun i : Fin W.length => W[i.1]'i.2)) :
    AffineIndependent ℝ (fun i : Fin (v₀ :: W).length => (v₀ :: W)[i.1]'i.2) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ _ ⟨0, by simp⟩, Fintype.linearIndependent_iff]
  intro c hc
  have hsum_c : ∑ i : {i : Fin (v₀ :: W).length // i ≠ ⟨0, by simp⟩}, c i = 0 := by
    have hinner := congrArg (fun x : Point d => inner ℝ g.normal x) hc
    rw [inner_zero_right, inner_sum] at hinner
    have hterm : ∀ i : {i : Fin (v₀ :: W).length // i ≠ ⟨0, by simp⟩},
        inner ℝ g.normal (c i • ((v₀ :: W)[i.1.1]'i.1.2 -ᵥ (v₀ :: W)[0]'(by simp))) =
          c i * (-g.eval v₀) := by
      intro i
      rw [inner_smul_right, vsub_eq_sub, inner_sub_right]
      have hi_pos : 0 < i.1.1 := by
        by_contra h0
        apply i.2; apply Fin.ext; dsimp; omega
      have hi_lt : i.1.1 < W.length + 1 := i.1.2
      have hget : (v₀ :: W)[i.1.1]'i.1.2 = W[i.1.1 - 1]'(by omega) := by
        obtain ⟨m, hm⟩ : ∃ m, i.1.1 = m + 1 := ⟨i.1.1 - 1, by omega⟩
        simp [hm]
      have hw0 : g.eval ((v₀ :: W)[i.1.1]'i.1.2) = 0 := by
        rw [hget]; exact hW_zero _ (List.getElem_mem _)
      have hrew : inner ℝ g.normal ((v₀ :: W)[i.1.1]'i.1.2) - inner ℝ g.normal v₀ =
          g.eval ((v₀ :: W)[i.1.1]'i.1.2) - g.eval v₀ := by
        simp only [AffineFunc.eval_eq]; ring
      change c i * (inner ℝ g.normal ((v₀ :: W)[i.1.1]'i.1.2) - inner ℝ g.normal v₀) = _
      rw [hrew, hw0, zero_sub]
    simp_rw [hterm, ← Finset.sum_mul] at hinner
    have hne : -g.eval v₀ ≠ 0 := by linarith
    exact (mul_eq_zero.mp hinner).resolve_right hne
  let e : Fin W.length ≃ {i : Fin (v₀ :: W).length // i ≠ ⟨0, by simp⟩} :=
    { toFun := fun k => ⟨⟨k.1 + 1, by simp⟩, fun h => by
        have := congrArg Fin.val h; dsimp at this; omega⟩
      invFun := fun i => ⟨i.1.1 - 1, by
        have hpos : 0 < i.1.1 := by
          by_contra h0; apply i.2; apply Fin.ext; dsimp; omega
        have hi_lt : i.1.1 < W.length + 1 := i.1.2; omega⟩
      left_inv := fun k => by apply Fin.ext; dsimp
      right_inv := fun i => by
        apply Subtype.ext; apply Fin.ext
        have hpos : 0 < i.1.1 := by
          by_contra h0; apply i.2; apply Fin.ext; dsimp; omega
        dsimp; omega }
  have hc_sum0 : ∑ k : Fin W.length, c (e k) = 0 := by
    rw [← hsum_c]; exact Equiv.sum_comp e c
  have hcomb0 : ∑ k : Fin W.length, c (e k) • W[k.1]'k.2 = 0 := by
    have hrew : ∑ k : Fin W.length, c (e k) • W[k.1]'k.2 =
        ∑ i : {i : Fin (v₀ :: W).length // i ≠ ⟨0, by simp⟩},
          c i • ((v₀ :: W)[i.1.1]'i.1.2 -ᵥ (v₀ :: W)[0]'(by simp)) := by
      rw [← Equiv.sum_comp e]
      have hv0_sum : ∑ k : Fin W.length, c (e k) • (W[k.1]'k.2 - v₀) =
          (∑ k : Fin W.length, c (e k) • W[k.1]'k.2) - (∑ k : Fin W.length, c (e k)) • v₀ := by
        rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro k _; rw [smul_sub]
      have heq : ∑ k : Fin W.length,
            c (e k) • ((v₀ :: W)[(e k).1.1]'(e k).1.2 -ᵥ (v₀ :: W)[0]'(by simp)) =
          ∑ k : Fin W.length, c (e k) • (W[k.1]'k.2 - v₀) := by
        apply Finset.sum_congr rfl; intro k _
        have hv1 : (v₀ :: W)[(e k).1.1]'(e k).1.2 = W[k.1]'k.2 := rfl
        rw [hv1]; rfl
      rw [heq, hv0_sum, hc_sum0, zero_smul, sub_zero]
    rw [hrew, hc]
  intro i
  have h0 := (affineIndependent_iff.mp hind) Finset.univ (fun k => c (e k)) hc_sum0 hcomb0
    (e.symm i) (Finset.mem_univ _)
  rwa [Equiv.apply_symm_apply] at h0

private lemma affineIndependent_singleton_list {d : ℕ} (v₀ : Point d) :
    AffineIndependent ℝ (fun i : Fin ([v₀]).length => ([v₀])[i.1]'i.2) := by
  have : Subsingleton (Fin ([v₀]).length) :=
    ⟨fun a b => Fin.ext (by
      have ha := a.2; have hb := b.2
      simp only [List.length_singleton] at ha hb; omega)⟩
  exact affineIndependent_of_subsingleton ℝ _

/-- Every simplex emitted by `rTriangulatePolytope` is nonempty, has `≤ k + 1` vertices all inside
`inPolytope L_eq L_ineq`, and is affinely independent. -/
public theorem ramEval_rTriangulatePolytope_valid {d : ℕ} :
    ∀ (k : ℕ) (L_eq L_ineq : List (AffineFunc d)) (V : List (Point d)) (W : List (Point d)),
      W ∈ ramEval (rTriangulatePolytope k L_eq L_ineq V) →
      W ≠ [] ∧ W.length ≤ k + 1 ∧
      (∀ w ∈ W, inPolytope L_eq L_ineq w) ∧
      AffineIndependent ℝ (fun i : Fin W.length => W[i.1]'i.2)
  | 0, L_eq, L_ineq, V, W, hW => by
      simp only [rTriangulatePolytope, ramEval_bind] at hW
      cases hvp : ramEval (rFilterInPolytope L_eq L_ineq V) with
      | nil => rw [hvp] at hW; simp at hW
      | cons v₀ rest =>
        rw [hvp] at hW
        simp only [ramEval_pure, List.mem_singleton] at hW
        subst hW
        have hv₀ : inPolytope L_eq L_ineq v₀ := by
          have hmem : v₀ ∈ ramEval (rFilterInPolytope L_eq L_ineq V) := by rw [hvp]; simp
          exact ((ramEval_rFilterInPolytope_spec L_eq L_ineq V).2 v₀).mp hmem |>.2
        exact ⟨by simp, by simp, fun w hw => by simp only [List.mem_singleton] at hw; rwa [hw],
          affineIndependent_singleton_list v₀⟩
  | k + 1, L_eq, L_ineq, V, W, hW => by
      rw [rTriangulatePolytope, ramEval_bind] at hW
      cases hvp : ramEval (rFilterInPolytope L_eq L_ineq V) with
      | nil => rw [hvp] at hW; simp at hW
      | cons v₀ rest =>
        rw [hvp] at hW
        simp only [ramEval_bind, ramEval_pure, List.mem_cons] at hW
        have hv₀ : inPolytope L_eq L_ineq v₀ := by
          have hmem : v₀ ∈ ramEval (rFilterInPolytope L_eq L_ineq V) := by rw [hvp]; simp
          exact ((ramEval_rFilterInPolytope_spec L_eq L_ineq V).2 v₀).mp hmem |>.2
        rcases hW with rfl | hfac
        · exact ⟨by simp, by simp, fun w hw => by simp only [List.mem_singleton] at hw; rwa [hw],
            affineIndependent_singleton_list v₀⟩
        · have hfac_mem : ∀ gs : List (AffineFunc d),
              W ∈ ramEval (rTriangulatePolytope.rTriangulateFacets k v₀ L_eq L_ineq
                (v₀ :: rest) gs) →
              ∃ g ∈ gs, 0 < g.eval v₀ ∧
                ∃ W' ∈ ramEval (rTriangulatePolytope k (g :: L_eq) L_ineq (v₀ :: rest)),
                  W = v₀ :: W' := by
            intro gs
            induction gs with
            | nil => intro h; simp [rTriangulatePolytope.rTriangulateFacets] at h
            | cons g tail ih =>
              intro h
              simp only [rTriangulatePolytope.rTriangulateFacets, ramEval_bind] at h
              split_ifs at h with hle
              · simp only [ramEval_pure] at h
                obtain ⟨g', hg', hpos', W', hW', hEq⟩ := ih h
                exact ⟨g', List.mem_cons_of_mem _ hg', hpos', W', hW', hEq⟩
              · simp only [ramEval_bind, ramEval_pure, List.mem_append, List.mem_map] at h
                rcases h with ⟨W', hW', hEq⟩ | htail
                · have hpos : 0 < g.eval v₀ := by
                    rw [ramEval_rEvalAffine] at hle
                    exact (ramEval_rLe_eq_false _ _).mp (Bool.eq_false_iff.mpr hle)
                  exact ⟨g, List.mem_cons_self .., hpos, W', hW', hEq.symm⟩
                · obtain ⟨g', hg', hpos', W', hW', hEq⟩ := ih htail
                  exact ⟨g', List.mem_cons_of_mem _ hg', hpos', W', hW', hEq⟩
          obtain ⟨g, _, hpos, W', hW'_mem, rfl⟩ := hfac_mem L_ineq hfac
          obtain ⟨_, hlen', hin', hind'⟩ :=
            ramEval_rTriangulatePolytope_valid k (g :: L_eq) L_ineq (v₀ :: rest) W' hW'_mem
          refine ⟨by simp, by simp; omega, ?_, ?_⟩
          · intro w hw
            rw [List.mem_cons] at hw
            rcases hw with rfl | hm
            · exact hv₀
            · have hp := hin' w hm
              exact ⟨fun f hf => hp.1 f (List.mem_cons_of_mem _ hf), hp.2⟩
          · exact affineIndependent_cons_of_eval_pos hpos
              (fun w hw => (hin' w hw).1 g (List.mem_cons_self ..)) hind'

/-- Exact covering theorem for `rTriangulatePolytope`: every point `q` in the polytope lies in
the convex hull of some emitted simplex whenever `d - dim(span L_eq) ≤ k`. -/
public theorem ramEval_rTriangulatePolytope_covers {d : ℕ} :
    ∀ (k : ℕ) (L L_eq L_ineq : List (AffineFunc d)) (V : List (Point d)),
      (∀ g ∈ simplexBounds d, g ∈ L_ineq) →
      (∀ g ∈ L_eq, g ∈ L) →
      (∀ g ∈ L_ineq, g ∈ L) →
      (∀ v ∈ ramEval (rAllVertices d L), inPolytope L_eq L_ineq v → v ∈ V) →
      d - Module.finrank ℝ (Submodule.span ℝ {u : Point d | ∃ g ∈ L_eq, g.normal = u}) ≤ k →
      ∀ q : Point d, inPolytope L_eq L_ineq q →
        ∃ W ∈ ramEval (rTriangulatePolytope k L_eq L_ineq V),
          q ∈ convexHull ℝ {w : Point d | w ∈ W}
  | 0, L, L_eq, L_ineq, V, hstd, heq_sub, hineq_sub, hV_has, hdim, q, hq => by
      obtain ⟨vEx, hvEx_all, hvEx_in⟩ := exists_mem_rAllVertices hstd heq_sub hineq_sub hq
      have hvp_ne : ramEval (rFilterInPolytope L_eq L_ineq V) ≠ [] := by
        intro h0
        have hm : vEx ∈ ramEval (rFilterInPolytope L_eq L_ineq V) :=
          (ramEval_rFilterInPolytope_spec L_eq L_ineq V).2 vEx |>.mpr
            ⟨hV_has vEx hvEx_all hvEx_in, hvEx_in⟩
        rw [h0] at hm; simp at hm
      cases hvp : ramEval (rFilterInPolytope L_eq L_ineq V) with
      | nil => exact absurd hvp hvp_ne
      | cons v₀ rest =>
        have hv₀ : inPolytope L_eq L_ineq v₀ := by
          have hm : v₀ ∈ ramEval (rFilterInPolytope L_eq L_ineq V) := by rw [hvp]; simp
          exact ((ramEval_rFilterInPolytope_spec L_eq L_ineq V).2 v₀).mp hm |>.2
        let Wspan : Submodule ℝ (Point d) :=
          Submodule.span ℝ {u : Point d | ∃ g ∈ L_eq, g.normal = u}
        have hdimW : d - Module.finrank ℝ Wspan ≤ 0 := hdim
        have hfr_le : Module.finrank ℝ Wspan ≤ d := by
          have := Submodule.finrank_le Wspan; rwa [finrank_euclideanSpace_fin] at this
        have htop : Wspan = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [finrank_euclideanSpace_fin]; omega)
        have hqv₀ : q = v₀ := by
          have horth : q - v₀ ∈ Wspanᗮ := by
            rw [Submodule.mem_orthogonal]
            intro w hw
            induction hw using Submodule.span_induction with
            | mem u hu =>
              obtain ⟨g, hg, rfl⟩ := hu
              have h1 := hq.1 g hg
              have h2 := hv₀.1 g hg
              simp only [AffineFunc.eval_eq] at h1 h2
              rw [inner_sub_right]; linarith
            | zero => simp
            | add x y _ _ ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
            | smul a x _ ihx => rw [inner_smul_left, ihx, mul_zero]
          rw [htop, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at horth
          exact sub_eq_zero.mp horth
        refine ⟨[v₀], ?_, ?_⟩
        · simp only [rTriangulatePolytope, ramEval_bind, hvp, ramEval_pure, List.mem_singleton]
        · rw [hqv₀]
          exact subset_convexHull ℝ _ (by simp)
  | k + 1, L, L_eq, L_ineq, V, hstd, heq_sub, hineq_sub, hV_has, hdim, q, hq => by
      obtain ⟨vEx, hvEx_all, hvEx_in⟩ := exists_mem_rAllVertices hstd heq_sub hineq_sub hq
      have hvp_ne : ramEval (rFilterInPolytope L_eq L_ineq V) ≠ [] := by
        intro h0
        have hm : vEx ∈ ramEval (rFilterInPolytope L_eq L_ineq V) :=
          (ramEval_rFilterInPolytope_spec L_eq L_ineq V).2 vEx |>.mpr
            ⟨hV_has vEx hvEx_all hvEx_in, hvEx_in⟩
        rw [h0] at hm; simp at hm
      cases hvp : ramEval (rFilterInPolytope L_eq L_ineq V) with
      | nil => exact absurd hvp hvp_ne
      | cons v₀ rest =>
        have hv₀ : inPolytope L_eq L_ineq v₀ := by
          have hm : v₀ ∈ ramEval (rFilterInPolytope L_eq L_ineq V) := by rw [hvp]; simp
          exact ((ramEval_rFilterInPolytope_spec L_eq L_ineq V).2 v₀).mp hm |>.2
        by_cases hqv₀ : q = v₀
        · refine ⟨[v₀], ?_, ?_⟩
          · rw [rTriangulatePolytope, ramEval_bind, hvp]
            simp only [ramEval_bind, ramEval_pure, List.mem_cons, true_or]
          · rw [hqv₀]; exact subset_convexHull ℝ _ (by simp)
        · set u : Point d := q - v₀
          have hu_ne : u ≠ 0 := sub_ne_zero.mpr hqv₀
          obtain ⟨g₀, hg₀_std, hg₀_neg⟩ := exists_simplexBound_inner_neg hu_ne
          obtain ⟨gStar, hgStar_mem, hgStar_neg, hgStar_min⟩ :=
            exists_min_ray_hit L_ineq v₀ u ⟨g₀, hstd g₀ hg₀_std, hg₀_neg⟩
          have hgStar_eval_q : gStar.eval q = gStar.eval v₀ + inner ℝ gStar.normal u := by
            simp only [AffineFunc.eval_eq, u, inner_sub_right]; ring
          have hgStar_pos : 0 < gStar.eval v₀ := by linarith [hq.2 gStar hgStar_mem]
          set t : ℝ := gStar.eval v₀ / (-inner ℝ gStar.normal u)
          have ht_ge1 : 1 ≤ t := by
            dsimp [t]
            rw [one_le_div (by linarith)]
            linarith [hq.2 gStar hgStar_mem]
          set q' : Point d := v₀ + t • u
          have heval_q' : ∀ g : AffineFunc d, g.eval q' = g.eval v₀ + t * inner ℝ g.normal u := by
            intro g; simp only [AffineFunc.eval_eq, q', inner_add_right, inner_smul_right]; ring
          have hq'_in : inPolytope (gStar :: L_eq) L_ineq q' := by
            refine ⟨fun g hg => ?_, fun g hg => ?_⟩
            · rw [List.mem_cons] at hg
              rcases hg with hgg | hm
              · rw [hgg, heval_q']
                have hne : inner ℝ gStar.normal u ≠ 0 := by linarith
                dsimp [t]; field_simp [hne]; ring
              · rw [heval_q']
                have h1 := hq.1 g hm
                have h2 := hv₀.1 g hm
                have hinner0 : inner ℝ g.normal u = 0 := by
                  simp only [AffineFunc.eval_eq] at h1 h2
                  rw [show u = q - v₀ from rfl, inner_sub_right]; linarith
                rw [h2, hinner0]; ring
            · rw [heval_q']
              by_cases hneg : inner ℝ g.normal u < 0
              · have hle := hgStar_min g hg hneg
                have hden : 0 < -inner ℝ g.normal u := by linarith
                have hmul : t * (-inner ℝ g.normal u) ≤ g.eval v₀ := (le_div_iff₀ hden).mp hle
                linarith
              · nlinarith [hv₀.2 g hg]
          let S₁ : Submodule ℝ (Point d) :=
            Submodule.span ℝ {w : Point d | ∃ g ∈ L_eq, g.normal = w}
          let S₂ : Submodule ℝ (Point d) :=
            Submodule.span ℝ {w : Point d | ∃ g ∈ gStar :: L_eq, g.normal = w}
          have hdimS₁ : d - Module.finrank ℝ S₁ ≤ k + 1 := hdim
          have hS_le : S₁ ≤ S₂ := Submodule.span_mono (fun w ⟨g, hg, hw⟩ =>
            ⟨g, List.mem_cons_of_mem _ hg, hw⟩)
          have hS_lt : S₁ < S₂ := by
            refine lt_of_le_of_ne hS_le ?_
            intro hEq
            have hmem : gStar.normal ∈ S₁ := by
              rw [hEq]; exact Submodule.subset_span ⟨gStar, List.mem_cons_self .., rfl⟩
            have horth : ∀ w ∈ S₁, inner ℝ w u = 0 := by
              intro w hw
              induction hw using Submodule.span_induction with
              | mem y hy =>
                obtain ⟨g, hg, rfl⟩ := hy
                have h1 := hq.1 g hg; have h2 := hv₀.1 g hg
                simp only [AffineFunc.eval_eq] at h1 h2
                rw [show u = q - v₀ from rfl, inner_sub_right]; linarith
              | zero => simp
              | add x y _ _ ihx ihy => rw [inner_add_left, ihx, ihy, add_zero]
              | smul a x _ ihx => rw [inner_smul_left, ihx, mul_zero]
            have := horth gStar.normal hmem
            linarith
          have hdim' : d - Module.finrank ℝ S₂ ≤ k := by
            have := Submodule.finrank_lt_finrank_of_lt hS_lt
            omega
          have hvp_has : ∀ v ∈ ramEval (rAllVertices d L),
              inPolytope (gStar :: L_eq) L_ineq v → v ∈ v₀ :: rest := by
            intro v hv_all hv_in
            rw [← hvp]
            have hv_old : inPolytope L_eq L_ineq v :=
              ⟨fun g hg => hv_in.1 g (List.mem_cons_of_mem _ hg), hv_in.2⟩
            exact (ramEval_rFilterInPolytope_spec L_eq L_ineq V).2 v |>.mpr
              ⟨hV_has v hv_all hv_old, hv_old⟩
          have heq_sub' : ∀ g ∈ gStar :: L_eq, g ∈ L := by
            intro g hg; rw [List.mem_cons] at hg
            rcases hg with hgg | hm
            · rw [hgg]; exact hineq_sub gStar hgStar_mem
            · exact heq_sub g hm
          obtain ⟨W', hW'_mem, hq'_hull⟩ :=
            ramEval_rTriangulatePolytope_covers k L (gStar :: L_eq) L_ineq (v₀ :: rest)
              hstd heq_sub' hineq_sub hvp_has hdim' q' hq'_in
          have hfac_in : ∀ gs : List (AffineFunc d), gStar ∈ gs →
              v₀ :: W' ∈ ramEval (rTriangulatePolytope.rTriangulateFacets k v₀ L_eq L_ineq
                (v₀ :: rest) gs) := by
            intro gs
            induction gs with
            | nil => intro h; simp at h
            | cons g tail ih =>
              intro hmem
              simp only [rTriangulatePolytope.rTriangulateFacets, ramEval_bind]
              rw [List.mem_cons] at hmem
              rcases hmem with hgg | htail
              · rw [← hgg, ramEval_rEvalAffine]
                have hnotle : ramEval (rLe (gStar.eval v₀) 0) = false :=
                  (ramEval_rLe_eq_false _ _).mpr hgStar_pos
                simp only [hnotle, Bool.false_eq_true, ↓reduceIte, ramEval_bind, ramEval_pure,
                  List.mem_append, List.mem_map]
                exact Or.inl ⟨W', hW'_mem, rfl⟩
              · split_ifs
                · simp only [ramEval_pure]; exact ih htail
                · simp only [ramEval_bind, ramEval_pure, List.mem_append]
                  exact Or.inr (ih htail)
          refine ⟨v₀ :: W', ?_, ?_⟩
          · rw [rTriangulatePolytope, ramEval_bind, hvp]
            simp only [ramEval_bind, ramEval_pure, List.mem_cons]
            exact Or.inr (hfac_in L_ineq hgStar_mem)
          · have hconv := convex_convexHull ℝ {w : Point d | w ∈ v₀ :: W'}
            have hv₀_hull : v₀ ∈ convexHull ℝ {w : Point d | w ∈ v₀ :: W'} :=
              subset_convexHull ℝ _ (by simp)
            have hq'_hull2 : q' ∈ convexHull ℝ {w : Point d | w ∈ v₀ :: W'} :=
              convexHull_mono (fun w hw => List.mem_cons_of_mem _ hw) hq'_hull
            have hlam_pos : 0 ≤ 1 / t := by positivity
            have h1_lam : 0 ≤ 1 - 1 / t := by
              have : 1 / t ≤ 1 := (div_le_one (by linarith)).mpr ht_ge1
              linarith
            have hq_comb : (1 - 1 / t) • v₀ + (1 / t) • q' = q := by
              ext i
              simp only [q', u, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
              have ht_ne : t ≠ 0 := by linarith
              field_simp [ht_ne]
              ring
            rw [← hq_comb]
            exact hconv hv₀_hull hq'_hull2 h1_lam hlam_pos (by ring)

end Papers.arxiv_2411_06114
