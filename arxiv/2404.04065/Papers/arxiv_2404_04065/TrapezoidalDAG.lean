module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Tsuri Farhana, Matthew J.
   Katz, Indu Ramesh, "Discrete Fréchet Distance Oracles", arXiv:2404.04065v1,
   https://arxiv.org/abs/2404.04065v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04065.TrapezoidalCount
public import Papers.arxiv_2404_04065.TrapezoidalRefine
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Linear-Space Logarithmic-Query Planar Point-Location DAG

Constructs a deterministic `SearchDAG` for any non-crossing family of `M` planar segments, rays,
or lines (`NonCrossing segs`) via Seidel's randomized incremental trapezoidal map and exact
finite-averaging / base-2 MGF backwards analysis:

* Exact linear space: `D.numNodes ≤ 152 * M + 2`.
* Exact worst-case logarithmic query comparisons: `D.steps q ≤ 21 * (Nat.log 2 (M + 4) + 1) + 12`.
* Exact closed-trapezoid localization for every `q : Point2` (including boundaries and vertices).
-/

public section

namespace Papers.arxiv_2404_04065

/-! ### Section 1: Converting a Forward DAG to a `SearchDAG` -/

private def revFin {N : ℕ} (i : Fin N) : Fin N := ⟨N - 1 - i.val, by omega⟩

private lemma revFin_revFin {N : ℕ} (i : Fin N) : revFin (revFin i) = i := by
  apply Fin.ext; dsimp only [revFin]; have := i.isLt; omega

private def mapDAGNode {N : ℕ} {α β : Type*} (f : α → β) :
    DAGNode N α → DAGNode N β
  | .leaf v => .leaf (f v)
  | .xNode x₀ lo hi => .xNode x₀ (revFin lo) (revFin hi)
  | .yNode a b lo hi => .yNode a b (revFin lo) (revFin hi)

/-- Convert a forward-indexed `FwdDAG` into a `SearchDAG` with orthogonal frame rotation
`(cosθ, sinθ)` and leaf relabeling `f`. -/
def FwdDAG.toSearchDAG {α β : Type*} (D : FwdDAG α) (cosθ sinθ : ℝ)
    (hunit : cosθ ^ 2 + sinθ ^ 2 = 1) (f : α → β) : SearchDAG β where
  numNodes := D.numNodes
  nodes := fun i ↦ mapDAGNode f (D.nodes (revFin i))
  root := revFin D.root
  acyclic := by
    intro i
    have hac := D.acyclic (revFin i)
    cases h : D.nodes (revFin i) with
    | leaf v => trivial
    | xNode x₀ lo hi =>
      rw [h, DAGNode.isFwdAcyclicAt_xNode] at hac
      dsimp only [mapDAGNode]
      rw [DAGNode.isAcyclicAt_xNode]
      dsimp only [revFin] at hac ⊢
      have := i.isLt; have := lo.isLt; have := hi.isLt; omega
    | yNode a b lo hi =>
      rw [h, DAGNode.isFwdAcyclicAt_yNode] at hac
      dsimp only [mapDAGNode]
      rw [DAGNode.isAcyclicAt_yNode]
      dsimp only [revFin] at hac ⊢
      have := i.isLt; have := lo.isLt; have := hi.isLt; omega
  cosθ := cosθ
  sinθ := sinθ
  unit_rot := hunit

private lemma searchDAG_evalAt_eq_fwdDAG {α β : Type*} (D : FwdDAG α) (cosθ sinθ : ℝ)
    (hunit : cosθ ^ 2 + sinθ ^ 2 = 1) (f : α → β) (q : Point2) :
    let S := D.toSearchDAG cosθ sinθ hunit f
    let rq : ℝ × ℝ := (S.rotX q, S.rotY q)
    ∀ (d : ℕ) (idx : Fin D.numNodes), D.numNodes - idx.val ≤ d →
      S.evalAt q (revFin idx) = (f (D.evalAt rq idx).1, (D.evalAt rq idx).2) := by
  intro S rq d
  induction d with
  | zero =>
    intro idx hd; have := idx.isLt; omega
  | succ d ih =>
    intro idx hd
    have hnd : S.nodes (revFin idx) = mapDAGNode f (D.nodes idx) := by
      dsimp only [S, FwdDAG.toSearchDAG]; rw [revFin_revFin]
    cases h : D.nodes idx with
    | leaf v =>
      rw [FwdDAG.evalAt_leaf D rq h]
      have hnd' : S.nodes (revFin idx) = .leaf (f v) := by rw [hnd, h]; rfl
      rw [SearchDAG.evalAt_leaf S q hnd']
    | xNode x₀ lo hi =>
      have hac := D.acyclic idx; rw [h, DAGNode.isFwdAcyclicAt_xNode] at hac
      have hlo_lt := lo.isLt; have hhi_lt := hi.isLt
      rw [FwdDAG.evalAt_xNode D rq h]
      have hnd' : S.nodes (revFin idx) = .xNode x₀ (revFin lo) (revFin hi) := by
        rw [hnd, h]; rfl
      rw [SearchDAG.evalAt_xNode S q hnd']
      by_cases hle : S.rotX q ≤ x₀
      · simp only [hle, ↓reduceIte, rq, ih lo (by omega)]
      · simp only [hle, ↓reduceIte, rq, ih hi (by omega)]
    | yNode a b lo hi =>
      have hac := D.acyclic idx; rw [h, DAGNode.isFwdAcyclicAt_yNode] at hac
      have hlo_lt := lo.isLt; have hhi_lt := hi.isLt
      rw [FwdDAG.evalAt_yNode D rq h]
      have hnd' : S.nodes (revFin idx) = .yNode a b (revFin lo) (revFin hi) := by
        rw [hnd, h]; rfl
      rw [SearchDAG.evalAt_yNode S q hnd']
      by_cases hle : S.rotY q ≤ a * S.rotX q + b
      · simp only [hle, ↓reduceIte, rq, ih lo (by omega)]
      · simp only [hle, ↓reduceIte, rq, ih hi (by omega)]

theorem FwdDAG.toSearchDAG_eval {α β : Type*} (D : FwdDAG α) (cosθ sinθ : ℝ)
    (hunit : cosθ ^ 2 + sinθ ^ 2 = 1) (f : α → β) (q : Point2) :
    let S := D.toSearchDAG cosθ sinθ hunit f
    S.eval q = f (D.eval (S.rotX q, S.rotY q)) := by
  intro S
  have := searchDAG_evalAt_eq_fwdDAG D cosθ sinθ hunit f q D.numNodes D.root (by omega)
  exact congrArg Prod.fst this

theorem FwdDAG.toSearchDAG_steps {α β : Type*} (D : FwdDAG α) (cosθ sinθ : ℝ)
    (hunit : cosθ ^ 2 + sinθ ^ 2 = 1) (f : α → β) (q : Point2) :
    let S := D.toSearchDAG cosθ sinθ hunit f
    S.steps q = D.steps (S.rotX q, S.rotY q) := by
  intro S
  have := searchDAG_evalAt_eq_fwdDAG D cosθ sinθ hunit f q D.numNodes D.root (by omega)
  exact congrArg Prod.snd this

/-! ### Section 2: Sign Agreement, Infinitesimal Perturbation, and Finite Representatives -/

/-- If `q₁` and `q₂` agree on all endpoint `x`-splits and all segment line evaluations, every
`ValidSplits` DAG produces identical output and step count on `q₁` and `q₂`. -/
private lemma evalAt_eq_of_same_signs {M : ℕ} {α : Type*} {segs : Fin M → PlanarSeg}
    {D : FwdDAG α} (hv : D.ValidSplits segs) {q₁ q₂ : ℝ × ℝ}
    (hx : ∀ x₀ ∈ segXCoords segs Finset.univ, (q₁.1 ≤ x₀ ↔ q₂.1 ≤ x₀))
    (hy : ∀ k : Fin M, (q₁.2 ≤ (segs k).eval q₁.1 ↔ q₂.2 ≤ (segs k).eval q₂.1)) :
    ∀ (d : ℕ) (idx : Fin D.numNodes), D.numNodes - idx.val ≤ d →
      D.evalAt q₁ idx = D.evalAt q₂ idx := by
  intro d
  induction d with
  | zero => intro idx hd; have := idx.isLt; omega
  | succ d ih =>
    intro idx hd
    have hvi := hv idx
    cases hnd : D.nodes idx with
    | leaf v => rw [FwdDAG.evalAt_leaf D q₁ hnd, FwdDAG.evalAt_leaf D q₂ hnd]
    | xNode x₀ lo hi =>
      rw [hnd] at hvi
      have hac := D.acyclic idx; rw [hnd, DAGNode.isFwdAcyclicAt_xNode] at hac
      have hlo_lt := lo.isLt; have hhi_lt := hi.isLt
      rw [FwdDAG.evalAt_xNode D q₁ hnd, FwdDAG.evalAt_xNode D q₂ hnd]
      by_cases h1 : q₁.1 ≤ x₀
      · have h2 : q₂.1 ≤ x₀ := (hx x₀ hvi).mp h1
        simp only [h1, h2, ↓reduceIte, ih lo (by omega)]
      · have h2 : ¬ (q₂.1 ≤ x₀) := fun h ↦ h1 ((hx x₀ hvi).mpr h)
        simp only [h1, h2, ↓reduceIte, ih hi (by omega)]
    | yNode a b lo hi =>
      rw [hnd] at hvi; obtain ⟨k, rfl, rfl⟩ := hvi
      have hac := D.acyclic idx; rw [hnd, DAGNode.isFwdAcyclicAt_yNode] at hac
      have hlo_lt := lo.isLt; have hhi_lt := hi.isLt
      rw [FwdDAG.evalAt_yNode D q₁ hnd, FwdDAG.evalAt_yNode D q₂ hnd]
      by_cases h1 : q₁.2 ≤ (segs k).a * q₁.1 + (segs k).b
      · have h2 : q₂.2 ≤ (segs k).a * q₂.1 + (segs k).b := (hy k).mp h1
        simp only [h1, h2, ↓reduceIte, ih lo (by omega)]
      · have h2 : ¬ (q₂.2 ≤ (segs k).a * q₂.1 + (segs k).b) := fun h ↦ h1 ((hy k).mpr h)
        simp only [h1, h2, ↓reduceIte, ih hi (by omega)]

/-- All critical `x`-coordinates: segment endpoints plus pairwise line intersections. -/
private noncomputable def allCriticalX {M : ℕ} (segs : Fin M → PlanarSeg) : Finset ℝ := by
  classical
  let interPairs := (Finset.univ ×ˢ Finset.univ).filter
    fun p : Fin M × Fin M ↦ (segs p.1).a ≠ (segs p.2).a
  let interX := interPairs.image
    fun p ↦ ((segs p.2).b - (segs p.1).b) / ((segs p.1).a - (segs p.2).a)
  exact segXCoords segs Finset.univ ∪ interX

private lemma card_allCriticalX_le {M : ℕ} (segs : Fin M → PlanarSeg) :
    (allCriticalX segs).card ≤ M * M + 2 * M := by
  classical
  have h1 : (segXCoords segs Finset.univ).card ≤ 2 * M := by
    calc (segXCoords segs Finset.univ).card
        ≤ ∑ i : Fin M, ((segs i).lo.toFinset ∪ (segs i).hi.toFinset).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin M, 2 := Finset.sum_le_sum fun i _ ↦ by
          have hlo : (segs i).lo.toFinset.card ≤ 1 := by cases (segs i).lo <;> simp
          have hhi : (segs i).hi.toFinset.card ≤ 1 := by cases (segs i).hi <;> simp
          exact (Finset.card_union_le _ _).trans (by omega)
      _ = 2 * M := by simp [mul_comm]
  have h2 : (((Finset.univ ×ˢ Finset.univ).filter
      fun p : Fin M × Fin M ↦ (segs p.1).a ≠ (segs p.2).a).image
      fun p ↦ ((segs p.2).b - (segs p.1).b) / ((segs p.1).a - (segs p.2).a)).card ≤ M * M := by
    calc _ ≤ ((Finset.univ ×ˢ Finset.univ).filter
            fun p : Fin M × Fin M ↦ (segs p.1).a ≠ (segs p.2).a).card := Finset.card_image_le
      _ ≤ (Finset.univ ×ˢ (Finset.univ : Finset (Fin M))).card := Finset.card_filter_le _ _
      _ = M * M := by simp
  dsimp only [allCriticalX]
  exact (Finset.card_union_le _ _).trans (by omega)

/-- Infinitesimal southwest perturbation: for any `q : ℝ × ℝ` and `δ > 0`, there is `q'` within
`δ` of `q`, generic for `segs` with `q'.1 ∉ allCriticalX segs`, and with identical signs on all
`x₀ ∈ allCriticalX segs` and all lines `y = (segs k).eval x`. -/
private lemma exists_perturbation {M : ℕ} (segs : Fin M → PlanarSeg) (q : ℝ × ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ q' : ℝ × ℝ,
      IsGenericFor segs Finset.univ q' ∧
      q'.1 ∉ allCriticalX segs ∧
      (∀ k : Fin M, q'.2 ≠ (segs k).eval q'.1) ∧
      dist q' q < δ ∧
      (∀ x₀ ∈ allCriticalX segs, (q.1 ≤ x₀ ↔ q'.1 ≤ x₀)) ∧
      (∀ k : Fin M, (q.2 ≤ (segs k).eval q.1 ↔ q'.2 ≤ (segs k).eval q'.1)) := by
  classical
  let A : ℝ := (∑ k : Fin M, |(segs k).a|) + 1
  have hA1 : 1 ≤ A := by
    have : (0 : ℝ) ≤ ∑ k : Fin M, |(segs k).a| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hA_gt : ∀ k : Fin M, 1 ≤ A - (segs k).a := fun k ↦ by
    have hle : |(segs k).a| ≤ ∑ i : Fin M, |(segs i).a| :=
      Finset.single_le_sum (f := fun i : Fin M ↦ |(segs i).a|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_univ k)
    have := le_abs_self (segs k).a
    dsimp only [A]; linarith
  let gapsX : Finset ℝ := ((allCriticalX segs).filter (fun x₀ ↦ x₀ < q.1)).image (fun x₀ ↦ q.1 - x₀)
  let gapsY : Finset ℝ := (Finset.univ.filter (fun k : Fin M ↦ (segs k).eval q.1 < q.2)).image
    fun k ↦ (q.2 - (segs k).eval q.1) / (A - (segs k).a)
  let gaps : Finset ℝ := insert (δ / A) (gapsX ∪ gapsY)
  have hne : gaps.Nonempty := Finset.insert_nonempty _ _
  have hpos : ∀ g ∈ gaps, 0 < g := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg'
    · exact div_pos hδ (by linarith)
    · rcases Finset.mem_union.mp hg' with hgx | hgy
      · obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hgx
        exact sub_pos.mpr (Finset.mem_filter.mp hx₀).2
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hgy
        exact div_pos (sub_pos.mpr (Finset.mem_filter.mp hk).2) (by linarith [hA_gt k])
  let ε : ℝ := gaps.min' hne / 2
  have hε_pos : 0 < ε := half_pos (hpos _ (Finset.min'_mem gaps hne))
  have hε_lt : ∀ g ∈ gaps, ε < g := fun g hg ↦ by
    have h1 := Finset.min'_le gaps g hg
    have h2 := hpos _ (Finset.min'_mem gaps hne)
    dsimp only [ε]; linarith
  let q' : ℝ × ℝ := (q.1 - ε, q.2 - A * ε)
  have hx_lt_of_le : ∀ x₀ ∈ allCriticalX segs, q.1 ≤ x₀ → q'.1 < x₀ := fun _ _ hle ↦ by
    dsimp only [q']; linarith
  have hx_gt_of_gt : ∀ x₀ ∈ allCriticalX segs, x₀ < q.1 → x₀ < q'.1 := fun x₀ hx₀ hgt ↦ by
    have hgap : q.1 - x₀ ∈ gaps := Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hgt⟩, rfl⟩))
    have := hε_lt _ hgap
    dsimp only [q']; linarith
  have hy_lt_of_le : ∀ k : Fin M, q.2 ≤ (segs k).eval q.1 → q'.2 < (segs k).eval q'.1 := by
    intro k hle
    have hdiff : (segs k).eval q'.1 - q'.2 = ((segs k).eval q.1 - q.2) + (A - (segs k).a) * ε := by
      simp only [PlanarSeg.eval_eq, q']; ring
    have hpos2 : 0 < (A - (segs k).a) * ε := mul_pos (by linarith [hA_gt k]) hε_pos
    linarith
  have hy_gt_of_gt : ∀ k : Fin M, (segs k).eval q.1 < q.2 → (segs k).eval q'.1 < q'.2 := by
    intro k hgt
    have hgap : (q.2 - (segs k).eval q.1) / (A - (segs k).a) ∈ gaps :=
      Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩, rfl⟩))
    have hlt := hε_lt _ hgap
    have hAk : 0 < A - (segs k).a := by linarith [hA_gt k]
    have hmul : (A - (segs k).a) * ε < q.2 - (segs k).eval q.1 := by
      have := (lt_div_iff₀ hAk).mp hlt; linarith
    have hdiff : q'.2 - (segs k).eval q'.1 = (q.2 - (segs k).eval q.1) - (A - (segs k).a) * ε := by
      simp only [PlanarSeg.eval_eq, q']; ring
    linarith
  have hnot_allX : q'.1 ∉ allCriticalX segs := fun hmem ↦ by
    rcases le_or_gt q.1 q'.1 with h | h
    · dsimp only [q'] at h; linarith
    · exact (hx_gt_of_gt q'.1 hmem h).ne rfl
  have hne_y : ∀ k : Fin M, q'.2 ≠ (segs k).eval q'.1 := fun k ↦ by
    rcases le_or_gt q.2 ((segs k).eval q.1) with h | h
    · exact (hy_lt_of_le k h).ne
    · exact (hy_gt_of_gt k h).ne'
  refine ⟨q', ⟨fun hx ↦ hnot_allX (Finset.mem_union_left _ hx), fun k _ h ↦ hne_y k h.2⟩,
    hnot_allX, hne_y, ?_, ?_, ?_⟩
  · rw [Prod.dist_eq, max_lt_iff]
    have hεd : ε < δ / A := hε_lt _ (Finset.mem_insert_self _ _)
    have hAε : A * ε < δ := by
      have := (lt_div_iff₀ (show 0 < A by linarith)).mp hεd; linarith
    constructor
    · rw [Real.dist_eq]; dsimp only [q']; rw [show q.1 - ε - q.1 = -ε by ring, abs_neg,
        abs_of_pos hε_pos]; nlinarith
    · rw [Real.dist_eq]; dsimp only [q']; rw [show q.2 - A * ε - q.2 = -(A * ε) by ring, abs_neg,
        abs_of_pos (mul_pos (by linarith) hε_pos)]; exact hAε
  · intro x₀ hx₀
    constructor
    · intro hle; exact (hx_lt_of_le x₀ hx₀ hle).le
    · intro hle; by_contra hgt; push Not at hgt; linarith [hx_gt_of_gt x₀ hx₀ hgt]
  · intro k
    constructor
    · intro hle; exact (hy_lt_of_le k hle).le
    · intro hle; by_contra hgt; push Not at hgt; linarith [hy_gt_of_gt k hgt]

/-- Helper: given any finite set `X : Finset ℝ`, produces at most `X.card + 1` sample points in
`ℝ \ X` covering every sign pattern `{ x₀ ∈ X | t ≤ x₀ }` of points `t ∉ X`. -/
private lemma exists_interval_samples (X : Finset ℝ) :
    ∃ S : Finset ℝ, S.card ≤ X.card + 1 ∧ (∀ s ∈ S, s ∉ X) ∧
      ∀ t : ℝ, t ∉ X → ∃ s ∈ S, ∀ x₀ ∈ X, (t ≤ x₀ ↔ s ≤ x₀) := by
  classical
  let s₀ : ℝ := if h : X.Nonempty then X.min' h - 1 else 0
  let sampleAfter (m : ℝ) : ℝ :=
    if h : (X.filter (fun x ↦ m < x)).Nonempty then (m + (X.filter (fun x ↦ m < x)).min' h) / 2
    else m + 1
  let S : Finset ℝ := insert s₀ (X.image sampleAfter)
  have hs₀_lt : ∀ x ∈ X, s₀ < x := fun x hx ↦ by
    have hne : X.Nonempty := ⟨x, hx⟩
    simp only [s₀, hne, ↓reduceDIte]
    linarith [Finset.min'_le X x hx]
  have hsample_spec : ∀ m ∈ X, m < sampleAfter m ∧ ∀ x ∈ X, m < x → sampleAfter m < x := by
    intro m hm
    dsimp only [sampleAfter]
    split_ifs with h
    · have hmin_gt : m < (X.filter (fun x ↦ m < x)).min' h :=
        (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
      refine ⟨by linarith, fun x hx hmx ↦ ?_⟩
      have hle := Finset.min'_le _ x (Finset.mem_filter.mpr ⟨hx, hmx⟩)
      linarith
    · refine ⟨by linarith, fun x hx hmx ↦ ?_⟩
      exact absurd ⟨x, Finset.mem_filter.mpr ⟨hx, hmx⟩⟩ h
  refine ⟨S, ?_, ?_, ?_⟩
  · calc S.card ≤ (X.image sampleAfter).card + 1 := Finset.card_insert_le _ _
      _ ≤ X.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
  · intro s hs hmem
    rcases Finset.mem_insert.mp hs with rfl | hs'
    · exact (hs₀_lt s₀ hmem).ne rfl
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hs'
      have ⟨hgt, hlt⟩ := hsample_spec m hm
      rcases le_or_gt (sampleAfter m) m with h | h
      · linarith
      · exact (hlt (sampleAfter m) hmem h).ne rfl
  · intro t ht
    by_cases hbel : (X.filter (fun x ↦ x < t)).Nonempty
    · let m := (X.filter (fun x ↦ x < t)).max' hbel
      have hm_mem : m ∈ X := (Finset.mem_filter.mp (Finset.max'_mem _ hbel)).1
      have hmt : m < t := (Finset.mem_filter.mp (Finset.max'_mem _ hbel)).2
      have ⟨hms, hnext⟩ := hsample_spec m hm_mem
      refine ⟨sampleAfter m, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨m, hm_mem, rfl⟩),
        fun x₀ hx₀ ↦ ?_⟩
      rcases le_or_gt x₀ m with hle | hgt
      · exact ⟨fun htx ↦ by linarith, fun hsx ↦ by linarith⟩
      · have htx : t < x₀ := by
          by_contra hnot; push Not at hnot
          have hlt : x₀ < t := lt_of_le_of_ne hnot fun heq ↦ ht (heq ▸ hx₀)
          have hle_m : x₀ ≤ m :=
            Finset.le_max' (X.filter (fun x ↦ x < t)) x₀ (Finset.mem_filter.mpr ⟨hx₀, hlt⟩)
          linarith
        exact ⟨fun _ ↦ (hnext x₀ hx₀ hgt).le, fun _ ↦ htx.le⟩
    · refine ⟨s₀, Finset.mem_insert_self _ _, fun x₀ hx₀ ↦ ?_⟩
      have htx : t < x₀ := by
        by_contra hnot; push Not at hnot
        have hlt : x₀ < t := lt_of_le_of_ne hnot fun heq ↦ ht (heq ▸ hx₀)
        exact hbel ⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hlt⟩⟩
      exact ⟨fun _ ↦ (hs₀_lt x₀ hx₀).le, fun _ ↦ htx.le⟩

/-- Finite representative set `R` of size `≤ (M + 1)^3` covering every generic sign pattern of
`segs` (both endpoint `x`-splits and all segment lines). -/
private lemma exists_rep_finset {M : ℕ} (segs : Fin M → PlanarSeg) :
    ∃ R : Finset (ℝ × ℝ),
      R.card ≤ (M + 1) ^ 3 ∧
      (∀ r ∈ R, IsGenericFor segs Finset.univ r) ∧
      ∀ q : ℝ × ℝ, ∃ r ∈ R,
        (∀ x₀ ∈ segXCoords segs Finset.univ, (q.1 ≤ x₀ ↔ r.1 ≤ x₀)) ∧
        (∀ k : Fin M, (q.2 ≤ (segs k).eval q.1 ↔ r.2 ≤ (segs k).eval r.1)) := by
  classical
  obtain ⟨SX, hSX_card, hSX_not, hSX_cov⟩ := exists_interval_samples (allCriticalX segs)
  let Yset (x : ℝ) : Finset ℝ := Finset.univ.image fun k : Fin M ↦ (segs k).eval x
  let SY (x : ℝ) : Finset ℝ := Classical.choose (exists_interval_samples (Yset x))
  have hSY_spec (x : ℝ) := Classical.choose_spec (exists_interval_samples (Yset x))
  let R : Finset (ℝ × ℝ) := SX.biUnion fun x ↦ (SY x).image fun y ↦ (x, y)
  have hR_card : R.card ≤ (M + 1) ^ 3 := by
    have hSX_le : SX.card ≤ (M + 1) ^ 2 := by
      have h1 := card_allCriticalX_le segs
      have h2 : M * M + 2 * M + 1 = (M + 1) ^ 2 := by ring
      omega
    calc R.card
        ≤ ∑ x ∈ SX, ((SY x).image fun y ↦ (x, y)).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ SX, (M + 1) := Finset.sum_le_sum fun x _ ↦ by
          calc ((SY x).image fun y ↦ (x, y)).card ≤ (SY x).card := Finset.card_image_le
            _ ≤ (Yset x).card + 1 := (hSY_spec x).1
            _ ≤ (Finset.univ : Finset (Fin M)).card + 1 :=
                Nat.add_le_add_right Finset.card_image_le 1
            _ = M + 1 := by simp
      _ = SX.card * (M + 1) := by simp
      _ ≤ (M + 1) ^ 2 * (M + 1) := Nat.mul_le_mul_right (M + 1) hSX_le
      _ = (M + 1) ^ 3 := by ring
  have hR_gen : ∀ r ∈ R, IsGenericFor segs Finset.univ r := by
    intro r hr
    obtain ⟨x, hxSX, hr'⟩ := Finset.mem_biUnion.mp hr
    obtain ⟨y, hySY, rfl⟩ := Finset.mem_image.mp hr'
    refine ⟨fun hx ↦ hSX_not x hxSX (Finset.mem_union_left _ hx), fun k _ h ↦ ?_⟩
    exact (hSY_spec x).2.1 y hySY (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, h.2.symm⟩)
  have horder_const : ∀ {x₁ x₂ : ℝ},
      (∀ x₀ ∈ allCriticalX segs, (x₁ ≤ x₀ ↔ x₂ ≤ x₀)) →
      x₁ ∉ allCriticalX segs → x₂ ∉ allCriticalX segs →
      ∀ i j : Fin M, (segs i).eval x₁ ≤ (segs j).eval x₁ ↔
        (segs i).eval x₂ ≤ (segs j).eval x₂ := by
    have hdir : ∀ {x₁ x₂ : ℝ},
        (∀ x₀ ∈ allCriticalX segs, (x₁ ≤ x₀ ↔ x₂ ≤ x₀)) →
        x₁ ∉ allCriticalX segs → x₂ ∉ allCriticalX segs →
        ∀ i j : Fin M, (segs i).eval x₁ ≤ (segs j).eval x₁ →
          (segs i).eval x₂ ≤ (segs j).eval x₂ := by
      intro x₁ x₂ hsame hx1 hx2 i j hle
      by_cases ha : (segs i).a = (segs j).a
      · simp only [PlanarSeg.eval_eq] at hle ⊢; rw [ha] at hle ⊢; linarith
      · by_contra hgt; push Not at hgt
        let xc : ℝ := ((segs j).b - (segs i).b) / ((segs i).a - (segs j).a)
        have hxc_mem : xc ∈ allCriticalX segs := by
          apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ha⟩, rfl⟩
        have hdiff : ∀ x : ℝ, (segs i).eval x - (segs j).eval x =
            ((segs i).a - (segs j).a) * (x - xc) := fun x ↦ by
          have hne : (segs i).a - (segs j).a ≠ 0 := sub_ne_zero.mpr ha
          simp only [PlanarSeg.eval_eq, xc]; field_simp [hne]; ring
        have h1 : ((segs i).a - (segs j).a) * (x₁ - xc) ≤ 0 := by rw [← hdiff]; linarith
        have h2 : 0 < ((segs i).a - (segs j).a) * (x₂ - xc) := by rw [← hdiff]; linarith
        rcases lt_or_gt_of_ne ha with hlt_a | hgt_a
        · have hda : (segs i).a - (segs j).a < 0 := sub_neg.mpr hlt_a
          have hx1_ge : xc ≤ x₁ := by nlinarith
          have hx1_gt : xc < x₁ := lt_of_le_of_ne hx1_ge fun heq ↦ hx1 (heq ▸ hxc_mem)
          have hx2_lt : x₂ < xc := by nlinarith
          exact absurd ((hsame xc hxc_mem).mpr hx2_lt.le) (not_le.mpr hx1_gt)
        · have hda : 0 < (segs i).a - (segs j).a := sub_pos.mpr hgt_a
          have hx1_le : x₁ ≤ xc := by nlinarith
          have hx2_gt : xc < x₂ := by nlinarith
          exact absurd ((hsame xc hxc_mem).mp hx1_le) (not_le.mpr hx2_gt)
    intro x₁ x₂ hsame hx1 hx2 i j
    exact ⟨hdir hsame hx1 hx2 i j,
      hdir (fun x₀ hx₀ ↦ (hsame x₀ hx₀).symm) hx2 hx1 i j⟩
  refine ⟨R, hR_card, hR_gen, fun q ↦ ?_⟩
  obtain ⟨q', -, hq'X, hq'Y, -, hq'sx, hq'sy⟩ := exists_perturbation segs q one_pos
  obtain ⟨x, hxSX, hx_same⟩ := hSX_cov q'.1 hq'X
  have hx_not : x ∉ allCriticalX segs := hSX_not x hxSX
  let belowQ : Finset (Fin M) := Finset.univ.filter fun k ↦ (segs k).eval q'.1 < q'.2
  let aboveQ : Finset (Fin M) := Finset.univ.filter fun k ↦ q'.2 < (segs k).eval q'.1
  have hpart : ∀ k : Fin M, k ∈ belowQ ∨ k ∈ aboveQ := fun k ↦ by
    rcases lt_or_gt_of_ne (hq'Y k) with h | h
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
  have hsep : ∀ i ∈ belowQ, ∀ j ∈ aboveQ, (segs i).eval x < (segs j).eval x := by
    intro i hi j hj
    have hlt1 : (segs i).eval q'.1 < (segs j).eval q'.1 :=
      lt_trans (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have hle2 : (segs i).eval x ≤ (segs j).eval x :=
      (horder_const hx_same hq'X hx_not i j).mp hlt1.le
    refine lt_of_le_of_ne hle2 fun heq ↦ ?_
    have hrev : (segs j).eval q'.1 ≤ (segs i).eval q'.1 :=
      (horder_const hx_same hq'X hx_not j i).mpr heq.ge
    linarith
  have hy_star_ex : ∃ y_star : ℝ, y_star ∉ Yset x ∧
      (∀ i ∈ belowQ, (segs i).eval x < y_star) ∧ (∀ j ∈ aboveQ, y_star < (segs j).eval x) := by
    by_cases hb : belowQ.Nonempty
    · let ylo := (belowQ.image fun i ↦ (segs i).eval x).max' (hb.image _)
      have hylo_mem : ∃ i ∈ belowQ, (segs i).eval x = ylo :=
        Finset.mem_image.mp (Finset.max'_mem _ (hb.image _))
      by_cases ha : aboveQ.Nonempty
      · let yhi := (aboveQ.image fun j ↦ (segs j).eval x).min' (ha.image _)
        have hyhi_mem : ∃ j ∈ aboveQ, (segs j).eval x = yhi :=
          Finset.mem_image.mp (Finset.min'_mem _ (ha.image _))
        obtain ⟨i₀, hi₀, hi₀_eq⟩ := hylo_mem
        obtain ⟨j₀, hj₀, hj₀_eq⟩ := hyhi_mem
        have hlt_lh : ylo < yhi := by rw [← hi₀_eq, ← hj₀_eq]; exact hsep i₀ hi₀ j₀ hj₀
        refine ⟨(ylo + yhi) / 2, ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
        · intro hmem
          obtain ⟨k, -, hk_eq⟩ := Finset.mem_image.mp hmem
          rcases hpart k with hkb | hka
          · have : (segs k).eval x ≤ ylo := Finset.le_max' (belowQ.image fun i ↦ (segs i).eval x)
              _ (Finset.mem_image.mpr ⟨k, hkb, rfl⟩)
            linarith
          · have : yhi ≤ (segs k).eval x := Finset.min'_le (aboveQ.image fun j ↦ (segs j).eval x)
              _ (Finset.mem_image.mpr ⟨k, hka, rfl⟩)
            linarith
        · have : (segs i).eval x ≤ ylo := Finset.le_max' (belowQ.image fun i ↦ (segs i).eval x)
            _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
          linarith
        · have : yhi ≤ (segs j).eval x := Finset.min'_le (aboveQ.image fun j ↦ (segs j).eval x)
            _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
          linarith
      · refine ⟨ylo + 1, ?_, fun i hi ↦ ?_, fun j hj ↦ absurd ⟨j, hj⟩ ha⟩
        · intro hmem
          obtain ⟨k, -, hk_eq⟩ := Finset.mem_image.mp hmem
          rcases hpart k with hkb | hka
          · have : (segs k).eval x ≤ ylo := Finset.le_max' (belowQ.image fun i ↦ (segs i).eval x)
              _ (Finset.mem_image.mpr ⟨k, hkb, rfl⟩)
            linarith
          · exact absurd ⟨k, hka⟩ ha
        · have : (segs i).eval x ≤ ylo := Finset.le_max' (belowQ.image fun i ↦ (segs i).eval x)
            _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
          linarith
    · by_cases ha : aboveQ.Nonempty
      · let yhi := (aboveQ.image fun j ↦ (segs j).eval x).min' (ha.image _)
        refine ⟨yhi - 1, ?_, fun i hi ↦ absurd ⟨i, hi⟩ hb, fun j hj ↦ ?_⟩
        · intro hmem
          obtain ⟨k, -, hk_eq⟩ := Finset.mem_image.mp hmem
          rcases hpart k with hkb | hka
          · exact absurd ⟨k, hkb⟩ hb
          · have : yhi ≤ (segs k).eval x := Finset.min'_le (aboveQ.image fun j ↦ (segs j).eval x)
              _ (Finset.mem_image.mpr ⟨k, hka, rfl⟩)
            linarith
        · have : yhi ≤ (segs j).eval x := Finset.min'_le (aboveQ.image fun j ↦ (segs j).eval x)
            _ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
          linarith
      · refine ⟨0, ?_, fun i hi ↦ absurd ⟨i, hi⟩ hb, fun j hj ↦ absurd ⟨j, hj⟩ ha⟩
        intro hmem; obtain ⟨k, -, _⟩ := Finset.mem_image.mp hmem
        rcases hpart k with hkb | hka
        · exact absurd ⟨k, hkb⟩ hb
        · exact absurd ⟨k, hka⟩ ha
  obtain ⟨y_star, hy_not, hy_bel, hy_abv⟩ := hy_star_ex
  obtain ⟨y, hySY, hy_same⟩ := (hSY_spec x).2.2 y_star hy_not
  refine ⟨(x, y), Finset.mem_biUnion.mpr ⟨x, hxSX, Finset.mem_image.mpr ⟨y, hySY, rfl⟩⟩,
    fun x₀ hx₀ ↦ (hq'sx x₀ (Finset.mem_union_left _ hx₀)).trans
      (hx_same x₀ (Finset.mem_union_left _ hx₀)),
    fun k ↦ (hq'sy k).trans ?_⟩
  have hmemY : (segs k).eval x ∈ Yset x := Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  rw [← hy_same _ hmemY]
  rcases hpart k with hkb | hka
  · have h1 := (Finset.mem_filter.mp hkb).2
    have h2 := hy_bel k hkb
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · have h1 := (Finset.mem_filter.mp hka).2
    have h2 := hy_abv k hka
    exact ⟨fun _ ↦ h2.le, fun _ ↦ h1.le⟩

/-! ### Section 3: Incremental Build Along Orderings & Backwards Analysis -/

private lemma sigma_equiv_finset_ext {M m : ℕ} {T : Finset (Fin M)}
    {x y : Σ e : { x // x ∈ T }, Fin m ≃ { x // x ∈ T.erase e.1 }}
    (h1 : x.1 = y.1) (h2 : ∀ i : Fin m, (x.2 i).1 = (y.2 i).1) : x = y := by
  rcases x with ⟨ex, σx⟩; rcases y with ⟨ey, σy⟩
  dsimp only at h1 h2; subst h1
  congr 1; apply Equiv.ext; intro i; exact Subtype.ext (h2 i)

/-- Decomposition of orderings `Fin (m + 1) ≃ T` into last element `e ∈ T` and prefix ordering
`Fin m ≃ T.erase e`. -/
private def orderingsEquivSigma {M m : ℕ} {T : Finset (Fin M)} :
    (Fin (m + 1) ≃ { x // x ∈ T }) ≃
      Σ e : { x // x ∈ T }, (Fin m ≃ { x // x ∈ T.erase e.1 }) where
  toFun σ :=
    let e := σ ⟨m, Nat.lt_succ_self m⟩
    ⟨e, {
      toFun := fun i ↦
        ⟨(σ ⟨i.val, by omega⟩).1, Finset.mem_erase.mpr ⟨fun heq ↦ by
          have h1 : σ ⟨i.val, by omega⟩ = σ ⟨m, Nat.lt_succ_self m⟩ := Subtype.ext heq
          have := σ.injective h1
          have := congrArg Fin.val this; dsimp only at this; omega,
          (σ ⟨i.val, by omega⟩).2⟩⟩
      invFun := fun y ↦
        ⟨(σ.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩).val, by
          have hlt := (σ.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩).isLt
          have hne : σ.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩ ≠ ⟨m, Nat.lt_succ_self m⟩ := by
            intro heq
            have := congrArg σ heq
            simp only [Equiv.apply_symm_apply] at this
            exact (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val this)
          have hne_val : (σ.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩).val ≠ m :=
            fun h ↦ hne (Fin.ext h)
          omega⟩
      left_inv := fun i ↦ by
        apply Fin.ext; dsimp only
        have h1 : (⟨(σ ⟨i.val, by omega⟩).1, (σ ⟨i.val, by omega⟩).2⟩ : { x // x ∈ T }) =
            σ ⟨i.val, by omega⟩ := rfl
        rw [h1, Equiv.symm_apply_apply]
      right_inv := fun y ↦ by
        apply Subtype.ext; dsimp only
        have h1 : (⟨(σ.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩).val, _⟩ : Fin (m + 1)) =
            σ.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩ := Fin.ext rfl
        rw [h1, Equiv.apply_symm_apply]
    }⟩
  invFun p :=
    let e := p.1
    let σ' := p.2
    {
      toFun := fun i ↦
        if hi : i.val < m then
          let y := σ' ⟨i.val, hi⟩
          ⟨y.1, Finset.mem_of_mem_erase y.2⟩
        else e
      invFun := fun x ↦
        if hx : x.1 = e.1 then ⟨m, Nat.lt_succ_self m⟩
        else
          let i := σ'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩
          ⟨i.val, by omega⟩
      left_inv := fun i ↦ by
        by_cases hi : i.val < m
        · simp only [hi, ↓reduceDIte]
          have hne : (σ' ⟨i.val, hi⟩).1 ≠ e.1 := (Finset.mem_erase.mp (σ' ⟨i.val, hi⟩).2).1
          simp only [hne, ↓reduceDIte]
          have h1 : (⟨(σ' ⟨i.val, hi⟩).1,
              Finset.mem_erase.mpr ⟨hne, Finset.mem_of_mem_erase (σ' ⟨i.val, hi⟩).2⟩⟩ :
              { x // x ∈ T.erase e.1 }) = σ' ⟨i.val, hi⟩ := Subtype.ext rfl
          apply Fin.ext
          change (σ'.symm ⟨(σ' ⟨i.val, hi⟩).1, _⟩).val = i.val
          rw [h1, Equiv.symm_apply_apply]
        · simp only [hi, ↓reduceDIte]
          exact Fin.ext (by change m = i.val; have := i.isLt; omega)
      right_inv := fun x ↦ by
        by_cases hx : x.1 = e.1
        · simp only [hx, ↓reduceDIte]
          have hnot : ¬ (m < m) := Nat.lt_irrefl m
          simp only [hnot, ↓reduceDIte]; exact Subtype.ext hx.symm
        · simp only [hx, ↓reduceDIte]
          have hlt : (σ'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).val < m :=
            (σ'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).isLt
          simp only [hlt, ↓reduceDIte]
          have h1 : (⟨(σ'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).val, hlt⟩ : Fin m) =
              σ'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩ := Fin.ext rfl
          apply Subtype.ext
          change (σ' ⟨(σ'.symm ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).val, hlt⟩).1 = x.1
          rw [h1, Equiv.apply_symm_apply]
    }
  left_inv := fun σ ↦ by
    apply Equiv.ext; intro i; apply Subtype.ext
    dsimp only [Equiv.coe_fn_mk]
    by_cases hi : i.val < m
    · simp only [hi, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]
      have heq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by change i.val = m; have := i.isLt; omega)
      exact congrArg (fun k ↦ (σ k).1) heq.symm
  right_inv := fun ⟨e, σ'⟩ ↦ by
    refine sigma_equiv_finset_ext ?_ ?_
    · dsimp only [Equiv.coe_fn_mk]
      have hnot : ¬ (m < m) := Nat.lt_irrefl m
      simp only [hnot, ↓reduceDIte]
    · intro i
      dsimp only [Equiv.coe_fn_mk]
      have hlt : i.val < m := i.isLt
      simp only [hlt, ↓reduceDIte]

private lemma card_orderings {M : ℕ} :
    ∀ (m : ℕ) (T : Finset (Fin M)), T.card = m →
      Fintype.card (Fin m ≃ { x // x ∈ T }) = m.factorial := by
  intro m
  induction m with
  | zero =>
    intro T hT
    have hTe : Fintype.card { x // x ∈ T } = 0 := by simp [hT]
    have : IsEmpty { x // x ∈ T } := Fintype.card_eq_zero_iff.mp hTe
    have : Unique (Fin 0 ≃ { x // x ∈ T }) :=
      { default := Equiv.equivOfIsEmpty _ _, uniq := fun e ↦ by ext i; exact Fin.elim0 i }
    simp [Fintype.card_unique]
  | succ m ih =>
    intro T hT
    rw [Fintype.card_congr orderingsEquivSigma, Fintype.card_sigma]
    have hsum : ∑ e : { x // x ∈ T }, Fintype.card (Fin m ≃ { x // x ∈ T.erase e.1 }) =
        ∑ _e : { x // x ∈ T }, m.factorial := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hTe : (T.erase e.1).card = m := by rw [Finset.card_erase_of_mem e.2, hT]; omega
      exact ih (T.erase e.1) hTe
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hT, smul_eq_mul,
      Nat.factorial_succ]

private lemma isMapDAG_eq {M : ℕ} {segs : Fin M → PlanarSeg} {S₁ S₂ : Finset (Fin M)}
    {D : FwdDAG (TrapKey M)} (h : S₁ = S₂) (hD : IsMapDAG segs S₁ D) : IsMapDAG segs S₂ D :=
  h ▸ hD

/-- Recursive incremental construction of the trapezoidal DAG along an ordering `σ : Fin m ≃ T`. -/
private noncomputable def buildDAG {M : ℕ} {segs : Fin M → PlanarSeg} [DecidableEq (TrapKey M)]
    (hnc : NonCrossing segs) :
    ∀ (m : ℕ) (T : Finset (Fin M)), T.card = m → (Fin m ≃ { x // x ∈ T }) →
      { D : FwdDAG (TrapKey M) // IsMapDAG segs T D }
  | 0, T, hT, _ =>
      have hTe : T = ∅ := Finset.card_eq_zero.mp hT
      ⟨initMapDAG M, isMapDAG_eq hTe.symm (isMapDAG_init segs)⟩
  | m + 1, T, hT, σ => by
      let p := orderingsEquivSigma σ
      let e := p.1
      let T' := T.erase e.1
      have hT' : T'.card = m := by rw [Finset.card_erase_of_mem e.2, hT]; omega
      let prev := buildDAG hnc m T' hT' p.2
      have hstep := exists_refineStep hnc (Finset.notMem_erase e.1 T) prev.2
      have hins : insert e.1 T' = T := Finset.insert_erase e.2
      exact ⟨Classical.choose hstep, isMapDAG_eq hins (Classical.choose_spec hstep).1⟩

private lemma buildDAG_succ_numNodes {M : ℕ} {segs : Fin M → PlanarSeg} [DecidableEq (TrapKey M)]
    (hnc : NonCrossing segs) {m : ℕ} {T : Finset (Fin M)}
    (hT : T.card = m + 1) (σ : Fin (m + 1) ≃ { x // x ∈ T }) :
    let p := orderingsEquivSigma σ
    let T' := T.erase p.1.1
    have hT' : T'.card = m := by rw [Finset.card_erase_of_mem p.1.2, hT]; omega
    (buildDAG hnc (m + 1) T hT σ).1.numNodes ≤
      (buildDAG hnc m T' hT' p.2).1.numNodes +
        3 * (trapKeys segs T \ trapKeys segs T').card + 4 := by
  intro p T' hT'
  have hkeys : trapKeys segs (insert p.1.1 T') = trapKeys segs T :=
    congrArg (trapKeys segs) (Finset.insert_erase p.1.2)
  have hbuild : (buildDAG hnc (m + 1) T hT σ).1 =
      Classical.choose
        (exists_refineStep hnc (Finset.notMem_erase p.1.1 T) (buildDAG hnc m T' hT' p.2).2) := rfl
  have hspec :=
    (Classical.choose_spec
      (exists_refineStep hnc (Finset.notMem_erase p.1.1 T) (buildDAG hnc m T' hT' p.2).2)).2.1
  rw [← hbuild] at hspec
  have hcnt := card_destroyed_le_created_add_two hnc T' (Finset.notMem_erase p.1.1 T)
  simp only [← Finset.coe_sdiff, Set.ncard_coe_finset] at hspec hcnt
  rw [hkeys] at hspec hcnt
  dsimp only [T'] at hspec hcnt ⊢
  omega

/-- Number of trapezoid changes along an ordering `σ : Fin m ≃ T` at a generic point `q`. -/
private noncomputable def trapChanges {M : ℕ} (segs : Fin M → PlanarSeg)
    [DecidableEq (TrapKey M)] :
    ∀ (m : ℕ) (T : Finset (Fin M)), (Fin m ≃ { x // x ∈ T }) → ℝ × ℝ → ℕ
  | 0, _, _, _ => 0
  | m + 1, T, σ, q =>
      let p := orderingsEquivSigma σ
      let T' := T.erase p.1.1
      trapChanges segs m T' p.2 q +
        if trapKey segs T' q = trapKey segs T q then 0 else 1

private lemma buildDAG_steps_le {M : ℕ} {segs : Fin M → PlanarSeg} [DecidableEq (TrapKey M)]
    (hnc : NonCrossing segs) {q : ℝ × ℝ} (hqg : IsGenericFor segs Finset.univ q) :
    ∀ (m : ℕ) (T : Finset (Fin M)) (hT : T.card = m) (σ : Fin m ≃ { x // x ∈ T }),
      (buildDAG hnc m T hT σ).1.steps q ≤ 3 * trapChanges segs m T σ q := by
  intro m
  induction m with
  | zero =>
    intro T hT σ
    simp [buildDAG, trapChanges]
  | succ m ih =>
    intro T hT σ
    let p := orderingsEquivSigma σ
    let T' := T.erase p.1.1
    have hT' : T'.card = m := by rw [Finset.card_erase_of_mem p.1.2, hT]; omega
    have hkeys : trapKeys segs (insert p.1.1 T') = trapKeys segs T :=
      congrArg (trapKeys segs) (Finset.insert_erase p.1.2)
    have hbuild : (buildDAG hnc (m + 1) T hT σ).1 =
        Classical.choose
          (exists_refineStep hnc (Finset.notMem_erase p.1.1 T) (buildDAG hnc m T' hT' p.2).2) := rfl
    have hstep :=
      (Classical.choose_spec
        (exists_refineStep hnc (Finset.notMem_erase p.1.1 T) (buildDAG hnc m T' hT' p.2).2)).2.2
        q hqg
    rw [← hbuild] at hstep
    have hch : trapChanges segs (m + 1) T σ q =
        trapChanges segs m T' p.2 q +
          if trapKey segs T' q = trapKey segs T q then 0 else 1 := rfl
    rw [hkeys] at hstep
    rw [hch]
    have hih := ih T' hT' p.2
    have hiff : trapKey segs T' q ∈ trapKeys segs T ↔ trapKey segs T' q = trapKey segs T q := by
      constructor
      · intro hmem
        obtain ⟨r, hr, hr_eq⟩ := mem_trapKeys_iff.mp hmem
        have hqT : IsGenericFor segs T q := hqg.mono (Finset.subset_univ T)
        have hq_in : q ∈ trapRegion segs (trapKey segs T r) := hr_eq ▸ mem_trapRegion_self
        rw [← hr_eq, ← trapKey_eq_of_mem_trapRegion hnc hr hqT hq_in]
      · intro heq; rw [heq]
        exact mem_trapKeys_iff.mpr ⟨q, hqg.mono (Finset.subset_univ T), rfl⟩
    by_cases hsame : trapKey segs T' q = trapKey segs T q
    · have hmem : trapKey segs T' q ∈ trapKeys segs T := hiff.mpr hsame
      have hle := hstep.1 hmem
      simp only [hsame, ↓reduceIte]
      omega
    · have hnmem : trapKey segs T' q ∉ trapKeys segs T := fun h ↦ hsame (hiff.mp h)
      have hle := hstep.2 hnmem
      simp only [hsame, ↓reduceIte]
      omega

/-- Expected-size sum bound: average `numNodes` over all `m!` orderings of `T` is `≤ 76 * m + 1`. -/
private lemma sum_numNodes_le {M : ℕ} {segs : Fin M → PlanarSeg} [DecidableEq (TrapKey M)]
    (hnc : NonCrossing segs) :
    ∀ (m : ℕ) (T : Finset (Fin M)) (hT : T.card = m),
      ∑ σ : Fin m ≃ { x // x ∈ T }, ((buildDAG hnc m T hT σ).1.numNodes : ℝ) ≤
        (m.factorial : ℝ) * (76 * (m : ℝ) + 1) := by
  intro m
  induction m with
  | zero =>
    intro T hT
    have hcard : Fintype.card (Fin 0 ≃ { x // x ∈ T }) = 1 := by
      simpa using card_orderings 0 T hT
    have hsum : ∑ σ : Fin 0 ≃ { x // x ∈ T }, ((buildDAG hnc 0 T hT σ).1.numNodes : ℝ) =
        ∑ _σ : Fin 0 ≃ { x // x ∈ T }, (1 : ℝ) :=
      Finset.sum_congr rfl fun _ _ ↦ by simp [buildDAG, initMapDAG_numNodes]
    rw [hsum, Finset.sum_const, Finset.card_univ, hcard]; norm_num
  | succ m ih =>
    intro T hT
    have hpt : ∀ σ : Fin (m + 1) ≃ { x // x ∈ T },
        ((buildDAG hnc (m + 1) T hT σ).1.numNodes : ℝ) ≤
        let p := orderingsEquivSigma σ
        ((buildDAG hnc m (T.erase p.1.1)
          (by rw [Finset.card_erase_of_mem p.1.2, hT]; omega) p.2).1.numNodes : ℝ) +
          3 * ((trapKeys segs T \ trapKeys segs (T.erase p.1.1)).card : ℝ) + 4 := fun σ ↦ by
      have hnat := buildDAG_succ_numNodes hnc hT σ
      dsimp only at hnat ⊢
      exact_mod_cast hnat
    let g : (Σ e : { x // x ∈ T }, (Fin m ≃ { x // x ∈ T.erase e.1 })) → ℝ := fun p ↦
      ((buildDAG hnc m (T.erase p.1.1)
        (by rw [Finset.card_erase_of_mem p.1.2, hT]; omega) p.2).1.numNodes : ℝ) +
        3 * ((trapKeys segs T \ trapKeys segs (T.erase p.1.1)).card : ℝ) + 4
    have hsum1 : ∑ σ : Fin (m + 1) ≃ { x // x ∈ T },
          ((buildDAG hnc (m + 1) T hT σ).1.numNodes : ℝ) ≤
        ∑ e : { x // x ∈ T },
          ∑ σ' : Fin m ≃ { x // x ∈ T.erase e.1 }, g ⟨e, σ'⟩ := by
      refine (Finset.sum_le_sum fun σ _ ↦ hpt σ).trans ?_
      rw [← Fintype.sum_sigma (f := g)]
      exact (Fintype.sum_equiv orderingsEquivSigma (fun σ ↦ g (orderingsEquivSigma σ)) g
        fun _ ↦ rfl).le
    -- Double-counting `∑ e ∈ T, |𝒯(T) \ 𝒯(T.erase e)| ≤ 4 * |𝒯(T)| ≤ 24 * (m + 1)`.
    have hnew_sum : ∑ e : { x // x ∈ T },
        ((trapKeys segs T \ trapKeys segs (T.erase e.1)).card : ℝ) ≤ 24 * ((m + 1 : ℕ) : ℝ) := by
      have hnat : ∑ e : { x // x ∈ T }, (trapKeys segs T \ trapKeys segs (T.erase e.1)).card ≤
          24 * (m + 1) := by
        have h1 : ∑ e : { x // x ∈ T }, (trapKeys segs T \ trapKeys segs (T.erase e.1)).card =
            ∑ K ∈ trapKeys segs T,
              ∑ e : { x // x ∈ T }, (if K ∉ trapKeys segs (T.erase e.1) then 1 else 0) := by
          trans (∑ e : { x // x ∈ T }, ∑ K ∈ trapKeys segs T,
              if K ∉ trapKeys segs (T.erase e.1) then 1 else 0)
          · refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [Finset.sdiff_eq_filter, Finset.card_filter]
          · exact Finset.sum_comm
        have h2 : ∀ K ∈ trapKeys segs T,
            ∑ e : { x // x ∈ T }, (if K ∉ trapKeys segs (T.erase e.1) then 1 else 0) ≤ 4 := by
          intro K hK
          obtain ⟨p, hp, rfl⟩ := mem_trapKeys_iff.mp hK
          obtain ⟨D, hDsub, hDcard, hDspec⟩ := exists_defining_subset hnc T p hp
          calc ∑ e : { x // x ∈ T },
                (if trapKey segs T p ∉ trapKeys segs (T.erase e.1) then 1 else 0)
              ≤ ∑ e : { x // x ∈ T }, (if e.1 ∈ D then 1 else 0) :=
                Finset.sum_le_sum fun e _ ↦ by
                  by_cases heD : e.1 ∈ D
                  · simp only [heD, ↓reduceIte]; split_ifs <;> omega
                  · have hmem : trapKey segs T p ∈ trapKeys segs (T.erase e.1) :=
                      mem_trapKeys_iff.mpr ⟨p, hp.mono (Finset.erase_subset _ _),
                        hDspec e.1 e.2 heD⟩
                    simp [heD, hmem]
            _ = ∑ e ∈ T, (if e ∈ D then 1 else 0) := by
                rw [Finset.sum_coe_sort T (fun e ↦ if e ∈ D then 1 else 0)]
            _ = (T.filter (· ∈ D)).card := by rw [Finset.card_filter]
            _ ≤ D.card := Finset.card_le_card (fun x hx ↦ (Finset.mem_filter.mp hx).2)
            _ ≤ 4 := hDcard
        have h3 : (trapKeys segs T).card ≤ 5 * (m + 1) + 1 := hT ▸ card_trapKeys_le hnc T
        calc ∑ e : { x // x ∈ T }, (trapKeys segs T \ trapKeys segs (T.erase e.1)).card
            = ∑ K ∈ trapKeys segs T,
                ∑ e : { x // x ∈ T }, (if K ∉ trapKeys segs (T.erase e.1) then 1 else 0) := h1
          _ ≤ ∑ _K ∈ trapKeys segs T, 4 := Finset.sum_le_sum h2
          _ = 4 * (trapKeys segs T).card := by simp [mul_comm]
          _ ≤ 24 * (m + 1) := by omega
      exact_mod_cast hnat
    have hsplit : ∑ e : { x // x ∈ T },
          ∑ σ' : Fin m ≃ { x // x ∈ T.erase e.1 },
            (((buildDAG hnc m (T.erase e.1)
              (by rw [Finset.card_erase_of_mem e.2, hT]; omega) σ').1.numNodes : ℝ) +
              3 * ((trapKeys segs T \ trapKeys segs (T.erase e.1)).card : ℝ) + 4) ≤
        ((m + 1 : ℕ) : ℝ) * ((m.factorial : ℝ) * (76 * (m : ℝ) + 1)) +
          (m.factorial : ℝ) * (3 * (24 * ((m + 1 : ℕ) : ℝ)) + 4 * ((m + 1 : ℕ) : ℝ)) := by
      have hterm : ∀ e : { x // x ∈ T },
          ∑ σ' : Fin m ≃ { x // x ∈ T.erase e.1 },
            (((buildDAG hnc m (T.erase e.1)
              (by rw [Finset.card_erase_of_mem e.2, hT]; omega) σ').1.numNodes : ℝ) +
              3 * ((trapKeys segs T \ trapKeys segs (T.erase e.1)).card : ℝ) + 4) ≤
          (m.factorial : ℝ) * (76 * (m : ℝ) + 1) +
            (m.factorial : ℝ) * (3 * ((trapKeys segs T \ trapKeys segs (T.erase e.1)).card : ℝ) +
              4) := by
        intro e
        have hcard' : Fintype.card (Fin m ≃ { x // x ∈ T.erase e.1 }) = m.factorial :=
          card_orderings m (T.erase e.1) (by rw [Finset.card_erase_of_mem e.2, hT]; omega)
        have hih' := ih (T.erase e.1) (by rw [Finset.card_erase_of_mem e.2, hT]; omega)
        simp only [add_assoc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hcard',
          nsmul_eq_mul]
        linarith
      calc _ ≤ ∑ e : { x // x ∈ T }, ((m.factorial : ℝ) * (76 * (m : ℝ) + 1) +
              (m.factorial : ℝ) *
                (3 * ((trapKeys segs T \ trapKeys segs (T.erase e.1)).card : ℝ) + 4)) :=
            Finset.sum_le_sum fun e _ ↦ hterm e
        _ = ((m + 1 : ℕ) : ℝ) * ((m.factorial : ℝ) * (76 * (m : ℝ) + 1)) +
            (m.factorial : ℝ) * (3 * (∑ e : { x // x ∈ T },
              ((trapKeys segs T \ trapKeys segs (T.erase e.1)).card : ℝ)) +
              4 * ((m + 1 : ℕ) : ℝ)) := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              Fintype.card_coe, hT, nsmul_eq_mul]; ring
        _ ≤ _ := by
            have hfac : (0 : ℝ) ≤ (m.factorial : ℝ) := Nat.cast_nonneg _
            nlinarith
    have hfac_eq : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    refine hsum1.trans (hsplit.trans (le_of_eq ?_))
    rw [hfac_eq]; push_cast; ring

/-- Exact base-2 MGF bound: `∑_σ 2^(trapChanges σ q) ≤ m! * (m+1)(m+2)(m+3)(m+4) / 24`. -/
private lemma sum_two_pow_changes_le {M : ℕ} {segs : Fin M → PlanarSeg} [DecidableEq (TrapKey M)]
    (hnc : NonCrossing segs) {q : ℝ × ℝ} (hqg : IsGenericFor segs Finset.univ q) :
    ∀ (m : ℕ) (T : Finset (Fin M)), T.card = m →
      ∑ σ : Fin m ≃ { x // x ∈ T }, (2 : ℝ) ^ (trapChanges segs m T σ q) ≤
        (m.factorial : ℝ) *
          (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4) / 24) := by
  classical
  intro m
  induction m with
  | zero =>
    intro T hT
    have hcard : Fintype.card (Fin 0 ≃ { x // x ∈ T }) = 1 := by
      simpa using card_orderings 0 T hT
    have hsum : ∑ σ : Fin 0 ≃ { x // x ∈ T }, (2 : ℝ) ^ (trapChanges segs 0 T σ q) =
        ∑ _σ : Fin 0 ≃ { x // x ∈ T }, (1 : ℝ) :=
      Finset.sum_congr rfl fun _ _ ↦ by simp [trapChanges]
    rw [hsum, Finset.sum_const, Finset.card_univ, hcard]; norm_num
  | succ m ih =>
    intro T hT
    let g2 : (Σ e : { x // x ∈ T }, (Fin m ≃ { x // x ∈ T.erase e.1 })) → ℝ := fun p ↦
      (if trapKey segs (T.erase p.1.1) q = trapKey segs T q then (1 : ℝ) else 2) *
        (2 : ℝ) ^ (trapChanges segs m (T.erase p.1.1) p.2 q)
    have hreidx : ∑ σ : Fin (m + 1) ≃ { x // x ∈ T },
          (2 : ℝ) ^ (trapChanges segs (m + 1) T σ q) =
        ∑ e : { x // x ∈ T },
          (if trapKey segs (T.erase e.1) q = trapKey segs T q then (1 : ℝ) else 2) *
          ∑ σ' : Fin m ≃ { x // x ∈ T.erase e.1 },
            (2 : ℝ) ^ (trapChanges segs m (T.erase e.1) σ' q) := by
      simp_rw [Finset.mul_sum]
      change _ = ∑ e : { x // x ∈ T }, ∑ σ' : Fin m ≃ { x // x ∈ T.erase e.1 }, g2 ⟨e, σ'⟩
      rw [← Fintype.sum_sigma (f := g2)]
      refine Fintype.sum_equiv orderingsEquivSigma _ _ fun σ ↦ ?_
      dsimp only [trapChanges, g2]
      rw [pow_add]
      split_ifs <;> ring
    have hcoeff_sum : ∑ e : { x // x ∈ T },
        (if trapKey segs (T.erase e.1) q = trapKey segs T q then (1 : ℝ) else 2) ≤ (m : ℝ) + 5 := by
      obtain ⟨D, -, hDcard, hDspec⟩ :=
        exists_defining_subset hnc T q (hqg.mono (Finset.subset_univ T))
      have hle_e : ∀ e : { x // x ∈ T },
          (if trapKey segs (T.erase e.1) q = trapKey segs T q then (1 : ℝ) else 2) ≤
          1 + if e.1 ∈ D then (1 : ℝ) else 0 := fun e ↦ by
        by_cases heD : e.1 ∈ D
        · simp only [heD, ↓reduceIte]; split_ifs <;> norm_num
        · simp only [hDspec e.1 e.2 heD, ↓reduceIte, heD]; norm_num
      have hDsum : (∑ e : { x // x ∈ T }, if e.1 ∈ D then (1 : ℝ) else 0) ≤ 4 := by
        have hnat : ∑ e : { x // x ∈ T }, (if e.1 ∈ D then 1 else 0) ≤ 4 := by
          rw [Finset.sum_coe_sort T (fun e ↦ if e ∈ D then 1 else 0), ← Finset.card_filter]
          exact (Finset.card_le_card fun x hx ↦ (Finset.mem_filter.mp hx).2).trans hDcard
        have hcast : (∑ e : { x // x ∈ T }, if e.1 ∈ D then (1 : ℝ) else 0) =
            ((∑ e : { x // x ∈ T }, if e.1 ∈ D then 1 else 0 : ℕ) : ℝ) := by
          push_cast; refine Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
        rw [hcast]; exact_mod_cast hnat
      calc ∑ e : { x // x ∈ T },
            (if trapKey segs (T.erase e.1) q = trapKey segs T q then (1 : ℝ) else 2)
          ≤ ∑ e : { x // x ∈ T }, (1 + if e.1 ∈ D then (1 : ℝ) else 0) :=
            Finset.sum_le_sum fun e _ ↦ hle_e e
        _ = ((m + 1 : ℕ) : ℝ) + ∑ e : { x // x ∈ T }, (if e.1 ∈ D then (1 : ℝ) else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hT]
            simp
        _ ≤ (m : ℝ) + 5 := by push_cast; linarith
    let C : ℝ := (m.factorial : ℝ) *
      (((m : ℝ) + 1) * ((m : ℝ) + 2) * ((m : ℝ) + 3) * ((m : ℝ) + 4) / 24)
    have hC_nonneg : 0 ≤ C := by positivity
    rw [hreidx]
    calc ∑ e : { x // x ∈ T },
          (if trapKey segs (T.erase e.1) q = trapKey segs T q then (1 : ℝ) else 2) *
          ∑ σ' : Fin m ≃ { x // x ∈ T.erase e.1 }, (2 : ℝ) ^ (trapChanges segs m (T.erase e.1) σ' q)
        ≤ ∑ e : { x // x ∈ T },
          (if trapKey segs (T.erase e.1) q = trapKey segs T q then (1 : ℝ) else 2) * C :=
          Finset.sum_le_sum fun e _ ↦ mul_le_mul_of_nonneg_left
            (ih (T.erase e.1) (by rw [Finset.card_erase_of_mem e.2, hT]; omega))
            (by split_ifs <;> norm_num)
      _ = (∑ e : { x // x ∈ T },
            (if trapKey segs (T.erase e.1) q = trapKey segs T q then (1 : ℝ) else 2)) * C := by
          rw [← Finset.sum_mul]
      _ ≤ ((m : ℝ) + 5) * C := mul_le_mul_of_nonneg_right hcoeff_sum hC_nonneg
      _ = ((m + 1).factorial : ℝ) *
          ((((m + 1 : ℕ) : ℝ) + 1) * (((m + 1 : ℕ) : ℝ) + 2) *
            (((m + 1 : ℕ) : ℝ) + 3) * (((m + 1 : ℕ) : ℝ) + 4) / 24) := by
          have hfac_eq : ((m + 1).factorial : ℝ) = ((m : ℝ) + 1) * (m.factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          dsimp only [C]; rw [hfac_eq]; push_cast; ring

/-! ### Section 4: Main Planar Point-Location Theorem -/

/-- For any non-crossing family of `M` non-vertical planar segments, rays, or lines and any
orthogonal frame `(cosθ, sinθ)` (`cosθ^2 + sinθ^2 = 1`), there exists a deterministic `SearchDAG`
of size `≤ 152 * M + 2` and worst-case query comparison count `≤ 21 * (Nat.log 2 (M + 4) + 1) + 12`
localizing every planar point `q : Point2` into a closed trapezoid `trapClosure segs K`. -/
theorem exists_planarPointLocation {M : ℕ} (segs : Fin M → PlanarSeg)
    (hnc : NonCrossing segs) (cosθ sinθ : ℝ) (hunit : cosθ ^ 2 + sinθ ^ 2 = 1)
    {α : Type*} (label : TrapKey M → α) :
    ∃ D : SearchDAG α,
      D.cosθ = cosθ ∧ D.sinθ = sinθ ∧
      D.numNodes ≤ 152 * M + 2 ∧
      (∀ q : Point2, D.steps q ≤ 21 * (Nat.log 2 (M + 4) + 1) + 12) ∧
      (∀ q : Point2, ∃ K ∈ trapKeys segs Finset.univ,
        (D.rotX q, D.rotY q) ∈ trapClosure segs K ∧ D.eval q = label K) := by
  classical
  let U : Finset (Fin M) := Finset.univ
  have hU : U.card = M := Finset.card_fin M
  obtain ⟨R, hR_card, hR_gen, hR_cov⟩ := exists_rep_finset segs
  let B : ℕ := 7 * (Nat.log 2 (M + 4) + 1) + 4
  -- Show `(M + 4)^7 * 16 ≤ 2^B` so `|R| * C(M + 4, 4) / 2^B < 1/2`.
  have hpowB : (16 : ℝ) * ((M : ℝ) + 4) ^ 7 ≤ (2 : ℝ) ^ B := by
    have hlog : M + 4 < 2 ^ (Nat.log 2 (M + 4) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num) (M + 4)
    have hlogR : (M : ℝ) + 4 ≤ (2 : ℝ) ^ (Nat.log 2 (M + 4) + 1) := by exact_mod_cast hlog.le
    calc (16 : ℝ) * ((M : ℝ) + 4) ^ 7
        ≤ (2 : ℝ) ^ 4 * ((2 : ℝ) ^ (Nat.log 2 (M + 4) + 1)) ^ 7 := by
          have : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
          rw [this]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hlogR 7) (by positivity)
      _ = (2 : ℝ) ^ B := by rw [← pow_mul, ← pow_add]; congr 1; dsimp only [B]; ring
  let score (σ : Fin M ≃ { x // x ∈ U }) : ℝ :=
    ((buildDAG hnc M U hU σ).1.numNodes : ℝ) / (152 * (M : ℝ) + 2) +
    (∑ r ∈ R, (2 : ℝ) ^ (trapChanges segs M U σ r)) / (2 : ℝ) ^ B
  have hcardU : Fintype.card (Fin M ≃ { x // x ∈ U }) = M.factorial := card_orderings M U hU
  have hfac_pos : (0 : ℝ) < (M.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos M)
  have hsum_score : ∑ σ : Fin M ≃ { x // x ∈ U }, score σ < (M.factorial : ℝ) := by
    have hterm1 : (∑ σ : Fin M ≃ { x // x ∈ U }, ((buildDAG hnc M U hU σ).1.numNodes : ℝ)) /
        (152 * (M : ℝ) + 2) ≤ (M.factorial : ℝ) / 2 := by
      have h1 := sum_numNodes_le hnc M U hU
      have hden : 0 < 152 * (M : ℝ) + 2 := by positivity
      rw [div_le_iff₀ hden]
      calc ∑ σ, ((buildDAG hnc M U hU σ).1.numNodes : ℝ)
          ≤ (M.factorial : ℝ) * (76 * (M : ℝ) + 1) := h1
        _ = (M.factorial : ℝ) / 2 * (152 * (M : ℝ) + 2) := by ring
    have hterm2 : (∑ σ : Fin M ≃ { x // x ∈ U },
          ∑ r ∈ R, (2 : ℝ) ^ (trapChanges segs M U σ r)) / (2 : ℝ) ^ B < (M.factorial : ℝ) / 2 := by
      have hswap : ∑ σ : Fin M ≃ { x // x ∈ U },
            ∑ r ∈ R, (2 : ℝ) ^ (trapChanges segs M U σ r) =
          ∑ r ∈ R, ∑ σ : Fin M ≃ { x // x ∈ U }, (2 : ℝ) ^ (trapChanges segs M U σ r) :=
        Finset.sum_comm
      rw [hswap]
      have hboundR : ∑ r ∈ R, ∑ σ : Fin M ≃ { x // x ∈ U }, (2 : ℝ) ^ (trapChanges segs M U σ r) ≤
          (R.card : ℝ) * ((M.factorial : ℝ) *
            (((M : ℝ) + 1) * ((M : ℝ) + 2) * ((M : ℝ) + 3) * ((M : ℝ) + 4) / 24)) := by
        calc _ ≤ ∑ _r ∈ R, ((M.factorial : ℝ) *
                (((M : ℝ) + 1) * ((M : ℝ) + 2) * ((M : ℝ) + 3) * ((M : ℝ) + 4) / 24)) :=
              Finset.sum_le_sum fun r hr ↦ sum_two_pow_changes_le hnc (hR_gen r hr) M U hU
          _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      have hR_le : (R.card : ℝ) ≤ ((M : ℝ) + 4) ^ 3 := by
        have h1 : (R.card : ℝ) ≤ ((M : ℝ) + 1) ^ 3 := by exact_mod_cast hR_card
        exact h1.trans (pow_le_pow_left₀ (by positivity) (by linarith) 3)
      have hprod4 : ((M : ℝ) + 1) * ((M : ℝ) + 2) * ((M : ℝ) + 3) * ((M : ℝ) + 4) ≤
          ((M : ℝ) + 4) ^ 4 := by
        have h1 : (M : ℝ) + 1 ≤ (M : ℝ) + 4 := by linarith
        have h2 : (M : ℝ) + 2 ≤ (M : ℝ) + 4 := by linarith
        have h3 : (M : ℝ) + 3 ≤ (M : ℝ) + 4 := by linarith
        have h4 : (M : ℝ) + 4 ≤ (M : ℝ) + 4 := le_rfl
        have h12 : ((M : ℝ) + 1) * ((M : ℝ) + 2) ≤ ((M : ℝ) + 4) * ((M : ℝ) + 4) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
        have h34 : ((M : ℝ) + 3) * ((M : ℝ) + 4) ≤ ((M : ℝ) + 4) * ((M : ℝ) + 4) :=
          mul_le_mul h3 h4 (by positivity) (by positivity)
        calc ((M : ℝ) + 1) * ((M : ℝ) + 2) * ((M : ℝ) + 3) * ((M : ℝ) + 4)
            = (((M : ℝ) + 1) * ((M : ℝ) + 2)) * (((M : ℝ) + 3) * ((M : ℝ) + 4)) := by ring
          _ ≤ (((M : ℝ) + 4) * ((M : ℝ) + 4)) * (((M : ℝ) + 4) * ((M : ℝ) + 4)) :=
              mul_le_mul h12 h34 (by positivity) (by positivity)
          _ = ((M : ℝ) + 4) ^ 4 := by ring
      have hnum : ∑ r ∈ R, ∑ σ : Fin M ≃ { x // x ∈ U }, (2 : ℝ) ^ (trapChanges segs M U σ r) ≤
          (M.factorial : ℝ) * ((M : ℝ) + 4) ^ 7 / 24 := by
        calc _ ≤ ((M : ℝ) + 4) ^ 3 * ((M.factorial : ℝ) * (((M : ℝ) + 4) ^ 4 / 24)) :=
              hboundR.trans (mul_le_mul hR_le
                (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hprod4 (by norm_num))
                  hfac_pos.le)
                (by positivity) (by positivity))
          _ = (M.factorial : ℝ) * ((M : ℝ) + 4) ^ 7 / 24 := by ring
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ B)]
      have hpos7 : (0 : ℝ) < (M.factorial : ℝ) * ((M : ℝ) + 4) ^ 7 := by positivity
      calc _ ≤ (M.factorial : ℝ) * ((M : ℝ) + 4) ^ 7 / 24 := hnum
        _ < (M.factorial : ℝ) / 2 * (16 * ((M : ℝ) + 4) ^ 7) := by linarith
        _ ≤ (M.factorial : ℝ) / 2 * (2 : ℝ) ^ B :=
            mul_le_mul_of_nonneg_left hpowB (by positivity)
    calc ∑ σ : Fin M ≃ { x // x ∈ U }, score σ
        = (∑ σ, ((buildDAG hnc M U hU σ).1.numNodes : ℝ)) / (152 * (M : ℝ) + 2) +
          (∑ σ, ∑ r ∈ R, (2 : ℝ) ^ (trapChanges segs M U σ r)) / (2 : ℝ) ^ B := by
            simp only [score, Finset.sum_add_distrib, Finset.sum_div]
      _ < (M.factorial : ℝ) / 2 + (M.factorial : ℝ) / 2 := add_lt_add_of_le_of_lt hterm1 hterm2
      _ = (M.factorial : ℝ) := by ring
  -- Pigeonhole: pick `σ₀` with `score σ₀ < 1`.
  have hex : ∃ σ₀ : Fin M ≃ { x // x ∈ U }, score σ₀ < 1 := by
    by_contra hall; push Not at hall
    have hge : (M.factorial : ℝ) ≤ ∑ σ : Fin M ≃ { x // x ∈ U }, score σ := by
      calc (M.factorial : ℝ) = ∑ _σ : Fin M ≃ { x // x ∈ U }, (1 : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, hcardU]; simp
        _ ≤ ∑ σ : Fin M ≃ { x // x ∈ U }, score σ := Finset.sum_le_sum fun σ _ ↦ hall σ
    linarith
  obtain ⟨σ₀, hσ₀⟩ := hex
  let D0 := (buildDAG hnc M U hU σ₀).1
  have hD0 : IsMapDAG segs U D0 := (buildDAG hnc M U hU σ₀).2
  have hterm1_lt : (D0.numNodes : ℝ) / (152 * (M : ℝ) + 2) < 1 := by
    have hnn : 0 ≤ (∑ r ∈ R, (2 : ℝ) ^ (trapChanges segs M U σ₀ r)) / (2 : ℝ) ^ B :=
      div_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    dsimp only [score] at hσ₀; linarith
  have hnum_le : D0.numNodes ≤ 152 * M + 2 := by
    have hlt : (D0.numNodes : ℝ) < 152 * (M : ℝ) + 2 := (div_lt_one (by positivity)).mp hterm1_lt
    exact_mod_cast hlt.le
  have hterm2_lt : (∑ r ∈ R, (2 : ℝ) ^ (trapChanges segs M U σ₀ r)) / (2 : ℝ) ^ B < 1 := by
    have hnn : 0 ≤ (D0.numNodes : ℝ) / (152 * (M : ℝ) + 2) := by positivity
    dsimp only [score] at hσ₀; linarith
  have hchg_lt : ∀ r ∈ R, trapChanges segs M U σ₀ r ≤ B := by
    intro r hr
    have hle_sum : (2 : ℝ) ^ (trapChanges segs M U σ₀ r) ≤
        ∑ r' ∈ R, (2 : ℝ) ^ (trapChanges segs M U σ₀ r') :=
      Finset.single_le_sum (f := fun r' ↦ (2 : ℝ) ^ (trapChanges segs M U σ₀ r'))
        (fun _ _ ↦ by positivity) hr
    have hsum_lt : ∑ r' ∈ R, (2 : ℝ) ^ (trapChanges segs M U σ₀ r') < (2 : ℝ) ^ B :=
      (div_lt_one (by positivity)).mp hterm2_lt
    have hpow_lt : (2 : ℝ) ^ (trapChanges segs M U σ₀ r) < (2 : ℝ) ^ B := hle_sum.trans_lt hsum_lt
    have hnat_lt : 2 ^ (trapChanges segs M U σ₀ r) < 2 ^ B := by exact_mod_cast hpow_lt
    exact ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hnat_lt).le
  let D : SearchDAG α := D0.toSearchDAG cosθ sinθ hunit label
  refine ⟨D, rfl, rfl, hnum_le, ?_, ?_⟩
  · intro q
    rw [FwdDAG.toSearchDAG_steps]
    let rq : ℝ × ℝ := (D.rotX q, D.rotY q)
    obtain ⟨r, hrR, hrx, hry⟩ := hR_cov rq
    have heq := evalAt_eq_of_same_signs hD0.validSplits hrx hry D0.numNodes D0.root (by omega)
    have hst : D0.steps rq = D0.steps r := congrArg Prod.snd heq
    rw [hst]
    calc D0.steps r ≤ 3 * trapChanges segs M U σ₀ r :=
          buildDAG_steps_le hnc (hR_gen r hrR) M U hU σ₀
      _ ≤ 3 * B := Nat.mul_le_mul_left 3 (hchg_lt r hrR)
      _ = 21 * (Nat.log 2 (M + 4) + 1) + 12 := by dsimp only [B]; omega
  · intro q
    rw [FwdDAG.toSearchDAG_eval]
    let rq : ℝ × ℝ := (D.rotX q, D.rotY q)
    let K := D0.eval rq
    obtain ⟨q₀, hq₀_gen, -, -, -, hq₀x, hq₀y⟩ := exists_perturbation segs rq one_pos
    have hK_eq : K = trapKey segs U q₀ := by
      have heq := evalAt_eq_of_same_signs hD0.validSplits
        (fun x₀ hx₀ ↦ hq₀x x₀ (Finset.mem_union_left _ hx₀)) hq₀y D0.numNodes D0.root (by omega)
      exact (congrArg Prod.fst heq).trans (hD0.eval_generic q₀ hq₀_gen)
    refine ⟨K, hK_eq ▸ mem_trapKeys_iff.mpr ⟨q₀, hq₀_gen, rfl⟩, ?_, rfl⟩
    rw [← (isClosed_trapClosure segs K).closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨q', hq'_gen, -, -, hdist, hq'x, hq'y⟩ := exists_perturbation segs rq hε
    have heq' := evalAt_eq_of_same_signs hD0.validSplits
      (fun x₀ hx₀ ↦ hq'x x₀ (Finset.mem_union_left _ hx₀)) hq'y D0.numNodes D0.root (by omega)
    have hKq' : K = trapKey segs U q' :=
      (congrArg Prod.fst heq').trans (hD0.eval_generic q' hq'_gen)
    exact ⟨q', trapRegion_subset_trapClosure segs K (hKq' ▸ mem_trapRegion_self),
      by rw [dist_comm]; exact hdist⟩

end Papers.arxiv_2404_04065
