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

public import Papers.arxiv_2404_04065.Defs
public import Papers.arxiv_2404_04065.SegTree
public import Papers.arxiv_2404_04065.VoronoiPointLocation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Curve Voronoi Trees (`\Tfvd` and `\Tvd`, Sections 4.1–4.3)

Constructs the balanced binary farthest-neighbor and nearest-neighbor Voronoi trees `FvdTree`
(`\Tfvd`) and `VdTree` (`\Tvd`) over a planar polygonal curve `P` in `O(n log n)` space, supporting
exact `O(log² n)` subcurve queries for:
* `d_max(P[ql, qr], q)` (`FvdTree.queryMax`) and `d_min(P[ql, qr], q)` (`VdTree.queryMin`),
* longest feasible prefix `P_⊢(r)` (`FvdTree.queryPrefixLen`) and suffix `P_⊣(r)`
  (`FvdTree.querySuffixStart`),
* exact `k = 2` split-index descent (`FvdTree.queryFrechet2`) on any subcurve `P[ql, qr]`.
-/

public section

namespace Papers.arxiv_2404_04065

/-! ### Section 1: `FvdTree` (`\Tfvd`) and `VdTree` (`\Tvd`) Structures and Queries -/

/-- Farthest-neighbor Voronoi tree `\Tfvd` over a planar curve `P`. -/
structure FvdTree {n : ℕ} (P : Curve Point2 n) where
  /-- Balanced segment tree storing farthest-point Voronoi point-location DAGs. -/
  tree : SegTree (SearchDAG Point2)

/-- Total DAG node count of an `FvdTree`. -/
def FvdTree.space {n : ℕ} {P : Curve Point2 n} (T : FvdTree P) : ℕ :=
  T.tree.sumWeight SearchDAG.numNodes

/-- Nearest-neighbor Voronoi tree `\Tvd` over a planar curve `P`. -/
structure VdTree {n : ℕ} (P : Curve Point2 n) where
  /-- Balanced segment tree storing nearest-point Voronoi point-location DAGs. -/
  tree : SegTree (SearchDAG Point2)

/-- Total DAG node count of a `VdTree`. -/
def VdTree.space {n : ℕ} {P : Curve Point2 n} (T : VdTree P) : ℕ :=
  T.tree.sumWeight SearchDAG.numNodes

/-- Query `d_max(P[ql, qr], q)` on `FvdTree`, returning `(distance, steps)`. -/
noncomputable def FvdTree.queryMax {n : ℕ} {P : Curve Point2 n} (T : FvdTree P)
    (ql qr : ℕ) (q : Point2) : ℝ × ℕ :=
  (T.tree.rangeNodes ql qr).foldl (fun (acc : ℝ × ℕ) S ↦
    (max acc.1 (dist q (S.val.eval q)), acc.2 + S.val.steps q + 1)) (0, 0)

/-- Descend a single `FvdTree` subtree containing a vertex at distance `> r` from `a` to find the
leftmost such vertex index, returning `(firstBadIdx, steps)`. -/
noncomputable def descendFirstGt (a : Point2) (r : ℝ) : SegTree (SearchDAG Point2) → ℕ × ℕ
  | .leaf idx _ => (idx, 0)
  | .node _ _ _ l rt =>
      let dl := dist a (l.val.eval a)
      let sl := l.val.steps a + 1
      if dl ≤ r then
        let (idx, sr) := descendFirstGt a r rt
        (idx, sl + sr)
      else
        let (idx, sl') := descendFirstGt a r l
        (idx, sl + sl')

/-- Scan a contiguous list of canonical `FvdTree` subtrees left-to-right to compute the first
index `k ∈ [ql, qr + 1]` with `dist (P k) a > r`, returning `(firstBadIdx, steps)`. -/
noncomputable def scanFirstGt (a : Point2) (r : ℝ) (qr : ℕ) :
    List (SegTree (SearchDAG Point2)) → ℕ × ℕ
  | [] => (qr + 1, 0)
  | S :: rest =>
      let d := dist a (S.val.eval a)
      let s := S.val.steps a + 1
      if d ≤ r then
        let (idx, sr) := scanFirstGt a r qr rest
        (idx, s + sr)
      else
        let (idx, sd) := descendFirstGt a r S
        (idx, s + sd)

/-- Compute `prefixLen (subcurve P ql qr) a r` on `FvdTree`, returning `(len, steps)`. -/
noncomputable def FvdTree.queryPrefixLen {n : ℕ} {P : Curve Point2 n} (T : FvdTree P)
    (ql qr : ℕ) (a : Point2) (r : ℝ) : ℕ × ℕ :=
  let (idx, steps) := scanFirstGt a r qr (T.tree.rangeNodes ql qr)
  (idx - ql, steps)

/-- Descend a single `FvdTree` subtree containing a vertex at distance `> r` from `b` to find the
rightmost such vertex index, returning `(lastBadIdx, steps)`. -/
noncomputable def descendLastGt (b : Point2) (r : ℝ) : SegTree (SearchDAG Point2) → ℕ × ℕ
  | .leaf idx _ => (idx, 0)
  | .node _ _ _ l rt =>
      let dr := dist b (rt.val.eval b)
      let sr := rt.val.steps b + 1
      if dr ≤ r then
        let (idx, sl) := descendLastGt b r l
        (idx, sr + sl)
      else
        let (idx, sr') := descendLastGt b r rt
        (idx, sr + sr')

/-- Scan a contiguous list of canonical `FvdTree` subtrees right-to-left (recursing on tail) to
compute the smallest `k ∈ [ql, qr + 1]` with `∀ t ∈ [k, qr], dist (P t) b ≤ r`. -/
noncomputable def scanSuffixStart (b : Point2) (r : ℝ) :
    List (SegTree (SearchDAG Point2)) → ℕ × Bool × ℕ
  | [] => (0, true, 0)
  | [S] =>
      let d := dist b (S.val.eval b)
      let s := S.val.steps b + 1
      if d ≤ r then (S.lo, true, s)
      else
        let (idx, sd) := descendLastGt b r S
        (idx + 1, false, s + sd)
  | S :: T :: rest =>
      let (k, allOk, sRest) := scanSuffixStart b r (T :: rest)
      if allOk then
        let d := dist b (S.val.eval b)
        let s := S.val.steps b + 1
        if d ≤ r then (S.lo, true, sRest + s)
        else
          let (idx, sd) := descendLastGt b r S
          (idx + 1, false, sRest + s + sd)
      else
        (k, false, sRest)

/-- Compute `suffixStart (subcurve P ql qr) b r` on `FvdTree`, returning `(startOffset, steps)`. -/
noncomputable def FvdTree.querySuffixStart {n : ℕ} {P : Curve Point2 n} (T : FvdTree P)
    (ql qr : ℕ) (b : Point2) (r : ℝ) : ℕ × ℕ :=
  let (k, _, steps) := scanSuffixStart b r (T.tree.rangeNodes ql qr)
  (k - ql, steps)

/-- Query `d_min(P[ql, qr], q)` on `VdTree`, returning `(distance, steps)`. -/
noncomputable def VdTree.queryMin {n : ℕ} {P : Curve Point2 n} (T : VdTree P)
    (ql qr : ℕ) (q : Point2) : ℝ × ℕ :=
  match T.tree.rangeNodes ql qr with
  | [] => (0, 0)
  | S :: rest =>
      rest.foldl (fun (acc : ℝ × ℕ) S' ↦
        (min acc.1 (dist q (S'.val.eval q)), acc.2 + S'.val.steps q + 1))
        (dist q (S.val.eval q), S.val.steps q + 1)

/-- Single-subtree `O(log² n)` split-index descent for `k = 2`: minimizes
`max(max accA dMax([lo..s], a), max accB dMax([s+1..hi], b))` over `s ∈ [lo, hi - 1]`. -/
noncomputable def descendSplit2 (a b : Point2) :
    SegTree (SearchDAG Point2) → ℝ → ℝ → ℝ → ℝ × ℕ
  | .leaf _ _, _, _, best => (best, 0)
  | .node _ _ _ l rt, accA, accB, best =>
      let candA := max accA (dist a (l.val.eval a))
      let candB := max accB (dist b (rt.val.eval b))
      let s := l.val.steps a + rt.val.steps b + 2
      let best' := min best (max candA candB)
      if candA ≤ candB then
        let (res, sr) := descendSplit2 a b rt candA accB best'
        (res, s + sr)
      else
        let (res, sl) := descendSplit2 a b l accA candB best'
        (res, s + sl)

/-- Precompute `(S, dMax(S, a), dMax([S.hi + 1 .. qr], b))` along canonical nodes for `k = 2`. -/
noncomputable def evalCanon2 (a b : Point2) :
    List (SegTree (SearchDAG Point2)) → List (SegTree (SearchDAG Point2) × ℝ × ℝ) × ℝ × ℕ
  | [] => ([], 0, 0)
  | S :: rest =>
      let (E, suffB, sRest) := evalCanon2 a b rest
      let da := dist a (S.val.eval a)
      let db := dist b (S.val.eval b)
      let s := S.val.steps a + S.val.steps b + 2
      ((S, da, suffB) :: E, max db suffB, s + sRest)

/-- Scan pre-evaluated canonical nodes left-to-right, descending at most ONE crossing subtree. -/
noncomputable def scanSplit2 (a b : Point2) :
    List (SegTree (SearchDAG Point2) × ℝ × ℝ) → ℝ → Option ℝ → ℝ × ℕ
  | [], _, best => (best.getD 0, 0)
  | [(S, _, _)], accA, best =>
      match best with
      | some v => descendSplit2 a b S accA 0 v
      | none =>
          -- Single subtree covering `[ql, qr]` with `ql < qr`: seed `best` at root's own split.
          match S with
          | .leaf _ _ => (0, 0)
          | .node _ _ _ l rt =>
              let candA := max accA (dist a (l.val.eval a))
              let candB := dist b (rt.val.eval b)
              let s0 := l.val.steps a + rt.val.steps b + 2
              let (res, sd) :=
                descendSplit2 a b (.node S.lo S.hi S.val l rt) accA 0 (max candA candB)
              (res, s0 + sd)
  | (S, da, sB) :: T :: rest, accA, best =>
      let prefA := max accA da
      let bdry := max prefA sB
      let best' := match best with | some v => min v bdry | none => bdry
      if prefA ≤ sB then
        scanSplit2 a b (T :: rest) prefA (some best')
      else
        descendSplit2 a b S accA sB best'

/-- Exact `O(log² n)` subcurve oracle for `k = 2` on `FvdTree`. -/
noncomputable def FvdTree.queryFrechet2 {n : ℕ} {P : Curve Point2 n} (T : FvdTree P)
    (ql qr : ℕ) (hqr : qr < n) (a b : Point2) : ℝ × ℕ :=
  if ql < qr then
    let nodes := T.tree.rangeNodes ql qr
    let (E, _, s1) := evalCanon2 a b nodes
    let (ans, s2) := scanSplit2 a b E 0 none
    (ans, s1 + s2)
  else
    if h : ql < n then
      (max (dist (P ⟨ql, h⟩) a) (dist (P ⟨ql, h⟩) b), 2)
    else
      (max (dist (P ⟨qr, hqr⟩) a) (dist (P ⟨qr, hqr⟩) b), 2)

/-! ### Section 2: Proof Invariants and Specifications for `FvdTree` -/

private def FvdInv {n : ℕ} (P : Curve Point2 n) (stepCap : ℕ)
    (a b : ℕ) (D : SearchDAG Point2) : Prop :=
  a ≤ b ∧ b < n ∧ (∀ q, D.steps q ≤ stepCap) ∧
  (∀ q, (∃ i : Fin n, a ≤ i.val ∧ i.val ≤ b ∧ D.eval q = P i) ∧
    (∀ i : Fin n, a ≤ i.val → i.val ≤ b → dist q (P i) ≤ dist q (D.eval q)))

private lemma fvdInv_dist_le_iff {n : ℕ} {P : Curve Point2 n} {stepCap a b : ℕ}
    {D : SearchDAG Point2} (h : FvdInv P stepCap a b D) (q : Point2) (r : ℝ) :
    dist q (D.eval q) ≤ r ↔ ∀ i : Fin n, a ≤ i.val → i.val ≤ b → dist (P i) q ≤ r := by
  obtain ⟨_, _, _, hspec⟩ := h
  obtain ⟨⟨i₀, hi1, hi2, heq⟩, hmax⟩ := hspec q
  constructor
  · intro hle i h1 h2; rw [dist_comm]; exact (hmax i h1 h2).trans hle
  · intro hall; rw [heq, dist_comm]; exact hall i₀ hi1 hi2

/-- Interval maximum helper `fMax P q x y = max_{i ∈ [x, y]} dist (P i) q` (0 if `y < x`). -/
noncomputable def fMax {n : ℕ} (P : Curve Point2 n) (q : Point2) (x y : ℕ) : ℝ :=
  if h : x ≤ y then
    Finset.sup' (Finset.Icc x y) (Finset.nonempty_Icc.mpr h)
      (fun i ↦ if hi : i < n then dist (P ⟨i, hi⟩) q else 0)
  else 0

private lemma fvdInv_eval_eq_fMax {n : ℕ} {P : Curve Point2 n} {stepCap a b : ℕ}
    {D : SearchDAG Point2} (h : FvdInv P stepCap a b D) (q : Point2) :
    dist q (D.eval q) = fMax P q a b := by
  obtain ⟨hab, hbn, _, hspec⟩ := h
  dsimp only [fMax]; simp only [hab, ↓reduceDIte]
  apply le_antisymm
  · obtain ⟨⟨i₀, hi1, hi2, heq⟩, _⟩ := hspec q
    rw [heq, dist_comm]
    have hmem : i₀.val ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨hi1, hi2⟩
    have hle := Finset.le_sup' (fun i ↦ if hi : i < n then dist (P ⟨i, hi⟩) q else 0) hmem
    simpa only [i₀.isLt, ↓reduceDIte] using hle
  · rw [Finset.sup'_le_iff]
    intro i hi
    have hii := Finset.mem_Icc.mp hi
    have hin : i < n := by omega
    simp only [hin, ↓reduceDIte]
    exact (fvdInv_dist_le_iff ⟨hab, hbn, ‹_›, hspec⟩ q _).mp le_rfl ⟨i, hin⟩ hii.1 hii.2

lemma fMax_nonneg {n : ℕ} (P : Curve Point2 n) (q : Point2) (x y : ℕ) :
    0 ≤ fMax P q x y := by
  dsimp only [fMax]
  split_ifs with h
  · have hmem : x ∈ Finset.Icc x y := Finset.mem_Icc.mpr ⟨le_rfl, h⟩
    have hle := Finset.le_sup' (fun i ↦ if hi : i < n then dist (P ⟨i, hi⟩) q else 0) hmem
    have h0 : 0 ≤ (if hi : x < n then dist (P ⟨x, hi⟩) q else 0) := by
      split_ifs <;> [exact dist_nonneg; exact le_rfl]
    exact h0.trans hle
  · exact le_rfl

lemma fMax_split {n : ℕ} (P : Curve Point2 n) (q : Point2) {x m y : ℕ}
    (h1 : x ≤ m) (h2 : m < y) :
    max (fMax P q x m) (fMax P q (m + 1) y) = fMax P q x y := by
  have hxy : x ≤ y := by omega
  have hmy : m + 1 ≤ y := by omega
  have hunion : Finset.Icc x y = Finset.Icc x m ∪ Finset.Icc (m + 1) y := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  dsimp only [fMax]
  simp only [h1, hmy, hxy, ↓reduceDIte]
  simp_rw [hunion]; rw [Finset.sup'_union]

lemma fMax_mono {n : ℕ} (P : Curve Point2 n) (q : Point2) {x₁ y₁ x₂ y₂ : ℕ}
    (h1 : x₁ ≤ y₁) (hx : x₂ ≤ x₁) (hy : y₁ ≤ y₂) :
    fMax P q x₁ y₁ ≤ fMax P q x₂ y₂ := by
  have h2 : x₂ ≤ y₂ := by omega
  dsimp only [fMax]
  simp only [h1, h2, ↓reduceDIte]
  exact Finset.sup'_mono _ (Finset.Icc_subset_Icc hx hy) _

lemma fMax_eq_dMax_subcurve {n : ℕ} (P : Curve Point2 n) (q : Point2)
    {ql qr : ℕ} (hqlr : ql ≤ qr) (hqr : qr < n) :
    fMax P q ql qr = dMax (subcurve P ql qr hqlr hqr) (by omega) q := by
  dsimp only [fMax]; simp only [hqlr, ↓reduceDIte]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]; intro i hi
    have hii := Finset.mem_Icc.mp hi
    have hin : i < n := by omega
    simp only [hin, ↓reduceDIte]
    let t : Fin (qr - ql + 1) := ⟨i - ql, by omega⟩
    have ht : subcurve P ql qr hqlr hqr t = P ⟨i, hin⟩ := by
      simp only [subcurve_apply, t]; congr 1; exact Fin.ext (show ql + (i - ql) = i by omega)
    rw [← ht]
    exact le_dMax (subcurve P ql qr hqlr hqr) (by omega) q t
  · rw [dMax_le_iff]; intro t
    have hmem : ql + t.val ∈ Finset.Icc ql qr := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hle := Finset.le_sup' (fun i ↦ if hi : i < n then dist (P ⟨i, hi⟩) q else 0) hmem
    have hlt : ql + t.val < n := by omega
    simpa only [subcurve_apply, hlt, ↓reduceDIte] using hle

private lemma descendFirstGt_spec {n : ℕ} {P : Curve Point2 n} {stepCap : ℕ}
    (a : Point2) (r : ℝ) :
    ∀ (S : SegTree (SearchDAG Point2)) (lo hi : ℕ),
      S.IsIntervalTree lo hi → S.ForallNodes (FvdInv P stepCap) →
      (∃ i : Fin n, lo ≤ i.val ∧ i.val ≤ hi ∧ r < dist (P i) a) →
      lo ≤ (descendFirstGt a r S).1 ∧ (descendFirstGt a r S).1 ≤ hi ∧
      (∀ i : Fin n, lo ≤ i.val → i.val < (descendFirstGt a r S).1 → dist (P i) a ≤ r) ∧
      (∃ hi_lt : (descendFirstGt a r S).1 < n,
        r < dist (P ⟨(descendFirstGt a r S).1, hi_lt⟩) a) ∧
      (descendFirstGt a r S).2 ≤ S.depth * (stepCap + 1) := by
  intro S
  induction S with
  | leaf k v =>
    intro lo hi hit hfn hex
    obtain ⟨h1, h2⟩ := hit; subst h1; subst h2
    obtain ⟨i, hi1, hi2, hgt⟩ := hex
    have hik : i.val = hi := by omega
    simp only [descendFirstGt]
    refine ⟨le_rfl, le_rfl, fun j hj1 hj2 ↦ by omega, ⟨by omega, ?_⟩, Nat.zero_le _⟩
    have : (⟨hi, by omega⟩ : Fin n) = i := Fin.ext hik.symm
    rwa [this]
  | node lo' hi' v l rt ihl ihr =>
    intro lo hi hit hfn hex
    obtain ⟨h1, h2, hlt, mid, hm1, hm2, hl, hrt⟩ := hit; subst h1; subst h2
    obtain ⟨hIv, hfnL, hfnR⟩ := hfn
    have hInvL : FvdInv P stepCap lo' mid l.val := by
      cases l with
      | leaf _ _ => obtain ⟨ha, hb⟩ := hl; subst ha; subst hb; exact hfnL
      | node _ _ _ _ _ => obtain ⟨ha, hb, _⟩ := hl; subst ha; subst hb; exact hfnL.1
    simp only [descendFirstGt, SegTree.depth_node]
    split_ifs with hle
    · have hLall : ∀ i : Fin n, lo' ≤ i.val → i.val ≤ mid → dist (P i) a ≤ r :=
        (fvdInv_dist_le_iff hInvL a r).mp hle
      have hexR : ∃ i : Fin n, mid + 1 ≤ i.val ∧ i.val ≤ hi' ∧ r < dist (P i) a := by
        obtain ⟨i, hi1, hi2, hgt⟩ := hex
        by_cases him : i.val ≤ mid
        · linarith [hLall i hi1 him]
        · exact ⟨i, by omega, hi2, hgt⟩
      obtain ⟨hR1, hR2, hR3, hR4, hR5⟩ := ihr (mid + 1) hi' hrt hfnR hexR
      refine ⟨by omega, hR2, fun i hi1 hi2 ↦ ?_, hR4, ?_⟩
      · by_cases him : i.val ≤ mid
        · exact hLall i hi1 him
        · exact hR3 i (by omega) hi2
      · have hs1 : l.val.steps a ≤ stepCap := hInvL.2.2.1 a
        have hm : rt.depth * (stepCap + 1) ≤ max l.depth rt.depth * (stepCap + 1) :=
          Nat.mul_le_mul_right _ (le_max_right _ _)
        have : (max l.depth rt.depth + 1) * (stepCap + 1) =
            max l.depth rt.depth * (stepCap + 1) + (stepCap + 1) := by ring
        omega
    · have hexL : ∃ i : Fin n, lo' ≤ i.val ∧ i.val ≤ mid ∧ r < dist (P i) a := by
        by_contra hall; push Not at hall
        exact hle ((fvdInv_dist_le_iff hInvL a r).mpr hall)
      obtain ⟨hL1, hL2, hL3, hL4, hL5⟩ := ihl lo' mid hl hfnL hexL
      refine ⟨hL1, by omega, hL3, hL4, ?_⟩
      have hs1 : l.val.steps a ≤ stepCap := hInvL.2.2.1 a
      have hm : l.depth * (stepCap + 1) ≤ max l.depth rt.depth * (stepCap + 1) :=
        Nat.mul_le_mul_right _ (le_max_left _ _)
      have : (max l.depth rt.depth + 1) * (stepCap + 1) =
          max l.depth rt.depth * (stepCap + 1) + (stepCap + 1) := by ring
      omega

private lemma fvdInv_root_of_forallNodes {n stepCap : ℕ} {P : Curve Point2 n}
    {S : SegTree (SearchDAG Point2)} (hS : S.ForallNodes (FvdInv P stepCap)) :
    FvdInv P stepCap S.lo S.hi S.val := by
  cases S with
  | leaf _ _ => exact hS
  | node _ _ _ _ _ => exact hS.1

private lemma contiguous_fvd_ind {n stepCap maxD : ℕ} {P : Curve Point2 n}
    (Q : List (SegTree (SearchDAG Point2)) → ℕ → ℕ → Prop)
    (hsingle : ∀ S ql qr, S.lo = ql → S.hi = qr → S.lo ≤ S.hi → S.IsIntervalTree S.lo S.hi →
      S.ForallNodes (FvdInv P stepCap) → S.depth ≤ maxD →
      FvdInv P stepCap S.lo S.hi S.val → Q [S] ql qr)
    (hcons : ∀ S T tail ql qr, S.lo = ql → S.lo ≤ S.hi → S.IsIntervalTree S.lo S.hi →
      SegTree.Contiguous (S.hi + 1) qr (T :: tail) →
      S.ForallNodes (FvdInv P stepCap) → S.depth ≤ maxD →
      FvdInv P stepCap S.lo S.hi S.val → Q (T :: tail) (S.hi + 1) qr →
      Q (S :: T :: tail) ql qr) :
    ∀ L ql qr, SegTree.Contiguous ql qr L →
      (∀ S ∈ L, S.ForallNodes (FvdInv P stepCap) ∧ S.depth ≤ maxD) → Q L ql qr := by
  intro L
  induction L with
  | nil => intro _ _ hc; exact False.elim hc
  | cons S rest ih =>
    intro ql qr hcont hall
    have hSfn := (hall S (List.mem_cons_self ..)).1
    have hSd := (hall S (List.mem_cons_self ..)).2
    have hInvS := fvdInv_root_of_forallNodes hSfn
    cases rest with
    | nil =>
      obtain ⟨hlo, hhi, hle, hit⟩ := hcont
      exact hsingle S ql qr hlo hhi hle hit hSfn hSd hInvS
    | cons T tail =>
      obtain ⟨hlo, hle, hit, hrest⟩ := hcont
      exact hcons S T tail ql qr hlo hle hit hrest hSfn hSd hInvS
        (ih (S.hi + 1) qr hrest fun S' hS' ↦ hall S' (List.mem_cons_of_mem S hS'))

private lemma scanFirstGt_spec {n : ℕ} {P : Curve Point2 n} {stepCap maxD : ℕ}
    (a : Point2) (r : ℝ) :
    ∀ (L : List (SegTree (SearchDAG Point2))) (ql qr : ℕ),
      SegTree.Contiguous ql qr L →
      (∀ S ∈ L, S.ForallNodes (FvdInv P stepCap) ∧ S.depth ≤ maxD) →
      ql ≤ (scanFirstGt a r qr L).1 ∧ (scanFirstGt a r qr L).1 ≤ qr + 1 ∧
      (∀ i : Fin n, ql ≤ i.val → i.val < (scanFirstGt a r qr L).1 → dist (P i) a ≤ r) ∧
      ((scanFirstGt a r qr L).1 ≤ qr →
        ∃ hi_lt : (scanFirstGt a r qr L).1 < n,
          r < dist (P ⟨(scanFirstGt a r qr L).1, hi_lt⟩) a) ∧
      (scanFirstGt a r qr L).2 ≤ (L.length + maxD) * (stepCap + 1) := by
  refine contiguous_fvd_ind (P := P) (stepCap := stepCap) (maxD := maxD) _ ?_ ?_
  · intro S ql qr hlo hhi hle hit hSfn hSd hInvS
    simp only [scanFirstGt, List.length_singleton]
    split_ifs with hd
    · have hSall := (fvdInv_dist_le_iff hInvS a r).mp hd
      refine ⟨by omega, le_rfl, fun i hi1 hi2 ↦ hSall i (by omega) (by omega),
        fun h ↦ by omega, ?_⟩
      have hs1 := hInvS.2.2.1 a
      have : (1 + maxD) * (stepCap + 1) = (stepCap + 1) + maxD * (stepCap + 1) := by ring
      omega
    · have hex : ∃ i : Fin n, S.lo ≤ i.val ∧ i.val ≤ S.hi ∧ r < dist (P i) a := by
        by_contra hno; push Not at hno; exact hd ((fvdInv_dist_le_iff hInvS a r).mpr hno)
      obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := descendFirstGt_spec a r S S.lo S.hi hit hSfn hex
      refine ⟨by omega, by omega, fun i hi1 hi2 ↦ hd3 i (by omega) hi2, fun _ ↦ hd4, ?_⟩
      have hs1 := hInvS.2.2.1 a
      have hm : S.depth * (stepCap + 1) ≤ maxD * (stepCap + 1) := Nat.mul_le_mul_right _ hSd
      have : (1 + maxD) * (stepCap + 1) = (stepCap + 1) + maxD * (stepCap + 1) := by ring
      omega
  · intro S T tail ql qr hlo hle hit hrest hSfn hSd hInvS ihRes
    have hstep_cons : scanFirstGt a r qr (S :: T :: tail) =
        if dist a (S.val.eval a) ≤ r then
          ((scanFirstGt a r qr (T :: tail)).1,
            (S.val.steps a + 1) + (scanFirstGt a r qr (T :: tail)).2)
        else
          ((descendFirstGt a r S).1, (S.val.steps a + 1) + (descendFirstGt a r S).2) := rfl
    rw [hstep_cons]; simp only [List.length_cons]
    split_ifs with hd
    · have hSall := (fvdInv_dist_le_iff hInvS a r).mp hd
      obtain ⟨hR1, hR2, hR3, hR4, hR5⟩ := ihRes
      simp only [List.length_cons] at hR5
      dsimp only
      refine ⟨by omega, hR2, fun i hi1 hi2 ↦ ?_, hR4, ?_⟩
      · by_cases hiS : i.val ≤ S.hi
        · exact hSall i (by omega) hiS
        · exact hR3 i (by omega) hi2
      · have hs1 := hInvS.2.2.1 a
        have : (tail.length + 1 + 1 + maxD) * (stepCap + 1) =
            (stepCap + 1) + (tail.length + 1 + maxD) * (stepCap + 1) := by ring
        omega
    · have hex : ∃ i : Fin n, S.lo ≤ i.val ∧ i.val ≤ S.hi ∧ r < dist (P i) a := by
        by_contra hno; push Not at hno; exact hd ((fvdInv_dist_le_iff hInvS a r).mpr hno)
      obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := descendFirstGt_spec a r S S.lo S.hi hit hSfn hex
      have hhi_le : S.hi ≤ qr := by have := SegTree.contiguous_le hrest; omega
      dsimp only
      refine ⟨by omega, by omega, fun i hi1 hi2 ↦ hd3 i (by omega) hi2, fun _ ↦ hd4, ?_⟩
      have hs1 := hInvS.2.2.1 a
      have hm : S.depth * (stepCap + 1) ≤ maxD * (stepCap + 1) := Nat.mul_le_mul_right _ hSd
      have : (1 + maxD) * (stepCap + 1) ≤ (tail.length + 1 + 1 + maxD) * (stepCap + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      have : (1 + maxD) * (stepCap + 1) = (stepCap + 1) + maxD * (stepCap + 1) := by ring
      omega

private lemma descendLastGt_spec {n : ℕ} {P : Curve Point2 n} {stepCap : ℕ}
    (b : Point2) (r : ℝ) :
    ∀ (S : SegTree (SearchDAG Point2)) (lo hi : ℕ),
      S.IsIntervalTree lo hi → S.ForallNodes (FvdInv P stepCap) →
      (∃ i : Fin n, lo ≤ i.val ∧ i.val ≤ hi ∧ r < dist (P i) b) →
      lo ≤ (descendLastGt b r S).1 ∧ (descendLastGt b r S).1 ≤ hi ∧
      (∀ i : Fin n, (descendLastGt b r S).1 < i.val → i.val ≤ hi → dist (P i) b ≤ r) ∧
      (∃ hi_lt : (descendLastGt b r S).1 < n,
        r < dist (P ⟨(descendLastGt b r S).1, hi_lt⟩) b) ∧
      (descendLastGt b r S).2 ≤ S.depth * (stepCap + 1) := by
  intro S
  induction S with
  | leaf k v =>
    intro lo hi hit hfn hex
    obtain ⟨h1, h2⟩ := hit; subst h1; subst h2
    obtain ⟨i, hi1, hi2, hgt⟩ := hex
    have hik : i.val = hi := by omega
    simp only [descendLastGt]
    refine ⟨le_rfl, le_rfl, fun j hj1 hj2 ↦ by omega, ⟨by omega, ?_⟩, Nat.zero_le _⟩
    have : (⟨hi, by omega⟩ : Fin n) = i := Fin.ext hik.symm
    rwa [this]
  | node lo' hi' v l rt ihl ihr =>
    intro lo hi hit hfn hex
    obtain ⟨h1, h2, hlt, mid, hm1, hm2, hl, hrt⟩ := hit; subst h1; subst h2
    obtain ⟨hIv, hfnL, hfnR⟩ := hfn
    have hInvR : FvdInv P stepCap (mid + 1) hi' rt.val := by
      cases rt with
      | leaf _ _ => obtain ⟨ha, hb⟩ := hrt; subst ha; subst hb; exact hfnR
      | node _ _ _ _ _ => obtain ⟨ha, hb, _⟩ := hrt; subst ha; subst hb; exact hfnR.1
    simp only [descendLastGt, SegTree.depth_node]
    split_ifs with hle
    · have hRall : ∀ i : Fin n, mid + 1 ≤ i.val → i.val ≤ hi' → dist (P i) b ≤ r :=
        (fvdInv_dist_le_iff hInvR b r).mp hle
      have hexL : ∃ i : Fin n, lo' ≤ i.val ∧ i.val ≤ mid ∧ r < dist (P i) b := by
        obtain ⟨i, hi1, hi2, hgt⟩ := hex
        by_cases him : i.val ≤ mid
        · exact ⟨i, hi1, him, hgt⟩
        · linarith [hRall i (by omega) hi2]
      obtain ⟨hL1, hL2, hL3, hL4, hL5⟩ := ihl lo' mid hl hfnL hexL
      refine ⟨hL1, by omega, fun i hi1 hi2 ↦ ?_, hL4, ?_⟩
      · by_cases him : i.val ≤ mid
        · exact hL3 i hi1 him
        · exact hRall i (by omega) hi2
      · have hs1 : rt.val.steps b ≤ stepCap := hInvR.2.2.1 b
        have hm : l.depth * (stepCap + 1) ≤ max l.depth rt.depth * (stepCap + 1) :=
          Nat.mul_le_mul_right _ (le_max_left _ _)
        have : (max l.depth rt.depth + 1) * (stepCap + 1) =
            max l.depth rt.depth * (stepCap + 1) + (stepCap + 1) := by ring
        omega
    · have hexR : ∃ i : Fin n, mid + 1 ≤ i.val ∧ i.val ≤ hi' ∧ r < dist (P i) b := by
        by_contra hall; push Not at hall
        exact hle ((fvdInv_dist_le_iff hInvR b r).mpr hall)
      obtain ⟨hR1, hR2, hR3, hR4, hR5⟩ := ihr (mid + 1) hi' hrt hfnR hexR
      refine ⟨by omega, hR2, hR3, hR4, ?_⟩
      have hs1 : rt.val.steps b ≤ stepCap := hInvR.2.2.1 b
      have hm : rt.depth * (stepCap + 1) ≤ max l.depth rt.depth * (stepCap + 1) :=
        Nat.mul_le_mul_right _ (le_max_right _ _)
      have : (max l.depth rt.depth + 1) * (stepCap + 1) =
          max l.depth rt.depth * (stepCap + 1) + (stepCap + 1) := by ring
      omega

private lemma scanSuffixStart_spec {n : ℕ} {P : Curve Point2 n} {stepCap maxD : ℕ}
    (b : Point2) (r : ℝ) :
    ∀ (L : List (SegTree (SearchDAG Point2))) (ql qr : ℕ),
      SegTree.Contiguous ql qr L →
      (∀ S ∈ L, S.ForallNodes (FvdInv P stepCap) ∧ S.depth ≤ maxD) →
      ql ≤ (scanSuffixStart b r L).1 ∧ (scanSuffixStart b r L).1 ≤ qr + 1 ∧
      ((scanSuffixStart b r L).2.1 = true ↔
        (scanSuffixStart b r L).1 = ql ∧
        ∀ i : Fin n, ql ≤ i.val → i.val ≤ qr → dist (P i) b ≤ r) ∧
      (∀ i : Fin n, (scanSuffixStart b r L).1 ≤ i.val → i.val ≤ qr → dist (P i) b ≤ r) ∧
      (ql < (scanSuffixStart b r L).1 →
        ∃ hk_lt : (scanSuffixStart b r L).1 - 1 < n,
          r < dist (P ⟨(scanSuffixStart b r L).1 - 1, hk_lt⟩) b) ∧
      ((scanSuffixStart b r L).2.1 = true →
        (scanSuffixStart b r L).2.2 ≤ L.length * (stepCap + 1)) ∧
      (scanSuffixStart b r L).2.2 ≤ (L.length + maxD) * (stepCap + 1) := by
  refine contiguous_fvd_ind (P := P) (stepCap := stepCap) (maxD := maxD) _ ?_ ?_
  · intro S ql qr hlo hhi hle hit hSfn hSd hInvS
    simp only [scanSuffixStart, List.length_singleton]
    split_ifs with hd
    · dsimp only
      have hSall := (fvdInv_dist_le_iff hInvS b r).mp hd
      have hs1 := hInvS.2.2.1 b
      have : (1 + maxD) * (stepCap + 1) = (stepCap + 1) + maxD * (stepCap + 1) := by ring
      refine ⟨by omega, by omega,
        ⟨fun _ ↦ ⟨hlo, fun i h1 h2 ↦ hSall i (by omega) (by omega)⟩, fun _ ↦ rfl⟩,
        fun i h1 h2 ↦ hSall i (by omega) (by omega), fun h ↦ by omega,
        fun _ ↦ by omega, by omega⟩
    · dsimp only
      have hex : ∃ i : Fin n, S.lo ≤ i.val ∧ i.val ≤ S.hi ∧ r < dist (P i) b := by
        by_contra hno; push Not at hno; exact hd ((fvdInv_dist_le_iff hInvS b r).mpr hno)
      obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := descendLastGt_spec b r S S.lo S.hi hit hSfn hex
      have hs1 := hInvS.2.2.1 b
      have hm : S.depth * (stepCap + 1) ≤ maxD * (stepCap + 1) := Nat.mul_le_mul_right _ hSd
      have : (1 + maxD) * (stepCap + 1) = (stepCap + 1) + maxD * (stepCap + 1) := by ring
      refine ⟨by omega, by omega, ⟨by simp, fun ⟨h1, _⟩ ↦ by omega⟩,
        fun i h1 h2 ↦ hd3 i (by omega) (by omega),
        fun _ ↦ by simpa only [Nat.add_sub_cancel] using hd4, by simp, by omega⟩
  · intro S T tail ql qr hlo hle hit hrest hSfn hSd hInvS ihRes
    obtain ⟨hR1, hR2, hR3, hR4, hR5, hR6, hR7⟩ := ihRes
    simp only [List.length_cons] at hR6 hR7
    have hstep_cons : scanSuffixStart b r (S :: T :: tail) =
        if (scanSuffixStart b r (T :: tail)).2.1 then
          if dist b (S.val.eval b) ≤ r then
            (S.lo, true, (scanSuffixStart b r (T :: tail)).2.2 + (S.val.steps b + 1))
          else
            ((descendLastGt b r S).1 + 1, false,
              (scanSuffixStart b r (T :: tail)).2.2 + (S.val.steps b + 1) +
                (descendLastGt b r S).2)
        else
          ((scanSuffixStart b r (T :: tail)).1, false,
            (scanSuffixStart b r (T :: tail)).2.2) := rfl
    rw [hstep_cons]; simp only [List.length_cons]
    by_cases hallOk : (scanSuffixStart b r (T :: tail)).2.1 = true
    · simp only [hallOk, ↓reduceIte]
      obtain ⟨hk_eq, hRall⟩ := hR3.mp hallOk
      have hRs := hR6 hallOk
      split_ifs with hd
      · dsimp only
        have hSall := (fvdInv_dist_le_iff hInvS b r).mp hd
        have hs1 := hInvS.2.2.1 b
        have hmul1 : (tail.length + 1 + 1) * (stepCap + 1) =
            (tail.length + 1) * (stepCap + 1) + (stepCap + 1) := by ring
        have hmul2 : (tail.length + 1 + 1) * (stepCap + 1) ≤
            (tail.length + 1 + 1 + maxD) * (stepCap + 1) := Nat.mul_le_mul_right _ (by omega)
        refine ⟨by omega, by omega, ⟨fun _ ↦ ⟨hlo, fun i h1 h2 ↦ ?_⟩, fun _ ↦ rfl⟩,
          fun i h1 h2 ↦ ?_, fun h ↦ by omega, fun _ ↦ by omega, by omega⟩
        · by_cases hiS : i.val ≤ S.hi
          · exact hSall i (by omega) hiS
          · exact hRall i (by omega) h2
        · by_cases hiS : i.val ≤ S.hi
          · exact hSall i (by omega) hiS
          · exact hRall i (by omega) h2
      · dsimp only
        have hex : ∃ i : Fin n, S.lo ≤ i.val ∧ i.val ≤ S.hi ∧ r < dist (P i) b := by
          by_contra hno; push Not at hno; exact hd ((fvdInv_dist_le_iff hInvS b r).mpr hno)
        obtain ⟨hd1, hd2, hd3, hd4, hd5⟩ := descendLastGt_spec b r S S.lo S.hi hit hSfn hex
        have hs1 := hInvS.2.2.1 b
        have hm : S.depth * (stepCap + 1) ≤ maxD * (stepCap + 1) := Nat.mul_le_mul_right _ hSd
        have hmul : (tail.length + 1 + 1 + maxD) * (stepCap + 1) =
            (tail.length + 1) * (stepCap + 1) + (stepCap + 1) + maxD * (stepCap + 1) := by ring
        refine ⟨by omega, by omega, ⟨by simp, fun ⟨h1, _⟩ ↦ by omega⟩,
          fun i h1 h2 ↦ ?_, fun _ ↦ by simpa only [Nat.add_sub_cancel] using hd4,
          by simp, by omega⟩
        by_cases hiS : i.val ≤ S.hi
        · exact hd3 i (by omega) hiS
        · exact hRall i (by omega) h2
    · simp only [hallOk, Bool.false_eq_true, ↓reduceIte]
      have hnot_all : ¬ ((scanSuffixStart b r (T :: tail)).1 = ql ∧
          ∀ i : Fin n, ql ≤ i.val → i.val ≤ qr → dist (P i) b ≤ r) := by
        rintro ⟨hk, _⟩; omega
      have hk_gt : S.hi + 1 < (scanSuffixStart b r (T :: tail)).1 := by
        by_contra hle'; have hkeq : (scanSuffixStart b r (T :: tail)).1 = S.hi + 1 := by omega
        exact hallOk (hR3.mpr ⟨hkeq, fun i h1 h2 ↦ hR4 i (by omega) h2⟩)
      have : (tail.length + 1 + maxD) * (stepCap + 1) ≤
          (tail.length + 1 + 1 + maxD) * (stepCap + 1) := Nat.mul_le_mul_right _ (by omega)
      refine ⟨by omega, hR2, ⟨by simp, fun h ↦ absurd h hnot_all⟩,
        hR4, fun _ ↦ hR5 hk_gt, by simp, by omega⟩

private lemma descendSplit2_spec {n : ℕ} {P : Curve Point2 n} {stepCap : ℕ} (a b : Point2) :
    ∀ (S : SegTree (SearchDAG Point2)) (lo hi : ℕ) (accA accB best : ℝ),
      S.IsIntervalTree lo hi → S.ForallNodes (FvdInv P stepCap) →
      (0 ≤ accA) → (0 ≤ accB) →
      (descendSplit2 a b S accA accB best).1 ≤ best ∧
      (∀ s : ℕ, lo ≤ s → s < hi →
        (descendSplit2 a b S accA accB best).1 ≤
          max (max accA (fMax P a lo s)) (max accB (fMax P b (s + 1) hi))) ∧
      ((descendSplit2 a b S accA accB best).1 = best ∨ ∃ s : ℕ, lo ≤ s ∧ s < hi ∧
        (descendSplit2 a b S accA accB best).1 =
          max (max accA (fMax P a lo s)) (max accB (fMax P b (s + 1) hi))) ∧
      (descendSplit2 a b S accA accB best).2 ≤ S.depth * (2 * stepCap + 2) := by
  intro S
  induction S with
  | leaf k v =>
    intro lo hi accA accB best hit _ _ _
    obtain ⟨h1, h2⟩ := hit; subst h1; subst h2
    exact ⟨le_rfl, fun _ h1 h2 ↦ by omega, Or.inl rfl, by simp [descendSplit2]⟩
  | node lo' hi' v l rt ihl ihr =>
    intro lo hi accA accB best hit hfn haccA haccB
    obtain ⟨h1, h2, hlt, mid, hm1, hm2, hl, hrt⟩ := hit; subst h1; subst h2
    obtain ⟨hIv, hfnL, hfnR⟩ := hfn
    have hInvL : FvdInv P stepCap lo' mid l.val := by
      cases l with
      | leaf _ _ => obtain ⟨ha, hb⟩ := hl; subst ha; subst hb; exact hfnL
      | node _ _ _ _ _ => obtain ⟨ha, hb, _⟩ := hl; subst ha; subst hb; exact hfnL.1
    have hInvR : FvdInv P stepCap (mid + 1) hi' rt.val := by
      cases rt with
      | leaf _ _ => obtain ⟨ha, hb⟩ := hrt; subst ha; subst hb; exact hfnR
      | node _ _ _ _ _ => obtain ⟨ha, hb, _⟩ := hrt; subst ha; subst hb; exact hfnR.1
    have hfA_eq : dist a (l.val.eval a) = fMax P a lo' mid := fvdInv_eval_eq_fMax hInvL a
    have hfB_eq : dist b (rt.val.eval b) = fMax P b (mid + 1) hi' := fvdInv_eval_eq_fMax hInvR b
    simp only [descendSplit2, SegTree.depth_node]
    set candA := max accA (dist a (l.val.eval a))
    set candB := max accB (dist b (rt.val.eval b))
    set best' := min best (max candA candB)
    have hstep1 : l.val.steps a + rt.val.steps b + 2 ≤ 2 * stepCap + 2 := by
      have h1 := hInvL.2.2.1 a; have h2 := hInvR.2.2.1 b; omega
    split_ifs with hAB
    · obtain ⟨hR1, hR2, hR3, hR4⟩ := ihr (mid + 1) hi' candA accB best' hrt hfnR
        (le_trans haccA (le_max_left _ _)) haccB
      refine ⟨hR1.trans (min_le_left _ _), fun s hs1 hs2 ↦ ?_, ?_, ?_⟩
      · rcases lt_trichotomy s mid with hlt' | rfl | hgt'
        · have hmid_le : max candA candB ≤ max (max accA (fMax P a lo' s))
              (max accB (fMax P b (s + 1) hi')) := by
            rw [max_eq_right hAB]
            have h2 : candB ≤ max accB (fMax P b (s + 1) hi') := by
              dsimp only [candB]; rw [hfB_eq]
              exact max_le_max_left accB (fMax_mono P b (by omega) (by omega) le_rfl)
            exact h2.trans (le_max_right _ _)
          exact (hR1.trans (min_le_right _ _)).trans hmid_le
        · rw [← hfA_eq, ← hfB_eq]; exact hR1.trans (min_le_right _ _)
        · have hstep := hR2 s (by omega) hs2
          have heqA : max candA (fMax P a (mid + 1) s) = max accA (fMax P a lo' s) := by
            dsimp only [candA]; rw [hfA_eq, max_assoc, fMax_split P a hm1 hgt']
          exact heqA ▸ hstep
      · rcases hR3 with hrb | ⟨s, hs1, hs2, hseq⟩
        · rcases min_choice best (max candA candB) with hmin | hmin
          · exact Or.inl (hrb.trans hmin)
          · right; refine ⟨mid, hm1, hm2, ?_⟩
            rw [hrb]; dsimp only [best']; rw [hmin]; dsimp only [candA, candB]; rw [hfA_eq, hfB_eq]
        · right; refine ⟨s, by omega, hs2, ?_⟩
          have heqA : max candA (fMax P a (mid + 1) s) = max accA (fMax P a lo' s) := by
            dsimp only [candA]; rw [hfA_eq, max_assoc, fMax_split P a hm1 (by omega)]
          exact heqA ▸ hseq
      · have hm : rt.depth * (2 * stepCap + 2) ≤ max l.depth rt.depth * (2 * stepCap + 2) :=
          Nat.mul_le_mul_right _ (le_max_right _ _)
        have : (max l.depth rt.depth + 1) * (2 * stepCap + 2) =
            max l.depth rt.depth * (2 * stepCap + 2) + (2 * stepCap + 2) := by ring
        omega
    · have hBA : candB < candA := lt_of_not_ge hAB
      obtain ⟨hL1, hL2, hL3, hL4⟩ := ihl lo' mid accA candB best' hl hfnL haccA
        (le_trans haccB (le_max_left _ _))
      refine ⟨hL1.trans (min_le_left _ _), fun s hs1 hs2 ↦ ?_, ?_, ?_⟩
      · rcases lt_trichotomy s mid with hlt' | rfl | hgt'
        · have hstep := hL2 s hs1 hlt'
          have heqB : max candB (fMax P b (s + 1) mid) = max accB (fMax P b (s + 1) hi') := by
            dsimp only [candB]; rw [hfB_eq, max_assoc, max_comm (fMax P b (mid + 1) hi'),
              fMax_split P b (by omega) hm2]
          exact heqB ▸ hstep
        · rw [← hfA_eq, ← hfB_eq]; exact hL1.trans (min_le_right _ _)
        · have hmid_le : max candA candB ≤ max (max accA (fMax P a lo' s))
              (max accB (fMax P b (s + 1) hi')) := by
            rw [max_eq_left hBA.le]
            have h2 : candA ≤ max accA (fMax P a lo' s) := by
              dsimp only [candA]; rw [hfA_eq]
              exact max_le_max_left accA (fMax_mono P a hm1 le_rfl hgt'.le)
            exact h2.trans (le_max_left _ _)
          exact (hL1.trans (min_le_right _ _)).trans hmid_le
      · rcases hL3 with hlb | ⟨s, hs1, hs2, hseq⟩
        · rcases min_choice best (max candA candB) with hmin | hmin
          · exact Or.inl (hlb.trans hmin)
          · right; refine ⟨mid, hm1, hm2, ?_⟩
            rw [hlb]; dsimp only [best']; rw [hmin]; dsimp only [candA, candB]; rw [hfA_eq, hfB_eq]
        · right; refine ⟨s, hs1, by omega, ?_⟩
          have heqB : max candB (fMax P b (s + 1) mid) = max accB (fMax P b (s + 1) hi') := by
            dsimp only [candB]; rw [hfB_eq, max_assoc, max_comm (fMax P b (mid + 1) hi'),
              fMax_split P b (by omega) hm2]
          exact heqB ▸ hseq
      · have hm : l.depth * (2 * stepCap + 2) ≤ max l.depth rt.depth * (2 * stepCap + 2) :=
          Nat.mul_le_mul_right _ (le_max_left _ _)
        have : (max l.depth rt.depth + 1) * (2 * stepCap + 2) =
            max l.depth rt.depth * (2 * stepCap + 2) + (2 * stepCap + 2) := by ring
        omega

private def EvalCanonInv {n : ℕ} (P : Curve Point2 n) (stepCap maxD : ℕ) (a b : Point2)
    (qr : ℕ) : ℕ → List (SegTree (SearchDAG Point2) × ℝ × ℝ) → Prop
  | _, [] => False
  | lo, [(S, da, sB)] =>
      S.lo = lo ∧ S.hi = qr ∧ S.lo ≤ S.hi ∧ S.IsIntervalTree S.lo S.hi ∧
      S.ForallNodes (FvdInv P stepCap) ∧ S.depth ≤ maxD ∧
      da = fMax P a S.lo S.hi ∧ sB = 0
  | lo, (S, da, sB) :: T :: rest =>
      S.lo = lo ∧ S.lo ≤ S.hi ∧ S.hi < qr ∧ S.IsIntervalTree S.lo S.hi ∧
      S.ForallNodes (FvdInv P stepCap) ∧ S.depth ≤ maxD ∧
      da = fMax P a S.lo S.hi ∧ sB = fMax P b (S.hi + 1) qr ∧
      EvalCanonInv P stepCap maxD a b qr (S.hi + 1) (T :: rest)

private lemma evalCanon2_spec {n : ℕ} {P : Curve Point2 n} {stepCap maxD : ℕ} (a b : Point2) :
    ∀ (L : List (SegTree (SearchDAG Point2))) (ql qr : ℕ),
      SegTree.Contiguous ql qr L →
      (∀ S ∈ L, S.ForallNodes (FvdInv P stepCap) ∧ S.depth ≤ maxD) →
      EvalCanonInv P stepCap maxD a b qr ql (evalCanon2 a b L).1 ∧
      (evalCanon2 a b L).2.1 = fMax P b ql qr ∧
      (evalCanon2 a b L).2.2 ≤ L.length * (2 * stepCap + 2) := by
  refine contiguous_fvd_ind (P := P) (stepCap := stepCap) (maxD := maxD) _ ?_ ?_
  · intro S ql qr hlo hhi hle hit hSfn hSd hInvS
    simp only [evalCanon2, List.length_singleton, one_mul, add_zero]
    have hda := fvdInv_eval_eq_fMax hInvS a
    have hdb := fvdInv_eval_eq_fMax hInvS b
    have hdb_nn : 0 ≤ fMax P b S.lo S.hi := fMax_nonneg P b S.lo S.hi
    have hmax0 : max (dist b (S.val.eval b)) 0 = fMax P b ql qr := by
      rw [hdb, max_eq_left hdb_nn]; subst hlo; subst hhi; rfl
    refine ⟨⟨hlo, hhi, hle, hit, hSfn, hSd, hda, rfl⟩, hmax0, ?_⟩
    have h1 := hInvS.2.2.1 a; have h2 := hInvS.2.2.1 b; omega
  · intro S T tail ql qr hlo hle hit hrest hSfn hSd hInvS ihRes
    obtain ⟨hR1, hR2, hR3⟩ := ihRes
    simp only [List.length_cons] at hR3
    have hstep_cons : evalCanon2 a b (S :: T :: tail) =
        ((S, dist a (S.val.eval a), (evalCanon2 a b (T :: tail)).2.1) ::
          (evalCanon2 a b (T :: tail)).1,
          max (dist b (S.val.eval b)) (evalCanon2 a b (T :: tail)).2.1,
          S.val.steps a + S.val.steps b + 2 + (evalCanon2 a b (T :: tail)).2.2) := rfl
    rw [hstep_cons]; dsimp only
    have hhi_lt : S.hi < qr := by have := SegTree.contiguous_le hrest; omega
    have hda := fvdInv_eval_eq_fMax hInvS a
    have hdb := fvdInv_eval_eq_fMax hInvS b
    cases hE : (evalCanon2 a b (T :: tail)).1 with
    | nil => rw [hE] at hR1; exact False.elim hR1
    | cons e0 etail =>
      rw [hE] at hR1
      refine ⟨⟨hlo, hle, hhi_lt, hit, hSfn, hSd, hda, hR2, hR1⟩, ?_, ?_⟩
      · rw [hdb, hR2]; subst hlo; exact fMax_split P b hle hhi_lt
      · simp only [List.length_cons]
        have h1 := hInvS.2.2.1 a; have h2 := hInvS.2.2.1 b
        have : (tail.length + 1 + 1) * (2 * stepCap + 2) =
            (2 * stepCap + 2) + (tail.length + 1) * (2 * stepCap + 2) := by ring
        omega

private lemma scanSplit2_spec {n : ℕ} {P : Curve Point2 n} {stepCap maxD : ℕ} (a b : Point2)
    (ql qr : ℕ) (hqlr : ql < qr) :
    ∀ (E : List (SegTree (SearchDAG Point2) × ℝ × ℝ)) (cur : ℕ) (accA : ℝ) (best : Option ℝ),
      ql ≤ cur → cur ≤ qr →
      (cur = ql → accA = 0 ∧ best = none) →
      (ql < cur → accA = fMax P a ql (cur - 1) ∧
        ∃ bv, best = some bv ∧
          (∀ s : ℕ, ql ≤ s → s < cur →
            bv ≤ max (fMax P a ql s) (fMax P b (s + 1) qr)) ∧
          (∃ s : ℕ, ql ≤ s ∧ s < cur ∧
            bv = max (fMax P a ql s) (fMax P b (s + 1) qr))) →
      EvalCanonInv P stepCap maxD a b qr cur E →
      (∀ s : ℕ, ql ≤ s → s < qr →
        (scanSplit2 a b E accA best).1 ≤ max (fMax P a ql s) (fMax P b (s + 1) qr)) ∧
      (∃ s : ℕ, ql ≤ s ∧ s < qr ∧
        (scanSplit2 a b E accA best).1 = max (fMax P a ql s) (fMax P b (s + 1) qr)) ∧
      (scanSplit2 a b E accA best).2 ≤ (maxD + 1) * (2 * stepCap + 2) := by
  intro E
  induction E with
  | nil => intro _ _ _ _ _ _ _ h; exact False.elim h
  | cons entry rest ih =>
    rcases entry with ⟨S, da, sB⟩
    intro cur accA best hqlc hcq h0 hpos hinv
    have hacc_nn : 0 ≤ accA := by
      rcases eq_or_lt_of_le hqlc with rfl | hlt
      · rw [(h0 rfl).1]
      · rw [(hpos hlt).1]; exact fMax_nonneg P a ql (cur - 1)
    have hacc_fMax : ∀ s, cur ≤ s → s < qr →
        max accA (fMax P a cur s) = fMax P a ql s := by
      intro s hs1 hs2
      rcases eq_or_lt_of_le hqlc with rfl | hlt
      · rw [(h0 rfl).1, max_eq_right (fMax_nonneg P a ql s)]
      · rw [(hpos hlt).1]
        have h1 := fMax_split P a (x := ql) (m := cur - 1) (y := s) (by omega) (by omega)
        have hsub : cur - 1 + 1 = cur := by omega
        rwa [hsub] at h1
    cases rest with
    | nil =>
      obtain ⟨hlo, hhi, hle, hit, hfn, hSd, hda, hsB⟩ := hinv
      simp only [scanSplit2]
      cases hbest : best with
      | none =>
        have hcq_eq : cur = ql := by
          by_contra hne; obtain ⟨bv, hbv, _⟩ := (hpos (by omega)).2; rw [hbest] at hbv; simp at hbv
        subst hcq_eq
        have hacc0 : accA = 0 := (h0 rfl).1
        cases hS : S with
        | leaf k v =>
          rw [hS] at hlo hhi; simp [SegTree.lo_leaf, SegTree.hi_leaf] at hlo hhi; omega
        | node lo' hi' v l rt =>
          rw [hS] at hlo hhi hle hit hfn hSd
          simp only [SegTree.lo_node, SegTree.hi_node] at hlo hhi hit
          obtain ⟨_, _, hlt', mid, hm1, hm2, hl, hrt⟩ := hit
          subst hlo; subst hhi
          have hInvL : FvdInv P stepCap lo' mid l.val := by
            cases l with
            | leaf _ _ => obtain ⟨ha, hb⟩ := hl; subst ha; subst hb; exact hfn.2.1
            | node _ _ _ _ _ => obtain ⟨ha, hb, _⟩ := hl; subst ha; subst hb; exact hfn.2.1.1
          have hInvR : FvdInv P stepCap (mid + 1) hi' rt.val := by
            cases rt with
            | leaf _ _ => obtain ⟨ha, hb⟩ := hrt; subst ha; subst hb; exact hfn.2.2
            | node _ _ _ _ _ => obtain ⟨ha, hb, _⟩ := hrt; subst ha; subst hb; exact hfn.2.2.1
          have hfA_eq := fvdInv_eval_eq_fMax hInvL a
          have hfB_eq := fvdInv_eval_eq_fMax hInvR b
          set b0 := max (max accA (dist a (l.val.eval a))) (dist b (rt.val.eval b))
          obtain ⟨hd1, hd2, hd3, hd4⟩ :=
            descendSplit2_spec a b (.node lo' hi' v l rt) lo' hi' accA 0
            b0 ⟨rfl, rfl, hlt', mid, hm1, hm2, hl, hrt⟩ hfn hacc_nn le_rfl
          have hnode_val : (SegTree.node lo' hi' v l rt).val = v := rfl
          simp only [SegTree.lo_node, SegTree.hi_node, hnode_val]
          refine ⟨fun s hs1 hs2 ↦ ?_, ?_, ?_⟩
          · have hst := hd2 s hs1 hs2
            rw [hacc_fMax s hs1 hs2, max_eq_right (fMax_nonneg P b (s + 1) hi')] at hst
            exact hst
          · rcases hd3 with hdb0 | ⟨s, hs1, hs2, hseq⟩
            · refine ⟨mid, hm1, hm2, ?_⟩
              rw [hdb0]; dsimp only [b0]
              rw [hacc0, hfA_eq, hfB_eq, max_eq_right (fMax_nonneg P a lo' mid)]
            · refine ⟨s, hs1, hs2, ?_⟩
              rwa [hacc_fMax s hs1 hs2, max_eq_right (fMax_nonneg P b (s + 1) hi')] at hseq
          · dsimp only [b0] at hd4
            have h1 := hInvL.2.2.1 a; have h2 := hInvR.2.2.1 b
            have hm : (SegTree.node lo' hi' v l rt).depth * (2 * stepCap + 2) ≤
                maxD * (2 * stepCap + 2) := Nat.mul_le_mul_right _ hSd
            have : (maxD + 1) * (2 * stepCap + 2) =
                (2 * stepCap + 2) + maxD * (2 * stepCap + 2) := by ring
            omega
      | some bv =>
        have hlt_cur : ql < cur := by
          by_contra hle'; have hEq : cur = ql := by omega
          have := (h0 hEq).2; rw [hbest] at this; simp at this
        obtain ⟨hacc_eq, bv', hbv_eq, hbv_le, hbv_ex⟩ := hpos hlt_cur
        rw [hbest] at hbv_eq; simp only [Option.some.injEq] at hbv_eq; subst hbv_eq
        obtain ⟨hd1, hd2, hd3, hd4⟩ := descendSplit2_spec a b S cur qr accA 0 bv
          (hlo ▸ hhi ▸ hit) hfn hacc_nn le_rfl
        refine ⟨fun s hs1 hs2 ↦ ?_, ?_, ?_⟩
        · by_cases hsc : s < cur
          · exact hd1.trans (hbv_le s hs1 hsc)
          · have hst := hd2 s (by omega) hs2
            rw [hacc_fMax s (by omega) hs2, max_eq_right (fMax_nonneg P b (s + 1) qr)] at hst
            exact hst
        · rcases hd3 with hdbv | ⟨s, hs1, hs2, hseq⟩
          · obtain ⟨s, hs1, hs2, hs_eq⟩ := hbv_ex
            exact ⟨s, hs1, by omega, hdbv.trans hs_eq⟩
          · refine ⟨s, by omega, hs2, ?_⟩
            rwa [hacc_fMax s hs1 hs2, max_eq_right (fMax_nonneg P b (s + 1) qr)] at hseq
        · dsimp only
          have hm : S.depth * (2 * stepCap + 2) ≤ maxD * (2 * stepCap + 2) :=
            Nat.mul_le_mul_right _ hSd
          have : maxD * (2 * stepCap + 2) ≤ (maxD + 1) * (2 * stepCap + 2) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
    | cons entry2 tail =>
      obtain ⟨hlo, hle, hhi_lt, hit, hfn, hSd, hda, hsB, hrest⟩ := hinv
      simp only [scanSplit2]
      have hprefA_eq : max accA da = fMax P a ql S.hi := by
        rw [hda, hlo]; exact hacc_fMax S.hi (by omega) hhi_lt
      set prefA := max accA da
      set bdry := max prefA sB
      set best' := match best with | some v => min v bdry | none => bdry
      have hbest'_le_bdry : best' ≤ bdry := by
        cases best <;> simp [best']
      have hbest'_prev : ∀ s : ℕ, ql ≤ s → s < cur →
          best' ≤ max (fMax P a ql s) (fMax P b (s + 1) qr) := by
        intro s hs1 hs2
        have hlt_cur : ql < cur := by omega
        obtain ⟨_, bv, hbv_eq, hbv_le, _⟩ := hpos hlt_cur
        simp only [best', hbv_eq]
        exact (min_le_left _ _).trans (hbv_le s hs1 hs2)
      have hbest'_ex : ∃ s : ℕ, ql ≤ s ∧ s ≤ S.hi ∧
          best' = max (fMax P a ql s) (fMax P b (s + 1) qr) := by
        cases hbest : best with
        | none =>
          refine ⟨S.hi, by omega, le_rfl, ?_⟩
          simp only [best', hbest, bdry, prefA, hprefA_eq, hsB]
        | some bv =>
          have hlt_cur : ql < cur := by
            by_contra hle'; have hEq : cur = ql := by omega
            have := (h0 hEq).2; rw [hbest] at this; simp at this
          obtain ⟨_, bv', hbv_eq, _, s₀, hs01, hs02, hs0_eq⟩ := hpos hlt_cur
          rw [hbest] at hbv_eq; simp only [Option.some.injEq] at hbv_eq; subst hbv_eq
          simp only [best', hbest]
          rcases min_choice bv bdry with hmin | hmin
          · exact ⟨s₀, hs01, by omega, hmin.trans hs0_eq⟩
          · exact ⟨S.hi, by omega, le_rfl, by
              rw [hmin]; change max prefA sB = _; rw [hprefA_eq, hsB]⟩
      split_ifs with hAB
      · refine ih (S.hi + 1) prefA (some best') (by omega) (by omega) (fun h ↦ by omega) ?_ hrest
        intro _
        have hsub : S.hi + 1 - 1 = S.hi := by omega
        refine ⟨by rw [hsub]; exact hprefA_eq, best', rfl, fun s hs1 hs2 ↦ ?_, ?_⟩
        · by_cases hsc : s < cur
          · exact hbest'_prev s hs1 hsc
          · have hbdry_eq : bdry = sB := max_eq_right hAB
            have hle_b : sB ≤ fMax P b (s + 1) qr := by
              rw [hsB]; exact fMax_mono P b (by omega) (by omega) le_rfl
            exact hbest'_le_bdry.trans (hbdry_eq ▸ hle_b.trans (le_max_right _ _))
        · obtain ⟨s₀, hs01, hs02, hs0_eq⟩ := hbest'_ex
          exact ⟨s₀, hs01, by omega, hs0_eq⟩
      · have hBA : sB < prefA := lt_of_not_ge hAB
        have hsB_nn : 0 ≤ sB := hsB ▸ fMax_nonneg P b (S.hi + 1) qr
        obtain ⟨hd1, hd2, hd3, hd4⟩ :=
          descendSplit2_spec a b S S.lo S.hi accA sB best' hit hfn hacc_nn hsB_nn
        refine ⟨fun s hs1 hs2 ↦ ?_, ?_, ?_⟩
        · by_cases hsc : s < cur
          · exact hd1.trans (hbest'_prev s hs1 hsc)
          · by_cases hshi : s < S.hi
            · have hst := hd2 s (by omega) hshi
              have hA : max accA (fMax P a S.lo s) = fMax P a ql s := by
                rw [hlo]; exact hacc_fMax s (by omega) hs2
              have hB : max sB (fMax P b (s + 1) S.hi) = fMax P b (s + 1) qr := by
                rw [hsB, max_comm]; exact fMax_split P b (by omega) hhi_lt
              rwa [hA, hB] at hst
            · have hbdry_eq : bdry = prefA := max_eq_left hBA.le
              have hle_a : prefA ≤ fMax P a ql s := by
                rw [hprefA_eq]; exact fMax_mono P a (by omega) le_rfl (by omega)
              exact (hd1.trans hbest'_le_bdry).trans (hbdry_eq ▸ hle_a.trans (le_max_left _ _))
        · rcases hd3 with hdb | ⟨s, hs1, hs2, hseq⟩
          · obtain ⟨s₀, hs01, hs02, hs0_eq⟩ := hbest'_ex
            exact ⟨s₀, hs01, by omega, hdb.trans hs0_eq⟩
          · refine ⟨s, by omega, by omega, ?_⟩
            have hA : max accA (fMax P a S.lo s) = fMax P a ql s := by
              rw [hlo]; exact hacc_fMax s (by omega) (by omega)
            have hB : max sB (fMax P b (s + 1) S.hi) = fMax P b (s + 1) qr := by
              rw [hsB, max_comm]; exact fMax_split P b (by omega) hhi_lt
            rwa [hA, hB] at hseq
        · have hm : S.depth * (2 * stepCap + 2) ≤ maxD * (2 * stepCap + 2) :=
            Nat.mul_le_mul_right _ hSd
          have : maxD * (2 * stepCap + 2) ≤ (maxD + 1) * (2 * stepCap + 2) :=
            Nat.mul_le_mul_right _ (by omega)
          omega

/-- Construction of `\Tfvd` (`FvdTree`) in `O(n log n)` space, supporting `O(log² n)` subcurve
`d_max`, `prefixLen`, `suffixStart`, and exact `k = 2` split-index descent. -/
theorem exists_fvdTree {n : ℕ} (hn : 1 ≤ n) (P : Curve Point2 n) :
    ∃ T : FvdTree P,
      T.space ≤ 310 * (Nat.log 2 n + 2) * n ∧
      (∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (q : Point2),
        let sub := subcurve P ql qr hqlr hqr
        (T.queryMax ql qr q).1 = dMax sub (by omega) q ∧
        (T.queryMax ql qr q).2 ≤ 60 * (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2)) ∧
      (∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a : Point2) (r : ℝ),
        let sub := subcurve P ql qr hqlr hqr
        (T.queryPrefixLen ql qr a r).1 = prefixLen sub a r ∧
        (T.queryPrefixLen ql qr a r).2 ≤ 90 * (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2)) ∧
      (∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (b : Point2) (r : ℝ),
        let sub := subcurve P ql qr hqlr hqr
        (T.querySuffixStart ql qr b r).1 = suffixStart sub b r ∧
        (T.querySuffixStart ql qr b r).2 ≤ 90 * (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2)) ∧
      (∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (a b : Point2),
        (T.queryFrechet2 ql qr hqr a b).1 =
          (if hlt : ql < qr then
            (Finset.Ico ql qr).inf' (Finset.nonempty_Ico.mpr hlt) fun s ↦
              max (fMax P a ql s) (fMax P b (s + 1) qr)
          else max (dist (P ⟨ql, by omega⟩) a) (dist (P ⟨ql, by omega⟩) b)) ∧
        (T.queryFrechet2 ql qr hqr a b).2 ≤
          200 * (Nat.log 2 n + 2) * (Nat.log 2 (2 * n + 4) + 2)) := by
  classical
  let subIdx (a b : ℕ) : Finset (Fin n) := Finset.univ.filter fun i ↦ a ≤ i.val ∧ i.val ≤ b
  have hsubIdx_ne : ∀ a b, a ≤ b → b < n → (subIdx a b).Nonempty := fun a b hab hbn ↦
    ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hab⟩⟩
  have hsubIdx_card : ∀ a b, a ≤ b → (subIdx a b).card ≤ b - a + 1 := by
    intro a b hab
    have hcard := Finset.card_le_card_of_injOn (s := subIdx a b) (t := Finset.Icc a b) Fin.val
      (fun i hi ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
    rw [Nat.card_Icc] at hcard; omega
  let subPts (a b : ℕ) : Finset Point2 := (subIdx a b).image P
  have hsubPts_ne : ∀ a b, a ≤ b → b < n → (subPts a b).Nonempty := fun a b hab hbn ↦
    (hsubIdx_ne a b hab hbn).image P
  let dummyDAG : SearchDAG Point2 :=
    { numNodes := 1, nodes := fun _ ↦ .leaf 0, root := ⟨0, Nat.one_pos⟩,
      acyclic := fun _ ↦ trivial, cosθ := 1, sinθ := 0, unit_rot := by norm_num }
  let mkNode (a b : ℕ) : SearchDAG Point2 :=
    if h : a ≤ b ∧ b < n then
      Classical.choose (exists_farthestVoronoiPointLocation (subPts a b) (hsubPts_ne a b h.1 h.2))
    else dummyDAG
  let tree := SegTree.build 0 (n - 1) mkNode
  have htree_it : tree.IsIntervalTree 0 (n - 1) :=
    SegTree.build_isIntervalTree mkNode (n - 1) 0 (n - 1) le_rfl (Nat.zero_le _)
  have htree_depth : tree.depth ≤ Nat.log 2 n + 1 := by
    have := SegTree.build_depth_le mkNode (Nat.zero_le (n - 1))
    rwa [Nat.sub_zero, Nat.sub_add_cancel hn] at this
  let stepCap : ℕ := 21 * (Nat.log 2 (2 * n + 4) + 1) + 12
  have hstepCap_le : stepCap + 1 ≤ 25 * (Nat.log 2 (2 * n + 4) + 2) := by
    dsimp only [stepCap]; omega
  have hmk_inv : ∀ a b, a ≤ b → b < n →
      (mkNode a b).numNodes ≤ 304 * (b - a + 1) + 2 ∧ FvdInv P stepCap a b (mkNode a b) := by
    intro a b hab hbn
    have hcond : a ≤ b ∧ b < n := ⟨hab, hbn⟩
    dsimp only [mkNode]; simp only [hcond]
    have hs := Classical.choose_spec
      (exists_farthestVoronoiPointLocation (subPts a b) (hsubPts_ne a b hab hbn))
    have hcard : (subPts a b).card ≤ b - a + 1 := Finset.card_image_le.trans (hsubIdx_card a b hab)
    have hcard_n : (subPts a b).card ≤ n := hcard.trans (by omega)
    refine ⟨hs.1.trans (by omega), hab, hbn, fun q ↦ (hs.2.1 q).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left 21 (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)) 12),
      fun q ↦ ?_⟩
    obtain ⟨heval, hmax⟩ := hs.2.2 q
    obtain ⟨i₀, hi₀, hi₀eq⟩ := Finset.mem_image.mp heval
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hi₀
    exact ⟨⟨i₀, h1, h2, hi₀eq.symm⟩, fun i hi1 hi2 ↦
      hmax (P i) (Finset.mem_image_of_mem P (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, hi2⟩))⟩
  have htree_fn : tree.ForallNodes (FvdInv P stepCap) :=
    SegTree.build_forallNodes mkNode (FvdInv P stepCap) (n - 1) 0 (n - 1) le_rfl (Nat.zero_le _)
      fun a b _ hab hbn ↦ (hmk_inv a b hab (by omega)).2
  let T : FvdTree P := ⟨tree⟩
  refine ⟨T, ?_, ?_, ?_, ?_, ?_⟩
  · have hw : ∀ a b, a ≤ b →
        (mkNode a b).numNodes ≤ 304 * (∑ _i ∈ Finset.Icc a b, (1 : ℕ)) + 2 := by
      intro a b hab
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
      have heq : b + 1 - a = b - a + 1 := by omega
      rw [heq]
      by_cases hbn : b < n
      · exact (hmk_inv a b hab hbn).1
      · have hnot : ¬ (a ≤ b ∧ b < n) := fun h ↦ hbn h.2
        dsimp only [mkNode]; simp only [hnot, ↓reduceDIte]; dsimp only [dummyDAG]; omega
    have hsw := SegTree.build_sumWeight_le mkNode SearchDAG.numNodes (fun _ ↦ 1) 304 2 hw
      (Nat.zero_le (n - 1))
    rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one,
      Nat.sub_zero, Nat.sub_add_cancel hn] at hsw
    have hlen : n - 1 - 0 + 1 = n := by omega
    rw [hlen] at hsw
    have hmul : 304 * (tree.depth + 1) * n ≤ 304 * (Nat.log 2 n + 2) * n :=
      Nat.mul_le_mul_right n (Nat.mul_le_mul_left 304 (by omega))
    have h4n : 4 * n ≤ 6 * (Nat.log 2 n + 2) * n := by nlinarith
    have hsum : 304 * (Nat.log 2 n + 2) * n + 4 * n ≤ 310 * (Nat.log 2 n + 2) * n := by nlinarith
    dsimp only [FvdTree.space, T, tree] at hmul hsw ⊢
    exact hsw.trans (by omega)
  · -- `queryMax`
    intro ql qr hqlr hqr q
    have hrn := SegTree.rangeNodes_spec (FvdInv P stepCap) tree 0 (n - 1) ql qr htree_it htree_fn
    have hrn_len := SegTree.rangeNodes_length_le tree 0 (n - 1) ql qr htree_it
    have hfold : ∀ (L : List (SegTree (SearchDAG Point2))) (acc : ℝ × ℕ),
        (∀ S ∈ L, FvdInv P stepCap S.lo S.hi S.val) →
        let res := L.foldl (fun (a : ℝ × ℕ) S ↦
          (max a.1 (dist q (S.val.eval q)), a.2 + S.val.steps q + 1)) acc
        res.1 = L.foldl (fun a S ↦ max a (dist q (S.val.eval q))) acc.1 ∧
        acc.1 ≤ res.1 ∧
        (∀ S ∈ L, dist q (S.val.eval q) ≤ res.1) ∧
        (res.1 = acc.1 ∨ ∃ S ∈ L, res.1 = dist q (S.val.eval q)) ∧
        res.2 ≤ acc.2 + L.length * (stepCap + 1) := by
      intro L
      induction L with
      | nil => intro acc _; exact ⟨rfl, le_rfl, fun _ h ↦ by simp at h, Or.inl rfl, by simp⟩
      | cons S rest ih =>
        intro acc hL
        have hS := hL S (List.mem_cons_self ..)
        have hR := ih (max acc.1 (dist q (S.val.eval q)), acc.2 + S.val.steps q + 1)
          (fun S' hS' ↦ hL S' (List.mem_cons_of_mem S hS'))
        simp only [List.foldl_cons, List.length_cons] at hR ⊢
        refine ⟨hR.1, (le_max_left _ _).trans hR.2.1, fun S' hS' ↦ ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hS' with rfl | hmem
          · exact (le_max_right _ _).trans hR.2.1
          · exact hR.2.2.1 S' hmem
        · rcases hR.2.2.2.1 with heq | ⟨S', hS', heq⟩
          · rcases max_choice acc.1 (dist q (S.val.eval q)) with hm | hm
            · exact Or.inl (heq.trans hm)
            · exact Or.inr ⟨S, List.mem_cons_self .., heq.trans hm⟩
          · exact Or.inr ⟨S', List.mem_cons_of_mem S hS', heq⟩
        · have hs1 := hS.2.2.1 q
          have : (rest.length + 1) * (stepCap + 1) =
              (stepCap + 1) + rest.length * (stepCap + 1) := by ring
          omega
    have hf := hfold (tree.rangeNodes ql qr) (0, 0) fun S hS ↦ (hrn.2 S hS).2.1
    dsimp only [FvdTree.queryMax, T]
    constructor
    · rw [← fMax_eq_dMax_subcurve P q hqlr hqr]
      apply le_antisymm
      · rcases hf.2.2.2.1 with h0 | ⟨S, hS, heq⟩
        · rw [h0]; exact fMax_nonneg P q ql qr
        · rw [heq, fvdInv_eval_eq_fMax (hrn.2 S hS).2.1 q]
          exact fMax_mono P q (hrn.2 S hS).2.1.1 (hrn.2 S hS).2.2.1 (hrn.2 S hS).2.2.2
      · dsimp only [fMax]; simp only [hqlr, ↓reduceDIte]; rw [Finset.sup'_le_iff]
        intro i hi
        have hii := Finset.mem_Icc.mp hi
        have hin : i < n := by omega
        simp only [hin, ↓reduceDIte]
        obtain ⟨S, hS, hSlo, hShi⟩ := (hrn.1 i).mp ⟨Nat.zero_le _, by omega, hii.1, hii.2⟩
        have hle1 := (fvdInv_dist_le_iff (hrn.2 S hS).2.1 q _).mp le_rfl ⟨i, hin⟩ hSlo hShi
        exact hle1.trans (hf.2.2.1 S hS)
    · have h1 : (tree.rangeNodes ql qr).length ≤ 2 * (Nat.log 2 n + 2) := by omega
      have h2 := Nat.mul_le_mul h1 hstepCap_le
      nlinarith [hf.2.2.2.2]
  · -- `queryPrefixLen`
    intro ql qr hqlr hqr a r
    have hcont := SegTree.rangeNodes_contiguous tree 0 (n - 1) ql qr htree_it (Nat.zero_le _) hqlr
      (by omega)
    have hrn_len := SegTree.rangeNodes_length_le tree 0 (n - 1) ql qr htree_it
    obtain ⟨hsc1, hsc2, hsc3, hsc4, hsc5⟩ :=
      scanFirstGt_spec (maxD := tree.depth) a r (tree.rangeNodes ql qr) ql qr hcont
        (SegTree.rangeNodes_forall_sub (FvdInv P stepCap) tree ql qr htree_fn)
    dsimp only [FvdTree.queryPrefixLen, T]
    constructor
    · apply le_antisymm
      · rw [le_prefixLen_iff (subcurve P ql qr hqlr hqr) a r (by omega)]
        intro t ht
        exact hsc3 ⟨ql + t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      · by_contra hgt; push Not at hgt
        have hplen := prefixLen_le (subcurve P ql qr hqlr hqr) a r
        have hidx_le : (scanFirstGt a r qr (tree.rangeNodes ql qr)).1 ≤ qr := by omega
        obtain ⟨hi_lt, hdist_gt⟩ := hsc4 hidx_le
        have hle := dist_le_of_lt_prefixLen (subcurve P ql qr hqlr hqr) a r
          (t := ⟨(scanFirstGt a r qr (tree.rangeNodes ql qr)).1 - ql, by omega⟩) (by dsimp; omega)
        have hsub : subcurve P ql qr hqlr hqr
            ⟨(scanFirstGt a r qr (tree.rangeNodes ql qr)).1 - ql, by omega⟩ =
            P ⟨(scanFirstGt a r qr (tree.rangeNodes ql qr)).1, hi_lt⟩ := by
          simp only [subcurve_apply]; congr 1
          exact Fin.ext (show ql + ((scanFirstGt a r qr (tree.rangeNodes ql qr)).1 - ql) =
            (scanFirstGt a r qr (tree.rangeNodes ql qr)).1 by omega)
        rw [hsub] at hle; linarith
    · have h1 : (tree.rangeNodes ql qr).length + tree.depth ≤ 3 * (Nat.log 2 n + 2) := by omega
      have h2 := Nat.mul_le_mul h1 hstepCap_le
      nlinarith [hsc5]
  · -- `querySuffixStart`
    intro ql qr hqlr hqr b r
    have hcont := SegTree.rangeNodes_contiguous tree 0 (n - 1) ql qr htree_it (Nat.zero_le _) hqlr
      (by omega)
    have hrn_len := SegTree.rangeNodes_length_le tree 0 (n - 1) ql qr htree_it
    obtain ⟨hsc1, hsc2, _, hsc4, hsc5, _, hsc7⟩ :=
      scanSuffixStart_spec (maxD := tree.depth) b r (tree.rangeNodes ql qr) ql qr hcont
        (SegTree.rangeNodes_forall_sub (FvdInv P stepCap) tree ql qr htree_fn)
    dsimp only [FvdTree.querySuffixStart, T]
    constructor
    · apply le_antisymm
      · by_contra hgt; push Not at hgt
        have hql_lt : ql < (scanSuffixStart b r (tree.rangeNodes ql qr)).1 := by omega
        obtain ⟨hk_lt, hdist_gt⟩ := hsc5 hql_lt
        have hle := dist_le_of_suffixStart_le (subcurve P ql qr hqlr hqr) b r
          (t := ⟨(scanSuffixStart b r (tree.rangeNodes ql qr)).1 - 1 - ql, by omega⟩)
          (by dsimp; omega)
        have hsub : subcurve P ql qr hqlr hqr
            ⟨(scanSuffixStart b r (tree.rangeNodes ql qr)).1 - 1 - ql, by omega⟩ =
            P ⟨(scanSuffixStart b r (tree.rangeNodes ql qr)).1 - 1, hk_lt⟩ := by
          simp only [subcurve_apply]; congr 1
          exact Fin.ext
            (show ql + ((scanSuffixStart b r (tree.rangeNodes ql qr)).1 - 1 - ql) =
              (scanSuffixStart b r (tree.rangeNodes ql qr)).1 - 1 by omega)
        rw [hsub] at hle; linarith
      · rw [suffixStart_le_iff (subcurve P ql qr hqlr hqr) b r (by omega)]
        intro t ht
        exact hsc4 ⟨ql + t.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    · have h1 : (tree.rangeNodes ql qr).length + tree.depth ≤ 3 * (Nat.log 2 n + 2) := by omega
      have h2 := Nat.mul_le_mul h1 hstepCap_le
      nlinarith [hsc7]
  · -- `queryFrechet2`
    intro ql qr hqlr hqr a b
    dsimp only [FvdTree.queryFrechet2, T]
    by_cases hlt : ql < qr
    · simp only [hlt, ↓reduceIte, ↓reduceDIte]
      have hcont := SegTree.rangeNodes_contiguous tree 0 (n - 1) ql qr htree_it (Nat.zero_le _) hqlr
        (by omega)
      have hrn_len := SegTree.rangeNodes_length_le tree 0 (n - 1) ql qr htree_it
      obtain ⟨hev1, _, hev3⟩ :=
        evalCanon2_spec (maxD := tree.depth) a b (tree.rangeNodes ql qr) ql qr hcont
          (SegTree.rangeNodes_forall_sub (FvdInv P stepCap) tree ql qr htree_fn)
      obtain ⟨hsc1, hsc2, hsc3⟩ :=
        scanSplit2_spec a b ql qr hlt (evalCanon2 a b (tree.rangeNodes ql qr)).1 ql 0 none
          le_rfl hlt.le (fun _ ↦ ⟨rfl, rfl⟩) (fun h ↦ by omega) hev1
      constructor
      · apply le_antisymm
        · rw [Finset.le_inf'_iff]; intro s hs
          have hsi := Finset.mem_Ico.mp hs
          exact hsc1 s hsi.1 hsi.2
        · obtain ⟨s, hs1, hs2, hseq⟩ := hsc2
          rw [hseq]
          exact Finset.inf'_le (fun s ↦ max (fMax P a ql s) (fMax P b (s + 1) qr))
            (Finset.mem_Ico.mpr ⟨hs1, hs2⟩)
      · have hlen1 : (tree.rangeNodes ql qr).length + (tree.depth + 1) ≤ 3 * (Nat.log 2 n + 2) := by
          omega
        have hstep2 : 2 * stepCap + 2 ≤ 50 * (Nat.log 2 (2 * n + 4) + 2) := by omega
        have hmul := Nat.mul_le_mul hlen1 hstep2
        nlinarith [hev3, hsc3]
    · have hqln : ql < n := by omega
      simp only [hlt, hqln, ↓reduceIte, ↓reduceDIte]
      exact ⟨trivial, by nlinarith⟩

/-! ### Section 3: `VdTree` (`\Tvd`) Construction and Specification -/

private def VdInv {n : ℕ} (P : Curve Point2 n) (stepCap : ℕ)
    (a b : ℕ) (D : SearchDAG Point2) : Prop :=
  a ≤ b ∧ b < n ∧ (∀ q, D.steps q ≤ stepCap) ∧
  (∀ q, (∃ i : Fin n, a ≤ i.val ∧ i.val ≤ b ∧ D.eval q = P i) ∧
    (∀ i : Fin n, a ≤ i.val → i.val ≤ b → dist q (D.eval q) ≤ dist q (P i)))

/-- Construction of `\Tvd` (`VdTree`) in `O(n log n)` space supporting exact `O(log² n)` subcurve
`d_min(P[ql, qr], q)` queries. -/
theorem exists_vdTree {n : ℕ} (hn : 1 ≤ n) (P : Curve Point2 n) :
    ∃ T : VdTree P,
      T.space ≤ 465 * (Nat.log 2 n + 2) * n ∧
      (∀ (ql qr : ℕ) (hqlr : ql ≤ qr) (hqr : qr < n) (q : Point2),
        let sub := subcurve P ql qr hqlr hqr
        (T.queryMin ql qr q).1 = dMin sub (by omega) q ∧
        (T.queryMin ql qr q).2 ≤ 60 * (Nat.log 2 n + 2) * (Nat.log 2 (3 * n + 4) + 2)) := by
  classical
  let subIdx (a b : ℕ) : Finset (Fin n) := Finset.univ.filter fun i ↦ a ≤ i.val ∧ i.val ≤ b
  have hsubIdx_ne : ∀ a b, a ≤ b → b < n → (subIdx a b).Nonempty := fun a b hab hbn ↦
    ⟨⟨a, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hab⟩⟩
  have hsubIdx_card : ∀ a b, a ≤ b → (subIdx a b).card ≤ b - a + 1 := by
    intro a b hab
    have hcard := Finset.card_le_card_of_injOn (s := subIdx a b) (t := Finset.Icc a b) Fin.val
      (fun i hi ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
    rw [Nat.card_Icc] at hcard; omega
  let subPts (a b : ℕ) : Finset Point2 := (subIdx a b).image P
  have hsubPts_ne : ∀ a b, a ≤ b → b < n → (subPts a b).Nonempty := fun a b hab hbn ↦
    (hsubIdx_ne a b hab hbn).image P
  let dummyDAG : SearchDAG Point2 :=
    { numNodes := 1, nodes := fun _ ↦ .leaf 0, root := ⟨0, Nat.one_pos⟩,
      acyclic := fun _ ↦ trivial, cosθ := 1, sinθ := 0, unit_rot := by norm_num }
  let mkNode (a b : ℕ) : SearchDAG Point2 :=
    if h : a ≤ b ∧ b < n then
      Classical.choose (exists_voronoiPointLocation (subPts a b) (hsubPts_ne a b h.1 h.2))
    else dummyDAG
  let tree := SegTree.build 0 (n - 1) mkNode
  have htree_it : tree.IsIntervalTree 0 (n - 1) :=
    SegTree.build_isIntervalTree mkNode (n - 1) 0 (n - 1) le_rfl (Nat.zero_le _)
  have htree_depth : tree.depth ≤ Nat.log 2 n + 1 := by
    have := SegTree.build_depth_le mkNode (Nat.zero_le (n - 1))
    rwa [Nat.sub_zero, Nat.sub_add_cancel hn] at this
  let stepCap : ℕ := 21 * (Nat.log 2 (3 * n + 4) + 1) + 12
  have hstepCap_le : stepCap + 1 ≤ 25 * (Nat.log 2 (3 * n + 4) + 2) := by
    dsimp only [stepCap]; omega
  have hmk_inv : ∀ a b, a ≤ b → b < n →
      (mkNode a b).numNodes ≤ 456 * (b - a + 1) + 2 ∧ VdInv P stepCap a b (mkNode a b) := by
    intro a b hab hbn
    have hcond : a ≤ b ∧ b < n := ⟨hab, hbn⟩
    dsimp only [mkNode]; simp only [hcond]
    have hs := Classical.choose_spec
      (exists_voronoiPointLocation (subPts a b) (hsubPts_ne a b hab hbn))
    have hcard : (subPts a b).card ≤ b - a + 1 := Finset.card_image_le.trans (hsubIdx_card a b hab)
    have hcard_n : (subPts a b).card ≤ n := hcard.trans (by omega)
    refine ⟨hs.1.trans (by omega), hab, hbn, fun q ↦ (hs.2.1 q).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left 21 (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)) 12),
      fun q ↦ ?_⟩
    obtain ⟨heval, hmin⟩ := hs.2.2 q
    obtain ⟨i₀, hi₀, hi₀eq⟩ := Finset.mem_image.mp heval
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hi₀
    exact ⟨⟨i₀, h1, h2, hi₀eq.symm⟩, fun i hi1 hi2 ↦
      hmin (P i) (Finset.mem_image_of_mem P (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1, hi2⟩))⟩
  have htree_fn : tree.ForallNodes (VdInv P stepCap) :=
    SegTree.build_forallNodes mkNode (VdInv P stepCap) (n - 1) 0 (n - 1) le_rfl (Nat.zero_le _)
      fun a b _ hab hbn ↦ (hmk_inv a b hab (by omega)).2
  let T : VdTree P := ⟨tree⟩
  refine ⟨T, ?_, ?_⟩
  · have hw : ∀ a b, a ≤ b →
        (mkNode a b).numNodes ≤ 456 * (∑ _i ∈ Finset.Icc a b, (1 : ℕ)) + 2 := by
      intro a b hab
      rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
      have heq : b + 1 - a = b - a + 1 := by omega
      rw [heq]
      by_cases hbn : b < n
      · exact (hmk_inv a b hab hbn).1
      · have hnot : ¬ (a ≤ b ∧ b < n) := fun h ↦ hbn h.2
        dsimp only [mkNode]; simp only [hnot, ↓reduceDIte]; dsimp only [dummyDAG]; omega
    have hsw := SegTree.build_sumWeight_le mkNode SearchDAG.numNodes (fun _ ↦ 1) 456 2 hw
      (Nat.zero_le (n - 1))
    rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one,
      Nat.sub_zero, Nat.sub_add_cancel hn] at hsw
    have hlen : n - 1 - 0 + 1 = n := by omega
    rw [hlen] at hsw
    have hmul : 456 * (tree.depth + 1) * n ≤ 456 * (Nat.log 2 n + 2) * n :=
      Nat.mul_le_mul_right n (Nat.mul_le_mul_left 456 (by omega))
    have h4n : 4 * n ≤ 9 * (Nat.log 2 n + 2) * n := by nlinarith
    have hsum : 456 * (Nat.log 2 n + 2) * n + 4 * n ≤ 465 * (Nat.log 2 n + 2) * n := by nlinarith
    dsimp only [VdTree.space, T, tree] at hmul hsw ⊢
    exact hsw.trans (by omega)
  · intro ql qr hqlr hqr q
    have hrn := SegTree.rangeNodes_spec (VdInv P stepCap) tree 0 (n - 1) ql qr htree_it htree_fn
    have hrn_len := SegTree.rangeNodes_length_le tree 0 (n - 1) ql qr htree_it
    have hfold : ∀ (L : List (SegTree (SearchDAG Point2))) (acc : ℝ × ℕ),
        (∀ S ∈ L, VdInv P stepCap S.lo S.hi S.val) →
        let res := L.foldl (fun (a : ℝ × ℕ) S ↦
          (min a.1 (dist q (S.val.eval q)), a.2 + S.val.steps q + 1)) acc
        res.1 ≤ acc.1 ∧
        (∀ S ∈ L, res.1 ≤ dist q (S.val.eval q)) ∧
        (res.1 = acc.1 ∨ ∃ S ∈ L, res.1 = dist q (S.val.eval q)) ∧
        res.2 ≤ acc.2 + L.length * (stepCap + 1) := by
      intro L
      induction L with
      | nil => intro acc _; exact ⟨le_rfl, fun _ h ↦ by simp at h, Or.inl rfl, by simp⟩
      | cons S rest ih =>
        intro acc hL
        have hS := hL S (List.mem_cons_self ..)
        have hR := ih (min acc.1 (dist q (S.val.eval q)), acc.2 + S.val.steps q + 1)
          (fun S' hS' ↦ hL S' (List.mem_cons_of_mem S hS'))
        simp only [List.foldl_cons, List.length_cons] at hR ⊢
        refine ⟨hR.1.trans (min_le_left _ _), fun S' hS' ↦ ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hS' with rfl | hmem
          · exact hR.1.trans (min_le_right _ _)
          · exact hR.2.1 S' hmem
        · rcases hR.2.2.1 with heq | ⟨S', hS', heq⟩
          · rcases min_choice acc.1 (dist q (S.val.eval q)) with hm | hm
            · exact Or.inl (heq.trans hm)
            · exact Or.inr ⟨S, List.mem_cons_self .., heq.trans hm⟩
          · exact Or.inr ⟨S', List.mem_cons_of_mem S hS', heq⟩
        · have hs1 := hS.2.2.1 q
          have : (rest.length + 1) * (stepCap + 1) =
              (stepCap + 1) + rest.length * (stepCap + 1) := by ring
          omega
    dsimp only [VdTree.queryMin, T]
    cases hnodes : tree.rangeNodes ql qr with
    | nil =>
      exfalso
      obtain ⟨S, hS, _⟩ := (hrn.1 ql).mp ⟨Nat.zero_le _, by omega, le_rfl, hqlr⟩
      rw [hnodes] at hS; simp at hS
    | cons S0 rest =>
      have hS0_mem : S0 ∈ tree.rangeNodes ql qr := by rw [hnodes]; exact List.mem_cons_self ..
      have hS0 := (hrn.2 S0 hS0_mem).2.1
      have hf := hfold rest (dist q (S0.val.eval q), S0.val.steps q + 1) fun S hS ↦
        (hrn.2 S (by rw [hnodes]; exact List.mem_cons_of_mem S0 hS)).2.1
      constructor
      · apply le_antisymm
        · obtain ⟨t, ht_eq⟩ := exists_dist_eq_dMin (subcurve P ql qr hqlr hqr) (by omega) q
          rw [← ht_eq]
          obtain ⟨S, hS, hSlo, hShi⟩ := (hrn.1 (ql + t.val)).mp
            ⟨Nat.zero_le _, by omega, by omega, by omega⟩
          have hS_inv := (hrn.2 S hS).2.1
          have hle_S : dist q (S.val.eval q) ≤ dist (subcurve P ql qr hqlr hqr t) q := by
            rw [dist_comm (subcurve P ql qr hqlr hqr t) q]
            exact (hS_inv.2.2.2 q).2 ⟨ql + t.val, by omega⟩ hSlo hShi
          rw [hnodes] at hS
          rcases List.mem_cons.mp hS with rfl | hmem
          · exact hf.1.trans hle_S
          · exact (hf.2.1 S hmem).trans hle_S
        · have hmem_res : ∃ S ∈ tree.rangeNodes ql qr,
              (rest.foldl (fun (acc : ℝ × ℕ) S' ↦
                (min acc.1 (dist q (S'.val.eval q)), acc.2 + S'.val.steps q + 1))
                (dist q (S0.val.eval q), S0.val.steps q + 1)).1 = dist q (S.val.eval q) := by
            rcases hf.2.2.1 with heq | ⟨S, hS, heq⟩
            · exact ⟨S0, hS0_mem, heq⟩
            · exact ⟨S, by rw [hnodes]; exact List.mem_cons_of_mem S0 hS, heq⟩
          obtain ⟨S, hS, heq⟩ := hmem_res
          rw [heq]
          obtain ⟨⟨i₀, hi1, hi2, heval⟩, _⟩ := (hrn.2 S hS).2.1.2.2.2 q
          have hSlo := (hrn.2 S hS).2.2.1
          have hShi := (hrn.2 S hS).2.2.2
          let t : Fin (qr - ql + 1) := ⟨i₀.val - ql, by omega⟩
          have ht : subcurve P ql qr hqlr hqr t = P i₀ := by
            simp only [subcurve_apply, t]; congr 1; exact Fin.ext (show ql + (i₀.val - ql) =
              i₀.val by omega)
          rw [heval, dist_comm, ← ht]
          exact dMin_le (subcurve P ql qr hqlr hqr) (by omega) q t
      · have hlen_eq : rest.length + 1 = (tree.rangeNodes ql qr).length := by
          rw [hnodes, List.length_cons]
        have hlen_le : rest.length + 1 ≤ 2 * (Nat.log 2 n + 2) := by omega
        have hs0 := hS0.2.2.1 q
        have hmul := Nat.mul_le_mul hlen_le hstepCap_le
        have hstep_tot : S0.val.steps q + 1 + rest.length * (stepCap + 1) ≤
            (rest.length + 1) * (stepCap + 1) := by
          have : (rest.length + 1) * (stepCap + 1) =
              (stepCap + 1) + rest.length * (stepCap + 1) := by ring
          omega
        nlinarith [hf.2.2.2]

end Papers.arxiv_2404_04065
