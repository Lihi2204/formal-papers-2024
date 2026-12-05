module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02897.DoubleWedgeRedGeom
public import Papers.arxiv_2401_02897.OrthogonalPly

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Face-Boundary Parameterization and Crossing Pairing (Section 7.2)

This module proves **Theorem 7.3 (`thm_bowtie_blue_outliers`, `main.tex:982-984`)** of *Robust
Bichromatic Classification using Two Lines* (`arXiv:2401.02897`): given two point sets `B, R ⊂ ℝ²`
of size at most `n` in general position, `bowtieBlueOutliersM B R` computes a bowtie double wedge
containing no red points (`kR = 0`) and minimizing the number of blue outliers `kB` in
`O(n² log n)` time.

Following Section 7.2 (`main.tex:945-984`), we dualize `R` and `B`, build the two-layer arrangement
`A(R*)` and `A(R* ∪ B*)` in `O(n²)` time, and for each face `F` of `A(R*)` parameterize its
boundary `P` by `[0, |P|]`, collect all crossings of blue lines `B*_P` in `O(|P| + |B*_P|)` time
via `walkSubChainM`, map each blue line in `B*_P` to four pairwise-disjoint open rectangles in the
parameter space `[0, |P|]²`, and find a maximum-ply point in `O(|B*_P| log |B*_P|)` time via
`orthoPly2DSweepM` (`lem_maximum_ply 4`).

## Main definitions

- `segParam`, `facePoint`, `facePointArr`: linear edge parameterization and `O(1)` boundary lookup.
- `blueLineRegion`: the 4-rectangle open `OrthoRegion` for a blue line crossing `∂F` at `(t₁, t₂)`.
- `collectFaceCrossingsM`, `pairSortedCrossingsM`, `solveFaceBlueM`, `bowtieBlueOutliersM`:
  exact `O(n² log n)` bowtie blue-outlier algorithm.

## Main results

- `blueLineRegion_mem_iff`: exact equivalence between membership in `blueLineRegion` and strict
  separation of `facePoint t₁` and `facePoint t₂` by a blue line crossing `∂F` twice.
- `thm_bowtie_blue_outliers`: **Theorem 7.3 (`main.tex:982-984`)**.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-! ### Section 1: Boundary Parameterization and Sign Law -/

/-- Affine parameter `u` recovering `q = segLerp a b u` on a non-degenerate segment `a ≠ b`. -/
noncomputable def segParam (a b q : ℝ × ℝ) : ℝ :=
  if decProp (b.1 ≠ a.1) then (q.1 - a.1) / (b.1 - a.1) else (q.2 - a.2) / (b.2 - a.2)

/-- `segParam` is a left inverse to `segLerp` whenever `a ≠ b`. -/
theorem segParam_segLerp {a b : ℝ × ℝ} (hne : a ≠ b) (u : ℝ) :
    segParam a b (segLerp a b u) = u := by
  unfold segParam; simp only [segLerp_eq_mk]
  by_cases hx : b.1 ≠ a.1
  · simp only [(decProp_eq_true _).mpr hx, ↓reduceIte]
    have hsub : b.1 - a.1 ≠ 0 := sub_ne_zero.mpr hx
    field_simp [hsub]; ring
  · simp only [(decProp_eq_false _).mpr hx, Bool.false_eq_true, ↓reduceIte]
    push Not at hx
    have hy : b.2 ≠ a.2 := fun hy ↦ hne (Prod.ext hx.symm hy.symm)
    have hsub : b.2 - a.2 ≠ 0 := sub_ne_zero.mpr hy
    field_simp [hsub]; ring

/-- Every arrangement half-edge has distinct endpoints. -/
theorem edgeGeom_endpoints_ne {L : List (ℝ × ℝ)} {box : BoundingBox}
    {σ : Fin L.length → Bool} {he : ArrHalfEdge} (hg : EdgeGeom L box σ he) :
    he.pStart ≠ he.pEnd := by
  have hd := hg.dir
  cases htag : he.tag with
  | wall w =>
    cases w with
    | bot =>
      rw [edgeDirOK_of_wall_bot htag] at hd; intro heq; exact ne_of_lt hd.1 (congrArg Prod.fst heq)
    | right =>
      rw [edgeDirOK_of_wall_right htag] at hd; intro heq
      exact ne_of_lt hd.2.2 (congrArg Prod.snd heq)
    | top =>
      rw [edgeDirOK_of_wall_top htag] at hd; intro heq
      exact ne_of_lt hd.1 (congrArg Prod.fst heq).symm
    | left =>
      rw [edgeDirOK_of_wall_left htag] at hd; intro heq
      exact ne_of_lt hd.2.2 (congrArg Prod.snd heq).symm
  | line idx =>
    rw [edgeDirOK_of_line htag] at hd
    obtain ⟨hi, _, _, hdir⟩ := hd
    intro heq
    cases hσ : σ ⟨idx, hi⟩ <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hdir
    · exact ne_of_gt hdir (congrArg Prod.fst heq)
    · exact ne_of_lt hdir (congrArg Prod.fst heq)

/-- Parameterization `P : [0, |es|] → ∂F` mapping `t = k + u` (`k < |es|, 0 ≤ u < 1`) to
`segLerp e_k.pStart e_k.pEnd u`. -/
noncomputable def facePoint (arr : Arrangement) (es : List ℕ) (t : ℝ) : ℝ × ℝ :=
  let k := min (es.length - 1) ⌊t⌋₊
  let he := getEdge arr (es.getD k 0)
  segLerp he.pStart he.pEnd (t - (k : ℝ))

/-- `O(1)` array-backed version of `facePoint`. -/
noncomputable def facePointArr (arr : Arrangement) (esArr : Array ℕ) (t : ℝ) : ℝ × ℝ :=
  let k := min (esArr.size - 1) ⌊t⌋₊
  let he := getEdge arr (esArr.getD k 0)
  segLerp he.pStart he.pEnd (t - (k : ℝ))

/-- Helper specification `array_getD_toArray_b` for Section 7.2. -/
theorem array_getD_toArray_b {α : Type*} (xs : List α) (i : ℕ) (d : α) :
    xs.toArray.getD i d = xs.getD i d := by
  unfold Array.getD; split_ifs with hi
  · rw [list_getD_eq xs i d (by simpa using hi)]; simp
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp at hi; omega : xs.length ≤ i)]

/-- Helper specification `facePointArr_toArray` for Section 7.2. -/
theorem facePointArr_toArray (arr : Arrangement) (es : List ℕ) (t : ℝ) :
    facePointArr arr es.toArray t = facePoint arr es t := by
  unfold facePointArr facePoint
  simp only [List.size_toArray, array_getD_toArray_b]

/-- Helper specification `facePoint_eq_segLerp` for Section 7.2. -/
theorem facePoint_eq_segLerp (arr : Arrangement) {es : List ℕ} {k : ℕ} (hk : k < es.length)
    {u : ℝ} (hu0 : (0 : ℝ) ≤ u) (hu1 : u < 1) :
    facePoint arr es ((k : ℝ) + u) =
      segLerp (getEdge arr es[k]).pStart (getEdge arr es[k]).pEnd u := by
  unfold facePoint
  have hfl : ⌊(k : ℝ) + u⌋₊ = k := by
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨by linarith, by linarith⟩
  dsimp only
  rw [hfl, Nat.min_eq_right (by omega), list_getD_eq es k 0 hk]
  congr 1; ring

/-- Helper specification `floor_lt_of_lt_nat` for Section 7.2. -/
theorem floor_lt_of_lt_nat {t : ℝ} {n : ℕ} (ht0 : (0 : ℝ) ≤ t) (htn : t < (n : ℝ)) :
    ⌊t⌋₊ < n :=
  (Nat.floor_lt ht0).mpr htn

/-- Every point `facePoint arr es t` (`0 ≤ t < |es|`) lies in `closedBox ∩ InClosedCell`. -/
theorem facePoint_in_cell {L : List (ℝ × ℝ)} {box : BoundingBox} {arr : Arrangement}
    {σ : ℕ → (Fin L.length → Bool)} (hinv : ArrInvWith L box arr σ)
    {f : ℕ} (hf : f < arr.faces.size) {t : ℝ} (ht0 : (0 : ℝ) ≤ t)
    (htL : t < (arr.faces[f].edges.length : ℝ)) :
    closedBox box (facePoint arr arr.faces[f].edges t) ∧
    InClosedCell L (σ f) (facePoint arr arr.faces[f].edges t) := by
  set es := arr.faces[f].edges
  set k := ⌊t⌋₊
  have hk : k < es.length := floor_lt_of_lt_nat ht0 htL
  have hk_le : (k : ℝ) ≤ t := Nat.floor_le ht0
  have ht_lt : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
  set u := t - (k : ℝ)
  have hu0 : (0 : ℝ) ≤ u := by linarith
  have hu1 : u < 1 := by linarith
  have hpt : facePoint arr es t =
      segLerp (getEdge arr es[k]).pStart (getEdge arr es[k]).pEnd u := by
    have ht_eq : t = (k : ℝ) + u := by ring
    conv_lhs => rw [ht_eq]
    exact facePoint_eq_segLerp arr hk hu0 hu1
  rw [hpt]
  have he_mem : es[k] ∈ arr.faces[f].edges := List.getElem_mem hk
  have he_lt : es[k] < arr.edges.size := hinv.face_edges_lt f hf _ he_mem
  have he_own : (getEdge arr es[k]).face = f := hinv.face_edges_owner f hf _ he_mem
  have hgeom : EdgeGeom L box (σ f) (getEdge arr es[k]) := by
    rw [getEdge_eq arr he_lt] at he_own ⊢; rw [← he_own]; exact hinv.edge_geom _ he_lt
  rcases eq_or_lt_of_le hu0 with hu_eq | hu_pos
  · rw [← hu_eq]
    have h0 : segLerp (getEdge arr es[k]).pStart (getEdge arr es[k]).pEnd 0 =
        (getEdge arr es[k]).pStart := by ext <;> simp [segLerp_eq_mk]
    rw [h0]; exact ⟨hgeom.start_box, hgeom.start_cell⟩
  · have hon : onOpenSeg (getEdge arr es[k]).pStart (getEdge arr es[k]).pEnd
        (segLerp (getEdge arr es[k]).pStart (getEdge arr es[k]).pEnd u) := ⟨u, hu_pos, hu1, rfl⟩
    exact ⟨closedBox_of_onOpenSeg hgeom.start_box hgeom.end_box hon,
      inClosedCell_of_onOpenSeg hgeom.start_cell hgeom.end_cell hon⟩

/-- Every face of `arr` contains at least one non-vertical half-edge (`pStart.1 ≠ pEnd.1`). -/
theorem exists_nonVert_edge_of_face {L : List (ℝ × ℝ)} {box : BoundingBox} {arr : Arrangement}
    {σ : ℕ → (Fin L.length → Bool)} (hinv : ArrInvWith L box arr σ) (hbox : box.Valid L)
    {f : ℕ} (hf : f < arr.faces.size) :
    ∃ e ∈ arr.faces[f].edges, (getEdge arr e).pStart.1 ≠ (getEdge arr e).pEnd.1 := by
  by_contra hno
  push Not at hno
  set es := arr.faces[f].edges
  have hne : es ≠ [] := hinv.face_edges_ne f hf
  have hpos : 0 < es.length := List.length_pos_of_ne_nil hne
  have hcyc : CyclicEdges arr es := hinv.face_cyc f hf
  have hgeom : ∀ e ∈ es, EdgeGeom L box (σ f) (getEdge arr e) := fun e he ↦ by
    have hlt := hinv.face_edges_lt f hf e he
    have hown := hinv.face_edges_owner f hf e he
    rw [getEdge_eq arr hlt] at hown ⊢; rw [← hown]; exact hinv.edge_geom e hlt
  -- All edges must be `.leftWall` or `.rightWall`, so `pStart.1` is constant across all edges.
  have hsame_x : ∀ (k : ℕ) (hk : k < es.length),
      (getEdge arr es[k]).pStart.1 = (getEdge arr es[0]).pStart.1 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k' ih =>
      intro hk
      have hconn := hcyc k' (by omega)
      simp only [Nat.mod_eq_of_lt hk] at hconn
      have hkx := hno es[k'] (List.getElem_mem (by omega))
      rw [← hconn, ← hkx, ih (by omega)]
  have hwall_dir : ∀ e ∈ es,
      ((getEdge arr e).pStart.1 = -box.M ∧ (getEdge arr e).pEnd.2 < (getEdge arr e).pStart.2) ∨
      ((getEdge arr e).pStart.1 = box.M ∧ (getEdge arr e).pStart.2 < (getEdge arr e).pEnd.2) := by
    intro e he
    have hd := (hgeom e he).dir
    have hxe := hno e he
    cases htag : (getEdge arr e).tag with
    | wall w =>
      cases w with
      | bot => rw [edgeDirOK_of_wall_bot htag] at hd; linarith [hd.1]
      | right => rw [edgeDirOK_of_wall_right htag] at hd; exact Or.inr ⟨hd.1, hd.2.2⟩
      | top => rw [edgeDirOK_of_wall_top htag] at hd; linarith [hd.1]
      | left => rw [edgeDirOK_of_wall_left htag] at hd; exact Or.inl ⟨hd.1, hd.2.2⟩
    | line idx =>
      rw [edgeDirOK_of_line htag] at hd
      obtain ⟨hi, _, _, hdir⟩ := hd
      cases hσ : σ f ⟨idx, hi⟩ <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at hdir <;>
        linarith
  have hM : (1 : ℝ) ≤ box.M := hbox.hM
  rcases hwall_dir es[0] (List.getElem_mem hpos) with ⟨hx0, hd0⟩ | ⟨hx0, hd0⟩
  · have hdec : ∀ (k : ℕ) (hk : k < es.length),
        (getEdge arr es[k]).pEnd.2 < (getEdge arr es[0]).pStart.2 := by
      intro k
      induction k with
      | zero => intro _; exact hd0
      | succ k' ih =>
        intro hk
        have hconn := hcyc k' (by omega)
        simp only [Nat.mod_eq_of_lt hk] at hconn
        have hlt_step : (getEdge arr es[k' + 1]).pEnd.2 < (getEdge arr es[k' + 1]).pStart.2 := by
          rcases hwall_dir es[k' + 1] (List.getElem_mem hk) with ⟨_, hd⟩ | ⟨hx, _⟩
          · exact hd
          · exfalso; have := hsame_x (k' + 1) hk; linarith
        linarith [ih (by omega), congrArg Prod.snd hconn]
    have hclose := hcyc (es.length - 1) (by omega)
    have hsub_eq : (es.length - 1 + 1) % es.length = 0 := by
      rw [Nat.sub_add_cancel hpos, Nat.mod_self]
    simp only [hsub_eq] at hclose
    linarith [hdec (es.length - 1) (by omega), congrArg Prod.snd hclose]
  · have hinc : ∀ (k : ℕ) (hk : k < es.length),
        (getEdge arr es[0]).pStart.2 < (getEdge arr es[k]).pEnd.2 := by
      intro k
      induction k with
      | zero => intro _; exact hd0
      | succ k' ih =>
        intro hk
        have hconn := hcyc k' (by omega)
        simp only [Nat.mod_eq_of_lt hk] at hconn
        have hlt_step : (getEdge arr es[k' + 1]).pStart.2 < (getEdge arr es[k' + 1]).pEnd.2 := by
          rcases hwall_dir es[k' + 1] (List.getElem_mem hk) with ⟨hx, _⟩ | ⟨_, hd⟩
          · exfalso; have := hsame_x (k' + 1) hk; linarith
          · exact hd
        linarith [ih (by omega), congrArg Prod.snd hconn]
    have hclose := hcyc (es.length - 1) (by omega)
    have hsub_eq : (es.length - 1 + 1) % es.length = 0 := by
      rw [Nat.sub_add_cancel hpos, Nat.mod_self]
    simp only [hsub_eq] at hclose
    linarith [hinc (es.length - 1) (by omega), congrArg Prod.snd hclose]

/-- Helper specification `sign_mul_trans_b` for Section 7.2. -/
theorem sign_mul_trans_b {a b c : ℝ} (h1 : (0 : ℝ) < a * b) (h2 : (0 : ℝ) < b * c) :
    (0 : ℝ) < a * c := by
  have hnz : b ≠ 0 := fun h ↦ by rw [h, mul_zero] at h1; exact lt_irrefl _ h1
  rcases lt_or_gt_of_ne hnz with hb | hb
  · exact mul_pos_of_neg_of_neg (by nlinarith) (by nlinarith)
  · exact mul_pos (by nlinarith) (by nlinarith)

/-- Helper specification `sign_mul_neg_of_pos_neg_b` for Section 7.2. -/
theorem sign_mul_neg_of_pos_neg_b {a b c : ℝ}
    (h1 : (0 : ℝ) < a * b) (h2 : b * c < (0 : ℝ)) : a * c < (0 : ℝ) := by
  have hnz : b ≠ 0 := fun h ↦ by rw [h, mul_zero] at h1; exact lt_irrefl _ h1
  rcases lt_or_gt_of_ne hnz with hb | hb
  · exact mul_neg_of_neg_of_pos (by nlinarith) (by nlinarith)
  · exact mul_neg_of_pos_of_neg (by nlinarith) (by nlinarith)

/-- Helper specification `sign_mul_pos_of_neg_neg_b` for Section 7.2. -/
theorem sign_mul_pos_of_neg_neg_b {a b c : ℝ}
    (h1 : a * b < (0 : ℝ)) (h2 : b * c < (0 : ℝ)) : (0 : ℝ) < a * c := by
  have hnz : b ≠ 0 := fun h ↦ by rw [h, mul_zero] at h1; exact lt_irrefl _ h1
  rcases lt_or_gt_of_ne hnz with hb | hb
  · exact mul_pos (by nlinarith) (by nlinarith)
  · exact mul_pos_of_neg_of_neg (by nlinarith) (by nlinarith)

/-- Helper specification `lineSign_same_on_noncross_edge` for Section 7.2. -/
theorem lineSign_same_on_noncross_edge {ℓ a b : ℝ × ℝ} {u : ℝ}
    (hu0 : (0 : ℝ) ≤ u) (hu1 : u ≤ 1) (ha : lineSign ℓ a ≠ 0)
    (hsame : (0 : ℝ) < lineSign ℓ a * lineSign ℓ b) :
    (0 : ℝ) < lineSign ℓ a * lineSign ℓ (segLerp a b u) := by
  rw [lineSign_segLerp_eq]
  have heq : lineSign ℓ a * (lineSign ℓ a + u * (lineSign ℓ b - lineSign ℓ a)) =
      (1 - u) * (lineSign ℓ a * lineSign ℓ a) + u * (lineSign ℓ a * lineSign ℓ b) := by ring
  rw [heq]
  have hsq : (0 : ℝ) < lineSign ℓ a * lineSign ℓ a := mul_self_pos.mpr ha
  rcases eq_or_lt_of_le hu0 with rfl | hu0'
  · linarith
  · have h1 : (0 : ℝ) ≤ (1 - u) * (lineSign ℓ a * lineSign ℓ a) :=
      mul_nonneg (by linarith) (le_of_lt hsq)
    have h2 : (0 : ℝ) < u * (lineSign ℓ a * lineSign ℓ b) := mul_pos hu0' hsame
    linarith

private lemma lineSign_around_pos_root {ℓ a b : ℝ × ℝ} {uStar u : ℝ}
    (huStar : (0 : ℝ) < uStar) (ha : lineSign ℓ a ≠ 0)
    (hroot : lineSign ℓ (segLerp a b uStar) = 0) :
    (u < uStar → (0 : ℝ) < lineSign ℓ a * lineSign ℓ (segLerp a b u)) ∧
    (uStar < u → lineSign ℓ a * lineSign ℓ (segLerp a b u) < (0 : ℝ)) := by
  rw [lineSign_segLerp_eq] at hroot
  set s0 := lineSign ℓ a
  set d := lineSign ℓ b - lineSign ℓ a
  have hd_ne : d ≠ 0 := by intro hd0; rw [hd0, mul_zero, add_zero] at hroot; exact ha hroot
  have hs0_eq : s0 = -uStar * d := by linarith
  have hprod : lineSign ℓ a * lineSign ℓ (segLerp a b u) = (d * d) * (uStar * (uStar - u)) := by
    rw [lineSign_segLerp_eq]; change s0 * (s0 + u * d) = _; rw [hs0_eq]; ring
  have hd2 : (0 : ℝ) < d * d := mul_self_pos.mpr hd_ne
  refine ⟨fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · rw [hprod]; exact mul_pos hd2 (mul_pos huStar (by linarith))
  · rw [hprod]; exact mul_neg_of_pos_of_neg hd2 (mul_neg_of_pos_of_neg huStar (by linarith))

/-! ### Section 2: The Four-Rectangle Open Parameter-Space Region -/

/-- The four pairwise-disjoint strictly open rectangles in `(0, L)²` corresponding to a blue line
crossing the face boundary at parameters `0 < t₁ < t₂ < L` (`main.tex:963-964`). -/
noncomputable def blueLineRegion (L t₁ t₂ : ℝ) : OrthoRegion :=
  if h : decProp (t₁ < t₂) = true then
    { rects :=
        [ ⟨⟨.openGt t₁, .openLt t₂⟩, ⟨.openGt 0, .openLt t₁⟩⟩,
          ⟨⟨.openGt t₁, .openLt t₂⟩, ⟨.openGt t₂, .openLt L⟩⟩,
          ⟨⟨.openGt 0, .openLt t₁⟩, ⟨.openGt t₁, .openLt t₂⟩⟩,
          ⟨⟨.openGt t₂, .openLt L⟩, ⟨.openGt t₁, .openLt t₂⟩⟩ ]
      pairwiseDisjoint := by
        have hlt : t₁ < t₂ := (decProp_eq_true _).mp h
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq, false_implies, implies_true, List.Pairwise.nil, and_true,
          AxisRect.mem_iff, Interval1D.mem_iff, LowerBound1D.sat_openGt, UpperBound1D.sat_openLt]
        refine ⟨⟨fun p hp ↦ by linarith, fun p hp ↦ by linarith, fun p hp ↦ by linarith⟩,
          ⟨fun p hp ↦ by linarith, fun p hp ↦ by linarith⟩, fun p hp ↦ by linarith⟩ }
  else ⟨[], List.Pairwise.nil⟩

/-- Helper specification `blueLineRegion_rects_le` for Section 7.2. -/
theorem blueLineRegion_rects_le (L t₁ t₂ : ℝ) :
    (blueLineRegion L t₁ t₂).rects.length ≤ 4 := by
  unfold blueLineRegion; split_ifs <;> simp

/-- Helper specification `blueLineRegion_mem_iff_of_lt` for Section 7.2. -/
theorem blueLineRegion_mem_iff_of_lt {L t₁ t₂ : ℝ} (hlt : t₁ < t₂) (p : ℝ × ℝ) :
    (blueLineRegion L t₁ t₂).mem p ↔
      ((t₁ < p.1 ∧ p.1 < t₂) ∧ (((0 : ℝ) < p.2 ∧ p.2 < t₁) ∨ (t₂ < p.2 ∧ p.2 < L))) ∨
      ((((0 : ℝ) < p.1 ∧ p.1 < t₁) ∨ (t₂ < p.1 ∧ p.1 < L)) ∧ (t₁ < p.2 ∧ p.2 < t₂)) := by
  unfold blueLineRegion; simp only [OrthoRegion.mem_iff]
  have hdt : decProp (t₁ < t₂) = true := (decProp_eq_true _).mpr hlt
  simp only [hdt, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, AxisRect.mem_iff, Interval1D.mem_iff, LowerBound1D.sat_openGt,
    UpperBound1D.sat_openLt]
  tauto

/-- **Two-Crossing Boundary Sign Law**: if `b` avoids all vertices of face `f` and crosses edges
`k₁ < k₂` at parameters `u₁, u₂ ∈ (0, 1)` (and no other edges of `f`), then `blueLineRegion`
captures strict separation on `(0, |es|)²` exactly. -/
theorem blueLineRegion_mem_iff {arr : Arrangement} {es : List ℕ} (hcyc : CyclicEdges arr es)
    {b : ℝ × ℝ}
    (hav : ∀ e ∈ es, lineSign b (getEdge arr e).pStart ≠ 0 ∧ lineSign b (getEdge arr e).pEnd ≠ 0)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < es.length) (hk₂ : k₂ < es.length) (hkk : k₁ < k₂)
    {u₁ u₂ : ℝ} (hu₁0 : (0 : ℝ) < u₁) (hu₁1 : u₁ < 1) (hu₂0 : (0 : ℝ) < u₂) (hu₂1 : u₂ < 1)
    (hroot₁ : lineSign b (segLerp (getEdge arr es[k₁]).pStart (getEdge arr es[k₁]).pEnd u₁) = 0)
    (hroot₂ : lineSign b (segLerp (getEdge arr es[k₂]).pStart (getEdge arr es[k₂]).pEnd u₂) = 0)
    (hcross₁ : lineSign b (getEdge arr es[k₁]).pStart * lineSign b (getEdge arr es[k₁]).pEnd < 0)
    (hcross₂ : lineSign b (getEdge arr es[k₂]).pStart * lineSign b (getEdge arr es[k₂]).pEnd < 0)
    (hother : ∀ (k : ℕ) (hk : k < es.length), k ≠ k₁ → k ≠ k₂ →
      (0 : ℝ) < lineSign b (getEdge arr es[k]).pStart * lineSign b (getEdge arr es[k]).pEnd) :
    let t₁ : ℝ := (k₁ : ℝ) + u₁
    let t₂ : ℝ := (k₂ : ℝ) + u₂
    (∀ p : ℝ × ℝ, (blueLineRegion (es.length : ℝ) t₁ t₂).mem p →
      (0 : ℝ) < p.1 ∧ p.1 < (es.length : ℝ) ∧ (0 : ℝ) < p.2 ∧ p.2 < (es.length : ℝ) ∧
      lineSign b (facePoint arr es p.1) * lineSign b (facePoint arr es p.2) < 0) ∧
    (∀ x y : ℝ, (0 : ℝ) < x → x < (es.length : ℝ) → (0 : ℝ) < y → y < (es.length : ℝ) →
      lineSign b (facePoint arr es x) * lineSign b (facePoint arr es y) < 0 →
      (blueLineRegion (es.length : ℝ) t₁ t₂).mem (x, y)) := by
  dsimp only
  set t₁ : ℝ := (k₁ : ℝ) + u₁
  set t₂ : ℝ := (k₂ : ℝ) + u₂
  have ht₁_pos : (0 : ℝ) < t₁ := by positivity
  have ht₁₂ : t₁ < t₂ := by
    have hk_le : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hkk
    dsimp only [t₁, t₂]; linarith
  have ht₂_lt : t₂ < (es.length : ℝ) := by
    have hk_le : (k₂ : ℝ) + 1 ≤ (es.length : ℝ) := by exact_mod_cast hk₂
    dsimp only [t₂]; linarith
  set p0 := (getEdge arr (es[0]'(by omega))).pStart
  have hv_sign : ∀ (k : ℕ) (hk : k < es.length),
      (k ≤ k₁ → (0 : ℝ) < lineSign b p0 * lineSign b (getEdge arr es[k]).pStart) ∧
      (k₁ < k → k ≤ k₂ → lineSign b p0 * lineSign b (getEdge arr es[k]).pStart < 0) ∧
      (k₂ < k → (0 : ℝ) < lineSign b p0 * lineSign b (getEdge arr es[k]).pStart) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨fun _ ↦ mul_self_pos.mpr (hav _ (List.getElem_mem (by omega))).1,
        fun h _ ↦ by omega, fun h ↦ by omega⟩
    | succ k' ih =>
      intro hk
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have hconn : (getEdge arr es[k']).pEnd = (getEdge arr es[k' + 1]).pStart := by
        have hc := hcyc k' (by omega)
        simpa [Nat.mod_eq_of_lt hk] using hc
      rw [← hconn]
      refine ⟨fun hle ↦ ?_, fun hgt hle ↦ ?_, fun hgt ↦ ?_⟩
      · exact sign_mul_trans_b (h1 (by omega)) (hother k' (by omega) (by omega) (by omega))
      · by_cases heq : k' = k₁
        · subst heq; exact sign_mul_neg_of_pos_neg_b (h1 le_rfl) hcross₁
        · exact sign_mul_neg_of_pos_neg_b
            (by rw [mul_comm]; exact hother k' (by omega) heq (by omega))
            (by rw [mul_comm]; exact h2 (by omega) (by omega)) |> fun h ↦ by rwa [mul_comm] at h
      · by_cases heq : k' = k₂
        · subst heq; exact sign_mul_pos_of_neg_neg_b (h2 hkk le_rfl) hcross₂
        · exact sign_mul_trans_b (h3 (by omega)) (hother k' (by omega) (by omega) heq)
  have hpt_sign : ∀ t : ℝ, (0 : ℝ) < t → t < (es.length : ℝ) →
      (t < t₁ → (0 : ℝ) < lineSign b p0 * lineSign b (facePoint arr es t)) ∧
      (t₁ < t → t < t₂ → lineSign b p0 * lineSign b (facePoint arr es t) < 0) ∧
      (t₂ < t → (0 : ℝ) < lineSign b p0 * lineSign b (facePoint arr es t)) := by
    intro t ht0 htL
    set k := ⌊t⌋₊
    have hk : k < es.length := floor_lt_of_lt_nat (le_of_lt ht0) htL
    have hk_le : (k : ℝ) ≤ t := Nat.floor_le (le_of_lt ht0)
    have ht_lt : t < (k : ℝ) + 1 := Nat.lt_floor_add_one t
    set u := t - (k : ℝ)
    have hu0 : (0 : ℝ) ≤ u := by linarith
    have hu1 : u < 1 := by linarith
    have hfp : facePoint arr es t =
        segLerp (getEdge arr es[k]).pStart (getEdge arr es[k]).pEnd u := by
      have ht_eq : t = (k : ℝ) + u := by ring
      conv_lhs => rw [ht_eq]
      exact facePoint_eq_segLerp arr hk hu0 hu1
    rw [hfp]
    have ha_nz : lineSign b (getEdge arr es[k]).pStart ≠ 0 := (hav _ (List.getElem_mem hk)).1
    refine ⟨fun hlt ↦ ?_, fun h1 h2 ↦ ?_, fun hgt ↦ ?_⟩
    · have hk_le1 : k ≤ k₁ := by
        by_contra h; push Not at h
        have : (k₁ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
        linarith
      rcases eq_or_lt_of_le hk_le1 with rfl | hlt_k
      · have hu_lt : u < u₁ := by dsimp only [u, t₁] at hlt ⊢; linarith
        exact sign_mul_trans_b ((hv_sign k hk).1 le_rfl)
          ((lineSign_around_pos_root hu₁0 ha_nz hroot₁).1 hu_lt)
      · exact sign_mul_trans_b ((hv_sign k hk).1 (le_of_lt hlt_k))
          (lineSign_same_on_noncross_edge hu0 (le_of_lt hu1) ha_nz
            (hother k hk (by omega) (by omega)))
    · have hk_ge1 : k₁ ≤ k := by
        by_contra h; push Not at h
        have : (k : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast h
        linarith
      have hk_le2 : k ≤ k₂ := by
        by_contra h; push Not at h
        have : (k₂ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h
        linarith
      by_cases he1 : k = k₁
      · subst he1
        have hu_gt : u₁ < u := by dsimp only [u, t₁] at h1 ⊢; linarith
        exact sign_mul_neg_of_pos_neg_b ((hv_sign k hk).1 le_rfl)
          ((lineSign_around_pos_root hu₁0 ha_nz hroot₁).2 hu_gt)
      · by_cases he2 : k = k₂
        · subst he2
          have hu_lt : u < u₂ := by dsimp only [u, t₂] at h2 ⊢; linarith
          have hstep := (lineSign_around_pos_root hu₂0 ha_nz hroot₂).1 hu_lt
          rw [mul_comm]
          exact sign_mul_neg_of_pos_neg_b (by rw [mul_comm]; exact hstep)
            (by rw [mul_comm]; exact (hv_sign k hk).2.1 hkk le_rfl)
        · have hstep := lineSign_same_on_noncross_edge hu0 (le_of_lt hu1) ha_nz
            (hother k hk he1 he2)
          rw [mul_comm]
          exact sign_mul_neg_of_pos_neg_b (by rw [mul_comm]; exact hstep)
            (by rw [mul_comm]; exact (hv_sign k hk).2.1 (by omega) (by omega))
    · have hk_ge2 : k₂ ≤ k := by
        by_contra h; push Not at h
        have : (k : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast h
        linarith
      rcases eq_or_lt_of_le hk_ge2 with rfl | hgt_k
      · have hu_gt : u₂ < u := by dsimp only [u, t₂] at hgt ⊢; linarith
        exact sign_mul_pos_of_neg_neg_b ((hv_sign k hk).2.1 hkk le_rfl)
          ((lineSign_around_pos_root hu₂0 ha_nz hroot₂).2 hu_gt)
      · exact sign_mul_trans_b ((hv_sign k hk).2.2 hgt_k)
          (lineSign_same_on_noncross_edge hu0 (le_of_lt hu1) ha_nz
            (hother k hk (by omega) (by omega)))
  constructor
  · intro p hp
    rw [blueLineRegion_mem_iff_of_lt ht₁₂] at hp
    have hbounds : (0 : ℝ) < p.1 ∧ p.1 < (es.length : ℝ) ∧
        (0 : ℝ) < p.2 ∧ p.2 < (es.length : ℝ) := by
      rcases hp with ⟨⟨_, _⟩, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨⟨_, _⟩ | ⟨_, _⟩, ⟨_, _⟩⟩ <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    refine ⟨hbounds.1, hbounds.2.1, hbounds.2.2.1, hbounds.2.2.2, ?_⟩
    obtain ⟨hp1_l, hp1_m, hp1_r⟩ := hpt_sign p.1 hbounds.1 hbounds.2.1
    obtain ⟨hp2_l, hp2_m, hp2_r⟩ := hpt_sign p.2 hbounds.2.2.1 hbounds.2.2.2
    rcases hp with ⟨⟨hx1, hx2⟩, ⟨hy0, hy1⟩ | ⟨hy2, hyL⟩⟩ | ⟨⟨hx0, hx1⟩ | ⟨hx2, hxL⟩, ⟨hy1, hy2⟩⟩
    · rw [mul_comm]
      exact sign_mul_neg_of_pos_neg_b (by rw [mul_comm]; exact hp2_l hy1) (hp1_m hx1 hx2)
    · rw [mul_comm]
      exact sign_mul_neg_of_pos_neg_b (by rw [mul_comm]; exact hp2_r hy2) (hp1_m hx1 hx2)
    · exact sign_mul_neg_of_pos_neg_b (by rw [mul_comm]; exact hp1_l hx1) (hp2_m hy1 hy2)
    · exact sign_mul_neg_of_pos_neg_b (by rw [mul_comm]; exact hp1_r hx2) (hp2_m hy1 hy2)
  · intro x y hx0 hxL hy0 hyL hcr
    rw [blueLineRegion_mem_iff_of_lt ht₁₂]
    have hfp_root : ∀ {k : ℕ} (hk : k < es.length) {u : ℝ}, (0 : ℝ) < u → u < 1 →
        lineSign b (segLerp (getEdge arr es[k]).pStart (getEdge arr es[k]).pEnd u) = 0 →
        lineSign b (facePoint arr es ((k : ℝ) + u)) = 0 := fun {_} hk {_} hu0 hu1 hr ↦ by
      rw [facePoint_eq_segLerp arr hk (le_of_lt hu0) hu1]; exact hr
    have hxt1 : x ≠ t₁ := fun h ↦ by
      rw [h, hfp_root hk₁ hu₁0 hu₁1 hroot₁, zero_mul] at hcr; exact lt_irrefl _ hcr
    have hxt2 : x ≠ t₂ := fun h ↦ by
      rw [h, hfp_root hk₂ hu₂0 hu₂1 hroot₂, zero_mul] at hcr; exact lt_irrefl _ hcr
    have hyt1 : y ≠ t₁ := fun h ↦ by
      rw [h, hfp_root hk₁ hu₁0 hu₁1 hroot₁, mul_zero] at hcr; exact lt_irrefl _ hcr
    have hyt2 : y ≠ t₂ := fun h ↦ by
      rw [h, hfp_root hk₂ hu₂0 hu₂1 hroot₂, mul_zero] at hcr; exact lt_irrefl _ hcr
    obtain ⟨hx_l, hx_m, hx_r⟩ := hpt_sign x hx0 hxL
    obtain ⟨hy_l, hy_m, hy_r⟩ := hpt_sign y hy0 hyL
    have hsame_contra : ∀ {u v : ℝ},
        ((0 : ℝ) < lineSign b p0 * u ∧ (0 : ℝ) < lineSign b p0 * v) ∨
        (lineSign b p0 * u < 0 ∧ lineSign b p0 * v < 0) → ¬ u * v < 0 := by
      intro u v h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := sign_mul_trans_b (by rw [mul_comm]; exact h1) h2; linarith
      · have := sign_mul_pos_of_neg_neg_b (by rw [mul_comm]; exact h1) h2; linarith
    rcases lt_or_gt_of_ne hxt1 with hx1 | hx1
    · rcases lt_or_gt_of_ne hyt1 with hy1 | hy1
      · exact absurd hcr (hsame_contra (Or.inl ⟨hx_l hx1, hy_l hy1⟩))
      · rcases lt_or_gt_of_ne hyt2 with hy2 | hy2
        · exact Or.inr ⟨Or.inl ⟨hx0, hx1⟩, hy1, hy2⟩
        · exact absurd hcr (hsame_contra (Or.inl ⟨hx_l hx1, hy_r hy2⟩))
    · rcases lt_or_gt_of_ne hxt2 with hx2 | hx2
      · rcases lt_or_gt_of_ne hyt1 with hy1 | hy1
        · exact Or.inl ⟨⟨hx1, hx2⟩, Or.inl ⟨hy0, hy1⟩⟩
        · rcases lt_or_gt_of_ne hyt2 with hy2 | hy2
          · exact absurd hcr (hsame_contra (Or.inr ⟨hx_m hx1 hx2, hy_m hy1 hy2⟩))
          · exact Or.inl ⟨⟨hx1, hx2⟩, Or.inr ⟨hy2, hyL⟩⟩
      · rcases lt_or_gt_of_ne hyt1 with hy1 | hy1
        · exact absurd hcr (hsame_contra (Or.inl ⟨hx_r hx2, hy_l hy1⟩))
        · rcases lt_or_gt_of_ne hyt2 with hy2 | hy2
          · exact Or.inr ⟨Or.inr ⟨hx2, hxL⟩, hy1, hy2⟩
          · exact absurd hcr (hsame_contra (Or.inl ⟨hx_r hx2, hy_r hy2⟩))

/-! ### Section 3: Crossing Collection, Pairing, and Per-Face Max-Ply Solver -/

/-- Helper specification `listToArrayBlueM` for Section 7.2. -/
def listToArrayBlueM {α : Type*} (xs : List α) : TimeM ℕ (Array α) := do
  TimeM.tick (xs.length + 1)
  pure xs.toArray

/-- Exact return value and time of `listToArrayBlueM`. -/
theorem listToArrayBlueM_spec {α : Type*} (xs : List α) :
    (listToArrayBlueM xs).ret = xs.toArray ∧ (listToArrayBlueM xs).time = xs.length + 1 := by
  simp [listToArrayBlueM]

/-- Helper specification `dualizePointsBlueM` for Section 7.2. -/
def dualizePointsBlueM : List (ℝ × ℝ) → TimeM ℕ (List (ℝ × ℝ))
  | [] => do tick1; pure []
  | p :: rest => do
    tick1
    let tl ← dualizePointsBlueM rest
    pure ((p.1, -p.2) :: tl)

/-- Helper specification `dualizePointsBlueM_spec` for Section 7.2. -/
theorem dualizePointsBlueM_spec (xs : List (ℝ × ℝ)) :
    (dualizePointsBlueM xs).ret = xs.map (fun p ↦ (p.1, -p.2)) ∧
    (dualizePointsBlueM xs).time = xs.length + 1 := by
  induction xs with
  | nil => simp [dualizePointsBlueM]
  | cons p rest ih => simp [dualizePointsBlueM, ih]; omega

/-- Prepends `(idx - rLen, k + segParam a b q)` for each crossing in `cs` onto `acc` in
`|cs| + 1` ticks. -/
noncomputable def mapEdgeCrossingsM (rLen k : ℕ) (a b : ℝ × ℝ) :
    List (ℕ × ℝ × ℝ) → List (ℕ × ℝ) → TimeM ℕ (List (ℕ × ℝ))
  | [], acc => do tick1; pure acc
  | (idx, q) :: rest, acc => do
    tick1
    mapEdgeCrossingsM rLen k a b rest ((idx - rLen, (k : ℝ) + segParam a b q) :: acc)

private lemma mapEdgeCrossingsM_spec (rLen k : ℕ) (a b : ℝ × ℝ)
    (cs : List (ℕ × ℝ × ℝ)) (acc : List (ℕ × ℝ)) :
    let res := mapEdgeCrossingsM rLen k a b cs acc
    res.time = cs.length + 1 ∧
    res.ret.Perm (cs.map (fun x ↦ (x.1 - rLen, (k : ℝ) + segParam a b x.2)) ++ acc) := by
  induction cs generalizing acc with
  | nil => simp [mapEdgeCrossingsM]
  | cons x rest ih =>
    rcases x with ⟨idx, q⟩
    dsimp only; unfold mapEdgeCrossingsM
    simp only [TimeM.ret_bind, TimeM.time_bind, time_tick1, List.length_cons,
      List.map_cons, List.cons_append]
    obtain ⟨ht, hp⟩ := ih ((idx - rLen, (k : ℝ) + segParam a b q) :: acc)
    refine ⟨by omega, hp.trans ?_⟩
    exact List.perm_middle

/-- Collects all blue-line crossings `(bIdx, t)` along the face edge list `es` starting at index `k`
by invoking `walkSubChainM` on each edge. -/
noncomputable def collectFaceCrossingsM (arrR arrRB : Arrangement) (rLen : ℕ) :
    ℕ → List ℕ → List (ℕ × ℝ) → TimeM ℕ (List (ℕ × ℝ))
  | _, [], acc => do tick1; pure acc
  | k, e :: rest, acc => do
    let he := getEdge arrR e
    let cs ← walkSubChainM arrRB rLen arrRB.edges.size e
    let acc' ← mapEdgeCrossingsM rLen k he.pStart he.pEnd cs acc
    collectFaceCrossingsM arrR arrRB rLen (k + 1) rest acc'

/-- Helper specification `collectFaceCrossingsM_spec` for Section 7.2. -/
theorem collectFaceCrossingsM_spec (arrR arrRB : Arrangement) (rLen : ℕ)
    (k : ℕ) (es : List ℕ) (acc : List (ℕ × ℝ)) :
    let res := collectFaceCrossingsM arrR arrRB rLen k es acc
    res.time =
      (es.map (fun e ↦ (walkSubChainM arrRB rLen arrRB.edges.size e).time +
        ((walkSubChainM arrRB rLen arrRB.edges.size e).ret.length + 1))).sum + 1 ∧
    res.ret.Perm (((List.range es.length).flatMap (fun i ↦
      let e := es.getD i 0
      let he := getEdge arrR e
      (walkSubChainM arrRB rLen arrRB.edges.size e).ret.map
        (fun x ↦ (x.1 - rLen, ((k + i : ℕ) : ℝ) + segParam he.pStart he.pEnd x.2)))) ++ acc) := by
  induction es generalizing k acc with
  | nil => simp [collectFaceCrossingsM]
  | cons e rest ih =>
    dsimp only; unfold collectFaceCrossingsM
    simp only [TimeM.ret_bind, TimeM.time_bind, List.map_cons, List.sum_cons, List.length_cons]
    set cs := (walkSubChainM arrRB rLen arrRB.edges.size e).ret
    set he := getEdge arrR e
    obtain ⟨hm_t, hm_p⟩ := mapEdgeCrossingsM_spec rLen k he.pStart he.pEnd cs acc
    set acc' := (mapEdgeCrossingsM rLen k he.pStart he.pEnd cs acc).ret
    obtain ⟨hr_t, hr_p⟩ := ih (k + 1) acc'
    refine ⟨by omega, ?_⟩
    have hrange : List.range (rest.length + 1) = 0 :: (List.range rest.length).map (· + 1) := by
      apply List.ext_getElem
      · simp
      · intro i hi _; cases i <;> simp
    rw [hrange, List.flatMap_cons, List.flatMap_map]
    simp only [List.getD_cons_zero, Nat.add_zero, List.getD_cons_succ, List.append_assoc]
    have hshift : ((List.range rest.length).flatMap (fun i ↦
        (walkSubChainM arrRB rLen arrRB.edges.size (rest.getD i 0)).ret.map
          (fun x ↦ (x.1 - rLen, ((k + 1 + i : ℕ) : ℝ) +
            segParam (getEdge arrR (rest.getD i 0)).pStart
              (getEdge arrR (rest.getD i 0)).pEnd x.2)))) =
        ((List.range rest.length).flatMap (fun i ↦
        (walkSubChainM arrRB rLen arrRB.edges.size (rest.getD i 0)).ret.map
          (fun x ↦ (x.1 - rLen, ((k + (i + 1) : ℕ) : ℝ) +
            segParam (getEdge arrR (rest.getD i 0)).pStart
              (getEdge arrR (rest.getD i 0)).pEnd x.2)))) := by
      apply List.flatMap_congr; intro i _
      have : k + 1 + i = k + (i + 1) := by omega
      simp [this]
    rw [← hshift]
    refine hr_p.trans ((List.Perm.append_left _ hm_p).trans ?_)
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right acc List.perm_append_comm

/-- Pairs consecutive entries with identical blue-line index in a sorted list of crossings into
`(bIdx, min t₁ t₂, max t₁ t₂)` in linear time. -/
noncomputable def pairSortedCrossingsM : List (ℕ × ℝ) → TimeM ℕ (List (ℕ × ℝ × ℝ))
  | [] => do tick1; pure []
  | [_] => do tick1; pure []
  | (b₁, t₁) :: (_, t₂) :: rest => do
    tick1
    let tl ← pairSortedCrossingsM rest
    pure ((b₁, min t₁ t₂, max t₁ t₂) :: tl)

/-- Helper specification `pairSortedCrossingsM_spec` for Section 7.2. -/
theorem pairSortedCrossingsM_spec (L : List (ℕ × ℝ))
    (hsort : L.Pairwise (fun x y ↦ x.1 ≤ y.1))
    (hpair : ∀ b : ℕ, (L.filter (fun x ↦ x.1 == b)).length = 0 ∨
      ∃ t₁ t₂ : ℝ, t₁ < t₂ ∧ (L.filter (fun x ↦ x.1 == b)).Perm [(b, t₁), (b, t₂)]) :
    let res := pairSortedCrossingsM L
    res.time ≤ L.length + 1 ∧
    res.ret.length * 2 = L.length ∧
    (res.ret.map Prod.fst).Nodup ∧
    (∀ b : ℕ,
      (∀ t₁ t₂, (b, t₁, t₂) ∈ res.ret →
        t₁ < t₂ ∧ (L.filter (fun x ↦ x.1 == b)).Perm [(b, t₁), (b, t₂)]) ∧
      ((∃ t₁ t₂, (b, t₁, t₂) ∈ res.ret) ↔ (L.filter (fun x ↦ x.1 == b)).length ≠ 0)) := by
  induction hlen : L.length using Nat.strong_induction_on generalizing L with
  | ind n ih =>
    cases L with
    | nil =>
      simp only [List.length_nil] at hlen; subst hlen
      simp [pairSortedCrossingsM]
    | cons x tail =>
      rcases x with ⟨b₁, t₁⟩
      cases tail with
      | nil =>
        exfalso
        have h1 := hpair b₁
        simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.filter_nil,
          List.length_singleton] at h1
        rcases h1 with h0 | ⟨u₁, u₂, _, hp⟩
        · omega
        · have := hp.length_eq; simp at this
      | cons y rest =>
        rcases y with ⟨b₂, t₂⟩
        rw [List.pairwise_cons] at hsort
        obtain ⟨hx_le, hsort_yr⟩ := hsort
        rw [List.pairwise_cons] at hsort_yr
        obtain ⟨hy_le, hsort_r⟩ := hsort_yr
        have hb12 : b₁ = b₂ := by
          have hb_le : b₁ ≤ b₂ := hx_le (b₂, t₂) (by simp)
          by_contra hne
          have hlt : b₁ < b₂ := lt_of_le_of_ne hb_le hne
          have hnot_r : ∀ z ∈ rest, (z.1 == b₁) = false := fun z hz ↦ by
            have := hy_le z hz; simp; omega
          have hflt : ((b₁, t₁) :: (b₂, t₂) :: rest).filter (fun z ↦ z.1 == b₁) = [(b₁, t₁)] := by
            simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte,
              show (b₂ == b₁) = false by simp; omega, Bool.false_eq_true]
            congr 1; exact List.filter_eq_nil_iff.mpr (fun z hz ↦ by simp [hnot_r z hz])
          rcases hpair b₁ with h0 | ⟨u₁, u₂, _, hp⟩
          · rw [hflt] at h0; simp at h0
          · rw [hflt] at hp; have := hp.length_eq; simp at this
        subst hb12
        have hnot_rest : ∀ z ∈ rest, z.1 ≠ b₁ := by
          intro z hz heq
          have hflt_ge3 : 3 ≤
            (((b₁, t₁) :: (b₁, t₂) :: rest).filter (fun w ↦ w.1 == b₁)).length := by
            simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.length_cons]
            have hmem : z ∈ rest.filter (fun w ↦ w.1 == b₁) := by
              rw [List.mem_filter]; exact ⟨hz, by simp [heq]⟩
            have hpos := List.length_pos_of_mem hmem
            omega
          rcases hpair b₁ with h0 | ⟨u₁, u₂, _, hp⟩
          · omega
          · have h2 := hp.length_eq
            simp only [List.length_cons, List.length_nil] at h2
            omega
        have hflt_b1 : ((b₁, t₁) :: (b₁, t₂) :: rest).filter (fun z ↦ z.1 == b₁) =
            [(b₁, t₁), (b₁, t₂)] := by
          simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte]
          have hnil : rest.filter (fun z ↦ z.1 == b₁) = [] :=
            List.filter_eq_nil_iff.mpr (fun z hz ↦ by simp [hnot_rest z hz])
          rw [hnil]
        have hperm_b1 : ∃ u₁ u₂ : ℝ, u₁ < u₂ ∧
            ([(b₁, t₁), (b₁, t₂)] : List (ℕ × ℝ)).Perm [(b₁, u₁), (b₁, u₂)] := by
          rcases hpair b₁ with h0 | ⟨u₁, u₂, hlt, hp⟩
          · rw [hflt_b1] at h0; simp at h0
          · rw [hflt_b1] at hp; exact ⟨u₁, u₂, hlt, hp⟩
        obtain ⟨u₁, u₂, hu_lt, hpu⟩ := hperm_b1
        have hminmax : min t₁ t₂ = u₁ ∧ max t₁ t₂ = u₂ := by
          have hmem1 : (b₁, t₁) ∈ [(b₁, u₁), (b₁, u₂)] := hpu.mem_iff.mp (by simp)
          have hmem2 : (b₁, t₂) ∈ [(b₁, u₁), (b₁, u₂)] := hpu.mem_iff.mp (by simp)
          have hne_t : t₁ ≠ t₂ := by
            intro heq; subst heq
            have hcnt := hpu.count_eq (b₁, t₁)
            have : ([(b₁, u₁), (b₁, u₂)] : List (ℕ × ℝ)).count (b₁, t₁) ≤ 1 := by
              rcases List.mem_cons.mp hmem1 with h | h
              · injection h with _ ht; rw [ht]
                simp [show u₁ ≠ u₂ from ne_of_lt hu_lt]
              · rw [List.mem_singleton] at h; injection h with _ ht; rw [ht]
                simp [show u₁ ≠ u₂ from ne_of_lt hu_lt]
            simp at hcnt; omega
          simp only [List.mem_cons, Prod.mk.injEq, true_and,
            List.not_mem_nil, or_false] at hmem1 hmem2
          rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
          · exact absurd (h1.trans h2.symm) hne_t
          · rw [h1, h2]; exact ⟨min_eq_left (le_of_lt hu_lt), max_eq_right (le_of_lt hu_lt)⟩
          · rw [h1, h2]; exact ⟨min_eq_right (le_of_lt hu_lt), max_eq_left (le_of_lt hu_lt)⟩
          · exact absurd (h1.trans h2.symm) hne_t
        have hpair_rest : ∀ b : ℕ, (rest.filter (fun x ↦ x.1 == b)).length = 0 ∨
            ∃ s₁ s₂ : ℝ, s₁ < s₂ ∧ (rest.filter (fun x ↦ x.1 == b)).Perm [(b, s₁), (b, s₂)] := by
          intro b
          by_cases hbb : b = b₁
          · subst hbb; left
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            exact fun z hz ↦ by simp [hnot_rest z hz]
          · have heq_f : (((b₁, t₁) :: (b₁, t₂) :: rest).filter (fun x ↦ x.1 == b)) =
                rest.filter (fun x ↦ x.1 == b) := by
              simp [show (b₁ == b) = false by simp [Ne.symm hbb]]
            simpa only [heq_f] using hpair b
        have hrec := ih rest.length (by simp at hlen; omega) rest hsort_r hpair_rest rfl
        dsimp only at hrec
        obtain ⟨hrt, hrlen, hrnd, hrb⟩ := hrec
        dsimp only
        simp only [List.length_cons] at hlen
        simp only [pairSortedCrossingsM, TimeM.ret_bind, TimeM.time_bind, time_tick1,
          TimeM.ret_pure, TimeM.time_pure, add_zero, List.length_cons, List.map_cons]
        refine ⟨by omega, by omega, List.nodup_cons.mpr ⟨?_, hrnd⟩, fun b ↦ ?_⟩
        · intro hmem
          obtain ⟨⟨b', s₁, s₂⟩, hm, rfl⟩ := List.mem_map.mp hmem
          have hne0 := (hrb b').2.mp ⟨s₁, s₂, hm⟩
          have hnil : rest.filter (fun z ↦ z.1 == b') = [] :=
            List.filter_eq_nil_iff.mpr (fun z hz ↦ by simp [hnot_rest z hz])
          rw [hnil] at hne0; exact hne0 rfl
        · by_cases hbb : b = b₁
          · subst hbb
            refine ⟨fun s₁ s₂ hm ↦ ?_, ?_⟩
            · rcases List.mem_cons.mp hm with heq | hrest_m
              · injection heq with _ hp; injection hp with h1 h2
                rw [h1, h2, hminmax.1, hminmax.2, hflt_b1]
                exact ⟨hu_lt, hpu⟩
              · exfalso
                have hne0 := (hrb b).2.mp ⟨s₁, s₂, hrest_m⟩
                have hnil : rest.filter (fun z ↦ z.1 == b) = [] :=
                  List.filter_eq_nil_iff.mpr (fun z hz ↦ by simp [hnot_rest z hz])
                rw [hnil] at hne0; exact hne0 rfl
            · constructor
              · intro _; rw [hflt_b1]; simp
              · intro _; exact ⟨min t₁ t₂, max t₁ t₂, by simp⟩
          · have heq_f : (((b₁, t₁) :: (b₁, t₂) :: rest).filter (fun x ↦ x.1 == b)) =
                rest.filter (fun x ↦ x.1 == b) := by
              simp [show (b₁ == b) = false by simp [Ne.symm hbb]]
            rw [heq_f]
            refine ⟨fun s₁ s₂ hm ↦ ?_, ?_⟩
            · rcases List.mem_cons.mp hm with heq | hrest_m
              · injection heq with hb'; exact absurd hb' hbb
              · exact (hrb b).1 s₁ s₂ hrest_m
            · constructor
              · rintro ⟨s₁, s₂, hm⟩
                rcases List.mem_cons.mp hm with heq | hrest_m
                · injection heq with hb'; exact absurd hb' hbb
                · exact (hrb b).2.mp ⟨s₁, s₂, hrest_m⟩
              · intro hne0
                obtain ⟨s₁, s₂, hrest_m⟩ := (hrb b).2.mpr hne0
                exact ⟨s₁, s₂, List.mem_cons_of_mem _ hrest_m⟩

/-- Builds the list of `blueLineRegion`s for a list of paired blue-line crossings in linear time. -/
noncomputable def buildBlueRegionsM (L : ℝ) :
    List (ℕ × ℝ × ℝ) → TimeM ℕ (List OrthoRegion)
  | [] => do tick1; pure []
  | (_, t₁, t₂) :: rest => do
    tick1
    let tl ← buildBlueRegionsM L rest
    pure (blueLineRegion L t₁ t₂ :: tl)

/-- Helper specification `buildBlueRegionsM_spec` for Section 7.2. -/
theorem buildBlueRegionsM_spec (L : ℝ) (ps : List (ℕ × ℝ × ℝ)) :
    (buildBlueRegionsM L ps).ret = ps.map (fun x ↦ blueLineRegion L x.2.1 x.2.2) ∧
    (buildBlueRegionsM L ps).time = ps.length + 1 := by
  induction ps with
  | nil => simp [buildBlueRegionsM]
  | cons x rest ih => simp [buildBlueRegionsM, ih]; omega

/-- Finds a non-vertical edge `(pStart, pEnd)` (`pStart.1 ≠ pEnd.1`) on face boundary `es` in
`O(|es|)` ticks. -/
noncomputable def findNonVertEdgeM (arr : Arrangement) :
    List ℕ → TimeM ℕ ((ℝ × ℝ) × (ℝ × ℝ))
  | [] => do tick1; pure ((0, 0), (1, 0))
  | e :: rest => do
    tick1
    let he := getEdge arr e
    if decProp (he.pStart.1 ≠ he.pEnd.1) then pure (he.pStart, he.pEnd)
    else findNonVertEdgeM arr rest

/-- Helper specification `findNonVertEdgeM_spec` for Section 7.2. -/
theorem findNonVertEdgeM_spec (arr : Arrangement) (es : List ℕ)
    (hex : ∃ e ∈ es, (getEdge arr e).pStart.1 ≠ (getEdge arr e).pEnd.1) :
    let res := findNonVertEdgeM arr es
    res.time ≤ es.length + 1 ∧
    ∃ e ∈ es, res.ret = ((getEdge arr e).pStart, (getEdge arr e).pEnd) ∧
      (getEdge arr e).pStart.1 ≠ (getEdge arr e).pEnd.1 := by
  induction es with
  | nil => obtain ⟨_, h, _⟩ := hex; cases h
  | cons e rest ih =>
    dsimp only; unfold findNonVertEdgeM
    simp only [TimeM.ret_bind, TimeM.time_bind, time_tick1, List.length_cons]
    by_cases hne : (getEdge arr e).pStart.1 ≠ (getEdge arr e).pEnd.1
    · simp only [(decProp_eq_true _).mpr hne, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure, add_zero]
      exact ⟨by omega, e, by simp, rfl, hne⟩
    · simp only [(decProp_eq_false _).mpr hne, Bool.false_eq_true, ↓reduceIte]
      have hex' : ∃ e' ∈ rest, (getEdge arr e').pStart.1 ≠ (getEdge arr e').pEnd.1 := by
        obtain ⟨e', hm, hne'⟩ := hex
        rcases List.mem_cons.mp hm with rfl | hr
        · exact absurd hne' hne
        · exact ⟨e', hr, hne'⟩
      obtain ⟨ht, e', hm', hret, hne'⟩ := ih hex'
      exact ⟨by omega, e', List.mem_cons_of_mem _ hm', hret, hne'⟩

/-- Finds a face vertex `v = (getEdge arr e).pStart` with `v.1 ≠ x0` in `O(|es|)` ticks. -/
noncomputable def findDiffXVertexM (arr : Arrangement) (x0 : ℝ) :
    List ℕ → TimeM ℕ (ℝ × ℝ)
  | [] => do tick1; pure (x0 + 1, 0)
  | e :: rest => do
    tick1
    let he := getEdge arr e
    if decProp (he.pStart.1 ≠ x0) then pure he.pStart
    else if decProp (he.pEnd.1 ≠ x0) then pure he.pEnd
    else findDiffXVertexM arr x0 rest

/-- Helper specification `findDiffXVertexM_spec` for Section 7.2. -/
theorem findDiffXVertexM_spec (arr : Arrangement) (x0 : ℝ) (es : List ℕ)
    (hex : ∃ e ∈ es, (getEdge arr e).pStart.1 ≠ (getEdge arr e).pEnd.1) :
    let res := findDiffXVertexM arr x0 es
    res.time ≤ es.length + 1 ∧
    res.ret.1 ≠ x0 ∧
    ∃ e ∈ es, res.ret = (getEdge arr e).pStart ∨ res.ret = (getEdge arr e).pEnd := by
  induction es with
  | nil => obtain ⟨_, h, _⟩ := hex; cases h
  | cons e rest ih =>
    dsimp only; unfold findDiffXVertexM
    simp only [TimeM.ret_bind, TimeM.time_bind, time_tick1, List.length_cons]
    by_cases h1 : (getEdge arr e).pStart.1 ≠ x0
    · simp only [(decProp_eq_true _).mpr h1, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure, add_zero]
      exact ⟨by omega, h1, e, by simp, Or.inl rfl⟩
    · simp only [(decProp_eq_false _).mpr h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : (getEdge arr e).pEnd.1 ≠ x0
      · simp only [(decProp_eq_true _).mpr h2, ↓reduceIte, TimeM.ret_pure, TimeM.time_pure,
          add_zero]
        exact ⟨by omega, h2, e, by simp, Or.inr rfl⟩
      · simp only [(decProp_eq_false _).mpr h2, Bool.false_eq_true, ↓reduceIte]
        push Not at h1 h2
        have hex' : ∃ e' ∈ rest, (getEdge arr e').pStart.1 ≠ (getEdge arr e').pEnd.1 := by
          obtain ⟨e', hm, hne'⟩ := hex
          rcases List.mem_cons.mp hm with rfl | hr
          · exact absurd (h1.trans h2.symm) hne'
          · exact ⟨e', hr, hne'⟩
        obtain ⟨ht, hne, e', hm', hor⟩ := ih hex'
        exact ⟨by omega, hne, e', List.mem_cons_of_mem _ hm', hor⟩

/-- Computes an explicit nudge step `ε ∈ (0, 1/2]` over `paired` in `O(|paired|)` ticks so that
moving `p₁` to `segLerp p₁ v ε` preserves every nonzero `lineSign Bstar[bIdx] p₁`. -/
noncomputable def computeNudgeEpsM (BstarArr : Array (ℝ × ℝ)) (p₁ v : ℝ × ℝ) :
    List (ℕ × ℝ × ℝ) → ℝ → TimeM ℕ ℝ
  | [], eps => do tick1; pure eps
  | (bIdx, _, _) :: rest, eps => do
    tick1
    let b := BstarArr.getD bIdx (0, 0)
    let s := lineSign b p₁
    let eps' := if decProp (s ≠ 0) then
        min eps (|s| / (2 * (|lineSign b v - s| + 1)))
      else eps
    computeNudgeEpsM BstarArr p₁ v rest eps'

/-- Helper specification `computeNudgeEpsM_spec` for Section 7.2. -/
theorem computeNudgeEpsM_spec (BstarArr : Array (ℝ × ℝ)) (p₁ v : ℝ × ℝ)
    (ps : List (ℕ × ℝ × ℝ)) (eps0 : ℝ) (heps0 : (0 : ℝ) < eps0) (hle0 : eps0 ≤ 1 / 2) :
    let res := computeNudgeEpsM BstarArr p₁ v ps eps0
    res.time = ps.length + 1 ∧
    (0 : ℝ) < res.ret ∧ res.ret ≤ eps0 ∧
    ∀ x ∈ ps,
      let b := BstarArr.getD x.1 (0, 0)
      lineSign b p₁ ≠ 0 →
      (0 : ℝ) < lineSign b p₁ * lineSign b (segLerp p₁ v res.ret) := by
  induction ps generalizing eps0 with
  | nil =>
    simp [computeNudgeEpsM, heps0]
  | cons x rest ih =>
    rcases x with ⟨bIdx, t₁, t₂⟩
    dsimp only; unfold computeNudgeEpsM
    simp only [TimeM.ret_bind, TimeM.time_bind, time_tick1, List.length_cons]
    set b := BstarArr.getD bIdx (0, 0)
    set s := lineSign b p₁
    set cand := |s| / (2 * (|lineSign b v - s| + 1))
    set eps' := if decProp (s ≠ 0) then min eps0 cand else eps0
    have heps'_pos : (0 : ℝ) < eps' := by
      dsimp only [eps']; split_ifs with h
      · have hnz : s ≠ 0 := (decProp_eq_true _).mp h
        have hpos_c : (0 : ℝ) < cand := by
          dsimp only [cand]; apply div_pos (abs_pos.mpr hnz)
          linarith [abs_nonneg (lineSign b v - s)]
        exact lt_min heps0 hpos_c
      · exact heps0
    have heps'_le : eps' ≤ eps0 := by
      dsimp only [eps']; split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    obtain ⟨ht, hpos, hle, hall⟩ := ih eps' heps'_pos (le_trans heps'_le hle0)
    refine ⟨by omega, hpos, le_trans hle heps'_le, fun y hy hnz ↦ ?_⟩
    rcases List.mem_cons.mp hy with rfl | hrest
    · have hdt : decProp (s ≠ 0) = true := (decProp_eq_true _).mpr hnz
      have heps_le_c : (computeNudgeEpsM BstarArr p₁ v rest eps').ret ≤ cand := by
        have h1 : eps' ≤ cand := by dsimp only [eps']; rw [hdt]; simp
        exact le_trans hle h1
      rw [lineSign_segLerp_eq]
      have hden : (0 : ℝ) < 2 * (|lineSign b v - s| + 1) := by
        linarith [abs_nonneg (lineSign b v - s)]
      have hstep_le : (computeNudgeEpsM BstarArr p₁ v rest eps').ret * |lineSign b v - s| ≤
          |s| / 2 := by
        have h1 : (computeNudgeEpsM BstarArr p₁ v rest eps').ret * |lineSign b v - s| ≤
            cand * (|lineSign b v - s| + 1) := by
          calc _ ≤ cand * |lineSign b v - s| :=
                mul_le_mul_of_nonneg_right heps_le_c (abs_nonneg _)
            _ ≤ cand * (|lineSign b v - s| + 1) := by
                have hc_nn : (0 : ℝ) ≤ cand := div_nonneg (abs_nonneg _) (le_of_lt hden)
                nlinarith
        have h2 : cand * (|lineSign b v - s| + 1) = |s| / 2 := by
          dsimp only [cand]
          have hne_d : |lineSign b v - s| + 1 ≠ 0 := by linarith [abs_nonneg (lineSign b v - s)]
          field_simp [hne_d]
        linarith
      have habs : |(computeNudgeEpsM BstarArr p₁ v rest eps').ret * (lineSign b v - s)| ≤
          |s| / 2 := by
        rw [abs_mul, abs_of_pos hpos]; exact hstep_le
      have hbd := abs_le.mp habs
      rcases lt_or_gt_of_ne hnz with hs | hs
      · rw [abs_of_neg hs] at hbd
        exact mul_pos_of_neg_of_neg hs (by linarith)
      · rw [abs_of_pos hs] at hbd
        exact mul_pos hs (by linarith)
    · exact hall y hrest hnz

/-- Nudges any parameter `s ∈ [0, 1]` on edge `a -- b` into the open interval `(0, 1)` while
preserving every nonzero `lineSign b (segLerp a b s)` for `b ∈ Bstar`. -/
theorem nudge_on_edge_open {Bstar : List (ℝ × ℝ)} {a b : ℝ × ℝ} {s : ℝ}
    (hs0 : (0 : ℝ) ≤ s) (hs1 : s ≤ 1) :
    ∃ s' : ℝ, (0 : ℝ) < s' ∧ s' < 1 ∧
      ∀ ℓ ∈ Bstar, lineSign ℓ (segLerp a b s) ≠ 0 →
        (0 : ℝ) < lineSign ℓ (segLerp a b s) * lineSign ℓ (segLerp a b s') := by
  classical
  set p := segLerp a b s
  let cands : Finset ℝ := insert (1 / 4)
    ((Bstar.toFinset.filter (fun ℓ ↦ lineSign ℓ p ≠ 0)).image
      (fun ℓ ↦ |lineSign ℓ p| / (2 * (|lineSign ℓ b - lineSign ℓ a| + 1))))
  have hne : cands.Nonempty := ⟨1 / 4, Finset.mem_insert_self _ _⟩
  set δ := cands.min' hne
  have hδ_pos : (0 : ℝ) < δ := by
    dsimp only [δ]
    have hmem := Finset.min'_mem cands hne
    rcases Finset.mem_insert.mp hmem with h | h
    · rw [h]; norm_num
    · obtain ⟨ℓ, hℓ, heq⟩ := Finset.mem_image.mp h
      have hnz := (Finset.mem_filter.mp hℓ).2
      rw [← heq]; apply div_pos (abs_pos.mpr hnz)
      linarith [abs_nonneg (lineSign ℓ b - lineSign ℓ a)]
  have hδ_le_q : δ ≤ 1 / 4 := Finset.min'_le cands (1 / 4) (Finset.mem_insert_self _ _)
  let s' : ℝ := if s < 1 / 2 then s + δ else s - δ
  have hs'_bounds : (0 : ℝ) < s' ∧ s' < 1 := by
    dsimp only [s']; split_ifs <;> constructor <;> linarith
  have hs'_diff : |s' - s| = δ := by
    dsimp only [s']; split_ifs
    · rw [add_sub_cancel_left, abs_of_pos hδ_pos]
    · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hδ_pos]
  refine ⟨s', hs'_bounds.1, hs'_bounds.2, fun ℓ hℓ hnz ↦ ?_⟩
  have hδ_le : δ ≤ |lineSign ℓ p| / (2 * (|lineSign ℓ b - lineSign ℓ a| + 1)) := by
    apply Finset.min'_le cands
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨ℓ, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hℓ, hnz⟩, rfl⟩)
  have hls_eq : lineSign ℓ (segLerp a b s') =
      lineSign ℓ p + (s' - s) * (lineSign ℓ b - lineSign ℓ a) := by
    rw [lineSign_segLerp_eq, lineSign_segLerp_eq]; ring
  rw [hls_eq]
  have habs : |(s' - s) * (lineSign ℓ b - lineSign ℓ a)| ≤ |lineSign ℓ p| / 2 := by
    rw [abs_mul, hs'_diff]
    have hden : (0 : ℝ) < |lineSign ℓ b - lineSign ℓ a| + 1 := by
      linarith [abs_nonneg (lineSign ℓ b - lineSign ℓ a)]
    calc δ * |lineSign ℓ b - lineSign ℓ a|
        ≤ (|lineSign ℓ p| / (2 * (|lineSign ℓ b - lineSign ℓ a| + 1))) *
            |lineSign ℓ b - lineSign ℓ a| := mul_le_mul_of_nonneg_right hδ_le (abs_nonneg _)
      _ ≤ (|lineSign ℓ p| / (2 * (|lineSign ℓ b - lineSign ℓ a| + 1))) *
            (|lineSign ℓ b - lineSign ℓ a| + 1) := by
          have hc_nn : (0 : ℝ) ≤ |lineSign ℓ p| / (2 * (|lineSign ℓ b - lineSign ℓ a| + 1)) :=
            div_nonneg (abs_nonneg _) (by linarith)
          nlinarith
      _ = |lineSign ℓ p| / 2 := by field_simp [ne_of_gt hden]
  have hbd := abs_le.mp habs
  rcases lt_or_gt_of_ne hnz with h | h
  · rw [abs_of_neg h] at hbd; exact mul_pos_of_neg_of_neg h (by linarith)
  · rw [abs_of_pos h] at hbd; exact mul_pos h (by linarith)

/-- Helper: `clog 2 (2 * M + 1)` bound when `M ≤ 40 * (n + 1)²`. -/
theorem clog_quad_le (n : ℕ) :
    Nat.clog 2 (80 * (n + 1) ^ 2 + 1) ≤ 2 * Nat.clog 2 (2 * n + 1) + 7 := by
  have h1 : 80 * (n + 1) ^ 2 + 1 ≤ 2 ^ 7 * (2 * n + 1) ^ 2 := by
    have ha : 80 * (n + 1) ^ 2 + 1 = 80 * n ^ 2 + 160 * n + 81 := by ring
    have hb : 2 ^ 7 * (2 * n + 1) ^ 2 = 512 * n ^ 2 + 512 * n + 128 := by ring
    omega
  have h2 : (2 * n + 1) ^ 2 ≤ (2 ^ Nat.clog 2 (2 * n + 1)) ^ 2 :=
    Nat.pow_le_pow_left (Nat.le_pow_clog (by omega : 1 < 2) _) 2
  have h3 : 80 * (n + 1) ^ 2 + 1 ≤ 2 ^ (2 * Nat.clog 2 (2 * n + 1) + 7) := by
    calc 80 * (n + 1) ^ 2 + 1 ≤ 2 ^ 7 * (2 * n + 1) ^ 2 := h1
      _ ≤ 2 ^ 7 * (2 ^ Nat.clog 2 (2 * n + 1)) ^ 2 := Nat.mul_le_mul_left _ h2
      _ = 2 ^ (2 * Nat.clog 2 (2 * n + 1) + 7) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
  calc Nat.clog 2 (80 * (n + 1) ^ 2 + 1)
      ≤ Nat.clog 2 (2 ^ (2 * Nat.clog 2 (2 * n + 1) + 7)) := Nat.clog_mono_right 2 h3
    _ = 2 * Nat.clog 2 (2 * n + 1) + 7 := Nat.clog_pow 2 _ (by omega : 1 < 2)

end Papers.arxiv_2401_02897
