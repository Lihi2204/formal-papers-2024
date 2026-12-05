module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayle Sigarreta, Hugo Cruz-Suarez, "Zagreb
   Connection indices on polyomino chains and random polyomino chains", arXiv:2405.12389 (v1),
   https://arxiv.org/abs/2405.12389. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_12389.Chain

/-!
# Chain Reversal Symmetry and One-Step Recurrences for Zagreb Connection Indices

This module establishes the reversal invariance of polyomino chain graphs under standard Lean
axioms, proves the local suffix-invariance of vertex two-hop counts near the terminal cell, and
formalizes the one-step recurrences for the first and second Zagreb connection indices:
* $ZC_1(PC_n) = ZC_1(PC_{n-1}) + g_1(L_{n-2}, L_{n-1}, L_n)$ for $n \ge 5$,
* $ZC_2(PC_n) = ZC_2(PC_{n-1}) + g_2(L_{n-3}, L_{n-2}, L_{n-1}, L_n)$ for $n \ge 6$,
together with sharp bounds, strict separation $g_1 < g_2$, and coordinatewise monotonicity of
$g_1$ and $g_2$.

## Main declarations

* `Papers.arxiv_2405_12389.g1`, `Papers.arxiv_2405_12389.g2`: local step increments for $ZC_1$
  and $ZC_2$.
* `Papers.arxiv_2405_12389.polyominoChainGraphReverseIso`,
  `Papers.arxiv_2405_12389.zc1Chain_reverse`, `Papers.arxiv_2405_12389.zc2Chain_reverse`:
  graph isomorphism $PC(L_3, \dots, L_n) \simeq_g PC(L_n, \dots, L_3)$ and reversal invariance of
  $ZC_1$ and $ZC_2$.
* `Papers.arxiv_2405_12389.zc1Chain_append`: one-step recurrence for $ZC_1$ ($n \ge 5$).
* `Papers.arxiv_2405_12389.zc2Chain_append`: one-step recurrence for $ZC_2$ ($n \ge 6$).
* `Papers.arxiv_2405_12389.g1_bounds`, `Papers.arxiv_2405_12389.g1_eq_32_iff`,
  `Papers.arxiv_2405_12389.g1_eq_50_iff`, `Papers.arxiv_2405_12389.g2_bounds`,
  `Papers.arxiv_2405_12389.g2_eq_48_iff`, `Papers.arxiv_2405_12389.g2_eq_75_iff`,
  `Papers.arxiv_2405_12389.g1_lt_g2`: extremal bounds and strict comparison of $g_1$ and $g_2$.

## Source correspondence

* `template.tex` (`arXiv:2405.12389v1`):
  * Section 2, Proof of Theorem `\label{t12}` (`L435–493`, Table `\ref{ta1}`,
    Eq. `\label{recursiveZ1}`): `g1`, `zc1Chain_append`.
  * Section 2, Proof of Theorem `\label{t13}` (`L564–585`, Eq. `\label{recursive-Z2}`):
    `g2`, `zc2Chain_append`.
  * Section 2, Proof of Proposition `\label{c1}` (`L822–824`), Proposition `\label{c2}` (`L828`),
    Remark `\label{re1}` (`L843–844`), Proof of Proposition `\label{p1d}` (`L878`,
    Remark `L927–930`): `zc1Chain_reverse`, `zc2Chain_reverse`, `g1_bounds`, `g2_bounds`,
    `g1_lt_g2`.

## Formalization Notes

None.
-/

public section

open Combinatorics.Grid SimpleGraph

namespace Papers.arxiv_2405_12389

/-! ### Step-Increment Functions `g1` and `g2` -/

/-- Step-increment function $g_1(a, b, c)$ for $ZC_1$ ($n \ge 5$, Eq. `(2.1)`):
$$g_1(a,b,c) = 34 + 14 I_{\{c=2\}} - 2 I_{\{a=1, b=c=2\}} + 2 I_{\{b=2\}} - 2 I_{\{a=b=1\}}.$$ -/
def g1 (a b c : LinkType) : ℕ :=
  34 + (if c = .two then 14 else 0) + (if b = .two then 2 else 0)
    - (if a = .one ∧ b = .two ∧ c = .two then 2 else 0)
    - (if a = .one ∧ b = .one then 2 else 0)

theorem g1_def (a b c : LinkType) :
    g1 a b c =
      34 + (if c = .two then 14 else 0) + (if b = .two then 2 else 0)
        - (if a = .one ∧ b = .two ∧ c = .two then 2 else 0)
        - (if a = .one ∧ b = .one then 2 else 0) := by
  unfold g1; rfl

/-- Real-valued cast of `g1` matching the indicator combination in Eq. `(2.1)`. -/
theorem natCast_g1 (a b c : LinkType) :
    (g1 a b c : ℝ) =
      34 + (if c = .two then 14 else 0) - (if a = .one ∧ b = .two ∧ c = .two then 2 else 0)
        + (if b = .two then 2 else 0) - (if a = .one ∧ b = .one then 2 else 0) := by
  cases a <;> cases b <;> cases c <;> norm_num [g1]

/-- Step-increment function $g_2(a, b, c, d)$ for $ZC_2$ ($n \ge 6$, Eq. `(2.6)`):
$$g_2(a,b,c,d) = 51 + 7 I_{\{c=2\}} + 17 I_{\{d=2\}} - I_{\{b=1,c=2\}} - I_{\{a=b=1\}}
  - 2 I_{\{b=c=1\}} + 2 I_{\{c=2,d=1\}} + 4 I_{\{c=1,d=2\}} - I_{\{a=c=1,b=d=2\}}
  - I_{\{a=1,b=c=2\}} - I_{\{a=b=1,d=2\}}.$$ -/
def g2 (a b c d : LinkType) : ℕ :=
  51 + (if c = .two then 7 else 0) + (if d = .two then 17 else 0)
    + (if c = .two ∧ d = .one then 2 else 0) + (if c = .one ∧ d = .two then 4 else 0)
    - (if b = .one ∧ c = .two then 1 else 0) - (if a = .one ∧ b = .one then 1 else 0)
    - (if b = .one ∧ c = .one then 2 else 0)
    - (if a = .one ∧ b = .two ∧ c = .one ∧ d = .two then 1 else 0)
    - (if a = .one ∧ b = .two ∧ c = .two then 1 else 0)
    - (if a = .one ∧ b = .one ∧ d = .two then 1 else 0)

theorem g2_def (a b c d : LinkType) :
    g2 a b c d =
      51 + (if c = .two then 7 else 0) + (if d = .two then 17 else 0)
        + (if c = .two ∧ d = .one then 2 else 0) + (if c = .one ∧ d = .two then 4 else 0)
        - (if b = .one ∧ c = .two then 1 else 0) - (if a = .one ∧ b = .one then 1 else 0)
        - (if b = .one ∧ c = .one then 2 else 0)
        - (if a = .one ∧ b = .two ∧ c = .one ∧ d = .two then 1 else 0)
        - (if a = .one ∧ b = .two ∧ c = .two then 1 else 0)
        - (if a = .one ∧ b = .one ∧ d = .two then 1 else 0) := by
  unfold g2; rfl

/-- Real-valued cast of `g2` matching the indicator combination in Eq. `(2.6)`. -/
theorem natCast_g2 (a b c d : LinkType) :
    (g2 a b c d : ℝ) =
      51 + (if c = .two then 7 else 0) + (if d = .two then 17 else 0)
        - (if b = .one ∧ c = .two then 1 else 0) - (if a = .one ∧ b = .one then 1 else 0)
        - (if b = .one ∧ c = .one then 2 else 0) + (if c = .two ∧ d = .one then 2 else 0)
        + (if c = .one ∧ d = .two then 4 else 0)
        - (if a = .one ∧ b = .two ∧ c = .one ∧ d = .two then 1 else 0)
        - (if a = .one ∧ b = .two ∧ c = .two then 1 else 0)
        - (if a = .one ∧ b = .one ∧ d = .two then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> norm_num [g2]

@[simp] theorem g1_111 : g1 .one .one .one = 32 := by decide
@[simp] theorem g1_112 : g1 .one .one .two = 46 := by decide
@[simp] theorem g1_121 : g1 .one .two .one = 36 := by decide
@[simp] theorem g1_122 : g1 .one .two .two = 48 := by decide
@[simp] theorem g1_211 : g1 .two .one .one = 34 := by decide
@[simp] theorem g1_212 : g1 .two .one .two = 48 := by decide
@[simp] theorem g1_221 : g1 .two .two .one = 36 := by decide
@[simp] theorem g1_222 : g1 .two .two .two = 50 := by decide

theorem g1_bounds (a b c : LinkType) : 32 ≤ g1 a b c ∧ g1 a b c ≤ 50 := by
  cases a <;> cases b <;> cases c <;> decide

theorem g1_eq_32_iff (a b c : LinkType) :
    g1 a b c = 32 ↔ a = .one ∧ b = .one ∧ c = .one := by
  cases a <;> cases b <;> cases c <;> decide

theorem g1_eq_50_iff (a b c : LinkType) :
    g1 a b c = 50 ↔ a = .two ∧ b = .two ∧ c = .two := by
  cases a <;> cases b <;> cases c <;> decide

theorem g2_bounds (a b c d : LinkType) : 48 ≤ g2 a b c d ∧ g2 a b c d ≤ 75 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem g2_eq_48_iff (a b c d : LinkType) :
    g2 a b c d = 48 ↔ a = .one ∧ b = .one ∧ c = .one ∧ d = .one := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem g2_eq_75_iff (a b c d : LinkType) :
    g2 a b c d = 75 ↔ a = .two ∧ b = .two ∧ c = .two ∧ d = .two := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem g1_lt_g2 (a b c d : LinkType) : g1 b c d < g2 a b c d := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem g1_mono_first (b c : LinkType) : g1 .one b c ≤ g1 .two b c := by
  cases b <;> cases c <;> decide

theorem g1_mono_second (a c : LinkType) : g1 a .one c ≤ g1 a .two c := by
  cases a <;> cases c <;> decide

theorem g1_lt_third (a b : LinkType) : g1 a b .one < g1 a b .two := by
  cases a <;> cases b <;> decide

theorem g2_mono_first (b c d : LinkType) : g2 .one b c d ≤ g2 .two b c d := by
  cases b <;> cases c <;> cases d <;> decide

theorem g2_mono_second (a c d : LinkType) : g2 a .one c d ≤ g2 a .two c d := by
  cases a <;> cases c <;> cases d <;> decide

theorem g2_lt_third (a b d : LinkType) : g2 a b .one d < g2 a b .two d := by
  cases a <;> cases b <;> cases d <;> decide

theorem g2_lt_fourth (a b c : LinkType) : g2 a b c .one < g2 a b c .two := by
  cases a <;> cases b <;> cases c <;> decide

/-! ### Grid Isometries of Cell-Corner Graphs and Chain Reversal -/

private def induceMapIso {P Q : Set (ℤ × ℤ)} (e : gridGraphZ2 ≃g gridGraphZ2)
    (hPQ : ∀ v, v ∈ P ↔ e v ∈ Q) :
    gridGraphZ2.induce P ≃g gridGraphZ2.induce Q where
  toFun u := ⟨e u.1, (hPQ u.1).mp u.2⟩
  invFun v := ⟨e.symm v.1, (hPQ (e.symm v.1)).mpr (by simp)⟩
  left_inv u := Subtype.ext (e.symm_apply_apply u.1)
  right_inv v := Subtype.ext (e.apply_symm_apply v.1)
  map_rel_iff' {u v} := by
    simp only [SimpleGraph.induce_adj]
    exact e.map_adj_iff

private def polyominoChainGraphIsoOfGridIso {l₁ l₂ : List LinkType}
    (e : gridGraphZ2 ≃g gridGraphZ2)
    (hV : ∀ v, v ∈ polyominoVertexFinset l₁ ↔ e v ∈ polyominoVertexFinset l₂) :
    polyominoChainGraph l₁ ≃g polyominoChainGraph l₂ := by
  have heq₁ := polyominoChainGraph_eq_induce l₁
  have heq₂ := polyominoChainGraph_eq_induce l₂
  refine SimpleGraph.Iso.refl.trans ?_
  rw [heq₁, heq₂]
  exact induceMapIso e hV

private def cellTransform (d : ChainDir) (t c : ℤ × ℤ) : ℤ × ℤ :=
  match d with
  | .east => (c.1 + t.1, c.2 + t.2)
  | .south => (-c.2 + t.1, -c.1 + t.2)

private def vertexTransformIso (d : ChainDir) (t : ℤ × ℤ) : gridGraphZ2 ≃g gridGraphZ2 :=
  match d with
  | .east => gridTranslateIso t
  | .south =>
    ((gridSwapIso.trans gridReflectXIso).trans gridReflectYIso).trans
      (gridTranslateIso (t.1 + 1, t.2 + 1))

private lemma vertexTransformIso_apply_east (t v : ℤ × ℤ) :
    vertexTransformIso .east t v = (v.1 + t.1, v.2 + t.2) := by
  simp [vertexTransformIso, gridTranslateIso_apply]
  rfl

private lemma vertexTransformIso_apply_south (t v : ℤ × ℤ) :
    vertexTransformIso .south t v = (-v.2 + t.1 + 1, -v.1 + t.2 + 1) := by
  simp only [vertexTransformIso, RelIso.trans_apply, gridTranslateIso_apply, gridReflectYIso_apply,
    gridReflectXIso_apply, gridSwapIso_apply]
  ext <;> simp <;> omega

private lemma mem_cellCorners_cellTransform (d : ChainDir) (t c v : ℤ × ℤ) :
    vertexTransformIso d t v ∈ cellCorners (cellTransform d t c) ↔ v ∈ cellCorners c := by
  cases d
  · rw [vertexTransformIso_apply_east]
    simp only [cellTransform, mem_cellCorners]
    omega
  · rw [vertexTransformIso_apply_south]
    simp only [cellTransform, mem_cellCorners]
    omega

private lemma cellsFrom_last (links : List LinkType) :
    (polyominoCells links)[(polyominoCells links).length - 1]'(by
      rw [polyominoCells_length]; omega) = (chainLastState links).1 := by
  induction links using List.reverseRecOn with
  | nil => simp [chainLastState_nil]
  | append_singleton ls L _ =>
    simp only [polyominoCells_append_singleton, List.length_append, List.length_singleton,
      Nat.add_sub_cancel, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]

private lemma polyominoCells_zero_local (links : List LinkType) :
    (polyominoCells links)[0]'(by rw [polyominoCells_length]; omega) = (0, 0) := by
  induction links using List.reverseRecOn with
  | nil => simp
  | append_singleton ls L ih =>
    simp only [polyominoCells_append_singleton]
    rw [List.getElem_append_left]
    exact ih

private lemma polyominoCells_diag_local (links : List LinkType) :
    ∀ (i : ℕ) (hi : i < (polyominoCells links).length),
      (polyominoCells links)[i].1 - (polyominoCells links)[i].2 = (i : ℤ) := by
  induction links using List.reverseRecOn with
  | nil =>
    intro i hi
    simp only [polyominoCells_nil, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp
  | append_singleton ls L ih =>
    intro i hi
    have hlen : (polyominoCells ls).length = ls.length + 2 := polyominoCells_length ls
    have hlt_or : i < (polyominoCells ls).length ∨ i = (polyominoCells ls).length := by
      rw [polyominoCells_length, List.length_append, List.length_singleton] at hi
      omega
    rcases hlt_or with hlt | heq
    · simp only [polyominoCells_append_singleton, List.getElem_append_left hlt]
      exact ih i hlt
    · subst heq
      simp only [polyominoCells_append_singleton, List.getElem_append_right le_rfl, Nat.sub_self,
        List.getElem_singleton]
      have hlast := cellsFrom_last ls
      have hprev := ih ((polyominoCells ls).length - 1) (by omega)
      rw [hlast] at hprev
      rw [chainLastState_append_singleton]
      rcases hdir : L.applyDir (chainLastState ls).2 with _ | _ <;> simp [hdir] <;> omega

private def cellsFrom (p : ℤ × ℤ) (d : ChainDir) : List LinkType → List (ℤ × ℤ)
  | [] => [p]
  | L :: ls =>
    let d' := L.applyDir d
    p :: cellsFrom (p.1 + d'.step.1, p.2 + d'.step.2) d' ls

private def stepPair (st : (ℤ × ℤ) × ChainDir) (x : LinkType) : (ℤ × ℤ) × ChainDir :=
  let dir' := x.applyDir st.2
  ((st.1.1 + dir'.step.1, st.1.2 + dir'.step.2), dir')

private lemma cellsFrom_append_singleton (p : ℤ × ℤ) (d : ChainDir) (ls : List LinkType)
    (L : LinkType) :
    cellsFrom p d (ls ++ [L]) =
      cellsFrom p d ls ++
        [let st := ls.foldl stepPair (p, d)
          let d' := L.applyDir st.2
          (st.1.1 + d'.step.1, st.1.2 + d'.step.2)] := by
  induction ls generalizing p d with
  | nil => simp [cellsFrom]
  | cons x xs ih =>
    simp only [List.cons_append, cellsFrom, List.foldl_cons, stepPair]
    rw [ih]

private lemma chainLastState_eq_foldl_stepPair (links : List LinkType) :
    chainLastState links = links.foldl stepPair ((1, 0), .east) := by
  induction links using List.reverseRecOn with
  | nil => simp [chainLastState_nil]
  | append_singleton ls L ih =>
    rw [chainLastState_append_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil,
      ← ih, stepPair]

private lemma polyominoCells_eq_cellsFrom (links : List LinkType) :
    polyominoCells links = (0, 0) :: cellsFrom (1, 0) .east links := by
  induction links using List.reverseRecOn with
  | nil => simp [cellsFrom]
  | append_singleton ls L ih =>
    rw [polyominoCells_append_singleton, ih, cellsFrom_append_singleton, List.cons_append,
      chainLastState_append_singleton, chainLastState_eq_foldl_stepPair]

private lemma polyominoCells_cons (L₀ : LinkType) (links : List LinkType) :
    polyominoCells (L₀ :: links) =
      (0, 0) :: (polyominoCells links).map
        (cellTransform (L₀.applyDir .east) (1, 0)) := by
  have hmap : ∀ (ls : List LinkType) (p : ℤ × ℤ) (d : ChainDir) (dir0 : ChainDir) (t : ℤ × ℤ),
      cellsFrom (cellTransform dir0 t p)
        (match dir0 with | .east => d | .south => d.turn) ls =
      (cellsFrom p d ls).map (cellTransform dir0 t) := by
    intro ls
    induction ls with
    | nil => intro p d dir0 t; simp [cellsFrom]
    | cons x xs ih =>
      intro p d dir0 t
      simp only [cellsFrom, List.map_cons]
      have hnext :
          (let d' := x.applyDir (match dir0 with | .east => d | .south => d.turn)
           ((cellTransform dir0 t p).1 + d'.step.1, (cellTransform dir0 t p).2 + d'.step.2)) =
          cellTransform dir0 t
            (let d' := x.applyDir d; (p.1 + d'.step.1, p.2 + d'.step.2)) ∧
          x.applyDir (match dir0 with | .east => d | .south => d.turn) =
            (match dir0 with | .east => x.applyDir d | .south => (x.applyDir d).turn) := by
        cases dir0 <;> cases d <;> cases x <;> simp [cellTransform] <;> omega
      congr 1
      rw [hnext.1, hnext.2, ih]
  rw [polyominoCells_eq_cellsFrom (L₀ :: links), polyominoCells_eq_cellsFrom links,
    cellsFrom, List.map_cons]
  cases L₀
  · simp only [LinkType.applyDir_one, ChainDir.step_east]
    have h := hmap links (1, 0) .east .east (1, 0)
    simpa [cellTransform] using h
  · simp only [LinkType.applyDir_two, ChainDir.turn_east, ChainDir.step_south]
    have h := hmap links (1, 0) .east .south (1, 0)
    simpa [cellTransform] using h

private lemma chainLastState_cons (L₀ : LinkType) (ls : List LinkType) :
    chainLastState (L₀ :: ls) =
      (cellTransform (L₀.applyDir .east) (1, 0) (chainLastState ls).1,
        match L₀.applyDir .east with
        | .east => (chainLastState ls).2
        | .south => (chainLastState ls).2.turn) := by
  have hcons := polyominoCells_cons L₀ ls
  have hlen_ls := polyominoCells_length ls
  have hlen_cons := polyominoCells_length (L₀ :: ls)
  have hlast1 := cellsFrom_last (L₀ :: ls)
  have hlast2 := cellsFrom_last ls
  have hdir : ∀ (xs : List LinkType) (d : ChainDir),
      (xs.foldl stepPair ((1, 0), d)).2 =
      match d with
      | .east => (chainLastState xs).2
      | .south => (chainLastState xs).2.turn := by
    intro xs
    induction xs using List.reverseRecOn with
    | nil => intro d; cases d <;> simp [chainLastState_nil]
    | append_singleton ys y ihy =>
      intro d
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, chainLastState_append_singleton,
        stepPair]
      dsimp only
      rw [ihy d]
      rcases hd' : d with _ | _ <;> rcases hy' : y with _ | _ <;>
        rcases hys : (chainLastState ys).2 with _ | _ <;> simp
  have hpos_indep : ∀ (xs : List LinkType) (p₁ p₂ : ℤ × ℤ) (d : ChainDir),
      (xs.foldl stepPair (p₁, d)).2 = (xs.foldl stepPair (p₂, d)).2 := by
    intro xs
    induction xs with
    | nil => simp
    | cons y ys ihys => intro p₁ p₂ d; exact ihys _ _ _
  apply Prod.ext
  · rw [← hlast1]
    have hget : (polyominoCells (L₀ :: ls))[(polyominoCells (L₀ :: ls)).length - 1]'(by
        rw [polyominoCells_length]; omega) =
        ((0, 0) :: (polyominoCells ls).map (cellTransform (L₀.applyDir .east) (1, 0)))[
          (polyominoCells ls).length]'(by simp) := by
      simp [hcons]
    rw [hget]
    have hget_cons :
        ((0, 0) :: (polyominoCells ls).map (cellTransform (L₀.applyDir .east) (1, 0)))[
          (polyominoCells ls).length]'(by simp) =
        ((polyominoCells ls).map (cellTransform (L₀.applyDir .east) (1, 0)))[
          (polyominoCells ls).length - 1]'(by rw [List.length_map, hlen_ls]; omega) := by
      have hpos : 0 < (polyominoCells ls).length := by rw [hlen_ls]; omega
      conv_lhs => enter [2]; rw [show (polyominoCells ls).length =
        ((polyominoCells ls).length - 1) + 1 by omega]
      simp
    rw [hget_cons, List.getElem_map, hlast2]
  · rw [chainLastState_eq_foldl_stepPair (L₀ :: ls), List.foldl_cons,
      hpos_indep ls _ (1, 0)]
    dsimp only [stepPair]
    exact hdir ls (L₀.applyDir .east)

private def reverseTransform (st : (ℤ × ℤ) × ChainDir) (c : ℤ × ℤ) : ℤ × ℤ :=
  match st.2 with
  | .east => (st.1.1 - c.1, st.1.2 - c.2)
  | .south => (c.2 - st.1.2, c.1 - st.1.1)

private def reverseVertexIso (st : (ℤ × ℤ) × ChainDir) : gridGraphZ2 ≃g gridGraphZ2 :=
  match st.2 with
  | .east =>
    ((gridReflectXIso.trans gridReflectYIso).trans (gridTranslateIso (st.1.1 + 1, st.1.2 + 1)))
  | .south =>
    (gridSwapIso.trans (gridTranslateIso (-st.1.2, -st.1.1)))

private lemma mem_cellCorners_reverseVertexIso (st : (ℤ × ℤ) × ChainDir) (c v : ℤ × ℤ) :
    reverseVertexIso st v ∈ cellCorners (reverseTransform st c) ↔ v ∈ cellCorners c := by
  rcases st with ⟨⟨sx, sy⟩, (_ | _)⟩
  · simp only [reverseVertexIso, reverseTransform, RelIso.trans_apply,
      gridReflectXIso_apply, gridReflectYIso_apply, gridTranslateIso_apply, mem_cellCorners]
    change (-v.1 + (sx + 1) = sx - c.1 ∨ -v.1 + (sx + 1) = sx - c.1 + 1) ∧
        (-v.2 + (sy + 1) = sy - c.2 ∨ -v.2 + (sy + 1) = sy - c.2 + 1) ↔ _
    omega
  · simp only [reverseVertexIso, reverseTransform, RelIso.trans_apply,
      gridSwapIso_apply, gridTranslateIso_apply, mem_cellCorners]
    change (v.2 + -sy = c.2 - sy ∨ v.2 + -sy = c.2 - sy + 1) ∧
        (v.1 + -sx = c.1 - sx ∨ v.1 + -sx = c.1 - sx + 1) ↔ _
    omega

private lemma polyominoCells_reverse (links : List LinkType) :
    polyominoCells links.reverse =
      ((polyominoCells links).reverse).map (reverseTransform (chainLastState links)) := by
  induction links with
  | nil =>
    simp [chainLastState_nil, reverseTransform]
  | cons L₀ ls ih =>
    rw [List.reverse_cons, polyominoCells_append_singleton, ih]
    have hcons := polyominoCells_cons L₀ ls
    have hlast_cons := chainLastState_cons L₀ ls
    rw [hcons, List.reverse_cons, List.map_append, ← List.map_reverse, List.map_map,
      List.map_singleton]
    congr 1
    · refine List.map_congr_left fun c _ ↦ ?_
      rw [hlast_cons]
      rcases hls : chainLastState ls with ⟨⟨sx, sy⟩, (_ | _)⟩ <;> cases L₀ <;>
        simp [reverseTransform, cellTransform, Function.comp] <;> omega
    · rw [chainLastState_append_singleton, hlast_cons]
      have hparity : ∀ xs : List LinkType,
          (chainLastState xs).2 = if xs.count .two % 2 = 0 then .east else .south := by
        intro xs
        induction xs using List.reverseRecOn with
        | nil => simp [chainLastState_nil]
        | append_singleton ys y ihy =>
          rw [chainLastState_append_singleton]
          dsimp only
          rw [ihy]
          cases y
          · have hc : ([LinkType.one] : List LinkType).count .two = 0 := rfl
            rw [List.count_append, hc, Nat.add_zero]
            simp
          · have hc : ([LinkType.two] : List LinkType).count .two = 1 := rfl
            rw [List.count_append, hc]
            simp only [LinkType.applyDir_two]
            rcases Nat.mod_two_eq_zero_or_one (ys.count .two) with h0 | h1
            · have hmod : (ys.count .two + 1) % 2 = 1 := by omega
              simp [h0, hmod]
            · have hmod : (ys.count .two + 1) % 2 = 0 := by omega
              simp [h1, hmod]
      have hdir_eq : (chainLastState ls.reverse).2 = (chainLastState ls).2 := by
        rw [hparity ls.reverse, hparity ls, List.count_reverse]
      have hpos_rev : (chainLastState ls.reverse).1 =
          reverseTransform (chainLastState ls) (0, 0) := by
        have hlast_rev := cellsFrom_last ls.reverse
        rw [← hlast_rev]
        simp only [ih, List.length_map, List.length_reverse, List.getElem_map,
          List.getElem_reverse]
        have hsub : (polyominoCells ls).length - 1 - ((polyominoCells ls).length - 1) = 0 :=
          Nat.sub_self _
        have h0 := polyominoCells_zero_local ls
        simp only [hsub, h0]
      dsimp only
      rw [hdir_eq, hpos_rev]
      rcases hls : chainLastState ls with ⟨⟨sx, sy⟩, (_ | _)⟩ <;> cases L₀ <;>
        simp [reverseTransform, cellTransform] <;> omega

/-- Graph isomorphism between a polyomino chain and its reversed link sequence
$PC(L_3, \dots, L_n) \simeq_g PC(L_n, \dots, L_3)$. -/
noncomputable def polyominoChainGraphReverseIso (links : List LinkType) :
    polyominoChainGraph links ≃g polyominoChainGraph links.reverse := by
  refine polyominoChainGraphIsoOfGridIso (reverseVertexIso (chainLastState links)) fun v ↦ ?_
  rw [polyominoVertexFinset_def, polyominoVertexFinset_def]
  have hcells : polyominoCellFinset links.reverse =
      (polyominoCellFinset links).image (reverseTransform (chainLastState links)) := by
    ext c
    simp only [mem_polyominoCellFinset, polyominoCells_reverse, List.mem_map, List.mem_reverse,
      Finset.mem_image]
  rw [hcells]
  simp only [Finset.mem_biUnion, Finset.mem_image, exists_exists_and_eq_and,
    mem_cellCorners_reverseVertexIso]

/-- Reversal symmetry of $ZC_1$: $ZC_1(PC(L_n, \dots, L_3)) = ZC_1(PC(L_3, \dots, L_n))$. -/
theorem zc1Chain_reverse (links : List LinkType) :
    zc1Chain links.reverse = zc1Chain links := by
  rw [zc1Chain_def, zc1Chain_def]
  exact (polyominoChainGraphReverseIso links).symm.firstZagrebConnectionIndexNat_eq

/-- Reversal symmetry of $ZC_2$: $ZC_2(PC(L_n, \dots, L_3)) = ZC_2(PC(L_3, \dots, L_n))$. -/
theorem zc2Chain_reverse (links : List LinkType) :
    zc2Chain links.reverse = zc2Chain links := by
  rw [zc2Chain_def, zc2Chain_def]
  exact (polyominoChainGraphReverseIso links).symm.secondZagrebConnectionIndexNat_eq

/-! ### Suffix Locality Under Dropping the Initial Cell -/

private lemma chainNeighbors_cellTransform (d : ChainDir) (t : ℤ × ℤ) (S : Finset (ℤ × ℤ))
    (u : ℤ × ℤ) :
    chainNeighbors (S.image (cellTransform d t)) (vertexTransformIso d t u) =
      (chainNeighbors S u).map (vertexTransformIso d t).toEquiv.toEmbedding := by
  ext w
  simp only [mem_chainNeighbors, Finset.mem_image, Finset.mem_map, Equiv.toEmbedding_apply,
    RelIso.coe_fn_toEquiv]
  constructor
  · rintro ⟨hadj, c', ⟨c, hc, rfl⟩, hu, hw⟩
    refine ⟨(vertexTransformIso d t).symm w, ?_, (vertexTransformIso d t).apply_symm_apply w⟩
    have hadj' : gridGraphZ2.Adj u ((vertexTransformIso d t).symm w) := by
      rw [← (vertexTransformIso d t).map_adj_iff, (vertexTransformIso d t).apply_symm_apply]
      exact hadj
    have hu' : u ∈ cellCorners c := (mem_cellCorners_cellTransform d t c u).mp hu
    have hw' : (vertexTransformIso d t).symm w ∈ cellCorners c := by
      rw [← mem_cellCorners_cellTransform d t c]
      simpa using hw
    exact ⟨hadj', c, hc, hu', hw'⟩
  · rintro ⟨u', ⟨hadj, c, hc, hu, hu'⟩, rfl⟩
    exact ⟨(vertexTransformIso d t).map_adj_iff.mpr hadj,
      cellTransform d t c, ⟨c, hc, rfl⟩,
      (mem_cellCorners_cellTransform d t c u).mpr hu,
      (mem_cellCorners_cellTransform d t c u').mpr hu'⟩

private lemma twoHopCount_cellTransform (d : ChainDir) (t : ℤ × ℤ) (S : Finset (ℤ × ℤ))
    (u : ℤ × ℤ) :
    twoHopCount (S.image (cellTransform d t)) (vertexTransformIso d t u) =
      twoHopCount S u := by
  let e := vertexTransformIso d t
  rw [twoHopCount_def, twoHopCount_def]
  refine Finset.card_bij (fun x _ ↦ e.symm x) (fun x hx ↦ ?_)
    (fun x₁ _ x₂ _ h ↦ e.symm.injective h) (fun w hw ↦ ?_)
  · simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, not_or] at hx ⊢
    obtain ⟨⟨y, hy, hyx⟩, hxu, hxN⟩ := hx
    rw [chainNeighbors_cellTransform, Finset.mem_map] at hy
    obtain ⟨y₀, hy₀, hyy₀⟩ := hy
    change e y₀ = y at hyy₀
    subst hyy₀
    rw [chainNeighbors_cellTransform, Finset.mem_map] at hyx
    obtain ⟨x₀, hx₀, hxx₀⟩ := hyx
    change e x₀ = x at hxx₀
    subst hxx₀
    rw [e.symm_apply_apply]
    refine ⟨⟨y₀, hy₀, hx₀⟩, fun h ↦ hxu (congrArg e h), fun hx₀N ↦ hxN ?_⟩
    rw [chainNeighbors_cellTransform, Finset.mem_map]
    exact ⟨x₀, hx₀N, rfl⟩
  · simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, not_or] at hw ⊢
    obtain ⟨⟨y, hy, hyw⟩, hwu, hwN⟩ := hw
    refine ⟨e w, ⟨⟨e y, ?_, ?_⟩, fun h ↦ hwu (e.injective h), ?_⟩, e.symm_apply_apply w⟩
    · rw [chainNeighbors_cellTransform, Finset.mem_map]
      exact ⟨y, hy, rfl⟩
    · rw [chainNeighbors_cellTransform, Finset.mem_map]
      exact ⟨w, hyw, rfl⟩
    · intro hz
      rw [chainNeighbors_cellTransform, Finset.mem_map] at hz
      obtain ⟨z, hz, hzw⟩ := hz
      exact hwN ((e.injective hzw) ▸ hz)

private lemma cellCorners_zero_diag {v : ℤ × ℤ} (hv : v ∈ cellCorners (0, 0)) :
    -1 ≤ v.1 - v.2 ∧ v.1 - v.2 ≤ 1 := by
  rw [mem_cellCorners] at hv
  omega

private lemma cellCorners_diag_bounds {c v : ℤ × ℤ} (hv : v ∈ cellCorners c) :
    c.1 - c.2 - 1 ≤ v.1 - v.2 ∧ v.1 - v.2 ≤ c.1 - c.2 + 1 := by
  rw [mem_cellCorners] at hv
  omega

private lemma gridGraphZ2_adj_diag_diff {u v : ℤ × ℤ} (h : gridGraphZ2.Adj u v) :
    -1 ≤ (u.1 - u.2) - (v.1 - v.2) ∧ (u.1 - u.2) - (v.1 - v.2) ≤ 1 := by
  rw [gridGraphZ2_adj_iff] at h
  rcases h with ⟨hx, hy | hy⟩ | ⟨hy, hx | hx⟩ <;> omega

private lemma chainNeighbors_insert_zero_of_diag_gt {S : Finset (ℤ × ℤ)} {u : ℤ × ℤ}
    (hu : 2 ≤ u.1 - u.2) :
    chainNeighbors (insert (0, 0) S) u = chainNeighbors S u := by
  ext w
  simp only [mem_chainNeighbors, Finset.mem_insert]
  refine and_congr_right fun _ ↦ ⟨?_, fun ⟨c, hc, hcu, hcw⟩ ↦ ⟨c, Or.inr hc, hcu, hcw⟩⟩
  rintro ⟨c, rfl | hc, hcu, hcw⟩
  · have hb := cellCorners_zero_diag hcu
    omega
  · exact ⟨c, hc, hcu, hcw⟩

private lemma twoHopCount_insert_zero_of_diag_ge_three {S : Finset (ℤ × ℤ)} {u : ℤ × ℤ}
    (hu : 3 ≤ u.1 - u.2) :
    twoHopCount (insert (0, 0) S) u = twoHopCount S u := by
  have hN1 : chainNeighbors (insert (0, 0) S) u = chainNeighbors S u :=
    chainNeighbors_insert_zero_of_diag_gt (by omega)
  rw [twoHopCount_def, twoHopCount_def, hN1]
  congr 2
  refine Finset.biUnion_congr rfl fun x hx ↦ ?_
  have hadj : gridGraphZ2.Adj u x := (mem_chainNeighbors.mp hx).1
  have hdiff := gridGraphZ2_adj_diag_diff hadj
  exact chainNeighbors_insert_zero_of_diag_gt (by omega)

/-! ### Step Difference Identities and One-Step Recurrences -/

private lemma polyominoCellFinset_cons (L₀ : LinkType) (ls : List LinkType) :
    polyominoCellFinset (L₀ :: ls) =
      insert (0, 0) ((polyominoCellFinset ls).image
        (cellTransform (L₀.applyDir .east) (1, 0))) := by
  ext c
  simp only [mem_polyominoCellFinset, polyominoCells_cons, List.mem_cons, List.mem_map,
    Finset.mem_insert, Finset.mem_image]

private lemma polyominoCellFinset_append_singleton (ls : List LinkType) (c : LinkType) :
    polyominoCellFinset (ls ++ [c]) =
      insert (chainLastState (ls ++ [c])).1 (polyominoCellFinset ls) := by
  ext x
  simp only [mem_polyominoCellFinset, polyominoCells_append_singleton, List.mem_append,
    List.mem_singleton, Finset.mem_insert, or_comm]

private lemma chainLastState_diag (ls : List LinkType) :
    (chainLastState ls).1.1 - (chainLastState ls).1.2 = (ls.length + 1 : ℤ) := by
  have hlast := cellsFrom_last ls
  have hdiag := polyominoCells_diag_local ls ((polyominoCells ls).length - 1)
    (by rw [polyominoCells_length]; omega)
  rw [hlast, polyominoCells_length] at hdiag
  omega

private lemma cellTransform_diag (d : ChainDir) (c : ℤ × ℤ) :
    (cellTransform d (1, 0) c).1 - (cellTransform d (1, 0) c).2 = c.1 - c.2 + 1 := by
  cases d <;> simp [cellTransform] <;> omega

private lemma vertexTransformIso_diag (d : ChainDir) (v : ℤ × ℤ) :
    (vertexTransformIso d (1, 0) v).1 - (vertexTransformIso d (1, 0) v).2 = v.1 - v.2 + 1 := by
  cases d
  · rw [vertexTransformIso_apply_east]; omega
  · rw [vertexTransformIso_apply_south]; omega

private lemma twoHopCount_unchanged_far (ls : List LinkType) (c : LinkType) {v : ℤ × ℤ}
    (hv : v.1 - v.2 ≤ (ls.length : ℤ) - 1) :
    twoHopCount (polyominoCellFinset (ls ++ [c])) v =
      twoHopCount (polyominoCellFinset ls) v := by
  have hnew_diag : (chainLastState (ls ++ [c])).1.1 - (chainLastState (ls ++ [c])).1.2 =
      (ls.length + 2 : ℤ) := by
    have hd := chainLastState_diag (ls ++ [c])
    simp only [List.length_append, List.length_singleton] at hd
    omega
  have hN_eq : ∀ {u : ℤ × ℤ}, u.1 - u.2 ≤ (ls.length : ℤ) →
      chainNeighbors (polyominoCellFinset (ls ++ [c])) u =
        chainNeighbors (polyominoCellFinset ls) u := by
    intro u hu
    rw [polyominoCellFinset_append_singleton]
    ext w
    simp only [mem_chainNeighbors, Finset.mem_insert]
    refine and_congr_right fun _ ↦ ⟨?_, fun ⟨q, hq, hqu, hqw⟩ ↦ ⟨q, Or.inr hq, hqu, hqw⟩⟩
    rintro ⟨q, rfl | hq, hqu, hqw⟩
    · have hb := cellCorners_diag_bounds hqu
      omega
    · exact ⟨q, hq, hqu, hqw⟩
  have h1 : chainNeighbors (polyominoCellFinset (ls ++ [c])) v =
      chainNeighbors (polyominoCellFinset ls) v := hN_eq (by omega)
  rw [twoHopCount_def, twoHopCount_def, h1]
  congr 2
  refine Finset.biUnion_congr rfl fun x hx ↦ ?_
  have hadj : gridGraphZ2.Adj v x := (mem_chainNeighbors.mp hx).1
  have hdiff := gridGraphZ2_adj_diag_diff hadj
  exact hN_eq (by omega)

private lemma not_mem_vertexFinset_of_far (ls : List LinkType) (c : LinkType) {v : ℤ × ℤ}
    (hv : v ∈ polyominoVertexFinset (ls ++ [c]))
    (hnot : v ∉ polyominoVertexFinset ls) :
    (ls.length : ℤ) ≤ v.1 - v.2 := by
  obtain ⟨q, hq, hvq⟩ := mem_polyominoVertexFinset.mp hv
  rw [polyominoCellFinset_append_singleton, Finset.mem_insert] at hq
  rcases hq with rfl | hq
  · have hb := cellCorners_diag_bounds hvq
    have hd := chainLastState_diag (ls ++ [c])
    simp only [List.length_append, List.length_singleton] at hd
    omega
  · exact absurd (mem_polyominoVertexFinset.mpr ⟨q, hq, hvq⟩) hnot

private lemma zc1Chain_step_band (ls : List LinkType) (c : LinkType) :
    zc1Chain (ls ++ [c]) +
        ∑ v ∈ (polyominoVertexFinset ls).filter (fun v ↦ (ls.length : ℤ) ≤ v.1 - v.2),
          twoHopCount (polyominoCellFinset ls) v ^ 2 =
      zc1Chain ls +
        ∑ v ∈ (polyominoVertexFinset (ls ++ [c])).filter (fun v ↦ (ls.length : ℤ) ≤ v.1 - v.2),
          twoHopCount (polyominoCellFinset (ls ++ [c])) v ^ 2 := by
  have hsum_zc1 : ∀ l : List LinkType,
      zc1Chain l = ∑ v ∈ polyominoVertexFinset l, twoHopCount (polyominoCellFinset l) v ^ 2 := by
    intro l
    rw [zc1Chain_def, firstZagrebConnectionIndexNat_def, Finset.univ_eq_attach]
    refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans (Finset.sum_attach _ _)
    rw [secondDegree_polyominoChainGraph]
  rw [hsum_zc1 (ls ++ [c]), hsum_zc1 ls]
  let P : ℤ × ℤ → Prop := fun v ↦ (ls.length : ℤ) ≤ v.1 - v.2
  have hsplit1 := (Finset.sum_filter_add_sum_filter_not (polyominoVertexFinset (ls ++ [c])) P
    (fun v ↦ twoHopCount (polyominoCellFinset (ls ++ [c])) v ^ 2)).symm
  have hsplit2 := (Finset.sum_filter_add_sum_filter_not (polyominoVertexFinset ls) P
    (fun v ↦ twoHopCount (polyominoCellFinset ls) v ^ 2)).symm
  have hlow_eq :
      ∑ v ∈ (polyominoVertexFinset (ls ++ [c])).filter (fun v ↦ ¬ P v),
          twoHopCount (polyominoCellFinset (ls ++ [c])) v ^ 2 =
        ∑ v ∈ (polyominoVertexFinset ls).filter (fun v ↦ ¬ P v),
          twoHopCount (polyominoCellFinset ls) v ^ 2 := by
    have hset : (polyominoVertexFinset (ls ++ [c])).filter (fun v ↦ ¬ P v) =
        (polyominoVertexFinset ls).filter (fun v ↦ ¬ P v) := by
      ext v
      simp only [Finset.mem_filter, P]
      constructor
      · rintro ⟨hv, hlt⟩
        refine ⟨?_, hlt⟩
        by_contra hnot
        exact hlt (not_mem_vertexFinset_of_far ls c hv hnot)
      · rintro ⟨hv, hlt⟩
        refine ⟨?_, hlt⟩
        obtain ⟨q, hq, hvq⟩ := mem_polyominoVertexFinset.mp hv
        exact mem_polyominoVertexFinset.mpr ⟨q, by
          rw [polyominoCellFinset_append_singleton]; exact Finset.mem_insert_of_mem hq, hvq⟩
    rw [hset]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp only [Finset.mem_filter, P] at hv
    rw [twoHopCount_unchanged_far ls c (by omega)]
  dsimp only [P] at hsplit1 hsplit2 hlow_eq
  omega

private lemma filter_band_cons_map (L₀ : LinkType) (ls : List LinkType) (r : ℤ)
    (hr : 1 ≤ (ls.length : ℤ) - r) :
    ((polyominoVertexFinset ls).filter (fun v ↦ (ls.length : ℤ) - r ≤ v.1 - v.2)).map
        (vertexTransformIso (L₀.applyDir .east) (1, 0)).toEquiv.toEmbedding =
      (polyominoVertexFinset (L₀ :: ls)).filter
        (fun v ↦ ((L₀ :: ls).length : ℤ) - r ≤ v.1 - v.2) := by
  let e := vertexTransformIso (L₀.applyDir .east) (1, 0)
  have hlen : ((L₀ :: ls).length : ℤ) = (ls.length : ℤ) + 1 := by simp
  ext w
  simp only [Finset.mem_map, Finset.mem_filter, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
  constructor
  · rintro ⟨u, ⟨huV, hudiag⟩, rfl⟩
    have hd := vertexTransformIso_diag (L₀.applyDir .east) u
    refine ⟨?_, by omega⟩
    obtain ⟨q, hq, huq⟩ := mem_polyominoVertexFinset.mp huV
    refine mem_polyominoVertexFinset.mpr ⟨cellTransform (L₀.applyDir .east) (1, 0) q, ?_,
      (mem_cellCorners_cellTransform _ _ q u).mpr huq⟩
    rw [polyominoCellFinset_cons]
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
  · rintro ⟨hwV, hwdiag⟩
    refine ⟨e.symm w, ⟨?_, ?_⟩, e.apply_symm_apply w⟩
    · obtain ⟨q, hq, hwq⟩ := mem_polyominoVertexFinset.mp hwV
      rw [polyominoCellFinset_cons, Finset.mem_insert] at hq
      rcases hq with rfl | hq
      · have hb := cellCorners_zero_diag hwq
        omega
      · obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp hq
        refine mem_polyominoVertexFinset.mpr ⟨q₀, hq₀, ?_⟩
        rw [← mem_cellCorners_cellTransform (L₀.applyDir .east) (1, 0) q₀]
        simpa [e] using hwq
    · have hd := vertexTransformIso_diag (L₀.applyDir .east) (e.symm w)
      have hew : vertexTransformIso (L₀.applyDir .east) (1, 0) (e.symm w) = w :=
        e.apply_symm_apply w
      rw [hew] at hd
      omega

/-- **One-step recurrence for $ZC_1$** ($n \ge 5$): appending link $c = L_n$ after a link sequence
ending in $(a, b) = (L_{n-2}, L_{n-1})$ increments $ZC_1$ by $g_1(a, b, c)$. -/
theorem zc1Chain_append (pre : List LinkType) (a b c : LinkType) :
    zc1Chain (pre ++ [a, b, c]) = zc1Chain (pre ++ [a, b]) + g1 a b c := by
  induction pre with
  | nil =>
    cases a <;> cases b <;> cases c <;>
      simp [zc1Chain_four_11, zc1Chain_four_12, zc1Chain_four_21, zc1Chain_four_22,
        zc1Chain_five_111, zc1Chain_five_112, zc1Chain_five_121, zc1Chain_five_122,
        zc1Chain_five_211, zc1Chain_five_212, zc1Chain_five_221, zc1Chain_five_222]
  | cons L₀ ps ih =>
    simp only [List.cons_append] at ih ⊢
    let ls1 := ps ++ [a, b]
    let ls2 := L₀ :: ls1
    have hlen1 : ls1.length = ps.length + 2 := by simp [ls1]
    have hband1 := zc1Chain_step_band ls1 c
    have hband2 := zc1Chain_step_band ls2 c
    let e := vertexTransformIso (L₀.applyDir .east) (1, 0)
    have hlow_eq :
        (∑ v ∈ (polyominoVertexFinset ls2).filter (fun v ↦ (ls2.length : ℤ) ≤ v.1 - v.2),
            twoHopCount (polyominoCellFinset ls2) v ^ 2) =
          ∑ v ∈ (polyominoVertexFinset ls1).filter (fun v ↦ (ls1.length : ℤ) ≤ v.1 - v.2),
            twoHopCount (polyominoCellFinset ls1) v ^ 2 := by
      have hset := filter_band_cons_map L₀ ls1 0 (by simp [ls1]; omega)
      simp only [sub_zero] at hset
      change _ = (polyominoVertexFinset ls2).filter (fun v ↦ (ls2.length : ℤ) ≤ v.1 - v.2) at hset
      rw [← hset, Finset.sum_map]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      simp only [Finset.mem_filter] at hu
      have hediag : 3 ≤ (e u).1 - (e u).2 := by
        have hd := vertexTransformIso_diag (L₀.applyDir .east) u
        change (e u).1 - (e u).2 = u.1 - u.2 + 1 at hd
        omega
      dsimp only [ls2, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
      rw [polyominoCellFinset_cons, twoHopCount_insert_zero_of_diag_ge_three hediag,
        twoHopCount_cellTransform]
    have hhigh_eq :
        (∑ v ∈ (polyominoVertexFinset (ls2 ++ [c])).filter (fun v ↦ (ls2.length : ℤ) ≤ v.1 - v.2),
            twoHopCount (polyominoCellFinset (ls2 ++ [c])) v ^ 2) =
          ∑ v ∈ (polyominoVertexFinset (ls1 ++ [c])).filter (fun v ↦ (ls1.length : ℤ) ≤ v.1 - v.2),
            twoHopCount (polyominoCellFinset (ls1 ++ [c])) v ^ 2 := by
      have hls2c : ls2 ++ [c] = L₀ :: (ls1 ++ [c]) := rfl
      have hset_raw := filter_band_cons_map L₀ (ls1 ++ [c]) 1 (by simp [ls1]; omega)
      have hf1 : (polyominoVertexFinset (ls1 ++ [c])).filter
            (fun v ↦ ((ls1 ++ [c]).length : ℤ) - 1 ≤ v.1 - v.2) =
          (polyominoVertexFinset (ls1 ++ [c])).filter (fun v ↦ (ls1.length : ℤ) ≤ v.1 - v.2) := by
        refine Finset.filter_congr fun v _ ↦ ?_; simp
      have hf2 : (polyominoVertexFinset (L₀ :: (ls1 ++ [c]))).filter
            (fun v ↦ ((L₀ :: (ls1 ++ [c])).length : ℤ) - 1 ≤ v.1 - v.2) =
          (polyominoVertexFinset (ls2 ++ [c])).filter (fun v ↦ (ls2.length : ℤ) ≤ v.1 - v.2) := by
        rw [hls2c]
        refine Finset.filter_congr fun v _ ↦ ?_
        have hl : ((L₀ :: (ls1 ++ [c])).length : ℤ) = (ls2.length : ℤ) + 1 := by
          simp [ls2, ls1]; omega
        omega
      rw [hf1, hf2] at hset_raw
      rw [← hset_raw, Finset.sum_map]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      simp only [Finset.mem_filter] at hu
      have hediag : 3 ≤ (e u).1 - (e u).2 := by
        have hd := vertexTransformIso_diag (L₀.applyDir .east) u
        change (e u).1 - (e u).2 = u.1 - u.2 + 1 at hd
        omega
      dsimp only [Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
      rw [hls2c, polyominoCellFinset_cons, twoHopCount_insert_zero_of_diag_ge_three hediag,
        twoHopCount_cellTransform]
    have hls1_c : ls1 ++ [c] = ps ++ [a, b, c] := by simp [ls1]
    have hls2_c : ls2 ++ [c] = L₀ :: (ps ++ [a, b, c]) := by simp [ls2, ls1]
    have hls1_def : ls1 = ps ++ [a, b] := rfl
    have hls2_def : ls2 = L₀ :: (ps ++ [a, b]) := rfl
    rw [hlow_eq, hhigh_eq, hls1_c, hls2_c, hls2_def] at hband2
    rw [hls1_c, hls1_def] at hband1
    dsimp only [ls1, ls2] at hband1 hband2
    omega

private lemma two_mul_zc2Chain_eq_dir_sum (links : List LinkType) :
    2 * zc2Chain links =
      ∑ u ∈ polyominoVertexFinset links,
        ∑ v ∈ chainNeighbors (polyominoCellFinset links) u,
          twoHopCount (polyominoCellFinset links) u *
            twoHopCount (polyominoCellFinset links) v := by
  classical
  let G := polyominoChainGraph links
  rw [zc2Chain_def, secondZagrebConnectionIndexNat_def]
  let f : polyominoVertexFinset links → polyominoVertexFinset links → ℕ :=
    fun u v ↦ G.secondDegree u * G.secondDegree v
  have hf : ∀ u v, f u v = f v u := fun u v ↦ Nat.mul_comm _ _
  have hdart :
      2 * ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun u v ↦ G.secondDegree u * G.secondDegree v,
            fun _ _ ↦ Nat.mul_comm _ _⟩ e =
        ∑ u : polyominoVertexFinset links, ∑ v ∈ G.neighborFinset u, f u v := by
    have h1 :
        (∑ d : G.Dart, (f d.fst d.snd : ℝ)) =
          2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (f u v : ℝ),
            fun u v ↦ congrArg Nat.cast (hf u v)⟩ e := by
      have hfib : ∀ e ∈ G.edgeFinset,
          ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e), (f d.fst d.snd : ℝ) =
            2 * Sym2.lift ⟨fun u v ↦ (f u v : ℝ), fun u v ↦ congrArg Nat.cast (hf u v)⟩ e := by
        intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := G.mem_edgeFinset.mp he
          have hne : u ≠ v := G.ne_of_adj huv
          let d₁ : G.Dart := ⟨(u, v), huv⟩
          let d₂ : G.Dart := ⟨(v, u), huv.symm⟩
          have hd12 : d₁ ≠ d₂ := fun h ↦ hne (congrArg (fun d : G.Dart ↦ d.fst) h)
          have hset : Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(u, v)) = {d₁, d₂} := by
            ext d
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Dart.edge, Sym2.eq_iff, d₁, d₂, Dart.ext_iff, Prod.ext_iff]
          rw [hset, Finset.sum_pair hd12]
          simp [d₁, d₂, hf u v, two_mul]
      rw [← Finset.sum_fiberwise_of_maps_to (t := G.edgeFinset) (g := Dart.edge)
        (fun d _ ↦ G.mem_edgeFinset.mpr d.adj), Finset.mul_sum]
      exact Finset.sum_congr rfl hfib
    have h2 :
        (∑ d : G.Dart, (f d.fst d.snd : ℝ)) =
          ∑ u : polyominoVertexFinset links, ∑ v ∈ G.neighborFinset u, (f u v : ℝ) := by
      rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ) (g := fun d : G.Dart ↦ d.fst)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      refine Finset.sum_bij (fun d _ ↦ d.snd) (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ h ↦ ?_)
        (fun v hv ↦ ⟨⟨(u, v), (G.mem_neighborFinset u v).mp hv⟩, by simp, rfl⟩) (fun d hd ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        exact (G.mem_neighborFinset u d.snd).mpr (hd ▸ d.adj)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd₁ hd₂
        ext <;> simp [hd₁, hd₂, h]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
        simp [hd]
    have hcast :
        (2 * ∑ e ∈ G.edgeFinset,
            Sym2.lift ⟨fun u v ↦ G.secondDegree u * G.secondDegree v,
              fun _ _ ↦ Nat.mul_comm _ _⟩ e : ℝ) =
          2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ (f u v : ℝ),
            fun u v ↦ congrArg Nat.cast (hf u v)⟩ e := by
      rw [Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ u v => simp [f]
    have htot :
        (2 * ∑ e ∈ G.edgeFinset,
            Sym2.lift ⟨fun u v ↦ G.secondDegree u * G.secondDegree v,
              fun _ _ ↦ Nat.mul_comm _ _⟩ e : ℝ) =
          ∑ u : polyominoVertexFinset links, ∑ v ∈ G.neighborFinset u, (f u v : ℝ) := by
      rw [hcast, ← h1, h2]
    exact_mod_cast htot
  rw [hdart, Finset.univ_eq_attach]
  refine (Finset.sum_congr rfl fun u _ ↦ ?_).trans (Finset.sum_attach _ _)
  have hmap :
      (G.neighborFinset u).map (Function.Embedding.subtype (· ∈ polyominoVertexFinset links)) =
        chainNeighbors (polyominoCellFinset links) u.1 := by
    ext w
    simp only [Finset.mem_map, SimpleGraph.mem_neighborFinset, polyominoChainGraph_adj,
      Function.Embedding.coe_subtype, Subtype.exists, mem_chainNeighbors, G]
    constructor
    · rintro ⟨w', _, ⟨hadj, c, hc, hu, hw⟩, rfl⟩
      exact ⟨hadj, c, hc, hu, hw⟩
    · rintro ⟨hadj, c, hc, hu, hw⟩
      exact ⟨w, mem_polyominoVertexFinset.mpr ⟨c, hc, hw⟩, ⟨hadj, c, hc, hu, hw⟩, rfl⟩
  rw [← hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp [f, G, secondDegree_polyominoChainGraph]

private lemma two_mul_zc2Chain_step_band (ls : List LinkType) (c : LinkType) :
    2 * zc2Chain (ls ++ [c]) +
        ∑ u ∈ (polyominoVertexFinset ls).filter (fun v ↦ (ls.length : ℤ) - 1 ≤ v.1 - v.2),
          ∑ v ∈ chainNeighbors (polyominoCellFinset ls) u,
            twoHopCount (polyominoCellFinset ls) u *
              twoHopCount (polyominoCellFinset ls) v =
      2 * zc2Chain ls +
        ∑ u ∈ (polyominoVertexFinset (ls ++ [c])).filter (fun v ↦ (ls.length : ℤ) - 1 ≤ v.1 - v.2),
          ∑ v ∈ chainNeighbors (polyominoCellFinset (ls ++ [c])) u,
            twoHopCount (polyominoCellFinset (ls ++ [c])) u *
              twoHopCount (polyominoCellFinset (ls ++ [c])) v := by
  rw [two_mul_zc2Chain_eq_dir_sum (ls ++ [c]), two_mul_zc2Chain_eq_dir_sum ls]
  let P : ℤ × ℤ → Prop := fun v ↦ (ls.length : ℤ) - 1 ≤ v.1 - v.2
  let term : List LinkType → ℤ × ℤ → ℕ := fun l u ↦
    ∑ v ∈ chainNeighbors (polyominoCellFinset l) u,
      twoHopCount (polyominoCellFinset l) u * twoHopCount (polyominoCellFinset l) v
  have hsplit1 := (Finset.sum_filter_add_sum_filter_not
    (polyominoVertexFinset (ls ++ [c])) P (term (ls ++ [c]))).symm
  have hsplit2 := (Finset.sum_filter_add_sum_filter_not
    (polyominoVertexFinset ls) P (term ls)).symm
  have hlow_eq :
      ∑ u ∈ (polyominoVertexFinset (ls ++ [c])).filter (fun v ↦ ¬ P v), term (ls ++ [c]) u =
        ∑ u ∈ (polyominoVertexFinset ls).filter (fun v ↦ ¬ P v), term ls u := by
    have hset : (polyominoVertexFinset (ls ++ [c])).filter (fun v ↦ ¬ P v) =
        (polyominoVertexFinset ls).filter (fun v ↦ ¬ P v) := by
      ext u
      simp only [Finset.mem_filter, P]
      constructor
      · rintro ⟨hu, hlt⟩
        refine ⟨?_, hlt⟩
        by_contra hnot
        have hge := not_mem_vertexFinset_of_far ls c hu hnot
        omega
      · rintro ⟨hu, hlt⟩
        refine ⟨?_, hlt⟩
        obtain ⟨q, hq, huq⟩ := mem_polyominoVertexFinset.mp hu
        exact mem_polyominoVertexFinset.mpr ⟨q, by
          rw [polyominoCellFinset_append_singleton]; exact Finset.mem_insert_of_mem hq, huq⟩
    rw [hset]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    simp only [Finset.mem_filter, P] at hu
    have hu_diag : u.1 - u.2 ≤ (ls.length : ℤ) - 2 := by omega
    have hN_eq : chainNeighbors (polyominoCellFinset (ls ++ [c])) u =
        chainNeighbors (polyominoCellFinset ls) u := by
      rw [polyominoCellFinset_append_singleton]
      ext w
      simp only [mem_chainNeighbors, Finset.mem_insert]
      refine and_congr_right fun _ ↦ ⟨?_, fun ⟨q, hq, hqu, hqw⟩ ↦ ⟨q, Or.inr hq, hqu, hqw⟩⟩
      rintro ⟨q, rfl | hq, hqu, hqw⟩
      · have hb := cellCorners_diag_bounds hqu
        have hd := chainLastState_diag (ls ++ [c])
        simp only [List.length_append, List.length_singleton] at hd
        omega
      · exact ⟨q, hq, hqu, hqw⟩
    dsimp only [term]
    rw [hN_eq]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hadj : gridGraphZ2.Adj u v := (mem_chainNeighbors.mp hv).1
    have hdiff := gridGraphZ2_adj_diag_diff hadj
    rw [twoHopCount_unchanged_far ls c (by omega), twoHopCount_unchanged_far ls c (by omega)]
  dsimp only [P, term] at hsplit1 hsplit2 hlow_eq
  omega

private lemma zc2_band_cons_eq (L₀ : LinkType) (ls : List LinkType) (r : ℤ)
    (hr : 3 ≤ (ls.length : ℤ) - r) :
    (∑ u ∈ (polyominoVertexFinset (L₀ :: ls)).filter
          (fun v ↦ ((L₀ :: ls).length : ℤ) - r ≤ v.1 - v.2),
        ∑ v ∈ chainNeighbors (polyominoCellFinset (L₀ :: ls)) u,
          twoHopCount (polyominoCellFinset (L₀ :: ls)) u *
            twoHopCount (polyominoCellFinset (L₀ :: ls)) v) =
      ∑ u ∈ (polyominoVertexFinset ls).filter (fun v ↦ (ls.length : ℤ) - r ≤ v.1 - v.2),
        ∑ v ∈ chainNeighbors (polyominoCellFinset ls) u,
          twoHopCount (polyominoCellFinset ls) u *
            twoHopCount (polyominoCellFinset ls) v := by
  let e := vertexTransformIso (L₀.applyDir .east) (1, 0)
  rw [← filter_band_cons_map L₀ ls r (by omega), Finset.sum_map]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  simp only [Finset.mem_filter] at hu
  have hudiag : 3 ≤ u.1 - u.2 := by omega
  have heu_diag : 3 ≤ (e u).1 - (e u).2 := by
    have hd := vertexTransformIso_diag (L₀.applyDir .east) u
    change (e u).1 - (e u).2 = u.1 - u.2 + 1 at hd
    omega
  have hN : chainNeighbors (polyominoCellFinset (L₀ :: ls)) (e u) =
      (chainNeighbors (polyominoCellFinset ls) u).map e.toEquiv.toEmbedding := by
    rw [polyominoCellFinset_cons, chainNeighbors_insert_zero_of_diag_gt (by omega),
      chainNeighbors_cellTransform]
  have htau_u : twoHopCount (polyominoCellFinset (L₀ :: ls)) (e u) =
      twoHopCount (polyominoCellFinset ls) u := by
    rw [polyominoCellFinset_cons, twoHopCount_insert_zero_of_diag_ge_three heu_diag,
      twoHopCount_cellTransform]
  change ∑ v ∈ chainNeighbors (polyominoCellFinset (L₀ :: ls)) (e u),
      twoHopCount (polyominoCellFinset (L₀ :: ls)) (e u) *
        twoHopCount (polyominoCellFinset (L₀ :: ls)) v = _
  rw [hN, Finset.sum_map]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hadj : gridGraphZ2.Adj u v := (mem_chainNeighbors.mp hv).1
  have hdiff := gridGraphZ2_adj_diag_diff hadj
  have hev_diag : 3 ≤ (e v).1 - (e v).2 := by
    have hd := vertexTransformIso_diag (L₀.applyDir .east) v
    change (e v).1 - (e v).2 = v.1 - v.2 + 1 at hd
    omega
  have htau_v : twoHopCount (polyominoCellFinset (L₀ :: ls)) (e v) =
      twoHopCount (polyominoCellFinset ls) v := by
    rw [polyominoCellFinset_cons, twoHopCount_insert_zero_of_diag_ge_three hev_diag,
      twoHopCount_cellTransform]
  change twoHopCount (polyominoCellFinset (L₀ :: ls)) (e u) *
      twoHopCount (polyominoCellFinset (L₀ :: ls)) (e v) = _
  rw [htau_u, htau_v]

/-- **One-step recurrence for $ZC_2$** ($n \ge 6$): appending link $d = L_n$ after a link sequence
ending in $(a, b, c) = (L_{n-3}, L_{n-2}, L_{n-1})$ increments $ZC_2$ by $g_2(a, b, c, d)$. -/
theorem zc2Chain_append (pre : List LinkType) (a b c d : LinkType) :
    zc2Chain (pre ++ [a, b, c, d]) = zc2Chain (pre ++ [a, b, c]) + g2 a b c d := by
  suffices h2 : 2 * zc2Chain (pre ++ [a, b, c, d]) =
      2 * zc2Chain (pre ++ [a, b, c]) + 2 * g2 a b c d by omega
  induction pre with
  | nil =>
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [g2, zc2Chain_five_111, zc2Chain_five_112, zc2Chain_five_121, zc2Chain_five_122,
        zc2Chain_five_211, zc2Chain_five_212, zc2Chain_five_221, zc2Chain_five_222,
        zc2Chain_six_1111, zc2Chain_six_1112, zc2Chain_six_1121, zc2Chain_six_1122,
        zc2Chain_six_1211, zc2Chain_six_1212, zc2Chain_six_1221, zc2Chain_six_1222,
        zc2Chain_six_2111, zc2Chain_six_2112, zc2Chain_six_2121, zc2Chain_six_2122,
        zc2Chain_six_2211, zc2Chain_six_2212, zc2Chain_six_2221, zc2Chain_six_2222]
  | cons L₀ ps ih =>
    cases ps with
    | nil =>
      cases L₀ <;> cases a <;> cases b <;> cases c <;> cases d <;>
        simp [g2,
          zc2Chain_six_1111, zc2Chain_six_1112, zc2Chain_six_1121, zc2Chain_six_1122,
          zc2Chain_six_1211, zc2Chain_six_1212, zc2Chain_six_1221, zc2Chain_six_1222,
          zc2Chain_six_2111, zc2Chain_six_2112, zc2Chain_six_2121, zc2Chain_six_2122,
          zc2Chain_six_2211, zc2Chain_six_2212, zc2Chain_six_2221, zc2Chain_six_2222,
          zc2Chain_seven_11111, zc2Chain_seven_11112, zc2Chain_seven_11121, zc2Chain_seven_11122,
          zc2Chain_seven_11211, zc2Chain_seven_11212, zc2Chain_seven_11221, zc2Chain_seven_11222,
          zc2Chain_seven_12111, zc2Chain_seven_12112, zc2Chain_seven_12121, zc2Chain_seven_12122,
          zc2Chain_seven_12211, zc2Chain_seven_12212, zc2Chain_seven_12221, zc2Chain_seven_12222,
          zc2Chain_seven_21111, zc2Chain_seven_21112, zc2Chain_seven_21121, zc2Chain_seven_21122,
          zc2Chain_seven_21211, zc2Chain_seven_21212, zc2Chain_seven_21221, zc2Chain_seven_21222,
          zc2Chain_seven_22111, zc2Chain_seven_22112, zc2Chain_seven_22121, zc2Chain_seven_22122,
          zc2Chain_seven_22211, zc2Chain_seven_22212, zc2Chain_seven_22221, zc2Chain_seven_22222]
    | cons L₁ qs =>
      simp only [List.cons_append] at ih ⊢
      let ls1 := L₁ :: (qs ++ [a, b, c])
      let ls2 := L₀ :: ls1
      have hband1 := two_mul_zc2Chain_step_band ls1 d
      have hband2 := two_mul_zc2Chain_step_band ls2 d
      have heq_low := zc2_band_cons_eq L₀ ls1 1 (by simp [ls1])
      have heq_high_raw := zc2_band_cons_eq L₀ (ls1 ++ [d]) 2 (by simp [ls1]; omega)
      have hls2d : ls2 ++ [d] = L₀ :: (ls1 ++ [d]) := rfl
      have hfilt2 :
          (polyominoVertexFinset (L₀ :: (ls1 ++ [d]))).filter
              (fun v ↦ ((L₀ :: (ls1 ++ [d])).length : ℤ) - 2 ≤ v.1 - v.2) =
            (polyominoVertexFinset (ls2 ++ [d])).filter
              (fun v ↦ (ls2.length : ℤ) - 1 ≤ v.1 - v.2) := by
        rw [hls2d]
        refine Finset.filter_congr fun v _ ↦ ?_
        have hlen : ((L₀ :: (ls1 ++ [d])).length : ℤ) = (ls2.length : ℤ) + 1 := by
          simp [ls2, ls1]; omega
        omega
      have hfilt1 :
          (polyominoVertexFinset (ls1 ++ [d])).filter
              (fun v ↦ ((ls1 ++ [d]).length : ℤ) - 2 ≤ v.1 - v.2) =
            (polyominoVertexFinset (ls1 ++ [d])).filter
              (fun v ↦ (ls1.length : ℤ) - 1 ≤ v.1 - v.2) := by
        refine Finset.filter_congr fun v _ ↦ ?_
        have hlen : ((ls1 ++ [d]).length : ℤ) = (ls1.length : ℤ) + 1 := by simp
        omega
      rw [hfilt2, hfilt1, ← hls2d] at heq_high_raw
      have hls1_d : ls1 ++ [d] = L₁ :: (qs ++ [a, b, c, d]) := by simp [ls1]
      have hls2_d : ls2 ++ [d] = L₀ :: L₁ :: (qs ++ [a, b, c, d]) := by simp [ls2, ls1]
      have hls1_def : ls1 = L₁ :: (qs ++ [a, b, c]) := rfl
      have hls2_def : ls2 = L₀ :: L₁ :: (qs ++ [a, b, c]) := rfl
      rw [← hls1_d, ← hls1_def] at ih
      rw [← hls2_d, ← hls2_def]
      change (∑ u ∈ (polyominoVertexFinset ls2).filter (fun v ↦ (ls2.length : ℤ) - 1 ≤ v.1 - v.2),
          ∑ v ∈ chainNeighbors (polyominoCellFinset ls2) u,
            twoHopCount (polyominoCellFinset ls2) u *
              twoHopCount (polyominoCellFinset ls2) v) = _ at heq_low
      omega

end Papers.arxiv_2405_12389
