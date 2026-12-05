module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Natalia S. Dergacheva and Anton A. Klyachko, "Forester's lattices and small non-Leighton
complexes", arXiv:2407.06680, https://arxiv.org/abs/2407.06680 (DOI: 10.1142/S1793525324500547).
Original paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Combinatorics.PolygonalComplex.FiberCriterion
public import Papers.arxiv_2407_06680.Complexes
public import TauCeti.Combinatorics.Graph.Serre.Tree

/-!
# The Baumslag--Solitar Universal Cover $X_{2, 4}$ and Simple Connectivity

This module constructs the regular directed $(2, 4)$-tree `bsTree` with edge labels
$\gamma, \delta \in \mathrm{Bool}$ and proper $2$-coloring `bsTreeColor`, proves that `bsTree` is
a Serre tree (`isTree_bsTree`), builds the Baumslag--Solitar polygonal $2$-complex `bsComplex24`
($X_{2, 4}$), proves that `bsComplex24` is path-connected and simply connected via the fiberwise
simple-connectivity criterion (`isSimplyConnected_bsComplex24`), and establishes local star and
corner parametrizations of `bsComplex24` for covering-map verification.

## Main declarations

- `BSTreeStep`, `bsTreeVertexValid`, `BSTreeVertex`, `bsTree`, `bsTreeIsForward`,
  `bsTreeGamma`, `bsTreeDelta`, `bsTreeColor`, `bsTreeOutEquiv`, `bsTreeOutGammaEquiv`,
  `bsTreeInEquiv`, `isTree_bsTree`: regular directed $(2, 4)$-tree with $(\gamma, \delta)$
  bijections and proper $2$-coloring.
- `BSDart`, `BSFace`, `bsComplex24`, `bsTreeComplex`, `bsProjMap`,
  `isPathConnected_bsComplex24`, `isSimplyConnected_bsComplex24`: Baumslag--Solitar $2$-complex
  $X_{2, 4}$ and its simple connectivity.
- `BSStarTag`, `bsStarEquiv`, `bsHorizCorner`, `bsHorizCorner_unique`, `bsVertTrueCornerEquiv`,
  `bsVertFalseCornerEquiv`: local star and corner equivalences on $X_{2, 4}$.

## Source correspondence

- `arXiv:2407.06680`, Section 4: the regular directed $(2, 4)$-tree $T$, the Baumslag--Solitar
  complex $X_{2, 4}$, and its simple connectivity as the universal cover of $\mathrm{BS}(2, 4)$.
-/

public section

namespace Papers.arxiv_2407_06680

open TauCeti TauCeti.PolygonalComplex

/-! ### 1. The Regular Directed $(2, 4)$-Tree -/

/-- A step in the reduced-word model of the regular directed $(2, 4)$-tree: `dir = true` follows a
forward tree edge (`out-degree 2`), `dir = false` follows a backward tree edge (`in-degree 4`),
and `gamma`, `delta` are its Boolean edge labels. -/
@[ext] structure BSTreeStep : Type where
  /-- Direction: `true` for a forward edge, `false` for a backward edge. -/
  dir : Bool
  /-- First Boolean label $\gamma(e)$. -/
  gamma : Bool
  /-- Second Boolean label $\delta(e)$. -/
  delta : Bool
  deriving DecidableEq

/-- Reversing a tree step flips its direction and preserves $(\gamma, \delta)$. -/
@[expose] def BSTreeStep.rev (s : BSTreeStep) : BSTreeStep := ⟨!s.dir, s.gamma, s.delta⟩

@[simp] theorem BSTreeStep.rev_dir (s : BSTreeStep) : s.rev.dir = !s.dir := rfl
@[simp] theorem BSTreeStep.rev_gamma (s : BSTreeStep) : s.rev.gamma = s.gamma := rfl
@[simp] theorem BSTreeStep.rev_delta (s : BSTreeStep) : s.rev.delta = s.delta := rfl
@[simp] theorem BSTreeStep.rev_rev (s : BSTreeStep) : s.rev.rev = s := by
  cases s; simp [BSTreeStep.rev]

theorem BSTreeStep.rev_ne (s : BSTreeStep) : s.rev ≠ s := fun h ↦ by
  have hd : (!s.dir) = s.dir := congrArg BSTreeStep.dir h
  cases hs : s.dir <;> simp [hs] at hd

/-- Parity constraint `g != d` enforced on the two forward outgoing steps from a vertex word `w`. -/
@[expose] def bsPairOfWord : List BSTreeStep → Bool
  | [] => false | s :: _ => if s.dir then false else (s.gamma != s.delta)

/-- Whether step `s` extends reduced word `w` without backtracking and respecting `bsPairOfWord`. -/
@[expose] def bsStepAllowed (w : List BSTreeStep) (s : BSTreeStep) : Bool :=
  (match w with | [] => true | t :: _ => decide (s ≠ t.rev)) &&
  (if s.dir then decide ((s.gamma != s.delta) = bsPairOfWord w) else true)

/-- Validity predicate for reduced words representing vertices of `bsTree`. -/
@[expose] def bsTreeVertexValid : List BSTreeStep → Bool
  | [] => true | s :: w => bsTreeVertexValid w && bsStepAllowed w s

/-- Vertices of the regular directed $(2, 4)$-tree: valid reduced words over `BSTreeStep`. -/
abbrev BSTreeVertex : Type := { w : List BSTreeStep // bsTreeVertexValid w = true }

/-- The root vertex `[]` of `bsTree`. -/
@[expose] def bsTreeRoot : BSTreeVertex := ⟨[], rfl⟩

/-- Whether step `s` is an outgoing dart from vertex word `w`. -/
@[expose] def bsDartValid (w : List BSTreeStep) (s : BSTreeStep) : Bool :=
  match w with | [] => bsStepAllowed [] s | t :: _ => decide (s = t.rev) || bsStepAllowed w s

/-- Apply a dart step `s` at vertex word `w` (cancelling the head if `s = t.rev`). -/
@[expose] def bsApplyWord (w : List BSTreeStep) (s : BSTreeStep) : List BSTreeStep :=
  match w with | [] => [s] | t :: w' => if s = t.rev then w' else s :: t :: w'

theorem bsApplyWord_valid {w : List BSTreeStep} (hw : bsTreeVertexValid w = true)
    {s : BSTreeStep} (hs : bsDartValid w s = true) :
    bsTreeVertexValid (bsApplyWord w s) = true := by
  cases w with
  | nil => simp only [bsDartValid] at hs; simp [bsApplyWord, bsTreeVertexValid, hs]
  | cons t w' =>
      simp only [bsTreeVertexValid, Bool.and_eq_true] at hw
      simp only [bsDartValid, Bool.or_eq_true, decide_eq_true_eq] at hs
      by_cases hst : s = t.rev
      · simp [bsApplyWord, hst, hw.1]
      · simp [bsApplyWord, hst, bsTreeVertexValid, hw.1, hw.2, hs.resolve_left hst]

theorem bsDartValid_apply_rev {w : List BSTreeStep} (hw : bsTreeVertexValid w = true)
    {s : BSTreeStep} (hs : bsDartValid w s = true) :
    bsDartValid (bsApplyWord w s) s.rev = true := by
  cases w with
  | nil => simp [bsApplyWord, bsDartValid]
  | cons t w' =>
      simp only [bsTreeVertexValid, Bool.and_eq_true] at hw
      simp only [bsDartValid, Bool.or_eq_true, decide_eq_true_eq] at hs
      by_cases hst : s = t.rev
      · subst hst; simp only [bsApplyWord, ↓reduceIte, BSTreeStep.rev_rev]
        cases w' with
        | nil => exact hw.2
        | cons _ _ => simp only [bsDartValid, Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr hw.2
      · simp [bsApplyWord, hst, bsDartValid]

theorem bsApplyWord_rev_apply {w : List BSTreeStep} (hw : bsTreeVertexValid w = true)
    {s : BSTreeStep} (hs : bsDartValid w s = true) :
    bsApplyWord (bsApplyWord w s) s.rev = w := by
  cases w with
  | nil => simp [bsApplyWord]
  | cons t w' =>
      simp only [bsTreeVertexValid, Bool.and_eq_true] at hw
      by_cases hst : s = t.rev
      · subst hst; simp only [bsApplyWord, ↓reduceIte, BSTreeStep.rev_rev]
        cases w' with
        | nil => rfl
        | cons u w'' =>
            have hne : t ≠ u.rev := by
              have h2 := hw.2
              simp only [bsStepAllowed, Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.1
            simp [hne]
      · simp [bsApplyWord, hst]

/-- Darts of `bsTree`: pairs `(v, s)` with `bsDartValid v.1 s = true`. -/
abbrev BSTreeDart : Type := { p : BSTreeVertex × BSTreeStep // bsDartValid p.1.1 p.2 = true }

/-- The regular directed $(2, 4)$-tree `bsTree` as a `TauCeti.SerreGraph`. -/
@[expose] def bsTree : SerreGraph.{0, 0} where
  V := BSTreeVertex; E := BSTreeDart; src d := d.1.1
  rev d := ⟨(⟨bsApplyWord d.1.1.1 d.1.2, bsApplyWord_valid d.1.1.2 d.2⟩, d.1.2.rev),
    bsDartValid_apply_rev d.1.1.2 d.2⟩
  rev_rev d :=
    Subtype.ext (Prod.ext (Subtype.ext (bsApplyWord_rev_apply d.1.1.2 d.2)) d.1.2.rev_rev)
  rev_ne d h := d.1.2.rev_ne (congrArg (fun x : BSTreeDart ↦ x.1.2) h)

@[simp] theorem bsTree_src (d : bsTree.E) : bsTree.src d = d.1.1 := rfl
@[simp] theorem bsTree_tgt_val (d : bsTree.E) : (bsTree.tgt d).1 = bsApplyWord d.1.1.1 d.1.2 := rfl
@[simp] theorem bsTree_rev_step (d : bsTree.E) : (bsTree.rev d).1.2 = d.1.2.rev := rfl

/-- Whether a dart of `bsTree` is forward (`true`) or backward (`false`). -/
@[expose] def bsTreeIsForward (d : bsTree.E) : Bool := d.1.2.dir
/-- First edge label $\gamma(e) \in \mathrm{Bool}$ on darts of `bsTree`. -/
@[expose] def bsTreeGamma (d : bsTree.E) : Bool := d.1.2.gamma
/-- Second edge label $\delta(e) \in \mathrm{Bool}$ on darts of `bsTree`. -/
@[expose] def bsTreeDelta (d : bsTree.E) : Bool := d.1.2.delta
/-- Integer value `0` or `1` associated to a Boolean label. -/
@[expose] def boolToInt (b : Bool) : ℤ := if b then 1 else 0
/-- Proper $2$-coloring of `bsTree`: `false` (`black`) at even depth, `true` (`white`) at odd
depth. -/
@[expose] def bsTreeColor (v : bsTree.V) : Bool := decide (v.1.length % 2 = 1)

@[simp] theorem boolToInt_false : boolToInt false = 0 := rfl
@[simp] theorem boolToInt_true : boolToInt true = 1 := rfl
@[simp] theorem bsTreeIsForward_rev (d : bsTree.E) :
    bsTreeIsForward (bsTree.rev d) = !(bsTreeIsForward d) := rfl
@[simp] theorem bsTreeGamma_rev (d : bsTree.E) : bsTreeGamma (bsTree.rev d) = bsTreeGamma d := rfl
@[simp] theorem bsTreeDelta_rev (d : bsTree.E) : bsTreeDelta (bsTree.rev d) = bsTreeDelta d := rfl

/-- Every dart of `bsTree` connects vertices of opposite color. -/
theorem bsTreeColor_tgt (d : bsTree.E) :
    bsTreeColor (bsTree.tgt d) = !(bsTreeColor (bsTree.src d)) := by
  have h : (bsTree.tgt d).1 = bsApplyWord (bsTree.src d).1 d.1.2 := rfl
  simp only [bsTreeColor, h]
  rcases hsrc : (bsTree.src d).1 with _ | ⟨t, w'⟩
  · simp [bsApplyWord]
  · by_cases hst : d.1.2 = t.rev
    · simp only [bsApplyWord, hst, ↓reduceIte, List.length_cons]
      rcases Nat.mod_two_eq_zero_or_one w'.length with h0 | h1 <;> [simp [h0, Nat.add_mod];
        simp [h1, Nat.add_mod]]
    · simp only [bsApplyWord, hst, ↓reduceIte, List.length_cons]
      rcases Nat.mod_two_eq_zero_or_one w'.length with h0 | h1 <;> [simp [h0, Nat.add_mod];
        simp [h1, Nat.add_mod]]

theorem bsDartValid_iff_forward (v : bsTree.V) (g d : Bool) :
    bsDartValid v.1 ⟨true, g, d⟩ = true ↔ (g != d) = bsPairOfWord v.1 := by
  rcases v with ⟨w, hw⟩; cases w with
  | nil => simp [bsDartValid, bsStepAllowed, bsPairOfWord]
  | cons t w' =>
      cases ht : t.dir with
      | true =>
          have hne : (⟨true, g, d⟩ : BSTreeStep) ≠ t.rev := fun h ↦ by
            have := congrArg BSTreeStep.dir h; simp [ht] at this
          simp [bsDartValid, bsStepAllowed, bsPairOfWord, ht, hne]
      | false =>
          by_cases hEq : (⟨true, g, d⟩ : BSTreeStep) = t.rev
          · have hg : g = t.gamma := congrArg BSTreeStep.gamma hEq
            have hd : d = t.delta := congrArg BSTreeStep.delta hEq
            exact ⟨fun _ ↦ by simp [bsPairOfWord, ht, hg, hd], fun _ ↦ by simp [bsDartValid, hEq]⟩
          · simp [bsDartValid, bsStepAllowed, bsPairOfWord, ht, hEq]

theorem bsDartValid_backward (v : bsTree.V) (g d : Bool) :
    bsDartValid v.1 ⟨false, g, d⟩ = true := by
  rcases v with ⟨w, _⟩; cases w with
  | nil => simp [bsDartValid, bsStepAllowed]
  | cons t _ =>
      by_cases hEq : (⟨false, g, d⟩ : BSTreeStep) = t.rev <;> simp [bsDartValid, bsStepAllowed, hEq]

/-- Out-degree $2$ bijection via $\delta$: at every vertex `v`, the forward darts starting at `v`
biject with `Bool` via `bsTreeDelta`. -/
@[expose] def bsTreeOutEquiv (v : bsTree.V) :
    { d : bsTree.E // bsTree.src d = v ∧ bsTreeIsForward d = true } ≃ Bool where
  toFun d := bsTreeDelta d.1
  invFun b :=
    ⟨⟨(v, ⟨true, b != bsPairOfWord v.1, b⟩),
      (bsDartValid_iff_forward v _ b).mpr (by cases b <;> cases bsPairOfWord v.1 <;> rfl)⟩,
      rfl, rfl⟩
  left_inv d := by
    rcases d with ⟨⟨⟨u, ⟨dir, g, δ⟩⟩, hvalid⟩, hv, hdir⟩
    have hu : u = v := hv; subst hu; cases dir
    · simp [bsTreeIsForward] at hdir
    · have hpair := (bsDartValid_iff_forward u g δ).mp hvalid
      have hg : (δ != bsPairOfWord u.1) = g := by rw [← hpair]; cases g <;> cases δ <;> rfl
      exact Subtype.ext (Subtype.ext (Prod.ext rfl (by simp [bsTreeDelta, hg])))
  right_inv _ := rfl

theorem bsTreeOutEquiv_apply (v : bsTree.V)
    (d : { d : bsTree.E // bsTree.src d = v ∧ bsTreeIsForward d = true }) :
    bsTreeOutEquiv v d = bsTreeDelta d.1 := rfl

/-- Out-degree $2$ bijection via $\gamma$: at every vertex `v`, the forward darts starting at `v`
biject with `Bool` via `bsTreeGamma`. -/
@[expose] def bsTreeOutGammaEquiv (v : bsTree.V) :
    { d : bsTree.E // bsTree.src d = v ∧ bsTreeIsForward d = true } ≃ Bool where
  toFun d := bsTreeGamma d.1
  invFun g :=
    ⟨⟨(v, ⟨true, g, g != bsPairOfWord v.1⟩),
      (bsDartValid_iff_forward v g _).mpr (by cases g <;> cases bsPairOfWord v.1 <;> rfl)⟩,
      rfl, rfl⟩
  left_inv d := by
    rcases d with ⟨⟨⟨u, ⟨dir, g, δ⟩⟩, hvalid⟩, hv, hdir⟩
    have hu : u = v := hv; subst hu; cases dir
    · simp [bsTreeIsForward] at hdir
    · have hpair := (bsDartValid_iff_forward u g δ).mp hvalid
      have hδ : (g != bsPairOfWord u.1) = δ := by rw [← hpair]; cases g <;> cases δ <;> rfl
      exact Subtype.ext (Subtype.ext (Prod.ext rfl (by simp [bsTreeGamma, hδ])))
  right_inv _ := rfl

theorem bsTreeOutGammaEquiv_apply (v : bsTree.V)
    (d : { d : bsTree.E // bsTree.src d = v ∧ bsTreeIsForward d = true }) :
    bsTreeOutGammaEquiv v d = bsTreeGamma d.1 := rfl

/-- In-degree $4$ bijection: at every vertex `v`, the backward darts starting at `v` biject with
`Bool × Bool` via `(bsTreeGamma, bsTreeDelta)`. -/
@[expose] def bsTreeInEquiv (v : bsTree.V) :
    { d : bsTree.E // bsTree.src d = v ∧ bsTreeIsForward d = false } ≃ Bool × Bool where
  toFun d := (bsTreeGamma d.1, bsTreeDelta d.1)
  invFun p := ⟨⟨(v, ⟨false, p.1, p.2⟩), bsDartValid_backward v p.1 p.2⟩, rfl, rfl⟩
  left_inv d := by
    rcases d with ⟨⟨⟨u, ⟨dir, g, δ⟩⟩, hvalid⟩, hv, hdir⟩
    have hu : u = v := hv; subst hu; cases dir
    · exact Subtype.ext (Subtype.ext (Prod.ext rfl rfl))
    · simp [bsTreeIsForward] at hdir
  right_inv p := by cases p; rfl

theorem bsTreeInEquiv_apply (v : bsTree.V)
    (d : { d : bsTree.E // bsTree.src d = v ∧ bsTreeIsForward d = false }) :
    bsTreeInEquiv v d = (bsTreeGamma d.1, bsTreeDelta d.1) := rfl

theorem bsTreeOutEquiv_symm_delta (v : bsTree.V) (δ : Bool) :
    bsTreeDelta ((bsTreeOutEquiv v).symm δ).1 = δ := (bsTreeOutEquiv v).apply_symm_apply δ

theorem bsTreeInEquiv_symm_gamma (v : bsTree.V) (γ δ : Bool) :
    bsTreeGamma ((bsTreeInEquiv v).symm (γ, δ)).1 = γ :=
  congrArg Prod.fst ((bsTreeInEquiv v).apply_symm_apply (γ, δ))

theorem bsTreeInEquiv_symm_delta (v : bsTree.V) (γ δ : Bool) :
    bsTreeDelta ((bsTreeInEquiv v).symm (γ, δ)).1 = δ :=
  congrArg Prod.snd ((bsTreeInEquiv v).apply_symm_apply (γ, δ))

private theorem bsTree_nonempty_path_to_root :
    ∀ (n : ℕ) (v : bsTree.V), v.1.length = n → Nonempty (bsTree.Path v bsTreeRoot)
  | 0, ⟨[], _⟩, _ => ⟨.nil⟩
  | 0, ⟨_ :: _, _⟩, h => by simp at h
  | n + 1, ⟨[], _⟩, h => by simp at h
  | n + 1, ⟨t :: w', hw⟩, hlen => by
      have hw' : bsTreeVertexValid w' = true := by
        simp only [bsTreeVertexValid, Bool.and_eq_true] at hw; exact hw.1
      let d : bsTree.E := ⟨(⟨t :: w', hw⟩, t.rev), by simp [bsDartValid]⟩
      have htgt : bsTree.tgt d = ⟨w', hw'⟩ := Subtype.ext (by
        rw [bsTree_tgt_val]; simp [d, bsApplyWord])
      obtain ⟨p⟩ := bsTree_nonempty_path_to_root n ⟨w', hw'⟩ (by simp at hlen; omega)
      exact ⟨(Quiver.Hom.toPath (⟨d, rfl, htgt⟩ : @Quiver.Hom bsTree.V bsTree.toQuiver _ _)).comp p⟩

private theorem bsTree_connected : bsTree.Connected := by
  refine bsTree.connected_iff.mpr ⟨⟨bsTreeRoot⟩,
    bsTree.preconnected_of_forall_nonempty_path bsTreeRoot fun v ↦ ?_⟩
  obtain ⟨p⟩ := bsTree_nonempty_path_to_root v.1.length v rfl; exact ⟨p.reverse⟩

private theorem bsApplyWord_cases (w : List BSTreeStep) (s : BSTreeStep) :
    (bsApplyWord w s = s :: w) ∨ (∃ w', w = s.rev :: w' ∧ bsApplyWord w s = w') := by
  cases w with
  | nil => exact Or.inl rfl
  | cons t w' =>
      by_cases hst : s = t.rev
      · exact Or.inr ⟨w', by rw [hst, BSTreeStep.rev_rev], by simp [bsApplyWord, hst]⟩
      · exact Or.inl (by simp [bsApplyWord, hst])

private theorem bsTree_reduced_path_structure {u : bsTree.V} :
    ∀ {v : bsTree.V} (p : bsTree.Path u v), SerreGraph.Path.IsReduced bsTree p →
      ∃ (l₁ l₂ m : List BSTreeStep),
        u.1 = l₁ ++ m ∧ v.1 = l₂ ++ m ∧ l₁.length + l₂.length = p.length ∧
        (∀ s₁ s₂, l₁.getLast? = some s₁ → l₂.getLast? = some s₂ → s₁ ≠ s₂) ∧
        (∀ s l₂', l₂ = s :: l₂' →
          ∃ (w : bsTree.V) (q : bsTree.Path u w)
            (e : @Quiver.Hom bsTree.V bsTree.toQuiver w v), p = q.cons e ∧ e.1.1.2 = s) ∧
        (l₂ = [] → ∀ s l₁', l₁ = l₁' ++ [s] →
          ∃ (w : bsTree.V) (q : bsTree.Path u w)
            (e : @Quiver.Hom bsTree.V bsTree.toQuiver w v), p = q.cons e ∧ e.1.1.2 = s.rev) := by
  intro v p hp; induction p with
  | nil =>
      exact ⟨[], [], u.1, rfl, rfl, rfl, fun _ _ h _ ↦ by simp at h,
        fun _ _ h ↦ by simp at h, fun _ _ _ h ↦ by simp at h⟩
  | @cons w v p e ih =>
      rcases e with ⟨⟨⟨x, s⟩, hvalid⟩, hsrc, htgt⟩
      have hx : x = w := hsrc; subst hx
      have hv : v.1 = bsApplyWord x.1 s := by rw [← htgt]; rfl
      obtain ⟨l₁, l₂, m, hu, hw, hlen, hseam, htop, hbot⟩ := ih (hp.of_cons bsTree)
      rcases bsApplyWord_cases x.1 s with hpush | ⟨w', hxw, hpop⟩
      · refine ⟨l₁, s :: l₂, m, hu, by rw [hv, hpush, hw]; rfl,
          by change l₁.length + (s :: l₂).length = p.length + 1; rw [List.length_cons]; omega,
          ?_, fun _ _ heq ↦ ⟨x, p, ⟨⟨(x, s), hvalid⟩, rfl, htgt⟩, rfl, (List.cons.inj heq).1⟩,
          fun h ↦ by simp at h⟩
        intro s₁ s₂ hs₁ hs₂; cases l₂ with
        | nil =>
            have hs2 : s = s₂ := Option.some.inj hs₂; subst hs2
            have hne_l1 : l₁ ≠ [] := fun h ↦ by rw [h] at hs₁; simp at hs₁
            have hlast : l₁.getLast hne_l1 = s₁ :=
              Option.some.inj ((List.getLast?_eq_getLast_of_ne_nil hne_l1).symm.trans hs₁)
            obtain ⟨w0, q0, e0, hpq, he0⟩ := hbot rfl s₁ l₁.dropLast
              (by rw [← hlast, List.dropLast_append_getLast hne_l1])
            subst hpq; rintro rfl
            exact ((SerreGraph.Path.isReduced_cons_cons bsTree q0 e0
              ⟨⟨(x, s₁), hvalid⟩, rfl, htgt⟩).mp hp).2 (Subtype.ext (Prod.ext e0.2.2.symm
              (by rw [bsTree_rev_step, he0, BSTreeStep.rev_rev])))
        | cons t l₂' =>
            have hlast : (s :: t :: l₂').getLast? = (t :: l₂').getLast? := by simp
            rw [hlast] at hs₂; exact hseam s₁ s₂ hs₁ hs₂
      · cases l₂ with
        | cons t l₂' =>
            exfalso
            have ht_eq : s.rev = t := (List.cons.inj (hxw.symm.trans hw)).1
            obtain ⟨w0, q0, e0, hpq, he0⟩ := htop t l₂' rfl; subst hpq
            exact ((SerreGraph.Path.isReduced_cons_cons bsTree q0 e0
              ⟨⟨(x, s), hvalid⟩, rfl, htgt⟩).mp hp).2 (Subtype.ext (Prod.ext e0.2.2.symm
              (by rw [bsTree_rev_step, he0, ← ht_eq, BSTreeStep.rev_rev])))
        | nil =>
            simp only [List.nil_append] at hw
            have hm : m = s.rev :: w' := hw.symm.trans hxw
            refine ⟨l₁ ++ [s.rev], [], w', by rw [hu, hm, List.append_assoc]; rfl,
              by rw [hv, hpop, List.nil_append], ?_, fun _ _ _ h ↦ by simp at h,
              fun _ _ h ↦ by simp at h, fun _ s' l₁' heq ↦ ?_⟩
            · change (l₁ ++ [s.rev]).length + 0 = p.length + 1
              simp only [List.length_nil, add_zero] at hlen
              simp only [List.length_append, List.length_singleton]; omega
            · have hs' : s' = s.rev :=
                (List.singleton_inj.mp (List.append_inj_right' heq rfl)).symm
              exact ⟨x, p, ⟨⟨(x, s), hvalid⟩, rfl, htgt⟩, rfl, by rw [hs', BSTreeStep.rev_rev]⟩

/-- `bsTree` is a Serre tree (connected and acyclic). -/
theorem isTree_bsTree : bsTree.IsTree := by
  refine bsTree.isTree_iff.mpr ⟨bsTree_connected, bsTree.isAcyclic_iff.mpr fun u p hp ↦ ?_⟩
  obtain ⟨l₁, l₂, m, hu, hv, hlen, hseam, _, _⟩ := bsTree_reduced_path_structure p hp
  have hl12 : l₁ = l₂ := List.append_inj_left' (hu.symm.trans hv) rfl; subst hl12
  cases hlast : l₁.getLast? with
  | none =>
      have hl : l₁ = [] := List.getLast?_eq_none_iff.mp hlast; subst hl
      cases p with | nil => rfl | cons _ _ => simp [Quiver.Path.length_cons] at hlen
  | some s => exact absurd rfl (hseam s s hlast hlast)

/-! ### 2. The Baumslag--Solitar Complex $X_{2, 4}$ and Simple Connectivity -/

/-- Darts of `bsComplex24`: vertical darts `vert v i fwd` and horizontal darts `horiz d i`. -/
inductive BSDart : Type
  /-- Vertical dart $\epsilon_{v, i}$ (`fwd = true`) or $\epsilon_{v, i}^{-1}$ (`fwd = false`). -/
  | vert (v : BSTreeVertex) (i : ℤ) (fwd : Bool)
  /-- Horizontal dart $e_i$ (`bsTreeIsForward d = true`) or $e_i^{-1}$ (`false`). -/
  | horiz (d : BSTreeDart) (i : ℤ)
  deriving DecidableEq

/-- Source vertex of a dart in `bsComplex24`. -/
@[expose] def bsDartSrc : BSDart → bsTree.V × ℤ
  | .vert v i true => (v, i)
  | .vert v i false => (v, i + 1)
  | .horiz d i =>
      if bsTreeIsForward d then (bsTree.src d, i)
      else (bsTree.src d, 2 * i + boolToInt (bsTreeGamma d))

/-- Reversal of a dart in `bsComplex24`. -/
@[expose] def bsDartRev : BSDart → BSDart
  | .vert v i fwd => .vert v i (!fwd) | .horiz d i => .horiz (bsTree.rev d) i

/-- The $1$-skeleton Serre graph of `bsComplex24`. -/
@[expose] def bsGraph24 : SerreGraph.{0, 0} where
  V := bsTree.V × ℤ; E := BSDart; src := bsDartSrc; rev := bsDartRev
  rev_rev d := by
    cases d with
    | vert _ _ b => cases b <;> rfl
    | horiz e i => exact congrArg (BSDart.horiz · i) (bsTree.rev_rev e)
  rev_ne d h := by
    cases d with
    | vert _ _ b => cases b <;> simp [bsDartRev] at h
    | horiz e _ => exact bsTree.rev_ne e (BSDart.horiz.inj h).1

@[simp] theorem bsGraph24_src_vert_true (v : bsTree.V) (i : ℤ) :
    bsGraph24.src (.vert v i true) = (v, i) := rfl
@[simp] theorem bsGraph24_src_vert_false (v : bsTree.V) (i : ℤ) :
    bsGraph24.src (.vert v i false) = (v, i + 1) := rfl
@[simp] theorem bsGraph24_tgt_vert_true (v : bsTree.V) (i : ℤ) :
    bsGraph24.tgt (.vert v i true) = (v, i + 1) := rfl
@[simp] theorem bsGraph24_tgt_vert_false (v : bsTree.V) (i : ℤ) :
    bsGraph24.tgt (.vert v i false) = (v, i) := rfl
@[simp] theorem bsGraph24_rev_vert (v : bsTree.V) (i : ℤ) (fwd : Bool) :
    bsGraph24.rev (.vert v i fwd) = .vert v i (!fwd) := rfl
@[simp] theorem bsGraph24_rev_horiz (d : bsTree.E) (i : ℤ) :
    bsGraph24.rev (.horiz d i) = .horiz (bsTree.rev d) i := rfl

theorem bsGraph24_src_horiz_fwd {d : bsTree.E} (hd : bsTreeIsForward d = true) (i : ℤ) :
    bsGraph24.src (.horiz d i) = (bsTree.src d, i) := by
  change (if bsTreeIsForward d then _ else _) = _; rw [hd]; rfl

theorem bsGraph24_src_horiz_bwd {d : bsTree.E} (hd : bsTreeIsForward d = false) (i : ℤ) :
    bsGraph24.src (.horiz d i) = (bsTree.src d, 2 * i + boolToInt (bsTreeGamma d)) := by
  change (if bsTreeIsForward d then _ else _) = _; rw [hd]; rfl

theorem bsGraph24_tgt_horiz_fwd {d : bsTree.E} (hd : bsTreeIsForward d = true) (i : ℤ) :
    bsGraph24.tgt (.horiz d i) = (bsTree.tgt d, 2 * i + boolToInt (bsTreeGamma d)) := by
  have hrev : bsTreeIsForward (bsTree.rev d) = false := by rw [bsTreeIsForward_rev, hd]; rfl
  change bsGraph24.src (.horiz (bsTree.rev d) i) = _
  rw [bsGraph24_src_horiz_bwd hrev, bsTree.src_rev, bsTreeGamma_rev]

theorem bsGraph24_tgt_horiz_bwd {d : bsTree.E} (hd : bsTreeIsForward d = false) (i : ℤ) :
    bsGraph24.tgt (.horiz d i) = (bsTree.tgt d, i) := by
  have hrev : bsTreeIsForward (bsTree.rev d) = true := by rw [bsTreeIsForward_rev, hd]; rfl
  change bsGraph24.src (.horiz (bsTree.rev d) i) = _
  rw [bsGraph24_src_horiz_fwd hrev, bsTree.src_rev]

/-- Faces $D_{e, i}$ of `bsComplex24`, indexed by a forward edge `e` of `bsTree` and `i : ℤ`. -/
abbrev BSFace : Type := { d : bsTree.E // bsTreeIsForward d = true } × ℤ

/-- The $5$-dart boundary cycle of face $D_{e, i}$ in `bsComplex24`. -/
@[expose] def bsFaceDarts (f : BSFace) : List BSDart :=
  let e := f.1.1; let i := f.2; let g := boolToInt (bsTreeGamma e)
  [.horiz (bsTree.rev e) i, .vert (bsTree.src e) i true, .horiz e (i + 1),
    .vert (bsTree.tgt e) (2 * i + 1 + g) false, .vert (bsTree.tgt e) (2 * i + g) false]

/-- The Baumslag--Solitar polygonal $2$-complex $X_{2, 4}$. -/
@[expose] def bsComplex24 : PolygonalComplex.{0, 0, 0} where
  graph := bsGraph24; Face := BSFace; sides _ := 5; sides_pos _ := by decide
  side f k := (bsFaceDarts f)[k.1]'(by change k.1 < 5; exact k.2)
  tgt_side f k := by
    rcases f with ⟨⟨e, he⟩, i⟩
    have hrev : bsTreeIsForward (bsTree.rev e) = false := by rw [bsTreeIsForward_rev, he]; rfl
    fin_cases k
    · change bsGraph24.tgt (.horiz (bsTree.rev e) i) = bsGraph24.src (.vert (bsTree.src e) i true)
      rw [bsGraph24_tgt_horiz_bwd hrev, bsTree.tgt_rev, bsGraph24_src_vert_true]
    · change bsGraph24.tgt (.vert (bsTree.src e) i true) = bsGraph24.src (.horiz e (i + 1))
      rw [bsGraph24_tgt_vert_true, bsGraph24_src_horiz_fwd he]
    · change bsGraph24.tgt (.horiz e (i + 1)) =
        bsGraph24.src (.vert (bsTree.tgt e) (2 * i + 1 + boolToInt (bsTreeGamma e)) false)
      rw [bsGraph24_tgt_horiz_fwd he, bsGraph24_src_vert_false]; exact Prod.ext rfl (by omega)
    · change bsGraph24.tgt (.vert (bsTree.tgt e) (2 * i + 1 + boolToInt (bsTreeGamma e)) false) =
        bsGraph24.src (.vert (bsTree.tgt e) (2 * i + boolToInt (bsTreeGamma e)) false)
      rw [bsGraph24_tgt_vert_false, bsGraph24_src_vert_false]; exact Prod.ext rfl (by omega)
    · change bsGraph24.tgt (.vert (bsTree.tgt e) (2 * i + boolToInt (bsTreeGamma e)) false) =
        bsGraph24.src (.horiz (bsTree.rev e) i)
      rw [bsGraph24_tgt_vert_false, bsGraph24_src_horiz_bwd hrev, bsTree.src_rev, bsTreeGamma_rev]

@[simp] theorem bsComplex24_sides (f : bsComplex24.Face) : bsComplex24.sides f = 5 := rfl

/-- The faceless polygonal complex on `bsTree`. -/
@[expose] def bsTreeComplex : PolygonalComplex.{0, 0, 0} where
  graph := bsTree; Face := PEmpty
  sides f := f.elim; sides_pos f := f.elim; side f := f.elim; tgt_side f := f.elim

/-- `bsTreeComplex` is simply connected because `bsTree` is a Serre tree. -/
theorem isSimplyConnected_bsTreeComplex : bsTreeComplex.IsSimplyConnected := by
  refine ⟨⟨⟨bsTreeRoot⟩, fun u v ↦ isTree_bsTree.nonempty_path u v⟩, fun v p ↦ ?_⟩
  have hred : SerreGraph.Path.reduce bsTree p = .nil :=
    isTree_bsTree.eq_nil_of_isReduced bsTree _ (SerreGraph.Path.isReduced_reduce bsTree p)
  exact pathHomotopic_of_serreHomotopic (C := bsTreeComplex)
    (hred ▸ SerreGraph.Path.homotopic_reduce bsTree p)

/-- Canonical $1$-skeleton projection `bsComplex24 → bsTreeComplex`, collapsing vertical darts. -/
@[expose] def bsProjMap : OneSkeletonMap bsComplex24 bsTreeComplex where
  mapV x := x.1
  mapE | .vert _ _ _ => none | .horiz d _ => some d
  mapE_rev d := by cases d <;> rfl
  src_mapE_eq_some {d b} h := by
    cases d with
    | vert _ _ _ => cases h
    | horiz d' i =>
        have hb : d' = b := Option.some.inj h; subst hb
        cases hfwd : bsTreeIsForward d' <;>
          [exact congrArg Prod.fst (bsGraph24_src_horiz_bwd hfwd i).symm;
           exact congrArg Prod.fst (bsGraph24_src_horiz_fwd hfwd i).symm]
  tgt_mapE_eq_some {d b} h := by
    cases d with
    | vert _ _ _ => cases h
    | horiz d' i =>
        have hb : d' = b := Option.some.inj h; subst hb
        cases hfwd : bsTreeIsForward d' <;>
          [exact congrArg Prod.fst (bsGraph24_tgt_horiz_bwd hfwd i).symm;
           exact congrArg Prod.fst (bsGraph24_tgt_horiz_fwd hfwd i).symm]
  src_eq_tgt_of_mapE_eq_none {d} h := by
    cases d with | vert _ _ fwd => cases fwd <;> rfl | horiz _ _ => cases h

/-- Vertex `(v, i)` typed in `bsComplex24.graph.V`. -/
@[expose] def bsVert (v : bsTree.V) (i : ℤ) : bsComplex24.graph.V := (v, i)

/-- Dart `d` typed in `bsComplex24.graph.E`. -/
@[expose] def bsDartE (d : BSDart) : bsComplex24.graph.E := d

private def bsHeight (x : bsComplex24.graph.V) : ℤ := x.2

private def vertStepUp (v : bsTree.V) (i : ℤ) :
    bsComplex24.graph.Path (bsVert v i) (bsVert v (i + 1)) :=
  bsComplex24.dartPath (bsDartE (.vert v i true)) rfl rfl

private theorem isVerticalPath_vertStepUp (v : bsTree.V) (i : ℤ) :
    bsProjMap.IsVerticalPath (vertStepUp v i) :=
  (bsProjMap.isVerticalPath_iff _).mpr fun d hd ↦ by
    have hd' : d = bsDartE (.vert v i true) :=
      List.mem_singleton.mp ((darts_dartPath bsComplex24 (bsDartE (.vert v i true)) rfl rfl) ▸ hd)
    rw [hd']; rfl

private def vertPathNat (v : bsTree.V) (i : ℤ) :
    (k : ℕ) → bsComplex24.graph.Path (bsVert v i) (bsVert v (i + k))
  | 0 => (.nil : bsComplex24.graph.Path (bsVert v i) (bsVert v i)).cast rfl
      (congrArg (bsVert v) (by omega))
  | k + 1 => ((vertPathNat v i k).comp (vertStepUp v (i + k))).cast rfl
      (congrArg (bsVert v) (by omega))

private theorem isVerticalPath_vertPathNat (v : bsTree.V) (i : ℤ) :
    ∀ k : ℕ, bsProjMap.IsVerticalPath (vertPathNat v i k)
  | 0 => bsProjMap.isVerticalPath_cast rfl _ (bsProjMap.isVerticalPath_nil _)
  | k + 1 => bsProjMap.isVerticalPath_cast rfl _
      (bsProjMap.isVerticalPath_comp (isVerticalPath_vertPathNat v i k)
        (isVerticalPath_vertStepUp v (i + k)))

private theorem exists_vertical_path (v : bsTree.V) (i j : ℤ) :
    ∃ p : bsComplex24.graph.Path (bsVert v i) (bsVert v j), bsProjMap.IsVerticalPath p := by
  rcases le_total i j with hij | hji
  · exact ⟨(vertPathNat v i (j - i).toNat).cast rfl (congrArg (bsVert v) (by omega)),
      bsProjMap.isVerticalPath_cast rfl _ (isVerticalPath_vertPathNat v i _)⟩
  · let q : bsComplex24.graph.Path (bsVert v j) (bsVert v i) :=
      (vertPathNat v j (i - j).toNat).cast rfl (congrArg (bsVert v) (by omega))
    exact ⟨q.reverse, bsProjMap.isVerticalPath_reverse
      (bsProjMap.isVerticalPath_cast rfl _ (isVerticalPath_vertPathNat v j _))⟩

private def bsVertHeightWeight : bsComplex24.graph.E → ℤ
  | .vert _ _ true => 1 | .vert _ _ false => -1 | .horiz _ _ => 0

private def bsPathHeightSum {u w : bsComplex24.graph.V} (p : bsComplex24.graph.Path u w) : ℤ :=
  ((SerreGraph.Path.darts bsComplex24.graph p).map bsVertHeightWeight).sum

private theorem bsPathHeightSum_eq_diff {u w : bsComplex24.graph.V}
    (p : bsComplex24.graph.Path u w) (hp : bsProjMap.IsVerticalPath p) :
    bsPathHeightSum p = bsHeight w - bsHeight u := by
  induction p with
  | nil => simp [bsPathHeightSum]
  | @cons a b p e ih =>
      have hev : bsProjMap.mapE e.1 = none := (bsProjMap.isVerticalPath_iff _).mp hp e.1 (by simp)
      have hp' : bsProjMap.IsVerticalPath p :=
        (bsProjMap.isVerticalPath_iff _).mpr fun d hd ↦
          (bsProjMap.isVerticalPath_iff _).mp hp d (by simp [hd])
      have ih' := ih hp'
      simp only [bsPathHeightSum, SerreGraph.Path.darts_cons, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton] at ih' ⊢
      rcases hed : e.1 with ⟨v, k, fwd⟩ | ⟨d, i⟩
      · cases fwd
        · have hsa : bsHeight a = k + 1 := congrArg bsHeight (hed ▸ e.2.1).symm
          have htb : bsHeight b = k := congrArg bsHeight (hed ▸ e.2.2).symm
          change _ + (-1 : ℤ) = _; omega
        · have hsa : bsHeight a = k := congrArg bsHeight (hed ▸ e.2.1).symm
          have htb : bsHeight b = k + 1 := congrArg bsHeight (hed ▸ e.2.2).symm
          change _ + (1 : ℤ) = _; omega
      · rw [hed] at hev; cases hev

private theorem vert_reduced_const_sign {u w : bsComplex24.graph.V}
    (p : bsComplex24.graph.Path u w) (hp : bsProjMap.IsVerticalPath p)
    (hred : SerreGraph.Path.IsReduced bsComplex24.graph p) :
    ∀ x ∈ SerreGraph.Path.darts bsComplex24.graph p,
      ∀ y ∈ SerreGraph.Path.darts bsComplex24.graph p,
        bsVertHeightWeight x = bsVertHeightWeight y := by
  induction p with
  | nil => simp
  | @cons a b p e ih =>
      have hev : bsProjMap.mapE e.1 = none := (bsProjMap.isVerticalPath_iff _).mp hp e.1 (by simp)
      have hp' : bsProjMap.IsVerticalPath p :=
        (bsProjMap.isVerticalPath_iff _).mpr fun d hd ↦
          (bsProjMap.isVerticalPath_iff _).mp hp d (by simp [hd])
      cases p with
      | nil =>
          intro x hx y hy
          simp only [SerreGraph.Path.darts_cons, SerreGraph.Path.darts_nil, List.nil_append,
            List.mem_singleton] at hx hy
          rw [hx, hy]
      | cons q f =>
          obtain ⟨hred', hne⟩ :=
            (SerreGraph.Path.isReduced_cons_cons bsComplex24.graph q f e).mp hred
          have hfv : bsProjMap.mapE f.1 = none :=
            (bsProjMap.isVerticalPath_iff _).mp hp' f.1 (by simp)
          have hfe : bsVertHeightWeight e.1 = bsVertHeightWeight f.1 := by
            rcases hed : e.1 with ⟨v, k, fwd⟩ | _
            · rcases hfd : f.1 with ⟨v', k', fwd'⟩ | _
              · have heq : bsGraph24.src (.vert v k fwd) = bsGraph24.tgt (.vert v' k' fwd') :=
                  (hed ▸ e.2.1).trans (hfd ▸ f.2.2).symm
                cases fwd <;> cases fwd'
                · rfl
                · exfalso
                  have hpair : (v, k + 1) = (v', k' + 1) := heq
                  rcases Prod.mk.inj hpair with ⟨hv', hk'⟩
                  apply hne; rw [hed, hfd, hv', show k = k' by omega]; rfl
                · exfalso
                  have hpair : (v, k) = (v', k') := heq
                  rcases Prod.mk.inj heq with ⟨hv', hk'⟩
                  apply hne; rw [hed, hfd, hv', hk']; rfl
                · rfl
              · rw [hfd] at hfv; cases hfv
            · rw [hed] at hev; cases hev
          have hf_mem : f.1 ∈ SerreGraph.Path.darts bsComplex24.graph (q.cons f) := by simp
          have hex (z : bsComplex24.graph.E)
              (hz : z ∈ SerreGraph.Path.darts bsComplex24.graph ((q.cons f).cons e)) :
              bsVertHeightWeight z = bsVertHeightWeight f.1 := by
            rw [SerreGraph.Path.darts_cons, List.mem_append, List.mem_singleton] at hz
            rcases hz with hz | rfl
            · exact ih hp' hred' z hz f.1 hf_mem
            · exact hfe
          exact fun x hx y hy ↦ (hex x hx).trans (hex y hy).symm

private theorem vertical_loop_pathHomotopic_nil {m : bsComplex24.graph.V}
    (p : bsComplex24.graph.Path m m) (hp : bsProjMap.IsVerticalPath p) :
    bsComplex24.PathHomotopic p .nil := by
  let r := SerreGraph.Path.reduce bsComplex24.graph p
  have hr_vert : bsProjMap.IsVerticalPath r :=
    (bsProjMap.isVerticalPath_iff r).mpr fun d hd ↦
      (bsProjMap.isVerticalPath_iff p).mp hp d
        ((SerreGraph.Path.darts_reduce_sublist bsComplex24.graph p).subset hd)
  have hr_nil : r = .nil := by
    cases hr : r with
    | nil => rfl
    | cons q e =>
        exfalso
        have hsum := bsPathHeightSum_eq_diff (q.cons e) (hr ▸ hr_vert)
        rw [sub_self] at hsum
        have hcst := vert_reduced_const_sign (q.cons e) (hr ▸ hr_vert)
          (hr ▸ SerreGraph.Path.isReduced_reduce bsComplex24.graph p)
        have hmap : (SerreGraph.Path.darts bsComplex24.graph (q.cons e)).map bsVertHeightWeight =
            List.replicate (SerreGraph.Path.darts bsComplex24.graph (q.cons e)).length
              (bsVertHeightWeight e.1) :=
          List.eq_replicate_iff.mpr ⟨by simp, fun _ hz ↦ by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz; exact hcst x hx e.1 (by simp)⟩
        rw [bsPathHeightSum, hmap, List.sum_replicate, SerreGraph.Path.length_darts,
          Quiver.Path.length_cons, nsmul_eq_mul] at hsum
        have hev : bsProjMap.mapE e.1 = none :=
          (bsProjMap.isVerticalPath_iff _).mp (hr ▸ hr_vert) e.1 (by simp)
        rcases hed : e.1 with ⟨v, k, _ | _⟩ | _
        · rw [hed] at hsum; simp [bsVertHeightWeight] at hsum; omega
        · rw [hed] at hsum; simp [bsVertHeightWeight] at hsum; omega
        · rw [hed] at hev; cases hev
  exact pathHomotopic_of_serreHomotopic (C := bsComplex24)
    (hr_nil ▸ SerreGraph.Path.homotopic_reduce bsComplex24.graph p)

private theorem bsComplex24_face_square_fwd (e : bsTree.E) (he : bsTreeIsForward e = true)
    (i : ℤ) :
    ∃ (v₁ : bsComplex24.graph.Path (bsComplex24.graph.src (bsDartE (.horiz e i)))
        (bsComplex24.graph.src (bsDartE (.horiz e (i + 1)))))
      (v₂ : bsComplex24.graph.Path (bsComplex24.graph.tgt (bsDartE (.horiz e i)))
        (bsComplex24.graph.tgt (bsDartE (.horiz e (i + 1))))),
      bsProjMap.IsVerticalPath v₁ ∧ bsProjMap.IsVerticalPath v₂ ∧
      bsComplex24.PathHomotopic
        ((bsComplex24.dartPath (bsDartE (.horiz e i)) rfl rfl).comp v₂)
        (v₁.comp (bsComplex24.dartPath (bsDartE (.horiz e (i + 1))) rfl rfl)) := by
  let v := bsTree.src e; let w := bsTree.tgt e; let g := boolToInt (bsTreeGamma e)
  have hrev : bsTreeIsForward (bsTree.rev e) = false := by rw [bsTreeIsForward_rev, he]; rfl
  have hs0 : bsComplex24.graph.src (bsDartE (.horiz e i)) = bsVert v i :=
    bsGraph24_src_horiz_fwd he i
  have ht0 : bsComplex24.graph.tgt (bsDartE (.horiz e i)) = bsVert w (2 * i + g) :=
    bsGraph24_tgt_horiz_fwd he i
  have hs1 : bsComplex24.graph.src (bsDartE (.horiz e (i + 1))) = bsVert v (i + 1) :=
    bsGraph24_src_horiz_fwd he (i + 1)
  have ht1 : bsComplex24.graph.tgt (bsDartE (.horiz e (i + 1))) = bsVert w (2 * i + 2 + g) :=
    (bsGraph24_tgt_horiz_fwd he (i + 1)).trans (congrArg (bsVert w) (by omega))
  let p_ei : bsComplex24.graph.Path (bsVert v i) (bsVert w (2 * i + g)) :=
    bsComplex24.dartPath (bsDartE (.horiz e i)) hs0 ht0
  let p_ei1 : bsComplex24.graph.Path (bsVert v (i + 1)) (bsVert w (2 * i + 2 + g)) :=
    bsComplex24.dartPath (bsDartE (.horiz e (i + 1))) hs1 ht1
  let p_v : bsComplex24.graph.Path (bsVert v i) (bsVert v (i + 1)) := vertStepUp v i
  let p_w : bsComplex24.graph.Path (bsVert w (2 * i + g)) (bsVert w (2 * i + 2 + g)) :=
    ((vertStepUp w (2 * i + g)).cast rfl (congrArg (bsVert w) (by omega))).comp
      ((vertStepUp w (2 * i + 1 + g)).cast rfl (congrArg (bsVert w) (by omega)))
  let f : bsComplex24.Face := (⟨e, he⟩, i)
  have hbase : bsComplex24.faceBase f = bsVert w (2 * i + g) := by
    rw [bsComplex24.faceBase_def]
    exact (bsGraph24_src_horiz_bwd hrev i).trans (Prod.ext (bsTree.src_rev e)
      (by rw [bsTreeGamma_rev]; rfl))
  have hbdry : (bsComplex24.faceBoundary f).cast hbase hbase =
      ((p_ei.reverse.comp p_v).comp p_ei1).comp p_w.reverse :=
    serrePath_eq_of_darts_eq <| by
      have hd_v : SerreGraph.Path.darts bsComplex24.graph p_v = [bsDartE (.vert v i true)] :=
        darts_dartPath bsComplex24 (bsDartE (.vert v i true)) rfl rfl
      have hd_ei : SerreGraph.Path.darts bsComplex24.graph p_ei.reverse =
          [bsDartE (.horiz (bsTree.rev e) i)] := by
        rw [SerreGraph.Path.darts_reverse,
          darts_dartPath bsComplex24 (bsDartE (.horiz e i)) hs0 ht0]; rfl
      have hd_ei1 : SerreGraph.Path.darts bsComplex24.graph p_ei1 =
          [bsDartE (.horiz e (i + 1))] :=
        darts_dartPath bsComplex24 (bsDartE (.horiz e (i + 1))) hs1 ht1
      have hd_w1 : SerreGraph.Path.darts bsComplex24.graph (vertStepUp w (2 * i + g)) =
          [bsDartE (.vert w (2 * i + g) true)] :=
        darts_dartPath bsComplex24 (bsDartE (.vert w (2 * i + g) true)) rfl rfl
      have hd_w2 : SerreGraph.Path.darts bsComplex24.graph (vertStepUp w (2 * i + 1 + g)) =
          [bsDartE (.vert w (2 * i + 1 + g) true)] :=
        darts_dartPath bsComplex24 (bsDartE (.vert w (2 * i + 1 + g) true)) rfl rfl
      have hd_pw : SerreGraph.Path.darts bsComplex24.graph p_w.reverse =
          [bsDartE (.vert w (2 * i + 1 + g) false), bsDartE (.vert w (2 * i + g) false)] := by
        rw [SerreGraph.Path.darts_reverse, SerreGraph.Path.darts_comp,
          SerreGraph.Path.darts_cast, SerreGraph.Path.darts_cast, hd_w1, hd_w2]; rfl
      rw [SerreGraph.Path.darts_cast, bsComplex24.darts_faceBoundary,
        SerreGraph.Path.darts_comp, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_comp,
        hd_ei, hd_v, hd_ei1, hd_pw]; rfl
  have hnil : bsComplex24.PathHomotopic
      (((p_ei.reverse.comp p_v).comp p_ei1).comp p_w.reverse) .nil := by
    have h := (PathHomotopic.face_boundary (C := bsComplex24) f).cast hbase hbase
    rwa [hbdry, Quiver.Path.cast_nil] at h
  have hcomm : bsComplex24.PathHomotopic (p_ei.comp p_w) (p_v.comp p_ei1) := by
    refine (PathClass.mk_eq_mk_iff (C := bsComplex24)).mp ?_
    have h1 : ((((PathClass.mk (C := bsComplex24) p_ei).inv.comp
          (PathClass.mk (C := bsComplex24) p_v)).comp
          (PathClass.mk (C := bsComplex24) p_ei1)).comp
          (PathClass.mk (C := bsComplex24) p_w).inv) = PathClass.id (bsVert w (2 * i + g)) :=
      (PathClass.mk_eq_mk_iff (C := bsComplex24)).mpr hnil
    let ce := PathClass.mk (C := bsComplex24) p_ei; let ce1 := PathClass.mk (C := bsComplex24) p_ei1
    let cv := PathClass.mk (C := bsComplex24) p_v; let cw := PathClass.mk (C := bsComplex24) p_w
    change ce.comp cw = cv.comp ce1
    calc ce.comp cw = ce.comp ((PathClass.id _).comp cw) := by rw [PathClass.id_comp]
      _ = ce.comp ((((ce.inv.comp cv).comp ce1).comp cw.inv).comp cw) := by rw [h1]
      _ = (ce.comp ce.inv).comp ((cv.comp ce1).comp (cw.inv.comp cw)) := by
            simp only [PathClass.comp_assoc]
      _ = cv.comp ce1 := by
            rw [PathClass.comp_inv, PathClass.inv_comp, PathClass.id_comp, PathClass.comp_id]
  refine ⟨p_v.cast hs0.symm hs1.symm, p_w.cast ht0.symm ht1.symm,
    bsProjMap.isVerticalPath_cast _ _ (isVerticalPath_vertStepUp v i),
    bsProjMap.isVerticalPath_cast _ _ (bsProjMap.isVerticalPath_comp
      (bsProjMap.isVerticalPath_cast rfl _ (isVerticalPath_vertStepUp w _))
      (bsProjMap.isVerticalPath_cast rfl _ (isVerticalPath_vertStepUp w _))), ?_⟩
  have hL : (bsComplex24.dartPath (bsDartE (.horiz e i)) rfl rfl).comp
      (p_w.cast ht0.symm ht1.symm) = (p_ei.comp p_w).cast hs0.symm ht1.symm :=
    serrePath_eq_of_darts_eq <| by
      rw [SerreGraph.Path.darts_comp, SerreGraph.Path.darts_cast, SerreGraph.Path.darts_cast,
        darts_dartPath bsComplex24 (bsDartE (.horiz e i)) rfl rfl,
        SerreGraph.Path.darts_comp bsComplex24.graph p_ei p_w,
        darts_dartPath bsComplex24 (bsDartE (.horiz e i)) hs0 ht0]
  have hR : (p_v.cast hs0.symm hs1.symm).comp
      (bsComplex24.dartPath (bsDartE (.horiz e (i + 1))) rfl rfl) =
      (p_v.comp p_ei1).cast hs0.symm ht1.symm :=
    serrePath_eq_of_darts_eq <| by
      rw [SerreGraph.Path.darts_comp, SerreGraph.Path.darts_cast, SerreGraph.Path.darts_cast,
        darts_dartPath bsComplex24 (bsDartE (.horiz e (i + 1))) rfl rfl,
        SerreGraph.Path.darts_comp bsComplex24.graph p_v p_ei1,
        darts_dartPath bsComplex24 (bsDartE (.horiz e (i + 1))) hs1 ht1]
  rw [hL, hR]; exact hcomm.cast hs0.symm ht1.symm

private theorem bsComplex24_square_step (d : bsTree.E) (i : ℤ) :
    ∃ (v₁ : bsComplex24.graph.Path (bsComplex24.graph.src (bsDartE (.horiz d i)))
        (bsComplex24.graph.src (bsDartE (.horiz d (i + 1)))))
      (v₂ : bsComplex24.graph.Path (bsComplex24.graph.tgt (bsDartE (.horiz d i)))
        (bsComplex24.graph.tgt (bsDartE (.horiz d (i + 1))))),
      bsProjMap.IsVerticalPath v₁ ∧ bsProjMap.IsVerticalPath v₂ ∧
      bsComplex24.PathHomotopic
        ((bsComplex24.dartPath (bsDartE (.horiz d i)) rfl rfl).comp v₂)
        (v₁.comp (bsComplex24.dartPath (bsDartE (.horiz d (i + 1))) rfl rfl)) := by
  cases hd : bsTreeIsForward d with
  | true => exact bsComplex24_face_square_fwd d hd i
  | false =>
      have hrev : bsTreeIsForward (bsTree.rev d) = true := by rw [bsTreeIsForward_rev, hd]; rfl
      obtain ⟨u₁, u₂, hu₁, hu₂, hsq⟩ := bsComplex24_face_square_fwd (bsTree.rev d) hrev i
      have hrevE (j : ℤ) : bsDartE (.horiz (bsTree.rev d) j) =
          bsComplex24.graph.rev (bsDartE (.horiz d j)) := rfl
      have hs0 : bsComplex24.graph.tgt (bsDartE (.horiz (bsTree.rev d) i)) =
          bsComplex24.graph.src (bsDartE (.horiz d i)) := by rw [hrevE, bsComplex24.graph.tgt_rev]
      have ht0 : bsComplex24.graph.src (bsDartE (.horiz (bsTree.rev d) i)) =
          bsComplex24.graph.tgt (bsDartE (.horiz d i)) := by rw [hrevE, bsComplex24.graph.src_rev]
      have hs1 : bsComplex24.graph.tgt (bsDartE (.horiz (bsTree.rev d) (i + 1))) =
          bsComplex24.graph.src (bsDartE (.horiz d (i + 1))) := by
        rw [hrevE, bsComplex24.graph.tgt_rev]
      have ht1 : bsComplex24.graph.src (bsDartE (.horiz (bsTree.rev d) (i + 1))) =
          bsComplex24.graph.tgt (bsDartE (.horiz d (i + 1))) := by
        rw [hrevE, bsComplex24.graph.src_rev]
      refine ⟨u₂.cast hs0 hs1, u₁.cast ht0 ht1,
        bsProjMap.isVerticalPath_cast _ _ hu₂, bsProjMap.isVerticalPath_cast _ _ hu₁, ?_⟩
      have hrev0 : bsComplex24.dartPath (bsDartE (.horiz d i)) rfl rfl =
          ((bsComplex24.dartPath (bsDartE (.horiz (bsTree.rev d) i)) rfl rfl).reverse).cast
            hs0 ht0 :=
        serrePath_eq_of_darts_eq (by
          rw [SerreGraph.Path.darts_cast, SerreGraph.Path.darts_reverse, darts_dartPath,
            darts_dartPath]
          exact congrArg List.singleton (congrArg (fun x ↦ bsDartE (.horiz x i))
            (bsTree.rev_rev d)).symm)
      have hrev1 : bsComplex24.dartPath (bsDartE (.horiz d (i + 1))) rfl rfl =
          ((bsComplex24.dartPath (bsDartE (.horiz (bsTree.rev d) (i + 1))) rfl rfl).reverse).cast
            hs1 ht1 :=
        serrePath_eq_of_darts_eq (by
          rw [SerreGraph.Path.darts_cast, SerreGraph.Path.darts_reverse, darts_dartPath,
            darts_dartPath]
          exact congrArg List.singleton (congrArg (fun x ↦ bsDartE (.horiz x (i + 1)))
            (bsTree.rev_rev d)).symm)
      have hcast_eq : ∀ {a b c a' b' c' : bsComplex24.graph.V}
          (ha : a = a') (hb : b = b') (hc : c = c')
          (p : bsComplex24.graph.Path a b) (q : bsComplex24.graph.Path b c),
          (p.cast ha hb).comp (q.cast hb hc) = (p.comp q).cast ha hc := by
        rintro a b c _ _ _ rfl rfl rfl p q; rfl
      rw [hrev0, hrev1, hcast_eq hs0 ht0 ht1, hcast_eq hs0 hs1 ht1]
      refine PathHomotopic.cast hs0 ht1 ((PathClass.mk_eq_mk_iff (C := bsComplex24)).mp ?_)
      have hsq' := (PathClass.mk_eq_mk_iff (C := bsComplex24)).mpr hsq
      simp only [← PathClass.comp_mk, ← PathClass.inv_mk] at hsq' ⊢
      let ce0 := PathClass.mk (C := bsComplex24)
        (bsComplex24.dartPath (bsDartE (.horiz (bsTree.rev d) i)) rfl rfl)
      let ce1 := PathClass.mk (C := bsComplex24)
        (bsComplex24.dartPath (bsDartE (.horiz (bsTree.rev d) (i + 1))) rfl rfl)
      let cu1 := PathClass.mk (C := bsComplex24) u₁; let cu2 := PathClass.mk (C := bsComplex24) u₂
      calc ce0.inv.comp cu1 = (ce0.inv.comp cu1).comp (ce1.comp ce1.inv) := by
              rw [PathClass.comp_inv, PathClass.comp_id]
        _ = ce0.inv.comp ((cu1.comp ce1).comp ce1.inv) := by simp only [PathClass.comp_assoc]
        _ = ce0.inv.comp ((ce0.comp cu2).comp ce1.inv) := by rw [← hsq']
        _ = (ce0.inv.comp ce0).comp (cu2.comp ce1.inv) := by simp only [PathClass.comp_assoc]
        _ = cu2.comp ce1.inv := by rw [PathClass.inv_comp, PathClass.id_comp]

private theorem bsComplex24_square_nat (d : bsTree.E) (i : ℤ) :
    ∀ k : ℕ,
      ∃ (v₁ : bsComplex24.graph.Path (bsComplex24.graph.src (bsDartE (.horiz d i)))
          (bsComplex24.graph.src (bsDartE (.horiz d (i + k)))))
        (v₂ : bsComplex24.graph.Path (bsComplex24.graph.tgt (bsDartE (.horiz d i)))
          (bsComplex24.graph.tgt (bsDartE (.horiz d (i + k))))),
        bsProjMap.IsVerticalPath v₁ ∧ bsProjMap.IsVerticalPath v₂ ∧
        bsComplex24.PathHomotopic
          ((bsComplex24.dartPath (bsDartE (.horiz d i)) rfl rfl).comp v₂)
          (v₁.comp (bsComplex24.dartPath (bsDartE (.horiz d (i + k))) rfl rfl))
  | 0 => by
      have h0 : i + ((0 : ℕ) : ℤ) = i := by omega
      refine ⟨(.nil : bsComplex24.graph.Path _ _).cast rfl (by rw [h0]),
        (.nil : bsComplex24.graph.Path _ _).cast rfl (by rw [h0]),
        bsProjMap.isVerticalPath_cast rfl _ (bsProjMap.isVerticalPath_nil _),
        bsProjMap.isVerticalPath_cast rfl _ (bsProjMap.isVerticalPath_nil _), ?_⟩
      have heq_p : (bsComplex24.dartPath (bsDartE (.horiz d i)) rfl rfl).comp
          ((.nil : bsComplex24.graph.Path _ _).cast rfl (by rw [h0])) =
          ((.nil : bsComplex24.graph.Path _ _).cast rfl (by rw [h0])).comp
            (bsComplex24.dartPath (bsDartE (.horiz d (i + ((0 : ℕ) : ℤ)))) rfl rfl) :=
        serrePath_eq_of_darts_eq (by
          rw [SerreGraph.Path.darts_comp, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_cast,
            SerreGraph.Path.darts_cast, SerreGraph.Path.darts_nil, SerreGraph.Path.darts_nil,
            List.append_nil, List.nil_append, darts_dartPath, darts_dartPath, h0])
      rw [heq_p]; exact PathHomotopic.refl _
  | k + 1 => by
      obtain ⟨v₁, v₂, hv₁, hv₂, hsq⟩ := bsComplex24_square_nat d i k
      obtain ⟨s₁, s₂, hs₁, hs₂, hstep⟩ := bsComplex24_square_step d (i + k)
      have hcast_step : ∀ (j : ℤ), i + (k : ℤ) + 1 = j →
          ∃ (u₁ : bsComplex24.graph.Path (bsComplex24.graph.src (bsDartE (.horiz d i)))
              (bsComplex24.graph.src (bsDartE (.horiz d j))))
            (u₂ : bsComplex24.graph.Path (bsComplex24.graph.tgt (bsDartE (.horiz d i)))
              (bsComplex24.graph.tgt (bsDartE (.horiz d j)))),
            bsProjMap.IsVerticalPath u₁ ∧ bsProjMap.IsVerticalPath u₂ ∧
            bsComplex24.PathHomotopic
              ((bsComplex24.dartPath (bsDartE (.horiz d i)) rfl rfl).comp u₂)
              (u₁.comp (bsComplex24.dartPath (bsDartE (.horiz d j)) rfl rfl)) := by
        rintro _ rfl
        refine ⟨v₁.comp s₁, v₂.comp s₂, bsProjMap.isVerticalPath_comp hv₁ hs₁,
          bsProjMap.isVerticalPath_comp hv₂ hs₂, ?_⟩
        rw [← Quiver.Path.comp_assoc, Quiver.Path.comp_assoc v₁ s₁]
        exact (hsq.comp_right s₂).trans <| by
          rw [Quiver.Path.comp_assoc v₁]; exact hstep.comp_left v₁
      exact hcast_step _ (by omega)

private theorem bsComplex24_square (d : bsTree.E) (i j : ℤ) :
    ∃ (v₁ : bsComplex24.graph.Path (bsComplex24.graph.src (bsDartE (.horiz d i)))
        (bsComplex24.graph.src (bsDartE (.horiz d j))))
      (v₂ : bsComplex24.graph.Path (bsComplex24.graph.tgt (bsDartE (.horiz d i)))
        (bsComplex24.graph.tgt (bsDartE (.horiz d j)))),
      bsProjMap.IsVerticalPath v₁ ∧ bsProjMap.IsVerticalPath v₂ ∧
      bsComplex24.PathHomotopic
        ((bsComplex24.dartPath (bsDartE (.horiz d i)) rfl rfl).comp v₂)
        (v₁.comp (bsComplex24.dartPath (bsDartE (.horiz d j)) rfl rfl)) := by
  rcases le_total i j with hij | hji
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = i + k := ⟨(j - i).toNat, by omega⟩
    exact bsComplex24_square_nat d i k
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = j + k := ⟨(i - j).toNat, by omega⟩
    obtain ⟨v₁, v₂, hv₁, hv₂, hsq⟩ := bsComplex24_square_nat d j k
    refine ⟨v₁.reverse, v₂.reverse,
      bsProjMap.isVerticalPath_reverse hv₁, bsProjMap.isVerticalPath_reverse hv₂,
      (PathClass.mk_eq_mk_iff (C := bsComplex24)).mp ?_⟩
    have hsq' := (PathClass.mk_eq_mk_iff (C := bsComplex24)).mpr hsq
    simp only [← PathClass.comp_mk, ← PathClass.inv_mk] at hsq' ⊢
    let cej := PathClass.mk (C := bsComplex24)
      (bsComplex24.dartPath (bsDartE (.horiz d j)) rfl rfl)
    let cei := PathClass.mk (C := bsComplex24)
      (bsComplex24.dartPath (bsDartE (.horiz d (j + k))) rfl rfl)
    let cv1 := PathClass.mk (C := bsComplex24) v₁; let cv2 := PathClass.mk (C := bsComplex24) v₂
    calc cei.comp cv2.inv = (cv1.inv.comp cv1).comp (cei.comp cv2.inv) := by
            rw [PathClass.inv_comp, PathClass.id_comp]
      _ = cv1.inv.comp ((cv1.comp cei).comp cv2.inv) := by simp only [PathClass.comp_assoc]
      _ = cv1.inv.comp ((cej.comp cv2).comp cv2.inv) := by rw [← hsq']
      _ = cv1.inv.comp (cej.comp (cv2.comp cv2.inv)) := by simp only [PathClass.comp_assoc]
      _ = cv1.inv.comp cej := by rw [PathClass.comp_inv, PathClass.comp_id]

/-- The Baumslag--Solitar complex $X_{2, 4}$ (`bsComplex24`) is simply connected. -/
theorem isSimplyConnected_bsComplex24 : bsComplex24.IsSimplyConnected := by
  refine bsProjMap.isSimplyConnected_of_fiberCriterion isSimplyConnected_bsTreeComplex ?_ ?_ ?_ ?_
    (fun f ↦ f.elim)
  · intro c
    refine ⟨⟨bsVert c 0, rfl⟩, fun {m₁ m₂} h₁ h₂ ↦ ?_⟩
    rcases m₁ with ⟨v₁, i₁⟩; rcases m₂ with ⟨v₂, i₂⟩
    have hv1 : v₁ = c := h₁; have hv2 : v₂ = c := h₂
    have hm1 : (v₁, i₁) = bsVert c i₁ := Prod.ext hv1 rfl
    have hm2 : (v₂, i₂) = bsVert c i₂ := Prod.ext hv2 rfl
    rw [hm1, hm2]; exact exists_vertical_path c i₁ i₂
  · intro _ p hp; exact vertical_loop_pathHomotopic_nil p hp
  · intro b; exact ⟨bsDartE (.horiz b 0), rfl⟩
  · intro b e₁ e₂ he₁ he₂
    rcases e₁ with ⟨_, _, _⟩ | ⟨d₁, i₁⟩
    · cases he₁
    · rcases e₂ with ⟨_, _, _⟩ | ⟨d₂, i₂⟩
      · cases he₂
      · have hd12 : d₁ = d₂ := (Option.some.inj he₁).trans (Option.some.inj he₂).symm
        subst hd12; exact bsComplex24_square d₁ i₁ i₂

/-- The Baumslag--Solitar complex $X_{2, 4}$ (`bsComplex24`) is path-connected. -/
theorem isPathConnected_bsComplex24 : bsComplex24.IsPathConnected :=
  isSimplyConnected_bsComplex24.1

/-! ### 3. Local Star and Corner Parametrizations of $X_{2, 4}$ -/

/-- Parity predicate on `ℤ × Bool`: `false` if `i + boolToInt δ` is even, `true` if odd. -/
@[expose] def shiftParity (i : ℤ) (δ : Bool) : Bool := decide ((i + boolToInt δ) % 2 ≠ 0)

@[simp] theorem shiftParity_add_one (i : ℤ) (δ : Bool) :
    shiftParity (i + 1) δ = !(shiftParity i δ) := by
  simp only [shiftParity]
  rcases Int.emod_two_eq (i + boolToInt δ) with h0 | h1
  · have h' : (i + 1 + boolToInt δ) % 2 = 1 := by omega
    simp [h0, h']
  · have h' : (i + 1 + boolToInt δ) % 2 = 0 := by omega
    simp [h1, h']

@[simp] theorem shiftParity_not_delta (i : ℤ) (δ : Bool) :
    shiftParity i (!δ) = !(shiftParity i δ) := by
  have heq : i + boolToInt true = i + 1 + boolToInt false := by simp
  have h1 := shiftParity_add_one i false
  cases δ with
  | false => simpa [shiftParity, heq] using h1
  | true =>
      simp only [shiftParity, heq] at h1 ⊢
      cases h : decide ((i + 1 + boolToInt false) % 2 ≠ 0) <;> simp_all

theorem shiftParity_xor (i : ℤ) (b : Bool) :
    shiftParity i (b != shiftParity i false) = b := by
  cases b <;> cases h0 : shiftParity i false
  · simp [h0]
  · rw [Bool.false_bne, show shiftParity i true = !(shiftParity i false) from
      shiftParity_not_delta i false, h0]; rfl
  · rw [Bool.true_bne, Bool.not_false, show shiftParity i true = !(shiftParity i false) from
      shiftParity_not_delta i false, h0]; rfl
  · simp [h0]

theorem shiftParity_ne_of_ne {i : ℤ} {δ₁ δ₂ : Bool} (h : δ₁ ≠ δ₂) :
    shiftParity i δ₁ ≠ shiftParity i δ₂ := by
  cases δ₁ <;> cases δ₂
  · exact absurd rfl h
  · rw [show shiftParity i true = !(shiftParity i false) from shiftParity_not_delta i false]
    cases shiftParity i false <;> decide
  · rw [show shiftParity i true = !(shiftParity i false) from shiftParity_not_delta i false]
    cases shiftParity i false <;> decide
  · exact absurd rfl h

private theorem int_eq_of_two_mul_add_bool {q₁ q₂ : ℤ} {b₁ b₂ : Bool}
    (h : 2 * q₁ + boolToInt b₁ = 2 * q₂ + boolToInt b₂) : q₁ = q₂ ∧ b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp [boolToInt] at h
  · exact ⟨by omega, rfl⟩
  · omega
  · omega
  · exact ⟨by omega, rfl⟩

/-- Parity bit `decide (k % 2 ≠ 0)` of an integer `k`. -/
@[expose] def intMod2Bool (k : ℤ) : Bool := decide (k % 2 ≠ 0)

theorem two_mul_ediv_add_intMod2Bool (k : ℤ) :
    2 * (k / 2) + boolToInt (intMod2Bool k) = k := by
  simp only [intMod2Bool]
  rcases Int.emod_two_eq k with h0 | h1 <;> [simp [h0]; simp [h1]] <;> omega

/-- Six-element tag type indexing the outgoing star at any vertex `(v, k)` of `bsComplex24`. -/
inductive BSStarTag : Type
  /-- Vertical dart with forward flag `fwd`. -/
  | vert (fwd : Bool)
  /-- Forward horizontal dart with $\delta(e) = \delta$. -/
  | out (δ : Bool)
  /-- Backward horizontal dart with $\delta(e) = \delta$. -/
  | inn (δ : Bool)
  deriving DecidableEq

/-- Forward star parametrization map at vertex `(v, k)` of `bsComplex24`. -/
@[expose] def bsStarToFun (v : bsTree.V) (k : ℤ) :
    BSStarTag → { d : bsComplex24.graph.E // bsComplex24.graph.src d = bsVert v k }
  | .vert true => ⟨bsDartE (.vert v k true), rfl⟩
  | .vert false => ⟨bsDartE (.vert v (k - 1) false), congrArg (bsVert v) (by omega)⟩
  | .out δ =>
      let e := (bsTreeOutEquiv v).symm δ
      ⟨bsDartE (.horiz e.1 k), (bsGraph24_src_horiz_fwd e.2.2 k).trans (Prod.ext e.2.1 rfl)⟩
  | .inn δ =>
      let e := (bsTreeInEquiv v).symm (intMod2Bool k, δ)
      ⟨bsDartE (.horiz e.1 (k / 2)), (bsGraph24_src_horiz_bwd e.2.2 (k / 2)).trans
        (Prod.ext e.2.1 ((congrArg (fun b ↦ 2 * (k / 2) + boolToInt b)
          (bsTreeInEquiv_symm_gamma v (intMod2Bool k) δ)).trans
          (two_mul_ediv_add_intMod2Bool k)))⟩

@[simp] theorem bsStarToFun_vert_true (v : bsTree.V) (k : ℤ) :
    (bsStarToFun v k (.vert true)).1 = bsDartE (.vert v k true) := rfl

@[simp] theorem bsStarToFun_vert_false (v : bsTree.V) (k : ℤ) :
    (bsStarToFun v k (.vert false)).1 = bsDartE (.vert v (k - 1) false) := rfl

/-- Equivalence between `BSStarTag` and the outgoing star at `(v, k)` in `bsComplex24`. -/
@[expose] def bsStarEquiv (v : bsTree.V) (k : ℤ) :
    BSStarTag ≃ { d : bsComplex24.graph.E // bsComplex24.graph.src d = bsVert v k } where
  toFun := bsStarToFun v k
  invFun d := match d.1 with
    | .vert _ _ fwd => .vert fwd
    | .horiz e _ => if bsTreeIsForward e then .out (bsTreeDelta e) else .inn (bsTreeDelta e)
  left_inv t := by
    cases t with
    | vert fwd => cases fwd <;> rfl
    | out δ =>
        let e := (bsTreeOutEquiv v).symm δ
        change (if bsTreeIsForward e.1 then BSStarTag.out (bsTreeDelta e.1)
          else BSStarTag.inn (bsTreeDelta e.1)) = BSStarTag.out δ
        rw [e.2.2, bsTreeOutEquiv_symm_delta v δ]; rfl
    | inn δ =>
        let e := (bsTreeInEquiv v).symm (intMod2Bool k, δ)
        change (if bsTreeIsForward e.1 then BSStarTag.out (bsTreeDelta e.1)
          else BSStarTag.inn (bsTreeDelta e.1)) = BSStarTag.inn δ
        rw [e.2.2, bsTreeInEquiv_symm_delta v (intMod2Bool k) δ]; rfl
  right_inv := by
    rintro ⟨d, hd⟩; apply Subtype.ext
    rcases d with ⟨v', i, fwd⟩ | ⟨e, i⟩
    · cases fwd
      · change (v', i + 1) = (v, k) at hd; rcases Prod.mk.inj hd with ⟨rfl, _⟩
        exact congrArg (fun j ↦ bsDartE (.vert v' j false)) (by omega)
      · change (v', i) = (v, k) at hd; rcases Prod.mk.inj hd with ⟨rfl, rfl⟩; rfl
    · let e' : bsTree.E := e
      cases hf : bsTreeIsForward e' with
      | true =>
          change bsGraph24.src (.horiz e' i) = (v, k) at hd
          rw [bsGraph24_src_horiz_fwd hf] at hd; rcases Prod.mk.inj hd with ⟨hv, rfl⟩
          have he : ((bsTreeOutEquiv v).symm (bsTreeDelta e')).1 = e' :=
            congrArg Subtype.val ((bsTreeOutEquiv v).symm_apply_apply ⟨e', hv, hf⟩)
          have h1 : (bsStarToFun v i (if bsTreeIsForward e' then .out (bsTreeDelta e')
              else .inn (bsTreeDelta e'))).1 = (bsStarToFun v i (.out (bsTreeDelta e'))).1 := by
            rw [hf]; rfl
          exact h1.trans (congrArg (fun x ↦ bsDartE (.horiz x i)) he)
      | false =>
          change bsGraph24.src (.horiz e' i) = (v, k) at hd
          rw [bsGraph24_src_horiz_bwd hf] at hd; rcases Prod.mk.inj hd with ⟨hv, hi⟩
          obtain ⟨hq, hγ⟩ := int_eq_of_two_mul_add_bool
            ((two_mul_ediv_add_intMod2Bool k).trans hi.symm)
          have he : ((bsTreeInEquiv v).symm (intMod2Bool k, bsTreeDelta e')).1 = e' := by
            rw [hγ]; exact congrArg Subtype.val ((bsTreeInEquiv v).symm_apply_apply ⟨e', hv, hf⟩)
          have h1 : (bsStarToFun v k (if bsTreeIsForward e' then .out (bsTreeDelta e')
              else .inn (bsTreeDelta e'))).1 = (bsStarToFun v k (.inn (bsTreeDelta e'))).1 := by
            rw [hf]; rfl
          exact h1.trans (congrArg₂ (fun x j ↦ bsDartE (.horiz x j)) he hq)

/-- Non-dependent product equivalence for corners of `bsComplex24`. -/
@[expose] def bsCornerEquiv : BSFace × Fin 5 ≃ bsComplex24.Corner where
  toFun p := ⟨p.1, p.2⟩; invFun c := (c.1, c.2)
  left_inv := fun ⟨_, _⟩ ↦ rfl; right_inv := fun ⟨_, _⟩ ↦ rfl

theorem bsComplex24_outgoing_eval (f : BSFace) (k : Fin 5) :
    bsComplex24.outgoing (bsCornerEquiv (f, k)) =
      match k with
      | ⟨0, _⟩ => bsDartE (.horiz (bsTree.rev f.1.1) f.2)
      | ⟨1, _⟩ => bsDartE (.vert (bsTree.src f.1.1) f.2 true)
      | ⟨2, _⟩ => bsDartE (.horiz f.1.1 (f.2 + 1))
      | ⟨3, _⟩ => bsDartE (.vert (bsTree.tgt f.1.1)
          (2 * f.2 + 1 + boolToInt (bsTreeGamma f.1.1)) false)
      | ⟨4, _⟩ => bsDartE (.vert (bsTree.tgt f.1.1)
          (2 * f.2 + boolToInt (bsTreeGamma f.1.1)) false) := by
  rw [PolygonalComplex.outgoing_def]; fin_cases k <;> rfl

private theorem bsComplex24_outgoing_cases {d : bsComplex24.graph.E} {f : BSFace}
    {k : Fin 5} (h : bsComplex24.outgoing (bsCornerEquiv (f, k)) = d) :
    match d with
    | .horiz e i =>
        (k = ⟨0, by decide⟩ ∧ bsTreeIsForward e = false ∧ f.1.1 = bsTree.rev e ∧ f.2 = i) ∨
        (k = ⟨2, by decide⟩ ∧ bsTreeIsForward e = true ∧ f.1.1 = e ∧ f.2 = i - 1)
    | .vert v i true => k = ⟨1, by decide⟩ ∧ bsTree.src f.1.1 = v ∧ f.2 = i
    | .vert v i false =>
        (k = ⟨3, by decide⟩ ∧ bsTree.tgt f.1.1 = v ∧
          2 * f.2 + 1 + boolToInt (bsTreeGamma f.1.1) = i) ∨
        (k = ⟨4, by decide⟩ ∧ bsTree.tgt f.1.1 = v ∧
          2 * f.2 + boolToInt (bsTreeGamma f.1.1) = i) := by
  rcases f with ⟨⟨e, he⟩, j⟩
  rw [bsComplex24_outgoing_eval] at h
  fin_cases k
  · dsimp [bsDartE] at h; subst h
    have hrf : bsTreeIsForward (bsTree.rev e) = false := by rw [bsTreeIsForward_rev, he]; rfl
    exact Or.inl ⟨rfl, hrf, (bsTree.rev_rev e).symm, rfl⟩
  · dsimp [bsDartE] at h; subst h; exact ⟨rfl, rfl, rfl⟩
  · dsimp [bsDartE] at h; subst h; exact Or.inr ⟨rfl, he, rfl, by omega⟩
  · dsimp [bsDartE] at h; subst h; exact Or.inl ⟨rfl, rfl, rfl⟩
  · dsimp [bsDartE] at h; subst h; exact Or.inr ⟨rfl, rfl, rfl⟩

/-- Unique corner of `bsComplex24` whose outgoing dart is `BSDart.horiz e i`. -/
@[expose] def bsHorizCorner (e : bsTree.E) (i : ℤ) :
    { c : bsComplex24.Corner // bsComplex24.outgoing c = bsDartE (.horiz e i) } :=
  if hf : bsTreeIsForward e = true then
    ⟨bsCornerEquiv ((⟨e, hf⟩, i - 1), ⟨2, by decide⟩), by
      rw [bsComplex24_outgoing_eval]; exact congrArg (fun j ↦ bsDartE (.horiz e j)) (by omega)⟩
  else
    have hrf : bsTreeIsForward (bsTree.rev e) = true := by
      rw [bsTreeIsForward_rev]; cases h : bsTreeIsForward e <;> simp_all
    ⟨bsCornerEquiv ((⟨bsTree.rev e, hrf⟩, i), ⟨0, by decide⟩), by
      rw [bsComplex24_outgoing_eval]
      exact congrArg (fun x ↦ bsDartE (.horiz x i)) (bsTree.rev_rev e)⟩

/-- Every horizontal dart of `bsComplex24` has a unique corner (`bsHorizCorner e i`). -/
theorem bsHorizCorner_unique {e : bsTree.E} {i : ℤ}
    (c : { c : bsComplex24.Corner // bsComplex24.outgoing c = bsDartE (.horiz e i) }) :
    c = bsHorizCorner e i := by
  rcases c with ⟨c0, hc⟩
  obtain ⟨⟨⟨⟨e', he'⟩, j⟩, k⟩, rfl⟩ := bsCornerEquiv.surjective c0
  apply Subtype.ext
  rcases bsComplex24_outgoing_cases hc with ⟨rfl, hf, heq, rfl⟩ | ⟨rfl, hf, rfl, rfl⟩
  · simp only [bsHorizCorner, hf, Bool.false_eq_true, ↓reduceDIte]
    exact congrArg bsCornerEquiv (Prod.ext (Prod.ext (Subtype.ext heq) rfl) rfl)
  · simp [bsHorizCorner, hf]

/-- The side index of `bsHorizCorner e i` is either `0` (for backward `e`) or `2` (for forward
`e`). -/
theorem bsHorizCorner_side_eq_zero_or_two (e : bsTree.E) (i : ℤ) :
    ((bsHorizCorner e i).1.2.cast rfl : Fin 5) = ⟨0, by decide⟩ ∨
    ((bsHorizCorner e i).1.2.cast rfl : Fin 5) = ⟨2, by decide⟩ := by
  dsimp [bsHorizCorner]; split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]

/-- Equivalence between `Bool` (via $\delta$) and corners at a forward vertical dart
`BSDart.vert v i true`. -/
@[expose] def bsVertTrueCornerEquiv (v : bsTree.V) (i : ℤ) :
    Bool ≃ { c : bsComplex24.Corner // bsComplex24.outgoing c = bsDartE (.vert v i true) } where
  toFun δ :=
    let e := (bsTreeOutEquiv v).symm δ
    ⟨bsCornerEquiv ((⟨e.1, e.2.2⟩, i), ⟨1, by decide⟩), by
      rw [bsComplex24_outgoing_eval]; exact congrArg (fun x ↦ bsDartE (.vert x i true)) e.2.1⟩
  invFun c := bsTreeDelta c.1.1.1.1
  left_inv δ := bsTreeOutEquiv_symm_delta v δ
  right_inv := by
    rintro ⟨c0, hc⟩
    obtain ⟨⟨⟨⟨e, he⟩, j⟩, k⟩, rfl⟩ := bsCornerEquiv.surjective c0
    obtain ⟨rfl, hv, rfl⟩ := bsComplex24_outgoing_cases hc
    have heq : ((bsTreeOutEquiv v).symm (bsTreeDelta e)).1 = e :=
      congrArg Subtype.val ((bsTreeOutEquiv v).symm_apply_apply ⟨e, hv, he⟩)
    exact Subtype.ext (congrArg bsCornerEquiv (Prod.ext (Prod.ext (Subtype.ext heq) rfl) rfl))

/-- Forward corner parametrization map at a backward vertical dart `BSDart.vert v i false`. -/
@[expose] def bsVertFalseCornerToFun (v : bsTree.V) (i : ℤ) (p : Bool × Bool) :
    { c : bsComplex24.Corner // bsComplex24.outgoing c = bsDartE (.vert v i false) } :=
  if p.1 then
    let er := (bsTreeInEquiv v).symm (intMod2Bool i, p.2)
    have hrf : bsTreeIsForward (bsTree.rev er.1) = true := by
      rw [bsTreeIsForward_rev, er.2.2]; rfl
    ⟨bsCornerEquiv ((⟨bsTree.rev er.1, hrf⟩, i / 2), ⟨4, by decide⟩), by
      rw [bsComplex24_outgoing_eval]
      exact congrArg₂ (fun x y ↦ bsDartE (.vert x y false))
        ((bsTree.tgt_rev er.1).trans er.2.1)
        ((congrArg (fun b ↦ 2 * (i / 2) + boolToInt b)
          ((bsTreeGamma_rev er.1).trans (bsTreeInEquiv_symm_gamma v (intMod2Bool i) p.2))).trans
          (two_mul_ediv_add_intMod2Bool i))⟩
  else
    let er := (bsTreeInEquiv v).symm (intMod2Bool (i - 1), p.2)
    have hrf : bsTreeIsForward (bsTree.rev er.1) = true := by
      rw [bsTreeIsForward_rev, er.2.2]; rfl
    ⟨bsCornerEquiv ((⟨bsTree.rev er.1, hrf⟩, (i - 1) / 2), ⟨3, by decide⟩), by
      have hdiv := two_mul_ediv_add_intMod2Bool (i - 1)
      have hγ : boolToInt (bsTreeGamma (bsTree.rev er.1)) = boolToInt (intMod2Bool (i - 1)) :=
        congrArg boolToInt
          ((bsTreeGamma_rev er.1).trans (bsTreeInEquiv_symm_gamma v (intMod2Bool (i - 1)) p.2))
      rw [bsComplex24_outgoing_eval]
      refine congrArg₂ (fun x y ↦ bsDartE (.vert x y false))
        ((bsTree.tgt_rev er.1).trans er.2.1) ?_
      change 2 * ((i - 1) / 2) + 1 + boolToInt (bsTreeGamma (bsTree.rev er.1)) = i
      omega⟩

@[simp] theorem bsVertFalseCornerToFun_true (v : bsTree.V) (i : ℤ) (δ : Bool) :
    (bsVertFalseCornerToFun v i (true, δ)).1.2.1 = 4 := rfl

@[simp] theorem bsVertFalseCornerToFun_false (v : bsTree.V) (i : ℤ) (δ : Bool) :
    (bsVertFalseCornerToFun v i (false, δ)).1.2.1 = 3 := rfl

/-- Equivalence between `Bool × Bool` (side `4` vs `3`, and $\delta$) and corners at a backward
vertical dart `BSDart.vert v i false`. -/
@[expose] def bsVertFalseCornerEquiv (v : bsTree.V) (i : ℤ) :
    (Bool × Bool) ≃
      { c : bsComplex24.Corner // bsComplex24.outgoing c = bsDartE (.vert v i false) } where
  toFun := bsVertFalseCornerToFun v i
  invFun c := (decide (c.1.2.1 = 4), bsTreeDelta c.1.1.1.1)
  left_inv := fun ⟨b, δ⟩ ↦ by
    cases b
    · refine Prod.ext rfl ?_
      change bsTreeDelta (bsTree.rev ((bsTreeInEquiv v).symm (intMod2Bool (i - 1), δ)).1) = δ
      rw [bsTreeDelta_rev, bsTreeInEquiv_symm_delta]
    · refine Prod.ext rfl ?_
      change bsTreeDelta (bsTree.rev ((bsTreeInEquiv v).symm (intMod2Bool i, δ)).1) = δ
      rw [bsTreeDelta_rev, bsTreeInEquiv_symm_delta]
  right_inv := by
    rintro ⟨c0, hc⟩; apply Subtype.ext
    obtain ⟨⟨⟨⟨e, he⟩, j⟩, k⟩, rfl⟩ := bsCornerEquiv.surjective c0
    rcases bsComplex24_outgoing_cases hc with ⟨rfl, hv, hi⟩ | ⟨rfl, hv, hi⟩
    · dsimp at hv hi
      have hi' : 2 * j + boolToInt (bsTreeGamma e) = i - 1 := by omega
      obtain ⟨hq, hγ⟩ := int_eq_of_two_mul_add_bool
        ((two_mul_ediv_add_intMod2Bool (i - 1)).trans hi'.symm)
      have her : ((bsTreeInEquiv v).symm (intMod2Bool (i - 1), bsTreeDelta e)).1 =
          bsTree.rev e := by
        rw [hγ, ← bsTreeGamma_rev e, ← bsTreeDelta_rev e]
        exact congrArg Subtype.val ((bsTreeInEquiv v).symm_apply_apply ⟨bsTree.rev e,
          (bsTree.src_rev e).trans hv, by rw [bsTreeIsForward_rev, he]; rfl⟩)
      have hrev_eq :
          bsTree.rev ((bsTreeInEquiv v).symm (intMod2Bool (i - 1), bsTreeDelta e)).1 = e :=
        (congrArg bsTree.rev her).trans (bsTree.rev_rev e)
      exact congrArg bsCornerEquiv (Prod.ext (Prod.ext (Subtype.ext hrev_eq) hq) rfl)
    · dsimp at hv hi
      obtain ⟨hq, hγ⟩ := int_eq_of_two_mul_add_bool
        ((two_mul_ediv_add_intMod2Bool i).trans hi.symm)
      have her : ((bsTreeInEquiv v).symm (intMod2Bool i, bsTreeDelta e)).1 = bsTree.rev e := by
        rw [hγ, ← bsTreeGamma_rev e, ← bsTreeDelta_rev e]
        exact congrArg Subtype.val ((bsTreeInEquiv v).symm_apply_apply ⟨bsTree.rev e,
          (bsTree.src_rev e).trans hv, by rw [bsTreeIsForward_rev, he]; rfl⟩)
      have hrev_eq :
          bsTree.rev ((bsTreeInEquiv v).symm (intMod2Bool i, bsTreeDelta e)).1 = e :=
        (congrArg bsTree.rev her).trans (bsTree.rev_rev e)
      exact congrArg bsCornerEquiv (Prod.ext (Prod.ext (Subtype.ext hrev_eq) hq) rfl)

end Papers.arxiv_2407_06680
