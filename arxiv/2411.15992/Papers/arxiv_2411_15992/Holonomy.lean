module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Yu. Lerner, "The Heawood approach to
   Tait colorings and defining vertex sets", arXiv:2411.15992, https://arxiv.org/abs/2411.15992v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15992.Defs

/-!
# Closed-Walk Holonomy and Tait Reconstruction from Heawood Vectors

This module develops closed-walk holonomy for `ZMod 3` vertex spins on finite
`2`-vertex-connected cubic planar maps `(G, R)`, proving that every Heawood vector has trivial
holonomy around all closed sequential walks (via `IsPlanarMap.generatesClosedWalks_faces`) and
integrating any Heawood vector into an explicit Tait coloring of `G`.

## Main declarations

- `Papers.arxiv_2411_15992.dartTurn`: cyclic `ZMod 3` turn increment between consecutive darts.
- `Papers.arxiv_2411_15992.dartPathHolonomy`: holonomy along an open list of darts.
- `Papers.arxiv_2411_15992.heawoodToTait`: explicit Tait coloring reconstructed from a
  `HeawoodVector R` relative to a base dart.
- `Papers.arxiv_2411_15992.heawoodToTait_dartColor`: evaluation of the reconstructed edge
  coloring on any dart.
- `Papers.arxiv_2411_15992.heawood_colDart_step`: color increment across consecutive outgoing
  darts at any vertex.

## Source correspondence

- Supports Theorem 1 (`th:heawood`, `main.tex`, lines 58–61 and
  Section 2.1, lines 187–204) by constructing a Tait coloring from any Heawood spin vector.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_15992

open Finset Function SimpleGraph

section Holonomy

variable {V : Type*}

private lemma zmod_three_distinct_of_rot_step :
    ∀ x s : ZMod 3, s ≠ 0 →
      x ≠ x + s ∧ x ≠ x + s + s ∧ x + s ≠ x + s + s ∧ x + s + s + s = x := by decide

/-- Angle-turn step at a shared vertex `d₁.fst = d₂.fst` in a cubic graph with spin vector `σ`:
`0` if `d₂ = d₁`, `σ d₁.fst` if `d₂ = R.rot d₁`, and `-σ d₁.fst` otherwise. -/
private noncomputable def vertAngleStep {G : SimpleGraph V} (R : G.RotationScheme)
    (σ : V → ZMod 3) (d₁ d₂ : G.Dart) : ZMod 3 := by
  classical exact if d₂ = d₁ then 0 else if d₂ = R.rot d₁ then σ d₁.fst else -σ d₁.fst

private lemma vertAngleStep_self {G : SimpleGraph V} (R : G.RotationScheme)
    (σ : V → ZMod 3) (d : G.Dart) : vertAngleStep R σ d d = 0 := by
  classical simp [vertAngleStep]

private lemma vertAngleStep_rot [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) (σ : V → ZMod 3) (d : G.Dart) :
    vertAngleStep R σ d (R.rot d) = σ d.fst := by
  classical
  obtain ⟨hne1, _, _, _, _⟩ := outgoingDarts_cubic_orbit hcub R d
  simp [vertAngleStep, hne1.symm]

private lemma vertAngleStep_add [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) (σ : V → ZMod 3)
    {d₁ d₂ d₃ : G.Dart} (h12 : d₁.fst = d₂.fst) (h23 : d₂.fst = d₃.fst) :
    vertAngleStep R σ d₁ d₂ + vertAngleStep R σ d₂ d₃ = vertAngleStep R σ d₁ d₃ := by
  classical
  obtain ⟨hne1, hne2, hne3, hrot3, hout⟩ := outgoingDarts_cubic_orbit hcub R d₁
  have h3 : R.rot (R.rot (R.rot d₁)) = d₁ := by
    simpa [pow_succ', Equiv.Perm.mul_apply] using hrot3
  have hd₂ : d₂ ∈ ({d' : G.Dart | d'.fst = d₁.fst} : Set G.Dart) := h12.symm
  have hd₃ : d₃ ∈ ({d' : G.Dart | d'.fst = d₁.fst} : Set G.Dart) := (h12.trans h23).symm
  rw [hout] at hd₂ hd₃
  have h2neg : ∀ x : ZMod 3, x + x = -x := by decide
  have hneg2 : ∀ x : ZMod 3, -x + -x = x := by decide
  rcases hd₂ with rfl | rfl | rfl <;> rcases hd₃ with rfl | rfl | rfl
  · simp [vertAngleStep]
  · simp [vertAngleStep, hne1.symm]
  · simp [vertAngleStep, hne2.symm, hne3.symm]
  · simp [vertAngleStep, hne1.symm, hne1, hne2, R.fst_rot]
  · simp [vertAngleStep, hne1.symm]
  · simp only [vertAngleStep, hne1.symm, ↓reduceIte, hne3.symm, R.fst_rot, hne2.symm]
    exact h2neg (σ d₁.fst)
  · simp [vertAngleStep, hne2.symm, hne3.symm, hne2, h3, R.fst_rot]
  · simp only [vertAngleStep, hne2.symm, hne3.symm, ↓reduceIte, hne3, h3, R.fst_rot, hne1.symm]
    exact hneg2 (σ d₁.fst)
  · simp [vertAngleStep]

private lemma vertAngleStep_symm [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) (σ : V → ZMod 3)
    {d₁ d₂ : G.Dart} (h12 : d₁.fst = d₂.fst) :
    vertAngleStep R σ d₂ d₁ = -vertAngleStep R σ d₁ d₂ := by
  have h := vertAngleStep_add hcub R σ h12.symm h12
  rw [vertAngleStep_self] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Turn increment between consecutive darts `d₁` and `d₂` sharing a vertex `d₁.snd = d₂.fst`. -/
noncomputable def dartTurn {G : SimpleGraph V} (R : G.RotationScheme)
    (σ : V → ZMod 3) (d₁ d₂ : G.Dart) : ZMod 3 :=
  vertAngleStep R σ d₁.symm d₂

private lemma dartTurn_backtrack {G : SimpleGraph V} (R : G.RotationScheme)
    (σ : V → ZMod 3) (d : G.Dart) : dartTurn R σ d d.symm = 0 :=
  vertAngleStep_self R σ d.symm

private lemma dartTurn_symm [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) (σ : V → ZMod 3)
    {d₁ d₂ : G.Dart} (h : d₁.snd = d₂.fst) :
    dartTurn R σ d₂.symm d₁.symm = -dartTurn R σ d₁ d₂ := by
  unfold dartTurn; rw [Dart.symm_symm]; exact vertAngleStep_symm hcub R σ h

private lemma dartTurn_cancel_spur [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) (σ : V → ZMod 3)
    {d₁ e d₂ : G.Dart} (h1 : d₁.snd = e.fst) (h2 : e.fst = d₂.fst) :
    dartTurn R σ d₁ e + dartTurn R σ e e.symm + dartTurn R σ e.symm d₂ = dartTurn R σ d₁ d₂ := by
  rw [dartTurn_backtrack, add_zero]; unfold dartTurn; rw [Dart.symm_symm]
  exact vertAngleStep_add hcub R σ h1 h2

private lemma dartTurn_facePerm [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) (σ : V → ZMod 3) (d : G.Dart) :
    dartTurn R σ d (R.facePerm d) = σ d.snd := by
  unfold dartTurn; rw [RotationScheme.facePerm_apply]; exact vertAngleStep_rot hcub R σ d.symm

/-- Open dart-path holonomy summing `dartTurn R σ` across adjacent pairs of darts. -/
noncomputable def dartPathHolonomy {G : SimpleGraph V} (R : G.RotationScheme)
    (σ : V → ZMod 3) : List G.Dart → ZMod 3
  | [] => 0
  | [_] => 0
  | d₁ :: d₂ :: rest => dartTurn R σ d₁ d₂ + dartPathHolonomy R σ (d₂ :: rest)

private lemma dartPathHolonomy_append_cons {G : SimpleGraph V} (R : G.RotationScheme)
    (σ : V → ZMod 3) :
    ∀ (D₁ : List G.Dart) (d : G.Dart) (D₂ : List G.Dart),
      dartPathHolonomy R σ (D₁ ++ d :: D₂) =
        dartPathHolonomy R σ (D₁ ++ [d]) + dartPathHolonomy R σ (d :: D₂)
  | [], _, _ => by simp [dartPathHolonomy]
  | [_], _, D₂ => by cases D₂ <;> simp [dartPathHolonomy]
  | a :: b :: rest, d, D₂ => by
    change dartTurn R σ a b + dartPathHolonomy R σ ((b :: rest) ++ d :: D₂) =
      (dartTurn R σ a b + dartPathHolonomy R σ ((b :: rest) ++ [d])) +
        dartPathHolonomy R σ (d :: D₂)
    rw [dartPathHolonomy_append_cons R σ (b :: rest) d D₂, add_assoc]

private lemma dartPathHolonomy_append_snoc {G : SimpleGraph V} (R : G.RotationScheme)
    (σ : V → ZMod 3) :
    ∀ (D : List G.Dart) (a b : G.Dart),
      dartPathHolonomy R σ (D ++ [a, b]) =
        dartPathHolonomy R σ (D ++ [a]) + dartTurn R σ a b
  | [], a, b => by simp [dartPathHolonomy]
  | [x], a, b => by simp [dartPathHolonomy]
  | x :: y :: rest, a, b => by
    change dartTurn R σ x y + dartPathHolonomy R σ ((y :: rest) ++ [a, b]) =
      (dartTurn R σ x y + dartPathHolonomy R σ ((y :: rest) ++ [a])) + dartTurn R σ a b
    rw [dartPathHolonomy_append_snoc R σ (y :: rest) a b, add_assoc]

/-- Cyclic holonomy of a closed dart list `D`. -/
private noncomputable def dartCycleHolonomy {G : SimpleGraph V} (R : G.RotationScheme)
    (σ : V → ZMod 3) : List G.Dart → ZMod 3
  | [] => 0
  | d :: rest => dartPathHolonomy R σ (d :: rest ++ [d])

private lemma dartCycleHolonomy_rotate {G : SimpleGraph V} (R : G.RotationScheme)
    (σ : V → ZMod 3) (D : List G.Dart) :
    dartCycleHolonomy R σ (rotateSeqWalk D) = dartCycleHolonomy R σ D := by
  rcases D with _ | ⟨d, _ | ⟨d', rest⟩⟩
  · rfl
  · rw [rotateSeqWalk_cons]; simp [dartCycleHolonomy, dartPathHolonomy]
  · change dartPathHolonomy R σ ((d' :: rest ++ [d]) ++ [d']) =
      dartPathHolonomy R σ (d :: d' :: rest ++ [d])
    have h1 : (d' :: rest ++ [d]) ++ [d'] = (d' :: rest) ++ d :: [d'] := by simp
    have h2 : d :: d' :: rest ++ [d] = [d] ++ d' :: (rest ++ [d]) := by simp
    rw [h1, dartPathHolonomy_append_cons R σ (d' :: rest) d [d'],
      h2, dartPathHolonomy_append_cons R σ [d] d' (rest ++ [d])]
    have h1' : (d' :: rest) ++ [d] = d' :: (rest ++ [d]) := rfl
    have h2' : [d] ++ [d'] = [d, d'] := rfl
    rw [h1', h2']
    simp only [dartPathHolonomy, add_zero]; abel

private lemma dartCycleHolonomy_append_comm {G : SimpleGraph V} (R : G.RotationScheme)
    (σ : V → ZMod 3) (D₁ D₂ : List G.Dart) :
    dartCycleHolonomy R σ (D₂ ++ D₁) = dartCycleHolonomy R σ (D₁ ++ D₂) := by
  rw [← rotateSeqWalk_iterate_append D₁ D₂]
  have hiter : ∀ k : ℕ,
      dartCycleHolonomy R σ ((rotateSeqWalk^[k]) (D₁ ++ D₂)) = dartCycleHolonomy R σ (D₁ ++ D₂) :=
    fun k ↦ by induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', dartCycleHolonomy_rotate, ih]
  exact hiter D₁.length

private lemma dartPathHolonomy_reverse_symm [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) (σ : V → ZMod 3) :
    ∀ {D : List G.Dart}, D.IsChain (fun d₁ d₂ : G.Dart ↦ d₁.snd = d₂.fst) →
      dartPathHolonomy R σ (D.map Dart.symm).reverse = -dartPathHolonomy R σ D
  | [], _ => by simp [dartPathHolonomy]
  | [_], _ => by simp [dartPathHolonomy]
  | d₁ :: d₂ :: rest, hc => by
    obtain ⟨h12, hrest⟩ := List.isChain_cons_cons.mp hc
    have hrev : ((d₁ :: d₂ :: rest).map Dart.symm).reverse =
        (rest.map Dart.symm).reverse ++ [d₂.symm, d₁.symm] := by
      simp [List.reverse_cons, List.append_assoc]
    have hsub : ((d₂ :: rest).map Dart.symm).reverse =
        (rest.map Dart.symm).reverse ++ [d₂.symm] := by simp
    rw [hrev, dartPathHolonomy_append_snoc, ← hsub, dartPathHolonomy_reverse_symm hcub R σ hrest]
    simp only [dartPathHolonomy, dartTurn_symm hcub R σ h12]; abel

private def IsDartCycle {G : SimpleGraph V} : List G.Dart → Prop
  | [] => True
  | d :: rest => ((d :: rest) ++ [d]).IsChain (fun a b : G.Dart ↦ a.snd = b.fst)

private lemma isDartCycle_rotate {G : SimpleGraph V} {D : List G.Dart} (h : IsDartCycle D) :
    IsDartCycle (rotateSeqWalk D) := by
  rcases D with _ | ⟨d, _ | ⟨d', rest⟩⟩
  · trivial
  · exact h
  · change ((d' :: (rest ++ [d])) ++ [d']).IsChain (fun a b : G.Dart ↦ a.snd = b.fst)
    dsimp only [IsDartCycle] at h
    obtain ⟨hdd', htail⟩ := List.isChain_cons_cons.mp h
    have htail' : ((d' :: rest) ++ [d]).IsChain (fun a b : G.Dart ↦ a.snd = b.fst) := htail
    obtain ⟨hc_mid, _, hlast⟩ := List.isChain_append.mp htail'
    have h1 : ((d' :: rest) ++ [d]).IsChain (fun a b : G.Dart ↦ a.snd = b.fst) :=
      List.isChain_append.mpr ⟨hc_mid, List.isChain_singleton d, hlast⟩
    have h2 : (d' :: (rest ++ [d]) ++ [d']) = ((d' :: rest) ++ [d]) ++ [d'] := by simp
    rw [h2]
    refine List.isChain_append.mpr ⟨h1, List.isChain_singleton d', fun x hx y hy ↦ ?_⟩
    have hx' : x = d := by
      change x ∈ ((d' :: rest) ++ [d]).getLast? at hx
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hx
      simpa using hx.symm
    have hy' : d' = y := by simpa using hy
    subst hx' hy'; exact hdd'

private lemma isDartCycle_append_comm {G : SimpleGraph V} {D₁ D₂ : List G.Dart}
    (h : IsDartCycle (D₁ ++ D₂)) : IsDartCycle (D₂ ++ D₁) := by
  rw [← rotateSeqWalk_iterate_append D₁ D₂]
  have hiter : ∀ k : ℕ, IsDartCycle ((rotateSeqWalk^[k]) (D₁ ++ D₂)) := fun k ↦ by
    induction k with
    | zero => exact h
    | succ k ih => rw [Function.iterate_succ_apply']; exact isDartCycle_rotate ih
  exact hiter D₁.length

private lemma dartCycleHolonomy_reverse_symm [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) (σ : V → ZMod 3)
    {D : List G.Dart} (h : IsDartCycle D) :
    dartCycleHolonomy R σ (D.map Dart.symm).reverse = -dartCycleHolonomy R σ D := by
  cases D with
  | nil => simp [dartCycleHolonomy]
  | cons d rest =>
    have hchain : ((d :: rest) ++ [d]).IsChain (fun a b : G.Dart ↦ a.snd = b.fst) := h
    have hrev : ((d :: rest).map Dart.symm).reverse =
        (rest.map Dart.symm).reverse ++ [d.symm] := by simp
    rw [hrev, dartCycleHolonomy_append_comm]
    change dartPathHolonomy R σ (d.symm :: (rest.map Dart.symm).reverse ++ [d.symm]) =
      -dartPathHolonomy R σ ((d :: rest) ++ [d])
    have heq : (d.symm :: (rest.map Dart.symm).reverse ++ [d.symm]) =
        (((d :: rest) ++ [d]).map Dart.symm).reverse := by simp
    rw [heq]; exact dartPathHolonomy_reverse_symm hcub R σ hchain

private lemma dartCycleHolonomy_del_spur [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) (σ : V → ZMod 3)
    (D₁ D₂ : List G.Dart) (e : G.Dart) (h : IsDartCycle (D₁ ++ [e, e.symm] ++ D₂)) :
    dartCycleHolonomy R σ (D₁ ++ [e, e.symm] ++ D₂) = dartCycleHolonomy R σ (D₁ ++ D₂) := by
  have hrot1 : dartCycleHolonomy R σ (D₁ ++ [e, e.symm] ++ D₂) =
      dartCycleHolonomy R σ ([e, e.symm] ++ (D₂ ++ D₁)) := by
    rw [List.append_assoc D₁ [e, e.symm] D₂,
      dartCycleHolonomy_append_comm R σ ([e, e.symm] ++ D₂) D₁, List.append_assoc]
  have hrot2 : dartCycleHolonomy R σ (D₁ ++ D₂) = dartCycleHolonomy R σ (D₂ ++ D₁) :=
    (dartCycleHolonomy_append_comm R σ D₁ D₂).symm
  rw [hrot1, hrot2]
  have hcyc : IsDartCycle (e :: e.symm :: (D₂ ++ D₁)) := by
    have h1 : D₁ ++ [e, e.symm] ++ D₂ = D₁ ++ ([e, e.symm] ++ D₂) := List.append_assoc _ _ _
    rw [h1] at h; simpa [List.append_assoc] using isDartCycle_append_comm h
  cases hM : D₂ ++ D₁ with
  | nil =>
    change dartPathHolonomy R σ [e, e.symm, e] = 0
    simp only [dartPathHolonomy, dartTurn_backtrack, zero_add, add_zero]
    rw [← Dart.symm_symm e]; exact dartTurn_backtrack R σ e.symm
  | cons a rest =>
    rw [hM] at hcyc
    dsimp only [IsDartCycle] at hcyc
    obtain ⟨_, h2⟩ := List.isChain_cons_cons.mp hcyc
    obtain ⟨hes_a, hrest⟩ := List.isChain_cons_cons.mp h2
    have hrest' : ((a :: rest) ++ [e]).IsChain (fun a b : G.Dart ↦ a.snd = b.fst) := hrest
    obtain ⟨_, _, hle⟩ := List.isChain_append.mp hrest'
    have hlast_e : ((a :: rest).getLast (List.cons_ne_nil a rest)).snd = e.fst :=
      hle _ (List.getLast?_eq_some_getLast (List.cons_ne_nil a rest)) e (by simp)
    cases hrev : (a :: rest).reverse with
    | nil => exact (List.reverse_ne_nil_iff.mpr (List.cons_ne_nil a rest) hrev).elim
    | cons b bs =>
      have har_eq : a :: rest = bs.reverse ++ [b] := by
        simpa using congrArg List.reverse hrev
      have hb_last : (a :: rest).getLast (List.cons_ne_nil a rest) = b := by simp [har_eq]
      rw [hb_last] at hlast_e
      have hLHS : dartCycleHolonomy R σ ([e, e.symm] ++ (a :: rest)) =
          dartTurn R σ e e.symm + dartTurn R σ e.symm a +
            dartPathHolonomy R σ ((a :: rest) ++ [e]) := by
        simp [dartCycleHolonomy, dartPathHolonomy, add_assoc]
      have hsp1 : (a :: rest) ++ [e] = bs.reverse ++ b :: [e] := by simp [har_eq]
      have hsp2 : (a :: rest) ++ [a] = bs.reverse ++ b :: [a] := by simp [har_eq]
      rw [hLHS, hsp1, dartPathHolonomy_append_cons R σ bs.reverse b [e]]
      change _ = dartPathHolonomy R σ ((a :: rest) ++ [a])
      rw [hsp2, dartPathHolonomy_append_cons R σ bs.reverse b [a]]
      simp only [dartPathHolonomy, add_zero]
      have hcancel := dartTurn_cancel_spur hcub R σ hlast_e hes_a
      linear_combination hcancel

private lemma dartCycleHolonomy_append_of_fst_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) (σ : V → ZMod 3)
    {D₁ D₂ : List G.Dart} (h₁ : IsDartCycle D₁) (h₂ : IsDartCycle D₂)
    (hbase : ∀ (d₁ d₂ : G.Dart) (hr₁ : D₁ ≠ []) (hr₂ : D₂ ≠ []),
      d₁ = D₁.head hr₁ → d₂ = D₂.head hr₂ → d₁.fst = d₂.fst) :
    dartCycleHolonomy R σ (D₁ ++ D₂) = dartCycleHolonomy R σ D₁ + dartCycleHolonomy R σ D₂ := by
  cases D₁ with
  | nil => simp [dartCycleHolonomy]
  | cons a₁ r₁ =>
    cases D₂ with
    | nil => simp [dartCycleHolonomy]
    | cons a₂ r₂ =>
      have ha12 : a₁.fst = a₂.fst := hbase a₁ a₂ (by simp) (by simp) rfl rfl
      dsimp only [IsDartCycle] at h₁ h₂
      obtain ⟨_, _, hl₁⟩ := List.isChain_append.mp h₁
      obtain ⟨_, _, hl₂⟩ := List.isChain_append.mp h₂
      have hb₁_snd : ((a₁ :: r₁).getLast (List.cons_ne_nil a₁ r₁)).snd = a₁.fst :=
        hl₁ _ (List.getLast?_eq_some_getLast (List.cons_ne_nil a₁ r₁)) a₁ (by simp)
      have hb₂_snd : ((a₂ :: r₂).getLast (List.cons_ne_nil a₂ r₂)).snd = a₂.fst :=
        hl₂ _ (List.getLast?_eq_some_getLast (List.cons_ne_nil a₂ r₂)) a₂ (by simp)
      cases hrev1 : (a₁ :: r₁).reverse with
      | nil => exact (List.reverse_ne_nil_iff.mpr (List.cons_ne_nil a₁ r₁) hrev1).elim
      | cons b₁ bs₁ =>
        cases hrev2 : (a₂ :: r₂).reverse with
        | nil => exact (List.reverse_ne_nil_iff.mpr (List.cons_ne_nil a₂ r₂) hrev2).elim
        | cons b₂ bs₂ =>
          have hD₁_eq : a₁ :: r₁ = bs₁.reverse ++ [b₁] := by
            simpa using congrArg List.reverse hrev1
          have hD₂_eq : a₂ :: r₂ = bs₂.reverse ++ [b₂] := by
            simpa using congrArg List.reverse hrev2
          have hb₁_eq : (a₁ :: r₁).getLast (List.cons_ne_nil a₁ r₁) = b₁ := by simp [hD₁_eq]
          have hb₂_eq : (a₂ :: r₂).getLast (List.cons_ne_nil a₂ r₂) = b₂ := by simp [hD₂_eq]
          rw [hb₁_eq] at hb₁_snd; rw [hb₂_eq] at hb₂_snd
          change dartPathHolonomy R σ ((a₁ :: r₁) ++ (a₂ :: r₂) ++ [a₁]) =
            dartPathHolonomy R σ ((a₁ :: r₁) ++ [a₁]) +
              dartPathHolonomy R σ ((a₂ :: r₂) ++ [a₂])
          have hcomb : (a₁ :: r₁) ++ (a₂ :: r₂) ++ [a₁] =
              bs₁.reverse ++ b₁ :: (a₂ :: r₂ ++ [a₁]) := by simp [hD₁_eq]
          have hcomb2 : a₂ :: r₂ ++ [a₁] = bs₂.reverse ++ b₂ :: [a₁] := by
            simpa [List.append_assoc] using congrArg (· ++ [a₁]) hD₂_eq
          have hleft : (a₁ :: r₁) ++ [a₁] = bs₁.reverse ++ b₁ :: [a₁] := by simp [hD₁_eq]
          have hright : (a₂ :: r₂) ++ [a₂] = bs₂.reverse ++ b₂ :: [a₂] := by simp [hD₂_eq]
          rw [hcomb, dartPathHolonomy_append_cons R σ bs₁.reverse b₁ (a₂ :: r₂ ++ [a₁])]
          have hhead2 : dartPathHolonomy R σ (b₁ :: (a₂ :: r₂ ++ [a₁])) =
              dartTurn R σ b₁ a₂ + dartPathHolonomy R σ (a₂ :: r₂ ++ [a₁]) := rfl
          rw [hhead2, hcomb2, dartPathHolonomy_append_cons R σ bs₂.reverse b₂ [a₁],
            hleft, dartPathHolonomy_append_cons R σ bs₁.reverse b₁ [a₁],
            hright, dartPathHolonomy_append_cons R σ bs₂.reverse b₂ [a₂]]
          simp only [dartPathHolonomy, add_zero]
          unfold dartTurn
          have hv1 : vertAngleStep R σ b₁.symm a₂ =
              vertAngleStep R σ b₁.symm a₁ + vertAngleStep R σ a₁ a₂ :=
            (vertAngleStep_add hcub R σ hb₁_snd ha12).symm
          have hv2 : vertAngleStep R σ b₂.symm a₁ =
              vertAngleStep R σ b₂.symm a₂ + vertAngleStep R σ a₂ a₁ :=
            (vertAngleStep_add hcub R σ hb₂_snd ha12.symm).symm
          have hanti : vertAngleStep R σ a₁ a₂ + vertAngleStep R σ a₂ a₁ = 0 := by
            rw [vertAngleStep_add hcub R σ ha12 ha12.symm, vertAngleStep_self]
          rw [hv1, hv2]; linear_combination hanti

/-! ### 1. Closed-Walk Dart Extraction and Holonomy Vanishing -/

private noncomputable def stepToDart (G : SimpleGraph V) (u v : V) : List G.Dart := by
  classical exact if h : G.Adj u v then [⟨(u, v), h⟩] else []

@[simp] private lemma stepToDart_self (G : SimpleGraph V) (u : V) :
    stepToDart G u u = [] := by classical simp [stepToDart]

private lemma stepToDart_of_adj {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    stepToDart G u v = [⟨(u, v), h⟩] := by classical simp [stepToDart, h]

private lemma stepToDart_symm (G : SimpleGraph V) (u v : V) :
    ((stepToDart G u v).map Dart.symm).reverse = stepToDart G v u := by
  classical
  by_cases h : G.Adj u v
  · have h' : G.Adj v u := h.symm; simp [stepToDart, h, h']
  · have h' : ¬ G.Adj v u := fun hvu ↦ h hvu.symm; simp [stepToDart, h, h']

private noncomputable def openWalkDarts (G : SimpleGraph V) : List V → List G.Dart
  | [] => []
  | [_] => []
  | u :: v :: rest => stepToDart G u v ++ openWalkDarts G (v :: rest)

private lemma openWalkDarts_append_cons (G : SimpleGraph V) :
    ∀ (A : List V) (v : V) (B : List V),
      openWalkDarts G (A ++ v :: B) = openWalkDarts G (A ++ [v]) ++ openWalkDarts G (v :: B)
  | [], _, _ => by simp [openWalkDarts]
  | [_], _, _ => by simp [openWalkDarts]
  | a :: b :: rest, v, B => by
    change stepToDart G a b ++ openWalkDarts G ((b :: rest) ++ v :: B) =
      (stepToDart G a b ++ openWalkDarts G ((b :: rest) ++ [v])) ++ openWalkDarts G (v :: B)
    rw [openWalkDarts_append_cons G (b :: rest) v B, List.append_assoc]

private lemma openWalkDarts_reverse (G : SimpleGraph V) :
    ∀ L : List V, openWalkDarts G L.reverse = ((openWalkDarts G L).map Dart.symm).reverse
  | [] => by simp [openWalkDarts]
  | [_] => by simp [openWalkDarts]
  | u :: v :: rest => by
    have hrev : (u :: v :: rest).reverse = rest.reverse ++ [v, u] := by
      simp [List.reverse_cons, List.append_assoc]
    have hv_rev : (v :: rest).reverse = rest.reverse ++ [v] := List.reverse_cons
    rw [hrev, openWalkDarts_append_cons G rest.reverse v [u], ← hv_rev,
      openWalkDarts_reverse G (v :: rest)]
    simp [openWalkDarts, stepToDart_symm G u v]

private lemma openWalkDarts_rep (G : SimpleGraph V) (A : List V) (v : V) (B : List V) :
    openWalkDarts G (A ++ [v, v] ++ B) = openWalkDarts G (A ++ [v] ++ B) := by
  have h1 : A ++ [v, v] ++ B = A ++ v :: (v :: B) := by simp
  have h2 : A ++ [v] ++ B = A ++ v :: B := by simp
  rw [h1, h2, openWalkDarts_append_cons G A v (v :: B), openWalkDarts_append_cons G A v B]
  simp [openWalkDarts]

private noncomputable def closedWalkDarts (G : SimpleGraph V) : List V → List G.Dart
  | [] => []
  | v :: rest => openWalkDarts G ((v :: rest) ++ [v])

private lemma closedWalkDarts_singleton (G : SimpleGraph V) (v : V) :
    closedWalkDarts G [v] = [] := by simp [closedWalkDarts, openWalkDarts]

private lemma closedWalkDarts_rotate (G : SimpleGraph V) (L : List V) :
    ∃ D₁ D₂ : List G.Dart, closedWalkDarts G L = D₁ ++ D₂ ∧
      closedWalkDarts G (rotateSeqWalk L) = D₂ ++ D₁ := by
  rcases L with _ | ⟨u, _ | ⟨v, rest⟩⟩
  · exact ⟨[], [], rfl, rfl⟩
  · refine ⟨[], [], closedWalkDarts_singleton G u, ?_⟩
    rw [rotateSeqWalk_cons]; simp [closedWalkDarts_singleton]
  · refine ⟨stepToDart G u v, openWalkDarts G (v :: rest ++ [u]), rfl, ?_⟩
    simp only [rotateSeqWalk_cons]
    change openWalkDarts G (v :: (rest ++ [u]) ++ [v]) =
      openWalkDarts G (v :: rest ++ [u]) ++ stepToDart G u v
    have h1 : v :: (rest ++ [u]) ++ [v] = (v :: rest) ++ u :: [v] := by simp
    have h2 : v :: rest ++ [u] = (v :: rest) ++ [u] := by simp
    rw [h1, h2, openWalkDarts_append_cons G (v :: rest) u [v]]; simp [openWalkDarts]

private lemma closedWalkDarts_reverse (G : SimpleGraph V) (L : List V) :
    ∃ D₁ D₂ : List G.Dart,
      ((closedWalkDarts G L).map Dart.symm).reverse = D₁ ++ D₂ ∧
      closedWalkDarts G L.reverse = D₂ ++ D₁ := by
  cases L with
  | nil => exact ⟨[], [], rfl, rfl⟩
  | cons v rest =>
    cases hrev : rest.reverse with
    | nil =>
      have hr0 : rest = [] := by simpa using congrArg List.reverse hrev
      subst hr0; exact ⟨[], [], by simp [closedWalkDarts, openWalkDarts],
        by simp [closedWalkDarts, openWalkDarts]⟩
    | cons w ws =>
      have hrest : rest = ws.reverse ++ [w] := by simpa using congrArg List.reverse hrev
      have hLrev : (v :: rest).reverse = w :: (ws ++ [v]) := by simp [hrest]
      rw [hLrev]
      have h1 : ((closedWalkDarts G (v :: rest)).map Dart.symm).reverse =
          openWalkDarts G ((v :: rest ++ [v]).reverse) := (openWalkDarts_reverse G _).symm
      have h2 : (v :: rest ++ [v]).reverse = v :: w :: (ws ++ [v]) := by
        simp [hrest, List.append_assoc]
      rw [h1, h2]
      refine ⟨stepToDart G v w, openWalkDarts G (w :: (ws ++ [v])), rfl, ?_⟩
      change openWalkDarts G ((w :: (ws ++ [v])) ++ [w]) =
        openWalkDarts G (w :: (ws ++ [v])) ++ stepToDart G v w
      have h3 : (w :: (ws ++ [v])) ++ [w] = (w :: ws) ++ v :: [w] := by simp
      have h4 : w :: (ws ++ [v]) = (w :: ws) ++ [v] := by simp
      rw [h3, h4, openWalkDarts_append_cons G (w :: ws) v [w]]; simp [openWalkDarts]

private lemma closedWalkDarts_rep (G : SimpleGraph V) (A : List V) (v : V) (B : List V) :
    ∃ D₁ D₂ : List G.Dart,
      closedWalkDarts G (A ++ [v, v] ++ B) = D₁ ++ D₂ ∧
      closedWalkDarts G (A ++ [v] ++ B) = D₂ ++ D₁ := by
  cases A with
  | nil =>
    refine ⟨[], closedWalkDarts G ([v] ++ B), ?_, by simp⟩
    change openWalkDarts G (v :: v :: (B ++ [v])) = [] ++ openWalkDarts G (v :: (B ++ [v]))
    have h1 : v :: v :: (B ++ [v]) = [] ++ [v, v] ++ (B ++ [v]) := by simp
    have h2 : v :: (B ++ [v]) = [] ++ [v] ++ (B ++ [v]) := by simp
    rw [h1, h2, openWalkDarts_rep G [] v (B ++ [v])]
    change openWalkDarts G (v :: (B ++ [v])) = openWalkDarts G (v :: (B ++ [v]))
    rfl
  | cons a as =>
    refine ⟨[], closedWalkDarts G ((a :: as) ++ [v] ++ B), ?_, by simp⟩
    change openWalkDarts G ((a :: (as ++ [v, v] ++ B)) ++ [a]) =
      openWalkDarts G ((a :: (as ++ [v] ++ B)) ++ [a])
    have h1 : (a :: (as ++ [v, v] ++ B)) ++ [a] = (a :: as) ++ [v, v] ++ (B ++ [a]) := by simp
    have h2 : (a :: (as ++ [v] ++ B)) ++ [a] = (a :: as) ++ [v] ++ (B ++ [a]) := by simp
    rw [h1, h2, openWalkDarts_rep G (a :: as) v (B ++ [a])]

private lemma closedWalkDarts_spur (G : SimpleGraph V) (A B : List V) {v w : V}
    (hvw : G.Adj v w) :
    ∃ D₁ D₂ : List G.Dart,
      closedWalkDarts G (A ++ [v, w, v] ++ B) =
        D₁ ++ [⟨(v, w), hvw⟩, (⟨(v, w), hvw⟩ : G.Dart).symm] ++ D₂ ∧
      closedWalkDarts G (A ++ [v, v] ++ B) = D₁ ++ D₂ := by
  let e : G.Dart := ⟨(v, w), hvw⟩
  cases A with
  | nil =>
    refine ⟨[], openWalkDarts G (v :: (B ++ [v])), ?_, ?_⟩
    · simp only [List.nil_append, closedWalkDarts, List.cons_append]
      change stepToDart G v w ++ (stepToDart G w v ++ openWalkDarts G (v :: (B ++ [v]))) =
        [e, e.symm] ++ openWalkDarts G (v :: (B ++ [v]))
      rw [stepToDart_of_adj hvw, stepToDart_of_adj hvw.symm]; rfl
    · simp only [List.nil_append, closedWalkDarts, List.cons_append]
      change stepToDart G v v ++ openWalkDarts G (v :: (B ++ [v])) =
        openWalkDarts G (v :: (B ++ [v]))
      simp [stepToDart_self]
  | cons a as =>
    refine ⟨openWalkDarts G ((a :: as) ++ [v]), openWalkDarts G (v :: (B ++ [a])), ?_, ?_⟩
    · change openWalkDarts G ((a :: (as ++ [v, w, v] ++ B)) ++ [a]) = _
      have h1 : (a :: (as ++ [v, w, v] ++ B)) ++ [a] =
          (a :: as) ++ v :: (w :: v :: (B ++ [a])) := by simp
      rw [h1, openWalkDarts_append_cons G (a :: as) v (w :: v :: (B ++ [a]))]
      change openWalkDarts G ((a :: as) ++ [v]) ++
          (stepToDart G v w ++ (stepToDart G w v ++ openWalkDarts G (v :: (B ++ [a])))) = _
      rw [stepToDart_of_adj hvw, stepToDart_of_adj hvw.symm]; simp [List.append_assoc]
    · change openWalkDarts G ((a :: (as ++ [v, v] ++ B)) ++ [a]) = _
      have h1 : (a :: (as ++ [v, v] ++ B)) ++ [a] = (a :: as) ++ v :: (v :: (B ++ [a])) := by simp
      rw [h1, openWalkDarts_append_cons G (a :: as) v (v :: (B ++ [a]))]
      change openWalkDarts G ((a :: as) ++ [v]) ++
          (stepToDart G v v ++ openWalkDarts G (v :: (B ++ [a]))) = _
      simp [stepToDart_self]

private lemma openWalkDarts_isChain_and_ends {G : SimpleGraph V} :
    ∀ {L : List V} (hL : L ≠ []), L.IsChain G.WalkStep →
      (openWalkDarts G L).IsChain (fun a b : G.Dart ↦ a.snd = b.fst) ∧
      (∀ d : G.Dart, d ∈ (openWalkDarts G L).head? → d.fst = L.head hL) ∧
      (∀ d : G.Dart, d ∈ (openWalkDarts G L).getLast? → d.snd = L.getLast hL) ∧
      (openWalkDarts G L = [] → L.head hL = L.getLast hL)
  | [], hL, _ => (hL rfl).elim
  | [_], _, _ => ⟨List.isChain_nil, by simp [openWalkDarts], by simp [openWalkDarts], fun _ ↦ rfl⟩
  | u :: v :: rest, _, hc => by
    obtain ⟨huv, hrest⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨ih_c, ih_hd, ih_lst, ih_emp⟩ :=
      openWalkDarts_isChain_and_ends (List.cons_ne_nil v rest) hrest
    simp only [openWalkDarts]
    rcases huv with rfl | hadj
    · simp only [stepToDart_self, List.nil_append]; exact ⟨ih_c, ih_hd, ih_lst, ih_emp⟩
    · rw [stepToDart_of_adj hadj]
      refine ⟨List.isChain_append.mpr ⟨List.isChain_singleton _, ih_c, ?_⟩, ?_, ?_, ?_⟩
      · intro x hx y hy
        have hx' : x = ⟨(u, v), hadj⟩ := by simpa using hx.symm
        subst hx'; exact (ih_hd y hy).symm
      · intro d hd; have hd' : d = ⟨(u, v), hadj⟩ := by simpa using hd.symm
        rw [hd']; rfl
      · intro d hd
        cases hD : openWalkDarts G (v :: rest) with
        | nil =>
          rw [hD] at hd ih_emp
          have hd' : d = ⟨(u, v), hadj⟩ := by simpa using hd.symm
          rw [hd']; exact (ih_emp rfl).trans (by simp)
        | cons d₀ ds =>
          rw [hD] at hd ih_lst
          change d ∈ (⟨(u, v), hadj⟩ :: d₀ :: ds).getLast? at hd
          rw [List.getLast?_cons_cons] at hd
          exact (ih_lst d hd).trans (by simp)
      · intro hemp; simp at hemp

private lemma closedWalkDarts_isDartCycle {G : SimpleGraph V} {L : List V}
    (hcl : G.IsClosedSeqWalk L) : IsDartCycle (closedWalkDarts G L) := by
  obtain ⟨_, hc, hwrap⟩ := hcl
  cases L with
  | nil => trivial
  | cons v rest =>
    have hfull : ((v :: rest) ++ [v]).IsChain G.WalkStep := by
      refine List.isChain_append.mpr ⟨hc, List.isChain_singleton v, ?_⟩
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast (List.cons_ne_nil v rest), Option.mem_def,
        Option.some.injEq] at hx
      have hy' : v = y := by simpa using hy
      subst hx hy'; exact hwrap.symm
    obtain ⟨hcD, hhdD, hlstD, _⟩ :=
      openWalkDarts_isChain_and_ends (by simp : (v :: rest) ++ [v] ≠ []) hfull
    dsimp only [closedWalkDarts]
    cases hD : openWalkDarts G ((v :: rest) ++ [v]) with
    | nil => trivial
    | cons d ds =>
      rw [hD] at hcD hhdD hlstD
      dsimp only [IsDartCycle]
      refine List.isChain_append.mpr ⟨hcD, List.isChain_singleton d, ?_⟩
      intro x hx y hy
      have hy' : d = y := by simpa using hy
      subst hy'
      have hxsnd : x.snd = v := (hlstD x hx).trans (by simp)
      have hdfst : d.fst = v := (hhdD d (by simp)).trans rfl
      exact hxsnd.trans hdfst.symm

private lemma closedWalkDarts_sum {G : SimpleGraph V} {W₁ W₂ : List V}
    (h₁ : W₁ ≠ []) (h₂ : W₂ ≠ [])
    (hb₁ : W₁.head h₁ = W₁.getLast h₁) (hb₂ : W₂.head h₂ = W₂.getLast h₂)
    (hglue : W₁.getLast h₁ = W₂.head h₂) :
    closedWalkDarts G (sumSeqWalk W₁ W₂) = closedWalkDarts G W₁ ++ closedWalkDarts G W₂ ∧
      (∀ (d₁ d₂ : G.Dart) (hr₁ : closedWalkDarts G W₁ ≠ []) (hr₂ : closedWalkDarts G W₂ ≠ []),
        G.IsClosedSeqWalk W₁ → G.IsClosedSeqWalk W₂ →
        d₁ = (closedWalkDarts G W₁).head hr₁ → d₂ = (closedWalkDarts G W₂).head hr₂ →
        d₁.fst = d₂.fst) := by
  cases W₁ with
  | nil => exact (h₁ rfl).elim
  | cons v₁ r₁ =>
    cases W₂ with
    | nil => exact (h₂ rfl).elim
    | cons v₂ r₂ =>
      have hv12 : v₂ = v₁ := by
        have hh1 : (v₁ :: r₁).head h₁ = v₁ := rfl
        have hh2 : (v₂ :: r₂).head h₂ = v₂ := rfl
        rw [hh1] at hb₁; rw [hh2] at hglue; exact (hb₁.trans hglue).symm
      rcases hv12 with rfl
      have hlast1 : (v₂ :: r₁).getLast h₁ = v₂ := hb₁.symm
      have hsum_eq : closedWalkDarts G (sumSeqWalk (v₂ :: r₁) (v₂ :: r₂)) =
          closedWalkDarts G (v₂ :: r₁) ++ closedWalkDarts G (v₂ :: r₂) := by
        cases hrev1 : (v₂ :: r₁).reverse with
        | nil => exact (List.reverse_ne_nil_iff.mpr h₁ hrev1).elim
        | cons x xs =>
          have hW₁_eq : v₂ :: r₁ = xs.reverse ++ [x] := by
            simpa using congrArg List.reverse hrev1
          have hx : x = v₂ := by simpa [hW₁_eq] using hlast1
          rcases hx with rfl
          change openWalkDarts G ((x :: r₁) ++ r₂ ++ [x]) =
            openWalkDarts G ((x :: r₁) ++ [x]) ++ openWalkDarts G ((x :: r₂) ++ [x])
          have hLHS : (x :: r₁) ++ r₂ ++ [x] = xs.reverse ++ x :: (r₂ ++ [x]) := by
            rw [hW₁_eq]; simp
          rw [hLHS, openWalkDarts_append_cons G xs.reverse x (r₂ ++ [x]), ← hW₁_eq]
          have h1 : openWalkDarts G ((x :: r₁) ++ [x]) = openWalkDarts G (x :: r₁) := by
            rw [hW₁_eq]
            have hassoc : (xs.reverse ++ [x]) ++ [x] = xs.reverse ++ [x, x] ++ [] := by simp
            rw [hassoc, openWalkDarts_rep G xs.reverse x [], List.append_nil]
          rw [h1]; rfl
      refine ⟨hsum_eq, fun d₁ d₂ hr₁ hr₂ hcl₁ hcl₂ hd₁ hd₂ ↦ ?_⟩
      have hfull₁ : ((v₂ :: r₁) ++ [v₂]).IsChain G.WalkStep := by
        refine List.isChain_append.mpr ⟨hcl₁.2.1, List.isChain_singleton v₂, ?_⟩
        intro x hx y hy
        rw [List.getLast?_eq_some_getLast h₁, Option.mem_def, Option.some.injEq] at hx
        have hy' : v₂ = y := by simpa using hy
        subst hx hy'; exact hcl₁.2.2.symm
      have hfull₂ : ((v₂ :: r₂) ++ [v₂]).IsChain G.WalkStep := by
        refine List.isChain_append.mpr ⟨hcl₂.2.1, List.isChain_singleton v₂, ?_⟩
        intro x hx y hy
        rw [List.getLast?_eq_some_getLast h₂, Option.mem_def, Option.some.injEq] at hx
        have hy' : v₂ = y := by simpa using hy
        subst hx hy'; exact hcl₂.2.2.symm
      have hhd₁ := (openWalkDarts_isChain_and_ends (by simp : (v₂ :: r₁) ++ [v₂] ≠ []) hfull₁).2.1
        d₁ (by rw [hd₁]; exact List.head?_eq_some_head hr₁)
      have hhd₂ := (openWalkDarts_isChain_and_ends (by simp : (v₂ :: r₂) ++ [v₂] ≠ []) hfull₂).2.1
        d₂ (by rw [hd₂]; exact List.head?_eq_some_head hr₂)
      exact hhd₁.trans hhd₂.symm

private lemma dartCycleHolonomy_faceWalk [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcub : G.IsRegularOfDegree 3) (R : G.RotationScheme) (σ : V → ZMod 3) (d₀ : G.Dart) :
    dartCycleHolonomy R σ (closedWalkDarts G (R.faceWalk d₀)) = ((R.faceWalk d₀).map σ).sum := by
  have hfin : R.HasFiniteFace d₀ := R.hasFiniteFace_of_finite d₀
  let L := R.faceLen d₀
  have hL_ge2 : 2 ≤ L := R.two_le_faceLen hfin
  let D : List G.Dart := (List.range L).map (fun k ↦ (R.facePerm ^ k) d₀)
  have hD_eq : closedWalkDarts G (R.faceWalk d₀) = D := by
    have hopen : ∀ m : ℕ,
        openWalkDarts G ((List.range m).map (fun k ↦ ((R.facePerm ^ k) d₀).fst) ++
          [((R.facePerm ^ m) d₀).fst]) =
        (List.range m).map (fun k ↦ (R.facePerm ^ k) d₀) := fun m ↦ by
      induction m with
      | zero => simp [openWalkDarts]
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.append_assoc,
          List.singleton_append, openWalkDarts_append_cons G _ (((R.facePerm ^ m) d₀).fst)
            [((R.facePerm ^ (m + 1)) d₀).fst], ih, List.map_append, List.map_singleton]
        congr 1; simp only [openWalkDarts, List.append_nil]
        have hsnd : ((R.facePerm ^ (m + 1)) d₀).fst = ((R.facePerm ^ m) d₀).snd := by
          rw [pow_succ', Equiv.Perm.mul_apply]; exact R.fst_facePerm _
        rw [hsnd, stepToDart_of_adj ((R.facePerm ^ m) d₀).adj]
    have hW_ne : R.faceWalk d₀ ≠ [] := R.faceWalk_ne_nil hfin
    cases hW : R.faceWalk d₀ with
    | nil => exact (hW_ne hW).elim
    | cons v rest =>
      have hv : v = d₀.fst := by have := R.head_faceWalk hfin; simpa [hW] using this
      dsimp only [closedWalkDarts]; rw [← hW, hv]
      have hpowL : ((R.facePerm ^ L) d₀).fst = d₀.fst := by rw [R.pow_faceLen_facePerm hfin]
      rw [← hpowL]; exact hopen L
  rw [hD_eq]
  have hD_sum : ∀ (m : ℕ) (d : G.Dart),
      dartPathHolonomy R σ (d :: (List.range m).map (fun k ↦ (R.facePerm ^ (k + 1)) d)) =
        ((List.range m).map (fun k ↦ σ (((R.facePerm ^ (k + 1)) d).fst))).sum := by
    intro m; induction m with
    | zero => intro d; simp [dartPathHolonomy]
    | succ m ih =>
      intro d
      have hr : List.range (m + 1) = 0 :: (List.range m).map (· + 1) := List.range_succ_eq_map
      rw [hr, List.map_cons, List.map_map, List.map_cons, List.map_map, List.sum_cons]
      simp only [zero_add, pow_one, Function.comp_def, dartPathHolonomy]
      have hturn : dartTurn R σ d (R.facePerm d) = σ (R.facePerm d).fst := by
        rw [dartTurn_facePerm hcub R σ d, R.fst_facePerm]
      have hshift : ∀ k : ℕ, (R.facePerm ^ (k + 1 + 1)) d = (R.facePerm ^ (k + 1)) (R.facePerm d) :=
        fun k ↦ by rw [pow_succ]; rfl
      simp_rw [hshift]; rw [hturn, ih (R.facePerm d)]
  have hL_split : L = (L - 1) + 1 := by omega
  have hrL : List.range L = 0 :: (List.range (L - 1)).map (· + 1) := by
    conv_lhs => rw [hL_split]
    exact List.range_succ_eq_map
  have hD_cons : D = d₀ :: (List.range (L - 1)).map (fun k ↦ (R.facePerm ^ (k + 1)) d₀) := by
    dsimp only [D]; rw [hrL, List.map_cons, List.map_map]; rfl
  rw [hD_cons]; dsimp only [dartCycleHolonomy]
  have happ : (d₀ :: (List.range (L - 1)).map (fun k ↦ (R.facePerm ^ (k + 1)) d₀)) ++ [d₀] =
      d₀ :: (List.range L).map (fun k ↦ (R.facePerm ^ (k + 1)) d₀) := by
    conv_rhs => rw [hL_split, List.range_succ, List.map_append, List.map_singleton]
    have hpow : (R.facePerm ^ (L - 1 + 1)) d₀ = d₀ := by
      rw [← hL_split, R.pow_faceLen_facePerm hfin]
    rw [hpow]; rfl
  rw [happ, hD_sum L d₀]
  have hrot_sum : ((R.faceWalk d₀).map σ).sum = ((rotateSeqWalk (R.faceWalk d₀)).map σ).sum := by
    cases R.faceWalk d₀ with | nil => rfl | cons x xs => simp [rotateSeqWalk_cons, add_comm]
  rw [hrot_sum, ← R.faceWalk_facePerm hfin]
  change _ = (((List.range (R.faceLen (R.facePerm d₀))).map
    (fun k ↦ ((R.facePerm ^ k) (R.facePerm d₀)).fst)).map σ).sum
  rw [R.faceLen_facePerm d₀, List.map_map]
  rfl

private lemma dartCycleHolonomy_closedWalk_eq_zero [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) {σ : V → ZMod 3} (hσ : IsHeawoodVector R σ)
    {L : List V} (hL : G.IsClosedSeqWalk L) :
    dartCycleHolonomy R σ (closedWalkDarts G L) = 0 := by
  have hgen := hR.generatesClosedWalks_faces hL
  induction hgen with
  | @base M hM _ =>
    rcases hM with ⟨d₀, _, rfl⟩ | ⟨v, rfl⟩
    · rw [dartCycleHolonomy_faceWalk hcub R σ d₀, ← faceSpinSum_eq_faceWalk_sum h2 hR σ d₀]
      exact hσ.2 (faceOf R d₀)
    · rw [closedWalkDarts_singleton]; rfl
  | @rotate M hMgen ih =>
    obtain ⟨D₁, D₂, h1, h2'⟩ := closedWalkDarts_rotate G M
    rw [h1] at ih; rw [h2', dartCycleHolonomy_append_comm, ih hMgen.isClosedSeqWalk]
  | @reflect M hMgen ih =>
    obtain ⟨D₁, D₂, h1, h2'⟩ := closedWalkDarts_reverse G M
    have hcyc := closedWalkDarts_isDartCycle hMgen.isClosedSeqWalk
    have hrev := dartCycleHolonomy_reverse_symm hcub R σ hcyc
    rw [ih hMgen.isClosedSeqWalk, neg_zero, h1] at hrev
    rw [h2', dartCycleHolonomy_append_comm, hrev]
  | addRep A v B hMgen ih =>
    obtain ⟨D₁, D₂, h1, h2'⟩ := closedWalkDarts_rep G A v B
    rw [h2'] at ih; rw [h1, ← dartCycleHolonomy_append_comm, ih hMgen.isClosedSeqWalk]
  | delRep A v B hMgen ih =>
    obtain ⟨D₁, D₂, h1, h2'⟩ := closedWalkDarts_rep G A v B
    rw [h1] at ih; rw [h2', dartCycleHolonomy_append_comm, ih hMgen.isClosedSeqWalk]
  | addSpur A B hadj hMgen ih =>
    obtain ⟨D₁, D₂, h1, h2'⟩ := closedWalkDarts_spur G A B hadj
    have hcyc := closedWalkDarts_isDartCycle (hMgen.isClosedSeqWalk.addSpur hadj)
    rw [h1] at hcyc ⊢
    rw [dartCycleHolonomy_del_spur hcub R σ D₁ D₂ ⟨(_, _), hadj⟩ hcyc, ← h2',
      ih hMgen.isClosedSeqWalk]
  | delSpur A v w B hMgen ih =>
    obtain ⟨_, hc, _⟩ := hMgen.isClosedSeqWalk
    obtain ⟨hc1, _, _⟩ := List.isChain_append.mp hc
    obtain ⟨_, hc2, _⟩ := List.isChain_append.mp hc1
    obtain ⟨hvw, _⟩ := List.isChain_cons_cons.mp hc2
    rcases hvw with rfl | hadj
    · have hrep_eq : A ++ [v, v, v] ++ B = (A ++ [v]) ++ [v, v] ++ B := by simp
      obtain ⟨D₁, D₂, h1, h2'⟩ := closedWalkDarts_rep G (A ++ [v]) v B
      have h2'' : (A ++ [v]) ++ [v] ++ B = A ++ [v, v] ++ B := by simp
      have hcl' : G.IsClosedSeqWalk ((A ++ [v]) ++ [v, v] ++ B) :=
        hrep_eq ▸ hMgen.isClosedSeqWalk
      rw [hrep_eq, h1] at ih
      rw [← h2'', h2', dartCycleHolonomy_append_comm, ih hcl']
    · obtain ⟨D₁, D₂, h1, h2'⟩ := closedWalkDarts_spur G A B hadj
      have hcyc := closedWalkDarts_isDartCycle hMgen.isClosedSeqWalk
      rw [h1] at hcyc ih
      rw [h2', ← dartCycleHolonomy_del_spur hcub R σ D₁ D₂ ⟨(v, w), hadj⟩ hcyc,
        ih hMgen.isClosedSeqWalk]
  | @sum W₁ W₂ h₁ h₂ hb₁ hb₂ hglue hgen₁ hgen₂ ih₁ ih₂ =>
    obtain ⟨hsum_eq, hbase⟩ := closedWalkDarts_sum (G := G) h₁ h₂ hb₁ hb₂ hglue
    rw [hsum_eq, dartCycleHolonomy_append_of_fst_eq hcub R σ
      (closedWalkDarts_isDartCycle hgen₁.isClosedSeqWalk)
      (closedWalkDarts_isDartCycle hgen₂.isClosedSeqWalk)
      (fun d₁ d₂ hr₁ hr₂ hd₁ hd₂ ↦
        hbase d₁ d₂ hr₁ hr₂ hgen₁.isClosedSeqWalk hgen₂.isClosedSeqWalk hd₁ hd₂),
      ih₁ hgen₁.isClosedSeqWalk, ih₂ hgen₂.isClosedSeqWalk, add_zero]

/-! ### 2. Path Independence and Tait Reconstruction -/

private lemma openWalkDarts_walk_support {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v), openWalkDarts G p.support = p.darts
  | _, _, Walk.nil => rfl
  | _, _, Walk.cons hab r => by
    cases r with
    | nil =>
      simp only [Walk.support_cons, Walk.support_nil, Walk.darts_cons, Walk.darts_nil,
        openWalkDarts, List.append_nil, stepToDart_of_adj hab]
    | cons hbc s =>
      simp only [Walk.support_cons, Walk.darts_cons, openWalkDarts, stepToDart_of_adj hab,
        List.singleton_append]
      congr 1; exact openWalkDarts_walk_support (Walk.cons hbc s)

private lemma walk_support_isChain {G : SimpleGraph V} {a b : V} (q : G.Walk a b) :
    q.support.IsChain G.WalkStep := by
  induction q with
  | nil => exact List.isChain_singleton _
  | @cons a b c hxy r ih =>
    rw [Walk.support_cons]
    cases hsr : r.support with
    | nil => exact (Walk.support_ne_nil r hsr).elim
    | cons y' ys =>
      have hy' : y' = b := by
        have hh := Walk.head_support r
        simpa [hsr] using hh
      subst hy'; rw [hsr] at ih
      exact List.isChain_cons_cons.mpr ⟨Or.inr hxy, ih⟩

private lemma walk_darts_props {G : SimpleGraph V} {a b : V} (q : G.Walk a b) :
    q.darts.IsChain (fun x y : G.Dart ↦ x.snd = y.fst) ∧
    (∀ d ∈ q.darts.head?, d.fst = a) ∧
    (∀ d ∈ q.darts.getLast?, d.snd = b) ∧
    (q.darts = [] → a = b) := by
  have hends := openWalkDarts_isChain_and_ends (Walk.support_ne_nil q) (walk_support_isChain q)
  rw [openWalkDarts_walk_support q, Walk.head_support q, Walk.getLast_support q] at hends
  exact hends

private lemma walk_darts_copy {G : SimpleGraph V} {u v v' : V} (p : G.Walk u v) (hv : v = v') :
    (p.copy rfl hv).darts = p.darts := by subst hv; rfl

/-- Path independence of `dartPathHolonomy`: two walks `p₁`, `p₂` between the same endpoints give
the same holonomy for any Heawood vector `σ`. -/
lemma dartPathHolonomy_walk_eq [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) {σ : V → ZMod 3} (hσ : IsHeawoodVector R σ)
    {u v : V} (p₁ p₂ : G.Walk u v) (d_in d_out : G.Dart)
    (hin : d_in.snd = u) (hout : d_out.fst = v) :
    dartPathHolonomy R σ (d_in :: p₁.darts ++ [d_out]) =
      dartPathHolonomy R σ (d_in :: p₂.darts ++ [d_out]) := by
  let cl : G.Walk u u := p₁.append p₂.reverse
  have hcl_seq : G.IsClosedSeqWalk cl.support := cl.isClosedSeqWalk_support
  have hzero := dartCycleHolonomy_closedWalk_eq_zero h2 hcub hR hσ hcl_seq
  have hcl_darts : closedWalkDarts G cl.support = p₁.darts ++ (p₂.darts.map Dart.symm).reverse := by
    have h1 : closedWalkDarts G cl.support = openWalkDarts G cl.support := by
      cases hsup : cl.support with
      | nil => exact (Walk.support_ne_nil cl hsup).elim
      | cons x xs =>
        dsimp only [closedWalkDarts]
        have hx : x = u := by simpa [hsup] using Walk.head_support cl
        have hlast : (x :: xs).getLast (List.cons_ne_nil x xs) = u := by
          simpa [hsup] using Walk.getLast_support cl
        cases hrev : (x :: xs).reverse with
        | nil => exact (List.reverse_ne_nil_iff.mpr (List.cons_ne_nil x xs) hrev).elim
        | cons y ys =>
          have hxs_eq : x :: xs = ys.reverse ++ [y] := by
            simpa using congrArg List.reverse hrev
          have hy : y = u := by simpa [hxs_eq] using hlast
          rcases hx with rfl; rcases hy with rfl
          rw [hxs_eq]
          have hassoc : (ys.reverse ++ [y]) ++ [y] = ys.reverse ++ [y, y] ++ [] := by simp
          rw [hassoc, openWalkDarts_rep G ys.reverse y [], List.append_nil]
    rw [h1, openWalkDarts_walk_support cl]; simp [cl, Walk.darts_append, Walk.darts_reverse]
  rw [hcl_darts] at hzero
  let D := [d_in] ++ p₁.darts ++ [d_out, d_out.symm] ++
    (p₂.darts.map Dart.symm).reverse ++ [d_in.symm]
  obtain ⟨hc1, hhd1, hlst1, hemp1⟩ := walk_darts_props p₁
  obtain ⟨hc2, hhd2, hlst2, hemp2⟩ := walk_darts_props p₂
  have mk_framed : ∀ (p : G.Walk u v),
      (d_in :: p.darts ++ [d_out]).IsChain (fun x y : G.Dart ↦ x.snd = y.fst) := fun p ↦ by
    obtain ⟨hc, hhd, hlst, hemp⟩ := walk_darts_props p
    cases hD : p.darts with
    | nil =>
      have huv : u = v := hemp hD
      subst huv; exact List.isChain_cons_cons.mpr ⟨hin.trans hout.symm, List.isChain_singleton _⟩
    | cons x xs =>
      rw [hD] at hc hhd hlst
      refine List.isChain_append.mpr ⟨List.isChain_cons_cons.mpr
        ⟨hin.trans (hhd x (by simp)).symm, hc⟩, List.isChain_singleton d_out, fun z hz w hw ↦ ?_⟩
      have hw' : d_out = w := by simpa using hw
      subst hw'; exact (hlst z (by simpa using hz)).trans hout.symm
  have hc_p1_framed := mk_framed p₁
  have hc_p2_framed := mk_framed p₂
  have hrev2 := dartPathHolonomy_reverse_symm hcub R σ hc_p2_framed
  have hrev2_list : ((d_in :: p₂.darts ++ [d_out]).map Dart.symm).reverse =
      d_out.symm :: (p₂.darts.map Dart.symm).reverse ++ [d_in.symm] := by simp
  rw [hrev2_list] at hrev2
  have hc_rev2 : (d_out.symm :: (p₂.darts.map Dart.symm).reverse ++ [d_in.symm]).IsChain
      (fun x y : G.Dart ↦ x.snd = y.fst) := by
    rw [← hrev2_list, List.isChain_reverse]
    exact (List.isChain_map Dart.symm).mpr (hc_p2_framed.imp fun _ _ hab ↦ hab.symm)
  have hD_cyc : IsDartCycle D := by
    dsimp only [D, IsDartCycle]
    have hD_split : ([d_in] ++ p₁.darts ++ [d_out, d_out.symm] ++
        (p₂.darts.map Dart.symm).reverse ++ [d_in.symm]) ++ [d_in] =
        (d_in :: p₁.darts ++ [d_out]) ++
          ((d_out.symm :: (p₂.darts.map Dart.symm).reverse ++ [d_in.symm]) ++ [d_in]) := by
      simp [List.append_assoc]
    change (([d_in] ++ p₁.darts ++ [d_out, d_out.symm] ++
        (p₂.darts.map Dart.symm).reverse ++ [d_in.symm]) ++ [d_in]).IsChain _
    rw [hD_split]
    refine List.isChain_append.mpr ⟨hc_p1_framed,
      List.isChain_append.mpr ⟨hc_rev2, List.isChain_singleton d_in, fun x hx y hy ↦ ?_⟩,
      fun x hx y hy ↦ ?_⟩
    · have hx' : x = d_in.symm := by
        change x ∈ ((d_out.symm :: (p₂.darts.map Dart.symm).reverse) ++ [d_in.symm]).getLast? at hx
        rw [List.getLast?_append_of_ne_nil _ (by simp)] at hx
        simpa using hx.symm
      have hy' : d_in = y := by simpa using hy
      subst hx' hy'; rfl
    · have hx' : x = d_out := by
        change x ∈ ((d_in :: p₁.darts) ++ [d_out]).getLast? at hx
        rw [List.getLast?_append_of_ne_nil _ (by simp)] at hx
        simpa using hx.symm
      have hy' : d_out.symm = y := by simpa using hy
      subst hx' hy'; rfl
  have hD_val : dartCycleHolonomy R σ D =
      dartPathHolonomy R σ (d_in :: p₁.darts ++ [d_out]) +
        dartPathHolonomy R σ (d_out.symm :: (p₂.darts.map Dart.symm).reverse ++ [d_in.symm]) := by
    dsimp only [D, dartCycleHolonomy]
    have hD_eq : ([d_in] ++ p₁.darts ++ [d_out, d_out.symm] ++
        (p₂.darts.map Dart.symm).reverse ++ [d_in.symm]) ++ [d_in] =
        (d_in :: p₁.darts) ++ d_out ::
          ((d_out.symm :: (p₂.darts.map Dart.symm).reverse) ++ d_in.symm :: [d_in]) := by
      simp [List.append_assoc]
    change dartPathHolonomy R σ (([d_in] ++ p₁.darts ++ [d_out, d_out.symm] ++
        (p₂.darts.map Dart.symm).reverse ++ [d_in.symm]) ++ [d_in]) = _
    rw [hD_eq, dartPathHolonomy_append_cons R σ (d_in :: p₁.darts) d_out _]
    have hmid : dartPathHolonomy R σ (d_out :: ((d_out.symm :: (p₂.darts.map Dart.symm).reverse) ++
        d_in.symm :: [d_in])) = dartTurn R σ d_out d_out.symm +
          dartPathHolonomy R σ ((d_out.symm :: (p₂.darts.map Dart.symm).reverse) ++
            d_in.symm :: [d_in]) := rfl
    rw [hmid, dartTurn_backtrack, zero_add,
      dartPathHolonomy_append_cons R σ (d_out.symm :: (p₂.darts.map Dart.symm).reverse)
        d_in.symm [d_in]]
    have hback2 : dartPathHolonomy R σ [d_in.symm, d_in] = 0 := by
      simpa [dartPathHolonomy] using dartTurn_backtrack R σ d_in.symm
    rw [hback2, add_zero]
  have hD_zero : dartCycleHolonomy R σ D = 0 := by
    have hD_eq1 : D = ([d_in] ++ p₁.darts) ++ [d_out, d_out.symm] ++
        ((p₂.darts.map Dart.symm).reverse ++ [d_in.symm]) := by simp [D, List.append_assoc]
    have hrot_cyc : IsDartCycle ([d_in.symm, d_in] ++
        (p₁.darts ++ (p₂.darts.map Dart.symm).reverse)) := by
      have hcl_cyc := closedWalkDarts_isDartCycle hcl_seq
      rw [hcl_darts] at hcl_cyc
      cases hM : p₁.darts ++ (p₂.darts.map Dart.symm).reverse with
      | nil => simp [IsDartCycle]
      | cons m ms =>
        rw [hM] at hcl_cyc; dsimp only [IsDartCycle] at hcl_cyc ⊢
        have hm_fst : m.fst = u := by
          cases hD1 : p₁.darts with
          | nil =>
            have huv : u = v := hemp1 hD1
            rw [hD1, List.nil_append] at hM
            cases hD2r : p₂.darts.reverse with
            | nil =>
              have hp20 : p₂.darts = [] := by simpa using congrArg List.reverse hD2r
              simp [hp20] at hM
            | cons z zs =>
              have hp2_eq : p₂.darts = zs.reverse ++ [z] := by
                simpa using congrArg List.reverse hD2r
              have hz_snd : z.snd = v := hlst2 z (by simp [hp2_eq])
              have hM' : z.symm :: (zs.reverse.map Dart.symm).reverse = m :: ms := by
                simpa [hp2_eq] using hM
              rw [← (List.cons.inj hM').1]; exact hz_snd.trans huv.symm
          | cons x xs =>
            rw [hD1, List.cons_append] at hM
            rw [← (List.cons.inj hM).1]; exact hhd1 x (by simp [hD1])
        have hlast_snd : ((m :: ms).getLast (List.cons_ne_nil m ms)).snd = u := by
          obtain ⟨_, _, hwrap⟩ := List.isChain_append.mp hcl_cyc
          exact (hwrap _ (List.getLast?_eq_some_getLast (List.cons_ne_nil m ms)) m (by simp)).trans
            hm_fst
        refine List.isChain_append.mpr ⟨List.isChain_cons_cons.mpr ⟨rfl,
          List.isChain_cons_cons.mpr ⟨hin.trans hm_fst.symm, (List.isChain_append.mp hcl_cyc).1⟩⟩,
          List.isChain_singleton d_in.symm, fun x hx y hy ↦ ?_⟩
        have hy' : d_in.symm = y := by simpa using hy
        subst hy'
        change x ∈ (d_in.symm :: d_in :: m :: ms).getLast? at hx
        rw [List.getLast?_cons_cons, List.getLast?_cons_cons,
          List.getLast?_eq_some_getLast (List.cons_ne_nil m ms), Option.mem_def,
          Option.some.injEq] at hx
        subst hx; exact hlast_snd.trans hin.symm
    rw [hD_eq1, dartCycleHolonomy_del_spur hcub R σ _ _ d_out (hD_eq1 ▸ hD_cyc)]
    have h1 : ([d_in] ++ p₁.darts) ++ ((p₂.darts.map Dart.symm).reverse ++ [d_in.symm]) =
        ([d_in] ++ p₁.darts ++ (p₂.darts.map Dart.symm).reverse) ++ [d_in.symm] := by
      simp [List.append_assoc]
    change dartCycleHolonomy R σ
        (([d_in] ++ p₁.darts) ++ ((p₂.darts.map Dart.symm).reverse ++ [d_in.symm])) = 0
    have hcomm := dartCycleHolonomy_append_comm R σ
      ([d_in] ++ p₁.darts ++ (p₂.darts.map Dart.symm).reverse) [d_in.symm]
    rw [h1, ← hcomm]
    have h2 : ([d_in.symm] ++ ([d_in] ++ p₁.darts ++ (p₂.darts.map Dart.symm).reverse)) =
        ([] ++ [d_in.symm, d_in.symm.symm] ++ (p₁.darts ++ (p₂.darts.map Dart.symm).reverse)) := by
      simp [Dart.symm_symm]
    have hrot_cyc' : IsDartCycle
        ([] ++ [d_in.symm, d_in.symm.symm] ++ (p₁.darts ++ (p₂.darts.map Dart.symm).reverse)) := by
      simpa [Dart.symm_symm] using hrot_cyc
    change dartCycleHolonomy R σ
        ([d_in.symm] ++ ([d_in] ++ p₁.darts ++ (p₂.darts.map Dart.symm).reverse)) = 0
    rw [h2, dartCycleHolonomy_del_spur hcub R σ []
      (p₁.darts ++ (p₂.darts.map Dart.symm).reverse) d_in.symm hrot_cyc']
    simpa using hzero
  rw [hD_zero, hrev2] at hD_val
  exact sub_eq_zero.mp (by linear_combination -hD_val)

/-- Color step of `dartPathHolonomy` under rotating the final dart `d ↦ R.rot d`. -/
theorem heawood_colDart_step [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (d₀ : G.Dart) (σ : HeawoodVector R)
    (d : G.Dart) :
    let hconn := connected_of_twoConnected h2
    let p := Classical.choice (hconn.preconnected d₀.snd d.fst)
    let p' := Classical.choice (hconn.preconnected d₀.snd (R.rot d).fst)
    dartPathHolonomy R σ.val (d₀ :: p'.darts ++ [R.rot d]) =
      dartPathHolonomy R σ.val (d₀ :: p.darts ++ [d]) + σ.val d.fst := by
  intro hconn p p'
  let p_rot : G.Walk d₀.snd (R.rot d).fst := p.copy rfl (R.fst_rot d).symm
  have hp_rot_darts : p_rot.darts = p.darts := walk_darts_copy p (R.fst_rot d).symm
  rw [dartPathHolonomy_walk_eq h2 hcub hR σ.prop p' p_rot d₀ (R.rot d) rfl rfl, hp_rot_darts]
  cases hrev : (d₀ :: p.darts).reverse with
  | nil => simp at hrev
  | cons last rest =>
    have hlist : d₀ :: p.darts = rest.reverse ++ [last] := by
      simpa using congrArg List.reverse hrev
    have hlast_snd : last.snd = d.fst := by
      cases hpd : p.darts with
      | nil =>
        have heq : d₀.snd = d.fst := (walk_darts_props p).2.2.2 hpd
        have hr0 : p.darts.reverse ++ [d₀] = last :: rest := by
          simpa [List.reverse_cons] using hrev
        rw [hpd] at hr0
        have hd₀_last : last = d₀ := ((List.cons.inj hr0).1).symm
        rw [hd₀_last, heq]
      | cons x xs =>
        have hends := (walk_darts_props p).2.2.1
        have hlast_mem : last ∈ p.darts.getLast? := by
          have hget : (d₀ :: p.darts).getLast (by simp) = last := by simp [hlist]
          rw [hpd] at hget ⊢
          rw [List.getLast_cons (List.cons_ne_nil x xs)] at hget
          rw [List.getLast?_eq_some_getLast (List.cons_ne_nil x xs)]
          exact Option.mem_def.mpr (congrArg some hget)
        exact hends last hlast_mem
    have h1 : d₀ :: p.darts ++ [R.rot d] = rest.reverse ++ last :: [R.rot d] := by
      simpa [List.append_assoc] using congrArg (· ++ [R.rot d]) hlist
    have h2 : d₀ :: p.darts ++ [d] = rest.reverse ++ last :: [d] := by
      simpa [List.append_assoc] using congrArg (· ++ [d]) hlist
    rw [h1, dartPathHolonomy_append_cons R σ.val rest.reverse last [R.rot d],
      h2, dartPathHolonomy_append_cons R σ.val rest.reverse last [d]]
    simp only [dartPathHolonomy, add_zero]
    have hturn_eq : dartTurn R σ.val last (R.rot d) = dartTurn R σ.val last d + σ.val d.fst := by
      unfold dartTurn
      have hfst1 : last.symm.fst = d.fst := hlast_snd
      have hfst2 : d.fst = (R.rot d).fst := (R.fst_rot d).symm
      rw [← vertAngleStep_rot hcub R σ.val d]
      exact (vertAngleStep_add hcub R σ.val hfst1 hfst2).symm
    rw [hturn_eq]; ring

/-- Tait coloring reconstructed from a Heawood vector `σ` relative to base dart `d₀`. -/
noncomputable def heawoodToTait [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (d₀ : G.Dart) (σ : HeawoodVector R) :
    TaitColoring G := by
  have hconn := connected_of_twoConnected h2
  let colDart : G.Dart → ZMod 3 := fun d ↦
    let p : G.Walk d₀.snd d.fst := Classical.choice (hconn.preconnected d₀.snd d.fst)
    dartPathHolonomy R σ.val (d₀ :: p.darts ++ [d])
  have hcol_symm : ∀ d : G.Dart, colDart d.symm = colDart d := by
    intro d
    obtain ⟨p⟩ := hconn.preconnected d₀.snd d.fst
    let p' : G.Walk d₀.snd d.symm.fst := p.concat d.adj
    dsimp only [colDart]
    rw [dartPathHolonomy_walk_eq h2 hcub hR σ.prop _ p d₀ d rfl rfl,
      dartPathHolonomy_walk_eq h2 hcub hR σ.prop _ p' d₀ d.symm rfl rfl]
    have hp'_darts : p'.darts = p.darts ++ [d] := by simp [p', Walk.darts_concat]
    rw [hp'_darts]
    have hsp : d₀ :: (p.darts ++ [d]) ++ [d.symm] = (d₀ :: p.darts) ++ d :: [d.symm] := by simp
    rw [hsp, dartPathHolonomy_append_cons R σ.val (d₀ :: p.darts) d [d.symm]]
    simp [dartPathHolonomy, dartTurn_backtrack]
  have hcol_rot : ∀ d : G.Dart, colDart (R.rot d) = colDart d + σ.val d.fst :=
    heawood_colDart_step h2 hcub hR d₀ σ
  let fSym : V → V → ZMod 3 := fun u v ↦
    if huv : G.Adj u v then colDart ⟨(u, v), huv⟩ else 0
  have hfSym_symm : ∀ u v : V, fSym u v = fSym v u := fun u v ↦ by
    by_cases huv : G.Adj u v
    · have hvu : G.Adj v u := huv.symm
      simp only [fSym, huv, hvu, ↓reduceDIte]
      exact (hcol_symm ⟨(u, v), huv⟩).symm
    · have hvu : ¬ G.Adj v u := fun h ↦ huv h.symm
      simp [fSym, huv, hvu]
  let edgeFun : G.edgeSet → ZMod 3 := fun ⟨e, _⟩ ↦ Sym2.lift ⟨fSym, hfSym_symm⟩ e
  have hedgeFun_dart : ∀ d : G.Dart, edgeFun ⟨d.edge, d.edge_mem⟩ = colDart d := fun d ↦ by
    dsimp only [edgeFun]
    rw [show d.edge = s(d.fst, d.snd) from rfl, Sym2.lift_mk]
    simp only [fSym, d.adj, ↓reduceDIte]
  refine ⟨edgeFun, isProperEdgeColoring_iff_forall_adj.mpr ?_⟩
  intro v w₁ w₂ h₁ h₂ hcol
  let d₁ : G.Dart := ⟨(v, w₁), h₁⟩; let d₂ : G.Dart := ⟨(v, w₂), h₂⟩
  have hc12 : colDart d₁ = colDart d₂ :=
    (hedgeFun_dart d₁).symm.trans (hcol.trans (hedgeFun_dart d₂))
  obtain ⟨_, _, _, _, hout⟩ := outgoingDarts_cubic_orbit hcub R d₁
  have hd₂ : d₂ ∈ ({d' : G.Dart | d'.fst = d₁.fst} : Set G.Dart) := rfl
  rw [hout] at hd₂
  obtain ⟨hne1, hne2, _, _⟩ :=
    zmod_three_distinct_of_rot_step (colDart d₁) (σ.val v) (σ.prop.1 v)
  rcases hd₂ with hEq | hEq | hEq
  · exact (congrArg (fun d : G.Dart ↦ d.snd) hEq).symm
  · exfalso; rw [hEq, hcol_rot d₁] at hc12; exact hne1 hc12
  · exfalso; rw [hEq, hcol_rot (R.rot d₁), R.fst_rot d₁, hcol_rot d₁] at hc12; exact hne2 hc12

/-- Evaluation of the edge color of `heawoodToTait` on any dart `d`. -/
theorem heawoodToTait_dartColor [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (hcub : G.IsRegularOfDegree 3)
    {R : G.RotationScheme} (hR : G.IsPlanarMap R) (d₀ : G.Dart) (σ : HeawoodVector R)
    (d : G.Dart) :
    (heawoodToTait h2 hcub hR d₀ σ).val ⟨d.edge, d.edge_mem⟩ =
      dartPathHolonomy R σ.val
        (d₀ :: (Classical.choice ((connected_of_twoConnected h2).preconnected d₀.snd d.fst)).darts
          ++ [d]) := by
  dsimp only [heawoodToTait]
  rw [show d.edge = s(d.fst, d.snd) from rfl, Sym2.lift_mk]
  simp [d.adj]

end Holonomy

end Papers.arxiv_2411_15992
