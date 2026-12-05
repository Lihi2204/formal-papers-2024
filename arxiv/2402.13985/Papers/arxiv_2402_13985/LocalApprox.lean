module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keren Censor-Hillel, Majd Khoury, "On
   Distributed Computation of the Minimum Triangle Edge Transversal", arXiv:2402.13985,
   https://arxiv.org/abs/2402.13985. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13985.BallCarving

import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `(1 + ε)`-Approximation for MTET in `LOCAL` (Section 3, Theorem 2)

This module combines the deterministic Rozhoň–Ghaffari network decomposition
(`NetworkDecompLocality.lean`) with the ball-carving primitives (`BallCarving.lean`) to prove
**Theorem 2** (`theorem:OnePlusEpsInLOCAL`) of arXiv:2402.13985 for both weighted
(`local_weighted_mtet_one_plus_eps_approx`) and unweighted (`local_mtet_one_plus_eps_approx`)
minimum triangle edge transversal in `poly(log n, 1 / ε)` `LOCAL` rounds.
-/

public section

namespace Papers.arxiv_2402_13985

section LocalExecution


/-- Vertices of color `c` in `rgDecompColor b (distPower G R_pow) id`, sorted by ascending `id`. -/
@[expose] noncomputable def colorClassVerts {V : Type*} [Fintype V]
    (b R_pow : ℕ) (G : SimpleGraph V) (id : V → ℕ) (c : ℕ) : List V :=
  let S := Finset.univ.filter fun v : V => rgDecompColor b (distPower G R_pow) id v = c
  let _ := Classical.decPred (fun k : ℕ => ∃ v ∈ S, id v = k)
  (S.image id).sort (· ≤ ·) |>.filterMap fun k =>
    if h : ∃ v ∈ S, id v = k then some (Classical.choose h) else none

/-- State `(A_m, S_m)` after executing the first `m` color phases `0, ..., m - 1` of ball carving.
-/
@[expose] noncomputable def carveColorPhases {V : Type*} [Fintype V] [DecidableEq V]
    (b W : ℕ) (ε : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (w : Sym2 V → ℕ) :
    ℕ → Finset (Sym2 V) × Finset (Sym2 V)
  | 0 => (G.edgeFinset, ∅)
  | m + 1 =>
      carveList G id w (carveJMax b W ε) ε (carveColorPhases b W ε G id w m)
        (colorClassVerts b (carveRPow b W ε) G id m)

/-- Concatenating `colorClassVerts` over `0, ..., m - 1` matches `carveColorPhases`. -/
private lemma carveColorPhases_eq_carveList {V : Type*} [Fintype V] [DecidableEq V]
    (b W : ℕ) (ε : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ) (w : Sym2 V → ℕ) :
    ∀ m, carveColorPhases b W ε G id w m =
      carveList G id w (carveJMax b W ε) ε (G.edgeFinset, ∅)
        ((List.range m).flatMap (colorClassVerts b (carveRPow b W ε) G id)) := by
  have happ : ∀ (st : Finset (Sym2 V) × Finset (Sym2 V)) (l₁ l₂ : List V),
      carveList G id w (carveJMax b W ε) ε st (l₁ ++ l₂) =
        carveList G id w (carveJMax b W ε) ε (carveList G id w (carveJMax b W ε) ε st l₁) l₂ := by
    intro st l₁ l₂
    induction l₁ generalizing st with
    | nil => rfl
    | cons x xs ih => exact ih _
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, happ, ← ih]
    rfl

private lemma mem_colorClassVerts_iff {V : Type*} [Fintype V]
    {b R_pow : ℕ} {G : SimpleGraph V} {id : V → ℕ} (hid : Function.Injective id)
    {c : ℕ} {v : V} :
    v ∈ colorClassVerts b R_pow G id c ↔ rgDecompColor b (distPower G R_pow) id v = c := by
  dsimp only [colorClassVerts]
  set S := Finset.univ.filter fun x : V => rgDecompColor b (distPower G R_pow) id x = c
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨k, _, hk⟩
    split_ifs at hk with hex
    · cases hk
      exact (Finset.mem_filter.mp (Classical.choose_spec hex).1).2
  · intro hvc
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvc⟩
    refine ⟨id v, (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image.mpr ⟨v, hvS, rfl⟩), ?_⟩
    have hex : ∃ x ∈ S, id x = id v := ⟨v, hvS, rfl⟩
    rw [dite_eq_left hex]
    exact congrArg some (hid (Classical.choose_spec hex).2)

private lemma ballIso_cast_val {V₁ V₂ : Type*} {Input : Type} {r₁ r₂ : ℕ} (h : r₁ = r₂)
    {G₁ : SimpleGraph V₁} {id₁ : V₁ → ℕ} {inp₁ : V₁ → Input} {u₁ : V₁}
    {G₂ : SimpleGraph V₂} {id₂ : V₂ → ℕ} {inp₂ : V₂ → Input} {u₂ : V₂}
    (e : BallIso r₁ G₁ id₁ inp₁ u₁ G₂ id₂ inp₂ u₂)
    (z : V₁) (hz : G₁.edist u₁ z ≤ (r₁ : ℕ∞)) :
    ((h ▸ e).toEquiv ⟨z, h ▸ hz⟩).1 = (e.toEquiv ⟨z, hz⟩).1 := by
  subst h; rfl

private lemma ballIso_cast_center {V₁ V₂ : Type*} {Input : Type} {r : ℕ}
    {G₁ : SimpleGraph V₁} {id₁ : V₁ → ℕ} {inp₁ : V₁ → Input} {u₁ : V₁}
    {G₂ : SimpleGraph V₂} {id₂ : V₂ → ℕ} {inp₂ : V₂ → Input} {c c' : V₂}
    (hc : c = c') (e : BallIso r G₁ id₁ inp₁ u₁ G₂ id₂ inp₂ c)
    (x : {z : V₁ // G₁.edist u₁ z ≤ (r : ℕ∞)}) :
    ((hc ▸ e).toEquiv x).1 = (e.toEquiv x).1 := by
  subst hc; rfl


/-- Reconstruct symmetric edge weight on `G` from vertex local inputs `inp : V → (ℕ → ℕ)` (where
each vertex `u` knows the weight `inp u (id v)` of every incident edge `{u, v}`). -/
@[expose] def edgeWeightOfInp {V : Type*} (id : V → ℕ) (inp : V → (ℕ → ℕ)) (e : Sym2 V) : ℕ :=
  Sym2.lift ⟨fun u v =>
      if id u < id v then inp u (id v)
      else if id v < id u then inp v (id u)
      else min (inp u (id v)) (inp v (id u)),
    fun u v => by
      by_cases h1 : id u < id v
      · have h2 : ¬ id v < id u := not_lt_of_gt h1
        simp [h1, h2]
      · by_cases h2 : id v < id u
        · simp [h1, h2]
        · simp [h1, h2, min_comm]⟩ e

private lemma edgeWeightOfInp_eq {V : Type*} {G : SimpleGraph V} {id : V → ℕ}
    (hid : Function.Injective id) {w : Sym2 V → ℕ} {inp : V → (ℕ → ℕ)}
    (hinp : ∀ u v, G.Adj u v → inp u (id v) = w s(u, v))
    {e : Sym2 V} (he : e ∈ G.edgeSet) :
    edgeWeightOfInp id inp e = w e := by
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeSet.mp he
    have hne : id u ≠ id v := fun h => G.ne_of_adj huv (hid h)
    dsimp only [edgeWeightOfInp, Sym2.lift_mk]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp only [hlt, ↓reduceIte]; exact hinp u v huv
    · have hnl : ¬ id u < id v := not_lt_of_gt hgt
      simp only [hnl, hgt, ↓reduceIte]
      rw [hinp v u huv.symm, Sym2.eq_swap]

/-- If no vertex in `L` lies within distance `2 * J + 1` of `u`, then `carveList` along `L` does
not alter membership of any edge `s(u, v)` in either `A` or `S`. -/
private lemma carveList_unchanged_of_far {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {id : V → ℕ} {w : Sym2 V → ℕ} {J : ℕ} {ε : ℝ}
    {u v : V} {L : List V}
    (hfar : ∀ z ∈ L, ((2 * J + 2 : ℕ) : ℕ∞) < G.edist u z)
    (A S : Finset (Sym2 V)) :
    let r := carveList G id w J ε (A, S) L
    (s(u, v) ∈ r.1 ↔ s(u, v) ∈ A) ∧ (s(u, v) ∈ r.2 ↔ s(u, v) ∈ S) := by
  induction L generalizing A S with
  | nil => exact ⟨Iff.rfl, Iff.rfl⟩
  | cons z zs ih =>
    have hz : ((2 * J + 2 : ℕ) : ℕ∞) < G.edist u z := hfar z List.mem_cons_self
    have hzs : ∀ x ∈ zs, ((2 * J + 2 : ℕ) : ℕ∞) < G.edist u x :=
      fun x hx => hfar x (List.mem_cons_of_mem _ hx)
    have hnotB : s(u, v) ∉ ballEdges G A z (carveRadius G w J ε A z) := by
      intro hmem
      rw [mem_ballEdges_iff] at hmem
      have hr := (carveRadius_bounds G w J ε A z).2
      have hdu : G.edist u z ≤ ((2 * J + 2 : ℕ) : ℕ∞) := by
        rw [SimpleGraph.edist_comm]
        exact (hmem.2 u (by simp)).trans (Nat.cast_le.mpr (by omega))
      exact not_lt_of_ge hdu hz
    have hnotC : s(u, v) ∉ (if ballOptWeight G w A z 1 = 0 then ∅
        else ballOptCover G id w A z (carveRadius G w J ε A z)) := by
      split_ifs with h0
      · exact Finset.notMem_empty _
      · intro hmem
        have hvc := (ballOptCover_spec G id w A z (carveRadius G w J ε A z)).1
        rw [mem_validBallCovers_iff] at hvc
        have hbe := mem_ballEdges_iff.mp (hvc.1 hmem)
        have hr := (carveRadius_bounds G w J ε A z).2
        have hdu : G.edist u z ≤ ((2 * J + 2 : ℕ) : ℕ∞) := by
          rw [SimpleGraph.edist_comm]
          exact (hbe.2 u (by simp)).trans (Nat.cast_le.mpr (by omega))
        exact not_lt_of_ge hdu hz
    obtain ⟨h1, h2⟩ := ih hzs (A \ ballEdges G A z (carveRadius G w J ε A z))
      (S ∪ if ballOptWeight G w A z 1 = 0 then ∅
        else ballOptCover G id w A z (carveRadius G w J ε A z))
    rw [carveList_cons,
      show carveAt G id w J ε (A, S) z =
        ((carveAt G id w J ε (A, S) z).1, (carveAt G id w J ε (A, S) z).2) from rfl,
      carveAt_fst, carveAt_snd]
    dsimp only
    rw [h1, h2, Finset.mem_sdiff, Finset.mem_union]
    exact ⟨by simp [hnotB], by simp [hnotC]⟩

/-- Transport of `carveList` over matching vertex lists inside a `BallIso D` ball. -/
private lemma carveList_ballIso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {Input : Type}
    {D J : ℕ} {ε : ℝ}
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {id₁ : V₁ → ℕ} {inp₁ : V₁ → Input} {u₁ : V₁}
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj] {id₂ : V₂ → ℕ} {inp₂ : V₂ → Input} {u₂ : V₂}
    (hid₁ : Function.Injective id₁) (hid₂ : Function.Injective id₂)
    {w₁ : Sym2 V₁ → ℕ} {w₂ : Sym2 V₂ → ℕ}
    (e : BallIso (D + (2 * J + 2)) G₁ id₁ inp₁ u₁ G₂ id₂ inp₂ u₂)
    (hw : ∀ (x y : {z : V₁ // G₁.edist u₁ z ≤ ((D + (2 * J + 2) : ℕ) : ℕ∞)}),
      G₁.Adj x.1 y.1 → w₁ s(x.1, y.1) = w₂ s((e.toEquiv x).1, (e.toEquiv y).1))
    {L₁ : List V₁} {L₂ : List V₂}
    (hL : List.Forall₂ (fun v₁ v₂ =>
      ∃ (hv₁ : G₁.edist u₁ v₁ ≤ (D : ℕ∞)),
        (e.toEquiv ⟨v₁, hv₁.trans (by exact_mod_cast Nat.le_add_right D (2 * J + 2))⟩).1 = v₂)
      L₁ L₂)
    {A₁ S₁ : Finset (Sym2 V₁)} {A₂ S₂ : Finset (Sym2 V₂)}
    (hA₁_sub : A₁ ⊆ G₁.edgeFinset) (hA₂_sub : A₂ ⊆ G₂.edgeFinset)
    (hA : ∀ (x y : {z : V₁ // G₁.edist u₁ z ≤ ((D + (2 * J + 2) : ℕ) : ℕ∞)}),
      s(x.1, y.1) ∈ A₁ ↔ s((e.toEquiv x).1, (e.toEquiv y).1) ∈ A₂)
    (hS : ∀ (x y : {z : V₁ // G₁.edist u₁ z ≤ ((D + (2 * J + 2) : ℕ) : ℕ∞)}),
      s(x.1, y.1) ∈ S₁ ↔ s((e.toEquiv x).1, (e.toEquiv y).1) ∈ S₂) :
    let r₁ := carveList G₁ id₁ w₁ J ε (A₁, S₁) L₁
    let r₂ := carveList G₂ id₂ w₂ J ε (A₂, S₂) L₂
    (∀ (x y : {z : V₁ // G₁.edist u₁ z ≤ ((D + (2 * J + 2) : ℕ) : ℕ∞)}),
      s(x.1, y.1) ∈ r₁.1 ↔ s((e.toEquiv x).1, (e.toEquiv y).1) ∈ r₂.1) ∧
    (∀ (x y : {z : V₁ // G₁.edist u₁ z ≤ ((D + (2 * J + 2) : ℕ) : ℕ∞)}),
      s(x.1, y.1) ∈ r₁.2 ↔ s((e.toEquiv x).1, (e.toEquiv y).1) ∈ r₂.2) := by
  induction hL generalizing A₁ S₁ A₂ S₂ with
  | nil => exact ⟨hA, hS⟩
  | @cons v₁ v₂ vs₁ vs₂ hv hvs ih =>
    obtain ⟨hv₁, hv₂⟩ := hv
    let e_v : BallIso (2 * J + 2) G₁ id₁ inp₁ v₁ G₂ id₂ inp₂ v₂ :=
      hv₂ ▸ e.restrict v₁ hv₁
    have htri : ∀ (x : {z : V₁ // G₁.edist v₁ z ≤ ((2 * J + 2 : ℕ) : ℕ∞)}),
        G₁.edist u₁ x.1 ≤ ((D + (2 * J + 2) : ℕ) : ℕ∞) := fun x =>
      calc G₁.edist u₁ x.1 ≤ G₁.edist u₁ v₁ + G₁.edist v₁ x.1 := G₁.edist_triangle
        _ ≤ (D : ℕ∞) + ((2 * J + 2 : ℕ) : ℕ∞) := add_le_add hv₁ x.2
        _ = ((D + (2 * J + 2) : ℕ) : ℕ∞) := by push_cast; rfl
    have he_v_eq : ∀ (x : {z : V₁ // G₁.edist v₁ z ≤ ((2 * J + 2 : ℕ) : ℕ∞)}),
        (e_v.toEquiv x).1 = (e.toEquiv ⟨x.1, htri x⟩).1 := fun x =>
      ballIso_cast_center hv₂ (e.restrict v₁ hv₁) x
    have hw_v : ∀ (x y : {z : V₁ // G₁.edist v₁ z ≤ ((2 * J + 2 : ℕ) : ℕ∞)}),
        G₁.Adj x.1 y.1 → w₁ s(x.1, y.1) = w₂ s((e_v.toEquiv x).1, (e_v.toEquiv y).1) := by
      intro x y hxy
      rw [he_v_eq x, he_v_eq y]
      exact hw ⟨x.1, htri x⟩ ⟨y.1, htri y⟩ hxy
    have hA_v : ∀ (x y : {z : V₁ // G₁.edist v₁ z ≤ ((2 * J + 2 : ℕ) : ℕ∞)}),
        s(x.1, y.1) ∈ A₁ ↔ s((e_v.toEquiv x).1, (e_v.toEquiv y).1) ∈ A₂ := by
      intro x y
      rw [he_v_eq x, he_v_eq y]
      exact hA ⟨x.1, htri x⟩ ⟨y.1, htri y⟩
    obtain ⟨hrad, hbe_v, hC_v⟩ :=
      carveAt_ballIso le_rfl hid₁ hid₂ e_v hw_v hA₁_sub hA₂_sub hA_v
    have hA₁' : (carveAt G₁ id₁ w₁ J ε (A₁, S₁) v₁).1 ⊆ G₁.edgeFinset :=
      Finset.sdiff_subset.trans hA₁_sub
    have hA₂' : (carveAt G₂ id₂ w₂ J ε (A₂, S₂) v₂).1 ⊆ G₂.edgeFinset :=
      Finset.sdiff_subset.trans hA₂_sub
    have hball_iff : ∀ (x : {z : V₁ // G₁.edist u₁ z ≤ ((D + (2 * J + 2) : ℕ) : ℕ∞)}),
        G₁.edist v₁ x.1 ≤ ((2 * J + 2 : ℕ) : ℕ∞) ↔
        G₂.edist v₂ (e.toEquiv x).1 ≤ ((2 * J + 2 : ℕ) : ℕ∞) := by
      intro x
      constructor
      · intro hx
        have h := e.edist_le_of_add le_rfl hv₁ hx
        simpa [hv₂] using h
      · intro hx
        have hv₂d : G₂.edist u₂ v₂ ≤ (D : ℕ∞) := by
          rw [← hv₂, ← e.edist_center_eq ⟨v₁, hv₁.trans (by exact_mod_cast Nat.le_add_right D _)⟩]
          exact hv₁
        have h := e.symm.edist_le_of_add le_rfl hv₂d hx
        have hv1_back : (e.symm.toEquiv ⟨v₂, hv₂d.trans
            (by exact_mod_cast Nat.le_add_right D _)⟩).1 = v₁ := by
          have : (⟨v₂, hv₂d.trans (by exact_mod_cast Nat.le_add_right D _)⟩ :
              {z : V₂ // G₂.edist u₂ z ≤ ((D + (2 * J + 2) : ℕ) : ℕ∞)}) =
              e.toEquiv ⟨v₁, hv₁.trans (by exact_mod_cast Nat.le_add_right D _)⟩ :=
            Subtype.ext hv₂.symm
          rw [BallIso.symm_toEquiv, this, Equiv.symm_apply_apply]
        have hx_back : (e.symm.toEquiv (e.toEquiv x)).1 = x.1 := by
          rw [BallIso.symm_toEquiv, Equiv.symm_apply_apply]
        simpa [hv1_back, hx_back] using h
    apply ih hA₁' hA₂'
    · intro x y
      rw [carveAt_fst, carveAt_fst, Finset.mem_sdiff, Finset.mem_sdiff]
      apply and_congr (hA x y)
      apply not_congr
      by_cases hxy : G₁.edist v₁ x.1 ≤ ((2 * J + 2 : ℕ) : ℕ∞) ∧
          G₁.edist v₁ y.1 ≤ ((2 * J + 2 : ℕ) : ℕ∞)
      · have h := hbe_v ⟨x.1, hxy.1⟩ ⟨y.1, hxy.2⟩
        rwa [he_v_eq ⟨x.1, hxy.1⟩, he_v_eq ⟨y.1, hxy.2⟩] at h
      · have h1 : s(x.1, y.1) ∉ ballEdges G₁ A₁ v₁ (carveRadius G₁ w₁ J ε A₁ v₁) := by
          intro hm
          rw [mem_ballEdges_iff] at hm
          have hr := (carveRadius_bounds G₁ w₁ J ε A₁ v₁).2
          exact hxy ⟨(hm.2 x.1 (by simp)).trans (Nat.cast_le.mpr (by omega)),
            (hm.2 y.1 (by simp)).trans (Nat.cast_le.mpr (by omega))⟩
        have h2 : s((e.toEquiv x).1, (e.toEquiv y).1) ∉
            ballEdges G₂ A₂ v₂ (carveRadius G₂ w₂ J ε A₂ v₂) := by
          intro hm
          rw [mem_ballEdges_iff] at hm
          have hr := (carveRadius_bounds G₂ w₂ J ε A₂ v₂).2
          exact hxy ⟨(hball_iff x).mpr ((hm.2 _ (by simp)).trans (Nat.cast_le.mpr (by omega))),
            (hball_iff y).mpr ((hm.2 _ (by simp)).trans (Nat.cast_le.mpr (by omega)))⟩
        simp [h1, h2]
    · intro x y
      simp only [Finset.mem_union]
      apply or_congr (hS x y)
      by_cases hxy : G₁.edist v₁ x.1 ≤ ((2 * J + 2 : ℕ) : ℕ∞) ∧
          G₁.edist v₁ y.1 ≤ ((2 * J + 2 : ℕ) : ℕ∞)
      · have h := hC_v ⟨x.1, hxy.1⟩ ⟨y.1, hxy.2⟩
        rwa [he_v_eq ⟨x.1, hxy.1⟩, he_v_eq ⟨y.1, hxy.2⟩] at h
      · have h1 : s(x.1, y.1) ∉ (if ballOptWeight G₁ w₁ A₁ v₁ 1 = 0 then ∅
            else ballOptCover G₁ id₁ w₁ A₁ v₁ (carveRadius G₁ w₁ J ε A₁ v₁)) := by
          split_ifs with h0
          · exact Finset.notMem_empty _
          · intro hm
            have hvc := (ballOptCover_spec G₁ id₁ w₁ A₁ v₁ (carveRadius G₁ w₁ J ε A₁ v₁)).1
            rw [mem_validBallCovers_iff] at hvc
            have hbe := mem_ballEdges_iff.mp (hvc.1 hm)
            have hr := (carveRadius_bounds G₁ w₁ J ε A₁ v₁).2
            exact hxy ⟨(hbe.2 x.1 (by simp)).trans (Nat.cast_le.mpr (by omega)),
              (hbe.2 y.1 (by simp)).trans (Nat.cast_le.mpr (by omega))⟩
        have h2 : s((e.toEquiv x).1, (e.toEquiv y).1) ∉ (if ballOptWeight G₂ w₂ A₂ v₂ 1 = 0 then ∅
            else ballOptCover G₂ id₂ w₂ A₂ v₂ (carveRadius G₂ w₂ J ε A₂ v₂)) := by
          split_ifs with h0
          · exact Finset.notMem_empty _
          · intro hm
            have hvc := (ballOptCover_spec G₂ id₂ w₂ A₂ v₂ (carveRadius G₂ w₂ J ε A₂ v₂)).1
            rw [mem_validBallCovers_iff] at hvc
            have hbe := mem_ballEdges_iff.mp (hvc.1 hm)
            have hr := (carveRadius_bounds G₂ w₂ J ε A₂ v₂).2
            exact hxy ⟨(hball_iff x).mpr ((hbe.2 _ (by simp)).trans (Nat.cast_le.mpr (by omega))),
              (hball_iff y).mpr ((hbe.2 _ (by simp)).trans (Nat.cast_le.mpr (by omega)))⟩
        simp [h1, h2]

private lemma carveRPow_mul_rgRadius_ge_one (b W : ℕ) (ε : ℝ) :
    1 ≤ carveRPow b W ε * (rgRadius b + 1) :=
  Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by rw [carveRPow_eq]; omega) (Nat.succ_ne_zero _))

private lemma carveColorPhases_fst_subset {W' : Type*} [Fintype W'] [DecidableEq W']
    (b W : ℕ) (ε : ℝ) (G' : SimpleGraph W') [DecidableRel G'.Adj]
    (id' : W' → ℕ) (w' : Sym2 W' → ℕ) (k : ℕ) :
    (carveColorPhases b W ε G' id' w' k).1 ⊆ G'.edgeFinset := by
  have hlist : ∀ (L : List W') (A S : Finset (Sym2 W')), A ⊆ G'.edgeFinset →
      (carveList G' id' w' (carveJMax b W ε) ε (A, S) L).1 ⊆ G'.edgeFinset := by
    intro L
    induction L with
    | nil => intro A _ hA; exact hA
    | cons x xs ih => intro A S hA; exact ih _ _ (Finset.sdiff_subset.trans hA)
  induction k with
  | zero => exact Finset.Subset.rfl
  | succ k ih => exact hlist _ _ _ ih

private lemma carveColorPhases_snd_subset {W' : Type*} [Fintype W'] [DecidableEq W']
    (b W : ℕ) (ε : ℝ) (G' : SimpleGraph W') [DecidableRel G'.Adj]
    (id' : W' → ℕ) (w' : Sym2 W' → ℕ) (k : ℕ) :
    (carveColorPhases b W ε G' id' w' k).2 ⊆ G'.edgeFinset := by
  have hlist : ∀ (L : List W') (A S : Finset (Sym2 W')),
      A ⊆ G'.edgeFinset → S ⊆ G'.edgeFinset →
      (carveList G' id' w' (carveJMax b W ε) ε (A, S) L).2 ⊆ G'.edgeFinset := by
    intro L
    induction L with
    | nil => intro _ _ _ hS; exact hS
    | cons z zs ihL =>
      intro A S hA hS
      apply ihL _ _ (Finset.sdiff_subset.trans hA)
      refine Finset.union_subset hS ?_
      split_ifs with h0
      · exact Finset.empty_subset _
      · have hvc := (ballOptCover_spec G' id' w' A z
          (carveRadius G' w' (carveJMax b W ε) ε A z)).1
        rw [mem_validBallCovers_iff] at hvc
        exact (hvc.1.trans (ballEdges_subset _ _ _ _)).trans hA
  induction k with
  | zero => exact Finset.empty_subset _
  | succ k ihk => exact hlist _ _ _ (carveColorPhases_fst_subset b W ε G' id' w' k) ihk

private lemma colorClassVerts_filter_map_id {W' : Type*} [Fintype W']
    {b R_p m : ℕ} (G' : SimpleGraph W') (id' : W' → ℕ) (hid' : Function.Injective id')
    (K' : Set W') [DecidablePred (· ∈ K')]
    (hKsub : ∀ w ∈ K', rgDecompColor b (distPower G' R_p) id' w = m) :
    ((colorClassVerts b R_p G' id' m).filter fun x => decide (x ∈ K')).map id' =
      ((Finset.univ.filter fun w : W' => w ∈ K').image id').sort (· ≤ ·) := by
  have hnd_L : (((colorClassVerts b R_p G' id' m).filter fun x =>
      decide (x ∈ K')).map id').Nodup := by
    rw [List.nodup_map_iff hid']
    apply List.Nodup.filter
    dsimp only [colorClassVerts]
    apply List.Nodup.filterMap _ (Finset.sort_nodup _ _)
    intro a b' c ha hb
    split_ifs at ha hb with h1 h2
    · rw [Option.mem_some_iff] at ha hb
      rw [← (Classical.choose_spec h1).2, ← (Classical.choose_spec h2).2, ha, hb]
    · simp at hb
    · simp at ha
    · simp at ha
  have hperm : (((colorClassVerts b R_p G' id' m).filter fun x =>
      decide (x ∈ K')).map id').Perm
      (((Finset.univ.filter fun w : W' => w ∈ K').image id').sort (· ≤ ·)) := by
    refine (List.perm_ext_iff_of_nodup hnd_L (Finset.sort_nodup _ _)).mpr fun k => ?_
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq,
      mem_colorClassVerts_iff hid', Finset.mem_sort, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, ⟨_, hwK⟩, rfl⟩; exact ⟨w, hwK, rfl⟩
    · rintro ⟨w, hwK, rfl⟩; exact ⟨w, ⟨hKsub w hwK, hwK⟩, rfl⟩
  have hsubl : (((colorClassVerts b R_p G' id' m).filter fun x =>
      decide (x ∈ K')).map id').Pairwise (· ≤ ·) := by
    have hp : ((colorClassVerts b R_p G' id' m).map id').Pairwise (· ≤ ·) := by
      dsimp only [colorClassVerts]
      set S := Finset.univ.filter fun v : W' =>
        rgDecompColor b (distPower G' R_p) id' v = m
      let _ := Classical.decPred (fun k : ℕ => ∃ v ∈ S, id' v = k)
      have hmap : (((S.image id').sort (· ≤ ·)).filterMap fun k =>
          if h : ∃ v ∈ S, id' v = k then some (Classical.choose h) else none).map id' =
          (S.image id').sort (· ≤ ·) := by
        have hsub : ∀ l : List ℕ, (∀ k ∈ l, ∃ v ∈ S, id' v = k) →
            (l.filterMap fun k =>
              if h : ∃ v ∈ S, id' v = k then some (Classical.choose h) else none).map id' = l := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons a t iht =>
            intro hall
            have ha := hall a List.mem_cons_self
            simp only [List.filterMap_cons, ha, ↓reduceDIte, List.map_cons,
              (Classical.choose_spec ha).2, iht (fun k hk => hall k (List.mem_cons_of_mem _ hk))]
        exact hsub _ fun k hk => by
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort (· ≤ ·)).mp hk)
          exact ⟨v, hv, rfl⟩
      rw [hmap]
      exact Finset.pairwise_sort _ _
    exact hp.sublist (List.Sublist.map id' List.filter_sublist)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    hsubl (Finset.pairwise_sort _ _) hperm

/-- Color-phase locality induction: after `m` color phases, membership of any edge incident to `u`
in `(carveColorPhases b W ε G id w m).1` and `.2` is invariant under
`BallIso (carveRPow b W ε * (rgRadius b + 1) + m * (carvePhaseDiam b W ε + 1))`. -/
private lemma carveColorPhases_ballIso {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {Input : Type}
    {b W : ℕ} (hb : 1 ≤ b) {ε : ℝ}
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj] {id₁ : V₁ → ℕ} {inp₁ : V₁ → Input}
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj] {id₂ : V₂ → ℕ} {inp₂ : V₂ → Input}
    (hid₁ : Function.Injective id₁) (hid₂ : Function.Injective id₂)
    (hid₁_lt : ∀ v, id₁ v < 2 ^ b) (hid₂_lt : ∀ v, id₂ v < 2 ^ b)
    {w₁ : Sym2 V₁ → ℕ} {w₂ : Sym2 V₂ → ℕ}
    (hw_local : ∀ {r : ℕ} {c₁ : V₁} {c₂ : V₂} (e : BallIso r G₁ id₁ inp₁ c₁ G₂ id₂ inp₂ c₂)
      (x y : {z : V₁ // G₁.edist c₁ z ≤ (r : ℕ∞)}),
      G₁.Adj x.1 y.1 → w₁ s(x.1, y.1) = w₂ s((e.toEquiv x).1, (e.toEquiv y).1)) :
    ∀ m (u₁ : V₁) (u₂ : V₂)
      (e : BallIso (carveRPow b W ε * (rgRadius b + 1) + m * (carvePhaseDiam b W ε + 1))
        G₁ id₁ inp₁ u₁ G₂ id₂ inp₂ u₂)
      (v₁ : V₁) (hv₁ : G₁.edist u₁ v₁ ≤ (1 : ℕ∞)),
      let L := carveRPow b W ε * (rgRadius b + 1) + m * (carvePhaseDiam b W ε + 1)
      have hL1 : 1 ≤ L := by
        have h1 := carveRPow_mul_rgRadius_ge_one b W ε
        dsimp only [L]; omega
      let v₂ := (e.toEquiv ⟨v₁, hv₁.trans (Nat.cast_le.mpr hL1)⟩).1
      (s(u₁, v₁) ∈ (carveColorPhases b W ε G₁ id₁ w₁ m).1 ↔
        s(u₂, v₂) ∈ (carveColorPhases b W ε G₂ id₂ w₂ m).1) ∧
      (s(u₁, v₁) ∈ (carveColorPhases b W ε G₁ id₁ w₁ m).2 ↔
        s(u₂, v₂) ∈ (carveColorPhases b W ε G₂ id₂ w₂ m).2) := by
  set J := carveJMax b W ε
  set R_c := carveRMax b W ε
  set R_p := carveRPow b W ε
  set D_p := carvePhaseDiam b W ε
  set L0 := R_p * (rgRadius b + 1)
  have hL0_ge1 : 1 ≤ L0 := carveRPow_mul_rgRadius_ge_one b W ε
  have hnd₁ := isNetworkDecomposition_iff.mp
    (rgDecomp_isNetworkDecomposition hb (distPower G₁ R_p) hid₁ hid₁_lt)
  have hnd₂ := isNetworkDecomposition_iff.mp
    (rgDecomp_isNetworkDecomposition hb (distPower G₂ R_p) hid₂ hid₂_lt)
  intro m
  induction m with
  | zero =>
    intro u₁ u₂ e v₁ hv₁
    simp only [carveColorPhases, SimpleGraph.mem_edgeFinset, Finset.notMem_empty]
    refine ⟨?_, trivial⟩
    have h1 := carveRPow_mul_rgRadius_ge_one b W ε
    have h := e.map_adj ⟨u₁, by simp⟩ ⟨v₁, hv₁.trans (Nat.cast_le.mpr (by omega))⟩
    simpa [e.map_center] using h
  | succ m ih =>
    intro u₁ u₂ e v₁ hv₁
    have hLsucc_ge1 :
        1 ≤ carveRPow b W ε * (rgRadius b + 1) + (m + 1) * (carvePhaseDiam b W ε + 1) := by
      have h1 := carveRPow_mul_rgRadius_ge_one b W ε; omega
    set Lm := L0 + m * (D_p + 1)
    have hL_eq : L0 + (m + 1) * (D_p + 1) = (D_p + 1) + Lm := by simp only [Lm]; ring
    let e' : BallIso ((D_p + 1) + Lm) G₁ id₁ inp₁ u₁ G₂ id₂ inp₂ u₂ := hL_eq ▸ e
    have he'_val : ∀ (z : V₁) (hz : G₁.edist u₁ z ≤ ((L0 + (m + 1) * (D_p + 1) : ℕ) : ℕ∞)),
        (e'.toEquiv ⟨z, hL_eq ▸ hz⟩).1 = (e.toEquiv ⟨z, hz⟩).1 := fun z hz =>
      ballIso_cast_val hL_eq e z hz
    have he'_center : (e'.toEquiv ⟨u₁, by simp⟩).1 = u₂ := e'.map_center
    -- Every vertex `x` in `B_{G₁}(u₁, D_p)` inherits `BallIso Lm` and hence same `(color, cid)` and
    -- same `A_m, S_m` membership on all incident edges.
    have hLm_ge : L0 ≤ Lm := Nat.le_add_right _ _
    have hcol_eq : ∀ (x : V₁) (hx : G₁.edist u₁ x ≤ (D_p : ℕ∞)),
        let hx' : G₁.edist u₁ x ≤ (((D_p + 1) + Lm : ℕ) : ℕ∞) :=
          hx.trans (by exact_mod_cast (show D_p ≤ (D_p + 1) + Lm by omega))
        rgDecompColor b (distPower G₁ R_p) id₁ x =
          rgDecompColor b (distPower G₂ R_p) id₂ (e'.toEquiv ⟨x, hx'⟩).1 ∧
        rgDecompCid b (distPower G₁ R_p) id₁ x =
          rgDecompCid b (distPower G₂ R_p) id₂ (e'.toEquiv ⟨x, hx'⟩).1 := by
      intro x hx hx'
      have e_x : BallIso Lm G₁ id₁ inp₁ x G₂ id₂ inp₂ (e'.toEquiv ⟨x, hx'⟩).1 :=
        e'.restrict x (hx.trans (by exact_mod_cast Nat.le_succ D_p))
      have e_x0 : BallIso L0 G₁ id₁ inp₁ x G₂ id₂ inp₂ (e'.toEquiv ⟨x, hx'⟩).1 := by
        have hsum : Lm = (Lm - L0) + L0 := by omega
        have e_x' : BallIso ((Lm - L0) + L0) G₁ id₁ inp₁ x G₂ id₂ inp₂ (e'.toEquiv ⟨x, hx'⟩).1 :=
          hsum ▸ e_x
        have hres := e_x'.restrict x (by simp)
        have hmc : (e_x'.toEquiv ⟨x, by simp⟩).1 = (e'.toEquiv ⟨x, hx'⟩).1 := e_x'.map_center
        exact hmc ▸ hres
      exact rgDecomp_ballIso b hid₁ hid₂ (e_x0.distPowerIso R_p (rgRadius b))
    have hAS_eq : ∀ (x y : {z : V₁ // G₁.edist u₁ z ≤ (D_p : ℕ∞)}),
        let x' : {z : V₁ // G₁.edist u₁ z ≤ (((D_p + 1) + Lm : ℕ) : ℕ∞)} :=
          ⟨x.1, x.2.trans (by exact_mod_cast (show D_p ≤ (D_p + 1) + Lm by omega))⟩
        let y' : {z : V₁ // G₁.edist u₁ z ≤ (((D_p + 1) + Lm : ℕ) : ℕ∞)} :=
          ⟨y.1, y.2.trans (by exact_mod_cast (show D_p ≤ (D_p + 1) + Lm by omega))⟩
        (s(x.1, y.1) ∈ (carveColorPhases b W ε G₁ id₁ w₁ m).1 ↔
          s((e'.toEquiv x').1, (e'.toEquiv y').1) ∈ (carveColorPhases b W ε G₂ id₂ w₂ m).1) ∧
        (s(x.1, y.1) ∈ (carveColorPhases b W ε G₁ id₁ w₁ m).2 ↔
          s((e'.toEquiv x').1, (e'.toEquiv y').1) ∈ (carveColorPhases b W ε G₂ id₂ w₂ m).2) := by
      intro x y x' y'
      by_cases hadj : G₁.Adj x.1 y.1
      · let e_x : BallIso Lm G₁ id₁ inp₁ x.1 G₂ id₂ inp₂ (e'.toEquiv x').1 :=
          e'.restrict x.1 (x.2.trans (by exact_mod_cast Nat.le_succ D_p))
        have hxy1 : G₁.edist x.1 y.1 ≤ (1 : ℕ∞) :=
          le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr hadj)
        have h := ih x.1 (e'.toEquiv x').1 e_x y.1 hxy1
        have hy_eq : (e_x.toEquiv ⟨y.1, hxy1.trans (Nat.cast_le.mpr (by omega))⟩).1 =
            (e'.toEquiv y').1 := rfl
        simpa [hy_eq] using h
      · have hadj₂ : ¬ G₂.Adj (e'.toEquiv x').1 (e'.toEquiv y').1 := fun h =>
          hadj ((e'.map_adj x' y').mpr h)
        have hnot1A : s(x.1, y.1) ∉ (carveColorPhases b W ε G₁ id₁ w₁ m).1 := fun hm =>
          hadj (G₁.mem_edgeSet.mp (G₁.mem_edgeFinset.mp
            (carveColorPhases_fst_subset b W ε G₁ id₁ w₁ m hm)))
        have hnot2A : s((e'.toEquiv x').1, (e'.toEquiv y').1) ∉
            (carveColorPhases b W ε G₂ id₂ w₂ m).1 := fun hm =>
          hadj₂ (G₂.mem_edgeSet.mp (G₂.mem_edgeFinset.mp
            (carveColorPhases_fst_subset b W ε G₂ id₂ w₂ m hm)))
        have hnot1S : s(x.1, y.1) ∉ (carveColorPhases b W ε G₁ id₁ w₁ m).2 := fun hm =>
          hadj (G₁.mem_edgeSet.mp (G₁.mem_edgeFinset.mp
            (carveColorPhases_snd_subset b W ε G₁ id₁ w₁ m hm)))
        have hnot2S : s((e'.toEquiv x').1, (e'.toEquiv y').1) ∉
            (carveColorPhases b W ε G₂ id₂ w₂ m).2 := fun hm =>
          hadj₂ (G₂.mem_edgeSet.mp (G₂.mem_edgeFinset.mp
            (carveColorPhases_snd_subset b W ε G₂ id₂ w₂ m hm)))
        simp [hnot1A, hnot2A, hnot1S, hnot2S]
    -- Case split: does any vertex of color `m` lie within distance `R_c + 1 = 2 * J + 2` of `u₁`?
    have hRc : R_c + 1 = 2 * J + 2 := by dsimp only [R_c, J]; rw [carveRMax_eq]
    by_cases hhit : ∃ z₀ : V₁, G₁.edist u₁ z₀ ≤ ((2 * J + 2 : ℕ) : ℕ∞) ∧
        rgDecompColor b (distPower G₁ R_p) id₁ z₀ = m
    · obtain ⟨z₀₁, hz₀₁d, hz₀₁col⟩ := hhit
      set c₀ := rgDecompCid b (distPower G₁ R_p) id₁ z₀₁
      let K₁ : Set V₁ := {w | rgDecompColor b (distPower G₁ R_p) id₁ w = m ∧
        rgDecompCid b (distPower G₁ R_p) id₁ w = c₀}
      let K₂ : Set V₂ := {w | rgDecompColor b (distPower G₂ R_p) id₂ w = m ∧
        rgDecompCid b (distPower G₂ R_p) id₂ w = c₀}
      set D_cl := 6 * b ^ 3 * R_p + (2 * J + 2)
      have hDp_eq : D_p = D_cl + (2 * J + 2) := by
        dsimp only [D_p, D_cl, R_p, R_c, J]; rw [carvePhaseDiam_eq, carveRMax_eq]; ring
      -- Every `w ∈ K₁` lies at `G₁`-distance `≤ D_cl` from `u₁`.
      have hK₁_ball : ∀ w ∈ K₁, G₁.edist u₁ w ≤ (D_cl : ℕ∞) := by
        intro w hw
        have hdH := hnd₁.2.2 z₀₁ w (hz₀₁col.trans hw.1.symm) hw.2.symm
        have hdG := BallIso.edist_le_mul_of_edist_distPower_le hdH
        calc G₁.edist u₁ w ≤ G₁.edist u₁ z₀₁ + G₁.edist z₀₁ w := G₁.edist_triangle
          _ ≤ ((2 * J + 2 : ℕ) : ℕ∞) + ((R_p * (6 * b ^ 3) : ℕ) : ℕ∞) := add_le_add hz₀₁d hdG
          _ = (D_cl : ℕ∞) := by dsimp only [D_cl]; push_cast; ring
      -- Similarly `z₀₂ := e' z₀₁ ∈ K₂`, so every `w ∈ K₂` lies at `G₂`-distance `≤ D_cl` from `u₂`.
      have hz₀₁_Dp : G₁.edist u₁ z₀₁ ≤ (D_p : ℕ∞) :=
        hz₀₁d.trans (Nat.cast_le.mpr (by omega))
      let z₀₂ := (e'.toEquiv ⟨z₀₁, hz₀₁_Dp.trans
        (by exact_mod_cast (show D_p ≤ (D_p + 1) + Lm by omega))⟩).1
      have hz₀₂d : G₂.edist u₂ z₀₂ ≤ ((2 * J + 2 : ℕ) : ℕ∞) := by
        rw [← e'.edist_center_eq ⟨z₀₁, _⟩]; exact hz₀₁d
      have hz₀₂K : z₀₂ ∈ K₂ := by
        obtain ⟨hc, hcid⟩ := hcol_eq z₀₁ hz₀₁_Dp
        exact ⟨hc.symm.trans hz₀₁col, hcid.symm⟩
      have hK₂_ball : ∀ w ∈ K₂, G₂.edist u₂ w ≤ (D_cl : ℕ∞) := by
        intro w hw
        have hdH := hnd₂.2.2 z₀₂ w (hz₀₂K.1.trans hw.1.symm) (hz₀₂K.2.trans hw.2.symm)
        have hdG := BallIso.edist_le_mul_of_edist_distPower_le hdH
        calc G₂.edist u₂ w ≤ G₂.edist u₂ z₀₂ + G₂.edist z₀₂ w := G₂.edist_triangle
          _ ≤ ((2 * J + 2 : ℕ) : ℕ∞) + ((R_p * (6 * b ^ 3) : ℕ) : ℕ∞) := add_le_add hz₀₂d hdG
          _ = (D_cl : ℕ∞) := by dsimp only [D_cl]; push_cast; ring
      -- Any color-`m` vertex outside `K` is at distance `> R_p = 2*(2*J+1)+3` from every `w ∈ K`.
      have hfar₁ : ∀ x ∈ colorClassVerts b R_p G₁ id₁ m, x ∉ K₁ → ∀ w ∈ K₁,
          ((2 * (2 * J + 1) + 3 : ℕ) : ℕ∞) < G₁.edist w x := by
        intro x hx hnot w hw
        have hxcol : rgDecompColor b (distPower G₁ R_p) id₁ x = m :=
          (mem_colorClassVerts_iff hid₁).mp hx
        have hne : w ≠ x := fun h => hnot (h ▸ hw)
        have hnot_adj : ¬ (distPower G₁ R_p).Adj w x := fun hadj =>
          hnot ⟨hxcol, (hnd₁.2.1 w x hadj (hw.1.trans hxcol.symm)).symm.trans hw.2⟩
        rw [distPower_adj] at hnot_adj
        push Not at hnot_adj
        have hlt := hnot_adj hne
        have heqR : R_p = 2 * (2 * J + 1) + 3 := by
          dsimp only [R_p, J]; rw [carveRPow_eq, carveRMax_eq]
        exact heqR ▸ hlt
      have hfar₂ : ∀ x ∈ colorClassVerts b R_p G₂ id₂ m, x ∉ K₂ → ∀ w ∈ K₂,
          ((2 * (2 * J + 1) + 3 : ℕ) : ℕ∞) < G₂.edist w x := by
        intro x hx hnot w hw
        have hxcol : rgDecompColor b (distPower G₂ R_p) id₂ x = m :=
          (mem_colorClassVerts_iff hid₂).mp hx
        have hne : w ≠ x := fun h => hnot (h ▸ hw)
        have hnot_adj : ¬ (distPower G₂ R_p).Adj w x := fun hadj =>
          hnot ⟨hxcol, (hnd₂.2.1 w x hadj (hw.1.trans hxcol.symm)).symm.trans hw.2⟩
        rw [distPower_adj] at hnot_adj
        push Not at hnot_adj
        have hlt := hnot_adj hne
        have heqR : R_p = 2 * (2 * J + 1) + 3 := by
          dsimp only [R_p, J]; rw [carveRPow_eq, carveRMax_eq]
        exact heqR ▸ hlt
      -- Restrict `e'` to a `BallIso D_p = BallIso (D_cl + (2*J+2))` around `u₁, u₂`.
      have hsum_Dp : (D_p + 1) + Lm = (1 + Lm) + D_p := by ring
      let e'' : BallIso ((1 + Lm) + D_p) G₁ id₁ inp₁ u₁ G₂ id₂ inp₂ u₂ := hsum_Dp ▸ e'
      have hmc : (e''.toEquiv ⟨u₁, by simp⟩).1 = u₂ := e''.map_center
      let e_Dp0 : BallIso D_p G₁ id₁ inp₁ u₁ G₂ id₂ inp₂ u₂ := hmc ▸ e''.restrict u₁ (by simp)
      let e_Dp : BallIso (D_cl + (2 * J + 2)) G₁ id₁ inp₁ u₁ G₂ id₂ inp₂ u₂ := hDp_eq ▸ e_Dp0
      have he_Dp_val : ∀ (z : V₁) (hz : G₁.edist u₁ z ≤ ((D_cl + (2 * J + 2) : ℕ) : ℕ∞)),
          (e_Dp.toEquiv ⟨z, hz⟩).1 = (e'.toEquiv ⟨z, hz.trans
            (by exact_mod_cast (show D_cl + (2 * J + 2) ≤ (D_p + 1) + Lm by omega))⟩).1 := by
        intro z hz
        have h1 : (e_Dp.toEquiv ⟨z, hz⟩).1 = (e_Dp0.toEquiv ⟨z, hDp_eq.symm ▸ hz⟩).1 :=
          ballIso_cast_val hDp_eq e_Dp0 z (hDp_eq.symm ▸ hz)
        have h2 : (e_Dp0.toEquiv ⟨z, hDp_eq.symm ▸ hz⟩).1 =
            ((e''.restrict u₁ (by simp)).toEquiv ⟨z, hDp_eq.symm ▸ hz⟩).1 :=
          ballIso_cast_center hmc (e''.restrict u₁ (by simp)) ⟨z, hDp_eq.symm ▸ hz⟩
        have h3 : ((e''.restrict u₁ (by simp)).toEquiv ⟨z, hDp_eq.symm ▸ hz⟩).1 =
            (e''.toEquiv ⟨z, hsum_Dp ▸ (hz.trans
              (by exact_mod_cast (show D_cl + (2 * J + 2) ≤ (D_p + 1) + Lm by omega)))⟩).1 := rfl
        rw [h1, h2, h3]
        exact ballIso_cast_val hsum_Dp e' z _
      -- Filtered cluster lists `(colorClassVerts ... m).filter (· ∈ K)` match 1:1 via `e_Dp`!
      let L₁ := (colorClassVerts b R_p G₁ id₁ m).filter fun x => decide (x ∈ K₁)
      let L₂ := (colorClassVerts b R_p G₂ id₂ m).filter fun x => decide (x ∈ K₂)
      have hL_ids : L₁.map id₁ = L₂.map id₂ := by
        rw [colorClassVerts_filter_map_id G₁ id₁ hid₁ K₁ (fun _ h => h.1),
          colorClassVerts_filter_map_id G₂ id₂ hid₂ K₂ (fun _ h => h.1)]
        congr 1
        ext k
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨w, hwK, rfl⟩
          have hwD : G₁.edist u₁ w ≤ (D_p : ℕ∞) :=
            (hK₁_ball w hwK).trans (Nat.cast_le.mpr (by omega))
          have hw' : G₁.edist u₁ w ≤ (((D_p + 1) + Lm : ℕ) : ℕ∞) :=
            hwD.trans (by exact_mod_cast (show D_p ≤ (D_p + 1) + Lm by omega))
          obtain ⟨hc, hcid⟩ := hcol_eq w hwD
          exact ⟨(e'.toEquiv ⟨w, hw'⟩).1, ⟨hc.symm.trans hwK.1, hcid.symm.trans hwK.2⟩,
            (e'.map_id ⟨w, hw'⟩).symm⟩
        · rintro ⟨w₂, hw₂K, rfl⟩
          have hw₂D : G₂.edist u₂ w₂ ≤ (D_p : ℕ∞) :=
            (hK₂_ball w₂ hw₂K).trans (Nat.cast_le.mpr (by omega))
          have hw₂' : G₂.edist u₂ w₂ ≤ (((D_p + 1) + Lm : ℕ) : ℕ∞) :=
            hw₂D.trans (by exact_mod_cast (show D_p ≤ (D_p + 1) + Lm by omega))
          let w₁ := e'.toEquiv.symm ⟨w₂, hw₂'⟩
          have hew : (e'.toEquiv w₁).1 = w₂ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
          have hw₁D : G₁.edist u₁ w₁.1 ≤ (D_p : ℕ∞) := by
            rw [e'.edist_center_eq w₁, hew]; exact hw₂D
          obtain ⟨hc, hcid⟩ := hcol_eq w₁.1 hw₁D
          have hsub : (e'.toEquiv ⟨w₁.1, hw₁D.trans
              (by exact_mod_cast (show D_p ≤ (D_p + 1) + Lm by omega))⟩).1 = w₂ := hew
          rw [hsub] at hc hcid
          exact ⟨w₁.1, ⟨hc.trans hw₂K.1, hcid.trans hw₂K.2⟩,
            (e'.map_id w₁).trans (congrArg id₂ hew)⟩
      have hL_rel : List.Forall₂ (fun w₁ w₂ =>
          ∃ (hw₁ : G₁.edist u₁ w₁ ≤ (D_cl : ℕ∞)),
            (e_Dp.toEquiv ⟨w₁, hw₁.trans (by exact_mod_cast Nat.le_add_right D_cl (2 * J + 2))⟩).1 =
              w₂) L₁ L₂ := by
        have hmem₁ : ∀ w ∈ L₁, w ∈ K₁ := fun w hw => by
          simpa [L₁] using (List.mem_filter.mp hw).2
        have hmem₂ : ∀ w ∈ L₂, w ∈ K₂ := fun w hw => by
          simpa [L₂] using (List.mem_filter.mp hw).2
        have haux : ∀ (a : List V₁) (c : List V₂),
            (∀ w ∈ a, w ∈ K₁) → (∀ w ∈ c, w ∈ K₂) → a.map id₁ = c.map id₂ →
            List.Forall₂ (fun w₁ w₂ =>
              ∃ (hw₁ : G₁.edist u₁ w₁ ≤ (D_cl : ℕ∞)),
                (e_Dp.toEquiv ⟨w₁, hw₁.trans
                  (by exact_mod_cast Nat.le_add_right D_cl (2 * J + 2))⟩).1 = w₂) a c := by
          intro a
          induction a with
          | nil =>
            intro c _ _ hmap
            cases c with
            | nil => exact List.Forall₂.nil
            | cons _ _ => simp at hmap
          | cons x xs ihA =>
            intro c ha hc hmap
            cases c with
            | nil => simp at hmap
            | cons y ys =>
              simp only [List.map_cons, List.cons.injEq] at hmap
              refine List.Forall₂.cons ?_ (ihA ys (fun w hw => ha w (List.mem_cons_of_mem _ hw))
                (fun w hw => hc w (List.mem_cons_of_mem _ hw)) hmap.2)
              have hxD : G₁.edist u₁ x ≤ (D_cl : ℕ∞) := hK₁_ball x (ha x List.mem_cons_self)
              refine ⟨hxD, ?_⟩
              apply hid₂
              rw [← e_Dp.map_id ⟨x, hxD.trans (by exact_mod_cast Nat.le_add_right D_cl _)⟩]
              exact hmap.1
        exact haux L₁ L₂ hmem₁ hmem₂ hL_ids
      -- Combine cluster isolation (`carveList_filter_cluster`) + `carveList_ballIso`!
      have hiso₁ := carveList_filter_cluster (G := G₁) (id := id₁) (w := w₁) (J := J) (ε := ε)
        (K := K₁) hfar₁
        (A₁ := (carveColorPhases b W ε G₁ id₁ w₁ m).1)
        (A₂ := (carveColorPhases b W ε G₁ id₁ w₁ m).1)
        (S₁ := (carveColorPhases b W ε G₁ id₁ w₁ m).2)
        (S₂ := (carveColorPhases b W ε G₁ id₁ w₁ m).2)
        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      have hiso₂ := carveList_filter_cluster (G := G₂) (id := id₂) (w := w₂) (J := J) (ε := ε)
        (K := K₂) hfar₂
        (A₁ := (carveColorPhases b W ε G₂ id₂ w₂ m).1)
        (A₂ := (carveColorPhases b W ε G₂ id₂ w₂ m).1)
        (S₁ := (carveColorPhases b W ε G₂ id₂ w₂ m).2)
        (S₂ := (carveColorPhases b W ε G₂ id₂ w₂ m).2)
        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)
      have hnear₁ : NearCluster G₁ (2 * J + 1) K₁ s(u₁, v₁) :=
        ⟨z₀₁, ⟨hz₀₁col, rfl⟩, u₁, by simp, by rw [SimpleGraph.edist_comm]; exact hz₀₁d⟩
      have hv₁_Dp : G₁.edist u₁ v₁ ≤ ((D_cl + (2 * J + 2) : ℕ) : ℕ∞) :=
        hv₁.trans (by exact_mod_cast (show 1 ≤ D_cl + (2 * J + 2) by omega))
      have hv₂_eq : (e_Dp.toEquiv ⟨v₁, hv₁_Dp⟩).1 =
          (e.toEquiv ⟨v₁, hv₁.trans (Nat.cast_le.mpr hLsucc_ge1)⟩).1 :=
        (he_Dp_val v₁ hv₁_Dp).trans (he'_val v₁ _)
      have hnear₂ : NearCluster G₂ (2 * J + 1) K₂
          s(u₂, (e.toEquiv ⟨v₁, hv₁.trans (Nat.cast_le.mpr hLsucc_ge1)⟩).1) :=
        ⟨z₀₂, hz₀₂K, u₂, by simp, by rw [SimpleGraph.edist_comm]; exact hz₀₂d⟩
      have hlist_iso := carveList_ballIso (ε := ε) hid₁ hid₂ e_Dp
        (fun x y hxy => hw_local e_Dp x y hxy)
        hL_rel (carveColorPhases_fst_subset b W ε G₁ id₁ w₁ m)
        (carveColorPhases_fst_subset b W ε G₂ id₂ w₂ m)
        (fun x y => by
          have h := (hAS_eq ⟨x.1, by rw [hDp_eq]; exact x.2⟩ ⟨y.1, by rw [hDp_eq]; exact y.2⟩).1
          rwa [← he_Dp_val x.1 x.2, ← he_Dp_val y.1 y.2] at h)
        (fun x y => by
          have h := (hAS_eq ⟨x.1, by rw [hDp_eq]; exact x.2⟩ ⟨y.1, by rw [hDp_eq]; exact y.2⟩).2
          rwa [← he_Dp_val x.1 x.2, ← he_Dp_val y.1 y.2] at h)
      have hu_Dp_eq : (e_Dp.toEquiv ⟨u₁, by simp⟩).1 = u₂ := e_Dp.map_center
      have h1A := hiso₁.1 s(u₁, v₁) hnear₁
      have h2A := hiso₂.1 s(u₂, (e.toEquiv ⟨v₁, hv₁.trans (Nat.cast_le.mpr hLsucc_ge1)⟩).1) hnear₂
      have h1S := hiso₁.2 s(u₁, v₁) hnear₁
      have h2S := hiso₂.2 s(u₂, (e.toEquiv ⟨v₁, hv₁.trans (Nat.cast_le.mpr hLsucc_ge1)⟩).1) hnear₂
      have hmidA := hlist_iso.1 ⟨u₁, by simp⟩ ⟨v₁, hv₁_Dp⟩
      have hmidS := hlist_iso.2 ⟨u₁, by simp⟩ ⟨v₁, hv₁_Dp⟩
      rw [hu_Dp_eq, hv₂_eq] at hmidA hmidS
      exact ⟨h1A.trans (hmidA.trans h2A.symm), h1S.trans (hmidS.trans h2S.symm)⟩
    · -- No vertex of color `m` lies in `B_{G₁}(u₁, 2 * J + 2)` (nor in `B_{G₂}(u₂, 2 * J + 2)`).
      push Not at hhit
      have hfar₁ : ∀ z ∈ colorClassVerts b R_p G₁ id₁ m, ((2 * J +
        2 : ℕ) : ℕ∞) < G₁.edist u₁ z := by
        intro z hz
        have hcol := (mem_colorClassVerts_iff hid₁).mp hz
        by_contra hle; push Not at hle
        exact hhit z hle hcol
      have hfar₂ : ∀ z ∈ colorClassVerts b R_p G₂ id₂ m, ((2 * J +
        2 : ℕ) : ℕ∞) < G₂.edist u₂ z := by
        intro z hz
        have hcol := (mem_colorClassVerts_iff hid₂).mp hz
        by_contra hle; push Not at hle
        have hz' : G₂.edist u₂ z ≤ (((D_p + 1) + Lm : ℕ) : ℕ∞) :=
          hle.trans (by exact_mod_cast (show 2 * J + 2 ≤ (D_p + 1) + Lm by
            dsimp only [D_p, R_c, J]; rw [carvePhaseDiam_eq, carveRMax_eq]; omega))
        let z₁ := e'.toEquiv.symm ⟨z, hz'⟩
        have hez : (e'.toEquiv z₁).1 = z := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
        have hz₁d : G₁.edist u₁ z₁.1 ≤ ((2 * J + 2 : ℕ) : ℕ∞) := by
          rw [e'.edist_center_eq z₁, hez]; exact hle
        have hz₁Dp : G₁.edist u₁ z₁.1 ≤ (D_p : ℕ∞) :=
          hz₁d.trans (by exact_mod_cast (show 2 * J + 2 ≤ D_p by
            dsimp only [D_p, R_c, J]; rw [carvePhaseDiam_eq, carveRMax_eq]; omega))
        obtain ⟨hc, _⟩ := hcol_eq z₁.1 hz₁Dp
        have hsub : (e'.toEquiv ⟨z₁.1, hz₁Dp.trans
            (by exact_mod_cast (show D_p ≤ (D_p + 1) + Lm by omega))⟩).1 = z := hez
        rw [hsub] at hc
        exact hhit z₁.1 hz₁d (hc.trans hcol)
      have hu₁_unc := carveList_unchanged_of_far (G := G₁) (id := id₁) (w := w₁) (J := J) (ε := ε)
        (v := v₁) hfar₁ (carveColorPhases b W ε G₁ id₁ w₁ m).1
        (carveColorPhases b W ε G₁ id₁ w₁ m).2
      have hu₂_unc := carveList_unchanged_of_far (G := G₂) (id := id₂) (w := w₂) (J := J) (ε := ε)
        (v := (e.toEquiv ⟨v₁, hv₁.trans (Nat.cast_le.mpr hLsucc_ge1)⟩).1) hfar₂
        (carveColorPhases b W ε G₂ id₂ w₂ m).1 (carveColorPhases b W ε G₂ id₂ w₂ m).2
      have hv₁_Dp : G₁.edist u₁ v₁ ≤ (D_p : ℕ∞) :=
        hv₁.trans (by exact_mod_cast (show 1 ≤ D_p by
          dsimp only [D_p, R_c, J]; rw [carvePhaseDiam_eq, carveRMax_eq]; omega))
      have hprev := hAS_eq ⟨u₁, by simp⟩ ⟨v₁, hv₁_Dp⟩
      dsimp only at hprev
      have hu_eq : (e'.toEquiv ⟨u₁, by simp⟩).1 = u₂ := he'_center
      have hv_eq : (e'.toEquiv ⟨v₁, hv₁_Dp.trans
          (by exact_mod_cast (show D_p ≤ (D_p + 1) + Lm by omega))⟩).1 =
          (e.toEquiv ⟨v₁, hv₁.trans (Nat.cast_le.mpr hLsucc_ge1)⟩).1 := he'_val v₁ _
      rw [hu_eq, hv_eq] at hprev
      exact ⟨hu₁_unc.1.trans (hprev.1.trans hu₂_unc.1.symm),
        hu₁_unc.2.trans (hprev.2.trans hu₂_unc.2.symm)⟩

/-- Local edge-selection function computed at node `u` after `b + 1` ball-carving color phases. -/
@[expose] noncomputable def carveVertexOut {V : Type*} [Fintype V] [DecidableEq V]
    (b W : ℕ) (ε : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] (id : V → ℕ)
    (inp : V → (ℕ → ℕ)) (u : V) : ℕ → Bool :=
  let S := (carveColorPhases b W ε G id (edgeWeightOfInp id inp) (b + 1)).2
  let _ := Classical.decPred (fun nbId : ℕ => ∃ v : V, G.Adj u v ∧ id v = nbId ∧ s(u, v) ∈ S)
  fun nbId => decide (∃ v : V, G.Adj u v ∧ id v = nbId ∧ s(u, v) ∈ S)

private lemma selectedEdges_carveVertexOut {V : Type*} [Fintype V] [DecidableEq V]
    (b W : ℕ) (ε : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] {id : V → ℕ}
    (hid : Function.Injective id) (inp : V → (ℕ → ℕ)) :
    selectedEdges G id (carveVertexOut b W ε G id inp) =
      (carveColorPhases b W ε G id (edgeWeightOfInp id inp) (b + 1)).2 := by
  have hsubS : (carveColorPhases b W ε G id (edgeWeightOfInp id inp) (b + 1)).2 ⊆ G.edgeFinset := by
    set J := carveJMax b W ε
    have hsubA : ∀ k,
      (carveColorPhases b W ε G id (edgeWeightOfInp id inp) k).1 ⊆ G.edgeFinset := by
      have hlist : ∀ (L : List V) (A S : Finset (Sym2 V)), A ⊆ G.edgeFinset →
          (carveList G id (edgeWeightOfInp id inp) J ε (A, S) L).1 ⊆ G.edgeFinset := by
        intro L
        induction L with
        | nil => intro A _ hA; exact hA
        | cons x xs ih => intro A S hA; exact ih _ _ (Finset.sdiff_subset.trans hA)
      intro k
      induction k with
      | zero => exact Finset.Subset.rfl
      | succ k ih => exact hlist _ _ _ ih
    have hlistS : ∀ (L : List V) (A S : Finset (Sym2 V)),
        A ⊆ G.edgeFinset → S ⊆ G.edgeFinset →
        (carveList G id (edgeWeightOfInp id inp) J ε (A, S) L).2 ⊆ G.edgeFinset := by
      intro L
      induction L with
      | nil => intro _ _ _ hS; exact hS
      | cons x xs ih =>
        intro A S hA hS
        apply ih _ _ (Finset.sdiff_subset.trans hA)
        refine Finset.union_subset hS ?_
        split_ifs with h0
        · exact Finset.empty_subset _
        · have hvc := (ballOptCover_spec G id (edgeWeightOfInp id inp) A x
            (carveRadius G (edgeWeightOfInp id inp) J ε A x)).1
          rw [mem_validBallCovers_iff] at hvc
          exact (hvc.1.trans (ballEdges_subset _ _ _ _)).trans hA
    have : ∀ k, (carveColorPhases b W ε G id (edgeWeightOfInp id inp) k).2 ⊆ G.edgeFinset := by
      intro k
      induction k with
      | zero => exact Finset.empty_subset _
      | succ k ih => exact hlistS _ _ _ (hsubA k) ih
    exact this (b + 1)
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mk_mem_selectedEdges_iff]
    dsimp only [carveVertexOut]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨_, ⟨v', _, hv', hmem⟩ | ⟨u', _, hu', hmem⟩⟩
      · rwa [hid hv'] at hmem
      · rw [hid hu', Sym2.eq_swap] at hmem; exact hmem
    · intro hmem
      have huv : G.Adj u v := G.mem_edgeFinset.mp (hsubS hmem)
      exact ⟨huv, Or.inl ⟨v, huv, rfl, hmem⟩⟩

end LocalExecution

/-! ### 4. Theorem 2 (`theorem:OnePlusEpsInLOCAL`): Unweighted & Weighted `(1 + ε)`-Approximation -/

section Theorem2

/-- **Theorem 2 (weighted version)** (`theorem:OnePlusEpsInLOCAL`, Section 3):
For any identifier bit-width `b ≥ 1` (`id v < 2 ^ b`, so `b = O(log n)`), positive integer edge
weight bound `W ≥ 1`, and `ε > 0`, there is a deterministic `LOCAL` protocol running in
`T ≤ 2000 * b ^ 7 * ⌈1 / min ε 1⌉ * (2 * b + ⌈log₂ (W + 1)⌉ + 1)` rounds (polynomial in
`log n`, `log W`, and `1 / ε`) that computes a `(1 + ε)`-approximate weighted triangle edge
transversal on every finite simple graph with `b`-bit IDs and edge weights in `{1, ..., W}`. -/
theorem local_weighted_mtet_one_plus_eps_approx.{u}
    (b W : ℕ) (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ (State Msg : Type) (P : LocalProtocol ℕ (ℕ → ℕ) State Msg (ℕ → Bool)) (T : ℕ),
      T ≤ 2000 * b ^ 7 * Nat.ceil (1 / min ε 1) * (2 * b + Nat.clog 2 (W + 1) + 1) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (id : V → ℕ) (_hid : Function.Injective id) (_hid_lt : ∀ v, id v < 2 ^ b)
        (w : Sym2 V → ℕ) (_hw_pos : ∀ e ∈ G.edgeFinset, 1 ≤ w e)
        (_hw_le : ∀ e ∈ G.edgeFinset, w e ≤ W)
        (inp : V → (ℕ → ℕ)) (_hinp : ∀ u v, G.Adj u v → inp u (id v) = w s(u, v)),
        let S := selectedEdges G id (P.run G id inp T)
        IsTriangleEdgeTransversal G S ∧
        ∀ OPT : Finset (Sym2 V), IsTriangleEdgeTransversal G OPT →
          (natEdgeWeight w S : ℝ) ≤ (1 + ε) * (natEdgeWeight w OPT : ℝ) := by
  set T := carveTotalRounds b W ε
  have hT_le : T ≤ 2000 * b ^ 7 * Nat.ceil (1 / min ε 1) * (2 * b + Nat.clog 2 (W + 1) + 1) :=
    carveTotalRounds_le hb hε
  obtain ⟨P, hP⟩ := localProtocol_of_ballIso_bounded.{u} (Input := ℕ → ℕ) (Out := ℕ → Bool) b T
    (fun G _ id inp u => carveVertexOut b W ε G id inp u)
    (fun G _ id inp u => carveVertexOut b W ε G id inp u)
    (fun {V₁ _ _ V₂ _ _} G₁ _ id₁ inp₁ u₁ G₂ _ id₂ inp₂ u₂ hid₁ hid₂ hid₁_lt hid₂_lt e => by
      funext nbId
      dsimp only [carveVertexOut]
      rw [decide_eq_decide]
      have hT1 : 1 ≤ T := by
        have h1 := carveRPow_mul_rgRadius_ge_one b W ε
        dsimp only [T]; rw [carveTotalRounds_eq]; omega
      have hw_loc : ∀ {r : ℕ} {c₁ : V₁} {c₂ : V₂} (f : BallIso r G₁ id₁ inp₁ c₁ G₂ id₂ inp₂ c₂)
          (x y : {z : V₁ // G₁.edist c₁ z ≤ (r : ℕ∞)}),
          G₁.Adj x.1 y.1 →
          edgeWeightOfInp id₁ inp₁ s(x.1, y.1) =
            edgeWeightOfInp id₂ inp₂ s((f.toEquiv x).1, (f.toEquiv y).1) := by
        intro r c₁ c₂ f x y _
        simp only [edgeWeightOfInp, Sym2.lift_mk, f.map_id x, f.map_id y, f.map_inp x, f.map_inp y]
      constructor
      · rintro ⟨v₁, huv₁, hv₁id, hv₁S⟩
        have hd₁ : G₁.edist u₁ v₁ ≤ (1 : ℕ∞) :=
          le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr huv₁)
        have hstep := (carveColorPhases_ballIso hb hid₁ hid₂ hid₁_lt hid₂_lt hw_loc
          (b + 1) u₁ u₂ e v₁ hd₁).2
        let v₂ := (e.toEquiv ⟨v₁, hd₁.trans (Nat.cast_le.mpr hT1)⟩).1
        refine ⟨v₂, ?_, ?_, hstep.mp hv₁S⟩
        · have hadj := (e.map_adj ⟨u₁, by simp⟩ ⟨v₁, hd₁.trans (Nat.cast_le.mpr hT1)⟩).mp huv₁
          simpa [e.map_center] using hadj
        · exact (e.map_id ⟨v₁, hd₁.trans (Nat.cast_le.mpr hT1)⟩).symm.trans hv₁id
      · rintro ⟨v₂, huv₂, hv₂id, hv₂S⟩
        have hd₂ : G₂.edist u₂ v₂ ≤ (1 : ℕ∞) :=
          le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr huv₂)
        let v₁_sub := e.toEquiv.symm ⟨v₂, hd₂.trans (Nat.cast_le.mpr hT1)⟩
        have hev : (e.toEquiv v₁_sub).1 = v₂ := congrArg Subtype.val (Equiv.apply_symm_apply _ _)
        have huv₁ : G₁.Adj u₁ v₁_sub.1 := by
          have h := (e.map_adj ⟨u₁, by simp⟩ v₁_sub).mpr
          rw [e.map_center, hev] at h
          exact h huv₂
        have hd₁ : G₁.edist u₁ v₁_sub.1 ≤ (1 : ℕ∞) :=
          le_of_eq (SimpleGraph.edist_eq_one_iff_adj.mpr huv₁)
        have hstep := (carveColorPhases_ballIso hb hid₁ hid₂ hid₁_lt hid₂_lt hw_loc
          (b + 1) u₁ u₂ e v₁_sub.1 hd₁).2
        change s(u₁, v₁_sub.1) ∈ _ ↔ s(u₂, (e.toEquiv v₁_sub).1) ∈ _ at hstep
        rw [hev] at hstep
        refine ⟨v₁_sub.1, huv₁, (e.map_id v₁_sub).trans (by rw [hev]; exact hv₂id), hstep.mpr hv₂S⟩)
  refine ⟨BallView (ℕ → ℕ), BallView (ℕ → ℕ), P, T, hT_le, ?_⟩
  intro V _ _ G _ id hid hid_lt w hw_pos hw_le inp hinp
  have hrun : P.run G id inp T = carveVertexOut b W ε G id inp := by
    funext u; exact hP G id hid hid_lt inp u
  dsimp only
  rw [hrun, selectedEdges_carveVertexOut b W ε G hid inp]
  -- Replace `edgeWeightOfInp id inp` with `w` on `G.edgeFinset`.
  have hw_eq : ∀ e ∈ G.edgeFinset, edgeWeightOfInp id inp e = w e := fun e he =>
    edgeWeightOfInp_eq hid hinp (G.mem_edgeFinset.mp he)
  have hpos' : ∀ e ∈ G.edgeFinset, 1 ≤ edgeWeightOfInp id inp e := fun e he =>
    (hw_eq e he).symm ▸ hw_pos e he
  have hle' : ∀ e ∈ G.edgeFinset, edgeWeightOfInp id inp e ≤ W := fun e he =>
    (hw_eq e he).symm ▸ hw_le e he
  rw [carveColorPhases_eq_carveList]
  have hnd := isNetworkDecomposition_iff.mp
    (rgDecomp_isNetworkDecomposition hb (distPower G (carveRPow b W ε)) hid hid_lt)
  have hL_all : ∀ v : V, v ∈ (List.range (b + 1)).flatMap
      (colorClassVerts b (carveRPow b W ε) G id) := fun v => by
    rw [List.mem_flatMap]
    exact ⟨rgDecompColor b (distPower G (carveRPow b W ε)) id v,
      List.mem_range.mpr (hnd.1 v), (mem_colorClassVerts_iff hid).mpr rfl⟩
  obtain ⟨hTET, happrox⟩ := carveList_correct hε hid hid_lt hpos' hle' hL_all
  refine ⟨hTET, fun OPT hOPT => ?_⟩
  have hS_wt : natEdgeWeight w
      (carveList G id (edgeWeightOfInp id inp) (carveJMax b W ε) ε (G.edgeFinset, ∅)
        ((List.range (b + 1)).flatMap (colorClassVerts b (carveRPow b W ε) G id))).2 =
      natEdgeWeight (edgeWeightOfInp id inp)
      (carveList G id (edgeWeightOfInp id inp) (carveJMax b W ε) ε (G.edgeFinset, ∅)
        ((List.range (b + 1)).flatMap (colorClassVerts b (carveRPow b W ε) G id))).2 :=
    Finset.sum_congr rfl fun e he =>
      (hw_eq e (G.mem_edgeFinset.mpr (hTET.subset_edgeSet e he))).symm
  have hOPT_wt : natEdgeWeight w OPT = natEdgeWeight (edgeWeightOfInp id inp) OPT :=
    Finset.sum_congr rfl fun e he =>
      (hw_eq e (G.mem_edgeFinset.mpr (hOPT.subset_edgeSet e he))).symm
  rw [hS_wt, hOPT_wt]
  exact happrox OPT hOPT

/-- **Theorem 2** (`theorem:OnePlusEpsInLOCAL`, Section 3):
For any identifier bit-width `b ≥ 1` (`id v < 2 ^ b`, so `b = O(log n)`) and `ε > 0`, there is a
deterministic `LOCAL` protocol running in `T ≤ 2000 * b ^ 7 * ⌈1 / min ε 1⌉ * (2 * b + 2)` rounds
(`poly(log n, 1 / ε)`) that computes a `(1 + ε)`-approximation to the minimum triangle edge
transversal on every finite simple graph with `b`-bit vertex identifiers. -/
theorem local_mtet_one_plus_eps_approx.{u}
    (b : ℕ) (hb : 1 ≤ b) {ε : ℝ} (hε : 0 < ε) :
    ∃ (State Msg : Type) (P : LocalProtocol ℕ Unit State Msg (ℕ → Bool)) (T : ℕ),
      T ≤ 2000 * b ^ 7 * Nat.ceil (1 / min ε 1) * (2 * b + 2) ∧
      ∀ {V : Type u} [Fintype V] [DecidableEq V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (id : V → ℕ) (_hid : Function.Injective id) (_hid_lt : ∀ v, id v < 2 ^ b),
        let S := selectedEdges G id (P.run G id (fun _ => ()) T)
        IsTriangleEdgeTransversal G S ∧
        (S.card : ℝ) ≤ (1 + ε) * (mtetNum G : ℝ) := by
  obtain ⟨State, Msg, Pw, T, hT_le, hPw⟩ := local_weighted_mtet_one_plus_eps_approx.{u} b 1 hb hε
  let P : LocalProtocol ℕ Unit State Msg (ℕ → Bool) :=
    { init := fun uId _ nbs => Pw.init uId (fun _ => 1) nbs
      send := Pw.send
      recv := Pw.recv
      output := Pw.output }
  have hT_bound : T ≤ 2000 * b ^ 7 * Nat.ceil (1 / min ε 1) * (2 * b + 2) := by
    have hlog : Nat.clog 2 (1 + 1) = 1 := by decide
    simpa [hlog] using hT_le
  refine ⟨State, Msg, P, T, hT_bound, ?_⟩
  intro V _ _ G _ id hid hid_lt
  have hst : ∀ r v, P.state G id (fun _ => ()) r v = Pw.state G id (fun _ _ => 1) r v :=
    LocalProtocol.state_eq_of_eq_transitions P Pw G id (fun _ => ()) (fun _ _ => 1)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have hrun : P.run G id (fun _ => ()) T = Pw.run G id (fun _ _ => 1) T := by
    funext v; exact congrArg Pw.output (hst T v)
  dsimp only
  rw [hrun]
  obtain ⟨hTET, happrox⟩ := hPw G id hid hid_lt (fun _ => 1) (fun _ _ => le_rfl)
    (fun _ _ => le_rfl) (fun _ _ => 1) (fun _ _ _ => rfl)
  refine ⟨hTET, ?_⟩
  obtain ⟨OPT, hOPT_min, hOPT_card⟩ := exists_isMinTriangleEdgeTransversal G
  have h1 := happrox OPT hOPT_min.isTET
  rw [natEdgeWeight_one, natEdgeWeight_one, hOPT_card] at h1
  exact h1

end Theorem2

end Papers.arxiv_2402_13985

