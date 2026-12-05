/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2404_00281.TwoBlockPfaffians

/-!
# Planar Grid Crossing Lemma and Positive-Weight Section 4.1 Witnesses

Planar lattice toolkit and positive-weight non-vacuity witnesses for Theorem `\label{thm4.3}`
(`stembridge_Mar29.tex`, lines 680–715, 789–800) of Zong-Jun Yao and Shi-Hao Li, *Non-intersecting
path explanation for block Pfaffians and applications into skew-orthogonal polynomials*
(`arXiv:2404.00281`, `stembridge_Mar29.tex`):

1. **Planar grid `rightUpGrid M N`**: acyclicity (`rightUpGrid_isAcyclic`), walk monotonicity
   (`rightUpGrid_walk_bounds`), planar crossing lemma (`rightUpGrid_cross`), explicit shortest
   lattice walk (`rightUpWalk`), and joint criterion
   `rightUpGrid_isTwoBlockDCompatible_and_separated`.
2. **Positive-weight witnesses**: strictly positive unit-weight realizations on `rightUpGrid 5 5`
   for `r = s = 2` (`exists_twoBlock_ee_fin_two_pos_witness`, `\label{pf1}` and lines 789–800)
   and for all three odd parity classes (`exists_twoBlock_odd_parities_pos_witnesses`,
   repaired `\label{pf4}`).

All declarations live strictly in `namespace Papers.arxiv_2404_00281` under standard Lean axioms.
-/

public section

open scoped BigOperators _root_.Matrix

namespace Papers.arxiv_2404_00281
namespace PathPfaffians

open TauCeti

/-! ### 1. Finite North-East Grid Digraph `rightUpGrid` and Crossing Lemma -/

section GridDigraph

/-- Finite planar `M × N` north-east lattice digraph with horizontal `(+1, 0)` and vertical
`(0, +1)` steps. -/
def rightUpGrid (M N : ℕ) : _root_.Digraph (Fin M × Fin N) where
  Adj a b := (b.1.1 = a.1.1 + 1 ∧ b.2 = a.2) ∨ (b.1 = a.1 ∧ b.2.1 = a.2.1 + 1)

theorem rightUpGrid_adj_iff (M N : ℕ) (a b : Fin M × Fin N) :
    (rightUpGrid M N).Adj a b ↔
      (b.1.1 = a.1.1 + 1 ∧ b.2 = a.2) ∨ (b.1 = a.1 ∧ b.2.1 = a.2.1 + 1) := by rfl

private lemma rightUpGrid_adj_sum_lt {M N : ℕ} {a b : Fin M × Fin N}
    (h : (rightUpGrid M N).Adj a b) : a.1.1 + a.2.1 < b.1.1 + b.2.1 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

/-- `rightUpGrid M N` is acyclic. -/
theorem rightUpGrid_isAcyclic (M N : ℕ) : (rightUpGrid M N).IsAcyclic := by
  have htrans : ∀ {a b : Fin M × Fin N},
      Relation.TransGen (rightUpGrid M N).Adj a b → a.1.1 + a.2.1 < b.1.1 + b.2.1 := by
    intro a b hab
    induction hab with
    | single h => exact rightUpGrid_adj_sum_lt h
    | @tail b c _ hbc ih => exact lt_trans ih (rightUpGrid_adj_sum_lt hbc)
  intro x hx; exact lt_irrefl _ (htrans hx)

/-- Monotonicity of coordinates along any walk in `rightUpGrid M N`. -/
theorem rightUpGrid_walk_bounds {M N : ℕ} {a b : Fin M × Fin N}
    (p : ArrowWalk (rightUpGrid M N).AdjHom a b) {z : Fin M × Fin N} (hz : z ∈ p.vertices) :
    a.1.1 ≤ z.1.1 ∧ z.1.1 ≤ b.1.1 ∧ a.2.1 ≤ z.2.1 ∧ z.2.1 ≤ b.2.1 := by
  let _ : _root_.Quiver (Fin M × Fin N) := ⟨(rightUpGrid M N).AdjHom⟩
  revert z
  induction p with
  | nil =>
    intro z hz
    rw [ArrowWalk.vertices_nil, List.mem_singleton] at hz; subst hz
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
  | @cons m w q e ih =>
    intro z hz
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hz
    have hmb : m.1.1 ≤ w.1.1 ∧ m.2.1 ≤ w.2.1 := by
      rcases e.down with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
    rcases hz with hz | rfl
    · obtain ⟨h1, h2, h3, h4⟩ := ih hz
      exact ⟨h1, h2.trans hmb.1, h3, h4.trans hmb.2⟩
    · have hm := ih (_root_.Quiver.Path.end_mem_vertices q)
      exact ⟨hm.1.trans hmb.1, le_rfl, hm.2.2.1.trans hmb.2, le_rfl⟩

private lemma rightUpGrid_mem_of_aboveLeft {M N : ℕ} {a b : Fin M × Fin N}
    (P : ArrowWalk (rightUpGrid M N).AdjHom a b) :
    ∀ c : Fin M × Fin N, a.1.1 ≤ c.1.1 → c.2.1 ≤ a.2.1 →
      (∃ w ∈ P.vertices, c.1.1 ≤ w.1.1 ∧ w.2.1 ≤ c.2.1) → c ∈ P.vertices := by
  let _ : _root_.Quiver (Fin M × Fin N) := ⟨(rightUpGrid M N).AdjHom⟩
  induction P with
  | nil =>
    intro c hac hca ⟨w, hw, hc1, hc2⟩
    rw [ArrowWalk.vertices_nil, List.mem_singleton] at hw ⊢; subst hw
    exact Prod.ext (Fin.ext (le_antisymm hc1 hac)) (Fin.ext (le_antisymm hca hc2))
  | @cons m b' q e ih =>
    intro c hac hca ⟨w, hw, hc1, hc2⟩
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton]
      at hw ⊢
    rcases hw with hw | rfl
    · exact Or.inl (ih c hac hca ⟨w, hw, hc1, hc2⟩)
    · have hm := rightUpGrid_walk_bounds q (_root_.Quiver.Path.end_mem_vertices q)
      have hmb_y : m.2.1 ≤ w.2.1 := by rcases e.down with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h]
      have hcy : m.2.1 = w.2.1 := by omega
      rcases le_or_gt w.1.1 c.1.1 with hbc | hcb
      · exact Or.inr (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      · have hhoriz : w.1.1 = m.1.1 + 1 ∧ w.2 = m.2 := by
          rcases e.down with h | ⟨_, h2⟩
          · exact h
          · exfalso; omega
        exact Or.inl (ih c hac hca
          ⟨m, _root_.Quiver.Path.end_mem_vertices q, by omega, by omega⟩)

private lemma rightUpGrid_mem_of_col_eq {M N : ℕ} {a b : Fin M × Fin N}
    (P : ArrowWalk (rightUpGrid M N).AdjHom a b) :
    ∀ d : Fin M × Fin N, a.1.1 ≤ d.1.1 →
      (∃ w ∈ P.vertices, d.1.1 ≤ w.1.1 ∧ w.2.1 = d.2.1) →
      (∀ u ∈ P.vertices, d.1.1 ≤ u.1.1 → d.2.1 ≤ u.2.1) → d ∈ P.vertices := by
  let _ : _root_.Quiver (Fin M × Fin N) := ⟨(rightUpGrid M N).AdjHom⟩
  induction P with
  | nil =>
    intro d had ⟨w, hw, hdw1, hdw2⟩ _
    rw [ArrowWalk.vertices_nil, List.mem_singleton] at hw ⊢; subst hw
    exact Prod.ext (Fin.ext (le_antisymm hdw1 had)) (Fin.ext hdw2.symm)
  | @cons m b' q e ih =>
    intro d had ⟨w, hw, hdw1, hdw2⟩ hmin
    have hmin_q : ∀ u ∈ q.vertices, d.1.1 ≤ u.1.1 → d.2.1 ≤ u.2.1 := fun u hu ↦
      hmin u (by rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
                 exact Or.inl hu)
    rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton]
      at hw ⊢
    rcases hw with hw | rfl
    · exact Or.inl (ih d had ⟨w, hw, hdw1, hdw2⟩ hmin_q)
    · rcases eq_or_lt_of_le hdw1 with heq | hlt
      · exact Or.inr (Prod.ext (Fin.ext heq) (Fin.ext hdw2.symm))
      · have hhoriz : w.1.1 = m.1.1 + 1 ∧ w.2 = m.2 := by
          rcases e.down with h | ⟨h1, h2⟩
          · exact h
          · exfalso
            have hm_le : d.2.1 ≤ m.2.1 :=
              hmin_q m (_root_.Quiver.Path.end_mem_vertices q)
                (by have := congrArg Fin.val h1; omega)
            omega
        exact Or.inl (ih d had
          ⟨m, _root_.Quiver.Path.end_mem_vertices q, by omega, by rw [← hhoriz.2, hdw2]⟩
          hmin_q)

private lemma rightUpGrid_cross_aux {M N : ℕ} {a b c d : Fin M × Fin N}
    (P : ArrowWalk (rightUpGrid M N).AdjHom a b) (Q : ArrowWalk (rightUpGrid M N).AdjHom c d)
    (hac : a.1.1 ≤ c.1.1) (hca : c.2.1 ≤ a.2.1)
    (hd : ∃ w ∈ P.vertices, d.1.1 ≤ w.1.1 ∧ w.2.1 ≤ d.2.1) :
    ∃ z ∈ P.vertices, z ∈ Q.vertices := by
  let _ : _root_.Quiver (Fin M × Fin N) := ⟨(rightUpGrid M N).AdjHom⟩
  by_cases hc : ∃ w ∈ P.vertices, c.1.1 ≤ w.1.1 ∧ w.2.1 ≤ c.2.1
  · exact ⟨c, rightUpGrid_mem_of_aboveLeft P c hac hca hc,
      _root_.Quiver.Path.start_mem_vertices Q⟩
  · induction Q with
    | nil => exact absurd hd hc
    | @cons m d' q e ih =>
      by_cases hm : ∃ w ∈ P.vertices, m.1.1 ≤ w.1.1 ∧ w.2.1 ≤ m.2.1
      · obtain ⟨z, hzP, hzQ⟩ := ih hm
        refine ⟨z, hzP, ?_⟩
        rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
        exact Or.inl hzQ
      · obtain ⟨w, hwP, hdw1, hdw2⟩ := hd
        have hvert : d'.1 = m.1 ∧ d'.2.1 = m.2.1 + 1 := by
          rcases e.down with ⟨h1, h2⟩ | h
          · exfalso; exact hm ⟨w, hwP, by omega, by omega⟩
          · exact h
        have hm_bounds := rightUpGrid_walk_bounds q (_root_.Quiver.Path.end_mem_vertices q)
        have hdw_eq : w.2.1 = d'.2.1 := by
          by_contra hne
          have hw_le : w.2.1 ≤ m.2.1 := by omega
          exact hm ⟨w, hwP, by omega, hw_le⟩
        have hmin : ∀ u ∈ P.vertices, d'.1.1 ≤ u.1.1 → d'.2.1 ≤ u.2.1 := by
          intro u hu hud
          by_contra hlt
          exact hm ⟨u, hu, by rw [← hvert.1]; exact hud, by omega⟩
        have hdP := rightUpGrid_mem_of_col_eq P d' (by omega) ⟨w, hwP, hdw1, hdw_eq⟩ hmin
        exact ⟨d', hdP, _root_.Quiver.Path.end_mem_vertices (q.cons e)⟩

/-- **Planar grid crossing lemma** on `rightUpGrid M N`. -/
theorem rightUpGrid_cross {M N : ℕ} {a b c d : Fin M × Fin N}
    (P : ArrowWalk (rightUpGrid M N).AdjHom a b) (Q : ArrowWalk (rightUpGrid M N).AdjHom c d)
    (hac : a.1.1 ≤ c.1.1) (hca : c.2.1 ≤ a.2.1)
    (hdb : d.1.1 ≤ b.1.1) (hbd : b.2.1 ≤ d.2.1) : ¬ AreVertexDisjoint P Q := by
  let _ : _root_.Quiver (Fin M × Fin N) := ⟨(rightUpGrid M N).AdjHom⟩
  rw [areVertexDisjoint_def, List.Disjoint]; intro h
  obtain ⟨z, hzP, hzQ⟩ :=
    rightUpGrid_cross_aux P Q hac hca ⟨b, _root_.Quiver.Path.end_mem_vertices P, hdb, hbd⟩
  exact h hzP hzQ

private def rightUpWalkXAux {M N : ℕ} (y : Fin N) (x₁ : ℕ) :
    ∀ (d : ℕ) (hd : x₁ + d < M),
      ArrowWalk (rightUpGrid M N).AdjHom (⟨x₁, by omega⟩, y) (⟨x₁ + d, hd⟩, y)
  | 0, _ => ArrowWalk.nil _
  | d + 1, hd =>
    ArrowWalk.cons (rightUpWalkXAux y x₁ d (by omega))
      ⟨Or.inl ⟨by dsimp; omega, rfl⟩⟩

private def rightUpWalkYAux {M N : ℕ} (x : Fin M) (y₁ : ℕ) :
    ∀ (d : ℕ) (hd : y₁ + d < N),
      ArrowWalk (rightUpGrid M N).AdjHom (x, ⟨y₁, by omega⟩) (x, ⟨y₁ + d, hd⟩)
  | 0, _ => ArrowWalk.nil _
  | d + 1, hd =>
    ArrowWalk.cons (rightUpWalkYAux x y₁ d (by omega))
      ⟨Or.inr ⟨rfl, by dsimp; omega⟩⟩

/-- Canonical `x`-then-`y` walk in `rightUpGrid M N` between `a, b` with `a ≤ b` componentwise.
-/
def rightUpWalk {M N : ℕ} (a b : Fin M × Fin N) (h1 : a.1.1 ≤ b.1.1) (h2 : a.2.1 ≤ b.2.1) :
    ArrowWalk (rightUpGrid M N).AdjHom a b :=
  have hx_lt : a.1.1 + (b.1.1 - a.1.1) < M := by have := b.1.isLt; omega
  have hy_lt : a.2.1 + (b.2.1 - a.2.1) < N := by have := b.2.isLt; omega
  let px := rightUpWalkXAux (M := M) (N := N) a.2 a.1.1 (b.1.1 - a.1.1) hx_lt
  let py := rightUpWalkYAux (M := M) (N := N) b.1 a.2.1 (b.2.1 - a.2.1) hy_lt
  have hsx : ((⟨a.1.1, a.1.isLt⟩, a.2) : Fin M × Fin N) = a := Prod.ext (Fin.ext rfl) rfl
  have htx : ((⟨a.1.1 + (b.1.1 - a.1.1), hx_lt⟩, a.2) : Fin M × Fin N) = (b.1, a.2) :=
    Prod.ext (Fin.ext (by dsimp; omega)) rfl
  have hsy : ((b.1, ⟨a.2.1, a.2.isLt⟩) : Fin M × Fin N) = (b.1, a.2) :=
    Prod.ext rfl (Fin.ext rfl)
  have hty : ((b.1, ⟨a.2.1 + (b.2.1 - a.2.1), hy_lt⟩) : Fin M × Fin N) = b :=
    Prod.ext rfl (Fin.ext (by dsimp; omega))
  let wx : ArrowWalk (rightUpGrid M N).AdjHom a (b.1, a.2) := castWalk hsx htx px
  let wy : ArrowWalk (rightUpGrid M N).AdjHom (b.1, a.2) b := castWalk hsy hty py
  wx.comp wy

/-- Criterion for `IsTwoBlockDCompatible` and `IsTwoBlockDSeparated` on `rightUpGrid M N`. -/
theorem rightUpGrid_isTwoBlockDCompatible_and_separated {M N r s p q : ℕ}
    {u : Fin r → Fin M × Fin N} {v : Fin s → Fin M × Fin N}
    {I : Fin p → Fin M × Fin N} {J : Fin q → Fin M × Fin N}
    (hsrc : ∀ {x x' : Fin q ⊕ Fin r}, twoBlockOrderLt x x' →
      (Sum.elim J u x).1.1 ≤ (Sum.elim J u x').1.1 ∧ (Sum.elim J u x').2.1 ≤ (Sum.elim J u x).2.1)
    (htgt : ∀ {y' y : Fin s ⊕ Fin p}, twoBlockOrderLt y' y →
      (Sum.elim v I y').1.1 ≤ (Sum.elim v I y).1.1 ∧ (Sum.elim v I y).2.1 ≤ (Sum.elim v I y').2.1)
    {yLo yHi : ℕ} (hy : yLo < yHi)
    (hI_le : ∀ a, (I a).2.1 ≤ yLo) (hJ_ge : ∀ b, yHi ≤ (J b).2.1) :
    IsTwoBlockDCompatible (rightUpGrid M N) u v I J ∧
      IsTwoBlockDSeparated (rightUpGrid M N) u v I J := by
  refine ⟨isTwoBlockDCompatible_iff.mpr fun _ _ _ _ hx hy' P Q ↦ ?_,
    isTwoBlockDSeparated_iff.mpr fun i a b j P Q ↦ ?_⟩
  · exact rightUpGrid_cross P Q (hsrc hx).1 (hsrc hx).2 (htgt hy').1 (htgt hy').2
  · rw [areVertexDisjoint_def, List.Disjoint]; intro z hzP hzQ
    have hbP := (rightUpGrid_walk_bounds P hzP).2.2.2
    have hbQ := (rightUpGrid_walk_bounds Q hzQ).2.2.1
    have := (hbP.trans (hI_le a)).trans_lt hy
    have := (hJ_ge b).trans hbQ
    omega

end GridDigraph

/-! ### 2. Positive-Weight Two-Block Witnesses -/

section Witnesses

private lemma grid_sum_pos {M N r s p q : ℕ} {u : Fin r → Fin M × Fin N}
    {v : Fin s → Fin M × Fin N} {I : Fin p → Fin M × Fin N} {J : Fin q → Fin M × Fin N}
    {κ : TwoBlockParity} (P₀ : TwoBlockPathFamily (rightUpGrid M N) u v I J)
    (hcons : P₀.IsConsecutive) (hpar : P₀.hasParity κ) :
    0 < twoBlockParityGF (rightUpGrid_isAcyclic M N)
      (fun _ _ _ ↦ (1 : ℤ)) u v I J κ := by
  classical
  let _ : Fintype (TwoBlockPathFamily (rightUpGrid M N) u v I J) :=
    @Fintype.ofFinite _ (finite_twoBlockPathFamily (rightUpGrid_isAcyclic M N) u v I J)
  rw [twoBlockParityGF_eq_sum_filter _ _ _ _ _ _ κ
      (fun P ↦ P.IsConsecutive ∧ P.hasParity κ) (fun _ ↦ Iff.rfl)]
  have hwt (P : TwoBlockPathFamily (rightUpGrid M N) u v I J) :
      P.weight (fun _ _ _ ↦ (1 : ℤ)) = 1 := by
    rw [TwoBlockPathFamily.weight_def]
    have hU : ∏ i : Fin r, pathWeight (fun _ _ _ ↦ (1 : ℤ)) (P.walkU i) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ by
        rw [pathWeight_def]; exact List.prod_eq_one fun x hx ↦ by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
    have hV : ∏ j : Fin s, (if (P.startV j).isLeft then
        pathWeight (fun _ _ _ ↦ (1 : ℤ)) (P.walkV j) else 1) = 1 :=
      Finset.prod_eq_one fun _ _ ↦ by
        split_ifs
        · rw [pathWeight_def]; exact List.prod_eq_one fun x hx ↦ by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl
        · rfl
    rw [hU, hV, mul_one]
  refine Finset.sum_pos' (fun P _ ↦ by rw [hwt P]; exact zero_le_one)
    ⟨P₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcons, hpar⟩, by rw [hwt P₀]; exact zero_lt_one⟩

private def gridFourU : Fin 2 → Fin 5 × Fin 5 := ![(0, 1), (1, 0)]
private def gridFourV : Fin 2 → Fin 5 × Fin 5 := ![(2, 4), (3, 3)]
private def gridFourI : Fin 2 → Fin 5 × Fin 5 := ![(4, 1), (4, 0)]
private def gridFourJ : Fin 2 → Fin 5 × Fin 5 := ![(0, 4), (0, 3)]

private lemma gridFour_compat_sep :
    IsTwoBlockDCompatible (rightUpGrid 5 5) gridFourU gridFourV gridFourI gridFourJ ∧
      IsTwoBlockDSeparated (rightUpGrid 5 5) gridFourU gridFourV gridFourI gridFourJ := by
  refine rightUpGrid_isTwoBlockDCompatible_and_separated ?_ ?_ (by decide : 1 < 3)
    (fun a ↦ by fin_cases a <;> decide) (fun b ↦ by fin_cases b <;> decide)
  · rintro (b | i) (b' | i') h
    · fin_cases b <;> fin_cases b' <;> simp at h
      decide
    · fin_cases b <;> fin_cases i' <;> decide
    · simp at h
    · fin_cases i <;> fin_cases i' <;> simp at h
      decide
  · rintro (j' | a') (j | a) h
    · fin_cases j' <;> fin_cases j <;> simp at h
      decide
    · fin_cases j' <;> fin_cases a <;> decide
    · simp at h
    · fin_cases a' <;> fin_cases a <;> simp at h
      decide

private lemma gridWalk_disjoint_of_y {M N : ℕ} {a₁ b₁ a₂ b₂ : Fin M × Fin N}
    (p₁ : ArrowWalk (rightUpGrid M N).AdjHom a₁ b₁)
    (p₂ : ArrowWalk (rightUpGrid M N).AdjHom a₂ b₂)
    (hy : b₁.2.1 < a₂.2.1) : AreVertexDisjoint p₁ p₂ := by
  rw [areVertexDisjoint_def, List.Disjoint]; intro z hz1 hz2
  have h1 := (rightUpGrid_walk_bounds p₁ hz1).2.2.2
  have h2 := (rightUpGrid_walk_bounds p₂ hz2).2.2.1
  omega

/-- Positive-weight `r = s = 2` witness on `rightUpGrid 5 5` verifying `\label{pf1}` and the
`4 × 4` expansion (lines 789–800) with both sides strictly positive. -/
theorem exists_twoBlock_ee_fin_two_pos_witness :
    ∃ (V : Type) (_ : Finite V) (D : _root_.Digraph V) (hD : D.IsAcyclic)
      (w : ∀ x y, D.AdjHom x y → ℤ) (u v : Fin 2 → V) (I J : Fin 2 → V),
      (∀ x y e, 0 < w x y e) ∧ IsTwoBlockDCompatible D u v I J ∧ IsTwoBlockDSeparated D u v I J ∧
      0 < twoBlockParityGF hD w u v I J .ee ∧
      twoBlockParityGF hD w u v I J .ee =
        intervalPathGF2 hD w I (u 0) (u 1) * revIntervalPathGF2 hD w J (v 1) (v 0) -
        totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u 0) (v 1) *
          totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u 1) (v 0) +
        totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u 0) (v 0) *
          totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u 1) (v 1) := by
  let P₀ : TwoBlockPathFamily (rightUpGrid 5 5) gridFourU gridFourV gridFourI gridFourJ :=
    { endU := Sum.inl
      startV := Sum.inl
      match_iff := fun _ _ ↦ by simp
      walkU := fun i ↦ match i with
        | 0 => rightUpWalk (M := 5) (N := 5) (0, 1) (4, 1) (by decide) (by decide)
        | 1 => rightUpWalk (M := 5) (N := 5) (1, 0) (4, 0) (by decide) (by decide)
      walkV := fun j ↦ match j with
        | 0 => rightUpWalk (M := 5) (N := 5) (0, 4) (2, 4) (by decide) (by decide)
        | 1 => rightUpWalk (M := 5) (N := 5) (0, 3) (3, 3) (by decide) (by decide)
      walk_match := fun i j h ↦ by simp at h
      disjoint_walkU := fun i₁ i₂ hne ↦ by
        fin_cases i₁ <;> fin_cases i₂
        · exact (hne rfl).elim
        · exact (gridWalk_disjoint_of_y _ _ (by decide : 0 < 1)).symm
        · exact gridWalk_disjoint_of_y _ _ (by decide : 0 < 1)
        · exact (hne rfl).elim
      disjoint_walkV := fun j₁ j₂ hne ↦ by
        fin_cases j₁ <;> fin_cases j₂
        · exact (hne rfl).elim
        · exact (gridWalk_disjoint_of_y _ _ (by decide : 3 < 4)).symm
        · exact gridWalk_disjoint_of_y _ _ (by decide : 3 < 4)
        · exact (hne rfl).elim
      disjoint_walkU_walkV := fun i j _ ↦ by
        fin_cases i <;> fin_cases j
        · exact gridWalk_disjoint_of_y _ _ (by decide : 1 < 4)
        · exact gridWalk_disjoint_of_y _ _ (by decide : 1 < 3)
        · exact gridWalk_disjoint_of_y _ _ (by decide : 0 < 4)
        · exact gridWalk_disjoint_of_y _ _ (by decide : 0 < 3) }
  have hcons : P₀.IsConsecutive :=
    (TwoBlockPathFamily.isConsecutive_iff P₀).mpr ⟨0, Nat.zero_le _, fun i j ↦ by simp [P₀]⟩
  have hpar : P₀.hasParity .ee := by
    simp only [TwoBlockPathFamily.hasParity_iff, TwoBlockParity.matches_ee,
      TwoBlockPathFamily.unmatchedUCount_def, TwoBlockPathFamily.unmatchedVCount_def]
    decide
  have ⟨hc, hs⟩ := gridFour_compat_sep
  exact ⟨Fin 5 × Fin 5, inferInstance, rightUpGrid 5 5, rightUpGrid_isAcyclic 5 5,
    fun _ _ _ ↦ 1, gridFourU, gridFourV, gridFourI, gridFourJ, fun _ _ _ ↦ zero_lt_one,
    hc, hs, grid_sum_pos P₀ hcons hpar,
    twoBlockParityGF_ee_fin_two_eq (rightUpGrid_isAcyclic 5 5) _ hc hs⟩

/-- Positive-weight witnesses for `.oo`, `.eo`, and `.oe` on `rightUpGrid 5 5`. -/
theorem exists_twoBlock_odd_parities_pos_witnesses :
    (∃ (V : Type) (_ : Finite V) (D : _root_.Digraph V) (hD : D.IsAcyclic)
        (w : ∀ x y, D.AdjHom x y → ℤ) (u : Fin 1 → V) (v : Fin 1 → V) (I J : Fin 1 → V),
        (∀ x y e, 0 < w x y e) ∧ IsTwoBlockDCompatible D u v I J ∧
        IsTwoBlockDSeparated D u v I J ∧ 0 < twoBlockParityGF hD w u v I J .oo ∧
        ((twoBlockMatrixOO hD w u v I J).submatrix
          (finCongr (by decide : 2 * 2 = (1 + 1) + (1 + 1)))
          (finCongr (by decide : 2 * 2 = (1 + 1) + (1 + 1)))).pfaffian =
          twoBlockParityGF hD w u v I J .oo) ∧
    (∃ (V : Type) (_ : Finite V) (D : _root_.Digraph V) (hD : D.IsAcyclic)
        (w : ∀ x y, D.AdjHom x y → ℤ) (u : Fin 1 → V) (v : Fin 2 → V) (I : Fin 1 → V)
        (J : Fin 2 → V),
        (∀ x y e, 0 < w x y e) ∧ IsTwoBlockDCompatible D u v I J ∧
        IsTwoBlockDSeparated D u v I J ∧ 0 < twoBlockParityGF hD w u v I J .eo ∧
        ((twoBlockMatrixEO hD w u v I J).submatrix (finCongr (by decide : 2 * 2 = 1 + (2 + 1)))
          (finCongr (by decide : 2 * 2 = 1 + (2 + 1)))).pfaffian =
          twoBlockParityGF hD w u v I J .eo) ∧
    (∃ (V : Type) (_ : Finite V) (D : _root_.Digraph V) (hD : D.IsAcyclic)
        (w : ∀ x y, D.AdjHom x y → ℤ) (u : Fin 1 → V) (v : Fin 2 → V) (I : Fin 1 → V)
        (J : Fin 2 → V),
        (∀ x y e, 0 < w x y e) ∧ IsTwoBlockDCompatible D u v I J ∧
        IsTwoBlockDSeparated D u v I J ∧ 0 < twoBlockParityGF hD w u v I J .oe ∧
        ((twoBlockMatrixOE hD w u v I J).submatrix (finCongr (by decide : 2 * 2 = (1 + 1) + 2))
          (finCongr (by decide : 2 * 2 = (1 + 1) + 2))).pfaffian =
          twoBlockParityGF hD w u v I J .oe) := by
  let w : ∀ x y, (rightUpGrid 5 5).AdjHom x y → ℤ := fun _ _ _ ↦ 1
  -- 1. `.oo` with r = s = 1
  let u1 : Fin 1 → Fin 5 × Fin 5 := ![(0, 1)]
  let v1 : Fin 1 → Fin 5 × Fin 5 := ![(2, 4)]
  let I1 : Fin 1 → Fin 5 × Fin 5 := ![(4, 1)]
  let J1 : Fin 1 → Fin 5 × Fin 5 := ![(0, 4)]
  have hcs1 : IsTwoBlockDCompatible (rightUpGrid 5 5) u1 v1 I1 J1 ∧
      IsTwoBlockDSeparated (rightUpGrid 5 5) u1 v1 I1 J1 := by
    refine rightUpGrid_isTwoBlockDCompatible_and_separated ?_ ?_ (by decide : 1 < 4)
      (fun a ↦ by fin_cases a; decide) (fun b ↦ by fin_cases b; decide)
    · rintro (b | i) (b' | i') h
      · fin_cases b; fin_cases b'; simp at h
      · fin_cases b; fin_cases i'; decide
      · simp at h
      · fin_cases i; fin_cases i'; simp at h
    · rintro (j' | a') (j | a) h
      · fin_cases j'; fin_cases j; simp at h
      · fin_cases j'; fin_cases a; decide
      · simp at h
      · fin_cases a'; fin_cases a; simp at h
  let Poo : TwoBlockPathFamily (rightUpGrid 5 5) u1 v1 I1 J1 :=
    { endU := fun _ ↦ .inl 0
      startV := fun _ ↦ .inl 0
      match_iff := fun _ _ ↦ by simp
      walkU := fun i ↦ match i with
        | 0 => rightUpWalk (M := 5) (N := 5) (0, 1) (4, 1) (by decide) (by decide)
      walkV := fun j ↦ match j with
        | 0 => rightUpWalk (M := 5) (N := 5) (0, 4) (2, 4) (by decide) (by decide)
      walk_match := fun _ _ h ↦ by simp at h
      disjoint_walkU := fun i₁ i₂ hne ↦ (hne (Subsingleton.elim i₁ i₂)).elim
      disjoint_walkV := fun j₁ j₂ hne ↦ (hne (Subsingleton.elim j₁ j₂)).elim
      disjoint_walkU_walkV := fun _ _ _ ↦ gridWalk_disjoint_of_y _ _ (by decide : 1 < 4) }
  -- 2. `.eo` with r = 1, s = 2
  let u2 : Fin 1 → Fin 5 × Fin 5 := ![(1, 0)]
  let I2 : Fin 1 → Fin 5 × Fin 5 := ![(4, 1)]
  have hcs2 : IsTwoBlockDCompatible (rightUpGrid 5 5) u2 gridFourV I2 gridFourJ ∧
      IsTwoBlockDSeparated (rightUpGrid 5 5) u2 gridFourV I2 gridFourJ := by
    refine rightUpGrid_isTwoBlockDCompatible_and_separated ?_ ?_ (by decide : 1 < 3)
      (fun a ↦ by fin_cases a; decide) (fun b ↦ by fin_cases b <;> decide)
    · rintro (b | i) (b' | i') h
      · fin_cases b <;> fin_cases b' <;> simp at h
        decide
      · fin_cases b <;> fin_cases i' <;> decide
      · simp at h
      · fin_cases i; fin_cases i'; simp at h
    · rintro (j' | a') (j | a) h
      · fin_cases j' <;> fin_cases j <;> simp at h
        decide
      · fin_cases j' <;> fin_cases a <;> decide
      · simp at h
      · fin_cases a'; fin_cases a; simp at h
  let Peo : TwoBlockPathFamily (rightUpGrid 5 5) u2 gridFourV I2 gridFourJ :=
    { endU := fun _ ↦ .inr 1
      startV := fun j ↦ if j = 0 then .inl 0 else .inr 0
      match_iff := fun i j ↦ by fin_cases i; fin_cases j <;> decide
      walkU := fun i ↦ match i with
        | 0 => rightUpWalk (M := 5) (N := 5) (1, 0) (3, 3) (by decide) (by decide)
      walkV := fun j ↦ match j with
        | 0 => rightUpWalk (M := 5) (N := 5) (0, 4) (2, 4) (by decide) (by decide)
        | 1 => rightUpWalk (M := 5) (N := 5) (1, 0) (3, 3) (by decide) (by decide)
      walk_match := fun i j h ↦ by
        fin_cases i; fin_cases j
        · simp at h
        · rfl
      disjoint_walkU := fun i₁ i₂ hne ↦ (hne (Subsingleton.elim i₁ i₂)).elim
      disjoint_walkV := fun j₁ j₂ hne ↦ by
        fin_cases j₁ <;> fin_cases j₂
        · exact (hne rfl).elim
        · exact (gridWalk_disjoint_of_y _ _ (by decide : 3 < 4)).symm
        · exact gridWalk_disjoint_of_y _ _ (by decide : 3 < 4)
        · exact (hne rfl).elim
      disjoint_walkU_walkV := fun i j hne ↦ by
        fin_cases i; fin_cases j
        · exact gridWalk_disjoint_of_y _ _ (by decide : 3 < 4)
        · exact (hne rfl).elim }
  -- 3. `.oe` with r = 1, s = 2
  have hcs3 : IsTwoBlockDCompatible (rightUpGrid 5 5) u1 gridFourV I1 gridFourJ ∧
      IsTwoBlockDSeparated (rightUpGrid 5 5) u1 gridFourV I1 gridFourJ := by
    refine rightUpGrid_isTwoBlockDCompatible_and_separated ?_ ?_ (by decide : 1 < 3)
      (fun a ↦ by fin_cases a; decide) (fun b ↦ by fin_cases b <;> decide)
    · rintro (b | i) (b' | i') h
      · fin_cases b <;> fin_cases b' <;> simp at h
        decide
      · fin_cases b <;> fin_cases i' <;> decide
      · simp at h
      · fin_cases i; fin_cases i'; simp at h
    · rintro (j' | a') (j | a) h
      · fin_cases j' <;> fin_cases j <;> simp at h
        decide
      · fin_cases j' <;> fin_cases a <;> decide
      · simp at h
      · fin_cases a'; fin_cases a; simp at h
  let Poe : TwoBlockPathFamily (rightUpGrid 5 5) u1 gridFourV I1 gridFourJ :=
    { endU := fun _ ↦ .inl 0
      startV := Sum.inl
      match_iff := fun _ _ ↦ by simp
      walkU := fun i ↦ match i with
        | 0 => rightUpWalk (M := 5) (N := 5) (0, 1) (4, 1) (by decide) (by decide)
      walkV := fun j ↦ match j with
        | 0 => rightUpWalk (M := 5) (N := 5) (0, 4) (2, 4) (by decide) (by decide)
        | 1 => rightUpWalk (M := 5) (N := 5) (0, 3) (3, 3) (by decide) (by decide)
      walk_match := fun _ _ h ↦ by simp at h
      disjoint_walkU := fun i₁ i₂ hne ↦ (hne (Subsingleton.elim i₁ i₂)).elim
      disjoint_walkV := fun j₁ j₂ hne ↦ by
        fin_cases j₁ <;> fin_cases j₂
        · exact (hne rfl).elim
        · exact (gridWalk_disjoint_of_y _ _ (by decide : 3 < 4)).symm
        · exact gridWalk_disjoint_of_y _ _ (by decide : 3 < 4)
        · exact (hne rfl).elim
      disjoint_walkU_walkV := fun i j _ ↦ by
        fin_cases j
        · exact gridWalk_disjoint_of_y _ _ (by decide : 1 < 4)
        · exact gridWalk_disjoint_of_y _ _ (by decide : 1 < 3) }
  refine ⟨⟨_, inferInstance, rightUpGrid 5 5, rightUpGrid_isAcyclic 5 5, w, u1, v1, I1, J1,
      fun _ _ _ ↦ zero_lt_one, hcs1.1, hcs1.2,
      grid_sum_pos Poo
        ((TwoBlockPathFamily.isConsecutive_iff Poo).mpr ⟨0, Nat.zero_le _, fun _ _ ↦ by simp [Poo]⟩)
        (by
          simp only [TwoBlockPathFamily.hasParity_iff, TwoBlockParity.matches_oo,
            TwoBlockPathFamily.unmatchedUCount_def, TwoBlockPathFamily.unmatchedVCount_def]
          decide),
      twoBlockMatrixOO_pfaffian_eq (rightUpGrid_isAcyclic 5 5) w hcs1.1 hcs1.2
        (by decide : (1 + 1) + (1 + 1) = 2 * 2)⟩,
    ⟨_, inferInstance, rightUpGrid 5 5, rightUpGrid_isAcyclic 5 5, w, u2, gridFourV, I2, gridFourJ,
      fun _ _ _ ↦ zero_lt_one, hcs2.1, hcs2.2,
      grid_sum_pos Peo
        ((TwoBlockPathFamily.isConsecutive_iff Peo).mpr
          ⟨1, Nat.le_refl _, fun i j ↦ by fin_cases i; fin_cases j <;> decide⟩)
        (by
          simp only [TwoBlockPathFamily.hasParity_iff, TwoBlockParity.matches_eo,
            TwoBlockPathFamily.unmatchedUCount_def, TwoBlockPathFamily.unmatchedVCount_def]
          decide),
      twoBlockMatrixEO_pfaffian_eq (rightUpGrid_isAcyclic 5 5) w hcs2.1 hcs2.2
        (by decide : 1 + (2 + 1) = 2 * 2)⟩,
    ⟨_, inferInstance, rightUpGrid 5 5, rightUpGrid_isAcyclic 5 5, w, u1, gridFourV, I1, gridFourJ,
      fun _ _ _ ↦ zero_lt_one, hcs3.1, hcs3.2,
      grid_sum_pos Poe
        ((TwoBlockPathFamily.isConsecutive_iff Poe).mpr ⟨0, Nat.zero_le _, fun _ _ ↦ by simp [Poe]⟩)
        (by
          simp only [TwoBlockPathFamily.hasParity_iff, TwoBlockParity.matches_oe,
            TwoBlockPathFamily.unmatchedUCount_def, TwoBlockPathFamily.unmatchedVCount_def]
          decide),
      twoBlockMatrixOE_pfaffian_eq (rightUpGrid_isAcyclic 5 5) w hcs3.1 hcs3.2
        (by decide : (1 + 1) + 2 = 2 * 2)⟩⟩

end Witnesses

end PathPfaffians
end Papers.arxiv_2404_00281
