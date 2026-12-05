/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2404_00281.SkewOrthogonalBrownian
public import Papers.arxiv_2404_00281.StembridgeInterval
public import Papers.arxiv_2404_00281.TwoBlockErrata
public import Papers.arxiv_2404_00281.TwoBlockWitnesses

/-!
# Positive-Weight Section 3 Witnesses and Remaining Section 3 & 5 Errata

Positive-weight `rightUpGrid 5 5` non-vacuity witnesses for Section 3 (`\label{stem1}`, Dual
Remark, `\label{stem2}` even/odd/LGV) and concrete counterexamples for the remaining compiled
source discrepancies in Section 3.1 (`\label{sin}`, lines 353 and 355–357) and Section 5
(`\label{pf2}`, lines 1019–1028) of Zong-Jun Yao and Shi-Hao Li, *Non-intersecting path explanation
for block Pfaffians and applications into skew-orthogonal polynomials* (`arXiv:2404.00281`,
`stembridge_Mar29.tex`).

## Main declarations

* `PathPfaffians.exists_stembridge_interval_pos_witnesses`: positive-weight witnesses for Theorem
  `\label{stem1}` (`u → I`, even `r = 2` and odd `r = 1`).
* `PathPfaffians.exists_revStembridge_pos_witnesses`: positive-weight witnesses for the Section 3.1
  Dual Remark (`J → v`, even `s = 2` and odd `s = 1`).
* `PathPfaffians.exists_stembridgeVOI_pos_witnesses`: positive-weight witnesses for Theorem
  `\label{stem2}` (`u → v ⊕ I`, even `r = 3, s = 1, p = 2`, odd `r = 2, s = 1, p = 1`, and LGV
  degeneration `p = 0, r = s = 2`).
* `PathPfaffians.skewInner_printed_sign_counterexample`: Section 3.1 line 353 counterexample
  (`⟨f₁, f₂⟩ ≠ -⟨f₁, f₂⟩`).
* `PathPfaffians.skewInner_diracWeight_counterexample`: Section 3.1 lines 355–357 Lebesgue Dirac
  weight counterexample (`0 ≠ 1`).
* `PathPfaffians.multiBlock_printed_swapped_and_unreversed_counterexample`: Section 5 lines
  1019–1028 counterexample on `ladderDigraph 4` for unreversed `Q̃` (`-1 ≠ 1`) and swapped `I`/`J`
  (`0 ≠ 1`).

All declarations live strictly in `namespace Papers.arxiv_2404_00281` under standard Lean axioms.
-/

public section

open scoped BigOperators _root_.Matrix

namespace Papers.arxiv_2404_00281
namespace PathPfaffians

open TauCeti

/-! ### 1. Positive-Weight Planar Grid Witnesses for Section 3 -/

section Section3Witnesses

private lemma unitWeight_pathWeight {V : Type*} {D : _root_.Digraph V} {a b : V}
    (p : ArrowWalk D.AdjHom a b) : pathWeight (fun _ _ _ ↦ (1 : ℤ)) p = 1 := by
  rw [pathWeight_def]
  exact List.prod_eq_one fun _ hx ↦ by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rfl

private lemma gridWalk_disjoint_of_y {M N : ℕ} {a₁ b₁ a₂ b₂ : Fin M × Fin N}
    (p₁ : ArrowWalk (rightUpGrid M N).AdjHom a₁ b₁)
    (p₂ : ArrowWalk (rightUpGrid M N).AdjHom a₂ b₂)
    (hy : b₁.2.1 < a₂.2.1) : AreVertexDisjoint p₁ p₂ := by
  rw [areVertexDisjoint_def, List.Disjoint]; intro z hz1 hz2
  have h1 := (rightUpGrid_walk_bounds p₁ hz1).2.2.2
  have h2 := (rightUpGrid_walk_bounds p₂ hz2).2.2.1
  omega

private lemma stembridge_grid_pos {M N r p : ℕ} {u : Fin r → Fin M × Fin N}
    {I : Fin p → Fin M × Fin N} (F₀ : StembridgePathFamily (rightUpGrid M N) u I) :
    0 < stembridgePathGF (rightUpGrid_isAcyclic M N) (fun _ _ _ ↦ (1 : ℤ)) u I := by
  classical
  let _ : Fintype (StembridgePathFamily (rightUpGrid M N) u I) :=
    @Fintype.ofFinite _ (finite_stembridgePathFamily (rightUpGrid_isAcyclic M N) u I)
  have hwt (F : StembridgePathFamily (rightUpGrid M N) u I) :
      F.weight (fun _ _ _ ↦ (1 : ℤ)) = 1 := by
    rw [StembridgePathFamily.weight_def]
    exact Finset.prod_eq_one fun i _ ↦ unitWeight_pathWeight (F.walk i)
  rw [stembridgePathGF_eq_sum]
  exact Finset.sum_pos' (fun F _ ↦ by rw [hwt F]; exact zero_le_one)
    ⟨F₀, Finset.mem_univ _, by rw [hwt F₀]; exact zero_lt_one⟩

private lemma revStembridge_grid_pos {M N s q : ℕ} {J : Fin q → Fin M × Fin N}
    {v : Fin s → Fin M × Fin N} (F₀ : RevStembridgePathFamily (rightUpGrid M N) J v) :
    0 < revStembridgePathGF (rightUpGrid_isAcyclic M N) (fun _ _ _ ↦ (1 : ℤ)) J v := by
  classical
  let _ : Fintype (RevStembridgePathFamily (rightUpGrid M N) J v) :=
    @Fintype.ofFinite _ (finite_revStembridgePathFamily (rightUpGrid_isAcyclic M N) J v)
  have hwt (F : RevStembridgePathFamily (rightUpGrid M N) J v) :
      F.weight (fun _ _ _ ↦ (1 : ℤ)) = 1 := by
    rw [RevStembridgePathFamily.weight_def]
    exact Finset.prod_eq_one fun j _ ↦ unitWeight_pathWeight (F.walk j)
  rw [revStembridgePathGF_eq_sum]
  exact Finset.sum_pos' (fun F _ ↦ by rw [hwt F]; exact zero_le_one)
    ⟨F₀, Finset.mem_univ _, by rw [hwt F₀]; exact zero_lt_one⟩

private lemma voi_grid_pos {M N r s p : ℕ} {hs : s ≤ r} {u : Fin r → Fin M × Fin N}
    {v : Fin s → Fin M × Fin N} {I : Fin p → Fin M × Fin N}
    (F₀ : StembridgeVOIFamily (rightUpGrid M N) hs u v I) :
    0 < stembridgeVOIGF (rightUpGrid_isAcyclic M N) (fun _ _ _ ↦ (1 : ℤ)) hs u v I := by
  classical
  let _ : Fintype (StembridgeVOIFamily (rightUpGrid M N) hs u v I) :=
    @Fintype.ofFinite _ (finite_stembridgeVOIFamily (rightUpGrid_isAcyclic M N) hs u v I)
  have hwt (F : StembridgeVOIFamily (rightUpGrid M N) hs u v I) :
      F.weight (fun _ _ _ ↦ (1 : ℤ)) = 1 := by
    rw [StembridgeVOIFamily.weight_def]
    exact Finset.prod_eq_one fun i _ ↦ unitWeight_pathWeight (F.walk i)
  rw [stembridgeVOIGF_eq_sum]
  exact Finset.sum_pos' (fun F _ ↦ by rw [hwt F]; exact zero_le_one)
    ⟨F₀, Finset.mem_univ _, by rw [hwt F₀]; exact zero_lt_one⟩

/-- Positive-weight witnesses on `rightUpGrid 5 5` for Theorem `\label{stem1}` (`u → I`),
even (`r = 2`) and odd (`r = 1`). -/
theorem exists_stembridge_interval_pos_witnesses :
    (∃ (V : Type) (_ : Finite V) (D : _root_.Digraph V) (hD : D.IsAcyclic)
        (w : ∀ x y, D.AdjHom x y → ℤ) (u I : Fin 2 → V),
        (∀ x y e, 0 < w x y e) ∧ IsStembridgeDCompatible D u I ∧
        0 < stembridgePathGF hD w u I ∧
        stembridgePathGF hD w u I =
          ((twoBlockQ hD w u I).submatrix (finCongr (by decide : 2 * 1 = 2))
            (finCongr (by decide : 2 * 1 = 2))).pfaffian) ∧
    (∃ (V : Type) (_ : Finite V) (D : _root_.Digraph V) (hD : D.IsAcyclic)
        (w : ∀ x y, D.AdjHom x y → ℤ) (u I : Fin 1 → V),
        (∀ x y e, 0 < w x y e) ∧ IsStembridgeDCompatible D u I ∧
        0 < stembridgePathGF hD w u I ∧
        stembridgePathGF hD w u I =
          ((Matrix.skewBlock (twoBlockQ hD w u I) (twoBlockQCol hD w u I) 0).submatrix
            (finCongr (by decide : 2 * 1 = 1 + 1))
            (finCongr (by decide : 2 * 1 = 1 + 1))).pfaffian ∧
        stembridgePathGF hD w u I = intervalPathGF1 hD w I (u 0)) := by
  let w : ∀ x y, (rightUpGrid 5 5).AdjHom x y → ℤ := fun _ _ _ ↦ 1
  let uE : Fin 2 → Fin 5 × Fin 5 := ![(0, 1), (1, 0)]
  let IE : Fin 2 → Fin 5 × Fin 5 := ![(4, 1), (4, 0)]
  have hcE : IsStembridgeDCompatible (rightUpGrid 5 5) uE IE := by
    rw [isStembridgeDCompatible_iff]
    intro i i' a a' hii' haa' P Q
    have hui : (uE i).1.1 ≤ (uE i').1.1 ∧ (uE i').2.1 ≤ (uE i).2.1 := by
      fin_cases i <;> fin_cases i' <;> first | exact absurd hii' (by decide) | decide
    have hIa : (IE a').1.1 ≤ (IE a).1.1 ∧ (IE a).2.1 ≤ (IE a').2.1 := by
      fin_cases a' <;> fin_cases a <;> first | exact absurd haa' (by decide) | decide
    exact rightUpGrid_cross P Q hui.1 hui.2 hIa.1 hIa.2
  let FE : StembridgePathFamily (rightUpGrid 5 5) uE IE :=
    { dest := id
      walk := fun i ↦ match i with
        | 0 => rightUpWalk (M := 5) (N := 5) (0, 1) (4, 1) (by decide) (by decide)
        | 1 => rightUpWalk (M := 5) (N := 5) (1, 0) (4, 0) (by decide) (by decide)
      disjoint := fun i₁ i₂ hne ↦ by
        fin_cases i₁ <;> fin_cases i₂
        · exact (hne rfl).elim
        · exact (gridWalk_disjoint_of_y _ _ (by decide : 0 < 1)).symm
        · exact gridWalk_disjoint_of_y _ _ (by decide : 0 < 1)
        · exact (hne rfl).elim }
  let uO : Fin 1 → Fin 5 × Fin 5 := ![(0, 1)]
  let IO : Fin 1 → Fin 5 × Fin 5 := ![(4, 1)]
  have hcO : IsStembridgeDCompatible (rightUpGrid 5 5) uO IO := by
    rw [isStembridgeDCompatible_iff]
    intro i i' _ _ hii'
    exact (hii'.ne (Subsingleton.elim i i')).elim
  let FO : StembridgePathFamily (rightUpGrid 5 5) uO IO :=
    { dest := fun _ ↦ 0
      walk := fun i ↦ match i with
        | 0 => rightUpWalk (M := 5) (N := 5) (0, 1) (4, 1) (by decide) (by decide)
      disjoint := fun i₁ i₂ hne ↦ (hne (Subsingleton.elim i₁ i₂)).elim }
  refine ⟨⟨_, inferInstance, rightUpGrid 5 5, rightUpGrid_isAcyclic 5 5, w, uE, IE,
      fun _ _ _ ↦ zero_lt_one, hcE, stembridge_grid_pos FE,
      stembridgePathGF_even (rightUpGrid_isAcyclic 5 5) w hcE (by decide)⟩,
    ⟨_, inferInstance, rightUpGrid 5 5, rightUpGrid_isAcyclic 5 5, w, uO, IO,
      fun _ _ _ ↦ zero_lt_one, hcO, stembridge_grid_pos FO,
      stembridgePathGF_odd (rightUpGrid_isAcyclic 5 5) w hcO (by decide),
      stembridgePathGF_single (rightUpGrid_isAcyclic 5 5) w uO IO⟩⟩

/-- Positive-weight witnesses on `rightUpGrid 5 5` for the Section 3.1 Dual Remark (`J → v`),
even (`s = 2`) and odd (`s = 1`). -/
theorem exists_revStembridge_pos_witnesses :
    (∃ (V : Type) (_ : Finite V) (D : _root_.Digraph V) (hD : D.IsAcyclic)
        (w : ∀ x y, D.AdjHom x y → ℤ) (J v : Fin 2 → V),
        (∀ x y e, 0 < w x y e) ∧ IsRevStembridgeDCompatible D J v ∧
        0 < revStembridgePathGF hD w J v ∧
        revStembridgePathGF hD w J v =
          ((twoBlockQtilde hD w v J).submatrix (finCongr (by decide : 2 * 1 = 2))
            (finCongr (by decide : 2 * 1 = 2))).pfaffian) ∧
    (∃ (V : Type) (_ : Finite V) (D : _root_.Digraph V) (hD : D.IsAcyclic)
        (w : ∀ x y, D.AdjHom x y → ℤ) (J v : Fin 1 → V),
        (∀ x y e, 0 < w x y e) ∧ IsRevStembridgeDCompatible D J v ∧
        0 < revStembridgePathGF hD w J v ∧
        revStembridgePathGF hD w J v =
          ((Matrix.skewBlock (twoBlockQtilde hD w v J) (twoBlockQtildeCol hD w v J) 0).submatrix
            (finCongr (by decide : 2 * 1 = 1 + 1))
            (finCongr (by decide : 2 * 1 = 1 + 1))).pfaffian ∧
        revStembridgePathGF hD w J v = revIntervalPathGF1 hD w J (v 0)) := by
  let w : ∀ x y, (rightUpGrid 5 5).AdjHom x y → ℤ := fun _ _ _ ↦ 1
  let JE : Fin 2 → Fin 5 × Fin 5 := ![(0, 4), (0, 3)]
  let vE : Fin 2 → Fin 5 × Fin 5 := ![(2, 4), (3, 3)]
  have hcE : IsRevStembridgeDCompatible (rightUpGrid 5 5) JE vE := by
    rw [isRevStembridgeDCompatible_iff]
    intro b b' j j' hbb' hjj' P Q
    have hJb : (JE b).1.1 ≤ (JE b').1.1 ∧ (JE b').2.1 ≤ (JE b).2.1 := by
      fin_cases b <;> fin_cases b' <;> first | exact absurd hbb' (by decide) | decide
    have hvj : (vE j').1.1 ≤ (vE j).1.1 ∧ (vE j).2.1 ≤ (vE j').2.1 := by
      fin_cases j' <;> fin_cases j <;> first | exact absurd hjj' (by decide) | decide
    exact rightUpGrid_cross P Q hJb.1 hJb.2 hvj.1 hvj.2
  let FE : RevStembridgePathFamily (rightUpGrid 5 5) JE vE :=
    { src := id
      walk := fun j ↦ match j with
        | 0 => rightUpWalk (M := 5) (N := 5) (0, 4) (2, 4) (by decide) (by decide)
        | 1 => rightUpWalk (M := 5) (N := 5) (0, 3) (3, 3) (by decide) (by decide)
      disjoint := fun j₁ j₂ hne ↦ by
        fin_cases j₁ <;> fin_cases j₂
        · exact (hne rfl).elim
        · exact (gridWalk_disjoint_of_y _ _ (by decide : 3 < 4)).symm
        · exact gridWalk_disjoint_of_y _ _ (by decide : 3 < 4)
        · exact (hne rfl).elim }
  let JO : Fin 1 → Fin 5 × Fin 5 := ![(0, 4)]
  let vO : Fin 1 → Fin 5 × Fin 5 := ![(2, 4)]
  have hcO : IsRevStembridgeDCompatible (rightUpGrid 5 5) JO vO := by
    rw [isRevStembridgeDCompatible_iff]
    intro _ _ j j' _ hj'
    exact (hj'.ne (Subsingleton.elim j' j)).elim
  let FO : RevStembridgePathFamily (rightUpGrid 5 5) JO vO :=
    { src := fun _ ↦ 0
      walk := fun j ↦ match j with
        | 0 => rightUpWalk (M := 5) (N := 5) (0, 4) (2, 4) (by decide) (by decide)
      disjoint := fun j₁ j₂ hne ↦ (hne (Subsingleton.elim j₁ j₂)).elim }
  refine ⟨⟨_, inferInstance, rightUpGrid 5 5, rightUpGrid_isAcyclic 5 5, w, JE, vE,
      fun _ _ _ ↦ zero_lt_one, hcE, revStembridge_grid_pos FE,
      revStembridgePathGF_even (rightUpGrid_isAcyclic 5 5) w hcE (by decide)⟩,
    ⟨_, inferInstance, rightUpGrid 5 5, rightUpGrid_isAcyclic 5 5, w, JO, vO,
      fun _ _ _ ↦ zero_lt_one, hcO, revStembridge_grid_pos FO,
      revStembridgePathGF_odd (rightUpGrid_isAcyclic 5 5) w hcO (by decide),
      revStembridgePathGF_single (rightUpGrid_isAcyclic 5 5) w JO vO⟩⟩

/-- Positive-weight witnesses on `rightUpGrid 5 5` for Theorem `\label{stem2}` (`u → v ⊕ I`):
even (`r = 3, s = 1, p = 2`), odd (`r = 2, s = 1, p = 1`), and LGV degeneration
(`p = 0, r = s = 2`). -/
theorem exists_stembridgeVOI_pos_witnesses :
    (∃ (V : Type) (_ : Finite V) (D : _root_.Digraph V) (hD : D.IsAcyclic)
        (w : ∀ x y, D.AdjHom x y → ℤ) (hs : 1 ≤ 3) (u : Fin 3 → V) (v : Fin 1 → V)
        (I : Fin 2 → V),
        (∀ x y e, 0 < w x y e) ∧ IsStembridgeVOIDCompatible D u v I ∧
        0 < stembridgeVOIGF hD w hs u v I ∧
        stembridgeVOIGF hD w hs u v I =
          ((Matrix.skewBlock (twoBlockQ hD w u I) (twoBlockH hD w u v)
              (0 : _root_.Matrix (Fin 1) (Fin 1) ℤ)).submatrix
            (finCongr (by decide : 2 * 2 = 3 + 1))
            (finCongr (by decide : 2 * 2 = 3 + 1))).pfaffian) ∧
    (∃ (V : Type) (_ : Finite V) (D : _root_.Digraph V) (hD : D.IsAcyclic)
        (w : ∀ x y, D.AdjHom x y → ℤ) (hs : 1 ≤ 2) (u : Fin 2 → V) (v : Fin 1 → V)
        (I : Fin 1 → V),
        (∀ x y e, 0 < w x y e) ∧ IsStembridgeVOIDCompatible D u v I ∧
        0 < stembridgeVOIGF hD w hs u v I ∧
        stembridgeVOIGF hD w hs u v I =
          ((Matrix.skewBlock
              (Matrix.skewBlock (twoBlockQ hD w u I) (twoBlockQCol hD w u I) 0)
              (uBorderMatrix (twoBlockH hD w u v))
              (0 : _root_.Matrix (Fin 1) (Fin 1) ℤ)).submatrix
            (finCongr (by decide : 2 * 2 = (2 + 1) + 1))
            (finCongr (by decide : 2 * 2 = (2 + 1) + 1))).pfaffian) ∧
    (∃ (V : Type) (_ : Finite V) (D : _root_.Digraph V) (hD : D.IsAcyclic)
        (w : ∀ x y, D.AdjHom x y → ℤ) (u v : Fin 2 → V),
        (∀ x y e, 0 < w x y e) ∧ IsStembridgeVOIDCompatible D u v (Fin.elim0 : Fin 0 → V) ∧
        0 < stembridgeVOIGF hD w le_rfl u v (Fin.elim0 : Fin 0 → V) ∧
        stembridgeVOIGF hD w le_rfl u v (Fin.elim0 : Fin 0 → V) =
          (_root_.Matrix.of fun i j : Fin 2 ↦
            totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w (u i) (v j)).det) := by
  let w : ∀ x y, (rightUpGrid 5 5).AdjHom x y → ℤ := fun _ _ _ ↦ 1
  -- 1. Even: r = 3, s = 1, p = 2
  let uE : Fin 3 → Fin 5 × Fin 5 := ![(0, 4), (0, 1), (1, 0)]
  let vE : Fin 1 → Fin 5 × Fin 5 := ![(2, 4)]
  let IE : Fin 2 → Fin 5 × Fin 5 := ![(4, 1), (4, 0)]
  have hcE : IsStembridgeVOIDCompatible (rightUpGrid 5 5) uE vE IE := by
    rw [isStembridgeVOIDCompatible_iff]
    intro i i' y y' hii' hy P Q
    have hu : (uE i).1.1 ≤ (uE i').1.1 ∧ (uE i').2.1 ≤ (uE i).2.1 := by
      fin_cases i <;> fin_cases i' <;> first | exact absurd hii' (by decide) | decide
    have ht : (y'.elim vE IE).1.1 ≤ (y.elim vE IE).1.1 ∧
        (y.elim vE IE).2.1 ≤ (y'.elim vE IE).2.1 := by
      rcases y' with j' | a' <;> rcases y with j | a
      · exact absurd ((twoBlockOrderLt_inl_inl (b := 2) j' j).mp hy)
          (not_lt_of_ge (Fin.le_of_eq (Subsingleton.elim j j')))
      · fin_cases j'; fin_cases a <;> decide
      · exact ((twoBlockOrderLt_inr_inl a' j).mp hy).elim
      · rw [twoBlockOrderLt_inr_inr] at hy
        fin_cases a' <;> fin_cases a <;> first | exact absurd hy (by decide) | decide
    exact rightUpGrid_cross P Q hu.1 hu.2 ht.1 ht.2
  let FE : StembridgeVOIFamily (rightUpGrid 5 5) (by decide : 1 ≤ 3) uE vE IE :=
    { dest := fun k ↦ k
      walk := fun i ↦ match i with
        | 0 => rightUpWalk (M := 5) (N := 5) (0, 4) (2, 4) (by decide) (by decide)
        | 1 => rightUpWalk (M := 5) (N := 5) (0, 1) (4, 1) (by decide) (by decide)
        | 2 => rightUpWalk (M := 5) (N := 5) (1, 0) (4, 0) (by decide) (by decide)
      disjoint := fun i₁ i₂ hne ↦ by
        fin_cases i₁ <;> fin_cases i₂
        · exact (hne rfl).elim
        · exact (gridWalk_disjoint_of_y _ _ (by decide : 1 < 4)).symm
        · exact (gridWalk_disjoint_of_y _ _ (by decide : 0 < 4)).symm
        · exact gridWalk_disjoint_of_y _ _ (by decide : 1 < 4)
        · exact (hne rfl).elim
        · exact (gridWalk_disjoint_of_y _ _ (by decide : 0 < 1)).symm
        · exact gridWalk_disjoint_of_y _ _ (by decide : 0 < 4)
        · exact gridWalk_disjoint_of_y _ _ (by decide : 0 < 1)
        · exact (hne rfl).elim }
  -- 2. Odd: r = 2, s = 1, p = 1
  let uO : Fin 2 → Fin 5 × Fin 5 := ![(0, 4), (0, 1)]
  let vO : Fin 1 → Fin 5 × Fin 5 := ![(2, 4)]
  let IO : Fin 1 → Fin 5 × Fin 5 := ![(4, 1)]
  have hcO : IsStembridgeVOIDCompatible (rightUpGrid 5 5) uO vO IO := by
    rw [isStembridgeVOIDCompatible_iff]
    intro i i' y y' hii' hy P Q
    have hu : (uO i).1.1 ≤ (uO i').1.1 ∧ (uO i').2.1 ≤ (uO i).2.1 := by
      fin_cases i <;> fin_cases i' <;> first | exact absurd hii' (by decide) | decide
    have ht : (y'.elim vO IO).1.1 ≤ (y.elim vO IO).1.1 ∧
        (y.elim vO IO).2.1 ≤ (y'.elim vO IO).2.1 := by
      rcases y' with j' | a' <;> rcases y with j | a
      · exact absurd ((twoBlockOrderLt_inl_inl (b := 1) j' j).mp hy)
          (not_lt_of_ge (Fin.le_of_eq (Subsingleton.elim j j')))
      · fin_cases j'; fin_cases a; decide
      · exact ((twoBlockOrderLt_inr_inl a' j).mp hy).elim
      · exact absurd ((twoBlockOrderLt_inr_inr (a := 1) a' a).mp hy)
          (not_lt_of_ge (Fin.le_of_eq (Subsingleton.elim a a')))
    exact rightUpGrid_cross P Q hu.1 hu.2 ht.1 ht.2
  let FO : StembridgeVOIFamily (rightUpGrid 5 5) (by decide : 1 ≤ 2) uO vO IO :=
    { dest := fun _ ↦ 0
      walk := fun i ↦ match i with
        | 0 => rightUpWalk (M := 5) (N := 5) (0, 4) (2, 4) (by decide) (by decide)
        | 1 => rightUpWalk (M := 5) (N := 5) (0, 1) (4, 1) (by decide) (by decide)
      disjoint := fun i₁ i₂ hne ↦ by
        fin_cases i₁ <;> fin_cases i₂
        · exact (hne rfl).elim
        · exact (gridWalk_disjoint_of_y _ _ (by decide : 1 < 4)).symm
        · exact gridWalk_disjoint_of_y _ _ (by decide : 1 < 4)
        · exact (hne rfl).elim }
  -- 3. LGV degeneration: p = 0, r = s = 2
  let uL : Fin 2 → Fin 5 × Fin 5 := ![(0, 4), (0, 3)]
  let vL : Fin 2 → Fin 5 × Fin 5 := ![(2, 4), (3, 3)]
  have hcL : IsStembridgeVOIDCompatible (rightUpGrid 5 5) uL vL
      (Fin.elim0 : Fin 0 → Fin 5 × Fin 5) := by
    rw [isStembridgeVOIDCompatible_iff]
    intro i i' y y' hii' hy P Q
    rcases y with j | b; swap; · exact b.elim0
    rcases y' with j' | b'; swap; · exact b'.elim0
    have hu : (uL i).1.1 ≤ (uL i').1.1 ∧ (uL i').2.1 ≤ (uL i).2.1 := by
      fin_cases i <;> fin_cases i' <;> first | exact absurd hii' (by decide) | decide
    have hv : (vL j').1.1 ≤ (vL j).1.1 ∧ (vL j).2.1 ≤ (vL j').2.1 := by
      rw [twoBlockOrderLt_inl_inl] at hy
      fin_cases j' <;> fin_cases j <;> first | exact absurd hy (by decide) | decide
    exact rightUpGrid_cross P Q hu.1 hu.2 hv.1 hv.2
  let FL : StembridgeVOIFamily (rightUpGrid 5 5) le_rfl uL vL (Fin.elim0 : Fin 0 → Fin 5 × Fin 5) :=
    { dest := fun k ↦ Fin.elim0 k
      walk := fun i ↦ match i with
        | 0 => rightUpWalk (M := 5) (N := 5) (0, 4) (2, 4) (by decide) (by decide)
        | 1 => rightUpWalk (M := 5) (N := 5) (0, 3) (3, 3) (by decide) (by decide)
      disjoint := fun i₁ i₂ hne ↦ by
        fin_cases i₁ <;> fin_cases i₂
        · exact (hne rfl).elim
        · exact (gridWalk_disjoint_of_y _ _ (by decide : 3 < 4)).symm
        · exact gridWalk_disjoint_of_y _ _ (by decide : 3 < 4)
        · exact (hne rfl).elim }
  refine ⟨⟨_, inferInstance, rightUpGrid 5 5, rightUpGrid_isAcyclic 5 5, w, by decide, uE, vE, IE,
      fun _ _ _ ↦ zero_lt_one, hcE, voi_grid_pos FE,
      stembridgeVOIGF_even (rightUpGrid_isAcyclic 5 5) w hcE (by decide)⟩,
    ⟨_, inferInstance, rightUpGrid 5 5, rightUpGrid_isAcyclic 5 5, w, by decide, uO, vO, IO,
      fun _ _ _ ↦ zero_lt_one, hcO, voi_grid_pos FO,
      stembridgeVOIGF_odd (rightUpGrid_isAcyclic 5 5) w hcO (by decide)⟩,
    ⟨_, inferInstance, rightUpGrid 5 5, rightUpGrid_isAcyclic 5 5, w, uL, vL,
      fun _ _ _ ↦ zero_lt_one, hcL, voi_grid_pos FL,
      stembridgeVOIGF_lgv_eq_det (rightUpGrid_isAcyclic 5 5) w hcL⟩⟩

end Section3Witnesses

/-! ### 2. Section 3.1 and Section 5 Errata Counterexamples -/

section RemainingErrata

/-- **Section 3.1 Erratum 1 (line 353 `\label{sin}` skew-symmetry typo):**
line 353 prints `⟨f₁(x), f₂(x)⟩ = -⟨f₁(x), f₂(x)⟩` instead of `-⟨f₂(x), f₁(x)⟩`. For unit
weight and `f₁ = brownianPsi α 1 0`, `f₂ = brownianPsi α 1 1` (`α k = k`),
`skewInner (fun _ ↦ 1) f₁ f₂ = brownianQ 0 1 1 > 0`, refuting `= -skewInner (fun _ ↦ 1) f₁ f₂`.
-/
theorem skewInner_printed_sign_counterexample :
    let α : ℕ → ℝ := fun k ↦ (k : ℝ)
    let w : ℝ → ℝ := fun _ ↦ 1
    let f₁ := SkewOrthogonal.brownianPsi α 1 0
    let f₂ := SkewOrthogonal.brownianPsi α 1 1
    skewInner w f₁ f₂ = SkewOrthogonal.brownianQ 0 1 1 ∧
      0 < skewInner w f₁ f₂ ∧
      skewInner w f₁ f₂ ≠ -skewInner w f₁ f₂ ∧
      skewInner w f₁ f₂ = -skewInner w f₂ f₁ := by
  intro α w f₁ f₂
  have hq : skewInner w f₁ f₂ = SkewOrthogonal.brownianQ 0 1 1 := by
    have hr1 : skewInner w f₁ f₂ = SkewOrthogonal.realSkewInner f₁ f₂ := by
      have h1 : skewInner (fun _ ↦ 1) (![f₁, f₂] (0 : Fin 2)) (![f₁, f₂] (1 : Fin 2)) =
          2 * ProbabilityTheory.skewGram Set.univ ![f₁, f₂] 0 1 :=
        skewInner_eq_two_mul_skewGram ![f₁, f₂] 0 1
      have h2 : SkewOrthogonal.realSkewInner (![f₁, f₂] (0 : Fin 2)) (![f₁, f₂] (1 : Fin 2)) =
          2 * ProbabilityTheory.skewGram Set.univ ![f₁, f₂] 0 1 :=
        SkewOrthogonal.realSkewInner_eq_two_mul_skewGram ![f₁, f₂] 0 1
      simpa [w] using h1.trans h2.symm
    have hr2 : SkewOrthogonal.realSkewInner f₁ f₂ = SkewOrthogonal.brownianQ 0 1 1 := by
      have hf1' : f₁ = fun x ↦ NonIntersectingWalks.brownianKernel 0 x 1 := by
        ext x; simp [f₁, SkewOrthogonal.brownianPsi_apply, α]
      have hf2' : f₂ = fun y ↦ NonIntersectingWalks.brownianKernel 1 y 1 := by
        ext y; simp [f₂, SkewOrthogonal.brownianPsi_apply, α]
      rw [hf1', hf2']
      rfl
    exact hr1.trans hr2
  have hpos : 0 < skewInner w f₁ f₂ := by
    rw [hq]; exact SkewOrthogonal.brownianQ_pos_of_lt zero_lt_one zero_lt_one
  have hf1 : MeasureTheory.Integrable fun x : ℝ ↦ f₁ x * w x := by
    simpa [w] using SkewOrthogonal.integrable_brownianPsi α zero_lt_one 0
  have hf2 : MeasureTheory.Integrable fun y : ℝ ↦ f₂ y * w y := by
    simpa [w] using SkewOrthogonal.integrable_brownianPsi α zero_lt_one 1
  exact ⟨hq, hpos, by linarith, skewInner_swap hf1 hf2⟩

/-- **Section 3.1 Erratum 2 (lines 355–357 `\label{sin}` pointwise Dirac-weight typo):**
interpreting the weight `w(x) = ∑_{v ∈ I} δ_{x = pos v}` as a pointwise indicator function on a
finite set `Set.range (pos ∘ I)` inside the Lebesgue double integral `skewInner w f₁ f₂` forces
`w =ᵐ[volume] 0`, so `skewInner w f₁ f₂ = 0` for all `f₁, f₂ : ℝ → ℝ` (including exact
interpolants matching `h(u^{(1)}, x)` and `h(u^{(2)}, x)` on `I`), whereas on `ladderDigraph 2`
with unit edge weights `u = ![0, 1]`, `I = ![2, 3]`, `intervalPathGF2 = 1 ≠ 0`. -/
theorem skewInner_diracWeight_counterexample :
    let D := ladderDigraph 2
    let hD := ladderDigraph_isAcyclic 2
    let wGraph : ∀ x y, D.AdjHom x y → ℝ := fun _ _ _ ↦ 1
    let u : Fin 2 → Fin 4 := ![0, 1]
    let I : Fin 2 → Fin 4 := ![2, 3]
    let pos : Fin 4 → ℝ := fun k ↦ (k.1 : ℝ)
    let wI : ℝ → ℝ := Set.indicator (Set.range (pos ∘ I)) (fun _ ↦ 1)
    let f₁ : ℝ → ℝ := fun x ↦ if x = pos (I 0) then 1 else 0
    let f₂ : ℝ → ℝ := fun x ↦ if x = pos (I 1) then 1 else 0
    (∀ a : Fin 2, f₁ (pos (I a)) =
        totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) wGraph (u 0) (I a)) ∧
      (∀ a : Fin 2, f₂ (pos (I a)) =
        totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) wGraph (u 1) (I a)) ∧
      (∀ g₁ g₂ : ℝ → ℝ, skewInner wI g₁ g₂ = 0) ∧
      intervalPathGF2 hD wGraph I (u 0) (u 1) = 1 ∧
      skewInner wI f₁ f₂ ≠ intervalPathGF2 hD wGraph I (u 0) (u 1) := by
  intro D hD wGraph u I pos wI f₁ f₂
  have htw (a b : Fin 4) :
      totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) wGraph a b =
        if a.1 < 2 ∧ b.1 = a.1 + 2 then 1 else if a = b then 1 else 0 := by
    have hz := ladder_totalPathWeight_eq (N := 2) (fun _ ↦ 1)
      (fun _ _ _ ↦ 1) (fun _ _ _ ↦ rfl) a b
    have hmap : ((totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD)
        (fun _ _ _ ↦ (1 : ℤ)) a b : ℤ) : ℝ) =
        totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) wGraph a b := by
      rw [totalPathWeight_def, totalPathWeight_def, Int.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [pathWeight_def, pathWeight_def, Int.cast_list_prod]; simp [wGraph]
    rw [← hmap, hz]; split_ifs <;> norm_num
  have hf1_eq : ∀ a : Fin 2, f₁ (pos (I a)) =
      totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) wGraph (u 0) (I a) := fun a ↦ by
    fin_cases a <;> simp [f₁, pos, I, u, htw]
  have hf2_eq : ∀ a : Fin 2, f₂ (pos (I a)) =
      totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) wGraph (u 1) (I a) := fun a ↦ by
    fin_cases a <;> simp [f₂, pos, I, u, htw]
  have hw_ae : wI =ᵐ[MeasureTheory.volume] 0 := by
    have hnull : MeasureTheory.volume (Set.range (pos ∘ I)) = 0 :=
      (Set.toFinite (Set.range (pos ∘ I))).measure_zero MeasureTheory.volume
    filter_upwards [MeasureTheory.compl_mem_ae_iff.mpr hnull] with x hx
    exact Set.indicator_of_notMem hx _
  have hskew : ∀ g₁ g₂ : ℝ → ℝ, skewInner wI g₁ g₂ = 0 := fun g₁ g₂ ↦ by
    rw [skewInner_def]
    refine MeasureTheory.integral_eq_zero_of_ae ?_
    filter_upwards [hw_ae] with x hx
    simp [hx]
  have hgf : intervalPathGF2 hD wGraph I (u 0) (u 1) = 1 := by
    rw [intervalPathGF2_def, Fin.sum_univ_two]
    simp [Fin.sum_univ_two, ordSign_def, htw, u, I]
  refine ⟨hf1_eq, hf2_eq, hskew, hgf, ?_⟩
  rw [hskew f₁ f₂, hgf]
  norm_num

/-- **Section 5 Erratum (`\label{pf2}`, lines 946–970 and 1008–1028):**
on `ladderDigraph 4` (`m = 1, n = 1, r = s = p = q = 2`, unit edge weights, `u = ![0, 1]`,
`I = ![4, 5]`, `J = ![2, 3]`, `v = ![6, 7]`), both `IsBlockDCompatible` and `IsBlockDSeparated`
hold and `multiBlockPathGF = 1 = (blockPfaffianMatrix ...).pfaffian`. Replacing the reversed
`Q̃_{J_0}(v_0^{(2-k)}, v_0^{(2-l)})` block by line 1023's printed unreversed
`Q̃_{J_0}(v_0^{(k)}, v_0^{(l)})` yields Pfaffian `-1 ≠ 1`, while swapping `I` and `J` in `Q` and
`Q̃` as printed in lines 1019–1023 yields Pfaffian `0 ≠ 1`. -/
theorem multiBlock_printed_swapped_and_unreversed_counterexample :
    let D := ladderDigraph 4
    let hD := ladderDigraph_isAcyclic 4
    let w : ∀ x y, D.AdjHom x y → ℤ := fun _ _ _ ↦ 1
    let u : ∀ _ : Fin 1, Fin 2 → Fin 8 := fun _ ↦ ![0, 1]
    let v : ∀ _ : Fin 1, Fin 2 → Fin 8 := fun _ ↦ ![6, 7]
    let I : ∀ _ : Fin 1, Fin 2 → Fin 8 := fun _ ↦ ![4, 5]
    let J : ∀ _ : Fin 1, Fin 2 → Fin 8 := fun _ ↦ ![2, 3]
    let heven : ∑ _ : Fin 1, 2 + ∑ _ : Fin 1, 2 = 2 * 2 := by decide
    let M_unrev : _root_.Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ :=
      (Matrix.skewBlock (twoBlockQ hD w (u 0) (I 0)) (twoBlockH hD w (u 0) (v 0))
        (_root_.Matrix.of fun j₁ j₂ : Fin 2 ↦
          revIntervalPathGF2 hD w (J 0) (v 0 j₁) (v 0 j₂))).submatrix
        (finCongr (by decide : 2 * 2 = 2 + 2)) (finCongr (by decide : 2 * 2 = 2 + 2))
    let M_swapped : _root_.Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ :=
      blockPfaffianMatrix hD w u v J I heven
    (∀ x y e, 0 < w x y e) ∧
      IsBlockDCompatible D (BlockOrder.inlFirst 1 1) u v I J ∧
      IsBlockDSeparated D u v I J ∧
      multiBlockPathGF hD w u v I J = 1 ∧
      (blockPfaffianMatrix hD w u v I J heven).pfaffian = 1 ∧
      M_unrev.IsAlternating ∧ M_unrev.pfaffian = -1 ∧
      M_unrev.pfaffian ≠ multiBlockPathGF hD w u v I J ∧
      M_swapped.IsAlternating ∧ M_swapped.pfaffian = 0 ∧
      M_swapped.pfaffian ≠ multiBlockPathGF hD w u v I J := by
  intro D hD w u v I J heven M_unrev M_swapped
  have hwalk {a b : Fin 8} (P : ArrowWalk D.AdjHom a b) (ha : a.1 < 4) (hb : 4 ≤ b.1) :
      a.1 + 4 = b.1 ∧ P.vertices = [a, b] := by
    cases P with
    | nil => omega
    | @cons m _ q' e =>
      have he := (ladderDigraph_adj_iff 4 m b).mp e.down
      cases q' with
      | nil => exact ⟨he.2.symm, by simp⟩
      | @cons m' _ _ e' =>
        exfalso; have he' := (ladderDigraph_adj_iff 4 m' m).mp e'.down; omega
  let srcPos : SrcIdx (fun _ : Fin 1 ↦ 2) ⊕ JIdx (fun _ : Fin 1 ↦ 2) → Fin 4
    | .inl ⟨_, i⟩ => i.castAdd 2
    | .inr ⟨_, b⟩ => b.natAdd 2
  let tgtPos : IIdx (fun _ : Fin 1 ↦ 2) ⊕ TgtIdx (fun _ : Fin 1 ↦ 2) → Fin 4
    | .inl ⟨_, a⟩ => a.castAdd 2
    | .inr ⟨_, j⟩ => j.natAdd 2
  have hsrcPos_val (x : SrcIdx (fun _ : Fin 1 ↦ 2) ⊕ JIdx (fun _ : Fin 1 ↦ 2)) :
      (srcVertex u J x).1 = (srcPos x).1 := by
    rcases x with ⟨k, i⟩ | ⟨l, b⟩
    · rw [srcVertex_inl]; obtain rfl : k = 0 := Subsingleton.elim k 0
      fin_cases i <;> rfl
    · rw [srcVertex_inr]; obtain rfl : l = 0 := Subsingleton.elim l 0
      fin_cases b <;> rfl
  have htgtPos_val (y : IIdx (fun _ : Fin 1 ↦ 2) ⊕ TgtIdx (fun _ : Fin 1 ↦ 2)) :
      (tgtVertex I v y).1 = (tgtPos y).1 + 4 := by
    rcases y with ⟨k, a⟩ | ⟨l, j⟩
    · rw [tgtVertex_inl]; obtain rfl : k = 0 := Subsingleton.elim k 0
      fin_cases a <;> rfl
    · rw [tgtVertex_inr]; obtain rfl : l = 0 := Subsingleton.elim l 0
      fin_cases j <;> rfl
  have hsrcPos_lt {x x' : SrcIdx (fun _ : Fin 1 ↦ 2) ⊕ JIdx (fun _ : Fin 1 ↦ 2)}
      (h : srcBlockLt (BlockOrder.inlFirst 1 1) x x') : srcPos x < srcPos x' := by
    rcases x with ⟨k₁, i₁⟩ | ⟨l₁, b₁⟩ <;> rcases x' with ⟨k₂, i₂⟩ | ⟨l₂, b₂⟩
    · simp only [srcBlockLt_inl_inl] at h
      obtain rfl : k₁ = 0 := Subsingleton.elim k₁ 0
      obtain rfl : k₂ = 0 := Subsingleton.elim k₂ 0
      rcases h with hlt | ⟨_, hlt⟩
      · exact absurd hlt (lt_irrefl 0)
      · exact hlt
    · obtain rfl : k₁ = 0 := Subsingleton.elim k₁ 0
      have hi1 : i₁.1 < 2 := i₁.isLt
      dsimp only [srcPos]; rw [Fin.lt_def]; simp; omega
    · obtain rfl : l₁ = 0 := Subsingleton.elim l₁ 0
      obtain rfl : k₂ = 0 := Subsingleton.elim k₂ 0
      simp at h
    · simp only [srcBlockLt_inr_inr] at h
      obtain rfl : l₁ = 0 := Subsingleton.elim l₁ 0
      obtain rfl : l₂ = 0 := Subsingleton.elim l₂ 0
      rcases h with hlt | ⟨_, hlt⟩
      · exact absurd hlt (lt_irrefl 0)
      · dsimp only [srcPos]; rw [Fin.lt_def]; simpa using hlt
  have htgtPos_lt {y' y : IIdx (fun _ : Fin 1 ↦ 2) ⊕ TgtIdx (fun _ : Fin 1 ↦ 2)}
      (h : tgtBlockLt (BlockOrder.inlFirst 1 1) y' y) : tgtPos y' < tgtPos y := by
    rcases y' with ⟨k₁, a₁⟩ | ⟨l₁, j₁⟩ <;> rcases y with ⟨k₂, a₂⟩ | ⟨l₂, j₂⟩
    · simp only [srcBlockLt_inl_inl] at h
      obtain rfl : k₁ = 0 := Subsingleton.elim k₁ 0
      obtain rfl : k₂ = 0 := Subsingleton.elim k₂ 0
      rcases h with hlt | ⟨_, hlt⟩
      · exact absurd hlt (lt_irrefl 0)
      · exact hlt
    · obtain rfl : k₁ = 0 := Subsingleton.elim k₁ 0
      have ha1 : a₁.1 < 2 := a₁.isLt
      dsimp only [tgtPos]; rw [Fin.lt_def]; simp; omega
    · obtain rfl : l₁ = 0 := Subsingleton.elim l₁ 0
      obtain rfl : k₂ = 0 := Subsingleton.elim k₂ 0
      simp at h
    · simp only [srcBlockLt_inr_inr] at h
      obtain rfl : l₁ = 0 := Subsingleton.elim l₁ 0
      obtain rfl : l₂ = 0 := Subsingleton.elim l₂ 0
      rcases h with hlt | ⟨_, hlt⟩
      · exact absurd hlt (lt_irrefl 0)
      · dsimp only [tgtPos]; rw [Fin.lt_def]; simpa using hlt
  have hcomp : IsBlockDCompatible D (BlockOrder.inlFirst 1 1) u v I J := by
    rw [isBlockDCompatible_iff]
    intro x x' y y' hx hy P Q _
    have h1 := (hwalk P (by rw [hsrcPos_val]; exact (srcPos x).isLt)
      (by rw [htgtPos_val]; omega)).1
    have h2 := (hwalk Q (by rw [hsrcPos_val]; exact (srcPos x').isLt)
      (by rw [htgtPos_val]; omega)).1
    rw [hsrcPos_val, htgtPos_val] at h1 h2
    have hlt1 := hsrcPos_lt hx
    have hlt2 := htgtPos_lt hy
    omega
  have hsep : IsBlockDSeparated D u v I J := by
    refine isBlockDSeparated_iff.mpr ⟨fun k k' hne ↦ ?_, fun l l' hne ↦ ?_, ?_⟩
    · exact absurd (Subsingleton.elim k k') hne
    · exact absurd (Subsingleton.elim l l') hne
    · intro k i a l b j P Q
      obtain rfl : k = 0 := Subsingleton.elim k 0
      obtain rfl : l = 0 := Subsingleton.elim l 0
      have hi : (u 0 i).1 < 2 := by fin_cases i <;> decide
      have ha : 4 ≤ (I 0 a).1 ∧ (I 0 a).1 < 6 := by fin_cases a <;> decide
      have hb : 2 ≤ (J 0 b).1 ∧ (J 0 b).1 < 4 := by fin_cases b <;> decide
      have hj : 6 ≤ (v 0 j).1 := by fin_cases j <;> decide
      obtain ⟨_, hv1⟩ := hwalk P (by omega) (by omega)
      obtain ⟨_, hv2⟩ := hwalk Q (by omega) (by omega)
      rw [areVertexDisjoint_def, hv1, hv2, List.Disjoint]
      intro z hz1 hz2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
      rcases hz1 with rfl | rfl <;> rcases hz2 with heq | heq
      · have := congrArg Fin.val heq; omega
      · have := congrArg Fin.val heq; omega
      · have := congrArg Fin.val heq; omega
      · have := congrArg Fin.val heq; omega
  have htw (a b : Fin 8) :
      totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w a b =
        if a.1 < 4 ∧ b.1 = a.1 + 4 then 1 else if a = b then 1 else 0 := by
    simpa [w, D] using ladder_totalPathWeight_eq (N := 4) (fun _ ↦ 1) w (fun _ _ _ ↦ rfl) a b
  let e := pfaffianIdxEquiv (fun _ : Fin 1 ↦ 2) (fun _ : Fin 1 ↦ 2) heven
  have he0 : (0 : Fin (2 * 2)) = e (.inl ⟨0, 0⟩) := by
    rw [Fin.ext_iff]; dsimp only [e]; rw [val_pfaffianIdxEquiv_inl, val_srcIdxEquivFin]; simp
  have he1 : (1 : Fin (2 * 2)) = e (.inl ⟨0, 1⟩) := by
    rw [Fin.ext_iff]; dsimp only [e]; rw [val_pfaffianIdxEquiv_inl, val_srcIdxEquivFin]; simp
  have he2 : (2 : Fin (2 * 2)) = e (.inr ⟨0, 1⟩) := by
    rw [Fin.ext_iff]; dsimp only [e]
    rw [val_pfaffianIdxEquiv_inr, tgtIdxRevEquivFin_apply, Fin.val_rev, val_srcIdxEquivFin]; simp
  have he3 : (3 : Fin (2 * 2)) = e (.inr ⟨0, 0⟩) := by
    rw [Fin.ext_iff]; dsimp only [e]
    rw [val_pfaffianIdxEquiv_inr, tgtIdxRevEquivFin_apply, Fin.val_rev, val_srcIdxEquivFin]; simp
  have hpf_rep : (blockPfaffianMatrix hD w u v I J heven).pfaffian = 1 := by
    rw [← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian
        (isAlternating_blockPfaffianMatrix hD w u v I J heven),
      _root_.Matrix.IsAlternating.pfaffian_two, he0, he1, he2, he3]
    dsimp only [e]
    simp only [blockPfaffianMatrix_inl_inl, blockPfaffianMatrix_inl_inr,
      blockPfaffianMatrix_inr_inr, ↓reduceDIte, intervalPathGF2_def, revIntervalPathGF2_def,
      ordSign_def, htw, u, v, I, J, Fin.sum_univ_two]
    decide
  have hgf : multiBlockPathGF hD w u v I J = 1 := by
    rw [← blockPfaffianMatrix_pfaffian_eq_multiBlockPathGF hD w (BlockOrder.inlFirst 1 1)
      hcomp hsep heven, hpf_rep]
  have hQtilde_unrev_alt :
      (_root_.Matrix.of fun j₁ j₂ : Fin 2 ↦
        revIntervalPathGF2 hD w (J 0) (v 0 j₁) (v 0 j₂)).IsAlternating :=
    _root_.Matrix.isAlternating_iff.mpr
      ⟨_root_.Matrix.ext fun j₁ j₂ ↦ by
        simp [revIntervalPathGF2_swap hD w (J 0) (v 0 j₂) (v 0 j₁)],
       fun j ↦ by simp⟩
  have hMunrev_alt : M_unrev.IsAlternating :=
    (Matrix.IsAlternating.skewBlock (isAlternating_twoBlockQ hD w (u 0) (I 0)) _
      hQtilde_unrev_alt).submatrix _
  have hMunrev_pf : M_unrev.pfaffian = -1 := by
    rw [← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hMunrev_alt,
      _root_.Matrix.IsAlternating.pfaffian_two]
    dsimp only [M_unrev, _root_.Matrix.submatrix_apply]
    rw [show finCongr (by decide : 2 * 2 = 2 + 2) 0 = Fin.castAdd 2 0 from Fin.ext rfl,
      show finCongr (by decide : 2 * 2 = 2 + 2) 1 = Fin.castAdd 2 1 from Fin.ext rfl,
      show finCongr (by decide : 2 * 2 = 2 + 2) 2 = Fin.natAdd 2 0 from Fin.ext rfl,
      show finCongr (by decide : 2 * 2 = 2 + 2) 3 = Fin.natAdd 2 1 from Fin.ext rfl]
    simp only [Matrix.skewBlock_castAdd_castAdd, Matrix.skewBlock_castAdd_natAdd,
      Matrix.skewBlock_natAdd_natAdd, twoBlockQ_apply, twoBlockH_apply, _root_.Matrix.of_apply,
      intervalPathGF2_def, revIntervalPathGF2_def, ordSign_def, htw, u, v, I, J, Fin.sum_univ_two,
      show (0 : Fin 2).rev = 1 from rfl, show (1 : Fin 2).rev = 0 from rfl]
    decide
  have hMswap_alt : M_swapped.IsAlternating := isAlternating_blockPfaffianMatrix hD w u v J I heven
  have hMswap_pf : M_swapped.pfaffian = 0 := by
    rw [← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hMswap_alt,
      _root_.Matrix.IsAlternating.pfaffian_two]
    dsimp only [M_swapped]
    rw [he0, he1, he2, he3]
    dsimp only [e]
    simp only [blockPfaffianMatrix_inl_inl, blockPfaffianMatrix_inl_inr,
      blockPfaffianMatrix_inr_inr, ↓reduceDIte, intervalPathGF2_def, revIntervalPathGF2_def,
      ordSign_def, htw, u, v, I, J, Fin.sum_univ_two]
    decide
  refine ⟨fun _ _ _ ↦ zero_lt_one, hcomp, hsep, hgf, hpf_rep, hMunrev_alt, hMunrev_pf,
    ?_, hMswap_alt, hMswap_pf, ?_⟩ <;> omega

end RemainingErrata

end PathPfaffians
end Papers.arxiv_2404_00281
