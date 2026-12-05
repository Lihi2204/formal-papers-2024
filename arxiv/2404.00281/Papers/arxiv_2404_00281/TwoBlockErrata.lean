/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2404_00281.TwoBlockPfaffians

/-!
# Ladder Digraph Toolkit and Section 4.1 Errata Counterexamples

Disjoint-ladder bipartite digraph toolkit and concrete positive-weight counterexamples for the
Section 4.1 errata (`stembridge_Mar29.tex`, lines 678 and 710–713) of Zong-Jun Yao and Shi-Hao Li,
*Non-intersecting path explanation for block Pfaffians and applications into skew-orthogonal
polynomials* (`arXiv:2404.00281`, `stembridge_Mar29.tex`):

1. **Bipartite ladder digraph `ladderDigraph N`**: acyclicity (`ladderDigraph_isAcyclic`), explicit
   `totalPathWeight` formula (`ladder_totalPathWeight_eq`), and `D`-compatibility/`D`-separation
   criterion (`ladder_isTwoBlock_compat_sep_of_blocks`).
2. **Section 4.1 errata counterexamples**:
   * `twoBlockQtildeColPrinted_eo_counterexample`: replacing descending `twoBlockQtildeCol` with
     printed line 678 unreversed `twoBlockQtildeColPrinted` breaks `\label{pf3}` (`6 ≠ 14`).
   * `twoBlockQtildeColPrinted_oo_counterexample`: replacing `twoBlockQtildeCol` with printed line
     678 unreversed `twoBlockQtildeColPrinted` breaks `\label{pf4.2}` (`30 ≠ 70`).
   * `twoBlockMatrixOE_printed_zero_counterexample`: placing `0` in the bottom-right `s × s`
     `(3,3)` block as printed in lines 710–713 breaks `\label{pf4}` (`0 ≠ 1`).

All declarations live strictly in `namespace Papers.arxiv_2404_00281` under standard Lean axioms.
-/

public section

open scoped BigOperators _root_.Matrix

namespace Papers.arxiv_2404_00281
namespace PathPfaffians

open TauCeti

/-! ### 1. Disjoint-Ladder Bipartite Digraph `ladderDigraph` -/

section LadderDigraph

/-- Disjoint bipartite ladder digraph on `Fin (2 * N)` with directed edges `k ↦ k + N`
(`k < N`). -/
def ladderDigraph (N : ℕ) : _root_.Digraph (Fin (2 * N)) where
  Adj a b := a.1 < N ∧ b.1 = a.1 + N

theorem ladderDigraph_adj_iff (N : ℕ) (a b : Fin (2 * N)) :
    (ladderDigraph N).Adj a b ↔ a.1 < N ∧ b.1 = a.1 + N := by rfl

/-- `ladderDigraph N` is acyclic. -/
theorem ladderDigraph_isAcyclic (N : ℕ) : (ladderDigraph N).IsAcyclic := by
  have htrans : ∀ {a b : Fin (2 * N)},
      Relation.TransGen (ladderDigraph N).Adj a b → a.1 < N ∧ b.1 = a.1 + N := by
    intro a b hab
    induction hab with
    | single h => exact (ladderDigraph_adj_iff N _ _).mp h
    | @tail b c _ hbc ih =>
      exfalso; have := ((ladderDigraph_adj_iff N b c).mp hbc).1; omega
  intro x hx; have h := htrans hx; omega

private def ladderWalk {N : ℕ} {a b : Fin (2 * N)} (h1 : a.1 < N) (h2 : b.1 = a.1 + N) :
    ArrowWalk (ladderDigraph N).AdjHom a b :=
  ArrowWalk.cons (ArrowWalk.nil a) ⟨⟨h1, h2⟩⟩

/-- Closed-form `totalPathWeight` evaluation on `ladderDigraph N`. -/
theorem ladder_totalPathWeight_eq {N : ℕ} (w : Fin N → ℤ)
    (wf : ∀ x y, (ladderDigraph N).AdjHom x y → ℤ)
    (hwf : ∀ x y (e : (ladderDigraph N).AdjHom x y),
      wf x y e = w ⟨x.1, ((ladderDigraph_adj_iff N x y).mp e.down).1⟩)
    (a b : Fin (2 * N)) :
    totalPathWeight ((ladderDigraph N).isAcyclic_iff_quiverIsAcyclic.mp
        (ladderDigraph_isAcyclic N)) wf a b =
      if h : a.1 < N ∧ b.1 = a.1 + N then w ⟨a.1, h.1⟩
      else if a = b then 1 else 0 := by
  by_cases h1 : a.1 < N ∧ b.1 = a.1 + N
  · let hu : Unique (ArrowWalk (ladderDigraph N).AdjHom a b) :=
      { default := ladderWalk h1.1 h1.2
        uniq := fun p ↦ by
          cases p with
          | nil => exfalso; omega
          | @cons m _ q e =>
            have he := (ladderDigraph_adj_iff N m b).mp e.down
            have hm : a = m := by
              cases q with
              | nil => rfl
              | @cons m' _ q' e' =>
                exfalso; have he' := (ladderDigraph_adj_iff N m' m).mp e'.down; omega
            subst hm
            cases q with
            | nil => cases e; rfl
            | @cons m' _ q' e' =>
              exfalso; have he' := (ladderDigraph_adj_iff N m' a).mp e'.down; omega }
    rw [dite_eq_left h1, totalPathWeight_def, Finset.sum_eq_single hu.default]
    · change pathWeight wf (ladderWalk h1.1 h1.2) = _
      dsimp only [ladderWalk]
      rw [pathWeight_cons]; simp [hwf]
    · intro x _ hx; exact (hx (hu.uniq x)).elim
    · exact fun h ↦ (h (mem_arrowWalkFinset _ _)).elim
  · rw [dite_eq_right h1]
    split_ifs with heq
    · subst heq; exact totalPathWeight_self _ _ _
    · refine totalPathWeight_eq_zero_of_isEmpty _ _ ⟨fun p ↦ ?_⟩
      cases p with
      | nil => exact heq rfl
      | @cons m _ q e =>
        have he := (ladderDigraph_adj_iff N m b).mp e.down
        cases q with
        | nil => exact h1 he
        | @cons m' _ q' e' =>
          have he' := (ladderDigraph_adj_iff N m' m).mp e'.down; omega

/-- Criterion for `IsTwoBlockDCompatible` and `IsTwoBlockDSeparated` on `ladderDigraph N`. -/
theorem ladder_isTwoBlock_compat_sep_of_blocks {N r s p q : ℕ}
    (u : Fin r → Fin (2 * N)) (v : Fin s → Fin (2 * N))
    (I : Fin p → Fin (2 * N)) (J : Fin q → Fin (2 * N))
    (hsrc_bij : ∀ x : Fin q ⊕ Fin r, ∃ c : Fin N, (Sum.elim J u x).1 = c.1)
    (htgt_bij : ∀ y : Fin s ⊕ Fin p, ∃ d : Fin N, (Sum.elim v I y).1 = d.1 + N)
    (hord : ∀ {x x' : Fin q ⊕ Fin r} {y y' : Fin s ⊕ Fin p},
      twoBlockOrderLt x x' → twoBlockOrderLt y' y →
      (Sum.elim J u x).1 + N = (Sum.elim v I y).1 →
      (Sum.elim J u x').1 + N = (Sum.elim v I y').1 → False)
    (hsep_cond : ∀ (i : Fin r) (a : Fin p) (b : Fin q) (j : Fin s),
      (u i).1 + N = (I a).1 → (J b).1 + N = (v j).1 →
      (u i).1 ≠ (J b).1 ∧ (I a).1 ≠ (v j).1) :
    IsTwoBlockDCompatible (ladderDigraph N) u v I J ∧
      IsTwoBlockDSeparated (ladderDigraph N) u v I J := by
  have hwalk_eq {x y : Fin (2 * N)} (P : ArrowWalk (ladderDigraph N).AdjHom x y)
      (hx : x.1 < N) (hy : N ≤ y.1) : x.1 + N = y.1 ∧ P.vertices = [x, y] := by
    cases P with
    | nil => omega
    | @cons m _ q e =>
      have he := (ladderDigraph_adj_iff N m y).mp e.down
      cases q with
      | nil => exact ⟨he.2.symm, by simp⟩
      | @cons m' _ q' e' =>
        exfalso; have he' := (ladderDigraph_adj_iff N m' m).mp e'.down; omega
  refine ⟨isTwoBlockDCompatible_iff.mpr fun x x' y y' hx hy P Q _ ↦ ?_,
    isTwoBlockDSeparated_iff.mpr fun i a b j P Q ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hsrc_bij x; obtain ⟨c', hc'⟩ := hsrc_bij x'
    obtain ⟨d, hd⟩ := htgt_bij y; obtain ⟨d', hd'⟩ := htgt_bij y'
    have h1 : (Sum.elim J u x).1 + N = (Sum.elim v I y).1 :=
      (hwalk_eq P (by rw [hc]; exact c.isLt) (by rw [hd]; omega)).1
    have h2 : (Sum.elim J u x').1 + N = (Sum.elim v I y').1 :=
      (hwalk_eq Q (by rw [hc']; exact c'.isLt) (by rw [hd']; omega)).1
    exact hord hx hy h1 h2
  · obtain ⟨c, hc⟩ := hsrc_bij (.inr i); obtain ⟨c', hc'⟩ := hsrc_bij (.inl b)
    obtain ⟨d, hd⟩ := htgt_bij (.inr a); obtain ⟨d', hd'⟩ := htgt_bij (.inl j)
    dsimp only [Sum.elim_inl, Sum.elim_inr] at hc hc' hd hd'
    obtain ⟨h1, hv1⟩ := hwalk_eq P (by rw [hc]; exact c.isLt) (by rw [hd]; omega)
    obtain ⟨h2, hv2⟩ := hwalk_eq Q (by rw [hc']; exact c'.isLt) (by rw [hd']; omega)
    have hne := hsep_cond i a b j h1 h2
    rw [areVertexDisjoint_def, hv1, hv2, List.Disjoint]
    intro z hz1 hz2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz1 hz2
    rcases hz1 with rfl | rfl <;> rcases hz2 with heq | heq
    · exact hne.1 (congrArg Fin.val heq)
    · have := congrArg Fin.val heq; omega
    · have := congrArg Fin.val heq; omega
    · exact hne.2 (congrArg Fin.val heq)

end LadderDigraph

/-! ### 2. Section 4.1 Errata Counterexamples -/

section ErrataCounterexamples

/-- **Section 4.1 Erratum 1 (line 678 unreversed `Q̃_J` breaking `\label{pf3}` `.eo`):**
For `r = 0, s = 3` (`q = 3`), replacing `twoBlockQtildeCol` (`Q̃_J(v^{(s)}, …, v^{(1)})`) by the
printed `twoBlockQtildeColPrinted` (`Q̃_J(v^{(1)}, …, v^{(s)})`) gives Pfaffian `14` whereas
`twoBlockParityGF ... .eo = 6`. -/
theorem twoBlockQtildeColPrinted_eo_counterexample :
    let D := ladderDigraph 3
    let hD := ladderDigraph_isAcyclic 3
    let w : ∀ x y, D.AdjHom x y → ℤ := fun x _ _ ↦ (x.1 : ℤ) + 1
    let u : Fin 0 → Fin 6 := Fin.elim0
    let v : Fin 3 → Fin 6 := ![3, 4, 5]
    let I : Fin 0 → Fin 6 := Fin.elim0
    let J : Fin 3 → Fin 6 := ![0, 1, 2]
    let Mprinted : _root_.Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ :=
      (Matrix.skewBlock (twoBlockQ hD w u I) (vBorderMatrix (twoBlockH hD w u v))
        (Matrix.skewBlock (twoBlockQtilde hD w v J)
          (twoBlockQtildeColPrinted hD w v J) 0)).submatrix
        (finCongr (by decide : 2 * 2 = 0 + (3 + 1))) (finCongr (by decide : 2 * 2 = 0 + (3 + 1)))
    (∀ x y e, 0 < w x y e) ∧ IsTwoBlockDCompatible D u v I J ∧ IsTwoBlockDSeparated D u v I J ∧
      Mprinted.IsAlternating ∧ twoBlockParityGF hD w u v I J .eo = 6 ∧
      Mprinted.pfaffian = 14 ∧ Mprinted.pfaffian ≠ twoBlockParityGF hD w u v I J .eo := by
  intro D hD w u v I J Mprinted
  have hcs : IsTwoBlockDCompatible D u v I J ∧ IsTwoBlockDSeparated D u v I J := by
    refine ladder_isTwoBlock_compat_sep_of_blocks (N := 3) u v I J ?_ ?_ ?_
      (fun i _ _ _ _ _ ↦ Fin.elim0 i)
    · rintro (b | i); exacts [⟨b, by fin_cases b <;> rfl⟩, Fin.elim0 i]
    · rintro (j | a); exacts [⟨j, by fin_cases j <;> rfl⟩, Fin.elim0 a]
    · rintro (b | i) (b' | i') (j' | a') (j | a) hx hy h1 h2
      · fin_cases b <;> fin_cases b' <;> fin_cases j' <;> fin_cases j <;>
          simp_all [J, v]
      all_goals
        first | exact Fin.elim0 i | exact Fin.elim0 i' | exact Fin.elim0 a | exact Fin.elim0 a'
  have htw (a b : Fin 6) :
      totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w a b =
        if a.1 < 3 ∧ b.1 = a.1 + 3 then (a.1 : ℤ) + 1 else if a = b then 1 else 0 := by
    simpa [w, D] using ladder_totalPathWeight_eq (N := 3) (fun k ↦ (k.1 : ℤ) + 1) w
      (fun _ _ _ ↦ rfl) a b
  have hc0 : finCongr (by decide : 2 * 2 = 0 + (3 + 1)) 0 = Fin.natAdd 0 (Fin.castAdd 1 0) :=
    Fin.ext rfl
  have hc1 : finCongr (by decide : 2 * 2 = 0 + (3 + 1)) 1 = Fin.natAdd 0 (Fin.castAdd 1 1) :=
    Fin.ext rfl
  have hc2 : finCongr (by decide : 2 * 2 = 0 + (3 + 1)) 2 = Fin.natAdd 0 (Fin.castAdd 1 2) :=
    Fin.ext rfl
  have hc3 : finCongr (by decide : 2 * 2 = 0 + (3 + 1)) 3 = Fin.natAdd 0 (Fin.natAdd 3 0) :=
    Fin.ext rfl
  have hpf_rep : ((twoBlockMatrixEO hD w u v I J).submatrix
      (finCongr (by decide : 2 * 2 = 0 + (3 + 1)))
      (finCongr (by decide : 2 * 2 = 0 + (3 + 1)))).pfaffian = 6 := by
    rw [← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian
        (isAlternating_twoBlockMatrixEO hD w u v I J |>.submatrix _),
      _root_.Matrix.IsAlternating.pfaffian_two, twoBlockMatrixEO_def]
    dsimp only [_root_.Matrix.submatrix_apply]
    rw [hc0, hc1, hc2, hc3]
    simp only [Matrix.skewBlock_natAdd_natAdd, Matrix.skewBlock_castAdd_castAdd,
      Matrix.skewBlock_castAdd_natAdd, twoBlockQtilde_apply, twoBlockQtildeCol_apply,
      show (0 : Fin 3).rev = 2 from rfl, show (1 : Fin 3).rev = 1 from rfl,
      show (2 : Fin 3).rev = 0 from rfl,
      revIntervalPathGF2_def, revIntervalPathGF1_def, ordSign_def, htw, Fin.sum_univ_three]
    decide
  have hgf : twoBlockParityGF hD w u v I J .eo = 6 := by
    rw [← twoBlockMatrixEO_pfaffian_eq hD w hcs.1 hcs.2 (by decide : 0 + (3 + 1) = 2 * 2),
      hpf_rep]
  have hMalt : Mprinted.IsAlternating :=
    (Matrix.IsAlternating.skewBlock (isAlternating_twoBlockQ hD w u I) _
      (Matrix.IsAlternating.skewBlock (isAlternating_twoBlockQtilde hD w v J) _
        _root_.Matrix.isAlternating_zero)).submatrix _
  have hMpf : Mprinted.pfaffian = 14 := by
    rw [← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hMalt,
      _root_.Matrix.IsAlternating.pfaffian_two]
    dsimp only [Mprinted, _root_.Matrix.submatrix_apply]
    rw [hc0, hc1, hc2, hc3]
    simp only [Matrix.skewBlock_natAdd_natAdd, Matrix.skewBlock_castAdd_castAdd,
      Matrix.skewBlock_castAdd_natAdd, twoBlockQtilde_apply, twoBlockQtildeColPrinted_apply,
      show (0 : Fin 3).rev = 2 from rfl, show (1 : Fin 3).rev = 1 from rfl,
      show (2 : Fin 3).rev = 0 from rfl,
      revIntervalPathGF2_def, revIntervalPathGF1_def, ordSign_def, htw, Fin.sum_univ_three]
    decide
  refine ⟨fun x _ _ ↦ by dsimp [w]; omega, hcs.1, hcs.2, hMalt, hgf, hMpf, ?_⟩
  omega

/-- **Section 4.1 Erratum 2 (line 678 unreversed `Q̃_J` breaking `\label{pf4.2}` `.oo`):**
For `r = 1, s = 3` (`q = 3, p = 1`), replacing `twoBlockQtildeCol` by `twoBlockQtildeColPrinted`
gives Pfaffian `70` whereas `twoBlockParityGF ... .oo = 30`. -/
theorem twoBlockQtildeColPrinted_oo_counterexample :
    let D := ladderDigraph 4
    let hD := ladderDigraph_isAcyclic 4
    let w : ∀ x y, D.AdjHom x y → ℤ := fun x _ _ ↦ if x.1 = 3 then 5 else (x.1 : ℤ) + 1
    let u : Fin 1 → Fin 8 := ![3]
    let v : Fin 3 → Fin 8 := ![4, 5, 6]
    let I : Fin 1 → Fin 8 := ![7]
    let J : Fin 3 → Fin 8 := ![0, 1, 2]
    let Mprinted : _root_.Matrix (Fin (2 * 3)) (Fin (2 * 3)) ℤ :=
      (Matrix.skewBlock
        (Matrix.skewBlock (twoBlockQ hD w u I) (twoBlockQCol hD w u I) 0)
        (uvBorderMatrix (twoBlockH hD w u v))
        (Matrix.skewBlock (twoBlockQtilde hD w v J)
          (twoBlockQtildeColPrinted hD w v J) 0)).submatrix
        (finCongr (by decide : 2 * 3 = (1 + 1) + (3 + 1)))
        (finCongr (by decide : 2 * 3 = (1 + 1) + (3 + 1)))
    (∀ x y e, 0 < w x y e) ∧ IsTwoBlockDCompatible D u v I J ∧ IsTwoBlockDSeparated D u v I J ∧
      Mprinted.IsAlternating ∧ twoBlockParityGF hD w u v I J .oo = 30 ∧
      Mprinted.pfaffian = 70 ∧ Mprinted.pfaffian ≠ twoBlockParityGF hD w u v I J .oo := by
  intro D hD w u v I J Mprinted
  have hcs : IsTwoBlockDCompatible D u v I J ∧ IsTwoBlockDSeparated D u v I J := by
    refine ladder_isTwoBlock_compat_sep_of_blocks (N := 4) u v I J ?_ ?_ ?_ ?_
    · rintro (b | i); exacts [⟨b.castSucc, by fin_cases b <;> rfl⟩, ⟨3, by fin_cases i; rfl⟩]
    · rintro (j | a); exacts [⟨j.castSucc, by fin_cases j <;> rfl⟩, ⟨3, by fin_cases a; rfl⟩]
    · rintro (b | i) (b' | i') (j' | a') (j | a) hx hy h1 h2
      · fin_cases b <;> fin_cases b' <;> fin_cases j' <;> fin_cases j <;> simp_all [J, v]
      · fin_cases b <;> fin_cases b' <;> fin_cases j' <;> fin_cases a <;> simp_all [J, v, I]
      · fin_cases b <;> fin_cases b' <;> fin_cases a' <;> fin_cases j <;> simp_all [J, v, I]
      · fin_cases b <;> fin_cases b' <;> fin_cases a' <;> fin_cases a <;> simp_all [J, I]
      · fin_cases b <;> fin_cases i' <;> fin_cases j' <;> fin_cases j <;> simp_all [J, u, v]
      · fin_cases b <;> fin_cases i' <;> fin_cases j' <;> fin_cases a <;> simp_all [J, u, v, I]
      · fin_cases b <;> fin_cases i' <;> fin_cases a' <;> fin_cases j <;> simp_all [J, u, v, I]
      · fin_cases b <;> fin_cases i' <;> fin_cases a' <;> fin_cases a <;> simp_all [J, u, I]
      · simp at hx
      · simp at hx
      · simp at hx
      · simp at hx
      · fin_cases i; fin_cases i'; simp at hx
      · fin_cases i; fin_cases i'; simp at hx
      · fin_cases i; fin_cases i'; simp at hx
      · fin_cases i; fin_cases i'; simp at hx
    · intro i a b j h1 h2
      fin_cases i; fin_cases a; fin_cases b <;> fin_cases j <;> simp [u, J, I, v]
  have htw (a b : Fin 8) :
      totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w a b =
        if a.1 < 4 ∧ b.1 = a.1 + 4 then
          (if a.1 = 3 then 5 else (a.1 : ℤ) + 1) else if a = b then 1 else 0 := by
    simpa [w, D] using ladder_totalPathWeight_eq (N := 4)
      (fun k ↦ if k.1 = 3 then (5 : ℤ) else (k.1 : ℤ) + 1) w (fun _ _ _ ↦ rfl) a b
  let f := finCongr (by decide : 2 * 3 = (1 + 1) + (3 + 1))
  have hf0 : f 0 = Fin.castAdd 4 (Fin.castAdd 1 0) := Fin.ext rfl
  have hf1 : f 1 = Fin.castAdd 4 (Fin.natAdd 1 0) := Fin.ext rfl
  have hf2 : f 2 = Fin.natAdd 2 (Fin.castAdd 1 0) := Fin.ext rfl
  have hf3 : f 3 = Fin.natAdd 2 (Fin.castAdd 1 1) := Fin.ext rfl
  have hf4 : f 4 = Fin.natAdd 2 (Fin.castAdd 1 2) := Fin.ext rfl
  have hf5 : f 5 = Fin.natAdd 2 (Fin.natAdd 3 0) := Fin.ext rfl
  have hc0 : Fin.castAdd 1 (0 : Fin 1) = (0 : Fin 1).castSucc := rfl
  have hc30 : Fin.castAdd 1 (0 : Fin 3) = (0 : Fin 3).castSucc := rfl
  have hc31 : Fin.castAdd 1 (1 : Fin 3) = (1 : Fin 3).castSucc := rfl
  have hc32 : Fin.castAdd 1 (2 : Fin 3) = (2 : Fin 3).castSucc := rfl
  have hn3 : Fin.natAdd 3 (0 : Fin 1) = Fin.last 3 := Fin.ext rfl
  have hs1 : Fin.succ ((0 : Fin 5).succAbove 0) = (2 : Fin 6) := rfl
  have hs2 : Fin.succ ((0 : Fin 5).succAbove 1) = (3 : Fin 6) := rfl
  have hs3 : Fin.succ ((0 : Fin 5).succAbove 2) = (4 : Fin 6) := rfl
  have hs4 : Fin.succ ((0 : Fin 5).succAbove 3) = (5 : Fin 6) := rfl
  have hrow0 (C : _root_.Matrix (Fin 4) (Fin 4) ℤ) (l : Fin 5) (hl : l ≠ 0) :
      Matrix.skewBlock
        (Matrix.skewBlock (twoBlockQ hD w u I) (twoBlockQCol hD w u I) 0)
        (uvBorderMatrix (twoBlockH hD w u v)) C (f 0) (f l.succ) = 0 := by
    fin_cases l
    · exact (hl rfl).elim
    · change Matrix.skewBlock _ (uvBorderMatrix (twoBlockH hD w u v)) C (f 0) (f 2) = 0
      rw [hf0, hf2, Matrix.skewBlock_castAdd_natAdd, hc0, hc30,
        uvBorderMatrix_castSucc_castSucc, twoBlockH_apply, htw]; decide
    · change Matrix.skewBlock _ (uvBorderMatrix (twoBlockH hD w u v)) C (f 0) (f 3) = 0
      rw [hf0, hf3, Matrix.skewBlock_castAdd_natAdd, hc0, hc31,
        uvBorderMatrix_castSucc_castSucc, twoBlockH_apply, htw]; decide
    · change Matrix.skewBlock _ (uvBorderMatrix (twoBlockH hD w u v)) C (f 0) (f 4) = 0
      rw [hf0, hf4, Matrix.skewBlock_castAdd_natAdd, hc0, hc32,
        uvBorderMatrix_castSucc_castSucc, twoBlockH_apply, htw]; decide
    · change Matrix.skewBlock _ (uvBorderMatrix (twoBlockH hD w u v)) C (f 0) (f 5) = 0
      rw [hf0, hf5, Matrix.skewBlock_castAdd_natAdd, hc0, hn3,
        uvBorderMatrix_castSucc_last]
  have hpf_rep : ((twoBlockMatrixOO hD w u v I J).submatrix f f).pfaffian = 30 := by
    rw [← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian
        (isAlternating_twoBlockMatrixOO hD w u v I J |>.submatrix f),
      Matrix.IsAlternating.pfaffian_row_zero_single_nonzero _ (k := 0) (fun l hl ↦ by
        change (twoBlockMatrixOO hD w u v I J) (f 0) (f l.succ) = 0
        rw [twoBlockMatrixOO_def]
        exact hrow0 _ l hl)]
    have h44 : (((isAlternating_twoBlockMatrixOO hD w u v I J).submatrix f).submatrix
        (Fin.succ ∘ (0 : Fin (2 * 2 + 1)).succAbove)).pfaffian = 6 := by
      rw [_root_.Matrix.IsAlternating.pfaffian_two, twoBlockMatrixOO_def]
      dsimp only [_root_.Matrix.submatrix_apply, Function.comp_apply]
      rw [hs1, hs2, hs3, hs4, hf2, hf3, hf4, hf5]
      simp only [Matrix.skewBlock_natAdd_natAdd, Matrix.skewBlock_castAdd_castAdd,
        Matrix.skewBlock_castAdd_natAdd, twoBlockQtilde_apply, twoBlockQtildeCol_apply,
        show (0 : Fin 3).rev = 2 from rfl, show (1 : Fin 3).rev = 1 from rfl,
        show (2 : Fin 3).rev = 0 from rfl,
        revIntervalPathGF2_def, revIntervalPathGF1_def, ordSign_def, htw, Fin.sum_univ_three]
      decide
    rw [h44]
    change (-1 : ℤ) ^ 0 * twoBlockMatrixOO hD w u v I J (f 0) (f 1) * 6 = 30
    rw [twoBlockMatrixOO_def, hf0, hf1]
    simp only [Matrix.skewBlock_castAdd_castAdd, Matrix.skewBlock_castAdd_natAdd,
      twoBlockQCol_apply, intervalPathGF1_def, htw, Fin.sum_univ_one]
    decide
  have hgf : twoBlockParityGF hD w u v I J .oo = 30 := by
    rw [← twoBlockMatrixOO_pfaffian_eq hD w hcs.1 hcs.2
        (by decide : (1 + 1) + (3 + 1) = 2 * 3), hpf_rep]
  have hMalt : Mprinted.IsAlternating :=
    (Matrix.IsAlternating.skewBlock
      (Matrix.IsAlternating.skewBlock (isAlternating_twoBlockQ hD w u I) _
        _root_.Matrix.isAlternating_zero)
      _ (Matrix.IsAlternating.skewBlock (isAlternating_twoBlockQtilde hD w v J) _
        _root_.Matrix.isAlternating_zero)).submatrix _
  have hMpf : Mprinted.pfaffian = 70 := by
    rw [← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hMalt,
      Matrix.IsAlternating.pfaffian_row_zero_single_nonzero
        _ (k := 0) (fun l hl ↦ by
      change Matrix.skewBlock
        (Matrix.skewBlock (twoBlockQ hD w u I) (twoBlockQCol hD w u I) 0)
        (uvBorderMatrix (twoBlockH hD w u v))
        (Matrix.skewBlock (twoBlockQtilde hD w v J) (twoBlockQtildeColPrinted hD w v J) 0)
        (f 0) (f l.succ) = 0
      exact hrow0 _ l hl)]
    have h44 : (hMalt.submatrix (Fin.succ ∘ (0 : Fin (2 * 2 + 1)).succAbove)).pfaffian = 14 := by
      rw [_root_.Matrix.IsAlternating.pfaffian_two]
      dsimp only [Mprinted, _root_.Matrix.submatrix_apply, Function.comp_apply]
      rw [hs1, hs2, hs3, hs4]
      change Matrix.skewBlock _ _ _ (f 2) (f 3) * Matrix.skewBlock _ _ _ (f 4) (f 5) -
        Matrix.skewBlock _ _ _ (f 2) (f 4) * Matrix.skewBlock _ _ _ (f 3) (f 5) +
        Matrix.skewBlock _ _ _ (f 2) (f 5) * Matrix.skewBlock _ _ _ (f 3) (f 4) = 14
      rw [hf2, hf3, hf4, hf5]
      simp only [Matrix.skewBlock_natAdd_natAdd, Matrix.skewBlock_castAdd_castAdd,
        Matrix.skewBlock_castAdd_natAdd, twoBlockQtilde_apply, twoBlockQtildeColPrinted_apply,
        show (0 : Fin 3).rev = 2 from rfl, show (1 : Fin 3).rev = 1 from rfl,
        show (2 : Fin 3).rev = 0 from rfl,
        revIntervalPathGF2_def, revIntervalPathGF1_def, ordSign_def, htw, Fin.sum_univ_three]
      decide
    rw [h44]
    change (-1 : ℤ) ^ 0 * Mprinted 0 1 * 14 = 70
    dsimp only [Mprinted, _root_.Matrix.submatrix_apply]
    change (-1 : ℤ) ^ 0 * Matrix.skewBlock _ _ _ (f 0) (f 1) * 14 = 70
    rw [hf0, hf1]
    simp only [Matrix.skewBlock_castAdd_castAdd, Matrix.skewBlock_castAdd_natAdd,
      twoBlockQCol_apply, intervalPathGF1_def, htw, Fin.sum_univ_one]
    decide
  refine ⟨fun x _ _ ↦ by dsimp [w]; split_ifs <;> omega, hcs.1, hcs.2, hMalt, hgf, hMpf, ?_⟩
  omega

/-- **Section 4.1 Erratum 3 (lines 710–713 `\label{pf4}` `.oe` block-zero omission / swap):**
On `r = 1, s = 2` (`1 ≠ s` so the printed `(2,2)` `Q̃`-block cannot even match row/col block width
`1` of `Q_I`), placing `0` in the `(3,3)` bottom-right block as printed in `\label{pf4}` forces
the Pfaffian to `0` whereas `twoBlockParityGF ... .oe = 1`. -/
theorem twoBlockMatrixOE_printed_zero_counterexample :
    let D := ladderDigraph 3
    let hD := ladderDigraph_isAcyclic 3
    let w : ∀ x y, D.AdjHom x y → ℤ := fun _ _ _ ↦ 1
    let u : Fin 1 → Fin 6 := ![0]
    let v : Fin 2 → Fin 6 := ![4, 5]
    let I : Fin 1 → Fin 6 := ![3]
    let J : Fin 2 → Fin 6 := ![1, 2]
    let Mzero33 : _root_.Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ :=
      (Matrix.skewBlock
        (Matrix.skewBlock (twoBlockQ hD w u I) (twoBlockQCol hD w u I) 0)
        (uBorderMatrix (twoBlockH hD w u v))
        (0 : _root_.Matrix (Fin 2) (Fin 2) ℤ)).submatrix
        (finCongr (by decide : 2 * 2 = (1 + 1) + 2))
        (finCongr (by decide : 2 * 2 = (1 + 1) + 2))
    (∀ x y e, 0 < w x y e) ∧ IsTwoBlockDCompatible D u v I J ∧ IsTwoBlockDSeparated D u v I J ∧
      Mzero33.IsAlternating ∧ twoBlockParityGF hD w u v I J .oe = 1 ∧
      Mzero33.pfaffian = 0 ∧ Mzero33.pfaffian ≠ twoBlockParityGF hD w u v I J .oe := by
  intro D hD w u v I J Mzero33
  have hcs : IsTwoBlockDCompatible D u v I J ∧ IsTwoBlockDSeparated D u v I J := by
    refine ladder_isTwoBlock_compat_sep_of_blocks (N := 3) u v I J ?_ ?_ ?_ ?_
    · rintro (b | i); exacts [⟨b.succ, by fin_cases b <;> rfl⟩, ⟨0, by fin_cases i; rfl⟩]
    · rintro (j | a); exacts [⟨j.succ, by fin_cases j <;> rfl⟩, ⟨0, by fin_cases a; rfl⟩]
    · rintro (b | i) (b' | i') (j' | a') (j | a) hx hy h1 h2
      · fin_cases b <;> fin_cases b' <;> fin_cases j' <;> fin_cases j <;> simp_all [J, v]
      · fin_cases b <;> fin_cases b' <;> fin_cases j' <;> fin_cases a <;> simp_all [J, v, I]
      · fin_cases b <;> fin_cases b' <;> fin_cases a' <;> fin_cases j <;> simp_all [J, v, I]
      · fin_cases b <;> fin_cases b' <;> fin_cases a' <;> fin_cases a <;> simp_all [J, I]
      · fin_cases b <;> fin_cases i' <;> fin_cases j' <;> fin_cases j <;> simp_all [J, u, v]
      · fin_cases b <;> fin_cases i' <;> fin_cases j' <;> fin_cases a <;> simp_all [J, u, v, I]
      · fin_cases b <;> fin_cases i' <;> fin_cases a' <;> fin_cases j <;> simp_all [J, u, v, I]
      · fin_cases b <;> fin_cases i' <;> fin_cases a' <;> fin_cases a <;> simp_all [J, u, I]
      · simp at hx
      · simp at hx
      · simp at hx
      · simp at hx
      · fin_cases i; fin_cases i'; simp at hx
      · fin_cases i; fin_cases i'; simp at hx
      · fin_cases i; fin_cases i'; simp at hx
      · fin_cases i; fin_cases i'; simp at hx
    · intro i a b j h1 h2
      fin_cases i; fin_cases a; fin_cases b <;> fin_cases j <;> simp [u, J, I, v]
  have htw (a b : Fin 6) :
      totalPathWeight (D.isAcyclic_iff_quiverIsAcyclic.mp hD) w a b =
        if a.1 < 3 ∧ b.1 = a.1 + 3 then 1 else if a = b then 1 else 0 := by
    simpa [w, D] using ladder_totalPathWeight_eq (N := 3) (fun _ ↦ 1) w (fun _ _ _ ↦ rfl) a b
  let f := finCongr (by decide : 2 * 2 = (1 + 1) + 2)
  have hf0 : f 0 = Fin.castAdd 2 (Fin.castAdd 1 0) := Fin.ext rfl
  have hf1 : f 1 = Fin.castAdd 2 (Fin.natAdd 1 0) := Fin.ext rfl
  have hf2 : f 2 = Fin.natAdd 2 0 := Fin.ext rfl
  have hf3 : f 3 = Fin.natAdd 2 1 := Fin.ext rfl
  have hc0 : Fin.castAdd 1 (0 : Fin 1) = (0 : Fin 1).castSucc := rfl
  have hn1 : Fin.natAdd 1 (0 : Fin 1) = Fin.last 1 := Fin.ext rfl
  have hgf : twoBlockParityGF hD w u v I J .oe = 1 := by
    rw [← twoBlockMatrixOE_pfaffian_eq hD w hcs.1 hcs.2
        (by decide : (1 + 1) + 2 = 2 * 2),
      ← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian
        (isAlternating_twoBlockMatrixOE hD w u v I J |>.submatrix _),
      _root_.Matrix.IsAlternating.pfaffian_two, twoBlockMatrixOE_def]
    dsimp only [_root_.Matrix.submatrix_apply]
    rw [hf0, hf1, hf2, hf3]
    simp only [Matrix.skewBlock_castAdd_castAdd, Matrix.skewBlock_castAdd_natAdd,
      Matrix.skewBlock_natAdd_natAdd]
    simp only [hc0, hn1, uBorderMatrix_castSucc, uBorderMatrix_last, twoBlockQCol_apply,
      twoBlockH_apply, twoBlockQtilde_apply, show (0 : Fin 2).rev = 1 from rfl,
      show (1 : Fin 2).rev = 0 from rfl, intervalPathGF1_def, revIntervalPathGF2_def, ordSign_def,
      htw, Fin.sum_univ_one, Fin.sum_univ_two]
    decide
  have hMalt : Mzero33.IsAlternating :=
    (Matrix.IsAlternating.skewBlock
      (Matrix.IsAlternating.skewBlock (isAlternating_twoBlockQ hD w u I) _
        _root_.Matrix.isAlternating_zero)
      _ _root_.Matrix.isAlternating_zero).submatrix _
  have hMpf : Mzero33.pfaffian = 0 := by
    rw [← PaperLib.Matrix.IsAlternating.pfaffian_eq_pfaffian hMalt,
      _root_.Matrix.IsAlternating.pfaffian_two]
    dsimp only [Mzero33, _root_.Matrix.submatrix_apply]
    rw [hf0, hf1, hf2, hf3]
    simp only [Matrix.skewBlock_castAdd_castAdd, Matrix.skewBlock_castAdd_natAdd,
      Matrix.skewBlock_natAdd_natAdd]
    simp only [hc0, hn1, uBorderMatrix_castSucc, uBorderMatrix_last, twoBlockQCol_apply,
      twoBlockH_apply, _root_.Matrix.zero_apply, intervalPathGF1_def, htw, Fin.sum_univ_one]
    decide
  refine ⟨fun _ _ _ ↦ zero_lt_one, hcs.1, hcs.2, hMalt, hgf, hMpf, ?_⟩
  omega

end ErrataCounterexamples

end PathPfaffians
end Papers.arxiv_2404_00281
