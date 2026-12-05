module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Alexandru Zaharescu, "On
   the trajectories of a particle in a translation invariant involutive field",
   arXiv:2403.14894, https://arxiv.org/abs/2403.14894. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2403_14894.LTrajectories
public import Papers.arxiv_2403_14894.ParabolicTaxicab

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parabolic-Taxicab Closed Balls and Proof of Conjecture 1

This module defines the closed parabolic-taxicab ball $\mathscr{B}_{\mathrm{pc}}(C, r)$ and its
counting measure $\mu(\mathscr{B}_{\mathrm{pc}}(C, r))$ from Section 6.2 of Cristian Cobeli and
Alexandru Zaharescu, *On the trajectories of a particle in a translation invariant involutive
field* (`TrajectoriesArXiv.tex`, `arXiv:2403.14894`), establishes
an exact arithmetic characterization of $\mathscr{B}_{\mathrm{pc}}((0, 0), r)$, and proves
Conjecture `\label{ConjectureBallArea}` (`\eqref{eqAreaBall}`) unconditionally under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2403_14894.ballPC`, `Papers.arxiv_2403_14894.ballPCMeasure`:
  the closed parabolic-taxicab ball $\mathscr{B}_{\mathrm{pc}}(C, r)$ and its cardinality
  $\mu(\mathscr{B}_{\mathrm{pc}}(C, r))$.
- `Papers.arxiv_2403_14894.ballPC_diagTrans`,
  `Papers.arxiv_2403_14894.ballPCMeasure_diagTrans`:
  diagonal translation invariance of parabolic-taxicab balls and their measures.
- `Papers.arxiv_2403_14894.mem_ballPC_origin_iff`:
  exact characterization of `(x, y) ∈ ballPC (0, 0) r` via $|x - y| \le r$ and
  $-T_{\lfloor (r + |x - y|)/2 \rfloor} \le \mathrm{vertexL}(x, y) \le
  T_{\lfloor (r + |x - y|)/2 \rfloor} - T_{|x - y|}$.
- `Papers.arxiv_2403_14894.conjectureBallArea_even`,
  `Papers.arxiv_2403_14894.conjectureBallArea_odd`,
  `Papers.arxiv_2403_14894.conjectureBallArea`,
  `Papers.arxiv_2403_14894.conjectureBallArea_real`:
  complete proof of Conjecture `\label{ConjectureBallArea}` for all centers `(m, m)` and radii
  `r ≥ 0`.
- `Papers.arxiv_2403_14894.ballPCMeasure_origin_seq`,
  `Papers.arxiv_2403_14894.ballPCMeasure_third_diff`:
  the exact ball-measure sequence `\eqref{eqAB}` for `r = 0..17` (including Figure
  `\label{FigureBalls}` values `931` and `4349`) and its alternating `6, 4, 6, 4, ...` third
  differences.

## Source correspondence

* `TrajectoriesArXiv.tex` (`arXiv:2403.14894`):
  * Section 6.2: `ballPC`, `ballPCMeasure`, `ballPC_finite`, `ballPCMeasure_diagTrans`,
    `ballPCMeasure_origin_seq`, `ballPCMeasure_third_diff`.
  * `\label{ConjectureBallArea}`, `\eqref{eqAreaBall}`: `mem_ballPC_origin_iff`,
    `conjectureBallArea_even`, `conjectureBallArea_odd`, `conjectureBallArea`,
    `conjectureBallArea_real`.
  * `\label{FigureBalls}`: `ballPCMeasure_origin_10`, `ballPCMeasure_origin_17`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2403_14894

section BallDefinitions

/-- The closed parabolic-taxicab ball $\mathscr{B}_{\mathrm{pc}}(C, r)$ of center `C` and
radius `r`. -/
@[expose] def ballPC (C : ℤ × ℤ) (r : ℕ) : Set (ℤ × ℤ) :=
  {X : ℤ × ℤ | dP C X ≤ r}

/-- Defining formula for `ballPC`. -/
theorem ballPC_def (C : ℤ × ℤ) (r : ℕ) : ballPC C r = {X : ℤ × ℤ | dP C X ≤ r} := rfl

/-- Membership characterization for `ballPC`. -/
@[simp, grind =]
theorem mem_ballPC_iff (C X : ℤ × ℤ) (r : ℕ) : X ∈ ballPC C r ↔ dP C X ≤ r := Iff.rfl

/-- `ballPC C r` coincides with the set of elements of the finite list `reachWithin r C`. -/
theorem ballPC_eq_reachWithin (C : ℤ × ℤ) (r : ℕ) :
    ballPC C r = {X : ℤ × ℤ | X ∈ reachWithin r C} := by
  ext X
  exact (mem_reachWithin_iff_dP_le C X r).symm

/-- Every closed parabolic-taxicab ball is finite. -/
theorem ballPC_finite (C : ℤ × ℤ) (r : ℕ) : (ballPC C r).Finite := by
  rw [ballPC_eq_reachWithin]
  exact (reachWithin r C).finite_toSet

/-- The counting measure $\mu(\mathscr{B}_{\mathrm{pc}}(C, r)) =
\#\mathscr{B}_{\mathrm{pc}}(C, r)$. -/
@[expose] noncomputable def ballPCMeasure (C : ℤ × ℤ) (r : ℕ) : ℕ :=
  (ballPC C r).ncard

/-- Defining formula for `ballPCMeasure`. -/
theorem ballPCMeasure_def (C : ℤ × ℤ) (r : ℕ) : ballPCMeasure C r = (ballPC C r).ncard := rfl

/-- Diagonal translation equivariance of closed parabolic-taxicab balls. -/
theorem ballPC_diagTrans (h : ℤ) (C : ℤ × ℤ) (r : ℕ) :
    ballPC (diagTrans h C) r = diagTrans h '' ballPC C r := by
  ext X
  constructor
  · intro hX
    refine ⟨diagTrans (-h) X, ?_, by simp⟩
    rw [mem_ballPC_iff] at hX ⊢
    have heq := dP_diagTrans (-h) (diagTrans h C) X
    rw [diagTrans_neg_cancel] at heq
    rw [heq]
    exact hX
  · rintro ⟨Y, hY, rfl⟩
    rw [mem_ballPC_iff] at hY ⊢
    rwa [dP_diagTrans]

/-- Diagonal translation invariance of the ball measure `ballPCMeasure`. -/
theorem ballPCMeasure_diagTrans (h : ℤ) (C : ℤ × ℤ) (r : ℕ) :
    ballPCMeasure (diagTrans h C) r = ballPCMeasure C r := by
  rw [ballPCMeasure_def, ballPCMeasure_def, ballPC_diagTrans]
  exact Set.ncard_image_of_injective (ballPC C r) (diagTrans_injective h)

/-- Every closed ball centered on the principal diagonal `(m, m)` has the same measure as the ball
centered at `(0, 0)`. -/
theorem ballPCMeasure_diag (m : ℤ) (r : ℕ) :
    ballPCMeasure (m, m) r = ballPCMeasure (0, 0) r := by
  simpa using ballPCMeasure_diagTrans m (0, 0) r

end BallDefinitions

section SwapAndVertexSteps

/-- Coordinate swap `(x, y) ↦ (y, x)` is a graph automorphism of `parabolicTaxicabGraph`. -/
def swapGraphIso : parabolicTaxicabGraph ≃g parabolicTaxicabGraph where
  toFun := Prod.swap
  invFun := Prod.swap
  left_inv p := Prod.swap_swap p
  right_inv p := Prod.swap_swap p
  map_rel_iff' {u v} := by
    have hfwd : ∀ a b : ℤ × ℤ, parabolicTaxicabGraph.Adj a b →
        parabolicTaxicabGraph.Adj a.swap b.swap := by
      intro a b hab
      rcases (parabolicTaxicabGraph_adj _ _).mp hab with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (parabolicTaxicabGraph_adj _ _).mpr (Or.inr (Or.inl (lOp2_swap a).symm))
      · exact (parabolicTaxicabGraph_adj _ _).mpr (Or.inl (lOp1_swap a).symm)
      · exact (parabolicTaxicabGraph_adj _ _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rcases a with ⟨x, y⟩; rfl))))))
      · exact (parabolicTaxicabGraph_adj _ _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rcases a with ⟨x, y⟩; rfl))))))
      · exact (parabolicTaxicabGraph_adj _ _).mpr
          (Or.inr (Or.inr (Or.inl (by rcases a with ⟨x, y⟩; rfl))))
      · exact (parabolicTaxicabGraph_adj _ _).mpr
          (Or.inr (Or.inr (Or.inr (Or.inl (by rcases a with ⟨x, y⟩; rfl)))))
    constructor
    · intro huv
      simpa using hfwd u.swap v.swap huv
    · exact hfwd u v

/-- Parabolic-taxicab distance is symmetric under simultaneous coordinate swap. -/
theorem dP_swap (P Q : ℤ × ℤ) : dP P.swap Q.swap = dP P Q :=
  swapGraphIso.dist_eq P Q

/-- Parabolic-taxicab distance from `(0, 0)` is invariant under swapping the coordinates of `p`. -/
theorem dP_origin_swap (p : ℤ × ℤ) : dP (0, 0) p.swap = dP (0, 0) p :=
  dP_swap (0, 0) p

/-- Effect of `mOp1` on `vertexL`. -/
theorem vertexL_mOp1 (p : ℤ × ℤ) : vertexL (mOp1 p) = vertexL p - (p.1 - p.2) := by
  have h1 := two_mul_vertexL (mOp1 p)
  have h2 := two_mul_vertexL p
  simp only [mOp1_fst, mOp1_snd] at h1
  linarith

/-- Effect of `mOp2` on `vertexL`. -/
theorem vertexL_mOp2 (p : ℤ × ℤ) : vertexL (mOp2 p) = vertexL p + (p.1 - p.2) - 1 := by
  have h1 := two_mul_vertexL (mOp2 p)
  have h2 := two_mul_vertexL p
  simp only [mOp2_fst, mOp2_snd] at h1
  linarith

/-- Effect of `mOp3` on `vertexL`. -/
theorem vertexL_mOp3 (p : ℤ × ℤ) : vertexL (mOp3 p) = vertexL p + (p.1 - p.2) := by
  have h1 := two_mul_vertexL (mOp3 p)
  have h2 := two_mul_vertexL p
  simp only [mOp3_fst, mOp3_snd] at h1
  linarith

/-- Effect of `mOp4` on `vertexL`. -/
theorem vertexL_mOp4 (p : ℤ × ℤ) : vertexL (mOp4 p) = vertexL p - (p.1 - p.2) - 1 := by
  have h1 := two_mul_vertexL (mOp4 p)
  have h2 := two_mul_vertexL p
  simp only [mOp4_fst, mOp4_snd] at h1
  linarith

/-- Identity linking `vertexL`, `tri |x - y|`, and `max x y`. -/
theorem vertexL_add_tri_natAbs (p : ℤ × ℤ) :
    vertexL p + tri (p.1 - p.2).natAbs = max p.1 p.2 := by
  have h1 := two_mul_vertexL p
  have h2 := two_mul_tri (p.1 - p.2).natAbs
  have habs : ((p.1 - p.2).natAbs : ℤ) = |p.1 - p.2| := Int.natCast_natAbs _
  have hsq : |p.1 - p.2| ^ 2 = (p.1 - p.2) ^ 2 := sq_abs (p.1 - p.2)
  have hmax : 2 * max p.1 p.2 = p.1 + p.2 + |p.1 - p.2| := by
    rcases le_total p.1 p.2 with hle | hle
    · rw [max_eq_right hle, abs_of_nonpos (by omega)]; omega
    · rw [max_eq_left hle, abs_of_nonneg (by omega)]; omega
  rw [habs] at h2
  nlinarith

end SwapAndVertexSteps

section ExactCharacterization

private lemma tri_mono_le {a b : ℕ} (h : a ≤ b) : tri a ≤ tri b :=
  tri_strictMono.monotone h

private lemma walk_lower_bound_aux {p q : ℤ × ℤ}
    (w : parabolicTaxicabGraph.Walk p q) (hq : q = (0, 0)) :
    (p.1 - p.2).natAbs ≤ w.length ∧
      -tri ((w.length + (p.1 - p.2).natAbs) / 2) ≤ vertexL p := by
  induction w with
  | nil =>
    subst hq
    simp
  | @cons u v _ hadj w' ih =>
    rcases ih hq with ⟨habs, hmin⟩
    have hstep : parabolicTaxicabGraph.Adj v u := hadj.symm
    rcases (parabolicTaxicabGraph_adj _ _).mp hstep with rfl | rfl | rfl | rfl | rfl | rfl
    · constructor
      · simp only [lOp1_fst, lOp1_snd, SimpleGraph.Walk.length_cons] at habs ⊢; omega
      · rw [vertexL_lOp1]
        have hle : (w'.length + (v.1 - v.2).natAbs) / 2 ≤
            ((w'.length + 1) + ((lOp1 v).1 - (lOp1 v).2).natAbs) / 2 := by
          simp only [lOp1_fst, lOp1_snd]; omega
        have hm := tri_mono_le hle
        simpa [SimpleGraph.Walk.length_cons] using le_trans (neg_le_neg hm) hmin
    · constructor
      · simp only [lOp2_fst, lOp2_snd, SimpleGraph.Walk.length_cons] at habs ⊢; omega
      · rw [vertexL_lOp2]
        have hle : (w'.length + (v.1 - v.2).natAbs) / 2 ≤
            ((w'.length + 1) + ((lOp2 v).1 - (lOp2 v).2).natAbs) / 2 := by
          simp only [lOp2_fst, lOp2_snd]; omega
        have hm := tri_mono_le hle
        simpa [SimpleGraph.Walk.length_cons] using le_trans (neg_le_neg hm) hmin
    · constructor
      · simp only [mOp1_fst, mOp1_snd, SimpleGraph.Walk.length_cons] at habs ⊢; omega
      · rw [vertexL_mOp1, SimpleGraph.Walk.length_cons]
        simp only [mOp1_fst, mOp1_snd]
        by_cases hxy : v.2 ≤ v.1
        · set s := (w'.length + (v.1 - v.2).natAbs) / 2
          have hk : (w'.length + 1 + (v.1 + 1 - v.2).natAbs) / 2 = s + 1 := by omega
          have hdiv : v.1 - v.2 ≤ (s : ℤ) := by omega
          rw [hk, tri_succ]
          omega
        · have hk : (w'.length + 1 + (v.1 + 1 - v.2).natAbs) / 2 =
              (w'.length + (v.1 - v.2).natAbs) / 2 := by omega
          rw [hk]
          omega
    · constructor
      · simp only [mOp2_fst, mOp2_snd, SimpleGraph.Walk.length_cons] at habs ⊢; omega
      · rw [vertexL_mOp2, SimpleGraph.Walk.length_cons]
        simp only [mOp2_fst, mOp2_snd]
        by_cases hxy : v.1 ≤ v.2
        · set s := (w'.length + (v.1 - v.2).natAbs) / 2
          have hk : (w'.length + 1 + (v.1 - 1 - v.2).natAbs) / 2 = s + 1 := by omega
          have hdiv : v.2 - v.1 ≤ (s : ℤ) := by omega
          rw [hk, tri_succ]
          omega
        · have hk : (w'.length + 1 + (v.1 - 1 - v.2).natAbs) / 2 =
              (w'.length + (v.1 - v.2).natAbs) / 2 := by omega
          rw [hk]
          omega
    · constructor
      · simp only [mOp3_fst, mOp3_snd, SimpleGraph.Walk.length_cons] at habs ⊢; omega
      · rw [vertexL_mOp3, SimpleGraph.Walk.length_cons]
        simp only [mOp3_fst, mOp3_snd]
        by_cases hxy : v.1 ≤ v.2
        · set s := (w'.length + (v.1 - v.2).natAbs) / 2
          have hk : (w'.length + 1 + (v.1 - (v.2 + 1)).natAbs) / 2 = s + 1 := by omega
          have hdiv : v.2 - v.1 ≤ (s : ℤ) := by omega
          rw [hk, tri_succ]
          omega
        · have hk : (w'.length + 1 + (v.1 - (v.2 + 1)).natAbs) / 2 =
              (w'.length + (v.1 - v.2).natAbs) / 2 := by omega
          rw [hk]
          omega
    · constructor
      · simp only [mOp4_fst, mOp4_snd, SimpleGraph.Walk.length_cons] at habs ⊢; omega
      · rw [vertexL_mOp4, SimpleGraph.Walk.length_cons]
        simp only [mOp4_fst, mOp4_snd]
        by_cases hxy : v.2 ≤ v.1
        · set s := (w'.length + (v.1 - v.2).natAbs) / 2
          have hk : (w'.length + 1 + (v.1 - (v.2 - 1)).natAbs) / 2 = s + 1 := by omega
          have hdiv : v.1 - v.2 ≤ (s : ℤ) := by omega
          rw [hk, tri_succ]
          omega
        · have hk : (w'.length + 1 + (v.1 - (v.2 - 1)).natAbs) / 2 =
              (w'.length + (v.1 - v.2).natAbs) / 2 := by omega
          rw [hk]
          omega

private lemma dP_origin_le_of_bounds (r : ℕ) :
    ∀ p : ℤ × ℤ,
      (p.1 - p.2).natAbs ≤ r →
      -tri ((r + (p.1 - p.2).natAbs) / 2) ≤ vertexL p →
      vertexL p ≤ tri ((r + (p.1 - p.2).natAbs) / 2) - tri (p.1 - p.2).natAbs →
      dP (0, 0) p ≤ r := by
  induction r with
  | zero =>
    intro ⟨x, y⟩ hk hlo hhi
    have hxy : x = y := by omega
    subst hxy
    simp only [sub_self, Int.natAbs_zero, Nat.add_zero, Nat.zero_div, tri_zero, neg_zero,
      vertexL_diag] at hlo hhi
    have hx : x = 0 := by omega
    subst hx
    simp
  | succ r ih =>
    have hge : ∀ p : ℤ × ℤ, p.2 ≤ p.1 →
        (p.1 - p.2).natAbs ≤ r + 1 →
        -tri ((r + 1 + (p.1 - p.2).natAbs) / 2) ≤ vertexL p →
        vertexL p ≤ tri ((r + 1 + (p.1 - p.2).natAbs) / 2) - tri (p.1 - p.2).natAbs →
        dP (0, 0) p ≤ r + 1 := by
      intro p hle hk hlo hhi
      set k := (p.1 - p.2).natAbs
      set s := (r + 1 + k) / 2
      have hk_eq : (k : ℤ) = p.1 - p.2 := by omega
      by_cases hkr : k ≥ r
      · by_cases hk0 : k = 0
        · have hr0 : r = 0 := by omega
          subst hr0
          have hxy : p.1 = p.2 := by omega
          have hdiag : p = (p.1, p.1) := Prod.ext rfl hxy.symm
          rw [hdiag, vertexL_diag] at hlo hhi
          have hs0 : s = 0 := by omega
          rw [hs0, tri_zero] at hlo
          rw [hs0, hk0, tri_zero] at hhi
          have hx0 : p.1 = 0 := by omega
          rw [hdiag, hx0]
          simp
        · have hs_eq : s = k := by omega
          have htriv : tri s - tri k = 0 := by rw [hs_eq, sub_self]
          rw [hs_eq] at hlo
          rw [htriv] at hhi
          by_cases hm : -tri (k - 1) ≤ vertexL p
          · have hk1 : ((lOp1 p).1 - (lOp1 p).2).natAbs = k - 1 := by
              simp only [lOp1_fst, lOp1_snd]; omega
            have hs1 : (r + (k - 1)) / 2 = k - 1 := by omega
            have hstep := ih (lOp1 p) (by omega)
              (by rw [hk1, hs1, vertexL_lOp1]; exact hm)
              (by rw [hk1, hs1, vertexL_lOp1, sub_self]; exact hhi)
            have htri1 : dP (lOp1 p) p ≤ 1 := by
              rw [dP_comm]
              exact dP_step_lOp1 p
            exact le_trans (dP_triangle (0, 0) (lOp1 p) p) (Nat.add_le_add hstep htri1)
          · have hk1 : ((mOp3 p).1 - (mOp3 p).2).natAbs = k - 1 := by
              simp only [mOp3_fst, mOp3_snd]; omega
            have hs1 : (r + (k - 1)) / 2 = k - 1 := by omega
            have htrik : tri k = tri (k - 1) + (k : ℤ) := by
              have := tri_succ (k - 1)
              have hksucc : k - 1 + 1 = k := by omega
              rw [hksucc] at this
              omega
            have hktri : (k : ℤ) ≤ tri (k - 1) + 1 := by
              have h2 := two_mul_tri (k - 1)
              have hk1z : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
              rw [hk1z] at h2
              have hsq : 0 ≤ ((k : ℤ) - 1) * ((k : ℤ) - 2) := by
                rcases le_or_gt k 1 with hk1' | hk2
                · have hk1'' : k = 1 := by omega
                  rw [hk1'']; norm_num
                · nlinarith
              nlinarith
            have hvm : vertexL (mOp3 p) = vertexL p + (k : ℤ) := by
              rw [vertexL_mOp3, hk_eq]
            have hstep := ih (mOp3 p) (by omega)
              (by rw [hk1, hs1, hvm]; omega)
              (by rw [hk1, hs1, sub_self, hvm]; omega)
            have htri1 : dP (mOp3 p) p ≤ 1 := by
              rw [dP_comm]
              exact dP_le_evalStepList [4] p
            exact le_trans (dP_triangle (0, 0) (mOp3 p) p) (Nat.add_le_add hstep htri1)
      · have hkle : k + 1 ≤ r := by omega
        have hs_eq : (r + (k + 1)) / 2 = s := by omega
        have hks : k + 1 ≤ s := by omega
        have htri_le : tri (k + 1) ≤ tri s := tri_mono_le hks
        by_cases hm : vertexL p ≤ 0
        · have hk1 : ((lOp2 p).1 - (lOp2 p).2).natAbs = k + 1 := by
            simp only [lOp2_fst, lOp2_snd]; omega
          have hstep := ih (lOp2 p) (by omega)
            (by rw [hk1, hs_eq, vertexL_lOp2]; exact hlo)
            (by rw [hk1, hs_eq, vertexL_lOp2]; omega)
          have htri1 : dP (lOp2 p) p ≤ 1 := by
            rw [dP_comm]
            exact dP_step_lOp2 p
          exact le_trans (dP_triangle (0, 0) (lOp2 p) p) (Nat.add_le_add hstep htri1)
        · have hk1 : ((mOp4 p).1 - (mOp4 p).2).natAbs = k + 1 := by
            simp only [mOp4_fst, mOp4_snd]; omega
          have hvm : vertexL (mOp4 p) = vertexL p - (k : ℤ) - 1 := by
            rw [vertexL_mOp4, hk_eq]
          have hts : tri (k + 1) = tri k + (k : ℤ) + 1 := tri_succ k
          have htk0 : 0 ≤ tri k := tri_nonneg k
          have hstep := ih (mOp4 p) (by omega)
            (by rw [hk1, hs_eq, hvm]; omega)
            (by rw [hk1, hs_eq, hvm, hts]; omega)
          have htri1 : dP (mOp4 p) p ≤ 1 := by
            rw [dP_comm]
            exact dP_le_evalStepList [5] p
          exact le_trans (dP_triangle (0, 0) (mOp4 p) p) (Nat.add_le_add hstep htri1)
    intro p hk hlo hhi
    rcases le_total p.2 p.1 with hle | hle
    · exact hge p hle hk hlo hhi
    · rw [← dP_origin_swap p]
      have hswap_abs : (p.swap.1 - p.swap.2).natAbs = (p.1 - p.2).natAbs := by
        simp only [Prod.fst_swap, Prod.snd_swap]
        rw [← Int.natAbs_neg]
        congr 1
        ring
      exact hge p.swap (by simpa using hle) (by rwa [hswap_abs])
        (by rw [hswap_abs, vertexL_swap]; exact hlo)
        (by rw [hswap_abs, vertexL_swap]; exact hhi)

/-- Exact arithmetic characterization of the closed parabolic-taxicab ball centered at `(0, 0)`. -/
theorem mem_ballPC_origin_iff (r : ℕ) (p : ℤ × ℤ) :
    p ∈ ballPC (0, 0) r ↔
      (p.1 - p.2).natAbs ≤ r ∧
      -tri ((r + (p.1 - p.2).natAbs) / 2) ≤ vertexL p ∧
      vertexL p ≤ tri ((r + (p.1 - p.2).natAbs) / 2) - tri (p.1 - p.2).natAbs := by
  rw [mem_ballPC_iff]
  constructor
  · intro hdr
    rcases exists_walk_length_eq_dP (0, 0) p with ⟨w, hw⟩
    have hlow := walk_lower_bound_aux w.reverse rfl
    rw [SimpleGraph.Walk.length_reverse, hw] at hlow
    have habs_le : (p.1 - p.2).natAbs ≤ r := le_trans hlow.1 hdr
    have hs_mono : (dP (0, 0) p + (p.1 - p.2).natAbs) / 2 ≤
        (r + (p.1 - p.2).natAbs) / 2 := by omega
    have htri_mono := tri_mono_le hs_mono
    have hmax := dP_origin_max_le_tri p.1 p.2
    have hvmax := vertexL_add_tri_natAbs p
    have hcast :
        (((dP (0, 0) p : ℤ) + |p.1 - p.2|) / 2) *
          ((((dP (0, 0) p : ℤ) + |p.1 - p.2|) / 2) + 1) / 2 =
        tri ((dP (0, 0) p + (p.1 - p.2).natAbs) / 2) := by
      rw [tri_eq_div]
      have habs : |p.1 - p.2| = ((p.1 - p.2).natAbs : ℤ) := (Int.natCast_natAbs _).symm
      have hdiv : ((dP (0, 0) p : ℤ) + |p.1 - p.2|) / 2 =
          (((dP (0, 0) p + (p.1 - p.2).natAbs) / 2 : ℕ) : ℤ) := by
        rw [habs]; omega
      rw [hdiv]
    rw [hcast] at hmax
    refine ⟨habs_le, le_trans (neg_le_neg htri_mono) hlow.2, ?_⟩
    omega
  · rintro ⟨hk, hlo, hhi⟩
    exact dP_origin_le_of_bounds r p hk hlo hhi

end ExactCharacterization

section BallCountingAndConjecture

private def ballPoint (k m : ℤ) : ℤ × ℤ :=
  ((2 * m + k ^ 2 + k) / 2, (2 * m + k ^ 2 - k) / 2)

private lemma two_dvd_sq_add (k : ℤ) : 2 ∣ k ^ 2 + k := by
  rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨2 * t ^ 2 + t, by ring⟩
  · exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩

private lemma two_dvd_sq_sub (k : ℤ) : 2 ∣ k ^ 2 - k := by
  rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨2 * t ^ 2 - t, by ring⟩
  · exact ⟨2 * t ^ 2 + t, by ring⟩

private lemma two_mul_ballPoint_fst (k m : ℤ) :
    2 * (ballPoint k m).1 = 2 * m + k ^ 2 + k := by
  have hdvd : 2 ∣ 2 * m + k ^ 2 + k := by
    have h := two_dvd_sq_add k
    have heq : 2 * m + k ^ 2 + k = 2 * m + (k ^ 2 + k) := by ring
    rw [heq]
    exact dvd_add (dvd_mul_right 2 m) h
  simpa [ballPoint] using Int.mul_ediv_cancel' hdvd

private lemma two_mul_ballPoint_snd (k m : ℤ) :
    2 * (ballPoint k m).2 = 2 * m + k ^ 2 - k := by
  have hdvd : 2 ∣ 2 * m + k ^ 2 - k := by
    have h := two_dvd_sq_sub k
    have heq : 2 * m + k ^ 2 - k = 2 * m + (k ^ 2 - k) := by ring
    rw [heq]
    exact dvd_add (dvd_mul_right 2 m) h
  simpa [ballPoint] using Int.mul_ediv_cancel' hdvd

private lemma ballPoint_sub (k m : ℤ) : (ballPoint k m).1 - (ballPoint k m).2 = k := by
  have h1 := two_mul_ballPoint_fst k m
  have h2 := two_mul_ballPoint_snd k m
  linarith

private lemma vertexL_ballPoint (k m : ℤ) : vertexL (ballPoint k m) = m := by
  have h1 := two_mul_ballPoint_fst k m
  have h2 := two_mul_ballPoint_snd k m
  have h3 := two_mul_vertexL (ballPoint k m)
  have hsub := ballPoint_sub k m
  rw [hsub] at h3
  linarith

private lemma ballPoint_eq_self (p : ℤ × ℤ) : ballPoint (p.1 - p.2) (vertexL p) = p := by
  have h1 := two_mul_ballPoint_fst (p.1 - p.2) (vertexL p)
  have h2 := two_mul_ballPoint_snd (p.1 - p.2) (vertexL p)
  have h3 := two_mul_vertexL p
  exact Prod.ext (by linarith) (by linarith)

private def ballOriginFinset (r : ℕ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-(r : ℤ)) (r : ℤ)).sigma fun k ↦
      Finset.Icc (-tri ((r + k.natAbs) / 2))
        (tri ((r + k.natAbs) / 2) - tri k.natAbs)).image
    (fun km ↦ ballPoint km.1 km.2)

private lemma coe_ballOriginFinset (r : ℕ) :
    (ballOriginFinset r : Set (ℤ × ℤ)) = ballPC (0, 0) r := by
  ext p
  rw [Finset.mem_coe, mem_ballPC_origin_iff]
  simp only [ballOriginFinset, Finset.mem_image, Finset.mem_sigma, Finset.mem_Icc, Sigma.exists]
  constructor
  · rintro ⟨k, m, ⟨⟨hk1, hk2⟩, ⟨hm1, hm2⟩⟩, rfl⟩
    rw [ballPoint_sub, vertexL_ballPoint]
    exact ⟨by omega, hm1, hm2⟩
  · rintro ⟨hk, hlo, hhi⟩
    refine ⟨p.1 - p.2, vertexL p, ⟨⟨by omega, by omega⟩, ⟨hlo, hhi⟩⟩, ballPoint_eq_self p⟩

private lemma ballOriginFinset_card (r : ℕ) :
    (ballOriginFinset r).card =
      ∑ k ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
        (2 * tri ((r + k.natAbs) / 2) - tri k.natAbs + 1).toNat := by
  rw [ballOriginFinset, Finset.card_image_of_injective]
  · rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Int.card_Icc]
    congr 1
    ring
  · intro a b hab
    have h1 := congrArg (fun p : ℤ × ℤ ↦ p.1 - p.2) hab
    have h2 := congrArg vertexL hab
    rw [ballPoint_sub, ballPoint_sub] at h1
    rw [vertexL_ballPoint, vertexL_ballPoint] at h2
    exact Sigma.ext h1 (heq_of_eq h2)

/-- Natural-number triangular number $T_n = n(n+1)/2$. -/
private def triNat (n : ℕ) : ℕ := n * (n + 1) / 2

private lemma tri_eq_triNat (n : ℕ) : tri n = (triNat n : ℤ) := by
  rw [tri_eq_nat_div, triNat]

private lemma triNat_le_of_le {a b : ℕ} (h : a ≤ b) : triNat a ≤ triNat b := by
  have := tri_mono_le h
  rw [tri_eq_triNat, tri_eq_triNat] at this
  exact_mod_cast this

private lemma slice_card_eq_nat (r : ℕ) (k : ℤ) (hk : k.natAbs ≤ r) :
    (2 * tri ((r + k.natAbs) / 2) - tri k.natAbs + 1).toNat =
      2 * triNat ((r + k.natAbs) / 2) - triNat k.natAbs + 1 := by
  have hle : triNat k.natAbs ≤ triNat ((r + k.natAbs) / 2) := triNat_le_of_le (by omega)
  rw [tri_eq_triNat, tri_eq_triNat]
  omega

/-- Closed-form sum representation of `ballPCMeasure (0, 0) r`. -/
theorem ballPCMeasure_origin_eq_sum (r : ℕ) :
    ballPCMeasure (0, 0) r =
      (2 * (r / 2 * (r / 2 + 1) / 2) + 1) +
        2 * ∑ k ∈ Finset.Icc 1 r,
          (2 * ((r + k) / 2 * ((r + k) / 2 + 1) / 2) - k * (k + 1) / 2 + 1) := by
  rw [ballPCMeasure_def, ← coe_ballOriginFinset, Set.ncard_coe_finset, ballOriginFinset_card]
  have hcongr :
      ∑ k ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
        (2 * tri ((r + k.natAbs) / 2) - tri k.natAbs + 1).toNat =
      ∑ k ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
        (2 * triNat ((r + k.natAbs) / 2) - triNat k.natAbs + 1) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    exact slice_card_eq_nat r k (by omega)
  rw [hcongr]
  let f : ℕ → ℕ := fun j ↦ 2 * triNat ((r + j) / 2) - triNat j + 1
  change ∑ k ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), f k.natAbs =
    f 0 + 2 * ∑ k ∈ Finset.Icc 1 r, f k
  have hsplit : Finset.Icc (-(r : ℤ)) (r : ℤ) =
      insert (0 : ℤ) ((Finset.Icc (1 : ℤ) (r : ℤ)) ∪ (Finset.Icc (-(r : ℤ)) (-1 : ℤ))) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]
    omega
  rw [hsplit, Finset.sum_insert (by simp),
    Finset.sum_union (by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2
      omega)]
  have hpos : ∑ k ∈ Finset.Icc (1 : ℤ) (r : ℤ), f k.natAbs =
      ∑ k ∈ Finset.Icc 1 r, f k := by
    refine Finset.sum_bij (fun k _ ↦ k.natAbs) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_Icc] at ha hb
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      exact ⟨(k : ℤ), by simp only [Finset.mem_Icc]; omega, Int.natAbs_natCast k⟩
    · intro _ _; rfl
  have hneg : ∑ k ∈ Finset.Icc (-(r : ℤ)) (-1 : ℤ), f k.natAbs =
      ∑ k ∈ Finset.Icc 1 r, f k := by
    refine Finset.sum_bij (fun k _ ↦ k.natAbs) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_Icc] at ha hb
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      exact ⟨-(k : ℤ), by simp only [Finset.mem_Icc]; omega, by simp⟩
    · intro _ _; rfl
  rw [hpos, hneg]
  change f 0 + (∑ k ∈ Finset.Icc 1 r, f k + ∑ k ∈ Finset.Icc 1 r, f k) =
    f 0 + 2 * ∑ k ∈ Finset.Icc 1 r, f k
  ring

private lemma two_mul_triNat (n : ℕ) : 2 * triNat n = n * (n + 1) := by
  rw [triNat]
  have heven : 2 ∣ n * (n + 1) := by
    simpa [mul_comm] using (Nat.even_mul_succ_self n).two_dvd
  exact Nat.mul_div_cancel' heven

private lemma sum_ball_step (r : ℕ) :
    ballPCMeasure (0, 0) (r + 2) =
      ballPCMeasure (0, 0) r + (5 * r ^ 2 + 13 * r + 14) := by
  rw [ballPCMeasure_origin_eq_sum (r + 2), ballPCMeasure_origin_eq_sum r]
  change (2 * triNat ((r + 2) / 2) + 1) +
      2 * ∑ k ∈ Finset.Icc 1 (r + 2), (2 * triNat ((r + 2 + k) / 2) - triNat k + 1) =
    (2 * triNat (r / 2) + 1) +
      2 * ∑ k ∈ Finset.Icc 1 r, (2 * triNat ((r + k) / 2) - triNat k + 1) +
      (5 * r ^ 2 + 13 * r + 14)
  have hsplit : Finset.Icc 1 (r + 2) =
      insert (r + 2) (insert (r + 1) (Finset.Icc 1 r)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have hterm_diff :
      ∑ k ∈ Finset.Icc 1 r, (2 * triNat ((r + 2 + k) / 2) - triNat k + 1) =
        ∑ k ∈ Finset.Icc 1 r, (2 * triNat ((r + k) / 2) - triNat k + 1) +
        ∑ k ∈ Finset.Icc 1 r, (2 * ((r + k) / 2 + 1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hdiv : (r + 2 + k) / 2 = (r + k) / 2 + 1 := by omega
    have hts : triNat ((r + k) / 2 + 1) = triNat ((r + k) / 2) + ((r + k) / 2 + 1) := by
      have h1 := two_mul_triNat ((r + k) / 2 + 1)
      have h2 := two_mul_triNat ((r + k) / 2)
      nlinarith
    have hle : triNat k ≤ triNat ((r + k) / 2) := triNat_le_of_le (by omega)
    rw [hdiv, hts]
    omega
  rw [hterm_diff]
  have hdiv_r2 : (r + 2) / 2 = r / 2 + 1 := by omega
  have hdiv_rp2 : (r + 2 + (r + 2)) / 2 = r + 2 := by omega
  have hdiv_rp1 : (r + 2 + (r + 1)) / 2 = r + 1 := by omega
  have htr_r2 : 2 * triNat (r / 2 + 1) = 2 * triNat (r / 2) + 2 * (r / 2 + 1) := by
    have h1 := two_mul_triNat (r / 2 + 1)
    have h2 := two_mul_triNat (r / 2)
    nlinarith
  have hsum_lin :
      2 * (r / 2 + 1) + 2 * ∑ k ∈ Finset.Icc 1 r, (2 * ((r + k) / 2 + 1)) =
        3 * r ^ 2 + 5 * r + 2 := by
    have hind : ∀ n : ℕ,
        2 * (n / 2 + 1) + 2 * ∑ k ∈ Finset.Icc 1 n, (2 * ((n + k) / 2 + 1)) =
          3 * n ^ 2 + 5 * n + 2 := by
      intro n
      induction n with
      | zero => simp
      | succ m ihm =>
        have hstep : ∑ k ∈ Finset.Icc 1 (m + 1), (2 * ((m + 1 + k) / 2 + 1)) =
            ∑ k ∈ Finset.Icc 1 m, (2 * ((m + k) / 2 + 1)) +
              (2 * ((m + 1 + (m + 1)) / 2 + 1) +
                ∑ k ∈ Finset.Icc 1 m,
                  (2 * ((m + 1 + k) / 2 + 1) - 2 * ((m + k) / 2 + 1))) := by
          have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hI, Finset.sum_insert (by simp)]
          have hsub : ∑ k ∈ Finset.Icc 1 m, (2 * ((m + 1 + k) / 2 + 1)) =
              ∑ k ∈ Finset.Icc 1 m, (2 * ((m + k) / 2 + 1)) +
              ∑ k ∈ Finset.Icc 1 m,
                (2 * ((m + 1 + k) / 2 + 1) - 2 * ((m + k) / 2 + 1)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            omega
          omega
        have hdiff_sum :
            2 * ((m + 1) / 2 + 1) - 2 * (m / 2 + 1) +
              2 * ∑ k ∈ Finset.Icc 1 m,
                (2 * ((m + 1 + k) / 2 + 1) - 2 * ((m + k) / 2 + 1)) =
              2 * m := by
          have haux : ∀ a b : ℕ,
              ∑ k ∈ Finset.Icc 1 b, ((a + 1 + k) / 2 - (a + k) / 2) =
                (a + 1 + b) / 2 - (a + 1) / 2 := by
            intro a b
            induction b with
            | zero => simp
            | succ b ihb =>
              have hIb : Finset.Icc 1 (b + 1) = insert (b + 1) (Finset.Icc 1 b) := by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIb, Finset.sum_insert (by simp), ihb]
              omega
          have hscale :
              ∑ k ∈ Finset.Icc 1 m,
                (2 * ((m + 1 + k) / 2 + 1) - 2 * ((m + k) / 2 + 1)) =
              2 * ∑ k ∈ Finset.Icc 1 m, ((m + 1 + k) / 2 - (m + k) / 2) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by omega
          rw [hscale, haux m m]
          omega
        have htop : (m + 1 + (m + 1)) / 2 = m + 1 := by omega
        have hmono_div : m / 2 ≤ (m + 1) / 2 := by omega
        have hsq : 3 * (m + 1) ^ 2 + 5 * (m + 1) + 2 =
            (3 * m ^ 2 + 5 * m + 2) + (6 * m + 8) := by ring
        omega
    exact hind r
  rw [hdiv_r2, hdiv_rp2, hdiv_rp1, htr_r2]
  have htr_p2 : 2 * triNat (r + 2) = (r + 2) * (r + 3) := two_mul_triNat (r + 2)
  have htr_p1 : 2 * triNat (r + 1) = (r + 1) * (r + 2) := two_mul_triNat (r + 1)
  have hbd2 : 2 * (2 * triNat (r + 2) - triNat (r + 2) + 1) = (r + 2) * (r + 3) + 2 := by omega
  have hbd1 : 2 * (2 * triNat (r + 1) - triNat (r + 1) + 1) = (r + 1) * (r + 2) + 2 := by omega
  have hdist :
      2 * ((2 * triNat (r + 2) - triNat (r + 2) + 1) +
        ((2 * triNat (r + 1) - triNat (r + 1) + 1) +
          (∑ k ∈ Finset.Icc 1 r, (2 * triNat ((r + k) / 2) - triNat k + 1) +
            ∑ k ∈ Finset.Icc 1 r, (2 * ((r + k) / 2 + 1))))) =
      2 * (2 * triNat (r + 2) - triNat (r + 2) + 1) +
      2 * (2 * triNat (r + 1) - triNat (r + 1) + 1) +
      2 * ∑ k ∈ Finset.Icc 1 r, (2 * triNat ((r + k) / 2) - triNat k + 1) +
      2 * ∑ k ∈ Finset.Icc 1 r, (2 * ((r + k) / 2 + 1)) := by ring
  rw [hdist, hbd2, hbd1]
  nlinarith

private lemma ballPCMeasure_origin_twelve_even (q : ℕ) :
    12 * ballPCMeasure (0, 0) (2 * q) =
      10 * (2 * q) ^ 3 + 9 * (2 * q) ^ 2 + 26 * (2 * q) + 12 := by
  induction q with
  | zero =>
    rw [ballPCMeasure_origin_eq_sum 0]
    norm_num
  | succ q ih =>
    have hstep := sum_ball_step (2 * q)
    have heq : 2 * (q + 1) = 2 * q + 2 := by ring
    rw [heq, hstep]
    nlinarith

private lemma ballPCMeasure_origin_twelve_odd (q : ℕ) :
    12 * ballPCMeasure (0, 0) (2 * q + 1) =
      10 * (2 * q + 1) ^ 3 + 9 * (2 * q + 1) ^ 2 + 26 * (2 * q + 1) + 15 := by
  induction q with
  | zero =>
    rw [ballPCMeasure_origin_eq_sum 1]
    norm_num [triNat]
  | succ q ih =>
    have hstep := sum_ball_step (2 * q + 1)
    have heq : 2 * (q + 1) + 1 = 2 * q + 1 + 2 := by ring
    rw [heq, hstep]
    nlinarith

/-- Even-radius parabolic-taxicab ball measure formula on the diagonal:
`ballPCMeasure (m, m) r = (10 * r^3 + 9 * r^2 + 26 * r + 12) / 12` for even `r`. -/
theorem conjectureBallArea_even (m : ℤ) {r : ℕ} (hr : Even r) :
    ballPCMeasure (m, m) r = (10 * r ^ 3 + 9 * r ^ 2 + 26 * r + 12) / 12 := by
  rw [ballPCMeasure_diag]
  rcases hr with ⟨q, rfl⟩
  have h12 := ballPCMeasure_origin_twelve_even q
  have h2q : q + q = 2 * q := by ring
  rw [h2q]
  omega

/-- Odd-radius parabolic-taxicab ball measure formula on the diagonal:
`ballPCMeasure (m, m) r = (10 * r^3 + 9 * r^2 + 26 * r + 15) / 12` for odd `r`. -/
theorem conjectureBallArea_odd (m : ℤ) {r : ℕ} (hr : Odd r) :
    ballPCMeasure (m, m) r = (10 * r ^ 3 + 9 * r ^ 2 + 26 * r + 15) / 12 := by
  rw [ballPCMeasure_diag]
  rcases hr with ⟨q, rfl⟩
  have h12 := ballPCMeasure_origin_twelve_odd q
  omega

/-- Exact piecewise-cubic formula for the counting measure of the closed parabolic-taxicab ball
centered at any diagonal point `(m, m)` of radius `r : ℕ`. -/
theorem conjectureBallArea (m : ℤ) (r : ℕ) :
    ballPCMeasure (m, m) r =
      if Even r then (10 * r ^ 3 + 9 * r ^ 2 + 26 * r + 12) / 12
      else (10 * r ^ 3 + 9 * r ^ 2 + 26 * r + 15) / 12 := by
  split_ifs with hr
  · exact conjectureBallArea_even m hr
  · exact conjectureBallArea_odd m (Nat.not_even_iff_odd.mp hr)

/-- Real-valued piecewise-cubic formula for the counting measure of the closed parabolic-taxicab
ball centered at `(m, m)` of radius `r : ℕ`. -/
theorem conjectureBallArea_real (m : ℤ) (r : ℕ) :
    (ballPCMeasure (m, m) r : ℝ) =
      if Even r then
        (1 / 12 : ℝ) * (10 * (r : ℝ) ^ 3 + 9 * (r : ℝ) ^ 2 + 26 * (r : ℝ) + 12)
      else
        (1 / 12 : ℝ) * (10 * (r : ℝ) ^ 3 + 9 * (r : ℝ) ^ 2 + 26 * (r : ℝ) + 15) := by
  rw [ballPCMeasure_diag]
  split_ifs with hr
  · rcases hr with ⟨q, rfl⟩
    have h12 := ballPCMeasure_origin_twelve_even q
    have h2q : q + q = 2 * q := by ring
    rw [h2q]
    have h12r : (12 : ℝ) * (ballPCMeasure (0, 0) (2 * q) : ℝ) =
        10 * ((2 * q : ℕ) : ℝ) ^ 3 + 9 * ((2 * q : ℕ) : ℝ) ^ 2 +
          26 * ((2 * q : ℕ) : ℝ) + 12 := by
      exact_mod_cast h12
    linarith
  · rcases Nat.not_even_iff_odd.mp hr with ⟨q, rfl⟩
    have h12 := ballPCMeasure_origin_twelve_odd q
    have h12r : (12 : ℝ) * (ballPCMeasure (0, 0) (2 * q + 1) : ℝ) =
        10 * ((2 * q + 1 : ℕ) : ℝ) ^ 3 + 9 * ((2 * q + 1 : ℕ) : ℝ) ^ 2 +
          26 * ((2 * q + 1 : ℕ) : ℝ) + 15 := by
      exact_mod_cast h12
    linarith

end BallCountingAndConjecture

section BallAreaChecks

/-- Concrete diagonal ball measure at radius `10`: `ballPCMeasure (0, 0) 10 = 931`. -/
theorem ballPCMeasure_origin_10 : ballPCMeasure (0, 0) 10 = 931 := by
  rw [conjectureBallArea_even 0 (by decide)]
  norm_num

/-- Concrete diagonal ball measure at radius `17`: `ballPCMeasure (0, 0) 17 = 4349`. -/
theorem ballPCMeasure_origin_17 : ballPCMeasure (0, 0) 17 = 4349 := by
  rw [conjectureBallArea_odd 0 (by decide)]
  norm_num

/-- Exact ball measures `ballPCMeasure (0, 0) r` for `r = 0, 1, ..., 17`. -/
theorem ballPCMeasure_origin_seq :
    (List.range 18).map (fun r ↦ ballPCMeasure (0, 0) r) =
      [1, 5, 15, 37, 75, 135, 221, 339, 493, 689, 931, 1225, 1575, 1987,
        2465, 3015, 3641, 4349] := by
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append]
  have h := fun r ↦ conjectureBallArea 0 r
  simp only [h]
  decide

/-- The third forward differences of `r ↦ ballPCMeasure (m, m) r` alternate `6, 4, 6, 4, ...`. -/
theorem ballPCMeasure_third_diff (m : ℤ) (r : ℕ) :
    (ballPCMeasure (m, m) (r + 3) : ℤ) - 3 * (ballPCMeasure (m, m) (r + 2) : ℤ) +
        3 * (ballPCMeasure (m, m) (r + 1) : ℤ) - (ballPCMeasure (m, m) r : ℤ) =
      if Even r then 6 else 4 := by
  simp only [ballPCMeasure_diag]
  split_ifs with hr
  · rcases hr with ⟨q, rfl⟩
    have h2q : q + q = 2 * q := by ring
    rw [h2q]
    have h0 := ballPCMeasure_origin_twelve_even q
    have h1 := ballPCMeasure_origin_twelve_odd q
    have h2 := ballPCMeasure_origin_twelve_even (q + 1)
    have h3 := ballPCMeasure_origin_twelve_odd (q + 1)
    have he2 : 2 * (q + 1) = 2 * q + 2 := by ring
    have he3 : 2 * (q + 1) + 1 = 2 * q + 3 := by ring
    rw [he2] at h2
    rw [he3] at h3
    have h0z : (12 : ℤ) * (ballPCMeasure (0, 0) (2 * q) : ℤ) =
        10 * (2 * (q : ℤ)) ^ 3 + 9 * (2 * (q : ℤ)) ^ 2 + 26 * (2 * (q : ℤ)) + 12 := by
      exact_mod_cast h0
    have h1z : (12 : ℤ) * (ballPCMeasure (0, 0) (2 * q + 1) : ℤ) =
        10 * (2 * (q : ℤ) + 1) ^ 3 + 9 * (2 * (q : ℤ) + 1) ^ 2 +
          26 * (2 * (q : ℤ) + 1) + 15 := by
      exact_mod_cast h1
    have h2z : (12 : ℤ) * (ballPCMeasure (0, 0) (2 * q + 2) : ℤ) =
        10 * (2 * (q : ℤ) + 2) ^ 3 + 9 * (2 * (q : ℤ) + 2) ^ 2 +
          26 * (2 * (q : ℤ) + 2) + 12 := by
      exact_mod_cast h2
    have h3z : (12 : ℤ) * (ballPCMeasure (0, 0) (2 * q + 3) : ℤ) =
        10 * (2 * (q : ℤ) + 3) ^ 3 + 9 * (2 * (q : ℤ) + 3) ^ 2 +
          26 * (2 * (q : ℤ) + 3) + 15 := by
      exact_mod_cast h3
    linarith
  · rcases Nat.not_even_iff_odd.mp hr with ⟨q, rfl⟩
    have h0 := ballPCMeasure_origin_twelve_odd q
    have h1 := ballPCMeasure_origin_twelve_even (q + 1)
    have h2 := ballPCMeasure_origin_twelve_odd (q + 1)
    have h3 := ballPCMeasure_origin_twelve_even (q + 2)
    have he1 : 2 * (q + 1) = 2 * q + 1 + 1 := by ring
    have he2 : 2 * (q + 1) + 1 = 2 * q + 1 + 2 := by ring
    have he3 : 2 * (q + 2) = 2 * q + 1 + 3 := by ring
    rw [he1] at h1
    rw [he2] at h2
    rw [he3] at h3
    have h0z : (12 : ℤ) * (ballPCMeasure (0, 0) (2 * q + 1) : ℤ) =
        10 * (2 * (q : ℤ) + 1) ^ 3 + 9 * (2 * (q : ℤ) + 1) ^ 2 +
          26 * (2 * (q : ℤ) + 1) + 15 := by
      exact_mod_cast h0
    have h1z : (12 : ℤ) * (ballPCMeasure (0, 0) (2 * q + 1 + 1) : ℤ) =
        10 * (2 * (q : ℤ) + 2) ^ 3 + 9 * (2 * (q : ℤ) + 2) ^ 2 +
          26 * (2 * (q : ℤ) + 2) + 12 := by
      exact_mod_cast h1
    have h2z : (12 : ℤ) * (ballPCMeasure (0, 0) (2 * q + 1 + 2) : ℤ) =
        10 * (2 * (q : ℤ) + 3) ^ 3 + 9 * (2 * (q : ℤ) + 3) ^ 2 +
          26 * (2 * (q : ℤ) + 3) + 15 := by
      exact_mod_cast h2
    have h3z : (12 : ℤ) * (ballPCMeasure (0, 0) (2 * q + 1 + 3) : ℤ) =
        10 * (2 * (q : ℤ) + 4) ^ 3 + 9 * (2 * (q : ℤ) + 4) ^ 2 +
          26 * (2 * (q : ℤ) + 4) + 12 := by
      exact_mod_cast h3
    linarith

end BallAreaChecks

end Papers.arxiv_2403_14894
