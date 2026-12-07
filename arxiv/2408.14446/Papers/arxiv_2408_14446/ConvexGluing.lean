module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vadim Gorin, Richard Kenyon, "Six-vertex
   model with rare corners and random restricted permutations", arXiv:2408.14446,
   https://arxiv.org/abs/2408.14446. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14446.SmoothSolutions

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Connected Convex Arrays and Proposition 4.7 Single-Function Gluing

This module formalizes in Lean with standard axioms the four-corner Young-diagram structure of
Remark 2.2 (`6v_perm4.tex:210-212`) and Proposition 4.7 (`6v_perm4.tex:799-840`) of Gorin–Kenyon
(`arXiv:2408.14446`):

1. **Connected convex arrays and Remark 2.2 (`HasAdjacentRowOverlap`, `IsFourCornerComplement`)**:
   equivalence of adjacent-row and adjacent-column overlap on convex arrays, a `3 × 3`
   permutation-matrix counterexample showing `IsConvexArray` alone does not imply complement-of-four
   corner Young diagrams, and proof that every connected convex array is a four-corner complement.
2. **Proposition 4.7 (`proposition_convex_single_functions`, `6v_perm4.tex:799-840`)**:
   plaquette-holonomy gluing of `(φCell u v, ψCell u v)` on any connected convex array into single
   continuous maps `φ, ψ : [0, 1] → OnePoint ℝ` with at most one pole per grid interval.

## Main declarations

* `Papers.arxiv_2408_14446.HasAdjacentRowOverlap`,
  `Papers.arxiv_2408_14446.HasAdjacentColOverlap`,
  `Papers.arxiv_2408_14446.IsConvexArray.hasAdjacentRowOverlap_iff_hasAdjacentColOverlap`:
  connectedness of convex `0/1` arrays.
* `Papers.arxiv_2408_14446.IsFourCornerComplement`,
  `Papers.arxiv_2408_14446.counterexample_convexArray_not_fourCornerComplement`,
  `Papers.arxiv_2408_14446.IsConvexArray.isFourCornerComplement_of_hasAdjacentRowOverlap`:
  four-corner Young-diagram characterization (`6v_perm4.tex:210-212`).
* `Papers.arxiv_2408_14446.proposition_convex_single_functions`: Proposition 4.7.

## Source correspondence

Corresponds to `6v_perm4.tex` (`arXiv:2408.14446v2`):
* `6v_perm4.tex:210-212` (Remark 2.2): `IsFourCornerComplement`,
  `counterexample_convexArray_not_fourCornerComplement`,
  `IsConvexArray.isFourCornerComplement_of_hasAdjacentRowOverlap`.
* `6v_perm4.tex:799-840` (`\label{eq_x24}`–`\label{eq_x30}`):
  `proposition_convex_single_functions`.

## Formalization Notes

In Remark 2.2 (`6v_perm4.tex:210-212`), disconnected convex arrays such as the `3 × 3` permutation
matrix `((1, 0, 0), (0, 0, 1), (0, 1, 0))` satisfy Definition 2.1 (`IsConvexArray`) while having an
interior `0` at `(1, 1)` not contained in any of the four corner Young diagrams; under adjacent-row
overlap (`HasAdjacentRowOverlap`), every convex array is a four-corner Young-diagram complement.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped OnePoint

namespace Papers.arxiv_2408_14446

/-! ### 1. Connected Convex Arrays and Four-Corner Young-Diagram Complements -/

/-- Every pair of consecutive rows `v₁, v₂` (`v₁ + 1 = v₂`) shares at least one active column `u`.
On convex arrays this rules out block-diagonal decompositions into disconnected sub-squares. -/
def HasAdjacentRowOverlap {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) : Prop :=
  ∀ ⦃v₁ v₂ : Fin l⦄, v₁.val + 1 = v₂.val → ∃ u : Fin k, I u v₁ = true ∧ I u v₂ = true

/-- Every pair of consecutive columns `u₁, u₂` (`u₁ + 1 = u₂`) shares at least one active
row `v`. -/
def HasAdjacentColOverlap {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) : Prop :=
  ∀ ⦃u₁ u₂ : Fin k⦄, u₁.val + 1 = u₂.val → ∃ v : Fin l, I u₁ v = true ∧ I u₂ v = true

private lemma hasAdjacentColOverlap_of_hasAdjacentRowOverlap {k l : ℕ}
    {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I) (hrow : HasAdjacentRowOverlap I) :
    HasAdjacentColOverlap I := by
  intro u₁ u₂ hu12
  by_contra hno
  push Not at hno
  let P : Fin l → Prop := fun v ↦ ∃ u : Fin k, u ≤ u₁ ∧ I u v = true
  let Q : Fin l → Prop := fun v ↦ ∃ u : Fin k, u₂ ≤ u ∧ I u v = true
  have hcov : ∀ v : Fin l, P v ∨ Q v := fun v ↦ by
    obtain ⟨u, hu⟩ := hI.exists_row v
    by_cases hle : u ≤ u₁
    · exact Or.inl ⟨u, hle, hu⟩
    · exact Or.inr ⟨u, Fin.le_def.mpr (by have : u₁.val < u.val := not_le.mp hle; omega), hu⟩
  have hdisj : ∀ v : Fin l, ¬ (P v ∧ Q v) := by
    rintro v ⟨⟨ua, hua, hIa⟩, ⟨ub, hub, hIb⟩⟩
    have hu1_le_u2 : u₁ ≤ u₂ := Fin.le_def.mpr (by omega)
    have h1 : I u₁ v = true := hI.row_mem_of_le hua (hu1_le_u2.trans hub) hIa hIb
    have h2 : I u₂ v = true := hI.row_mem_of_le (hua.trans hu1_le_u2) hub hIa hIb
    exact absurd h2 (by simp [hno v h1])
  have hstep : ∀ ⦃v₁ v₂ : Fin l⦄, v₁.val + 1 = v₂.val → (P v₁ ↔ P v₂) := by
    intro v₁ v₂ hv12
    obtain ⟨u, hv1, hv2⟩ := hrow hv12
    by_cases hle : u ≤ u₁
    · exact ⟨fun _ ↦ ⟨u, hle, hv2⟩, fun _ ↦ ⟨u, hle, hv1⟩⟩
    · have hge : u₂ ≤ u := Fin.le_def.mpr (by have : u₁.val < u.val := not_le.mp hle; omega)
      have hq1 : Q v₁ := ⟨u, hge, hv1⟩
      have hq2 : Q v₂ := ⟨u, hge, hv2⟩
      exact ⟨fun hp1 ↦ absurd ⟨hp1, hq1⟩ (hdisj v₁), fun hp2 ↦ absurd ⟨hp2, hq2⟩ (hdisj v₂)⟩
  have hconst : ∀ (d : ℕ) (v₁ v₂ : Fin l), v₁.val + d = v₂.val → (P v₁ ↔ P v₂) := by
    intro d
    induction d with
    | zero =>
      intro v₁ v₂ hd
      have heq : v₁ = v₂ := Fin.ext (by omega)
      rw [heq]
    | succ d ih =>
      intro v₁ v₂ hd
      let vm : Fin l := ⟨v₁.val + d, by omega⟩
      exact (ih v₁ vm rfl).trans (hstep (v₁ := vm) (v₂ := v₂) (by dsimp [vm]; omega))
  have hall : ∀ v₁ v₂ : Fin l, P v₁ ↔ P v₂ := fun v₁ v₂ ↦ by
    rcases le_total v₁.val v₂.val with hle | hle
    · exact hconst (v₂.val - v₁.val) v₁ v₂ (by omega)
    · exact (hconst (v₁.val - v₂.val) v₂ v₁ (by omega)).symm
  obtain ⟨va, hva⟩ := hI.exists_col u₁
  obtain ⟨vb, hvb⟩ := hI.exists_col u₂
  have hp_va : P va := ⟨u₁, le_rfl, hva⟩
  have hq_vb : Q vb := ⟨u₂, le_rfl, hvb⟩
  exact hdisj vb ⟨(hall va vb).mp hp_va, hq_vb⟩

/-- On any convex `0/1` array `I`, adjacent-row overlap and adjacent-column overlap are
equivalent. -/
theorem IsConvexArray.hasAdjacentRowOverlap_iff_hasAdjacentColOverlap {k l : ℕ}
    {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I) :
    HasAdjacentRowOverlap I ↔ HasAdjacentColOverlap I :=
  ⟨hasAdjacentColOverlap_of_hasAdjacentRowOverlap hI,
   fun hcol ↦ hasAdjacentColOverlap_of_hasAdjacentRowOverlap hI.transpose hcol⟩

/-- Predicate that a `k × l` `0/1` array `I` is obtained from the all-ones array by zeroing four
corner Young diagrams anchored at SW `(0, 0)`, NW `(0, l - 1)`, SE `(k - 1, 0)`, and
NE `(k - 1, l - 1)` (`6v_perm4.tex:210-212`). -/
def IsFourCornerComplement {k l : ℕ} (I : Matrix (Fin k) (Fin l) Bool) : Prop :=
  ∃ (Y_SW Y_NW Y_SE Y_NE : Fin k → Fin l → Prop),
    (∀ ⦃u' u : Fin k⦄ ⦃v' v : Fin l⦄, u' ≤ u → v' ≤ v → Y_SW u v → Y_SW u' v') ∧
    (∀ ⦃u' u : Fin k⦄ ⦃v v' : Fin l⦄, u' ≤ u → v ≤ v' → Y_NW u v → Y_NW u' v') ∧
    (∀ ⦃u u' : Fin k⦄ ⦃v' v : Fin l⦄, u ≤ u' → v' ≤ v → Y_SE u v → Y_SE u' v') ∧
    (∀ ⦃u u' : Fin k⦄ ⦃v v' : Fin l⦄, u ≤ u' → v ≤ v' → Y_NE u v → Y_NE u' v') ∧
    ∀ (u : Fin k) (v : Fin l),
      I u v = true ↔ ¬ (Y_SW u v ∨ Y_NW u v ∨ Y_SE u v ∨ Y_NE u v)

/-- **Counterexample to Remark 2.2 without connectedness (`6v_perm4.tex:210-212`)**: the `3 × 3`
permutation matrix `I = ((1, 0, 0), (0, 0, 1), (0, 1, 0))` satisfies `IsConvexArray I` (every row
and column has a single `1`), yet is not a complement of four corner Young diagrams because its
center `(1, 1)` is `false` while `(0, 0)`, `(1, 2)`, and `(2, 1)` are `true`. -/
theorem counterexample_convexArray_not_fourCornerComplement :
    let I : Matrix (Fin 3) (Fin 3) Bool := Matrix.of fun u v ↦
      (u == 0 && v == 0) || (u == 1 && v == 2) || (u == 2 && v == 1)
    IsConvexArray I ∧ ¬ IsFourCornerComplement I := by
  intro I
  have hconv : IsConvexArray I := by
    refine ⟨fun u ↦ ?_, fun v ↦ ?_⟩
    · fin_cases u
      · refine ⟨⟨0, rfl⟩, fun v₁ v v₂ h1 h2 hv1 hv2 ↦ ?_⟩
        fin_cases v₁ <;> fin_cases v <;> fin_cases v₂ <;>
          revert h1 h2 hv1 hv2 <;> decide
      · refine ⟨⟨2, rfl⟩, fun v₁ v v₂ h1 h2 hv1 hv2 ↦ ?_⟩
        fin_cases v₁ <;> fin_cases v <;> fin_cases v₂ <;>
          revert h1 h2 hv1 hv2 <;> decide
      · refine ⟨⟨1, rfl⟩, fun v₁ v v₂ h1 h2 hv1 hv2 ↦ ?_⟩
        fin_cases v₁ <;> fin_cases v <;> fin_cases v₂ <;>
          revert h1 h2 hv1 hv2 <;> decide
    · fin_cases v
      · refine ⟨⟨0, rfl⟩, fun u₁ u u₂ h1 h2 hu1 hu2 ↦ ?_⟩
        fin_cases u₁ <;> fin_cases u <;> fin_cases u₂ <;>
          revert h1 h2 hu1 hu2 <;> decide
      · refine ⟨⟨2, rfl⟩, fun u₁ u u₂ h1 h2 hu1 hu2 ↦ ?_⟩
        fin_cases u₁ <;> fin_cases u <;> fin_cases u₂ <;>
          revert h1 h2 hu1 hu2 <;> decide
      · refine ⟨⟨1, rfl⟩, fun u₁ u u₂ h1 h2 hu1 hu2 ↦ ?_⟩
        fin_cases u₁ <;> fin_cases u <;> fin_cases u₂ <;>
          revert h1 h2 hu1 hu2 <;> decide
  refine ⟨hconv, ?_⟩
  rintro ⟨Y_SW, Y_NW, Y_SE, Y_NE, hSW, hNW, hSE, hNE, hiff⟩
  have h00 : I 0 0 = true := rfl
  have h12 : I 1 2 = true := rfl
  have h21 : I 2 1 = true := rfl
  have h11 : I 1 1 = false := rfl
  have h11_or : Y_SW 1 1 ∨ Y_NW 1 1 ∨ Y_SE 1 1 ∨ Y_NE 1 1 := by
    by_contra hno
    exact Bool.false_ne_true (h11 ▸ (hiff 1 1).mpr hno)
  rcases h11_or with h | h | h | h
  · exact (hiff 0 0).mp h00 (Or.inl (hSW (by decide) (by decide) h))
  · exact (hiff 1 2).mp h12 (Or.inr (Or.inl (hNW le_rfl (by decide) h)))
  · exact (hiff 2 1).mp h21 (Or.inr (Or.inr (Or.inl (hSE (by decide) le_rfl h))))
  · exact (hiff 1 2).mp h12 (Or.inr (Or.inr (Or.inr (hNE le_rfl (by decide) h))))

/-- **Sharp repair of Remark 2.2 (`6v_perm4.tex:210-212`)**: every connected convex `0/1` array
(`IsConvexArray I` and `HasAdjacentRowOverlap I`) is the complement of four corner Young
diagrams. -/
theorem IsConvexArray.isFourCornerComplement_of_hasAdjacentRowOverlap {k l : ℕ}
    {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I) (hrow : HasAdjacentRowOverlap I) :
    IsFourCornerComplement I := by
  have hcol : HasAdjacentColOverlap I :=
    (hI.hasAdjacentRowOverlap_iff_hasAdjacentColOverlap).mp hrow
  have hno_sw : ∀ {k' l' : ℕ} (J : Matrix (Fin k') (Fin l') Bool) (hJ : IsConvexArray J),
      HasAdjacentColOverlap J →
      ∀ (u₀ : Fin k') (v₀ : Fin l'),
        v₀ < colMin J hJ u₀ → u₀ < rowMin J hJ v₀ →
        ∀ u' ≤ u₀, ∀ v' ≤ v₀, J u' v' = false := by
    intro k' l' J hJ hJcol u₀ v₀ hv₀ hu₀ u' hu' v' hv'
    by_contra htrue
    have hJt : J u' v' = true := Bool.eq_true_of_not_eq_false htrue
    have hsplit_col : ∀ u_m : Fin k', u_m ≤ u₀ →
        colMax J hJ u_m < v₀ ∨ v₀ < colMin J hJ u_m := fun u_m hum ↦ by
      by_contra hboth
      push Not at hboth
      have hJm : J u_m v₀ = true :=
        (apply_eq_true_iff_colMin_le_and_le_colMax J hJ u_m v₀).mpr ⟨hboth.2, hboth.1⟩
      have hle_min : rowMin J hJ v₀ ≤ u_m :=
        ((apply_eq_true_iff_rowMin_le_and_le_rowMax J hJ u_m v₀).mp hJm).1
      exact not_lt_of_ge (hle_min.trans hum) hu₀
    have hstart : colMax J hJ u' < v₀ := by
      rcases hsplit_col u' hu' with hlt | hgt
      · exact hlt
      · have hmin_le : colMin J hJ u' ≤ v' :=
          ((apply_eq_true_iff_colMin_le_and_le_colMax J hJ u' v').mp hJt).1
        exact absurd (hgt.trans_le (hmin_le.trans hv')) (lt_irrefl v₀)
    have hprop : ∀ (d : ℕ) (u_m : Fin k'), u'.val + d = u_m.val → u_m ≤ u₀ →
        colMax J hJ u_m < v₀ := by
      intro d
      induction d with
      | zero =>
        intro u_m hd _
        have heq : u_m = u' := Fin.ext (by omega)
        rwa [heq]
      | succ d ih =>
        intro u_m hd hum
        let u_p : Fin k' := ⟨u'.val + d, by omega⟩
        have hup_le : u_p ≤ u₀ := Fin.le_def.mpr (by dsimp [u_p]; have := Fin.le_def.mp hum; omega)
        have hprev := ih u_p rfl hup_le
        obtain ⟨v_ov, hov1, hov2⟩ := hJcol (u₁ := u_p) (u₂ := u_m) (by dsimp [u_p]; omega)
        have hv_ov_lt : v_ov < v₀ :=
          lt_of_le_of_lt (((apply_eq_true_iff_colMin_le_and_le_colMax J hJ u_p v_ov).mp hov1).2)
            hprev
        rcases hsplit_col u_m hum with hlt | hgt
        · exact hlt
        · have hmin_le : colMin J hJ u_m ≤ v_ov :=
            ((apply_eq_true_iff_colMin_le_and_le_colMax J hJ u_m v_ov).mp hov2).1
          exact absurd (hgt.trans_le (hmin_le.trans hv_ov_lt.le)) (lt_irrefl v₀)
    have hend := hprop (u₀.val - u'.val) u₀ (by have := Fin.le_def.mp hu'; omega) le_rfl
    exact not_lt_of_ge (colMin_le_colMax J hJ u₀) (hend.trans hv₀)
  let I_vrev : Matrix (Fin k) (Fin l) Bool := Matrix.of fun u v ↦ I u v.rev
  let I_hrev : Matrix (Fin k) (Fin l) Bool := Matrix.of fun u v ↦ I u.rev v
  let I_bhrev : Matrix (Fin k) (Fin l) Bool := Matrix.of fun u v ↦ I u.rev v.rev
  have hIv_conv : IsConvexArray I_vrev :=
    ⟨fun u ↦ ⟨⟨(colMin I hI u).rev, by simp [I_vrev, apply_colMin]⟩,
      fun v₁ v v₂ h1 h2 hv1 hv2 ↦ hI.col_mem_of_le (Fin.rev_le_rev.mpr h2)
        (Fin.rev_le_rev.mpr h1) hv2 hv1⟩,
     fun v ↦ ⟨⟨rowMin I hI v.rev, apply_rowMin I hI v.rev⟩,
      fun u₁ u u₂ h1 h2 hu1 hu2 ↦ hI.row_mem_of_le h1 h2 hu1 hu2⟩⟩
  have hIh_conv : IsConvexArray I_hrev :=
    ⟨fun u ↦ ⟨⟨colMin I hI u.rev, apply_colMin I hI u.rev⟩,
      fun v₁ v v₂ h1 h2 hv1 hv2 ↦ hI.col_mem_of_le h1 h2 hv1 hv2⟩,
     fun v ↦ ⟨⟨(rowMin I hI v).rev, by simp [I_hrev, apply_rowMin]⟩,
      fun u₁ u u₂ h1 h2 hu1 hu2 ↦ hI.row_mem_of_le (Fin.rev_le_rev.mpr h2)
        (Fin.rev_le_rev.mpr h1) hu2 hu1⟩⟩
  have hIbh_conv : IsConvexArray I_bhrev :=
    ⟨fun u ↦ ⟨⟨(colMin I hI u.rev).rev, by simp [I_bhrev, apply_colMin]⟩,
      fun v₁ v v₂ h1 h2 hv1 hv2 ↦ hI.col_mem_of_le (Fin.rev_le_rev.mpr h2)
        (Fin.rev_le_rev.mpr h1) hv2 hv1⟩,
     fun v ↦ ⟨⟨(rowMin I hI v.rev).rev, by simp [I_bhrev, apply_rowMin]⟩,
      fun u₁ u u₂ h1 h2 hu1 hu2 ↦ hI.row_mem_of_le (Fin.rev_le_rev.mpr h2)
        (Fin.rev_le_rev.mpr h1) hu2 hu1⟩⟩
  have hIv_col : HasAdjacentColOverlap I_vrev := fun u₁ u₂ hu12 ↦ by
    obtain ⟨v, hv1, hv2⟩ := hcol hu12
    exact ⟨v.rev, by simpa [I_vrev] using hv1, by simpa [I_vrev] using hv2⟩
  have hIh_col : HasAdjacentColOverlap I_hrev := fun u₁ u₂ hu12 ↦ by
    have hrev12 : u₂.rev.val + 1 = u₁.rev.val := by
      rw [Fin.val_rev, Fin.val_rev]
      have := u₂.isLt; omega
    obtain ⟨v, hv1, hv2⟩ := hcol hrev12
    exact ⟨v, hv2, hv1⟩
  have hIbh_col : HasAdjacentColOverlap I_bhrev := fun u₁ u₂ hu12 ↦ by
    have hrev12 : u₂.rev.val + 1 = u₁.rev.val := by
      rw [Fin.val_rev, Fin.val_rev]
      have := u₂.isLt; omega
    obtain ⟨v, hv1, hv2⟩ := hcol hrev12
    exact ⟨v.rev, by simpa [I_bhrev] using hv2, by simpa [I_bhrev] using hv1⟩
  let Y_SW : Fin k → Fin l → Prop := fun u' v' ↦
    ∃ u₀ v₀, u' ≤ u₀ ∧ v' ≤ v₀ ∧ v₀ < colMin I hI u₀ ∧ u₀ < rowMin I hI v₀
  let Y_NW : Fin k → Fin l → Prop := fun u' v' ↦
    ∃ u₀ v₀, u' ≤ u₀ ∧ v₀ ≤ v' ∧ colMax I hI u₀ < v₀ ∧ u₀ < rowMin I hI v₀
  let Y_SE : Fin k → Fin l → Prop := fun u' v' ↦
    ∃ u₀ v₀, u₀ ≤ u' ∧ v' ≤ v₀ ∧ v₀ < colMin I hI u₀ ∧ rowMax I hI v₀ < u₀
  let Y_NE : Fin k → Fin l → Prop := fun u' v' ↦
    ∃ u₀ v₀, u₀ ≤ u' ∧ v₀ ≤ v' ∧ colMax I hI u₀ < v₀ ∧ rowMax I hI v₀ < u₀
  refine ⟨Y_SW, Y_NW, Y_SE, Y_NE,
    fun _ _ _ _ hu hv ⟨u₀, v₀, h1, h2, h3, h4⟩ ↦ ⟨u₀, v₀, hu.trans h1, hv.trans h2, h3, h4⟩,
    fun _ _ _ _ hu hv ⟨u₀, v₀, h1, h2, h3, h4⟩ ↦ ⟨u₀, v₀, hu.trans h1, h2.trans hv, h3, h4⟩,
    fun _ _ _ _ hu hv ⟨u₀, v₀, h1, h2, h3, h4⟩ ↦ ⟨u₀, v₀, h1.trans hu, hv.trans h2, h3, h4⟩,
    fun _ _ _ _ hu hv ⟨u₀, v₀, h1, h2, h3, h4⟩ ↦ ⟨u₀, v₀, h1.trans hu, h2.trans hv, h3, h4⟩,
    fun u v ↦ ⟨fun huv hmem ↦ ?_, fun hnot ↦ ?_⟩⟩
  · rcases hmem with ⟨u₀, v₀, hu, hv, hc0, hr0⟩ | ⟨u₀, v₀, hu, hv, hc0, hr0⟩ |
        ⟨u₀, v₀, hu, hv, hc0, hr0⟩ | ⟨u₀, v₀, hu, hv, hc0, hr0⟩
    · exact Bool.false_ne_true (hno_sw I hI hcol u₀ v₀ hc0 hr0 u hu v hv ▸ huv)
    · have hc0' : v₀.rev < colMin I_vrev hIv_conv u₀ := by
        by_contra hge
        have hm := apply_colMin I_vrev hIv_conv u₀
        dsimp [I_vrev] at hm
        have hle : (colMin I_vrev hIv_conv u₀).rev ≤ colMax I hI u₀ :=
          ((apply_eq_true_iff_colMin_le_and_le_colMax I hI u₀ _).mp hm).2
        have hv_le : v₀ ≤ (colMin I_vrev hIv_conv u₀).rev := by
          simpa using Fin.rev_le_rev.mpr (le_of_not_gt hge)
        exact not_lt_of_ge (hv_le.trans hle) hc0
      have hr0' : u₀ < rowMin I_vrev hIv_conv v₀.rev := by
        by_contra hge
        have hm := apply_rowMin I_vrev hIv_conv v₀.rev
        simp only [I_vrev, Matrix.of_apply, Fin.rev_rev] at hm
        have hle : rowMin I hI v₀ ≤ rowMin I_vrev hIv_conv v₀.rev :=
          ((apply_eq_true_iff_rowMin_le_and_le_rowMax I hI _ v₀).mp hm).1
        exact not_lt_of_ge (hle.trans (le_of_not_gt hge)) hr0
      have hf := hno_sw I_vrev hIv_conv hIv_col u₀ v₀.rev hc0' hr0' u hu v.rev
        (Fin.rev_le_rev.mpr hv)
      simp only [I_vrev, Matrix.of_apply, Fin.rev_rev] at hf
      exact Bool.false_ne_true (hf ▸ huv)
    · have hc0' : v₀ < colMin I_hrev hIh_conv u₀.rev := by
        by_contra hge
        have hm := apply_colMin I_hrev hIh_conv u₀.rev
        simp only [I_hrev, Matrix.of_apply, Fin.rev_rev] at hm
        have hle : colMin I hI u₀ ≤ colMin I_hrev hIh_conv u₀.rev :=
          ((apply_eq_true_iff_colMin_le_and_le_colMax I hI u₀ _).mp hm).1
        exact not_lt_of_ge (hle.trans (le_of_not_gt hge)) hc0
      have hr0' : u₀.rev < rowMin I_hrev hIh_conv v₀ := by
        by_contra hge
        have hm := apply_rowMin I_hrev hIh_conv v₀
        dsimp [I_hrev] at hm
        have hle : (rowMin I_hrev hIh_conv v₀).rev ≤ rowMax I hI v₀ :=
          ((apply_eq_true_iff_rowMin_le_and_le_rowMax I hI _ v₀).mp hm).2
        have hu_le : u₀ ≤ (rowMin I_hrev hIh_conv v₀).rev := by
          simpa using Fin.rev_le_rev.mpr (le_of_not_gt hge)
        exact not_lt_of_ge (hu_le.trans hle) hr0
      have hf := hno_sw I_hrev hIh_conv hIh_col u₀.rev v₀ hc0' hr0' u.rev
        (Fin.rev_le_rev.mpr hu) v hv
      simp only [I_hrev, Matrix.of_apply, Fin.rev_rev] at hf
      exact Bool.false_ne_true (hf ▸ huv)
    · have hc0' : v₀.rev < colMin I_bhrev hIbh_conv u₀.rev := by
        by_contra hge
        have hm := apply_colMin I_bhrev hIbh_conv u₀.rev
        simp only [I_bhrev, Matrix.of_apply, Fin.rev_rev] at hm
        have hle : (colMin I_bhrev hIbh_conv u₀.rev).rev ≤ colMax I hI u₀ :=
          ((apply_eq_true_iff_colMin_le_and_le_colMax I hI u₀ _).mp hm).2
        have hv_le : v₀ ≤ (colMin I_bhrev hIbh_conv u₀.rev).rev := by
          simpa using Fin.rev_le_rev.mpr (le_of_not_gt hge)
        exact not_lt_of_ge (hv_le.trans hle) hc0
      have hr0' : u₀.rev < rowMin I_bhrev hIbh_conv v₀.rev := by
        by_contra hge
        have hm := apply_rowMin I_bhrev hIbh_conv v₀.rev
        simp only [I_bhrev, Matrix.of_apply, Fin.rev_rev] at hm
        have hle : (rowMin I_bhrev hIbh_conv v₀.rev).rev ≤ rowMax I hI v₀ :=
          ((apply_eq_true_iff_rowMin_le_and_le_rowMax I hI _ v₀).mp hm).2
        have hu_le : u₀ ≤ (rowMin I_bhrev hIbh_conv v₀.rev).rev := by
          simpa using Fin.rev_le_rev.mpr (le_of_not_gt hge)
        exact not_lt_of_ge (hu_le.trans hle) hr0
      have hf := hno_sw I_bhrev hIbh_conv hIbh_col u₀.rev v₀.rev hc0' hr0' u.rev
        (Fin.rev_le_rev.mpr hu) v.rev (Fin.rev_le_rev.mpr hv)
      simp only [I_bhrev, Matrix.of_apply, Fin.rev_rev] at hf
      exact Bool.false_ne_true (hf ▸ huv)
  · by_contra hf
    have hcol_out : v < colMin I hI u ∨ colMax I hI u < v := by
      by_contra hmid; push Not at hmid
      exact hf ((apply_eq_true_iff_colMin_le_and_le_colMax I hI u v).mpr ⟨hmid.1, hmid.2⟩)
    have hrow_out : u < rowMin I hI v ∨ rowMax I hI v < u := by
      by_contra hmid; push Not at hmid
      exact hf ((apply_eq_true_iff_rowMin_le_and_le_rowMax I hI u v).mpr ⟨hmid.1, hmid.2⟩)
    rcases hcol_out with hc | hc <;> rcases hrow_out with hr | hr
    · exact hnot (Or.inl ⟨u, v, le_rfl, le_rfl, hc, hr⟩)
    · exact hnot (Or.inr (Or.inr (Or.inl ⟨u, v, le_rfl, le_rfl, hc, hr⟩)))
    · exact hnot (Or.inr (Or.inl ⟨u, v, le_rfl, le_rfl, hc, hr⟩))
    · exact hnot (Or.inr (Or.inr (Or.inr ⟨u, v, le_rfl, le_rfl, hc, hr⟩)))

/-! ### 2. Proposition 4.7: Single-Function Reduction for Connected Convex Arrays -/

/-- Strengthened jump-to-Möbius constructor recording both `M.act q₁ = q₂` and the corner
derivative `M.det / (M.c * q₁ + M.d) ^ 2 = d₂ / d₁`. -/
private lemma exists_moebius_of_ansatz_jump_full {a₀ a₁ d₁ d₂ q₁ q₂ : ℝ} (_ha : a₀ ≤ a₁)
    (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0) {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : Differentiable ℝ φ₁) (hφ₂ : Differentiable ℝ φ₂)
    (hne₁ : ∀ s ∈ Set.Icc a₀ a₁, φ₁ s ≠ q₁) (hne₂ : ∀ s ∈ Set.Icc a₀ a₁, φ₂ s ≠ q₂)
    (heq : ∀ s ∈ Set.Icc a₀ a₁,
      d₂ * deriv φ₂ s / (φ₂ s - q₂) ^ 2 = d₁ * deriv φ₁ s / (φ₁ s - q₁) ^ 2) :
    ∃ M : MoebiusCoeff,
      (∀ s ∈ Set.Icc a₀ a₁,
        M.c * φ₁ s + M.d ≠ 0 ∧ φ₂ s = (M.a * φ₁ s + M.b) / (M.c * φ₁ s + M.d) ∧
          M.act (φ₁ s) = (φ₂ s : OnePoint ℝ)) ∧
      M.c * q₁ + M.d = d₁ ∧ M.act q₁ = (q₂ : OnePoint ℝ) ∧
      M.det / (M.c * q₁ + M.d) ^ 2 = d₂ / d₁ := by
  let F₁ : ℝ → ℝ := fun s ↦ d₁ / (φ₁ s - q₁)
  let F₂ : ℝ → ℝ := fun s ↦ d₂ / (φ₂ s - q₂)
  let D : ℝ → ℝ := fun s ↦ F₂ s - F₁ s
  have hD_cont : ContinuousOn D (Set.Icc a₀ a₁) :=
    (continuousOn_const.div (hφ₂.continuous.continuousOn.sub continuousOn_const)
      fun s hs ↦ sub_ne_zero.mpr (hne₂ s hs)).sub
    (continuousOn_const.div (hφ₁.continuous.continuousOn.sub continuousOn_const)
      fun s hs ↦ sub_ne_zero.mpr (hne₁ s hs))
  have hD_deriv0 : ∀ s ∈ Set.Ico a₀ a₁, HasDerivWithinAt D 0 (Set.Ici s) s := by
    intro s hs
    have hs_cc : s ∈ Set.Icc a₀ a₁ := ⟨hs.1, hs.2.le⟩
    have hsub1 : φ₁ s - q₁ ≠ 0 := sub_ne_zero.mpr (hne₁ s hs_cc)
    have hsub2 : φ₂ s - q₂ ≠ 0 := sub_ne_zero.mpr (hne₂ s hs_cc)
    have hdF₁ : HasDerivAt F₁ (-(d₁ * deriv φ₁ s) / (φ₁ s - q₁) ^ 2) s := by
      convert (hasDerivAt_const s d₁).div (hφ₁.differentiableAt.hasDerivAt.sub_const q₁)
        hsub1 using 1
      ring
    have hdF₂ : HasDerivAt F₂ (-(d₂ * deriv φ₂ s) / (φ₂ s - q₂) ^ 2) s := by
      convert (hasDerivAt_const s d₂).div (hφ₂.differentiableAt.hasDerivAt.sub_const q₂)
        hsub2 using 1
      ring
    have hdD := hdF₂.sub hdF₁
    have h0 : -(d₂ * deriv φ₂ s) / (φ₂ s - q₂) ^ 2 - -(d₁ * deriv φ₁ s) / (φ₁ s - q₁) ^ 2 = 0 := by
      have h := heq s hs_cc
      linarith [show -(d₂ * deriv φ₂ s) / (φ₂ s - q₂) ^ 2 =
        -(d₂ * deriv φ₂ s / (φ₂ s - q₂) ^ 2) by ring,
        show -(d₁ * deriv φ₁ s) / (φ₁ s - q₁) ^ 2 = -(d₁ * deriv φ₁ s / (φ₁ s - q₁) ^ 2) by ring]
    rw [h0] at hdD
    exact hdD.hasDerivWithinAt
  let E : ℝ → ℝ := fun s ↦ F₁ s - F₂ s
  have hE_cont : ContinuousOn E (Set.Icc a₀ a₁) :=
    (continuousOn_const.div (hφ₁.continuous.continuousOn.sub continuousOn_const)
      fun s hs ↦ sub_ne_zero.mpr (hne₁ s hs)).sub
    (continuousOn_const.div (hφ₂.continuous.continuousOn.sub continuousOn_const)
      fun s hs ↦ sub_ne_zero.mpr (hne₂ s hs))
  have hE_deriv0 : ∀ s ∈ Set.Ico a₀ a₁, HasDerivWithinAt E 0 (Set.Ici s) s := by
    intro s hs
    have hs_cc : s ∈ Set.Icc a₀ a₁ := ⟨hs.1, hs.2.le⟩
    have hsub1 : φ₁ s - q₁ ≠ 0 := sub_ne_zero.mpr (hne₁ s hs_cc)
    have hsub2 : φ₂ s - q₂ ≠ 0 := sub_ne_zero.mpr (hne₂ s hs_cc)
    have hdF₁ : HasDerivAt F₁ (-(d₁ * deriv φ₁ s) / (φ₁ s - q₁) ^ 2) s := by
      convert (hasDerivAt_const s d₁).div (hφ₁.differentiableAt.hasDerivAt.sub_const q₁)
        hsub1 using 1
      ring
    have hdF₂ : HasDerivAt F₂ (-(d₂ * deriv φ₂ s) / (φ₂ s - q₂) ^ 2) s := by
      convert (hasDerivAt_const s d₂).div (hφ₂.differentiableAt.hasDerivAt.sub_const q₂)
        hsub2 using 1
      ring
    have hdE := hdF₁.sub hdF₂
    have h0 : -(d₁ * deriv φ₁ s) / (φ₁ s - q₁) ^ 2 - -(d₂ * deriv φ₂ s) / (φ₂ s - q₂) ^ 2 = 0 := by
      have h := heq s hs_cc
      linarith [show -(d₂ * deriv φ₂ s) / (φ₂ s - q₂) ^ 2 =
        -(d₂ * deriv φ₂ s / (φ₂ s - q₂) ^ 2) by ring,
        show -(d₁ * deriv φ₁ s) / (φ₁ s - q₁) ^ 2 = -(d₁ * deriv φ₁ s / (φ₁ s - q₁) ^ 2) by ring]
    rw [h0] at hdE
    exact hdE.hasDerivWithinAt
  have hD_const : ∀ s ∈ Set.Icc a₀ a₁, D s = D a₀ := fun s hs ↦ by
    have hle1 : D s ≤ D a₀ := image_le_of_deriv_right_le_deriv_boundary
      (f := D) (f' := fun _ ↦ 0) (B := fun _ ↦ D a₀) (B' := fun _ ↦ 0)
      hD_cont hD_deriv0 le_rfl continuousOn_const
      (fun t _ ↦ (hasDerivAt_const t (D a₀)).hasDerivWithinAt) (fun _ _ ↦ le_rfl) hs
    have hle2 : E s ≤ E a₀ := image_le_of_deriv_right_le_deriv_boundary
      (f := E) (f' := fun _ ↦ 0) (B := fun _ ↦ E a₀) (B' := fun _ ↦ 0)
      hE_cont hE_deriv0 le_rfl continuousOn_const
      (fun t _ ↦ (hasDerivAt_const t (E a₀)).hasDerivWithinAt) (fun _ _ ↦ le_rfl) hs
    dsimp only [D, E] at hle1 hle2 ⊢
    linarith
  let C₅ := D a₀
  let M : MoebiusCoeff :=
    { a := q₂ * C₅ + d₂
      b := q₂ * d₁ - q₁ * q₂ * C₅ - d₂ * q₁
      c := C₅
      d := d₁ - C₅ * q₁
      det_ne_zero := by
        have h : (q₂ * C₅ + d₂) * (d₁ - C₅ * q₁) - (q₂ * d₁ - q₁ * q₂ * C₅ - d₂ * q₁) * C₅ =
            d₁ * d₂ := by ring
        rw [h]; exact mul_ne_zero hd₁ hd₂ }
  have hdet_eq : M.det = d₁ * d₂ := by rw [MoebiusCoeff.det_def]; dsimp only [M]; ring
  have hq_den : M.c * q₁ + M.d = d₁ := by dsimp [M]; ring
  have hq_act : M.act q₁ = (q₂ : OnePoint ℝ) := by
    rw [M.act_coe_of_ne_zero (hq_den ▸ hd₁), hq_den]
    congr 1; dsimp [M]; field_simp [hd₁]; ring
  refine ⟨M, fun s hs ↦ ?_, hq_den, hq_act, ?_⟩
  · have hrel : d₂ / (φ₂ s - q₂) = d₁ / (φ₁ s - q₁) + C₅ := by
      have h := hD_const s hs; dsimp [D, F₁, F₂, C₅] at h ⊢; linarith
    have hsub1 : φ₁ s - q₁ ≠ 0 := sub_ne_zero.mpr (hne₁ s hs)
    have hsub2 : φ₂ s - q₂ ≠ 0 := sub_ne_zero.mpr (hne₂ s hs)
    have hrhs_ne : d₁ / (φ₁ s - q₁) + C₅ ≠ 0 := by rw [← hrel]; exact div_ne_zero hd₂ hsub2
    have hden_eq : M.c * φ₁ s + M.d = (φ₁ s - q₁) * (d₁ / (φ₁ s - q₁) + C₅) := by
      dsimp [M]; field_simp [hsub1]; ring
    have hden_ne : M.c * φ₁ s + M.d ≠ 0 := hden_eq ▸ mul_ne_zero hsub1 hrhs_ne
    have hsolve : φ₂ s = (M.a * φ₁ s + M.b) / (M.c * φ₁ s + M.d) := by
      have hcross : d₂ * (φ₁ s - q₁) = (M.c * φ₁ s + M.d) * (φ₂ s - q₂) := by
        have h1 := (div_eq_iff hsub2).mp hrel
        rw [hden_eq]
        linear_combination (φ₁ s - q₁) * h1
      rw [eq_div_iff hden_ne]
      dsimp only [M] at hcross ⊢
      linear_combination -hcross
    exact ⟨hden_ne, hsolve, by rw [M.act_coe_of_ne_zero hden_ne, ← hsolve]⟩
  · rw [hdet_eq, hq_den]; field_simp [hd₁]

/-- Algebraic rigidity of `MoebiusCoeff`: if `P₁` and `P₂` map two distinct finite points `p₀ ≠ q₀`
to the same finite images `p₁, q₁ ∈ ℝ` and have equal derivatives `M.det / (M.c * p₀ + M.d) ^ 2` at
`p₀`, then `P₁.act = P₂.act` on all of `OnePoint ℝ`. -/
private lemma moebius_act_eq_of_two_pts_and_deriv {P₁ P₂ : MoebiusCoeff} {p₀ q₀ p₁ q₁ : ℝ}
    (hpq : p₀ ≠ q₀)
    (hp₁_den : P₁.c * p₀ + P₁.d ≠ 0) (hp₂_den : P₂.c * p₀ + P₂.d ≠ 0)
    (hp₁_val : (P₁.a * p₀ + P₁.b) / (P₁.c * p₀ + P₁.d) = p₁)
    (hp₂_val : (P₂.a * p₀ + P₂.b) / (P₂.c * p₀ + P₂.d) = p₁)
    (hq₁_act : P₁.act q₀ = (q₁ : OnePoint ℝ)) (hq₂_act : P₂.act q₀ = (q₁ : OnePoint ℝ))
    (hderiv : P₁.det / (P₁.c * p₀ + P₁.d) ^ 2 = P₂.det / (P₂.c * p₀ + P₂.d) ^ 2) :
    ∀ z : OnePoint ℝ, P₁.act z = P₂.act z := by
  let H := P₂.inv.mul P₁
  have hHp_den : H.c * p₀ + H.d ≠ 0 := by
    have hcomp : H.c * p₀ + H.d = (P₁.c * p₀ + P₁.d) * (P₂.inv.c * p₁ + P₂.inv.d) := by
      rw [← hp₁_val]
      dsimp only [H]
      simp only [MoebiusCoeff.mul_c, MoebiusCoeff.mul_d]
      field_simp [hp₁_den]; ring
    have hinv_den : P₂.inv.c * p₁ + P₂.inv.d = P₂.det / (P₂.c * p₀ + P₂.d) := by
      rw [← hp₂_val, MoebiusCoeff.det_def]
      simp only [MoebiusCoeff.inv_c, MoebiusCoeff.inv_d]
      field_simp [hp₂_den]; ring
    rw [hcomp, hinv_den]
    exact mul_ne_zero hp₁_den (div_ne_zero P₂.det_ne_zero hp₂_den)
  have hHp_act : H.act p₀ = (p₀ : OnePoint ℝ) := by
    dsimp only [H]
    have h1 : P₁.act p₀ = (p₁ : OnePoint ℝ) := by rw [P₁.act_coe_of_ne_zero hp₁_den, hp₁_val]
    have h2 : P₂.act p₀ = (p₁ : OnePoint ℝ) := by rw [P₂.act_coe_of_ne_zero hp₂_den, hp₂_val]
    rw [MoebiusCoeff.act_mul, h1, ← h2, MoebiusCoeff.act_inv_left]
  have hHp_eq : (H.a * p₀ + H.b) / (H.c * p₀ + H.d) = p₀ := by
    rw [H.act_coe_of_ne_zero hHp_den] at hHp_act
    exact OnePoint.coe_eq_coe.mp hHp_act
  have hHq_act : H.act q₀ = (q₀ : OnePoint ℝ) := by
    dsimp only [H]; rw [MoebiusCoeff.act_mul, hq₁_act, ← hq₂_act, MoebiusCoeff.act_inv_left]
  have hHq_den : H.c * q₀ + H.d ≠ 0 := by
    intro h0; rw [H.act_coe_of_eq_zero h0] at hHq_act
    exact OnePoint.coe_ne_infty q₀ hHq_act.symm
  have hHq_eq : (H.a * q₀ + H.b) / (H.c * q₀ + H.d) = q₀ := by
    rw [H.act_coe_of_ne_zero hHq_den] at hHq_act
    exact OnePoint.coe_eq_coe.mp hHq_act
  have hH_deriv : H.det / (H.c * p₀ + H.d) ^ 2 = 1 := by
    have hcomp : H.c * p₀ + H.d = (P₁.c * p₀ + P₁.d) * (P₂.det / (P₂.c * p₀ + P₂.d)) := by
      have hb1 : P₁.b = p₁ * (P₁.c * p₀ + P₁.d) - P₁.a * p₀ := by
        linarith [(div_eq_iff hp₁_den).mp hp₁_val]
      have hb2 : P₂.b = p₁ * (P₂.c * p₀ + P₂.d) - P₂.a * p₀ := by
        linarith [(div_eq_iff hp₂_den).mp hp₂_val]
      dsimp only [H]
      rw [MoebiusCoeff.det_def]
      simp only [MoebiusCoeff.mul_c, MoebiusCoeff.mul_d, MoebiusCoeff.inv_c, MoebiusCoeff.inv_d]
      rw [hb1, hb2]
      field_simp [hp₂_den]; ring
    have hdet_H : H.det = P₂.det * P₁.det := by
      dsimp only [H]; simp only [MoebiusCoeff.det_mul, MoebiusCoeff.det_inv]
    rw [hdet_H, hcomp]
    have hd2 : P₂.det ≠ 0 := P₂.det_ne_zero
    have heq_d := (div_eq_div_iff (pow_ne_zero 2 hp₁_den) (pow_ne_zero 2 hp₂_den)).mp hderiv
    field_simp [hp₁_den, hp₂_den, hd2]
    linarith
  have heq_p : H.a * p₀ + H.b = p₀ * (H.c * p₀ + H.d) := (div_eq_iff hHp_den).mp hHp_eq
  have heq_q : H.a * q₀ + H.b = q₀ * (H.c * q₀ + H.d) := (div_eq_iff hHq_den).mp hHq_eq
  have hsub_ne : p₀ - q₀ ≠ 0 := sub_ne_zero.mpr hpq
  have ha_rel : H.a = H.c * (p₀ + q₀) + H.d := by
    have hdiff : (p₀ - q₀) * (H.a - (H.c * (p₀ + q₀) + H.d)) = 0 := by
      linear_combination heq_p - heq_q
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hsub_ne)
  have hb_rel : H.b = -H.c * p₀ * q₀ := by linear_combination heq_p - p₀ * ha_rel
  have hdet_rel : H.det = (H.c * p₀ + H.d) * (H.c * q₀ + H.d) := by
    rw [MoebiusCoeff.det_def, ha_rel, hb_rel]; ring
  have hdet_sq : H.det = (H.c * p₀ + H.d) ^ 2 := (div_eq_one_iff_eq (pow_ne_zero 2 hHp_den)).mp
    hH_deriv
  have hc_zero : H.c = 0 := by
    have heq_det : (H.c * p₀ + H.d) ^ 2 = (H.c * p₀ + H.d) * (H.c * q₀ + H.d) :=
      hdet_sq.symm.trans hdet_rel
    have h1 : (H.c * p₀ + H.d) * (H.c * (p₀ - q₀)) = 0 := by linear_combination heq_det
    exact ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hHp_den)).resolve_right hsub_ne)
  have hb_zero : H.b = 0 := by rw [hb_rel, hc_zero]; ring
  have ha_eq_d : H.a = H.d := by rw [ha_rel, hc_zero]; ring
  have hd_ne : H.d ≠ 0 := by simpa [hc_zero] using hHp_den
  have hH_id : ∀ w : OnePoint ℝ, H.act w = w := fun w ↦
    MoebiusCoeff.act_of_linAct_smul H hd_ne (by ext <;> simp [ha_eq_d, hb_zero, hc_zero])
  intro z
  have hz := congrArg P₂.act (hH_id z)
  dsimp only [H] at hz
  rwa [MoebiusCoeff.act_mul, MoebiusCoeff.act_inv_right] at hz

/-- Helper gluing continuous maps on grid intervals `[x u.castSucc, x u.succ]` agreeing at internal
grid points into a single continuous map on `[0, 1]`. -/
private lemma continuousOn_glue_unitGrid {k : ℕ} {X : Type*} [TopologicalSpace X]
    (x : UnitGrid k) (dflt : X) (F : Fin k → ℝ → X)
    (hcont : ∀ u : Fin k, ContinuousOn (F u) (Set.Icc (x u.castSucc) (x u.succ)))
    (hmatch : ∀ ⦃u₁ u₂ : Fin k⦄, u₁.val + 1 = u₂.val → F u₁ (x u₁.succ) = F u₂ (x u₂.castSucc)) :
    let g : ℝ → X := fun s ↦
      if hex : ∃ u : Fin k, s ∈ Set.Icc (x u.castSucc) (x u.succ) then
        F (Classical.choose hex) s
      else dflt
    ContinuousOn g (Set.Icc 0 1) ∧
      ∀ (u : Fin k) (s : ℝ), s ∈ Set.Icc (x u.castSucc) (x u.succ) → g s = F u s := by
  classical
  intro g
  have hoverlap : ∀ (u₁ u₂ : Fin k) (s : ℝ),
      s ∈ Set.Icc (x u₁.castSucc) (x u₁.succ) → s ∈ Set.Icc (x u₂.castSucc) (x u₂.succ) →
      F u₁ s = F u₂ s := by
    intro u₁ u₂ s hs1 hs2
    rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
    · have hle : x u₁.succ ≤ x u₂.castSucc := x.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      have hs_eq1 : s = x u₁.succ := le_antisymm hs1.2 (hle.trans hs2.1)
      have hs_eq2 : s = x u₂.castSucc := le_antisymm (hs1.2.trans hle) hs2.1
      have hpt_eq : x u₁.succ = x u₂.castSucc := hs_eq1.symm.trans hs_eq2
      have hidx_eq : u₁.succ = u₂.castSucc := x.strictMono.injective hpt_eq
      have hu12 : u₁.val + 1 = u₂.val := by simpa [Fin.ext_iff] using hidx_eq
      exact (congrArg (F u₁) hs_eq1).trans ((hmatch hu12).trans (congrArg (F u₂) hs_eq2.symm))
    · rfl
    · have hle : x u₂.succ ≤ x u₁.castSucc := x.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
      have hs_eq2 : s = x u₂.succ := le_antisymm hs2.2 (hle.trans hs1.1)
      have hs_eq1 : s = x u₁.castSucc := le_antisymm (hs2.2.trans hle) hs1.1
      have hidx_eq : u₂.succ = u₁.castSucc := x.strictMono.injective (hs_eq2.symm.trans hs_eq1)
      have hu21 : u₂.val + 1 = u₁.val := by simpa [Fin.ext_iff] using hidx_eq
      exact (congrArg (F u₁) hs_eq1).trans
        ((hmatch hu21).symm.trans (congrArg (F u₂) hs_eq2.symm))
  have hg_on : ∀ (u : Fin k) (s : ℝ), s ∈ Set.Icc (x u.castSucc) (x u.succ) → g s = F u s := by
    intro u s hs
    have hex : ∃ u' : Fin k, s ∈ Set.Icc (x u'.castSucc) (x u'.succ) := ⟨u, hs⟩
    dsimp only [g]; simp only [hex, ↓reduceDIte]
    exact hoverlap (Classical.choose hex) u s (Classical.choose_spec hex) hs
  have hcov : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ u : Fin k, s ∈ Set.Icc (x u.castSucc) (x u.succ) := by
    intro s hs
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
      subst hk_eq
      exact zero_ne_one (x.apply_zero.symm.trans x.apply_last)
    by_cases hs1 : s = 1
    · subst hs1
      let u_last : Fin k := ⟨k - 1, by omega⟩
      have hlast : u_last.succ = Fin.last k := Fin.ext (by dsimp [u_last]; omega)
      exact ⟨u_last, ⟨(x.mem_Icc_zero_one u_last.castSucc).2, by rw [hlast, x.apply_last]⟩⟩
    · have hs_lt1 : s < 1 := lt_of_le_of_ne hs.2 hs1
      exact ⟨x.rightCellIdx s hs.1 hs_lt1,
        ⟨(x.mem_rightCellIdx hs.1 hs_lt1).1, (x.mem_rightCellIdx hs.1 hs_lt1).2.le⟩⟩
  refine ⟨fun s₀ hs₀ ↦ ?_, hg_on⟩
  rw [ContinuousWithinAt, Filter.tendsto_iff_forall_eventually_mem]
  intro W hW
  have hmem_W : ∀ u : Fin k, ∃ U' ∈ 𝓝 s₀,
      ∀ s ∈ U' ∩ Set.Icc (x u.castSucc) (x u.succ), g s ∈ W := fun u ↦ by
    by_cases hmem : s₀ ∈ Set.Icc (x u.castSucc) (x u.succ)
    · have hc_u : ContinuousWithinAt g (Set.Icc (x u.castSucc) (x u.succ)) s₀ :=
        (hcont u s₀ hmem).congr (fun s hs ↦ hg_on u s hs) (hg_on u s₀ hmem)
      obtain ⟨U', hU'_open, hs₀_U', hsub⟩ := mem_nhdsWithin.mp (Filter.mem_map.mp (hc_u hW))
      exact ⟨U', hU'_open.mem_nhds hs₀_U', fun s hs ↦ hsub hs⟩
    · exact ⟨(Set.Icc (x u.castSucc) (x u.succ))ᶜ,
        isClosed_Icc.isOpen_compl.mem_nhds hmem, fun s hs ↦ absurd hs.2 hs.1⟩
  choose U' hU'_nhds hU'_sub using hmem_W
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Filter.iInter_mem.mpr hU'_nhds] with s hs_inter hs01
  obtain ⟨u, hsu⟩ := hcov s hs01
  exact hU'_sub u s ⟨Set.mem_iInter.mp hs_inter u, hsu⟩

/-- **Proposition 4.7 (`6v_perm4.tex:799-840`)**: for any connected convex `k × l` array `I`
(`IsConvexArray I` and `HasAdjacentRowOverlap I`), `r ≠ 0`, `0 < c`, and any smooth EL solution
`(h, g, gCell)`, there exist single continuous maps `φ, ψ : ℝ → OnePoint ℝ` on `[0, 1]` with
finitely many `∞` values (at most one per grid interval), pole-free `C¹` cell representatives
`(φCell u v, ψCell u v)`, and cell Möbius gauges `G : Fin k → Fin l → MoebiusCoeff` simultaneously
relating both `φ` and `ψ` to `(φCell u v, ψCell u v)` on every active cell `I u v = true`. -/
theorem proposition_convex_single_functions {k l : ℕ} {x : UnitGrid k} {y : UnitGrid l}
    {I : Matrix (Fin k) (Fin l) Bool} (hI : IsConvexArray I) (hconn : HasAdjacentRowOverlap I)
    {r c C : ℝ} (hr : r ≠ 0) (hc : 0 < c)
    {h : HeightFun} {g : ℝ × ℝ → ℝ} {gCell : Fin k → Fin l → ℝ → ℝ → ℝ}
    (hg : IsCellContinuousDensity x y I c C h g gCell)
    (hel : ∀ ⦃x₁ x₂ y₁ y₂ : ℝ⦄, 0 < x₁ → x₁ ≤ x₂ → x₂ < 1 → 0 < y₁ → y₁ ≤ y₂ → y₂ < 1 →
      0 < quadLimLL g x₁ y₁ → 0 < quadLimRR g x₂ y₂ →
      0 < quadLimLR g x₁ y₂ → 0 < quadLimRL g x₂ y₁ →
      Real.log ((quadLimLL g x₁ y₁ * quadLimRR g x₂ y₂) /
        (quadLimLR g x₁ y₂ * quadLimRL g x₂ y₁)) -
          2 * r * ∫ t in y₁..y₂, ∫ s in x₁..x₂, g (s, t) = 0) :
    ∃ (φ ψ : ℝ → OnePoint ℝ) (φCell ψCell : Fin k → Fin l → ℝ → ℝ)
      (G : Fin k → Fin l → MoebiusCoeff),
      ContinuousOn φ (Set.Icc 0 1) ∧ ContinuousOn ψ (Set.Icc 0 1) ∧
      {s ∈ Set.Icc 0 1 | φ s = ∞}.Finite ∧ {t ∈ Set.Icc 0 1 | ψ t = ∞}.Finite ∧
      (∀ u v, Differentiable ℝ (φCell u v) ∧ Continuous (deriv (φCell u v)) ∧
        Differentiable ℝ (ψCell u v) ∧ Continuous (deriv (ψCell u v))) ∧
      (∀ u v, ∀ s ∈ Set.Icc (x u.castSucc) (x u.succ), ∀ t ∈ Set.Icc (y v.castSucc) (y v.succ),
        φCell u v s ≠ ψCell u v t ∧
          gCell u v s t = -(1 / r) * (deriv (φCell u v) s * deriv (ψCell u v) t) /
            (φCell u v s - ψCell u v t) ^ 2) ∧
      (∀ u v, I u v = true →
        (∀ s ∈ Set.Icc (x u.castSucc) (x u.succ), φ s = (G u v).act (φCell u v s)) ∧
        (∀ t ∈ Set.Icc (y v.castSucc) (y v.succ), ψ t = (G u v).act (ψCell u v t))) := by
  classical
  have hcol_conn : HasAdjacentColOverlap I :=
    (hI.hasAdjacentRowOverlap_iff_hasAdjacentColOverlap).mp hconn
  obtain ⟨φCell, ψCell, hdiff, hderiv_ne, hans⟩ := proposition_two_functions hr hc hg hel
  obtain ⟨hjmp_v, hjmp_h⟩ := proposition_jumps hc hg hel
  have hex_Rh : ∀ (u u' : Fin k) (v : Fin l),
      u.val + 1 = u'.val → I u v = true → I u' v = true →
      ∃ M : MoebiusCoeff,
        let p₁ := φCell u v (x u.succ)
        let p₂ := φCell u' v (x u'.castSucc)
        let C_h := gCell u' v (x u'.castSucc) (y v.succ) / gCell u v (x u.succ) (y v.succ)
        (∀ t ∈ Set.Icc (y v.castSucc) (y v.succ),
          M.c * ψCell u v t + M.d ≠ 0 ∧
            ψCell u' v t = (M.a * ψCell u v t + M.b) / (M.c * ψCell u v t + M.d) ∧
            M.act (ψCell u v t) = (ψCell u' v t : OnePoint ℝ)) ∧
        M.c * p₁ + M.d ≠ 0 ∧ M.act p₁ = (p₂ : OnePoint ℝ) ∧
        (M.a * p₁ + M.b) / (M.c * p₁ + M.d) = p₂ ∧
        M.det / (M.c * p₁ + M.d) ^ 2 =
          deriv (φCell u' v) (x u'.castSucc) / (C_h * deriv (φCell u v) (x u.succ)) := by
    intro u u' v hu12 hIu hIu'
    have hlt_u : u < u' := Fin.lt_def.mpr (by omega)
    have hgap : ∀ w : Fin k, u < w → w < u' → I w v = false := fun w hw1 hw2 ↦ by
      exfalso; have := Fin.lt_def.mp hw1; have := Fin.lt_def.mp hw2; omega
    obtain ⟨C_h, hCh_pos, hjmp⟩ := hjmp_h v hlt_u hIu hIu' hgap
    have hy_top : y v.succ ∈ Set.Icc (y v.castSucc) (y v.succ) :=
      ⟨(y.strictMono v.castSucc_lt_succ).le, le_rfl⟩
    have hg_pos : 0 < gCell u v (x u.succ) (y v.succ) := hc.trans_le
      (hg.2.2.2.2.2.2 u v hIu (x u.succ, y v.succ)
        ⟨⟨(x.strictMono u.castSucc_lt_succ).le, le_rfl⟩, hy_top⟩).1
    have hCh_eq : C_h = gCell u' v (x u'.castSucc) (y v.succ) / gCell u v (x u.succ) (y v.succ) :=
      (eq_div_iff hg_pos.ne').mpr (hjmp (y v.succ) hy_top).symm
    have hd1_ne : C_h * deriv (φCell u v) (x u.succ) ≠ 0 :=
      mul_ne_zero hCh_pos.ne' ((hderiv_ne u v hIu).1 (x u.succ)
        ⟨(x.strictMono u.castSucc_lt_succ).le, le_rfl⟩)
    have hd2_ne : deriv (φCell u' v) (x u'.castSucc) ≠ 0 :=
      (hderiv_ne u' v hIu').1 (x u'.castSucc) ⟨le_rfl, (x.strictMono u'.castSucc_lt_succ).le⟩
    obtain ⟨M, hM_t, hM_den, hM_act, hM_der⟩ := exists_moebius_of_ansatz_jump_full
      (y.strictMono v.castSucc_lt_succ).le hd1_ne hd2_ne (hdiff u v).2.2.1 (hdiff u' v).2.2.1
      (fun t ht ↦ (hans u v (x u.succ) ⟨(x.strictMono u.castSucc_lt_succ).le, le_rfl⟩ t ht).1.symm)
      (fun t ht ↦ (hans u' v (x u'.castSucc)
        ⟨le_rfl, (x.strictMono u'.castSucc_lt_succ).le⟩ t ht).1.symm)
      (fun t ht ↦ by
        have ha1 := (hans u v (x u.succ) ⟨(x.strictMono u.castSucc_lt_succ).le, le_rfl⟩ t ht).2
        have ha2 := (hans u' v (x u'.castSucc)
          ⟨le_rfl, (x.strictMono u'.castSucc_lt_succ).le⟩ t ht).2
        have hj := hjmp t ht
        have h1 : -(1 / r) * (deriv (φCell u' v) (x u'.castSucc) * deriv (ψCell u' v) t) /
            (φCell u' v (x u'.castSucc) - ψCell u' v t) ^ 2 =
            C_h * (-(1 / r) * (deriv (φCell u v) (x u.succ) * deriv (ψCell u v) t) /
            (φCell u v (x u.succ) - ψCell u v t) ^ 2) := by
          rw [← ha1, ← ha2, hj]
        have hmr := congrArg (fun z ↦ -r * z) h1
        have hsq1 : (ψCell u v t - φCell u v (x u.succ)) ^ 2 =
            (φCell u v (x u.succ) - ψCell u v t) ^ 2 := by ring
        have hsq2 : (ψCell u' v t - φCell u' v (x u'.castSucc)) ^ 2 =
            (φCell u' v (x u'.castSucc) - ψCell u' v t) ^ 2 := by ring
        rw [hsq1, hsq2]
        field_simp [hr] at hmr ⊢
        linarith)
    have hp_ne : M.c * φCell u v (x u.succ) + M.d ≠ 0 := hM_den ▸ hd1_ne
    have hp_val : (M.a * φCell u v (x u.succ) + M.b) / (M.c * φCell u v (x u.succ) + M.d) =
        φCell u' v (x u'.castSucc) := by
      have ha := hM_act; rw [M.act_coe_of_ne_zero hp_ne] at ha; exact OnePoint.coe_eq_coe.mp ha
    exact ⟨M, hM_t, hp_ne, hM_act, hp_val, hCh_eq ▸ hM_der⟩
  have hex_Rv : ∀ (u : Fin k) (v v' : Fin l),
      v.val + 1 = v'.val → I u v = true → I u v' = true →
      ∃ N : MoebiusCoeff,
        let q₁ := ψCell u v (y v.succ)
        let q₂ := ψCell u v' (y v'.castSucc)
        (∀ s ∈ Set.Icc (x u.castSucc) (x u.succ),
          N.c * φCell u v s + N.d ≠ 0 ∧
            φCell u v' s = (N.a * φCell u v s + N.b) / (N.c * φCell u v s + N.d) ∧
            N.act (φCell u v s) = (φCell u v' s : OnePoint ℝ) ∧
            N.det / (N.c * φCell u v s + N.d) ^ 2 =
              deriv (φCell u v') s / deriv (φCell u v) s) ∧
        N.c * q₁ + N.d ≠ 0 ∧ N.act q₁ = (q₂ : OnePoint ℝ) := by
    intro u v v' hv12 hIv hIv'
    have hlt_v : v < v' := Fin.lt_def.mpr (by omega)
    have hgap : ∀ w : Fin l, v < w → w < v' → I u w = false := fun w hw1 hw2 ↦ by
      exfalso; have := Fin.lt_def.mp hw1; have := Fin.lt_def.mp hw2; omega
    obtain ⟨C_v, hCv_pos, hjmp⟩ := hjmp_v u hlt_v hIv hIv' hgap
    have hd1_ne : C_v * deriv (ψCell u v) (y v.succ) ≠ 0 :=
      mul_ne_zero hCv_pos.ne' ((hderiv_ne u v hIv).2 (y v.succ)
        ⟨(y.strictMono v.castSucc_lt_succ).le, le_rfl⟩)
    have hd2_ne : deriv (ψCell u v') (y v'.castSucc) ≠ 0 :=
      (hderiv_ne u v' hIv').2 (y v'.castSucc) ⟨le_rfl, (y.strictMono v'.castSucc_lt_succ).le⟩
    obtain ⟨N, hN_s, hN_den, hN_act, _⟩ := exists_moebius_of_ansatz_jump_full
      (x.strictMono u.castSucc_lt_succ).le hd1_ne hd2_ne (hdiff u v).1 (hdiff u v').1
      (fun s hs ↦ (hans u v s hs (y v.succ) ⟨(y.strictMono v.castSucc_lt_succ).le, le_rfl⟩).1)
      (fun s hs ↦ (hans u v' s hs (y v'.castSucc)
        ⟨le_rfl, (y.strictMono v'.castSucc_lt_succ).le⟩).1)
      (fun s hs ↦ by
        have ha1 := (hans u v s hs (y v.succ) ⟨(y.strictMono v.castSucc_lt_succ).le, le_rfl⟩).2
        have ha2 := (hans u v' s hs (y v'.castSucc)
          ⟨le_rfl, (y.strictMono v'.castSucc_lt_succ).le⟩).2
        have hj := hjmp s hs
        have h1 : -(1 / r) * (deriv (φCell u v') s * deriv (ψCell u v') (y v'.castSucc)) /
            (φCell u v' s - ψCell u v' (y v'.castSucc)) ^ 2 =
            C_v * (-(1 / r) * (deriv (φCell u v) s * deriv (ψCell u v) (y v.succ)) /
            (φCell u v s - ψCell u v (y v.succ)) ^ 2) := by
          rw [← ha1, ← ha2, hj]
        have hmr := congrArg (fun z ↦ -r * z) h1
        field_simp [hr] at hmr ⊢
        linarith)
    refine ⟨N, fun s hs ↦ ?_, hN_den ▸ hd1_ne, hN_act⟩
    obtain ⟨hden_s, hval_s, hact_s⟩ := hN_s s hs
    have huniq : UniqueDiffWithinAt ℝ (Set.Icc (x u.castSucc) (x u.succ)) s :=
      uniqueDiffOn_Icc (x.strictMono u.castSucc_lt_succ) s hs
    have hd_lhs : HasDerivWithinAt (φCell u v') (deriv (φCell u v') s)
        (Set.Icc (x u.castSucc) (x u.succ)) s :=
      ((hdiff u v').1.differentiableAt (x := s)).hasDerivAt.hasDerivWithinAt
    have hd_rhs_at : HasDerivAt
        (fun z ↦ (N.a * φCell u v z + N.b) / (N.c * φCell u v z + N.d))
        (N.det * deriv (φCell u v) s / (N.c * φCell u v s + N.d) ^ 2) s := by
      have hf := ((hdiff u v).1.differentiableAt (x := s)).hasDerivAt
      convert ((hf.const_mul N.a).add_const N.b).div ((hf.const_mul N.c).add_const N.d) hden_s
        using 1
      rw [MoebiusCoeff.det_def]; ring
    have hd_eq := huniq.eq_deriv _ hd_lhs
      (hd_rhs_at.hasDerivWithinAt.congr (fun z hz ↦ (hN_s z hz).2.1) hval_s)
    have hdφ_ne : deriv (φCell u v) s ≠ 0 := (hderiv_ne u v hIv).1 s hs
    refine ⟨hden_s, hval_s, hact_s, ?_⟩
    rw [hd_eq]; field_simp [hdφ_ne, hden_s]
  let Rh : ∀ (u u' : Fin k) (v : Fin l),
      u.val + 1 = u'.val → I u v = true → I u' v = true → MoebiusCoeff :=
    fun u u' v hu12 h1 h2 ↦ Classical.choose (hex_Rh u u' v hu12 h1 h2)
  let Rv : ∀ (u : Fin k) (v v' : Fin l),
      v.val + 1 = v'.val → I u v = true → I u v' = true → MoebiusCoeff :=
    fun u v v' hv12 h1 h2 ↦ Classical.choose (hex_Rv u v v' hv12 h1 h2)
  have hplaq : ∀ (u u' : Fin k) (v v' : Fin l) (hu12 : u.val + 1 = u'.val)
      (hv12 : v.val + 1 = v'.val) (h00 : I u v = true) (h10 : I u' v = true)
      (h01 : I u v' = true) (h11 : I u' v' = true) (z : OnePoint ℝ),
      ((Rh u u' v' hu12 h01 h11).mul (Rv u v v' hv12 h00 h01)).act z =
        ((Rv u' v v' hv12 h10 h11).mul (Rh u u' v hu12 h00 h10)).act z := by
    intro u u' v v' hu12 hv12 h00 h10 h01 h11
    let M_bot := Rh u u' v hu12 h00 h10
    let M_top := Rh u u' v' hu12 h01 h11
    let N_l := Rv u v v' hv12 h00 h01
    let N_r := Rv u' v v' hv12 h10 h11
    obtain ⟨hMb_t, hMb_den, hMb_act, hMb_val, hMb_der⟩ := Classical.choose_spec
      (hex_Rh u u' v hu12 h00 h10)
    obtain ⟨hMt_t, hMt_den, hMt_act, hMt_val, hMt_der⟩ := Classical.choose_spec
      (hex_Rh u u' v' hu12 h01 h11)
    obtain ⟨hNl_s, _, hNl_act⟩ := Classical.choose_spec (hex_Rv u v v' hv12 h00 h01)
    obtain ⟨hNr_s, _, hNr_act⟩ := Classical.choose_spec (hex_Rv u' v v' hv12 h10 h11)
    have hxu_mem_u : x u.succ ∈ Set.Icc (x u.castSucc) (x u.succ) :=
      ⟨(x.strictMono u.castSucc_lt_succ).le, le_rfl⟩
    have hxu_mem_u' : x u'.castSucc ∈ Set.Icc (x u'.castSucc) (x u'.succ) :=
      ⟨le_rfl, (x.strictMono u'.castSucc_lt_succ).le⟩
    have hyv_mem_v : y v.succ ∈ Set.Icc (y v.castSucc) (y v.succ) :=
      ⟨(y.strictMono v.castSucc_lt_succ).le, le_rfl⟩
    have hyv_mem_v' : y v'.castSucc ∈ Set.Icc (y v'.castSucc) (y v'.succ) :=
      ⟨le_rfl, (y.strictMono v'.castSucc_lt_succ).le⟩
    obtain ⟨hNl_den, hNl_val, hNl_p_act, hNl_der⟩ := hNl_s (x u.succ) hxu_mem_u
    obtain ⟨hNr_den, hNr_val, hNr_p_act, hNr_der⟩ := hNr_s (x u'.castSucc) hxu_mem_u'
    let p₀ := φCell u v (x u.succ)
    let q₀ := ψCell u v (y v.succ)
    let p₁ := φCell u' v' (x u'.castSucc)
    let q₁ := ψCell u' v' (y v'.castSucc)
    have hpq : p₀ ≠ q₀ := (hans u v (x u.succ) hxu_mem_u (y v.succ) hyv_mem_v).1
    let P₁ := M_top.mul N_l
    let P₂ := N_r.mul M_bot
    have hNl_val' : (N_l.a * p₀ + N_l.b) / (N_l.c * p₀ + N_l.d) = φCell u v' (x u.succ) :=
      hNl_val.symm
    have hP₁_den_eq : P₁.c * p₀ + P₁.d =
        (N_l.c * p₀ + N_l.d) * (M_top.c * φCell u v' (x u.succ) + M_top.d) := by
      have hd_nz : N_l.c * p₀ + N_l.d ≠ 0 := hNl_den
      rw [← hNl_val']
      dsimp only [P₁]
      simp only [MoebiusCoeff.mul_c, MoebiusCoeff.mul_d]
      field_simp [hd_nz]; ring
    have hP₁_den : P₁.c * p₀ + P₁.d ≠ 0 := hP₁_den_eq ▸ mul_ne_zero hNl_den hMt_den
    have hP₁_val : (P₁.a * p₀ + P₁.b) / (P₁.c * p₀ + P₁.d) = p₁ := by
      have hact : P₁.act p₀ = (p₁ : OnePoint ℝ) := by
        dsimp only [P₁]; rw [MoebiusCoeff.act_mul, hNl_p_act, hMt_act]
      rw [P₁.act_coe_of_ne_zero hP₁_den] at hact
      exact OnePoint.coe_eq_coe.mp hact
    have hP₂_den_eq : P₂.c * p₀ + P₂.d =
        (M_bot.c * p₀ + M_bot.d) * (N_r.c * φCell u' v (x u'.castSucc) + N_r.d) := by
      have hd_nz : M_bot.c * p₀ + M_bot.d ≠ 0 := hMb_den
      have hval' : (M_bot.a * p₀ + M_bot.b) / (M_bot.c * p₀ + M_bot.d) =
          φCell u' v (x u'.castSucc) := hMb_val
      rw [← hval']
      dsimp only [P₂]
      simp only [MoebiusCoeff.mul_c, MoebiusCoeff.mul_d]
      field_simp [hd_nz]; ring
    have hP₂_den : P₂.c * p₀ + P₂.d ≠ 0 := hP₂_den_eq ▸ mul_ne_zero hMb_den hNr_den
    have hP₂_val : (P₂.a * p₀ + P₂.b) / (P₂.c * p₀ + P₂.d) = p₁ := by
      have hact : P₂.act p₀ = (p₁ : OnePoint ℝ) := by
        dsimp only [P₂]; rw [MoebiusCoeff.act_mul, hMb_act, hNr_p_act]
      rw [P₂.act_coe_of_ne_zero hP₂_den] at hact
      exact OnePoint.coe_eq_coe.mp hact
    have hP₁_q : P₁.act q₀ = (q₁ : OnePoint ℝ) := by
      dsimp only [P₁]; rw [MoebiusCoeff.act_mul, hNl_act, (hMt_t (y v'.castSucc) hyv_mem_v').2.2]
    have hP₂_q : P₂.act q₀ = (q₁ : OnePoint ℝ) := by
      dsimp only [P₂]; rw [MoebiusCoeff.act_mul, (hMb_t (y v.succ) hyv_mem_v).2.2, hNr_act]
    have hvert := proposition_vertex_relation hc hg hel
      (Fin.lt_def.mpr (by omega) : u < u') (Fin.lt_def.mpr (by omega) : v < v')
      h00 h01 h10 h11 (fun w _ hw1 hw2 _ _ ↦ by
        exfalso; have := Fin.lt_def.mp hw1; have := Fin.lt_def.mp hw2; omega)
    have hCh_const : ∀ (w : Fin l) (hw0 : I u w = true) (hw1 : I u' w = true),
        gCell u' w (x u'.castSucc) (y w.succ) / gCell u w (x u.succ) (y w.succ) =
          gCell u' w (x u'.castSucc) (y w.castSucc) / gCell u w (x u.succ) (y w.castSucc) := by
      intro w hw0 hw1
      obtain ⟨Cw, _, hjw⟩ := hjmp_h w (Fin.lt_def.mpr (by omega)) hw0 hw1 fun z hz1 hz2 ↦ by
        exfalso; have := Fin.lt_def.mp hz1; have := Fin.lt_def.mp hz2; omega
      have htop_w := hjw (y w.succ) ⟨(y.strictMono w.castSucc_lt_succ).le, le_rfl⟩
      have hbot_w := hjw (y w.castSucc) ⟨le_rfl, (y.strictMono w.castSucc_lt_succ).le⟩
      have hp_top := hc.trans_le (hg.2.2.2.2.2.2 u w hw0 (x u.succ, y w.succ)
        ⟨hxu_mem_u, ⟨(y.strictMono w.castSucc_lt_succ).le, le_rfl⟩⟩).1
      have hp_bot := hc.trans_le (hg.2.2.2.2.2.2 u w hw0 (x u.succ, y w.castSucc)
        ⟨hxu_mem_u, ⟨le_rfl, (y.strictMono w.castSucc_lt_succ).le⟩⟩).1
      rw [htop_w, hbot_w, mul_div_cancel_right₀ Cw hp_top.ne', mul_div_cancel_right₀ Cw hp_bot.ne']
    have hCh_eq_bot_top :
        gCell u' v' (x u'.castSucc) (y v'.succ) / gCell u v' (x u.succ) (y v'.succ) =
          gCell u' v (x u'.castSucc) (y v.succ) / gCell u v (x u.succ) (y v.succ) := by
      rw [hCh_const v' h01 h11]
      have hg00_pos := hc.trans_le (hg.2.2.2.2.2.2 u v h00 (x u.succ, y v.succ)
        ⟨hxu_mem_u, hyv_mem_v⟩).1
      have hg01_pos := hc.trans_le (hg.2.2.2.2.2.2 u v' h01 (x u.succ, y v'.castSucc)
        ⟨hxu_mem_u, hyv_mem_v'⟩).1
      have hg10_pos := hc.trans_le (hg.2.2.2.2.2.2 u' v h10 (x u'.castSucc, y v.succ)
        ⟨hxu_mem_u', hyv_mem_v⟩).1
      have hv_prod := (div_eq_one_iff_eq (mul_pos hg01_pos hg10_pos).ne').mp hvert
      rw [div_eq_div_iff hg01_pos.ne' hg00_pos.ne']
      linarith
    have hP_deriv : P₁.det / (P₁.c * p₀ + P₁.d) ^ 2 = P₂.det / (P₂.c * p₀ + P₂.d) ^ 2 := by
      have hdet1 : P₁.det = M_top.det * N_l.det := MoebiusCoeff.det_mul M_top N_l
      have hdet2 : P₂.det = N_r.det * M_bot.det := MoebiusCoeff.det_mul N_r M_bot
      have h1 : P₁.det / (P₁.c * p₀ + P₁.d) ^ 2 =
          (M_top.det / (M_top.c * φCell u v' (x u.succ) + M_top.d) ^ 2) *
            (N_l.det / (N_l.c * p₀ + N_l.d) ^ 2) := by
        rw [hdet1, hP₁_den_eq]; field_simp [hNl_den, hMt_den]
      have h2 : P₂.det / (P₂.c * p₀ + P₂.d) ^ 2 =
          (N_r.det / (N_r.c * φCell u' v (x u'.castSucc) + N_r.d) ^ 2) *
            (M_bot.det / (M_bot.c * p₀ + M_bot.d) ^ 2) := by
        rw [hdet2, hP₂_den_eq]; field_simp [hMb_den, hNr_den]
      rw [h1, h2]
      change (M_top.det / (M_top.c * φCell u v' (x u.succ) + M_top.d) ^ 2) *
          (N_l.det / (N_l.c * φCell u v (x u.succ) + N_l.d) ^ 2) =
        (N_r.det / (N_r.c * φCell u' v (x u'.castSucc) + N_r.d) ^ 2) *
          (M_bot.det / (M_bot.c * φCell u v (x u.succ) + M_bot.d) ^ 2)
      rw [hMt_der, hNl_der, hNr_der, hMb_der, hCh_eq_bot_top]
      have hd00 := (hderiv_ne u v h00).1 (x u.succ) hxu_mem_u
      have hd01 := (hderiv_ne u v' h01).1 (x u.succ) hxu_mem_u
      have hd10 := (hderiv_ne u' v h10).1 (x u'.castSucc) hxu_mem_u'
      have hCh_bot_pos : 0 < gCell u' v (x u'.castSucc) (y v.succ) /
          gCell u v (x u.succ) (y v.succ) :=
        div_pos
          (hc.trans_le (hg.2.2.2.2.2.2 u' v h10
            (x u'.castSucc, y v.succ) ⟨hxu_mem_u', hyv_mem_v⟩).1)
          (hc.trans_le (hg.2.2.2.2.2.2 u v h00
            (x u.succ, y v.succ) ⟨hxu_mem_u, hyv_mem_v⟩).1)
      field_simp [hd00, hd01, hd10, hCh_bot_pos.ne']
    exact moebius_act_eq_of_two_pts_and_deriv hpq hP₁_den hP₂_den hP₁_val hP₂_val hP₁_q hP₂_q
      hP_deriv
  let stepH : Fin l → ℕ → MoebiusCoeff := fun v m ↦
    if hm : m + 1 < k then
      let u : Fin k := ⟨m, by omega⟩
      let u' : Fin k := ⟨m + 1, hm⟩
      if hact : I u v = true ∧ I u' v = true then
        (Rh u u' v rfl hact.1 hact.2).inv
      else MoebiusCoeff.id
    else MoebiusCoeff.id
  let cumH : Fin l → ℕ → MoebiusCoeff := fun v m ↦
    Nat.rec MoebiusCoeff.id (fun j acc ↦ acc.mul (stepH v j)) m
  let H : Fin k → Fin l → MoebiusCoeff := fun u v ↦ cumH v u.val
  have hH_adj : ∀ (u u' : Fin k) (v : Fin l) (hu12 : u.val + 1 = u'.val)
      (h0 : I u v = true) (h1 : I u' v = true),
      H u' v = (H u v).mul (Rh u u' v hu12 h0 h1).inv := by
    intro u u' v hu12 h0 h1
    have hm : u.val + 1 < k := hu12 ▸ u'.isLt
    have hu'_eq : u' = ⟨u.val + 1, hm⟩ := Fin.ext hu12.symm
    subst hu'_eq
    dsimp only [H, cumH]
    congr 1
    dsimp only [stepH]
    simp only [hm, Fin.eta, h0, h1, and_self, ↓reduceDIte]
  have hH_psi_step : ∀ (u u' : Fin k) (v : Fin l), u.val + 1 = u'.val →
      I u v = true → I u' v = true →
      (∀ t ∈ Set.Icc (y v.castSucc) (y v.succ),
        (H u' v).act (ψCell u' v t) = (H u v).act (ψCell u v t)) ∧
      (H u' v).act (φCell u' v (x u'.castSucc)) = (H u v).act (φCell u v (x u.succ)) := by
    intro u u' v hu12 h0 h1
    rw [hH_adj u u' v hu12 h0 h1]
    obtain ⟨hM_t, _, hM_act, _, _⟩ := Classical.choose_spec (hex_Rh u u' v hu12 h0 h1)
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · rw [MoebiusCoeff.act_mul, ← (hM_t t ht).2.2, MoebiusCoeff.act_inv_left]
    · rw [MoebiusCoeff.act_mul, ← hM_act, MoebiusCoeff.act_inv_left]
  let stepV : ℕ → MoebiusCoeff := fun n ↦
    if hn : n + 1 < l then
      let v₁ : Fin l := ⟨n, by omega⟩
      let v₂ : Fin l := ⟨n + 1, hn⟩
      let u₀ : Fin k := max (rowMin I hI v₁) (rowMin I hI v₂)
      have hov : ∃ u : Fin k, I u v₁ = true ∧ I u v₂ = true := hconn rfl
      have hu₀_v₁ : I u₀ v₁ = true := by
        obtain ⟨u, hu1, hu2⟩ := hov
        exact (apply_eq_true_iff_rowMin_le_and_le_rowMax I hI u₀ v₁).mpr
          ⟨le_max_left _ _, max_le (rowMin_le_rowMax I hI v₁)
            (((apply_eq_true_iff_rowMin_le_and_le_rowMax I hI u v₂).mp hu2).1.trans
              ((apply_eq_true_iff_rowMin_le_and_le_rowMax I hI u v₁).mp hu1).2)⟩
      have hu₀_v₂ : I u₀ v₂ = true := by
        obtain ⟨u, hu1, hu2⟩ := hov
        exact (apply_eq_true_iff_rowMin_le_and_le_rowMax I hI u₀ v₂).mpr
          ⟨le_max_right _ _, max_le
            (((apply_eq_true_iff_rowMin_le_and_le_rowMax I hI u v₁).mp hu1).1.trans
              ((apply_eq_true_iff_rowMin_le_and_le_rowMax I hI u v₂).mp hu2).2)
            (rowMin_le_rowMax I hI v₂)⟩
      (H u₀ v₁).mul ((Rv u₀ v₁ v₂ rfl hu₀_v₁ hu₀_v₂).inv.mul (H u₀ v₂).inv)
    else MoebiusCoeff.id
  let cumV : ℕ → MoebiusCoeff := fun n ↦
    Nat.rec MoebiusCoeff.id (fun j acc ↦ acc.mul (stepV j)) n
  let G : Fin k → Fin l → MoebiusCoeff := fun u v ↦ (cumV v.val).mul (H u v)
  have hG_vert_comm : ∀ (u : Fin k) (v₁ v₂ : Fin l) (hv12 : v₁.val + 1 = v₂.val)
      (h1 : I u v₁ = true) (h2 : I u v₂ = true) (z : OnePoint ℝ),
      (G u v₂).act z = (G u v₁).act ((Rv u v₁ v₂ hv12 h1 h2).inv.act z) := by
    intro u v₁ v₂ hv12 h1 h2
    have hn : v₁.val + 1 < l := hv12 ▸ v₂.isLt
    have hv₂_eq : v₂ = ⟨v₁.val + 1, hn⟩ := Fin.ext hv12.symm
    subst hv₂_eq
    let u₀ : Fin k := max (rowMin I hI v₁) (rowMin I hI ⟨v₁.val + 1, hn⟩)
    have hu₀_le : u₀ ≤ u := max_le
      ((apply_eq_true_iff_rowMin_le_and_le_rowMax I hI u v₁).mp h1).1
      ((apply_eq_true_iff_rowMin_le_and_le_rowMax I hI u ⟨v₁.val + 1, hn⟩).mp h2).1
    have hind : ∀ (d : ℕ) (w : Fin k) (hd : u₀.val + d = w.val)
        (hw1 : I w v₁ = true) (hw2 : I w ⟨v₁.val + 1, hn⟩ = true) (z : OnePoint ℝ),
        (stepV v₁.val).act ((H w ⟨v₁.val + 1, hn⟩).act z) =
          (H w v₁).act ((Rv w v₁ ⟨v₁.val + 1, hn⟩ rfl hw1 hw2).inv.act z) := by
      intro d
      induction d with
      | zero =>
        intro w hd hw1 hw2 z
        have hw_eq : w = u₀ := Fin.ext (by omega)
        subst hw_eq
        dsimp only [stepV, u₀]
        simp only [hn, ↓reduceDIte, Fin.eta, MoebiusCoeff.act_mul, MoebiusCoeff.act_inv_left]
      | succ d ih =>
        intro w hd hw1 hw2 z
        let w_p : Fin k := ⟨u₀.val + d, by omega⟩
        have hwp_le_w : w_p ≤ w := Fin.le_def.mpr (by dsimp [w_p]; omega)
        have hu0_le_wp : u₀ ≤ w_p := Fin.le_def.mpr (by dsimp [w_p]; omega)
        have hu0_1 : I u₀ v₁ = true := hI.row_mem_of_le (le_max_left _ _) hu₀_le
          (apply_rowMin I hI v₁) h1
        have hu0_2 : I u₀ ⟨v₁.val + 1, hn⟩ = true := hI.row_mem_of_le (le_max_right _ _) hu₀_le
          (apply_rowMin I hI ⟨v₁.val + 1, hn⟩) h2
        have hwp1 : I w_p v₁ = true := hI.row_mem_of_le hu0_le_wp hwp_le_w hu0_1 hw1
        have hwp2 : I w_p ⟨v₁.val + 1, hn⟩ = true := hI.row_mem_of_le hu0_le_wp hwp_le_w hu0_2 hw2
        have hww : w_p.val + 1 = w.val := by dsimp [w_p]; omega
        rw [hH_adj w_p w ⟨v₁.val + 1, hn⟩ hww hwp2 hw2, MoebiusCoeff.act_mul,
          ih w_p rfl hwp1 hwp2, hH_adj w_p w v₁ hww hwp1 hw1, MoebiusCoeff.act_mul]
        congr 1
        have hp := hplaq w_p w v₁ ⟨v₁.val + 1, hn⟩ hww rfl hwp1 hw1 hwp2 hw2
          ((Rv w_p v₁ ⟨v₁.val + 1, hn⟩ rfl hwp1 hwp2).inv.act
            ((Rh w_p w ⟨v₁.val + 1, hn⟩ hww hwp2 hw2).inv.act z))
        simp only [MoebiusCoeff.act_mul, MoebiusCoeff.act_inv_right] at hp
        have hp2 := congrArg (Rh w_p w v₁ hww hwp1 hw1).inv.act
          (congrArg (Rv w v₁ ⟨v₁.val + 1, hn⟩ rfl hw1 hw2).inv.act hp)
        simpa only [MoebiusCoeff.act_inv_left] using hp2.symm
    intro z
    dsimp only [G, cumV]
    rw [MoebiusCoeff.act_mul, MoebiusCoeff.act_mul,
      hind (u.val - u₀.val) u (by have := Fin.le_def.mp hu₀_le; omega) h1 h2 z,
      MoebiusCoeff.act_mul]
  have hG_phi_indep : ∀ (u : Fin k) (v₁ v₂ : Fin l),
      I u v₁ = true → I u v₂ = true →
      ∀ s ∈ Set.Icc (x u.castSucc) (x u.succ),
        (G u v₁).act (φCell u v₁ s) = (G u v₂).act (φCell u v₂ s) := by
    intro u v₁ v₂ hv1 hv2 s hs
    have hstep_v : ∀ (d : ℕ) (va vb : Fin l), va.val + d = vb.val →
        I u va = true → I u vb = true →
        (G u va).act (φCell u va s) = (G u vb).act (φCell u vb s) := by
      intro d
      induction d with
      | zero =>
        intro va vb hd _ _
        have heq : va = vb := Fin.ext (by omega); rw [heq]
      | succ d ih =>
        intro va vb hd hva hvb
        let vm : Fin l := ⟨va.val + d, by omega⟩
        have hvm : I u vm = true := hI.col_mem_of_le
          (Fin.le_def.mpr (by dsimp [vm]; omega)) (Fin.le_def.mpr (by dsimp [vm]; omega)) hva hvb
        have h1 := ih va vm rfl hva hvm
        have hvv : vm.val + 1 = vb.val := by dsimp [vm]; omega
        obtain ⟨hN_s, _, _⟩ := Classical.choose_spec (hex_Rv u vm vb hvv hvm hvb)
        have h2 := hG_vert_comm u vm vb hvv hvm hvb (φCell u vb s)
        have hinv_s : (Rv u vm vb hvv hvm hvb).inv.act (φCell u vb s) = φCell u vm s := by
          rw [← (hN_s s hs).2.2.1, MoebiusCoeff.act_inv_left]
        rw [hinv_s] at h2
        exact h1.trans h2.symm
    rcases le_total v₁.val v₂.val with hle | hle
    · exact hstep_v (v₂.val - v₁.val) v₁ v₂ (by omega) hv1 hv2
    · exact (hstep_v (v₁.val - v₂.val) v₂ v₁ (by omega) hv2 hv1).symm
  have hG_psi_indep : ∀ (u₁ u₂ : Fin k) (v : Fin l),
      I u₁ v = true → I u₂ v = true →
      ∀ t ∈ Set.Icc (y v.castSucc) (y v.succ),
        (G u₁ v).act (ψCell u₁ v t) = (G u₂ v).act (ψCell u₂ v t) := by
    intro u₁ u₂ v hu1 hu2 t ht
    have hstep_u : ∀ (d : ℕ) (ua ub : Fin k), ua.val + d = ub.val →
        I ua v = true → I ub v = true →
        (G ua v).act (ψCell ua v t) = (G ub v).act (ψCell ub v t) := by
      intro d
      induction d with
      | zero =>
        intro ua ub hd _ _
        have heq : ua = ub := Fin.ext (by omega); rw [heq]
      | succ d ih =>
        intro ua ub hd hua hub
        let um : Fin k := ⟨ua.val + d, by omega⟩
        have hum : I um v = true := hI.row_mem_of_le
          (Fin.le_def.mpr (by dsimp [um]; omega)) (Fin.le_def.mpr (by dsimp [um]; omega)) hua hub
        have h1 := ih ua um rfl hua hum
        have huu : um.val + 1 = ub.val := by dsimp [um]; omega
        have h2 := (hH_psi_step um ub v huu hum hub).1 t ht
        dsimp only [G] at h1 ⊢
        rw [MoebiusCoeff.act_mul, MoebiusCoeff.act_mul] at h1
        rw [MoebiusCoeff.act_mul, MoebiusCoeff.act_mul, h2, ← h1]
    rcases le_total u₁.val u₂.val with hle | hle
    · exact hstep_u (u₂.val - u₁.val) u₁ u₂ (by omega) hu1 hu2
    · exact (hstep_u (u₁.val - u₂.val) u₂ u₁ (by omega) hu2 hu1).symm
  let F_x : Fin k → ℝ → OnePoint ℝ := fun u s ↦
    (G u (colMin I hI u)).act (φCell u (colMin I hI u) s)
  let F_y : Fin l → ℝ → OnePoint ℝ := fun v t ↦
    (G (rowMin I hI v) v).act (ψCell (rowMin I hI v) v t)
  have hFx_cont : ∀ u : Fin k, ContinuousOn (F_x u) (Set.Icc (x u.castSucc) (x u.succ)) :=
    fun u ↦ ((G u (colMin I hI u)).continuous_act.comp
      (OnePoint.continuous_coe.comp (hdiff u (colMin I hI u)).1.continuous)).continuousOn
  have hFy_cont : ∀ v : Fin l, ContinuousOn (F_y v) (Set.Icc (y v.castSucc) (y v.succ)) :=
    fun v ↦ ((G (rowMin I hI v) v).continuous_act.comp
      (OnePoint.continuous_coe.comp (hdiff (rowMin I hI v) v).2.2.1.continuous)).continuousOn
  have hFx_match : ∀ ⦃u₁ u₂ : Fin k⦄, u₁.val + 1 = u₂.val →
      F_x u₁ (x u₁.succ) = F_x u₂ (x u₂.castSucc) := by
    intro u₁ u₂ hu12
    obtain ⟨v, hv1, hv2⟩ := hcol_conn hu12
    dsimp only [F_x]
    rw [hG_phi_indep u₁ (colMin I hI u₁) v (apply_colMin I hI u₁) hv1 (x u₁.succ)
        ⟨(x.strictMono u₁.castSucc_lt_succ).le, le_rfl⟩,
      hG_phi_indep u₂ (colMin I hI u₂) v (apply_colMin I hI u₂) hv2 (x u₂.castSucc)
        ⟨le_rfl, (x.strictMono u₂.castSucc_lt_succ).le⟩]
    dsimp only [G]
    rw [MoebiusCoeff.act_mul, MoebiusCoeff.act_mul, (hH_psi_step u₁ u₂ v hu12 hv1 hv2).2]
  have hFy_match : ∀ ⦃v₁ v₂ : Fin l⦄, v₁.val + 1 = v₂.val →
      F_y v₁ (y v₁.succ) = F_y v₂ (y v₂.castSucc) := by
    intro v₁ v₂ hv12
    obtain ⟨u, hu1, hu2⟩ := hconn hv12
    dsimp only [F_y]
    rw [hG_psi_indep (rowMin I hI v₁) u v₁ (apply_rowMin I hI v₁) hu1 (y v₁.succ)
        ⟨(y.strictMono v₁.castSucc_lt_succ).le, le_rfl⟩,
      hG_psi_indep (rowMin I hI v₂) u v₂ (apply_rowMin I hI v₂) hu2 (y v₂.castSucc)
        ⟨le_rfl, (y.strictMono v₂.castSucc_lt_succ).le⟩]
    obtain ⟨_, _, hN_act⟩ := Classical.choose_spec (hex_Rv u v₁ v₂ hv12 hu1 hu2)
    have hcomm := hG_vert_comm u v₁ v₂ hv12 hu1 hu2 (ψCell u v₂ (y v₂.castSucc))
    have hinv_q : (Rv u v₁ v₂ hv12 hu1 hu2).inv.act (ψCell u v₂ (y v₂.castSucc)) =
        ψCell u v₁ (y v₁.succ) := by
      rw [← hN_act, MoebiusCoeff.act_inv_left]
    rw [hinv_q] at hcomm
    exact hcomm.symm
  obtain ⟨hφ_cont, hφ_on⟩ := continuousOn_glue_unitGrid x ∞ F_x hFx_cont hFx_match
  obtain ⟨hψ_cont, hψ_on⟩ := continuousOn_glue_unitGrid y ∞ F_y hFy_cont hFy_match
  let φ : ℝ → OnePoint ℝ := fun s ↦
    if hex : ∃ u : Fin k, s ∈ Set.Icc (x u.castSucc) (x u.succ) then
      F_x (Classical.choose hex) s
    else ∞
  let ψ : ℝ → OnePoint ℝ := fun t ↦
    if hex : ∃ v : Fin l, t ∈ Set.Icc (y v.castSucc) (y v.succ) then
      F_y (Classical.choose hex) t
    else ∞
  have hpole_fin_x : {s ∈ Set.Icc 0 1 | φ s = ∞}.Finite := by
    have hsub : {s ∈ Set.Icc 0 1 | φ s = ∞} ⊆
        ⋃ u : Fin k, {s ∈ Set.Icc (x u.castSucc) (x u.succ) | F_x u s = ∞} := by
      rintro s ⟨hs01, hφs⟩
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk_eq : k = 0 := Nat.eq_zero_of_not_pos hk0
        have h0k : (0 : Fin (k + 1)) = Fin.last k := Fin.ext (by simp [hk_eq])
        exact zero_ne_one (x.apply_zero.symm.trans (h0k ▸ x.apply_last))
      by_cases hs1 : s = 1
      · subst hs1
        let u_last : Fin k := ⟨k - 1, by omega⟩
        have hm : (1 : ℝ) ∈ Set.Icc (x u_last.castSucc) (x u_last.succ) :=
          ⟨(x.mem_Icc_zero_one _).2,
            by rw [show u_last.succ = Fin.last k from Fin.ext (by dsimp [u_last]; omega),
              x.apply_last]⟩
        exact Set.mem_iUnion.mpr ⟨u_last, hm, (hφ_on u_last 1 hm).symm.trans hφs⟩
      · have hs_lt1 : s < 1 := lt_of_le_of_ne hs01.2 hs1
        let u := x.rightCellIdx s hs01.1 hs_lt1
        have hm : s ∈ Set.Icc (x u.castSucc) (x u.succ) :=
          ⟨(x.mem_rightCellIdx hs01.1 hs_lt1).1, (x.mem_rightCellIdx hs01.1 hs_lt1).2.le⟩
        exact Set.mem_iUnion.mpr ⟨u, hm, (hφ_on u s hm).symm.trans hφs⟩
    refine (Set.finite_iUnion fun u ↦ ?_).subset hsub
    refine Set.Subsingleton.finite fun s₁ ⟨hs₁, hp₁⟩ s₂ ⟨hs₂, hp₂⟩ ↦ ?_
    have heq_act : F_x u s₁ = F_x u s₂ := hp₁.trans hp₂.symm
    have heq_φ : φCell u (colMin I hI u) s₁ = φCell u (colMin I hI u) s₂ :=
      OnePoint.coe_eq_coe.mp ((G u (colMin I hI u)).act_injective heq_act)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨c₀, hc₀, hd0⟩ := exists_deriv_eq_zero hlt
        (hdiff u (colMin I hI u)).1.continuous.continuousOn heq_φ
      exact (hderiv_ne u (colMin I hI u) (apply_colMin I hI u)).1 c₀
        ⟨hs₁.1.trans hc₀.1.le, hc₀.2.le.trans hs₂.2⟩ hd0
    · obtain ⟨c₀, hc₀, hd0⟩ := exists_deriv_eq_zero hlt
        (hdiff u (colMin I hI u)).1.continuous.continuousOn heq_φ.symm
      exact (hderiv_ne u (colMin I hI u) (apply_colMin I hI u)).1 c₀
        ⟨hs₂.1.trans hc₀.1.le, hc₀.2.le.trans hs₁.2⟩ hd0
  have hpole_fin_y : {t ∈ Set.Icc 0 1 | ψ t = ∞}.Finite := by
    have hsub : {t ∈ Set.Icc 0 1 | ψ t = ∞} ⊆
        ⋃ v : Fin l, {t ∈ Set.Icc (y v.castSucc) (y v.succ) | F_y v t = ∞} := by
      rintro t ⟨ht01, hψt⟩
      have hl_pos : 0 < l := by
        by_contra hl0
        have hl_eq : l = 0 := Nat.eq_zero_of_not_pos hl0
        have h0l : (0 : Fin (l + 1)) = Fin.last l := Fin.ext (by simp [hl_eq])
        exact zero_ne_one (y.apply_zero.symm.trans (h0l ▸ y.apply_last))
      by_cases ht1 : t = 1
      · subst ht1
        let v_last : Fin l := ⟨l - 1, by omega⟩
        have hm : (1 : ℝ) ∈ Set.Icc (y v_last.castSucc) (y v_last.succ) :=
          ⟨(y.mem_Icc_zero_one _).2,
            by rw [show v_last.succ = Fin.last l from Fin.ext (by dsimp [v_last]; omega),
              y.apply_last]⟩
        exact Set.mem_iUnion.mpr ⟨v_last, hm, (hψ_on v_last 1 hm).symm.trans hψt⟩
      · have ht_lt1 : t < 1 := lt_of_le_of_ne ht01.2 ht1
        let v := y.rightCellIdx t ht01.1 ht_lt1
        have hm : t ∈ Set.Icc (y v.castSucc) (y v.succ) :=
          ⟨(y.mem_rightCellIdx ht01.1 ht_lt1).1, (y.mem_rightCellIdx ht01.1 ht_lt1).2.le⟩
        exact Set.mem_iUnion.mpr ⟨v, hm, (hψ_on v t hm).symm.trans hψt⟩
    refine (Set.finite_iUnion fun v ↦ ?_).subset hsub
    refine Set.Subsingleton.finite fun t₁ ⟨ht₁, hp₁⟩ t₂ ⟨ht₂, hp₂⟩ ↦ ?_
    have heq_act : F_y v t₁ = F_y v t₂ := hp₁.trans hp₂.symm
    have heq_ψ : ψCell (rowMin I hI v) v t₁ = ψCell (rowMin I hI v) v t₂ :=
      OnePoint.coe_eq_coe.mp ((G (rowMin I hI v) v).act_injective heq_act)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨c₀, hc₀, hd0⟩ := exists_deriv_eq_zero hlt
        (hdiff (rowMin I hI v) v).2.2.1.continuous.continuousOn heq_ψ
      exact (hderiv_ne (rowMin I hI v) v (apply_rowMin I hI v)).2 c₀
        ⟨ht₁.1.trans hc₀.1.le, hc₀.2.le.trans ht₂.2⟩ hd0
    · obtain ⟨c₀, hc₀, hd0⟩ := exists_deriv_eq_zero hlt
        (hdiff (rowMin I hI v) v).2.2.1.continuous.continuousOn heq_ψ.symm
      exact (hderiv_ne (rowMin I hI v) v (apply_rowMin I hI v)).2 c₀
        ⟨ht₂.1.trans hc₀.1.le, hc₀.2.le.trans ht₁.2⟩ hd0
  refine ⟨φ, ψ, φCell, ψCell, G, hφ_cont, hψ_cont, hpole_fin_x, hpole_fin_y, hdiff, hans,
    fun u v hIuv ↦ ⟨fun s hs ↦ ?_, fun t ht ↦ ?_⟩⟩
  · exact (hφ_on u s hs).trans
      (hG_phi_indep u (colMin I hI u) v (apply_colMin I hI u) hIuv s hs)
  · exact (hψ_on v t ht).trans
      (hG_psi_indep (rowMin I hI v) u v (apply_rowMin I hI v) hIuv t ht)

end Papers.arxiv_2408_14446
end
