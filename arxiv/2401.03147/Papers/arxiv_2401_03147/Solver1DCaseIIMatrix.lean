module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Fu, Min Tang, "A fast offline/online
   forward solver for stationary transport equation with multiple inflow boundary conditions and
   varying coefficients", arXiv:2401.03147v1, https://arxiv.org/abs/2401.03147v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Papers.arxiv_2401_03147.Solver1DCaseII

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# 1D Case II Assembled Reduced $\Omega_C$ Block-Tridiagonal Matrix and Nonsingularity

Formalizes the assembled reduced block-tridiagonal linear system inside `\Omega_C` (`\label{3.26}`,
`main.tex:803–826`) from `arXiv:2401.03147v1` under standard Lean axioms:

1. **Sequential `Ω_C` Indexing**: bijection `omegaCEquiv` between `(p, o)` (`p : Fin (K + 1)`,
   `o : Fin (D.intervalLen p)`) and sequential block indices `Fin ((D.numPerturbedCells - 1) + 1)`,
   injective cell map `omegaCCell`, and vector packer `packOmegaCVec`.
2. **Assembled Block-Tridiagonal Reduced System**: diagonal blocks `omegaCDiag`,
   subdiagonal blocks `omegaCSub`, superdiagonal blocks `omegaCSup`, assembled matrix `omegaCMatrix`
   via `Matrix.blockTridiag`, and right-hand side `omegaCRhs`.
3. **Matrix Equivalence, Automatic Nonsingularity, and Unique Solvability**:
   - `omegaCMatrix_mulVec_eq_iff`: exact equivalence with `CaseIIDecomp1D.ReducedOmegaCConditions`.
   - `caseII_matrix_online_iff_isGlobalSolution` and `caseII_matrix_online_iff_of_physical`: exact
     equivalence between `(omegaCMatrix D *ᵥ packOmegaCVec α = omegaCRhs D psiL psiR ∧
     ExteriorPLUConditions)` and `G.IsGlobalSolution`.
   - `isUnit_omegaCMatrix_of_isUnit_global` and `isUnit_omegaCMatrix_of_physical`: automatic
     nonsingularity `IsUnit (omegaCMatrix D)` inherited from global + complement well-posedness.
   - `existsUnique_caseII_matrix_of_physical`: unique solvability on physical partitions.

## Main declarations

- `Papers.arxiv_2401_03147.CaseIIDecomp1D.intervalLen`, `CaseIIDecomp1D.numPerturbedCells`,
  `CaseIIDecomp1D.numPerturbedCells_pos`, `CaseIIDecomp1D.omegaCEquiv`,
  `CaseIIDecomp1D.omegaCCell`, `CaseIIDecomp1D.omegaCCell_omegaCEquiv`,
  `CaseIIDecomp1D.omegaCCell_injective`, `CaseIIDecomp1D.packOmegaCVec`.
- `Papers.arxiv_2401_03147.omegaCDiag`, `omegaCSub`, `omegaCSup`, `omegaCMatrix`, `omegaCRhs`,
  `omegaCMatrix_mulVec_eq_iff`.
- `Papers.arxiv_2401_03147.CaseIIDecomp1D.caseII_matrix_online_iff_isGlobalSolution`,
  `CaseIIDecomp1D.caseII_matrix_online_iff_of_physical`,
  `CaseIIDecomp1D.isUnit_omegaCMatrix_of_isUnit_global`,
  `CaseIIDecomp1D.isUnit_omegaCMatrix_of_physical`,
  `CaseIIDecomp1D.existsUnique_caseII_matrix_of_physical`.

## Source correspondence

- Section 3.2 (`\label{3.26}`, `main.tex:803–826`): `CaseIIDecomp1D.omegaCEquiv`,
  `CaseIIDecomp1D.omegaCCell`, `omegaCMatrix`, `omegaCRhs`, `omegaCMatrix_mulVec_eq_iff`,
  `CaseIIDecomp1D.isUnit_omegaCMatrix_of_isUnit_global`,
  `CaseIIDecomp1D.existsUnique_caseII_matrix_of_physical`.

## Formalization Notes

None (Remark 3.4 storage `\frac KM^2` at `main.tex:891` and index slips `main.tex:857–881` are
formalized in `Example1D.lean` and recorded in `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2401_03147

open scoped BigOperators Matrix
open PaperLib

section OmegaCMatrix

variable {M k K : ℕ} {Q : Quad1D M} {G : Partition1D M k Q}

namespace CaseIIDecomp1D

/-- Number of cells `cEnd p - cStart p + 1` in the `p`-th perturbed interval of `Ω_C`. -/
@[expose] def intervalLen (D : CaseIIDecomp1D G K) (p : Fin (K + 1)) : ℕ :=
  D.cEnd p - D.cStart p + 1

/-- Unfolding formula for `CaseIIDecomp1D.intervalLen`. -/
theorem intervalLen_def (D : CaseIIDecomp1D G K) (p : Fin (K + 1)) :
    D.intervalLen p = D.cEnd p - D.cStart p + 1 := rfl

/-- Total number `I_C = ∑ p, intervalLen p` of perturbed cells inside `Ω_C`. -/
@[expose] def numPerturbedCells (D : CaseIIDecomp1D G K) : ℕ :=
  ∑ p : Fin (K + 1), D.intervalLen p

/-- Unfolding formula for `CaseIIDecomp1D.numPerturbedCells`. -/
theorem numPerturbedCells_def (D : CaseIIDecomp1D G K) :
    D.numPerturbedCells = ∑ p : Fin (K + 1), D.intervalLen p := rfl

/-- Nonemptiness of `Ω_C`: `0 < D.numPerturbedCells`. -/
theorem numPerturbedCells_pos (D : CaseIIDecomp1D G K) : 0 < D.numPerturbedCells :=
  lt_of_lt_of_le (Nat.succ_pos _)
    (Finset.single_le_sum (fun p _ ↦ Nat.zero_le (D.intervalLen p)) (Finset.mem_univ 0))

/-- Bijection between `(p, o)` (`p : Fin (K + 1)`, `o : Fin (D.intervalLen p)`) and sequential
block indices `Fin ((D.numPerturbedCells - 1) + 1)` inside `Ω_C`. -/
@[expose] def omegaCEquiv (D : CaseIIDecomp1D G K) :
    (Σ p : Fin (K + 1), Fin (D.intervalLen p)) ≃ Fin ((D.numPerturbedCells - 1) + 1) :=
  finSigmaFinEquiv.trans (finCongr (Nat.sub_add_cancel D.numPerturbedCells_pos).symm)

private lemma cEnd_lt_cStart_of_lt (D : CaseIIDecomp1D G K) {a b : Fin (K + 1)} (hlt : a < b) :
    D.cEnd a + 1 < D.cStart b := by
  have hb0 : 0 < b.val := lt_of_le_of_lt (Nat.zero_le _) hlt
  let q : Fin K := ⟨b.val - 1, by omega⟩
  have hle : a ≤ q.castSucc :=
    Fin.le_def.mpr (by change a.val ≤ b.val - 1; exact Nat.le_sub_one_of_lt hlt)
  have hq : q.succ = b := Fin.ext (by simp [q]; omega)
  exact lt_of_le_of_lt (Nat.add_le_add_right (D.cEnd_mono hle) 1) (hq ▸ D.gap_gt_one q)

/-- Cell index in `Fin (k + 1)` associated with `Ω_C` block index `r`. -/
@[expose] def omegaCCell (D : CaseIIDecomp1D G K) (r : Fin ((D.numPerturbedCells - 1) + 1)) :
    Fin (k + 1) :=
  let po := D.omegaCEquiv.symm r
  ⟨D.cStart po.1 + po.2.val, by
    have h1 : D.cStart po.1 + po.2.val ≤ D.cEnd po.1 := by
      have ho := po.2.isLt; have hle := D.cStart_le_cEnd po.1
      dsimp only [intervalLen] at ho; omega
    exact Nat.lt_succ_of_le (h1.trans (D.cEnd_le po.1))⟩

/-- `omegaCCell` at `(p, o)` equals `cStart p + o`. -/
theorem omegaCCell_omegaCEquiv (D : CaseIIDecomp1D G K) (p : Fin (K + 1))
    (o : Fin (D.intervalLen p)) :
    (D.omegaCCell (D.omegaCEquiv ⟨p, o⟩)).val = D.cStart p + o.val := by
  dsimp only [omegaCCell]; rw [Equiv.symm_apply_apply]

/-- Injectivity of `omegaCCell` across sequential `Ω_C` block indices. -/
theorem omegaCCell_injective (D : CaseIIDecomp1D G K) : Function.Injective D.omegaCCell := by
  intro r₁ r₂ h
  rcases h1 : D.omegaCEquiv.symm r₁ with ⟨p₁, o₁⟩
  rcases h2 : D.omegaCEquiv.symm r₂ with ⟨p₂, o₂⟩
  have hv : D.cStart p₁ + o₁.val = D.cStart p₂ + o₂.val := by
    have hc := congrArg Fin.val h; dsimp only [omegaCCell] at hc; rw [h1, h2] at hc; exact hc
  have h1le : D.cStart p₁ + o₁.val ≤ D.cEnd p₁ := by
    have ho₁ := o₁.isLt; have hle₁ := D.cStart_le_cEnd p₁
    dsimp only [intervalLen] at ho₁; omega
  have h2le : D.cStart p₂ + o₂.val ≤ D.cEnd p₂ := by
    have ho₂ := o₂.isLt; have hle₂ := D.cStart_le_cEnd p₂
    dsimp only [intervalLen] at ho₂; omega
  have hp_eq : p₁ = p₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := D.cEnd_lt_cStart_of_lt hlt; omega
    · have := D.cEnd_lt_cStart_of_lt hgt; omega
  subst hp_eq
  have ho_eq : o₁ = o₂ := Fin.ext (by omega)
  subst ho_eq
  have heq : D.omegaCEquiv.symm r₁ = D.omegaCEquiv.symm r₂ := h1.trans h2.symm
  exact D.omegaCEquiv.symm.injective heq

private lemma omegaCEquiv_val (D : CaseIIDecomp1D G K) (p : Fin (K + 1))
    (o : Fin (D.intervalLen p)) :
    (D.omegaCEquiv ⟨p, o⟩ : ℕ) =
      (∑ i : Fin p.val, D.intervalLen (Fin.castLE p.isLt.le i)) + o.val := by
  change (finSigmaFinEquiv ⟨p, o⟩ : ℕ) = _
  rw [finSigmaFinEquiv_apply]

private lemma omegaCEquiv_zero (D : CaseIIDecomp1D G K) :
    D.omegaCEquiv ⟨0, ⟨0, Nat.succ_pos _⟩⟩ = 0 := by
  ext; rw [omegaCEquiv_val]; simp

private lemma omegaCEquiv_last (D : CaseIIDecomp1D G K) :
    D.omegaCEquiv ⟨Fin.last K, ⟨D.intervalLen (Fin.last K) - 1,
      Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩⟩ = Fin.last (D.numPerturbedCells - 1) := by
  ext; rw [omegaCEquiv_val]
  have hsum : ∑ i : Fin (Fin.last K).val, D.intervalLen (Fin.castLE (Fin.last K).isLt.le i) =
      ∑ i : Fin K, D.intervalLen i.castSucc := rfl
  have htot : D.numPerturbedCells =
      (∑ i : Fin K, D.intervalLen i.castSucc) + D.intervalLen (Fin.last K) :=
    Fin.sum_univ_castSucc D.intervalLen
  have hpos : 0 < D.intervalLen (Fin.last K) := Nat.succ_pos _
  rw [hsum, Fin.val_last]; dsimp only; omega

private lemma omegaCEquiv_succ_intra (D : CaseIIDecomp1D G K) (p : Fin (K + 1))
    (o : Fin (D.intervalLen p)) (ho : o.val + 1 < D.intervalLen p) :
    (D.omegaCEquiv ⟨p, ⟨o.val + 1, ho⟩⟩ : ℕ) = (D.omegaCEquiv ⟨p, o⟩ : ℕ) + 1 := by
  rw [omegaCEquiv_val, omegaCEquiv_val]; dsimp only; omega

private lemma omegaCEquiv_succ_gap (D : CaseIIDecomp1D G K) (q : Fin K)
    (o : Fin (D.intervalLen q.castSucc)) (ho : o.val + 1 = D.intervalLen q.castSucc) :
    (D.omegaCEquiv ⟨q.succ, ⟨0, Nat.succ_pos _⟩⟩ : ℕ) =
      (D.omegaCEquiv ⟨q.castSucc, o⟩ : ℕ) + 1 := by
  rw [omegaCEquiv_val, omegaCEquiv_val]; dsimp only; rw [add_zero]
  have hsucc :
      (∑ i : Fin q.succ.val, D.intervalLen (Fin.castLE q.succ.isLt.le i)) =
        (∑ i : Fin q.castSucc.val, D.intervalLen (Fin.castLE q.castSucc.isLt.le i)) +
          D.intervalLen q.castSucc := by
    let g : Fin (q.val + 1) → ℕ :=
      fun i ↦ D.intervalLen ⟨i.val, by have := i.isLt; have := q.isLt; omega⟩
    have hL : (∑ i : Fin q.succ.val, D.intervalLen (Fin.castLE q.succ.isLt.le i)) =
        ∑ i, g i := by
      refine Finset.sum_equiv (Fin.castOrderIso (Fin.val_succ q)).toEquiv (by simp) fun i _ ↦ ?_
      exact congrArg D.intervalLen (Fin.ext rfl)
    have hR : (∑ i : Fin q.castSucc.val, D.intervalLen (Fin.castLE q.castSucc.isLt.le i)) =
        ∑ i : Fin q.val, g i.castSucc :=
      Finset.sum_congr rfl fun i _ ↦ congrArg D.intervalLen (Fin.ext rfl)
    have hg : g (Fin.last q.val) = D.intervalLen q.castSucc :=
      congrArg D.intervalLen (Fin.ext rfl)
    rw [hL, hR, Fin.sum_univ_castSucc g, hg]
  rw [hsucc, add_assoc, ho]

private lemma omegaCEquiv_symm_zero (D : CaseIIDecomp1D G K) :
    D.omegaCEquiv.symm 0 = ⟨0, ⟨0, Nat.succ_pos _⟩⟩ := by
  rw [← omegaCEquiv_zero D, Equiv.symm_apply_apply]

private lemma omegaCEquiv_symm_last (D : CaseIIDecomp1D G K) :
    D.omegaCEquiv.symm (Fin.last (D.numPerturbedCells - 1)) =
      ⟨Fin.last K, ⟨D.intervalLen (Fin.last K) - 1,
        Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩⟩ := by
  rw [← omegaCEquiv_last D, Equiv.symm_apply_apply]

private lemma omegaCEquiv_symm_succ_of_intra (D : CaseIIDecomp1D G K)
    (j : Fin (D.numPerturbedCells - 1)) (p : Fin (K + 1)) (o : Fin (D.intervalLen p))
    (hcast : D.omegaCEquiv.symm j.castSucc = ⟨p, o⟩) (ho : o.val + 1 < D.intervalLen p) :
    D.omegaCEquiv.symm j.succ = ⟨p, ⟨o.val + 1, ho⟩⟩ := by
  refine D.omegaCEquiv.injective ?_; rw [Equiv.apply_symm_apply]; ext
  have hc := congrArg D.omegaCEquiv hcast; rw [Equiv.apply_symm_apply] at hc
  rw [omegaCEquiv_succ_intra D p o ho, ← hc]; rfl

private lemma omegaCEquiv_symm_succ_of_gap (D : CaseIIDecomp1D G K)
    (j : Fin (D.numPerturbedCells - 1)) (q : Fin K) (o : Fin (D.intervalLen q.castSucc))
    (hcast : D.omegaCEquiv.symm j.castSucc = ⟨q.castSucc, o⟩)
    (ho : o.val + 1 = D.intervalLen q.castSucc) :
    D.omegaCEquiv.symm j.succ = ⟨q.succ, ⟨0, Nat.succ_pos _⟩⟩ := by
  refine D.omegaCEquiv.injective ?_; rw [Equiv.apply_symm_apply]; ext
  have hc := congrArg D.omegaCEquiv hcast; rw [Equiv.apply_symm_apply] at hc
  rw [omegaCEquiv_succ_gap D q o ho, ← hc]; rfl

private lemma castSucc_fst_lt_last_of_end (D : CaseIIDecomp1D G K)
    (j : Fin (D.numPerturbedCells - 1))
    (ho : (D.omegaCEquiv.symm j.castSucc).2.val + 1 =
      D.intervalLen (D.omegaCEquiv.symm j.castSucc).1) :
    (D.omegaCEquiv.symm j.castSucc).1 < Fin.last K := by
  by_contra hnl
  have hp : (D.omegaCEquiv.symm j.castSucc).1 = Fin.last K :=
    le_antisymm (Fin.le_last _) (not_lt.mp hnl)
  have heq : D.omegaCEquiv.symm j.castSucc = ⟨Fin.last K,
      ⟨D.intervalLen (Fin.last K) - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩⟩ := by
    rcases hpo : D.omegaCEquiv.symm j.castSucc with ⟨p, o⟩
    rw [hpo] at hp ho; subst hp
    exact congrArg (Sigma.mk (Fin.last K)) (Fin.ext (by simp only at ho; dsimp only; omega))
  have hlast : j.castSucc = Fin.last (D.numPerturbedCells - 1) := by
    rw [← omegaCEquiv_last D, ← heq, Equiv.apply_symm_apply]
  exact Fin.castSucc_ne_last j hlast

private lemma omegaCEquiv_symm_succ_fst_pos_of_zero (D : CaseIIDecomp1D G K)
    (j : Fin (D.numPerturbedCells - 1)) (ho : (D.omegaCEquiv.symm j.succ).2.val = 0) :
    0 < (D.omegaCEquiv.symm j.succ).1.val := by
  rcases hcast : D.omegaCEquiv.symm j.castSucc with ⟨pL, oL⟩
  by_cases hlt : oL.val + 1 < D.intervalLen pL
  · rw [omegaCEquiv_symm_succ_of_intra D j pL oL hcast hlt] at ho; simp at ho
  · have heq : oL.val + 1 = D.intervalLen pL := by have := oL.isLt; omega
    have hltK := D.castSucc_fst_lt_last_of_end j (by rw [hcast]; exact heq)
    rw [hcast] at hltK
    let q : Fin K := ⟨pL.val, hltK⟩
    have hq : q.castSucc = pL := Fin.ext rfl
    have hsucc := omegaCEquiv_symm_succ_of_gap D j q (hq ▸ oL)
      (by rw [hcast]; refine Sigma.ext hq.symm ?_; cases hq; rfl) (by cases hq; exact heq)
    rw [hsucc]; exact Nat.succ_pos _

/-- Pack cell coefficient vectors `α : Fin (k + 1) → Fin (2 * M) → ℝ` onto the `Ω_C` block
vector `(Σ _ : Fin ((D.numPerturbedCells - 1) + 1), Fin (2 * M)) → ℝ`. -/
@[expose] def packOmegaCVec (D : CaseIIDecomp1D G K) (α : Fin (k + 1) → Fin (2 * M) → ℝ) :
    (Σ _ : Fin ((D.numPerturbedCells - 1) + 1), Fin (2 * M)) → ℝ :=
  fun ⟨r, m⟩ ↦ α (D.omegaCCell r) m

/-- Unfolding formula for `CaseIIDecomp1D.packOmegaCVec`. -/
theorem packOmegaCVec_def (D : CaseIIDecomp1D G K) (α : Fin (k + 1) → Fin (2 * M) → ℝ) :
    D.packOmegaCVec α = fun ⟨r, m⟩ ↦ α (D.omegaCCell r) m := rfl

@[simp, grind =]
theorem packOmegaCVec_apply (D : CaseIIDecomp1D G K) (α : Fin (k + 1) → Fin (2 * M) → ℝ)
    (r : Fin ((D.numPerturbedCells - 1) + 1)) (m : Fin (2 * M)) :
    D.packOmegaCVec α ⟨r, m⟩ = α (D.omegaCCell r) m := rfl

@[simp]
theorem packOmegaCVec_zero (D : CaseIIDecomp1D G K) :
    D.packOmegaCVec (0 : Fin (k + 1) → Fin (2 * M) → ℝ) = 0 := rfl

end CaseIIDecomp1D

private noncomputable def omegaCDiagTop (D : CaseIIDecomp1D G K)
    (r : Fin ((D.numPerturbedCells - 1) + 1)) : Matrix (Fin M) (Fin (2 * M)) ℝ :=
  let po := D.omegaCEquiv.symm r; let p := po.1; let o := po.2; let i := D.omegaCCell r
  if ho0 : o.val = 0 then
    if hp0 : p.val = 0 then
      if h0 : 0 < D.cStart 0 then
        (D.leftTransfer h0).WOutL (by
          have := D.cStart_le_cEnd 0; have := D.cEnd_le 0; omega) *
          (G.basis i).matrixAt (G.nodes i.castSucc)
      else G.leftBdyBlock
    else
      let q : Fin K := ⟨p.val - 1, by omega⟩
      have hgap := D.gap_gt_one q; have hcs := D.cStart_le_cEnd q.succ
      have hce := D.cEnd_le q.succ
      (D.gapTransfer q).WOutL (by omega) * (G.basis i).matrixAt (G.nodes i.castSucc)
  else (G.basis i).botMatrixAt (G.nodes i.castSucc)

private noncomputable def omegaCDiagBot (D : CaseIIDecomp1D G K)
    (r : Fin ((D.numPerturbedCells - 1) + 1)) : Matrix (Fin M) (Fin (2 * M)) ℝ :=
  let po := D.omegaCEquiv.symm r; let p := po.1; let o := po.2; let i := D.omegaCCell r
  if hoEnd : o.val + 1 = D.intervalLen p then
    if hpL : p = Fin.last K then
      if hk : D.cEnd (Fin.last K) < k then
        (D.rightTransfer hk).WOutR (by have := D.cStart_le_cEnd (Fin.last K); omega) *
          (G.basis i).matrixAt (G.nodes i.succ)
      else G.rightBdyBlock
    else
      have hlt : p < Fin.last K := lt_of_le_of_ne (Fin.le_last p) hpL
      let q : Fin K := ⟨p.val, Fin.lt_def.mp hlt⟩
      have hgap := D.gap_gt_one q; have hcs := D.cStart_le_cEnd q.succ
      have hce := D.cEnd_le q.succ
      (D.gapTransfer q).WOutR (by omega) * (G.basis i).matrixAt (G.nodes i.succ)
  else (G.basis i).topMatrixAt (G.nodes i.succ)

/-- Diagonal `(2 * M) × (2 * M)` block of the reduced `Ω_C` system `\eqref{3.26}` at block `r`. -/
noncomputable def omegaCDiag (D : CaseIIDecomp1D G K)
    (r : Fin ((D.numPerturbedCells - 1) + 1)) : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ :=
  Matrix.of fun m c ↦
    if hm : m.val < M then omegaCDiagTop D r ⟨m.val, hm⟩ c
    else omegaCDiagBot D r ⟨m.val - M, by omega⟩ c

private noncomputable def omegaCSubTop (D : CaseIIDecomp1D G K)
    (j : Fin (D.numPerturbedCells - 1)) : Matrix (Fin M) (Fin (2 * M)) ℝ :=
  let poR := D.omegaCEquiv.symm j.succ; let iL := D.omegaCCell j.castSucc
  if ho0 : poR.2.val = 0 then
    -((D.gapTransfer ⟨poR.1.val - 1, by
        have := D.omegaCEquiv_symm_succ_fst_pos_of_zero j ho0; have := poR.1.isLt; omega⟩).HOutL
      (by
        have := D.gap_gt_one ⟨poR.1.val - 1, by
          have := D.omegaCEquiv_symm_succ_fst_pos_of_zero j ho0; have := poR.1.isLt; omega⟩
        have := D.cStart_le_cEnd (⟨poR.1.val - 1, by
          have := D.omegaCEquiv_symm_succ_fst_pos_of_zero j ho0; have := poR.1.isLt; omega⟩ :
          Fin K).succ
        have := D.cEnd_le (⟨poR.1.val - 1, by
          have := D.omegaCEquiv_symm_succ_fst_pos_of_zero j ho0; have := poR.1.isLt; omega⟩ :
          Fin K).succ
        omega) * (G.basis iL).botMatrixAt (G.nodes iL.succ))
  else -(G.basis iL).botMatrixAt (G.nodes iL.succ)

/-- Subdiagonal `(2 * M) × (2 * M)` block of `\eqref{3.26}` (row `j.succ`, col `j.castSucc`). -/
noncomputable def omegaCSub (D : CaseIIDecomp1D G K)
    (j : Fin (D.numPerturbedCells - 1)) : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ :=
  Matrix.of fun m c ↦ if hm : m.val < M then omegaCSubTop D j ⟨m.val, hm⟩ c else 0

private noncomputable def omegaCSupBot (D : CaseIIDecomp1D G K)
    (j : Fin (D.numPerturbedCells - 1)) : Matrix (Fin M) (Fin (2 * M)) ℝ :=
  let poL := D.omegaCEquiv.symm j.castSucc; let iR := D.omegaCCell j.succ
  if hoEnd : poL.2.val + 1 = D.intervalLen poL.1 then
    -((D.gapTransfer ⟨poL.1.val, D.castSucc_fst_lt_last_of_end j hoEnd⟩).HOutR (by
        let q : Fin K := ⟨poL.1.val, D.castSucc_fst_lt_last_of_end j hoEnd⟩
        have := D.gap_gt_one q; have := D.cStart_le_cEnd q.succ; have := D.cEnd_le q.succ
        omega) * (G.basis iR).topMatrixAt (G.nodes iR.castSucc))
  else -(G.basis iR).topMatrixAt (G.nodes iR.castSucc)

/-- Superdiagonal `(2 * M) × (2 * M)` block of `\eqref{3.26}` (row `j.castSucc`, col `j.succ`). -/
noncomputable def omegaCSup (D : CaseIIDecomp1D G K)
    (j : Fin (D.numPerturbedCells - 1)) : Matrix (Fin (2 * M)) (Fin (2 * M)) ℝ :=
  Matrix.of fun m c ↦ if hm : m.val < M then 0 else omegaCSupBot D j ⟨m.val - M, by omega⟩ c

/-- Assembled block-tridiagonal reduced `Ω_C` matrix (`\eqref{3.26}`, `main.tex:805–826`) built via
`Matrix.blockTridiag`. -/
@[expose] noncomputable def omegaCMatrix (D : CaseIIDecomp1D G K) :
    Matrix (Σ _ : Fin ((D.numPerturbedCells - 1) + 1), Fin (2 * M))
      (Σ _ : Fin ((D.numPerturbedCells - 1) + 1), Fin (2 * M)) ℝ :=
  Matrix.blockTridiag (omegaCDiag D) (omegaCSub D) (omegaCSup D)

/-- Unfolding formula for `omegaCMatrix`. -/
theorem omegaCMatrix_def (D : CaseIIDecomp1D G K) :
    omegaCMatrix D = Matrix.blockTridiag (omegaCDiag D) (omegaCSub D) (omegaCSup D) := rfl

/-- Reduced right-hand side vector for the `Ω_C` system `\eqref{3.26}`. -/
@[expose] noncomputable def omegaCRhs (D : CaseIIDecomp1D G K) (psiL psiR : Fin M → ℝ) :
    (Σ _ : Fin ((D.numPerturbedCells - 1) + 1), Fin (2 * M)) → ℝ :=
  fun ⟨r, m⟩ ↦
    if hm : m.val < M then
      if r.val = 0 then
        if h0 : 0 < D.cStart 0 then
          ((D.leftTransfer h0).HOutL (by
            have := D.cStart_le_cEnd 0; have := D.cEnd_le 0; omega) *ᵥ psiL) ⟨m.val, hm⟩
        else psiL ⟨m.val, hm⟩
      else 0
    else
      if r = Fin.last (D.numPerturbedCells - 1) then
        if hk : D.cEnd (Fin.last K) < k then
          ((D.rightTransfer hk).HOutR (by
            have := D.cStart_le_cEnd (Fin.last K); omega) *ᵥ psiR) ⟨m.val - M, by omega⟩
        else psiR ⟨m.val - M, by omega⟩
      else 0

/-- Unfolding formula for `omegaCRhs`. -/
theorem omegaCRhs_def (D : CaseIIDecomp1D G K) (psiL psiR : Fin M → ℝ) :
    omegaCRhs D psiL psiR = fun ⟨r, m⟩ ↦
      if hm : m.val < M then
        if r.val = 0 then
          if h0 : 0 < D.cStart 0 then
            ((D.leftTransfer h0).HOutL (by
              have := D.cStart_le_cEnd 0; have := D.cEnd_le 0; omega) *ᵥ psiL) ⟨m.val, hm⟩
          else psiL ⟨m.val, hm⟩
        else 0
      else
        if r = Fin.last (D.numPerturbedCells - 1) then
          if hk : D.cEnd (Fin.last K) < k then
            ((D.rightTransfer hk).HOutR (by
              have := D.cStart_le_cEnd (Fin.last K); omega) *ᵥ psiR) ⟨m.val - M, by omega⟩
          else psiR ⟨m.val - M, by omega⟩
        else 0 := rfl

@[simp]
theorem omegaCRhs_zero (D : CaseIIDecomp1D G K) :
    omegaCRhs D (0 : Fin M → ℝ) (0 : Fin M → ℝ) = 0 := by
  ext ⟨r, m⟩; simp only [omegaCRhs, Pi.zero_apply]
  split_ifs <;> simp [Matrix.mulVec_zero]

private lemma omegaCDiag_mulVec_negIdx (D : CaseIIDecomp1D G K)
    (r : Fin ((D.numPerturbedCells - 1) + 1)) (x : Fin (2 * M) → ℝ) (row : Fin M) :
    (omegaCDiag D r *ᵥ x) (Quad1D.negIdx row) = (omegaCDiagTop D r *ᵥ x) row := by
  simp only [Matrix.mulVec, dotProduct, omegaCDiag, Matrix.of_apply, Quad1D.negIdx_val, row.isLt,
    ↓reduceDIte]

private lemma omegaCDiag_mulVec_posIdx (D : CaseIIDecomp1D G K)
    (r : Fin ((D.numPerturbedCells - 1) + 1)) (x : Fin (2 * M) → ℝ) (row : Fin M) :
    (omegaCDiag D r *ᵥ x) (Quad1D.posIdx row) = (omegaCDiagBot D r *ᵥ x) row := by
  have hnot : ¬ (M + row.val < M) := by omega
  simp only [Matrix.mulVec, dotProduct, omegaCDiag, Matrix.of_apply, Quad1D.posIdx_val, hnot,
    ↓reduceDIte, Nat.add_sub_cancel_left]

private lemma omegaCSub_mulVec_negIdx (D : CaseIIDecomp1D G K)
    (j : Fin (D.numPerturbedCells - 1)) (x : Fin (2 * M) → ℝ) (row : Fin M) :
    (omegaCSub D j *ᵥ x) (Quad1D.negIdx row) = (omegaCSubTop D j *ᵥ x) row := by
  simp only [Matrix.mulVec, dotProduct, omegaCSub, Matrix.of_apply, Quad1D.negIdx_val, row.isLt,
    ↓reduceDIte]

private lemma omegaCSub_mulVec_posIdx (D : CaseIIDecomp1D G K)
    (j : Fin (D.numPerturbedCells - 1)) (x : Fin (2 * M) → ℝ) (row : Fin M) :
    (omegaCSub D j *ᵥ x) (Quad1D.posIdx row) = 0 := by
  have hnot : ¬ (M + row.val < M) := by omega
  simp [Matrix.mulVec, dotProduct, omegaCSub, hnot]

private lemma omegaCSup_mulVec_negIdx (D : CaseIIDecomp1D G K)
    (j : Fin (D.numPerturbedCells - 1)) (x : Fin (2 * M) → ℝ) (row : Fin M) :
    (omegaCSup D j *ᵥ x) (Quad1D.negIdx row) = 0 := by
  simp [Matrix.mulVec, dotProduct, omegaCSup, row.isLt]

private lemma omegaCSup_mulVec_posIdx (D : CaseIIDecomp1D G K)
    (j : Fin (D.numPerturbedCells - 1)) (x : Fin (2 * M) → ℝ) (row : Fin M) :
    (omegaCSup D j *ᵥ x) (Quad1D.posIdx row) = (omegaCSupBot D j *ᵥ x) row := by
  have hnot : ¬ (M + row.val < M) := by omega
  simp only [Matrix.mulVec, dotProduct, omegaCSup, Matrix.of_apply, Quad1D.posIdx_val, hnot,
    ↓reduceDIte, Nat.add_sub_cancel_left]

private lemma blockTridiag_const_mulVec {n d : ℕ}
    (D : Fin (n + 1) → Matrix (Fin d) (Fin d) ℝ)
    (L U : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (v : (Σ _ : Fin (n + 1), Fin d) → ℝ) (r : Fin (n + 1)) (idx : Fin d) :
    (Matrix.blockTridiag D L U *ᵥ v) ⟨r, idx⟩ =
      (D r *ᵥ fun y ↦ v ⟨r, y⟩) idx +
        (if h0 : 0 < r.val then
          (L ⟨r.val - 1, by omega⟩ *ᵥ fun y ↦ v ⟨⟨r.val - 1, by omega⟩, y⟩) idx else 0) +
        (if hL : r.val < n then
          (U ⟨r.val, hL⟩ *ᵥ fun y ↦ v ⟨⟨r.val + 1, by omega⟩, y⟩) idx else 0) := by
  cases n with
  | zero =>
    obtain rfl : r = 0 := Fin.ext (by omega)
    rw [dite_eq_right_iff.mpr fun h ↦ absurd h (by simp),
      dite_eq_right_iff.mpr fun h ↦ absurd h (by simp), add_zero, add_zero]
    exact congrFun (Matrix.blockTridiag_mulVec_zero_blocks D L U v) idx
  | succ m =>
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨k, rfl⟩
    · have h0n : ¬ 0 < (0 : Fin (m + 2)).val := by simp
      have hL : (0 : Fin (m + 2)).val < m + 1 := Nat.succ_pos m
      simp only [h0n, hL, ↓reduceDIte, add_zero]
      exact Matrix.blockTridiag_mulVec_zero D L U v idx
    · rcases Fin.eq_castSucc_or_eq_last k with ⟨j', rfl⟩ | rfl
      · have h0 : 0 < j'.castSucc.succ.val := Nat.succ_pos _
        have hL : j'.castSucc.succ.val < m + 1 := by simp [j'.isLt]
        simp only [h0, hL, ↓reduceDIte]
        have hm := Matrix.blockTridiag_mulVec_castSucc_succ D L U v j' idx
        have hLidx : (⟨j'.castSucc.succ.val - 1, by omega⟩ : Fin (m + 1)) = j'.castSucc :=
          Fin.ext rfl
        have hLvec : (⟨j'.castSucc.succ.val - 1, by omega⟩ : Fin (m + 2)) =
            j'.castSucc.castSucc := Fin.ext rfl
        have hUidx : (⟨j'.castSucc.succ.val, hL⟩ : Fin (m + 1)) = j'.succ := Fin.ext rfl
        have hUvec : (⟨j'.castSucc.succ.val + 1, by omega⟩ : Fin (m + 2)) = j'.succ.succ :=
          Fin.ext rfl
        rw [hLidx, hLvec, hUidx, hUvec, hm]; ring
      · have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
        have h0 : 0 < (Fin.last (m + 1)).val := by simp
        have hLn : ¬ (Fin.last (m + 1)).val < m + 1 := by simp
        rw [hlast]
        simp only [h0, hLn, ↓reduceDIte, add_zero]
        have hm := Matrix.blockTridiag_mulVec_last D L U v idx
        have hLidx : (⟨(Fin.last (m + 1)).val - 1, by omega⟩ : Fin (m + 1)) = Fin.last m :=
          Fin.ext rfl
        have hLvec : (⟨(Fin.last (m + 1)).val - 1, by omega⟩ : Fin (m + 2)) =
            (Fin.last m).castSucc := Fin.ext rfl
        rw [hLidx, hLvec, hm]; ring

private lemma omegaCMatrix_mulVec_block_negIdx (D : CaseIIDecomp1D G K)
    (α : Fin (k + 1) → Fin (2 * M) → ℝ) (r : Fin ((D.numPerturbedCells - 1) + 1))
    (row : Fin M) :
    (omegaCMatrix D *ᵥ D.packOmegaCVec α) ⟨r, Quad1D.negIdx row⟩ =
      (omegaCDiagTop D r *ᵥ α (D.omegaCCell r)) row +
        if h0 : 0 < r.val then
          (omegaCSubTop D ⟨r.val - 1, by omega⟩ *ᵥ
            α (D.omegaCCell ⟨r.val - 1, by omega⟩)) row
        else 0 := by
  rw [omegaCMatrix_def, blockTridiag_const_mulVec]
  have h1 : (omegaCDiag D r *ᵥ fun y ↦ D.packOmegaCVec α ⟨r, y⟩) (Quad1D.negIdx row) =
      (omegaCDiagTop D r *ᵥ α (D.omegaCCell r)) row :=
    omegaCDiag_mulVec_negIdx D r (α (D.omegaCCell r)) row
  have h2 : (if h0 : 0 < r.val then
      (omegaCSub D ⟨r.val - 1, by omega⟩ *ᵥ fun y ↦
        D.packOmegaCVec α ⟨⟨r.val - 1, by omega⟩, y⟩) (Quad1D.negIdx row) else 0) =
      if h0 : 0 < r.val then
        (omegaCSubTop D ⟨r.val - 1, by omega⟩ *ᵥ
          α (D.omegaCCell ⟨r.val - 1, by omega⟩)) row else 0 := by
    split_ifs with h0
    · exact omegaCSub_mulVec_negIdx D ⟨r.val - 1, by omega⟩
        (α (D.omegaCCell ⟨r.val - 1, by omega⟩)) row
    · rfl
  have h3 : (if hL : r.val < D.numPerturbedCells - 1 then
      (omegaCSup D ⟨r.val, hL⟩ *ᵥ fun y ↦
        D.packOmegaCVec α ⟨⟨r.val + 1, by omega⟩, y⟩) (Quad1D.negIdx row) else 0) = 0 := by
    split_ifs with hL
    · exact omegaCSup_mulVec_negIdx D ⟨r.val, hL⟩
        (α (D.omegaCCell ⟨r.val + 1, by omega⟩)) row
    · rfl
  rw [h1, h2, h3, add_zero]

private lemma omegaCMatrix_mulVec_block_posIdx (D : CaseIIDecomp1D G K)
    (α : Fin (k + 1) → Fin (2 * M) → ℝ) (r : Fin ((D.numPerturbedCells - 1) + 1))
    (row : Fin M) :
    (omegaCMatrix D *ᵥ D.packOmegaCVec α) ⟨r, Quad1D.posIdx row⟩ =
      (omegaCDiagBot D r *ᵥ α (D.omegaCCell r)) row +
        if hL : r.val < D.numPerturbedCells - 1 then
          (omegaCSupBot D ⟨r.val, hL⟩ *ᵥ
            α (D.omegaCCell ⟨r.val + 1, by omega⟩)) row
        else 0 := by
  rw [omegaCMatrix_def, blockTridiag_const_mulVec]
  have h1 : (omegaCDiag D r *ᵥ fun y ↦ D.packOmegaCVec α ⟨r, y⟩) (Quad1D.posIdx row) =
      (omegaCDiagBot D r *ᵥ α (D.omegaCCell r)) row :=
    omegaCDiag_mulVec_posIdx D r (α (D.omegaCCell r)) row
  have h2 : (if h0 : 0 < r.val then
      (omegaCSub D ⟨r.val - 1, by omega⟩ *ᵥ fun y ↦
        D.packOmegaCVec α ⟨⟨r.val - 1, by omega⟩, y⟩) (Quad1D.posIdx row) else 0) = 0 := by
    split_ifs with h0
    · exact omegaCSub_mulVec_posIdx D ⟨r.val - 1, by omega⟩
        (α (D.omegaCCell ⟨r.val - 1, by omega⟩)) row
    · rfl
  have h3 : (if hL : r.val < D.numPerturbedCells - 1 then
      (omegaCSup D ⟨r.val, hL⟩ *ᵥ fun y ↦
        D.packOmegaCVec α ⟨⟨r.val + 1, by omega⟩, y⟩) (Quad1D.posIdx row) else 0) =
      if hL : r.val < D.numPerturbedCells - 1 then
        (omegaCSupBot D ⟨r.val, hL⟩ *ᵥ
          α (D.omegaCCell ⟨r.val + 1, by omega⟩)) row else 0 := by
    split_ifs with hL
    · exact omegaCSup_mulVec_posIdx D ⟨r.val, hL⟩
        (α (D.omegaCCell ⟨r.val + 1, by omega⟩)) row
    · rfl
  rw [h1, h2, h3, add_zero]

private lemma omegaCCell_succ_of_gap (D : CaseIIDecomp1D G K) (q : Fin K) :
    let oLast : Fin (D.intervalLen q.castSucc) :=
      ⟨D.intervalLen q.castSucc - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩
    let rL := D.omegaCEquiv ⟨q.castSucc, oLast⟩
    ∃ hlt : rL.val < D.numPerturbedCells - 1,
      D.omegaCEquiv.symm rL = ⟨q.castSucc, oLast⟩ ∧
      D.omegaCEquiv.symm ⟨rL.val + 1, by omega⟩ = ⟨q.succ, ⟨0, Nat.succ_pos _⟩⟩ := by
  intro oLast rL
  have hsymm : D.omegaCEquiv.symm rL = ⟨q.castSucc, oLast⟩ := D.omegaCEquiv.symm_apply_apply _
  have hval : rL.val + 1 = (D.omegaCEquiv ⟨q.succ, ⟨0, Nat.succ_pos _⟩⟩ : ℕ) :=
    (CaseIIDecomp1D.omegaCEquiv_succ_gap D q oLast
      (by dsimp only [oLast]; exact Nat.sub_add_cancel (Nat.succ_pos _))).symm
  have hlt : rL.val < D.numPerturbedCells - 1 := by
    have h1 := (D.omegaCEquiv ⟨q.succ, ⟨0, Nat.succ_pos _⟩⟩).isLt; omega
  have hsucc : D.omegaCEquiv ⟨q.succ, ⟨0, Nat.succ_pos _⟩⟩ =
      ⟨rL.val + 1, Nat.succ_lt_succ hlt⟩ := Fin.ext hval.symm
  exact ⟨hlt, hsymm, by rw [← hsucc, Equiv.symm_apply_apply]⟩

private lemma omegaCCell_eq_cStart_cEnd (D : CaseIIDecomp1D G K)
    {r : Fin ((D.numPerturbedCells - 1) + 1)} {p : Fin (K + 1)} {o : Fin (D.intervalLen p)}
    (h : D.omegaCEquiv.symm r = ⟨p, o⟩) :
    (o.val = 0 → (D.omegaCCell r).val = D.cStart p) ∧
    (o.val + 1 = D.intervalLen p → (D.omegaCCell r).val = D.cEnd p) := by
  have hc : (D.omegaCCell r).val = D.cStart p + o.val := by
    change D.cStart (D.omegaCEquiv.symm r).1 + (D.omegaCEquiv.symm r).2.val = _; rw [h]
  have hle := D.cStart_le_cEnd p
  exact ⟨fun h0 ↦ by omega, fun hend ↦ by dsimp [CaseIIDecomp1D.intervalLen] at hend; omega⟩

private lemma omegaCEquiv_symm_castSucc_of_zero (D : CaseIIDecomp1D G K)
    (j : Fin (D.numPerturbedCells - 1))
    (ho : (D.omegaCEquiv.symm j.succ).2.val = 0) :
    have hp := D.omegaCEquiv_symm_succ_fst_pos_of_zero j ho
    let q : Fin K := ⟨(D.omegaCEquiv.symm j.succ).1.val - 1,
      by have := (D.omegaCEquiv.symm j.succ).1.isLt; omega⟩
    D.omegaCEquiv.symm j.succ = ⟨q.succ, ⟨0, Nat.succ_pos _⟩⟩ ∧
      D.omegaCEquiv.symm j.castSucc =
        ⟨q.castSucc, ⟨D.intervalLen q.castSucc - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩⟩ := by
  intro hp q
  have hr : D.omegaCEquiv.symm j.succ = ⟨q.succ, ⟨0, Nat.succ_pos _⟩⟩ := by
    have h1 : (D.omegaCEquiv.symm j.succ).1 = q.succ := Fin.ext (by simp [q]; omega)
    refine Sigma.ext h1 ((Fin.heq_ext_iff (congrArg D.intervalLen h1)).mpr ?_)
    exact ho
  let oLast : Fin (D.intervalLen q.castSucc) :=
    ⟨D.intervalLen q.castSucc - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩
  have hgap := CaseIIDecomp1D.omegaCEquiv_succ_gap D q oLast
    (by dsimp only [oLast]; exact Nat.sub_add_cancel (Nat.succ_pos _))
  have hEq : D.omegaCEquiv ⟨q.succ, ⟨0, Nat.succ_pos _⟩⟩ = j.succ := by
    rw [← hr, Equiv.apply_symm_apply]
  have hval : (D.omegaCEquiv ⟨q.castSucc, oLast⟩ : ℕ) = j.castSucc.val := by
    have := congrArg Fin.val hEq
    simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢
    omega
  exact ⟨hr, D.omegaCEquiv.symm_apply_eq.mpr (Fin.ext hval.symm)⟩

private lemma omegaCEquiv_symm_castSucc_of_pos (D : CaseIIDecomp1D G K)
    (j : Fin (D.numPerturbedCells - 1))
    (ho : (D.omegaCEquiv.symm j.succ).2.val ≠ 0) :
    let p := (D.omegaCEquiv.symm j.succ).1
    let o := (D.omegaCEquiv.symm j.succ).2
    let o' : Fin (D.intervalLen p) := ⟨o.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) o.isLt⟩
    (o'.val + 1 < D.intervalLen p ∧
      D.omegaCEquiv.symm j.castSucc = ⟨p, o'⟩) ∧
      (D.omegaCCell j.castSucc).val + 1 = (D.omegaCCell j.succ).val ∧
      D.cStart p ≤ (D.omegaCCell j.castSucc).val ∧
      (D.omegaCCell j.castSucc).val < D.cEnd p := by
  intro p o o'
  have ho_lt : o.val < D.intervalLen p := o.isLt
  have ho_pos : 0 < o.val := Nat.pos_of_ne_zero ho
  have hlt : o'.val + 1 < D.intervalLen p := by dsimp only [o']; omega
  have hintra := CaseIIDecomp1D.omegaCEquiv_succ_intra D p o' hlt
  have hpo_eq : (⟨p, ⟨o'.val + 1, hlt⟩⟩ : Σ q, Fin (D.intervalLen q)) =
      D.omegaCEquiv.symm j.succ := by
    refine Sigma.ext rfl ((Fin.heq_ext_iff rfl).mpr ?_)
    dsimp only [o', o]; omega
  have hEq : D.omegaCEquiv ⟨p, ⟨o'.val + 1, hlt⟩⟩ = j.succ := by
    rw [hpo_eq]; exact D.omegaCEquiv.apply_symm_apply j.succ
  have hcast_eq : D.omegaCEquiv.symm j.castSucc = ⟨p, o'⟩ := by
    refine D.omegaCEquiv.symm_apply_eq.mpr (Fin.ext ?_)
    have := congrArg Fin.val hEq
    simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢; omega
  have hcL : (D.omegaCCell j.castSucc).val = D.cStart p + o'.val := by
    change D.cStart (D.omegaCEquiv.symm j.castSucc).1 + (D.omegaCEquiv.symm j.castSucc).2.val = _
    rw [hcast_eq]
  have hcR : (D.omegaCCell j.succ).val = D.cStart p + o.val := rfl
  have hle := D.cStart_le_cEnd p
  have hend : o'.val + 1 < D.cEnd p - D.cStart p + 1 := hlt
  exact ⟨⟨hlt, hcast_eq⟩, by dsimp only [o'] at hcL; omega, by omega,
    by rw [hcL]; dsimp only [o'] at hend ⊢; omega⟩

private lemma omegaC_negIdx_zero_iff (D : CaseIIDecomp1D G K)
    (psiL psiR : Fin M → ℝ) (α : Fin (k + 1) → Fin (2 * M) → ℝ) :
    (∀ row : Fin M,
      (omegaCMatrix D *ᵥ D.packOmegaCVec α) ⟨0, Quad1D.negIdx row⟩ =
        omegaCRhs D psiL psiR ⟨0, Quad1D.negIdx row⟩) ↔
      D.LeftOmegaCCondition psiL α := by
  have hsymm := CaseIIDecomp1D.omegaCEquiv_symm_zero D
  have ho0 : (D.omegaCEquiv.symm 0).2.val = 0 := by rw [hsymm]
  have hp0 : (D.omegaCEquiv.symm 0).1.val = 0 := by rw [hsymm]; rfl
  have hc0 : (D.omegaCCell 0).val = D.cStart 0 := (omegaCCell_eq_cStart_cEnd D hsymm).1 rfl
  have hL0 : ∀ row : Fin M,
      (omegaCMatrix D *ᵥ D.packOmegaCVec α) ⟨0, Quad1D.negIdx row⟩ =
        (omegaCDiagTop D 0 *ᵥ α (D.omegaCCell 0)) row := fun row ↦ by
    rw [omegaCMatrix_mulVec_block_negIdx, dite_eq_right_iff.mpr fun h ↦ absurd h (by simp),
      add_zero]
  have hDiag : ∀ row : Fin M, (omegaCDiagTop D 0 *ᵥ α (D.omegaCCell 0)) row =
      if h0 : 0 < D.cStart 0 then
        (((D.leftTransfer h0).WOutL (by have := D.cStart_le_cEnd 0; have := D.cEnd_le 0; omega) *
          (G.basis ⟨D.cStart 0, by have := D.cStart_le_cEnd 0; have := D.cEnd_le 0; omega⟩).matrixAt
            (G.nodes ⟨D.cStart 0, by have := D.cStart_le_cEnd 0; have := D.cEnd_le 0; omega⟩)) *ᵥ
          α ⟨D.cStart 0, by have := D.cStart_le_cEnd 0; have := D.cEnd_le 0; omega⟩) row
      else (G.leftBdyBlock *ᵥ α 0) row := fun row ↦ by
    dsimp only [omegaCDiagTop]
    rw [dite_eq_left_iff.mpr fun h ↦ absurd ho0 h, dite_eq_left_iff.mpr fun h ↦ absurd hp0 h]
    split_ifs with hcs
    · have hi : D.omegaCCell 0 = ⟨D.cStart 0, by
          have := D.cStart_le_cEnd 0; have := D.cEnd_le 0; omega⟩ := Fin.ext hc0
      rw [hi]; rfl
    · rw [show D.omegaCCell 0 = 0 from Fin.ext (hc0.trans (Nat.eq_zero_of_not_pos hcs))]
  have hRhs : ∀ row : Fin M, omegaCRhs D psiL psiR ⟨0, Quad1D.negIdx row⟩ =
      if h0 : 0 < D.cStart 0 then
        ((D.leftTransfer h0).HOutL (by have := D.cStart_le_cEnd 0; have := D.cEnd_le 0; omega) *ᵥ
          psiL) row
      else psiL row := fun row ↦ by
    have hm : (Quad1D.negIdx row).val < M := by rw [Quad1D.negIdx_val]; exact row.isLt
    dsimp only [omegaCRhs]
    simp only [hm, ↓reduceDIte, Fin.val_zero, ↓reduceIte]
    by_cases hcs : 0 < D.cStart 0 <;>
      simp only [hcs, ↓reduceDIte, Quad1D.negIdx_val, Fin.eta]
  simp_rw [hL0, hDiag, hRhs, CaseIIDecomp1D.leftOmegaCCondition_def]
  by_cases hcs : 0 < D.cStart 0
  · simp only [hcs, ↓reduceDIte]; exact funext_iff.symm
  · simp only [hcs, ↓reduceDIte]; exact funext_iff.symm

private lemma omegaC_posIdx_last_iff (D : CaseIIDecomp1D G K)
    (psiL psiR : Fin M → ℝ) (α : Fin (k + 1) → Fin (2 * M) → ℝ) :
    (∀ row : Fin M,
      (omegaCMatrix D *ᵥ D.packOmegaCVec α)
        ⟨Fin.last (D.numPerturbedCells - 1), Quad1D.posIdx row⟩ =
        omegaCRhs D psiL psiR
          ⟨Fin.last (D.numPerturbedCells - 1), Quad1D.posIdx row⟩) ↔
      D.RightOmegaCCondition psiR α := by
  have hsymm := CaseIIDecomp1D.omegaCEquiv_symm_last D
  have hEnd : (D.omegaCEquiv.symm (Fin.last (D.numPerturbedCells - 1))).2.val + 1 =
      D.intervalLen (D.omegaCEquiv.symm (Fin.last (D.numPerturbedCells - 1))).1 := by
    rw [hsymm]; exact Nat.sub_add_cancel (Nat.succ_pos _)
  have hpLast : (D.omegaCEquiv.symm (Fin.last (D.numPerturbedCells - 1))).1 = Fin.last K := by
    rw [hsymm]
  have hcLast : (D.omegaCCell (Fin.last (D.numPerturbedCells - 1))).val =
      D.cEnd (Fin.last K) := (omegaCCell_eq_cStart_cEnd D hsymm).2 (by
    dsimp only; exact Nat.sub_add_cancel (Nat.succ_pos _))
  have hRLast : ∀ row : Fin M,
      (omegaCMatrix D *ᵥ D.packOmegaCVec α)
        ⟨Fin.last (D.numPerturbedCells - 1), Quad1D.posIdx row⟩ =
        (omegaCDiagBot D (Fin.last (D.numPerturbedCells - 1)) *ᵥ
          α (D.omegaCCell (Fin.last (D.numPerturbedCells - 1)))) row := fun row ↦ by
    rw [omegaCMatrix_mulVec_block_posIdx, dite_eq_right_iff.mpr fun h ↦ absurd h (by simp),
      add_zero]
  have hDiag : ∀ row : Fin M,
      (omegaCDiagBot D (Fin.last (D.numPerturbedCells - 1)) *ᵥ
        α (D.omegaCCell (Fin.last (D.numPerturbedCells - 1)))) row =
      if hk : D.cEnd (Fin.last K) < k then
        (((D.rightTransfer hk).WOutR (by have := D.cStart_le_cEnd (Fin.last K); omega) *
          (G.basis ⟨D.cEnd (Fin.last K), by omega⟩).matrixAt
            (G.nodes ⟨D.cEnd (Fin.last K) + 1, by omega⟩)) *ᵥ
          α ⟨D.cEnd (Fin.last K), by omega⟩) row
      else (G.rightBdyBlock *ᵥ α (Fin.last k)) row := fun row ↦ by
    dsimp only [omegaCDiagBot]
    rw [dite_eq_left_iff.mpr fun h ↦ absurd hEnd h, dite_eq_left_iff.mpr fun h ↦ absurd hpLast h]
    split_ifs with hk
    · have hi : D.omegaCCell (Fin.last (D.numPerturbedCells - 1)) =
          ⟨D.cEnd (Fin.last K), by have := D.cStart_le_cEnd (Fin.last K); omega⟩ := Fin.ext hcLast
      rw [hi]; rfl
    · have hcEq : D.cEnd (Fin.last K) = k := le_antisymm D.cEnd_last_le (not_lt.mp hk)
      rw [show D.omegaCCell (Fin.last (D.numPerturbedCells - 1)) = Fin.last k from
        Fin.ext (by simp [hcLast, hcEq])]
  have hRhs : ∀ row : Fin M,
      omegaCRhs D psiL psiR ⟨Fin.last (D.numPerturbedCells - 1), Quad1D.posIdx row⟩ =
      if hk : D.cEnd (Fin.last K) < k then
        ((D.rightTransfer hk).HOutR (by have := D.cStart_le_cEnd (Fin.last K); omega) *ᵥ psiR) row
      else psiR row := fun row ↦ by
    have hnotM : ¬ (Quad1D.posIdx row).val < M := by rw [Quad1D.posIdx_val]; omega
    dsimp only [omegaCRhs]
    simp only [hnotM, ↓reduceDIte, ↓reduceIte]
    by_cases hk : D.cEnd (Fin.last K) < k <;>
      simp only [hk, ↓reduceDIte, Quad1D.posIdx_val, Nat.add_sub_cancel_left, Fin.eta]
  simp_rw [hRLast, hDiag, hRhs, CaseIIDecomp1D.rightOmegaCCondition_def]
  by_cases hk : D.cEnd (Fin.last K) < k
  · simp only [hk, ↓reduceDIte]; exact funext_iff.symm
  · simp only [hk, ↓reduceDIte]; exact funext_iff.symm

private lemma omegaC_negIdx_succ_eq_zero_iff (D : CaseIIDecomp1D G K)
    (α : Fin (k + 1) → Fin (2 * M) → ℝ) (j : Fin (D.numPerturbedCells - 1)) :
    (∀ row : Fin M,
      (omegaCMatrix D *ᵥ D.packOmegaCVec α) ⟨j.succ, Quad1D.negIdx row⟩ = 0) ↔
      let poR := D.omegaCEquiv.symm j.succ
      if ho0 : poR.2.val = 0 then
        let q : Fin K := ⟨poR.1.val - 1, by
          have := D.omegaCEquiv_symm_succ_fst_pos_of_zero j ho0
          have := poR.1.isLt; omega⟩
        let aL := D.cEnd q.castSucc
        let aR := D.cStart q.succ
        have hgap := D.gap_gt_one q; have hcs := D.cStart_le_cEnd q.succ
        have hce := D.cEnd_le q.succ
        ((D.gapTransfer q).WOutL (by omega) *
          (G.basis ⟨aR, by omega⟩).matrixAt (G.nodes ⟨aR, by omega⟩)) *ᵥ α ⟨aR, by omega⟩ =
          (D.gapTransfer q).HOutL (by omega) *ᵥ
            ((G.basis ⟨aL, by omega⟩).botMatrixAt (G.nodes ⟨aL + 1, by omega⟩) *ᵥ
              α ⟨aL, by omega⟩)
      else
        (G.basis (D.omegaCCell j.castSucc)).botMatrixAt
            (G.nodes (D.omegaCCell j.castSucc).succ) *ᵥ α (D.omegaCCell j.castSucc) =
          (G.basis (D.omegaCCell j.succ)).botMatrixAt
            (G.nodes (D.omegaCCell j.succ).castSucc) *ᵥ α (D.omegaCCell j.succ) := by
  have hj0 : 0 < j.succ.val := Nat.succ_pos j.val
  have hpred : (⟨j.succ.val - 1, by omega⟩ : Fin (D.numPerturbedCells - 1)) = j := Fin.ext rfl
  have hcast : (⟨j.succ.val - 1, by omega⟩ : Fin ((D.numPerturbedCells - 1) + 1)) =
      j.castSucc := Fin.ext rfl
  have hLHS : ∀ row : Fin M,
      (omegaCMatrix D *ᵥ D.packOmegaCVec α) ⟨j.succ, Quad1D.negIdx row⟩ =
        (omegaCDiagTop D j.succ *ᵥ α (D.omegaCCell j.succ) +
          omegaCSubTop D j *ᵥ α (D.omegaCCell j.castSucc)) row := fun row ↦ by
    rw [omegaCMatrix_mulVec_block_negIdx]
    simp only [hj0, ↓reduceDIte, hpred, hcast]; rfl
  simp_rw [hLHS]
  by_cases ho0 : (D.omegaCEquiv.symm j.succ).2.val = 0
  · obtain ⟨hr, hc⟩ := omegaCEquiv_symm_castSucc_of_zero D j ho0
    have hp := D.omegaCEquiv_symm_succ_fst_pos_of_zero j ho0
    have hltK := (D.omegaCEquiv.symm j.succ).1.isLt
    let q : Fin K := ⟨(D.omegaCEquiv.symm j.succ).1.val - 1, by omega⟩
    have hq_pos : (D.omegaCEquiv.symm j.succ).1.val ≠ 0 := by omega
    have hgap := D.gap_gt_one q; have hcs := D.cStart_le_cEnd q.succ
    have hce := D.cEnd_le q.succ
    have haR : (D.omegaCCell j.succ).val = D.cStart q.succ := (omegaCCell_eq_cStart_cEnd D hr).1 rfl
    have haL : (D.omegaCCell j.castSucc).val = D.cEnd q.castSucc :=
      (omegaCCell_eq_cStart_cEnd D hc).2 (by
        dsimp only; exact Nat.sub_add_cancel (Nat.succ_pos _))
    simp only [ho0, ↓reduceDIte]
    have hD : omegaCDiagTop D j.succ *ᵥ α (D.omegaCCell j.succ) =
        ((D.gapTransfer q).WOutL (by omega) *
          (G.basis ⟨D.cStart q.succ, by omega⟩).matrixAt
            (G.nodes ⟨D.cStart q.succ, by omega⟩)) *ᵥ α ⟨D.cStart q.succ, by omega⟩ := by
      dsimp only [omegaCDiagTop]
      simp only [ho0, hq_pos, ↓reduceDIte]
      have hi : D.omegaCCell j.succ = ⟨D.cStart q.succ, by omega⟩ := Fin.ext haR
      rw [hi]; rfl
    have hS : omegaCSubTop D j *ᵥ α (D.omegaCCell j.castSucc) =
        -((D.gapTransfer q).HOutL (by omega) *ᵥ
          ((G.basis ⟨D.cEnd q.castSucc, by omega⟩).botMatrixAt
            (G.nodes ⟨D.cEnd q.castSucc + 1, by omega⟩) *ᵥ
            α ⟨D.cEnd q.castSucc, by omega⟩)) := by
      dsimp only [omegaCSubTop]
      simp only [ho0, ↓reduceDIte]
      rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec]
      have hi : D.omegaCCell j.castSucc = ⟨D.cEnd q.castSucc, by omega⟩ := Fin.ext haL
      rw [hi]; rfl
    rw [hD, hS]; simp only [Pi.add_apply, Pi.neg_apply, add_neg_eq_zero]; exact funext_iff.symm
  · simp only [ho0, ↓reduceDIte]
    have hD : omegaCDiagTop D j.succ =
        (G.basis (D.omegaCCell j.succ)).botMatrixAt (G.nodes (D.omegaCCell j.succ).castSucc) := by
      dsimp only [omegaCDiagTop]; simp only [ho0, ↓reduceDIte]
    have hS : omegaCSubTop D j =
        -(G.basis (D.omegaCCell j.castSucc)).botMatrixAt
          (G.nodes (D.omegaCCell j.castSucc).succ) := by
      dsimp only [omegaCSubTop]; simp only [ho0, ↓reduceDIte]
    rw [hD, hS, Matrix.neg_mulVec]
    simp only [Pi.add_apply, Pi.neg_apply, add_neg_eq_zero]
    exact funext_iff.symm.trans eq_comm

private lemma omegaC_posIdx_castSucc_eq_zero_iff (D : CaseIIDecomp1D G K)
    (α : Fin (k + 1) → Fin (2 * M) → ℝ) (j : Fin (D.numPerturbedCells - 1)) :
    (∀ row : Fin M,
      (omegaCMatrix D *ᵥ D.packOmegaCVec α) ⟨j.castSucc, Quad1D.posIdx row⟩ = 0) ↔
      let poL := D.omegaCEquiv.symm j.castSucc
      if hoEnd : poL.2.val + 1 = D.intervalLen poL.1 then
        let q : Fin K := ⟨poL.1.val, D.castSucc_fst_lt_last_of_end j hoEnd⟩
        let aL := D.cEnd q.castSucc
        let aR := D.cStart q.succ
        have hgap := D.gap_gt_one q; have hcs := D.cStart_le_cEnd q.succ
        have hce := D.cEnd_le q.succ
        ((D.gapTransfer q).WOutR (by omega) *
          (G.basis ⟨aL, by omega⟩).matrixAt (G.nodes ⟨aL + 1, by omega⟩)) *ᵥ α ⟨aL, by omega⟩ =
          (D.gapTransfer q).HOutR (by omega) *ᵥ
            ((G.basis ⟨aR, by omega⟩).topMatrixAt (G.nodes ⟨aR, by omega⟩) *ᵥ
              α ⟨aR, by omega⟩)
      else
        (G.basis (D.omegaCCell j.castSucc)).topMatrixAt
            (G.nodes (D.omegaCCell j.castSucc).succ) *ᵥ α (D.omegaCCell j.castSucc) =
          (G.basis (D.omegaCCell j.succ)).topMatrixAt
            (G.nodes (D.omegaCCell j.succ).castSucc) *ᵥ α (D.omegaCCell j.succ) := by
  have hjL : j.castSucc.val < D.numPerturbedCells - 1 := j.isLt
  have hpred : (⟨j.castSucc.val, hjL⟩ : Fin (D.numPerturbedCells - 1)) = j := Fin.ext rfl
  have hsucc : (⟨j.castSucc.val + 1, by omega⟩ : Fin ((D.numPerturbedCells - 1) + 1)) =
      j.succ := Fin.ext rfl
  have hLHS : ∀ row : Fin M,
      (omegaCMatrix D *ᵥ D.packOmegaCVec α) ⟨j.castSucc, Quad1D.posIdx row⟩ =
        (omegaCDiagBot D j.castSucc *ᵥ α (D.omegaCCell j.castSucc) +
          omegaCSupBot D j *ᵥ α (D.omegaCCell j.succ)) row := fun row ↦ by
    rw [omegaCMatrix_mulVec_block_posIdx]
    simp only [hjL, ↓reduceDIte, hpred, hsucc]; rfl
  simp_rw [hLHS]
  by_cases hoEnd : (D.omegaCEquiv.symm j.castSucc).2.val + 1 =
      D.intervalLen (D.omegaCEquiv.symm j.castSucc).1
  · have hlt := D.castSucc_fst_lt_last_of_end j hoEnd
    let q : Fin K := ⟨(D.omegaCEquiv.symm j.castSucc).1.val, hlt⟩
    have hpL_ne : (D.omegaCEquiv.symm j.castSucc).1 ≠ Fin.last K := hlt.ne
    have hq_eq : (D.omegaCEquiv.symm j.castSucc).1 = q.castSucc := Fin.ext rfl
    let oL_cast : Fin (D.intervalLen q.castSucc) := ⟨(D.omegaCEquiv.symm j.castSucc).2.val, by
      rw [← hq_eq]; exact (D.omegaCEquiv.symm j.castSucc).2.isLt⟩
    have hpo : D.omegaCEquiv.symm j.castSucc = ⟨q.castSucc, oL_cast⟩ :=
      Sigma.ext hq_eq ((Fin.heq_ext_iff (congrArg D.intervalLen hq_eq)).mpr rfl)
    have hsucc_eq := CaseIIDecomp1D.omegaCEquiv_symm_succ_of_gap D j q oL_cast hpo
      (by simpa [oL_cast, hq_eq] using hoEnd)
    have haL : (D.omegaCCell j.castSucc).val = D.cEnd q.castSucc :=
      (omegaCCell_eq_cStart_cEnd D hpo).2 (by simpa [oL_cast, hq_eq] using hoEnd)
    have haR : (D.omegaCCell j.succ).val = D.cStart q.succ :=
      (omegaCCell_eq_cStart_cEnd D hsucc_eq).1 rfl
    have hgap := D.gap_gt_one q; have hcs := D.cStart_le_cEnd q.succ
    have hce := D.cEnd_le q.succ
    simp only [hoEnd, ↓reduceDIte]
    have hD : omegaCDiagBot D j.castSucc *ᵥ α (D.omegaCCell j.castSucc) =
        ((D.gapTransfer q).WOutR (by omega) *
          (G.basis ⟨D.cEnd q.castSucc, by omega⟩).matrixAt
            (G.nodes ⟨D.cEnd q.castSucc + 1, by omega⟩)) *ᵥ α ⟨D.cEnd q.castSucc, by omega⟩ := by
      dsimp only [omegaCDiagBot]
      simp only [hoEnd, hpL_ne, ↓reduceDIte]
      have hi : D.omegaCCell j.castSucc = ⟨D.cEnd q.castSucc, by omega⟩ := Fin.ext haL
      rw [hi]; rfl
    have hS : omegaCSupBot D j *ᵥ α (D.omegaCCell j.succ) =
        -((D.gapTransfer q).HOutR (by omega) *ᵥ
          ((G.basis ⟨D.cStart q.succ, by omega⟩).topMatrixAt
            (G.nodes ⟨D.cStart q.succ, by omega⟩) *ᵥ α ⟨D.cStart q.succ, by omega⟩)) := by
      dsimp only [omegaCSupBot]
      simp only [hoEnd, ↓reduceDIte]
      rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec]
      have hi : D.omegaCCell j.succ = ⟨D.cStart q.succ, by omega⟩ := Fin.ext haR
      rw [hi]; rfl
    rw [hD, hS]; simp only [Pi.add_apply, Pi.neg_apply, add_neg_eq_zero]; exact funext_iff.symm
  · simp only [hoEnd, ↓reduceDIte]
    have hD : omegaCDiagBot D j.castSucc =
        (G.basis (D.omegaCCell j.castSucc)).topMatrixAt
          (G.nodes (D.omegaCCell j.castSucc).succ) := by
      dsimp only [omegaCDiagBot]; simp only [hoEnd, ↓reduceDIte]
    have hS : omegaCSupBot D j =
        -(G.basis (D.omegaCCell j.succ)).topMatrixAt
          (G.nodes (D.omegaCCell j.succ).castSucc) := by
      dsimp only [omegaCSupBot]; simp only [hoEnd, ↓reduceDIte]
    rw [hD, hS, Matrix.neg_mulVec]
    simp only [Pi.add_apply, Pi.neg_apply, add_neg_eq_zero]; exact funext_iff.symm

/-- **Exact Matrix-Form Equivalence for `\eqref{3.26}` (`main.tex:805–826`)**: the assembled
block-tridiagonal reduced `Ω_C` linear system `omegaCMatrix D *ᵥ D.packOmegaCVec α =
omegaCRhs D psiL psiR` is equivalent to `D.ReducedOmegaCConditions psiL psiR α`. -/
theorem omegaCMatrix_mulVec_eq_iff (D : CaseIIDecomp1D G K)
    (psiL psiR : Fin M → ℝ) (α : Fin (k + 1) → Fin (2 * M) → ℝ) :
    omegaCMatrix D *ᵥ D.packOmegaCVec α = omegaCRhs D psiL psiR ↔
      D.ReducedOmegaCConditions psiL psiR α := by
  have hrhs_neg : ∀ j : Fin (D.numPerturbedCells - 1), ∀ row : Fin M,
      omegaCRhs D psiL psiR ⟨j.succ, Quad1D.negIdx row⟩ = 0 := fun j row ↦ by
    simp [omegaCRhs, Quad1D.negIdx_val, row.isLt]
  have hrhs_pos : ∀ j : Fin (D.numPerturbedCells - 1), ∀ row : Fin M,
      omegaCRhs D psiL psiR ⟨j.castSucc, Quad1D.posIdx row⟩ = 0 := fun j row ↦ by
    have hnot : ¬ (M + row.val < M) := by omega
    simp [omegaCRhs, Quad1D.posIdx_val, hnot, Fin.castSucc_ne_last j]
  have hsplit : omegaCMatrix D *ᵥ D.packOmegaCVec α = omegaCRhs D psiL psiR ↔
      (∀ row : Fin M, (omegaCMatrix D *ᵥ D.packOmegaCVec α) ⟨0, Quad1D.negIdx row⟩ =
        omegaCRhs D psiL psiR ⟨0, Quad1D.negIdx row⟩) ∧
      (∀ row : Fin M, (omegaCMatrix D *ᵥ D.packOmegaCVec α)
          ⟨Fin.last (D.numPerturbedCells - 1), Quad1D.posIdx row⟩ =
        omegaCRhs D psiL psiR ⟨Fin.last (D.numPerturbedCells - 1), Quad1D.posIdx row⟩) ∧
      (∀ j : Fin (D.numPerturbedCells - 1), ∀ row : Fin M,
        (omegaCMatrix D *ᵥ D.packOmegaCVec α) ⟨j.succ, Quad1D.negIdx row⟩ = 0) ∧
      (∀ j : Fin (D.numPerturbedCells - 1), ∀ row : Fin M,
        (omegaCMatrix D *ᵥ D.packOmegaCVec α) ⟨j.castSucc, Quad1D.posIdx row⟩ = 0) := by
    constructor
    · intro h
      refine ⟨fun row ↦ congrFun h _, fun row ↦ congrFun h _,
        fun j row ↦ (congrFun h _).trans (hrhs_neg j row),
        fun j row ↦ (congrFun h _).trans (hrhs_pos j row)⟩
    · rintro ⟨h0, hLast, hNeg, hPos⟩
      ext ⟨r, idx⟩
      by_cases hlt : idx.val < M
      · rw [← Quad1D.negIdx_of_lt hlt]
        rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
        · exact h0 _
        · exact (hNeg j _).trans (hrhs_neg j _).symm
      · rw [← Quad1D.posIdx_of_not_lt hlt]
        rcases Fin.eq_castSucc_or_eq_last r with ⟨j, rfl⟩ | rfl
        · exact (hPos j _).trans (hrhs_pos j _).symm
        · exact hLast _
  rw [hsplit, omegaC_negIdx_zero_iff, omegaC_posIdx_last_iff, D.reducedOmegaCConditions_def]
  constructor
  · rintro ⟨hL, hR, hNeg, hPos⟩
    refine ⟨hL, fun p jc hcs hce ↦ ?_, fun q ↦ ?_, hR⟩
    · let o : Fin (D.intervalLen p) := ⟨jc.val - D.cStart p, by
        dsimp [CaseIIDecomp1D.intervalLen]; omega⟩
      let r := D.omegaCEquiv ⟨p, o⟩
      have ho_lt : o.val + 1 < D.intervalLen p := by
        dsimp [o, CaseIIDecomp1D.intervalLen]; omega
      have hsucc_lt : r.val + 1 < D.numPerturbedCells := by
        have h1 : (D.omegaCEquiv ⟨p, ⟨o.val + 1, ho_lt⟩⟩ : ℕ) = r.val + 1 :=
          CaseIIDecomp1D.omegaCEquiv_succ_intra D p o ho_lt
        have h2 := (D.omegaCEquiv ⟨p, ⟨o.val + 1, ho_lt⟩⟩).isLt
        omega
      let j : Fin (D.numPerturbedCells - 1) := ⟨r.val, by have := D.numPerturbedCells_pos; omega⟩
      have hjc : j.castSucc = r := Fin.ext rfl
      have hpoL : D.omegaCEquiv.symm j.castSucc = ⟨p, o⟩ := by
        rw [hjc]; exact D.omegaCEquiv.symm_apply_apply _
      have hoL_end : ¬ ((D.omegaCEquiv.symm j.castSucc).2.val + 1 =
          D.intervalLen (D.omegaCEquiv.symm j.castSucc).1) := by rw [hpoL]; exact ho_lt.ne
      have hpoR := CaseIIDecomp1D.omegaCEquiv_symm_succ_of_intra D j p o hpoL ho_lt
      have hoR_pos : (D.omegaCEquiv.symm j.succ).2.val ≠ 0 := by rw [hpoR]; simp
      have htop_eq := (omegaC_posIdx_castSucc_eq_zero_iff D α j).mp (hPos j)
      simp only [hoL_end, ↓reduceDIte] at htop_eq
      have hbot_eq := (omegaC_negIdx_succ_eq_zero_iff D α j).mp (hNeg j)
      simp only [hoR_pos, ↓reduceDIte] at hbot_eq
      have hicL : D.omegaCCell j.castSucc = jc.castSucc := by
        ext; change D.cStart (D.omegaCEquiv.symm j.castSucc).1 +
          (D.omegaCEquiv.symm j.castSucc).2.val = jc.val
        rw [hpoL]; simp [o]; omega
      have hicR : D.omegaCCell j.succ = jc.succ := by
        ext; change D.cStart (D.omegaCEquiv.symm j.succ).1 +
          (D.omegaCEquiv.symm j.succ).2.val = jc.val + 1
        rw [hpoR]; simp [o]; omega
      rw [hicL, hicR] at htop_eq hbot_eq
      exact (CellBasis1D.matrixAt_mulVec_eq_iff _ _ _ _ _ _).mpr ⟨htop_eq, hbot_eq⟩
    · obtain ⟨hlt, hsymmL, hsymmR⟩ := omegaCCell_succ_of_gap D q
      let oLast : Fin (D.intervalLen q.castSucc) :=
        ⟨D.intervalLen q.castSucc - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩
      let j : Fin (D.numPerturbedCells - 1) := ⟨(D.omegaCEquiv ⟨q.castSucc, oLast⟩).val, hlt⟩
      have hjc : j.castSucc = D.omegaCEquiv ⟨q.castSucc, oLast⟩ := Fin.ext rfl
      have hjs : j.succ = ⟨(D.omegaCEquiv ⟨q.castSucc, oLast⟩).val + 1,
        Nat.succ_lt_succ hlt⟩ := Fin.ext rfl
      have hpos := (omegaC_posIdx_castSucc_eq_zero_iff D α j).mp (hPos j)
      have hoEnd : (D.omegaCEquiv.symm j.castSucc).2.val + 1 =
          D.intervalLen (D.omegaCEquiv.symm j.castSucc).1 := by
        rw [hjc, hsymmL]; exact Nat.sub_add_cancel (Nat.succ_pos _)
      simp only [hoEnd, ↓reduceDIte] at hpos
      have hneg := (omegaC_negIdx_succ_eq_zero_iff D α j).mp (hNeg j)
      have ho0 : (D.omegaCEquiv.symm j.succ).2.val = 0 := by rw [hjs, hsymmR]
      simp only [ho0, ↓reduceDIte] at hneg
      have hq1 : (⟨(D.omegaCEquiv.symm j.castSucc).1.val,
          D.castSucc_fst_lt_last_of_end j hoEnd⟩ : Fin K) = q :=
        Fin.ext (by change (D.omegaCEquiv.symm j.castSucc).1.val = q.val; rw [hjc, hsymmL]; rfl)
      have hq2 : (⟨(D.omegaCEquiv.symm j.succ).1.val - 1, by
          have := D.omegaCEquiv_symm_succ_fst_pos_of_zero j ho0
          have := (D.omegaCEquiv.symm j.succ).1.isLt; omega⟩ : Fin K) = q :=
        Fin.ext (by change (D.omegaCEquiv.symm j.succ).1.val - 1 = q.val; rw [hjs, hsymmR]; simp)
      have gapBoth : ∀ (q₁ q₂ : Fin K) (hq1' : q₁ = q) (hq2' : q₂ = q)
          (h1 : ((D.gapTransfer q₁).WOutR (by
              have := D.gap_gt_one q₁; have := D.cStart_le_cEnd q₁.succ
              have := D.cEnd_le q₁.succ; omega) *
            (G.basis ⟨D.cEnd q₁.castSucc, by
              have := D.gap_gt_one q₁; have := D.cStart_le_cEnd q₁.succ
              have := D.cEnd_le q₁.succ; omega⟩).matrixAt
              (G.nodes ⟨D.cEnd q₁.castSucc + 1, by
                have := D.gap_gt_one q₁; have := D.cStart_le_cEnd q₁.succ
                have := D.cEnd_le q₁.succ; omega⟩)) *ᵥ α ⟨D.cEnd q₁.castSucc, by
              have := D.gap_gt_one q₁; have := D.cStart_le_cEnd q₁.succ
              have := D.cEnd_le q₁.succ; omega⟩ =
            (D.gapTransfer q₁).HOutR (by
              have := D.gap_gt_one q₁; have := D.cStart_le_cEnd q₁.succ
              have := D.cEnd_le q₁.succ; omega) *ᵥ
              ((G.basis ⟨D.cStart q₁.succ, by
                have := D.gap_gt_one q₁; have := D.cStart_le_cEnd q₁.succ
                have := D.cEnd_le q₁.succ; omega⟩).topMatrixAt
                (G.nodes ⟨D.cStart q₁.succ, by
                  have := D.gap_gt_one q₁; have := D.cStart_le_cEnd q₁.succ
                  have := D.cEnd_le q₁.succ; omega⟩) *ᵥ α ⟨D.cStart q₁.succ, by
                have := D.gap_gt_one q₁; have := D.cStart_le_cEnd q₁.succ
                have := D.cEnd_le q₁.succ; omega⟩))
          (h2 : ((D.gapTransfer q₂).WOutL (by
              have := D.gap_gt_one q₂; have := D.cStart_le_cEnd q₂.succ
              have := D.cEnd_le q₂.succ; omega) *
            (G.basis ⟨D.cStart q₂.succ, by
              have := D.gap_gt_one q₂; have := D.cStart_le_cEnd q₂.succ
              have := D.cEnd_le q₂.succ; omega⟩).matrixAt
              (G.nodes ⟨D.cStart q₂.succ, by
                have := D.gap_gt_one q₂; have := D.cStart_le_cEnd q₂.succ
                have := D.cEnd_le q₂.succ; omega⟩)) *ᵥ α ⟨D.cStart q₂.succ, by
              have := D.gap_gt_one q₂; have := D.cStart_le_cEnd q₂.succ
              have := D.cEnd_le q₂.succ; omega⟩ =
            (D.gapTransfer q₂).HOutL (by
              have := D.gap_gt_one q₂; have := D.cStart_le_cEnd q₂.succ
              have := D.cEnd_le q₂.succ; omega) *ᵥ
              ((G.basis ⟨D.cEnd q₂.castSucc, by
                have := D.gap_gt_one q₂; have := D.cStart_le_cEnd q₂.succ
                have := D.cEnd_le q₂.succ; omega⟩).botMatrixAt
                (G.nodes ⟨D.cEnd q₂.castSucc + 1, by
                  have := D.gap_gt_one q₂; have := D.cStart_le_cEnd q₂.succ
                  have := D.cEnd_le q₂.succ; omega⟩) *ᵥ α ⟨D.cEnd q₂.castSucc, by
                have := D.gap_gt_one q₂; have := D.cStart_le_cEnd q₂.succ
                have := D.cEnd_le q₂.succ; omega⟩)),
          D.GapOmegaCCondition q α := by
        rintro q₁ q₂ rfl rfl h1 h2; exact ⟨h1, h2⟩
      exact gapBoth _ _ hq1 hq2 hpos hneg
  · rintro ⟨hL, hInt, hGaps, hR⟩
    refine ⟨hL, hR, fun j ↦ (omegaC_negIdx_succ_eq_zero_iff D α j).mpr ?_,
      fun j ↦ (omegaC_posIdx_castSucc_eq_zero_iff D α j).mpr ?_⟩
    · by_cases ho0 : (D.omegaCEquiv.symm j.succ).2.val = 0
      · simp only [ho0, ↓reduceDIte]
        exact (hGaps ⟨(D.omegaCEquiv.symm j.succ).1.val - 1, by
          have := D.omegaCEquiv_symm_succ_fst_pos_of_zero j ho0
          have := (D.omegaCEquiv.symm j.succ).1.isLt; omega⟩).2
      · simp only [ho0, ↓reduceDIte]
        obtain ⟨_, hstep, hcs, hce⟩ := omegaCEquiv_symm_castSucc_of_pos D j ho0
        let jc : Fin k := ⟨(D.omegaCCell j.castSucc).val, by
          have := D.cEnd_le (D.omegaCEquiv.symm j.succ).1; omega⟩
        have hjc : jc.castSucc = D.omegaCCell j.castSucc := Fin.ext rfl
        have hjs : jc.succ = D.omegaCCell j.succ := Fin.ext hstep
        have hcont := ((CellBasis1D.matrixAt_mulVec_eq_iff _ _ _ _ _ _).mp
          (hInt (D.omegaCEquiv.symm j.succ).1 jc hcs hce)).2
        rw [hjc, hjs] at hcont; exact hcont
    · by_cases hoEnd : (D.omegaCEquiv.symm j.castSucc).2.val + 1 =
          D.intervalLen (D.omegaCEquiv.symm j.castSucc).1
      · simp only [hoEnd, ↓reduceDIte]
        exact (hGaps ⟨(D.omegaCEquiv.symm j.castSucc).1.val,
          D.castSucc_fst_lt_last_of_end j hoEnd⟩).1
      · simp only [hoEnd, ↓reduceDIte]
        rcases hpoL : D.omegaCEquiv.symm j.castSucc with ⟨pL, oL⟩
        have ho_lt : oL.val + 1 < D.intervalLen pL := by
          have := oL.isLt; rw [hpoL] at hoEnd; dsimp only at hoEnd; omega
        have hpoR := CaseIIDecomp1D.omegaCEquiv_symm_succ_of_intra D j pL oL hpoL ho_lt
        have hcL : (D.omegaCCell j.castSucc).val = D.cStart pL + oL.val := by
          change D.cStart (D.omegaCEquiv.symm j.castSucc).1 +
            (D.omegaCEquiv.symm j.castSucc).2.val = _; rw [hpoL]
        have hcR : (D.omegaCCell j.succ).val = D.cStart pL + (oL.val + 1) := by
          change D.cStart (D.omegaCEquiv.symm j.succ).1 +
            (D.omegaCEquiv.symm j.succ).2.val = _; rw [hpoR]
        have hcs : D.cStart pL ≤ (D.omegaCCell j.castSucc).val := by omega
        have hce : (D.omegaCCell j.castSucc).val < D.cEnd pL := by
          dsimp [CaseIIDecomp1D.intervalLen] at ho_lt; omega
        let jc : Fin k := ⟨(D.omegaCCell j.castSucc).val, by
          have := D.cEnd_le pL; omega⟩
        have hjc : jc.castSucc = D.omegaCCell j.castSucc := Fin.ext rfl
        have hjs : jc.succ = D.omegaCCell j.succ := Fin.ext (by simp [jc]; omega)
        have hcont := ((CellBasis1D.matrixAt_mulVec_eq_iff _ _ _ _ _ _).mp
          (hInt pL jc hcs hce)).1
        rw [hjc, hjs] at hcont; exact hcont

namespace CaseIIDecomp1D

/-- **Matrix-Form Case II Equivalence**: solving the assembled `Ω_C` block-tridiagonal system
`omegaCMatrix D *ᵥ D.packOmegaCVec α = omegaCRhs D psiL psiR` together with the exterior PLU
systems is equivalent to `G.IsGlobalSolution psiL psiR α`. -/
theorem caseII_matrix_online_iff_isGlobalSolution (D : CaseIIDecomp1D G K)
    (hunitL : ∀ h0 : 0 < D.cStart 0,
      IsUnit (globalMatrix1D (G.subPartition 0 (D.cStart 0 - 1) (by
        have := D.cStart_le_cEnd 0; have := D.cEnd_le 0; omega))))
    (hunitG : ∀ p : Fin K, IsUnit (globalMatrix1D
      (G.subPartition (D.cEnd p.castSucc + 1) (D.cStart p.succ - D.cEnd p.castSucc - 2) (by
        have := D.gap_gt_one p; have := D.cStart_le_cEnd p.succ; have := D.cEnd_le p.succ
        omega))))
    (hunitR : ∀ hk : D.cEnd (Fin.last K) < k, IsUnit (globalMatrix1D
      (G.subPartition (D.cEnd (Fin.last K) + 1) (k - D.cEnd (Fin.last K) - 1) (by omega))))
    (psiL psiR : Fin M → ℝ) (α : Fin (k + 1) → Fin (2 * M) → ℝ) :
    (omegaCMatrix D *ᵥ D.packOmegaCVec α = omegaCRhs D psiL psiR ∧
      D.ExteriorPLUConditions psiL psiR α) ↔ G.IsGlobalSolution psiL psiR α := by
  rw [omegaCMatrix_mulVec_eq_iff]
  exact D.caseII_online_iff_isGlobalSolution hunitL hunitG hunitR psiL psiR α

/-- **Matrix-Form Physical Case II Equivalence**: unconditional equivalence on physical partitions
between the assembled `\eqref{3.26}` system plus exterior PLU and `G.IsGlobalSolution`. -/
theorem caseII_matrix_online_iff_of_physical (D : CaseIIDecomp1D G K)
    (hscat : ∀ i : Fin (k + 1), (G.cells i).eps ^ 2 * (G.cells i).sigmaA ≤ (G.cells i).sigmaT)
    (hw : ∑ m : Fin (2 * M), Q.omega m = 1)
    (hindep : ∀ i : Fin (k + 1), (G.basis i).ModesLinearIndependent)
    (psiL psiR : Fin M → ℝ) (α : Fin (k + 1) → Fin (2 * M) → ℝ) :
    (omegaCMatrix D *ᵥ D.packOmegaCVec α = omegaCRhs D psiL psiR ∧
      D.ExteriorPLUConditions psiL psiR α) ↔ G.IsGlobalSolution psiL psiR α := by
  rw [omegaCMatrix_mulVec_eq_iff]
  exact D.caseII_online_iff_of_physical hscat hw hindep psiL psiR α

/-- **Automatic Nonsingularity of the Reduced `Ω_C` System (`\eqref{3.26}`)**: whenever
`globalMatrix1D G` and every fixed complement sub-partition are nonsingular, `omegaCMatrix D` is
invertible (`IsUnit (omegaCMatrix D)`). -/
theorem isUnit_omegaCMatrix_of_isUnit_global (D : CaseIIDecomp1D G K)
    (hglob : IsUnit (globalMatrix1D G))
    (hunitL : ∀ h0 : 0 < D.cStart 0,
      IsUnit (globalMatrix1D (G.subPartition 0 (D.cStart 0 - 1) (by
        have := D.cStart_le_cEnd 0; have := D.cEnd_le 0; omega))))
    (hunitG : ∀ p : Fin K, IsUnit (globalMatrix1D
      (G.subPartition (D.cEnd p.castSucc + 1) (D.cStart p.succ - D.cEnd p.castSucc - 2) (by
        have := D.gap_gt_one p; have := D.cStart_le_cEnd p.succ; have := D.cEnd_le p.succ
        omega))))
    (hunitR : ∀ hk : D.cEnd (Fin.last K) < k, IsUnit (globalMatrix1D
      (G.subPartition (D.cEnd (Fin.last K) + 1) (k - D.cEnd (Fin.last K) - 1) (by omega)))) :
    IsUnit (omegaCMatrix D) := by
  classical
  let e : (Σ _ : Fin ((D.numPerturbedCells - 1) + 1), Fin (2 * M)) ≃
      Fin (((D.numPerturbedCells - 1) + 1) * (2 * M)) :=
    (Equiv.sigmaEquivProd _ _).trans finProdFinEquiv
  rw [Matrix.isUnit_iff_isUnit_det, ← Matrix.det_reindex_self e (omegaCMatrix D),
    ← Matrix.isUnit_iff_isUnit_det]
  refine isUnit_of_mulVec_eq_zero fun v' hv' ↦ ?_
  let v := v' ∘ e
  have hv : omegaCMatrix D *ᵥ v = 0 := by
    ext i
    have hrow := congrFun hv' (e i)
    have hm : (Matrix.reindex e e (omegaCMatrix D) *ᵥ v') (e i) =
        (omegaCMatrix D *ᵥ v) i := by
      simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply]
      rw [← Equiv.sum_comp e]; simp only [Equiv.symm_apply_apply]; rfl
    rwa [hm] at hrow
  suffices v = 0 by ext j; simpa [v] using congrFun this (e.symm j)
  let αC : Fin (k + 1) → Fin (2 * M) → ℝ := fun i m ↦
    if hr : ∃ r, D.omegaCCell r = i then v ⟨hr.choose, m⟩ else 0
  have hαC_pack : D.packOmegaCVec αC = v := by
    ext ⟨r, m⟩
    have hr : ∃ r', D.omegaCCell r' = D.omegaCCell r := ⟨r, rfl⟩
    have hch := D.omegaCCell_injective hr.choose_spec
    change αC (D.omegaCCell r) m = v ⟨r, m⟩
    simp only [αC, hr, ↓reduceDIte, hch]
  have h_ωC_mem : ∀ r : Fin ((D.numPerturbedCells - 1) + 1),
      ∃ p : Fin (K + 1), D.cStart p ≤ (D.omegaCCell r).val ∧
        (D.omegaCCell r).val ≤ D.cEnd p := fun r ↦ by
    refine ⟨(D.omegaCEquiv.symm r).1, ?_, ?_⟩
    · change D.cStart _ ≤ D.cStart _ + (D.omegaCEquiv.symm r).2.val; omega
    · have ho : (D.omegaCEquiv.symm r).2.val <
          D.cEnd (D.omegaCEquiv.symm r).1 - D.cStart (D.omegaCEquiv.symm r).1 + 1 := by
        rw [← CaseIIDecomp1D.intervalLen_def]; exact (D.omegaCEquiv.symm r).2.isLt
      have hle := D.cStart_le_cEnd (D.omegaCEquiv.symm r).1
      change D.cStart _ + (D.omegaCEquiv.symm r).2.val ≤ _; omega
  have hC_bounds : ∀ r : Fin ((D.numPerturbedCells - 1) + 1),
      D.cStart 0 ≤ (D.omegaCCell r).val ∧ (D.omegaCCell r).val ≤ D.cEnd (Fin.last K) := fun r ↦ by
    obtain ⟨p, hp1, hp2⟩ := h_ωC_mem r
    have hc0 : D.cStart 0 ≤ D.cStart p := by
      rcases eq_or_lt_of_le (Fin.zero_le p) with rfl | hlt
      · exact le_rfl
      · have h1 := D.cStart_le_cEnd 0; have h2 := D.cEnd_lt_cStart_of_lt hlt; omega
    exact ⟨hc0.trans hp1, hp2.trans (D.cEnd_mono (Fin.le_last p))⟩
  have hC_not_gap : ∀ (r : Fin ((D.numPerturbedCells - 1) + 1)) (q : Fin K),
      ¬ (D.cEnd q.castSucc < (D.omegaCCell r).val ∧
        (D.omegaCCell r).val < D.cStart q.succ) := fun r q ⟨h1, h2⟩ ↦ by
    obtain ⟨p, hp1, hp2⟩ := h_ωC_mem r
    rcases le_or_gt p q.castSucc with hpq | hpq
    · have := D.cEnd_mono hpq; omega
    · have hq1 : q.succ ≤ p :=
        Fin.le_def.mpr (by change q.val + 1 ≤ p.val; exact Fin.lt_def.mp hpq)
      have hc1 : D.cStart q.succ ≤ D.cStart p := by
        rcases eq_or_lt_of_le hq1 with rfl | hlt
        · exact le_rfl
        · have := D.cStart_le_cEnd q.succ; have := D.cEnd_lt_cStart_of_lt hlt; omega
      omega
  have hc0 : D.cStart 0 ≤ k := (D.cStart_le_cEnd 0).trans (D.cEnd_le 0)
  let αL_sol : (h0 : 0 < D.cStart 0) → Fin (D.cStart 0 - 1 + 1) → Fin (2 * M) → ℝ := fun h0 ↦
    (existsUnique_isGlobalSolution_of_isUnit_globalMatrix1D (hunitL h0) 0
      ((G.basis ⟨D.cStart 0, by omega⟩).topMatrixAt
        (G.nodes ⟨D.cStart 0, by omega⟩) *ᵥ αC ⟨D.cStart 0, by omega⟩)).choose
  let αG_sol : (p : Fin K) →
      Fin (D.cStart p.succ - D.cEnd p.castSucc - 2 + 1) → Fin (2 * M) → ℝ := fun p ↦
    have hgap := D.gap_gt_one p; have hce := D.cEnd_le p.succ
    have hcs := D.cStart_le_cEnd p.succ
    (existsUnique_isGlobalSolution_of_isUnit_globalMatrix1D (hunitG p)
      ((G.basis ⟨D.cEnd p.castSucc, by omega⟩).botMatrixAt
        (G.nodes ⟨D.cEnd p.castSucc + 1, by omega⟩) *ᵥ αC ⟨D.cEnd p.castSucc, by omega⟩)
      ((G.basis ⟨D.cStart p.succ, by omega⟩).topMatrixAt
        (G.nodes ⟨D.cStart p.succ, by omega⟩) *ᵥ αC ⟨D.cStart p.succ, by omega⟩)).choose
  let αR_sol : (hk : D.cEnd (Fin.last K) < k) →
      Fin (k - D.cEnd (Fin.last K) - 1 + 1) → Fin (2 * M) → ℝ := fun hk ↦
    (existsUnique_isGlobalSolution_of_isUnit_globalMatrix1D (hunitR hk)
      ((G.basis ⟨D.cEnd (Fin.last K), by omega⟩).botMatrixAt
        (G.nodes ⟨D.cEnd (Fin.last K) + 1, by omega⟩) *ᵥ
          αC ⟨D.cEnd (Fin.last K), by omega⟩) 0).choose
  let α : Fin (k + 1) → Fin (2 * M) → ℝ := fun i ↦
    if h0 : i.val < D.cStart 0 then αL_sol (by omega) ⟨i.val, by omega⟩
    else if hk : D.cEnd (Fin.last K) < i.val then
      αR_sol (by omega) ⟨i.val - (D.cEnd (Fin.last K) + 1), by omega⟩
    else if hG : ∃ p : Fin K, D.cEnd p.castSucc < i.val ∧ i.val < D.cStart p.succ then
      let p := hG.choose
      have hp1 : D.cEnd p.castSucc < i.val := hG.choose_spec.1
      have hp2 : i.val < D.cStart p.succ := hG.choose_spec.2
      αG_sol p ⟨i.val - (D.cEnd p.castSucc + 1), by have hgap := D.gap_gt_one p; omega⟩
    else αC i
  have hα_C : ∀ r : Fin ((D.numPerturbedCells - 1) + 1), α (D.omegaCCell r) = αC (D.omegaCCell r) :=
    fun r ↦ by
      have ⟨hb1, hb2⟩ := hC_bounds r
      have h1 : ¬ ((D.omegaCCell r).val < D.cStart 0) := by omega
      have h2 : ¬ (D.cEnd (Fin.last K) < (D.omegaCCell r).val) := by omega
      have h3 : ¬ (∃ p : Fin K, D.cEnd p.castSucc < (D.omegaCCell r).val ∧
          (D.omegaCCell r).val < D.cStart p.succ) := fun ⟨p, hp⟩ ↦ hC_not_gap r p hp
      simp only [α, h1, h2, h3, ↓reduceDIte]
  have hα_pack : D.packOmegaCVec α = v := by
    rw [← hαC_pack]; ext ⟨r, m⟩; simp [hα_C r]
  have hα_cStart0 : ∀ hlt, α ⟨D.cStart 0, hlt⟩ = αC ⟨D.cStart 0, hlt⟩ := fun hlt ↦ by
    have hr := D.omegaCEquiv_symm_zero
    have heq : D.omegaCCell 0 = ⟨D.cStart 0, hlt⟩ :=
      Fin.ext ((omegaCCell_eq_cStart_cEnd D hr).1 rfl)
    rw [← heq, hα_C 0]
  have hα_cEndLast : ∀ hlt,
      α ⟨D.cEnd (Fin.last K), hlt⟩ = αC ⟨D.cEnd (Fin.last K), hlt⟩ := fun hlt ↦ by
    have hr := D.omegaCEquiv_symm_last
    have heq : D.omegaCCell (Fin.last (D.numPerturbedCells - 1)) =
        ⟨D.cEnd (Fin.last K), hlt⟩ := Fin.ext ((omegaCCell_eq_cStart_cEnd D hr).2 (by
      dsimp only; exact Nat.sub_add_cancel (Nat.succ_pos _)))
    rw [← heq, hα_C]
  have hα_gap_ends : ∀ p : Fin K,
      (∀ h1, α ⟨D.cEnd p.castSucc, h1⟩ = αC ⟨D.cEnd p.castSucc, h1⟩) ∧
      (∀ h2, α ⟨D.cStart p.succ, h2⟩ = αC ⟨D.cStart p.succ, h2⟩) := fun p ↦ by
    obtain ⟨hlt, hsymmL, hsymmR⟩ := omegaCCell_succ_of_gap D p
    let oLast : Fin (D.intervalLen p.castSucc) :=
      ⟨D.intervalLen p.castSucc - 1, Nat.sub_lt (Nat.succ_pos _) zero_lt_one⟩
    let rL := D.omegaCEquiv ⟨p.castSucc, oLast⟩
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · have h1eq : D.omegaCCell rL = ⟨D.cEnd p.castSucc, h1⟩ :=
        Fin.ext ((omegaCCell_eq_cStart_cEnd D hsymmL).2 (by
          dsimp [oLast]; exact Nat.sub_add_cancel (Nat.succ_pos _)))
      rw [← h1eq, hα_C rL]
    · have h2eq : D.omegaCCell ⟨rL.val + 1, Nat.succ_lt_succ hlt⟩ = ⟨D.cStart p.succ, h2⟩ :=
        Fin.ext ((omegaCCell_eq_cStart_cEnd D hsymmR).1 rfl)
      rw [← h2eq, hα_C]
  have hred : D.ReducedOmegaCConditions 0 0 α := by
    rw [← omegaCMatrix_mulVec_eq_iff, hα_pack, hv, omegaCRhs_zero]
  have hext : D.ExteriorPLUConditions 0 0 α := by
    rw [exteriorPLUConditions_def]; refine ⟨?_, ?_, ?_⟩
    · intro h0 j
      have hsol := (existsUnique_isGlobalSolution_of_isUnit_globalMatrix1D (hunitL h0) 0
        ((G.basis ⟨D.cStart 0, by omega⟩).topMatrixAt
          (G.nodes ⟨D.cStart 0, by omega⟩) *ᵥ αC ⟨D.cStart 0, by omega⟩)).choose_spec.1
      have hplu := (D.leftTransfer h0).cache.solvesGlobal_implies_plu hsol j
      have hj_eq : ∀ hlt, α ⟨j.val, hlt⟩ = αL_sol h0 j := fun hlt ↦ by
        have hlt0 : j.val < D.cStart 0 := by have := j.isLt; omega
        simp only [α, hlt0, ↓reduceDIte]
      simp only [hj_eq, hα_cStart0]; exact hplu
    · intro p j
      have hgap := D.gap_gt_one p; have hce := D.cEnd_le p.succ
      have hcs := D.cStart_le_cEnd p.succ
      have hsol := (existsUnique_isGlobalSolution_of_isUnit_globalMatrix1D (hunitG p)
        ((G.basis ⟨D.cEnd p.castSucc, by omega⟩).botMatrixAt
          (G.nodes ⟨D.cEnd p.castSucc + 1, by omega⟩) *ᵥ αC ⟨D.cEnd p.castSucc, by omega⟩)
        ((G.basis ⟨D.cStart p.succ, by omega⟩).topMatrixAt
          (G.nodes ⟨D.cStart p.succ, by omega⟩) *ᵥ αC ⟨D.cStart p.succ, by omega⟩)).choose_spec.1
      have hplu := (D.gapTransfer p).cache.solvesGlobal_implies_plu hsol j
      have hj_eq : ∀ hlt, α ⟨D.cEnd p.castSucc + 1 + j.val, hlt⟩ = αG_sol p j := fun hlt ↦ by
        have hi_lt : D.cEnd p.castSucc + 1 + j.val < D.cStart p.succ := by
          have := j.isLt; omega
        have hi_gt : D.cEnd p.castSucc < D.cEnd p.castSucc + 1 + j.val := by omega
        have h1 : ¬ (D.cEnd p.castSucc + 1 + j.val < D.cStart 0) := by
          have h0e : D.cEnd 0 ≤ D.cEnd p.castSucc := D.cEnd_mono (Fin.zero_le _)
          have := D.cStart_le_cEnd 0; omega
        have h2 : ¬ (D.cEnd (Fin.last K) < D.cEnd p.castSucc + 1 + j.val) := by
          have hs : D.cStart p.succ ≤ D.cEnd (Fin.last K) :=
            (D.cStart_le_cEnd p.succ).trans (D.cEnd_mono (Fin.le_last _))
          omega
        have h3 : ∃ q : Fin K, D.cEnd q.castSucc < D.cEnd p.castSucc + 1 + j.val ∧
            D.cEnd p.castSucc + 1 + j.val < D.cStart q.succ := ⟨p, hi_gt, hi_lt⟩
        have hq_eq : h3.choose = p := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hq_lt | hq_gt
          · have hq1 : h3.choose.succ ≤ p.castSucc :=
              Fin.le_def.mpr (by change h3.choose.val + 1 ≤ p.val; exact Fin.lt_def.mp hq_lt)
            have hle1 : D.cStart h3.choose.succ ≤ D.cStart p.castSucc := by
              rcases eq_or_lt_of_le hq1 with hEq | hlt'
              · rw [hEq]
              · have := D.cStart_le_cEnd h3.choose.succ
                have := D.cEnd_lt_cStart_of_lt hlt'; omega
            have := D.cStart_le_cEnd p.castSucc; omega
          · have hq1 : p.succ ≤ h3.choose.castSucc :=
              Fin.le_def.mpr (by change p.val + 1 ≤ h3.choose.val; exact Fin.lt_def.mp hq_gt)
            have hle1 : D.cEnd p.succ ≤ D.cEnd h3.choose.castSucc := D.cEnd_mono hq1
            have := D.cStart_le_cEnd p.succ; have := h3.choose_spec; omega
        simp only [α, h1, h2, h3, ↓reduceDIte]
        have hG_choose : ∀ (q : Fin K) (hq : q = p)
            (hb : D.cEnd p.castSucc + 1 + j.val - (D.cEnd q.castSucc + 1) <
              D.cStart q.succ - D.cEnd q.castSucc - 2 + 1),
            αG_sol q ⟨D.cEnd p.castSucc + 1 + j.val - (D.cEnd q.castSucc + 1), hb⟩ =
              αG_sol p j := by
          rintro q rfl hb; exact congrArg (αG_sol q) (Fin.ext (by simp))
        exact hG_choose h3.choose hq_eq _
      simp only [hj_eq, (hα_gap_ends p).1, (hα_gap_ends p).2]; exact hplu
    · intro hk j
      have hsol := (existsUnique_isGlobalSolution_of_isUnit_globalMatrix1D (hunitR hk)
        ((G.basis ⟨D.cEnd (Fin.last K), by omega⟩).botMatrixAt
          (G.nodes ⟨D.cEnd (Fin.last K) + 1, by omega⟩) *ᵥ
            αC ⟨D.cEnd (Fin.last K), by omega⟩) 0).choose_spec.1
      have hplu := (D.rightTransfer hk).cache.solvesGlobal_implies_plu hsol j
      have hj_eq : ∀ hlt, α ⟨D.cEnd (Fin.last K) + 1 + j.val, hlt⟩ = αR_sol hk j := fun hlt ↦ by
        have h1 : ¬ (D.cEnd (Fin.last K) + 1 + j.val < D.cStart 0) := by
          have := D.cStart_le_cEnd 0; have := D.cEnd_mono (Fin.zero_le (Fin.last K)); omega
        have h2 : D.cEnd (Fin.last K) < D.cEnd (Fin.last K) + 1 + j.val := by omega
        simp only [α, h1, h2, ↓reduceDIte]
        exact congrArg (αR_sol hk) (Fin.ext (by simp))
      simp only [hj_eq, hα_cEndLast]; exact hplu
  have hglob_sol : G.IsGlobalSolution 0 0 α :=
    (D.caseII_online_iff_isGlobalSolution hunitL hunitG hunitR 0 0 α).mp ⟨hred, hext⟩
  have hα_zero := eq_zero_of_isGlobalSolution_zero_of_isUnit_globalMatrix1D hglob hglob_sol
  rw [← hα_pack, hα_zero, CaseIIDecomp1D.packOmegaCVec_zero]

/-- **Unconditional Nonsingularity of `omegaCMatrix D` on Physical Partitions**. -/
theorem isUnit_omegaCMatrix_of_physical (D : CaseIIDecomp1D G K)
    (hscat : ∀ i : Fin (k + 1), (G.cells i).eps ^ 2 * (G.cells i).sigmaA ≤ (G.cells i).sigmaT)
    (hw : ∑ m : Fin (2 * M), Q.omega m = 1)
    (hindep : ∀ i : Fin (k + 1), (G.basis i).ModesLinearIndependent) :
    IsUnit (omegaCMatrix D) :=
  D.isUnit_omegaCMatrix_of_isUnit_global
    (isUnit_globalMatrix1D_of_physical G hscat hw hindep)
    (fun _ ↦ isUnit_globalMatrix1D_subPartition_of_physical G _ _ _ hscat hw hindep)
    (fun _ ↦ isUnit_globalMatrix1D_subPartition_of_physical G _ _ _ hscat hw hindep)
    (fun _ ↦ isUnit_globalMatrix1D_subPartition_of_physical G _ _ _ hscat hw hindep)

/-- **Unique Solvability of the Assembled Case II System on Physical Partitions**: both the
reduced `Ω_C` block-tridiagonal system `\eqref{3.26}` and the exterior online PLU systems admit a
unique solution `α`, which equals the unique global solution of `G.IsGlobalSolution`. -/
theorem existsUnique_caseII_matrix_of_physical (D : CaseIIDecomp1D G K)
    (hscat : ∀ i : Fin (k + 1), (G.cells i).eps ^ 2 * (G.cells i).sigmaA ≤ (G.cells i).sigmaT)
    (hw : ∑ m : Fin (2 * M), Q.omega m = 1)
    (hindep : ∀ i : Fin (k + 1), (G.basis i).ModesLinearIndependent)
    (psiL psiR : Fin M → ℝ) :
    ∃! α : Fin (k + 1) → Fin (2 * M) → ℝ,
      omegaCMatrix D *ᵥ D.packOmegaCVec α = omegaCRhs D psiL psiR ∧
        D.ExteriorPLUConditions psiL psiR α := by
  simp_rw [D.caseII_matrix_online_iff_of_physical hscat hw hindep psiL psiR]
  exact existsUnique_isGlobalSolution_of_physical G hscat hw hindep psiL psiR

end CaseIIDecomp1D

end OmegaCMatrix

end Papers.arxiv_2401_03147
