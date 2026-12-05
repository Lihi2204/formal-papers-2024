module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. A. Omirov, Sh. B. Redjepov, J. B.
   Usmonov, "2D Moore CA with new boundary conditions and its reversibility", arXiv:2406.06195,
   https://arxiv.org/abs/2406.06195. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06195.RuleSymmetry

/-!
# Transition Rule Matrices of 2D Finite Moore Cellular Automata

This module derives the explicit block-tridiagonal and corner-perturbed transition rule matrices
for 2D finite Moore cellular automata under the nine mixed boundary configurations `phiBC`,
`psiBC`, `tauBC`, `sigmaBC`, `lambdaBC`, `xiBC`, `phi90BC`, `phi180BC`, and `phi270BC` under
standard Lean axioms, re-exporting `RuleBlocks` and `RuleSymmetry`.

## Main declarations

* `ruleMatrix_phiBC`, `ruleMatrix_psiBC`, `ruleMatrix_tauBC`, `ruleMatrix_sigmaBC`,
  `ruleMatrix_lambdaBC`, `ruleMatrix_xiBC`, `ruleMatrix_phi90BC`, `ruleMatrix_phi180BC`,
  `ruleMatrix_phi270BC`: block decompositions of the nine rule matrices.

## Source correspondence (`Aritcle.tex`, `arXiv:2406.06195`, §§2–3)

* `\label{thm0}`, `\label{T0}`: `ruleMatrix_phiBC`.
* `\label{thm20}`: `ruleMatrix_{psiBC,tauBC,sigmaBC,lambdaBC,xiBC}`.
* `\label{thm90}`, `\label{T90}`: `ruleMatrix_phi90BC`.
* `\label{thm180}`, `\label{T180}`: `ruleMatrix_phi180BC`.
* `\label{thm270}`, `\label{equa1}`: `ruleMatrix_phi270BC`.

## Formalization Notes

1. For `T_R^λ`, `Aritcle.tex` line 627 prints `+ e e_{1,2}` in `T_R^λ(e_{1,n})` and lines 680/707
   print `F_{rp} = A + h ε_{1,2} + d ε_{n,1} + e ε_{n,2}` and `E_{rp}` with `+ e ε_{n,n}`,
   whereas right-periodic evaluation of the southeast neighbor `(2, n+1) ↦ (2, 1)` gives
   `+ e e_{2,1}`, top-left block `A_{rp}`, and
   `E_{rp} = B + C + (a + g) ε_{1,2} + c ε_{n,n-1} + e ε_{n,1}`.
2. For `T_R^σ`, `Aritcle.tex` lines 678/616–617 swap `(m, 1)` (`D_{ra}`) and `(m, m)` (`A_{ra}`)
   in the block matrix display relative to adiabatic bottom evaluation (`0` in `(m, 1)` and
   `D_{ra}` in `(m, m)`).
-/

public section

namespace Papers.arxiv_2406_06195

open scoped Matrix

/-! ### Block decompositions of the nine transition rule matrices -/

section RuleMatrixTheorems

private theorem smul_unitMat_apply {m' : ℕ} {R : Type*} [Semiring R] (c : R)
    (r s i j : Fin m') :
    (c • unitMat R r s) i j = if i.1 = r.1 ∧ j.1 = s.1 then c else 0 := by
  rw [Matrix.smul_apply, smul_eq_mul, unitMat_apply]
  by_cases h : r = i ∧ s = j
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(i.1 = r.1 ∧ j.1 = s.1) :=
      fun ⟨h1, h2⟩ ↦ h ⟨Fin.ext h1.symm, Fin.ext h2.symm⟩
    simp [h, h']

private def colResolve (leftBC rightBC : BoundaryType) (n : ℕ) (c : ℤ) : Option (Fin n) :=
  if hc : 0 ≤ c ∧ c < n then some ⟨c.toNat, by omega⟩
  else if c = -1 then axisResolve leftBC n (-1)
  else if c = n then axisResolve rightBC n n
  else none

private theorem colResolve_coe (lBC rBC : BoundaryType) {n : ℕ} (j : Fin n) :
    colResolve lBC rBC n (j : ℤ) = some j := by
  have hj := j.isLt; dsimp only [colResolve]
  split_ifs <;> first | (exfalso; omega) | (exact congrArg some (Fin.ext (Int.toNat_natCast j.1)))

private theorem colResolve_same (b : BoundaryType) (n : ℕ) (c : ℤ) :
    colResolve b b n c = axisResolve b n c := by
  dsimp only [colResolve]
  by_cases hc : 0 ≤ c ∧ c < n
  · rw [dite_eq_left hc, axisResolve_of_mem b hc.1 hc.2]
  · rw [dite_eq_right hc]
    by_cases hm1 : c = -1
    · subst hm1; simp
    · by_cases hpn : c = n
      · subst hpn; simp [hm1]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hpn), axisResolve_def, dite_eq_right hc,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hm1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hpn)]

private theorem ghostResolve_coe_row (bc : BoundaryConfig) {m n : ℕ} (i : Fin m) (c : ℤ) :
    ghostResolve m n bc (i : ℤ) c = (colResolve bc.left bc.right n c).map (i, ·) := by
  have hi := i.isLt
  by_cases hc : 0 ≤ c ∧ c < n
  · let j : Fin n := ⟨c.toNat, by omega⟩
    rw [show c = (j : ℤ) by dsimp [j]; omega, ghostResolve_coe, colResolve_coe]; rfl
  · dsimp only [colResolve]; rw [dite_eq_right hc]
    by_cases hm1 : c = -1
    · subst hm1; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ghostResolve_left]
    · by_cases hpn : c = n
      · subst hpn
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm1),
          ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ghostResolve_right]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hpn), ghostResolve_def]
        split_ifs <;> first | rfl | (exfalso; omega)

private def leftPerturb {R : Type*} [Semiring R] (b : BoundaryType) (wt : R)
    (n : ℕ) (hn : 2 ≤ n) : Matrix (Fin n) (Fin n) R :=
  match b with
  | .adiabatic => wt • unitMat R (firstIdx n hn) (firstIdx n hn)
  | .null => 0
  | .periodic => wt • unitMat R (firstIdx n hn) (lastIdx n hn)
  | .reflexive => wt • unitMat R (firstIdx n hn) (secondIdx n hn)

private def rightPerturb {R : Type*} [Semiring R] (b : BoundaryType) (wt : R)
    (n : ℕ) (hn : 2 ≤ n) : Matrix (Fin n) (Fin n) R :=
  match b with
  | .adiabatic => wt • unitMat R (lastIdx n hn) (lastIdx n hn)
  | .null => 0
  | .periodic => wt • unitMat R (lastIdx n hn) (firstIdx n hn)
  | .reflexive => wt • unitMat R (lastIdx n hn) (penultIdx n hn)

private theorem colResolve_pred_eq {R : Type*} [Semiring R] (lBC rBC : BoundaryType) (sub : R)
    {n : ℕ} (hn : 2 ≤ n) (ri rj : Fin n) :
    (if colResolve lBC rBC n ((ri : ℤ) - 1) = some rj then sub else 0) =
      (sub • shiftSub R n + leftPerturb lBC sub n hn) ri rj := by
  rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, shiftSub_apply]
  by_cases h0 : ri.1 = 0
  · have hsub0 : ri.1 ≠ rj.1 + 1 := by omega
    rw [show ((ri : ℤ) - 1) = -1 by omega, ite_eq_right_iff.mpr (fun h ↦ absurd h hsub0),
      mul_zero, zero_add]
    have hcol : colResolve lBC rBC n (-1) = axisResolve lBC n (-1) := by
      dsimp only [colResolve]; split_ifs <;> first | rfl | (exfalso; omega)
    rw [hcol]; cases lBC <;> dsimp only [leftPerturb]
    · rw [axisResolve_neg_one_adiabatic (by omega), smul_unitMat_apply, val_firstIdx]
      simp [Fin.ext_iff, h0, eq_comm]
    · simp
    · rw [axisResolve_neg_one_periodic (by omega), smul_unitMat_apply, val_firstIdx, val_lastIdx]
      simp [Fin.ext_iff, h0, eq_comm]
    · rw [axisResolve_neg_one_reflexive (by omega), smul_unitMat_apply, val_firstIdx,
        val_secondIdx]
      simp [Fin.ext_iff, h0, eq_comm]
  · have hri := ri.isLt; let jp : Fin n := ⟨ri.1 - 1, by omega⟩
    have hcol : colResolve lBC rBC n ((ri : ℤ) - 1) = some jp := by
      rw [show ((ri : ℤ) - 1) = (jp : ℤ) by dsimp [jp]; omega, colResolve_coe]
    have hlp : leftPerturb lBC sub n hn ri rj = 0 := by
      cases lBC <;> dsimp only [leftPerturb]
      · rw [smul_unitMat_apply, val_firstIdx]; simp [h0]
      · rfl
      · rw [smul_unitMat_apply, val_firstIdx]; simp [h0]
      · rw [smul_unitMat_apply, val_firstIdx]; simp [h0]
    rw [hcol, hlp, add_zero]
    have hiff : (some jp = some rj) ↔ ri.1 = rj.1 + 1 := by
      simp only [Option.some.injEq, Fin.ext_iff, jp]; omega
    by_cases h : ri.1 = rj.1 + 1 <;> simp [hiff, h]

private theorem colResolve_curr_eq {R : Type*} [Semiring R] (lBC rBC : BoundaryType) (diag : R)
    {n : ℕ} (ri rj : Fin n) :
    (if colResolve lBC rBC n (ri : ℤ) = some rj then diag else 0) =
      (diag • (1 : Matrix (Fin n) (Fin n) R)) ri rj := by
  rw [colResolve_coe, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  by_cases h : ri = rj <;> simp [h]

private theorem colResolve_succ_eq {R : Type*} [Semiring R] (lBC rBC : BoundaryType) (sup : R)
    {n : ℕ} (hn : 2 ≤ n) (ri rj : Fin n) :
    (if colResolve lBC rBC n ((ri : ℤ) + 1) = some rj then sup else 0) =
      (sup • shiftSuper R n + rightPerturb rBC sup n hn) ri rj := by
  have hri := ri.isLt; rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, shiftSuper_apply]
  by_cases hlast : ri.1 = n - 1
  · have hsup0 : ri.1 + 1 ≠ rj.1 := by have := rj.isLt; omega
    rw [show ((ri : ℤ) + 1) = n by omega, ite_eq_right_iff.mpr (fun h ↦ absurd h hsup0),
      mul_zero, zero_add]
    have hcol : colResolve lBC rBC n n = axisResolve rBC n n := by
      dsimp only [colResolve]; split_ifs <;> first | rfl | (exfalso; omega)
    rw [hcol]; cases rBC <;> dsimp only [rightPerturb]
    · rw [axisResolve_length_adiabatic (by omega), smul_unitMat_apply, val_lastIdx]
      simp [Fin.ext_iff, hlast, eq_comm]
    · simp
    · rw [axisResolve_length_periodic (by omega), smul_unitMat_apply, val_lastIdx, val_firstIdx]
      simp [Fin.ext_iff, hlast, eq_comm]
    · rw [axisResolve_length_reflexive (by omega), smul_unitMat_apply, val_lastIdx, val_penultIdx]
      simp [Fin.ext_iff, hlast, eq_comm]
  · let js : Fin n := ⟨ri.1 + 1, by omega⟩
    have hcol : colResolve lBC rBC n ((ri : ℤ) + 1) = some js := by
      rw [show ((ri : ℤ) + 1) = (js : ℤ) by dsimp [js], colResolve_coe]
    have hrp : rightPerturb rBC sup n hn ri rj = 0 := by
      cases rBC <;> dsimp only [rightPerturb]
      · rw [smul_unitMat_apply, val_lastIdx]; simp [hlast]
      · rfl
      · rw [smul_unitMat_apply, val_lastIdx]; simp [hlast]
      · rw [smul_unitMat_apply, val_lastIdx]; simp [hlast]
    rw [hcol, hrp, add_zero]
    have hiff : (some js = some rj) ↔ ri.1 + 1 = rj.1 := by
      simp only [Option.some.injEq, Fin.ext_iff, js]
    by_cases h : ri.1 + 1 = rj.1 <;> simp [hiff, h]

private theorem bind_row_sum_eq {R : Type*} [Semiring R] {m n : ℕ} (hn : 2 ≤ n)
    (rowOpt : Option (Fin m)) (lBC rBC : BoundaryType) (sub diag sup : R)
    (bj : Fin m) (ri rj : Fin n) :
    (if (rowOpt.bind fun i' ↦ (colResolve lBC rBC n ((ri : ℤ) - 1)).map (i', ·)) =
        some (bj, rj) then sub else 0) +
      (if (rowOpt.bind fun i' ↦ (colResolve lBC rBC n (ri : ℤ)).map (i', ·)) =
          some (bj, rj) then diag else 0) +
      (if (rowOpt.bind fun i' ↦ (colResolve lBC rBC n ((ri : ℤ) + 1)).map (i', ·)) =
          some (bj, rj) then sup else 0) =
      (if rowOpt = some bj then
        diag • (1 : Matrix (Fin n) (Fin n) R) + sup • shiftSuper R n + sub • shiftSub R n +
          leftPerturb lBC sub n hn + rightPerturb rBC sup n hn else 0) ri rj := by
  cases rowOpt with
  | none => simp
  | some i' =>
    by_cases hi : i' = bj
    · subst hi
      simp only [Option.bind_some, Option.map_eq_some_iff, Prod.mk.injEq, true_and,
        exists_eq_right, reduceIte]
      rw [colResolve_pred_eq lBC rBC sub hn, colResolve_curr_eq lBC rBC diag,
        colResolve_succ_eq lBC rBC sup hn]
      simp only [Matrix.add_apply]; ac_rfl
    · simp [hi]

private theorem bind_row_sum_rev {R : Type*} [Semiring R] {m n : ℕ} (hn : 2 ≤ n)
    (rowOpt : Option (Fin m)) (lBC rBC : BoundaryType) (sub diag sup : R)
    (bj : Fin m) (ri rj : Fin n) :
    (if (rowOpt.bind fun i' ↦ (colResolve lBC rBC n ((ri : ℤ) + 1)).map (i', ·)) =
        some (bj, rj) then sup else 0) +
      (if (rowOpt.bind fun i' ↦ (colResolve lBC rBC n (ri : ℤ)).map (i', ·)) =
          some (bj, rj) then diag else 0) +
      (if (rowOpt.bind fun i' ↦ (colResolve lBC rBC n ((ri : ℤ) - 1)).map (i', ·)) =
          some (bj, rj) then sub else 0) =
      (if rowOpt = some bj then
        diag • (1 : Matrix (Fin n) (Fin n) R) + sup • shiftSuper R n + sub • shiftSub R n +
          leftPerturb lBC sub n hn + rightPerturb rBC sup n hn else 0) ri rj := by
  rw [← bind_row_sum_eq hn rowOpt lBC rBC sub diag sup bj ri rj]; ac_rfl

private theorem row_diag_sum {R : Type*} [Semiring R] {m n : ℕ} (hn : 2 ≤ n)
    (bc : BoundaryConfig) (w : MooreRule R) (bi bj : Fin m) (ri rj : Fin n) :
    (if ghostResolve m n bc (bi : ℤ) ((ri : ℤ) + 1) = some (bj, rj) then w.e else 0) +
      (if ghostResolve m n bc (bi : ℤ) ((ri : ℤ) - 1) = some (bj, rj) then w.w else 0) =
      (if bi = bj then blockA w n + leftPerturb bc.left w.w n hn + rightPerturb bc.right w.e n hn
        else 0) ri rj := by
  have h0 := bind_row_sum_eq hn (some bi) bc.left bc.right w.w 0 w.e bj ri rj
  simp only [Option.bind_some, Option.some.injEq, ite_self, add_zero, zero_smul, zero_add] at h0
  rw [ghostResolve_coe_row, ghostResolve_coe_row, add_comm, h0, blockA_def]

private theorem row_interior_above {R : Type*} [Semiring R] {m n : ℕ} (hn : 2 ≤ n)
    (bc : BoundaryConfig) (w : MooreRule R) {bi : Fin m} (h0 : bi.1 ≠ 0) (bj : Fin m)
    (ri rj : Fin n) :
    (if ghostResolve m n bc ((bi : ℤ) - 1) ((ri : ℤ) - 1) = some (bj, rj) then w.nw else 0) +
      (if ghostResolve m n bc ((bi : ℤ) - 1) (ri : ℤ) = some (bj, rj) then w.n else 0) +
      (if ghostResolve m n bc ((bi : ℤ) - 1) ((ri : ℤ) + 1) = some (bj, rj) then w.ne else 0) =
      (if bj.1 + 1 = bi.1 then
        blockC w n + leftPerturb bc.left w.nw n hn + rightPerturb bc.right w.ne n hn
       else 0) ri rj := by
  let ip : Fin m := ⟨bi.1 - 1, by omega⟩
  rw [show ((bi : ℤ) - 1) = (ip : ℤ) by dsimp [ip]; omega,
    ghostResolve_coe_row, ghostResolve_coe_row, ghostResolve_coe_row]
  have hsum := bind_row_sum_eq hn (some ip) bc.left bc.right w.nw w.n w.ne bj ri rj
  simp only [Option.bind_some, Option.some.injEq, ← blockC_def] at hsum
  have hiff : ip = bj ↔ bj.1 + 1 = bi.1 := by simp only [Fin.ext_iff, ip]; omega
  rw [hsum]; by_cases h : bj.1 + 1 = bi.1 <;> simp [hiff, h]

private theorem row_interior_below {R : Type*} [Semiring R] {m n : ℕ} (hn : 2 ≤ n)
    (bc : BoundaryConfig) (w : MooreRule R) {bi : Fin m} (hm' : bi.1 + 1 ≠ m) (bj : Fin m)
    (ri rj : Fin n) :
    (if ghostResolve m n bc ((bi : ℤ) + 1) ((ri : ℤ) + 1) = some (bj, rj) then w.se else 0) +
      (if ghostResolve m n bc ((bi : ℤ) + 1) (ri : ℤ) = some (bj, rj) then w.s else 0) +
      (if ghostResolve m n bc ((bi : ℤ) + 1) ((ri : ℤ) - 1) = some (bj, rj) then w.sw else 0) =
      (if bi.1 + 1 = bj.1 then
        blockB w n + leftPerturb bc.left w.sw n hn + rightPerturb bc.right w.se n hn
       else 0) ri rj := by
  let is : Fin m := ⟨bi.1 + 1, by omega⟩
  rw [show ((bi : ℤ) + 1) = (is : ℤ) by dsimp [is],
    ghostResolve_coe_row, ghostResolve_coe_row, ghostResolve_coe_row]
  have hsum := bind_row_sum_rev hn (some is) bc.left bc.right w.sw w.s w.se bj ri rj
  simp only [Option.bind_some, Option.some.injEq, ← blockB_def] at hsum
  have hiff : is = bj ↔ bi.1 + 1 = bj.1 := by simp only [Fin.ext_iff, is]
  rw [hsum]; by_cases h : bi.1 + 1 = bj.1 <;> simp [hiff, h]

private def horizVertBC (b1 b2 : BoundaryType) : BoundaryConfig :=
  ⟨b1, b2, b1, b2, .sides b1 b1, .sides b1 b1, .sides b2 b2, .sides b2 b2⟩

private theorem ghostResolve_horizVert_top {m n : ℕ} (b1 b2 : BoundaryType) {c : ℤ}
    (hc : -1 ≤ c ∧ c ≤ n) :
    ghostResolve m n (horizVertBC b1 b2) (-1) c =
      (axisResolve b1 m (-1)).bind fun i' ↦ (colResolve b1 b1 n c).map (i', ·) := by
  rw [colResolve_same]
  by_cases hcn : 0 ≤ c ∧ c < n
  · let j : Fin n := ⟨c.toNat, by omega⟩
    rw [show c = (j : ℤ) by dsimp [j]; omega, ghostResolve_top, axisResolve_coe]
    dsimp only [horizVertBC]; cases axisResolve b1 m (-1) <;> rfl
  · by_cases hm1 : c = -1
    · rw [hm1, ghostResolve_tl]; dsimp only [horizVertBC]; rw [cornerResolve_sides]
    · rw [show c = n by omega, ghostResolve_tr]
      dsimp only [horizVertBC]; rw [cornerResolve_sides]

private theorem ghostResolve_horizVert_bot {m n : ℕ} (b1 b2 : BoundaryType) {c : ℤ}
    (hc : -1 ≤ c ∧ c ≤ n) :
    ghostResolve m n (horizVertBC b1 b2) m c =
      (axisResolve b2 m m).bind fun i' ↦ (colResolve b2 b2 n c).map (i', ·) := by
  rw [colResolve_same]
  by_cases hcn : 0 ≤ c ∧ c < n
  · let j : Fin n := ⟨c.toNat, by omega⟩
    rw [show c = (j : ℤ) by dsimp [j]; omega, ghostResolve_bottom, axisResolve_coe]
    dsimp only [horizVertBC]; cases axisResolve b2 m m <;> rfl
  · by_cases hm1 : c = -1
    · rw [hm1, ghostResolve_bl]; dsimp only [horizVertBC]; rw [cornerResolve_sides]
    · rw [show c = n by omega, ghostResolve_br]
      dsimp only [horizVertBC]; rw [cornerResolve_sides]

private def horizVertSum {R : Type*} [Semiring R] {m n : ℕ} (hn : 2 ≤ n)
    (b1 b2 : BoundaryType) (w : MooreRule R) (bi bj : Fin m) : Matrix (Fin n) (Fin n) R :=
  (if bi.1 = 0 then
    if axisResolve b1 m (-1) = some bj then
      blockC w n + leftPerturb b1 w.nw n hn + rightPerturb b1 w.ne n hn else 0
   else if bj.1 + 1 = bi.1 then
    blockC w n + leftPerturb b1 w.nw n hn + rightPerturb b2 w.ne n hn else 0) +
  (if bi = bj then blockA w n + leftPerturb b1 w.w n hn + rightPerturb b2 w.e n hn else 0) +
  (if bi.1 + 1 = m then
    if axisResolve b2 m m = some bj then
      blockB w n + leftPerturb b2 w.sw n hn + rightPerturb b2 w.se n hn else 0
   else if bi.1 + 1 = bj.1 then
    blockB w n + leftPerturb b1 w.sw n hn + rightPerturb b2 w.se n hn else 0)

private theorem mooreStep_horizVert_entry {R : Type*} [Semiring R] {m n : ℕ} (hn : 2 ≤ n)
    (b1 b2 : BoundaryType) (w : MooreRule R) (bi bj : Fin m) (ri rj : Fin n) :
    mooreStep m n (horizVertBC b1 b2) w (Matrix.single bj rj 1) bi ri =
      horizVertSum hn b1 b2 w bi bj ri rj := by
  have hbi := bi.isLt; have hri := ri.isLt
  have htop :
      (if ghostResolve m n (horizVertBC b1 b2) ((bi : ℤ) - 1) ((ri : ℤ) - 1) = some (bj, rj)
        then w.nw else 0) +
      (if ghostResolve m n (horizVertBC b1 b2) ((bi : ℤ) - 1) (ri : ℤ) = some (bj, rj)
        then w.n else 0) +
      (if ghostResolve m n (horizVertBC b1 b2) ((bi : ℤ) - 1) ((ri : ℤ) + 1) = some (bj, rj)
        then w.ne else 0) =
      (if bi.1 = 0 then
        if axisResolve b1 m (-1) = some bj then
          blockC w n + leftPerturb b1 w.nw n hn + rightPerturb b1 w.ne n hn else 0
       else if bj.1 + 1 = bi.1 then
        blockC w n + leftPerturb b1 w.nw n hn + rightPerturb b2 w.ne n hn else 0) ri rj := by
    by_cases h0 : bi.1 = 0
    · rw [show ((bi : ℤ) - 1) = -1 by omega, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
        ghostResolve_horizVert_top b1 b2 ⟨by omega, by omega⟩,
        ghostResolve_horizVert_top b1 b2 ⟨by omega, by omega⟩,
        ghostResolve_horizVert_top b1 b2 ⟨by omega, by omega⟩,
        bind_row_sum_eq hn, ← blockC_def]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
      exact row_interior_above hn (horizVertBC b1 b2) w h0 bj ri rj
  have hbot :
      (if ghostResolve m n (horizVertBC b1 b2) ((bi : ℤ) + 1) ((ri : ℤ) + 1) = some (bj, rj)
        then w.se else 0) +
      (if ghostResolve m n (horizVertBC b1 b2) ((bi : ℤ) + 1) (ri : ℤ) = some (bj, rj)
        then w.s else 0) +
      (if ghostResolve m n (horizVertBC b1 b2) ((bi : ℤ) + 1) ((ri : ℤ) - 1) = some (bj, rj)
        then w.sw else 0) =
      (if bi.1 + 1 = m then
        if axisResolve b2 m m = some bj then
          blockB w n + leftPerturb b2 w.sw n hn + rightPerturb b2 w.se n hn else 0
       else if bi.1 + 1 = bj.1 then
        blockB w n + leftPerturb b1 w.sw n hn + rightPerturb b2 w.se n hn else 0) ri rj := by
    by_cases hm' : bi.1 + 1 = m
    · rw [show ((bi : ℤ) + 1) = m by omega, ite_eq_left_iff.mpr (fun h ↦ absurd hm' h),
        ghostResolve_horizVert_bot b1 b2 ⟨by omega, by omega⟩,
        ghostResolve_horizVert_bot b1 b2 ⟨by omega, by omega⟩,
        ghostResolve_horizVert_bot b1 b2 ⟨by omega, by omega⟩,
        bind_row_sum_rev hn, ← blockB_def]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm')]
      exact row_interior_below hn (horizVertBC b1 b2) w hm' bj ri rj
  have hmid :
      (if ghostResolve m n (horizVertBC b1 b2) (bi : ℤ) ((ri : ℤ) + 1) = some (bj, rj)
        then w.e else 0) +
      (if ghostResolve m n (horizVertBC b1 b2) (bi : ℤ) ((ri : ℤ) - 1) = some (bj, rj)
        then w.w else 0) =
      (if bi = bj then blockA w n + leftPerturb b1 w.w n hn + rightPerturb b2 w.e n hn
        else 0) ri rj := row_diag_sum hn (horizVertBC b1 b2) w bi bj ri rj
  dsimp only [horizVertSum]
  rw [mooreStep_single_row, Matrix.add_apply, Matrix.add_apply, ← htop, ← hmid, ← hbot]; ac_rfl

private theorem axisResolve_neg_one_eq_some_iff {m : ℕ} (hm : 2 ≤ m) (b : BoundaryType)
    (hb : b ≠ .adiabatic) (hp : b = .periodic → 3 ≤ m) (bj : Fin m) :
    axisResolve b m (-1) = some bj ↔
      (b = .reflexive ∧ bj.1 = 1) ∨ (b = .periodic ∧ bj.1 + 1 = m) := by
  have hbj := bj.isLt
  cases b
  · exact absurd rfl hb
  · simp
  · have := hp rfl; rw [axisResolve_neg_one_periodic (by omega)]
    simp [Option.some.injEq, Fin.ext_iff]; omega
  · rw [axisResolve_neg_one_reflexive (by omega)]
    simp [Option.some.injEq, Fin.ext_iff]; omega

private theorem axisResolve_length_eq_some_iff {m : ℕ} (hm : 2 ≤ m) (b : BoundaryType)
    (hp : b = .periodic → 3 ≤ m) (bj : Fin m) :
    axisResolve b m m = some bj ↔
      (b = .adiabatic ∧ bj.1 + 1 = m) ∨ (b = .reflexive ∧ bj.1 + 2 = m) ∨
        (b = .periodic ∧ bj.1 = 0) := by
  have hbj := bj.isLt
  cases b
  · rw [axisResolve_length_adiabatic (by omega)]
    simp [Option.some.injEq, Fin.ext_iff]; omega
  · simp
  · have := hp rfl; rw [axisResolve_length_periodic (by omega)]
    simp [Option.some.injEq, Fin.ext_iff]; omega
  · rw [axisResolve_length_reflexive (by omega)]
    simp [Option.some.injEq, Fin.ext_iff]; omega

private theorem ruleMatrix_horizVert_blocks {R : Type*} [CommSemiring R] {m n : ℕ} (hm : 2 ≤ m)
    (hn : 2 ≤ n) (b1 b2 : BoundaryType) (hb1 : b1 ≠ .adiabatic)
    (hp1 : b1 = .periodic → 3 ≤ m) (hp2 : b2 = .periodic → 3 ≤ m) (w : MooreRule R) :
    ruleMatrix m n (horizVertBC b1 b2) w =
      blockTridiagCorner m n
        (blockA w n + leftPerturb b1 w.w n hn + rightPerturb b2 w.e n hn)
        ((blockB w n + leftPerturb b1 w.sw n hn + rightPerturb b2 w.se n hn) +
          if b1 = .reflexive then
            blockC w n + leftPerturb b1 w.nw n hn + rightPerturb b1 w.ne n hn else 0)
        (blockC w n + leftPerturb b1 w.nw n hn + rightPerturb b2 w.ne n hn)
        (blockA w n + leftPerturb b1 w.w n hn + rightPerturb b2 w.e n hn)
        (blockB w n + leftPerturb b1 w.sw n hn + rightPerturb b2 w.se n hn)
        ((blockC w n + leftPerturb b1 w.nw n hn + rightPerturb b2 w.ne n hn) +
          if b2 = .reflexive then
            blockB w n + leftPerturb b2 w.sw n hn + rightPerturb b2 w.se n hn else 0)
        ((blockA w n + leftPerturb b1 w.w n hn + rightPerturb b2 w.e n hn) +
          if b2 = .adiabatic then
            blockB w n + leftPerturb b2 w.sw n hn + rightPerturb b2 w.se n hn else 0)
        (if b1 = .periodic then
          blockC w n + leftPerturb b1 w.nw n hn + rightPerturb b1 w.ne n hn else 0)
        (if b2 = .periodic then
          blockB w n + leftPerturb b2 w.sw n hn + rightPerturb b2 w.se n hn else 0) := by
  rw [ruleMatrix_eq_blockTridiagCorner_iff]
  intro bi bj ri rj
  rw [mooreStep_horizVert_entry hn]
  suffices h : horizVertSum hn b1 b2 w bi bj =
      blockTridiagBlocks m n
        (blockA w n + leftPerturb b1 w.w n hn + rightPerturb b2 w.e n hn)
        ((blockB w n + leftPerturb b1 w.sw n hn + rightPerturb b2 w.se n hn) +
          if b1 = .reflexive then
            blockC w n + leftPerturb b1 w.nw n hn + rightPerturb b1 w.ne n hn else 0)
        (blockC w n + leftPerturb b1 w.nw n hn + rightPerturb b2 w.ne n hn)
        (blockA w n + leftPerturb b1 w.w n hn + rightPerturb b2 w.e n hn)
        (blockB w n + leftPerturb b1 w.sw n hn + rightPerturb b2 w.se n hn)
        ((blockC w n + leftPerturb b1 w.nw n hn + rightPerturb b2 w.ne n hn) +
          if b2 = .reflexive then
            blockB w n + leftPerturb b2 w.sw n hn + rightPerturb b2 w.se n hn else 0)
        ((blockA w n + leftPerturb b1 w.w n hn + rightPerturb b2 w.e n hn) +
          if b2 = .adiabatic then
            blockB w n + leftPerturb b2 w.sw n hn + rightPerturb b2 w.se n hn else 0)
        (if b1 = .periodic then
          blockC w n + leftPerturb b1 w.nw n hn + rightPerturb b1 w.ne n hn else 0)
        (if b2 = .periodic then
          blockB w n + leftPerturb b2 w.sw n hn + rightPerturb b2 w.se n hn else 0) bi bj by
    rw [h]
  have hbi := bi.isLt; have hbj := bj.isLt
  dsimp only [horizVertSum]; rw [blockTridiagBlocks_def]
  by_cases hi0 : bi.1 = 0
  · have him : bi.1 + 1 ≠ m := by omega
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi0 h), ite_eq_left_iff.mpr (fun h ↦ absurd hi0 h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h him)]
    simp only [axisResolve_neg_one_eq_some_iff hm b1 hb1 hp1 bj]
    by_cases hj0 : bj.1 = 0
    · have hbi_eq : bi = bj := Fin.ext (by omega)
      have h1m : (1 : ℕ) ≠ m := by omega
      simp [hbi_eq, hj0, h1m]
    · have hbi_ne : bi ≠ bj := fun h ↦ hj0 (by rw [← h, hi0])
      by_cases hj1 : bj.1 = 1
      · have hnp : ¬(b1 = .periodic ∧ 2 = m) := fun ⟨hp, hm2⟩ ↦ by have := hp1 hp; omega
        by_cases hr : b1 = .reflexive <;> simp [hbi_ne, hi0, hj1, hnp, hr, add_comm]
      · have hsup : bi.1 + 1 ≠ bj.1 := by omega
        by_cases hjm : bj.1 + 1 = m <;> simp [hbi_ne, hsup, hj0, hj1, hjm]
  · by_cases him : bi.1 + 1 = m
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
        ite_eq_left_iff.mpr (fun h ↦ absurd him h), ite_eq_left_iff.mpr (fun h ↦ absurd him h)]
      simp only [axisResolve_length_eq_some_iff hm b2 hp2 bj]
      by_cases hjm : bj.1 + 1 = m
      · have hbi_eq : bi = bj := Fin.ext (by omega)
        have hmbj : m ≠ bj.1 := by omega
        have hjp : bj.1 + 2 ≠ m := by omega
        have hj0 : bj.1 ≠ 0 := by omega
        simp [hbi_eq, hjm, hmbj, hjp, hj0]
      · have hbi_ne : bi ≠ bj := fun h ↦ hjm (by rw [← h, him])
        by_cases hjp : bj.1 + 2 = m
        · have hsub : bj.1 + 1 = bi.1 := by omega
          have hbim : bi.1 ≠ m := by omega
          have hnp : ¬(b2 = .periodic ∧ bj.1 = 0) := fun ⟨hp, h0⟩ ↦ by have := hp2 hp; omega
          simp [hbi_ne, hsub, hjp, hbim, hnp]
        · have hsub : bj.1 + 1 ≠ bi.1 := by omega
          by_cases hj0 : bj.1 = 0
          · have h1i : (1 : ℕ) ≠ bi.1 := by omega
            have h1m : (1 : ℕ) ≠ m := by omega
            have h2m : (2 : ℕ) ≠ m := by omega
            simp [hbi_ne, hj0, h1i, h1m, h2m]
          · simp [hbi_ne, hsub, hjm, hjp, hj0]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h him), ite_eq_right_iff.mpr (fun h ↦ absurd h him)]
      by_cases hs : bj.1 + 1 = bi.1
      · have hne : bi ≠ bj := fun h ↦ by subst h; omega
        have hu : bi.1 + 1 ≠ bj.1 := by omega
        simp [hs, hne, hu]
      · by_cases hd : bj.1 = bi.1
        · have hbi_eq : bi = bj := Fin.ext hd.symm
          simp [hd, hbi_eq]
        · have hne : bi ≠ bj := fun h ↦ hd (congrArg Fin.val h).symm
          by_cases hu : bi.1 + 1 = bj.1 <;> simp [hs, hd, hne, hu]

/-- Block-tridiagonal form of `ruleMatrix m n phiBC w` for `2 ≤ m` and `2 ≤ n`. -/
theorem ruleMatrix_phiBC {R : Type*} [CommSemiring R] {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (w : MooreRule R) :
    ruleMatrix m n phiBC w =
      blockTridiagCorner m n (blockA1 w n hn) (blockB1 w n hn)
        (blockC1 w n hn) (blockA1 w n hn) (blockB1 w n hn)
        (blockD1 w n hn) (blockA1 w n hn) 0 0 := by
  have hbc : phiBC = horizVertBC .null .reflexive := phiBC_def
  rw [hbc, ruleMatrix_horizVert_blocks hm hn .null .reflexive (by decide) (by simp) (by simp)]
  dsimp only [leftPerturb, rightPerturb]
  simp only [reduceCtorEq, ↓reduceIte, add_zero, blockA1_def, blockB1_def, blockC1_def,
    blockD1_def, add_smul]
  congr 1; ext i j; simp only [Matrix.add_apply, add_assoc, add_left_comm, add_comm]

/-- Corner-perturbed block-tridiagonal form of `ruleMatrix m n psiBC w` for `3 ≤ m` and
`2 ≤ n`. -/
theorem ruleMatrix_psiBC {R : Type*} [CommSemiring R] {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n)
    (w : MooreRule R) :
    ruleMatrix m n psiBC w =
      blockTridiagCorner m n (blockAnp w n hn) (blockBnp w n hn)
        (blockCnp w n hn) (blockAnp w n hn) (blockBnp w n hn)
        (blockCnp w n hn) (blockAnp w n hn) 0 (blockDnp w n hn) := by
  have hbc : psiBC = horizVertBC .null .periodic := psiBC_def
  rw [hbc, ruleMatrix_horizVert_blocks (by omega) hn .null .periodic (by decide) (by simp)
    (fun _ ↦ hm)]
  dsimp only [leftPerturb, rightPerturb]
  simp only [reduceCtorEq, ↓reduceIte, add_zero, blockAnp_def, blockBnp_def, blockCnp_def,
    blockDnp_def]
  congr 1; ext i j; simp only [Matrix.add_apply, add_assoc, add_left_comm, add_comm]

/-- Block-tridiagonal form of `ruleMatrix m n tauBC w` for `2 ≤ m` and `2 ≤ n`. -/
theorem ruleMatrix_tauBC {R : Type*} [CommSemiring R] {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (w : MooreRule R) :
    ruleMatrix m n tauBC w =
      blockTridiagCorner m n (blockAna w n hn) (blockBna w n hn)
        (blockCna w n hn) (blockAna w n hn) (blockBna w n hn)
        (blockCna w n hn) (blockDna w n hn) 0 0 := by
  have hbc : tauBC = horizVertBC .null .adiabatic := tauBC_def
  rw [hbc, ruleMatrix_horizVert_blocks hm hn .null .adiabatic (by decide) (by simp) (by simp)]
  dsimp only [leftPerturb, rightPerturb]
  simp only [reduceCtorEq, ↓reduceIte, add_zero, blockAna_def, blockBna_def, blockCna_def,
    blockDna_def, add_smul]
  congr 1; ext i j; simp only [Matrix.add_apply, add_assoc, add_left_comm]

/-- Block-tridiagonal form of `ruleMatrix m n sigmaBC w` for `2 ≤ m` and `2 ≤ n` (with
bottom-right block `blockDra` and zero bottom-left block). -/
theorem ruleMatrix_sigmaBC {R : Type*} [CommSemiring R] {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (w : MooreRule R) :
    ruleMatrix m n sigmaBC w =
      blockTridiagCorner m n (blockAra w n hn) (blockEra w n hn)
        (blockCra w n hn) (blockAra w n hn) (blockBra w n hn)
        (blockCra w n hn) (blockDra w n hn) 0 0 := by
  have hbc : sigmaBC = horizVertBC .reflexive .adiabatic := sigmaBC_def
  rw [hbc, ruleMatrix_horizVert_blocks hm hn .reflexive .adiabatic (by decide) (by simp)
    (by simp)]
  dsimp only [leftPerturb, rightPerturb]
  simp only [reduceCtorEq, ↓reduceIte, add_zero, blockAra_def, blockBra_def, blockCra_def,
    blockDra_def, blockEra_def, add_smul]
  congr 1 <;> (ext i j; simp only [Matrix.add_apply, add_assoc, add_left_comm, add_comm])

/-- Repaired corner-perturbed block-tridiagonal form of `ruleMatrix m n lambdaBC w` for `3 ≤ m`
and `2 ≤ n` (with top-left block `blockArp` and top superdiagonal block `blockErp`). -/
theorem ruleMatrix_lambdaBC {R : Type*} [CommSemiring R] {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n)
    (w : MooreRule R) :
    ruleMatrix m n lambdaBC w =
      blockTridiagCorner m n (blockArp w n hn) (blockErp w n hn)
        (blockCrp w n hn) (blockArp w n hn) (blockBrp w n hn)
        (blockCrp w n hn) (blockArp w n hn) 0 (blockDrp w n hn) := by
  have hbc : lambdaBC = horizVertBC .reflexive .periodic := lambdaBC_def
  rw [hbc, ruleMatrix_horizVert_blocks (by omega) hn .reflexive .periodic (by decide) (by simp)
    (fun _ ↦ hm)]
  dsimp only [leftPerturb, rightPerturb]
  simp only [reduceCtorEq, ↓reduceIte, add_zero, blockArp_def, blockBrp_def, blockCrp_def,
    blockDrp_def, blockErp_def, add_smul]
  congr 1 <;> (ext i j; simp only [Matrix.add_apply, add_assoc, add_left_comm, add_comm])

/-- Corner-perturbed block-tridiagonal form of `ruleMatrix m n xiBC w` for `3 ≤ m` and `2 ≤ n`. -/
theorem ruleMatrix_xiBC {R : Type*} [CommSemiring R] {m n : ℕ} (hm : 3 ≤ m) (hn : 2 ≤ n)
    (w : MooreRule R) :
    ruleMatrix m n xiBC w =
      blockTridiagCorner m n (blockApa w n hn) (blockBpa w n hn)
        (blockCpa w n hn) (blockApa w n hn) (blockBpa w n hn)
        (blockCpa w n hn) (blockDpa w n hn) (blockEpa w n hn) 0 := by
  have hbc : xiBC = horizVertBC .periodic .adiabatic := xiBC_def
  rw [hbc, ruleMatrix_horizVert_blocks (by omega) hn .periodic .adiabatic (by decide) (fun _ ↦ hm)
    (by simp)]
  dsimp only [leftPerturb, rightPerturb]
  simp only [reduceCtorEq, ↓reduceIte, add_zero, blockApa_def, blockBpa_def, blockCpa_def,
    blockDpa_def, blockEpa_def, add_smul]
  congr 1; ext i j; simp only [Matrix.add_apply, add_assoc, add_left_comm]

/-- Block-tridiagonal form of `ruleMatrix m n phi180BC w` for `2 ≤ m` and `2 ≤ n`, proved via
`180°` rotation conjugacy from `ruleMatrix_phiBC`. -/
theorem ruleMatrix_phi180BC {R : Type*} [CommSemiring R] {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (w : MooreRule R) :
    ruleMatrix m n phi180BC w =
      blockTridiagCorner m n (blockA3 w n hn) (blockD3 w n hn)
        (blockC3 w n hn) (blockA3 w n hn) (blockB3 w n hn)
        (blockC3 w n hn) (blockA3 w n hn) 0 0 := by
  rw [← ruleMatrix_phi180BC_eq_rot180_phiBC, ruleMatrix_phiBC hm hn w.rot180,
    blockTridiagCorner_submatrix_rev hm, rot180Mat_blockA1, rot180Mat_blockB1,
    rot180Mat_blockC1, rot180Mat_blockD1, rot180Mat_zero]

private theorem phi90_top_sum {R : Type*} [Semiring R] {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (w : MooreRule R) (bi bj : Fin m) (ri rj : Fin n) :
    (if ghostResolve m n phi90BC ((bi : ℤ) - 1) ((ri : ℤ) - 1) = some (bj, rj) then w.nw else 0) +
      (if ghostResolve m n phi90BC ((bi : ℤ) - 1) (ri : ℤ) = some (bj, rj) then w.n else 0) +
      (if ghostResolve m n phi90BC ((bi : ℤ) - 1) ((ri : ℤ) + 1) = some (bj, rj)
        then w.ne else 0) =
      (if bi.1 = 0 then
        if bj.1 = 1 then w.nw • unitMat R (firstIdx n hn) (secondIdx n hn) else 0
       else if bj.1 + 1 = bi.1 then blockC2 w n hn else 0) ri rj := by
  have hbi := bi.isLt; have hri := ri.isLt
  by_cases h0 : bi.1 = 0
  · rw [show ((bi : ℤ) - 1) = -1 by omega, ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
      ghostResolve_top, phi90BC_top, axisResolve_neg_one_null, Option.map_none]
    have hne0 : ghostResolve m n phi90BC (-1) ((ri : ℤ) + 1) = none := by
      by_cases hrlast : ri.1 + 1 = n
      · rw [show ((ri : ℤ) + 1) = n by omega, ghostResolve_tr, phi90BC_tr,
          cornerResolve_sides, axisResolve_neg_one_null]; rfl
      · let js : Fin n := ⟨ri.1 + 1, by omega⟩
        rw [show ((ri : ℤ) + 1) = (js : ℤ) by dsimp [js], ghostResolve_top, phi90BC_top,
          axisResolve_neg_one_null]; rfl
    rw [hne0]
    by_cases hr0 : ri.1 = 0
    · rw [show ((ri : ℤ) - 1) = -1 by omega, ghostResolve_tl, phi90BC_tl, cornerResolve_sides,
        axisResolve_neg_one_reflexive (by omega), axisResolve_neg_one_reflexive (by omega)]
      by_cases hbj1 : bj.1 = 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbj1 h), smul_unitMat_apply, val_firstIdx,
          val_secondIdx]
        simp [Fin.ext_iff, hr0, hbj1, eq_comm]
      · simp [Fin.ext_iff, hbj1, eq_comm]
    · let jp : Fin n := ⟨ri.1 - 1, by omega⟩
      rw [show ((ri : ℤ) - 1) = (jp : ℤ) by dsimp [jp]; omega, ghostResolve_top, phi90BC_top,
        axisResolve_neg_one_null]
      by_cases hbj1 : bj.1 = 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hbj1 h), smul_unitMat_apply, val_firstIdx]
        simp [hr0]
      · simp [hbj1]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0), row_interior_above hn phi90BC w h0 bj ri rj,
      phi90BC_left, phi90BC_right]
    dsimp only [leftPerturb, rightPerturb]; rw [add_zero, ← blockC2_def]

private theorem phi90_bot_sum {R : Type*} [Semiring R] {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (w : MooreRule R) (bi bj : Fin m) (ri rj : Fin n) :
    (if ghostResolve m n phi90BC ((bi : ℤ) + 1) ((ri : ℤ) + 1) = some (bj, rj) then w.se else 0) +
      (if ghostResolve m n phi90BC ((bi : ℤ) + 1) (ri : ℤ) = some (bj, rj) then w.s else 0) +
      (if ghostResolve m n phi90BC ((bi : ℤ) + 1) ((ri : ℤ) - 1) = some (bj, rj)
        then w.sw else 0) =
      (if bi.1 + 1 = m then if bj.1 + 2 = m then blockB2 w n hn else 0
       else if bi.1 + 1 = bj.1 then blockB2 w n hn else 0) ri rj := by
  have hbi := bi.isLt; have hri := ri.isLt
  by_cases hm' : bi.1 + 1 = m
  · have hrow : ∀ c : ℤ, -1 ≤ c ∧ c ≤ n →
        ghostResolve m n phi90BC m c =
          (some (⟨m - 2, by omega⟩ : Fin m)).bind fun i' ↦
            (colResolve .reflexive .null n c).map (i', ·) := by
      intro c hc; rw [Option.bind_some]
      by_cases hcn : 0 ≤ c ∧ c < n
      · let j : Fin n := ⟨c.toNat, by omega⟩
        rw [show c = (j : ℤ) by dsimp [j]; omega, ghostResolve_bottom, phi90BC_bottom,
          axisResolve_length_reflexive (by omega), colResolve_coe]; rfl
      · by_cases hm1 : c = -1
        · rw [hm1, ghostResolve_bl, phi90BC_bl, cornerResolve_sides,
            axisResolve_length_reflexive (by omega)]
          dsimp only [colResolve]; split_ifs <;> first | rfl | (exfalso; omega)
        · rw [show c = n by omega, ghostResolve_br, phi90BC_br, cornerResolve_sides,
            axisResolve_length_null]
          dsimp only [colResolve]
          split_ifs <;> first | (rw [axisResolve_length_null]; rfl) | (exfalso; omega)
    rw [show ((bi : ℤ) + 1) = m by omega, ite_eq_left_iff.mpr (fun h ↦ absurd hm' h),
      hrow _ ⟨by omega, by omega⟩, hrow _ ⟨by omega, by omega⟩, hrow _ ⟨by omega, by omega⟩,
      bind_row_sum_rev hn]
    dsimp only [leftPerturb, rightPerturb]; rw [add_zero, ← blockB_def, ← blockB2_def]
    have hiff : (some (⟨m - 2, by omega⟩ : Fin m) = some bj) ↔ bj.1 + 2 = m := by
      simp only [Option.some.injEq, Fin.ext_iff]; omega
    by_cases h : bj.1 + 2 = m <;> simp [hiff, h]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm'), row_interior_below hn phi90BC w hm' bj ri rj,
      phi90BC_left, phi90BC_right]
    dsimp only [leftPerturb, rightPerturb]; rw [add_zero, ← blockB2_def]

/-- Block-tridiagonal form of `ruleMatrix m n phi90BC w` for `2 ≤ m` and `2 ≤ n`. -/
theorem ruleMatrix_phi90BC {R : Type*} [CommSemiring R] {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (w : MooreRule R) :
    ruleMatrix m n phi90BC w =
      blockTridiagCorner m n (blockA2 w n hn) (blockF2 w n hn)
        (blockC2 w n hn) (blockA2 w n hn) (blockB2 w n hn)
        (blockD2 w n hn) (blockA2 w n hn) 0 0 := by
  rw [ruleMatrix_eq_blockTridiagCorner_iff]
  intro bi bj ri rj
  have hmid := row_diag_sum hn phi90BC w bi bj ri rj
  rw [phi90BC_left, phi90BC_right] at hmid
  dsimp only [leftPerturb, rightPerturb] at hmid
  rw [add_zero, ← blockA2_def] at hmid
  have hblk :
      ((if bi.1 = 0 then
          if bj.1 = 1 then w.nw • unitMat R (firstIdx n hn) (secondIdx n hn) else 0
        else if bj.1 + 1 = bi.1 then blockC2 w n hn else 0) +
       (if bi = bj then blockA2 w n hn else 0) +
       (if bi.1 + 1 = m then if bj.1 + 2 = m then blockB2 w n hn else 0
        else if bi.1 + 1 = bj.1 then blockB2 w n hn else 0)) =
      blockTridiagBlocks m n (blockA2 w n hn) (blockF2 w n hn)
        (blockC2 w n hn) (blockA2 w n hn) (blockB2 w n hn)
        (blockD2 w n hn) (blockA2 w n hn) 0 0 bi bj := by
    have hbi := bi.isLt; have hbj := bj.isLt
    rw [blockTridiagBlocks_def]
    by_cases hi0 : bi.1 = 0
    · have him : bi.1 + 1 ≠ m := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi0 h), ite_eq_left_iff.mpr (fun h ↦ absurd hi0 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h him)]
      by_cases hj0 : bj.1 = 0
      · have hbi_eq : bi = bj := Fin.ext (by omega)
        simp [hbi_eq, hj0]
      · have hbi_ne : bi ≠ bj := fun h ↦ hj0 (by rw [← h, hi0])
        by_cases hj1 : bj.1 = 1
        · simp only [hbi_ne, hi0, hj1, ↓reduceIte, add_zero, zero_add, Nat.one_ne_zero,
            blockB2_def, blockF2_def, add_smul]
          ext i j; simp only [Matrix.add_apply, add_left_comm]
        · have hsup : bi.1 + 1 ≠ bj.1 := by omega
          simp [hbi_ne, hsup, hj0, hj1]
    · by_cases him : bi.1 + 1 = m
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
          ite_eq_left_iff.mpr (fun h ↦ absurd him h), ite_eq_left_iff.mpr (fun h ↦ absurd him h)]
        by_cases hjm : bj.1 + 1 = m
        · have hbi_eq : bi = bj := Fin.ext (by omega)
          have hne_m : m ≠ bj.1 := by omega
          have hjp : bj.1 + 2 ≠ m := by omega
          simp [hbi_eq, hjm, hne_m, hjp]
        · have hbi_ne : bi ≠ bj := fun h ↦ hjm (by rw [← h, him])
          by_cases hjp : bj.1 + 2 = m
          · have hsub : bj.1 + 1 = bi.1 := by omega
            have hbi_ne_m : bi.1 ≠ m := by omega
            simp only [hbi_ne, hsub, hjp, hbi_ne_m, ↓reduceIte, add_zero,
              blockB2_def, blockC2_def, blockD2_def, add_smul]
            ext i j; simp only [Matrix.add_apply, add_assoc, add_left_comm]
          · have hsub : bj.1 + 1 ≠ bi.1 := by omega
            simp [hbi_ne, hsub, hjm, hjp]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
          ite_eq_right_iff.mpr (fun h ↦ absurd h him),
          ite_eq_right_iff.mpr (fun h ↦ absurd h him)]
        by_cases hs : bj.1 + 1 = bi.1
        · have hne : bi ≠ bj := fun h ↦ by subst h; omega
          have hu : bi.1 + 1 ≠ bj.1 := by omega
          simp [hs, hne, hu]
        · by_cases hd : bj.1 = bi.1
          · have hbi_eq : bi = bj := Fin.ext hd.symm
            simp [hd, hbi_eq]
          · have hne : bi ≠ bj := fun h ↦ hd (congrArg Fin.val h).symm
            by_cases hu : bi.1 + 1 = bj.1 <;> simp [hs, hd, hne, hu]
  rw [← hblk, Matrix.add_apply, Matrix.add_apply,
    ← phi90_top_sum hm hn, ← hmid, ← phi90_bot_sum hm hn, mooreStep_single_row]
  ac_rfl

/-- Block-tridiagonal form of `ruleMatrix m n phi270BC w` for `2 ≤ m` and `2 ≤ n`, proved via
`180°` rotation conjugacy from `ruleMatrix_phi90BC`. -/
theorem ruleMatrix_phi270BC {R : Type*} [CommSemiring R] {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (w : MooreRule R) :
    ruleMatrix m n phi270BC w =
      blockTridiagCorner m n (blockA4 w n hn) (blockD4 w n hn)
        (blockC4 w n hn) (blockA4 w n hn) (blockB4 w n hn)
        (blockF4 w n hn) (blockA4 w n hn) 0 0 := by
  rw [← ruleMatrix_phi270BC_eq_rot180_phi90BC, ruleMatrix_phi90BC hm hn w.rot180,
    blockTridiagCorner_submatrix_rev hm, rot180Mat_blockA2, rot180Mat_blockB2,
    rot180Mat_blockC2, rot180Mat_blockD2, rot180Mat_blockF2, rot180Mat_zero]

end RuleMatrixTheorems

end Papers.arxiv_2406_06195
