/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Bracci, Eva A. Gallardo-Gutiérrez,
   "Invariant subspaces for finite index shifts in Hardy spaces", arXiv:2411.01933,
   https://arxiv.org/abs/2411.01933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01933.SingularRank
public import Papers.arxiv_2411_01933.BeurlingLax

/-!
# Structure Theorem for Shift-Invariant Subspaces

Section 6 (Theorem 6.1) and Remark 3.17 of Bracci and Gallardo-Gutiérrez, *Invariant subspaces
for finite index shifts in Hardy spaces*, `arXiv:2411.01933`: every closed $S$-invariant
subspace $N \subseteq \mathbb{H} = \bigoplus_{j=1}^d H^2(\mathbb{D})$ with Beurling–Lax matrix
$A \in \mathcal{M}_\infty(d \times d)$ coincides with $\mathcal{N}_A$ when $\det A \not\equiv 0$
and with $\mathcal{N}_{A, J}$ when $\det A \equiv 0$ of rank $1 \le k < d$ and $J$ is a good
multi-index of $\hat A$. In particular, $\mathcal{N}_{A, J}$ is independent of the choice of $J$.

All proofs use standard Lean axioms only.

## Main declarations

- `Papers.arxiv_2411_01933.rowSpanClosure_eq_subspaceNA`: general non-singular identity
  `rowSpanClosure A = subspaceNA A` whenever `A.det ≠ 0`.
- `Papers.arxiv_2411_01933.rowSpanClosure_eq_subspaceNAJ`: general singular identity
  `rowSpanClosure A = subspaceNAJ A J` whenever `HasMatrixRank A k` ($1 \le k < d$) and `J` is
  a good multi-index of $\hat A$.
- `Papers.arxiv_2411_01933.subspaceNAJ_eq_of_isGoodMultiIndex`: Remark 3.17 (independence of
  $\mathcal{N}_{A, J}$ from the choice of good multi-index $J$).
- `Papers.arxiv_2411_01933.structure_theorem_det_ne_zero`: Theorem 6.1, non-singular case.
- `Papers.arxiv_2411_01933.structure_theorem_det_eq_zero`: Theorem 6.1, singular case.
-/

public section
noncomputable section

namespace Papers.arxiv_2411_01933

open Complex DeBrangesRovnyak Filter Matrix Metric Set Submodule TauCeti Topology

/-! ### 1. Shared helpers for `rowSpanClosure`, `analyticToeplitz`, and bordered determinants -/

private lemma isShiftInvariant_pow {d : ℕ} {M : Submodule ℂ (HardySum d)}
    (hM : IsShiftInvariant M) (n : ℕ) {F : HardySum d} (hF : F ∈ M) :
    (shiftOp d ^ n) F ∈ M := by
  induction n with
  | zero => simpa using hF
  | succ n ih =>
    rw [pow_succ']
    exact (isShiftInvariant_iff.mp hM).2 _ ih

private lemma mulOp_comp_shiftOp_pow (d : ℕ) (g : HInfty) (n : ℕ) :
    mulOp d g ∘L (shiftOp d ^ n) = (shiftOp d ^ n) ∘L mulOp d g := by
  induction n with
  | zero =>
    refine ContinuousLinearMap.ext fun F ↦ ?_
    simp
  | succ n ih =>
    refine ContinuousLinearMap.ext fun F ↦ ?_
    calc mulOp d g ((shiftOp d ^ (n + 1)) F)
        = mulOp d g (shiftOp d ((shiftOp d ^ n) F)) := by rw [pow_succ']; rfl
      _ = shiftOp d (mulOp d g ((shiftOp d ^ n) F)) :=
          congrArg (fun L : HardySum d →L[ℂ] HardySum d ↦ L _) (mulOp_comp_shiftOp d g)
      _ = shiftOp d ((shiftOp d ^ n) (mulOp d g F)) :=
          congrArg (shiftOp d) (congrArg (fun L : HardySum d →L[ℂ] HardySum d ↦ L F) ih)
      _ = (shiftOp d ^ (n + 1)) (mulOp d g F) := by rw [pow_succ']; rfl

private lemma isShiftInvariant_rowSpanClosure {d : ℕ} (A : MatrixHInfty d d) :
    IsShiftInvariant (rowSpanClosure A) := by
  refine isShiftInvariant_iff.mpr ⟨by rw [rowSpanClosure_def]; exact isClosed_topologicalClosure _,
    ?_⟩
  have hle : rowSpanClosure A ≤ (rowSpanClosure A).comap (shiftOp d).toLinearMap := by
    rw [rowSpanClosure_def]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage (shiftOp d).continuous)
    rintro _ ⟨n, j, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    change shiftOp d ((shiftOp d ^ n) (matrixRow A j)) ∈ _
    have hpow : shiftOp d ((shiftOp d ^ n) (matrixRow A j)) =
        (shiftOp d ^ (n + 1)) (matrixRow A j) := by
      rw [pow_succ']; rfl
    rw [hpow]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n + 1, j, rfl⟩)
  exact fun F hF ↦ hle hF

private lemma matrixRow_mem_rowSpanClosure {d : ℕ} (A : MatrixHInfty d d) (j : Fin d) :
    matrixRow A j ∈ rowSpanClosure A := by
  rw [rowSpanClosure_def]
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, j, by simp⟩)

private lemma rowSpanClosure_le_of_isShiftInvariant {d : ℕ} {B : MatrixHInfty d d}
    {M : Submodule ℂ (HardySum d)} (hM : IsShiftInvariant M)
    (hrows : ∀ j : Fin d, matrixRow B j ∈ M) :
    rowSpanClosure B ≤ M := by
  rw [rowSpanClosure_def]
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (isShiftInvariant_iff.mp hM).1
  rintro _ ⟨n, j, rfl⟩
  exact isShiftInvariant_pow hM n (hrows j)

private lemma matrixRow_eq_mulOp_reducedMatrix {d : ℕ} (A : MatrixHInfty d d) (j : Fin d) :
    matrixRow A j = mulOp d (matrixInnerGcd A) (matrixRow (reducedMatrix A) j) := by
  refine WithLp.ofLp_injective 2 (funext fun k ↦ ?_)
  rw [matrixRow_apply, mulOp_apply, matrixRow_apply, ← hInftyToHardy_mul,
    ← matrix_eq_matrixInnerGcd_mul_reducedMatrix A j k]

private lemma rowSpanClosure_eq_map_reducedMatrix {d : ℕ} (A : MatrixHInfty d d) :
    rowSpanClosure A =
      (rowSpanClosure (reducedMatrix A)).map (mulOp d (matrixInnerGcd A)).toLinearMap := by
  apply le_antisymm
  · refine rowSpanClosure_le_of_isShiftInvariant
      ((isShiftInvariant_rowSpanClosure (reducedMatrix A)).map_mulOp_of_isInner
        (isInnerElement_matrixInnerGcd A)) fun j ↦ ?_
    exact ⟨matrixRow (reducedMatrix A) j, matrixRow_mem_rowSpanClosure _ j,
      (matrixRow_eq_mulOp_reducedMatrix A j).symm⟩
  · rw [Submodule.map_le_iff_le_comap, rowSpanClosure_def]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((isShiftInvariant_iff.mp (isShiftInvariant_rowSpanClosure A)).1.preimage
        (mulOp d (matrixInnerGcd A)).continuous)
    rintro _ ⟨n, j, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    change mulOp d (matrixInnerGcd A) ((shiftOp d ^ n) (matrixRow (reducedMatrix A) j)) ∈
      rowSpanClosure A
    have hcomm : mulOp d (matrixInnerGcd A) ((shiftOp d ^ n) (matrixRow (reducedMatrix A) j)) =
        (shiftOp d ^ n) (mulOp d (matrixInnerGcd A) (matrixRow (reducedMatrix A) j)) :=
      congrArg (fun L : HardySum d →L[ℂ] HardySum d ↦ L _)
        (mulOp_comp_shiftOp_pow d (matrixInnerGcd A) n)
    rw [hcomm, ← matrixRow_eq_mulOp_reducedMatrix A j, rowSpanClosure_def]
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, j, rfl⟩)

private lemma h2Mul_matrixRow_mem_rowSpanClosure {d : ℕ} (B : MatrixHInfty d d) (j : Fin d)
    (g : TauCeti.HardySpace) :
    WithLp.toLp 2 (fun k ↦ DeBrangesRovnyak.analyticToeplitz (B j k) g) ∈ rowSpanClosure B := by
  have hrow : WithLp.toLp 2 (fun k ↦ hInftyToHardy (B j k)) ∈ rowSpanClosure B := by
    rw [← matrixRow_def]
    exact matrixRow_mem_rowSpanClosure B j
  exact mul_hInfty_mem_of_isShiftInvariant (isShiftInvariant_rowSpanClosure B) hrow g

private lemma analyticToeplitz_sum {ι : Type*} (s : Finset ι) (u : ι → HInfty)
    (f : TauCeti.HardySpace) :
    DeBrangesRovnyak.analyticToeplitz (∑ i ∈ s, u i) f =
      ∑ i ∈ s, DeBrangesRovnyak.analyticToeplitz (u i) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, analyticToeplitz_add, add_apply, ih]

private lemma diskFunction_finset_sum {ι : Type*} (s : Finset ι)
    (g : ι → TauCeti.HardySpace) {z : ℂ} (hz : ‖z‖ < 1) :
    (∑ i ∈ s, g i).diskFunction z = ∑ i ∈ s, (g i).diskFunction z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HardySpace.diskFunction_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HardySpace.diskFunction_add _ _ hz, ih]

/-- Column-zero Laplace expansion of a bordered matrix over a commutative ring: if `N` has
top-left entry `a`, remaining top row `f`, remaining left column `b`, and bottom-right block `B`,
then `N.det = a * B.det - ∑ j, b j * (B.updateRow j f).det`. -/
private lemma det_bordered_eq_sub_sum {R : Type*} [CommRing R] {k : ℕ}
    (N : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (a : R) (f b : Fin k → R)
    (B : Matrix (Fin k) (Fin k) R)
    (h00 : N 0 0 = a) (h0s : ∀ m : Fin k, N 0 m.succ = f m)
    (hs0 : ∀ j : Fin k, N j.succ 0 = b j)
    (hss : ∀ j m : Fin k, N j.succ m.succ = B j m) :
    N.det = a * B.det - ∑ j : Fin k, b j * (B.updateRow j f).det := by
  rw [Matrix.det_succ_column_zero N, Fin.sum_univ_succ]
  have hsub0 : N.submatrix (0 : Fin (k + 1)).succAbove Fin.succ = B := by
    ext j m
    simp [hss j m]
  simp only [Fin.val_zero, pow_zero, one_mul, h00, hsub0]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hs0 j]
  cases k with
  | zero => exact j.elim0
  | succ n =>
    have hP : (-1 : R) ^ (j : ℕ) * (N.submatrix j.succ.succAbove Fin.succ).det =
        (B.updateRow j f).det := by
      rw [Matrix.det_succ_row_zero (N.submatrix j.succ.succAbove Fin.succ),
        Matrix.det_succ_row (B.updateRow j f) j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have h0j : j.succ.succAbove (0 : Fin (n + 1)) = 0 := by
        rw [Fin.succAbove_of_castSucc_lt]
        · rfl
        · exact Fin.succ_pos j
      have hPm : (N.submatrix j.succ.succAbove Fin.succ) 0 m = f m := by
        simp only [Matrix.submatrix_apply, h0j]
        exact h0s m
      have hsub_eq :
          (N.submatrix j.succ.succAbove Fin.succ).submatrix Fin.succ m.succAbove =
            (B.updateRow j f).submatrix j.succAbove m.succAbove := by
        ext r t
        simp only [Matrix.submatrix_apply, Fin.succ_succAbove_succ,
          Matrix.updateRow_ne (Fin.succAbove_ne j r)]
        exact hss (j.succAbove r) (m.succAbove t)
      rw [hPm, hsub_eq, Matrix.updateRow_self, pow_add]
      ring
    calc (-1 : R) ^ (j.succ : ℕ) * b j * (N.submatrix j.succ.succAbove Fin.succ).det
        = -(b j * ((-1 : R) ^ (j : ℕ) * (N.submatrix j.succ.succAbove Fin.succ).det)) := by
          rw [Fin.val_succ, pow_succ]
          ring
      _ = -(b j * (B.updateRow j f).det) := by rw [hP]

/-- Cramer identity on `rankSubspace A k`: for every `F ∈ rankSubspace A k`, every
$k \times k$ submatrix $\hat A^{S, J}$, and every column $c$,
$(\det \hat A^{S, J}) F_c = \sum_{j=1}^k \hat a_{S(j), c} L_{\hat A^{S, J}, j, J}(F)$. -/
private lemma cramer_of_mem_rankSubspace {d k : ℕ} {A : MatrixHInfty d d}
    (hA : HasMatrixRank A k) {J S : StrictlyInc k d}
    {F : HardySum d} (hF : F ∈ rankSubspace A k) (c : Fin d) :
    DeBrangesRovnyak.analyticToeplitz ((reducedMatrix A).submatrix S J).det (F.ofLp c) =
      ∑ j : Fin k, DeBrangesRovnyak.analyticToeplitz (reducedMatrix A (S j) c)
        (detOp ((reducedMatrix A).submatrix S J) j J F) := by
  apply sub_eq_zero.mp
  rw [← HardySpace.eqOn_diskFunction_zero_iff]
  intro z hz
  have hw : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  change (DeBrangesRovnyak.analyticToeplitz ((reducedMatrix A).submatrix S J).det (F.ofLp c) -
    ∑ j : Fin k, DeBrangesRovnyak.analyticToeplitz (reducedMatrix A (S j) c)
      (detOp ((reducedMatrix A).submatrix S J) j J F)).diskFunction z = 0
  rw [HardySpace.diskFunction_sub _ _ hw, diskFunction_analyticToeplitz _ _ hw,
    diskFunction_finset_sum _ _ hw]
  let Bz : Matrix (Fin k) (Fin k) ℂ := matrixEval ((reducedMatrix A).submatrix S J) z
  let N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
    (augmentedEval A F z).submatrix (Fin.cons (0 : Fin (d + 1)) (Fin.succ ∘ S)) (Fin.cons c J)
  have hN_det : N.det = 0 := by
    by_contra hne
    have hrank_N : N.rank = k + 1 := by
      rw [Matrix.rank_of_isUnit N ((Matrix.isUnit_iff_isUnit_det N).mpr
        (isUnit_iff_ne_zero.mpr hne)), Fintype.card_fin]
    have hle1 : N.rank ≤ (augmentedEval A F z).rank :=
      Matrix.rank_submatrix_le (augmentedEval A F z)
        (Fin.cons (0 : Fin (d + 1)) (Fin.succ ∘ S)) (Fin.cons c J)
    have hle2 : (augmentedEval A F z).rank ≤ k :=
      ((mem_rankSubspace_iff_rank_eq hA).mp hF).1 z hz
    omega
  have hdet_eq := det_bordered_eq_sub_sum N ((F.ofLp c).diskFunction z)
    (fun m ↦ (F.ofLp (J m)).diskFunction z)
    (fun j ↦ Complex.evalHInftyDisc (reducedMatrix A (S j) c) z) Bz
    (by simp [N])
    (fun m ↦ by simp [N])
    (fun j ↦ by simp [N])
    (fun j m ↦ by simp [N, Bz])
  rw [hN_det] at hdet_eq
  have hBz_det : Bz.det = Complex.evalHInftyDisc ((reducedMatrix A).submatrix S J).det z :=
    det_matrixEval ((reducedMatrix A).submatrix S J) hz
  have hsum_eq :
      ∑ j : Fin k, (DeBrangesRovnyak.analyticToeplitz (reducedMatrix A (S j) c)
        (detOp ((reducedMatrix A).submatrix S J) j J F)).diskFunction z =
      ∑ j : Fin k, Complex.evalHInftyDisc (reducedMatrix A (S j) c) z *
        (Bz.updateRow j (fun m ↦ (F.ofLp (J m)).diskFunction z)).det := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [diskFunction_analyticToeplitz _ _ hw, diskFunction_detOp _ _ _ _ hz]
  rw [hsum_eq, ← hBz_det, mul_comm]
  exact hdet_eq.symm

/-! ### 2. Case A: Non-singular matrices ($\det A \not\equiv 0$) -/

/-- General non-singular structure identity: for every $A \in \mathcal{M}_\infty(d \times d)$
($d \ge 1$) with $\det A \not\equiv 0$, the closed $S$-invariant subspace generated by the rows
of $A$ coincides with $\mathcal{N}_A$. -/
theorem rowSpanClosure_eq_subspaceNA {d : ℕ} (hd : 1 ≤ d) {A : MatrixHInfty d d}
    (hdet : A.det ≠ 0) :
    rowSpanClosure A = subspaceNA A := by
  let Ahat := reducedMatrix A
  let φ := detInnerPart A
  let W : Submodule ℂ (HardySum d) := rowSpanClosure Ahat
  let Z : Submodule ℂ (HardySum d) :=
    ⨅ j : Fin d, (innerRange φ).comap (detOpFull Ahat j).toLinearMap
  have hdet_hat : Ahat.det ≠ 0 := det_reducedMatrix_ne_zero_iff.mpr hdet
  have hφ : Complex.IsInnerElement φ := isInnerElement_detInnerPart hdet
  have hZ : IsShiftInvariant Z :=
    isShiftInvariant_of_isDetSpace hφ (isDetSpace_subspaceNA_unscaled hd A)
  have hW_eq_Z : W = Z := by
    apply le_antisymm
    · refine rowSpanClosure_le_of_isShiftInvariant hZ fun m ↦ ?_
      rw [Submodule.mem_iInf]
      intro j
      rw [Submodule.mem_comap]
      change detOpFull Ahat j (matrixRow Ahat m) ∈ innerRange φ
      rw [detOpFull_def, detOp_of_hInfty Ahat j (strictlyIncRefl d) (g := Ahat m)
        (fun k ↦ matrixRow_apply Ahat m k)]
      by_cases hmj : m = j
      · subst hmj
        rw [Matrix.updateRow_eq_self]
        have hne : hInftyToHardy Ahat.det ≠ 0 := mt hInftyToHardy_eq_zero_iff.mp hdet_hat
        refine mem_innerRange_iff.mpr ⟨outerPart (hInftyToHardy Ahat.det), ?_⟩
        rw [show φ = innerPart (hInftyToHardy Ahat.det) from detInnerPart_def A]
        exact (eq_mul_innerPart_outerPart hne).symm
      · have h0 : (Ahat.updateRow j (Ahat m)).det = 0 :=
          Matrix.det_zero_of_row_eq hmj (by
            ext c
            simp [Matrix.updateRow_ne hmj, Matrix.updateRow_self])
        rw [h0, hInftyToHardy_zero]
        exact (innerRange φ).zero_mem
    · let O := outerPartHInfty Ahat.det
      have hO : TauCeti.IsOuterHardy (hInftyToHardy O) := isOuterHardy_outerPartHInfty hdet_hat
      have hfac : Ahat.det = φ * O := by
        rw [show φ = innerPart (hInftyToHardy Ahat.det) from detInnerPart_def A]
        exact eq_innerPart_mul_outerPartHInfty hdet_hat
      have hmap_le : Z.map (mulOp d O).toLinearMap ≤ W := by
        rintro _ ⟨F, hFZ, rfl⟩
        have hF_mem : ∀ j : Fin d, ∃ g : TauCeti.HardySpace,
            DeBrangesRovnyak.analyticToeplitz φ g = detOpFull Ahat j F := fun j ↦ by
          have hj : F ∈ (innerRange φ).comap (detOpFull Ahat j).toLinearMap :=
            (Submodule.mem_iInf _).mp hFZ j
          exact mem_innerRange_iff.mp hj
        choose g hg using hF_mem
        have hmul_eq : mulOp d O F =
            ∑ j : Fin d, WithLp.toLp 2 (fun m ↦ DeBrangesRovnyak.analyticToeplitz (Ahat j m)
              (g j)) := by
          refine WithLp.ofLp_injective 2 (funext fun m ↦ ?_)
          rw [mulOp_apply, WithLp.ofLp_sum, Finset.sum_apply]
          apply (isometry_analyticToeplitz_of_isInner hφ).injective
          have hLHS : DeBrangesRovnyak.analyticToeplitz φ
              (DeBrangesRovnyak.analyticToeplitz O (F.ofLp m)) =
              DeBrangesRovnyak.analyticToeplitz Ahat.det (F.ofLp m) := by
            rw [← ContinuousLinearMap.comp_apply, ← analyticToeplitz_mul, ← hfac]
          have hRHS : DeBrangesRovnyak.analyticToeplitz φ
              (∑ j : Fin d, DeBrangesRovnyak.analyticToeplitz (Ahat j m) (g j)) =
              DeBrangesRovnyak.analyticToeplitz Ahat.det (F.ofLp m) := by
            rw [map_sum]
            calc ∑ j : Fin d, DeBrangesRovnyak.analyticToeplitz φ
                    (DeBrangesRovnyak.analyticToeplitz (Ahat j m) (g j))
                = ∑ j : Fin d, DeBrangesRovnyak.analyticToeplitz (Ahat j m)
                    (DeBrangesRovnyak.analyticToeplitz φ (g j)) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [← ContinuousLinearMap.comp_apply, ← analyticToeplitz_mul, mul_comm φ,
                    analyticToeplitz_mul, ContinuousLinearMap.comp_apply]
              _ = ∑ j : Fin d, DeBrangesRovnyak.analyticToeplitz (Ahat j m)
                    (detOpFull Ahat j F) := by
                  refine Finset.sum_congr rfl fun j _ ↦ by rw [hg j]
              _ = ∑ j : Fin d, ∑ k : Fin d,
                    DeBrangesRovnyak.analyticToeplitz (Ahat.adjugate k j * Ahat j m)
                      (F.ofLp k) := by
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [detOpFull_apply, map_sum]
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  rw [← ContinuousLinearMap.comp_apply, ← analyticToeplitz_mul, mul_comm (Ahat j m)]
              _ = ∑ k : Fin d, ∑ j : Fin d,
                    DeBrangesRovnyak.analyticToeplitz (Ahat.adjugate k j * Ahat j m)
                      (F.ofLp k) := Finset.sum_comm
              _ = ∑ k : Fin d,
                    DeBrangesRovnyak.analyticToeplitz
                      (∑ j : Fin d, Ahat.adjugate k j * Ahat j m) (F.ofLp k) := by
                  refine Finset.sum_congr rfl fun k _ ↦ (analyticToeplitz_sum _ _ _).symm
              _ = ∑ k : Fin d,
                    DeBrangesRovnyak.analyticToeplitz (if k = m then Ahat.det else 0)
                      (F.ofLp k) := by
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  have hkm : ∑ j : Fin d, Ahat.adjugate k j * Ahat j m =
                      if k = m then Ahat.det else 0 := by
                    have h := congrArg (fun M : MatrixHInfty d d ↦ M k m)
                      (Matrix.adjugate_mul Ahat)
                    simpa [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply] using h
                  rw [hkm]
              _ = DeBrangesRovnyak.analyticToeplitz Ahat.det (F.ofLp m) := by
                  rw [Finset.sum_eq_single m]
                  · simp
                  · intro k _ hkm; simp [hkm]
                  · intro hm; exact absurd (Finset.mem_univ m) hm
          exact hLHS.trans hRHS.symm
        change mulOp d O F ∈ W
        rw [hmul_eq]
        exact Submodule.sum_mem W fun j _ ↦ h2Mul_matrixRow_mem_rowSpanClosure Ahat j (g j)
      rw [← topologicalClosure_map_mulOp_outer hZ hO]
      exact Submodule.topologicalClosure_minimal _ hmap_le
        (isShiftInvariant_iff.mp (isShiftInvariant_rowSpanClosure Ahat)).1
  rw [rowSpanClosure_eq_map_reducedMatrix A, subspaceNA_def]
  exact congrArg (Submodule.map (mulOp d (matrixInnerGcd A)).toLinearMap) hW_eq_Z

/-! ### 3. Case B: Singular matrices ($1 \le \mathrm{rank}\, A < d$) and Remark 3.17 -/

private lemma matrixRow_reducedMatrix_mem_rankSubspace {d k : ℕ} {A : MatrixHInfty d d}
    (hA : HasMatrixRank A k) (m : Fin d) :
    matrixRow (reducedMatrix A) m ∈ rankSubspace A k := by
  have hAhat : HasMatrixRank (reducedMatrix A) k := (hasMatrixRank_reducedMatrix_iff A).mpr hA
  rw [mem_rankSubspace_iff]
  intro S J'
  rw [detOp_of_hInfty (minorBorderMatrix A S J') 0 J'
    (g := fun c ↦ reducedMatrix A m (J' c)) (fun c ↦ matrixRow_apply (reducedMatrix A) m (J' c))]
  have hupd : (minorBorderMatrix A S J').updateRow 0 (fun c ↦ reducedMatrix A m (J' c)) =
      (reducedMatrix A).submatrix (Fin.cons m S) J' := by
    ext i c
    cases i using Fin.cases with
    | zero => simp [Matrix.updateRow_self]
    | succ i' => simp
  rw [hupd, hInftyToHardy_eq_zero_iff, hInfty_eq_zero_iff_eval_zero]
  intro z hz
  rw [← det_matrixEval _ hz]
  have hsub : matrixEval ((reducedMatrix A).submatrix (Fin.cons m S) J') z =
      (matrixEval (reducedMatrix A) z).submatrix (Fin.cons m S) J' := by
    ext i c; simp
  rw [hsub]
  by_contra hne
  have hrank : ((matrixEval (reducedMatrix A) z).submatrix (Fin.cons m S) J').rank = k + 1 := by
    rw [Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hne)), Fintype.card_fin]
  have hle1 := Matrix.rank_submatrix_le (matrixEval (reducedMatrix A) z) (Fin.cons m S) J'
  have hle2 := (hasMatrixRank_iff.mp hAhat).1 z hz
  omega

private lemma detOp_matrixRow_mem_innerRange_goodMinorGcd {d k : ℕ} {A : MatrixHInfty d d}
    {J : StrictlyInc k d} (hJ : IsGoodMultiIndex A J)
    (S : {S : StrictlyInc k d // S ∈ goodRowSet A J}) (j : Fin k) (m : Fin d) :
    detOp ((reducedMatrix A).submatrix S.1 J) j J (matrixRow (reducedMatrix A) m) ∈
      innerRange (goodMinorGcd A J) := by
  classical
  let Ahat := reducedMatrix A
  rw [detOp_of_hInfty (Ahat.submatrix S.1 J) j J (g := fun c ↦ Ahat m (J c))
    (fun c ↦ matrixRow_apply Ahat m (J c))]
  let f : Fin k → Fin d := Function.update (S.1 : Fin k → Fin d) j m
  have hupd : (Ahat.submatrix S.1 J).updateRow j (fun c ↦ Ahat m (J c)) = Ahat.submatrix f J := by
    ext i c
    by_cases hij : i = j
    · subst hij; simp [f, Matrix.updateRow_self]
    · simp [f, hij]
  rw [hupd]
  by_cases hdet0 : (Ahat.submatrix f J).det = 0
  · rw [hdet0, hInftyToHardy_zero]
    exact (innerRange (goodMinorGcd A J)).zero_mem
  · have hf_inj : Function.Injective f := by
      intro a b hab
      by_contra hne
      apply hdet0
      exact Matrix.det_zero_of_row_eq hne (funext fun c ↦ by simp [hab])
    let s : Finset (Fin d) := Finset.univ.image f
    have hs_card : s.card = k := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
    let S' : StrictlyInc k d := s.orderEmbOfFin hs_card
    have hrange : Set.range f = Set.range S' := by
      ext x
      simp [S', s, Finset.range_orderEmbOfFin]
    have hσ_ex : ∀ i : Fin k, ∃ i' : Fin k, S' i' = f i := fun i ↦ by
      have hm : f i ∈ Set.range S' := hrange ▸ Set.mem_range_self i
      exact hm
    choose σf hσf using hσ_ex
    have hσ_inj : Function.Injective σf := fun a b h ↦
      hf_inj (by rw [← hσf a, ← hσf b, h])
    let σ : Equiv.Perm (Fin k) :=
      Equiv.ofBijective σf ((Finite.injective_iff_bijective).mp hσ_inj)
    have hsub : Ahat.submatrix f J = (Ahat.submatrix S' J).submatrix σ id := by
      refine Matrix.ext fun i c ↦ ?_
      simp only [Matrix.submatrix_apply, id_eq]
      change Ahat (f i) (J c) = Ahat (S' (σf i)) (J c)
      rw [hσf i]
    have hdet_sign :
        (Ahat.submatrix f J).det =
          ((Equiv.Perm.sign σ : ℤ) : HInfty) * (Ahat.submatrix S' J).det := by
      rw [hsub, Matrix.det_permute]
    have hS'_det_ne : (Ahat.submatrix S' J).det ≠ 0 := by
      intro h0
      apply hdet0
      rw [hdet_sign, h0, mul_zero]
    have hS'_mem : S' ∈ goodRowSet A J := mem_goodRowSet_iff.mpr hS'_det_ne
    have hgcd := isInnerGcd_iff.mp (isInnerGcd_goodMinorGcd hJ)
    have hS'_ne : hInftyToHardy (Ahat.submatrix S' J).det ≠ 0 :=
      mt hInftyToHardy_eq_zero_iff.mp hS'_det_ne
    have hmem_S' : hInftyToHardy (Ahat.submatrix S' J).det ∈ innerRange (goodMinorGcd A J) :=
      (innerDivides_innerPart_iff hS'_ne hgcd.1).mp (hgcd.2.1 ⟨S', hS'_mem⟩)
    rw [hdet_sign]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
    · rw [h1]; simpa using hmem_S'
    · rw [hm1]
      simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      have hneg : hInftyToHardy ((-1 : HInfty) * (Ahat.submatrix S' J).det) =
          -(hInftyToHardy (Ahat.submatrix S' J).det) := by
        have hsub0 : (-1 : HInfty) * (Ahat.submatrix S' J).det =
            (0 : HInfty) - (Ahat.submatrix S' J).det := by ring
        rw [hsub0, hInftyToHardy_sub, hInftyToHardy_zero, zero_sub]
      rw [hneg]
      exact (innerRange (goodMinorGcd A J)).neg_mem hmem_S'

/-- General singular structure identity: for every $A \in \mathcal{M}_\infty(d \times d)$ of rank
$k$ with $1 \le k < d$ and every good multi-index $J$ of $\hat A$, the closed $S$-invariant
subspace generated by the rows of $A$ coincides with $\mathcal{N}_{A, J}$. -/
theorem rowSpanClosure_eq_subspaceNAJ {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A : MatrixHInfty d d} (hA : HasMatrixRank A k)
    {J : StrictlyInc k d} (hJ : IsGoodMultiIndex A J) :
    rowSpanClosure A = subspaceNAJ A J := by
  classical
  let Ahat := reducedMatrix A
  let ι := {S : StrictlyInc k d // S ∈ goodRowSet A J}
  let φJ := goodMinorGcd A J
  let W : Submodule ℂ (HardySum d) := rowSpanClosure Ahat
  let T : Submodule ℂ (HardySum d) :=
    (⨅ (S : ι) (j : Fin k),
      (innerRange φJ).comap (detOp (Ahat.submatrix S.1 J) j J).toLinearMap) ⊓
      rankSubspace A k
  have hφJ : Complex.IsInnerElement φJ := isInnerElement_goodMinorGcd hJ
  have hT : IsShiftInvariant T := by
    have hL := isShiftInvariant_iff.mp
      (isShiftInvariant_of_isDetSpace hφJ
        (isDetSpace_subspaceNAJ_left hk1 (le_of_lt hkd) hJ))
    have hR := isShiftInvariant_iff.mp (isShiftInvariant_rankSubspace hk1 hkd hA)
    exact isShiftInvariant_iff.mpr ⟨hL.1.inter hR.1, fun F hF ↦ ⟨hL.2 F hF.1, hR.2 F hF.2⟩⟩
  have hW_eq_T : W = T := by
    apply le_antisymm
    · refine rowSpanClosure_le_of_isShiftInvariant hT fun m ↦ ?_
      refine ⟨?_, matrixRow_reducedMatrix_mem_rankSubspace hA m⟩
      rw [SetLike.mem_coe, Submodule.mem_iInf]
      intro S
      rw [Submodule.mem_iInf]
      intro j
      exact detOp_matrixRow_mem_innerRange_goodMinorGcd hJ S j m
    · let φS : ι → HInfty := fun S ↦ innerPart (hInftyToHardy (Ahat.submatrix S.1 J).det)
      let OS : ι → HInfty := fun S ↦ outerPartHInfty (Ahat.submatrix S.1 J).det
      let TS : ι → Submodule ℂ (HardySum d) := fun S ↦
        (⨅ j : Fin k, (innerRange (φS S)).comap
          (detOp (Ahat.submatrix S.1 J) j J).toLinearMap) ⊓ rankSubspace A k
      have hS_det_ne (S : ι) : (Ahat.submatrix S.1 J).det ≠ 0 := mem_goodRowSet_iff.mp S.2
      have hφS_in (S : ι) : Complex.IsInnerElement (φS S) :=
        isInnerElement_innerPart (mt hInftyToHardy_eq_zero_iff.mp (hS_det_ne S))
      have hTS_inv (S : ι) : IsShiftInvariant (TS S) := by
        have hbrick (j : Fin k) :
            IsShiftInvariant ((innerRange (φS S)).comap
              (detOp (Ahat.submatrix S.1 J) j J).toLinearMap) :=
          isShiftInvariant_comap_detOp (Ahat.submatrix S.1 J) j J
            (isClosed_innerRange (hφS_in S)) (fun _ hf ↦ hardyShift_mem_innerRange (φS S) hf)
        have hL_cl : IsClosed
            ((⨅ j : Fin k, (innerRange (φS S)).comap
              (detOp (Ahat.submatrix S.1 J) j J).toLinearMap :
                Submodule ℂ (HardySum d)) : Set (HardySum d)) := by
          have heq : ((⨅ j : Fin k, (innerRange (φS S)).comap
              (detOp (Ahat.submatrix S.1 J) j J).toLinearMap :
                Submodule ℂ (HardySum d)) : Set (HardySum d)) =
              ⋂ j : Fin k, (((innerRange (φS S)).comap
                (detOp (Ahat.submatrix S.1 J) j J).toLinearMap :
                  Submodule ℂ (HardySum d)) : Set (HardySum d)) := by
            ext F; simp
          rw [heq]
          exact isClosed_iInter fun j ↦ (isShiftInvariant_iff.mp (hbrick j)).1
        have hL_shift : ∀ F ∈ ⨅ j : Fin k, (innerRange (φS S)).comap
            (detOp (Ahat.submatrix S.1 J) j J).toLinearMap,
            shiftOp d F ∈ ⨅ j : Fin k, (innerRange (φS S)).comap
              (detOp (Ahat.submatrix S.1 J) j J).toLinearMap := by
          intro F hF
          rw [Submodule.mem_iInf] at hF ⊢
          exact fun j ↦ (isShiftInvariant_iff.mp (hbrick j)).2 F (hF j)
        have hR := isShiftInvariant_iff.mp (isShiftInvariant_rankSubspace hk1 hkd hA)
        exact isShiftInvariant_iff.mpr ⟨hL_cl.inter hR.1, fun F hF ↦ ⟨hL_shift F hF.1, hR.2 F hF.2⟩⟩
      -- Step 1: `TS S ≤ W` for every `S ∈ goodRowSet A J`.
      have hTS_le_W (S : ι) : TS S ≤ W := by
        have hOS : TauCeti.IsOuterHardy (hInftyToHardy (OS S)) :=
          isOuterHardy_outerPartHInfty (hS_det_ne S)
        have hfac : (Ahat.submatrix S.1 J).det = φS S * OS S :=
          eq_innerPart_mul_outerPartHInfty (hS_det_ne S)
        have hmap_le : (TS S).map (mulOp d (OS S)).toLinearMap ≤ W := by
          rintro _ ⟨F, hFTS, rfl⟩
          have hF_mem : ∀ j : Fin k, ∃ g : TauCeti.HardySpace,
              DeBrangesRovnyak.analyticToeplitz (φS S) g =
                detOp (Ahat.submatrix S.1 J) j J F := fun j ↦ by
            have hj : F ∈ (innerRange (φS S)).comap
                (detOp (Ahat.submatrix S.1 J) j J).toLinearMap :=
              (Submodule.mem_iInf _).mp hFTS.1 j
            exact mem_innerRange_iff.mp hj
          choose g hg using hF_mem
          have hmul_eq : mulOp d (OS S) F =
              ∑ j : Fin k, WithLp.toLp 2 (fun c ↦
                DeBrangesRovnyak.analyticToeplitz (Ahat (S.1 j) c) (g j)) := by
            refine WithLp.ofLp_injective 2 (funext fun c ↦ ?_)
            rw [mulOp_apply, WithLp.ofLp_sum, Finset.sum_apply]
            apply (isometry_analyticToeplitz_of_isInner (hφS_in S)).injective
            rw [← ContinuousLinearMap.comp_apply, ← analyticToeplitz_mul, ← hfac,
              cramer_of_mem_rankSubspace hA hFTS.2 c, map_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← hg j, ← ContinuousLinearMap.comp_apply, ← analyticToeplitz_mul,
              mul_comm (Ahat (S.1 j) c) (φS S), analyticToeplitz_mul,
              ContinuousLinearMap.comp_apply]
          change mulOp d (OS S) F ∈ W
          rw [hmul_eq]
          exact Submodule.sum_mem W fun j _ ↦
            h2Mul_matrixRow_mem_rowSpanClosure Ahat (S.1 j) (g j)
        rw [← topologicalClosure_map_mulOp_outer (hTS_inv S) hOS]
        exact Submodule.topologicalClosure_minimal _ hmap_le
          (isShiftInvariant_iff.mp (isShiftInvariant_rowSpanClosure Ahat)).1
      -- Step 2: `T ≤ P := (⨆ S, TS S).topologicalClosure ≤ W` via Corollary 5.2 and Lemma 2.3.
      let P : Submodule ℂ (HardySum d) := (⨆ S : ι, TS S).topologicalClosure
      have hP_le_W : P ≤ W :=
        Submodule.topologicalClosure_minimal _ (iSup_le hTS_le_W)
          (isShiftInvariant_iff.mp (isShiftInvariant_rowSpanClosure Ahat)).1
      have hP_inv : IsShiftInvariant P := by
        refine isShiftInvariant_iff.mpr ⟨Submodule.isClosed_topologicalClosure _, ?_⟩
        have hle : P ≤ P.comap (shiftOp d).toLinearMap :=
          Submodule.topologicalClosure_minimal _
            (iSup_le fun S F hF ↦ Submodule.le_topologicalClosure _
              (le_iSup TS S ((isShiftInvariant_iff.mp (hTS_inv S)).2 F hF)))
            ((Submodule.isClosed_topologicalClosure _).preimage (shiftOp d).continuous)
        exact fun F hF ↦ hle hF
      have hT_le_P : T ≤ P := by
        rw [le_iff_inf_hInftySubmodule_le hT hP_inv]
        rintro F ⟨hFT, hFinf⟩
        have hgcd := isInnerGcd_iff.mp (isInnerGcd_goodMinorGcd hJ)
        have hθ_ex : ∀ S : ι, ∃ u : HInfty, Complex.IsInnerElement u ∧ φS S = φJ * u := fun S ↦
          (innerDivides_iff.mp (hgcd.2.1 S)).2.2
        choose θ hθ_in hθ_eq using hθ_ex
        have hι_ne : Nonempty ι :=
          let ⟨S₀, hS₀⟩ := isGoodMultiIndex_iff.mp hJ
          ⟨⟨S₀, mem_goodRowSet_iff.mpr hS₀⟩⟩
        have hθ_gcd : IsInnerGcd θ 1 := by
          rw [isInnerGcd_iff]
          refine ⟨isInnerElement_one, fun S ↦ InnerDivides.one_left (hθ_in S), fun ψ hψ ↦ ?_⟩
          obtain ⟨S₀⟩ := hι_ne
          have hψ_in : Complex.IsInnerElement ψ := (innerDivides_iff.mp (hψ S₀)).1
          have hdvd_all : ∀ S : ι, InnerDivides (φJ * ψ) (φS S) := fun S ↦ by
            rcases (innerDivides_iff.mp (hψ S)).2.2 with ⟨u, hu, hu_eq⟩
            exact innerDivides_iff.mpr ⟨isInnerElement_mul hφJ hψ_in, hφS_in S, u, hu, by
              rw [hθ_eq S, hu_eq, mul_assoc]⟩
          rcases (innerDivides_iff.mp (hgcd.2.2 (φJ * ψ) hdvd_all)).2.2 with ⟨v, hv, hv_eq⟩
          have h1 : φJ * 1 = φJ * (ψ * v) := by rw [mul_one, ← mul_assoc, ← hv_eq]
          exact innerDivides_iff.mpr
            ⟨hψ_in, isInnerElement_one, v, hv, mul_left_cancel_of_isInner hφJ h1⟩
        have hmul_TS (S : ι) : mulOp d (θ S) F ∈ TS S := by
          refine ⟨?_, mulOp_mem_rankSubspace (θ S) hFT.2⟩
          rw [SetLike.mem_coe, Submodule.mem_iInf]
          intro j
          rw [Submodule.mem_comap]
          change detOp (Ahat.submatrix S.1 J) j J (mulOp d (θ S) F) ∈ innerRange (φS S)
          rw [detOp_mulOp]
          have hmem_S := (Submodule.mem_iInf _).mp hFT.1 S
          have hmem_φJ := (Submodule.mem_iInf _).mp hmem_S j
          rcases mem_innerRange_iff.mp hmem_φJ with ⟨h, hh⟩
          change DeBrangesRovnyak.analyticToeplitz φJ h = detOp (Ahat.submatrix S.1 J) j J F at hh
          rw [← hh, ← ContinuousLinearMap.comp_apply, ← analyticToeplitz_mul, mul_comm (θ S) φJ,
            ← hθ_eq S]
          exact mem_innerRange_iff.mpr ⟨h, rfl⟩
        have hmul_P (S : ι) : mulOp d (θ S) F ∈ P :=
          Submodule.le_topologicalClosure _ (le_iSup TS S (hmul_TS S))
        have hfin_ι : Finite ι := by
          have : Finite (StrictlyInc k d) :=
            Finite.of_injective (fun e : StrictlyInc k d ↦ (e : Fin k → Fin d))
              DFunLike.coe_injective
          infer_instance
        let _ : Fintype ι := Fintype.ofFinite ι
        let m := Fintype.card ι
        have hm_ne : NeZero m := ⟨Fintype.card_ne_zero⟩
        let e : Fin m ≃ ι := (Fintype.equivFin ι).symm
        have hθe_gcd : IsInnerGcd (fun i : Fin m ↦ θ (e i)) 1 := by
          rw [isInnerGcd_iff]
          refine ⟨isInnerElement_one, fun i ↦ InnerDivides.one_left (hθ_in (e i)), fun ψ hψ ↦ ?_⟩
          exact (isInnerGcd_iff.mp hθ_gcd).2.2 ψ fun S ↦ by simpa using hψ (e.symm S)
        obtain ⟨hseq, hhseq⟩ := exists_seq_sum_mul_tendsto_gcd (m := m)
          (φs := fun i ↦ θ (e i)) (fun i ↦ hθ_in (e i)) hθe_gcd
        rw [SetLike.mem_coe, mem_hInftySubmodule_iff] at hFinf
        choose f hf using hFinf
        let LF : TauCeti.HardySpace →L[ℂ] HardySum d :=
          ∑ c : Fin d, (singleHardy d c).comp (DeBrangesRovnyak.analyticToeplitz (f c))
        have hLF_apply (g : TauCeti.HardySpace) :
            LF g = WithLp.toLp 2 (fun c ↦ DeBrangesRovnyak.analyticToeplitz (f c) g) := by
          refine WithLp.ofLp_injective 2 (funext fun c ↦ ?_)
          dsimp only [LF]
          simp [WithLp.ofLp_sum]
        have hLF_one : LF (hInftyToHardy 1) = F := by
          rw [hLF_apply, hInftyToHardy_one]
          refine WithLp.ofLp_injective 2 (funext fun c ↦ ?_)
          change DeBrangesRovnyak.analyticToeplitz (f c) (TauCeti.hardyBasis 0) = F.ofLp c
          rw [← hInftyToHardy_def, ← hf c]
        have hLF_term (i : Fin m) (g : TauCeti.HardySpace) :
            LF (DeBrangesRovnyak.analyticToeplitz (θ (e i)) g) ∈ P := by
          have ha_mem : WithLp.toLp 2 (fun c ↦ hInftyToHardy (θ (e i) * f c)) ∈ P := by
            have heq : WithLp.toLp 2 (fun c ↦ hInftyToHardy (θ (e i) * f c)) =
                mulOp d (θ (e i)) F := by
              refine WithLp.ofLp_injective 2 (funext fun c ↦ ?_)
              rw [mulOp_apply, hf c]
              change hInftyToHardy (θ (e i) * f c) =
                DeBrangesRovnyak.analyticToeplitz (θ (e i)) (hInftyToHardy (f c))
              rw [hInftyToHardy_mul]
            rw [heq]
            exact hmul_P (e i)
          have hterm_eq : LF (DeBrangesRovnyak.analyticToeplitz (θ (e i)) g) =
              WithLp.toLp 2 (fun c ↦ DeBrangesRovnyak.analyticToeplitz (θ (e i) * f c) g) := by
            rw [hLF_apply]
            refine WithLp.ofLp_injective 2 (funext fun c ↦ ?_)
            change DeBrangesRovnyak.analyticToeplitz (f c)
                (DeBrangesRovnyak.analyticToeplitz (θ (e i)) g) =
              DeBrangesRovnyak.analyticToeplitz (θ (e i) * f c) g
            rw [← ContinuousLinearMap.comp_apply, ← analyticToeplitz_mul, mul_comm (f c)]
          rw [hterm_eq]
          exact mul_hInfty_mem_of_isShiftInvariant hP_inv ha_mem g
        have hseq_mem (n : ℕ) :
            LF (∑ i : Fin m, DeBrangesRovnyak.analyticToeplitz (θ (e i)) (hseq n i)) ∈ P := by
          rw [map_sum]
          exact Submodule.sum_mem P fun i _ ↦ hLF_term i (hseq n i)
        have htend : Tendsto
            (fun n ↦ LF (∑ i : Fin m, DeBrangesRovnyak.analyticToeplitz (θ (e i)) (hseq n i)))
            atTop (𝓝 F) := by
          rw [← hLF_one]
          exact (LF.continuous.tendsto (hInftyToHardy 1)).comp hhseq
        exact (isShiftInvariant_iff.mp hP_inv).1.mem_of_tendsto htend
          (Filter.Eventually.of_forall hseq_mem)
      exact hT_le_P.trans hP_le_W
  rw [rowSpanClosure_eq_map_reducedMatrix A, subspaceNAJ_def]
  exact congrArg (Submodule.map (mulOp d (matrixInnerGcd A)).toLinearMap) hW_eq_T

/-- **Remark 3.17** (`arXiv:2411.01933`): for any singular matrix $A \in \mathcal{M}_\infty
(d \times d)$ of rank $1 \le k < d$, the subspace $\mathcal{N}_{A, J}$ does not depend on the
choice of good multi-index $J$ of $\hat A$. -/
theorem subspaceNAJ_eq_of_isGoodMultiIndex {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {A : MatrixHInfty d d} (hA : HasMatrixRank A k)
    {J J' : StrictlyInc k d} (hJ : IsGoodMultiIndex A J) (hJ' : IsGoodMultiIndex A J') :
    subspaceNAJ A J = subspaceNAJ A J' :=
  (rowSpanClosure_eq_subspaceNAJ hk1 hkd hA hJ).symm.trans
    (rowSpanClosure_eq_subspaceNAJ hk1 hkd hA hJ')

/-- **Theorem 6.1** (`Thm:subspace-includL`, `arXiv:2411.01933`, non-singular case): if $N$ is a
closed $S$-invariant subspace of $\mathbb{H}$ with Beurling–Lax matrix $A$ satisfying
$\det A \not\equiv 0$, then $N = \mathcal{N}_A$. -/
theorem structure_theorem_det_ne_zero {d : ℕ} (hd : 1 ≤ d)
    {N : Submodule ℂ (HardySum d)} {A : MatrixHInfty d d}
    (hBL : IsBeurlingLaxMatrix N A) (hdet : A.det ≠ 0) :
    N = subspaceNA A :=
  (isBeurlingLaxMatrix_iff.mp hBL).2.2.trans (rowSpanClosure_eq_subspaceNA hd hdet)

/-- **Theorem 6.1** (`Thm:subspace-includL`, `arXiv:2411.01933`, singular case): if $N$ is a
closed $S$-invariant subspace of $\mathbb{H}$ with Beurling–Lax matrix $A$ of rank
$1 \le k < d$ and $J$ is a good multi-index of $\hat A$, then $N = \mathcal{N}_{A, J}$. -/
theorem structure_theorem_det_eq_zero {d k : ℕ} (hk1 : 1 ≤ k) (hkd : k < d)
    {N : Submodule ℂ (HardySum d)} {A : MatrixHInfty d d}
    (hBL : IsBeurlingLaxMatrix N A) (hA : HasMatrixRank A k)
    {J : StrictlyInc k d} (hJ : IsGoodMultiIndex A J) :
    N = subspaceNAJ A J :=
  (isBeurlingLaxMatrix_iff.mp hBL).2.2.trans (rowSpanClosure_eq_subspaceNAJ hk1 hkd hA hJ)

end Papers.arxiv_2411_01933

end
end
