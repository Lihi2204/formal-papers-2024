module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Tsuzuki, Kentaro Ohki, "Low-rank
   approximated Kalman filter using Oja's principal component flow for discrete-time linear
   systems", arXiv:2407.05675, https://arxiv.org/abs/2407.05675v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.UnitDiskStability
public import Papers.arxiv_2407_05675.LowRankReduction
public import Papers.arxiv_2407_05675.LowRankRiccati

import PaperLib.Analysis.Matrix.SchurTriangular
import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Closed-Loop Eigenvalue Decomposition and Rank Criterion for Stability

This module formalizes Proposition 6, Theorem 1, error-covariance boundedness equivalence, and a
concrete numerical-witness instantiation from Sections 3.2 and 4 of Daiki Tsuzuki and Kentaro Ohki,
*Low-rank approximated Kalman filter using Oja's principal component flow for discrete-time linear
systems* (`arXiv:2407.05675v2`), proved under standard Lean axioms.

## Main declarations

- **Low-rank closed-loop transition matrix and spectral factorization (Proposition 6)**:
  `lowRankClosedLoop`, `charpoly_lowRankClosedLoop_eq_mul_compl`, and
  `roots_charpoly_lowRankClosedLoop_eq`, showing that for every principal Oja equilibrium
  $\bar{U} \in \mathcal{U}(A, r)$ and gain $F \in \mathbb{R}^{r \times p}$, the eigenvalues of
  $A_d (I_n - \bar{U} F C)$ decompose with algebraic multiplicity into the eigenvalues
  $\sigma_1, \dots, \sigma_r$ of $A_{\bar{U}} (I_r - F C_{\bar{U}})$ together with the
  complementary discretized modes $e^{\lambda_{r+1}(A) h}, \dots, e^{\lambda_n(A) h}$.
- **Minimum-rank stability criterion (Theorem 1)**:
  `unstableEigenvalueCount`, `lowRankClosedLoop_isSchurStable_iff`, and
  `lowRankClosedLoop_isSchurStable_iff_of_posDef_noiseCov`, proving that when $(A_{\bar{U}},
  G_{\bar{U}}, C_{\bar{U}})$ is reachable and observable with $M \succ 0$ and $h > 0$, the
  steady-state low-rank Kalman filter closed-loop matrix $A_d (I_n - \bar{U} \tilde{F}_{\bar{U}} C)$
  is Schur stable if and only if $r \ge r'$, where $r'$ is the number of Hurwitz-unstable
  eigenvalues ($\mathrm{Re}(\lambda) \ge 0$) of $A$.
- **Error-covariance boundedness equivalence**:
  `bddAbove_lowRankErrorCovStep_iterate_iff_isSchurStable`,
  `bddAbove_lowRankErrorCov_const_iff_isSchurStable`, and
  `bddAbove_lowRankErrorCov_const_iff_rank_le`, proving that under $Q_{\mathrm{eff}} \succ 0$ both
  the stationary-gain Lyapunov iteration and the full time-varying low-rank error-covariance
  sequence $\tilde{V}_{k|k-1}$ (`lowRankErrorCov`) are uniformly norm-bounded if and only if
  $A_d (I_n - \bar{U} \tilde{F}_{\bar{U}} C)$ is Schur stable (equivalently, $r \ge r'$).
- **Concrete Section 4 witness (`exists_lowRankKalmanFilter_fin_three_witness`)**:
  an explicit $3 \times 3$ continuous-time system with $r' = 2$ unstable modes and $r = 2$,
  verifying jointly that reachability, observability, $\bar{U} \in \mathcal{U}(A, 2)$, positive
  definiteness of $\tilde{R}_{\bar{U}}$, and Schur stability of $A_d (I_3 - \bar{U}
  \tilde{F}_{\bar{U}} C)$ hold simultaneously.

## Source correspondence

Corresponds to `SICE24.tex`:
- Proposition 6 (`prop:LKF_eigenvalue`, Section 3.2, lines 379–413):
  `charpoly_lowRankClosedLoop_eq_mul_compl`, `roots_charpoly_lowRankClosedLoop_eq`.
- Theorem 1 (`therem:stabilitycondtion_rank`, Section 3.2, lines 418–428):
  `unstableEigenvalueCount`, `lowRankClosedLoop_isSchurStable_iff`,
  `lowRankClosedLoop_isSchurStable_iff_of_posDef_noiseCov`.
- Error-covariance boundedness remark (Section 3.1/3.2, lines 266–268 & 416):
  `bddAbove_lowRankErrorCovStep_iterate_iff_isSchurStable`,
  `bddAbove_lowRankErrorCov_const_iff_isSchurStable`,
  `bddAbove_lowRankErrorCov_const_iff_rank_le`.
- Section 4 numerical verification (lines 433–478):
  `exists_lowRankKalmanFilter_fin_three_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_05675

open Filter Matrix Polynomial Set Topology

/-! ### 1. Closed-Loop Matrix and Eigenvalue Decomposition (Proposition 6) -/

section ClosedLoopDefs

variable {n p r : Type*} [Fintype n] [DecidableEq n] [Fintype p] [Fintype r]

/-- Closed-loop error transition matrix $A_d (I_n - U F C) \in \mathbb{R}^{n \times n}$ of the
low-rank Kalman filter for basis $U \in \mathbb{R}^{n \times r}$ and gain
$F \in \mathbb{R}^{r \times p}$. -/
@[expose]
def lowRankClosedLoop (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (U : Matrix n r ℝ)
    (F : Matrix r p ℝ) : Matrix n n ℝ :=
  Ad * (1 - U * F * C)

/-- Definitional unfolding of `lowRankClosedLoop`. -/
theorem lowRankClosedLoop_def (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (U : Matrix n r ℝ)
    (F : Matrix r p ℝ) :
    lowRankClosedLoop Ad C U F = Ad * (1 - U * F * C) := rfl

/-- Entrywise evaluation of `lowRankClosedLoop`. -/
@[simp, grind =]
theorem lowRankClosedLoop_apply (Ad : Matrix n n ℝ) (C : Matrix p n ℝ) (U : Matrix n r ℝ)
    (F : Matrix r p ℝ) (i j : n) :
    lowRankClosedLoop Ad C U F i j = (Ad * ((1 : Matrix n n ℝ) - U * F * C)) i j := rfl

end ClosedLoopDefs

section EigenvalueDecomposition

private lemma mul_diag_of_isUpperTriangular {d : ℕ} {M N : Matrix (Fin d) (Fin d) ℂ}
    (hM : M.IsUpperTriangular) (hN : N.IsUpperTriangular) (i : Fin d) :
    (M * N) i i = M i i * N i i := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single i (fun k _ hki ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
  rcases lt_or_gt_of_ne hki with hlt | hgt
  · rw [hM hlt, zero_mul]
  · rw [hN hgt, mul_zero]

private lemma roots_charpoly_exp_smul_fin_eq (d : ℕ) (B : Matrix (Fin d) (Fin d) ℝ) (h : ℝ) :
    ((NormedSpace.exp (h • B)).charpoly.map (algebraMap ℝ ℂ)).roots =
      (B.charpoly.map (algebraMap ℝ ℂ)).roots.map
        (fun lam : ℂ ↦ Complex.exp (lam * (h : ℂ))) := by
  let Bℂ : Matrix (Fin d) (Fin d) ℂ := B.map (algebraMap ℝ ℂ)
  obtain ⟨W, hW, htri⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular Bℂ
  set T : Matrix (Fin d) (Fin d) ℂ := star W * Bℂ * W
  have hW_mul_star : W * star W = 1 := Unitary.coe_mul_star_self ⟨W, hW⟩
  have hW_star_mul : star W * W = 1 := Unitary.coe_star_mul_self ⟨W, hW⟩
  have hT_smul : ((h : ℂ) • T).IsUpperTriangular :=
    fun i j hij ↦ by simp [htri hij]
  have hT_pow_tri : ∀ k : ℕ, (((h : ℂ) • T) ^ k).IsUpperTriangular := fun k ↦ by
    induction k with
    | zero =>
      intro i j hij
      simp [ne_of_gt (show j < i from hij)]
    | succ k ih =>
      rw [pow_succ]
      exact ih.mul hT_smul
  have hT_pow_diag : ∀ (k : ℕ) (i : Fin d), (((h : ℂ) • T) ^ k) i i = ((h : ℂ) * T i i) ^ k :=
    fun k i ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_diag_of_isUpperTriangular (hT_pow_tri k) hT_smul i, ih, pow_succ]
        simp [smul_eq_mul]
  have hsumm_expT : Summable fun k : ℕ ↦ ((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • T) ^ k := by
    open scoped Matrix.Norms.L2Operator in
    exact NormedSpace.expSeries_summable' (𝕂 := ℂ) ((h : ℂ) • T)
  have hexpT_tri : (NormedSpace.exp ((h : ℂ) • T)).IsUpperTriangular := by
    intro i j hij
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    have hij_entry :
        (∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • T) ^ k) i j =
          ∑' k : ℕ, (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • T) ^ k) i j :=
      (Pi.hasSum.mp (Pi.hasSum.mp hsumm_expT.hasSum i) j).tsum_eq.symm
    rw [hij_entry]
    have hzero_fn :
        (fun k : ℕ ↦ (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • T) ^ k) i j) = fun _ ↦ 0 := by
      ext k
      rw [Matrix.smul_apply, hT_pow_tri k hij, smul_zero]
    rw [hzero_fn, tsum_zero]
  have hexpT_diag : ∀ i : Fin d,
      (NormedSpace.exp ((h : ℂ) • T)) i i = Complex.exp (T i i * (h : ℂ)) := fun i ↦ by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ), mul_comm (T i i) (h : ℂ), Complex.exp_eq_exp_ℂ,
      NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    have hii_entry :
        (∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • T) ^ k) i i =
          ∑' k : ℕ, (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • T) ^ k) i i :=
      (Pi.hasSum.mp (Pi.hasSum.mp hsumm_expT.hasSum i) i).tsum_eq.symm
    rw [hii_entry]
    refine tsum_congr fun k ↦ ?_
    rw [Matrix.smul_apply, hT_pow_diag k i, smul_eq_mul]
  have hconj_pow : ∀ k : ℕ, ((h : ℂ) • T) ^ k = star W * (((h : ℂ) • Bℂ) ^ k) * W := fun k ↦ by
    induction k with
    | zero => simp [hW_star_mul]
    | succ k ih =>
      calc ((h : ℂ) • T) ^ (k + 1)
          = ((h : ℂ) • T) ^ k * ((h : ℂ) • T) := pow_succ _ k
        _ = (star W * (((h : ℂ) • Bℂ) ^ k) * W) * (star W * ((h : ℂ) • Bℂ) * W) := by
            rw [ih]
            simp only [T, Matrix.mul_smul, Matrix.smul_mul]
        _ = star W * ((((h : ℂ) • Bℂ) ^ k) * (W * star W) * ((h : ℂ) • Bℂ)) * W := by
            simp only [Matrix.mul_assoc]
        _ = star W * (((h : ℂ) • Bℂ) ^ (k + 1)) * W := by
            rw [hW_mul_star, Matrix.mul_one, ← pow_succ]
  have hsumm_expBℂ :
      Summable fun k : ℕ ↦ ((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k := by
    open scoped Matrix.Norms.L2Operator in
    exact NormedSpace.expSeries_summable' (𝕂 := ℂ) ((h : ℂ) • Bℂ)
  have hexp_conj :
      star W * NormedSpace.exp ((h : ℂ) • Bℂ) * W = NormedSpace.exp ((h : ℂ) • T) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    ext i j
    have hcol : ∀ a : Fin d,
        Summable fun k : ℕ ↦
          ∑ b : Fin d, star W i b * (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) b a :=
      fun a ↦ summable_sum fun b _ ↦
        ((Pi.summable.mp (Pi.summable.mp hsumm_expBℂ b)) a).mul_left (star W i b)
    have hsum_ij :
        (∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • T) ^ k) i j =
          ∑' k : ℕ, (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • T) ^ k) i j :=
      (Pi.hasSum.mp (Pi.hasSum.mp hsumm_expT.hasSum i) j).tsum_eq.symm
    rw [hsum_ij]
    calc (star W * (∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) * W) i j
        = ∑ a : Fin d, (∑ b : Fin d, star W i b *
            (∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) b a) * W a j := by
          simp [Matrix.mul_apply]
      _ = ∑ a : Fin d, (∑ b : Fin d, star W i b *
            ∑' k : ℕ, (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) b a) * W a j := by
          refine Finset.sum_congr rfl fun a _ ↦ congrArg (· * W a j) ?_
          refine Finset.sum_congr rfl fun b _ ↦ congrArg (star W i b * ·) ?_
          exact (Pi.hasSum.mp (Pi.hasSum.mp hsumm_expBℂ.hasSum b) a).tsum_eq.symm
      _ = ∑ a : Fin d, (∑' k : ℕ, ∑ b : Fin d, star W i b *
            (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) b a) * W a j := by
          refine Finset.sum_congr rfl fun a _ ↦ congrArg (· * W a j) ?_
          have h1 :
              (∑ b : Fin d, star W i b *
                ∑' k : ℕ, (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) b a) =
                ∑ b : Fin d, ∑' k : ℕ, star W i b *
                  (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) b a :=
            Finset.sum_congr rfl fun b _ ↦
              (((Pi.summable.mp (Pi.summable.mp hsumm_expBℂ b)) a).tsum_mul_left _).symm
          rw [h1]
          exact (Summable.tsum_finsetSum fun b _ ↦
            ((Pi.summable.mp (Pi.summable.mp hsumm_expBℂ b)) a).mul_left _).symm
      _ = ∑' k : ℕ, ∑ a : Fin d, (∑ b : Fin d, star W i b *
            (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) b a) * W a j := by
          have h2 :
              (∑ a : Fin d, (∑' k : ℕ, ∑ b : Fin d, star W i b *
                (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) b a) * W a j) =
                ∑ a : Fin d, ∑' k : ℕ, (∑ b : Fin d, star W i b *
                  (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) b a) * W a j :=
            Finset.sum_congr rfl fun a _ ↦ ((hcol a).tsum_mul_right (W a j)).symm
          rw [h2]
          exact (Summable.tsum_finsetSum fun a _ ↦ (hcol a).mul_right (W a j)).symm
      _ = ∑' k : ℕ, (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • T) ^ k) i j := by
          refine tsum_congr fun k ↦ ?_
          rw [hconj_pow k]
          simp only [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum,
            Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hsumm_expB : Summable fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹) • (h • B) ^ k := by
    open scoped Matrix.Norms.L2Operator in
    exact NormedSpace.expSeries_summable' (𝕂 := ℝ) (h • B)
  have hexp_map :
      (NormedSpace.exp (h • B)).map (algebraMap ℝ ℂ) = NormedSpace.exp ((h : ℂ) • Bℂ) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ), NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    dsimp only
    ext i j
    have hij_R :
        (∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) • (h • B) ^ k) i j =
          ∑' k : ℕ, (((Nat.factorial k : ℝ)⁻¹) • (h • B) ^ k) i j :=
      (Pi.hasSum.mp (Pi.hasSum.mp hsumm_expB.hasSum i) j).tsum_eq.symm
    have hij_C :
        (∑' k : ℕ, ((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) i j =
          ∑' k : ℕ, (((Nat.factorial k : ℂ)⁻¹) • ((h : ℂ) • Bℂ) ^ k) i j :=
      (Pi.hasSum.mp (Pi.hasSum.mp hsumm_expBℂ.hasSum i) j).tsum_eq.symm
    rw [Matrix.map_apply, hij_R, hij_C]
    change Complex.ofRealCLM (∑' k : ℕ, (((Nat.factorial k : ℝ)⁻¹) • (h • B) ^ k) i j) = _
    rw [Complex.ofRealCLM.map_tsum ((Pi.summable.mp (Pi.summable.mp hsumm_expB i)) j)]
    refine tsum_congr fun k ↦ ?_
    have hpow_map : ((h • B) ^ k).map (algebraMap ℝ ℂ) = ((h : ℂ) • Bℂ) ^ k := by
      induction k with
      | zero => ext a b; by_cases hab : a = b <;> simp [hab]
      | succ k ih =>
        rw [pow_succ, pow_succ, ← ih]
        ext a b
        simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.smul_apply, Bℂ, smul_eq_mul]
        rw [map_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [map_mul, map_mul]
        rfl
    have hentry := congrFun (congrFun hpow_map i) j
    simp only [Matrix.map_apply] at hentry
    simp only [Complex.ofRealCLM_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    exact congrArg (((Nat.factorial k : ℂ)⁻¹) * ·) hentry
  have hchar_expB :
      (NormedSpace.exp (h • B)).charpoly.map (algebraMap ℝ ℂ) =
        (NormedSpace.exp ((h : ℂ) • Bℂ)).charpoly := by
    rw [← Matrix.charpoly_map (NormedSpace.exp (h • B)) (algebraMap ℝ ℂ), hexp_map]
  have hchar_B :
      B.charpoly.map (algebraMap ℝ ℂ) = Bℂ.charpoly :=
    (Matrix.charpoly_map B (algebraMap ℝ ℂ)).symm
  rw [hchar_expB,
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hW
      (hexp_conj ▸ hexpT_tri),
    hchar_B,
    Matrix.roots_charpoly_eq_map_diag_of_mem_unitaryGroup_isUpperTriangular hW htri,
    Multiset.map_map]
  refine congrArg (Multiset.map · Finset.univ.val) ?_
  ext i
  change (star W * NormedSpace.exp ((h : ℂ) • Bℂ) * W) i i = Complex.exp (T i i * (h : ℂ))
  rw [hexp_conj, hexpT_diag i]

private lemma roots_charpoly_exp_smul_eq {s : Type*} [Fintype s] [DecidableEq s]
    (B : Matrix s s ℝ) (h : ℝ) :
    ((NormedSpace.exp (h • B)).charpoly.map (algebraMap ℝ ℂ)).roots =
      (B.charpoly.map (algebraMap ℝ ℂ)).roots.map
        (fun lam : ℂ ↦ Complex.exp (lam * (h : ℂ))) := by
  let e : s ≃ Fin (Fintype.card s) := Fintype.equivFin s
  let Bfin : Matrix (Fin (Fintype.card s)) (Fin (Fintype.card s)) ℝ := B.reindex e e
  have hsummB : Summable fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹) • (h • B) ^ k := by
    open scoped Matrix.Norms.L2Operator in
    exact NormedSpace.expSeries_summable' (𝕂 := ℝ) (h • B)
  have hsummBfin : Summable fun k : ℕ ↦ ((Nat.factorial k : ℝ)⁻¹) • (h • Bfin) ^ k := by
    open scoped Matrix.Norms.L2Operator in
    exact NormedSpace.expSeries_summable' (𝕂 := ℝ) (h • Bfin)
  have hexp_reindex :
      (NormedSpace.exp (h • B)).reindex e e = NormedSpace.exp (h • Bfin) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    dsimp only
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
    dsimp only
    ext i j
    have h1 :
        (∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) • (h • B) ^ k) (e.symm i) (e.symm j) =
          ∑' k : ℕ, (((Nat.factorial k : ℝ)⁻¹) • (h • B) ^ k) (e.symm i) (e.symm j) :=
      (Pi.hasSum.mp (Pi.hasSum.mp hsummB.hasSum (e.symm i)) (e.symm j)).tsum_eq.symm
    have h2 :
        (∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) • (h • Bfin) ^ k) i j =
          ∑' k : ℕ, (((Nat.factorial k : ℝ)⁻¹) • (h • Bfin) ^ k) i j :=
      (Pi.hasSum.mp (Pi.hasSum.mp hsummBfin.hasSum i) j).tsum_eq.symm
    change (∑' k : ℕ, ((Nat.factorial k : ℝ)⁻¹) • (h • B) ^ k) (e.symm i) (e.symm j) = _
    rw [h1, h2]
    refine tsum_congr fun k ↦ ?_
    have hpow : ((h • B) ^ k).reindex e e = (h • Bfin) ^ k := by
      induction k with
      | zero => ext a b; by_cases hab : a = b <;> simp [hab]
      | succ k ih =>
        rw [pow_succ, pow_succ, ← ih]
        ext a b
        simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
          Matrix.smul_apply, Bfin, smul_eq_mul, Equiv.symm_apply_apply, ← e.sum_comp]
    have hentry := congrFun (congrFun hpow i) j
    change ((h • B) ^ k) (e.symm i) (e.symm j) = ((h • Bfin) ^ k) i j at hentry
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact congrArg (((Nat.factorial k : ℝ)⁻¹) * ·) hentry
  have hchar1 : (NormedSpace.exp (h • B)).charpoly = (NormedSpace.exp (h • Bfin)).charpoly := by
    rw [← hexp_reindex, Matrix.charpoly_reindex]
  have hchar2 : B.charpoly = Bfin.charpoly := (Matrix.charpoly_reindex e B).symm
  rw [hchar1, hchar2]
  exact roots_charpoly_exp_smul_fin_eq (Fintype.card s) Bfin h

/-- **Characteristic polynomial factorization of the low-rank closed-loop matrix (Proposition 6)**:
for any equilibrium $\bar{U} \in \mathbb{S}(A, r)$, orthonormal complement
$U_\perp \in \mathbb{R}^{n \times s}$ with $\bar{U}^\top U_\perp = 0$ and
$\bar{U}\bar{U}^\top + U_\perp U_\perp^\top = I_n$, and gain $F \in \mathbb{R}^{r \times p}$,
$$\det(\lambda I_n - A_d(I_n - \bar{U} F C)) =
\det(\lambda I_r - A_{\bar{U}}(I_r - F C_{\bar{U}}))
\det(\lambda I_s - \exp(h U_\perp^\top A U_\perp)).$$ -/
theorem charpoly_lowRankClosedLoop_eq_mul_compl {n p r s : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {Ubar : Matrix n r ℝ} {Up : Matrix n s ℝ}
    (hUbar : Ubar ∈ ojaEquilibriumSet A) (hUp : Up.IsOrthonormalCols)
    (horth : Ubarᵀ * Up = 0) (hsum : Ubar * Ubarᵀ + Up * Upᵀ = 1)
    (h : ℝ) (F : Matrix r p ℝ) :
    (lowRankClosedLoop (discretizedStateMat A h) C Ubar F).charpoly =
      (reducedStateMat (discretizedStateMat A h) Ubar * (1 - F * reducedObsMat C Ubar)).charpoly *
        (NormedSpace.exp (h • (Upᵀ * A * Up))).charpoly := by
  let Ad : Matrix n n ℝ := discretizedStateMat A h
  obtain ⟨Q, hQ_inl, hQ_inr⟩ :
      ∃ Q : Matrix n (r ⊕ s) ℝ,
        (∀ i a, Q i (Sum.inl a) = Ubar i a) ∧ (∀ i b, Q i (Sum.inr b) = Up i b) :=
    ⟨fun i ↦ Sum.elim (Ubar i) (Up i), fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  have hUbar_orth : Ubarᵀ * Ubar = 1 :=
    (Matrix.isOrthonormalCols_iff).mp (Matrix.mem_stiefelMatrixSet_iff.mp hUbar.1)
  have hUp_orth : Upᵀ * Up = 1 := (Matrix.isOrthonormalCols_iff).mp hUp
  have hUpUbar : Upᵀ * Ubar = 0 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose horth
  have hQtQ : Qᵀ * Q = 1 := by
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · have hij := congrFun (congrFun hUbar_orth i) j
      simpa [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, hQ_inl, hQ_inr] using hij
    · have hij := congrFun (congrFun horth i) j
      simpa [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, hQ_inl, hQ_inr] using hij
    · have hij := congrFun (congrFun hUpUbar i) j
      simpa [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, hQ_inl, hQ_inr] using hij
    · have hij := congrFun (congrFun hUp_orth i) j
      simpa [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_sum_type, hQ_inl, hQ_inr] using hij
  have hQQt : Q * Qᵀ = 1 := by
    ext i j
    have hij := congrFun (congrFun hsum i) j
    rw [← hij]
    simp [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_sum_type, hQ_inl, hQ_inr]
  obtain ⟨Mcl, hMcl⟩ : ∃ Mcl : Matrix n n ℝ, Mcl = lowRankClosedLoop Ad C Ubar F := ⟨_, rfl⟩
  let e : (r ⊕ s → ℝ) ≃ₗ[ℝ] (n → ℝ) :=
    LinearEquiv.ofLinearMap Q.mulVecLin Qᵀ.mulVecLin
      (LinearMap.ext fun x ↦ by
        change (Q *ᵥ (Qᵀ *ᵥ x)) = x
        rw [Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec])
      (LinearMap.ext fun x ↦ by
        change (Qᵀ *ᵥ (Q *ᵥ x)) = x
        rw [Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec])
  have hconj_lin : e.symm.conj Mcl.mulVecLin = (Qᵀ * Mcl * Q).mulVecLin :=
    LinearMap.ext fun x ↦ by
      change Qᵀ *ᵥ (Mcl *ᵥ (Q *ᵥ x)) = (Qᵀ * Mcl * Q) *ᵥ x
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have htoMat_rs :
      LinearMap.toMatrix (Pi.basisFun ℝ (r ⊕ s)) (Pi.basisFun ℝ (r ⊕ s))
        (Qᵀ * Mcl * Q).mulVecLin = Qᵀ * Mcl * Q := by
    ext i j
    simp only [LinearMap.toMatrix_eq_toMatrix', Matrix.mulVecLin_mul, Matrix.mulVecLin_transpose,
      LinearMap.toMatrix'_apply, LinearMap.coe_comp, Function.comp_apply, Matrix.mulVecBilin_apply,
      Matrix.mulVec_single, MulOpposite.op_one, one_smul, LinearMap.flip_apply,
      Matrix.vecMulBilin_apply, Matrix.vecMul, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      Matrix.col_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have htoMat_n :
      LinearMap.toMatrix (Pi.basisFun ℝ n) (Pi.basisFun ℝ n) Mcl.mulVecLin = Mcl := by
    ext i j
    simp
  have hconj : (Qᵀ * Mcl * Q).charpoly = Mcl.charpoly := by
    rw [← htoMat_rs,
      LinearMap.charpoly_toMatrix (Qᵀ * Mcl * Q).mulVecLin (Pi.basisFun ℝ (r ⊕ s)),
      ← hconj_lin, e.symm.charpoly_conj Mcl.mulVecLin,
      ← LinearMap.charpoly_toMatrix Mcl.mulVecLin (Pi.basisFun ℝ n), htoMat_n]
  let B₁₁ : Matrix r r ℝ :=
    reducedStateMat Ad Ubar * (1 - F * reducedObsMat C Ubar)
  let B₁₂ : Matrix r s ℝ := Ubarᵀ * lowRankClosedLoop Ad C Ubar F * Up
  let B₂₂ : Matrix s s ℝ := NormedSpace.exp (h • (Upᵀ * A * Up))
  have hB₁₁ : Ubarᵀ * lowRankClosedLoop Ad C Ubar F * Ubar = B₁₁ := by
    simp only [B₁₁, lowRankClosedLoop_def, reducedStateMat_def, reducedObsMat_def,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
  have hUpAdUbar : Upᵀ * (Ad * Ubar) = 0 := by
    dsimp only [Ad]
    rw [discretizedStateMat_mul_eq_of_mem_ojaEquilibriumSet hUbar h,
      ← Matrix.mul_assoc Upᵀ Ubar, hUpUbar, Matrix.zero_mul]
  have hB₂₁ : Upᵀ * lowRankClosedLoop Ad C Ubar F * Ubar = 0 := by
    simp only [lowRankClosedLoop_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Ad Ubar, ← Matrix.mul_assoc Upᵀ (Ad * Ubar), hUpAdUbar,
      Matrix.zero_mul, sub_zero]
  have hB₂₂ : Upᵀ * lowRankClosedLoop Ad C Ubar F * Up = B₂₂ := by
    simp only [B₂₂, lowRankClosedLoop_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Ad Ubar, ← Matrix.mul_assoc Upᵀ (Ad * Ubar), hUpAdUbar,
      Matrix.zero_mul, sub_zero, ← Matrix.mul_assoc Upᵀ Ad Up, ← Matrix.mul_assoc Upᵀ A Up]
    exact compl_reducedStateMat_eq_exp_of_mem_ojaEquilibriumSet hUbar hUp horth hsum h
  have hblocks :
      Qᵀ * lowRankClosedLoop Ad C Ubar F * Q = Matrix.fromBlocks B₁₁ B₁₂ 0 B₂₂ := by
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · simp only [Matrix.fromBlocks_apply₁₁, ← hB₁₁, Matrix.mul_apply, Matrix.transpose_apply,
        hQ_inl]
    · simp only [Matrix.fromBlocks_apply₁₂, B₁₂, Matrix.mul_apply, Matrix.transpose_apply,
        hQ_inl, hQ_inr]
    · simp only [Matrix.fromBlocks_apply₂₁, ← hB₂₁, Matrix.mul_apply, Matrix.transpose_apply,
        hQ_inl, hQ_inr]
    · simp only [Matrix.fromBlocks_apply₂₂, ← hB₂₂, Matrix.mul_apply, Matrix.transpose_apply,
        hQ_inr]
  rw [← hMcl, ← hconj, hMcl, hblocks, Matrix.charpoly_fromBlocks_zero₂₁]

/-- **Proposition 6 (`prop:LKF_eigenvalue`, complex eigenvalue multiset)**: for every principal
equilibrium $\bar{U} \in \mathcal{U}(A, r)$, complementary orthonormal basis $U_\perp$, and gain
$F \in \mathbb{R}^{r \times p}$, the complex eigenvalues (with algebraic multiplicity) of
$A_d (I_n - \bar{U} F C)$ are the union of the eigenvalues $\sigma_1, \dots, \sigma_r$ of
$A_{\bar{U}} (I_r - F C_{\bar{U}})$ and the exponentials $e^{\lambda h}$ of the complementary
eigenvalues of $U_\perp^\top A U_\perp$ (which together with those of $\bar{U}^\top A \bar{U}$
partition the spectrum of $A$). -/
theorem roots_charpoly_lowRankClosedLoop_eq {n p r s : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} {Ubar : Matrix n r ℝ} {Up : Matrix n s ℝ}
    (hUbar : Ubar ∈ ojaEquilibriumSet A) (hUp : Up.IsOrthonormalCols)
    (horth : Ubarᵀ * Up = 0) (hsum : Ubar * Ubarᵀ + Up * Upᵀ = 1)
    (h : ℝ) (F : Matrix r p ℝ) :
    ((lowRankClosedLoop (discretizedStateMat A h) C Ubar F).charpoly.map
        (algebraMap ℝ ℂ)).roots =
      ((reducedStateMat (discretizedStateMat A h) Ubar *
          (1 - F * reducedObsMat C Ubar)).charpoly.map (algebraMap ℝ ℂ)).roots +
        ((Upᵀ * A * Up).charpoly.map (algebraMap ℝ ℂ)).roots.map
          (fun lam : ℂ ↦ Complex.exp (lam * (h : ℂ))) := by
  rw [charpoly_lowRankClosedLoop_eq_mul_compl hUbar hUp horth hsum h F, Polynomial.map_mul]
  have h1 : ((reducedStateMat (discretizedStateMat A h) Ubar *
      (1 - F * reducedObsMat C Ubar)).charpoly.map (algebraMap ℝ ℂ)).Monic :=
    (Matrix.charpoly_monic _).map _
  have h2 : ((NormedSpace.exp (h • (Upᵀ * A * Up))).charpoly.map (algebraMap ℝ ℂ)).Monic :=
    (Matrix.charpoly_monic _).map _
  rw [Polynomial.roots_mul (mul_ne_zero h1.ne_zero h2.ne_zero),
    roots_charpoly_exp_smul_eq (Upᵀ * A * Up) h]

end EigenvalueDecomposition

/-! ### 2. Minimum-Rank Stability Criterion (Theorem 1) -/

section StabilityRankCriterion

/-- Number $r'$ of Hurwitz-unstable eigenvalues ($\mathrm{Re}(\lambda) \ge 0$) of
$A \in \mathbb{R}^{n \times n}$, counted with algebraic multiplicity. -/
noncomputable def unstableEigenvalueCount {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) : ℕ :=
  ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ 0 ≤ z.re)).card

/-- **Theorem 1 (`therem:stabilitycondtion_rank`)**: suppose $h > 0$,
$\bar{U} \in \mathcal{U}(A, r)$ is a principal equilibrium of Oja's flow,
$(A_{\bar{U}}, G_{\bar{U}}, C_{\bar{U}})$ is reachable and observable, and $M \succ 0$. Then the
steady-state low-rank Kalman filter closed-loop matrix $A_d (I_n - \bar{U} \tilde{F}_{\bar{U}} C)$
is Schur stable if and only if $r \ge r'$, where $r' = \mathrm{unstableEigenvalueCount}(A)$ is the
number of Hurwitz-unstable eigenvalues of $A$. -/
theorem lowRankClosedLoop_isSchurStable_iff {n p m r : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    [Fintype m] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {Gd : Matrix n m ℝ} {C : Matrix p n ℝ} {M : Matrix p p ℝ}
    {Ubar : Matrix n r ℝ} {h : ℝ} (hh : 0 < h)
    (hUbar : Ubar ∈ ojaPrincipalSet A)
    (hReach : Matrix.IsControllable (reducedStateMat (discretizedStateMat A h) Ubar)
      (reducedNoiseMat Gd Ubar))
    (hObs : Matrix.IsObservable (reducedStateMat (discretizedStateMat A h) Ubar)
      (reducedObsMat C Ubar))
    (hM : M.PosDef) :
    (lowRankClosedLoop (discretizedStateMat A h) C Ubar
      (lowRankSteadyStateGain (discretizedStateMat A h) Gd C M Ubar)).IsSchurStable ↔
      unstableEigenvalueCount A ≤ Fintype.card r := by
  obtain ⟨Up, hUp, horth, hsum⟩ :=
    Matrix.exists_isOrthonormalCols_compl_of_fintype
      (Matrix.mem_stiefelMatrixSet_iff.mp hUbar.1.1)
  let Ftilde := lowRankSteadyStateGain (discretizedStateMat A h) Gd C M Ubar
  have hred_schur :
      (reducedStateMat (discretizedStateMat A h) Ubar *
        (1 - Ftilde * reducedObsMat C Ubar)).IsSchurStable :=
    isSchurStable_lowRankSteadyState hReach hObs hM
  have hchar_split :
      A.charpoly = (Ubarᵀ * A * Ubar).charpoly * (Upᵀ * A * Up).charpoly :=
    charpoly_eq_mul_compl_of_mem_ojaEquilibriumSet hUbar.1 hUp horth hsum
  have hexp_disk :
      (NormedSpace.exp (h • (Upᵀ * A * Up))).charpoly.HasRootsInUnitDisk ↔
        ∀ z : ℂ, Polynomial.aeval z (Upᵀ * A * Up).charpoly = 0 → z.re < 0 := by
    rw [Polynomial.hasRootsInUnitDisk_iff]
    constructor
    · intro hdisk z hz
      have hz_mem : z ∈ ((Upᵀ * A * Up).charpoly.map (algebraMap ℝ ℂ)).roots := by
        rw [Polynomial.mem_roots ((Matrix.charpoly_monic _).map _).ne_zero,
          Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
        exact hz
      have hexp_mem :
          Complex.exp (z * (h : ℂ)) ∈
            ((NormedSpace.exp (h • (Upᵀ * A * Up))).charpoly.map (algebraMap ℝ ℂ)).roots := by
        rw [roots_charpoly_exp_smul_eq (Upᵀ * A * Up) h]
        exact Multiset.mem_map.mpr ⟨z, hz_mem, rfl⟩
      have hexp_root :
          Polynomial.aeval (Complex.exp (z * (h : ℂ)))
            (NormedSpace.exp (h • (Upᵀ * A * Up))).charpoly = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact Polynomial.isRoot_of_mem_roots hexp_mem
      have hnorm : ‖Complex.exp (z * (h : ℂ))‖ < 1 := hdisk _ hexp_root
      rw [Complex.norm_exp, Real.exp_lt_one_iff] at hnorm
      have hre_mul : (z * (h : ℂ)).re = z.re * h := by
        simp [Complex.mul_re]
      rw [hre_mul] at hnorm
      exact (mul_neg_iff.mp hnorm).resolve_left (fun h0 ↦ absurd hh (not_lt.mpr h0.2.le)) |>.1
    · intro hneg w hw
      have hw_mem :
          w ∈ ((NormedSpace.exp (h • (Upᵀ * A * Up))).charpoly.map (algebraMap ℝ ℂ)).roots := by
        rw [Polynomial.mem_roots ((Matrix.charpoly_monic _).map _).ne_zero,
          Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
        exact hw
      rw [roots_charpoly_exp_smul_eq (Upᵀ * A * Up) h, Multiset.mem_map] at hw_mem
      obtain ⟨z, hz_mem, rfl⟩ := hw_mem
      have hz : Polynomial.aeval z (Upᵀ * A * Up).charpoly = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact Polynomial.isRoot_of_mem_roots hz_mem
      rw [Complex.norm_exp, Real.exp_lt_one_iff]
      have hre_mul : (z * (h : ℂ)).re = z.re * h := by
        simp [Complex.mul_re]
      rw [hre_mul]
      exact mul_neg_of_neg_of_pos (hneg z hz) hh
  have hcl_iff :
      (lowRankClosedLoop (discretizedStateMat A h) C Ubar Ftilde).IsSchurStable ↔
        ∀ z : ℂ, Polynomial.aeval z (Upᵀ * A * Up).charpoly = 0 → z.re < 0 := by
    rw [Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk,
      charpoly_lowRankClosedLoop_eq_mul_compl hUbar.1 hUp horth hsum h Ftilde,
      Polynomial.hasRootsInUnitDisk_mul_iff,
      ← Matrix.isSchurStable_iff_charpoly_hasRootsInUnitDisk, hexp_disk]
    exact ⟨fun h2 ↦ h2.2, fun h2 ↦ ⟨hred_schur, h2⟩⟩
  rw [hcl_iff]
  let p₁ℂ : ℂ[X] := (Ubarᵀ * A * Ubar).charpoly.map (algebraMap ℝ ℂ)
  let r₁ : Multiset ℂ := p₁ℂ.roots
  let r₂ : Multiset ℂ := ((Upᵀ * A * Up).charpoly.map (algebraMap ℝ ℂ)).roots
  have hroots_split : (A.charpoly.map (algebraMap ℝ ℂ)).roots = r₁ + r₂ := by
    rw [hchar_split, Polynomial.map_mul,
      Polynomial.roots_mul
        (mul_ne_zero ((Matrix.charpoly_monic _).map _).ne_zero
          ((Matrix.charpoly_monic _).map _).ne_zero)]
  have hunst_eq :
      unstableEigenvalueCount A =
        (r₁.filter (fun z : ℂ ↦ 0 ≤ z.re)).card +
          (r₂.filter (fun z : ℂ ↦ 0 ≤ z.re)).card := by
    rw [unstableEigenvalueCount, hroots_split, Multiset.filter_add, Multiset.card_add]
  have hr₁_card : r₁.card = Fintype.card r := by
    rw [← (IsAlgClosed.splits p₁ℂ).natDegree_eq_card_roots]
    simp [p₁ℂ, Polynomial.natDegree_map, Matrix.charpoly_natDegree_eq_dim]
  constructor
  · intro hneg
    have hr₂_zero : (r₂.filter (fun z : ℂ ↦ 0 ≤ z.re)).card = 0 := by
      rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro z hz
      rw [not_le]
      exact hneg z (by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact Polynomial.isRoot_of_mem_roots hz)
    rw [hunst_eq, hr₂_zero, add_zero, ← hr₁_card]
    exact Multiset.card_le_card (Multiset.filter_le _ _)
  · intro hle z hz
    by_contra hnonneg
    rw [not_lt] at hnonneg
    rcases hUbar.2 with ⟨θ, hθ_card, hdom, q, hmul, htail⟩
    have hq_eq : q = (Upᵀ * A * Up).charpoly :=
      mul_left_cancel₀ (Matrix.charpoly_monic (Ubarᵀ * A * Ubar)).ne_zero
        (hmul.symm.trans hchar_split)
    have hz_le_θ : z.re ≤ θ := by
      rw [hq_eq] at htail
      exact htail z hz
    have hr₁_all : r₁.filter (fun w : ℂ ↦ 0 ≤ w.re) = r₁ := by
      rw [Multiset.filter_eq_self]
      intro w hw
      have hw_gt : θ < w.re := hdom w (by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
        exact Polynomial.isRoot_of_mem_roots hw)
      linarith
    have hz_mem_r₂ : z ∈ r₂.filter (fun w : ℂ ↦ 0 ≤ w.re) := by
      rw [Multiset.mem_filter]
      refine ⟨?_, hnonneg⟩
      rw [Polynomial.mem_roots ((Matrix.charpoly_monic _).map _).ne_zero,
        Polynomial.IsRoot.def, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def]
      exact hz
    have hr₂_pos : 1 ≤ (r₂.filter (fun w : ℂ ↦ 0 ≤ w.re)).card :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨z, hz_mem_r₂⟩
    rw [hunst_eq, hr₁_all, hr₁_card] at hle
    omega

/-- **Corollary of Theorem 1 under full-system reachability and observability**: if $(A, G)$ is
reachable with $h > 0$, $(C, A_d)$ is observable, $\bar{U} \in \mathcal{U}(A, r)$, and $M \succ 0$,
then the steady-state low-rank Kalman filter closed-loop matrix
$A_d (I_n - \bar{U} \tilde{F}_{\bar{U}} C)$ is Schur stable if and only if $r \ge r'$. -/
theorem lowRankClosedLoop_isSchurStable_iff_of_posDef_noiseCov {n p q r : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    [Fintype q] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {G : Matrix n q ℝ} {C : Matrix p n ℝ} {M : Matrix p p ℝ}
    {Ubar : Matrix n r ℝ} {h : ℝ} (hh : 0 < h)
    (hctrl : Matrix.IsControllable A G)
    (hObs : Matrix.IsObservable (discretizedStateMat A h) C)
    (hUbar : Ubar ∈ ojaPrincipalSet A) (hM : M.PosDef) :
    (lowRankClosedLoop (discretizedStateMat A h) C Ubar
      (lowRankSteadyStateGain (discretizedStateMat A h)
        (discretizedNoiseMat A G h) C M Ubar)).IsSchurStable ↔
      unstableEigenvalueCount A ≤ Fintype.card r :=
  lowRankClosedLoop_isSchurStable_iff hh hUbar
    (isControllable_discretized_and_reduced_of_isControllable hctrl hh
      (Matrix.mem_stiefelMatrixSet_iff.mp hUbar.1.1)).2
    (isObservable_reduced_of_isObservable_discretized hObs hUbar.1)
    hM

end StabilityRankCriterion

/-! ### 3. Error-Covariance Boundedness Equivalence -/

section ErrorCovarianceBoundedness

private lemma re_star_dotProduct_map_mulVec_eq {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (w : n → ℂ) :
    (star w ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ w)).re =
      (fun i ↦ (w i).re) ⬝ᵥ (M *ᵥ fun i ↦ (w i).re) +
        (fun i ↦ (w i).im) ⬝ᵥ (M *ᵥ fun i ↦ (w i).im) := by
  have hre : ∀ r : ℝ, ((algebraMap ℝ ℂ) r).re = r := fun _ ↦ rfl
  have him : ∀ r : ℝ, ((algebraMap ℝ ℂ) r).im = 0 := fun _ ↦ rfl
  simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, RCLike.star_def,
    Complex.re_sum, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, hre, him,
    sub_zero, zero_mul, add_zero, neg_mul, sub_neg_eq_add, Finset.mul_sum,
    Finset.sum_add_distrib]

private lemma re_star_dotProduct_map_mulVec_pos {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.PosDef) {w : n → ℂ} (hw : w ≠ 0) :
    0 < (star w ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ w)).re := by
  rw [re_star_dotProduct_map_mulVec_eq]
  have h1 := hM.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (w i).re)
  have h2 := hM.posSemidef.dotProduct_mulVec_nonneg (fun i ↦ (w i).im)
  simp only [star_trivial] at h1 h2
  by_cases hre : (fun i ↦ (w i).re) = 0
  · have him : (fun i ↦ (w i).im) ≠ 0 := by
      intro him
      apply hw
      ext i
      exact Complex.ext (congrFun hre i) (congrFun him i)
    have hp := hM.dotProduct_mulVec_pos him
    simp only [star_trivial] at hp
    linarith
  · have hp := hM.dotProduct_mulVec_pos hre
    simp only [star_trivial] at hp
    linarith

private lemma re_star_dotProduct_map_mulVec_nonneg {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} (hM : M.PosSemidef) (w : n → ℂ) :
    0 ≤ (star w ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ w)).re := by
  rw [re_star_dotProduct_map_mulVec_eq]
  exact add_nonneg
    (hM.dotProduct_mulVec_nonneg (fun i ↦ (w i).re))
    (hM.dotProduct_mulVec_nonneg (fun i ↦ (w i).im))

open scoped Matrix.Norms.Frobenius in
private lemma re_star_dotProduct_map_mulVec_le_frobenius {n : Type*} [Fintype n]
    (M : Matrix n n ℝ) (w : n → ℂ) :
    (star w ⬝ᵥ (M.map (algebraMap ℝ ℂ) *ᵥ w)).re ≤ ‖M‖ * ∑ i : n, ‖w i‖ ^ 2 := by
  rw [re_star_dotProduct_map_mulVec_eq]
  have hquad : ∀ u : n → ℝ, u ⬝ᵥ (M *ᵥ u) ≤ ‖M‖ * ∑ i : n, u i ^ 2 := fun u ↦ by
    have hcs1 :
        ∑ i : n, ∑ j : n, M i j * (u i * u j) ≤
          Real.sqrt (∑ i : n, ∑ j : n, M i j ^ 2) *
            Real.sqrt (∑ i : n, ∑ j : n, (u i * u j) ^ 2) := by
      simpa only [← Finset.sum_product'] using
        Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ ×ˢ Finset.univ)
          (fun p : n × n ↦ M p.1 p.2) (fun p : n × n ↦ u p.1 * u p.2)
    have hnormM : Real.sqrt (∑ i : n, ∑ j : n, M i j ^ 2) = ‖M‖ := by
      rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
      simp [Real.norm_eq_abs, sq_abs]
    have hnormU :
        Real.sqrt (∑ i : n, ∑ j : n, (u i * u j) ^ 2) = ∑ i : n, u i ^ 2 := by
      have hsq : ∑ i : n, ∑ j : n, (u i * u j) ^ 2 = (∑ i : n, u i ^ 2) ^ 2 := by
        simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [sq]
      rw [hsq, Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ sq_nonneg (u i))]
    calc u ⬝ᵥ (M *ᵥ u)
        = ∑ i : n, ∑ j : n, M i j * (u i * u j) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ‖M‖ * ∑ i : n, u i ^ 2 := by rwa [hnormM, hnormU] at hcs1
  calc (fun i ↦ (w i).re) ⬝ᵥ (M *ᵥ fun i ↦ (w i).re) +
        (fun i ↦ (w i).im) ⬝ᵥ (M *ᵥ fun i ↦ (w i).im)
      ≤ ‖M‖ * ∑ i : n, (w i).re ^ 2 + ‖M‖ * ∑ i : n, (w i).im ^ 2 :=
          add_le_add (hquad _) (hquad _)
    _ = ‖M‖ * ∑ i : n, ‖w i‖ ^ 2 := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          refine congrArg (‖M‖ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

private lemma exists_conjTranspose_eigenvector {n : Type*} [Fintype n]
    {Acl : Matrix n n ℝ} {z : ℂ} {v : n → ℂ} (hv : v ≠ 0)
    (heig : Acl.map (algebraMap ℝ ℂ) *ᵥ v = z • v) :
    ∃ w : n → ℂ, w ≠ 0 ∧ (Acl.map (algebraMap ℝ ℂ))ᴴ *ᵥ w = star z • w := by
  classical
  let Aclℂ : Matrix n n ℂ := Acl.map (algebraMap ℝ ℂ)
  have hdet_z : (Matrix.scalar n z - Aclℂ).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, hv, ?_⟩
    have hmul : Matrix.scalar n z *ᵥ v = z • v := by
      rw [Matrix.scalar_apply]; ext i; rw [Matrix.mulVec_diagonal]; rfl
    rw [Matrix.sub_mulVec, hmul, heig, sub_self]
  have hdet_star : (Matrix.scalar n (star z) - Aclℂᴴ).det = 0 := by
    have hconj : Matrix.scalar n (star z) - Aclℂᴴ = (Matrix.scalar n z - Aclℂ)ᴴ := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [Matrix.scalar_apply, Aclℂ]
      · simp [Matrix.scalar_apply, hij, Ne.symm hij, Aclℂ]
    rw [hconj, Matrix.det_conjTranspose, hdet_z, star_zero]
  rw [← Matrix.exists_mulVec_eq_zero_iff] at hdet_star
  obtain ⟨w, hw_ne, hw0⟩ := hdet_star
  refine ⟨w, hw_ne, ?_⟩
  have hmul : Matrix.scalar n (star z) *ᵥ w = star z • w := by
    rw [Matrix.scalar_apply]; ext i; rw [Matrix.mulVec_diagonal]; rfl
  rw [Matrix.sub_mulVec, hmul, sub_eq_zero] at hw0
  exact hw0.symm

private lemma re_star_dotProduct_conj_pow_eq {n : Type*} [Fintype n] [DecidableEq n]
    {Acl : Matrix n n ℝ} {z : ℂ} {w : n → ℂ}
    (hw_eig : (Acl.map (algebraMap ℝ ℂ))ᴴ *ᵥ w = star z • w) (j : ℕ) (M₀ : Matrix n n ℝ) :
    (star w ⬝ᵥ ((Acl ^ j * M₀ * (Aclᵀ) ^ j).map (algebraMap ℝ ℂ) *ᵥ w)).re =
      ((‖z‖ ^ 2) ^ j) * (star w ⬝ᵥ (M₀.map (algebraMap ℝ ℂ) *ᵥ w)).re := by
  let φ : Matrix n n ℝ →+* Matrix n n ℂ := (algebraMap ℝ ℂ).mapMatrix
  let Aclℂ : Matrix n n ℂ := φ Acl
  have hw_eig' : Aclℂᴴ *ᵥ w = star z • w := hw_eig
  have hAclT_map : φ (Aclᵀ) = Aclℂᴴ := by
    ext i j; simp [φ, Aclℂ, Matrix.conjTranspose_apply]
  have hpow_w : ∀ k : ℕ, (Aclℂᴴ) ^ k *ᵥ w = (star z) ^ k • w := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hw_eig', smul_smul, ← pow_succ]
  change (star w ⬝ᵥ (φ (Acl ^ j * M₀ * (Aclᵀ) ^ j) *ᵥ w)).re = _
  rw [map_mul, map_mul, map_pow, map_pow, hAclT_map, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hpow_w j]
  have hstar_mul :
      star w ⬝ᵥ (Aclℂ ^ j *ᵥ (φ M₀ *ᵥ ((star z) ^ j • w))) =
        star ((Aclℂᴴ) ^ j *ᵥ w) ⬝ᵥ (φ M₀ *ᵥ ((star z) ^ j • w)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.conjTranspose_conjTranspose (Aclℂ ^ j),
      ← Matrix.star_mulVec, Matrix.conjTranspose_pow, Matrix.dotProduct_mulVec]
  rw [hstar_mul, hpow_w j, Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct,
    star_pow, star_star, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_pow,
    RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]
  rfl

/-- **Error-covariance boundedness equivalence (Section 3.1/3.2)**: for a stationary basis $\bar{U}$
and gain $F$ with effective innovation-and-process noise covariance
$Q_{\mathrm{eff}} = G_d G_d^\top + (A_d \bar{U} F) M (A_d \bar{U} F)^\top \succ 0$ and
$P_0 \succeq 0$, the discrete Lyapunov error-covariance iteration
$V_{k+1} = A_{\mathrm{cl}} V_k A_{\mathrm{cl}}^\top + Q_{\mathrm{eff}}$ ($V_0 = P_0$) is
uniformly bounded in Frobenius norm if and only if $A_{\mathrm{cl}} = A_d (I_n - \bar{U} F C)$
is Schur stable. -/
theorem bddAbove_lowRankErrorCovStep_iterate_iff_isSchurStable {n p m r : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [Fintype m] [Fintype r]
    {Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ} {C : Matrix p n ℝ} {M : Matrix p p ℝ}
    {Ubar : Matrix n r ℝ} {F : Matrix r p ℝ} {P₀ : Matrix n n ℝ}
    (hP₀ : P₀.PosSemidef)
    (hQeff : (Gd * Gdᵀ + (Ad * Ubar * F) * M * (Ad * Ubar * F)ᵀ).PosDef) :
    (let V : ℕ → Matrix n n ℝ := Nat.rec P₀ fun _ Vk ↦
        lowRankErrorCovStep Ad Gd C M Ubar F Vk
      open scoped Matrix.Norms.Frobenius in
      BddAbove (Set.range fun k : ℕ ↦ ‖V k‖)) ↔
      (lowRankClosedLoop Ad C Ubar F).IsSchurStable := by
  open scoped Matrix.Norms.Frobenius in
  let Acl : Matrix n n ℝ := lowRankClosedLoop Ad C Ubar F
  let Qeff : Matrix n n ℝ := Gd * Gdᵀ + (Ad * Ubar * F) * M * (Ad * Ubar * F)ᵀ
  let V : ℕ → Matrix n n ℝ := Nat.rec P₀ fun _ Vk ↦ lowRankErrorCovStep Ad Gd C M Ubar F Vk
  have hV_step : ∀ k : ℕ, V (k + 1) = Acl * V k * Aclᵀ + Qeff := fun k ↦ by
    dsimp only [V, Acl, Qeff]
    rw [lowRankClosedLoop_def, lowRankErrorCovStep_def, add_assoc]
  have hV_closed : ∀ k : ℕ,
      V k = Acl ^ k * P₀ * (Aclᵀ) ^ k +
        ∑ j ∈ Finset.range k, Acl ^ j * Qeff * (Aclᵀ) ^ j := fun k ↦ by
    induction k with
    | zero => simp [V]
    | succ k ih =>
      rw [hV_step k, ih, Matrix.mul_add, Matrix.add_mul, Finset.sum_range_succ']
      simp only [pow_zero, Matrix.one_mul, Matrix.mul_one, Matrix.mul_sum, Matrix.sum_mul,
        ← Matrix.mul_assoc]
      have hpow_l : ∀ x : ℕ, Acl * Acl ^ x = Acl ^ (x + 1) := fun x ↦ (pow_succ' Acl x).symm
      have hpow_r : ∀ x : ℕ, Aclᵀ ^ x * Aclᵀ = Aclᵀ ^ (x + 1) := fun x ↦ (pow_succ Aclᵀ x).symm
      simp only [Matrix.mul_assoc, hpow_l, hpow_r]
      abel
  constructor
  · rintro ⟨B, hB⟩
    rw [Matrix.isSchurStable_iff_forall_eigenvalue_norm_lt_one]
    intro z v hv heig
    by_contra hge
    rw [not_lt] at hge
    let φ : Matrix n n ℝ →+* Matrix n n ℂ := (algebraMap ℝ ℂ).mapMatrix
    let Qℂ : Matrix n n ℂ := φ Qeff
    let P₀ℂ : Matrix n n ℂ := φ P₀
    obtain ⟨w, hw_ne, hw_eig⟩ := exists_conjTranspose_eigenvector hv heig
    have hQ_pos : 0 < (star w ⬝ᵥ (Qℂ *ᵥ w)).re :=
      re_star_dotProduct_map_mulVec_pos hQeff hw_ne
    have hP₀_nonneg : 0 ≤ (star w ⬝ᵥ (P₀ℂ *ᵥ w)).re :=
      re_star_dotProduct_map_mulVec_nonneg hP₀ w
    have hquad_step : ∀ (j : ℕ) (M₀ : Matrix n n ℝ),
        (star w ⬝ᵥ (φ (Acl ^ j * M₀ * (Aclᵀ) ^ j) *ᵥ w)).re =
          ((‖z‖ ^ 2) ^ j) * (star w ⬝ᵥ (φ M₀ *ᵥ w)).re :=
      fun j M₀ ↦ re_star_dotProduct_conj_pow_eq hw_eig j M₀
    have hquad_V : ∀ k : ℕ,
        (k : ℝ) * (star w ⬝ᵥ (Qℂ *ᵥ w)).re ≤ (star w ⬝ᵥ (φ (V k) *ᵥ w)).re := fun k ↦ by
      rw [hV_closed k, map_add, Matrix.add_mulVec, dotProduct_add, Complex.add_re, hquad_step k P₀,
        map_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      have hterm0 : 0 ≤ ((‖z‖ ^ 2) ^ k) * (star w ⬝ᵥ (P₀ℂ *ᵥ w)).re :=
        mul_nonneg (by positivity) hP₀_nonneg
      have hsum_ge :
          (k : ℝ) * (star w ⬝ᵥ (Qℂ *ᵥ w)).re ≤
            ∑ j ∈ Finset.range k, (star w ⬝ᵥ (φ (Acl ^ j * Qeff * (Aclᵀ) ^ j) *ᵥ w)).re := by
        calc (k : ℝ) * (star w ⬝ᵥ (Qℂ *ᵥ w)).re
            = ∑ _j ∈ Finset.range k, (star w ⬝ᵥ (Qℂ *ᵥ w)).re := by simp [nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.range k,
                (star w ⬝ᵥ (φ (Acl ^ j * Qeff * (Aclᵀ) ^ j) *ᵥ w)).re := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [hquad_step j Qeff]
              have hpow_ge : (1 : ℝ) ≤ (‖z‖ ^ 2) ^ j := one_le_pow₀ (one_le_pow₀ hge)
              nlinarith
      linarith
    have hw_sq_pos : 0 < ∑ i : n, ‖w i‖ ^ 2 := by
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
      exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
        ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (norm_pos_iff.mpr hi₀)⟩
    obtain ⟨k, hk⟩ :=
      exists_nat_gt ((max B 0 * ∑ i : n, ‖w i‖ ^ 2) / (star w ⬝ᵥ (Qℂ *ᵥ w)).re)
    have hVk_bd : ‖V k‖ ≤ max B 0 := le_trans (hB ⟨k, rfl⟩) (le_max_left _ _)
    have hquad_le : (star w ⬝ᵥ (φ (V k) *ᵥ w)).re ≤ ‖V k‖ * ∑ i : n, ‖w i‖ ^ 2 :=
      re_star_dotProduct_map_mulVec_le_frobenius (V k) w
    have hk_mul : max B 0 * ∑ i : n, ‖w i‖ ^ 2 < (k : ℝ) * (star w ⬝ᵥ (Qℂ *ᵥ w)).re :=
      (div_lt_iff₀ hQ_pos).mp hk
    nlinarith [hquad_V k]
  · intro hschur
    obtain ⟨C₀, hC₀, η, hη, hpow⟩ := hschur.exists_frobenius_pow_bound
    have hpowT : ∀ k : ℕ, ‖(Aclᵀ) ^ k‖ ≤ C₀ * η ^ k := fun k ↦ by
      rw [← Matrix.transpose_pow, Matrix.frobenius_norm_transpose]
      exact hpow k
    refine ⟨C₀ ^ 2 * ‖P₀‖ + C₀ ^ 2 * ‖Qeff‖ / (1 - η ^ 2), ?_⟩
    rintro _ ⟨k, rfl⟩
    change ‖V k‖ ≤ _
    rw [hV_closed k]
    have h1 : ‖Acl ^ k * P₀ * (Aclᵀ) ^ k‖ ≤ C₀ ^ 2 * ‖P₀‖ := by
      calc ‖Acl ^ k * P₀ * (Aclᵀ) ^ k‖
          ≤ ‖Acl ^ k‖ * ‖P₀‖ * ‖(Aclᵀ) ^ k‖ :=
            (Matrix.frobenius_norm_mul _ _).trans
              (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
        _ ≤ (C₀ * η ^ k) * ‖P₀‖ * (C₀ * η ^ k) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hpow k) (norm_nonneg _)) (hpowT k)
              (norm_nonneg _)
              (mul_nonneg (mul_nonneg hC₀.le (pow_nonneg hη.1.le _)) (norm_nonneg _))
        _ = C₀ ^ 2 * ‖P₀‖ * (η ^ k) ^ 2 := by ring
        _ ≤ C₀ ^ 2 * ‖P₀‖ * 1 :=
            mul_le_mul_of_nonneg_left
              (pow_le_one₀ (pow_nonneg hη.1.le _) (pow_le_one₀ hη.1.le hη.2.le))
              (mul_nonneg (sq_nonneg C₀) (norm_nonneg _))
        _ = C₀ ^ 2 * ‖P₀‖ := mul_one _
    have h2 :
        ‖∑ j ∈ Finset.range k, Acl ^ j * Qeff * (Aclᵀ) ^ j‖ ≤
          C₀ ^ 2 * ‖Qeff‖ / (1 - η ^ 2) := by
      calc ‖∑ j ∈ Finset.range k, Acl ^ j * Qeff * (Aclᵀ) ^ j‖
          ≤ ∑ j ∈ Finset.range k, ‖Acl ^ j * Qeff * (Aclᵀ) ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range k, (C₀ ^ 2 * ‖Qeff‖) * (η ^ 2) ^ j := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            calc ‖Acl ^ j * Qeff * (Aclᵀ) ^ j‖
                ≤ ‖Acl ^ j‖ * ‖Qeff‖ * ‖(Aclᵀ) ^ j‖ :=
                  (Matrix.frobenius_norm_mul _ _).trans
                    (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
              _ ≤ (C₀ * η ^ j) * ‖Qeff‖ * (C₀ * η ^ j) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right (hpow j) (norm_nonneg _)) (hpowT j)
                    (norm_nonneg _)
                    (mul_nonneg (mul_nonneg hC₀.le (pow_nonneg hη.1.le _)) (norm_nonneg _))
              _ = (C₀ ^ 2 * ‖Qeff‖) * (η ^ 2) ^ j := by
                  rw [← pow_mul, mul_comm 2 j, pow_mul]; ring
        _ = (C₀ ^ 2 * ‖Qeff‖) * ∑ j ∈ Finset.range k, (η ^ 2) ^ j := by
            rw [Finset.mul_sum]
        _ ≤ (C₀ ^ 2 * ‖Qeff‖) * (1 / (1 - η ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sq_nonneg C₀) (norm_nonneg _))
            have h1m : 0 < 1 - η ^ 2 := by nlinarith [hη.1, hη.2]
            rw [le_div_iff₀ h1m]
            have htel :
                (∑ j ∈ Finset.range k, (η ^ 2) ^ j) * (1 - η ^ 2) = 1 - (η ^ 2) ^ k := by
              rw [mul_sub, mul_one, Finset.sum_mul]
              simp only [← pow_succ]
              rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun j ↦ (η ^ 2) ^ j) k,
                pow_zero]
            have hpow_nn : 0 ≤ (η ^ 2) ^ k := pow_nonneg (sq_nonneg η) k
            linarith
        _ = C₀ ^ 2 * ‖Qeff‖ / (1 - η ^ 2) := by ring
    exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma tendsto_matrix_mul_stab {a b c : Type*} [Fintype b] {α : Type*} {l : Filter α}
    {f : α → Matrix a b ℝ} {g : α → Matrix b c ℝ} {M : Matrix a b ℝ} {N : Matrix b c ℝ}
    (hf : Tendsto f l (𝓝 M)) (hg : Tendsto g l (𝓝 N)) :
    Tendsto (fun x ↦ f x * g x) l (𝓝 (M * N)) :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto.comp (hf.prodMk_nhds hg)

private lemma tendsto_matrix_transpose_stab {a b : Type*} {α : Type*} {l : Filter α}
    {f : α → Matrix a b ℝ} {M : Matrix a b ℝ} (hf : Tendsto f l (𝓝 M)) :
    Tendsto (fun x ↦ (f x)ᵀ) l (𝓝 Mᵀ) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hf j) i

private def tvProd {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℕ → Matrix n n ℝ) (k : ℕ) : ℕ → Matrix n n ℝ
  | 0 => 1
  | m + 1 => A (k + m) * tvProd A k m

private lemma tendsto_tvProd {n : Type*} [Fintype n] [DecidableEq n]
    {A : ℕ → Matrix n n ℝ} {Ahat : Matrix n n ℝ} (hA : Tendsto A atTop (𝓝 Ahat)) (m : ℕ) :
    Tendsto (fun k ↦ tvProd A k m) atTop (𝓝 (Ahat ^ m)) := by
  induction m with
  | zero => simp [tvProd]
  | succ m ih =>
    rw [pow_succ']
    exact tendsto_matrix_mul_stab (hA.comp (tendsto_add_atTop_nat m)) ih

private lemma tv_cov_expansion {n : Type*} [Fintype n] [DecidableEq n]
    {A Q V : ℕ → Matrix n n ℝ} (hV : ∀ k : ℕ, V (k + 1) = A k * V k * (A k)ᵀ + Q k)
    (k m : ℕ) :
    V (k + m) = tvProd A k m * V k * (tvProd A k m)ᵀ +
      ∑ j ∈ Finset.range m,
        tvProd A (k + j + 1) (m - 1 - j) * Q (k + j) *
          (tvProd A (k + j + 1) (m - 1 - j))ᵀ := by
  induction m with
  | zero => simp [tvProd]
  | succ m ih =>
    rw [← add_assoc, hV (k + m), ih]
    have hfirst :
        A (k + m) * (tvProd A k m * V k * (tvProd A k m)ᵀ) * (A (k + m))ᵀ =
          tvProd A k (m + 1) * V k * (tvProd A k (m + 1))ᵀ := by
      simp only [tvProd, Matrix.transpose_mul, Matrix.mul_assoc]
    have hsum :
        A (k + m) *
            (∑ j ∈ Finset.range m,
              tvProd A (k + j + 1) (m - 1 - j) * Q (k + j) *
                (tvProd A (k + j + 1) (m - 1 - j))ᵀ) *
            (A (k + m))ᵀ + Q (k + m) =
          ∑ j ∈ Finset.range (m + 1),
            tvProd A (k + j + 1) (m + 1 - 1 - j) * Q (k + j) *
              (tvProd A (k + j + 1) (m + 1 - 1 - j))ᵀ := by
      rw [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjm : j < m := Finset.mem_range.mp hj
        have hsub : m + 1 - 1 - j = (m - 1 - j) + 1 := by omega
        have hidx : (k + j + 1) + (m - 1 - j) = k + m := by omega
        rw [hsub, tvProd, hidx]
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      · simp [tvProd]
    rw [Matrix.mul_add, Matrix.add_mul, hfirst, add_assoc, hsum]

private lemma tendsto_sum_finset {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (s : Finset ι) {f : ℕ → ι → M} {L : ι → M}
    (hf : ∀ i ∈ s, Tendsto (fun k ↦ f k i) atTop (𝓝 (L i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f k i) atTop (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

open scoped Matrix.Norms.Frobenius in
private lemma exists_nat_frobenius_norm_sub_lt {a b : Type*} [Fintype a] [Fintype b]
    {f : ℕ → Matrix a b ℝ} {M : Matrix a b ℝ} (hf : Tendsto f atTop (𝓝 M))
    {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, ∀ k ≥ K, ‖f k - M‖ < η := by
  have h1 : ∀ i j, Tendsto (fun k ↦ (f k i j - M i j) ^ 2) atTop (𝓝 0) := fun i j ↦ by
    have hij :=
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hf i) j).sub (tendsto_const_nhds (x := M i j))).pow
        2
    simpa using hij
  have hsq : Tendsto (fun k ↦ ∑ i : a, ∑ j : b, (f k i j - M i j) ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_sum_finset Finset.univ fun i _ ↦
      tendsto_sum_finset Finset.univ fun j _ ↦ h1 i j
  have hnorm : Tendsto (fun k ↦ ‖f k - M‖) atTop (𝓝 0) := by
    have heq : (fun k ↦ ‖f k - M‖) =
        fun k ↦ Real.sqrt (∑ i : a, ∑ j : b, (f k i j - M i j) ^ 2) := by
      ext k; rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]; simp [Real.norm_eq_abs, sq_abs]
    rw [heq]; simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hnorm η hη
  exact ⟨K, fun k hk ↦ by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hK k hk⟩

open scoped Matrix.Norms.Frobenius in
private lemma exists_frobenius_norm_bdd_of_tendsto {a b : Type*} [Fintype a] [Fintype b]
    {f : ℕ → Matrix a b ℝ} {M : Matrix a b ℝ} (hf : Tendsto f atTop (𝓝 M)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ k : ℕ, ‖f k‖ ≤ B := by
  obtain ⟨K, hK⟩ := exists_nat_frobenius_norm_sub_lt hf one_pos
  refine ⟨max (1 + ‖M‖)
    ((Finset.range (K + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩ fun j ↦ ‖f j‖),
    (by linarith [norm_nonneg M] : (1 : ℝ) ≤ 1 + ‖M‖).trans (le_max_left _ _), fun k ↦ ?_⟩
  by_cases hk : k ≤ K
  · exact (Finset.le_sup' (fun j ↦ ‖f j‖) (Finset.mem_range.mpr (by omega))).trans
      (le_max_right _ _)
  · calc ‖f k‖ = ‖(f k - M) + M‖ := by simp
      _ ≤ ‖f k - M‖ + ‖M‖ := norm_add_le _ _
      _ ≤ 1 + ‖M‖ := by linarith [hK k (Nat.le_of_not_ge hk)]
      _ ≤ _ := le_max_left _ _

/-- **Time-varying error-covariance boundedness equivalence (Section 3.1/3.2)**:
for a constant principal equilibrium $\bar{U}$, under reachability and observability of
$(A_{\bar{U}}, G_{\bar{U}}, C_{\bar{U}})$, $M \succ 0$, $R_0 \succeq 0$, $P_0 \succeq 0$, and
steady-state effective noise covariance
$Q_{\mathrm{eff}} = G_d G_d^\top + (A_d \bar{U} \tilde{F}_{\bar{U}}) M
(A_d \bar{U} \tilde{F}_{\bar{U}})^\top \succ 0$, the actual low-rank error-covariance sequence
$\tilde{V}_{k|k-1}$ (`lowRankErrorCov`) with time-varying gains
$\tilde{F}_k \to \tilde{F}_{\bar{U}}$ is uniformly bounded in Frobenius norm if and only if the
steady-state closed-loop matrix $A_d (I_n - \bar{U} \tilde{F}_{\bar{U}} C)$ is Schur stable. -/
theorem bddAbove_lowRankErrorCov_const_iff_isSchurStable {n p m r : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    [Fintype m] [Fintype r] [DecidableEq r]
    {Ad : Matrix n n ℝ} {Gd : Matrix n m ℝ} {C : Matrix p n ℝ} {M : Matrix p p ℝ}
    {Ubar : Matrix n r ℝ} {R₀ : Matrix r r ℝ} {P₀ : Matrix n n ℝ}
    (hReach : Matrix.IsControllable (reducedStateMat Ad Ubar) (reducedNoiseMat Gd Ubar))
    (hObs : Matrix.IsObservable (reducedStateMat Ad Ubar) (reducedObsMat C Ubar))
    (hM : M.PosDef) (hR₀ : R₀.PosSemidef) (hP₀ : P₀.PosSemidef)
    (hQeff : (Gd * Gdᵀ + (Ad * Ubar * lowRankSteadyStateGain Ad Gd C M Ubar) * M *
      (Ad * Ubar * lowRankSteadyStateGain Ad Gd C M Ubar)ᵀ).PosDef) :
    (let V := lowRankErrorCov Ad Gd C M (fun _ ↦ Ubar) R₀ P₀
      open scoped Matrix.Norms.Frobenius in
      BddAbove (Set.range fun k : ℕ ↦ ‖V k‖)) ↔
      (lowRankClosedLoop Ad C Ubar (lowRankSteadyStateGain Ad Gd C M Ubar)).IsSchurStable := by
  open scoped Matrix.Norms.Frobenius in
  let V : ℕ → Matrix n n ℝ := lowRankErrorCov Ad Gd C M (fun _ ↦ Ubar) R₀ P₀
  let F : ℕ → Matrix r p ℝ := fun k ↦ lowRankGainSeq Ad Gd C M (fun _ ↦ Ubar) R₀ k
  let Fhat : Matrix r p ℝ := lowRankSteadyStateGain Ad Gd C M Ubar
  let Acl : ℕ → Matrix n n ℝ := fun k ↦ lowRankClosedLoop Ad C Ubar (F k)
  let AclHat : Matrix n n ℝ := lowRankClosedLoop Ad C Ubar Fhat
  let Q : ℕ → Matrix n n ℝ := fun k ↦ Gd * Gdᵀ + (Ad * Ubar * F k) * M * (Ad * Ubar * F k)ᵀ
  let Qhat : Matrix n n ℝ := Gd * Gdᵀ + (Ad * Ubar * Fhat) * M * (Ad * Ubar * Fhat)ᵀ
  have hF_lim : Tendsto F atTop (𝓝 Fhat) := by
    have h1 := tendsto_kalmanGainSeq_kalmanSteadyStateGain hReach hObs hM hR₀
    simpa only [F, Fhat, lowRankGainSeq_const_eq_kalmanGainSeq,
      lowRankSteadyStateGain_def, lowRankSteadyStateCov_def, lowRankKalmanGain_def,
      kalmanSteadyStateGain_def, reducedNoiseMat_mul_transpose] using h1
  have hAcl_lim : Tendsto Acl atTop (𝓝 AclHat) := by
    have hmul : Tendsto (fun k ↦ Ubar * F k * C) atTop (𝓝 (Ubar * Fhat * C)) :=
      tendsto_matrix_mul_stab
        (tendsto_matrix_mul_stab (tendsto_const_nhds (x := Ubar)) hF_lim)
        (tendsto_const_nhds (x := C))
    exact tendsto_matrix_mul_stab (tendsto_const_nhds (x := Ad))
      ((tendsto_const_nhds (x := (1 : Matrix n n ℝ))).sub hmul)
  have hQ_lim : Tendsto Q atTop (𝓝 Qhat) := by
    have hL : Tendsto (fun k ↦ Ad * Ubar * F k) atTop (𝓝 (Ad * Ubar * Fhat)) :=
      tendsto_matrix_mul_stab (tendsto_const_nhds (x := Ad * Ubar)) hF_lim
    have hterm : Tendsto (fun k ↦ (Ad * Ubar * F k) * M * (Ad * Ubar * F k)ᵀ) atTop
        (𝓝 ((Ad * Ubar * Fhat) * M * (Ad * Ubar * Fhat)ᵀ)) :=
      tendsto_matrix_mul_stab (tendsto_matrix_mul_stab hL (tendsto_const_nhds (x := M)))
        (tendsto_matrix_transpose_stab hL)
    exact (tendsto_const_nhds (x := Gd * Gdᵀ)).add hterm
  have hV_step : ∀ k : ℕ, V (k + 1) = Acl k * V k * (Acl k)ᵀ + Q k := fun k ↦ by
    dsimp only [V, Acl, Q, F]
    rw [lowRankErrorCov_succ, lowRankErrorCovStep_def, lowRankClosedLoop_def, add_assoc]
  constructor
  · rintro ⟨B, hB⟩
    rw [Matrix.isSchurStable_iff_forall_eigenvalue_norm_lt_one]
    intro z v hv heig
    by_contra hge
    rw [not_lt] at hge
    let φ : Matrix n n ℝ →+* Matrix n n ℂ := (algebraMap ℝ ℂ).mapMatrix
    let Qℂ : Matrix n n ℂ := φ Qhat
    obtain ⟨w, hw_ne, hw_eig⟩ := exists_conjTranspose_eigenvector hv heig
    have hQ_pos : 0 < (star w ⬝ᵥ (Qℂ *ᵥ w)).re :=
      re_star_dotProduct_map_mulVec_pos hQeff hw_ne
    have hquad_step : ∀ j : ℕ,
        (star w ⬝ᵥ (φ (AclHat ^ j * Qhat * (AclHatᵀ) ^ j) *ᵥ w)).re =
          ((‖z‖ ^ 2) ^ j) * (star w ⬝ᵥ (Qℂ *ᵥ w)).re :=
      fun j ↦ re_star_dotProduct_conj_pow_eq hw_eig j Qhat
    obtain ⟨m, hm⟩ :=
      exists_nat_gt ((max B 0 * ∑ i : n, ‖w i‖ ^ 2) / (star w ⬝ᵥ (Qℂ *ᵥ w)).re)
    let S_m : ℕ → Matrix n n ℝ := fun k ↦
      ∑ j ∈ Finset.range m,
        tvProd Acl (k + j + 1) (m - 1 - j) * Q (k + j) *
          (tvProd Acl (k + j + 1) (m - 1 - j))ᵀ
    let L_m : Matrix n n ℝ :=
      ∑ j ∈ Finset.range m, AclHat ^ (m - 1 - j) * Qhat * (AclHatᵀ) ^ (m - 1 - j)
    have hS_lim : Tendsto S_m atTop (𝓝 L_m) := by
      refine tendsto_sum_finset _ fun j _ ↦ ?_
      have hP : Tendsto (fun k ↦ tvProd Acl (k + j + 1) (m - 1 - j)) atTop
          (𝓝 (AclHat ^ (m - 1 - j))) :=
        (tendsto_tvProd hAcl_lim (m - 1 - j)).comp (tendsto_add_atTop_nat (j + 1))
      have hQ_j : Tendsto (fun k ↦ Q (k + j)) atTop (𝓝 Qhat) :=
        hQ_lim.comp (tendsto_add_atTop_nat j)
      simpa only [← Matrix.transpose_pow] using
        tendsto_matrix_mul_stab (tendsto_matrix_mul_stab hP hQ_j)
          (tendsto_matrix_transpose_stab hP)
    have hquad_S_le : ∀ k : ℕ,
        (star w ⬝ᵥ (φ (S_m k) *ᵥ w)).re ≤ max B 0 * ∑ i : n, ‖w i‖ ^ 2 := fun k ↦ by
      have hVk_psd : (V k).PosSemidef :=
        posSemidef_lowRankErrorCov Ad Gd C (fun _ ↦ Ubar) R₀ hP₀ hM.posSemidef k
      have hrem_nn : 0 ≤ (star w ⬝ᵥ (φ (tvProd Acl k m * V k * (tvProd Acl k m)ᵀ) *ᵥ w)).re :=
        re_star_dotProduct_map_mulVec_nonneg (hVk_psd.mul_mul_conjTranspose_same _) w
      have hVkm_eq := tv_cov_expansion hV_step k m
      have hquad_Vkm :
          (star w ⬝ᵥ (φ (S_m k) *ᵥ w)).re ≤ (star w ⬝ᵥ (φ (V (k + m)) *ᵥ w)).re := by
        rw [hVkm_eq, map_add, Matrix.add_mulVec, dotProduct_add, Complex.add_re]
        linarith
      have hVkm_bd : ‖V (k + m)‖ ≤ max B 0 := le_trans (hB ⟨k + m, rfl⟩) (le_max_left _ _)
      have hquad_le := re_star_dotProduct_map_mulVec_le_frobenius (V (k + m)) w
      have hsum_nn : 0 ≤ ∑ i : n, ‖w i‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      exact hquad_Vkm.trans (hquad_le.trans (mul_le_mul_of_nonneg_right hVkm_bd hsum_nn))
    have hquad_L_lim :
        Tendsto (fun k ↦ (star w ⬝ᵥ (φ (S_m k) *ᵥ w)).re) atTop
          (𝓝 ((star w ⬝ᵥ (φ L_m *ᵥ w)).re)) := by
      have hre : ∀ M₀ : Matrix n n ℝ, (star w ⬝ᵥ (φ M₀ *ᵥ w)).re =
          ∑ i : n, ∑ j : n, (star (w i) * ((M₀ i j : ℂ) * w j)).re := fun M₀ ↦ by
        simp [dotProduct, Matrix.mulVec, φ, Finset.mul_sum, Complex.re_sum]
      simp only [hre]
      refine tendsto_sum_finset Finset.univ fun i _ ↦ tendsto_sum_finset Finset.univ fun j _ ↦ ?_
      have hij := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hS_lim i) j
      exact Complex.continuous_re.continuousAt.tendsto.comp
        (tendsto_const_nhds.mul ((Complex.continuous_ofReal.continuousAt.tendsto.comp hij).mul
          tendsto_const_nhds))
    have hquad_L_le : (star w ⬝ᵥ (φ L_m *ᵥ w)).re ≤ max B 0 * ∑ i : n, ‖w i‖ ^ 2 :=
      le_of_tendsto hquad_L_lim (Eventually.of_forall hquad_S_le)
    have hquad_L_ge : (m : ℝ) * (star w ⬝ᵥ (Qℂ *ᵥ w)).re ≤ (star w ⬝ᵥ (φ L_m *ᵥ w)).re := by
      dsimp only [L_m]
      rw [map_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
      calc (m : ℝ) * (star w ⬝ᵥ (Qℂ *ᵥ w)).re
          = ∑ _j ∈ Finset.range m, (star w ⬝ᵥ (Qℂ *ᵥ w)).re := by simp [nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range m,
              (star w ⬝ᵥ (φ (AclHat ^ (m - 1 - j) * Qhat * (AclHatᵀ) ^ (m - 1 - j)) *ᵥ w)).re := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [hquad_step (m - 1 - j)]
            have hpow_ge : (1 : ℝ) ≤ (‖z‖ ^ 2) ^ (m - 1 - j) := one_le_pow₀ (one_le_pow₀ hge)
            nlinarith
    have hm_mul : max B 0 * ∑ i : n, ‖w i‖ ^ 2 < (m : ℝ) * (star w ⬝ᵥ (Qℂ *ᵥ w)).re :=
      (div_lt_iff₀ hQ_pos).mp hm
    linarith
  · intro hschur
    obtain ⟨C₀, hC₀, η, hη, hpow⟩ := hschur.exists_frobenius_pow_bound
    have hpow0 : Tendsto (fun m : ℕ ↦ C₀ * η ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C₀)).mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hη.1.le hη.2)
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hpow0 (1 / 4) (by norm_num)
    let N : ℕ := max N₀ 1
    have hAclHat_N : ‖AclHat ^ N‖ ≤ 1 / 4 := by
      have h1 := hpow N
      have h2 := hN₀ N (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC₀.le (pow_nonneg hη.1.le N))] at h2
      linarith
    obtain ⟨K₀, hK₀⟩ := exists_nat_frobenius_norm_sub_lt (tendsto_tvProd hAcl_lim N)
      (by norm_num : (0 : ℝ) < 1 / 4)
    have hPhi_bd : ∀ k ≥ K₀, ‖tvProd Acl k N‖ ≤ 1 / 2 := fun k hk ↦ by
      calc ‖tvProd Acl k N‖ = ‖(tvProd Acl k N - AclHat ^ N) + AclHat ^ N‖ := by simp
        _ ≤ ‖tvProd Acl k N - AclHat ^ N‖ + ‖AclHat ^ N‖ := norm_add_le _ _
        _ ≤ 1 / 4 + 1 / 4 := add_le_add (hK₀ k hk).le hAclHat_N
        _ = 1 / 2 := by norm_num
    obtain ⟨M_A, hMA_ge, hMA⟩ := exists_frobenius_norm_bdd_of_tendsto hAcl_lim
    obtain ⟨M_Q, hMQ_ge, hMQ⟩ := exists_frobenius_norm_bdd_of_tendsto hQ_lim
    have htri : ∀ X Y : Matrix n n ℝ, ‖X * Y * Xᵀ‖ ≤ ‖X‖ ^ 2 * ‖Y‖ := fun X Y ↦ by
      calc ‖X * Y * Xᵀ‖ ≤ ‖X * Y‖ * ‖Xᵀ‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖X‖ * ‖Y‖) * ‖Xᵀ‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ = ‖X‖ ^ 2 * ‖Y‖ := by rw [Matrix.frobenius_norm_transpose]; ring
    let M_1 : ℝ := max ‖(1 : Matrix n n ℝ)‖ 1
    have hM1_nn : 0 ≤ M_1 := (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_right _ _)
    have htv_bd : ∀ k m : ℕ, m ≤ N → ‖tvProd Acl k m‖ ≤ M_1 * M_A ^ N := fun k m hm ↦ by
      have hpow_le : ∀ k m : ℕ, ‖tvProd Acl k m‖ ≤ M_1 * M_A ^ m := fun k m ↦ by
        induction m with
        | zero => simp only [tvProd, pow_zero, mul_one]; exact le_max_left _ _
        | succ m ih =>
          rw [tvProd]
          calc ‖Acl (k + m) * tvProd Acl k m‖
              ≤ ‖Acl (k + m)‖ * ‖tvProd Acl k m‖ := Matrix.frobenius_norm_mul _ _
            _ ≤ M_A * (M_1 * M_A ^ m) :=
                mul_le_mul (hMA (k + m)) ih (norm_nonneg _) (by linarith)
            _ = M_1 * M_A ^ (m + 1) := by rw [pow_succ]; ring
      exact (hpow_le k m).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hMA_ge hm) hM1_nn)
    let C_step : ℝ := (N : ℝ) * (M_1 * M_A ^ N) ^ 2 * M_Q
    let B₀ : ℝ := max (4 / 3 * C_step)
      ((Finset.range (K₀ + N)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ fun j ↦ ‖V j‖)
    have hV_bd : ∀ k : ℕ, ‖V k‖ ≤ B₀ := fun k ↦ by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        by_cases hk : k < K₀ + N
        · exact (Finset.le_sup' (fun j ↦ ‖V j‖) (Finset.mem_range.mpr hk)).trans
            (le_max_right _ _)
        · let k₀ : ℕ := k - N
          have hk₀_eq : k = k₀ + N := by omega
          have hk₀_lt : k₀ < k := by omega
          rw [hk₀_eq, tv_cov_expansion hV_step k₀ N]
          have h1 : ‖tvProd Acl k₀ N * V k₀ * (tvProd Acl k₀ N)ᵀ‖ ≤ (1 / 4) * ‖V k₀‖ :=
            (htri _ _).trans ((mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) (hPhi_bd k₀ (by omega)) 2)
              (norm_nonneg _)).trans_eq (by ring))
          have h2 :
              ‖∑ j ∈ Finset.range N,
                tvProd Acl (k₀ + j + 1) (N - 1 - j) * Q (k₀ + j) *
                  (tvProd Acl (k₀ + j + 1) (N - 1 - j))ᵀ‖ ≤ C_step := by
            refine (norm_sum_le _ _).trans
              ((Finset.sum_le_sum (g := fun _ ↦ (M_1 * M_A ^ N) ^ 2 * M_Q)
                fun j _ ↦ ?_).trans_eq (by simp [C_step, mul_assoc]))
            exact (htri _ _).trans (mul_le_mul
              (pow_le_pow_left₀ (norm_nonneg _) (htv_bd (k₀ + j + 1) (N - 1 - j) (by omega)) 2)
              (hMQ (k₀ + j)) (norm_nonneg _) (by positivity))
          have hB₀_ge : 4 / 3 * C_step ≤ B₀ := le_max_left _ _
          have hk₀_bd : ‖V k₀‖ ≤ B₀ := ih k₀ hk₀_lt
          exact (norm_add_le _ _).trans (by linarith)
    exact ⟨B₀, by rintro _ ⟨k, rfl⟩; exact hV_bd k⟩

/-- **Rank criterion for error-covariance boundedness (`SICE24.tex:416`)**:
for a sampled-data controllable continuous-time system $(A, G)$ with $h > 0$, $(C, A_d)$ observable,
$\det H \ne 0$, principal equilibrium $\bar{U} \in \mathcal{U}(A, r)$, $R_0 \succeq 0$, and
$P_0 \succeq 0$, the actual low-rank error-covariance sequence $\tilde{V}_{k|k-1}$
(`lowRankErrorCov`) is uniformly bounded in Frobenius norm if and only if $r \ge r'$, where
$r' = \mathrm{unstableEigenvalueCount}(A)$. -/
theorem bddAbove_lowRankErrorCov_const_iff_rank_le {n p q r : Type*}
    [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
    [Fintype q] [Fintype r] [DecidableEq r]
    {A : Matrix n n ℝ} {G : Matrix n q ℝ} {C : Matrix p n ℝ} {H : Matrix p p ℝ}
    {Ubar : Matrix n r ℝ} {R₀ : Matrix r r ℝ} {P₀ : Matrix n n ℝ} {h : ℝ}
    (hh : 0 < h) (hctrl : Matrix.IsControllable A G)
    (hObs : Matrix.IsObservable (discretizedStateMat A h) C)
    (hH : H.det ≠ 0) (hUbar : Ubar ∈ ojaPrincipalSet A)
    (hR₀ : R₀.PosSemidef) (hP₀ : P₀.PosSemidef) :
    (let Ad := discretizedStateMat A h
      let Gd := discretizedNoiseMat A G h
      let V := lowRankErrorCov Ad Gd C (obsNoiseCov H) (fun _ ↦ Ubar) R₀ P₀
      open scoped Matrix.Norms.Frobenius in
      BddAbove (Set.range fun k : ℕ ↦ ‖V k‖)) ↔
      unstableEigenvalueCount A ≤ Fintype.card r := by
  let Ad := discretizedStateMat A h
  let Gd := discretizedNoiseMat A G h
  let M := obsNoiseCov H
  have hM : M.PosDef := posDef_obsNoiseCov_of_det_ne_zero hH
  have hQ_pd : (Gd * Gdᵀ).PosDef := by
    rw [mul_transpose_discretizedNoiseMat A G hh.le]
    exact posDef_discretizedNoiseCov_of_isControllable hctrl hh
  have hReach_red : Matrix.IsControllable (reducedStateMat Ad Ubar) (reducedNoiseMat Gd Ubar) :=
    isControllable_reduced_of_posDef_noiseCov Ad hQ_pd
      (Matrix.mem_stiefelMatrixSet_iff.mp hUbar.1.1)
  have hObs_red : Matrix.IsObservable (reducedStateMat Ad Ubar) (reducedObsMat C Ubar) :=
    isObservable_reduced_of_isObservable_discretized hObs hUbar.1
  have hQeff : (Gd * Gdᵀ + (Ad * Ubar * lowRankSteadyStateGain Ad Gd C M Ubar) * M *
      (Ad * Ubar * lowRankSteadyStateGain Ad Gd C M Ubar)ᵀ).PosDef := by
    have hpsd := Matrix.PosSemidef.mul_mul_conjTranspose_same hM.posSemidef
      (Ad * Ubar * lowRankSteadyStateGain Ad Gd C M Ubar)
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hpsd
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (hQ_pd.isHermitian.add hpsd.isHermitian) fun x hx ↦ ?_
    have h1 := hQ_pd.dotProduct_mulVec_pos hx
    have h2 := hpsd.dotProduct_mulVec_nonneg x
    simp only [Matrix.add_mulVec, dotProduct_add]
    linarith
  exact (bddAbove_lowRankErrorCov_const_iff_isSchurStable hReach_red hObs_red hM hR₀ hP₀
    hQeff).trans (lowRankClosedLoop_isSchurStable_iff_of_posDef_noiseCov hh hctrl hObs hUbar hM)

end ErrorCovarianceBoundedness

/-! ### 4. Concrete Section 4 Non-Vacuity Witness -/

section ConcreteWitness

/-- **Concrete Section 4 non-vacuity witness**: on the $3 \times 3$ continuous-time system with
$A = \mathrm{diag}(1, 2, -1)$ ($r' = 2$ Hurwitz-unstable eigenvalues), $G = I_3$,
$C = \begin{bmatrix} 1 & 0 & 1 \\ 0 & 1 & 0 \end{bmatrix}$, $H = I_2$, $h = 1$, and
$\bar{U} = \begin{bmatrix} 1 & 0 \\ 0 & 1 \\ 0 & 0 \end{bmatrix}$, all hypotheses of Lemma 4,
Proposition 4, Proposition 5, Proposition 6, and Theorem 1 hold simultaneously:
- `unstableEigenvalueCount A = 2` (`= Fintype.card (Fin 2)`),
- $\bar{U} \in \mathcal{U}(A, 2)$,
- $(A_d, G_d)$ and $(A_{\bar{U}}, G_{\bar{U}})$ are reachable,
- $(C, A_d)$ and $(C_{\bar{U}}, A_{\bar{U}})$ are observable,
- $\tilde{R}_{\bar{U}} \succ 0$, and
- the full closed-loop matrix $A_d (I_3 - \bar{U} \tilde{F}_{\bar{U}} C)$ is Schur stable. -/
theorem exists_lowRankKalmanFilter_fin_three_witness :
    ∃ (A G : Matrix (Fin 3) (Fin 3) ℝ) (C : Matrix (Fin 2) (Fin 3) ℝ)
      (H : Matrix (Fin 2) (Fin 2) ℝ) (h : ℝ) (Ubar : Matrix (Fin 3) (Fin 2) ℝ),
      0 < h ∧
      unstableEigenvalueCount A = 2 ∧
      Ubar ∈ ojaPrincipalSet A ∧
      Matrix.IsControllable A G ∧
      Matrix.IsControllable (discretizedStateMat A h) (discretizedNoiseMat A G h) ∧
      Matrix.IsControllable (reducedStateMat (discretizedStateMat A h) Ubar)
        (reducedNoiseMat (discretizedNoiseMat A G h) Ubar) ∧
      Matrix.IsObservable (discretizedStateMat A h) C ∧
      Matrix.IsObservable (reducedStateMat (discretizedStateMat A h) Ubar)
        (reducedObsMat C Ubar) ∧
      (obsNoiseCov H).PosDef ∧
      (lowRankSteadyStateCov (discretizedStateMat A h) (discretizedNoiseMat A G h)
        C (obsNoiseCov H) Ubar).PosDef ∧
      (lowRankClosedLoop (discretizedStateMat A h) C Ubar
        (lowRankSteadyStateGain (discretizedStateMat A h)
          (discretizedNoiseMat A G h) C (obsNoiseCov H) Ubar)).IsSchurStable := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, -1]
  let G : Matrix (Fin 3) (Fin 3) ℝ := 1
  let C : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 1; 0, 1, 0]
  let H : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Ubar : Matrix (Fin 3) (Fin 2) ℝ := !![1, 0; 0, 1; 0, 0]
  let Up : Matrix (Fin 3) (Fin 1) ℝ := !![0; 0; 1]
  have hA_char :
      A.charpoly = (X - Polynomial.C 1) * (X - Polynomial.C 2) * (X + Polynomial.C 1) := by
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_three]
    have hv0 : (![1, 2, -1] : Fin 3 → ℝ) 0 = 1 := rfl
    have hv1 : (![1, 2, -1] : Fin 3 → ℝ) 1 = 2 := rfl
    have hv2 : (![1, 2, -1] : Fin 3 → ℝ) 2 = -1 := rfl
    rw [hv0, hv1, hv2]
    simp only [map_one, map_ofNat, map_neg]
    ring
  have hA_roots :
      (A.charpoly.map (algebraMap ℝ ℂ)).roots = {(1 : ℂ), (2 : ℂ), (-1 : ℂ)} := by
    rw [hA_char]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_C]
    rw [Polynomial.roots_mul
          (((monic_X_sub_C _).mul (monic_X_sub_C _)).mul (monic_X_add_C _)).ne_zero,
      Polynomial.roots_mul ((monic_X_sub_C _).mul (monic_X_sub_C _)).ne_zero,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_add_C]
    ext z
    simp
  have hunst : unstableEigenvalueCount A = 2 := by
    rw [unstableEigenvalueCount, hA_roots]
    have hfilt :
        (Multiset.filter (fun z : ℂ ↦ 0 ≤ z.re) {(1 : ℂ), (2 : ℂ), (-1 : ℂ)}) =
          {(1 : ℂ), (2 : ℂ)} := by
      rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons,
        Multiset.filter_cons_of_pos _ (by norm_num),
        Multiset.filter_cons_of_pos _ (by norm_num),
        Multiset.filter_singleton, ite_eq_right (by norm_num)]
      norm_num
    rw [hfilt]
    norm_num
  have hU_st : Ubar ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ubar, Matrix.mul_apply, Fin.sum_univ_three]
  have hUp_orth : Up.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j; simp [Up, Matrix.mul_apply, Fin.sum_univ_three]
  have horth : Ubarᵀ * Up = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ubar, Up, Matrix.mul_apply, Fin.sum_univ_three]
  have hsum : Ubar * Ubarᵀ + Up * Upᵀ = 1 := by
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Matrix.one_apply,
      Fin.sum_univ_two, Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;> simp [Ubar, Up]
  have hU_eq : Ubar ∈ ojaEquilibriumSet A := by
    rw [mem_ojaEquilibriumSet_iff]
    refine ⟨hU_st, ?_⟩
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, sub_eq_zero,
      Matrix.mul_assoc Ubar Ubarᵀ, Matrix.mul_assoc Ubar (Ubarᵀ * A)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Ubar, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
  have hU_mat : Ubarᵀ * A * Ubar = Matrix.diagonal ![1, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Ubar, Matrix.mul_apply, Fin.sum_univ_three]
  have hUp_mat : Upᵀ * A * Up = Matrix.diagonal ![-1] := by
    ext i j; fin_cases i; fin_cases j; simp [A, Up, Matrix.mul_apply, Fin.sum_univ_three]
  have hcard_dom :
      ((A.charpoly.map (algebraMap ℝ ℂ)).roots.filter (fun z : ℂ ↦ 0 < z.re)).card = 2 := by
    rw [hA_roots]
    have hfilt :
        (Multiset.filter (fun z : ℂ ↦ 0 < z.re) {(1 : ℂ), (2 : ℂ), (-1 : ℂ)}) =
          {(1 : ℂ), (2 : ℂ)} := by
      rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons,
        Multiset.filter_cons_of_pos _ (by norm_num),
        Multiset.filter_cons_of_pos _ (by norm_num),
        Multiset.filter_singleton, ite_eq_right (by norm_num)]
      norm_num
    rw [hfilt]
    norm_num
  have hU_prin : Ubar ∈ ojaPrincipalSet A := by
    rw [mem_ojaPrincipalSet_iff_compl_charpoly hUp_orth horth hsum]
    refine ⟨hU_eq, 0, hcard_dom, ?_, ?_⟩
    · intro z hz
      rw [hU_mat, Matrix.charpoly_diagonal, Fin.prod_univ_two] at hz
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_one, map_ofNat,
        map_mul, map_sub, aeval_X, mul_eq_zero, sub_eq_zero] at hz
      rcases hz with rfl | rfl <;> norm_num
    · intro z hz
      rw [hUp_mat, Matrix.charpoly_diagonal, Fin.prod_univ_one] at hz
      simp only [Matrix.cons_val_zero, map_neg, map_one, map_sub, aeval_X, sub_eq_zero] at hz
      rw [hz]; norm_num
  have hctrl : Matrix.IsControllable A G := by
    rw [Matrix.isControllable_iff_reachableSubmoduleUpTo_card, Submodule.eq_top_iff']
    intro x
    have hx : (A ^ 0 * G) *ᵥ x ∈ Matrix.reachableSubmoduleUpTo A G (Fintype.card (Fin 3)) :=
      Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by simp) x
    simpa [G] using hx
  have hreach_pair :=
    isControllable_discretized_and_reduced_of_isControllable hctrl zero_lt_one
      (Matrix.mem_stiefelMatrixSet_iff.mp hU_st)
  have hAd_diag :
      discretizedStateMat A 1 = Matrix.diagonal ![Real.exp 1, Real.exp 2, Real.exp (-1)] := by
    rw [discretizedStateMat_def, one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.exp_diagonal, ← Real.exp_eq_exp_ℝ]
  have hObsAd : Matrix.IsObservable (discretizedStateMat A 1) C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have h00 := congrFun (hx 0) 0
    have h01 := congrFun (hx 0) 1
    have h10 := congrFun (hx 1) 0
    simp only [pow_zero, pow_one, hAd_diag, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.mul_apply, Matrix.one_apply, Matrix.diagonal_apply, Fin.isValue, Pi.zero_apply]
      at h00 h01 h10
    norm_num [C] at h00 h01 h10
    have hexp_ne : Real.exp 1 - Real.exp (-1) ≠ 0 := by
      have hlt : Real.exp (-1) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
      linarith
    have hx2 : x 2 = 0 := by
      have hcomb : (Real.exp 1 - Real.exp (-1)) * x 2 =
          Real.exp 1 * (x 0 + x 2) - (Real.exp 1 * x 0 + Real.exp (-1) * x 2) := by ring
      rw [h00, h10, mul_zero, sub_zero, mul_eq_zero] at hcomb
      exact hcomb.resolve_left hexp_ne
    have hx0 : x 0 = 0 := by linarith
    have hx1 : x 1 = 0 := h01
    ext i; fin_cases i <;> simp [hx0, hx1, hx2]
  have hObsU :
      Matrix.IsObservable (reducedStateMat (discretizedStateMat A 1) Ubar)
        (reducedObsMat C Ubar) :=
    isObservable_reduced_of_isObservable_discretized hObsAd hU_eq
  have hM : (obsNoiseCov H).PosDef := by
    rw [obsNoiseCov_def]
    simp only [H, Matrix.transpose_one, Matrix.mul_one]
    exact Matrix.PosDef.one
  have hR_pos := posDef_lowRankSteadyStateCov hreach_pair.2 hObsU hM
  have hcl_schur :
      (lowRankClosedLoop (discretizedStateMat A 1) C Ubar
        (lowRankSteadyStateGain (discretizedStateMat A 1)
          (discretizedNoiseMat A G 1) C (obsNoiseCov H) Ubar)).IsSchurStable :=
    (lowRankClosedLoop_isSchurStable_iff zero_lt_one hU_prin hreach_pair.2 hObsU hM).mpr
      (by simp [hunst])
  exact ⟨A, G, C, H, 1, Ubar, zero_lt_one, hunst, hU_prin, hctrl, hreach_pair.1, hreach_pair.2,
    hObsAd, hObsU, hM, hR_pos, hcl_schur⟩

end ConcreteWitness

end Papers.arxiv_2407_05675
