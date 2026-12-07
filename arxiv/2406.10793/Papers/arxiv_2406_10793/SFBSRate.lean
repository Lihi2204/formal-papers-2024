module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "Symplectic
   Extra-gradient Type Method for Solving General Non-monotone Inclusion Problem",
   arXiv:2406.10793, https://arxiv.org/abs/2406.10793. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Order.SaddlePoint
public import Papers.arxiv_2406_10793.Defs

import PaperLib.Optimization.GameTheory.ZeroSum
import PaperLib.Optimization.MonotoneOperator.SmoothMonotone
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# SFBS Convergence Rates, Variational Inequalities, and Matrix Games (`arxiv-2406.10793`)

General `s`-step and `1 / L`-step convergence rate theory for the Symplectic Forward-Backward
Splitting (SFBS) method (`al:sfbsm`, `lya:seg+`, `thm:sfbsmrate`), equivalence between the
monotone inclusion `0 ∈ F(z) + N_C(z)` and the Stampacchia variational inequality, the matrix
game saddle-point formulation (`ex:matrixgame`), and concrete non-degenerate witnesses.

## Main declarations

- General `s`-step SFBS Lyapunov analysis (for reuse in `SharperRate.lean`):
  `sfbsStep_z_succ_eq`, `sfbsStep_sub_zHalf_eq`, `sfbsStep_norm_sub_zHalf_sq_le`,
  `sfbsStep_nat_mul_z_sub`, `sfbsStep_r_mul_z_sub_u`, `sfbsStep_lyap_diff_le`,
  `sfbsStep_lyap_antitone`, `sfbsStep_lyap_lower_bound`, `sfbsStep_lyap_nonneg`,
  `sfbsStep_norm_sq_le_of_mem`, `sfbsStep_rate_of_mem`, `sfbsStep_rate_sq`,
  `sfbsStep_summable`, `sfbsStep_tsum_le_of_mem`, `sfbsStep_tsum_le`,
  `sfbsStep_summable_nat_mul_norm_sq`.
- Specialization to `s = 1 / L` (`thm:sfbsmrate`): `sfbs_lyap_diff_le`, `sfbs_lyap_antitone`,
  `sfbs_lyap_nonneg`, `sfbs_rate_sq`, `sfbs_last_iterate_rate`, `sfbs_summable`, `sfbs_tsum_le`.
- Stampacchia variational inequality equivalence: `stampacchiaVI_iff_zeroSet`,
  `stampacchiaVI_set_eq_zeroSet`, `isSetMonotone_ofFun_add_convexNormalCone`.
- Matrix game saddle-point formulation (`ex:matrixgame`): `matrixGameDomain`, `matrixGameOp`,
  `isMonotoneOperator_matrixGameOp`, `norm_matrixGameOp_sq_le`, `lipschitz_matrixGameOp`,
  `isMaximalMonotone_opAdd_matrixGameOp`, `isSaddlePointOn_matrixGame_iff_zero_mem_opAdd`,
  `isSaddlePointOn_matrixGame_iff_vi`.
- Joint non-degenerate witnesses: `exists_nontrivial_sfbs_nonmonotone_comonotone_witness`,
  `exists_nontrivial_matrixGame_sfbs_witness`.

## Source correspondence

- `Manuscript.tex:247-377` (`thm:sfbsmrate`)
- `Manuscript.tex:381-388` (Stampacchia VI equivalence)
- `Manuscript.tex:389-397` (`ex:matrixgame`)

## Formalization Notes

In `Manuscript.tex:335`, the bound on part `II` of the Lyapunov difference omits the
`+ 2 * D * ρ * k ^ 2 * ‖Ttilde(z_k)‖ ^ 2` term, which cancels identically against `I` in
`Manuscript.tex:351` (`‖Ttilde(z_k)‖ ^ 2` has total coefficient `0` in `E(k + 1) - E(k)`).
-/

public section

namespace Papers.arxiv_2406_10793

open Filter Metric MonotoneOperator Optimization Topology VariationalAnalysis
open scoped InnerProductSpace Matrix

/-! ## General `s`-Step SFBS Lyapunov Descent and Convergence Rates -/

section GeneralSFBS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
private lemma infDist_sq_le_of_forall_mem {S : Set H} (hne : S.Nonempty) (z₀ : H)
    {A K : ℝ} (hK : 0 ≤ K) (h : ∀ z_star ∈ S, A ≤ K * ‖z₀ - z_star‖ ^ 2) :
    A ≤ K * infDist z₀ S ^ 2 := by
  have hcont : Continuous fun ε : ℝ ↦ K * (infDist z₀ S + ε) ^ 2 := by fun_prop
  have htend : Tendsto (fun ε : ℝ ↦ K * (infDist z₀ S + ε) ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (K * infDist z₀ S ^ 2)) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨z_star, hz, hdist⟩ := (infDist_lt_iff hne).mp (lt_add_of_pos_right _ hε)
  rw [dist_eq_norm] at hdist
  exact (h z_star hz).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hdist.le 2) hK)

private lemma step_coef_nonneg {s ρ r D : ℝ} (hr : 1 < r) (hD : D ≤ (r - 1) * (s + 2 * ρ)) :
    0 ≤ s / 2 + ρ - D / (2 * (r - 1)) := by
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  linarith [(div_le_iff₀ (by positivity : 0 < 2 * (r - 1))).mpr
    (show D ≤ (s / 2 + ρ) * (2 * (r - 1)) by linarith)]

private lemma r_cube_sub_sq_nonneg {r : ℝ} (hr : 1 < r) : 0 ≤ r ^ 3 - r ^ 2 := by nlinarith

/-- Resolvent rewrite for general `s`-step SFBS:
`z_{k+1} = \tilde{z}_{k+1} - s(F(z_{k+1/2}) + \tilde{G}_{k+1}) - (k/(k+r))(2\rho)\tilde{T}_k`. -/
theorem sfbsStep_z_succ_eq {F : H → H} {G : H → Set H} {s : ℝ} (hs : 0 < s)
    (ρ r D : ℝ) (z₀ : H) (k : ℕ) :
    sfbsStepZ F G s ρ r D z₀ (k + 1) = sfbsStepZTilde F G s ρ r D z₀ k -
      s • (F (sfbsStepZHalf F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ (k + 1)) -
      (((k : ℝ) / ((k : ℝ) + r)) * (2 * ρ)) •
        (F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k) := by
  have hsmul : s • sfbsStepGTilde F G s ρ r D z₀ (k + 1) =
      sfbsStepZTilde F G s ρ r D z₀ k - sfbsStepZ F G s ρ r D z₀ (k + 1) -
        s • F (sfbsStepZHalf F G s ρ r D z₀ k) -
        (((k : ℝ) / ((k : ℝ) + r)) * (2 * ρ)) •
          (F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k) := by
    rw [sfbsStepGTilde_succ, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
  have h1 : sfbsStepZ F G s ρ r D z₀ (k + 1) + s • sfbsStepGTilde F G s ρ r D z₀ (k + 1) =
      sfbsStepZTilde F G s ρ r D z₀ k - s • F (sfbsStepZHalf F G s ρ r D z₀ k) -
        (((k : ℝ) / ((k : ℝ) + r)) * (2 * ρ)) •
          (F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k) := by
    rw [hsmul]; abel
  have hsub : sfbsStepZ F G s ρ r D z₀ (k + 1) =
      (sfbsStepZ F G s ρ r D z₀ (k + 1) + s • sfbsStepGTilde F G s ρ r D z₀ (k + 1)) -
        s • sfbsStepGTilde F G s ρ r D z₀ (k + 1) := by abel
  rw [hsub, h1]; simp only [smul_add]; abel

/-- Identity `z_{k+1} - z_{k+1/2} = s ((k/(k+r))\tilde{T}_k - F(z_{k+1/2}) - \tilde{G}_{k+1})`. -/
theorem sfbsStep_sub_zHalf_eq {F : H → H} {G : H → Set H} {s : ℝ} (hs : 0 < s)
    (ρ r D : ℝ) (z₀ : H) (k : ℕ) :
    sfbsStepZ F G s ρ r D z₀ (k + 1) - sfbsStepZHalf F G s ρ r D z₀ k =
      s • (((k : ℝ) / ((k : ℝ) + r)) •
          (F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k) -
        F (sfbsStepZHalf F G s ρ r D z₀ k) - sfbsStepGTilde F G s ρ r D z₀ (k + 1)) := by
  rw [sfbsStep_z_succ_eq hs, sfbsStepZHalf_def]
  simp only [smul_add, smul_sub, smul_smul]; match_scalars <;> ring

/-- Midpoint Lipschitz bound (Eq. (14) `eq:usefulthm1_c`) for general `s`-step SFBS. -/
theorem sfbsStep_norm_sub_zHalf_sq_le {F : H → H} {G : H → Set H} {s : ℝ} (hs : 0 < s)
    (hF : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖) (ρ r D : ℝ) (z₀ : H) (k : ℕ) :
    ‖F (sfbsStepZ F G s ρ r D z₀ (k + 1)) - F (sfbsStepZHalf F G s ρ r D z₀ k)‖ ^ 2 ≤
      ‖((k : ℝ) / ((k : ℝ) + r)) •
          (F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k) -
        F (sfbsStepZHalf F G s ρ r D z₀ k) - sfbsStepGTilde F G s ρ r D z₀ (k + 1)‖ ^ 2 := by
  have hlip := hF (sfbsStepZ F G s ρ r D z₀ (k + 1)) (sfbsStepZHalf F G s ρ r D z₀ k)
  rw [sfbsStep_sub_zHalf_eq hs, norm_smul, Real.norm_of_nonneg hs.le,
    ← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul] at hlip
  exact pow_le_pow_left₀ (norm_nonneg _) hlip 2

/-- Algebraic identity (Eq. (12) `eq:usefulthm1_a` generalized to step `s`):
`k(z_{k+1}-z_k) = r(u_k-z_{k+1}) - (k+r)s(F(z_{k+1/2})+\tilde{G}_{k+1}) - 2\rho k\tilde{T}_k`.
-/
theorem sfbsStep_nat_mul_z_sub {F : H → H} {G : H → Set H} {s : ℝ} (hs : 0 < s)
    {r : ℝ} (hr : 1 < r) (ρ D : ℝ) (z₀ : H) (k : ℕ) :
    (k : ℝ) • (sfbsStepZ F G s ρ r D z₀ (k + 1) - sfbsStepZ F G s ρ r D z₀ k) =
      r • (sfbsStepU F G s ρ r D z₀ k - sfbsStepZ F G s ρ r D z₀ (k + 1)) -
        (((k : ℝ) + r) * s) •
          (F (sfbsStepZHalf F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ (k + 1)) -
        (2 * ρ * (k : ℝ)) •
          (F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k) := by
  have hkr : (k : ℝ) + r ≠ 0 := (by positivity : 0 < (k : ℝ) + r).ne'
  rw [sfbsStep_z_succ_eq hs, sfbsStepZTilde_def]
  simp only [smul_add, smul_sub, smul_smul]; match_scalars <;> (field_simp [hkr]; ring)

/-- Algebraic identity (Eq. (13) `eq:usefulthm1_b` generalized to step `s`):
`r(z_k - u_k) = -(k+r)(z_{k+1}-z_k) - (k+r)s(F(z_{k+1/2})+\tilde{G}_{k+1}) - 2\rho k\tilde{T}_k`.
-/
theorem sfbsStep_r_mul_z_sub_u {F : H → H} {G : H → Set H} {s : ℝ} (hs : 0 < s)
    {r : ℝ} (hr : 1 < r) (ρ D : ℝ) (z₀ : H) (k : ℕ) :
    r • (sfbsStepZ F G s ρ r D z₀ k - sfbsStepU F G s ρ r D z₀ k) =
      -((k : ℝ) + r) • (sfbsStepZ F G s ρ r D z₀ (k + 1) - sfbsStepZ F G s ρ r D z₀ k) -
        (((k : ℝ) + r) * s) •
          (F (sfbsStepZHalf F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ (k + 1)) -
        (2 * ρ * (k : ℝ)) •
          (F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k) := by
  have h1 := sfbsStep_nat_mul_z_sub (F := F) (G := G) hs hr ρ D z₀ k
  have hsum : ((k : ℝ) + r) • (sfbsStepZ F G s ρ r D z₀ (k + 1) - sfbsStepZ F G s ρ r D z₀ k) +
      r • (sfbsStepZ F G s ρ r D z₀ k - sfbsStepU F G s ρ r D z₀ k) =
      (k : ℝ) • (sfbsStepZ F G s ρ r D z₀ (k + 1) - sfbsStepZ F G s ρ r D z₀ k) -
        r • (sfbsStepU F G s ρ r D z₀ k - sfbsStepZ F G s ρ r D z₀ (k + 1)) := by
    simp only [add_smul, smul_sub]; abel
  have h2 : ((k : ℝ) + r) • (sfbsStepZ F G s ρ r D z₀ (k + 1) - sfbsStepZ F G s ρ r D z₀ k) +
      r • (sfbsStepZ F G s ρ r D z₀ k - sfbsStepU F G s ρ r D z₀ k) =
      -(((k : ℝ) + r) * s) •
          (F (sfbsStepZHalf F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ (k + 1)) -
        (2 * ρ * (k : ℝ)) •
          (F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k) := by
    rw [hsum, h1]; simp only [neg_smul]; abel
  calc r • (sfbsStepZ F G s ρ r D z₀ k - sfbsStepU F G s ρ r D z₀ k)
      = (((k : ℝ) + r) • (sfbsStepZ F G s ρ r D z₀ (k + 1) - sfbsStepZ F G s ρ r D z₀ k) +
          r • (sfbsStepZ F G s ρ r D z₀ k - sfbsStepU F G s ρ r D z₀ k)) -
        ((k : ℝ) + r) • (sfbsStepZ F G s ρ r D z₀ (k + 1) - sfbsStepZ F G s ρ r D z₀ k) := by abel
    _ = _ := by rw [h2]; simp only [neg_smul, add_smul]; abel

private lemma sfbsStep_s_cancel_ineq {k : ℕ} {r : ℝ} (a b c t : H)
    (hlip : ‖a - b‖ ^ 2 ≤ ‖((k : ℝ) / ((k : ℝ) + r)) • t - b - c‖ ^ 2) :
    -⟪a, b⟫_ℝ + ⟪b, ((k : ℝ) / ((k : ℝ) + r)) • t - c⟫_ℝ +
        ⟪c, ((k : ℝ) / ((k : ℝ) + r)) • t - (a + c)⟫_ℝ ≤
      (1 / 2 : ℝ) * (((k : ℝ) / ((k : ℝ) + r)) ^ 2 * ‖t‖ ^ 2 - ‖a + c‖ ^ 2) := by
  set q : H := ((k : ℝ) / ((k : ℝ) + r)) • t
  have hsq : ‖q - b - c‖ ^ 2 =
      ‖q‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 - 2 * ⟪q, b⟫_ℝ - 2 * ⟪q, c⟫_ℝ + 2 * ⟪b, c⟫_ℝ := by
    rw [sub_sub, norm_sub_sq_real, norm_add_sq_real, inner_add_right]; ring
  have hqnorm : ‖q‖ ^ 2 = ((k : ℝ) / ((k : ℝ) + r)) ^ 2 * ‖t‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have h1 : ⟪b, q - c⟫_ℝ = ⟪q, b⟫_ℝ - ⟪b, c⟫_ℝ := by rw [inner_sub_right, real_inner_comm b q]
  have h2 : ⟪c, q - (a + c)⟫_ℝ = ⟪q, c⟫_ℝ - ⟪a, c⟫_ℝ - ‖c‖ ^ 2 := by
    rw [inner_sub_right, inner_add_right, real_inner_comm c q, real_inner_comm c a,
      real_inner_self_eq_norm_sq]; ring
  linarith [hlip, real_inner_neg_eq a b, hsq, hqnorm, norm_add_sq_real a c, h1, h2]

private lemma sfbsStep_partII_le [CompleteSpace H] {F : H → H} {G : H → Set H}
    {s : ℝ} (hs : 0 < s) (hF : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖)
    (hG : IsMaximalMonotone G) {ρ r D : ℝ} (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hr : 1 < r) (hD : 0 < D) (z₀ : H) (k : ℕ) :
    let z := sfbsStepZ F G s ρ r D z₀
    let g := sfbsStepGTilde F G s ρ r D z₀
    let u := sfbsStepU F G s ρ r D z₀
    let Ttilde := fun j ↦ F (z j) + g j
    D * r * ((k : ℝ) + 1) * ⟪Ttilde (k + 1), z (k + 1) - u (k + 1)⟫_ℝ -
        D * r * (k : ℝ) * ⟪Ttilde k, z k - u k⟫_ℝ ≤
      -(D * ((k : ℝ) + r) ^ 2 * s / 2) * ‖Ttilde (k + 1)‖ ^ 2 -
        ρ * D * (k : ℝ) * ((k : ℝ) + r) * (‖Ttilde (k + 1)‖ ^ 2 + ‖Ttilde k‖ ^ 2) +
        2 * D * ρ * (k : ℝ) ^ 2 * ‖Ttilde k‖ ^ 2 +
        D * (r - r ^ 2) * ⟪Ttilde (k + 1), z (k + 1) - u k⟫_ℝ +
        D ^ 2 * ((k : ℝ) + 1) * ‖Ttilde (k + 1)‖ ^ 2 +
        (D * (k : ℝ) ^ 2 * s / 2) * ‖Ttilde k‖ ^ 2 := by
  intro z g u Ttilde
  have hr0 : r ≠ 0 := by linarith
  have hkr : 0 < (k : ℝ) + r := by positivity
  let wHalf := F (sfbsStepZHalf F G s ρ r D z₀ k) + g (k + 1)
  have hII_split : D * r * ((k : ℝ) + 1) * ⟪Ttilde (k + 1), z (k + 1) - u (k + 1)⟫_ℝ -
      D * r * (k : ℝ) * ⟪Ttilde k, z k - u k⟫_ℝ =
      D * r * ⟪Ttilde (k + 1), z (k + 1) - u (k + 1)⟫_ℝ +
        D * r * (k : ℝ) * ⟪Ttilde (k + 1), (z (k + 1) - z k) - (u (k + 1) - u k)⟫_ℝ +
        D * r * (k : ℝ) * ⟪Ttilde (k + 1) - Ttilde k, z k - u k⟫_ℝ := by
    simp only [inner_sub_left, inner_sub_right]; ring
  have hp1 : D * r * ⟪Ttilde (k + 1), z (k + 1) - u (k + 1)⟫_ℝ =
      D ^ 2 * ‖Ttilde (k + 1)‖ ^ 2 + D * r * ⟪Ttilde (k + 1), z (k + 1) - u k⟫_ℝ := by
    have hzu : z (k + 1) - u (k + 1) = (z (k + 1) - u k) + (D / r) • Ttilde (k + 1) := by
      rw [show u (k + 1) = u k - (D / r) • Ttilde (k + 1) from sfbsStepU_succ F G s ρ r D z₀ k]
      abel
    rw [hzu, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hr0]; ring
  have hp2 : D * r * (k : ℝ) * ⟪Ttilde (k + 1), (z (k + 1) - z k) - (u (k + 1) - u k)⟫_ℝ =
      -D * r ^ 2 * ⟪Ttilde (k + 1), z (k + 1) - u k⟫_ℝ -
        D * r * ((k : ℝ) + r) * s * ⟪Ttilde (k + 1), wHalf⟫_ℝ -
        2 * D * r * ρ * (k : ℝ) * ⟪Ttilde (k + 1), Ttilde k⟫_ℝ +
        D ^ 2 * (k : ℝ) * ‖Ttilde (k + 1)‖ ^ 2 := by
    have hkzu : (k : ℝ) • ((z (k + 1) - z k) - (u (k + 1) - u k)) =
        (r • (-(z (k + 1) - u k)) - (((k : ℝ) + r) * s) • wHalf -
          (2 * ρ * (k : ℝ)) • Ttilde k) + ((k : ℝ) * (D / r)) • Ttilde (k + 1) := by
      rw [smul_sub, sfbsStep_nat_mul_z_sub hs hr ρ D z₀ k]
      have hu_diff : u (k + 1) - u k = -(D / r) • Ttilde (k + 1) := by
        rw [show u (k + 1) = u k - (D / r) • Ttilde (k + 1) from sfbsStepU_succ F G s ρ r D z₀ k]
        simp [neg_smul]
      rw [hu_diff, neg_smul, smul_neg, smul_smul,
        show u k - z (k + 1) = -(z (k + 1) - u k) by abel]; abel
    calc D * r * (k : ℝ) * ⟪Ttilde (k + 1), (z (k + 1) - z k) - (u (k + 1) - u k)⟫_ℝ
        = D * r * ⟪Ttilde (k + 1), (k : ℝ) • ((z (k + 1) - z k) - (u (k + 1) - u k))⟫_ℝ := by
          rw [real_inner_smul_right]; ring
      _ = _ := by
          rw [hkzu]
          simp only [inner_add_right, inner_sub_right, inner_neg_right, real_inner_smul_right,
            real_inner_self_eq_norm_sq]
          field_simp [hr0]
  have hp3 : D * r * (k : ℝ) * ⟪Ttilde (k + 1) - Ttilde k, z k - u k⟫_ℝ =
      -D * (k : ℝ) * ((k : ℝ) + r) * ⟪Ttilde (k + 1) - Ttilde k, z (k + 1) - z k⟫_ℝ -
        D * (k : ℝ) * ((k : ℝ) + r) * s * ⟪Ttilde (k + 1) - Ttilde k, wHalf⟫_ℝ -
        2 * D * ρ * (k : ℝ) ^ 2 * ⟪Ttilde (k + 1) - Ttilde k, Ttilde k⟫_ℝ := by
    calc D * r * (k : ℝ) * ⟪Ttilde (k + 1) - Ttilde k, z k - u k⟫_ℝ
        = D * (k : ℝ) * ⟪Ttilde (k + 1) - Ttilde k, r • (z k - u k)⟫_ℝ := by
          rw [real_inner_smul_right]; ring
      _ = _ := by
          rw [sfbsStep_r_mul_z_sub_u hs hr ρ D z₀ k]
          simp only [inner_sub_right, real_inner_smul_right]; ring
  have hs_terms : -D * r * ((k : ℝ) + r) * s * ⟪Ttilde (k + 1), wHalf⟫_ℝ -
      D * (k : ℝ) * ((k : ℝ) + r) * s * ⟪Ttilde (k + 1) - Ttilde k, wHalf⟫_ℝ =
      D * ((k : ℝ) + r) ^ 2 * s * (-⟪F (z (k + 1)), F (sfbsStepZHalf F G s ρ r D z₀ k)⟫_ℝ +
        ⟪F (sfbsStepZHalf F G s ρ r D z₀ k), ((k : ℝ) / ((k : ℝ) + r)) • Ttilde k - g (k + 1)⟫_ℝ +
        ⟪g (k + 1), ((k : ℝ) / ((k : ℝ) + r)) • Ttilde k - Ttilde (k + 1)⟫_ℝ) := by
    let a := F (z (k + 1)); let b := F (sfbsStepZHalf F G s ρ r D z₀ k); let c := g (k + 1)
    change -D * r * ((k : ℝ) + r) * s * ⟪a + c, b + c⟫_ℝ -
        D * (k : ℝ) * ((k : ℝ) + r) * s * ⟪(a + c) - Ttilde k, b + c⟫_ℝ =
      D * ((k : ℝ) + r) ^ 2 * s *
        (-⟪a, b⟫_ℝ + ⟪b, ((k : ℝ) / ((k : ℝ) + r)) • Ttilde k - c⟫_ℝ +
          ⟪c, ((k : ℝ) / ((k : ℝ) + r)) • Ttilde k - (a + c)⟫_ℝ)
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_right]
    rw [real_inner_comm b (Ttilde k), real_inner_comm b c, real_inner_comm c (Ttilde k),
      real_inner_comm c a]
    field_simp [hkr.ne']; ring
  have hs_le : -D * r * ((k : ℝ) + r) * s * ⟪Ttilde (k + 1), wHalf⟫_ℝ -
      D * (k : ℝ) * ((k : ℝ) + r) * s * ⟪Ttilde (k + 1) - Ttilde k, wHalf⟫_ℝ ≤
      (D * (k : ℝ) ^ 2 * s / 2) * ‖Ttilde k‖ ^ 2 -
        (D * ((k : ℝ) + r) ^ 2 * s / 2) * ‖Ttilde (k + 1)‖ ^ 2 := by
    rw [hs_terms]
    have hbase := sfbsStep_s_cancel_ineq (F (z (k + 1))) (F (sfbsStepZHalf F G s ρ r D z₀ k))
      (g (k + 1)) (Ttilde k) (sfbsStep_norm_sub_zHalf_sq_le hs hF ρ r D z₀ k)
    refine (mul_le_mul_of_nonneg_left hbase (by positivity)).trans_eq ?_
    field_simp [hkr.ne']; ring
  have hcomono_term :
      -D * (k : ℝ) * ((k : ℝ) + r) * ⟪Ttilde (k + 1) - Ttilde k, z (k + 1) - z k⟫_ℝ -
        2 * D * r * ρ * (k : ℝ) * ⟪Ttilde (k + 1), Ttilde k⟫_ℝ -
        2 * D * ρ * (k : ℝ) ^ 2 * ⟪Ttilde (k + 1) - Ttilde k, Ttilde k⟫_ℝ ≤
      -ρ * D * (k : ℝ) * ((k : ℝ) + r) * (‖Ttilde (k + 1)‖ ^ 2 + ‖Ttilde k‖ ^ 2) +
        2 * D * ρ * (k : ℝ) ^ 2 * ‖Ttilde k‖ ^ 2 := by
    rcases k with _ | m
    · simp
    · have hco := isSetCohypomonotone_iff.mp hT
        (sfbsStepTildeT_mem_succ hG hs ρ r D z₀ (m + 1))
        (sfbsStepTildeT_mem_succ hG hs ρ r D z₀ m)
      rw [neg_neg] at hco
      have hscaled := mul_le_mul_of_nonneg_left hco
        (by positivity : 0 ≤ D * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) + r))
      rw [norm_sub_sq_real] at hscaled
      have h1 : ⟪Ttilde (m + 1 + 1) - Ttilde (m + 1), Ttilde (m + 1)⟫_ℝ =
          ⟪Ttilde (m + 1 + 1), Ttilde (m + 1)⟫_ℝ - ‖Ttilde (m + 1)‖ ^ 2 := by
        rw [inner_sub_left, real_inner_self_eq_norm_sq]
      rw [h1]; linarith
  rw [hII_split, hp1, hp2, hp3]; linarith [hs_le, hcomono_term]

/-- General `s`-step SFBS Lyapunov descent (Eq. (11) `lya:seg+` generalized to step `s > 0`):
`E(k+1) - E(k) ≤ -(D/2)((r-1)(s+2\rho) - D)(2k+r+1)‖F z_{k+1} + \tilde{G}_{k+1}‖^2`. -/
theorem sfbsStep_lyap_diff_le [CompleteSpace H] {F : H → H} {G : H → Set H}
    {s : ℝ} (hs : 0 < s) (hF : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖)
    (hG : IsMaximalMonotone G) {ρ r D : ℝ} (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hr : 1 < r) (hD : 0 < D) (z₀ : H) {z_star : H}
    (hz : z_star ∈ zeroSet (opAdd (ofFun F) G)) (k : ℕ) :
    sfbsStepLyap F G s ρ r D z₀ z_star (k + 1) - sfbsStepLyap F G s ρ r D z₀ z_star k ≤
      -(D / 2) * ((r - 1) * (s + 2 * ρ) - D) * (2 * (k : ℝ) + r + 1) *
        ‖F (sfbsStepZ F G s ρ r D z₀ (k + 1)) + sfbsStepGTilde F G s ρ r D z₀ (k + 1)‖ ^ 2 := by
  let z := sfbsStepZ F G s ρ r D z₀; let g := sfbsStepGTilde F G s ρ r D z₀
  let u := sfbsStepU F G s ρ r D z₀; let Ttilde := fun j ↦ F (z j) + g j
  have hr0 : r ≠ 0 := by linarith
  have hE_split : sfbsStepLyap F G s ρ r D z₀ z_star (k + 1) -
      sfbsStepLyap F G s ρ r D z₀ z_star k =
      ((D * ((k : ℝ) + 1) ^ 2 * s / 2 + ρ * D * ((k : ℝ) + 1) * ((k : ℝ) + 1 - r)) *
          ‖Ttilde (k + 1)‖ ^ 2 -
        (D * (k : ℝ) ^ 2 * s / 2 + ρ * D * (k : ℝ) * ((k : ℝ) - r)) * ‖Ttilde k‖ ^ 2) +
      (D * r * ((k : ℝ) + 1) * ⟪Ttilde (k + 1), z (k + 1) - u (k + 1)⟫_ℝ -
        D * r * (k : ℝ) * ⟪Ttilde k, z k - u k⟫_ℝ) +
      ((r ^ 3 - r ^ 2) / 2) * (‖u (k + 1) - z_star‖ ^ 2 - ‖u k - z_star‖ ^ 2) := by
    simp only [sfbsStepLyap_def, Nat.cast_add, Nat.cast_one]; ring
  have hIII : ((r ^ 3 - r ^ 2) / 2) * (‖u (k + 1) - z_star‖ ^ 2 - ‖u k - z_star‖ ^ 2) =
      -D * (r ^ 2 - r) * ⟪Ttilde (k + 1), u k - z_star⟫_ℝ +
        (D ^ 2 * (r - 1) / 2) * ‖Ttilde (k + 1)‖ ^ 2 := by
    have hhalf := half_norm_sq_sub_half_norm_sq (u (k + 1) - z_star) (u k - z_star)
    have hdiff : (u (k + 1) - z_star) - (u k - z_star) = -(D / r) • Ttilde (k + 1) := by
      have hu := sfbsStepU_succ F G s ρ r D z₀ k
      change (sfbsStepU F G s ρ r D z₀ (k + 1) - z_star) -
        (sfbsStepU F G s ρ r D z₀ k - z_star) = _
      rw [hu]; simp only [Ttilde, smul_add, neg_smul]; abel
    rw [hdiff, neg_smul, inner_neg_left, real_inner_smul_left, norm_neg, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs] at hhalf
    have hmul : ((r ^ 3 - r ^ 2) / 2) * (‖u (k + 1) - z_star‖ ^ 2 - ‖u k - z_star‖ ^ 2) =
        (r ^ 3 - r ^ 2) *
          ((1 / 2 : ℝ) * ‖u (k + 1) - z_star‖ ^ 2 - (1 / 2 : ℝ) * ‖u k - z_star‖ ^ 2) := by ring
    rw [hmul, hhalf]; field_simp [hr0]
  have hcomono_z : ρ * ‖Ttilde (k + 1)‖ ^ 2 ≤ ⟪Ttilde (k + 1), z (k + 1) - z_star⟫_ℝ := by
    have hco := isSetCohypomonotone_iff.mp hT
      (sfbsStepTildeT_mem_succ hG hs ρ r D z₀ k) (mem_zeroSet_iff.mp hz)
    simpa only [neg_neg, sub_zero] using hco
  have hII1_III1 : D * (r - r ^ 2) * ⟪Ttilde (k + 1), z (k + 1) - u k⟫_ℝ -
      D * (r ^ 2 - r) * ⟪Ttilde (k + 1), u k - z_star⟫_ℝ ≤
      -D * (r ^ 2 - r) * ρ * ‖Ttilde (k + 1)‖ ^ 2 := by
    have hadd := inner_add_right (𝕜 := ℝ) (Ttilde (k + 1)) (z (k + 1) - u k) (u k - z_star)
    rw [show (z (k + 1) - u k) + (u k - z_star) = z (k + 1) - z_star by abel] at hadd
    have hsum_inner : D * (r - r ^ 2) * ⟪Ttilde (k + 1), z (k + 1) - u k⟫_ℝ -
        D * (r ^ 2 - r) * ⟪Ttilde (k + 1), u k - z_star⟫_ℝ =
        -(D * (r ^ 2 - r)) * ⟪Ttilde (k + 1), z (k + 1) - z_star⟫_ℝ := by rw [hadd]; ring
    rw [hsum_inner]
    linarith [mul_le_mul_of_nonneg_left hcomono_z
      (mul_nonneg hD.le (by nlinarith : 0 ≤ r ^ 2 - r))]
  rw [hE_split, hIII]; linarith [sfbsStep_partII_le hs hF hG hT hr hD z₀ k, hII1_III1]

/-- Antitonicity (non-increasingness) of `sfbsStepLyap` under `D ≤ (r - 1) * (s + 2 * ρ)`. -/
theorem sfbsStep_lyap_antitone [CompleteSpace H] {F : H → H} {G : H → Set H}
    {s : ℝ} (hs : 0 < s) (hF : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖)
    (hG : IsMaximalMonotone G) {ρ r D : ℝ}
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hr : 1 < r) (hD0 : 0 < D) (hD : D ≤ (r - 1) * (s + 2 * ρ))
    (z₀ : H) {z_star : H} (hz : z_star ∈ zeroSet (opAdd (ofFun F) G)) :
    Antitone (sfbsStepLyap F G s ρ r D z₀ z_star) :=
  antitone_nat_of_succ_le fun k ↦ by
    have h1 : 0 ≤ (r - 1) * (s + 2 * ρ) - D := sub_nonneg.mpr hD
    have h2 : 0 ≤ 2 * (k : ℝ) + r + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hnn : 0 ≤ (D / 2) * ((r - 1) * (s + 2 * ρ) - D) * (2 * (k : ℝ) + r + 1) *
      ‖F (sfbsStepZ F G s ρ r D z₀ (k + 1)) + sfbsStepGTilde F G s ρ r D z₀ (k + 1)‖ ^ 2 := by
      positivity
    linarith [sfbsStep_lyap_diff_le hs hF hG hT hr hD0 z₀ hz k]

/-- Lower bound on `sfbsStepLyap` (`Manuscript.tex:360-369`). -/
theorem sfbsStep_lyap_lower_bound [CompleteSpace H] {F : H → H} {G : H → Set H}
    {s : ℝ} (hs : 0 < s) (hG : IsMaximalMonotone G) {ρ r D : ℝ}
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G)) (hr : 1 < r) (hD0 : 0 < D)
    (z₀ : H) {z_star : H} (hz : z_star ∈ zeroSet (opAdd (ofFun F) G)) (k : ℕ) :
    (s / 2 + ρ - D / (2 * (r - 1))) * D * (k : ℝ) ^ 2 *
        ‖F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k‖ ^ 2 ≤
      sfbsStepLyap F G s ρ r D z₀ z_star k := by
  let z := sfbsStepZ F G s ρ r D z₀; let g := sfbsStepGTilde F G s ρ r D z₀
  let u := sfbsStepU F G s ρ r D z₀; let Ttilde := fun j ↦ F (z j) + g j
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hsq : ‖(D * (k : ℝ)) • Ttilde k - (r * (r - 1)) • (u k - z_star)‖ ^ 2 =
      (D * (k : ℝ)) ^ 2 * ‖Ttilde k‖ ^ 2 -
        2 * (D * (k : ℝ)) * (r * (r - 1)) * ⟪Ttilde k, u k - z_star⟫_ℝ +
        (r * (r - 1)) ^ 2 * ‖u k - z_star‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring
  have hinner : ⟪Ttilde k, z k - u k⟫_ℝ =
      ⟪Ttilde k, z k - z_star⟫_ℝ - ⟪Ttilde k, u k - z_star⟫_ℝ := by
    rw [← inner_sub_right]; congr 1; abel
  have hid : sfbsStepLyap F G s ρ r D z₀ z_star k =
      (D * (k : ℝ) ^ 2 * s / 2 + ρ * D * (k : ℝ) * ((k : ℝ) - r) -
          D ^ 2 * (k : ℝ) ^ 2 / (2 * (r - 1))) * ‖Ttilde k‖ ^ 2 +
        D * r * (k : ℝ) * ⟪Ttilde k, z k - z_star⟫_ℝ +
        (1 / (2 * (r - 1))) *
          ‖(D * (k : ℝ)) • Ttilde k - (r * (r - 1)) • (u k - z_star)‖ ^ 2 := by
    rw [sfbsStepLyap_def, hsq]
    change _ + D * r * (k : ℝ) * ⟪Ttilde k, z k - u k⟫_ℝ + _ = _
    rw [hinner]; field_simp [hr1.ne']; ring
  have hsq_nonneg : 0 ≤ (1 / (2 * (r - 1))) *
      ‖(D * (k : ℝ)) • Ttilde k - (r * (r - 1)) • (u k - z_star)‖ ^ 2 := by positivity
  rcases k with _ | m
  · simp only [sfbsStepLyap_def, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_div, zero_sub, add_zero, zero_mul, sfbsStepU_zero]
    have hr3 : 0 ≤ r ^ 3 - r ^ 2 := r_cube_sub_sq_nonneg hr
    positivity
  · have hco : ρ * ‖Ttilde (m + 1)‖ ^ 2 ≤ ⟪Ttilde (m + 1), z (m + 1) - z_star⟫_ℝ := by
      simpa only [neg_neg, sub_zero] using isSetCohypomonotone_iff.mp hT
        (sfbsStepTildeT_mem_succ hG hs ρ r D z₀ m) (mem_zeroSet_iff.mp hz)
    have hterm := mul_le_mul_of_nonneg_left hco (by positivity : 0 ≤ D * r * ((m + 1 : ℕ) : ℝ))
    have hcoef_eq : (D * ((m + 1 : ℕ) : ℝ) ^ 2 * s / 2 +
          ρ * D * ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - r) -
          D ^ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 / (2 * (r - 1))) +
        D * r * ((m + 1 : ℕ) : ℝ) * ρ =
        (s / 2 + ρ - D / (2 * (r - 1))) * D * ((m + 1 : ℕ) : ℝ) ^ 2 := by
      field_simp [hr1.ne']; ring
    rw [hid]; nlinarith [hsq_nonneg, hterm, hcoef_eq]

/-- Nonnegativity of `sfbsStepLyap`. -/
theorem sfbsStep_lyap_nonneg [CompleteSpace H] {F : H → H} {G : H → Set H}
    {s : ℝ} (hs : 0 < s) (hG : IsMaximalMonotone G) {ρ r D : ℝ}
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hr : 1 < r) (hD0 : 0 < D) (hD : D ≤ (r - 1) * (s + 2 * ρ))
    (z₀ : H) {z_star : H} (hz : z_star ∈ zeroSet (opAdd (ofFun F) G)) (k : ℕ) :
    0 ≤ sfbsStepLyap F G s ρ r D z₀ z_star k := by
  have hcoef := step_coef_nonneg hr hD
  exact (by positivity : 0 ≤ (s / 2 + ρ - D / (2 * (r - 1))) * D * (k : ℝ) ^ 2 *
    ‖F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k‖ ^ 2).trans
    (sfbsStep_lyap_lower_bound hs hG hT hr hD0 z₀ hz k)

/-- Norm-squared convergence rate of general `s`-step SFBS relative to `z_star ∈ zeroSet T`. -/
theorem sfbsStep_norm_sq_le_of_mem [CompleteSpace H] {F : H → H} {G : H → Set H}
    {s : ℝ} (hs : 0 < s) (hF : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖)
    (hG : IsMaximalMonotone G) {ρ r D : ℝ}
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hr : 1 < r) (hD0 : 0 < D) (hD : D ≤ (r - 1) * (s + 2 * ρ))
    (z₀ : H) {z_star : H} (hz : z_star ∈ zeroSet (opAdd (ofFun F) G)) (k : ℕ) :
    (s / 2 + ρ - D / (2 * (r - 1))) * (k : ℝ) ^ 2 *
        ‖F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k‖ ^ 2 ≤
      ((r ^ 3 - r ^ 2) / (2 * D)) * ‖z₀ - z_star‖ ^ 2 := by
  have hlow := sfbsStep_lyap_lower_bound hs hG hT hr hD0 z₀ hz k
  have hant := sfbsStep_lyap_antitone hs hF hG hT hr hD0 hD z₀ hz (Nat.zero_le k)
  rw [sfbsStepLyap_zero] at hant
  exact ((le_div_iff₀' hD0).mpr (show D * ((s / 2 + ρ - D / (2 * (r - 1))) * (k : ℝ) ^ 2 *
    ‖F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k‖ ^ 2) ≤
      ((r ^ 3 - r ^ 2) / 2) * ‖z₀ - z_star‖ ^ 2 by linarith [hlow.trans hant])).trans_eq (by ring)

/-- Distance-to-zero-set rate of general `s`-step SFBS relative to `z_star ∈ zeroSet T`. -/
theorem sfbsStep_rate_of_mem [CompleteSpace H] {F : H → H} {G : H → Set H}
    {s : ℝ} (hs : 0 < s) (hF : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖)
    (hG : IsMaximalMonotone G) {ρ r D : ℝ}
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hr : 1 < r) (hD0 : 0 < D) (hD : D ≤ (r - 1) * (s + 2 * ρ))
    (z₀ : H) {z_star : H} (hz : z_star ∈ zeroSet (opAdd (ofFun F) G)) {k : ℕ} (hk : 1 ≤ k) :
    (s / 2 + ρ - D / (2 * (r - 1))) * (k : ℝ) ^ 2 *
        infDist 0 (opAdd (ofFun F) G (sfbsStepZ F G s ρ r D z₀ k)) ^ 2 ≤
      ((r ^ 3 - r ^ 2) / (2 * D)) * ‖z₀ - z_star‖ ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have hdist : infDist 0 (opAdd (ofFun F) G (sfbsStepZ F G s ρ r D z₀ (m + 1))) ^ 2 ≤
      ‖F (sfbsStepZ F G s ρ r D z₀ (m + 1)) + sfbsStepGTilde F G s ρ r D z₀ (m + 1)‖ ^ 2 :=
    pow_le_pow_left₀ infDist_nonneg
      (infDist_zero_opAdd_le_norm (sfbsStepGTilde_mem_succ hG hs ρ r D z₀ m)) 2
  have hcoef := step_coef_nonneg hr hD
  exact (mul_le_mul_of_nonneg_left hdist (by positivity)).trans
    (sfbsStep_norm_sq_le_of_mem hs hF hG hT hr hD0 hD z₀ hz (m + 1))

/-- General `s`-step SFBS `infDist` rate over the nonempty solution set `zeroSet (F + G)`. -/
theorem sfbsStep_rate_sq [CompleteSpace H] {F : H → H} {G : H → Set H}
    {s : ℝ} (hs : 0 < s) (hF : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖)
    (hG : IsMaximalMonotone G) {ρ r D : ℝ}
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hr : 1 < r) (hD0 : 0 < D) (hD : D ≤ (r - 1) * (s + 2 * ρ))
    (hne : (zeroSet (opAdd (ofFun F) G)).Nonempty) (z₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    (s / 2 + ρ - D / (2 * (r - 1))) * (k : ℝ) ^ 2 *
        infDist 0 (opAdd (ofFun F) G (sfbsStepZ F G s ρ r D z₀ k)) ^ 2 ≤
      ((r ^ 3 - r ^ 2) / (2 * D)) * infDist z₀ (zeroSet (opAdd (ofFun F) G)) ^ 2 :=
  infDist_sq_le_of_forall_mem hne z₀ (div_nonneg (r_cube_sub_sq_nonneg hr) (by positivity))
    fun _ hz ↦ sfbsStep_rate_of_mem hs hF hG hT hr hD0 hD z₀ hz hk

private lemma sfbsStep_partial_sum_le [CompleteSpace H] {F : H → H} {G : H → Set H}
    {s : ℝ} (hs : 0 < s) (hF : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖)
    (hG : IsMaximalMonotone G) {ρ r D : ℝ}
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hr : 1 < r) (hD0 : 0 < D) (hD : D ≤ (r - 1) * (s + 2 * ρ))
    (z₀ : H) {z_star : H} (hz : z_star ∈ zeroSet (opAdd (ofFun F) G)) (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 2 : ℝ) * ((r - 1) * (s + 2 * ρ) - D) * (2 * (k : ℝ) + r + 1) *
        ‖F (sfbsStepZ F G s ρ r D z₀ (k + 1)) + sfbsStepGTilde F G s ρ r D z₀ (k + 1)‖ ^ 2 ≤
      ((r ^ 3 - r ^ 2) / (2 * D)) * ‖z₀ - z_star‖ ^ 2 := by
  let E := sfbsStepLyap F G s ρ r D z₀ z_star
  have hterm : ∀ k : ℕ, (1 / 2 : ℝ) * ((r - 1) * (s + 2 * ρ) - D) * (2 * (k : ℝ) + r + 1) *
      ‖F (sfbsStepZ F G s ρ r D z₀ (k + 1)) + sfbsStepGTilde F G s ρ r D z₀ (k + 1)‖ ^ 2 ≤
      (E k - E (k + 1)) / D := fun k ↦
    (le_div_iff₀' hD0).mpr (by linarith [sfbsStep_lyap_diff_le hs hF hG hT hr hD0 z₀ hz k])
  calc ∑ k ∈ Finset.range N, _ ≤ ∑ k ∈ Finset.range N, (E k - E (k + 1)) / D :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = (E 0 - E N) / D := by rw [← Finset.sum_div, Finset.sum_range_sub']
    _ ≤ E 0 / D := by gcongr; linarith [sfbsStep_lyap_nonneg hs hG hT hr hD0 hD z₀ hz N]
    _ = ((r ^ 3 - r ^ 2) / (2 * D)) * ‖z₀ - z_star‖ ^ 2 := by
        simp only [E, sfbsStepLyap_zero]; ring

/-- Weighted summability of the residual norms for general `s`-step SFBS. -/
theorem sfbsStep_summable [CompleteSpace H] {F : H → H} {G : H → Set H}
    {s : ℝ} (hs : 0 < s) (hF : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖)
    (hG : IsMaximalMonotone G) {ρ r D : ℝ}
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hr : 1 < r) (hD0 : 0 < D) (hD : D ≤ (r - 1) * (s + 2 * ρ))
    (hne : (zeroSet (opAdd (ofFun F) G)).Nonempty) (z₀ : H) :
    Summable fun k : ℕ ↦ (1 / 2 : ℝ) * ((r - 1) * (s + 2 * ρ) - D) * (2 * (k : ℝ) + r + 1) *
      ‖F (sfbsStepZ F G s ρ r D z₀ (k + 1)) + sfbsStepGTilde F G s ρ r D z₀ (k + 1)‖ ^ 2 := by
  obtain ⟨z_star, hz⟩ := hne
  refine summable_of_sum_range_le (c := ((r ^ 3 - r ^ 2) / (2 * D)) * ‖z₀ - z_star‖ ^ 2)
    (fun k ↦ ?_) (sfbsStep_partial_sum_le hs hF hG hT hr hD0 hD z₀ hz)
  have h1 : 0 ≤ (r - 1) * (s + 2 * ρ) - D := sub_nonneg.mpr hD
  have h2 : 0 ≤ 2 * (k : ℝ) + r + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  positivity

/-- Weighted `tsum` bound relative to any `z_star ∈ zeroSet T` for general `s`-step SFBS. -/
theorem sfbsStep_tsum_le_of_mem [CompleteSpace H] {F : H → H} {G : H → Set H}
    {s : ℝ} (hs : 0 < s) (hF : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖)
    (hG : IsMaximalMonotone G) {ρ r D : ℝ}
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hr : 1 < r) (hD0 : 0 < D) (hD : D ≤ (r - 1) * (s + 2 * ρ))
    (z₀ : H) {z_star : H} (hz : z_star ∈ zeroSet (opAdd (ofFun F) G)) :
    (∑' k : ℕ, (1 / 2 : ℝ) * ((r - 1) * (s + 2 * ρ) - D) * (2 * (k : ℝ) + r + 1) *
        ‖F (sfbsStepZ F G s ρ r D z₀ (k + 1)) + sfbsStepGTilde F G s ρ r D z₀ (k + 1)‖ ^ 2) ≤
      ((r ^ 3 - r ^ 2) / (2 * D)) * ‖z₀ - z_star‖ ^ 2 :=
  (sfbsStep_summable hs hF hG hT hr hD0 hD ⟨z_star, hz⟩ z₀).tsum_le_of_sum_range_le
    (sfbsStep_partial_sum_le hs hF hG hT hr hD0 hD z₀ hz)

/-- Weighted `tsum` bound via `infDist z₀ (zeroSet T) ^ 2` for general `s`-step SFBS. -/
theorem sfbsStep_tsum_le [CompleteSpace H] {F : H → H} {G : H → Set H}
    {s : ℝ} (hs : 0 < s) (hF : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖)
    (hG : IsMaximalMonotone G) {ρ r D : ℝ}
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hr : 1 < r) (hD0 : 0 < D) (hD : D ≤ (r - 1) * (s + 2 * ρ))
    (hne : (zeroSet (opAdd (ofFun F) G)).Nonempty) (z₀ : H) :
    (∑' k : ℕ, (1 / 2 : ℝ) * ((r - 1) * (s + 2 * ρ) - D) * (2 * (k : ℝ) + r + 1) *
        ‖F (sfbsStepZ F G s ρ r D z₀ (k + 1)) + sfbsStepGTilde F G s ρ r D z₀ (k + 1)‖ ^ 2) ≤
      ((r ^ 3 - r ^ 2) / (2 * D)) * infDist z₀ (zeroSet (opAdd (ofFun F) G)) ^ 2 :=
  infDist_sq_le_of_forall_mem hne z₀ (div_nonneg (r_cube_sub_sq_nonneg hr) (by positivity))
    fun _ hz ↦ sfbsStep_tsum_le_of_mem hs hF hG hT hr hD0 hD z₀ hz

/-- Linearly-weighted summability `∑ k ‖F z_k + \tilde{G}_k‖ ^ 2 < ∞` when
`D < (r - 1) * (s + 2 * ρ)` (used in `SharperRate.lean`). -/
theorem sfbsStep_summable_nat_mul_norm_sq [CompleteSpace H] {F : H → H} {G : H → Set H}
    {s : ℝ} (hs : 0 < s) (hF : ∀ x y : H, ‖F x - F y‖ ≤ s⁻¹ * ‖x - y‖)
    (hG : IsMaximalMonotone G) {ρ r D : ℝ}
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hr : 1 < r) (hD0 : 0 < D) (hD : D < (r - 1) * (s + 2 * ρ))
    (hne : (zeroSet (opAdd (ofFun F) G)).Nonempty) (z₀ : H) :
    Summable fun k : ℕ ↦
      (k : ℝ) * ‖F (sfbsStepZ F G s ρ r D z₀ k) + sfbsStepGTilde F G s ρ r D z₀ k‖ ^ 2 := by
  let c : ℝ := (1 / 2 : ℝ) * ((r - 1) * (s + 2 * ρ) - D)
  have hc : 0 < c := mul_pos (by norm_num) (sub_pos.mpr hD)
  have hsum := sfbsStep_summable hs hF hG hT hr hD0 hD.le hne z₀
  have hshift : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) *
      ‖F (sfbsStepZ F G s ρ r D z₀ (k + 1)) + sfbsStepGTilde F G s ρ r D z₀ (k + 1)‖ ^ 2 := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hsum.mul_left c⁻¹)
    have hle : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) + r + 1 := by
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    refine (mul_le_mul_of_nonneg_right hle (sq_nonneg _)).trans_eq ?_
    change _ = c⁻¹ * (c * (2 * (k : ℝ) + r + 1) * _)
    field_simp [hc.ne']
  exact (summable_nat_add_iff 1).mp (by simpa [Nat.add_comm] using hshift)

end GeneralSFBS

/-! ## Convergence Rates of SFBS (`thm:sfbsmrate`, `Manuscript.tex:247-260`) -/

section SFBSMRate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
private lemma inv_one_div_lipschitz {F : H → H} {L : ℝ}
    (hF : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖) :
    ∀ x y : H, ‖F x - F y‖ ≤ (1 / L)⁻¹ * ‖x - y‖ := by simpa [one_div] using hF

/-- Lyapunov descent for SFBS (`al:sfbsm`, `s = 1 / L`). -/
theorem sfbs_lyap_diff_le [CompleteSpace H] {F : H → H} {G : H → Set H}
    {L : ℝ} (hL : 0 < L) (hF : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hG : IsMaximalMonotone G) {ρ r D : ℝ}
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hr : 1 < r) (hD0 : 0 < D) (z₀ : H) {z_star : H}
    (hz : z_star ∈ zeroSet (opAdd (ofFun F) G)) (k : ℕ) :
    sfbsLyap F G L ρ r D z₀ z_star (k + 1) - sfbsLyap F G L ρ r D z₀ z_star k ≤
      -(D / 2) * ((r - 1) * (1 / L + 2 * ρ) - D) * (2 * (k : ℝ) + r + 1) *
        ‖F (sfbsZ F G L ρ r D z₀ (k + 1)) + sfbsGTilde F G L ρ r D z₀ (k + 1)‖ ^ 2 := by
  simp only [sfbsLyap_def, sfbsZ_def, sfbsGTilde_def]
  exact sfbsStep_lyap_diff_le (one_div_pos.mpr hL) (inv_one_div_lipschitz hF) hG hT hr hD0 z₀ hz k

/-- Antitonicity of `sfbsLyap` (`al:sfbsm`). -/
theorem sfbs_lyap_antitone [CompleteSpace H] {F : H → H} {G : H → Set H}
    {L : ℝ} (hL : 0 < L) (hF : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hG : IsMaximalMonotone G) {ρ r D : ℝ}
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hr : 1 < r) (hD0 : 0 < D) (hD : D ≤ (r - 1) * (1 / L + 2 * ρ))
    (z₀ : H) {z_star : H} (hz : z_star ∈ zeroSet (opAdd (ofFun F) G)) :
    Antitone (sfbsLyap F G L ρ r D z₀ z_star) := fun i j hij ↦ by
  rw [sfbsLyap_def, sfbsLyap_def]
  exact sfbsStep_lyap_antitone (one_div_pos.mpr hL) (inv_one_div_lipschitz hF) hG hT hr hD0 hD
    z₀ hz hij

/-- Nonnegativity of `sfbsLyap` (`al:sfbsm`). -/
theorem sfbs_lyap_nonneg [CompleteSpace H] {F : H → H} {G : H → Set H}
    {L : ℝ} (hL : 0 < L) (hG : IsMaximalMonotone G) {ρ r D : ℝ}
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hr : 1 < r) (hD0 : 0 < D) (hD : D ≤ (r - 1) * (1 / L + 2 * ρ))
    (z₀ : H) {z_star : H} (hz : z_star ∈ zeroSet (opAdd (ofFun F) G)) (k : ℕ) :
    0 ≤ sfbsLyap F G L ρ r D z₀ z_star k := by
  rw [sfbsLyap_def]; exact sfbsStep_lyap_nonneg (one_div_pos.mpr hL) hG hT hr hD0 hD z₀ hz k

/-- First convergence-rate inequality of `thm:sfbsmrate` (`Manuscript.tex:251`). -/
theorem sfbs_rate_sq [CompleteSpace H] {F : H → H} {G : H → Set H}
    {L : ℝ} (hL : 0 < L) (hF : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hG : IsMaximalMonotone G) {ρ r D : ℝ}
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hr : 1 < r) (hD0 : 0 < D) (hD : D ≤ (r - 1) * (1 / L + 2 * ρ))
    (hne : (zeroSet (opAdd (ofFun F) G)).Nonempty) (z₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    (1 / (2 * L) + ρ - D / (2 * (r - 1))) * (k : ℝ) ^ 2 *
        infDist 0 (opAdd (ofFun F) G (sfbsZ F G L ρ r D z₀ k)) ^ 2 ≤
      ((r ^ 3 - r ^ 2) / (2 * D)) * infDist z₀ (zeroSet (opAdd (ofFun F) G)) ^ 2 := by
  have h := sfbsStep_rate_sq (one_div_pos.mpr hL) (inv_one_div_lipschitz hF)
    hG hT hr hD0 hD hne z₀ hk
  rw [show (1 / L) / 2 = 1 / (2 * L) by ring] at h
  simpa only [sfbsZ_def] using h

/-- Last-iterate `O(1 / k^2)` convergence rate of `thm:sfbsmrate` (`Manuscript.tex:253-255`) under
strict parameter condition `D < (r - 1) * (1 / L + 2 * ρ)`. -/
theorem sfbs_last_iterate_rate [CompleteSpace H] {F : H → H} {G : H → Set H}
    {L : ℝ} (hL : 0 < L) (hF : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hG : IsMaximalMonotone G) {ρ r D : ℝ}
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hr : 1 < r) (hD0 : 0 < D) (hD : D < (r - 1) * (1 / L + 2 * ρ))
    (hne : (zeroSet (opAdd (ofFun F) G)).Nonempty) (z₀ : H) {k : ℕ} (hk : 1 ≤ k) :
    infDist 0 (opAdd (ofFun F) G (sfbsZ F G L ρ r D z₀ k)) ^ 2 ≤
      ((r - 1) ^ 2 * r ^ 2 / (((r - 1) * (1 / L + 2 * ρ) * D - D ^ 2) * (k : ℝ) ^ 2)) *
        infDist z₀ (zeroSet (opAdd (ofFun F) G)) ^ 2 := by
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hcoef : 0 < 1 / (2 * L) + ρ - D / (2 * (r - 1)) := by
    have heq : (1 / (2 * L) + ρ) * (2 * (r - 1)) = (r - 1) * (1 / L + 2 * ρ) := by
      field_simp [hL.ne']
    linarith [(div_lt_iff₀ (by positivity : 0 < 2 * (r - 1))).mpr
      (show D < (1 / (2 * L) + ρ) * (2 * (r - 1)) by linarith)]
  have hck : 0 < (1 / (2 * L) + ρ - D / (2 * (r - 1))) * (k : ℝ) ^ 2 := by positivity
  have hdiv : infDist 0 (opAdd (ofFun F) G (sfbsZ F G L ρ r D z₀ k)) ^ 2 ≤
      (((r ^ 3 - r ^ 2) / (2 * D)) * infDist z₀ (zeroSet (opAdd (ofFun F) G)) ^ 2) /
        ((1 / (2 * L) + ρ - D / (2 * (r - 1))) * (k : ℝ) ^ 2) :=
    (le_div_iff₀' hck).mpr (sfbs_rate_sq hL hF hG hT hr hD0 hD.le hne z₀ hk)
  refine hdiv.trans_eq ?_
  have hden2 : (r - 1) * (1 / L + 2 * ρ) * D - D ^ 2 ≠ 0 :=
    (by nlinarith [sub_pos.mpr hD] : 0 < (r - 1) * (1 / L + 2 * ρ) * D - D ^ 2).ne'
  field_simp [hcoef.ne', hden2, hr1.ne', hD0.ne', hk_pos.ne', hL.ne']

/-- Weighted summability of SFBS residuals (`thm:sfbsmrate`, `Manuscript.tex:256-259`). -/
theorem sfbs_summable [CompleteSpace H] {F : H → H} {G : H → Set H}
    {L : ℝ} (hL : 0 < L) (hF : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hG : IsMaximalMonotone G) {ρ r D : ℝ}
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hr : 1 < r) (hD0 : 0 < D) (hD : D ≤ (r - 1) * (1 / L + 2 * ρ))
    (hne : (zeroSet (opAdd (ofFun F) G)).Nonempty) (z₀ : H) :
    Summable fun k : ℕ ↦ (1 / 2 : ℝ) * ((r - 1) * (1 / L + 2 * ρ) - D) * (2 * (k : ℝ) + r + 1) *
      ‖F (sfbsZ F G L ρ r D z₀ (k + 1)) + sfbsGTilde F G L ρ r D z₀ (k + 1)‖ ^ 2 := by
  simpa only [sfbsZ_def, sfbsGTilde_def] using
    sfbsStep_summable (one_div_pos.mpr hL) (inv_one_div_lipschitz hF) hG hT hr hD0 hD hne z₀

/-- Weighted `tsum` bound of `thm:sfbsmrate` (`Manuscript.tex:256-259`). -/
theorem sfbs_tsum_le [CompleteSpace H] {F : H → H} {G : H → Set H}
    {L : ℝ} (hL : 0 < L) (hF : ∀ x y : H, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (hG : IsMaximalMonotone G) {ρ r D : ℝ}
    (hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G))
    (hr : 1 < r) (hD0 : 0 < D) (hD : D ≤ (r - 1) * (1 / L + 2 * ρ))
    (hne : (zeroSet (opAdd (ofFun F) G)).Nonempty) (z₀ : H) :
    (∑' k : ℕ, (1 / 2 : ℝ) * ((r - 1) * (1 / L + 2 * ρ) - D) * (2 * (k : ℝ) + r + 1) *
        ‖F (sfbsZ F G L ρ r D z₀ (k + 1)) + sfbsGTilde F G L ρ r D z₀ (k + 1)‖ ^ 2) ≤
      ((r ^ 3 - r ^ 2) / (2 * D)) * infDist z₀ (zeroSet (opAdd (ofFun F) G)) ^ 2 := by
  simpa only [sfbsZ_def, sfbsGTilde_def] using
    sfbsStep_tsum_le (one_div_pos.mpr hL) (inv_one_div_lipschitz hF) hG hT hr hD0 hD hne z₀

end SFBSMRate

/-! ## Stampacchia Variational Inequality Equivalence (`Manuscript.tex:381-388`) -/

section StampacchiaVI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Equivalence between the Stampacchia variational inequality `VI(C, F)` and the normal-cone
inclusion `0 ∈ F(z) + N_C(z)` (`Manuscript.tex:381-388`). -/
theorem stampacchiaVI_iff_zeroSet (C : Set H) (F : H → H) (z : H) :
    GameTheory.IsVariationalInequalitySol C F z ↔
      z ∈ zeroSet (opAdd (ofFun F) (convexNormalCone C)) := by
  rw [mem_zeroSet_iff]; exact isVariationalInequalitySol_iff_zero_mem_opAdd

/-- Equality between the Stampacchia variational inequality solution set and `zeroSet (F + N_C)`.
-/
theorem stampacchiaVI_set_eq_zeroSet (C : Set H) (F : H → H) :
    {z : H | GameTheory.IsVariationalInequalitySol C F z} =
      zeroSet (opAdd (ofFun F) (convexNormalCone C)) :=
  (zeroSet_opAdd_convexNormalCone C F).symm

/-- Monotonicity of `F + N_C` when `F` is monotone on `C` (in particular, globally monotone). -/
theorem isSetMonotone_ofFun_add_convexNormalCone {C : Set H} {F : H → H}
    (hmono : GameTheory.IsMonotoneOperatorOn C F) :
    IsSetMonotone (opAdd (ofFun F) (convexNormalCone C)) :=
  isSetMonotone_opAdd_convexNormalCone hmono

end StampacchiaVI

/-! ## Matrix Game Saddle-Point Formulation (`ex:matrixgame`, `Manuscript.tex:389-397`) -/

section MatrixGame

/-- Joint simplex constraint set `Δ_ι × Δ_κ` in
`WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)`. -/
def matrixGameDomain (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Set (WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :=
  {p | p.fst ∈ Optimization.stdSimplex ι ∧ p.snd ∈ Optimization.stdSimplex κ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem matrixGameDomain_def :
    matrixGameDomain ι κ =
      {p : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) |
        p.fst ∈ Optimization.stdSimplex ι ∧ p.snd ∈ Optimization.stdSimplex κ} := (rfl)

@[simp]
theorem mem_matrixGameDomain_iff {p : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)} :
    p ∈ matrixGameDomain ι κ ↔
      p.fst ∈ Optimization.stdSimplex ι ∧ p.snd ∈ Optimization.stdSimplex κ := (Iff.rfl)

theorem matrixGameDomain_nonempty [Nonempty ι] [Nonempty κ] :
    (matrixGameDomain ι κ).Nonempty := by
  obtain ⟨x, hx⟩ := stdSimplex_nonempty (d := ι)
  obtain ⟨y, hy⟩ := stdSimplex_nonempty (d := κ)
  exact ⟨WithLp.toLp 2 (x, y), hx, hy⟩

theorem isClosed_matrixGameDomain : IsClosed (matrixGameDomain ι κ) :=
  (isClosed_stdSimplex.preimage (WithLp.continuous_fst 2 _ _)).inter
    (isClosed_stdSimplex.preimage (WithLp.continuous_snd 2 _ _))

theorem convex_matrixGameDomain : Convex ℝ (matrixGameDomain ι κ) := fun _ hp _ hq _ _ ha hb hab ↦
  ⟨convex_stdSimplex hp.1 hq.1 ha hb hab, convex_stdSimplex hp.2 hq.2 ha hb hab⟩

/-- Maximal monotonicity of the normal cone `N_C` on `C = Δ_ι × Δ_κ`. -/
theorem isMaximalMonotone_convexNormalCone_matrixGameDomain [Nonempty ι] [Nonempty κ] :
    IsMaximalMonotone (convexNormalCone (matrixGameDomain ι κ)) :=
  isMaximalMonotone_convexNormalCone matrixGameDomain_nonempty isClosed_matrixGameDomain
    convex_matrixGameDomain

section MatrixOp

variable [DecidableEq ι] [DecidableEq κ]

/-- First-order saddle-point operator `(x, y) ↦ (A y, -Aᵀ x)` for the matrix game
`min_{x ∈ Δ_ι} max_{y ∈ Δ_κ} ⟪x, A y⟫` (`ex:matrixgame`). -/
noncomputable def matrixGameOp (A : Matrix ι κ ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :=
  WithLp.toLp 2 (Matrix.toEuclideanLin A p.snd, -Matrix.toEuclideanLin Aᵀ p.fst)

theorem matrixGameOp_def (A : Matrix ι κ ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    matrixGameOp A p =
      WithLp.toLp 2 (Matrix.toEuclideanLin A p.snd, -Matrix.toEuclideanLin Aᵀ p.fst) := (rfl)

@[simp]
theorem matrixGameOp_fst (A : Matrix ι κ ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    (matrixGameOp A p).fst = Matrix.toEuclideanLin A p.snd := (rfl)

@[simp]
theorem matrixGameOp_snd (A : Matrix ι κ ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    (matrixGameOp A p).snd = -Matrix.toEuclideanLin Aᵀ p.fst := (rfl)

private lemma inner_toEuclideanLin_transpose (A : Matrix ι κ ℝ)
    (x : EuclideanSpace ℝ ι) (y : EuclideanSpace ℝ κ) :
    ⟪y, Matrix.toEuclideanLin Aᵀ x⟫_ℝ = ⟪x, Matrix.toEuclideanLin A y⟫_ℝ := by
  have h1 : Aᵀ = Aᴴ := rfl
  rw [h1, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right (Matrix.toEuclideanLin A) y x, real_inner_comm]

/-- Linearity under subtraction for `matrixGameOp A`. -/
theorem matrixGameOp_sub (A : Matrix ι κ ℝ)
    (p q : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    matrixGameOp A (p - q) = matrixGameOp A p - matrixGameOp A q := by
  rw [WithLp.ext_iff]; ext i
  · simp [matrixGameOp_fst]
  · simp [matrixGameOp_snd, sub_eq_add_neg, add_comm]

/-- Skew-symmetry identity `⟪p, matrixGameOp A p⟫_ℝ = 0`. -/
theorem inner_matrixGameOp_self (A : Matrix ι κ ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    ⟪p, matrixGameOp A p⟫_ℝ = 0 := by
  rw [WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd, WithLp.ofLp_fst, WithLp.ofLp_snd]
  simp only [matrixGameOp_fst, matrixGameOp_snd, inner_neg_right, inner_toEuclideanLin_transpose]
  ring

private noncomputable def matrixGameCLM (A : Matrix ι κ ℝ) :
    WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) →L[ℝ]
      WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ) :=
  LinearMap.toContinuousLinearMap
    { toFun := matrixGameOp A
      map_add' := fun p q ↦ by
        rw [WithLp.ext_iff]; ext i
        · simp [matrixGameOp_fst]
        · simp [matrixGameOp_snd]; ring
      map_smul' := fun c p ↦ by
        rw [WithLp.ext_iff]; ext i <;> simp [matrixGameOp_fst, matrixGameOp_snd, smul_neg] }

private lemma matrixGameCLM_coe (A : Matrix ι κ ℝ) : ⇑(matrixGameCLM A) = matrixGameOp A := rfl

/-- `matrixGameOp A` is monotone on `WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)`. -/
theorem isMonotoneOperator_matrixGameOp (A : Matrix ι κ ℝ) :
    IsMonotoneOperator (matrixGameOp A) := fun p q ↦ by
  rw [← matrixGameOp_sub, real_inner_comm, inner_matrixGameOp_self]

/-- Set-valued monotonicity of `matrixGameOp A + N_C` (`0`-comonotonicity). -/
theorem isSetMonotone_opAdd_matrixGameOp (A : Matrix ι κ ℝ) :
    IsSetMonotone (opAdd (ofFun (matrixGameOp A)) (convexNormalCone (matrixGameDomain ι κ))) :=
  isSetMonotone_opAdd_convexNormalCone fun p _ q _ ↦ isMonotoneOperator_matrixGameOp A p q

/-- Maximal monotonicity of `matrixGameOp A + N_C` when `ι` and `κ` are nonempty. -/
theorem isMaximalMonotone_opAdd_matrixGameOp [Nonempty ι] [Nonempty κ] (A : Matrix ι κ ℝ) :
    IsMaximalMonotone
      (opAdd (ofFun (matrixGameOp A)) (convexNormalCone (matrixGameDomain ι κ))) := by
  rw [opAdd_comm]
  have hS : ∀ p : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ),
      0 ≤ ⟪p, matrixGameCLM A p⟫_ℝ := fun p ↦ by
    change 0 ≤ ⟪p, matrixGameOp A p⟫_ℝ; rw [inner_matrixGameOp_self]
  simpa only [matrixGameCLM_coe] using
    isMaximalMonotone_convexNormalCone_matrixGameDomain.add_continuousLinearMap hS

private lemma norm_toEuclideanLin_sq_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (B : Matrix m n ℝ) (y : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanLin B y‖ ^ 2 ≤ (∑ i, ∑ j, B i j ^ 2) * ‖y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hrow : ∀ i : m, (Matrix.toEuclideanLin B y i) ^ 2 ≤
      (∑ j : n, B i j ^ 2) * ∑ j : n, y j ^ 2 := fun i ↦ by
    simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n) (fun j ↦ B i j) (fun j ↦ y j)
  exact (Finset.sum_le_sum fun i _ ↦ hrow i).trans_eq (Finset.sum_mul _ _ _).symm

/-- Frobenius norm bound `‖matrixGameOp A p‖ ^ 2 ≤ (∑ i, ∑ j, A i j ^ 2) * ‖p‖ ^ 2`. -/
theorem norm_matrixGameOp_sq_le (A : Matrix ι κ ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    ‖matrixGameOp A p‖ ^ 2 ≤ (∑ i, ∑ j, A i j ^ 2) * ‖p‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  simp only [matrixGameOp_fst, matrixGameOp_snd, norm_neg]
  have h2 := norm_toEuclideanLin_sq_le Aᵀ p.fst
  rw [show (∑ j : κ, ∑ i : ι, Aᵀ j i ^ 2) = ∑ i : ι, ∑ j : κ, A i j ^ 2 by
    rw [Finset.sum_comm]; rfl] at h2
  linarith [norm_toEuclideanLin_sq_le A p.snd, h2]

/-- Frobenius Lipschitz continuity of `matrixGameOp A`. -/
theorem lipschitz_matrixGameOp (A : Matrix ι κ ℝ)
    (p q : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    ‖matrixGameOp A p - matrixGameOp A q‖ ≤ Real.sqrt (∑ i, ∑ j, A i j ^ 2) * ‖p - q‖ := by
  rw [← matrixGameOp_sub]
  have hsqrt_sq : (Real.sqrt (∑ i, ∑ j, A i j ^ 2)) ^ 2 = ∑ i, ∑ j, A i j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq : ‖matrixGameOp A (p - q)‖ ^ 2 ≤ (Real.sqrt (∑ i, ∑ j, A i j ^ 2) * ‖p - q‖) ^ 2 := by
    rw [mul_pow, hsqrt_sq]; exact norm_matrixGameOp_sq_le A (p - q)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp hsq

/-- First-order saddle-point characterization (`ex:matrixgame`, `Manuscript.tex:394-396`):
`(x, y) ∈ Δ_ι × Δ_κ` is a saddle point of `⟪x, A y⟫` if and only if
`0 ∈ matrixGameOp A (x, y) + N_C(x, y)`. -/
theorem isSaddlePointOn_matrixGame_iff_zero_mem_opAdd (A : Matrix ι κ ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    (p.fst ∈ Optimization.stdSimplex ι ∧ p.snd ∈ Optimization.stdSimplex κ ∧
        IsSaddlePointOn (Optimization.stdSimplex ι) (Optimization.stdSimplex κ)
          (fun x y ↦ ⟪x, Matrix.toEuclideanLin A y⟫_ℝ) p.fst p.snd) ↔
      (0 : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) ∈
        opAdd (ofFun (matrixGameOp A)) (convexNormalCone (matrixGameDomain ι κ)) p := by
  rw [mem_opAdd_iff]
  have hneg : (∃ u ∈ ofFun (matrixGameOp A) p, ∃ v ∈ convexNormalCone (matrixGameDomain ι κ) p,
      u + v = 0) ↔ -(matrixGameOp A p) ∈ convexNormalCone (matrixGameDomain ι κ) p :=
    ⟨fun ⟨_, hu, _, hv, huv⟩ ↦ by rw [mem_ofFun_iff] at hu; subst hu
                                  rwa [eq_neg_of_add_eq_zero_right huv] at hv,
     fun hv ↦ ⟨matrixGameOp A p, rfl, -(matrixGameOp A p), hv, add_neg_cancel _⟩⟩
  rw [hneg, matrixGameDomain_def, convexNormalCone_prodLp]
  simp only [WithLp.neg_fst, WithLp.neg_snd, matrixGameOp_fst, matrixGameOp_snd, neg_neg,
    mem_convexNormalCone_iff]
  refine ⟨fun ⟨hp1, hp2, hs⟩ ↦ ⟨⟨hp1, fun x hx ↦ ?_⟩, ⟨hp2, fun y hy ↦ ?_⟩⟩,
    fun ⟨⟨hp1, h1⟩, ⟨hp2, h2⟩⟩ ↦ ⟨hp1, hp2, fun x hx y hy ↦ ?_⟩⟩
  · rw [inner_neg_left, neg_nonpos, inner_sub_right,
      real_inner_comm x (Matrix.toEuclideanLin A p.snd),
      real_inner_comm p.fst (Matrix.toEuclideanLin A p.snd), sub_nonneg]
    exact hs x hx p.snd hp2
  · rw [inner_sub_right, real_inner_comm y (Matrix.toEuclideanLin Aᵀ p.fst),
      real_inner_comm p.snd (Matrix.toEuclideanLin Aᵀ p.fst),
      inner_toEuclideanLin_transpose, inner_toEuclideanLin_transpose, sub_nonpos]
    exact hs p.fst hp1 y hy
  · have hle1 : ⟪p.fst, Matrix.toEuclideanLin A p.snd⟫_ℝ ≤
        ⟪x, Matrix.toEuclideanLin A p.snd⟫_ℝ := by
      have h := h1 x hx
      rwa [inner_neg_left, neg_nonpos, inner_sub_right,
        real_inner_comm x (Matrix.toEuclideanLin A p.snd),
        real_inner_comm p.fst (Matrix.toEuclideanLin A p.snd), sub_nonneg] at h
    have hle2 : ⟪p.fst, Matrix.toEuclideanLin A y⟫_ℝ ≤
        ⟪p.fst, Matrix.toEuclideanLin A p.snd⟫_ℝ := by
      have h := h2 y hy
      rwa [inner_sub_right, real_inner_comm y (Matrix.toEuclideanLin Aᵀ p.fst),
        real_inner_comm p.snd (Matrix.toEuclideanLin Aᵀ p.fst),
        inner_toEuclideanLin_transpose, inner_toEuclideanLin_transpose, sub_nonpos] at h
    exact hle2.trans hle1

/-- Variational inequality characterization of matrix-game saddle points on `Δ_ι × Δ_κ`. -/
theorem isSaddlePointOn_matrixGame_iff_vi (A : Matrix ι κ ℝ)
    (p : WithLp 2 (EuclideanSpace ℝ ι × EuclideanSpace ℝ κ)) :
    (p.fst ∈ Optimization.stdSimplex ι ∧ p.snd ∈ Optimization.stdSimplex κ ∧
        IsSaddlePointOn (Optimization.stdSimplex ι) (Optimization.stdSimplex κ)
          (fun x y ↦ ⟪x, Matrix.toEuclideanLin A y⟫_ℝ) p.fst p.snd) ↔
      GameTheory.IsVariationalInequalitySol (matrixGameDomain ι κ) (matrixGameOp A) p := by
  rw [isSaddlePointOn_matrixGame_iff_zero_mem_opAdd,
    ← isVariationalInequalitySol_iff_zero_mem_opAdd]

end MatrixOp

end MatrixGame

/-! ## Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuity

private lemma planarSpiralOp_neg1_3_lipschitz (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖planarSpiralOp (-1) 3 x - planarSpiralOp (-1) 3 y‖ ≤ (4 : ℝ) * ‖x - y‖ := by
  have hlip := (lipschitzWith_planarSpiralOp (-1 : ℝ) (3 : ℝ)).dist_le_mul x y
  rw [dist_eq_norm, dist_eq_norm] at hlip
  have hsqrt : Real.sqrt ((-1 : ℝ) ^ 2 + (3 : ℝ) ^ 2) ≤ (4 : ℝ) := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] using
      Real.sqrt_le_sqrt (by norm_num : (-1 : ℝ) ^ 2 + (3 : ℝ) ^ 2 ≤ (4 : ℝ) ^ 2)
  exact hlip.trans (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _))

/-- Joint non-degenerate intended-domain witness for `thm:sfbsmrate`:
`F = planarSpiralOp (-1) 3` on `EuclideanSpace ℝ (Fin 2)` with `G = ofFun 0`, `L = 4`,
`ρ = -1 / 10 < 0`, `r = 2`, `D = 1 / 40`, and `z₀ = (1, 0)` satisfies every hypothesis of
`sfbs_last_iterate_rate` and `sfbs_tsum_le` while `F + G` is strictly non-monotone and
`z₀ ∉ zeroSet (F + G)`. -/
theorem exists_nontrivial_sfbs_nonmonotone_comonotone_witness :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (G : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)))
      (L ρ r D : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)),
      0 < L ∧ (∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖) ∧
      IsMaximalMonotone G ∧ ρ < 0 ∧
      IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G) ∧
      ¬ IsSetMonotone (opAdd (ofFun F) G) ∧
      1 < r ∧ 0 < D ∧ D < (r - 1) * (1 / L + 2 * ρ) ∧
      (zeroSet (opAdd (ofFun F) G)).Nonempty ∧ z₀ ∉ zeroSet (opAdd (ofFun F) G) ∧
      (∀ k : ℕ, 1 ≤ k →
        infDist 0 (opAdd (ofFun F) G (sfbsZ F G L ρ r D z₀ k)) ^ 2 ≤
          ((r - 1) ^ 2 * r ^ 2 / (((r - 1) * (1 / L + 2 * ρ) * D - D ^ 2) * (k : ℝ) ^ 2)) *
            infDist z₀ (zeroSet (opAdd (ofFun F) G)) ^ 2) ∧
      (∑' k : ℕ, (1 / 2 : ℝ) * ((r - 1) * (1 / L + 2 * ρ) - D) * (2 * (k : ℝ) + r + 1) *
          ‖F (sfbsZ F G L ρ r D z₀ (k + 1)) + sfbsGTilde F G L ρ r D z₀ (k + 1)‖ ^ 2) ≤
        ((r ^ 3 - r ^ 2) / (2 * D)) * infDist z₀ (zeroSet (opAdd (ofFun F) G)) ^ 2 := by
  let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := planarSpiralOp (-1) 3
  let G : EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := ofFun 0
  let L : ℝ := 4; let ρ : ℝ := -1 / 10; let r : ℝ := 2; let D : ℝ := 1 / 40
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hop : opAdd (ofFun F) G = ofFun F := by rw [opAdd_ofFun]; ext x y; simp [mem_ofFun_iff]
  have hL : 0 < L := by norm_num
  have hF : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖ := planarSpiralOp_neg1_3_lipschitz
  have hG : IsMaximalMonotone G := isMaximalMonotone_zero
  have hT : IsSetCohypomonotone (-ρ) (opAdd (ofFun F) G) := by
    rw [hop]
    have hco := isSetCohypomonotone_planarSpiralOp (a := -1) (b := 3) (by norm_num)
    rwa [show (-(-1 : ℝ) / ((-1 : ℝ) ^ 2 + (3 : ℝ) ^ 2)) = -ρ by norm_num [ρ]] at hco
  have hnot : ¬ IsSetMonotone (opAdd (ofFun F) G) := by
    rw [hop]; exact not_isSetMonotone_planarSpiralOp (b := 3) (by norm_num)
  have hr : 1 < r := by norm_num
  have hD0 : 0 < D := by norm_num
  have hD : D < (r - 1) * (1 / L + 2 * ρ) := by norm_num [L, ρ, r, D]
  have hne : (zeroSet (opAdd (ofFun F) G)).Nonempty :=
    ⟨0, by rw [hop, zeroSet_ofFun]; simp [F]⟩
  have hz₀_not : z₀ ∉ zeroSet (opAdd (ofFun F) G) := by
    rw [hop, zeroSet_ofFun, Set.mem_ofPred_eq]; intro h0
    have h0' := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    simp [F, z₀] at h0'
  exact ⟨F, G, L, ρ, r, D, z₀, hL, hF, hG, by norm_num [ρ], hT, hnot, hr, hD0, hD, hne, hz₀_not,
    fun _ hk ↦ sfbs_last_iterate_rate hL hF hG hT hr hD0 hD hne z₀ hk,
    sfbs_tsum_le hL hF hG hT hr hD0 hD.le hne z₀⟩

/-- Joint non-degenerate intended-domain witness for `ex:matrixgame` and `thm:sfbsmrate` on a
2×2 matrix game (`GameTheory.matchingPenniesMatrix`): `(1/2, 1/2)` × `(1/2, 1/2)` is an interior
saddle point (`0 ∈ matrixGameOp A p* + N_C(p*)`), `(1, 0) × (1, 0) ∈ C` is not a saddle point,
`matrixGameOp A + N_C` is maximally monotone (`ρ = 0`), and `sfbs_last_iterate_rate` applies. -/
theorem exists_nontrivial_matrixGame_sfbs_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ)
      (pStar z₀ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) (L r D : ℝ),
      0 < L ∧ (∀ p q, ‖matrixGameOp A p - matrixGameOp A q‖ ≤ L * ‖p - q‖) ∧
      IsMaximalMonotone (convexNormalCone (matrixGameDomain (Fin 2) (Fin 2))) ∧
      IsMaximalMonotone
        (opAdd (ofFun (matrixGameOp A)) (convexNormalCone (matrixGameDomain (Fin 2) (Fin 2)))) ∧
      pStar ∈ matrixGameDomain (Fin 2) (Fin 2) ∧
      IsSaddlePointOn (Optimization.stdSimplex (Fin 2)) (Optimization.stdSimplex (Fin 2))
        (fun x y ↦ ⟪x, Matrix.toEuclideanLin A y⟫_ℝ) pStar.fst pStar.snd ∧
      pStar ∈ zeroSet
        (opAdd (ofFun (matrixGameOp A)) (convexNormalCone (matrixGameDomain (Fin 2) (Fin 2)))) ∧
      z₀ ∈ matrixGameDomain (Fin 2) (Fin 2) ∧
      ¬ IsSaddlePointOn (Optimization.stdSimplex (Fin 2)) (Optimization.stdSimplex (Fin 2))
        (fun x y ↦ ⟪x, Matrix.toEuclideanLin A y⟫_ℝ) z₀.fst z₀.snd ∧
      1 < r ∧ 0 < D ∧ D < (r - 1) * (1 / L) ∧
      (∀ k : ℕ, 1 ≤ k →
        infDist 0
          (opAdd (ofFun (matrixGameOp A)) (convexNormalCone (matrixGameDomain (Fin 2) (Fin 2)))
            (sfbsZ (matrixGameOp A) (convexNormalCone (matrixGameDomain (Fin 2) (Fin 2)))
              L 0 r D z₀ k)) ^ 2 ≤
          ((r - 1) ^ 2 * r ^ 2 / (((r - 1) * (1 / L) * D - D ^ 2) * (k : ℝ) ^ 2)) *
            infDist z₀ (zeroSet
              (opAdd (ofFun (matrixGameOp A))
                (convexNormalCone (matrixGameDomain (Fin 2) (Fin 2))))) ^ 2) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of GameTheory.matchingPenniesMatrix
  let halfVec : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let pStar : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 (halfVec, halfVec)
  let z₀ : WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 (e0, e0)
  let L : ℝ := 2; let r : ℝ := 2; let D : ℝ := 1 / 4
  have hL : 0 < L := by norm_num
  have hF_lip : ∀ p q, ‖matrixGameOp A p - matrixGameOp A q‖ ≤ L * ‖p - q‖ := fun p q ↦ by
    have h := lipschitz_matrixGameOp A p q
    have hsum : (∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2) = 4 := by
      simp [A, GameTheory.matchingPenniesMatrix_apply]; norm_num
    rwa [hsum, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  have hG := isMaximalMonotone_convexNormalCone_matrixGameDomain (ι := Fin 2) (κ := Fin 2)
  have hmax := isMaximalMonotone_opAdd_matrixGameOp A
  have hp_mem : halfVec ∈ Optimization.stdSimplex (Fin 2) :=
    mem_stdSimplex_iff.mpr ⟨fun _ ↦ by norm_num, by simp [halfVec]⟩
  have hp_dom : pStar ∈ matrixGameDomain (Fin 2) (Fin 2) := ⟨hp_mem, hp_mem⟩
  have hp_op_zero : matrixGameOp A pStar = 0 := by
    rw [matrixGameOp_def, WithLp.ext_iff]; ext i
    · change (A *ᵥ pStar.snd.ofLp) i = 0
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, pStar, halfVec, A,
          GameTheory.matchingPenniesMatrix_apply]
    · change -(Aᵀ *ᵥ pStar.fst.ofLp) i = 0
      fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply, pStar, halfVec,
          A, GameTheory.matchingPenniesMatrix_apply]
  have hp_zero : pStar ∈ zeroSet
      (opAdd (ofFun (matrixGameOp A)) (convexNormalCone (matrixGameDomain (Fin 2) (Fin 2)))) :=
    mem_zeroSet_iff.mpr ⟨matrixGameOp A pStar, rfl, 0, zero_mem_convexNormalCone hp_dom,
      by simp [hp_op_zero]⟩
  have hp_saddle :=
    ((isSaddlePointOn_matrixGame_iff_zero_mem_opAdd A pStar).mpr (mem_zeroSet_iff.mp hp_zero)).2.2
  have he0_mem : e0 ∈ Optimization.stdSimplex (Fin 2) :=
    mem_stdSimplex_iff.mpr ⟨fun i ↦ by dsimp [e0]; fin_cases i <;> norm_num,
      by simp [e0, Fin.sum_univ_two]⟩
  have he1_mem : e1 ∈ Optimization.stdSimplex (Fin 2) :=
    mem_stdSimplex_iff.mpr ⟨fun i ↦ by dsimp [e1]; fin_cases i <;> norm_num,
      by simp [e1, Fin.sum_univ_two]⟩
  have hz₀_not_saddle :
      ¬ IsSaddlePointOn (Optimization.stdSimplex (Fin 2)) (Optimization.stdSimplex (Fin 2))
        (fun x y ↦ ⟪x, Matrix.toEuclideanLin A y⟫_ℝ) z₀.fst z₀.snd := fun hs ↦ by
    have hval := hs e0 he0_mem e1 he1_mem
    have hinner1 : ⟪z₀.fst, Matrix.toEuclideanLin A e1⟫_ℝ = 1 := by
      rw [show Matrix.toEuclideanLin A e1 = WithLp.toLp 2 (A *ᵥ e1.ofLp) from rfl,
        PiLp.inner_apply, Fin.sum_univ_two]
      simp [z₀, e0, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A,
        GameTheory.matchingPenniesMatrix_apply]
    have hinner2 : ⟪e0, Matrix.toEuclideanLin A z₀.snd⟫_ℝ = -1 := by
      rw [show Matrix.toEuclideanLin A z₀.snd = WithLp.toLp 2 (A *ᵥ z₀.snd.ofLp) from rfl,
        PiLp.inner_apply, Fin.sum_univ_two]
      simp [z₀, e0, Matrix.mulVec, dotProduct, Fin.sum_univ_two, A,
        GameTheory.matchingPenniesMatrix_apply]
    linarith
  have hr : 1 < r := by norm_num
  have hD0 : 0 < D := by norm_num
  have hD : D < (r - 1) * (1 / L) := by norm_num [L, r, D]
  have hT : IsSetCohypomonotone (-0)
      (opAdd (ofFun (matrixGameOp A)) (convexNormalCone (matrixGameDomain (Fin 2) (Fin 2)))) := by
    rw [neg_zero, isSetCohypomonotone_zero_iff]; exact hmax.isSetMonotone
  refine ⟨A, pStar, z₀, L, r, D, hL, hF_lip, hG, hmax, hp_dom, hp_saddle, hp_zero,
    ⟨he0_mem, he0_mem⟩, hz₀_not_saddle, hr, hD0, hD, fun k hk ↦ ?_⟩
  simpa using
    sfbs_last_iterate_rate hL hF_lip hG hT hr hD0 (by simpa using hD) ⟨pStar, hp_zero⟩ z₀ hk

end NonVacuity

end Papers.arxiv_2406_10793

end
