module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berfin Şimşek, Amire Bendjeddou, Daniel
   Hsu, "Learning Gaussian Multi-Index Models with Gradient Flow: Time Complexity and
   Directional Convergence", arXiv:2411.08798 (v1), https://arxiv.org/abs/2411.08798v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2411_08798.DirectionalConvergence
public import Papers.arxiv_2411_08798.MildOverparameterization
public import Papers.arxiv_2411_08798.SaddleToMinimum

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Formal Counterexamples and Boundary Witnesses for Source Discrepancies

Self-contained Lean 4 counterexamples and boundary witnesses under standard Lean axioms for the
five statement discrepancies (and one non-singularity boundary note in `SaddleToMinimum`) in
`aistats.tex` (`arXiv:2411.08798v1`):

1. **Erratum 1 (`thm_saddle_min_k1_counterexample`, `thm_saddle_min_morse_index`)**:
   In `thm:saddle-min` and `thm:saddle-min-app`, the strict-saddle regime omits $k \ge 2$: at
   $k = 1$, $d = 2$, $p^* = 3$, $\beta = 0$, $\bar{w} = v_0$ is a strict local (and unique
   spherical global) minimum rather than a saddle. Moreover, the proof concludes that $\bar{w}$
   has Morse index $k$, whereas for $k \ge 2$ and $d > k$ the negative-curvature tangent subspace
   $\mathrm{span}(v) \cap \bar{w}^\perp$ has dimension $k - 1 \neq k$ (and no $k$-dimensional
   negative-curvature tangent subspace exists).
2. **Erratum 2 (`fixed_points_odd_count_sphere_vs_projective`,
   `fixed_points_odd_k1_d2_witness`)**:
   In Section 2.2 ("Complete set of fixed points"), the count $2^k - 1$ for odd $p^* \ge 3$
   counts positive-eigenvalue ($\lambda > 0$) unit eigenvectors of $T$, whereas on the unit sphere
   $\mathbb{S}^{d-1}$ both $\pm w$ are fixed points since $p^* - 1$ is even, yielding $2(2^k - 1)$
   isolated fixed points in $\mathrm{span}(v)$ ($2 \neq 1$ already at $k = 1, d = 2, p^* = 3$).
3. **Erratum 3 (`prop_dir_converge_even_zero_init_counterexample`)**:
   In `prop:dir-converge` and `prop:dir-converge-app` part (ii), the even-$\sigma^*$ convergence
   claim omits $|u_1(0)| > 0$: at $\ell = k = 1$, $d = 2$, $p^* = 4$ ($\sigma = \sigma^* = h_4$)
   with $w_0 = e_1 \perp v_0 = e_0$, the magnitude ordering over $I = \emptyset$ holds vacuously,
   yet the constant trajectory $w(t) = w_0$ has $u(t) = 0 \not\to \pm 1$.
4. **Erratum 4 (`avgVec_loss_k1_constant`, `avgVec_loss_k1_constant_counterexample`)**:
   In Section 3 and Appendix C, $\frac{d}{d\beta} L_\beta(\bar{w}) < 0$ and
   $L_0(\bar{w}) > L_1(\bar{w})$ are stated without requiring $k \ge 2$; at $k = 1$,
   $L_\beta(\bar{w})$ is constant in $\beta$ with zero derivative and
   $L_0(\bar{w}) = L_1(\bar{w})$.
5. **Erratum 6 (`isCollected_odd_counterexample`, `isCollected_even_pos_inner_counterexample`;
   `README.md#formalization-notes` §6)**:
   In Section 2.3 (`sec:gflow-mild-OP`, line 427), `IsCollected v j (W₀ i)` alone does not imply
   $W_i(t) \to v_j$: for odd $p^* = 3$ ($w_0 = -v_0$) the flow stays at $-v_0 \not\to v_1$, and
   for even $p^* = 4$ even with $0 < \langle v_0, w_0 \rangle$ ($w_0 = (v_0 - 2v_1)/\sqrt{5}$) the
   flow converges to $-v_1 \neq v_0$. Positive-orthant collection reduces single-neuron probability
   from $1 / k$ to $1 / (k \cdot 2^k)$, whereas `IsAbsCollected` with
   $\langle v_j, w_0 \rangle \neq 0$ retains probability $1 / k$.
-/

public section

namespace Papers.arxiv_2411_08798

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped InnerProductSpace RealInnerProductSpace Topology

/-! ### Shared Witness Helpers -/

section Helpers

private lemma corrCoeff_normHermite_self (p q : ℕ) :
    corrCoeff (normHermite p) (normHermite p) q = if q = p then 1 else 0 := by
  rw [corrCoeff_apply, normHermiteCoeff_normHermite]
  by_cases h : q = p
  · subst h; simp
  · simp [h, Ne.symm h]

private lemma assumpSeriesConvergence_normHermite (p : ℕ) (lam_max : ℝ) :
    AssumpSeriesConvergence (normHermite p) (normHermite p) p lam_max := by
  rw [assumpSeriesConvergence_iff]
  exact summable_of_ne_finset_zero (s := {0}) fun _ hr ↦ by
    simp [corrCoeff_apply, Finset.notMem_singleton.mp hr]

private lemma singleBasis_orthonormal (d : ℕ) (i : Fin d) :
    Orthonormal ℝ (fun _ : Fin 1 ↦ EuclideanSpace.basisFun (Fin d) ℝ i) := by
  rw [orthonormal_iff_ite]; intro a b; fin_cases a; fin_cases b; simp

private lemma singleBasis_isEquiangularFrame (d : ℕ) (i : Fin d) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) :
    IsEquiangularFrame (fun _ : Fin 1 ↦ EuclideanSpace.basisFun (Fin d) ℝ i) β := by
  refine ⟨hβ0, hβ1, fun _ ↦ (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i, fun a b hab ↦ ?_⟩
  fin_cases a; fin_cases b; exact absurd rfl hab

private lemma avgVec_single {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : Fin 1 → E} (hv : ‖v 0‖ = 1) : avgVec v = v 0 := by
  rw [avgVec_def, Fin.sum_univ_one, hv, inv_one, one_smul]

end Helpers

/-! ### Erratum 1: Missing $k \ge 2$ in Saddle-to-Minimum and Morse Index $k - 1$ vs. $k$ -/

section Erratum1

private lemma one_add_beta_mul_sub_pos_err {k : ℕ} (hk : 1 ≤ k) {β : ℝ} (hβ0 : 0 ≤ β) :
    0 < 1 + β * ((k : ℝ) - 1) := by
  linarith [mul_nonneg hβ0 (sub_nonneg.mpr (Nat.one_le_cast.mpr hk))]

/-- Counterexample showing the strict-saddle regime requires $k \ge 2$: for $k = 1$, $d = 2$
($k < d$), $p^* = P = 3$, $\beta = 0 \in [0, \frac{p^* - 2}{k + p^* - 2}) = [0, 1/2)$,
$\sigma = \sigma^* = h_3$, and $v_0 = e_0 \in \mathbb{R}^2$, $\bar{w} = v_0$ is a spherical fixed
point with trivial subspace $\mathrm{span}(v) \cap \bar{w}^\perp = \{0\}$ (dimension $0 \neq 1$),
strictly positive second derivative `3 > 0`, and a strict local minimum along every unit tangent
direction $v_{\mathrm{dir}} \perp \bar{w}$ (and is the strict global minimum on
$\mathbb{S}^1$). -/
theorem thm_saddle_min_k1_counterexample (C : ℝ) :
    ∃ v : Fin 1 → EuclideanSpace ℝ (Fin 2),
      v 0 = EuclideanSpace.basisFun (Fin 2) ℝ 0 ∧
      1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      HasInformationExponent (normHermite 3) 3 ∧
      0 < corrCoeff (normHermite 3) (normHermite 3) 3 ∧
      IsEquiangularFrame v 0 ∧
      (0 : ℝ) ∈ Set.Ico 0 (criticalBeta 1 3) ∧
      criticalBeta 1 3 = 1 / 2 ∧
      avgVec v = v 0 ∧
      IsSphericalFixedPoint (dualSphereLoss (normHermite 3) (normHermite 3) v C) (avgVec v) ∧
      Module.finrank ℝ ↥(Submodule.span ℝ (Set.range v) ⊓
        (Submodule.span ℝ ({avgVec v} : Set (EuclideanSpace ℝ (Fin 2))))ᗮ) = 0 ∧
      (∃ v_dir : EuclideanSpace ℝ (Fin 2), ‖v_dir‖ = 1 ∧ ⟪avgVec v, v_dir⟫_ℝ = 0) ∧
      (∀ v_dir : EuclideanSpace ℝ (Fin 2), ‖v_dir‖ = 1 → ⟪avgVec v, v_dir⟫_ℝ = 0 →
        deriv (deriv (greatCircleLoss (corrCoeff (normHermite 3) (normHermite 3)) 3 3 v C
          v_dir)) 0 = 3 ∧
        0 < deriv (deriv (greatCircleLoss (corrCoeff (normHermite 3) (normHermite 3)) 3 3 v C
          v_dir)) 0 ∧
        (∀ᶠ θ in 𝓝[≠] (0 : ℝ),
          greatCircleLoss (corrCoeff (normHermite 3) (normHermite 3)) 3 3 v C v_dir 0 <
            greatCircleLoss (corrCoeff (normHermite 3) (normHermite 3)) 3 3 v C v_dir θ) ∧
        IsLocalMin (greatCircleLoss (corrCoeff (normHermite 3) (normHermite 3)) 3 3 v C v_dir)
          0) ∧
      (¬ ∃ v_dir : EuclideanSpace ℝ (Fin 2), ‖v_dir‖ = 1 ∧ ⟪avgVec v, v_dir⟫_ℝ = 0 ∧
        deriv (deriv (greatCircleLoss (corrCoeff (normHermite 3) (normHermite 3)) 3 3 v C
          v_dir)) 0 < 0) ∧
      (∀ w : EuclideanSpace ℝ (Fin 2), ‖w‖ = 1 → w ≠ avgVec v →
        dualSphereLoss (normHermite 3) (normHermite 3) v C (avgVec v) <
          dualSphereLoss (normHermite 3) (normHermite 3) v C w) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let v : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ b 0
  have hv0_norm : ‖v 0‖ = 1 := b.orthonormal.1 0
  have hequi : IsEquiangularFrame v 0 := singleBasis_isEquiangularFrame 2 0 le_rfl zero_le_one
  have havg : avgVec v = v 0 := avgVec_single hv0_norm
  have hcrit : criticalBeta 1 3 = 1 / 2 := by rw [criticalBeta_apply]; norm_num
  have hfp : IsSphericalFixedPoint (dualSphereLoss (normHermite 3) (normHermite 3) v C)
      (avgVec v) :=
    isSphericalFixedPoint_avgVec (by omega) (hasInformationExponent_normHermite (by omega)) hequi
      (by norm_num) (assumpSeriesConvergence_normHermite 3 2) C
  have hbot : Submodule.span ℝ (Set.range v) ⊓
      (Submodule.span ℝ ({avgVec v} : Set (EuclideanSpace ℝ (Fin 2))))ᗮ = ⊥ :=
    eq_bot_iff.mpr fun x ⟨hx_span, hx_orth⟩ ↦ by
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx_span
      rw [Fin.sum_univ_one] at hx_orth ⊢
      have hinner0 : ⟪avgVec v, a 0 • v 0⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal' _ _).mp hx_orth _ (Submodule.subset_span rfl)
      rw [havg, real_inner_smul_right, real_inner_self_eq_norm_sq, hv0_norm, one_pow, mul_one]
        at hinner0
      simp [hinner0]
  have hc3 : corrCoeff (normHermite 3) (normHermite 3) 3 = 1 := by simp [corrCoeff_apply]
  have hc_nn : ∀ p ∈ Finset.Icc 3 3, 0 ≤ corrCoeff (normHermite 3) (normHermite 3) p :=
    fun p hp ↦ by
      rw [Finset.Icc_self, Finset.mem_singleton] at hp; subst hp; simp [corrCoeff_apply]
  have hmin_gen := (thm_saddle_min (by omega) le_rfl (by linarith [hc3]) hc_nn
    C (singleBasis_isEquiangularFrame 2 0 (β := 3 / 4) (by norm_num) (by norm_num))).1 (by omega)
    (by norm_num)
  have hcurv : ∀ v_dir : EuclideanSpace ℝ (Fin 2), ‖v_dir‖ = 1 → ⟪avgVec v, v_dir⟫_ℝ = 0 →
      deriv (deriv (greatCircleLoss (corrCoeff (normHermite 3) (normHermite 3)) 3 3 v C v_dir))
        0 = 3 ∧
      0 < deriv (deriv (greatCircleLoss (corrCoeff (normHermite 3) (normHermite 3)) 3 3 v C
        v_dir)) 0 ∧
      (∀ᶠ θ in 𝓝[≠] (0 : ℝ),
        greatCircleLoss (corrCoeff (normHermite 3) (normHermite 3)) 3 3 v C v_dir 0 <
          greatCircleLoss (corrCoeff (normHermite 3) (normHermite 3)) 3 3 v C v_dir θ) ∧
      IsLocalMin (greatCircleLoss (corrCoeff (normHermite 3) (normHermite 3)) 3 3 v C v_dir)
        0 := by
    intro v_dir hv_dir horth
    have hv_orth : ⟪v_dir, v 0⟫_ℝ = 0 := by rw [real_inner_comm, ← havg, horth]
    have hd2 : deriv (deriv (greatCircleLoss (corrCoeff (normHermite 3) (normHermite 3)) 3 3 v C
        v_dir)) 0 = 3 := by
      rw [secondDeriv_greatCircleLoss_zero, Finset.Icc_self, Finset.sum_singleton, hc3,
        Fin.sum_univ_one, havg, real_inner_self_eq_norm_sq, hv0_norm, hv_orth]; norm_num
    obtain ⟨hd_pos, hev, hloc⟩ := hmin_gen.2.2.2 v_dir hv_dir horth
    exact ⟨hd2, hd_pos, hev, hloc⟩
  refine ⟨v, rfl, by simp, hasInformationExponent_normHermite (by omega), by linarith [hc3],
    hequi, ⟨le_rfl, by rw [hcrit]; norm_num⟩, hcrit, havg, hfp, by rw [hbot, finrank_bot],
    ⟨b 1, b.orthonormal.1 1, by rw [havg]; exact b.orthonormal.2 (by decide)⟩, hcurv,
    fun ⟨v_dir, hv_dir, horth, hlt⟩ ↦ by linarith [(hcurv v_dir hv_dir horth).2.1], ?_⟩
  intro w hw hne
  have hloss_all : ∀ x : EuclideanSpace ℝ (Fin 2),
      dualSphereLoss (normHermite 3) (normHermite 3) v C x = C - ⟪v 0, x⟫_ℝ ^ 3 := fun x ↦ by
    simp [dualSphereLoss_apply, dualActivation_normHermite_right]
  have hsub_pos : 0 < ‖w - v 0‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (havg ▸ hne)))
  have hinner_lt : ⟪v 0, w⟫_ℝ < 1 := by
    rw [norm_sub_sq_real, hw, hv0_norm, real_inner_comm (v 0) w] at hsub_pos; linarith
  have hinner_ge : -1 ≤ ⟪v 0, w⟫_ℝ := (abs_le.mp ((abs_real_inner_le_norm (v 0) w).trans_eq
    (by rw [hv0_norm, hw, mul_one]))).1
  have hpow_lt : ⟪v 0, w⟫_ℝ ^ 3 < 1 := by
    rcases le_or_gt 0 ⟪v 0, w⟫_ℝ with _ | _ <;> nlinarith [sq_nonneg ⟪v 0, w⟫_ℝ]
  rw [hloss_all w, hloss_all (avgVec v), havg, real_inner_self_eq_norm_sq, hv0_norm]; linarith

/-- Morse index of $\bar{w}$ in the strict-saddle regime ($k \ge 2$, $k < \dim E$,
$\beta < \beta_c$) is $k - 1 \neq k$: the negative-curvature tangent subspace
$W_{\mathrm{neg}} = \mathrm{span}(v) \cap \bar{w}^\perp$ has dimension $k - 1$, its complement
$W_{\mathrm{pos}} = \mathrm{span}(v)^\perp$ inside $\bar{w}^\perp$ has strictly positive second
derivative along every unit direction, and no subspace $U \le \bar{w}^\perp$ on which every unit
direction has negative second derivative can have dimension $\ge k$. -/
theorem thm_saddle_min_morse_index {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {c : ℕ → ℝ} {p_star P : ℕ} (hp2 : 2 ≤ p_star) (hpP : p_star ≤ P)
    (hc_pstar : 0 < c p_star) (hc_nn : ∀ p ∈ Finset.Icc p_star P, 0 ≤ c p) (C : ℝ)
    {k : ℕ} (hk : 2 ≤ k) (hdim : k < Module.finrank ℝ E)
    {v : Fin k → E} {β : ℝ} (hequi : IsEquiangularFrame v β)
    (hβ : β < criticalBeta k p_star) :
    let T : Submodule ℝ E := (Submodule.span ℝ ({avgVec v} : Set E))ᗮ
    let W_neg : Submodule ℝ E := Submodule.span ℝ (Set.range v) ⊓ T
    let W_pos : Submodule ℝ E := (Submodule.span ℝ (Set.range v))ᗮ
    Module.finrank ℝ W_neg = k - 1 ∧
    Module.finrank ℝ W_neg ≠ k ∧
    0 < Module.finrank ℝ W_neg ∧
    Module.finrank ℝ W_pos = Module.finrank ℝ E - k ∧
    (∀ v_dir : E, ‖v_dir‖ = 1 → v_dir ∈ W_neg →
      deriv (deriv (greatCircleLoss c p_star P v C v_dir)) 0 < 0) ∧
    (∀ v_perp : E, ‖v_perp‖ = 1 → v_perp ∈ W_pos →
      0 < deriv (deriv (greatCircleLoss c p_star P v C v_perp)) 0) ∧
    (∀ U : Submodule ℝ E, U ≤ T →
      (∀ u : E, ‖u‖ = 1 → u ∈ U → deriv (deriv (greatCircleLoss c p_star P v C u)) 0 < 0) →
      Module.finrank ℝ U ≤ k - 1 ∧ Module.finrank ℝ U ≠ k) := by
  intro T W_neg W_pos
  have hk1 : 1 ≤ k := by omega
  have hβ_lt : β < ((p_star : ℝ) - 2) / ((k : ℝ) + (p_star : ℝ) - 2) := by
    rwa [← criticalBeta_apply]
  have hp_den : 0 < (k : ℝ) + (p_star : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : (2 : ℝ) ≤ (p_star : ℝ) := by exact_mod_cast hp2
    linarith
  have hβ1 : β < 1 := hβ_lt.trans ((div_lt_one hp_den).mpr (by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith))
  have hsaddle := (thm_saddle_min hp2 hpP hc_pstar hc_nn C hequi).2 hk hdim hβ_lt
  have hW_neg_dim : Module.finrank ℝ W_neg = k - 1 := hsaddle.1
  have hlin : LinearIndependent ℝ v :=
    Matrix.linearIndependent_of_posDef_gram (equiangular_gram_posDef hequi hβ1)
  have hW_pos_dim : Module.finrank ℝ W_pos = Module.finrank ℝ E - k := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range v))
    rw [finrank_span_eq_card hlin, Fintype.card_fin] at hsum
    change k + Module.finrank ℝ W_pos = Module.finrank ℝ E at hsum; omega
  have hpos_curv : ∀ v_perp : E, ‖v_perp‖ = 1 → v_perp ∈ W_pos →
      0 < deriv (deriv (greatCircleLoss c p_star P v C v_perp)) 0 := by
    intro v_perp _ hv_mem
    have hj0 : ∀ j : Fin k, ⟪v_perp, v j⟫_ℝ = 0 := fun j ↦ by
      rw [real_inner_comm]
      exact (Submodule.span ℝ (Set.range v)).inner_right_of_mem_orthogonal
        (Submodule.subset_span ⟨j, rfl⟩) hv_mem
    have hα_pos : 0 < Real.sqrt ((1 + β * ((k : ℝ) - 1)) / (k : ℝ)) :=
      Real.sqrt_pos.mpr (div_pos (one_add_beta_mul_sub_pos_err hk1 hequi.1)
        (Nat.cast_pos.mpr hk1))
    rw [secondDeriv_greatCircleLoss_zero]
    refine Finset.sum_pos' (fun p hp_mem ↦ ?_) ⟨p_star, Finset.mem_Icc.mpr ⟨le_rfl, hpP⟩, ?_⟩
    · refine mul_nonneg (mul_nonneg (hc_nn p hp_mem) (Nat.cast_nonneg p))
        (Finset.sum_nonneg fun j _ ↦ ?_)
      rw [hj0 j, sq, mul_zero, mul_zero, zero_add, inner_avgVec_eq hequi j]
      exact pow_nonneg hα_pos.le p
    · have hp_pos : (0 : ℝ) < (p_star : ℝ) := by exact_mod_cast (by omega : 0 < p_star)
      refine mul_pos (mul_pos hc_pstar hp_pos) (Finset.sum_pos' (fun j _ ↦ ?_)
        ⟨⟨0, hk1⟩, Finset.mem_univ _, ?_⟩)
      · rw [hj0 j, sq, mul_zero, mul_zero, zero_add, inner_avgVec_eq hequi j]
        exact pow_nonneg hα_pos.le p_star
      · rw [hj0 ⟨0, hk1⟩, sq, mul_zero, mul_zero, zero_add, inner_avgVec_eq hequi ⟨0, hk1⟩]
        exact pow_pos hα_pos p_star
  refine ⟨hW_neg_dim, by omega, by omega, hW_pos_dim, ?_, hpos_curv, ?_⟩
  · intro v_dir hv_dir hv_mem
    have horth : ⟪avgVec v, v_dir⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' _ _).mp hv_mem.2 _ (Submodule.subset_span rfl)
    exact (hsaddle.2.1 v_dir hv_dir horth hv_mem.1).1
  · intro U hUT hU_neg
    have havg_mem : avgVec v ∈ Submodule.span ℝ (Set.range v) := by
      rw [avgVec_def]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ ↦ Submodule.subset_span ⟨j, rfl⟩)
    have hW_pos_le_T : W_pos ≤ T :=
      Submodule.orthogonal_le ((Submodule.span_singleton_le_iff_mem _ _).mpr havg_mem)
    have hdisj : U ⊓ W_pos = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      by_contra hx0
      let u : E := ‖x‖⁻¹ • x
      have hu_norm : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hx0)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
      linarith [hU_neg u hu_norm (U.smul_mem _ hx.1), hpos_curv u hu_norm (W_pos.smul_mem _ hx.2)]
    have havg_ne : avgVec v ≠ 0 := fun h0 ↦ by
      have h1 := norm_avgVec_eq_one hk1 hequi; rw [h0, norm_zero] at h1; norm_num at h1
    have hT_dim : Module.finrank ℝ T = Module.finrank ℝ E - 1 := by
      have hsum :=
        Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({avgVec v} : Set E))
      rw [finrank_span_singleton havg_ne] at hsum
      change 1 + Module.finrank ℝ T = Module.finrank ℝ E at hsum; omega
    have hsup_dim : Module.finrank ℝ ↥(U ⊔ W_pos) ≤ Module.finrank ℝ E - 1 :=
      (Submodule.finrank_mono (sup_le hUT hW_pos_le_T)).trans_eq hT_dim
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq U W_pos
    rw [hdisj, finrank_bot, add_zero, hW_pos_dim] at hgrass
    exact ⟨by omega, by omega⟩

end Erratum1

/-! ### Erratum 2: $2(2^k - 1)$ Sphere Fixed Points vs. $2^k - 1$ ($\lambda > 0$) Eigenvectors -/

section Erratum2

/-- For odd $p^* \ge 3$ and $k \ge 1$ orthonormal index vectors, `dualSphereLoss` has
$2(2^k - 1)$ isolated unit-sphere fixed points in $\mathrm{span}(v)$, whereas $2^k - 1$ counts the
positive-eigenvalue ($\lambda > 0$) unit eigenvectors of $T = \sum_{j=1}^k v_j^{\otimes p^*}$;
because $p^* - 1$ is even, every fixed point $w$ pairs with its distinct antipode $-w$. -/
theorem fixed_points_odd_count_sphere_vs_projective {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {k p_star : ℕ} {σ : ℝ → ℝ}
    (hk : 1 ≤ k) (hp : 3 ≤ p_star) (hodd : Odd p_star)
    (hc : corrCoeff σ (normHermite p_star) p_star ≠ 0) {v : Fin k → E}
    (hv : Orthonormal ℝ v) (C : ℝ) :
    {w : E | w ∈ Submodule.span ℝ (Set.range v) ∧
      IsSphericalFixedPoint (dualSphereLoss σ (normHermite p_star) v C) w}.ncard =
        2 * (2 ^ k - 1) ∧
    {w : E | ‖w‖ = 1 ∧ ∃ lam : ℝ, 0 < lam ∧
      ∑ j : Fin k, ⟪v j, w⟫_ℝ ^ (p_star - 1) • v j = lam • w}.ncard = 2 ^ k - 1 ∧
    2 ^ k - 1 < 2 * (2 ^ k - 1) ∧
    2 * (2 ^ k - 1) ≠ 2 ^ k - 1 ∧
    (∀ w : E, w ∈ Submodule.span ℝ (Set.range v) →
      IsSphericalFixedPoint (dualSphereLoss σ (normHermite p_star) v C) w →
        -w ∈ Submodule.span ℝ (Set.range v) ∧
        IsSphericalFixedPoint (dualSphereLoss σ (normHermite p_star) v C) (-w) ∧
        -w ≠ w) := by
  have hpow_ge : 1 ≤ 2 ^ k - 1 := by
    have h2 : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk; omega
  refine ⟨ncard_sphericalFixedPoints_span_odd hp hodd hc hv C,
    ncard_pos_orth_tensor_eigenvectors_odd hp hodd hv, by omega, by omega, ?_⟩
  intro w hw_span hfp
  obtain ⟨hw_norm, lam, hlam⟩ := (prop_fixed_points hp hc v C w).mp hfp
  have heven_sub : Even (p_star - 1) := by obtain ⟨m, rfl⟩ := hodd; exact ⟨m, by omega⟩
  have hneg_fp : IsSphericalFixedPoint (dualSphereLoss σ (normHermite p_star) v C) (-w) := by
    rw [prop_fixed_points hp hc v C (-w)]
    refine ⟨by rwa [norm_neg], -lam, ?_⟩
    simp_rw [inner_neg_right, heven_sub.neg_pow, neg_smul_neg]; exact hlam
  have hne : -w ≠ w := fun heq ↦ by
    have hw2 : (2 : ℝ) • w = 0 := by rw [two_smul, ← neg_add_cancel w]; congr 1; exact heq.symm
    rw [(smul_eq_zero.mp hw2).resolve_left (by norm_num), norm_zero] at hw_norm
    norm_num at hw_norm
  exact ⟨Submodule.neg_mem _ hw_span, hneg_fp, hne⟩

/-- Explicit $k = 1, d = 2, p^* = 3$ witness: both $+v_0$ and $-v_0$ are unit spherical fixed
points in $\mathrm{span}(v_0)$, giving $2 \neq 1 = 2^1 - 1$ fixed points in $\mathrm{span}(v_0)$
vs. $1 = 2^1 - 1$ positive-eigenvalue eigenvector of $T$. -/
theorem fixed_points_odd_k1_d2_witness (C : ℝ) :
    ∃ v : Fin 1 → EuclideanSpace ℝ (Fin 2),
      v 0 = EuclideanSpace.basisFun (Fin 2) ℝ 0 ∧
      Orthonormal ℝ v ∧
      IsSphericalFixedPoint (dualSphereLoss (normHermite 3) (normHermite 3) v C) (v 0) ∧
      IsSphericalFixedPoint (dualSphereLoss (normHermite 3) (normHermite 3) v C) (-(v 0)) ∧
      v 0 ≠ -(v 0) ∧
      {w : EuclideanSpace ℝ (Fin 2) | w ∈ Submodule.span ℝ (Set.range v) ∧
        IsSphericalFixedPoint (dualSphereLoss (normHermite 3) (normHermite 3) v C) w} =
          {v 0, -(v 0)} ∧
      {w : EuclideanSpace ℝ (Fin 2) | w ∈ Submodule.span ℝ (Set.range v) ∧
        IsSphericalFixedPoint (dualSphereLoss (normHermite 3) (normHermite 3) v C) w}.ncard = 2 ∧
      {w : EuclideanSpace ℝ (Fin 2) | ‖w‖ = 1 ∧ ∃ lam : ℝ, 0 < lam ∧
        ∑ j : Fin 1, ⟪v j, w⟫_ℝ ^ (3 - 1) • v j = lam • w}.ncard = 1 ∧
      (2 : ℕ) ≠ 2 ^ 1 - 1 := by
  let v : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.basisFun (Fin 2) ℝ 0
  have hv : Orthonormal ℝ v := singleBasis_orthonormal 2 0
  have hc : corrCoeff (normHermite 3) (normHermite 3) 3 ≠ 0 := by simp [corrCoeff_apply]
  have hmain := fixed_points_odd_count_sphere_vs_projective (hk := le_rfl) (hp := le_rfl)
    (hodd := ⟨1, rfl⟩) hc hv C
  have hfp_pos : IsSphericalFixedPoint (dualSphereLoss (normHermite 3) (normHermite 3) v C)
      (v 0) := by
    rw [prop_fixed_points (by omega) hc v C (v 0)]
    exact ⟨hv.1 0, 1, by rw [Fin.sum_univ_one, real_inner_self_eq_norm_sq, hv.1 0]; simp⟩
  have hmem_pos : v 0 ∈ Submodule.span ℝ (Set.range v) := Submodule.subset_span ⟨0, rfl⟩
  have hfp_neg := (hmain.2.2.2.2 (v 0) hmem_pos hfp_pos).2.1
  have hne : v 0 ≠ -(v 0) := (hmain.2.2.2.2 (v 0) hmem_pos hfp_pos).2.2.symm
  have hset : {w : EuclideanSpace ℝ (Fin 2) | w ∈ Submodule.span ℝ (Set.range v) ∧
      IsSphericalFixedPoint (dualSphereLoss (normHermite 3) (normHermite 3) v C) w} =
        {v 0, -(v 0)} := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hw_span, hfp⟩ ↦ ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hw_span
      have hnorm : ‖∑ i : Fin 1, a i • v i‖ = 1 := (isSphericalFixedPoint_iff.mp hfp).1
      rw [Fin.sum_univ_one] at hnorm ⊢
      rw [norm_smul, Real.norm_eq_abs, hv.1 0, mul_one] at hnorm
      rcases (abs_eq zero_le_one).mp hnorm with h1 | hm1 <;> [left; right] <;> simp [*]
    · rintro (rfl | rfl)
      · exact ⟨hmem_pos, hfp_pos⟩
      · exact ⟨Submodule.neg_mem _ hmem_pos, hfp_neg⟩
  exact ⟨v, rfl, hv, hfp_pos, hfp_neg, hne, hset, by simpa using hmain.1,
    by simpa using hmain.2.1, by norm_num⟩

end Erratum2

/-! ### Erratum 3: Even-$\sigma^*$ Directional Convergence Missing $|u_1(0)| > 0$ -/

section Erratum3

/-- Counterexample at $\ell = k = 1$, $d = 2$, $p^* = 4$ ($\sigma = \sigma^* = h_4$), $v_0 = e_0$,
and $w_0 = e_1 \perp v_0$: the magnitude ordering $|u_1(0)| = \dots = |u_\ell(0)| >
\max_{j \in \emptyset} |u_j(0)|$ holds vacuously, yet the constant trajectory $w(t) = w_0$
satisfies both `IsSphericalGradientFlow` and `IsProjectedCorrODE` with $u(t) = 0 \not\to \pm 1$
and $w(t) \to w_0 \neq 0, \pm v_0$. Hence part (ii) requires $|u_1(0)| > 0$. -/
theorem prop_dir_converge_even_zero_init_counterexample (C : ℝ) :
    ∃ (v : Fin 1 → EuclideanSpace ℝ (Fin 2)) (w₀ : EuclideanSpace ℝ (Fin 2))
      (w : ℝ → EuclideanSpace ℝ (Fin 2)),
      Orthonormal ℝ v ∧ Matrix.gram ℝ v = 1 ∧ ‖w₀‖ = 1 ∧ (∀ t ≥ (0 : ℝ), ‖w t‖ = 1) ∧
      projVec v w₀ = 0 ∧ Function.Even (normHermite 4) ∧
      HasInformationExponent (normHermite 4) 4 ∧
      AssumpHermiteCoeff (normHermite 4) (normHermite 4) 4 ∧
      AssumpPosInitCoeff (normHermite 4) (normHermite 4) 4 ∧
      AssumpSeriesConvergence (normHermite 4) (normHermite 4) 4 2 ∧
      (∀ j : Fin 1, j.val < 1 → |projVec v w₀ j| = |projVec v w₀ ⟨0, by omega⟩|) ∧
      (∀ j : Fin 1, 1 ≤ j.val → |projVec v w₀ j| < |projVec v w₀ ⟨0, by omega⟩|) ∧
      IsSphericalGradientFlow (dualSphereLoss (normHermite 4) (normHermite 4) v C) w₀ w ∧
      IsProjectedCorrODE 1 (corrCoeff (normHermite 4) (normHermite 4)) 4 (projVec v w₀)
        (fun t ↦ projVec v (w t)) ∧
      Tendsto (fun t ↦ projVec v (w t) 0) atTop (𝓝 0) ∧ ((0 : ℝ) ≠ 1 ∧ (0 : ℝ) ≠ -1) ∧
      (∀ ξ : ℝ, ξ = 1 ∨ ξ = -1 →
        ¬ Tendsto (fun t ↦ projVec v (w t) 0) atTop (𝓝 (ξ / Real.sqrt (1 : ℕ)))) ∧
      Tendsto w atTop (𝓝 w₀) ∧
      ¬ Tendsto w atTop (𝓝 ((Real.sqrt (1 : ℕ))⁻¹ •
        ∑ j ∈ Finset.univ.filter (·.val < 1), Real.sign ⟪v j, w₀⟫_ℝ • v j)) ∧
      (∀ ξ : ℝ, ξ = 1 ∨ ξ = -1 →
        ¬ Tendsto w atTop (𝓝 ((Real.sqrt (1 : ℕ))⁻¹ • (ξ • v 0)))) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let v : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ b 0
  let w₀ : EuclideanSpace ℝ (Fin 2) := b 1
  let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ w₀
  have hv : Orthonormal ℝ v := singleBasis_orthonormal 2 0
  have hw₀ : ‖w₀‖ = 1 := b.orthonormal.1 1
  have hinner0 : ⟪v 0, w₀⟫_ℝ = 0 := b.orthonormal.2 (by decide)
  have hproj0 : projVec v w₀ = 0 := by ext j; fin_cases j; simp [projVec_apply, hinner0]
  have heven : Function.Even (normHermite 4) := fun x ↦ by rw [normHermite_neg]; norm_num
  have hflow : IsSphericalGradientFlow (dualSphereLoss (normHermite 4) (normHermite 4) v C)
      w₀ w := by
    refine ⟨rfl, fun t _ ↦ ?_⟩
    have hgrad : gradient (dualSphereLoss (normHermite 4) (normHermite 4) v C) (w t) = 0 := by
      rw [gradient_dualSphereLoss_normHermite, Fin.sum_univ_one]; simp [w, hinner0]
    rw [hgrad, sphereProj_apply, inner_zero_right, zero_smul, sub_zero, neg_zero]
    exact hasDerivWithinAt_const t (Set.Ici 0) w₀
  have hode : IsProjectedCorrODE 1 (corrCoeff (normHermite 4) (normHermite 4)) 4 (projVec v w₀)
      (fun t ↦ projVec v (w t)) := by
    refine ⟨rfl, fun t _ ↦ ?_⟩
    have hforce : corrForce 1 (corrCoeff (normHermite 4) (normHermite 4)) 4 (projVec v (w t)) =
        0 := by
      ext j; fin_cases j; rw [corrForce_orth_apply]
      have hcoord0 : projVec v (w t) 0 = 0 := by simp [w, projVec_apply, hinner0]
      simp only [Fin.sum_univ_one, Fin.zero_eta, hcoord0, zero_mul, sub_zero]
      rw [show (fun r : ℕ ↦ corrCoeff (normHermite 4) (normHermite 4) (r + 4) *
          ((r + 4 : ℕ) : ℝ) * (0 : ℝ) ^ (r + 4 - 1)) = fun _ ↦ 0 from
          funext fun _ ↦ by rw [zero_pow (by omega), mul_zero], tsum_zero]; rfl
    rw [hforce, show (fun s ↦ projVec v (w s)) = fun _ ↦ projVec v w₀ by ext s j; simp [w]]
    exact hasDerivWithinAt_const t (Set.Ici 0) (projVec v w₀)
  have ht0 : Tendsto (fun t ↦ projVec v (w t) 0) atTop (𝓝 0) := by
    rw [show (fun t ↦ projVec v (w t) 0) = fun _ ↦ 0 from funext fun _ ↦ by
      simp [w, projVec_apply, hinner0]]
    exact tendsto_const_nhds
  refine ⟨v, w₀, w, hv, Matrix.gram_eq_one_iff_orthonormal.mpr hv, hw₀, fun _ _ ↦ hw₀, hproj0,
    heven, hasInformationExponent_normHermite (by omega), ?_, ?_,
    assumpSeriesConvergence_normHermite 4 2, fun j _ ↦ by fin_cases j; rfl,
    fun j hj ↦ absurd j.isLt (Nat.not_lt.mpr hj), hflow, hode, ht0, ⟨by norm_num, by norm_num⟩,
    ?_, tendsto_const_nhds, ?_, ?_⟩
  · intro p _; rw [corrCoeff_normHermite_self]; split_ifs <;> norm_num
  · simp [assumpPosInitCoeff_iff, corrCoeff_apply]
  · intro ξ hξ htend
    have hlim : (0 : ℝ) = ξ / Real.sqrt (1 : ℕ) := tendsto_nhds_unique ht0 htend
    simp only [Nat.cast_one, Real.sqrt_one, div_one] at hlim
    rcases hξ with rfl | rfl <;> norm_num at hlim
  · intro htend
    have hsum0 : (Real.sqrt (1 : ℕ))⁻¹ •
        ∑ j ∈ Finset.univ.filter (·.val < 1), Real.sign ⟪v j, w₀⟫_ℝ • v j = 0 :=
      smul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ by fin_cases j; simp [hinner0])
    rw [hsum0] at htend
    rw [tendsto_nhds_unique tendsto_const_nhds htend, norm_zero] at hw₀; norm_num at hw₀
  · intro ξ hξ htend
    have hin := congrArg (fun x ↦ ⟪v 0, x⟫_ℝ) (tendsto_nhds_unique tendsto_const_nhds htend)
    simp only [Nat.cast_one, Real.sqrt_one, inv_one, one_smul, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hv.1 0, one_pow, mul_one, hinner0] at hin
    rcases hξ with rfl | rfl <;> norm_num at hin

end Erratum3

/-! ### Erratum 4: Constant $L_\beta(\bar{w})$ at $k = 1$ (Missing $k \ge 2$) -/

section Erratum4

/-- General $k = 1$ constancy of `equiangularAvgLoss`: for any Hermite series coefficients `c`,
information exponent `p_star`, and baseline `C`, $\beta \mapsto L_\beta(\bar{w})$ is constant in
$\beta$, has zero derivative everywhere, and satisfies $L_0(\bar{w}) = L_1(\bar{w})$. -/
theorem avgVec_loss_k1_constant (c : ℕ → ℝ) (p_star : ℕ) (C : ℝ) :
    (∀ β : ℝ, equiangularAvgLoss c p_star 1 C β = C - ∑' r : ℕ, c (r + p_star)) ∧
    (∀ β : ℝ, HasDerivAt (equiangularAvgLoss c p_star 1 C) 0 β) ∧
    (∀ β : ℝ, deriv (equiangularAvgLoss c p_star 1 C) β = 0) ∧
    (∀ β : ℝ, ¬ deriv (equiangularAvgLoss c p_star 1 C) β < 0) ∧
    equiangularAvgLoss c p_star 1 C 0 = equiangularAvgLoss c p_star 1 C 1 ∧
    ¬ equiangularAvgLoss c p_star 1 C 1 < equiangularAvgLoss c p_star 1 C 0 := by
  have hfun : equiangularAvgLoss c p_star 1 C = fun _ ↦ C - ∑' r : ℕ, c (r + p_star) := by
    ext β; rw [equiangularAvgLoss_apply]; simp
  have hval : ∀ β : ℝ, equiangularAvgLoss c p_star 1 C β = C - ∑' r : ℕ, c (r + p_star) :=
    fun β ↦ congrFun hfun β
  have hhd : ∀ β : ℝ, HasDerivAt (equiangularAvgLoss c p_star 1 C) 0 β := fun β ↦ by
    rw [hfun]; exact hasDerivAt_const β _
  have hd : ∀ β : ℝ, deriv (equiangularAvgLoss c p_star 1 C) β = 0 := fun β ↦ (hhd β).deriv
  have heq : equiangularAvgLoss c p_star 1 C 0 = equiangularAvgLoss c p_star 1 C 1 := by
    rw [hval 0, hval 1]
  exact ⟨hval, hhd, hd, fun β hlt ↦ by linarith [hd β], heq, by linarith⟩

/-- Concrete $k = 1, d = 2, p^* = 3$ witness with $\sigma = \sigma^* = h_3$ and $v_0 = e_0 \in
\mathbb{R}^2$ satisfying every standing assumption and `IsEquiangularFrame v β` for all
$\beta \in [0, 1]$, where $L_\beta(\bar{w}) = C - 1$ is identically constant in $\beta$, with
$\frac{d}{d\beta} L_\beta(\bar{w}) = 0$ and $L_0(\bar{w}) = L_1(\bar{w})$. -/
theorem avgVec_loss_k1_constant_counterexample (C : ℝ) :
    ∃ v : Fin 1 → EuclideanSpace ℝ (Fin 2),
      v 0 = EuclideanSpace.basisFun (Fin 2) ℝ 0 ∧
      AssumpInfExp (normHermite 3) (normHermite 3) 3 ∧
      AssumpPosInitCoeff (normHermite 3) (normHermite 3) 3 ∧
      AssumpHermiteCoeff (normHermite 3) (normHermite 3) 3 ∧
      (∀ lam_max : ℝ, AssumpSeriesConvergence (normHermite 3) (normHermite 3) 3 lam_max) ∧
      AssumpIndexVectors v ∧ (∀ β ∈ Set.Icc (0 : ℝ) 1, IsEquiangularFrame v β) ∧
      (∀ β ∈ Set.Icc (0 : ℝ) 1,
        dualSphereLoss (normHermite 3) (normHermite 3) v C (avgVec v) =
          equiangularAvgLoss (corrCoeff (normHermite 3) (normHermite 3)) 3 1 C β) ∧
      (∀ β : ℝ, equiangularAvgLoss (corrCoeff (normHermite 3) (normHermite 3)) 3 1 C β = C - 1) ∧
      (∀ β : ℝ,
        HasDerivAt (equiangularAvgLoss (corrCoeff (normHermite 3) (normHermite 3)) 3 1 C) 0 β ∧
        deriv (equiangularAvgLoss (corrCoeff (normHermite 3) (normHermite 3)) 3 1 C) β = 0 ∧
        ¬ deriv (equiangularAvgLoss (corrCoeff (normHermite 3) (normHermite 3)) 3 1 C) β < 0) ∧
      equiangularAvgLoss (corrCoeff (normHermite 3) (normHermite 3)) 3 1 C 0 =
        equiangularAvgLoss (corrCoeff (normHermite 3) (normHermite 3)) 3 1 C 1 ∧
      ¬ equiangularAvgLoss (corrCoeff (normHermite 3) (normHermite 3)) 3 1 C 1 <
          equiangularAvgLoss (corrCoeff (normHermite 3) (normHermite 3)) 3 1 C 0 := by
  let v : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ EuclideanSpace.basisFun (Fin 2) ℝ 0
  have hv : Orthonormal ℝ v := singleBasis_orthonormal 2 0
  have hgen := avgVec_loss_k1_constant (corrCoeff (normHermite 3) (normHermite 3)) 3 C
  have htsum : ∑' r : ℕ, corrCoeff (normHermite 3) (normHermite 3) (r + 3) = 1 := by
    rw [tsum_eq_single 0]
    · simp [corrCoeff_apply]
    · intro r hr; simp [corrCoeff_apply, hr]
  refine ⟨v, rfl, ⟨hasInformationExponent_normHermite (by omega), Or.inl (by omega)⟩, ?_, ?_,
    fun lam_max ↦ assumpSeriesConvergence_normHermite 3 lam_max, ?_,
    fun β hβ ↦ singleBasis_isEquiangularFrame 2 0 hβ.1 hβ.2, ?_, ?_,
    fun β ↦ ⟨hgen.2.1 β, hgen.2.2.1 β, hgen.2.2.2.1 β⟩, hgen.2.2.2.2.1, hgen.2.2.2.2.2⟩
  · simp [assumpPosInitCoeff_iff, corrCoeff_apply]
  · intro p _; rw [corrCoeff_normHermite_self]; split_ifs <;> norm_num
  · intro i j; fin_cases i; fin_cases j; simp [hv.1 0]
  · intro β hβ
    refine loss_avgVec_equiangular (hk := le_rfl) (hasInformationExponent_normHermite (by omega))
      (by simp) (singleBasis_isEquiangularFrame 2 0 hβ.1 hβ.2) C ?_
    exact summable_of_ne_finset_zero (s := {3}) fun _ hp ↦ by
      simp [corrCoeff_apply, Finset.notMem_singleton.mp hp, Ne.symm]
  · intro β; rw [hgen.1 β, htsum]

end Erratum4

/-! ### Erratum 6: `IsCollected` Alone Fails Without Orthant/Sign Conditions (`sec:gflow-mild-OP`)
-/

section Erratum6

/-- Counterexample in an odd-$p^*$ model ($k = 2, d = 2, p^* = 3, \sigma = \sigma^* = h_3$): with
orthonormal basis $v_0 = e_0, v_1 = e_1$ and initial unit vector $w_0 = -v_0$, `IsCollected v 1 w₀`
holds ($-1 < 0$), yet the constant trajectory $w(t) = w_0$ is a spherical gradient flow fixed point
that never converges to $v_1$. -/
theorem isCollected_odd_counterexample (C : ℝ) :
    ∃ (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) (w₀ : EuclideanSpace ℝ (Fin 2))
      (w : ℝ → EuclideanSpace ℝ (Fin 2)),
      Orthonormal ℝ v ∧ Matrix.gram ℝ v = 1 ∧ ‖w₀‖ = 1 ∧ (∀ t : ℝ, ‖w t‖ = 1) ∧
      IsCollected v 1 w₀ ∧
      HasInformationExponent (normHermite 3) 3 ∧
      0 < corrCoeff (normHermite 3) (normHermite 3) 3 ∧
      IsSphericalGradientFlow (dualSphereLoss (normHermite 3) (normHermite 3) v C) w₀ w ∧
      Tendsto w atTop (𝓝 w₀) ∧
      ¬ Tendsto w atTop (𝓝 (v 1)) ∧
      w₀ ≠ v 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ b i
  let w₀ : EuclideanSpace ℝ (Fin 2) := -(v 0)
  let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ w₀
  have hv : Orthonormal ℝ v := b.orthonormal
  have hw₀_norm : ‖w₀‖ = 1 := by simp [w₀, hv.1 0]
  have hinner0 : ⟪v 0, w₀⟫_ℝ = -1 := by
    simp [w₀, hv.1 0]
  have hinner1 : ⟪v 1, w₀⟫_ℝ = 0 := by
    simp [w₀, hv.2 (by decide : (1 : Fin 2) ≠ 0)]
  have hcoll : IsCollected v 1 w₀ := by
    rw [isCollected_iff]
    intro j' hj'
    fin_cases j'
    · change ⟪v 0, w₀⟫_ℝ < ⟪v 1, w₀⟫_ℝ; linarith
    · exact absurd rfl hj'
  have hflow : IsSphericalGradientFlow (dualSphereLoss (normHermite 3) (normHermite 3) v C)
      w₀ w := by
    refine ⟨rfl, fun t _ ↦ ?_⟩
    have hgrad : gradient (dualSphereLoss (normHermite 3) (normHermite 3) v C) (w t) =
        (3 : ℝ) • w₀ := by
      rw [gradient_dualSphereLoss_normHermite, Fin.sum_univ_two, corrCoeff_normHermite_self]
      dsimp only [w]
      rw [show (if (3 : ℕ) = 3 then (1 : ℝ) else 0) = 1 from rfl, one_mul, hinner0, hinner1]
      simp only [show (3 : ℕ) - 1 = 2 by rfl, Nat.cast_ofNat]
      module
    rw [hgrad, sphereProj_apply, real_inner_smul_right, real_inner_self_eq_norm_sq, hw₀_norm,
      one_pow, mul_one, sub_self, neg_zero]
    exact hasDerivWithinAt_const t (Set.Ici 0) w₀
  have hne : w₀ ≠ v 1 := fun h ↦ by
    have hin := congrArg (fun x ↦ ⟪v 0, x⟫_ℝ) h
    rw [hinner0, hv.2 (by decide : (0 : Fin 2) ≠ 1)] at hin
    norm_num at hin
  have hnot : ¬ Tendsto w atTop (𝓝 (v 1)) := fun ht ↦
    hne (tendsto_nhds_unique tendsto_const_nhds ht)
  exact ⟨v, w₀, w, hv, Matrix.gram_eq_one_iff_orthonormal.mpr hv, hw₀_norm, fun _ ↦ hw₀_norm,
    hcoll, hasInformationExponent_normHermite (by omega), by simp [corrCoeff_apply], hflow,
    tendsto_const_nhds, hnot, hne⟩

/-- Counterexample in an even-$p^*$ model ($k = 2, d = 2, p^* = 4, \sigma = \sigma^* = h_4$),
even with positive leading inner product: with $v_0 = e_0, v_1 = e_1$ and
$w_0 = \frac{1}{\sqrt{5}} v_0 - \frac{2}{\sqrt{5}} v_1$, both `IsCollected v 0 w₀` and
$0 < \langle v_0, w_0 \rangle$ hold, yet the spherical gradient flow
$w(t) = \sin\varphi(t)\,v_0 - \cos\varphi(t)\,v_1$ with
$\varphi(t) = \frac{1}{2}\arctan(\frac{4}{3} e^{-4t})$ converges to $-v_1 \neq v_0$. -/
theorem isCollected_even_pos_inner_counterexample (C : ℝ) :
    ∃ (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) (w₀ : EuclideanSpace ℝ (Fin 2))
      (w : ℝ → EuclideanSpace ℝ (Fin 2)),
      Orthonormal ℝ v ∧ Matrix.gram ℝ v = 1 ∧ ‖w₀‖ = 1 ∧ (∀ t : ℝ, ‖w t‖ = 1) ∧
      IsCollected v 0 w₀ ∧ 0 < ⟪v 0, w₀⟫_ℝ ∧
      Function.Even (normHermite 4) ∧
      HasInformationExponent (normHermite 4) 4 ∧
      0 < corrCoeff (normHermite 4) (normHermite 4) 4 ∧
      IsSphericalGradientFlow (dualSphereLoss (normHermite 4) (normHermite 4) v C) w₀ w ∧
      Tendsto w atTop (𝓝 (-(v 1))) ∧
      ¬ Tendsto w atTop (𝓝 (v 0)) := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ b i
  let φ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.arctan ((4 / 3 : ℝ) * Real.exp (-4 * t))
  let w : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ Real.sin (φ t) • v 0 - Real.cos (φ t) • v 1
  let w₀ : EuclideanSpace ℝ (Fin 2) := (1 / Real.sqrt 5) • v 0 - (2 / Real.sqrt 5) • v 1
  have hv : Orthonormal ℝ v := b.orthonormal
  have hw0_eq : w 0 = w₀ := by
    let θ₀ := φ 0
    have hθ0_eq : θ₀ = (1 / 2 : ℝ) * Real.arctan (4 / 3) := by simp [θ₀, φ]
    have h2θ : 2 * θ₀ = Real.arctan (4 / 3) := by rw [hθ0_eq]; ring
    have harc_pos : 0 < Real.arctan (4 / 3) := Real.arctan_pos.mpr (by norm_num)
    have harc_lt : Real.arctan (4 / 3) < Real.pi / 2 := Real.arctan_lt_pi_div_two (4 / 3)
    have hθ_pos : 0 < θ₀ := by rw [hθ0_eq]; exact mul_pos (by norm_num) harc_pos
    have hθ_lt : θ₀ < Real.pi / 4 := by rw [hθ0_eq]; linarith
    have hcos_pos : 0 < Real.cos θ₀ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hsin_pos : 0 < Real.sin θ₀ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
    have hcos2 : Real.cos (2 * θ₀) = 3 / 5 := by
      rw [h2θ, Real.cos_arctan, show (1 : ℝ) + (4 / 3 : ℝ) ^ 2 = (5 / 3 : ℝ) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      norm_num
    have hcos_sq : Real.cos θ₀ ^ 2 = (2 / Real.sqrt 5) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith [Real.cos_two_mul θ₀]
    have hcos_eq : Real.cos θ₀ = 2 / Real.sqrt 5 :=
      (sq_eq_sq₀ hcos_pos.le (by positivity)).mp hcos_sq
    have hsin_sq : Real.sin θ₀ ^ 2 = (1 / Real.sqrt 5) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      have hsc := Real.sin_sq_add_cos_sq θ₀
      rw [hcos_sq, div_pow, Real.sq_sqrt (by norm_num)] at hsc
      linarith
    have hsin_eq : Real.sin θ₀ = 1 / Real.sqrt 5 :=
      (sq_eq_sq₀ hsin_pos.le (by positivity)).mp hsin_sq
    simp only [w, w₀]; rw [show φ 0 = θ₀ from rfl, hsin_eq, hcos_eq]
  have hw_norm : ∀ t : ℝ, ‖w t‖ = 1 := fun t ↦ by
    have hsq : ‖w t‖ ^ 2 = 1 := by
      rw [show w t = Real.sin (φ t) • v 0 + (-Real.cos (φ t)) • v 1 by
          simp only [w, neg_smul, sub_eq_add_neg],
        norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        real_inner_smul_left, real_inner_smul_right, hv.1 0, hv.1 1,
        hv.2 (by decide : (0 : Fin 2) ≠ 1)]
      simp only [mul_one, mul_zero, add_zero, sq_abs, neg_sq]
      exact Real.sin_sq_add_cos_sq (φ t)
    nlinarith [norm_nonneg (w t)]
  have hw₀_norm : ‖w₀‖ = 1 := hw0_eq ▸ hw_norm 0
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hinner0 : ⟪v 0, w₀⟫_ℝ = 1 / Real.sqrt 5 := by
    simp [w₀, inner_sub_right, real_inner_smul_right, hv.1 0, hv.2 (by decide : (0 : Fin 2) ≠ 1)]
  have hinner1 : ⟪v 1, w₀⟫_ℝ = -(2 / Real.sqrt 5) := by
    simp [w₀, inner_sub_right, real_inner_smul_right, hv.1 1, hv.2 (by decide : (1 : Fin 2) ≠ 0)]
  have hw₀_pos : 0 < ⟪v 0, w₀⟫_ℝ := by rw [hinner0]; positivity
  have hcoll : IsCollected v 0 w₀ := by
    rw [isCollected_iff]
    intro j' hj'
    fin_cases j'
    · exact absurd rfl hj'
    · change ⟪v 1, w₀⟫_ℝ < ⟪v 0, w₀⟫_ℝ; rw [hinner0, hinner1]
      have : (0 : ℝ) < 1 / Real.sqrt 5 + 2 / Real.sqrt 5 := by positivity
      linarith
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (-Real.sin (4 * φ t)) t := fun t ↦ by
    let y : ℝ := (4 / 3 : ℝ) * Real.exp (-4 * t)
    have hy_deriv : HasDerivAt (fun s ↦ (4 / 3 : ℝ) * Real.exp (-4 * s)) (-4 * y) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (-4 : ℝ) * s) (-4) t := by
        simpa using (hasDerivAt_id t).const_mul (-4 : ℝ)
      exact ((Real.hasDerivAt_exp (-4 * t)).comp t hlin).const_mul (4 / 3 : ℝ) |>.congr_deriv
        (by dsimp only [y]; ring)
    refine (hy_deriv.arctan.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    have h2φ : 2 * φ t = Real.arctan y := by dsimp only [φ, y]; ring
    have hpos1 : 0 < 1 + y ^ 2 := by positivity
    rw [show 4 * φ t = 2 * (2 * φ t) by ring, Real.sin_two_mul, h2φ, Real.sin_arctan,
      Real.cos_arctan]
    calc (1 / 2 : ℝ) * (1 / (1 + y ^ 2) * (-4 * y))
        = -(2 * y / (1 + y ^ 2)) := by ring
      _ = -(2 * (y / Real.sqrt (1 + y ^ 2)) * (1 / Real.sqrt (1 + y ^ 2))) := by
          rw [mul_assoc 2, div_mul_div_comm, mul_one, Real.mul_self_sqrt hpos1.le]; ring
  have hflow : IsSphericalGradientFlow (dualSphereLoss (normHermite 4) (normHermite 4) v C)
      w₀ w := by
    refine ⟨hw0_eq, fun t _ ↦ ?_⟩
    have hw_deriv : HasDerivAt w
        ((-Real.sin (4 * φ t)) • (Real.cos (φ t) • v 0 + Real.sin (φ t) • v 1)) t := by
      refine ((hφ_deriv t).sin.smul_const (v 0) |>.sub
        ((hφ_deriv t).cos.smul_const (v 1))).congr_deriv ?_
      module
    have hgrad : gradient (dualSphereLoss (normHermite 4) (normHermite 4) v C) (w t) =
        (-4 * Real.sin (φ t) ^ 3) • v 0 + (4 * Real.cos (φ t) ^ 3) • v 1 := by
      rw [gradient_dualSphereLoss_normHermite, Fin.sum_univ_two, corrCoeff_normHermite_self,
        show (if (4 : ℕ) = 4 then (1 : ℝ) else 0) = 1 from rfl, one_mul]
      have hv0w : ⟪v 0, w t⟫_ℝ = Real.sin (φ t) := by
        simp [w, inner_sub_right, real_inner_smul_right, hv.1 0, hv.2 (by decide : (0 : Fin 2) ≠ 1)]
      have hv1w : ⟪v 1, w t⟫_ℝ = -Real.cos (φ t) := by
        simp [w, inner_sub_right, real_inner_smul_right, hv.1 1, hv.2 (by decide : (1 : Fin 2) ≠ 0)]
      rw [hv0w, hv1w, smul_add, smul_smul, smul_smul, show (4 : ℕ) - 1 = 3 by rfl]
      rw [Nat.cast_ofNat, show -4 * (-Real.cos (φ t)) ^ 3 = 4 * Real.cos (φ t) ^ 3 by ring]
    have hinner_wg :
        ⟪w t, gradient (dualSphereLoss (normHermite 4) (normHermite 4) v C) (w t)⟫_ℝ =
          -4 * Real.sin (φ t) ^ 4 - 4 * Real.cos (φ t) ^ 4 := by
      rw [hgrad]; dsimp only [w]
      simp only [inner_sub_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hv.1 0, hv.1 1, hv.2 (by decide : (0 : Fin 2) ≠ 1),
        hv.2 (by decide : (1 : Fin 2) ≠ 0)]
      ring
    have hrhs :
        -sphereProj (w t) (gradient (dualSphereLoss (normHermite 4) (normHermite 4) v C) (w t)) =
          (-Real.sin (4 * φ t)) • (Real.cos (φ t) • v 0 + Real.sin (φ t) • v 1) := by
      rw [sphereProj_apply, hinner_wg, hgrad]
      set s := Real.sin (φ t)
      set c := Real.cos (φ t)
      have hsc : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq (φ t)
      have hsin4 : Real.sin (4 * φ t) = 2 * (2 * s * c) * (2 * c ^ 2 - 1) := by
        rw [show 4 * φ t = 2 * (2 * φ t) by ring, Real.sin_two_mul, Real.sin_two_mul,
          Real.cos_two_mul]
      have hc0 : -(-4 * s ^ 3) + (-4 * s ^ 4 - 4 * c ^ 4) * s = -Real.sin (4 * φ t) * c := by
        rw [hsin4]; linear_combination (-4 * s * (s ^ 2 - c ^ 2)) * hsc
      have hc1 : -(4 * c ^ 3) - (-4 * s ^ 4 - 4 * c ^ 4) * c = -Real.sin (4 * φ t) * s := by
        rw [hsin4]; linear_combination (4 * c * (c ^ 2 + s ^ 2)) * hsc
      calc -((-4 * s ^ 3) • v 0 + (4 * c ^ 3) • v 1 - (-4 * s ^ 4 - 4 * c ^ 4) • w t)
          = (-(-4 * s ^ 3) + (-4 * s ^ 4 - 4 * c ^ 4) * s) • v 0 +
            (-(4 * c ^ 3) - (-4 * s ^ 4 - 4 * c ^ 4) * c) • v 1 := by dsimp only [w]; module
        _ = (-Real.sin (4 * φ t) * c) • v 0 + (-Real.sin (4 * φ t) * s) • v 1 := by rw [hc0, hc1]
        _ = (-Real.sin (4 * φ t)) • (c • v 0 + s • v 1) := by module
    rw [hrhs]
    exact hw_deriv.hasDerivWithinAt
  have hlim_neg_v1 : Tendsto w atTop (𝓝 (-(v 1))) := by
    have hlin_bot : Tendsto (fun t : ℝ ↦ (-4 : ℝ) * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (by norm_num)
    have hexp_lim : Tendsto (fun t : ℝ ↦ (4 / 3 : ℝ) * Real.exp (-4 * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp hlin_bot).const_mul (4 / 3 : ℝ)
    have hφ_lim : Tendsto φ atTop (𝓝 0) := by
      simpa [φ] using (Real.continuous_arctan.continuousAt.tendsto.comp hexp_lim).const_mul
        (1 / 2 : ℝ)
    have hsin_lim : Tendsto (fun t ↦ Real.sin (φ t)) atTop (𝓝 0) :=
      (Real.sin_zero ▸ Real.continuous_sin.continuousAt.tendsto).comp hφ_lim
    have hcos_lim : Tendsto (fun t ↦ Real.cos (φ t)) atTop (𝓝 1) :=
      (Real.cos_zero ▸ Real.continuous_cos.continuousAt.tendsto).comp hφ_lim
    simpa [w] using (hsin_lim.smul_const (v 0)).sub (hcos_lim.smul_const (v 1))
  have hne : -(v 1) ≠ v 0 := fun h ↦ by
    have hin := congrArg (fun x ↦ ⟪v 0, x⟫_ℝ) h
    rw [inner_neg_right, hv.2 (by decide : (0 : Fin 2) ≠ 1), real_inner_self_eq_norm_sq, hv.1 0]
      at hin
    norm_num at hin
  have hnot_v0 : ¬ Tendsto w atTop (𝓝 (v 0)) := fun ht ↦
    hne (tendsto_nhds_unique hlim_neg_v1 ht)
  exact ⟨v, w₀, w, hv, Matrix.gram_eq_one_iff_orthonormal.mpr hv, hw₀_norm, hw_norm, hcoll,
    hw₀_pos, fun x ↦ by rw [normHermite_neg]; norm_num,
    hasInformationExponent_normHermite (by omega), by simp [corrCoeff_apply], hflow,
    hlim_neg_v1, hnot_v0⟩

end Erratum6

end Papers.arxiv_2411_08798
