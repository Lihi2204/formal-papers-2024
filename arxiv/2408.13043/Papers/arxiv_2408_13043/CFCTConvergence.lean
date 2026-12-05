module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Wembe, Christian Offen, Sofya
   Maslovskaya, Sina Ober-Blöbaum, Pranav Singh, "Commutator-free Cayley methods",
   arXiv:2408.13043, https://arxiv.org/abs/2408.13043, DOI:
   https://doi.org/10.1016/j.cam.2025.117184. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Papers.arxiv_2408_13043.CayleyTransform
public import Papers.arxiv_2408_13043.CayleyMagnus
public import Papers.arxiv_2408_13043.LegendreExpansion
public import Papers.arxiv_2408_13043.CommutatorFreeScheme
public import Papers.arxiv_2408_13043.Examples

/-!
# End-to-End CFCT Fourth-Order Convergence & Source-Discrepancy Witnesses (`arXiv:2408.13043`)

Connects Sections 2.1, 2.2, 2.3, 3.1, 3.2, and 4.1 of B. Wembe, C. Offen, S. Maslovskaya,
S. Ober-Blöbaum, and P. Singh, *"Commutator-free Cayley methods"* (`arXiv:2408.13043`):

- `prop_two_cmt_step_fourth_order_of_ode`: Fourth-order local truncation error
  $Y(t_n + \delta t) - Y_{n+1}^{\mathrm{[CMT]}} = O(\delta t^5)$ directly from the matrix ODE
  $\dot{Y}(t) = A(t) Y(t)$, invertibility of $Y(t_n)$, continuity of $A$, and a cubic Taylor
  expansion of $A$ around $t_n$.
- `prop_cfct_fourth_order_of_ode`: End-to-end **Proposition 3.2** (`main_arxiv.tex:710–722`):
  $Y(t_n + \delta t) - Y_{n+1}^{\mathrm{[CFCT]}} = O(\delta t^5)$ directly from the same ODE and
  regularity hypotheses (without assuming intermediate `hA1`, `hA2`, or `hCMT` bounds).
- `prop_cfct_fourth_order_drivenTwoLevel`: Non-vacuity instantiation of
  `prop_cfct_fourth_order_of_ode` on the analytical Floquet solution `drivenTwoLevelSol` of the
  Section 4.1 driven two-level quantum system.
- `remark_six_cCayley_bch_isBigO` & `remark_six_cCayley_composition`: General $(c_1, c_2)$-Cayley
  2-factor BCH quartic expansion of **Remark 6** (`main_arxiv.tex:615–634`).
- Explicit counterexample witnesses for three printed source discrepancies documented in
  `README.md#formalization-notes`: the sign typo in the recursion for $\Omega_m$
  (`main_arxiv.tex:360`), the
  $1/|c_k|^2$ scaling discrepancy in Remark 6 (`main_arxiv.tex:626–628`), and the misprint
  $\alpha_{11} \alpha_{31}^2$ in Appendix A, Eq. (6) (`main_arxiv.tex:985`).
-/

public section

namespace Papers.arxiv_2408_13043

open Matrix MeasureTheory Asymptotics Filter
open scoped Matrix ComplexOrder Matrix.Norms.Operator Topology

private noncomputable local instance instTopologicalSpaceMatrixNormedConv {m n : Type*} [Fintype m]
    [Fintype n] : TopologicalSpace (Matrix m n ℂ) :=
  Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace

private noncomputable local instance instUniformSpaceMatrixNormedConv {m n : Type*} [Fintype m]
    [Fintype n] : UniformSpace (Matrix m n ℂ) :=
  Matrix.linftyOpNormedAddCommGroup.toUniformSpace

private noncomputable local instance instENormedAddMonoidMatrixConv {m n : Type*} [Fintype m]
    [Fintype n] : ENormedAddMonoid (Matrix m n ℂ) :=
  @NormedAddGroup.toENormedAddMonoid (Matrix m n ℂ)
    Matrix.linftyOpNormedAddCommGroup.toNormedAddGroup

/-! ### Private Matrix-Calculus & Taylor Helpers -/

private theorem matrix_inv_eq_ringInverse_conv {n : Type*} [Fintype n] [DecidableEq n] :
    (Inv.inv : Matrix n n ℂ → Matrix n n ℂ) = Ring.inverse := by
  funext M
  exact nonsing_inv_eq_ringInverse M

private theorem hasDerivAt_matrix_inv_conv {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℂ} {M' : Matrix n n ℂ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hUnit : IsUnit (M t)) :
    HasDerivAt (fun s => (M s)⁻¹) (-(M t)⁻¹ * M' * (M t)⁻¹) t := by
  rcases hUnit with ⟨u, hu⟩
  have hF : HasFDerivAt (Inv.inv : Matrix n n ℂ → Matrix n n ℂ)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ) ↑u⁻¹ ↑u⁻¹) (M t) := by
    rw [matrix_inv_eq_ringInverse_conv, ← hu]
    exact hasFDerivAt_ringInverse u
  have hComp : HasDerivAt (fun s => (M s)⁻¹)
      ((-ContinuousLinearMap.mulLeftRight ℝ (Matrix n n ℂ) ↑u⁻¹ ↑u⁻¹) M') t :=
    hF.comp_hasDerivAt t hM
  have huInv : (↑u⁻¹ : Matrix n n ℂ) = (M t)⁻¹ := by rw [← hu, Matrix.coe_units_inv]
  simpa [ContinuousLinearMap.mulLeftRight_apply, huInv, Matrix.mul_assoc] using hComp

private theorem isUnit_one_add_of_norm_sub_one_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℂ} (hZ : ‖Z - 1‖ < 1) : IsUnit (1 + Z) := by
  have hlt : ‖(-(2⁻¹ : ℂ)) • (Z - 1)‖ < 1 := by
    rw [norm_smul, norm_neg, norm_inv, Complex.norm_ofNat]
    linarith
  have hu := isUnit_one_sub_of_norm_lt_one hlt
  have h2 : IsUnit ((2 : ℂ) • (1 : Matrix n n ℂ)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (Ne.isUnit (by norm_num : (2 : ℂ) ≠ 0)).map (algebraMap ℂ (Matrix n n ℂ))
  have heq : 1 + Z = ((2 : ℂ) • (1 : Matrix n n ℂ)) * (1 - (-(2⁻¹ : ℂ)) • (Z - 1)) := by
    ext i j; simp; ring
  rw [heq]
  exact h2.mul hu

private theorem cayleyTransformInv_one {n : Type*} [Fintype n] [DecidableEq n] :
    cayleyTransformInv (1 : Matrix n n ℂ) = 0 := by
  rw [cayleyTransformInv_def, sub_self, Matrix.mul_zero, smul_zero]

/-! ### End-to-End CMT and CFCT Fourth-Order Accuracy from $\dot{Y} = A Y$ -/

/-- End-to-end fourth-order local truncation error of the CMT step (Proposition 2.2 + Lemma 2.1 +
Remark 2, `main_arxiv.tex:259–305, 390–392, 494–519`) directly from the linear matrix ODE
$\dot{Y}(t) = A(t) Y(t)$: if $A$ is continuous with a cubic Taylor expansion around $t_n$ with
$O(s^4)$ remainder and $Y$ solves $\dot{Y}(t) = A(t) Y(t)$ with $Y(t_n)$ invertible, then
$Y(t_n + \delta t) - Y_{n+1}^{\mathrm{[CMT]}} = O(\delta t^5)$ as $\delta t \to 0$. -/
theorem prop_two_cmt_step_fourth_order_of_ode {n : Type*} [Fintype n] [DecidableEq n]
    {A Y : ℝ → Matrix n n ℂ} (hA : Continuous A) (t_n : ℝ)
    (hY_deriv : ∀ t : ℝ, HasDerivAt Y (A t * Y t) t) (hY₀ : IsUnit (Y t_n))
    (A₀ A₁ A₂ A₃ : Matrix n n ℂ)
    (h_taylor : (fun s : ℝ => A (t_n + s) - (A₀ + (s : ℂ) • A₁ + ((s ^ 2 / 2 : ℝ) : ℂ) • A₂ +
      ((s ^ 3 / 6 : ℝ) : ℂ) • A₃)) =O[nhds 0] fun s : ℝ => s ^ 4) :
    (fun δt : ℝ => Y (t_n + δt) - cmtStep A t_n δt (Y t_n)) =O[nhds 0]
      fun δt : ℝ => δt ^ 5 := by
  have hdetY₀ : IsUnit (Y t_n).det := (isUnit_iff_isUnit_det _).mp hY₀
  let Z : ℝ → Matrix n n ℂ := fun s => Y (t_n + s) * (Y t_n)⁻¹
  let Ω : ℝ → Matrix n n ℂ := fun s => cayleyTransformInv (Z s)
  have hZ0 : Z 0 = 1 := by
    dsimp [Z]
    rw [add_zero, Matrix.mul_nonsing_inv _ hdetY₀]
  have hΩ0 : Ω 0 = 0 := by dsimp [Ω]; rw [hZ0, cayleyTransformInv_one]
  have hY_shift : ∀ s : ℝ, HasDerivAt (fun u => Y (t_n + u)) (A (t_n + s) * Y (t_n + s)) s :=
    fun s => by
      have hlin : HasDerivAt (fun u : ℝ => t_n + u) 1 s := (hasDerivAt_id s).const_add t_n
      have h := (hY_deriv (t_n + s)).scomp s hlin
      rw [one_smul] at h
      exact h
  have hZ_deriv : ∀ s : ℝ, HasDerivAt Z (A (t_n + s) * Z s) s := fun s => by
    have h := (hY_shift s).mul_const (Y t_n)⁻¹
    simpa [Z, Matrix.mul_assoc] using h
  have hZ_cont : Continuous Z := continuous_iff_continuousAt.mpr fun s => (hZ_deriv s).continuousAt
  have hmem : {y : ℝ | y < 1} ∈ nhds (‖Z 0 - 1‖) := by
    rw [hZ0, sub_self, norm_zero]
    exact Iio_mem_nhds zero_lt_one
  have hcont_norm : ContinuousAt (fun s => ‖Z s - 1‖) 0 :=
    ((hZ_cont.sub continuous_const).norm).continuousAt
  rcases Metric.eventually_nhds_iff.mp (hcont_norm hmem) with ⟨ε, hε, hball⟩
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have h1Z : ∀ s : ℝ, |s| < ε → IsUnit (1 + Z s) := fun s hs => by
    apply isUnit_one_add_of_norm_sub_one_lt_one
    exact hball (by simpa [Real.dist_eq] using hs)
  have hCay_eq : ∀ s : ℝ, |s| < ε → cayleyTransform (Ω s) * Y t_n = Y (t_n + s) := fun s hs => by
    dsimp [Ω]
    rw [cayleyTransform_cayleyTransformInv (h1Z s hs)]
    dsimp [Z]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdetY₀, Matrix.mul_one]
  have hΩ_deriv : ∀ s : ℝ, |s| < ε → HasDerivAt Ω (cayleyOdeRhs (A (t_n + s)) (Ω s)) s := by
    intro s hs
    have hu1Z : IsUnit (1 + Z s) := h1Z s hs
    have h1pZ : HasDerivAt (fun u => (1 : Matrix n n ℂ) + Z u) (A (t_n + s) * Z s) s :=
      (hZ_deriv s).const_add 1
    have h1mZ : HasDerivAt (fun u => (1 : Matrix n n ℂ) - Z u) (-(A (t_n + s) * Z s)) s :=
      (hZ_deriv s).const_sub 1
    have hinv := hasDerivAt_matrix_inv_conv h1pZ hu1Z
    have hprod := hinv.mul h1mZ
    let Ω' : Matrix n n ℂ :=
      -(2 : ℂ) • (-(1 + Z s)⁻¹ * (A (t_n + s) * Z s) * (1 + Z s)⁻¹ * (1 - Z s) +
        (1 + Z s)⁻¹ * -(A (t_n + s) * Z s))
    have hΩ' : HasDerivAt Ω Ω' s := by
      have hfun : Ω = fun u => -(2 : ℂ) • ((1 + Z u)⁻¹ * (1 - Z u)) :=
        funext fun u => cayleyTransformInv_def (Z u)
      rw [hfun]
      exact hprod.const_smul (-(2 : ℂ))
    have hSpec : (2 : ℂ) ∉ spectrum ℂ (Ω s) := by
      have huHalf : IsUnit (1 - (2⁻¹ : ℂ) • Ω s) := isUnit_one_sub_half_cayleyTransformInv hu1Z
      have h := (notMem_spectrum_inv_iff_isUnit_one_sub (by norm_num : (2⁻¹ : ℂ) ≠ 0) (Ω s)).mpr
        huHalf
      simpa using h
    have hev : (fun u => cayleyTransform (Ω u) * Y t_n) =ᶠ[nhds s] fun u => Y (t_n + u) := by
      have hopen : Metric.ball (0 : ℝ) ε ∈ nhds s :=
        Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, Real.dist_eq] using hs)
      filter_upwards [hopen] with u hu
      exact hCay_eq u (by simpa [Metric.mem_ball, Real.dist_eq] using hu)
    have hY_cay : HasDerivAt (fun u => cayleyTransform (Ω u) * Y t_n)
        (A (t_n + s) * (cayleyTransform (Ω s) * Y t_n)) s := by
      rw [hCay_eq s hs]
      exact (hY_shift s).congr_of_eventuallyEq hev
    have hEq := (lemma_one_hasDerivAt_cayley (Ω := Ω) (A := fun u => A (t_n + u))
      (Ω' := fun _ => Ω') (Y₀ := Y t_n) (t := s) hΩ' hSpec hY₀).mp hY_cay
    rwa [hEq] at hΩ'
  have hΩ_contOn : ContinuousOn Ω (Set.Icc (-r) r) := fun s hs =>
    (hΩ_deriv s (lt_of_le_of_lt (abs_le.mpr hs) (half_lt_self hε))).continuousAt.continuousWithinAt
  have hΩ_int : ∀ δt : ℝ, |δt| ≤ r →
      Ω δt = ∫ ξ in (0 : ℝ)..δt, cayleyOdeRhs (A (t_n + ξ)) (Ω ξ) := by
    intro δt hδt
    have hsub : Set.uIcc 0 δt ⊆ Set.Icc (-r) r := fun ξ hξ => by
      rcases Set.mem_uIcc.mp hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact abs_le.mp (by rw [abs_of_nonneg h1]; exact h2.trans ((le_abs_self δt).trans hδt))
      · exact abs_le.mp (by
          rw [abs_of_nonpos h2]
          linarith [neg_le_abs δt])
    have hd : ∀ ξ ∈ Set.uIcc 0 δt, HasDerivAt Ω (cayleyOdeRhs (A (t_n + ξ)) (Ω ξ)) ξ :=
      fun ξ hξ => hΩ_deriv ξ (lt_of_le_of_lt (abs_le.mpr (hsub hξ)) (half_lt_self hε))
    have hΩ_uIcc : ContinuousOn Ω (Set.uIcc 0 δt) := hΩ_contOn.mono hsub
    have hA_uIcc : ContinuousOn (fun ξ => A (t_n + ξ)) (Set.uIcc 0 δt) :=
      (hA.comp (by fun_prop)).continuousOn
    have hRhs_cont : ContinuousOn (fun ξ => cayleyOdeRhs (A (t_n + ξ)) (Ω ξ)) (Set.uIcc 0 δt) := by
      simp_rw [cayleyOdeRhs_def, matrixCommutator_apply]
      exact (hA_uIcc.sub (((hΩ_uIcc.mul hA_uIcc).sub (hA_uIcc.mul hΩ_uIcc)).const_smul
        (2⁻¹ : ℂ))).sub (((hΩ_uIcc.mul hA_uIcc).mul hΩ_uIcc).const_smul (4⁻¹ : ℂ))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hRhs_cont.intervalIntegrable
    rw [hΩ0, sub_zero] at hftc
    exact hftc.symm
  have hgen := prop_two_cmtGenerator_approx_isBigO_local hA t_n hr hΩ_contOn hΩ_int A₀ A₁ A₂ A₃
    h_taylor
  have hΩ_at : ContinuousAt Ω 0 :=
    (hΩ_deriv 0 (by simpa using hε)).continuousAt
  have hcay := remark_two_cayley_approx_isBigO (p := 4) (Y t_n) hΩ0 hΩ_at hgen
  have hev_cmt :
      (fun δt : ℝ => Y (t_n + δt) - cmtStep A t_n δt (Y t_n)) =ᶠ[nhds 0]
      fun δt : ℝ => cayleyTransform (Ω δt) * Y t_n -
        cayleyTransform (cmtGenerator (gaussLegendreA1 A t_n δt) (gaussLegendreA2 A t_n δt)) *
          Y t_n := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with δt hδt
    rw [cmtStep_def, hCay_eq δt (by simpa [Metric.mem_ball, Real.dist_eq] using hδt)]
  exact hcay.congr' hev_cmt.symm EventuallyEq.rfl

/-- **Proposition 3.2 (end-to-end ODE-to-CFCT form)** (`main_arxiv.tex:710–722`):
if $A : \mathbb{R} \to \mathbb{C}^{n \times n}$ is continuous with a cubic Taylor expansion around
$t_n$ with $O(s^4)$ remainder, and $Y : \mathbb{R} \to \mathbb{C}^{n \times n}$ solves
$\dot{Y}(t) = A(t) Y(t)$ with $Y(t_n)$ invertible, then one step of the 3-factor Commutator-Free
Cayley Time-propagator scheme (`cfctStep`, Eqs. (23)–(24)) achieves fourth-order local accuracy:
$Y(t_n + \delta t) - \mathrm{Cay}(\alpha_{11} A_1 + \alpha_{12} A_2)\,
  \mathrm{Cay}(\alpha_{21} A_1)\,\mathrm{Cay}(\alpha_{11} A_1 - \alpha_{12} A_2) Y(t_n)
  = O(\delta t^5)$. -/
theorem prop_cfct_fourth_order_of_ode {n : Type*} [Fintype n] [DecidableEq n]
    {A Y : ℝ → Matrix n n ℂ} (hA : Continuous A) (t_n : ℝ)
    (hY_deriv : ∀ t : ℝ, HasDerivAt Y (A t * Y t) t) (hY₀ : IsUnit (Y t_n))
    (A₀ A₁ A₂ A₃ : Matrix n n ℂ)
    (h_taylor : (fun s : ℝ => A (t_n + s) - (A₀ + (s : ℂ) • A₁ + ((s ^ 2 / 2 : ℝ) : ℂ) • A₂ +
      ((s ^ 3 / 6 : ℝ) : ℂ) • A₃)) =O[nhds 0] fun s : ℝ => s ^ 4) :
    (fun δt : ℝ => Y (t_n + δt) - cfctStep A t_n δt (Y t_n)) =O[nhds 0]
      fun δt : ℝ => δt ^ 5 := by
  have hCMT := prop_two_cmt_step_fourth_order_of_ode hA t_n hY_deriv hY₀ A₀ A₁ A₂ A₃ h_taylor
  have h_taylor2 : (fun s : ℝ => A (t_n + s) - (A₀ + (s : ℂ) • A₁ + ((s ^ 2 / 2 : ℝ) : ℂ) • A₂))
      =O[nhds 0] fun s : ℝ => s ^ 3 := by
    have hA3 : (fun s : ℝ => ((s ^ 3 / 6 : ℝ) : ℂ) • A₃) =O[nhds 0] fun s : ℝ => s ^ 3 := by
      refine Asymptotics.IsBigO.of_bound ((6⁻¹ : ℝ) * ‖A₃‖) ?_
      filter_upwards with s
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 6), div_eq_inv_mul]
      exact le_of_eq (by ring)
    have h4to3 : (fun s : ℝ => A (t_n + s) - (A₀ + (s : ℂ) • A₁ + ((s ^ 2 / 2 : ℝ) : ℂ) • A₂ +
        ((s ^ 3 / 6 : ℝ) : ℂ) • A₃)) =O[nhds 0] fun s : ℝ => s ^ 3 := by
      refine h_taylor.trans (Asymptotics.IsBigO.of_bound 1 ?_)
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with s hs
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hs
      simp only [Real.norm_eq_abs, one_mul, abs_pow]
      exact pow_le_pow_of_le_one (abs_nonneg s) hs (by omega)
    have hsum := h4to3.add hA3
    refine hsum.congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
    abel_nf
  have hA1_leg := legendreMatrixCoeff_one_isBigO hA t_n
  have hA1_err := gaussLegendreA1_approx_isBigO hA t_n A₀ A₁ A₂ A₃ h_taylor
  have hA1_err1 : (fun δt : ℝ => legendreMatrixCoeff A t_n δt 1 - gaussLegendreA1 A t_n δt)
      =O[nhds 0] fun δt : ℝ => δt ^ 1 := by
    refine hA1_err.trans (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with s hs
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hs
    simp only [Real.norm_eq_abs, one_mul, abs_pow]
    exact pow_le_pow_of_le_one (abs_nonneg s) hs (by omega)
  have hA1 : (fun δt : ℝ => gaussLegendreA1 A t_n δt) =O[nhds 0] fun δt : ℝ => δt := by
    have hsub := hA1_leg.sub hA1_err1
    refine hsub.congr' (Eventually.of_forall fun s => by abel_nf)
      (Eventually.of_forall fun s => by simp)
  have hA2_leg := legendreMatrixCoeff_two_isBigO_of_taylor hA t_n A₀ A₁ A₂ h_taylor2
  have hA2_err := gaussLegendreA2_approx_isBigO hA t_n A₀ A₁ A₂ h_taylor2
  have hA2_err2 : (fun δt : ℝ => legendreMatrixCoeff A t_n δt 2 - gaussLegendreA2 A t_n δt)
      =O[nhds 0] fun δt : ℝ => δt ^ 2 := by
    refine hA2_err.trans (Asymptotics.IsBigO.of_bound 1 ?_)
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with s hs
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hs
    simp only [Real.norm_eq_abs, one_mul, abs_pow]
    exact pow_le_pow_of_le_one (abs_nonneg s) hs (by omega)
  have hA2 : (fun δt : ℝ => gaussLegendreA2 A t_n δt) =O[nhds 0] fun δt : ℝ => δt ^ 2 :=
    (hA2_leg.sub hA2_err2).congr' (Eventually.of_forall fun s => by abel_nf) EventuallyEq.rfl
  exact prop_cfct_fourth_order_isBigO A Y t_n hA1 hA2 hCMT

/-! ### Non-Vacuity Instantiation on the Driven Two-Level Quantum System (Section 4.1) -/

private lemma complex_exp_cubic_taylor_isBigO (α : ℂ) :
    (fun s : ℝ => Complex.exp (α * (s : ℂ)) -
      (1 + (s : ℂ) * α + ((s ^ 2 / 2 : ℝ) : ℂ) * α ^ 2 + ((s ^ 3 / 6 : ℝ) : ℂ) * α ^ 3))
      =O[nhds 0] fun s : ℝ => s ^ 4 := by
  let r : ℝ := 1 / (‖α‖ + 1)
  have hr : 0 < r := by positivity
  refine Asymptotics.IsBigO.of_bound (‖α‖ ^ 4 / 12) ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hr] with s hs
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hs
  have hbound_arg : ‖α * (s : ℂ)‖ / ((4 : ℕ).succ : ℝ) ≤ 1 / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hmul : ‖α‖ * |s| ≤ 1 := by
      calc ‖α‖ * |s| ≤ (‖α‖ + 1) * r := mul_le_mul (by linarith) hs (abs_nonneg s) (by positivity)
        _ = 1 := by dsimp [r]; field_simp
    norm_num; linarith
  have hcb := Complex.exp_bound' (x := α * (s : ℂ)) (n := 4) hbound_arg
  have hsum : (∑ m ∈ Finset.range 4, (α * (s : ℂ)) ^ m / (m.factorial : ℂ)) =
      1 + (s : ℂ) * α + ((s ^ 2 / 2 : ℝ) : ℂ) * α ^ 2 + ((s ^ 3 / 6 : ℝ) : ℂ) * α ^ 3 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast; ring
  rw [hsum] at hcb
  refine hcb.trans (le_of_eq ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, Real.norm_eq_abs, abs_pow]
  norm_num [Nat.factorial]; ring

/-- Non-vacuity instantiation of **Proposition 3.2** (`prop_cfct_fourth_order_of_ode`) on the
Section 4.1 driven two-level quantum system (`drivenTwoLevelGenerator`, `drivenTwoLevelSol`):
for any real parameters $\Delta, V, \omega$ with $\Lambda = \sqrt{(\Delta - \omega)^2 + V^2} \ne 0$
and any base time $t_n \in \mathbb{R}$, one CFCT step approximates the exact unitary Floquet
solution to fifth order $O(\delta t^5)$. -/
theorem prop_cfct_fourth_order_drivenTwoLevel {Δ V ω : ℝ}
    (hΛ : drivenTwoLevelRabiFreq Δ V ω ≠ 0) (t_n : ℝ) :
    (fun δt : ℝ => drivenTwoLevelSol Δ V ω (t_n + δt) -
      cfctStep (drivenTwoLevelGenerator Δ V ω) t_n δt (drivenTwoLevelSol Δ V ω t_n)) =O[nhds 0]
      fun δt : ℝ => δt ^ 5 := by
  let A := drivenTwoLevelGenerator Δ V ω
  let Y := drivenTwoLevelSol Δ V ω
  have hA_cont : Continuous A := by
    have hEq : A = fun t : ℝ =>
        (-Complex.I • !![(Δ : ℂ), 0; 0, -(Δ : ℂ)]) +
        (-Complex.I * (V : ℂ) * Complex.exp (-2 * Complex.I * (ω : ℂ) * (t : ℂ))) •
          !![(0 : ℂ), 1; 0, 0] +
        (-Complex.I * (V : ℂ) * Complex.exp (2 * Complex.I * (ω : ℂ) * (t : ℂ))) •
          !![(0 : ℂ), 0; 1, 0] := by
      funext t; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [A, drivenTwoLevelGenerator_def, drivenTwoLevelHamiltonian_def] <;> ring
    rw [hEq]
    have hc1 : Continuous (fun t : ℝ =>
        -Complex.I * (V : ℂ) * Complex.exp (-2 * Complex.I * (ω : ℂ) * (t : ℂ))) := by fun_prop
    have hc2 : Continuous (fun t : ℝ =>
        -Complex.I * (V : ℂ) * Complex.exp (2 * Complex.I * (ω : ℂ) * (t : ℂ))) := by fun_prop
    exact (continuous_const.add (hc1.smul continuous_const)).add (hc2.smul continuous_const)
  have hY_unit : IsUnit (Y t_n) :=
    ((isQuadraticLieGroupElem_iff 1 (Y t_n)).mp
      (isQuadraticLieGroupElem_drivenTwoLevelSol hΛ t_n)).1
  let eM : ℂ := Complex.exp (-2 * Complex.I * (ω : ℂ) * (t_n : ℂ))
  let eP : ℂ := Complex.exp (2 * Complex.I * (ω : ℂ) * (t_n : ℂ))
  let αM : ℂ := -2 * Complex.I * (ω : ℂ)
  let αP : ℂ := 2 * Complex.I * (ω : ℂ)
  let A₀ : Matrix (Fin 2) (Fin 2) ℂ :=
    -Complex.I • !![(Δ : ℂ), (V : ℂ) * eM; (V : ℂ) * eP, -(Δ : ℂ)]
  let A₁ : Matrix (Fin 2) (Fin 2) ℂ :=
    -Complex.I • !![0, (V : ℂ) * eM * αM; (V : ℂ) * eP * αP, 0]
  let A₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    -Complex.I • !![0, (V : ℂ) * eM * αM ^ 2; (V : ℂ) * eP * αP ^ 2, 0]
  let A₃ : Matrix (Fin 2) (Fin 2) ℂ :=
    -Complex.I • !![0, (V : ℂ) * eM * αM ^ 3; (V : ℂ) * eP * αP ^ 3, 0]
  have h_taylor : (fun s : ℝ => A (t_n + s) - (A₀ + (s : ℂ) • A₁ + ((s ^ 2 / 2 : ℝ) : ℂ) • A₂ +
      ((s ^ 3 / 6 : ℝ) : ℂ) • A₃)) =O[nhds 0] fun s : ℝ => s ^ 4 := by
    have hM := complex_exp_cubic_taylor_isBigO αM
    have hP := complex_exp_cubic_taylor_isBigO αP
    rcases hM.bound with ⟨CM, hCM⟩
    rcases hP.bound with ⟨CP, hCP⟩
    refine Asymptotics.IsBigO.of_bound (‖(V : ℂ)‖ * (‖eM‖ * max CM 0 + ‖eP‖ * max CP 0)) ?_
    filter_upwards [hCM, hCP] with s hMs hPs
    let D : Matrix (Fin 2) (Fin 2) ℂ :=
      A (t_n + s) - (A₀ + (s : ℂ) • A₁ + ((s ^ 2 / 2 : ℝ) : ℂ) • A₂ + ((s ^ 3 / 6 : ℝ) : ℂ) • A₃)
    have hD00 : D 0 0 = 0 := by
      simp [D, A, A₀, A₁, A₂, A₃, drivenTwoLevelGenerator_def, drivenTwoLevelHamiltonian_def]
    have hD11 : D 1 1 = 0 := by
      simp [D, A, A₀, A₁, A₂, A₃, drivenTwoLevelGenerator_def, drivenTwoLevelHamiltonian_def]
    have hD01 : D 0 1 = -Complex.I * (V : ℂ) * eM * (Complex.exp (αM * (s : ℂ)) -
        (1 + (s : ℂ) * αM + ((s ^ 2 / 2 : ℝ) : ℂ) * αM ^ 2 + ((s ^ 3 / 6 : ℝ) : ℂ) * αM ^ 3)) := by
      have hexp : Complex.exp (-2 * Complex.I * (ω : ℂ) * ((t_n + s : ℝ) : ℂ)) =
          eM * Complex.exp (αM * (s : ℂ)) := by
        dsimp [eM, αM]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      simp only [D, A, A₀, A₁, A₂, A₃, drivenTwoLevelGenerator_def, drivenTwoLevelHamiltonian_def,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, hexp]
      ring
    have hD10 : D 1 0 = -Complex.I * (V : ℂ) * eP * (Complex.exp (αP * (s : ℂ)) -
        (1 + (s : ℂ) * αP + ((s ^ 2 / 2 : ℝ) : ℂ) * αP ^ 2 + ((s ^ 3 / 6 : ℝ) : ℂ) * αP ^ 3)) := by
      have hexp : Complex.exp (2 * Complex.I * (ω : ℂ) * ((t_n + s : ℝ) : ℂ)) =
          eP * Complex.exp (αP * (s : ℂ)) := by
        dsimp [eP, αP]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      simp only [D, A, A₀, A₁, A₂, A₃, drivenTwoLevelGenerator_def, drivenTwoLevelHamiltonian_def,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, hexp]
      ring
    have hnorm01 : ‖D 0 1‖ ≤ ‖(V : ℂ)‖ * ‖eM‖ * max CM 0 * ‖s ^ 4‖ := by
      rw [hD01, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
      calc ‖(V : ℂ)‖ * ‖eM‖ * ‖Complex.exp (αM * (s : ℂ)) - _‖
          ≤ ‖(V : ℂ)‖ * ‖eM‖ * (CM * ‖s ^ 4‖) :=
            mul_le_mul_of_nonneg_left hMs (by positivity)
        _ ≤ ‖(V : ℂ)‖ * ‖eM‖ * (max CM 0 * ‖s ^ 4‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left CM 0)
              (norm_nonneg _)) (by positivity)
        _ = ‖(V : ℂ)‖ * ‖eM‖ * max CM 0 * ‖s ^ 4‖ := by ring
    have hnorm10 : ‖D 1 0‖ ≤ ‖(V : ℂ)‖ * ‖eP‖ * max CP 0 * ‖s ^ 4‖ := by
      rw [hD10, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul]
      calc ‖(V : ℂ)‖ * ‖eP‖ * ‖Complex.exp (αP * (s : ℂ)) - _‖
          ≤ ‖(V : ℂ)‖ * ‖eP‖ * (CP * ‖s ^ 4‖) :=
            mul_le_mul_of_nonneg_left hPs (by positivity)
        _ ≤ ‖(V : ℂ)‖ * ‖eP‖ * (max CP 0 * ‖s ^ 4‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left CP 0)
              (norm_nonneg _)) (by positivity)
        _ = ‖(V : ℂ)‖ * ‖eP‖ * max CP 0 * ‖s ^ 4‖ := by ring
    change ‖D‖ ≤ _
    rw [Matrix.linfty_opNorm_def]
    have hsup : ((Finset.univ.sup fun i : Fin 2 => ∑ j : Fin 2, ‖D i j‖₊ : NNReal) : ℝ) ≤
        ‖(V : ℂ)‖ * (‖eM‖ * max CM 0 + ‖eP‖ * max CP 0) * ‖s ^ 4‖ := by
      rw [show ((Finset.univ.sup fun i : Fin 2 => ∑ j : Fin 2, ‖D i j‖₊ : NNReal) : ℝ) =
        max (∑ j : Fin 2, ‖D 0 j‖) (∑ j : Fin 2, ‖D 1 j‖) by
        simp [Fin.univ_succ]]
      refine max_le ?_ ?_
      · simp only [Fin.sum_univ_two, hD00, norm_zero, zero_add]
        have hnn : 0 ≤ ‖(V : ℂ)‖ * ‖eP‖ * max CP 0 * ‖s ^ 4‖ := by positivity
        linarith
      · simp only [Fin.sum_univ_two, hD11, norm_zero, add_zero]
        have hnn : 0 ≤ ‖(V : ℂ)‖ * ‖eM‖ * max CM 0 * ‖s ^ 4‖ := by positivity
        linarith
    exact hsup
  exact prop_cfct_fourth_order_of_ode hA_cont t_n (hasDerivAt_drivenTwoLevelSol hΛ) hY_unit
    A₀ A₁ A₂ A₃ h_taylor

/-! ### Remark 6: General $(c_1, c_2)$-Cayley 2-Factor BCH Expansion (`main_arxiv.tex:615–634`) -/

private theorem norm_inv_one_sub_le_two_conv {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℂ} (hX : ‖X‖ ≤ 1 / 2) :
    IsUnit (1 - X) ∧ ‖(1 - X)⁻¹‖ ≤ 2 := by
  have hu : IsUnit (1 - X) := isUnit_one_sub_of_norm_lt_one (by linarith)
  have hdet : IsUnit (1 - X).det := (isUnit_iff_isUnit_det _).mp hu
  have hmul : (1 - X) * (1 - X)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hid : (1 - X)⁻¹ = 1 + X * (1 - X)⁻¹ := by
    calc (1 - X)⁻¹ = (1 - X) * (1 - X)⁻¹ + X * (1 - X)⁻¹ := by
          rw [Matrix.sub_mul, Matrix.one_mul, sub_add_cancel]
      _ = 1 + X * (1 - X)⁻¹ := by rw [hmul]
  have h1le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    by_cases hn : Nonempty n
    · rw [norm_one]
    · have : IsEmpty n := not_nonempty_iff.mp hn
      rw [Subsingleton.elim (1 : Matrix n n ℂ) 0, norm_zero]; exact zero_le_one
  have hnorm : ‖(1 - X)⁻¹‖ ≤ 1 + (1 / 2) * ‖(1 - X)⁻¹‖ := by
    calc ‖(1 - X)⁻¹‖ = ‖1 + X * (1 - X)⁻¹‖ := by conv_lhs => rw [hid]
      _ ≤ ‖(1 : Matrix n n ℂ)‖ + ‖X * (1 - X)⁻¹‖ := norm_add_le _ _
      _ ≤ 1 + ‖X‖ * ‖(1 - X)⁻¹‖ := add_le_add h1le (norm_mul_le _ _)
      _ ≤ 1 + (1 / 2) * ‖(1 - X)⁻¹‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hX (norm_nonneg _))
  exact ⟨hu, by linarith⟩

private theorem isBigO_const_smul_pow_conv {n : Type*} [Fintype n] (c : ℂ) (k m : ℕ) (hkm : m ≤ k)
    (M : Matrix n n ℂ) :
    (fun s : ℝ => ((s : ℂ) ^ k * c) • M) =O[nhds 0] fun s : ℝ => s ^ m := by
  rw [isBigO_iff]
  refine ⟨‖c‖ * ‖M‖, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  rw [norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_pow]
  have hpow : |s| ^ k ≤ |s| ^ m := pow_le_pow_of_le_one (abs_nonneg s) (le_of_lt hs) hkm
  calc |s| ^ k * ‖c‖ * ‖M‖ = ‖c‖ * ‖M‖ * |s| ^ k := by ring
    _ ≤ ‖c‖ * ‖M‖ * |s| ^ m := mul_le_mul_of_nonneg_left hpow (by positivity)

private theorem cCayley_sub_cubic_isBigO {n : Type*} [Fintype n] [DecidableEq n]
    (c : ℂ) (X : Matrix n n ℂ) :
    let sc := c + star c
    (fun s : ℝ => cCayley ((s : ℂ) • X) c -
      (1 + ((s : ℂ) * sc) • X + ((s : ℂ) ^ 2 * (c * sc)) • X ^ 2 +
        ((s : ℂ) ^ 3 * (c ^ 2 * sc)) • X ^ 3)) =O[nhds 0] fun s : ℝ => s ^ 4 := by
  intro sc
  let T : ℝ → Matrix n n ℂ := fun s =>
    1 + ((s : ℂ) * sc) • X + ((s : ℂ) ^ 2 * (c * sc)) • X ^ 2 +
      ((s : ℂ) ^ 3 * (c ^ 2 * sc)) • X ^ 3
  have hbound_rad : 0 < 1 / (2 * (‖c‖ * ‖X‖ + 1)) := by positivity
  rw [isBigO_iff]
  refine ⟨2 * ‖c ^ 3 * sc‖ * ‖X ^ 4‖, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hbound_rad] with s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  have hnorm_cX : ‖c • ((s : ℂ) • X)‖ ≤ 1 / 2 := by
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hpos : (0 : ℝ) < 2 * (‖c‖ * ‖X‖ + 1) := by positivity
    have hlt : |s| * (2 * (‖c‖ * ‖X‖ + 1)) < 1 := (lt_div_iff₀ hpos).mp hs
    nlinarith [abs_nonneg s]
  obtain ⟨hu, hinv_le⟩ := norm_inv_one_sub_le_two_conv hnorm_cX
  have hdet : IsUnit (1 - c • ((s : ℂ) • X)).det := (isUnit_iff_isUnit_det _).mp hu
  have htel : (1 - c • ((s : ℂ) • X)) * T s =
      1 + star c • ((s : ℂ) • X) - ((s : ℂ) ^ 4 * (c ^ 3 * sc)) • X ^ 4 := by
    dsimp only [T, sc]
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, smul_mul_assoc,
      mul_smul_comm, smul_smul, pow_succ, pow_zero, Matrix.mul_assoc]
    module
  have hdiff : cCayley ((s : ℂ) • X) c - T s =
      (1 - c • ((s : ℂ) • X))⁻¹ * (((s : ℂ) ^ 4 * (c ^ 3 * sc)) • X ^ 4) := by
    have hmul : (1 - c • ((s : ℂ) • X)) * (cCayley ((s : ℂ) • X) c - T s) =
        ((s : ℂ) ^ 4 * (c ^ 3 * sc)) • X ^ 4 := by
      rw [Matrix.mul_sub, cCayley_def, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
        Matrix.one_mul, htel]
      abel
    calc cCayley ((s : ℂ) • X) c - T s
        = (1 - c • ((s : ℂ) • X))⁻¹ *
            ((1 - c • ((s : ℂ) • X)) * (cCayley ((s : ℂ) • X) c - T s)) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = (1 - c • ((s : ℂ) • X))⁻¹ * (((s : ℂ) ^ 4 * (c ^ 3 * sc)) • X ^ 4) := by rw [hmul]
  rw [hdiff]
  calc ‖(1 - c • ((s : ℂ) • X))⁻¹ * (((s : ℂ) ^ 4 * (c ^ 3 * sc)) • X ^ 4)‖
      ≤ ‖(1 - c • ((s : ℂ) • X))⁻¹‖ * ‖((s : ℂ) ^ 4 * (c ^ 3 * sc)) • X ^ 4‖ := norm_mul_le _ _
    _ ≤ 2 * ‖((s : ℂ) ^ 4 * (c ^ 3 * sc)) • X ^ 4‖ :=
        mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
    _ = 2 * ‖c ^ 3 * sc‖ * ‖X ^ 4‖ * ‖s ^ 4‖ := by
        rw [norm_smul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_pow]; ring

/-- **Remark 6 (asymptotic degree-$\le 3$ expansion for arbitrary $c_1, c_2 \in \mathbb{C}$)**
(`main_arxiv.tex:615–634`): for any $c_1, c_2 \in \mathbb{C}$ and any matrices
$A, B \in \mathbb{C}^{n \times n}$, the repaired degree-$\le 3$ polynomial `cCayleyBCH2Poly c₁ c₂`
matches $\mathrm{Cay}^{-1}(\mathrm{Cay}_{c_1}(s A)\,\mathrm{Cay}_{c_2}(s B))$ to fourth order
$O(s^4)$ as $s \to 0$. -/
theorem remark_six_cCayley_bch_isBigO {n : Type*} [Fintype n] [DecidableEq n]
    (c₁ c₂ : ℂ) (A B : Matrix n n ℂ) :
    (fun s : ℝ => cayleyTransformInv (cCayley ((s : ℂ) • A) c₁ * cCayley ((s : ℂ) • B) c₂) -
      cCayleyBCH2Poly c₁ c₂ ((s : ℂ) • A) ((s : ℂ) • B)) =O[nhds 0] fun s : ℝ => s ^ 4 := by
  set s₁ : ℂ := c₁ + star c₁
  set s₂ : ℂ := c₂ + star c₂
  let TA : ℝ → Matrix n n ℂ := fun s =>
    1 + ((s : ℂ) * s₁) • A + ((s : ℂ) ^ 2 * (c₁ * s₁)) • A ^ 2 +
      ((s : ℂ) ^ 3 * (c₁ ^ 2 * s₁)) • A ^ 3
  let TB : ℝ → Matrix n n ℂ := fun s =>
    1 + ((s : ℂ) * s₂) • B + ((s : ℂ) ^ 2 * (c₂ * s₂)) • B ^ 2 +
      ((s : ℂ) ^ 3 * (c₂ ^ 2 * s₂)) • B ^ 3
  let V₁ : Matrix n n ℂ := s₁ • A + s₂ • B
  let V₂ : Matrix n n ℂ := (c₁ * s₁) • A ^ 2 + (c₂ * s₂) • B ^ 2 + (s₁ * s₂) • (A * B)
  let V₃ : Matrix n n ℂ := (c₁ ^ 2 * s₁) • A ^ 3 + (c₂ ^ 2 * s₂) • B ^ 3 +
    (c₁ * s₁ * s₂) • (A ^ 2 * B) + (s₁ * c₂ * s₂) • (A * B ^ 2)
  let Upoly : ℝ → Matrix n n ℂ := fun s =>
    (s : ℂ) • V₁ + ((s : ℂ) ^ 2) • V₂ + ((s : ℂ) ^ 3) • V₃
  let M : ℝ → Matrix n n ℂ := fun s => cCayley ((s : ℂ) • A) c₁ * cCayley ((s : ℂ) • B) c₂
  let U : ℝ → Matrix n n ℂ := fun s => M s - 1
  let P : ℝ → Matrix n n ℂ := fun s => cCayleyBCH2Poly c₁ c₂ ((s : ℂ) • A) ((s : ℂ) • B)
  have hRA : (fun s : ℝ => cCayley ((s : ℂ) • A) c₁ - TA s) =O[nhds 0] fun s : ℝ => s ^ 4 :=
    cCayley_sub_cubic_isBigO c₁ A
  have hRB : (fun s : ℝ => cCayley ((s : ℂ) • B) c₂ - TB s) =O[nhds 0] fun s : ℝ => s ^ 4 :=
    cCayley_sub_cubic_isBigO c₂ B
  have hTA_cont : Continuous TA := by dsimp [TA]; fun_prop
  have hTB_cont : Continuous TB := by dsimp [TB]; fun_prop
  have hTA_O1 : TA =O[nhds 0] fun _ : ℝ => (1 : ℝ) :=
    hTA_cont.continuousAt.isBigO_one ℝ
  have hTB_O1 : TB =O[nhds 0] fun _ : ℝ => (1 : ℝ) :=
    hTB_cont.continuousAt.isBigO_one ℝ
  have hRB_O1 : (fun s : ℝ => cCayley ((s : ℂ) • B) c₂) =O[nhds 0] fun _ : ℝ => (1 : ℝ) := by
    have h4_1 : (fun s : ℝ => s ^ 4) =O[nhds 0] fun _ : ℝ => (1 : ℝ) :=
      ((continuous_pow 4 : Continuous fun s : ℝ => s ^ 4).continuousAt (x := 0)).isBigO_one ℝ
    have h := (hRB.trans h4_1).add hTB_O1
    exact h.congr' (Eventually.of_forall fun s => by dsimp only; abel) EventuallyEq.rfl
  have hMT : (fun s : ℝ => M s - TA s * TB s) =O[nhds 0] fun s : ℝ => s ^ 4 := by
    have h1 : (fun s : ℝ => (cCayley ((s : ℂ) • A) c₁ - TA s) * cCayley ((s : ℂ) • B) c₂)
        =O[nhds 0] fun s : ℝ => s ^ 4 := by
      simpa using hRA.mul hRB_O1
    have h2 : (fun s : ℝ => TA s * (cCayley ((s : ℂ) • B) c₂ - TB s))
        =O[nhds 0] fun s : ℝ => s ^ 4 := by
      simpa using hTA_O1.mul hRB
    refine (h1.add h2).congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
    dsimp only [M]
    noncomm_ring
  have hTATB : (fun s : ℝ => TA s * TB s - (1 + Upoly s)) =O[nhds 0] fun s : ℝ => s ^ 4 := by
    have h4 : (fun s : ℝ =>
        ((s : ℂ) ^ 4 * (c₁ ^ 2 * s₁ * s₂)) • (A ^ 3 * B) +
        ((s : ℂ) ^ 4 * (c₁ * s₁ * c₂ * s₂)) • (A ^ 2 * B ^ 2) +
        ((s : ℂ) ^ 4 * (s₁ * c₂ ^ 2 * s₂)) • (A * B ^ 3) +
        ((s : ℂ) ^ 5 * (c₁ ^ 2 * s₁ * c₂ * s₂)) • (A ^ 3 * B ^ 2) +
        ((s : ℂ) ^ 5 * (c₁ * s₁ * c₂ ^ 2 * s₂)) • (A ^ 2 * B ^ 3) +
        ((s : ℂ) ^ 6 * (c₁ ^ 2 * s₁ * c₂ ^ 2 * s₂)) • (A ^ 3 * B ^ 3))
        =O[nhds 0] fun s : ℝ => s ^ 4 :=
      (((((isBigO_const_smul_pow_conv _ 4 4 (by omega) _).add
        (isBigO_const_smul_pow_conv _ 4 4 (by omega) _)).add
        (isBigO_const_smul_pow_conv _ 4 4 (by omega) _)).add
        (isBigO_const_smul_pow_conv _ 5 4 (by omega) _)).add
        (isBigO_const_smul_pow_conv _ 5 4 (by omega) _)).add
        (isBigO_const_smul_pow_conv _ 6 4 (by omega) _)
    refine h4.congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
    dsimp only [TA, TB, Upoly, V₁, V₂, V₃]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, smul_add,
      smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ, pow_zero, Matrix.mul_assoc]
    module
  have hU_diff : (fun s : ℝ => U s - Upoly s) =O[nhds 0] fun s : ℝ => s ^ 4 := by
    refine (hMT.add hTATB).congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
    dsimp only [U]
    abel
  have hP_eq : ∀ s : ℝ, P s =
      (s : ℂ) • V₁ + ((s : ℂ) ^ 2) • (V₂ - (2⁻¹ : ℂ) • V₁ ^ 2) +
      ((s : ℂ) ^ 3) • (V₃ - (2⁻¹ : ℂ) • (V₁ * V₂ + V₂ * V₁) + (4⁻¹ : ℂ) • V₁ ^ 3) := by
    intro s
    dsimp only [P, V₁, V₂, V₃]
    rw [cCayleyBCH2Poly_def]
    dsimp only
    simp only [smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
      Matrix.add_mul, Matrix.mul_add, pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
    module
  have hP_cont : Continuous P := by
    have hfun : P = fun s : ℝ =>
        (s : ℂ) • V₁ + ((s : ℂ) ^ 2) • (V₂ - (2⁻¹ : ℂ) • V₁ ^ 2) +
        ((s : ℂ) ^ 3) • (V₃ - (2⁻¹ : ℂ) • (V₁ * V₂ + V₂ * V₁) + (4⁻¹ : ℂ) • V₁ ^ 3) :=
      funext hP_eq
    rw [hfun]
    fun_prop
  have h1mP_O1 : (fun s : ℝ => (1 : Matrix n n ℂ) - (2⁻¹ : ℂ) • P s)
      =O[nhds 0] fun _ : ℝ => (1 : ℝ) := by
    have hc : Continuous fun s : ℝ => (1 : Matrix n n ℂ) - (2⁻¹ : ℂ) • P s := by fun_prop
    exact (hc.continuousAt (x := 0)).isBigO_one ℝ
  have hPoly_rem : (fun s : ℝ => Upoly s - (1 + (2⁻¹ : ℂ) • Upoly s) * P s)
      =O[nhds 0] fun s : ℝ => s ^ 4 := by
    let Q₂ : Matrix n n ℂ := V₂ - (2⁻¹ : ℂ) • V₁ ^ 2
    let Q₃ : Matrix n n ℂ := V₃ - (2⁻¹ : ℂ) • (V₁ * V₂ + V₂ * V₁) + (4⁻¹ : ℂ) • V₁ ^ 3
    have h4 : (fun s : ℝ =>
        ((s : ℂ) ^ 4 * (-(2⁻¹ : ℂ))) • (V₁ * Q₃ + V₂ * Q₂ + V₃ * V₁) +
        ((s : ℂ) ^ 5 * (-(2⁻¹ : ℂ))) • (V₂ * Q₃ + V₃ * Q₂) +
        ((s : ℂ) ^ 6 * (-(2⁻¹ : ℂ))) • (V₃ * Q₃))
        =O[nhds 0] fun s : ℝ => s ^ 4 :=
      ((isBigO_const_smul_pow_conv _ 4 4 (by omega) _).add
        (isBigO_const_smul_pow_conv _ 5 4 (by omega) _)).add
        (isBigO_const_smul_pow_conv _ 6 4 (by omega) _)
    refine h4.congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
    dsimp only
    rw [hP_eq s]
    dsimp only [Upoly, Q₂, Q₃]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.one_mul,
      smul_add, smul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ, pow_zero,
      Matrix.mul_assoc]
    module
  have hRHS : (fun s : ℝ => U s - (1 + (2⁻¹ : ℂ) • U s) * P s)
      =O[nhds 0] fun s : ℝ => s ^ 4 := by
    have hprod : (fun s : ℝ => (U s - Upoly s) * (1 - (2⁻¹ : ℂ) • P s))
        =O[nhds 0] fun s : ℝ => s ^ 4 := by
      simpa using hU_diff.mul h1mP_O1
    refine (hprod.add hPoly_rem).congr' (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
    dsimp only
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.one_mul,
      Matrix.mul_one, smul_mul_assoc, mul_smul_comm]
    module
  have hU_tendsto : Tendsto U (nhds 0) (nhds 0) := by
    have hUp_tendsto : Tendsto Upoly (nhds 0) (nhds 0) := by
      have hc : Continuous Upoly := by dsimp [Upoly]; fun_prop
      simpa [Upoly] using hc.tendsto 0
    have hdiff_tendsto : Tendsto (fun s : ℝ => U s - Upoly s) (nhds 0) (nhds 0) :=
      hU_diff.trans_tendsto
        (by simpa using (continuous_pow 4 : Continuous fun s : ℝ => s ^ 4).tendsto 0)
    have hsum := hdiff_tendsto.add hUp_tendsto
    simpa using hsum
  have hU_small : ∀ᶠ s in nhds (0 : ℝ), ‖(-(2⁻¹ : ℂ)) • U s‖ ≤ 1 / 2 := by
    have hmem : Metric.ball (0 : Matrix n n ℂ) 1 ∈ nhds (0 : Matrix n n ℂ) :=
      Metric.ball_mem_nhds (0 : Matrix n n ℂ) zero_lt_one
    filter_upwards [hU_tendsto hmem] with s hs
    rw [Set.mem_preimage, Metric.mem_ball, dist_zero_right] at hs
    rw [norm_smul, norm_neg, norm_inv, Complex.norm_ofNat]
    linarith
  rcases hRHS.bound with ⟨C, hC⟩
  rw [isBigO_iff]
  refine ⟨2 * C, ?_⟩
  filter_upwards [hU_small, hC] with s hUs hCs
  have h1pU_eq : (1 : Matrix n n ℂ) + (2⁻¹ : ℂ) • U s = 1 - (-(2⁻¹ : ℂ)) • U s := by
    rw [neg_smul, sub_neg_eq_add]
  obtain ⟨hu, hinv_le⟩ := norm_inv_one_sub_le_two_conv hUs
  rw [← h1pU_eq] at hu hinv_le
  have hdet : IsUnit (1 + (2⁻¹ : ℂ) • U s).det := (isUnit_iff_isUnit_det _).mp hu
  have hinv_cay : cayleyTransformInv (M s) = (1 + (2⁻¹ : ℂ) • U s)⁻¹ * U s := by
    have h1pM : (1 : Matrix n n ℂ) + M s = (2 : ℂ) • (1 + (2⁻¹ : ℂ) • U s) := by
      dsimp only [U]
      rw [smul_add, smul_smul, show (2 : ℂ) * (2⁻¹ : ℂ) = 1 by norm_num, one_smul]
      module
    have h1mM : (1 : Matrix n n ℂ) - M s = -U s := by dsimp only [U]; abel
    have hinv2 : ((2 : ℂ) • (1 + (2⁻¹ : ℂ) • U s))⁻¹ =
        (2⁻¹ : ℂ) • (1 + (2⁻¹ : ℂ) • U s)⁻¹ := by
      have hmul : ((2⁻¹ : ℂ) • (1 + (2⁻¹ : ℂ) • U s)⁻¹) *
          ((2 : ℂ) • (1 + (2⁻¹ : ℂ) • U s)) = 1 := by
        rw [smul_mul_smul_comm, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul,
          Matrix.nonsing_inv_mul _ hdet]
      have hdet2 : IsUnit ((2 : ℂ) • (1 + (2⁻¹ : ℂ) • U s)).det := by
        rw [← Matrix.isUnit_iff_isUnit_det]
        have h2u : IsUnit ((2 : ℂ) • (1 : Matrix n n ℂ)) := by
          rw [← Algebra.algebraMap_eq_smul_one]
          exact (Ne.isUnit (by norm_num : (2 : ℂ) ≠ 0)).map (algebraMap ℂ (Matrix n n ℂ))
        have hmul2 : (2 : ℂ) • (1 + (2⁻¹ : ℂ) • U s) =
            ((2 : ℂ) • (1 : Matrix n n ℂ)) * (1 + (2⁻¹ : ℂ) • U s) := by
          rw [smul_mul_assoc, Matrix.one_mul]
        rw [hmul2]
        exact h2u.mul hu
      calc ((2 : ℂ) • (1 + (2⁻¹ : ℂ) • U s))⁻¹
          = (((2⁻¹ : ℂ) • (1 + (2⁻¹ : ℂ) • U s)⁻¹) * ((2 : ℂ) • (1 + (2⁻¹ : ℂ) • U s))) *
              ((2 : ℂ) • (1 + (2⁻¹ : ℂ) • U s))⁻¹ := by rw [hmul, Matrix.one_mul]
        _ = (2⁻¹ : ℂ) • (1 + (2⁻¹ : ℂ) • U s)⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet2, Matrix.mul_one]
    rw [cayleyTransformInv_def, h1pM, h1mM, hinv2, smul_mul_assoc, Matrix.mul_neg]
    module
  have hfactor : cayleyTransformInv (M s) - P s =
      (1 + (2⁻¹ : ℂ) • U s)⁻¹ * (U s - (1 + (2⁻¹ : ℂ) • U s) * P s) := by
    rw [hinv_cay]
    conv_rhs =>
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
  rw [hfactor]
  calc ‖(1 + (2⁻¹ : ℂ) • U s)⁻¹ * (U s - (1 + (2⁻¹ : ℂ) • U s) * P s)‖
      ≤ ‖(1 + (2⁻¹ : ℂ) • U s)⁻¹‖ * ‖U s - (1 + (2⁻¹ : ℂ) • U s) * P s‖ := norm_mul_le _ _
    _ ≤ 2 * (C * ‖s ^ 4‖) :=
        mul_le_mul hinv_le hCs (norm_nonneg _) (by norm_num)
    _ = 2 * C * ‖s ^ 4‖ := by ring

/-- **Remark 6** (`main_arxiv.tex:615–634`): general 2-factor $(c_1, c_2)$-Cayley composition
identity, specialization of `cCayleyBCH2Poly` to `cayleyBCH2Poly` at $c_1 = c_2 = 1/2$, and
fourth-order approximation of $\mathrm{Cay}^{-1}(\mathrm{Cay}_{c_1}(s A)\,\mathrm{Cay}_{c_2}(s B))$
by `cCayleyBCH2Poly c₁ c₂ (s A) (s B)` for arbitrary $c_1, c_2 \in \mathbb{C}$. -/
theorem remark_six_cCayley_composition {n : Type*} [Fintype n] [DecidableEq n]
    {c₁ c₂ : ℂ} {A B : Matrix n n ℂ}
    (h : IsUnit (1 + cCayley A c₁ * cCayley B c₂)) :
    cCayley A c₁ * cCayley B c₂ =
        cayleyTransform (cayleyTransformInv (cCayley A c₁ * cCayley B c₂)) ∧
      cCayleyBCH2Poly (2⁻¹ : ℂ) (2⁻¹ : ℂ) A B = cayleyBCH2Poly A B ∧
      ((fun s : ℝ => cayleyTransformInv (cCayley ((s : ℂ) • A) c₁ * cCayley ((s : ℂ) • B) c₂) -
          cCayleyBCH2Poly c₁ c₂ ((s : ℂ) • A) ((s : ℂ) • B)) =O[nhds 0] fun s : ℝ => s ^ 4) := by
  refine ⟨(cayleyTransform_cayleyTransformInv h).symm, ?_, remark_six_cCayley_bch_isBigO c₁ c₂ A B⟩
  rw [cCayleyBCH2Poly_def, cayleyBCH2Poly_def]; dsimp only
  simp only [star_inv₀, star_ofNat, matrixCommutator_def, add_mul, mul_add, mul_assoc, pow_succ,
    pow_zero, one_mul, smul_add, smul_mul_assoc, mul_smul_comm, smul_smul]; module

/-! ### Explicit Witnesses for Additional Printed Discrepancies (`README.md#formalization-notes`) -/

/-- Counterexample witness for Appendix A, Eq. (6) (`main_arxiv.tex:985`): substituting the CFCT
coefficients of Eq. (23) into the literal printed left-hand side (which prints
$\alpha_{11} \alpha_{31}^2$ in place of $\alpha_{12} \alpha_{31}^2$) yields
$\alpha_{11}^4 > 0$, whereas the true cubic coefficient $C_{0,1,0}(\alpha)$ of $A_1 A_2 A_1$
(`cfctCubicCoeff_0_1_0_eq_appendix_a_eq6_repaired`) vanishes (`cfctCubicCoeff_0_1_0`). -/
theorem appendix_a_eq6_printed_misprint_nonzero :
    2 * cfctAlpha11 * cfctAlpha21 * cfctAlpha32 + cfctAlpha11 ^ 2 * cfctAlpha22 +
      cfctAlpha11 ^ 2 * cfctAlpha32 + cfctAlpha12 * cfctAlpha21 ^ 2 +
      cfctAlpha21 ^ 2 * cfctAlpha32 + cfctAlpha11 * cfctAlpha31 ^ 2 +
      cfctAlpha22 * cfctAlpha31 ^ 2 + 2 * cfctAlpha12 * cfctAlpha21 * cfctAlpha31 -
      2 * cfctAlpha11 * cfctAlpha22 * cfctAlpha31 = cfctAlpha11 ^ 4 ∧
    cfctAlpha11 ^ 4 ≠ 0 := by
  have hval :
      2 * cfctAlpha11 * cfctAlpha21 * cfctAlpha32 + cfctAlpha11 ^ 2 * cfctAlpha22 +
        cfctAlpha11 ^ 2 * cfctAlpha32 + cfctAlpha12 * cfctAlpha21 ^ 2 +
        cfctAlpha21 ^ 2 * cfctAlpha32 + cfctAlpha11 * cfctAlpha31 ^ 2 +
        cfctAlpha22 * cfctAlpha31 ^ 2 + 2 * cfctAlpha12 * cfctAlpha21 * cfctAlpha31 -
        2 * cfctAlpha11 * cfctAlpha22 * cfctAlpha31 = cfctAlpha11 ^ 4 := by
    rw [cfctAlpha21_def, cfctAlpha31_def, cfctAlpha32_def, cfctAlpha22_def, cfctAlpha12_def]
    ring
  have hpos : 0 < cfctAlpha11 := by
    rw [cfctAlpha11_def]
    have h1 : (0 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    linarith
  exact ⟨hval, pow_ne_zero 4 (ne_of_gt hpos)⟩

/-- Literal polynomial display printed in Remark 6 (`main_arxiv.tex:626–628`) with the
$1/|c_k|^2$ scaling discrepancy. -/
noncomputable def printedRemarkSixPoly {n : Type*} [Fintype n] [DecidableEq n]
    (c₁ c₂ : ℂ) (A B : Matrix n n ℂ) : Matrix n n ℂ :=
  let x₁ : ℝ := c₁.re
  let y₁ : ℝ := c₁.im
  let x₂ : ℝ := c₂.re
  let y₂ : ℝ := c₂.im
  let n₁ : ℝ := ‖c₁‖ ^ 2
  let n₂ : ℝ := ‖c₂‖ ^ 2
  ((2 * x₁ / n₁ : ℝ) : ℂ) • A + ((2 * x₂ / n₂ : ℝ) : ℂ) • B +
    ((2 * x₁ * x₂ / (n₁ * n₂) : ℝ) : ℂ) • matrixCommutator A B -
    ((2 * x₁ * x₂ / (n₁ * n₂) : ℝ) : ℂ) •
      (((x₁ / n₁ : ℝ) : ℂ) • (A * B * A) + ((x₂ / n₂ : ℝ) : ℂ) • (B * A * B)) +
    (2 * Complex.I) •
      (((y₁ : ℂ) / (c₁ * (n₁ ^ 2 : ℝ))) • A ^ 3 +
       ((y₂ : ℂ) / (c₂ * (n₂ ^ 2 : ℝ))) • B ^ 3 +
       ((x₁ * x₂ * y₂ / (n₁ * n₂ ^ 2) : ℝ) : ℂ) • (B ^ 2 * A) -
       ((x₁ * x₂ * y₁ / (n₁ ^ 2 * n₂) : ℝ) : ℂ) • (A ^ 2 * B) -
       ((2 * x₁ * x₂ * y₂ / (n₁ * n₂ ^ 2) : ℝ) : ℂ) • (A * B ^ 2) -
       ((y₁ / n₁ ^ 2 : ℝ) : ℂ) • A ^ 2 -
       ((y₂ / n₂ ^ 2 : ℝ) : ℂ) • B ^ 2)

/-- Counterexample witness for Remark 6 (`main_arxiv.tex:626–628`): for the skew-Hermitian pair
$A = \mathrm{diag}(i, -i) \in \mathfrak{u}_2(\mathbb{C})$ and $B = 0 \in \mathfrak{u}_2(\mathbb{C})$
at $c_1 = c_2 = 1/2$, the exact composition generator is
$\mathrm{Cay}^{-1}(\mathrm{Cay}_{1/2}(s A)\,\mathrm{Cay}_{1/2}(s B)) = s A$, whereas the literal
printed Remark 6 display evaluates to $4 s A$, leaving a linear error $-3 s A \neq O(s^4)$. -/
theorem remark_six_printed_scaling_counterexample :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ,
      IsQuadraticLieAlgebraElem 1 A ∧ IsQuadraticLieAlgebraElem 1 B ∧
      ¬ ((fun s : ℝ =>
          cayleyTransformInv (cCayley ((s : ℂ) • A) (2⁻¹ : ℂ) * cCayley ((s : ℂ) • B) (2⁻¹ : ℂ)) -
          printedRemarkSixPoly (2⁻¹ : ℂ) (2⁻¹ : ℂ) ((s : ℂ) • A) ((s : ℂ) • B))
        =O[nhds 0] fun s : ℝ => s ^ 4) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![Complex.I, -Complex.I]
  let B : Matrix (Fin 2) (Fin 2) ℂ := 0
  have hA_alg : IsQuadraticLieAlgebraElem 1 A := by
    rw [isQuadraticLieAlgebraElem_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hB_alg : IsQuadraticLieAlgebraElem 1 B := by
    rw [isQuadraticLieAlgebraElem_iff]; simp [B]
  refine ⟨A, B, hA_alg, hB_alg, fun hO => ?_⟩
  have hdiff : ∀ s : ℝ,
      cayleyTransformInv (cCayley ((s : ℂ) • A) (2⁻¹ : ℂ) * cCayley ((s : ℂ) • B) (2⁻¹ : ℂ)) -
        printedRemarkSixPoly (2⁻¹ : ℂ) (2⁻¹ : ℂ) ((s : ℂ) • A) ((s : ℂ) • B) =
        ((-(3 : ℝ) * s : ℝ) : ℂ) • A := by
    intro s
    have hB0 : cCayley ((s : ℂ) • B) (2⁻¹ : ℂ) = 1 := by
      simp [B, cCayley_def]
    have hAlg_sA : IsQuadraticLieAlgebraElem 1 ((s : ℂ) • A) := hA_alg.ofReal_smul s
    have hu : IsUnit (1 - (2⁻¹ : ℂ) • ((s : ℂ) • A)) :=
      isUnit_one_sub_half_of_skewHermitian hAlg_sA
    have hcay_inv : cayleyTransformInv (cCayley ((s : ℂ) • A) (2⁻¹ : ℂ)) = (s : ℂ) • A := by
      rw [cayleyTransformInv_eq_cCayleyInv]
      exact cCayleyInv_cCayley (by norm_num : (2⁻¹ : ℂ) + star (2⁻¹ : ℂ) ≠ 0) hu
    have hprinted : printedRemarkSixPoly (2⁻¹ : ℂ) (2⁻¹ : ℂ) ((s : ℂ) • A) ((s : ℂ) • B) =
        (4 : ℂ) • ((s : ℂ) • A) := by
      dsimp only [printedRemarkSixPoly, B]
      have hc_re : ((2⁻¹ : ℂ)).re = 1 / 2 := by norm_num
      have hc_im : ((2⁻¹ : ℂ)).im = 0 := by norm_num
      have hc_norm : ‖(2⁻¹ : ℂ)‖ = 1 / 2 := by norm_num
      simp only [hc_re, hc_im, hc_norm, smul_zero, zero_mul, mul_zero,
        zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0), matrixCommutator_def,
        sub_zero, add_zero, zero_div, Complex.ofReal_zero, zero_smul, sub_self, smul_smul]
      norm_num
    rw [hB0, Matrix.mul_one, hcay_inv, hprinted]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hA_ne : A ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [A] at h00
  have hnorm_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA_ne
  rcases hO.bound with ⟨C, hC⟩
  rcases Metric.eventually_nhds_iff.mp hC with ⟨ε, hε, hball⟩
  let s : ℝ := min (ε / 2) (min 1 (‖A‖ / (|C| + 1)))
  have hs_pos : 0 < s := lt_min (half_pos hε) (lt_min zero_lt_one (by positivity))
  have hs_lt : dist s 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hspec := hball hs_lt
  rw [hdiff s, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_pow, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_of_pos hs_pos] at hspec
  have hs_le_one : s ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hs_le_rat : s ≤ ‖A‖ / (|C| + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hC_bound : C * s ^ 4 ≤ |C| * s ^ 4 :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg (le_of_lt hs_pos) 4)
  have hs4_le : s ^ 4 ≤ s ^ 2 := by
    have : s ^ 4 = s ^ 2 * s ^ 2 := by ring
    rw [this]
    have hsq1 : s ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg s]
  have hCs2 : |C| * s ^ 2 ≤ s * ‖A‖ := by
    have hmul : s * (|C| + 1) ≤ ‖A‖ :=
      (le_div_iff₀ (by positivity : (0 : ℝ) < |C| + 1)).mp hs_le_rat
    have : |C| * s ≤ ‖A‖ := by linarith
    nlinarith
  have hfinal : 3 * s * ‖A‖ ≤ s * ‖A‖ := by
    calc 3 * s * ‖A‖ ≤ C * s ^ 4 := hspec
      _ ≤ |C| * s ^ 4 := hC_bound
      _ ≤ |C| * s ^ 2 := mul_le_mul_of_nonneg_left hs4_le (abs_nonneg C)
      _ ≤ s * ‖A‖ := hCs2
  nlinarith

/-- Counterexample witness for the sign typo in the printed recursion for $\Omega_m$ ($m \ge 3$)
at `main_arxiv.tex:360`: replacing the leading sign $-\frac{1}{2}$ by $+\frac{1}{2}$ on the
commutator integral gives $-\frac{1}{4}$ instead of $+\frac{1}{4}$ on the nested triple commutator
integral in $\Omega_3(t)$ (contradicting `main_arxiv.tex:372`). -/
theorem cayleyMagnus_printed_sign_counterexample :
    ∃ A : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ t : ℝ, IsQuadraticLieAlgebraElem 1 (A t)) ∧
      ((2⁻¹ : ℂ) • (∫ ξ in (0 : ℝ)..1, matrixCommutator (cayleyMagnusTerm A 2 ξ) (A ξ)) -
        (4⁻¹ : ℂ) • (∫ ξ in (0 : ℝ)..1, cayleyMagnusTerm A 1 ξ * A ξ * cayleyMagnusTerm A 1 ξ)) ≠
      cayleyMagnusTerm A 3 1 := by
  let S₁ : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 0; 0, -Complex.I]
  let S₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t => S₁ + ((t : ℝ) : ℂ) • S₂
  refine ⟨A, fun t => ?_, fun hEq => ?_⟩
  · rw [isQuadraticLieAlgebraElem_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, S₁, S₂, Matrix.conjTranspose_apply]
  · have h3 := cayleyMagnusTerm_add_three A 0 1
    simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton] at h3
    rw [h3] at hEq
    set I0 : Matrix (Fin 2) (Fin 2) ℂ :=
      ∫ ξ in (0 : ℝ)..1, matrixCommutator (cayleyMagnusTerm A 2 ξ) (A ξ)
    have hsub : (2⁻¹ : ℂ) • I0 = -(2⁻¹ : ℂ) • I0 := sub_left_inj.mp hEq
    have hzero : I0 = 0 := by
      have h1 : (2⁻¹ : ℂ) • I0 + (2⁻¹ : ℂ) • I0 = 0 := by
        calc (2⁻¹ : ℂ) • I0 + (2⁻¹ : ℂ) • I0
            = -(2⁻¹ : ℂ) • I0 + (2⁻¹ : ℂ) • I0 := by rw [hsub]
          _ = 0 := by rw [neg_smul, neg_add_cancel]
      rw [← add_smul] at h1
      have hhalf : (2⁻¹ : ℂ) + (2⁻¹ : ℂ) = 1 := by norm_num
      rwa [hhalf, one_smul] at h1
    have hint_pow : ∀ (k : ℕ) (b : ℝ), (∫ x in (0 : ℝ)..b, x ^ k) = b ^ (k + 1) / (k + 1) := by
      intro k b
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) b,
          HasDerivAt (fun u : ℝ => u ^ (k + 1) / (k + 1 : ℝ)) (x ^ k) x := fun x _ => by
        have h := (hasDerivAt_pow (k + 1) x).div_const (k + 1 : ℝ)
        have hne : (k + 1 : ℝ) ≠ 0 := by positivity
        simpa [Nat.add_sub_cancel, mul_div_cancel_left₀ _ hne] using h
      simpa [zero_pow (Nat.succ_ne_zero k)] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_pow k).intervalIntegrable 0 b)
    have hA1 : ∀ ξ : ℝ, cayleyMagnusTerm A 1 ξ = (ξ : ℂ) • S₁ + ((ξ ^ 2 / 2 : ℝ) : ℂ) • S₂ := by
      intro ξ
      rw [cayleyMagnusTerm_one]
      have h1 : IntervalIntegrable (fun _ : ℝ => S₁) volume 0 ξ :=
        continuous_const.intervalIntegrable 0 ξ
      have h2 : IntervalIntegrable (fun τ : ℝ => (τ : ℂ) • S₂) volume 0 ξ :=
        (Complex.continuous_ofReal.smul continuous_const).intervalIntegrable 0 ξ
      have heqA : (fun τ : ℝ => A τ) = fun τ : ℝ => S₁ + (τ : ℂ) • S₂ := rfl
      have hid : (∫ τ in (0 : ℝ)..ξ, τ) = ξ ^ 2 / 2 := by
        have h := hint_pow 1 ξ
        norm_num at h
        exact h
      rw [heqA, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const, sub_zero,
        intervalIntegral.integral_smul_const, intervalIntegral.integral_ofReal, hid]
      ext i j; simp [Complex.real_smul]
    have hcomm1 : ∀ ξ : ℝ, matrixCommutator (cayleyMagnusTerm A 1 ξ) (A ξ) =
        ((ξ ^ 2 / 2 : ℝ) : ℂ) • matrixCommutator S₁ S₂ := by
      intro ξ
      rw [hA1 ξ]
      dsimp [A]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [S₁, S₂, matrixCommutator_apply] <;> ring
    have hA2 : ∀ ξ : ℝ, cayleyMagnusTerm A 2 ξ =
        ((-(ξ ^ 3 / 12) : ℝ) : ℂ) • matrixCommutator S₁ S₂ := by
      intro ξ
      rw [cayleyMagnusTerm_two]
      simp_rw [hcomm1]
      rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_ofReal,
        intervalIntegral.integral_div, hint_pow 2 ξ]
      ext i j; simp; ring
    have hcomm2 : ∀ ξ : ℝ, matrixCommutator (cayleyMagnusTerm A 2 ξ) (A ξ) =
        ((-(ξ ^ 3 / 12) : ℝ) : ℂ) • matrixCommutator (matrixCommutator S₁ S₂) S₁ +
        ((-(ξ ^ 4 / 12) : ℝ) : ℂ) • matrixCommutator (matrixCommutator S₁ S₂) S₂ := by
      intro ξ
      rw [hA2 ξ]
      dsimp [A]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [S₁, S₂, matrixCommutator_apply] <;> ring
    change (∫ ξ in (0 : ℝ)..1, matrixCommutator (cayleyMagnusTerm A 2 ξ) (A ξ)) = 0 at hzero
    simp_rw [hcomm2] at hzero
    have hi1 : IntervalIntegrable (fun ξ : ℝ => ((-(ξ ^ 3 / 12) : ℝ) : ℂ) •
        matrixCommutator (matrixCommutator S₁ S₂) S₁) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun ξ : ℝ => ((-(ξ ^ 4 / 12) : ℝ) : ℂ) •
        matrixCommutator (matrixCommutator S₁ S₂) S₂) volume 0 1 :=
      (by fun_prop : Continuous _).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_neg,
      intervalIntegral.integral_neg, intervalIntegral.integral_div,
      intervalIntegral.integral_div, hint_pow 3 1, hint_pow 4 1] at hzero
    have h00 := congrFun (congrFun hzero 0) 0
    have h00_val :
        (((-(1 ^ (3 + 1) / (((3 : ℕ) : ℝ) + 1) / 12) : ℝ) : ℂ) •
            matrixCommutator (matrixCommutator S₁ S₂) S₁ +
          ((-(1 ^ (4 + 1) / (((4 : ℕ) : ℝ) + 1) / 12) : ℝ) : ℂ) •
            matrixCommutator (matrixCommutator S₁ S₂) S₂) 0 0 = (1 / 15 : ℂ) * Complex.I := by
      simp [S₁, S₂, matrixCommutator_apply]; ring
    rw [h00_val, Matrix.zero_apply] at h00
    have him := congrArg Complex.im h00
    norm_num at him

end Papers.arxiv_2408_13043
