module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maurizio Ceseri, Roberto Natalini, Mario
   Pezzella, "An Integro-Differential Model of Cadmium Yellow Photodegradation",
   arXiv:2411.06997v1, https://arxiv.org/abs/2411.06997v1, DOI: https://doi.org/10.1137/24m1709704.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06997.ExperimentsAndSensitivity
public import Papers.arxiv_2411_06997.Regularity

/-!
# Global Convergence of the Predictor and Predictor–Corrector Discretizations

Global convergence theorems for the explicit numerical discretizations of the dimensionless cadmium
yellow photodegradation model on $[0, 1] \times [0, 1]$ from Subsection 3.1 of Maurizio Ceseri,
Roberto Natalini, and Mario Pezzella, *An Integro-differential Model of Cadmium Yellow
Photodegradation* (`arXiv:2411.06997`,
`Ceseri_Natalini_Pezzella_Preprint.tex`):

1. **Gridwise and maximum global discretization errors**: `globalDiscError` and
   `maxGlobalDiscError`, with bridges to `meanSpaceTimeError`.
2. **First-order global convergence of the solo predictor (`predOnlySol`)**: for $C^1$ profiles
   $w, I, \varepsilon_\nu, \varepsilon_g$ on $[0, 1]$, `predOnlySol` converges globally at order
   $O(\Delta z + \Delta t + \Delta\lambda)$ uniformly over all positive grid counts.
3. **Second-order global convergence of the repaired Predictor–Corrector scheme (`pcSol`)**: for
   $C^2$ profiles $w, I, \varepsilon_\nu, \varepsilon_g$ on $[0, 1]$, `pcSol` converges globally at
   order $O(\Delta z^2 + \Delta t^2 + \Delta\lambda^2)$ uniformly over all positive grid counts,
   yielding quadratic bounds for both `maxGlobalDiscError` and `meanSpaceTimeError`.
4. **Concrete toy-problem instantiation**: second-order convergence of `pcSol`, first-order
   convergence of `predOnlySol`, and genuine spatial and temporal non-constancy on the benchmark
   problem of Subsection 3.1.

## Main declarations

- **Discretization error metrics**: `globalDiscError`, `globalDiscError_def`,
  `maxGlobalDiscError`, `maxGlobalDiscError_def`, `globalDiscError_le_maxGlobalDiscError`,
  `maxGlobalDiscError_le_iff`, `meanSpaceTimeError_le_four_mul_maxGlobalDiscError`.
- **First-order solo predictor convergence**: `IsVIESolution.exists_predOnlySol_linear_error_bound`,
  `IsContinuousSolution.exists_predOnlySol_linear_error_bound`,
  `IsContinuousSolution.exists_maxGlobalDiscError_predOnlySol_le`.
- **Second-order Predictor–Corrector convergence**:
  `IsVIESolution.exists_pcSol_quadratic_error_bound`,
  `IsContinuousSolution.exists_pcSol_quadratic_error_bound`,
  `IsContinuousSolution.exists_maxGlobalDiscError_pcSol_le`,
  `IsContinuousSolution.exists_meanSpaceTimeError_pcSol_le`,
  `IsContinuousSolution.exists_meanSpaceTimeError_pcSol_dyadic_ref_le`.
- **Toy-problem specialization, non-local spatial variation, and non-vacuity**:
  `exists_pcSol_toy_quadratic_error_bound`, `exists_predOnlySol_toy_linear_error_bound`,
  `toy_solution_nonconstant`, `const_water_spatial_variation`.

## Source correspondence

- Section 2 Remark (`lines 177–179`): non-local spatial variation without spatial diffusion under
  spatially uniform humidity and initial concentration (`const_water_spatial_variation`).
- Subsection 3.1 (`lines 251–279`): Theorem 3.2 (`lines 254–260`), convergence toy problem in
  Equation (3.11) (`lines 264–269`), discrete mean space-time error in Equation (3.12)
  (`lines 271–274`), and first-order solo predictor in Equation (3.13) (`lines 275–278`).

## Formalization notes

- **Surface boundary repair and $C^2$ regularity for Theorem 3.2 (`lines 231–232`, `254–260`)**: as
  proved by counterexample in `Counterexamples.lean`
  (`exists_contDiff_not_pcLiteralSol_quadratic_bound`,
  `exists_contDiff_one_irradiance_not_pcSol_quadratic_bound`,
  `exists_contDiff_one_absorpG_not_pcSol_quadratic_bound`), quadratic global convergence requires
  (i) repairing the degenerate $j = 0$ spatial trapezoidal sum (`pcSol`) and (ii) strengthening
  profile regularity from $C^1$ to $C^2$ on $[0, 1]$
  (`IsContinuousSolution.exists_pcSol_quadratic_error_bound`), while $C^1$ regularity yields global
  first-order convergence for `predOnlySol`
  (`IsContinuousSolution.exists_predOnlySol_linear_error_bound`).
-/

public section

open Set MeasureTheory Filter intervalIntegral
open scoped BigOperators Topology ContDiff

namespace Papers.arxiv_2411_06997

noncomputable section

/-! ### 1. Global Discretization Error Metrics -/

/-- Pointwise global discretization error $|c(z_j, t_n) - u_n^j|$ at grid node $(z_j, t_n)$. -/
def globalDiscError (c : ℝ → ℝ → ℝ) (u : ℕ → ℕ → ℝ) (N_z N_t j n : ℕ) : ℝ :=
  |c (meshNode N_z j) (meshNode N_t n) - u n j|

theorem globalDiscError_def (c : ℝ → ℝ → ℝ) (u : ℕ → ℕ → ℝ) (N_z N_t j n : ℕ) :
    globalDiscError c u N_z N_t j n = |c (meshNode N_z j) (meshNode N_t n) - u n j| := by rfl

@[simp]
theorem globalDiscError_nonneg (c : ℝ → ℝ → ℝ) (u : ℕ → ℕ → ℝ) (N_z N_t j n : ℕ) :
    0 ≤ globalDiscError c u N_z N_t j n := by
  rw [globalDiscError_def]; exact abs_nonneg _

/-- Maximum global discretization error $\max_{0 \le j \le N_z,\, 0 \le n \le N_t}
|c(z_j, t_n) - u_n^j|$ over the space-time grid. -/
def maxGlobalDiscError (c : ℝ → ℝ → ℝ) (u : ℕ → ℕ → ℝ) (N_z N_t : ℕ) : ℝ :=
  (Finset.range (N_z + 1) ×ˢ Finset.range (N_t + 1)).sup'
    ((Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N_z)).product
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N_t)))
    fun p ↦ globalDiscError c u N_z N_t p.1 p.2

theorem maxGlobalDiscError_def (c : ℝ → ℝ → ℝ) (u : ℕ → ℕ → ℝ) (N_z N_t : ℕ) :
    maxGlobalDiscError c u N_z N_t =
      (Finset.range (N_z + 1) ×ˢ Finset.range (N_t + 1)).sup'
        ((Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N_z)).product
          (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N_t)))
        fun p ↦ globalDiscError c u N_z N_t p.1 p.2 := by rfl

/-- Every grid node error `globalDiscError c u N_z N_t j n` with `j ≤ N_z` and `n ≤ N_t` is bounded
by `maxGlobalDiscError c u N_z N_t`. -/
theorem globalDiscError_le_maxGlobalDiscError (c : ℝ → ℝ → ℝ) (u : ℕ → ℕ → ℝ)
    {N_z N_t j n : ℕ} (hj : j ≤ N_z) (hn : n ≤ N_t) :
    globalDiscError c u N_z N_t j n ≤ maxGlobalDiscError c u N_z N_t := by
  rw [maxGlobalDiscError_def]
  exact Finset.le_sup' (f := fun p : ℕ × ℕ ↦ globalDiscError c u N_z N_t p.1 p.2) (b := (j, n))
    (Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj),
      Finset.mem_range.mpr (Nat.lt_succ_of_le hn)⟩)

/-- Characterization of upper bounds on `maxGlobalDiscError`. -/
@[simp, grind =]
theorem maxGlobalDiscError_le_iff {c : ℝ → ℝ → ℝ} {u : ℕ → ℕ → ℝ} {N_z N_t : ℕ} {B : ℝ} :
    maxGlobalDiscError c u N_z N_t ≤ B ↔
      ∀ j ≤ N_z, ∀ n ≤ N_t, globalDiscError c u N_z N_t j n ≤ B := by
  rw [maxGlobalDiscError_def, Finset.sup'_le_iff]
  refine ⟨fun h j hj n hn ↦ h (j, n) (Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), Finset.mem_range.mpr (Nat.lt_succ_of_le hn)⟩),
    fun h p hp ↦ h p.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).1))
      p.2 (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).2))⟩

theorem maxGlobalDiscError_nonneg (c : ℝ → ℝ → ℝ) (u : ℕ → ℕ → ℝ) (N_z N_t : ℕ) :
    0 ≤ maxGlobalDiscError c u N_z N_t :=
  (globalDiscError_nonneg c u N_z N_t 0 0).trans
    (globalDiscError_le_maxGlobalDiscError c u (Nat.zero_le N_z) (Nat.zero_le N_t))

/-- Bridge from `maxGlobalDiscError` to the discrete $L^1$ metric `meanSpaceTimeError`. -/
theorem meanSpaceTimeError_le_four_mul_maxGlobalDiscError
    (c : ℝ → ℝ → ℝ) (u : ℕ → ℕ → ℝ) (N_z N_t : ℕ) :
    meanSpaceTimeError N_z N_t u (fun n j ↦ c (meshNode N_z j) (meshNode N_t n)) ≤
      4 * maxGlobalDiscError c u N_z N_t := by
  refine meanSpaceTimeError_le_four_mul fun j hj n hn ↦ ?_
  rw [abs_sub_comm, ← globalDiscError_def]
  exact globalDiscError_le_maxGlobalDiscError c u hj hn

/-! ### 2. A Priori Stability, Exponential Perturbation, and Bounded Discrete Grönwall Helpers -/

private lemma abs_exp_sub_exp_le {u v B : ℝ} (hu : |u| ≤ B) (hv : |v| ≤ B) :
    |Real.exp u - Real.exp v| ≤ Real.exp B * |u - v| := by
  have hderiv : ∀ x ∈ Icc (-B) B, HasDerivWithinAt Real.exp (Real.exp x) (Icc (-B) B) x :=
    fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt
  have hbound : ∀ x ∈ Icc (-B) B, ‖Real.exp x‖ ≤ Real.exp B := fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
    exact Real.exp_le_exp.mpr hx.2
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-B) B).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
      (abs_le.mp hv) (abs_le.mp hu)

private lemma abs_exp_mul_sub_le {c_val u_val a b s B_max R_u : ℝ}
    (hs0 : 0 ≤ s) (hsB : s ≤ B_max) (ha : |a| ≤ s) (hb : |b| ≤ B_max) (hu : |u_val| ≤ R_u) :
    |c_val * Real.exp a - u_val * Real.exp b| ≤
      (1 + Real.exp B_max * s) * |c_val - u_val| + R_u * Real.exp B_max * |a - b| := by
  have hB0 : 0 ≤ B_max := hs0.trans hsB
  have hexp_a : Real.exp a ≤ 1 + Real.exp B_max * s := by
    have ha_le : Real.exp a ≤ Real.exp s := Real.exp_le_exp.mpr ((le_abs_self a).trans ha)
    have hs_abs : |s| ≤ B_max := (abs_of_nonneg hs0).trans_le hsB
    have h0_abs : |(0 : ℝ)| ≤ B_max := by simp [hB0]
    have hmvt := abs_exp_sub_exp_le hs_abs h0_abs
    rw [Real.exp_zero, sub_zero, abs_of_nonneg hs0] at hmvt
    linarith [(le_abs_self (Real.exp s - 1)).trans hmvt]
  have hexp_diff : |Real.exp a - Real.exp b| ≤ Real.exp B_max * |a - b| :=
    abs_exp_sub_exp_le (ha.trans hsB) hb
  have hsplit : c_val * Real.exp a - u_val * Real.exp b =
      (c_val - u_val) * Real.exp a + u_val * (Real.exp a - Real.exp b) := by ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (Real.exp_pos a), mul_comm]
    exact mul_le_mul_of_nonneg_right hexp_a (abs_nonneg _)
  · rw [abs_mul]
    exact (mul_le_mul hu hexp_diff (abs_nonneg _) ((abs_nonneg u_val).trans hu)).trans_eq (by ring)

private lemma bounded_discrete_gronwall {N : ℕ} {e : ℕ → ℝ} {h K δ : ℝ}
    (hh_eq : (N : ℝ) * h = 1) (hh : 0 ≤ h) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (he0 : e 0 ≤ 0) (hstep : ∀ n < N, e (n + 1) ≤ (1 + K * h) * e n + h * δ) :
    ∀ n ≤ N, e n ≤ Real.exp K * δ := by
  have hind : ∀ n ≤ N, e n ≤ (n : ℝ) * h * δ * Real.exp ((n : ℝ) * (K * h)) := by
    intro n
    induction n with
    | zero => intro _; simpa using he0
    | succ m ih =>
      intro hm1
      have hm_lt : m < N := Nat.lt_of_succ_le hm1
      have hm_ih := ih hm_lt.le
      have h1_le : 1 + K * h ≤ Real.exp (K * h) := by linarith [Real.add_one_le_exp (K * h)]
      have h1_nn : 0 ≤ 1 + K * h := by positivity
      have hrhs_nn : 0 ≤ (m : ℝ) * h * δ * Real.exp ((m : ℝ) * (K * h)) := by positivity
      have hterm1 : (1 + K * h) * e m ≤
          (m : ℝ) * h * δ * Real.exp (((m + 1 : ℕ) : ℝ) * (K * h)) := by
        calc (1 + K * h) * e m
            ≤ (1 + K * h) * ((m : ℝ) * h * δ * Real.exp ((m : ℝ) * (K * h))) :=
              mul_le_mul_of_nonneg_left hm_ih h1_nn
          _ ≤ Real.exp (K * h) * ((m : ℝ) * h * δ * Real.exp ((m : ℝ) * (K * h))) :=
              mul_le_mul_of_nonneg_right h1_le hrhs_nn
          _ = (m : ℝ) * h * δ * (Real.exp (K * h) * Real.exp ((m : ℝ) * (K * h))) := by ring
          _ = (m : ℝ) * h * δ * Real.exp (((m + 1 : ℕ) : ℝ) * (K * h)) := by
              rw [← Real.exp_add, Nat.cast_succ]; congr 2; ring
      have hterm2 : h * δ ≤ h * δ * Real.exp (((m + 1 : ℕ) : ℝ) * (K * h)) :=
        le_mul_of_one_le_right (mul_nonneg hh hδ) (Real.one_le_exp (by positivity))
      refine (hstep m hm_lt).trans ((add_le_add hterm1 hterm2).trans_eq ?_)
      rw [Nat.cast_succ]; ring
  intro n hn
  have hnh_le : (n : ℝ) * h ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hh).trans_eq hh_eq
  have hexp_le : Real.exp ((n : ℝ) * (K * h)) ≤ Real.exp K := by
    rw [Real.exp_le_exp, show (n : ℝ) * (K * h) = K * ((n : ℝ) * h) by ring]
    exact mul_le_of_le_one_right hK hnh_le
  have hprod_le : (n : ℝ) * h * δ ≤ δ := by
    nlinarith [mul_nonneg (Nat.cast_nonneg n) hh]
  calc e n
      ≤ ((n : ℝ) * h * δ) * Real.exp ((n : ℝ) * (K * h)) := hind n hn
    _ ≤ δ * Real.exp K := mul_le_mul hprod_le hexp_le (Real.exp_pos _).le hδ
    _ = Real.exp K * δ := mul_comm _ _

private lemma meshStep_le_one {N : ℕ} (hN : 0 < N) : meshStep N ≤ 1 := by
  rw [meshStep_def]
  exact div_le_one_of_le₀ (by exact_mod_cast hN) (Nat.cast_nonneg N)

private lemma abs_sum_pcAlpha_le {μ : ℝ} {I ε_ν ε_g : ℝ → ℝ} {N_z N_lam : ℕ}
    (hN_lam : 0 < N_lam) (u : ℕ → ℝ) (j : ℕ) :
    |meshStep N_lam * ∑ l ∈ Finset.range N_lam,
      eilersPeeters (pcAlpha μ I ε_ν ε_g N_z N_lam u j l)| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg (meshStep_nonneg N_lam)]
  have hsum : |∑ l ∈ Finset.range N_lam,
      eilersPeeters (pcAlpha μ I ε_ν ε_g N_z N_lam u j l)| ≤ N_lam := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun l _ ↦ abs_eilersPeeters_le_one _)).trans_eq ?_
    simp
  exact (mul_le_mul_of_nonneg_left hsum (meshStep_nonneg N_lam)).trans_eq
    (by rw [mul_comm, natCast_mul_meshStep hN_lam])

private lemma abs_half_pcGamma_le {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {N_z N_t N_lam : ℕ}
    (hN_lam : 0 < N_lam) (u : ℕ → ℝ) (j : ℕ) :
    |(meshStep N_lam / 2) * pcGamma ξ μ w I ε_ν ε_g N_z N_t N_lam u j| ≤ 2 := by
  have htrap_le : ∀ f : ℝ → ℝ,
      |intervalIntegral.compositeTrapezoidal (fun lam ↦ eilersPeeters (f lam)) 0 1 N_lam| ≤ 1 := by
    intro f
    rw [compositeTrapezoidal_unit_eq_meshStep hN_lam, abs_mul,
      abs_of_nonneg (div_nonneg (meshStep_nonneg N_lam) zero_le_two)]
    have hmid : |∑ l ∈ Finset.Ico 1 N_lam, eilersPeeters (f (meshNode N_lam l))| ≤
        (N_lam : ℝ) - 1 := by
      refine ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ ↦ abs_eilersPeeters_le_one _)).trans_eq ?_
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
        Nat.cast_sub (Nat.succ_le_of_lt hN_lam), Nat.cast_one]
    have hinner : |eilersPeeters (f (meshNode N_lam 0)) +
        2 * (∑ l ∈ Finset.Ico 1 N_lam, eilersPeeters (f (meshNode N_lam l))) +
        eilersPeeters (f (meshNode N_lam N_lam))| ≤ 2 * (N_lam : ℝ) := by
      have h1 := abs_add_le (eilersPeeters (f (meshNode N_lam 0)) +
        2 * (∑ l ∈ Finset.Ico 1 N_lam, eilersPeeters (f (meshNode N_lam l))))
        (eilersPeeters (f (meshNode N_lam N_lam)))
      have h2 := abs_add_le (eilersPeeters (f (meshNode N_lam 0)))
        (2 * (∑ l ∈ Finset.Ico 1 N_lam, eilersPeeters (f (meshNode N_lam l))))
      have h3 : |2 * (∑ l ∈ Finset.Ico 1 N_lam, eilersPeeters (f (meshNode N_lam l)))| =
          2 * |∑ l ∈ Finset.Ico 1 N_lam, eilersPeeters (f (meshNode N_lam l))| := by
        rw [abs_mul, abs_of_pos (zero_lt_two' ℝ)]
      linarith [abs_eilersPeeters_le_one (f (meshNode N_lam 0)),
        abs_eilersPeeters_le_one (f (meshNode N_lam N_lam))]
    exact (mul_le_mul_of_nonneg_left hinner
      (div_nonneg (meshStep_nonneg N_lam) zero_le_two)).trans_eq
      (by have := natCast_mul_meshStep hN_lam; linarith)
  rw [meshStep_div_two_mul_pcGamma_eq_compositeTrapezoidal ξ μ w I ε_ν ε_g N_z N_t hN_lam u j]
  have hleft := htrap_le fun lam ↦
    adimIntensity μ I ε_ν ε_g lam (meshNode N_z j) (spatialTrapSum N_z u j)
  have hright := htrap_le fun lam ↦ adimIntensity μ I ε_ν ε_g lam (meshNode N_z j)
    (spatialTrapSum N_z (pcPredStep ξ μ w I ε_ν ε_g N_z N_t N_lam u) j)
  exact (abs_add_le _ _).trans (by linarith)

private lemma abs_pcSol_le_exp {ξ μ M_w : ℝ} {w I ε_ν ε_g : ℝ → ℝ}
    (hMw_nn : 0 ≤ M_w) (hw_b : ∀ z ∈ Icc 0 1, |w z| ≤ M_w)
    {N_z N_t N_lam n j : ℕ} (hN_t : 0 < N_t) (hN_lam : 0 < N_lam)
    (hj : j ≤ N_z) (hn : n ≤ N_t) :
    |pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j| ≤ Real.exp (|ξ| * M_w) := by
  rw [abs_of_pos (pcSol_pos ξ μ w I ε_ν ε_g N_z N_t N_lam n j), pcSol_eq_exp_sum, Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  have hrw : -(meshStep N_t / 2) * (meshStep N_lam / 2) * ξ * w (meshNode N_z j) *
      (∑ m ∈ Finset.range n,
        pcGamma ξ μ w I ε_ν ε_g N_z N_t N_lam (pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam m) j) =
      -((meshStep N_t / 2) * (ξ * w (meshNode N_z j)) *
        ∑ m ∈ Finset.range n, (meshStep N_lam / 2) *
          pcGamma ξ μ w I ε_ν ε_g N_z N_t N_lam (pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam m) j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hrw, abs_neg, abs_mul, abs_mul,
    abs_of_nonneg (div_nonneg (meshStep_nonneg N_t) zero_le_two)]
  have hsum : |∑ m ∈ Finset.range n, (meshStep N_lam / 2) *
      pcGamma ξ μ w I ε_ν ε_g N_z N_t N_lam (pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam m) j| ≤
      2 * (n : ℝ) := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun m _ ↦ abs_half_pcGamma_le hN_lam _ j)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hw_j : |ξ * w (meshNode N_z j)| ≤ |ξ| * M_w := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw_b _ (meshNode_mem_Icc hj)) (abs_nonneg ξ)
  have hnt_le : (n : ℝ) * meshStep N_t ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (meshStep_nonneg N_t)).trans_eq
      (natCast_mul_meshStep hN_t)
  calc (meshStep N_t / 2) * |ξ * w (meshNode N_z j)| * |∑ m ∈ Finset.range n, _|
      ≤ (meshStep N_t / 2) * (|ξ| * M_w) * (2 * (n : ℝ)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hw_j
          (div_nonneg (meshStep_nonneg N_t) zero_le_two)) hsum (abs_nonneg _) ?_
        exact mul_nonneg (div_nonneg (meshStep_nonneg N_t) zero_le_two)
          (mul_nonneg (abs_nonneg ξ) hMw_nn)
    _ = ((n : ℝ) * meshStep N_t) * (|ξ| * M_w) := by ring
    _ ≤ 1 * (|ξ| * M_w) := mul_le_mul_of_nonneg_right hnt_le (mul_nonneg (abs_nonneg ξ) hMw_nn)
    _ = |ξ| * M_w := one_mul _

private lemma abs_predOnlySol_le_exp {ξ μ M_w : ℝ} {w I ε_ν ε_g : ℝ → ℝ}
    (hMw_nn : 0 ≤ M_w) (hw_b : ∀ z ∈ Icc 0 1, |w z| ≤ M_w)
    {N_z N_t N_lam n j : ℕ} (hN_t : 0 < N_t) (hN_lam : 0 < N_lam)
    (hj : j ≤ N_z) (hn : n ≤ N_t) :
    |predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam n j| ≤ Real.exp (|ξ| * M_w) := by
  rw [abs_of_pos (predOnlySol_pos ξ μ w I ε_ν ε_g N_z N_t N_lam n j), predOnlySol_eq_exp_sum,
    Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  have hrw : -meshStep N_t * meshStep N_lam * ξ * w (meshNode N_z j) *
      (∑ m ∈ Finset.range n, ∑ l ∈ Finset.range N_lam,
        eilersPeeters (pcAlpha μ I ε_ν ε_g N_z N_lam
          (predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam m) j l)) =
      -(meshStep N_t * (ξ * w (meshNode N_z j)) *
        ∑ m ∈ Finset.range n, meshStep N_lam * ∑ l ∈ Finset.range N_lam,
          eilersPeeters (pcAlpha μ I ε_ν ε_g N_z N_lam
            (predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam m) j l)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hrw, abs_neg, abs_mul, abs_mul, abs_of_nonneg (meshStep_nonneg N_t)]
  have hsum : |∑ m ∈ Finset.range n, meshStep N_lam * ∑ l ∈ Finset.range N_lam,
      eilersPeeters (pcAlpha μ I ε_ν ε_g N_z N_lam
        (predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam m) j l)| ≤ n := by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun m _ ↦ abs_sum_pcAlpha_le hN_lam _ j)).trans_eq ?_
    simp
  have hw_j : |ξ * w (meshNode N_z j)| ≤ |ξ| * M_w := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw_b _ (meshNode_mem_Icc hj)) (abs_nonneg ξ)
  have hnt_le : (n : ℝ) * meshStep N_t ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (meshStep_nonneg N_t)).trans_eq
      (natCast_mul_meshStep hN_t)
  calc meshStep N_t * |ξ * w (meshNode N_z j)| * |∑ m ∈ Finset.range n, _|
      ≤ meshStep N_t * (|ξ| * M_w) * (n : ℝ) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hw_j (meshStep_nonneg N_t)) hsum
          (abs_nonneg _) ?_
        exact mul_nonneg (meshStep_nonneg N_t) (mul_nonneg (abs_nonneg ξ) hMw_nn)
    _ = ((n : ℝ) * meshStep N_t) * (|ξ| * M_w) := by ring
    _ ≤ 1 * (|ξ| * M_w) := mul_le_mul_of_nonneg_right hnt_le (mul_nonneg (abs_nonneg ξ) hMw_nn)
    _ = |ξ| * M_w := one_mul _

private lemma abs_spatialLeftSum_mem_Icc {N_z j : ℕ} {u : ℕ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hj : j ≤ N_z) (hu : ∀ r ≤ N_z, |u r| ≤ R) :
    spatialLeftSum N_z u j ∈ Icc (-R) R := by
  have h := abs_spatialLeftSum_sub_le (N_z := N_z) (j := j) (u := u) (v := fun _ ↦ 0) (ε := R)
    fun r hr ↦ by simpa using hu r (hr.le.trans hj)
  simp only [spatialLeftSum_def, Finset.sum_const_zero, mul_zero, sub_zero] at h
  rw [← spatialLeftSum_def] at h
  exact abs_le.mp (h.trans (mul_le_of_le_one_left hR (meshNode_mem_Icc hj).2))

private lemma abs_spatialTrapSum_mem_Icc {N_z j : ℕ} {u : ℕ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hj : j ≤ N_z) (hu : ∀ r ≤ N_z, |u r| ≤ R) :
    spatialTrapSum N_z u j ∈ Icc (-R) R := by
  have h := abs_spatialTrapSum_sub_le (N_z := N_z) (j := j) (u := u) (v := fun _ ↦ 0) (ε := R)
    fun r hr ↦ by simpa using hu r (hr.trans hj)
  have hv0 : spatialTrapSum N_z (fun _ ↦ 0) j = 0 := by simp [spatialTrapSum_def]
  rw [hv0, sub_zero] at h
  exact abs_le.mp (h.trans (mul_le_of_le_one_left hR (meshNode_mem_Icc hj).2))

private lemma IsVIESolution.step_eq_exp {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hw : ContinuousOn w (Icc 0 1)) (hI : ContinuousOn I (Icc 0 1))
    (hε_ν : ContinuousOn ε_ν (Icc 0 1)) (hε_g : ContinuousOn ε_g (Icc 0 1))
    {N_t n : ℕ} (hn : n < N_t) {z : ℝ} (hz : z ∈ Icc 0 1) :
    c z (meshNode N_t (n + 1)) = c z (meshNode N_t n) *
      Real.exp (-ξ * w z * ∫ τ in (meshNode N_t n)..(meshNode N_t (n + 1)),
        wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ)) := by
  let g : ℝ → ℝ := fun τ ↦ wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ)
  have hg_cont : ContinuousOn g (Icc 0 1) :=
    (hc.contDiffOn_rate_time hw hI hε_ν hε_g z hz).continuousOn
  have hn_mem : meshNode N_t n ∈ Icc 0 1 := meshNode_mem_Icc hn.le
  have hn1_mem : meshNode N_t (n + 1) ∈ Icc 0 1 := meshNode_mem_Icc (Nat.succ_le_of_lt hn)
  have hle : meshNode N_t n ≤ meshNode N_t (n + 1) := meshNode_mono N_t (Nat.le_succ n)
  have hint1 : IntervalIntegrable g volume 0 (meshNode N_t n) :=
    (hg_cont.mono (Icc_subset_Icc_right hn_mem.2)).intervalIntegrable_of_Icc hn_mem.1
  have hint2 : IntervalIntegrable g volume (meshNode N_t n) (meshNode N_t (n + 1)) :=
    (hg_cont.mono (Icc_subset_Icc hn_mem.1 hn1_mem.2)).intervalIntegrable_of_Icc hle
  have hsplit : (∫ τ in (0 : ℝ)..(meshNode N_t (n + 1)), g τ) =
      (∫ τ in (0 : ℝ)..(meshNode N_t n), g τ) +
        ∫ τ in (meshNode N_t n)..(meshNode N_t (n + 1)), g τ :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  rw [hc.eq_exp hz hn1_mem, hc.eq_exp hz hn_mem, ← Real.exp_add]
  change Real.exp (-ξ * w z * ∫ τ in (0 : ℝ)..(meshNode N_t (n + 1)), g τ) = _
  rw [hsplit, mul_add]

private def sliceMaxErr (c : ℝ → ℝ → ℝ) (u : ℕ → ℕ → ℝ) (N_z N_t n : ℕ) : ℝ :=
  (Finset.range (N_z + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N_z)) fun j ↦
    |c (meshNode N_z j) (meshNode N_t n) - u n j|

private lemma abs_sub_le_sliceMaxErr (c : ℝ → ℝ → ℝ) (u : ℕ → ℕ → ℝ)
    {N_z N_t n j : ℕ} (hj : j ≤ N_z) :
    |c (meshNode N_z j) (meshNode N_t n) - u n j| ≤ sliceMaxErr c u N_z N_t n :=
  Finset.le_sup' (f := fun r ↦ |c (meshNode N_z r) (meshNode N_t n) - u n r|) (b := j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

private lemma sliceMaxErr_nonneg (c : ℝ → ℝ → ℝ) (u : ℕ → ℕ → ℝ) (N_z N_t n : ℕ) :
    0 ≤ sliceMaxErr c u N_z N_t n :=
  (abs_nonneg _).trans (abs_sub_le_sliceMaxErr c u (Nat.zero_le N_z))

private lemma sliceMaxErr_le_iff {c : ℝ → ℝ → ℝ} {u : ℕ → ℕ → ℝ} {N_z N_t n : ℕ} {B : ℝ} :
    sliceMaxErr c u N_z N_t n ≤ B ↔
      ∀ j ≤ N_z, |c (meshNode N_z j) (meshNode N_t n) - u n j| ≤ B := by
  rw [sliceMaxErr, Finset.sup'_le_iff]
  exact ⟨fun h j hj ↦ h j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),
    fun h j hj ↦ h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))⟩

private lemma sliceMaxErr_zero {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c) {u : ℕ → ℕ → ℝ}
    (hu0 : ∀ j, u 0 j = 1) (N_z N_t : ℕ) :
    sliceMaxErr c u N_z N_t 0 = 0 := by
  refine le_antisymm (sliceMaxErr_le_iff.mpr fun j hj ↦ ?_) (sliceMaxErr_nonneg c u N_z N_t 0)
  rw [meshNode_zero, hc.init (meshNode_mem_Icc hj), hu0 j, sub_self, abs_zero]

private lemma IsVIESolution.exact_mass_mem_Icc {ξ μ M_w R : ℝ} {w I ε_ν ε_g : ℝ → ℝ}
    {c : ℝ → ℝ → ℝ} (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hMw_nn : 0 ≤ M_w) (hw_b : ∀ z ∈ Icc 0 1, |w z| ≤ M_w)
    (hR : Real.exp (|ξ| * M_w) ≤ R) {z τ : ℝ} (hz : z ∈ Icc 0 1) (hτ : τ ∈ Icc 0 1) :
    (∫ ζ in (0 : ℝ)..z, c ζ τ) ∈ Icc (-R) R := by
  have hB_nn : 0 ≤ |ξ| * M_w := mul_nonneg (abs_nonneg ξ) hMw_nn
  have hR_nn : 0 ≤ R := (Real.exp_pos _).le.trans hR
  have hc_b : ∀ ζ ∈ uIoc 0 z, ‖c ζ τ‖ ≤ R := fun ζ hζ ↦ by
    rw [uIoc_of_le hz.1] at hζ
    have hζ_cc : ζ ∈ Icc 0 1 := ⟨hζ.1.le, hζ.2.trans hz.2⟩
    rw [Real.norm_eq_abs, abs_of_pos (hc.pos hζ_cc hτ)]
    refine ((hc.exp_bounds hζ_cc hτ).2.trans (Real.exp_le_exp.mpr ?_)).trans hR
    calc |ξ * w ζ| * τ ≤ (|ξ| * M_w) * 1 := by
          refine mul_le_mul ?_ hτ.2 hτ.1 hB_nn
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw_b ζ hζ_cc) (abs_nonneg ξ)
      _ = |ξ| * M_w := mul_one _
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hc_b
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hz.1] at hnorm
  exact abs_le.mp (hnorm.trans (mul_le_of_le_one_right hR_nn hz.2))

private lemma single_panel_wavelengthRate_integral_le
    (μ : ℝ) (I ε_ν ε_g : ℝ → ℝ) (c : ℝ → ℝ → ℝ) (z : ℝ) (N_t m : ℕ) :
    |∫ τ in (meshNode N_t m)..(meshNode N_t (m + 1)),
      wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ)| ≤ meshStep N_t := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := meshNode N_t m) (b := meshNode N_t (m + 1)) (C := 1)
    (f := fun τ ↦ wavelengthRate μ I ε_ν ε_g z (∫ ζ in (0 : ℝ)..z, c ζ τ))
    (fun τ _ ↦ by simpa only [Real.norm_eq_abs] using abs_wavelengthRate_le_one _ _ _ _ _ _)
  have hsub_t : meshNode N_t (m + 1) - meshNode N_t m = meshStep N_t := by
    rw [meshNode_succ, add_sub_cancel_left]
  rw [Real.norm_eq_abs, hsub_t, abs_of_nonneg (meshStep_nonneg N_t), one_mul] at h
  exact h

/-! ### 3. Single-Step Predictor Error Lemma and First-Order Solo Predictor Convergence -/

private lemma exists_pcPredStep_single_step_bound
    {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hw : ContDiffOn ℝ 1 w (Icc 0 1)) (hI : ContDiffOn ℝ 1 I (Icc 0 1))
    (hε_ν : ContDiffOn ℝ 1 ε_ν (Icc 0 1)) (hε_g : ContDiffOn ℝ 1 ε_g (Icc 0 1))
    {M_w : ℝ} (hMw_nn : 0 ≤ M_w) (hw_b : ∀ z ∈ Icc 0 1, |w z| ≤ M_w) :
    let R_u := Real.exp (|ξ| * M_w)
    ∃ K₁ ≥ 0, ∃ C₁ ≥ 0,
      ∀ {N_z N_t N_lam : ℕ}, 0 < N_z → 0 < N_t → 0 < N_lam →
        ∀ {n : ℕ}, n < N_t → ∀ {v : ℕ → ℝ}, (∀ r ≤ N_z, |v r| ≤ R_u) →
          ∀ {E : ℝ}, 0 ≤ E →
            (∀ r ≤ N_z, |c (meshNode N_z r) (meshNode N_t n) - v r| ≤ E) →
            ∀ j ≤ N_z,
              |c (meshNode N_z j) (meshNode N_t (n + 1)) -
                pcPredStep ξ μ w I ε_ν ε_g N_z N_t N_lam v j| ≤
                (1 + K₁ * meshStep N_t) * E +
                  C₁ * meshStep N_t * (meshStep N_z + meshStep N_t + meshStep N_lam) := by
  intro R_u
  let B_max : ℝ := |ξ| * M_w
  have hB_nn : 0 ≤ B_max := mul_nonneg (abs_nonneg ξ) hMw_nn
  have hRu_nn : 0 ≤ R_u := (Real.exp_pos B_max).le
  obtain ⟨C_t1, hCt1_nn, hCt1⟩ := hc.exists_abs_temporal_integral_sub_leftEndpoint_le
    hw.continuousOn hI.continuousOn hε_ν.continuousOn hε_g.continuousOn
  obtain ⟨C_lam1, hClam1_nn, hClam1⟩ :=
    exists_abs_wavelengthRate_sub_compositeLeftEndpointSum_le μ R_u hI hε_ν hε_g
  obtain ⟨L_m1, hLm1_nn, hLm1⟩ := exists_compositeLeftEndpointSum_eilersPeeters_lipschitz_m
    μ R_u hI.continuousOn hε_ν.continuousOn hε_g.continuousOn
  obtain ⟨C_z1, hCz1_nn, hCz1⟩ := hc.exists_abs_spatial_integral_sub_spatialLeftSum_le
    hw hI.continuousOn hε_ν.continuousOn hε_g.continuousOn
  let K₁ : ℝ := Real.exp B_max * B_max + R_u * Real.exp B_max * B_max * L_m1
  let C_max : ℝ := max (L_m1 * C_z1) (max C_t1 C_lam1)
  have hCmax_nn : 0 ≤ C_max := le_trans (mul_nonneg hLm1_nn hCz1_nn) (le_max_left _ _)
  let C₁ : ℝ := R_u * Real.exp B_max * B_max * C_max
  refine ⟨K₁, by positivity, C₁, by positivity, ?_⟩
  intro N_z N_t N_lam hNz hNt hN_lam n hn v hv_b E hE_nn hv_err j hj
  have hz_mem : meshNode N_z j ∈ Icc 0 1 := meshNode_mem_Icc hj
  have htn_mem : meshNode N_t n ∈ Icc 0 1 := meshNode_mem_Icc hn.le
  have hht_nn : 0 ≤ meshStep N_t := meshStep_nonneg N_t
  have hht_le : meshStep N_t ≤ 1 := meshStep_le_one hNt
  let a : ℝ := -ξ * w (meshNode N_z j) * ∫ τ in (meshNode N_t n)..(meshNode N_t (n + 1)),
    wavelengthRate μ I ε_ν ε_g (meshNode N_z j) (∫ ζ in (0 : ℝ)..(meshNode N_z j), c ζ τ)
  let Q_left : ℝ → ℝ := fun m ↦ Quadrature.compositeLeftEndpointSum
    (fun lam ↦ eilersPeeters (adimIntensity μ I ε_ν ε_g lam (meshNode N_z j) m)) 0 1 N_lam
  let b : ℝ := -meshStep N_t * ξ * w (meshNode N_z j) * Q_left (spatialLeftSum N_z v j)
  have hstep_c := hc.step_eq_exp hw.continuousOn hI.continuousOn hε_ν.continuousOn
    hε_g.continuousOn hn hz_mem
  have hstep_p := pcPredStep_eq_exp_compositeLeftEndpointSum ξ μ w I ε_ν ε_g N_z N_t hN_lam v j
  rw [hstep_c, hstep_p]
  change |c (meshNode N_z j) (meshNode N_t n) * Real.exp a - v j * Real.exp b| ≤ _
  have hw_j : |ξ * w (meshNode N_z j)| ≤ B_max := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw_b _ hz_mem) (abs_nonneg ξ)
  have hint_b := single_panel_wavelengthRate_integral_le μ I ε_ν ε_g c (meshNode N_z j) N_t n
  have ha_le : |a| ≤ B_max * meshStep N_t := by
    dsimp only [a]; rw [show -ξ * w (meshNode N_z j) = -(ξ * w (meshNode N_z j)) by ring,
      neg_mul, abs_neg, abs_mul]
    exact mul_le_mul hw_j hint_b (abs_nonneg _) hB_nn
  have hb_le : |b| ≤ B_max := by
    have hQ_b : |Q_left (spatialLeftSum N_z v j)| ≤ 1 := by
      dsimp only [Q_left]
      rw [← meshStep_mul_sum_pcAlpha_eq_compositeLeftEndpointSum μ I ε_ν ε_g N_z hN_lam v j]
      exact abs_sum_pcAlpha_le hN_lam v j
    have hb_step : |b| ≤ B_max * meshStep N_t := by
      dsimp only [b]
      rw [show -meshStep N_t * ξ * w (meshNode N_z j) =
        -(meshStep N_t * (ξ * w (meshNode N_z j))) by ring,
        neg_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg hht_nn]
      calc meshStep N_t * |ξ * w (meshNode N_z j)| * |Q_left (spatialLeftSum N_z v j)|
          ≤ meshStep N_t * B_max * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw_j hht_nn) hQ_b (abs_nonneg _) (by positivity)
        _ = B_max * meshStep N_t := by ring
    exact hb_step.trans (mul_le_of_le_one_right hB_nn hht_le)
  have hm_exact_mem : (∫ ζ in (0 : ℝ)..(meshNode N_z j), c ζ (meshNode N_t n)) ∈ Icc (-R_u) R_u :=
    hc.exact_mass_mem_Icc hMw_nn hw_b le_rfl hz_mem htn_mem
  have hm_disc_mem : spatialLeftSum N_z v j ∈ Icc (-R_u) R_u :=
    abs_spatialLeftSum_mem_Icc hRu_nn hj hv_b
  let m_n : ℝ := ∫ ζ in (0 : ℝ)..(meshNode N_z j), c ζ (meshNode N_t n)
  have herr_quad : |wavelengthRate μ I ε_ν ε_g (meshNode N_z j) m_n -
      Q_left (spatialLeftSum N_z v j)| ≤
      C_lam1 * meshStep N_lam + L_m1 * (C_z1 * meshStep N_z + E) := by
    have h1 := hClam1 N_lam hN_lam (meshNode N_z j) hz_mem m_n hm_exact_mem
    have h2 := hLm1 N_lam (meshNode N_z j) hz_mem m_n hm_exact_mem (spatialLeftSum N_z v j)
      hm_disc_mem
    have h3 := hCz1 N_z hNz j hj (meshNode N_t n) htn_mem
    have h4 : |spatialLeftSum N_z (fun r ↦ c (meshNode N_z r) (meshNode N_t n)) j -
        spatialLeftSum N_z v j| ≤ E :=
      (abs_spatialLeftSum_sub_le fun r hr ↦ hv_err r (hr.le.trans hj)).trans
        (mul_le_of_le_one_left hE_nn hz_mem.2)
    have hm_diff : |m_n - spatialLeftSum N_z v j| ≤ C_z1 * meshStep N_z + E :=
      (abs_sub_le m_n (spatialLeftSum N_z (fun r ↦ c (meshNode N_z r) (meshNode N_t n)) j)
        (spatialLeftSum N_z v j)).trans (add_le_add h3 h4)
    calc |wavelengthRate μ I ε_ν ε_g (meshNode N_z j) m_n - Q_left (spatialLeftSum N_z v j)|
        ≤ |wavelengthRate μ I ε_ν ε_g (meshNode N_z j) m_n - Q_left m_n| +
            |Q_left m_n - Q_left (spatialLeftSum N_z v j)| := abs_sub_le _ _ _
      _ ≤ C_lam1 * meshStep N_lam + L_m1 * |m_n - spatialLeftSum N_z v j| := add_le_add h1 h2
      _ ≤ C_lam1 * meshStep N_lam + L_m1 * (C_z1 * meshStep N_z + E) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hm_diff hLm1_nn)
  have hab_diff : |a - b| ≤ B_max * meshStep N_t *
      (L_m1 * E + C_max * (meshStep N_z + meshStep N_t + meshStep N_lam)) := by
    have hfactor : a - b = -(ξ * w (meshNode N_z j)) *
        (((∫ τ in (meshNode N_t n)..(meshNode N_t (n + 1)),
            wavelengthRate μ I ε_ν ε_g (meshNode N_z j)
              (∫ ζ in (0 : ℝ)..(meshNode N_z j), c ζ τ)) -
          meshStep N_t * wavelengthRate μ I ε_ν ε_g (meshNode N_z j) m_n) +
          meshStep N_t * (wavelengthRate μ I ε_ν ε_g (meshNode N_z j) m_n -
            Q_left (spatialLeftSum N_z v j))) := by
      dsimp only [a, b, m_n]; ring
    rw [hfactor, neg_mul, abs_neg, abs_mul]
    have ht_err := hCt1 N_t hNt n hn (meshNode N_z j) hz_mem
    have hinner : |((∫ τ in (meshNode N_t n)..(meshNode N_t (n + 1)),
          wavelengthRate μ I ε_ν ε_g (meshNode N_z j)
            (∫ ζ in (0 : ℝ)..(meshNode N_z j), c ζ τ)) -
        meshStep N_t * wavelengthRate μ I ε_ν ε_g (meshNode N_z j) m_n) +
        meshStep N_t * (wavelengthRate μ I ε_ν ε_g (meshNode N_z j) m_n -
          Q_left (spatialLeftSum N_z v j))| ≤
        meshStep N_t * (L_m1 * E + C_max * (meshStep N_z + meshStep N_t + meshStep N_lam)) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hht_nn]
      have hsum_step := add_le_add ht_err (mul_le_mul_of_nonneg_left herr_quad hht_nn)
      refine hsum_step.trans ?_
      have h1 : (L_m1 * C_z1) * meshStep N_z ≤ C_max * meshStep N_z :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (meshStep_nonneg N_z)
      have h2 : C_t1 * meshStep N_t ≤ C_max * meshStep N_t :=
        mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) hht_nn
      have h3 : C_lam1 * meshStep N_lam ≤ C_max * meshStep N_lam :=
        mul_le_mul_of_nonneg_right (le_trans (le_max_right _ _) (le_max_right _ _))
          (meshStep_nonneg N_lam)
      have hlin : L_m1 * E + (L_m1 * C_z1) * meshStep N_z + C_t1 * meshStep N_t +
          C_lam1 * meshStep N_lam ≤
          L_m1 * E + C_max * (meshStep N_z + meshStep N_t + meshStep N_lam) := by linarith
      calc C_t1 * meshStep N_t ^ 2 +
            meshStep N_t * (C_lam1 * meshStep N_lam + L_m1 * (C_z1 * meshStep N_z + E))
          = meshStep N_t * (L_m1 * E + (L_m1 * C_z1) * meshStep N_z + C_t1 * meshStep N_t +
              C_lam1 * meshStep N_lam) := by ring
        _ ≤ meshStep N_t * (L_m1 * E + C_max * (meshStep N_z + meshStep N_t + meshStep N_lam)) :=
            mul_le_mul_of_nonneg_left hlin hht_nn
    exact (mul_le_mul hw_j hinner (abs_nonneg _) hB_nn).trans_eq (by ring)
  refine (abs_exp_mul_sub_le (mul_nonneg hB_nn hht_nn)
    (mul_le_of_le_one_right hB_nn hht_le) ha_le hb_le (hv_b j hj)).trans ?_
  have he_le : (1 + Real.exp B_max * (B_max * meshStep N_t)) *
      |c (meshNode N_z j) (meshNode N_t n) - v j| ≤
      (1 + Real.exp B_max * (B_max * meshStep N_t)) * E :=
    mul_le_mul_of_nonneg_left (hv_err j hj) (by positivity)
  have hab_le := mul_le_mul_of_nonneg_left hab_diff (mul_nonneg hRu_nn (Real.exp_pos B_max).le)
  refine (add_le_add he_le hab_le).trans_eq ?_
  dsimp only [K₁, C₁]; ring

/-- **First-order global convergence of the solo predictor (`predOnlySol`)** for Volterra solutions:
when $w, I, \varepsilon_\nu, \varepsilon_g$ are $C^1$ on $[0, 1]$, `predOnlySol` converges globally
on $[0, 1]^2$ with uniform error bound $\Theta (\Delta z + \Delta t + \Delta\lambda)$. -/
theorem IsVIESolution.exists_predOnlySol_linear_error_bound
    {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hw : ContDiffOn ℝ 1 w (Icc 0 1)) (hI : ContDiffOn ℝ 1 I (Icc 0 1))
    (hε_ν : ContDiffOn ℝ 1 ε_ν (Icc 0 1)) (hε_g : ContDiffOn ℝ 1 ε_g (Icc 0 1)) :
    ∃ Θ > 0, ∀ N_z > 0, ∀ N_t > 0, ∀ N_lam > 0, ∀ j ≤ N_z, ∀ n ≤ N_t,
      |c (meshNode N_z j) (meshNode N_t n) -
        predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam n j| ≤
        Θ * (meshStep N_z + meshStep N_t + meshStep N_lam) := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hw.continuousOn.abs
  let M_w : ℝ := |w x₀|
  have hMw_nn : 0 ≤ M_w := abs_nonneg _
  obtain ⟨K₁, hK₁_nn, C₁, hC₁_nn, hstep₁⟩ :=
    exists_pcPredStep_single_step_bound hc hw hI hε_ν hε_g hMw_nn hx₀
  let Θ : ℝ := Real.exp K₁ * C₁ + 1
  refine ⟨Θ, by positivity, fun N_z hNz N_t hNt N_lam hN_lam j hj n hn ↦ ?_⟩
  let u := predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam
  let e : ℕ → ℝ := sliceMaxErr c u N_z N_t
  let δ : ℝ := C₁ * (meshStep N_z + meshStep N_t + meshStep N_lam)
  have hδ_nn : 0 ≤ δ := mul_nonneg hC₁_nn
    (add_nonneg (add_nonneg (meshStep_nonneg N_z) (meshStep_nonneg N_t)) (meshStep_nonneg N_lam))
  have he_step : ∀ m < N_t, e (m + 1) ≤ (1 + K₁ * meshStep N_t) * e m + meshStep N_t * δ := by
    intro m hm
    refine sliceMaxErr_le_iff.mpr fun r hr ↦ ?_
    have hv_b : ∀ s ≤ N_z, |u m s| ≤ Real.exp (|ξ| * M_w) :=
      fun s hs ↦ abs_predOnlySol_le_exp hMw_nn hx₀ hNt hN_lam hs hm.le
    dsimp only [u]; rw [predOnlySol_succ]
    refine (hstep₁ hNz hNt hN_lam hm hv_b (sliceMaxErr_nonneg c u N_z N_t m)
      (fun s hs ↦ abs_sub_le_sliceMaxErr c u hs) r hr).trans_eq ?_
    dsimp only [δ]; ring
  have he_bound := bounded_discrete_gronwall (natCast_mul_meshStep hNt) (meshStep_nonneg N_t)
    hK₁_nn hδ_nn (sliceMaxErr_zero hc (fun _ ↦ predOnlySol_zero ..) N_z N_t).le he_step n hn
  refine (abs_sub_le_sliceMaxErr c u hj).trans (he_bound.trans ?_)
  have hs_nn : 0 ≤ meshStep N_z + meshStep N_t + meshStep N_lam :=
    add_nonneg (add_nonneg (meshStep_nonneg N_z) (meshStep_nonneg N_t)) (meshStep_nonneg N_lam)
  calc Real.exp K₁ * δ
      = (Real.exp K₁ * C₁) * (meshStep N_z + meshStep N_t + meshStep N_lam) := by
        dsimp only [δ]; ring
    _ ≤ Θ * (meshStep N_z + meshStep N_t + meshStep N_lam) :=
        mul_le_mul_of_nonneg_right (by dsimp only [Θ]; linarith) hs_nn

/-- **First-order global convergence of the solo predictor (`predOnlySol`)** for classical PDE
solutions under $C^1$ regularity on $[0, 1]$. -/
theorem IsContinuousSolution.exists_predOnlySol_linear_error_bound
    {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsContinuousSolution ξ μ w I ε_ν ε_g c)
    (hw : ContDiffOn ℝ 1 w (Icc 0 1)) (hI : ContDiffOn ℝ 1 I (Icc 0 1))
    (hε_ν : ContDiffOn ℝ 1 ε_ν (Icc 0 1)) (hε_g : ContDiffOn ℝ 1 ε_g (Icc 0 1)) :
    ∃ Θ > 0, ∀ N_z > 0, ∀ N_t > 0, ∀ N_lam > 0, ∀ j ≤ N_z, ∀ n ≤ N_t,
      |c (meshNode N_z j) (meshNode N_t n) -
        predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam n j| ≤
        Θ * (meshStep N_z + meshStep N_t + meshStep N_lam) :=
  ((isContinuousSolution_iff_isVIESolution hI.continuousOn hε_ν.continuousOn
    hε_g.continuousOn).mp hc).exists_predOnlySol_linear_error_bound hw hI hε_ν hε_g

/-- Maximum-norm formulation of first-order global convergence for `predOnlySol`. -/
theorem IsContinuousSolution.exists_maxGlobalDiscError_predOnlySol_le
    {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsContinuousSolution ξ μ w I ε_ν ε_g c)
    (hw : ContDiffOn ℝ 1 w (Icc 0 1)) (hI : ContDiffOn ℝ 1 I (Icc 0 1))
    (hε_ν : ContDiffOn ℝ 1 ε_ν (Icc 0 1)) (hε_g : ContDiffOn ℝ 1 ε_g (Icc 0 1)) :
    ∃ Θ > 0, ∀ N_z > 0, ∀ N_t > 0, ∀ N_lam > 0,
      maxGlobalDiscError c (predOnlySol ξ μ w I ε_ν ε_g N_z N_t N_lam) N_z N_t ≤
        Θ * (meshStep N_z + meshStep N_t + meshStep N_lam) := by
  obtain ⟨Θ, hΘ, hbound⟩ := hc.exists_predOnlySol_linear_error_bound hw hI hε_ν hε_g
  exact ⟨Θ, hΘ, fun N_z hNz N_t hNt N_lam hNl ↦
    maxGlobalDiscError_le_iff.mpr (hbound N_z hNz N_t hNt N_lam hNl)⟩

/-! ### 4. Repaired Second-Order Global Convergence of the Predictor–Corrector Scheme -/

private lemma abs_pcPredStep_le_exp_two {ξ μ M_w : ℝ} {w I ε_ν ε_g : ℝ → ℝ}
    (hMw_nn : 0 ≤ M_w) (hw_b : ∀ z ∈ Icc 0 1, |w z| ≤ M_w)
    {N_z N_t N_lam r : ℕ} (hNt : 0 < N_t) (hN_lam : 0 < N_lam) (hr : r ≤ N_z)
    {v : ℕ → ℝ} (hv_b : ∀ s ≤ N_z, |v s| ≤ Real.exp (|ξ| * M_w)) :
    |pcPredStep ξ μ w I ε_ν ε_g N_z N_t N_lam v r| ≤ Real.exp (2 * (|ξ| * M_w)) := by
  let B_max : ℝ := |ξ| * M_w
  have hB_nn : 0 ≤ B_max := mul_nonneg (abs_nonneg ξ) hMw_nn
  have hht_nn : 0 ≤ meshStep N_t := meshStep_nonneg N_t
  have hht_le : meshStep N_t ≤ 1 := meshStep_le_one hNt
  rw [pcPredStep_def, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_p : Real.exp (-meshStep N_t * meshStep N_lam * ξ * w (meshNode N_z r) *
      ∑ l ∈ Finset.range N_lam, eilersPeeters (pcAlpha μ I ε_ν ε_g N_z N_lam v r l)) ≤
      Real.exp B_max := by
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    have hrw : -meshStep N_t * meshStep N_lam * ξ * w (meshNode N_z r) *
        ∑ l ∈ Finset.range N_lam, eilersPeeters (pcAlpha μ I ε_ν ε_g N_z N_lam v r l) =
        -(meshStep N_t * (ξ * w (meshNode N_z r)) *
          (meshStep N_lam * ∑ l ∈ Finset.range N_lam,
            eilersPeeters (pcAlpha μ I ε_ν ε_g N_z N_lam v r l))) := by ring
    rw [hrw, abs_neg, abs_mul, abs_mul, abs_of_nonneg hht_nn]
    have hw_r : |ξ * w (meshNode N_z r)| ≤ B_max := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw_b _ (meshNode_mem_Icc hr)) (abs_nonneg ξ)
    calc meshStep N_t * |ξ * w (meshNode N_z r)| * |meshStep N_lam * _|
        ≤ 1 * B_max * 1 := mul_le_mul (mul_le_mul hht_le hw_r (abs_nonneg _) zero_le_one)
          (abs_sum_pcAlpha_le hN_lam v r) (abs_nonneg _) (by linarith [hB_nn])
      _ = B_max := by ring
  calc |v r| * Real.exp _ ≤ Real.exp B_max * Real.exp B_max :=
        mul_le_mul (hv_b r hr) hexp_p (Real.exp_pos _).le (Real.exp_pos B_max).le
    _ = Real.exp (2 * B_max) := by rw [← Real.exp_add]; congr 1; ring

private lemma step_sq_dominates_linear (N_z N_t N_lam : ℕ) :
    meshStep N_t * (meshStep N_z + meshStep N_t + meshStep N_lam) ≤
      2 * (meshStep N_z ^ 2 + meshStep N_t ^ 2 + meshStep N_lam ^ 2) := by
  have hsq : 2 * (meshStep N_z ^ 2 + meshStep N_t ^ 2 + meshStep N_lam ^ 2) -
      meshStep N_t * (meshStep N_z + meshStep N_t + meshStep N_lam) =
      (meshStep N_t / 2 - meshStep N_z) ^ 2 + (meshStep N_t / 2 - meshStep N_lam) ^ 2 +
        meshStep N_t ^ 2 / 2 + meshStep N_z ^ 2 + meshStep N_lam ^ 2 := by ring
  have hnn : 0 ≤ (meshStep N_t / 2 - meshStep N_z) ^ 2 + (meshStep N_t / 2 - meshStep N_lam) ^ 2 +
      meshStep N_t ^ 2 / 2 + meshStep N_z ^ 2 + meshStep N_lam ^ 2 := by positivity
  linarith

private lemma exists_pcStep_single_step_bound
    {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hw : ContDiffOn ℝ 2 w (Icc 0 1)) (hI : ContDiffOn ℝ 2 I (Icc 0 1))
    (hε_ν : ContDiffOn ℝ 2 ε_ν (Icc 0 1)) (hε_g : ContDiffOn ℝ 2 ε_g (Icc 0 1))
    {M_w : ℝ} (hMw_nn : 0 ≤ M_w) (hw_b : ∀ z ∈ Icc 0 1, |w z| ≤ M_w) :
    let R_u := Real.exp (|ξ| * M_w)
    ∃ K₂ ≥ 0, ∃ C₂ ≥ 0,
      ∀ {N_z N_t N_lam : ℕ}, 0 < N_z → 0 < N_t → 0 < N_lam →
        ∀ {m : ℕ}, m < N_t → ∀ {v : ℕ → ℝ}, (∀ r ≤ N_z, |v r| ≤ R_u) →
          ∀ {E : ℝ}, 0 ≤ E →
            (∀ r ≤ N_z, |c (meshNode N_z r) (meshNode N_t m) - v r| ≤ E) →
            ∀ r ≤ N_z,
              |c (meshNode N_z r) (meshNode N_t (m + 1)) -
                pcStep ξ μ w I ε_ν ε_g N_z N_t N_lam v r| ≤
                (1 + K₂ * meshStep N_t) * E +
                  C₂ * meshStep N_t *
                    (meshStep N_z ^ 2 + meshStep N_t ^ 2 + meshStep N_lam ^ 2) := by
  intro R_u
  let B_max : ℝ := |ξ| * M_w
  have hB_nn : 0 ≤ B_max := mul_nonneg (abs_nonneg ξ) hMw_nn
  let R_all : ℝ := Real.exp (2 * B_max)
  have hRu_nn : 0 ≤ R_u := (Real.exp_pos B_max).le
  have hRall_nn : 0 ≤ R_all := (Real.exp_pos (2 * B_max)).le
  have hRu_le_Rall : R_u ≤ R_all := Real.exp_le_exp.mpr (by linarith)
  obtain ⟨K₁, hK₁_nn, C₁, hC₁_nn, hstep₁⟩ := exists_pcPredStep_single_step_bound hc
    (hw.of_le (by norm_num)) (hI.of_le (by norm_num)) (hε_ν.of_le (by norm_num))
    (hε_g.of_le (by norm_num)) hMw_nn hw_b
  obtain ⟨C_t, hCt_nn, hCt⟩ := hc.exists_abs_temporal_integral_sub_trapezoidal_le
    hw.continuousOn hI.continuousOn hε_ν.continuousOn hε_g.continuousOn
  obtain ⟨C_lam, hClam_nn, hClam⟩ :=
    exists_abs_wavelengthRate_sub_compositeTrapezoidal_le μ R_all hI hε_ν hε_g
  obtain ⟨L_m, hLm_nn, hLm⟩ := exists_compositeTrapezoidal_eilersPeeters_lipschitz_m
    μ R_all hI.continuousOn hε_ν.continuousOn hε_g.continuousOn
  obtain ⟨C_z, hCz_nn, hCz⟩ := hc.exists_abs_spatial_integral_sub_spatialTrapSum_le
    hw hI.continuousOn hε_ν.continuousOn hε_g.continuousOn
  let K₂ : ℝ := Real.exp B_max * B_max + R_u * Real.exp B_max * B_max * (L_m * (2 + K₁) / 2)
  let C_loc : ℝ := C_t + C_lam + L_m * C_z + L_m * C₁
  let C₂ : ℝ := R_u * Real.exp B_max * B_max * C_loc
  refine ⟨K₂, by positivity, C₂, by positivity, ?_⟩
  intro N_z N_t N_lam hNz hNt hN_lam m hm v hv_b E hE_nn hv_err r hr
  let σ₂ : ℝ := meshStep N_z ^ 2 + meshStep N_t ^ 2 + meshStep N_lam ^ 2
  have hht_nn : 0 ≤ meshStep N_t := meshStep_nonneg N_t
  have hht_le : meshStep N_t ≤ 1 := meshStep_le_one hNt
  have htm_mem : meshNode N_t m ∈ Icc 0 1 := meshNode_mem_Icc hm.le
  have htm1_mem : meshNode N_t (m + 1) ∈ Icc 0 1 := meshNode_mem_Icc (Nat.succ_le_of_lt hm)
  have hzr_mem : meshNode N_z r ∈ Icc 0 1 := meshNode_mem_Icc hr
  have hw_r : |ξ * w (meshNode N_z r)| ≤ B_max := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw_b _ hzr_mem) (abs_nonneg ξ)
  let p_m : ℕ → ℝ := pcPredStep ξ μ w I ε_ν ε_g N_z N_t N_lam v
  have hp_b : ∀ s ≤ N_z, |p_m s| ≤ R_all :=
    fun s hs ↦ abs_pcPredStep_le_exp_two hMw_nn hw_b hNt hN_lam hs hv_b
  let E_pred : ℝ := (1 + K₁) * E + 2 * C₁ * σ₂
  have hp_err : ∀ s ≤ N_z, |c (meshNode N_z s) (meshNode N_t (m + 1)) - p_m s| ≤ E_pred := by
    intro s hs
    refine (hstep₁ hNz hNt hN_lam hm hv_b hE_nn hv_err s hs).trans ?_
    have h1 : (1 + K₁ * meshStep N_t) * E ≤ (1 + K₁) * E :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_of_le_one_right hK₁_nn hht_le)) hE_nn
    have h2c : C₁ * (meshStep N_t * (meshStep N_z + meshStep N_t + meshStep N_lam)) ≤
        C₁ * (2 * σ₂) := mul_le_mul_of_nonneg_left (step_sq_dominates_linear N_z N_t N_lam) hC₁_nn
    dsimp only [E_pred]; linarith
  let Q_trap : ℝ → ℝ := fun mass ↦ intervalIntegral.compositeTrapezoidal
    (fun lam ↦ eilersPeeters (adimIntensity μ I ε_ν ε_g lam (meshNode N_z r) mass)) 0 1 N_lam
  let a : ℝ := -ξ * w (meshNode N_z r) * ∫ τ in (meshNode N_t m)..(meshNode N_t (m + 1)),
    wavelengthRate μ I ε_ν ε_g (meshNode N_z r) (∫ ζ in (0 : ℝ)..(meshNode N_z r), c ζ τ)
  let b : ℝ := -(meshStep N_t / 2) * ξ * w (meshNode N_z r) *
    (Q_trap (spatialTrapSum N_z v r) + Q_trap (spatialTrapSum N_z p_m r))
  rw [hc.step_eq_exp hw.continuousOn hI.continuousOn hε_ν.continuousOn hε_g.continuousOn hm hzr_mem,
    pcStep_eq_exp_compositeTrapezoidal ξ μ w I ε_ν ε_g N_z N_t hN_lam v r]
  change |c (meshNode N_z r) (meshNode N_t m) * Real.exp a - v r * Real.exp b| ≤ _
  have hint_b := single_panel_wavelengthRate_integral_le μ I ε_ν ε_g c (meshNode N_z r) N_t m
  have ha_le : |a| ≤ B_max * meshStep N_t := by
    dsimp only [a]; rw [show -ξ * w (meshNode N_z r) = -(ξ * w (meshNode N_z r)) by ring,
      neg_mul, abs_neg, abs_mul]
    exact mul_le_mul hw_r hint_b (abs_nonneg _) hB_nn
  have hb_le : |b| ≤ B_max := by
    have hQsum : |Q_trap (spatialTrapSum N_z v r) + Q_trap (spatialTrapSum N_z p_m r)| ≤ 2 := by
      dsimp only [Q_trap, p_m]
      rw [← meshStep_div_two_mul_pcGamma_eq_compositeTrapezoidal ξ μ w I ε_ν ε_g N_z N_t hN_lam
        v r]
      exact abs_half_pcGamma_le hN_lam v r
    have hb_step : |b| ≤ B_max * meshStep N_t := by
      dsimp only [b]
      rw [show -(meshStep N_t / 2) * ξ * w (meshNode N_z r) =
        -((meshStep N_t / 2) * (ξ * w (meshNode N_z r))) by ring,
        neg_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hht_nn zero_le_two)]
      calc (meshStep N_t / 2) * |ξ * w (meshNode N_z r)| * |Q_trap _ + Q_trap _|
          ≤ (meshStep N_t / 2) * B_max * 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw_r (div_nonneg hht_nn zero_le_two)) hQsum
              (abs_nonneg _) (by positivity)
        _ = B_max * meshStep N_t := by ring
    exact hb_step.trans (mul_le_of_le_one_right hB_nn hht_le)
  have hend_err : ∀ (t_val : ℝ) (ht_mem : t_val ∈ Icc 0 1) (v_vec : ℕ → ℝ)
      (hv_all : ∀ s ≤ N_z, |v_vec s| ≤ R_all) (E_v : ℝ) (hEv_nn : 0 ≤ E_v)
      (hv_e : ∀ s ≤ N_z, |c (meshNode N_z s) t_val - v_vec s| ≤ E_v),
      |wavelengthRate μ I ε_ν ε_g (meshNode N_z r) (∫ ζ in (0 : ℝ)..(meshNode N_z r), c ζ t_val) -
        Q_trap (spatialTrapSum N_z v_vec r)| ≤
        C_lam * meshStep N_lam ^ 2 + L_m * (C_z * meshStep N_z ^ 2 + E_v) := by
    intro t_val ht_mem v_vec hv_all E_v hEv_nn hv_e
    let m_exact : ℝ := ∫ ζ in (0 : ℝ)..(meshNode N_z r), c ζ t_val
    have hm_ex_mem := hc.exact_mass_mem_Icc hMw_nn hw_b hRu_le_Rall hzr_mem ht_mem
    have hm_v_mem := abs_spatialTrapSum_mem_Icc hRall_nn hr hv_all
    have h1 := hClam N_lam hN_lam (meshNode N_z r) hzr_mem m_exact hm_ex_mem
    have h2 := hLm N_lam (meshNode N_z r) hzr_mem m_exact hm_ex_mem
      (spatialTrapSum N_z v_vec r) hm_v_mem
    have h3 := hCz N_z hNz r hr t_val ht_mem
    have h4 : |spatialTrapSum N_z (fun s ↦ c (meshNode N_z s) t_val) r -
        spatialTrapSum N_z v_vec r| ≤ E_v :=
      (abs_spatialTrapSum_sub_le fun s hs ↦ hv_e s (hs.trans hr)).trans
        (mul_le_of_le_one_left hEv_nn hzr_mem.2)
    have hm_diff : |m_exact - spatialTrapSum N_z v_vec r| ≤ C_z * meshStep N_z ^ 2 + E_v :=
      (abs_sub_le m_exact (spatialTrapSum N_z (fun s ↦ c (meshNode N_z s) t_val) r)
        (spatialTrapSum N_z v_vec r)).trans (add_le_add h3 h4)
    calc |wavelengthRate μ I ε_ν ε_g (meshNode N_z r) m_exact - Q_trap (spatialTrapSum N_z v_vec r)|
        ≤ |wavelengthRate μ I ε_ν ε_g (meshNode N_z r) m_exact - Q_trap m_exact| +
            |Q_trap m_exact - Q_trap (spatialTrapSum N_z v_vec r)| := abs_sub_le _ _ _
      _ ≤ C_lam * meshStep N_lam ^ 2 + L_m * |m_exact - spatialTrapSum N_z v_vec r| :=
          add_le_add h1 h2
      _ ≤ C_lam * meshStep N_lam ^ 2 + L_m * (C_z * meshStep N_z ^ 2 + E_v) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hm_diff hLm_nn)
  have herr_left := hend_err (meshNode N_t m) htm_mem v
    (fun s hs ↦ (hv_b s hs).trans hRu_le_Rall) E hE_nn hv_err
  have herr_right := hend_err (meshNode N_t (m + 1)) htm1_mem p_m hp_b E_pred (by positivity) hp_err
  have hab_diff : |a - b| ≤ B_max * meshStep N_t *
      ((L_m * (2 + K₁) / 2) * E + C_loc * σ₂) := by
    let G_m := wavelengthRate μ I ε_ν ε_g (meshNode N_z r)
      (∫ ζ in (0 : ℝ)..(meshNode N_z r), c ζ (meshNode N_t m))
    let G_m1 := wavelengthRate μ I ε_ν ε_g (meshNode N_z r)
      (∫ ζ in (0 : ℝ)..(meshNode N_z r), c ζ (meshNode N_t (m + 1)))
    have hfactor : a - b = -(ξ * w (meshNode N_z r)) *
        (((∫ τ in (meshNode N_t m)..(meshNode N_t (m + 1)),
            wavelengthRate μ I ε_ν ε_g (meshNode N_z r)
              (∫ ζ in (0 : ℝ)..(meshNode N_z r), c ζ τ)) -
          (meshStep N_t / 2) * (G_m + G_m1)) +
          (meshStep N_t / 2) * ((G_m - Q_trap (spatialTrapSum N_z v r)) +
            (G_m1 - Q_trap (spatialTrapSum N_z p_m r)))) := by
      dsimp only [a, b, G_m, G_m1]; ring
    rw [hfactor, neg_mul, abs_neg, abs_mul]
    have hinner : |((∫ τ in (meshNode N_t m)..(meshNode N_t (m + 1)),
          wavelengthRate μ I ε_ν ε_g (meshNode N_z r)
            (∫ ζ in (0 : ℝ)..(meshNode N_z r), c ζ τ)) -
        (meshStep N_t / 2) * (G_m + G_m1)) +
        (meshStep N_t / 2) * ((G_m - Q_trap (spatialTrapSum N_z v r)) +
          (G_m1 - Q_trap (spatialTrapSum N_z p_m r)))| ≤
        meshStep N_t * ((L_m * (2 + K₁) / 2) * E + C_loc * σ₂) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (div_nonneg hht_nn zero_le_two)]
      have hpair : |(G_m - Q_trap (spatialTrapSum N_z v r)) +
          (G_m1 - Q_trap (spatialTrapSum N_z p_m r))| ≤
          2 * C_lam * meshStep N_lam ^ 2 + 2 * L_m * C_z * meshStep N_z ^ 2 +
            L_m * (E + E_pred) :=
        (abs_add_le _ _).trans (by linarith [herr_left, herr_right])
      refine (add_le_add (hCt N_t hNt m hm (meshNode N_z r) hzr_mem)
        (mul_le_mul_of_nonneg_left hpair (div_nonneg hht_nn zero_le_two))).trans ?_
      have hdiff_nn : 0 ≤ meshStep N_t *
          (C_t * (meshStep N_z ^ 2 + meshStep N_lam ^ 2) +
           C_lam * (meshStep N_z ^ 2 + meshStep N_t ^ 2) +
           L_m * C_z * (meshStep N_t ^ 2 + meshStep N_lam ^ 2)) := by positivity
      have hid : meshStep N_t * ((L_m * (2 + K₁) / 2) * E + C_loc * σ₂) =
          (C_t * meshStep N_t ^ 3 + (meshStep N_t / 2) *
            (2 * C_lam * meshStep N_lam ^ 2 + 2 * L_m * C_z * meshStep N_z ^ 2 +
              L_m * (E + E_pred))) +
          meshStep N_t *
            (C_t * (meshStep N_z ^ 2 + meshStep N_lam ^ 2) +
             C_lam * (meshStep N_z ^ 2 + meshStep N_t ^ 2) +
             L_m * C_z * (meshStep N_t ^ 2 + meshStep N_lam ^ 2)) := by
        dsimp only [E_pred, C_loc, σ₂]; ring
      linarith
    exact (mul_le_mul hw_r hinner (abs_nonneg _) hB_nn).trans_eq (by ring)
  refine (abs_exp_mul_sub_le (mul_nonneg hB_nn hht_nn)
    (mul_le_of_le_one_right hB_nn hht_le) ha_le hb_le (hv_b r hr)).trans ?_
  have he_le : (1 + Real.exp B_max * (B_max * meshStep N_t)) *
      |c (meshNode N_z r) (meshNode N_t m) - v r| ≤
      (1 + Real.exp B_max * (B_max * meshStep N_t)) * E :=
    mul_le_mul_of_nonneg_left (hv_err r hr) (by positivity)
  have hab_le := mul_le_mul_of_nonneg_left hab_diff (mul_nonneg hRu_nn (Real.exp_pos B_max).le)
  exact (add_le_add he_le hab_le).trans_eq (by dsimp only [K₂, C₂, σ₂]; ring)

/-- **Repaired second-order global convergence of `pcSol`** for Volterra solutions: when
$w, I, \varepsilon_\nu, \varepsilon_g$ are $C^2$ on $[0, 1]$, `pcSol` converges globally on
$[0, 1]^2$ with uniform error bound $\Theta (\Delta z^2 + \Delta t^2 + \Delta\lambda^2)$. -/
theorem IsVIESolution.exists_pcSol_quadratic_error_bound
    {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsVIESolution ξ μ w I ε_ν ε_g c)
    (hw : ContDiffOn ℝ 2 w (Icc 0 1)) (hI : ContDiffOn ℝ 2 I (Icc 0 1))
    (hε_ν : ContDiffOn ℝ 2 ε_ν (Icc 0 1)) (hε_g : ContDiffOn ℝ 2 ε_g (Icc 0 1)) :
    ∃ Θ > 0, ∀ N_z > 0, ∀ N_t > 0, ∀ N_lam > 0, ∀ j ≤ N_z, ∀ n ≤ N_t,
      |c (meshNode N_z j) (meshNode N_t n) -
        pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j| ≤
        Θ * (meshStep N_z ^ 2 + meshStep N_t ^ 2 + meshStep N_lam ^ 2) := by
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hw.continuousOn.abs
  let M_w : ℝ := |w x₀|
  have hMw_nn : 0 ≤ M_w := abs_nonneg _
  obtain ⟨K₂, hK₂_nn, C₂, hC₂_nn, hstep₂⟩ :=
    exists_pcStep_single_step_bound hc hw hI hε_ν hε_g hMw_nn hx₀
  let Θ : ℝ := Real.exp K₂ * C₂ + 1
  refine ⟨Θ, by positivity, fun N_z hNz N_t hNt N_lam hN_lam j hj n hn ↦ ?_⟩
  let u := pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam
  let e : ℕ → ℝ := sliceMaxErr c u N_z N_t
  let σ₂ : ℝ := meshStep N_z ^ 2 + meshStep N_t ^ 2 + meshStep N_lam ^ 2
  let δ : ℝ := C₂ * σ₂
  have hσ₂_nn : 0 ≤ σ₂ := by positivity
  have hδ_nn : 0 ≤ δ := mul_nonneg hC₂_nn hσ₂_nn
  have he_step : ∀ m < N_t, e (m + 1) ≤ (1 + K₂ * meshStep N_t) * e m + meshStep N_t * δ := by
    intro m hm
    refine sliceMaxErr_le_iff.mpr fun r hr ↦ ?_
    have hu_b : ∀ s ≤ N_z, |u m s| ≤ Real.exp (|ξ| * M_w) :=
      fun s hs ↦ abs_pcSol_le_exp hMw_nn hx₀ hNt hN_lam hs hm.le
    dsimp only [u]
    rw [pcSol_succ]
    refine (hstep₂ hNz hNt hN_lam hm hu_b (sliceMaxErr_nonneg c u N_z N_t m)
      (fun s hs ↦ abs_sub_le_sliceMaxErr c u hs) r hr).trans_eq ?_
    dsimp only [δ, σ₂]; ring
  have he_bound := bounded_discrete_gronwall (natCast_mul_meshStep hNt) (meshStep_nonneg N_t)
    hK₂_nn hδ_nn (sliceMaxErr_zero hc (fun _ ↦ pcSol_zero ..) N_z N_t).le he_step n hn
  refine (abs_sub_le_sliceMaxErr c u hj).trans (he_bound.trans ?_)
  calc Real.exp K₂ * δ
      = (Real.exp K₂ * C₂) * σ₂ := by dsimp only [δ]; ring
    _ ≤ Θ * σ₂ := mul_le_mul_of_nonneg_right (by dsimp only [Θ]; linarith) hσ₂_nn

/-- **Repaired second-order global convergence (`exists_pcSol_quadratic_error_bound`)**: for any
classical PDE solution `c` of `IsContinuousSolution` with $C^2$ profiles $w, I, \varepsilon_\nu,
\varepsilon_g$ on $[0, 1]$, there exists $\Theta > 0$ independent of the grid counts such that
$|c(z_j, t_n) - c_n^j| \le \Theta (\Delta z^2 + \Delta t^2 + \Delta\lambda^2)$ uniformly over all
positive integers $N_z, N_t, N_\lambda$ and grid indices $0 \le j \le N_z$, $0 \le n \le N_t$. -/
theorem IsContinuousSolution.exists_pcSol_quadratic_error_bound
    {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsContinuousSolution ξ μ w I ε_ν ε_g c)
    (hw : ContDiffOn ℝ 2 w (Icc 0 1)) (hI : ContDiffOn ℝ 2 I (Icc 0 1))
    (hε_ν : ContDiffOn ℝ 2 ε_ν (Icc 0 1)) (hε_g : ContDiffOn ℝ 2 ε_g (Icc 0 1)) :
    ∃ Θ > 0, ∀ N_z > 0, ∀ N_t > 0, ∀ N_lam > 0, ∀ j ≤ N_z, ∀ n ≤ N_t,
      |c (meshNode N_z j) (meshNode N_t n) -
        pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j| ≤
        Θ * (meshStep N_z ^ 2 + meshStep N_t ^ 2 + meshStep N_lam ^ 2) :=
  ((isContinuousSolution_iff_isVIESolution hI.continuousOn hε_ν.continuousOn
    hε_g.continuousOn).mp hc).exists_pcSol_quadratic_error_bound hw hI hε_ν hε_g

/-- Maximum-norm global discretization error bound
$\max_{0 \le j \le N_z,\, 0 \le n \le N_t} E(\Delta z, \Delta t, \Delta\lambda; t_n, z_j) \le
\Theta (\Delta z^2 + \Delta t^2 + \Delta\lambda^2)$ for the repaired Predictor–Corrector scheme. -/
theorem IsContinuousSolution.exists_maxGlobalDiscError_pcSol_le
    {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsContinuousSolution ξ μ w I ε_ν ε_g c)
    (hw : ContDiffOn ℝ 2 w (Icc 0 1)) (hI : ContDiffOn ℝ 2 I (Icc 0 1))
    (hε_ν : ContDiffOn ℝ 2 ε_ν (Icc 0 1)) (hε_g : ContDiffOn ℝ 2 ε_g (Icc 0 1)) :
    ∃ Θ > 0, ∀ N_z > 0, ∀ N_t > 0, ∀ N_lam > 0,
      maxGlobalDiscError c (pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam) N_z N_t ≤
        Θ * (meshStep N_z ^ 2 + meshStep N_t ^ 2 + meshStep N_lam ^ 2) := by
  obtain ⟨Θ, hΘ, hbound⟩ := hc.exists_pcSol_quadratic_error_bound hw hI hε_ν hε_g
  exact ⟨Θ, hΘ, fun N_z hNz N_t hNt N_lam hNl ↦
    maxGlobalDiscError_le_iff.mpr (hbound N_z hNz N_t hNt N_lam hNl)⟩

/-- Quadratic global error bound for the discrete mean space-time $L^1$ error `meanSpaceTimeError`
against the exact continuous solution. -/
theorem IsContinuousSolution.exists_meanSpaceTimeError_pcSol_le
    {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsContinuousSolution ξ μ w I ε_ν ε_g c)
    (hw : ContDiffOn ℝ 2 w (Icc 0 1)) (hI : ContDiffOn ℝ 2 I (Icc 0 1))
    (hε_ν : ContDiffOn ℝ 2 ε_ν (Icc 0 1)) (hε_g : ContDiffOn ℝ 2 ε_g (Icc 0 1)) :
    ∃ Θ_L1 > 0, ∀ N_z > 0, ∀ N_t > 0, ∀ N_lam > 0,
      meanSpaceTimeError N_z N_t (pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam)
        (fun n j ↦ c (meshNode N_z j) (meshNode N_t n)) ≤
        Θ_L1 * (meshStep N_z ^ 2 + meshStep N_t ^ 2 + meshStep N_lam ^ 2) := by
  obtain ⟨Θ, hΘ, hmax⟩ := hc.exists_maxGlobalDiscError_pcSol_le hw hI hε_ν hε_g
  refine ⟨4 * Θ, by positivity, fun N_z hNz N_t hNt N_lam hNl ↦ ?_⟩
  refine (meanSpaceTimeError_le_four_mul_maxGlobalDiscError c _ N_z N_t).trans ?_
  linarith [hmax N_z hNz N_t hNt N_lam hNl]

/-- Quadratic `meanSpaceTimeError` bound between a coarse `pcSol` solution on
$(N_z, N_t, N_\lambda)$ and a refined reference `pcSol` solution sampled at aligned nodes on
$(q_z N_z, q_t N_t, q_\lambda N_\lambda)$. -/
theorem IsContinuousSolution.exists_meanSpaceTimeError_pcSol_dyadic_ref_le
    {ξ μ : ℝ} {w I ε_ν ε_g : ℝ → ℝ} {c : ℝ → ℝ → ℝ}
    (hc : IsContinuousSolution ξ μ w I ε_ν ε_g c)
    (hw : ContDiffOn ℝ 2 w (Icc 0 1)) (hI : ContDiffOn ℝ 2 I (Icc 0 1))
    (hε_ν : ContDiffOn ℝ 2 ε_ν (Icc 0 1)) (hε_g : ContDiffOn ℝ 2 ε_g (Icc 0 1)) :
    ∃ Θ_ref > 0, ∀ N_z > 0, ∀ N_t > 0, ∀ N_lam > 0,
      ∀ q_z > 0, ∀ q_t > 0, ∀ q_lam > 0,
        meanSpaceTimeError N_z N_t (pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam)
          (fun n j ↦ pcSol ξ μ w I ε_ν ε_g (q_z * N_z) (q_t * N_t) (q_lam * N_lam)
            (q_t * n) (q_z * j)) ≤
          Θ_ref * (meshStep N_z ^ 2 + meshStep N_t ^ 2 + meshStep N_lam ^ 2) := by
  obtain ⟨Θ, hΘ, hbound⟩ := hc.exists_pcSol_quadratic_error_bound hw hI hε_ν hε_g
  refine ⟨8 * Θ, by positivity, fun N_z hNz N_t hNt N_lam hNl q_z hqz q_t hqt q_lam hql ↦ ?_⟩
  have hnode_scale : ∀ {q N k : ℕ}, 0 < q → meshNode (q * N) (q * k) = meshNode N k := by
    intro q N k hq
    rw [meshNode_def, meshNode_def, meshStep_def, meshStep_def]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr hq.ne']
  have hstep_scale_sq : ∀ {q N : ℕ}, 0 < q → meshStep (q * N) ^ 2 ≤ meshStep N ^ 2 := by
    intro q N hq
    have hle : meshStep (q * N) ≤ meshStep N := by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · simp
      · rw [meshStep_def, meshStep_def]
        exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hN)
          (by exact_mod_cast Nat.le_mul_of_pos_left N hq)
    exact pow_le_pow_left₀ (meshStep_nonneg _) hle 2
  refine (meanSpaceTimeError_le_four_mul (E_max := 2 * Θ *
      (meshStep N_z ^ 2 + meshStep N_t ^ 2 + meshStep N_lam ^ 2)) fun j hj n hn ↦ ?_).trans_eq
    (by ring)
  have herr_c := hbound N_z hNz N_t hNt N_lam hNl j hj n hn
  have herr_f := hbound (q_z * N_z) (mul_pos hqz hNz) (q_t * N_t) (mul_pos hqt hNt)
    (q_lam * N_lam) (mul_pos hql hNl) (q_z * j) (Nat.mul_le_mul_left q_z hj)
    (q_t * n) (Nat.mul_le_mul_left q_t hn)
  rw [hnode_scale hqz, hnode_scale hqt] at herr_f
  have herr_f' : |c (meshNode N_z j) (meshNode N_t n) -
      pcSol ξ μ w I ε_ν ε_g (q_z * N_z) (q_t * N_t) (q_lam * N_lam) (q_t * n) (q_z * j)| ≤
      Θ * (meshStep N_z ^ 2 + meshStep N_t ^ 2 + meshStep N_lam ^ 2) :=
    herr_f.trans (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (hstep_scale_sq hqz) (hstep_scale_sq hqt)) (hstep_scale_sq hql))
      hΘ.le)
  have htri := abs_sub_le (pcSol ξ μ w I ε_ν ε_g N_z N_t N_lam n j)
    (c (meshNode N_z j) (meshNode N_t n))
    (pcSol ξ μ w I ε_ν ε_g (q_z * N_z) (q_t * N_t) (q_lam * N_lam) (q_t * n) (q_z * j))
  rw [abs_sub_comm] at herr_c
  linarith [htri, herr_c, herr_f']

/-! ### 5. Toy-Problem Specialization, Non-Local Spatial Variation, and Joint Non-Vacuity -/

/-- Second-order global convergence of `pcSol` instantiated on the smooth benchmark profiles
`toyWater`, `toyIrradiance`, `toyAbsorpDiff`, and `toyAbsorpG`. -/
theorem exists_pcSol_toy_quadratic_error_bound :
    let c := continuousSol 1 1 toyWater toyIrradiance toyAbsorpDiff toyAbsorpG
    ∃ Θ > 0, ∀ N_z > 0, ∀ N_t > 0, ∀ N_lam > 0, ∀ j ≤ N_z, ∀ n ≤ N_t,
      |c (meshNode N_z j) (meshNode N_t n) -
        pcSol 1 1 toyWater toyIrradiance toyAbsorpDiff toyAbsorpG N_z N_t N_lam n j| ≤
        Θ * (meshStep N_z ^ 2 + meshStep N_t ^ 2 + meshStep N_lam ^ 2) :=
  isContinuousSolution_toy.exists_pcSol_quadratic_error_bound
    contDiff_toyWater.contDiffOn contDiff_toyIrradiance.contDiffOn
    contDiffOn_toyAbsorpDiff contDiff_toyAbsorpG.contDiffOn

/-- First-order global convergence of `predOnlySol` instantiated on the smooth benchmark profiles
`toyWater`, `toyIrradiance`, `toyAbsorpDiff`, and `toyAbsorpG`. -/
theorem exists_predOnlySol_toy_linear_error_bound :
    let c := continuousSol 1 1 toyWater toyIrradiance toyAbsorpDiff toyAbsorpG
    ∃ Θ > 0, ∀ N_z > 0, ∀ N_t > 0, ∀ N_lam > 0, ∀ j ≤ N_z, ∀ n ≤ N_t,
      |c (meshNode N_z j) (meshNode N_t n) -
        predOnlySol 1 1 toyWater toyIrradiance toyAbsorpDiff toyAbsorpG N_z N_t N_lam n j| ≤
        Θ * (meshStep N_z + meshStep N_t + meshStep N_lam) :=
  isContinuousSolution_toy.exists_predOnlySol_linear_error_bound
    contDiff_toyWater.contDiffOn contDiff_toyIrradiance.contDiffOn
    contDiffOn_toyAbsorpDiff contDiff_toyAbsorpG.contDiffOn

/-- Intended-domain non-constancy check: the benchmark toy solution `continuousSol 1 1 toyWater
toyIrradiance toyAbsorpDiff toyAbsorpG` is strictly below $1$ at $(z, t) = (0, 1)$ while remaining
equal to $1$ at $(1, 1)$ and $(0, 0)$, confirming genuine variation in both space and time. -/
theorem toy_solution_nonconstant :
    let c := continuousSol 1 1 toyWater toyIrradiance toyAbsorpDiff toyAbsorpG
    c 0 0 = 1 ∧ c 1 1 = 1 ∧ c 0 1 < 1 := by
  intro c
  have hvie : IsVIESolution 1 1 toyWater toyIrradiance toyAbsorpDiff toyAbsorpG c :=
    isVIESolution_continuousSol (contDiff_toyWater (n := ⊤)).continuous.continuousOn
      (contDiff_toyIrradiance (n := ⊤)).continuous.continuousOn
      (contDiffOn_toyAbsorpDiff (n := ⊤)).continuousOn
      (contDiff_toyAbsorpG (n := ⊤)).continuous.continuousOn
  refine ⟨hvie.init ⟨le_rfl, zero_le_one⟩,
    hvie.eq_one_of_water_eq_zero ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ toyWater_one, ?_⟩
  rw [hvie.surface_eq ⟨zero_le_one, le_rfl⟩, toyWater_zero]
  have hint_pos : 0 < ∫ l in (0 : ℝ)..1, eilersPeeters (toyIrradiance l) :=
    intervalIntegral.integral_pos zero_lt_one
      (continuous_eilersPeeters.comp (contDiff_toyIrradiance (n := ⊤)).continuous).continuousOn
      (fun l hl ↦ eilersPeeters_nonneg_iff.mpr (toyIrradiance_nonneg hl.1.le))
      ⟨1, right_mem_Icc.mpr zero_le_one, eilersPeeters_pos_iff.mpr <| by
        rw [toyIrradiance_def, sub_pos]
        exact Real.one_lt_exp_iff.mpr zero_lt_one⟩
  exact Real.exp_lt_one_iff.mpr (by linarith)

/-- Non-local spatial variation without spatial diffusion under spatially uniform data: even with
constant humidity $w(z) = 1$, constant initial concentration $c(z, 0) = 1$, and constant spectral
profiles $I(\lambda) = 1$, $\varepsilon_\nu(\lambda) = 0$, $\varepsilon_g(\lambda) = 1$,
Beer–Lambert depth attenuation through the non-local integral operator forces
$c(0, 1) < c(1, 1)$. -/
theorem const_water_spatial_variation :
    let c := continuousSol 1 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1)
    c 0 1 < c 1 1 := by
  intro c
  have hvie : IsVIESolution 1 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) c :=
    isVIESolution_continuousSol continuousOn_const continuousOn_const continuousOn_const
      continuousOn_const
  rw [hvie.surface_eq ⟨zero_le_one, le_rfl⟩,
    hvie.eq_exp ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩]
  have h0 : (∫ _ in (0 : ℝ)..1, eilersPeeters (1 : ℝ)) = 1 := by simp
  have hrate : ∀ τ : ℝ, wavelengthRate 1 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) 1
      (∫ ζ in (0 : ℝ)..1, c ζ τ) = eilersPeeters (Real.exp (-1)) := fun τ ↦ by
    simp [wavelengthRate_def, adimIntensity_def]
  have h1 : (∫ τ in (0 : ℝ)..1, wavelengthRate 1 (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 1) 1
      (∫ ζ in (0 : ℝ)..1, c ζ τ)) = eilersPeeters (Real.exp (-1)) := by simp [hrate]
  have hep_lt : eilersPeeters (Real.exp (-1)) < 1 :=
    lt_of_le_of_ne (eilersPeeters_le_one _) fun heq ↦
      (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne (eilersPeeters_eq_one_iff.mp heq)
  rw [h0, h1]
  exact Real.exp_lt_exp.mpr (by linarith)

end

end Papers.arxiv_2411_06997
