module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rose, "Gaussian upper heat kernel
   bounds and Faber-Krahn inequalities on graphs", arXiv:2410.11715,
   https://arxiv.org/abs/2410.11715v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2410_11715.MainResults

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Large-Scale Asymptotics, Finite-Diameter Counterexample, and $\mathbb{Z}$ Joint Realization

This module complements `MainResults` by formalizing the remarks, asymptotics, finite-diameter
counterexample, and concrete intended-domain realization for Section 1.2 of Christian Rose,
*Gaussian upper heat kernel bounds and Faber-Krahn inequalities on graphs* (`arXiv:2410.11715v2`),
under standard Lean axioms.

Specifically, we prove:
- Large-scale convergence of $\tau_\rho(S, s^2, d) \to \infty$ and of the volume-doubling and
  Gaussian correction factors $\Phi_x^n(r)$, $\Phi^{\mathrm{full}}$, and $\Psi_{xy}(s)$ to $1$
  as $r, s \to \infty$, together with large-scale boundedness in terms of $\deg_x$
  (`main.tex:455–456`);
- Under polynomial degree growth $\|\deg\|_{B_o(r)} \le M r^k$ ($k \ge 0$), an unconditional
  constant upper bound `polyDegConstScaleA (max 1 C) n` on `countingConvScaleA` at large radii,
  together with the asymptotic dimension bounds
  $n \le \liminf_{r \to \infty} n'_o(r) \le \limsup_{r \to \infty} n'_o(r) \le n (2 + k) / 2$
  for any bounded scale factor $1 \le A_o(r) \le A_{\max}$ (and exact convergence
  $n'_o(r) \to n (2 + k_0) / 2$ along any subfilter where $\ln \|\deg\|_{B_o(r)} / \ln r \to k_0$),
  yielding the unconditional global converse Faber-Krahn inequality (`main.tex:461–500`);
- An explicit finite-diameter counterexample on $K_2$ (`Fin 2`, $\mathrm{diam} = 1$) refuting the
  un-repaired converse of Theorems 1.2 and 1.3 (`main.tex:445–452, 539–547`) when
  $\mathrm{diam}_\rho(X) = \infty$ is omitted;
- Joint non-vacuity on $(\mathbb{Z}, \mathrm{intGraphWeight}, 1, \mathrm{intDist})$, deriving the
  global counting-measure Faber-Krahn inequality $FK(1, 1/18, 1)$ via 1D discrete Cauchy-Schwarz
  and verifying all normalizing, counting, and general global theorems (including exact dimension
  limit $n'_0(r) \to 1$) simultaneously on $\mathbb{Z}$.

## Main declarations

- **Large-scale asymptotics**:
  `Papers.arxiv_2410_11715.tendsto_tauRho_atTop`,
  `Papers.arxiv_2410_11715.phiLarge_le_nuTerm_pow`,
  `Papers.arxiv_2410_11715.tendsto_phiLarge_atTop_one`,
  `Papers.arxiv_2410_11715.tendsto_phiFull_atTop_one`,
  `Papers.arxiv_2410_11715.tendsto_psiTerm_atTop_one`.
- **Polynomial degree growth**:
  `Papers.arxiv_2410_11715.polyDegConstNat`,
  `Papers.arxiv_2410_11715.polyDegConstScaleA`,
  `Papers.arxiv_2410_11715.two_le_polyDegConstScaleA`,
  `Papers.arxiv_2410_11715.countingConvScaleA_le_const_of_polyDegreeGrowth`,
  `Papers.arxiv_2410_11715.polyDegreeGrowth_dim_liminf_limsup_bounds`,
  `Papers.arxiv_2410_11715.tendsto_convVarDim_of_deg_log_tendsto`,
  `Papers.arxiv_2410_11715.faberKrahn_converse_polyDegreeGrowth_counting`.
- **Finite-diameter counterexample & $\mathbb{Z}$ joint realization**:
  `Papers.arxiv_2410_11715.exists_counterexample_counting_general_converse_fin2`,
  `Papers.arxiv_2410_11715.subsetMeasure_intDist_ball_counting_le`,
  `Papers.arxiv_2410_11715.dirichletEigenvalue_int_ge_of_finite`,
  `Papers.arxiv_2410_11715.faberKrahnFrom_int_counting`,
  `Papers.arxiv_2410_11715.joint_mainTheorems_inhabited_int`.

## Source correspondence & errata (`arXiv:2410.11715v2`, `main.tex:445–547`)

- Remarks on correction-term stabilization and polynomial degree growth (`main.tex:455–500`).
- **Errata**: `exists_counterexample_counting_general_converse_fin2` witnesses the missing
  $\mathrm{diam}_\rho(X) = \infty$ hypothesis in part `(ii)` of `main.tex:445–452, 539–547`;
  `countingConvScaleA_le_const_of_polyDegreeGrowth` resolves the self-referential $A(r)$ equation
  of `main.tex:438` under polynomial degree growth; a companion module `DegreeGrowthExamples`
  witnesses oscillation of $\lim_{r \to \infty} n'_o(r)$ under $O(r^4)$ degree growth
  (`main.tex:465`) and vacuity of circular $B_o(A r)$ fixed-point conditions on exponential-degree
  graphs.
-/

public section

open scoped ENNReal

namespace Papers.arxiv_2410_11715

open WeightedGraph

/-! ### Large-Scale Asymptotics of $\tau_\rho$, $\Phi$, and $\Psi$ (`main.tex:455–456`) -/

section LargeScaleAsymptotics

variable {X : Type*}

private lemma tendsto_sqrt_atTop :
    Filter.Tendsto Real.sqrt Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨(max b 0) ^ 2, fun x hx ↦ ?_⟩
  exact (le_max_left b 0).trans ((Real.sqrt_sq (le_max_right b 0)).symm.trans_le
    (Real.sqrt_le_sqrt hx))

private lemma tendsto_min_atTop_atTop {f g : ℝ → ℝ}
    (hf : Filter.Tendsto f Filter.atTop Filter.atTop)
    (hg : Filter.Tendsto g Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun x ↦ min (f x) (g x)) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ by
    obtain ⟨N₁, hN₁⟩ := Filter.tendsto_atTop_atTop.mp hf b
    obtain ⟨N₂, hN₂⟩ := Filter.tendsto_atTop_atTop.mp hg b
    exact ⟨max N₁ N₂, fun x hx ↦
      le_min (hN₁ x ((le_max_left N₁ N₂).trans hx)) (hN₂ x ((le_max_right N₁ N₂).trans hx))⟩

/-- Divergence $\tau_\rho(S, s^2, d) \to \infty$ as $s \to \infty$ for all $S \ge 0$ and
$d \ge 0$. -/
theorem tendsto_tauRho_atTop {S : ℝ} (hS : 0 ≤ S) {d : ℝ} (hd : 0 ≤ d) :
    Filter.Tendsto (fun s : ℝ ↦ tauRho S (s ^ 2) d) Filter.atTop Filter.atTop := by
  have hsq : Filter.Tendsto (fun s : ℝ ↦ s ^ 2 / 2) Filter.atTop Filter.atTop :=
    ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const zero_lt_two)
  rcases eq_or_lt_of_le hS with rfl | hSpos
  · simpa only [tauRho_zero_left] using hsq
  rcases eq_or_lt_of_le hd with rfl | hdpos
  · simpa only [tauRho_zero_dist] using hsq
  have harg : Filter.Tendsto (fun s : ℝ ↦ d * S / s ^ 2) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hars : Filter.Tendsto (fun s : ℝ ↦ Real.arsinh (d * S / s ^ 2)) Filter.atTop (nhds 0) :=
    (Real.continuous_arsinh.tendsto' 0 0 Real.arsinh_zero).comp harg
  have hden0 : Filter.Tendsto (fun s : ℝ ↦ 2 * (Real.arsinh (d * S / s ^ 2)) ^ 2)
      Filter.atTop (nhds 0) := by
    simpa only [sq, mul_zero] using ((hars.pow 2).const_mul (2 : ℝ))
  have hden_pos : ∀ᶠ s : ℝ in Filter.atTop,
      0 < 2 * (Real.arsinh (d * S / s ^ 2)) ^ 2 := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
    have hars_pos : 0 < Real.arsinh (d * S / s ^ 2) :=
      Real.arsinh_pos_iff.mpr (div_pos (mul_pos hdpos hSpos) (sq_pos_of_pos hs))
    positivity
  have hden_nhdsGT : Filter.Tendsto (fun s : ℝ ↦ 2 * (Real.arsinh (d * S / s ^ 2)) ^ 2)
      Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden0 hden_pos
  have htail : Filter.Tendsto
      (fun s : ℝ ↦ S ^ 2 / (2 * (Real.arsinh (d * S / s ^ 2)) ^ 2))
      Filter.atTop Filter.atTop :=
    (hden_nhdsGT.inv_tendsto_nhdsGT_zero.const_mul_atTop (sq_pos_of_pos hSpos)).congr
      fun s ↦ (div_eq_mul_inv _ _).symm
  refine (tendsto_min_atTop_atTop hsq htail).congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with s hs
  have hne : Real.arsinh (d * S / s ^ 2) ≠ 0 :=
    (Real.arsinh_pos_iff.mpr (div_pos (mul_pos hdpos hSpos) (sq_pos_of_pos hs))).ne'
  rw [tauRho_def, ite_eq_right]
  exact fun h ↦ False.elim (hne h)

/-- Large-scale degree bound on `phiLarge`: for $n > 0$ and all $S, r, R$,
$\Phi_x^n(r) \le \nu_{x, n}^{(n + 2) / n}$ (`main.tex:455`). -/
theorem phiLarge_le_nuTerm_pow {b : X → X → ℝ} {m : X → ℝ} (S : ℝ) (x : X)
    {n r R : ℝ} (hn : 0 < n) :
    phiLarge b m S (fun _ _ ↦ n) x r R ≤ (nuTerm b m x n) ^ ((n + 2) / n) := by
  rw [phiLarge_def]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_nuTerm x hn.le) (theta_le hn)

/-- Large-scale vanishing of the volume-doubling error: $\Phi_x^n(r) \to 1$ as $r \to \infty$. -/
theorem tendsto_phiLarge_atTop_one {b : X → X → ℝ} {m : X → ℝ} {S : ℝ} (x : X) {n : ℝ}
    (hn : 0 < n) :
    Filter.Tendsto (fun r : ℝ ↦ phiLarge b m S (fun _ _ ↦ n) x r r) Filter.atTop (nhds 1) := by
  have hbase : Filter.Tendsto (fun r : ℝ ↦ (nuTerm b m x n) ^ theta S n r)
      Filter.atTop (nhds ((nuTerm b m x n) ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow (b := (0 : ℝ)) (nuTerm_pos b m x n).ne').tendsto.comp
      (tendsto_theta_atTop_zero hn)
  rw [Real.rpow_zero] at hbase
  simpa only [phiLarge_def] using hbase

/-- Large-scale vanishing of the full-scale doubling error: $\Phi^{\mathrm{full}}_x(r) \to 1$
as $r \to \infty$. -/
theorem tendsto_phiFull_atTop_one {b : X → X → ℝ} {m : X → ℝ} {S R₁ : ℝ} (x : X) {n : ℝ}
    (hn : 0 < n) :
    Filter.Tendsto (fun r : ℝ ↦ phiFull b m S R₁ (fun _ _ ↦ n) x r r)
      Filter.atTop (nhds 1) := by
  refine (tendsto_phiLarge_atTop_one (b := b) (m := m) (S := S) x hn).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop R₁] with r hr
  exact (phiFull_of_ge hr).symm

/-- Large-scale vanishing of the Gaussian correction prefactor: $\Psi_{xy}(s) \to 1$ as
$s \to \infty$ (`main.tex:455–456`). -/
theorem tendsto_psiTerm_atTop_one {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    (hρ : IsPseudometric ρ) {S : ℝ} (hS : 0 ≤ S) (x y : X) {n : ℝ} (hn : 0 < n) :
    Filter.Tendsto (fun s : ℝ ↦ psiTerm b m ρ S (fun _ _ ↦ n) x y s) Filter.atTop (nhds 1) := by
  have hrad : Filter.Tendsto (fun s : ℝ ↦ Real.sqrt (tauRho S (s ^ 2) (ρ x y)))
      Filter.atTop Filter.atTop :=
    tendsto_sqrt_atTop.comp (tendsto_tauRho_atTop hS (hρ.nonneg x y))
  have hx : Filter.Tendsto (fun s : ℝ ↦
      phiLarge b m S (fun _ _ ↦ n) x (Real.sqrt (tauRho S (s ^ 2) (ρ x y))) s)
      Filter.atTop (nhds 1) := by
    have h1 := ((Real.continuousAt_const_rpow (b := (0 : ℝ))
      (nuTerm_pos b m x n).ne').tendsto.comp ((tendsto_theta_atTop_zero (S := S) hn).comp hrad))
    rw [Real.rpow_zero] at h1
    simp only [phiLarge_def]; exact h1
  have hy : Filter.Tendsto (fun s : ℝ ↦
      phiLarge b m S (fun _ _ ↦ n) y (Real.sqrt (tauRho S (s ^ 2) (ρ x y))) s)
      Filter.atTop (nhds 1) := by
    have h1 := ((Real.continuousAt_const_rpow (b := (0 : ℝ))
      (nuTerm_pos b m y n).ne').tendsto.comp ((tendsto_theta_atTop_zero (S := S) hn).comp hrad))
    rw [Real.rpow_zero] at h1
    simp only [phiLarge_def]; exact h1
  have hprod := (hx.mul hy).sqrt
  simpa only [psiTerm_def, mul_one, Real.sqrt_one] using hprod

end LargeScaleAsymptotics

/-! ### Polynomial Degree Growth and Asymptotic Faber-Krahn Dimension (`main.tex:461–500`) -/

section PolynomialDegreeGrowth

variable {X : Type*}

/-- Natural-number constant scale ceiling bounding `countingConvScaleA` at large scales under
polynomial degree growth. -/
noncomputable def polyDegConstNat (C₀ n : ℝ) : ℕ :=
  Nat.ceil (max (Real.exp ((2 : ℝ) ^ (n + 2) * Real.exp 1 * C₀ ^ 2 * 4))
    (choiceScaleA n C₀ C₀ 2 1))

/-- Explicit constant scale factor bounding `countingConvScaleA` at large radii under
polynomial degree growth. -/
noncomputable def polyDegConstScaleA (C₀ n : ℝ) : ℝ := (polyDegConstNat C₀ n : ℝ)

lemma polyDegConstScaleA_def (C₀ n : ℝ) :
    polyDegConstScaleA C₀ n = (polyDegConstNat C₀ n : ℝ) := by
  unfold polyDegConstScaleA; rfl

lemma two_le_polyDegConstNat {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (n : ℝ) :
    2 ≤ polyDegConstNat C₀ n := by
  have hC_pos : 0 < C₀ := zero_lt_one.trans_le hC₀
  have h1 : (1 : ℝ) < max (Real.exp ((2 : ℝ) ^ (n + 2) * Real.exp 1 * C₀ ^ 2 * 4))
      (choiceScaleA n C₀ C₀ 2 1) :=
    (one_lt_choiceScaleA hC_pos hC_pos zero_lt_two one_pos).trans_le (le_max_right _ _)
  exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by simpa using h1))

/-- Lower bound $2 \le \mathrm{polyDegConstScaleA}(C_0, n)$ for $C_0 \ge 1$. -/
theorem two_le_polyDegConstScaleA {C₀ : ℝ} (hC₀ : 1 ≤ C₀) (n : ℝ) :
    2 ≤ polyDegConstScaleA C₀ n := by
  rw [polyDegConstScaleA_def]
  exact_mod_cast two_le_polyDegConstNat hC₀ n

private lemma log_le_two_mul_sqrt {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by
  have hlog : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 :=
    Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr ht)
  have hsq : Real.log t = 2 * Real.log (Real.sqrt t) := by
    have hs := Real.sqrt_pos.mpr ht
    have hmul : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht.le).symm
    conv_lhs => rw [hmul]
    rw [Real.log_mul hs.ne' hs.ne']; ring
  linarith

private lemma tendsto_log_div_self_atTop :
    Filter.Tendsto (fun t : ℝ ↦ Real.log t / t) Filter.atTop (nhds 0) := by
  have hup : Filter.Tendsto (fun t : ℝ ↦ 2 / Real.sqrt t) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    exact div_nonneg (Real.log_nonneg ht) (zero_le_one.trans ht)
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    have ht_pos : 0 < t := zero_lt_one.trans_le ht
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    calc Real.log t / t ≤ (2 * Real.sqrt t) / t :=
          div_le_div_of_nonneg_right (log_le_two_mul_sqrt ht_pos) ht_pos.le
      _ = 2 / Real.sqrt t := by
          have hmul : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht_pos.le).symm
          conv_lhs => rhs; rw [hmul]
          field_simp [hsqrt_pos.ne']

private lemma tendsto_rpow_neg_atTop {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun t : ℝ ↦ t ^ (-p)) Filter.atTop (nhds 0) := by
  have hc : Filter.Tendsto (fun t : ℝ ↦ (t⁻¹) ^ p) Filter.atTop (nhds ((0 : ℝ) ^ p)) :=
    (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).tendsto.comp tendsto_inv_atTop_zero
  rw [Real.zero_rpow hp.ne'] at hc
  refine hc.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.rpow_neg ht, Real.inv_rpow ht]

private lemma tendsto_log_div_rpow_atTop {p : ℝ} (hp : 0 < p) :
    Filter.Tendsto (fun r : ℝ ↦ Real.log r / r ^ p) Filter.atTop (nhds 0) := by
  have hdiv := (tendsto_log_div_self_atTop.comp (tendsto_rpow_atTop hp)).const_mul (1 / p)
  rw [mul_zero] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
  dsimp only [Function.comp_apply]
  rw [Real.log_rpow hr]
  field_simp [hp.ne']

private lemma tendsto_theta_mul_log_lin_zero {S n A B : ℝ} (hS : 0 ≤ S) (hn : 0 < n) :
    Filter.Tendsto
      (fun r : ℝ ↦ theta S n ((Real.log r) ^ (n + 3) / 16) * (A + B * Real.log r))
      Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le hS with rfl | hSpos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (Real.exp 1)] with r hr
    have hlog_pos : 0 < Real.log r := by
      have h1 := Real.log_lt_log (Real.exp_pos 1) hr; rw [Real.log_exp] at h1
      exact zero_lt_one.trans h1
    have hden_pos : 0 < (Real.log r) ^ (n + 3) / 16 := by positivity
    rw [theta_def, mul_zero, zero_div, Real.zero_rpow (by positivity),
      min_eq_right zero_le_one, mul_zero, zero_mul]
  · let K_S : ℝ := ((n + 2) / n) * (4608 * S) ^ (1 / (n + 2))
    let q : ℝ := -(n + 3) / (n + 2)
    let p : ℝ := -1 / (n + 2)
    have hK_nn : 0 ≤ K_S := by positivity
    have h1 : Filter.Tendsto (fun r : ℝ ↦ (K_S * |A|) * (Real.log r) ^ q)
        Filter.atTop (nhds 0) := by
      have h' := ((tendsto_rpow_neg_atTop (p := (n + 3) / (n + 2))
        (by positivity)).comp Real.tendsto_log_atTop).const_mul (K_S * |A|)
      rw [mul_zero] at h'
      refine h'.congr fun r ↦ ?_
      dsimp only [Function.comp_apply, q]; rw [neg_div]
    have h2 : Filter.Tendsto (fun r : ℝ ↦ (K_S * |B|) * (Real.log r) ^ p)
        Filter.atTop (nhds 0) := by
      have h' := ((tendsto_rpow_neg_atTop (p := 1 / (n + 2))
        (by positivity)).comp Real.tendsto_log_atTop).const_mul (K_S * |B|)
      rw [mul_zero] at h'
      refine h'.congr fun r ↦ ?_
      dsimp only [Function.comp_apply, p]; rw [neg_div]
    have hsum : Filter.Tendsto (fun r : ℝ ↦ (K_S * |A|) * (Real.log r) ^ q +
        (K_S * |B|) * (Real.log r) ^ p) Filter.atTop (nhds 0) := by
      simpa only [add_zero] using h1.add h2
    have hcomb_ev : ∀ᶠ r : ℝ in Filter.atTop,
        |theta S n ((Real.log r) ^ (n + 3) / 16) * (A + B * Real.log r)| ≤
          (K_S * |A|) * (Real.log r) ^ q + (K_S * |B|) * (Real.log r) ^ p := by
      filter_upwards [Filter.eventually_gt_atTop (Real.exp 1)] with r hr
      have hlog_pos : 0 < Real.log r := by
        have h1' := Real.log_lt_log (Real.exp_pos 1) hr; rw [Real.log_exp] at h1'
        exact zero_lt_one.trans h1'
      have hden_pos : 0 < (Real.log r) ^ (n + 3) / 16 := by positivity
      have hθ_nn : 0 ≤ theta S n ((Real.log r) ^ (n + 3) / 16) :=
        theta_nonneg hS hn hden_pos.le
      have hθ_le : theta S n ((Real.log r) ^ (n + 3) / 16) ≤ K_S * (Real.log r) ^ q := by
        dsimp only [K_S]
        rw [theta_def, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (min_le_right 1 _).trans_eq ?_
        rw [show 288 * S / ((Real.log r) ^ (n + 3) / 16) =
            (4608 * S) * ((Real.log r) ^ (n + 3))⁻¹ by ring,
          Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow (Real.rpow_pos_of_pos hlog_pos _).le,
          ← Real.rpow_neg (Real.rpow_pos_of_pos hlog_pos _).le,
          ← Real.rpow_mul hlog_pos.le,
          show (n + 3) * -(1 / (n + 2)) = q by dsimp only [q]; ring]
      rw [abs_mul, abs_of_nonneg hθ_nn]
      have hab : |A + B * Real.log r| ≤ |A| + |B| * Real.log r := by
        calc |A + B * Real.log r| ≤ |A| + |B * Real.log r| := abs_add_le _ _
          _ = |A| + |B| * Real.log r := by rw [abs_mul, abs_of_pos hlog_pos]
      calc theta S n ((Real.log r) ^ (n + 3) / 16) * |A + B * Real.log r|
          ≤ (K_S * (Real.log r) ^ q) * (|A| + |B| * Real.log r) :=
            mul_le_mul hθ_le hab (abs_nonneg _) (by positivity)
        _ = (K_S * |A|) * (Real.log r) ^ q +
            (K_S * |B|) * ((Real.log r) ^ q * (Real.log r) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = (K_S * |A|) * (Real.log r) ^ q + (K_S * |B|) * (Real.log r) ^ p := by
            rw [← Real.rpow_add hlog_pos, show q + 1 = p by
              dsimp only [q, p]; field_simp [(by linarith : n + 2 ≠ 0)]; ring]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [neg_zero] using hsum.neg) hsum ?_ ?_
    · filter_upwards [hcomb_ev] with r hr; exact (abs_le.mp hr).1
    · filter_upwards [hcomb_ev] with r hr; exact (abs_le.mp hr).2

private lemma tendsto_theta_div4_mul_log_lin_zero {S n A B : ℝ} (hS : 0 ≤ S) (hn : 0 < n) :
    Filter.Tendsto (fun r : ℝ ↦ theta S n (r / 4) * (A + B * Real.log r))
      Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le hS with rfl | hSpos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with r hr
    rw [theta_def, mul_zero, zero_div, Real.zero_rpow (by positivity),
      min_eq_right zero_le_one, mul_zero, zero_mul]
  · let p : ℝ := 1 / (n + 2)
    have hp : 0 < p := by positivity
    let K : ℝ := ((n + 2) / n) * (1152 * S) ^ p
    have hK_nn : 0 ≤ K := by positivity
    have h1 : Filter.Tendsto (fun r : ℝ ↦ (K * |A|) * r ^ (-p)) Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_rpow_neg_atTop hp).const_mul (K * |A|)
    have h2 : Filter.Tendsto (fun r : ℝ ↦ (K * |B|) * (Real.log r / r ^ p))
        Filter.atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_log_div_rpow_atTop hp).const_mul (K * |B|)
    have hsum : Filter.Tendsto
        (fun r : ℝ ↦ (K * |A|) * r ^ (-p) + (K * |B|) * (Real.log r / r ^ p))
        Filter.atTop (nhds 0) := by
      simpa only [add_zero] using h1.add h2
    have hcomb_ev : ∀ᶠ r : ℝ in Filter.atTop,
        |theta S n (r / 4) * (A + B * Real.log r)| ≤
          (K * |A|) * r ^ (-p) + (K * |B|) * (Real.log r / r ^ p) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
      have hr_pos : 0 < r := zero_lt_one.trans_le hr
      have hθ_nn : 0 ≤ theta S n (r / 4) := theta_nonneg hS hn (by positivity)
      have hθ_le : theta S n (r / 4) ≤ K * r ^ (-p) := by
        dsimp only [K]
        rw [theta_def, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (min_le_right 1 _).trans_eq ?_
        rw [show 288 * S / (r / 4) = (1152 * S) * r⁻¹ by ring,
          Real.mul_rpow (by positivity) (by positivity),
          Real.inv_rpow hr_pos.le, Real.rpow_neg hr_pos.le]
      have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr
      have hab : |A + B * Real.log r| ≤ |A| + |B| * Real.log r := by
        calc |A + B * Real.log r| ≤ |A| + |B * Real.log r| := abs_add_le _ _
          _ = |A| + |B| * Real.log r := by rw [abs_mul, abs_of_nonneg hlog_nn]
      rw [abs_mul, abs_of_nonneg hθ_nn]
      calc theta S n (r / 4) * |A + B * Real.log r|
          ≤ (K * r ^ (-p)) * (|A| + |B| * Real.log r) :=
            mul_le_mul hθ_le hab (abs_nonneg _) (by positivity)
        _ = (K * |A|) * r ^ (-p) + (K * |B|) * (Real.log r / r ^ p) := by
            rw [Real.rpow_neg hr_pos.le, div_eq_mul_inv]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [neg_zero] using hsum.neg) hsum ?_ ?_
    · filter_upwards [hcomb_ev] with r hr; exact (abs_le.mp hr).1
    · filter_upwards [hcomb_ev] with r hr; exact (abs_le.mp hr).2

private lemma eight_mul_R_le_eight_mul_varScaleThreshold (R p : ℝ) :
    8 * R ≤ 8 * varScaleThreshold R p := by
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hle : max 1 (8 * R) ≤ max (max 4 (8 * R)) (4 * p ^ 2) :=
    (max_le_max_right (8 * R) (by norm_num : (1 : ℝ) ≤ 4)).trans (le_max_left _ _)
  have hexp : Real.exp (max 1 (8 * R)) ≤ varScaleThreshold R p := by
    rw [varScaleThreshold_def]; exact Real.exp_le_exp.mpr hle
  have h1 : 8 * R ≤ max 1 (8 * R) := by
    rcases le_or_gt R 0 with hR | hR
    · exact (by linarith : 8 * R ≤ 0).trans (zero_le_one.trans (le_max_left 1 _))
    · linarith [le_max_right (1 : ℝ) (8 * R)]
  have h2 : max 1 (8 * R) ≤ Real.exp (max 1 (8 * R)) := by
    linarith [Real.add_one_le_exp (max 1 (8 * R))]
  have hR_le : R ≤ Real.exp (max 1 (8 * R)) := by
    rcases le_or_gt R 0 with hR | hR
    · exact hR.trans (Real.exp_pos _).le
    · have := le_max_right (1 : ℝ) (8 * R)
      linarith [Real.add_one_le_exp (max 1 (8 * R))]
  exact hR_le.trans hexp

private lemma poly_deg_log_bound {b : X → X → ℝ} {ρ : X → X → ℝ} (o : X) {M_deg k A₀ r : ℝ}
    (hk : 0 ≤ k) (hA₀ : 1 ≤ A₀) (hr : 1 ≤ r)
    (hdeg : ∀ s : ℝ, 1 ≤ s → setSup (weightedDegree b) (intrinsicBall ρ o s) ≤ M_deg * s ^ k) :
    Real.log (max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (A₀ * r)))) ≤
      Real.log (max 1 (M_deg * A₀ ^ k)) + k * Real.log r := by
  have hAr : 1 ≤ A₀ * r := one_le_mul_of_one_le_of_one_le hA₀ hr
  have hball := hdeg (A₀ * r) hAr
  have hpos : 0 < max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (A₀ * r))) :=
    zero_lt_one.trans_le (le_max_left 1 _)
  have hrk : 1 ≤ r ^ k := Real.one_le_rpow hr hk
  have hM_le : max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (A₀ * r))) ≤
      max 1 (M_deg * A₀ ^ k) * r ^ k := by
    refine max_le (one_le_mul_of_one_le_of_one_le (le_max_left 1 _) hrk) ?_
    refine hball.trans ?_
    rw [Real.mul_rpow (zero_le_one.trans hA₀) (zero_le_one.trans hr), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right 1 _) (Real.rpow_nonneg (zero_le_one.trans hr) _)
  have hlog := Real.log_le_log hpos hM_le
  rwa [Real.log_mul (zero_lt_one.trans_le (le_max_left 1 _)).ne'
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le hr) _).ne',
    Real.log_rpow (zero_lt_one.trans_le hr)] at hlog

/-- Under polynomial degree growth $\|\deg\|_{B_o(r)} \le M r^k$ ($k \ge 0$), the canonical
counting-measure scale `countingConvScaleA` stays uniformly bounded by the constant
`polyDegConstScaleA (max 1 C) n` for all sufficiently large radii $r \ge R_*$. -/
theorem countingConvScaleA_le_const_of_polyDegreeGrowth {b : X → X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b (fun _ ↦ 1) ρ) (hdiam : intrinsicDiam ρ = ⊤) (o : X)
    {R C n M_deg k : ℝ} (hRS : countingFwdThreshold (jumpSize b ρ) ≤ R)
    (hn : 0 < n) (hk : 0 ≤ k)
    (hdeg : ∀ r : ℝ, 1 ≤ r → setSup (weightedDegree b) (intrinsicBall ρ o r) ≤ M_deg * r ^ k)
    (hVD : VolumeDoublingGlobal (fun _ ↦ 1) ρ
      (fun x r R' ↦ C * phiFull b (fun _ ↦ 1) (jumpSize b ρ) R (fun _ _ ↦ n) x r R')
      (fun _ _ ↦ n) Set.univ) :
    let A₀ := polyDegConstScaleA (max 1 C) n
    ∃ R_star : ℝ, 8 * varScaleThreshold R (n + 3) ≤ R_star ∧
      ∀ r : ℝ, R_star ≤ r →
        2 ≤ countingConvScaleA b ρ R C n o r ∧
          countingConvScaleA b ρ R C n o r ≤ A₀ := by
  intro A₀
  let S := jumpSize b ρ
  let C₀ := max 1 C
  have hS_nn : 0 ≤ S := jumpSize_nonneg b ρ
  have hC₀ : 1 ≤ C₀ := le_max_left 1 C
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans_le hC₀
  have hA₀_nat : 2 ≤ polyDegConstNat C₀ n := two_le_polyDegConstNat hC₀ n
  have hA₀_ge_2 : 2 ≤ A₀ := by dsimp only [A₀]; rw [polyDegConstScaleA_def]; exact_mod_cast hA₀_nat
  have hA₀_ge_1 : 1 ≤ A₀ := (by norm_num : (1 : ℝ) ≤ 2).trans hA₀_ge_2
  have hA₀_ge_exp : Real.exp ((2 : ℝ) ^ (n + 2) * Real.exp 1 * C₀ ^ 2 * 4) ≤ A₀ := by
    dsimp only [A₀]; rw [polyDegConstScaleA_def]
    exact (le_max_left _ _).trans (Nat.le_ceil _)
  have hA₀_ge_ch : choiceScaleA n C₀ C₀ 2 1 ≤ A₀ := by
    dsimp only [A₀]; rw [polyDegConstScaleA_def]
    exact (le_max_right _ _).trans (Nat.le_ceil _)
  let B₁ : ℝ := Real.log (max 1 M_deg)
  have hlim1 : Filter.Tendsto
      (fun r : ℝ ↦ (n / 2) * (theta S n ((Real.log r) ^ (n + 3) / 16) * (B₁ + k * Real.log r)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_theta_mul_log_lin_zero (A := B₁) (B := k) hS_nn hn).const_mul (n / 2)
  have hexp1_lim : Filter.Tendsto
      (fun r : ℝ ↦ Real.exp ((n / 2) *
        (theta S n ((Real.log r) ^ (n + 3) / 16) * (B₁ + k * Real.log r))))
      Filter.atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp hlim1
  obtain ⟨R_t1, hR_t1⟩ := Filter.eventually_atTop.mp
    (hexp1_lim.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  let B₂ : ℝ := Real.log (max 1 (M_deg * (2 * A₀) ^ k))
  have hlim2 : Filter.Tendsto
      (fun r : ℝ ↦ (n / 2) * (theta S n (r / 4) * (B₂ + k * Real.log r)))
      Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_theta_div4_mul_log_lin_zero (A := B₂) (B := k) hS_nn hn).const_mul (n / 2)
  have hexp2_lim : Filter.Tendsto
      (fun r : ℝ ↦ Real.exp ((n / 2) * (theta S n (r / 4) * (B₂ + k * Real.log r))))
      Filter.atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      (Real.continuous_exp.tendsto 0).comp hlim2
  obtain ⟨R_t2, hR_t2⟩ := Filter.eventually_atTop.mp
    (hexp2_lim.eventually (Iic_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  let R_star := max (max 1 (8 * varScaleThreshold R (n + 3))) (max R_t1 R_t2)
  refine ⟨R_star, (le_max_right 1 _).trans (le_max_left _ _), fun r hr ↦
    ⟨two_le_countingConvScaleA b ρ R C n o r, ?_⟩⟩
  have hr1 : 1 ≤ r := ((le_max_left 1 _).trans (le_max_left _ _)).trans hr
  have hr_v : 8 * varScaleThreshold R (n + 3) ≤ r :=
    ((le_max_right 1 _).trans (le_max_left _ _)).trans hr
  have hr_t1 : R_t1 ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have hr_t2 : R_t2 ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
  have h288S : 288 * S + 1 ≤ R := by linarith [countingFwdThreshold_def S]
  have hRpos : 0 < R := (countingFwdThreshold_pos hS_nn).trans_le hRS
  have h8R_le : 8 * R ≤ r :=
    (eight_mul_R_le_eight_mul_varScaleThreshold R (n + 3)).trans hr_v
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hnot_lt : ¬ r < varScaleThreshold R (n + 3) := by
    rw [varScaleThreshold_def] at hr_v ⊢
    have hpos_e : 0 < Real.exp (max (max 4 (8 * R)) (4 * (n + 3) ^ 2)) := Real.exp_pos _
    linarith
  have hr'_eq : innerScale R (n + 3) r = (Real.log r) ^ (n + 3) := by
    rw [innerScale_def, ite_eq_right]; exact fun h ↦ False.elim (hnot_lt h)
  have hlog_deg1 : Real.log (max 1 (setSup (weightedDegree b) (intrinsicBall ρ o r))) ≤
      B₁ + k * Real.log r := by
    have h := poly_deg_log_bound o hk le_rfl hr1 hdeg
    simpa only [Real.one_rpow, mul_one, one_mul] using h
  let φ_r := max 1 (setSup (weightedDegree b) (intrinsicBall ρ o r))
  let Φ_r := φ_r ^ ((n / 2) * theta S n (innerScale R (n + 3) r / 16))
  have hφ_pos : 0 < φ_r := zero_lt_one.trans_le (le_max_left 1 _)
  have hlog_nn : 0 ≤ Real.log r := Real.log_nonneg hr1
  have hθ1_nn : 0 ≤ theta S n ((Real.log r) ^ (n + 3) / 16) :=
    theta_nonneg hS_nn hn (div_nonneg (Real.rpow_nonneg hlog_nn _) (by norm_num))
  have hΦ_le_2 : Φ_r ≤ 2 := by
    calc Φ_r = Real.exp ((n / 2) *
          (theta S n ((Real.log r) ^ (n + 3) / 16) * Real.log φ_r)) := by
          dsimp only [Φ_r]; rw [hr'_eq, Real.rpow_def_of_pos hφ_pos]; congr 1; ring
      _ ≤ Real.exp ((n / 2) *
            (theta S n ((Real.log r) ^ (n + 3) / 16) * (B₁ + k * Real.log r))) := by
          refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hlog_deg1 hθ1_nn) (by positivity))
      _ ≤ 2 := hR_t1 r hr_t1
  have hΦ_nn : 0 ≤ Φ_r := Real.rpow_nonneg hφ_pos.le _
  have hΦ_sq : Φ_r ^ 2 ≤ 4 := by nlinarith only [hΦ_le_2, hΦ_nn]
  have hExp : Real.exp ((2 : ℝ) ^ (n + 2) * Real.exp 1 * C₀ ^ 2 * Φ_r ^ 2) ≤
      (polyDegConstNat C₀ n : ℝ) := by
    calc Real.exp ((2 : ℝ) ^ (n + 2) * Real.exp 1 * C₀ ^ 2 * Φ_r ^ 2)
        ≤ Real.exp ((2 : ℝ) ^ (n + 2) * Real.exp 1 * C₀ ^ 2 * 4) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hΦ_sq (by positivity))
      _ ≤ (polyDegConstNat C₀ n : ℝ) := hA₀_ge_exp
  have hPhi_large_le : ∀ z ∈ intrinsicBall ρ o (2 * A₀ * r),
      ∀ s R' : ℝ, r / 4 ≤ s → s ≤ R' → R' ≤ 2 * A₀ * r →
        phiLarge b (fun _ ↦ 1) S (fun _ _ ↦ n) z s R' ≤ 2 := by
    intro z hz s R' hs _ _
    have hθ_le : theta S n s ≤ theta S n (r / 4) :=
      theta_anti_right hS_nn hn (by linarith only [hr_pos]) hs
    have hdeg_z : weightedDegree b z ≤ setSup (weightedDegree b) (intrinsicBall ρ o (2 * A₀ * r)) :=
      (le_abs_self _).trans (abs_le_setSup_of_finite (hG.hballs o (2 * A₀ * r)) hz)
    have hlog_deg2 : Real.log (max 1 (weightedDegree b z)) ≤ B₂ + k * Real.log r := by
      have h2A_ge1 : 1 ≤ 2 * A₀ := by linarith only [hA₀_ge_1]
      have hz_pos : 0 < max 1 (weightedDegree b z) := zero_lt_one.trans_le (le_max_left 1 _)
      have hsub : max 1 (weightedDegree b z) ≤
          max 1 (setSup (weightedDegree b) (intrinsicBall ρ o (2 * A₀ * r))) :=
        max_le_max_left 1 hdeg_z
      exact (Real.log_le_log hz_pos hsub).trans (poly_deg_log_bound o hk h2A_ge1 hr1 hdeg)
    have hmax_pos : 0 < max 1 (weightedDegree b z) := zero_lt_one.trans_le (le_max_left 1 _)
    have hθs_nn : 0 ≤ theta S n s := theta_nonneg hS_nn hn (by linarith only [hr_pos, hs])
    have hlog_max_nn : 0 ≤ Real.log (max 1 (weightedDegree b z)) :=
      Real.log_nonneg (le_max_left 1 _)
    rw [phiLarge_def, nuTerm_def, normWeightedDegree_apply, div_one,
      ← Real.rpow_mul hmax_pos.le, Real.rpow_def_of_pos hmax_pos]
    calc Real.exp (Real.log (max 1 (weightedDegree b z)) * (n / 2 * theta S n s))
        ≤ Real.exp ((n / 2) * (theta S n (r / 4) * (B₂ + k * Real.log r))) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : Real.log (max 1 (weightedDegree b z)) * (n / 2 * theta S n s) =
              (n / 2) * (theta S n s * Real.log (max 1 (weightedDegree b z))) := by ring
          rw [h1]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hθ_le hlog_deg2 hlog_max_nn (theta_nonneg hS_nn hn (by positivity))
      _ ≤ 2 := hR_t2 r hr_t2
  have hVD_rd : VolumeDoubling (fun _ ↦ 1) ρ (r / 4) (2 * A₀ * r) (fun _ _ _ ↦ C₀ * 2)
      (fun _ _ ↦ n) (intrinsicBall ρ o (2 * A₀ * r)) := by
    intro z hz s R' hs hsR' hR'2Ar
    have hsR : R ≤ s := by linarith only [hs, h8R_le, hRpos]
    have hv := hVD z trivial s R' (hRpos.trans_le hsR) hsR'
    dsimp only at hv
    rw [phiFull_of_ge hsR] at hv
    have hphi := hPhi_large_le z hz s R' hs hsR' hR'2Ar
    have hpow_nn : 0 ≤ (R' / s) ^ n := Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) n
    have hC_le : C ≤ C₀ := le_max_right 1 C
    exact hv.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hC_le hphi (phiLarge_pos _ _ _ _ _ _ _).le hC₀_pos.le) hpow_nn)
  obtain ⟨h8A, hε_pos, _, _, hAη⟩ :=
    choiceScaleA_estimates hn hC₀ hC₀ (by norm_num : (1 : ℝ) ≤ 2) le_rfl hA₀_ge_ch
  have hrd := reverse_volumeDoubling hG o (r_hat := r / 4) (r := 2 * A₀ * r)
    (by linarith only [hS_nn, h288S, h8R_le]) (by nlinarith only [hr_pos, hA₀_ge_1])
    (by simp [hdiam]) hn hC₀ (by norm_num : (1 : ℝ) ≤ 2) hVD_rd (r₁ := r) (r₂ := A₀ * r)
    (by linarith only [hr_pos]) (le_mul_of_one_le_left hr_pos.le hA₀_ge_1) (by linarith)
  rw [mul_div_cancel_right₀ A₀ hr_pos.ne'] at hrd
  let ε : ℝ := 2 / (C₀ * C₀ ^ 11 * Real.log A₀)
  let η : ℝ := (2 : ℝ) ^ (-(21 * n)) * C₀ ^ (-10 : ℝ) * (2 : ℝ) ^ (-10 : ℝ)
  have hlogA_pos : 0 < Real.log A₀ := Real.log_pos (by linarith only [h8A])
  have hε_le : ε ≤ 2 / (C₀ * Real.log A₀) := by
    dsimp only [ε]
    refine div_le_div_of_nonneg_left (by norm_num) (mul_pos hC₀_pos hlogA_pos) ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC₀_pos.le (one_le_pow₀ hC₀))
      hlogA_pos.le
  have hm_nn : 0 ≤ subsetMeasure (fun _ ↦ (1 : ℝ)) (intrinsicBall ρ o r) :=
    subsetMeasure_nonneg (fun _ ↦ zero_le_one) _
  have h2ε_le : (2 : ℝ) / ε ≤ (1 / 2) * A₀ ^ η := by dsimp only [ε, η]; linarith only [hAη]
  have hm_mul : (1 / ε) * subsetMeasure (fun _ ↦ (1 : ℝ)) (intrinsicBall ρ o r) ≤
      subsetMeasure (fun _ ↦ (1 : ℝ)) (intrinsicBall ρ o (A₀ * r)) := by
    have h12 : (1 : ℝ) / ε ≤ 2 / ε := div_le_div_of_nonneg_right one_le_two hε_pos.le
    exact (mul_le_mul_of_nonneg_right (h12.trans h2ε_le) hm_nn).trans hrd
  have hGr : subsetMeasure (fun _ ↦ (1 : ℝ)) (intrinsicBall ρ o r) ≤
      (2 / (C₀ * Real.log (polyDegConstNat C₀ n : ℝ))) *
        subsetMeasure (fun _ ↦ (1 : ℝ))
          (intrinsicBall ρ o ((polyDegConstNat C₀ n : ℝ) * r)) := by
    rw [← polyDegConstScaleA_def C₀ n]
    calc subsetMeasure (fun _ ↦ (1 : ℝ)) (intrinsicBall ρ o r)
        = ε * ((1 / ε) * subsetMeasure (fun _ ↦ (1 : ℝ)) (intrinsicBall ρ o r)) := by
          rw [← mul_assoc, mul_one_div_cancel hε_pos.ne', one_mul]
      _ ≤ ε * subsetMeasure (fun _ ↦ (1 : ℝ)) (intrinsicBall ρ o (A₀ * r)) :=
          mul_le_mul_of_nonneg_left hm_mul hε_pos.le
      _ ≤ (2 / (C₀ * Real.log A₀)) *
            subsetMeasure (fun _ ↦ (1 : ℝ)) (intrinsicBall ρ o (A₀ * r)) :=
          mul_le_mul_of_nonneg_right hε_le (subsetMeasure_nonneg (fun _ ↦ zero_le_one) _)
  have hle := countingConvScaleA_le_of_spec hA₀_nat hExp hGr
  simpa only [← polyDegConstScaleA_def C₀ n] using hle

private lemma tendsto_log_mul_iotaScale_atTop {R n : ℝ} (_hn : 0 < n) :
    Filter.Tendsto (fun r : ℝ ↦ Real.log r * iotaScale R (n + 3) r)
      Filter.atTop (nhds (1 / 2)) := by
  have hlog_div : Filter.Tendsto (fun r : ℝ ↦ Real.log (Real.log r) / Real.log r)
      Filter.atTop (nhds 0) := tendsto_log_div_self_atTop.comp Real.tendsto_log_atTop
  have hratio_lim : Filter.Tendsto
      (fun r : ℝ ↦ 1 - (n + 3) * (Real.log (Real.log r) / Real.log r))
      Filter.atTop (nhds 1) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hlog_div.const_mul (n + 3))
  have hq : Filter.Tendsto
      (fun r : ℝ ↦ 1 / (2 * (1 - (n + 3) * (Real.log (Real.log r) / Real.log r))))
      Filter.atTop (nhds (1 / (2 * 1))) :=
    tendsto_const_nhds.div (hratio_lim.const_mul 2) (by norm_num)
  rw [mul_one] at hq
  refine hq.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (Real.exp (Real.exp 2)),
    Filter.eventually_ge_atTop (varScaleThreshold R (n + 3)),
    hratio_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))]
    with r hr hrv hpos
  have hlog_gt1 : 1 < Real.log r := by
    have h1 := Real.log_lt_log (Real.exp_pos _) hr; rw [Real.log_exp] at h1
    have h2 := Real.add_one_le_exp 2; linarith only [h1, h2]
  have hlog_pos : 0 < Real.log r := zero_lt_one.trans hlog_gt1
  have hr_pos : 0 < r := (Real.exp_pos _).trans hr
  have hr'_pos : 0 < (Real.log r) ^ (n + 3) := Real.rpow_pos_of_pos hlog_pos _
  rw [iotaScale_def, ite_eq_right (not_lt.mpr hrv),
    Real.log_div hr_pos.ne' hr'_pos.ne', Real.log_rpow hlog_pos]
  have hnz : 1 - (n + 3) * (Real.log (Real.log r) / Real.log r) ≠ 0 :=
    (by linarith only [Set.mem_Ioi.mp hpos] :
      0 < 1 - (n + 3) * (Real.log (Real.log r) / Real.log r)).ne'
  have hlog_ne : Real.log r ≠ 0 := hlog_pos.ne'
  field_simp [hlog_ne, hnz]

private lemma tendsto_iotaScale_atTop {R n : ℝ} (hn : 0 < n) :
    Filter.Tendsto (fun r : ℝ ↦ iotaScale R (n + 3) r) Filter.atTop (nhds 0) := by
  have h0 : Filter.Tendsto (fun r : ℝ ↦ (Real.log r)⁻¹ * (Real.log r * iotaScale R (n + 3) r))
      Filter.atTop (nhds (0 * (1 / 2))) :=
    (Real.tendsto_log_atTop.inv_tendsto_atTop).mul (tendsto_log_mul_iotaScale_atTop hn)
  rw [zero_mul] at h0
  refine h0.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with r hr
  have hlog_ne : Real.log r ≠ 0 := (Real.log_pos hr).ne'
  field_simp [hlog_ne]

/-- **Asymptotic Faber-Krahn dimension bounds under polynomial degree growth** (`main.tex:461–500`):
if $\|\deg\|_{B_o(r)} \le M r^k$ ($k \ge 0$), then for every scale factor $A$ eventually bounded
between $1$ and $A_{\max}$ at $o$, the repaired variable dimension $n'_o(r)$ is bounded above
and below on `Filter.atTop` and satisfies
$n \le \liminf_{r \to \infty} n'_o(r) \le \limsup_{r \to \infty} n'_o(r) \le n (2 + k) / 2$. -/
theorem polyDegreeGrowth_dim_liminf_limsup_bounds {b : X → X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b (fun _ ↦ 1) ρ) (o : X) {R n M_deg k : ℝ}
    {A : X → ℝ → ℝ} {R_b A_max : ℝ} (hRpos : 0 < R) (hn : 0 < n) (hk : 0 ≤ k)
    (hA_lo : ∀ r : ℝ, R_b ≤ r → 1 ≤ A o r)
    (hA_hi : ∀ r : ℝ, R_b ≤ r → A o r ≤ A_max)
    (hdeg : ∀ r : ℝ, 1 ≤ r → setSup (weightedDegree b) (intrinsicBall ρ o r) ≤ M_deg * r ^ k) :
    let n'_o : ℝ → ℝ := fun r ↦ convVarDim b (fun _ ↦ 1) ρ R A (fun _ _ ↦ n) o r
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop n'_o ∧
      Filter.IsBoundedUnder (· ≥ ·) Filter.atTop n'_o ∧
      n ≤ Filter.liminf n'_o Filter.atTop ∧
      Filter.liminf n'_o Filter.atTop ≤ Filter.limsup n'_o Filter.atTop ∧
      Filter.limsup n'_o Filter.atTop ≤ n * (2 + k) / 2 := by
  intro n'_o
  have hA_max : 1 ≤ A_max := (hA_lo R_b le_rfl).trans (hA_hi R_b le_rfl)
  let R_thr := max (max (Real.exp (Real.exp 2)) R_b) (max 1 (8 * varScaleThreshold R (n + 3)))
  have h_ge_n : ∀ᶠ r : ℝ in Filter.atTop, n ≤ n'_o r := by
    filter_upwards [Filter.eventually_ge_atTop R_thr] with r hr
    have hr_v : 8 * varScaleThreshold R (n + 3) ≤ r :=
      ((le_max_right 1 _).trans (le_max_right _ _)).trans hr
    have hr_b : R_b ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans hr
    dsimp only [n'_o]
    rw [convVarDim_counting_of_ge hG.isPseudometric hRpos hn hr_v (hA_lo r hr_b)]
    exact le_max_left n _
  have hbdd_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop n'_o := ⟨n, h_ge_n⟩
  let C_c : ℝ := 2 * Real.log (2 * A_max) + Real.log (max 1 M_deg)
  let ι_fn : ℝ → ℝ := fun r ↦ iotaScale R (n + 3) r
  let U : ℝ → ℝ := fun r ↦
    max n (n * C_c * ι_fn r + n * (2 + k) * (Real.log r * ι_fn r))
  have hlog_ι_lim := tendsto_log_mul_iotaScale_atTop (R := R) hn
  have hι_lim := tendsto_iotaScale_atTop (R := R) hn
  have hU_lim : Filter.Tendsto U Filter.atTop (nhds (n * (2 + k) / 2)) := by
    have hlin : Filter.Tendsto
        (fun r : ℝ ↦ n * C_c * ι_fn r + n * (2 + k) * (Real.log r * ι_fn r))
        Filter.atTop (nhds (n * C_c * 0 + n * (2 + k) * (1 / 2))) :=
      (hι_lim.const_mul (n * C_c)).add (hlog_ι_lim.const_mul (n * (2 + k)))
    have hmax : max n (n * C_c * 0 + n * (2 + k) * (1 / 2)) = n * (2 + k) / 2 := by
      have hsimp : n * C_c * 0 + n * (2 + k) * (1 / 2) = n * (2 + k) / 2 := by ring
      rw [hsimp, max_eq_right]; nlinarith only [hn, hk]
    rw [← hmax]
    exact (continuous_const.max continuous_id).continuousAt.tendsto.comp hlin
  have hle_U : ∀ᶠ r : ℝ in Filter.atTop, n'_o r ≤ U r := by
    filter_upwards [Filter.eventually_ge_atTop R_thr,
      Filter.eventually_ge_atTop (varScaleThreshold R (n + 3))] with r hr hrv
    have hr_v : 8 * varScaleThreshold R (n + 3) ≤ r :=
      ((le_max_right 1 _).trans (le_max_right _ _)).trans hr
    have hr1 : 1 ≤ r := ((le_max_left 1 _).trans (le_max_right _ _)).trans hr
    have hr_b : R_b ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans hr
    have hA1 : 1 ≤ A o r := hA_lo r hr_b
    have hA_le : A o r ≤ A_max := hA_hi r hr_b
    have hlog_gt1 : 1 < Real.log r := by
      have h1 : Real.exp 2 < r := by
        have hlt : Real.exp 2 < Real.exp (Real.exp 2) :=
          Real.exp_lt_exp.mpr (by linarith [Real.add_one_le_exp (2 : ℝ)])
        exact hlt.trans_le (((le_max_left _ _).trans (le_max_left _ _)).trans hr)
      have h2 := Real.log_lt_log (Real.exp_pos 2) h1; rw [Real.log_exp] at h2; linarith
    have hlog_pos : 0 < Real.log r := zero_lt_one.trans hlog_gt1
    have hAr1 : 1 ≤ 2 * A o r * r := by nlinarith only [hA1, hr1]
    have hι_nn : 0 ≤ ι_fn r := by
      dsimp only [ι_fn]
      have hι_bounds := (innerScale_and_iotaScale_bounds (zero_lt_one.trans_le hr1)
        ((eight_mul_R_le_eight_mul_varScaleThreshold R (n + 3)).trans hr_v)
        (by linarith : 1 ≤ n + 3)).2.2.2.1
      exact hι_bounds.le
    dsimp only [n'_o]
    rw [convVarDim_counting_of_ge hG.isPseudometric hRpos hn hr_v hA1]
    have hι_eq : 1 / (2 * Real.log (r / (Real.log r) ^ (n + 3))) = ι_fn r := by
      dsimp only [ι_fn]; rw [iotaScale_def, ite_eq_right (not_lt.mpr hrv)]
    rw [hι_eq]
    refine max_le (le_max_left n _) (le_trans ?_ (le_max_right n _))
    let P := max 1 ((2 * A o r * r) ^ 2) *
      max 1 (setSup (weightedDegree b) (intrinsicBall ρ o r))
    have hP_pos : 0 < P :=
      mul_pos (zero_lt_one.trans_le (le_max_left 1 _)) (zero_lt_one.trans_le (le_max_left 1 _))
    rw [Real.log_rpow hP_pos,
      Real.log_mul (zero_lt_one.trans_le (le_max_left 1 _)).ne'
        (zero_lt_one.trans_le (le_max_left 1 _)).ne']
    have hsq_le : Real.log (max 1 ((2 * A o r * r) ^ 2)) ≤
        2 * Real.log (2 * A_max) + 2 * Real.log r := by
      have h1 : 1 ≤ (2 * A o r * r) ^ 2 := by nlinarith only [hAr1]
      have hle_max : 2 * A o r ≤ 2 * A_max := by linarith only [hA_le]
      rw [max_eq_right h1, Real.log_pow, Real.log_mul (by linarith only [hA1])
        (zero_lt_one.trans_le hr1).ne']
      have hlog_A := Real.log_le_log (by linarith only [hA1] : 0 < 2 * A o r) hle_max
      push_cast; linarith only [hlog_A]
    have hdeg_log : Real.log (max 1 (setSup (weightedDegree b) (intrinsicBall ρ o r))) ≤
        Real.log (max 1 M_deg) + k * Real.log r := by
      simpa only [Real.one_rpow, mul_one, one_mul] using poly_deg_log_bound o hk le_rfl hr1 hdeg
    have hsum_le : Real.log (max 1 ((2 * A o r * r) ^ 2)) +
        Real.log (max 1 (setSup (weightedDegree b) (intrinsicBall ρ o r))) ≤
        C_c + (2 + k) * Real.log r := by
      dsimp only [C_c]; linarith only [hsq_le, hdeg_log]
    have hexp_nn : 0 ≤ n * ι_fn r := mul_nonneg hn.le hι_nn
    calc n * ι_fn r * (Real.log (max 1 ((2 * A o r * r) ^ 2)) +
          Real.log (max 1 (setSup (weightedDegree b) (intrinsicBall ρ o r))))
        ≤ n * ι_fn r * (C_c + (2 + k) * Real.log r) :=
          mul_le_mul_of_nonneg_left hsum_le hexp_nn
      _ = n * C_c * ι_fn r + n * (2 + k) * (Real.log r * ι_fn r) := by ring
  have hU_bdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop U := hU_lim.isBoundedUnder_le
  have hbdd_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop n'_o := by
    refine ⟨n * (2 + k) / 2 + 1, Filter.eventually_map.mpr ?_⟩
    filter_upwards [hle_U,
      hU_lim.eventually (Iic_mem_nhds (lt_add_one (n * (2 + k) / 2)))] with r hr1 hr2
    exact hr1.trans hr2
  have hliminf_ge : n ≤ Filter.liminf n'_o Filter.atTop :=
    Filter.le_liminf_of_le hbdd_le.isCoboundedUnder_ge h_ge_n
  have hliminf_le_limsup : Filter.liminf n'_o Filter.atTop ≤ Filter.limsup n'_o Filter.atTop :=
    Filter.liminf_le_limsup hbdd_le hbdd_ge
  have hlimsup_le : Filter.limsup n'_o Filter.atTop ≤ n * (2 + k) / 2 := by
    have h1 := Filter.limsup_le_limsup hle_U hbdd_ge.isCoboundedUnder_le hU_bdd
    rwa [hU_lim.limsup_eq] at h1
  exact ⟨hbdd_le, hbdd_ge, hliminf_ge, hliminf_le_limsup, hlimsup_le⟩

/-- Exact convergence of `convVarDim` along any filter `l ≤ Filter.atTop` where $A_o(r)$ is
bounded between $1$ and $A_{\max}$ and $\ln \max(1, \|\deg\|_{B_o(r)}) / \ln r \to k_0 \ge 0$. -/
theorem tendsto_convVarDim_of_deg_log_tendsto {b : X → X → ℝ} {ρ : X → X → ℝ}
    (hρ : IsPseudometric ρ) (o : X) {R n k₀ : ℝ} {A : X → ℝ → ℝ}
    {R_b A_max : ℝ} {l : Filter ℝ} (hl : l ≤ Filter.atTop)
    (hRpos : 0 < R) (hn : 0 < n) (hk₀ : 0 ≤ k₀)
    (hA_lo : ∀ r : ℝ, R_b ≤ r → 1 ≤ A o r)
    (hA_hi : ∀ r : ℝ, R_b ≤ r → A o r ≤ A_max)
    (hdeg_lim : Filter.Tendsto
      (fun r : ℝ ↦ Real.log (max 1 (setSup (weightedDegree b) (intrinsicBall ρ o r))) /
        Real.log r)
      l (nhds k₀)) :
    Filter.Tendsto (fun r ↦ convVarDim b (fun _ ↦ 1) ρ R A (fun _ _ ↦ n) o r) l
      (nhds (n * (2 + k₀) / 2)) := by
  have hA_max : 1 ≤ A_max := (hA_lo R_b le_rfl).trans (hA_hi R_b le_rfl)
  let M_A : ℝ := 2 * Real.log (2 * A_max)
  have hM_A_nn : 0 ≤ M_A := by
    have h1 : 1 ≤ 2 * A_max := by linarith only [hA_max]
    exact mul_nonneg zero_le_two (Real.log_nonneg h1)
  have hlogA_zero : Filter.Tendsto
      (fun r : ℝ ↦ (2 * Real.log (2 * A o r)) / Real.log r) l (nhds 0) := by
    have hup : Filter.Tendsto (fun r : ℝ ↦ M_A / Real.log r) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h_atTop : Filter.Tendsto
        (fun r : ℝ ↦ (2 * Real.log (2 * A o r)) / Real.log r) Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (max R_b (Real.exp 1))] with r hr
        have hA1 : 1 ≤ A o r := hA_lo r ((le_max_left _ _).trans hr)
        have hlog_r_pos : 0 < Real.log r := by
          have h2 : Real.exp 1 ≤ r := (le_max_right _ _).trans hr
          exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
            ((Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) h2)
        have h2A1 : 1 ≤ 2 * A o r := by linarith only [hA1]
        exact div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg h2A1)) hlog_r_pos.le
      · filter_upwards [Filter.eventually_ge_atTop (max R_b (Real.exp 1))] with r hr
        have hA1 : 1 ≤ A o r := hA_lo r ((le_max_left _ _).trans hr)
        have hA_le : A o r ≤ A_max := hA_hi r ((le_max_left _ _).trans hr)
        have hlog_r_pos : 0 < Real.log r := by
          have h2 : Real.exp 1 ≤ r := (le_max_right _ _).trans hr
          exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
            ((Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) h2)
        have hlog_A : Real.log (2 * A o r) ≤ Real.log (2 * A_max) :=
          Real.log_le_log (by linarith only [hA1]) (by linarith only [hA_le])
        exact div_le_div_of_nonneg_right (by dsimp only [M_A]; linarith only [hlog_A])
          hlog_r_pos.le
    exact h_atTop.mono_left hl
  have hlog_ι := (tendsto_log_mul_iotaScale_atTop (R := R) hn).mono_left hl
  let g : ℝ → ℝ := fun r ↦
    n * ((2 * Real.log (2 * A o r)) / Real.log r + 2 +
      Real.log (max 1 (setSup (weightedDegree b) (intrinsicBall ρ o r))) / Real.log r) *
      (Real.log r * iotaScale R (n + 3) r)
  have hg_lim : Filter.Tendsto g l (nhds (n * (2 + k₀) / 2)) := by
    have h1 : Filter.Tendsto g l (nhds (n * (0 + 2 + k₀) * (1 / 2))) :=
      (((hlogA_zero.add tendsto_const_nhds).add hdeg_lim).const_mul n).mul hlog_ι
    simpa only [zero_add, show n * (2 + k₀) * (1 / 2) = n * (2 + k₀) / 2 by ring] using h1
  have hmax_lim : Filter.Tendsto (fun r ↦ max n (g r)) l (nhds (n * (2 + k₀) / 2)) := by
    have hmax_eq : max n (n * (2 + k₀) / 2) = n * (2 + k₀) / 2 := by
      rw [max_eq_right]; nlinarith only [hn, hk₀]
    rw [← hmax_eq]
    exact (continuous_const.max continuous_id).continuousAt.tendsto.comp hg_lim
  refine hmax_lim.congr' ?_
  have h_ev_atTop : ∀ᶠ r : ℝ in Filter.atTop,
      max n (g r) = convVarDim b (fun _ ↦ 1) ρ R A (fun _ _ ↦ n) o r := by
    filter_upwards [Filter.eventually_ge_atTop (max (max R_b (Real.exp 1))
      (8 * varScaleThreshold R (n + 3)))] with r hr
    have hr_b : R_b ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans hr
    have hr_e : Real.exp 1 ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans hr
    have hr_v : 8 * varScaleThreshold R (n + 3) ≤ r := (le_max_right _ _).trans hr
    have hnot_lt : ¬ r < varScaleThreshold R (n + 3) := by
      rw [varScaleThreshold_def] at hr_v ⊢
      have hpos_e : 0 < Real.exp (max (max 4 (8 * R)) (4 * (n + 3) ^ 2)) := Real.exp_pos _
      linarith
    have hA1 : 1 ≤ A o r := hA_lo r hr_b
    have hr1 : 1 ≤ r := ((by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1)).trans
      hr_e
    have hlog_pos : 0 < Real.log r :=
      lt_of_lt_of_le one_pos ((Real.log_exp 1).symm ▸ Real.log_le_log (Real.exp_pos 1) hr_e)
    rw [convVarDim_counting_of_ge hρ hRpos hn hr_v hA1]
    congr 1
    let P := max 1 ((2 * A o r * r) ^ 2) *
      max 1 (setSup (weightedDegree b) (intrinsicBall ρ o r))
    have hP_pos : 0 < P :=
      mul_pos (zero_lt_one.trans_le (le_max_left 1 _)) (zero_lt_one.trans_le (le_max_left 1 _))
    rw [Real.log_rpow hP_pos,
      Real.log_mul (zero_lt_one.trans_le (le_max_left 1 _)).ne'
        (zero_lt_one.trans_le (le_max_left 1 _)).ne']
    have hsq_eq : Real.log (max 1 ((2 * A o r * r) ^ 2)) =
        2 * Real.log (2 * A o r) + 2 * Real.log r := by
      have hAr1 : 1 ≤ 2 * A o r * r := by nlinarith only [hA1, hr1]
      have h1 : 1 ≤ (2 * A o r * r) ^ 2 := by nlinarith only [hAr1]
      rw [max_eq_right h1, Real.log_pow,
        Real.log_mul (by linarith only [hA1]) (zero_lt_one.trans_le hr1).ne']
      push_cast; ring
    rw [hsq_eq]
    dsimp only [g]
    rw [iotaScale_def, ite_eq_right hnot_lt]
    have hlog_ne : Real.log r ≠ 0 := hlog_pos.ne'
    field_simp [hlog_ne]
  exact hl h_ev_atTop

/-- **Unconditional counting-measure converse under polynomial degree growth** (`main.tex:461–500`):
no `(hA)` hypothesis is needed; `countingConvScaleA` yields global `FaberKrahnFrom` on `Set.univ`
from `8 * varScaleThreshold R (n + 3)`, stays bounded by `polyDegConstScaleA (max 1 C) n` above
some radius `R_star`, and satisfies the asymptotic dimension bounds
$n \le \liminf_{r \to \infty} n'_o(r) \le \limsup_{r \to \infty} n'_o(r) \le n (2 + k) / 2$. -/
theorem faberKrahn_converse_polyDegreeGrowth_counting {b : X → X → ℝ} {ρ : X → X → ℝ}
    (hG : IsIntrinsicPathMetric b (fun _ ↦ 1) ρ) (hdiam : intrinsicDiam ρ = ⊤) (o : X)
    {R C n M_deg k : ℝ} (hRS : countingFwdThreshold (jumpSize b ρ) ≤ R) (hC : 0 < C)
    (hn : 0 < n) (hk : 0 ≤ k)
    (hdeg : ∀ r : ℝ, 1 ≤ r → setSup (weightedDegree b) (intrinsicBall ρ o r) ≤ M_deg * r ^ k)
    (hGB : GaussianUpperBoundFrom b (fun _ ↦ 1) ρ R
      (fun x y s ↦ C * psiTerm b (fun _ ↦ 1) ρ (jumpSize b ρ) (fun _ _ ↦ n) x y s)
      (fun _ _ ↦ n) Set.univ)
    (hLR : LocalRegularityFrom (fun _ ↦ 1) ρ R
      (fun x _ ↦ C * nuTerm b (fun _ ↦ 1) x n) (fun _ _ ↦ n) Set.univ)
    (hVD : VolumeDoublingGlobal (fun _ ↦ 1) ρ
      (fun x r R' ↦ C * phiFull b (fun _ ↦ 1) (jumpSize b ρ) R (fun _ _ ↦ n) x r R')
      (fun _ _ ↦ n) Set.univ) :
    let A := countingConvScaleA b ρ R C n
    let n'_o : ℝ → ℝ := fun r ↦ convVarDim b (fun _ ↦ 1) ρ R A (fun _ _ ↦ n) o r
    FaberKrahnFrom b (fun _ ↦ 1) ρ (8 * varScaleThreshold R (n + 3))
      (convVarConst ρ R A (fun _ _ ↦ C) (fun _ _ ↦ n))
      (convVarDim b (fun _ ↦ 1) ρ R A (fun _ _ ↦ n)) Set.univ ∧
      (∃ R_star ≥ 8 * varScaleThreshold R (n + 3),
        ∀ r : ℝ, R_star ≤ r → 2 ≤ A o r ∧ A o r ≤ polyDegConstScaleA (max 1 C) n) ∧
      n ≤ Filter.liminf n'_o Filter.atTop ∧
      Filter.liminf n'_o Filter.atTop ≤ Filter.limsup n'_o Filter.atTop ∧
      Filter.limsup n'_o Filter.atTop ≤ n * (2 + k) / 2 := by
  intro A n'_o
  have hS_nn : 0 ≤ jumpSize b ρ := jumpSize_nonneg b ρ
  have hRpos : 0 < R := (countingFwdThreshold_pos hS_nn).trans_le hRS
  have hFK := gaussian_regularity_doubling_implies_faberKrahnFrom_counting hG hdiam hRS hC hn
    hGB hLR hVD
  obtain ⟨R_star, hR_star, hA_bdd⟩ :=
    countingConvScaleA_le_const_of_polyDegreeGrowth hG hdiam o hRS hn hk hdeg hVD
  obtain ⟨_, _, hliminf_ge, hlim_cmp, hlimsup_le⟩ :=
    polyDegreeGrowth_dim_liminf_limsup_bounds hG o hRpos hn hk
      (fun r _ ↦ one_le_countingConvScaleA b ρ R C n o r)
      (fun r hr ↦ (hA_bdd r hr).2) hdeg
  exact ⟨hFK, ⟨R_star, hR_star, hA_bdd⟩, hliminf_ge, hlim_cmp, hlimsup_le⟩

end PolynomialDegreeGrowth

/-! ### Finite-Diameter Counterexample on $K_2$ (`main.tex:445–452, 539–547`) -/

section Fin2Counterexample

/-- **Finite-diameter counterexample on $K_2$ (`Fin 2`, $\mathrm{diam} = 1$)**: refuting the
un-repaired converse of Theorems 1.2 and 1.3 (`thm:countingmainglobal`, `thm:generalmainglobal`)
when $\mathrm{diam}_\rho(X) = \infty$ is omitted. For all $R \ge 1$ (in particular
$R \ge 289 = R_0(1)$), $(K_2, b_{K_2}, 1, \rho_c)$ satisfies $G(R, 6 \Psi, 1)$, $L(R, 6 \nu, 1)$,
and $V(6 \Phi, 1)$, yet $FK(R_0, a', n')$ fails for all $R_0 \in \mathbb{R}$ and every positive
prefactor $a' > 0$. -/
theorem exists_counterexample_counting_general_converse_fin2 :
    ∃ (b : Fin 2 → Fin 2 → ℝ) (m : Fin 2 → ℝ) (ρ : Fin 2 → Fin 2 → ℝ),
      m = (fun _ ↦ 1) ∧
      IsIntrinsicPathMetric b m ρ ∧ jumpSize b ρ = 1 ∧ intrinsicDiam ρ ≠ ⊤ ∧
      (∀ R : ℝ, 1 ≤ R →
        GaussianUpperBoundFrom b m ρ R
          (fun x y s ↦ 6 * psiTerm b m ρ (jumpSize b ρ) (fun _ _ ↦ 1) x y s)
          (fun _ _ ↦ 1) Set.univ ∧
        LocalRegularityFrom m ρ R
          (fun x _ ↦ 6 * nuTerm b m x 1) (fun _ _ ↦ 1) Set.univ ∧
        VolumeDoublingGlobal m ρ
          (fun x r R' ↦ 6 * phiFull b m (jumpSize b ρ) R (fun _ _ ↦ 1) x r R')
          (fun _ _ ↦ 1) Set.univ) ∧
      ∀ (R₀ : ℝ) (a' n' : Fin 2 → ℝ → ℝ),
        (∀ r, R₀ ≤ r → 0 < a' 0 r) → ¬ FaberKrahnFrom b m ρ R₀ a' n' Set.univ := by
  let G := (⊤ : SimpleGraph (Fin 2))
  let b : Fin 2 → Fin 2 → ℝ := simpleGraphWeight G
  have hb : IsGraphWeight b := isGraphWeight_simpleGraphWeight G
  have hfin : IsLocallyFiniteWeight b := fun _ ↦ Set.toFinite _
  have hadj01 : (supportGraph b hb).Adj 0 1 := by
    rw [supportGraph_adj]; dsimp only [b]
    rw [simpleGraphWeight_of_adj (by simp [G])]; exact one_pos
  have hconn : (supportGraph b hb).Connected := ⟨fun x y ↦ by
    fin_cases x <;> fin_cases y
    · exact ⟨SimpleGraph.Walk.nil⟩
    · exact ⟨hadj01.toWalk⟩
    · exact ⟨hadj01.symm.toWalk⟩
    · exact ⟨SimpleGraph.Walk.nil⟩⟩
  have hdeg_one : weightedDegree b = fun _ : Fin 2 ↦ (1 : ℝ) := by
    ext x; rw [weightedDegree_def, tsum_fintype, Fin.sum_univ_two]
    dsimp only [b]; simp_rw [simpleGraphWeight_eq_ite]
    fin_cases x <;> simp [G]
  let ρ := combinatorialDist b hb
  have hG_norm := isIntrinsicPathMetric_normalizing hb hfin hconn
  rw [hdeg_one] at hG_norm
  have hS : jumpSize b ρ = 1 := jumpSize_combinatorialDist_eq_one hb hconn
  have hρ_le_one : ∀ x y : Fin 2, ρ x y ≤ 1 := fun x y ↦ by
    fin_cases x <;> fin_cases y
    · exact (hG_norm.isPseudometric.self _).trans_le zero_le_one
    · dsimp only [ρ]; rw [combinatorialDist_def]
      simpa using (supportGraph b hb).weightedDist_adj_le (fun _ _ _ ↦ zero_le_one) hadj01
    · dsimp only [ρ]; rw [combinatorialDist_def]
      simpa using (supportGraph b hb).weightedDist_adj_le (fun _ _ _ ↦ zero_le_one) hadj01.symm
    · exact (hG_norm.isPseudometric.self _).trans_le zero_le_one
  have hdiam_ne : intrinsicDiam ρ ≠ ⊤ := by
    have hle : intrinsicDiam ρ ≤ ENNReal.ofReal 1 :=
      iSup_le fun x ↦ iSup_le fun y ↦ ENNReal.ofReal_le_ofReal (hρ_le_one x y)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  have hnu_one : ∀ x : Fin 2, ∀ v : ℝ, nuTerm b (fun _ ↦ 1) x v = 1 := by
    intro x v; rw [← hdeg_one, nuTerm_weightedDegree]
  have hpsi_one : ∀ S : ℝ, ∀ nFn : Fin 2 → ℝ → ℝ, ∀ x y : Fin 2, ∀ s : ℝ,
      psiTerm b (fun _ ↦ 1) ρ S nFn x y s = 1 := by
    intro S nFn x y s; rw [← hdeg_one, psiTerm_weightedDegree]
  have hm_ge1 : ∀ x : Fin 2, ∀ r : ℝ, 0 ≤ r →
      1 ≤ subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ x r) := fun x r hr ↦ by
    simpa [subsetMeasure_singleton] using subsetMeasure_mono_of_finite (fun _ ↦ zero_le_one)
      (hG_norm.hballs x r) (Set.singleton_subset_iff.mpr (self_mem_intrinsicBall
        hG_norm.isPseudometric x hr))
  have hm_le2 : ∀ s : Set (Fin 2), subsetMeasure (fun _ ↦ 1) s ≤ 2 := fun s ↦ by
    refine (subsetMeasure_mono_of_finite (fun _ ↦ zero_le_one) Set.finite_univ
      (Set.subset_univ s)).trans ?_
    rw [← Finset.coe_univ, subsetMeasure_coe_finset]; norm_num
  have harsinh1_lt : Real.arsinh 1 < 1 := by
    have hgt : 2.7 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hinv : (Real.exp 1)⁻¹ < 0.4 := by
      rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
    have h1_lt_sinh : 1 < Real.sinh 1 := by
      rw [Real.sinh_eq, Real.exp_neg]; linarith
    have hmono := Real.arsinh_strictMono h1_lt_sinh
    rwa [Real.arsinh_sinh] at hmono
  have hexp_neg1_ge : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  refine ⟨b, fun _ ↦ 1, ρ, rfl, hG_norm, hS, hdiam_ne, fun R hR ↦ ?_, fun R₀ a' n' ha' hfk ↦ ?_⟩
  · have hR_pos : 0 < R := zero_lt_one.trans_le hR
    refine ⟨?_, ?_, ?_⟩
    · intro x _ y _ t ht hRt
      dsimp only
      rw [hpsi_one, hS, mul_one]
      have hp_le : minimalHeatKernel b (fun _ ↦ 1) t x y ≤ 1 := by
        simpa using minimalHeatKernel_le_inv_sqrt hb hG_norm.hm ht.le x y
      have ht1 : 1 ≤ t := (by nlinarith only [hR] : (1 : ℝ) ≤ R ^ 2).trans hRt
      have hzeta_le : zeta 1 (ρ x y) t ≤ 1 := by
        rw [zeta_of_ne_zero one_ne_zero]
        simp only [div_one, mul_one, one_pow]
        have hsqrt_ge : 0 ≤ Real.sqrt ((ρ x y) ^ 2 + t ^ 2) - t :=
          sub_nonneg.mpr ((Real.sqrt_sq ht.le).symm.trans_le
            (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (ρ x y)])))
        have hars_le : Real.arsinh (ρ x y / t) ≤ Real.arsinh 1 :=
          Real.arsinh_strictMono.monotone
            ((div_le_one ht).mpr ((hρ_le_one x y).trans ht1))
        linarith only [hars_le, harsinh1_lt, hsqrt_ge,
          mul_le_mul_of_nonneg_right (hρ_le_one x y)
            (Real.arsinh_nonneg_iff.mpr (div_nonneg (hG_norm.isPseudometric.nonneg x y) ht.le))]
      have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-zeta 1 (ρ x y) t) :=
        hexp_neg1_ge.trans (Real.exp_le_exp.mpr (by linarith))
      have hden_pos : 0 < Real.sqrt (subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ x (Real.sqrt t)) *
          subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ y (Real.sqrt t))) :=
        Real.sqrt_pos.mpr (mul_pos (subsetMeasure_intrinsicBall_pos hG_norm x (Real.sqrt_nonneg t))
          (subsetMeasure_intrinsicBall_pos hG_norm y (Real.sqrt_nonneg t)))
      have hden_le : Real.sqrt (subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ x (Real.sqrt t)) *
          subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ y (Real.sqrt t))) ≤ 2 := by
        calc Real.sqrt (subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ x (Real.sqrt t)) *
              subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ y (Real.sqrt t)))
            ≤ Real.sqrt (2 * 2) := Real.sqrt_le_sqrt (mul_le_mul (hm_le2 _) (hm_le2 _)
              (subsetMeasure_nonneg hG_norm.hm.nonneg _) (by norm_num))
          _ = 2 := by rw [show (2 * 2 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hfrac_ge : (1 / 2 : ℝ) ≤
          (max 1 ((t / 1 ^ 2) * (Real.arsinh (ρ x y * 1 / t)) ^ 2)) ^ (((1 : ℝ) + 1) / 2 / 2) /
            Real.sqrt (subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ x (Real.sqrt t)) *
              subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ y (Real.sqrt t))) :=
        (one_div_le_one_div_of_le hden_pos hden_le).trans
          (div_le_div_of_nonneg_right (Real.one_le_rpow (le_max_left 1 _) (by norm_num))
            hden_pos.le)
      calc minimalHeatKernel b (fun _ ↦ 1) t x y ≤ 1 := hp_le
        _ = 6 * (1 / 2) * (1 / 3) := by norm_num
        _ ≤ 6 * ((max 1 ((t / 1 ^ 2) * (Real.arsinh (ρ x y * 1 / t)) ^ 2)) ^
              (((1 : ℝ) + 1) / 2 / 2) /
              Real.sqrt (subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ x (Real.sqrt t)) *
                subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ y (Real.sqrt t)))) *
            Real.exp (-zeta 1 (ρ x y) t) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hfrac_ge (by norm_num)) hexp_ge
            (by norm_num) (by positivity)
    · intro x _ r hr
      dsimp only
      rw [hnu_one, mul_one, Real.rpow_one, div_one]
      exact (hm_le2 _).trans (by linarith [hR.trans hr])
    · intro x _ r R' hr hrR'
      dsimp only
      rw [phiFull_def]
      have hphi_ge1 : 1 ≤ if r < R then
          nuTerm b (fun _ ↦ 1) x 1 ^ theta (jumpSize b ρ) 1 R * R ^ (1 : ℝ) *
            nuTerm b (fun _ ↦ 1) x 1
          else phiLarge b (fun _ ↦ 1) (jumpSize b ρ) (fun _ _ ↦ 1) x r R' := by
        split_ifs
        · rw [hnu_one, Real.one_rpow, one_mul, mul_one, Real.rpow_one]; exact hR
        · exact one_le_phiLarge (jumpSize_nonneg b ρ) one_pos hr.le
      have hrat_le : subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ x R') /
          subsetMeasure (fun _ ↦ 1) (intrinsicBall ρ x r) ≤ 2 :=
        (div_le_iff₀ (zero_lt_one.trans_le (hm_ge1 x r hr.le))).mpr
          ((hm_le2 _).trans (by linarith [hm_ge1 x r hr.le]))
      have hR'r_ge1 : 1 ≤ (R' / r) ^ (1 : ℝ) := by
        rw [Real.rpow_one]; exact (one_le_div hr).mpr hrR'
      exact hrat_le.trans (by nlinarith only [hphi_ge1, hR'r_ge1])
  · let r : ℝ := max 1 R₀
    have hr_R₀ : R₀ ≤ r := le_max_right 1 R₀
    have hr_1 : 1 ≤ r := le_max_left 1 R₀
    have huniv_sub : (Set.univ : Set (Fin 2)) ⊆ intrinsicBall ρ 0 r := fun z _ ↦ by
      rw [mem_intrinsicBall]; exact (hρ_le_one 0 z).trans hr_1
    have hfk_u := hfk 0 trivial r hr_R₀ Set.univ ⟨0, trivial⟩ huniv_sub
    have hball_eq : intrinsicBall ρ 0 r = Set.univ := Set.eq_univ_iff_forall.mpr fun z ↦ by
      rw [mem_intrinsicBall]; exact (hρ_le_one 0 z).trans hr_1
    have hm_pos := subsetMeasure_intrinsicBall_pos hG_norm 0 (zero_le_one.trans hr_1)
    have huniv_ne : subsetMeasure (fun _ ↦ 1) (Set.univ : Set (Fin 2)) ≠ 0 := by
      dsimp only [ρ] at hball_eq; rw [← hball_eq]; exact hm_pos.ne'
    rw [hball_eq, div_self huniv_ne, Real.one_rpow, mul_one] at hfk_u
    let φ : Fin 2 →₀ ℝ := Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)
    have hφ_ne : φ ≠ 0 := fun h ↦ by have := DFunLike.congr_fun h (0 : Fin 2); simp [φ] at this
    have hform0 : schrodingerForm b 0 φ = 0 := by
      rw [schrodingerForm_def, ← green_formula_finsupp hb φ φ]
      exact Finset.sum_eq_zero fun x _ ↦ by
        rw [formalSchrodinger_zero_pot, show (φ : Fin 2 → ℝ) = fun _ ↦ 1 from rfl,
          formalLaplacian_const, mul_zero]
    have heig0 : dirichletEigenvalue b (fun _ ↦ 1) Set.univ ≤ 0 := by
      have h := dirichletEigenvalue_le_div hb hG_norm.hm hφ_ne (Set.subset_univ _)
      rwa [hform0, zero_div] at h
    have hlhs_pos : 0 < a' 0 r / r ^ 2 :=
      div_pos (ha' r hr_R₀) (sq_pos_of_pos (zero_lt_one.trans_le hr_1))
    linarith

end Fin2Counterexample

/-! ### Joint Intended-Domain Non-Vacuity on $(\mathbb{Z}, \mathrm{intGraphWeight}, 1,
\mathrm{intDist})$ -/

section IntegerLatticeRealization

private lemma abs_sub_int_eq_one_iff' (j k : ℤ) : |j - k| = 1 ↔ k = j - 1 ∨ k = j + 1 := by
  rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega

/-- Exact cardinality bound $|B_x(r)| \le 3 r$ for intrinsic balls on $\mathbb{Z}$ ($r \ge 1$). -/
theorem subsetMeasure_intDist_ball_counting_le (x : ℤ) {r : ℝ} (hr : 1 ≤ r) :
    subsetMeasure (fun _ ↦ 1) (intrinsicBall intDist x r) ≤ 3 * r := by
  let k : ℕ := (Int.floor r).toNat
  have hk_floor : (k : ℤ) = Int.floor r := by
    have h1 : (1 : ℤ) ≤ Int.floor r := Int.le_floor.mpr (by exact_mod_cast hr)
    omega
  have hk_le_r : (k : ℝ) ≤ r := by
    have hle : ((Int.floor r : ℤ) : ℝ) ≤ r := Int.floor_le r
    rwa [← hk_floor] at hle
  let F : Finset ℤ := Finset.Icc (x - (k : ℤ)) (x + (k : ℤ))
  have hsub : intrinsicBall intDist x r ⊆ (F : Set ℤ) := fun y hy ↦ by
    rw [mem_intrinsicBall, intDist_def] at hy
    have hreal : ((|x - y| : ℤ) : ℝ) ≤ r := by simpa [Int.cast_abs] using hy
    have hint : |x - y| ≤ (k : ℤ) := hk_floor.symm ▸ Int.le_floor.mpr hreal
    rw [abs_le] at hint
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hmeasF : subsetMeasure (fun _ ↦ (1 : ℝ)) (F : Set ℤ) = 2 * (k : ℝ) + 1 := by
    rw [subsetMeasure_coe_finset, Finset.sum_const, nsmul_eq_mul, mul_one]
    dsimp only [F]; rw [Int.card_Icc]
    have hcard : (x + (k : ℤ) + 1 - (x - (k : ℤ))).toNat = 2 * k + 1 := by omega
    rw [hcard]; push_cast; ring
  exact (subsetMeasure_mono_of_finite (fun _ ↦ zero_le_one) F.finite_toSet hsub).trans
    (hmeasF ▸ by linarith only [hr, hk_le_r])

private lemma setSup_weightedDegree_int_eq (x : ℤ) {r : ℝ} (hr : 0 ≤ r) :
    setSup (weightedDegree intGraphWeight) (intrinsicBall intDist x r) = 1 := by
  rw [setSup_def]
  have heq : (fun z : ℤ ↦ |weightedDegree intGraphWeight z|) ''
      intrinsicBall intDist x r = {1} := by
    ext z; simp only [weightedDegree_intGraphWeight, abs_one, Set.mem_image,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨_, _, hz⟩ ↦ hz.symm, fun hz ↦
      ⟨x, self_mem_intrinsicBall isIntrinsicPathMetric_int_counting.isPseudometric x hr, hz.symm⟩⟩
  rw [heq, csSup_singleton]

/-- **1D discrete Poincaré / Faber-Krahn lower bound on $\mathbb{Z}$**: for every nonempty finite
subset $U \subset \mathbb{Z}$, $\lambda(U) \ge 1 / (2 \, m(U)^2)$. -/
theorem dirichletEigenvalue_int_ge_of_finite {U : Set ℤ} (hU : U.Nonempty) (hUfin : U.Finite) :
    1 / (2 * (subsetMeasure (fun _ ↦ 1) U) ^ 2) ≤
      dirichletEigenvalue intGraphWeight (fun _ ↦ 1) U := by
  let S : Finset ℤ := hUfin.toFinset
  have hS_coe : (S : Set ℤ) = U := hUfin.coe_toFinset
  have hmU : subsetMeasure (fun _ ↦ 1) U = (S.card : ℝ) := by
    rw [← hS_coe, subsetMeasure_coe_finset, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hS_ne : S.Nonempty := Finset.coe_nonempty.mp (hS_coe.symm ▸ hU)
  have hN_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hS_ne)
  rw [hmU]
  refine le_dirichletEigenvalue (fun _ ↦ zero_lt_one) hU fun φ hsupp ↦ ?_
  have hφ_supp : φ.support ⊆ S := Finset.coe_subset.mp (hsupp.trans_eq hS_coe.symm)
  have htsum_eq : 2 * schrodingerForm intGraphWeight 0 φ =
      ∑' p : ℤ × ℤ, intGraphWeight p.1 p.2 * (φ p.1 - φ p.2) ^ 2 := by
    rw [schrodingerForm_zero_pot_eq]; ring
  have hsum_bd : Summable (fun p : ℤ × ℤ ↦ intGraphWeight p.1 p.2 * (φ p.1 - φ p.2) ^ 2) :=
    (summable_prod_edge_diff isGraphWeight_intGraphWeight
      (inFormalDomain_finsupp intGraphWeight φ) φ).congr fun p ↦ by ring
  have hpt : ∀ z ∈ S, (φ z) ^ 2 ≤ 2 * (S.card : ℝ) * schrodingerForm intGraphWeight 0 φ := by
    intro z _
    let T : Finset ℤ := (Finset.range (S.card + 1)).image (fun i : ℕ ↦ z + (i : ℤ))
    have hinj : Function.Injective (fun i : ℕ ↦ z + (i : ℤ)) :=
      fun _ _ hab ↦ Int.natCast_inj.mp (add_left_cancel hab)
    have hT_card : S.card < T.card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]; omega
    obtain ⟨w, hwT, hwS⟩ := Finset.exists_mem_notMem_of_card_lt_card hT_card
    obtain ⟨k, hk_range, rfl⟩ := Finset.mem_image.mp hwT
    have hφk : φ (z + (k : ℤ)) = 0 :=
      Finsupp.notMem_support_iff.mp fun hk ↦ hwS (hφ_supp hk)
    have htele : φ z =
        ∑ i ∈ Finset.range k, (φ (z + (i : ℤ)) - φ (z + ((i : ℤ) + 1))) := by
      have ht := Finset.sum_range_sub' (fun i : ℕ ↦ φ (z + (i : ℤ))) k
      simp only [Nat.cast_zero, add_zero, hφk, sub_zero, Nat.cast_add, Nat.cast_one] at ht
      exact ht.symm
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range k) (fun _ ↦ (1 : ℝ))
      (fun i ↦ φ (z + (i : ℤ)) - φ (z + ((i : ℤ) + 1)))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
    rw [← htele] at hcs
    let f1 : ℕ → ℤ × ℤ := fun i ↦ (z + (i : ℤ), z + ((i : ℤ) + 1))
    let f2 : ℕ → ℤ × ℤ := fun i ↦ (z + ((i : ℤ) + 1), z + (i : ℤ))
    have hf1 : Function.Injective f1 := fun a b hab ↦ by
      have := congrArg Prod.fst hab; dsimp [f1] at this; omega
    have hf2 : Function.Injective f2 := fun a b hab ↦ by
      have := congrArg Prod.fst hab; dsimp [f2] at this; omega
    let E1 := (Finset.range k).image f1
    let E2 := (Finset.range k).image f2
    have hdisj : Disjoint E1 E2 := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hp2
      have h1 := congrArg Prod.fst hb; have h2 := congrArg Prod.snd hb
      dsimp only [f1, f2] at h1 h2; omega
    have hE_le := hsum_bd.sum_le_tsum (E1 ∪ E2) fun p _ ↦
      mul_nonneg (isGraphWeight_intGraphWeight.nonneg p.1 p.2) (sq_nonneg _)
    have hsum1 : ∑ p ∈ E1, intGraphWeight p.1 p.2 * (φ p.1 - φ p.2) ^ 2 =
        (1 / 2) * ∑ i ∈ Finset.range k, (φ (z + (i : ℤ)) - φ (z + ((i : ℤ) + 1))) ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ h ↦ hf1 h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hw : intGraphWeight (z + (i : ℤ)) (z + ((i : ℤ) + 1)) = 1 / 2 := by
        rw [intGraphWeight_def, show |z + (i : ℤ) - (z + ((i : ℤ) + 1))| = 1 by
          rw [show z + (i : ℤ) - (z + ((i : ℤ) + 1)) = -1 by ring]; norm_num]; simp
      dsimp only [f1]; rw [hw]
    have hsum2 : ∑ p ∈ E2, intGraphWeight p.1 p.2 * (φ p.1 - φ p.2) ^ 2 =
        (1 / 2) * ∑ i ∈ Finset.range k, (φ (z + (i : ℤ)) - φ (z + ((i : ℤ) + 1))) ^ 2 := by
      rw [Finset.sum_image (fun a _ b _ h ↦ hf2 h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hw : intGraphWeight (z + ((i : ℤ) + 1)) (z + (i : ℤ)) = 1 / 2 := by
        rw [intGraphWeight_def, show |z + ((i : ℤ) + 1) - (z + (i : ℤ))| = 1 by
          rw [show z + ((i : ℤ) + 1) - (z + (i : ℤ)) = 1 by ring]; norm_num]; simp
      dsimp only [f2]; rw [hw]; ring
    rw [Finset.sum_union hdisj, hsum1, hsum2, ← htsum_eq] at hE_le
    have hsteps : ∑ i ∈ Finset.range k, (φ (z + (i : ℤ)) - φ (z + ((i : ℤ) + 1))) ^ 2 ≤
        2 * schrodingerForm intGraphWeight 0 φ := by linarith only [hE_le]
    have hk_le : (k : ℝ) ≤ (S.card : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hk_range))
    calc (φ z) ^ 2 ≤ (k : ℝ) * ∑ i ∈ Finset.range k,
          (φ (z + (i : ℤ)) - φ (z + ((i : ℤ) + 1))) ^ 2 := hcs
      _ ≤ (S.card : ℝ) * (2 * schrodingerForm intGraphWeight 0 φ) :=
          mul_le_mul hk_le hsteps (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hN_pos.le
      _ = 2 * (S.card : ℝ) * schrodingerForm intGraphWeight 0 φ := by ring
  have hnorm_eq : weightedNormSq (fun _ ↦ (1 : ℝ)) φ = ∑ z ∈ S, (φ z) ^ 2 := by
    rw [weightedNormSq_eq_sum_of_support_subset hφ_supp]
    refine Finset.sum_congr rfl fun _ _ ↦ one_mul _
  have hsum_sq : ∑ z ∈ S, (φ z) ^ 2 ≤ 2 * (S.card : ℝ) ^ 2 * schrodingerForm intGraphWeight 0 φ :=
    (Finset.sum_le_sum hpt).trans_eq (by
      rw [Finset.sum_const, nsmul_eq_mul]; ring)
  rw [hnorm_eq]
  have hmul : (1 / (2 * (S.card : ℝ) ^ 2)) * ∑ z ∈ S, (φ z) ^ 2 ≤
      (1 / (2 * (S.card : ℝ) ^ 2)) * (2 * (S.card : ℝ) ^ 2 * schrodingerForm intGraphWeight 0 φ) :=
    mul_le_mul_of_nonneg_left hsum_sq (by positivity)
  refine hmul.trans_eq ?_
  have h2N : (2 : ℝ) * (S.card : ℝ) ^ 2 ≠ 0 := by positivity
  field_simp [h2N]

/-- **Global relative Faber-Krahn inequality on $\mathbb{Z}$**: $FK(1, 1/18, 1)$ holds everywhere
in $\mathbb{Z}$ for counting measure ($m \equiv 1$) and `intDist`. -/
theorem faberKrahnFrom_int_counting :
    FaberKrahnFrom intGraphWeight (fun _ ↦ 1) intDist 1 (fun _ _ ↦ 1 / 18)
      (fun _ _ ↦ 1) Set.univ := by
  intro x _ r hr U hU hUsub
  have hU_fin : U.Finite := (isIntrinsicPathMetric_int_counting.hballs x r).subset hUsub
  have hmU_pos : 0 < subsetMeasure (fun _ ↦ 1) U :=
    subsetMeasure_pos_of_nonempty_finite isIntrinsicPathMetric_int_counting.hm hU hU_fin
  have hmB_le : subsetMeasure (fun _ ↦ 1) (intrinsicBall intDist x r) ≤ 3 * r :=
    subsetMeasure_intDist_ball_counting_le x hr
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  have hlhs : ((1 / 18 : ℝ) / r ^ 2) *
      (subsetMeasure (fun _ ↦ 1) (intrinsicBall intDist x r) /
        subsetMeasure (fun _ ↦ 1) U) ^ (2 / (1 : ℝ)) ≤
      1 / (2 * (subsetMeasure (fun _ ↦ 1) U) ^ 2) := by
    rw [div_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hsq : (subsetMeasure (fun _ ↦ 1) (intrinsicBall intDist x r) /
          subsetMeasure (fun _ ↦ 1) U) ^ 2 ≤
        (3 * r / subsetMeasure (fun _ ↦ 1) U) ^ 2 := by
      have hdiv : subsetMeasure (fun _ ↦ 1) (intrinsicBall intDist x r) /
            subsetMeasure (fun _ ↦ 1) U ≤ 3 * r / subsetMeasure (fun _ ↦ 1) U :=
        div_le_div_of_nonneg_right hmB_le hmU_pos.le
      exact pow_le_pow_left₀ (div_nonneg (subsetMeasure_nonneg
        isIntrinsicPathMetric_int_counting.hm.nonneg _) hmU_pos.le) hdiv 2
    calc ((1 / 18 : ℝ) / r ^ 2) *
          (subsetMeasure (fun _ ↦ 1) (intrinsicBall intDist x r) /
            subsetMeasure (fun _ ↦ 1) U) ^ 2
        ≤ ((1 / 18 : ℝ) / r ^ 2) * (3 * r / subsetMeasure (fun _ ↦ 1) U) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 1 / (2 * (subsetMeasure (fun _ ↦ 1) U) ^ 2) := by
          field_simp [hr_pos.ne', hmU_pos.ne']; ring
  exact hlhs.trans (dirichletEigenvalue_int_ge_of_finite hU hU_fin)

private lemma faberKrahnFrom_mono_R {X : Type*} {b : X → X → ℝ} {m : X → ℝ} {ρ : X → X → ℝ}
    {R₁ R₂ : ℝ} {a n : X → ℝ → ℝ} {B : Set X} (hR : R₁ ≤ R₂)
    (hFK : FaberKrahnFrom b m ρ R₁ a n B) : FaberKrahnFrom b m ρ R₂ a n B :=
  fun x hx r hr U hU hUsub ↦ hFK x hx r (hR.trans hr) U hU hUsub

/-- **Joint intended-domain non-vacuity on $\mathbb{Z}$**: $(\mathbb{Z}, \mathrm{intGraphWeight},
1, \mathrm{intDist})$ simultaneously satisfies the uniform normalizing equivalence
(`thm:normalizedmain`), the counting and general forward implications (`thm:countingmainglobal`(i),
`thm:generalmainglobal`(i)), the unconditional counting-measure converse theorem via
`countingConvScaleA` everywhere in $\mathbb{Z}$ (`thm:countingmainglobal`(ii)), and exact
asymptotic dimension convergence $n'_0(r) \to 1$ ($k = 0$). -/
theorem joint_mainTheorems_inhabited_int :
    let b := intGraphWeight
    let m : ℤ → ℝ := fun _ ↦ 1
    let ρ := intDist
    let C_cnt := countingFwdConst 1 (1 / 18) 1
    let C_gen := generalFwdConst 1 288 (fun _ _ ↦ 1 / 18) (fun _ _ ↦ 1)
    let A_cnt := countingConvScaleA b ρ 289 C_cnt 1
    let n'_0 : ℝ → ℝ := fun r ↦ convVarDim b m ρ 289 A_cnt (fun _ _ ↦ 1) 0 r
    IsIntrinsicPathMetric b m ρ ∧
      jumpSize b ρ = 1 ∧
      intrinsicDiam ρ = ⊤ ∧
      (∃ C_norm ≥ 1,
        GaussianUpperBoundFrom b (weightedDegree b)
          (combinatorialDist b isGraphWeight_intGraphWeight)
          300 (fun _ _ _ ↦ C_norm) (fun _ _ ↦ 1) Set.univ ∧
        VolumeDoublingGlobal (weightedDegree b)
          (combinatorialDist b isGraphWeight_intGraphWeight)
          (fun _ _ _ ↦ C_norm) (fun _ _ ↦ 1) Set.univ ∧
        ∃ a'_norm > 0, FaberKrahnFrom b (weightedDegree b)
          (combinatorialDist b isGraphWeight_intGraphWeight) 300
          (fun _ _ ↦ a'_norm) (fun _ _ ↦ 1) Set.univ) ∧
      (1 ≤ C_cnt ∧
        GaussianUpperBoundFrom b m ρ 289
          (fun x y s ↦ C_cnt * psiTerm b m ρ 1 (fun _ _ ↦ 1) x y s) (fun _ _ ↦ 1) Set.univ ∧
        LocalRegularityFrom m ρ 289
          (fun x _ ↦ C_cnt * nuTerm b m x 1) (fun _ _ ↦ 1) Set.univ ∧
        VolumeDoublingGlobal m ρ
          (fun x r R' ↦ C_cnt * phiFull b m 1 289 (fun _ _ ↦ 1) x r R') (fun _ _ ↦ 1)
          Set.univ) ∧
      ((∀ x s, 1 ≤ C_gen x s) ∧
        GaussianUpperBoundFrom b m ρ 288
          (fun x y s ↦ max (C_gen x s) (C_gen y s) *
            psiTerm b m ρ 1 (fun _ _ ↦ 1) x y s) (fun _ _ ↦ 1) Set.univ ∧
        LocalRegularityFrom m ρ 288
          (fun x s ↦ C_gen x s * nuTerm b m x 1) (fun _ _ ↦ 1) Set.univ ∧
        VolumeDoublingGlobal m ρ
          (fun x r R' ↦ C_gen x R' * phiFull b m 1 288 (fun _ _ ↦ 1) x r R') (fun _ _ ↦ 1)
          Set.univ) ∧
      (FaberKrahnFrom b m ρ (8 * varScaleThreshold 289 4)
          (convVarConst ρ 289 A_cnt (fun _ _ ↦ C_cnt) (fun _ _ ↦ 1))
          (convVarDim b m ρ 289 A_cnt (fun _ _ ↦ 1)) Set.univ ∧
        Filter.Tendsto n'_0 Filter.atTop (nhds 1) ∧
        Filter.liminf n'_0 Filter.atTop = 1 ∧
        Filter.limsup n'_0 Filter.atTop = 1) := by
  intro b m ρ C_cnt C_gen A_cnt n'_0
  have hG := isIntrinsicPathMetric_int_counting
  have hS : jumpSize b ρ = 1 := jumpSize_int_eq_one
  have hdiam : intrinsicDiam ρ = ⊤ := intrinsicDiam_int_eq_top
  have hdeg_eq : weightedDegree b = m := funext weightedDegree_intGraphWeight
  have hFK_norm : FaberKrahnFrom b (weightedDegree b)
      (combinatorialDist b isGraphWeight_intGraphWeight) 300
      (fun _ _ ↦ 1 / 18) (fun _ _ ↦ 1) Set.univ := by
    rw [hdeg_eq, combinatorialDist_intGraphWeight]
    exact faberKrahnFrom_mono_R (by norm_num) faberKrahnFrom_int_counting
  have hdiam_comb : intrinsicDiam (combinatorialDist b isGraphWeight_intGraphWeight) = ⊤ := by
    rw [combinatorialDist_intGraphWeight]; exact hdiam
  obtain ⟨C_norm, hCnorm_ge, hGnorm_C, hVnorm_C⟩ :=
    faberKrahnFrom_implies_gaussian_and_doubling_normalizing isGraphWeight_intGraphWeight
      isLocallyFiniteWeight_intGraphWeight connected_supportGraph_intGraphWeight hdiam_comb
      (by norm_num : (0 : ℝ) < 1 / 18) one_pos le_rfl hFK_norm
  have hFK_conv_norm := gaussian_and_doubling_implies_faberKrahnFrom_normalizing
    isGraphWeight_intGraphWeight isLocallyFiniteWeight_intGraphWeight
    connected_supportGraph_intGraphWeight hdiam_comb
    (zero_lt_one.trans_le hCnorm_ge) one_pos le_rfl hGnorm_C hVnorm_C
  have hcnt_fwd := faberKrahnFrom_implies_gaussian_regularity_doubling_counting hG (R := 289)
    (by rw [countingFwdThreshold_def, hS]; norm_num) (by norm_num : (0 : ℝ) < 1 / 18) one_pos
    (faberKrahnFrom_mono_R (by norm_num) faberKrahnFrom_int_counting)
  rw [hS] at hcnt_fwd
  obtain ⟨hCcnt_ge, hGB_cnt, hLR_cnt, hVD_cnt⟩ := hcnt_fwd
  have hgen_fwd := faberKrahnFrom_implies_gaussian_regularity_doubling_general hG (R := 288)
    (by rw [generalFwdThreshold_def, hS]; norm_num) (fun _ _ _ ↦ by norm_num)
    (fun _ _ _ ↦ one_pos)
    (faberKrahnFrom_mono_R (by norm_num) faberKrahnFrom_int_counting)
  rw [hS] at hgen_fwd
  obtain ⟨_, hCgen_ge, hGB_gen, hLR_gen, hVD_gen⟩ := hgen_fwd
  have hdeg_poly : ∀ r : ℝ, 1 ≤ r →
      setSup (weightedDegree b) (intrinsicBall ρ 0 r) ≤ 1 * r ^ (0 : ℝ) := fun r hr ↦ by
    rw [setSup_weightedDegree_int_eq 0 (zero_le_one.trans hr), Real.rpow_zero, mul_one]
  obtain ⟨hFK_conv_cnt, ⟨R_star, _, hA_bdd⟩, _, _, _⟩ :=
    faberKrahn_converse_polyDegreeGrowth_counting hG hdiam 0
      (by rw [countingFwdThreshold_def, hS]; norm_num) (zero_lt_one.trans_le hCcnt_ge) one_pos
      le_rfl hdeg_poly (by rw [hS]; exact hGB_cnt) hLR_cnt (by rw [hS]; exact hVD_cnt)
  rw [show (1 + 3 : ℝ) = 4 by norm_num] at hFK_conv_cnt
  have hdeg_lim : Filter.Tendsto
      (fun r : ℝ ↦ Real.log (max 1 (setSup (weightedDegree b) (intrinsicBall ρ 0 r))) /
        Real.log r)
      Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
    rw [setSup_weightedDegree_int_eq 0 (zero_le_one.trans hr), max_self, Real.log_one, zero_div]
  have hn_tend := tendsto_convVarDim_of_deg_log_tendsto hG.isPseudometric 0 (R := 289)
    (n := 1) (k₀ := 0) (A := A_cnt) (R_b := R_star) (A_max := polyDegConstScaleA (max 1 C_cnt) 1)
    le_rfl (by norm_num) one_pos le_rfl (fun r _ ↦ one_le_countingConvScaleA b ρ 289 C_cnt 1 0 r)
    (fun r hr ↦ (hA_bdd r hr).2) hdeg_lim
  norm_num at hn_tend
  exact ⟨hG, hS, hdiam, ⟨C_norm, hCnorm_ge, hGnorm_C, hVnorm_C, hFK_conv_norm⟩,
    ⟨hCcnt_ge, hGB_cnt, hLR_cnt, hVD_cnt⟩, ⟨hCgen_ge, hGB_gen, hLR_gen, hVD_gen⟩,
    ⟨hFK_conv_cnt, hn_tend, hn_tend.liminf_eq, hn_tend.limsup_eq⟩⟩

end IntegerLatticeRealization

end Papers.arxiv_2410_11715
