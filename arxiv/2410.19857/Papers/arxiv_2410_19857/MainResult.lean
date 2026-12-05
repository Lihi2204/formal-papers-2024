module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Guillermo Venegas-Pineda, Hildeberto
   Jardón-Kojakhmetov, Ming Cao, "Co-evolutionary control of a class of coupled mixed-feedback
   systems", arXiv:2410.19857 (v2), https://arxiv.org/abs/2410.19857v2. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Papers.arxiv_2410_19857.ErrorDynamics

/-!
# Proposition `prop:u_ideal` and Ideal Co-evolutionary Tracking (`arXiv:2410.19857v2`, §§2.2 & 3)

Formalization of Proposition `\ref{prop:u_ideal}` (`main.tex`, lines 305–307) for the integral
ideal controller `\eqref{Eq:ClosedLoop_Ideal}` and the co-evolutionary ideal adaptation law
`\eqref{eq:ideal_implementation}`–`\eqref{eq:ai}` (`main.tex`, lines 706–718) of
*Co-evolutionary control of a class of coupled mixed-feedback systems* (`arXiv:2410.19857v2`).

## Main declarations

* `abs_ideal_nonlinearMismatch_le`, `idealForcingRowNorm`, `idealForcingDerivBound`,
  `idealTrackingConst`, `closedLoopIdeal_forcing_deriv_bound` — forcing and tracking bounds.
* `prop_u_ideal_trajectory_bound`, `prop_u_ideal_eventually_le_add`, `prop_u_ideal_limsup_le`,
  `prop_u_ideal_limsup_le_of_le`, `prop_u_ideal_limsup_isBigO`, `prop_u_ideal_norm_limsup_isBigO`,
  `prop_u_ideal_tendsto_isBigO`, `prop_u_ideal_locallyOddSigmoid_limsup_isBigO`,
  `prop_u_ideal_tanh_limsup_isBigO`, `prop_u_ideal_closedLoop_nonvacuous` —
  Proposition `\ref{prop:u_ideal}` and its $S = \tanh$ / non-vacuity instantiations.
* `abs_coev_nonlinearMismatch_le_of_le_abs`, `abs_coev_nonlinearMismatch_le_general`,
  `coevTargetDerivBound`, `coevTrackingConst`, `coevClosedLoop_targetCoupling_deriv_bound`,
  `coevIdeal_piecewise_bound`, `coevIdeal_active_limsup_le`, `coevIdeal_active_limsup_isBigO`,
  `coevIdeal_active_nonvacuous`, `coevIdeal_deadzone_nonzero_residual` —
  Section 3 co-evolutionary ideal tracking, deadzone analysis, and non-vacuity witness.
-/

@[expose] public section

namespace Papers.arxiv_2410_19857

open Matrix Filter Topology BigOperators Set Asymptotics

/-! ## Private Shared Helpers -/

private theorem eventually_abs_le_of_two_stage_exp
    {e : ℝ → ℝ} {V : ℝ → ℝ} {μ k C₀ E₀ M t₀ η : ℝ}
    (hμ : 0 < μ) (hk : 0 < k) (hC₀ : 0 ≤ C₀) (hE₀ : 0 ≤ E₀) (hM : 0 ≤ M) (hη : 0 < η)
    (hbound : ∀ t₁ ≥ t₀, ∀ t ≥ t₁,
      e t ^ 2 ≤ 2 * V t₁ * Real.exp (-(μ * (t - t₁))) +
        (C₀ * (E₀ * Real.exp (-(k * (t₁ - t₀))) + M / k)) ^ 2 / μ) :
    ∀ᶠ t in atTop, |e t| ≤ (C₀ * M) / (Real.sqrt μ * k) + η := by
  have hsqrtμ : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have hexp_zero : Tendsto (fun s => Real.exp (-(k * (s - t₀)))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun s => k * (s - t₀)) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hk
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
  have hsmall₁ : ∀ᶠ s in atTop,
      C₀ * (E₀ * Real.exp (-(k * (s - t₀)))) ≤ (Real.sqrt μ * η) / 2 := by
    have hlim : Tendsto (fun s => C₀ * (E₀ * Real.exp (-(k * (s - t₀))))) atTop (𝓝 0) := by
      simpa using (hexp_zero.const_mul E₀).const_mul C₀
    exact hlim.eventually (ge_mem_nhds (by positivity))
  obtain ⟨t₁, ht₁_ge, ht₁_bd⟩ := (eventually_ge_atTop t₀ |>.and hsmall₁).exists
  let D := C₀ * (E₀ * Real.exp (-(k * (t₁ - t₀))) + M / k)
  have hD_nn : 0 ≤ D := by dsimp [D]; positivity
  set B_asym := (C₀ * M) / (Real.sqrt μ * k)
  have hB_nn : 0 ≤ B_asym := by positivity
  have hD_div_lt : D / Real.sqrt μ < B_asym + η := by
    have hD_le : D ≤ (C₀ * M) / k + (Real.sqrt μ * η) / 2 := by
      have hsplit : D = C₀ * (E₀ * Real.exp (-(k * (t₁ - t₀)))) + (C₀ * M) / k := by
        dsimp [D]; ring
      linarith
    have hdiv_le : D / Real.sqrt μ ≤ B_asym + η / 2 := by
      have hrew : ((C₀ * M) / k + (Real.sqrt μ * η) / 2) / Real.sqrt μ = B_asym + η / 2 := by
        dsimp only [B_asym]
        field_simp [hsqrtμ.ne', hk.ne']
      rw [← hrew]
      exact div_le_div_of_nonneg_right hD_le hsqrtμ.le
    linarith
  have hTarget_gap : D ^ 2 / μ < (B_asym + η) ^ 2 := by
    have hsq_lt : (D / Real.sqrt μ) ^ 2 < (B_asym + η) ^ 2 :=
      sq_lt_sq.mpr (by
        rw [abs_of_nonneg (div_nonneg hD_nn hsqrtμ.le), abs_of_pos (by linarith)]
        exact hD_div_lt)
    convert hsq_lt using 1
    rw [div_pow, Real.sq_sqrt hμ.le]
  have hexp_μ : Tendsto (fun t => 2 * V t₁ * Real.exp (-(μ * (t - t₁)))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t => μ * (t - t₁)) atTop atTop :=
      (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hμ
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul (2 * V t₁)
  have hsmall₂ : ∀ᶠ t in atTop,
      2 * V t₁ * Real.exp (-(μ * (t - t₁))) ≤ (B_asym + η) ^ 2 - D ^ 2 / μ :=
    hexp_μ.eventually (ge_mem_nhds (sub_pos.mpr hTarget_gap))
  filter_upwards [eventually_ge_atTop t₁, hsmall₂] with t ht₁t ht_small
  have hsq_le : e t ^ 2 ≤ (B_asym + η) ^ 2 := by linarith [hbound t₁ ht₁_ge t ht₁t]
  simpa only [abs_of_nonneg (show 0 ≤ B_asym + η by linarith)] using sq_le_sq.mp hsq_le

private theorem limsup_nonneg_le_of_eventually_le_add {f : ℝ → ℝ} {B : ℝ}
    (hnn : ∀ t : ℝ, 0 ≤ f t)
    (hev : ∀ η : ℝ, 0 < η → ∀ᶠ t in atTop, f t ≤ B + η) :
    0 ≤ Filter.limsup f atTop ∧ Filter.limsup f atTop ≤ B := by
  have hcobdd : IsCoboundedUnder (· ≤ ·) atTop f :=
    (isBoundedUnder_of ⟨0, hnn⟩).isCoboundedUnder_le
  have hbdd : IsBoundedUnder (· ≤ ·) atTop f := ⟨_, hev 1 zero_lt_one⟩
  refine ⟨le_limsup_of_le hbdd (fun b hb => ?_), le_of_forall_pos_le_add fun η hη => ?_⟩
  · rcases (hb.and (Eventually.of_forall hnn)).exists with ⟨t, ht1, ht2⟩
    exact ht2.trans ht1
  · exact limsup_le_of_le hcobdd (hev η hη)

/-! ## Pointwise Mismatch and Ideal Forcing Derivative Bounds -/

/-- Pointwise Lipschitz bound on the sigmoid discrepancy in `\eqref{eq:error}`:
$|S(\mathrm{staticFastInput}) - S(\mathrm{closedLoopPlantInput})| \le L |F_i - u_i|$. -/
theorem abs_ideal_nonlinearMismatch_le {N : ℕ}
    {S : ℝ → ℝ} {L : ℝ} (hS : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|)
    (α_r α_p β_r β_p : ℝ) (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (X x u : Fin N → ℝ) (i : Fin N) :
    |S (staticFastInput α_r β_r A_r X i) - S (closedLoopPlantInput α_p β_p A_p x u i)| ≤
      L * |forcingTerm α_r α_p β_r β_p A_p A_r x (errorCoord X x) i - u i| := by
  have hlip := hS (staticFastInput α_r β_r A_r X i) (closedLoopPlantInput α_p β_p A_p x u i)
  rwa [sigmoidArgDiff_eq_forcingTerm_sub] at hlip

/-- Row-wise $\ell^1$ sensitivity constant of `forcingTerm` with separate reference and plant
coupling parameters $(\alpha_r, \beta_r, A_r)$ and $(\alpha_p, \beta_p, A_p)$. -/
def idealForcingRowNorm {N : ℕ} (α_r α_p β_r β_p : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  |α_r| + |α_p| + ∑ j : Fin N, (|β_r| * |A_r i j| + |β_p| * |A_p i j|)

theorem idealForcingRowNorm_nonneg {N : ℕ} (α_r α_p β_r β_p : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    0 ≤ idealForcingRowNorm α_r α_p β_r β_p A_p A_r i := by
  unfold idealForcingRowNorm
  have hsum : 0 ≤ ∑ j : Fin N, (|β_r| * |A_r i j| + |β_p| * |A_p i j|) :=
    Finset.sum_nonneg fun j _ => add_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  positivity

/-- Uniform gain-independent bound on $|\dot{F}_i(t)|$ derived from `oscDerivBound`. -/
noncomputable def idealForcingDerivBound {N : ℕ} (α_r α_p β_r β_p ε S_max R₀ : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  idealForcingRowNorm α_r α_p β_r β_p A_p A_r i * oscDerivBound ε S_max R₀

theorem idealForcingDerivBound_nonneg {N : ℕ} {S_max : ℝ} (hS : 0 ≤ S_max)
    (α_r α_p β_r β_p ε R₀ : ℝ) (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    0 ≤ idealForcingDerivBound α_r α_p β_r β_p ε S_max R₀ A_p A_r i :=
  mul_nonneg (idealForcingRowNorm_nonneg α_r α_p β_r β_p A_p A_r i)
    (oscDerivBound_nonneg hS ε R₀)

/-- Explicit gain-independent constant $C_i$ in the `O(1 / k_i)` tracking bound of
Proposition `\ref{prop:u_ideal}`. -/
noncomputable def idealTrackingConst {N : ℕ} (L α_r α_p β_r β_p ε S_max R₀ : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  L * idealForcingDerivBound α_r α_p β_r β_p ε S_max R₀ A_p A_r i /
    Real.sqrt (min 1 (2 * ε))

theorem idealTrackingConst_def {N : ℕ} (L α_r α_p β_r β_p ε S_max R₀ : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    idealTrackingConst L α_r α_p β_r β_p ε S_max R₀ A_p A_r i =
      L * idealForcingDerivBound α_r α_p β_r β_p ε S_max R₀ A_p A_r i /
        Real.sqrt (min 1 (2 * ε)) :=
  rfl

theorem idealTrackingConst_nonneg {N : ℕ} {L S_max : ℝ} (hL : 0 ≤ L) (hS : 0 ≤ S_max)
    (α_r α_p β_r β_p ε R₀ : ℝ) (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    0 ≤ idealTrackingConst L α_r α_p β_r β_p ε S_max R₀ A_p A_r i := by
  unfold idealTrackingConst
  have h1 := idealForcingDerivBound_nonneg hS α_r α_p β_r β_p ε R₀ A_p A_r i
  have h2 : 0 ≤ Real.sqrt (min 1 (2 * ε)) := Real.sqrt_nonneg _
  positivity

private theorem forcingTerm_linear_abs_le {N : ℕ}
    (α_r α_p β_r β_p M : ℝ) (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    {v w : Fin N → ℝ} (hv : ∀ j : Fin N, |v j| ≤ M) (hw : ∀ j : Fin N, |w j| ≤ M)
    (i : Fin N) :
    |α_r * v i + β_r * ∑ j : Fin N, A_r i j * v j -
      (α_p * w i + β_p * ∑ j : Fin N, A_p i j * w j)| ≤
      idealForcingRowNorm α_r α_p β_r β_p A_p A_r i * M := by
  have hsumR : |∑ j : Fin N, A_r i j * v j| ≤ ∑ j : Fin N, |A_r i j| * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
  have hsumP : |∑ j : Fin N, A_p i j * w j| ≤ ∑ j : Fin N, |A_p i j| * M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hw j) (abs_nonneg _)
  calc |α_r * v i + β_r * ∑ j : Fin N, A_r i j * v j -
        (α_p * w i + β_p * ∑ j : Fin N, A_p i j * w j)|
    _ ≤ |α_r * v i + β_r * ∑ j : Fin N, A_r i j * v j| +
        |α_p * w i + β_p * ∑ j : Fin N, A_p i j * w j| := abs_sub _ _
    _ ≤ (|α_r| * |v i| + |β_r| * |∑ j : Fin N, A_r i j * v j|) +
        (|α_p| * |w i| + |β_p| * |∑ j : Fin N, A_p i j * w j|) := by
        have h1 := abs_add_le (α_r * v i) (β_r * ∑ j : Fin N, A_r i j * v j)
        have h2 := abs_add_le (α_p * w i) (β_p * ∑ j : Fin N, A_p i j * w j)
        simp only [abs_mul] at h1 h2
        linarith
    _ ≤ (|α_r| * M + |β_r| * ∑ j : Fin N, |A_r i j| * M) +
        (|α_p| * M + |β_p| * ∑ j : Fin N, |A_p i j| * M) := by
        have hvi := mul_le_mul_of_nonneg_left (hv i) (abs_nonneg α_r)
        have hwi := mul_le_mul_of_nonneg_left (hw i) (abs_nonneg α_p)
        have hR' := mul_le_mul_of_nonneg_left hsumR (abs_nonneg β_r)
        have hP' := mul_le_mul_of_nonneg_left hsumP (abs_nonneg β_p)
        linarith
    _ = idealForcingRowNorm α_r α_p β_r β_p A_p A_r i * M := by
        unfold idealForcingRowNorm
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]
        have h1 : ∑ j : Fin N, |β_r| * (|A_r i j| * M) =
            (∑ j : Fin N, |β_r| * |A_r i j|) * M := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        have h2 : ∑ j : Fin N, |β_p| * (|A_p i j| * M) =
            (∑ j : Fin N, |β_p| * |A_p i j|) * M := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [h1, h2]
        ring

private theorem forcingTerm_deriv_and_bounds {N : ℕ}
    {α_r α_p β_r β_p M_s M_d t₀ : ℝ}
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    {X x X' x' : ℝ → Fin N → ℝ}
    (hXd : ∀ s ∈ Ici t₀, ∀ j : Fin N, HasDerivAt (fun r => X r j) (X' s j) s)
    (hxd : ∀ s ∈ Ici t₀, ∀ j : Fin N, HasDerivAt (fun r => x r j) (x' s j) s)
    (hXs : ∀ s ∈ Ici t₀, ∀ j : Fin N, |X s j| ≤ M_s)
    (hxs : ∀ s ∈ Ici t₀, ∀ j : Fin N, |x s j| ≤ M_s)
    (hXd_bd : ∀ s ∈ Ici t₀, ∀ j : Fin N, |X' s j| ≤ M_d)
    (hxd_bd : ∀ s ∈ Ici t₀, ∀ j : Fin N, |x' s j| ≤ M_d)
    (i : Fin N) :
    let F : ℝ → ℝ := fun r =>
      forcingTerm α_r α_p β_r β_p A_p A_r (x r) (errorCoord (X r) (x r)) i
    ∃ F' : ℝ → ℝ,
      (∀ s ∈ Ici t₀, HasDerivAt F (F' s) s) ∧
      (∀ s ∈ Ici t₀, |F s| ≤ idealForcingRowNorm α_r α_p β_r β_p A_p A_r i * M_s) ∧
      (∀ s ∈ Ici t₀, |F' s| ≤ idealForcingRowNorm α_r α_p β_r β_p A_p A_r i * M_d) := by
  intro F
  let F' : ℝ → ℝ := fun s =>
    α_r * X' s i + β_r * ∑ j : Fin N, A_r i j * X' s j -
      (α_p * x' s i + β_p * ∑ j : Fin N, A_p i j * x' s j)
  have hF_eq : ∀ r : ℝ, F r =
      α_r * X r i + β_r * ∑ j : Fin N, A_r i j * X r j -
        (α_p * x r i + β_p * ∑ j : Fin N, A_p i j * x r j) := fun r => by
    have h := staticFastInput_ref_sub_plant_eq_forcingTerm α_r α_p β_r β_p A_p A_r (X r) (x r) i
    simpa [F, staticFastInput_def] using h.symm
  refine ⟨F', ?_, ?_, ?_⟩
  · intro s hs
    have hsumX : HasDerivAt (fun r => ∑ j : Fin N, A_r i j * X r j)
        (∑ j : Fin N, A_r i j * X' s j) s :=
      HasDerivAt.fun_sum fun j _ => (hXd s hs j).const_mul (A_r i j)
    have hsumx : HasDerivAt (fun r => ∑ j : Fin N, A_p i j * x r j)
        (∑ j : Fin N, A_p i j * x' s j) s :=
      HasDerivAt.fun_sum fun j _ => (hxd s hs j).const_mul (A_p i j)
    have hsub := (((hXd s hs i).const_mul α_r).add (hsumX.const_mul β_r)).sub
      (((hxd s hs i).const_mul α_p).add (hsumx.const_mul β_p))
    have hfn : F = fun r => α_r * X r i + β_r * ∑ j : Fin N, A_r i j * X r j -
        (α_p * x r i + β_p * ∑ j : Fin N, A_p i j * x r j) := funext hF_eq
    rw [hfn]
    exact hsub
  · intro s hs
    rw [hF_eq s]
    exact forcingTerm_linear_abs_le α_r α_p β_r β_p M_s A_p A_r (hXs s hs) (hxs s hs) i
  · intro s hs
    exact forcingTerm_linear_abs_le α_r α_p β_r β_p M_d A_p A_r (hXd_bd s hs) (hxd_bd s hs) i

/-- **Automatic differentiability and gain-independent derivative bound for $F_i(t)$** along any
solution of `\eqref{Eq:ClosedLoop_Ideal}` with bounded sigmoid $|S| \le S_{\max}$ and initial state
bound $R_0$. -/
theorem closedLoopIdeal_forcing_deriv_bound {N : ℕ}
    {S : ℝ → ℝ} {S_max α_r α_p β_r β_p ε R₀ t₀ : ℝ}
    (hS_bd : ∀ u : ℝ, |S u| ≤ S_max) (hS_nn : 0 ≤ S_max) (hR : 0 ≤ R₀) (hε : 0 < ε)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (k : Fin N → ℝ)
    (u x y X Y : ℝ → Fin N → ℝ)
    (hsol : IsIdealClosedLoopSolution S α_r α_p β_r β_p ε A_p A_r k u x y X Y (Ici t₀))
    (hinit : ∀ j : Fin N, |x t₀ j| ≤ R₀ ∧ |y t₀ j| ≤ R₀ ∧ |X t₀ j| ≤ R₀ ∧ |Y t₀ j| ≤ R₀)
    (i : Fin N) :
    ∃ F' : ℝ → ℝ,
      (∀ s ∈ Ici t₀,
        HasDerivAt (fun r => forcingTerm α_r α_p β_r β_p A_p A_r (x r) (errorCoord (X r) (x r)) i)
          (F' s) s) ∧
      (∀ s ∈ Ici t₀, |F' s| ≤ idealForcingDerivBound α_r α_p β_r β_p ε S_max R₀ A_p A_r i) := by
  have hX_all : ∀ s ∈ Ici t₀, ∀ j : Fin N,
      |X s j| ≤ oscStateBound ε S_max R₀ ∧
      |staticFastRHS S α_r β_r A_r (X s) (Y s) j| ≤ oscDerivBound ε S_max R₀ := by
    intro s hs j
    have hb := oscillator_uniform_bound hε hS_nn hR (hinit j).2.2.1 (hinit j).2.2.2
      (fun r hr => (hsol.1 r hr j).1) (fun r hr => (hsol.1 r hr j).2.1)
      (fun _ _ => hS_bd _) hs
    exact ⟨hb.1, hb.2.2⟩
  have hx_all : ∀ s ∈ Ici t₀, ∀ j : Fin N,
      |x s j| ≤ oscStateBound ε S_max R₀ ∧
      |closedLoopPlantFastRHS S α_p β_p A_p (x s) (y s) (u s) j| ≤
        oscDerivBound ε S_max R₀ := by
    intro s hs j
    have hb := oscillator_uniform_bound hε hS_nn hR (hinit j).1 (hinit j).2.1
      (fun r hr => (hsol.1 r hr j).2.2.1) (fun r hr => (hsol.1 r hr j).2.2.2)
      (fun _ _ => hS_bd _) hs
    exact ⟨hb.1, hb.2.2⟩
  obtain ⟨F', hFd, _, hF'bd⟩ := forcingTerm_deriv_and_bounds A_p A_r
    (fun s hs j => (hsol.1 s hs j).1) (fun s hs j => (hsol.1 s hs j).2.2.1)
    (fun s hs j => (hX_all s hs j).1) (fun s hs j => (hx_all s hs j).1)
    (fun s hs j => (hX_all s hs j).2) (fun s hs j => (hx_all s hs j).2) i
  exact ⟨F', hFd, hF'bd⟩

/-! ## Proposition `prop:u_ideal`: Trajectory, `limsup`, and `IsBigO` Theorems -/

/-- **Proposition `\ref{prop:u_ideal}` — Quantitative Trajectory Bound**: under `L`-Lipschitz
sigmoid $S$, forcing derivative bound $|\dot{F}_i| \le M_F$, and integral controller
$\dot{u}_i = k_i (F_i - u_i)$, for all $t \ge t_1 \ge t_0$:
$$
e_{X_i}(t)^2 \le 2 V_i(t_1) e^{-\mu (t - t_1)} +
  \frac{L^2}{\mu} \left(|F_i(t_0) - u_i(t_0)| e^{-k_i (t_1 - t_0)} + \frac{M_F}{k_i}\right)^2.
$$ -/
theorem prop_u_ideal_trajectory_bound {N : ℕ}
    {S : ℝ → ℝ} {L : ℝ} (hS : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    {α_r α_p β_r β_p ε k_i M_F t₀ t₁ : ℝ}
    (hε : 0 < ε) (hk : 0 < k_i) (hMF : 0 ≤ M_F) (ht₁ : t₀ ≤ t₁)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (X x e_Y u : ℝ → Fin N → ℝ) (i : Fin N) (F_i' : ℝ → ℝ)
    (hFd : ∀ s ∈ Ici t₀,
      HasDerivAt (fun r => forcingTerm α_r α_p β_r β_p A_p A_r (x r) (errorCoord (X r) (x r)) i)
        (F_i' s) s)
    (hFbd : ∀ s ∈ Ici t₀, |F_i' s| ≤ M_F)
    (hu_d : ∀ s ∈ Ici t₀,
      HasDerivAt (fun r => u r i)
        (adaptiveCouplingRHS k_i
          (forcingTerm α_r α_p β_r β_p A_p A_r (x s) (errorCoord (X s) (x s)) i) (u s i)) s)
    (heX_d : ∀ s ∈ Ici t₀,
      HasDerivAt (fun r => errorCoord (X r) (x r) i)
        (errorFastRHS S α_r α_p β_r β_p A_p A_r (X s) (x s) (u s)
          (errorCoord (X s) (x s)) (e_Y s) i) s)
    (heY_d : ∀ s ∈ Ici t₀,
      HasDerivAt (fun r => e_Y r i) (errorSlowRHS ε (errorCoord (X s) (x s)) (e_Y s) i) s)
    {t : ℝ} (ht : t₁ ≤ t) :
    let μ := min 1 (2 * ε)
    let F₀ := forcingTerm α_r α_p β_r β_p A_p A_r (x t₀) (errorCoord (X t₀) (x t₀)) i
    let D := L * (|F₀ - u t₀ i| * Real.exp (-(k_i * (t₁ - t₀))) + M_F / k_i)
    errorCoord (X t) (x t) i ^ 2 ≤
      2 * errorLyapunov ε (errorCoord (X t₁) (x t₁) i) (e_Y t₁ i) *
        Real.exp (-(μ * (t - t₁))) + D ^ 2 / μ := by
  intro μ F₀ D
  have hD_nn : 0 ≤ D := by dsimp [D]; positivity
  let d : ℝ → ℝ := fun s =>
    S (staticFastInput α_r β_r A_r (X s) i) - S (closedLoopPlantInput α_p β_p A_p (x s) (u s) i)
  have heX_forced : ∀ s ∈ Ici t₁,
      HasDerivAt (fun r => errorCoord (X r) (x r) i)
        (-errorCoord (X s) (x s) i - e_Y s i + d s) s := by
    intro s hs
    convert heX_d s (ht₁.trans hs) using 1
    simp only [errorFastRHS_def, d]
    ring
  have heY_forced : ∀ s ∈ Ici t₁,
      HasDerivAt (fun r => e_Y r i) (ε * (errorCoord (X s) (x s) i - e_Y s i)) s :=
    fun s hs => heY_d s (ht₁.trans hs)
  have hd_bd : ∀ s ∈ Ici t₁, |d s| ≤ D := by
    intro s hs
    have hs0 : t₀ ≤ s := ht₁.trans hs
    have h1 := abs_ideal_nonlinearMismatch_le hS α_r α_p β_r β_p A_p A_r (X s) (x s) (u s) i
    have htrack := (adaptiveCoupling_error_bound hk hMF hFd hFbd hu_d hs0).2
    have hexp_mono : Real.exp (-(k_i * (s - t₀))) ≤ Real.exp (-(k_i * (t₁ - t₀))) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hk, (mem_Ici.mp hs)]
    have htrack_t1 :
        |forcingTerm α_r α_p β_r β_p A_p A_r (x s) (errorCoord (X s) (x s)) i - u s i| ≤
          |F₀ - u t₀ i| * Real.exp (-(k_i * (t₁ - t₀))) + M_F / k_i :=
      htrack.trans (by gcongr)
    exact h1.trans (mul_le_mul_of_nonneg_left htrack_t1 hL)
  exact (forcedError_lyapunov_bound hε hD_nn heX_forced heY_forced hd_bd ht).2

/-- **Proposition `\ref{prop:u_ideal}` — Eventual Tolerance Bound**: for any closed-loop solution
of `\eqref{Eq:ClosedLoop_Ideal}` and any tolerance $\eta > 0$, eventually as $t \to \infty$,
$|e_{X_i}(t)| \le \mathrm{idealTrackingConst}(\dots, i) / k_i + \eta$. -/
theorem prop_u_ideal_eventually_le_add {N : ℕ}
    {S : ℝ → ℝ} {L S_max α_r α_p β_r β_p ε R₀ t₀ η : ℝ}
    (hS_lip : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (hS_bd : ∀ u : ℝ, |S u| ≤ S_max) (hS_nn : 0 ≤ S_max) (hR : 0 ≤ R₀)
    (hε : 0 < ε) (hη : 0 < η)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (k : Fin N → ℝ) (i : Fin N) (hk : 0 < k i)
    (u x y X Y : ℝ → Fin N → ℝ)
    (hsol : IsIdealClosedLoopSolution S α_r α_p β_r β_p ε A_p A_r k u x y X Y (Ici t₀))
    (hinit : ∀ j : Fin N, |x t₀ j| ≤ R₀ ∧ |y t₀ j| ≤ R₀ ∧ |X t₀ j| ≤ R₀ ∧ |Y t₀ j| ≤ R₀) :
    ∀ᶠ t in atTop,
      |errorCoord (X t) (x t) i| ≤
        idealTrackingConst L α_r α_p β_r β_p ε S_max R₀ A_p A_r i / k i + η := by
  have herr := isErrorControlSolution_of_isClosedLoopControlSolution S α_r α_p β_r β_p ε
    A_p A_r u x y X Y (Ici t₀) hsol.1
  obtain ⟨F', hFd, hFbd⟩ := closedLoopIdeal_forcing_deriv_bound hS_bd hS_nn hR hε A_p A_r k
    u x y X Y hsol hinit i
  have hμ : 0 < min 1 (2 * ε) := lt_min zero_lt_one (by positivity)
  have hMF_nn := idealForcingDerivBound_nonneg hS_nn α_r α_p β_r β_p ε R₀ A_p A_r i
  have hev := eventually_abs_le_of_two_stage_exp hμ hk hL (abs_nonneg _) hMF_nn hη
    (V := fun s => errorLyapunov ε (errorCoord (X s) (x s) i) (errorCoord (Y s) (y s) i))
    (fun t₁ ht₁ t ht => prop_u_ideal_trajectory_bound hS_lip hL hε hk hMF_nn ht₁ A_p A_r
      X x (fun s => errorCoord (Y s) (y s)) u i F' hFd hFbd
      (fun s hs => hsol.2 s hs i) (fun s hs => (herr s hs i).1) (fun s hs => (herr s hs i).2) ht)
  filter_upwards [hev] with t ht
  convert ht using 1
  unfold idealTrackingConst
  ring

/-- **Proposition `\ref{prop:u_ideal}` — Sharp `Filter.limsup` Bound**: for any solution of
`\eqref{Eq:ClosedLoop_Ideal}`,
$0 \le \limsup_{t \to \infty} |e_{X_i}(t)| \le \mathrm{idealTrackingConst}(\dots, i) / k_i$. -/
theorem prop_u_ideal_limsup_le {N : ℕ}
    {S : ℝ → ℝ} {L S_max α_r α_p β_r β_p ε R₀ t₀ : ℝ}
    (hS_lip : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (hS_bd : ∀ u : ℝ, |S u| ≤ S_max) (hS_nn : 0 ≤ S_max) (hR : 0 ≤ R₀) (hε : 0 < ε)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (k : Fin N → ℝ) (i : Fin N) (hk : 0 < k i)
    (u x y X Y : ℝ → Fin N → ℝ)
    (hsol : IsIdealClosedLoopSolution S α_r α_p β_r β_p ε A_p A_r k u x y X Y (Ici t₀))
    (hinit : ∀ j : Fin N, |x t₀ j| ≤ R₀ ∧ |y t₀ j| ≤ R₀ ∧ |X t₀ j| ≤ R₀ ∧ |Y t₀ j| ≤ R₀) :
    0 ≤ Filter.limsup (fun t => |errorCoord (X t) (x t) i|) atTop ∧
    Filter.limsup (fun t => |errorCoord (X t) (x t) i|) atTop ≤
      idealTrackingConst L α_r α_p β_r β_p ε S_max R₀ A_p A_r i / k i :=
  limsup_nonneg_le_of_eventually_le_add (fun _ => abs_nonneg _) fun _ hη =>
    prop_u_ideal_eventually_le_add hS_lip hL hS_bd hS_nn hR hε hη A_p A_r k i hk
      u x y X Y hsol hinit

/-- Uniform gain lower bound corollary of `prop_u_ideal_limsup_le` when $0 < k_{\min} \le k_i$. -/
theorem prop_u_ideal_limsup_le_of_le {N : ℕ}
    {S : ℝ → ℝ} {L S_max α_r α_p β_r β_p ε R₀ t₀ k_min : ℝ}
    (hS_lip : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (hS_bd : ∀ u : ℝ, |S u| ≤ S_max) (hS_nn : 0 ≤ S_max) (hR : 0 ≤ R₀) (hε : 0 < ε)
    (hk_min : 0 < k_min)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (k : Fin N → ℝ) (i : Fin N) (hk : k_min ≤ k i)
    (u x y X Y : ℝ → Fin N → ℝ)
    (hsol : IsIdealClosedLoopSolution S α_r α_p β_r β_p ε A_p A_r k u x y X Y (Ici t₀))
    (hinit : ∀ j : Fin N, |x t₀ j| ≤ R₀ ∧ |y t₀ j| ≤ R₀ ∧ |X t₀ j| ≤ R₀ ∧ |Y t₀ j| ≤ R₀) :
    0 ≤ Filter.limsup (fun t => |errorCoord (X t) (x t) i|) atTop ∧
    Filter.limsup (fun t => |errorCoord (X t) (x t) i|) atTop ≤
      idealTrackingConst L α_r α_p β_r β_p ε S_max R₀ A_p A_r i / k_min := by
  have hlim := prop_u_ideal_limsup_le hS_lip hL hS_bd hS_nn hR hε A_p A_r k i
    (lt_of_lt_of_le hk_min hk) u x y X Y hsol hinit
  have hC := idealTrackingConst_nonneg hL hS_nn α_r α_p β_r β_p ε R₀ A_p A_r i
  exact ⟨hlim.1, hlim.2.trans (div_le_div_of_nonneg_left hC hk_min hk)⟩

/-- **Proposition `\ref{prop:u_ideal}` — Componentwise `IsBigO` Theorem**:
$\limsup_{t \to \infty} |e_{X_i}(k, t)| = O(1 / k)$ as $k \to \infty$ whenever $K_k(i) \ge k$. -/
theorem prop_u_ideal_limsup_isBigO {N : ℕ}
    {S : ℝ → ℝ} {L S_max α_r α_p β_r β_p ε R₀ t₀ : ℝ}
    (hS_lip : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (hS_bd : ∀ u : ℝ, |S u| ≤ S_max) (hS_nn : 0 ≤ S_max) (hR : 0 ≤ R₀) (hε : 0 < ε)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (i : Fin N)
    (K : ℝ → Fin N → ℝ) (u x y X Y : ℝ → ℝ → Fin N → ℝ)
    (hK : ∀ᶠ k in atTop, k ≤ K k i)
    (hsol : ∀ᶠ k in atTop,
      IsIdealClosedLoopSolution S α_r α_p β_r β_p ε A_p A_r (K k)
        (u k) (x k) (y k) (X k) (Y k) (Ici t₀))
    (hinit : ∀ᶠ k in atTop,
      ∀ j : Fin N, |x k t₀ j| ≤ R₀ ∧ |y k t₀ j| ≤ R₀ ∧ |X k t₀ j| ≤ R₀ ∧ |Y k t₀ j| ≤ R₀) :
    (fun k : ℝ => Filter.limsup (fun t => |errorCoord (X k t) (x k t) i|) atTop)
      =O[atTop] (fun k : ℝ => 1 / k) := by
  set C := idealTrackingConst L α_r α_p β_r β_p ε S_max R₀ A_p A_r i
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hK, hsol, hinit] with k hk_pos hKk hsol_k hinit_k
  have hlim := prop_u_ideal_limsup_le_of_le hS_lip hL hS_bd hS_nn hR hε hk_pos
    A_p A_r (K k) i hKk (u k) (x k) (y k) (X k) (Y k) hsol_k hinit_k
  rw [Real.norm_eq_abs, abs_of_nonneg hlim.1, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hk_pos)]
  calc Filter.limsup (fun t => |errorCoord (X k t) (x k t) i|) atTop
    _ ≤ C / k := hlim.2
    _ = C * (1 / k) := by ring

/-- **Proposition `\ref{prop:u_ideal}` — Vector-Norm `IsBigO` Theorem**:
$\limsup_{t \to \infty} \|e_X(k, t)\| = O(1 / k)$ as $k \to \infty$ whenever $K_k(i) \ge k$ for
all nodes $i \in \mathrm{Fin}\,N$. -/
theorem prop_u_ideal_norm_limsup_isBigO {N : ℕ}
    {S : ℝ → ℝ} {L S_max α_r α_p β_r β_p ε R₀ t₀ : ℝ}
    (hS_lip : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (hS_bd : ∀ u : ℝ, |S u| ≤ S_max) (hS_nn : 0 ≤ S_max) (hR : 0 ≤ R₀) (hε : 0 < ε)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (K : ℝ → Fin N → ℝ) (u x y X Y : ℝ → ℝ → Fin N → ℝ)
    (hK : ∀ᶠ k in atTop, ∀ i : Fin N, k ≤ K k i)
    (hsol : ∀ᶠ k in atTop,
      IsIdealClosedLoopSolution S α_r α_p β_r β_p ε A_p A_r (K k)
        (u k) (x k) (y k) (X k) (Y k) (Ici t₀))
    (hinit : ∀ᶠ k in atTop,
      ∀ j : Fin N, |x k t₀ j| ≤ R₀ ∧ |y k t₀ j| ≤ R₀ ∧ |X k t₀ j| ≤ R₀ ∧ |Y k t₀ j| ≤ R₀) :
    (fun k : ℝ => Filter.limsup (fun t => ‖errorCoord (X k t) (x k t)‖) atTop)
      =O[atTop] (fun k : ℝ => 1 / k) := by
  set C := ∑ i : Fin N, idealTrackingConst L α_r α_p β_r β_p ε S_max R₀ A_p A_r i
  have hCi_nn : ∀ i : Fin N,
      0 ≤ idealTrackingConst L α_r α_p β_r β_p ε S_max R₀ A_p A_r i :=
    fun i => idealTrackingConst_nonneg hL hS_nn α_r α_p β_r β_p ε R₀ A_p A_r i
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun i _ => hCi_nn i
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hK, hsol, hinit] with k hk_pos hKk hsol_k hinit_k
  have hlim : 0 ≤ Filter.limsup (fun t => ‖errorCoord (X k t) (x k t)‖) atTop ∧
      Filter.limsup (fun t => ‖errorCoord (X k t) (x k t)‖) atTop ≤ C / k := by
    refine limsup_nonneg_le_of_eventually_le_add (fun _ => norm_nonneg _) fun η hη => ?_
    have hall : ∀ i : Fin N, ∀ᶠ t in atTop,
        |errorCoord (X k t) (x k t) i| ≤ C / k + η := fun i => by
      have hi := prop_u_ideal_eventually_le_add hS_lip hL hS_bd hS_nn hR hε hη A_p A_r (K k) i
        (lt_of_lt_of_le hk_pos (hKk i)) (u k) (x k) (y k) (X k) (Y k) hsol_k hinit_k
      have hCi_le : idealTrackingConst L α_r α_p β_r β_p ε S_max R₀ A_p A_r i ≤ C :=
        Finset.single_le_sum (fun j _ => hCi_nn j) (Finset.mem_univ i)
      have hdiv_le : idealTrackingConst L α_r α_p β_r β_p ε S_max R₀ A_p A_r i / K k i ≤
          C / k :=
        (div_le_div_of_nonneg_left (hCi_nn i) hk_pos (hKk i)).trans
          (div_le_div_of_nonneg_right hCi_le hk_pos.le)
      filter_upwards [hi] with t ht
      linarith
    filter_upwards [eventually_all.mpr hall] with t ht
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => by
      simpa [Real.norm_eq_abs] using ht i
  rw [Real.norm_eq_abs, abs_of_nonneg hlim.1, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hk_pos)]
  calc Filter.limsup (fun t => ‖errorCoord (X k t) (x k t)‖) atTop
    _ ≤ C / k := hlim.2
    _ = C * (1 / k) := by ring

/-- **Proposition `\ref{prop:u_ideal}` — Limit-Form `IsBigO` Theorem**: whenever
$\lim_{t \to \infty} \|e_X(k, t)\| = \ell(k)$ exists for large $k$, $\ell(k) = O(1 / k)$. -/
theorem prop_u_ideal_tendsto_isBigO {N : ℕ}
    {S : ℝ → ℝ} {L S_max α_r α_p β_r β_p ε R₀ t₀ : ℝ}
    (hS_lip : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (hS_bd : ∀ u : ℝ, |S u| ≤ S_max) (hS_nn : 0 ≤ S_max) (hR : 0 ≤ R₀) (hε : 0 < ε)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (K : ℝ → Fin N → ℝ) (u x y X Y : ℝ → ℝ → Fin N → ℝ) (ℓ : ℝ → ℝ)
    (hK : ∀ᶠ k in atTop, ∀ i : Fin N, k ≤ K k i)
    (hsol : ∀ᶠ k in atTop,
      IsIdealClosedLoopSolution S α_r α_p β_r β_p ε A_p A_r (K k)
        (u k) (x k) (y k) (X k) (Y k) (Ici t₀))
    (hinit : ∀ᶠ k in atTop,
      ∀ j : Fin N, |x k t₀ j| ≤ R₀ ∧ |y k t₀ j| ≤ R₀ ∧ |X k t₀ j| ≤ R₀ ∧ |Y k t₀ j| ≤ R₀)
    (htend : ∀ᶠ k in atTop, Tendsto (fun t => ‖errorCoord (X k t) (x k t)‖) atTop (𝓝 (ℓ k))) :
    ℓ =O[atTop] (fun k : ℝ => 1 / k) := by
  have hO := prop_u_ideal_norm_limsup_isBigO hS_lip hL hS_bd hS_nn hR hε A_p A_r
    K u x y X Y hK hsol hinit
  refine hO.congr' ?_ EventuallyEq.rfl
  filter_upwards [htend] with k hk
  exact hk.limsup_eq

/-- Direct instantiation of `prop_u_ideal_norm_limsup_isBigO` for any bounded locally odd sigmoid
`IsLocallyOddSigmoid S S'` (automatically supplying Lipschitz constant $L = S'(0) > 0$). -/
theorem prop_u_ideal_locallyOddSigmoid_limsup_isBigO {N : ℕ}
    {S S' : ℝ → ℝ} (hS : IsLocallyOddSigmoid S S')
    {S_max α_r α_p β_r β_p ε R₀ t₀ : ℝ}
    (hS_bd : ∀ u : ℝ, |S u| ≤ S_max) (hS_nn : 0 ≤ S_max) (hR : 0 ≤ R₀) (hε : 0 < ε)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (K : ℝ → Fin N → ℝ) (u x y X Y : ℝ → ℝ → Fin N → ℝ)
    (hK : ∀ᶠ k in atTop, ∀ i : Fin N, k ≤ K k i)
    (hsol : ∀ᶠ k in atTop,
      IsIdealClosedLoopSolution S α_r α_p β_r β_p ε A_p A_r (K k)
        (u k) (x k) (y k) (X k) (Y k) (Ici t₀))
    (hinit : ∀ᶠ k in atTop,
      ∀ j : Fin N, |x k t₀ j| ≤ R₀ ∧ |y k t₀ j| ≤ R₀ ∧ |X k t₀ j| ≤ R₀ ∧ |Y k t₀ j| ≤ R₀) :
    (fun k : ℝ => Filter.limsup (fun t => ‖errorCoord (X k t) (x k t)‖) atTop)
      =O[atTop] (fun k : ℝ => 1 / k) :=
  prop_u_ideal_norm_limsup_isBigO hS.lipschitz_bound (hS.deriv_pos 0).le hS_bd hS_nn hR hε
    A_p A_r K u x y X Y hK hsol hinit

/-! ## Section 3: Co-evolutionary Ideal Implementation (`eq:ideal_implementation`–`eq:ai`) -/

/-- Active-regime ($|x_c| \ge \delta$) sigmoid mismatch bound in `\eqref{eq:oneC}`:
$|S(\mathrm{staticFastInput}) - S(\mathrm{coevPlantInput})| \le L |x_c| |a_i^* - a_i|$. -/
theorem abs_coev_nonlinearMismatch_le_of_le_abs {N : ℕ}
    {S : ℝ → ℝ} {L : ℝ} (hS : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|)
    (α_r α_p β_r β_p δ : ℝ) (hδ : 0 < δ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (X x a : Fin N → ℝ) (x_c : ℝ)
    (hxc : δ ≤ |x_c|) (i : Fin N) :
    |S (staticFastInput α_r β_r A_r X i) - S (coevPlantInput α_p β_p A_p x a x_c i)| ≤
      L * |x_c| *
        |coevTargetCoupling δ x_c
          (forcingTerm α_r α_p β_r β_p A_p A_r x (errorCoord X x) i) - a i| := by
  have hlip := hS (staticFastInput α_r β_r A_r X i) (coevPlantInput α_p β_p A_p x a x_c i)
  have harg : staticFastInput α_r β_r A_r X i - coevPlantInput α_p β_p A_p x a x_c i =
      forcingTerm α_r α_p β_r β_p A_p A_r x (errorCoord X x) i - a i * x_c := by
    rw [coevPlantInput_def, ← sub_sub, staticFastInput_ref_sub_plant_eq_forcingTerm]
  have hstar := mul_coevTargetCoupling_of_le_abs hδ hxc
    (F_i := forcingTerm α_r α_p β_r β_p A_p A_r x (errorCoord X x) i)
  have hdiff : forcingTerm α_r α_p β_r β_p A_p A_r x (errorCoord X x) i - a i * x_c =
      x_c * (coevTargetCoupling δ x_c
        (forcingTerm α_r α_p β_r β_p A_p A_r x (errorCoord X x) i) - a i) := by
    linarith
  rw [harg, hdiff, abs_mul] at hlip
  linarith

/-- General sigmoid mismatch bound across all $x_c \in \mathbb{R}$ (including $|x_c| < \delta$). -/
theorem abs_coev_nonlinearMismatch_le_general {N : ℕ}
    {S : ℝ → ℝ} {L : ℝ} (hS : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (α_r α_p β_r β_p δ : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (X x a : Fin N → ℝ) (x_c : ℝ) (i : Fin N) :
    let F_i := forcingTerm α_r α_p β_r β_p A_p A_r x (errorCoord X x) i
    let a_star := coevTargetCoupling δ x_c F_i
    |S (staticFastInput α_r β_r A_r X i) - S (coevPlantInput α_p β_p A_p x a x_c i)| ≤
      L * (|F_i - a_star * x_c| + |x_c| * |a_star - a i|) := by
  intro F_i a_star
  have hlip := hS (staticFastInput α_r β_r A_r X i) (coevPlantInput α_p β_p A_p x a x_c i)
  have harg : staticFastInput α_r β_r A_r X i - coevPlantInput α_p β_p A_p x a x_c i =
      F_i - a i * x_c := by
    rw [coevPlantInput_def, ← sub_sub, staticFastInput_ref_sub_plant_eq_forcingTerm]
  have hsplit : F_i - a i * x_c = (F_i - a_star * x_c) + x_c * (a_star - a i) := by ring
  have htri : |F_i - a i * x_c| ≤ |F_i - a_star * x_c| + |x_c| * |a_star - a i| := by
    rw [hsplit]
    calc |(F_i - a_star * x_c) + x_c * (a_star - a i)|
      _ ≤ |F_i - a_star * x_c| + |x_c * (a_star - a i)| := abs_add_le _ _
      _ = |F_i - a_star * x_c| + |x_c| * |a_star - a i| := by rw [abs_mul]
  rw [harg] at hlip
  exact hlip.trans (mul_le_mul_of_nonneg_left htri hL)

/-- Uniform derivative bound on $\dot{a}_i^*(t)$ for `\eqref{eq:ai}` on the active region
$|x_c(t)| \ge \delta$. -/
noncomputable def coevTargetDerivBound {N : ℕ} (α_r α_p β_r β_p δ ε S_max R₀ : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  2 * idealForcingRowNorm α_r α_p β_r β_p A_p A_r i * oscStateBound ε S_max R₀ *
    oscDerivBound ε S_max R₀ / δ ^ 2

theorem coevTargetDerivBound_nonneg {N : ℕ} {S_max : ℝ} (hS : 0 ≤ S_max)
    (α_r α_p β_r β_p δ ε R₀ : ℝ) (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    0 ≤ coevTargetDerivBound α_r α_p β_r β_p δ ε S_max R₀ A_p A_r i := by
  unfold coevTargetDerivBound
  have h1 := idealForcingRowNorm_nonneg α_r α_p β_r β_p A_p A_r i
  have h2 := oscStateBound_nonneg ε S_max R₀
  have h3 := oscDerivBound_nonneg hS ε R₀
  positivity

/-- Gain-independent tracking constant for the active-regime co-evolutionary ideal law. -/
noncomputable def coevTrackingConst {N : ℕ} (L α_r α_p β_r β_p δ ε S_max R₀ : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) : ℝ :=
  L * oscStateBound ε S_max R₀ *
    coevTargetDerivBound α_r α_p β_r β_p δ ε S_max R₀ A_p A_r i / Real.sqrt (min 1 (2 * ε))

theorem coevTrackingConst_def {N : ℕ} (L α_r α_p β_r β_p δ ε S_max R₀ : ℝ)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    coevTrackingConst L α_r α_p β_r β_p δ ε S_max R₀ A_p A_r i =
      L * oscStateBound ε S_max R₀ *
        coevTargetDerivBound α_r α_p β_r β_p δ ε S_max R₀ A_p A_r i /
          Real.sqrt (min 1 (2 * ε)) :=
  rfl

theorem coevTrackingConst_nonneg {N : ℕ} {L S_max : ℝ} (hL : 0 ≤ L) (hS : 0 ≤ S_max)
    (α_r α_p β_r β_p δ ε R₀ : ℝ) (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (i : Fin N) :
    0 ≤ coevTrackingConst L α_r α_p β_r β_p δ ε S_max R₀ A_p A_r i := by
  unfold coevTrackingConst
  have h1 := oscStateBound_nonneg ε S_max R₀
  have h2 := coevTargetDerivBound_nonneg hS α_r α_p β_r β_p δ ε R₀ A_p A_r i
  have h3 : 0 ≤ Real.sqrt (min 1 (2 * ε)) := Real.sqrt_nonneg _
  positivity

/-- **Automatic differentiability and uniform derivative bound for $a_i^*(t) = F_i(t) / x_c(t)$**
along any solution of `\eqref{eq:oneC}` on the active region $|x_c(s)| \ge \delta > 0$. -/
theorem coevClosedLoop_targetCoupling_deriv_bound {N : ℕ}
    {S : ℝ → ℝ} {S_max α_r α_p α_c β_r β_p δ ε τ_c R₀ t₀ : ℝ}
    (hS_bd : ∀ u : ℝ, |S u| ≤ S_max) (hS_nn : 0 ≤ S_max) (hR : 0 ≤ R₀)
    (hδ : 0 < δ) (hε : 0 < ε)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (g : Fin N → ℝ → ℝ → ℝ → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → ℝ)
    (x y : ℝ → Fin N → ℝ) (x_c y_c : ℝ → ℝ) (a X Y : ℝ → Fin N → ℝ)
    (hsol : IsCoevClosedLoopSolution S α_r α_p α_c β_r β_p ε τ_c A_p A_r g
      x y x_c y_c a X Y (Ici t₀))
    (hxc₀ : |x_c t₀| ≤ R₀) (hyc₀ : |y_c t₀| ≤ R₀)
    (hinit : ∀ j : Fin N, |x t₀ j| ≤ R₀ ∧ |y t₀ j| ≤ R₀ ∧ |X t₀ j| ≤ R₀ ∧ |Y t₀ j| ≤ R₀)
    (hxc_active : ∀ s ∈ Ici t₀, δ ≤ |x_c s|) (i : Fin N) :
    (∀ s ∈ Ici t₀, |x_c s| ≤ oscStateBound ε S_max R₀) ∧
    ∃ (a_star_i a_star_i' : ℝ → ℝ),
      (∀ s ∈ Ici t₀,
        a_star_i s =
          coevTargetCoupling δ (x_c s)
            (forcingTerm α_r α_p β_r β_p A_p A_r (x s) (errorCoord (X s) (x s)) i)) ∧
      (∀ s ∈ Ici t₀, HasDerivAt a_star_i (a_star_i' s) s) ∧
      (∀ s ∈ Ici t₀, |a_star_i' s| ≤
        coevTargetDerivBound α_r α_p β_r β_p δ ε S_max R₀ A_p A_r i) := by
  have hxc_all : ∀ s ∈ Ici t₀,
      |x_c s| ≤ oscStateBound ε S_max R₀ ∧
      |coevControllerFastRHS S α_c (x_c s) (y_c s)| ≤ oscDerivBound ε S_max R₀ := by
    intro s hs
    have hb := oscillator_uniform_bound hε hS_nn hR hxc₀ hyc₀
      (fun r hr => (hsol r hr).1) (fun r hr => (hsol r hr).2.1) (fun _ _ => hS_bd _) hs
    exact ⟨hb.1, hb.2.2⟩
  have hX_all : ∀ s ∈ Ici t₀, ∀ j : Fin N,
      |X s j| ≤ oscStateBound ε S_max R₀ ∧
      |staticFastRHS S α_r β_r A_r (X s) (Y s) j| ≤ oscDerivBound ε S_max R₀ := by
    intro s hs j
    have hb := oscillator_uniform_bound hε hS_nn hR (hinit j).2.2.1 (hinit j).2.2.2
      (fun r hr => ((hsol r hr).2.2 j).1) (fun r hr => ((hsol r hr).2.2 j).2.1)
      (fun _ _ => hS_bd _) hs
    exact ⟨hb.1, hb.2.2⟩
  have hx_all : ∀ s ∈ Ici t₀, ∀ j : Fin N,
      |x s j| ≤ oscStateBound ε S_max R₀ ∧
      |coevPlantFastRHS S α_p β_p A_p (x s) (y s) (a s) (x_c s) j| ≤
        oscDerivBound ε S_max R₀ := by
    intro s hs j
    have hb := oscillator_uniform_bound hε hS_nn hR (hinit j).1 (hinit j).2.1
      (fun r hr => ((hsol r hr).2.2 j).2.2.1) (fun r hr => ((hsol r hr).2.2 j).2.2.2.1)
      (fun _ _ => hS_bd _) hs
    exact ⟨hb.1, hb.2.2⟩
  obtain ⟨F', hF_deriv, hF_bd, hF'_bd⟩ := forcingTerm_deriv_and_bounds A_p A_r
    (fun s hs j => ((hsol s hs).2.2 j).1) (fun s hs j => ((hsol s hs).2.2 j).2.2.1)
    (fun s hs j => (hX_all s hs j).1) (fun s hs j => (hx_all s hs j).1)
    (fun s hs j => (hX_all s hs j).2) (fun s hs j => (hx_all s hs j).2) i
  let F : ℝ → ℝ := fun r =>
    forcingTerm α_r α_p β_r β_p A_p A_r (x r) (errorCoord (X r) (x r)) i
  let xc' : ℝ → ℝ := fun r => coevControllerFastRHS S α_c (x_c r) (y_c r)
  refine ⟨fun s hs => (hxc_all s hs).1,
    fun r => F r / x_c r,
    fun s => (F' s * x_c s - F s * xc' s) / x_c s ^ 2, ?_, ?_, ?_⟩
  · intro s hs
    exact (coevTargetCoupling_of_le_abs (hxc_active s hs)).symm
  · intro s hs
    have hxc_ne : x_c s ≠ 0 := by
      intro h0
      have hact := hxc_active s hs
      rw [h0, abs_zero] at hact
      linarith
    exact (hF_deriv s hs).div (hsol s hs).1 hxc_ne
  · intro s hs
    have hact := hxc_active s hs
    have hnum : |F' s * x_c s - F s * xc' s| ≤
        2 * idealForcingRowNorm α_r α_p β_r β_p A_p A_r i * oscStateBound ε S_max R₀ *
          oscDerivBound ε S_max R₀ := by
      have h1 : |F' s| * |x_c s| ≤
          (idealForcingRowNorm α_r α_p β_r β_p A_p A_r i * oscDerivBound ε S_max R₀) *
            oscStateBound ε S_max R₀ :=
        mul_le_mul (hF'_bd s hs) (hxc_all s hs).1 (abs_nonneg _)
          (mul_nonneg (idealForcingRowNorm_nonneg α_r α_p β_r β_p A_p A_r i)
            (oscDerivBound_nonneg hS_nn ε R₀))
      have h2 : |F s| * |xc' s| ≤
          (idealForcingRowNorm α_r α_p β_r β_p A_p A_r i * oscStateBound ε S_max R₀) *
            oscDerivBound ε S_max R₀ :=
        mul_le_mul (hF_bd s hs) (hxc_all s hs).2 (abs_nonneg _)
          (mul_nonneg (idealForcingRowNorm_nonneg α_r α_p β_r β_p A_p A_r i)
            (oscStateBound_nonneg ε S_max R₀))
      calc |F' s * x_c s - F s * xc' s|
        _ ≤ |F' s * x_c s| + |F s * xc' s| := abs_sub _ _
        _ = |F' s| * |x_c s| + |F s| * |xc' s| := by rw [abs_mul, abs_mul]
        _ ≤ 2 * idealForcingRowNorm α_r α_p β_r β_p A_p A_r i * oscStateBound ε S_max R₀ *
              oscDerivBound ε S_max R₀ := by linarith
    have hden : δ ^ 2 ≤ |x_c s ^ 2| := by
      rw [abs_pow]
      nlinarith [hδ, hact]
    rw [abs_div, coevTargetDerivBound]
    exact div_le_div₀
      (by
        have hf := idealForcingRowNorm_nonneg α_r α_p β_r β_p A_p A_r i
        have hs' := oscStateBound_nonneg ε S_max R₀
        have hd' := oscDerivBound_nonneg hS_nn ε R₀
        positivity)
      hnum (sq_pos_of_pos hδ) hden

/-- **Global piecewise trajectory bound for the co-evolutionary ideal law** across all
$x_c(t) \in \mathbb{R}$, incorporating the deadzone residual bound
$|F_i(s) - a_i^*(s) x_c(s)| \le \eta_\delta$. -/
theorem coevIdeal_piecewise_bound {N : ℕ}
    {S : ℝ → ℝ} {L : ℝ} (hS : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    {α_r α_p β_r β_p δ ε τ_c M_c M_star η_δ t₀ t₁ : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ_c) (hMc : 0 ≤ M_c) (hMstar : 0 ≤ M_star) (hη : 0 ≤ η_δ)
    (ht₁ : t₀ ≤ t₁)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (X x e_Y a : ℝ → Fin N → ℝ) (x_c : ℝ → ℝ) (i : Fin N)
    (a_star_i a_star_i' : ℝ → ℝ)
    (hstar_eq : ∀ s ∈ Ici t₀,
      a_star_i s =
        coevTargetCoupling δ (x_c s)
          (forcingTerm α_r α_p β_r β_p A_p A_r (x s) (errorCoord (X s) (x s)) i))
    (hstar_d : ∀ s ∈ Ici t₀, HasDerivAt a_star_i (a_star_i' s) s)
    (hstar_bd : ∀ s ∈ Ici t₀, |a_star_i' s| ≤ M_star)
    (ha_d : ∀ s ∈ Ici t₀,
      HasDerivAt (fun r => a r i) (adaptiveCouplingRHS τ_c (a_star_i s) (a s i)) s)
    (hdeadzone_bd : ∀ s ∈ Ici t₀,
      |forcingTerm α_r α_p β_r β_p A_p A_r (x s) (errorCoord (X s) (x s)) i -
        a_star_i s * x_c s| ≤ η_δ)
    (hxc_bd : ∀ s ∈ Ici t₀, |x_c s| ≤ M_c)
    (heX_d : ∀ s ∈ Ici t₀,
      HasDerivAt (fun r => errorCoord (X r) (x r) i)
        (-errorCoord (X s) (x s) i - e_Y s i +
          S (staticFastInput α_r β_r A_r (X s) i) -
          S (coevPlantInput α_p β_p A_p (x s) (a s) (x_c s) i)) s)
    (heY_d : ∀ s ∈ Ici t₀,
      HasDerivAt (fun r => e_Y r i) (errorSlowRHS ε (errorCoord (X s) (x s)) (e_Y s) i) s)
    {t : ℝ} (ht : t₁ ≤ t) :
    let μ := min 1 (2 * ε)
    let D := L * (η_δ + M_c *
      (|a_star_i t₀ - a t₀ i| * Real.exp (-(τ_c * (t₁ - t₀))) + M_star / τ_c))
    errorCoord (X t) (x t) i ^ 2 ≤
      2 * errorLyapunov ε (errorCoord (X t₁) (x t₁) i) (e_Y t₁ i) *
        Real.exp (-(μ * (t - t₁))) + D ^ 2 / μ := by
  intro μ D
  have hD_nn : 0 ≤ D := by dsimp [D]; positivity
  let d : ℝ → ℝ := fun s =>
    S (staticFastInput α_r β_r A_r (X s) i) -
      S (coevPlantInput α_p β_p A_p (x s) (a s) (x_c s) i)
  have heX_f : ∀ s ∈ Ici t₁,
      HasDerivAt (fun r => errorCoord (X r) (x r) i)
        (-errorCoord (X s) (x s) i - e_Y s i + d s) s := by
    intro s hs
    convert heX_d s (ht₁.trans hs) using 1
    simp only [d]
    ring
  have heY_f : ∀ s ∈ Ici t₁,
      HasDerivAt (fun r => e_Y r i) (ε * (errorCoord (X s) (x s) i - e_Y s i)) s :=
    fun s hs => heY_d s (ht₁.trans hs)
  have hd_bd : ∀ s ∈ Ici t₁, |d s| ≤ D := by
    intro s hs
    have hs0 : t₀ ≤ s := ht₁.trans hs
    have h1 := abs_coev_nonlinearMismatch_le_general hS hL α_r α_p β_r β_p δ A_p A_r
      (X s) (x s) (a s) (x_c s) i
    dsimp only at h1
    rw [← hstar_eq s hs0] at h1
    have htrack := (adaptiveCoupling_error_bound hτ hMstar hstar_d hstar_bd ha_d hs0).2
    have hexp_mono : Real.exp (-(τ_c * (s - t₀))) ≤ Real.exp (-(τ_c * (t₁ - t₀))) := by
      apply Real.exp_le_exp.mpr
      nlinarith [hτ, (mem_Ici.mp hs)]
    have htrack_t1 : |a_star_i s - a s i| ≤
        |a_star_i t₀ - a t₀ i| * Real.exp (-(τ_c * (t₁ - t₀))) + M_star / τ_c :=
      htrack.trans (by gcongr)
    have hdz := hdeadzone_bd s hs0
    calc |d s|
      _ ≤ L * (|forcingTerm α_r α_p β_r β_p A_p A_r (x s) (errorCoord (X s) (x s)) i -
            a_star_i s * x_c s| +
          |x_c s| * |a_star_i s - a s i|) := h1
      _ ≤ L * (η_δ + M_c *
          (|a_star_i t₀ - a t₀ i| * Real.exp (-(τ_c * (t₁ - t₀))) + M_star / τ_c)) := by
          gcongr
          exact hxc_bd s hs0
  exact (forcedError_lyapunov_bound hε hD_nn heX_f heY_f hd_bd ht).2

/-- **Active-regime `limsup` bound for the co-evolutionary ideal law**
`\eqref{eq:ideal_implementation}`–`\eqref{eq:ai}`: when $|x_c(s)| \ge \delta > 0$ on $[t_0, \infty)$
and $\tau_c > 0$,
$0 \le \limsup_{t \to \infty} |e_{X_i}(t)| \le \mathrm{coevTrackingConst}(\dots, i) / \tau_c$. -/
theorem coevIdeal_active_limsup_le {N : ℕ}
    {S : ℝ → ℝ} {L S_max α_r α_p α_c β_r β_p δ ε τ_c R₀ t₀ : ℝ}
    (hS_lip : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (hS_bd : ∀ u : ℝ, |S u| ≤ S_max) (hS_nn : 0 ≤ S_max) (hR : 0 ≤ R₀)
    (hδ : 0 < δ) (hε : 0 < ε) (hτ : 0 < τ_c)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (x y : ℝ → Fin N → ℝ) (x_c y_c : ℝ → ℝ) (a X Y : ℝ → Fin N → ℝ)
    (hsol : IsCoevClosedLoopSolution S α_r α_p α_c β_r β_p ε τ_c A_p A_r
      (fun j a_j xc _ xv _ eXv _ =>
        coevIdealLaw (coevTargetCoupling δ xc (forcingTerm α_r α_p β_r β_p A_p A_r xv eXv j)) a_j)
      x y x_c y_c a X Y (Ici t₀))
    (hxc₀ : |x_c t₀| ≤ R₀) (hyc₀ : |y_c t₀| ≤ R₀)
    (hinit : ∀ j : Fin N, |x t₀ j| ≤ R₀ ∧ |y t₀ j| ≤ R₀ ∧ |X t₀ j| ≤ R₀ ∧ |Y t₀ j| ≤ R₀)
    (hxc_active : ∀ s ∈ Ici t₀, δ ≤ |x_c s|) (i : Fin N) :
    0 ≤ Filter.limsup (fun t => |errorCoord (X t) (x t) i|) atTop ∧
    Filter.limsup (fun t => |errorCoord (X t) (x t) i|) atTop ≤
      coevTrackingConst L α_r α_p β_r β_p δ ε S_max R₀ A_p A_r i / τ_c := by
  obtain ⟨hxc_bd, a_star_i, a_star_i', hstar_eq, hstar_d, hstar_bd⟩ :=
    coevClosedLoop_targetCoupling_deriv_bound hS_bd hS_nn hR hδ hε A_p A_r _
      x y x_c y_c a X Y hsol hxc₀ hyc₀ hinit hxc_active i
  have ha_d : ∀ s ∈ Ici t₀,
      HasDerivAt (fun r => a r i) (adaptiveCouplingRHS τ_c (a_star_i s) (a s i)) s := by
    intro s hs
    have h1 := ((hsol s hs).2.2 i).2.2.2.2
    dsimp only at h1
    rw [coevIdealLaw_def, ← hstar_eq s hs] at h1
    exact h1
  have hdz0 : ∀ s ∈ Ici t₀,
      |forcingTerm α_r α_p β_r β_p A_p A_r (x s) (errorCoord (X s) (x s)) i -
        a_star_i s * x_c s| ≤ 0 := fun s hs => by
    rw [hstar_eq s hs, mul_coevTargetCoupling_of_le_abs hδ (hxc_active s hs), sub_self, abs_zero]
  have heX_d : ∀ s ∈ Ici t₀,
      HasDerivAt (fun r => errorCoord (X r) (x r) i)
        (-errorCoord (X s) (x s) i - errorCoord (Y s) (y s) i +
          S (staticFastInput α_r β_r A_r (X s) i) -
          S (coevPlantInput α_p β_p A_p (x s) (a s) (x_c s) i)) s := fun s hs =>
    (((hsol s hs).2.2 i).1.sub ((hsol s hs).2.2 i).2.2.1).congr_deriv (by
      simp only [staticFastRHS_def, coevPlantFastRHS_def, errorCoord_apply]; ring)
  have heY_d : ∀ s ∈ Ici t₀,
      HasDerivAt (fun r => errorCoord (Y r) (y r) i)
        (errorSlowRHS ε (errorCoord (X s) (x s)) (errorCoord (Y s) (y s)) i) s := fun s hs =>
    (((hsol s hs).2.2 i).2.1.sub ((hsol s hs).2.2 i).2.2.2.1).congr_deriv (by
      simp only [staticSlowRHS_def, errorSlowRHS_def, errorCoord_apply]; ring)
  have hμ : 0 < min 1 (2 * ε) := lt_min zero_lt_one (by positivity)
  have hMc_nn := oscStateBound_nonneg ε S_max R₀
  have hMstar_nn := coevTargetDerivBound_nonneg hS_nn α_r α_p β_r β_p δ ε R₀ A_p A_r i
  refine limsup_nonneg_le_of_eventually_le_add (fun _ => abs_nonneg _) fun η hη => ?_
  have hev := eventually_abs_le_of_two_stage_exp hμ hτ (mul_nonneg hL hMc_nn)
    (abs_nonneg _) hMstar_nn hη
    (V := fun s => errorLyapunov ε (errorCoord (X s) (x s) i) (errorCoord (Y s) (y s) i))
    fun t₁ ht₁ t ht => by
      have hp := coevIdeal_piecewise_bound hS_lip hL hε hτ hMc_nn hMstar_nn le_rfl ht₁ A_p A_r
        X x (fun s => errorCoord (Y s) (y s)) a x_c i a_star_i a_star_i' hstar_eq hstar_d
        hstar_bd ha_d hdz0 hxc_bd heX_d heY_d ht
      simpa only [zero_add, mul_assoc] using hp
  filter_upwards [hev] with t ht
  convert ht using 1
  unfold coevTrackingConst
  ring

/-- **Nonzero deadzone residual inside $|x_c| < \delta$**: whenever $0 < \delta$, $|x_c| < \delta$,
and $F_i \neq 0$, the piecewise target coupling `\eqref{eq:ai}` leaves a strictly nonzero forcing
residual $F_i - a_i^* x_c = (1 - |x_c| / \delta) F_i \neq 0$. -/
theorem coevIdeal_deadzone_nonzero_residual {δ x_c F_i : ℝ}
    (hδ : 0 < δ) (hxc : |x_c| < δ) (hF : F_i ≠ 0) :
    F_i - coevTargetCoupling δ x_c F_i * x_c = (1 - |x_c| / δ) * F_i ∧
    F_i - coevTargetCoupling δ x_c F_i * x_c ≠ 0 := by
  have hres := (mul_coevTargetCoupling_of_abs_lt (F_i := F_i) hδ hxc).2
  refine ⟨hres, ?_⟩
  rw [hres]
  have hdiv : |x_c| / δ < 1 := (div_lt_one hδ).mpr hxc
  exact mul_ne_zero (by linarith) hF

/-! ## Sigmoid Instantiations, `IsBigO` Corollaries, and Non-Vacuity Witnesses -/

/-- Concrete specialization of `prop_u_ideal_locallyOddSigmoid_limsup_isBigO` for $S = \tanh$
($S_{\max} = 1$, $L = 1$). -/
theorem prop_u_ideal_tanh_limsup_isBigO {N : ℕ}
    {α_r α_p β_r β_p ε R₀ t₀ : ℝ}
    (hR : 0 ≤ R₀) (hε : 0 < ε)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ)
    (K : ℝ → Fin N → ℝ) (u x y X Y : ℝ → ℝ → Fin N → ℝ)
    (hK : ∀ᶠ k in atTop, ∀ i : Fin N, k ≤ K k i)
    (hsol : ∀ᶠ k in atTop,
      IsIdealClosedLoopSolution Real.tanh α_r α_p β_r β_p ε A_p A_r (K k)
        (u k) (x k) (y k) (X k) (Y k) (Ici t₀))
    (hinit : ∀ᶠ k in atTop,
      ∀ j : Fin N, |x k t₀ j| ≤ R₀ ∧ |y k t₀ j| ≤ R₀ ∧ |X k t₀ j| ≤ R₀ ∧ |Y k t₀ j| ≤ R₀) :
    (fun k : ℝ => Filter.limsup (fun t => ‖errorCoord (X k t) (x k t)‖) atTop)
      =O[atTop] (fun k : ℝ => 1 / k) :=
  prop_u_ideal_locallyOddSigmoid_limsup_isBigO isLocallyOddSigmoid_tanh
    (fun v => (abs_tanh_lt_one v).le) zero_le_one hR hε A_p A_r K u x y X Y hK hsol hinit

/-- Non-degenerate $N = 2$ intended-domain witness for `prop_u_ideal_limsup_le` via
`exists_isIdealClosedLoopSolution` with $S = \tanh$, distinct topologies $A_p \neq A_r$, distinct
parameters, and nonzero initial states. -/
theorem prop_u_ideal_closedLoop_nonvacuous :
    let A_p : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A_r : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
    let α_r : ℝ := 2
    let α_p : ℝ := 1
    let β_r : ℝ := 1 / 2
    let β_p : ℝ := 1 / 3
    let ε : ℝ := 1 / 100
    let k : Fin 2 → ℝ := fun _ => 10
    ∃ u x y X Y : ℝ → Fin 2 → ℝ,
      A_p ≠ A_r ∧
      X 0 ≠ 0 ∧ x 0 ≠ 0 ∧ u 0 ≠ 0 ∧ X 0 ≠ x 0 ∧
      IsIdealClosedLoopSolution Real.tanh α_r α_p β_r β_p ε A_p A_r k u x y X Y Set.univ ∧
      (0 ≤ Filter.limsup (fun t => |errorCoord (X t) (x t) 0|) atTop ∧
       Filter.limsup (fun t => |errorCoord (X t) (x t) 0|) atTop ≤
         idealTrackingConst 1 α_r α_p β_r β_p ε 1 (1 / 4) A_p A_r 0 / k 0) := by
  intro A_p A_r α_r α_p β_r β_p ε k
  let X₀ : Fin 2 → ℝ := fun _ => 1 / 4
  let Y₀ : Fin 2 → ℝ := fun _ => 1 / 4
  let x₀ : Fin 2 → ℝ := fun _ => 1 / 8
  let y₀ : Fin 2 → ℝ := fun _ => 1 / 8
  let u₀ : Fin 2 → ℝ := fun _ => 1 / 2
  obtain ⟨u, x, y, X, Y, hX0, hY0, hx0, hy0, hu0, hsol⟩ :=
    exists_isIdealClosedLoopSolution
      (fun a b => by simpa only [one_mul] using abs_tanh_sub_tanh_le a b)
      zero_le_one α_r α_p β_r β_p ε 0 A_p A_r k X₀ Y₀ x₀ y₀ u₀
  have hA_ne : A_p ≠ A_r := by
    intro h
    have h01 : A_p 0 1 = A_r 0 1 := congrFun (congrFun h 0) 1
    simp [A_p, A_r] at h01
  have hX_ne : X 0 ≠ 0 := fun h => by
    have h0 := congrFun h 0
    rw [hX0] at h0
    norm_num [X₀] at h0
  have hx_ne : x 0 ≠ 0 := fun h => by
    have h0 := congrFun h 0
    rw [hx0] at h0
    norm_num [x₀] at h0
  have hu_ne : u 0 ≠ 0 := fun h => by
    have h0 := congrFun h 0
    rw [hu0] at h0
    norm_num [u₀] at h0
  have hXx_ne : X 0 ≠ x 0 := fun h => by
    have h0 := congrFun h 0
    rw [hX0, hx0] at h0
    norm_num [X₀, x₀] at h0
  have hsol_ici :
      IsIdealClosedLoopSolution Real.tanh α_r α_p β_r β_p ε A_p A_r k u x y X Y (Ici 0) :=
    ⟨fun t _ => hsol.1 t (Set.mem_univ t), fun t _ => hsol.2 t (Set.mem_univ t)⟩
  have hinit : ∀ j : Fin 2,
      |x 0 j| ≤ (1 / 4 : ℝ) ∧ |y 0 j| ≤ (1 / 4 : ℝ) ∧
      |X 0 j| ≤ (1 / 4 : ℝ) ∧ |Y 0 j| ≤ (1 / 4 : ℝ) := by
    rw [hx0, hy0, hX0, hY0]
    intro j
    refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [x₀, y₀, X₀, Y₀]
  have hlim := prop_u_ideal_limsup_le
    (fun a b => by simpa only [one_mul] using abs_tanh_sub_tanh_le a b)
    zero_le_one (fun v => (abs_tanh_lt_one v).le) zero_le_one
    (by norm_num) (by norm_num [ε]) A_p A_r k 0 (by norm_num [k]) u x y X Y hsol_ici hinit
  exact ⟨u, x, y, X, Y, hA_ne, hX_ne, hx_ne, hu_ne, hXx_ne, hsol, hlim⟩

/-- **Active-regime `IsBigO` bound for the co-evolutionary ideal law**
`\eqref{eq:ideal_implementation}`–`\eqref{eq:ai}`: as $\tau_c \to \infty$ with $T(\tau) \ge \tau$
and $|x_c(\tau, s)| \ge \delta > 0$ on $[t_0, \infty)$,
$\limsup_{t \to \infty} |e_{X_i}(\tau, t)| = O(1 / \tau)$. -/
theorem coevIdeal_active_limsup_isBigO {N : ℕ}
    {S : ℝ → ℝ} {L S_max α_r α_p α_c β_r β_p δ ε R₀ t₀ : ℝ}
    (hS_lip : ∀ u v : ℝ, |S u - S v| ≤ L * |u - v|) (hL : 0 ≤ L)
    (hS_bd : ∀ u : ℝ, |S u| ≤ S_max) (hS_nn : 0 ≤ S_max) (hR : 0 ≤ R₀)
    (hδ : 0 < δ) (hε : 0 < ε)
    (A_p A_r : Matrix (Fin N) (Fin N) ℝ) (i : Fin N)
    (T : ℝ → ℝ) (x y : ℝ → ℝ → Fin N → ℝ) (x_c y_c : ℝ → ℝ → ℝ) (a X Y : ℝ → ℝ → Fin N → ℝ)
    (hT : ∀ᶠ τ in atTop, τ ≤ T τ)
    (hsol : ∀ᶠ τ in atTop,
      IsCoevClosedLoopSolution S α_r α_p α_c β_r β_p ε (T τ) A_p A_r
        (fun j a_j xc _ xv _ eXv _ =>
          coevIdealLaw
            (coevTargetCoupling δ xc (forcingTerm α_r α_p β_r β_p A_p A_r xv eXv j)) a_j)
        (x τ) (y τ) (x_c τ) (y_c τ) (a τ) (X τ) (Y τ) (Ici t₀))
    (hxc₀ : ∀ᶠ τ in atTop, |x_c τ t₀| ≤ R₀)
    (hyc₀ : ∀ᶠ τ in atTop, |y_c τ t₀| ≤ R₀)
    (hinit : ∀ᶠ τ in atTop,
      ∀ j : Fin N, |x τ t₀ j| ≤ R₀ ∧ |y τ t₀ j| ≤ R₀ ∧ |X τ t₀ j| ≤ R₀ ∧ |Y τ t₀ j| ≤ R₀)
    (hxc_active : ∀ᶠ τ in atTop, ∀ s ∈ Ici t₀, δ ≤ |x_c τ s|) :
    (fun τ : ℝ => Filter.limsup (fun t => |errorCoord (X τ t) (x τ t) i|) atTop)
      =O[atTop] (fun τ : ℝ => 1 / τ) := by
  set C := coevTrackingConst L α_r α_p β_r β_p δ ε S_max R₀ A_p A_r i
  have hC_nn : 0 ≤ C := coevTrackingConst_nonneg hL hS_nn α_r α_p β_r β_p δ ε R₀ A_p A_r i
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hT, hsol, hxc₀, hyc₀, hinit, hxc_active] with
    τ hτ_pos hTτ hsol_τ hxc₀_τ hyc₀_τ hinit_τ hact_τ
  have hT_pos : 0 < T τ := lt_of_lt_of_le hτ_pos hTτ
  have hlim := coevIdeal_active_limsup_le hS_lip hL hS_bd hS_nn hR hδ hε hT_pos A_p A_r
    (x τ) (y τ) (x_c τ) (y_c τ) (a τ) (X τ) (Y τ) hsol_τ hxc₀_τ hyc₀_τ hinit_τ hact_τ i
  rw [Real.norm_eq_abs, abs_of_nonneg hlim.1, Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr hτ_pos)]
  calc Filter.limsup (fun t => |errorCoord (X τ t) (x τ t) i|) atTop
    _ ≤ C / T τ := hlim.2
    _ ≤ C / τ := div_le_div_of_nonneg_left hC_nn hτ_pos hTτ
    _ = C * (1 / τ) := by ring

/-- Concrete $N = 2$ active-regime non-vacuity witness for `coevIdeal_active_limsup_le` with
$S = \tanh$, distinct topologies $A_p \neq A_r$, $\alpha_c > 1$, $\alpha_r > 0$, $\alpha_p > 0$,
strictly active controller $x_c \equiv 1/4 \ge \delta$, strictly positive forcing
$F_{\mathrm{val}}$, and coupling $a_i \equiv 4 F_{\mathrm{val}}$. -/
theorem coevIdeal_active_nonvacuous :
    let A_p : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A_r : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
    let α_c : ℝ := 4 * Real.artanh (1 / 2 : ℝ)
    let α_r : ℝ := 4 * Real.artanh (1 / 2 : ℝ) - 1
    let α_p : ℝ := 1 / 5
    let β_r : ℝ := 1 / 2
    let β_p : ℝ := 1 / 3
    let δ : ℝ := 1 / 1000
    let ε : ℝ := 1 / 100
    let τ_c : ℝ := 100
    let x : ℝ → Fin 2 → ℝ := fun _ _ => 1 / 4
    let y : ℝ → Fin 2 → ℝ := fun _ _ => 1 / 4
    let x_c : ℝ → ℝ := fun _ => 1 / 4
    let y_c : ℝ → ℝ := fun _ => 1 / 4
    let X : ℝ → Fin 2 → ℝ := fun _ _ => 1 / 4
    let Y : ℝ → Fin 2 → ℝ := fun _ _ => 1 / 4
    let F_val : ℝ := Real.artanh (1 / 2 : ℝ) - (α_p + β_p) / 4
    let a : ℝ → Fin 2 → ℝ := fun _ _ => 4 * F_val
    A_p ≠ A_r ∧
    1 < α_c ∧ 0 < α_r ∧ 0 < α_p ∧
    0 < F_val ∧ 0 < 4 * F_val ∧
    (∀ s : ℝ, δ ≤ |x_c s|) ∧
    IsCoevClosedLoopSolution Real.tanh α_r α_p α_c β_r β_p ε τ_c A_p A_r
      (fun j a_j xc _ xv _ eXv _ =>
        coevIdealLaw
          (coevTargetCoupling δ xc (forcingTerm α_r α_p β_r β_p A_p A_r xv eXv j)) a_j)
      x y x_c y_c a X Y Set.univ ∧
    (0 ≤ Filter.limsup (fun t => |errorCoord (X t) (x t) 0|) atTop ∧
     Filter.limsup (fun t => |errorCoord (X t) (x t) 0|) atTop ≤
       coevTrackingConst 1 α_r α_p β_r β_p δ ε 1 (1 / 4) A_p A_r 0 / τ_c) := by
  intro A_p A_r α_c α_r α_p β_r β_p δ ε τ_c x y x_c y_c X Y F_val a
  have hA_ne : A_p ≠ A_r := by
    intro h
    have h01 : A_p 0 1 = A_r 0 1 := congrFun (congrFun h 0) 1
    simp [A_p, A_r] at h01
  have hmem_half : (1 / 2 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hexp_q : Real.exp (1 / 4 : ℝ) < 4 / 3 := by
    have h := Real.exp_bound_div_one_sub_of_interval' (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
    linarith
  have hinv_q : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
    rw [← Real.exp_add]
    norm_num
  have htanh_q : Real.tanh (1 / 4 : ℝ) < (1 / 2 : ℝ) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : 0 < Real.exp (-(1 / 4 : ℝ)) := Real.exp_pos _
    have h3 : (1 : ℝ) < (4 / 3 : ℝ) * Real.exp (-(1 / 4 : ℝ)) := by
      calc (1 : ℝ)
        _ = Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) := hinv_q.symm
        _ < (4 / 3 : ℝ) * Real.exp (-(1 / 4 : ℝ)) := mul_lt_mul_of_pos_right hexp_q hpos
    have hden : 0 < (Real.exp (1 / 4 : ℝ) + Real.exp (-(1 / 4 : ℝ))) / 2 := by positivity
    rw [div_lt_iff₀ hden]
    linarith
  have hartanh_gt : (1 / 4 : ℝ) < Real.artanh (1 / 2 : ℝ) := by
    have hcmp : Real.tanh (1 / 4 : ℝ) < Real.tanh (Real.artanh (1 / 2 : ℝ)) := by
      rw [Real.tanh_artanh hmem_half]
      exact htanh_q
    exact Real.tanh_strictMono.lt_iff_lt.mp hcmp
  have hαc_gt : 1 < α_c := by dsimp [α_c]; linarith
  have hαr_pos : 0 < α_r := by dsimp [α_r]; linarith
  have hαp_pos : 0 < α_p := by norm_num [α_p]
  have hF_pos : 0 < F_val := by dsimp [F_val, α_p, β_p]; linarith
  have ha_pos : 0 < 4 * F_val := by linarith
  have hact : ∀ s : ℝ, δ ≤ |x_c s| := fun _ => by norm_num [δ, x_c]
  have hsum_Ar : ∀ t : ℝ, ∀ i : Fin 2, ∑ j : Fin 2, A_r i j * X t j = 1 / 2 := by
    intro _ i
    fin_cases i <;> simp [A_r, X, Fin.sum_univ_two] <;> norm_num
  have hsum_Ap : ∀ t : ℝ, ∀ i : Fin 2, ∑ j : Fin 2, A_p i j * x t j = 1 / 4 := by
    intro _ i
    fin_cases i <;> simp [A_p, x, Matrix.one_apply]
  have hF_eq : ∀ t : ℝ, ∀ i : Fin 2,
      forcingTerm α_r α_p β_r β_p A_p A_r (x t) (errorCoord (X t) (x t)) i = F_val := by
    intro t i
    rw [← staticFastInput_ref_sub_plant_eq_forcingTerm]
    have h1 : staticFastInput α_r β_r A_r (X t) i = Real.artanh (1 / 2 : ℝ) := by
      rw [staticFastInput_def, hsum_Ar t i]
      dsimp [X, α_r, β_r]
      ring
    have h2 : staticFastInput α_p β_p A_p (x t) i = (α_p + β_p) / 4 := by
      rw [staticFastInput_def, hsum_Ap t i]
      dsimp [x]
      ring
    rw [h1, h2]
  have hsol :
      IsCoevClosedLoopSolution Real.tanh α_r α_p α_c β_r β_p ε τ_c A_p A_r
        (fun j a_j xc _ xv _ eXv _ =>
          coevIdealLaw
            (coevTargetCoupling δ xc (forcingTerm α_r α_p β_r β_p A_p A_r xv eXv j)) a_j)
        x y x_c y_c a X Y Set.univ := by
    intro t _
    refine ⟨?_, ?_, fun i => ?_⟩
    · have h0 : coevControllerFastRHS Real.tanh α_c (x_c t) (y_c t) = 0 := by
        rw [coevControllerFastRHS_def]
        have harg : α_c * (1 / 4 : ℝ) = Real.artanh (1 / 2 : ℝ) := by
          dsimp [α_c]
          ring
        dsimp [x_c, y_c]
        rw [harg, Real.tanh_artanh hmem_half]
        norm_num
      rw [h0]
      exact hasDerivAt_const t (1 / 4 : ℝ)
    · have h0 : coevControllerSlowRHS ε (x_c t) (y_c t) = 0 := by
        simp [coevControllerSlowRHS_def, x_c, y_c]
      rw [h0]
      exact hasDerivAt_const t (1 / 4 : ℝ)
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have h0 : staticFastRHS Real.tanh α_r β_r A_r (X t) (Y t) i = 0 := by
          rw [staticFastRHS_def, staticFastInput_def, hsum_Ar t i]
          have harg : α_r * X t i + β_r * (1 / 2 : ℝ) = Real.artanh (1 / 2 : ℝ) := by
            dsimp [X, α_r, β_r]
            ring
          rw [harg, Real.tanh_artanh hmem_half]
          dsimp [X, Y]
          norm_num
        rw [h0]
        exact hasDerivAt_const t (1 / 4 : ℝ)
      · have h0 : staticSlowRHS ε (X t) (Y t) i = 0 := by simp [staticSlowRHS_def, X, Y]
        rw [h0]
        exact hasDerivAt_const t (1 / 4 : ℝ)
      · have h0 : coevPlantFastRHS Real.tanh α_p β_p A_p (x t) (y t) (a t) (x_c t) i = 0 := by
          rw [coevPlantFastRHS_def, coevPlantInput_def, staticFastInput_def, hsum_Ap t i]
          have harg : α_p * x t i + β_p * (1 / 4 : ℝ) + a t i * x_c t =
              Real.artanh (1 / 2 : ℝ) := by
            dsimp [x, a, F_val, x_c]
            ring
          rw [harg, Real.tanh_artanh hmem_half]
          dsimp [x, y]
          norm_num
        rw [h0]
        exact hasDerivAt_const t (1 / 4 : ℝ)
      · have h0 : staticSlowRHS ε (x t) (y t) i = 0 := by simp [staticSlowRHS_def, x, y]
        rw [h0]
        exact hasDerivAt_const t (1 / 4 : ℝ)
      · have h0 :
            τ_c * coevIdealLaw
              (coevTargetCoupling δ (x_c t)
                (forcingTerm α_r α_p β_r β_p A_p A_r (x t) (errorCoord (X t) (x t)) i))
              (a t i) = 0 := by
          rw [hF_eq t i, coevTargetCoupling_of_le_abs (hact t), coevIdealLaw_def]
          dsimp [a, x_c]
          ring
        rw [h0]
        exact hasDerivAt_const t (4 * F_val)
  have hlim := coevIdeal_active_limsup_le (R₀ := (1 / 4 : ℝ)) (t₀ := (0 : ℝ))
    (fun u v => by simpa only [one_mul] using abs_tanh_sub_tanh_le u v)
    zero_le_one (fun v => (abs_tanh_lt_one v).le) zero_le_one
    (by norm_num) (by norm_num [δ]) (by norm_num [ε]) (by norm_num [τ_c])
    A_p A_r x y x_c y_c a X Y
    (fun t _ => hsol t (Set.mem_univ t))
    (by norm_num [x_c]) (by norm_num [y_c])
    (fun _ => by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [x, y, X, Y])
    (fun s _ => hact s) 0
  exact ⟨hA_ne, hαc_gt, hαr_pos, hαp_pos, hF_pos, ha_pos, hact, hsol, hlim⟩

end Papers.arxiv_2410_19857

