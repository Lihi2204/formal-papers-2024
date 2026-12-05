module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasra Hejazi, Modjtaba Shokrian Zini, Juan
   Miguel Arrazola, "Better bounds for low-energy product formulas", arXiv:2402.10362,
   https://arxiv.org/abs/2402.10362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10362.LeakageBound

/-!
# Multi-Step Error, Retained-Component Bound, and Projected Commutator Expansion

This module formalizes Section II Eqs. (4), (7) and Supplemental Material Section V
(Eqs. (26)–(38)) of arXiv:2402.10362:

1. **Multi-step low-energy error accumulation** (Section I & Section II):
   `\|(\mathcal{W}(s)^r - e^{-iHrs}) \Pi_{\le \Delta}\| \le r \varepsilon_\Delta(s)`.
2. **Decomposition into retained and leakage parts** (Main Eq. (4), SM Eq. (27)):
   for `\Delta \le \Delta'`,
   `\varepsilon_\Delta(s)` is at most
   `\varepsilon_<(s) + \|\Pi_{>\Delta'} \mathcal{W}(s) \Pi_{\le \Delta}\|`.
3. **Retained-component integral bound** (SM Eqs. (33)–(37)):
   `\varepsilon_<(s)` is bounded by `\int_0^s \|\mathcal{E}(\sigma)\|_{\le \Delta'}\,d\sigma`
   plus `\xi_1(s) e^{-\lambda(\Delta' - \Delta - 2 R^{\mathcal{W}}(s))}`.
4. **General low-energy projected nested-commutator bound** (Main Eq. (7), SM Eq. (38)):
   valid for arbitrary (not necessarily positive-semidefinite) local Hamiltonians, expressing
   `\varepsilon_\Delta(s)` in terms of projected nested commutators
   `\|\Pi_{\le \Delta'} [H_{m_n}, \dots, [H_{m_1}, H_m]\dots] \Pi_{\le \Delta'}\|` up to any
   truncation order `n_0 \ge p`, plus explicit tail and exponential leakage terms.

## Main results

- `multiStep_lowEnergyError_le`: `r`-step low-energy error bound `r \varepsilon_\Delta(s)`.
- `lowEnergyError_le_retained_add_leakage`: Main Eq. (4) / SM Eq. (27).
- `retainedError_le_projected_add_leakage`: SM Eqs. (34)–(37).
- `lowEnergyError_le_projected_integral_add_leakage`: combined projected-error + leakage bound.
- `lowEnergyError_le_projected_sum_add_tail`: general finite-order projected commutator bound.
- `lowEnergyError_le_leading_projected_commutators`: Main Eq. (7) / SM Eq. (38).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_10362

open scoped Nat
open intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Multi-Step Accumulation and Retained/Leakage Splitting -/

section MultiStepAndSplit

/-- Multi-step low-energy error bound (Section I & Section II):
repeating a single step `r` times accumulates error at most linearly in `r`,
`\|(\mathcal{W}(s)^r - e^{-iH(rs)}) \Pi_{\le \Delta}\| \le r \varepsilon_\Delta(s)`. -/
theorem multiStep_lowEnergyError_le (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (Δ s : ℝ) (r : ℕ) :
    ‖(W.eval H s ^ r - H.timeEvolution ((r : ℝ) * s)) * lowEnergyProj H.totalOp Δ‖ ≤
      (r : ℝ) * W.lowEnergyError H Δ s := by
  induction r with
  | zero =>
    simp [LocalHamiltonian.timeEvolution_eq]
  | succ r ih =>
    have htime : H.timeEvolution (((r + 1 : ℕ) : ℝ) * s) =
        H.timeEvolution s * H.timeEvolution ((r : ℝ) * s) := by
      rw [← H.timeEvolution_add]
      congr 1
      push_cast
      ring
    have htele :
        (W.eval H s ^ (r + 1) - H.timeEvolution (((r + 1 : ℕ) : ℝ) * s)) *
          lowEnergyProj H.totalOp Δ =
        W.eval H s * ((W.eval H s ^ r - H.timeEvolution ((r : ℝ) * s)) *
          lowEnergyProj H.totalOp Δ) +
        ((W.eval H s - H.timeEvolution s) * lowEnergyProj H.totalOp Δ) *
          H.timeEvolution ((r : ℝ) * s) := by
      have hcomm : Commute (H.timeEvolution ((r : ℝ) * s)) (lowEnergyProj H.totalOp Δ) := by
        rw [LocalHamiltonian.timeEvolution_eq]
        exact commute_exp_lowEnergyProj H.isSelfAdjoint_totalOp _ Δ
      rw [pow_succ', htime, mul_assoc ((W.eval H s - H.timeEvolution s)), ← hcomm.eq]
      noncomm_ring
    rw [htele]
    calc ‖W.eval H s * ((W.eval H s ^ r - H.timeEvolution ((r : ℝ) * s)) *
              lowEnergyProj H.totalOp Δ) +
            ((W.eval H s - H.timeEvolution s) * lowEnergyProj H.totalOp Δ) *
              H.timeEvolution ((r : ℝ) * s)‖
        ≤ ‖W.eval H s * ((W.eval H s ^ r - H.timeEvolution ((r : ℝ) * s)) *
              lowEnergyProj H.totalOp Δ)‖ +
          ‖((W.eval H s - H.timeEvolution s) * lowEnergyProj H.totalOp Δ) *
              H.timeEvolution ((r : ℝ) * s)‖ := norm_add_le _ _
      _ = ‖(W.eval H s ^ r - H.timeEvolution ((r : ℝ) * s)) * lowEnergyProj H.totalOp Δ‖ +
          ‖(W.eval H s - H.timeEvolution s) * lowEnergyProj H.totalOp Δ‖ := by
            rw [norm_unitary_mul (W.eval_mem_unitary H s),
              norm_mul_unitary (H.timeEvolution_mem_unitary ((r : ℝ) * s))]
      _ ≤ (r : ℝ) * W.lowEnergyError H Δ s + W.lowEnergyError H Δ s := by
            rw [← W.lowEnergyError_eq H Δ s]
            exact add_le_add ih le_rfl
      _ = ((r + 1 : ℕ) : ℝ) * W.lowEnergyError H Δ s := by
            push_cast
            ring

/-- Splitting the low-energy error into retained and leakage parts (Section II Eq. (4),
Supplemental Material Eq. (27)): for `\Delta \le \Delta'`,
`\varepsilon_\Delta(s) \le \varepsilon_<(s) + \|\Pi_{>\Delta'} \mathcal{W}(s) \Pi_{\le \Delta}\|`.
-/
theorem lowEnergyError_le_retained_add_leakage (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    {Δ Δ' : ℝ} (hΔ : Δ ≤ Δ') (s : ℝ) :
    W.lowEnergyError H Δ s ≤ W.retainedError H Δ Δ' s + W.leakageError H Δ Δ' s := by
  rw [W.lowEnergyError_eq, W.retainedError_eq, W.leakageError_eq]
  have hres := lowEnergyProj_add_highEnergyProj H.isSelfAdjoint_totalOp Δ'
  have hcomm : Commute (highEnergyProj H.totalOp Δ') (H.timeEvolution s) := by
    rw [LocalHamiltonian.timeEvolution_eq]
    exact (commute_exp_highEnergyProj H.isSelfAdjoint_totalOp _ Δ').symm
  have hzero : highEnergyProj H.totalOp Δ' * H.timeEvolution s * lowEnergyProj H.totalOp Δ = 0 := by
    rw [hcomm.eq, mul_assoc, highEnergyProj_mul_lowEnergyProj_of_le H.isSelfAdjoint_totalOp hΔ,
      mul_zero]
  have hsplit : (W.eval H s - H.timeEvolution s) * lowEnergyProj H.totalOp Δ =
      lowEnergyProj H.totalOp Δ' * (W.eval H s - H.timeEvolution s) * lowEnergyProj H.totalOp Δ +
      highEnergyProj H.totalOp Δ' * W.eval H s * lowEnergyProj H.totalOp Δ := by
    calc (W.eval H s - H.timeEvolution s) * lowEnergyProj H.totalOp Δ
        = 1 * (W.eval H s - H.timeEvolution s) * lowEnergyProj H.totalOp Δ := by simp
      _ = (lowEnergyProj H.totalOp Δ' + highEnergyProj H.totalOp Δ') *
            (W.eval H s - H.timeEvolution s) * lowEnergyProj H.totalOp Δ := by rw [hres]
      _ = lowEnergyProj H.totalOp Δ' * (W.eval H s - H.timeEvolution s) *
            lowEnergyProj H.totalOp Δ +
          (highEnergyProj H.totalOp Δ' * W.eval H s * lowEnergyProj H.totalOp Δ -
            highEnergyProj H.totalOp Δ' * H.timeEvolution s * lowEnergyProj H.totalOp Δ) := by
            noncomm_ring
      _ = _ := by rw [hzero, sub_zero]
  rw [hsplit]
  exact norm_add_le _ _

end MultiStepAndSplit

/-! ### Retained Component Integral Bound (SM Eqs. (33)–(37)) -/

section RetainedIntegralBound

/-- The convergence condition `s * leakageConvRate H W < 1` implies the unprojected step
condition `s * A * k * d * J < 1`. -/
theorem step_lt_one_of_convRate_lt_one (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    {s : ℝ} (hs0 : 0 ≤ s) (hconv : s * leakageConvRate H W < 1) :
    s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J < 1 := by
  have h1 : 1 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hle : s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J ≤ s * leakageConvRate H W := by
    rw [leakageConvRate_eq]
    have hM : (0 : ℝ) ≤ (H.M : ℝ) := Nat.cast_nonneg _
    have hA : 0 ≤ W.weightNorm := W.weightNorm_nonneg
    have hJ : 0 ≤ H.J := H.J_pos.le
    have hk : (0 : ℝ) ≤ (H.k : ℝ) := Nat.cast_nonneg _
    have hd : (0 : ℝ) ≤ (H.d : ℝ) := Nat.cast_nonneg _
    have hMA : W.weightNorm ≤ (H.M : ℝ) + W.weightNorm := by linarith
    have heA : W.weightNorm ≤ Real.exp 1 * ((H.M : ℝ) + W.weightNorm) :=
      hMA.trans (le_mul_of_one_le_left (by linarith) h1)
    calc s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J
        = (s * H.J * (H.k : ℝ) * (H.d : ℝ)) * W.weightNorm := by ring
      _ ≤ (s * H.J * (H.k : ℝ) * (H.d : ℝ)) * (Real.exp 1 * ((H.M : ℝ) + W.weightNorm)) :=
          mul_le_mul_of_nonneg_left heA (by positivity)
      _ = s * (H.J * (H.k : ℝ) * (H.d : ℝ) * Real.exp 1 * ((H.M : ℝ) + W.weightNorm)) := by ring
  exact hle.trans_lt hconv

/-- Order-`n` unprojected error integral prefactor
`\frac{L A J (A k d J)^n s^{n+1}}{(n+1)(1 - s A k d J)}` (equal to `\xi_1(s)` at `n = p`,
Supplemental Material Eq. (36)). -/
def errorIntegralBound (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (n : ℕ) (s : ℝ) : ℝ :=
  (H.L : ℝ) * W.weightNorm * H.J *
    (W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J) ^ n * s ^ (n + 1) /
    (((n + 1 : ℕ) : ℝ) * (1 - s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J))

/-- Explicit formula for `errorIntegralBound`. -/
theorem errorIntegralBound_eq (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (n : ℕ) (s : ℝ) :
    errorIntegralBound H W n s =
      (H.L : ℝ) * W.weightNorm * H.J *
        (W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J) ^ n * s ^ (n + 1) /
        (((n + 1 : ℕ) : ℝ) * (1 - s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J)) := by rfl

/-- Nonnegativity of `errorIntegralBound` when `0 ≤ s` and `s A k d J < 1`. -/
theorem errorIntegralBound_nonneg (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (n : ℕ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J < 1) :
    0 ≤ errorIntegralBound H W n s := by
  rw [errorIntegralBound_eq]
  have hA := W.weightNorm_nonneg
  have hJ := H.J_pos.le
  have hden : 0 < 1 - s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J := by linarith
  positivity

/-- Integral bound on the norm of `\mathcal{E}(\sigma)` over `[0, s]`. -/
theorem integral_norm_errorOp_le (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    {p : ℕ} (hp : W.IsOrder H p) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J < 1) :
    ∫ σ in (0 : ℝ)..s, ‖W.errorOp H σ‖ ≤ errorIntegralBound H W p s := by
  set α : ℝ := W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J
  set C : ℝ := (H.L : ℝ) * W.weightNorm * H.J * α ^ p / (1 - s * α)
  have hα0 : 0 ≤ α := by
    have hA := W.weightNorm_nonneg
    have hJ := H.J_pos.le
    positivity
  have hden : 0 < 1 - s * α := by
    have : s * α = s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J := by simp only [α]; ring
    linarith
  have hle : ∀ σ ∈ Set.Icc (0 : ℝ) s, ‖W.errorOp H σ‖ ≤ C * σ ^ p := by
    intro σ hσ
    have hσ0 : 0 ≤ σ := hσ.1
    have hσs : σ ≤ s := hσ.2
    have hσ1 : |σ| * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J < 1 := by
      rw [abs_of_nonneg hσ0]
      have : σ * α ≤ s * α := mul_le_mul_of_nonneg_right hσs hα0
      have h1 : σ * α = σ * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J := by simp only [α]; ring
      have h2 : s * α = s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J := by simp only [α]; ring
      linarith
    have hbound := norm_errorOp_le_of_isOrder H W hp hσ1
    rw [abs_of_nonneg hσ0] at hbound
    have hσ_den : 1 - s * α ≤ 1 - σ * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J := by
      have : σ * α ≤ s * α := mul_le_mul_of_nonneg_right hσs hα0
      have h1 : σ * α = σ * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J := by simp only [α]; ring
      linarith
    have hnum_eq :
        (H.L : ℝ) * W.weightNorm * H.J *
          (σ * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J) ^ p =
        (H.L : ℝ) * W.weightNorm * H.J * α ^ p * σ ^ p := by
      simp only [α]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
      ring
    refine hbound.trans ?_
    rw [hnum_eq]
    have hnum_nn : 0 ≤ (H.L : ℝ) * W.weightNorm * H.J * α ^ p * σ ^ p := by
      have hA := W.weightNorm_nonneg
      have hJ := H.J_pos.le
      positivity
    calc (H.L : ℝ) * W.weightNorm * H.J * α ^ p * σ ^ p /
            (1 - σ * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J)
        ≤ (H.L : ℝ) * W.weightNorm * H.J * α ^ p * σ ^ p / (1 - s * α) :=
          div_le_div_of_nonneg_left hnum_nn hden hσ_den
      _ = C * σ ^ p := by simp only [C]; ring
  calc ∫ σ in (0 : ℝ)..s, ‖W.errorOp H σ‖
      ≤ ∫ σ in (0 : ℝ)..s, C * σ ^ p :=
        intervalIntegral.integral_mono_on hs0
          ((continuous_errorOp H W).norm.intervalIntegrable 0 s)
          ((continuous_const.mul (continuous_pow p)).intervalIntegrable 0 s) hle
    _ = C * (s ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) := by
        rw [intervalIntegral.integral_const_mul, integral_pow]
        simp
    _ = errorIntegralBound H W p s := by
        rw [errorIntegralBound_eq]
        have hs_eq : s * α = s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J := by
          simp only [α]
          ring
        have hp1 : ((p + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
        have hden' : 1 - s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J ≠ 0 := by linarith
        simp only [C, hs_eq]
        rw [show α = W.weightNorm * H.J * (H.k : ℝ) * (H.d : ℝ) by simp only [α]; ring]
        field_simp [hp1, hden']

/-- Continuous linear map sandwiching an operator between `\Pi_{\le \Delta'}` and
`\Pi_{\le \Delta}`. -/
private def projSandwichCLM (H : LocalHamiltonian E V) (Δ' Δ : ℝ) :
    (E →L[ℂ] E) →L[ℝ] (E →L[ℂ] E) :=
  (((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)).flip (lowEnergyProj H.totalOp Δ)).comp
    ((ContinuousLinearMap.mul ℂ (E →L[ℂ] E)) (lowEnergyProj H.totalOp Δ'))).restrictScalars ℝ

private theorem projSandwichCLM_apply (H : LocalHamiltonian E V) (Δ' Δ : ℝ) (A : E →L[ℂ] E) :
    projSandwichCLM H Δ' Δ A = lowEnergyProj H.totalOp Δ' * A * lowEnergyProj H.totalOp Δ := rfl

/-- Retained-component two-term integral bound (Supplemental Material Eqs. (34)–(37)):
`\varepsilon_<(s)` is bounded by `\int_0^s \|\mathcal{E}(\sigma)\|_{\le \Delta'}\,d\sigma` plus
the leakage integral `\int_0^s \|\mathcal{E}(\sigma)\| \, \mathrm{leakageError}(\sigma)\,d\sigma`.
-/
theorem retainedError_le_projected_add_leakage_integral (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) (Δ Δ' : ℝ) {s : ℝ} (hs0 : 0 ≤ s) :
    W.retainedError H Δ Δ' s ≤
      (∫ σ in (0 : ℝ)..s, restrictedNorm H.totalOp Δ' (W.errorOp H σ)) +
        ∫ σ in (0 : ℝ)..s, ‖W.errorOp H σ‖ * W.leakageError H Δ Δ' σ := by
  rw [W.retainedError_eq, eval_sub_timeEvolution_eq_integral H W s]
  let f : ℝ → E →L[ℂ] E := fun σ ↦
    (-Complex.I) • (H.timeEvolution (s - σ) * W.errorOp H σ * W.eval H σ)
  have hf_cont : Continuous f :=
    ((((continuous_timeEvolution H).comp (continuous_const.sub continuous_id)).mul
      (continuous_errorOp H W)).mul (continuous_eval H W)).const_smul (-Complex.I)
  have hcomm_int :
      lowEnergyProj H.totalOp Δ' * (∫ σ in (0 : ℝ)..s, f σ) * lowEnergyProj H.totalOp Δ =
      ∫ σ in (0 : ℝ)..s, lowEnergyProj H.totalOp Δ' * f σ * lowEnergyProj H.totalOp Δ := by
    have hint : IntervalIntegrable f MeasureTheory.volume 0 s := hf_cont.intervalIntegrable 0 s
    have h := (projSandwichCLM H Δ' Δ).intervalIntegral_comp_comm hint
    simpa [projSandwichCLM_apply] using h.symm
  rw [hcomm_int]
  have hcont_proj : Continuous fun σ ↦ restrictedNorm H.totalOp Δ' (W.errorOp H σ) := by
    have hfun : (fun σ ↦ restrictedNorm H.totalOp Δ' (W.errorOp H σ)) =
        fun σ ↦ ‖lowEnergyProj H.totalOp Δ' * W.errorOp H σ * lowEnergyProj H.totalOp Δ'‖ :=
      funext fun σ ↦ restrictedNorm_eq H.totalOp Δ' (W.errorOp H σ)
    rw [hfun]
    exact ((continuous_const.mul (continuous_errorOp H W)).mul continuous_const).norm
  have hcont_leak : Continuous fun σ ↦ ‖W.errorOp H σ‖ * W.leakageError H Δ Δ' σ := by
    have hleak_cont : Continuous fun σ ↦ W.leakageError H Δ Δ' σ := by
      have hfun : (fun σ ↦ W.leakageError H Δ Δ' σ) =
          fun σ ↦ ‖highEnergyProj H.totalOp Δ' * W.eval H σ * lowEnergyProj H.totalOp Δ‖ :=
        funext fun σ ↦ W.leakageError_eq H Δ Δ' σ
      rw [hfun]
      exact ((continuous_const.mul (continuous_eval H W)).mul continuous_const).norm
    exact (continuous_errorOp H W).norm.mul hleak_cont
  have hint_sum : IntervalIntegrable
      (fun σ ↦ restrictedNorm H.totalOp Δ' (W.errorOp H σ) +
        ‖W.errorOp H σ‖ * W.leakageError H Δ Δ' σ) MeasureTheory.volume 0 s :=
    (hcont_proj.add hcont_leak).intervalIntegrable 0 s
  have hpt : ∀ σ : ℝ,
      ‖lowEnergyProj H.totalOp Δ' * f σ * lowEnergyProj H.totalOp Δ‖ ≤
        restrictedNorm H.totalOp Δ' (W.errorOp H σ) +
          ‖W.errorOp H σ‖ * W.leakageError H Δ Δ' σ := by
    intro σ
    have hcomm_U : Commute (lowEnergyProj H.totalOp Δ') (H.timeEvolution (s - σ)) := by
      rw [LocalHamiltonian.timeEvolution_eq]
      exact (commute_exp_lowEnergyProj H.isSelfAdjoint_totalOp _ Δ').symm
    have hrew :
        lowEnergyProj H.totalOp Δ' * f σ * lowEnergyProj H.totalOp Δ =
        (-Complex.I) • (H.timeEvolution (s - σ) *
          (lowEnergyProj H.totalOp Δ' * W.errorOp H σ * W.eval H σ *
            lowEnergyProj H.totalOp Δ)) := by
      simp only [f, mul_smul_comm, smul_mul_assoc]
      congr 1
      calc lowEnergyProj H.totalOp Δ' *
              (H.timeEvolution (s - σ) * W.errorOp H σ * W.eval H σ) *
              lowEnergyProj H.totalOp Δ
          = (lowEnergyProj H.totalOp Δ' * H.timeEvolution (s - σ)) *
              W.errorOp H σ * W.eval H σ * lowEnergyProj H.totalOp Δ := by simp only [mul_assoc]
        _ = (H.timeEvolution (s - σ) * lowEnergyProj H.totalOp Δ') *
              W.errorOp H σ * W.eval H σ * lowEnergyProj H.totalOp Δ := by rw [hcomm_U.eq]
        _ = _ := by simp only [mul_assoc]
    rw [hrew, norm_smul, norm_neg, Complex.norm_I, one_mul,
      norm_unitary_mul (H.timeEvolution_mem_unitary (s - σ))]
    have hres := lowEnergyProj_add_highEnergyProj H.isSelfAdjoint_totalOp Δ'
    have hlo_idem : lowEnergyProj H.totalOp Δ' * lowEnergyProj H.totalOp Δ' =
        lowEnergyProj H.totalOp Δ' :=
      lowEnergyProj_mul_lowEnergyProj_of_le le_rfl
    have hhi_idem : highEnergyProj H.totalOp Δ' * highEnergyProj H.totalOp Δ' =
        highEnergyProj H.totalOp Δ' := by
      have h1 : highEnergyProj H.totalOp Δ' = (1 : E →L[ℂ] E) - lowEnergyProj H.totalOp Δ' := by
        rw [← hres]
        abel
      rw [h1]
      calc (1 - lowEnergyProj H.totalOp Δ') * (1 - lowEnergyProj H.totalOp Δ')
          = 1 - lowEnergyProj H.totalOp Δ' - lowEnergyProj H.totalOp Δ' +
              lowEnergyProj H.totalOp Δ' * lowEnergyProj H.totalOp Δ' := by noncomm_ring
        _ = 1 - lowEnergyProj H.totalOp Δ' := by rw [hlo_idem]; abel
    have hsplit :
        lowEnergyProj H.totalOp Δ' * W.errorOp H σ * W.eval H σ * lowEnergyProj H.totalOp Δ =
        (lowEnergyProj H.totalOp Δ' * W.errorOp H σ * lowEnergyProj H.totalOp Δ') *
          (lowEnergyProj H.totalOp Δ' * W.eval H σ * lowEnergyProj H.totalOp Δ) +
        (lowEnergyProj H.totalOp Δ' * W.errorOp H σ * highEnergyProj H.totalOp Δ') *
          (highEnergyProj H.totalOp Δ' * W.eval H σ * lowEnergyProj H.totalOp Δ) := by
      calc lowEnergyProj H.totalOp Δ' * W.errorOp H σ * W.eval H σ * lowEnergyProj H.totalOp Δ
          = lowEnergyProj H.totalOp Δ' * W.errorOp H σ * 1 * W.eval H σ *
              lowEnergyProj H.totalOp Δ := by simp
        _ = lowEnergyProj H.totalOp Δ' * W.errorOp H σ *
              (lowEnergyProj H.totalOp Δ' + highEnergyProj H.totalOp Δ') *
              W.eval H σ * lowEnergyProj H.totalOp Δ := by rw [hres]
        _ = lowEnergyProj H.totalOp Δ' * W.errorOp H σ *
              (lowEnergyProj H.totalOp Δ' * lowEnergyProj H.totalOp Δ') *
              W.eval H σ * lowEnergyProj H.totalOp Δ +
            lowEnergyProj H.totalOp Δ' * W.errorOp H σ *
              (highEnergyProj H.totalOp Δ' * highEnergyProj H.totalOp Δ') *
              W.eval H σ * lowEnergyProj H.totalOp Δ := by
              rw [hlo_idem, hhi_idem]
              noncomm_ring
        _ = _ := by simp only [mul_assoc]
    rw [hsplit]
    have hterm1 :
        ‖(lowEnergyProj H.totalOp Δ' * W.errorOp H σ * lowEnergyProj H.totalOp Δ') *
          (lowEnergyProj H.totalOp Δ' * W.eval H σ * lowEnergyProj H.totalOp Δ)‖ ≤
        restrictedNorm H.totalOp Δ' (W.errorOp H σ) := by
      rw [restrictedNorm_eq]
      have hU : ‖lowEnergyProj H.totalOp Δ' * W.eval H σ * lowEnergyProj H.totalOp Δ‖ ≤ 1 := by
        calc ‖lowEnergyProj H.totalOp Δ' * W.eval H σ * lowEnergyProj H.totalOp Δ‖
            ≤ ‖lowEnergyProj H.totalOp Δ' * W.eval H σ‖ * ‖lowEnergyProj H.totalOp Δ‖ :=
              norm_mul_le _ _
          _ = ‖lowEnergyProj H.totalOp Δ'‖ * ‖lowEnergyProj H.totalOp Δ‖ := by
              rw [norm_mul_unitary (W.eval_mem_unitary H σ)]
          _ ≤ 1 * 1 := mul_le_mul (norm_lowEnergyProj_le_one _ _)
              (norm_lowEnergyProj_le_one _ _) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      calc _ ≤ ‖lowEnergyProj H.totalOp Δ' * W.errorOp H σ * lowEnergyProj H.totalOp Δ'‖ *
              ‖lowEnergyProj H.totalOp Δ' * W.eval H σ * lowEnergyProj H.totalOp Δ‖ :=
            norm_mul_le _ _
        _ ≤ ‖lowEnergyProj H.totalOp Δ' * W.errorOp H σ * lowEnergyProj H.totalOp Δ'‖ * 1 :=
            mul_le_mul_of_nonneg_left hU (norm_nonneg _)
        _ = _ := mul_one _
    have hterm2 :
        ‖(lowEnergyProj H.totalOp Δ' * W.errorOp H σ * highEnergyProj H.totalOp Δ') *
          (highEnergyProj H.totalOp Δ' * W.eval H σ * lowEnergyProj H.totalOp Δ)‖ ≤
        ‖W.errorOp H σ‖ * W.leakageError H Δ Δ' σ := by
      rw [W.leakageError_eq]
      have hE : ‖lowEnergyProj H.totalOp Δ' * W.errorOp H σ * highEnergyProj H.totalOp Δ'‖ ≤
          ‖W.errorOp H σ‖ := by
        calc ‖lowEnergyProj H.totalOp Δ' * W.errorOp H σ * highEnergyProj H.totalOp Δ'‖
            ≤ ‖lowEnergyProj H.totalOp Δ' * W.errorOp H σ‖ * ‖highEnergyProj H.totalOp Δ'‖ :=
              norm_mul_le _ _
          _ ≤ (‖lowEnergyProj H.totalOp Δ'‖ * ‖W.errorOp H σ‖) * ‖highEnergyProj H.totalOp Δ'‖ := by
              gcongr
              exact norm_mul_le _ _
          _ ≤ (1 * ‖W.errorOp H σ‖) * 1 := by
              gcongr
              · exact norm_lowEnergyProj_le_one _ _
              · exact norm_highEnergyProj_le_one _ _
          _ = ‖W.errorOp H σ‖ := by ring
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
    exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  calc ‖∫ σ in (0 : ℝ)..s, lowEnergyProj H.totalOp Δ' * f σ * lowEnergyProj H.totalOp Δ‖
      ≤ ∫ σ in (0 : ℝ)..s,
          (restrictedNorm H.totalOp Δ' (W.errorOp H σ) +
            ‖W.errorOp H σ‖ * W.leakageError H Δ Δ' σ) :=
        intervalIntegral.norm_integral_le_of_norm_le hs0
          (MeasureTheory.ae_of_all _ fun σ _ ↦ hpt σ) hint_sum
    _ = (∫ σ in (0 : ℝ)..s, restrictedNorm H.totalOp Δ' (W.errorOp H σ)) +
          ∫ σ in (0 : ℝ)..s, ‖W.errorOp H σ‖ * W.leakageError H Δ Δ' σ :=
        intervalIntegral.integral_add (hcont_proj.intervalIntegrable 0 s)
          (hcont_leak.intervalIntegrable 0 s)

/-- Retained-component error bound (Supplemental Material Eqs. (36)–(37)):
`\varepsilon_<(s)` is bounded by `\int_0^s \|\mathcal{E}(\sigma)\|_{\le \Delta'}\,d\sigma` plus
`\xi_1(s) e^{-\lambda(\Delta' - \Delta - 2 R^{\mathcal{W}}(s))}`. -/
theorem retainedError_le_projected_add_leakage (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) {p : ℕ} (hp : W.IsOrder H p)
    {s : ℝ} (hs0 : 0 ≤ s) (hconv : s * leakageConvRate H W < 1) (Δ Δ' : ℝ) :
    W.retainedError H Δ Δ' s ≤
      (∫ σ in (0 : ℝ)..s, restrictedNorm H.totalOp Δ' (W.errorOp H σ)) +
        errorIntegralBound H W p s *
          Real.exp (-H.lambda * (Δ' - Δ - 2 * W.leakageRadius H p s)) := by
  refine (retainedError_le_projected_add_leakage_integral H W Δ Δ' hs0).trans ?_
  gcongr
  set E_exp := Real.exp (-H.lambda * (Δ' - Δ - 2 * W.leakageRadius H p s))
  have hcont_leak : Continuous fun σ ↦ ‖W.errorOp H σ‖ * W.leakageError H Δ Δ' σ := by
    have hleak_cont : Continuous fun σ ↦ W.leakageError H Δ Δ' σ := by
      have hfun : (fun σ ↦ W.leakageError H Δ Δ' σ) =
          fun σ ↦ ‖highEnergyProj H.totalOp Δ' * W.eval H σ * lowEnergyProj H.totalOp Δ‖ :=
        funext fun σ ↦ W.leakageError_eq H Δ Δ' σ
      rw [hfun]
      exact ((continuous_const.mul (continuous_eval H W)).mul continuous_const).norm
    exact (continuous_errorOp H W).norm.mul hleak_cont
  have hle : ∀ σ ∈ Set.Icc (0 : ℝ) s,
      ‖W.errorOp H σ‖ * W.leakageError H Δ Δ' σ ≤ ‖W.errorOp H σ‖ * E_exp := by
    intro σ hσ
    have hσ_conv : σ * leakageConvRate H W < 1 :=
      (mul_le_mul_of_nonneg_right hσ.2 (leakageConvRate_nonneg H W)).trans_lt hconv
    have hleak := leakage_productFormula_le H W hp hσ.1 hσ_conv Δ Δ'
    have hRmono := leakageRadius_mono H W p hσ.1 hσ.2 hconv
    have hexp_le : Real.exp (-H.lambda * (Δ' - Δ - 2 * W.leakageRadius H p σ)) ≤ E_exp := by
      apply Real.exp_le_exp.mpr
      have hlam := H.lambda_pos.le
      nlinarith
    exact mul_le_mul_of_nonneg_left (hleak.trans hexp_le) (norm_nonneg _)
  calc ∫ σ in (0 : ℝ)..s, ‖W.errorOp H σ‖ * W.leakageError H Δ Δ' σ
      ≤ ∫ σ in (0 : ℝ)..s, ‖W.errorOp H σ‖ * E_exp :=
        intervalIntegral.integral_mono_on hs0 (hcont_leak.intervalIntegrable 0 s)
          (((continuous_errorOp H W).norm.mul continuous_const).intervalIntegrable 0 s) hle
    _ = (∫ σ in (0 : ℝ)..s, ‖W.errorOp H σ‖) * E_exp := intervalIntegral.integral_mul_const _ _
    _ ≤ errorIntegralBound H W p s * E_exp :=
        mul_le_mul_of_nonneg_right
          (integral_norm_errorOp_le H W hp hs0 (step_lt_one_of_convRate_lt_one H W hs0 hconv))
          (Real.exp_pos _).le

/-- Combined low-energy error bound in terms of
`\int_0^s \|\mathcal{E}(\sigma)\|_{\le \Delta'}\,d\sigma` and a single exponential leakage term
(Section II Eq. (4) & SM Eqs. (36)–(37)). -/
theorem lowEnergyError_le_projected_integral_add_leakage (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) {p : ℕ} (hp : W.IsOrder H p)
    {s : ℝ} (hs0 : 0 ≤ s) (hconv : s * leakageConvRate H W < 1)
    {Δ Δ' : ℝ} (hΔ : Δ ≤ Δ') :
    W.lowEnergyError H Δ s ≤
      (∫ σ in (0 : ℝ)..s, restrictedNorm H.totalOp Δ' (W.errorOp H σ)) +
        (1 + errorIntegralBound H W p s) *
          Real.exp (-H.lambda * (Δ' - Δ - 2 * W.leakageRadius H p s)) := by
  have h1 := lowEnergyError_le_retained_add_leakage H W hΔ s
  have h2 := retainedError_le_projected_add_leakage H W hp hs0 hconv Δ Δ'
  have h3 := leakage_productFormula_le H W hp hs0 hconv Δ Δ'
  linarith

end RetainedIntegralBound

/-! ### General Projected Nested-Commutator Bound (Main Eq. (7), SM Eq. (38)) -/

section ProjectedCommutatorBound

/-- Pointwise truncation of `restrictedNorm H.totalOp Δ' (W.errorOp H σ)` at any order `n₀ ≥ p`. -/
theorem restrictedNorm_errorOp_le_sum_add_tail (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) {p : ℕ} (hp : W.IsOrder H p)
    {n₀ : ℕ} (hn₀ : p ≤ n₀) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ1 : σ * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J < 1) (Δ' : ℝ) :
    restrictedNorm H.totalOp Δ' (W.errorOp H σ) ≤
      (∑ n ∈ Finset.Ico p n₀, σ ^ n *
        ∑ m : Fin H.M, ∑ seq : Fin n → Fin H.M,
          |W.fCoeff n seq m| * restrictedNorm H.totalOp Δ' (nestedCommFin H.groupOp seq m)) +
      (H.L : ℝ) * W.weightNorm * H.J *
        (σ * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J) ^ n₀ /
        (1 - σ * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J) := by
  have herr := errorOp_hasSum_of_isOrder H W hp σ
  have hsplit : W.errorOp H σ =
      (∑ j ∈ Finset.range (n₀ - p),
        ((-Complex.I * (σ : ℂ)) ^ (p + j)) • W.generatorCoeff H (p + j)) +
      ∑' j : ℕ, ((-Complex.I * (σ : ℂ)) ^ (n₀ + j)) • W.generatorCoeff H (n₀ + j) := by
    have hshift := (hasSum_nat_add_iff' (n₀ - p)).mpr herr
    have htsum : (∑' j : ℕ, ((-Complex.I * (σ : ℂ)) ^ (p + (j + (n₀ - p)))) •
          W.generatorCoeff H (p + (j + (n₀ - p)))) =
        W.errorOp H σ -
          ∑ j ∈ Finset.range (n₀ - p),
            ((-Complex.I * (σ : ℂ)) ^ (p + j)) • W.generatorCoeff H (p + j) :=
      hshift.tsum_eq
    have hidx : ∀ j : ℕ, p + (j + (n₀ - p)) = n₀ + j := fun j ↦ by omega
    simp_rw [hidx] at htsum
    rw [htsum]
    abel
  rw [hsplit]
  refine (restrictedNorm_add_le H.totalOp Δ' _ _).trans (add_le_add ?_ ?_)
  · refine (restrictedNorm_sum_le H.totalOp Δ' _ _).trans ?_
    have heq_Ico :
        (∑ j ∈ Finset.range (n₀ - p),
          restrictedNorm H.totalOp Δ'
            (((-Complex.I * (σ : ℂ)) ^ (p + j)) • W.generatorCoeff H (p + j))) =
        ∑ n ∈ Finset.Ico p n₀,
          σ ^ n * restrictedNorm H.totalOp Δ' (W.generatorCoeff H n) := by
      rw [Finset.sum_Ico_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [restrictedNorm_smul, norm_pow, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hσ0]
    rw [heq_Ico]
    refine Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg hσ0 _)
    rw [W.generatorCoeff_eq]
    refine (restrictedNorm_sum_le H.totalOp Δ' _ _).trans (Finset.sum_le_sum fun m _ ↦
      (restrictedNorm_sum_le H.totalOp Δ' _ _).trans (Finset.sum_le_sum fun seq _ ↦ ?_))
    rw [restrictedNorm_smul, Complex.norm_real, Real.norm_eq_abs]
  · refine (restrictedNorm_le_norm H.totalOp Δ' _).trans ?_
    have h1 : 1 ≤ n₀ := le_trans hp.one_le hn₀
    have hσ_abs : |σ| * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J < 1 := by
      rwa [abs_of_nonneg hσ0]
    simpa [abs_of_nonneg hσ0] using norm_generator_tail_le H W h1 hσ_abs

/-- General finite-order projected nested-commutator bound valid for ANY truncation order `n₀ ≥ p`
and arbitrary (not necessarily positive-semidefinite) local Hamiltonians:
`\varepsilon_\Delta(s)` is bounded by the projected nested commutators of orders `p \le n < n_0`,
plus the explicit order-`n_0` tail and the exponential leakage term. -/
theorem lowEnergyError_le_projected_sum_add_tail (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) {p : ℕ} (hp : W.IsOrder H p)
    {n₀ : ℕ} (hn₀ : p ≤ n₀) {s : ℝ} (hs0 : 0 ≤ s) (hconv : s * leakageConvRate H W < 1)
    {Δ Δ' : ℝ} (hΔ : Δ ≤ Δ') :
    W.lowEnergyError H Δ s ≤
      (∑ n ∈ Finset.Ico p n₀, (s ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
        ∑ m : Fin H.M, ∑ seq : Fin n → Fin H.M,
          |W.fCoeff n seq m| * restrictedNorm H.totalOp Δ' (nestedCommFin H.groupOp seq m)) +
      errorIntegralBound H W n₀ s +
      (1 + errorIntegralBound H W p s) *
        Real.exp (-H.lambda * (Δ' - Δ - 2 * W.leakageRadius H p s)) := by
  refine (lowEnergyError_le_projected_integral_add_leakage H W hp hs0 hconv hΔ).trans ?_
  gcongr
  set α : ℝ := W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J
  have hs1 := step_lt_one_of_convRate_lt_one H W hs0 hconv
  have hα0 : 0 ≤ α := by
    have hA := W.weightNorm_nonneg
    have hJ := H.J_pos.le
    positivity
  have hden : 0 < 1 - s * α := by
    have : s * α = s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J := by simp only [α]; ring
    linarith
  set Ctail : ℝ := (H.L : ℝ) * W.weightNorm * H.J * α ^ n₀ / (1 - s * α)
  let c : ℕ → ℝ := fun n ↦ ∑ m : Fin H.M, ∑ seq : Fin n → Fin H.M,
    |W.fCoeff n seq m| * restrictedNorm H.totalOp Δ' (nestedCommFin H.groupOp seq m)
  have hcont_lhs : Continuous fun σ ↦ restrictedNorm H.totalOp Δ' (W.errorOp H σ) := by
    have hfun : (fun σ ↦ restrictedNorm H.totalOp Δ' (W.errorOp H σ)) =
        fun σ ↦ ‖lowEnergyProj H.totalOp Δ' * W.errorOp H σ * lowEnergyProj H.totalOp Δ'‖ :=
      funext fun σ ↦ restrictedNorm_eq H.totalOp Δ' (W.errorOp H σ)
    rw [hfun]
    exact ((continuous_const.mul (continuous_errorOp H W)).mul continuous_const).norm
  have hcont_sum : Continuous fun σ : ℝ ↦ ∑ n ∈ Finset.Ico p n₀, σ ^ n * c n := by
    induction (Finset.Ico p n₀) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert n s hn ih =>
      simp_rw [Finset.sum_insert hn]
      exact ((continuous_pow n).mul continuous_const).add ih
  have hcont_rhs : Continuous fun σ : ℝ ↦
      (∑ n ∈ Finset.Ico p n₀, σ ^ n * c n) + Ctail * σ ^ n₀ :=
    hcont_sum.add (continuous_const.mul (continuous_pow n₀))
  have hle : ∀ σ ∈ Set.Icc (0 : ℝ) s,
      restrictedNorm H.totalOp Δ' (W.errorOp H σ) ≤
        (∑ n ∈ Finset.Ico p n₀, σ ^ n * c n) + Ctail * σ ^ n₀ := by
    intro σ hσ
    have hσ1 : σ * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J < 1 := by
      have : σ * α ≤ s * α := mul_le_mul_of_nonneg_right hσ.2 hα0
      have h1 : σ * α = σ * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J := by simp only [α]; ring
      have h2 : s * α = s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J := by simp only [α]; ring
      linarith
    refine (restrictedNorm_errorOp_le_sum_add_tail H W hp hn₀ hσ.1 hσ1 Δ').trans ?_
    gcongr
    have hσ_den : 1 - s * α ≤ 1 - σ * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J := by
      have : σ * α ≤ s * α := mul_le_mul_of_nonneg_right hσ.2 hα0
      have h1 : σ * α = σ * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J := by simp only [α]; ring
      linarith
    have hnum_eq :
        (H.L : ℝ) * W.weightNorm * H.J *
          (σ * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J) ^ n₀ =
        (H.L : ℝ) * W.weightNorm * H.J * α ^ n₀ * σ ^ n₀ := by
      simp only [α]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
      ring
    rw [hnum_eq]
    have hnum_nn : 0 ≤ (H.L : ℝ) * W.weightNorm * H.J * α ^ n₀ * σ ^ n₀ := by
      have hA := W.weightNorm_nonneg
      have hJ := H.J_pos.le
      have hσ0 := hσ.1
      positivity
    calc (H.L : ℝ) * W.weightNorm * H.J * α ^ n₀ * σ ^ n₀ /
            (1 - σ * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J)
        ≤ (H.L : ℝ) * W.weightNorm * H.J * α ^ n₀ * σ ^ n₀ / (1 - s * α) :=
          div_le_div_of_nonneg_left hnum_nn hden hσ_den
      _ = Ctail * σ ^ n₀ := by simp only [Ctail]; ring
  calc ∫ σ in (0 : ℝ)..s, restrictedNorm H.totalOp Δ' (W.errorOp H σ)
      ≤ ∫ σ in (0 : ℝ)..s, ((∑ n ∈ Finset.Ico p n₀, σ ^ n * c n) + Ctail * σ ^ n₀) :=
        intervalIntegral.integral_mono_on hs0 (hcont_lhs.intervalIntegrable 0 s)
          (hcont_rhs.intervalIntegrable 0 s) hle
    _ = (∫ σ in (0 : ℝ)..s, ∑ n ∈ Finset.Ico p n₀, σ ^ n * c n) +
          ∫ σ in (0 : ℝ)..s, Ctail * σ ^ n₀ :=
        intervalIntegral.integral_add (hcont_sum.intervalIntegrable 0 s)
          ((continuous_const.mul (continuous_pow n₀)).intervalIntegrable 0 s)
    _ = (∑ n ∈ Finset.Ico p n₀, (s ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * c n) +
          errorIntegralBound H W n₀ s := by
        congr 1
        · have hcontT : ∀ (T : Finset ℕ), Continuous fun σ : ℝ ↦ ∑ n ∈ T, σ ^ n * c n := by
            intro T
            classical
            induction T using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert b T hb ihT =>
              simp only [Finset.sum_insert hb]
              exact ((continuous_pow b).mul continuous_const).add ihT
          have hsum_int : ∀ (S : Finset ℕ),
              (∫ σ in (0 : ℝ)..s, ∑ n ∈ S, σ ^ n * c n) =
                ∑ n ∈ S, (s ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * c n := by
            intro S
            classical
            induction S using Finset.induction_on with
            | empty => simp
            | insert a S ha ih =>
              have hca : Continuous fun σ : ℝ ↦ σ ^ a * c a :=
                (continuous_pow a).mul continuous_const
              simp only [Finset.sum_insert ha]
              rw [intervalIntegral.integral_add
                (hca.intervalIntegrable 0 s)
                ((hcontT S).intervalIntegrable 0 s), ih, intervalIntegral.integral_mul_const,
                integral_pow]
              simp
          exact hsum_int (Finset.Ico p n₀)
        · rw [intervalIntegral.integral_const_mul, integral_pow, errorIntegralBound_eq]
          have hs_eq : s * α = s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J := by
            simp only [α]
            ring
          have hn0_1 : ((n₀ + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n₀)
          have hden' : 1 - s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J ≠ 0 := by linarith
          simp only [Ctail, hs_eq, zero_pow (Nat.succ_ne_zero n₀), sub_zero]
          rw [show α = W.weightNorm * H.J * (H.k : ℝ) * (H.d : ℝ) by simp only [α]; ring]
          field_simp [hn0_1, hden']
          push_cast
          ring

/-- General leading-order low-energy projected commutator bound (Section II Eq. (7),
Supplemental Material Eq. (38)): valid for arbitrary (possibly non-positive-semidefinite)
local Hamiltonians, isolating the order-`p` projected nested commutators plus an explicit
`\mathcal{O}(L s^{p+2})` tail and the exponential leakage term. -/
theorem lowEnergyError_le_leading_projected_commutators (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) {p : ℕ} (hp : W.IsOrder H p)
    {s : ℝ} (hs0 : 0 ≤ s) (hconv : s * leakageConvRate H W < 1)
    {Δ Δ' : ℝ} (hΔ : Δ ≤ Δ') :
    W.lowEnergyError H Δ s ≤
      (s ^ (p + 1) / ((p + 1 : ℕ) : ℝ)) *
        (∑ m : Fin H.M, ∑ seq : Fin p → Fin H.M,
          |W.fCoeff p seq m| * restrictedNorm H.totalOp Δ' (nestedCommFin H.groupOp seq m)) +
      errorIntegralBound H W (p + 1) s +
      (1 + errorIntegralBound H W p s) *
        Real.exp (-H.lambda * (Δ' - Δ - 2 * W.leakageRadius H p s)) := by
  have h := lowEnergyError_le_projected_sum_add_tail H W hp (Nat.le_succ p) hs0 hconv hΔ
  simpa [Nat.Ico_succ_singleton] using h

end ProjectedCommutatorBound

end Papers.arxiv_2402_10362
