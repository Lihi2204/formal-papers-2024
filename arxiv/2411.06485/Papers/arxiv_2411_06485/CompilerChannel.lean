module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Dubus, Joseph Cunningham, Jérémie
   Roland, "New random compiler for Hamiltonians via Markov Chains", arXiv:2411.06485,
   https://arxiv.org/abs/2411.06485. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06485.PoissonHelpers

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module

/-!
# Exact Algorithm 1 Lindblad equivalence and imperfect-gate perturbation bounds

Equivalence between Algorithm 1 (`main.tex:181-199`) and the Lindblad simulation channel `S_t`,
density-matrix preservation of `S_t`, and the imperfect-gate perturbation analysis of Section 5.2
(`main.tex:470-482`) for Dubus–Cunningham–Roland (`arXiv:2411.06485`,
`main.tex`), establishing:

* `exactSegChannel`, `unitaryPropagator_const_add`, `unitaryPropagator_const_sub`: semigroup laws
  for time-independent unitary segments `Φ_k(τ) = exactChannel (fun _ ↦ H k) τ`.
* `compilerChannel_exact_eq_simChannel`: for exact unitary segments, Algorithm 1's Poisson-jump
  expected channel equals the Lindblad simulation channel `simChannel` identically for all `t`.
* `isDensityMatrix_simChannel_const`: `simChannel` preserves `Cslib.Quantum.IsDensityMatrix`.
* `inducedSchattenNorm_compilerChannel_sub_le` & `inducedSchattenNorm_one_exact_sub_imperfect_lt`:
  rigorous `(1 + λ T) ε₁` perturbation bound for imperfect elementary evolutions and combined
  error bound `‖E_T - S̃_T‖_{1 → 1} < 8 C² T / (λ - 2 C) + (1 + λ T) ε₁`.
-/

public section

open Matrix Cslib.Quantum MeasureTheory Set Filter
open scoped ENNReal Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2411_06485

/-- Local real normed-algebra instance on square complex matrices with the `ℓ²` operator norm. -/
noncomputable local instance instCompL2OpNormedAlgebraReal {n : Type*} [Fintype n]
    [DecidableEq n] : NormedAlgebra ℝ (Matrix n n ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-! ### Exact Algorithm 1 equivalence with the Lindblad simulation channel `S_t` -/

section ExactSegments

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-segment exact unitary channel `Φ_k(τ) = exactChannel (fun _ ↦ H k) τ`. -/
noncomputable def exactSegChannel (H : κ → Matrix ι ι ℂ) (k : κ) (τ : ℝ) :
    Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  exactChannel (fun _ ↦ H k) τ

/-- Evaluation of `exactSegChannel`. -/
@[simp]
theorem exactSegChannel_apply (H : κ → Matrix ι ι ℂ) (k : κ) (τ : ℝ) (σ : Matrix ι ι ℂ) :
    exactSegChannel H k τ σ =
      unitaryPropagator (fun _ ↦ H k) τ * σ * (unitaryPropagator (fun _ ↦ H k) τ)ᴴ := by
  simp [exactSegChannel]

/-- Continuity of `τ ↦ exactSegChannel H k τ σ`. -/
theorem continuous_exactSegChannel (H : κ → Matrix ι ι ℂ) (k : κ) (σ : Matrix ι ι ℂ) :
    Continuous fun τ ↦ exactSegChannel H k τ σ := by
  simp_rw [exactSegChannel_apply]
  have hU := continuous_unitaryPropagator (H := fun _ ↦ H k) continuous_const
  exact (hU.mul continuous_const).mul (continuous_conjTranspose hU)

/-- Exact unitary segments are isometries (hence contractive) in every Schatten `p`-norm. -/
theorem inducedSchattenNorm_exactSegChannel_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {H : κ → Matrix ι ι ℂ} (hHerm : ∀ k, (H k).IsHermitian) (k : κ) (τ : ℝ) :
    inducedSchattenNorm p (exactSegChannel H k τ) ≤ 1 := by
  rw [inducedSchattenNorm_le_iff p _ zero_le_one]
  intro σ
  rw [one_mul, exactSegChannel_apply]
  have hU := unitaryPropagator_mem_unitaryGroup (H := fun _ ↦ H k) continuous_const
    (fun _ ↦ hHerm k) τ
  rw [schattenNorm_conj_unitary p σ hU]

/-- Semigroup law for a time-independent unitary propagator: `U(a + b) = U(a) * U(b)`. -/
theorem unitaryPropagator_const_add (M : Matrix ι ι ℂ) (a b : ℝ) :
    unitaryPropagator (fun _ ↦ M) (a + b) =
      unitaryPropagator (fun _ ↦ M) a * unitaryPropagator (fun _ ↦ M) b := by
  let L : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    ({ toFun := fun X ↦ (-Complex.I) • M * X
       map_add' := fun X Y ↦ by noncomm_ring
       map_smul' := fun r X ↦ by
         simp only [RingHom.id_apply, real_smul_eq_ofReal_smul, Matrix.mul_smul] } :
      Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ).toContinuousLinearMap
  have hf : ∀ s, HasDerivAt (fun u ↦ unitaryPropagator (fun _ ↦ M) (u + b))
      (L (unitaryPropagator (fun _ ↦ M) (s + b))) s := fun s ↦ by
    have h1 := hasDerivAt_iff_tendsto_slope_zero.mp
      (hasDerivAt_unitaryPropagator (H := fun _ ↦ M) continuous_const (s + b))
    rw [hasDerivAt_iff_tendsto_slope_zero]
    change Tendsto _ (𝓝[≠] 0) (𝓝 ((-Complex.I) • M * unitaryPropagator (fun _ ↦ M) (s + b)))
    simpa only [add_right_comm s _ b] using h1
  have hg : ∀ s, HasDerivAt (fun u ↦ unitaryPropagator (fun _ ↦ M) u *
        unitaryPropagator (fun _ ↦ M) b)
      (L (unitaryPropagator (fun _ ↦ M) s * unitaryPropagator (fun _ ↦ M) b)) s := fun s ↦ by
    have h1 := (hasDerivAt_unitaryPropagator (H := fun _ ↦ M) continuous_const s).mul_const
      (unitaryPropagator (fun _ ↦ M) b)
    refine h1.congr_deriv ?_
    change _ = (-Complex.I) • M * (unitaryPropagator (fun _ ↦ M) s *
      unitaryPropagator (fun _ ↦ M) b)
    rw [Matrix.mul_assoc]
  have h0 : unitaryPropagator (fun _ ↦ M) (0 + b) =
      unitaryPropagator (fun _ ↦ M) 0 * unitaryPropagator (fun _ ↦ M) b := by
    simp
  exact congrFun ((continuous_const (y := L)).eq_of_hasDerivAt_clm_apply hf hg h0) a

/-- Subtraction law for a time-independent Hermitian unitary propagator:
`U(t - τ) = U(t) * U(τ)ᴴ`. -/
theorem unitaryPropagator_const_sub {M : Matrix ι ι ℂ} (hM : M.IsHermitian) (t τ : ℝ) :
    unitaryPropagator (fun _ ↦ M) (t - τ) =
      unitaryPropagator (fun _ ↦ M) t * (unitaryPropagator (fun _ ↦ M) τ)ᴴ := by
  have hadd := unitaryPropagator_const_add M (t - τ) τ
  rw [sub_add_cancel] at hadd
  have hUτ := unitaryPropagator_mem_unitaryGroup (H := fun _ ↦ M) continuous_const (fun _ ↦ hM) τ
  have hmul := congrArg (· * (unitaryPropagator (fun _ ↦ M) τ)ᴴ) hadd
  rw [Matrix.mul_assoc, ← star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hUτ,
    Matrix.mul_one] at hmul
  exact hmul.symm

end ExactSegments

section ExactEquivalence

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Exact equivalence of Algorithm 1 with the Lindblad simulation channel `S_t`**:
for constant Hermitian Hamiltonians `H`, constant probability weights `w`, and rate `lam ≥ 0`,
the Poisson-jump compiler channel `compilerChannelApply (exactSegChannel H) w lam t σ` equals
`simChannel (fun _ ↦ H) (fun _ ↦ balancedRateMatrix (fun k ↦ lam * w k)) w _ _ t σ` for all `t`. -/
theorem compilerChannel_exact_eq_simChannel {H : κ → Matrix ι ι ℂ}
    (hHerm : ∀ k, (H k).IsHermitian) {w : κ → ℝ} (hw_nonneg : ∀ k, 0 ≤ w k)
    (hw_sum : ∑ k : κ, w k = 1) {lam : ℝ} (hlam : 0 ≤ lam) (t : ℝ) (σ : Matrix ι ι ℂ) :
    compilerChannelApply (exactSegChannel H) w lam t σ =
      simChannel (fun _ ↦ H) (fun _ ↦ balancedRateMatrix (fun k ↦ lam * w k)) w
        continuous_const continuous_const t σ := by
  let Φ := exactSegChannel H
  have hΦ_cont : ∀ k ρ, Continuous fun τ ↦ Φ k τ ρ := continuous_exactSegChannel H
  have hΦ_con : ∀ k τ, inducedSchattenNorm ∞ (Φ k τ) ≤ 1 :=
    fun k τ ↦ inducedSchattenNorm_exactSegChannel_le ∞ hHerm k τ
  let S : ℝ → Matrix ι ι ℂ := fun s ↦ compilerChannelApply Φ w lam s σ
  -- 1. Continuity of `S` on all of `ℝ` via uniform convergence on every compact `[-R, R]`.
  have hS_cont : Continuous S := by
    rw [continuous_iff_continuousAt]
    intro s₀
    let R : ℝ := |s₀| + 1
    have hR_nn : 0 ≤ R := by positivity
    have hcont_on : ContinuousOn S (Set.Icc (-R) R) := by
      have hS_eq : S = fun s ↦ ∑' n, poissonTerm Φ w lam n s σ := by
        funext s; exact compilerChannelApply_eq_tsum Φ w lam s σ
      rw [hS_eq]
      refine continuousOn_tsum
        (f := fun n s ↦ poissonTerm Φ w lam n s σ)
        (u := fun n ↦ Real.exp (lam * R) * ((lam * R) ^ n / (n.factorial : ℝ)) * ‖σ‖)
        (fun n ↦ (continuous_poissonTerm hΦ_cont w lam n σ).continuousOn)
        (((hasSum_pow_div_factorial (lam * R)).mul_left (Real.exp (lam * R))).mul_right
          ‖σ‖).summable
        fun n s hs ↦ ?_
      have habs : |s| ≤ R := abs_le.mpr hs
      calc ‖poissonTerm Φ w lam n s σ‖
          ≤ Real.exp (lam * |s|) * ((lam * |s|) ^ n / (n.factorial : ℝ)) * ‖σ‖ :=
            l2OpNorm_poissonTerm_le_all hΦ_cont hΦ_con hw_nonneg hw_sum hlam n s σ
        _ ≤ Real.exp (lam * R) * ((lam * R) ^ n / (n.factorial : ℝ)) * ‖σ‖ := by
            gcongr
    have hnhds : Set.Icc (-R) R ∈ 𝓝 s₀ := Icc_mem_nhds (by linarith [neg_abs_le s₀])
      (by linarith [le_abs_self s₀])
    exact hcont_on.continuousAt hnhds
  -- 2. Fixed-point integral equation `S(s) = T_0(s) + ∫_0^s λ e^{-λ(s-τ)} avgStep(s-τ)(S(τ)) dτ`.
  have havg_joint : Continuous fun p : ℝ × Matrix ι ι ℂ ↦ avgStep Φ w p.1 p.2 := by
    have hrew : (fun p : ℝ × Matrix ι ι ℂ ↦ avgStep Φ w p.1 p.2) =
        fun p ↦ ∑ k : κ, (w k : ℂ) • Φ k p.1 p.2 := by
      funext ⟨τ, X⟩; simp
    rw [hrew]
    exact continuous_finset_sum_of_continuous Finset.univ _ fun k _ ↦
      (continuous_uncurry_linearMap (hΦ_cont k)).const_smul (w k : ℂ)
  have hS_fixed : ∀ s : ℝ,
      S s = poissonTerm Φ w lam 0 s σ +
        ∫ τ in (0 : ℝ)..s, (lam * Real.exp (-lam * (s - τ))) • avgStep Φ w (s - τ) (S τ) := by
    intro s
    have hsum_s : Summable fun n ↦ poissonTerm Φ w lam n s σ :=
      Summable.of_norm_bounded
        (((hasSum_pow_div_factorial (lam * |s|)).mul_left (Real.exp (lam * |s|))).mul_right
          ‖σ‖).summable
        (fun n ↦ l2OpNorm_poissonTerm_le_all hΦ_cont hΦ_con hw_nonneg hw_sum hlam n s σ)
    have hhead : S s = poissonTerm Φ w lam 0 s σ + ∑' n, poissonTerm Φ w lam (n + 1) s σ := by
      rw [show S s = ∑' n, poissonTerm Φ w lam n s σ from compilerChannelApply_eq_tsum Φ w lam s σ]
      exact hsum_s.tsum_eq_zero_add
    rw [hhead]
    congr 1
    have hsum_succ : Summable fun n ↦ poissonTerm Φ w lam (n + 1) s σ :=
      (summable_nat_add_iff 1).mpr hsum_s
    have htend1 : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, poissonTerm Φ w lam (n + 1) s σ)
        atTop (𝓝 (∑' n, poissonTerm Φ w lam (n + 1) s σ)) := hsum_succ.hasSum.tendsto_sum_nat
    let g_int : ℝ → Matrix ι ι ℂ := fun τ ↦
      (lam * Real.exp (-lam * (s - τ))) • avgStep Φ w (s - τ) (S τ)
    have hg_cont : Continuous g_int :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).smul
        (havg_joint.comp ((continuous_const.sub continuous_id).prodMk hS_cont))
    have htend2 : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, poissonTerm Φ w lam (n + 1) s σ)
        atTop (𝓝 (∫ τ in (0 : ℝ)..s, g_int τ)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      let u : ℕ → ℝ := fun n ↦
        Real.exp (lam * |s|) * ((lam * |s|) ^ n / (n.factorial : ℝ)) * ‖σ‖
      have hu_sum : Summable u :=
        (((hasSum_pow_div_factorial (lam * |s|)).mul_left (Real.exp (lam * |s|))).mul_right
          ‖σ‖).summable
      let C_s : ℝ := lam * Real.exp (lam * |s|) * |s|
      have htail_zero : Tendsto (fun N ↦ C_s * ∑' n, u (n + N)) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_const_nhds (x := C_s)).mul (tendsto_sum_nat_add u)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) htail_zero
      let f_n : ℕ → ℝ → Matrix ι ι ℂ := fun n τ ↦
        (lam * Real.exp (-lam * (s - τ))) • avgStep Φ w (s - τ) (poissonTerm Φ w lam n τ σ)
      have hf_cont : ∀ n, Continuous (f_n n) := fun n ↦
        (continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).smul
          (havg_joint.comp ((continuous_const.sub continuous_id).prodMk
            (continuous_poissonTerm hΦ_cont w lam n σ)))
      have hsum_eq : ∑ n ∈ Finset.range N, poissonTerm Φ w lam (n + 1) s σ =
          ∫ τ in (0 : ℝ)..s, ∑ n ∈ Finset.range N, f_n n τ := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih, poissonTerm_succ]
          have hfin : Continuous fun τ ↦ ∑ n ∈ Finset.range N, f_n n τ :=
            continuous_finset_sum_of_continuous _ _ fun n _ ↦ hf_cont n
          change (∫ τ in (0 : ℝ)..s, ∑ n ∈ Finset.range N, f_n n τ) +
              ∫ τ in (0 : ℝ)..s, f_n N τ = _
          rw [← intervalIntegral.integral_add (hfin.intervalIntegrable (μ := volume) 0 s)
            ((hf_cont N).intervalIntegrable (μ := volume) 0 s)]
          congr 1; funext τ; rw [Finset.sum_range_succ]
      rw [hsum_eq, ← intervalIntegral.integral_sub
        ((continuous_finset_sum_of_continuous _ _ fun n _ ↦ hf_cont n).intervalIntegrable
          (μ := volume) 0 s)
        (hg_cont.intervalIntegrable (μ := volume) 0 s)]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := lam * Real.exp (lam * |s|) * ∑' n, u (n + N)) fun τ hτ ↦ ?_).trans_eq ?_
      · have hτ_abs : |τ| ≤ |s| := by
          have hu := Set.uIoc_subset_uIcc hτ
          rcases le_total 0 s with hs | hs
          · rw [Set.uIcc_of_le hs] at hu
            rw [abs_of_nonneg hu.1, abs_of_nonneg hs]; exact hu.2
          · rw [Set.uIcc_of_ge hs] at hu
            rw [abs_of_nonpos hu.2, abs_of_nonpos hs]; linarith [hu.1]
        have hsub_abs : -(s - τ) ≤ |s| := by
          have hu := Set.uIoc_subset_uIcc hτ
          rcases le_total 0 s with hs | hs
          · rw [Set.uIcc_of_le hs] at hu
            rw [abs_of_nonneg hs]; linarith [hu.1, hu.2]
          · rw [Set.uIcc_of_ge hs] at hu
            rw [abs_of_nonpos hs]; linarith [hu.1, hu.2]
        have hlin : (∑ n ∈ Finset.range N, f_n n τ) - g_int τ =
            (lam * Real.exp (-lam * (s - τ))) •
              avgStep Φ w (s - τ) ((∑ n ∈ Finset.range N, poissonTerm Φ w lam n τ σ) - S τ) := by
          dsimp only [f_n, g_int]
          rw [← Finset.smul_sum, ← map_sum, ← smul_sub, ← map_sub]
        rw [hlin, real_smul_eq_ofReal_smul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg hlam (Real.exp_pos _).le)]
        have havg_le := inducedSchattenNorm_avgStep_le ∞ hw_nonneg hw_sum zero_le_one
          (fun k ↦ hΦ_con k (s - τ))
        have hstep : ‖avgStep Φ w (s - τ)
              ((∑ n ∈ Finset.range N, poissonTerm Φ w lam n τ σ) - S τ)‖ ≤
            ‖(∑ n ∈ Finset.range N, poissonTerm Φ w lam n τ σ) - S τ‖ := by
          let D_N : Matrix ι ι ℂ := (∑ n ∈ Finset.range N, poissonTerm Φ w lam n τ σ) - S τ
          have h := (schattenNorm_apply_le_inducedSchattenNorm ∞ (avgStep Φ w (s - τ)) D_N).trans
            (mul_le_mul_of_nonneg_right havg_le (schattenNorm_nonneg ∞ D_N))
          simpa only [schattenNorm_top_eq_l2OpNorm, one_mul] using h
        have hsum_τ : Summable fun n ↦ poissonTerm Φ w lam n τ σ :=
          Summable.of_norm_bounded hu_sum fun n ↦
            (l2OpNorm_poissonTerm_le_all hΦ_cont hΦ_con hw_nonneg hw_sum hlam n τ σ).trans
              (by dsimp only [u]; gcongr)
        have hdiff_eq : (∑ n ∈ Finset.range N, poissonTerm Φ w lam n τ σ) - S τ =
            -(∑' n, poissonTerm Φ w lam (n + N) τ σ) := by
          have hsp := hsum_τ.sum_add_tsum_nat_add N
          dsimp only [S]
          rw [compilerChannelApply_eq_tsum, ← hsp]; abel
        have htail_le : ‖(∑ n ∈ Finset.range N, poissonTerm Φ w lam n τ σ) - S τ‖ ≤
            ∑' n, u (n + N) := by
          rw [hdiff_eq, norm_neg]
          refine (norm_tsum_le_tsum_norm (hsum_τ.norm.comp_injective (add_left_injective N))).trans
            ?_
          refine Summable.tsum_le_tsum (fun n ↦ ?_)
            (hsum_τ.norm.comp_injective (add_left_injective N))
            (hu_sum.comp_injective (add_left_injective N))
          exact (l2OpNorm_poissonTerm_le_all hΦ_cont hΦ_con hw_nonneg hw_sum hlam (n + N) τ σ).trans
            (by dsimp only [u]; gcongr)
        have hexp_le : Real.exp (-lam * (s - τ)) ≤ Real.exp (lam * |s|) :=
          Real.exp_le_exp.mpr (by nlinarith)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hlam) (hstep.trans htail_le)
          (norm_nonneg _) (mul_nonneg hlam (Real.exp_pos _).le)
      · rw [sub_zero]; dsimp only [C_s]; ring
    exact tendsto_nhds_unique htend1 htend2
  -- 3. Define `P_k(s)` with `U_k(s)` factored out of the integral and differentiate!
  let U : κ → ℝ → Matrix ι ι ℂ := fun k s ↦ unitaryPropagator (fun _ ↦ H k) s
  let I_k : κ → ℝ → Matrix ι ι ℂ := fun k s ↦
    σ + ∫ τ in (0 : ℝ)..s, (lam * Real.exp (lam * τ)) • ((U k τ)ᴴ * S τ * U k τ)
  let P_k : κ → ℝ → Matrix ι ι ℂ := fun k s ↦
    (w k * Real.exp (-lam * s)) • (U k s * I_k k s * (U k s)ᴴ)
  have hsum_P : ∀ s, ∑ k : κ, P_k k s = S s := fun s ↦ by
    have hPk_eq : ∀ k, P_k k s =
        (w k : ℂ) • (Real.exp (-lam * s) • Φ k s σ) +
        (w k : ℂ) • ∫ τ in (0 : ℝ)..s, (lam * Real.exp (-lam * (s - τ))) • Φ k (s - τ) (S τ) := by
      intro k
      let conjS : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
        ({ toFun := fun X ↦ (w k * Real.exp (-lam * s)) • (U k s * X * (U k s)ᴴ)
           map_add' := fun X Y ↦ by
             simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
           map_smul' := fun r X ↦ by
             simp only [RingHom.id_apply, real_smul_eq_ofReal_smul,
               Matrix.mul_smul, Matrix.smul_mul]
             module } : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ).toContinuousLinearMap
      have hI_cont : Continuous fun τ ↦ (lam * Real.exp (lam * τ)) • ((U k τ)ᴴ * S τ * U k τ) :=
        (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).smul
          (((continuous_conjTranspose (continuous_unitaryPropagator continuous_const)).mul
            hS_cont).mul (continuous_unitaryPropagator continuous_const))
      have hcomm := conjS.intervalIntegral_comp_comm (hI_cont.intervalIntegrable (μ := volume) 0 s)
      have hP_split : P_k k s = conjS σ + conjS (∫ τ in (0 : ℝ)..s,
          (lam * Real.exp (lam * τ)) • ((U k τ)ᴴ * S τ * U k τ)) := by
        change (w k * Real.exp (-lam * s)) •
            (U k s * (σ + ∫ τ in (0 : ℝ)..s,
              (lam * Real.exp (lam * τ)) • ((U k τ)ᴴ * S τ * U k τ)) * (U k s)ᴴ) =
          (w k * Real.exp (-lam * s)) • (U k s * σ * (U k s)ᴴ) +
          (w k * Real.exp (-lam * s)) •
            (U k s * (∫ τ in (0 : ℝ)..s,
              (lam * Real.exp (lam * τ)) • ((U k τ)ᴴ * S τ * U k τ)) * (U k s)ᴴ)
        simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
      rw [hP_split, ← hcomm]
      congr 1
      · change (w k * Real.exp (-lam * s)) • (U k s * σ * (U k s)ᴴ) =
          (w k : ℂ) • (Real.exp (-lam * s) • Φ k s σ)
        dsimp only [Φ, U]
        rw [exactSegChannel_apply, real_smul_eq_ofReal_smul, real_smul_eq_ofReal_smul,
          Complex.ofReal_mul, mul_smul]
      · let smulWk : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
          ({ toFun := fun X ↦ (w k : ℂ) • X
             map_add' := fun _ _ ↦ smul_add _ _ _
             map_smul' := fun r X ↦ by
               simp only [RingHom.id_apply, real_smul_eq_ofReal_smul, smul_comm (w k : ℂ)] } :
            Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ).toContinuousLinearMap
        have hc2 : Continuous fun τ ↦ (lam * Real.exp (-lam * (s - τ))) • Φ k (s - τ) (S τ) :=
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id)))).smul
            ((continuous_uncurry_linearMap (hΦ_cont k)).comp
              ((continuous_const.sub continuous_id).prodMk hS_cont))
        change _ = smulWk (∫ τ in (0 : ℝ)..s, _)
        rw [← smulWk.intervalIntegral_comp_comm (hc2.intervalIntegrable (μ := volume) 0 s)]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        change (w k * Real.exp (-lam * s)) •
            (U k s * ((lam * Real.exp (lam * τ)) • ((U k τ)ᴴ * S τ * U k τ)) * (U k s)ᴴ) =
          (w k : ℂ) • ((lam * Real.exp (-lam * (s - τ))) • Φ k (s - τ) (S τ))
        dsimp only [Φ]
        rw [exactSegChannel_apply]
        change (w k * Real.exp (-lam * s)) •
            (U k s * ((lam * Real.exp (lam * τ)) • ((U k τ)ᴴ * S τ * U k τ)) * (U k s)ᴴ) =
          (w k : ℂ) • ((lam * Real.exp (-lam * (s - τ))) • (U k (s - τ) * S τ * (U k (s - τ))ᴴ))
        have hUsub := unitaryPropagator_const_sub (hHerm k) s τ
        have hUsub_h : (U k (s - τ))ᴴ = U k τ * (U k s)ᴴ := by
          dsimp only [U]
          rw [hUsub, conjTranspose_mul, conjTranspose_conjTranspose]
        have hexp : Real.exp (-lam * s) * Real.exp (lam * τ) = Real.exp (-lam * (s - τ)) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hUsub_h]
        dsimp only [U]
        rw [hUsub]
        simp only [real_smul_eq_ofReal_smul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc, smul_smul, ← Complex.ofReal_mul]
        congr 2
        calc w k * Real.exp (-lam * s) * (lam * Real.exp (lam * τ))
            = w k * (lam * (Real.exp (-lam * s) * Real.exp (lam * τ))) := by ring
          _ = w k * (lam * Real.exp (-lam * (s - τ))) := by rw [hexp]
    simp_rw [hPk_eq]
    rw [Finset.sum_add_distrib, hS_fixed s]
    congr 1
    · rw [poissonTerm_zero, avgStep_apply, real_smul_eq_ofReal_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [real_smul_eq_ofReal_smul, smul_comm]
    · have hsum_comm : ∑ k : κ, (w k : ℂ) • ∫ τ in (0 : ℝ)..s,
            (lam * Real.exp (-lam * (s - τ))) • Φ k (s - τ) (S τ) =
          ∫ τ in (0 : ℝ)..s, ∑ k : κ, (w k : ℂ) •
            ((lam * Real.exp (-lam * (s - τ))) • Φ k (s - τ) (S τ)) := by
        symm
        have hc : ∀ k, Continuous fun τ ↦ (w k : ℂ) •
            ((lam * Real.exp (-lam * (s - τ))) • Φ k (s - τ) (S τ)) := fun k ↦
          ((continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id)))).smul
            ((continuous_uncurry_linearMap (hΦ_cont k)).comp
              ((continuous_const.sub continuous_id).prodMk hS_cont))).const_smul (w k : ℂ)
        have hfin_int : ∀ T : Finset κ,
            ∫ τ in (0 : ℝ)..s, ∑ k ∈ T, (w k : ℂ) •
              ((lam * Real.exp (-lam * (s - τ))) • Φ k (s - τ) (S τ)) =
            ∑ k ∈ T, ∫ τ in (0 : ℝ)..s, (w k : ℂ) •
              ((lam * Real.exp (-lam * (s - τ))) • Φ k (s - τ) (S τ)) := by
          intro T
          induction T using Finset.induction with
          | empty => simp
          | insert k T hk ih =>
            have h1 : (fun τ ↦ ∑ j ∈ insert k T, (w j : ℂ) •
                  ((lam * Real.exp (-lam * (s - τ))) • Φ j (s - τ) (S τ))) =
                fun τ ↦ (w k : ℂ) • ((lam * Real.exp (-lam * (s - τ))) • Φ k (s - τ) (S τ)) +
                  ∑ j ∈ T, (w j : ℂ) • ((lam * Real.exp (-lam * (s - τ))) • Φ j (s - τ) (S τ)) := by
              funext τ; exact Finset.sum_insert hk
            have hcT : Continuous fun τ ↦ ∑ j ∈ T, (w j : ℂ) •
                ((lam * Real.exp (-lam * (s - τ))) • Φ j (s - τ) (S τ)) :=
              continuous_finset_sum_of_continuous T _ fun j _ ↦ hc j
            rw [h1, intervalIntegral.integral_add ((hc k).intervalIntegrable (μ := volume) 0 s)
              (hcT.intervalIntegrable (μ := volume) 0 s), ih, Finset.sum_insert hk]
        rw [hfin_int Finset.univ]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        let smulWk : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
          ({ toFun := fun X ↦ (w k : ℂ) • X
             map_add' := fun _ _ ↦ smul_add _ _ _
             map_smul' := fun r X ↦ by
               simp only [RingHom.id_apply, real_smul_eq_ofReal_smul, smul_comm (w k : ℂ)] } :
            Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ).toContinuousLinearMap
        have hc2 : Continuous fun τ ↦ (lam * Real.exp (-lam * (s - τ))) • Φ k (s - τ) (S τ) :=
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_const.sub continuous_id)))).smul
            ((continuous_uncurry_linearMap (hΦ_cont k)).comp
              ((continuous_const.sub continuous_id).prodMk hS_cont))
        exact smulWk.intervalIntegral_comp_comm (hc2.intervalIntegrable (μ := volume) 0 s)
      rw [hsum_comm]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simp only [avgStep_apply, real_smul_eq_ofReal_smul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _
  -- 4. Differentiate `s ↦ blockDiag (fun k ↦ P_k k s)` and invoke linear ODE uniqueness!
  have hP_deriv : ∀ k s, HasDerivAt (P_k k)
      ((-Complex.I) • (H k * P_k k s - P_k k s * H k) - (lam : ℂ) • P_k k s +
        ((lam * w k : ℝ) : ℂ) • S s) s := by
    intro k s
    have hI_cont : Continuous fun τ ↦ (lam * Real.exp (lam * τ)) • ((U k τ)ᴴ * S τ * U k τ) :=
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).smul
        (((continuous_conjTranspose (continuous_unitaryPropagator continuous_const)).mul
          hS_cont).mul (continuous_unitaryPropagator continuous_const))
    have hI_d : HasDerivAt (I_k k) ((lam * Real.exp (lam * s)) • ((U k s)ᴴ * S s * U k s)) s :=
      (hI_cont.integral_hasStrictDerivAt 0 s).hasDerivAt.const_add σ
    have hU_d : HasDerivAt (U k) ((-Complex.I) • H k * U k s) s :=
      hasDerivAt_unitaryPropagator continuous_const s
    have hUstar_d : HasDerivAt (fun u ↦ (U k u)ᴴ) ((U k s)ᴴ * (Complex.I • H k)) s := by
      refine (hasDerivAt_conjTranspose hU_d).congr_deriv ?_
      rw [conjTranspose_mul, conjTranspose_smul, (hHerm k).eq, star_neg, Complex.star_def,
        Complex.conj_I, neg_neg]
    have hsc_d : HasDerivAt (fun u ↦ w k * Real.exp (-lam * u))
        (-lam * (w k * Real.exp (-lam * s))) s := by
      have h1 : HasDerivAt (fun u ↦ -lam * u) (-lam) s := by
        simpa using (hasDerivAt_id s).const_mul (-lam)
      refine (h1.exp.const_mul (w k)).congr_deriv ?_; ring
    have hprod_d := ((hU_d.mul hI_d).mul hUstar_d)
    refine (hsc_d.smul hprod_d).congr_deriv ?_
    have hUk_mem := unitaryPropagator_mem_unitaryGroup (H := fun _ ↦ H k) continuous_const
      (fun _ ↦ hHerm k) s
    have hUUh : U k s * (U k s)ᴴ = 1 := by
      rw [← star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hUk_mem
    have hmid : U k s * ((lam * Real.exp (lam * s)) • ((U k s)ᴴ * S s * U k s)) * (U k s)ᴴ =
        (lam * Real.exp (lam * s)) • S s := by
      simp only [real_smul_eq_ofReal_smul, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      calc U k s * ((U k s)ᴴ * S s * U k s) * (U k s)ᴴ
          = (U k s * (U k s)ᴴ) * S s * (U k s * (U k s)ᴴ) := by noncomm_ring
        _ = S s := by rw [hUUh, Matrix.one_mul, Matrix.mul_one]
    have hexp : Real.exp (-lam * s) * Real.exp (lam * s) = 1 := by
      rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
    have hsc_simp : (w k * Real.exp (-lam * s)) • ((lam * Real.exp (lam * s)) • S s) =
        ((lam * w k : ℝ) : ℂ) • S s := by
      rw [real_smul_eq_ofReal_smul, real_smul_eq_ofReal_smul, smul_smul, ← Complex.ofReal_mul]
      congr 2
      calc w k * Real.exp (-lam * s) * (lam * Real.exp (lam * s))
          = lam * w k * (Real.exp (-lam * s) * Real.exp (lam * s)) := by ring
        _ = lam * w k := by rw [hexp, mul_one]
    dsimp only [P_k]
    simp only [Pi.mul_apply, Matrix.add_mul, smul_add, hmid, hsc_simp]
    simp only [real_smul_eq_ofReal_smul, Complex.ofReal_mul, Complex.ofReal_neg,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    module
  let A : Matrix κ κ ℝ := balancedRateMatrix (fun k ↦ lam * w k)
  let L : Matrix (ι × κ) (ι × κ) ℂ →L[ℝ] Matrix (ι × κ) (ι × κ) ℂ :=
    ({ toFun := totalLindbladian H A
       map_add' := fun P Q ↦ by
         simp only [totalLindbladian_eq, coupledDissipator_add, Matrix.mul_add, Matrix.add_mul]
         module
       map_smul' := fun r P ↦ by
         simp only [RingHom.id_apply, totalLindbladian_eq, real_smul_eq_ofReal_smul,
           coupledDissipator_smul, Matrix.mul_smul, Matrix.smul_mul]
         module } :
      Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℝ] Matrix (ι × κ) (ι × κ) ℂ).toContinuousLinearMap
  have hbd_sum : ∀ M : κ → Matrix ι ι ℂ,
      blockDiag M = ∑ k : κ, M k ⊗ₖ Matrix.single k k (1 : ℂ) := fun M ↦ by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [blockDiag_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single,
      Matrix.of_apply]
    by_cases hab : a = b
    · subst hab
      rw [Finset.sum_eq_single a]
      · simp
      · intro k _ hka; simp [hka]
      · simp
    · simp only [hab, ↓reduceIte]
      refine (Finset.sum_eq_zero fun k _ ↦ ?_).symm
      by_cases hka : k = a
      · subst hka; simp [hab]
      · simp [hka]
  have hB_deriv : ∀ s, HasDerivAt (fun u ↦ blockDiag (fun k ↦ P_k k u))
      (L (blockDiag (fun k ↦ P_k k s))) s := fun s ↦ by
    have hfun : (fun u ↦ blockDiag (fun k ↦ P_k k u)) =
        fun u ↦ ∑ k : κ, P_k k u ⊗ₖ Matrix.single k k (1 : ℂ) := by
      funext u; exact hbd_sum (fun k ↦ P_k k u)
    rw [hfun]
    have hsum_d : HasDerivAt (fun u ↦ ∑ k : κ, P_k k u ⊗ₖ Matrix.single k k (1 : ℂ))
        (∑ k : κ, ((-Complex.I) • (H k * P_k k s - P_k k s * H k) - (lam : ℂ) • P_k k s +
          ((lam * w k : ℝ) : ℂ) • S s) ⊗ₖ Matrix.single k k (1 : ℂ)) s := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      have hd := hasDerivAt_kronecker (hP_deriv k s)
        (hasDerivAt_const s (Matrix.single k k (1 : ℂ)))
      simpa only [Matrix.kronecker_zero, add_zero] using hd
    refine hsum_d.congr_deriv ?_
    rw [← hbd_sum]
    change blockDiag (fun k ↦ (-Complex.I) • (H k * P_k k s - P_k k s * H k) -
        (lam : ℂ) • P_k k s + ((lam * w k : ℝ) : ℂ) • S s) =
      totalLindbladian H A (blockDiag (fun k ↦ P_k k s))
    rw [totalLindbladian_balanced_blockDiag, controlledHam_eq_blockDiag, blockDiag_commutator,
      ← blockDiag_smul, ← blockDiag_smul, ← blockDiag_sub, partialTraceRight_blockDiag,
      hsum_P s, kronecker_diagonal_eq_blockDiag, ← blockDiag_add]
    have hsum_lam : ∑ k : κ, lam * w k = lam := by
      rw [← Finset.mul_sum, hw_sum, mul_one]
    rw [hsum_lam]
  have hC_deriv : ∀ s, HasDerivAt (fun u ↦ coupledState (fun _ ↦ H) (fun _ ↦ A) w u σ)
      (L (coupledState (fun _ ↦ H) (fun _ ↦ A) w s σ)) s := fun s ↦
    hasDerivAt_coupledState (H := fun _ ↦ H) (A := fun _ ↦ A) continuous_const continuous_const
      w σ s
  have h0 : blockDiag (fun k ↦ P_k k 0) = coupledState (fun _ ↦ H) (fun _ ↦ A) w 0 σ := by
    rw [coupledState_zero, kronecker_diagonal_eq_blockDiag]
    congr 1; funext k
    dsimp only [P_k, I_k, U]
    simp only [unitaryPropagator_zero, conjTranspose_one, Matrix.one_mul,
      intervalIntegral.integral_same, add_zero, mul_zero, Real.exp_zero, mul_one,
      real_smul_eq_ofReal_smul]
  have hB_eq : blockDiag (fun k ↦ P_k k t) = coupledState (fun _ ↦ H) (fun _ ↦ A) w t σ :=
    congrFun ((continuous_const (y := L)).eq_of_hasDerivAt_clm_apply hB_deriv hC_deriv h0) t
  rw [simChannel_apply, ← hB_eq, partialTraceRight_blockDiag, hsum_P t]

/-- **Density-matrix preservation of `simChannel` (constant-parameter balanced scheme)**:
for Hermitian `H`, probability weights `w`, `0 ≤ lam`, `0 ≤ t`, and `IsDensityMatrix σ`,
`simChannel ... t σ` is a density matrix. -/
theorem isDensityMatrix_simChannel_const {H : κ → Matrix ι ι ℂ}
    (hHerm : ∀ k, (H k).IsHermitian) {w : κ → ℝ} (hw_nonneg : ∀ k, 0 ≤ w k)
    (hw_sum : ∑ k : κ, w k = 1) {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t)
    {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) :
    IsDensityMatrix (simChannel (fun _ ↦ H) (fun _ ↦ balancedRateMatrix (fun k ↦ lam * w k)) w
      continuous_const continuous_const t σ) := by
  rw [← compilerChannel_exact_eq_simChannel hHerm hw_nonneg hw_sum hlam t σ]
  exact isDensityMatrix_compilerChannelApply (continuous_exactSegChannel H)
    (fun k τ _ ↦ inducedSchattenNorm_exactSegChannel_le 1 hHerm k τ)
    (fun k τ _ ρ hρ ↦ isDensityMatrix_exactChannel continuous_const (fun _ ↦ hHerm k) τ hρ)
    hw_nonneg hw_sum hlam ht hσ

end ExactEquivalence

/-! ### Imperfect elementary gates: perturbation bound `(1 + λ T) ε₁` and Eq. (33) -/

section ImperfectGates

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Term-by-term perturbation bound for `n`-jump terms of two contractive segment families `Φ, Ψ`
differing by at most `ε₁` on `[0, T]`:
`‖T_n(Φ)(t)(σ) - T_n(Ψ)(t)(σ)‖_p ≤ (n + 1) ε₁ e^{-λ t} ((λ t)^n / n!) ‖σ‖_p`. -/
theorem schattenNorm_poissonTerm_sub_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {Φ Ψ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)} {w : κ → ℝ} {lam T ε₁ : ℝ}
    (hΦ_cont : ∀ k σ, Continuous fun τ ↦ Φ k τ σ)
    (hΨ_cont : ∀ k σ, Continuous fun τ ↦ Ψ k τ σ)
    (hΦ_con : ∀ k τ, 0 ≤ τ → inducedSchattenNorm p (Φ k τ) ≤ 1)
    (hΨ_con : ∀ k τ, 0 ≤ τ → inducedSchattenNorm p (Ψ k τ) ≤ 1)
    (hdiff : ∀ k τ, τ ∈ Set.Icc 0 T → inducedSchattenNorm p (Φ k τ - Ψ k τ) ≤ ε₁)
    (hε₁ : 0 ≤ ε₁) (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : κ, w k = 1)
    (hlam : 0 ≤ lam) (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (σ : Matrix ι ι ℂ) :
    schattenNorm p (poissonTerm Φ w lam n t σ - poissonTerm Ψ w lam n t σ) ≤
      ((n + 1 : ℝ) * ε₁) * (Real.exp (-lam * t) * ((lam * t) ^ n / (n.factorial : ℝ))) *
        schattenNorm p σ := by
  have havg_joint : ∀ (Θ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)),
      (∀ k σ, Continuous fun τ ↦ Θ k τ σ) →
      Continuous fun q : ℝ × Matrix ι ι ℂ ↦ avgStep Θ w q.1 q.2 := fun Θ hΘ ↦ by
    have hrew : (fun q : ℝ × Matrix ι ι ℂ ↦ avgStep Θ w q.1 q.2) =
        fun q ↦ ∑ k : κ, (w k : ℂ) • Θ k q.1 q.2 := by
      funext ⟨τ, X⟩; simp
    rw [hrew]
    exact continuous_finset_sum_of_continuous Finset.univ _ fun k _ ↦
      (continuous_uncurry_linearMap (hΘ k)).const_smul (w k : ℂ)
  have havg_diff : ∀ {τ : ℝ}, τ ∈ Set.Icc 0 T → ∀ X : Matrix ι ι ℂ,
      schattenNorm p (avgStep Φ w τ X - avgStep Ψ w τ X) ≤ ε₁ * schattenNorm p X := by
    intro τ hτ X
    have hsub_eq : avgStep Φ w τ X - avgStep Ψ w τ X =
        avgStep (fun k s ↦ Φ k s - Ψ k s) w τ X := by
      simp only [avgStep_apply, LinearMap.sub_apply, smul_sub, Finset.sum_sub_distrib]
    rw [hsub_eq]
    have hle := inducedSchattenNorm_avgStep_le (Φ := fun k s ↦ Φ k s - Ψ k s) p
      hw_nonneg hw_sum hε₁ (fun k ↦ hdiff k τ hτ)
    exact (schattenNorm_apply_le_inducedSchattenNorm p _ X).trans
      (mul_le_mul_of_nonneg_right hle (schattenNorm_nonneg p X))
  induction n generalizing t with
  | zero =>
    simp only [poissonTerm_zero, Nat.cast_zero, zero_add, one_mul, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, mul_one, ← smul_sub, real_smul_eq_ofReal_smul,
      schattenNorm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-lam * t) * schattenNorm p (avgStep Φ w t σ - avgStep Ψ w t σ)
        ≤ Real.exp (-lam * t) * (ε₁ * schattenNorm p σ) :=
          mul_le_mul_of_nonneg_left (havg_diff ht σ) (Real.exp_pos _).le
      _ = ε₁ * Real.exp (-lam * t) * schattenNorm p σ := by ring
  | succ n ih =>
    simp only [poissonTerm_succ]
    have hcΦ : Continuous fun τ ↦ (lam * Real.exp (-lam * (t - τ))) •
        avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).smul
        ((havg_joint Φ hΦ_cont).comp ((continuous_const.sub continuous_id).prodMk
          (continuous_poissonTerm hΦ_cont w lam n σ)))
    have hcΨ : Continuous fun τ ↦ (lam * Real.exp (-lam * (t - τ))) •
        avgStep Ψ w (t - τ) (poissonTerm Ψ w lam n τ σ) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id)))).smul
        ((havg_joint Ψ hΨ_cont).comp ((continuous_const.sub continuous_id).prodMk
          (continuous_poissonTerm hΨ_cont w lam n σ)))
    rw [← intervalIntegral.integral_sub (hcΦ.intervalIntegrable (μ := volume) 0 t)
      (hcΨ.intervalIntegrable (μ := volume) 0 t)]
    have hint := schattenNorm_intervalIntegral_le p (hcΦ.sub hcΨ) ht.1
    have hrhs_cont : Continuous fun τ ↦
        (((n + 2 : ℝ) * ε₁) * Real.exp (-lam * t) * (lam ^ (n + 1) / (n.factorial : ℝ)) *
          schattenNorm p σ) * τ ^ n :=
      continuous_const.mul (continuous_pow n)
    have hmono : ∫ τ in (0 : ℝ)..t, schattenNorm p
          ((lam * Real.exp (-lam * (t - τ))) •
              avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ) -
            (lam * Real.exp (-lam * (t - τ))) •
              avgStep Ψ w (t - τ) (poissonTerm Ψ w lam n τ σ)) ≤
        ∫ τ in (0 : ℝ)..t,
          (((n + 2 : ℝ) * ε₁) * Real.exp (-lam * t) * (lam ^ (n + 1) / (n.factorial : ℝ)) *
            schattenNorm p σ) * τ ^ n := by
      refine intervalIntegral.integral_mono_on ht.1
        (((continuous_schattenNorm p).comp (hcΦ.sub hcΨ)).intervalIntegrable (μ := volume) 0 t)
        (hrhs_cont.intervalIntegrable (μ := volume) 0 t) fun τ hτ ↦ ?_
      have hsc_nn : 0 ≤ lam * Real.exp (-lam * (t - τ)) := mul_nonneg hlam (Real.exp_pos _).le
      have hsub_mem : t - τ ∈ Set.Icc 0 T := ⟨sub_nonneg.mpr hτ.2, by linarith [hτ.1, ht.2]⟩
      have hτ_mem : τ ∈ Set.Icc 0 T := ⟨hτ.1, hτ.2.trans ht.2⟩
      rw [← smul_sub, real_smul_eq_ofReal_smul, schattenNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg hsc_nn]
      have hsplit_mat : avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ) -
            avgStep Ψ w (t - τ) (poissonTerm Ψ w lam n τ σ) =
          (avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ) -
            avgStep Ψ w (t - τ) (poissonTerm Φ w lam n τ σ)) +
          avgStep Ψ w (t - τ) (poissonTerm Φ w lam n τ σ - poissonTerm Ψ w lam n τ σ) := by
        rw [map_sub]; abel
      have h1 : schattenNorm p (avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ) -
            avgStep Ψ w (t - τ) (poissonTerm Φ w lam n τ σ)) ≤
          ε₁ * (Real.exp (-lam * τ) * ((lam * τ) ^ n / (n.factorial : ℝ)) * schattenNorm p σ) :=
        (havg_diff hsub_mem _).trans (mul_le_mul_of_nonneg_left
          (schattenNorm_poissonTerm_le p hΦ_cont hΦ_con hw_nonneg hw_sum hlam n hτ.1 σ) hε₁)
      have h2 : schattenNorm p (avgStep Ψ w (t - τ)
            (poissonTerm Φ w lam n τ σ - poissonTerm Ψ w lam n τ σ)) ≤
          ((n + 1 : ℝ) * ε₁) * (Real.exp (-lam * τ) * ((lam * τ) ^ n / (n.factorial : ℝ))) *
            schattenNorm p σ := by
        have hΨ_le := inducedSchattenNorm_avgStep_le p hw_nonneg hw_sum zero_le_one
          (fun k ↦ hΨ_con k (t - τ) hsub_mem.1)
        have hstep : schattenNorm p (avgStep Ψ w (t - τ)
              (poissonTerm Φ w lam n τ σ - poissonTerm Ψ w lam n τ σ)) ≤
            schattenNorm p (poissonTerm Φ w lam n τ σ - poissonTerm Ψ w lam n τ σ) := by
          let D_n : Matrix ι ι ℂ := poissonTerm Φ w lam n τ σ - poissonTerm Ψ w lam n τ σ
          have h := (schattenNorm_apply_le_inducedSchattenNorm p (avgStep Ψ w (t - τ)) D_n).trans
            (mul_le_mul_of_nonneg_right hΨ_le (schattenNorm_nonneg p D_n))
          rwa [one_mul] at h
        exact hstep.trans (ih hτ_mem)
      have htri : schattenNorm p (avgStep Φ w (t - τ) (poissonTerm Φ w lam n τ σ) -
            avgStep Ψ w (t - τ) (poissonTerm Ψ w lam n τ σ)) ≤
          ((n + 2 : ℝ) * ε₁) * (Real.exp (-lam * τ) * ((lam * τ) ^ n / (n.factorial : ℝ))) *
            schattenNorm p σ := by
        rw [hsplit_mat]
        refine (schattenNorm_add_le p _ _).trans ((add_le_add h1 h2).trans_eq ?_)
        ring
      refine (mul_le_mul_of_nonneg_left htri hsc_nn).trans_eq ?_
      have hexp : Real.exp (-lam * (t - τ)) * Real.exp (-lam * τ) = Real.exp (-lam * t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [mul_pow, pow_succ]
      calc lam * Real.exp (-lam * (t - τ)) *
            (((n + 2 : ℝ) * ε₁) * (Real.exp (-lam * τ) * (lam ^ n * τ ^ n / (n.factorial : ℝ))) *
              schattenNorm p σ)
          = (Real.exp (-lam * (t - τ)) * Real.exp (-lam * τ)) *
              (((n + 2 : ℝ) * ε₁) * (lam ^ n * lam / (n.factorial : ℝ)) * schattenNorm p σ *
                τ ^ n) := by ring
        _ = ((n + 2 : ℝ) * ε₁) * Real.exp (-lam * t) * (lam ^ n * lam / (n.factorial : ℝ)) *
              schattenNorm p σ * τ ^ n := by rw [hexp]; ring
    calc schattenNorm p _
        ≤ ∫ τ in (0 : ℝ)..t,
            (((n + 2 : ℝ) * ε₁) * Real.exp (-lam * t) * (lam ^ (n + 1) / (n.factorial : ℝ)) *
              schattenNorm p σ) * τ ^ n := hint.trans hmono
      _ = (((n + 2 : ℝ) * ε₁) * Real.exp (-lam * t) * (lam ^ (n + 1) / (n.factorial : ℝ)) *
            schattenNorm p σ) * ∫ τ in (0 : ℝ)..t, τ ^ n :=
            intervalIntegral.integral_const_mul _ _
      _ = (((n + 2 : ℝ) * ε₁) * Real.exp (-lam * t) * (lam ^ (n + 1) / (n.factorial : ℝ)) *
            schattenNorm p σ) * (t ^ (n + 1) / (n + 1 : ℝ)) := by
            rw [integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
      _ = (((n + 1 : ℕ) + 1 : ℝ) * ε₁) *
            (Real.exp (-lam * t) * ((lam * t) ^ (n + 1) / ((n + 1).factorial : ℝ))) *
            schattenNorm p σ := by
            rw [Nat.factorial_succ, mul_pow]
            push_cast
            have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
            have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
            field_simp [h1, h2]
            ring

/-- **Imperfect-gate perturbation bound for Algorithm 1**:
if contractive segment channels `Φ, Ψ` satisfy `‖Φ_k(τ) - Ψ_k(τ)‖_{p → p} ≤ ε₁` on `[0, T]`, then
`‖compilerChannel Φ w λ T - compilerChannel Ψ w λ T‖_{p → p} ≤ (1 + λ T) ε₁`. -/
theorem inducedSchattenNorm_compilerChannel_sub_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {Φ Ψ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)} {w : κ → ℝ} {lam T ε₁ : ℝ}
    (hΦ_cont : ∀ k σ, Continuous fun τ ↦ Φ k τ σ)
    (hΨ_cont : ∀ k σ, Continuous fun τ ↦ Ψ k τ σ)
    (hΦ_con : ∀ k τ, 0 ≤ τ → inducedSchattenNorm p (Φ k τ) ≤ 1)
    (hΨ_con : ∀ k τ, 0 ≤ τ → inducedSchattenNorm p (Ψ k τ) ≤ 1)
    (hdiff : ∀ k τ, τ ∈ Set.Icc 0 T → inducedSchattenNorm p (Φ k τ - Ψ k τ) ≤ ε₁)
    (hε₁ : 0 ≤ ε₁) (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : κ, w k = 1)
    (hlam : 0 ≤ lam) (hT : 0 ≤ T) :
    inducedSchattenNorm p
      (compilerChannel p Φ w lam T hΦ_cont hΦ_con hw_nonneg hw_sum hlam hT -
        compilerChannel p Ψ w lam T hΨ_cont hΨ_con hw_nonneg hw_sum hlam hT) ≤
      (1 + lam * T) * ε₁ := by
  rw [inducedSchattenNorm_le_iff p _ (mul_nonneg (by positivity) hε₁)]
  intro σ
  have hsumΦ := summable_poissonTerm p hΦ_cont hΦ_con hw_nonneg hw_sum hlam hT σ
  have hsumΨ := summable_poissonTerm p hΨ_cont hΨ_con hw_nonneg hw_sum hlam hT σ
  have hsub_eq : (compilerChannel p Φ w lam T hΦ_cont hΦ_con hw_nonneg hw_sum hlam hT -
        compilerChannel p Ψ w lam T hΨ_cont hΨ_con hw_nonneg hw_sum hlam hT) σ =
      ∑' n, (poissonTerm Φ w lam n T σ - poissonTerm Ψ w lam n T σ) := by
    simp only [LinearMap.sub_apply, compilerChannel_apply, compilerChannelApply_eq_tsum]
    exact (hsumΦ.tsum_sub hsumΨ).symm
  rw [hsub_eq]
  let D : ℕ → Matrix ι ι ℂ := fun n ↦ poissonTerm Φ w lam n T σ - poissonTerm Ψ w lam n T σ
  let b : ℕ → ℝ := fun n ↦
    ((n + 1 : ℝ) * ε₁) * (Real.exp (-lam * T) * ((lam * T) ^ n / (n.factorial : ℝ))) *
      schattenNorm p σ
  have hb_hasSum : HasSum b ((1 + lam * T) * ε₁ * schattenNorm p σ) := by
    have h := (hasSum_poisson_succ (lam * T)).mul_right (ε₁ * schattenNorm p σ)
    rw [← mul_assoc] at h
    refine h.congr_fun fun n ↦ ?_
    dsimp only [b]; rw [neg_mul]; ring
  have hD_sum : Summable D := hsumΦ.sub hsumΨ
  have htend_lhs : Tendsto (fun N ↦ schattenNorm p (∑ n ∈ Finset.range N, D n))
      atTop (𝓝 (schattenNorm p (∑' n, D n))) :=
    ((continuous_schattenNorm p).tendsto _).comp hD_sum.hasSum.tendsto_sum_nat
  have htend_rhs : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, b n)
      atTop (𝓝 ((1 + lam * T) * ε₁ * schattenNorm p σ)) := hb_hasSum.tendsto_sum_nat
  refine le_of_tendsto_of_tendsto htend_lhs htend_rhs (Eventually.of_forall fun N ↦ ?_)
  calc schattenNorm p (∑ n ∈ Finset.range N, D n)
      ≤ ∑ n ∈ Finset.range N, schattenNorm p (D n) := schattenNorm_sum_le p _ _
    _ ≤ ∑ n ∈ Finset.range N, b n := Finset.sum_le_sum fun n _ ↦
        schattenNorm_poissonTerm_sub_le p hΦ_cont hΨ_cont hΦ_con hΨ_con hdiff hε₁
          hw_nonneg hw_sum hlam n ⟨hT, le_rfl⟩ σ

/-- **Combined imperfect-gate simulation error bound** (Section 5.2, `main.tex:477`):
for constant Hermitian `H` with `‖H k‖ ≤ C` (`0 < C`), `0 < T`, `2 C < λ`, probability weights `w`,
and any continuous 1-norm-contractive imperfect-gate family `Ψ` with segment error `≤ ε₁` on
`[0, T]`,
`‖E_T - S̃_T‖_{1 → 1} < 8 C² T / (λ - 2 C) + (1 + λ T) ε₁`. -/
theorem inducedSchattenNorm_one_exact_sub_imperfect_lt
    {H : κ → Matrix ι ι ℂ} (hHerm : ∀ k, (H k).IsHermitian)
    {w : κ → ℝ} (hw_nonneg : ∀ k, 0 ≤ w k) (hw_sum : ∑ k : κ, w k = 1)
    {C lam T ε₁ : ℝ} (hC : 0 < C) (hH_le : ∀ k, ‖H k‖ ≤ C)
    (hT : 0 < T) (hlam : 2 * C < lam) (hε₁ : 0 ≤ ε₁)
    {Ψ : κ → ℝ → (Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ)}
    (hΨ_cont : ∀ k σ, Continuous fun τ ↦ Ψ k τ σ)
    (hΨ_con : ∀ k τ, 0 ≤ τ → inducedSchattenNorm 1 (Ψ k τ) ≤ 1)
    (hdiff : ∀ k τ, τ ∈ Set.Icc 0 T →
      inducedSchattenNorm 1 (exactSegChannel H k τ - Ψ k τ) ≤ ε₁) :
    have hlam_nn : 0 ≤ lam := by linarith
    inducedSchattenNorm 1
      (exactChannel (fun _ ↦ targetHam w H) T -
        compilerChannel 1 Ψ w lam T hΨ_cont hΨ_con hw_nonneg hw_sum hlam_nn hT.le) <
      8 * C ^ 2 * T / (lam - 2 * C) + (1 + lam * T) * ε₁ := by
  classical
  intro hlam_nn
  let A : ℝ → Matrix κ κ ℝ := fun _ ↦ balancedRateMatrix (fun k ↦ lam * w k)
  let S_exact := compilerChannel 1 (exactSegChannel H) w lam T
    (continuous_exactSegChannel H) (fun k τ _ ↦ inducedSchattenNorm_exactSegChannel_le 1 hHerm k τ)
    hw_nonneg hw_sum hlam_nn hT.le
  let S_imp := compilerChannel 1 Ψ w lam T hΨ_cont hΨ_con hw_nonneg hw_sum hlam_nn hT.le
  have hS_eq : S_exact = simChannel (fun _ ↦ H) A w continuous_const continuous_const T := by
    ext σ i j
    simp only [S_exact, compilerChannel_apply]
    have h := compilerChannel_exact_eq_simChannel hHerm hw_nonneg hw_sum hlam_nn T σ
    exact congrFun (congrFun h i) j
  have hsplit : exactChannel (fun _ ↦ targetHam w H) T - S_imp =
      (exactChannel (fun _ ↦ targetHam w H) T - S_exact) + (S_exact - S_imp) := by
    ext σ i j; simp
  rw [hsplit]
  have htri := inducedSchattenNorm_add_le 1
    (exactChannel (fun _ ↦ targetHam w H) T - S_exact) (S_exact - S_imp)
  have h1 : inducedSchattenNorm 1 (exactChannel (fun _ ↦ targetHam w H) T - S_exact) <
      8 * C ^ 2 * T / (lam - 2 * C) := by
    rw [hS_eq]
    exact inducedSchattenNorm_one_exact_sub_sim_lt hHerm hw_nonneg hw_sum hC hH_le hT hlam
  have h2 : inducedSchattenNorm 1 (S_exact - S_imp) ≤ (1 + lam * T) * ε₁ :=
    inducedSchattenNorm_compilerChannel_sub_le 1 (continuous_exactSegChannel H) hΨ_cont
      (fun k τ _ ↦ inducedSchattenNorm_exactSegChannel_le 1 hHerm k τ) hΨ_con hdiff hε₁
      hw_nonneg hw_sum hlam_nn hT.le
  exact htri.trans_lt (add_lt_add_of_lt_of_le h1 h2)

end ImperfectGates

end Papers.arxiv_2411_06485
