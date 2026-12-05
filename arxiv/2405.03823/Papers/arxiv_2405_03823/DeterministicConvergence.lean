module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Lotito, Miriam Aquaro, Chiara
   Marullo, "Learning in Associative Networks through Pavlovian Dynamics", arXiv:2405.03823
   (v1), https://arxiv.org/abs/2405.03823. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2405_03823.Defs
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Deterministic Continuous and Discrete Pavlovian Convergence

Formalization of Sec. `\ref{sec:continuous}`, Sec. `\ref{sec:discrete}`, and App. `\ref{sec:appB}`
of Lotito–Aquaro–Marullo (`arXiv:2405.03823v1`), with Case-1 repairs and counterexamples (lines
316, 775, 788, 811, and 817). Main results: `pavlovContinuousSol`, `pavlovContinuousSol_unique`,
`pavlovContinuousSol_tendsto`, `singlePattern_steadyState_tendsto_hebb`,
`temporalAverage_piecewise_aligned`, `temporalAverage_uniform_tendsto_hebb`,
`discreteSynapseSeq_const_tendsto`, `kPattern_cycle_eq`, `kPattern_phase_tendsto`,
`kPattern_cesaro_tendsto`, `twoPattern_even_tendsto`, `twoPattern_odd_tendsto`,
`twoPattern_phaseAverage_eq`, `twoPattern_cesaro_tendsto`, `deterministicConvergence_nonvacuous`.
-/

namespace Papers.arxiv_2405_03823

open Filter Finset MeasureTheory
open scoped Topology

public section
noncomputable section

section PrivateHelpers
private theorem mul_sum_one_sub_pow (ε : ℝ) (n : ℕ) :
    ε * ∑ k ∈ Finset.range n, (1 - ε) ^ k = 1 - (1 - ε) ^ n := by
  induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
private theorem abs_one_sub_lt_one_iff {ε : ℝ} : |1 - ε| < 1 ↔ 0 < ε ∧ ε < 2 := by
  rw [abs_lt]; constructor <;> intro h <;> constructor <;> linarith
private theorem one_sub_pow_ne_one_of_abs_lt_one {K : ℕ} (hK : 0 < K) {ε : ℝ}
    (hε : |1 - ε| < 1) : 1 - (1 - ε) ^ K ≠ 0 := fun hz ↦ by
  have hpow : |(1 - ε) ^ K| < 1 := by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hε hK.ne'
  rw [show (1 - ε) ^ K = 1 by linarith, abs_one] at hpow; exact lt_irrefl _ hpow
private theorem tendsto_sum_real {ι α : Type*} (s : Finset ι) (l : Filter α)
    (f : ι → α → ℝ) (g : ι → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih => simpa [Finset.sum_insert ha] using
      (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))
private theorem integral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    ∫ x, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x, f i x := by classical
  suffices h : Integrable (fun x ↦ ∑ i ∈ s, f i x) volume ∧
      ∫ x, (∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x, f i x from h.2
  induction s using Finset.induction_on with
  | empty => exact ⟨integrable_zero _ _ _, by simp⟩
  | insert a s ha ih =>
    have hfa := hf a (mem_insert_self a s); have ih' := ih fun i hi ↦ hf i (mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact ⟨hfa.add ih'.1, by rw [MeasureTheory.integral_add hfa ih'.1, ih'.2]⟩
private theorem one_sub_pow_mul_tendsto_zero {K : ℕ} (hK : 0 < K) {ε : ℝ} (hε : |1 - ε| < 1) :
    Tendsto (fun n : ℕ ↦ (1 - ε) ^ (K * n)) atTop (𝓝 0) := by
  simpa [pow_mul] using tendsto_pow_atTop_nhds_zero_of_abs_lt_one (r := (1 - ε) ^ K)
    (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hε hK.ne')
private theorem sum_one_sub_mul_pow_tendsto {K : ℕ} (hK : 0 < K) {ε : ℝ} (hε : |1 - ε| < 1) :
    Tendsto (fun n : ℕ ↦ ∑ η ∈ Finset.range n, (1 - ε) ^ (K * η))
      atTop (𝓝 (1 / (1 - (1 - ε) ^ K))) := by
  have heq : ∀ n : ℕ, ∑ η ∈ Finset.range n, (1 - ε) ^ (K * η) =
      (1 - (1 - ε) ^ (K * n)) / (1 - (1 - ε) ^ K) := fun n ↦
    eq_div_of_mul_eq (one_sub_pow_ne_one_of_abs_lt_one hK hε) (by
      have h := mul_sum_one_sub_pow (1 - (1 - ε) ^ K) n
      rw [show 1 - (1 - (1 - ε) ^ K) = (1 - ε) ^ K by ring, mul_comm] at h
      simpa [← pow_mul] using h)
  simpa [heq] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (one_sub_pow_mul_tendsto_zero hK hε)).div_const _
private theorem sum_range_mul_blocks {K : ℕ} (u : ℕ → ℝ) (q : ℕ) :
    ∑ n ∈ Finset.range (K * q), u n = ∑ m ∈ Finset.range q, ∑ r : Fin K, u (K * m + r.1) := by
  induction q with | zero => simp | succ q ih =>
    rw [mul_add, mul_one, Finset.sum_range_add, ih, Finset.sum_range_succ,
      ← Fin.sum_univ_eq_sum_range (fun j ↦ u (K * q + j)) K]
private theorem periodic_cesaro_tendsto {K : ℕ} (hK : 0 < K) {u : ℕ → ℝ} {L : Fin K → ℝ}
    (hL : ∀ r : Fin K, Tendsto (fun n ↦ u (K * n + r.1)) atTop (𝓝 (L r))) :
    Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, u n)
      atTop (𝓝 ((1 / (K : ℝ)) * ∑ r : Fin K, L r)) := by
  have hdivK : Tendsto (fun M : ℕ ↦ M / K) atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    ⟨K * b, fun M hM ↦ (Nat.le_div_iff_mul_le hK).mpr (by linarith)⟩
  have hlow : Tendsto (fun M : ℕ ↦ (1 : ℝ) - (K : ℝ) / (M : ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (K : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  have hratio : Tendsto (fun M : ℕ ↦ ((K : ℝ) * ((M / K : ℕ) : ℝ)) / (M : ℝ)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [Filter.eventually_ge_atTop K] with M hM
    · rw [sub_le_iff_le_add, ← add_div,
        le_div_iff₀ (Nat.cast_pos.mpr (lt_of_lt_of_le hK hM)), one_mul]
      exact_mod_cast (by have := Nat.div_add_mod M K; have := Nat.mod_lt M hK; omega :
        M ≤ K * (M / K) + K)
    · exact (div_le_one (Nat.cast_pos.mpr (lt_of_lt_of_le hK hM))).mpr
        (by exact_mod_cast Nat.mul_div_le M K)
  have htail_bd : Tendsto (fun M : ℕ ↦ ∑ r : Fin K, (M : ℝ)⁻¹ * |u (K * (M / K) + r.1)|)
      atTop (𝓝 0) := by
    simpa using tendsto_sum_real Finset.univ atTop _ (fun _ ↦ 0) fun r _ ↦ by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul
        ((hL r).abs.comp hdivK)
  have htail_lim : Tendsto (fun M : ℕ ↦
      (M : ℝ)⁻¹ * ∑ j ∈ Finset.range (M % K), u (K * (M / K) + j)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun M ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_inv, Nat.abs_cast, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
        (inv_nonneg.mpr (Nat.cast_nonneg M))
      have h := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j ↦ |u (K * (M / K) + j)|)
        (Finset.range_mono (Nat.mod_lt M hK).le) fun _ _ _ ↦ abs_nonneg _
      rwa [← Fin.sum_univ_eq_sum_range (fun j ↦ |u (K * (M / K) + j)|) K] at h) htail_bd
  have hdecomp : (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, u n) =ᶠ[atTop] fun M ↦
      (((K : ℝ) * ((M / K : ℕ) : ℝ)) / (M : ℝ) * (1 / (K : ℝ))) *
        (((M / K : ℕ) : ℝ)⁻¹ * ∑ m ∈ Finset.range (M / K), ∑ r : Fin K, u (K * m + r.1)) +
        (M : ℝ)⁻¹ * ∑ j ∈ Finset.range (M % K), u (K * (M / K) + j) := by
    filter_upwards [Filter.eventually_ge_atTop K] with M hM
    rw [show ∑ n ∈ Finset.range M, u n = (∑ m ∈ Finset.range (M / K), ∑ r : Fin K,
        u (K * m + r.1)) + ∑ j ∈ Finset.range (M % K), u (K * (M / K) + j) by
      conv_lhs => rw [(Nat.div_add_mod M K).symm, Finset.sum_range_add, sum_range_mul_blocks],
      mul_add]; congr 1
    field_simp [Nat.cast_ne_zero.mpr (Nat.div_pos hM hK).ne', Nat.cast_ne_zero.mpr hK.ne']
  simpa using (((hratio.mul_const (1 / (K : ℝ))).mul ((tendsto_sum_real Finset.univ _ _ L
    fun r _ ↦ hL r).cesaro.comp hdivK)).add htail_lim).congr' hdecomp.symm
end PrivateHelpers

section ContinuousConvergence
/-- Exact solution `J(t) = (J₀ - c) * exp (-t / τ') + c` of the constant-forcing synaptic ODE. -/
def pavlovContinuousSol (τ' J₀ c t : ℝ) : ℝ := (J₀ - c) * Real.exp (-t / τ') + c
/-- Function-level unfolding of `pavlovContinuousSol`. -/
theorem pavlovContinuousSol_def (τ' J₀ c : ℝ) :
    pavlovContinuousSol τ' J₀ c = fun t ↦ (J₀ - c) * Real.exp (-t / τ') + c := by rfl
/-- Evaluation of `pavlovContinuousSol`. -/
@[simp, grind =] theorem pavlovContinuousSol_apply (τ' J₀ c t : ℝ) :
    pavlovContinuousSol τ' J₀ c t = (J₀ - c) * Real.exp (-t / τ') + c := by rfl
/-- Initial value of `pavlovContinuousSol` at `t = 0`. -/
theorem pavlovContinuousSol_zero (τ' J₀ c : ℝ) :
    pavlovContinuousSol τ' J₀ c 0 = J₀ := by simp
/-- Steady-state characterization of the continuous-time synaptic ODE right-hand side. -/
theorem pavlovSynapseRhs_eq_zero_iff {τ' β σᵢ σⱼ Jᵢⱼ : ℝ} (hτ' : τ' ≠ 0) :
    pavlovSynapseRhs τ' β σᵢ σⱼ Jᵢⱼ = 0 ↔ Jᵢⱼ = σᵢ * σⱼ * Real.tanh β := by
  rw [pavlovSynapseRhs_def, show -(1 / τ') * Jᵢⱼ + (1 / τ') * (σᵢ * σⱼ * Real.tanh β) =
    (-(Jᵢⱼ - σᵢ * σⱼ * Real.tanh β)) / τ' by ring, div_eq_zero_iff]
  exact ⟨fun h ↦ h.elim (fun _ ↦ by linarith) (absurd · hτ'), fun h ↦ Or.inl (by linarith)⟩
/-- `pavlovContinuousSol τ' J₀ c` satisfies `J'(t) = -(1 / τ') * J(t) + c / τ'` everywhere. -/
theorem pavlovContinuousSol_hasDerivAt (τ' J₀ c t : ℝ) :
    HasDerivAt (pavlovContinuousSol τ' J₀ c)
      (-(1 / τ') * pavlovContinuousSol τ' J₀ c t + c / τ') t := by
  convert (((by simpa [neg_div] using (hasDerivAt_id t).neg.div_const τ' :
    HasDerivAt (fun s : ℝ ↦ -s / τ') (-(1 / τ')) t).exp.const_mul (J₀ - c)).add_const c)
    using 1 <;> [exact pavlovContinuousSol_def τ' J₀ c;
      (rw [pavlovContinuousSol_apply]; ring)]
/-- Specialization of `pavlovContinuousSol_hasDerivAt` to `pavlovSynapseRhs`. -/
theorem pavlovContinuousSol_hasDerivAt_rhs (τ' β σᵢ σⱼ J₀ t : ℝ) :
    HasDerivAt (pavlovContinuousSol τ' J₀ (σᵢ * σⱼ * Real.tanh β))
      (pavlovSynapseRhs τ' β σᵢ σⱼ
        (pavlovContinuousSol τ' J₀ (σᵢ * σⱼ * Real.tanh β) t)) t := by
  convert pavlovContinuousSol_hasDerivAt τ' J₀ (σᵢ * σⱼ * Real.tanh β) t using 1
  rw [pavlovSynapseRhs_def]; ring
/-- Uniqueness of solutions to the continuous-time constant-forcing synaptic ODE. -/
theorem pavlovContinuousSol_unique (τ' : ℝ) {J₀ c : ℝ} {J : ℝ → ℝ}
    (hJ : ∀ t, HasDerivAt J (-(1 / τ') * J t + c / τ') t) (h0 : J 0 = J₀) (t : ℝ) :
    J t = pavlovContinuousSol τ' J₀ c t := by
  have hg : ∀ s, HasDerivAt (fun s ↦ (J s - c) * Real.exp (s / τ')) 0 s := fun s ↦ by
    convert ((hJ s).sub_const c).mul (by simpa using (hasDerivAt_id s).div_const τ' :
      HasDerivAt (fun x : ℝ ↦ x / τ') (1 / τ') s).exp using 1; ring
  have hconst : (J t - c) * Real.exp (t / τ') = J₀ - c := by
    simpa [h0] using is_const_of_deriv_eq_zero
      (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  rw [pavlovContinuousSol_apply, ← hconst, mul_assoc, ← Real.exp_add,
    show t / τ' + -t / τ' = 0 by ring, Real.exp_zero]; ring
/-- Exponential convergence of `pavlovContinuousSol` to `c` as `t → ∞` for `0 < τ'`. -/
theorem pavlovContinuousSol_tendsto {τ' : ℝ} (hτ' : 0 < τ') (J₀ c : ℝ) :
    Tendsto (pavlovContinuousSol τ' J₀ c) atTop (𝓝 c) := by
  simpa [pavlovContinuousSol_def, div_eq_mul_inv] using ((Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.atBot_mul_const (inv_pos.mpr hτ'))).const_mul (J₀ - c)).add_const c
/-- Low-temperature (`β → ∞`) limit of the clamped steady state `s * tanh β` to `s`. -/
theorem singlePattern_steadyState_tendsto_hebb (s : ℝ) :
    Tendsto (fun β ↦ s * Real.tanh β) atTop (𝓝 s) := by
  simpa using Real.tendsto_tanh_atTop.const_mul s
/-- For `K = 1`, `ξ¹_i ξ¹_j tanh β` converges to `hebbKernel ξ i j` as `β → ∞`. -/
theorem singlePattern_steadyState_tendsto_hebbKernel {N : ℕ} (ξ : Fin 1 → Fin N → ℝ)
    (i j : Fin N) :
    Tendsto (fun β ↦ ξ 0 i * ξ 0 j * Real.tanh β) atTop (𝓝 (hebbKernel ξ i j)) := by
  simpa [hebbKernel_apply] using singlePattern_steadyState_tendsto_hebb (ξ 0 i * ξ 0 j)
/-- Temporal average over `[t - τstar, t]` on a measurable partition of durations `p μ`. -/
theorem temporalAverage_piecewise_aligned {N K : ℕ} {t τstar : ℝ} (hτ : 0 < τstar)
    {A : Fin K → Set ℝ} (hAm : ∀ μ, MeasurableSet (A μ))
    (hAd : Pairwise (fun μ ν ↦ Disjoint (A μ) (A ν))) (hAu : ⋃ μ, A μ = Set.Ioc (t - τstar) t)
    {p : Fin K → ℝ} (hp : ∀ μ, volume.real (A μ) = p μ * τstar) {σ : Fin N → ℝ → ℝ}
    {ξ : Fin K → Fin N → ℝ} {i j : Fin N}
    (halign : ∀ μ, ∀ s ∈ A μ, σ i s * σ j s = ξ μ i * ξ μ j) (β : ℝ) :
    τstar⁻¹ * ∫ s in (t - τstar)..t, σ i s * σ j s * Real.tanh β =
      weightedHebbKernel p ξ i j * Real.tanh β := by
  let f : Fin K → ℝ → ℝ := fun μ ↦ Set.indicator (A μ) (fun _ ↦ ξ μ i * ξ μ j * Real.tanh β)
  have hind_eq : Set.indicator (Set.Ioc (t - τstar) t)
      (fun s ↦ σ i s * σ j s * Real.tanh β) = fun s ↦ ∑ μ : Fin K, f μ s := funext fun s ↦ by
    by_cases hs : s ∈ Set.Ioc (t - τstar) t
    · rcases Set.mem_iUnion.mp (hAu ▸ hs) with ⟨μ₀, hμ₀⟩
      rw [Set.indicator_of_mem hs, halign μ₀ s hμ₀, Finset.sum_eq_single μ₀
        (fun ν _ hne ↦ Set.indicator_of_notMem (fun hν ↦ (hAd hne).le_bot ⟨hν, hμ₀⟩) _)
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]; rw [Set.indicator_of_mem hμ₀]
    · rw [Set.indicator_of_notMem (M := ℝ) hs _]; exact Eq.symm (Finset.sum_eq_zero fun μ _ ↦
        Set.indicator_of_notMem (fun hμ ↦ hs (hAu ▸ Set.mem_iUnion.mpr ⟨μ, hμ⟩)) _)
  have hint (μ : Fin K) : ∫ s, f μ s = p μ * τstar * (ξ μ i * ξ μ j * Real.tanh β) := by
    rw [integral_indicator (hAm μ), setIntegral_const, smul_eq_mul, hp]
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_indicator measurableSet_Ioc,
    hind_eq, integral_finset_sum_real _ f fun μ _ ↦ (integrable_indicator_iff (hAm μ)).mpr
      (integrableOn_const ((measure_mono (hAu ▸ Set.subset_iUnion A μ)).trans_lt (by simp)).ne)]
  simp_rw [hint, weightedHebbKernel_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_; field_simp [hτ.ne']
/-- Relative alignment durations `p μ` of a measurable partition of `(t - τstar, t]` sum to 1. -/
theorem temporalAverage_weights_sum_eq_one {K : ℕ} {t τstar : ℝ} (hτ : 0 < τstar)
    {A : Fin K → Set ℝ} (hAm : ∀ μ, MeasurableSet (A μ))
    (hAd : Pairwise (fun μ ν ↦ Disjoint (A μ) (A ν))) (hAu : ⋃ μ, A μ = Set.Ioc (t - τstar) t)
    {p : Fin K → ℝ} (hp : ∀ μ, volume.real (A μ) = p μ * τstar) : ∑ μ : Fin K, p μ = 1 := by
  have hreal := MeasureTheory.measureReal_biUnion_finset (μ := volume) (s := Finset.univ)
    (fun μ _ ν _ hne ↦ hAd hne) (fun μ _ ↦ hAm μ) fun μ _ ↦
      ne_of_lt (lt_of_le_of_lt (measure_mono (hAu ▸ Set.subset_iUnion A μ)) (by simp))
  simp only [Finset.mem_univ, Set.iUnion_true, hp] at hreal
  rw [hAu, Real.volume_real_Ioc, show t - (t - τstar) = τstar by ring, max_eq_left hτ.le,
    ← Finset.sum_mul] at hreal
  exact mul_right_cancel₀ hτ.ne' (by rw [one_mul, ← hreal])
/-- Under uniform weights `p μ = 1 / K`, the temporal average tends to `hebbKernel ξ i j`. -/
theorem temporalAverage_uniform_tendsto_hebb {N K : ℕ} {t τstar : ℝ} (hτ : 0 < τstar)
    {A : Fin K → Set ℝ} (hAm : ∀ μ, MeasurableSet (A μ))
    (hAd : Pairwise (fun μ ν ↦ Disjoint (A μ) (A ν))) (hAu : ⋃ μ, A μ = Set.Ioc (t - τstar) t)
    (hp : ∀ μ, volume.real (A μ) = (1 / (K : ℝ)) * τstar) {σ : Fin N → ℝ → ℝ}
    {ξ : Fin K → Fin N → ℝ} {i j : Fin N}
    (halign : ∀ μ, ∀ s ∈ A μ, σ i s * σ j s = ξ μ i * ξ μ j) :
    Tendsto (fun β ↦ τstar⁻¹ * ∫ s in (t - τstar)..t, σ i s * σ j s * Real.tanh β)
      atTop (𝓝 (hebbKernel ξ i j)) := by
  have h : ∀ β, τstar⁻¹ * ∫ s in (t - τstar)..t, σ i s * σ j s * Real.tanh β =
      hebbKernel ξ i j * Real.tanh β := fun β ↦ by
    rw [temporalAverage_piecewise_aligned hτ hAm hAd hAu hp halign β, weightedHebbKernel_apply,
      hebbKernel_apply, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun μ _ ↦ by ring
  simpa only [h] using singlePattern_steadyState_tendsto_hebb (hebbKernel ξ i j)
end ContinuousConvergence

section DiscreteSinglePattern
/-- Closed-form geometric sum expansion for `discreteSynapseSeq` with constant forcing `c`. -/
theorem discreteSynapseSeq_const_eq (ε c J₀ : ℝ) (n : ℕ) :
    discreteSynapseSeq ε (fun _ ↦ c) J₀ n =
      (1 - ε) ^ n * J₀ + ε * c * ∑ k ∈ Finset.range n, (1 - ε) ^ k := by
  induction n with | zero => simp | succ n ih =>
    rw [discreteSynapseSeq_succ, ih, Finset.sum_range_succ', pow_zero,
      (Finset.sum_congr rfl fun k _ ↦ pow_succ' (1 - ε) k).trans (Finset.mul_sum _ _ _).symm]
    ring
/-- Step-`n + 1` form of `discreteSynapseSeq_const_eq`, correcting exponent `n` to `n + 1`. -/
theorem discreteSynapseSeq_const_succ_eq (ε c J₀ : ℝ) (n : ℕ) :
    discreteSynapseSeq ε (fun _ ↦ c) J₀ (n + 1) =
      (1 - ε) ^ (n + 1) * J₀ + ε * c * ∑ k ∈ Finset.range (n + 1), (1 - ε) ^ k :=
  discreteSynapseSeq_const_eq ε c J₀ (n + 1)
/-- Closed-form exponential decay toward `c` for constant-forcing discrete synaptic updates. -/
theorem discreteSynapseSeq_const_closedForm (ε c J₀ : ℝ) (n : ℕ) :
    discreteSynapseSeq ε (fun _ ↦ c) J₀ n = (1 - ε) ^ n * (J₀ - c) + c := by
  rw [discreteSynapseSeq_const_eq, show ε * c * ∑ k ∈ Finset.range n, (1 - ε) ^ k =
    c * (ε * ∑ k ∈ Finset.range n, (1 - ε) ^ k) by ring, mul_sum_one_sub_pow]; ring
/-- Discrepancy between step `n + 1` and the literal source expression with `(1 - ε)^n * J₀`. -/
theorem singlePattern_line316_error_eq (ε c J₀ : ℝ) (n : ℕ) :
    discreteSynapseSeq ε (fun _ ↦ c) J₀ (n + 1) -
      ((1 - ε) ^ n * J₀ + ε * c * ∑ k ∈ Finset.range (n + 1), (1 - ε) ^ k) =
      -ε * (1 - ε) ^ n * J₀ := by rw [discreteSynapseSeq_const_succ_eq]; ring
/-- Counterexample refuting literal source formula at `n = 0, ε = 1 / 2, J₀ = 1, c = 0`. -/
theorem singlePattern_line316_counterexample :
    discreteSynapseSeq (1 / 2 : ℝ) (fun _ ↦ (0 : ℝ)) 1 (0 + 1) ≠
      (1 - (1 / 2 : ℝ)) ^ (0 : ℕ) * 1 +
        (1 / 2 : ℝ) * 0 * ∑ k ∈ Finset.range (0 + 1), (1 - (1 / 2 : ℝ)) ^ k := by
  rw [discreteSynapseSeq_const_succ_eq]; norm_num
/-- Discrete-time convergence to the steady state `c` under `|1 - ε| < 1`. -/
theorem discreteSynapseSeq_const_tendsto {ε : ℝ} (hε : |1 - ε| < 1) (c J₀ : ℝ) :
    Tendsto (fun n ↦ discreteSynapseSeq ε (fun _ ↦ c) J₀ n) atTop (𝓝 c) := by
  simp_rw [discreteSynapseSeq_const_closedForm]
  simpa using ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hε).mul_const (J₀ - c)).add_const c
/-- Shifted-index version of `discreteSynapseSeq_const_tendsto`. -/
theorem discreteSynapseSeq_const_succ_tendsto {ε : ℝ} (hε : |1 - ε| < 1) (c J₀ : ℝ) :
    Tendsto (fun n ↦ discreteSynapseSeq ε (fun _ ↦ c) J₀ (n + 1)) atTop (𝓝 c) :=
  (discreteSynapseSeq_const_tendsto hε c J₀).comp (tendsto_add_atTop_nat 1)
/-- Convergence of discrete single-pattern synaptic dynamics whenever `0 < τ < τ'`. -/
theorem discreteSynapseSeq_const_tendsto_of_timeScales {τ τ' : ℝ} (hτ : 0 < τ) (hττ' : τ < τ')
    (c J₀ : ℝ) :
    Tendsto (fun n ↦ discreteSynapseSeq (τ / τ') (fun _ ↦ c) J₀ n) atTop (𝓝 c) :=
  discreteSynapseSeq_const_tendsto (abs_one_sub_lt_one_iff.mpr
    ⟨div_pos hτ (hτ.trans hττ'), by linarith [(div_lt_one (hτ.trans hττ')).mpr hττ']⟩) c J₀
end DiscreteSinglePattern

section DiscreteKPattern
/-- Cyclic `K`-periodic forcing sequence `c_{(n mod K)}`. -/
def kPatternSeq {K : ℕ} (hK : 0 < K) (c : Fin K → ℝ) (n : ℕ) : ℝ := c ⟨n % K, Nat.mod_lt n hK⟩
/-- Function-level unfolding of `kPatternSeq`. -/
theorem kPatternSeq_def {K : ℕ} (hK : 0 < K) (c : Fin K → ℝ) :
    kPatternSeq hK c = fun n ↦ c ⟨n % K, Nat.mod_lt n hK⟩ := by rfl
/-- Evaluation of `kPatternSeq`. -/
@[simp, grind =] theorem kPatternSeq_apply {K : ℕ} (hK : 0 < K) (c : Fin K → ℝ) (n : ℕ) :
    kPatternSeq hK c n = c ⟨n % K, Nat.mod_lt n hK⟩ := by rfl
/-- Evaluation of `kPatternSeq` at a shifted index `K * q + r`. -/
theorem kPatternSeq_mul_add {K : ℕ} (hK : 0 < K) (c : Fin K → ℝ) (q : ℕ) (r : Fin K) :
    kPatternSeq hK c (K * q + r.1) = c r := by
  rw [kPatternSeq_apply]; congr 1; ext; simp [Nat.add_mod, Nat.mod_eq_of_lt r.2]
/-- Exact asymptotic phase limit `L_phase r ε` of `n ↦ J(K * n + r)` under cyclic forcing. -/
def kPatternPhaseLimit (K : ℕ) (c : Fin K → ℝ) (r : ℕ) (ε : ℝ) : ℝ :=
  (ε / (1 - (1 - ε) ^ K)) * ∑ μ : Fin K, c μ * (1 - ε) ^ ((r + (K - 1 - μ.1)) % K)
/-- Function-level unfolding of `kPatternPhaseLimit`. -/
theorem kPatternPhaseLimit_def (K : ℕ) (c : Fin K → ℝ) (r : ℕ) :
    kPatternPhaseLimit K c r = fun ε ↦
      (ε / (1 - (1 - ε) ^ K)) * ∑ μ : Fin K, c μ * (1 - ε) ^ ((r + (K - 1 - μ.1)) % K) := by rfl
/-- Evaluation of `kPatternPhaseLimit`. -/
@[simp, grind =] theorem kPatternPhaseLimit_apply (K : ℕ) (c : Fin K → ℝ) (r : ℕ) (ε : ℝ) :
    kPatternPhaseLimit K c r ε =
      (ε / (1 - (1 - ε) ^ K)) * ∑ μ : Fin K, c μ * (1 - ε) ^ ((r + (K - 1 - μ.1)) % K) := by rfl
private theorem kPattern_step_range {K : ℕ} (hK : 0 < K) (ε : ℝ) (c : Fin K → ℝ) (J₀ : ℝ)
    (m r : ℕ) :
    discreteSynapseSeq ε (kPatternSeq hK c) J₀ (m + r) =
      (1 - ε) ^ r * discreteSynapseSeq ε (kPatternSeq hK c) J₀ m +
        ε * ∑ j ∈ Finset.range r, kPatternSeq hK c (m + j) * (1 - ε) ^ (r - 1 - j) := by
  induction r with | zero => simp | succ r ih =>
    rw [← add_assoc, discreteSynapseSeq_succ, ih, Finset.sum_range_succ, mul_add, ← mul_assoc,
      ← pow_succ', mul_left_comm (1 - ε) ε, Finset.mul_sum,
      show r + 1 - 1 - r = 0 by omega, pow_zero, mul_one, Finset.sum_congr rfl fun j hj ↦ by
        have := Finset.mem_range.mp hj
        rw [mul_left_comm, ← pow_succ', show r - 1 - j + 1 = r + 1 - 1 - j by omega]]; ring
/-- Exact closed form after `n` complete cycles of `K` steps with corrected exponent. -/
theorem kPattern_cycle_eq {K : ℕ} (hK : 0 < K) (ε : ℝ) (c : Fin K → ℝ) (J₀ : ℝ) (n : ℕ) :
    discreteSynapseSeq ε (kPatternSeq hK c) J₀ (K * n) =
      (1 - ε) ^ (K * n) * J₀ +
        ε * (∑ μ : Fin K, c μ * (1 - ε) ^ (K - 1 - μ.1)) *
          ∑ η ∈ Finset.range n, (1 - ε) ^ (K * η) := by
  induction n with | zero => simp | succ n ih =>
    rw [show K * (n + 1) = K * n + K by ring, kPattern_step_range hK ε c J₀ (K * n) K, ih,
      ← Fin.sum_univ_eq_sum_range
        (fun j ↦ kPatternSeq hK c (K * n + j) * (1 - ε) ^ (K - 1 - j)) K]
    simp_rw [kPatternSeq_mul_add]
    rw [Finset.sum_range_succ', show ∑ η ∈ Finset.range n, (1 - ε) ^ (K * (η + 1)) =
        (1 - ε) ^ K * ∑ η ∈ Finset.range n, (1 - ε) ^ (K * η) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun η _ ↦ by
        rw [mul_add, mul_one, pow_add, mul_comm ((1 - ε) ^ K)],
      show (1 - ε) ^ (K * n + K) = (1 - ε) ^ K * (1 - ε) ^ (K * n) by rw [pow_add, mul_comm]]
    simp only [mul_zero, pow_zero]; ring
/-- Counterexample refuting the reversed source exponent `(1 - ε)^μ.1` at `K = 2`, `n = 1`. -/
theorem kPattern_line811_counterexample {ε : ℝ} (hε : ε ≠ 0) {c : Fin 2 → ℝ} (hc : c 0 ≠ c 1)
    (J₀ : ℝ) :
    discreteSynapseSeq ε (kPatternSeq (by decide) c) J₀ (2 * 1) ≠
      (1 - ε) ^ (2 * 1) * J₀ +
        ε * (∑ μ : Fin 2, c μ * (1 - ε) ^ μ.1) * ∑ η ∈ Finset.range 1, (1 - ε) ^ (2 * η) := by
  rw [kPattern_cycle_eq]; simp only [Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero,
    mul_one, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.reduceSub, pow_one]
  intro h; exact (mul_eq_zero.mp (show ε ^ 2 * (c 1 - c 0) = 0 by linarith)).elim
    (pow_ne_zero 2 hε) (fun _ ↦ hc (by linarith))
/-- Convergence of every cyclic phase `n ↦ J(K * n + r)` (`r < K`) to `kPatternPhaseLimit`. -/
theorem kPattern_phase_tendsto {K : ℕ} (hK : 0 < K) {ε : ℝ} (hε : |1 - ε| < 1)
    (c : Fin K → ℝ) (J₀ : ℝ) {r : ℕ} (hr : r < K) :
    Tendsto (fun n ↦ discreteSynapseSeq ε (kPatternSeq hK c) J₀ (K * n + r))
      atTop (𝓝 (kPatternPhaseLimit K c r ε)) := by
  have hmod0 : ∀ μ : Fin K, (0 + (K - 1 - μ.1)) % K = K - 1 - μ.1 := fun μ ↦ by
    rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by have := μ.2; omega)
  have hcyc : Tendsto (fun n ↦ discreteSynapseSeq ε (kPatternSeq hK c) J₀ (K * n))
      atTop (𝓝 (kPatternPhaseLimit K c 0 ε)) := by
    simp_rw [kPattern_cycle_eq]
    simpa only [show 0 * J₀ + ε * (∑ μ : Fin K, c μ * (1 - ε) ^ (K - 1 - μ.1)) *
        (1 / (1 - (1 - ε) ^ K)) = kPatternPhaseLimit K c 0 ε by
      rw [kPatternPhaseLimit_apply]; simp_rw [hmod0]; ring] using
      ((one_sub_pow_mul_tendsto_zero hK hε).mul_const J₀).add ((sum_one_sub_mul_pow_tendsto hK
        hε).const_mul (ε * ∑ μ : Fin K, c μ * (1 - ε) ^ (K - 1 - μ.1)))
  have hstep : ∀ n : ℕ, discreteSynapseSeq ε (kPatternSeq hK c) J₀ (K * n + r) =
      (1 - ε) ^ r * discreteSynapseSeq ε (kPatternSeq hK c) J₀ (K * n) +
        ε * ∑ μ : Fin K, if μ.1 < r then c μ * (1 - ε) ^ (r - 1 - μ.1) else 0 := fun n ↦ by
    rw [kPattern_step_range hK ε c J₀ (K * n) r]; congr 2; rw [← Finset.sum_filter]
    exact Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_range.mp hj).trans hr⟩)
      (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hj⟩)
      (fun _ _ _ _ h ↦ Fin.mk.inj h)
      (fun μ hμ ↦ ⟨μ.1, Finset.mem_range.mpr (Finset.mem_filter.mp hμ).2, rfl⟩)
      (fun j hj ↦ by rw [kPatternSeq_mul_add hK c n ⟨j, (Finset.mem_range.mp hj).trans hr⟩])
  have hid : (1 - ε) ^ r * kPatternPhaseLimit K c 0 ε +
      ε * ∑ μ : Fin K, (if μ.1 < r then c μ * (1 - ε) ^ (r - 1 - μ.1) else 0) =
      kPatternPhaseLimit K c r ε := by
    rw [kPatternPhaseLimit_apply, kPatternPhaseLimit_apply]; simp_rw [hmod0]
    field_simp [one_sub_pow_ne_one_of_abs_lt_one hK hε]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_; have hμlt := μ.2; split_ifs with hμ
    · have hexp1 : r + (K - 1 - μ.1) = K + (r - 1 - μ.1) := by omega
      rw [show (r + (K - 1 - μ.1)) % K = r - 1 - μ.1 by
        rw [hexp1, Nat.add_mod_left]; exact Nat.mod_eq_of_lt (by omega),
        mul_left_comm, ← pow_add, hexp1, pow_add]; ring
    · rw [Nat.mod_eq_of_lt (by omega), mul_zero, add_zero, pow_add]; ring
  rw [← hid]; simpa only [← hstep] using (hcyc.const_mul ((1 - ε) ^ r)).add
    (tendsto_const_nhds
      (x := ε * ∑ μ : Fin K, if μ.1 < r then c μ * (1 - ε) ^ (r - 1 - μ.1) else 0))
/-- Counterexample showing `kPatternPhaseLimit 2 c 0 ε ≠ (1 / 2) * ∑ μ, c μ` for `0 < ε < 2`. -/
theorem kPattern_line817_counterexample {ε : ℝ} (hε : |1 - ε| < 1) {c : Fin 2 → ℝ}
    (hc : c 0 ≠ c 1) : kPatternPhaseLimit 2 c 0 ε ≠ (1 / (2 : ℝ)) * ∑ μ : Fin 2, c μ := by
  have h02 := abs_one_sub_lt_one_iff.mp hε
  rw [kPatternPhaseLimit_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.reduceSub, Nat.zero_add, pow_one, pow_zero, mul_one,
    show 1 % 2 = 1 by decide, show 0 % 2 = 0 by decide,
    show 1 - (1 - ε) ^ 2 = ε * (2 - ε) by ring]
  intro heq; field_simp [h02.1.ne', show 2 - ε ≠ 0 by linarith] at heq
  exact (mul_eq_zero.mp (show ε * (c 1 - c 0) = 0 by linarith)).elim
    h02.1.ne' (fun _ ↦ hc (by linarith))
/-- Exact average of all `K` cyclic phase limits equals `(1 / K) * ∑ μ, c μ` for `|1 - ε| < 1`. -/
theorem kPattern_phase_average_eq {K : ℕ} (hK : 0 < K) {ε : ℝ} (hε : |1 - ε| < 1)
    (c : Fin K → ℝ) :
    (1 / (K : ℝ)) * ∑ r : Fin K, kPatternPhaseLimit K c r.1 ε =
      (1 / (K : ℝ)) * ∑ μ : Fin K, c μ := by
  have hden := one_sub_pow_ne_one_of_abs_lt_one hK hε
  simp_rw [kPatternPhaseLimit_apply]; rw [← Finset.mul_sum, Finset.sum_comm]
  have hshift : ∀ μ : Fin K, ∑ r : Fin K, c μ * (1 - ε) ^ ((r.1 + (K - 1 - μ.1)) % K) =
      c μ * ∑ s ∈ Finset.range K, (1 - ε) ^ s := fun μ ↦ by
    rw [← Finset.mul_sum]; congr 1
    let e : Fin K ≃ Fin K :=
      ⟨fun r ↦ ⟨(r.1 + (K - 1 - μ.1)) % K, Nat.mod_lt _ hK⟩,
       fun s ↦ ⟨(s.1 + (μ.1 + 1)) % K, Nat.mod_lt _ hK⟩,
       fun r ↦ Fin.ext (by dsimp; rw [Nat.mod_add_mod, show r.1 + (K - 1 - μ.1) + (μ.1 + 1) =
         r.1 + K by have := μ.2; omega, Nat.add_mod_right, Nat.mod_eq_of_lt r.2]),
       fun s ↦ Fin.ext (by dsimp; rw [Nat.mod_add_mod, show s.1 + (μ.1 + 1) + (K - 1 - μ.1) =
         s.1 + K by have := μ.2; omega, Nat.add_mod_right, Nat.mod_eq_of_lt s.2])⟩
    rw [Fintype.sum_equiv e (fun r ↦ (1 - ε) ^ ((r.1 + (K - 1 - μ.1)) % K))
      (fun s ↦ (1 - ε) ^ s.1) (fun _ ↦ rfl),
      Fin.sum_univ_eq_sum_range (fun s ↦ (1 - ε) ^ s) K]
  simp_rw [hshift, ← Finset.sum_mul]; congr 1
  rw [mul_comm (∑ μ, c μ), ← mul_assoc, div_mul_eq_mul_div, mul_sum_one_sub_pow, div_self hden,
    one_mul]
/-- Repaired Cesàro convergence of the cyclic `K`-pattern sequence to `(1 / K) * ∑ μ, c μ`. -/
theorem kPattern_cesaro_tendsto {K : ℕ} (hK : 0 < K) {ε : ℝ} (hε : |1 - ε| < 1)
    (c : Fin K → ℝ) (J₀ : ℝ) :
    Tendsto (fun M : ℕ ↦
      (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, discreteSynapseSeq ε (kPatternSeq hK c) J₀ n)
      atTop (𝓝 ((1 / (K : ℝ)) * ∑ μ : Fin K, c μ)) := by
  have hces := periodic_cesaro_tendsto hK fun r : Fin K ↦ kPattern_phase_tendsto hK hε c J₀ r.2
  rwa [kPattern_phase_average_eq hK hε c] at hces
/-- Timescale-separation limit `ε → 0⁺` of every phase limit `kPatternPhaseLimit K c r ε`. -/
theorem kPattern_phase_limit_tendsto_nhdsGT {K : ℕ} (hK : 0 < K) (c : Fin K → ℝ) (r : ℕ) :
    Tendsto (fun ε ↦ kPatternPhaseLimit K c r ε) (𝓝[>] 0)
      (𝓝 ((1 / (K : ℝ)) * ∑ μ : Fin K, c μ)) := by
  let g : ℝ → ℝ := fun ε ↦ (∑ s ∈ Finset.range K, (1 - ε) ^ s)⁻¹ *
    ∑ μ : Fin K, c μ * (1 - ε) ^ ((r + (K - 1 - μ.1)) % K)
  rw [show (1 / (K : ℝ)) * ∑ μ : Fin K, c μ = g 0 by simp [g]]
  refine ((ContinuousAt.mul (ContinuousAt.inv₀ (by fun_prop) (by
    simp [Nat.cast_ne_zero.mpr hK.ne'])) (by fun_prop) :
    ContinuousAt g 0).tendsto.mono_left nhdsWithin_le_nhds).congr' (EventuallyEq.symm ?_)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 2)] with ε hε
  have hsum_ne : ∑ s ∈ Finset.range K, (1 - ε) ^ s ≠ 0 := fun hz ↦
    one_sub_pow_ne_one_of_abs_lt_one hK (abs_one_sub_lt_one_iff.mpr hε)
      (by rw [← mul_sum_one_sub_pow, hz, mul_zero])
  rw [kPatternPhaseLimit_apply]; dsimp [g]; congr 1
  rw [← mul_sum_one_sub_pow]; field_simp [hε.1.ne', hsum_ne]
/-- Low-temperature (`β → ∞`) limit of the `K`-pattern averaged steady state to `hebbKernel`. -/
theorem kPattern_hebb_limit {N K : ℕ} (ξ : Fin K → Fin N → ℝ) (i j : Fin N) :
    Tendsto (fun β ↦ (1 / (K : ℝ)) * ∑ μ : Fin K, ξ μ i * ξ μ j * Real.tanh β)
      atTop (𝓝 (hebbKernel ξ i j)) := by
  have h : ∀ β, (1 / (K : ℝ)) * ∑ μ : Fin K, ξ μ i * ξ μ j * Real.tanh β =
      hebbKernel ξ i j * Real.tanh β := fun β ↦ by rw [hebbKernel_apply, ← Finset.sum_mul]; ring
  simpa only [h] using singlePattern_steadyState_tendsto_hebb (hebbKernel ξ i j)
end DiscreteKPattern

section DiscreteTwoPattern
/-- Periodic forcing sequence alternating between `c₁` (even) and `c₂` (odd). -/
def twoPatternSeq (c₁ c₂ : ℝ) (n : ℕ) : ℝ := if n % 2 = 0 then c₁ else c₂
/-- Function-level unfolding of `twoPatternSeq`. -/
theorem twoPatternSeq_def (c₁ c₂ : ℝ) :
    twoPatternSeq c₁ c₂ = fun n ↦ if n % 2 = 0 then c₁ else c₂ := by rfl
/-- Evaluation of `twoPatternSeq`. -/
@[simp, grind =] theorem twoPatternSeq_apply (c₁ c₂ : ℝ) (n : ℕ) :
    twoPatternSeq c₁ c₂ n = if n % 2 = 0 then c₁ else c₂ := by rfl
/-- Evaluation of `twoPatternSeq` at an even index `2 * n`. -/
theorem twoPatternSeq_even (c₁ c₂ : ℝ) (n : ℕ) :
    twoPatternSeq c₁ c₂ (2 * n) = c₁ := by simp [twoPatternSeq_apply, Nat.mul_mod_right]
/-- Evaluation of `twoPatternSeq` at an odd index `2 * n + 1`. -/
theorem twoPatternSeq_odd (c₁ c₂ : ℝ) (n : ℕ) :
    twoPatternSeq c₁ c₂ (2 * n + 1) = c₂ := by
  simp [twoPatternSeq_apply, show (2 * n + 1) % 2 = 1 by omega]
private theorem twoPatternSeq_eq_kPatternSeq (c₁ c₂ : ℝ) :
    twoPatternSeq c₁ c₂ = kPatternSeq (K := 2) (by decide) ![c₁, c₂] := by
  ext n; rw [twoPatternSeq_apply, kPatternSeq_apply]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
/-- Two-step recurrence starting from an odd iteration step `n % 2 = 1`. -/
theorem twoPattern_odd_step_eq (ε c₁ c₂ J₀ : ℝ) {n : ℕ} (hn : n % 2 = 1) :
    discreteSynapseSeq ε (twoPatternSeq c₁ c₂) J₀ (n + 2) =
      (1 - ε) ^ 2 * discreteSynapseSeq ε (twoPatternSeq c₁ c₂) J₀ n +
        ε * ((1 - ε) * c₂ + c₁) := by
  rw [discreteSynapseSeq_succ, discreteSynapseSeq_succ, twoPatternSeq_apply,
    twoPatternSeq_apply, hn, show (n + 1) % 2 = 0 by omega]; norm_num; ring
/-- Exact closed form of the even subsequence `J(2 * n)` under alternating 2-pattern forcing. -/
theorem twoPattern_even_eq (ε c₁ c₂ J₀ : ℝ) (n : ℕ) :
    discreteSynapseSeq ε (twoPatternSeq c₁ c₂) J₀ (2 * n) =
      (1 - ε) ^ (2 * n) * J₀ +
        ε * ((1 - ε) * c₁ + c₂) * ∑ k ∈ Finset.range n, (1 - ε) ^ (2 * k) := by
  rw [twoPatternSeq_eq_kPatternSeq, kPattern_cycle_eq (by decide)]
  simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.reduceSub, pow_one, pow_zero,
    mul_one, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
/-- Closed form of the odd subsequence `J(2 * n + 1)` under alternating 2-pattern forcing. -/
theorem twoPattern_odd_eq (ε c₁ c₂ J₀ : ℝ) (n : ℕ) :
    discreteSynapseSeq ε (twoPatternSeq c₁ c₂) J₀ (2 * n + 1) =
      (1 - ε) ^ (2 * n + 1) * J₀ +
        ε * (c₁ + (1 - ε) * c₂) * ∑ k ∈ Finset.range n, (1 - ε) ^ (2 * k) +
          ε * c₁ * (1 - ε) ^ (2 * n) := by
  rw [discreteSynapseSeq_succ, twoPattern_even_eq, twoPatternSeq_even,
    show (1 - ε) ^ (2 * n + 1) = (1 - ε) * (1 - ε) ^ (2 * n) by rw [pow_succ']]
  have h := mul_sum_one_sub_pow (1 - (1 - ε) ^ 2) n
  rw [show 1 - (1 - (1 - ε) ^ 2) = (1 - ε) ^ 2 by ring] at h
  linear_combination -(ε * c₁) * (by simpa [← pow_mul] using h :
    (1 - (1 - ε) ^ 2) * ∑ k ∈ Finset.range n, (1 - ε) ^ (2 * k) = 1 - (1 - ε) ^ (2 * n))
/-- Counterexample refuting the literal source formula for `J(2 * 1)` when `ε ≠ 0`, `c₁ ≠ c₂`. -/
theorem twoPattern_line775_counterexample {ε c₁ c₂ J₀ : ℝ} (hε : ε ≠ 0) (hc : c₁ ≠ c₂) :
    discreteSynapseSeq ε (twoPatternSeq c₁ c₂) J₀ (2 * 1) ≠
      (1 - ε) ^ (2 * 1) * J₀ +
        ε * (c₁ + (1 - ε) * c₂) * ∑ k ∈ Finset.range 1, (1 - ε) ^ (2 * k) := by
  rw [twoPattern_even_eq]; simp only [Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero,
    mul_one]
  intro h; exact (mul_eq_zero.mp (show ε ^ 2 * (c₂ - c₁) = 0 by linarith)).elim
    (pow_ne_zero 2 hε) (fun h0 ↦ hc (by linarith))
/-- Exact limit of the even subsequence `J(2 * n)` as `n → ∞` for `|1 - ε| < 1`. -/
theorem twoPattern_even_tendsto {ε : ℝ} (hε : |1 - ε| < 1) (c₁ c₂ J₀ : ℝ) :
    Tendsto (fun n ↦ discreteSynapseSeq ε (twoPatternSeq c₁ c₂) J₀ (2 * n))
      atTop (𝓝 (((1 - ε) * c₁ + c₂) / (2 - ε))) := by
  rw [twoPatternSeq_eq_kPatternSeq, show ((1 - ε) * c₁ + c₂) / (2 - ε) =
      kPatternPhaseLimit 2 ![c₁, c₂] 0 ε by
    rw [kPatternPhaseLimit_apply, Fin.sum_univ_two, show 1 - (1 - ε) ^ 2 = ε * (2 - ε) by ring]
    have h02 := abs_one_sub_lt_one_iff.mp hε
    norm_num [Fin.val_zero, Fin.val_one]; field_simp [h02.1.ne', show 2 - ε ≠ 0 by linarith]]
  simpa using kPattern_phase_tendsto (K := 2) (by decide) hε ![c₁, c₂] J₀ (r := 0) (by decide)
/-- Exact limit of the odd subsequence `J(2 * n + 1)` as `n → ∞` for `|1 - ε| < 1`. -/
theorem twoPattern_odd_tendsto {ε : ℝ} (hε : |1 - ε| < 1) (c₁ c₂ J₀ : ℝ) :
    Tendsto (fun n ↦ discreteSynapseSeq ε (twoPatternSeq c₁ c₂) J₀ (2 * n + 1))
      atTop (𝓝 ((c₁ + (1 - ε) * c₂) / (2 - ε))) := by
  rw [twoPatternSeq_eq_kPatternSeq, show (c₁ + (1 - ε) * c₂) / (2 - ε) =
      kPatternPhaseLimit 2 ![c₁, c₂] 1 ε by
    rw [kPatternPhaseLimit_apply, Fin.sum_univ_two, show 1 - (1 - ε) ^ 2 = ε * (2 - ε) by ring]
    have h02 := abs_one_sub_lt_one_iff.mp hε
    norm_num [Fin.val_zero, Fin.val_one]; field_simp [h02.1.ne', show 2 - ε ≠ 0 by linarith]]
  exact kPattern_phase_tendsto (K := 2) (by decide) hε ![c₁, c₂] J₀ (r := 1) (by decide)
/-- For fixed `0 < ε < 2` and `c₁ ≠ c₂`, the unaveraged alternating sequence fails to converge. -/
theorem twoPattern_raw_not_tendsto {ε : ℝ} (hε : |1 - ε| < 1) {c₁ c₂ : ℝ} (hc : c₁ ≠ c₂)
    (J₀ : ℝ) :
    ¬ ∃ L : ℝ, Tendsto (fun n ↦ discreteSynapseSeq ε (twoPatternSeq c₁ c₂) J₀ n) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  have h02 := abs_one_sub_lt_one_iff.mp hε; have h2ε : 2 - ε ≠ 0 := by linarith
  have hmul := congrArg (· * (2 - ε))
    ((tendsto_nhds_unique (twoPattern_even_tendsto hε c₁ c₂ J₀)
      (hL.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩))).trans
     (tendsto_nhds_unique (twoPattern_odd_tendsto hε c₁ c₂ J₀)
      (hL.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩))).symm)
  rw [div_mul_cancel₀ _ h2ε, div_mul_cancel₀ _ h2ε] at hmul
  exact (mul_eq_zero.mp (show ε * (c₁ - c₂) = 0 by linarith)).elim
    (fun _ ↦ by linarith) (fun _ ↦ hc (by linarith))
/-- Exact arithmetic average of the even and odd 2-pattern phase limits equals `(c₁ + c₂) / 2`. -/
theorem twoPattern_phaseAverage_eq {ε : ℝ} (hε : ε ≠ 2) (c₁ c₂ : ℝ) :
    (1 / 2 : ℝ) * (((1 - ε) * c₁ + c₂) / (2 - ε) + (c₁ + (1 - ε) * c₂) / (2 - ε)) =
      (c₁ + c₂) / 2 := by
  have h2ε : 2 - ε ≠ 0 := sub_ne_zero.mpr hε.symm; field_simp [h2ε]; ring
/-- Repaired Cesàro convergence of the alternating 2-pattern sequence to `(c₁ + c₂) / 2`. -/
theorem twoPattern_cesaro_tendsto {ε : ℝ} (hε : |1 - ε| < 1) (c₁ c₂ J₀ : ℝ) :
    Tendsto (fun M : ℕ ↦
      (M : ℝ)⁻¹ * ∑ n ∈ Finset.range M, discreteSynapseSeq ε (twoPatternSeq c₁ c₂) J₀ n)
      atTop (𝓝 ((c₁ + c₂) / 2)) := by
  rw [twoPatternSeq_eq_kPatternSeq]
  simpa only [show (1 / ((2 : ℕ) : ℝ)) * ∑ μ : Fin 2, (![c₁, c₂] : Fin 2 → ℝ) μ = (c₁ + c₂) / 2
    by rw [Fin.sum_univ_two]; norm_num; ring] using
    kPattern_cesaro_tendsto (K := 2) (by decide) hε ![c₁, c₂] J₀
/-- Timescale-separation limit `ε → 0⁺` of the even subsequence limit. -/
theorem twoPattern_even_limit_tendsto_nhdsGT (c₁ c₂ : ℝ) :
    Tendsto (fun ε : ℝ ↦ ((1 - ε) * c₁ + c₂) / (2 - ε)) (𝓝[>] 0) (𝓝 ((c₁ + c₂) / 2)) := by
  simpa using (by fun_prop (disch := norm_num) : ContinuousAt
    (fun ε : ℝ ↦ ((1 - ε) * c₁ + c₂) / (2 - ε)) 0).tendsto.mono_left nhdsWithin_le_nhds
/-- Timescale-separation limit `ε → 0⁺` of the odd subsequence limit. -/
theorem twoPattern_odd_limit_tendsto_nhdsGT (c₁ c₂ : ℝ) :
    Tendsto (fun ε : ℝ ↦ (c₁ + (1 - ε) * c₂) / (2 - ε)) (𝓝[>] 0) (𝓝 ((c₁ + c₂) / 2)) := by
  simpa using (by fun_prop (disch := norm_num) : ContinuousAt
    (fun ε : ℝ ↦ (c₁ + (1 - ε) * c₂) / (2 - ε)) 0).tendsto.mono_left nhdsWithin_le_nhds
/-- Low-temperature (`β → ∞`) limit of the two-pattern averaged steady state to `hebbKernel`. -/
theorem twoPattern_hebb_limit {N : ℕ} (ξ : Fin 2 → Fin N → ℝ) (i j : Fin N) :
    Tendsto (fun β ↦ (ξ 0 i * ξ 0 j * Real.tanh β + ξ 1 i * ξ 1 j * Real.tanh β) / 2)
      atTop (𝓝 (hebbKernel ξ i j)) := by
  simpa [Fin.sum_univ_two, div_eq_mul_inv, mul_comm] using kPattern_hebb_limit ξ i j
end DiscreteTwoPattern

section NonVacuity
/-- Joint non-vacuity witness (`K = 3`, `N = 2`) for continuous and cyclic discrete limits. -/
theorem deterministicConvergence_nonvacuous :
    ∃ (ξ : Fin 3 → Fin 2 → ℝ) (σ : Fin 2 → ℝ → ℝ) (A : Fin 3 → Set ℝ) (τ' τstar t J₀ β ε : ℝ),
      0 < τ' ∧ 0 < τstar ∧ 0 < β ∧ 0 < ε ∧ ε < 1 ∧ (∀ μ, MeasurableSet (A μ)) ∧
      Pairwise (fun μ ν ↦ Disjoint (A μ) (A ν)) ∧ (⋃ μ, A μ = Set.Ioc (t - τstar) t) ∧
      (∀ μ, volume.real (A μ) = (1 / 3 : ℝ) * τstar) ∧ (∀ μ s, s ∈ A μ → ∀ i, σ i s = ξ μ i) ∧
      (∀ s, HasDerivAt (pavlovContinuousSol τ' J₀ (hebbKernel ξ 0 1 * Real.tanh β))
        (-(1 / τ') * pavlovContinuousSol τ' J₀ (hebbKernel ξ 0 1 * Real.tanh β) s +
          (hebbKernel ξ 0 1 * Real.tanh β) / τ') s) ∧
      (τstar⁻¹ * ∫ s in (t - τstar)..t, σ 0 s * σ 1 s * Real.tanh β =
        hebbKernel ξ 0 1 * Real.tanh β) ∧
      (let c : Fin 3 → ℝ := fun μ ↦ ξ μ 0 * ξ μ 1 * Real.tanh β
       c 0 ≠ c 1 ∧ (∀ r : Fin 3,
         Tendsto (fun n ↦ discreteSynapseSeq ε (kPatternSeq (by decide) c) J₀ (3 * n + r.1))
           atTop (𝓝 (kPatternPhaseLimit 3 c r.1 ε))) ∧
       Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ *
         ∑ n ∈ Finset.range M, discreteSynapseSeq ε (kPatternSeq (by decide) c) J₀ n)
         atTop (𝓝 (hebbKernel ξ 0 1 * Real.tanh β))) := by
  let ξ : Fin 3 → Fin 2 → ℝ := ![![1, 1], ![1, -1], ![-1, -1]]
  let A : Fin 3 → Set ℝ := fun μ ↦ Set.Ioc (μ.1 : ℝ) ((μ.1 : ℝ) + 1)
  let σ : Fin 2 → ℝ → ℝ := fun i s ↦ if s ≤ 1 then ξ 0 i else if s ≤ 2 then ξ 1 i else ξ 2 i
  have hAm : ∀ μ, MeasurableSet (A μ) := fun _ ↦ measurableSet_Ioc
  have hAd : Pairwise (fun μ ν ↦ Disjoint (A μ) (A ν)) := fun μ ν hne ↦
    Set.disjoint_left.mpr fun _ ⟨h1, h2⟩ ⟨h3, h4⟩ ↦ by
      have := Fin.val_ne_of_ne hne
      rcases (by exact_mod_cast (by omega : μ.1 + 1 ≤ ν.1 ∨ ν.1 + 1 ≤ μ.1) :
        (μ.1 : ℝ) + 1 ≤ ν.1 ∨ (ν.1 : ℝ) + 1 ≤ μ.1) with h | h <;> linarith
  have hAu : ⋃ μ, A μ = Set.Ioc (3 - 3 : ℝ) 3 := by
    ext s; simp only [A, Set.mem_iUnion, Set.mem_Ioc]
    refine ⟨fun ⟨μ, h1, h2⟩ ↦ ⟨by linarith [(Nat.cast_nonneg μ.1 : (0 : ℝ) ≤ μ.1)],
      h2.trans (by exact_mod_cast μ.2)⟩, fun _ ↦ ?_⟩
    by_cases h1 : s ≤ 1; · exact ⟨0, by norm_num; linarith, by norm_num; linarith⟩
    by_cases h2 : s ≤ 2; · exact ⟨1, by norm_num; linarith, by norm_num; linarith⟩
    exact ⟨2, by norm_num; linarith, by norm_num; linarith⟩
  have hp : ∀ μ, volume.real (A μ) = (1 / 3 : ℝ) * 3 := fun _ ↦ by
    simp only [A, Real.volume_real_Ioc]; norm_num
  have halign : ∀ μ s, s ∈ A μ → ∀ i, σ i s = ξ μ i := fun μ s hs _ ↦ by
    rcases μ with ⟨_ | _ | _ | _, hk⟩ <;> simp only [A, Set.mem_Ioc] at hs
    · norm_num at hs; simp [σ, hs.2]
    · norm_num at hs; simp [σ, not_le.mpr hs.1, hs.2]
    · norm_num at hs; simp [σ, show ¬ s ≤ 1 by linarith, show ¬ s ≤ 2 by linarith]
    · omega
  refine ⟨ξ, σ, A, 2, 3, 3, 0, 1, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hAm, hAd, hAu, hp, halign,
    fun s ↦ pavlovContinuousSol_hasDerivAt 2 0 (hebbKernel ξ 0 1 * Real.tanh 1) s, ?_, ?_⟩
  · rw [temporalAverage_piecewise_aligned (N := 2) (K := 3) (t := 3) (τstar := 3) (by norm_num)
      hAm hAd hAu hp (fun μ s hs ↦ by rw [halign μ s hs 0, halign μ s hs 1]) 1,
      weightedHebbKernel_apply, hebbKernel_apply, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun μ _ ↦ by norm_num; ring
  · have htanh : (0 : ℝ) < Real.tanh 1 := by
      simpa [Real.tanh_zero] using Real.tanh_strictMono (by norm_num : (0 : ℝ) < 1)
    refine ⟨fun h ↦ by
      simp only [ξ, Matrix.cons_val_zero, Matrix.cons_val_one] at h
      exact htanh.ne' (by linarith),
      fun r ↦ kPattern_phase_tendsto (by decide) (by norm_num) _ 0 r.2, ?_⟩
    simpa only [show (1 / ((3 : ℕ) : ℝ)) * ∑ μ : Fin 3, ξ μ 0 * ξ μ 1 * Real.tanh 1 =
        hebbKernel ξ 0 1 * Real.tanh 1 by rw [hebbKernel_apply, ← Finset.sum_mul]; ring] using
      kPattern_cesaro_tendsto (K := 3) (by decide) (by norm_num : |1 - (1 / 2 : ℝ)| < 1)
        (fun μ ↦ ξ μ 0 * ξ μ 1 * Real.tanh 1) 0
end NonVacuity

end
end
end Papers.arxiv_2405_03823
