module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iryna Yehorchenko, "Eikonal 2.0: General
   Solutions for Modified Eikonal Equations", arXiv:2412.09636 (v1),
   https://arxiv.org/abs/2412.09636v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2412_09636.GeneralSolutions

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Infinite-Dimensional Breadth and Section 3 Exponential Examples

Proves that `n`-parameter implicit general solutions of `u_a u_a = F(u_t)` span arbitrary finite
dimensions and cannot be contained in any finite-parameter differentiable symmetry family
(`not_subset_smooth_finiteParam_nParam`), together with all Section 3 exponential-eikonal examples
(`u_a u_a = exp(u_t)` / `u_t = ln(u_a u_a)`) and the Section 3 `k`-parameter stationarity
counterexample, verified under standard Lean axioms.

## Main declarations

- `exists_nParam_linearIndependent_at_time_zero`, `exists_nParam_linearIndependent`,
  `not_subset_smooth_finiteParam_nParam`.
- `expEikonal_iff_logEikonal`, `isModifiedEikonalSolOn_exp_affine_iff`, `logEikonal_affine_iff`,
  `isModifiedEikonalSolOn_exp_of_nParam`, `expNParamExplicit`,
  `expNParamExplicit_isModifiedEikonalSolOn`, `isModifiedEikonalSolOn_exp_of_kParam`,
  `exp_kParam_literal_stationarity_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2412.09636v1`):
  - Section 2 (lines 162–166): non-equivalence of general solutions to finite-parameter symmetry
    solutions.
  - Section 3, `\label{ex2}` (lines 180–217): exponential-eikonal solutions and errata repairs.

## Formalization Notes

- Section 3 (line 212): omits `+ w_m w_m` in the denominator and `+ w_m w_{m,τ_b}` in the
  numerator; repaired in `isModifiedEikonalSolOn_exp_of_kParam` with counterexample
  `exp_kParam_literal_stationarity_counterexample`.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_09636

open Filter Function Manifold Matrix MeasureTheory Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

private abbrev tProj (n : ℕ) : Spacetime n →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (SpaceCoord n)
private abbrev xProj {n : ℕ} (a : Fin n) : Spacetime n →L[ℝ] ℝ :=
  (EuclideanSpace.proj a).comp (ContinuousLinearMap.snd ℝ ℝ (SpaceCoord n))
private abbrev τProj {k : ℕ} (b : Fin k) : SpaceCoord k →L[ℝ] ℝ := EuclideanSpace.proj b

/-! ### 1. Infinite-dimensional breadth beyond symmetry-reduced families -/

section InfiniteBreadth

private lemma poly_tau_nParam_asymptotic {m : ℕ} {τ f : ℝ → ℝ} (hcont : Tendsto τ (𝓝 0) (𝓝 0))
    (heq : ∀ᶠ s in 𝓝 0, s = τ s + (m + 3 : ℝ) * (τ s) ^ (m + 2))
    (hf : ∀ᶠ s in 𝓝 0, f s = -s * τ s + (1 / 2 : ℝ) * (τ s) ^ 2 + (τ s) ^ (m + 3)) :
    Tendsto (fun s ↦ f s / s ^ 2) (𝓝[≠] 0) (𝓝 (-1 / 2)) ∧
      Tendsto (fun s ↦ (f s + (1 / 2 : ℝ) * s ^ 2) / s ^ (m + 3)) (𝓝[≠] 0) (𝓝 1) := by
  have hτ_ne : ∀ᶠ s in 𝓝[≠] 0, τ s ≠ 0 := by
    filter_upwards [heq.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs hs0 h0'
    rw [h0', zero_pow (by omega), mul_zero, add_zero] at hs
    exact (mem_compl_singleton_iff.mp hs0) hs
  have h0' : Tendsto (fun s ↦ (τ s) ^ (m + 1)) (𝓝[≠] 0) (𝓝 0) := by
    simpa [zero_pow (Nat.succ_ne_zero m)] using (hcont.mono_left nhdsWithin_le_nhds).pow (m + 1)
  have hdiv : Tendsto (fun s ↦ s / τ s) (𝓝[≠] 0) (𝓝 1) := by
    have h1 : Tendsto (fun s ↦ (1 : ℝ) + (m + 3 : ℝ) * (τ s) ^ (m + 1)) (𝓝[≠] 0) (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h0')
    refine h1.congr' ?_
    filter_upwards [heq.filter_mono nhdsWithin_le_nhds, hτ_ne] with s hs hτ0
    calc (1 : ℝ) + (m + 3 : ℝ) * (τ s) ^ (m + 1)
        = (τ s + (m + 3 : ℝ) * (τ s * (τ s) ^ (m + 1))) / τ s := by field_simp [hτ0]
      _ = s / τ s := by rw [← pow_succ', ← hs]
  have hratio : Tendsto (fun s ↦ τ s / s) (𝓝[≠] 0) (𝓝 1) := by
    simpa [inv_one] using hdiv.inv₀ one_ne_zero
  have hf_id : ∀ᶠ s in 𝓝[≠] 0, f s + (1 / 2 : ℝ) * s ^ 2 =
      (τ s) ^ (m + 3) * (1 + (1 / 2 : ℝ) * ((m + 3 : ℝ) ^ 2 * (τ s) ^ (m + 1))) := by
    filter_upwards [hf.filter_mono nhdsWithin_le_nhds, heq.filter_mono nhdsWithin_le_nhds]
      with s hfs hes
    have hsub : s - τ s = (m + 3 : ℝ) * (τ s) ^ (m + 2) := by linarith
    calc f s + (1 / 2 : ℝ) * s ^ 2 = (1 / 2 : ℝ) * (s - τ s) ^ 2 + (τ s) ^ (m + 3) := by linarith
      _ = (τ s) ^ (m + 3) * (1 + (1 / 2 : ℝ) * ((m + 3 : ℝ) ^ 2 * (τ s) ^ (m + 1))) := by
          rw [hsub]; ring
  have h1' : Tendsto (fun s ↦ 1 + (1 / 2 : ℝ) * ((m + 3 : ℝ) ^ 2 * (τ s) ^ (m + 1)))
      (𝓝[≠] 0) (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.mul h0'))
  refine ⟨?_, ?_⟩
  · have ht : Tendsto (fun s : ℝ ↦ -(1 / 2 : ℝ) + (τ s / s) ^ 2 *
        ((τ s) ^ (m + 1) * (1 + (1 / 2 : ℝ) * ((m + 3 : ℝ) ^ 2 * (τ s) ^ (m + 1)))))
        (𝓝[≠] 0) (𝓝 (-(1 / 2 : ℝ) + (1 : ℝ) ^ 2 * (0 * 1))) :=
      (tendsto_const_nhds (x := -(1 / 2 : ℝ))).add ((hratio.pow 2).mul (h0'.mul h1'))
    rw [show -(1 / 2 : ℝ) + (1 : ℝ) ^ 2 * (0 * 1) = -1 / 2 by norm_num] at ht
    refine ht.congr' ?_
    filter_upwards [hf_id, self_mem_nhdsWithin] with s hfid hs0
    have hsne : s ≠ 0 := mem_compl_singleton_iff.mp hs0
    have : f s / s ^ 2 = -(1 / 2 : ℝ) + (f s + (1 / 2 : ℝ) * s ^ 2) / s ^ 2 := by
      field_simp [hsne]; ring
    rw [this, hfid]; field_simp [hsne]; ring
  · refine (by simpa using (hratio.pow (m + 3)).mul h1' :
        Tendsto (fun s ↦ (τ s / s) ^ (m + 3) *
          (1 + (1 / 2 : ℝ) * ((m + 3 : ℝ) ^ 2 * (τ s) ^ (m + 1)))) (𝓝[≠] 0) (𝓝 1)).congr' ?_
    filter_upwards [hf_id, self_mem_nhdsWithin] with s hfid _
    rw [hfid, div_pow]; ring

private lemma linearIndependent_of_poly_asymptotic {N : ℕ} (f : Fin (N + 1) → ℝ → ℝ)
    (hf1 : ∀ m, Tendsto (fun s ↦ f m s / s ^ 2) (𝓝[≠] 0) (𝓝 (-1 / 2)))
    (hf2 : ∀ m, Tendsto (fun s ↦ (f m s + (1 / 2 : ℝ) * s ^ 2) / s ^ (m.1 + 3)) (𝓝[≠] 0) (𝓝 1))
    {c : Fin (N + 1) → ℝ} (hsum : ∀ᶠ s in 𝓝[≠] 0, ∑ m : Fin (N + 1), c m * f m s = 0) :
    ∀ m, c m = 0 := by
  have hsum_c : ∑ m : Fin (N + 1), c m = 0 := by
    have ht1 : Tendsto (fun s ↦ ∑ m : Fin (N + 1), c m * (f m s / s ^ 2))
        (𝓝[≠] 0) (𝓝 (∑ m : Fin (N + 1), c m * (-1 / 2 : ℝ))) :=
      tendsto_finsetSum _ fun m _ ↦ tendsto_const_nhds.mul (hf1 m)
    have h0 : (fun s ↦ ∑ m : Fin (N + 1), c m * (f m s / s ^ 2)) =ᶠ[𝓝[≠] 0] 0 := by
      filter_upwards [hsum] with s hs
      calc ∑ m, c m * (f m s / s ^ 2) = (∑ m, c m * f m s) / s ^ 2 := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun m _ ↦ by ring
        _ = 0 := by rw [hs, zero_div]
    have heq := tendsto_nhds_unique (ht1.congr' h0) tendsto_const_nhds
    rw [← Finset.sum_mul] at heq; exact (mul_eq_zero.mp heq).resolve_right (by norm_num)
  have hmain : ∀ k : ℕ, k ≤ N + 1 → ∀ j : Fin (N + 1), j.1 < k → c j = 0 := by
    intro k; induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro hk j hj
      by_cases hjk : j.1 < k
      · exact ih (by omega) j hjk
      · suffices ∀ idx : Fin (N + 1), idx.1 = k → c idx = 0 from this j (by omega)
        intro idx hidx
        have hterm : Tendsto (fun s ↦ ∑ m : Fin (N + 1),
            c m * ((f m s + (1 / 2 : ℝ) * s ^ 2) / s ^ (k + 3))) (𝓝[≠] 0) (𝓝 (c idx)) := by
          rw [← show (∑ m : Fin (N + 1), c m * if m = idx then (1 : ℝ) else 0) = c idx by simp]
          refine tendsto_finsetSum _ fun m _ ↦ ?_
          by_cases hm_lt : m.1 < k
          · simp [ih (by omega) m hm_lt, show m ≠ idx from fun h ↦ by subst h; omega]
          · by_cases hm_eq : m = idx
            · subst hm_eq; simpa [hidx] using tendsto_const_nhds.mul (hf2 m)
            · have hpow : Tendsto (fun s : ℝ ↦ s ^ (m.1 - k)) (𝓝[≠] 0) (𝓝 0) := by
                simpa [zero_pow (Nat.sub_ne_zero_of_lt (by omega : k < m.1))] using
                  ((continuous_id (X := ℝ)).continuousAt (x := (0 : ℝ)).tendsto.mono_left
                    nhdsWithin_le_nhds).pow (m.1 - k)
              have ht0 : Tendsto (fun s : ℝ ↦ c m * (s ^ (m.1 - k) *
                  ((f m s + (1 / 2 : ℝ) * s ^ 2) / s ^ (m.1 + 3)))) (𝓝[≠] 0) (𝓝 0) := by
                simpa using tendsto_const_nhds.mul (hpow.mul (hf2 m))
              simp only [hm_eq, ↓reduceIte, mul_zero]; refine ht0.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with s hs0
              rw [show m.1 + 3 = (m.1 - k) + (k + 3) by omega, pow_add]
              field_simp [mem_compl_singleton_iff.mp hs0]
        have hsum0 : (fun s ↦ ∑ m : Fin (N + 1),
            c m * ((f m s + (1 / 2 : ℝ) * s ^ 2) / s ^ (k + 3))) =ᶠ[𝓝[≠] 0] 0 := by
          filter_upwards [hsum] with s hs
          calc ∑ m, c m * ((f m s + (1 / 2 : ℝ) * s ^ 2) / s ^ (k + 3))
              = ((∑ m, c m * f m s) + (∑ m, c m) * ((1 / 2 : ℝ) * s ^ 2)) / s ^ (k + 3) := by
                  rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
                  exact Finset.sum_congr rfl fun m _ ↦ by ring
            _ = 0 := by rw [hs, hsum_c]; simp
        exact tendsto_nhds_unique (hterm.congr' hsum0) tendsto_const_nhds
  exact fun m ↦ hmain (N + 1) (le_refl _) m m.2

private def polySumPsi {n N : ℕ} (hn : 1 ≤ n) (α : Fin (N + 1) → ℝ) (τ : SpaceCoord n) : ℝ :=
  (1 / 2 : ℝ) * (∑ b : Fin n, (τ b) ^ 2) + ∑ j : Fin (N + 1), α j * (τ ⟨0, hn⟩) ^ (j.1 + 3)

private lemma polySumPsi_contDiff {n N : ℕ} (hn : 1 ≤ n) (α : Fin (N + 1) → ℝ) :
    ContDiff ℝ ∞ (polySumPsi hn α) :=
  (contDiff_const.mul (ContDiff.sum fun b _ ↦ (τProj b).contDiff.pow 2)).add
    (ContDiff.sum fun j _ ↦ contDiff_const.mul ((τProj ⟨0, hn⟩).contDiff.pow (j.1 + 3)))

private lemma polySumPsi_coordinateDeriv {n N : ℕ} (hn : 1 ≤ n) (α : Fin (N + 1) → ℝ)
    (τ : SpaceCoord n) (a : Fin n) :
    TauCeti.coordinateDeriv [a] (polySumPsi hn α) τ = τ a +
      if a = ⟨0, hn⟩ then ∑ j : Fin (N + 1),
        α j * ((j.1 + 3 : ℕ) : ℝ) * (τ ⟨0, hn⟩) ^ (j.1 + 2) else 0 := by
  have h1 := (HasFDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) ↦
    HasFDerivAt.pow ((τProj b).hasFDerivAt (x := τ)) 2).const_mul (1 / 2 : ℝ)
  have h2 := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
    (HasFDerivAt.pow ((τProj ⟨0, hn⟩).hasFDerivAt (x := τ)) (j.1 + 3)).const_mul (α j)
  have hfd : HasFDerivAt (polySumPsi hn α) _ τ := h1.add h2
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hfd.fderiv]
  simp only [add_apply, sum_apply, smul_apply, smul_eq_mul, τProj, PiLp.proj_apply]
  have hproj : ∀ d : Fin n, (EuclideanSpace.single a (1 : ℝ)) d = if d = a then 1 else 0 :=
    fun d ↦ by rw [← spaceBasis_def, spaceBasis_apply, eq_comm]
  have hsum1 : (1 / 2 : ℝ) * ∑ b : Fin n,
      (2 : ℕ) • τ b ^ (2 - 1) * (EuclideanSpace.single a (1 : ℝ)) b = τ a := by
    simp_rw [hproj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      nsmul_eq_mul, Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 by rfl, pow_one]; ring
  rw [hsum1, hproj ⟨0, hn⟩]; congr 1
  by_cases ha : a = ⟨0, hn⟩
  · subst ha; simp only [ite_true, mul_one]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show j.1 + 3 - 1 = j.1 + 2 by omega, nsmul_eq_mul]; push_cast; ring
  · simp [ha, Ne.symm ha]

private lemma polySumPsi_single_deriv {n N : ℕ} (hn : 1 ≤ n) (m : Fin (N + 1))
    (τ : SpaceCoord n) (a : Fin n) :
    TauCeti.coordinateDeriv [a] (polySumPsi hn (Pi.single m (1 : ℝ))) τ =
      τ a + if a = ⟨0, hn⟩ then ((m.1 + 3 : ℕ) : ℝ) * (τ ⟨0, hn⟩) ^ (m.1 + 2) else 0 := by
  rw [polySumPsi_coordinateDeriv]; congr 1; split_ifs
  · rw [Finset.sum_eq_single m (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
  · rfl

private lemma polySumPsi_deriv_zero {n N : ℕ} (hn : 1 ≤ n) (α : Fin (N + 1) → ℝ) (a : Fin n) :
    TauCeti.coordinateDeriv [a] (polySumPsi hn α) 0 = 0 := by
  rw [polySumPsi_coordinateDeriv]; simp only [PiLp.zero_apply, zero_add, ite_eq_right_iff]
  intro _; exact Finset.sum_eq_zero fun j _ ↦ by simp [zero_pow (by omega : j.1 + 2 ≠ 0)]

private lemma negId_isInvertible (k : ℕ) :
    (-ContinuousLinearMap.id ℝ (SpaceCoord k)).IsInvertible :=
  ⟨ContinuousLinearEquiv.ofBijective (-ContinuousLinearMap.id ℝ (SpaceCoord k))
    (LinearMap.ker_eq_bot.mpr neg_injective) (LinearMap.range_eq_top.mpr neg_surjective), rfl⟩

private lemma polySumPsi_fderiv_zero {n N : ℕ} (hn : 1 ≤ n) (α : Fin (N + 1) → ℝ) (Φ : ℝ → ℝ) :
    fderiv ℝ (fun τ ↦ nParamStationaryMap Φ (polySumPsi hn α) ((0, 0), τ)) 0 =
      -ContinuousLinearMap.id ℝ (SpaceCoord n) := by
  have heq : (fun τ ↦ nParamStationaryMap Φ (polySumPsi hn α) ((0, 0), τ)) =
      fun τ ↦ -τ - (EuclideanSpace.equiv (Fin n) ℝ).symm (fun a ↦ if a = ⟨0, hn⟩ then
        ∑ j : Fin (N + 1), α j * ((j.1 + 3 : ℕ) : ℝ) * (τ ⟨0, hn⟩) ^ (j.1 + 2) else 0) := by
    ext τ a; simp [polySumPsi_coordinateDeriv]; ring
  rw [heq]
  have hpi : HasFDerivAt (fun τ : SpaceCoord n ↦ fun a : Fin n ↦
      if a = ⟨0, hn⟩ then ∑ j : Fin (N + 1),
        α j * ((j.1 + 3 : ℕ) : ℝ) * (τ ⟨0, hn⟩) ^ (j.1 + 2) else 0)
      (ContinuousLinearMap.pi fun _ ↦ (0 : SpaceCoord n →L[ℝ] ℝ)) 0 := by
    refine hasFDerivAt_pi.mpr fun a ↦ ?_
    by_cases ha : a = ⟨0, hn⟩
    · simp only [ha, ↓reduceIte]
      have hterm : ∀ j : Fin (N + 1), HasFDerivAt
          (fun τ : SpaceCoord n ↦ α j * ((j.1 + 3 : ℕ) : ℝ) * (τ ⟨0, hn⟩) ^ (j.1 + 2))
          (0 : SpaceCoord n →L[ℝ] ℝ) 0 := fun j ↦ by
        have hp := (((τProj ⟨0, hn⟩).hasFDerivAt (x := (0 : SpaceCoord n))).pow (j.1 + 2)).const_mul
          (α j * ((j.1 + 3 : ℕ) : ℝ))
        simpa [τProj, zero_pow (by omega : j.1 + 1 ≠ 0)] using hp
      simpa [Finset.sum_const_zero] using HasFDerivAt.fun_sum fun j _ ↦ hterm j
    · simp only [ha, ↓reduceIte]; exact hasFDerivAt_const _ _
  have h2 : HasFDerivAt (fun τ : SpaceCoord n ↦ (EuclideanSpace.equiv (Fin n) ℝ).symm
      (fun a ↦ if a = ⟨0, hn⟩ then ∑ j : Fin (N + 1),
        α j * ((j.1 + 3 : ℕ) : ℝ) * (τ ⟨0, hn⟩) ^ (j.1 + 2) else 0))
      (0 : SpaceCoord n →L[ℝ] SpaceCoord n) 0 :=
    (((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap).hasFDerivAt.comp 0
      hpi).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by ext i; simp)
  have htot := (hasFDerivAt_id (0 : SpaceCoord n)).neg.sub h2
  rw [sub_zero] at htot; exact htot.fderiv

private lemma linearIndependent_polyPsi_slice {n N : ℕ} (hn : 1 ≤ n) (Φ : ℝ → ℝ)
    {V : Set (SpaceCoord n)} (hV_open : IsOpen V) (h0_V : (0 : SpaceCoord n) ∈ V)
    (τ : Fin (N + 1) → SpaceCoord n → SpaceCoord n) (hτ_c : ∀ k, ContinuousAt (τ k) 0)
    (hτ_0 : ∀ k, τ k 0 = 0) (hstat : ∀ k, ∀ x ∈ V, ∀ a : Fin n,
      nParamStationaryEq Φ (polySumPsi hn (Pi.single k (1 : ℝ))) (0, x) (τ k x) a = 0) :
    LinearIndependent ℝ (fun m : Fin (N + 1) ↦ Set.domRestrict V
      (fun x ↦ nParamFormula Φ (polySumPsi hn (Pi.single m (1 : ℝ))) (0, x) (τ m x))) := by
  rw [Fintype.linearIndependent_iff]; intro c hc m
  let idx0 : Fin n := ⟨0, hn⟩
  have hcoeff : ∀ k : Fin (N + 1), (∀ᶠ s : ℝ in 𝓝[≠] 0, s • spaceBasis idx0 ∈ V) ∧
      Tendsto (fun s : ℝ ↦ (nParamFormula Φ (polySumPsi hn (Pi.single k (1 : ℝ)))
        (0, s • spaceBasis idx0) (τ k (s • spaceBasis idx0))) / s ^ 2) (𝓝[≠] 0) (𝓝 (-1 / 2)) ∧
      Tendsto (fun s : ℝ ↦ (nParamFormula Φ (polySumPsi hn (Pi.single k (1 : ℝ)))
        (0, s • spaceBasis idx0) (τ k (s • spaceBasis idx0)) + (1 / 2 : ℝ) * s ^ 2) /
        s ^ (k.1 + 3)) (𝓝[≠] 0) (𝓝 1) := by
    intro k
    have hsmul_c : ContinuousAt (fun s : ℝ ↦ s • spaceBasis idx0) 0 :=
      (continuous_id.smul continuous_const).continuousAt
    have hline : ∀ᶠ s : ℝ in 𝓝 0, s • spaceBasis idx0 ∈ V :=
      hsmul_c.tendsto (by simpa using hV_open.mem_nhds h0_V)
    have hcont : Tendsto (fun s : ℝ ↦ τ k (s • spaceBasis idx0) idx0) (𝓝 0) (𝓝 0) := by
      have ht := ((τProj idx0).continuous.tendsto (τ k 0)).comp
        ((hτ_c k).tendsto.comp (by simpa using hsmul_c.tendsto))
      change Tendsto (fun s : ℝ ↦ τProj idx0 (τ k (s • spaceBasis idx0)))
        (𝓝 0) (𝓝 (τProj idx0 (τ k 0))) at ht
      rw [hτ_0 k, map_zero] at ht; exact ht
    have hother : ∀ᶠ s : ℝ in 𝓝 0, ∀ a : Fin n, a ≠ idx0 → τ k (s • spaceBasis idx0) a = 0 := by
      filter_upwards [hline] with s hs a ha
      have ha' : a ≠ ⟨0, hn⟩ := ha
      have hst := hstat k (s • spaceBasis idx0) hs a
      simp only [nParamStationaryEq_apply, zero_mul, sub_zero, polySumPsi_single_deriv,
        PiLp.smul_apply, smul_eq_mul, spaceBasis_apply, idx0, ha', ↓reduceIte, add_zero] at hst
      linarith
    have heq : ∀ᶠ s : ℝ in 𝓝 0, s = τ k (s • spaceBasis idx0) idx0 +
        (k.1 + 3 : ℝ) * (τ k (s • spaceBasis idx0) idx0) ^ (k.1 + 2) := by
      filter_upwards [hline] with s hs
      have hst := hstat k (s • spaceBasis idx0) hs idx0
      simp only [nParamStationaryEq_apply, zero_mul, sub_zero, PiLp.smul_apply, smul_eq_mul,
        spaceBasis_apply, ↓reduceIte, mul_one, polySumPsi_single_deriv, idx0] at hst
      norm_cast at hst ⊢; linarith
    have hf : ∀ᶠ s : ℝ in 𝓝 0, nParamFormula Φ (polySumPsi hn (Pi.single k (1 : ℝ)))
        (0, s • spaceBasis idx0) (τ k (s • spaceBasis idx0)) =
        -s * τ k (s • spaceBasis idx0) idx0 + (1 / 2 : ℝ) * (τ k (s • spaceBasis idx0) idx0) ^ 2 +
        (τ k (s • spaceBasis idx0) idx0) ^ (k.1 + 3) := by
      filter_upwards [hother] with s ho
      have h1 : ∑ a : Fin n, (s • spaceBasis idx0) a * τ k (s • spaceBasis idx0) a =
          s * τ k (s • spaceBasis idx0) idx0 := by
        rw [Finset.sum_eq_single idx0 (fun a _ ha ↦ by simp [spaceBasis_apply, ha]) (by simp)]
        simp [spaceBasis_apply]
      have h2 : ∑ b : Fin n, (τ k (s • spaceBasis idx0) b) ^ 2 =
          (τ k (s • spaceBasis idx0) idx0) ^ 2 :=
        Finset.sum_eq_single idx0 (fun a _ ha ↦ by rw [ho a ha]; ring) (by simp)
      have h3 : ∑ j : Fin (N + 1), (Pi.single (M := fun _ : Fin (N + 1) ↦ ℝ) k (1 : ℝ) j) *
          (τ k (s • spaceBasis idx0) idx0) ^ (j.1 + 3) =
          (τ k (s • spaceBasis idx0) idx0) ^ (k.1 + 3) := by
        rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj]) (by simp)]; simp
      simp only [nParamFormula_apply, zero_mul, add_zero, polySumPsi, h1, h2, h3, idx0]; ring
    have hasym := poly_tau_nParam_asymptotic hcont heq hf
    exact ⟨hline.filter_mono nhdsWithin_le_nhds, hasym.1, hasym.2⟩
  have hsum_ev : ∀ᶠ s : ℝ in 𝓝[≠] 0, ∑ k : Fin (N + 1), c k *
      nParamFormula Φ (polySumPsi hn (Pi.single k (1 : ℝ))) (0, s • spaceBasis idx0)
        (τ k (s • spaceBasis idx0)) = 0 := by
    filter_upwards [(hcoeff 0).1] with s hs
    simpa [Set.domRestrict_apply, Finset.sum_apply] using
      congrArg (fun g : V → ℝ ↦ g ⟨s • spaceBasis idx0, hs⟩) hc
  exact linearIndependent_of_poly_asymptotic _ (fun k ↦ (hcoeff k).2.1) (fun k ↦ (hcoeff k).2.2)
    hsum_ev m

/-- **Infinite-dimensional breadth at `t = 0` for arbitrary `Φ`.** -/
theorem exists_nParam_linearIndependent_at_time_zero {n : ℕ} (hn : 1 ≤ n) (Φ : ℝ → ℝ) (N : ℕ) :
    ∃ (V : Set (SpaceCoord n)) (Ψ : Fin (N + 1) → SpaceCoord n → ℝ)
      (τMap : Fin (N + 1) → SpaceCoord n → SpaceCoord n),
      IsOpen V ∧ (0 : SpaceCoord n) ∈ V ∧ (∀ m, ContDiff ℝ ∞ (Ψ m)) ∧
      (∀ m, ContDiffOn ℝ 1 (τMap m) V) ∧
      (∀ m, ∀ x ∈ V, ∀ a : Fin n, nParamStationaryEq Φ (Ψ m) (0, x) (τMap m x) a = 0) ∧
      LinearIndependent ℝ (fun m : Fin (N + 1) ↦
        Set.domRestrict V (fun x ↦ nParamFormula Φ (Ψ m) (0, x) (τMap m x))) := by
  have hex : ∀ m : Fin (N + 1), ∃ (Vm : Set (SpaceCoord n)) (τm : SpaceCoord n → SpaceCoord n),
      IsOpen Vm ∧ (0 : SpaceCoord n) ∈ Vm ∧ ContDiffOn ℝ 1 τm Vm ∧ τm 0 = 0 ∧
      (∀ x ∈ Vm, ∀ a : Fin n,
        nParamStationaryEq Φ (polySumPsi hn (Pi.single m (1 : ℝ))) (0, x) (τm x) a = 0) := by
    intro m
    let F_x : SpaceCoord n × SpaceCoord n → SpaceCoord n :=
      fun q ↦ nParamStationaryMap Φ (polySumPsi hn (Pi.single m (1 : ℝ))) ((0, q.1), q.2)
    have hF_c1 : ContDiff ℝ 1 F_x :=
      ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap).contDiff.comp
        (contDiff_pi.mpr fun a ↦ by
          have heq : (fun q : SpaceCoord n × SpaceCoord n ↦ F_x q a) = fun q ↦
              q.1 a - TauCeti.coordinateDeriv [a] (polySumPsi hn (Pi.single m (1 : ℝ))) q.2 := by
            ext q; simp [F_x]
          change ContDiff ℝ 1 (fun q ↦ F_x q a); rw [heq]
          exact ((τProj a).contDiff.comp contDiff_fst).sub
            ((ContDiff.coordinateDeriv_of_le (polySumPsi_contDiff hn _) [a] (by simp)).comp
              contDiff_snd))
    have hi : (fderiv ℝ F_x (0, 0) ∘L
        ContinuousLinearMap.inr ℝ (SpaceCoord n) (SpaceCoord n)).IsInvertible := by
      have hc := (hF_c1.contDiffAt (x := ((0 : SpaceCoord n), (0 : SpaceCoord n)))
        |>.differentiableAt one_ne_zero).hasFDerivAt.comp (0 : SpaceCoord n)
        ((hasFDerivAt_const (0 : SpaceCoord n) (0 : SpaceCoord n)).prodMk (hasFDerivAt_id 0))
      have hinr : fderiv ℝ F_x (0, 0) ∘L ContinuousLinearMap.inr ℝ (SpaceCoord n) (SpaceCoord n) =
          -ContinuousLinearMap.id ℝ (SpaceCoord n) :=
        hc.fderiv.symm.trans (polySumPsi_fderiv_zero hn (Pi.single m (1 : ℝ)) Φ)
      rw [hinr]; exact negId_isInvertible n
    obtain ⟨U, hU_open, h0_U, hτ_on⟩ :=
      hF_c1.contDiffOn.exists_isOpen_contDiffOn_implicitFunction isOpen_univ (mem_univ _)
        one_ne_zero hi
    let τm := (hF_c1.contDiffOn.contDiffAt (isOpen_univ.mem_nhds (mem_univ _))).implicitFunction
      one_ne_zero hi
    have hτ_eq : ∀ᶠ x in 𝓝 0, F_x (x, τm x) = 0 := by
      have h00 : F_x (0, 0) = 0 := by ext a; simp [F_x, polySumPsi_deriv_zero]
      simpa [h00] using ContDiffAt.eventually_apply_implicitFunction _ one_ne_zero hi
    obtain ⟨W, hW_sub, hW_open, h0_W⟩ := mem_nhds_iff.mp hτ_eq
    exact ⟨U ∩ W, τm, hU_open.inter hW_open, ⟨h0_U, h0_W⟩, hτ_on.mono inter_subset_left,
      ContDiffAt.implicitFunction_apply_self _ one_ne_zero hi,
      fun x hx a ↦ by simpa [F_x] using congrArg (fun v : SpaceCoord n ↦ v a) (hW_sub hx.2)⟩
  choose Vm τm hVm_open h0_Vm hτm_c1 hτm_0 hstat_m using hex
  let V := ⋂ m : Fin (N + 1), Vm m
  have hV_open : IsOpen V := isOpen_iInter_of_finite hVm_open
  exact ⟨V, fun m ↦ polySumPsi hn (Pi.single m (1 : ℝ)), τm, hV_open, mem_iInter.mpr h0_Vm,
    fun m ↦ polySumPsi_contDiff hn _, fun m ↦ (hτm_c1 m).mono (iInter_subset _ m),
    fun m x hx a ↦ hstat_m m x (mem_iInter.mp hx m) a,
    linearIndependent_polyPsi_slice hn Φ hV_open (mem_iInter.mpr h0_Vm) τm
      (fun m ↦ (hτm_c1 m).continuousOn.continuousAt ((hVm_open m).mem_nhds (h0_Vm m)))
      hτm_0 (fun m x hx a ↦ hstat_m m x (mem_iInter.mp hx m) a)⟩

/-- **Infinite-dimensional breadth for local `C^2` solutions of `u_a u_a = F(u_t)`.** -/
theorem exists_nParam_linearIndependent {n : ℕ} (hn : 1 ≤ n) {F Φ : ℝ → ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ 0) (hF : ∀ᶠ s in 𝓝 0, F (Φ s) = s) (N : ℕ) :
    ∃ (Ω : Set (Spacetime n)) (Ψ : Fin (N + 1) → SpaceCoord n → ℝ)
      (τMap : Fin (N + 1) → Spacetime n → SpaceCoord n),
      IsOpen Ω ∧ ((0 : ℝ), (0 : SpaceCoord n)) ∈ Ω ∧ (∀ m, ContDiff ℝ ∞ (Ψ m)) ∧
      (∀ m, ContDiffOn ℝ 1 (τMap m) Ω) ∧
      (∀ m, IsModifiedEikonalSolOn F Ω (fun p ↦ nParamFormula Φ (Ψ m) p (τMap m p))) ∧
      (∀ m, spatialHessianRank (fun p ↦ nParamFormula Φ (Ψ m) p (τMap m p)) (0, 0) = n) ∧
      LinearIndependent ℝ (fun m : Fin (N + 1) ↦
        Set.domRestrict Ω (fun p ↦ nParamFormula Φ (Ψ m) p (τMap m p))) := by
  have hex : ∀ m : Fin (N + 1), ∃ (Ωm : Set (Spacetime n)) (τm : Spacetime n → SpaceCoord n),
      IsOpen Ωm ∧ ((0 : ℝ), (0 : SpaceCoord n)) ∈ Ωm ∧ ContDiffOn ℝ 1 τm Ωm ∧ τm (0, 0) = 0 ∧
      (∀ p ∈ Ωm, ∀ a : Fin n,
        nParamStationaryEq Φ (polySumPsi hn (Pi.single m (1 : ℝ))) p (τm p) a = 0) ∧
      IsModifiedEikonalSolOn F Ωm
        (fun p ↦ nParamFormula Φ (polySumPsi hn (Pi.single m (1 : ℝ))) p (τm p)) ∧
      spatialHessianRank
        (fun p ↦ nParamFormula Φ (polySumPsi hn (Pi.single m (1 : ℝ))) p (τm p)) (0, 0) = n := by
    intro m
    have hi : (fderiv ℝ (fun τ ↦
        nParamStationaryMap Φ (polySumPsi hn (Pi.single m (1 : ℝ))) ((0, 0), τ)) 0).IsInvertible :=
      by rw [polySumPsi_fderiv_zero]; exact negId_isInvertible n
    obtain ⟨Ωm, τm, hΩm, h0, hτm, hτ0, hstat, _, hsol, hrank, _⟩ :=
      exists_isModifiedEikonalSolOn_nParam_of_nondegenerate
        (fun a ↦ by simp [polySumPsi_deriv_zero]) (by simpa using hΦ)
        ((polySumPsi_contDiff hn _).of_le (by norm_num)).contDiffAt (by simpa using hF) hi
    exact ⟨Ωm, τm, hΩm, h0, hτm, hτ0, hstat, hsol, hrank⟩
  choose Ωm τm hΩm_open h0_Ωm hτm_c1 hτm_0 hstat_m hsol_m hrank_m using hex
  let Ω := ⋂ m : Fin (N + 1), Ωm m
  have hΩ_open : IsOpen Ω := isOpen_iInter_of_finite hΩm_open
  have h0_Ω : ((0 : ℝ), (0 : SpaceCoord n)) ∈ Ω := mem_iInter.mpr h0_Ωm
  have hslice := linearIndependent_polyPsi_slice hn Φ
    (hΩ_open.preimage (continuous_const.prodMk continuous_id)) h0_Ω (fun m x ↦ τm m (0, x))
    (fun m ↦ ((hτm_c1 m).continuousOn.continuousAt
      ((hΩm_open m).mem_nhds (h0_Ωm m))).comp (continuous_const.prodMk continuous_id).continuousAt)
    hτm_0 (fun m x hx a ↦ hstat_m m (0, x) (mem_iInter.mp hx m) a)
  refine ⟨Ω, fun m ↦ polySumPsi hn (Pi.single m (1 : ℝ)), τm, hΩ_open, h0_Ω,
    fun m ↦ polySumPsi_contDiff hn _, fun m ↦ (hτm_c1 m).mono (iInter_subset _ m),
    fun m ↦ (hsol_m m).mono (iInter_subset _ m), hrank_m, ?_⟩
  rw [Fintype.linearIndependent_iff] at hslice ⊢
  intro c hc m; apply hslice c _ m; ext ⟨x, hx⟩
  simpa [Set.domRestrict_apply, Finset.sum_apply] using
    congrArg (fun g : Ω → ℝ ↦ g ⟨(0, x), hx⟩) hc

private lemma polyFamily_stationaryMap_contDiffOn {n N : ℕ} (hn : 1 ≤ n) {Φ : ℝ → ℝ}
    {UΦ : Set ℝ} {V₀ : Set (SpaceCoord n)} (hUΦ : IsOpen UΦ) (hΦ : ContDiffOn ℝ 2 Φ UΦ)
    (hmaps : MapsTo (fun τ : SpaceCoord n ↦ ∑ b : Fin n, (τ b) ^ 2) V₀ UΦ) :
    ContDiffOn ℝ 1 (fun q : ((Fin (N + 1) → ℝ) × Spacetime n) × SpaceCoord n ↦
      nParamStationaryMap Φ (polySumPsi hn q.1.1) (q.1.2, q.2)) (Set.univ ×ˢ V₀) := by
  let idx0 : Fin n := ⟨0, hn⟩
  have hsq : ContDiffOn ℝ 1 (fun τ : SpaceCoord n ↦ ∑ b : Fin n, (τ b) ^ 2) V₀ :=
    ContDiffOn.sum fun b _ ↦ (τProj b).contDiff.contDiffOn.pow 2
  have hdΦ : ContDiffOn ℝ 1 (fun q : ((Fin (N + 1) → ℝ) × Spacetime n) × SpaceCoord n ↦
      deriv Φ (∑ b : Fin n, (q.2 b) ^ 2)) (Set.univ ×ˢ V₀) :=
    ((hΦ.deriv_of_isOpen hUΦ (by norm_num)).comp hsq hmaps).comp contDiffOn_snd (fun _ h ↦ h.2)
  have hpt : ContDiff ℝ 1 (fun q : ((Fin (N + 1) → ℝ) × Spacetime n) × SpaceCoord n ↦ q.1.2) :=
    contDiff_snd.comp contDiff_fst
  have hα : ContDiff ℝ 1 (fun q : ((Fin (N + 1) → ℝ) × Spacetime n) × SpaceCoord n ↦ q.1.1) :=
    contDiff_fst.comp contDiff_fst
  refine ((EuclideanSpace.equiv (Fin n) ℝ).symm.toContinuousLinearMap).contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun a ↦ ?_)
  have hx : ContDiffOn ℝ 1 (fun q : ((Fin (N + 1) → ℝ) × Spacetime n) × SpaceCoord n ↦
      q.1.2.2 a) (Set.univ ×ˢ V₀) := ((xProj a).contDiff.comp hpt).contDiffOn
  have ht : ContDiffOn ℝ 1 (fun q : ((Fin (N + 1) → ℝ) × Spacetime n) × SpaceCoord n ↦
      q.1.2.1) (Set.univ ×ˢ V₀) := ((tProj n).contDiff.comp hpt).contDiffOn
  have hτa : ContDiffOn ℝ 1 (fun q : ((Fin (N + 1) → ℝ) × Spacetime n) × SpaceCoord n ↦
      q.2 a) (Set.univ ×ˢ V₀) := ((τProj a).contDiff.comp contDiff_snd).contDiffOn
  have hΨ : ContDiffOn ℝ 1 (fun q : ((Fin (N + 1) → ℝ) × Spacetime n) × SpaceCoord n ↦
      TauCeti.coordinateDeriv [a] (polySumPsi hn q.1.1) q.2) (Set.univ ×ˢ V₀) := by
    have heq : (fun q : ((Fin (N + 1) → ℝ) × Spacetime n) × SpaceCoord n ↦
        TauCeti.coordinateDeriv [a] (polySumPsi hn q.1.1) q.2) = fun q ↦ q.2 a +
        if a = idx0 then ∑ j : Fin (N + 1), q.1.1 j * ((j.1 + 3 : ℕ) : ℝ) *
          (q.2 idx0) ^ (j.1 + 2) else 0 := by ext q; exact polySumPsi_coordinateDeriv _ _ _ _
    rw [heq]; refine hτa.add ?_
    by_cases ha : a = idx0
    · simp only [ha, ↓reduceIte]
      exact ContDiffOn.sum fun j _ ↦ (((((ContinuousLinearMap.proj j :
        (Fin (N + 1) → ℝ) →L[ℝ] ℝ).contDiff.comp hα).contDiffOn
        (n := (1 : ℕ∞ω)) (s := Set.univ ×ˢ V₀)).mul contDiffOn_const).mul
        (((τProj idx0).contDiff.comp contDiff_snd).contDiffOn.pow (j.1 + 2)))
    · simp [ha, contDiffOn_const]
  simpa [nParamStationaryMap_apply, nParamStationaryEq_apply] using
    (hx.sub (ht.mul (((contDiffOn_const (c := (2 : ℝ))).mul hτa).mul hdΦ))).sub hΨ

private lemma polyFamily_eval_measure_pos {n N : ℕ} (hn : 1 ≤ n) (Φ : ℝ → ℝ) {δ rW : ℝ}
    (hδ_pos : 0 < δ) (hrW_pos : 0 < rW) (τMap : (Fin (N + 1) → ℝ) × Spacetime n → SpaceCoord n)
    (p_i : Fin (N + 1) → Spacetime n)
    (hp_i : ∀ i, p_i i = (0, (δ * ((i.1 : ℝ) + 1)) • spaceBasis ⟨0, hn⟩))
    (hτ_c1 : ∀ i, ContDiffAt ℝ 1 (fun α ↦ τMap (α, p_i i)) 0)
    (hτ_0 : ∀ i, τMap (0, p_i i) = (p_i i).2) :
    0 < volume ((fun α i ↦
      nParamFormula Φ (polySumPsi hn α) (p_i i) (τMap (α, p_i i))) '' Metric.ball 0 rW) := by
  let idx0 : Fin n := ⟨0, hn⟩
  let E : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) :=
    fun α i ↦ nParamFormula Φ (polySumPsi hn α) (p_i i) (τMap (α, p_i i))
  let M_mat : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    Matrix.of fun i j ↦ (δ * ((i.1 : ℝ) + 1)) ^ (j.1 + 3)
  have hE_eq : ∀ i : Fin (N + 1), (fun α ↦ E α i) = fun α ↦
      (-(∑ a : Fin n, (p_i i).2 a * τMap (α, p_i i) a) +
        (1 / 2 : ℝ) * ∑ b : Fin n, (τMap (α, p_i i) b) ^ 2) +
        ∑ j : Fin (N + 1), α j * (τMap (α, p_i i) idx0) ^ (j.1 + 3) := fun i ↦ by
    ext α; simp [E, hp_i i, nParamFormula_apply, polySumPsi]; ring
  have hE_i : ∀ i : Fin (N + 1), HasFDerivAt (fun α ↦ E α i)
      (∑ j : Fin (N + 1), (δ * ((i.1 : ℝ) + 1)) ^ (j.1 + 3) •
        (ContinuousLinearMap.proj j : (Fin (N + 1) → ℝ) →L[ℝ] ℝ)) 0 := fun i ↦ by
    have hτ_d := ((hτ_c1 i).differentiableAt one_ne_zero).hasFDerivAt
    have h1 := (HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦
      ((τProj a).hasFDerivAt.comp 0 hτ_d).const_mul ((p_i i).2 a)).neg
    have h2 := (HasFDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) ↦
      HasFDerivAt.pow ((τProj b).hasFDerivAt.comp 0 hτ_d) 2).const_mul (1 / 2 : ℝ)
    have h3 := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      (ContinuousLinearMap.proj j : (Fin (N + 1) → ℝ) →L[ℝ] ℝ).hasFDerivAt.mul
        (HasFDerivAt.pow ((τProj idx0).hasFDerivAt.comp 0 hτ_d) (j.1 + 3))
    rw [hE_eq i]; refine ((h1.add h2).add h3).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
    simp only [add_apply, neg_apply, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
      τProj, ContinuousLinearMap.proj_apply, PiLp.proj_apply, Function.comp_apply, smul_eq_mul,
      nsmul_eq_mul, Nat.cast_ofNat, show (2 - 1 : ℕ) = 1 by rfl, pow_one, Pi.zero_apply, zero_mul]
    simp_rw [hτ_0 i]
    have hp0 : (p_i i).2 idx0 = δ * ((i.1 : ℝ) + 1) := by simp [hp_i i, spaceBasis_apply, idx0]
    rw [Finset.sum_eq_single idx0 (fun a _ ha ↦ by simp [hp_i i, spaceBasis_apply, ha, idx0])
      (by simp), Finset.sum_eq_single idx0
      (fun a _ ha ↦ by simp [hp_i i, spaceBasis_apply, ha, idx0]) (by simp), hp0]
    have hkill : -(δ * ((i.1 : ℝ) + 1) * (fderiv ℝ (fun α ↦ τMap (α, p_i i)) 0 h idx0)) +
        1 / 2 * (2 * (δ * ((i.1 : ℝ) + 1)) *
          (fderiv ℝ (fun α ↦ τMap (α, p_i i)) 0 h idx0)) = 0 := by ring
    rw [hkill, zero_add]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hE_diff : HasFDerivAt E (Matrix.mulVecLin M_mat).toContinuousLinearMap 0 :=
    (hasFDerivAt_pi.mpr hE_i).congr_fderiv (ContinuousLinearMap.ext fun h ↦ by
      ext i; simp [Matrix.mulVec, dotProduct, M_mat, mul_comm])
  have hE_c1 : ContDiffAt ℝ 1 E 0 := contDiffAt_pi.mpr fun i ↦ by
    rw [hE_eq i]
    exact ((ContDiffAt.neg (ContDiffAt.sum fun a _ ↦
      contDiffAt_const.mul ((τProj a).contDiff.contDiffAt.comp 0 (hτ_c1 i)))).add
      (contDiffAt_const.mul (ContDiffAt.sum fun b _ ↦
        ((τProj b).contDiff.contDiffAt.comp 0 (hτ_c1 i)).pow 2))).add
      (ContDiffAt.sum fun j _ ↦
        ((ContinuousLinearMap.proj j : (Fin (N + 1) → ℝ) →L[ℝ] ℝ).contDiff.contDiffAt).mul
          (((τProj idx0).contDiff.contDiffAt.comp 0 (hτ_c1 i)).pow (j.1 + 3)))
  have hM_inj : Function.Injective M_mat.mulVec := by
    let v : Fin (N + 1) → ℝ := fun i ↦ δ * ((i.1 : ℝ) + 1)
    have hv_inj : Function.Injective v := fun i j hij ↦
      Fin.ext (by exact_mod_cast (by linarith [mul_left_cancel₀ hδ_pos.ne' hij] : (i.1 : ℝ) = j.1))
    have hdetM : M_mat.det ≠ 0 := by
      have hM_eq : M_mat = Matrix.diagonal (fun i ↦ (v i) ^ 3) * Matrix.vandermonde v := by
        ext i j; simp only [M_mat, Matrix.of_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply,
          v, ← pow_add, add_comm 3]
      rw [hM_eq, Matrix.det_mul, Matrix.det_diagonal]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero 3 (by positivity))
        (Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj)
    exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det M_mat).mpr
      (isUnit_iff_ne_zero.mpr hdetM))
  let eM : (Fin (N + 1) → ℝ) ≃L[ℝ] (Fin (N + 1) → ℝ) := ContinuousLinearEquiv.ofBijective
    (Matrix.mulVecLin M_mat).toContinuousLinearMap (LinearMap.ker_eq_bot.mpr hM_inj)
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp hM_inj))
  let Θ := hE_c1.toOpenPartialHomeomorph E (f' := eM) hE_diff one_ne_zero
  exact ((Θ.isOpen_image_source_inter Metric.isOpen_ball).measure_pos volume ⟨E 0, 0,
    ⟨hE_c1.mem_toOpenPartialHomeomorph_source (f' := eM) hE_diff one_ne_zero,
      Metric.mem_ball_self hrW_pos⟩, rfl⟩).trans_le
    (measure_mono (Set.image_mono inter_subset_right))

/-- **Non-containment in any differentiable `N`-parameter family.** No differentiable
`N`-parameter family `S : (Fin N → ℝ) → Spacetime n → ℝ` can contain all local `C^2` solutions
produced by `nParamFormula` on a common open neighborhood of `(0, 0)`. -/
theorem not_subset_smooth_finiteParam_nParam {n : ℕ} (hn : 1 ≤ n) {F Φ : ℝ → ℝ}
    (hΦ : ContDiffAt ℝ 2 Φ 0) (hF : ∀ᶠ s in 𝓝 0, F (Φ s) = s) (N : ℕ)
    (S : (Fin N → ℝ) → Spacetime n → ℝ) (hS : ∀ p : Spacetime n, Differentiable ℝ (fun c ↦ S c p)) :
    ∃ (Ω : Set (Spacetime n)) (Ψ : SpaceCoord n → ℝ) (τMap : Spacetime n → SpaceCoord n),
      IsOpen Ω ∧ ((0 : ℝ), (0 : SpaceCoord n)) ∈ Ω ∧ ContDiff ℝ ∞ Ψ ∧ ContDiffOn ℝ 1 τMap Ω ∧
      IsModifiedEikonalSolOn F Ω (fun p ↦ nParamFormula Φ Ψ p (τMap p)) ∧
      ∀ c : Fin N → ℝ, ¬ Set.EqOn (fun p ↦ nParamFormula Φ Ψ p (τMap p)) (S c) Ω := by
  let idx0 : Fin n := ⟨0, hn⟩
  obtain ⟨UΦ, hUΦ_open, hUΦ_mem, hΦ_on⟩ := hΦ.contDiffOn' le_rfl (by simp)
  simp only [insert_eq_of_mem (mem_univ _), univ_inter] at hΦ_on
  let V₀ : Set (SpaceCoord n) :=
    interior ((fun τ : SpaceCoord n ↦ ∑ b : Fin n, (τ b) ^ 2) ⁻¹' UΦ) ∩
      interior ((fun τ : SpaceCoord n ↦ ∑ b : Fin n, (τ b) ^ 2) ⁻¹' {s | F (Φ s) = s})
  have hsq_c : ContinuousAt (fun τ : SpaceCoord n ↦ ∑ b : Fin n, (τ b) ^ 2) 0 :=
    ((ContDiff.sum fun b _ ↦ (τProj b).contDiff.pow 2 :
      ContDiff ℝ 1 (fun τ : SpaceCoord n ↦ ∑ b : Fin n, (τ b) ^ 2))).continuous.continuousAt
  have hsq0 : (∑ b : Fin n, ((0 : SpaceCoord n) b) ^ 2) = 0 := by simp
  have hV₀_open : IsOpen V₀ := isOpen_interior.inter isOpen_interior
  have h0_V₀ : (0 : SpaceCoord n) ∈ V₀ := by
    refine ⟨mem_interior_iff_mem_nhds.mpr (hsq_c ?_), mem_interior_iff_mem_nhds.mpr (hsq_c ?_)⟩
    · dsimp only; rw [hsq0]; exact hUΦ_open.mem_nhds hUΦ_mem
    · dsimp only; rw [hsq0]; exact hF
  let G : ((Fin (N + 1) → ℝ) × Spacetime n) × SpaceCoord n → SpaceCoord n :=
    fun q ↦ nParamStationaryMap Φ (polySumPsi hn q.1.1) (q.1.2, q.2)
  have hG_c1 : ContDiffOn ℝ 1 G (Set.univ ×ˢ V₀) :=
    polyFamily_stationaryMap_contDiffOn hn hUΦ_open hΦ_on
      (fun _ h ↦ interior_subset (s := (fun τ : SpaceCoord n ↦ ∑ b : Fin n, (τ b) ^ 2) ⁻¹' UΦ) h.1)
  let pt₀ : ((Fin (N + 1) → ℝ) × Spacetime n) × SpaceCoord n := ((0, (0, 0)), 0)
  have hpt₀ : pt₀ ∈ (Set.univ ×ˢ V₀) := ⟨trivial, h0_V₀⟩
  have hG_open : IsOpen (Set.univ ×ˢ V₀ :
      Set (((Fin (N + 1) → ℝ) × Spacetime n) × SpaceCoord n)) := isOpen_univ.prod hV₀_open
  have h00 : G pt₀ = 0 := by ext a; simp [G, pt₀, polySumPsi_deriv_zero]
  have hi : (fderiv ℝ G pt₀ ∘L
      ContinuousLinearMap.inr ℝ ((Fin (N + 1) → ℝ) × Spacetime n) (SpaceCoord n)).IsInvertible := by
    have hc := ((hG_c1.contDiffAt (hG_open.mem_nhds hpt₀)).differentiableAt
      one_ne_zero).hasFDerivAt.comp (0 : SpaceCoord n)
      ((hasFDerivAt_const ((0 : Fin (N + 1) → ℝ), ((0 : ℝ), (0 : SpaceCoord n)))
        (0 : SpaceCoord n)).prodMk (hasFDerivAt_id 0))
    have hinr : fderiv ℝ G pt₀ ∘L
        ContinuousLinearMap.inr ℝ ((Fin (N + 1) → ℝ) × Spacetime n) (SpaceCoord n) =
        -ContinuousLinearMap.id ℝ (SpaceCoord n) :=
      hc.fderiv.symm.trans (polySumPsi_fderiv_zero hn 0 Φ)
    rw [hinr]; exact negId_isInvertible n
  obtain ⟨U, hU_open, hpt_U, hτ_on⟩ :=
    hG_c1.exists_isOpen_contDiffOn_implicitFunction hG_open hpt₀ one_ne_zero hi
  let τMap := (hG_c1.contDiffAt (hG_open.mem_nhds hpt₀)).implicitFunction one_ne_zero hi
  have hτ_val : τMap pt₀.1 = 0 := ContDiffAt.implicitFunction_apply_self _ one_ne_zero hi
  have hτ_eq : ∀ᶠ q in 𝓝 pt₀.1, G (q, τMap q) = 0 := by
    simpa [h00] using ContDiffAt.eventually_apply_implicitFunction
      (hG_c1.contDiffAt (hG_open.mem_nhds hpt₀)) one_ne_zero hi
  have hτ_in : ∀ᶠ q in 𝓝 pt₀.1, τMap q ∈ V₀ := by
    have hmem : V₀ ∈ 𝓝 (τMap pt₀.1) := by rw [hτ_val]; exact hV₀_open.mem_nhds h0_V₀
    exact (hτ_on.continuousOn.continuousAt (hU_open.mem_nhds hpt_U)).tendsto hmem
  obtain ⟨rW, hrW_pos, hrW_sub⟩ : ∃ r > 0, Metric.ball (0 : Fin (N + 1) → ℝ) r ×ˢ
      Metric.ball ((0 : ℝ), (0 : SpaceCoord n)) r ⊆
      U ∩ {q | G (q, τMap q) = 0 ∧ τMap q ∈ V₀} := by
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (hU_open.mem_nhds hpt_U) (hτ_eq.and hτ_in))
    exact ⟨r, hr, fun q hq ↦ hsub (show dist q pt₀.1 < r by
      simpa [pt₀, Metric.mem_ball, Prod.dist_eq] using
        max_lt (Metric.mem_ball.mp hq.1) (Metric.mem_ball.mp hq.2))⟩
  obtain ⟨r_eq, hr_eq_pos, hr_eq_sub⟩ := Metric.mem_nhds_iff.mp
    ((hG_c1.contDiffAt (hG_open.mem_nhds hpt₀)).eventually_apply_eq_iff_implicitFunction
      one_ne_zero hi)
  let rΩ := min rW r_eq
  have hrΩ_pos : 0 < rΩ := lt_min hrW_pos hr_eq_pos
  let W : Set (Fin (N + 1) → ℝ) := Metric.ball 0 rW
  let Ω : Set (Spacetime n) := Metric.ball (0, 0) rΩ
  have hsub_ball : ∀ α ∈ W, ∀ p ∈ Ω, (α, p) ∈ U ∩ {q | G (q, τMap q) = 0 ∧ τMap q ∈ V₀} :=
    fun _ hα _ hp ↦ hrW_sub ⟨hα, Metric.ball_subset_ball (min_le_left _ _) hp⟩
  by_contra hcon; push Not at hcon
  have hcon' : ∀ α ∈ W, ∃ c : Fin N → ℝ,
      Set.EqOn (fun p ↦ nParamFormula Φ (polySumPsi hn α) p (τMap (α, p))) (S c) Ω :=
    fun α hα ↦ hcon Ω (polySumPsi hn α) (fun p ↦ τMap (α, p)) Metric.isOpen_ball
      (Metric.mem_ball_self hrΩ_pos) (polySumPsi_contDiff hn α)
      (hτ_on.comp (contDiffOn_const.prodMk contDiffOn_id) fun p hp ↦ (hsub_ball α hα p hp).1)
      (isModifiedEikonalSolOn_of_nParam Metric.isOpen_ball
        (hτ_on.comp (contDiffOn_const.prodMk contDiffOn_id) fun p hp ↦ (hsub_ball α hα p hp).1)
        (fun p hp ↦ (hΦ_on.of_le (by norm_num)).contDiffAt (hUΦ_open.mem_nhds
          (interior_subset (s := (fun τ : SpaceCoord n ↦ ∑ b : Fin n, (τ b) ^ 2) ⁻¹' UΦ)
            (hsub_ball α hα p hp).2.2.1)))
        (fun _ _ ↦ ((polySumPsi_contDiff hn α).of_le (by norm_num)).contDiffAt)
        (fun p hp ↦ interior_subset (s := (fun τ : SpaceCoord n ↦
          ∑ b : Fin n, (τ b) ^ 2) ⁻¹' {s | F (Φ s) = s}) (hsub_ball α hα p hp).2.2.2)
        (fun p hp a ↦ by
          simpa [G] using congrArg (fun v : SpaceCoord n ↦ v a) (hsub_ball α hα p hp).2.1))
  choose cMap hcMap using hcon'
  let δ : ℝ := rΩ / (2 * ((N : ℝ) + 2))
  have hδ_pos : 0 < δ := div_pos hrΩ_pos (by positivity)
  let p_i : Fin (N + 1) → Spacetime n := fun i ↦ (0, (δ * ((i.1 : ℝ) + 1)) • spaceBasis idx0)
  have hp_Ω : ∀ i : Fin (N + 1), p_i i ∈ Ω := fun i ↦ by
    have hsb : ‖spaceBasis idx0‖ = 1 := by
      have hsq : ‖spaceBasis idx0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [spaceBasis_apply]
      nlinarith [norm_nonneg (spaceBasis idx0)]
    have hi1 : (i.1 : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : i.1 + 1 ≤ N + 1)
    have hlt : δ * ((N : ℝ) + 1) < rΩ := by
      dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [hrΩ_pos]
    have hnorm : ‖(δ * ((i.1 : ℝ) + 1)) • spaceBasis idx0‖ < rΩ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), hsb, mul_one]
      exact (mul_le_mul_of_nonneg_left hi1 hδ_pos.le).trans_lt hlt
    simpa [Ω, Metric.mem_ball, Prod.dist_eq, p_i, dist_eq_norm] using hnorm
  have hτ_0 : ∀ i : Fin (N + 1), τMap (0, p_i i) = (p_i i).2 := fun i ↦ by
    have hpi : dist (p_i i) (0, 0) < rΩ := hp_Ω i
    have hp2 : dist (p_i i).2 0 < rΩ := by
      simpa [Prod.dist_eq] using lt_of_le_of_lt (le_max_right _ _) hpi
    have hdist : dist ((0, p_i i), (p_i i).2) pt₀ < r_eq := by
      simpa [pt₀, Prod.dist_eq, dist_zero_right] using max_lt
        (max_lt (hrΩ_pos.trans_le (min_le_right rW r_eq)) (hpi.trans_le (min_le_right rW r_eq)))
        (hp2.trans_le (min_le_right rW r_eq))
    have hGi : G ((0, p_i i), (p_i i).2) = 0 := by ext a; simp [G, p_i, polySumPsi_coordinateDeriv]
    exact ((hr_eq_sub hdist).mp (hGi.trans h00.symm) : τMap (0, p_i i) = (p_i i).2)
  have hτ_c1 : ∀ i : Fin (N + 1), ContDiffAt ℝ 1 (fun α ↦ τMap (α, p_i i)) 0 := fun i ↦
    (hτ_on.contDiffAt (hU_open.mem_nhds (hsub_ball 0 (Metric.mem_ball_self hrW_pos) (p_i i)
      (hp_Ω i)).1)).comp 0 (contDiffAt_id.prodMk contDiffAt_const)
  have hvol_pos := polyFamily_eval_measure_pos hn Φ hδ_pos hrW_pos τMap p_i (fun _ ↦ rfl) hτ_c1 hτ_0
  let H : Submodule ℝ (Fin (N + 1) → ℝ) :=
    LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) ↦ ℝ) (Fin.last N))
  have hH_ne : H ≠ ⊤ := fun htop ↦ by
    have h1 := (Submodule.eq_top_iff'.mp htop) (Pi.single (Fin.last N) (1 : ℝ)); simp [H] at h1
  let g : (Fin (N + 1) → ℝ) → (Fin (N + 1) → ℝ) :=
    fun y i ↦ S (fun j : Fin N ↦ y j.castSucc) (p_i i)
  have hg_diff : Differentiable ℝ g := differentiable_pi.mpr fun i ↦
    (hS (p_i i)).comp (ContinuousLinearMap.pi fun j : Fin N ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (N + 1) ↦ ℝ) j.castSucc).differentiable
  have hsub_EW : (fun α i ↦ nParamFormula Φ (polySumPsi hn α) (p_i i) (τMap (α, p_i i))) '' W ⊆
      g '' (H : Set (Fin (N + 1) → ℝ)) := by
    rintro _ ⟨α, hα, rfl⟩
    refine ⟨Fin.snoc (cMap α hα) 0, by simp [H, Fin.snoc_last], ?_⟩
    ext i; simpa [g, Fin.snoc_castSucc] using (hcMap α hα (hp_Ω i)).symm
  exact hvol_pos.not_ge ((measure_mono hsub_EW).trans_eq
    (MeasureTheory.addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      hg_diff.differentiableOn (MeasureTheory.Measure.addHaar_submodule volume H hH_ne)))

end InfiniteBreadth

/-! ### 2. Section 3 exponential-eikonal examples -/

section ExponentialExamples

/-- Equivalence between `u_a u_a = exp(u_t)` and `u_t = ln(u_a u_a)` on positive spatial
gradient norm squared (`0 < u_a u_a`). -/
theorem expEikonal_iff_logEikonal {n : ℕ} (Ω : Set (Spacetime n)) (u : Spacetime n → ℝ) :
    IsModifiedEikonalSolOn Real.exp Ω u ↔
      ContDiffOn ℝ 1 u Ω ∧
        ∀ p ∈ Ω, timeDeriv u p = Real.log (spaceGradNormSq u p) ∧ 0 < spaceGradNormSq u p := by
  rw [isModifiedEikonalSolOn_iff]
  refine and_congr_right fun _ ↦ ⟨fun h p hp ↦ ?_, fun h p hp ↦ ?_⟩
  · have hq := h p hp; exact ⟨by rw [hq, Real.log_exp], hq ▸ Real.exp_pos _⟩
  · obtain ⟨ht, hpos⟩ := h p hp; rw [ht, Real.exp_log hpos]

/-- Zero-rank affine solutions of `u_a u_a = exp(u_t)` on `Set.univ`. -/
theorem isModifiedEikonalSolOn_exp_affine_iff {n : ℕ} (c₀ : ℝ) (cVec : SpaceCoord n) (c : ℝ) :
    IsModifiedEikonalSolOn Real.exp Set.univ
        (fun p : Spacetime n ↦ c₀ * p.1 + (∑ a : Fin n, cVec a * p.2 a) + c) ↔
      ∑ a : Fin n, (cVec a) ^ 2 = Real.exp c₀ :=
  isModifiedEikonalSolOn_affine_iff Real.exp c₀ cVec c

/-- Zero-rank affine solutions of `u_t = ln(u_a u_a)` on `Set.univ`. -/
theorem logEikonal_affine_iff {n : ℕ} (c₀ : ℝ) (cVec : SpaceCoord n) (c : ℝ) :
    (ContDiffOn ℝ 1
        (fun p : Spacetime n ↦ c₀ * p.1 + (∑ a : Fin n, cVec a * p.2 a) + c) Set.univ ∧
      ∀ p : Spacetime n,
        timeDeriv (fun q : Spacetime n ↦ c₀ * q.1 + (∑ a : Fin n, cVec a * q.2 a) + c) p =
          Real.log (spaceGradNormSq
            (fun q : Spacetime n ↦ c₀ * q.1 + (∑ a : Fin n, cVec a * q.2 a) + c) p) ∧
        0 < spaceGradNormSq
          (fun q : Spacetime n ↦ c₀ * q.1 + (∑ a : Fin n, cVec a * q.2 a) + c) p) ↔
      ∑ a : Fin n, (cVec a) ^ 2 = Real.exp c₀ := by
  simpa using (expEikonal_iff_logEikonal Set.univ _).symm.trans
    (isModifiedEikonalSolOn_exp_affine_iff c₀ cVec c)

/-- `n`-parameter general solution for `u_a u_a = exp(u_t)` and `u_t = ln(u_a u_a)`. -/
theorem isModifiedEikonalSolOn_exp_of_nParam {n : ℕ} {Ψ : SpaceCoord n → ℝ}
    {τMap : Spacetime n → SpaceCoord n} {Ω : Set (Spacetime n)} (hΩ : IsOpen Ω)
    (hτ : ContDiffOn ℝ 1 τMap Ω) (hΨ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Ψ (τMap p))
    (hpos : ∀ p ∈ Ω, 0 < ∑ b : Fin n, (τMap p b) ^ 2)
    (hstat : ∀ p ∈ Ω, ∀ a : Fin n, p.2 a - p.1 * (2 * τMap p a / ∑ b : Fin n, (τMap p b) ^ 2) -
      TauCeti.coordinateDeriv [a] Ψ (τMap p) = 0) :
    IsModifiedEikonalSolOn Real.exp Ω (fun p ↦ nParamFormula Real.log Ψ p (τMap p)) ∧
      ∀ p ∈ Ω,
        timeDeriv (fun q ↦ nParamFormula Real.log Ψ q (τMap q)) p =
          Real.log (spaceGradNormSq (fun q ↦ nParamFormula Real.log Ψ q (τMap q)) p) ∧
        0 < spaceGradNormSq (fun q ↦ nParamFormula Real.log Ψ q (τMap q)) p := by
  have hsol := isModifiedEikonalSolOn_of_nParam hΩ hτ
    (fun p hp ↦ (Real.contDiffAt_log (n := 1)).mpr (hpos p hp).ne') hΨ
    (fun p hp ↦ Real.exp_log (hpos p hp))
    (fun p hp a ↦ by
      rw [nParamStationaryEq_apply, Real.deriv_log, ← div_eq_mul_inv]; exact hstat p hp a)
  exact ⟨hsol, ((expEikonal_iff_logEikonal Ω _).mp hsol).2⟩

/-- Explicit closed-form `n`-parameter exponential eikonal witness (`Ψ = 0`):
`u(t, x) = -2t + t ln(4t^2 / ‖x‖^2)` on `{ (t, x) | t ≠ 0 ∧ x ≠ 0 }`. -/
def expNParamExplicit {n : ℕ} (p : Spacetime n) : ℝ :=
  -2 * p.1 + p.1 * Real.log (4 * p.1 ^ 2 / ∑ b : Fin n, (p.2 b) ^ 2)

/-- Coordinate evaluation of `expNParamExplicit`. -/
@[simp] theorem expNParamExplicit_apply {n : ℕ} (p : Spacetime n) :
    expNParamExplicit p =
      -2 * p.1 + p.1 * Real.log (4 * p.1 ^ 2 / ∑ b : Fin n, (p.2 b) ^ 2) := by rfl

/-- The explicit closed-form `n`-parameter witness `expNParamExplicit` solves both
`u_a u_a = exp(u_t)` and `u_t = ln(u_a u_a)` on `{ (t, x) | t ≠ 0 ∧ x ≠ 0 }`. -/
theorem expNParamExplicit_isModifiedEikonalSolOn (n : ℕ) :
    let Ω : Set (Spacetime n) := {p : Spacetime n | p.1 ≠ 0 ∧ p.2 ≠ 0}
    IsOpen Ω ∧ (1 ≤ n → Ω.Nonempty) ∧ IsModifiedEikonalSolOn Real.exp Ω expNParamExplicit ∧
      ∀ p ∈ Ω, timeDeriv expNParamExplicit p = Real.log (spaceGradNormSq expNParamExplicit p) ∧
        0 < spaceGradNormSq expNParamExplicit p ∧
        spaceGradNormSq expNParamExplicit p = 4 * p.1 ^ 2 / ∑ b : Fin n, (p.2 b) ^ 2 := by
  intro Ω
  have hΩ : IsOpen Ω :=
    (isOpen_ne.preimage continuous_fst).inter (isOpen_ne.preimage continuous_snd)
  have hne : 1 ≤ n → Ω.Nonempty := fun hn ↦ ⟨(1, spaceBasis ⟨0, hn⟩), one_ne_zero, fun h0 ↦ by
    have := congrArg (fun x : SpaceCoord n ↦ x ⟨0, hn⟩) h0; simp [spaceBasis_apply] at this⟩
  have hS_pos : ∀ p ∈ Ω, 0 < ∑ b : Fin n, (p.2 b) ^ 2 := fun p hp ↦ by
    simpa [EuclideanSpace.norm_sq_eq] using sq_pos_of_pos (norm_pos_iff.mpr hp.2)
  let τMap : Spacetime n → SpaceCoord n := fun p ↦ (2 * p.1 / ∑ b : Fin n, (p.2 b) ^ 2) • p.2
  have hτ_c1 : ContDiffOn ℝ 1 τMap Ω :=
    ((contDiffOn_const.mul contDiffOn_fst).div
      (ContDiffOn.sum fun b _ ↦ (xProj b).contDiff.contDiffOn.pow 2)
      fun p hp ↦ (hS_pos p hp).ne').smul contDiffOn_snd
  have hτ_sq : ∀ p ∈ Ω, ∑ b : Fin n, (τMap p b) ^ 2 = 4 * p.1 ^ 2 / ∑ b : Fin n, (p.2 b) ^ 2 :=
    fun p hp ↦ by
      have hS0 := (hS_pos p hp).ne'
      simp only [τMap, PiLp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      field_simp [hS0]; ring
  have hτ_pos : ∀ p ∈ Ω, 0 < ∑ b : Fin n, (τMap p b) ^ 2 := fun p hp ↦ by
    rw [hτ_sq p hp]; exact div_pos (mul_pos (by norm_num) (sq_pos_iff.mpr hp.1)) (hS_pos p hp)
  have hstat : ∀ p ∈ Ω, ∀ a : Fin n,
      p.2 a - p.1 * (2 * τMap p a / ∑ b : Fin n, (τMap p b) ^ 2) -
        TauCeti.coordinateDeriv [a] (fun _ : SpaceCoord n ↦ (0 : ℝ)) (τMap p) = 0 :=
    fun p hp a ↦ by
      have hder0 : TauCeti.coordinateDeriv [a] (fun _ : SpaceCoord n ↦ (0 : ℝ)) (τMap p) = 0 := by
        rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, fderiv_const_apply]; simp
      rw [hder0, hτ_sq p hp]; dsimp [τMap]; field_simp [hp.1, (hS_pos p hp).ne']; ring
  obtain ⟨hsol, hlog⟩ := isModifiedEikonalSolOn_exp_of_nParam hΩ hτ_c1
    (fun _ _ ↦ contDiffAt_const) hτ_pos hstat
  have heq : Set.EqOn (fun p ↦ nParamFormula Real.log (fun _ ↦ 0) p (τMap p))
      expNParamExplicit Ω := fun p hp ↦ by
    have hsum1 : ∑ a : Fin n, p.2 a * τMap p a = 2 * p.1 := by
      calc ∑ a : Fin n, p.2 a * τMap p a
          = (2 * p.1 / ∑ b : Fin n, (p.2 b) ^ 2) * ∑ a : Fin n, (p.2 a) ^ 2 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_; dsimp [τMap]; ring
        _ = 2 * p.1 := by field_simp [(hS_pos p hp).ne']
    simp only [nParamFormula_apply, add_zero]
    rw [hsum1, hτ_sq p hp, expNParamExplicit_apply]; ring
  have hev : ∀ p ∈ Ω, (fun q ↦ nParamFormula Real.log (fun _ ↦ 0) q (τMap q)) =ᶠ[𝓝 p]
      expNParamExplicit := fun p hp ↦ Eventually.mono (hΩ.mem_nhds hp) heq
  have hsol' : IsModifiedEikonalSolOn Real.exp Ω expNParamExplicit := by
    rw [isModifiedEikonalSolOn_iff] at hsol ⊢
    refine ⟨hsol.1.congr fun p hp ↦ (heq hp).symm, fun p hp ↦ ?_⟩
    rw [← timeDeriv_congr_nhds (hev p hp), spaceGradNormSq_def]
    simp_rw [← spaceDeriv_congr_nhds (hev p hp)]; rw [← spaceGradNormSq_def]; exact hsol.2 p hp
  refine ⟨hΩ, hne, hsol', fun p hp ↦ ?_⟩
  have hsq_eq : spaceGradNormSq expNParamExplicit p =
      spaceGradNormSq (fun q ↦ nParamFormula Real.log (fun _ ↦ 0) q (τMap q)) p := by
    simp_rw [spaceGradNormSq_def, spaceDeriv_congr_nhds (hev p hp)]
  have hlog' := hlog p hp
  rw [timeDeriv_congr_nhds (hev p hp), ← hsq_eq] at hlog'
  have ht_eq := timeDeriv_nParam_eq hΩ hτ_c1
    (fun q hq ↦ (Real.contDiffAt_log (n := 1)).mpr (hτ_pos q hq).ne')
    (fun _ _ ↦ contDiffAt_const) (fun q hq a ↦ by
      rw [nParamStationaryEq_apply, Real.deriv_log, ← div_eq_mul_inv]; exact hstat q hq a) p hp
  refine ⟨hlog'.1, hlog'.2, ?_⟩
  rw [hsq_eq, ((isModifiedEikonalSolOn_iff _ _ _).mp hsol).2 p hp, ht_eq,
    Real.exp_log (hτ_pos p hp), hτ_sq p hp]

/-- **Repaired `k`-parameter exponential general solution (`0 ≤ k ≤ n`).** -/
theorem isModifiedEikonalSolOn_exp_of_kParam {k n : ℕ} (hkn : k ≤ n)
    {w : Fin (n - k) → SpaceCoord k → ℝ} {Ψ : SpaceCoord k → ℝ} {τMap : Spacetime n → SpaceCoord k}
    {Ω : Set (Spacetime n)} (hΩ : IsOpen Ω) (hτ : ContDiffOn ℝ 1 τMap Ω)
    (hw : ∀ p ∈ Ω, ∀ m, ContDiffAt ℝ 1 (w m) (τMap p))
    (hΨ : ∀ p ∈ Ω, ContDiffAt ℝ 1 Ψ (τMap p)) (hpos : ∀ p ∈ Ω, 0 < kParamNormSq w (τMap p))
    (hstat : ∀ p ∈ Ω, ∀ b : Fin k, p.2 (Fin.castLE hkn b) -
      p.1 * (2 * (τMap p b + ∑ m : Fin (n - k), w m (τMap p) *
        TauCeti.coordinateDeriv [b] (w m) (τMap p)) / kParamNormSq w (τMap p)) -
      (∑ m : Fin (n - k), TauCeti.coordinateDeriv [b] (w m) (τMap p) * p.2 ⟨k + m.1, by omega⟩) -
      TauCeti.coordinateDeriv [b] Ψ (τMap p) = 0) :
    IsModifiedEikonalSolOn Real.exp Ω (fun p ↦ kParamFormula hkn Real.log w Ψ p (τMap p)) ∧
      ∀ p ∈ Ω,
        timeDeriv (fun q ↦ kParamFormula hkn Real.log w Ψ q (τMap q)) p =
          Real.log (spaceGradNormSq (fun q ↦ kParamFormula hkn Real.log w Ψ q (τMap q)) p) ∧
        0 < spaceGradNormSq (fun q ↦ kParamFormula hkn Real.log w Ψ q (τMap q)) p := by
  have hsol := isModifiedEikonalSolOn_of_kParam hkn hΩ hτ
    (fun p hp ↦ (Real.contDiffAt_log (n := 1)).mpr (hpos p hp).ne') hw hΨ
    (fun p hp ↦ Real.exp_log (hpos p hp))
    (fun p hp b ↦ by
      rw [kParamStationaryEq_apply, Real.deriv_log, ← div_eq_mul_inv]; exact hstat p hp b)
  exact ⟨hsol, ((expEikonal_iff_logEikonal Ω _).mp hsol).2⟩

/-- **Counterexample to the literal Section 3 `k`-parameter stationarity equation.** At `n = 2`,
`k = 1`, `w_1 = 1`, `Ψ = 0`, the literal stationarity equation `x_1 - t (2 τ_1 / τ_1^2) = 0` gives
`τ_1 = 2 t / x_1` on `{ (t, x) | 0 < t ∧ 0 < x_1 }`, whose generated function fails
`u_a u_a = exp(u_t)` at `(1, 2, 0)` (`5/4 ≠ 2 / exp 1`). -/
theorem exp_kParam_literal_stationarity_counterexample :
    let hkn : (1 : ℕ) ≤ 2 := by norm_num
    let w : Fin (2 - 1) → SpaceCoord 1 → ℝ := fun _ _ ↦ 1
    let Ψ : SpaceCoord 1 → ℝ := fun _ ↦ 0
    let Ω : Set (Spacetime 2) := {p : Spacetime 2 | 0 < p.1 ∧ 0 < p.2 0}
    let τMap : Spacetime 2 → SpaceCoord 1 := fun p ↦ (2 * p.1 / p.2 0) • spaceBasis 0
    let u : Spacetime 2 → ℝ := fun p ↦ kParamFormula hkn Real.log w Ψ p (τMap p)
    let p₀ : Spacetime 2 := (1, (2 : ℝ) • spaceBasis 0)
    IsOpen Ω ∧ p₀ ∈ Ω ∧ ContDiffOn ℝ 1 τMap Ω ∧ ContDiffOn ℝ 1 u Ω ∧
      (∀ p ∈ Ω, ∀ b : Fin 1, p.2 (Fin.castLE hkn b) -
        p.1 * (2 * τMap p b / ∑ c : Fin 1, (τMap p c) ^ 2) -
        (∑ m : Fin (2 - 1), TauCeti.coordinateDeriv [b] (w m) (τMap p) * p.2 ⟨1 + m.1, by omega⟩) -
        TauCeti.coordinateDeriv [b] Ψ (τMap p) = 0) ∧
      (∀ p ∈ Ω, 0 < kParamNormSq w (τMap p)) ∧ spaceGradNormSq u p₀ = 5 / 4 ∧
      timeDeriv u p₀ = -1 + Real.log 2 ∧ ¬ IsModifiedEikonalSolOn Real.exp Ω u := by
  intro hkn w Ψ Ω τMap u p₀
  have hΩ : IsOpen Ω := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const (xProj (n := 2) 0).continuous)
  have hp₀ : p₀ ∈ Ω := by simp [Ω, p₀, spaceBasis_apply]
  have hu_eq : ∀ p ∈ Ω,
      u p = -2 * p.1 + p.1 * Real.log ((2 * p.1 / p.2 0) ^ 2 + 1) + p.2 1 := fun p hp ↦ by
    simp only [u, kParamFormula_apply, kParamNormSq_apply, Fin.sum_univ_one, Fin.isValue,
      Fin.castLE_zero, τMap, PiLp.smul_apply, smul_eq_mul, spaceBasis_apply, ↓reduceIte, mul_one,
      w, one_pow, one_mul, Ψ, add_zero]
    rw [show (∑ m : Fin (2 - 1), p.2 ⟨1 + m.1, by omega⟩) = p.2 1 from
          by rw [Fin.sum_univ_one]; rfl,
      show -(p.2 0 * (2 * p.1 / p.2 0)) = -2 * p.1 from by field_simp [hp.2.ne'],
      show (∑ _ : Fin (2 - 1), (1 : ℝ)) = 1 from by simp]
  have hq_c1 : ContDiffOn ℝ 1 (fun p : Spacetime 2 ↦ 2 * p.1 / p.2 0) Ω :=
    (contDiffOn_const.mul contDiffOn_fst).div (xProj (n := 2) 0).contDiff.contDiffOn
      fun _ (hp : _ ∈ Ω) ↦ hp.2.ne'
  have hu_c1 : ContDiffOn ℝ 1 u Ω := by
    have hlog_c1 : ContDiffOn ℝ 1 (fun p : Spacetime 2 ↦
        Real.log ((2 * p.1 / p.2 0) ^ 2 + 1)) Ω := fun p hp ↦
      ((Real.contDiffAt_log (n := 1)).mpr (by positivity)).comp_contDiffWithinAt p
        (((hq_c1.pow 2).add contDiffOn_const) p hp)
    exact (((contDiffOn_const.mul contDiffOn_fst).add (contDiffOn_fst.mul hlog_c1)).add
      (xProj (n := 2) 1).contDiff.contDiffOn).congr fun p hp ↦ hu_eq p hp
  have hstat_lit : ∀ p ∈ Ω, ∀ b : Fin 1, p.2 (Fin.castLE hkn b) -
      p.1 * (2 * τMap p b / ∑ c : Fin 1, (τMap p c) ^ 2) -
      (∑ m : Fin (2 - 1), TauCeti.coordinateDeriv [b] (w m) (τMap p) * p.2 ⟨1 + m.1, by omega⟩) -
      TauCeti.coordinateDeriv [b] Ψ (τMap p) = 0 := fun p hp b ↦ by
    have hc : ∀ (c : ℝ),
        TauCeti.coordinateDeriv [b] (fun _ : SpaceCoord 1 ↦ c) (τMap p) = 0 := fun c ↦ by
      rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, fderiv_const_apply]; simp
    obtain rfl : b = 0 := Subsingleton.elim b 0
    rw [Fin.sum_univ_one]
    have h01 : ∑ m : Fin (2 - 1), TauCeti.coordinateDeriv [0] (w m) (τMap p) *
        p.2 ⟨1 + m.1, by omega⟩ =
        TauCeti.coordinateDeriv [0] (fun _ : SpaceCoord 1 ↦ (1 : ℝ)) (τMap p) *
          p.2 ⟨1 + 0, by omega⟩ := by
      rw [Fin.sum_univ_one]; rfl
    rw [h01, hc 1, hc 0]
    simp only [τMap, Fin.isValue, Fin.castLE_zero, PiLp.smul_apply, smul_eq_mul,
      spaceBasis_apply, ↓reduceIte, mul_one, zero_mul, sub_zero]
    field_simp [hp.1.ne', hp.2.ne']; ring
  have hfd_u : HasFDerivAt u
      ((-1 + Real.log 2) • tProj 2 + (-1 / 2 : ℝ) • xProj 0 + (1 : ℝ) • xProj 1) p₀ := by
    have hp0_x : p₀.2 0 = 2 := by simp [p₀, spaceBasis_apply]
    have hinv_d : HasFDerivAt (fun p : Spacetime 2 ↦ (p.2 0)⁻¹) ((-1 / 4 : ℝ) • xProj 0) p₀ :=
      ((hasDerivAt_inv (by rw [hp0_x]; norm_num : p₀.2 0 ≠ 0)).comp_hasFDerivAt p₀
        ((xProj (n := 2) 0).hasFDerivAt (x := p₀))).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [hp0_x, xProj]; ring)
    have hq_d : HasFDerivAt (fun p : Spacetime 2 ↦ 2 * p.1 / p.2 0)
        ((1 : ℝ) • tProj 2 + (-1 / 2 : ℝ) • xProj 0) p₀ :=
      ((((tProj 2).hasFDerivAt (x := p₀) |>.const_mul (2 : ℝ)).mul hinv_d).congr_of_eventuallyEq
        (Eventually.of_forall fun p ↦ by dsimp [tProj]; rw [div_eq_mul_inv])).congr_fderiv
        (ContinuousLinearMap.ext fun v ↦ by simp [p₀, tProj, xProj]; ring)
    have htot_d := (((tProj 2).hasFDerivAt.const_mul (-2 : ℝ)).add ((tProj 2).hasFDerivAt (x := p₀)
      |>.mul ((Real.hasDerivAt_log (by dsimp; positivity)).comp_hasFDerivAt p₀
        ((hq_d.pow 2).add (hasFDerivAt_const (1 : ℝ) p₀))))).add
      ((xProj (n := 2) 1).hasFDerivAt (x := p₀))
    refine (htot_d.congr_of_eventuallyEq (Eventually.mono (hΩ.mem_nhds hp₀) hu_eq)).congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [p₀, add_apply, smul_apply, smul_eq_mul, tProj, xProj,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      PiLp.proj_apply, add_zero, mul_one, one_mul]; norm_num; ring
  have hu_diff := hfd_u.differentiableAt
  have ht_p₀ : timeDeriv u p₀ = -1 + Real.log 2 := by
    rw [timeDeriv_eq_fderiv hu_diff, hfd_u.fderiv]; simp [tProj, xProj]
  have hsq_p₀ : spaceGradNormSq u p₀ = 5 / 4 := by
    have hx0 : spaceDeriv 0 u p₀ = -1 / 2 := by
      rw [spaceDeriv_eq_fderiv hu_diff 0, hfd_u.fderiv]; simp [tProj, xProj, spaceBasis_apply]
    have hx1 : spaceDeriv 1 u p₀ = 1 := by
      rw [spaceDeriv_eq_fderiv hu_diff 1, hfd_u.fderiv]; simp [tProj, xProj, spaceBasis_apply]
    rw [spaceGradNormSq_def, Fin.sum_univ_two, hx0, hx1]; norm_num
  refine ⟨hΩ, hp₀, hq_c1.smul contDiffOn_const, hu_c1, hstat_lit,
    fun p _ ↦ by simp only [kParamNormSq_apply, w, Fin.sum_univ_one, one_pow]; positivity,
    hsq_p₀, ht_p₀, fun hsol ↦ ?_⟩
  have heq := ((isModifiedEikonalSolOn_iff _ _ _).mp hsol).2 p₀ hp₀
  rw [hsq_p₀, ht_p₀, Real.exp_add, Real.exp_log (by norm_num), Real.exp_neg] at heq
  have hlt : (Real.exp 1)⁻¹ * 2 < 1 := by
    rw [← div_eq_inv_mul, div_lt_one (Real.exp_pos 1)]
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  linarith

/-- **Counterexample to reading `Ψ(τ_d)` literally on `n` parameters when `k < n`**
(`main.tex` lines 177, 216). At `n = 2`, `k = 1`, `F = Φ = id`, `w_1 ≡ 0`, choosing an arbitrary
function `Ψ(τ₁, τ₂) = τ₂` of `n = 2` parameters with `τ₁(t, x) = x₁ / (2 t)`, `τ₂(t, x) = x₂`
on `{(t, x) | 0 < t}` satisfies `x₁ - t (2 τ₁) - w_{1,τ₁} x₂ - Ψ_{τ₁} = 0` identically, yet
`u(t, x) = -x₁^2 / (4 t) + x₂` violates `u_a u_a = u_t` (`u_a u_a - u_t = 1 ≠ 0` at
`(1, 0, 0)`). -/
theorem kParam_literal_n_param_counterexample :
    let hkn : (1 : ℕ) ≤ 2 := by norm_num
    let Ω : Set (Spacetime 2) := {p : Spacetime 2 | 0 < p.1}
    let w : Fin (2 - 1) → SpaceCoord 1 → ℝ := fun _ _ ↦ 0
    let Ψ : SpaceCoord 2 → ℝ := fun τ ↦ τ 1
    let τMap : Spacetime 2 → SpaceCoord 2 := fun p ↦
      (EuclideanSpace.equiv (Fin 2) ℝ).symm (Fin.cases (p.2 0 / (2 * p.1)) fun _ ↦ p.2 1)
    let u : Spacetime 2 → ℝ := fun p ↦
      -p.2 0 * τMap p 0 + p.1 * ((τMap p 0) ^ 2 + (w 0 (τMap p 0 • spaceBasis 0)) ^ 2) +
        w 0 (τMap p 0 • spaceBasis 0) * p.2 1 + Ψ (τMap p)
    let p₀ : Spacetime 2 := (1, 0)
    IsOpen Ω ∧ p₀ ∈ Ω ∧ ContDiff ℝ ∞ Ψ ∧ ContDiffOn ℝ 1 τMap Ω ∧ ContDiffOn ℝ 1 u Ω ∧
      (∀ p ∈ Ω, p.2 (Fin.castLE hkn 0) - p.1 * (2 * τMap p 0) -
        TauCeti.coordinateDeriv [0] (w 0) (τMap p 0 • spaceBasis 0) * p.2 1 -
        TauCeti.coordinateDeriv [0] Ψ (τMap p) = 0) ∧
      spaceGradNormSq u p₀ = 1 ∧ timeDeriv u p₀ = 0 ∧ ¬ IsModifiedEikonalSolOn id Ω u := by
  intro hkn Ω w Ψ τMap u p₀
  have hΩ : IsOpen Ω := isOpen_lt continuous_const continuous_fst
  have hp₀ : p₀ ∈ Ω := by simp [Ω, p₀]
  have hΨ_inf : ContDiff ℝ ∞ Ψ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hτ_c1 : ContDiffOn ℝ 1 τMap Ω := by
    refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap).contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun j ↦ ?_)
    refine Fin.cases ?_ (fun _ ↦ (xProj (n := 2) 1).contDiff.contDiffOn) j
    exact (xProj (n := 2) 0).contDiff.contDiffOn.div (contDiffOn_const.mul contDiffOn_fst)
      fun _ (hp : _ ∈ Ω) ↦ (mul_pos two_pos hp).ne'
  have hu_eq : ∀ p ∈ Ω, u p = -(p.2 0) ^ 2 / (4 * p.1) + p.2 1 := fun p hp ↦ by
    have ht0 : p.1 ≠ 0 := hp.ne'
    have h0 : τMap p 0 = p.2 0 / (2 * p.1) := rfl
    have h1 : τMap p 1 = p.2 1 := rfl
    simp only [u, Ψ, w, h0, h1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, zero_mul]
    field_simp [ht0]; ring
  have hu_c1 : ContDiffOn ℝ 1 u Ω := by
    have h1 : ContDiffOn ℝ 1 (fun p : Spacetime 2 ↦ -(p.2 0) ^ 2 / (4 * p.1) + p.2 1) Ω :=
      ((((xProj (n := 2) 0).contDiff.contDiffOn.pow 2).neg).div
        (contDiffOn_const.mul contDiffOn_fst)
        fun _ (hp : _ ∈ Ω) ↦ (mul_pos (by norm_num) hp).ne').add
        (xProj (n := 2) 1).contDiff.contDiffOn
    exact h1.congr fun p hp ↦ hu_eq p hp
  have hstat : ∀ p ∈ Ω, p.2 (Fin.castLE hkn 0) - p.1 * (2 * τMap p 0) -
      TauCeti.coordinateDeriv [0] (w 0) (τMap p 0 • spaceBasis 0) * p.2 1 -
      TauCeti.coordinateDeriv [0] Ψ (τMap p) = 0 := fun p hp ↦ by
    have hw0 : TauCeti.coordinateDeriv [0] (w 0) (τMap p 0 • spaceBasis 0) = 0 := by
      rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, fderiv_const_apply]; simp
    have hΨ0 : TauCeti.coordinateDeriv [0] Ψ (τMap p) = 0 := by
      have hd : HasFDerivAt Ψ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) (τMap p) :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
      rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hd.fderiv]
      change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1 = 0
      rw [← spaceBasis_def, spaceBasis_apply]; simp
    have ht0 : p.1 ≠ 0 := hp.ne'
    have h0 : τMap p 0 = p.2 0 / (2 * p.1) := rfl
    rw [hw0, hΨ0, h0]
    simp only [Fin.castLE_zero, zero_mul, sub_zero]
    field_simp [ht0]; ring
  have hfd_u : HasFDerivAt u (xProj (n := 2) 1) p₀ := by
    have hq : HasFDerivAt (fun p : Spacetime 2 ↦ -(p.2 0) ^ 2 / (4 * p.1))
        (0 : Spacetime 2 →L[ℝ] ℝ) p₀ := by
      have h0 : HasFDerivAt (fun p : Spacetime 2 ↦ p.2 0) (xProj (n := 2) 0) p₀ :=
        (xProj (n := 2) 0).hasFDerivAt
      have hnum : HasFDerivAt (fun p : Spacetime 2 ↦ -(p.2 0) ^ 2)
          (0 : Spacetime 2 →L[ℝ] ℝ) p₀ := by
        simpa [sq, p₀, xProj] using (h0.fun_mul h0).fun_neg
      have hinv : DifferentiableAt ℝ (fun p : Spacetime 2 ↦ (4 * p.1)⁻¹) p₀ :=
        ((tProj 2).differentiableAt.const_mul (4 : ℝ)).inv (by simp [p₀] : (4 : ℝ) * p₀.1 ≠ 0)
      simpa [div_eq_mul_inv, p₀] using hnum.fun_mul hinv.hasFDerivAt
    have htot := hq.fun_add ((xProj (n := 2) 1).hasFDerivAt (x := p₀))
    simpa [zero_add] using htot.congr_of_eventuallyEq (Eventually.mono (hΩ.mem_nhds hp₀) hu_eq)
  have hu_diff := hfd_u.differentiableAt
  have ht_p₀ : timeDeriv u p₀ = 0 := by
    rw [timeDeriv_eq_fderiv hu_diff, hfd_u.fderiv]; simp [xProj]
  have hsq_p₀ : spaceGradNormSq u p₀ = 1 := by
    have hx0 : spaceDeriv 0 u p₀ = 0 := by
      rw [spaceDeriv_eq_fderiv hu_diff 0, hfd_u.fderiv]; simp [xProj, spaceBasis_apply]
    have hx1 : spaceDeriv 1 u p₀ = 1 := by
      rw [spaceDeriv_eq_fderiv hu_diff 1, hfd_u.fderiv]; simp [xProj, spaceBasis_apply]
    rw [spaceGradNormSq_def, Fin.sum_univ_two, hx0, hx1]; norm_num
  refine ⟨hΩ, hp₀, hΨ_inf, hτ_c1, hu_c1, hstat, hsq_p₀, ht_p₀, fun hsol ↦ ?_⟩
  have heq := ((isModifiedEikonalSolOn_iff _ _ _).mp hsol).2 p₀ hp₀
  rw [hsq_p₀, ht_p₀, id_eq] at heq; norm_num at heq

end ExponentialExamples

end Papers.arxiv_2412_09636
