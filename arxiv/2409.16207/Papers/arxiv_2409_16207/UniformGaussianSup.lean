module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claudia Kirch, Alexander Meier, Renate
   Meyer, Yifu Tang, "Asymptotic considerations in a Bayesian linear model with
   nonparametrically modelled time series innovations", arXiv:2409.16207 (v1),
   https://arxiv.org/abs/2409.16207. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Papers.arxiv_2409_16207.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.MetricSpace.CoveringNumbers
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import Papers.arxiv_2409_16207.WhittleHellinger

/-!
# Uniform Convergence of Gaussian Linear Forms via Entropy and Dyadic Chaining

This module formalizes measurability, `L¹`-expectation convergence, and convergence in probability
of the uniform Gaussian linear-form supremum over `nuisanceConcSet τ₀ τ₁ f₀ n` via Lipschitz
`L^∞` entropy bounds and dyadic chaining, corresponding to Appendix A of Claudia Kirch, Alexander
Meier, Renate Meyer, and Yifu Tang, *"Asymptotic considerations in a Bayesian linear model with
nonparametrically modelled time series innovations"* (`arXiv:2409.16207v1`), proved under standard
Lean axioms.

## Main declarations

- `Papers.«arxiv-2409.16207».nuisanceLinSup`,
  `Papers.«arxiv-2409.16207».nuisanceLinSup_def`,
  `Papers.«arxiv-2409.16207».nuisanceLinSup_apply`,
  `Papers.«arxiv-2409.16207».bddAbove_nuisanceLinSet`,
  `Papers.«arxiv-2409.16207».aemeasurable_nuisanceLinSup`,
  `Papers.«arxiv-2409.16207».measurable_nuisanceLinSup`,
  `Papers.«arxiv-2409.16207».tendsto_integral_nuisanceLinSup`,
  `Papers.«arxiv-2409.16207».tendstoInMeasure_nuisanceLinSup`,
  `Papers.«arxiv-2409.16207».tendsto_measureReal_nuisanceLinSup_ge`:
  measurability, `L¹`-expectation convergence, and convergence in probability of the uniform
  Gaussian linear-form supremum over `nuisanceConcSet τ₀ τ₁ f₀ n` via Lipschitz `L^∞` entropy
  bounds and dyadic chaining.

## Source correspondence

- `BvM.tex` (`arXiv:2409.16207v1`, `\label{sec:technical}`):
  - `\label{lemma:uniform_convergence}` (L1367–1405): `nuisanceLinSup`,
    `aemeasurable_nuisanceLinSup`, `measurable_nuisanceLinSup`, `tendsto_integral_nuisanceLinSup`,
    `tendstoInMeasure_nuisanceLinSup`, `tendsto_measureReal_nuisanceLinSup_ge`.
-/

public section

noncomputable section

namespace Papers.arxiv_2409_16207

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

/-! ### Uniform Convergence of Gaussian Linear Forms via Entropy and Chaining -/

section UniformConvergenceChaining

open scoped Matrix.Norms.Frobenius

/-- Supremum `sup_{f ∈ ℋ_n} ‖(W_n(f) - W_n(f₀)) ξ_n(ω)‖` over the nuisance concentration
neighborhood `ℋ_n = nuisanceConcSet τ₀ τ₁ f₀ n`. -/
def nuisanceLinSup {r n : ℕ} {Ω : Type*} (τ₀ τ₁ : ℝ) (f₀ : SpecFun)
    (W : SpecFun → Matrix (Fin r) (Fin n) ℝ) (ξ : Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) : ℝ :=
  sSup ((fun f : SpecFun ↦ ‖(W f - W f₀).toEuclideanLin (ξ ω)‖) '' nuisanceConcSet τ₀ τ₁ f₀ n)

/-- Unfolding equation for `nuisanceLinSup`. -/
theorem nuisanceLinSup_def {r n : ℕ} {Ω : Type*} (τ₀ τ₁ : ℝ) (f₀ : SpecFun)
    (W : SpecFun → Matrix (Fin r) (Fin n) ℝ) (ξ : Ω → EuclideanSpace ℝ (Fin n)) :
    nuisanceLinSup τ₀ τ₁ f₀ W ξ = fun ω ↦
      sSup ((fun f : SpecFun ↦ ‖(W f - W f₀).toEuclideanLin (ξ ω)‖) ''
        nuisanceConcSet τ₀ τ₁ f₀ n) := by rfl

@[simp, grind =]
theorem nuisanceLinSup_apply {r n : ℕ} {Ω : Type*} (τ₀ τ₁ : ℝ) (f₀ : SpecFun)
    (W : SpecFun → Matrix (Fin r) (Fin n) ℝ) (ξ : Ω → EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    nuisanceLinSup τ₀ τ₁ f₀ W ξ ω =
      sSup ((fun f : SpecFun ↦ ‖(W f - W f₀).toEuclideanLin (ξ ω)‖) ''
        nuisanceConcSet τ₀ τ₁ f₀ n) := by rfl

private lemma norm_toEuclideanLin_le_frobenius_mul {r n : ℕ}
    (M : Matrix (Fin r) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := by
  have hsq : ‖M.toEuclideanLin x‖ ^ 2 ≤ (‖M‖ * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
      EuclideanSpace.norm_sq_eq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcoord : ‖(M.toEuclideanLin x) i‖ ^ 2 = (∑ j : Fin n, M i j * x j) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]; rfl
    rw [hcoord]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin n ↦ M i j) (fun j ↦ x j)
    refine hcs.trans_eq ?_
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    · exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg M) (norm_nonneg x))

/-- Pointwise boundedness of the image set in `nuisanceLinSup` whenever `W` is Frobenius-Lipschitz
on `specTruncSet τ₀ τ₁`. -/
theorem bddAbove_nuisanceLinSet {r n : ℕ} {Ω : Type*} {τ₀ τ₁ A : ℝ} {f₀ : SpecFun}
    {W : SpecFun → Matrix (Fin r) (Fin n) ℝ} (ξ : Ω → EuclideanSpace ℝ (Fin n))
    (hf₀ : f₀ ∈ specTruncSet τ₀ τ₁) (hA : 0 ≤ A)
    (hW : ∀ f ∈ specTruncSet τ₀ τ₁, ∀ g ∈ specTruncSet τ₀ τ₁, ‖W f - W g‖ ≤ A * ‖f - g‖)
    (ω : Ω) :
    BddAbove ((fun f : SpecFun ↦ ‖(W f - W f₀).toEuclideanLin (ξ ω)‖) ''
      nuisanceConcSet τ₀ τ₁ f₀ n) := by
  refine ⟨A * (1 / Real.log (n : ℝ)) * ‖ξ ω‖, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  rw [mem_nuisanceConcSet_iff] at hf
  calc ‖(W f - W f₀).toEuclideanLin (ξ ω)‖
      ≤ ‖W f - W f₀‖ * ‖ξ ω‖ := norm_toEuclideanLin_le_frobenius_mul _ _
    _ ≤ (A * ‖f - f₀‖) * ‖ξ ω‖ := mul_le_mul_of_nonneg_right (hW f hf.1 f₀ hf₀) (norm_nonneg _)
    _ ≤ A * (1 / Real.log (n : ℝ)) * ‖ξ ω‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf.2 hA) (norm_nonneg _)

private lemma packingNumber_specTruncSet_le {τ₀ τ₁ δ : ℝ} (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ ≤ τ₁)
    (hδ : 0 < δ) :
    let m : ℕ := ⌈4 * Real.pi * τ₁ / δ⌉₊
    let B : ℕ := ⌈2 * τ₁ / δ⌉₊
    Metric.packingNumber (Real.toNNReal δ) (specTruncSet τ₀ τ₁) ≤
      (((B + 1) * 3 ^ m : ℕ) : ℕ∞) := by
  dsimp only
  set m : ℕ := ⌈4 * Real.pi * τ₁ / δ⌉₊
  set B : ℕ := ⌈2 * τ₁ / δ⌉₊
  have hτ₁ : 0 < τ₁ := hτ₀.trans_le hτ₀₁
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hm_ge : 4 * Real.pi * τ₁ / δ ≤ (m : ℝ) := Nat.le_ceil _
  have hB_ge : 2 * τ₁ / δ ≤ (B : ℝ) := Nat.le_ceil _
  simp only [Metric.packingNumber, iSup_le_iff]
  intro C hC_sub hC_sep
  let x : ℕ → SpecDom := fun k ↦
    ⟨min Real.pi ((k : ℝ) * (Real.pi / (m : ℝ))),
      ⟨le_min Real.pi_pos.le (by positivity), min_le_left _ _⟩⟩
  let q : SpecFun → ℕ → ℤ := fun f k ↦ ⌊2 * f (x k) / δ⌋
  let enc : C → Fin (B + 1) × (Fin m → Fin 3) := fun f ↦
    let v0 : ℕ := Int.toNat (q f.1 0)
    let f0 : Fin (B + 1) :=
      if h : v0 < B + 1 then ⟨v0, h⟩ else ⟨0, Nat.succ_pos B⟩
    let step : Fin m → Fin 3 := fun j ↦
      let d : ℤ := q f.1 (j.1 + 1) - q f.1 j.1
      if d = -1 then ⟨0, by norm_num⟩ else if d = 0 then ⟨1, by norm_num⟩ else ⟨2, by norm_num⟩
    (f0, step)
  have hq0_bd : ∀ f : C, 0 ≤ q f.1 0 ∧ q f.1 0 ≤ (B : ℤ) := fun f ↦ by
    have hf := hC_sub f.2
    have hlo : 0 ≤ f.1 (x 0) := hτ₀.le.trans ((mem_specTruncSet_iff.mp hf).2.1 (x 0))
    have hhi : f.1 (x 0) ≤ τ₁ := le_tau_one_of_mem_specTruncSet hf (x 0)
    refine ⟨Int.floor_nonneg.mpr (by positivity), ?_⟩
    have hdiv : 2 * f.1 (x 0) / δ ≤ 2 * τ₁ / δ :=
      div_le_div_of_nonneg_right (by linarith) hδ.le
    have hlt : 2 * f.1 (x 0) / δ < ((B : ℤ) : ℝ) + 1 := by
      have : ((B : ℤ) : ℝ) = (B : ℝ) := by norm_cast
      linarith
    exact Int.floor_le_iff.mpr hlt
  have hstep_bd : ∀ (f : C) (j : Fin m),
      q f.1 (j.1 + 1) - q f.1 j.1 = -1 ∨ q f.1 (j.1 + 1) - q f.1 j.1 = 0 ∨
        q f.1 (j.1 + 1) - q f.1 j.1 = 1 := by
    intro f j
    have hf := hC_sub f.2
    have hxm : |(x (j.1 + 1) : ℝ) - (x j.1 : ℝ)| ≤ Real.pi / (m : ℝ) := by
      have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hj1 : (j.1 + 1 : ℕ) ≤ m := j.2
      have hle1 : ((j.1 : ℕ) : ℝ) * (Real.pi / (m : ℝ)) ≤ Real.pi := by
        rw [mul_div_assoc', div_le_iff₀ hm_r]
        have : ((j.1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast j.2.le
        nlinarith [Real.pi_pos]
      have hle2 : (((j.1 + 1 : ℕ) : ℝ)) * (Real.pi / (m : ℝ)) ≤ Real.pi := by
        rw [mul_div_assoc', div_le_iff₀ hm_r]
        have : ((j.1 + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hj1
        nlinarith [Real.pi_pos]
      simp only [x, min_eq_right hle1, min_eq_right hle2]
      push_cast
      rw [show ((j.1 : ℝ) + 1) * (Real.pi / (m : ℝ)) - (j.1 : ℝ) * (Real.pi / (m : ℝ)) =
        Real.pi / (m : ℝ) by ring, abs_of_pos (by positivity)]
    have hdiff : |f.1 (x (j.1 + 1)) - f.1 (x j.1)| ≤ δ / 4 := by
      calc |f.1 (x (j.1 + 1)) - f.1 (x j.1)|
          ≤ τ₁ * |(x (j.1 + 1) : ℝ) - (x j.1 : ℝ)| := abs_sub_le_of_mem_specTruncSet hf _ _
        _ ≤ τ₁ * (Real.pi / (m : ℝ)) := mul_le_mul_of_nonneg_left hxm hτ₁.le
        _ ≤ δ / 4 := by
            have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
            rw [mul_div_assoc', div_le_iff₀ hm_r]
            rw [div_le_iff₀ hδ] at hm_ge; linarith
    have hscaled : |2 * f.1 (x (j.1 + 1)) / δ - 2 * f.1 (x j.1) / δ| ≤ 1 / 2 := by
      rw [show 2 * f.1 (x (j.1 + 1)) / δ - 2 * f.1 (x j.1) / δ =
        (2 / δ) * (f.1 (x (j.1 + 1)) - f.1 (x j.1)) by ring, abs_mul, abs_of_pos (by positivity)]
      calc (2 / δ) * |f.1 (x (j.1 + 1)) - f.1 (x j.1)| ≤ (2 / δ) * (δ / 4) :=
            mul_le_mul_of_nonneg_left hdiff (by positivity)
        _ = 1 / 2 := by field_simp; ring
    have hlt2 : |(q f.1 (j.1 + 1) : ℝ) - (q f.1 j.1 : ℝ)| < 2 := by
      have ha1 := Int.floor_le (2 * f.1 (x (j.1 + 1)) / δ)
      have ha2 := Int.lt_floor_add_one (2 * f.1 (x (j.1 + 1)) / δ)
      have hb1 := Int.floor_le (2 * f.1 (x j.1) / δ)
      have hb2 := Int.lt_floor_add_one (2 * f.1 (x j.1) / δ)
      have hab := abs_le.mp hscaled
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hcast : (((q f.1 (j.1 + 1) - q f.1 j.1 : ℤ) : ℝ)) =
        (q f.1 (j.1 + 1) : ℝ) - (q f.1 j.1 : ℝ) := by push_cast; rfl
    rw [← hcast] at hlt2
    have hlt2z : |q f.1 (j.1 + 1) - q f.1 j.1| < 2 := by exact_mod_cast hlt2
    have hbdz := abs_lt.mp hlt2z
    omega
  have henc_inj : Function.Injective enc := by
    intro f g hfg
    have hf0 : q f.1 0 = q g.1 0 := by
      have h1 := congrArg Prod.fst hfg
      have hbf := hq0_bd f; have hbg := hq0_bd g
      have hvf : Int.toNat (q f.1 0) < B + 1 := by omega
      have hvg : Int.toNat (q g.1 0) < B + 1 := by omega
      simp only [enc, hvf, hvg, ↓reduceDIte, Fin.mk.injEq] at h1
      omega
    have hq_eq : ∀ k ≤ m, q f.1 k = q g.1 k := by
      intro k hk
      induction k with
      | zero => exact hf0
      | succ k ih =>
        have hklt : k < m := by omega
        have hstep_eq : (enc f).2 ⟨k, hklt⟩ = (enc g).2 ⟨k, hklt⟩ :=
          congrFun (congrArg Prod.snd hfg) ⟨k, hklt⟩
        have hsf := hstep_bd f ⟨k, hklt⟩
        have hsg := hstep_bd g ⟨k, hklt⟩
        have hprev : q f.1 k = q g.1 k := ih (by omega)
        dsimp only at hsf hsg
        dsimp only [enc] at hstep_eq
        rcases hsf with hf1 | hf0' | hf2
        · rcases hsg with hg1 | hg0' | hg2
          · omega
          · rw [hf1, hg0'] at hstep_eq; simp at hstep_eq
          · rw [hf1, hg2] at hstep_eq; simp at hstep_eq
        · rcases hsg with hg1 | hg0' | hg2
          · rw [hf0', hg1] at hstep_eq; simp at hstep_eq
          · omega
          · rw [hf0', hg2] at hstep_eq; simp at hstep_eq
        · rcases hsg with hg1 | hg0' | hg2
          · rw [hf2, hg1] at hstep_eq; simp at hstep_eq
          · rw [hf2, hg0'] at hstep_eq; simp at hstep_eq
          · omega
    have hdist_le : ‖f.1 - g.1‖ ≤ δ := by
      refine (ContinuousMap.norm_le (f.1 - g.1) hδ.le).mpr fun ω ↦ ?_
      rw [ContinuousMap.coe_sub, Pi.sub_apply, Real.norm_eq_abs]
      set k : ℕ := min m ⌊(ω : ℝ) / (Real.pi / (m : ℝ))⌋₊
      have hk_le : k ≤ m := min_le_left _ _
      have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
      have hx_dist : |(ω : ℝ) - (x k : ℝ)| ≤ Real.pi / (m : ℝ) := by
        have hk_val : (x k : ℝ) = (k : ℝ) * (Real.pi / (m : ℝ)) := by
          dsimp only [x]
          refine min_eq_right ?_
          rw [mul_div_assoc', div_le_iff₀ hm_r]
          have : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk_le
          nlinarith [Real.pi_pos]
        rw [hk_val]
        rcases le_or_gt m ⌊(ω : ℝ) / (Real.pi / (m : ℝ))⌋₊ with hge | hlt
        · have hk_eq : k = m := min_eq_left hge
          rw [hk_eq, mul_div_cancel₀ _ hm_r.ne']
          have hfl : (m : ℝ) ≤ (ω : ℝ) / (Real.pi / (m : ℝ)) :=
            (Nat.cast_le.mpr hge).trans (Nat.floor_le (div_nonneg ω.2.1 (by positivity)))
          have hω_ge : Real.pi ≤ (ω : ℝ) := by
            rw [le_div_iff₀ (by positivity)] at hfl
            rwa [mul_div_cancel₀ _ hm_r.ne'] at hfl
          have hω_eq : (ω : ℝ) = Real.pi := le_antisymm ω.2.2 hω_ge
          rw [hω_eq, sub_self, abs_zero]; positivity
        · have hk_eq : k = ⌊(ω : ℝ) / (Real.pi / (m : ℝ))⌋₊ := min_eq_right hlt.le
          rw [hk_eq]
          have h1 := Nat.floor_le (show 0 ≤ (ω : ℝ) / (Real.pi / (m : ℝ)) by
            exact div_nonneg ω.2.1 (by positivity))
          have h2 := Nat.lt_floor_add_one ((ω : ℝ) / (Real.pi / (m : ℝ)))
          have h1' :
              (⌊(ω : ℝ) / (Real.pi / (m : ℝ))⌋₊ : ℝ) * (Real.pi / (m : ℝ)) ≤ (ω : ℝ) := by
            rwa [le_div_iff₀ (by positivity)] at h1
          have h2' :
              (ω : ℝ) < ((⌊(ω : ℝ) / (Real.pi / (m : ℝ))⌋₊ : ℝ) + 1) * (Real.pi / (m : ℝ)) := by
            rwa [div_lt_iff₀ (by positivity)] at h2
          exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hlip_f : |f.1 ω - f.1 (x k)| ≤ δ / 4 := by
        calc |f.1 ω - f.1 (x k)| ≤ τ₁ * |(ω : ℝ) - (x k : ℝ)| :=
              abs_sub_le_of_mem_specTruncSet (hC_sub f.2) _ _
          _ ≤ τ₁ * (Real.pi / (m : ℝ)) := mul_le_mul_of_nonneg_left hx_dist hτ₁.le
          _ ≤ δ / 4 := by
              rw [mul_div_assoc', div_le_iff₀ hm_r]; rw [div_le_iff₀ hδ] at hm_ge; linarith
      have hlip_g : |g.1 ω - g.1 (x k)| ≤ δ / 4 := by
        calc |g.1 ω - g.1 (x k)| ≤ τ₁ * |(ω : ℝ) - (x k : ℝ)| :=
              abs_sub_le_of_mem_specTruncSet (hC_sub g.2) _ _
          _ ≤ τ₁ * (Real.pi / (m : ℝ)) := mul_le_mul_of_nonneg_left hx_dist hτ₁.le
          _ ≤ δ / 4 := by
              rw [mul_div_assoc', div_le_iff₀ hm_r]; rw [div_le_iff₀ hδ] at hm_ge; linarith
      have hgrid : |f.1 (x k) - g.1 (x k)| ≤ δ / 2 := by
        have hqe := hq_eq k hk_le
        have hf1 := Int.floor_le (2 * f.1 (x k) / δ)
        have hf2 := Int.lt_floor_add_one (2 * f.1 (x k) / δ)
        have hg1 := Int.floor_le (2 * g.1 (x k) / δ)
        have hg2 := Int.lt_floor_add_one (2 * g.1 (x k) / δ)
        have hqeqr : (q f.1 k : ℝ) = (q g.1 k : ℝ) := by exact_mod_cast hqe
        have habs : |2 * f.1 (x k) / δ - 2 * g.1 (x k) / δ| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        rw [show 2 * f.1 (x k) / δ - 2 * g.1 (x k) / δ =
            (2 / δ) * (f.1 (x k) - g.1 (x k)) by ring,
          abs_mul, abs_of_pos (by positivity)] at habs
        calc |f.1 (x k) - g.1 (x k)| = (δ / 2) * ((2 / δ) * |f.1 (x k) - g.1 (x k)|) := by
              field_simp
          _ ≤ (δ / 2) * 1 := mul_le_mul_of_nonneg_left habs (by positivity)
          _ = δ / 2 := mul_one _
      have htri : |f.1 ω - g.1 ω| ≤ |f.1 ω - f.1 (x k)| + |f.1 (x k) - g.1 (x k)| +
          |g.1 ω - g.1 (x k)| := by
        have h1 := abs_sub_le (f.1 ω) (f.1 (x k)) (g.1 ω)
        have h2 := abs_sub_le (f.1 (x k)) (g.1 (x k)) (g.1 ω)
        rw [abs_sub_comm (g.1 (x k)) (g.1 ω)] at h2; linarith
      linarith
    apply Subtype.ext
    by_contra hne
    have hsep := hC_sep f.2 g.2 hne
    change (Real.toNNReal δ : ℝ≥0∞) < edist f.1 g.1 at hsep
    rw [edist_dist, dist_eq_norm, ENNReal.coe_lt_ofReal, Real.coe_toNNReal δ hδ.le] at hsep
    linarith
  have hcard_le : C.encard ≤ (((B + 1) * 3 ^ m : ℕ) : ℕ∞) := by
    rw [← Set.toENat_cardinalMk]
    have hmk : Cardinal.mk C ≤ Cardinal.mk (Fin (B + 1) × (Fin m → Fin 3)) :=
      Cardinal.mk_le_of_injective henc_inj
    have hcard_rhs : Cardinal.mk (Fin (B + 1) × (Fin m → Fin 3)) = ((B + 1) * 3 ^ m : ℕ) := by
      simp [Fintype.card_prod]
    rw [hcard_rhs] at hmk
    exact (OrderHomClass.mono Cardinal.toENat hmk).trans_eq (by simp)
  exact hcard_le

private lemma exists_countable_dense_nuisanceConcSet {τ₀ τ₁ : ℝ} {f₀ : SpecFun} {n : ℕ}
    (hn : 2 ≤ n) (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ ≤ τ₁) (hf₀ : f₀ ∈ specTruncSet τ₀ τ₁) :
    ∃ (seq : ℕ → SpecFun), (∀ m, seq m ∈ nuisanceConcSet τ₀ τ₁ f₀ n) ∧
      ∀ f ∈ nuisanceConcSet τ₀ τ₁ f₀ n, ∀ ε > 0, ∃ m, ‖seq m - f‖ < ε := by
  classical
  set H : Set SpecFun := nuisanceConcSet τ₀ τ₁ f₀ n
  have hmem0 : f₀ ∈ H := by
    rw [mem_nuisanceConcSet_iff]; refine ⟨hf₀, ?_⟩
    rw [sub_self, norm_zero]
    have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    positivity
  have hsub : H ⊆ specTruncSet τ₀ τ₁ := fun f hf ↦ (mem_nuisanceConcSet_iff.mp hf).1
  let rad : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  have hrad_pos : ∀ k, 0 < rad k := fun k ↦ by dsimp only [rad]; positivity
  have hpack_ne_top : ∀ k, Metric.packingNumber (Real.toNNReal (rad k)) H ≠ ⊤ := fun k ↦ by
    have hmono : Metric.packingNumber (Real.toNNReal (rad k)) H ≤
        Metric.packingNumber (Real.toNNReal (rad k)) (specTruncSet τ₀ τ₁) := by
      simp only [Metric.packingNumber, iSup_le_iff]
      intro C hCH hCsep
      exact le_iSup₂_of_le C (hCH.trans hsub) (le_iSup_of_le hCsep le_rfl)
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _)
      (hmono.trans (packingNumber_specTruncSet_le hτ₀ hτ₀₁ (hrad_pos k)))
  let net : ℕ → Set SpecFun := fun k ↦ Metric.maximalSeparatedSet (Real.toNNReal (rad k)) H
  have hnet_sub : ∀ k, net k ⊆ H := fun _ ↦ Metric.maximalSeparatedSet_subset
  have hnet_fin : ∀ k, (net k).Finite := fun k ↦
    Set.encard_ne_top_iff.mp
      (by rw [Metric.encard_maximalSeparatedSet (hpack_ne_top k)]; exact hpack_ne_top k)
  let U : Set SpecFun := ⋃ k : ℕ, net k
  have hU_sub : U ⊆ H := Set.iUnion_subset hnet_sub
  have hU_count : U.Countable := Set.countable_iUnion fun k ↦ (hnet_fin k).countable
  have hU_ne : U.Nonempty := by
    obtain ⟨g, hg, _⟩ := Metric.isCover_maximalSeparatedSet (hpack_ne_top 0) hmem0
    exact ⟨g, Set.mem_iUnion.mpr ⟨0, hg⟩⟩
  obtain ⟨seq, hseq_eq⟩ := hU_count.exists_eq_range hU_ne
  refine ⟨seq, fun m ↦ hU_sub (hseq_eq ▸ Set.mem_range_self m), fun f hf ε hε ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨g, hg, hdist⟩ := Metric.isCover_maximalSeparatedSet (hpack_ne_top k) hf
  have hgU : g ∈ U := Set.mem_iUnion.mpr ⟨k, hg⟩
  rw [hseq_eq] at hgU
  obtain ⟨m, rfl⟩ := hgU
  refine ⟨m, ?_⟩
  change edist f (seq m) ≤ (Real.toNNReal (rad k) : ℝ≥0∞) at hdist
  rw [edist_dist, dist_eq_norm, ENNReal.ofReal_le_coe, Real.coe_toNNReal _ (hrad_pos k).le]
    at hdist
  rw [norm_sub_rev]
  exact hdist.trans_lt (by simpa [rad] using hk)

private lemma nuisanceLinSup_eq_iSup_dense {r n : ℕ} {Ω : Type*} {τ₀ τ₁ A : ℝ} {f₀ : SpecFun}
    {W : SpecFun → Matrix (Fin r) (Fin n) ℝ} {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    (hf₀ : f₀ ∈ specTruncSet τ₀ τ₁) (hA : 0 ≤ A)
    (hW : ∀ f ∈ specTruncSet τ₀ τ₁, ∀ g ∈ specTruncSet τ₀ τ₁, ‖W f - W g‖ ≤ A * ‖f - g‖)
    {seq : ℕ → SpecFun} (hseq_mem : ∀ m, seq m ∈ nuisanceConcSet τ₀ τ₁ f₀ n)
    (hseq_dense : ∀ f ∈ nuisanceConcSet τ₀ τ₁ f₀ n, ∀ ε > 0, ∃ m, ‖seq m - f‖ < ε) (ω : Ω) :
    nuisanceLinSup τ₀ τ₁ f₀ W ξ ω =
      ⨆ m : ℕ, ‖(W (seq m) - W f₀).toEuclideanLin (ξ ω)‖ := by
  have hbdd := bddAbove_nuisanceLinSet ξ hf₀ hA hW ω
  have hbdd_seq : BddAbove (Set.range fun m : ℕ ↦ ‖(W (seq m) - W f₀).toEuclideanLin (ξ ω)‖) := by
    refine hbdd.mono ?_
    rintro _ ⟨m, rfl⟩
    exact ⟨seq m, hseq_mem m, rfl⟩
  have hne : ((fun f : SpecFun ↦ ‖(W f - W f₀).toEuclideanLin (ξ ω)‖) ''
      nuisanceConcSet τ₀ τ₁ f₀ n).Nonempty := ⟨_, seq 0, hseq_mem 0, rfl⟩
  rw [nuisanceLinSup_apply]
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro _ ⟨f, hf, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set c : ℝ := A * ‖ξ ω‖ + 1
    have hc : 0 < c := by positivity
    obtain ⟨m, hm⟩ := hseq_dense f hf (ε / c) (div_pos hε hc)
    have hdiff : ‖(W f - W f₀).toEuclideanLin (ξ ω)‖ -
        ‖(W (seq m) - W f₀).toEuclideanLin (ξ ω)‖ ≤ ε := by
      have hlin : (W f - W f₀).toEuclideanLin (ξ ω) - (W (seq m) - W f₀).toEuclideanLin (ξ ω) =
          (W f - W (seq m)).toEuclideanLin (ξ ω) := by
        apply WithLp.ofLp_injective 2
        change (W f - W f₀) *ᵥ (ξ ω).ofLp - (W (seq m) - W f₀) *ᵥ (ξ ω).ofLp =
          (W f - W (seq m)) *ᵥ (ξ ω).ofLp
        rw [← Matrix.sub_mulVec,
          show (W f - W f₀) - (W (seq m) - W f₀) = W f - W (seq m) by abel]
      have h1 := norm_sub_norm_le ((W f - W f₀).toEuclideanLin (ξ ω))
        ((W (seq m) - W f₀).toEuclideanLin (ξ ω))
      rw [hlin] at h1
      have h2 := norm_toEuclideanLin_le_frobenius_mul (W f - W (seq m)) (ξ ω)
      have h3 := hW f (mem_nuisanceConcSet_iff.mp hf).1 (seq m)
        (mem_nuisanceConcSet_iff.mp (hseq_mem m)).1
      rw [norm_sub_rev f (seq m)] at h3
      have h4 : A * ‖seq m - f‖ * ‖ξ ω‖ ≤ c * (ε / c) := by
        have hlt : ‖seq m - f‖ ≤ ε / c := hm.le
        have hAξ : A * ‖ξ ω‖ ≤ c := by dsimp only [c]; linarith
        calc A * ‖seq m - f‖ * ‖ξ ω‖ = (A * ‖ξ ω‖) * ‖seq m - f‖ := by ring
          _ ≤ c * (ε / c) := mul_le_mul hAξ hlt (norm_nonneg _) hc.le
      rw [mul_div_cancel₀ _ hc.ne'] at h4
      linarith [h1.trans (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)))]
    have hle_sup : ‖(W (seq m) - W f₀).toEuclideanLin (ξ ω)‖ ≤
        ⨆ k : ℕ, ‖(W (seq k) - W f₀).toEuclideanLin (ξ ω)‖ := le_ciSup hbdd_seq m
    linarith
  · refine ciSup_le fun m ↦ le_csSup hbdd ⟨seq m, hseq_mem m, rfl⟩

/-- Almost-everywhere measurability of `nuisanceLinSup` for `n ≥ 2` whenever `ξ` is
`AEMeasurable`. -/
theorem aemeasurable_nuisanceLinSup {r n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ₀ τ₁ A : ℝ} {f₀ : SpecFun} {W : SpecFun → Matrix (Fin r) (Fin n) ℝ}
    {ξ : Ω → EuclideanSpace ℝ (Fin n)} (hn : 2 ≤ n) (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ ≤ τ₁)
    (hf₀ : f₀ ∈ specTruncSet τ₀ τ₁) (hA : 0 ≤ A)
    (hW : ∀ f ∈ specTruncSet τ₀ τ₁, ∀ g ∈ specTruncSet τ₀ τ₁, ‖W f - W g‖ ≤ A * ‖f - g‖)
    (hξ : AEMeasurable ξ P) :
    AEMeasurable (nuisanceLinSup τ₀ τ₁ f₀ W ξ) P := by
  obtain ⟨seq, hseq_mem, hseq_dense⟩ := exists_countable_dense_nuisanceConcSet hn hτ₀ hτ₀₁ hf₀
  have heq : nuisanceLinSup τ₀ τ₁ f₀ W ξ =
      fun ω ↦ ⨆ m : ℕ, ‖(W (seq m) - W f₀).toEuclideanLin (ξ ω)‖ :=
    funext fun ω ↦ nuisanceLinSup_eq_iSup_dense hf₀ hA hW hseq_mem hseq_dense ω
  rw [heq]
  exact AEMeasurable.iSup fun m ↦
    ((continuous_norm.comp
      (W (seq m) -
        W f₀).toEuclideanLin.continuous_of_finiteDimensional).measurable.comp_aemeasurable hξ)

/-- Exact measurability of `nuisanceLinSup` for `n ≥ 2` whenever `ξ` is `Measurable`. -/
theorem measurable_nuisanceLinSup {r n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {τ₀ τ₁ A : ℝ} {f₀ : SpecFun} {W : SpecFun → Matrix (Fin r) (Fin n) ℝ}
    {ξ : Ω → EuclideanSpace ℝ (Fin n)} (hn : 2 ≤ n) (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ ≤ τ₁)
    (hf₀ : f₀ ∈ specTruncSet τ₀ τ₁) (hA : 0 ≤ A)
    (hW : ∀ f ∈ specTruncSet τ₀ τ₁, ∀ g ∈ specTruncSet τ₀ τ₁, ‖W f - W g‖ ≤ A * ‖f - g‖)
    (hξ : Measurable ξ) :
    Measurable (nuisanceLinSup τ₀ τ₁ f₀ W ξ) := by
  obtain ⟨seq, hseq_mem, hseq_dense⟩ := exists_countable_dense_nuisanceConcSet hn hτ₀ hτ₀₁ hf₀
  have heq : nuisanceLinSup τ₀ τ₁ f₀ W ξ =
      fun ω ↦ ⨆ m : ℕ, ‖(W (seq m) - W f₀).toEuclideanLin (ξ ω)‖ :=
    funext fun ω ↦ nuisanceLinSup_eq_iSup_dense hf₀ hA hW hseq_mem hseq_dense ω
  rw [heq]
  exact Measurable.iSup fun m ↦
    (continuous_norm.comp
      (W (seq m) - W f₀).toEuclideanLin.continuous_of_finiteDimensional).measurable.comp hξ

private lemma hasSubgaussianMGF_linear_diagGaussian {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    {σSq : Fin n → ℝ≥0} {M : ℝ} (hσ : ∀ j, (σSq j : ℝ) ≤ M)
    (hξ : HasLaw ξ (multivariateGaussian 0 (Matrix.diagonal fun j ↦ (σSq j : ℝ))) P)
    (v : EuclideanSpace ℝ (Fin n)) :
    HasSubgaussianMGF (fun ω ↦ ⟪v, ξ ω⟫) (Real.toNNReal (M * ‖v‖ ^ 2)) P := by
  set S : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun j ↦ (σSq j : ℝ)
  have hS_psd : S.PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]; exact fun j ↦ (σSq j).coe_nonneg
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ v
  have hlaw_L : HasLaw (fun ω ↦ ⟪v, ξ ω⟫)
      (gaussianReal 0 (Var[L; multivariateGaussian 0 S]).toNNReal) P := by
    have hmean : (multivariateGaussian 0 S)[L] = 0 := by
      rw [L.integral_comp_id_comm IsGaussian.integrable_id, integral_id_multivariateGaussian,
        map_zero]
    have hcomp := HasLaw.comp (Y := (L : EuclideanSpace ℝ (Fin n) → ℝ))
      ⟨L.continuous.measurable.aemeasurable, by
        rw [IsGaussian.map_eq_gaussianReal L, hmean]⟩ hξ
    exact hcomp
  have hvar_eq : Var[L; multivariateGaussian 0 S] = ∑ j : Fin n, (v j) ^ 2 * (σSq j : ℝ) := by
    have hcov := covarianceBilin_multivariateGaussian (μ := 0) hS_psd v v
    rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covariance_self (Measurable.aemeasurable (by fun_prop))] at hcov
    change Var[fun x ↦ ⟪v, x⟫; multivariateGaussian 0 S] = _
    rw [hcov]
    simp [S, dotProduct, Matrix.mulVec_diagonal, sq, mul_comm, mul_left_comm]
  have hvar_le : Var[L; multivariateGaussian 0 S] ≤ M * ‖v‖ ^ 2 := by
    rw [hvar_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hσ j) (sq_nonneg _)
  have hvar_nn : (Var[L; multivariateGaussian 0 S]).toNNReal ≤ Real.toNNReal (M * ‖v‖ ^ 2) :=
    Real.toNNReal_le_toNNReal hvar_le
  have hsub0 : HasSubgaussianMGF (fun ω ↦ ⟪v, ξ ω⟫)
      (Var[L; multivariateGaussian 0 S]).toNNReal P := by
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · have := (integrable_exp_mul_gaussianReal (μ := 0)
        (v := (Var[L; multivariateGaussian 0 S]).toNNReal) t)
      rw [← hlaw_L.map_eq] at this
      exact (integrable_map_measure (by fun_prop) hlaw_L.aemeasurable).mp this
    · rw [mgf_gaussianReal hlaw_L t]; simp
  exact hsub0.mono hvar_nn

private lemma integral_norm_diagGaussian_le {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    {σSq : Fin n → ℝ≥0} {M : ℝ} (hM : 0 ≤ M) (hσ : ∀ j, (σSq j : ℝ) ≤ M)
    (hξ : HasLaw ξ (multivariateGaussian 0 (Matrix.diagonal fun j ↦ (σSq j : ℝ))) P) :
    Integrable (fun ω ↦ ‖ξ ω‖) P ∧
      ∫ ω, ‖ξ ω‖ ∂P ≤ 2 * Real.sqrt (2 * M * (n : ℝ) * Real.log 5) := by
  have hvec : IsSubgaussianVec ξ (Real.toNNReal M) P := by
    rw [isSubgaussianVec_iff]
    intro u
    have h1 := hasSubgaussianMGF_linear_diagGaussian hσ hξ u
    have hpar : Real.toNNReal (M * ‖u‖ ^ 2) = ‖u‖₊ ^ 2 * Real.toNNReal M := by
      ext
      simp [Real.coe_toNNReal _ hM, Real.coe_toNNReal _ (mul_nonneg hM (sq_nonneg _)), mul_comm]
    rwa [hpar] at h1
  refine ⟨hvec.integrable_norm_euclideanSpace, ?_⟩
  simpa [Real.coe_toNNReal M hM] using hvec.integral_norm_le_two_mul_sqrt_euclideanSpace

private lemma integral_coord_sup_nuisanceConcSet_le {r n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ₀ τ₁ M A : ℝ} {f₀ : SpecFun}
    {W : SpecFun → Matrix (Fin r) (Fin n) ℝ} {ξ : Ω → EuclideanSpace ℝ (Fin n)}
    {σSq : Fin n → ℝ≥0} (hn : 3 ≤ n) (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ ≤ τ₁) (hM : 0 ≤ M)
    (hσ : ∀ j, (σSq j : ℝ) ≤ M) (hA : 0 ≤ A) (hf₀ : f₀ ∈ specTruncSet τ₀ τ₁)
    (hW : ∀ f ∈ specTruncSet τ₀ τ₁, ∀ g ∈ specTruncSet τ₀ τ₁, ‖W f - W g‖ ≤ A * ‖f - g‖)
    (hξ : HasLaw ξ (multivariateGaussian 0 (Matrix.diagonal fun j ↦ (σSq j : ℝ))) P)
    (i : Fin r) :
    let K_ent : ℝ := 12 * (Real.pi * τ₁ + τ₁ + 1)
    let C_ch : ℝ := 24 * Real.sqrt (2 * M * K_ent)
    Integrable (fun ω ↦ sSup ((fun f : SpecFun ↦ |((W f - W f₀).toEuclideanLin (ξ ω)) i|) ''
        nuisanceConcSet τ₀ τ₁ f₀ n)) P ∧
      ∫ ω, sSup ((fun f : SpecFun ↦ |((W f - W f₀).toEuclideanLin (ξ ω)) i|) ''
          nuisanceConcSet τ₀ τ₁ f₀ n) ∂P ≤
        C_ch * (A / Real.sqrt (Real.log (n : ℝ))) +
          A * (2 / ((2 : ℝ) ^ n * Real.log (n : ℝ))) *
            (2 * Real.sqrt (2 * M * (n : ℝ) * Real.log 5)) := by
  classical
  dsimp only
  set K_ent : ℝ := 12 * (Real.pi * τ₁ + τ₁ + 1)
  set C_ch : ℝ := 24 * Real.sqrt (2 * M * K_ent)
  have hτ₁ : 0 < τ₁ := hτ₀.trans_le hτ₀₁
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set D : ℝ := 2 / Real.log (n : ℝ)
  have hD_pos : 0 < D := by positivity
  set H : Set SpecFun := nuisanceConcSet τ₀ τ₁ f₀ n
  have hf₀_H : f₀ ∈ H := by
    rw [mem_nuisanceConcSet_iff]; refine ⟨hf₀, ?_⟩; rw [sub_self, norm_zero]; positivity
  let δ : ℕ → ℝ := fun k ↦ D / (2 : ℝ) ^ k
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by dsimp only [δ]; positivity
  have hpack_le : ∀ k : ℕ, Metric.packingNumber (Real.toNNReal (δ k)) H ≤
      (((⌈2 * τ₁ / δ k⌉₊ + 1) * 3 ^ ⌈4 * Real.pi * τ₁ / δ k⌉₊ : ℕ) : ℕ∞) := fun k ↦ by
    have hsub : H ⊆ specTruncSet τ₀ τ₁ := fun f hf ↦ (mem_nuisanceConcSet_iff.mp hf).1
    have hmono : Metric.packingNumber (Real.toNNReal (δ k)) H ≤
        Metric.packingNumber (Real.toNNReal (δ k)) (specTruncSet τ₀ τ₁) := by
      simp only [Metric.packingNumber, iSup_le_iff]
      intro C hCH hCsep
      exact le_iSup₂_of_le C (hCH.trans hsub) (le_iSup_of_le hCsep le_rfl)
    exact hmono.trans (packingNumber_specTruncSet_le hτ₀ hτ₀₁ (hδ_pos k))
  have hpack_ne_top : ∀ k : ℕ, Metric.packingNumber (Real.toNNReal (δ k)) H ≠ ⊤ := fun k ↦
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (hpack_le k)
  let Cset : ℕ → Set SpecFun := fun k ↦
    if k = 0 then {f₀} else Metric.maximalSeparatedSet (Real.toNNReal (δ k)) H
  have hC_sub : ∀ k, Cset k ⊆ H := fun k ↦ by
    dsimp only [Cset]; split_ifs
    · exact Set.singleton_subset_iff.mpr hf₀_H
    · exact Metric.maximalSeparatedSet_subset
  have hC_cover : ∀ k, Metric.IsCover (Real.toNNReal (δ k)) H (Cset k) := fun k ↦ by
    dsimp only [Cset]; split_ifs with hk
    · subst hk
      intro f hf
      refine ⟨f₀, Set.mem_singleton f₀, ?_⟩
      change edist f f₀ ≤ (Real.toNNReal (δ 0) : ℝ≥0∞)
      rw [edist_dist, dist_eq_norm, ENNReal.ofReal_le_coe,
        Real.coe_toNNReal _ (hδ_pos 0).le]
      have hf' := (mem_nuisanceConcSet_iff.mp hf).2
      dsimp only [δ, D]; rw [pow_zero, div_one]
      exact hf'.trans (div_le_div_of_nonneg_right (by norm_num) hlog_pos.le)
    · exact Metric.isCover_maximalSeparatedSet (hpack_ne_top k)
  have hC_fin : ∀ k, (Cset k).Finite := fun k ↦ by
    dsimp only [Cset]; split_ifs
    · exact Set.finite_singleton f₀
    · exact Set.encard_ne_top_iff.mp
        (by rw [Metric.encard_maximalSeparatedSet (hpack_ne_top k)]; exact hpack_ne_top k)
  let Cfin : ℕ → Finset SpecFun := fun k ↦ (hC_fin k).toFinset
  have hCfin_ne : ∀ k, (Cfin k).Nonempty := fun k ↦ by
    have hcov := (hC_cover k).nonempty ⟨f₀, hf₀_H⟩
    obtain ⟨g, hg⟩ := hcov
    exact ⟨g, (hC_fin k).mem_toFinset.mpr hg⟩
  have hCfin_card_le : ∀ k ≥ 1,
      ((Cfin k).card : ℝ) ≤ ((⌈2 * τ₁ / δ k⌉₊ + 1) * 3 ^ ⌈4 * Real.pi * τ₁ / δ k⌉₊ : ℕ) := by
    intro k hk
    have hne0 : k ≠ 0 := by omega
    have henc : (Cset k).encard = ((Cfin k).card : ℕ∞) := by
      dsimp only [Cfin]; rw [← Set.encard_coe_eq_coe_finsetCard, (hC_fin k).coe_toFinset]
    have hle : ((Cfin k).card : ℕ∞) ≤
        (((⌈2 * τ₁ / δ k⌉₊ + 1) * 3 ^ ⌈4 * Real.pi * τ₁ / δ k⌉₊ : ℕ) : ℕ∞) := by
      rw [← henc]; dsimp only [Cset]; simp only [hne0, ↓reduceIte]
      rw [Metric.encard_maximalSeparatedSet (hpack_ne_top k)]; exact hpack_le k
    exact_mod_cast (Nat.cast_le (α := ℕ∞)).mp hle
  have hδ_le_two : ∀ k, δ k ≤ 2 := fun k ↦ by
    have hlog1 : 1 ≤ Real.log (n : ℝ) := by
      have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      simpa [Real.log_exp] using
        Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
    dsimp only [δ, D]
    calc 2 / Real.log (n : ℝ) / (2 : ℝ) ^ k
        ≤ 2 / 1 := div_le_div₀ zero_le_two (by rw [div_le_iff₀ hlog_pos]; linarith)
          zero_lt_one (one_le_pow₀ one_le_two)
      _ = 2 := div_one 2
  have hlog_card : ∀ k ≥ 1, Real.log (2 * ((Cfin k).card : ℝ)) ≤ K_ent * (1 / δ k) := by
    intro k hk
    have hpos : (0 : ℝ) < ((Cfin k).card : ℝ) := by exact_mod_cast (hCfin_ne k).card_pos
    have hlog_le : Real.log ((Cfin k).card : ℝ) ≤
        Real.log (((⌈2 * τ₁ / δ k⌉₊ + 1) * 3 ^ ⌈4 * Real.pi * τ₁ / δ k⌉₊ : ℕ) : ℝ) :=
      Real.log_le_log hpos (hCfin_card_le k hk)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat,
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_le
    have hlogB : Real.log ((⌈2 * τ₁ / δ k⌉₊ : ℝ) + 1) ≤ 2 * τ₁ / δ k + 1 := by
      have h1 := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < (⌈2 * τ₁ / δ k⌉₊ : ℝ) + 1 by positivity)
      have h2 := Nat.ceil_lt_add_one (show 0 ≤ 2 * τ₁ / δ k by positivity)
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos zero_lt_two; linarith
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
    have hceil_m : (⌈4 * Real.pi * τ₁ / δ k⌉₊ : ℝ) ≤ 4 * Real.pi * τ₁ / δ k + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hterm3 : (⌈4 * Real.pi * τ₁ / δ k⌉₊ : ℝ) * Real.log 3 ≤
        8 * Real.pi * τ₁ / δ k + 2 := by
      have hm := mul_le_mul hceil_m hlog3 (Real.log_nonneg (by norm_num)) (by positivity)
      exact hm.trans_eq (by ring)
    have h1k : 1 ≤ 2 / δ k := by rw [le_div_iff₀ (hδ_pos k)]; linarith [hδ_le_two k]
    rw [Real.log_mul two_ne_zero hpos.ne']
    have hpi_le : 8 * Real.pi * τ₁ / δ k ≤ 12 * Real.pi * τ₁ / δ k := by
      have hdiff : 12 * Real.pi * τ₁ / δ k - 8 * Real.pi * τ₁ / δ k =
          4 * Real.pi * τ₁ / δ k := by ring
      have : 0 ≤ 4 * Real.pi * τ₁ / δ k := by positivity
      linarith
    have htau_le : 2 * τ₁ / δ k ≤ 12 * τ₁ / δ k := by
      have hdiff : 12 * τ₁ / δ k - 2 * τ₁ / δ k = 10 * τ₁ / δ k := by ring
      have : 0 ≤ 10 * τ₁ / δ k := by positivity
      linarith
    have hconst_le : (4 : ℝ) ≤ 12 / δ k := by
      have : 12 / δ k = 6 * (2 / δ k) := by ring
      linarith
    calc Real.log 2 + Real.log ((Cfin k).card : ℝ)
        ≤ 1 + ((2 * τ₁ / δ k + 1) + (8 * Real.pi * τ₁ / δ k + 2)) := by linarith
      _ = 8 * Real.pi * τ₁ / δ k + 2 * τ₁ / δ k + 4 := by ring
      _ ≤ 12 * Real.pi * τ₁ / δ k + 12 * τ₁ / δ k + 12 / δ k := by linarith
      _ = K_ent * (1 / δ k) := by dsimp only [K_ent]; ring
  have hproj_ex : ∀ k (f : SpecFun), f ∈ H → ∃ g ∈ Cfin k, ‖f - g‖ ≤ δ k := by
    intro k f hf
    obtain ⟨g, hg, hdist⟩ := hC_cover k hf
    refine ⟨g, (hC_fin k).mem_toFinset.mpr hg, ?_⟩
    change edist f g ≤ (Real.toNNReal (δ k) : ℝ≥0∞) at hdist
    rw [edist_dist, dist_eq_norm, ENNReal.ofReal_le_coe,
      Real.coe_toNNReal _ (hδ_pos k).le] at hdist
    exact hdist
  let proj : ℕ → SpecFun → SpecFun := fun k f ↦
    if hf : f ∈ H then (hproj_ex k f hf).choose else f₀
  have hproj_mem : ∀ k f, f ∈ H → proj k f ∈ Cfin k := fun k f hf ↦ by
    dsimp only [proj]; split_ifs
    exact (hproj_ex k f hf).choose_spec.1
  have hproj_H : ∀ k f, f ∈ H → proj k f ∈ H := fun k f hf ↦
    hC_sub k ((hC_fin k).mem_toFinset.mp (hproj_mem k f hf))
  have hproj_dist : ∀ k f, f ∈ H → ‖f - proj k f‖ ≤ δ k := fun k f hf ↦ by
    dsimp only [proj]; split_ifs
    exact (hproj_ex k f hf).choose_spec.2
  have hproj_zero : ∀ f, f ∈ H → proj 0 f = f₀ := fun f hf ↦ by
    have h0 := (hC_fin 0).mem_toFinset.mp (hproj_mem 0 f hf)
    simpa [Cset] using h0
  let rowV : SpecFun → SpecFun → EuclideanSpace ℝ (Fin n) := fun f g ↦
    WithLp.toLp 2 (fun j : Fin n ↦ (W f - W g) i j)
  have hrow_inner : ∀ f g ω, ((W f - W g).toEuclideanLin (ξ ω)) i = ⟪rowV f g, ξ ω⟫ := by
    intro f g ω
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    change ∑ j : Fin n, (W f - W g) i j * ξ ω j = ∑ j : Fin n, ξ ω j * (W f - W g) i j
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hrow_norm_le : ∀ f g, ‖rowV f g‖ ≤ ‖W f - W g‖ := fun f g ↦ by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [EuclideanSpace.norm_sq_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp_rw [Real.rpow_two]
    have hterm : ∑ j : Fin n, ‖rowV f g j‖ ^ 2 = ∑ j : Fin n, ‖(W f - W g) i j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ rfl
    rw [hterm]
    exact Finset.single_le_sum (f := fun i' ↦ ∑ j : Fin n, ‖(W f - W g) i' j‖ ^ 2)
      (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  have hsubg_link : ∀ k ≥ 1, ∀ g ∈ Cfin k,
      HasSubgaussianMGF (fun ω ↦ ((W g - W (proj (k - 1) g)).toEuclideanLin (ξ ω)) i)
        (Real.toNNReal (M * (2 * A * δ k) ^ 2)) P := by
    intro k hk g hg
    have hgH : g ∈ H := hC_sub k ((hC_fin k).mem_toFinset.mp hg)
    have hpgH : proj (k - 1) g ∈ H := hproj_H (k - 1) g hgH
    have heq : (fun ω ↦ ((W g - W (proj (k - 1) g)).toEuclideanLin (ξ ω)) i) =
        fun ω ↦ ⟪rowV g (proj (k - 1) g), ξ ω⟫ := funext fun ω ↦ hrow_inner _ _ ω
    rw [heq]
    refine (hasSubgaussianMGF_linear_diagGaussian hσ hξ (rowV g (proj (k - 1) g))).mono ?_
    refine Real.toNNReal_le_toNNReal (mul_le_mul_of_nonneg_left ?_ hM)
    have hδprev : δ (k - 1) = 2 * δ k := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      dsimp only [δ]; rw [Nat.succ_sub_one, pow_succ]; ring
    have hnorm_le : ‖rowV g (proj (k - 1) g)‖ ≤ 2 * A * δ k := calc
      ‖rowV g (proj (k - 1) g)‖ ≤ ‖W g - W (proj (k - 1) g)‖ := hrow_norm_le _ _
      _ ≤ A * ‖g - proj (k - 1) g‖ :=
          hW g (mem_nuisanceConcSet_iff.mp hgH).1 _ (mem_nuisanceConcSet_iff.mp hpgH).1
      _ ≤ A * δ (k - 1) := mul_le_mul_of_nonneg_left (hproj_dist (k - 1) g hgH) hA
      _ = 2 * A * δ k := by rw [hδprev]; ring
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  let Mlink : ℕ → Ω → ℝ := fun k ω ↦
    (Cfin k).sup' (hCfin_ne k) fun g ↦ |((W g - W (proj (k - 1) g)).toEuclideanLin (ξ ω)) i|
  have hMlink_int : ∀ k ∈ Finset.Icc 1 n, Integrable (Mlink k) P := fun k hk ↦
    integrable_sup'_abs_of_hasSubgaussianMGF (hCfin_ne k) (hsubg_link k (Finset.mem_Icc.mp hk).1)
  have hMlink_bound : ∀ k ∈ Finset.Icc 1 n,
      ∫ ω, Mlink k ω ∂P ≤ 2 * A * Real.sqrt (2 * M * K_ent) * Real.sqrt (δ k) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have h1 := integral_sup'_abs_le_sqrt_of_hasSubgaussianMGF (hCfin_ne k) (hsubg_link k hk1)
    rw [Real.coe_toNNReal _ (by positivity)] at h1
    refine h1.trans ?_
    have hK_nn : 0 ≤ K_ent := by dsimp only [K_ent]; positivity
    have hrad : 2 * (M * (2 * A * δ k) ^ 2) * Real.log (2 * ((Cfin k).card : ℝ)) ≤
        (2 * A * Real.sqrt (2 * M * K_ent) * Real.sqrt (δ k)) ^ 2 := by
      have hle := mul_le_mul_of_nonneg_left (hlog_card k hk1)
        (show 0 ≤ 2 * (M * (2 * A * δ k) ^ 2) by positivity)
      refine hle.trans_eq ?_
      simp only [mul_pow, Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two hM) hK_nn),
        Real.sq_sqrt (hδ_pos k).le]
      field_simp [(hδ_pos k).ne']
    calc Real.sqrt (2 * (M * (2 * A * δ k) ^ 2) * Real.log (2 * ((Cfin k).card : ℝ)))
        ≤ Real.sqrt ((2 * A * Real.sqrt (2 * M * K_ent) * Real.sqrt (δ k)) ^ 2) :=
          Real.sqrt_le_sqrt hrad
      _ = 2 * A * Real.sqrt (2 * M * K_ent) * Real.sqrt (δ k) :=
          Real.sqrt_sq (by positivity)
  let Z : Ω → ℝ := fun ω ↦
    sSup ((fun f : SpecFun ↦ |((W f - W f₀).toEuclideanLin (ξ ω)) i|) '' H)
  let U : Ω → ℝ := fun ω ↦ A * δ n * ‖ξ ω‖ + ∑ k ∈ Finset.Icc 1 n, Mlink k ω
  have hZ_nonneg : ∀ ω, 0 ≤ Z ω := fun ω ↦ by
    have hbdd : BddAbove ((fun f : SpecFun ↦ |((W f - W f₀).toEuclideanLin (ξ ω)) i|) '' H) := by
      obtain ⟨B, hB⟩ := bddAbove_nuisanceLinSet ξ hf₀ hA hW ω
      refine ⟨B, ?_⟩
      rintro _ ⟨f, hf, rfl⟩
      have hpi : |((W f - W f₀).toEuclideanLin (ξ ω)) i| ≤
          ‖(W f - W f₀).toEuclideanLin (ξ ω)‖ := by
        simpa only [Real.norm_eq_abs] using
          PiLp.norm_apply_le ((W f - W f₀).toEuclideanLin (ξ ω)) i
      exact hpi.trans (hB ⟨f, hf, rfl⟩)
    exact le_trans (abs_nonneg _) (le_csSup hbdd ⟨f₀, hf₀_H, rfl⟩)
  have hZ_le_U : ∀ ω, Z ω ≤ U ω := fun ω ↦ by
    refine csSup_le ⟨_, f₀, hf₀_H, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    let chain : ℕ → SpecFun := fun j ↦
      Nat.rec (proj n f) (fun m cur ↦ proj (n - 1 - m) cur) j
    have hchain_H : ∀ j, chain j ∈ H := by
      intro j; induction j with
      | zero => exact hproj_H n f hf
      | succ m ih => exact hproj_H _ _ ih
    have hchain_mem : ∀ j ≤ n, chain j ∈ Cfin (n - j) := by
      intro j hj; cases j with
      | zero => simpa [chain] using hproj_mem n f hf
      | succ m =>
        have hstep : chain (m + 1) = proj (n - (m + 1)) (chain m) := by
          change proj (n - 1 - m) (chain m) = proj (n - (m + 1)) (chain m)
          rw [Nat.sub_sub, Nat.add_comm 1 m]
        rw [hstep]; exact hproj_mem _ _ (hchain_H m)
    have hchain_n : chain n = f₀ := by
      have hm : chain n ∈ Cset 0 :=
        (hC_fin 0).mem_toFinset.mp (by simpa only [Nat.sub_self] using hchain_mem n le_rfl)
      simpa [Cset] using hm
    have hsub_add : ∀ a b c : SpecFun,
        ((W a - W c).toEuclideanLin (ξ ω)) i =
          ((W a - W b).toEuclideanLin (ξ ω)) i + ((W b - W c).toEuclideanLin (ξ ω)) i := by
      intro a b c
      rw [← sub_add_sub_cancel (W a) (W b) (W c), map_add, LinearMap.add_apply, PiLp.add_apply]
    have htele : ∀ m ≤ n,
        |((W (chain 0) - W (chain m)).toEuclideanLin (ξ ω)) i| ≤
          ∑ j ∈ Finset.range m, Mlink (n - j) ω := by
      intro m hm; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, hsub_add (chain 0) (chain m) (chain (m + 1))]
        have htri := abs_add_le ((W (chain 0) - W (chain m)).toEuclideanLin (ξ ω) i)
          ((W (chain m) - W (chain (m + 1))).toEuclideanLin (ξ ω) i)
        have hstep_le : |((W (chain m) - W (chain (m + 1))).toEuclideanLin (ξ ω)) i| ≤
            Mlink (n - m) ω := by
          have hcm : chain m ∈ Cfin (n - m) := hchain_mem m (by omega)
          have hcm1 : chain (m + 1) = proj (n - 1 - m) (chain m) := rfl
          rw [Nat.sub_right_comm] at hcm1
          rw [hcm1]
          exact Finset.le_sup'
            (f := fun g ↦ |((W g - W (proj (n - m - 1) g)).toEuclideanLin (ξ ω)) i|) hcm
        linarith [ih (by omega)]
    have hsum_eq : ∑ j ∈ Finset.range n, Mlink (n - j) ω = ∑ k ∈ Finset.Icc 1 n, Mlink k ω := by
      refine Finset.sum_nbij (fun j ↦ n - j) ?_ ?_ ?_ (fun _ _ ↦ rfl)
      · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
      · intro j₁ hj₁ j₂ hj₂ h
        simp only [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
        dsimp only at h
        omega
      · intro k hk; simp only [Finset.mem_coe, Finset.mem_Icc] at hk
        exact ⟨n - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
    have hrem : |((W f - W (chain 0)).toEuclideanLin (ξ ω)) i| ≤ A * δ n * ‖ξ ω‖ := by
      have hpi : |((W f - W (chain 0)).toEuclideanLin (ξ ω)) i| ≤
          ‖(W f - W (chain 0)).toEuclideanLin (ξ ω)‖ := by
        simpa only [Real.norm_eq_abs] using
          PiLp.norm_apply_le ((W f - W (chain 0)).toEuclideanLin (ξ ω)) i
      calc |((W f - W (chain 0)).toEuclideanLin (ξ ω)) i|
          ≤ ‖(W f - W (chain 0)).toEuclideanLin (ξ ω)‖ := hpi
        _ ≤ ‖W f - W (chain 0)‖ * ‖ξ ω‖ := norm_toEuclideanLin_le_frobenius_mul _ _
        _ ≤ (A * ‖f - chain 0‖) * ‖ξ ω‖ :=
            mul_le_mul_of_nonneg_right
              (hW f (mem_nuisanceConcSet_iff.mp hf).1 _
                (mem_nuisanceConcSet_iff.mp (hchain_H 0)).1)
              (norm_nonneg _)
        _ ≤ A * δ n * ‖ξ ω‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hproj_dist n f hf) hA)
              (norm_nonneg _)
    dsimp only
    rw [hsub_add f (chain 0) f₀]
    have htri := abs_add_le ((W f - W (chain 0)).toEuclideanLin (ξ ω) i)
      ((W (chain 0) - W f₀).toEuclideanLin (ξ ω) i)
    have ht0 := htele n le_rfl
    rw [hchain_n, hsum_eq] at ht0
    dsimp only [U]; linarith
  have hZ_meas : AEStronglyMeasurable Z P := by
    obtain ⟨seq, hseq_mem, hseq_dense⟩ :=
      exists_countable_dense_nuisanceConcSet (by omega : 2 ≤ n) hτ₀ hτ₀₁ hf₀
    have heq : Z = fun ω ↦ ⨆ m : ℕ, |((W (seq m) - W f₀).toEuclideanLin (ξ ω)) i| := by
      funext ω; dsimp only [Z]
      have hbdd :
          BddAbove ((fun f : SpecFun ↦ |((W f - W f₀).toEuclideanLin (ξ ω)) i|) '' H) := by
        obtain ⟨B, hB⟩ := bddAbove_nuisanceLinSet ξ hf₀ hA hW ω
        refine ⟨B, ?_⟩
        rintro _ ⟨f, hf, rfl⟩
        have hpi : |((W f - W f₀).toEuclideanLin (ξ ω)) i| ≤
            ‖(W f - W f₀).toEuclideanLin (ξ ω)‖ := by
          simpa only [Real.norm_eq_abs] using
            PiLp.norm_apply_le ((W f - W f₀).toEuclideanLin (ξ ω)) i
        exact hpi.trans (hB ⟨f, hf, rfl⟩)
      have hbdd_seq : BddAbove (Set.range fun m : ℕ ↦
          |((W (seq m) - W f₀).toEuclideanLin (ξ ω)) i|) :=
        hbdd.mono (by rintro _ ⟨m, rfl⟩; exact ⟨seq m, hseq_mem m, rfl⟩)
      refine le_antisymm (csSup_le ⟨_, f₀, hf₀_H, rfl⟩ ?_)
        (ciSup_le fun m ↦ le_csSup hbdd ⟨seq m, hseq_mem m, rfl⟩)
      rintro _ ⟨f, hf, rfl⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set c : ℝ := A * ‖ξ ω‖ + 1
      have hc : 0 < c := by positivity
      obtain ⟨m, hm⟩ := hseq_dense f hf (ε / c) (div_pos hε hc)
      have hdiff : |((W f - W f₀).toEuclideanLin (ξ ω)) i| -
          |((W (seq m) - W f₀).toEuclideanLin (ξ ω)) i| ≤ ε := by
        have hlin : ((W f - W f₀).toEuclideanLin (ξ ω)) i -
            ((W (seq m) - W f₀).toEuclideanLin (ξ ω)) i =
            ((W f - W (seq m)).toEuclideanLin (ξ ω)) i := by
          symm
          rw [show W f - W (seq m) = (W f - W f₀) - (W (seq m) - W f₀) by abel,
            map_sub, LinearMap.sub_apply, PiLp.sub_apply]
        have h1 : |((W f - W f₀).toEuclideanLin (ξ ω)) i| -
            |((W (seq m) - W f₀).toEuclideanLin (ξ ω)) i| ≤
            |((W f - W (seq m)).toEuclideanLin (ξ ω)) i| := by
          rw [← hlin]; exact abs_sub_abs_le_abs_sub _ _
        have h2 : |((W f - W (seq m)).toEuclideanLin (ξ ω)) i| ≤ A * ‖seq m - f‖ * ‖ξ ω‖ := by
          have hpi : |((W f - W (seq m)).toEuclideanLin (ξ ω)) i| ≤
              ‖(W f - W (seq m)).toEuclideanLin (ξ ω)‖ := by
            simpa only [Real.norm_eq_abs] using
              PiLp.norm_apply_le ((W f - W (seq m)).toEuclideanLin (ξ ω)) i
          calc |((W f - W (seq m)).toEuclideanLin (ξ ω)) i|
              ≤ ‖(W f - W (seq m)).toEuclideanLin (ξ ω)‖ := hpi
            _ ≤ ‖W f - W (seq m)‖ * ‖ξ ω‖ := norm_toEuclideanLin_le_frobenius_mul _ _
            _ ≤ (A * ‖seq m - f‖) * ‖ξ ω‖ := by
                have h3 := hW f (mem_nuisanceConcSet_iff.mp hf).1 (seq m)
                  (mem_nuisanceConcSet_iff.mp (hseq_mem m)).1
                rw [norm_sub_rev f (seq m)] at h3
                exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
        have h4 : A * ‖seq m - f‖ * ‖ξ ω‖ ≤ ε := by
          have hAξ : A * ‖ξ ω‖ ≤ c := by dsimp only [c]; linarith
          calc A * ‖seq m - f‖ * ‖ξ ω‖ = (A * ‖ξ ω‖) * ‖seq m - f‖ := by ring
            _ ≤ c * (ε / c) := mul_le_mul hAξ hm.le (norm_nonneg _) hc.le
            _ = ε := mul_div_cancel₀ ε hc.ne'
        linarith
      linarith [le_ciSup hbdd_seq m]
    rw [heq]
    exact (AEMeasurable.iSup fun m ↦
      (Measurable.comp_aemeasurable
        (continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin r ↦ ℝ) i).comp
          (W (seq m) - W f₀).toEuclideanLin.continuous_of_finiteDimensional)).measurable
        hξ.aemeasurable)).aestronglyMeasurable
  obtain ⟨hξ_int, hξ_bd⟩ := integral_norm_diagGaussian_le hM hσ hξ
  have hU_int : Integrable U P :=
    (hξ_int.const_mul (A * δ n)).add (MeasureTheory.integrable_finsetSum _ hMlink_int)
  have hZ_int : Integrable Z P :=
    hU_int.mono' hZ_meas
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nonneg ω)]; exact hZ_le_U ω)
  refine ⟨hZ_int, ?_⟩
  have hgeom : ∑ k ∈ Finset.Icc 1 n, Real.sqrt (δ k) ≤ 3 * Real.sqrt D := by
    have hstep : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, ((3 / 4 : ℝ) ^ k) ≤ 3 := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        have hsum_shift : ∑ k ∈ Finset.Icc 1 (m + 1), ((3 / 4 : ℝ) ^ k) =
            (3 / 4 : ℝ) + (3 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 m, ((3 / 4 : ℝ) ^ k) := by
          have h1 : Finset.Icc 1 (m + 1) = insert 1 ((Finset.Icc 1 m).image (· + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
            constructor
            · intro hx; rcases eq_or_lt_of_le hx.1 with rfl | hgt
              · exact Or.inl rfl
              · exact Or.inr ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩
            · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
          have hnot : (1 : ℕ) ∉ (Finset.Icc 1 m).image (· + 1) := by
            simp only [Finset.mem_image, Finset.mem_Icc]; omega
          rw [h1, Finset.sum_insert hnot,
            Finset.sum_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h), pow_one, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
        linarith
    have hsqrt_pow_two : ∀ k : ℕ, Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]
    have hsqrt_le : ∀ k : ℕ, Real.sqrt (δ k) ≤ Real.sqrt D * (3 / 4 : ℝ) ^ k := fun k ↦ by
      dsimp only [δ]
      rw [Real.sqrt_div hD_pos.le, hsqrt_pow_two k, div_eq_mul_inv, ← inv_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ k)
        (Real.sqrt_nonneg D)
      have hsq : ((Real.sqrt 2)⁻¹) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
        rw [inv_pow, Real.sq_sqrt zero_le_two]; norm_num
      exact le_of_sq_le_sq hsq (by norm_num)
    calc ∑ k ∈ Finset.Icc 1 n, Real.sqrt (δ k)
        ≤ ∑ k ∈ Finset.Icc 1 n, (Real.sqrt D * (3 / 4 : ℝ) ^ k) :=
          Finset.sum_le_sum fun k _ ↦ hsqrt_le k
      _ = Real.sqrt D * ∑ k ∈ Finset.Icc 1 n, (3 / 4 : ℝ) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt D * 3 := mul_le_mul_of_nonneg_left (hstep n) (Real.sqrt_nonneg D)
      _ = 3 * Real.sqrt D := mul_comm _ _
  have hsqrtD : Real.sqrt D ≤ 2 / Real.sqrt (Real.log (n : ℝ)) := by
    dsimp only [D]; rw [Real.sqrt_div zero_le_two]
    exact div_le_div_of_nonneg_right (by nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2])
      (Real.sqrt_nonneg _)
  have hsum_bd : ∑ k ∈ Finset.Icc 1 n, ∫ ω, Mlink k ω ∂P ≤
      C_ch * (A / Real.sqrt (Real.log (n : ℝ))) := by
    calc ∑ k ∈ Finset.Icc 1 n, ∫ ω, Mlink k ω ∂P
        ≤ ∑ k ∈ Finset.Icc 1 n, (2 * A * Real.sqrt (2 * M * K_ent) * Real.sqrt (δ k)) :=
          Finset.sum_le_sum hMlink_bound
      _ = 2 * A * Real.sqrt (2 * M * K_ent) * ∑ k ∈ Finset.Icc 1 n, Real.sqrt (δ k) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * A * Real.sqrt (2 * M * K_ent) * (3 * Real.sqrt D) :=
          mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ ≤ 2 * A * Real.sqrt (2 * M * K_ent) * (3 * (2 / Real.sqrt (Real.log (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrtD (by norm_num))
            (by positivity)
      _ = 12 * Real.sqrt (2 * M * K_ent) * (A / Real.sqrt (Real.log (n : ℝ))) := by ring
      _ ≤ 24 * Real.sqrt (2 * M * K_ent) * (A / Real.sqrt (Real.log (n : ℝ))) := by
          have hnn : 0 ≤ Real.sqrt (2 * M * K_ent) * (A / Real.sqrt (Real.log (n : ℝ))) := by
            positivity
          linarith
  have hint_le : ∫ ω, Z ω ∂P ≤ ∫ ω, U ω ∂P := integral_mono hZ_int hU_int hZ_le_U
  have hU_eval : ∫ ω, U ω ∂P =
      A * δ n * (∫ ω, ‖ξ ω‖ ∂P) + ∑ k ∈ Finset.Icc 1 n, ∫ ω, Mlink k ω ∂P := by
    dsimp only [U]
    rw [integral_add (hξ_int.const_mul _) (MeasureTheory.integrable_finsetSum _ hMlink_int),
      integral_const_mul, MeasureTheory.integral_finsetSum _ hMlink_int]
  have hδn_eq : δ n = 2 / ((2 : ℝ) ^ n * Real.log (n : ℝ)) := by
    dsimp only [δ, D]; rw [div_div, mul_comm (Real.log (n : ℝ))]
  have hrem_int : A * δ n * (∫ ω, ‖ξ ω‖ ∂P) ≤
      A * (2 / ((2 : ℝ) ^ n * Real.log (n : ℝ))) *
        (2 * Real.sqrt (2 * M * (n : ℝ) * Real.log 5)) := by
    rw [hδn_eq]; exact mul_le_mul_of_nonneg_left hξ_bd (by positivity)
  linarith

/-- `L¹` convergence of the uniform Gaussian linear-form supremum over
`nuisanceConcSet τ₀ τ₁ f₀ n` under Frobenius-Lipschitz weights with `A_n = o(√(log n))`
(`\label{lemma:uniform_convergence}`). -/
theorem tendsto_integral_nuisanceLinSup {r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ₀ τ₁ M : ℝ} {f₀ : SpecFun}
    (W : (n : ℕ) → SpecFun → Matrix (Fin r) (Fin n) ℝ)
    (ξ : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)) (σSq : (n : ℕ) → Fin n → ℝ≥0) (A : ℕ → ℝ)
    (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ ≤ τ₁) (hM : 0 ≤ M) (hf₀ : f₀ ∈ specTruncSet τ₀ τ₁)
    (hσ : ∀ n j, (σSq n j : ℝ) ≤ M) (hA_nn : ∀ n, 0 ≤ A n)
    (hξ : ∀ n, HasLaw (ξ n) (multivariateGaussian 0 (Matrix.diagonal fun j ↦ (σSq n j : ℝ))) P)
    (hW : ∀ n, ∀ f ∈ specTruncSet τ₀ τ₁, ∀ g ∈ specTruncSet τ₀ τ₁,
      ‖W n f - W n g‖ ≤ A n * ‖f - g‖)
    (hA_lim : Tendsto (fun n : ℕ ↦ A n / Real.sqrt (Real.log (n : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∫ ω, nuisanceLinSup τ₀ τ₁ f₀ (W n) (ξ n) ω ∂P) atTop (𝓝 0) := by
  set K_ent : ℝ := 12 * (Real.pi * τ₁ + τ₁ + 1)
  set C_ch : ℝ := 24 * Real.sqrt (2 * M * K_ent)
  let ub : ℕ → ℝ := fun n ↦ (r : ℝ) * (C_ch * (A n / Real.sqrt (Real.log (n : ℝ))) +
    A n * (2 / ((2 : ℝ) ^ n * Real.log (n : ℝ))) *
      (2 * Real.sqrt (2 * M * (n : ℝ) * Real.log 5)))
  have hub_lim : Tendsto ub atTop (𝓝 0) := by
    have hrem_lim : Tendsto (fun n : ℕ ↦
        A n * (2 / ((2 : ℝ) ^ n * Real.log (n : ℝ))) *
          (2 * Real.sqrt (2 * M * (n : ℝ) * Real.log 5))) atTop (𝓝 0) := by
      have hbound : ∀ᶠ n : ℕ in atTop,
          |A n * (2 / ((2 : ℝ) ^ n * Real.log (n : ℝ))) *
            (2 * Real.sqrt (2 * M * (n : ℝ) * Real.log 5))| ≤
            (4 * Real.sqrt (2 * M * Real.log 5)) * (A n / Real.sqrt (Real.log (n : ℝ))) := by
        filter_upwards [eventually_ge_atTop 3] with n hn
        have hlog1 : 1 ≤ Real.log (n : ℝ) := by
          have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          simpa [Real.log_exp] using
            Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
        have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog1
        have hsqrt_log_ge : 1 ≤ Real.sqrt (Real.log (n : ℝ)) := by
          simpa using Real.sqrt_le_sqrt hlog1
        have hn_le_pow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
          have : n < 2 ^ n := Nat.lt_two_pow_self
          exact_mod_cast this.le
        have hsqrt_n_le : Real.sqrt (n : ℝ) ≤ (2 : ℝ) ^ n := by
          calc Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
                have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
                exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; nlinarith)
                  (by positivity)
            _ ≤ (2 : ℝ) ^ n := hn_le_pow
        have hnn : 0 ≤ A n * (2 / ((2 : ℝ) ^ n * Real.log (n : ℝ))) *
            (2 * Real.sqrt (2 * M * (n : ℝ) * Real.log 5)) := by
          have := hA_nn n; have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5); positivity
        rw [abs_of_nonneg hnn]
        have hsplit : Real.sqrt (2 * M * (n : ℝ) * Real.log 5) =
            Real.sqrt (2 * M * Real.log 5) * Real.sqrt (n : ℝ) := by
          rw [show 2 * M * (n : ℝ) * Real.log 5 = (2 * M * Real.log 5) * (n : ℝ) by ring,
            Real.sqrt_mul (mul_nonneg (mul_nonneg zero_le_two hM)
              (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5)))]
        rw [hsplit]
        have hfrac : Real.sqrt (n : ℝ) / ((2 : ℝ) ^ n * Real.log (n : ℝ)) ≤
            1 / Real.sqrt (Real.log (n : ℝ)) := by
          rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hlog_pos)]
          have hsq : Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ)) =
              Real.log (n : ℝ) := Real.mul_self_sqrt hlog_pos.le
          have h1 : Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) ≤
              (2 : ℝ) ^ n * (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) := by
            calc Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ))
                ≤ (2 : ℝ) ^ n * Real.sqrt (Real.log (n : ℝ)) :=
                  mul_le_mul_of_nonneg_right hsqrt_n_le (Real.sqrt_nonneg _)
              _ ≤ (2 : ℝ) ^ n *
                    (Real.sqrt (Real.log (n : ℝ)) * Real.sqrt (Real.log (n : ℝ))) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  nlinarith [Real.sqrt_nonneg (Real.log (n : ℝ))]
          rw [hsq] at h1; linarith
        calc A n * (2 / ((2 : ℝ) ^ n * Real.log (n : ℝ))) *
              (2 * (Real.sqrt (2 * M * Real.log 5) * Real.sqrt (n : ℝ)))
            = (4 * Real.sqrt (2 * M * Real.log 5)) * A n *
                (Real.sqrt (n : ℝ) / ((2 : ℝ) ^ n * Real.log (n : ℝ))) := by ring
          _ ≤ (4 * Real.sqrt (2 * M * Real.log 5)) * A n *
                (1 / Real.sqrt (Real.log (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hfrac (by have := hA_nn n; positivity)
          _ = (4 * Real.sqrt (2 * M * Real.log 5)) * (A n / Real.sqrt (Real.log (n : ℝ))) := by
              ring
      have hlim_rhs : Tendsto (fun n : ℕ ↦
          (4 * Real.sqrt (2 * M * Real.log 5)) * (A n / Real.sqrt (Real.log (n : ℝ))))
          atTop (𝓝 0) := by
        simpa using hA_lim.const_mul (4 * Real.sqrt (2 * M * Real.log 5))
      exact squeeze_zero_norm' hbound hlim_rhs
    have h1 : Tendsto (fun n : ℕ ↦ C_ch * (A n / Real.sqrt (Real.log (n : ℝ)))) atTop (𝓝 0) := by
      simpa using hA_lim.const_mul C_ch
    simpa [ub] using (h1.add hrem_lim).const_mul (r : ℝ)
  refine squeeze_zero' ?_ ?_ hub_lim
  · filter_upwards [eventually_ge_atTop 3] with n hn
    refine integral_nonneg fun ω ↦ ?_
    rw [nuisanceLinSup_apply]
    have hmem0 : f₀ ∈ nuisanceConcSet τ₀ τ₁ f₀ n := by
      rw [mem_nuisanceConcSet_iff]; refine ⟨hf₀, ?_⟩
      rw [sub_self, norm_zero]
      have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      positivity
    exact le_trans (norm_nonneg _)
      (le_csSup (bddAbove_nuisanceLinSet (ξ n) hf₀ (hA_nn n) (hW n) ω) ⟨f₀, hmem0, rfl⟩)
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hcoord := fun i : Fin r ↦
      integral_coord_sup_nuisanceConcSet_le hn hτ₀ hτ₀₁ hM (hσ n) (hA_nn n) hf₀ (hW n) (hξ n) i
    let Zcoord : Fin r → Ω → ℝ := fun i ω ↦
      sSup ((fun f : SpecFun ↦ |((W n f - W n f₀).toEuclideanLin (ξ n ω)) i|) ''
        nuisanceConcSet τ₀ τ₁ f₀ n)
    have hsum_int : Integrable (fun ω ↦ ∑ i : Fin r, Zcoord i ω) P :=
      MeasureTheory.integrable_finsetSum _ fun i _ ↦ (hcoord i).1
    have hpt_le : ∀ ω, nuisanceLinSup τ₀ τ₁ f₀ (W n) (ξ n) ω ≤ ∑ i : Fin r, Zcoord i ω := by
      intro ω
      rw [nuisanceLinSup_apply]
      have hmem0 : f₀ ∈ nuisanceConcSet τ₀ τ₁ f₀ n := by
        rw [mem_nuisanceConcSet_iff]; refine ⟨hf₀, ?_⟩
        rw [sub_self, norm_zero]
        have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        positivity
      refine csSup_le ⟨_, f₀, hmem0, rfl⟩ ?_
      rintro _ ⟨f, hf, rfl⟩
      have hl2_l1 : ‖(W n f - W n f₀).toEuclideanLin (ξ n ω)‖ ≤
          ∑ i : Fin r, |((W n f - W n f₀).toEuclideanLin (ξ n ω)) i| := by
        refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        rw [EuclideanSpace.norm_sq_eq]
        have hsq : ∑ i : Fin r, ‖((W n f - W n f₀).toEuclideanLin (ξ n ω)) i‖ ^ 2 =
            ∑ i : Fin r, |((W n f - W n f₀).toEuclideanLin (ξ n ω)) i| ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs]
        rw [hsq]
        exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)
      refine hl2_l1.trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hbdd_i : BddAbove ((fun g : SpecFun ↦ |((W n g - W n f₀).toEuclideanLin (ξ n ω)) i|) ''
          nuisanceConcSet τ₀ τ₁ f₀ n) := by
        obtain ⟨B, hB⟩ := bddAbove_nuisanceLinSet (ξ n) hf₀ (hA_nn n) (hW n) ω
        refine ⟨B, ?_⟩; rintro _ ⟨g, hg, rfl⟩
        have hpi : |((W n g - W n f₀).toEuclideanLin (ξ n ω)) i| ≤
            ‖(W n g - W n f₀).toEuclideanLin (ξ n ω)‖ := by
          simpa only [Real.norm_eq_abs] using
            PiLp.norm_apply_le ((W n g - W n f₀).toEuclideanLin (ξ n ω)) i
        exact hpi.trans (hB ⟨g, hg, rfl⟩)
      exact le_csSup hbdd_i ⟨f, hf, rfl⟩
    have hnn_sup : ∀ ω, 0 ≤ nuisanceLinSup τ₀ τ₁ f₀ (W n) (ξ n) ω := fun ω ↦ by
      rw [nuisanceLinSup_apply]
      have hmem0 : f₀ ∈ nuisanceConcSet τ₀ τ₁ f₀ n := by
        rw [mem_nuisanceConcSet_iff]; refine ⟨hf₀, ?_⟩
        rw [sub_self, norm_zero]
        have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        positivity
      exact le_trans (norm_nonneg _)
        (le_csSup (bddAbove_nuisanceLinSet (ξ n) hf₀ (hA_nn n) (hW n) ω) ⟨f₀, hmem0, rfl⟩)
    have hsup_int : Integrable (nuisanceLinSup τ₀ τ₁ f₀ (W n) (ξ n)) P :=
      hsum_int.mono'
        (aemeasurable_nuisanceLinSup (by omega) hτ₀ hτ₀₁ hf₀ (hA_nn n) (hW n)
          (hξ n).aemeasurable).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hnn_sup ω)]; exact hpt_le ω)
    calc ∫ ω, nuisanceLinSup τ₀ τ₁ f₀ (W n) (ξ n) ω ∂P
        ≤ ∫ ω, ∑ i : Fin r, Zcoord i ω ∂P := integral_mono hsup_int hsum_int hpt_le
      _ = ∑ i : Fin r, ∫ ω, Zcoord i ω ∂P :=
          MeasureTheory.integral_finsetSum _ fun i _ ↦ (hcoord i).1
      _ ≤ ∑ _i : Fin r, (C_ch * (A n / Real.sqrt (Real.log (n : ℝ))) +
            A n * (2 / ((2 : ℝ) ^ n * Real.log (n : ℝ))) *
              (2 * Real.sqrt (2 * M * (n : ℝ) * Real.log 5))) :=
          Finset.sum_le_sum fun i _ ↦ (hcoord i).2
      _ = ub n := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ub]

/-- Convergence in `P`-probability (`TendstoInMeasure`) of `nuisanceLinSup`
(`\label{lemma:uniform_convergence}`). -/
theorem tendstoInMeasure_nuisanceLinSup {r : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ₀ τ₁ M : ℝ} {f₀ : SpecFun}
    (W : (n : ℕ) → SpecFun → Matrix (Fin r) (Fin n) ℝ)
    (ξ : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)) (σSq : (n : ℕ) → Fin n → ℝ≥0) (A : ℕ → ℝ)
    (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ ≤ τ₁) (hM : 0 ≤ M) (hf₀ : f₀ ∈ specTruncSet τ₀ τ₁)
    (hσ : ∀ n j, (σSq n j : ℝ) ≤ M) (hA_nn : ∀ n, 0 ≤ A n)
    (hξ : ∀ n, HasLaw (ξ n) (multivariateGaussian 0 (Matrix.diagonal fun j ↦ (σSq n j : ℝ))) P)
    (hW : ∀ n, ∀ f ∈ specTruncSet τ₀ τ₁, ∀ g ∈ specTruncSet τ₀ τ₁,
      ‖W n f - W n g‖ ≤ A n * ‖f - g‖)
    (hA_lim : Tendsto (fun n : ℕ ↦ A n / Real.sqrt (Real.log (n : ℝ))) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω ↦ nuisanceLinSup τ₀ τ₁ f₀ (W n) (ξ n) ω) atTop
      (fun _ ↦ (0 : ℝ)) := by
  have hint_lim := tendsto_integral_nuisanceLinSup W ξ σSq A hτ₀ hτ₀₁ hM hf₀ hσ hA_nn hξ hW hA_lim
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ MeasureTheory.measureReal_nonneg) ?_
    (by simpa only [zero_div] using hint_lim.div_const ε)
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hmem0 : f₀ ∈ nuisanceConcSet τ₀ τ₁ f₀ n := by
    rw [mem_nuisanceConcSet_iff]; refine ⟨hf₀, ?_⟩
    rw [sub_self, norm_zero]
    have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    positivity
  have hnn : ∀ ω, 0 ≤ nuisanceLinSup τ₀ τ₁ f₀ (W n) (ξ n) ω := fun ω ↦ by
    rw [nuisanceLinSup_apply]
    exact le_trans (norm_nonneg _)
      (le_csSup (bddAbove_nuisanceLinSet (ξ n) hf₀ (hA_nn n) (hW n) ω) ⟨f₀, hmem0, rfl⟩)
  have hcoord := fun i : Fin r ↦
    integral_coord_sup_nuisanceConcSet_le hn hτ₀ hτ₀₁ hM (hσ n) (hA_nn n) hf₀ (hW n) (hξ n) i
  have hsup_int : Integrable (nuisanceLinSup τ₀ τ₁ f₀ (W n) (ξ n)) P := by
    refine (MeasureTheory.integrable_finsetSum (Finset.univ : Finset (Fin r))
      fun i _ ↦ (hcoord i).1).mono'
      (aemeasurable_nuisanceLinSup (by omega) hτ₀ hτ₀₁ hf₀ (hA_nn n) (hW n)
        (hξ n).aemeasurable).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn ω), nuisanceLinSup_apply]
    refine csSup_le ⟨_, f₀, hmem0, rfl⟩ ?_
    rintro _ ⟨f, hf, rfl⟩
    have hl2 : ‖(W n f - W n f₀).toEuclideanLin (ξ n ω)‖ ≤
        ∑ i : Fin r, |((W n f - W n f₀).toEuclideanLin (ξ n ω)) i| := by
      refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      rw [EuclideanSpace.norm_sq_eq]
      have hsq : ∑ i : Fin r, ‖((W n f - W n f₀).toEuclideanLin (ξ n ω)) i‖ ^ 2 =
          ∑ i : Fin r, |((W n f - W n f₀).toEuclideanLin (ξ n ω)) i| ^ 2 :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs]
      rw [hsq]
      exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ abs_nonneg _)
    refine hl2.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hbdd_i : BddAbove ((fun g : SpecFun ↦ |((W n g - W n f₀).toEuclideanLin (ξ n ω)) i|) ''
        nuisanceConcSet τ₀ τ₁ f₀ n) := by
      obtain ⟨B, hB⟩ := bddAbove_nuisanceLinSet (ξ n) hf₀ (hA_nn n) (hW n) ω
      refine ⟨B, ?_⟩; rintro _ ⟨g, hg, rfl⟩
      have hpi : |((W n g - W n f₀).toEuclideanLin (ξ n ω)) i| ≤
          ‖(W n g - W n f₀).toEuclideanLin (ξ n ω)‖ := by
        simpa only [Real.norm_eq_abs] using
          PiLp.norm_apply_le ((W n g - W n f₀).toEuclideanLin (ξ n ω)) i
      exact hpi.trans (hB ⟨g, hg, rfl⟩)
    exact le_csSup hbdd_i ⟨f, hf, rfl⟩
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hnn) hsup_int ε
  have hset : {ω | ε ≤ ‖nuisanceLinSup τ₀ τ₁ f₀ (W n) (ξ n) ω - 0‖} =
      {ω | ε ≤ nuisanceLinSup τ₀ τ₁ f₀ (W n) (ξ n) ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_of_nonneg (hnn ω)]
  rw [hset, le_div_iff₀' hε]
  exact hmarkov

/-- Tail-probability form of `\label{lemma:uniform_convergence}`: for every `ε > 0`,
`P.real {ω | ε ≤ nuisanceLinSup τ₀ τ₁ f₀ (W n) (ξ n) ω} → 0`. -/
theorem tendsto_measureReal_nuisanceLinSup_ge {r : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ₀ τ₁ M : ℝ} {f₀ : SpecFun}
    (W : (n : ℕ) → SpecFun → Matrix (Fin r) (Fin n) ℝ)
    (ξ : (n : ℕ) → Ω → EuclideanSpace ℝ (Fin n)) (σSq : (n : ℕ) → Fin n → ℝ≥0) (A : ℕ → ℝ)
    (hτ₀ : 0 < τ₀) (hτ₀₁ : τ₀ ≤ τ₁) (hM : 0 ≤ M) (hf₀ : f₀ ∈ specTruncSet τ₀ τ₁)
    (hσ : ∀ n j, (σSq n j : ℝ) ≤ M) (hA_nn : ∀ n, 0 ≤ A n)
    (hξ : ∀ n, HasLaw (ξ n) (multivariateGaussian 0 (Matrix.diagonal fun j ↦ (σSq n j : ℝ))) P)
    (hW : ∀ n, ∀ f ∈ specTruncSet τ₀ τ₁, ∀ g ∈ specTruncSet τ₀ τ₁,
      ‖W n f - W n g‖ ≤ A n * ‖f - g‖)
    (hA_lim : Tendsto (fun n : ℕ ↦ A n / Real.sqrt (Real.log (n : ℝ))) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ nuisanceLinSup τ₀ τ₁ f₀ (W n) (ξ n) ω}) atTop (𝓝 0) := by
  have htm := tendstoInMeasure_nuisanceLinSup W ξ σSq A hτ₀ hτ₀₁ hM hf₀ hσ hA_nn hξ hW hA_lim
  rw [MeasureTheory.tendstoInMeasure_iff_measureReal_norm] at htm
  refine (htm ε hε).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  congr 1; ext ω
  have hnn : 0 ≤ nuisanceLinSup τ₀ τ₁ f₀ (W n) (ξ n) ω := by
    rw [nuisanceLinSup_apply]
    have hmem0 : f₀ ∈ nuisanceConcSet τ₀ τ₁ f₀ n := by
      rw [mem_nuisanceConcSet_iff]; refine ⟨hf₀, ?_⟩
      rw [sub_self, norm_zero]
      have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      positivity
    exact le_trans (norm_nonneg _)
      (le_csSup (bddAbove_nuisanceLinSet (ξ n) hf₀ (hA_nn n) (hW n) ω) ⟨f₀, hmem0, rfl⟩)
  simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs, abs_of_nonneg hnn]

end UniformConvergenceChaining

end Papers.arxiv_2409_16207
