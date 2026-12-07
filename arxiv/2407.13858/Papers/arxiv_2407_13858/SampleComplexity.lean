module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Aamir Sohail, Mohsen Heidari, S.
   Sandeep Pradhan, "Quantum Natural Stochastic Pairwise Coordinate Descent", arXiv:2407.13858
   (v2), https://arxiv.org/abs/2407.13858v2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2407_13858.Algorithm2QNSCD
public import Papers.arxiv_2407_13858.Defs
public import Papers.arxiv_2407_13858.EnsembleMetric
public import Papers.arxiv_2407_13858.GradEstimator
public import Papers.arxiv_2407_13858.QFIMEstimator
public import Papers.arxiv_2407_13858.UpdateEquiv

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Sample Complexity (Theorem 4), Errata 4–5, and Intended-Domain Non-Vacuity Witnesses

This module formalizes the sample complexity analysis of 2-QNSCD, the `4π`-periodicity
obstruction for global Assumption 2 on PQC expected losses, and joint intended-domain non-vacuity
witnesses for Sohail, Heidari, and Pradhan, *Quantum Natural Stochastic Pairwise Coordinate Descent*
(`arXiv:2407.13858v2`):

1. **Theorem 4 (`thm:2QNSCDsample-comp`) and Erratum 4**:
   - Elementary contraction inequality `one_sub_pow_le_exp` (`(1 - σ)^k ≤ exp(-k σ)`).
   - Repaired sufficient iteration/sample complexity bounds `sample_complexity_sufficient`,
     `twoQnscd_sampleComplexity_bound`, and `twoQnscd_sampleComplexity_isBigO`
     (`O(c² ln(r₀/(ε-Δ)))`).
   - Necessity proof `informal_iter_bound_necessary` and explicit disproof
     `erratum4_counterexample` showing the informal bound `k ≥ ((1-σ)/σ) ln(r₀/(ε-Δ))` is
     necessary rather than sufficient.
   - Fixed-budget tradeoff `fixed_budget_tradeoff` (`ArticleFile_npj.tex:4007-4014`).
2. **Erratum 5 (`4π`-periodicity obstruction for global Assumption 2 on PQC losses)**:
   - `singleQubitRot_add_four_pi`, `LayeredPQC.unitary_add_four_pi_single`, and
     `LayeredPQC.unitary_add_four_pi_int` establishing `4π`-periodicity in every coordinate.
   - `expectedLoss_pqc_continuous`, `expectedLoss_pqc_exists_global_max`, and
     `expectedLoss_pqc_partialDeriv_eq_zero_of_isMax`.
   - `erratum5_pqc_global_regQGI_forces_const` proving that global `SatisfiesRegQGI` on all of
     `ℝ^c` (`1 < c`) forces any PQC expected loss `expectedLoss Q φ Λ ℓ (C.unitary ·)` to be
     constant.
3. **Joint intended-domain non-vacuity witnesses**:
   - Uniform operator bound `pqcEqfi_dotProduct_le` (`vᵀ F(θ) v ≤ (c / 4) ‖v‖²`) and lower bound
     `regEqfiMetric_inv_dotProduct_ge` on `(regEqfiMetric F β θ)⁻¹`.
   - Smooth quadratic loss witness on a 1-qubit, 3-layer PQC with a 2-state mixed ensemble,
     basin-restricted non-constant `R_Y` PQC classification witness, and entangled 2-qubit
     `LayeredPQC 2 2` nontrivial E-QFIM witness `nonvacuity_pqc_eqfi_nontrivial`.

## Source correspondence

- `ArticleFile_npj.tex` lines 3999–4014 (informal sample complexity and fixed-budget remark)
- `ArticleFile_npj.tex` lines 4265–4306 (Assumption 2, Theorem 3, Theorem 4 `thm:2QNSCDsample-comp`)

## Formalization Notes

See `README.md#formalization-notes` for details on `arXiv:2407.13858v2`:
- **Erratum 4 (`ArticleFile_npj.tex:3999-4002`)**: `k ≥ ((1-σ)/σ) ln(r₀/(ε-Δ))` is necessary, not
  sufficient (`erratum4_counterexample`); the sufficient bound is `k ≥ (1/σ) ln(r₀/(ε-Δ))`.
- **Erratum 5 (`ArticleFile_npj.tex:4265-4294`)**: global Assumption 2 on all of `ℝ^c` forces any
  `4π`-periodic PQC expected loss to be constant (`erratum5_pqc_global_regQGI_forces_const`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace Papers.arxiv_2407_13858

private lemma singleQubitRot_eq (σ : Matrix (Fin 2) (Fin 2) ℂ) (α : ℝ) :
    singleQubitRot σ α =
      (Real.cos (α / 2) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (Complex.I * (Real.sin (α / 2) : ℂ)) • σ := rfl

private lemma pauliMat_Y_eq : pauliMat .Y = TauCeti.pauli ![0, 1, 0] := rfl

private lemma pauliMat_Z_eq : pauliMat .Z = TauCeti.pauli ![0, 0, 1] := rfl

private lemma liftQubitOp_eq {d : ℕ} (p : Fin d) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    liftQubitOp p M =
      tensorQubitOps (Function.update (fun _ : Fin d ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) p M) :=
  rfl

private lemma sigmaOp_eq {d L : ℕ} (C : LayeredPQC d L) (a : Fin L) (p : Fin d) :
    C.sigmaOp a p = liftQubitOp p (pauliMat (C.pauli a p)) := rfl

private lemma generator_eq {d L : ℕ} (C : LayeredPQC d L) (θ : Coord d L → ℝ) (k : Coord d L) :
    C.generator θ k =
      (C.layerProd θ 0 k.1.1)ᴴ * ((1 / 2 : ℂ) • C.sigmaOp k.1 k.2) * C.layerProd θ 0 k.1.1 :=
  rfl

private lemma erratum1PQC_fixedGate0 :
    (erratum1PQC.fixedGate 0 : Matrix (QubitIdx 2) (QubitIdx 2) ℂ) = cnotMatrix := rfl

private lemma paramLayer_eq {d L : ℕ} (C : LayeredPQC d L) (a : Fin L) (θ : Coord d L → ℝ) :
    C.paramLayer a θ =
      tensorQubitOps fun p ↦ singleQubitRot (pauliMat (C.pauli a p)) (θ (a, p)) := rfl

private lemma layerUnitary_eq {d L : ℕ} (C : LayeredPQC d L) (a : Fin L) (θ : Coord d L → ℝ) :
    C.layerUnitary a θ =
      (C.fixedGate a : Matrix (QubitIdx d) (QubitIdx d) ℂ) * C.paramLayer a θ := rfl

private lemma unitary_eq {d L : ℕ} (C : LayeredPQC d L) (θ : Coord d L → ℝ) :
    C.unitary θ = C.layerProd θ 0 L := rfl

private lemma layerProd_zero_eq {d L : ℕ} (C : LayeredPQC d L) (θ : Coord d L → ℝ) (lo : ℕ) :
    C.layerProd θ lo 0 = 1 := rfl

private lemma layerProd_succ_eq {d L : ℕ} (C : LayeredPQC d L) (θ : Coord d L → ℝ)
    (lo hi : ℕ) :
    C.layerProd θ lo (hi + 1) =
      if lo ≤ hi then
        (if h : hi < L then C.layerUnitary ⟨hi, h⟩ θ else 1) * C.layerProd θ lo hi
      else 1 := rfl

private lemma bornProb_eq_trace_re {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    (Λ : QuantumInformation.QuantumObservable ι γ) (U : Matrix ι ι ℂ) (φ : ι → ℂ) (yhat : γ) :
    bornProb Λ U φ yhat =
      (CStarMatrix.ofMatrix.symm (Λ yhat) * (U * pureDensity φ * Uᴴ)).trace.re := rfl

private lemma perSampleLoss_eq {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq ι]
    (Λ : QuantumInformation.QuantumObservable ι γ) (ℓ : γ → γ → ℝ)
    (U : Matrix ι ι ℂ) (φ : ι → ℂ) (y : γ) :
    perSampleLoss Λ ℓ U φ y = ∑ yhat : γ, ℓ y yhat * bornProb Λ U φ yhat := rfl

private lemma expectedLoss_eq {χ ι γ : Type*} [Fintype χ] [Fintype ι] [Fintype γ] [DecidableEq ι]
    (Q : χ × γ → ℝ) (φ : χ → (ι → ℂ))
    (Λ : QuantumInformation.QuantumObservable ι γ) (ℓ : γ → γ → ℝ)
    (U : Matrix ι ι ℂ) :
    expectedLoss Q φ Λ ℓ U = ∑ xy : χ × γ, Q xy * perSampleLoss Λ ℓ U (φ xy.1) xy.2 := rfl

private lemma zeroOneLoss_eq (y yhat : Bool) :
    zeroOneLoss y yhat = if y = yhat then 0 else 1 := rfl

/-! ### 1. Theorem 4: Sample Complexity of 2-QNSCD (`thm:2QNSCDsample-comp`) and Erratum 4 -/

section SampleComplexity

/-- Elementary exponential bound `(1 - σ) ^ k ≤ exp(-(k : ℝ) * σ)` whenever `σ ≤ 1`. -/
theorem one_sub_pow_le_exp {σ : ℝ} (hσ : σ ≤ 1) (k : ℕ) :
    (1 - σ) ^ k ≤ Real.exp (-(k : ℝ) * σ) := by
  have h1 : 0 ≤ 1 - σ := sub_nonneg.2 hσ
  have h2 : 1 - σ ≤ Real.exp (-σ) := by linarith [Real.add_one_le_exp (-σ)]
  calc
    (1 - σ) ^ k ≤ (Real.exp (-σ)) ^ k := pow_le_pow_left₀ h1 h2 k
    _ = Real.exp ((k : ℝ) * (-σ)) := (Real.exp_nat_mul (-σ) k).symm
    _ = Real.exp (-(k : ℝ) * σ) := by ring_nf

/-- Sufficient iteration threshold for `(1 - σ)^k * r₀ + Δ ≤ ε` (repaired sample-complexity
condition): `(1 / σ) * log (r₀ / (ε - Δ)) ≤ k`. -/
theorem sample_complexity_sufficient {σ r₀ Δ ε : ℝ} {e : ℕ → ℝ} {k : ℕ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hr₀ : 0 < r₀) (hε : Δ < ε)
    (he : ∀ m, e m ≤ (1 - σ) ^ m * r₀ + Δ)
    (hk : (1 / σ) * Real.log (r₀ / (ε - Δ)) ≤ (k : ℝ)) :
    e k ≤ ε := by
  have hdiff : 0 < ε - Δ := sub_pos.2 hε
  have hmul : Real.log (r₀ / (ε - Δ)) ≤ (k : ℝ) * σ := by
    have h := mul_le_mul_of_nonneg_right hk hσ0.le
    rw [one_div, inv_mul_eq_div, div_mul_cancel₀ _ hσ0.ne'] at h
    exact h
  have hneg : -(k : ℝ) * σ ≤ Real.log ((ε - Δ) / r₀) := by
    rw [← inv_div r₀ (ε - Δ), Real.log_inv]
    linarith
  have hexp : Real.exp (-(k : ℝ) * σ) ≤ (ε - Δ) / r₀ := by
    calc
      Real.exp (-(k : ℝ) * σ) ≤ Real.exp (Real.log ((ε - Δ) / r₀)) :=
        Real.exp_le_exp.2 hneg
      _ = (ε - Δ) / r₀ := Real.exp_log (div_pos hdiff hr₀)
  have hpow : (1 - σ) ^ k * r₀ ≤ ε - Δ := by
    calc
      (1 - σ) ^ k * r₀ ≤ Real.exp (-(k : ℝ) * σ) * r₀ :=
        mul_le_mul_of_nonneg_right (one_sub_pow_le_exp hσ1 k) hr₀.le
      _ ≤ ((ε - Δ) / r₀) * r₀ := mul_le_mul_of_nonneg_right hexp hr₀.le
      _ = ε - Δ := div_mul_cancel₀ _ hr₀.ne'
  linarith [he k]

/-- **Theorem 4 (`thm:2QNSCDsample-comp`, `ArticleFile_npj.tex:4300-4306`, explicit bound)**:
with contraction factor `σ = 4 μBar β / (c² Ls₂) ≤ 1` and `6` samples per iteration, taking
`k = ⌈(1 / σ) ln (r₀ / (ε - Δ))⌉` iterations suffices for `e k ≤ ε` using at most
`(3 / 2) (Ls₂ / (μBar β)) c² ln (r₀ / (ε - Δ)) + 6` quantum samples whenever `ε - Δ ≤ r₀`. -/
theorem twoQnscd_sampleComplexity_bound {c : ℕ} {μBar β Ls₂ r₀ Δ ε : ℝ} {e : ℕ → ℝ}
    (hc : 2 < c) (hμ : 0 < μBar) (hβ : 0 < β) (hLs : 0 < Ls₂)
    (hσ : 4 * μBar * β / ((c : ℝ) ^ 2 * Ls₂) ≤ 1)
    (hε : Δ < ε) (hr₀ : ε - Δ ≤ r₀)
    (he : ∀ m, e m ≤ (1 - 4 * μBar * β / ((c : ℝ) ^ 2 * Ls₂)) ^ m * r₀ + Δ) :
    let σ := 4 * μBar * β / ((c : ℝ) ^ 2 * Ls₂)
    let k := Nat.ceil ((1 / σ) * Real.log (r₀ / (ε - Δ)))
    e k ≤ ε ∧
      (6 * k : ℝ) ≤
        (3 / 2) * (Ls₂ / (μBar * β)) * (c : ℝ) ^ 2 * Real.log (r₀ / (ε - Δ)) + 6 := by
  intro σ k
  have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hσ0 : 0 < σ := by positivity
  have hdiff : 0 < ε - Δ := sub_pos.2 hε
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le hdiff hr₀
  have hlog_nn : 0 ≤ Real.log (r₀ / (ε - Δ)) :=
    Real.log_nonneg ((one_le_div hdiff).2 hr₀)
  have hx_nn : 0 ≤ (1 / σ) * Real.log (r₀ / (ε - Δ)) := by positivity
  refine ⟨sample_complexity_sufficient hσ0 hσ hr₀_pos hε he (Nat.le_ceil _), ?_⟩
  have hk_lt : (k : ℝ) < (1 / σ) * Real.log (r₀ / (ε - Δ)) + 1 :=
    Nat.ceil_lt_add_one hx_nn
  have h6k : (6 * k : ℝ) ≤ 6 * ((1 / σ) * Real.log (r₀ / (ε - Δ))) + 6 := by linarith
  have hcoef : 6 * (1 / σ) = (3 / 2) * (Ls₂ / (μBar * β)) * (c : ℝ) ^ 2 := by
    simp only [σ]
    field_simp [hc0.ne', hμ.ne', hβ.ne', hLs.ne']
    ring
  nlinarith [hcoef]

/-- **Theorem 4 (`thm:2QNSCDsample-comp`, `ArticleFile_npj.tex:4300-4306`, asymptotic `O(...)`)**:
for fixed `Ls₂, μBar, β > 0` and `r₀ > ε - Δ > 0`, the sufficient sample count for 2-QNSCD is
`O(c² ln(r₀ / (ε - Δ)))` as `c → ∞`. -/
theorem twoQnscd_sampleComplexity_isBigO {Ls₂ μBar β r₀ Δ ε : ℝ}
    (hLs : 0 < Ls₂) (hμ : 0 < μBar) (hβ : 0 < β) (hε : Δ < ε) (hr₀ : ε - Δ < r₀) :
    Asymptotics.IsBigO Filter.atTop
      (fun c : ℕ ↦
        (6 * Nat.ceil ((c : ℝ) ^ 2 * Ls₂ / (4 * μBar * β) * Real.log (r₀ / (ε - Δ))) : ℝ))
      (fun c : ℕ ↦ (c : ℝ) ^ 2 * Real.log (r₀ / (ε - Δ))) := by
  have hdiff : 0 < ε - Δ := sub_pos.2 hε
  have hratio : 1 < r₀ / (ε - Δ) := (one_lt_div hdiff).2 hr₀
  have hlog : 0 < Real.log (r₀ / (ε - Δ)) := Real.log_pos hratio
  rw [Asymptotics.isBigO_iff]
  refine ⟨(3 / 2 : ℝ) * (Ls₂ / (μBar * β)) + 6 / Real.log (r₀ / (ε - Δ)),
    Filter.eventually_atTop.2 ⟨1, fun c hc ↦ ?_⟩⟩
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hx_nn : 0 ≤ (c : ℝ) ^ 2 * Ls₂ / (4 * μBar * β) * Real.log (r₀ / (ε - Δ)) := by
    positivity
  have hceil : (Nat.ceil ((c : ℝ) ^ 2 * Ls₂ / (4 * μBar * β) * Real.log (r₀ / (ε - Δ))) : ℝ) <
      (c : ℝ) ^ 2 * Ls₂ / (4 * μBar * β) * Real.log (r₀ / (ε - Δ)) + 1 :=
    Nat.ceil_lt_add_one hx_nn
  have hlhs_nn : 0 ≤
      (6 * Nat.ceil ((c : ℝ) ^ 2 * Ls₂ / (4 * μBar * β) * Real.log (r₀ / (ε - Δ))) : ℝ) := by
    positivity
  have hrhs_nn : 0 ≤ (c : ℝ) ^ 2 * Real.log (r₀ / (ε - Δ)) := by positivity
  rw [Real.norm_of_nonneg hlhs_nn, Real.norm_of_nonneg hrhs_nn]
  have h6 : (6 : ℝ) ≤ (6 / Real.log (r₀ / (ε - Δ))) * ((c : ℝ) ^ 2 * Real.log (r₀ / (ε - Δ))) := by
    have hcsq : (1 : ℝ) ≤ (c : ℝ) ^ 2 := by nlinarith
    calc
      (6 : ℝ) ≤ 6 * (c : ℝ) ^ 2 := by linarith
      _ = (6 / Real.log (r₀ / (ε - Δ))) * ((c : ℝ) ^ 2 * Real.log (r₀ / (ε - Δ))) := by
            field_simp [hlog.ne']
  have hterm : 6 * ((c : ℝ) ^ 2 * Ls₂ / (4 * μBar * β) * Real.log (r₀ / (ε - Δ))) =
      ((3 / 2 : ℝ) * (Ls₂ / (μBar * β))) * ((c : ℝ) ^ 2 * Real.log (r₀ / (ε - Δ))) := by
    field_simp [hμ.ne', hβ.ne']
    ring
  have hmul : (6 * Nat.ceil ((c : ℝ) ^ 2 * Ls₂ / (4 * μBar * β) * Real.log (r₀ / (ε - Δ))) : ℝ) =
      6 * (Nat.ceil ((c : ℝ) ^ 2 * Ls₂ / (4 * μBar * β) * Real.log (r₀ / (ε - Δ))) : ℝ) := by
    ring
  linarith

/-- **Erratum 4 (`ArticleFile_npj.tex:3999-4002`, necessity direction)**: for `0 < σ < 1`,
`(1 - σ)^k * r₀ + Δ ≤ ε` implies `((1 - σ) / σ) * log (r₀ / (ε - Δ)) ≤ k`. -/
theorem informal_iter_bound_necessary {σ r₀ Δ ε : ℝ} {k : ℕ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hr₀ : 0 < r₀) (hε : Δ < ε)
    (hbound : (1 - σ) ^ k * r₀ + Δ ≤ ε) :
    ((1 - σ) / σ) * Real.log (r₀ / (ε - Δ)) ≤ (k : ℝ) := by
  have h1σ : 0 < 1 - σ := sub_pos.2 hσ1
  have hdiff : 0 < ε - Δ := sub_pos.2 hε
  have hpow_le : (1 - σ) ^ k ≤ (ε - Δ) / r₀ := (le_div_iff₀ hr₀).2 (by linarith)
  have hlog_pow : (k : ℝ) * Real.log (1 - σ) ≤ Real.log ((ε - Δ) / r₀) := by
    calc
      (k : ℝ) * Real.log (1 - σ) = Real.log ((1 - σ) ^ k) := (Real.log_pow (1 - σ) k).symm
      _ ≤ Real.log ((ε - Δ) / r₀) := Real.log_le_log (pow_pos h1σ k) hpow_le
  have hlog_neg : Real.log (r₀ / (ε - Δ)) ≤ (k : ℝ) * (-Real.log (1 - σ)) := by
    rw [← inv_div (ε - Δ) r₀, Real.log_inv]
    linarith
  have hlog_inv : -Real.log (1 - σ) ≤ σ / (1 - σ) := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.2 h1σ)
    rw [Real.log_inv] at h
    have hsub : (1 - σ)⁻¹ - 1 = σ / (1 - σ) := by
      field_simp [h1σ.ne']
      ring
    linarith
  have hk_mul : Real.log (r₀ / (ε - Δ)) ≤ (k : ℝ) * (σ / (1 - σ)) :=
    hlog_neg.trans (mul_le_mul_of_nonneg_left hlog_inv (Nat.cast_nonneg k))
  have hcoef_pos : 0 < (1 - σ) / σ := div_pos h1σ hσ0
  have hres := mul_le_mul_of_nonneg_left hk_mul hcoef_pos.le
  have hcancel : ((1 - σ) / σ) * ((k : ℝ) * (σ / (1 - σ))) = (k : ℝ) := by
    field_simp [h1σ.ne', hσ0.ne']
  rwa [hcancel] at hres

/-- **Erratum 4 (`ArticleFile_npj.tex:3999-4002`, disproof)**: the informal condition
`k ≥ ((1 - σ) / σ) * log (r₀ / (ε - Δ))` is NOT sufficient for `(1 - σ)^k * r₀ + Δ ≤ ε`,
witnessed by `σ = 1/2, r₀ = 1, Δ = 0, ε = exp(-1), k = 1`. -/
theorem erratum4_counterexample :
    let σ : ℝ := 1 / 2
    let r₀ : ℝ := 1
    let Δ : ℝ := 0
    let ε : ℝ := Real.exp (-1)
    let k : ℕ := 1
    0 < σ ∧ σ < 1 ∧ 0 < r₀ ∧ Δ < ε ∧
      ((1 - σ) / σ) * Real.log (r₀ / (ε - Δ)) ≤ (k : ℝ) ∧
      ε < (1 - σ) ^ k * r₀ + Δ := by
  intro σ r₀ Δ ε k
  have hlog : Real.log (r₀ / (ε - Δ)) = 1 := by
    simp only [r₀, ε, Δ, sub_zero, one_div, Real.exp_neg, inv_inv, Real.log_exp]
  have hexp_lt : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg]
    exact inv_lt_of_inv_lt₀ (by norm_num) (by norm_num; linarith [Real.exp_one_gt_d9])
  refine ⟨by norm_num, by norm_num, by norm_num, Real.exp_pos (-1), ?_, ?_⟩
  · simp only [σ, k, hlog]; norm_num
  · norm_num [σ, r₀, Δ, ε, k]; exact hexp_lt

/-- **Fixed-budget tradeoff remark (`ArticleFile_npj.tex:4007-4014`)**: given a total budget of
`6 * k` quantum samples, an `n`-shot scheme (`0 < n`) executes `m = 6 * k / n` updates using at
most `6 * k` samples (with `6 * k < n * (m + 1)`) and achieves `e' (6 * k / n)`. -/
theorem fixed_budget_tradeoff {k n : ℕ} (hn : 0 < n) {σ' r₀ Δ' : ℝ}
    {e' : ℕ → ℝ} (he' : ∀ m, e' m ≤ (1 - σ') ^ m * r₀ + Δ') :
    let m := (6 * k) / n
    n * m ≤ 6 * k ∧ 6 * k < n * (m + 1) ∧ e' m ≤ (1 - σ') ^ m * r₀ + Δ' :=
  ⟨Nat.mul_div_le (6 * k) n, Nat.lt_mul_div_succ (6 * k) hn, he' ((6 * k) / n)⟩

end SampleComplexity

/-! ### 2. Erratum 5: `4π`-Periodicity Obstruction for Global Assumption 2 on PQC Losses -/

section Erratum5Periodicity

/-- Every single-qubit Pauli rotation gate is `4π`-periodic: `R_σ(α + 4π) = R_σ(α)`. -/
theorem singleQubitRot_add_four_pi (σ : Matrix (Fin 2) (Fin 2) ℂ) (α : ℝ) :
    singleQubitRot σ (α + 4 * Real.pi) = singleQubitRot σ α := by
  rw [singleQubitRot_eq, singleQubitRot_eq]
  have hdiv : (α + 4 * Real.pi) / 2 = α / 2 + 2 * Real.pi := by ring
  rw [hdiv, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma singleQubitRot_sub_four_pi (σ : Matrix (Fin 2) (Fin 2) ℂ) (α : ℝ) :
    singleQubitRot σ (α - 4 * Real.pi) = singleQubitRot σ α := by
  exact (singleQubitRot_add_four_pi σ (α - 4 * Real.pi)).symm.trans (by rw [sub_add_cancel])

private lemma singleQubitRot_add_four_pi_mul_nat (σ : Matrix (Fin 2) (Fin 2) ℂ) (α : ℝ) (n : ℕ) :
    singleQubitRot σ (α + 4 * Real.pi * (n : ℝ)) = singleQubitRot σ α := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,
      show α + 4 * Real.pi * ((k : ℝ) + 1) = (α + 4 * Real.pi * (k : ℝ)) + 4 * Real.pi by ring,
      singleQubitRot_add_four_pi, ih]

private lemma singleQubitRot_sub_four_pi_mul_nat (σ : Matrix (Fin 2) (Fin 2) ℂ) (α : ℝ) (n : ℕ) :
    singleQubitRot σ (α - 4 * Real.pi * (n : ℝ)) = singleQubitRot σ α := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,
      show α - 4 * Real.pi * ((k : ℝ) + 1) = (α - 4 * Real.pi * (k : ℝ)) - 4 * Real.pi by ring,
      singleQubitRot_sub_four_pi, ih]

private lemma singleQubitRot_add_four_pi_mul_int (σ : Matrix (Fin 2) (Fin 2) ℂ) (α : ℝ) (n : ℤ) :
    singleQubitRot σ (α + 4 * Real.pi * (n : ℝ)) = singleQubitRot σ α := by
  cases n with
  | ofNat m => simpa using singleQubitRot_add_four_pi_mul_nat σ α m
  | negSucc m =>
    have heq : α + 4 * Real.pi * (Int.negSucc m : ℝ) = α - 4 * Real.pi * ((m + 1 : ℕ) : ℝ) := by
      rw [Int.cast_negSucc, Nat.cast_succ]; ring
    rw [heq]
    exact singleQubitRot_sub_four_pi_mul_nat σ α (m + 1)

private lemma LayeredPQC.unitary_congr_param {d L : ℕ} (C : LayeredPQC d L)
    {θ₁ θ₂ : Coord d L → ℝ}
    (hrot : ∀ a p,
      singleQubitRot (pauliMat (C.pauli a p)) (θ₁ (a, p)) =
        singleQubitRot (pauliMat (C.pauli a p)) (θ₂ (a, p))) :
    C.unitary θ₁ = C.unitary θ₂ := by
  have hparam : ∀ a : Fin L, C.paramLayer a θ₁ = C.paramLayer a θ₂ := fun a ↦ by
    rw [paramLayer_eq, paramLayer_eq]
    congr 1
    funext p
    exact hrot a p
  have hlayer : ∀ a : Fin L, C.layerUnitary a θ₁ = C.layerUnitary a θ₂ := fun a ↦ by
    rw [layerUnitary_eq, layerUnitary_eq, hparam a]
  have hprod : ∀ hi : ℕ, C.layerProd θ₁ 0 hi = C.layerProd θ₂ 0 hi := fun hi ↦ by
    induction hi with
    | zero => rw [layerProd_zero_eq, layerProd_zero_eq]
    | succ k ih =>
      rw [layerProd_succ_eq, layerProd_succ_eq, ih]
      split_ifs with _ h2
      · rw [hlayer ⟨k, h2⟩]
      · rfl
      · rfl
  rw [unitary_eq, unitary_eq]
  exact hprod L

/-- Shifting any single parameter coordinate by `4π` leaves the PQC unitary unchanged. -/
theorem LayeredPQC.unitary_add_four_pi_single {d L : ℕ} (C : LayeredPQC d L)
    (θ : Coord d L → ℝ) (k : Coord d L) :
    C.unitary (θ + (4 * Real.pi) • Pi.single k 1) = C.unitary θ := by
  refine C.unitary_congr_param fun a p ↦ ?_
  by_cases h : (a, p) = k
  · subst h
    simp [Pi.single_eq_same, singleQubitRot_add_four_pi]
  · simp [Pi.single_eq_of_ne h]

/-- Shifting every parameter coordinate by an integer multiple of `4π` leaves the PQC unitary
unchanged. -/
theorem LayeredPQC.unitary_add_four_pi_int {d L : ℕ} (C : LayeredPQC d L)
    (θ : Coord d L → ℝ) (m : Coord d L → ℤ) :
    C.unitary (fun k ↦ θ k + 4 * Real.pi * (m k : ℝ)) = C.unitary θ :=
  C.unitary_congr_param fun _ _ ↦ singleQubitRot_add_four_pi_mul_int _ _ _

/-- Every PQC expected loss `θ ↦ expectedLoss Q φ Λ ℓ (C.unitary θ)` is continuous on `ℝ^c`. -/
theorem expectedLoss_pqc_continuous {d L : ℕ} {χ γ : Type*} [Fintype χ] [Fintype γ]
    (Q : χ × γ → ℝ) (φ : χ → (QubitIdx d → ℂ))
    (C : LayeredPQC d L) (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ)
    (ℓ : γ → γ → ℝ) :
    Continuous (fun θ : Coord d L → ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary θ)) := by
  have hU : ∀ x y : QubitIdx d, Continuous (fun θ : Coord d L → ℝ ↦ C.unitary θ x y) :=
    fun x y ↦ (C.unitary_contDiff x y).continuous
  have hborn : ∀ (x : χ) (yhat : γ),
      Continuous (fun θ : Coord d L → ℝ ↦ bornProb Λ (C.unitary θ) (φ x) yhat) := by
    intro x yhat
    have hfun : (fun θ : Coord d L → ℝ ↦ bornProb Λ (C.unitary θ) (φ x) yhat) =
        fun θ ↦ (∑ i : QubitIdx d, ∑ j : QubitIdx d,
          CStarMatrix.ofMatrix.symm (Λ yhat) i j *
            ∑ u : QubitIdx d, (∑ v : QubitIdx d, C.unitary θ j v * pureDensity (φ x) v u) *
              star (C.unitary θ i u)).re := by
      funext θ
      rw [bornProb_eq_trace_re]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hfun]
    fun_prop
  simp_rw [expectedLoss_eq, perSampleLoss_eq]
  fun_prop

/-- Every PQC expected loss attains a global maximum on all of `Coord d L → ℝ` by continuity and
`4π`-periodicity. -/
theorem expectedLoss_pqc_exists_global_max {d L : ℕ} {χ γ : Type*} [Fintype χ] [Fintype γ]
    (Q : χ × γ → ℝ) (φ : χ → (QubitIdx d → ℂ))
    (C : LayeredPQC d L) (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ)
    (ℓ : γ → γ → ℝ) :
    ∃ θMax : Coord d L → ℝ, ∀ θ : Coord d L → ℝ,
      expectedLoss Q φ Λ ℓ (C.unitary θ) ≤ expectedLoss Q φ Λ ℓ (C.unitary θMax) := by
  let K : Set (Coord d L → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 (4 * Real.pi)
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_ne : K.Nonempty := ⟨0, fun k _ ↦ ⟨le_rfl, by positivity⟩⟩
  have hcont : ContinuousOn (fun θ ↦ expectedLoss Q φ Λ ℓ (C.unitary θ)) K :=
    (expectedLoss_pqc_continuous Q φ C Λ ℓ).continuousOn
  obtain ⟨θMax, _, hMax⟩ := hK_comp.exists_isMaxOn hK_ne hcont
  refine ⟨θMax, fun θ ↦ ?_⟩
  have h4pi : 0 < 4 * Real.pi := by positivity
  let m : Coord d L → ℤ := fun k ↦ Int.floor (θ k / (4 * Real.pi))
  let θ' : Coord d L → ℝ := fun k ↦ θ k - 4 * Real.pi * (m k : ℝ)
  have hθ'_mem : θ' ∈ K := by
    intro k _
    have hfl : (m k : ℝ) ≤ θ k / (4 * Real.pi) := Int.floor_le _
    have hlt : θ k / (4 * Real.pi) < (m k : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 : 4 * Real.pi * (m k : ℝ) ≤ θ k := by
      have := mul_le_mul_of_nonneg_left hfl h4pi.le
      rwa [mul_div_cancel₀ _ h4pi.ne'] at this
    have h2 : θ k < 4 * Real.pi * ((m k : ℝ) + 1) := by
      have := mul_lt_mul_of_pos_left hlt h4pi
      rwa [mul_div_cancel₀ _ h4pi.ne'] at this
    exact ⟨by simp only [θ']; linarith, by simp only [θ']; linarith⟩
  have hshift : (fun k ↦ θ' k + 4 * Real.pi * (m k : ℝ)) = θ := funext fun k ↦ by
    simp only [θ']; ring
  have hU : C.unitary θ = C.unitary θ' := by
    rw [← hshift]
    exact C.unitary_add_four_pi_int θ' m
  rw [hU]
  exact hMax hθ'_mem

/-- At any global maximizer `θMax` of a PQC expected loss, every coordinate partial derivative
vanishes. -/
theorem expectedLoss_pqc_partialDeriv_eq_zero_of_isMax {d L : ℕ} {χ γ : Type*}
    [Fintype χ] [Fintype γ]
    (Q : χ × γ → ℝ) (φ : χ → (QubitIdx d → ℂ))
    (C : LayeredPQC d L) (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ)
    (ℓ : γ → γ → ℝ) {θMax : Coord d L → ℝ}
    (hMax : ∀ θ : Coord d L → ℝ,
      expectedLoss Q φ Λ ℓ (C.unitary θ) ≤ expectedLoss Q φ Λ ℓ (C.unitary θMax))
    (k : Coord d L) :
    deriv (fun t : ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary (Function.update θMax k t)))
      (θMax k) = 0 := by
  have hlocal : IsLocalMax
      (fun t : ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary (Function.update θMax k t))) (θMax k) := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    simpa [Function.update_eq_self] using hMax (Function.update θMax k t)
  exact hlocal.deriv_eq_zero

/-- **Erratum 5 (`ArticleFile_npj.tex:4265-4294`)**: for ANY layered PQC with `1 < c`, any pure
ensemble `E`, and any `β, μBar > 0`, global regularized QGI (`SatisfiesRegQGI`) on all of `ℝ^c`
forces the PQC expected loss `expectedLoss Q φ Λ ℓ (C.unitary ·)` to be constant. -/
theorem erratum5_pqc_global_regQGI_forces_const {d L : ℕ} {χ χ' γ : Type*}
    [Fintype χ] [Fintype χ'] [Fintype γ]
    (hc : 1 < Fintype.card (Coord d L))
    (Q : χ × γ → ℝ) (φ : χ → (QubitIdx d → ℂ))
    (C : LayeredPQC d L) (E : PureEnsemble χ' (QubitIdx d))
    (Λ : QuantumInformation.QuantumObservable (QubitIdx d) γ) (ℓ : γ → γ → ℝ)
    {β μBar : ℝ} (hβ : 0 < β) (hμ : 0 < μBar) {θStar : Coord d L → ℝ}
    (hmin : ∀ θ, expectedLoss Q φ Λ ℓ (C.unitary θStar) ≤ expectedLoss Q φ Λ ℓ (C.unitary θ))
    (hQGI : SatisfiesRegQGI (pqcEqfi C E) β μBar θStar
      (fun θ ↦ expectedLoss Q φ Λ ℓ (C.unitary θ))
      (fun θ k ↦ deriv (fun t : ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary (Function.update θ k t)))
        (θ k))) :
    ∀ θ, expectedLoss Q φ Λ ℓ (C.unitary θ) = expectedLoss Q φ Λ ℓ (C.unitary θStar) := by
  have hPL := satisfiesRegQGI_implies_PL hc hβ (pqcEqfi_posSemidef C E) hQGI
  obtain ⟨θMax, hMax⟩ := expectedLoss_pqc_exists_global_max Q φ C Λ ℓ
  have hgrad0 : (fun k ↦ deriv
      (fun t : ℝ ↦ expectedLoss Q φ Λ ℓ (C.unitary (Function.update θMax k t))) (θMax k)) = 0 :=
    funext fun k ↦ expectedLoss_pqc_partialDeriv_eq_zero_of_isMax Q φ C Λ ℓ hMax k
  have hpl_max := hPL θMax
  dsimp only at hpl_max
  rw [hgrad0, dotProduct_zero, mul_zero] at hpl_max
  have hprod : 0 < 2 * β * μBar := by positivity
  have hle : expectedLoss Q φ Λ ℓ (C.unitary θMax) ≤ expectedLoss Q φ Λ ℓ (C.unitary θStar) := by
    nlinarith [hmin θMax]
  intro θ
  exact le_antisymm ((hMax θ).trans hle) (hmin θ)

end Erratum5Periodicity

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma psd_entry_sq_le_mul_diag {κ : Type*} [Finite κ]
    {M : Matrix κ κ ℝ} (hM : M.PosSemidef) (i j : κ) :
    M i j ^ 2 ≤ M i i * M j j := by
  classical
  let _ := Fintype.ofFinite κ
  have hsymm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM.isHermitian
  have hMji : M j i = M i j := congrFun (congrFun hsymm.eq i) j
  have hquad : ∀ t : ℝ, 0 ≤ M i i * t ^ 2 + 2 * M i j * t + M j j := by
    intro t
    let x : κ → ℝ := t • Pi.single i 1 + Pi.single j 1
    have hnn := hM.dotProduct_mulVec_nonneg x
    have hcalc : star x ⬝ᵥ M.mulVec x = M i i * t ^ 2 + 2 * M i j * t + M j j := by
      simp only [x, dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_add, add_mul,
        Finset.sum_add_distrib, hMji]
      ring
    linarith
  by_cases hMi : M i i = 0
  · have hMij : M i j = 0 := by
      by_contra hne
      have hval := hquad (-(M j j + 1) / (2 * M i j))
      rw [hMi, zero_mul, zero_add] at hval
      have hmul : 2 * M i j * (-(M j j + 1) / (2 * M i j)) = -(M j j + 1) := by
        field_simp [hne]
      linarith
    rw [hMij, hMi]; simp
  · have hMi_nn : 0 ≤ M i i := by
      have h0 := hM.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h0
    have hMi_pos : 0 < M i i := lt_of_le_of_ne hMi_nn (Ne.symm hMi)
    have hval := hquad (-M i j / M i i)
    have hmul := mul_nonneg hval hMi_pos.le
    have hsimp : (M i i * (-M i j / M i i) ^ 2 + 2 * M i j * (-M i j / M i i) + M j j) * M i i =
        M i i * M j j - M i j ^ 2 := by
      field_simp [hMi]; ring
    linarith

private lemma pqcEqfi_dotProduct_le {d L : ℕ} {χ : Type*} [Fintype χ]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d)) (θ v : Coord d L → ℝ) :
    v ⬝ᵥ (pqcEqfi C E θ).mulVec v ≤ ((Fintype.card (Coord d L) : ℝ) / 4) * (v ⬝ᵥ v) := by
  have hpsd : (pqcEqfi C E θ).PosSemidef := pqcEqfi_posSemidef C E θ
  have hdiag : ∀ k : Coord d L, pqcEqfi C E θ k k ≤ 1 / 4 := by
    intro k
    rw [pqcEqfi_def, C.eqfiMatrix_diag E θ k]
    linarith [sq_nonneg ((C.generator θ k * E.density).trace.re)]
  have hentry : ∀ i j : Coord d L, |pqcEqfi C E θ i j| ≤ 1 / 4 := by
    intro i j
    have hnn : ∀ k, 0 ≤ pqcEqfi C E θ k k := fun k ↦ by
      have h0 := hpsd.dotProduct_mulVec_nonneg (Pi.single k (1 : ℝ))
      simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h0
    have hsq : pqcEqfi C E θ i j ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      calc
        pqcEqfi C E θ i j ^ 2 ≤ pqcEqfi C E θ i i * pqcEqfi C E θ j j :=
          psd_entry_sq_le_mul_diag hpsd i j
        _ ≤ (1 / 4 : ℝ) * (1 / 4 : ℝ) :=
          mul_le_mul (hdiag i) (hdiag j) (hnn j) (by norm_num)
        _ = (1 / 4 : ℝ) ^ 2 := by ring
    exact abs_le.mpr (abs_le_of_sq_le_sq' hsq (by norm_num))
  have hterm : ∀ i j : Coord d L,
      v i * (pqcEqfi C E θ i j * v j) ≤ (1 / 8 : ℝ) * (v i ^ 2 + v j ^ 2) := by
    intro i j
    have h1 : v i * (pqcEqfi C E θ i j * v j) ≤ |pqcEqfi C E θ i j| * (|v i| * |v j|) := by
      calc
        v i * (pqcEqfi C E θ i j * v j) = pqcEqfi C E θ i j * (v i * v j) := by ring
        _ ≤ |pqcEqfi C E θ i j * (v i * v j)| := le_abs_self _
        _ = |pqcEqfi C E θ i j| * (|v i| * |v j|) := by rw [abs_mul, abs_mul]
    have h2 : |v i| * |v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
      nlinarith [sq_abs (v i), sq_abs (v j), sq_nonneg (|v i| - |v j|)]
    have h3 : |pqcEqfi C E θ i j| * (|v i| * |v j|) ≤ (1 / 4 : ℝ) * ((v i ^ 2 + v j ^ 2) / 2) :=
      mul_le_mul (hentry i j) h2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
    linarith
  calc
    v ⬝ᵥ (pqcEqfi C E θ).mulVec v
        = ∑ i : Coord d L, ∑ j : Coord d L, v i * (pqcEqfi C E θ i j * v j) := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ ≤ ∑ i : Coord d L, ∑ j : Coord d L, (1 / 8 : ℝ) * (v i ^ 2 + v j ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm i j
    _ = ((Fintype.card (Coord d L) : ℝ) / 4) * (v ⬝ᵥ v) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Finset.mul_sum]
          have hsq : ∑ i : Coord d L, v i ^ 2 = v ⬝ᵥ v := by
            simp only [dotProduct, sq]
          rw [hsq]
          ring

private lemma regEqfiMetric_inv_dotProduct_ge {d L : ℕ} {χ : Type*} [Fintype χ]
    (C : LayeredPQC d L) (E : PureEnsemble χ (QubitIdx d))
    {β : ℝ} (hc : 1 < Fintype.card (Coord d L)) (hβ : 0 < β) (θ v : Coord d L → ℝ) :
    let c := (Fintype.card (Coord d L) : ℝ)
    (c / (4 * (c - 1)) + 2 * β)⁻¹ * (v ⬝ᵥ v) ≤
      v ⬝ᵥ (regEqfiMetric (pqcEqfi C E) β θ)⁻¹.mulVec v := by
  intro c
  have hc1 : 0 < c - 1 := by
    have h1 : (1 : ℝ) < c := by dsimp only [c]; exact_mod_cast hc
    linarith
  let α : ℝ := c / (4 * (c - 1)) + 2 * β
  have hα : 0 < α := by positivity
  have hpd := regEqfiMetric_posDef hc hβ (pqcEqfi_posSemidef C E) θ
  have hle : regEqfiMetric (pqcEqfi C E) β θ ≤ α • (1 : Matrix (Coord d L) (Coord d L) ℝ) := by
    rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    have hsymm : (α • (1 : Matrix (Coord d L) (Coord d L) ℝ) -
        regEqfiMetric (pqcEqfi C E) β θ).IsHermitian := by
      have h1 : (α • (1 : Matrix (Coord d L) (Coord d L) ℝ)).IsHermitian :=
        Matrix.isHermitian_one.smul (IsSelfAdjoint.all α)
      exact h1.sub hpd.isHermitian
    refine ⟨hsymm, fun x ↦ ?_⟩
    simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [regEqfiMetric_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hbd := pqcEqfi_dotProduct_le C E θ x
    have hmul := mul_le_mul_of_nonneg_left hbd (inv_nonneg.2 hc1.le)
    have hc_eq : (Fintype.card (Coord d L) : ℝ) = c := rfl
    have hc_eq' : (Fintype.card (Fin L × Fin d) : ℝ) = c := rfl
    rw [hc_eq] at hmul
    rw [hc_eq']
    have hcoef : (c - 1)⁻¹ * (c / 4 * (x ⬝ᵥ x)) = c / (4 * (c - 1)) * (x ⬝ᵥ x) := by
      field_simp [hc1.ne']
    rw [hcoef] at hmul
    simp only [α]
    linarith
  have hinv_le := hpd.inv_le_inv hle
  have hquad := (Matrix.le_iff.mp hinv_le).dotProduct_mulVec_nonneg v
  have hinv_id : (α • (1 : Matrix (Coord d L) (Coord d L) ℝ))⁻¹ = α⁻¹ • 1 := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ hα.ne', one_smul]
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hinv_id, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] at hquad
  exact hquad

/-- Concrete `1`-qubit, `3`-layer PQC (`c = 3`) with alternating `Y`/`Z` Pauli axes and identity
fixed gates for Witness 1. -/
def witness1PQC : LayeredPQC 1 3 where
  pauli a _ := if a = 1 then .Z else .Y
  fixedGate _ := 1

/-- Concrete `2`-state mixed ensemble on `1` qubit (`prob = ![2/3, 1/3]`, states `|0⟩`, `|+⟩`). -/
def witness1Ensemble : PureEnsemble (Fin 2) (QubitIdx 1) where
  prob := ![2 / 3, 1 / 3]
  prob_nonneg x := by fin_cases x <;> norm_num
  sum_prob := by simp [Fin.sum_univ_two]; norm_num
  state := ![fun q ↦ if q 0 = 0 then 1 else 0, fun _ ↦ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)]
  state_norm x := by
    fin_cases x
    · have hfin : (Finset.univ : Finset (QubitIdx 1)) = {fun _ ↦ 0, fun _ ↦ 1} := by
        ext q
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have h0 : q 0 = 0 ∨ q 0 = 1 := by rcases q 0 with ⟨v, hv⟩; interval_cases v <;> simp
        rcases h0 with h0 | h0
        · left; funext p; fin_cases p; exact h0
        · right; funext p; fin_cases p; exact h0
      rw [hfin, Finset.sum_pair (by decide)]
      simp
    · simp [inv_pow]

/-- **Witness 1 (`nonvacuity_general_loss_global_assumptions`)**: concrete 1-qubit, 3-layer PQC
`witness1PQC` (`c = 3 > 2`) with 2-state mixed ensemble `witness1Ensemble` and non-constant smooth
loss `L(θ) = (1/2) (θ ⬝ᵥ θ)` (`gradL = id`, global minimizer `0`), jointly satisfying
`3/2 < β`, `0 < Ls₂`, `0 < β`, `0 < μBar`, `4 μBar β / (c² Ls₂) ≤ 1`,
`IsPairwiseSmooth Ls₂ L gradL`, and global `SatisfiesRegQGI (pqcEqfi C E) β μBar 0 L gradL`
with `β = 2`, `Ls₂ = 1`, and `μBar = 8/35`. -/
theorem nonvacuity_general_loss_global_assumptions :
    let C := witness1PQC
    let E := witness1Ensemble
    let β : ℝ := 2
    let Ls₂ : ℝ := 1
    let μBar : ℝ := 8 / 35
    let L : (Coord 1 3 → ℝ) → ℝ := fun θ ↦ (1 / 2 : ℝ) * (θ ⬝ᵥ θ)
    let gradL : (Coord 1 3 → ℝ) → (Coord 1 3 → ℝ) := id
    let c := Fintype.card (Coord 1 3)
    2 < c ∧ (c : ℝ) / (2 * ((c : ℝ) - 2)) < β ∧ 0 < Ls₂ ∧ 0 < β ∧ 0 < μBar ∧
      4 * μBar * β / ((c : ℝ) ^ 2 * Ls₂) ≤ 1 ∧
      (∀ θ, L 0 ≤ L θ) ∧ L (fun _ ↦ 1) ≠ L 0 ∧
      (∀ θ k, HasDerivAt (fun t : ℝ ↦ L (Function.update θ k t)) (gradL θ k) (θ k)) ∧
      IsPairwiseSmooth Ls₂ L gradL ∧
      SatisfiesRegQGI (pqcEqfi C E) β μBar 0 L gradL := by
  intro C E β Ls₂ μBar L gradL c
  have hc : c = 3 := by decide
  refine ⟨by omega, by rw [hc]; norm_num, by norm_num, by norm_num, by norm_num,
    by rw [hc]; norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · intro θ
    dsimp only [L]
    simp only [dotProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  · simp only [L, dotProduct, Pi.zero_apply, mul_zero, Finset.sum_const_zero, mul_one,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    norm_num [hc]
  · intro θ k
    have hfun : (fun t : ℝ ↦ L (Function.update θ k t)) =
        fun t : ℝ ↦ (1 / 2 : ℝ) * (t ^ 2 + ∑ j ∈ Finset.univ.erase k, θ j ^ 2) := by
      funext t
      simp only [L, dotProduct]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), Function.update_self]
      congr 1
      have hsq : t * t = t ^ 2 := by ring
      rw [hsq]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]; ring
    rw [hfun]
    have hd := ((hasDerivAt_pow 2 (θ k)).add_const
      (∑ j ∈ Finset.univ.erase k, θ j ^ 2)).const_mul (1 / 2 : ℝ)
    refine hd.congr_deriv ?_
    simp only [gradL, id_eq]; ring
  · rw [isPairwiseSmooth_iff]
    refine ⟨by norm_num, ?_⟩
    intro i j θ αi αj d
    have hquad : L (θ + d) = L θ + gradL θ ⬝ᵥ d + (1 / 2 : ℝ) * (d ⬝ᵥ d) := by
      simp only [L, gradL, id_eq, dotProduct, Pi.add_apply]
      have hsum : ∑ k : Coord 1 3, (θ k + d k) * (θ k + d k) =
          (∑ k : Coord 1 3, θ k * θ k) + 2 * (∑ k : Coord 1 3, θ k * d k) +
            ∑ k : Coord 1 3, d k * d k := by
        simp_rw [show ∀ k : Coord 1 3, (θ k + d k) * (θ k + d k) =
            θ k * θ k + 2 * (θ k * d k) + d k * d k by intro k; ring,
          Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum]; ring
    rw [hquad]
  · rw [satisfiesRegQGI_iff]
    intro θ
    have hinv := regEqfiMetric_inv_dotProduct_ge C E (by omega : 1 < c)
      (by norm_num : (0 : ℝ) < β) θ (gradL θ)
    dsimp only at hinv
    have hhc : ((Fintype.card (Coord 1 3) : ℝ) /
        (4 * ((Fintype.card (Coord 1 3) : ℝ) - 1)) + 2 * β)⁻¹ = 8 / 35 := by
      norm_num [hc, β]
    rw [hhc] at hinv
    have hL0 : L 0 = 0 := by simp [L]
    rw [hL0, sub_zero]
    simp only [L, gradL, id_eq] at hinv ⊢
    linarith

/-- Concrete `1`-qubit, `3`-layer all-`R_Y` PQC (`c = 3`) with identity fixed gates for
Witness 2. -/
def witness2PQC : LayeredPQC 1 3 where
  pauli _ _ := .Y
  fixedGate _ := 1

/-- Computational-basis `|0⟩` vector on one qubit (`QubitIdx 1`). -/
def ket0OneQubit : QubitIdx 1 → ℂ := fun q ↦ if q 0 = 0 then 1 else 0

/-- Computational-basis `|1⟩` vector on one qubit (`QubitIdx 1`). -/
def ket1OneQubit : QubitIdx 1 → ℂ := fun q ↦ if q 0 = 1 then 1 else 0

private lemma qubitIdx1_cases (q : QubitIdx 1) :
    q = (fun _ ↦ 0) ∨ q = (fun _ ↦ 1) := by
  have h0 : q 0 = 0 ∨ q 0 = 1 := by rcases q 0 with ⟨v, hv⟩; interval_cases v <;> simp
  rcases h0 with h0 | h0
  · left; funext p; fin_cases p; exact h0
  · right; funext p; fin_cases p; exact h0

private lemma sum_qubitIdx1 {α : Type*} [AddCommMonoid α] (f : QubitIdx 1 → α) :
    ∑ q : QubitIdx 1, f q = f (fun _ ↦ 0) + f (fun _ ↦ 1) := by
  have huniv : (Finset.univ : Finset (QubitIdx 1)) = {fun _ ↦ 0, fun _ ↦ 1} := by
    ext q; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact qubitIdx1_cases q
  rw [huniv, Finset.sum_pair (by decide)]

private lemma ket0OneQubit_norm : ∑ q : QubitIdx 1, ‖ket0OneQubit q‖ ^ 2 = 1 := by
  rw [sum_qubitIdx1]; simp [ket0OneQubit]

private lemma ket1OneQubit_norm : ∑ q : QubitIdx 1, ‖ket1OneQubit q‖ ^ 2 = 1 := by
  rw [sum_qubitIdx1]; simp [ket1OneQubit]

/-- Computational-basis binary POVM `{|0⟩⟨0|, |1⟩⟨1|}` on one qubit (`false ↦ |0⟩⟨0|`,
`true ↦ |1⟩⟨1|`). -/
def witness2POVM : QuantumInformation.QuantumObservable (QubitIdx 1) Bool :=
  QuantumInformation.QuantumObservable.mk
    (fun b ↦ CStarMatrix.ofMatrix (pureDensity (if b then ket1OneQubit else ket0OneQubit)))
    (fun b ↦ CStarMatrix.nonneg_iff_posSemidef.mpr (pureDensity_posSemidef _))
    (by
      rw [Fintype.sum_bool]
      ext q₁ q₂
      have hsum : (CStarMatrix.ofMatrix (pureDensity ket1OneQubit) +
          CStarMatrix.ofMatrix (pureDensity ket0OneQubit)) q₁ q₂ =
          (pureDensity ket1OneQubit + pureDensity ket0OneQubit) q₁ q₂ := rfl
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [hsum]
      rcases qubitIdx1_cases q₁ with rfl | rfl <;> rcases qubitIdx1_cases q₂ with rfl | rfl <;>
        simp [ket0OneQubit, ket1OneQubit,
          show (fun _ : Fin 1 ↦ (0 : Fin 2)) ≠ (fun _ : Fin 1 ↦ (1 : Fin 2)) by decide,
          show (fun _ : Fin 1 ↦ (1 : Fin 2)) ≠ (fun _ : Fin 1 ↦ (0 : Fin 2)) by decide])

/-- Mixed `2`-state computational-basis ensemble (`2/3 |0⟩⟨0| + 1/3 |1⟩⟨1|`) for Witness 2. -/
def witness2Ensemble : PureEnsemble (Fin 2) (QubitIdx 1) where
  prob := ![2 / 3, 1 / 3]
  prob_nonneg x := by fin_cases x <;> norm_num
  sum_prob := by simp [Fin.sum_univ_two]; norm_num
  state := ![ket0OneQubit, ket1OneQubit]
  state_norm x := by fin_cases x <;> [exact ket0OneQubit_norm; exact ket1OneQubit_norm]

/-- Joint data distribution `Q((0, false)) = 2/3`, `Q((1, true)) = 1/3` matching
`witness2Ensemble`. -/
def witness2Q : Fin 2 × Bool → ℝ
  | (0, false) => 2 / 3
  | (1, true) => 1 / 3
  | _ => 0

@[simp]
lemma witness2PQC_pauli (a : Fin 3) (p : Fin 1) : witness2PQC.pauli a p = .Y := by
  unfold witness2PQC; rfl

@[simp]
lemma witness2PQC_fixedGate (a : Fin 3) :
    (witness2PQC.fixedGate a : Matrix (QubitIdx 1) (QubitIdx 1) ℂ) = 1 := by
  unfold witness2PQC; rfl

@[simp]
lemma witness2Ensemble_prob_zero : witness2Ensemble.prob 0 = 2 / 3 := by
  unfold witness2Ensemble; rfl

@[simp]
lemma witness2Ensemble_prob_one : witness2Ensemble.prob 1 = 1 / 3 := by
  unfold witness2Ensemble; rfl

@[simp]
lemma witness2Ensemble_state_zero : witness2Ensemble.state 0 = ket0OneQubit := by
  unfold witness2Ensemble; rfl

@[simp]
lemma witness2Ensemble_state_one : witness2Ensemble.state 1 = ket1OneQubit := by
  unfold witness2Ensemble; rfl

@[simp]
lemma witness2POVM_true :
    CStarMatrix.ofMatrix.symm (witness2POVM true) = pureDensity ket1OneQubit := by
  unfold witness2POVM; rfl

@[simp]
lemma witness2POVM_false :
    CStarMatrix.ofMatrix.symm (witness2POVM false) = pureDensity ket0OneQubit := by
  unfold witness2POVM; rfl

@[simp]
lemma witness2Q_zero_false : witness2Q (0, false) = 2 / 3 := by
  unfold witness2Q; rfl

@[simp]
lemma witness2Q_one_true : witness2Q (1, true) = 1 / 3 := by
  unfold witness2Q; rfl

lemma ket0OneQubit_apply (q : QubitIdx 1) :
    ket0OneQubit q = if q 0 = 0 then 1 else 0 := by
  unfold ket0OneQubit; rfl

lemma ket1OneQubit_apply (q : QubitIdx 1) :
    ket1OneQubit q = if q 0 = 1 then 1 else 0 := by
  unfold ket1OneQubit; rfl

private lemma singleQubitRot_Y_mul (α β : ℝ) :
    singleQubitRot (pauliMat .Y) β * singleQubitRot (pauliMat .Y) α =
      singleQubitRot (pauliMat .Y) (α + β) := by
  have hY : pauliMat .Y = !![(0 : ℂ), -Complex.I; Complex.I, 0] := by
    rw [pauliMat_Y_eq, TauCeti.pauli_apply]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hcos : Real.cos ((α + β) / 2) =
      Real.cos (β / 2) * Real.cos (α / 2) - Real.sin (β / 2) * Real.sin (α / 2) := by
    rw [show (α + β) / 2 = β / 2 + α / 2 by ring, Real.cos_add]
  have hsin : Real.sin ((α + β) / 2) =
      Real.sin (β / 2) * Real.cos (α / 2) + Real.cos (β / 2) * Real.sin (α / 2) := by
    rw [show (α + β) / 2 = β / 2 + α / 2 by ring, Real.sin_add]
  have hI4 : (Complex.I : ℂ) ^ 4 = 1 := by
    rw [show (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [singleQubitRot_eq, hY, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      sub_zero, zero_sub, hcos, hsin, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
  · ring_nf; rw [hI4]; ring
  · ring
  · ring
  · ring_nf; rw [hI4]; ring

private lemma witness2PQC_unitary_eq (θ : Coord 1 3 → ℝ) :
    witness2PQC.unitary θ =
      tensorQubitOps (fun _ ↦
        singleQubitRot (pauliMat .Y) (θ (0, 0) + θ (1, 0) + θ (2, 0))) := by
  have hparam : ∀ a : Fin 3, witness2PQC.paramLayer a θ =
      tensorQubitOps (fun _ ↦ singleQubitRot (pauliMat .Y) (θ (a, 0))) := fun a ↦ by
    rw [paramLayer_eq]
    congr 1; funext p; fin_cases p; rfl
  have hlayer : ∀ a : Fin 3, witness2PQC.layerUnitary a θ =
      tensorQubitOps (fun _ ↦ singleQubitRot (pauliMat .Y) (θ (a, 0))) := fun a ↦ by
    rw [layerUnitary_eq, hparam a]
    change (1 : Matrix (QubitIdx 1) (QubitIdx 1) ℂ) * _ = _
    rw [one_mul]
  rw [unitary_eq,
    witness2PQC.layerProd_succ θ (by omega : 0 ≤ 2) (by omega : 2 < 3),
    witness2PQC.layerProd_succ θ (by omega : 0 ≤ 1) (by omega : 1 < 3),
    witness2PQC.layerProd_succ θ (by omega : 0 ≤ 0) (by omega : 0 < 3),
    witness2PQC.layerProd_of_le θ (le_refl 0), mul_one,
    hlayer ⟨2, by omega⟩, hlayer ⟨1, by omega⟩, hlayer ⟨0, by omega⟩,
    tensorQubitOps_mul, tensorQubitOps_mul]
  congr 1
  funext _
  rw [singleQubitRot_Y_mul, singleQubitRot_Y_mul]
  rfl

private lemma witness2_expectedLoss_eq (θ : Coord 1 3 → ℝ) :
    expectedLoss witness2Q witness2Ensemble.state witness2POVM zeroOneLoss
        (witness2PQC.unitary θ) =
      (1 - Real.cos (θ (0, 0) + θ (1, 0) + θ (2, 0))) / 2 := by
  set s := θ (0, 0) + θ (1, 0) + θ (2, 0)
  have hY : pauliMat .Y = !![(0 : ℂ), -Complex.I; Complex.I, 0] := by
    rw [pauliMat_Y_eq, TauCeti.pauli_apply]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hrot00 : singleQubitRot (pauliMat .Y) s 0 0 = (Real.cos (s / 2) : ℂ) := by
    simp [singleQubitRot_eq, hY]
  have hrot01 : singleQubitRot (pauliMat .Y) s 0 1 = -(Real.sin (s / 2) : ℂ) := by
    simp only [singleQubitRot_eq, hY, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceEq,
      ↓reduceIte, mul_zero, zero_sub, mul_neg]
    ring_nf; simp only [Complex.I_sq]; ring
  have hrot10 : singleQubitRot (pauliMat .Y) s 1 0 = (Real.sin (s / 2) : ℂ) := by
    simp only [singleQubitRot_eq, hY, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.reduceEq,
      ↓reduceIte, mul_zero, zero_sub]
    ring_nf; simp only [Complex.I_sq]; ring
  have hrot11 : singleQubitRot (pauliMat .Y) s 1 1 = (Real.cos (s / 2) : ℂ) := by
    simp [singleQubitRot_eq, hY]
  have hborn0 : bornProb witness2POVM (witness2PQC.unitary θ) ket0OneQubit true =
      Real.sin (s / 2) ^ 2 := by
    rw [bornProb_eq_trace_re, mul_pureDensity_mul_conjTranspose, witness2PQC_unitary_eq]
    have hket1 : CStarMatrix.ofMatrix.symm (witness2POVM true) = pureDensity ket1OneQubit := rfl
    rw [hket1, trace_mul_pureDensity]
    have hmul : (tensorQubitOps (fun _ ↦ singleQubitRot (pauliMat .Y) s)).mulVec ket0OneQubit =
        fun q ↦ if q 0 = 0 then (Real.cos (s / 2) : ℂ) else (Real.sin (s / 2) : ℂ) := by
      ext q
      rw [Matrix.mulVec, dotProduct, sum_qubitIdx1]
      rcases qubitIdx1_cases q with rfl | rfl <;>
        simp [ket0OneQubit, tensorQubitOps_apply, hrot00, hrot10]
    rw [hmul]
    have hquad : star (fun q : QubitIdx 1 ↦ if q 0 = 0 then (Real.cos (s / 2) : ℂ) else
          (Real.sin (s / 2) : ℂ)) ⬝ᵥ
        (pureDensity ket1OneQubit).mulVec
          (fun q ↦ if q 0 = 0 then (Real.cos (s / 2) : ℂ) else (Real.sin (s / 2) : ℂ)) =
        ((Real.sin (s / 2) ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, pureDensity_apply, sum_qubitIdx1, ket1OneQubit,
        Pi.star_apply, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, zero_add, one_mul,
        Complex.star_def, map_zero, map_one, Complex.conj_ofReal]
      rw [Complex.ofReal_pow]; ring
    rw [hquad, Complex.ofReal_re]
  have hborn1 : bornProb witness2POVM (witness2PQC.unitary θ) ket1OneQubit false =
      Real.sin (s / 2) ^ 2 := by
    rw [bornProb_eq_trace_re, mul_pureDensity_mul_conjTranspose, witness2PQC_unitary_eq]
    have hket0 : CStarMatrix.ofMatrix.symm (witness2POVM false) = pureDensity ket0OneQubit := rfl
    rw [hket0, trace_mul_pureDensity]
    have hmul : (tensorQubitOps (fun _ ↦ singleQubitRot (pauliMat .Y) s)).mulVec ket1OneQubit =
        fun q ↦ if q 0 = 0 then -(Real.sin (s / 2) : ℂ) else (Real.cos (s / 2) : ℂ) := by
      ext q
      rw [Matrix.mulVec, dotProduct, sum_qubitIdx1]
      rcases qubitIdx1_cases q with rfl | rfl <;>
        simp [ket1OneQubit, tensorQubitOps_apply, hrot01, hrot11]
    rw [hmul]
    have hquad : star (fun q : QubitIdx 1 ↦ if q 0 = 0 then -(Real.sin (s / 2) : ℂ) else
          (Real.cos (s / 2) : ℂ)) ⬝ᵥ
        (pureDensity ket0OneQubit).mulVec
          (fun q ↦ if q 0 = 0 then -(Real.sin (s / 2) : ℂ) else (Real.cos (s / 2) : ℂ)) =
        ((Real.sin (s / 2) ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, pureDensity_apply, sum_qubitIdx1, ket0OneQubit,
        Pi.star_apply, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, one_mul,
        Complex.star_def, map_zero, map_one, map_neg, Complex.conj_ofReal]
      rw [Complex.ofReal_pow]; ring
    rw [hquad, Complex.ofReal_re]
  have hloss0 : perSampleLoss witness2POVM zeroOneLoss (witness2PQC.unitary θ) ket0OneQubit false =
      Real.sin (s / 2) ^ 2 := by
    rw [perSampleLoss_eq, Fintype.sum_bool]
    simp [zeroOneLoss_eq, hborn0]
  have hloss1 : perSampleLoss witness2POVM zeroOneLoss (witness2PQC.unitary θ) ket1OneQubit true =
      Real.sin (s / 2) ^ 2 := by
    rw [perSampleLoss_eq, Fintype.sum_bool]
    simp [zeroOneLoss_eq, hborn1]
  have hsin_sq : Real.sin (s / 2) ^ 2 = (1 - Real.cos s) / 2 := by
    have h2 := Real.cos_two_mul' (s / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h2
    linarith [Real.cos_sq_add_sin_sq (s / 2)]
  rw [expectedLoss_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fintype.sum_bool, witness2Q, witness2Ensemble, Matrix.cons_val_zero,
    Matrix.cons_val_one, zero_mul, add_zero, zero_add, hloss0, hloss1, hsin_sq]
  ring

private lemma half_sub_cos_smooth_bound (s δ : ℝ) :
    (1 - Real.cos (s + δ)) / 2 - (1 - Real.cos s) / 2 - (1 / 2 : ℝ) * Real.sin s * δ ≤
      (1 / 4 : ℝ) * δ ^ 2 := by
  let h : ℝ → ℝ := fun t ↦ (1 - Real.cos (s + t)) / 2 -
      ((1 - Real.cos s) / 2 + (1 / 2 : ℝ) * Real.sin s * t)
  let φ : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * t ^ 2 - h t
  have hderiv : ∀ t : ℝ, HasDerivAt φ
      ((1 / 2 : ℝ) * t - (1 / 2 : ℝ) * (Real.sin (s + t) - Real.sin s)) t := by
    intro t
    have hadd : HasDerivAt (fun r ↦ s + r) 1 t := (hasDerivAt_id t).const_add s
    have hcos : HasDerivAt (fun r ↦ Real.cos (s + r)) (-Real.sin (s + t)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (s + t)).comp t hadd
    have h1 : HasDerivAt (fun r ↦ (1 - Real.cos (s + r)) / 2)
        ((1 / 2 : ℝ) * Real.sin (s + t)) t := by
      refine (((hasDerivAt_const t (1 : ℝ)).sub hcos).div_const 2).congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun r ↦ (1 - Real.cos s) / 2 + (1 / 2 : ℝ) * Real.sin s * r)
        ((1 / 2 : ℝ) * Real.sin s) t := by
      refine ((hasDerivAt_const t ((1 - Real.cos s) / 2)).add
        ((hasDerivAt_id t).const_mul ((1 / 2 : ℝ) * Real.sin s))).congr_deriv ?_
      ring
    have hh : HasDerivAt h ((1 / 2 : ℝ) * (Real.sin (s + t) - Real.sin s)) t := by
      refine (h1.sub h2).congr_deriv ?_
      ring
    refine (((hasDerivAt_pow 2 t).const_mul (1 / 4 : ℝ)).sub hh).congr_deriv ?_
    ring
  have hsin_lip : ∀ t : ℝ, |Real.sin (s + t) - Real.sin s| ≤ |t| := by
    intro t
    have hdiff := Real.abs_sin_sub_sin_le (s + t) s
    rwa [add_sub_cancel_left] at hdiff
  have hφ0 : φ 0 = 0 := by simp [φ, h]
  have hnonneg : 0 ≤ φ δ := by
    rcases le_total 0 δ with hδ | hδ
    · have hmono : MonotoneOn φ (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
        · exact (continuous_iff_continuousAt.2 fun t ↦ (hderiv t).continuousAt).continuousOn
        · exact fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [(hderiv t).deriv]
          have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
          have h1 : Real.sin (s + t) - Real.sin s ≤ t := by
            have := (abs_le.1 (hsin_lip t)).2
            rwa [abs_of_nonneg ht0] at this
          linarith
      simpa [hφ0] using hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) (Set.mem_Ici.2 hδ) hδ
    · have hanti : AntitoneOn φ (Set.Iic 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic 0) ?_ ?_ ?_
        · exact (continuous_iff_continuousAt.2 fun t ↦ (hderiv t).continuousAt).continuousOn
        · exact fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [(hderiv t).deriv]
          have ht0 : t ≤ 0 := le_of_lt (by simpa using ht)
          have h1 : t ≤ Real.sin (s + t) - Real.sin s := by
            linarith [(abs_le.1 (hsin_lip t)).1, abs_of_nonpos ht0]
          linarith
      simpa [hφ0] using hanti (Set.mem_Iic.2 hδ) (by simp : (0 : ℝ) ∈ Set.Iic 0) hδ
  simp only [φ, h] at hnonneg
  linarith

/-- **Witness 2 (`nonvacuity_pqc_basin_assumptions`)**: non-constant PQC classification loss on a
static basin around the global minimum: for the 1-qubit, 3-layer all-`R_Y` PQC `witness2PQC` and
mixed ensemble `witness2Ensemble` with computational-basis POVM `witness2POVM`, joint distribution
`witness2Q`, and `0-1` loss, on `Ω = {θ | |θ (0,0) + θ (1,0) + θ (2,0)| ≤ π/2}`,
`L(θ) = sin²((θ₀+θ₁+θ₂)/2)` is strictly non-constant (`L 0 = 0 < 1/2 = L (fun _ ↦ π/6)`),
globally minimized at `0`, satisfies `IsPairwiseSmoothOn Ω 1 L gradL`, and satisfies
`SatisfiesRegQGIOn Ω (pqcEqfi C E) 2 (6/35) 0 L gradL` (`β = 2 > 3/2`, `μBar = 6/35`).
Note: this static basin witness does not satisfy constant-step trajectory invariance (`hΩ` of
`twoQnscd_convergence_on`); single-shot gradient noise escapes `Ω` at `t = 1`
(`witness2_badStep_escapes_t1`, `README.md#formalization-notes` §5). -/
theorem nonvacuity_pqc_basin_assumptions :
    let C := witness2PQC
    let E := witness2Ensemble
    let Λ := witness2POVM
    let Q := witness2Q
    let β : ℝ := 2
    let Ls₂ : ℝ := 1
    let μBar : ℝ := 6 / 35
    let Ω : Set (Coord 1 3 → ℝ) := {θ | |θ (0, 0) + θ (1, 0) + θ (2, 0)| ≤ Real.pi / 2}
    let L : (Coord 1 3 → ℝ) → ℝ := fun θ ↦ expectedLoss Q E.state Λ zeroOneLoss (C.unitary θ)
    let gradL : (Coord 1 3 → ℝ) → (Coord 1 3 → ℝ) :=
      fun θ k ↦ deriv (fun t : ℝ ↦ L (Function.update θ k t)) (θ k)
    let c := Fintype.card (Coord 1 3)
    2 < c ∧ (c : ℝ) / (2 * ((c : ℝ) - 2)) < β ∧ 0 < Ls₂ ∧ 0 < β ∧ 0 < μBar ∧
      (∀ xy, 0 ≤ Q xy) ∧ (∑ xy, Q xy = 1) ∧
      (0 : Coord 1 3 → ℝ) ∈ Ω ∧ (fun _ : Coord 1 3 ↦ Real.pi / 6) ∈ Ω ∧
      (∀ θ, L 0 ≤ L θ) ∧ L (fun _ ↦ Real.pi / 6) ≠ L 0 ∧
      (∀ θ k, HasDerivAt (fun t : ℝ ↦ L (Function.update θ k t)) (gradL θ k) (θ k)) ∧
      IsPairwiseSmoothOn Ω Ls₂ L gradL ∧
      SatisfiesRegQGIOn Ω (pqcEqfi C E) β μBar 0 L gradL := by
  intro C E Λ Q β Ls₂ μBar Ω L gradL c
  have hc : c = 3 := by decide
  let s : (Coord 1 3 → ℝ) → ℝ := fun θ ↦ θ (0, 0) + θ (1, 0) + θ (2, 0)
  have hL_eq : ∀ θ, L θ = (1 - Real.cos (s θ)) / 2 := witness2_expectedLoss_eq
  have hL0 : L 0 = 0 := by rw [hL_eq]; simp [s]
  have hderiv_eq : ∀ θ k,
      HasDerivAt (fun t : ℝ ↦ L (Function.update θ k t)) ((1 / 2 : ℝ) * Real.sin (s θ)) (θ k) := by
    intro θ k
    have hs_upd : ∀ t : ℝ, s (Function.update θ k t) = (s θ - θ k) + t := by
      intro t
      have hk : k = (0, 0) ∨ k = (1, 0) ∨ k = (2, 0) := by
        rcases k with ⟨a, p⟩; fin_cases p; fin_cases a <;> simp
      rcases hk with rfl | rfl | rfl <;> simp [s] <;> ring
    have hfun : (fun t : ℝ ↦ L (Function.update θ k t)) =
        fun t : ℝ ↦ (1 - Real.cos ((s θ - θ k) + t)) / 2 := funext fun t ↦ by
      rw [hL_eq, hs_upd t]
    have hadd : HasDerivAt (fun t : ℝ ↦ (s θ - θ k) + t) 1 (θ k) :=
      (hasDerivAt_id (θ k)).const_add _
    have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos ((s θ - θ k) + t))
        (-Real.sin ((s θ - θ k) + θ k)) (θ k) := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos _).comp (θ k) hadd
    rw [hfun]
    refine (((hasDerivAt_const (θ k) (1 : ℝ)).sub hcos).div_const 2).congr_deriv ?_
    have heq : s θ - θ k + θ k = s θ := by ring
    rw [heq]; ring
  have hgrad_eq : ∀ θ k, gradL θ k = (1 / 2 : ℝ) * Real.sin (s θ) :=
    fun θ k ↦ (hderiv_eq θ k).deriv
  refine ⟨by omega, by rw [hc]; norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩
    fin_cases a <;> cases b <;> norm_num [Q, witness2Q]
  · simp only [Q, Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool, witness2Q]
    norm_num
  · simp only [Ω, Set.mem_ofPred_eq, Pi.zero_apply, add_zero, abs_zero]
    positivity
  · simp only [Ω, Set.mem_ofPred_eq]
    rw [show Real.pi / 6 + Real.pi / 6 + Real.pi / 6 = Real.pi / 2 by ring,
      abs_of_nonneg (half_pos Real.pi_pos).le]
  · intro θ
    rw [hL0, hL_eq]
    linarith [Real.cos_le_one (s θ)]
  · rw [hL0, hL_eq]
    simp only [s, show Real.pi / 6 + Real.pi / 6 + Real.pi / 6 = Real.pi / 2 by ring,
      Real.cos_pi_div_two]
    norm_num
  · intro θ k
    rw [hgrad_eq θ k]
    exact hderiv_eq θ k
  · rw [isPairwiseSmoothOn_iff]
    refine ⟨by norm_num, ?_⟩
    intro i j θ _ αi αj d
    have hs_add : s (θ + d) = s θ + s d := by simp only [s, Pi.add_apply]; ring
    have hs_dot : gradL θ ⬝ᵥ d = (1 / 2 : ℝ) * Real.sin (s θ) * s d := by
      simp only [dotProduct, hgrad_eq]
      have hsum : ∑ k : Coord 1 3, (1 / 2 : ℝ) * Real.sin (s θ) * d k =
          (1 / 2 : ℝ) * Real.sin (s θ) * ∑ k : Coord 1 3, d k := by rw [Finset.mul_sum]
      have hsum_d : ∑ k : Coord 1 3, d k = s d := by
        have huniv : (Finset.univ : Finset (Coord 1 3)) = {(0, 0), (1, 0), (2, 0)} := by
          ext ⟨a, p⟩; fin_cases p; fin_cases a <;> simp
        rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
        simp only [s]
        ring
      rw [hsum, hsum_d]
    have hsd_sq : s d ^ 2 ≤ 2 * (d ⬝ᵥ d) := by
      by_cases hij : i = j
      · subst hij
        have hdd : d ⬝ᵥ d = (αi + αj) ^ 2 := by
          have hd_eq : d = (αi + αj) • Pi.single i (1 : ℝ) := by
            simp only [d, ← add_smul]
          rw [hd_eq, dotProduct_smul, smul_dotProduct, dotProduct_single, mul_one,
            Pi.single_eq_same, smul_eq_mul, smul_eq_mul]
          ring
        have hsd : s d = αi + αj := by
          have hd_eq : d = (αi + αj) • Pi.single i (1 : ℝ) := by
            simp only [d, ← add_smul]
          rw [hd_eq]
          rcases i with ⟨a, p⟩; fin_cases p; fin_cases a <;> simp [s]
        rw [hsd, hdd]; nlinarith [sq_nonneg (αi + αj)]
      · have hdd : d ⬝ᵥ d = αi ^ 2 + αj ^ 2 := by
          simp only [d, dotProduct_add, dotProduct_smul, dotProduct_single, smul_eq_mul, mul_one,
            Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij,
            Pi.single_eq_of_ne (Ne.symm hij)]
          ring
        have hsd : s d = αi + αj := by
          rcases i with ⟨a₁, p₁⟩; rcases j with ⟨a₂, p₂⟩
          fin_cases p₁; fin_cases p₂; fin_cases a₁ <;> fin_cases a₂ <;>
            simp [d, s] at hij ⊢ <;> ring
        rw [hsd, hdd]; nlinarith [sq_nonneg (αi - αj)]
    rw [hL_eq, hL_eq, hs_add, hs_dot]
    linarith [half_sub_cos_smooth_bound (s θ) (s d), hsd_sq]
  · rw [satisfiesRegQGIOn_iff]
    intro θ hθ
    have hinv := regEqfiMetric_inv_dotProduct_ge C E (by omega : 1 < c)
      (by norm_num : (0 : ℝ) < β) θ (gradL θ)
    dsimp only at hinv
    have hhc : ((Fintype.card (Coord 1 3) : ℝ) /
        (4 * ((Fintype.card (Coord 1 3) : ℝ) - 1)) + 2 * β)⁻¹ = 8 / 35 := by
      norm_num [hc, β]
    rw [hhc] at hinv
    have hcard : Fintype.card (Coord 1 3) = 3 := hc
    have hgrad_norm : gradL θ ⬝ᵥ gradL θ = (3 / 4 : ℝ) * Real.sin (s θ) ^ 2 := by
      simp only [dotProduct, hgrad_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
      ring
    have hhalf_cos : 1 / 2 ≤ Real.cos (s θ / 2) ^ 2 := by
      have hs_abs : |s θ / 2| ≤ Real.pi / 4 := by
        have hmem : |s θ| ≤ Real.pi / 2 := hθ
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos (s θ / 2) := by
        rw [← Real.cos_abs (s θ / 2)]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg _, hs_abs.trans (by linarith [Real.pi_pos])⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hs_abs
      have hsq : Real.cos (Real.pi / 4) ^ 2 ≤ Real.cos (s θ / 2) ^ 2 :=
        pow_le_pow_left₀ (by rw [Real.cos_pi_div_four]; positivity) hcos_ge 2
      rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
      linarith
    have hsin_double : Real.sin (s θ) = 2 * Real.sin (s θ / 2) * Real.cos (s θ / 2) := by
      have h2 := Real.sin_two_mul (s θ / 2)
      rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h2
    have hsin_sq : Real.sin (s θ / 2) ^ 2 = (1 - Real.cos (s θ)) / 2 := by
      have h2 := Real.cos_two_mul' (s θ / 2)
      rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h2
      linarith [Real.cos_sq_add_sin_sq (s θ / 2)]
    have hpl : (3 / 2 : ℝ) * (L θ - L 0) ≤ gradL θ ⬝ᵥ gradL θ := by
      rw [hL0, sub_zero, hL_eq, hgrad_norm, hsin_double]
      rw [show (3 / 4 : ℝ) * (2 * Real.sin (s θ / 2) * Real.cos (s θ / 2)) ^ 2 =
          3 * Real.cos (s θ / 2) ^ 2 * Real.sin (s θ / 2) ^ 2 by ring, hsin_sq]
      nlinarith [sq_nonneg (Real.sin (s θ / 2)), show (0 : ℝ) ≤ (1 - Real.cos (s θ)) / 2 by
        linarith [Real.cos_le_one (s θ)]]
    linarith

private lemma qubitIdx_two_cases (x : QubitIdx 2) :
    x = ![0, 0] ∨ x = ![0, 1] ∨ x = ![1, 0] ∨ x = ![1, 1] := by
  have h0 : x 0 = 0 ∨ x 0 = 1 := by rcases x 0 with ⟨v, hv⟩; interval_cases v <;> simp
  have h1 : x 1 = 0 ∨ x 1 = 1 := by rcases x 1 with ⟨v, hv⟩; interval_cases v <;> simp
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · left; ext q; fin_cases q <;> simp [h0, h1]
  · right; left; ext q; fin_cases q <;> simp [h0, h1]
  · right; right; left; ext q; fin_cases q <;> simp [h0, h1]
  · right; right; right; ext q; fin_cases q <;> simp [h0, h1]

private lemma sum_qubitIdx_two {α : Type*} [AddCommMonoid α] (f : QubitIdx 2 → α) :
    ∑ x : QubitIdx 2, f x = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  have heq : (Finset.univ : Finset (QubitIdx 2)) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact qubitIdx_two_cases x
  rw [heq]; simp [Finset.sum_insert, add_assoc]

private lemma erratum1_paramLayer_zero (a : Fin 2) :
    erratum1PQC.paramLayer a (0 : Coord 2 2 → ℝ) = 1 := by
  have hrot : singleQubitRot (pauliMat .Z) 0 = 1 := by simp [singleQubitRot_eq]
  have hfun : (fun p : Fin 2 ↦
      singleQubitRot (pauliMat (erratum1PQC.pauli a p)) ((0 : Coord 2 2 → ℝ) (a, p))) =
      fun _ ↦ 1 := by
    funext p
    have hp : erratum1PQC.pauli a p = .Z := rfl
    rw [hp, Pi.zero_apply, hrot]
  rw [paramLayer_eq, hfun, tensorQubitOps_one]

private lemma cnotPerm_vals :
    cnotPerm ![0, 0] = ![0, 0] ∧ cnotPerm ![0, 1] = ![0, 1] ∧
      cnotPerm ![1, 0] = ![1, 1] ∧ cnotPerm ![1, 1] = ![1, 0] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext q <;> fin_cases q <;> decide

private lemma cnotMatrix_apply (x y : QubitIdx 2) :
    cnotMatrix x y = if x = cnotPerm y then 1 else 0 := rfl

private lemma erratum1_density_eq (x y : QubitIdx 2) :
    erratum1Ensemble.density x y =
      if x = ![0, 0] ∧ y = ![0, 0] then (1 / 2 : ℂ)
      else if (x = ![0, 1] ∨ x = ![1, 1]) ∧ (y = ![0, 1] ∨ y = ![1, 1]) then (1 / 4 : ℂ)
      else 0 := by
  have hp0 : erratum1Ensemble.prob 0 = 1 / 2 := rfl
  have hp1 : erratum1Ensemble.prob 1 = 1 / 2 := rfl
  have hs0 : erratum1Ensemble.state 0 = fun z : QubitIdx 2 ↦ if z = ![0, 0] then (1 : ℂ) else 0 :=
    rfl
  have hs1 : erratum1Ensemble.state 1 =
      fun z : QubitIdx 2 ↦ if z 1 = 1 then (Real.sqrt 2 : ℂ)⁻¹ else 0 := rfl
  have hinv_sq : (Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hqeq : ∀ u v : QubitIdx 2, (u = v) ↔ (u 0 = v 0 ∧ u 1 = v 1) := fun u v ↦
    ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩,
      fun ⟨h0, h1⟩ ↦ by funext i; fin_cases i <;> assumption⟩
  rw [PureEnsemble.density_def]
  simp only [Matrix.sum_apply, Matrix.smul_apply, pureDensity_apply, Fin.sum_univ_two, smul_eq_mul,
    hp0, hp1, hs0, hs1]
  rcases qubitIdx_two_cases x with rfl | rfl | rfl | rfl <;>
    rcases qubitIdx_two_cases y with rfl | rfl | rfl | rfl <;>
    simp [hqeq, hinv_sq] <;>
    norm_num

/-- **Witness 3 (`nonvacuity_pqc_eqfi_nontrivial`)**: on the genuine 2-qubit, 2-layer entangled
circuit `erratum1PQC` (`c = 4 > 2`) and mixed ensemble `erratum1Ensemble`, `pqcEqfi` is positive
semidefinite and nonzero with nonzero diagonal (`3/16`) and nonzero off-diagonal entries across the
CNOT entangler (`pqcEqfi ... 0 (0, 0) (1, 1) = -1/16 ≠ 0` and
`pqcEqfi ... 0 (0, 0) (0, 1) = 1/8 ≠ 0`). -/
theorem nonvacuity_pqc_eqfi_nontrivial :
    let c := Fintype.card (Coord 2 2)
    let F0 := pqcEqfi erratum1PQC erratum1Ensemble 0
    2 < c ∧ F0.PosSemidef ∧ F0 ≠ 0 ∧
      F0 (0, 0) (0, 0) = 3 / 16 ∧
      F0 (0, 0) (0, 1) = 1 / 8 ∧
      F0 (0, 0) (1, 1) = -1 / 16 := by
  intro c F0
  have hZ : ∀ a b : Fin 2, pauliMat .Z a b = if a = b then (if a = 0 then 1 else -1) else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [pauliMat_Z_eq, TauCeti.pauli_apply]
  have hqeq : ∀ u v : QubitIdx 2, (u = v) ↔ (u 0 = v 0 ∧ u 1 = v 1) := fun u v ↦
    ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩,
      fun ⟨h0, h1⟩ ↦ by funext i; fin_cases i <;> assumption⟩
  have hpZ : ∀ a p, erratum1PQC.pauli a p = .Z := fun _ _ ↦ rfl
  have hsig00 : erratum1PQC.sigmaOp 0 0 =
      Matrix.diagonal (fun x : QubitIdx 2 ↦ if x 0 = 0 then (1 : ℂ) else -1) := by
    ext x y
    rw [sigmaOp_eq, hpZ, liftQubitOp_eq]
    simp only [tensorQubitOps_apply, Fin.prod_univ_two, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), hZ, Matrix.diagonal_apply]
    rcases qubitIdx_two_cases x with rfl | rfl | rfl | rfl <;>
      rcases qubitIdx_two_cases y with rfl | rfl | rfl | rfl <;>
      simp [Matrix.one_apply, hqeq]
  have hsig01 : erratum1PQC.sigmaOp 0 1 =
      Matrix.diagonal (fun x : QubitIdx 2 ↦ if x 1 = 0 then (1 : ℂ) else -1) := by
    ext x y
    rw [sigmaOp_eq, hpZ, liftQubitOp_eq]
    simp only [tensorQubitOps_apply, Fin.prod_univ_two, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), hZ, Matrix.diagonal_apply]
    rcases qubitIdx_two_cases x with rfl | rfl | rfl | rfl <;>
      rcases qubitIdx_two_cases y with rfl | rfl | rfl | rfl <;>
      simp [Matrix.one_apply, hqeq]
  have hsig11 : erratum1PQC.sigmaOp 1 1 =
      Matrix.diagonal (fun x : QubitIdx 2 ↦ if x 1 = 0 then (1 : ℂ) else -1) := by
    ext x y
    rw [sigmaOp_eq, hpZ, liftQubitOp_eq]
    simp only [tensorQubitOps_apply, Fin.prod_univ_two, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1), hZ, Matrix.diagonal_apply]
    rcases qubitIdx_two_cases x with rfl | rfl | rfl | rfl <;>
      rcases qubitIdx_two_cases y with rfl | rfl | rfl | rfl <;>
      simp [Matrix.one_apply, hqeq]
  have hW0 : erratum1PQC.layerProd 0 0 0 = 1 := erratum1PQC.layerProd_of_le 0 (le_refl 0)
  have hW1 : erratum1PQC.layerProd 0 0 1 = cnotMatrix := by
    rw [erratum1PQC.layerProd_succ 0 (le_refl 0) (by omega), hW0, mul_one, layerUnitary_eq,
      show (⟨0, by omega⟩ : Fin 2) = 0 from rfl, erratum1_paramLayer_zero 0, mul_one,
      erratum1PQC_fixedGate0]
  have hc00 : cnotPerm ![0, 0] = ![0, 0] := cnotPerm_vals.1
  have hc01 : cnotPerm ![0, 1] = ![0, 1] := cnotPerm_vals.2.1
  have hc10 : cnotPerm ![1, 0] = ![1, 1] := cnotPerm_vals.2.2.1
  have hc11 : cnotPerm ![1, 1] = ![1, 0] := cnotPerm_vals.2.2.2
  have hcnot_diag : cnotMatrixᴴ *
      Matrix.diagonal (fun x : QubitIdx 2 ↦ if x 1 = 0 then (1 : ℂ) else -1) * cnotMatrix =
      Matrix.diagonal (fun x : QubitIdx 2 ↦ if x 0 = x 1 then (1 : ℂ) else -1) := by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      sum_qubitIdx_two, cnotMatrix_apply]
    rcases qubitIdx_two_cases x with rfl | rfl | rfl | rfl <;>
      rcases qubitIdx_two_cases y with rfl | rfl | rfl | rfl <;>
      simp [hqeq, hc00, hc01, hc10, hc11]
  have hgen00 : erratum1PQC.generator 0 (0, 0) =
      (1 / 2 : ℂ) • Matrix.diagonal (fun x : QubitIdx 2 ↦ if x 0 = 0 then (1 : ℂ) else -1) := by
    simp only [generator_eq, Fin.val_zero]
    rw [hW0, Matrix.conjTranspose_one, one_mul, mul_one, hsig00]
  have hgen01 : erratum1PQC.generator 0 (0, 1) =
      (1 / 2 : ℂ) • Matrix.diagonal (fun x : QubitIdx 2 ↦ if x 1 = 0 then (1 : ℂ) else -1) := by
    simp only [generator_eq, Fin.val_zero]
    rw [hW0, Matrix.conjTranspose_one, one_mul, mul_one, hsig01]
  have hgen11 : erratum1PQC.generator 0 (1, 1) =
      (1 / 2 : ℂ) • Matrix.diagonal (fun x : QubitIdx 2 ↦ if x 0 = x 1 then (1 : ℂ) else -1) := by
    simp only [generator_eq, Fin.val_one]
    rw [hW1, hsig11, Matrix.mul_smul, Matrix.smul_mul, hcnot_diag]
  have htr00 : (erratum1PQC.generator 0 (0, 0) * erratum1Ensemble.density).trace.re = 1 / 4 := by
    rw [hgen00, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, sum_qubitIdx_two,
      erratum1_density_eq]
    norm_num
  have htr01 : (erratum1PQC.generator 0 (0, 1) * erratum1Ensemble.density).trace.re = 0 := by
    rw [hgen01, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, sum_qubitIdx_two,
      erratum1_density_eq]
    norm_num
  have htr11 : (erratum1PQC.generator 0 (1, 1) * erratum1Ensemble.density).trace.re = 1 / 4 := by
    rw [hgen11, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, sum_qubitIdx_two,
      erratum1_density_eq]
    norm_num
  have htr0001 : (erratum1PQC.generator 0 (0, 0) * erratum1PQC.generator 0 (0, 1) *
      erratum1Ensemble.density).trace.re = 1 / 8 := by
    rw [hgen00, hgen01, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, Matrix.diagonal_mul_diagonal, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, sum_qubitIdx_two,
      erratum1_density_eq]
    norm_num
  have htr0011 : (erratum1PQC.generator 0 (0, 0) * erratum1PQC.generator 0 (1, 1) *
      erratum1Ensemble.density).trace.re = 0 := by
    rw [hgen00, hgen11, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul, Matrix.diagonal_mul_diagonal, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply, sum_qubitIdx_two,
      erratum1_density_eq]
    norm_num
  have hF00 : F0 (0, 0) (0, 0) = 3 / 16 := by
    dsimp only [F0]
    rw [pqcEqfi_def, erratum1PQC.eqfiMatrix_diag erratum1Ensemble 0 (0, 0), htr00]
    norm_num
  have hF01 : F0 (0, 0) (0, 1) = 1 / 8 := by
    dsimp only [F0]
    rw [pqcEqfi_def, erratum1PQC.eqfiMatrix_apply erratum1Ensemble 0 (0, 0) (0, 1),
      observableCov_eq_re_mul_re_of_isHermitian (erratum1PQC.generator_isHermitian 0 (0, 0))
        (erratum1PQC.generator_isHermitian 0 (0, 1))
        erratum1Ensemble.density_isDensityMatrix.isHermitian, htr0001, htr00, htr01]
    norm_num
  have hF11 : F0 (0, 0) (1, 1) = -1 / 16 := by
    dsimp only [F0]
    rw [pqcEqfi_def, erratum1PQC.eqfiMatrix_apply erratum1Ensemble 0 (0, 0) (1, 1),
      observableCov_eq_re_mul_re_of_isHermitian (erratum1PQC.generator_isHermitian 0 (0, 0))
        (erratum1PQC.generator_isHermitian 0 (1, 1))
        erratum1Ensemble.density_isDensityMatrix.isHermitian, htr0011, htr00, htr11]
    norm_num
  have hne : F0 ≠ 0 := fun h ↦ by
    have hz := congrFun (congrFun h (0, 0)) (0, 0)
    rw [hF00] at hz; norm_num at hz
  exact ⟨by decide, pqcEqfi_posSemidef erratum1PQC erratum1Ensemble 0, hne, hF00, hF01, hF11⟩

end NonVacuityWitnesses

end Papers.arxiv_2407_13858
