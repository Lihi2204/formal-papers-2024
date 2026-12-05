module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Nerini, Gabriele Gradoni, Bruno
   Clerckx, "Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided Systems",
   arXiv:2410.13089 (v1), https://arxiv.org/abs/2410.13089v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2410_13089.CascadedChannel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Line-of-Sight Factorization and Global Phase Optimization

This module establishes the rank-one line-of-sight (LoS) scalar hop factorizations and the global
phase-shift maximization of channel gain for both the physics-compliant and widely used multi-RIS
channel models in Section IV of Matteo Nerini, Gabriele Gradoni, and Bruno Clerckx,
*"Physics-Compliant Modeling and Scaling Laws of Multi-RIS Aided Systems"*, `arXiv:2410.13089v1`,
under standard Lean axioms.

## Main declarations

* `losOutPhase_last`, `losOutPhase_castSucc`, `losInPhase_zero`, `losInPhase_succ`,
  `widelyUsedChannel_los_eq_prod`, `physicsCompliantChannel_los_eq_prod`,
  `widelyUsedChannel_los_eq_split`, `physicsCompliantChannel_los_eq_split`: rank-one LoS scalar
  product factorizations for arbitrary `L ≥ 1` and three-part endpoint/interior split for `L ≥ 2`.
* `unitRowVec_mul_unitColVec_apply`, `widelyUsedHopFactor_diagPhaseMatrix`,
  `physicsHopFactor_diagPhaseMatrix`, `norm_sq_physicsHopFactor_phase_offset`,
  `norm_widelyUsedHopFactor_le`, `norm_widelyUsedHopFactor_optimalWidelyUsedPhase`,
  `norm_physicsHopFactor_le`, `norm_physicsHopFactor_optimalPhysicsPhase`: single-RIS exponential
  sum expansions, law-of-cosines phase-offset identity, sharp triangle bounds, and unconditional
  attainment at `optimalWidelyUsedPhase` and `optimalPhysicsPhase`.
* `norm_sq_physicsCompliantChannel_los_le`, `norm_sq_physicsCompliantChannel_los_optimal`,
  `isGreatest_physicsCompliantChannel_los_gain`,
  `norm_sq_physicsCompliantChannel_los_optimal_split`, `norm_sq_widelyUsedChannel_los_le`,
  `norm_sq_widelyUsedChannel_los_optimal`, `isGreatest_widelyUsedChannel_los_gain`: global maximum
  channel gains across all diagonal RIS phase configurations.

## Source correspondence

* `main.tex`, Section IV-A, Eq. (19) `\label{eq:Hlos}`, Eq. (20), Eq. (24):
  `physicsCompliantChannel_los_eq_prod`, `physicsCompliantChannel_los_eq_split`,
  `norm_sq_physicsCompliantChannel_los_le`, `norm_sq_physicsCompliantChannel_los_optimal`,
  `isGreatest_physicsCompliantChannel_los_gain`,
  `norm_sq_physicsCompliantChannel_los_optimal_split`.
* `main.tex`, Section IV-B, Eq. (27), Eqs. (28)–(30), Eq. (31) `\label{eq:Gprime}`:
  `widelyUsedChannel_los_eq_prod`, `widelyUsedChannel_los_eq_split`,
  `norm_sq_widelyUsedChannel_los_le`, `norm_sq_widelyUsedChannel_los_optimal`,
  `isGreatest_widelyUsedChannel_los_gain`.

## Formalization Notes

* `main.tex`, Section IV-A, lines 349–363 (Eqs. (21)–(23)): the printed phase-shift equations omit
  the `π` offset induced by `-I` in `Θ_ℓ - I` and invert the sign on `arg(w * u)`. Global
  maximization of Eq. (24) is proved here at `optimalPhysicsPhase`; see `PhaseFormulaAnalysis.lean`
  and `README.md#formalization-notes` for the exact evaluation and lossless reactive multiport
  counterexample.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2410_13089

/-! ### 1. Rank-One Line-of-Sight Scalar Hop Factorization -/

section LoSFactorization

/-- At the last RIS `Fin.last m`, the outgoing LoS phase profile equals `φRL`. -/
@[simp]
theorem losOutPhase_last {m N_I : ℕ} (φRL : Fin N_I → ℝ) (β : Fin m → Fin N_I → ℝ) :
    losOutPhase φRL β (Fin.last m) = φRL := by
  rw [losOutPhase_def]; simp

/-- At any non-final RIS `r.castSucc`, the outgoing LoS phase profile equals `β r`. -/
@[simp]
theorem losOutPhase_castSucc {m N_I : ℕ} (φRL : Fin N_I → ℝ) (β : Fin m → Fin N_I → ℝ)
    (r : Fin m) :
    losOutPhase φRL β r.castSucc = β r := by
  rw [losOutPhase_def]; simp [r.isLt]

/-- At the first RIS `0`, the incoming LoS phase profile equals `φIT`. -/
@[simp]
theorem losInPhase_zero {m N_I : ℕ} (φIT : Fin N_I → ℝ) (α : Fin m → Fin N_I → ℝ) :
    losInPhase φIT α 0 = φIT := by
  rw [losInPhase_def]; simp

/-- At any non-initial RIS `r.succ`, the incoming LoS phase profile equals `α r`. -/
@[simp]
theorem losInPhase_succ {m N_I : ℕ} (φIT : Fin N_I → ℝ) (α : Fin m → Fin N_I → ℝ)
    (r : Fin m) :
    losInPhase φIT α r.succ = α r := by
  rw [losInPhase_def]; simp

/-- Structural scattering relation for single-RIS scalar hop factors: `physicsHopFactor w u Θ`
expands as `widelyUsedHopFactor w u Θ - (w * u) () ()`. -/
theorem physicsHopFactor_eq_widelyUsedHopFactor_sub {N_I : ℕ}
    (w : Matrix Unit (Fin N_I) ℂ) (u : Matrix (Fin N_I) Unit ℂ)
    (Θ : Matrix (Fin N_I) (Fin N_I) ℂ) :
    physicsHopFactor w u Θ = widelyUsedHopFactor w u Θ - (w * u) () () := by
  rw [physicsHopFactor_def, widelyUsedHopFactor_def, Matrix.mul_sub, Matrix.mul_one,
    Matrix.sub_mul, Matrix.sub_apply]

private lemma unit_matrix_mul {β : Type*} (X : Matrix Unit Unit ℂ) (Y : Matrix Unit β ℂ) :
    X * Y = (X () ()) • Y := by
  ext ⟨⟩ j; simp [Matrix.mul_apply]

private lemma losOutPhase_castSucc_step {m N_I : ℕ} (φRL : Fin N_I → ℝ)
    (β : Fin (m + 1) → Fin N_I → ℝ) (ℓ : Fin (m + 1)) :
    losOutPhase (β (Fin.last m)) (fun r : Fin m ↦ β r.castSucc) ℓ =
      losOutPhase φRL β ℓ.castSucc := by
  rcases Fin.eq_castSucc_or_eq_last ℓ with ⟨r, rfl⟩ | rfl <;> simp

private lemma losInPhase_castSucc_step {m N_I : ℕ} (φIT : Fin N_I → ℝ)
    (α : Fin (m + 1) → Fin N_I → ℝ) (ℓ : Fin (m + 1)) :
    losInPhase φIT (fun r : Fin m ↦ α r.castSucc) ℓ =
      losInPhase φIT α ℓ.castSucc := by
  rcases Fin.eq_zero_or_eq_succ ℓ with rfl | ⟨r, rfl⟩
  · simp
  · rw [← Fin.succ_castSucc]; simp

/-- Rank-one LoS factorization of `widelyUsedChannel` into the total path gain times the product
of `(m + 1)` scalar hop factors `widelyUsedHopFactor`. -/
theorem widelyUsedChannel_los_eq_prod {m N_I : ℕ}
    (ΛRL ΛIT : ℝ) (ΛInter : Fin m → ℝ)
    (φRL φIT : Fin N_I → ℝ) (α β : Fin m → Fin N_I → ℝ)
    (Θ : Fin (m + 1) → Matrix (Fin N_I) (Fin N_I) ℂ) :
    widelyUsedChannel (losRisToRx ΛRL φRL) (losTxToRis ΛIT φIT)
      (losInterRis ΛInter α β) Θ =
      (totalPathGain ΛRL ΛInter ΛIT : ℂ) *
        ∏ ℓ : Fin (m + 1),
          widelyUsedHopFactor (unitRowVec (losOutPhase φRL β ℓ))
            (unitColVec (losInPhase φIT α ℓ)) (Θ ℓ) := by
  induction m generalizing ΛRL φRL with
  | zero =>
    rw [widelyUsedChannel_def, losRisToRx_def, losTxToRis_def, totalPathGain_def,
      List.ofFn_zero, List.prod_nil, Matrix.mul_one, Fin.prod_univ_one]
    have hlast : (Fin.last 0 : Fin (0 + 1)) = 0 := rfl
    rw [hlast, losOutPhase_def, losInPhase_def]
    simp [widelyUsedHopFactor_def, Matrix.smul_mul, Matrix.mul_smul]
    ring
  | succ m ih =>
    rw [widelyUsedChannel_def, List.ofFn_succ, List.prod_cons]
    have hhead : losInterRis ΛInter α β 0 = (ΛInter (Fin.last m) : ℂ) •
        (unitColVec (α (Fin.last m)) * unitRowVec (β (Fin.last m))) := by
      rw [losInterRis_def]
      congr 2
    have hθ0 : (⟨m + 1 - (0 : Fin (m + 1)).1 - 1, by omega⟩ : Fin (m + 2)) =
        (Fin.last m).castSucc := by ext; simp
    have htail :
        (List.ofFn fun k : Fin m ↦
          losInterRis ΛInter α β k.succ * Θ ⟨m + 1 - (k.succ).1 - 1, by omega⟩) =
        List.ofFn fun k : Fin m ↦
          losInterRis (fun r ↦ ΛInter r.castSucc) (fun r ↦ α r.castSucc)
            (fun r ↦ β r.castSucc) k * Θ (⟨m - k.1 - 1, by omega⟩ : Fin (m + 1)).castSucc := by
      congr 1; funext k; rw [losInterRis_def, losInterRis_def]
      have hr : (⟨m + 1 - 1 - (k.succ).1, by omega⟩ : Fin (m + 1)) =
          (⟨m - 1 - k.1, by omega⟩ : Fin m).castSucc := by ext; simp; omega
      have hθ : (⟨m + 1 - (k.succ).1 - 1, by omega⟩ : Fin (m + 2)) =
          (⟨m - k.1 - 1, by omega⟩ : Fin (m + 1)).castSucc := by ext; simp
      rw [hr, hθ]
    rw [hhead, hθ0, htail]
    set tailProd := (List.ofFn fun k : Fin m ↦
      losInterRis (fun r ↦ ΛInter r.castSucc) (fun r ↦ α r.castSucc) (fun r ↦ β r.castSucc) k *
        Θ (⟨m - k.1 - 1, by omega⟩ : Fin (m + 1)).castSucc).prod
    have hcollapse :
        losRisToRx ΛRL φRL * Θ (Fin.last (m + 1)) *
          (((ΛInter (Fin.last m) : ℂ) •
            (unitColVec (α (Fin.last m)) * unitRowVec (β (Fin.last m)))) *
            Θ (Fin.last m).castSucc * tailProd) * losTxToRis ΛIT φIT =
        ((ΛRL : ℂ) * widelyUsedHopFactor (unitRowVec φRL) (unitColVec (α (Fin.last m)))
          (Θ (Fin.last (m + 1)))) •
          (losRisToRx (ΛInter (Fin.last m)) (β (Fin.last m)) * Θ (Fin.last m).castSucc *
            tailProd * losTxToRis ΛIT φIT) := by
      rw [losRisToRx_def, losRisToRx_def]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hassoc :
          unitRowVec φRL * Θ (Fin.last (m + 1)) *
            ((unitColVec (α (Fin.last m)) * unitRowVec (β (Fin.last m))) *
              Θ (Fin.last m).castSucc * tailProd) * losTxToRis ΛIT φIT =
          ((unitRowVec φRL * Θ (Fin.last (m + 1)) * unitColVec (α (Fin.last m))) *
            unitRowVec (β (Fin.last m))) *
            Θ (Fin.last m).castSucc * tailProd * losTxToRis ΛIT φIT := by
        simp only [Matrix.mul_assoc]
      rw [hassoc, unit_matrix_mul, widelyUsedHopFactor_def]
      simp only [Matrix.smul_mul, smul_smul]
      congr 1
      ring
    rw [hcollapse, Matrix.smul_apply, smul_eq_mul, ← widelyUsedChannel_def
      (losRisToRx (ΛInter (Fin.last m)) (β (Fin.last m))) (losTxToRis ΛIT φIT)
      (losInterRis (fun r ↦ ΛInter r.castSucc) (fun r ↦ α r.castSucc) (fun r ↦ β r.castSucc))
      (fun ℓ ↦ Θ ℓ.castSucc), ih]
    have hgain :
        (ΛRL : ℂ) * (totalPathGain (ΛInter (Fin.last m)) (fun r ↦ ΛInter r.castSucc) ΛIT : ℂ) =
          (totalPathGain ΛRL ΛInter ΛIT : ℂ) := by
      rw [totalPathGain_def, totalPathGain_def, Fin.prod_univ_castSucc]; push_cast; ring
    have hprod :
        (∏ ℓ : Fin (m + 1),
          widelyUsedHopFactor
            (unitRowVec (losOutPhase (β (Fin.last m)) (fun r ↦ β r.castSucc) ℓ))
            (unitColVec (losInPhase φIT (fun r ↦ α r.castSucc) ℓ)) (Θ ℓ.castSucc)) =
        ∏ ℓ : Fin (m + 1),
          widelyUsedHopFactor (unitRowVec (losOutPhase φRL β ℓ.castSucc))
            (unitColVec (losInPhase φIT α ℓ.castSucc)) (Θ ℓ.castSucc) := by
      refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
      rw [losOutPhase_castSucc_step, losInPhase_castSucc_step]
    have hlast_in : losInPhase φIT α (Fin.last (m + 1)) = α (Fin.last m) := by
      rw [← Fin.succ_last m, losInPhase_succ]
    rw [hprod]
    conv_rhs => rw [Fin.prod_univ_castSucc, losOutPhase_last, hlast_in]
    linear_combination
      widelyUsedHopFactor (unitRowVec φRL) (unitColVec (α (Fin.last m)))
        (Θ (Fin.last (m + 1))) *
        (∏ i : Fin (m + 1),
          widelyUsedHopFactor (unitRowVec (losOutPhase φRL β i.castSucc))
            (unitColVec (losInPhase φIT α i.castSucc)) (Θ i.castSucc)) * hgain

private lemma widelyUsedHopFactor_sub_one {N_I : ℕ}
    (w : Matrix Unit (Fin N_I) ℂ) (u : Matrix (Fin N_I) Unit ℂ)
    (Θ : Matrix (Fin N_I) (Fin N_I) ℂ) :
    widelyUsedHopFactor w u (Θ - 1) = physicsHopFactor w u Θ := by
  rw [widelyUsedHopFactor_def, physicsHopFactor_def]

/-- Rank-one LoS factorization of `physicsCompliantChannel` into the total path gain times the
product of `(m + 1)` scalar hop factors `physicsHopFactor`. -/
theorem physicsCompliantChannel_los_eq_prod {m N_I : ℕ}
    (ΛRL ΛIT : ℝ) (ΛInter : Fin m → ℝ)
    (φRL φIT : Fin N_I → ℝ) (α β : Fin m → Fin N_I → ℝ)
    (Θ : Fin (m + 1) → Matrix (Fin N_I) (Fin N_I) ℂ) :
    physicsCompliantChannel (losRisToRx ΛRL φRL) (losTxToRis ΛIT φIT)
      (losInterRis ΛInter α β) Θ =
      (totalPathGain ΛRL ΛInter ΛIT : ℂ) *
        ∏ ℓ : Fin (m + 1),
          physicsHopFactor (unitRowVec (losOutPhase φRL β ℓ))
            (unitColVec (losInPhase φIT α ℓ)) (Θ ℓ) := by
  rw [physicsCompliantChannel_eq_widelyUsedChannel_sub, widelyUsedChannel_los_eq_prod]
  simp only [widelyUsedHopFactor_sub_one]

private lemma prod_fin_succ_succ_split {M : Type*} [CommMonoid M] {m : ℕ}
    (f : Fin (m + 2) → M) :
    (∏ ℓ : Fin (m + 2), f ℓ) =
      f (Fin.last (m + 1)) * (∏ r : Fin m, f r.succ.castSucc) * f 0 := by
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  calc
    (f 0 * ∏ r : Fin m, f r.succ.castSucc) * f (Fin.last (m + 1))
        = f (Fin.last (m + 1)) * (f 0 * ∏ r : Fin m, f r.succ.castSucc) := mul_comm _ _
    _ = f (Fin.last (m + 1)) * ((∏ r : Fin m, f r.succ.castSucc) * f 0) := by
          rw [mul_comm (f 0)]
    _ = f (Fin.last (m + 1)) * (∏ r : Fin m, f r.succ.castSucc) * f 0 :=
          (mul_assoc _ _ _).symm

/-- Three-part endpoint/interior factorization of `widelyUsedChannel` for `L = m + 2` RISs,
separating the final RIS, the `m` interior RISs, and the initial RIS. -/
theorem widelyUsedChannel_los_eq_split {m N_I : ℕ}
    (ΛRL ΛIT : ℝ) (ΛInter : Fin (m + 1) → ℝ)
    (φRL φIT : Fin N_I → ℝ) (α β : Fin (m + 1) → Fin N_I → ℝ)
    (Θ : Fin (m + 2) → Matrix (Fin N_I) (Fin N_I) ℂ) :
    widelyUsedChannel (losRisToRx ΛRL φRL) (losTxToRis ΛIT φIT)
      (losInterRis ΛInter α β) Θ =
      (totalPathGain ΛRL ΛInter ΛIT : ℂ) *
        widelyUsedHopFactor (unitRowVec φRL) (unitColVec (α (Fin.last m)))
          (Θ (Fin.last (m + 1))) *
        (∏ r : Fin m,
          widelyUsedHopFactor (unitRowVec (β r.succ)) (unitColVec (α r.castSucc))
            (Θ r.succ.castSucc)) *
        widelyUsedHopFactor (unitRowVec (β 0)) (unitColVec φIT) (Θ 0) := by
  rw [widelyUsedChannel_los_eq_prod, prod_fin_succ_succ_split]
  have hlast_in : losInPhase φIT α (Fin.last (m + 1)) = α (Fin.last m) := by
    rw [← Fin.succ_last m, losInPhase_succ]
  have hzero_out : losOutPhase φRL β 0 = β 0 :=
    losOutPhase_castSucc φRL β 0
  have hmid : ∀ r : Fin m, losInPhase φIT α r.succ.castSucc = α r.castSucc := fun r ↦ by
    rw [← Fin.succ_castSucc, losInPhase_succ]
  simp only [losOutPhase_last, hlast_in, losOutPhase_castSucc, hmid, hzero_out, losInPhase_zero]
  ring

/-- Three-part endpoint/interior factorization of `physicsCompliantChannel` for `L = m + 2` RISs,
separating the final RIS, the `m` interior RISs, and the initial RIS. -/
theorem physicsCompliantChannel_los_eq_split {m N_I : ℕ}
    (ΛRL ΛIT : ℝ) (ΛInter : Fin (m + 1) → ℝ)
    (φRL φIT : Fin N_I → ℝ) (α β : Fin (m + 1) → Fin N_I → ℝ)
    (Θ : Fin (m + 2) → Matrix (Fin N_I) (Fin N_I) ℂ) :
    physicsCompliantChannel (losRisToRx ΛRL φRL) (losTxToRis ΛIT φIT)
      (losInterRis ΛInter α β) Θ =
      (totalPathGain ΛRL ΛInter ΛIT : ℂ) *
        physicsHopFactor (unitRowVec φRL) (unitColVec (α (Fin.last m)))
          (Θ (Fin.last (m + 1))) *
        (∏ r : Fin m,
          physicsHopFactor (unitRowVec (β r.succ)) (unitColVec (α r.castSucc))
            (Θ r.succ.castSucc)) *
        physicsHopFactor (unitRowVec (β 0)) (unitColVec φIT) (Θ 0) := by
  rw [physicsCompliantChannel_eq_widelyUsedChannel_sub, widelyUsedChannel_los_eq_split]
  simp only [widelyUsedHopFactor_sub_one]

end LoSFactorization

/-! ### 2. Single-RIS and Multi-RIS Global Phase Maximization -/

section PhaseOptimization

/-- Exponential sum formula for the inner product of `unitRowVec φ` and `unitColVec ψ`. -/
theorem unitRowVec_mul_unitColVec_apply {N_I : ℕ} (φ ψ : Fin N_I → ℝ) :
    (unitRowVec φ * unitColVec ψ) () () =
      ∑ n : Fin N_I, Complex.exp (((φ n + ψ n : ℝ) : ℂ) * Complex.I) := by
  simp only [Matrix.mul_apply, unitRowVec_apply, unitColVec_apply, ← Complex.exp_add]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1; push_cast; ring

/-- Exponential sum expansion of `widelyUsedHopFactor` for unit-modulus LoS vectors and a diagonal
phase-shift scattering matrix. -/
theorem widelyUsedHopFactor_diagPhaseMatrix {N_I : ℕ} (φ ψ θ : Fin N_I → ℝ) :
    widelyUsedHopFactor (unitRowVec φ) (unitColVec ψ) (diagPhaseMatrix θ) =
      ∑ n : Fin N_I, Complex.exp (((φ n + ψ n + θ n : ℝ) : ℂ) * Complex.I) := by
  rw [widelyUsedHopFactor_def, diagPhaseMatrix_def]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, unitRowVec_apply, unitColVec_apply,
    ← Complex.exp_add]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  congr 1; push_cast; ring

/-- Exponential sum expansion of `physicsHopFactor` for unit-modulus LoS vectors and a diagonal
phase-shift scattering matrix. -/
theorem physicsHopFactor_diagPhaseMatrix {N_I : ℕ} (φ ψ θ : Fin N_I → ℝ) :
    physicsHopFactor (unitRowVec φ) (unitColVec ψ) (diagPhaseMatrix θ) =
      (∑ n : Fin N_I, Complex.exp (((φ n + ψ n + θ n : ℝ) : ℂ) * Complex.I)) -
        (unitRowVec φ * unitColVec ψ) () () := by
  rw [physicsHopFactor_eq_widelyUsedHopFactor_sub, widelyUsedHopFactor_diagPhaseMatrix]

private lemma exp_sub_arg_unit (x : ℝ) :
    Complex.exp (((x - Complex.arg (Complex.exp ((x : ℂ) * Complex.I)) : ℝ) : ℂ) * Complex.I) =
      1 := by
  set z : ℂ := Complex.exp ((x : ℂ) * Complex.I)
  have hz_arg : Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [Complex.norm_exp_ofReal_mul_I x, Complex.ofReal_one, one_mul] at h
    exact h
  have hexp : ((x - Complex.arg z : ℝ) : ℂ) * Complex.I =
      (x : ℂ) * Complex.I - (Complex.arg z : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.exp_sub, hz_arg, div_self (Complex.exp_ne_zero _)]

private lemma exp_add_phase_cancel {N_I : ℕ} (φ ψ : Fin N_I → ℝ) (c : ℝ) (n : Fin N_I) :
    Complex.exp (((φ n + ψ n +
      (c - Complex.arg (unitRowVec φ () n) - Complex.arg (unitColVec ψ n ())) : ℝ) : ℂ) *
        Complex.I) =
      Complex.exp ((c : ℂ) * Complex.I) := by
  simp only [unitRowVec_apply, unitColVec_apply]
  have hsplit :
      ((φ n + ψ n +
        (c - Complex.arg (Complex.exp ((φ n : ℂ) * Complex.I)) -
          Complex.arg (Complex.exp ((ψ n : ℂ) * Complex.I))) : ℝ) : ℂ) * Complex.I =
      (c : ℂ) * Complex.I +
        ((φ n - Complex.arg (Complex.exp ((φ n : ℂ) * Complex.I)) : ℝ) : ℂ) * Complex.I +
        ((ψ n - Complex.arg (Complex.exp ((ψ n : ℂ) * Complex.I)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hsplit, Complex.exp_add, Complex.exp_add, exp_sub_arg_unit, exp_sub_arg_unit,
    mul_one, mul_one]

private lemma physicsHopFactor_phase_offset {N_I : ℕ} (φ ψ : Fin N_I → ℝ) (c : ℝ) :
    physicsHopFactor (unitRowVec φ) (unitColVec ψ)
      (diagPhaseMatrix fun n ↦
        c - Complex.arg (unitRowVec φ () n) - Complex.arg (unitColVec ψ n ())) =
      (N_I : ℂ) * Complex.exp ((c : ℂ) * Complex.I) - (unitRowVec φ * unitColVec ψ) () () := by
  rw [physicsHopFactor_diagPhaseMatrix]
  congr 1
  calc
    (∑ n : Fin N_I,
        Complex.exp (((φ n + ψ n +
          (c - Complex.arg (unitRowVec φ () n) - Complex.arg (unitColVec ψ n ())) : ℝ) : ℂ) *
            Complex.I))
        = ∑ _n : Fin N_I, Complex.exp ((c : ℂ) * Complex.I) :=
      Finset.sum_congr rfl fun n _ ↦ exp_add_phase_cancel φ ψ c n
    _ = (N_I : ℂ) * Complex.exp ((c : ℂ) * Complex.I) := by simp

/-- Law-of-cosines identity for the squared modulus of `physicsHopFactor` when the RIS elements
cancel the entrywise LoS phases up to a common phase offset `c : ℝ`. -/
theorem norm_sq_physicsHopFactor_phase_offset {N_I : ℕ} (φ ψ : Fin N_I → ℝ) (c : ℝ) :
    ‖physicsHopFactor (unitRowVec φ) (unitColVec ψ)
      (diagPhaseMatrix fun n ↦
        c - Complex.arg (unitRowVec φ () n) - Complex.arg (unitColVec ψ n ()))‖ ^ 2 =
      (N_I : ℝ) ^ 2 + ‖(unitRowVec φ * unitColVec ψ) () ()‖ ^ 2 -
        2 * (N_I : ℝ) * ‖(unitRowVec φ * unitColVec ψ) () ()‖ *
          Real.cos (Complex.arg ((unitRowVec φ * unitColVec ψ) () ()) - c) := by
  set s : ℂ := (unitRowVec φ * unitColVec ψ) () ()
  set γ : ℝ := Complex.arg s
  rw [physicsHopFactor_phase_offset]
  have hs_polar : s = (‖s‖ : ℂ) * Complex.exp ((γ : ℂ) * Complex.I) :=
    (Complex.norm_mul_exp_arg_mul_I s).symm
  have hfactor :
      (N_I : ℂ) * Complex.exp ((c : ℂ) * Complex.I) - s =
        Complex.exp ((c : ℂ) * Complex.I) *
          ((N_I : ℂ) - (‖s‖ : ℂ) * Complex.exp (((γ - c : ℝ) : ℂ) * Complex.I)) := by
    conv_lhs => rhs; rw [hs_polar]
    have hexp : (γ : ℂ) * Complex.I =
        (c : ℂ) * Complex.I + ((γ - c : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_add]; ring
  have heuler :
      (N_I : ℂ) - (‖s‖ : ℂ) * Complex.exp (((γ - c : ℝ) : ℂ) * Complex.I) =
        (((N_I : ℝ) - ‖s‖ * Real.cos (γ - c) : ℝ) : ℂ) +
          ((-(‖s‖ * Real.sin (γ - c)) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_ofReal_mul_I]; push_cast; ring
  rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, heuler,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  linear_combination ‖s‖ ^ 2 * Real.cos_sq_add_sin_sq (γ - c)

/-- Triangle-inequality upper bound `‖widelyUsedHopFactor ...‖ ≤ N_I` for any diagonal phase-shift
profile `θ`. -/
theorem norm_widelyUsedHopFactor_le {N_I : ℕ} (φ ψ θ : Fin N_I → ℝ) :
    ‖widelyUsedHopFactor (unitRowVec φ) (unitColVec ψ) (diagPhaseMatrix θ)‖ ≤ (N_I : ℝ) := by
  rw [widelyUsedHopFactor_diagPhaseMatrix]
  calc
    ‖∑ n : Fin N_I, Complex.exp (((φ n + ψ n + θ n : ℝ) : ℂ) * Complex.I)‖
        ≤ ∑ n : Fin N_I, ‖Complex.exp (((φ n + ψ n + θ n : ℝ) : ℂ) * Complex.I)‖ :=
      norm_sum_le _ _
    _ = ∑ _n : Fin N_I, (1 : ℝ) :=
      Finset.sum_congr rfl fun _ _ ↦ Complex.norm_exp_ofReal_mul_I _
    _ = (N_I : ℝ) := by simp

/-- At `optimalWidelyUsedPhase`, the single-hop widely used factor achieves the upper bound
`N_I`. -/
theorem norm_widelyUsedHopFactor_optimalWidelyUsedPhase {N_I : ℕ} (φ ψ : Fin N_I → ℝ) :
    ‖widelyUsedHopFactor (unitRowVec φ) (unitColVec ψ)
      (diagPhaseMatrix (optimalWidelyUsedPhase (unitRowVec φ) (unitColVec ψ)))‖ = (N_I : ℝ) := by
  rw [widelyUsedHopFactor_diagPhaseMatrix]
  have hsum :
      (∑ n : Fin N_I,
        Complex.exp (((φ n + ψ n +
          optimalWidelyUsedPhase (unitRowVec φ) (unitColVec ψ) n : ℝ) : ℂ) * Complex.I)) =
      (N_I : ℂ) := by
    calc
      _ = ∑ _n : Fin N_I, (1 : ℂ) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [optimalWidelyUsedPhase_def,
          show -Complex.arg (unitRowVec φ () n) - Complex.arg (unitColVec ψ n ()) =
            0 - Complex.arg (unitRowVec φ () n) - Complex.arg (unitColVec ψ n ()) by ring,
          exp_add_phase_cancel]
        simp
      _ = (N_I : ℂ) := by simp
  rw [hsum, Complex.norm_natCast]

/-- Triangle-inequality upper bound `‖physicsHopFactor ...‖ ≤ ‖(w * u) () ()‖ + N_I` for any
diagonal phase-shift profile `θ`. -/
theorem norm_physicsHopFactor_le {N_I : ℕ} (φ ψ θ : Fin N_I → ℝ) :
    ‖physicsHopFactor (unitRowVec φ) (unitColVec ψ) (diagPhaseMatrix θ)‖ ≤
      ‖(unitRowVec φ * unitColVec ψ) () ()‖ + (N_I : ℝ) := by
  rw [physicsHopFactor_eq_widelyUsedHopFactor_sub]
  calc
    ‖widelyUsedHopFactor (unitRowVec φ) (unitColVec ψ) (diagPhaseMatrix θ) -
        (unitRowVec φ * unitColVec ψ) () ()‖
        ≤ ‖widelyUsedHopFactor (unitRowVec φ) (unitColVec ψ) (diagPhaseMatrix θ)‖ +
          ‖(unitRowVec φ * unitColVec ψ) () ()‖ := norm_sub_le _ _
    _ ≤ (N_I : ℝ) + ‖(unitRowVec φ * unitColVec ψ) () ()‖ := by
      gcongr; exact norm_widelyUsedHopFactor_le φ ψ θ
    _ = ‖(unitRowVec φ * unitColVec ψ) () ()‖ + (N_I : ℝ) := add_comm _ _

/-- At `optimalPhysicsPhase`, the single-hop physics-compliant factor unconditionally achieves the
upper bound `‖(w * u) () ()‖ + N_I` for all `φ` and `ψ` (including when `(w * u) () () = 0`). -/
theorem norm_physicsHopFactor_optimalPhysicsPhase {N_I : ℕ} (φ ψ : Fin N_I → ℝ) :
    ‖physicsHopFactor (unitRowVec φ) (unitColVec ψ)
      (diagPhaseMatrix (optimalPhysicsPhase (unitRowVec φ) (unitColVec ψ)))‖ =
      ‖(unitRowVec φ * unitColVec ψ) () ()‖ + (N_I : ℝ) := by
  set s : ℂ := (unitRowVec φ * unitColVec ψ) () ()
  have hfn : optimalPhysicsPhase (unitRowVec φ) (unitColVec ψ) =
      fun n ↦ (Real.pi + Complex.arg s) - Complex.arg (unitRowVec φ () n) -
        Complex.arg (unitColVec ψ n ()) := by
    funext n; exact optimalPhysicsPhase_def _ _ n
  have hsq :
      ‖physicsHopFactor (unitRowVec φ) (unitColVec ψ)
        (diagPhaseMatrix (optimalPhysicsPhase (unitRowVec φ) (unitColVec ψ)))‖ ^ 2 =
      (‖s‖ + (N_I : ℝ)) ^ 2 := by
    rw [hfn, norm_sq_physicsHopFactor_phase_offset,
      show Complex.arg s - (Real.pi + Complex.arg s) = -Real.pi by ring,
      Real.cos_neg, Real.cos_pi]
    ring
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h

/-- Global upper bound on the physics-compliant LoS channel gain across all diagonal RIS
phase-shift configurations `θ : Fin (m + 1) → Fin N_I → ℝ`. -/
theorem norm_sq_physicsCompliantChannel_los_le {m N_I : ℕ}
    (ΛRL ΛIT : ℝ) (ΛInter : Fin m → ℝ)
    (φRL φIT : Fin N_I → ℝ) (α β : Fin m → Fin N_I → ℝ)
    (θ : Fin (m + 1) → Fin N_I → ℝ) :
    ‖physicsCompliantChannel (losRisToRx ΛRL φRL) (losTxToRis ΛIT φIT)
      (losInterRis ΛInter α β) (fun ℓ ↦ diagPhaseMatrix (θ ℓ))‖ ^ 2 ≤
      (totalPathGain ΛRL ΛInter ΛIT) ^ 2 *
        ∏ ℓ : Fin (m + 1),
          (‖(unitRowVec (losOutPhase φRL β ℓ) * unitColVec (losInPhase φIT α ℓ)) () ()‖ +
            (N_I : ℝ)) ^ 2 := by
  rw [physicsCompliantChannel_los_eq_prod, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, norm_prod, ← Finset.prod_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  gcongr with ℓ
  exact norm_physicsHopFactor_le (losOutPhase φRL β ℓ) (losInPhase φIT α ℓ) (θ ℓ)

/-- Exact attainment of the maximum physics-compliant LoS channel gain when each RIS `ℓ` uses
`optimalPhysicsPhase`. -/
theorem norm_sq_physicsCompliantChannel_los_optimal {m N_I : ℕ}
    (ΛRL ΛIT : ℝ) (ΛInter : Fin m → ℝ)
    (φRL φIT : Fin N_I → ℝ) (α β : Fin m → Fin N_I → ℝ) :
    ‖physicsCompliantChannel (losRisToRx ΛRL φRL) (losTxToRis ΛIT φIT)
      (losInterRis ΛInter α β)
      (fun ℓ ↦ diagPhaseMatrix (optimalPhysicsPhase
        (unitRowVec (losOutPhase φRL β ℓ)) (unitColVec (losInPhase φIT α ℓ))))‖ ^ 2 =
      (totalPathGain ΛRL ΛInter ΛIT) ^ 2 *
        ∏ ℓ : Fin (m + 1),
          (‖(unitRowVec (losOutPhase φRL β ℓ) * unitColVec (losInPhase φIT α ℓ)) () ()‖ +
            (N_I : ℝ)) ^ 2 := by
  rw [physicsCompliantChannel_los_eq_prod, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, norm_prod, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
  rw [norm_physicsHopFactor_optimalPhysicsPhase]

/-- `IsGreatest` characterization of the maximum physics-compliant LoS channel gain over all
diagonal RIS phase-shift profiles `θ : Fin (m + 1) → Fin N_I → ℝ`. -/
theorem isGreatest_physicsCompliantChannel_los_gain {m N_I : ℕ}
    (ΛRL ΛIT : ℝ) (ΛInter : Fin m → ℝ)
    (φRL φIT : Fin N_I → ℝ) (α β : Fin m → Fin N_I → ℝ) :
    IsGreatest
      (Set.range fun θ : Fin (m + 1) → Fin N_I → ℝ ↦
        ‖physicsCompliantChannel (losRisToRx ΛRL φRL) (losTxToRis ΛIT φIT)
          (losInterRis ΛInter α β) (fun ℓ ↦ diagPhaseMatrix (θ ℓ))‖ ^ 2)
      ((totalPathGain ΛRL ΛInter ΛIT) ^ 2 *
        ∏ ℓ : Fin (m + 1),
          (‖(unitRowVec (losOutPhase φRL β ℓ) * unitColVec (losInPhase φIT α ℓ)) () ()‖ +
            (N_I : ℝ)) ^ 2) := by
  refine ⟨⟨fun ℓ ↦ optimalPhysicsPhase (unitRowVec (losOutPhase φRL β ℓ))
      (unitColVec (losInPhase φIT α ℓ)),
    norm_sq_physicsCompliantChannel_los_optimal ΛRL ΛIT ΛInter φRL φIT α β⟩, ?_⟩
  rintro _ ⟨θ, rfl⟩
  exact norm_sq_physicsCompliantChannel_los_le ΛRL ΛIT ΛInter φRL φIT α β θ

/-- Three-part endpoint/interior formula for the maximum physics-compliant LoS channel gain with
`L = m + 2` RISs. -/
theorem norm_sq_physicsCompliantChannel_los_optimal_split {m N_I : ℕ}
    (ΛRL ΛIT : ℝ) (ΛInter : Fin (m + 1) → ℝ)
    (φRL φIT : Fin N_I → ℝ) (α β : Fin (m + 1) → Fin N_I → ℝ) :
    ‖physicsCompliantChannel (losRisToRx ΛRL φRL) (losTxToRis ΛIT φIT)
      (losInterRis ΛInter α β)
      (fun ℓ ↦ diagPhaseMatrix (optimalPhysicsPhase
        (unitRowVec (losOutPhase φRL β ℓ)) (unitColVec (losInPhase φIT α ℓ))))‖ ^ 2 =
      (totalPathGain ΛRL ΛInter ΛIT) ^ 2 *
        (‖(unitRowVec φRL * unitColVec (α (Fin.last m))) () ()‖ + (N_I : ℝ)) ^ 2 *
        (∏ r : Fin m,
          (‖(unitRowVec (β r.succ) * unitColVec (α r.castSucc)) () ()‖ + (N_I : ℝ)) ^ 2) *
        (‖(unitRowVec (β 0) * unitColVec φIT) () ()‖ + (N_I : ℝ)) ^ 2 := by
  rw [norm_sq_physicsCompliantChannel_los_optimal, prod_fin_succ_succ_split]
  have hlast_in : losInPhase φIT α (Fin.last (m + 1)) = α (Fin.last m) := by
    rw [← Fin.succ_last m, losInPhase_succ]
  have hzero_out : losOutPhase φRL β 0 = β 0 :=
    losOutPhase_castSucc φRL β 0
  have hmid : ∀ r : Fin m, losInPhase φIT α r.succ.castSucc = α r.castSucc := fun r ↦ by
    rw [← Fin.succ_castSucc, losInPhase_succ]
  simp only [losOutPhase_last, hlast_in, losOutPhase_castSucc, hmid, hzero_out, losInPhase_zero]
  ring

/-- Global upper bound `‖widelyUsedChannel ...‖ ^ 2 ≤ Λ ^ 2 * N_I ^ (2 * (m + 1))` across all
diagonal RIS phase-shift configurations `θ`. -/
theorem norm_sq_widelyUsedChannel_los_le {m N_I : ℕ}
    (ΛRL ΛIT : ℝ) (ΛInter : Fin m → ℝ)
    (φRL φIT : Fin N_I → ℝ) (α β : Fin m → Fin N_I → ℝ)
    (θ : Fin (m + 1) → Fin N_I → ℝ) :
    ‖widelyUsedChannel (losRisToRx ΛRL φRL) (losTxToRis ΛIT φIT)
      (losInterRis ΛInter α β) (fun ℓ ↦ diagPhaseMatrix (θ ℓ))‖ ^ 2 ≤
      widelyUsedAvgChannelGain (totalPathGain ΛRL ΛInter ΛIT) (m + 1) N_I := by
  rw [widelyUsedChannel_los_eq_prod, widelyUsedAvgChannelGain_def, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_prod, ← Finset.prod_pow]
  have hconst : (∏ _ℓ : Fin (m + 1), (N_I : ℝ) ^ 2) = (N_I : ℝ) ^ (2 * (m + 1)) := by
    rw [Finset.prod_const, Finset.card_fin, ← pow_mul]
  rw [← hconst]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  gcongr with ℓ
  exact norm_widelyUsedHopFactor_le (losOutPhase φRL β ℓ) (losInPhase φIT α ℓ) (θ ℓ)

/-- Exact attainment of `widelyUsedAvgChannelGain (totalPathGain ΛRL ΛInter ΛIT) (m + 1) N_I` when
each RIS `ℓ` uses `optimalWidelyUsedPhase`. -/
theorem norm_sq_widelyUsedChannel_los_optimal {m N_I : ℕ}
    (ΛRL ΛIT : ℝ) (ΛInter : Fin m → ℝ)
    (φRL φIT : Fin N_I → ℝ) (α β : Fin m → Fin N_I → ℝ) :
    ‖widelyUsedChannel (losRisToRx ΛRL φRL) (losTxToRis ΛIT φIT)
      (losInterRis ΛInter α β)
      (fun ℓ ↦ diagPhaseMatrix (optimalWidelyUsedPhase
        (unitRowVec (losOutPhase φRL β ℓ)) (unitColVec (losInPhase φIT α ℓ))))‖ ^ 2 =
      widelyUsedAvgChannelGain (totalPathGain ΛRL ΛInter ΛIT) (m + 1) N_I := by
  rw [widelyUsedChannel_los_eq_prod, widelyUsedAvgChannelGain_def, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_prod, ← Finset.prod_pow]
  congr 1
  calc
    _ = ∏ _ℓ : Fin (m + 1), (N_I : ℝ) ^ 2 := by
      refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
      rw [norm_widelyUsedHopFactor_optimalWidelyUsedPhase]
    _ = (N_I : ℝ) ^ (2 * (m + 1)) := by
      rw [Finset.prod_const, Finset.card_fin, ← pow_mul]

/-- `IsGreatest` characterization of the maximum widely used LoS channel gain over all diagonal RIS
phase-shift profiles `θ : Fin (m + 1) → Fin N_I → ℝ`. -/
theorem isGreatest_widelyUsedChannel_los_gain {m N_I : ℕ}
    (ΛRL ΛIT : ℝ) (ΛInter : Fin m → ℝ)
    (φRL φIT : Fin N_I → ℝ) (α β : Fin m → Fin N_I → ℝ) :
    IsGreatest
      (Set.range fun θ : Fin (m + 1) → Fin N_I → ℝ ↦
        ‖widelyUsedChannel (losRisToRx ΛRL φRL) (losTxToRis ΛIT φIT)
          (losInterRis ΛInter α β) (fun ℓ ↦ diagPhaseMatrix (θ ℓ))‖ ^ 2)
      (widelyUsedAvgChannelGain (totalPathGain ΛRL ΛInter ΛIT) (m + 1) N_I) := by
  refine ⟨⟨fun ℓ ↦ optimalWidelyUsedPhase (unitRowVec (losOutPhase φRL β ℓ))
      (unitColVec (losInPhase φIT α ℓ)),
    norm_sq_widelyUsedChannel_los_optimal ΛRL ΛIT ΛInter φRL φIT α β⟩, ?_⟩
  rintro _ ⟨θ, rfl⟩
  exact norm_sq_widelyUsedChannel_los_le ΛRL ΛIT ΛInter φRL φIT α β θ

end PhaseOptimization

end Papers.arxiv_2410_13089
