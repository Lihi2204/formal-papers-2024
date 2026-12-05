module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Dong, Dongling Wang, "Mittag-Leffler
   stability of complete monotonicity-preserving schemes for time-dependent coefficients
   sub-diffusion equations", arXiv:2407.00893, https://arxiv.org/abs/2407.00893. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00893.Examples

import TauCeti.Analysis.PDE.MaximumPrinciple.Weak

/-!
# Subsection 5.2: 2D Time-Dependent Fractional Diffusion on `(0, 1)^2`

Formalizes Subsection 5.2 (Eq. `\eqref{pde_1}`, Tables 3–4) of Wen Dong and Dongling Wang,
*Mittag-Leffler stability of complete monotonicity-preserving schemes for time-dependent
coefficients sub-diffusion equations*, arXiv:2407.00893, under standard Lean axioms.

## Main declarations

- `unitSquareSourceLp`, `unitSquareSourceLp_ae`, `unitSquareSourceLp_nonneg_ae`,
  `norm_unitSquareSourceLp`: exact $L^2((0, 1)^2)$ spatial element and norm for
  $f(t, x) = t^\beta / (1 + t)^{\alpha + \beta}$.
- `unitSquare_continuous_pde_decay`, `unitSquare_classical_pde_decay`: continuous
  Mittag-Leffler decay $\|u(t)\|_{L^2((0, 1)^2)} \le C / (1 + t^{\alpha + \beta})$ on $(0, 1)^2$.
- `unitSquare_semidiscrete_pde_decay`, `existsUnique_unitSquare_semidiscrete_solution`,
  `unitSquare_exact_semidiscrete_decay`: semi-discrete Mittag-Leffler decay and Lax–Milgram
  existence, uniqueness, and a.e. nonnegativity on $(0, 1)^2$.
- `table3_unitSquare_pde_decay`, `table4_unitSquare_pde_decay`,
  `unitSquare_continuous_pde_witness`: Table 3–4 parameter instantiations and a non-vacuity
  witness on `unitSquareInitialDatum`.
-/

public section

open Bornology Filter InnerProductSpace Laplacian _root_.MeasureTheory
  NumericalAnalysis Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2407_00893

section Subsection52

attribute [local instance] instSeminormedAddCommGroupW1p instNormedSpaceW1p

/-- Exact $L^2((0, 1)^2)$ spatial element for the spatially constant forcing
$f(t, x) = t^\beta / (1 + t)^{\alpha+\beta}$. -/
noncomputable def unitSquareSourceLp (α β t : ℝ) :
    Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
  have _ : IsFiniteMeasure (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 (by rw [volume_unitSquareDomain]; exact ENNReal.one_ne_top)
  MemLp.toLp (fun _ ↦ t ^ β / (t + 1) ^ (α + β)) (memLp_const _)

/-- Almost-everywhere pointwise value of `unitSquareSourceLp`. -/
theorem unitSquareSourceLp_ae (α β t : ℝ) :
    (unitSquareSourceLp α β t : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[volume.restrict unitSquareDomain]
      fun _ ↦ t ^ β / (t + 1) ^ (α + β) := by
  have _ : IsFiniteMeasure (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.2 (by rw [volume_unitSquareDomain]; exact ENNReal.one_ne_top)
  exact MemLp.coeFn_toLp (memLp_const _)

/-- Almost-everywhere nonnegativity of `unitSquareSourceLp` for $t \ge 0$. -/
theorem unitSquareSourceLp_nonneg_ae {α β t : ℝ} (ht : 0 ≤ t) :
    (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict unitSquareDomain]
      (unitSquareSourceLp α β t : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  filter_upwards [unitSquareSourceLp_ae α β t] with x hx
  rw [Pi.zero_apply, hx]
  exact div_nonneg (Real.rpow_nonneg ht β) (Real.rpow_nonneg (by linarith) (α + β))

/-- Exact $L^2((0, 1)^2)$ norm $\|f(t)\|_{L^2((0, 1)^2)} = t^\beta / (t + 1)^{\alpha + \beta}$
for $t \ge 0$. -/
theorem norm_unitSquareSourceLp {α β t : ℝ} (ht : 0 ≤ t) :
    ‖unitSquareSourceLp α β t‖ = t ^ β / (t + 1) ^ (α + β) := by
  have hval_nn : 0 ≤ t ^ β / (t + 1) ^ (α + β) :=
    div_nonneg (Real.rpow_nonneg ht β) (Real.rpow_nonneg (by linarith) (α + β))
  have hsq : ‖unitSquareSourceLp α β t‖ ^ 2 = (t ^ β / (t + 1) ^ (α + β)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    calc ∫ x in unitSquareDomain,
            inner ℝ ((unitSquareSourceLp α β t) x) ((unitSquareSourceLp α β t) x)
        = ∫ _ : EuclideanSpace ℝ (Fin 2) in unitSquareDomain,
            (t ^ β / (t + 1) ^ (α + β)) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [unitSquareSourceLp_ae α β t] with x hx
          rw [hx, RCLike.inner_apply, conj_trivial, sq]
      _ = (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))).real univ *
            (t ^ β / (t + 1) ^ (α + β)) ^ 2 := by
          rw [integral_const, smul_eq_mul]
      _ = (t ^ β / (t + 1) ^ (α + β)) ^ 2 := by
          rw [Measure.real, Measure.restrict_apply_univ, volume_unitSquareDomain,
            ENNReal.toReal_one, one_mul]
  nlinarith [norm_nonneg (unitSquareSourceLp α β t), hval_nn]

private lemma lp_norm_caputo_of_two {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {α T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    {v v' : ℝ → Lp ℝ 2 μ} (hv : HasIntegrableTimeDerivOn v v' 0 T)
    (hv_nn : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)), 0 ≤ᵐ[μ] (v t : X → ℝ)) :
    ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      ‖v t‖ * caputoDeriv α 0 (fun r ↦ ‖v r‖) t ≤
        ∫ x, (v t : X → ℝ) x * (caputoDeriv α 0 v t : Lp ℝ 2 μ) x ∂μ := by
  have aux : ∀ {q : ℝ≥0∞} [Fact (1 ≤ q)], q = ENNReal.ofReal 2 →
      ∀ (v v' : ℝ → Lp ℝ q μ), HasIntegrableTimeDerivOn v v' 0 T →
        (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), 0 ≤ᵐ[μ] (v t : X → ℝ)) →
        ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
          ‖v t‖ * caputoDeriv α 0 (fun r ↦ ‖v r‖) t ≤
            ∫ x, (v t : X → ℝ) x * (caputoDeriv α 0 v t : Lp ℝ q μ) x ∂μ := by
    intro q _ hq v₀ v₀' hv₀ hv₀_nn; subst hq
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
      caputoDeriv_norm_Lp_le_of_nonneg hα0 hα1 hT one_lt_two hv₀ hv₀_nn
  exact aux (by norm_num) v v' hv hv_nn

private lemma lp_norm_mul_discreteCaputo_of_two {X : Type*} [MeasureSpace X] (Ω : Set X)
    (U : ℕ → Lp ℝ 2 (volume.restrict Ω)) {ω : ℕ → ℝ} {α : ℝ} (hω : IsCMPreservingWeights ω α)
    {τ : ℝ} (hτ : 0 < τ) {n : ℕ} (hn : 1 ≤ n)
    (hUn : (0 : X → ℝ) ≤ᵐ[volume.restrict Ω] (U n : X → ℝ)) :
    ‖U n‖ * discreteCaputo ω α τ (fun j ↦ ‖U j‖) n ≤
      ∫ x in Ω, (U n : X → ℝ) x * ⇑(discreteCaputo ω α τ U n) x := by
  have aux : ∀ {q : ℝ≥0∞}, q = ENNReal.ofReal 2 →
      ∀ U' : ℕ → Lp ℝ q (volume.restrict Ω),
        ((0 : X → ℝ) ≤ᵐ[volume.restrict Ω] (U' n : X → ℝ)) →
        ‖U' n‖ * discreteCaputo ω α τ (fun j ↦ ‖U' j‖) n ≤
          ∫ x in Ω, (U' n : X → ℝ) x * ⇑(discreteCaputo ω α τ U' n) x := by
    intro q hq U' hU'; subst hq
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using
      discreteCaputo_lp_norm_ineq Ω one_lt_two U' hω hτ hn hU'
  exact aux (by norm_num) U hUn

/-- Continuous Mittag-Leffler decay for nonnegative weak $H^1_0((0, 1)^2)$ solutions of
$D_t^\alpha u - t^\beta \Delta u = f$: using the exact Poincaré constant $2\pi^2$ on $(0, 1)^2$,
there exists $C > 0$ such that
$\|u(t)\|_{L^2((0, 1)^2)} \le C / (1 + t^{\alpha + \beta})$ for all $t \ge 0$. -/
theorem unitSquare_continuous_pde_decay {α β K : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : -α < β) (hK : 0 < K)
    {u : ℝ → W1p0 volume unitSquareDomain 2}
    {u' f : ℝ → Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))}
    (hu : ∀ T : ℝ, 0 < T →
      HasIntegrableTimeDerivOn (fun t ↦ W1p.value (u t : W1p volume unitSquareDomain 2)) u' 0 T)
    (hu_nn : ∀ t : ℝ, 0 ≤ t →
      (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict unitSquareDomain]
        (W1p.value (u t : W1p volume unitSquareDomain 2) : EuclideanSpace ℝ (Fin 2) → ℝ))
    (hf : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ K * t ^ β / (t + 1) ^ (α + β))
    (h_pde : ∀ T : ℝ, 0 < T → ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      (∫ x in unitSquareDomain, W1p.value (u t : W1p volume unitSquareDomain 2) x *
          (caputoDeriv α 0 (fun r ↦ W1p.value (u r : W1p volume unitSquareDomain 2)) t) x) +
        t ^ β * energyFormH1 (fun _ ↦ 1) 0 0 (u t : W1p volume unitSquareDomain 2)
          (u t : W1p volume unitSquareDomain 2) =
      ∫ x in unitSquareDomain, W1p.value (u t : W1p volume unitSquareDomain 2) x * (f t) x) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ‖W1p.value (u t : W1p volume unitSquareDomain 2)‖ ≤ C / (1 + t ^ (α + β)) := by
  let v : ℝ → Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    fun t ↦ W1p.value (u t : W1p volume unitSquareDomain 2)
  let φ : ℝ → ℝ := fun t ↦ ‖v t‖
  have hφ_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ φ t := fun _ _ ↦ norm_nonneg _
  have hφ_ac : ∀ T : ℝ, 0 < T → AbsolutelyContinuousOnInterval φ 0 T :=
    fun T hT ↦ (hu T hT).norm_absolutelyContinuousOnInterval hT.le
  have h_ineq : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      caputoDeriv α 0 φ t + (2 * π ^ 2) * t ^ β * (φ t) ^ (1 : ℝ) ≤
        K * t ^ β / (t + 1) ^ (α + β) := by
    refine ae_restrict_Ioi_of_forall_Ioo fun T hT ↦ ?_
    have hv_nn_ae : ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
        0 ≤ᵐ[volume.restrict unitSquareDomain] (v t : EuclideanSpace ℝ (Fin 2) → ℝ) := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun t ht ↦ hu_nn t ht.1.le
    filter_upwards [lp_norm_caputo_of_two hα0 hα1 hT (hu T hT) hv_nn_ae, h_pde T hT,
      ae_restrict_mem measurableSet_Ioo] with t ht_lp ht_pde ht_mem
    have ht0 : 0 < t := ht_mem.1
    rw [Real.rpow_one]
    rcases eq_or_lt_of_le (norm_nonneg (v t)) with h0 | hpos
    · have hφ0 : φ t = 0 := h0.symm
      have hsub : uIcc 0 t ⊆ uIcc 0 T := by
        rw [uIcc_of_le ht0.le, uIcc_of_le hT.le]; exact Icc_subset_Icc_right ht_mem.2.le
      have hcap0 := caputoDeriv_nonpos_of_nonneg_of_eq_zero hα0 hα1 ht0
        ((hφ_ac T hT).mono hsub) (fun _ _ ↦ norm_nonneg _) hφ0
      rw [hφ0, mul_zero, add_zero]
      exact hcap0.trans (div_nonneg (mul_nonneg hK.le (Real.rpow_nonneg ht0.le β))
        (Real.rpow_nonneg (by linarith) (α + β)))
    · have hpoinc : (2 * π ^ 2) * t ^ β * ‖v t‖ ^ 2 ≤
          t ^ β * energyFormH1 (fun _ ↦ 1) 0 0 (u t : W1p volume unitSquareDomain 2)
            (u t : W1p volume unitSquareDomain 2) := by
        have h1 := mul_le_mul_of_nonneg_left (unitSquare_poincare (u t))
          (Real.rpow_nonneg ht0.le β)
        exact h1.trans_eq' (by ring)
      have hrhs : ∫ x in unitSquareDomain, (v t) x * (f t) x ≤
          ‖v t‖ * (K * t ^ β / (t + 1) ^ (α + β)) := by
        have hinner : ∫ x in unitSquareDomain, (v t) x * (f t) x = ⟪v t, f t⟫_ℝ := by
          rw [L2.inner_def]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by
            simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _)
        rw [hinner]
        exact (le_abs_self _).trans ((abs_real_inner_le_norm (v t) (f t)).trans
          (mul_le_mul_of_nonneg_left (hf t ht0) (norm_nonneg _)))
      have hcomb : ‖v t‖ * (caputoDeriv α 0 φ t + (2 * π ^ 2) * t ^ β * φ t) ≤
          ‖v t‖ * (K * t ^ β / (t + 1) ^ (α + β)) := by
        dsimp only [φ]
        calc ‖v t‖ * (caputoDeriv α 0 (fun r ↦ ‖v r‖) t + (2 * π ^ 2) * t ^ β * ‖v t‖)
            = ‖v t‖ * caputoDeriv α 0 (fun r ↦ ‖v r‖) t + (2 * π ^ 2) * t ^ β * ‖v t‖ ^ 2 := by
              ring
          _ ≤ (∫ x in unitSquareDomain, (v t) x * (caputoDeriv α 0 v t) x) +
                t ^ β * energyFormH1 (fun _ ↦ 1) 0 0 (u t : W1p volume unitSquareDomain 2)
                  (u t : W1p volume unitSquareDomain 2) :=
              add_le_add ht_lp hpoinc
          _ = ∫ x in unitSquareDomain, (v t) x * (f t) x := ht_pde
          _ ≤ ‖v t‖ * (K * t ^ β / (t + 1) ^ (α + β)) := hrhs
      exact le_of_mul_le_mul_left hcomb hpos
  simpa using nonhomogeneous_fode_upper_ineq hα0 hα1 hβ one_pos (by positivity : 0 < 2 * π ^ 2)
    hK.le hφ_nn hφ_ac h_ineq

/-- Classical $C^2$ formulation of `unitSquare_continuous_pde_decay` with
$\mathcal{N}(w) = -\Delta w$ via Green's first identity
(`TauCeti.PDE.energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul`). -/
theorem unitSquare_classical_pde_decay {α β K : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : -α < β) (hK : 0 < K)
    {u : ℝ → W1p0 volume unitSquareDomain 2}
    {w : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    {u' f : ℝ → Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))}
    (hu : ∀ T : ℝ, 0 < T →
      HasIntegrableTimeDerivOn (fun t ↦ W1p.value (u t : W1p volume unitSquareDomain 2)) u' 0 T)
    (hu_nn : ∀ t : ℝ, 0 ≤ t →
      (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict unitSquareDomain]
        (W1p.value (u t : W1p volume unitSquareDomain 2) : EuclideanSpace ℝ (Fin 2) → ℝ))
    (hw_cd : ∀ t : ℝ, 0 < t → ContDiffOn ℝ 2 (w t) unitSquareDomain)
    (hw_ae : ∀ t : ℝ, 0 < t →
      W1p.value (u t : W1p volume unitSquareDomain 2) =ᵐ[volume.restrict unitSquareDomain] w t)
    (hw_lap : ∀ t : ℝ, 0 < t → MemLp (Δ (w t)) 2 (volume.restrict unitSquareDomain))
    (hf : ∀ t : ℝ, 0 < t → ‖f t‖ ≤ K * t ^ β / (t + 1) ^ (α + β))
    (h_pde : ∀ T : ℝ, 0 < T → ∀ᵐ t ∂(volume.restrict (Ioo 0 T)),
      (∫ x in unitSquareDomain, W1p.value (u t : W1p volume unitSquareDomain 2) x *
          (caputoDeriv α 0 (fun r ↦ W1p.value (u r : W1p volume unitSquareDomain 2)) t) x) +
        t ^ β * (∫ x in unitSquareDomain,
          W1p.value (u t : W1p volume unitSquareDomain 2) x * (-Δ (w t) x)) =
      ∫ x in unitSquareDomain, W1p.value (u t : W1p volume unitSquareDomain 2) x * (f t) x) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ‖W1p.value (u t : W1p volume unitSquareDomain 2)‖ ≤ C / (1 + t ^ (α + β)) := by
  refine unitSquare_continuous_pde_decay hα0 hα1 hβ hK hu hu_nn hf fun T hT ↦ ?_
  filter_upwards [h_pde T hT, ae_restrict_mem measurableSet_Ioo] with t ht ht_mem
  have hgreen := energyFormH1_one_zero_zero_eq_setIntegral_neg_laplacian_mul
    (hw_cd t ht_mem.1) (hw_ae t ht_mem.1) (hw_lap t ht_mem.1) (u t)
  rw [← ht, hgreen]
  congr 2
  exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)

/-- Semi-discrete Mittag-Leffler decay for nonnegative weak $H^1_0((0, 1)^2)$ solutions of
$\mathcal{D}_\tau^\alpha U_n - t_n^\beta \Delta U_n = f_n$ under any $\mathcal{CM}$-preserving
scheme: $\|U_n\|_{L^2((0, 1)^2)} \le C / (1 + t_n^{\alpha + \beta})$ uniformly in $n$ and
$\tau > 0$. -/
theorem unitSquare_semidiscrete_pde_decay {ω : ℕ → ℝ} {α β K : ℝ}
    (hω : IsCMPreservingWeights ω α) (hβ : -α < β) (hK : 0 < K)
    (u₀ : W1p0 volume unitSquareDomain 2) :
    ∃ C > 0, ∀ τ > 0, ∀ (U : ℕ → W1p0 volume unitSquareDomain 2)
        (f : ℕ → Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))),
      U 0 = u₀ →
      (∀ n : ℕ, (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict unitSquareDomain]
        (W1p.value (U n : W1p volume unitSquareDomain 2) : EuclideanSpace ℝ (Fin 2) → ℝ)) →
      (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ K * ((n : ℝ) * τ) ^ β / ((n : ℝ) * τ + 1) ^ (α + β)) →
      (∀ n : ℕ, 1 ≤ n →
        (∫ x in unitSquareDomain, W1p.value (U n : W1p volume unitSquareDomain 2) x *
            ⇑(discreteCaputo ω α τ
              (fun k ↦ W1p.value (U k : W1p volume unitSquareDomain 2)) n) x) +
          ((n : ℝ) * τ) ^ β * energyFormH1 (fun _ ↦ 1) 0 0
            (U n : W1p volume unitSquareDomain 2) (U n : W1p volume unitSquareDomain 2) =
        ∫ x in unitSquareDomain, W1p.value (U n : W1p volume unitSquareDomain 2) x * (f n) x) →
      ∀ n : ℕ, ‖W1p.value (U n : W1p volume unitSquareDomain 2)‖ ≤
        C / (1 + ((n : ℝ) * τ) ^ (α + β)) := by
  obtain ⟨C, hC_pos, hupper⟩ := nonhomogeneous_ml_upper_le hω hβ one_pos
    (by positivity : 0 < 2 * π ^ 2) hK
    (lt_of_lt_of_le zero_lt_one (le_max_right ‖W1p.value (u₀ : W1p volume unitSquareDomain 2)‖ 1))
  refine ⟨C, hC_pos, fun τ hτ U f hU0 hU_nn hf_bd hweak n ↦ ?_⟩
  let v : ℕ → Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    fun k ↦ W1p.value (U k : W1p volume unitSquareDomain 2)
  have h_ineq : ∀ k : ℕ, 1 ≤ k →
      discreteCaputo ω α τ (fun j ↦ ‖v j‖) k + (2 * π ^ 2) * ((k : ℝ) * τ) ^ β * ‖v k‖ ^ (1 : ℝ) ≤
        K * ((k : ℝ) * τ) ^ β / ((k : ℝ) * τ + 1) ^ (α + β) := by
    intro k hk
    have htk_pos : 0 < (k : ℝ) * τ := mul_pos (Nat.cast_pos.mpr hk) hτ
    rw [Real.rpow_one]
    rcases eq_or_lt_of_le (norm_nonneg (v k)) with hzero | hpos
    · have hnorm0 : ‖v k‖ = 0 := hzero.symm
      have hcap_nonpos : discreteCaputo ω α τ (fun j ↦ ‖v j‖) k ≤ 0 := by
        rw [discreteCaputo_eq_delta_add_sum, smul_eq_mul]
        refine mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg hτ.le (-α)) ?_
        have h2 : ∑ j ∈ Finset.range k, ω j • ‖v (k - j)‖ ≤ 0 := by
          rw [Finset.sum_range_eq_add_Ico _ hk, Nat.sub_zero, smul_eq_mul, hnorm0, mul_zero,
            zero_add]
          exact Finset.sum_nonpos fun j hj ↦ mul_nonpos_of_nonpos_of_nonneg
            (hω.wk_neg j (Finset.mem_Ico.mp hj).1).le (norm_nonneg (v (k - j)))
        have h1 : discreteCaputoDelta ω k • ‖v 0‖ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (hω.discreteCaputoDelta_neg hk).le (norm_nonneg (v 0))
        linarith
      rw [hnorm0, mul_zero, add_zero]
      exact hcap_nonpos.trans (div_nonneg (mul_nonneg hK.le (Real.rpow_nonneg htk_pos.le β))
        (Real.rpow_nonneg (by linarith) (α + β)))
    · have hcap_lp : ‖v k‖ * discreteCaputo ω α τ (fun j ↦ ‖v j‖) k ≤
          ∫ x in unitSquareDomain, (v k) x * ⇑(discreteCaputo ω α τ v k) x :=
        lp_norm_mul_discreteCaputo_of_two
          (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) v hω hτ hk (hU_nn k)
      have hpoinc : (2 * π ^ 2) * ((k : ℝ) * τ) ^ β * ‖v k‖ ^ 2 ≤
          ((k : ℝ) * τ) ^ β * energyFormH1 (fun _ ↦ 1) 0 0 (U k : W1p volume unitSquareDomain 2)
            (U k : W1p volume unitSquareDomain 2) :=
        (mul_le_mul_of_nonneg_left (unitSquare_poincare (U k))
          (Real.rpow_nonneg htk_pos.le β)).trans_eq' (by ring)
      have hrhs : ∫ x in unitSquareDomain, (v k) x * (f k) x ≤
          ‖v k‖ * (K * ((k : ℝ) * τ) ^ β / ((k : ℝ) * τ + 1) ^ (α + β)) := by
        have hinner : ∫ x in unitSquareDomain, (v k) x * (f k) x = ⟪v k, f k⟫_ℝ := by
          rw [L2.inner_def]
          exact integral_congr_ae (ae_of_all _ fun x ↦ by
            simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _)
        rw [hinner]
        exact (le_abs_self _).trans ((abs_real_inner_le_norm (v k) (f k)).trans
          (mul_le_mul_of_nonneg_left (hf_bd k hk) (norm_nonneg _)))
      have hsum_le :
          ‖v k‖ * discreteCaputo ω α τ (fun j ↦ ‖v j‖) k +
            (2 * π ^ 2) * ((k : ℝ) * τ) ^ β * ‖v k‖ ^ 2 ≤
          (∫ x in unitSquareDomain, (v k) x * ⇑(discreteCaputo ω α τ v k) x) +
            ((k : ℝ) * τ) ^ β * energyFormH1 (fun _ ↦ 1) 0 0
              (U k : W1p volume unitSquareDomain 2) (U k : W1p volume unitSquareDomain 2) :=
        add_le_add hcap_lp hpoinc
      have hcomb : ‖v k‖ * (discreteCaputo ω α τ (fun j ↦ ‖v j‖) k +
            (2 * π ^ 2) * ((k : ℝ) * τ) ^ β * ‖v k‖) ≤
          ‖v k‖ * (K * ((k : ℝ) * τ) ^ β / ((k : ℝ) * τ + 1) ^ (α + β)) := by
        have hmul_eq : ‖v k‖ * (discreteCaputo ω α τ (fun j ↦ ‖v j‖) k +
              (2 * π ^ 2) * ((k : ℝ) * τ) ^ β * ‖v k‖) =
            ‖v k‖ * discreteCaputo ω α τ (fun j ↦ ‖v j‖) k +
              (2 * π ^ 2) * ((k : ℝ) * τ) ^ β * ‖v k‖ ^ 2 := by ring
        rw [hmul_eq]
        exact hsum_le.trans ((hweak k hk).trans_le hrhs)
      exact le_of_mul_le_mul_left hcomb hpos
  simpa only [div_one] using hupper τ hτ (fun k ↦ ‖v k‖)
    (by dsimp only [v]; rw [hU0]; exact le_max_left _ _)
    (fun k ↦ norm_nonneg _) h_ineq n

private lemma isWeakSolution_neg {μ : Measure (EuclideanSpace ℝ (Fin 2))} [μ.IsAddHaarMeasure]
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))} {σ : ℝ} {f : Lp ℝ 2 (μ.restrict Ω)}
    {u : W1p0 μ Ω 2} (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ σ) f u) :
    IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ σ) (-f) (-u) := by
  rw [isWeakSolutionDirichlet_iff] at hu ⊢
  intro ψ
  have hcoe : ((-u : W1p0 μ Ω 2) : W1p μ Ω 2) = -(u : W1p μ Ω 2) := rfl
  rw [hcoe, energyFormH1_neg_left, hu ψ, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_neg f] with x hx
  rw [hx, Pi.neg_apply, neg_mul]

section EllipticStep
attribute [local instance] W1p0.instNormedAddCommGroup

private noncomputable def boundedDomainEllipticStep
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {σ : ℝ} (hσ : 0 ≤ σ) (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    {u : W1p0 volume Ω 2 //
      IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ σ) g u ∧
      ((0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict Ω] g →
        (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict Ω]
          W1p.value (u : W1p volume Ω 2))} := by
  let hlap := exists_isCoercive_laplacian_of_isBounded (n := 1) hbdd
  let cσ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x + σ
  have hcσ : cσ = fun _ ↦ σ := funext fun x ↦ by simp [cσ]
  have hcoeff : MemLp (fun x ↦ energyIntegrand ((fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) x)
      ((0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) x) (cσ x)) ⊤
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    memLp_energyIntegrand_mass_add_const hlap.1 σ
  have hcoercive : IsCoercive (energyFormH1L0 hcoeff) :=
    isCoercive_energyFormH1L0_add_nonneg_const hσ hlap.1 hlap.2
  let u := weakSolutionDirichlet hcoeff hcoercive g
  have hu0 : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 cσ g u :=
    isWeakSolutionDirichlet_weakSolutionDirichlet hcoeff hcoercive g
  have hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ σ) g u := by rwa [← hcσ]
  refine ⟨u, hu, fun hg ↦ ?_⟩
  obtain ⟨C, hC, hlow⟩ := hcoercive
  have hlow' : ∀ w : W1p0 volume Ω 2,
      C * ‖w‖ ^ 2 ≤ energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ σ)
        (w : W1p volume Ω 2) (w : W1p volume Ω 2) := fun w ↦ by
    have hw := hlow w; rw [energyFormH1L0_apply, hcσ] at hw; linarith
  have hneg_le : ∀ᵐ x ∂volume.restrict Ω, (-g : Lp ℝ 2 _) x ≤ 0 := by
    filter_upwards [hg, Lp.coeFn_neg g] with x hxg hneg
    rw [hneg, Pi.neg_apply]; exact neg_nonpos.mpr hxg
  have hnonpos := (isWeakSolution_neg hu).value_nonpos_of_energy_bound hC hlow' hneg_le
  have hval_neg :
      W1p.value ((-u : W1p0 volume Ω 2) : W1p volume Ω 2) =
        -W1p.value (u : W1p volume Ω 2) := by
    rw [← W1p.valueL_apply, Submodule.coe_neg, map_neg, W1p.valueL_apply]
  filter_upwards [hnonpos, Lp.coeFn_neg (W1p.value (u : W1p volume Ω 2))] with x hx hfn
  rw [hval_neg, hfn, Pi.neg_apply] at hx
  exact neg_nonpos.mp hx

end EllipticStep

private lemma finset_sum_le_zero_ae {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ι : Type*} (s : Finset ι) (g : ι → Lp ℝ 2 μ)
    (hg : ∀ i ∈ s, (g i : X → ℝ) ≤ᵐ[μ] 0) :
    ((∑ i ∈ s, g i : Lp ℝ 2 μ) : X → ℝ) ≤ᵐ[μ] 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    rw [hx]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hgi := hg i (Finset.mem_insert_self i s)
    have hrest := ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    filter_upwards [Lp.coeFn_add (g i) (∑ j ∈ s, g j), hgi, hrest] with x hadd h1 h2
    rw [hadd, Pi.add_apply]
    exact add_nonpos h1 h2

private lemma boundedDomainEllipticStep_unique
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {σ : ℝ} (hσ : 0 ≤ σ)
    {g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))}
    {u v : W1p0 volume Ω 2}
    (hu : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ σ) g u)
    (hv : IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ σ) g v) : u = v := by
  let hlap := exists_isCoercive_laplacian_of_isBounded (n := 1) hbdd
  let cσ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x + σ
  have hcσ : cσ = fun _ ↦ σ := funext fun x ↦ by simp [cσ]
  have hcoeff := memLp_energyIntegrand_mass_add_const hlap.1 σ
  have hcoercive := isCoercive_energyFormH1L0_add_nonneg_const hσ hlap.1 hlap.2
  rw [← hcσ] at hu hv
  exact (eq_weakSolutionDirichlet hcoeff hcoercive hu).trans
    (eq_weakSolutionDirichlet hcoeff hcoercive hv).symm

private lemma setIntegral_mul_value_eq_inner
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (a : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (ψ : W1p0 volume Ω 2) :
    ∫ x in Ω, a x * W1p.value (ψ : W1p volume Ω 2) x =
      ⟪a, W1p.value (ψ : W1p volume Ω 2)⟫_ℝ := by
  rw [L2.inner_def]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    simp only [RCLike.inner_apply, conj_trivial]; exact mul_comm _ _)

private lemma inner_step_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t d w₀ : ℝ) (v₀ vu S vψ : E) :
    ⟪t • (d • v₀ + w₀ • vu + S), vψ⟫_ℝ =
      t * w₀ * ⟪vu, vψ⟫_ℝ + ⟪t • (d • v₀ + S), vψ⟫_ℝ := by
  have h : t • (d • v₀ + w₀ • vu + S) = (t * w₀) • vu + t • (d • v₀ + S) := by
    rw [smul_add, smul_add, smul_add, smul_smul]; module
  rw [h, inner_add_left, real_inner_smul_left]

private lemma mul_inner_rhs_cancel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a : ℝ} (ha : a ≠ 0) (f_n hist vψ : E) :
    a * ⟪a⁻¹ • (f_n - hist), vψ⟫_ℝ = ⟪f_n, vψ⟫_ℝ - ⟪hist, vψ⟫_ℝ := by
  rw [real_inner_smul_left, inner_sub_left, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]

private lemma mul_add_eq_iff_eq_add {a E₀ σ I_u I_rhs k I_f I_hist : ℝ} (ha : a ≠ 0)
    (hσ : a * σ = k) (hrhs : a * I_rhs = I_f - I_hist) :
    E₀ + σ * I_u = I_rhs ↔ (k * I_u + I_hist) + a * E₀ = I_f := by
  rw [← mul_right_inj' ha, mul_add, ← mul_assoc, hσ, hrhs]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private noncomputable def semidiscreteStepRhs
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (ω : ℕ → ℝ) (α β τ : ℝ) {n : ℕ}
    (v₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (prev : Fin (n + 1) → W1p0 volume Ω 2)
    (f_n : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
  let tn := ((n + 1 : ℕ) : ℝ) * τ
  (tn ^ β)⁻¹ • (f_n - τ ^ (-α) • (discreteCaputoDelta ω (n + 1) • v₀ +
    ∑ k : Fin n, ω (k.1 + 1) •
      W1p.value ((prev ⟨n - k.1, by omega⟩) : W1p volume Ω 2)))

private lemma semidiscreteStepRhs_def
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (ω : ℕ → ℝ) (α β τ : ℝ) {n : ℕ}
    (v₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (prev : Fin (n + 1) → W1p0 volume Ω 2)
    (f_n : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    semidiscreteStepRhs ω α β τ v₀ prev f_n =
      ((((n + 1 : ℕ) : ℝ) * τ) ^ β)⁻¹ • (f_n - τ ^ (-α) • (discreteCaputoDelta ω (n + 1) • v₀ +
        ∑ k : Fin n, ω (k.1 + 1) •
          W1p.value ((prev ⟨n - k.1, by omega⟩) : W1p volume Ω 2))) :=
  rfl

private lemma semidiscrete_step_iff {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    (ω : ℕ → ℝ) {α β τ : ℝ} (hτ : 0 < τ) {n : ℕ}
    (v₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (prev : Fin (n + 1) → W1p0 volume Ω 2)
    (f_n : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (u : W1p0 volume Ω 2) :
    let tn := ((n + 1 : ℕ) : ℝ) * τ
    let σ := ω 0 / (τ ^ α * tn ^ β)
    IsWeakSolutionDirichlet (fun _ ↦ 1) 0 (fun _ ↦ σ)
        (semidiscreteStepRhs ω α β τ v₀ prev f_n) u ↔
      ∀ ψ : W1p0 volume Ω 2,
        (∫ x in Ω,
            (τ ^ (-α) • (discreteCaputoDelta ω (n + 1) • v₀ +
              ω 0 • W1p.value (u : W1p volume Ω 2) +
              ∑ k : Fin n, ω (k.1 + 1) •
                W1p.value ((prev ⟨n - k.1, by omega⟩) : W1p volume Ω 2))) x *
              W1p.value (ψ : W1p volume Ω 2) x) +
          tn ^ β * energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2)
            (ψ : W1p volume Ω 2) =
        ∫ x in Ω, (f_n) x * W1p.value (ψ : W1p volume Ω 2) x := by
  intro tn σ
  have htn_pos : 0 < tn := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hτ
  have htnβ_pos : 0 < tn ^ β := Real.rpow_pos_of_pos htn_pos β
  have hlap := (exists_isCoercive_laplacian_of_isBounded (n := 1) hbdd).1
  have hσ_eq : tn ^ β * σ = τ ^ (-α) * ω 0 := by
    dsimp only [σ]; rw [Real.rpow_neg hτ.le α]; field_simp [htnβ_pos.ne']
  have hc0 : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (0 : EuclideanSpace ℝ (Fin 2) → ℝ) x + σ) =
      fun _ ↦ σ := funext fun _ ↦ zero_add σ
  rw [isWeakSolutionDirichlet_iff]
  refine forall_congr' fun ψ ↦ ?_
  have hmass : energyFormH1 (fun _ ↦ 1) 0 (fun _ ↦ σ)
      (u : W1p volume Ω 2) (ψ : W1p volume Ω 2) =
    energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Ω 2) (ψ : W1p volume Ω 2) +
      σ * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (ψ : W1p volume Ω 2)⟫_ℝ := by
    simpa only [hc0] using energyFormH1_add_const_potential hlap σ
      (u : W1p volume Ω 2) (ψ : W1p volume Ω 2)
  have hcap_eq :
      (∫ x in Ω,
          (τ ^ (-α) • (discreteCaputoDelta ω (n + 1) • v₀ +
            ω 0 • W1p.value (u : W1p volume Ω 2) +
            ∑ k : Fin n, ω (k.1 + 1) •
              W1p.value ((prev ⟨n - k.1, by omega⟩) : W1p volume Ω 2))) x *
            W1p.value (ψ : W1p volume Ω 2) x) =
      τ ^ (-α) * ω 0 * ⟪W1p.value (u : W1p volume Ω 2), W1p.value (ψ : W1p volume Ω 2)⟫_ℝ +
        ⟪τ ^ (-α) • (discreteCaputoDelta ω (n + 1) • v₀ +
          ∑ k : Fin n, ω (k.1 + 1) •
            W1p.value ((prev ⟨n - k.1, by omega⟩) : W1p volume Ω 2)),
          W1p.value (ψ : W1p volume Ω 2)⟫_ℝ :=
    (setIntegral_mul_value_eq_inner _ ψ).trans
      (inner_step_add (τ ^ (-α)) (discreteCaputoDelta ω (n + 1)) (ω 0) v₀
        (W1p.value (u : W1p volume Ω 2)) _ (W1p.value (ψ : W1p volume Ω 2)))
  have hrhs_eq : tn ^ β *
      ⟪semidiscreteStepRhs ω α β τ v₀ prev f_n, W1p.value (ψ : W1p volume Ω 2)⟫_ℝ =
      ⟪f_n, W1p.value (ψ : W1p volume Ω 2)⟫_ℝ -
        ⟪τ ^ (-α) • (discreteCaputoDelta ω (n + 1) • v₀ +
          ∑ k : Fin n, ω (k.1 + 1) •
            W1p.value ((prev ⟨n - k.1, by omega⟩) : W1p volume Ω 2)),
          W1p.value (ψ : W1p volume Ω 2)⟫_ℝ := by
    rw [semidiscreteStepRhs_def]
    exact mul_inner_rhs_cancel htnβ_pos.ne' f_n _ _
  have hI_rhs := setIntegral_mul_value_eq_inner (semidiscreteStepRhs ω α β τ v₀ prev f_n) ψ
  have hI_fn := setIntegral_mul_value_eq_inner f_n ψ
  exact (iff_of_eq (congrArg₂ (· = ·) hmass hI_rhs)).trans
    ((mul_add_eq_iff_eq_add htnβ_pos.ne' hσ_eq hrhs_eq).trans
      (iff_of_eq (congrArg₂ (· = ·) (congrArg₂ (· + ·) hcap_eq.symm rfl) hI_fn.symm)))

private lemma discreteCaputo_eq_step_form {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : ℕ → ℝ) (α τ : ℝ) (v : ℕ → E) (n : ℕ) :
    discreteCaputo ω α τ v (n + 1) =
      τ ^ (-α) • (discreteCaputoDelta ω (n + 1) • v 0 + ω 0 • v (n + 1) +
        ∑ k : Fin n, ω (k.1 + 1) • v (n - k.1)) := by
  rw [discreteCaputo_eq_delta_add_sum, Finset.sum_range_succ', Nat.sub_zero,
    Fin.sum_univ_eq_sum_range (fun k ↦ ω (k + 1) • v (n - k)) n]
  simp only [Nat.succ_sub_succ_eq_sub]; abel_nf

private lemma boundedDomain_semidiscrete_step_rhs_nonneg_ae
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {ω : ℕ → ℝ} {α β τ : ℝ}
    (hω : IsCMPreservingWeights ω α) (hτ : 0 < τ) {m : ℕ}
    (v₀ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (hv₀ : (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict Ω] v₀)
    (src : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (hsrc : (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict Ω] src)
    (prev : Fin (m + 1) → W1p0 volume Ω 2)
    (hprev : ∀ i : Fin (m + 1),
      (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict Ω]
        W1p.value ((prev i : W1p0 volume Ω 2) : W1p volume Ω 2)) :
    (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict Ω]
      (semidiscreteStepRhs ω α β τ v₀ prev src : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  have hm_pos : 0 < m + 1 := Nat.succ_pos m
  have htn_pos : 0 < ((m + 1 : ℕ) : ℝ) * τ := mul_pos (Nat.cast_pos.mpr hm_pos) hτ
  let sumTerm : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    ∑ k : Fin m, ω (k.1 + 1) •
      W1p.value ((prev ⟨m - k.1, by omega⟩) : W1p volume Ω 2)
  let histTerm : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))) :=
    discreteCaputoDelta ω (m + 1) • v₀ + sumTerm
  have hsum_nonpos :
      (sumTerm : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict Ω] 0 := by
    refine finset_sum_le_zero_ae Finset.univ _ fun k _ ↦ ?_
    have hnn := hprev ⟨m - k.1, by omega⟩
    filter_upwards [Lp.coeFn_smul (ω (k.1 + 1))
      (W1p.value ((prev ⟨m - k.1, by omega⟩) : W1p volume Ω 2)), hnn] with x h1 h2
    rw [Pi.zero_apply] at h2 ⊢
    rw [h1, Pi.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (hω.wk_neg (k.1 + 1) (by omega)).le h2
  have hdelta_nonpos : ((discreteCaputoDelta ω (m + 1) • v₀ :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
          EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [Lp.coeFn_smul (discreteCaputoDelta ω (m + 1)) v₀, hv₀] with x h1 h2
    rw [Pi.zero_apply] at h2 ⊢
    rw [h1, Pi.smul_apply, smul_eq_mul]
    exact mul_nonpos_of_nonpos_of_nonneg (hω.discreteCaputoDelta_neg hm_pos).le h2
  have hhist : (histTerm : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [Lp.coeFn_add (discreteCaputoDelta ω (m + 1) • v₀) sumTerm,
      hdelta_nonpos, hsum_nonpos] with x hadd h1 h2
    rw [hadd, Pi.add_apply]; exact add_nonpos h1 h2
  rw [semidiscreteStepRhs_def]
  filter_upwards
    [Lp.coeFn_smul ((((m + 1 : ℕ) : ℝ) * τ) ^ β)⁻¹ (src - τ ^ (-α) • histTerm),
    Lp.coeFn_sub src (τ ^ (-α) • histTerm),
    Lp.coeFn_smul (τ ^ (-α)) histTerm, hsrc, hhist] with x h1 h2 h3 h4 h5
  rw [Pi.zero_apply] at h4 h5 ⊢
  rw [h1, Pi.smul_apply, smul_eq_mul, h2, Pi.sub_apply, h3, Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (Real.rpow_nonneg htn_pos.le β))
    (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos
      (Real.rpow_nonneg hτ.le (-α)) h5).trans h4))

private noncomputable def boundedDomainSemidiscreteStep
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {ω : ℕ → ℝ} (α β τ : ℝ)
    (hω : IsCMPreservingWeights ω α) (hτ : 0 < τ)
    (u₀ : W1p0 volume Ω 2)
    (f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (n : ℕ) (prev : Fin n → W1p0 volume Ω 2) : W1p0 volume Ω 2 :=
  match n, prev with
  | 0, _ => u₀
  | m + 1, prev =>
    let tn := ((m + 1 : ℕ) : ℝ) * τ
    let rhs := semidiscreteStepRhs ω α β τ (W1p.value (u₀ : W1p volume Ω 2)) prev (f tn)
    (boundedDomainEllipticStep hbdd (div_nonneg hω.w0_pos.le (mul_nonneg (Real.rpow_nonneg hτ.le α)
      (Real.rpow_nonneg (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) hτ).le β))) rhs).1

private noncomputable def boundedDomainSemidiscreteSeq
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {ω : ℕ → ℝ} (α β τ : ℝ)
    (hω : IsCMPreservingWeights ω α) (hτ : 0 < τ)
    (u₀ : W1p0 volume Ω 2)
    (f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (n : ℕ) : W1p0 volume Ω 2 :=
  Nat.strongRecOn (motive := fun _ ↦ W1p0 volume Ω 2) n
    fun m rec ↦ boundedDomainSemidiscreteStep hbdd α β τ hω hτ u₀ f m fun i ↦ rec i.1 i.2

private lemma boundedDomainSemidiscreteSeq_zero
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {ω : ℕ → ℝ} (α β τ : ℝ)
    (hω : IsCMPreservingWeights ω α) (hτ : 0 < τ)
    (u₀ : W1p0 volume Ω 2)
    (f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
    boundedDomainSemidiscreteSeq hbdd α β τ hω hτ u₀ f 0 = u₀ := by
  unfold boundedDomainSemidiscreteSeq
  rw [Nat.strongRecOn_eq]
  rfl

private lemma boundedDomainSemidiscreteSeq_succ
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {ω : ℕ → ℝ} (α β τ : ℝ)
    (hω : IsCMPreservingWeights ω α) (hτ : 0 < τ)
    (u₀ : W1p0 volume Ω 2)
    (f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (m : ℕ) :
    boundedDomainSemidiscreteSeq hbdd α β τ hω hτ u₀ f (m + 1) =
      (boundedDomainEllipticStep hbdd
        (div_nonneg hω.w0_pos.le (mul_nonneg (Real.rpow_nonneg hτ.le α)
          (Real.rpow_nonneg (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) hτ).le β)))
        (semidiscreteStepRhs ω α β τ (W1p.value (u₀ : W1p volume Ω 2))
          (fun i : Fin (m + 1) ↦ boundedDomainSemidiscreteSeq hbdd α β τ hω hτ u₀ f i.1)
          (f (((m + 1 : ℕ) : ℝ) * τ)))).1 := by
  unfold boundedDomainSemidiscreteSeq
  rw [Nat.strongRecOn_eq]
  rfl

private lemma discreteCaputo_step_eq_init
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (ω : ℕ → ℝ) (α τ : ℝ) (U : ℕ → W1p0 volume Ω 2) (u₀ : W1p0 volume Ω 2)
    (hU0 : U 0 = u₀) (m : ℕ) :
    discreteCaputo ω α τ (fun k ↦ W1p.value (U k : W1p volume Ω 2)) (m + 1) =
      τ ^ (-α) • (discreteCaputoDelta ω (m + 1) • W1p.value (u₀ : W1p volume Ω 2) +
        ω 0 • W1p.value (U (m + 1) : W1p volume Ω 2) +
        ∑ k : Fin m, ω (k.1 + 1) • W1p.value (U (m - k.1) : W1p volume Ω 2)) := by
  have h := discreteCaputo_eq_step_form ω α τ (fun k ↦ W1p.value (U k : W1p volume Ω 2)) m
  have h0 : W1p.value (U 0 : W1p volume Ω 2) = W1p.value (u₀ : W1p volume Ω 2) :=
    congrArg (fun x : W1p0 volume Ω 2 ↦ W1p.value (x : W1p volume Ω 2)) hU0
  exact h.trans (congrArg (fun v ↦ τ ^ (-α) • (discreteCaputoDelta ω (m + 1) • v +
    ω 0 • W1p.value (U (m + 1) : W1p volume Ω 2) +
    ∑ k : Fin m, ω (k.1 + 1) • W1p.value (U (m - k.1) : W1p volume Ω 2))) h0)

private lemma weak_lhs_eq_of_caputo_eq
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    {u₁ u₂ : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))}
    (hu : u₁ = u₂) (c : ℝ) (ψ : W1p0 volume Ω 2) :
    (∫ x in Ω, (u₁ : EuclideanSpace ℝ (Fin 2) → ℝ) x * W1p.value (ψ : W1p volume Ω 2) x) + c =
    (∫ x in Ω, (u₂ : EuclideanSpace ℝ (Fin 2) → ℝ) x * W1p.value (ψ : W1p volume Ω 2) x) + c := by
  subst hu; rfl

private lemma boundedDomainSemidiscreteSeq_spec
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {ω : ℕ → ℝ} {α β τ : ℝ}
    (hω : IsCMPreservingWeights ω α) (hτ : 0 < τ)
    (u₀ : W1p0 volume Ω 2)
    (hu₀_nn : (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict Ω]
      W1p.value (u₀ : W1p volume Ω 2))
    (f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (hf_nn : ∀ t : ℝ, 0 ≤ t → (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict Ω] f t) :
    let U := boundedDomainSemidiscreteSeq hbdd α β τ hω hτ u₀ f
    U 0 = u₀ ∧
    (∀ n : ℕ, (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict Ω]
      W1p.value (U n : W1p volume Ω 2)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ ψ : W1p0 volume Ω 2,
      (∫ x in Ω,
          ⇑(discreteCaputo ω α τ (fun k ↦ W1p.value (U k : W1p volume Ω 2)) n) x *
            W1p.value (ψ : W1p volume Ω 2) x) +
        ((n : ℝ) * τ) ^ β * energyFormH1 (fun _ ↦ 1) 0 0
          (U n : W1p volume Ω 2) (ψ : W1p volume Ω 2) =
      ∫ x in Ω,
        (f ((n : ℝ) * τ)) x * W1p.value (ψ : W1p volume Ω 2) x) := by
  intro U
  have hU0 : U 0 = u₀ := boundedDomainSemidiscreteSeq_zero hbdd α β τ hω hτ u₀ f
  have hU_step := boundedDomainSemidiscreteSeq_succ hbdd α β τ hω hτ u₀ f
  have hU_prop : ∀ n : ℕ,
      (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict Ω]
        W1p.value (U n : W1p volume Ω 2) ∧
      (1 ≤ n → ∀ ψ : W1p0 volume Ω 2,
        (∫ x in Ω,
            ⇑(discreteCaputo ω α τ (fun k ↦ W1p.value (U k : W1p volume Ω 2)) n) x *
              W1p.value (ψ : W1p volume Ω 2) x) +
          ((n : ℝ) * τ) ^ β * energyFormH1 (fun _ ↦ 1) 0 0
            (U n : W1p volume Ω 2) (ψ : W1p volume Ω 2) =
        ∫ x in Ω,
          (f ((n : ℝ) * τ)) x * W1p.value (ψ : W1p volume Ω 2) x) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | m
      · exact ⟨hU0.symm ▸ hu₀_nn, fun h1 ↦ by omega⟩
      · have hm_pos : 0 < m + 1 := Nat.succ_pos m
        have htn_pos : 0 < ((m + 1 : ℕ) : ℝ) * τ := mul_pos (Nat.cast_pos.mpr hm_pos) hτ
        have hσ_nn : 0 ≤ ω 0 / (τ ^ α * (((m + 1 : ℕ) : ℝ) * τ) ^ β) :=
          div_nonneg hω.w0_pos.le (mul_nonneg (Real.rpow_nonneg hτ.le α)
            (Real.rpow_nonneg htn_pos.le β))
        have hrhs_nn : (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict Ω]
            (semidiscreteStepRhs ω α β τ (W1p.value (u₀ : W1p volume Ω 2))
              (fun i : Fin (m + 1) ↦ U i.1) (f (((m + 1 : ℕ) : ℝ) * τ)) :
                EuclideanSpace ℝ (Fin 2) → ℝ) :=
          boundedDomain_semidiscrete_step_rhs_nonneg_ae hω hτ
            (W1p.value (u₀ : W1p volume Ω 2)) hu₀_nn
            (f (((m + 1 : ℕ) : ℝ) * τ)) (hf_nn _ htn_pos.le)
            (fun i : Fin (m + 1) ↦ U i.1) fun i ↦ (ih i.1 i.2).1
        have hstep_eq : U (m + 1) =
            (boundedDomainEllipticStep hbdd hσ_nn
              (semidiscreteStepRhs ω α β τ (W1p.value (u₀ : W1p volume Ω 2))
                (fun i : Fin (m + 1) ↦ U i.1) (f (((m + 1 : ℕ) : ℝ) * τ)))).1 :=
          hU_step m
        have hspec := (boundedDomainEllipticStep hbdd hσ_nn
          (semidiscreteStepRhs ω α β τ (W1p.value (u₀ : W1p volume Ω 2))
            (fun i : Fin (m + 1) ↦ U i.1) (f (((m + 1 : ℕ) : ℝ) * τ)))).2
        have hweak_sol : IsWeakSolutionDirichlet (fun _ ↦ 1) 0
            (fun _ ↦ ω 0 / (τ ^ α * (((m + 1 : ℕ) : ℝ) * τ) ^ β))
            (semidiscreteStepRhs ω α β τ (W1p.value (u₀ : W1p volume Ω 2))
              (fun i : Fin (m + 1) ↦ U i.1) (f (((m + 1 : ℕ) : ℝ) * τ)))
            (U (m + 1)) := by
          rw [hstep_eq]; exact hspec.1
        have hnn_sol : (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict Ω]
            W1p.value (U (m + 1) : W1p volume Ω 2) := by
          rw [hstep_eq]; exact hspec.2 hrhs_nn
        have hweak := (semidiscrete_step_iff hbdd ω hτ (W1p.value (u₀ : W1p volume Ω 2))
          (fun i : Fin (m + 1) ↦ U i.1) (f (((m + 1 : ℕ) : ℝ) * τ)) (U (m + 1))).mp hweak_sol
        have hcap := discreteCaputo_step_eq_init ω α τ U u₀ hU0 m
        exact ⟨hnn_sol, fun _ ψ ↦ (weak_lhs_eq_of_caputo_eq hcap _ ψ).trans (hweak ψ)⟩
  exact ⟨hU0, fun n ↦ (hU_prop n).1, fun n hn ↦ (hU_prop n).2 hn⟩

private lemma boundedDomainSemidiscreteSeq_unique
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {ω : ℕ → ℝ} {α β τ : ℝ}
    (hω : IsCMPreservingWeights ω α) (hτ : 0 < τ)
    (u₀ : W1p0 volume Ω 2)
    (f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    {U V : ℕ → W1p0 volume Ω 2}
    (hU0 : U 0 = u₀)
    (hU_weak : ∀ n : ℕ, 1 ≤ n → ∀ ψ : W1p0 volume Ω 2,
      (∫ x in Ω,
          ⇑(discreteCaputo ω α τ (fun k ↦ W1p.value (U k : W1p volume Ω 2)) n) x *
            W1p.value (ψ : W1p volume Ω 2) x) +
        ((n : ℝ) * τ) ^ β * energyFormH1 (fun _ ↦ 1) 0 0
          (U n : W1p volume Ω 2) (ψ : W1p volume Ω 2) =
      ∫ x in Ω,
        (f ((n : ℝ) * τ)) x * W1p.value (ψ : W1p volume Ω 2) x)
    (hV0 : V 0 = u₀)
    (hV_weak : ∀ n : ℕ, 1 ≤ n → ∀ ψ : W1p0 volume Ω 2,
      (∫ x in Ω,
          ⇑(discreteCaputo ω α τ (fun k ↦ W1p.value (V k : W1p volume Ω 2)) n) x *
            W1p.value (ψ : W1p volume Ω 2) x) +
        ((n : ℝ) * τ) ^ β * energyFormH1 (fun _ ↦ 1) 0 0
          (V n : W1p volume Ω 2) (ψ : W1p volume Ω 2) =
      ∫ x in Ω,
        (f ((n : ℝ) * τ)) x * W1p.value (ψ : W1p volume Ω 2) x) :
    V = U := by
  funext n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [hV0, hU0]
    · have hm_pos : 0 < m + 1 := Nat.succ_pos m
      have htn_pos : 0 < ((m + 1 : ℕ) : ℝ) * τ := mul_pos (Nat.cast_pos.mpr hm_pos) hτ
      have hσ_nn : 0 ≤ ω 0 / (τ ^ α * (((m + 1 : ℕ) : ℝ) * τ) ^ β) :=
        div_nonneg hω.w0_pos.le (mul_nonneg (Real.rpow_nonneg hτ.le α)
          (Real.rpow_nonneg htn_pos.le β))
      have hcapU := discreteCaputo_step_eq_init ω α τ U u₀ hU0 m
      have hcapV := discreteCaputo_step_eq_init ω α τ V u₀ hV0 m
      have hsum_eq :
          (∑ k : Fin m, ω (k.1 + 1) •
            W1p.value (V (m - k.1) : W1p volume Ω 2)) =
          ∑ k : Fin m, ω (k.1 + 1) •
            W1p.value (((fun i : Fin (m + 1) ↦ U i.1) ⟨m - k.1, by omega⟩) :
              W1p volume Ω 2) :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [ih (m - k.1) (by omega)]
      rw [hsum_eq] at hcapV
      have hU_sol : IsWeakSolutionDirichlet (fun _ ↦ 1) 0
          (fun _ ↦ ω 0 / (τ ^ α * (((m + 1 : ℕ) : ℝ) * τ) ^ β))
          (semidiscreteStepRhs ω α β τ (W1p.value (u₀ : W1p volume Ω 2))
            (fun i : Fin (m + 1) ↦ U i.1) (f (((m + 1 : ℕ) : ℝ) * τ)))
          (U (m + 1)) :=
        (semidiscrete_step_iff hbdd ω hτ (W1p.value (u₀ : W1p volume Ω 2))
          (fun i : Fin (m + 1) ↦ U i.1) (f (((m + 1 : ℕ) : ℝ) * τ)) (U (m + 1))).mpr
          fun ψ ↦ (weak_lhs_eq_of_caputo_eq hcapU _ ψ).symm.trans (hU_weak (m + 1) hm_pos ψ)
      have hV_sol : IsWeakSolutionDirichlet (fun _ ↦ 1) 0
          (fun _ ↦ ω 0 / (τ ^ α * (((m + 1 : ℕ) : ℝ) * τ) ^ β))
          (semidiscreteStepRhs ω α β τ (W1p.value (u₀ : W1p volume Ω 2))
            (fun i : Fin (m + 1) ↦ U i.1) (f (((m + 1 : ℕ) : ℝ) * τ)))
          (V (m + 1)) :=
        (semidiscrete_step_iff hbdd ω hτ (W1p.value (u₀ : W1p volume Ω 2))
          (fun i : Fin (m + 1) ↦ U i.1) (f (((m + 1 : ℕ) : ℝ) * τ)) (V (m + 1))).mpr
          fun ψ ↦ (weak_lhs_eq_of_caputo_eq hcapV _ ψ).symm.trans (hV_weak (m + 1) hm_pos ψ)
      exact boundedDomainEllipticStep_unique hbdd hσ_nn hV_sol hU_sol

private theorem existsUnique_boundedDomain_semidiscrete_solution
    {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (hbdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 2))))
    {ω : ℕ → ℝ} {α β τ : ℝ}
    (hω : IsCMPreservingWeights ω α) (hτ : 0 < τ)
    (u₀ : W1p0 volume Ω 2)
    (hu₀_nn : (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict Ω]
      W1p.value (u₀ : W1p volume Ω 2))
    (f : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))))
    (hf_nn : ∀ t : ℝ, 0 ≤ t → (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict Ω] f t) :
    ∃! U : ℕ → W1p0 volume Ω 2,
      U 0 = u₀ ∧
      (∀ n : ℕ, (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict Ω]
        W1p.value (U n : W1p volume Ω 2)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ ψ : W1p0 volume Ω 2,
        (∫ x in Ω,
            ⇑(discreteCaputo ω α τ (fun k ↦ W1p.value (U k : W1p volume Ω 2)) n) x *
              W1p.value (ψ : W1p volume Ω 2) x) +
          ((n : ℝ) * τ) ^ β * energyFormH1 (fun _ ↦ 1) 0 0
            (U n : W1p volume Ω 2) (ψ : W1p volume Ω 2) =
        ∫ x in Ω,
          (f ((n : ℝ) * τ)) x * W1p.value (ψ : W1p volume Ω 2) x) := by
  have hspec := boundedDomainSemidiscreteSeq_spec (β := β) hbdd hω hτ u₀ hu₀_nn f hf_nn
  exact ⟨boundedDomainSemidiscreteSeq hbdd α β τ hω hτ u₀ f, hspec,
    fun V hV ↦ boundedDomainSemidiscreteSeq_unique (β := β) hbdd hω hτ u₀ f
      hspec.1 hspec.2.2 hV.1 hV.2.2⟩

/-- Existence, uniqueness, and a.e. nonnegativity of the variational semi-discrete
$H^1_0((0, 1)^2)$ solution for the time-dependent sub-diffusion PDE
$\mathcal{D}_\tau^\alpha U_n - t_n^\beta \Delta U_n = f_n$ with initial datum
$u_0(x_1, x_2) = 10 \sin(\pi x_1) \sin(\pi x_2)$, source
$f_n(x) = t_n^\beta / (t_n + 1)^{\alpha + \beta}$, and any $\mathcal{CM}$-preserving scheme. -/
theorem existsUnique_unitSquare_semidiscrete_solution {ω : ℕ → ℝ} {α β τ : ℝ}
    (hω : IsCMPreservingWeights ω α) (hτ : 0 < τ) :
    ∃! U : ℕ → W1p0 volume unitSquareDomain 2,
      U 0 = unitSquareInitialDatum ∧
      (∀ n : ℕ, (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict unitSquareDomain]
        W1p.value (U n : W1p volume unitSquareDomain 2)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ ψ : W1p0 volume unitSquareDomain 2,
        (∫ x in unitSquareDomain,
            ⇑(discreteCaputo ω α τ (fun k ↦ W1p.value (U k : W1p volume unitSquareDomain 2)) n) x *
              W1p.value (ψ : W1p volume unitSquareDomain 2) x) +
          ((n : ℝ) * τ) ^ β * energyFormH1 (fun _ ↦ 1) 0 0
            (U n : W1p volume unitSquareDomain 2) (ψ : W1p volume unitSquareDomain 2) =
        ∫ x in unitSquareDomain,
          (unitSquareSourceLp α β ((n : ℝ) * τ)) x *
            W1p.value (ψ : W1p volume unitSquareDomain 2) x) := by
  have hbdd : IsBounded (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [unitSquareDomain_def]; exact isBounded_openBox _ _
  exact existsUnique_boundedDomain_semidiscrete_solution hbdd hω hτ
    unitSquareInitialDatum unitSquareInitialDatum_nonneg_ae
    (unitSquareSourceLp α β) (fun _ ht ↦ unitSquareSourceLp_nonneg_ae ht)

private lemma unitSquare_weak_diag_of_test
    {ω : ℕ → ℝ} {α β τ : ℝ} {n : ℕ}
    {U : ℕ → W1p0 volume unitSquareDomain 2}
    (hw :
      (∫ x in unitSquareDomain,
          ⇑(discreteCaputo ω α τ (fun k ↦ W1p.value (U k : W1p volume unitSquareDomain 2)) n) x *
            W1p.value (U n : W1p volume unitSquareDomain 2) x) +
        ((n : ℝ) * τ) ^ β * energyFormH1 (fun _ ↦ 1) 0 0
          (U n : W1p volume unitSquareDomain 2) (U n : W1p volume unitSquareDomain 2) =
      ∫ x in unitSquareDomain,
        (unitSquareSourceLp α β ((n : ℝ) * τ)) x *
          W1p.value (U n : W1p volume unitSquareDomain 2) x) :
    (∫ x in unitSquareDomain, W1p.value (U n : W1p volume unitSquareDomain 2) x *
        ⇑(discreteCaputo ω α τ (fun k ↦ W1p.value (U k : W1p volume unitSquareDomain 2)) n) x) +
      ((n : ℝ) * τ) ^ β * energyFormH1 (fun _ ↦ 1) 0 0
        (U n : W1p volume unitSquareDomain 2) (U n : W1p volume unitSquareDomain 2) =
    ∫ x in unitSquareDomain, W1p.value (U n : W1p volume unitSquareDomain 2) x *
      (unitSquareSourceLp α β ((n : ℝ) * τ)) x := by
  have h1 :
      (∫ x in unitSquareDomain, W1p.value (U n : W1p volume unitSquareDomain 2) x *
          ⇑(discreteCaputo ω α τ (fun k ↦ W1p.value (U k : W1p volume unitSquareDomain 2)) n) x) =
        ∫ x in unitSquareDomain,
          ⇑(discreteCaputo ω α τ (fun k ↦ W1p.value (U k : W1p volume unitSquareDomain 2)) n) x *
          W1p.value (U n : W1p volume unitSquareDomain 2) x :=
    integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  have h2 :
      (∫ x in unitSquareDomain, W1p.value (U n : W1p volume unitSquareDomain 2) x *
          (unitSquareSourceLp α β ((n : ℝ) * τ)) x) =
        ∫ x in unitSquareDomain, (unitSquareSourceLp α β ((n : ℝ) * τ)) x *
          W1p.value (U n : W1p volume unitSquareDomain 2) x :=
    integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  rw [h1, h2]; exact hw

private lemma existsUnique_and3_of_existsUnique {ι : Type*} {P₁ P₂ P₃ Q : ι → Prop}
    (h : ∃! x, P₁ x ∧ P₂ x ∧ P₃ x) (hQ : ∀ x, P₁ x → P₂ x → P₃ x → Q x) :
    ∃! x, P₁ x ∧ P₂ x ∧ P₃ x ∧ Q x := by
  rcases h with ⟨x, hx, hu⟩
  exact ⟨x, ⟨hx.1, hx.2.1, hx.2.2, hQ x hx.1 hx.2.1 hx.2.2⟩,
    fun y hy ↦ hu y ⟨hy.1, hy.2.1, hy.2.2.1⟩⟩

/-- Combined existence, uniqueness, nonnegativity, and uniform-in-$\tau$ Mittag-Leffler decay for
the variational semi-discrete $H^1_0((0, 1)^2)$ solution of
$\mathcal{D}_\tau^\alpha U_n - t_n^\beta \Delta U_n = f_n$ with initial datum
$u_0(x_1, x_2) = 10 \sin(\pi x_1) \sin(\pi x_2)$ and forcing
$f_n(x) = t_n^\beta / (t_n + 1)^{\alpha + \beta}$. -/
theorem unitSquare_exact_semidiscrete_decay {ω : ℕ → ℝ} {α β : ℝ}
    (hω : IsCMPreservingWeights ω α) (hβ : -α < β) :
    ∃ C > 0, ∀ τ > 0, ∃! U : ℕ → W1p0 volume unitSquareDomain 2,
      U 0 = unitSquareInitialDatum ∧
      (∀ n : ℕ, (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict unitSquareDomain]
        W1p.value (U n : W1p volume unitSquareDomain 2)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ ψ : W1p0 volume unitSquareDomain 2,
        (∫ x in unitSquareDomain,
            ⇑(discreteCaputo ω α τ (fun k ↦ W1p.value (U k : W1p volume unitSquareDomain 2)) n) x *
              W1p.value (ψ : W1p volume unitSquareDomain 2) x) +
          ((n : ℝ) * τ) ^ β * energyFormH1 (fun _ ↦ 1) 0 0
            (U n : W1p volume unitSquareDomain 2) (ψ : W1p volume unitSquareDomain 2) =
        ∫ x in unitSquareDomain,
          (unitSquareSourceLp α β ((n : ℝ) * τ)) x *
            W1p.value (ψ : W1p volume unitSquareDomain 2) x) ∧
      (∀ n : ℕ, ‖W1p.value (U n : W1p volume unitSquareDomain 2)‖ ≤
        C / (1 + ((n : ℝ) * τ) ^ (α + β))) := by
  obtain ⟨C, hC_pos, hdecay⟩ :=
    unitSquare_semidiscrete_pde_decay hω hβ one_pos unitSquareInitialDatum
  refine ⟨C, hC_pos, fun τ hτ ↦ ?_⟩
  refine existsUnique_and3_of_existsUnique
    (existsUnique_unitSquare_semidiscrete_solution (β := β) hω hτ) fun U hU0 hU_nn hU_weak ↦ ?_
  have hf_bd : ∀ n : ℕ, 1 ≤ n → ‖unitSquareSourceLp α β ((n : ℝ) * τ)‖ ≤
      1 * ((n : ℝ) * τ) ^ β / ((n : ℝ) * τ + 1) ^ (α + β) := fun n hn ↦ by
    rw [norm_unitSquareSourceLp (mul_pos (Nat.cast_pos.mpr hn) hτ).le, one_mul]
  exact hdecay τ hτ U (fun n ↦ unitSquareSourceLp α β ((n : ℝ) * τ)) hU0 hU_nn hf_bd
    fun n hn ↦ unitSquare_weak_diag_of_test (hU_weak n hn (U n))

private lemma unitSquare_table_entry {α β r : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : -α < β) (hr : α + β = r) :
    ∃ C > 0, ∀ τ > 0, ∃! U : ℕ → W1p0 volume unitSquareDomain 2,
      U 0 = unitSquareInitialDatum ∧
      (∀ n : ℕ, (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict unitSquareDomain]
        W1p.value (U n : W1p volume unitSquareDomain 2)) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ ψ : W1p0 volume unitSquareDomain 2,
        (∫ x in unitSquareDomain,
            ⇑(discreteCaputo (grunwaldCoeff α) α τ
              (fun k ↦ W1p.value (U k : W1p volume unitSquareDomain 2)) n) x *
              W1p.value (ψ : W1p volume unitSquareDomain 2) x) +
          ((n : ℝ) * τ) ^ β * energyFormH1 (fun _ ↦ 1) 0 0
            (U n : W1p volume unitSquareDomain 2) (ψ : W1p volume unitSquareDomain 2) =
        ∫ x in unitSquareDomain,
          (unitSquareSourceLp α β ((n : ℝ) * τ)) x *
            W1p.value (ψ : W1p volume unitSquareDomain 2) x) ∧
      (∀ n : ℕ, ‖W1p.value (U n : W1p volume unitSquareDomain 2)‖ ≤
        C / (1 + ((n : ℝ) * τ) ^ r)) := by
  subst hr
  exact unitSquare_exact_semidiscrete_decay (grunwald_isCMPreservingWeights hα0 hα1) hβ

/-- Uniform Mittag-Leffler decay orders $\{1/5, 2/5, 3/5, 4/5, 11/10\}$ for the unique
nonnegative semi-discrete $H^1_0((0, 1)^2)$ Grünwald–Letnikov solutions of
$\mathcal{D}_\tau^\alpha U_n - t_n^\beta \Delta U_n = t_n^\beta / (t_n + 1)^{\alpha + \beta}$
at $\alpha = 1/2$ and $\beta \in \{-3/10, -1/10, 1/10, 3/10, 3/5\}$. -/
theorem table3_unitSquare_pde_decay :
    ∀ p ∈ ([(-(3 / 10 : ℝ), 1 / 5), (-(1 / 10 : ℝ), 2 / 5), (1 / 10, 3 / 5),
        (3 / 10, 4 / 5), (3 / 5, 11 / 10)] : List (ℝ × ℝ)),
      ∃ C > 0, ∀ τ > 0, ∃! U : ℕ → W1p0 volume unitSquareDomain 2,
        U 0 = unitSquareInitialDatum ∧
        (∀ n : ℕ, (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict unitSquareDomain]
          W1p.value (U n : W1p volume unitSquareDomain 2)) ∧
        (∀ n : ℕ, 1 ≤ n → ∀ ψ : W1p0 volume unitSquareDomain 2,
          (∫ x in unitSquareDomain,
              ⇑(discreteCaputo (grunwaldCoeff (1 / 2)) (1 / 2) τ
                (fun k ↦ W1p.value (U k : W1p volume unitSquareDomain 2)) n) x *
                W1p.value (ψ : W1p volume unitSquareDomain 2) x) +
            ((n : ℝ) * τ) ^ p.1 * energyFormH1 (fun _ ↦ 1) 0 0
              (U n : W1p volume unitSquareDomain 2) (ψ : W1p volume unitSquareDomain 2) =
          ∫ x in unitSquareDomain,
            (unitSquareSourceLp (1 / 2) p.1 ((n : ℝ) * τ)) x *
              W1p.value (ψ : W1p volume unitSquareDomain 2) x) ∧
        (∀ n : ℕ, ‖W1p.value (U n : W1p volume unitSquareDomain 2)‖ ≤
          C / (1 + ((n : ℝ) * τ) ^ p.2)) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    exact unitSquare_table_entry (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Uniform Mittag-Leffler decay orders $\{2/5, 3/5, 4/5, 1, 6/5\}$ for the unique
nonnegative semi-discrete $H^1_0((0, 1)^2)$ Grünwald–Letnikov solutions of
$\mathcal{D}_\tau^\alpha U_n - t_n^\beta \Delta U_n = t_n^\beta / (t_n + 1)^{\alpha + \beta}$
at $\beta = 3/10$ and $\alpha \in \{1/10, 3/10, 1/2, 7/10, 9/10\}$. -/
theorem table4_unitSquare_pde_decay :
    ∀ p ∈ ([(1 / 10, 2 / 5), (3 / 10, 3 / 5), (1 / 2, 4 / 5),
        (7 / 10, 1), (9 / 10, 6 / 5)] : List (ℝ × ℝ)),
      ∃ C > 0, ∀ τ > 0, ∃! U : ℕ → W1p0 volume unitSquareDomain 2,
        U 0 = unitSquareInitialDatum ∧
        (∀ n : ℕ, (0 : EuclideanSpace ℝ (Fin 2) → ℝ) ≤ᵐ[volume.restrict unitSquareDomain]
          W1p.value (U n : W1p volume unitSquareDomain 2)) ∧
        (∀ n : ℕ, 1 ≤ n → ∀ ψ : W1p0 volume unitSquareDomain 2,
          (∫ x in unitSquareDomain,
              ⇑(discreteCaputo (grunwaldCoeff p.1) p.1 τ
                (fun k ↦ W1p.value (U k : W1p volume unitSquareDomain 2)) n) x *
                W1p.value (ψ : W1p volume unitSquareDomain 2) x) +
            ((n : ℝ) * τ) ^ (3 / 10 : ℝ) * energyFormH1 (fun _ ↦ 1) 0 0
              (U n : W1p volume unitSquareDomain 2) (ψ : W1p volume unitSquareDomain 2) =
          ∫ x in unitSquareDomain,
            (unitSquareSourceLp p.1 (3 / 10) ((n : ℝ) * τ)) x *
              W1p.value (ψ : W1p volume unitSquareDomain 2) x) ∧
        (∀ n : ℕ, ‖W1p.value (U n : W1p volume unitSquareDomain 2)‖ ≤
          C / (1 + ((n : ℝ) * τ) ^ p.2)) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    exact unitSquare_table_entry (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Subsection52

end Papers.arxiv_2407_00893
