module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxence Lamarque, Luke Bhan, Yuanyuan Shi,
   Miroslav Krstic, "Adaptive Neural-Operator Backstepping Control of a Benchmark Hyperbolic
   PDE", arXiv:2401.07862 (v1), https://arxiv.org/abs/2401.07862v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07862.PassiveStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# DeepONet Theorem 6 Specialization and Passive-Identifier Witness

Formalizes the Section 6 Theorem 6 DeepONet specialization (`deeponet_passive_identifier_stability`)
and its non-zero decaying-wave joint non-vacuity witness (`passive_stability_nonvacuity_witness`)
for Lamarque–Bhan–Shi–Krstic (`arXiv:2401.07862v1`).

## Main declarations

- `Papers.arxiv_2401_07862.deeponet_passive_identifier_stability`
- `Papers.arxiv_2401_07862.passive_stability_nonvacuity_witness`

## Source correspondence

- Section 6 Theorem 6 + Section 7 (`arXiv:2401.07862v1`, lines 934–1184):
  `deeponet_passive_identifier_stability`, `passive_stability_nonvacuity_witness`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_07862

open MeasureTheory Set Filter Topology intervalIntegral

/-! ### DeepONet Theorem 6 Specialization and Concrete Non-Vacuity Witness -/

section DeepONetAndWitness

/-- **Section 6 Theorem 6 with DeepONet Kernel Approximation (Theorem 5 + Theorem 6)**:
for all $B, \gamma, \gamma_0, K > 0$ and $\varepsilon \in (0, \varepsilon_0(B))$, there exists a
single-hidden-layer `Real.tanh` DeepONet (`branch.length = 2`, `trunk.length = 2`) satisfying all
conclusions of `passive_identifier_stability` whenever $\hat{\beta}(\cdot,
  t)$ stays $K$-Lipschitz. -/
theorem deeponet_passive_identifier_stability
    {B γ γ₀ K ε : ℝ} (hB : 0 < B) (hγ : 0 < γ) (hγ₀ : 0 < γ₀) (_hK : 0 < K)
    (hε0 : 0 < ε) (hε : ε < passiveEps0 B) :
    ∃ (m p : ℕ) (sensors : Fin m → Set.Icc (0 : ℝ) 1)
      (D : DeepOperator.DeepONet m 1 1 p),
      D.branch.length = 2 ∧ D.trunk.length = 2 ∧
      ∀ {β : ℝ → ℝ} {u ut ux uhat uhatt uhatx βhat : ℝ → ℝ → ℝ},
        ContinuousOn β (Icc (0 : ℝ) 1) →
        (∀ x ∈ Icc (0 : ℝ) 1, |β x| ≤ B) →
        (∀ x ∈ Icc (0 : ℝ) 1, |βhat x 0| ≤ B) →
        ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
        ContinuousOn (Function.uncurry ux) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
        ContinuousOn (Function.uncurry uhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
        ContinuousOn (Function.uncurry uhatx) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
        ContinuousOn (Function.uncurry βhat) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) →
        (∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
          |βhat x t - βhat y t| ≤ K * |x - y|) →
        (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
          HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Ici (0 : ℝ)) t) →
        (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
          HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Icc (0 : ℝ) 1) x) →
        (∀ x ∈ Ico (0 : ℝ) 1, ∀ t ≥ 0, ut x t = ux x t + β x * u 0 t) →
        (let khat : ℝ → ℝ → ℝ := fun x t ↦
          D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 x)
        (∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * uhat y t) →
        (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
          HasDerivWithinAt (fun s ↦ uhat x s) (uhatt x t) (Ici (0 : ℝ)) t) →
        (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
          HasDerivWithinAt (fun y ↦ uhat y t) (uhatx x t) (Icc (0 : ℝ) 1) x) →
        (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
          uhatt x t = uhatx x t + βhat x t * u 0 t + γ₀ * (u x t - uhat x t) * (u 0 t) ^ 2) →
        (∀ t ≥ 0, uhat 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * uhat y t) →
        (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
          HasDerivWithinAt (fun s ↦ βhat x s)
            (projOp B (passiveTau γ (fun y ↦ u y t) (fun y ↦ uhat y t) x) (βhat x t))
            (Ici (0 : ℝ)) t) →
        let S : ℝ → ℝ := fun t ↦
          passiveStateNormSq (fun x ↦ u x t) (fun x ↦ uhat x t) β (fun x ↦ βhat x t)
        (∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1,
          |exactKernelOp (fun y ↦ βhat y t) x - khat x t| < ε) ∧
        IntegrableOn (fun t ↦ l2Sq01 (fun x ↦ u x t)) (Ici (0 : ℝ)) volume ∧
        IntegrableOn (fun t ↦ l2Sq01 (fun x ↦ uhat x t)) (Ici (0 : ℝ)) volume ∧
        IntegrableOn (fun t ↦ (sup01 (fun x ↦ u x t)) ^ 2) (Ici (0 : ℝ)) volume ∧
        IntegrableOn (fun t ↦ (sup01 (fun x ↦ uhat x t)) ^ 2) (Ici (0 : ℝ)) volume ∧
        (∃ C : ℝ, ∀ t ≥ 0, l2Norm01 (fun x ↦ u x t) ≤ C) ∧
        (∃ C : ℝ, ∀ t ≥ 0, l2Norm01 (fun x ↦ uhat x t) ≤ C) ∧
        (∃ C : ℝ, ∀ t ≥ 0, sup01 (fun x ↦ u x t) ≤ C) ∧
        (∃ C : ℝ, ∀ t ≥ 0, sup01 (fun x ↦ uhat x t) ≤ C) ∧
        Tendsto (fun t ↦ sup01 (fun x ↦ u x t)) atTop (𝓝 0) ∧
        Tendsto (fun t ↦ sup01 (fun x ↦ uhat x t)) atTop (𝓝 0) ∧
        (∀ t ≥ 0, S t ≤ passiveGlobalR B γ * S 0 * Real.exp (passiveGlobalRho B γ γ₀ * S 0)) ∧
        0 < passiveEps0 B ∧ 0 < passiveGlobalR B γ ∧ 0 < passiveGlobalRho B γ γ₀) := by
  obtain ⟨m, p, sensors, D, hbr, htr, hD⟩ := exists_deeponet_approx_exactKernelOp B K hε0
  refine ⟨m, p, sensors, D, hbr, htr, ?_⟩
  intro β u ut ux uhat uhatt uhatx βhat hβ_c hβ_b hβh0 hu_c hux_c huh_c huhx_c hβh_c hβh_lip
    hu_t hu_x hu_pde khat hu_bc huhat_t huhat_x huhat_pde huhat_bc hβhat_t S
  have hkhat_cont : ∀ t ≥ 0, ContinuousOn (fun x ↦ khat x t) (Icc (0 : ℝ) 1) := fun t _ ↦
    ((D.continuous_evalScalar (NeuralNetwork.contDiff_tanh (k := 0)).continuous _).comp
      continuous_toEuclid1).continuousOn
  obtain ⟨_, _, hβhat_bdd, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    passive_identifier_properties hB hγ hγ₀ hβ_c hβ_b hβh0 hu_c hux_c huh_c huhx_c hβh_c
      hu_t hu_x hu_pde hu_bc huhat_t huhat_x huhat_pde huhat_bc hβhat_t
  have hkhat_lt : ∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1,
      |exactKernelOp (fun y ↦ βhat y t) x - khat x t| < ε := fun t ht x hx ↦ by
    let α_t : C(Set.Icc (0 : ℝ) 1, ℝ) :=
      ⟨fun z ↦ βhat z.1 t, (intervalIntegral.continuousOn_slice_left hβh_c ht).domRestrict⟩
    have hα_mem : α_t ∈ lipBoundedSet01 B K := mem_lipBoundedSet01_iff.mpr
      ⟨fun z ↦ hβhat_bdd z.1 z.2 t ht, fun z₁ z₂ ↦ hβh_lip t ht z₁.1 z₁.2 z₂.1 z₂.2⟩
    have hker : exactKernelOp (extend01 α_t) x = exactKernelOp (fun y ↦ βhat y t) x :=
      exactKernelOp_congr_Icc (continuousOn_extend01 α_t) (fun y hy ↦ extend01_of_mem α_t hy) hx
    have henc : DeepOperator.scalarSensorEncode (fun j ↦ toEuclid1 (sensors j).1)
        (fun z ↦ extend01 α_t (z 0)) = fun j ↦ βhat (sensors j).1 t := by
      ext j; rw [DeepOperator.scalarSensorEncode_apply, toEuclid1_apply,
        extend01_of_mem α_t (sensors j).2]; rfl
    have happrox := hD hα_mem x hx; rwa [hker, henc] at happrox
  exact ⟨hkhat_lt, passive_identifier_stability hB hγ hγ₀ hε0.le hε hβ_c hβ_b hβh0 hu_c hux_c
    huh_c huhx_c hβh_c hkhat_cont (fun x hx t ht ↦ (hkhat_lt t ht x hx).le) hu_t hu_x hu_pde
    hu_bc huhat_t huhat_x huhat_pde huhat_bc hβhat_t⟩

private noncomputable def decayWave (z : ℝ) : ℝ := if z ≤ 1 then (1 - z) ^ 4 else 0
private noncomputable def decayWaveDeriv (z : ℝ) : ℝ := if z ≤ 1 then -4 * (1 - z) ^ 3 else 0

private lemma continuous_decayWaveDeriv : Continuous decayWaveDeriv :=
  continuous_if_le continuous_id continuous_const
    (continuous_const.mul ((continuous_const.sub continuous_id).pow 3)).continuousOn
    continuousOn_const fun z hz ↦ by subst hz; simp

private lemma hasDerivAt_decayWave (z : ℝ) : HasDerivAt decayWave (decayWaveDeriv z) z := by
  have hpoly (y : ℝ) : HasDerivAt (fun w ↦ (1 - w) ^ 4) (-4 * (1 - y) ^ 3) y :=
    ((hasDerivAt_pow 4 (1 - y)).comp y ((hasDerivAt_id y).const_sub 1)).congr_deriv (by ring)
  rcases lt_trichotomy z 1 with hz | rfl | hz
  · rw [decayWaveDeriv, ite_eq_left_iff.mpr fun h ↦ absurd hz.le h]
    exact (hpoly z).congr_of_eventuallyEq (Eventually.mono (Iio_mem_nhds hz) fun y hy ↦
      ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iio.mp hy).le h)
  · have hl : HasDerivWithinAt decayWave (-4 * (1 - (1 : ℝ)) ^ 3) (Iic (1 : ℝ)) 1 :=
      (hpoly 1).hasDerivWithinAt.congr
        (fun y hy ↦ ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iic.mp hy) h)
        (ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h)
    have hr : HasDerivWithinAt decayWave (-4 * (1 - (1 : ℝ)) ^ 3) (Ici (1 : ℝ)) 1 :=
      ((hasDerivWithinAt_const 1 (Ici (1 : ℝ)) 0).congr (fun y hy ↦ by
        rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hy1
        · rw [decayWave, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; ring
        · exact ite_eq_right_iff.mpr fun h ↦ absurd h hy1.not_ge)
        (by rw [decayWave, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; ring)).congr_deriv
        (by ring)
    rw [decayWaveDeriv, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h, ← hasDerivWithinAt_univ,
      ← Iic_union_Ici (a := (1 : ℝ))]
    exact hl.union hr
  · rw [decayWaveDeriv, ite_eq_right_iff.mpr fun h ↦ absurd h hz.not_ge]
    exact (hasDerivAt_const z (0 : ℝ)).congr_of_eventuallyEq (Eventually.mono (Ioi_mem_nhds hz)
      fun y hy ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (mem_Ioi.mp hy).not_ge)

/-- **Non-vacuity witness for Theorem 6 (`passive_identifier_stability` and
`deeponet_passive_identifier_stability`)**: concrete non-zero $C^1$ decaying wave
$u(x, t) = \hat{u}(x, t) = \max(1 - (x + t), 0)^4$ with $\beta = \hat{\beta} = 0$,
$B = \gamma = \gamma_0 = K = 1$, $\varepsilon = 1/32 < \varepsilon_0(1)$, and a single-hidden-layer
`Real.tanh` DeepONet (`branch.length = 2`, `trunk.length = 2`). -/
theorem passive_stability_nonvacuity_witness :
    ∃ (B γ γ₀ K ε : ℝ) (β : ℝ → ℝ) (u ut ux uhat uhatt uhatx βhat : ℝ → ℝ → ℝ)
      (m p : ℕ) (sensors : Fin m → Set.Icc (0 : ℝ) 1) (D : DeepOperator.DeepONet m 1 1 p),
      0 < B ∧ 0 < γ ∧ 0 < γ₀ ∧ 0 < K ∧ 0 < ε ∧ ε < passiveEps0 B ∧
      0 < passiveGlobalR B γ ∧ 0 < passiveGlobalRho B γ γ₀ ∧
      D.branch.length = 2 ∧ D.trunk.length = 2 ∧
      (let khat : ℝ → ℝ → ℝ := fun x t ↦
        D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 x)
      let S : ℝ → ℝ := fun t ↦
        passiveStateNormSq (fun x ↦ u x t) (fun x ↦ uhat x t) β (fun x ↦ βhat x t)
      0 < S 0 ∧ 0 < sup01 (fun x ↦ u x 0) ∧
      (∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1,
        |exactKernelOp (fun y ↦ βhat y t) x - khat x t| < ε) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
        HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Ici (0 : ℝ)) t ∧
        HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Icc (0 : ℝ) 1) x ∧
        ut x t = ux x t + β x * u 0 t ∧
        HasDerivWithinAt (fun s ↦ uhat x s) (uhatt x t) (Ici (0 : ℝ)) t ∧
        HasDerivWithinAt (fun y ↦ uhat y t) (uhatx x t) (Icc (0 : ℝ) 1) x ∧
        uhatt x t = uhatx x t + βhat x t * u 0 t + γ₀ * (u x t - uhat x t) * (u 0 t) ^ 2 ∧
        HasDerivWithinAt (fun s ↦ βhat x s)
          (projOp B (passiveTau γ (fun y ↦ u y t) (fun y ↦ uhat y t) x) (βhat x t))
          (Ici (0 : ℝ)) t) ∧
      (∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * uhat y t) ∧
      (∀ t ≥ 0, uhat 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * uhat y t) ∧
      IntegrableOn (fun t ↦ l2Sq01 (fun x ↦ u x t)) (Ici (0 : ℝ)) volume ∧
      IntegrableOn (fun t ↦ l2Sq01 (fun x ↦ uhat x t)) (Ici (0 : ℝ)) volume ∧
      IntegrableOn (fun t ↦ (sup01 (fun x ↦ u x t)) ^ 2) (Ici (0 : ℝ)) volume ∧
      IntegrableOn (fun t ↦ (sup01 (fun x ↦ uhat x t)) ^ 2) (Ici (0 : ℝ)) volume ∧
      Tendsto (fun t ↦ sup01 (fun x ↦ u x t)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ sup01 (fun x ↦ uhat x t)) atTop (𝓝 0) ∧
      ∀ t ≥ 0, S t ≤ passiveGlobalR B γ * S 0 * Real.exp (passiveGlobalRho B γ γ₀ * S 0)) := by
  let B : ℝ := 1; let γ : ℝ := 1; let γ₀ : ℝ := 1; let K : ℝ := 1; let ε : ℝ := 1 / 32
  let β : ℝ → ℝ := fun _ ↦ 0; let βhat : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let u : ℝ → ℝ → ℝ := fun x t ↦ decayWave (x + t)
  let ux : ℝ → ℝ → ℝ := fun x t ↦ decayWaveDeriv (x + t)
  let ut : ℝ → ℝ → ℝ := fun x t ↦ decayWaveDeriv (x + t)
  let sensors : Fin 1 → Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let W1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let W2 : Matrix (Fin (1 * 1)) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let D : DeepOperator.DeepONet 1 1 1 1 :=
    DeepOperator.DeepONet.ofSingleHiddenLayer W1 (fun _ ↦ 0) W2 W1 (fun _ ↦ 0) W2
  have hε : ε < passiveEps0 B := by
    have hexp3 : Real.exp 3 < 27 := by
      rw [show (3 : ℝ) = (3 : ℕ) * (1 : ℝ) by norm_num, Real.exp_nat_mul]
      have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      exact (pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)).trans_eq (by norm_num)
    have heps_sq : (Real.exp 3 * (1 + B) ^ 2) * (passiveEps0 B) ^ 2 = 1 / 2 := by
      rw [passiveEps0_apply, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      have hexp : Real.exp 3 * Real.exp (-3 / 2) ^ 2 = 1 := by
        rw [sq, ← Real.exp_add, ← Real.exp_add]; norm_num
      dsimp [B]; linear_combination (1 / 2 : ℝ) * hexp
    have hlt_mul : (Real.exp 3 * (1 + B) ^ 2) * ε ^ 2 <
        (Real.exp 3 * (1 + B) ^ 2) * (passiveEps0 B) ^ 2 := by
      dsimp [ε, B] at heps_sq ⊢; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (passiveEps0_pos zero_lt_one).le
      (lt_of_mul_lt_mul_left hlt_mul (by positivity))
  let khat : ℝ → ℝ → ℝ := fun x t ↦
    D.evalScalar Real.tanh (fun j ↦ βhat (sensors j).1 t) (toEuclid1 x)
  have hkhat_eq0 : ∀ x t : ℝ, khat x t = 0 := fun x t ↦ by
    dsimp [khat, D, βhat]; rw [DeepOperator.DeepONet.evalScalar_eq_eval_zero,
      DeepOperator.DeepONet.ofSingleHiddenLayer_eval_apply]; simp [Matrix.mulVec, dotProduct]
  have hu_c : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    ((continuous_iff_continuousAt.mpr fun z ↦ (hasDerivAt_decayWave z).continuousAt).comp
      (continuous_fst.add continuous_snd)).continuousOn
  have hux_c : ContinuousOn (Function.uncurry ux) (Icc (0 : ℝ) 1 ×ˢ Ici (0 : ℝ)) :=
    (continuous_decayWaveDeriv.comp (continuous_fst.add continuous_snd)).continuousOn
  have hu_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s ↦ u x s) (ut x t) (Ici 0) t := fun x _ t _ ↦
    (((hasDerivAt_decayWave (x + t)).comp t
      ((hasDerivAt_id t).const_add x)).congr_deriv (by dsimp [ut]; ring)).hasDerivWithinAt
  have hu_x : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun y ↦ u y t) (ux x t) (Icc 0 1) x := fun x _ t _ ↦ by
    simpa [u, ux, Function.comp_def] using
      (((hasDerivAt_decayWave (x + t)).comp x ((hasDerivAt_id x).add_const t)).congr_deriv
        (by ring)).hasDerivWithinAt
  have hu_bc : ∀ t ≥ 0, u 1 t = ∫ y in (0 : ℝ)..1, khat (1 - y) t * u y t := fun t ht ↦ by
    simp only [hkhat_eq0, zero_mul, intervalIntegral.integral_zero]; dsimp [u, decayWave]
    rcases eq_or_lt_of_le (by linarith : (1 : ℝ) ≤ 1 + t) with h1 | h1
    · rw [show t = 0 by linarith]; norm_num
    · exact ite_eq_right_iff.mpr fun hle ↦ False.elim (h1.not_ge hle)
  have hβhat_t : ∀ x ∈ Icc (0 : ℝ) 1, ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ βhat x s)
      (projOp B (passiveTau γ (fun y ↦ u y t) (fun y ↦ u y t) x) (βhat x t)) (Ici 0) t :=
    fun x _ t _ ↦ by
      rw [show projOp B (passiveTau γ (fun y ↦ u y t) (fun y ↦ u y t) x) (βhat x t) = 0 by
        simp [βhat, projOp_def, passiveTau_apply]]
      exact hasDerivWithinAt_const t (Ici 0) 0
  have hkhat_lt : ∀ t ≥ 0, ∀ x ∈ Icc (0 : ℝ) 1,
      |exactKernelOp (fun y ↦ βhat y t) x - khat x t| < ε := fun t _ x hx ↦ by
    have hk0 : exactKernelOp (fun _ : ℝ ↦ (0 : ℝ)) x = 0 := by
      simpa using exactKernelOp_const 0 hx
    dsimp [βhat]; rw [hk0, hkhat_eq0 x t, sub_zero, abs_zero]; dsimp [ε]; norm_num
  obtain ⟨hu_l2, huh_l2, hu_sup_sq, huh_sup_sq, _, _, _, _, hu_tend, huh_tend, hS_bd,
      _, hR_pos, hRho_pos⟩ :=
    passive_identifier_stability (B := B) (γ := γ) (γ₀ := γ₀) (ε := ε)
      (β := β) (u := u) (ut := ut) (ux := ux) (uhat := u) (uhatt := ut) (uhatx := ux)
      (βhat := βhat) (khat := khat) zero_lt_one zero_lt_one zero_lt_one (by dsimp [ε]; norm_num)
      hε continuousOn_const (fun _ _ ↦ by dsimp [β, B]; norm_num)
      (fun _ _ ↦ by dsimp [βhat, B]; norm_num) hu_c hux_c hu_c hux_c continuousOn_const
      (fun t _ ↦ (continuousOn_const (c := (0 : ℝ))).congr fun x _ ↦ hkhat_eq0 x t)
      (fun x hx t ht ↦ (hkhat_lt t ht x hx).le) hu_t hu_x
      (fun x _ t _ ↦ by dsimp [ut, ux, β]; ring) hu_bc hu_t hu_x
      (fun x _ t _ ↦ by dsimp [ut, ux, βhat]; ring) hu_bc hβhat_t
  have hsup0 : 0 < sup01 (fun x ↦ u x 0) := by
    have h0 := abs_le_sup01 (intervalIntegral.continuousOn_slice_left hu_c le_rfl)
      ⟨le_rfl, zero_le_one⟩
    have hu00 : u 0 0 = 1 := by simp [u, decayWave]
    rw [hu00, abs_one] at h0; linarith
  have hS0 : 0 < passiveStateNormSq (fun x ↦ u x 0) (fun x ↦ u x 0) β (fun x ↦ βhat x 0) := by
    rw [passiveStateNormSq_apply]
    have hsq : 0 < l2Sq01 (fun x ↦ u x 0) := by
      rw [l2Sq01_apply]
      exact intervalIntegral.integral_pos zero_lt_one
        ((intervalIntegral.continuousOn_slice_left hu_c le_rfl).pow 2)
        (fun _ _ ↦ sq_nonneg _) ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [u, decayWave]⟩
    linarith [l2Sq01_nonneg (fun x ↦ β x - βhat x 0)]
  refine ⟨B, γ, γ₀, K, ε, β, u, ut, ux, u, ut, ux, βhat, 1, 1, sensors, D, zero_lt_one, zero_lt_one,
    zero_lt_one, zero_lt_one, by dsimp [ε]; norm_num, hε, hR_pos, hRho_pos,
    DeepOperator.DeepONet.ofSingleHiddenLayer_branch_length ..,
    DeepOperator.DeepONet.ofSingleHiddenLayer_trunk_length ..,
    hS0, hsup0, hkhat_lt,
    (fun x hx t ht ↦ ⟨hu_t x hx t ht, hu_x x hx t ht, by dsimp [ut, ux, β]; ring,
      hu_t x hx t ht, hu_x x hx t ht, by dsimp [ut, ux, βhat]; ring, hβhat_t x hx t ht⟩),
    hu_bc, hu_bc, hu_l2, huh_l2, hu_sup_sq, huh_sup_sq, hu_tend, huh_tend, hS_bd⟩

end DeepONetAndWitness

end Papers.arxiv_2401_07862
