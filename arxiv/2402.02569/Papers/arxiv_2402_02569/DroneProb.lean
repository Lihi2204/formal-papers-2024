module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunyan Bai, Yuxing Liu, Luo Luo, "On the
   Complexity of Finite-Sum Smooth Optimization under the Polyak-{\L}ojasiewicz Condition",
   arXiv:2402.02569v1, https://arxiv.org/abs/2402.02569v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02569.AccGossip
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Stochastic Process, Algorithm 4 (`DRONE`), and Lyapunov Potentials (`arXiv:2402.02569v1`)

This module constructs the finite product probability space, stochastic recursive local gradient
descent updates, decentralized first-order oracle (`DFOExecution`) traces, and Lyapunov quantities
for Algorithm 4 (`DRONE`) in Section 5 and Appendix C of `arXiv:2402.02569v1`:

- **Bernoulli--Multinomial product probability space**: finite sample space `DroneSampleSpace n b T`
  carrying $T$ independent per-step draws $(\zeta^t, u^t) \in \mathrm{Bool} \times ([b] \to [n])$
  together with a uniform output agent index in $[n]$, equipped with `PMF` (`dronePMF`) and
  probability `Measure` (`droneMeasure`).
- **Conditional independence and Multinomial moments**: step-wise conditional expectation,
  Bernoulli expectations, and exact first/second-moment and vector-variance formulas for the
  empirical counts $\xi^t_i = |\{r \in [b] : u^t(r) = i\}| \sim \mathrm{Binomial}(b, 1/n)$.
- **Algorithm 4 (`DRONE`) and `DFOExecution` realization**: iterate trajectory `droneState`,
  deterministic gradient-tracking mean invariant $\bar{\mathbf{s}}^t = \bar{\mathbf{g}}^t$, random
  output `droneOut`, sample-path `DFOExecution` (`droneDFOExecution`), and communication, time, and
  expected LFO cost bounds.
- **Lyapunov quantities**: potentials `droneU` ($U^t$), `droneV` ($V^t$), `droneC` ($C^t$), and
  `dronePhi` ($\Phi^t$).

## Main declarations

- `Papers.arxiv_2402_02569.DroneStepRand`, `DroneSampleSpace`, `multinomialCount`: sample-space
  carriers and Multinomial batch counts.
- `Papers.arxiv_2402_02569.dronePMF`, `droneMeasure`, `instIsProbabilityMeasureDroneMeasure`:
  finite product `PMF` and probability `Measure` for `DRONE`.
- `Papers.arxiv_2402_02569.integral_droneMeasure_step_indep`,
  `integral_droneMeasure_multinomial_mean`, `integral_droneMeasure_multinomial_var`,
  `integral_droneMeasure_multinomial_sq`, `integral_droneMeasure_multinomial_vec_var_le`:
  conditional independence and Binomial/Multinomial moment identities and bounds.
- `Papers.arxiv_2402_02569.droneState`, `droneOut`, `droneDFOExecution`: Algorithm 4 iterates,
  output point, and discrete `DFOExecution` trace.
- `Papers.arxiv_2402_02569.droneU`, `droneV`, `droneC`, `dronePhi`: Lyapunov quantities for
  Algorithm 4.

## Source correspondence & errata

- `main.tex`, lines 490--511 and 532--563 (Algorithm 4
  `\label{alg:DRONE}` and Lyapunov potential $\Phi^t$), lines 1391--1397 and 1423--1464
  (Multinomial/Binomial moment bounds), and lines 1539--1542 (per-step oracle/communication cost).
- Accounting for the initial full-gradient step $\mathbf{G}^0 = \nabla \mathbf{F}(\mathbf{X}^0)$,
  the two `FastMix` calls per iteration ($\mathbf{X}^{t+1}$ and $\mathbf{S}^{t+1}$), and evaluating
  both $\nabla f_i(\mathbf{x}^{t+1}(i))$ and $\nabla f_i(\mathbf{x}^t(i))$ whenever $\zeta^t = 0$
  and $\xi^t_i \ge 1$ yields $2 K T$ communication rounds, $(T + 1) + 2 K T \tau$ time cost, and at
  most $n + 2 T (p n + (1 - p) b)$ expected LFO calls.
-/

public section

namespace Papers.arxiv_2402_02569

open MeasureTheory Filter Topology BigOperators
open scoped RealInnerProductSpace ENNReal NNReal

/-! ### Finite Bernoulli--Multinomial product `PMF` and probability `Measure` -/

/-- Single-step randomness $(\zeta^t, u^t) \in \mathrm{Bool} \times ([b] \to [n])$ for `DRONE`,
consisting of a $\mathrm{Bernoulli}(p)$ coin $\zeta^t$ and $b$ independent uniform draws
$u^t : \mathrm{Fin}\, b \to \mathrm{Fin}\, n$ realizing
$[\xi^t_1, \dots, \xi^t_n]^\top \sim \mathrm{Multinomial}(b, \frac{1}{n}\mathbf{1}_n)$. -/
abbrev DroneStepRand (n b : ℕ) : Type :=
  Bool × (Fin b → Fin n)

/-- Full finite sample space for $T$ iterations of `DRONE`, pairing the $T$-step randomness
trajectory with the uniformly sampled output agent index in $\mathrm{Fin}\, n$. -/
abbrev DroneSampleSpace (n b T : ℕ) : Type :=
  (Fin T → DroneStepRand n b) × Fin n

/-- Empirical count $\xi_i = |\{r \in \mathrm{Fin}\, b : u(r) = i\}|$ of batch draws landing on
agent $i$, whose joint law under uniform $u : \mathrm{Fin}\, b \to \mathrm{Fin}\, n$ is
$\mathrm{Multinomial}(b, \frac{1}{n}\mathbf{1}_n)$. -/
def multinomialCount {n b : ℕ} (u : Fin b → Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun r : Fin b ↦ u r = i)).card

theorem multinomialCount_def {n b : ℕ} (u : Fin b → Fin n) (i : Fin n) :
    multinomialCount u i = (Finset.univ.filter (fun r : Fin b ↦ u r = i)).card := by rfl

/-- The empirical counts $\xi_i(u)$ across all $n$ agents sum to the mini-batch size $b$. -/
theorem sum_multinomialCount {n b : ℕ} (u : Fin b → Fin n) :
    ∑ i : Fin n, multinomialCount u i = b := by
  simp only [multinomialCount_def]
  have hpart := Finset.card_eq_sum_card_fiberwise
    (f := u) (s := (Finset.univ : Finset (Fin b))) (t := (Finset.univ : Finset (Fin n)))
    (fun r _ ↦ Finset.mem_univ (u r))
  simpa using hpart.symm

theorem multinomialCount_cast_eq_sum {n b : ℕ} (u : Fin b → Fin n) (i : Fin n) :
    (multinomialCount u i : ℝ) = ∑ r : Fin b, if u r = i then (1 : ℝ) else 0 := by
  rw [multinomialCount_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp

private theorem card_unifBatch_cast (n b : ℕ) :
    ((Finset.univ : Finset (Fin b → Fin n)).card : ℝ) = (n : ℝ) ^ b := by
  simp [Finset.card_univ, Fintype.card_pi, Finset.prod_const]

theorem unifBatch_sum_const {n b : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    ((n : ℝ) ^ b)⁻¹ * ∑ _u : Fin b → Fin n, c = c := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Finset.sum_const, nsmul_eq_mul, card_unifBatch_cast, ← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero b hn0), one_mul]

/-- Real probability weight of a single-step draw $s = (\zeta, u) \in \mathrm{DroneStepRand}\, n\,
b$. -/
noncomputable def droneStepWeight (n b : ℕ) (p : ℝ) (s : DroneStepRand n b) : ℝ :=
  (if s.1 then p else 1 - p) * ((n : ℝ) ^ b)⁻¹

theorem droneStepWeight_def (n b : ℕ) (p : ℝ) (s : DroneStepRand n b) :
    droneStepWeight n b p s = (if s.1 then p else 1 - p) * ((n : ℝ) ^ b)⁻¹ := by rfl

/-- Real product probability weight of $\omega \in \mathrm{DroneSampleSpace}\, n\, b\, T$. -/
noncomputable def droneWeight (n b T : ℕ) (p : ℝ) (ω : DroneSampleSpace n b T) : ℝ :=
  (∏ t : Fin T, droneStepWeight n b p (ω.1 t)) * (n : ℝ)⁻¹

theorem droneWeight_def (n b T : ℕ) (p : ℝ) (ω : DroneSampleSpace n b T) :
    droneWeight n b T p ω = (∏ t : Fin T, droneStepWeight n b p (ω.1 t)) * (n : ℝ)⁻¹ := by rfl

private theorem droneStepWeight_nonneg {n b : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s : DroneStepRand n b) : 0 ≤ droneStepWeight n b p s := by
  rw [droneStepWeight_def]
  refine mul_nonneg ?_ (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg n) b))
  cases s.1 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> linarith

private theorem sum_droneStepWeight {n b : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∑ s : DroneStepRand n b, droneStepWeight n b p s = 1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  have h1 : ∀ c : ℝ, ∑ _u : Fin b → Fin n, c * ((n : ℝ) ^ b)⁻¹ = c := fun c ↦ by
    have h := unifBatch_sum_const (b := b) hn c
    rw [← Finset.sum_mul, mul_comm] at *; linarith
  simp only [droneStepWeight_def, ↓reduceIte, Bool.false_eq_true, h1]; ring

private theorem droneWeight_nonneg {n b T : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ω : DroneSampleSpace n b T) : 0 ≤ droneWeight n b T p ω := by
  rw [droneWeight_def]
  exact mul_nonneg (Finset.prod_nonneg fun t _ ↦ droneStepWeight_nonneg hp0 hp1 (ω.1 t))
    (inv_nonneg.mpr (Nat.cast_nonneg n))

private theorem sum_droneWeight {n b T : ℕ} (hn : 1 ≤ n) (p : ℝ) :
    ∑ ω : DroneSampleSpace n b T, droneWeight n b T p ω = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Fintype.sum_prod_type]
  simp_rw [droneWeight_def, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hn0, mul_one]
  rw [← Fintype.prod_sum (fun (_ : Fin T) s ↦ droneStepWeight n b p s)]
  simp [sum_droneStepWeight hn p]

private theorem sum_ofReal_droneWeight {n b T : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ ω : DroneSampleSpace n b T, ENNReal.ofReal (droneWeight n b T p ω) = 1 := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ droneWeight_nonneg hp0 hp1 ω),
    sum_droneWeight hn p, ENNReal.ofReal_one]

/-- Finite product `PMF` on `DroneSampleSpace n b T` for $n \ge 1$ and $p \in [0, 1]$, combining
$T$ i.i.d. Bernoulli + uniform batch draws with a uniform output agent choice. -/
noncomputable def dronePMF (n b T : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (DroneSampleSpace n b T) :=
  PMF.ofFintype (fun ω ↦ ENNReal.ofReal (droneWeight n b T p ω))
    (sum_ofReal_droneWeight hn hp0 hp1)

@[simp] theorem dronePMF_apply (n b T : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (ω : DroneSampleSpace n b T) :
    dronePMF n b T hn p hp0 hp1 ω = ENNReal.ofReal (droneWeight n b T p ω) :=
  PMF.ofFintype_apply _ ω

/-- Probability measure on `DroneSampleSpace n b T` induced by `dronePMF`. -/
noncomputable def droneMeasure (n b T : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Measure (DroneSampleSpace n b T) := (dronePMF n b T hn p hp0 hp1).toMeasure

theorem droneMeasure_def (n b T : ℕ) (hn : 1 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    droneMeasure n b T hn p hp0 hp1 = (dronePMF n b T hn p hp0 hp1).toMeasure := by rfl

/-- `droneMeasure` is a probability measure for every $n \ge 1$ and $p \in [0, 1]$. -/
instance instIsProbabilityMeasureDroneMeasure (n b T : ℕ) (hn : 1 ≤ n) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsProbabilityMeasure (droneMeasure n b T hn p hp0 hp1) := by
  rw [droneMeasure_def]; infer_instance

/-! ### Finite expectations, conditional independence, and Multinomial moments -/

/-- Every Banach-valued function on `DroneSampleSpace n b T` is Bochner integrable under
`droneMeasure`. -/
theorem integrable_droneMeasure {E : Type*} [NormedAddCommGroup E] {n b T : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (φ : DroneSampleSpace n b T → E) :
    Integrable φ (droneMeasure n b T hn p hp0 hp1) := Integrable.of_finite

/-- Exact finite-sum formula for real expectations under `droneMeasure`. -/
theorem integral_droneMeasure_eq_sum {n b T : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (φ : DroneSampleSpace n b T → ℝ) :
    ∫ ω, φ ω ∂(droneMeasure n b T hn p hp0 hp1) =
      ∑ ω : DroneSampleSpace n b T, droneWeight n b T p ω * φ ω := by
  rw [MeasureTheory.integral_fintype (integrable_droneMeasure hn hp0 hp1 φ)]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hreal : (droneMeasure n b T hn p hp0 hp1).real {ω} = droneWeight n b T p ω := by
    rw [Measure.real_def, droneMeasure_def,
      PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton ω), dronePMF_apply,
      ENNReal.toReal_ofReal (droneWeight_nonneg hp0 hp1 ω)]
  rw [hreal, smul_eq_mul]

theorem integral_droneMeasure_finset_sum {ι : Type*} {n b T : ℕ} (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Finset ι) (g : ι → DroneSampleSpace n b T → ℝ) :
    ∫ ω, (∑ k ∈ s, g k ω) ∂(droneMeasure n b T hn p hp0 hp1) =
      ∑ k ∈ s, ∫ ω, g k ω ∂(droneMeasure n b T hn p hp0 hp1) := by
  simp_rw [integral_droneMeasure_eq_sum hn hp0 hp1, Finset.mul_sum]; exact Finset.sum_comm

private theorem integral_droneMeasure_traj {n b T : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (f : (Fin T → DroneStepRand n b) → ℝ) :
    ∫ ω, f ω.1 ∂(droneMeasure n b T hn p hp0 hp1) =
      ∑ traj : Fin T → DroneStepRand n b,
        (∏ r : Fin T, droneStepWeight n b p (traj r)) * f traj := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [integral_droneMeasure_eq_sum hn hp0 hp1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun traj _ ↦ ?_
  simp only [droneWeight_def, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn0]

/-- Averaging over the independent uniform output agent index $\omega_2 \in \mathrm{Fin}\, n$. -/
theorem integral_droneMeasure_out_avg {n b T : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (ψ : (Fin T → DroneStepRand n b) → Fin n → ℝ) :
    ∫ ω, ψ ω.1 ω.2 ∂(droneMeasure n b T hn p hp0 hp1) =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ψ ω.1 i ∂(droneMeasure n b T hn p hp0 hp1) := by
  simp_rw [fun i ↦ integral_droneMeasure_traj hn hp0 hp1 (fun traj ↦ ψ traj i)]
  rw [integral_droneMeasure_eq_sum hn hp0 hp1, Fintype.sum_prod_type, Finset.mul_sum,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun traj _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [droneWeight_def]; ring

private theorem sum_pi_prod_weight_eval {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (w : α → ℝ) (hw : ∑ a : α, w a = 1) (t : ι) (F : (ι → α) → α → ℝ)
    (hF : ∀ (g : ι → α) (a s : α), F (Function.update g t a) s = F g s) :
    ∑ g : ι → α, (∏ k : ι, w (g k)) * F g (g t) =
      ∑ g : ι → α, (∏ k : ι, w (g k)) * (∑ a : α, w a * F g a) := by
  classical
  let σ : (ι → α) × α ≃ (ι → α) × α :=
    { toFun := fun q ↦ (Function.update q.1 t q.2, q.1 t)
      invFun := fun q ↦ (Function.update q.1 t q.2, q.1 t)
      left_inv := fun ⟨g, a⟩ ↦ by simp [Function.update_idem, Function.update_eq_self]
      right_inv := fun ⟨g, a⟩ ↦ by simp [Function.update_idem, Function.update_eq_self] }
  have hprod_swap : ∀ (g : ι → α) (a : α),
      (∏ k : ι, w (Function.update g t a k)) * w (g t) = (∏ k : ι, w (g k)) * w a := fun g a ↦ by
    have herase : ∏ k ∈ Finset.univ.erase t, w (Function.update g t a k) =
        ∏ k ∈ Finset.univ.erase t, w (g k) :=
      Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    calc (∏ k : ι, w (Function.update g t a k)) * w (g t)
        = (w a * ∏ k ∈ Finset.univ.erase t, w (g k)) * w (g t) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t), Function.update_self,
            herase]
      _ = (w (g t) * ∏ k ∈ Finset.univ.erase t, w (g k)) * w a := by ring
      _ = (∏ k : ι, w (g k)) * w a := by
          rw [Finset.mul_prod_erase Finset.univ (fun k ↦ w (g k)) (Finset.mem_univ t)]
  calc ∑ g : ι → α, (∏ k : ι, w (g k)) * F g (g t)
      = ∑ g : ι → α, (∑ a : α, w a) * ((∏ k : ι, w (g k)) * F g (g t)) := by simp [hw]
    _ = ∑ q : (ι → α) × α, (∏ k : ι, w (q.1 k)) * w q.2 * F q.1 (q.1 t) := by
          rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ q : (ι → α) × α, (∏ k : ι, w ((σ q).1 k)) * w (σ q).2 * F (σ q).1 ((σ q).1 t) :=
          (Fintype.sum_equiv σ _ _ fun _ ↦ rfl).symm
    _ = ∑ q : (ι → α) × α, (∏ k : ι, w (q.1 k)) * w q.2 * F q.1 q.2 :=
          Finset.sum_congr rfl fun ⟨g, a⟩ _ ↦ by
            dsimp [σ]; rw [hprod_swap g a, Function.update_self, hF g a a]
    _ = ∑ g : ι → α, (∏ k : ι, w (g k)) * (∑ a : α, w a * F g a) := by
          rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Conditional expectation identity for step $t$: if $\Phi(\mathrm{traj}, s)$ depends on
$\mathrm{traj}$ only through coordinates $< t$, integrating $\Phi(\omega_1, \omega_1(t))$ equals
integrating its conditional expectation over $(\zeta^t, u^t)$. -/
theorem integral_droneMeasure_step_cond {n b T : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (t : Fin T) (Φ : (Fin T → DroneStepRand n b) → DroneStepRand n b → ℝ)
    (hΦ : ∀ traj₁ traj₂ : Fin T → DroneStepRand n b,
      (∀ k : Fin T, k.val < t.val → traj₁ k = traj₂ k) → ∀ s, Φ traj₁ s = Φ traj₂ s) :
    ∫ ω, Φ ω.1 (ω.1 t) ∂(droneMeasure n b T hn p hp0 hp1) =
      ∫ ω, (p * (((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, Φ ω.1 (true, u)) +
        (1 - p) * (((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, Φ ω.1 (false, u)))
        ∂(droneMeasure n b T hn p hp0 hp1) := by
  have hupd : ∀ (traj : Fin T → DroneStepRand n b) (a s : DroneStepRand n b),
      Φ (Function.update traj t a) s = Φ traj s := fun traj a s ↦
    hΦ _ _ (fun k hk ↦ Function.update_of_ne (Fin.ne_of_lt hk) ..) s
  have hstep_sum : ∀ traj : Fin T → DroneStepRand n b,
      ∑ s : DroneStepRand n b, droneStepWeight n b p s * Φ traj s =
        p * (((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, Φ traj (true, u)) +
          (1 - p) * (((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, Φ traj (false, u)) := fun traj ↦ by
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [droneStepWeight_def, ↓reduceIte, Bool.false_eq_true]
    congr 1 <;>
      { rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  rw [integral_droneMeasure_traj hn hp0 hp1 (fun traj ↦ Φ traj (traj t)),
    integral_droneMeasure_traj hn hp0 hp1 (fun traj ↦
      p * (((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, Φ traj (true, u)) +
        (1 - p) * (((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, Φ traj (false, u)))]
  simp_rw [← hstep_sum]
  exact sum_pi_prod_weight_eval (droneStepWeight n b p) (sum_droneStepWeight hn p) t Φ hupd

private theorem integral_droneMeasure_step_only {n b T : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (t : Fin T) (B : DroneStepRand n b → ℝ) :
    ∫ ω, B (ω.1 t) ∂(droneMeasure n b T hn p hp0 hp1) =
      p * (((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, B (true, u)) +
        (1 - p) * (((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, B (false, u)) := by
  rw [integral_droneMeasure_step_cond hn hp0 hp1 t (fun _ s ↦ B s) (fun _ _ _ _ ↦ rfl),
    integral_const]
  have hp_univ : (droneMeasure n b T hn p hp0 hp1).real Set.univ = 1 := by simp [Measure.real]
  rw [hp_univ, one_smul]

/-- Independence of step-$t$ randomness $\omega_1(t)$ from any random variable $A(\omega_1)$
measurable with respect to steps $< t$. -/
theorem integral_droneMeasure_step_indep {n b T : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (t : Fin T) (A : (Fin T → DroneStepRand n b) → ℝ)
    (hA : ∀ traj₁ traj₂ : Fin T → DroneStepRand n b,
      (∀ k : Fin T, k.val < t.val → traj₁ k = traj₂ k) → A traj₁ = A traj₂)
    (B : DroneStepRand n b → ℝ) :
    ∫ ω, A ω.1 * B (ω.1 t) ∂(droneMeasure n b T hn p hp0 hp1) =
      (∫ ω, A ω.1 ∂(droneMeasure n b T hn p hp0 hp1)) *
        (∫ ω, B (ω.1 t) ∂(droneMeasure n b T hn p hp0 hp1)) := by
  rw [integral_droneMeasure_step_cond hn hp0 hp1 t (fun traj s ↦ A traj * B s)
      (fun traj₁ traj₂ h s ↦ by rw [hA traj₁ traj₂ h]),
    integral_droneMeasure_step_only hn hp0 hp1 t B]
  have hfactor : ∀ traj : Fin T → DroneStepRand n b,
      p * (((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, A traj * B (true, u)) +
        (1 - p) * (((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, A traj * B (false, u)) =
      A traj * (p * (((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, B (true, u)) +
        (1 - p) * (((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, B (false, u))) := fun traj ↦ by
    simp_rw [← Finset.mul_sum]; ring
  simp_rw [hfactor]; rw [integral_mul_const]

/-- Bernoulli expectation at step $t$: $\mathbb{E}[\mathrm{ite}(\zeta^t, a, c)] = p a + (1 - p) c$.
-/
theorem integral_droneMeasure_bernoulli_ite {n b T : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (t : Fin T) (a c : ℝ) :
    ∫ ω, (if (ω.1 t).1 then a else c) ∂(droneMeasure n b T hn p hp0 hp1) =
      p * a + (1 - p) * c := by
  rw [integral_droneMeasure_step_only hn hp0 hp1 t (fun s ↦ if s.1 then a else c)]
  simp only [↓reduceIte, Bool.false_eq_true, unifBatch_sum_const hn]

/-! ### Uniform mini-batch and Binomial/Multinomial moment identities -/

private theorem unif_eval_one {n b : ℕ} (hn : 1 ≤ n) (r : Fin b) (φ : Fin n → ℝ) :
    ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, φ (u r) = (n : ℝ)⁻¹ * ∑ a : Fin n, φ a := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let w : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
  have hw : ∑ a : Fin n, w a = 1 := by simp [w, Finset.sum_const, mul_inv_cancel₀ hn0]
  have h := sum_pi_prod_weight_eval w hw r (fun _u a ↦ φ a) (fun _ _ _ ↦ rfl)
  simp_rw [show ∀ u : Fin b → Fin n, ∏ k : Fin b, w (u k) = ((n : ℝ) ^ b)⁻¹ from fun _ ↦ by
    simp [w, Finset.prod_const]] at h
  rw [Finset.mul_sum, h, ← Finset.sum_mul]
  have h1 : (∑ _u : Fin b → Fin n, ((n : ℝ) ^ b)⁻¹) = 1 := by
    have hc := unifBatch_sum_const (b := b) hn 1; rw [Finset.mul_sum] at hc; simpa using hc
  rw [h1, one_mul]; simp [w, ← Finset.mul_sum]

private theorem unif_eval_two {n b : ℕ} (hn : 1 ≤ n) {r₁ r₂ : Fin b} (hne : r₁ ≠ r₂)
    (ψ : Fin n → Fin n → ℝ) :
    ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, ψ (u r₁) (u r₂) =
      (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * ∑ a₁ : Fin n, ∑ a₂ : Fin n, ψ a₁ a₂ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let w : Fin n → ℝ := fun _ ↦ (n : ℝ)⁻¹
  have hw : ∑ a : Fin n, w a = 1 := by simp [w, Finset.sum_const, mul_inv_cancel₀ hn0]
  have h := sum_pi_prod_weight_eval w hw r₁ (fun u a₁ ↦ ψ a₁ (u r₂)) (fun u a s ↦ by
    rw [Function.update_of_ne hne.symm])
  simp_rw [show ∀ u : Fin b → Fin n, ∏ k : Fin b, w (u k) = ((n : ℝ) ^ b)⁻¹ from fun _ ↦ by
    simp [w, Finset.prod_const]] at h
  rw [Finset.mul_sum, h]; simp_rw [w, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  have h1 := unif_eval_one hn r₂ (fun a₂ ↦ ψ a₁ a₂)
  rw [Finset.mul_sum, Finset.mul_sum] at h1
  calc ∑ u : Fin b → Fin n, ((n : ℝ) ^ b)⁻¹ * ((n : ℝ)⁻¹ * ψ a₁ (u r₂))
      = (n : ℝ)⁻¹ * ∑ u : Fin b → Fin n, ((n : ℝ) ^ b)⁻¹ * ψ a₁ (u r₂) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = (n : ℝ)⁻¹ * ∑ a₂ : Fin n, (n : ℝ)⁻¹ * ψ a₁ a₂ := by rw [h1]
    _ = ∑ a₂ : Fin n, (n : ℝ)⁻¹ * (n : ℝ)⁻¹ * ψ a₁ a₂ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- First moment $\mathbb{E}_u[\xi_i(u) / (b q)] = 1$ when $n \ge 1$, $b \ge 1$, $q = 1 / n$. -/
theorem unifBatch_multinomial_mean {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) {q : ℝ}
    (hq : q = 1 / (n : ℝ)) (i : Fin n) :
    ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, (multinomialCount u i : ℝ) / ((b : ℝ) * q) = 1 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc]
  have hsum : ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, (multinomialCount u i : ℝ) =
      (b : ℝ) * (n : ℝ)⁻¹ := by
    simp_rw [multinomialCount_cast_eq_sum]; rw [Finset.sum_comm, Finset.mul_sum]
    simp_rw [unif_eval_one hn _ (fun a : Fin n ↦ if a = i then (1 : ℝ) else 0)]
    simp [Finset.sum_const]
  rw [hsum, hq]; field_simp [hn0, hb0]

/-- Centered mean $\mathbb{E}_u[\xi_i(u) / (b q) - 1] = 0$ over a uniform batch draw. -/
theorem unifBatch_multinomial_sub_one_mean {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) {q : ℝ}
    (hq : q = 1 / (n : ℝ)) (i : Fin n) :
    ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n,
      ((multinomialCount u i : ℝ) / ((b : ℝ) * q) - 1) = 0 := by
  rw [Finset.sum_sub_distrib, mul_sub, unifBatch_multinomial_mean hn hb hq i,
    unifBatch_sum_const hn, sub_self]

/-- Exact first moment $\mathbb{E}[\xi^t_i / (b q)] = 1$ under `droneMeasure`. -/
theorem integral_droneMeasure_multinomial_mean {n b T : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : q = 1 / (n : ℝ)) (t : Fin T) (i : Fin n) :
    ∫ ω, (multinomialCount (ω.1 t).2 i : ℝ) / ((b : ℝ) * q)
      ∂(droneMeasure n b T hn p hp0 hp1) = 1 := by
  rw [integral_droneMeasure_step_only hn hp0 hp1 t
    (fun s ↦ (multinomialCount s.2 i : ℝ) / ((b : ℝ) * q))]
  simp only [unifBatch_multinomial_mean hn hb hq i]; ring

/-- Exact centered second moment $\mathbb{E}_u[(\xi_i(u) / (b q) - 1)^2] = (n - 1) / b$ over a
uniform batch draw. -/
theorem unifBatch_multinomial_var {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) {q : ℝ}
    (hq : q = 1 / (n : ℝ)) (i : Fin n) :
    ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n,
      ((multinomialCount u i : ℝ) / ((b : ℝ) * q) - 1) ^ 2 = ((n : ℝ) - 1) / (b : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Y : (Fin b → Fin n) → Fin b → ℝ := fun u r ↦ (if u r = i then (1 : ℝ) else 0) - (n : ℝ)⁻¹
  have hY_mean : ∑ a : Fin n, ((if a = i then (1 : ℝ) else 0) - (n : ℝ)⁻¹) = 0 := by
    rw [Finset.sum_sub_distrib]; simp [Finset.sum_const, mul_inv_cancel₀ hn0]
  have hY_sq : ∑ a : Fin n, ((if a = i then (1 : ℝ) else 0) - (n : ℝ)⁻¹) ^ 2 =
      ((n : ℝ) - 1) / (n : ℝ) := by
    have hpt : ∀ a : Fin n, ((if a = i then (1 : ℝ) else 0) - (n : ℝ)⁻¹) ^ 2 =
        (if a = i then (1 : ℝ) else 0) * (1 - 2 * (n : ℝ)⁻¹) + ((n : ℝ)⁻¹) ^ 2 := fun a ↦ by
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, one_mul, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0]; ring
  have hdecomp : ∀ u : Fin b → Fin n,
      (multinomialCount u i : ℝ) / ((b : ℝ) * q) - 1 =
        ((n : ℝ) / (b : ℝ)) * ∑ r : Fin b, Y u r := by
    intro u; rw [hq, multinomialCount_cast_eq_sum]
    have hsumY : ∑ r : Fin b, Y u r =
        (∑ r : Fin b, if u r = i then (1 : ℝ) else 0) - (b : ℝ) * (n : ℝ)⁻¹ := by
      dsimp [Y]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [hsumY]; field_simp [hn0, hb0]
  have hpair : ∀ r₁ r₂ : Fin b,
      ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, Y u r₁ * Y u r₂ =
        if r₁ = r₂ then ((n : ℝ) - 1) / (n : ℝ) ^ 2 else 0 := by
    intro r₁ r₂; by_cases hrr : r₁ = r₂
    · subst hrr; simp only [↓reduceIte]; dsimp [Y]; simp_rw [← sq]
      rw [unif_eval_one hn r₁ (fun a : Fin n ↦ ((if a = i then (1 : ℝ) else 0) - (n : ℝ)⁻¹) ^ 2),
        hY_sq]; field_simp [hn0]
    · simp only [hrr, ↓reduceIte]; dsimp [Y]
      rw [unif_eval_two hn hrr (fun a₁ a₂ : Fin n ↦
        ((if a₁ = i then (1 : ℝ) else 0) - (n : ℝ)⁻¹) *
          ((if a₂ = i then (1 : ℝ) else 0) - (n : ℝ)⁻¹))]
      simp_rw [← Finset.mul_sum, hY_mean, mul_zero, Finset.sum_const_zero, mul_zero]
  have hsum_sq : ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, (∑ r : Fin b, Y u r) ^ 2 =
      (b : ℝ) * (((n : ℝ) - 1) / (n : ℝ) ^ 2) := by
    simp_rw [show ∀ u : Fin b → Fin n, (∑ r : Fin b, Y u r) ^ 2 =
      ∑ r₁ : Fin b, ∑ r₂ : Fin b, Y u r₁ * Y u r₂ from fun _ ↦ by rw [sq, Finset.sum_mul_sum]]
    rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin b → Fin n)))]
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum (s := (Finset.univ : Finset (Fin b))), hpair]
    simp [Finset.sum_const]
  simp_rw [hdecomp, mul_pow, ← Finset.mul_sum]; rw [mul_left_comm, hsum_sq]; field_simp [hn0, hb0]

/-- Exact centered second moment $\mathbb{E}[(\xi^t_i / (b q) - 1)^2] = (n - 1) / b$ and bound
$\le n / b$ under `droneMeasure`. -/
theorem integral_droneMeasure_multinomial_var {n b T : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : q = 1 / (n : ℝ)) (t : Fin T) (i : Fin n) :
    ∫ ω, ((multinomialCount (ω.1 t).2 i : ℝ) / ((b : ℝ) * q) - 1) ^ 2
        ∂(droneMeasure n b T hn p hp0 hp1) = ((n : ℝ) - 1) / (b : ℝ) ∧
      ∫ ω, ((multinomialCount (ω.1 t).2 i : ℝ) / ((b : ℝ) * q) - 1) ^ 2
        ∂(droneMeasure n b T hn p hp0 hp1) ≤ (n : ℝ) / (b : ℝ) := by
  have heq : ∫ ω, ((multinomialCount (ω.1 t).2 i : ℝ) / ((b : ℝ) * q) - 1) ^ 2
      ∂(droneMeasure n b T hn p hp0 hp1) = ((n : ℝ) - 1) / (b : ℝ) := by
    rw [integral_droneMeasure_step_only hn hp0 hp1 t
      (fun s ↦ ((multinomialCount s.2 i : ℝ) / ((b : ℝ) * q) - 1) ^ 2)]
    simp only [unifBatch_multinomial_var hn hb hq i]; ring
  exact ⟨heq, heq.le.trans (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg b))⟩

/-- Un-centered second moment $\mathbb{E}_u[(\xi_i(u) / (b q))^2] = 1 + (n - 1) / b$ over a
uniform batch draw. -/
theorem unifBatch_multinomial_sq {n b : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) {q : ℝ}
    (hq : q = 1 / (n : ℝ)) (i : Fin n) :
    ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n,
      ((multinomialCount u i : ℝ) / ((b : ℝ) * q)) ^ 2 = 1 + ((n : ℝ) - 1) / (b : ℝ) := by
  have hpt : ∀ u : Fin b → Fin n, ((multinomialCount u i : ℝ) / ((b : ℝ) * q)) ^ 2 =
      (((multinomialCount u i : ℝ) / ((b : ℝ) * q) - 1) ^ 2 +
        2 * ((multinomialCount u i : ℝ) / ((b : ℝ) * q) - 1)) + 1 := fun _ ↦ by ring
  simp_rw [hpt, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, mul_left_comm _ (2 : ℝ),
    unifBatch_multinomial_var hn hb hq i, unifBatch_multinomial_sub_one_mean hn hb hq i,
    unifBatch_sum_const hn]; ring

/-- Exact second moment $\mathbb{E}[(\xi^t_i / (b q))^2] = 1 + (n - 1) / b$ and bound
$\le (b + n) / b$ under `droneMeasure`. -/
theorem integral_droneMeasure_multinomial_sq {n b T : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : q = 1 / (n : ℝ)) (t : Fin T) (i : Fin n) :
    ∫ ω, ((multinomialCount (ω.1 t).2 i : ℝ) / ((b : ℝ) * q)) ^ 2
        ∂(droneMeasure n b T hn p hp0 hp1) = 1 + ((n : ℝ) - 1) / (b : ℝ) ∧
      ∫ ω, ((multinomialCount (ω.1 t).2 i : ℝ) / ((b : ℝ) * q)) ^ 2
        ∂(droneMeasure n b T hn p hp0 hp1) ≤ ((b : ℝ) + n) / (b : ℝ) := by
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have heq : ∫ ω, ((multinomialCount (ω.1 t).2 i : ℝ) / ((b : ℝ) * q)) ^ 2
      ∂(droneMeasure n b T hn p hp0 hp1) = 1 + ((n : ℝ) - 1) / (b : ℝ) := by
    rw [integral_droneMeasure_step_only hn hp0 hp1 t
      (fun s ↦ ((multinomialCount s.2 i : ℝ) / ((b : ℝ) * q)) ^ 2)]
    simp only [unifBatch_multinomial_sq hn hb hq i]; ring
  refine ⟨heq, heq.le.trans ?_⟩; rw [add_div, div_self hb0.ne']
  linarith [div_le_div_of_nonneg_right (by linarith : (n : ℝ) - 1 ≤ n) hb0.le]

private theorem norm_sum_sq_eq_sum_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (s : Finset ι) (z : ι → E) :
    ‖∑ r ∈ s, z r‖ ^ 2 = ∑ r₁ ∈ s, ∑ r₂ ∈ s, ⟪z r₁, z r₂⟫ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  exact Finset.sum_congr rfl fun r₁ _ ↦ inner_sum s z (z r₁)

/-- Vector-valued Multinomial variance bound over a uniform batch draw:
$\mathbb{E}_u\big\|\sum_{i=1}^n \big(\frac{\xi_i(u)}{b} v_i - \frac{1}{n} v_i\big)\big\|^2 \le
\frac{1}{b n} \sum_{i=1}^n \|v_i\|^2$. -/
theorem unifBatch_multinomial_vec_var_le {n b d : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n,
        ‖∑ i : Fin n, (((multinomialCount u i : ℝ) / (b : ℝ)) • v i -
          (1 / (n : ℝ)) • v i)‖ ^ 2 ≤
      (1 / ((b : ℝ) * n)) * ∑ i : Fin n, ‖v i‖ ^ 2 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  set vb : EuclideanSpace ℝ (Fin d) := (n : ℝ)⁻¹ • ∑ i : Fin n, v i
  have hvec_eq : ∀ u : Fin b → Fin n,
      ∑ i : Fin n, (((multinomialCount u i : ℝ) / (b : ℝ)) • v i - (1 / (n : ℝ)) • v i) =
        (b : ℝ)⁻¹ • ∑ r : Fin b, (v (u r) - vb) := fun u ↦ by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, smul_sub]; congr 1
    · simp_rw [div_eq_inv_mul, mul_smul, ← Finset.smul_sum, multinomialCount_cast_eq_sum,
        Finset.sum_smul]
      rw [Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_eq_single (u r)]
      · simp
      · intro i _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, inv_mul_cancel₀ hb0.ne', one_smul]
      simp [vb, one_div, Finset.smul_sum]
  have hzero_mean : ∑ a : Fin n, (v a - vb) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    dsimp [vb]; rw [smul_smul, mul_inv_cancel₀ hn0.ne', one_smul, sub_self]
  have hpair : ∀ r₁ r₂ : Fin b,
      ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, ⟪v (u r₁) - vb, v (u r₂) - vb⟫ =
        if r₁ = r₂ then (n : ℝ)⁻¹ * ∑ a : Fin n, ‖v a - vb‖ ^ 2 else 0 := fun r₁ r₂ ↦ by
    by_cases hrr : r₁ = r₂
    · subst hrr; simp only [↓reduceIte, real_inner_self_eq_norm_sq]
      exact unif_eval_one hn r₁ (fun a ↦ ‖v a - vb‖ ^ 2)
    · simp only [hrr, ↓reduceIte]
      rw [unif_eval_two hn hrr (fun a₁ a₂ ↦ ⟪v a₁ - vb, v a₂ - vb⟫)]
      have h0 : ∑ a₁ : Fin n, ∑ a₂ : Fin n, ⟪v a₁ - vb, v a₂ - vb⟫ = 0 := by
        simp_rw [← inner_sum]; rw [← sum_inner, hzero_mean, inner_zero_left]
      rw [h0, mul_zero]
  have hsum_expand : ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, ‖∑ r : Fin b, (v (u r) - vb)‖ ^ 2 =
      (b : ℝ) * ((n : ℝ)⁻¹ * ∑ a : Fin n, ‖v a - vb‖ ^ 2) := by
    simp_rw [norm_sum_sq_eq_sum_inner Finset.univ _]
    rw [Finset.sum_comm]; simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin b → Fin n)))]
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum (s := (Finset.univ : Finset (Fin b))), hpair]
    simp [Finset.sum_const]
  have hvar_le : ∑ a : Fin n, ‖v a - vb‖ ^ 2 ≤ ∑ a : Fin n, ‖v a‖ ^ 2 := by
    have h1 : ∑ a : Fin n, ‖v a - vb‖ ^ 2 =
        (∑ a : Fin n, ‖v a‖ ^ 2) - (n : ℝ) * ‖vb‖ ^ 2 := by
      simp_rw [norm_sub_sq_real, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← sum_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hsum_v : ∑ a : Fin n, v a = (n : ℝ) • vb := by
        dsimp [vb]; rw [smul_smul, mul_inv_cancel₀ hn0.ne', one_smul]
      rw [hsum_v, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
    linarith [mul_nonneg hn0.le (sq_nonneg ‖vb‖)]
  simp_rw [hvec_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb0.le), mul_pow,
    ← Finset.mul_sum]
  rw [mul_left_comm, hsum_expand]
  calc
    ((b : ℝ)⁻¹) ^ 2 * ((b : ℝ) * ((n : ℝ)⁻¹ * ∑ a : Fin n, ‖v a - vb‖ ^ 2))
        ≤ ((b : ℝ)⁻¹) ^ 2 * ((b : ℝ) * ((n : ℝ)⁻¹ * ∑ a : Fin n, ‖v a‖ ^ 2)) := by gcongr
    _ = (1 / ((b : ℝ) * n)) * ∑ i : Fin n, ‖v i‖ ^ 2 := by field_simp [hn0.ne', hb0.ne']

/-- Vector-valued Multinomial variance bound under `droneMeasure`. -/
theorem integral_droneMeasure_multinomial_vec_var_le {n b T d : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : Fin T)
    (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖∑ i : Fin n, (((multinomialCount (ω.1 t).2 i : ℝ) / (b : ℝ)) • v i -
        (1 / (n : ℝ)) • v i)‖ ^ 2 ∂(droneMeasure n b T hn p hp0 hp1) ≤
      (1 / ((b : ℝ) * n)) * ∑ i : Fin n, ‖v i‖ ^ 2 := by
  rw [integral_droneMeasure_step_only hn hp0 hp1 t
    (fun s ↦ ‖∑ i : Fin n, (((multinomialCount s.2 i : ℝ) / (b : ℝ)) • v i -
      (1 / (n : ℝ)) • v i)‖ ^ 2)]
  nlinarith [unifBatch_multinomial_vec_var_le hn hb v]

/-- Unbiasedness identity and Multinomial variance bound for the averaged recursive gradient
estimator. -/
theorem unifBatch_norm_add_multinomial_avg_sq_le {n b d : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) {q : ℝ}
    (hq : q = 1 / (n : ℝ)) (a : EuclideanSpace ℝ (Fin d))
    (v : Fin n → EuclideanSpace ℝ (Fin d)) :
    ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n,
        ‖a + (n : ℝ)⁻¹ • ∑ i : Fin n,
          (((multinomialCount u i : ℝ) / ((b : ℝ) * q) - 1) • v i)‖ ^ 2 ≤
      ‖a‖ ^ 2 + (1 / ((b : ℝ) * n)) * ∑ i : Fin n, ‖v i‖ ^ 2 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Z : (Fin b → Fin n) → EuclideanSpace ℝ (Fin d) := fun u ↦
    (n : ℝ)⁻¹ • ∑ i : Fin n, (((multinomialCount u i : ℝ) / ((b : ℝ) * q) - 1) • v i)
  have hZ_eq : ∀ u : Fin b → Fin n, Z u =
      ∑ i : Fin n, (((multinomialCount u i : ℝ) / (b : ℝ)) • v i - (1 / (n : ℝ)) • v i) := by
    intro u; dsimp [Z]; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_smul, one_smul, smul_sub, smul_smul, hq]
    have hcoeff : (n : ℝ)⁻¹ * ((multinomialCount u i : ℝ) / ((b : ℝ) * (1 / (n : ℝ)))) =
        (multinomialCount u i : ℝ) / (b : ℝ) := by field_simp [hn0, hb0]
    rw [hcoeff, one_div]
  have hcross : ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, ⟪a, Z u⟫ = 0 := by
    dsimp [Z]
    simp_rw [real_inner_smul_right, inner_sum, real_inner_smul_right, ← Finset.mul_sum]
    rw [mul_left_comm, Finset.sum_comm, Finset.mul_sum]
    have hzero : ∑ i : Fin n, ((n : ℝ) ^ b)⁻¹ *
        ∑ u : Fin b → Fin n, ((multinomialCount u i : ℝ) / ((b : ℝ) * q) - 1) * ⟪a, v i⟫ = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [← Finset.sum_mul, ← mul_assoc, unifBatch_multinomial_sub_one_mean hn hb hq i, zero_mul]
    rw [hzero, mul_zero]
  have hexp : ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, ‖a + Z u‖ ^ 2 =
      ‖a‖ ^ 2 + ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n, ‖Z u‖ ^ 2 := by
    have hpt : ∀ u : Fin b → Fin n,
        ‖a + Z u‖ ^ 2 = (‖a‖ ^ 2 + 2 * ⟪a, Z u⟫) + ‖Z u‖ ^ 2 := fun u ↦ norm_add_sq_real a _
    simp_rw [hpt, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, mul_left_comm _ (2 : ℝ),
      hcross, unifBatch_sum_const hn]
    ring
  rw [hexp]; simp_rw [hZ_eq]
  linarith [unifBatch_multinomial_vec_var_le hn hb v]

/-- Unbiasedness identity and Binomial variance bound for each agent's recursive gradient
estimator. -/
theorem unifBatch_norm_add_multinomial_sq_le {n b d : ℕ} (hn : 1 ≤ n) (hb : 1 ≤ b) {q : ℝ}
    (hq : q = 1 / (n : ℝ)) (i : Fin n) (a v : EuclideanSpace ℝ (Fin d)) :
    ((n : ℝ) ^ b)⁻¹ * ∑ u : Fin b → Fin n,
        ‖a + ((multinomialCount u i : ℝ) / ((b : ℝ) * q) - 1) • v‖ ^ 2 ≤
      ‖a‖ ^ 2 + ((n : ℝ) / (b : ℝ)) * ‖v‖ ^ 2 := by
  have hpt : ∀ u : Fin b → Fin n,
      ‖a + ((multinomialCount u i : ℝ) / ((b : ℝ) * q) - 1) • v‖ ^ 2 =
        (‖a‖ ^ 2 + 2 * (((multinomialCount u i : ℝ) / ((b : ℝ) * q) - 1) * ⟪a, v⟫)) +
          ((multinomialCount u i : ℝ) / ((b : ℝ) * q) - 1) ^ 2 * ‖v‖ ^ 2 := fun u ↦ by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hc1 : ((n : ℝ) ^ b)⁻¹ *
      ∑ u : Fin b → Fin n, ((multinomialCount u i : ℝ) / ((b : ℝ) * q) - 1) * ⟪a, v⟫ = 0 := by
    rw [← Finset.sum_mul, ← mul_assoc, unifBatch_multinomial_sub_one_mean hn hb hq i, zero_mul]
  have hc2 : ((n : ℝ) ^ b)⁻¹ *
      ∑ u : Fin b → Fin n, ((multinomialCount u i : ℝ) / ((b : ℝ) * q) - 1) ^ 2 * ‖v‖ ^ 2 =
      (((n : ℝ) - 1) / (b : ℝ)) * ‖v‖ ^ 2 := by
    rw [← Finset.sum_mul, ← mul_assoc, unifBatch_multinomial_var hn hb hq i]
  simp_rw [hpt, Finset.sum_add_distrib, mul_add, ← Finset.mul_sum, mul_left_comm _ (2 : ℝ),
    hc1, hc2, unifBatch_sum_const hn]
  have hle : ((n : ℝ) - 1) / (b : ℝ) ≤ (n : ℝ) / (b : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg b)
  nlinarith [sq_nonneg ‖v‖]

/-! ### Algorithm 4 (`DRONE`), conservation invariant, and `DFOExecution` -/

section DroneStateDefs

variable {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
  (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsHermitian)

/-- Local recursive gradient-estimator update in `DRONE` for a single step draw $s = (\zeta, u)$. -/
noncomputable def droneGradEst (q : ℝ) (b : ℕ) (X X' G : AgentMatrix n d)
    (s : DroneStepRand n b) : AgentMatrix n d :=
  if s.1 then aggGrad f X'
  else WithLp.toLp 2 fun i ↦
    G.ofLp i + ((multinomialCount s.2 i : ℝ) / ((b : ℝ) * q)) •
      (gradient (f i) (X'.ofLp i) - gradient (f i) (X.ofLp i))

theorem droneGradEst_def (q : ℝ) (b : ℕ) (X X' G : AgentMatrix n d) (s : DroneStepRand n b) :
    droneGradEst f q b X X' G s =
      if s.1 then aggGrad f X'
      else WithLp.toLp 2 fun i ↦
        G.ofLp i + ((multinomialCount s.2 i : ℝ) / ((b : ℝ) * q)) •
          (gradient (f i) (X'.ofLp i) - gradient (f i) (X.ofLp i)) := by rfl

@[simp] theorem droneGradEst_true (q : ℝ) (b : ℕ) (X X' G : AgentMatrix n d)
    (u : Fin b → Fin n) : droneGradEst f q b X X' G (true, u) = aggGrad f X' := by rfl

@[simp] theorem droneGradEst_false_ofLp (q : ℝ) (b : ℕ) (X X' G : AgentMatrix n d)
    (u : Fin b → Fin n) (i : Fin n) :
    (droneGradEst f q b X X' G (false, u)).ofLp i =
      G.ofLp i + ((multinomialCount u i : ℝ) / ((b : ℝ) * q)) •
        (gradient (f i) (X'.ofLp i) - gradient (f i) (X.ofLp i)) := by rfl

/-- State triple $(\mathbf{X}^t, \mathbf{G}^t, \mathbf{S}^t) \in (\mathbb{R}^{n \times d})^3$ of
`DRONE` along a sample path $\omega$. -/
noncomputable def droneState (η q : ℝ) (b K T : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ℕ → DroneSampleSpace n b T → AgentMatrix n d × AgentMatrix n d × AgentMatrix n d
  | 0, _ =>
      let X₀ : AgentMatrix n d := onesMul x₀; let G₀ : AgentMatrix n d := aggGrad f X₀
      (X₀, G₀, G₀)
  | t + 1, ω =>
      let st := droneState η q b K T x₀ t ω
      let X' := accGossip (st.1 - η • st.2.2) W hW K
      let G' := if ht : t < T then droneGradEst f q b st.1 X' st.2.1 (ω.1 ⟨t, ht⟩)
        else aggGrad f X'
      (X', G', accGossip (st.2.2 + G' - st.2.1) W hW K)

@[simp] theorem droneState_zero (η q : ℝ) (b K T : ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : DroneSampleSpace n b T) :
    droneState f W hW η q b K T x₀ 0 ω =
      (onesMul x₀, aggGrad f (onesMul x₀), aggGrad f (onesMul x₀)) := by rfl

theorem droneState_fst_succ (η q : ℝ) (b K T : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (ω : DroneSampleSpace n b T) :
    (droneState f W hW η q b K T x₀ (t + 1) ω).1 =
      accGossip ((droneState f W hW η q b K T x₀ t ω).1 -
        η • (droneState f W hW η q b K T x₀ t ω).2.2) W hW K := by rfl

theorem droneState_snd_fst_succ_of_lt (η q : ℝ) (b K T : ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    {t : ℕ} (ht : t < T) (ω : DroneSampleSpace n b T) :
    (droneState f W hW η q b K T x₀ (t + 1) ω).2.1 =
      droneGradEst f q b (droneState f W hW η q b K T x₀ t ω).1
        (droneState f W hW η q b K T x₀ (t + 1) ω).1
        (droneState f W hW η q b K T x₀ t ω).2.1 (ω.1 ⟨t, ht⟩) := by simp [droneState, ht]

theorem droneState_snd_snd_succ (η q : ℝ) (b K T : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (ω : DroneSampleSpace n b T) :
    (droneState f W hW η q b K T x₀ (t + 1) ω).2.2 =
      accGossip ((droneState f W hW η q b K T x₀ t ω).2.2 +
        (droneState f W hW η q b K T x₀ (t + 1) ω).2.1 -
        (droneState f W hW η q b K T x₀ t ω).2.1) W hW K := by rfl

/-- `droneState ... t ω` depends only on the random draws at steps $k < t$ (and is independent of
the output agent draw $\omega_2$). -/
theorem droneState_congr_lt (η q : ℝ) (b K T : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ)
    {ω₁ ω₂ : DroneSampleSpace n b T} (h : ∀ k : Fin T, k.val < t → ω₁.1 k = ω₂.1 k) :
    droneState f W hW η q b K T x₀ t ω₁ = droneState f W hW η q b K T x₀ t ω₂ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have iht := ih (fun k hk ↦ h k (Nat.lt_succ_of_lt hk))
    have hX' : (droneState f W hW η q b K T x₀ (t + 1) ω₁).1 =
        (droneState f W hW η q b K T x₀ (t + 1) ω₂).1 := by
      rw [droneState_fst_succ, droneState_fst_succ, iht]
    have hG' : (droneState f W hW η q b K T x₀ (t + 1) ω₁).2.1 =
        (droneState f W hW η q b K T x₀ (t + 1) ω₂).2.1 := by
      by_cases ht : t < T
      · rw [droneState_snd_fst_succ_of_lt f W hW η q b K T x₀ ht,
          droneState_snd_fst_succ_of_lt f W hW η q b K T x₀ ht, iht, hX',
          h ⟨t, ht⟩ (Nat.lt_succ_self t)]
      · simp [droneState, ht, iht]
    have hS' : (droneState f W hW η q b K T x₀ (t + 1) ω₁).2.2 =
        (droneState f W hW η q b K T x₀ (t + 1) ω₂).2.2 := by
      rw [droneState_snd_snd_succ, droneState_snd_snd_succ, iht, hG']
    exact Prod.ext hX' (Prod.ext hG' hS')

/-- Output point $\mathbf{x}^{\mathrm{out}}(\omega) = \mathbf{x}^T(\omega_2)$ of `DRONE`. -/
noncomputable def droneOut (η q : ℝ) (b K T : ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : DroneSampleSpace n b T) : EuclideanSpace ℝ (Fin d) :=
  (droneState f W hW η q b K T x₀ T ω).1.ofLp ω.2

theorem droneOut_def (η q : ℝ) (b K T : ℕ) (x₀ : EuclideanSpace ℝ (Fin d))
    (ω : DroneSampleSpace n b T) :
    droneOut f W hW η q b K T x₀ ω = (droneState f W hW η q b K T x₀ T ω).1.ofLp ω.2 := by rfl

end DroneStateDefs

/-- Deterministic gradient-tracking conservation law $\bar{\mathbf{s}}^t = \bar{\mathbf{g}}^t$ for
every step $t$ and every sample path $\omega$. -/
theorem droneState_meanVec_S {n d : ℕ} {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : DroneSampleSpace n b T) :
    meanVec (droneState f W hW.isHermitian η q b K T x₀ t ω).2.2 =
      meanVec (droneState f W hW.isHermitian η q b K T x₀ t ω).2.1 := by
  induction t with | zero => rfl | succ t ih =>
    rw [droneState_snd_snd_succ, meanVec_accGossip hW, meanVec_sub, meanVec_add, ih,
      add_sub_cancel_left]

/-- Mean iterate recursion $\bar{\mathbf{x}}^{t+1} = \bar{\mathbf{x}}^t - \eta \bar{\mathbf{s}}^t$
for `DRONE`. -/
theorem droneState_meanVec_X_succ {n d : ℕ} {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : DroneSampleSpace n b T) :
    meanVec (droneState f W hW.isHermitian η q b K T x₀ (t + 1) ω).1 =
      meanVec (droneState f W hW.isHermitian η q b K T x₀ t ω).1 -
        η • meanVec (droneState f W hW.isHermitian η q b K T x₀ t ω).2.2 := by
  rw [droneState_fst_succ, meanVec_accGossip hW, meanVec_sub, meanVec_smul]

/-! ### Explicit `DFOExecution` trace and communication/time/LFO complexity formulas -/

section DroneDFO

variable {n d : ℕ}

section LocalStepMemHelpers

variable (G : SimpleGraph (Fin n)) (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)

private noncomputable def localStepNext (M : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    DFOStep n d → Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))
  | DFOStep.comp q => fun i ↦ Submodule.span ℝ ((M i : Set _) ∪ (gradient (f i) '' (q i : Set _)))
  | DFOStep.comm => fun i ↦ Submodule.span ℝ (⋃ (j : Fin n) (_ : G.Adj i j ∨ j = i), (M j : Set _))

private noncomputable def localStepMem (M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    (steps : List (DFOStep n d)) →
      Fin (steps.length + 1) → Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))
  | [], _ => M₀
  | s :: rest, r =>
      if h : r.val = 0 then M₀
      else localStepMem (localStepNext G f M₀ s) rest
        ⟨r.val - 1, Nat.sub_lt_right_of_lt_add (Nat.pos_of_ne_zero h) r.isLt⟩

private noncomputable def localCommIter (M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))) :
    ℕ → Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))
  | 0 => M₀
  | k + 1 => localStepNext G f (localCommIter M₀ k) DFOStep.comm

private theorem localStepMem_zero_eq (M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (steps : List (DFOStep n d)) (r : Fin (steps.length + 1)) (hr : r.val = 0) :
    localStepMem G f M₀ steps r = M₀ := by cases steps <;> simp [localStepMem, hr]

private theorem localStepMem_succ (M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (s : DFOStep n d) (rest : List (DFOStep n d)) (k : ℕ) (hk : k + 1 < (s :: rest).length + 1) :
    localStepMem G f M₀ (s :: rest) ⟨k + 1, hk⟩ =
      localStepMem G f (localStepNext G f M₀ s) rest ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := by
  simp [localStepMem]

private theorem localStepMem_last_cons (M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (s : DFOStep n d) (rest : List (DFOStep n d)) :
    localStepMem G f M₀ (s :: rest) (Fin.last (s :: rest).length) =
      localStepMem G f (localStepNext G f M₀ s) rest (Fin.last rest.length) := by
  simp [localStepMem, Fin.last]

private theorem localStepMem_last_append (M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (s₁ s₂ : List (DFOStep n d)) :
    localStepMem G f M₀ (s₁ ++ s₂) (Fin.last (s₁ ++ s₂).length) =
      localStepMem G f (localStepMem G f M₀ s₁ (Fin.last s₁.length)) s₂ (Fin.last s₂.length) := by
  induction s₁ generalizing M₀ with | nil => simp [localStepMem] | cons s rest ih =>
    rw [List.cons_append, localStepMem_last_cons, localStepMem_last_cons, ih]

private theorem localStepMem_le_last (M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (steps : List (DFOStep n d)) (i : Fin n) :
    M₀ i ≤ localStepMem G f M₀ steps (Fin.last steps.length) i := by
  induction steps generalizing M₀ with | nil => exact le_rfl | cons s rest ih =>
    rw [localStepMem_last_cons]; refine le_trans ?_ (ih _)
    cases s with
    | comp q => exact fun _ hx ↦ Submodule.subset_span (Or.inl hx)
    | comm => exact fun _ hx ↦
        Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Or.inr rfl, hx⟩⟩)

private theorem localStepMem_valid_cons {M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {s : DFOStep n d} {rest : List (DFOStep n d)}
    (hs : ∀ q, s = DFOStep.comp q → ∀ i : Fin n, ∀ x ∈ q i, x ∈ M₀ i)
    (hrest : ValidDFOMemory G f rest (localStepMem G f (localStepNext G f M₀ s) rest)) :
    ValidDFOMemory G f (s :: rest) (localStepMem G f M₀ (s :: rest)) := by
  rw [validDFOMemory_def] at hrest ⊢; intro r hr
  rcases r with _ | r
  · cases s with
    | comp q =>
      intro i; refine ⟨hs q rfl i, ?_⟩
      change localStepMem G f M₀ (DFOStep.comp q :: rest) ⟨1, _⟩ i ≤ _
      rw [localStepMem_succ, localStepMem_zero_eq G f _ _ _ rfl, localStepMem_zero_eq G f _ _ _ rfl]
      exact le_rfl
    | comm =>
      intro i; change localStepMem G f M₀ (DFOStep.comm :: rest) ⟨1, _⟩ i ≤ _
      rw [localStepMem_succ, localStepMem_zero_eq G f _ _ _ rfl, localStepMem_zero_eq G f _ _ _ rfl]
      exact le_rfl
  · simpa [localStepMem_succ G f M₀ s rest r (Nat.lt_succ_of_lt hr),
      localStepMem_succ G f M₀ s rest (r + 1) (Nat.succ_lt_succ hr)] using
      hrest r (Nat.lt_of_succ_lt_succ hr)

private theorem localStepMem_valid_append {M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))}
    {s₁ s₂ : List (DFOStep n d)} (h₁ : ValidDFOMemory G f s₁ (localStepMem G f M₀ s₁))
    (h₂ : ValidDFOMemory G f s₂
      (localStepMem G f (localStepMem G f M₀ s₁ (Fin.last s₁.length)) s₂)) :
    ValidDFOMemory G f (s₁ ++ s₂) (localStepMem G f M₀ (s₁ ++ s₂)) := by
  induction s₁ generalizing M₀ with | nil => simpa [localStepMem] using h₂ | cons s rest ih =>
    rw [List.cons_append]; rw [validDFOMemory_def] at h₁
    have hs : ∀ q, s = DFOStep.comp q → ∀ i : Fin n, ∀ x ∈ q i, x ∈ M₀ i := by
      intro q hsq i x hx; subst hsq; simpa [localStepMem] using (h₁ 0 (Nat.zero_lt_succ _) i).1 x hx
    have hrest : ValidDFOMemory G f rest (localStepMem G f (localStepNext G f M₀ s) rest) := by
      rw [validDFOMemory_def]; intro r hr
      simpa [localStepMem_succ G f M₀ s rest r (Nat.lt_succ_of_lt (Nat.succ_lt_succ hr)),
        localStepMem_succ G f M₀ s rest (r + 1) (Nat.succ_lt_succ (Nat.succ_lt_succ hr))] using
        h₁ (r + 1) (Nat.succ_lt_succ hr)
    rw [localStepMem_last_cons] at h₂; exact localStepMem_valid_cons G f hs (ih hrest h₂)

private theorem localStepMem_last_replicate_comm
    (M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))) (K : ℕ) :
    localStepMem G f M₀ (List.replicate K DFOStep.comm)
      (Fin.last (List.replicate K DFOStep.comm).length) = localCommIter G f M₀ K := by
  induction K generalizing M₀ with
  | zero => simp [localStepMem, localCommIter]
  | succ k ih =>
    rw [List.replicate_succ, localStepMem_last_cons, ih]
    have hshift : ∀ m, localCommIter G f (localStepNext G f M₀ DFOStep.comm) m =
        localCommIter G f M₀ (m + 1) :=
      fun m ↦ by induction m with | zero => rfl | succ m ihm => simp [localCommIter, ihm]
    exact hshift k

end LocalStepMemHelpers

private theorem localStepMem_replicate_comm {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    {Y₀ : AgentMatrix n d} (hY₀ : ∀ i : Fin n, Y₀.ofLp i ∈ M₀ i) (K : ℕ) :
    let sc : List (DFOStep n d) := List.replicate K DFOStep.comm
    ValidDFOMemory G f sc (localStepMem G f M₀ sc) ∧
      (∀ i : Fin n, (accGossip Y₀ W hW.isHermitian K).ofLp i ∈
        localStepMem G f M₀ sc (Fin.last sc.length) i) := by
  have hmono : ∀ k i, localCommIter G f M₀ k i ≤ localCommIter G f M₀ (k + 1) i := fun _ i _ hx ↦
    Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨Or.inr rfl, hx⟩⟩)
  have hacc : ∀ k : ℕ, (∀ i, (accGossip Y₀ W hW.isHermitian k).ofLp i ∈ localCommIter G f M₀ k i) ∧
      (∀ i, (accGossip Y₀ W hW.isHermitian (k + 1)).ofLp i ∈ localCommIter G f M₀ (k + 1) i) := by
    intro k; induction k with
    | zero =>
      refine ⟨by simpa [accGossip_zero, localCommIter] using hY₀, fun i ↦ ?_⟩; rw [accGossip_one]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (mixMul_mem_commSpan hW hY₀ i))
        (Submodule.smul_mem _ _ (hmono 0 i (hY₀ i)))
    | succ k ih =>
      refine ⟨ih.2, fun i ↦ ?_⟩; rw [accGossip_add_two]
      exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (mixMul_mem_commSpan hW ih.2 i))
        (Submodule.smul_mem _ _ (hmono (k + 1) i (hmono k i (ih.1 i))))
  have hval : ∀ k (M : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d))),
      ValidDFOMemory G f (List.replicate k DFOStep.comm)
        (localStepMem G f M (List.replicate k DFOStep.comm)) := by
    intro k; induction k with
    | zero => intro M; rw [validDFOMemory_def]; intro r hr; cases hr
    | succ k ih =>
      intro M; rw [List.replicate_succ]
      exact localStepMem_valid_cons G f (fun _ h ↦ by cases h) (ih _)
  refine ⟨hval K M₀, fun i ↦ ?_⟩
  rw [localStepMem_last_replicate_comm G f M₀ K]; exact (hacc K).1 i

private noncomputable def droneStepQueries {b : ℕ} (X X' : AgentMatrix n d)
    (s : DroneStepRand n b) (i : Fin n) : Finset (EuclideanSpace ℝ (Fin d)) :=
  if s.1 then {X'.ofLp i}
  else if 0 < multinomialCount s.2 i then {X'.ofLp i, X.ofLp i} else ∅

private noncomputable def droneIterSteps (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsHermitian) (η q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : DroneSampleSpace n b T) : ℕ → List (DFOStep n d)
  | 0 => [DFOStep.comp fun _ ↦ {x₀}]
  | t + 1 =>
      let st := droneState f W hW η q b K T x₀ t ω
      let X' := (droneState f W hW η q b K T x₀ (t + 1) ω).1
      let qt : Fin n → Finset (EuclideanSpace ℝ (Fin d)) :=
        if ht : t < T then droneStepQueries st.1 X' (ω.1 ⟨t, ht⟩) else fun i ↦ {X'.ofLp i}
      droneIterSteps f W hW η q b K T x₀ ω t ++ List.replicate K DFOStep.comm ++
        [DFOStep.comp qt] ++ List.replicate K DFOStep.comm

private theorem drone_mem_invariant {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : DroneSampleSpace n b T) (t : ℕ) :
    let M₀ : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun _ ↦ Submodule.span ℝ {x₀}
    let steps := droneIterSteps f W hW.isHermitian η q b K T x₀ ω t
    let mem := localStepMem G f M₀ steps
    ValidDFOMemory G f steps mem ∧
      (∀ i : Fin n,
        (droneState f W hW.isHermitian η q b K T x₀ t ω).1.ofLp i ∈ mem (Fin.last steps.length) i ∧
        (droneState f W hW.isHermitian η q b K T x₀ t ω).2.1.ofLp i ∈
          mem (Fin.last steps.length) i ∧
        (droneState f W hW.isHermitian η q b K T x₀ t ω).2.2.ofLp i ∈
          mem (Fin.last steps.length) i) := by
  classical
  intro M₀
  have hcomp_valid : ∀ (M : Fin n → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
      (qt : Fin n → Finset (EuclideanSpace ℝ (Fin d))), (∀ i, ∀ x ∈ qt i, x ∈ M i) →
      ValidDFOMemory G f [DFOStep.comp qt] (localStepMem G f M [DFOStep.comp qt]) ∧
        (∀ i, ∀ x ∈ qt i, gradient (f i) x ∈
          localStepMem G f M [DFOStep.comp qt] (Fin.last [DFOStep.comp qt].length) i) := by
    intro M qt hqt
    refine ⟨localStepMem_valid_cons G f (by rintro _ ⟨⟩; exact hqt)
      (by rw [validDFOMemory_def]; intro r hr; cases hr), fun i x hx ↦ ?_⟩
    rw [localStepMem_last_cons]; simp only [localStepMem, localStepNext]
    exact Submodule.subset_span (Or.inr ⟨x, Finset.mem_coe.mpr hx, rfl⟩)
  induction t with
  | zero =>
    obtain ⟨hv0, hg0⟩ := hcomp_valid M₀ (fun _ ↦ {x₀})
      (fun _ x hx ↦ by rw [Finset.mem_singleton.mp hx]; exact Submodule.subset_span rfl)
    refine ⟨hv0, fun i ↦ ?_⟩; simp only [droneState_zero, onesMul_ofLp, aggGrad_ofLp]
    exact ⟨localStepMem_le_last G f M₀ _ i (Submodule.subset_span rfl),
      hg0 i x₀ (Finset.mem_singleton_self x₀), hg0 i x₀ (Finset.mem_singleton_self x₀)⟩
  | succ t ih =>
    obtain ⟨hval_t, hmem_t⟩ := ih
    set st_list := droneIterSteps f W hW.isHermitian η q b K T x₀ ω t
    set Mt := localStepMem G f M₀ st_list (Fin.last st_list.length)
    set st := droneState f W hW.isHermitian η q b K T x₀ t ω
    set st' := droneState f W hW.isHermitian η q b K T x₀ (t + 1) ω
    set sc : List (DFOStep n d) := List.replicate K DFOStep.comm
    obtain ⟨hv_c1, hX'_c1⟩ := localStepMem_replicate_comm hW f Mt (Y₀ := st.1 - η • st.2.2)
      (fun i ↦ Submodule.sub_mem _ (hmem_t i).1 (Submodule.smul_mem _ _ (hmem_t i).2.2)) K
    set M1 := localStepMem G f M₀ (st_list ++ sc) (Fin.last (st_list ++ sc).length)
    have hM1_eq : M1 = localStepMem G f Mt sc (Fin.last sc.length) :=
      localStepMem_last_append G f M₀ st_list sc
    have hMt_le_M1 : ∀ i, Mt i ≤ M1 i := fun i ↦ by
      rw [hM1_eq]; exact localStepMem_le_last G f Mt sc i
    have hX'_M1 : ∀ i, st'.1.ofLp i ∈ M1 i := fun i ↦ by
      rw [hM1_eq, droneState_fst_succ]; exact hX'_c1 i
    set qt : Fin n → Finset (EuclideanSpace ℝ (Fin d)) :=
      if ht : t < T then droneStepQueries st.1 st'.1 (ω.1 ⟨t, ht⟩) else fun i ↦ {st'.1.ofLp i}
    have hqt_M1 : ∀ i, ∀ x ∈ qt i, x ∈ M1 i := by
      intro i x hx; dsimp [qt] at hx; split_ifs at hx with ht
      · dsimp [droneStepQueries] at hx; split_ifs at hx with hζ hξ
        · rw [Finset.mem_singleton.mp hx]; exact hX'_M1 i
        · rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hX'_M1 i
          · rw [Finset.mem_singleton.mp hx']; exact hMt_le_M1 i (hmem_t i).1
        · simp at hx
      · rw [Finset.mem_singleton.mp hx]; exact hX'_M1 i
    obtain ⟨hv_cp, hg_cp⟩ := hcomp_valid M1 qt hqt_M1
    set M2 := localStepMem G f M₀ ((st_list ++ sc) ++ [DFOStep.comp qt])
      (Fin.last ((st_list ++ sc) ++ [DFOStep.comp qt]).length)
    have hM2_eq : M2 = localStepMem G f M1 [DFOStep.comp qt] (Fin.last [DFOStep.comp qt].length) :=
      localStepMem_last_append G f M₀ (st_list ++ sc) [DFOStep.comp qt]
    have hM1_le_M2 : ∀ i, M1 i ≤ M2 i := fun i ↦ by
      rw [hM2_eq]; exact localStepMem_le_last G f M1 [DFOStep.comp qt] i
    have hG'_M2 : ∀ i, st'.2.1.ofLp i ∈ M2 i := by
      intro i; rw [hM2_eq]
      by_cases ht : t < T
      · have hG'eq : st'.2.1 = droneGradEst f q b st.1 st'.1 st.2.1 (ω.1 ⟨t, ht⟩) :=
          droneState_snd_fst_succ_of_lt f W hW.isHermitian η q b K T x₀ ht ω
        rw [hG'eq]
        rcases hs_eq : ω.1 ⟨t, ht⟩ with ⟨ζ, u⟩
        cases ζ
        · simp only [droneGradEst_false_ofLp]
          by_cases hξ : 0 < multinomialCount u i
          · exact Submodule.add_mem _ (localStepMem_le_last G f M1 _ i (hMt_le_M1 i (hmem_t i).2.1))
              (Submodule.smul_mem _ _ (Submodule.sub_mem _
                (hg_cp i _ (by simp [qt, ht, droneStepQueries, hs_eq, hξ]))
                (hg_cp i _ (by simp [qt, ht, droneStepQueries, hs_eq, hξ]))))
          · have hξ0 : multinomialCount u i = 0 := by omega
            rw [hξ0, Nat.cast_zero, zero_div, zero_smul, add_zero]
            exact localStepMem_le_last G f M1 _ i (hMt_le_M1 i (hmem_t i).2.1)
        · simp only [droneGradEst_true, aggGrad_ofLp]
          exact hg_cp i _ (by simp [qt, ht, droneStepQueries, hs_eq])
      · have hG'eq : st'.2.1 = aggGrad f st'.1 := by simp [st', droneState, ht]
        rw [hG'eq, aggGrad_ofLp]; exact hg_cp i _ (by simp [qt, ht])
    obtain ⟨hv_c2, hS'_c2⟩ := localStepMem_replicate_comm hW f M2 (Y₀ := st.2.2 + st'.2.1 - st.2.1)
      (fun i ↦ Submodule.sub_mem _
        (Submodule.add_mem _ (hM1_le_M2 i (hMt_le_M1 i (hmem_t i).2.2)) (hG'_M2 i))
        (hM1_le_M2 i (hMt_le_M1 i (hmem_t i).2.1))) K
    have hv_all := localStepMem_valid_append G f
      (localStepMem_valid_append G f (localStepMem_valid_append G f hval_t hv_c1) hv_cp) hv_c2
    refine ⟨hv_all, fun i ↦ ?_⟩
    change st'.1.ofLp i ∈ localStepMem G f M₀ (((st_list ++ sc) ++ [DFOStep.comp qt]) ++ sc)
          (Fin.last (((st_list ++ sc) ++ [DFOStep.comp qt]) ++ sc).length) i ∧
      st'.2.1.ofLp i ∈ localStepMem G f M₀ (((st_list ++ sc) ++ [DFOStep.comp qt]) ++ sc)
          (Fin.last (((st_list ++ sc) ++ [DFOStep.comp qt]) ++ sc).length) i ∧
      st'.2.2.ofLp i ∈ localStepMem G f M₀ (((st_list ++ sc) ++ [DFOStep.comp qt]) ++ sc)
          (Fin.last (((st_list ++ sc) ++ [DFOStep.comp qt]) ++ sc).length) i
    rw [localStepMem_last_append]
    exact ⟨localStepMem_le_last G f M2 sc i (hM1_le_M2 i (hX'_M1 i)),
      localStepMem_le_last G f M2 sc i (hG'_M2 i),
      by rw [droneState_snd_snd_succ]; exact hS'_c2 i⟩

/-- Sample-path discrete `DFOExecution` realizing $T$ iterations of `DRONE` over network $G$. -/
noncomputable def droneDFOExecution {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : DroneSampleSpace n b T) :
    DFOExecution G f x₀ where
  steps := droneIterSteps f W hW.isHermitian η q b K T x₀ ω T
  mem := localStepMem G f (fun _ ↦ Submodule.span ℝ {x₀})
    (droneIterSteps f W hW.isHermitian η q b K T x₀ ω T)
  init_mem := fun _ ↦ by rw [localStepMem_zero_eq G f _ _ 0 rfl]
  valid := (drone_mem_invariant hW f η q b K T x₀ ω T).1
  outVec := fun i ↦ (droneState f W hW.isHermitian η q b K T x₀ T ω).1.ofLp i
  out_mem := fun i ↦ ((drone_mem_invariant hW f η q b K T x₀ ω T).2 i).1

@[simp] theorem droneDFOExecution_outVec {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : DroneSampleSpace n b T) (i : Fin n) :
    (droneDFOExecution hW f η q b K T x₀ ω).outVec i =
      (droneState f W hW.isHermitian η q b K T x₀ T ω).1.ofLp i := by rfl

theorem droneDFOExecution_out_eq_droneOut {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : DroneSampleSpace n b T) :
    (droneDFOExecution hW f η q b K T x₀ ω).outVec ω.2 =
      droneOut f W hW.isHermitian η q b K T x₀ ω := by rfl

private theorem replicate_comm_cost (K : ℕ) :
    dfoCommRounds (List.replicate K (DFOStep.comm : DFOStep n d)) = K ∧
      (∀ τ : ℝ, dfoTimeCost τ (List.replicate K (DFOStep.comm : DFOStep n d)) = (K : ℝ) * τ) ∧
      dfoLFOCalls (List.replicate K (DFOStep.comm : DFOStep n d)) = 0 := by
  induction K with
  | zero => exact ⟨by simp, fun _ ↦ by simp, by simp⟩
  | succ k ih =>
    obtain ⟨hC, hT, hL⟩ := ih
    refine ⟨by simp [List.replicate_succ, hC], fun τ ↦ ?_, by simp [List.replicate_succ, hL]⟩
    rw [List.replicate_succ, dfoTimeCost_cons_comm, hT τ, Nat.cast_add, Nat.cast_one]; ring

/-- Exact communication complexity $2 K T$ of `droneDFOExecution` on every sample path $\omega$. -/
theorem droneDFOExecution_commRounds {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : DroneSampleSpace n b T) :
    dfoCommRounds (droneDFOExecution hW f η q b K T x₀ ω).steps = 2 * K * T := by
  suffices h : ∀ t : ℕ,
      dfoCommRounds (droneIterSteps f W hW.isHermitian η q b K T x₀ ω t) = 2 * K * t from h T
  obtain ⟨hrepC, _, _⟩ := replicate_comm_cost (n := n) (d := d) K
  intro t; induction t with
  | zero => simp [droneIterSteps]
  | succ t ih =>
    simp only [droneIterSteps, dfoCommRounds_append, ih, hrepC, dfoCommRounds_cons_comp,
      dfoCommRounds_nil, add_zero]; ring

/-- Exact elapsed time $(T + 1) + 2 K T \tau$ of `droneDFOExecution` on every sample path $\omega$.
-/
theorem droneDFOExecution_timeCost {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix G γ W)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (η q τ : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ω : DroneSampleSpace n b T) :
    dfoTimeCost τ (droneDFOExecution hW f η q b K T x₀ ω).steps =
      (T + 1 : ℝ) + (2 * K * T : ℝ) * τ := by
  suffices h : ∀ t : ℕ, dfoTimeCost τ (droneIterSteps f W hW.isHermitian η q b K T x₀ ω t) =
      (t + 1 : ℝ) + (2 * K * t : ℝ) * τ from h T
  obtain ⟨_, hrepT, _⟩ := replicate_comm_cost (n := n) (d := d) K
  intro t; induction t with
  | zero => simp [droneIterSteps]
  | succ t ih =>
    simp only [droneIterSteps, dfoTimeCost_append, ih, hrepT τ, dfoTimeCost_cons_comp,
      dfoTimeCost_nil, add_zero, Nat.cast_add, Nat.cast_one]; ring

private theorem sum_droneStepQueries_card_le {b : ℕ} (X X' : AgentMatrix n d)
    (s : DroneStepRand n b) :
    ∑ i : Fin n, (droneStepQueries X X' s i).card ≤ if s.1 then n else 2 * b := by
  classical
  dsimp [droneStepQueries]
  cases hζ : s.1
  · simp only [Bool.false_eq_true, ↓reduceIte]
    calc ∑ i : Fin n, (if 0 < multinomialCount s.2 i then ({X'.ofLp i, X.ofLp i} : Finset _)
          else ∅).card
        ≤ ∑ i : Fin n, 2 * multinomialCount s.2 i := Finset.sum_le_sum fun i _ ↦ by
          split_ifs with hξ
          · have hcard : ({X'.ofLp i, X.ofLp i} : Finset _).card ≤ 2 := Finset.card_le_two
            omega
          · simp
      _ = 2 * ∑ i : Fin n, multinomialCount s.2 i := (Finset.mul_sum ..).symm
      _ = 2 * b := by rw [sum_multinomialCount]
  · simp

/-- Expected LFO call bound for `droneDFOExecution` over $T$ iterations:
$\mathbb{E}[\mathrm{dfoLFOCalls}] \le n + 2 T (p n + (1 - p) b)$. -/
theorem integral_droneDFOExecution_lfoCalls_le {G : SimpleGraph (Fin n)} {γ : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ} (hn : 1 ≤ n) (hW : IsMixingMatrix G γ W)
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (η q : ℝ) (b K T : ℕ) (x₀ : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, (dfoLFOCalls (droneDFOExecution hW f η q b K T x₀ ω).steps : ℝ)
        ∂(droneMeasure n b T hn p hp0 hp1) ≤
      (n : ℝ) + 2 * (T : ℝ) * (p * (n : ℝ) + (1 - p) * (b : ℝ)) := by
  obtain ⟨_, _, hrepL⟩ := replicate_comm_cost (n := n) (d := d) K
  have hpt : ∀ (t : ℕ) (ht : t ≤ T) (ω : DroneSampleSpace n b T),
      (dfoLFOCalls (droneIterSteps f W hW.isHermitian η q b K T x₀ ω t) : ℝ) ≤
        (n : ℝ) + ∑ k ∈ Finset.univ.filter (fun k : Fin T ↦ k.val < t),
          if (ω.1 k).1 then (n : ℝ) else 2 * (b : ℝ) := by
    intro t ht ω; induction t with
    | zero => simp [droneIterSteps, Finset.sum_const]
    | succ t ih =>
      have ht_lt : t < T := Nat.lt_of_succ_le ht
      have iht := ih (Nat.le_of_lt ht_lt)
      set Xt := (droneState f W hW.isHermitian η q b K T x₀ t ω).1
      set Xt' := (droneState f W hW.isHermitian η q b K T x₀ (t + 1) ω).1
      have hstep : dfoLFOCalls (droneIterSteps f W hW.isHermitian η q b K T x₀ ω (t + 1)) =
          dfoLFOCalls (droneIterSteps f W hW.isHermitian η q b K T x₀ ω t) +
            ∑ i : Fin n, (droneStepQueries Xt Xt' (ω.1 ⟨t, ht_lt⟩) i).card := by
        simp [droneIterSteps, ht_lt, hrepL, add_comm, Xt, Xt']
      have hcard_le : ((∑ i : Fin n,
          (droneStepQueries Xt Xt' (ω.1 ⟨t, ht_lt⟩) i).card : ℕ) : ℝ) ≤
          if (ω.1 ⟨t, ht_lt⟩).1 then (n : ℝ) else 2 * (b : ℝ) :=
        (Nat.cast_le.mpr (sum_droneStepQueries_card_le Xt Xt' (ω.1 ⟨t, ht_lt⟩))).trans_eq
          (by cases (ω.1 ⟨t, ht_lt⟩).1 <;> simp)
      have hfilt : Finset.univ.filter (fun k : Fin T ↦ k.val < t + 1) =
          insert ⟨t, ht_lt⟩ (Finset.univ.filter (fun k : Fin T ↦ k.val < t)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hstep, Nat.cast_add, hfilt, Finset.sum_insert (by simp)]
      linarith
  have hmono : ∫ ω, (dfoLFOCalls (droneDFOExecution hW f η q b K T x₀ ω).steps : ℝ)
      ∂(droneMeasure n b T hn p hp0 hp1) ≤
      ∫ ω, ((n : ℝ) + ∑ k : Fin T, if (ω.1 k).1 then (n : ℝ) else 2 * (b : ℝ))
        ∂(droneMeasure n b T hn p hp0 hp1) := by
    refine integral_mono (integrable_droneMeasure hn hp0 hp1 _)
      (integrable_droneMeasure hn hp0 hp1 _) fun ω ↦ ?_
    have hT := hpt T le_rfl ω
    rwa [show Finset.univ.filter (fun k : Fin T ↦ k.val < T) = Finset.univ by ext k; simp] at hT
  have hrhs : ∫ ω, ((n : ℝ) + ∑ k : Fin T, if (ω.1 k).1 then (n : ℝ) else 2 * (b : ℝ))
      ∂(droneMeasure n b T hn p hp0 hp1) =
      (n : ℝ) + (T : ℝ) * (p * (n : ℝ) + (1 - p) * (2 * (b : ℝ))) := by
    rw [integral_add (integrable_droneMeasure hn hp0 hp1 _) (integrable_droneMeasure hn hp0 hp1 _),
      integral_const]
    have hp_univ : (droneMeasure n b T hn p hp0 hp1).real Set.univ = 1 := by simp [Measure.real]
    rw [hp_univ, one_smul, integral_droneMeasure_finset_sum hn hp0 hp1]
    simp_rw [integral_droneMeasure_bernoulli_ite hn hp0 hp1 _ (n : ℝ) (2 * (b : ℝ))]
    simp [Finset.sum_const]; ring
  exact hmono.trans (hrhs.le.trans (by nlinarith [mul_nonneg hp0 (Nat.cast_nonneg n)]))

end DroneDFO

/-! ### Lyapunov potentials $U^t, V^t, C^t, \Phi^t$ (`main.tex:549-557`) -/

section DroneLyapunov

variable {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
  (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsHermitian) (hn : 1 ≤ n)

/-- Averaged gradient-estimation error potential
$U^t = \mathbb{E}\big\|\frac{1}{n}\sum_{i=1}^n (\mathbf{g}^t(i) - \nabla f_i(\mathbf{x}^t(i)))
\big\|^2$. -/
noncomputable def droneU (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (η q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
      ((droneState f W hW η q b K T x₀ t ω).2.1.ofLp i -
        gradient (f i) ((droneState f W hW η q b K T x₀ t ω).1.ofLp i))‖ ^ 2
    ∂(droneMeasure n b T hn p hp0 hp1)

theorem droneU_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (η q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    droneU f W hW hn p hp0 hp1 η q b K T x₀ t =
      ∫ ω, ‖(n : ℝ)⁻¹ • ∑ i : Fin n,
          ((droneState f W hW η q b K T x₀ t ω).2.1.ofLp i -
             gradient (f i) ((droneState f W hW η q b K T x₀ t ω).1.ofLp i))‖ ^ 2
        ∂(droneMeasure n b T hn p hp0 hp1) := by rfl

theorem droneU_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (η q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : 0 ≤ droneU f W hW hn p hp0 hp1 η q b K T x₀ t :=
  integral_nonneg fun _ ↦ sq_nonneg _

@[simp] theorem droneU_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (η q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : droneU f W hW hn p hp0 hp1 η q b K T x₀ 0 = 0 := by
  simp [droneU_def]

/-- Per-agent gradient-estimation error potential
$V^t = \frac{1}{n} \mathbb{E}\|\mathbf{G}^t - \nabla \mathbf{F}(\mathbf{X}^t)\|^2$. -/
noncomputable def droneV (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (η q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∫ ω, ‖(droneState f W hW η q b K T x₀ t ω).2.1 -
      aggGrad f (droneState f W hW η q b K T x₀ t ω).1‖ ^ 2
    ∂(droneMeasure n b T hn p hp0 hp1)

theorem droneV_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (η q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    droneV f W hW hn p hp0 hp1 η q b K T x₀ t =
      (n : ℝ)⁻¹ * ∫ ω, ‖(droneState f W hW η q b K T x₀ t ω).2.1 -
          aggGrad f (droneState f W hW η q b K T x₀ t ω).1‖ ^ 2
        ∂(droneMeasure n b T hn p hp0 hp1) := by rfl

theorem droneV_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (η q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : 0 ≤ droneV f W hW hn p hp0 hp1 η q b K T x₀ t :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (integral_nonneg fun _ ↦ sq_nonneg _)

@[simp] theorem droneV_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (η q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) : droneV f W hW hn p hp0 hp1 η q b K T x₀ 0 = 0 := by
  simp [droneV_def]

/-- Consensus error potential $C^t = \mathbb{E}\|\mathbf{X}^t - \mathbf{1}\bar{\mathbf{x}}^t\|^2 +
\eta^2 \mathbb{E}\|\mathbf{S}^t - \mathbf{1}\bar{\mathbf{s}}^t\|^2$. -/
noncomputable def droneC (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (η q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  (∫ ω, ‖(droneState f W hW η q b K T x₀ t ω).1 -
      onesMul (meanVec (droneState f W hW η q b K T x₀ t ω).1)‖ ^ 2
    ∂(droneMeasure n b T hn p hp0 hp1)) +
    η ^ 2 * ∫ ω, ‖(droneState f W hW η q b K T x₀ t ω).2.2 -
        onesMul (meanVec (droneState f W hW η q b K T x₀ t ω).2.2)‖ ^ 2
      ∂(droneMeasure n b T hn p hp0 hp1)

theorem droneC_def (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (η q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    droneC f W hW hn p hp0 hp1 η q b K T x₀ t =
      (∫ ω, ‖(droneState f W hW η q b K T x₀ t ω).1 -
          onesMul (meanVec (droneState f W hW η q b K T x₀ t ω).1)‖ ^ 2
        ∂(droneMeasure n b T hn p hp0 hp1)) +
        η ^ 2 * ∫ ω, ‖(droneState f W hW η q b K T x₀ t ω).2.2 -
            onesMul (meanVec (droneState f W hW η q b K T x₀ t ω).2.2)‖ ^ 2
          ∂(droneMeasure n b T hn p hp0 hp1) := by rfl

theorem droneC_nonneg (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (η q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : 0 ≤ droneC f W hW hn p hp0 hp1 η q b K T x₀ t :=
  add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg (sq_nonneg η) (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Full Lyapunov potential $\Phi^t = \mathbb{E}[f(\bar{\mathbf{x}}^t) - f^*] + \alpha U^t +
\beta V^t + L C^t$ with $\alpha = 2 \eta / p$ and $\beta = 8 L \rho^2 n \eta^2$. -/
noncomputable def dronePhi (L p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (η q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) : ℝ :=
  (∫ ω, (TauCeti.finiteSumObj f (meanVec (droneState f W hW η q b K T x₀ t ω).1) -
      optVal (TauCeti.finiteSumObj f)) ∂(droneMeasure n b T hn p hp0 hp1)) +
    (2 * η / p) * droneU f W hW hn p hp0 hp1 η q b K T x₀ t +
    (8 * L * (chebyshevFactor W hW K) ^ 2 * (n : ℝ) * η ^ 2) *
      droneV f W hW hn p hp0 hp1 η q b K T x₀ t +
    L * droneC f W hW hn p hp0 hp1 η q b K T x₀ t

theorem dronePhi_def (L p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (η q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    dronePhi f W hW hn L p hp0 hp1 η q b K T x₀ t =
      (∫ ω, (TauCeti.finiteSumObj f (meanVec (droneState f W hW η q b K T x₀ t ω).1) -
          optVal (TauCeti.finiteSumObj f)) ∂(droneMeasure n b T hn p hp0 hp1)) +
        (2 * η / p) * droneU f W hW hn p hp0 hp1 η q b K T x₀ t +
        (8 * L * (chebyshevFactor W hW K) ^ 2 * (n : ℝ) * η ^ 2) *
          droneV f W hW hn p hp0 hp1 η q b K T x₀ t +
        L * droneC f W hW hn p hp0 hp1 η q b K T x₀ t := by rfl

/-- Closed-form value of $\Phi^0$ at initialization (`t = 0`), where $U^0 = V^0 = 0$ and
$\mathbf{X}^0 = \mathbf{1}\mathbf{x}^0$. -/
theorem dronePhi_zero (L p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (η q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    dronePhi f W hW hn L p hp0 hp1 η q b K T x₀ 0 =
      (TauCeti.finiteSumObj f x₀ - optVal (TauCeti.finiteSumObj f)) +
        L * η ^ 2 * ‖aggGrad f (onesMul (n := n) x₀) -
          onesMul (meanVec (aggGrad f (onesMul (n := n) x₀)))‖ ^ 2 := by
  rw [dronePhi_def, droneU_zero, droneV_zero, droneC_def]
  have hmean : meanVec (onesMul (n := n) x₀) = x₀ := meanVec_onesMul (by omega) x₀
  have hp_univ : (droneMeasure n b T hn p hp0 hp1).real Set.univ = 1 := by simp [Measure.real]
  simp only [droneState_zero, hmean, sub_self, norm_zero, zero_pow two_ne_zero, integral_zero,
    zero_add, mul_zero, add_zero, integral_const, hp_univ, one_smul, mul_assoc]

end DroneLyapunov

theorem dronePhi_nonneg {n d : ℕ} {L : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hbdd : IsLowerBounded (TauCeti.finiteSumObj f)) (hL : 0 ≤ L)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.IsHermitian) (hn : 1 ≤ n) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {η : ℝ} (hη : 0 ≤ η) (q : ℝ) (b K T : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    0 ≤ dronePhi f W hW hn L p hp0 hp1 η q b K T x₀ t := by
  rw [dronePhi_def]
  have hf0 : 0 ≤ ∫ ω, (TauCeti.finiteSumObj f (meanVec (droneState f W hW η q b K T x₀ t ω).1) -
      optVal (TauCeti.finiteSumObj f)) ∂(droneMeasure n b T hn p hp0 hp1) :=
    integral_nonneg fun ω ↦ hbdd.sub_optVal_nonneg _
  have hα : 0 ≤ 2 * η / p := div_nonneg (by linarith) hp0
  have hβ : 0 ≤ 8 * L * (chebyshevFactor W hW K) ^ 2 * (n : ℝ) * η ^ 2 := by positivity
  linarith [mul_nonneg hα (droneU_nonneg f W hW hn p hp0 hp1 η q b K T x₀ t),
    mul_nonneg hβ (droneV_nonneg f W hW hn p hp0 hp1 η q b K T x₀ t),
    mul_nonneg hL (droneC_nonneg f W hW hn p hp0 hp1 η q b K T x₀ t)]

end Papers.arxiv_2402_02569
