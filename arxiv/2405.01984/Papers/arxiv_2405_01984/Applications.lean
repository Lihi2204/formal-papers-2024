module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ksenija Stepanovic, Wendelin Böhmer,
   Mathijs de Weerdt, "A Penalty-Based Guardrail Algorithm for Non-Decreasing Optimization with
   Inequality Constraints", arXiv:2405.01984, https://arxiv.org/abs/2405.01984. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_01984.Theory
public import PaperLib.Optimization.InputConvexNetwork.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.Compact

/-!
# Application Domains and Joint Non-Vacuity Certificates

Formalization of the three application domains and benchmark instances from Section 5 and
Appendices A–E of `arXiv:2405.01984`:

1. **District Heating System (Appendices A and B)**:
   - Physical system parameters `DHSParams` and benchmark parameterization `benchmarkDHSParams`.
   - Combined heat and power (CHP) convex polytope `chpOperationalRegion` spanned by
     `{(0, 10), (10, 5), (70, 35), (0, 50)}` with convexity, compactness, closedness, and
     nonemptiness proofs.
   - Linear operational cost `dhsOperationalCost` and strict monotonicity for positive prices.
   - Node-method supply-pipe thermodynamics (`producedHeat`, `deliveredHeat`, `waterMassR`,
     `waterMassS`, `pipeOutTempBeforeLoss`, `pipeOutTemp`) and exact algebraic equivalence
     `simplifiedDeliveredHeat_eq_deliveredHeat` with the simplified model of Appendix B under
     zero ambient and return temperatures (`Δt = 1`).
2. **Deep Neural Network Surrogate Optimization Model (Appendix C)**:
   - Unrolled recurrent composition `dnnUnrollState` and `dnnUnrollOutput` built on
     `Optimization.Ficnn` (`PaperLib.Optimization.InputConvexNetwork.Basic`), ensuring `s_{t+1}` and
     `y_{t+1}` share the same control window `uSeq t` with `t + 1` applications of `gNet`.
   - Coordinatewise monotonicity `monotone_dnnUnrollState` and `monotone_dnnUnrollOutput` for
     non-negative weights and non-decreasing activations (including `Real.relu`), and
     instantiation `dnnWindowProblem` of `MonotoneTimeProblem` via the unrolled recurrent
     composition of `gNet` and `fNet` (covering both Proposition 1 for ReLU and `IsValid` for
     differentiable monotone activations).
3. **Three-Variable Exponential Benchmark Problem and Joint Non-Vacuity (Appendices D and E)**:
   - Concrete problem `expBenchmarkProblem` (`J = x + y + z`, exponential constraints), joint
     verification of `IsValid` and Propositions 1–3 (`expBenchmarkProblem_joint_certificate`),
     and feasibility verification for all 20 initial solutions of Table 5
     (`expBenchmarkProblem_table5_all_feasible`).

## Main declarations

- **District heating system**: `DHSParams`, `benchmarkDHSParams`, `chpVertices`,
  `chpOperationalRegion`, `convex_chpOperationalRegion`, `isCompact_chpOperationalRegion`,
  `isClosed_chpOperationalRegion`, `nonempty_chpOperationalRegion`, `dhsOperationalCost`,
  `strictMono_dhsOperationalCost`, `producedHeat`, `deliveredHeat`, `waterMassR`, `waterMassS`,
  `pipeOutTempBeforeLoss`, `pipeOutTemp`, `simplifiedDeliveredHeat`,
  `simplifiedDeliveredHeat_eq_deliveredHeat`.
- **DNN-derived model**: `dnnStepState`, `dnnUnrollState`, `dnnUnrollOutput`,
  `monotone_dnnUnrollState`, `monotone_dnnUnrollOutput`, `monotone_dnnUnrollOutput_relu`,
  `prefixFromWindow`, `dnnWindowProblem`, `dnnWindowProblem_evalConstraint_eq`,
  `dnnWindowProblem_monotoneOn_penaltyObj_feasible`,
  `dnnWindowProblem_relu_monotoneOn_penaltyObj_feasible`, `dnnWindowProblem_isValid`.
- **Exponential benchmark & joint non-vacuity**: `expBenchmarkProblem`,
  `expBenchmarkProblem_isValid`, `expBenchmarkProblem_joint_certificate`,
  `table5InitialSolutions`, `expBenchmarkProblem_table5_all_feasible`.

## Source correspondence

- Section 5.1 (`ecai.tex:256-275`) and Appendix A / Appendix B
  (`ecai.tex:392-504`): `DHSParams`, `benchmarkDHSParams`, `chpOperationalRegion`,
  `dhsOperationalCost`, `producedHeat`, `deliveredHeat`, `pipeOutTempBeforeLoss`,
  `pipeOutTemp`, `simplifiedDeliveredHeat_eq_deliveredHeat`.
- `Appendix C` (`ecai.tex:505-557`): `dnnStepState`, `dnnUnrollState`, `dnnUnrollOutput`,
  `monotone_dnnUnrollOutput`, `dnnWindowProblem`, `dnnWindowProblem_evalConstraint_eq`,
  `dnnWindowProblem_monotoneOn_penaltyObj_feasible`, `dnnWindowProblem_isValid`.
- `Appendix D` and `Appendix E` (`ecai.tex:559-609`): `expBenchmarkProblem`,
  `expBenchmarkProblem_joint_certificate`, `table5InitialSolutions`,
  `expBenchmarkProblem_table5_all_feasible`.
-/

public section

namespace Papers.arxiv_2405_01984

open Set Finset
open scoped Matrix

/-! ### 1. District Heating System Model (Appendices A and B) -/

/-- Physical and economic parameters of the district heating system (Table 4). -/
structure DHSParams where
  /-- Planning horizon `T` (in time steps). -/
  horizon : ℕ
  /-- Unit heat production price `a₀`. -/
  heatPrice : ℝ
  /-- Unit electricity production price `a₁`. -/
  powerPrice : ℝ
  /-- Optimization time step `Δt`. -/
  dt : ℝ
  /-- Supply pipe length `L`. -/
  pipeLength : ℝ
  /-- Supply pipe cross-sectional area `A`. -/
  pipeArea : ℝ
  /-- Specific heat capacity of water `c`. -/
  heatCapacity : ℝ
  /-- Pipe heat transfer coefficient `λ`. -/
  heatTransferCoeff : ℝ
  /-- Water density `ρ`. -/
  waterDensity : ℝ

/-- Concrete DHS parameter values from Table 4 (`ecai.tex:478-488`, with `L = 4 km = 4000 m`). -/
@[expose] def benchmarkDHSParams : DHSParams where
  horizon := 12
  heatPrice := 8.1817
  powerPrice := 38.1805
  dt := 1
  pipeLength := 4000
  pipeArea := 1.1
  heatCapacity := 4181.3
  heatTransferCoeff := 0.735
  waterDensity := 963

/-- Extreme points `(Hᵢ, Pᵢ)` in MW defining the CHP operational region (Table 4). -/
@[expose] def chpVertices : Set (ℝ × ℝ) :=
  {(0, 10), (10, 5), (70, 35), (0, 50)}

/-- Convex CHP feasible operational region `U_CHP` spanned by the four extreme operating
points (Figure 5 / Table 4). -/
@[expose] def chpOperationalRegion : Set (ℝ × ℝ) :=
  convexHull ℝ chpVertices

theorem convex_chpOperationalRegion : Convex ℝ chpOperationalRegion :=
  convex_convexHull ℝ chpVertices

theorem isCompact_chpOperationalRegion : IsCompact chpOperationalRegion := by
  have hfin : chpVertices.Finite := by
    simp [chpVertices]
  exact hfin.isCompact_convexHull (𝕜 := ℝ)

theorem isClosed_chpOperationalRegion : IsClosed chpOperationalRegion :=
  isCompact_chpOperationalRegion.isClosed

theorem nonempty_chpOperationalRegion : chpOperationalRegion.Nonempty :=
  ⟨(0, 10), subset_convexHull ℝ chpVertices (by simp [chpVertices])⟩

/-- Linear CHP operational cost `J(h, p) = ∑_{i=1}^T (a₀ hᵢ + a₁ pᵢ)` (`eq:objective_function`). -/
@[expose] def dhsOperationalCost {T : ℕ} (a₀ a₁ : ℝ) (h p : Fin T → ℝ) : ℝ :=
  ∑ i : Fin T, (a₀ * h i + a₁ * p i)

/-- Strict coordinatewise monotonicity of `dhsOperationalCost` when `a₀ > 0` and `a₁ > 0`. -/
theorem strictMono_dhsOperationalCost {T : ℕ} {a₀ a₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    StrictMono
      (fun u : Fin T → ℝ × ℝ ↦ dhsOperationalCost a₀ a₁ (fun i ↦ (u i).1) (fun i ↦ (u i).2)) := by
  intro u v huv
  have hex : ∃ k : Fin T, u k ≠ v k := by
    by_contra hall
    push Not at hall
    exact huv.ne (funext hall)
  obtain ⟨k, hk⟩ := hex
  simp only [dhsOperationalCost]
  refine Finset.sum_lt_sum ?_ ⟨k, Finset.mem_univ k, ?_⟩
  · intro i _
    have hi := huv.le i
    rw [Prod.le_def] at hi
    exact add_le_add (mul_le_mul_of_nonneg_left hi.1 ha₀.le) (mul_le_mul_of_nonneg_left hi.2 ha₁.le)
  · have hkle := huv.le k
    rw [Prod.le_def] at hkle
    have hklt : (u k).1 < (v k).1 ∨ (u k).2 < (v k).2 := by
      by_contra hboth
      push Not at hboth
      exact hk (Prod.ext (le_antisymm hkle.1 hboth.1) (le_antisymm hkle.2 hboth.2))
    rcases hklt with h1 | h2
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 ha₀)
        (mul_le_mul_of_nonneg_left hkle.2 ha₁.le)
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hkle.1 ha₀.le)
        (mul_lt_mul_of_pos_left h2 ha₁)

/-- Produced heat at the CHP plant `hᵢ = c ṁ_{s,i} (τ^{in}_{s,i} - τ^{out}_{r,i})`
(`eq:produced_heat`). -/
@[expose] def producedHeat (c m_s τ_s_in τ_r_out : ℝ) : ℝ :=
  c * m_s * (τ_s_in - τ_r_out)

/-- Delivered heat at the consumer `yᵢ = c ṁ_{s,i} (τ^{out}_{s,i} - τ^{in}_{r,i})`
(Appendix A). -/
@[expose] def deliveredHeat (c m_s τ_s_out τ_r_in : ℝ) : ℝ :=
  c * m_s * (τ_s_out - τ_r_in)

/-- Water mass `Rᵢ = ∑_{k=0}^{γᵢ} ṁ_{s,i-k} Δt` flowing from period `i - γᵢ` to `i`. -/
@[expose] def waterMassR (Δt : ℝ) (m_s : ℤ → ℝ) (i : ℤ) (γ : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (γ + 1), m_s (i - (k : ℤ)) * Δt

/-- Water mass `Sᵢ` flowing from period `i - n_{w,i}` to `i` (Appendix A). -/
@[expose] def waterMassS (Δt : ℝ) (m_s : ℤ → ℝ) (i : ℤ) (γ n_w : ℕ) : ℝ :=
  if γ + 1 ≤ n_w then
    ∑ k ∈ Finset.range n_w, m_s (i - (k : ℤ)) * Δt
  else
    waterMassR Δt m_s i γ

/-- Pipe outlet temperature before heat loss `τ'^{out}_{s,i}` according to the node method
(`eq:no_temp_loss`). -/
@[expose] noncomputable def pipeOutTempBeforeLoss (ρ A L Δt : ℝ) (m_s τ_s_in : ℤ → ℝ)
    (i : ℤ) (γ n_w : ℕ) (R S : ℝ) : ℝ :=
  (1 / (m_s i * Δt)) *
    ((R - ρ * A * L) * τ_s_in (i - (γ : ℤ)) +
      (∑ k ∈ Finset.Ico (i - (n_w : ℤ) + 1) (i - (γ : ℤ)), m_s k * Δt * τ_s_in k) +
      (m_s i * Δt + ρ * A * L - S) * τ_s_in (i - (n_w : ℤ)))

/-- Pipe outlet temperature `τ^{out}_{s,i}` accounting for heat loss (`eq:outlet_temp`). -/
@[expose] noncomputable def pipeOutTemp (ρ A Δt c lam τ_am τ_out_no_loss m_s : ℝ)
    (γ : ℕ) (R S : ℝ) : ℝ :=
  τ_am + (τ_out_no_loss - τ_am) *
    Real.exp (-(lam * Δt / (A * ρ * c)) * ((γ : ℝ) + 1 / 2 + (S - R) / (m_s * Δt)))

/-- Simplified delivered heat formula from Appendix B (`ecai.tex:497`) under zero ambient and
return temperatures with unit time step `Δt = 1`. -/
@[expose] noncomputable def simplifiedDeliveredHeat (ρ A L Δt c lam : ℝ) (h m_s τ_s_in : ℤ → ℝ)
    (i : ℤ) (γ n_w : ℕ) (R S : ℝ) : ℝ :=
  c *
    ((R - ρ * A * L) * τ_s_in (i - (γ : ℤ)) +
      (∑ k ∈ Finset.Ico (i - (n_w : ℤ) + 1) (i - (γ : ℤ)), h k / c) +
      (h i / (c * τ_s_in i) + ρ * A * L - S) * τ_s_in (i - (n_w : ℤ))) *
    Real.exp (-(lam * Δt / (A * ρ * c)) * ((γ : ℝ) + 1 / 2 + (S - R) / (m_s i * Δt)))

/-- Exact algebraic derivation of Appendix B (`ecai.tex:493-499`): when `Δt = 1` (Table 4),
`τ^{am} = 0`, `τ^{in}_r = 0`, and `h_k = c ṁ_{s,k} τ^{in}_{s,k}` (produced heat with
`τ^{out}_r = 0`), the node-method delivered heat equals `simplifiedDeliveredHeat`. -/
theorem simplifiedDeliveredHeat_eq_deliveredHeat
    {ρ A L Δt c lam : ℝ} (hc : c ≠ 0) (hΔt : Δt = 1)
    {h m_s τ_s_in : ℤ → ℝ} {i : ℤ} (hmi : m_s i ≠ 0) (hτi : τ_s_in i ≠ 0)
    (hh : ∀ k : ℤ, h k = producedHeat c (m_s k) (τ_s_in k) 0)
    (γ n_w : ℕ) (R S : ℝ) :
    deliveredHeat c (m_s i)
      (pipeOutTemp ρ A Δt c lam 0
        (pipeOutTempBeforeLoss ρ A L Δt m_s τ_s_in i γ n_w R S) (m_s i) γ R S) 0 =
    simplifiedDeliveredHeat ρ A L Δt c lam h m_s τ_s_in i γ n_w R S := by
  have hterm_sum :
      ∑ k ∈ Finset.Ico (i - (n_w : ℤ) + 1) (i - (γ : ℤ)), m_s k * Δt * τ_s_in k =
      ∑ k ∈ Finset.Ico (i - (n_w : ℤ) + 1) (i - (γ : ℤ)), h k / c := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : h k = c * m_s k * τ_s_in k := by simpa [producedHeat] using hh k
    rw [hk, hΔt]
    field_simp [hc]
  have hi_eq : h i = c * m_s i * τ_s_in i := by simpa [producedHeat] using hh i
  have hmi_eq : m_s i = h i / (c * τ_s_in i) := by
    rw [hi_eq]
    field_simp [hc, hτi]
  have hhi : h i ≠ 0 := by
    rw [hi_eq]
    exact mul_ne_zero (mul_ne_zero hc hmi) hτi
  simp only [deliveredHeat, pipeOutTemp, pipeOutTempBeforeLoss, simplifiedDeliveredHeat,
    sub_zero, zero_add]
  rw [hterm_sum, hΔt, mul_one, hmi_eq]
  have hdiv : h i / (c * τ_s_in i) ≠ 0 := hmi_eq ▸ hmi
  field_simp [hdiv]

/-! ### 2. Deep Neural Network Surrogate Optimization Model (Appendix C) -/

/-- Single-step recurrent transition `s_i = g(s_{i-1}, u_i)` of a feedforward neural network
`gNet : Optimization.Ficnn` concatenating previous state `s` and control window `u`. -/
@[expose] def dnnStepState {kG nState nIn : ℕ} {widthG : Fin (kG + 1) → ℕ}
    (gNet : Optimization.Ficnn (nState + nIn) nState widthG) (σ : ℝ → ℝ)
    (s : Fin nState → ℝ) (u : Fin nIn → ℝ) : Fin nState → ℝ :=
  gNet.eval σ (Sum.elim s u ∘ finSumFinEquiv.symm)

/-- Unrolled recurrent state sequence `s_0, s_1, ..., s_t` over time steps (Appendix C,
steps 1 and 4, `ecai.tex:517, 546-548`): `s_0 = s₀` and `s_{m+1} = g(s_m, uSeq m)`. -/
@[expose] def dnnUnrollState {kG nState nIn : ℕ} {widthG : Fin (kG + 1) → ℕ}
    (gNet : Optimization.Ficnn (nState + nIn) nState widthG) (σ : ℝ → ℝ)
    (s₀ : Fin nState → ℝ) (uSeq : ℕ → (Fin nIn → ℝ)) (t : ℕ) : Fin nState → ℝ :=
  Nat.rec s₀ (fun m s ↦ dnnStepState gNet σ s (uSeq m)) t

@[simp]
theorem dnnUnrollState_zero {kG nState nIn : ℕ} {widthG : Fin (kG + 1) → ℕ}
    (gNet : Optimization.Ficnn (nState + nIn) nState widthG) (σ : ℝ → ℝ)
    (s₀ : Fin nState → ℝ) (uSeq : ℕ → (Fin nIn → ℝ)) :
    dnnUnrollState gNet σ s₀ uSeq 0 = s₀ :=
  rfl

@[simp]
theorem dnnUnrollState_succ {kG nState nIn : ℕ} {widthG : Fin (kG + 1) → ℕ}
    (gNet : Optimization.Ficnn (nState + nIn) nState widthG) (σ : ℝ → ℝ)
    (s₀ : Fin nState → ℝ) (uSeq : ℕ → (Fin nIn → ℝ)) (m : ℕ) :
    dnnUnrollState gNet σ s₀ uSeq (m + 1) =
      dnnStepState gNet σ (dnnUnrollState gNet σ s₀ uSeq m) (uSeq m) :=
  rfl

/-- Unrolled recurrent neural network scalar output `y_{t+1} = f(s_{t+1}, u_{t+1})` at 0-indexed
step `t` (corresponding to 1-indexed `i = t + 1` in `ecai.tex:517, 546-548`), applying `t + 1`
transitions of `gNet` with the outermost `gNet` and `fNet` sharing the control window `uSeq t`. -/
@[expose] def dnnUnrollOutput {kG kF nState nIn : ℕ}
    {widthG : Fin (kG + 1) → ℕ} {widthF : Fin (kF + 1) → ℕ}
    (gNet : Optimization.Ficnn (nState + nIn) nState widthG)
    (fNet : Optimization.Ficnn (nState + nIn) 1 widthF)
    (σ : ℝ → ℝ) (s₀ : Fin nState → ℝ) (uSeq : ℕ → (Fin nIn → ℝ)) (t : ℕ) : ℝ :=
  fNet.evalScalar σ
    (Sum.elim (dnnUnrollState gNet σ s₀ uSeq (t + 1)) (uSeq t) ∘ finSumFinEquiv.symm)

theorem dnnUnrollOutput_def {kG kF nState nIn : ℕ}
    {widthG : Fin (kG + 1) → ℕ} {widthF : Fin (kF + 1) → ℕ}
    (gNet : Optimization.Ficnn (nState + nIn) nState widthG)
    (fNet : Optimization.Ficnn (nState + nIn) 1 widthF)
    (σ : ℝ → ℝ) (s₀ : Fin nState → ℝ) (uSeq : ℕ → (Fin nIn → ℝ)) (t : ℕ) :
    dnnUnrollOutput gNet fNet σ s₀ uSeq t =
      fNet.evalScalar σ
        (Sum.elim (dnnUnrollState gNet σ s₀ uSeq (t + 1)) (uSeq t) ∘ finSumFinEquiv.symm) :=
  rfl

/-- Causal dependence of `dnnUnrollState ... t` on control windows `uSeq m` for `m < t`. -/
theorem dnnUnrollState_eq_of_eq_lt {kG nState nIn : ℕ} {widthG : Fin (kG + 1) → ℕ}
    (gNet : Optimization.Ficnn (nState + nIn) nState widthG) (σ : ℝ → ℝ)
    (s₀ : Fin nState → ℝ) {u₁ u₂ : ℕ → (Fin nIn → ℝ)} {t : ℕ}
    (hu : ∀ m < t, u₁ m = u₂ m) :
    dnnUnrollState gNet σ s₀ u₁ t = dnnUnrollState gNet σ s₀ u₂ t := by
  induction t with
  | zero => rfl
  | succ m ih =>
    simp only [dnnUnrollState_succ, dnnStepState]
    rw [ih (fun r hr ↦ hu r (Nat.lt_succ_of_lt hr)), hu m (Nat.lt_succ_self m)]

/-- Causal dependence of `dnnUnrollOutput ... t` on control windows `uSeq m` for `m ≤ t`. -/
theorem dnnUnrollOutput_eq_of_eq_le {kG kF nState nIn : ℕ}
    {widthG : Fin (kG + 1) → ℕ} {widthF : Fin (kF + 1) → ℕ}
    (gNet : Optimization.Ficnn (nState + nIn) nState widthG)
    (fNet : Optimization.Ficnn (nState + nIn) 1 widthF)
    (σ : ℝ → ℝ) (s₀ : Fin nState → ℝ) {u₁ u₂ : ℕ → (Fin nIn → ℝ)} {t : ℕ}
    (hu : ∀ m ≤ t, u₁ m = u₂ m) :
    dnnUnrollOutput gNet fNet σ s₀ u₁ t = dnnUnrollOutput gNet fNet σ s₀ u₂ t := by
  simp only [dnnUnrollOutput_def]
  rw [dnnUnrollState_eq_of_eq_lt gNet σ s₀ (fun m hm ↦ hu m (Nat.lt_succ_iff.mp hm)),
    hu t le_rfl]

private lemma sum_elim_mono {α β : Type*} {s₁ s₂ : α → ℝ} {u₁ u₂ : β → ℝ}
    (hs : s₁ ≤ s₂) (hu : u₁ ≤ u₂) :
    Sum.elim s₁ u₁ ≤ Sum.elim s₂ u₂ := by
  intro x
  cases x with
  | inl a => exact hs a
  | inr b => exact hu b

/-- Coordinatewise monotonicity of the unrolled DNN state `s_t` in the control sequence
`uSeq` when `gNet` has non-negative weights and non-negative input weights and `σ` is
non-decreasing (Appendix C, step 3). -/
theorem monotone_dnnUnrollState {kG nState nIn : ℕ} {widthG : Fin (kG + 1) → ℕ}
    (gNet : Optimization.Ficnn (nState + nIn) nState widthG) {σ : ℝ → ℝ}
    (hW : gNet.IsNonnegWeights) (hS : gNet.IsNonnegInputWeights) (hσ : Monotone σ)
    (s₀ : Fin nState → ℝ) (t : ℕ) :
    Monotone (fun uSeq : ℕ → (Fin nIn → ℝ) ↦ dnnUnrollState gNet σ s₀ uSeq t) := by
  induction t with
  | zero =>
    intro u₁ u₂ _
    exact le_rfl
  | succ m ih =>
    intro u₁ u₂ hu
    simp only [dnnUnrollState, dnnStepState]
    refine gNet.monotone_eval hW hS hσ ?_
    intro idx
    exact sum_elim_mono (ih hu) (hu m) (finSumFinEquiv.symm idx)

/-- Coordinatewise monotonicity of the unrolled DNN output `y_{t+1} = f(s_{t+1}, u_{t+1})` in the
control sequence `uSeq` when both `gNet` and `fNet` have non-negative weights and non-negative
input weights and `σ` is non-decreasing. -/
theorem monotone_dnnUnrollOutput {kG kF nState nIn : ℕ}
    {widthG : Fin (kG + 1) → ℕ} {widthF : Fin (kF + 1) → ℕ}
    (gNet : Optimization.Ficnn (nState + nIn) nState widthG)
    (fNet : Optimization.Ficnn (nState + nIn) 1 widthF) {σ : ℝ → ℝ}
    (hWg : gNet.IsNonnegWeights) (hSg : gNet.IsNonnegInputWeights)
    (hWf : fNet.IsNonnegWeights) (hSf : fNet.IsNonnegInputWeights)
    (hσ : Monotone σ) (s₀ : Fin nState → ℝ) (t : ℕ) :
    Monotone (fun uSeq : ℕ → (Fin nIn → ℝ) ↦ dnnUnrollOutput gNet fNet σ s₀ uSeq t) := by
  intro u₁ u₂ hu
  simp only [dnnUnrollOutput, Optimization.Ficnn.evalScalar_def]
  refine fNet.monotone_eval hWf hSf hσ ?_ 0
  intro idx
  exact sum_elim_mono (monotone_dnnUnrollState gNet hWg hSg hσ s₀ (t + 1) hu) (hu t)
    (finSumFinEquiv.symm idx)

/-- Specialization of `monotone_dnnUnrollOutput` to ReLU activation `σ = Real.relu`
(Appendix C, step 3). -/
theorem monotone_dnnUnrollOutput_relu {kG kF nState nIn : ℕ}
    {widthG : Fin (kG + 1) → ℕ} {widthF : Fin (kF + 1) → ℕ}
    (gNet : Optimization.Ficnn (nState + nIn) nState widthG)
    (fNet : Optimization.Ficnn (nState + nIn) 1 widthF)
    (hWg : gNet.IsNonnegWeights) (hSg : gNet.IsNonnegInputWeights)
    (hWf : fNet.IsNonnegWeights) (hSf : fNet.IsNonnegInputWeights)
    (s₀ : Fin nState → ℝ) (t : ℕ) :
    Monotone (fun uSeq : ℕ → (Fin nIn → ℝ) ↦ dnnUnrollOutput gNet fNet Real.relu s₀ uSeq t) :=
  monotone_dnnUnrollOutput gNet fNet hWg hSg hWf hSf
    (fun _ _ hxy ↦ max_le_max le_rfl hxy) s₀ t

/-- Extracts the causal decision prefix `(u_0, ..., u_i)` (with zeros above `i`) from a
full-horizon moving window `w : Fin ((T - 1) + 1) → ℝ` at step `i : Fin T`. -/
@[expose] def prefixFromWindow {T : ℕ} (i : Fin T) (w : Fin ((T - 1) + 1) → ℝ) : Fin T → ℝ :=
  fun k ↦
    if h : k ≤ i then
      w ⟨(T - 1) - i.1 + k.1, by
        have hi : i.1 ≤ T - 1 := Nat.le_pred_of_lt i.2
        have hk : k.1 ≤ i.1 := Fin.le_def.mp h
        omega⟩
    else
      0

theorem prefixFromWindow_windowVec {T : ℕ} (uHist : ℤ → ℝ) (u : Fin T → ℝ)
    {i k : Fin T} (hki : k ≤ i) :
    prefixFromWindow i (windowVec (T - 1) uHist u i) k = u k := by
  simp only [prefixFromWindow, hki, ↓reduceDIte, windowVec_def]
  have hi : i.1 ≤ T - 1 := Nat.le_pred_of_lt i.2
  have hk : k.1 ≤ i.1 := Fin.le_def.mp hki
  have hnonneg : 0 ≤ (i.1 : ℤ) - ((T - 1 : ℕ) : ℤ) + (((T - 1) - i.1 + k.1 : ℕ) : ℤ) := by
    omega
  simp only [hnonneg, ↓reduceDIte]
  congr 1
  ext
  dsimp only
  omega

theorem monotone_prefixFromWindow {T : ℕ} (i : Fin T) :
    Monotone (prefixFromWindow i) := by
  intro w₁ w₂ hw k
  simp only [prefixFromWindow]
  split_ifs with h
  · exact hw _
  · exact le_rfl

theorem differentiable_prefixFromWindow {T : ℕ} (i : Fin T) :
    Differentiable ℝ (prefixFromWindow i) := by
  rw [differentiable_pi]
  intro k
  simp only [prefixFromWindow]
  split_ifs with h
  · exact differentiable_apply _
  · exact differentiable_const _

/-- Unrolled recurrent DNN surrogate optimization problem (`ecai.tex:544-555`, Appendix C,
step 4) instantiated as a `MonotoneTimeProblem` over horizon `T` with window width `n_w`:
at each step `i`, the constraint evaluates the recurrent composition `dnnUnrollOutput gNet fNet`
across the moving windows `windowVec n_w uHist u 0, ..., windowVec n_w uHist u i`. -/
@[expose] noncomputable def dnnWindowProblem {T n_w nState kG kF : ℕ}
    {widthG : Fin (kG + 1) → ℕ} {widthF : Fin (kF + 1) → ℕ}
    (U : Fin T → Set ℝ) (uHist : ℤ → ℝ) (costCoeff : Fin T → ℝ)
    (gNet : Optimization.Ficnn (nState + (n_w + 1)) nState widthG)
    (fNet : Optimization.Ficnn (nState + (n_w + 1)) 1 widthF)
    (σ : ℝ → ℝ) (s₀ : Fin nState → ℝ) (q : Fin T → ℝ) :
    MonotoneTimeProblem T (T - 1) where
  U := U
  uHist := uHist
  J := fun i x ↦ costCoeff i * x
  f := fun i w ↦
    dnnUnrollOutput gNet fNet σ s₀
      (fun m ↦ windowVec n_w uHist (prefixFromWindow i w)
        ⟨min m i.1, Nat.lt_of_le_of_lt (Nat.min_le_right m i.1) i.2⟩) i.1
  q := q

/-- `dnnWindowProblem.evalConstraint` equals the unrolled recurrent DNN output evaluated on the
moving-window control sequence `m ↦ windowVec n_w uHist u m` (`ecai.tex:545-550`). -/
theorem dnnWindowProblem_evalConstraint_eq {T n_w nState kG kF : ℕ}
    {widthG : Fin (kG + 1) → ℕ} {widthF : Fin (kF + 1) → ℕ}
    (U : Fin T → Set ℝ) (uHist : ℤ → ℝ) (costCoeff : Fin T → ℝ)
    (gNet : Optimization.Ficnn (nState + (n_w + 1)) nState widthG)
    (fNet : Optimization.Ficnn (nState + (n_w + 1)) 1 widthF)
    (σ : ℝ → ℝ) (s₀ : Fin nState → ℝ) (q : Fin T → ℝ)
    (u : Fin T → ℝ) (i : Fin T) :
    (dnnWindowProblem U uHist costCoeff gNet fNet σ s₀ q).evalConstraint u i =
      dnnUnrollOutput gNet fNet σ s₀
        (fun m ↦ if hm : m < T then windowVec n_w uHist u ⟨m, hm⟩ else 0) i.1 := by
  rw [MonotoneTimeProblem.evalConstraint_def]
  dsimp only [dnnWindowProblem]
  refine dnnUnrollOutput_eq_of_eq_le gNet fNet σ s₀ fun m hm ↦ ?_
  have hmT : m < T := Nat.lt_of_le_of_lt hm i.2
  have hmin : min m i.1 = m := Nat.min_eq_left hm
  simp only [hmT, ↓reduceDIte]
  have hfin : (⟨min m i.1, Nat.lt_of_le_of_lt (Nat.min_le_right m i.1) i.2⟩ : Fin T) =
      ⟨m, hmT⟩ := Fin.ext hmin
  rw [hfin]
  refine windowVec_eq_of_eq_le n_w uHist fun k hk ↦ ?_
  have hki : k ≤ i := le_trans hk (Fin.le_def.mpr hm)
  exact prefixFromWindow_windowVec uHist u hki

private lemma dnnWindowProblem_constraint_mono {T n_w nState kG kF : ℕ}
    {widthG : Fin (kG + 1) → ℕ} {widthF : Fin (kF + 1) → ℕ}
    (U : Fin T → Set ℝ) (uHist : ℤ → ℝ) (costCoeff : Fin T → ℝ)
    (gNet : Optimization.Ficnn (nState + (n_w + 1)) nState widthG)
    (fNet : Optimization.Ficnn (nState + (n_w + 1)) 1 widthF)
    {σ : ℝ → ℝ} (hWg : gNet.IsNonnegWeights) (hSg : gNet.IsNonnegInputWeights)
    (hWf : fNet.IsNonnegWeights) (hSf : fNet.IsNonnegInputWeights)
    (hσ : Monotone σ) (s₀ : Fin nState → ℝ) (q : Fin T → ℝ) (i : Fin T) :
    Monotone ((dnnWindowProblem U uHist costCoeff gNet fNet σ s₀ q).f i) := by
  intro w₁ w₂ hw
  refine monotone_dnnUnrollOutput gNet fNet hWg hSg hWf hSf hσ s₀ i.1 fun m ↦ ?_
  exact monotone_windowVec n_w uHist _ (monotone_prefixFromWindow i hw)

/-- Proposition 1 for the unrolled recurrent `dnnWindowProblem` with any non-decreasing
activation `σ` (without requiring differentiability of `σ`). -/
theorem dnnWindowProblem_monotoneOn_penaltyObj_feasible {T n_w nState kG kF : ℕ}
    {widthG : Fin (kG + 1) → ℕ} {widthF : Fin (kF + 1) → ℕ}
    (U : Fin T → Set ℝ) (uHist : ℤ → ℝ) {costCoeff : Fin T → ℝ} (hc : ∀ i, 0 ≤ costCoeff i)
    (gNet : Optimization.Ficnn (nState + (n_w + 1)) nState widthG)
    (fNet : Optimization.Ficnn (nState + (n_w + 1)) 1 widthF)
    {σ : ℝ → ℝ} (hWg : gNet.IsNonnegWeights) (hSg : gNet.IsNonnegInputWeights)
    (hWf : fNet.IsNonnegWeights) (hSf : fNet.IsNonnegInputWeights)
    (hσ : Monotone σ) (s₀ : Fin nState → ℝ) (q : Fin T → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    MonotoneOn
      ((dnnWindowProblem U uHist costCoeff gNet fNet σ s₀ q).penaltyObj C)
      (dnnWindowProblem U uHist costCoeff gNet fNet σ s₀ q).feasibleSet :=
  (dnnWindowProblem U uHist costCoeff gNet fNet σ s₀ q).monotoneOn_penaltyObj_feasible hC
    (fun i ↦ monotone_mul_left_of_nonneg (hc i))
    (dnnWindowProblem_constraint_mono U uHist costCoeff gNet fNet hWg hSg hWf hSf hσ s₀ q)

/-- Specialization of `dnnWindowProblem_monotoneOn_penaltyObj_feasible` to ReLU activation
`σ = Real.relu` (`ecai.tex:521`). -/
theorem dnnWindowProblem_relu_monotoneOn_penaltyObj_feasible {T n_w nState kG kF : ℕ}
    {widthG : Fin (kG + 1) → ℕ} {widthF : Fin (kF + 1) → ℕ}
    (U : Fin T → Set ℝ) (uHist : ℤ → ℝ) {costCoeff : Fin T → ℝ} (hc : ∀ i, 0 ≤ costCoeff i)
    (gNet : Optimization.Ficnn (nState + (n_w + 1)) nState widthG)
    (fNet : Optimization.Ficnn (nState + (n_w + 1)) 1 widthF)
    (hWg : gNet.IsNonnegWeights) (hSg : gNet.IsNonnegInputWeights)
    (hWf : fNet.IsNonnegWeights) (hSf : fNet.IsNonnegInputWeights)
    (s₀ : Fin nState → ℝ) (q : Fin T → ℝ) {C : ℝ} (hC : 0 ≤ C) :
    MonotoneOn
      ((dnnWindowProblem U uHist costCoeff gNet fNet Real.relu s₀ q).penaltyObj C)
      (dnnWindowProblem U uHist costCoeff gNet fNet Real.relu s₀ q).feasibleSet :=
  dnnWindowProblem_monotoneOn_penaltyObj_feasible U uHist hc gNet fNet hWg hSg hWf hSf
    (fun _ _ hxy ↦ max_le_max le_rfl hxy) s₀ q hC

private lemma differentiable_ficnn_eval {k nIn nOut : ℕ} {width : Fin (k + 1) → ℕ}
    (net : Optimization.Ficnn nIn nOut width) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ) :
    Differentiable ℝ (net.eval σ) := by
  have hhidden : ∀ l : Fin (k + 1),
      Differentiable ℝ (fun w : Fin nIn → ℝ ↦ net.evalHidden σ w l) := by
    intro l
    refine Fin.induction ?_ ?_ l
    · rw [differentiable_pi]
      intro j
      have hlin : Differentiable ℝ (fun w : Fin nIn → ℝ ↦
          (net.firstSkip *ᵥ w + net.firstBias) j) := by
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
        exact (Differentiable.fun_sum fun m _ ↦
          (differentiable_apply m).const_mul _).add (differentiable_const _)
      simpa [Optimization.Ficnn.evalHidden_zero] using hσ.fun_comp hlin
    · intro m ihm
      rw [differentiable_pi]
      intro j
      have hlin : Differentiable ℝ (fun w : Fin nIn → ℝ ↦
          (net.interWeight m *ᵥ net.evalHidden σ w m.castSucc +
            net.interSkip m *ᵥ w + net.interBias m) j) := by
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
        refine ((Differentiable.fun_sum fun r _ ↦
          (differentiable_pi.mp ihm r).const_mul _).add
          (Differentiable.fun_sum fun r _ ↦
            (differentiable_apply r).const_mul _)).add (differentiable_const _)
      simpa [Optimization.Ficnn.evalHidden_succ] using hσ.fun_comp hlin
  rw [differentiable_pi]
  intro j
  simp only [Optimization.Ficnn.eval_apply, Pi.add_apply, Matrix.mulVec, dotProduct]
  refine ((Differentiable.fun_sum fun r _ ↦
    (differentiable_pi.mp (hhidden (Fin.last k)) r).const_mul _).add
    (Differentiable.fun_sum fun r _ ↦
      (differentiable_apply r).const_mul _)).add (differentiable_const _)

private lemma differentiable_sum_elim_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n₁ n₂ : ℕ} {a : E → Fin n₁ → ℝ} {b : E → Fin n₂ → ℝ}
    (ha : Differentiable ℝ a) (hb : Differentiable ℝ b) :
    Differentiable ℝ (fun x ↦ Sum.elim (a x) (b x) ∘ finSumFinEquiv.symm) := by
  rw [differentiable_pi]
  intro idx
  rcases h : finSumFinEquiv.symm idx with j | j
  · simpa [Function.comp_apply, h] using differentiable_pi.mp ha j
  · simpa [Function.comp_apply, h] using differentiable_pi.mp hb j

private lemma differentiable_dnnUnrollState_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {kG nState nIn : ℕ} {widthG : Fin (kG + 1) → ℕ}
    (gNet : Optimization.Ficnn (nState + nIn) nState widthG) {σ : ℝ → ℝ}
    (hσ : Differentiable ℝ σ) (s₀ : Fin nState → ℝ) {uSeq : ℕ → E → (Fin nIn → ℝ)}
    (hu : ∀ m, Differentiable ℝ (uSeq m)) (t : ℕ) :
    Differentiable ℝ (fun x ↦ dnnUnrollState gNet σ s₀ (fun m ↦ uSeq m x) t) := by
  induction t with
  | zero =>
    simp [dnnUnrollState_zero, differentiable_const]
  | succ m ih =>
    simp only [dnnUnrollState_succ, dnnStepState]
    exact (differentiable_ficnn_eval gNet hσ).comp (differentiable_sum_elim_comp ih (hu m))

/-- Every non-negative-weight unrolled recurrent `dnnWindowProblem` with differentiable monotone
activation `σ` satisfies all monotonicity and regularity conditions of
`MonotoneTimeProblem.IsValid`. -/
theorem dnnWindowProblem_isValid {T n_w nState kG kF : ℕ}
    {widthG : Fin (kG + 1) → ℕ} {widthF : Fin (kF + 1) → ℕ}
    {U : Fin T → Set ℝ} (hcl : ∀ i, IsClosed (U i)) (hne : ∀ i, (U i).Nonempty)
    (uHist : ℤ → ℝ) {costCoeff : Fin T → ℝ} (hc : ∀ i, 0 ≤ costCoeff i)
    (gNet : Optimization.Ficnn (nState + (n_w + 1)) nState widthG)
    (fNet : Optimization.Ficnn (nState + (n_w + 1)) 1 widthF)
    (hWg : gNet.IsNonnegWeights) (hSg : gNet.IsNonnegInputWeights)
    (hWf : fNet.IsNonnegWeights) (hSf : fNet.IsNonnegInputWeights)
    {σ : ℝ → ℝ} (hσ_mono : Monotone σ) (hσ_diff : Differentiable ℝ σ)
    (s₀ : Fin nState → ℝ) (q : Fin T → ℝ) :
    (dnnWindowProblem U uHist costCoeff gNet fNet σ s₀ q).IsValid where
  box_closed := hcl
  box_nonempty := hne
  obj_mono := fun i ↦ monotone_mul_left_of_nonneg (hc i)
  obj_diff := fun i ↦ differentiable_id.const_mul (costCoeff i)
  constraint_mono :=
    dnnWindowProblem_constraint_mono U uHist costCoeff gNet fNet hWg hSg hWf hSf hσ_mono s₀ q
  constraint_diff := by
    intro i
    have hu : ∀ m : ℕ, Differentiable ℝ (fun w : Fin ((T - 1) + 1) → ℝ ↦
        windowVec n_w uHist (prefixFromWindow i w)
          ⟨min m i.1, Nat.lt_of_le_of_lt (Nat.min_le_right m i.1) i.2⟩) := by
      intro m
      exact (differentiable_windowVec n_w uHist _).comp (differentiable_prefixFromWindow i)
    have hstate := differentiable_dnnUnrollState_comp gNet hσ_diff s₀ hu (i.1 + 1)
    have hout := (differentiable_ficnn_eval fNet hσ_diff).comp
      (differentiable_sum_elim_comp hstate (hu i.1))
    simpa [dnnWindowProblem, dnnUnrollOutput, Optimization.Ficnn.evalScalar_def] using
      differentiable_pi.mp hout 0

/-! ### 3. Three-Variable Exponential Benchmark and Joint Non-Vacuity (Appendices D & E) -/

/-- Three-variable exponential benchmark problem from Appendix D (`ecai.tex:559-571`):
`min J(x, y, z) = x + y + z` subject to
`exp(0.1 + 0.75 x) ≥ 15`, `exp(0.05 + x + 0.5 y) ≥ 100`, `exp(0.1 x + 0.5 y + z) ≥ 10`. -/
@[expose] noncomputable def expBenchmarkProblem : MonotoneTimeProblem 3 2 where
  U := fun _ ↦ Set.univ
  uHist := fun _ ↦ 0
  J := fun _ x ↦ x
  f := fun i w ↦
    match i with
    | ⟨0, _⟩ => Real.exp (0.1 + 0.75 * w 2)
    | ⟨1, _⟩ => Real.exp (0.05 + w 1 + 0.5 * w 2)
    | ⟨2, _⟩ => Real.exp (0.1 * w 0 + 0.5 * w 1 + w 2)
  q := ![15, 100, 10]

/-- `expBenchmarkProblem` satisfies every hypothesis of `MonotoneTimeProblem.IsValid`. -/
theorem expBenchmarkProblem_isValid : expBenchmarkProblem.IsValid where
  box_closed := fun _ ↦ isClosed_univ
  box_nonempty := fun _ ↦ Set.univ_nonempty
  obj_mono := fun _ ↦ monotone_id
  obj_diff := fun _ ↦ differentiable_id
  constraint_mono := by
    intro i u v huv
    fin_cases i
    · exact Real.exp_monotone (by linarith [huv 2])
    · exact Real.exp_monotone (by linarith [huv 1, huv 2])
    · exact Real.exp_monotone (by linarith [huv 0, huv 1, huv 2])
  constraint_diff := by
    intro i
    fin_cases i
    · exact ((differentiable_apply (2 : Fin 3)).const_mul 0.75 |>.const_add 0.1).exp
    · exact (((differentiable_apply (1 : Fin 3)).const_add 0.05).add
        ((differentiable_apply (2 : Fin 3)).const_mul 0.5)).exp
    · exact ((((differentiable_apply (0 : Fin 3)).const_mul 0.1).add
        ((differentiable_apply (1 : Fin 3)).const_mul 0.5)).add
        (differentiable_apply (2 : Fin 3))).exp

/-- Joint non-vacuity certificate: on `expBenchmarkProblem` with `C = 0.05` (Table 6) and
`α = 0.01` (`ecai.tex:293`), all hypotheses of `IsValid` and Propositions 1, 2, and 3 hold
simultaneously on a nonlinear, non-polynomial optimization problem. -/
theorem expBenchmarkProblem_joint_certificate :
    expBenchmarkProblem.IsValid ∧
      MonotoneOn (expBenchmarkProblem.penaltyObj 0.05) expBenchmarkProblem.feasibleSet ∧
      (∀ uStar : Fin 3 → ℝ, IsLocalMin (expBenchmarkProblem.penaltyObj 0.05) uStar →
        ∃ i : Fin 3, expBenchmarkProblem.evalConstraint uStar i < expBenchmarkProblem.q i) ∧
      (∀ (uStar : Fin 3 → ℝ) (ε : Fin 3 → ℝ),
        (∀ i : Fin 3, 0 ≤ ε i) → IsLocalMin (expBenchmarkProblem.penaltyObj 0.05) uStar →
        uStar ≤ expBenchmarkProblem.gdStep 0.05 0.01 ε uStar) := by
  have hv := expBenchmarkProblem_isValid
  refine ⟨hv, ?_, ?_, ?_⟩
  · exact expBenchmarkProblem.monotoneOn_penaltyObj_feasible (by norm_num) hv.obj_mono
      hv.constraint_mono
  · intro uStar hmin
    refine expBenchmarkProblem.exists_constraint_violated_of_isLocalMin (by norm_num)
      hv.obj_diff hv.constraint_mono hv.constraint_diff (by norm_num) hmin ?_
    simp [expBenchmarkProblem, deriv_id'']
  · intro uStar ε hε hmin
    exact expBenchmarkProblem.first_gd_step_projected_ge hv.box_closed hv.obj_diff
      hv.constraint_mono hv.constraint_diff (by norm_num) (by norm_num) hε
      (fun _ _ ↦ Set.mem_univ _) hmin

/-- The 20 initial solutions `(x, y, z)` for the N-dimensional benchmark problem listed in
Table 5 (`ecai.tex:585-604`). -/
@[expose] def table5InitialSolutions : List (Fin 3 → ℝ) :=
  [ ![4, 2, 2], ![4, 3, 2], ![4, 4, 2], ![4, 5, 2], ![4, 5, 3],
    ![4, 3, 4], ![4, 3, 5], ![4, 4, 4], ![4, 5, 4], ![4, 4, 5],
    ![4, 5, 5], ![5, 3, 4], ![5, 4, 4], ![5, 5, 4], ![5, 4, 5],
    ![5, 5, 5], ![5, 6, 6], ![6, 5, 5], ![5, 6, 5], ![6, 5, 6] ]

private lemma exp_three_gt_twenty : (20 : ℝ) < Real.exp 3 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he3 : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul] at he3
  norm_num at he3
  linarith

private lemma exp_five_gt_hundred : (100 : ℝ) < Real.exp 5 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he5 : (2.7182818283 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  rw [← Real.exp_nat_mul] at he5
  norm_num at he5
  linarith

private lemma expBenchmarkProblem_feasible_of_bounds {u : Fin 3 → ℝ}
    (hx : 4 ≤ u 0) (hy : 2 ≤ u 1) (hz : 2 ≤ u 2) :
    u ∈ expBenchmarkProblem.feasibleSet := by
  rw [MonotoneTimeProblem.mem_feasibleSet_iff]
  refine ⟨fun _ _ ↦ Set.mem_univ _, fun i ↦ ?_⟩
  fin_cases i
  · rw [MonotoneTimeProblem.evalConstraint_def]
    dsimp only [expBenchmarkProblem]
    simp only [windowVec_def]
    norm_num
    have h1 : (3 : ℝ) ≤ 0.1 + 0.75 * u 0 := by linarith
    have he1 := exp_three_gt_twenty.le.trans (Real.exp_le_exp.mpr h1)
    linarith
  · rw [MonotoneTimeProblem.evalConstraint_def]
    dsimp only [expBenchmarkProblem]
    simp only [windowVec_def]
    norm_num
    have h2 : (5 : ℝ) ≤ 0.05 + u 0 + 0.5 * u 1 := by linarith
    have he2 := exp_five_gt_hundred.le.trans (Real.exp_le_exp.mpr h2)
    linarith
  · rw [MonotoneTimeProblem.evalConstraint_def]
    dsimp only [expBenchmarkProblem]
    simp only [windowVec_def]
    norm_num
    have h3 : (3 : ℝ) ≤ 0.1 * u 0 + 0.5 * u 1 + u 2 := by linarith
    have he3 := exp_three_gt_twenty.le.trans (Real.exp_le_exp.mpr h3)
    linarith

/-- Every one of the 20 initial points in Table 5 (`ecai.tex:585-604`) is strictly feasible
for `expBenchmarkProblem`. -/
theorem expBenchmarkProblem_table5_all_feasible :
    ∀ u ∈ table5InitialSolutions, u ∈ expBenchmarkProblem.feasibleSet := by
  intro u hu
  simp only [table5InitialSolutions, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact expBenchmarkProblem_feasible_of_bounds (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2405_01984
