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
public import PaperLib.Optimization.InputConvexNetwork.Recurrent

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
     `Optimization.Ficnn` (`PaperLib.Optimization.InputConvexNetwork.Basic`).
   - Coordinatewise monotonicity `monotone_dnnUnrollState` and `monotone_dnnUnrollOutput` for
     non-negative weights and non-decreasing activations (including `Real.relu`), and
     instantiation of `MonotoneTimeProblem`.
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
  `dnnWindowProblem`, `dnnWindowProblem_isValid`.
- **Exponential benchmark & joint non-vacuity**: `expBenchmarkProblem`,
  `expBenchmarkProblem_isValid`, `expBenchmarkProblem_joint_certificate`,
  `table5InitialSolutions`, `expBenchmarkProblem_table5_all_feasible`.

## Source correspondence

- `\label{sec:dhs_model}` (`ecai.tex:256-275`) and `Appendix A` / `Appendix B`
  (`ecai.tex:392-504`): `DHSParams`, `benchmarkDHSParams`, `chpOperationalRegion`,
  `dhsOperationalCost`, `producedHeat`, `deliveredHeat`, `pipeOutTempBeforeLoss`,
  `pipeOutTemp`, `simplifiedDeliveredHeat_eq_deliveredHeat`.
- `Appendix C` (`ecai.tex:505-557`): `dnnStepState`, `dnnUnrollState`, `dnnUnrollOutput`,
  `monotone_dnnUnrollOutput`, `dnnWindowProblem_isValid`.
- `Appendix D` and `Appendix E` (`ecai.tex:559-609`): `expBenchmarkProblem`,
  `expBenchmarkProblem_joint_certificate`, `table5InitialSolutions`,
  `expBenchmarkProblem_table5_all_feasible`.
-/

@[expose] public section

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
def benchmarkDHSParams : DHSParams where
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
def chpVertices : Set (ℝ × ℝ) :=
  {(0, 10), (10, 5), (70, 35), (0, 50)}

/-- Convex CHP feasible operational region `U_CHP` spanned by the four extreme operating
points (Figure 5 / Table 4). -/
def chpOperationalRegion : Set (ℝ × ℝ) :=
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
def dhsOperationalCost {T : ℕ} (a₀ a₁ : ℝ) (h p : Fin T → ℝ) : ℝ :=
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
def producedHeat (c m_s τ_s_in τ_r_out : ℝ) : ℝ :=
  c * m_s * (τ_s_in - τ_r_out)

/-- Delivered heat at the consumer `yᵢ = c ṁ_{s,i} (τ^{out}_{s,i} - τ^{in}_{r,i})`
(Appendix A). -/
def deliveredHeat (c m_s τ_s_out τ_r_in : ℝ) : ℝ :=
  c * m_s * (τ_s_out - τ_r_in)

/-- Water mass `Rᵢ = ∑_{k=0}^{γᵢ} ṁ_{s,i-k} Δt` flowing from period `i - γᵢ` to `i`. -/
def waterMassR (Δt : ℝ) (m_s : ℤ → ℝ) (i : ℤ) (γ : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (γ + 1), m_s (i - (k : ℤ)) * Δt

/-- Water mass `Sᵢ` flowing from period `i - n_{w,i}` to `i` (Appendix A). -/
def waterMassS (Δt : ℝ) (m_s : ℤ → ℝ) (i : ℤ) (γ n_w : ℕ) : ℝ :=
  if γ + 1 ≤ n_w then
    ∑ k ∈ Finset.range n_w, m_s (i - (k : ℤ)) * Δt
  else
    waterMassR Δt m_s i γ

/-- Pipe outlet temperature before heat loss `τ'^{out}_{s,i}` according to the node method
(`eq:no_temp_loss`). -/
noncomputable def pipeOutTempBeforeLoss (ρ A L Δt : ℝ) (m_s τ_s_in : ℤ → ℝ)
    (i : ℤ) (γ n_w : ℕ) (R S : ℝ) : ℝ :=
  (1 / (m_s i * Δt)) *
    ((R - ρ * A * L) * τ_s_in (i - (γ : ℤ)) +
      (∑ k ∈ Finset.Ico (i - (n_w : ℤ) + 1) (i - (γ : ℤ)), m_s k * Δt * τ_s_in k) +
      (m_s i * Δt + ρ * A * L - S) * τ_s_in (i - (n_w : ℤ)))

/-- Pipe outlet temperature `τ^{out}_{s,i}` accounting for heat loss (`eq:outlet_temp`). -/
noncomputable def pipeOutTemp (ρ A Δt c lam τ_am τ_out_no_loss m_s : ℝ)
    (γ : ℕ) (R S : ℝ) : ℝ :=
  τ_am + (τ_out_no_loss - τ_am) *
    Real.exp (-(lam * Δt / (A * ρ * c)) * ((γ : ℝ) + 1 / 2 + (S - R) / (m_s * Δt)))

/-- Simplified delivered heat formula from Appendix B (`ecai.tex:497`) under zero ambient and
return temperatures with unit time step `Δt = 1`. -/
noncomputable def simplifiedDeliveredHeat (ρ A L Δt c lam : ℝ) (h m_s τ_s_in : ℤ → ℝ)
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
def dnnStepState {kG nState nIn : ℕ} {widthG : Fin (kG + 1) → ℕ}
    (gNet : Optimization.Ficnn (nState + nIn) nState widthG) (σ : ℝ → ℝ)
    (s : Fin nState → ℝ) (u : Fin nIn → ℝ) : Fin nState → ℝ :=
  gNet.eval σ (Sum.elim s u ∘ finSumFinEquiv.symm)

/-- Unrolled recurrent state sequence `s_0, s_1, ..., s_t` over time steps (Appendix C,
step 4, `ecai.tex:546-548`). -/
def dnnUnrollState {kG nState nIn : ℕ} {widthG : Fin (kG + 1) → ℕ}
    (gNet : Optimization.Ficnn (nState + nIn) nState widthG) (σ : ℝ → ℝ)
    (s₀ : Fin nState → ℝ) (uSeq : ℕ → (Fin nIn → ℝ)) (t : ℕ) : Fin nState → ℝ :=
  Nat.rec s₀ (fun m s ↦ dnnStepState gNet σ s (uSeq m)) t

/-- Unrolled recurrent neural network scalar output `y_t = f(s_t, u_t)` at step `t`
(`ecai.tex:546-548`). -/
def dnnUnrollOutput {kG kF nState nIn : ℕ}
    {widthG : Fin (kG + 1) → ℕ} {widthF : Fin (kF + 1) → ℕ}
    (gNet : Optimization.Ficnn (nState + nIn) nState widthG)
    (fNet : Optimization.Ficnn (nState + nIn) 1 widthF)
    (σ : ℝ → ℝ) (s₀ : Fin nState → ℝ) (uSeq : ℕ → (Fin nIn → ℝ)) (t : ℕ) : ℝ :=
  fNet.evalScalar σ (Sum.elim (dnnUnrollState gNet σ s₀ uSeq t) (uSeq t) ∘ finSumFinEquiv.symm)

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

/-- Coordinatewise monotonicity of the unrolled DNN output `y_t = f(s_t, u_t)` in the control
sequence `uSeq` when both `gNet` and `fNet` have non-negative weights and non-negative input
weights and `σ` is non-decreasing. -/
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
  exact sum_elim_mono (monotone_dnnUnrollState gNet hWg hSg hσ s₀ t hu) (hu t)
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

/-- Moving-window constraint model derived from a non-negative-weight `Ficnn` network `fNet`
acting on the moving window `ℝ^{n_w + 1}` with linear cost `Jᵢ(uᵢ) = cᵢ uᵢ`. -/
def dnnWindowProblem {T n_w kF : ℕ} {widthF : Fin (kF + 1) → ℕ}
    (U : Fin T → Set ℝ) (uHist : ℤ → ℝ) (costCoeff : Fin T → ℝ)
    (fNet : Fin T → Optimization.Ficnn (n_w + 1) 1 widthF)
    (σ : ℝ → ℝ) (q : Fin T → ℝ) : MonotoneTimeProblem T n_w where
  U := U
  uHist := uHist
  J := fun i x ↦ costCoeff i * x
  f := fun i w ↦ (fNet i).evalScalar σ w
  q := q

/-- Every non-negative-weight `dnnWindowProblem` with differentiable monotone activation `σ`
satisfies all monotonicity and regularity conditions of `MonotoneTimeProblem.IsValid`. -/
theorem dnnWindowProblem_isValid {T n_w kF : ℕ} {widthF : Fin (kF + 1) → ℕ}
    {U : Fin T → Set ℝ} (hcl : ∀ i, IsClosed (U i)) (hne : ∀ i, (U i).Nonempty)
    (uHist : ℤ → ℝ) {costCoeff : Fin T → ℝ} (hc : ∀ i, 0 ≤ costCoeff i)
    (fNet : Fin T → Optimization.Ficnn (n_w + 1) 1 widthF)
    (hW : ∀ i, (fNet i).IsNonnegWeights) (hS : ∀ i, (fNet i).IsNonnegInputWeights)
    {σ : ℝ → ℝ} (hσ_mono : Monotone σ) (hσ_diff : Differentiable ℝ σ)
    (q : Fin T → ℝ) :
    (dnnWindowProblem U uHist costCoeff fNet σ q).IsValid where
  box_closed := hcl
  box_nonempty := hne
  obj_mono := fun i ↦ monotone_mul_left_of_nonneg (hc i)
  obj_diff := fun i ↦ differentiable_id.const_mul (costCoeff i)
  constraint_mono := fun i u v huv ↦
    (fNet i).monotone_eval (hW i) (hS i) hσ_mono huv 0
  constraint_diff := by
    intro i
    have hhidden : ∀ l : Fin (kF + 1),
        Differentiable ℝ (fun w : Fin (n_w + 1) → ℝ ↦ (fNet i).evalHidden σ w l) := by
      intro l
      refine Fin.induction ?_ ?_ l
      · rw [differentiable_pi]
        intro j
        have hlin : Differentiable ℝ (fun w : Fin (n_w + 1) → ℝ ↦
            ((fNet i).firstSkip *ᵥ w + (fNet i).firstBias) j) := by
          simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
          exact (Differentiable.fun_sum fun m _ ↦
            (differentiable_apply m).const_mul _).add (differentiable_const _)
        simpa [Optimization.Ficnn.evalHidden_zero] using hσ_diff.fun_comp hlin
      · intro m ihm
        rw [differentiable_pi]
        intro j
        have hlin : Differentiable ℝ (fun w : Fin (n_w + 1) → ℝ ↦
            ((fNet i).interWeight m *ᵥ (fNet i).evalHidden σ w m.castSucc +
              (fNet i).interSkip m *ᵥ w + (fNet i).interBias m) j) := by
          simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
          refine ((Differentiable.fun_sum fun r _ ↦
            (differentiable_pi.mp ihm r).const_mul _).add
            (Differentiable.fun_sum fun r _ ↦
              (differentiable_apply r).const_mul _)).add (differentiable_const _)
        simpa [Optimization.Ficnn.evalHidden_succ] using hσ_diff.fun_comp hlin
    have hout : Differentiable ℝ (fun w : Fin (n_w + 1) → ℝ ↦
        (fNet i).eval σ w 0) := by
      simp only [Optimization.Ficnn.eval_apply, Pi.add_apply, Matrix.mulVec, dotProduct]
      refine ((Differentiable.fun_sum fun r _ ↦
        (differentiable_pi.mp (hhidden (Fin.last kF)) r).const_mul _).add
        (Differentiable.fun_sum fun r _ ↦
          (differentiable_apply r).const_mul _)).add (differentiable_const _)
    simpa [dnnWindowProblem, Optimization.Ficnn.evalScalar_def] using hout

/-! ### 3. Three-Variable Exponential Benchmark and Joint Non-Vacuity (Appendices D & E) -/

/-- Three-variable exponential benchmark problem from Appendix D (`ecai.tex:559-571`):
`min J(x, y, z) = x + y + z` subject to
`exp(0.1 + 0.75 x) ≥ 15`, `exp(0.05 + x + 0.5 y) ≥ 100`, `exp(0.1 x + 0.5 y + z) ≥ 10`. -/
noncomputable def expBenchmarkProblem : MonotoneTimeProblem 3 2 where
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
def table5InitialSolutions : List (Fin 3 → ℝ) :=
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
