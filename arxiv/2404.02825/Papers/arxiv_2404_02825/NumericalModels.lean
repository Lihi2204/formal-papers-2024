module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Sara Bicego, Dante Kalise,
   "Control of high-dimensional collective dynamics by deep neural feedback laws and kinetic
   modelling", arXiv:2404.02825 (v2, 2025-07-14), https://arxiv.org/abs/2404.02825v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2404_02825.BinaryDynamics
public import Papers.arxiv_2404_02825.BinaryOptimalControl
public import Papers.arxiv_2404_02825.ConsensusDARE
public import Papers.arxiv_2404_02825.NeuralFeedback

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Synthetic Data Generation, Monte Carlo Boltzmann Simulation, and Numerical Models

Formalization of Section 5.3 (`\ref{alg_data}` and complexity Remark) and Section 6 (`\ref{alg2}`,
Test 1 Sznajd, Test 2 Cucker–Smale, Test 3 quasi-Morse) of Albi, Bicego, and Kalise
(`arXiv:2404.02825v2`, `2025-07-14`) under standard Lean axioms.

## Main declarations

- **Synthetic data & linear parameter scaling**: `syntheticDataSample`,
  `syntheticDataSample_snd_eq_tilde_din`, `syntheticControlDataset`, `syntheticStateDataset`,
  `oneHiddenFNN`, `oneHiddenLSTMHybrid`, `lstmCell_paramCount_le_oneHiddenFNN_fourMul`,
  `tendsto_paramCount_div_linear`.
- **Monte Carlo Boltzmann (`alg2`)**: `coupleState`, `unpackCoupleState`, `mcBoltzmannControlStep`,
  `mcBoltzmannDirectStep`, `mcBoltzmannControlStep_eq_binaryStep`,
  `mcBoltzmannDirectStep_eq_mcBoltzmannControlStep`, `mcBoltzmannRollout`,
  `sum_vel_mcBoltzmannControlStep_zero_eq`.
- **Test 1 (Sznajd)**: `sznajdKernel`, `sznajdMeanFieldOp`, `sznajdMeanFieldCost`,
  `sznajdBinaryEulerStep`, `sznajdLiteralLine856Step`, `sznajdMeanFieldControl`,
  `sznajdBinaryEulerStep_mem_Icc_neg_one`, `sznajd_line856_counterexample`.
- **Test 2 (Cucker–Smale consensus)**: `csKernel`, `norm_sq_consensus_add_eq`,
  `csStageCost_eq_infHorizonQuadStageCost`, `consensus_cost_operators_counterexample`,
  `witness_cs_test2_consensus_dare`.
- **Test 3 (quasi-Morse potential)**: `morseRadial`, `morsePotential`, `quasiMorsePosKernel`,
  `quasiMorseSelfPropulsion`, `quasiMorseGenMat`, `quasiMorseGenMat_mulVec_eq`,
  `hasFDerivAt_morsePotential_sub`, `isControllable_quasiMorseDisc`, `witness_quasiMorse_test3`,
  `witness_quasiMorse_test3_consensus`.

## Source correspondence

In `main.tex`:
- Section 5.3 (`lines 770–798`): `alg_data` and parameter-complexity Remark.
- Section 6 (`lines 807–827`): `alg2` Monte Carlo Boltzmann scheme.
- Section 6.1 (`lines 830–880`): Test 1 Sznajd model (`\eqref{test0mf}`, `\eqref{u_mf0}`).
- Section 6.2 (`lines 906–960`): Test 2 Cucker–Smale model (`\eqref{cscost}`,
  `\eqref{cost_operators}`).
- Section 6.3 (`lines 1067–1104`): Test 3 quasi-Morse potential model (`\eqref{potential}`).

## Formalization Notes

- Section 5.3 `alg_data` (`line 778`): double Forward Euler update `s + Δt(As + Bu)`
  (`Errata.lean`).
- Section 6.1 (`line 834`, `\eqref{test0mf}`): prints unbound `f(t, x_*) dx dt` instead of
  `f(t, x) dx dt`.
- Section 6.1 (`line 840`): prints `f(t, x) dx_*` inside `\mathcal{P}[f](t, x)` instead of
  `f(t, x_*) dx_*` (`sznajd_line840_counterexample` in `Errata.lean`).
- Section 6.1 (`line 856`): literal `x^n + Δt(...)` in `x_*^{n+1}` instead of `x_*^n + Δt(...)`
  (`sznajd_line856_counterexample`).
- Section 6.2 (`line 956`, `\eqref{cost_operators}`): omits the `1 / 2` factor in `Q` while keeping
  `R = (γ / 2) • 1` (`consensus_cost_operators_counterexample`).
- Section 6.3 (`lines 1096–1101`): literal `[A_x]_{i,j}` uses interleaved `j = i ± 1` with unbound
  `m` rather than the stacked `2 × 2 ⊗ I_d` block `binaryInteractionBlock` for `(x, x_*, v, v_*)`
  (`quasiMorse_ax_literal_counterexample` in `Errata.lean`).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2404_02825

private lemma pairVec_extract_eq {d : ℕ} (u : Fin 2 × Fin d → ℝ) :
    pairVec (fun i ↦ u (0, i)) (fun i ↦ u (1, i)) = u := by
  ext ⟨a, i⟩; fin_cases a <;> rfl

/-! ### Section 5.3: Synthetic Data Generation (`alg_data`) and Complexity Remark -/

section SyntheticDataAndComplexity
section AlgDataSample
variable {d : ℕ} (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
  (R : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ)
  (P_mat : Matrix ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d))
    ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) ℝ)
  (x x_star v v_star : Fin d → ℝ) (Δt : ℝ)

/-- Single synthetic sample `(u, s')` from repaired Algorithm 2 (`alg_data`). -/
noncomputable def syntheticDataSample :
    (Fin 2 × Fin d → ℝ) × ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d) → ℝ) :=
  let s := Sum.elim (pairVec x x_star) (pairVec v v_star)
  let A := binaryFullStateMat P Δt x x_star; let B := binaryFullControlMat (d := d) Δt
  let u := sdreFeedback (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_mat) s
  (u, A *ᵥ s + B *ᵥ u)

theorem syntheticDataSample_def : syntheticDataSample P R P_mat x x_star v v_star Δt =
    (let s := Sum.elim (pairVec x x_star) (pairVec v v_star)
     let A := binaryFullStateMat P Δt x x_star; let B := binaryFullControlMat (d := d) Δt
     let u := sdreFeedback (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_mat) s
     (u, A *ᵥ s + B *ᵥ u)) := rfl

theorem syntheticDataSample_snd_eq_alg1Step :
    (syntheticDataSample P R P_mat x x_star v v_star Δt).2 =
      alg1Step (fun _ ↦ binaryFullStateMat P Δt x x_star) (fun _ ↦ binaryFullControlMat Δt)
        R (fun _ ↦ P_mat) (Sum.elim (pairVec x x_star) (pairVec v v_star)) := rfl

/-- Repaired `alg_data` post-interaction state reproduces `\eqref{tilde_din}` componentwise. -/
theorem syntheticDataSample_snd_eq_tilde_din :
    let samp := syntheticDataSample P R P_mat x x_star v v_star Δt
    samp.2 = Sum.elim
      (pairVec (fun i ↦ x i + Δt * v i) (fun i ↦ x_star i + Δt * v_star i))
      (pairVec (fun i ↦ v i + Δt * (P x x_star * (v_star i - v i) + samp.1 (0, i)))
        (fun i ↦ v_star i + Δt * (P x_star x * (v i - v_star i) + samp.1 (1, i)))) := by
  dsimp only [syntheticDataSample]
  set u := sdreFeedback (fun _ ↦ binaryFullStateMat P Δt x x_star)
    (fun _ ↦ binaryFullControlMat (d := d) Δt) R (fun _ ↦ P_mat)
    (Sum.elim (pairVec x x_star) (pairVec v v_star))
  conv_lhs => rw [← pairVec_extract_eq u]
  exact binaryFullStateMat_mulVec_add_eq P Δt x x_star v v_star _ _
end AlgDataSample

section Datasets
variable {ι : Type*} {d : ℕ} (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
  (R : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ)
  (P_fn : (((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) → ℝ) → ℝ →
    Matrix ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) ℝ)
  (samples : ι → (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) × ℝ)

/-- Control dataset `\mathcal{T}_{\mathbf{u}}` from `alg_data`. -/
noncomputable def syntheticControlDataset (i : ι) :
    (((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) → ℝ) × ℝ × (Fin 2 × Fin d → ℝ) :=
  let (x, x_star, v, v_star, Δt) := samples i
  let s := Sum.elim (pairVec x x_star) (pairVec v v_star)
  (s, Δt, (syntheticDataSample P R (P_fn s Δt) x x_star v v_star Δt).1)

/-- Post-interaction state dataset `\mathcal{T}_{\mathbf{s}'}` from `alg_data`. -/
noncomputable def syntheticStateDataset (i : ι) :
    (((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) → ℝ) × ℝ ×
      ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d) → ℝ) :=
  let (x, x_star, v, v_star, Δt) := samples i
  let s := Sum.elim (pairVec x x_star) (pairVec v v_star)
  (s, Δt, (syntheticDataSample P R (P_fn s Δt) x x_star v v_star Δt).2)
end Datasets

/-- Single-hidden-layer `MixedActFNN` (`inDim → hiddenDim → outDim`) with activation `σ`. -/
def oneHiddenFNN (inDim hiddenDim outDim : ℕ) (σ : ℝ → ℝ)
    (L₁ : NeuralNetwork.AffineLayer inDim hiddenDim)
    (L₂ : NeuralNetwork.AffineLayer hiddenDim outDim) : MixedActFNN :=
  ⟨inDim, outDim, MixedActChain.cons L₁ σ (MixedActChain.single L₂)⟩

/-- One-to-one `LSTMCell` (`inDim → hidDim`) with affine output head (`→ outDim`). -/
def oneHiddenLSTMHybrid (inDim hidDim outDim : ℕ) (σ ρ : ℝ → ℝ)
    (cell : LSTMCell inDim hidDim) (L_out : NeuralNetwork.AffineLayer hidDim outDim) :
    HybridLSTMNet :=
  ⟨inDim, hidDim, outDim, cell, σ, ρ, MixedActChain.single L_out⟩

theorem oneHiddenFNN_paramCount (inDim hiddenDim outDim : ℕ) (σ : ℝ → ℝ)
    (L₁ : NeuralNetwork.AffineLayer inDim hiddenDim)
    (L₂ : NeuralNetwork.AffineLayer hiddenDim outDim) :
    (oneHiddenFNN inDim hiddenDim outDim σ L₁ L₂).paramCount =
      hiddenDim * (inDim + 1 + outDim) + outDim := by
  rw [oneHiddenFNN, MixedActFNN.paramCount_def]; simp; ring

theorem oneHiddenFNN_fourMul_paramCount (inDim n outDim : ℕ) (σ : ℝ → ℝ)
    (L₁ : NeuralNetwork.AffineLayer inDim (4 * n))
    (L₂ : NeuralNetwork.AffineLayer (4 * n) outDim) :
    (oneHiddenFNN inDim (4 * n) outDim σ L₁ L₂).paramCount =
      4 * n * (inDim + 1 + outDim) + outDim := by rw [oneHiddenFNN_paramCount]

theorem oneHiddenLSTMHybrid_paramCount (inDim n outDim : ℕ) (σ ρ : ℝ → ℝ)
    (cell : LSTMCell inDim n) (L_out : NeuralNetwork.AffineLayer n outDim) :
    (oneHiddenLSTMHybrid inDim n outDim σ ρ cell L_out).paramCount =
      3 * (inDim + 1) * n + outDim * (n + 1) := by
  have hp : (oneHiddenLSTMHybrid inDim n outDim σ ρ cell L_out).paramCount =
      cell.paramCount + (MixedActChain.single L_out).paramCount := rfl
  rw [hp, cell.paramCount_eq, MixedActChain.paramCount_single]; ring

/-- Comparison from complexity Remark: an `n`-neuron `LSTMCell` (and `oneHiddenLSTMHybrid`)
uses at most as many parameters as a `4 * n`-neuron `oneHiddenFNN`. -/
theorem lstmCell_paramCount_le_oneHiddenFNN_fourMul (inDim n outDim : ℕ) (σ ρ : ℝ → ℝ)
    (cell : LSTMCell inDim n) (L₁ : NeuralNetwork.AffineLayer inDim (4 * n))
    (L₂ : NeuralNetwork.AffineLayer (4 * n) outDim)
    (L_out : NeuralNetwork.AffineLayer n outDim) :
    cell.paramCount ≤ (oneHiddenFNN inDim (4 * n) outDim σ L₁ L₂).paramCount ∧
      (oneHiddenLSTMHybrid inDim n outDim σ ρ cell L_out).paramCount ≤
        (oneHiddenFNN inDim (4 * n) outDim σ L₁ L₂).paramCount := by
  rw [cell.paramCount_eq, oneHiddenLSTMHybrid_paramCount, oneHiddenFNN_fourMul_paramCount]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Linear `O(n)` parameter-count scaling for `4 * n`-width `oneHiddenFNN` and `n`-width
`LSTMCell` as `n → ∞`. -/
theorem tendsto_paramCount_div_linear (inDim outDim : ℕ) (σ : ℝ → ℝ)
    (L₁ : ∀ n, NeuralNetwork.AffineLayer inDim (4 * n))
    (L₂ : ∀ n, NeuralNetwork.AffineLayer (4 * n) outDim) (cell : ∀ n, LSTMCell inDim n) :
    Tendsto (fun n : ℕ ↦
        ((oneHiddenFNN inDim (4 * n) outDim σ (L₁ n) (L₂ n)).paramCount : ℝ) / n)
      atTop (𝓝 (4 * ((inDim : ℝ) + 1 + outDim))) ∧
    Tendsto (fun n : ℕ ↦ ((cell n).paramCount : ℝ) / n)
      atTop (𝓝 (3 * ((inDim : ℝ) + 1))) := by
  refine ⟨?_, ?_⟩
  · have hev : (fun n : ℕ ↦
        ((oneHiddenFNN inDim (4 * n) outDim σ (L₁ n) (L₂ n)).paramCount : ℝ) / n) =ᶠ[atTop]
        fun n : ℕ ↦ 4 * ((inDim : ℝ) + 1 + outDim) + (outDim : ℝ) / n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [oneHiddenFNN_fourMul_paramCount]; push_cast; field_simp
    have hlim : Tendsto (fun n : ℕ ↦ 4 * ((inDim : ℝ) + 1 + outDim) + (outDim : ℝ) / n)
        atTop (𝓝 (4 * ((inDim : ℝ) + 1 + outDim))) := by
      simpa only [add_zero] using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    exact hlim.congr' hev.symm
  · have hev : (fun n : ℕ ↦ ((cell n).paramCount : ℝ) / n) =ᶠ[atTop]
        fun _ : ℕ ↦ 3 * ((inDim : ℝ) + 1) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [(cell n).paramCount_eq]; push_cast; field_simp
    exact tendsto_const_nhds.congr' hev.symm

end SyntheticDataAndComplexity

/-! ### Section 6: Monte Carlo Simulation for Boltzmann Dynamics (`alg2`) -/

section MonteCarloBoltzmann

/-- Pack pair `k` `(σ (k, false), σ (k, true))` into `(x_{i_k}, x_{j_k}, v_{i_k}, v_{j_k})`. -/
def coupleState {M d : ℕ} (agents : Fin (2 * M) → PhaseSpace d)
    (σ : Fin M × Bool ≃ Fin (2 * M)) (k : Fin M) :
    ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) → ℝ :=
  let a₀ := agents (σ (k, false)); let a₁ := agents (σ (k, true))
  Sum.elim (pairVec a₀.1.ofLp a₁.1.ofLp) (pairVec a₀.2.ofLp a₁.2.ofLp)

/-- Unpack `(x, x_*, v, v_*)` back to agent `false` (`(x, v)`) or `true` (`(x_*, v_*)`). -/
def unpackCoupleState {d : ℕ} (s : ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) → ℝ) (b : Bool) :
    PhaseSpace d :=
  let a : Fin 2 := if b then 1 else 0
  (WithLp.toLp 2 (fun i ↦ s (Sum.inl (a, i))), WithLp.toLp 2 (fun i ↦ s (Sum.inr (a, i))))

@[simp, grind =] lemma unpackCoupleState_coupleState_false {M d : ℕ}
    (agents : Fin (2 * M) → PhaseSpace d) (σ : Fin M × Bool ≃ Fin (2 * M)) (k : Fin M) :
    unpackCoupleState (coupleState agents σ k) false = agents (σ (k, false)) := by ext i <;> rfl
@[simp, grind =] lemma unpackCoupleState_coupleState_true {M d : ℕ}
    (agents : Fin (2 * M) → PhaseSpace d) (σ : Fin M × Bool ≃ Fin (2 * M)) (k : Fin M) :
    unpackCoupleState (coupleState agents σ k) true = agents (σ (k, true)) := by ext i <;> rfl

/-- Monte Carlo Boltzmann step (`alg2`) with approximated feedback `u_approx`. -/
noncomputable def mcBoltzmannControlStep {M d : ℕ} (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (u_approx : (((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) → ℝ) → ℝ → (Fin 2 × Fin d → ℝ))
    (Δt : ℝ) (σ : Fin M × Bool ≃ Fin (2 * M)) (agents : Fin (2 * M) → PhaseSpace d) :
    Fin (2 * M) → PhaseSpace d := fun p ↦
  let kb := σ.symm p; let a₀ := agents (σ (kb.1, false)); let a₁ := agents (σ (kb.1, true))
  let s := coupleState agents σ kb.1
  unpackCoupleState
    (binaryFullStateMat P Δt a₀.1.ofLp a₁.1.ofLp *ᵥ s + binaryFullControlMat Δt *ᵥ u_approx s Δt)
    kb.2

/-- Direct post-interaction network Monte Carlo Boltzmann step. -/
def mcBoltzmannDirectStep {M d : ℕ}
    (s_approx : (((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) → ℝ) → ℝ →
      (((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) → ℝ))
    (Δt : ℝ) (σ : Fin M × Bool ≃ Fin (2 * M)) (agents : Fin (2 * M) → PhaseSpace d) :
    Fin (2 * M) → PhaseSpace d := fun p ↦
  let kb := σ.symm p; unpackCoupleState (s_approx (coupleState agents σ kb.1) Δt) kb.2

theorem mcBoltzmannControlStep_apply_pair {M d : ℕ} (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (u_approx : (((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) → ℝ) → ℝ → (Fin 2 × Fin d → ℝ))
    (Δt : ℝ) (σ : Fin M × Bool ≃ Fin (2 * M)) (agents : Fin (2 * M) → PhaseSpace d)
    (k : Fin M) (b : Bool) :
    mcBoltzmannControlStep P u_approx Δt σ agents (σ (k, b)) =
      let a₀ := agents (σ (k, false)); let a₁ := agents (σ (k, true))
      let s := coupleState agents σ k
      unpackCoupleState (binaryFullStateMat P Δt a₀.1.ofLp a₁.1.ofLp *ᵥ s +
        binaryFullControlMat Δt *ᵥ u_approx s Δt) b := by simp [mcBoltzmannControlStep]

/-- Componentwise binary update produced by `mcBoltzmannControlStep` on each matched pair. -/
theorem mcBoltzmannControlStep_eq_binaryStep {M d : ℕ} (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (u_approx : (((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) → ℝ) → ℝ → (Fin 2 × Fin d → ℝ))
    (Δt : ℝ) (σ : Fin M × Bool ≃ Fin (2 * M)) (agents : Fin (2 * M) → PhaseSpace d)
    (k : Fin M) :
    let a₀ := agents (σ (k, false)); let a₁ := agents (σ (k, true))
    let u := u_approx (coupleState agents σ k) Δt
    mcBoltzmannControlStep P u_approx Δt σ agents (σ (k, false)) =
      (a₀.1 + Δt • a₀.2,
        a₀.2 + Δt • (P a₀.1.ofLp a₁.1.ofLp • (a₁.2 - a₀.2) + WithLp.toLp 2 fun i ↦ u (0, i))) ∧
    mcBoltzmannControlStep P u_approx Δt σ agents (σ (k, true)) =
      (a₁.1 + Δt • a₁.2,
        a₁.2 + Δt • (P a₁.1.ofLp a₀.1.ofLp • (a₀.2 - a₁.2) +
          WithLp.toLp 2 fun i ↦ u (1, i))) := by
  intro a₀ a₁ u
  have hmul :
      binaryFullStateMat P Δt a₀.1.ofLp a₁.1.ofLp *ᵥ coupleState agents σ k +
          binaryFullControlMat Δt *ᵥ u =
        Sum.elim (pairVec (fun i ↦ a₀.1 i + Δt * a₀.2 i) (fun i ↦ a₁.1 i + Δt * a₁.2 i))
          (pairVec
            (fun i ↦ a₀.2 i + Δt * (P a₀.1.ofLp a₁.1.ofLp * (a₁.2 i - a₀.2 i) + u (0, i)))
            (fun i ↦ a₁.2 i + Δt * (P a₁.1.ofLp a₀.1.ofLp * (a₀.2 i - a₁.2 i) + u (1, i)))) := by
    conv_lhs => rw [← pairVec_extract_eq u]
    exact binaryFullStateMat_mulVec_add_eq P Δt a₀.1.ofLp a₁.1.ofLp a₀.2.ofLp a₁.2.ofLp _ _
  rw [mcBoltzmannControlStep_apply_pair, mcBoltzmannControlStep_apply_pair]
  change unpackCoupleState (_ *ᵥ _ + _ *ᵥ _) false = _ ∧
    unpackCoupleState (_ *ᵥ _ + _ *ᵥ _) true = _
  rw [hmul]; constructor <;> ext i <;>
    simp [unpackCoupleState, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul, mul_add]

/-- Exact agreement between `mcBoltzmannDirectStep` and `mcBoltzmannControlStep` when
`s_approx s Δt = A *ᵥ s + B *ᵥ u_approx s Δt`. -/
theorem mcBoltzmannDirectStep_eq_mcBoltzmannControlStep {M d : ℕ}
    (P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ)
    (u_approx : (((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) → ℝ) → ℝ → (Fin 2 × Fin d → ℝ))
    (s_approx : (((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) → ℝ) → ℝ →
      (((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) → ℝ))
    (Δt : ℝ) (σ : Fin M × Bool ≃ Fin (2 * M)) (agents : Fin (2 * M) → PhaseSpace d)
    (hagree : ∀ k : Fin M,
      let a₀ := agents (σ (k, false)); let a₁ := agents (σ (k, true))
      let s := coupleState agents σ k
      s_approx s Δt =
        binaryFullStateMat P Δt a₀.1.ofLp a₁.1.ofLp *ᵥ s +
          binaryFullControlMat Δt *ᵥ u_approx s Δt) :
    mcBoltzmannDirectStep s_approx Δt σ agents =
      mcBoltzmannControlStep P u_approx Δt σ agents := by
  funext p; simp only [mcBoltzmannDirectStep, mcBoltzmannControlStep]; rw [hagree (σ.symm p).1]

/-- Adaptive-time-step Monte Carlo Boltzmann rollout. -/
def mcBoltzmannRollout {M d : ℕ}
    (stepFn : ℝ → (Fin M × Bool ≃ Fin (2 * M)) →
      (Fin (2 * M) → PhaseSpace d) → (Fin (2 * M) → PhaseSpace d))
    (Δt_seq : ℕ → ℝ) (σ_seq : ℕ → Fin M × Bool ≃ Fin (2 * M))
    (agents₀ : Fin (2 * M) → PhaseSpace d) : ℕ → Fin (2 * M) → PhaseSpace d
  | 0 => agents₀
  | n + 1 => stepFn (Δt_seq n) (σ_seq n) (mcBoltzmannRollout stepFn Δt_seq σ_seq agents₀ n)

/-- Momentum conservation across all `2 * M` agents under uncontrolled `alg2` with symmetric
interaction kernel `P`. -/
theorem sum_vel_mcBoltzmannControlStep_zero_eq {M d : ℕ}
    {P : (Fin d → ℝ) → (Fin d → ℝ) → ℝ} (hP : ∀ x y, P x y = P y x) (Δt : ℝ)
    (σ : Fin M × Bool ≃ Fin (2 * M)) (agents : Fin (2 * M) → PhaseSpace d) :
    (∑ p : Fin (2 * M), (mcBoltzmannControlStep P 0 Δt σ agents p).2) =
      ∑ p : Fin (2 * M), (agents p).2 := by
  have reindex : ∀ f : Fin (2 * M) → EuclideanSpace ℝ (Fin d),
      (∑ p : Fin (2 * M), f p) = ∑ k : Fin M, (f (σ (k, false)) + f (σ (k, true))) := fun f ↦ by
    rw [← Equiv.sum_comp σ, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [add_comm]
  rw [reindex, reindex]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  obtain ⟨h0, h1⟩ := mcBoltzmannControlStep_eq_binaryStep P 0 Δt σ agents k
  rw [h0, h1]; dsimp only
  rw [hP (agents (σ (k, true))).1.ofLp (agents (σ (k, false))).1.ofLp]
  ext i; simp only [Pi.zero_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    add_zero]; ring

end MonteCarloBoltzmann

/-! ### Section 6.1: Test 1 — First-Order Sznajd Opinion-Dynamics Model -/

section Test1Sznajd

/-- Sznajd interaction kernel `P(x, x_*) = β (1 - x^2)`. -/
def sznajdKernel (β x _x_star : ℝ) : ℝ := β * (1 - x ^ 2)
theorem sznajdKernel_def (β : ℝ) : sznajdKernel β = fun x _x_star ↦ β * (1 - x ^ 2) := rfl
@[simp, grind =] lemma sznajdKernel_apply (β x x_star : ℝ) :
    sznajdKernel β x x_star = β * (1 - x ^ 2) := rfl
theorem sznajdKernel_one (β x_star : ℝ) : sznajdKernel β 1 x_star = 0 := by simp
theorem sznajdKernel_neg_one (β x_star : ℝ) : sznajdKernel β (-1) x_star = 0 := by simp
theorem sznajdKernel_eq_zero_iff (β x x_star : ℝ) :
    sznajdKernel β x x_star = 0 ↔ β = 0 ∨ x = 1 ∨ x = -1 := by
  rw [sznajdKernel_apply, mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ)), sq_eq_one_iff]

/-- Sznajd mean-field interaction operator `\mathcal{P}[f](t, x)` (repaired `f(t, x_*)`). -/
noncomputable def sznajdMeanFieldOp (β : ℝ) (Ω : Set ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ x_star in Ω, sznajdKernel β x x_star * (x_star - x) * f t x_star
theorem sznajdMeanFieldOp_def (β : ℝ) (Ω : Set ℝ) (f : ℝ → ℝ → ℝ) : sznajdMeanFieldOp β Ω f =
    fun t x ↦ ∫ x_star in Ω, sznajdKernel β x x_star * (x_star - x) * f t x_star := rfl
@[simp, grind =] lemma sznajdMeanFieldOp_apply (β : ℝ) (Ω : Set ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) :
    sznajdMeanFieldOp β Ω f t x =
      ∫ x_star in Ω, sznajdKernel β x x_star * (x_star - x) * f t x_star := rfl
theorem sznajdMeanFieldOp_one (β : ℝ) (Ω : Set ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ) :
    sznajdMeanFieldOp β Ω f t 1 = 0 := by simp [sznajdMeanFieldOp]
theorem sznajdMeanFieldOp_neg_one (β : ℝ) (Ω : Set ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ) :
    sznajdMeanFieldOp β Ω f t (-1) = 0 := by simp [sznajdMeanFieldOp]

/-- Mean-field consensus cost functional `\mathcal{J}(f, u)` (`\eqref{test0mf}`). -/
noncomputable def sznajdMeanFieldCost (T γ xBar : ℝ) (Ω : Set ℝ) (f u : ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in Set.Icc 0 T, ∫ x in Ω, ((x - xBar) ^ 2 + γ * u t x ^ 2) * f t x
theorem sznajdMeanFieldCost_def (T γ xBar : ℝ) (Ω : Set ℝ) : sznajdMeanFieldCost T γ xBar Ω =
    fun f u ↦ ∫ t in Set.Icc 0 T, ∫ x in Ω, ((x - xBar) ^ 2 + γ * u t x ^ 2) * f t x := rfl
@[simp, grind =] lemma sznajdMeanFieldCost_apply (T γ xBar : ℝ) (Ω : Set ℝ) (f u : ℝ → ℝ → ℝ) :
    sznajdMeanFieldCost T γ xBar Ω f u =
      ∫ t in Set.Icc 0 T, ∫ x in Ω, ((x - xBar) ^ 2 + γ * u t x ^ 2) * f t x := rfl
theorem sznajdMeanFieldCost_nonneg {T γ : ℝ} (hγ : 0 ≤ γ) (xBar : ℝ) (Ω : Set ℝ)
    {f : ℝ → ℝ → ℝ} (hf : ∀ t x, 0 ≤ f t x) (u : ℝ → ℝ → ℝ) :
    0 ≤ sznajdMeanFieldCost T γ xBar Ω f u :=
  integral_nonneg fun t ↦ integral_nonneg fun x ↦
    mul_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hγ (sq_nonneg _))) (hf t x)

/-- Repaired binary forward-Euler Sznajd update (using `x_*` in the second coordinate). -/
def sznajdBinaryEulerStep (β Δt x x_star u u_star : ℝ) : ℝ × ℝ :=
  (x + Δt * (sznajdKernel β x x_star * (x_star - x) + u),
    x_star + Δt * (sznajdKernel β x_star x * (x - x_star) + u_star))
theorem sznajdBinaryEulerStep_def (β Δt : ℝ) :
    sznajdBinaryEulerStep β Δt = fun x x_star u u_star ↦
      (x + Δt * (sznajdKernel β x x_star * (x_star - x) + u),
        x_star + Δt * (sznajdKernel β x_star x * (x - x_star) + u_star)) := rfl
@[simp, grind =] lemma sznajdBinaryEulerStep_apply (β Δt x x_star u u_star : ℝ) :
    sznajdBinaryEulerStep β Δt x x_star u u_star =
      (x + Δt * (sznajdKernel β x x_star * (x_star - x) + u),
        x_star + Δt * (sznajdKernel β x_star x * (x - x_star) + u_star)) := rfl

/-- Literal binary Sznajd update from `main.tex`, retaining `x^n` in the second coordinate. -/
def sznajdLiteralLine856Step (β Δt x x_star u u_star : ℝ) : ℝ × ℝ :=
  (x + Δt * (sznajdKernel β x x_star * (x_star - x) + u),
    x + Δt * (sznajdKernel β x_star x * (x - x_star) + u_star))
theorem sznajdLiteralLine856Step_def (β Δt : ℝ) :
    sznajdLiteralLine856Step β Δt = fun x x_star u u_star ↦
      (x + Δt * (sznajdKernel β x x_star * (x_star - x) + u),
        x + Δt * (sznajdKernel β x_star x * (x - x_star) + u_star)) := rfl
@[simp, grind =] lemma sznajdLiteralLine856Step_apply (β Δt x x_star u u_star : ℝ) :
    sznajdLiteralLine856Step β Δt x x_star u u_star =
      (x + Δt * (sznajdKernel β x x_star * (x_star - x) + u),
        x + Δt * (sznajdKernel β x_star x * (x - x_star) + u_star)) := rfl

/-- Kinetic-to-mean-field control projection `\eqref{u_mf0}`. -/
noncomputable def sznajdMeanFieldControl (Ω : Set ℝ) (u_bin f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ x_star in Ω, u_bin x x_star * f t x_star
theorem sznajdMeanFieldControl_def (Ω : Set ℝ) (u_bin f : ℝ → ℝ → ℝ) :
    sznajdMeanFieldControl Ω u_bin f = fun t x ↦ ∫ x_star in Ω, u_bin x x_star * f t x_star := rfl
@[simp, grind =] lemma sznajdMeanFieldControl_apply (Ω : Set ℝ) (u_bin f : ℝ → ℝ → ℝ) (t x : ℝ) :
    sznajdMeanFieldControl Ω u_bin f t x = ∫ x_star in Ω, u_bin x x_star * f t x_star := rfl

private lemma sznajd_coord_mem_Icc {β Δt x x_star : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hx' : x_star ∈ Set.Icc (-1 : ℝ) 1) (hbd : |β * Δt| ≤ 1 / 4) :
    x + Δt * (sznajdKernel β x x_star * (x_star - x)) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hx0 : 0 ≤ 1 + x := by linarith [hx.1]
  have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
  have h1px : |1 + x| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h1mx : |1 - x| ≤ 2 := abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hdx : |x_star - x| ≤ 2 := abs_le.mpr ⟨by linarith [hx'.1, hx.2], by linarith [hx'.2, hx.1]⟩
  have hbd1 : ∀ a b : ℝ, |a| ≤ 2 → |b| ≤ 2 → |β * Δt * a * b| ≤ 1 := fun a b ha hb ↦ by
    rw [abs_mul, abs_mul]
    calc |β * Δt| * |a| * |b| ≤ (1 / 4) * 2 * 2 := by gcongr
      _ = 1 := by norm_num
  have hlo : 0 ≤ 1 + β * Δt * (1 - x) * (x_star - x) := by
    linarith [(abs_le.mp (hbd1 _ _ h1mx hdx)).1]
  have hhi : 0 ≤ 1 - β * Δt * (1 + x) * (x_star - x) := by
    linarith [(abs_le.mp (hbd1 _ _ h1px hdx)).2]
  have h1p : 1 + (x + Δt * (sznajdKernel β x x_star * (x_star - x))) =
      (1 + x) * (1 + β * Δt * (1 - x) * (x_star - x)) := by rw [sznajdKernel_apply]; ring
  have h1m : 1 - (x + Δt * (sznajdKernel β x x_star * (x_star - x))) =
      (1 - x) * (1 - β * Δt * (1 + x) * (x_star - x)) := by rw [sznajdKernel_apply]; ring
  exact ⟨by linarith [mul_nonneg hx0 hlo], by linarith [mul_nonneg hx1 hhi]⟩

/-- Forward invariance of `[-1, 1] × [-1, 1]` under uncontrolled `sznajdBinaryEulerStep` whenever
`|β * Δt| ≤ 1 / 4`. -/
theorem sznajdBinaryEulerStep_mem_Icc_of_abs_mul_le {β Δt x x_star : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) (hx' : x_star ∈ Set.Icc (-1 : ℝ) 1) (hbd : |β * Δt| ≤ 1 / 4) :
    (sznajdBinaryEulerStep β Δt x x_star 0 0).1 ∈ Set.Icc (-1 : ℝ) 1 ∧
      (sznajdBinaryEulerStep β Δt x x_star 0 0).2 ∈ Set.Icc (-1 : ℝ) 1 := by
  simp only [sznajdBinaryEulerStep_apply, add_zero]
  exact ⟨sznajd_coord_mem_Icc hx hx' hbd, sznajd_coord_mem_Icc hx' hx hbd⟩

/-- Test 1 specialization: forward invariance of `[-1, 1] × [-1, 1]` for `β = -1` and
`0 ≤ Δt ≤ 1 / 4` (including `Δt = ε = 1 / 100`). -/
theorem sznajdBinaryEulerStep_mem_Icc_neg_one {Δt x x_star : ℝ}
    (hΔt₀ : 0 ≤ Δt) (hΔt₁ : Δt ≤ 1 / 4) (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    (hx' : x_star ∈ Set.Icc (-1 : ℝ) 1) :
    (sznajdBinaryEulerStep (-1) Δt x x_star 0 0).1 ∈ Set.Icc (-1 : ℝ) 1 ∧
      (sznajdBinaryEulerStep (-1) Δt x x_star 0 0).2 ∈ Set.Icc (-1 : ℝ) 1 :=
  sznajdBinaryEulerStep_mem_Icc_of_abs_mul_le hx hx'
    (by rw [neg_one_mul, abs_neg, abs_of_nonneg hΔt₀]; exact hΔt₁)

/-- **Errata counterexample (`sznajdLiteralLine856Step`)**: at `(1, -1) ∈ [-1, 1] × [-1, 1]`,
`β = -1`, `Δt = 1 / 100`, `u = u_* = 0`, repaired `sznajdBinaryEulerStep` fixes `(1, -1)` whereas
the literal formula jumps `x_*` to `1`. -/
theorem sznajd_line856_counterexample :
    (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧ (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 ∧
      sznajdBinaryEulerStep (-1) (1 / 100) 1 (-1) 0 0 = (1, -1) ∧
      sznajdLiteralLine856Step (-1) (1 / 100) 1 (-1) 0 0 = (1, 1) ∧
      sznajdLiteralLine856Step (-1) (1 / 100) 1 (-1) 0 0 ≠ (1, -1) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_, ?_⟩ <;>
    simp [sznajdBinaryEulerStep_apply, sznajdLiteralLine856Step_apply]; norm_num

end Test1Sznajd

/-! ### Section 6.2: Test 2 — Cucker–Smale Consensus Model -/

section Test2CuckerSmale

/-- Cucker–Smale alignment kernel `P(x, x_*) = (1 + ‖x - x_*‖^2)⁻¹`. -/
noncomputable def csKernel {d : ℕ} (x x_star : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ‖x - x_star‖ ^ 2)⁻¹
theorem csKernel_def (d : ℕ) :
    (csKernel (d := d)) = fun x x_star ↦ (1 + ‖x - x_star‖ ^ 2)⁻¹ := rfl
@[simp, grind =] lemma csKernel_apply {d : ℕ} (x x_star : EuclideanSpace ℝ (Fin d)) :
    csKernel x x_star = (1 + ‖x - x_star‖ ^ 2)⁻¹ := rfl

theorem csKernel_eq_cuckerSmaleKernel {d : ℕ} (x x_star : EuclideanSpace ℝ (Fin d)) :
    csKernel x x_star = cuckerSmaleKernel x.ofLp x_star.ofLp := by
  have hc : cuckerSmaleKernel x.ofLp x_star.ofLp =
      (1 + ∑ i : Fin d, (x.ofLp i - x_star.ofLp i) ^ 2)⁻¹ := rfl
  rw [csKernel_apply, hc]; congr 2; rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

theorem csKernel_pos {d : ℕ} (x x_star : EuclideanSpace ℝ (Fin d)) : 0 < csKernel x x_star := by
  rw [csKernel_apply]; positivity
theorem csKernel_le_one {d : ℕ} (x x_star : EuclideanSpace ℝ (Fin d)) :
    csKernel x x_star ≤ 1 := by
  rw [csKernel_apply]; exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
theorem csKernel_symm {d : ℕ} (x x_star : EuclideanSpace ℝ (Fin d)) :
    csKernel x x_star = csKernel x_star x := by simp only [csKernel_apply, norm_sub_rev]

/-- Exact Euclidean consensus identity:
`‖v - (v+v_*)/2‖^2 + ‖v_* - (v+v_*)/2‖^2 = (v, v_*) ⬝ᵥ ((1 - M) *ᵥ (v, v_*)) = (1/2) ‖v - v_*‖^2`.
-/
theorem norm_sq_consensus_add_eq {d : ℕ} (v v_star : EuclideanSpace ℝ (Fin d)) :
    ‖v - (1 / 2 : ℝ) • (v + v_star)‖ ^ 2 + ‖v_star - (1 / 2 : ℝ) • (v + v_star)‖ ^ 2 =
        pairVec v.ofLp v_star.ofLp ⬝ᵥ ((1 - pairAvgProjMat d) *ᵥ pairVec v.ofLp v_star.ofLp) ∧
      pairVec v.ofLp v_star.ofLp ⬝ᵥ ((1 - pairAvgProjMat d) *ᵥ pairVec v.ofLp v_star.ofLp) =
        (1 / 2 : ℝ) * ‖v - v_star‖ ^ 2 := by
  have h1 : ‖v - (1 / 2 : ℝ) • (v + v_star)‖ ^ 2 = (1 / 4 : ℝ) * ‖v - v_star‖ ^ 2 := by
    rw [show v - (1 / 2 : ℝ) • (v + v_star) = (1 / 2 : ℝ) • (v - v_star) by module,
      norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow]; ring
  have h2 : ‖v_star - (1 / 2 : ℝ) • (v + v_star)‖ ^ 2 = (1 / 4 : ℝ) * ‖v - v_star‖ ^ 2 := by
    rw [show v_star - (1 / 2 : ℝ) • (v + v_star) = (-(1 / 2 : ℝ)) • (v - v_star) by module,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num), mul_pow]; ring
  have h3 : pairVec v.ofLp v_star.ofLp ⬝ᵥ ((1 - pairAvgProjMat d) *ᵥ pairVec v.ofLp v_star.ofLp) =
      (1 / 2 : ℝ) * ‖v - v_star‖ ^ 2 := by
    rw [dotProduct_one_sub_pairAvgProjMat, EuclideanSpace.norm_sq_eq]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [pairVec_zero, pairVec_one, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  exact ⟨by linarith, h3⟩

/-- Repaired cost matrix correspondence between `\eqref{cscost}` and `\eqref{cost_operators}`:
`Q = (1 / 2) • (1 - M)` and `R = (γ / 2) • 1`. -/
theorem csStageCost_eq_infHorizonQuadStageCost {d : ℕ} (γ : ℝ)
    (v v_star u u_star : EuclideanSpace ℝ (Fin d)) :
    (1 / 2 : ℝ) * (‖v - (1 / 2 : ℝ) • (v + v_star)‖ ^ 2 +
        ‖v_star - (1 / 2 : ℝ) • (v + v_star)‖ ^ 2 + γ * (‖u‖ ^ 2 + ‖u_star‖ ^ 2)) =
      infHorizonQuadStageCost ((1 / 2 : ℝ) • (1 - pairAvgProjMat d)) ((γ / 2 : ℝ) • 1)
        (pairVec v.ofLp v_star.ofLp) (pairVec u.ofLp u_star.ofLp) := by
  have hu : (pairVec u.ofLp u_star.ofLp) ⬝ᵥ (((γ / 2 : ℝ) • 1) *ᵥ pairVec u.ofLp u_star.ofLp) =
      (γ / 2) * (‖u‖ ^ 2 + ‖u_star‖ ^ 2) := by
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Fintype.sum_prod_type,
      Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, pairVec_zero, pairVec_one,
      EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [infHorizonQuadStageCost_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    ← (norm_sq_consensus_add_eq v v_star).1, hu]; ring

/-- **Errata counterexample (`\eqref{cost_operators}`)**: at `d = 15`, `γ = 1 / 100`, literal
`Q = 1 + Mᵀ * M - 2 • M` with `R = (γ / 2) • 1` differs from `\eqref{cscost}` by
`(1 / 4) * ‖v - v_*‖ ^ 2 > 0`. -/
theorem consensus_cost_operators_counterexample :
    let d := 15; let γ : ℝ := 1 / 100
    let Q_lit := (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) +
      (pairAvgProjMat d)ᵀ * pairAvgProjMat d - (2 : ℝ) • pairAvgProjMat d
    let R_lit : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ := (γ / 2) • 1
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ ↦ 1)
    let v_star : EuclideanSpace ℝ (Fin d) := 0
    let u : EuclideanSpace ℝ (Fin d) := 0; let u_star : EuclideanSpace ℝ (Fin d) := 0
    v ≠ v_star ∧
      infHorizonQuadStageCost Q_lit R_lit (pairVec v.ofLp v_star.ofLp)
          (pairVec u.ofLp u_star.ofLp) -
        (1 / 2 : ℝ) * (‖v - (1 / 2 : ℝ) • (v + v_star)‖ ^ 2 +
          ‖v_star - (1 / 2 : ℝ) • (v + v_star)‖ ^ 2 + γ * (‖u‖ ^ 2 + ‖u_star‖ ^ 2)) =
        (1 / 4 : ℝ) * ‖v - v_star‖ ^ 2 ∧ 0 < (1 / 4 : ℝ) * ‖v - v_star‖ ^ 2 := by
  intro d γ Q_lit R_lit v v_star u u_star
  have hne : v ≠ v_star := fun h ↦ by
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z 0) h; simp [v, v_star] at h0
  refine ⟨hne, ?_,
      mul_pos (by norm_num) (sq_pos_iff.mpr (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))⟩
  rw [csStageCost_eq_infHorizonQuadStageCost]
  simp only [Q_lit, R_lit, consensusQMat_eq_one_sub, infHorizonQuadStageCost_apply,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, (norm_sq_consensus_add_eq v v_star).2]
  ring

/-- **Test 2 Cucker–Smale (`d = 15`, `γ = 1 / 100`, `Δt = 1 / 10`) consensus DARE witness**:
under the true consensus cost `\eqref{cost_operators}` (`Q = diag(0, (1/2)(1 - M))`,
`R = (γ / 2) • 1`), no `PosDef` or Schur-stabilizing solution exists, while
`consensusBinaryRiccatiSol` solves the algebraic DARE `riccatiStep` and drives `v_k - v_*k → 0`
optimally. -/
theorem witness_cs_test2_consensus_dare :
    let d := 15; let γ : ℝ := 1 / 100; let Δt : ℝ := 1 / 10
    let P := fun a b : Fin d → ℝ ↦ csKernel (WithLp.toLp 2 a) (WithLp.toLp 2 b)
    let x : Fin d → ℝ := fun i ↦ if i = 0 then 1 else 0
    let x_star : Fin d → ℝ := 0
    let v₀ : Fin d → ℝ := fun i ↦ if i = 0 then 1 else 0
    let v_star₀ : Fin d → ℝ := fun i ↦ if i = 0 then -1 else 0
    let A := binaryFullStateMat P Δt x x_star
    let B := binaryFullControlMat (d := d) Δt
    let Q := Matrix.fromBlocks (0 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) 0 0
      ((1 / 2 : ℝ) • (1 - pairAvgProjMat d))
    let R := ((γ / 2 : ℝ) • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ))
    let P_sol := consensusBinaryRiccatiSol (P x x_star) Δt γ d
    let s₀ := Sum.elim (pairVec x x_star) (pairVec v₀ v_star₀)
    P_sol.PosSemidef ∧ ¬ P_sol.PosDef ∧ ¬ Matrix.IsStabilizingDARE A B Q R P_sol ∧
      Matrix.riccatiStep A B Q R P_sol = P_sol ∧
      Tendsto (fun k : ℕ ↦ fun i : Fin d ↦
        alg1Rollout (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol) s₀ k (Sum.inr (0, i)) -
        alg1Rollout (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol) s₀ k (Sum.inr (1, i)))
        atTop (𝓝 0) ∧
      0 < infHorizonQuadCost (fun z ↦ A *ᵥ z) (fun _ ↦ B) Q R s₀
        (fun k ↦ sdreFeedback (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol)
          (alg1Rollout (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol) s₀ k)) := by
  intro d γ Δt P x x_star v₀ v_star₀ A B Q R P_sol s₀
  have hP : P x x_star = P x_star x := csKernel_symm _ _
  have hR : R.PosDef := Matrix.PosDef.one.smul (by norm_num [γ])
  obtain ⟨hpsd, hdare, hval0, -, -, hdiff_lim, -, hcost, -⟩ :=
    binaryFull_consensus_optimal hP (by norm_num : Δt ≠ 0) (by norm_num : 0 < γ) v₀ v_star₀
  have hroll : controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀
      (fun k ↦ sdreFeedback (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol)
        (alg1Rollout (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol) s₀ k)) =
      alg1Rollout (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol) s₀ := by
    funext j; induction j with
    | zero => rfl
    | succ j ih =>
      rw [controlAffineRollout_succ, ih, alg1Rollout_succ, alg1Step_def]
  have hpos : 0 < lqrValueAnsatz P_sol s₀ := by
    rw [hval0]
    have hpi : 0 < consensusRiccatiScalar (P x x_star) Δt γ :=
      consensusRiccatiScalar_pos (by norm_num) (by norm_num)
    have hsum_pos : 0 < ∑ i : Fin d, (v₀ i - v_star₀ i) ^ 2 := by
      refine Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨0, Finset.mem_univ 0, ?_⟩
      simp [v₀, v_star₀]
    positivity
  refine ⟨hpsd,
    binaryFull_not_posDef_of_riccatiStep (by decide : 0 < d) P (by norm_num) _ _ _ hR hpsd hdare,
    binaryFull_not_isStabilizingDARE (by decide : 0 < d) P Δt _ _ _ hR P_sol,
    hdare, hdiff_lim.congr fun k ↦ ?_, hpos.trans_eq hcost.symm⟩
  change (fun i : Fin d ↦
      controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀
        (fun k ↦ sdreFeedback (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol)
          (alg1Rollout (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol) s₀ k)) k (Sum.inr (0, i)) -
      controlAffineRollout (fun z ↦ A *ᵥ z) (fun _ ↦ B) s₀
        (fun k ↦ sdreFeedback (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol)
          (alg1Rollout (fun _ ↦ A) (fun _ ↦ B) R (fun _ ↦ P_sol) s₀ k)) k (Sum.inr (1, i))) = _
  rw [hroll]

end Test2CuckerSmale

/-! ### Section 6.3: Test 3 — Quasi-Morse Potential Model -/

section Test3QuasiMorse

/-- Radial potential `V(r) = -exp(-r^p / p)` from `\eqref{potential}`. -/
noncomputable def morseRadial (p r : ℝ) : ℝ := -Real.exp (-r ^ p / p)
theorem morseRadial_def (p : ℝ) : morseRadial p = fun r ↦ -Real.exp (-r ^ p / p) := rfl
@[simp, grind =] lemma morseRadial_apply (p r : ℝ) :
    morseRadial p r = -Real.exp (-r ^ p / p) := rfl

/-- Pairwise quasi-Morse potential `W(x) = V(‖x‖) - C V(‖x‖ / l)` (`\eqref{potential}`). -/
noncomputable def morsePotential {d : ℕ} (C p l : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  morseRadial p ‖x‖ - C * morseRadial p (‖x‖ / l)
theorem morsePotential_def (d : ℕ) (C p l : ℝ) : (morsePotential (d := d) C p l) =
    fun x ↦ morseRadial p ‖x‖ - C * morseRadial p (‖x‖ / l) := rfl
@[simp, grind =] lemma morsePotential_apply {d : ℕ} (C p l : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    morsePotential C p l x = morseRadial p ‖x‖ - C * morseRadial p (‖x‖ / l) := rfl

/-- Quasi-Morse position-coupling kernel `P_x(x, x_*)`. -/
noncomputable def quasiMorsePosKernel {d : ℕ} (C p l : ℝ)
    (x x_star : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x - x_star‖ ^ (p - 2) *
    ((C / l ^ p) * Real.exp (-‖x - x_star‖ ^ p / (p * l ^ p)) - Real.exp (-‖x - x_star‖ ^ p / p))
theorem quasiMorsePosKernel_def (d : ℕ) (C p l : ℝ) :
    (quasiMorsePosKernel (d := d) C p l) = fun x x_star ↦ ‖x - x_star‖ ^ (p - 2) *
      ((C / l ^ p) * Real.exp (-‖x - x_star‖ ^ p / (p * l ^ p)) -
        Real.exp (-‖x - x_star‖ ^ p / p)) := rfl
@[simp, grind =] lemma quasiMorsePosKernel_apply {d : ℕ} (C p l : ℝ)
    (x x_star : EuclideanSpace ℝ (Fin d)) :
    quasiMorsePosKernel C p l x x_star = ‖x - x_star‖ ^ (p - 2) *
      ((C / l ^ p) * Real.exp (-‖x - x_star‖ ^ p / (p * l ^ p)) -
        Real.exp (-‖x - x_star‖ ^ p / p)) := rfl
theorem quasiMorsePosKernel_symm {d : ℕ} (C p l : ℝ) (x x_star : EuclideanSpace ℝ (Fin d)) :
    quasiMorsePosKernel C p l x x_star = quasiMorsePosKernel C p l x_star x := by
  simp only [quasiMorsePosKernel_apply, norm_sub_rev]

/-- Self-propulsion friction factor `P_v(v) = α - β ‖v‖^2`. -/
noncomputable def quasiMorseSelfPropulsion {d : ℕ} (α β : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ := α - β * ‖v‖ ^ 2
theorem quasiMorseSelfPropulsion_def (d : ℕ) (α β : ℝ) :
    (quasiMorseSelfPropulsion (d := d) α β) = fun v ↦ α - β * ‖v‖ ^ 2 := rfl
@[simp, grind =] lemma quasiMorseSelfPropulsion_apply {d : ℕ} (α β : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : quasiMorseSelfPropulsion α β v = α - β * ‖v‖ ^ 2 := rfl

/-- Semilinear generator matrix `A = [[0, I], [A_x, A_v]]` for the quasi-Morse model. -/
noncomputable def quasiMorseGenMat {d : ℕ} (C p l α β : ℝ)
    (x x_star v v_star : EuclideanSpace ℝ (Fin d)) :
    Matrix ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) ℝ :=
  Matrix.fromBlocks 0 1
    (binaryInteractionBlock (fun a b ↦ quasiMorsePosKernel C p l
      (WithLp.toLp 2 a) (WithLp.toLp 2 b)) x.ofLp x_star.ofLp)
    (Matrix.diagonal fun (a, _) ↦
      if a = 0 then quasiMorseSelfPropulsion α β v else quasiMorseSelfPropulsion α β v_star)
theorem quasiMorseGenMat_def {d : ℕ} (C p l α β : ℝ)
    (x x_star v v_star : EuclideanSpace ℝ (Fin d)) :
    quasiMorseGenMat C p l α β x x_star v v_star = Matrix.fromBlocks 0 1
      (binaryInteractionBlock (fun a b ↦ quasiMorsePosKernel C p l
        (WithLp.toLp 2 a) (WithLp.toLp 2 b)) x.ofLp x_star.ofLp)
      (Matrix.diagonal fun (a, _) ↦
        if a = 0 then quasiMorseSelfPropulsion α β v else quasiMorseSelfPropulsion α β v_star) :=
  rfl

/-- Exact vector evaluation of `quasiMorseGenMat` on `(x, x_*, v, v_*)`. -/
theorem quasiMorseGenMat_mulVec_eq {d : ℕ} (C p l α β : ℝ)
    (x x_star v v_star : EuclideanSpace ℝ (Fin d)) :
    quasiMorseGenMat C p l α β x x_star v v_star *ᵥ
        Sum.elim (pairVec x.ofLp x_star.ofLp) (pairVec v.ofLp v_star.ofLp) =
      Sum.elim (pairVec v.ofLp v_star.ofLp)
        (pairVec
          (fun i ↦ quasiMorseSelfPropulsion α β v * v i +
            quasiMorsePosKernel C p l x x_star * (x_star i - x i))
          (fun i ↦ quasiMorseSelfPropulsion α β v_star * v_star i +
            quasiMorsePosKernel C p l x_star x * (x i - x_star i))) := by
  rw [quasiMorseGenMat_def, Matrix.fromBlocks_mulVec]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, Matrix.one_mulVec,
    zero_add, binaryInteractionBlock_mulVec_pairVec, WithLp.toLp_ofLp]
  ext (⟨a, i⟩ | ⟨a, i⟩) <;> fin_cases a <;> simp [Matrix.mulVec_diagonal]
  all_goals ring

private lemma hasFDerivAt_negExp_rpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p k : ℝ} {x x_star : E} (hne : x ≠ x_star) :
    HasFDerivAt (fun y : E ↦ -Real.exp (-k * ‖y - x_star‖ ^ p))
      ((k * p * ‖x - x_star‖ ^ (p - 2) * Real.exp (-k * ‖x - x_star‖ ^ p)) •
        innerSL ℝ (x - x_star)) x := by
  have hxne : ‖x - x_star‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have hnorm_sq : HasFDerivAt (fun y : E ↦ ‖y - x_star‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ (x - x_star)) x := by
    simpa [two_smul] using ((hasFDerivAt_id x).sub_const x_star).norm_sq
  have hrpow_sq : HasFDerivAt (fun y : E ↦ (‖y - x_star‖ ^ 2) ^ (p / 2))
      ((p * ‖x - x_star‖ ^ (p - 2)) • innerSL ℝ (x - x_star)) x := by
    have hcomp := (Real.hasDerivAt_rpow_const (p := p / 2) (Or.inl hxne)).comp_hasFDerivAt x
      hnorm_sq
    have hr_pow : (‖x - x_star‖ ^ 2) ^ (p / 2 - 1) = ‖x - x_star‖ ^ (p - 2) := by
      rw [← Real.rpow_two ‖x - x_star‖, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
    rw [hr_pow, smul_smul] at hcomp
    exact hcomp.congr_fderiv (by ext w; simp only [smul_apply, smul_eq_mul]; ring)
  have hrpow_eq : (fun y : E ↦ (‖y - x_star‖ ^ 2) ^ (p / 2)) = fun y : E ↦ ‖y - x_star‖ ^ p := by
    funext y; rw [← Real.rpow_two ‖y - x_star‖, ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring
  rw [hrpow_eq] at hrpow_sq
  convert ((hrpow_sq.const_mul (-k)).exp).neg using 1
  ext w; simp only [neg_apply, smul_apply, smul_eq_mul]; ring

/-- **Exact Fréchet derivative of the quasi-Morse potential**: for `0 < p`, `0 < l`, any `C : ℝ`,
and `x ≠ x_star`, `HasFDerivAt (fun y ↦ W (y - x_star)) (-(P_x(x, x_*) • ⟪x - x_star, ·⟫)) x`.
-/
theorem hasFDerivAt_morsePotential_sub {d : ℕ} (C : ℝ) {p l : ℝ} (hp : 0 < p) (hl : 0 < l)
    {x x_star : EuclideanSpace ℝ (Fin d)} (hne : x ≠ x_star) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ morsePotential C p l (y - x_star))
      (-(quasiMorsePosKernel C p l x x_star) • innerSL ℝ (x - x_star)) x := by
  have hpne : p ≠ 0 := hp.ne'
  have hlne : l ^ p ≠ 0 := (Real.rpow_pos_of_pos hl p).ne'
  have h1 := hasFDerivAt_negExp_rpow (E := EuclideanSpace ℝ (Fin d)) (p := p) (k := p⁻¹) hne
  have h2 := (hasFDerivAt_negExp_rpow (E := EuclideanSpace ℝ (Fin d)) (p := p)
    (k := (p * l ^ p)⁻¹) hne).const_mul C
  rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦ -Real.exp (-p⁻¹ * ‖y - x_star‖ ^ p)) =
      fun y ↦ morseRadial p ‖y - x_star‖ from
    funext fun y ↦ by rw [morseRadial_apply]; congr 2; ring] at h1
  rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦
        C * -Real.exp (-(p * l ^ p)⁻¹ * ‖y - x_star‖ ^ p)) =
      fun y ↦ C * morseRadial p (‖y - x_star‖ / l) from
    funext fun y ↦ by
      rw [morseRadial_apply, Real.div_rpow (norm_nonneg _) hl.le]; congr 3; field_simp] at h2
  refine (h1.sub h2).congr_fderiv ?_
  ext w; simp only [quasiMorsePosKernel_apply, sub_apply, smul_apply, smul_eq_mul]
  rw [show -p⁻¹ * ‖x - x_star‖ ^ p = -‖x - x_star‖ ^ p / p by ring,
    show -(p * l ^ p)⁻¹ * ‖x - x_star‖ ^ p = -‖x - x_star‖ ^ p / (p * l ^ p) by ring]
  field_simp; ring

/-- **Unconditional 2-step controllability of the discretized quasi-Morse system** for all
`d, C, p, l, α, β`, states `x, x_star, v, v_star`, and `Δt ≠ 0`. -/
theorem isControllable_quasiMorseDisc {d : ℕ} (C p l α β : ℝ)
    (x x_star v v_star : EuclideanSpace ℝ (Fin d)) {Δt : ℝ} (hΔt : Δt ≠ 0) :
    Matrix.IsControllable (1 + Δt • quasiMorseGenMat C p l α β x x_star v v_star)
      (binaryFullControlMat Δt) := by
  classical
  let Av : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ := 1 + Δt • Matrix.diagonal fun (a, _) ↦
    if a = 0 then quasiMorseSelfPropulsion α β v else quasiMorseSelfPropulsion α β v_star
  let A := 1 + Δt • quasiMorseGenMat C p l α β x x_star v v_star
  let B := binaryFullControlMat (d := d) Δt
  have hA : A = Matrix.fromBlocks 1 (Δt • 1)
      (Δt • binaryInteractionBlock (fun a b ↦ quasiMorsePosKernel C p l
        (WithLp.toLp 2 a) (WithLp.toLp 2 b)) x.ofLp x_star.ofLp) Av := by
    rw [show A = 1 + Δt • quasiMorseGenMat C p l α β x x_star v v_star from rfl,
      quasiMorseGenMat_def, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_add]; simp [Av]
  have hAB : A * B = Matrix.fromRows ((Δt * Δt) • (1 : Matrix (Fin 2 × Fin d) _ ℝ))
      (Δt • Av) := by
    rw [hA, show B = binaryFullControlMat Δt from rfl, binaryFullControlMat_eq_fromRows,
      Matrix.fromBlocks_mul_fromRows]; simp [smul_smul]
  have hB : ∀ w : Fin 2 × Fin d → ℝ,
      B *ᵥ (Δt⁻¹ • w) = Sum.elim (0 : Fin 2 × Fin d → ℝ) w := fun w ↦ by
    rw [show B = binaryFullControlMat Δt from rfl, binaryFullControlMat_eq_fromRows,
      Matrix.fromRows_mulVec, Matrix.zero_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      smul_smul, mul_inv_cancel₀ hΔt, one_smul]
  have hreach2 : Matrix.reachableSubmoduleUpTo A B 2 = ⊤ := by
    rw [Submodule.eq_top_iff']; intro y
    have hy : y = Sum.elim (y ∘ Sum.inl) (0 : Fin 2 × Fin d → ℝ) +
        Sum.elim (0 : Fin 2 × Fin d → ℝ) (y ∘ Sum.inr) := by ext (i | i) <;> simp
    let u : Fin 2 × Fin d → ℝ := (Δt * Δt)⁻¹ • (y ∘ Sum.inl); let w := Av *ᵥ u
    have hsub : (A ^ 1 * B) *ᵥ u - (A ^ 0 * B) *ᵥ w = Sum.elim (y ∘ Sum.inl) 0 := by
      rw [pow_one, pow_zero, Matrix.one_mul, hAB, Matrix.fromRows_mulVec,
        show B = binaryFullControlMat Δt from rfl, binaryFullControlMat_eq_fromRows,
        Matrix.fromRows_mulVec, Matrix.zero_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ (mul_ne_zero hΔt hΔt), one_smul,
        Matrix.smul_mulVec]; ext (i | i) <;> simp [w]
    refine hy ▸ Submodule.add_mem _ (hsub ▸ Submodule.sub_mem _
      (Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (A := A) (B := B) (by decide : 1 < 2) u)
      (Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (A := A) (B := B)
        (by decide : 0 < 2) w)) ?_
    simpa [pow_zero, Matrix.one_mul, hB] using
      Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (A := A) (B := B) (by decide : 0 < 2)
        (Δt⁻¹ • (y ∘ Sum.inr))
  rw [Matrix.isControllable_iff, ← top_le_iff, ← hreach2]
  exact Matrix.reachableSubmoduleUpTo_le_reachableSubmodule A B 2

/-- **Test 3 non-vacuity witness** at the exact paper parameters (`d = 3`, `C = 3 / 5`,
`p = 3 / 2`, `l = 1 / 2`, `α = 2`, `β = 3 / 2`, `Δt = 1 / 50`). -/
theorem witness_quasiMorse_test3 :
    let d := 3; let C : ℝ := 3 / 5; let p : ℝ := 3 / 2; let l : ℝ := 1 / 2
    let α : ℝ := 2; let β : ℝ := 3 / 2; let Δt : ℝ := 1 / 50
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ![1, 0, 0]
    let x_star : EuclideanSpace ℝ (Fin d) := 0
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ![1, 0, 0]
    let v_star : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ![2, 0, 0]
    x ≠ x_star ∧ quasiMorsePosKernel C p l x x_star < 0 ∧
      quasiMorseSelfPropulsion α β v = 1 / 2 ∧ quasiMorseSelfPropulsion α β v_star = -4 ∧
      HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ morsePotential C p l (y - x_star))
        (-(quasiMorsePosKernel C p l x x_star) • innerSL ℝ (x - x_star)) x ∧
      Matrix.IsControllable (1 + Δt • quasiMorseGenMat C p l α β x x_star v v_star)
        (binaryFullControlMat Δt) ∧
      ∃! P_mat : Matrix ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d))
          ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) ℝ,
        Matrix.IsStabilizingDARE (1 + Δt • quasiMorseGenMat C p l α β x x_star v v_star)
          (binaryFullControlMat Δt) 1 ((1 / 200 : ℝ) • 1) P_mat := by
  intro d C p l α β Δt x x_star v v_star
  have hne : x ≠ x_star := fun h ↦ by
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z 0) h; simp [x, x_star] at h0
  have hnx : ‖x - x_star‖ = 1 := by
    rw [sub_zero, EuclideanSpace.norm_eq]; dsimp only [d]; simp [x, Fin.sum_univ_three]
  have hnv : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; dsimp only [d]; simp [v, Fin.sum_univ_three]
  have hnv' : ‖v_star‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq]; dsimp only [d]; simp [v_star, Fin.sum_univ_three]; norm_num
  have hlt : quasiMorsePosKernel C p l x x_star < 0 := by
    set u : ℝ := (1 / 2 : ℝ) ^ (3 / 2 : ℝ)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos (by norm_num) _
    have husq : u ^ 2 = 1 / 8 := by
      dsimp only [u]
      rw [← Real.rpow_two ((1 / 2 : ℝ) ^ (3 / 2 : ℝ)), ← Real.rpow_mul (by norm_num)]; norm_num
    have hcu : C / u < 9 / 5 := by rw [div_lt_iff₀ hu_pos]; nlinarith
    have h1pu : 5 / 3 < 1 / (p * u) := by
      rw [lt_div_iff₀ (by positivity)]; norm_num [p]; nlinarith
    have hp_eq : 1 / p = 2 / 3 := by norm_num [p]
    have hexp : (9 / 5 : ℝ) < Real.exp (1 / (p * u) - 1 / p) := by
      have h2 := Real.add_one_lt_exp (by linarith : (1 : ℝ) / (p * u) - 1 / p ≠ 0); linarith
    have hdiv : Real.exp (-1 / p) = Real.exp (1 / (p * u) - 1 / p) * Real.exp (-1 / (p * u)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_pos : 0 < Real.exp (-1 / (p * u)) := Real.exp_pos _
    rw [quasiMorsePosKernel_apply, hnx, Real.one_rpow, Real.one_rpow, one_mul]
    simpa [u, C, p, l, neg_div] using (by nlinarith : (C / u) * Real.exp (-1 / (p * u)) -
      Real.exp (-1 / p) < 0)
  have hctrl := isControllable_quasiMorseDisc C p l α β x x_star v v_star (by norm_num : Δt ≠ 0)
  have hR : ((1 / 200 : ℝ) • (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  let I4 : Matrix ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d))
      ((Fin 2 × Fin d) ⊕ (Fin 2 × Fin d)) ℝ := 1
  have hobs : Matrix.IsObservable (1 + Δt • quasiMorseGenMat C p l α β x x_star v v_star) I4 := by
    simpa only [one_smul] using isObservable_smul_one
      (1 + Δt • quasiMorseGenMat C p l α β x x_star v v_star) one_ne_zero
  obtain ⟨hex, -⟩ :=
    existsUnique_posDef_isStabilizingDARE_of_isControllable (C := I4) hR hctrl hobs
  refine ⟨hne, hlt, by rw [quasiMorseSelfPropulsion_apply, hnv]; norm_num [α, β],
    by rw [quasiMorseSelfPropulsion_apply, hnv']; norm_num [α, β],
    hasFDerivAt_morsePotential_sub C (by norm_num) (by norm_num) hne, hctrl, ?_⟩
  simpa only [I4, Matrix.transpose_one, Matrix.mul_one] using hex

/-- **Test 3 quasi-Morse consensus DARE witness** (`d = 3`, paper parameters `C = 3 / 5`,
`p = 3 / 2`, `l = 1 / 2`, `α = 2`, `β = 3 / 2`, `Δt = 1 / 50`, `γ = 1 / 100`): with the true
consensus cost operators `Q = fromBlocks 0 0 0 ((1 / 2) • (1 - M))` and `R = (1 / 200) • 1` from
line 1103, the Loewner limit `Matrix.loewnerLim (Matrix.riccatiIter ...)` yields a nonzero
positive-semidefinite fixed point of `Matrix.riccatiStep` which is neither `PosDef` nor
`IsStabilizingDARE`. -/
theorem witness_quasiMorse_test3_consensus :
    let d := 3; let C : ℝ := 3 / 5; let p : ℝ := 3 / 2; let l : ℝ := 1 / 2
    let α : ℝ := 2; let β : ℝ := 3 / 2; let Δt : ℝ := 1 / 50
    let x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ![1, 0, 0]
    let x_star : EuclideanSpace ℝ (Fin d) := 0
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ![1, 0, 0]
    let v_star : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ![2, 0, 0]
    let A := 1 + Δt • quasiMorseGenMat C p l α β x x_star v v_star
    let B := binaryFullControlMat (d := d) Δt
    let Q := Matrix.fromBlocks (0 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) 0 0
      ((1 / 2 : ℝ) • (1 - pairAvgProjMat d))
    let R : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ := (1 / 200 : ℝ) • 1
    let Pstar := Matrix.loewnerLim (Matrix.riccatiIter A B Q R 0)
    Pstar.PosSemidef ∧ Pstar ≠ 0 ∧
      Matrix.riccatiStep A B Q R Pstar = Pstar ∧
      ¬ Pstar.PosDef ∧ ¬ Matrix.IsStabilizingDARE A B Q R Pstar := by
  intro d C p l α β Δt x x_star v v_star A B Q R Pstar
  have hQ : Q.PosSemidef :=
    posSemidef_fromBlocks_zero_left ((posSemidef_consensusQMat d).smul (by norm_num))
  have hR : R.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hctrl := isControllable_quasiMorseDisc C p l α β x x_star v v_star (by norm_num : Δt ≠ 0)
  have hloewner := exists_loewnerLim_riccatiStep_of_isControllable hQ hR hctrl
  have hpsd : Pstar.PosSemidef := hloewner.1
  have hdare : Matrix.riccatiStep A B Q R Pstar = Pstar := hloewner.2
  have hA : A = Matrix.fromBlocks (1 : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℝ) (Δt • 1)
      (Δt • binaryInteractionBlock (fun a b ↦ quasiMorsePosKernel C p l
        (WithLp.toLp 2 a) (WithLp.toLp 2 b)) x.ofLp x_star.ofLp)
      (1 + Δt • Matrix.diagonal fun (a, _) ↦
        if a = 0 then quasiMorseSelfPropulsion α β v else quasiMorseSelfPropulsion α β v_star) := by
    rw [show A = 1 + Δt • quasiMorseGenMat C p l α β x x_star v v_star from rfl,
      quasiMorseGenMat_def, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
      Matrix.fromBlocks_add]
    simp
  have he0 : pairVec (fun _ : Fin d ↦ (1 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by
    have h0 := congrFun h (0, 0); simp at h0
  have hA21 : (Δt • binaryInteractionBlock (fun a b ↦ quasiMorsePosKernel C p l
      (WithLp.toLp 2 a) (WithLp.toLp 2 b)) x.ofLp x_star.ofLp) *ᵥ
      pairVec (fun _ : Fin d ↦ (1 : ℝ)) (fun _ : Fin d ↦ (1 : ℝ)) = 0 := by
    rw [Matrix.smul_mulVec, binaryInteractionBlock_mulVec_pairVec]
    ext ⟨a, i⟩; fin_cases a <;> simp
  have hnotpd : ¬ Pstar.PosDef := by
    have hdare' := hdare
    rw [hA, show B = Matrix.fromRows 0 (Δt • 1) from binaryFullControlMat_eq_fromRows Δt] at hdare'
    exact fromBlocks_not_posDef_of_riccatiStep (by norm_num : Δt ≠ 0) _ _ _ hR hpsd hdare' he0 hA21
  have hnotstab : ¬ Matrix.IsStabilizingDARE A B Q R Pstar := by
    rw [hA]
    exact fromBlocks_not_isStabilizingDARE (Δt • 1) _ _ B _ hR he0 hA21 Pstar
  have hne : Pstar ≠ 0 := fun h0 ↦ by
    have hstep : Matrix.riccatiStep A B Q R 0 = 0 := by
      have hdare' := hdare
      rwa [h0] at hdare'
    have h00 := congrFun (congrFun hstep (Sum.inr (0, 0))) (Sum.inr (0, 0))
    simp only [Matrix.riccatiStep_def, Matrix.mul_zero, Matrix.zero_mul, add_zero, sub_zero, Q,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply_eq,
      pairAvgProjMat_apply, ↓reduceIte, smul_eq_mul, Matrix.zero_apply] at h00
    norm_num at h00
  exact ⟨hpsd, hne, hdare, hnotpd, hnotstab⟩

end Test3QuasiMorse

end Papers.arxiv_2404_02825
