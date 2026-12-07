module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonis Papapantoleon, Jasper Rou, "A
   time-stepping deep gradient flow method for option pricing in (rough) diffusion models",
   arXiv:2403.00746 (v2), https://arxiv.org/abs/2403.00746. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.DissipativeExponential
public import TauCeti.Probability.Finance.BlackScholes.Basic
public import TauCeti.Probability.Finance.BlackScholes.Extension

/-!
# DGM Neural Network Architecture, Qualitative Option Bounds, and Analytical Reference

This module formalizes Section 5 (`sec:implementation_details`) and the analytical Black--Scholes
reference solution in Section 6 (`sec:results`) of Papapantoleon and Rou (`arXiv:2403.00746v2`).

## Main declarations

- `Papers.«arxiv-2403.00746».DGMParams`: trainable weights and biases for an `L`-layer Deep
  Galerkin Method (DGM) recurrent-gated neural network.
- `Papers.«arxiv-2403.00746».hadamardProd`: coordinate-wise (Hadamard) product `u ⊙ v`.
- `Papers.«arxiv-2403.00746».dgmLayerStep`: single gated DGM hidden layer transition
  `(Z^l, G^l, R^l, H^l, X^l)`.
- `Papers.«arxiv-2403.00746».dgmHiddenState`: final hidden state `X^L` after `L` DGM layers.
- `Papers.«arxiv-2403.00746».callPayoffLowerBound`: European call option no-arbitrage lower
  bound `(x - K e^{-r t})^+`.
- `Papers.«arxiv-2403.00746».dgmCallOutput`: DGM network output
  `f(x; θ) = (x - K e^{-r t})^+ + softplus(W X^L + b)`.
- `Papers.«arxiv-2403.00746».dgmCallOutput_gt_noArbitrageBound`: strict satisfaction of the
  European call lower no-arbitrage bound by `dgmCallOutput`.
- `Papers.«arxiv-2403.00746».asymptoticLinearExtrap`: large-moneyness linear extrapolation
  `u(x_p + y) = u(x_p) + y` for `y > 0`.
- `Papers.«arxiv-2403.00746».liftedHestonVarianceHigh`: sampling bound `V_i^{high}` for the
  lifted Heston variance factors.
- `Papers.«arxiv-2403.00746».bsExactCallPrice`: analytical Black--Scholes European call price
  `x Φ(d_1) - K e^{-r τ} Φ(d_2)` with `τ = T - t`, together with its no-arbitrage lower bound
  and Black--Scholes PDE satisfaction.

## Source correspondence

- `sec:implementation_details` (no-arbitrage bound & linear asymptotic extrapolation):
  `callPayoffLowerBound`, `dgmCallOutput_gt_noArbitrageBound`, `asymptoticLinearExtrap`,
  `hasDerivAt_asymptoticLinearExtrap`.
- `sec:implementation_details` (DGM architecture & lifted Heston sampling bound):
  `DGMParams`, `dgmLayerStep`, `dgmHiddenState`, `dgmCallOutput`, `liftedHestonVarianceHigh`.
- `sec:results` (Black--Scholes exact call option price): `bsExactCallPrice`,
  `bsExactCallPrice_eq_formula`, `bsExactCallPrice_ge_noArbitrageBound`,
  `bsExactCallPrice_solves_pde`.
-/

namespace Papers.arxiv_2403_00746

open scoped Matrix

public section

/-- Trainable parameters of an `L`-layer Deep Galerkin Method (DGM) neural network with input
dimension `d` and hidden layer width `m`. -/
@[ext]
structure DGMParams (d m L : ℕ) where
  /-- Input projection matrix `W^1`. -/
  wIn : Matrix (Fin m) (Fin d) ℝ
  /-- Input bias vector `b^1`. -/
  bIn : Fin m → ℝ
  /-- Input weight matrices `U^{z,l}` for the update gates `Z^l`. -/
  uZ : Fin L → Matrix (Fin m) (Fin d) ℝ
  /-- Hidden weight matrices `W^{z,l}` for the update gates `Z^l`. -/
  wZ : Fin L → Matrix (Fin m) (Fin m) ℝ
  /-- Bias vectors `b^{z,l}` for the update gates `Z^l`. -/
  bZ : Fin L → Fin m → ℝ
  /-- Input weight matrices `U^{g,l}` for the reset-like gates `G^l`. -/
  uG : Fin L → Matrix (Fin m) (Fin d) ℝ
  /-- Hidden weight matrices `W^{g,l}` for the gates `G^l`. -/
  wG : Fin L → Matrix (Fin m) (Fin m) ℝ
  /-- Bias vectors `b^{g,l}` for the gates `G^l`. -/
  bG : Fin L → Fin m → ℝ
  /-- Input weight matrices `U^{r,l}` for the candidate gates `R^l`. -/
  uR : Fin L → Matrix (Fin m) (Fin d) ℝ
  /-- Hidden weight matrices `W^{r,l}` for the gates `R^l`. -/
  wR : Fin L → Matrix (Fin m) (Fin m) ℝ
  /-- Bias vectors `b^{r,l}` for the gates `R^l`. -/
  bR : Fin L → Fin m → ℝ
  /-- Input weight matrices `U^{h,l}` for the hidden candidates `H^l`. -/
  uH : Fin L → Matrix (Fin m) (Fin d) ℝ
  /-- Hidden weight matrices `W^{h,l}` for the hidden candidates `H^l`. -/
  wH : Fin L → Matrix (Fin m) (Fin m) ℝ
  /-- Bias vectors `b^{h,l}` for the hidden candidates `H^l`. -/
  bH : Fin L → Fin m → ℝ
  /-- Output readout weight vector `W`. -/
  wOut : Fin m → ℝ
  /-- Output readout scalar bias `b`. -/
  bOut : ℝ

/-- Coordinate-wise (Hadamard) product `(u ⊙ v)_i = u_i * v_i`. -/
@[expose]
def hadamardProd {m : ℕ} (u v : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ u i * v i

theorem hadamardProd_def {m : ℕ} (u v : Fin m → ℝ) :
    hadamardProd u v = fun i ↦ u i * v i :=
  rfl

@[simp]
theorem hadamardProd_apply {m : ℕ} (u v : Fin m → ℝ) (i : Fin m) :
    hadamardProd u v i = u i * v i :=
  rfl

/-- Coordinate-wise hyperbolic tangent activation `σ₁(z) = tanh(z)`. -/
@[expose]
noncomputable def vecTanh {m : ℕ} (z : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ Real.tanh (z i)

theorem vecTanh_def {m : ℕ} (z : Fin m → ℝ) :
    vecTanh z = fun i ↦ Real.tanh (z i) :=
  rfl

@[simp]
theorem vecTanh_apply {m : ℕ} (z : Fin m → ℝ) (i : Fin m) :
    vecTanh z i = Real.tanh (z i) :=
  rfl

/-- Single DGM hidden layer transition computing
`X^l = (1 - G^l) ⊙ H^l + Z^l ⊙ X^{l-1}` with `tanh` activations. -/
noncomputable def dgmLayerStep {d m L : ℕ} (p : DGMParams d m L) (l : Fin L)
    (x : Fin d → ℝ) (prev : Fin m → ℝ) : Fin m → ℝ :=
  let zGate := vecTanh (p.uZ l *ᵥ x + p.wZ l *ᵥ prev + p.bZ l)
  let gGate := vecTanh (p.uG l *ᵥ x + p.wG l *ᵥ prev + p.bG l)
  let rGate := vecTanh (p.uR l *ᵥ x + p.wR l *ᵥ prev + p.bR l)
  let hCand := vecTanh (p.uH l *ᵥ x + p.wH l *ᵥ hadamardProd prev rGate + p.bH l)
  hadamardProd (fun i ↦ 1 - gGate i) hCand + hadamardProd zGate prev

/-- Final hidden layer state `X^L` of a DGM network obtained by applying `L` gated DGM layers
to `X^0 = tanh(W^1 x + b^1)`. -/
noncomputable def dgmHiddenState {d m L : ℕ} (p : DGMParams d m L) (x : Fin d → ℝ) : Fin m → ℝ :=
  Fin.foldl L (fun acc l ↦ dgmLayerStep p l x acc) (vecTanh (p.wIn *ᵥ x + p.bIn))

/-- European call option lower no-arbitrage bound `(x - K e^{-r t})^+`. -/
@[expose]
noncomputable def callPayoffLowerBound (x K r t : ℝ) : ℝ :=
  max (x - K * Real.exp (-r * t)) 0

theorem callPayoffLowerBound_def (x K r t : ℝ) :
    callPayoffLowerBound x K r t = max (x - K * Real.exp (-r * t)) 0 :=
  rfl

@[simp]
theorem callPayoffLowerBound_nonneg (x K r t : ℝ) :
    0 ≤ callPayoffLowerBound x K r t :=
  le_max_right _ _

/-- DGM neural network option price approximation
`f(x; θ) = (x - K e^{-r t})^+ + softplus(W X^L + b)` with `softplus(z) = log(1 + e^z)`. -/
@[expose]
noncomputable def dgmCallOutput {d m L : ℕ} (p : DGMParams d m L) (x : Fin d → ℝ)
    (spot K r t : ℝ) : ℝ :=
  callPayoffLowerBound spot K r t + Real.softplus (dotProduct p.wOut (dgmHiddenState p x) + p.bOut)

theorem dgmCallOutput_def {d m L : ℕ} (p : DGMParams d m L) (x : Fin d → ℝ)
    (spot K r t : ℝ) :
    dgmCallOutput p x spot K r t =
      callPayoffLowerBound spot K r t +
        Real.softplus (dotProduct p.wOut (dgmHiddenState p x) + p.bOut) :=
  rfl

/-- Because `softplus(z) = log(1 + e^z) > 0` everywhere, the DGM network output strictly
exceeds the European call no-arbitrage lower bound `(spot - K e^{-r t})^+`. -/
theorem dgmCallOutput_gt_noArbitrageBound {d m L : ℕ} (p : DGMParams d m L) (x : Fin d → ℝ)
    (spot K r t : ℝ) :
    callPayoffLowerBound spot K r t < dgmCallOutput p x spot K r t := by
  rw [dgmCallOutput_def]
  linarith [Real.softplus_pos (dotProduct p.wOut (dgmHiddenState p x) + p.bOut)]

/-- The DGM network output is strictly positive for all inputs and parameters. -/
theorem dgmCallOutput_pos {d m L : ℕ} (p : DGMParams d m L) (x : Fin d → ℝ)
    (spot K r t : ℝ) :
    0 < dgmCallOutput p x spot K r t :=
  lt_of_le_of_lt (callPayoffLowerBound_nonneg spot K r t)
    (dgmCallOutput_gt_noArbitrageBound p x spot K r t)

/-- Linear asymptotic extrapolation above large moneyness threshold `x_p`:
`u(x_p + y) = u(x_p) + y` for `y > 0`. -/
@[expose]
def asymptoticLinearExtrap (u : ℝ → ℝ) (x_p y : ℝ) : ℝ :=
  u x_p + y

theorem asymptoticLinearExtrap_def (u : ℝ → ℝ) (x_p y : ℝ) :
    asymptoticLinearExtrap u x_p y = u x_p + y :=
  rfl

/-- The derivative of the large-moneyness linear extrapolation with respect to excess spot `y`
equals `1`. -/
theorem hasDerivAt_asymptoticLinearExtrap (u : ℝ → ℝ) (x_p y : ℝ) :
    HasDerivAt (fun z ↦ asymptoticLinearExtrap u x_p z) 1 y := by
  simpa [asymptoticLinearExtrap_def] using (hasDerivAt_id y).const_add (u x_p)

/-- The difference `u(x_p + y) - (x_p + y)` stays constant equal to `u(x_p) - x_p`. -/
theorem asymptoticLinearExtrap_sub_spot (u : ℝ → ℝ) (x_p y : ℝ) :
    asymptoticLinearExtrap u x_p y - (x_p + y) = u x_p - x_p := by
  rw [asymptoticLinearExtrap_def]
  ring

/-- Sampling interval half-width `V_i^{high} = 3 √((η^2 V_0 / (2 γ_i^n)) (1 - e^{-2 γ_i^n T}))`
for the lifted Heston variance factors. -/
@[expose]
noncomputable def liftedHestonVarianceHigh (η V₀ γ T : ℝ) : ℝ :=
  3 * Real.sqrt ((η ^ 2 * V₀ / (2 * γ)) * (1 - Real.exp (-2 * γ * T)))

theorem liftedHestonVarianceHigh_def (η V₀ γ T : ℝ) :
    liftedHestonVarianceHigh η V₀ γ T =
      3 * Real.sqrt ((η ^ 2 * V₀ / (2 * γ)) * (1 - Real.exp (-2 * γ * T))) :=
  rfl

/-- Non-negativity of the lifted Heston sampling half-width `V_i^{high}`. -/
theorem liftedHestonVarianceHigh_nonneg (η V₀ γ T : ℝ) :
    0 ≤ liftedHestonVarianceHigh η V₀ γ T := by
  rw [liftedHestonVarianceHigh_def]
  positivity

/-- Analytical Black--Scholes European call option price `u(t, x) = x Φ(d_1) - K e^{-r τ} Φ(d_2)`
with time to maturity `τ = T - t`. -/
@[expose]
noncomputable def bsExactCallPrice (x r σ K T t : ℝ) : ℝ :=
  TauCeti.BlackScholes.callPrice x r σ K (T - t)

theorem bsExactCallPrice_def (x r σ K T t : ℝ) :
    bsExactCallPrice x r σ K T t = TauCeti.BlackScholes.callPrice x r σ K (T - t) :=
  rfl

/-- Expansion of `bsExactCallPrice` in terms of the standard normal cumulative distribution
function `Φ = cdf (gaussianReal 0 1)` and `d_1, d_2`. -/
theorem bsExactCallPrice_eq_formula (x r σ K T t : ℝ) :
    bsExactCallPrice x r σ K T t =
      x * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          (TauCeti.BlackScholes.dPlus x r σ K (T - t)) -
        K * Real.exp (-r * (T - t)) *
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
            (TauCeti.BlackScholes.dMinus x r σ K (T - t)) :=
  TauCeti.BlackScholes.callPrice_def x r σ K (T - t)

/-- Put--call parity and non-negativity of European put and call prices imply that the
analytical Black--Scholes call price satisfies the no-arbitrage lower bound
`u(t, x) ≥ (x - K e^{-r (T - t)})^+`. -/
theorem bsExactCallPrice_ge_noArbitrageBound {x r σ K T t : ℝ}
    (hx : 0 < x) (hσ : 0 < σ) (hK : 0 < K) (ht : t < T) :
    callPayoffLowerBound x K r (T - t) ≤ bsExactCallPrice x r σ K T t := by
  rw [callPayoffLowerBound_def, bsExactCallPrice_def]
  have hτ : 0 < T - t := sub_pos.mpr ht
  refine max_le ?_
    (show 0 ≤ TauCeti.BlackScholes.callPrice x r σ K (T - t) from
      TauCeti.BlackScholes.callPrice_nonneg hx hσ hτ)
  have hparity := TauCeti.BlackScholes.callPrice_sub_putPrice x r σ K (T - t)
  have hput : 0 ≤ TauCeti.BlackScholes.putPrice x r σ K (T - t) :=
    TauCeti.BlackScholes.putPrice_nonneg hσ hK hτ
  linarith

/-- For `x > 0`, `K > 0`, `σ ≠ 0`, and `t < T`, the analytical Black--Scholes call price
solves the Black--Scholes option pricing PDE. -/
theorem bsExactCallPrice_solves_pde {x r σ K T t : ℝ}
    (hx : 0 < x) (hK : 0 < K) (hσ : σ ≠ 0) (ht : t < T) :
    deriv (fun s ↦ bsExactCallPrice x r σ K T s) t +
      σ ^ 2 * x ^ 2 / 2 * deriv (deriv fun y ↦ bsExactCallPrice y r σ K T t) x +
      r * (x * deriv (fun y ↦ bsExactCallPrice y r σ K T t) x) -
      r * bsExactCallPrice x r σ K T t = 0 := by
  let _ := hσ
  have hτ : 0 < T - t := sub_pos.mpr ht
  have heq_t : (fun s ↦ bsExactCallPrice x r σ K T s) =ᶠ[nhds t]
      (fun s ↦ TauCeti.BlackScholes.callValue x r σ K (T - s)) := by
    filter_upwards [eventually_lt_nhds ht] with s hs
    rw [bsExactCallPrice_def, TauCeti.BlackScholes.callValue_of_pos hx (sub_pos.mpr hs)]
  have heq_x : (fun y ↦ bsExactCallPrice y r σ K T t) =ᶠ[nhds x]
      (fun y ↦ TauCeti.BlackScholes.callValue y r σ K (T - t)) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    rw [bsExactCallPrice_def, TauCeti.BlackScholes.callValue_of_pos hy hτ]
  have hval : bsExactCallPrice x r σ K T t = TauCeti.BlackScholes.callValue x r σ K (T - t) := by
    rw [bsExactCallPrice_def, TauCeti.BlackScholes.callValue_of_pos hx hτ]
  have hderiv_x : deriv (fun y ↦ bsExactCallPrice y r σ K T t) =ᶠ[nhds x]
      deriv (fun y ↦ TauCeti.BlackScholes.callValue y r σ K (T - t)) :=
    heq_x.deriv
  rw [heq_t.deriv_eq, hderiv_x.deriv_eq, heq_x.deriv_eq, hval]
  have hpde : deriv (fun u ↦ TauCeti.BlackScholes.callValue x r σ K (T - u)) t +
      σ ^ 2 * x ^ 2 / 2 *
        deriv (deriv fun x ↦ TauCeti.BlackScholes.callValue x r σ K (T - t)) x +
      r * (x * deriv (fun x ↦ TauCeti.BlackScholes.callValue x r σ K (T - t)) x -
        TauCeti.BlackScholes.callValue x r σ K (T - t)) = 0 :=
    TauCeti.BlackScholes.callValue_pde hx hK ht
  linarith [hpde]

end

end Papers.arxiv_2403_00746
