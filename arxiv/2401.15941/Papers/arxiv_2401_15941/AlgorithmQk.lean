module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shaoqin Zheng, Min Tang, Qiang Zhang, Tao Xiong,
"High order conservative LDG-IMEX methods for the degenerate nonlinear non-equilibrium radiation
diffusion problems", arXiv:2401.15941 (arXiv:2401.15941v1, 2024-01-29),
https://arxiv.org/abs/2401.15941v1. Original paper copyright © 2024 Shaoqin Zheng, Min Tang, Qiang
Zhang, Tao Xiong, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (CC BY 4.0 Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2401_15941.DiscreteConservation

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General $\mathcal{Q}^{\mathbf{k}}$ Algorithm 1 with Limiters and $\mathcal{Q}^1$ Witness

Formalization under standard Lean axioms of the full multi-stage IMEX-LDG Algorithm 1 over general
$\mathcal{Q}^{\mathbf{k}}$ ($k_1, k_2 \in \{0, 1, 2\}$) finite element spaces with explicit
predictor and corrector limiters (`IsAlgorithmPeriodic2DQkStep`), exact discrete total-energy
conservation (`isAlgorithmPeriodic2DQkStep_total_energy_conserved`), and a concrete non-equilibrium
2D periodic $\mathcal{Q}^1$ witness with active 2D TVB minmod limiting
(`witness_algorithmPeriodic2DQ1_active_limiter`) from Section 3.6 (`main.tex:812-837`) of
Zheng, Tang, Zhang, and Xiong (`arXiv:2401.15941v1`, 2024-01-29).

## Main declarations

- `algStageSigmaQk`, `l2FourthPowPairingQk`.
- `IsAlgorithmPeriodic2DQkStep`, `isAlgorithmPeriodic2DQkStep_iff`,
  `isAlgorithmPeriodic2DQkStep_total_energy_conserved`.
- `witness_algorithmPeriodic2DQ1_active_limiter`.

## Source correspondence

- `main.tex` (`arXiv:2401.15941v1`, 2024-01-29):
  - Algorithm 1 (lines 812–837): `IsAlgorithmPeriodic2DQkStep`,
    `isAlgorithmPeriodic2DQkStep_total_energy_conserved`,
    `witness_algorithmPeriodic2DQ1_active_limiter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_15941

open scoped BigOperators

/-! ### General $\mathcal{Q}^{\mathbf{k}}$ Algorithm 1 with Limiters and $\mathcal{Q}^1$ Witness -/

section GeneralQkAlgorithm

/-- Stage-dependent cross-section $\sigma(z, T)$ on local quadrature points `(ξ, η)` for
Algorithm 1 over general $\mathcal{Q}^{\mathbf{k}}$ spaces (`j = 0` uses `TStage 0`, while `j > 0`
uses the predicted temperature `Ttilde j`). -/
noncomputable def algStageSigmaQk {ι : Type*} {k₁ k₂ : Fin 3} {m : ℕ} (hx hy : ℝ) (z : ι → ℝ)
    (TStage Ttilde : Fin (m + 1) → ι → QkCellCoeff k₁ k₂) (j : Fin (m + 1)) (c : ι)
    (q : ℝ × ℝ) : ℝ :=
  if j = 0 then absorptionCrossSection (z c) (evalLocalQk hx hy (TStage 0 c) q)
  else absorptionCrossSection (z c) (evalLocalQk hx hy (Ttilde j c) q)

/-- Definitional unfolding of `algStageSigmaQk`. -/
theorem algStageSigmaQk_def {ι : Type*} {k₁ k₂ : Fin 3} {m : ℕ} (hx hy : ℝ) (z : ι → ℝ)
    (TStage Ttilde : Fin (m + 1) → ι → QkCellCoeff k₁ k₂) (j : Fin (m + 1)) (c : ι)
    (q : ℝ × ℝ) :
    algStageSigmaQk hx hy z TStage Ttilde j c q =
      if j = 0 then absorptionCrossSection (z c) (evalLocalQk hx hy (TStage 0 c) q)
      else absorptionCrossSection (z c) (evalLocalQk hx hy (Ttilde j c) q) := by
  rfl

/-- Exact $L^2(\Omega)$ pairing against $u_h^4$ on $W_h^{(k_1, k_2)}$ over uniform rectangular cells
of size `hx × hy`: `∑ c, ∫∫ (evalLocalQk (u c))^4 * evalLocalQk (ζ c)`. -/
noncomputable def l2FourthPowPairingQk {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (u ζ : ι → QkCellCoeff k₁ k₂) : ℝ :=
  ∑ c : ι, ∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2),
    evalLocalQk hx hy (u c) (ξ, η) ^ 4 * evalLocalQk hx hy (ζ c) (ξ, η)

/-- Definitional unfolding of `l2FourthPowPairingQk`. -/
theorem l2FourthPowPairingQk_def {ι : Type*} [Fintype ι] {k₁ k₂ : Fin 3} (hx hy : ℝ)
    (u ζ : ι → QkCellCoeff k₁ k₂) :
    l2FourthPowPairingQk hx hy u ζ =
      ∑ c : ι, ∫ ξ in (-hx / 2)..(hx / 2), ∫ η in (-hy / 2)..(hy / 2),
        evalLocalQk hx hy (u c) (ξ, η) ^ 4 * evalLocalQk hx hy (ζ c) (ξ, η) := by
  rfl

/-- Full `(m + 1)`-stage IMEX-LDG Algorithm 1 updating step (`main.tex:812-837`) on a 2D periodic
grid over general $\mathcal{Q}^{\mathbf{k}}$ (`k₁, k₂ : Fin 3`) spaces with explicit predictor
and corrector limiter maps `(limitPredE, limitPredB, limitCorE, limitCorB)`:
1. Initialization at stage `0`: `EStage 0 = En`, `BStage 0 = P_h((Tn)^4)`, `TStage 0 = Tn`, and
   `QStage 0 = En + Tn`, with LDG gradients `(pStage, qStage, rStage, wStage)` defined by
   `vecL2InnerQk = ldgKPeriodic2DQk`.
2. For each stage `i` with `0 < i.1`:
   - Solve the predictor system for raw `(EtildeRaw i, BtildeRaw i)` with cross-section
     $\sigma(z, \tilde{T}^{(i)})$, apply `(limitPredE, limitPredB)` to get `(Etilde i, Btilde i)`,
     and project `Ttilde i = P_h((Btilde i)^{1/4})`.
   - Solve the conservative `Q`-equation (Eq. 3.5b) for unlimited `QStage i` with gradient
     `wStage i`.
   - Solve the corrector radiation `E`-equation (Eq. 3.5a) for raw `ECorRaw i`, apply
     `EStage i = limitCorE (ECorRaw i)`, set `TStage i = QStage i - EStage i`, project raw
     `BCorRaw i = P_h((TStage i)^4)`, and apply `BStage i = limitCorB (BCorRaw i)`.
3. Read out `(Enext, Tnext) = (EStage (Fin.last m), TStage (Fin.last m))`. -/
def IsAlgorithmPeriodic2DQkStep {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {k₁ k₂ : Fin 3} {m : ℕ}
    (tab : IMEXButcherTableau (m + 1)) (hx hy dt α₀ β₀ γ₀ κ : ℝ)
    (z cB : ZMod Nx × ZMod Ny → ℝ) (Dr : Fin (m + 1) → ZMod Nx × ZMod Ny → ℝ × ℝ → ℝ)
    (limitPredE limitPredB limitCorE limitCorB :
      (ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂) → ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂)
    (En Tn Enext Tnext : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂)
    (EStage BStage TStage QStage Etilde Btilde Ttilde EtildeRaw BtildeRaw
      ECorRaw BCorRaw : Fin (m + 1) → ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂)
    (pStage qStage rStage wStage ptildeRaw qtildeRaw pCorRaw :
      Fin (m + 1) → ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) : Prop :=
  let opG := fun j ↦ periodic2DQkOpG hx hy (Dr j) (pStage j)
  let opH := fun j ↦ periodic2DQkOpH hx hy κ (TStage j) (rStage j)
  let opE := fun j ↦ periodic2DQkOpE hx hy κ (Dr j) (TStage j) (rStage j) (pStage j)
  let σStage := algStageSigmaQk hx hy z TStage Ttilde
  EStage 0 = En ∧
  (∀ ζ, l2InnerQk hx hy (BStage 0) ζ = l2FourthPowPairingQk hx hy Tn ζ) ∧
  TStage 0 = Tn ∧
  QStage 0 = (fun c mn ↦ En c mn + Tn c mn) ∧
  (∀ j : Fin (m + 1),
    (∀ υ, vecL2InnerQk hx hy (pStage j) υ = ldgKPeriodic2DQk hx hy (EStage j) υ) ∧
    (∀ ξ, vecL2InnerQk hx hy (qStage j) ξ = ldgKPeriodic2DQk hx hy (BStage j) ξ) ∧
    (∀ η, vecL2InnerQk hx hy (rStage j) η = ldgKPeriodic2DQk hx hy (TStage j) η) ∧
    (∀ η, vecL2InnerQk hx hy (wStage j) η = ldgKPeriodic2DQk hx hy (QStage j) η)) ∧
  (∀ i : Fin (m + 1), 0 < i.1 →
    (∀ μ, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ EtildeRaw i c mn - En c mn) μ =
      variationalPredictorRhsEQk tab hx hy (ldgLPeriodic2DQk hx hy) α₀ opG
        σStage EStage BStage pStage i μ +
      tab.implicit.matrix i i * (α₀ * ldgLPeriodic2DQk hx hy (ptildeRaw i) μ +
        l2InnerQkWeighted hx hy (σStage i) (fun c mn ↦ BtildeRaw i c mn - EtildeRaw i c mn) μ)) ∧
    (∀ ν, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ BtildeRaw i c mn - BStage 0 c mn) ν =
      variationalPredictorRhsBQk tab hx hy (ldgLPeriodic2DQk hx hy) β₀ opH
        cB EStage BStage qStage i ν +
      tab.implicit.matrix i i * (β₀ * ldgLPeriodic2DQk hx hy (qtildeRaw i) ν +
        l2InnerQk hx hy (fun c mn ↦ cB c * (EtildeRaw i c mn - BtildeRaw i c mn)) ν)) ∧
    (∀ υ, vecL2InnerQk hx hy (ptildeRaw i) υ = ldgKPeriodic2DQk hx hy (EtildeRaw i) υ) ∧
    (∀ ξ, vecL2InnerQk hx hy (qtildeRaw i) ξ = ldgKPeriodic2DQk hx hy (BtildeRaw i) ξ) ∧
    Etilde i = limitPredE (EtildeRaw i) ∧
    Btilde i = limitPredB (BtildeRaw i) ∧
    (∀ ζ, l2InnerQk hx hy (Ttilde i) ζ = l2FourthRootPairingQk hx hy (Btilde i) ζ) ∧
    (∀ φ, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ QStage i c mn - QStage 0 c mn) φ =
      variationalCorrectorRhsQQk tab (ldgLPeriodic2DQk hx hy) γ₀ opE wStage i φ +
      tab.implicit.matrix i i * (γ₀ * ldgLPeriodic2DQk hx hy (wStage i) φ)) ∧
    (∀ μ, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ ECorRaw i c mn - En c mn) μ =
      variationalPredictorRhsEQk tab hx hy (ldgLPeriodic2DQk hx hy) α₀ opG
        σStage EStage BStage pStage i μ +
      tab.implicit.matrix i i * (α₀ * ldgLPeriodic2DQk hx hy (pCorRaw i) μ +
        l2InnerQkWeightedDiffPow4 hx hy (σStage i) (TStage i) (ECorRaw i) μ)) ∧
    (∀ υ, vecL2InnerQk hx hy (pCorRaw i) υ = ldgKPeriodic2DQk hx hy (ECorRaw i) υ) ∧
    EStage i = limitCorE (ECorRaw i) ∧
    TStage i = (fun c mn ↦ QStage i c mn - EStage i c mn) ∧
    (∀ ζ, l2InnerQk hx hy (BCorRaw i) ζ = l2FourthPowPairingQk hx hy (TStage i) ζ) ∧
    BStage i = limitCorB (BCorRaw i)) ∧
  Enext = EStage (Fin.last m) ∧
  Tnext = TStage (Fin.last m)

/-- Definitional unfolding of `IsAlgorithmPeriodic2DQkStep`. -/
theorem isAlgorithmPeriodic2DQkStep_iff {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {k₁ k₂ : Fin 3}
    {m : ℕ} (tab : IMEXButcherTableau (m + 1)) (hx hy dt α₀ β₀ γ₀ κ : ℝ)
    (z cB : ZMod Nx × ZMod Ny → ℝ) (Dr : Fin (m + 1) → ZMod Nx × ZMod Ny → ℝ × ℝ → ℝ)
    (limitPredE limitPredB limitCorE limitCorB :
      (ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂) → ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂)
    (En Tn Enext Tnext : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂)
    (EStage BStage TStage QStage Etilde Btilde Ttilde EtildeRaw BtildeRaw
      ECorRaw BCorRaw : Fin (m + 1) → ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂)
    (pStage qStage rStage wStage ptildeRaw qtildeRaw pCorRaw :
      Fin (m + 1) → ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂) :
    IsAlgorithmPeriodic2DQkStep tab hx hy dt α₀ β₀ γ₀ κ z cB Dr limitPredE limitPredB
        limitCorE limitCorB En Tn Enext Tnext EStage BStage TStage QStage Etilde Btilde Ttilde
        EtildeRaw BtildeRaw ECorRaw BCorRaw pStage qStage rStage wStage ptildeRaw qtildeRaw
        pCorRaw ↔
      let opG := fun j ↦ periodic2DQkOpG hx hy (Dr j) (pStage j)
      let opH := fun j ↦ periodic2DQkOpH hx hy κ (TStage j) (rStage j)
      let opE := fun j ↦ periodic2DQkOpE hx hy κ (Dr j) (TStage j) (rStage j) (pStage j)
      let σStage := algStageSigmaQk hx hy z TStage Ttilde
      EStage 0 = En ∧
      (∀ ζ, l2InnerQk hx hy (BStage 0) ζ = l2FourthPowPairingQk hx hy Tn ζ) ∧
      TStage 0 = Tn ∧
      QStage 0 = (fun c mn ↦ En c mn + Tn c mn) ∧
      (∀ j : Fin (m + 1),
        (∀ υ, vecL2InnerQk hx hy (pStage j) υ = ldgKPeriodic2DQk hx hy (EStage j) υ) ∧
        (∀ ξ, vecL2InnerQk hx hy (qStage j) ξ = ldgKPeriodic2DQk hx hy (BStage j) ξ) ∧
        (∀ η, vecL2InnerQk hx hy (rStage j) η = ldgKPeriodic2DQk hx hy (TStage j) η) ∧
        (∀ η, vecL2InnerQk hx hy (wStage j) η = ldgKPeriodic2DQk hx hy (QStage j) η)) ∧
      (∀ i : Fin (m + 1), 0 < i.1 →
        (∀ μ, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ EtildeRaw i c mn - En c mn) μ =
          variationalPredictorRhsEQk tab hx hy (ldgLPeriodic2DQk hx hy) α₀ opG
            σStage EStage BStage pStage i μ +
          tab.implicit.matrix i i * (α₀ * ldgLPeriodic2DQk hx hy (ptildeRaw i) μ +
            l2InnerQkWeighted hx hy (σStage i)
              (fun c mn ↦ BtildeRaw i c mn - EtildeRaw i c mn) μ)) ∧
        (∀ ν, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ BtildeRaw i c mn - BStage 0 c mn) ν =
          variationalPredictorRhsBQk tab hx hy (ldgLPeriodic2DQk hx hy) β₀ opH
            cB EStage BStage qStage i ν +
          tab.implicit.matrix i i * (β₀ * ldgLPeriodic2DQk hx hy (qtildeRaw i) ν +
            l2InnerQk hx hy (fun c mn ↦ cB c * (EtildeRaw i c mn - BtildeRaw i c mn)) ν)) ∧
        (∀ υ, vecL2InnerQk hx hy (ptildeRaw i) υ = ldgKPeriodic2DQk hx hy (EtildeRaw i) υ) ∧
        (∀ ξ, vecL2InnerQk hx hy (qtildeRaw i) ξ = ldgKPeriodic2DQk hx hy (BtildeRaw i) ξ) ∧
        Etilde i = limitPredE (EtildeRaw i) ∧
        Btilde i = limitPredB (BtildeRaw i) ∧
        (∀ ζ, l2InnerQk hx hy (Ttilde i) ζ = l2FourthRootPairingQk hx hy (Btilde i) ζ) ∧
        (∀ φ, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ QStage i c mn - QStage 0 c mn) φ =
          variationalCorrectorRhsQQk tab (ldgLPeriodic2DQk hx hy) γ₀ opE wStage i φ +
          tab.implicit.matrix i i * (γ₀ * ldgLPeriodic2DQk hx hy (wStage i) φ)) ∧
        (∀ μ, (1 / dt) * l2InnerQk hx hy (fun c mn ↦ ECorRaw i c mn - En c mn) μ =
          variationalPredictorRhsEQk tab hx hy (ldgLPeriodic2DQk hx hy) α₀ opG
            σStage EStage BStage pStage i μ +
          tab.implicit.matrix i i * (α₀ * ldgLPeriodic2DQk hx hy (pCorRaw i) μ +
            l2InnerQkWeightedDiffPow4 hx hy (σStage i) (TStage i) (ECorRaw i) μ)) ∧
        (∀ υ, vecL2InnerQk hx hy (pCorRaw i) υ = ldgKPeriodic2DQk hx hy (ECorRaw i) υ) ∧
        EStage i = limitCorE (ECorRaw i) ∧
        TStage i = (fun c mn ↦ QStage i c mn - EStage i c mn) ∧
        (∀ ζ, l2InnerQk hx hy (BCorRaw i) ζ = l2FourthPowPairingQk hx hy (TStage i) ζ) ∧
        BStage i = limitCorB (BCorRaw i)) ∧
      Enext = EStage (Fin.last m) ∧
      Tnext = TStage (Fin.last m) := by
  rfl

/-- Exact discrete total-energy conservation of `IsAlgorithmPeriodic2DQkStep` for **all**
polynomial degrees `(k₁, k₂) : Fin 3 × Fin 3`, **all** `(m + 1)`-stage tableaux (`0 < m`),
`0 < hx`, `0 < hy`, `dt ≠ 0`, and **arbitrary** limiter operators on `E` and `B`:
`∑ c, (hx * hy) * (Enext c (0, 0) + Tnext c (0, 0)) = ∑ c, (hx * hy) * (En c (0, 0) + Tn c (0, 0))`.
-/
theorem isAlgorithmPeriodic2DQkStep_total_energy_conserved {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny]
    {k₁ k₂ : Fin 3} {m : ℕ} (hm : 0 < m) (tab : IMEXButcherTableau (m + 1))
    {hx hy dt α₀ β₀ γ₀ κ : ℝ} (hhx : 0 < hx) (hhy : 0 < hy) (hdt : dt ≠ 0)
    {z cB : ZMod Nx × ZMod Ny → ℝ} {Dr : Fin (m + 1) → ZMod Nx × ZMod Ny → ℝ × ℝ → ℝ}
    {limitPredE limitPredB limitCorE limitCorB :
      (ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂) → ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂}
    {En Tn Enext Tnext : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂}
    {EStage BStage TStage QStage Etilde Btilde Ttilde EtildeRaw BtildeRaw
      ECorRaw BCorRaw : Fin (m + 1) → ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂}
    {pStage qStage rStage wStage ptildeRaw qtildeRaw pCorRaw :
      Fin (m + 1) → ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂}
    (halg : IsAlgorithmPeriodic2DQkStep tab hx hy dt α₀ β₀ γ₀ κ z cB Dr limitPredE limitPredB
      limitCorE limitCorB En Tn Enext Tnext EStage BStage TStage QStage Etilde Btilde Ttilde
      EtildeRaw BtildeRaw ECorRaw BCorRaw pStage qStage rStage wStage ptildeRaw qtildeRaw pCorRaw) :
    ∑ c : ZMod Nx × ZMod Ny, (hx * hy) * (Enext c (0, 0) + Tnext c (0, 0)) =
      ∑ c : ZMod Nx × ZMod Ny, (hx * hy) * (En c (0, 0) + Tn c (0, 0)) := by
  rw [isAlgorithmPeriodic2DQkStep_iff] at halg
  rcases halg with ⟨_, _, _, hQ0, _, hstages, hEout, hTout⟩
  have hlast_pos : 0 < (Fin.last m).1 := by simpa using hm
  have hlast := hstages (Fin.last m) hlast_pos
  have hQeq := hlast.2.2.2.2.2.2.2.1 (fun _ ↦ constQkCellCoeff 1)
  have hrhs0 : variationalCorrectorRhsQQk tab (ldgLPeriodic2DQk hx hy) γ₀
      (fun j ↦ periodic2DQkOpE hx hy κ (Dr j) (TStage j) (rStage j) (pStage j))
      wStage (Fin.last m) (fun _ ↦ constQkCellCoeff 1) = 0 :=
    variationalCorrectorRhsQQk_const_one_eq_zero tab γ₀ (ldgLPeriodic2DQk hx hy)
      (fun w ↦ ldgLPeriodic2DQk_const_one hx hy w) _
      (fun j ↦ periodic2DQkOpE_const_one hx hy κ (Dr j) (TStage j) (rStage j) (pStage j))
      wStage (Fin.last m)
  rw [hrhs0, ldgLPeriodic2DQk_const_one, mul_zero, mul_zero, add_zero,
    l2InnerQk_const_one hhx hhy] at hQeq
  have hdiff : ∑ c : ZMod Nx × ZMod Ny,
      (hx * hy) * (QStage (Fin.last m) c (0, 0) - QStage 0 c (0, 0)) = 0 :=
    (mul_eq_zero.mp hQeq).resolve_left (one_div_ne_zero hdt)
  have hQcon : ∑ c : ZMod Nx × ZMod Ny, (hx * hy) * QStage (Fin.last m) c (0, 0) =
      ∑ c : ZMod Nx × ZMod Ny, (hx * hy) * QStage 0 c (0, 0) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib] at hdiff
    linarith
  have hTlast : TStage (Fin.last m) =
      fun c mn ↦ QStage (Fin.last m) c mn - EStage (Fin.last m) c mn :=
    hlast.2.2.2.2.2.2.2.2.2.2.2.1
  have hlhs : ∀ c, (hx * hy) * (Enext c (0, 0) + Tnext c (0, 0)) =
      (hx * hy) * QStage (Fin.last m) c (0, 0) := fun c ↦ by
    rw [hEout, hTout, hTlast]; ring
  have hrhs : ∀ c, (hx * hy) * QStage 0 c (0, 0) = (hx * hy) * (En c (0, 0) + Tn c (0, 0)) :=
    fun c ↦ by rw [hQ0]
  simp_rw [hlhs]
  rw [hQcon]
  exact Finset.sum_congr rfl fun c _ ↦ hrhs c

private lemma sixteen_rpow_quarter_alg : (16 : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
  have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
  rw [h16, ← Real.rpow_natCast 2 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma ldgCPeriodic2DQk_const_dr {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] {k₁ k₂ : Fin 3}
    (hx hy d : ℝ) (p : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂ × QkCellCoeff k₁ k₂)
    (μ : ZMod Nx × ZMod Ny → QkCellCoeff k₁ k₂) :
    ldgCPeriodic2DQk hx hy (fun _ _ ↦ d) p μ = d * ldgLPeriodic2DQk hx hy p μ := by
  rw [ldgCPeriodic2DQk_def, ldgLPeriodic2DQk_def, ldgFluxDivPeriodic2DQk_def,
    ldgFluxDivPeriodic2DQk_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [centralDiffusionFlux_consistent]
  have hv : ∀ ξ η, d * evalLocalQk hx hy (p c).1 (ξ, η) * gradXLocalQk hx hy (μ c) (ξ, η) +
      d * evalLocalQk hx hy (p c).2 (ξ, η) * gradYLocalQk hx hy (μ c) (ξ, η) =
      d * (evalLocalQk hx hy (p c).1 (ξ, η) * gradXLocalQk hx hy (μ c) (ξ, η) +
        evalLocalQk hx hy (p c).2 (ξ, η) * gradYLocalQk hx hy (μ c) (ξ, η)) := fun _ _ ↦ by ring
  simp_rw [hv, mul_assoc, intervalIntegral.integral_const_mul]
  ring

private def xModeQ1 (a₀ a₁ : ℝ) : QkCellCoeff 1 1 :=
  fun mn ↦ if mn = (0, 0) then a₀ else if mn = (1, 0) then a₁ else 0

private def xGradQ1 (b₁ : ℝ) : QkCellCoeff 1 1 × QkCellCoeff 1 1 :=
  (fun mn ↦ if mn = (1, 0) then b₁ else 0, 0)

private lemma xModeQ1_eval (a₀ a₁ ξ η : ℝ) :
    evalLocalQk 1 1 (xModeQ1 a₀ a₁) (ξ, η) = a₀ + a₁ * ξ := by
  rw [evalLocalQk_q1]; simp [xModeQ1]

private lemma gradX_q1_unit (u : QkCellCoeff 1 1) (ξ η : ℝ) :
    gradXLocalQk 1 1 u (ξ, η) = u (1, 0) + u (1, 1) * η := by
  rw [gradXLocalQk_def, Fintype.sum_prod_type]
  change ∑ m : Fin 2, ∑ n : Fin 2, u (m, n) * cellBasis1DDeriv 0 1 ⟨m.1, by omega⟩ ξ *
    cellBasis1D 0 1 ⟨n.1, by omega⟩ η = _
  simp [Fin.sum_univ_two, show (⟨0, by omega⟩ : Fin 3) = 0 from rfl,
    show (⟨1, by omega⟩ : Fin 3) = 1 from rfl]

private lemma gradY_q1_unit (u : QkCellCoeff 1 1) (ξ η : ℝ) :
    gradYLocalQk 1 1 u (ξ, η) = u (0, 1) + u (1, 1) * ξ := by
  rw [gradYLocalQk_def, Fintype.sum_prod_type]
  change ∑ m : Fin 2, ∑ n : Fin 2, u (m, n) * cellBasis1D 0 1 ⟨m.1, by omega⟩ ξ *
    cellBasis1DDeriv 0 1 ⟨n.1, by omega⟩ η = _
  simp [Fin.sum_univ_two, show (⟨0, by omega⟩ : Fin 3) = 0 from rfl,
    show (⟨1, by omega⟩ : Fin 3) = 1 from rfl]

private lemma int_unit_poly4 (c₀ c₁ c₂ c₃ c₄ : ℝ) :
    (∫ x in (-1 / 2 : ℝ)..(1 / 2),
      c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3 + c₄ * x ^ 4) = c₀ + c₂ / 12 + c₄ / 80 := by
  have h1 : IntervalIntegrable (fun x : ℝ ↦ c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3)
      MeasureTheory.volume (-1 / 2) (1 / 2) :=
    ((((continuous_const.add (continuous_const.mul continuous_id')).add
      (continuous_const.mul (continuous_id'.pow 2))).add
      (continuous_const.mul (continuous_id'.pow 3))).intervalIntegrable _ _)
  have h2 : IntervalIntegrable (fun x : ℝ ↦ c₀ + c₁ * x + c₂ * x ^ 2)
      MeasureTheory.volume (-1 / 2) (1 / 2) :=
    (((continuous_const.add (continuous_const.mul continuous_id')).add
      (continuous_const.mul (continuous_id'.pow 2))).intervalIntegrable _ _)
  have h3 : IntervalIntegrable (fun x : ℝ ↦ c₀ + c₁ * x)
      MeasureTheory.volume (-1 / 2) (1 / 2) :=
    ((continuous_const.add (continuous_const.mul continuous_id')).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (f := fun x : ℝ ↦ c₀ + c₁ * x + c₂ * x ^ 2 + c₃ * x ^ 3)
      (g := fun x : ℝ ↦ c₄ * x ^ 4) h1
      ((continuous_const.mul (continuous_id'.pow 4)).intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun x : ℝ ↦ c₀ + c₁ * x + c₂ * x ^ 2)
      (g := fun x : ℝ ↦ c₃ * x ^ 3) h2
      ((continuous_const.mul (continuous_id'.pow 3)).intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun x : ℝ ↦ c₀ + c₁ * x)
      (g := fun x : ℝ ↦ c₂ * x ^ 2) h3
      ((continuous_const.mul (continuous_id'.pow 2)).intervalIntegrable _ _),
    intervalIntegral.integral_add (f := fun _ : ℝ ↦ c₀) (g := fun x : ℝ ↦ c₁ * x)
      intervalIntegrable_const ((continuous_const.mul continuous_id').intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul (μ := MeasureTheory.volume) c₁ (fun x : ℝ ↦ x),
    integral_id, intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const_mul, integral_pow,
    intervalIntegral.integral_const_mul, integral_pow]
  norm_num; ring

private lemma int_unit_lin (a b : ℝ) : (∫ x in (-1 / 2 : ℝ)..(1 / 2), a + b * x) = a := by
  simpa using int_unit_poly4 a b 0 0 0

private lemma int_y_mul_eval_q1 (c₀ : ℝ) (f : QkCellCoeff 1 1) (ξ : ℝ) :
    (∫ η in (-1 / 2 : ℝ)..(1 / 2), c₀ * evalLocalQk 1 1 f (ξ, η)) =
      c₀ * (f (0, 0) + f (1, 0) * ξ) := by
  have hrw : ∀ η, c₀ * evalLocalQk 1 1 f (ξ, η) =
      c₀ * (f (0, 0) + f (1, 0) * ξ) + (c₀ * (f (0, 1) + f (1, 1) * ξ)) * η := fun η ↦ by
    rw [evalLocalQk_q1]; ring
  simp_rw [hrw]; exact int_unit_lin _ _

private lemma int_x_lin_mul_eval_q1 (a₀ a₁ η₀ : ℝ) (f : QkCellCoeff 1 1) :
    (∫ ξ in (-1 / 2 : ℝ)..(1 / 2), (a₀ + a₁ * ξ) * evalLocalQk 1 1 f (ξ, η₀)) =
      a₀ * (f (0, 0) + f (0, 1) * η₀) + (a₁ / 12) * (f (1, 0) + f (1, 1) * η₀) := by
  have hrw : ∀ ξ, (a₀ + a₁ * ξ) * evalLocalQk 1 1 f (ξ, η₀) =
      a₀ * (f (0, 0) + f (0, 1) * η₀) +
        (a₀ * (f (1, 0) + f (1, 1) * η₀) + a₁ * (f (0, 0) + f (0, 1) * η₀)) * ξ +
        (a₁ * (f (1, 0) + f (1, 1) * η₀)) * ξ ^ 2 + 0 * ξ ^ 3 + 0 * ξ ^ 4 := fun ξ ↦ by
    rw [evalLocalQk_q1]; ring
  simp_rw [hrw]; rw [int_unit_poly4]; ring

private lemma l2Inner_xModeQ1 {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (a₀ a₁ : ℝ)
    (μ : ZMod Nx × ZMod Ny → QkCellCoeff 1 1) :
    l2InnerQk 1 1 (fun _ ↦ xModeQ1 a₀ a₁) μ =
      ∑ c : ZMod Nx × ZMod Ny, (a₀ * μ c (0, 0) + (a₁ / 12) * μ c (1, 0)) := by
  rw [l2InnerQk_eq_sum_coeff zero_lt_one zero_lt_one]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.sum_prod_type]
  change ∑ m : Fin 2, ∑ n : Fin 2, xModeQ1 a₀ a₁ (m, n) * μ c (m, n) *
    (cellNormSq1D 1 ⟨m.1, by omega⟩ * cellNormSq1D 1 ⟨n.1, by omega⟩) = _
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have h0 : (⟨(0 : Fin 2).1, by omega⟩ : Fin 3) = 0 := rfl
  have h1 : (⟨(1 : Fin 2).1, by omega⟩ : Fin 3) = 1 := rfl
  rw [h0, h1, cellNormSq1D_zero, cellNormSq1D_one]
  simp only [xModeQ1]; norm_num; ring

private lemma vecL2Inner_xGradQ1 {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (b₁ : ℝ)
    (υ : ZMod Nx × ZMod Ny → QkCellCoeff 1 1 × QkCellCoeff 1 1) :
    vecL2InnerQk 1 1 (fun _ ↦ xGradQ1 b₁) υ =
      ∑ c : ZMod Nx × ZMod Ny, (b₁ / 12) * (υ c).1 (1, 0) := by
  rw [vecL2InnerQk_def, l2InnerQk_eq_sum_coeff zero_lt_one zero_lt_one,
    l2InnerQk_eq_sum_coeff zero_lt_one zero_lt_one]
  have h0 : ∑ c : ZMod Nx × ZMod Ny, ∑ mn : Fin ((1 : Fin 3).1 + 1) × Fin ((1 : Fin 3).1 + 1),
      (xGradQ1 b₁).2 mn * (υ c).2 mn *
        (cellNormSq1D 1 ⟨mn.1.1, by omega⟩ * cellNormSq1D 1 ⟨mn.2.1, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [xGradQ1]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Fintype.sum_prod_type]
  change ∑ m : Fin 2, ∑ n : Fin 2, (xGradQ1 b₁).1 (m, n) * (υ c).1 (m, n) *
    (cellNormSq1D 1 ⟨m.1, by omega⟩ * cellNormSq1D 1 ⟨n.1, by omega⟩) = _
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  have hx0 : (⟨(0 : Fin 2).1, by omega⟩ : Fin 3) = 0 := rfl
  have hx1 : (⟨(1 : Fin 2).1, by omega⟩ : Fin 3) = 1 := rfl
  rw [hx0, hx1, cellNormSq1D_zero, cellNormSq1D_one]
  simp only [xGradQ1]; norm_num; ring

private lemma ldgLPeriodic2DQk_xGradQ1 {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (b₁ : ℝ)
    (μ : ZMod Nx × ZMod Ny → QkCellCoeff 1 1) :
    ldgLPeriodic2DQk 1 1 (fun _ ↦ xGradQ1 b₁) μ =
      ∑ c : ZMod Nx × ZMod Ny, -(b₁ / 2) * μ c (1, 0) := by
  rw [ldgLPeriodic2DQk_def, ldgFluxDivPeriodic2DQk_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hxG : (fun q : ℝ × ℝ ↦ evalLocalQk 1 1 (xGradQ1 b₁).1 q) = fun q ↦ b₁ * q.1 :=
    funext fun q ↦ by rw [evalLocalQk_q1]; simp [xGradQ1]
  have hyG : (fun q : ℝ × ℝ ↦ evalLocalQk 1 1 (xGradQ1 b₁).2 q) = fun _ ↦ 0 :=
    funext fun q ↦ by rw [evalLocalQk_q1]; simp [xGradQ1]
  simp only [hxG, hyG, altVectorNormalFlux_apply, zero_mul, add_zero,
    intervalIntegral.integral_zero, sub_zero]
  have hvol : ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), ∫ η in (-1 / 2 : ℝ)..(1 / 2),
      b₁ * ξ * gradXLocalQk 1 1 (μ c) (ξ, η) = 0 := by
    have hin : ∀ ξ : ℝ, ∫ η in (-1 / 2 : ℝ)..(1 / 2),
        b₁ * ξ * gradXLocalQk 1 1 (μ c) (ξ, η) = b₁ * ξ * μ c (1, 0) := fun ξ ↦ by
      have hrw : ∀ η, b₁ * ξ * gradXLocalQk 1 1 (μ c) (ξ, η) =
          b₁ * ξ * μ c (1, 0) + (b₁ * ξ * μ c (1, 1)) * η := fun η ↦ by
        rw [gradX_q1_unit]; ring
      simp_rw [hrw]; exact int_unit_lin _ _
    simp_rw [hin]
    have hxrw : ∀ ξ, b₁ * ξ * μ c (1, 0) = 0 + (b₁ * μ c (1, 0)) * ξ := fun _ ↦ by ring
    simp_rw [hxrw]; exact int_unit_lin _ _
  rw [hvol, int_y_mul_eval_q1 (b₁ * (-1 / 2)) (μ c) (1 / 2),
    int_y_mul_eval_q1 (b₁ * (-1 / 2)) (μ c) (-1 / 2)]
  ring

private lemma ldgKPeriodic2DQk_xModeQ1 {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (a₀ a₁ : ℝ)
    (υ : ZMod Nx × ZMod Ny → QkCellCoeff 1 1 × QkCellCoeff 1 1) :
    ldgKPeriodic2DQk 1 1 (fun _ ↦ xModeQ1 a₀ a₁) υ =
      ∑ c : ZMod Nx × ZMod Ny, (a₁ / 2) * (υ c).1 (1, 0) := by
  rw [ldgKPeriodic2DQk_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [xModeQ1_eval, altScalarFlux_apply]
  have hvol : ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), ∫ η in (-1 / 2 : ℝ)..(1 / 2),
      (a₀ + a₁ * ξ) * (gradXLocalQk 1 1 (υ c).1 (ξ, η) + gradYLocalQk 1 1 (υ c).2 (ξ, η)) =
      a₀ * (υ c).1 (1, 0) + a₀ * (υ c).2 (0, 1) + (a₁ / 12) * (υ c).2 (1, 1) := by
    have hin : ∀ ξ : ℝ, ∫ η in (-1 / 2 : ℝ)..(1 / 2), (a₀ + a₁ * ξ) *
        (gradXLocalQk 1 1 (υ c).1 (ξ, η) + gradYLocalQk 1 1 (υ c).2 (ξ, η)) =
        (a₀ + a₁ * ξ) * ((υ c).1 (1, 0) + (υ c).2 (0, 1) + (υ c).2 (1, 1) * ξ) := fun ξ ↦ by
      have hrw : ∀ η, (a₀ + a₁ * ξ) *
          (gradXLocalQk 1 1 (υ c).1 (ξ, η) + gradYLocalQk 1 1 (υ c).2 (ξ, η)) =
          (a₀ + a₁ * ξ) * ((υ c).1 (1, 0) + (υ c).2 (0, 1) + (υ c).2 (1, 1) * ξ) +
            ((a₀ + a₁ * ξ) * (υ c).1 (1, 1)) * η := fun η ↦ by
        rw [gradX_q1_unit, gradY_q1_unit]; ring
      simp_rw [hrw]; exact int_unit_lin _ _
    simp_rw [hin]
    have hxrw : ∀ ξ, (a₀ + a₁ * ξ) * ((υ c).1 (1, 0) + (υ c).2 (0, 1) + (υ c).2 (1, 1) * ξ) =
        a₀ * ((υ c).1 (1, 0) + (υ c).2 (0, 1)) +
          (a₀ * (υ c).2 (1, 1) + a₁ * ((υ c).1 (1, 0) + (υ c).2 (0, 1))) * ξ +
          (a₁ * (υ c).2 (1, 1)) * ξ ^ 2 + 0 * ξ ^ 3 + 0 * ξ ^ 4 := fun ξ ↦ by ring
    simp_rw [hxrw]; rw [int_unit_poly4]; ring
  have hrw1 := int_y_mul_eval_q1 (a₀ + a₁ * (1 / 2)) (υ c).1 (1 / 2)
  have hrw2 := int_y_mul_eval_q1 (a₀ + a₁ * (1 / 2)) (υ c).1 (-1 / 2)
  rw [hvol, hrw1, hrw2, int_x_lin_mul_eval_q1 a₀ a₁ (1 / 2) (υ c).2,
    int_x_lin_mul_eval_q1 a₀ a₁ (-1 / 2) (υ c).2]
  ring

private lemma applyTVB_xModeQ1_zero_slopes {Nx Ny : ℕ} (a₀ a₁ : ℝ) :
    applyTVBLimiter2DPeriodicQ1 0 1 1 1 1 (fun _ : ZMod Nx × ZMod Ny ↦ xModeQ1 a₀ a₁) =
      fun _ ↦ xModeQ1 a₀ 0 := by
  ext c mn
  rw [applyTVBLimiter2DPeriodicQ1_def, projectLocalToQk_def]
  have hfn : (fun ξ η ↦ evalLocalQk 1 1 (xModeQ1 a₀ a₁) (ξ, η)) = fun ξ _ ↦ a₀ + a₁ * ξ :=
    funext fun ξ ↦ funext fun η ↦ xModeQ1_eval a₀ a₁ ξ η
  have htvb : ∀ ξ η : ℝ, tvbLimiter2D 0 1 1 0 0 1 1 (xModeQ1 a₀ a₁ (0, 0))
      (xModeQ1 a₀ a₁ (0, 0)) (xModeQ1 a₀ a₁ (0, 0)) (xModeQ1 a₀ a₁ (0, 0))
      (xModeQ1 a₀ a₁ (0, 0)) (fun ξ _ ↦ a₀ + a₁ * ξ) ξ η = a₀ := fun ξ η ↦ by
    rw [tvbLimiter2D_def]
    simp only [xModeQ1, ↓reduceIte, sub_self, mul_zero, add_zero, tvbMinmod4_zero, ne_eq,
      not_true_eq_false, or_self, zero_sub, zero_add]
    by_cases ha1 : a₁ = 0
    · subst ha1; simp
    · have hzm : ∀ d, tvbMinmod4 0 1 d 0 0 0 = 0 := fun d ↦ by
        rw [tvbMinmod4_def]
        split_ifs
        · exact abs_eq_zero.mp (by linarith [abs_nonneg d])
        · exact abs_nonpos_iff.mp ((abs_minmod4_le_min d 0 0 0).trans (by simp))
      rw [hzm, hzm]
      simp [ha1]
  simp only [hfn, htvb]
  have hlin0 : (∫ t in (-1 / 2 : ℝ)..(1 / 2), t) = 0 := by rw [integral_id]; norm_num
  have hml : ∀ c₀ : ℝ, (∫ t in (-1 / 2 : ℝ)..(1 / 2), c₀ * t) = 0 := fun c₀ ↦ by
    rw [intervalIntegral.integral_const_mul, hlin0, mul_zero]
  rcases mn with ⟨m, n⟩
  fin_cases m <;> fin_cases n
  · change (1 / (cellNormSq1D 1 0 * cellNormSq1D 1 0)) *
        ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), ∫ η in (-1 / 2 : ℝ)..(1 / 2),
          a₀ * cellBasis2D 0 0 1 1 0 0 (ξ, η) =
      xModeQ1 a₀ 0 (0, 0)
    rw [cellNormSq1D_zero]
    simp only [cellBasis2D_apply, cellBasis1D_zero, xModeQ1, ↓reduceIte, mul_one,
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  · change (1 / (cellNormSq1D 1 0 * cellNormSq1D 1 1)) *
        ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), ∫ η in (-1 / 2 : ℝ)..(1 / 2),
          a₀ * cellBasis2D 0 0 1 1 0 1 (ξ, η) =
      xModeQ1 a₀ 0 (0, 1)
    rw [cellNormSq1D_zero, cellNormSq1D_one]
    simp only [cellBasis2D_apply, cellBasis1D_zero, cellBasis1D_one, sub_zero, div_one, one_mul,
      hml, intervalIntegral.integral_zero, mul_zero]
    dsimp [xModeQ1]
  · change (1 / (cellNormSq1D 1 1 * cellNormSq1D 1 0)) *
        ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), ∫ η in (-1 / 2 : ℝ)..(1 / 2),
          a₀ * cellBasis2D 0 0 1 1 1 0 (ξ, η) =
      xModeQ1 a₀ 0 (1, 0)
    rw [cellNormSq1D_one, cellNormSq1D_zero]
    simp only [cellBasis2D_apply, cellBasis1D_one, cellBasis1D_zero, sub_zero, div_one, mul_one,
      intervalIntegral.integral_const, smul_eq_mul]
    have hpull : ∀ ξ : ℝ, (1 / 2 - -1 / 2 : ℝ) * (a₀ * ξ) = ((1 / 2 - -1 / 2) * a₀) * ξ :=
      fun _ ↦ by ring
    simp_rw [hpull, hml, mul_zero]
    dsimp [xModeQ1]
  · change (1 / (cellNormSq1D 1 1 * cellNormSq1D 1 1)) *
        ∫ ξ in (-1 / 2 : ℝ)..(1 / 2), ∫ η in (-1 / 2 : ℝ)..(1 / 2),
          a₀ * cellBasis2D 0 0 1 1 1 1 (ξ, η) =
      xModeQ1 a₀ 0 (1, 1)
    rw [cellNormSq1D_one]
    simp_rw [cellBasis2D_apply, cellBasis1D_one, sub_zero, div_one]
    have hxy : ∀ ξ : ℝ, (∫ η in (-1 / 2 : ℝ)..(1 / 2), a₀ * (ξ * η)) = 0 := fun ξ ↦ by
      simp_rw [← mul_assoc]; exact hml (a₀ * ξ)
    simp only [hxy, intervalIntegral.integral_zero, mul_zero]
    dsimp [xModeQ1]

private lemma l2Weighted_xModeQ1 {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (w a₀ a₁ : ℝ)
    (μ : ZMod Nx × ZMod Ny → QkCellCoeff 1 1) :
    l2InnerQkWeighted 1 1 (fun _ _ ↦ w) (fun _ ↦ xModeQ1 a₀ a₁) μ =
      ∑ c : ZMod Nx × ZMod Ny, w * (a₀ * μ c (0, 0) + (a₁ / 12) * μ c (1, 0)) := by
  rw [l2InnerQkWeighted_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hrw : ∀ ξ η, w * evalLocalQk 1 1 (xModeQ1 a₀ a₁) (ξ, η) * evalLocalQk 1 1 (μ c) (ξ, η) =
      (w * a₀ + (w * a₁) * ξ) * evalLocalQk 1 1 (μ c) (ξ, η) := fun ξ η ↦ by
    rw [xModeQ1_eval]; ring
  simp_rw [hrw]
  have hy : ∀ ξ, (∫ η in (-1 / 2 : ℝ)..(1 / 2),
      (w * a₀ + w * a₁ * ξ) * evalLocalQk 1 1 (μ c) (ξ, η)) =
      (w * a₀ + w * a₁ * ξ) * (μ c (0, 0) + μ c (1, 0) * ξ) := fun ξ ↦ int_y_mul_eval_q1 _ _ _
  have hrw2 : ∀ ξ, (w * a₀ + w * a₁ * ξ) * evalLocalQk 1 1 (μ c) (ξ, 0) =
      (w * a₀ + w * a₁ * ξ) * (μ c (0, 0) + μ c (1, 0) * ξ) := fun ξ ↦ by
    rw [evalLocalQk_q1]; ring
  have hfin : (∫ ξ in (-1 / 2 : ℝ)..(1 / 2),
      (w * a₀ + w * a₁ * ξ) * (μ c (0, 0) + μ c (1, 0) * ξ)) =
      w * (a₀ * μ c (0, 0) + a₁ / 12 * μ c (1, 0)) := by
    simp_rw [← hrw2]
    rw [int_x_lin_mul_eval_q1 (w * a₀) (w * a₁) 0 (μ c)]
    ring
  simp_rw [hy]
  exact hfin

private lemma l2Pow4Diff_xModeQ1 {Nx Ny : ℕ} [NeZero Nx] [NeZero Ny] (w e₀ e₁ : ℝ)
    (μ : ZMod Nx × ZMod Ny → QkCellCoeff 1 1) :
    l2InnerQkWeightedDiffPow4 1 1 (fun _ _ ↦ w) (fun _ ↦ xModeQ1 (3 / 2) 1)
        (fun _ ↦ xModeQ1 e₀ e₁) μ =
      ∑ c : ZMod Nx × ZMod Ny,
        w * ((31 / 5 - e₀) * μ c (0, 0) + (6 / 5 - e₁ / 12) * μ c (1, 0)) := by
  rw [l2InnerQkWeightedDiffPow4_def]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hrw : ∀ ξ η, w * ((evalLocalQk 1 1 (xModeQ1 (3 / 2) 1) (ξ, η)) ^ 4 -
      evalLocalQk 1 1 (xModeQ1 e₀ e₁) (ξ, η)) * evalLocalQk 1 1 (μ c) (ξ, η) =
      (w * ((3 / 2 + ξ) ^ 4 - (e₀ + e₁ * ξ))) * evalLocalQk 1 1 (μ c) (ξ, η) := fun ξ η ↦ by
    rw [xModeQ1_eval, xModeQ1_eval]; ring
  simp_rw [hrw, int_y_mul_eval_q1]
  have hxrw : ∀ ξ, w * ((3 / 2 + ξ) ^ 4 - (e₀ + e₁ * ξ)) * (μ c (0, 0) + μ c (1, 0) * ξ) =
      (w * (81 / 16 - e₀) * μ c (0, 0) +
        (w * (27 / 2 - e₁) * μ c (0, 0) + w * (81 / 16 - e₀) * μ c (1, 0)) * ξ +
        (w * (27 / 2) * μ c (0, 0) + w * (27 / 2 - e₁) * μ c (1, 0)) * ξ ^ 2 +
        (w * 6 * μ c (0, 0) + w * (27 / 2) * μ c (1, 0)) * ξ ^ 3 +
        (w * μ c (0, 0) + w * 6 * μ c (1, 0)) * ξ ^ 4) +
      (w * μ c (1, 0)) * ξ ^ 5 := fun _ ↦ by ring
  have h5 : (∫ ξ in (-1 / 2 : ℝ)..(1 / 2), (w * μ c (1, 0)) * ξ ^ 5) = 0 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]; norm_num
  have h4i : IntervalIntegrable (fun ξ : ℝ ↦
      w * (81 / 16 - e₀) * μ c (0, 0) +
      (w * (27 / 2 - e₁) * μ c (0, 0) + w * (81 / 16 - e₀) * μ c (1, 0)) * ξ +
      (w * (27 / 2) * μ c (0, 0) + w * (27 / 2 - e₁) * μ c (1, 0)) * ξ ^ 2 +
      (w * 6 * μ c (0, 0) + w * (27 / 2) * μ c (1, 0)) * ξ ^ 3 +
      (w * μ c (0, 0) + w * 6 * μ c (1, 0)) * ξ ^ 4) MeasureTheory.volume (-1 / 2) (1 / 2) :=
    (((((continuous_const.add (continuous_const.mul continuous_id')).add
      (continuous_const.mul (continuous_id'.pow 2))).add
      (continuous_const.mul (continuous_id'.pow 3))).add
      (continuous_const.mul (continuous_id'.pow 4))).intervalIntegrable _ _)
  simp_rw [hxrw]
  rw [intervalIntegral.integral_add (f := fun ξ : ℝ ↦
        w * (81 / 16 - e₀) * μ c (0, 0) +
        (w * (27 / 2 - e₁) * μ c (0, 0) + w * (81 / 16 - e₀) * μ c (1, 0)) * ξ +
        (w * (27 / 2) * μ c (0, 0) + w * (27 / 2 - e₁) * μ c (1, 0)) * ξ ^ 2 +
        (w * 6 * μ c (0, 0) + w * (27 / 2) * μ c (1, 0)) * ξ ^ 3 +
        (w * μ c (0, 0) + w * 6 * μ c (1, 0)) * ξ ^ 4)
      (g := fun ξ : ℝ ↦ (w * μ c (1, 0)) * ξ ^ 5) h4i
      ((continuous_const.mul (continuous_id'.pow 5)).intervalIntegrable _ _),
    h5, add_zero, int_unit_poly4]
  ring

/-- Concrete non-equilibrium 2D periodic $\mathcal{Q}^1$ (`k₁ = 1, k₂ = 1`) witness for
`IsAlgorithmPeriodic2DQkStep` with `imexOrder1Tableau`, `hx = hy = 1`, `dt = 40 / 1563`,
`α₀ = β₀ = γ₀ = κ = 1`, `z = 1`, `cB = 4`, `Dr = 1 / 3`, and active 2D generalized TVB minmod
limiters `applyTVBLimiter2DPeriodicQ1 0 1 1 1 1`:
1. Full satisfaction of `IsAlgorithmPeriodic2DQkStep` with non-constant $\mathcal{Q}^1$ data.
2. Strict thermal non-equilibrium `En (0, 0) (0, 0) ≠ (Tn (0, 0) (0, 0)) ^ 4` and nontrivial
   $\mathcal{Q}^1$ linear mode `En (0, 0) (1, 0) ≠ 0`.
3. Active TVB limiting: `Etilde 1 (0, 0) ≠ EtildeRaw 1 (0, 0)` and
   `EStage 1 (0, 0) ≠ ECorRaw 1 (0, 0)` while exact total-energy conservation holds. -/
theorem witness_algorithmPeriodic2DQ1_active_limiter :
    let lim := applyTVBLimiter2DPeriodicQ1 (Nx := 2) (Ny := 2) 0 1 1 1 1
    let xM : ℝ → ℝ → QkCellCoeff 1 1 := fun a₀ a₁ mn ↦
      if mn = (0, 0) then a₀ else if mn = (1, 0) then a₁ else 0
    let xG : ℝ → QkCellCoeff 1 1 × QkCellCoeff 1 1 := fun b₁ ↦
      (fun mn ↦ if mn = (1, 0) then b₁ else 0, 0)
    let z : ZMod 2 × ZMod 2 → ℝ := fun _ ↦ 1
    let cB : ZMod 2 × ZMod 2 → ℝ := fun _ ↦ 4
    let Dr : Fin 2 → ZMod 2 × ZMod 2 → ℝ × ℝ → ℝ := fun _ _ _ ↦ 1 / 3
    let En : ZMod 2 × ZMod 2 → QkCellCoeff 1 1 := fun _ ↦ xM 163 (1001 / 841)
    let Tn : ZMod 2 × ZMod 2 → QkCellCoeff 1 1 := fun _ ↦ xM 1 0
    let Enext : ZMod 2 × ZMod 2 → QkCellCoeff 1 1 := fun _ ↦ xM (325 / 2) 0
    let Tnext : ZMod 2 × ZMod 2 → QkCellCoeff 1 1 := fun _ ↦ xM (3 / 2) 1
    let EStage : Fin 2 → ZMod 2 × ZMod 2 → QkCellCoeff 1 1 :=
      fun i _ ↦ if i = 0 then xM 163 (1001 / 841) else xM (325 / 2) 0
    let BStage : Fin 2 → ZMod 2 × ZMod 2 → QkCellCoeff 1 1 :=
      fun i _ ↦ if i = 0 then xM 1 0 else xM (31 / 5) 0
    let TStage : Fin 2 → ZMod 2 × ZMod 2 → QkCellCoeff 1 1 :=
      fun i _ ↦ if i = 0 then xM 1 0 else xM (3 / 2) 1
    let QStage : Fin 2 → ZMod 2 × ZMod 2 → QkCellCoeff 1 1 :=
      fun i _ ↦ if i = 0 then xM 164 (1001 / 841) else xM 164 1
    let Etilde : Fin 2 → ZMod 2 × ZMod 2 → QkCellCoeff 1 1 :=
      fun i _ ↦ if i = 0 then xM 163 (1001 / 841) else xM (5201 / 32) 0
    let Btilde : Fin 2 → ZMod 2 × ZMod 2 → QkCellCoeff 1 1 :=
      fun i _ ↦ if i = 0 then xM 1 0 else xM 16 0
    let Ttilde : Fin 2 → ZMod 2 × ZMod 2 → QkCellCoeff 1 1 :=
      fun i _ ↦ if i = 0 then xM 1 0 else xM 2 0
    let EtildeRaw : Fin 2 → ZMod 2 × ZMod 2 → QkCellCoeff 1 1 :=
      fun i _ ↦ if i = 0 then xM 163 (1001 / 841) else xM (5201 / 32) (3163 / 3168)
    let BtildeRaw : Fin 2 → ZMod 2 × ZMod 2 → QkCellCoeff 1 1 :=
      fun i _ ↦ if i = 0 then xM 1 0 else xM 16 (5 / 99)
    let ECorRaw : Fin 2 → ZMod 2 × ZMod 2 → QkCellCoeff 1 1 :=
      fun i _ ↦ if i = 0 then xM 163 (1001 / 841) else xM (325 / 2) (3075 / 3008)
    let BCorRaw : Fin 2 → ZMod 2 × ZMod 2 → QkCellCoeff 1 1 :=
      fun i _ ↦ if i = 0 then xM 1 0 else xM (31 / 5) (72 / 5)
    let pStage : Fin 2 → ZMod 2 × ZMod 2 → QkCellCoeff 1 1 × QkCellCoeff 1 1 :=
      fun i _ ↦ if i = 0 then xG (6 * (1001 / 841)) else xG 0
    let qStage : Fin 2 → ZMod 2 × ZMod 2 → QkCellCoeff 1 1 × QkCellCoeff 1 1 :=
      fun _ _ ↦ xG 0
    let rStage : Fin 2 → ZMod 2 × ZMod 2 → QkCellCoeff 1 1 × QkCellCoeff 1 1 :=
      fun i _ ↦ if i = 0 then xG 0 else xG 6
    let wStage : Fin 2 → ZMod 2 × ZMod 2 → QkCellCoeff 1 1 × QkCellCoeff 1 1 :=
      fun i _ ↦ if i = 0 then xG (6 * (1001 / 841)) else xG 6
    let ptildeRaw : Fin 2 → ZMod 2 × ZMod 2 → QkCellCoeff 1 1 × QkCellCoeff 1 1 :=
      fun i _ ↦ if i = 0 then xG (6 * (1001 / 841)) else xG (6 * (3163 / 3168))
    let qtildeRaw : Fin 2 → ZMod 2 × ZMod 2 → QkCellCoeff 1 1 × QkCellCoeff 1 1 :=
      fun i _ ↦ if i = 0 then xG 0 else xG (6 * (5 / 99))
    let pCorRaw : Fin 2 → ZMod 2 × ZMod 2 → QkCellCoeff 1 1 × QkCellCoeff 1 1 :=
      fun i _ ↦ if i = 0 then xG (6 * (1001 / 841)) else xG (6 * (3075 / 3008))
    IsAlgorithmPeriodic2DQkStep imexOrder1Tableau 1 1 (40 / 1563) 1 1 1 1 z cB Dr
        lim lim lim lim En Tn Enext Tnext EStage BStage TStage QStage Etilde Btilde Ttilde
        EtildeRaw BtildeRaw ECorRaw BCorRaw pStage qStage rStage wStage ptildeRaw qtildeRaw
        pCorRaw ∧
      En (0, 0) (0, 0) ≠ (Tn (0, 0) (0, 0)) ^ 4 ∧
      En (0, 0) (1, 0) ≠ 0 ∧
      Etilde 1 (0, 0) ≠ EtildeRaw 1 (0, 0) ∧
      EStage 1 (0, 0) ≠ ECorRaw 1 (0, 0) ∧
      ∑ c : ZMod 2 × ZMod 2, (1 * 1 : ℝ) * (Enext c (0, 0) + Tnext c (0, 0)) =
        ∑ c : ZMod 2 × ZMod 2, (1 * 1 : ℝ) * (En c (0, 0) + Tn c (0, 0)) := by
  intro lim xM xG z cB Dr En Tn Enext Tnext EStage BStage TStage QStage Etilde Btilde Ttilde
    EtildeRaw BtildeRaw ECorRaw BCorRaw pStage qStage rStage wStage ptildeRaw qtildeRaw pCorRaw
  have hfilt : Finset.univ.filter (· < (1 : Fin 2)) = {(0 : Fin 2)} := by
    ext j; fin_cases j <;> simp
  have hexp0 : imexOrder1Tableau.explicit.matrix 1 0 = 1 := by
    rw [imexOrder1Tableau_def, ars111Tableau_explicit_matrix_one_zero]
  have himp0 : imexOrder1Tableau.implicit.matrix 1 0 = 0 := by
    rw [imexOrder1Tableau_def, ars111Tableau_implicit_matrix_one_zero]
  have haii : imexOrder1Tableau.implicit.matrix 1 1 = 1 := by
    rw [imexOrder1Tableau_def, ars111Tableau_implicit_matrix_one_one]
  have hB0 : ∀ ζ, l2InnerQk 1 1 (BStage 0) ζ = l2FourthPowPairingQk 1 1 Tn ζ := fun ζ ↦ by
    change l2InnerQk 1 1 (fun _ ↦ xModeQ1 1 0) ζ = l2FourthPowPairingQk 1 1 (fun _ ↦ xModeQ1 1 0) ζ
    rw [l2Inner_xModeQ1, l2FourthPowPairingQk]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [xModeQ1_eval, zero_mul, add_zero, one_pow, one_mul, zero_div]
    have hin : ∀ ξ : ℝ, (∫ η in (-1 / 2 : ℝ)..(1 / 2), evalLocalQk 1 1 (ζ c) (ξ, η)) =
        ζ c (0, 0) + ζ c (1, 0) * ξ := fun ξ ↦ by simpa using int_y_mul_eval_q1 1 (ζ c) ξ
    simp_rw [hin, int_unit_lin]
  have hQ0 : QStage 0 = fun c mn ↦ En c mn + Tn c mn := by
    ext c mn; change xM 164 (1001 / 841) mn = xM 163 (1001 / 841) mn + xM 1 0 mn
    dsimp [xM]; split_ifs <;> ring
  have hgradAll : ∀ j : Fin 2,
      (∀ υ, vecL2InnerQk 1 1 (pStage j) υ = ldgKPeriodic2DQk 1 1 (EStage j) υ) ∧
      (∀ ξ, vecL2InnerQk 1 1 (qStage j) ξ = ldgKPeriodic2DQk 1 1 (BStage j) ξ) ∧
      (∀ η, vecL2InnerQk 1 1 (rStage j) η = ldgKPeriodic2DQk 1 1 (TStage j) η) ∧
      (∀ η, vecL2InnerQk 1 1 (wStage j) η = ldgKPeriodic2DQk 1 1 (QStage j) η) := by
    intro j; fin_cases j <;> refine ⟨fun υ ↦ ?_, fun ξ ↦ ?_, fun η ↦ ?_, fun η ↦ ?_⟩
    · change vecL2InnerQk 1 1 (fun _ ↦ xGradQ1 _) υ = ldgKPeriodic2DQk 1 1 (fun _ ↦ xModeQ1 _ _) υ
      rw [vecL2Inner_xGradQ1, ldgKPeriodic2DQk_xModeQ1]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · change vecL2InnerQk 1 1 (fun _ ↦ xGradQ1 _) ξ = ldgKPeriodic2DQk 1 1 (fun _ ↦ xModeQ1 _ _) ξ
      rw [vecL2Inner_xGradQ1, ldgKPeriodic2DQk_xModeQ1]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · change vecL2InnerQk 1 1 (fun _ ↦ xGradQ1 _) η = ldgKPeriodic2DQk 1 1 (fun _ ↦ xModeQ1 _ _) η
      rw [vecL2Inner_xGradQ1, ldgKPeriodic2DQk_xModeQ1]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · change vecL2InnerQk 1 1 (fun _ ↦ xGradQ1 _) η = ldgKPeriodic2DQk 1 1 (fun _ ↦ xModeQ1 _ _) η
      rw [vecL2Inner_xGradQ1, ldgKPeriodic2DQk_xModeQ1]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · change vecL2InnerQk 1 1 (fun _ ↦ xGradQ1 _) υ = ldgKPeriodic2DQk 1 1 (fun _ ↦ xModeQ1 _ _) υ
      rw [vecL2Inner_xGradQ1, ldgKPeriodic2DQk_xModeQ1]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · change vecL2InnerQk 1 1 (fun _ ↦ xGradQ1 _) ξ = ldgKPeriodic2DQk 1 1 (fun _ ↦ xModeQ1 _ _) ξ
      rw [vecL2Inner_xGradQ1, ldgKPeriodic2DQk_xModeQ1]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · change vecL2InnerQk 1 1 (fun _ ↦ xGradQ1 _) η = ldgKPeriodic2DQk 1 1 (fun _ ↦ xModeQ1 _ _) η
      rw [vecL2Inner_xGradQ1, ldgKPeriodic2DQk_xModeQ1]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · change vecL2InnerQk 1 1 (fun _ ↦ xGradQ1 _) η = ldgKPeriodic2DQk 1 1 (fun _ ↦ xModeQ1 _ _) η
      rw [vecL2Inner_xGradQ1, ldgKPeriodic2DQk_xModeQ1]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hr0 : rStage 0 = 0 := by ext c mn <;> simp [rStage, xG]
  have hσ1 : algStageSigmaQk 1 1 z TStage Ttilde 1 = fun _ _ ↦ 1 / 8 := by
    ext c q
    change absorptionCrossSection 1 (evalLocalQk 1 1 (xModeQ1 2 0) q) = 1 / 8
    rw [xModeQ1_eval, absorptionCrossSection_def]; norm_num
  have hTt1 : ∀ ζ, l2InnerQk 1 1 (Ttilde 1) ζ = l2FourthRootPairingQk 1 1 (Btilde 1) ζ := by
    intro ζ
    change l2InnerQk 1 1 (fun _ ↦ xModeQ1 2 0) ζ =
      l2FourthRootPairingQk 1 1 (fun _ ↦ xModeQ1 16 0) ζ
    rw [l2Inner_xModeQ1, l2FourthRootPairingQk_def]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [xModeQ1_eval, zero_mul, add_zero, sixteen_rpow_quarter_alg, zero_div]
    simp_rw [int_y_mul_eval_q1 2 (ζ c)]
    have hxrw : ∀ ξ, 2 * (ζ c (0, 0) + ζ c (1, 0) * ξ) =
        2 * ζ c (0, 0) + (2 * ζ c (1, 0)) * ξ := fun _ ↦ by ring
    simp_rw [hxrw, int_unit_lin]
  have hT1eq : TStage 1 = fun c mn ↦ QStage 1 c mn - EStage 1 c mn := by
    ext c mn; change xM (3 / 2) 1 mn = xM 164 1 mn - xM (325 / 2) 0 mn
    dsimp [xM]; split_ifs <;> ring
  have hBCor1 : ∀ ζ, l2InnerQk 1 1 (BCorRaw 1) ζ = l2FourthPowPairingQk 1 1 (TStage 1) ζ := by
    intro ζ
    have hw := l2Pow4Diff_xModeQ1 (Nx := 2) (Ny := 2) 1 0 0 ζ
    rw [l2InnerQkWeightedDiffPow4_def] at hw
    simp only [xModeQ1_eval, zero_mul, add_zero, sub_zero, zero_div, one_mul] at hw
    change l2InnerQk 1 1 (fun _ ↦ xModeQ1 (31 / 5) (72 / 5)) ζ =
      l2FourthPowPairingQk 1 1 (fun _ ↦ xModeQ1 (3 / 2) 1) ζ
    rw [l2Inner_xModeQ1, l2FourthPowPairingQk]
    simp only [xModeQ1_eval, one_mul]
    rw [hw]; refine Finset.sum_congr rfl fun c _ ↦ by ring
  have hpredE_sum : ∀ μ, (1 / (40 / 1563 : ℝ)) *
      l2InnerQk 1 1 (fun c mn ↦ EtildeRaw 1 c mn - En c mn) μ =
      variationalPredictorRhsEQk imexOrder1Tableau 1 1 (ldgLPeriodic2DQk 1 1) 1
        (fun j ↦ periodic2DQkOpG 1 1 (Dr j) (pStage j)) (algStageSigmaQk 1 1 z TStage Ttilde)
        EStage BStage pStage 1 μ +
      imexOrder1Tableau.implicit.matrix 1 1 * (1 * ldgLPeriodic2DQk 1 1 (ptildeRaw 1) μ +
        l2InnerQkWeighted 1 1 (algStageSigmaQk 1 1 z TStage Ttilde 1)
          (fun c mn ↦ BtildeRaw 1 c mn - EtildeRaw 1 c mn) μ) := by
    intro μ
    rw [variationalPredictorRhsEQk_def, hfilt, Finset.sum_singleton, hexp0, himp0, haii,
      periodic2DQkOpG_def, hσ1, l2InnerQk_sub_left zero_lt_one zero_lt_one]
    have hdiff : (fun c mn ↦ BtildeRaw 1 c mn - EtildeRaw 1 c mn) =
        fun _ ↦ xModeQ1 (16 - 5201 / 32) (5 / 99 - 3163 / 3168) := by
      ext c mn; change xM 16 (5 / 99) mn - xM (5201 / 32) (3163 / 3168) mn = _
      dsimp [xM, xModeQ1]; split_ifs <;> ring
    rw [hdiff, l2Weighted_xModeQ1, show Dr 0 = fun _ _ ↦ (1 / 3 : ℝ) from rfl,
      ldgCPeriodic2DQk_const_dr]
    change (1 / (40 / 1563 : ℝ)) * (l2InnerQk 1 1 (fun _ ↦ xModeQ1 _ _) μ -
        l2InnerQk 1 1 (fun _ ↦ xModeQ1 _ _) μ) =
      1 * ((1 / 3 : ℝ) * ldgLPeriodic2DQk 1 1 (fun _ ↦ xGradQ1 _) μ -
        1 * ldgLPeriodic2DQk 1 1 (fun _ ↦ xGradQ1 _) μ) +
      0 * _ + 1 * (1 * ldgLPeriodic2DQk 1 1 (fun _ ↦ xGradQ1 _) μ + _)
    rw [ldgLPeriodic2DQk_xGradQ1, ldgLPeriodic2DQk_xGradQ1, l2Inner_xModeQ1, l2Inner_xModeQ1]
    simp only [zero_mul, one_mul, add_zero, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hpredB_sum : ∀ ν, (1 / (40 / 1563 : ℝ)) *
      l2InnerQk 1 1 (fun c mn ↦ BtildeRaw 1 c mn - BStage 0 c mn) ν =
      variationalPredictorRhsBQk imexOrder1Tableau 1 1 (ldgLPeriodic2DQk 1 1) 1
        (fun j ↦ periodic2DQkOpH 1 1 1 (TStage j) (rStage j)) cB EStage BStage qStage 1 ν +
      imexOrder1Tableau.implicit.matrix 1 1 * (1 * ldgLPeriodic2DQk 1 1 (qtildeRaw 1) ν +
        l2InnerQk 1 1 (fun c mn ↦ cB c * (EtildeRaw 1 c mn - BtildeRaw 1 c mn)) ν) := by
    intro ν
    rw [variationalPredictorRhsBQk_def, hfilt, Finset.sum_singleton, hexp0, himp0, haii,
      periodic2DQkOpH_def, hr0, ldgDPeriodic2DQk_zero_grad]
    simp only [show ∀ f : ZMod 2 × ZMod 2 → QkCellCoeff 1 1,
        (fun c mn ↦ cB c * f c mn) = fun c mn ↦ 4 * f c mn from fun _ ↦ rfl,
      l2InnerQk_smul_left zero_lt_one zero_lt_one, l2InnerQk_sub_left zero_lt_one zero_lt_one]
    change (1 / (40 / 1563 : ℝ)) * (l2InnerQk 1 1 (fun _ ↦ xModeQ1 _ _) ν -
        l2InnerQk 1 1 (fun _ ↦ xModeQ1 _ _) ν) =
      1 * (0 - 1 * ldgLPeriodic2DQk 1 1 (fun _ ↦ xGradQ1 _) ν) + 0 * _ +
      1 * (1 * ldgLPeriodic2DQk 1 1 (fun _ ↦ xGradQ1 _) ν + 4 *
        (l2InnerQk 1 1 (fun _ ↦ xModeQ1 _ _) ν - l2InnerQk 1 1 (fun _ ↦ xModeQ1 _ _) ν))
    simp only [ldgLPeriodic2DQk_xGradQ1, l2Inner_xModeQ1]
    simp only [neg_zero, zero_div, zero_mul, one_mul, Finset.sum_const_zero, sub_zero,
      zero_add, add_zero, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hQ_sum : ∀ φ, (1 / (40 / 1563 : ℝ)) *
      l2InnerQk 1 1 (fun c mn ↦ QStage 1 c mn - QStage 0 c mn) φ =
      variationalCorrectorRhsQQk imexOrder1Tableau (ldgLPeriodic2DQk 1 1) 1
        (fun j ↦ periodic2DQkOpE 1 1 1 (Dr j) (TStage j) (rStage j) (pStage j)) wStage 1 φ +
      imexOrder1Tableau.implicit.matrix 1 1 * (1 * ldgLPeriodic2DQk 1 1 (wStage 1) φ) := by
    intro φ
    rw [variationalCorrectorRhsQQk_def, hfilt, Finset.sum_singleton, hexp0, himp0, haii,
      periodic2DQkOpE_def, hr0, ldgFPeriodic2DQk_zero_grad,
      show Dr 0 = fun _ _ ↦ (1 / 3 : ℝ) from rfl, ldgCPeriodic2DQk_const_dr,
      l2InnerQk_sub_left zero_lt_one zero_lt_one]
    change (1 / (40 / 1563 : ℝ)) * (l2InnerQk 1 1 (fun _ ↦ xModeQ1 _ _) φ -
        l2InnerQk 1 1 (fun _ ↦ xModeQ1 _ _) φ) =
      1 * (0 + (1 / 3 : ℝ) * ldgLPeriodic2DQk 1 1 (fun _ ↦ xGradQ1 _) φ -
        1 * ldgLPeriodic2DQk 1 1 (fun _ ↦ xGradQ1 _) φ) +
      0 * _ + 1 * (1 * ldgLPeriodic2DQk 1 1 (fun _ ↦ xGradQ1 _) φ)
    rw [ldgLPeriodic2DQk_xGradQ1, ldgLPeriodic2DQk_xGradQ1, l2Inner_xModeQ1, l2Inner_xModeQ1]
    simp only [zero_mul, one_mul, zero_add, add_zero, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hECor_sum : ∀ μ, (1 / (40 / 1563 : ℝ)) *
      l2InnerQk 1 1 (fun c mn ↦ ECorRaw 1 c mn - En c mn) μ =
      variationalPredictorRhsEQk imexOrder1Tableau 1 1 (ldgLPeriodic2DQk 1 1) 1
        (fun j ↦ periodic2DQkOpG 1 1 (Dr j) (pStage j)) (algStageSigmaQk 1 1 z TStage Ttilde)
        EStage BStage pStage 1 μ +
      imexOrder1Tableau.implicit.matrix 1 1 * (1 * ldgLPeriodic2DQk 1 1 (pCorRaw 1) μ +
        l2InnerQkWeightedDiffPow4 1 1 (algStageSigmaQk 1 1 z TStage Ttilde 1)
          (TStage 1) (ECorRaw 1) μ) := by
    intro μ
    rw [variationalPredictorRhsEQk_def, hfilt, Finset.sum_singleton, hexp0, himp0, haii,
      periodic2DQkOpG_def, hσ1, show Dr 0 = fun _ _ ↦ (1 / 3 : ℝ) from rfl,
      ldgCPeriodic2DQk_const_dr, l2InnerQk_sub_left zero_lt_one zero_lt_one]
    change (1 / (40 / 1563 : ℝ)) * (l2InnerQk 1 1 (fun _ ↦ xModeQ1 _ _) μ -
        l2InnerQk 1 1 (fun _ ↦ xModeQ1 _ _) μ) =
      1 * ((1 / 3 : ℝ) * ldgLPeriodic2DQk 1 1 (fun _ ↦ xGradQ1 _) μ -
        1 * ldgLPeriodic2DQk 1 1 (fun _ ↦ xGradQ1 _) μ) + 0 * _ +
      1 * (1 * ldgLPeriodic2DQk 1 1 (fun _ ↦ xGradQ1 _) μ +
        l2InnerQkWeightedDiffPow4 1 1 (fun _ _ ↦ 1 / 8) (fun _ ↦ xModeQ1 (3 / 2) 1)
          (fun _ ↦ xModeQ1 (325 / 2) (3075 / 3008)) μ)
    rw [l2Pow4Diff_xModeQ1, ldgLPeriodic2DQk_xGradQ1, ldgLPeriodic2DQk_xGradQ1,
      l2Inner_xModeQ1, l2Inner_xModeQ1]
    simp only [zero_mul, one_mul, add_zero, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have halg : IsAlgorithmPeriodic2DQkStep imexOrder1Tableau 1 1 (40 / 1563) 1 1 1 1 z cB Dr
      lim lim lim lim En Tn Enext Tnext EStage BStage TStage QStage Etilde Btilde Ttilde
      EtildeRaw BtildeRaw ECorRaw BCorRaw pStage qStage rStage wStage ptildeRaw qtildeRaw
      pCorRaw := by
    rw [isAlgorithmPeriodic2DQkStep_iff]
    refine ⟨rfl, hB0, rfl, hQ0, hgradAll, ?_, rfl, rfl⟩
    intro i hi
    have hi1 : i = 1 := by fin_cases i <;> simp_all
    subst hi1
    refine ⟨hpredE_sum, hpredB_sum, fun υ ↦ ?_, fun ξ ↦ ?_,
      (applyTVB_xModeQ1_zero_slopes _ _).symm, (applyTVB_xModeQ1_zero_slopes _ _).symm, hTt1,
      hQ_sum, hECor_sum, fun υ ↦ ?_, (applyTVB_xModeQ1_zero_slopes _ _).symm, hT1eq, hBCor1,
      (applyTVB_xModeQ1_zero_slopes _ _).symm⟩
    · change vecL2InnerQk 1 1 (fun _ ↦ xGradQ1 _) υ = ldgKPeriodic2DQk 1 1 (fun _ ↦ xModeQ1 _ _) υ
      rw [vecL2Inner_xGradQ1, ldgKPeriodic2DQk_xModeQ1]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · change vecL2InnerQk 1 1 (fun _ ↦ xGradQ1 _) ξ = ldgKPeriodic2DQk 1 1 (fun _ ↦ xModeQ1 _ _) ξ
      rw [vecL2Inner_xGradQ1, ldgKPeriodic2DQk_xModeQ1]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · change vecL2InnerQk 1 1 (fun _ ↦ xGradQ1 _) υ = ldgKPeriodic2DQk 1 1 (fun _ ↦ xModeQ1 _ _) υ
      rw [vecL2Inner_xGradQ1, ldgKPeriodic2DQk_xModeQ1]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨halg, by norm_num [En, Tn, xM], by norm_num [En, xM], ?_, ?_,
    isAlgorithmPeriodic2DQkStep_total_energy_conserved Nat.one_pos imexOrder1Tableau
      one_pos one_pos (by norm_num) halg⟩
  · intro h; have h1 := congr_fun h (1, 0); revert h1; dsimp [Etilde, EtildeRaw, xM]; norm_num
  · intro h; have h1 := congr_fun h (1, 0); revert h1; dsimp [EStage, ECorRaw, xM]; norm_num

end GeneralQkAlgorithm

end Papers.arxiv_2401_15941
