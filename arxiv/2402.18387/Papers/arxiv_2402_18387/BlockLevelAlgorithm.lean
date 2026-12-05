module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nithin Babu, Christos Masouros,
   Constantinos B. Papadias, Yonina C. Eldar, "Precoding for Multi-Cell ISAC: from Coordinated
   Beamforming to Coordinated Multipoint and Bi-Static Sensing", arXiv:2402.18387 (v1),
   https://arxiv.org/abs/2402.18387. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2402_18387.BlockLevelPrecoding
public import Papers.arxiv_2402_18387.SystemModel

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FinCases
import Papers.arxiv_2402_18387.FisherInformation

/-!
# Algorithm 1 Monotonicity and Single-Cell CBF/CoMP Equivalence

This module formalizes the alternating optimization monotonicity of Algorithm 1 and the
single-cell (`J = 1`, `δ = 0`) equivalence between CBF-BLP `(P1)` and CoMP-BLP `(P2)` in
Section III of Nithin Babu, Christos Masouros, Constantinos B. Papadias, and Yonina C. Eldar,
*"Precoding for Multi-Cell ISAC: from Coordinated Beamforming to Coordinated Multipoint and
Bi-Static Sensing"* (`arXiv:2402.18387v1`), together with non-vacuity witnesses for `(P1)`,
`(P2)`, and Algorithm 1.

## Main declarations

- **Algorithm 1 Alternating Optimization Monotonicity**:
  `Papers.arxiv_2402_18387.IsAlgo1CompStep`, `Papers.arxiv_2402_18387.algo1Comp_step_le`,
  `Papers.arxiv_2402_18387.algo1Comp_monotone`,
  `Papers.arxiv_2402_18387.IsAlgo1CbfStep`, `Papers.arxiv_2402_18387.algo1Cbf_step_le`,
  `Papers.arxiv_2402_18387.algo1Cbf_max_update_le`,
  `Papers.arxiv_2402_18387.algo1Cbf_monotone`.
- **Single-Cell (`J = 1`, `δ = 0`) CBF/CoMP Equivalence**:
  `Papers.arxiv_2402_18387.compCellFim_one_cell`,
  `Papers.arxiv_2402_18387.compSinr_one_cell`,
  `Papers.arxiv_2402_18387.compPerBsPower_one_cell`,
  `Papers.arxiv_2402_18387.compP2Feasible_one_cell_iff_cbfP1Feasible`.
- **Non-Vacuity Witnesses**:
  `Papers.arxiv_2402_18387.blp_feasible_nonvacuous`,
  `Papers.arxiv_2402_18387.algo1_step_nonvacuous`.

## Source correspondence

- Algorithm 1: `IsAlgo1CompStep`, `algo1Comp_step_le`, `algo1Comp_monotone`,
  `IsAlgo1CbfStep`, `algo1Cbf_step_le`, `algo1Cbf_max_update_le`, `algo1Cbf_monotone`.
- Section III single-cell reduction (`J = 1`, `δ = 0`):
  `compP2Feasible_one_cell_iff_cbfP1Feasible`.
-/

@[expose] public section

open Finset Matrix
open scoped BigOperators ComplexConjugate ComplexOrder MatrixOrder

namespace Papers.arxiv_2402_18387

/-! ### 1. Algorithm 1: Alternating Optimization Objective Monotonicity -/

section AlgorithmOneMonotonicity

/-- One alternating optimization iteration `(P2.B) → (P2.A)` in Algorithm 1 (CoMP mode) over
the iterate tuple `(Icomp, W, t, f, γ)`. -/
def IsAlgo1CompStep {J K Nrx Ntx : ℕ} (L : ℕ) (ch : CompChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v : Fin J → Fin J → Fin Ntx → ℂ) (vdot : Fin J → Fin Ntx → ℂ) (δ P_t ρ nfR nfC : ℝ)
    (Icomp₁ : ℝ) (W₁ : Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ)
    (t₁ : Fin J → Fin 3 → ℝ) (f₁ γ₁ : ℝ)
    (Icomp₂ : ℝ) (W₂ : Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ)
    (t₂ : Fin J → Fin 3 → ℝ) (f₂ γ₂ : ℝ) : Prop :=
  0 ≤ γ₁ ∧
  CompP2ASdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot δ P_t Icomp₁ W₁ t₁ f₁ γ₁ ∧
  0 ≤ γ₂ ∧
  CompP2ASdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot δ P_t Icomp₂ W₂ t₂ f₂ γ₂ ∧
  ∃ (W_B : Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ) (t_B : Fin J → Fin 3 → ℝ),
    CompP2BSdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot δ P_t f₁ γ₁ W_B t_B Icomp₂ ∧
    (∀ W' t' I', CompP2BSdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot δ P_t f₁ γ₁
      W' t' I' → Icomp₂ ≤ I') ∧
    (∀ W' t' f' γ', CompP2ASdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot δ P_t Icomp₂
      W' t' f' γ' → compBlpObjective ρ nfR nfC f' γ' ≤ compBlpObjective ρ nfR nfC f₂ γ₂)

theorem IsAlgo1CompStep_def {J K Nrx Ntx : ℕ} (L : ℕ) (ch : CompChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v : Fin J → Fin J → Fin Ntx → ℂ) (vdot : Fin J → Fin Ntx → ℂ) (δ P_t ρ nfR nfC : ℝ)
    (Icomp₁ : ℝ) (W₁ : Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ)
    (t₁ : Fin J → Fin 3 → ℝ) (f₁ γ₁ : ℝ)
    (Icomp₂ : ℝ) (W₂ : Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ)
    (t₂ : Fin J → Fin 3 → ℝ) (f₂ γ₂ : ℝ) :
    IsAlgo1CompStep L ch σRSq α a adot v vdot δ P_t ρ nfR nfC
        Icomp₁ W₁ t₁ f₁ γ₁ Icomp₂ W₂ t₂ f₂ γ₂ =
      (0 ≤ γ₁ ∧
        CompP2ASdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot δ P_t Icomp₁ W₁ t₁ f₁ γ₁ ∧
        0 ≤ γ₂ ∧
        CompP2ASdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot δ P_t Icomp₂ W₂ t₂ f₂ γ₂ ∧
        ∃ (W_B : Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ)
          (t_B : Fin J → Fin 3 → ℝ),
          CompP2BSdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot δ P_t f₁ γ₁ W_B t_B Icomp₂ ∧
          (∀ W' t' I', CompP2BSdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot δ P_t f₁ γ₁
            W' t' I' → Icomp₂ ≤ I') ∧
          (∀ W' t' f' γ', CompP2ASdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot δ P_t Icomp₂
            W' t' f' γ' → compBlpObjective ρ nfR nfC f' γ' ≤ compBlpObjective ρ nfR nfC f₂ γ₂)) :=
  rfl

/-- Single-step objective improvement and interference reduction in Algorithm 1 (CoMP mode). -/
theorem algo1Comp_step_le {J K Nrx Ntx L : ℕ} {ch : CompChannel J K Ntx} {σRSq : ℝ}
    {α : Fin J → Fin J → ℂ} {a adot : Fin J → Fin Nrx → ℂ}
    {v : Fin J → Fin J → Fin Ntx → ℂ} {vdot : Fin J → Fin Ntx → ℂ} {δ P_t ρ nfR nfC : ℝ}
    {Icomp₁ : ℝ} {W₁ : Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ}
    {t₁ : Fin J → Fin 3 → ℝ} {f₁ γ₁ : ℝ}
    {Icomp₂ : ℝ} {W₂ : Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ}
    {t₂ : Fin J → Fin 3 → ℝ} {f₂ γ₂ : ℝ}
    (hstep : IsAlgo1CompStep L ch σRSq α a adot v vdot δ P_t ρ nfR nfC
      Icomp₁ W₁ t₁ f₁ γ₁ Icomp₂ W₂ t₂ f₂ γ₂) :
    Icomp₂ ≤ Icomp₁ ∧
      compBlpObjective ρ nfR nfC f₁ γ₁ ≤ compBlpObjective ρ nfR nfC f₂ γ₂ := by
  rcases hstep with
    ⟨hγ₁, hfeas₁, _, _, W_B, t_B, ⟨hPsd, hSchur, hCrbs, hSig, hInterf, hPow⟩, hB_opt, hA_opt⟩
  have hI_le : Icomp₂ ≤ Icomp₁ := hB_opt W₁ t₁ Icomp₁ hfeas₁
  refine ⟨hI_le, hA_opt W_B t_B f₁ γ₁ ⟨hPsd, hSchur, hCrbs, fun k ↦ ?_, hInterf, hPow⟩⟩
  have hmul := mul_le_mul_of_nonneg_left hI_le hγ₁; linarith [hSig k]

/-- **Algorithm 1 Monotonicity (CoMP-BLP mode)**: along any trajectory of alternating `(P2.B)`
and `(P2.A)` solves, the CoMP-BLP objective `compBlpObjective` is monotone non-decreasing. -/
theorem algo1Comp_monotone {J K Nrx Ntx : ℕ} (L : ℕ) (ch : CompChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v : Fin J → Fin J → Fin Ntx → ℂ) (vdot : Fin J → Fin Ntx → ℂ) (δ P_t ρ nfR nfC : ℝ)
    (Icomp : ℕ → ℝ) (W : ℕ → Fin (J * K) → Matrix (Fin (J * Ntx)) (Fin (J * Ntx)) ℂ)
    (t : ℕ → Fin J → Fin 3 → ℝ) (f γ : ℕ → ℝ)
    (hseq : ∀ n : ℕ, IsAlgo1CompStep L ch σRSq α a adot v vdot δ P_t ρ nfR nfC
      (Icomp n) (W n) (t n) (f n) (γ n)
      (Icomp (n + 1)) (W (n + 1)) (t (n + 1)) (f (n + 1)) (γ (n + 1))) :
    Monotone (fun n : ℕ ↦ compBlpObjective ρ nfR nfC (f n) (γ n)) :=
  monotone_nat_of_le_succ fun n ↦ (algo1Comp_step_le (hseq n)).2

/-- One alternating optimization iteration `(P1.B) → (P1.A)` for BS `m` in Algorithm 1
(CBF-BLP mode) over the iterate tuple `(P_leak, Iintra, Iinter, W, t, γ)`. -/
def IsAlgo1CbfStep {J K Nrx Ntx : ℕ} (L : ℕ) (ch : CbfChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v vdot : Fin J → Fin J → Fin Ntx → ℂ) (m : Fin J)
    (Wother : Fin J → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ) (δ P_t ρ nfR nfC : ℝ)
    (P_leak₁ Iintra₁ Iinter₁ : ℝ) (W₁ : Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (t₁ : Fin 3 → ℝ) (γ₁ : ℝ)
    (P_leak₂ Iintra₂ Iinter₂ : ℝ) (W₂ : Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (t₂ : Fin 3 → ℝ) (γ₂ : ℝ) : Prop :=
  0 ≤ γ₁ ∧
  CbfP1ASdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
    δ P_leak₁ P_t Iintra₁ Iinter₁ W₁ t₁ γ₁ ∧
  0 ≤ γ₂ ∧
  CbfP1ASdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
    δ P_leak₂ P_t Iintra₂ Iinter₂ W₂ t₂ γ₂ ∧
  ∃ (W_B : Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ) (Iinter_m : ℝ),
    CbfP1BSdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
      δ P_t Iinter₁ t₁ γ₁ W_B P_leak₂ Iintra₂ Iinter_m ∧
    Iinter_m ≤ Iinter₂ ∧ Iinter₂ ≤ Iinter₁ ∧
    (∀ W' t' γ', CbfP1ASdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
      δ P_leak₂ P_t Iintra₂ Iinter₂ W' t' γ' →
      cbfBlpObjective ρ nfR nfC (t' 0) γ' ≤ cbfBlpObjective ρ nfR nfC (t₂ 0) γ₂)

theorem IsAlgo1CbfStep_def {J K Nrx Ntx : ℕ} (L : ℕ) (ch : CbfChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v vdot : Fin J → Fin J → Fin Ntx → ℂ) (m : Fin J)
    (Wother : Fin J → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ) (δ P_t ρ nfR nfC : ℝ)
    (P_leak₁ Iintra₁ Iinter₁ : ℝ) (W₁ : Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (t₁ : Fin 3 → ℝ) (γ₁ : ℝ)
    (P_leak₂ Iintra₂ Iinter₂ : ℝ) (W₂ : Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (t₂ : Fin 3 → ℝ) (γ₂ : ℝ) :
    IsAlgo1CbfStep L ch σRSq α a adot v vdot m Wother δ P_t ρ nfR nfC
        P_leak₁ Iintra₁ Iinter₁ W₁ t₁ γ₁ P_leak₂ Iintra₂ Iinter₂ W₂ t₂ γ₂ =
      (0 ≤ γ₁ ∧
        CbfP1ASdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
          δ P_leak₁ P_t Iintra₁ Iinter₁ W₁ t₁ γ₁ ∧
        0 ≤ γ₂ ∧
        CbfP1ASdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
          δ P_leak₂ P_t Iintra₂ Iinter₂ W₂ t₂ γ₂ ∧
        ∃ (W_B : Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ) (Iinter_m : ℝ),
          CbfP1BSdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
            δ P_t Iinter₁ t₁ γ₁ W_B P_leak₂ Iintra₂ Iinter_m ∧
          Iinter_m ≤ Iinter₂ ∧ Iinter₂ ≤ Iinter₁ ∧
          (∀ W' t' γ', CbfP1ASdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
            δ P_leak₂ P_t Iintra₂ Iinter₂ W' t' γ' →
            cbfBlpObjective ρ nfR nfC (t' 0) γ' ≤ cbfBlpObjective ρ nfR nfC (t₂ 0) γ₂)) := rfl

/-- Single-step objective improvement in Algorithm 1 (CBF-BLP mode). -/
theorem algo1Cbf_step_le {J K Nrx Ntx L : ℕ} {ch : CbfChannel J K Ntx} {σRSq : ℝ}
    {α : Fin J → Fin J → ℂ} {a adot : Fin J → Fin Nrx → ℂ}
    {v vdot : Fin J → Fin J → Fin Ntx → ℂ} {m : Fin J}
    {Wother : Fin J → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ} {δ P_t ρ nfR nfC : ℝ}
    {P_leak₁ Iintra₁ Iinter₁ : ℝ} {W₁ : Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ}
    {t₁ : Fin 3 → ℝ} {γ₁ : ℝ}
    {P_leak₂ Iintra₂ Iinter₂ : ℝ} {W₂ : Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ}
    {t₂ : Fin 3 → ℝ} {γ₂ : ℝ}
    (hstep : IsAlgo1CbfStep L ch σRSq α a adot v vdot m Wother δ P_t ρ nfR nfC
      P_leak₁ Iintra₁ Iinter₁ W₁ t₁ γ₁ P_leak₂ Iintra₂ Iinter₂ W₂ t₂ γ₂) :
    cbfBlpObjective ρ nfR nfC (t₁ 0) γ₁ ≤ cbfBlpObjective ρ nfR nfC (t₂ 0) γ₂ := by
  rcases hstep with ⟨hγ₁, _, _, _, W_B, Iinter_m,
    ⟨hPsd, hSchur, hSig, hInter, _, hLeak, hPow, hIntra⟩, hm_le, hI_le, hA_opt⟩
  have hJ_nonneg : (0 : ℝ) ≤ (J : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (Fin.pos m)
    linarith
  refine hA_opt W_B t₁ γ₁ ⟨hPsd, hSchur, hLeak, hPow, hIntra, fun n hnm k ↦ ?_, fun k ↦ ?_⟩
  · exact (hInter n hnm k).trans (div_le_div_of_nonneg_right hm_le hJ_nonneg)
  · have hmul := mul_le_mul_of_nonneg_left hI_le hγ₁; linarith [hSig k]

/-- Algorithm 1 CBF max-update rule: setting `Iinter₂ = max_{m} Iinter_m(m)` satisfies both the
per-cell upper bound `Iinter_m(m) ≤ Iinter₂` and `Iinter₂ ≤ Iinter₁` whenever every `(P1.B)` solve
satisfies `Iinter_m(m) ≤ Iinter₁`. -/
theorem algo1Cbf_max_update_le {J K Nrx Ntx L : ℕ} [NeZero J] {ch : CbfChannel J K Ntx}
    {σRSq : ℝ} {α : Fin J → Fin J → ℂ} {a adot : Fin J → Fin Nrx → ℂ}
    {v vdot : Fin J → Fin J → Fin Ntx → ℂ}
    {Wother : Fin J → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ} {δ P_t Iinter₁ : ℝ}
    {t₁ : Fin J → Fin 3 → ℝ} {γ₁ : Fin J → ℝ}
    {W_B : Fin J → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ}
    {P_leak₂ Iintra₂ Iinter_m : Fin J → ℝ}
    (hB : ∀ m : Fin J, CbfP1BSdrFeasible J K Nrx Ntx L ch σRSq α a adot v vdot m Wother
      δ P_t Iinter₁ (t₁ m) (γ₁ m) (W_B m) (P_leak₂ m) (Iintra₂ m) (Iinter_m m)) :
    let Iinter₂ := Finset.univ.sup' Finset.univ_nonempty Iinter_m
    (∀ m : Fin J, Iinter_m m ≤ Iinter₂) ∧ Iinter₂ ≤ Iinter₁ := by
  intro Iinter₂
  refine ⟨fun m ↦ Finset.le_sup' Iinter_m (Finset.mem_univ m),
    Finset.sup'_le Finset.univ_nonempty Iinter_m fun m _ ↦ ?_⟩
  exact (hB m).2.2.2.2.1

/-- **Algorithm 1 Monotonicity (CBF-BLP mode)**: along any trajectory of alternating `(P1.B)`
and `(P1.A)` solves, the CBF-BLP objective `cbfBlpObjective` is monotone non-decreasing. -/
theorem algo1Cbf_monotone {J K Nrx Ntx : ℕ} (L : ℕ) (ch : CbfChannel J K Ntx) (σRSq : ℝ)
    (α : Fin J → Fin J → ℂ) (a adot : Fin J → Fin Nrx → ℂ)
    (v vdot : Fin J → Fin J → Fin Ntx → ℂ) (m : Fin J)
    (Wother : Fin J → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ) (δ P_t ρ nfR nfC : ℝ)
    (P_leak Iintra Iinter : ℕ → ℝ) (W : ℕ → Fin K → Matrix (Fin Ntx) (Fin Ntx) ℂ)
    (t : ℕ → Fin 3 → ℝ) (γ : ℕ → ℝ)
    (hseq : ∀ n : ℕ, IsAlgo1CbfStep L ch σRSq α a adot v vdot m Wother δ P_t ρ nfR nfC
      (P_leak n) (Iintra n) (Iinter n) (W n) (t n) (γ n)
      (P_leak (n + 1)) (Iintra (n + 1)) (Iinter (n + 1)) (W (n + 1)) (t (n + 1)) (γ (n + 1))) :
    Monotone (fun n : ℕ ↦ cbfBlpObjective ρ nfR nfC (t n 0) (γ n)) :=
  monotone_nat_of_le_succ fun n ↦ algo1Cbf_step_le (hseq n)

end AlgorithmOneMonotonicity

/-! ### 2. Single-Cell (`J = 1`, `δ = 0`) Equivalence of `(P1)` and `(P2)` -/

section OneCellEquivalence

private lemma zeroPadVec_one_cell (Ntx : ℕ) (u : Fin Ntx → ℂ) (i : Fin (1 * Ntx)) :
    zeroPadVec 1 Ntx 0 u i = u (finCongr (one_mul Ntx) i) := by
  have hi : i.divNat = 0 := Fin.eq_zero _
  have hmod : i.modNat = finCongr (one_mul Ntx) i := by
    ext; simp [Fin.modNat, Nat.mod_eq_of_lt (by simpa using i.isLt)]
  simp [zeroPadVec_def, hi, hmod]

private lemma compTxCov_one_cell {K Ntx : ℕ} (bfCbf : CbfBeamformer 1 K Ntx) :
    let eIdx : Fin (1 * Ntx) ≃ Fin Ntx := finCongr (one_mul Ntx)
    let eK : Fin (1 * K) ≃ Fin K := finCongr (one_mul K)
    let bfComp : CompBeamformer 1 K Ntx :=
      ⟨fun k ↦ WithLp.toLp 2 (fun i ↦ bfCbf.w 0 (eK k) (eIdx i))⟩
    compTxCov bfComp = (cbfTxCov bfCbf 0).submatrix eIdx eIdx := by
  intro eIdx eK bfComp
  ext i j
  simp only [compTxCov_def, compUserCov_def, Matrix.sum_apply, vecMulVec_apply, Pi.star_apply,
    Matrix.submatrix_apply, cbfTxCov_def, cbfUserCov_def]
  exact eK.sum_comp (fun k ↦ bfCbf.w 0 k (eIdx i) * star (bfCbf.w 0 k (eIdx j)))

/-- Single-cell (`J = 1`) coincidence of `compCellFim` and `cbfCellFim` for lifted beamformers. -/
theorem compCellFim_one_cell {K Nrx Ntx L : ℕ} (σRSq : ℝ)
    (α : Fin 1 → Fin 1 → ℂ) (a adot : Fin 1 → Fin Nrx → ℂ)
    (vCbf vdotCbf : Fin 1 → Fin 1 → Fin Ntx → ℂ) (bfCbf : CbfBeamformer 1 K Ntx)
    (m : Fin 1) :
    let eIdx : Fin (1 * Ntx) ≃ Fin Ntx := finCongr (one_mul Ntx)
    let eK : Fin (1 * K) ≃ Fin K := finCongr (one_mul K)
    let bfComp : CompBeamformer 1 K Ntx :=
      ⟨fun k ↦ WithLp.toLp 2 (fun i ↦ bfCbf.w 0 (eK k) (eIdx i))⟩
    let vdotComp : Fin 1 → Fin Ntx → ℂ := fun n ↦ vdotCbf n n
    compCellFim 1 Nrx Ntx L σRSq α a adot vCbf vdotComp (compTxCov bfComp) m =
      cbfCellFim 1 Nrx Ntx L σRSq α a adot vCbf vdotCbf m
        (fun n ↦ cbfTxCov bfCbf n) (cbfTxCov bfCbf m) := by
  intro eIdx eK bfComp vdotComp
  obtain rfl : m = 0 := Fin.eq_zero m
  have hem : Finset.univ.erase (0 : Fin 1) = ∅ := by
    ext x; simp [Fin.eq_zero x]
  have hQuad (u₁ u₂ : Fin Ntx → ℂ) :
      conjQuadForm (zeroPadVec 1 Ntx 0 u₁)
        (blockSelect 1 Ntx 0 * entryConj (compTxCov bfComp) * (blockSelect 1 Ntx 0)ᴴ)
        (zeroPadVec 1 Ntx 0 u₂) =
      conjQuadForm u₁ (entryConj (cbfTxCov bfCbf 0)) u₂ := by
    rw [blockSelect_one_cell, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    simp_rw [conjQuadForm_eq_sum, zeroPadVec_one_cell, entryConj_apply]
    have htx : ∀ i j : Fin (1 * Ntx),
        compTxCov bfComp i j = cbfTxCov bfCbf 0 (eIdx i) (eIdx j) := by
      intro i j; rw [compTxCov_one_cell]; rfl
    calc ∑ i : Fin (1 * Ntx), ∑ j : Fin (1 * Ntx),
          star (u₁ (eIdx i)) * star (compTxCov bfComp i j) * u₂ (eIdx j)
        = ∑ i : Fin (1 * Ntx), ∑ j : Fin (1 * Ntx),
            star (u₁ (eIdx i)) * star (cbfTxCov bfCbf 0 (eIdx i) (eIdx j)) *
              u₂ (eIdx j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [htx i j]
      _ = ∑ i : Fin (1 * Ntx), ∑ j : Fin Ntx,
            star (u₁ (eIdx i)) * star (cbfTxCov bfCbf 0 (eIdx i) j) * u₂ j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact eIdx.sum_comp
            (fun j ↦ star (u₁ (eIdx i)) * star (cbfTxCov bfCbf 0 (eIdx i) j) * u₂ j)
      _ = ∑ i : Fin Ntx, ∑ j : Fin Ntx,
            star (u₁ i) * star (cbfTxCov bfCbf 0 i j) * u₂ j :=
          eIdx.sum_comp
            (fun i ↦ ∑ j : Fin Ntx, star (u₁ i) * star (cbfTxCov bfCbf 0 i j) * u₂ j)
  rw [compCellFim_def, compFimOfCov_def, cbfCellFim_def, cbfFimOfCov_def]
  rw [cbfNoiseCov_one_cell]
  dsimp only [vdotComp]
  simp only [hem, Finset.sum_empty, mul_zero, add_zero]
  rw [hQuad (vCbf 0 0) (vCbf 0 0), hQuad (vCbf 0 0) (vdotCbf 0 0),
    hQuad (vdotCbf 0 0) (vCbf 0 0), hQuad (vdotCbf 0 0) (vdotCbf 0 0)]
  congr 1 <;> ring

/-- Single-cell (`J = 1`) coincidence of `compSinr` and `cbfSinr` under index lifting. -/
theorem compSinr_one_cell {K Ntx : ℕ} (chCbf : CbfChannel 1 K Ntx) (bfCbf : CbfBeamformer 1 K Ntx)
    (k : Fin (1 * K)) (e : EuclideanSpace ℂ (Fin Ntx)) :
    let eIdx : Fin (1 * Ntx) ≃ Fin Ntx := finCongr (one_mul Ntx)
    let eK : Fin (1 * K) ≃ Fin K := finCongr (one_mul K)
    let chComp : CompChannel 1 K Ntx :=
      ⟨fun k' ↦ WithLp.toLp 2 (fun i ↦ chCbf.h 0 0 (eK k') (eIdx i)), chCbf.sigmaCSq⟩
    let bfComp : CompBeamformer 1 K Ntx :=
      ⟨fun k' ↦ WithLp.toLp 2 (fun i ↦ bfCbf.w 0 (eK k') (eIdx i))⟩
    compSinr chComp bfComp k (WithLp.toLp 2 (fun i ↦ e (eIdx i))) =
      cbfSinr chCbf bfCbf 0 (eK k) e := by
  intro eIdx eK chComp bfComp
  have hmul (l : Fin (1 * K)) :
      vecTransposeMul (chComp.h k + WithLp.toLp 2 (fun i ↦ e (eIdx i))) (bfComp.w l) =
        vecTransposeMul (chCbf.h 0 0 (eK k) + e) (bfCbf.w 0 (eK l)) := by
    simp only [vecTransposeMul_def, PiLp.add_apply, chComp, bfComp]
    exact eIdx.sum_comp (fun i ↦ (chCbf.h 0 0 (eK k) i + e i) * bfCbf.w 0 (eK l) i)
  have hinterf :
      (∑ l ∈ Finset.univ.erase k,
        ‖vecTransposeMul (chComp.h k + WithLp.toLp 2 (fun i ↦ e (eIdx i))) (bfComp.w l)‖ ^ 2) =
      cbfIntraInterf chCbf bfCbf 0 (eK k) e := by
    simp_rw [hmul]
    rw [cbfIntraInterf_def]
    have h1 : (∑ l ∈ Finset.univ.erase k,
          ‖vecTransposeMul (chCbf.h 0 0 (eK k) + e) (bfCbf.w 0 (eK l))‖ ^ 2) =
        (∑ l : Fin (1 * K),
          ‖vecTransposeMul (chCbf.h 0 0 (eK k) + e) (bfCbf.w 0 (eK l))‖ ^ 2) -
        ‖vecTransposeMul (chCbf.h 0 0 (eK k) + e) (bfCbf.w 0 (eK k))‖ ^ 2 := by
      rw [← Finset.sum_erase_add Finset.univ
        (fun l ↦ ‖vecTransposeMul (chCbf.h 0 0 (eK k) + e) (bfCbf.w 0 (eK l))‖ ^ 2)
        (Finset.mem_univ k), add_sub_cancel_right]
    have h2 : (∑ l ∈ Finset.univ.erase (eK k),
          ‖vecTransposeMul (chCbf.h 0 0 (eK k) + e) (bfCbf.w 0 l)‖ ^ 2) =
        (∑ l : Fin K,
          ‖vecTransposeMul (chCbf.h 0 0 (eK k) + e) (bfCbf.w 0 l)‖ ^ 2) -
        ‖vecTransposeMul (chCbf.h 0 0 (eK k) + e) (bfCbf.w 0 (eK k))‖ ^ 2 := by
      rw [← Finset.sum_erase_add Finset.univ
        (fun l ↦ ‖vecTransposeMul (chCbf.h 0 0 (eK k) + e) (bfCbf.w 0 l)‖ ^ 2)
        (Finset.mem_univ (eK k)), add_sub_cancel_right]
    rw [h1, h2,
      eK.sum_comp (fun l ↦ ‖vecTransposeMul (chCbf.h 0 0 (eK k) + e) (bfCbf.w 0 l)‖ ^ 2)]
  rw [compSinr_def, cbfSinr_def, hmul k, hinterf, cbfInterInterf_one_cell, add_zero]

/-- Single-cell (`J = 1`) coincidence of `compPerBsPower` and total CBF BS power. -/
theorem compPerBsPower_one_cell {K Ntx : ℕ} (bfCbf : CbfBeamformer 1 K Ntx) (m : Fin 1) :
    let eIdx : Fin (1 * Ntx) ≃ Fin Ntx := finCongr (one_mul Ntx)
    let eK : Fin (1 * K) ≃ Fin K := finCongr (one_mul K)
    let bfComp : CompBeamformer 1 K Ntx :=
      ⟨fun k ↦ WithLp.toLp 2 (fun i ↦ bfCbf.w 0 (eK k) (eIdx i))⟩
    compPerBsPower 1 K Ntx m (compUserCov bfComp) =
      ∑ k : Fin K, Complex.re ((cbfUserCov bfCbf 0 k).trace) := by
  intro eIdx eK bfComp
  rw [compPerBsPower_def, blockSelect_one_cell, Matrix.conjTranspose_one]
  simp_rw [Matrix.one_mul, Matrix.mul_one]
  have htr (k : Fin (1 * K)) :
      Complex.re ((compUserCov bfComp k).trace) =
        Complex.re ((cbfUserCov bfCbf 0 (eK k)).trace) := by
    simp only [compUserCov_def, cbfUserCov_def, Matrix.trace, Matrix.diag, vecMulVec_apply,
      Pi.star_apply, Complex.re_sum, bfComp]
    exact eIdx.sum_comp (fun i ↦ Complex.re (bfCbf.w 0 (eK k) i * star (bfCbf.w 0 (eK k) i)))
  simp_rw [htr]
  exact eK.sum_comp (fun k ↦ Complex.re ((cbfUserCov bfCbf 0 k).trace))

/-- Single-cell (`J = 1`, `δ = 0`) equivalence between CBF-BLP `(P1)` and CoMP-BLP `(P2)`
(Section III remark matching Eq. (18) of Liu et al.). -/
theorem compP2Feasible_one_cell_iff_cbfP1Feasible {K Nrx Ntx L : ℕ}
    (chCbf : CbfChannel 1 K Ntx) (σRSq : ℝ) (α : Fin 1 → Fin 1 → ℂ)
    (a adot : Fin 1 → Fin Nrx → ℂ) (vCbf vdotCbf : Fin 1 → Fin 1 → Fin Ntx → ℂ)
    (P_leak P_t : ℝ) (bfCbf : CbfBeamformer 1 K Ntx) (t : Fin 1 → Fin 3 → ℝ) (f γ : ℝ)
    (hLeak : cbfInterCellLeakage (vCbf 0 0) (cbfTxCov bfCbf 0) ≤ P_leak)
    (hf : t 0 0 ≤ f) :
    let eIdx : Fin (1 * Ntx) ≃ Fin Ntx := finCongr (one_mul Ntx)
    let eK : Fin (1 * K) ≃ Fin K := finCongr (one_mul K)
    let chComp : CompChannel 1 K Ntx :=
      ⟨fun k ↦ WithLp.toLp 2 (fun i ↦ chCbf.h 0 0 (eK k) (eIdx i)), chCbf.sigmaCSq⟩
    let bfComp : CompBeamformer 1 K Ntx :=
      ⟨fun k ↦ WithLp.toLp 2 (fun i ↦ bfCbf.w 0 (eK k) (eIdx i))⟩
    let vdotComp : Fin 1 → Fin Ntx → ℂ := fun m ↦ vdotCbf m m
    CbfP1Feasible 1 K Nrx Ntx L chCbf σRSq α a adot vCbf vdotCbf 0 P_leak P_t bfCbf t γ ↔
      CompP2Feasible 1 K Nrx Ntx L chComp σRSq α a adot vCbf vdotComp 0 P_t bfComp t f γ := by
  intro eIdx eK chComp bfComp vdotComp
  have hFim (m : Fin 1) :
      compCellFim 1 Nrx Ntx L σRSq α a adot vCbf vdotComp (compTxCov bfComp) m =
        cbfCellFim 1 Nrx Ntx L σRSq α a adot vCbf vdotCbf m
          (fun n ↦ cbfTxCov bfCbf n) (cbfTxCov bfCbf m) :=
    compCellFim_one_cell σRSq α a adot vCbf vdotCbf bfCbf m
  have hSinr0 (k : Fin (1 * K)) :
      compSinr chComp bfComp k 0 = cbfSinr chCbf bfCbf 0 (eK k) 0 := by
    have h := compSinr_one_cell chCbf bfCbf k 0
    have h0 : WithLp.toLp 2 (fun i ↦ (0 : EuclideanSpace ℂ (Fin Ntx)) (eIdx i)) = 0 := by
      ext i; simp
    dsimp only at h
    rw [h0] at h
    exact h
  constructor
  · rintro ⟨hSchur, _, hSinr, hPow⟩
    refine ⟨fun m l ↦ ?_, fun m ↦ ?_, fun k e he ↦ ?_, fun m ↦ ?_⟩
    · rw [hFim m]; exact hSchur m l
    · obtain rfl : m = 0 := Fin.eq_zero m; exact hf
    · obtain rfl : e = 0 := norm_le_zero_iff.mp
        (by simpa using (mem_compCsiBall_iff_norm_le le_rfl).mp he)
      rw [hSinr0 k]
      exact hSinr 0 (eK k) 0 (zero_mem_csiBall Ntx 0)
    · rw [compPerBsPower_one_cell bfCbf m]; exact hPow 0
  · rintro ⟨hSchur, _, hSinr, hPow⟩
    refine ⟨fun m l ↦ ?_, fun m n ↦ ?_, fun m k e he ↦ ?_, fun m ↦ ?_⟩
    · rw [← hFim m]; exact hSchur m l
    · obtain rfl : m = 0 := Fin.eq_zero m
      obtain rfl : n = 0 := Fin.eq_zero n
      exact hLeak
    · obtain rfl : m = 0 := Fin.eq_zero m
      obtain rfl : e = 0 := norm_le_zero_iff.mp
        ((mem_csiBall_iff_norm_le le_rfl).mp ((cbfCsiBall_def Ntx 0).symm ▸ he))
      have h := hSinr (eK.symm k) 0 (zero_mem_compCsiBall 1 Ntx 0)
      rw [hSinr0 (eK.symm k), Equiv.apply_symm_apply] at h
      exact h
    · obtain rfl : m = 0 := Fin.eq_zero m
      rw [← compPerBsPower_one_cell bfCbf 0]
      exact hPow 0

end OneCellEquivalence

/-! ### 3. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private def stdBasisEuclid (n : ℕ) (k : Fin n) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun j ↦ if j = k then 1 else 0

private lemma vecTransposeMul_stdBasisEuclid {n : ℕ} (i j : Fin n) :
    vecTransposeMul (stdBasisEuclid n i) (stdBasisEuclid n j) = if i = j then 1 else 0 := by
  rw [vecTransposeMul_def]
  by_cases hij : i = j
  · subst hij; rw [ite_eq_left rfl, Finset.sum_eq_single i] <;> simp +contextual [stdBasisEuclid]
  · rw [ite_eq_right hij, Finset.sum_eq_zero]
    intro x _; by_cases hxi : x = i <;> simp [stdBasisEuclid, hxi, hij]

private lemma diag16_8_8_schurLmi4_posSemidef (t : Fin 3 → ℝ)
    (ht0 : 1 / 16 ≤ t 0) (ht1 : 1 / 4 ≤ t 1) (ht2 : 1 / 4 ≤ t 2) (l : Fin 3) :
    (schurLmi4 (Matrix.diagonal ![16, 8, 8]) l (t l)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [schurLmi4_def]
  · simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_three,
      Fin.sum_univ_one, schurLmi4_def]
    fin_cases l <;> simp <;>
      nlinarith [sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inl 1)), sq_nonneg (x (Sum.inl 2)),
        sq_nonneg (4 * x (Sum.inl 0) + x (Sum.inr 0) / 4),
        sq_nonneg (2 * x (Sum.inl 1) + x (Sum.inr 0) / 2),
        sq_nonneg (2 * x (Sum.inl 2) + x (Sum.inr 0) / 2),
        mul_nonneg (sub_nonneg.mpr ht0) (sq_nonneg (x (Sum.inr 0))),
        mul_nonneg (sub_nonneg.mpr ht1) (sq_nonneg (x (Sum.inr 0))),
        mul_nonneg (sub_nonneg.mpr ht2) (sq_nonneg (x (Sum.inr 0)))]

private lemma posSemidef_re_diag_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosSemidef) (i : Fin n) : 0 ≤ Complex.re (M i i) := by
  let e : Fin n → ℂ := fun j ↦ if j = i then 1 else 0
  have h := (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg e)).1
  have hdot : star e ⬝ᵥ (M *ᵥ e) = M i i := by simp [dotProduct, Matrix.mulVec, e]
  rwa [hdot] at h

private lemma crb0_ge_one_div_sixteen {F : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hF0 : F 0 0 ≤ 16) (hSchur : (schurLmi4 F 0 t).PosSemidef) : 1 / 16 ≤ t := by
  let x : Fin 3 ⊕ Fin 1 → ℝ := Sum.elim ![1, 0, 0] ![-16]
  have hx := hSchur.dotProduct_mulVec_nonneg x
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_three,
    Fin.sum_univ_one, schurLmi4_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, x,
    Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, star_trivial] at hx
  norm_num at hx
  linarith

private lemma re_trace_channelOuter_mul_nonneg {n : ℕ} (h : EuclideanSpace ℂ (Fin n))
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.PosSemidef) :
    0 ≤ Complex.re ((channelOuter h * W).trace) := by
  have hquad := (Complex.nonneg_iff.mp (hW.dotProduct_mulVec_nonneg (star h.ofLp))).1
  have heq : star (star h.ofLp) ⬝ᵥ (W *ᵥ star h.ofLp) = (channelOuter h * W).trace := by
    simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      channelOuter_apply, Pi.star_apply, star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rwa [← heq]

private noncomputable def witness2ChCbf : CbfChannel 2 2 2 :=
  ⟨fun m n k ↦ if m = n then stdBasisEuclid 2 k else 0, 1⟩
private noncomputable def witness2ChComp : CompChannel 2 2 2 := ⟨stdBasisEuclid (2 * 2), 1⟩
private def witness2Alpha : Fin 2 → Fin 2 → ℂ := fun n m ↦ if n = m then 1 else 0
private def witness2U0 : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 0
private def witness2U1 : Fin 2 → ℂ := fun i ↦ if i = 0 then 0 else 1
private noncomputable def witness2BfCbf : CbfBeamformer 2 2 2 := ⟨fun _ ↦ stdBasisEuclid 2⟩
private noncomputable def witness2BfComp : CompBeamformer 2 2 2 := ⟨stdBasisEuclid (2 * 2)⟩

private lemma witness2_cbfNoiseCov_one (m : Fin 2) :
    cbfNoiseCov 4 1
      (fun n m' ↦ targetResponse (witness2Alpha n m') witness2U0 witness2U0)
      (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) m = 1 := by
  rw [cbfNoiseCov_def]
  have hsum : (∑ n ∈ Finset.univ.erase m,
      targetResponse (witness2Alpha n m) witness2U0 witness2U0 *
      (1 : Matrix (Fin 2) (Fin 2) ℂ) *
      (targetResponse (witness2Alpha n m) witness2U0 witness2U0)ᴴ) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      simp [witness2Alpha, targetResponse_def, Finset.ne_of_mem_erase hn]
  rw [hsum, smul_zero, zero_add]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma witness2_cbfCellFim_eq (m : Fin 2) (Rm : Matrix (Fin 2) (Fin 2) ℂ) :
    cbfCellFim 2 2 2 4 1 witness2Alpha (fun _ ↦ witness2U0) (fun _ ↦ witness2U1)
      (fun _ _ ↦ witness2U0) (fun _ _ ↦ witness2U1) m (fun _ ↦ 1) Rm =
      slepianBangsFim
        ((4 : ℂ) * (star (Rm 0 0) + star (Rm 1 1))) ((4 : ℂ) * star (Rm 1 0))
        ((4 : ℂ) * star (Rm 0 0)) := by
  rw [cbfCellFim_def, witness2_cbfNoiseCov_one m, inv_one]
  simp only [cbfFimOfCov_def, witness2Alpha, witness2U0, witness2U1, ↓reduceIte,
    Complex.normSq_one, Complex.ofReal_one, star_one, conjQuadForm_eq_sum, entryConj_apply]
  congr 1 <;> simp

private lemma witness2_compCellFim_eq (m : Fin 2) (R : Matrix (Fin 4) (Fin 4) ℂ) :
    let D0 := blockSelect 2 2 m
    let Rc := entryConj R
    let z0 := zeroPadVec 2 2 m witness2U0
    let z1 := zeroPadVec 2 2 m witness2U1
    compCellFim 2 2 2 4 1 witness2Alpha (fun _ ↦ witness2U0) (fun _ ↦ witness2U1)
      (fun _ _ ↦ witness2U0) (fun _ ↦ witness2U1) R m =
      slepianBangsFim
        ((4 : ℂ) * (conjQuadForm z0 (D0 * Rc * D0ᴴ) z0 + conjQuadForm z1 (D0 * Rc * D0ᴴ) z1))
        ((4 : ℂ) * conjQuadForm z1 (D0 * Rc * D0ᴴ) z0)
        ((4 : ℂ) * conjQuadForm z0 (D0 * Rc * D0ᴴ) z0) := by
  intro D0 Rc z0 z1
  have h1 : compNoiseCov 2 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [compNoiseCov_def]
  have hoff : ∀ n ∈ Finset.univ.erase m, witness2Alpha n m = 0 :=
    fun n hn ↦ ite_eq_right (Finset.ne_of_mem_erase hn)
  have hz1 : ∀ f : Fin 2 → ℂ, (∑ n ∈ Finset.univ.erase m, witness2Alpha n m * f n) = 0 :=
    fun f ↦ Finset.sum_eq_zero fun n hn ↦ by rw [hoff n hn, zero_mul]
  have hz2 : ∀ f : Fin 2 → ℂ,
      (∑ n ∈ Finset.univ.erase m, star (witness2Alpha n m) * f n) = 0 :=
    fun f ↦ Finset.sum_eq_zero fun n hn ↦ by rw [hoff n hn, star_zero, zero_mul]
  have hz3 : (∑ n ∈ Finset.univ.erase m, ∑ n' ∈ Finset.univ.erase m,
      star (witness2Alpha n m) * witness2Alpha n' m *
        conjQuadForm (zeroPadVec 2 2 n witness2U0)
          (blockSelect 2 2 n * Rc * (blockSelect 2 2 n')ᴴ)
          (zeroPadVec 2 2 n' witness2U0)) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by simp [hoff n hn]
  rw [compCellFim_def, compFimOfCov_def, h1, inv_one]
  dsimp only
  rw [hz1, hz1, hz2, hz2, hz3]
  have h00 : conjQuadForm witness2U0 (1 : Matrix (Fin 2) (Fin 2) ℂ) witness2U0 = 1 := by
    simp [conjQuadForm_eq_sum, witness2U0]
  have h11 : conjQuadForm witness2U1 (1 : Matrix (Fin 2) (Fin 2) ℂ) witness2U1 = 1 := by
    simp [conjQuadForm_eq_sum, witness2U1]
  have h10 : conjQuadForm witness2U1 (1 : Matrix (Fin 2) (Fin 2) ℂ) witness2U0 = 0 := by
    simp [conjQuadForm_eq_sum, witness2U0, witness2U1]
  have h01 : conjQuadForm witness2U0 (1 : Matrix (Fin 2) (Fin 2) ℂ) witness2U1 = 0 := by
    simp [conjQuadForm_eq_sum, witness2U0, witness2U1]
  have hmm : witness2Alpha m m = 1 := ite_eq_left rfl
  rw [hmm, Complex.normSq_one, Complex.ofReal_one, star_one, h00, h11, h10, h01]
  congr 1 <;> ring

private lemma witness2_txCbf (n : Fin 2) : cbfTxCov witness2BfCbf n = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [witness2BfCbf, stdBasisEuclid, cbfTxCov_def,
    cbfUserCov_def, vecMulVec_apply]

private lemma witness2_txComp : compTxCov witness2BfComp = 1 := by
  have huniv4 : (Finset.univ : Finset (Fin (2 * 2))) = {0, 1, 2, 3} := by decide
  ext i j; fin_cases i <;> fin_cases j <;> simp [witness2BfComp, stdBasisEuclid, compTxCov_def,
    compUserCov_def, vecMulVec_apply, huniv4]

private lemma witness2_powComp (m : Fin 2) :
    compPerBsPower 2 2 2 m (compUserCov witness2BfComp) = 2 := by
  have huniv4 : (Finset.univ : Finset (Fin (2 * 2))) = {0, 1, 2, 3} := by decide
  have hd : @Fin.divNat 2 2 0 = 0 ∧ @Fin.divNat 2 2 1 = 0 ∧
      @Fin.divNat 2 2 2 = 1 ∧ @Fin.divNat 2 2 3 = 1 := by decide
  obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
  all_goals simp [compPerBsPower_def, huniv4, witness2BfComp, stdBasisEuclid, compUserCov_def,
    blockSelect_def, Matrix.trace, Matrix.diag, Matrix.diagonal_mul, vecMulVec_apply, hd.1,
    hd.2.1, hd.2.2.1, hd.2.2.2]; norm_num

private lemma witness2_schurCbf (t : Fin 3 → ℝ)
    (ht0 : 1 / 16 ≤ t 0) (ht1 : 1 / 4 ≤ t 1) (ht2 : 1 / 4 ≤ t 2) (m : Fin 2) (l : Fin 3) :
    (schurLmi4 (cbfCellFim 2 2 2 4 1 witness2Alpha (fun _ ↦ witness2U0) (fun _ ↦ witness2U1)
      (fun _ _ ↦ witness2U0) (fun _ _ ↦ witness2U1) m (fun _ ↦ 1) 1) l (t l)).PosSemidef := by
  have hF : cbfCellFim 2 2 2 4 1 witness2Alpha (fun _ ↦ witness2U0) (fun _ ↦ witness2U1)
      (fun _ _ ↦ witness2U0) (fun _ _ ↦ witness2U1) m (fun _ ↦ 1) 1 =
      Matrix.diagonal ![16, 8, 8] := by
    rw [witness2_cbfCellFim_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [hF]; exact diag16_8_8_schurLmi4_posSemidef t ht0 ht1 ht2 l

private lemma witness2_schurComp (t : Fin 3 → ℝ)
    (ht0 : 1 / 16 ≤ t 0) (ht1 : 1 / 4 ≤ t 1) (ht2 : 1 / 4 ≤ t 2) (m : Fin 2) (l : Fin 3) :
    (schurLmi4 (compCellFim 2 2 2 4 1 witness2Alpha (fun _ ↦ witness2U0) (fun _ ↦ witness2U1)
      (fun _ _ ↦ witness2U0) (fun _ ↦ witness2U1) 1 m) l (t l)).PosSemidef := by
  have huniv4 : (Finset.univ : Finset (Fin (2 * 2))) = {0, 1, 2, 3} := by decide
  have hd : @Fin.divNat 2 2 0 = 0 ∧ @Fin.divNat 2 2 1 = 0 ∧
      @Fin.divNat 2 2 2 = 1 ∧ @Fin.divNat 2 2 3 = 1 := by decide
  have hm : @Fin.modNat 2 2 0 = 0 ∧ @Fin.modNat 2 2 1 = 1 ∧
      @Fin.modNat 2 2 2 = 0 ∧ @Fin.modNat 2 2 3 = 1 := by decide
  have hEntry1 : entryConj (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ) = 1 := by
    ext i j; simp [entryConj_apply, Matrix.one_apply]
  have hQuadComp : ∀ (x y : Fin 2 → ℂ), conjQuadForm (zeroPadVec 2 2 m x)
      (blockSelect 2 2 m * entryConj (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ) *
        (blockSelect 2 2 m)ᴴ) (zeroPadVec 2 2 m y) = star x ⬝ᵥ y := fun x y ↦ by
    rw [hEntry1, Matrix.mul_one, blockSelect_conjTranspose, blockSelect_mul_self,
      conjQuadForm_def, blockSelect_mulVec_zeroPadVec_self]
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    all_goals simp [zeroPadVec_def, dotProduct, huniv4, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2,
      hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
  have hF : compCellFim 2 2 2 4 1 witness2Alpha (fun _ ↦ witness2U0) (fun _ ↦ witness2U1)
      (fun _ _ ↦ witness2U0) (fun _ ↦ witness2U1) 1 m = Matrix.diagonal ![16, 8, 8] := by
    rw [witness2_compCellFim_eq]
    simp only [hQuadComp]
    have hu0 : star witness2U0 ⬝ᵥ witness2U0 = 1 := by simp [dotProduct, witness2U0]
    have hu1 : star witness2U1 ⬝ᵥ witness2U1 = 1 := by simp [dotProduct, witness2U1]
    have hu10 : star witness2U1 ⬝ᵥ witness2U0 = 0 := by simp [dotProduct, witness2U0, witness2U1]
    rw [hu0, hu1, hu10]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  rw [hF]; exact diag16_8_8_schurLmi4_posSemidef t ht0 ht1 ht2 l

private lemma re_trace_channelOuter_stdBasis {n : ℕ} (k : Fin n)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    Complex.re ((channelOuter (stdBasisEuclid n k) * M).trace) = Complex.re (M k k) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, channelOuter_apply, stdBasisEuclid]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hx; simp [hx]
    · simp
  · intro i _ hi; simp [hi]
  · simp

private lemma witness2_fim00_le {r00 r11 z12 z22 : ℂ} (hr : r00.re + r11.re ≤ 2) :
    (slepianBangsFim ((4 : ℂ) * (star r00 + star r11)) z12 z22) 0 0 ≤ 16 := by
  change 2 * Complex.re ((4 : ℂ) * (star r00 + star r11)) ≤ 16
  have hre : Complex.re ((4 : ℂ) * (star r00 + star r11)) = 4 * (r00.re + r11.re) := by
    simp [Complex.mul_re, Complex.add_re]
  rw [hre]; linarith

private lemma witness2_comp2A {Pt Icomp γ : ℝ} {t : Fin 3 → ℝ}
    (hPt : 2 ≤ Pt) (hIc : 0 ≤ Icomp) (hγI : γ * (1 + Icomp) ≤ 1)
    (ht0 : 1 / 16 ≤ t 0) (ht1 : 1 / 4 ≤ t 1) (ht2 : 1 / 4 ≤ t 2) :
    CompP2ARankOneFeasible 2 2 2 2 4 witness2ChComp 1 witness2Alpha (fun _ ↦ witness2U0)
      (fun _ ↦ witness2U1) (fun _ _ ↦ witness2U0) (fun _ ↦ witness2U1) 0 Pt Icomp
      witness2BfComp (fun _ ↦ t) (t 0) γ := by
  refine ⟨fun m l ↦ by simpa [witness2_txComp] using witness2_schurComp t ht0 ht1 ht2 m l,
    fun _ ↦ le_rfl, fun k ↦ ?_, fun k ↦ ?_, fun m ↦ by linarith [witness2_powComp m]⟩
  · simp only [witness2ChComp, witness2BfComp, vecTransposeMul_stdBasisEuclid, ↓reduceIte]
    norm_num; linarith
  · refine (Finset.sum_nonpos fun l hl ↦ ?_).trans hIc
    simp only [witness2ChComp, witness2BfComp, vecTransposeMul_stdBasisEuclid,
      (Finset.mem_erase.mp hl).1.symm, ↓reduceIte]
    norm_num

private lemma witness2_cbf1A {Pleak Pt Iintra Iinter γ : ℝ} {t : Fin 3 → ℝ}
    (hPl : 1 ≤ Pleak) (hPt : 2 ≤ Pt) (hIa : 0 ≤ Iintra) (hIe : 0 ≤ Iinter)
    (hγI : γ * (1 + Iintra + Iinter) ≤ 1)
    (ht0 : 1 / 16 ≤ t 0) (ht1 : 1 / 4 ≤ t 1) (ht2 : 1 / 4 ≤ t 2) (m : Fin 2) :
    CbfP1ARankOneFeasible 2 2 2 2 4 witness2ChCbf 1 witness2Alpha (fun _ ↦ witness2U0)
      (fun _ ↦ witness2U1) (fun _ _ ↦ witness2U0) (fun _ _ ↦ witness2U1) m
      (cbfUserCov witness2BfCbf) 0 Pleak Pt Iintra Iinter (witness2BfCbf.w m) t γ := by
  have hother : (fun n : Fin 2 ↦ ∑ k : Fin 2, cbfUserCov witness2BfCbf n k) = fun _ ↦ 1 :=
    funext fun n ↦ by simpa [cbfTxCov_def] using witness2_txCbf n
  have hRm : (∑ k : Fin 2, vecMulVec (witness2BfCbf.w m k).ofLp
      (star (witness2BfCbf.w m k).ofLp)) = 1 := by
    simpa [cbfTxCov_def, cbfUserCov_def] using witness2_txCbf m
  rw [CbfP1ARankOneFeasible_def]
  dsimp only
  rw [hRm, hother]
  refine ⟨witness2_schurCbf t ht0 ht1 ht2 m, fun n ↦ ?_, ?_, fun k ↦ ?_, fun n hnm k ↦ ?_,
    fun k ↦ ?_⟩
  · simpa [cbfInterCellLeakage_def, witness2U0, dotProduct] using hPl
  · simp [witness2BfCbf, stdBasisEuclid, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    linarith
  · refine (Finset.sum_nonpos fun l hl ↦ ?_).trans hIa
    simp only [witness2ChCbf, witness2BfCbf, ↓reduceIte, vecTransposeMul_stdBasisEuclid,
      (Finset.mem_erase.mp hl).1.symm]
    norm_num
  · refine (Finset.sum_nonpos fun l _ ↦ by
      simp [witness2ChCbf, witness2BfCbf, hnm.symm]).trans ?_
    have h21 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
    rw [h21, div_one]; exact hIe
  · simp only [witness2ChCbf, witness2BfCbf, ↓reduceIte, vecTransposeMul_stdBasisEuclid]
    norm_num; linarith

/-- Non-vacuity witness for the CBF-BLP and CoMP-BLP formulations (`J = 2, K = 2, Nrx = 2,
Ntx = 2, L = 4`) with positive-definite Fisher information matrices `diag(16, 8, 8)`, positive
SINR threshold `γ = 1 / 10`, and positive transmit power budget `P_t = 10`. -/
theorem blp_feasible_nonvacuous :
    ∃ (chCbf : CbfChannel 2 2 2) (chComp : CompChannel 2 2 2)
      (α : Fin 2 → Fin 2 → ℂ) (a adot : Fin 2 → Fin 2 → ℂ)
      (v vdotCbf : Fin 2 → Fin 2 → Fin 2 → ℂ) (vdotComp : Fin 2 → Fin 2 → ℂ)
      (bfCbf : CbfBeamformer 2 2 2) (bfComp : CompBeamformer 2 2 2)
      (tCbf : Fin 2 → Fin 3 → ℝ) (tComp : Fin 2 → Fin 3 → ℝ),
      CbfP1Feasible 2 2 2 2 4 chCbf 1 α a adot v vdotCbf 0 10 10 bfCbf tCbf (1 / 10) ∧
      CbfP1ARankOneFeasible 2 2 2 2 4 chCbf 1 α a adot v vdotCbf 0
        (cbfUserCov bfCbf) 0 10 10 1 1 (bfCbf.w 0) (tCbf 0) (1 / 10) ∧
      CompP2Feasible 2 2 2 2 4 chComp 1 α a adot v vdotComp 0 10 bfComp tComp 3 (1 / 10) ∧
      CompP2ARankOneFeasible 2 2 2 2 4 chComp 1 α a adot v vdotComp 0 10 1
        bfComp tComp 3 (1 / 10) ∧
      CompP2ASdrFeasible 2 2 2 2 4 chComp 1 α a adot v vdotComp 0 10 1
        (compUserCov bfComp) tComp 3 (1 / 10) ∧
      CbfP1ASdrFeasible 2 2 2 2 4 chCbf 1 α a adot v vdotCbf 0 (cbfUserCov bfCbf)
        0 10 10 1 1 (cbfUserCov bfCbf 0) (tCbf 0) (1 / 10) := by
  let a : Fin 2 → Fin 2 → ℂ := fun _ ↦ witness2U0
  let adot : Fin 2 → Fin 2 → ℂ := fun _ ↦ witness2U1
  let v : Fin 2 → Fin 2 → Fin 2 → ℂ := fun _ _ ↦ witness2U0
  let vdotCbf : Fin 2 → Fin 2 → Fin 2 → ℂ := fun _ _ ↦ witness2U1
  let vdotComp : Fin 2 → Fin 2 → ℂ := fun _ ↦ witness2U1
  let tCbf : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ 3
  let tComp : Fin 2 → Fin 3 → ℝ := fun _ _ ↦ 3
  have hCbf1A0 := witness2_cbf1A (Pleak := 10) (Pt := 10) (Iintra := 0) (Iinter := 0)
    (γ := 1 / 10) (t := fun _ ↦ 3) (by norm_num) (by norm_num) le_rfl le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hCbf1A := witness2_cbf1A (Pleak := 10) (Pt := 10) (Iintra := 1) (Iinter := 1)
    (γ := 1 / 10) (t := fun _ ↦ 3) (by norm_num) (by norm_num) zero_le_one zero_le_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0
  have hComp2A0 := witness2_comp2A (Pt := 10) (Icomp := 0) (γ := 1 / 10) (t := fun _ ↦ 3)
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hComp2A := witness2_comp2A (Pt := 10) (Icomp := 1) (γ := 1 / 10) (t := fun _ ↦ 3)
    (by norm_num) zero_le_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hP1 : CbfP1Feasible 2 2 2 2 4 witness2ChCbf 1 witness2Alpha a adot v vdotCbf 0 10 10
      witness2BfCbf tCbf (1 / 10) :=
    cbfP1A_rankOne_implies_P1_of_zero_err witness2ChCbf 1 witness2Alpha a adot v vdotCbf
      10 10 (fun _ ↦ 0) 0 witness2BfCbf tCbf (1 / 10) (by norm_num [witness2ChCbf])
      (by norm_num) le_rfl hCbf1A0
  have hP2 : CompP2Feasible 2 2 2 2 4 witness2ChComp 1 witness2Alpha a adot v vdotComp 0 10
      witness2BfComp tComp 3 (1 / 10) :=
    compP2A_rankOne_implies_P2_of_zero_err witness2ChComp 1 witness2Alpha a adot v vdotComp
      10 0 witness2BfComp tComp 3 (1 / 10) (by norm_num [witness2ChComp])
      (by norm_num) hComp2A0
  exact ⟨witness2ChCbf, witness2ChComp, witness2Alpha, a, adot, v, vdotCbf, vdotComp,
    witness2BfCbf, witness2BfComp, tCbf, tComp, hP1, hCbf1A, hP2, hComp2A,
    compBlp_sdr_upper_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ hComp2A,
    cbfBlp_sdr_upper_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hCbf1A⟩

/-- Non-vacuity witness for Algorithm 1 alternating optimization steps `IsAlgo1CompStep`
(CoMP-BLP mode) and `IsAlgo1CbfStep` (CBF-BLP mode) on an explicit `J = 2, K = 2, Nrx = 2,
Ntx = 2, L = 4, P_t = 2` system configuration. -/
theorem algo1_step_nonvacuous :
    ∃ (chCbf : CbfChannel 2 2 2) (chComp : CompChannel 2 2 2)
      (α : Fin 2 → Fin 2 → ℂ) (a adot : Fin 2 → Fin 2 → ℂ)
      (v vdotCbf : Fin 2 → Fin 2 → Fin 2 → ℂ) (vdotComp : Fin 2 → Fin 2 → ℂ)
      (bfCbf : CbfBeamformer 2 2 2)
      (Icomp : ℝ) (Wcomp : Fin (2 * 2) → Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ)
      (tComp : Fin 2 → Fin 3 → ℝ) (f γComp : ℝ)
      (P_leak Iintra Iinter : ℝ) (Wcbf : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
      (tCbf : Fin 3 → ℝ) (γCbf : ℝ),
      IsAlgo1CompStep 4 chComp 1 α a adot v vdotComp 0 2 (1 / 2) 1 1
        Icomp Wcomp tComp f γComp Icomp Wcomp tComp f γComp ∧
      IsAlgo1CbfStep 4 chCbf 1 α a adot v vdotCbf 0 (cbfUserCov bfCbf) 0 2 (1 / 2) 1 1
        P_leak Iintra Iinter Wcbf tCbf γCbf P_leak Iintra Iinter Wcbf tCbf γCbf := by
  let a : Fin 2 → Fin 2 → ℂ := fun _ ↦ witness2U0
  let adot : Fin 2 → Fin 2 → ℂ := fun _ ↦ witness2U1
  let v : Fin 2 → Fin 2 → Fin 2 → ℂ := fun _ _ ↦ witness2U0
  let vdotCbf : Fin 2 → Fin 2 → Fin 2 → ℂ := fun _ _ ↦ witness2U1
  let vdotComp : Fin 2 → Fin 2 → ℂ := fun _ ↦ witness2U1
  let tStar : Fin 3 → ℝ := ![1 / 16, 1 / 4, 1 / 4]
  let tComp : Fin 2 → Fin 3 → ℝ := fun _ ↦ tStar
  have huniv4 : (Finset.univ : Finset (Fin (2 * 2))) = {0, 1, 2, 3} := by decide
  have hd : @Fin.divNat 2 2 0 = 0 ∧ @Fin.divNat 2 2 1 = 0 ∧
      @Fin.divNat 2 2 2 = 1 ∧ @Fin.divNat 2 2 3 = 1 := by decide
  have hm : @Fin.modNat 2 2 0 = 0 ∧ @Fin.modNat 2 2 1 = 1 := by decide
  have hComp2A : CompP2ASdrFeasible 2 2 2 2 4 witness2ChComp 1 witness2Alpha a adot v vdotComp
      0 2 0 (compUserCov witness2BfComp) tComp (1 / 16) 1 :=
    compBlp_sdr_upper_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (witness2_comp2A le_rfl le_rfl (by norm_num)
        (by norm_num [tStar]) (by norm_num [tStar]) (by norm_num [tStar]))
  have hCbf1A : CbfP1ASdrFeasible 2 2 2 2 4 witness2ChCbf 1 witness2Alpha a adot v vdotCbf 0
      (cbfUserCov witness2BfCbf) 0 1 2 0 0 (cbfUserCov witness2BfCbf 0) tStar 1 :=
    cbfBlp_sdr_upper_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (witness2_cbf1A le_rfl le_rfl le_rfl le_rfl (by norm_num)
        (by norm_num [tStar]) (by norm_num [tStar]) (by norm_num [tStar]) 0)
  refine ⟨witness2ChCbf, witness2ChComp, witness2Alpha, a, adot, v, vdotCbf, vdotComp,
    witness2BfCbf, 0, compUserCov witness2BfComp, tComp, 1 / 16, 1,
    1, 0, 0, cbfUserCov witness2BfCbf 0, tStar, 1, ?_, ?_⟩
  · refine ⟨zero_le_one, hComp2A, zero_le_one, hComp2A,
      compUserCov witness2BfComp, tComp, hComp2A,
      fun W' t' I' ⟨hPsd, _, _, _, hInterf, _⟩ ↦ ?_,
      fun W' t' f' γ' ⟨hPsd, hSchur, hCrbs, hSig, _, hPow⟩ ↦ ?_⟩
    · have h0 : 0 ≤ compWorstCaseInterf witness2ChComp.h 0 W' 0 :=
        Finset.sum_nonneg fun l _ ↦ by
          simpa [worstCaseQuadSdr_def] using
            re_trace_channelOuter_mul_nonneg (witness2ChComp.h 0) (hPsd l)
      exact h0.trans (hInterf 0)
    · let R' := ∑ k : Fin (2 * 2), W' k
      have htr0 : ∀ M : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ,
          Complex.re ((blockSelect 2 2 0 * M * (blockSelect 2 2 0)ᴴ).trace) =
            Complex.re (M 0 0) + Complex.re (M 1 1) := fun M ↦ by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, blockSelect_conjTranspose,
          blockSelect_apply, huniv4]
        simp [hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
      have hPow0 : ((W' 0 0 0).re + (W' 0 1 1).re) + ((W' 1 0 0).re + (W' 1 1 1).re) +
          ((W' 2 0 0).re + (W' 2 1 1).re) + ((W' 3 0 0).re + (W' 3 1 1).re) ≤ 2 := by
        have hp := hPow 0
        rw [compPerBsPower_def] at hp
        simp_rw [htr0] at hp
        rwa [Fin.sum_univ_four] at hp
      have hR0011 : Complex.re (R' 0 0) + Complex.re (R' 1 1) ≤ 2 := by
        have hr0 : (R' 0 0).re = (W' 0 0 0).re + (W' 1 0 0).re +
            (W' 2 0 0).re + (W' 3 0 0).re := by simp [R', Fin.sum_univ_four]
        have hr1 : (R' 1 1).re = (W' 0 1 1).re + (W' 1 1 1).re +
            (W' 2 1 1).re + (W' 3 1 1).re := by simp [R', Fin.sum_univ_four]
        linarith
      have hq : ∀ (u : Fin 2 → ℂ) (i : Fin 2), (∀ j, u j = if j = i then 1 else 0) →
          conjQuadForm (zeroPadVec 2 2 0 u)
            (blockSelect 2 2 0 * entryConj R' * (blockSelect 2 2 0)ᴴ)
            (zeroPadVec 2 2 0 u) = star (R' ⟨i.1, by omega⟩ ⟨i.1, by omega⟩) := fun u i hu ↦ by
        rw [conjQuadForm_eq_sum]
        fin_cases i <;> simp [hu, Matrix.mul_apply, zeroPadVec_def, huniv4, hd.1, hd.2.1,
          hd.2.2.1, hd.2.2.2, hm.1, hm.2]
      have hF0 : (compCellFim 2 2 2 4 1 witness2Alpha a adot v vdotComp R' 0) 0 0 ≤ 16 := by
        rw [witness2_compCellFim_eq, hq witness2U0 0 (fun _ ↦ rfl),
          hq witness2U1 1 (fun i ↦ by fin_cases i <;> rfl)]
        exact witness2_fim00_le hR0011
      have hf_ge : 1 / 16 ≤ f' := (crb0_ge_one_div_sixteen hF0 (hSchur 0 0)).trans (hCrbs 0)
      have hγ_le : γ' ≤ 1 := by
        have hs : ∀ j : Fin 2,
            γ' ≤ Complex.re (W' ⟨j.1, by omega⟩ ⟨j.1, by omega⟩ ⟨j.1, by omega⟩) :=
          fun j ↦ by
            have h := hSig ⟨j.1, by omega⟩
            change (channelOuter (stdBasisEuclid 4 ⟨j.1, by omega⟩) *
              W' ⟨j.1, by omega⟩).trace.re - γ' * 0 ≥ γ' * 1 at h
            rw [re_trace_channelOuter_stdBasis ⟨j.1, by omega⟩ (W' ⟨j.1, by omega⟩)] at h
            linarith
        have hnn : ∀ k i, 0 ≤ Complex.re (W' k i i) :=
          fun k i ↦ posSemidef_re_diag_nonneg (hPsd k) i
        have hs0 : γ' ≤ Complex.re (W' 0 0 0) := by simpa using hs 0
        have hs1 : γ' ≤ Complex.re (W' 1 1 1) := by simpa using hs 1
        have h01 := hnn 0 1; have h10 := hnn 1 0; have h20 := hnn 2 0
        have h21 := hnn 2 1; have h30 := hnn 3 0; have h31 := hnn 3 1
        linarith
      simp only [compBlpObjective_def]; linarith
  · have hother : (fun n : Fin 2 ↦ ∑ k : Fin 2, cbfUserCov witness2BfCbf n k) = fun _ ↦ 1 :=
      funext fun n ↦ by simpa [cbfTxCov_def] using witness2_txCbf n
    have hB : CbfP1BSdrFeasible 2 2 2 2 4 witness2ChCbf 1 witness2Alpha a adot v vdotCbf 0
        (cbfUserCov witness2BfCbf) 0 2 0 tStar 1 (cbfUserCov witness2BfCbf 0) 1 0 0 := by
      rcases hCbf1A with ⟨hPsd, hSchur, hLeak, hPow, hIntra, hInter, hSig⟩
      exact ⟨hPsd, hSchur, hSig, hInter, le_rfl, hLeak, hPow, hIntra⟩
    refine ⟨zero_le_one, hCbf1A, zero_le_one, hCbf1A,
      cbfUserCov witness2BfCbf 0, 0, hB, le_rfl, le_rfl,
      fun W' t' γ' ⟨hPsd, hSchur, _, hPow, _, _, hSig⟩ ↦ ?_⟩
    let R' := ∑ k : Fin 2, W' k
    have hPow0 : Complex.re (W' 0 0 0) + Complex.re (W' 1 0 0) +
        (Complex.re (W' 0 1 1) + Complex.re (W' 1 1 1)) ≤ 2 := by
      have hp := hPow
      simp only [Fin.sum_univ_two, Matrix.trace, Matrix.diag, Complex.add_re] at hp
      linarith
    have hR0011 : Complex.re (R' 0 0) + Complex.re (R' 1 1) ≤ 2 := by
      have h0 : Complex.re (R' 0 0) = Complex.re (W' 0 0 0) + Complex.re (W' 1 0 0) := by
        simp [R']
      have h1 : Complex.re (R' 1 1) = Complex.re (W' 0 1 1) + Complex.re (W' 1 1 1) := by
        simp [R']
      linarith
    have hF0 : (cbfCellFim 2 2 2 4 1 witness2Alpha a adot v vdotCbf 0
        (fun n ↦ ∑ k, cbfUserCov witness2BfCbf n k) R') 0 0 ≤ 16 := by
      rw [hother, witness2_cbfCellFim_eq]
      exact witness2_fim00_le hR0011
    have ht_ge : 1 / 16 ≤ t' 0 := crb0_ge_one_div_sixteen hF0 (hSchur 0)
    have hγ_le : γ' ≤ 1 := by
      have hs : ∀ j : Fin 2, γ' ≤ Complex.re (W' j j j) := fun j ↦ by
        have h := hSig j
        have hw : witness2ChCbf.h 0 0 j = stdBasisEuclid 2 j := by
          fin_cases j <;> simp [witness2ChCbf]
        change (channelOuter (witness2ChCbf.h 0 0 j) * W' j).trace.re - γ' * (0 + 0) ≥ γ' * 1 at h
        rw [hw, re_trace_channelOuter_stdBasis j (W' j)] at h
        linarith
      have hnn01 := posSemidef_re_diag_nonneg (hPsd 0) 1
      have hnn10 := posSemidef_re_diag_nonneg (hPsd 1) 0
      linarith [hs 0, hs 1]
    rw [cbfBlpObjective_def, cbfBlpObjective_def]
    have hst : tStar 0 = 1 / 16 := rfl
    rw [hst]; linarith

end NonVacuityWitnesses

end Papers.arxiv_2402_18387
