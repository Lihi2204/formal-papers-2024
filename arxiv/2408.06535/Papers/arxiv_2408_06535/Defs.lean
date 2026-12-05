module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wlodek Bryc, "Stationary Distribution of
   open Asymmetric Simple Exclusion Processes on an Interval as a marginal of a two-layer
   ensemble", arXiv:2408.06535, https://arxiv.org/abs/2408.06535, DOI:
   https://doi.org/10.30757/ALEA.v22-04. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Probability.InteractingParticleSystem.SpinConfiguration
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Combinatorics.Enumerative.Composition

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for the Two-Layer Ensemble and Open ASEP (`arXiv:2408.06535`)

Shared definitions, canonical carrier wrappers, and basic API for the formalization of
Wlodek Bryc, *"Stationary distribution of open asymmetric simple exclusion processes on an
interval as a marginal of a two-layer ensemble"* (`arXiv:2408.06535`, ALEA 22, 131-148, 2025).

## Main declarations

* `Papers.arxiv_2408_06535.Config`, `Papers.arxiv_2408_06535.bitInt`:
  particle configuration space `Fin L → Bool` (`\Omega_L = {0, 1}^L`) and integer occupation bit.
* `Papers.arxiv_2408_06535.IsLiggettCondition`, `Papers.arxiv_2408_06535.kappaPlus`,
  `Papers.arxiv_2408_06535.kappaMinus`: Liggett's condition `\gamma = q(1 - \alpha)`,
  `\delta = q(1 - \beta)` and the quadratic re-parameterizations `\kappa_\pm`.
* `Papers.arxiv_2408_06535.qDerivMulId`, `Papers.arxiv_2408_06535.compQOp`,
  `Papers.arxiv_2408_06535.wRational`, `Papers.arxiv_2408_06535.qStepD`,
  `Papers.arxiv_2408_06535.wBlocksPoly`, `Papers.arxiv_2408_06535.wPoly`:
  Jackson derivative composition operators and the composition-indexed polynomials `w_\sigma(z)`.
* `Papers.arxiv_2408_06535.rwPath`, `Papers.arxiv_2408_06535.rwPathMin`,
  `Papers.arxiv_2408_06535.rwPathMax`, `Papers.arxiv_2408_06535.heightCount`,
  `Papers.arxiv_2408_06535.pathComposition`, `Papers.arxiv_2408_06535.twoLayerComposition`:
  random walk path `\gamma(\tau, \xi)` and its induced `Composition (L + 1)`.
* `Papers.arxiv_2408_06535.twoLayerWeight`, `Papers.arxiv_2408_06535.partitionFun`,
  `Papers.arxiv_2408_06535.twoLayerProb`, `Papers.arxiv_2408_06535.twoLayerTopProb`,
  `Papers.arxiv_2408_06535.twoLayerTildeWeight`:
  the two-layer weight `Q`, partition function `Z_L`, probability measure `P_{TL}`, top marginal,
  and rescaled weight `\widetilde{Q}`.

## Source correspondence

Corresponds to Section 1 (`\label{sec:intro}`, Subsections `Asymmetric simple exclusion process`,
`Notation`, and `The two layer ensemble`, lines 304-585) of
`main.tex` (`arXiv:2408.06535`).

## Formalization Notes

None in the definitions collected in this module.
-/

public section

namespace Papers.arxiv_2408_06535

open scoped BigOperators Polynomial

/-! ### 1. Particle configurations and Liggett's re-parameterization -/

section ConfigAndParams

/-- Particle configuration space `\Omega_L = \{0, 1\}^L` represented as `Fin L → Bool`, where
`true` denotes an occupied site (`1`) and `false` denotes a vacant site (`0`). -/
abbrev Config (L : ℕ) : Type := Fin L → Bool

/-- Integer occupation indicator sending `true` to `1` and `false` to `0`. -/
def bitInt (b : Bool) : ℤ := if b then 1 else 0

theorem bitInt_def (b : Bool) : bitInt b = if b then (1 : ℤ) else 0 := by rw [bitInt]

@[simp, grind =] theorem bitInt_true : bitInt true = 1 := by rw [bitInt]; decide

@[simp, grind =] theorem bitInt_false : bitInt false = 0 := by rw [bitInt]; decide

theorem bitInt_cast_real (b : Bool) : (bitInt b : ℝ) = ProbabilityTheory.occInd b := by
  cases b <;> simp

theorem abs_bitInt_sub_le_one (b₁ b₂ : Bool) : |bitInt b₁ - bitInt b₂| ≤ 1 := by
  cases b₁ <;> cases b₂ <;> decide

/-- Liggett's boundary condition `\gamma = q(1 - \alpha)` and `\delta = q(1 - \beta)` relating
the five parameters `(q, \alpha, \beta, \gamma, \delta)` of open ASEP. -/
def IsLiggettCondition (q α β γ δ : ℝ) : Prop :=
  γ = q * (1 - α) ∧ δ = q * (1 - β)

theorem isLiggettCondition_def (q α β γ δ : ℝ) :
    IsLiggettCondition q α β γ δ = (γ = q * (1 - α) ∧ δ = q * (1 - β)) := by
  rw [IsLiggettCondition]

@[simp, grind =]
theorem isLiggettCondition_iff {q α β γ δ : ℝ} :
    IsLiggettCondition q α β γ δ ↔ γ = q * (1 - α) ∧ δ = q * (1 - β) := by
  rw [IsLiggettCondition]

/-- Standard quadratic re-parameterization `\kappa_+(u, v)` solving the ASEP parameter equations
for the nonnegative root `\mathsf{a}` or `\mathsf{b}`. -/
noncomputable def kappaPlus (q u v : ℝ) : ℝ :=
  (1 - q - u + v + Real.sqrt ((1 - q - u + v) ^ 2 + 4 * u * v)) / (2 * u)

/-- Standard quadratic re-parameterization `\kappa_-(u, v)` solving the ASEP parameter equations
for `\mathsf{c}` or `\mathsf{d}` in `(-1, 0]`. -/
noncomputable def kappaMinus (q u v : ℝ) : ℝ :=
  (1 - q - u + v - Real.sqrt ((1 - q - u + v) ^ 2 + 4 * u * v)) / (2 * u)

theorem kappaPlus_def (q u v : ℝ) :
    kappaPlus q u v =
      (1 - q - u + v + Real.sqrt ((1 - q - u + v) ^ 2 + 4 * u * v)) / (2 * u) := by
  rw [kappaPlus]

theorem kappaMinus_def (q u v : ℝ) :
    kappaMinus q u v =
      (1 - q - u + v - Real.sqrt ((1 - q - u + v) ^ 2 + 4 * u * v)) / (2 * u) := by
  rw [kappaMinus]

end ConfigAndParams

/-! ### 2. Jackson derivative composition operators and `w_\sigma(z)` -/

section QOperatorsAndW

/-- The operator `(D_q z)` mapping `f` to `z ↦ D_q(t ↦ t * f t) z`. -/
noncomputable def qDerivMulId (q : ℝ) (f : ℝ → ℝ) (z : ℝ) : ℝ :=
  QCalculus.qDeriv q (fun t ↦ t * f t) z

theorem qDerivMulId_def (q : ℝ) (f : ℝ → ℝ) :
    qDerivMulId q f = fun z ↦ QCalculus.qDeriv q (fun t ↦ t * f t) z := by
  ext z; rw [qDerivMulId]

@[simp, grind =]
theorem qDerivMulId_apply (q : ℝ) (f : ℝ → ℝ) (z : ℝ) :
    qDerivMulId q f z = QCalculus.qDeriv q (fun t ↦ t * f t) z := by
  rw [qDerivMulId]

/-- Single-part Jackson operator `(D_q z)^{k - 1} D_q` acting on `f : ℝ → ℝ` for `k ≥ 1`. -/
noncomputable def compQBlockOp (q : ℝ) (k : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  (qDerivMulId q)^[k - 1] (QCalculus.qDeriv q f)

theorem compQBlockOp_def (q : ℝ) (k : ℕ) (f : ℝ → ℝ) :
    compQBlockOp q k f = (qDerivMulId q)^[k - 1] (QCalculus.qDeriv q f) := by
  rw [compQBlockOp]

@[simp]
theorem compQBlockOp_one (q : ℝ) (f : ℝ → ℝ) :
    compQBlockOp q 1 f = QCalculus.qDeriv q f := by
  rw [compQBlockOp]; simp

theorem compQBlockOp_add_two (q : ℝ) (m : ℕ) (f : ℝ → ℝ) :
    compQBlockOp q (m + 2) f = qDerivMulId q (compQBlockOp q (m + 1) f) := by
  simp [compQBlockOp_def, Function.iterate_succ_apply']

/-- Composition-indexed product operator `\prod_{j=0}^r ((D_q z)^{\sigma_j - 1} D_q)` applied
from right to left along a list of part sizes. -/
noncomputable def compQOp (q : ℝ) (blocks : List ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  blocks.foldr (fun k acc ↦ compQBlockOp q k acc) f

theorem compQOp_def (q : ℝ) (blocks : List ℕ) (f : ℝ → ℝ) :
    compQOp q blocks f = blocks.foldr (fun k acc ↦ compQBlockOp q k acc) f := by
  rw [compQOp]

@[simp, grind =]
theorem compQOp_nil (q : ℝ) (f : ℝ → ℝ) : compQOp q [] f = f := by
  rw [compQOp]; rfl

@[simp, grind =]
theorem compQOp_cons (q : ℝ) (k : ℕ) (rest : List ℕ) (f : ℝ → ℝ) :
    compQOp q (k :: rest) f = compQBlockOp q k (compQOp q rest f) := by
  rw [compQOp, compQOp]; rfl

theorem compQOp_append (q : ℝ) (xs ys : List ℕ) (f : ℝ → ℝ) :
    compQOp q (xs ++ ys) f = compQOp q xs (compQOp q ys f) := by
  simp only [compQOp_def, List.foldr_append]

/-- The rational expression defining `w_\sigma(z)` away from `0` and poles `{1, 1/q, ...}`:
`(z; q)_{L+2} \prod_{j=0}^r ((D_q z)^{\sigma_j - 1} D_q)[1 / (1 - z)]`. -/
noncomputable def wRational (q : ℝ) {L : ℕ} (σ : Composition (L + 1)) (z : ℝ) : ℝ :=
  QAnalogue.qPochhammer z q (L + 2) * compQOp q σ.blocks (fun t ↦ (1 - t)⁻¹) z

theorem wRational_def (q : ℝ) {L : ℕ} (σ : Composition (L + 1)) (z : ℝ) :
    wRational q σ z =
      QAnalogue.qPochhammer z q (L + 2) * compQOp q σ.blocks (fun t ↦ (1 - t)⁻¹) z := by
  rw [wRational]

/-- Polynomial transition step for `D_q(p(z) / (z; q)_d) = qStepD q d p / (z; q)_{d+1}` when
`p.natDegree ≤ d`. -/
noncomputable def qStepD (q : ℝ) (d : ℕ) (p : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff j) *
      (Polynomial.C (q ^ j * QAnalogue.qInt q (d - j)) * Polynomial.X ^ j +
        Polynomial.C (QAnalogue.qInt q j) * Polynomial.X ^ (j - 1))

theorem qStepD_def (q : ℝ) (d : ℕ) (p : ℝ[X]) :
    qStepD q d p = ∑ j ∈ Finset.range (p.natDegree + 1),
      Polynomial.C (p.coeff j) *
        (Polynomial.C (q ^ j * QAnalogue.qInt q (d - j)) * Polynomial.X ^ j +
          Polynomial.C (QAnalogue.qInt q j) * Polynomial.X ^ (j - 1)) := by
  rw [qStepD]

/-- Recursive polynomial `w_\sigma(z) \in \mathbb{R}[X]` associated to a list of positive part
sizes `blocks`. -/
noncomputable def wBlocksPoly (q : ℝ) : List ℕ → ℝ[X]
  | [] => 1
  | k :: rest =>
      Nat.rec (qStepD q (rest.sum + 1) (wBlocksPoly q rest))
        (fun i acc ↦ qStepD q (rest.sum + 2 + i) (Polynomial.X * acc)) (k - 1)

@[simp, grind =]
theorem wBlocksPoly_nil (q : ℝ) : wBlocksPoly q [] = 1 := by
  rw [wBlocksPoly]

theorem wBlocksPoly_cons (q : ℝ) (k : ℕ) (rest : List ℕ) :
    wBlocksPoly q (k :: rest) =
      Nat.rec (qStepD q (rest.sum + 1) (wBlocksPoly q rest))
        (fun i acc ↦ qStepD q (rest.sum + 2 + i) (Polynomial.X * acc)) (k - 1) := by
  rw [wBlocksPoly]

/-- The polynomial `w_\sigma \in \mathbb{R}[X]` associated to a composition `\sigma` of `L + 1`.
-/
noncomputable def wPoly (q : ℝ) {L : ℕ} (σ : Composition (L + 1)) : ℝ[X] :=
  wBlocksPoly q σ.blocks

theorem wPoly_def (q : ℝ) {L : ℕ} (σ : Composition (L + 1)) :
    wPoly q σ = wBlocksPoly q σ.blocks := by
  rw [wPoly]

end QOperatorsAndW

/-! ### 3. Random walk path, height counts, and induced composition -/

section WalkAndComposition

/-- Random walk path `\gamma(\tau, \xi) = (0, \tau_1 - \xi_1, \dots, \sum_{j=1}^L (\tau_j -
\xi_j))` indexed by `Fin (L + 1)`. -/
def rwPath {L : ℕ} (τ ξ : Config L) (k : Fin (L + 1)) : ℤ :=
  ∑ j : Fin L, if (j : ℕ) < k then bitInt (τ j) - bitInt (ξ j) else 0

theorem rwPath_def {L : ℕ} (τ ξ : Config L) :
    rwPath τ ξ = fun k : Fin (L + 1) ↦
      ∑ j : Fin L, if (j : ℕ) < k then bitInt (τ j) - bitInt (ξ j) else 0 := by
  ext k; rw [rwPath]

theorem rwPath_apply {L : ℕ} (τ ξ : Config L) (k : Fin (L + 1)) :
    rwPath τ ξ k = ∑ j : Fin L, if (j : ℕ) < k then bitInt (τ j) - bitInt (ξ j) else 0 := by
  rw [rwPath]

@[simp, grind =]
theorem rwPath_zero {L : ℕ} (τ ξ : Config L) : rwPath τ ξ 0 = 0 := by simp [rwPath_apply]

theorem rwPath_succ {L : ℕ} (τ ξ : Config L) (i : Fin L) :
    rwPath τ ξ i.succ = rwPath τ ξ i.castSucc + (bitInt (τ i) - bitInt (ξ i)) := by
  simp only [rwPath_apply, Fin.val_succ, Fin.val_castSucc]
  have hsingle : (bitInt (τ i) - bitInt (ξ i)) =
      ∑ j : Fin L, if j = i then bitInt (τ j) - bitInt (ξ j) else 0 := by
    simp
  rw [hsingle, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji; simp
  · have hne : (j : ℕ) ≠ i := fun h ↦ hji (Fin.ext h)
    split_ifs <;> omega

/-- Nearest-neighbor step predicate `|\gamma_{i+1} - \gamma_i| \le 1` for discrete paths. -/
def IsNearestNeighborPath {L : ℕ} (γ : Fin (L + 1) → ℤ) : Prop :=
  ∀ i : Fin L, |γ i.succ - γ i.castSucc| ≤ 1

theorem isNearestNeighborPath_def {L : ℕ} (γ : Fin (L + 1) → ℤ) :
    IsNearestNeighborPath γ = ∀ i : Fin L, |γ i.succ - γ i.castSucc| ≤ 1 := by
  rw [IsNearestNeighborPath]

@[simp, grind =]
theorem isNearestNeighborPath_iff {L : ℕ} {γ : Fin (L + 1) → ℤ} :
    IsNearestNeighborPath γ ↔ ∀ i : Fin L, |γ i.succ - γ i.castSucc| ≤ 1 := by
  rw [IsNearestNeighborPath]

theorem isNearestNeighborPath_rwPath {L : ℕ} (τ ξ : Config L) :
    IsNearestNeighborPath (rwPath τ ξ) := by
  intro i
  rw [rwPath_succ, add_sub_cancel_left]
  exact abs_bitInt_sub_le_one (τ i) (ξ i)

/-- Minimum value attained by a discrete path `\gamma : Fin (L + 1) → \mathbb{Z}`. -/
def rwPathMin {L : ℕ} (γ : Fin (L + 1) → ℤ) : ℤ :=
  Finset.univ.inf' Finset.univ_nonempty γ

/-- Maximum value attained by a discrete path `\gamma : Fin (L + 1) → \mathbb{Z}`. -/
def rwPathMax {L : ℕ} (γ : Fin (L + 1) → ℤ) : ℤ :=
  Finset.univ.sup' Finset.univ_nonempty γ

theorem rwPathMin_def {L : ℕ} (γ : Fin (L + 1) → ℤ) :
    rwPathMin γ = Finset.univ.inf' Finset.univ_nonempty γ := by
  rw [rwPathMin]

theorem rwPathMax_def {L : ℕ} (γ : Fin (L + 1) → ℤ) :
    rwPathMax γ = Finset.univ.sup' Finset.univ_nonempty γ := by
  rw [rwPathMax]

theorem rwPathMin_le {L : ℕ} (γ : Fin (L + 1) → ℤ) (k : Fin (L + 1)) : rwPathMin γ ≤ γ k := by
  rw [rwPathMin_def]; exact Finset.inf'_le γ (Finset.mem_univ k)

theorem le_rwPathMax {L : ℕ} (γ : Fin (L + 1) → ℤ) (k : Fin (L + 1)) : γ k ≤ rwPathMax γ := by
  rw [rwPathMax_def]; exact Finset.le_sup' γ (Finset.mem_univ k)

theorem rwPathMin_le_rwPathMax {L : ℕ} (γ : Fin (L + 1) → ℤ) : rwPathMin γ ≤ rwPathMax γ :=
  (rwPathMin_le γ 0).trans (le_rwPathMax γ 0)

theorem rwPathMin_nonpos {L : ℕ} (τ ξ : Config L) : rwPathMin (rwPath τ ξ) ≤ 0 := by
  simpa using rwPathMin_le (rwPath τ ξ) 0

theorem rwPathMax_nonneg {L : ℕ} (τ ξ : Config L) : 0 ≤ rwPathMax (rwPath τ ξ) := by
  simpa using le_rwPathMax (rwPath τ ξ) 0

theorem exists_rwPathMin {L : ℕ} (γ : Fin (L + 1) → ℤ) :
    ∃ k : Fin (L + 1), γ k = rwPathMin γ := by
  rw [rwPathMin_def]
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty γ
  exact ⟨k, hk.symm⟩

theorem exists_rwPathMax {L : ℕ} (γ : Fin (L + 1) → ℤ) :
    ∃ k : Fin (L + 1), γ k = rwPathMax γ := by
  rw [rwPathMax_def]
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty γ
  exact ⟨k, hk.symm⟩

/-- Multiplicity (occupation count) of integer height `y` along `\gamma : Fin (L + 1) → \mathbb{Z}`.
-/
def heightCount {L : ℕ} (γ : Fin (L + 1) → ℤ) (y : ℤ) : ℕ :=
  (Finset.univ.filter fun j : Fin (L + 1) ↦ γ j = y).card

theorem heightCount_def {L : ℕ} (γ : Fin (L + 1) → ℤ) (y : ℤ) :
    heightCount γ y = (Finset.univ.filter fun j : Fin (L + 1) ↦ γ j = y).card := by
  rw [heightCount]

private theorem discrete_ivt_aux {L : ℕ} {γ : Fin (L + 1) → ℤ}
    (hγ : IsNearestNeighborPath γ) :
    ∀ {a b : ℕ} (ha : a ≤ L) (hb : b ≤ L) (y : ℤ),
      min (γ ⟨a, Nat.lt_succ_of_le ha⟩) (γ ⟨b, Nat.lt_succ_of_le hb⟩) ≤ y →
      y ≤ max (γ ⟨a, Nat.lt_succ_of_le ha⟩) (γ ⟨b, Nat.lt_succ_of_le hb⟩) →
      ∃ k : Fin (L + 1), γ k = y := by
  have hwalk : ∀ d a b : ℕ, b = a + d → ∀ (ha : a ≤ L) (hb : b ≤ L) (y : ℤ),
      min (γ ⟨a, Nat.lt_succ_of_le ha⟩) (γ ⟨b, Nat.lt_succ_of_le hb⟩) ≤ y →
      y ≤ max (γ ⟨a, Nat.lt_succ_of_le ha⟩) (γ ⟨b, Nat.lt_succ_of_le hb⟩) →
      ∃ k : Fin (L + 1), γ k = y := by
    intro d
    induction d with
    | zero =>
      intro a b hba ha hb y hmin hmax
      have hEq : b = a := hba
      subst hEq
      simp only [min_self, max_self] at hmin hmax
      exact ⟨⟨b, Nat.lt_succ_of_le hb⟩, le_antisymm hmin hmax⟩
    | succ d ih =>
      intro a b hba ha hb y hmin hmax
      have ha1 : a + 1 ≤ L := by omega
      let i : Fin L := ⟨a, by omega⟩
      have hstep := hγ i
      change |γ ⟨a + 1, Nat.lt_succ_of_le ha1⟩ - γ ⟨a, Nat.lt_succ_of_le ha⟩| ≤ 1 at hstep
      by_cases hy : y = γ ⟨a, Nat.lt_succ_of_le ha⟩
      · exact ⟨⟨a, Nat.lt_succ_of_le ha⟩, hy.symm⟩
      · refine ih (a + 1) b (by omega) ha1 hb y ?_ ?_
        · rcases le_or_gt (γ ⟨a, Nat.lt_succ_of_le ha⟩) (γ ⟨b, Nat.lt_succ_of_le hb⟩) with
              hab | hab
          · rw [min_eq_left hab] at hmin
            have hlt : γ ⟨a, Nat.lt_succ_of_le ha⟩ < y := lt_of_le_of_ne hmin (Ne.symm hy)
            have h1 : γ ⟨a + 1, Nat.lt_succ_of_le ha1⟩ ≤ γ ⟨a, Nat.lt_succ_of_le ha⟩ + 1 := by
              linarith [abs_le.mp hstep]
            exact min_le_of_left_le (by omega)
          · rw [min_eq_right hab.le] at hmin
            exact min_le_of_right_le hmin
        · rcases le_or_gt (γ ⟨a, Nat.lt_succ_of_le ha⟩) (γ ⟨b, Nat.lt_succ_of_le hb⟩) with
              hab | hab
          · rw [max_eq_right hab] at hmax
            exact le_max_of_le_right hmax
          · rw [max_eq_left hab.le] at hmax
            have hgt : y < γ ⟨a, Nat.lt_succ_of_le ha⟩ := lt_of_le_of_ne hmax hy
            have h1 : γ ⟨a, Nat.lt_succ_of_le ha⟩ - 1 ≤ γ ⟨a + 1, Nat.lt_succ_of_le ha1⟩ := by
              linarith [abs_le.mp hstep]
            exact le_max_of_le_left (by omega)
  intro a b ha hb y hmin hmax
  rcases le_or_gt a b with hab | hab
  · exact hwalk (b - a) a b (by omega) ha hb y hmin hmax
  · rw [min_comm] at hmin
    rw [max_comm] at hmax
    exact hwalk (a - b) b a (by omega) hb ha y hmin hmax

theorem exists_eq_of_isNearestNeighborPath {L : ℕ} {γ : Fin (L + 1) → ℤ}
    (hγ : IsNearestNeighborPath γ) {y : ℤ} (hmin : rwPathMin γ ≤ y) (hmax : y ≤ rwPathMax γ) :
    ∃ k : Fin (L + 1), γ k = y := by
  obtain ⟨k₁, hk₁⟩ := exists_rwPathMin γ
  obtain ⟨k₂, hk₂⟩ := exists_rwPathMax γ
  refine discrete_ivt_aux hγ (Nat.le_of_lt_succ k₁.2) (Nat.le_of_lt_succ k₂.2) y ?_ ?_
  · rw [Fin.eta, Fin.eta, hk₁, hk₂, min_eq_left (rwPathMin_le_rwPathMax γ)]
    exact hmin
  · rw [Fin.eta, Fin.eta, hk₁, hk₂, max_eq_right (rwPathMin_le_rwPathMax γ)]
    exact hmax

theorem heightCount_pos_of_isNearestNeighborPath {L : ℕ} {γ : Fin (L + 1) → ℤ}
    (hγ : IsNearestNeighborPath γ) {y : ℤ} (hmin : rwPathMin γ ≤ y) (hmax : y ≤ rwPathMax γ) :
    0 < heightCount γ y := by
  obtain ⟨k, hk⟩ := exists_eq_of_isNearestNeighborPath hγ hmin hmax
  rw [heightCount_def]
  exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩

/-- Part-size list `(\sigma_0, \dots, \sigma_r)` induced by `\gamma : Fin (L + 1) → \mathbb{Z}`
with `r = \max(\gamma) - \min(\gamma)`. -/
def pathBlocks {L : ℕ} (γ : Fin (L + 1) → ℤ) : List ℕ :=
  (List.range ((rwPathMax γ - rwPathMin γ).toNat + 1)).map
    (fun i : ℕ ↦ heightCount γ (rwPathMin γ + (i : ℤ)))

theorem pathBlocks_def {L : ℕ} (γ : Fin (L + 1) → ℤ) :
    pathBlocks γ = (List.range ((rwPathMax γ - rwPathMin γ).toNat + 1)).map
      (fun i : ℕ ↦ heightCount γ (rwPathMin γ + (i : ℤ))) := by
  rw [pathBlocks]

theorem pathBlocks_length {L : ℕ} (γ : Fin (L + 1) → ℤ) :
    (pathBlocks γ).length = (rwPathMax γ - rwPathMin γ).toNat + 1 := by
  simp [pathBlocks_def]

theorem pathBlocks_pos {L : ℕ} {γ : Fin (L + 1) → ℤ} (hγ : IsNearestNeighborPath γ)
    {k : ℕ} (hk : k ∈ pathBlocks γ) : 0 < k := by
  rw [pathBlocks_def, List.mem_map] at hk
  obtain ⟨i, hi, rfl⟩ := hk
  rw [List.mem_range] at hi
  have hdiff : 0 ≤ rwPathMax γ - rwPathMin γ := sub_nonneg.mpr (rwPathMin_le_rwPathMax γ)
  refine heightCount_pos_of_isNearestNeighborPath hγ (by omega) ?_
  have hi' : (i : ℤ) ≤ (rwPathMax γ - rwPathMin γ).toNat := by omega
  rw [Int.toNat_of_nonneg hdiff] at hi'
  omega

private theorem sum_map_range_nat (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem pathBlocks_sum {L : ℕ} (γ : Fin (L + 1) → ℤ) : (pathBlocks γ).sum = L + 1 := by
  rw [pathBlocks_def, sum_map_range_nat,
    Finset.sum_congr rfl (fun i _ ↦ heightCount_def γ _)]
  have hdiff : 0 ≤ rwPathMax γ - rwPathMin γ := sub_nonneg.mpr (rwPathMin_le_rwPathMax γ)
  have hcard :
      ∑ i ∈ Finset.range ((rwPathMax γ - rwPathMin γ).toNat + 1),
        (Finset.univ.filter fun j : Fin (L + 1) ↦ γ j = rwPathMin γ + i).card =
      ((Finset.range ((rwPathMax γ - rwPathMin γ).toNat + 1)).biUnion
        (fun i ↦ Finset.univ.filter fun j : Fin (L + 1) ↦ γ j = rwPathMin γ + i)).card := by
    symm
    refine Finset.card_biUnion fun i₁ _ i₂ _ hne ↦ Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ ?_
    exact hne (by omega)
  rw [hcard]
  have huniv :
      (Finset.range ((rwPathMax γ - rwPathMin γ).toNat + 1)).biUnion
        (fun i ↦ Finset.univ.filter fun j : Fin (L + 1) ↦ γ j = rwPathMin γ + i) =
      Finset.univ := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    refine ⟨(γ j - rwPathMin γ).toNat, ?_, ?_⟩
    · have hmin := rwPathMin_le γ j
      have hmax := le_rwPathMax γ j
      omega
    · have hmin := rwPathMin_le γ j
      omega
  rw [huniv, Finset.card_univ, Fintype.card_fin]

/-- Composition `\sigma(\gamma) \in Composition (L + 1)` induced by a nearest-neighbor path `\gamma`
on `Fin (L + 1)`. -/
def pathComposition {L : ℕ} (γ : Fin (L + 1) → ℤ) (hγ : IsNearestNeighborPath γ) :
    Composition (L + 1) where
  blocks := pathBlocks γ
  blocks_pos := pathBlocks_pos hγ
  blocks_sum := pathBlocks_sum γ

@[simp, grind =]
theorem pathComposition_blocks {L : ℕ} (γ : Fin (L + 1) → ℤ) (hγ : IsNearestNeighborPath γ) :
    (pathComposition γ hγ).blocks = pathBlocks γ := by
  rw [pathComposition]

/-- Induced composition `\sigma(\gamma(\tau, \xi)) \in Composition (L + 1)` of a two-layer
configuration `(\tau, \xi) \in \Omega_L \times \Omega_L`. -/
def twoLayerComposition {L : ℕ} (τ ξ : Config L) : Composition (L + 1) :=
  pathComposition (rwPath τ ξ) (isNearestNeighborPath_rwPath τ ξ)

theorem twoLayerComposition_def {L : ℕ} (τ ξ : Config L) :
    twoLayerComposition τ ξ = pathComposition (rwPath τ ξ) (isNearestNeighborPath_rwPath τ ξ) := by
  rw [twoLayerComposition]

@[simp, grind =]
theorem twoLayerComposition_blocks {L : ℕ} (τ ξ : Config L) :
    (twoLayerComposition τ ξ).blocks = pathBlocks (rwPath τ ξ) := by
  rw [twoLayerComposition_def, pathComposition_blocks]

end WalkAndComposition

/-! ### 4. Two-layer weights, partition function, probability measure, and `\widetilde{Q}` -/

section TwoLayerEnsemble

/-- Unnormalized two-layer weight `Q(\tau / \xi) = \mathsf{a}^{-\min(\gamma)}
\mathsf{b}^{\gamma_L - \min(\gamma)} w_{\sigma(\gamma)}(\mathsf{a}\mathsf{b})`.
Agrees with `\mathsf{b}^{\gamma_L} / (\mathsf{a}\mathsf{b})^{\min(\gamma)}
w_{\sigma(\gamma)}(\mathsf{a}\mathsf{b})` for `\mathsf{a}, \mathsf{b} > 0` and stays junk-free at
`\mathsf{a} = 0` or `\mathsf{b} = 0`. -/
noncomputable def twoLayerWeight (q a b : ℝ) {L : ℕ} (τ ξ : Config L) : ℝ :=
  a ^ (-rwPathMin (rwPath τ ξ)).toNat *
    b ^ (rwPath τ ξ (Fin.last L) - rwPathMin (rwPath τ ξ)).toNat *
    (wPoly q (twoLayerComposition τ ξ)).eval (a * b)

theorem twoLayerWeight_def (q a b : ℝ) {L : ℕ} (τ ξ : Config L) :
    twoLayerWeight q a b τ ξ =
      a ^ (-rwPathMin (rwPath τ ξ)).toNat *
        b ^ (rwPath τ ξ (Fin.last L) - rwPathMin (rwPath τ ξ)).toNat *
        (wPoly q (twoLayerComposition τ ξ)).eval (a * b) := by
  rw [twoLayerWeight]

/-- For `\mathsf{a}, \mathsf{b} > 0`, `twoLayerWeight` equals
`\mathsf{b}^{\gamma_L} / (\mathsf{a}\mathsf{b})^{\min(\gamma)} \cdot
w_{\sigma(\gamma)}(\mathsf{a}\mathsf{b})`. -/
theorem twoLayerWeight_eq_div {q a b : ℝ} (ha : 0 < a) (hb : 0 < b) {L : ℕ}
    (τ ξ : Config L) :
    twoLayerWeight q a b τ ξ =
      (b ^ (rwPath τ ξ (Fin.last L)) / (a * b) ^ (rwPathMin (rwPath τ ξ))) *
        (wPoly q (twoLayerComposition τ ξ)).eval (a * b) := by
  rw [twoLayerWeight_def]
  congr 1
  set m : ℤ := rwPathMin (rwPath τ ξ)
  set e : ℤ := rwPath τ ξ (Fin.last L)
  have hm : m ≤ 0 := rwPathMin_nonpos τ ξ
  have hme : m ≤ e := rwPathMin_le (rwPath τ ξ) (Fin.last L)
  have h1 : (a ^ (-m).toNat : ℝ) = a ^ (0 - m) := by
    rw [zero_sub, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have h2 : (b ^ (e - m).toNat : ℝ) = b ^ (e - m) := by
    rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  rw [h1, h2, mul_zpow a b m, zpow_sub₀ ha.ne' 0 m, zpow_zero, zpow_sub₀ hb.ne' e m]
  ring

/-- Partition function `Z_L(\mathsf{a}, \mathsf{b}, q) =
\sum_{\tau, \xi \in \Omega_L} Q(\tau / \xi)`. -/
noncomputable def partitionFun (q a b : ℝ) (L : ℕ) : ℝ :=
  ∑ τ : Config L, ∑ ξ : Config L, twoLayerWeight q a b τ ξ

theorem partitionFun_def (q a b : ℝ) (L : ℕ) :
    partitionFun q a b L = ∑ τ : Config L, ∑ ξ : Config L, twoLayerWeight q a b τ ξ := by
  rw [partitionFun]

/-- Joint probability distribution `P_{TL}(\tau / \xi) = Q(\tau / \xi) / Z_L` on
`\Omega_L \times \Omega_L`. -/
noncomputable def twoLayerProb (q a b : ℝ) {L : ℕ} (τ ξ : Config L) : ℝ :=
  twoLayerWeight q a b τ ξ / partitionFun q a b L

theorem twoLayerProb_def (q a b : ℝ) {L : ℕ} (τ ξ : Config L) :
    twoLayerProb q a b τ ξ = twoLayerWeight q a b τ ξ / partitionFun q a b L := by
  rw [twoLayerProb]

/-- Marginal probability law `\sum_{\xi \in \Omega_L} P_{TL}(\tau / \xi)` of the top layer
`\tau`. -/
noncomputable def twoLayerTopProb (q a b : ℝ) {L : ℕ} (τ : Config L) : ℝ :=
  ∑ ξ : Config L, twoLayerProb q a b τ ξ

theorem twoLayerTopProb_def (q a b : ℝ) {L : ℕ} (τ : Config L) :
    twoLayerTopProb q a b τ = ∑ ξ : Config L, twoLayerProb q a b τ ξ := by
  rw [twoLayerTopProb]

/-- Rescaled two-layer weight `\widetilde{Q}(\tau / \xi) =
\frac{(\mathsf{a}\mathsf{b}; q)_2}{(\mathsf{a}\mathsf{b}; q)_{L+2}} Q(\tau / \xi)`. -/
noncomputable def twoLayerTildeWeight (q a b : ℝ) {L : ℕ} (τ ξ : Config L) : ℝ :=
  (QAnalogue.qPochhammer (a * b) q 2 / QAnalogue.qPochhammer (a * b) q (L + 2)) *
    twoLayerWeight q a b τ ξ

theorem twoLayerTildeWeight_def (q a b : ℝ) {L : ℕ} (τ ξ : Config L) :
    twoLayerTildeWeight q a b τ ξ =
      (QAnalogue.qPochhammer (a * b) q 2 / QAnalogue.qPochhammer (a * b) q (L + 2)) *
        twoLayerWeight q a b τ ξ := by
  rw [twoLayerTildeWeight]

/-- Normalized rational factor `\widetilde{w}_\sigma(z) = w_\sigma(z) / (z; q)_{L+2}` appearing in
Theorem 2 (`thm2`). -/
noncomputable def wTilde (q : ℝ) {L : ℕ} (σ : Composition (L + 1)) (z : ℝ) : ℝ :=
  (wPoly q σ).eval z / QAnalogue.qPochhammer z q (L + 2)

theorem wTilde_def (q : ℝ) {L : ℕ} (σ : Composition (L + 1)) (z : ℝ) :
    wTilde q σ z = (wPoly q σ).eval z / QAnalogue.qPochhammer z q (L + 2) := by
  rw [wTilde]

/-- Boundary-weight factor `g_{\mathsf{a}, \mathsf{b}}(\tau / \xi) =
\mathsf{a}^{-\min(\gamma)} \mathsf{b}^{\gamma_L - \min(\gamma)}`. -/
noncomputable def twoLayerBoundaryFactor (a b : ℝ) {L : ℕ} (τ ξ : Config L) : ℝ :=
  a ^ (-rwPathMin (rwPath τ ξ)).toNat *
    b ^ (rwPath τ ξ (Fin.last L) - rwPathMin (rwPath τ ξ)).toNat

theorem twoLayerBoundaryFactor_def (a b : ℝ) {L : ℕ} (τ ξ : Config L) :
    twoLayerBoundaryFactor a b τ ξ =
      a ^ (-rwPathMin (rwPath τ ξ)).toNat *
        b ^ (rwPath τ ξ (Fin.last L) - rwPathMin (rwPath τ ξ)).toNat := by
  rw [twoLayerBoundaryFactor]

theorem twoLayerWeight_eq_boundaryFactor_mul (q a b : ℝ) {L : ℕ} (τ ξ : Config L) :
    twoLayerWeight q a b τ ξ =
      twoLayerBoundaryFactor a b τ ξ * (wPoly q (twoLayerComposition τ ξ)).eval (a * b) := by
  rw [twoLayerWeight_def, twoLayerBoundaryFactor_def]

theorem twoLayerTildeWeight_eq_qPochhammer_mul (q a b : ℝ) {L : ℕ} (τ ξ : Config L) :
    twoLayerTildeWeight q a b τ ξ =
      QAnalogue.qPochhammer (a * b) q 2 *
        twoLayerBoundaryFactor a b τ ξ *
        wTilde q (twoLayerComposition τ ξ) (a * b) := by
  rw [twoLayerTildeWeight_def, twoLayerWeight_eq_boundaryFactor_mul, wTilde_def]
  ring

end TwoLayerEnsemble

end Papers.arxiv_2408_06535
