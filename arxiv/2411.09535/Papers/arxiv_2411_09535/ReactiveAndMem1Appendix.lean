module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nataliya A. Balabanova, Manh Hong Duong,
   Christian Hilbe, "Adaptive dynamics of direct reciprocity with N rounds of memory",
   arXiv:2411.09535 (v2), https://arxiv.org/abs/2411.09535v2. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09535.ActionPlayerSymmetries
public import Papers.arxiv_2411_09535.Defs
public import Papers.arxiv_2411_09535.ModelAndMarkov
public import Papers.arxiv_2411_09535.Z2SymmetryDynamics
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall

/-!
# Reactive Strategies, Appendix (A.1)–(A.2) Memory-1 Flows, and Counting Invariance (Theorem 2.2)

This module formalizes Sections 2.1 and 4.2.1 (`main.tex:174-196, 1362-1397`), Appendix A.1–A.2
(`main.tex:2059-2076`), Theorem 2.2 (`main.tex:283-285`), and the donation-game counterexamples for
Theorems 4.1 & 4.2 (`main.tex:1267, 1273`) of `arXiv:2411.09535v2` under standard Lean axioms:

* **Sections 2.1 & 4.2.1 (Reactive strategies)**: `ReactiveSpace`, Eq. (2.2) Press–Dyson reduction,
  Eq. (4.6), explicit reactive vector fields, conservation of $(1 - p_1)^2 + p_2^2$, and opposite
  flow signs.
* **Appendix A.1–A.2 & Theorem 2.2**: explicit rational memory-1 adaptive dynamics
  (`mem1DenomQuad`, `mem1AppendixDenom`, `mem1AppendixNum`, `mem1AppendixField`), invariance of
  the counting-strategy subspace $p_{CD} = p_{DC}$ along memory-1 trajectories, and interior
  donation-game trajectory counterexamples to the two literal coordinate/sign misprints in
  Theorems 4.1 & 4.2.
-/

public section

namespace Papers.arxiv_2411_09535

open Matrix BigOperators

/-! ### Sections 2.1 & 4.2.1: Reactive Strategies (`main.tex:174-196, 1362-1397`) -/

/-- Space $\mathbb{R}^2$ of reactive strategies $\mathbf{p} = (p_1, p_2)$ (`main.tex:181-183`). -/
abbrev ReactiveSpace : Type := EuclideanSpace ℝ (Fin 2)

/-- Embedding of a reactive strategy $(p_1, p_2)$ into `StrategySpace 1` as
$(p_1, p_2, p_1, p_2)$ (`main.tex:181-183`). -/
noncomputable def reactiveToMemory1 (p : ReactiveSpace) : StrategySpace 1 :=
  toStrategy ![p.ofLp 0, p.ofLp 1, p.ofLp 0, p.ofLp 1]

theorem reactiveToMemory1_def (p : ReactiveSpace) :
    reactiveToMemory1 p = toStrategy ![p.ofLp 0, p.ofLp 1, p.ofLp 0, p.ofLp 1] := by rfl

@[simp] theorem reactiveToMemory1_zero (p : ReactiveSpace) :
    (reactiveToMemory1 p).ofLp 0 = p.ofLp 0 := by rw [reactiveToMemory1_def, toStrategy_apply]; rfl
@[simp] theorem reactiveToMemory1_one (p : ReactiveSpace) :
    (reactiveToMemory1 p).ofLp 1 = p.ofLp 1 := by rw [reactiveToMemory1_def, toStrategy_apply]; rfl
@[simp] theorem reactiveToMemory1_two (p : ReactiveSpace) :
    (reactiveToMemory1 p).ofLp 2 = p.ofLp 0 := by rw [reactiveToMemory1_def, toStrategy_apply]; rfl
@[simp] theorem reactiveToMemory1_three (p : ReactiveSpace) :
    (reactiveToMemory1 p).ofLp 3 = p.ofLp 1 := by rw [reactiveToMemory1_def, toStrategy_apply]; rfl

/-- Explicit expected donation-game payoff $A(\mathbf{p}, \mathbf{q})$ between reactive strategies
(`Eq. (2.2)`, `main.tex:193`). -/
noncomputable def reactiveDonationPayoff (b c : ℝ) (p q : ReactiveSpace) : ℝ :=
  (b * ((q.ofLp 0 - q.ofLp 1) * p.ofLp 1 + q.ofLp 1) -
    c * (p.ofLp 1 + (p.ofLp 0 - p.ofLp 1) * q.ofLp 1)) /
  (1 - (p.ofLp 0 - p.ofLp 1) * (q.ofLp 0 - q.ofLp 1))

theorem reactiveDonationPayoff_def (b c : ℝ) (p q : ReactiveSpace) :
    reactiveDonationPayoff b c p q =
      (b * ((q.ofLp 0 - q.ofLp 1) * p.ofLp 1 + q.ofLp 1) -
        c * (p.ofLp 1 + (p.ofLp 0 - p.ofLp 1) * q.ofLp 1)) /
      (1 - (p.ofLp 0 - p.ofLp 1) * (q.ofLp 0 - q.ofLp 1)) := by rfl

/-- Symmetric part $A_s(\mathbf{p}, \mathbf{q})$ of the reactive payoff (`main.tex:1370-1371`). -/
noncomputable def reactiveSymmPayoff (b c : ℝ) (p q : ReactiveSpace) : ℝ :=
  (1 / 2 : ℝ) * (reactiveDonationPayoff b c p q + reactiveDonationPayoff b c q p)

theorem reactiveSymmPayoff_def (b c : ℝ) (p q : ReactiveSpace) :
    reactiveSymmPayoff b c p q =
      (1 / 2 : ℝ) * (reactiveDonationPayoff b c p q + reactiveDonationPayoff b c q p) := by rfl

/-- Anti-symmetric part $A_a(\mathbf{p}, \mathbf{q})$ of the reactive payoff
(`main.tex:1370-1371`). -/
noncomputable def reactiveAntisymmPayoff (b c : ℝ) (p q : ReactiveSpace) : ℝ :=
  (1 / 2 : ℝ) * (reactiveDonationPayoff b c p q - reactiveDonationPayoff b c q p)

theorem reactiveAntisymmPayoff_def (b c : ℝ) (p q : ReactiveSpace) :
    reactiveAntisymmPayoff b c p q =
      (1 / 2 : ℝ) * (reactiveDonationPayoff b c p q - reactiveDonationPayoff b c q p) := by rfl

/-- Symmetric adaptive vector field $\dot{\mathbf{p}}^s$ on `ReactiveSpace` (`main.tex:1380`). -/
noncomputable def reactiveSymmField (b c : ℝ) (p : ReactiveSpace) : ReactiveSpace :=
  gradient (fun x ↦ reactiveSymmPayoff b c x p) p

theorem reactiveSymmField_def (b c : ℝ) (p : ReactiveSpace) :
    reactiveSymmField b c p = gradient (fun x ↦ reactiveSymmPayoff b c x p) p := by rfl

/-- Anti-symmetric adaptive vector field $\dot{\mathbf{p}}^a$ on `ReactiveSpace`
(`main.tex:1380`). -/
noncomputable def reactiveAntisymmField (b c : ℝ) (p : ReactiveSpace) : ReactiveSpace :=
  gradient (fun x ↦ reactiveAntisymmPayoff b c x p) p

theorem reactiveAntisymmField_def (b c : ℝ) (p : ReactiveSpace) :
    reactiveAntisymmField b c p = gradient (fun x ↦ reactiveAntisymmPayoff b c x p) p := by rfl

/-- Conserved circle quantity $(1 - p_1)^2 + p_2^2$ on `ReactiveSpace` (`main.tex:1394`). -/
def reactiveCircleInv (p : ReactiveSpace) : ℝ :=
  (1 - p.ofLp 0) ^ 2 + p.ofLp 1 ^ 2

theorem reactiveCircleInv_def (p : ReactiveSpace) :
    reactiveCircleInv p = (1 - p.ofLp 0) ^ 2 + p.ofLp 1 ^ 2 := by rfl

theorem det_pressDysonMatrix1_eq (x q v : StrategySpace 1) :
    (pressDysonMatrix1 x q v).det =
      -v.ofLp 0 * det3 (x.ofLp 1 * q.ofLp 2) (x.ofLp 1 - 1) (q.ofLp 2)
          (x.ofLp 2 * q.ofLp 1) (x.ofLp 2) (q.ofLp 1 - 1)
          (x.ofLp 3 * q.ofLp 3) (x.ofLp 3) (q.ofLp 3) +
      v.ofLp 1 * det3 (x.ofLp 0 * q.ofLp 0 - 1) (x.ofLp 0 - 1) (q.ofLp 0 - 1)
          (x.ofLp 2 * q.ofLp 1) (x.ofLp 2) (q.ofLp 1 - 1)
          (x.ofLp 3 * q.ofLp 3) (x.ofLp 3) (q.ofLp 3) -
      v.ofLp 2 * det3 (x.ofLp 0 * q.ofLp 0 - 1) (x.ofLp 0 - 1) (q.ofLp 0 - 1)
          (x.ofLp 1 * q.ofLp 2) (x.ofLp 1 - 1) (q.ofLp 2)
          (x.ofLp 3 * q.ofLp 3) (x.ofLp 3) (q.ofLp 3) +
      v.ofLp 3 * det3 (x.ofLp 0 * q.ofLp 0 - 1) (x.ofLp 0 - 1) (q.ofLp 0 - 1)
          (x.ofLp 1 * q.ofLp 2) (x.ofLp 1 - 1) (q.ofLp 2)
          (x.ofLp 2 * q.ofLp 1) (x.ofLp 2) (q.ofLp 1 - 1) := by
  rw [det_fin_four_col3]; simp [pressDysonMatrix1_apply]

/-- **Eq. (2.2) (`\label{eq:payff_reactive}`, `main.tex:190-195`)**: the memory-1 Press–Dyson
payoff of embedded reactive strategies equals `reactiveDonationPayoff`. -/
theorem payoffDet_reactiveToMemory1 (b c : ℝ) {p q : ReactiveSpace}
    (hne : (p.ofLp 0 - p.ofLp 1) * (q.ofLp 0 - q.ofLp 1) ≠ 1) :
    payoffDet 1 (payoffVec 1 (donationStageMatrix b c))
        (reactiveToMemory1 p) (reactiveToMemory1 q) =
      reactiveDonationPayoff b c p q := by
  have hs : 1 - (p.ofLp 0 - p.ofLp 1) * (q.ofLp 0 - q.ofLp 1) ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [payoffDet_one_eq_pressDyson4x4, det_pressDysonMatrix1_eq, det_pressDysonMatrix1_eq,
    reactiveDonationPayoff_def]
  have hrp : ∀ i : Fin 4, roundPair 1 i 0 = i := fun i ↦ by ext; simp
  have hf : ∀ i : Fin 4, (payoffVec 1 (donationStageMatrix b c)).ofLp i =
      stageRoundPayoff (donationStageMatrix b c) i := fun i ↦ by
    simp [payoffVec_apply, hrp]
  simp only [hf, det3_def, reactiveToMemory1_zero, reactiveToMemory1_one, reactiveToMemory1_two,
    reactiveToMemory1_three, onesVec_apply, stageRoundPayoff_zero, stageRoundPayoff_one,
    stageRoundPayoff_two, stageRoundPayoff_three, donationStageMatrix_00, donationStageMatrix_01,
    donationStageMatrix_10, donationStageMatrix_11]
  have hden_ne : -(1 - (p.ofLp 0 - p.ofLp 1) * (q.ofLp 0 - q.ofLp 1)) ^ 2 ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero 2 hs)
  have hden_simp : -1 * (p.ofLp 1 * q.ofLp 0 * (p.ofLp 0 * q.ofLp 1 - (q.ofLp 1 - 1) * p.ofLp 1) -
        (p.ofLp 1 - 1) * (p.ofLp 0 * q.ofLp 1 * q.ofLp 1 - (q.ofLp 1 - 1) *
          (p.ofLp 1 * q.ofLp 1)) +
        q.ofLp 0 * (p.ofLp 0 * q.ofLp 1 * p.ofLp 1 - p.ofLp 0 * (p.ofLp 1 * q.ofLp 1))) +
      1 * ((p.ofLp 0 * q.ofLp 0 - 1) * (p.ofLp 0 * q.ofLp 1 - (q.ofLp 1 - 1) * p.ofLp 1) -
        (p.ofLp 0 - 1) * (p.ofLp 0 * q.ofLp 1 * q.ofLp 1 - (q.ofLp 1 - 1) *
          (p.ofLp 1 * q.ofLp 1)) +
        (q.ofLp 0 - 1) * (p.ofLp 0 * q.ofLp 1 * p.ofLp 1 - p.ofLp 0 * (p.ofLp 1 * q.ofLp 1))) -
      1 * ((p.ofLp 0 * q.ofLp 0 - 1) * ((p.ofLp 1 - 1) * q.ofLp 1 - q.ofLp 0 * p.ofLp 1) -
        (p.ofLp 0 - 1) * (p.ofLp 1 * q.ofLp 0 * q.ofLp 1 - q.ofLp 0 * (p.ofLp 1 * q.ofLp 1)) +
        (q.ofLp 0 - 1) * (p.ofLp 1 * q.ofLp 0 * p.ofLp 1 - (p.ofLp 1 - 1) *
          (p.ofLp 1 * q.ofLp 1))) +
      1 * ((p.ofLp 0 * q.ofLp 0 - 1) * ((p.ofLp 1 - 1) * (q.ofLp 1 - 1) - q.ofLp 0 * p.ofLp 0) -
        (p.ofLp 0 - 1) * (p.ofLp 1 * q.ofLp 0 * (q.ofLp 1 - 1) - q.ofLp 0 *
          (p.ofLp 0 * q.ofLp 1)) +
        (q.ofLp 0 - 1) * (p.ofLp 1 * q.ofLp 0 * p.ofLp 0 - (p.ofLp 1 - 1) *
          (p.ofLp 0 * q.ofLp 1))) =
      -(1 - (p.ofLp 0 - p.ofLp 1) * (q.ofLp 0 - q.ofLp 1)) ^ 2 := by ring
  rw [hden_simp]; field_simp [hs, hden_ne]; ring

/-- **Eq. (4.6) (`\label{eq: reactive strategy symmetric anti-symmetric}`, `main.tex:1375-1378`)**:
explicit formulas for $A_a$ and $A_s$ on reactive strategies. -/
theorem reactiveAntisymm_and_SymmPayoff_eq (b c : ℝ) {p q : ReactiveSpace}
    (hne : (p.ofLp 0 - p.ofLp 1) * (q.ofLp 0 - q.ofLp 1) ≠ 1) :
    reactiveAntisymmPayoff b c p q =
        (b + c) * (p.ofLp 1 * (q.ofLp 0 - q.ofLp 1 - 1) -
          (p.ofLp 0 - p.ofLp 1) * q.ofLp 1 + q.ofLp 1) /
        (2 - 2 * (p.ofLp 0 - p.ofLp 1) * (q.ofLp 0 - q.ofLp 1)) ∧
      reactiveSymmPayoff b c p q =
        (b - c) * (p.ofLp 1 * (q.ofLp 0 - q.ofLp 1) +
          (p.ofLp 0 - p.ofLp 1) * q.ofLp 1 + p.ofLp 1 + q.ofLp 1) /
        (2 - 2 * (p.ofLp 0 - p.ofLp 1) * (q.ofLp 0 - q.ofLp 1)) := by
  have hs1 : 1 - (p.ofLp 0 - p.ofLp 1) * (q.ofLp 0 - q.ofLp 1) ≠ 0 := sub_ne_zero.mpr hne.symm
  have hs2 : 1 - (q.ofLp 0 - q.ofLp 1) * (p.ofLp 0 - p.ofLp 1) ≠ 0 := by rwa [mul_comm]
  have hs3 : 2 - 2 * (p.ofLp 0 - p.ofLp 1) * (q.ofLp 0 - q.ofLp 1) ≠ 0 := fun h ↦ hs1 (by linarith)
  rw [reactiveAntisymmPayoff_def, reactiveSymmPayoff_def, reactiveDonationPayoff_def,
    reactiveDonationPayoff_def]
  constructor <;> (field_simp [hs1, hs2, hs3]; ring)

private theorem differentiableAt_reactivePayoff (b c : ℝ) (p : ReactiveSpace)
    (hne : 1 - (p.ofLp 0 - p.ofLp 1) ^ 2 ≠ 0) :
    DifferentiableAt ℝ (fun x ↦ reactiveSymmPayoff b c x p) p ∧
      DifferentiableAt ℝ (fun x ↦ reactiveAntisymmPayoff b c x p) p := by
  have h0 : DifferentiableAt ℝ (fun x : ReactiveSpace ↦ x.ofLp 0) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
  have h1 : DifferentiableAt ℝ (fun x : ReactiveSpace ↦ x.ofLp 1) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  have hl : DifferentiableAt ℝ (fun x ↦ reactiveDonationPayoff b c x p) p := by
    simp_rw [reactiveDonationPayoff_def]
    exact differentiableAt_div_real
      (((((differentiableAt_const _).mul h1).add_const _).const_mul b).sub
        ((h1.add ((h0.sub h1).mul_const _)).const_mul c))
      ((differentiableAt_const (1 : ℝ)).sub ((h0.sub h1).mul_const _)) (by simpa [sq] using hne)
  have hr : DifferentiableAt ℝ (fun x ↦ reactiveDonationPayoff b c p x) p := by
    simp_rw [reactiveDonationPayoff_def]
    exact differentiableAt_div_real
      (((((h0.sub h1).mul_const _).add h1).const_mul b).sub
        (((differentiableAt_const _).add ((differentiableAt_const _).mul h1)).const_mul c))
      ((differentiableAt_const (1 : ℝ)).sub ((differentiableAt_const _).mul (h0.sub h1)))
      (by simpa [sq] using hne)
  exact ⟨by simp_rw [reactiveSymmPayoff_def]; exact (hl.add hr).const_mul _,
    by simp_rw [reactiveAntisymmPayoff_def]; exact (hl.sub hr).const_mul _⟩

/-- Explicit formulas for the symmetric and anti-symmetric reactive vector fields
(`main.tex:1382-1392`). -/
theorem reactiveFields_eq (b c : ℝ) {p : ReactiveSpace}
    (h1 : 1 - p.ofLp 0 + p.ofLp 1 ≠ 0) (h2 : (p.ofLp 0 - p.ofLp 1) ^ 2 ≠ 1) :
    reactiveSymmField b c p =
        WithLp.toLp 2 ![(b - c) * p.ofLp 1 / (2 * (1 - p.ofLp 0 + p.ofLp 1) ^ 2),
          (b - c) * (1 - p.ofLp 0) / (2 * (1 - p.ofLp 0 + p.ofLp 1) ^ 2)] ∧
      reactiveAntisymmField b c p =
        WithLp.toLp 2 ![(b + c) * p.ofLp 1 / (2 * ((p.ofLp 0 - p.ofLp 1) ^ 2 - 1)),
          (b + c) * (1 - p.ofLp 0) / (2 * ((p.ofLp 0 - p.ofLp 1) ^ 2 - 1))] := by
  have hden : 1 - (p.ofLp 0 - p.ofLp 1) ^ 2 ≠ 0 := fun h ↦ h2 (by linarith)
  have hden2 : (p.ofLp 0 - p.ofLp 1) ^ 2 - 1 ≠ 0 := sub_ne_zero.mpr h2
  have h1' : 1 + p.ofLp 0 - p.ofLp 1 ≠ 0 := fun hz ↦
    hden (by linear_combination (1 - p.ofLp 0 + p.ofLp 1) * hz)
  obtain ⟨hds, hda⟩ := differentiableAt_reactivePayoff b c p hden
  set r := p.ofLp 0 - p.ofLp 1
  have hr0 : -r * p.ofLp 0 + (1 + r * p.ofLp 1) ≠ 0 := fun h ↦ hden (by dsimp [r]; linarith)
  have hr1 : r * p.ofLp 1 + (1 - r * p.ofLp 0) ≠ 0 := fun h ↦ hden (by dsimp [r]; linarith)
  have hr0' : -r * p.ofLp 0 + (1 + r * p.ofLp 1) = (1 - p.ofLp 0 + p.ofLp 1) *
      (1 + p.ofLp 0 - p.ofLp 1) := by dsimp [r]; ring
  have hr1' : r * p.ofLp 1 + (1 - r * p.ofLp 0) = (1 - p.ofLp 0 + p.ofLp 1) *
      (1 + p.ofLp 0 - p.ofLp 1) := by dsimp [r]; ring
  have hr0'' : -r * p.ofLp 0 + (1 + r * p.ofLp 1) = -((p.ofLp 0 - p.ofLp 1) ^ 2 - 1) := by
    dsimp [r]; ring
  have hr1'' : r * p.ofLp 1 + (1 - r * p.ofLp 0) = -((p.ofLp 0 - p.ofLp 1) ^ 2 - 1) := by
    dsimp [r]; ring
  have hden2' : (p.ofLp 0 - p.ofLp 1) ^ 2 - 1 ≠ 0 := hden2
  constructor
  · rw [reactiveSymmField_def]; ext i; fin_cases i
    · have heq : (fun t ↦ reactiveSymmPayoff b c (updateCoord p 0 t) p) =
          fun x ↦ (((-c * p.ofLp 1 / 2 + b * p.ofLp 1 / 2) * x +
            (b * (r * p.ofLp 1 + p.ofLp 1) - c * (p.ofLp 1 - p.ofLp 1 * p.ofLp 1) +
              b * (-p.ofLp 1 * p.ofLp 1 + p.ofLp 1) - c * (p.ofLp 1 + r * p.ofLp 1)) / 2) /
            (-r * x + (1 + r * p.ofLp 1))) := by
        ext t
        simp only [reactiveSymmPayoff_def, reactiveDonationPayoff_def, updateCoord_apply,
          Fin.reduceEq, ↓reduceIte]
        rw [show 1 - (t - p.ofLp 1) * r = -r * t + (1 + r * p.ofLp 1) by ring,
          show 1 - r * (t - p.ofLp 1) = -r * t + (1 + r * p.ofLp 1) by ring]
        dsimp [r]; ring
      have hd0 : HasDerivAt (fun t ↦ reactiveSymmPayoff b c (updateCoord p 0 t) p)
          ((b - c) * p.ofLp 1 / (2 * (1 - p.ofLp 0 + p.ofLp 1) ^ 2)) (p.ofLp 0) := by
        rw [heq]
        convert hasDerivAt_linFrac (-c * p.ofLp 1 / 2 + b * p.ofLp 1 / 2)
          ((b * (r * p.ofLp 1 + p.ofLp 1) - c * (p.ofLp 1 - p.ofLp 1 * p.ofLp 1) +
            b * (-p.ofLp 1 * p.ofLp 1 + p.ofLp 1) - c * (p.ofLp 1 + r * p.ofLp 1)) / 2)
          (-r) (1 + r * p.ofLp 1) (p.ofLp 0) hr0 using 1
        rw [hr0']; dsimp [r]; field_simp [h1, h1']; ring
      simpa using gradient_apply_of_hasDerivAt_update hds 0 hd0
    · have heq : (fun t ↦ reactiveSymmPayoff b c (updateCoord p 1 t) p) =
          fun x ↦ (((b - c) * (p.ofLp 0 - 2 * p.ofLp 1 + 1) / 2) * x +
            ((b - c) * (p.ofLp 0 * p.ofLp 1 + p.ofLp 1) / 2)) /
            (r * x + (1 - r * p.ofLp 0)) := by
        ext t
        simp only [reactiveSymmPayoff_def, reactiveDonationPayoff_def, updateCoord_apply,
          Fin.reduceEq, ↓reduceIte]
        rw [show 1 - (p.ofLp 0 - t) * r = r * t + (1 - r * p.ofLp 0) by ring,
          show 1 - r * (p.ofLp 0 - t) = r * t + (1 - r * p.ofLp 0) by ring]
        dsimp [r]; ring
      have hd1 : HasDerivAt (fun t ↦ reactiveSymmPayoff b c (updateCoord p 1 t) p)
          ((b - c) * (1 - p.ofLp 0) / (2 * (1 - p.ofLp 0 + p.ofLp 1) ^ 2)) (p.ofLp 1) := by
        rw [heq]
        convert hasDerivAt_linFrac ((b - c) * (p.ofLp 0 - 2 * p.ofLp 1 + 1) / 2)
          ((b - c) * (p.ofLp 0 * p.ofLp 1 + p.ofLp 1) / 2)
          r (1 - r * p.ofLp 0) (p.ofLp 1) hr1 using 1
        rw [hr1']; dsimp [r]; field_simp [h1, h1']; ring
      simpa using gradient_apply_of_hasDerivAt_update hds 1 hd1
  · rw [reactiveAntisymmField_def]; ext i; fin_cases i
    · have heq : (fun t ↦ reactiveAntisymmPayoff b c (updateCoord p 0 t) p) =
          fun x ↦ ((-(b + c) * p.ofLp 1 / 2) * x +
            ((b + c) * p.ofLp 0 * p.ofLp 1 / 2)) /
            (-r * x + (1 + r * p.ofLp 1)) := by
        ext t
        simp only [reactiveAntisymmPayoff_def, reactiveDonationPayoff_def, updateCoord_apply,
          Fin.reduceEq, ↓reduceIte]
        rw [show 1 - (t - p.ofLp 1) * r = -r * t + (1 + r * p.ofLp 1) by ring,
          show 1 - r * (t - p.ofLp 1) = -r * t + (1 + r * p.ofLp 1) by ring]
        dsimp [r]; ring
      have hd0 : HasDerivAt (fun t ↦ reactiveAntisymmPayoff b c (updateCoord p 0 t) p)
          ((b + c) * p.ofLp 1 / (2 * ((p.ofLp 0 - p.ofLp 1) ^ 2 - 1))) (p.ofLp 0) := by
        rw [heq]
        convert hasDerivAt_linFrac (-(b + c) * p.ofLp 1 / 2)
          ((b + c) * p.ofLp 0 * p.ofLp 1 / 2) (-r) (1 + r * p.ofLp 1) (p.ofLp 0) hr0 using 1
        rw [hr0'', neg_sq]; field_simp [hden2']; dsimp [r]; ring
      simpa using gradient_apply_of_hasDerivAt_update hda 0 hd0
    · have heq : (fun t ↦ reactiveAntisymmPayoff b c (updateCoord p 1 t) p) =
          fun x ↦ ((-(b + c) * (1 - p.ofLp 0) / 2) * x +
            ((b + c) * (1 - p.ofLp 0) * p.ofLp 1 / 2)) /
            (r * x + (1 - r * p.ofLp 0)) := by
        ext t
        simp only [reactiveAntisymmPayoff_def, reactiveDonationPayoff_def, updateCoord_apply,
          Fin.reduceEq, ↓reduceIte]
        rw [show 1 - (p.ofLp 0 - t) * r = r * t + (1 - r * p.ofLp 0) by ring,
          show 1 - r * (p.ofLp 0 - t) = r * t + (1 - r * p.ofLp 0) by ring]
        dsimp [r]; ring
      have hd1 : HasDerivAt (fun t ↦ reactiveAntisymmPayoff b c (updateCoord p 1 t) p)
          ((b + c) * (1 - p.ofLp 0) / (2 * ((p.ofLp 0 - p.ofLp 1) ^ 2 - 1))) (p.ofLp 1) := by
        rw [heq]
        convert hasDerivAt_linFrac (-(b + c) * (1 - p.ofLp 0) / 2)
          ((b + c) * (1 - p.ofLp 0) * p.ofLp 1 / 2) r (1 - r * p.ofLp 0) (p.ofLp 1) hr1 using 1
        rw [hr1'', neg_sq]; field_simp [hden2']; dsimp [r]; ring
      simpa using gradient_apply_of_hasDerivAt_update hda 1 hd1

/-- Both $\dot{\mathbf{p}}^s$ and $\dot{\mathbf{p}}^a$ conserve $(1 - p_1)^2 + p_2^2$ and point in
strictly opposite directions along the invariant circles when $0 < c < b$ on $(0, 1)^2$
(`main.tex:1394`). -/
theorem reactiveCircleInv_conserved_and_opposite (b c : ℝ) {p : ReactiveSpace}
    (hp0 : p.ofLp 0 ∈ Set.Ioo (0 : ℝ) 1) (hp1 : p.ofLp 1 ∈ Set.Ioo (0 : ℝ) 1) :
    inner ℝ (gradient reactiveCircleInv p) (reactiveSymmField b c p) = 0 ∧
      inner ℝ (gradient reactiveCircleInv p) (reactiveAntisymmField b c p) = 0 ∧
      (0 < c → c < b →
        inner ℝ (reactiveSymmField b c p) (reactiveAntisymmField b c p) < 0) := by
  have h1 : 1 - p.ofLp 0 + p.ofLp 1 ≠ 0 := by linarith [hp0.2, hp1.1]
  have hsq : (p.ofLp 0 - p.ofLp 1) ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_lt]
    exact ⟨by linarith [hp0.1, hp1.2], by linarith [hp0.2, hp1.1]⟩
  have hgrad : gradient reactiveCircleInv p =
      WithLp.toLp 2 ![-2 * (1 - p.ofLp 0), 2 * p.ofLp 1] := by
    have hd : DifferentiableAt ℝ reactiveCircleInv p := by
      have hr : reactiveCircleInv = fun x : ReactiveSpace ↦ (1 - x.ofLp 0) ^ 2 + x.ofLp 1 ^ 2 :=
        funext reactiveCircleInv_def
      rw [hr]
      exact ((differentiableAt_const (1 : ℝ)).sub
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt).pow 2 |>.add
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.pow 2)
    ext i; fin_cases i
    · have heq : (fun t ↦ reactiveCircleInv (updateCoord p 0 t)) =
          fun x ↦ 0 * x ^ 3 + 1 * x ^ 2 + (-2) * x + (1 + p.ofLp 1 ^ 2) := by
        ext t; simp only [reactiveCircleInv_def, updateCoord_apply, Fin.reduceEq, ↓reduceIte]; ring
      have hd0 : HasDerivAt (fun t ↦ reactiveCircleInv (updateCoord p 0 t))
          (-2 * (1 - p.ofLp 0)) (p.ofLp 0) := by
        rw [heq]
        convert hasDerivAt_poly3 0 1 (-2) (1 + p.ofLp 1 ^ 2) (p.ofLp 0) using 1; ring
      simpa using gradient_apply_of_hasDerivAt_update hd 0 hd0
    · have heq : (fun t ↦ reactiveCircleInv (updateCoord p 1 t)) =
          fun x ↦ 0 * x ^ 3 + 1 * x ^ 2 + 0 * x + (1 - p.ofLp 0) ^ 2 := by
        ext t; simp only [reactiveCircleInv_def, updateCoord_apply, Fin.reduceEq, ↓reduceIte]; ring
      have hd1 : HasDerivAt (fun t ↦ reactiveCircleInv (updateCoord p 1 t))
          (2 * p.ofLp 1) (p.ofLp 1) := by
        rw [heq]
        convert hasDerivAt_poly3 0 1 0 ((1 - p.ofLp 0) ^ 2) (p.ofLp 1) using 1; ring
      simpa using gradient_apply_of_hasDerivAt_update hd 1 hd1
  obtain ⟨hs, ha⟩ := reactiveFields_eq b c h1 hsq.ne
  rw [hgrad, hs, ha]
  refine ⟨?_, ?_, fun hc hcb ↦ ?_⟩
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  · rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h01 : 0 < 1 - p.ofLp 0 := by linarith [hp0.2]
    have hsum_pos : 0 < p.ofLp 1 ^ 2 + (1 - p.ofLp 0) ^ 2 := by positivity
    have hd1 : 0 < 2 * (1 - p.ofLp 0 + p.ofLp 1) ^ 2 := by positivity
    have hd2 : 2 * ((p.ofLp 0 - p.ofLp 1) ^ 2 - 1) < 0 := by linarith
    have hcomm : ((b + c) * p.ofLp 1 / (2 * ((p.ofLp 0 - p.ofLp 1) ^ 2 - 1))) *
        ((b - c) * p.ofLp 1 / (2 * (1 - p.ofLp 0 + p.ofLp 1) ^ 2)) +
        ((b + c) * (1 - p.ofLp 0) / (2 * ((p.ofLp 0 - p.ofLp 1) ^ 2 - 1))) *
        ((b - c) * (1 - p.ofLp 0) / (2 * (1 - p.ofLp 0 + p.ofLp 1) ^ 2)) =
        ((b - c) * (b + c) * (p.ofLp 1 ^ 2 + (1 - p.ofLp 0) ^ 2)) /
        ((2 * (1 - p.ofLp 0 + p.ofLp 1) ^ 2) * (2 * ((p.ofLp 0 - p.ofLp 1) ^ 2 - 1))) := by
      field_simp [hd1.ne', hd2.ne]
    rw [hcomm]
    have hbc : 0 < b - c := by linarith
    have hbpc : 0 < b + c := by linarith
    exact div_neg_of_pos_of_neg (by positivity) (mul_neg_of_pos_of_neg hd1 hd2)

/-! ### Appendix (A.1)–(A.2), Theorem 2.2, and Typo Counterexamples for Theorems 4.1 & 4.2 -/

/-- Quadratic factor of the memory-1 Press–Dyson diagonal denominator (`main.tex:1486, 2073`). -/
def mem1DenomQuad (p : StrategySpace 1) : ℝ :=
  (-2 * p.ofLp 0 + p.ofLp 1 + p.ofLp 2 + 1) * p.ofLp 3 ^ 2 +
    2 * (p.ofLp 0 ^ 2 - p.ofLp 1 * p.ofLp 2 - 1) * p.ofLp 3 -
    (p.ofLp 0 - 1) *
      (-2 * p.ofLp 2 * p.ofLp 1 + p.ofLp 1 + p.ofLp 2 + p.ofLp 0 * (p.ofLp 1 + p.ofLp 2 - 1) - 1)

theorem mem1DenomQuad_def (p : StrategySpace 1) :
    mem1DenomQuad p =
      (-2 * p.ofLp 0 + p.ofLp 1 + p.ofLp 2 + 1) * p.ofLp 3 ^ 2 +
        2 * (p.ofLp 0 ^ 2 - p.ofLp 1 * p.ofLp 2 - 1) * p.ofLp 3 -
        (p.ofLp 0 - 1) * (-2 * p.ofLp 2 * p.ofLp 1 + p.ofLp 1 + p.ofLp 2 +
          p.ofLp 0 * (p.ofLp 1 + p.ofLp 2 - 1) - 1) := by rfl

/-- Denominator $A$ in Appendix Eq. (A.2) (`main.tex:2072-2075`). -/
def mem1AppendixDenom (p : StrategySpace 1) : ℝ :=
  (p.ofLp 1 - p.ofLp 2 - 1) * (mem1DenomQuad p) ^ 2

theorem mem1AppendixDenom_def (p : StrategySpace 1) :
    mem1AppendixDenom p = (p.ofLp 1 - p.ofLp 2 - 1) * (mem1DenomQuad p) ^ 2 := by rfl

/-- Polynomial numerators of Appendix Eq. (A.1) (`\label{eq: adaptive dynamics general form}`,
`main.tex:2063-2068`). -/
def mem1AppendixNum (f p : StrategySpace 1) : Fin 4 → ℝ
  | ⟨0, _⟩ =>
    let pCC := p.ofLp 0; let pCD := p.ofLp 1; let pDC := p.ofLp 2; let pDD := p.ofLp 3;
    let f1 := f.ofLp 0; let f2 := f.ofLp 1; let f3 := f.ofLp 2; let f4 := f.ofLp 3;
    pDD * (2 * pCD * pDC - (pCD + pDC) * pDD + pDD) *
      (-f3 * pCC ^ 2 + f3 * pCD * pCC ^ 2 - f1 * pCD ^ 2 * pCC + f1 * pDC ^ 2 * pCC -
        f1 * pCC + f3 * pCC + 2 * f1 * pCD * pCC - f3 * pCD * pCC + f3 * pDC * pCC -
        f3 * pCD * pDC * pCC - f1 * pCD * pDC ^ 2 +
        (f3 * (pCC - pDC - 1) + f1 * (-pCD + pDC + 1)) * pDD ^ 2 +
        f1 * pCD ^ 2 * pDC - f3 * pDC - f1 * pCD * pDC + f3 * pCD * pDC -
        f4 * (pCD - pDC - 1) * (pCC ^ 2 - (pCD + pDC + 1) * pCC + pCD * pDC + 1) -
        (f3 * (pCC * (pCC + pCD - 1) - (pCC + pCD) * pDC - 1) -
          2 * f1 * pCC * (pCD - pDC - 1)) * pDD +
        f2 * ((pCD - pCC) * pDD ^ 2 +
          (pCC ^ 2 + (-pCD + pDC + 1) * pCC - pCD * pDC - 1) * pDD -
          (pCC - 1) * (-pDC * pCD + pCD + pCC * pDC - 1)))
  | ⟨1, _⟩ =>
    let pCC := p.ofLp 0; let pCD := p.ofLp 1; let pDC := p.ofLp 2; let pDD := p.ofLp 3;
    let f1 := f.ofLp 0; let f2 := f.ofLp 1; let f3 := f.ofLp 2; let f4 := f.ofLp 3;
    -(pCC - 1) * (pCC - pDD + 1) * pDD *
      ((f3 * (pCC - pDC - 1) + f1 * (-pCD + pDC + 1)) * pDD ^ 2 +
        (2 * f1 * (pCD - pDC - 1) * pDC + f3 * (-pCC ^ 2 + pDC ^ 2 + pDC + 1)) * pDD +
        f4 * (pCD - pDC - 1) * ((pCC - pDC) ^ 2 + pDC - 1) +
        pDC * (f3 * (pCC - 1) * (pCC - pDC) + f1 * (pDC ^ 2 - pCD * pDC + pCD - 1)) +
        f2 * ((pCD - pCC) * pDD ^ 2 + (pCC ^ 2 + pDC ^ 2 - 2 * pCD * pDC + pDC - 1) * pDD -
          (pCC - 1) * (pDC ^ 2 - 2 * pCD * pDC + pDC + pCC * (pCD - 1) + pCD - 1)))
  | ⟨2, _⟩ =>
    let pCC := p.ofLp 0; let pCD := p.ofLp 1; let pDC := p.ofLp 2; let pDD := p.ofLp 3;
    let f1 := f.ofLp 0; let f2 := f.ofLp 1; let f3 := f.ofLp 2; let f4 := f.ofLp 3;
    (pCC - 1) * (pCC - pDD + 1) * pDD *
      (f1 * pCD ^ 3 - 2 * f1 * pCD ^ 2 + f3 * pCD ^ 2 - f3 * pCC * pCD ^ 2 -
        f1 * pDC * pCD ^ 2 + f1 * pCD - f3 * pCD + f3 * pCC * pCD + f1 * pDC * pCD -
        2 * f3 * pDC * pCD + 2 * f3 * pCC * pDC * pCD +
        (f1 * (pCD - pDC - 1) + f3 * (-pCC + pDC + 1)) * pDD ^ 2 -
        f4 * ((pCC - pCD) ^ 2 + pCD - 1) * (pCD - pDC - 1) - f3 * pCC ^ 2 * pDC + f3 * pDC +
        (2 * f1 * pCD * (-pCD + pDC + 1) +
          f3 * (pCC ^ 2 + pCD * (pCD - 2 * pDC - 1) - 1)) * pDD +
        f2 * ((pCD - pDD - 1) * pCC ^ 2 + (-pCD ^ 2 + pCD + pDD ^ 2) * pCC -
          2 * pCD + pDD + pCD * (pCD - pDD) * (pDD + 1) + 1))
  | ⟨3, _⟩ =>
    let pCC := p.ofLp 0; let pCD := p.ofLp 1; let pDC := p.ofLp 2; let pDD := p.ofLp 3;
    let f1 := f.ofLp 0; let f2 := f.ofLp 1; let f3 := f.ofLp 2; let f4 := f.ofLp 3;
    -(pCC - 1) * (-2 * pDC * pCD + pCD + pDC + pCC * (pCD + pDC - 1) - 1) *
      ((f3 * (pCD - pCC) + f1 * (-pCD + pDC + 1)) * pDD ^ 2 +
        (f3 * (pCC - 1) * (pCC - pCD + 2) + f3 * (pCC - pCD - 1) * pDC +
          f1 * ((pCD - 1) ^ 2 - pDC ^ 2)) * pDD +
        pDC * (f1 * pCD * (-pCD + pDC + 1) - f3 * (pCC - 1) * (pCC - pCD + 1)) -
        f4 * (pCD - pDC - 1) * (pCC ^ 2 - 2 * pDD * pCC - pCD * pDC +
          (pCD + pDC + 1) * pDD - 1) +
        f2 * ((pCD - pDD - 1) * pCC ^ 2 - pCD * (pDC + pDD) * pCC +
          pDD * (pDC + pDD + 1) * pCC - pCD + (pCD - pDD) * (pDD * pDC + pDC + pDD) + 1))

@[simp]
theorem mem1AppendixNum_zero (f p : StrategySpace 1) :
    mem1AppendixNum f p 0 =
      let pCC := p.ofLp 0; let pCD := p.ofLp 1; let pDC := p.ofLp 2; let pDD := p.ofLp 3;
      let f1 := f.ofLp 0; let f2 := f.ofLp 1; let f3 := f.ofLp 2; let f4 := f.ofLp 3;
      pDD * (2 * pCD * pDC - (pCD + pDC) * pDD + pDD) *
        (-f3 * pCC ^ 2 + f3 * pCD * pCC ^ 2 - f1 * pCD ^ 2 * pCC + f1 * pDC ^ 2 * pCC -
          f1 * pCC + f3 * pCC + 2 * f1 * pCD * pCC - f3 * pCD * pCC + f3 * pDC * pCC -
          f3 * pCD * pDC * pCC - f1 * pCD * pDC ^ 2 +
          (f3 * (pCC - pDC - 1) + f1 * (-pCD + pDC + 1)) * pDD ^ 2 +
          f1 * pCD ^ 2 * pDC - f3 * pDC - f1 * pCD * pDC + f3 * pCD * pDC -
          f4 * (pCD - pDC - 1) * (pCC ^ 2 - (pCD + pDC + 1) * pCC + pCD * pDC + 1) -
          (f3 * (pCC * (pCC + pCD - 1) - (pCC + pCD) * pDC - 1) -
            2 * f1 * pCC * (pCD - pDC - 1)) * pDD +
          f2 * ((pCD - pCC) * pDD ^ 2 +
            (pCC ^ 2 + (-pCD + pDC + 1) * pCC - pCD * pDC - 1) * pDD -
            (pCC - 1) * (-pDC * pCD + pCD + pCC * pDC - 1))) := by rfl

@[simp]
theorem mem1AppendixNum_one (f p : StrategySpace 1) :
    mem1AppendixNum f p 1 =
      let pCC := p.ofLp 0; let pCD := p.ofLp 1; let pDC := p.ofLp 2; let pDD := p.ofLp 3;
      let f1 := f.ofLp 0; let f2 := f.ofLp 1; let f3 := f.ofLp 2; let f4 := f.ofLp 3;
      -(pCC - 1) * (pCC - pDD + 1) * pDD *
        ((f3 * (pCC - pDC - 1) + f1 * (-pCD + pDC + 1)) * pDD ^ 2 +
          (2 * f1 * (pCD - pDC - 1) * pDC + f3 * (-pCC ^ 2 + pDC ^ 2 + pDC + 1)) * pDD +
          f4 * (pCD - pDC - 1) * ((pCC - pDC) ^ 2 + pDC - 1) +
          pDC * (f3 * (pCC - 1) * (pCC - pDC) + f1 * (pDC ^ 2 - pCD * pDC + pCD - 1)) +
          f2 * ((pCD - pCC) * pDD ^ 2 + (pCC ^ 2 + pDC ^ 2 - 2 * pCD * pDC + pDC - 1) * pDD -
            (pCC - 1) * (pDC ^ 2 - 2 * pCD * pDC + pDC + pCC * (pCD - 1) + pCD - 1))) := by rfl

@[simp]
theorem mem1AppendixNum_two (f p : StrategySpace 1) :
    mem1AppendixNum f p 2 =
      let pCC := p.ofLp 0; let pCD := p.ofLp 1; let pDC := p.ofLp 2; let pDD := p.ofLp 3;
      let f1 := f.ofLp 0; let f2 := f.ofLp 1; let f3 := f.ofLp 2; let f4 := f.ofLp 3;
      (pCC - 1) * (pCC - pDD + 1) * pDD *
        (f1 * pCD ^ 3 - 2 * f1 * pCD ^ 2 + f3 * pCD ^ 2 - f3 * pCC * pCD ^ 2 -
          f1 * pDC * pCD ^ 2 + f1 * pCD - f3 * pCD + f3 * pCC * pCD + f1 * pDC * pCD -
          2 * f3 * pDC * pCD + 2 * f3 * pCC * pDC * pCD +
          (f1 * (pCD - pDC - 1) + f3 * (-pCC + pDC + 1)) * pDD ^ 2 -
          f4 * ((pCC - pCD) ^ 2 + pCD - 1) * (pCD - pDC - 1) - f3 * pCC ^ 2 * pDC + f3 * pDC +
          (2 * f1 * pCD * (-pCD + pDC + 1) +
            f3 * (pCC ^ 2 + pCD * (pCD - 2 * pDC - 1) - 1)) * pDD +
          f2 * ((pCD - pDD - 1) * pCC ^ 2 + (-pCD ^ 2 + pCD + pDD ^ 2) * pCC -
            2 * pCD + pDD + pCD * (pCD - pDD) * (pDD + 1) + 1)) := by rfl

@[simp]
theorem mem1AppendixNum_three (f p : StrategySpace 1) :
    mem1AppendixNum f p 3 =
      let pCC := p.ofLp 0; let pCD := p.ofLp 1; let pDC := p.ofLp 2; let pDD := p.ofLp 3;
      let f1 := f.ofLp 0; let f2 := f.ofLp 1; let f3 := f.ofLp 2; let f4 := f.ofLp 3;
      -(pCC - 1) * (-2 * pDC * pCD + pCD + pDC + pCC * (pCD + pDC - 1) - 1) *
        ((f3 * (pCD - pCC) + f1 * (-pCD + pDC + 1)) * pDD ^ 2 +
          (f3 * (pCC - 1) * (pCC - pCD + 2) + f3 * (pCC - pCD - 1) * pDC +
            f1 * ((pCD - 1) ^ 2 - pDC ^ 2)) * pDD +
          pDC * (f1 * pCD * (-pCD + pDC + 1) - f3 * (pCC - 1) * (pCC - pCD + 1)) -
          f4 * (pCD - pDC - 1) * (pCC ^ 2 - 2 * pDD * pCC - pCD * pDC +
            (pCD + pDC + 1) * pDD - 1) +
          f2 * ((pCD - pDD - 1) * pCC ^ 2 - pCD * (pDC + pDD) * pCC +
            pDD * (pDC + pDD + 1) * pCC - pCD +
            (pCD - pDD) * (pDD * pDC + pDC + pDD) + 1)) := by rfl

/-- Explicit rational vector field of Appendix Eqs. (A.1)–(A.2) (`main.tex:2062-2075`). -/
noncomputable def mem1AppendixField (f p : StrategySpace 1) : StrategySpace 1 :=
  toStrategy fun i ↦ mem1AppendixNum f p i / mem1AppendixDenom p

theorem mem1AppendixField_def (f p : StrategySpace 1) :
    mem1AppendixField f p = toStrategy fun i ↦ mem1AppendixNum f p i / mem1AppendixDenom p := by
  rfl

/-- Factorization of `pressDysonDet 1 (onesVec 1) p p` into `-(p_1 - p_2 - 1) * mem1DenomQuad p`. -/
theorem pressDysonDet_one_onesVec_diag_eq (p : StrategySpace 1) :
    pressDysonDet 1 (onesVec 1) p p = -(p.ofLp 1 - p.ofLp 2 - 1) * mem1DenomQuad p := by
  rw [pressDysonDet_one_eq_det_pressDysonMatrix1, det_fin_four_col3, mem1DenomQuad_def]
  simp [pressDysonMatrix1_apply, det3_def]; ring

private noncomputable def detSlice1 (v p : StrategySpace 1) (i : Fin 4) (t : ℝ) : ℝ :=
  (pressDysonMatrix1 (updateCoord p i t) p v).det

private theorem pressDysonMatrix1_updateCoord_ne (p q v : StrategySpace 1) {i r : Fin 4}
    (hr : r ≠ i) (t : ℝ) (j : Fin 4) :
    pressDysonMatrix1 (updateCoord p i t) q v r j = pressDysonMatrix1 p q v r j := by
  fin_cases r <;> fin_cases i <;>
    first
    | exact absurd rfl hr
    | (fin_cases j <;> simp [pressDysonMatrix1_apply, updateCoord_apply])

private theorem hasDerivAt_detSlice1 (v p : StrategySpace 1) (i : Fin 4) :
    HasDerivAt (detSlice1 v p i) (detSlice1 v p i 1 - detSlice1 v p i 0) (p.ofLp i) := by
  let M₀ := pressDysonMatrix1 (updateCoord p i 0) p v
  let dRow : Fin 4 → ℝ := fun j ↦
    pressDysonMatrix1 (updateCoord p i 1) p v i j -
      pressDysonMatrix1 (updateCoord p i 0) p v i j
  have haff : ∀ t : ℝ, detSlice1 v p i t =
      (M₀.updateRow i (t • dRow + fun j ↦ M₀ i j)).det := by
    intro t; dsimp [detSlice1]; congr 1; ext r j
    by_cases hr : r = i
    · subst hr
      simp only [M₀, dRow, Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fin_cases r <;> fin_cases j <;> simp [pressDysonMatrix1_apply] <;> ring
    · simp only [M₀, Matrix.updateRow_ne hr]
      rw [pressDysonMatrix1_updateCoord_ne p p v hr t j,
        pressDysonMatrix1_updateCoord_ne p p v hr 0 j]
  have hlin : detSlice1 v p i = fun t ↦ (M₀.updateRow i dRow).det * t + M₀.det := by
    ext t
    rw [haff, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    ring
  have hc : (M₀.updateRow i dRow).det = detSlice1 v p i 1 - detSlice1 v p i 0 := by
    have h1 := congrFun hlin 1; have h0 := congrFun hlin 0; linarith
  rw [hlin, hc]
  simpa using ((hasDerivAt_id (p.ofLp i)).const_mul _).add_const M₀.det

private theorem eq_mem1AppendixNum_aux (f p : StrategySpace 1) (i : Fin 4)
    (hf1 : p.ofLp 1 - p.ofLp 2 - 1 ≠ 0) (hf2 : mem1DenomQuad p ≠ 0) :
    mem1AppendixNum f p i / mem1AppendixDenom p =
      ((detSlice1 f p i 1 - detSlice1 f p i 0) * (-(p.ofLp 1 - p.ofLp 2 - 1) * mem1DenomQuad p) -
        (pressDysonMatrix1 p p f).det *
          (detSlice1 (onesVec 1) p i 1 - detSlice1 (onesVec 1) p i 0)) /
          (-(p.ofLp 1 - p.ofLp 2 - 1) * mem1DenomQuad p) ^ 2 := by
  rw [mem1AppendixDenom_def]
  field_simp [hf1, hf2]
  fin_cases i
  · change mem1AppendixNum f p 0 * (p.ofLp 1 - p.ofLp 2 - 1) =
      -((p.ofLp 1 - p.ofLp 2 - 1) * mem1DenomQuad p * (detSlice1 f p 0 1 - detSlice1 f p 0 0)) -
        (pressDysonMatrix1 p p f).det *
          (detSlice1 (onesVec 1) p 0 1 - detSlice1 (onesVec 1) p 0 0)
    simp only [detSlice1, det_pressDysonMatrix1_eq, det3_def, updateCoord_apply,
      Fin.reduceEq, ↓reduceIte, onesVec_apply, mem1DenomQuad_def, mem1AppendixNum_zero]
    ring
  · change mem1AppendixNum f p 1 * (p.ofLp 1 - p.ofLp 2 - 1) =
      -((p.ofLp 1 - p.ofLp 2 - 1) * mem1DenomQuad p * (detSlice1 f p 1 1 - detSlice1 f p 1 0)) -
        (pressDysonMatrix1 p p f).det *
          (detSlice1 (onesVec 1) p 1 1 - detSlice1 (onesVec 1) p 1 0)
    simp only [detSlice1, det_pressDysonMatrix1_eq, det3_def, updateCoord_apply,
      Fin.reduceEq, ↓reduceIte, onesVec_apply, mem1DenomQuad_def, mem1AppendixNum_one]
    ring
  · change mem1AppendixNum f p 2 * (p.ofLp 1 - p.ofLp 2 - 1) =
      -((p.ofLp 1 - p.ofLp 2 - 1) * mem1DenomQuad p * (detSlice1 f p 2 1 - detSlice1 f p 2 0)) -
        (pressDysonMatrix1 p p f).det *
          (detSlice1 (onesVec 1) p 2 1 - detSlice1 (onesVec 1) p 2 0)
    simp only [detSlice1, det_pressDysonMatrix1_eq, det3_def, updateCoord_apply,
      Fin.reduceEq, ↓reduceIte, onesVec_apply, mem1DenomQuad_def, mem1AppendixNum_two]
    ring
  · change mem1AppendixNum f p 3 * (p.ofLp 1 - p.ofLp 2 - 1) =
      -((p.ofLp 1 - p.ofLp 2 - 1) * mem1DenomQuad p * (detSlice1 f p 3 1 - detSlice1 f p 3 0)) -
        (pressDysonMatrix1 p p f).det *
          (detSlice1 (onesVec 1) p 3 1 - detSlice1 (onesVec 1) p 3 0)
    simp only [detSlice1, det_pressDysonMatrix1_eq, det3_def, updateCoord_apply,
      Fin.reduceEq, ↓reduceIte, onesVec_apply, mem1DenomQuad_def, mem1AppendixNum_three]
    ring

/-- **Appendix Eqs. (A.1)–(A.2) (`\label{eq: adaptive dynamics general form}`,
`main.tex:2062-2075`)**: for any $\mathbf{f} \in \mathbb{R}^4$ and $\mathbf{p}$ with nonzero
Press–Dyson denominator (in particular on $C_1 = (0, 1)^4$), `adaptiveField 1 f p` equals
`mem1AppendixField f p`. -/
theorem adaptiveField_one_eq_appendix (f : StrategySpace 1) {p : StrategySpace 1}
    (hdet : pressDysonDet 1 (onesVec 1) p p ≠ 0) :
    adaptiveField 1 f p = mem1AppendixField f p := by
  have hfac := pressDysonDet_one_onesVec_diag_eq p
  have hf1 : p.ofLp 1 - p.ofLp 2 - 1 ≠ 0 := fun hz ↦ hdet (by rw [hfac, hz]; ring)
  have hf2 : mem1DenomQuad p ≠ 0 := fun hz ↦ hdet (by rw [hfac, hz, mul_zero])
  have hdiff := differentiableAt_payoffDet_left f hdet
  rw [adaptiveField_def, mem1AppendixField_def]; ext i
  rw [toStrategy_apply, gradient_apply_of_hasDerivAt_update hdiff i]
  have hd_self : ∀ v : StrategySpace 1,
      detSlice1 v p i (p.ofLp i) = (pressDysonMatrix1 p p v).det :=
    fun v ↦ by rw [detSlice1, updateCoord_eq_add_single, sub_self, zero_smul, add_zero]
  have hd1_ne : detSlice1 (onesVec 1) p i (p.ofLp i) ≠ 0 := by
    rw [hd_self, ← pressDysonDet_one_eq_det_pressDysonMatrix1]; exact hdet
  have hslice_eq : (fun t ↦ payoffDet 1 f (updateCoord p i t) p) =
      fun t ↦ detSlice1 f p i t / detSlice1 (onesVec 1) p i t := by
    ext t; simp only [payoffDet_one_eq_pressDyson4x4, detSlice1]
  rw [hslice_eq]
  convert (hasDerivAt_detSlice1 f p i).div (hasDerivAt_detSlice1 (onesVec 1) p i) hd1_ne using 1
  rw [hd_self, hd_self, show (pressDysonMatrix1 p p (onesVec 1)).det =
    -(p.ofLp 1 - p.ofLp 2 - 1) * mem1DenomQuad p from
      (pressDysonDet_one_eq_det_pressDysonMatrix1 _ _ _).symm.trans hfac]
  exact eq_mem1AppendixNum_aux f p i hf1 hf2

/-- Specialization of **Appendix Eqs. (A.1)–(A.2)** to $\mathbf{p} \in C_1 = (0, 1)^4$. -/
theorem adaptiveField_one_eq_appendix_of_mem (f : StrategySpace 1) {p : StrategySpace 1}
    (hp : p ∈ openStrategyCube 1) : adaptiveField 1 f p = mem1AppendixField f p :=
  adaptiveField_one_eq_appendix f (pressDysonDet_onesVec_ne_zero (by decide) hp hp)

private theorem contDiff_mem1AppendixNum (f : StrategySpace 1) (i : Fin 4) :
    ContDiff ℝ 1 fun x : StrategySpace 1 ↦ mem1AppendixNum f x i := by
  have hc : ∀ k : Fin 4, ContDiff ℝ 1 (fun x : StrategySpace 1 ↦ x.ofLp k) :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hp0 := hc 0; have hp1 := hc 1; have hp2 := hc 2; have hp3 := hc 3
  have hf1 : ContDiff ℝ 1 (fun _ : StrategySpace 1 ↦ f.ofLp 0) := contDiff_const
  have hf2 : ContDiff ℝ 1 (fun _ : StrategySpace 1 ↦ f.ofLp 1) := contDiff_const
  have hf3 : ContDiff ℝ 1 (fun _ : StrategySpace 1 ↦ f.ofLp 2) := contDiff_const
  have hf4 : ContDiff ℝ 1 (fun _ : StrategySpace 1 ↦ f.ofLp 3) := contDiff_const
  rcases i with ⟨k, hk⟩
  interval_cases k
  · change ContDiff ℝ 1 fun x : StrategySpace 1 ↦
      x.ofLp 3 * (2 * x.ofLp 1 * x.ofLp 2 - (x.ofLp 1 + x.ofLp 2) * x.ofLp 3 + x.ofLp 3) *
        (-f.ofLp 2 * x.ofLp 0 ^ 2 + f.ofLp 2 * x.ofLp 1 * x.ofLp 0 ^ 2 -
          f.ofLp 0 * x.ofLp 1 ^ 2 * x.ofLp 0 + f.ofLp 0 * x.ofLp 2 ^ 2 * x.ofLp 0 -
          f.ofLp 0 * x.ofLp 0 + f.ofLp 2 * x.ofLp 0 +
          2 * f.ofLp 0 * x.ofLp 1 * x.ofLp 0 - f.ofLp 2 * x.ofLp 1 * x.ofLp 0 +
          f.ofLp 2 * x.ofLp 2 * x.ofLp 0 -
          f.ofLp 2 * x.ofLp 1 * x.ofLp 2 * x.ofLp 0 -
          f.ofLp 0 * x.ofLp 1 * x.ofLp 2 ^ 2 +
          (f.ofLp 2 * (x.ofLp 0 - x.ofLp 2 - 1) + f.ofLp 0 * (-x.ofLp 1 + x.ofLp 2 + 1)) *
            x.ofLp 3 ^ 2 +
          f.ofLp 0 * x.ofLp 1 ^ 2 * x.ofLp 2 - f.ofLp 2 * x.ofLp 2 -
          f.ofLp 0 * x.ofLp 1 * x.ofLp 2 + f.ofLp 2 * x.ofLp 1 * x.ofLp 2 -
          f.ofLp 3 * (x.ofLp 1 - x.ofLp 2 - 1) *
            (x.ofLp 0 ^ 2 - (x.ofLp 1 + x.ofLp 2 + 1) * x.ofLp 0 + x.ofLp 1 * x.ofLp 2 + 1) -
          (f.ofLp 2 * (x.ofLp 0 * (x.ofLp 0 + x.ofLp 1 - 1) -
              (x.ofLp 0 + x.ofLp 1) * x.ofLp 2 - 1) -
            2 * f.ofLp 0 * x.ofLp 0 * (x.ofLp 1 - x.ofLp 2 - 1)) * x.ofLp 3 +
          f.ofLp 1 * ((x.ofLp 1 - x.ofLp 0) * x.ofLp 3 ^ 2 +
            (x.ofLp 0 ^ 2 + (-x.ofLp 1 + x.ofLp 2 + 1) * x.ofLp 0 - x.ofLp 1 * x.ofLp 2 - 1) *
              x.ofLp 3 -
            (x.ofLp 0 - 1) * (-x.ofLp 2 * x.ofLp 1 + x.ofLp 1 + x.ofLp 0 * x.ofLp 2 - 1)))
    fun_prop
  · change ContDiff ℝ 1 fun x : StrategySpace 1 ↦
      -(x.ofLp 0 - 1) * (x.ofLp 0 - x.ofLp 3 + 1) * x.ofLp 3 *
        ((f.ofLp 2 * (x.ofLp 0 - x.ofLp 2 - 1) + f.ofLp 0 * (-x.ofLp 1 + x.ofLp 2 + 1)) *
            x.ofLp 3 ^ 2 +
          (2 * f.ofLp 0 * (x.ofLp 1 - x.ofLp 2 - 1) * x.ofLp 2 +
            f.ofLp 2 * (-x.ofLp 0 ^ 2 + x.ofLp 2 ^ 2 + x.ofLp 2 + 1)) * x.ofLp 3 +
          f.ofLp 3 * (x.ofLp 1 - x.ofLp 2 - 1) *
            ((x.ofLp 0 - x.ofLp 2) ^ 2 + x.ofLp 2 - 1) +
          x.ofLp 2 * (f.ofLp 2 * (x.ofLp 0 - 1) * (x.ofLp 0 - x.ofLp 2) +
            f.ofLp 0 * (x.ofLp 2 ^ 2 - x.ofLp 1 * x.ofLp 2 + x.ofLp 1 - 1)) +
          f.ofLp 1 * ((x.ofLp 1 - x.ofLp 0) * x.ofLp 3 ^ 2 +
            (x.ofLp 0 ^ 2 + x.ofLp 2 ^ 2 - 2 * x.ofLp 1 * x.ofLp 2 + x.ofLp 2 - 1) * x.ofLp 3 -
            (x.ofLp 0 - 1) * (x.ofLp 2 ^ 2 - 2 * x.ofLp 1 * x.ofLp 2 + x.ofLp 2 +
              x.ofLp 0 * (x.ofLp 1 - 1) + x.ofLp 1 - 1)))
    fun_prop
  · change ContDiff ℝ 1 fun x : StrategySpace 1 ↦
      (x.ofLp 0 - 1) * (x.ofLp 0 - x.ofLp 3 + 1) * x.ofLp 3 *
        (f.ofLp 0 * x.ofLp 1 ^ 3 - 2 * f.ofLp 0 * x.ofLp 1 ^ 2 +
          f.ofLp 2 * x.ofLp 1 ^ 2 - f.ofLp 2 * x.ofLp 0 * x.ofLp 1 ^ 2 -
          f.ofLp 0 * x.ofLp 2 * x.ofLp 1 ^ 2 + f.ofLp 0 * x.ofLp 1 -
          f.ofLp 2 * x.ofLp 1 + f.ofLp 2 * x.ofLp 0 * x.ofLp 1 +
          f.ofLp 0 * x.ofLp 2 * x.ofLp 1 - 2 * f.ofLp 2 * x.ofLp 2 * x.ofLp 1 +
          2 * f.ofLp 2 * x.ofLp 0 * x.ofLp 2 * x.ofLp 1 +
          (f.ofLp 0 * (x.ofLp 1 - x.ofLp 2 - 1) + f.ofLp 2 * (-x.ofLp 0 + x.ofLp 2 + 1)) *
            x.ofLp 3 ^ 2 -
          f.ofLp 3 * ((x.ofLp 0 - x.ofLp 1) ^ 2 + x.ofLp 1 - 1) * (x.ofLp 1 - x.ofLp 2 - 1) -
          f.ofLp 2 * x.ofLp 0 ^ 2 * x.ofLp 2 + f.ofLp 2 * x.ofLp 2 +
          (2 * f.ofLp 0 * x.ofLp 1 * (-x.ofLp 1 + x.ofLp 2 + 1) +
            f.ofLp 2 * (x.ofLp 0 ^ 2 + x.ofLp 1 * (x.ofLp 1 - 2 * x.ofLp 2 - 1) - 1)) *
            x.ofLp 3 +
          f.ofLp 1 * ((x.ofLp 1 - x.ofLp 3 - 1) * x.ofLp 0 ^ 2 +
            (-x.ofLp 1 ^ 2 + x.ofLp 1 + x.ofLp 3 ^ 2) * x.ofLp 0 - 2 * x.ofLp 1 + x.ofLp 3 +
            x.ofLp 1 * (x.ofLp 1 - x.ofLp 3) * (x.ofLp 3 + 1) + 1))
    fun_prop
  · change ContDiff ℝ 1 fun x : StrategySpace 1 ↦
      -(x.ofLp 0 - 1) * (-2 * x.ofLp 2 * x.ofLp 1 + x.ofLp 1 + x.ofLp 2 +
          x.ofLp 0 * (x.ofLp 1 + x.ofLp 2 - 1) - 1) *
        ((f.ofLp 2 * (x.ofLp 1 - x.ofLp 0) + f.ofLp 0 * (-x.ofLp 1 + x.ofLp 2 + 1)) *
            x.ofLp 3 ^ 2 +
          (f.ofLp 2 * (x.ofLp 0 - 1) * (x.ofLp 0 - x.ofLp 1 + 2) +
            f.ofLp 2 * (x.ofLp 0 - x.ofLp 1 - 1) * x.ofLp 2 +
            f.ofLp 0 * ((x.ofLp 1 - 1) ^ 2 - x.ofLp 2 ^ 2)) * x.ofLp 3 +
          x.ofLp 2 * (f.ofLp 0 * x.ofLp 1 * (-x.ofLp 1 + x.ofLp 2 + 1) -
            f.ofLp 2 * (x.ofLp 0 - 1) * (x.ofLp 0 - x.ofLp 1 + 1)) -
          f.ofLp 3 * (x.ofLp 1 - x.ofLp 2 - 1) *
            (x.ofLp 0 ^ 2 - 2 * x.ofLp 3 * x.ofLp 0 - x.ofLp 1 * x.ofLp 2 +
              (x.ofLp 1 + x.ofLp 2 + 1) * x.ofLp 3 - 1) +
          f.ofLp 1 * ((x.ofLp 1 - x.ofLp 3 - 1) * x.ofLp 0 ^ 2 -
            x.ofLp 1 * (x.ofLp 2 + x.ofLp 3) * x.ofLp 0 +
            x.ofLp 3 * (x.ofLp 2 + x.ofLp 3 + 1) * x.ofLp 0 - x.ofLp 1 +
            (x.ofLp 1 - x.ofLp 3) * (x.ofLp 3 * x.ofLp 2 + x.ofLp 2 + x.ofLp 3) + 1))
    fun_prop

/-- Local Picard–Lindelöf trajectory existence on an open interval `(-δ, δ)` in $C_1 = (0, 1)^4$
for `adaptiveField 1 f`. -/
theorem exists_local_mem1_trajectory (f : StrategySpace 1) {x₀ : StrategySpace 1}
    (hx₀ : x₀ ∈ openStrategyCube 1) :
    ∃ (δ : ℝ) (_ : 0 < δ) (γ : ℝ → StrategySpace 1),
      γ 0 = x₀ ∧ (∀ t ∈ Set.Ioo (-δ) δ, γ t ∈ openStrategyCube 1) ∧
        IsTrajectoryOn (adaptiveField 1 f) (Set.Ioo (-δ) δ) γ := by
  have hdet := pressDysonDet_onesVec_ne_zero (by decide) hx₀ hx₀
  rw [pressDysonDet_one_onesVec_diag_eq] at hdet
  have hA : mem1AppendixDenom x₀ ≠ 0 := by
    rw [mem1AppendixDenom_def]
    exact mul_ne_zero (fun h ↦ hdet (by rw [h]; ring))
      (pow_ne_zero 2 fun h ↦ hdet (by rw [h, mul_zero]))
  have hc : ∀ k : Fin 4, ContDiff ℝ 1 (fun x : StrategySpace 1 ↦ x.ofLp k) :=
    fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff
  have hp0 := hc 0; have hp1 := hc 1; have hp2 := hc 2; have hp3 := hc 3
  have hden_cd : ContDiff ℝ 1 mem1AppendixDenom := by
    have hden_eq : mem1AppendixDenom = fun p : StrategySpace 1 ↦
        (p.ofLp 1 - p.ofLp 2 - 1) *
          ((-2 * p.ofLp 0 + p.ofLp 1 + p.ofLp 2 + 1) * p.ofLp 3 ^ 2 +
            2 * (p.ofLp 0 ^ 2 - p.ofLp 1 * p.ofLp 2 - 1) * p.ofLp 3 -
            (p.ofLp 0 - 1) * (-2 * p.ofLp 2 * p.ofLp 1 + p.ofLp 1 + p.ofLp 2 +
              p.ofLp 0 * (p.ofLp 1 + p.ofLp 2 - 1) - 1)) ^ 2 := by
      ext p; rw [mem1AppendixDenom_def, mem1DenomQuad_def]
    rw [hden_eq]; fun_prop
  have hcd_app : ContDiffAt ℝ 1 (mem1AppendixField f) x₀ := by
    rw [contDiffAt_euclidean]; intro i
    have hcomp_eq : (fun x : StrategySpace 1 ↦ (mem1AppendixField f x).ofLp i) =
        fun x ↦ mem1AppendixNum f x i * (mem1AppendixDenom x)⁻¹ := by
      ext x; rw [mem1AppendixField_def, toStrategy_apply, div_eq_mul_inv]
    rw [hcomp_eq]
    exact (contDiff_mem1AppendixNum f i).contDiffAt.mul (hden_cd.contDiffAt.inv hA)
  have hev : adaptiveField 1 f =ᶠ[nhds x₀] mem1AppendixField f := by
    filter_upwards [(isOpen_openStrategyCube 1).mem_nhds hx₀] with x hx
    exact adaptiveField_one_eq_appendix_of_mem f hx
  obtain ⟨ε, hε, a, r, L, K, hr, hpl⟩ :=
    IsPicardLindelof.of_contDiffAt_one (hcd_app.congr_of_eventuallyEq hev)
  obtain ⟨γ, hγ0, hγd⟩ := (hpl 0).exists_eq_forall_mem_Icc_hasDerivWithinAt
    (Metric.mem_closedBall_self hr.le)
  simp only [zero_sub, zero_add] at hγd
  have hcont0 : ContinuousAt γ 0 :=
    ((hγd 0 ⟨by linarith, by linarith⟩).hasDerivAt (Icc_mem_nhds (by linarith) hε)).continuousAt
  obtain ⟨δ₁, hδ₁, hsub⟩ := Metric.mem_nhds_iff.mp
    (hcont0.preimage_mem_nhds (hγ0.symm ▸ (isOpen_openStrategyCube 1).mem_nhds hx₀))
  refine ⟨min (ε / 2) δ₁, lt_min (half_pos hε) hδ₁, γ, hγ0, fun t ht ↦ hsub ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_lt]
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht.1,
      lt_of_lt_of_le ht.2 (min_le_right _ _)⟩
  · rw [isTrajectoryOn_iff]; intro t ht
    exact (hγd t ⟨by linarith [ht.1, min_le_left (ε / 2) δ₁],
      by linarith [ht.2, min_le_left (ε / 2) δ₁]⟩).hasDerivAt
      (Icc_mem_nhds (by linarith [ht.1, min_le_left (ε / 2) δ₁])
        (by linarith [ht.2, min_le_left (ε / 2) δ₁]))

/-- Genuine open-interval donation-game trajectory counterexample in $C_1 = (0, 1)^4$ refuting the
literal fourth component $1 - p_{DD}(-t)$ printed in Theorem 4.1 (`main.tex:1267`). -/
theorem counterexample_thm4_1_literal_slot4 :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ) (γ : ℝ → StrategySpace 1),
      IsPrisonersDilemma U ∧ HasEqualGains U ∧ 0 < δ ∧
        (∀ t ∈ Set.Ioo (-δ) δ, γ t ∈ openStrategyCube 1) ∧
        IsTrajectoryOn (adaptiveField 1 (payoffVec 1 U)) (Set.Ioo (-δ) δ) γ ∧
        ¬ IsTrajectoryOn (adaptiveField 1 (payoffVec 1 U))
          {t | -t ∈ Set.Ioo (-δ) δ}
          (fun t ↦ toStrategy ![1 - (γ (-t)).ofLp 3, 1 - (γ (-t)).ofLp 2,
            1 - (γ (-t)).ofLp 1, 1 - (γ (-t)).ofLp 3]) := by
  let U := donationStageMatrix 2 1
  let x₀ : StrategySpace 1 := (1 / 4 : ℝ) • onesVec 1
  have hx₀ : x₀ ∈ openStrategyCube 1 := by
    rw [mem_openStrategyCube_iff]; intro i; simp [x₀]; norm_num
  obtain ⟨δ, hδ, γ, hγ0, hγc, hγt⟩ := exists_local_mem1_trajectory (payoffVec 1 U) hx₀
  refine ⟨U, δ, γ, isPrisonersDilemma_donationStageMatrix (by norm_num) (by norm_num),
    hasEqualGains_donationStageMatrix 2 1, hδ, hγc, hγt, fun hbad ↦ ?_⟩
  rw [isTrajectoryOn_iff] at hbad hγt
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hd_bad : HasDerivAt (fun t ↦ 1 - (γ (-t)).ofLp 3)
      ((adaptiveField 1 (payoffVec 1 U) (toStrategy ![1 - (γ 0).ofLp 3, 1 - (γ 0).ofLp 2,
        1 - (γ 0).ofLp 1, 1 - (γ 0).ofLp 3])).ofLp 3) 0 := by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp_hasDerivAt 0
      (hbad 0 (by simpa using h0))
    simpa [Function.comp_def, toStrategy_apply] using h1
  have hd_true : HasDerivAt (fun t ↦ 1 - (γ (-t)).ofLp 3)
      ((adaptiveField 1 (payoffVec 1 U) x₀).ofLp 3) 0 := by
    have hc := ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp_hasDerivAt 0
      ((hγt 0 h0).scomp_of_eq 0 (hasDerivAt_neg 0) neg_zero.symm)).const_sub 1
    rw [hγ0] at hc
    simpa [Function.comp_def] using hc
  have heq := hd_true.unique hd_bad
  let y₀ : StrategySpace 1 := (3 / 4 : ℝ) • onesVec 1
  have hy₀ : y₀ ∈ openStrategyCube 1 := by
    rw [mem_openStrategyCube_iff]; intro i; simp [y₀]; norm_num
  have hval_y : toStrategy ![1 - (γ 0).ofLp 3, 1 - (γ 0).ofLp 2,
      1 - (γ 0).ofLp 1, 1 - (γ 0).ofLp 3] = y₀ := by
    rw [hγ0]; ext i; fin_cases i <;> simp [x₀, y₀] <;> norm_num
  rw [hval_y, adaptiveField_one_eq_appendix_of_mem _ hx₀,
    adaptiveField_one_eq_appendix_of_mem _ hy₀] at heq
  have hrp : ∀ i : Fin 4, roundPair 1 i 0 = i := fun i ↦ by ext; simp
  simp only [mem1AppendixField_def, toStrategy_apply, mem1AppendixNum_three, mem1AppendixDenom_def,
    mem1DenomQuad_def, payoffVec_apply, Fin.sum_univ_one, hrp, Nat.cast_one, div_one, one_mul,
    stageRoundPayoff_zero, stageRoundPayoff_one, stageRoundPayoff_two, stageRoundPayoff_three,
    donationStageMatrix_00, donationStageMatrix_01, donationStageMatrix_10, donationStageMatrix_11,
    x₀, y₀, U, PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one] at heq
  norm_num at heq

/-- Genuine open-interval donation-game trajectory counterexample in $C_1 = (0, 1)^4$ refuting the
literal $+t$ sign $1 - p_{CC}(t)$ in the last slot of Theorem 4.2 (`main.tex:1273`). -/
theorem counterexample_thm4_2_literal_pos_time :
    ∃ (U : Matrix (Fin 2) (Fin 2) ℝ) (δ : ℝ) (γ : ℝ → StrategySpace 1),
      IsPrisonersDilemma U ∧ HasEqualGains U ∧ 0 < δ ∧
        (∀ t ∈ Set.Ioo (-δ) δ, γ t ∈ openStrategyCube 1) ∧
        IsTrajectoryOn (adaptiveField 1 (payoffVec 1 U)) (Set.Ioo (-δ) δ) γ ∧
        ¬ IsTrajectoryOn (adaptiveField 1 (payoffVec 1 U))
          {t | -t ∈ Set.Ioo (-δ) δ}
          (fun t ↦ toStrategy ![1 - (γ (-t)).ofLp 3, 1 - (γ (-t)).ofLp 2,
            1 - (γ (-t)).ofLp 1, 1 - (γ t).ofLp 0]) := by
  let U := donationStageMatrix 2 1
  let x₀ : StrategySpace 1 := (1 / 2 : ℝ) • onesVec 1
  have hx₀ : x₀ ∈ openStrategyCube 1 := by
    rw [mem_openStrategyCube_iff]; intro i; simp [x₀]; norm_num
  obtain ⟨δ, hδ, γ, hγ0, hγc, hγt⟩ := exists_local_mem1_trajectory (payoffVec 1 U) hx₀
  refine ⟨U, δ, γ, isPrisonersDilemma_donationStageMatrix (by norm_num) (by norm_num),
    hasEqualGains_donationStageMatrix 2 1, hδ, hγc, hγt, fun hbad ↦ ?_⟩
  rw [isTrajectoryOn_iff] at hbad hγt
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
  have hd_bad : HasDerivAt (fun t ↦ 1 - (γ t).ofLp 0)
      ((adaptiveField 1 (payoffVec 1 U) (toStrategy ![1 - (γ 0).ofLp 3, 1 - (γ 0).ofLp 2,
        1 - (γ 0).ofLp 1, 1 - (γ 0).ofLp 0])).ofLp 3) 0 := by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp_hasDerivAt 0
      (hbad 0 (by simpa using h0))
    simpa [Function.comp_def, toStrategy_apply] using h1
  have hd_true : HasDerivAt (fun t ↦ 1 - (γ t).ofLp 0)
      (-(adaptiveField 1 (payoffVec 1 U) x₀).ofLp 0) 0 := by
    have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt.comp_hasDerivAt 0 (hγt 0 h0)
    simpa [hγ0] using h1.const_sub 1
  have heq := hd_true.unique hd_bad
  have hval_x : toStrategy ![1 - (γ 0).ofLp 3, 1 - (γ 0).ofLp 2,
      1 - (γ 0).ofLp 1, 1 - (γ 0).ofLp 0] = x₀ := by
    rw [hγ0]; ext i; fin_cases i <;> simp [x₀] <;> norm_num
  rw [hval_x, adaptiveField_one_eq_appendix_of_mem _ hx₀] at heq
  have hrp : ∀ i : Fin 4, roundPair 1 i 0 = i := fun i ↦ by ext; simp
  simp only [mem1AppendixField_def, toStrategy_apply, mem1AppendixNum_zero, mem1AppendixNum_three,
    mem1AppendixDenom_def, mem1DenomQuad_def, payoffVec_apply, Fin.sum_univ_one, hrp, Nat.cast_one,
    div_one, one_mul, stageRoundPayoff_zero, stageRoundPayoff_one, stageRoundPayoff_two,
    stageRoundPayoff_three, donationStageMatrix_00, donationStageMatrix_01, donationStageMatrix_10,
    donationStageMatrix_11, x₀, U, PiLp.smul_apply, onesVec_apply, smul_eq_mul, mul_one] at heq
  norm_num at heq

private def mem1CountingQuotPoly (f p : StrategySpace 1) : ℝ :=
  -((p.ofLp 0 - 1) * (p.ofLp 0 - p.ofLp 3 + 1) * p.ofLp 3) *
    (((p.ofLp 1 - p.ofLp 2) * (1 + p.ofLp 3 - p.ofLp 0) + p.ofLp 0 - 1 - p.ofLp 3) *
        (f.ofLp 1 + f.ofLp 2) +
      ((p.ofLp 1 - 1) ^ 2 - p.ofLp 2 ^ 2 - 2 * p.ofLp 3 * (p.ofLp 1 - p.ofLp 2 - 1)) * f.ofLp 0 +
      ((1 - p.ofLp 0 + p.ofLp 2) ^ 2 - (p.ofLp 1 - p.ofLp 0) ^ 2) * f.ofLp 3)

private theorem mem1AppendixNum_one_sub_two (f p : StrategySpace 1) :
    mem1AppendixNum f p 1 - mem1AppendixNum f p 2 =
      (p.ofLp 1 - p.ofLp 2) * mem1CountingQuotPoly f p := by
  simp only [mem1AppendixNum_one, mem1AppendixNum_two, mem1CountingQuotPoly]
  ring

/-- Tangency of `adaptiveField 1 f` to the counting-strategy subspace $p_{CD} = p_{DC}$
(`main.tex:283-285`). -/
theorem adaptiveField_one_countingToMemory1_eq (f : StrategySpace 1) {q : CountingSpace}
    (hdet : pressDysonDet 1 (onesVec 1) (countingToMemory1 q) (countingToMemory1 q) ≠ 0) :
    (adaptiveField 1 f (countingToMemory1 q)).ofLp 1 =
      (adaptiveField 1 f (countingToMemory1 q)).ofLp 2 := by
  rw [adaptiveField_one_eq_appendix f hdet, mem1AppendixField_def, toStrategy_apply,
    toStrategy_apply, ← sub_eq_zero, ← sub_div, mem1AppendixNum_one_sub_two]
  simp

/-- **Theorem 2.2 (`main.tex:283-285`, LaPorte–Hilbe et al.)**: the counting-strategy condition
$p_{CD} = p_{DC}$ is invariant along trajectories of memory-1 adaptive dynamics on any convex time
interval $I$ in $C_1 = (0, 1)^4$ (or any non-singular trajectory). -/
theorem counting_subspace_invariant_on_trajectory (f : StrategySpace 1) {I : Set ℝ}
    (hI : Convex ℝ I) {γ : ℝ → StrategySpace 1}
    (hγ : IsTrajectoryOn (adaptiveField 1 f) I γ)
    (hdet : ∀ t ∈ I, pressDysonDet 1 (onesVec 1) (γ t) (γ t) ≠ 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) (hinit : (γ t₀).ofLp 1 = (γ t₀).ofLp 2) :
    (∀ t ∈ I, (γ t).ofLp 1 = (γ t).ofLp 2) ∧
      ∃ q : ℝ → CountingSpace, ∀ t ∈ I, γ t = countingToMemory1 (q t) := by
  rw [isTrajectoryOn_iff] at hγ
  have hall : ∀ t₁ ∈ I, (γ t₁).ofLp 1 = (γ t₁).ofLp 2 := by
    intro t₁ ht₁
    let δ : ℝ → ℝ := fun t ↦ (γ t).ofLp 1 - (γ t).ofLp 2
    let R : ℝ → ℝ := fun t ↦ mem1CountingQuotPoly f (γ t) / mem1AppendixDenom (γ t)
    have hseg : Set.uIcc t₀ t₁ ⊆ I := hI.ordConnected.uIcc_subset ht₀ ht₁
    have hγ_cont : ContinuousOn γ (Set.uIcc t₀ t₁) := fun t ht ↦
      (hγ t (hseg ht)).continuousAt.continuousWithinAt
    have hA_ne : ∀ t ∈ Set.uIcc t₀ t₁, mem1AppendixDenom (γ t) ≠ 0 := fun t ht ↦ by
      have hd := hdet t (hseg ht); rw [pressDysonDet_one_onesVec_diag_eq] at hd
      rw [mem1AppendixDenom_def]
      exact mul_ne_zero (fun h ↦ hd (by rw [h]; ring))
        (pow_ne_zero 2 fun h ↦ hd (by rw [h, mul_zero]))
    have hc : ∀ k : Fin 4, Continuous fun x : StrategySpace 1 ↦ x.ofLp k :=
      fun k ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).continuous
    have hc0 := hc 0; have hc1 := hc 1; have hc2 := hc 2; have hc3 := hc 3
    have hnum : Continuous fun x : StrategySpace 1 ↦ mem1CountingQuotPoly f x := by
      unfold mem1CountingQuotPoly; fun_prop
    have hden : Continuous mem1AppendixDenom := by
      have hden_eq : mem1AppendixDenom = fun p : StrategySpace 1 ↦
          (p.ofLp 1 - p.ofLp 2 - 1) *
            ((-2 * p.ofLp 0 + p.ofLp 1 + p.ofLp 2 + 1) * p.ofLp 3 ^ 2 +
              2 * (p.ofLp 0 ^ 2 - p.ofLp 1 * p.ofLp 2 - 1) * p.ofLp 3 -
              (p.ofLp 0 - 1) * (-2 * p.ofLp 2 * p.ofLp 1 + p.ofLp 1 + p.ofLp 2 +
                p.ofLp 0 * (p.ofLp 1 + p.ofLp 2 - 1) - 1)) ^ 2 := by
        ext p; rw [mem1AppendixDenom_def, mem1DenomQuad_def]
      rw [hden_eq]; fun_prop
    obtain ⟨K, hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn
      ((hnum.comp_continuousOn hγ_cont).div (hden.comp_continuousOn hγ_cont) hA_ne)
    have hδ_deriv : ∀ t ∈ I, HasDerivAt δ (δ t * R t) t := fun t ht ↦ by
      have h1 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
      have h2 :=
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp_hasDerivAt t (hγ t ht)
      have hsub : HasDerivAt δ ((adaptiveField 1 f (γ t)).ofLp 1 -
          (adaptiveField 1 f (γ t)).ofLp 2) t := h1.sub h2
      convert hsub using 1
      dsimp [δ, R]
      rw [adaptiveField_one_eq_appendix f (hdet t ht), mem1AppendixField_def, toStrategy_apply,
        toStrategy_apply, ← sub_div, mem1AppendixNum_one_sub_two, mul_div_assoc]
    have hgron : ∀ (φ φ' : ℝ → ℝ) (a b : ℝ), a ≤ b → φ a = 0 →
        (∀ t ∈ Set.Icc a b, HasDerivAt φ (φ' t) t) →
        (∀ t ∈ Set.Ico a b, ‖φ' t‖ ≤ max K 0 * |φ t|) → φ b = 0 := fun φ φ' a b hab ha hd hb ↦
      eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
        (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) ha hb b ⟨hab, le_rfl⟩
    suffices h1 : δ t₁ = 0 from sub_eq_zero.mp h1
    rcases le_total t₀ t₁ with hle | hle
    · have hu := Set.uIcc_of_le hle
      refine hgron δ (fun t ↦ δ t * R t) t₀ t₁ hle (sub_eq_zero.mpr hinit)
        (fun t ht ↦ hδ_deriv t (hseg (hu ▸ ht))) fun t ht ↦ ?_
      simp only [Real.norm_eq_abs, abs_mul, mul_comm (|δ t|)]
      exact mul_le_mul_of_nonneg_right
        ((hK t (hu ▸ ⟨ht.1, ht.2.le⟩)).trans (le_max_left K 0)) (abs_nonneg _)
    · have hu := Set.uIcc_of_ge hle
      have hneg : ∀ s ∈ Set.Icc (-t₀) (-t₁), -s ∈ Set.uIcc t₀ t₁ :=
        fun s hs ↦ hu.symm ▸ ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hneg1 : δ (-(-t₁)) = 0 := by
        refine hgron (fun s ↦ δ (-s)) (fun s ↦ -(δ (-s) * R (-s))) (-t₀) (-t₁)
          (neg_le_neg hle) (by simp [δ, hinit]) (fun s hs ↦ ?_) (fun s hs ↦ ?_)
        · have hs' : HasDerivAt (fun u ↦ δ (-u)) (-(δ (-s) * R (-s))) s := by
            have hcomp := (hδ_deriv (-s) (hseg (hneg s hs))).comp s (hasDerivAt_id s).neg
            simpa only [Function.comp_def, mul_neg, mul_one, neg_neg] using hcomp
          exact hs'
        · simp only [Real.norm_eq_abs, abs_neg, abs_mul, mul_comm (|δ (-s)|)]
          exact mul_le_mul_of_nonneg_right
            ((hK (-s) (hneg s ⟨hs.1, hs.2.le⟩)).trans (le_max_left K 0)) (abs_nonneg _)
      simpa using hneg1
  refine ⟨hall, ⟨fun t ↦ WithLp.toLp 2 ![(γ t).ofLp 3, (γ t).ofLp 1, (γ t).ofLp 0], fun t ht ↦ ?_⟩⟩
  ext i; fin_cases i
  · simp [countingToMemory1_zero]
  · simp [countingToMemory1_one]
  · simp [countingToMemory1_two, hall t ht]
  · simp [countingToMemory1_three]

end Papers.arxiv_2411_09535
