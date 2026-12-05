module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Everett, "On the use of dynamical
   systems in cryptography", arXiv:2405.03038, https://arxiv.org/abs/2405.03038. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3: Interval Dynamical Systems, Chaos, and Stream-Cipher Carriers

Defines the shared real-interval and discretized dyadic carriers for Section 3 (,
`main.tex:259-390`) of *On the use of dynamical systems in cryptography* (`arXiv:2405.03038`):

- `unitIcc`: the closed unit interval `[0, 1] ⊆ ℝ` (`main.tex:272`).
- `dyadicPoint`, `dyadicGrid`: the discretized dyadic grid `I_n = {i / 2^n | 0 ≤ i ≤ 2^n}`
  (Remark 1, `main.tex:284`; Eq. (4), `main.tex:303`; `main.tex:380`).
- `IsUnimodalOnIcc`: continuous unimodal self-maps of `[0, 1]` (`main.tex:272`).
- `IsTopTransitiveOnIcc`, `HasDensePeriodicPtsOnIcc`, `HasSensitiveDependenceOnIcc`,
  `IsDevaneyChaoticOnIcc`: Devaney's three-part definition of chaos on `[0, 1]`
  (Remark 3, `main.tex:318`).
- `IsStepFunctionOnIcc`: finite-interval step functions `g : [0, 1] → Σ` (`main.tex:272, 295`).
- `chaoticStreamOutput`, `candidateSet`: stream-cipher iterates `G^i(x) = g(f^[i] x)` and
  cylinder candidate sets `A^(t)` (`main.tex:272, 293-305`).
- `tentMap`, `tentEncoder`, `tentStreamBit`, `dyadicTentStep`: the tent map
  `f_μ(x) = μ min(x, 1 - x)`, threshold encoder `g`, and exact integer dyadic step
  (`main.tex:334-348, 380`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_03038

open Set

/-! ### Unit interval and dyadic grid (`main.tex:272, 284, 303`) -/

/-- The closed unit interval `I = [0, 1] ⊆ ℝ` (`main.tex:272`). -/
@[expose]
def unitIcc : Set ℝ :=
  Set.Icc (0 : ℝ) 1

/-- Membership characterization for `unitIcc`. -/
theorem mem_unitIcc {x : ℝ} : x ∈ unitIcc ↔ 0 ≤ x ∧ x ≤ 1 :=
  Iff.rfl

/-- `0 ∈ unitIcc`. -/
theorem zero_mem_unitIcc : (0 : ℝ) ∈ unitIcc :=
  ⟨le_rfl, zero_le_one⟩

/-- `1 ∈ unitIcc`. -/
theorem one_mem_unitIcc : (1 : ℝ) ∈ unitIcc :=
  ⟨zero_le_one, le_rfl⟩

/-- The `k`-th dyadic rational `k / 2^n` at precision `n` (`main.tex:284`). -/
@[expose]
noncomputable def dyadicPoint (n k : ℕ) : ℝ :=
  (k : ℝ) / (2 : ℝ) ^ n

/-- The discretized dyadic grid `I_n = {i / 2^n | 0 ≤ i ≤ 2^n} ⊆ [0, 1]`
(Remark 1, `main.tex:284`; Eq. (4), `main.tex:303`). -/
@[expose]
def dyadicGrid (n : ℕ) : Set ℝ :=
  {x | ∃ k ≤ 2 ^ n, x = dyadicPoint n k}

/-- Membership characterization for `dyadicGrid n`. -/
theorem mem_dyadicGrid_iff {n : ℕ} {x : ℝ} :
    x ∈ dyadicGrid n ↔ ∃ k ≤ 2 ^ n, x = dyadicPoint n k :=
  Iff.rfl

/-- `dyadicPoint n 0 = 0`. -/
@[simp]
theorem dyadicPoint_zero (n : ℕ) : dyadicPoint n 0 = 0 := by
  simp [dyadicPoint]

/-- `dyadicPoint n (2 ^ n) = 1`. -/
@[simp]
theorem dyadicPoint_two_pow (n : ℕ) : dyadicPoint n (2 ^ n) = 1 := by
  simp [dyadicPoint]

/-- `dyadicPoint 0 k = k`. -/
@[simp]
theorem dyadicPoint_zero_prec (k : ℕ) : dyadicPoint 0 k = (k : ℝ) := by
  simp [dyadicPoint]

/-- Every dyadic point is nonnegative. -/
theorem dyadicPoint_nonneg (n k : ℕ) : 0 ≤ dyadicPoint n k := by
  rw [dyadicPoint]
  positivity

/-- Clearing the denominator of `dyadicPoint n k`. -/
theorem dyadicPoint_mul_two_pow (n k : ℕ) : dyadicPoint n k * (2 : ℝ) ^ n = (k : ℝ) := by
  have hpow : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  rw [dyadicPoint, div_mul_cancel₀ _ hpow]

/-- Exact equality criterion for `dyadicPoint n k = r`. -/
theorem dyadicPoint_eq_iff {n k : ℕ} {r : ℝ} :
    dyadicPoint n k = r ↔ (k : ℝ) = r * (2 : ℝ) ^ n := by
  have hpow : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  rw [dyadicPoint, div_eq_iff hpow]

/-- Upper-bound criterion `dyadicPoint n k ≤ r`. -/
theorem dyadicPoint_le_real_iff {n k : ℕ} {r : ℝ} :
    dyadicPoint n k ≤ r ↔ (k : ℝ) ≤ r * (2 : ℝ) ^ n := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [dyadicPoint, div_le_iff₀ hpow]

/-- Lower-bound criterion `r ≤ dyadicPoint n k`. -/
theorem real_le_dyadicPoint_iff {n k : ℕ} {r : ℝ} :
    r ≤ dyadicPoint n k ↔ r * (2 : ℝ) ^ n ≤ (k : ℝ) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [dyadicPoint, le_div_iff₀ hpow]

/-- Strict upper-bound criterion `dyadicPoint n k < r`. -/
theorem dyadicPoint_lt_real_iff {n k : ℕ} {r : ℝ} :
    dyadicPoint n k < r ↔ (k : ℝ) < r * (2 : ℝ) ^ n := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [dyadicPoint, div_lt_iff₀ hpow]

/-- Strict lower-bound criterion `r < dyadicPoint n k`. -/
theorem real_lt_dyadicPoint_iff {n k : ℕ} {r : ℝ} :
    r < dyadicPoint n k ↔ r * (2 : ℝ) ^ n < (k : ℝ) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [dyadicPoint, lt_div_iff₀ hpow]

/-- Order monotonicity of `dyadicPoint n`. -/
theorem dyadicPoint_le_iff {n a b : ℕ} :
    dyadicPoint n a ≤ dyadicPoint n b ↔ a ≤ b := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [dyadicPoint, dyadicPoint, div_le_div_iff_of_pos_right hpow, Nat.cast_le]

/-- Strict order monotonicity of `dyadicPoint n`. -/
theorem dyadicPoint_lt_iff {n a b : ℕ} :
    dyadicPoint n a < dyadicPoint n b ↔ a < b := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [dyadicPoint, dyadicPoint, div_lt_div_iff_of_pos_right hpow, Nat.cast_lt]

/-- Increasing precision by `1` halves `dyadicPoint n k`. -/
theorem dyadicPoint_succ (n k : ℕ) :
    dyadicPoint (n + 1) k = dyadicPoint n k / 2 := by
  rw [dyadicPoint, dyadicPoint, pow_succ, div_div]

/-- Doubling numerator and incrementing precision preserves the dyadic rational. -/
theorem dyadicPoint_two_mul (n k : ℕ) :
    dyadicPoint (n + 1) (2 * k) = dyadicPoint n k := by
  have hpow : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  rw [dyadicPoint, dyadicPoint, pow_succ]
  push_cast
  field_simp [hpow]

/-- Additivity of `dyadicPoint n` in the numerator. -/
theorem dyadicPoint_add (n a b : ℕ) :
    dyadicPoint n (a + b) = dyadicPoint n a + dyadicPoint n b := by
  rw [dyadicPoint, dyadicPoint, dyadicPoint, Nat.cast_add, add_div]

/-- Step from `dyadicPoint n k` to `dyadicPoint n (k + 1)`. -/
theorem dyadicPoint_add_one (n k : ℕ) :
    dyadicPoint n (k + 1) = dyadicPoint n k + 1 / (2 : ℝ) ^ n := by
  rw [dyadicPoint_add]
  simp [dyadicPoint]

/-- Exact difference between two dyadic points at precision `n`. -/
theorem dyadicPoint_sub_dyadicPoint (n a b : ℕ) :
    dyadicPoint n a - dyadicPoint n b = ((a : ℝ) - (b : ℝ)) / (2 : ℝ) ^ n := by
  rw [dyadicPoint, dyadicPoint, sub_div]

/-- Reflection formula `1 - k / 2^n = (2^n - k) / 2^n` for `k ≤ 2^n`. -/
theorem dyadicPoint_one_sub {n k : ℕ} (hk : k ≤ 2 ^ n) :
    1 - dyadicPoint n k = dyadicPoint n (2 ^ n - k) := by
  have hpow : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have hcast : ((2 ^ n - k : ℕ) : ℝ) = (2 : ℝ) ^ n - (k : ℝ) := by
    rw [Nat.cast_sub hk]
    simp
  rw [dyadicPoint, dyadicPoint, hcast, sub_div, div_self hpow]

/-- Midpoint `1/2` as a dyadic point at precision `n + 1`. -/
theorem dyadicPoint_half (n : ℕ) : dyadicPoint (n + 1) (2 ^ n) = 1 / 2 := by
  rw [dyadicPoint_succ, dyadicPoint_two_pow]

/-- Exact threshold comparison `1/2 < dyadicPoint n k ↔ 2^n < 2 * k`. -/
theorem half_lt_dyadicPoint_iff {n k : ℕ} :
    (1 : ℝ) / 2 < dyadicPoint n k ↔ 2 ^ n < 2 * k := by
  rw [real_lt_dyadicPoint_iff]
  have h : (1 : ℝ) / 2 * (2 : ℝ) ^ n < (k : ℝ) ↔ ((2 ^ n : ℕ) : ℝ) < ((2 * k : ℕ) : ℝ) := by
    push_cast
    constructor <;> intro h <;> linarith
  exact h.trans Nat.cast_lt

/-- Exact threshold comparison `dyadicPoint n k ≤ 1/2 ↔ 2 * k ≤ 2^n`. -/
theorem dyadicPoint_le_half_iff {n k : ℕ} :
    dyadicPoint n k ≤ (1 : ℝ) / 2 ↔ 2 * k ≤ 2 ^ n := by
  rw [← not_lt, half_lt_dyadicPoint_iff, not_lt]

/-- Every point of `dyadicGrid n` lies in `unitIcc`. -/
theorem dyadicGrid_subset_unitIcc (n : ℕ) : dyadicGrid n ⊆ unitIcc := by
  rintro x ⟨k, hk, rfl⟩
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  refine ⟨div_nonneg (Nat.cast_nonneg k) hpow.le, ?_⟩
  rw [dyadicPoint, div_le_one hpow]
  exact_mod_cast hk

/-- `dyadicPoint n k` lies in `unitIcc` whenever `k ≤ 2 ^ n`. -/
theorem dyadicPoint_mem_unitIcc {n k : ℕ} (hk : k ≤ 2 ^ n) :
    dyadicPoint n k ∈ unitIcc :=
  dyadicGrid_subset_unitIcc n ⟨k, hk, rfl⟩

/-- `dyadicPoint n k` lies in `dyadicGrid n` whenever `k ≤ 2 ^ n`. -/
theorem dyadicPoint_mem_dyadicGrid {n k : ℕ} (hk : k ≤ 2 ^ n) :
    dyadicPoint n k ∈ dyadicGrid n :=
  ⟨k, hk, rfl⟩

/-- `dyadicPoint n` is injective in its numerator `k`. -/
theorem dyadicPoint_injective (n : ℕ) : Function.Injective (dyadicPoint n) := by
  intro a b h
  have hpow : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have hcast : (a : ℝ) = (b : ℝ) := by
    simpa [dyadicPoint, div_eq_div_iff hpow hpow] using h
  exact_mod_cast hcast

/-- Distance between two dyadic points at precision `n`. -/
theorem abs_dyadicPoint_sub (n a b : ℕ) :
    |dyadicPoint n a - dyadicPoint n b| = |(a : ℝ) - (b : ℝ)| / (2 : ℝ) ^ n := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [dyadicPoint, dyadicPoint, ← sub_div, abs_div, abs_of_pos hpow]

/-- Distinct points of `dyadicGrid n` are separated by at least `1 / 2^n`. -/
theorem inv_two_pow_le_dist_of_mem_dyadicGrid {n : ℕ} {x y : ℝ}
    (hx : x ∈ dyadicGrid n) (hy : y ∈ dyadicGrid n) (hne : x ≠ y) :
    (1 : ℝ) / (2 : ℝ) ^ n ≤ |x - y| := by
  rcases hx with ⟨a, _, rfl⟩
  rcases hy with ⟨b, _, rfl⟩
  have hab : a ≠ b := fun h => hne (congrArg (dyadicPoint n) h)
  rw [abs_dyadicPoint_sub]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hdiff : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · rw [abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr hlt)), neg_sub]
      have hsucc : a + 1 ≤ b := hlt
      have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hsucc
      linarith
    · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
      have hsucc : b + 1 ≤ a := hgt
      have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hsucc
      linarith
  exact div_le_div_of_nonneg_right hdiff hpow.le

/-- Reflection `1 - x` preserves `dyadicGrid n`. -/
theorem one_sub_mem_dyadicGrid {n : ℕ} {x : ℝ} (hx : x ∈ dyadicGrid n) :
    1 - x ∈ dyadicGrid n := by
  rcases hx with ⟨k, hk, rfl⟩
  refine ⟨2 ^ n - k, Nat.sub_le _ _, ?_⟩
  have hpow : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  have hcast : ((2 ^ n - k : ℕ) : ℝ) = (2 : ℝ) ^ n - (k : ℝ) := by
    rw [Nat.cast_sub hk]
    simp
  rw [dyadicPoint, dyadicPoint, hcast, sub_div, div_self hpow]

/-! ### Unimodality, Devaney chaos, and step functions (`main.tex:272, 295, 318`) -/

/-- A continuous self-map `f : [0, 1] → [0, 1]` is unimodal if it has an interior turning point
`c ∈ (0, 1)` on either side of which `f` is strictly monotone in opposite directions
(`main.tex:272`). -/
def IsUnimodalOnIcc (f : ℝ → ℝ) : Prop :=
  MapsTo f unitIcc unitIcc ∧
    ContinuousOn f unitIcc ∧
    ∃ c ∈ Set.Ioo (0 : ℝ) 1,
      (StrictMonoOn f (Set.Icc 0 c) ∧ StrictAntiOn f (Set.Icc c 1)) ∨
        (StrictAntiOn f (Set.Icc 0 c) ∧ StrictMonoOn f (Set.Icc c 1))

/-- Characterization of `IsUnimodalOnIcc`. -/
theorem isUnimodalOnIcc_iff {f : ℝ → ℝ} :
    IsUnimodalOnIcc f ↔
      MapsTo f unitIcc unitIcc ∧
        ContinuousOn f unitIcc ∧
        ∃ c ∈ Set.Ioo (0 : ℝ) 1,
          (StrictMonoOn f (Set.Icc 0 c) ∧ StrictAntiOn f (Set.Icc c 1)) ∨
            (StrictAntiOn f (Set.Icc 0 c) ∧ StrictMonoOn f (Set.Icc c 1)) :=
  Iff.rfl

/-- Topological transitivity of `f` on `[0, 1]`: for every pair of open sets `U, V ⊆ ℝ`
meeting `[0, 1]`, some forward iterate of `U ∩ [0, 1]` meets `V ∩ [0, 1]` (Devaney chaos,
Remark 3, `main.tex:318`). -/
def IsTopTransitiveOnIcc (f : ℝ → ℝ) : Prop :=
  ∀ U V : Set ℝ, IsOpen U → IsOpen V → (U ∩ unitIcc).Nonempty → (V ∩ unitIcc).Nonempty →
    ∃ k : ℕ, ∃ x ∈ U ∩ unitIcc, f^[k] x ∈ V ∩ unitIcc

/-- Characterization of `IsTopTransitiveOnIcc`. -/
theorem isTopTransitiveOnIcc_iff {f : ℝ → ℝ} :
    IsTopTransitiveOnIcc f ↔
      ∀ U V : Set ℝ, IsOpen U → IsOpen V → (U ∩ unitIcc).Nonempty → (V ∩ unitIcc).Nonempty →
        ∃ k : ℕ, ∃ x ∈ U ∩ unitIcc, f^[k] x ∈ V ∩ unitIcc :=
  Iff.rfl

/-- Density of periodic points of `f` in `[0, 1]`: every open set `U ⊆ ℝ` meeting `[0, 1]`
contains a periodic point `x ∈ U ∩ [0, 1]` of positive period (Devaney chaos,
Remark 3, `main.tex:318`). -/
def HasDensePeriodicPtsOnIcc (f : ℝ → ℝ) : Prop :=
  ∀ U : Set ℝ, IsOpen U → (U ∩ unitIcc).Nonempty →
    ∃ x ∈ U ∩ unitIcc, x ∈ Function.periodicPts f

/-- Characterization of `HasDensePeriodicPtsOnIcc`. -/
theorem hasDensePeriodicPtsOnIcc_iff {f : ℝ → ℝ} :
    HasDensePeriodicPtsOnIcc f ↔
      ∀ U : Set ℝ, IsOpen U → (U ∩ unitIcc).Nonempty →
        ∃ x ∈ U ∩ unitIcc, x ∈ Function.periodicPts f :=
  Iff.rfl

/-- Sensitive dependence on initial conditions on `[0, 1]`: there exists `δ > 0` such that
arbitrarily close to any `x ∈ [0, 1]` there is `y ∈ [0, 1]` whose orbit separates from `x`'s
by at least `δ` (Devaney chaos, Remark 3, `main.tex:318`). -/
def HasSensitiveDependenceOnIcc (f : ℝ → ℝ) : Prop :=
  ∃ δ > (0 : ℝ), ∀ x ∈ unitIcc, ∀ ε > (0 : ℝ),
    ∃ y ∈ unitIcc, ∃ k : ℕ, |y - x| < ε ∧ δ ≤ |f^[k] y - f^[k] x|

/-- Characterization of `HasSensitiveDependenceOnIcc`. -/
theorem hasSensitiveDependenceOnIcc_iff {f : ℝ → ℝ} :
    HasSensitiveDependenceOnIcc f ↔
      ∃ δ > (0 : ℝ), ∀ x ∈ unitIcc, ∀ ε > (0 : ℝ),
        ∃ y ∈ unitIcc, ∃ k : ℕ, |y - x| < ε ∧ δ ≤ |f^[k] y - f^[k] x| :=
  Iff.rfl

/-- Devaney's definition of a continuous chaotic map on `[0, 1]` (Remark 3, `main.tex:318`):
self-map of `[0, 1]`, continuous, topologically transitive, dense periodic points, and sensitive
dependence on initial conditions. -/
def IsDevaneyChaoticOnIcc (f : ℝ → ℝ) : Prop :=
  MapsTo f unitIcc unitIcc ∧
    ContinuousOn f unitIcc ∧
    IsTopTransitiveOnIcc f ∧
    HasDensePeriodicPtsOnIcc f ∧
    HasSensitiveDependenceOnIcc f

/-- Characterization of `IsDevaneyChaoticOnIcc`. -/
theorem isDevaneyChaoticOnIcc_iff {f : ℝ → ℝ} :
    IsDevaneyChaoticOnIcc f ↔
      MapsTo f unitIcc unitIcc ∧
        ContinuousOn f unitIcc ∧
        IsTopTransitiveOnIcc f ∧
        HasDensePeriodicPtsOnIcc f ∧
        HasSensitiveDependenceOnIcc f :=
  Iff.rfl

/-- A step function `g : [0, 1] → α` is constant on each piece of a finite partition of `[0, 1]`
into intervals (`Set.OrdConnected` subsets) (`main.tex:272, 295`). -/
def IsStepFunctionOnIcc {α : Type*} (g : ℝ → α) : Prop :=
  ∃ P : Finset (Set ℝ),
    (∀ J ∈ P, J.OrdConnected) ∧
    (⋃ J ∈ P, J) = unitIcc ∧
    ∀ J ∈ P, ∃ σ : α, ∀ x ∈ J, g x = σ

/-- Characterization of `IsStepFunctionOnIcc`. -/
theorem isStepFunctionOnIcc_iff {α : Type*} {g : ℝ → α} :
    IsStepFunctionOnIcc g ↔
      ∃ P : Finset (Set ℝ),
        (∀ J ∈ P, J.OrdConnected) ∧
        (⋃ J ∈ P, J) = unitIcc ∧
        ∀ J ∈ P, ∃ σ : α, ∀ x ∈ J, g x = σ :=
  Iff.rfl

/-! ### Chaos-based stream cipher and candidate sets (`main.tex:272, 293-305`) -/

/-- The `i`-th output symbol `G^i(x) := g(f^[i] x)` of a chaos-based stream cipher
(`main.tex:272, 348`). -/
@[expose]
def chaoticStreamOutput {α : Type*} (f : ℝ → ℝ) (g : ℝ → α) (i : ℕ) (x : ℝ) : α :=
  g (f^[i] x)

/-- Step-`0` evaluation of `chaoticStreamOutput`. -/
@[simp]
theorem chaoticStreamOutput_zero {α : Type*} (f : ℝ → ℝ) (g : ℝ → α) (x : ℝ) :
    chaoticStreamOutput f g 0 x = g x :=
  rfl

/-- One-step shift identity for `chaoticStreamOutput`. -/
theorem chaoticStreamOutput_succ {α : Type*} (f : ℝ → ℝ) (g : ℝ → α) (i : ℕ) (x : ℝ) :
    chaoticStreamOutput f g (i + 1) x = chaoticStreamOutput f g i (f x) := by
  simp only [chaoticStreamOutput, Function.iterate_succ_apply]

/-- Candidate initial-condition set `A^(t) = {x ∈ [0, 1] | ∀ 1 ≤ i ≤ t, G^i(x) = c_i}`
matching an observed output sequence `c = [c₁, …, cₜ]` (`main.tex:263, 293-305`). -/
@[expose]
def candidateSet {α : Type*} (f : ℝ → ℝ) (g : ℝ → α) (c : List α) : Set ℝ :=
  {x ∈ unitIcc | ∀ i : Fin c.length, chaoticStreamOutput f g (i.1 + 1) x = c[i]}

/-- Membership characterization for `candidateSet`. -/
theorem mem_candidateSet_iff {α : Type*} {f : ℝ → ℝ} {g : ℝ → α} {c : List α} {x : ℝ} :
    x ∈ candidateSet f g c ↔
      x ∈ unitIcc ∧ ∀ i : Fin c.length, g (f^[i.1 + 1] x) = c[i] :=
  Iff.rfl

/-- Observing the empty output sequence leaves all of `[0, 1]` as candidates. -/
@[simp]
theorem candidateSet_nil {α : Type*} (f : ℝ → ℝ) (g : ℝ → α) :
    candidateSet f g ([] : List α) = unitIcc := by
  ext x
  simp [candidateSet]

/-- Appending more observed symbols shrinks (or preserves) the candidate set
(`S_{i+t} ⊆ … ⊆ S_i`, `main.tex:263`). -/
theorem candidateSet_append_subset {α : Type*} (f : ℝ → ℝ) (g : ℝ → α) (c₁ c₂ : List α) :
    candidateSet f g (c₁ ++ c₂) ⊆ candidateSet f g c₁ := by
  intro x hx
  refine ⟨hx.1, fun i => ?_⟩
  have hi : i.1 < (c₁ ++ c₂).length := by
    rw [List.length_append]
    omega
  have h := hx.2 ⟨i.1, hi⟩
  simpa [List.getElem_append_left i.2] using h

/-- Exact decomposition of `candidateSet f g (c ++ [σ])` as the intersection of `candidateSet f g c`
with the `(|c| + 1)`-st preimage condition `G^{|c|+1}(x) = σ`. -/
theorem candidateSet_concat {α : Type*} (f : ℝ → ℝ) (g : ℝ → α) (c : List α) (σ : α) :
    candidateSet f g (c ++ [σ]) =
      candidateSet f g c ∩ {x | chaoticStreamOutput f g (c.length + 1) x = σ} := by
  ext x
  constructor
  · intro hx
    refine ⟨candidateSet_append_subset f g c [σ] hx, ?_⟩
    have hi : c.length < (c ++ [σ]).length := by simp
    have h := hx.2 ⟨c.length, hi⟩
    simpa using h
  · rintro ⟨hx, hlast⟩
    refine ⟨hx.1, fun i => ?_⟩
    have hi_le : i.1 ≤ c.length := by
      have hi := i.2
      simp only [List.length_append, List.length_singleton] at hi
      omega
    rcases Nat.lt_or_eq_of_le hi_le with hlt | heq
    · have := hx.2 ⟨i.1, hlt⟩
      simpa [List.getElem_append_left hlt] using this
    · have hi_eq : (c ++ [σ])[i] = σ := by
        simp [Fin.getElem_fin, heq]
      rw [hi_eq, heq]
      exact hlast

/-- Membership characterization for `candidateSet f g (c ++ [σ])`. -/
theorem mem_candidateSet_concat_iff {α : Type*} {f : ℝ → ℝ} {g : ℝ → α} {c : List α} {σ : α}
    {x : ℝ} :
    x ∈ candidateSet f g (c ++ [σ]) ↔
      x ∈ candidateSet f g c ∧ g (f^[c.length + 1] x) = σ := by
  rw [candidateSet_concat]
  rfl

/-- Any true initial condition `k ∈ [0, 1]` shifted to state `f^[m - 1] k` belongs to
`candidateSet` for the contiguous output window `{G^j(k)}_{j=m}^{m+t-1}` (`main.tex:279-281`). -/
theorem iterate_mem_candidateSet {α : Type*} {f : ℝ → ℝ} (hf : MapsTo f unitIcc unitIcc)
    (g : ℝ → α) {k : ℝ} (hk : k ∈ unitIcc) (s t : ℕ) :
    f^[s] k ∈
      candidateSet f g (List.ofFn fun i : Fin t => chaoticStreamOutput f g (s + i.1 + 1) k) := by
  refine ⟨hf.iterate s hk, fun i => ?_⟩
  have hget :
      (List.ofFn fun j : Fin t => chaoticStreamOutput f g (s + j.1 + 1) k)[i] =
        chaoticStreamOutput f g (s + i.1 + 1) k := by
    simp [Fin.getElem_fin]
  rw [hget]
  simp only [chaoticStreamOutput, ← Function.iterate_add_apply]
  rw [show i.1 + 1 + s = s + i.1 + 1 by omega]

/-- Once an adversary recovers `x = f^[s] k`, every future stream-cipher symbol from `x` matches
the stream cipher from `k` shifted by `s` (`main.tex:305`). -/
theorem future_stream_eq_of_state_eq {α : Type*} (f : ℝ → ℝ) (g : ℝ → α)
    {x k : ℝ} {s : ℕ} (hx : x = f^[s] k) (j : ℕ) :
    chaoticStreamOutput f g j x = chaoticStreamOutput f g (s + j) k := by
  simp only [chaoticStreamOutput, hx, ← Function.iterate_add_apply, Nat.add_comm j s]

/-! ### The tent map and threshold encoder (`main.tex:334-348, 380`) -/

/-- The tent map `f_μ(x) = μ · min(x, 1 - x)` with parameter `μ` (`main.tex:336`). -/
@[expose]
def tentMap (μ x : ℝ) : ℝ :=
  μ * min x (1 - x)

/-- The threshold encoding function `g : [0, 1] → Bool` (`0` for `x ≤ 1/2`, `1` for `x > 1/2`,
Eq. (6), `main.tex:342-347`). -/
@[expose]
noncomputable def tentEncoder (x : ℝ) : Bool :=
  by classical exact decide ((1 : ℝ) / 2 < x)

/-- The `i`-th output bit `G^i(x) = g(f_μ^[i] x)` of the tent-map stream cipher
(`main.tex:348`). -/
@[expose]
noncomputable def tentStreamBit (μ : ℝ) (i : ℕ) (x : ℝ) : Bool :=
  chaoticStreamOutput (tentMap μ) tentEncoder i x

/-- Exact integer arithmetic step `T_n(k) = 2 · min(k, 2^n - k)` corresponding to `tentMap 2`
on `dyadicGrid n` (`main.tex:380`). -/
@[expose]
def dyadicTentStep (n k : ℕ) : ℕ :=
  2 * min k (2 ^ n - k)

/-- Symmetry of the tent map: `f_μ(1 - x) = f_μ(x)`. -/
@[simp]
theorem tentMap_one_sub (μ x : ℝ) : tentMap μ (1 - x) = tentMap μ x := by
  simp [tentMap, min_comm]

/-- Left-half formula for `tentMap μ`: for `x ≤ 1/2`, `f_μ(x) = μ * x`. -/
theorem tentMap_of_le_half (μ : ℝ) {x : ℝ} (hx : x ≤ 1 / 2) :
    tentMap μ x = μ * x := by
  have h : x ≤ 1 - x := by linarith
  simp [tentMap, min_eq_left h]

/-- Right-half formula for `tentMap μ`: for `1/2 ≤ x`, `f_μ(x) = μ * (1 - x)`. -/
theorem tentMap_of_half_le (μ : ℝ) {x : ℝ} (hx : 1 / 2 ≤ x) :
    tentMap μ x = μ * (1 - x) := by
  have h : 1 - x ≤ x := by linarith
  simp [tentMap, min_eq_right h]

/-- Value of `tentMap μ` at `0`. -/
@[simp]
theorem tentMap_zero (μ : ℝ) : tentMap μ 0 = 0 := by
  simp [tentMap]

/-- Value of `tentMap μ` at `1`. -/
@[simp]
theorem tentMap_one (μ : ℝ) : tentMap μ 1 = 0 := by
  simp [tentMap]

/-- Peak value of `tentMap μ` at `2⁻¹ = 1/2`. -/
@[simp]
theorem tentMap_inv_two (μ : ℝ) : tentMap μ (2 : ℝ)⁻¹ = μ / 2 := by
  rw [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, tentMap_of_le_half μ le_rfl]
  ring

/-- Peak value of `tentMap μ` at `1/2`. -/
theorem tentMap_half (μ : ℝ) : tentMap μ (1 / 2) = μ / 2 := by
  rw [one_div, tentMap_inv_two]

/-- `tentMap μ` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_tentMap (μ : ℝ) : Continuous (tentMap μ) := by
  unfold tentMap
  fun_prop

/-- Upper bound `tentMap μ x ≤ μ / 2` for every `μ ≥ 0` and `x : ℝ`. -/
theorem tentMap_le_half_mul {μ : ℝ} (hμ0 : 0 ≤ μ) (x : ℝ) : tentMap μ x ≤ μ / 2 := by
  have hmin : min x (1 - x) ≤ 1 / 2 := by
    by_cases h : x ≤ 1 / 2
    · exact le_trans (min_le_left _ _) h
    · exact le_trans (min_le_right _ _) (by linarith)
  unfold tentMap
  nlinarith

/-- `tentMap μ` maps `[0, 1]` into `[0, 1]` for every `μ ∈ [0, 2]`. -/
theorem tentMap_mapsTo_unitIcc {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ2 : μ ≤ 2) :
    MapsTo (tentMap μ) unitIcc unitIcc := by
  intro x hx
  have hmin0 : 0 ≤ min x (1 - x) := le_min hx.1 (by linarith [hx.2])
  have hmin_half : min x (1 - x) ≤ 1 / 2 := by
    by_cases h : x ≤ 1 / 2
    · exact le_trans (min_le_left _ _) h
    · exact le_trans (min_le_right _ _) (by linarith)
  refine ⟨mul_nonneg hμ0 hmin0, ?_⟩
  unfold tentMap
  nlinarith

/-- `tentEncoder x = true` iff `1/2 < x`. -/
theorem tentEncoder_eq_true_iff (x : ℝ) : tentEncoder x = true ↔ (1 : ℝ) / 2 < x := by
  classical
  simp [tentEncoder]

/-- `tentEncoder x = false` iff `x ≤ 1/2`. -/
theorem tentEncoder_eq_false_iff (x : ℝ) : tentEncoder x = false ↔ x ≤ (1 : ℝ) / 2 := by
  classical
  simp [tentEncoder]

/-- `tentEncoder` is a 2-piece step function on `[0, 1]`. -/
theorem tentEncoder_isStepFunctionOnIcc : IsStepFunctionOnIcc tentEncoder := by
  classical
  refine ⟨{Set.Icc (0 : ℝ) (1 / 2), Set.Ioc (1 / 2) 1}, ?_, ?_, ?_⟩
  · intro J hJ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl
    · exact ordConnected_Icc
    · exact ordConnected_Ioc
  · ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, iUnion_iUnion_eq_or_left,
      iUnion_iUnion_eq_left, mem_union, mem_Icc, mem_Ioc, unitIcc]
    constructor
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> constructor <;> linarith
    · rintro ⟨h0, h1⟩
      by_cases h : x ≤ 1 / 2
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨lt_of_not_ge h, h1⟩
  · intro J hJ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hJ
    rcases hJ with rfl | rfl
    · exact ⟨false, fun x hx => (tentEncoder_eq_false_iff x).mpr hx.2⟩
    · exact ⟨true, fun x hx => (tentEncoder_eq_true_iff x).mpr hx.1⟩

/-- Characterization of `tentStreamBit μ i x` in terms of `tentEncoder` and `(tentMap μ)^[i]`. -/
theorem tentStreamBit_eq_tentEncoder (μ : ℝ) (i : ℕ) (x : ℝ) :
    tentStreamBit μ i x = tentEncoder ((tentMap μ)^[i] x) :=
  rfl

/-- `tentStreamBit μ i x = true` iff `1/2 < (tentMap μ)^[i] x`. -/
theorem tentStreamBit_eq_true_iff (μ : ℝ) (i : ℕ) (x : ℝ) :
    tentStreamBit μ i x = true ↔ (1 : ℝ) / 2 < (tentMap μ)^[i] x :=
  tentEncoder_eq_true_iff _

/-- `tentStreamBit μ i x = false` iff `(tentMap μ)^[i] x ≤ 1/2`. -/
theorem tentStreamBit_eq_false_iff (μ : ℝ) (i : ℕ) (x : ℝ) :
    tentStreamBit μ i x = false ↔ (tentMap μ)^[i] x ≤ (1 : ℝ) / 2 :=
  tentEncoder_eq_false_iff _

/-- Step shift for `tentStreamBit`: `G^{i + 1}(x) = G^i(f_μ(x))`. -/
theorem tentStreamBit_succ (μ : ℝ) (i : ℕ) (x : ℝ) :
    tentStreamBit μ (i + 1) x = tentStreamBit μ i (tentMap μ x) := by
  simp only [tentStreamBit, chaoticStreamOutput, Function.iterate_succ_apply]

/-- Symmetry of the tent-map stream cipher: `1 - x` and `x` produce identical outputs for every
step `i ≥ 1`. -/
theorem tentStreamBit_one_sub (μ : ℝ) {i : ℕ} (hi : 1 ≤ i) (x : ℝ) :
    tentStreamBit μ i (1 - x) = tentStreamBit μ i x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  simp only [tentStreamBit, chaoticStreamOutput, Function.iterate_succ_apply, tentMap_one_sub]

/-- Left-half formula for `dyadicTentStep n`: when `2 * k ≤ 2 ^ n`, `T_n(k) = 2 * k`. -/
theorem dyadicTentStep_of_le {n k : ℕ} (hk : 2 * k ≤ 2 ^ n) :
    dyadicTentStep n k = 2 * k := by
  unfold dyadicTentStep
  omega

/-- Right-half formula for `dyadicTentStep n`: when `2 ^ n ≤ 2 * k`, `T_n(k) = 2 * (2 ^ n - k)`. -/
theorem dyadicTentStep_of_ge {n k : ℕ} (hk : 2 ^ n ≤ 2 * k) :
    dyadicTentStep n k = 2 * (2 ^ n - k) := by
  unfold dyadicTentStep
  omega

/-- Symmetry of `dyadicTentStep n` under reflection `k ↦ 2^n - k`. -/
theorem dyadicTentStep_symm {n k : ℕ} (hk : k ≤ 2 ^ n) :
    dyadicTentStep n (2 ^ n - k) = dyadicTentStep n k := by
  unfold dyadicTentStep
  omega

/-- `dyadicTentStep n 0 = 0`. -/
@[simp]
theorem dyadicTentStep_zero (n : ℕ) : dyadicTentStep n 0 = 0 := by
  simp [dyadicTentStep]

/-- `dyadicTentStep n (2 ^ n) = 0`. -/
@[simp]
theorem dyadicTentStep_two_pow (n : ℕ) : dyadicTentStep n (2 ^ n) = 0 := by
  simp [dyadicTentStep]

/-- Halving `dyadicTentStep n k` recovers `min k (2 ^ n - k)`. -/
theorem dyadicTentStep_div_two (n k : ℕ) :
    dyadicTentStep n k / 2 = min k (2 ^ n - k) := by
  unfold dyadicTentStep
  omega

/-- Every value of `dyadicTentStep n k` is divisible by `2`. -/
theorem two_dvd_dyadicTentStep (n k : ℕ) : 2 ∣ dyadicTentStep n k :=
  ⟨min k (2 ^ n - k), rfl⟩

/-- `2 * min k (2 ^ n - k)` equals `dyadicTentStep n k`. -/
theorem two_mul_min_eq_dyadicTentStep (n k : ℕ) :
    2 * min k (2 ^ n - k) = dyadicTentStep n k :=
  rfl

/-- Exact agreement between `tentMap 2` on `dyadicPoint n k` and integer `dyadicTentStep n k`. -/
theorem tentMap_two_dyadicPoint {n k : ℕ} (hk : k ≤ 2 ^ n) :
    tentMap 2 (dyadicPoint n k) = dyadicPoint n (dyadicTentStep n k) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hcast : ((2 ^ n - k : ℕ) : ℝ) = (2 : ℝ) ^ n - (k : ℝ) := by
    rw [Nat.cast_sub hk]
    simp
  have h1 : 1 - dyadicPoint n k = dyadicPoint n (2 ^ n - k) := by
    rw [dyadicPoint, dyadicPoint, hcast, sub_div, div_self hpow.ne']
  rw [tentMap, h1, dyadicTentStep, dyadicPoint, dyadicPoint, dyadicPoint]
  push_cast
  rw [min_div_div_right hpow.le, mul_div_assoc]

/-- `dyadicTentStep n` maps `{0, …, 2^n}` into `{0, …, 2^n}`. -/
theorem dyadicTentStep_le {n k : ℕ} (hk : k ≤ 2 ^ n) : dyadicTentStep n k ≤ 2 ^ n := by
  unfold dyadicTentStep
  omega

/-- Iterates of `tentMap 2` on `dyadicPoint n k` match iterates of `dyadicTentStep n`. -/
theorem tentMap_two_iterate_dyadicPoint {n k : ℕ} (hk : k ≤ 2 ^ n) (j : ℕ) :
    (tentMap 2)^[j] (dyadicPoint n k) = dyadicPoint n ((dyadicTentStep n)^[j] k) := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      tentMap_two_dyadicPoint hk, ih (dyadicTentStep_le hk)]

end Papers.arxiv_2405_03038
