module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Lazag, "The 2D Toda lattice
   hierarchy for multiplicative statistics of Schur measures", arXiv:2403.18141 (v3),
   https://arxiv.org/abs/2403.18141. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.Algebra.InfiniteSum.Module

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Analytic Parameter Sequences, Generating Functions $Z_{t,t'}$, $\gamma$, $J$, and Kernel $K$

This module formalizes the half-integer lattice $\mathbb{Z}' = \mathbb{Z} + 1/2$, analytic
parameter sequences $t = (t_1, t_2, \dots) \in \mathbb{C}^{\mathbb{N}_+}$, partition function
$Z_{t,t'}$, exponential generating functions $\gamma(z, t)$ and $J(z; t, t')$, Laurent coefficients
$J_k(t, t')$, and correlation kernel $K_{t,t',\sigma}(x, y)$ from Pierre Lazag's *The 2D Toda
lattice hierarchy for multiplicative statistics of Schur measures* (`arXiv:2403.18141v3`,
Section 1.1).

## Main declarations

* `Papers.«arxiv-2403.18141».HalfInt`: canonical carrier for $\mathbb{Z}' = \mathbb{Z} + 1/2$, with
  `HalfInt.toReal : HalfInt → ℝ` (`k + 1/2`), `HalfInt.neg`, `HalfInt.addInt`, `HalfInt.addToInt`,
  `HalfInt.isPos`, and `HalfInt.posIndicator`.
* `Papers.«arxiv-2403.18141».ParamSeq`, `Papers.«arxiv-2403.18141».HasAnalyticRadius`,
  `Papers.«arxiv-2403.18141».shiftUnit`: parameter sequences $t = (t_1, t_2, \dots) \in \mathbb{C}$,
  analyticity condition $\sum_{n \ge 1} \|t_n\| R^n < \infty$ ($R > 1$), and Miwa shift
  $\{z\} = (z, z^2/2, z^3/3, \dots)$.
* `Papers.«arxiv-2403.18141».zPartFn`, `Papers.«arxiv-2403.18141».gammaFn`,
  `Papers.«arxiv-2403.18141».jFn`: partition function $Z_{t,t'}$, $\gamma(z, t)$, and
  $J(z; t, t') = \gamma(z, t) / \gamma(z^{-1}, t')$.
* `Papers.«arxiv-2403.18141».gammaCoeff`, `Papers.«arxiv-2403.18141».jCoeff`: power-series
  coefficients of $\gamma(z, t)$, Laurent coefficients $J_k(t, t')$, geometric decay estimates,
  Laurent expansion `hasSum_jCoeff`, and identities `jCoeff_neg_neg_neg`,
  `hasSum_jCoeff_neg_neg_inv`.
* `Papers.«arxiv-2403.18141».kernelCoeff`,
  `Papers.«arxiv-2403.18141».kernelCoeff_swap_params_transpose`: correlation kernel
  $K_{t,t',\sigma}(x, y)$ and its parameter-swap transpose symmetry.

## Source correspondence

* Section 1.1 (`arXiv:2403.18141v3`, `2D_Toda_mult._schur._main_1_.tex:100--143`):
  `eq:defZ`, `(2)` (`Z_{t,t'} = Z_{-t,-t'} = Z_{t',t}`), `eq:J1`–`eq:J4`, `cond:l1`,
  `eq:defK`, and `eq:symK` (`kernelCoeff_swap_params_transpose`).
-/

public section

namespace Papers.arxiv_2403_18141

open Complex Filter Finset Topology

/-! ### Half-integers $\mathbb{Z}' = \mathbb{Z} + 1/2$ -/

/-- The half-integer lattice $\mathbb{Z}' = \mathbb{Z} + 1/2$, represented by its integer floor
`toInt : ℤ` corresponding to `(toInt : ℝ) + 1/2`. -/
@[ext]
structure HalfInt where
  /-- Integer floor $n \in \mathbb{Z}$ representing $n + 1/2$. -/
  toInt : ℤ
  deriving DecidableEq

namespace HalfInt

/-- Equivalence between `HalfInt` and `ℤ`. -/
@[expose] def equivInt : HalfInt ≃ ℤ where
  toFun x := x.toInt
  invFun n := ⟨n⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Countable HalfInt := Countable.of_equiv ℤ equivInt.symm

instance : Inhabited HalfInt := ⟨⟨0⟩⟩

/-- Real value `(x.toInt : ℝ) + 1 / 2` of a half-integer `x`. -/
noncomputable def toReal (x : HalfInt) : ℝ := (x.toInt : ℝ) + 1 / 2

lemma toReal_def (x : HalfInt) : x.toReal = (x.toInt : ℝ) + 1 / 2 := by rfl

/-- Linear order on `HalfInt` induced from `toInt : ℤ`. -/
instance instLinearOrder : LinearOrder HalfInt :=
  LinearOrder.lift' toInt fun _ _ h ↦ HalfInt.ext h

@[simp, grind =]
lemma toInt_lt_toInt {x y : HalfInt} : x.toInt < y.toInt ↔ x < y := Iff.rfl

@[simp, grind =]
lemma toInt_le_toInt {x y : HalfInt} : x.toInt ≤ y.toInt ↔ x ≤ y := Iff.rfl

/-- Negation on $\mathbb{Z}' = \mathbb{Z} + 1/2$: `-(n + 1/2) = (-n - 1) + 1/2`. -/
@[expose] def neg (x : HalfInt) : HalfInt := ⟨-x.toInt - 1⟩

instance : Neg HalfInt := ⟨neg⟩

@[simp, grind =]
lemma neg_toInt (x : HalfInt) : (-x).toInt = -x.toInt - 1 := by rfl

@[simp, grind =]
lemma neg_neg (x : HalfInt) : -(-x) = x := by
  ext; simp

@[simp, grind =]
lemma neg_toReal (x : HalfInt) : (-x).toReal = -x.toReal := by
  simp [toReal_def]; ring

/-- Integer translation $x + n$ on $\mathbb{Z}'$. -/
@[expose] def addInt (x : HalfInt) (n : ℤ) : HalfInt := ⟨x.toInt + n⟩

@[simp, grind =]
lemma addInt_toInt (x : HalfInt) (n : ℤ) : (x.addInt n).toInt = x.toInt + n := by rfl

@[simp, grind =]
lemma addInt_zero (x : HalfInt) : x.addInt 0 = x := by ext; simp

lemma addInt_add (x : HalfInt) (m n : ℤ) : (x.addInt m).addInt n = x.addInt (m + n) := by
  ext; simp [add_assoc]

/-- Sum of two half-integers $x + y \in \mathbb{Z}$, namely `x.toInt + y.toInt + 1`. -/
@[expose] def addToInt (x y : HalfInt) : ℤ := x.toInt + y.toInt + 1

lemma addToInt_comm (x y : HalfInt) : x.addToInt y = y.addToInt x := by
  simp [addToInt]; ring

@[simp, grind =]
lemma addToInt_neg_left (x y : HalfInt) : (-x).addToInt y = y.toInt - x.toInt := by
  simp [addToInt]; ring

@[simp, grind =]
lemma neg_addToInt (x y : HalfInt) : -(x.addToInt y) = (-x).addToInt (-y) := by
  simp [addToInt]; ring

@[simp, grind =]
lemma addToInt_addInt_left (x y : HalfInt) (n : ℤ) :
    (x.addInt n).addToInt y = x.addToInt y + n := by
  simp [addToInt]; ring

@[simp, grind =]
lemma addToInt_addInt_right (x y : HalfInt) (n : ℤ) :
    x.addToInt (y.addInt n) = x.addToInt y + n := by
  simp [addToInt]; ring

/-- Positive half-integers $\mathbb{Z}'_{> 0} = \{1/2, 3/2, \dots\}$ (`0 ≤ x.toInt`). -/
@[expose] def isPos (x : HalfInt) : Prop := 0 ≤ x.toInt

instance (x : HalfInt) : Decidable x.isPos := inferInstanceAs (Decidable (0 ≤ x.toInt))

@[simp, grind =]
lemma isPos_iff (x : HalfInt) : x.isPos ↔ 0 ≤ x.toInt := Iff.rfl

lemma neg_isPos_iff (x : HalfInt) : (-x).isPos ↔ ¬x.isPos := by
  simp [isPos]; omega

/-- Indicator weight $\mathbf{1}_{\mathbb{Z}'_{>0}}$ on `HalfInt`. -/
noncomputable def posIndicator (x : HalfInt) : ℝ := if x.isPos then 1 else 0

@[grind =]
lemma posIndicator_apply (x : HalfInt) :
    posIndicator x = if 0 ≤ x.toInt then 1 else 0 := by rfl

lemma posIndicator_mem_Icc (x : HalfInt) : posIndicator x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [posIndicator_apply]; split_ifs <;> norm_num

/-- Bijection between `HalfInt` and `ℕ ⊕ ℕ` splitting into $x > 0$ and $x < 0$. -/
@[expose] def equivNatSumNat : HalfInt ≃ ℕ ⊕ ℕ where
  toFun x := if 0 ≤ x.toInt then Sum.inl x.toInt.toNat else Sum.inr (-x.toInt - 1).toNat
  invFun s := match s with
    | Sum.inl n => ⟨(n : ℤ)⟩
    | Sum.inr n => ⟨-((n : ℤ) + 1)⟩
  left_inv x := by
    dsimp only
    split_ifs with h <;> ext <;> simp <;> omega
  right_inv s := by
    cases s with
    | inl n => simp
    | inr n =>
      have hn : ¬ (0 : ℤ) ≤ -((n : ℤ) + 1) := by omega
      simp only [hn, ↓reduceIte]
      congr 1
      omega

lemma summable_iff_nat {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] (f : HalfInt → E) :
    Summable f ↔
      Summable (fun n : ℕ ↦ f ⟨n⟩) ∧ Summable (fun n : ℕ ↦ f ⟨-(n : ℤ) - 1⟩) := by
  constructor
  · intro h
    refine ⟨h.comp_injective fun a b hab ↦ ?_, h.comp_injective fun a b hab ↦ ?_⟩
    · have := congrArg HalfInt.toInt hab; dsimp at this; omega
    · have := congrArg HalfInt.toInt hab; dsimp at this; omega
  · rintro ⟨h1, h2⟩
    have hsum : HasSum (Sum.elim (fun n : ℕ ↦ f ⟨n⟩) (fun n : ℕ ↦ f ⟨-(n : ℤ) - 1⟩))
        ((∑' n : ℕ, f ⟨n⟩) + ∑' n : ℕ, f ⟨-(n : ℤ) - 1⟩) :=
      h1.hasSum.sum h2.hasSum
    have hcongr : (f ∘ equivNatSumNat.symm) =
        Sum.elim (fun n : ℕ ↦ f ⟨n⟩) (fun n : ℕ ↦ f ⟨-(n : ℤ) - 1⟩) := by
      ext s
      cases s with
      | inl n => rfl
      | inr n =>
        dsimp [Function.comp_apply, Sum.elim_inr]
        congr 1; ext; dsimp [equivNatSumNat]; omega
    rw [← hcongr] at hsum
    exact (equivNatSumNat.symm.hasSum_iff.mp hsum).summable

end HalfInt

/-! ### Parameter sequences, analyticity radius, $Z_{t,t'}$, $\gamma$, and $J$ -/

/-- Parameter sequences $t = (t_1, t_2, \dots) \in \mathbb{C}^{\mathbb{N}_+}$. -/
abbrev ParamSeq := ℕ+ → ℂ

/-- A parameter sequence $t$ has analyticity radius $R > 1$ if
$\sum_{n \ge 1} \|t_n\| R^n < \infty$, ensuring $\sum_{n \ge 1} t_n z^n$ converges absolutely on
$\{|z| < R\}$ and $J(z; t, t')$ is analytic in an annulus containing the unit circle. -/
@[expose] def HasAnalyticRadius (t : ParamSeq) (R : ℝ) : Prop :=
  1 < R ∧ Summable (fun n : ℕ+ ↦ ‖t n‖ * R ^ (n : ℕ))

lemma hasAnalyticRadius_def (t : ParamSeq) (R : ℝ) :
    HasAnalyticRadius t R = (1 < R ∧ Summable (fun n : ℕ+ ↦ ‖t n‖ * R ^ (n : ℕ))) := rfl

/-- Miwa shift $\{z\} = (z, z^2/2, z^3/3, \dots)$. -/
@[expose] noncomputable def shiftUnit (z : ℂ) : ParamSeq := fun n ↦ z ^ (n : ℕ) / (n : ℂ)

@[grind =]
lemma shiftUnit_apply (z : ℂ) (n : ℕ+) : shiftUnit z n = z ^ (n : ℕ) / (n : ℂ) := rfl

lemma hasAnalyticRadius_zero {R : ℝ} (hR : 1 < R) : HasAnalyticRadius 0 R :=
  ⟨hR, by simp⟩

lemma hasAnalyticRadius_neg {t : ParamSeq} {R : ℝ} (ht : HasAnalyticRadius t R) :
    HasAnalyticRadius (-t) R :=
  ⟨ht.1, ht.2.congr fun n ↦ by simp⟩

lemma hasAnalyticRadius_smul {t : ParamSeq} {R : ℝ} (ht : HasAnalyticRadius t R) (c : ℂ) :
    HasAnalyticRadius (c • t) R := by
  refine ⟨ht.1, (ht.2.mul_left ‖c‖).congr fun n ↦ ?_⟩
  simp [mul_assoc]

lemma hasAnalyticRadius_add {t s : ParamSeq} {R : ℝ}
    (ht : HasAnalyticRadius t R) (hs : HasAnalyticRadius s R) :
    HasAnalyticRadius (t + s) R := by
  have hR : 0 ≤ R := by linarith [ht.1]
  refine ⟨ht.1, .of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR _))
    (fun n ↦ ?_) (ht.2.add hs.2)⟩
  calc ‖(t + s) n‖ * R ^ (n : ℕ)
      ≤ (‖t n‖ + ‖s n‖) * R ^ (n : ℕ) :=
        mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hR _)
    _ = ‖t n‖ * R ^ (n : ℕ) + ‖s n‖ * R ^ (n : ℕ) := by ring

lemma hasAnalyticRadius_sub {t s : ParamSeq} {R : ℝ}
    (ht : HasAnalyticRadius t R) (hs : HasAnalyticRadius s R) :
    HasAnalyticRadius (t - s) R := by
  rw [sub_eq_add_neg]; exact hasAnalyticRadius_add ht (hasAnalyticRadius_neg hs)

lemma hasAnalyticRadius_mono {t : ParamSeq} {R R' : ℝ}
    (ht : HasAnalyticRadius t R) (hR' : 1 < R') (hRR' : R' ≤ R) :
    HasAnalyticRadius t R' := by
  have hR'0 : 0 ≤ R' := by linarith
  refine ⟨hR', ht.2.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR'0 _))
    (fun n ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR'0 hRR' _) (norm_nonneg _))⟩

lemma hasAnalyticRadius_shiftUnit {z : ℂ} {R : ℝ} (h1 : 1 < R) (hzR : ‖z‖ * R < 1) :
    HasAnalyticRadius (shiftUnit z) R := by
  have hR0 : 0 ≤ R := by linarith
  refine ⟨h1, ?_⟩
  have hr_nonneg : 0 ≤ ‖z‖ * R := mul_nonneg (norm_nonneg z) hR0
  have hgeom := summable_geometric_of_lt_one hr_nonneg hzR
  refine (hgeom.subtype _).of_nonneg_of_le
    (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR0 _)) fun n ↦ ?_
  rw [shiftUnit_apply, norm_div, norm_pow, Complex.norm_natCast]
  have hn1 : (1 : ℝ) ≤ (n : ℕ) := by exact_mod_cast n.pos
  calc (‖z‖ ^ (n : ℕ) / (n : ℕ)) * R ^ (n : ℕ)
      ≤ (‖z‖ ^ (n : ℕ) / 1) * R ^ (n : ℕ) := by gcongr
    _ = (‖z‖ * R) ^ (n : ℕ) := by rw [div_one, mul_pow]

/-- Analyticity on a radius `R > 1` yields a geometric decay bound `‖t n‖ ≤ C * R ^ (-n)`. -/
lemma norm_le_of_hasAnalyticRadius {t : ParamSeq} {R : ℝ} (ht : HasAnalyticRadius t R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ+, ‖t n‖ ≤ C * R ^ (-(n : ℤ)) := by
  have hR0 : 0 ≤ R := by linarith [ht.1]
  refine ⟨∑' n : ℕ+, ‖t n‖ * R ^ (n : ℕ),
    tsum_nonneg fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR0 _), fun n ↦ ?_⟩
  have hle : ‖t n‖ * R ^ (n : ℕ) ≤ ∑' m : ℕ+, ‖t m‖ * R ^ (m : ℕ) :=
    ht.2.le_tsum n fun m _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hR0 _)
  have hRn_pos : 0 < R ^ (n : ℕ) := pow_pos (by linarith [ht.1]) _
  rw [zpow_neg, zpow_natCast, le_mul_inv_iff₀ hRn_pos]
  exact hle

/-- Analyticity on radius `R > 1` implies `∑' n : ℕ+, (n : ℝ) * ‖t n‖ * r ^ n` is summable for
any `0 ≤ r < R`. -/
lemma summable_nat_mul_norm_pow_of_hasAnalyticRadius {t : ParamSeq} {R r : ℝ}
    (ht : HasAnalyticRadius t R) (hr0 : 0 ≤ r) (hrR : r < R) :
    Summable (fun n : ℕ+ ↦ (n : ℝ) * ‖t n‖ * r ^ (n : ℕ)) := by
  obtain ⟨C, _, hbd⟩ := norm_le_of_hasAnalyticRadius ht
  have hR_pos : 0 < R := by linarith [ht.1]
  let q : ℝ := r / R
  have hq0 : 0 ≤ q := div_nonneg hr0 hR_pos.le
  have hq1 : q < 1 := (div_lt_one hR_pos).mpr hrR
  have hnorm_q : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0]
  have hgeom : Summable (fun n : ℕ ↦ (n : ℝ) ^ 1 * q ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hnorm_q
  have hsub : Summable (fun n : ℕ+ ↦ C * ((n : ℝ) * q ^ (n : ℕ))) :=
    ((hgeom.subtype _).mul_left C).congr fun n ↦ by simp only [Function.comp_apply, pow_one]; rfl
  refine hsub.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  have h1 := hbd n
  have hqn : R ^ (-(n : ℤ)) * r ^ (n : ℕ) = q ^ (n : ℕ) := by
    rw [zpow_neg, zpow_natCast, inv_mul_eq_div, div_pow]
  calc (n : ℝ) * ‖t n‖ * r ^ (n : ℕ)
      ≤ (n : ℝ) * (C * R ^ (-(n : ℤ))) * r ^ (n : ℕ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) (pow_nonneg hr0 _)
    _ = C * ((n : ℝ) * (R ^ (-(n : ℤ)) * r ^ (n : ℕ))) := by ring
    _ = C * ((n : ℝ) * q ^ (n : ℕ)) := by rw [hqn]

lemma summable_mul_norm_of_hasAnalyticRadius {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) :
    Summable (fun n : ℕ+ ↦ (n : ℝ) * ‖t n‖ * ‖t' n‖) := by
  obtain ⟨C₁, _, hbd₁⟩ := norm_le_of_hasAnalyticRadius ht
  obtain ⟨C₂, _, hbd₂⟩ := norm_le_of_hasAnalyticRadius ht'
  let r : ℝ := (R₁ * R₂)⁻¹
  have h1R : 1 < R₁ * R₂ := by nlinarith [ht.1, ht'.1]
  have hr_pos : 0 < r := inv_pos.mpr (by linarith)
  have hr_lt : r < 1 := inv_lt_one_of_one_lt₀ h1R
  have hnorm_r : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr_pos.le]
  have hgeom : Summable (fun n : ℕ ↦ (n : ℝ) ^ 1 * r ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hnorm_r
  have hsub : Summable (fun n : ℕ+ ↦ (C₁ * C₂) * ((n : ℝ) * r ^ (n : ℕ))) :=
    ((hgeom.subtype _).mul_left (C₁ * C₂)).congr fun n ↦ by
      simp only [Function.comp_apply, pow_one]; rfl
  refine hsub.of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ ?_
  have h1 := hbd₁ n
  have h2 := hbd₂ n
  have hrn : R₁ ^ (-(n : ℤ)) * R₂ ^ (-(n : ℤ)) = r ^ (n : ℕ) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← mul_inv, ← mul_pow, inv_pow]
  have hR₁_pos : 0 < R₁ := by linarith [ht.1]
  have hnonneg1 : 0 ≤ (n : ℝ) * (C₁ * R₁ ^ (-(n : ℤ))) := by
    have : 0 ≤ R₁ ^ (-(n : ℤ)) := zpow_nonneg hR₁_pos.le _
    positivity
  calc (n : ℝ) * ‖t n‖ * ‖t' n‖
      ≤ ((n : ℝ) * (C₁ * R₁ ^ (-(n : ℤ)))) * (C₂ * R₂ ^ (-(n : ℤ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2 (norm_nonneg _) hnonneg1
    _ = (C₁ * C₂) * ((n : ℝ) * (R₁ ^ (-(n : ℤ)) * R₂ ^ (-(n : ℤ)))) := by ring
    _ = (C₁ * C₂) * ((n : ℝ) * r ^ (n : ℕ)) := by rw [hrn]

lemma summable_mul_of_hasAnalyticRadius {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂) :
    Summable (fun n : ℕ+ ↦ (n : ℂ) * t n * t' n) := by
  refine .of_norm ?_
  simpa only [norm_mul, Complex.norm_natCast, mul_assoc] using
    summable_mul_norm_of_hasAnalyticRadius ht ht'

/-! ### Partition function $Z_{t,t'}$, $\gamma(z, t)$, and $J(z; t, t')$ -/

/-- Partition function $Z_{t,t'} := \exp(\sum_{n \ge 1} n t_n t'_n)$. -/
noncomputable def zPartFn (t t' : ParamSeq) : ℂ :=
  Complex.exp (∑' n : ℕ+, (n : ℂ) * t n * t' n)

lemma zPartFn_def (t t' : ParamSeq) :
    zPartFn t t' = Complex.exp (∑' n : ℕ+, (n : ℂ) * t n * t' n) := by rfl

lemma zPartFn_ne_zero (t t' : ParamSeq) : zPartFn t t' ≠ 0 :=
  Complex.exp_ne_zero _

/-- Equation `(2)`: $Z_{-t, -t'} = Z_{t, t'}$. -/
@[simp, grind =]
lemma zPartFn_neg_neg (t t' : ParamSeq) : zPartFn (-t) (-t') = zPartFn t t' := by
  simp [zPartFn_def]

/-- Equation `(2)`: $Z_{t', t} = Z_{t, t'}$. -/
lemma zPartFn_comm (t t' : ParamSeq) : zPartFn t' t = zPartFn t t' := by
  simp only [zPartFn_def]
  congr 1
  exact tsum_congr fun n ↦ by ring

@[simp, grind =]
lemma zPartFn_zero_left (t' : ParamSeq) : zPartFn 0 t' = 1 := by
  simp [zPartFn_def]

@[simp, grind =]
lemma zPartFn_zero_right (t : ParamSeq) : zPartFn t 0 = 1 := by
  simp [zPartFn_def]

lemma zPartFn_add_left {t₁ t₂ t' : ParamSeq}
    (h₁ : Summable (fun n : ℕ+ ↦ (n : ℂ) * t₁ n * t' n))
    (h₂ : Summable (fun n : ℕ+ ↦ (n : ℂ) * t₂ n * t' n)) :
    zPartFn (t₁ + t₂) t' = zPartFn t₁ t' * zPartFn t₂ t' := by
  simp only [zPartFn_def, Pi.add_apply, ← Complex.exp_add]
  congr 1
  have hcongr : (fun n : ℕ+ ↦ (n : ℂ) * (t₁ n + t₂ n) * t' n) =
      fun n : ℕ+ ↦ (n : ℂ) * t₁ n * t' n + (n : ℂ) * t₂ n * t' n := by
    ext n; ring
  rw [hcongr, h₁.tsum_add h₂]

lemma zPartFn_add_right {t t'₁ t'₂ : ParamSeq}
    (h₁ : Summable (fun n : ℕ+ ↦ (n : ℂ) * t n * t'₁ n))
    (h₂ : Summable (fun n : ℕ+ ↦ (n : ℂ) * t n * t'₂ n)) :
    zPartFn t (t'₁ + t'₂) = zPartFn t t'₁ * zPartFn t t'₂ := by
  rw [zPartFn_comm, zPartFn_add_left
    (h₁.congr fun n ↦ by ring) (h₂.congr fun n ↦ by ring),
    zPartFn_comm t'₁ t, zPartFn_comm t'₂ t]

/-- Exponential generating function $\gamma(z, t) := \exp(\sum_{n \ge 1} t_n z^n)$. -/
noncomputable def gammaFn (z : ℂ) (t : ParamSeq) : ℂ :=
  Complex.exp (∑' n : ℕ+, t n * z ^ (n : ℕ))

lemma gammaFn_def (z : ℂ) (t : ParamSeq) :
    gammaFn z t = Complex.exp (∑' n : ℕ+, t n * z ^ (n : ℕ)) := by rfl

lemma gammaFn_ne_zero (z : ℂ) (t : ParamSeq) : gammaFn z t ≠ 0 :=
  Complex.exp_ne_zero _

@[simp, grind =]
lemma gammaFn_zero (z : ℂ) : gammaFn z 0 = 1 := by
  simp [gammaFn_def]

lemma gammaFn_neg (z : ℂ) (t : ParamSeq) : gammaFn z (-t) = (gammaFn z t)⁻¹ := by
  simp only [gammaFn_def, Pi.neg_apply, neg_mul, tsum_neg, Complex.exp_neg]

lemma gammaFn_add (z : ℂ) {t s : ParamSeq}
    (ht : Summable (fun n : ℕ+ ↦ t n * z ^ (n : ℕ)))
    (hs : Summable (fun n : ℕ+ ↦ s n * z ^ (n : ℕ))) :
    gammaFn z (t + s) = gammaFn z t * gammaFn z s := by
  simp only [gammaFn_def, Pi.add_apply, add_mul, ← Complex.exp_add]
  rw [ht.tsum_add hs]

lemma zPartFn_shiftUnit_left (z : ℂ) (t : ParamSeq) :
    zPartFn (shiftUnit z) t = gammaFn z t := by
  simp only [zPartFn_def, gammaFn_def, shiftUnit_apply]
  congr 1
  refine tsum_congr fun n ↦ ?_
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
  field_simp [hn]

lemma zPartFn_shiftUnit_right (t : ParamSeq) (z : ℂ) :
    zPartFn t (shiftUnit z) = gammaFn z t := by
  rw [zPartFn_comm, zPartFn_shiftUnit_left]

/-- Laurent generating symbol $J(z; t, t') := \gamma(z, t) / \gamma(z^{-1}, t')$. -/
noncomputable def jFn (z : ℂ) (t t' : ParamSeq) : ℂ :=
  gammaFn z t / gammaFn z⁻¹ t'

lemma jFn_def (z : ℂ) (t t' : ParamSeq) :
    jFn z t t' = gammaFn z t / gammaFn z⁻¹ t' := by rfl

lemma jFn_eq_mul_neg (z : ℂ) (t t' : ParamSeq) :
    jFn z t t' = gammaFn z t * gammaFn z⁻¹ (-t') := by
  rw [jFn_def, gammaFn_neg, div_eq_mul_inv]

/-- Equation `(eq:J1)`: $J(z; t', t) = J(z^{-1}; -t, -t')$. -/
lemma jFn_swap (z : ℂ) (t t' : ParamSeq) :
    jFn z t' t = jFn z⁻¹ (-t) (-t') := by
  simp only [jFn_def, gammaFn_neg, inv_inv]
  field_simp [gammaFn_ne_zero]

/-- Equation `(eq:J2)`: $J(z; -t, -t') = J(z; t, t')^{-1}$. -/
lemma jFn_neg_neg (z : ℂ) (t t' : ParamSeq) :
    jFn z (-t) (-t') = (jFn z t t')⁻¹ := by
  simp only [jFn_def, gammaFn_neg]
  field_simp [gammaFn_ne_zero]

/-! ### Power-series coefficients $\gamma_m(t)$ and Laurent coefficients $J_k(t, t')$ -/

/-- Recursive power-series coefficients $\gamma_m(t)$ of $\exp(\sum_{n \ge 1} t_n z^n)$:
$\gamma_0(t) = 1$ and $m \gamma_m(t) = \sum_{j=1}^m j t_j \gamma_{m-j}(t)$ for $m \ge 1$. -/
noncomputable def gammaCoeff : ℕ → ParamSeq → ℂ
  | 0, _ => 1
  | m + 1, t =>
      ((m + 1 : ℂ))⁻¹ * ∑ j ∈ Finset.range (m + 1),
        ((j + 1 : ℂ)) * t ⟨j + 1, Nat.succ_pos j⟩ * gammaCoeff (m - j) t

@[simp, grind =]
lemma gammaCoeff_zero (t : ParamSeq) : gammaCoeff 0 t = 1 := by
  simp [gammaCoeff]

lemma gammaCoeff_succ (m : ℕ) (t : ParamSeq) :
    gammaCoeff (m + 1) t =
      ((m + 1 : ℂ))⁻¹ * ∑ j ∈ Finset.range (m + 1),
        ((j + 1 : ℂ)) * t ⟨j + 1, Nat.succ_pos j⟩ * gammaCoeff (m - j) t := by
  simp [gammaCoeff]

@[simp, grind =]
lemma gammaCoeff_zero_param (m : ℕ) :
    gammaCoeff m 0 = if m = 0 then 1 else 0 := by
  cases m with
  | zero => simp
  | succ m =>
    have h0 : (0 : ParamSeq) = fun _ ↦ 0 := rfl
    simp [gammaCoeff_succ, h0]

/-- Geometric decay estimate `‖gammaCoeff m t‖ ≤ C * ρ ^ (-m)` for any `1 < ρ < R`. -/
lemma norm_gammaCoeff_le {t : ParamSeq} {R ρ : ℝ}
    (ht : HasAnalyticRadius t R) (hρ1 : 1 < ρ) (hρR : ρ < R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m : ℕ, ‖gammaCoeff m t‖ ≤ C * ρ ^ (-(m : ℤ)) := by
  have hρ0 : 0 < ρ := by linarith
  have hsum : Summable (fun n : ℕ+ ↦ (n : ℝ) * ‖t n‖ * ρ ^ (n : ℕ)) :=
    summable_nat_mul_norm_pow_of_hasAnalyticRadius ht hρ0.le hρR
  set M₀ : ℝ := ∑' n : ℕ+, (n : ℝ) * ‖t n‖ * ρ ^ (n : ℕ)
  set N : ℕ := ⌊max M₀ 0⌋₊
  set C : ℝ := 1 + ∑ m ∈ Finset.Iic N, ‖gammaCoeff m t‖ * ρ ^ m
  have hC1 : 1 ≤ C := by
    have : 0 ≤ ∑ m ∈ Finset.Iic N, ‖gammaCoeff m t‖ * ρ ^ m :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hρ0.le _)
    linarith
  refine ⟨C, hC1, fun m ↦ ?_⟩
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m ≤ N
    · have hle : ‖gammaCoeff m t‖ * ρ ^ m ≤ C := by
        have hmem : m ∈ Finset.Iic N := Finset.mem_Iic.mpr hm
        have hsub := Finset.single_le_sum
          (fun k _ ↦ mul_nonneg (norm_nonneg (gammaCoeff k t)) (pow_nonneg hρ0.le k)) hmem
        linarith
      rw [zpow_neg, zpow_natCast, le_mul_inv_iff₀ (pow_pos hρ0 m)]
      exact hle
    · push Not at hm
      have hm_pos : 0 < m := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      have hM_lt : M₀ < (k + 1 : ℝ) := by
        have hN : max M₀ 0 < ((k + 1 : ℕ) : ℝ) :=
          (Nat.floor_lt (le_max_right M₀ 0)).mp hm
        exact lt_of_le_of_lt (le_max_left _ _) (by exact_mod_cast hN)
      have hnorm_k1 : ‖((k + 1 : ℂ))‖ = (k + 1 : ℝ) := by
        have hcast : ((k + 1 : ℂ)) = (((k + 1 : ℕ) : ℂ)) := by push_cast; rfl
        rw [hcast, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
      rw [gammaCoeff_succ, norm_mul, norm_inv, hnorm_k1]
      have hsum_bd :
          ‖∑ j ∈ Finset.range (k + 1),
              ((j + 1 : ℂ)) * t ⟨j + 1, Nat.succ_pos j⟩ * gammaCoeff (k - j) t‖ ≤
            C * ρ ^ (-((k + 1 : ℕ) : ℤ)) * M₀ := by
        calc ‖∑ j ∈ Finset.range (k + 1),
                ((j + 1 : ℂ)) * t ⟨j + 1, Nat.succ_pos j⟩ * gammaCoeff (k - j) t‖
            ≤ ∑ j ∈ Finset.range (k + 1),
                ‖((j + 1 : ℂ)) * t ⟨j + 1, Nat.succ_pos j⟩ * gammaCoeff (k - j) t‖ :=
              norm_sum_le _ _
          _ ≤ ∑ j ∈ Finset.range (k + 1),
                ((j + 1 : ℝ) * ‖t ⟨j + 1, Nat.succ_pos j⟩‖ * ρ ^ (j + 1)) *
                  (C * ρ ^ (-((k + 1 : ℕ) : ℤ))) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hkj : k - j < k + 1 := by omega
              have hih := ih (k - j) hkj
              have hnorm_j1 : ‖((j + 1 : ℂ))‖ = (j + 1 : ℝ) := by
                have hcast : ((j + 1 : ℂ)) = (((j + 1 : ℕ) : ℂ)) := by push_cast; rfl
                rw [hcast, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
              rw [norm_mul, norm_mul, hnorm_j1]
              have hpow : ρ ^ (j + 1) * ρ ^ (-((k + 1 : ℕ) : ℤ)) = ρ ^ (-((k - j : ℕ) : ℤ)) := by
                have hsub : ((j + 1 : ℕ) : ℤ) + (-((k + 1 : ℕ) : ℤ)) = -((k - j : ℕ) : ℤ) := by
                  omega
                rw [← zpow_natCast, ← zpow_add₀ hρ0.ne', hsub]
              calc ((j + 1 : ℝ) * ‖t ⟨j + 1, Nat.succ_pos j⟩‖) * ‖gammaCoeff (k - j) t‖
                  ≤ ((j + 1 : ℝ) * ‖t ⟨j + 1, Nat.succ_pos j⟩‖) *
                      (C * ρ ^ (-((k - j : ℕ) : ℤ))) :=
                    mul_le_mul_of_nonneg_left hih (by positivity)
                _ = ((j + 1 : ℝ) * ‖t ⟨j + 1, Nat.succ_pos j⟩‖ * ρ ^ (j + 1)) *
                      (C * ρ ^ (-((k + 1 : ℕ) : ℤ))) := by
                    rw [← hpow]; ring
          _ = (∑ j ∈ Finset.range (k + 1),
                (j + 1 : ℝ) * ‖t ⟨j + 1, Nat.succ_pos j⟩‖ * ρ ^ (j + 1)) *
                (C * ρ ^ (-((k + 1 : ℕ) : ℤ))) := by
              rw [← Finset.sum_mul]
          _ ≤ M₀ * (C * ρ ^ (-((k + 1 : ℕ) : ℤ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              let emb : ℕ ↪ ℕ+ := ⟨fun j ↦ (⟨j + 1, Nat.succ_pos j⟩ : ℕ+), fun a b h ↦ by
                simpa using congrArg Subtype.val h⟩
              have hfin : (∑ j ∈ Finset.range (k + 1),
                  (j + 1 : ℝ) * ‖t ⟨j + 1, Nat.succ_pos j⟩‖ * ρ ^ (j + 1)) =
                  ∑ n ∈ (Finset.range (k + 1)).map emb, (n : ℝ) * ‖t n‖ * ρ ^ (n : ℕ) := by
                rw [Finset.sum_map]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hemb : emb j = ⟨j + 1, Nat.succ_pos j⟩ := rfl
                rw [hemb]; simp
              rw [hfin]
              exact hsum.sum_le_tsum _ fun n _ ↦ by positivity
          _ = C * ρ ^ (-((k + 1 : ℕ) : ℤ)) * M₀ := by ring
      calc ((k + 1 : ℝ))⁻¹ *
              ‖∑ j ∈ Finset.range (k + 1),
                ((j + 1 : ℂ)) * t ⟨j + 1, Nat.succ_pos j⟩ * gammaCoeff (k - j) t‖
          ≤ ((k + 1 : ℝ))⁻¹ * (C * ρ ^ (-((k + 1 : ℕ) : ℤ)) * M₀) :=
            mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr (by positivity))
        _ ≤ ((k + 1 : ℝ))⁻¹ * (C * ρ ^ (-((k + 1 : ℕ) : ℤ)) * (k + 1 : ℝ)) := by
            gcongr
        _ = C * ρ ^ (-((k + 1 : ℕ) : ℤ)) := by
            have hk_ne : (k + 1 : ℝ) ≠ 0 := by positivity
            field_simp [hk_ne]

/-- Power-series identity $\sum_{m \ge 0} \gamma_m(t) z^m = \gamma(z, t)$ for `‖z‖ < R`. -/
lemma hasSum_gammaCoeff {t : ParamSeq} {R : ℝ} (ht : HasAnalyticRadius t R)
    {z : ℂ} (hz : ‖z‖ < R) :
    HasSum (fun m : ℕ ↦ gammaCoeff m t * z ^ m) (gammaFn z t) := by
  obtain ⟨ρ, hρ1, hρR⟩ : ∃ ρ, max 1 ‖z‖ < ρ ∧ ρ < R :=
    exists_between (max_lt ht.1 hz)
  have h1ρ : 1 < ρ := lt_of_le_of_lt (le_max_left _ _) hρ1
  have hzρ : ‖z‖ < ρ := lt_of_le_of_lt (le_max_right _ _) hρ1
  obtain ⟨C, hC1, hC⟩ := norm_gammaCoeff_le ht h1ρ hρR
  have hC0 : 0 ≤ C := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hsum_series : ∀ w : ℂ, ‖w‖ < ρ → Summable (fun m : ℕ ↦ gammaCoeff m t * w ^ m) := by
    intro w hw
    have hq_w : ‖‖w‖ / ρ‖ < 1 := by
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg w) hρ0.le)]
      exact (div_lt_one hρ0).mpr hw
    refine .of_norm_bounded ((summable_geometric_of_norm_lt_one hq_w).mul_left C) fun m ↦ ?_
    rw [norm_mul, norm_pow]
    calc ‖gammaCoeff m t‖ * ‖w‖ ^ m
        ≤ (C * ρ ^ (-(m : ℤ))) * ‖w‖ ^ m :=
          mul_le_mul_of_nonneg_right (hC m) (pow_nonneg (norm_nonneg w) m)
      _ = C * (‖w‖ / ρ) ^ m := by
          rw [zpow_neg, zpow_natCast, div_pow]; ring
  let f : ℂ → ℂ := fun w ↦ ∑' m : ℕ, gammaCoeff m t * w ^ m
  let g : ℂ → ℂ := fun w ↦ ∑' n : ℕ+, t n * w ^ (n : ℕ)
  have hg_deriv : ∀ w ∈ Metric.ball (0 : ℂ) ρ,
      HasDerivAt g (∑' n : ℕ+, (n : ℂ) * t n * w ^ ((n : ℕ) - 1)) w := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    obtain ⟨r, hwr, hrρ⟩ := exists_between hw
    have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg w) hwr
    have hrad : HasAnalyticRadius t ρ := hasAnalyticRadius_mono ht h1ρ hρR.le
    have hmaj := summable_nat_mul_norm_pow_of_hasAnalyticRadius hrad hr0.le hrρ
    have hmaj' : Summable (fun n : ℕ+ ↦ (n : ℝ) * ‖t n‖ * r ^ ((n : ℕ) - 1)) := by
      refine (hmaj.mul_right r⁻¹).congr fun n ↦ ?_
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero n.ne_zero
      simp only [hk, pow_succ]
      have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr0.ne'
      calc ((k + 1 : ℕ) : ℝ) * ‖t n‖ * (r ^ k * r) * r⁻¹
          = ((k + 1 : ℕ) : ℝ) * ‖t n‖ * r ^ k * (r * r⁻¹) := by ring
        _ = ((k + 1 : ℕ) : ℝ) * ‖t n‖ * r ^ k := by rw [hrr, mul_one]
    refine hasDerivAt_tsum_of_isPreconnected (𝕜 := ℂ)
      (g := fun n : ℕ+ ↦ fun u : ℂ ↦ t n * u ^ (n : ℕ))
      (g' := fun n : ℕ+ ↦ fun u : ℂ ↦ (n : ℂ) * t n * u ^ ((n : ℕ) - 1))
      (u := fun n : ℕ+ ↦ (n : ℝ) * ‖t n‖ * r ^ ((n : ℕ) - 1))
      hmaj' Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
      ?_ ?_ (Metric.mem_ball_self hr0) ?_ (Metric.mem_ball.mpr (by simpa using hwr))
    · intro n u _
      convert (hasDerivAt_pow (n : ℕ) u).const_mul (t n) using 1; ring
    · intro n u hu
      rw [Metric.mem_ball, dist_zero_right] at hu
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) hu.le _) (by positivity)
    · have hzero : (fun n : ℕ+ ↦ t n * (0 : ℂ) ^ (n : ℕ)) = fun _ ↦ 0 := by
        ext n; simp [zero_pow n.ne_zero]
      rw [hzero]; exact summable_zero
  have hf_deriv : ∀ w ∈ Metric.ball (0 : ℂ) ρ,
      HasDerivAt f (∑' m : ℕ, (m : ℂ) * gammaCoeff m t * w ^ (m - 1)) w := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    obtain ⟨r, hwr, hrρ⟩ := exists_between hw
    have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg w) hwr
    have hq_r : ‖r / ρ‖ < 1 := by
      rw [Real.norm_of_nonneg (div_nonneg hr0.le hρ0.le)]
      exact (div_lt_one hρ0).mpr hrρ
    have hgeom_succ : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) * (C * (r / ρ) ^ m)) := by
      have hg1 := summable_pow_mul_geometric_of_norm_lt_one 1 hq_r
      have hg0 := summable_geometric_of_norm_lt_one hq_r
      refine ((hg1.add hg0).mul_left C).congr fun m ↦ ?_
      simp; ring
    have hgeom_deriv : Summable (fun m : ℕ ↦ (m : ℝ) * (C * (r / ρ) ^ (m - 1))) :=
      (summable_nat_add_iff 1).mp (by simpa using hgeom_succ)
    refine hasDerivAt_tsum_of_isPreconnected (𝕜 := ℂ)
      (g := fun m : ℕ ↦ fun u : ℂ ↦ gammaCoeff m t * u ^ m)
      (g' := fun m : ℕ ↦ fun u : ℂ ↦ (m : ℂ) * gammaCoeff m t * u ^ (m - 1))
      (u := fun m : ℕ ↦ (m : ℝ) * (C * (r / ρ) ^ (m - 1)))
      hgeom_deriv Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
      ?_ ?_ (Metric.mem_ball_self hr0) ?_ (Metric.mem_ball.mpr (by simpa using hwr))
    · intro m u _
      convert (hasDerivAt_pow m u).const_mul (gammaCoeff m t) using 1; ring
    · intro m u hu
      rw [Metric.mem_ball, dist_zero_right] at hu
      cases m with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel, norm_mul, Complex.norm_natCast, norm_pow]
        have hbd := hC (m + 1)
        have hρ_le : ρ ^ (-((m + 1 : ℕ) : ℤ)) ≤ ρ ^ (-(m : ℤ)) :=
          zpow_le_zpow_right₀ h1ρ.le (by omega)
        calc ((m + 1 : ℕ) : ℝ) * ‖gammaCoeff (m + 1) t‖ * ‖u‖ ^ m
            ≤ ((m + 1 : ℕ) : ℝ) * (C * ρ ^ (-((m + 1 : ℕ) : ℤ))) * r ^ m := by
              gcongr
          _ ≤ ((m + 1 : ℕ) : ℝ) * (C * ρ ^ (-(m : ℤ))) * r ^ m := by
              gcongr
          _ = ((m + 1 : ℕ) : ℝ) * (C * (r / ρ) ^ m) := by
              rw [zpow_neg, zpow_natCast, div_pow]; ring
    · exact summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by
        simp only [Finset.mem_singleton] at hm
        simp [zero_pow hm]
  have hode : ∀ w ∈ Metric.ball (0 : ℂ) ρ,
      (∑' m : ℕ, (m : ℂ) * gammaCoeff m t * w ^ (m - 1)) =
        (∑' n : ℕ+, (n : ℂ) * t n * w ^ ((n : ℕ) - 1)) * f w := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hrad : HasAnalyticRadius t ρ := hasAnalyticRadius_mono ht h1ρ hρR.le
    have hq_w : ‖‖w‖ / ρ‖ < 1 := by
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg w) hρ0.le)]
      exact (div_lt_one hρ0).mpr hw
    have hnorm1 : Summable (fun j : ℕ ↦ ‖((j + 1 : ℂ)) * t ⟨j + 1, Nat.succ_pos j⟩ * w ^ j‖) := by
      obtain ⟨C', _, hC'⟩ := norm_le_of_hasAnalyticRadius hrad
      have hgeom_succ : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * (C' * (‖w‖ / ρ) ^ j)) := by
        have hg1 := summable_pow_mul_geometric_of_norm_lt_one 1 hq_w
        have hg0 := summable_geometric_of_norm_lt_one hq_w
        refine ((hg1.add hg0).mul_left C').congr fun j ↦ ?_
        simp; ring
      refine hgeom_succ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun j ↦ ?_
      have hnorm_j1 : ‖((j + 1 : ℂ))‖ = (j + 1 : ℝ) := by
        have hcast : ((j + 1 : ℂ)) = (((j + 1 : ℕ) : ℂ)) := by push_cast; rfl
        rw [hcast, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
      rw [norm_mul, norm_mul, hnorm_j1, norm_pow]
      have hbd : ‖t ⟨j + 1, Nat.succ_pos j⟩‖ ≤ C' * ρ ^ (-((j + 1 : ℕ) : ℤ)) := by
        simpa using hC' ⟨j + 1, Nat.succ_pos j⟩
      have hρ_le : ρ ^ (-((j + 1 : ℕ) : ℤ)) ≤ ρ ^ (-(j : ℤ)) :=
        zpow_le_zpow_right₀ h1ρ.le (by omega)
      calc (j + 1 : ℝ) * ‖t ⟨j + 1, Nat.succ_pos j⟩‖ * ‖w‖ ^ j
          ≤ (j + 1 : ℝ) * (C' * ρ ^ (-((j + 1 : ℕ) : ℤ))) * ‖w‖ ^ j := by gcongr
        _ ≤ (j + 1 : ℝ) * (C' * ρ ^ (-(j : ℤ))) * ‖w‖ ^ j := by gcongr
        _ = ((j + 1 : ℕ) : ℝ) * (C' * (‖w‖ / ρ) ^ j) := by
            rw [zpow_neg, zpow_natCast, div_pow]; simp; ring
    have hnorm2 : Summable (fun r : ℕ ↦ ‖gammaCoeff r t * w ^ r‖) := by
      refine ((summable_geometric_of_norm_lt_one hq_w).mul_left C).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun r ↦ ?_
      rw [norm_mul, norm_pow]
      calc ‖gammaCoeff r t‖ * ‖w‖ ^ r
          ≤ (C * ρ ^ (-(r : ℤ))) * ‖w‖ ^ r :=
            mul_le_mul_of_nonneg_right (hC r) (pow_nonneg (norm_nonneg w) r)
        _ = C * (‖w‖ / ρ) ^ r := by rw [zpow_neg, zpow_natCast, div_pow]; ring
    have h_shift : (∑' m : ℕ, (m : ℂ) * gammaCoeff m t * w ^ (m - 1)) =
        ∑' m : ℕ, ((m + 1 : ℂ)) * gammaCoeff (m + 1) t * w ^ m := by
      have hsumm : Summable (fun m : ℕ ↦ (m : ℂ) * gammaCoeff m t * w ^ (m - 1)) := by
        refine .of_norm ?_
        have hg := ((summable_pow_mul_geometric_of_norm_lt_one 1 hq_w).add
          (summable_geometric_of_norm_lt_one hq_w)).mul_left C
        have hg_shift : Summable (fun m : ℕ ↦
            if m = 0 then (0 : ℝ) else
              C * (((m - 1 : ℕ) : ℝ) ^ 1 * (‖w‖ / ρ) ^ (m - 1) + (‖w‖ / ρ) ^ (m - 1))) :=
          (summable_nat_add_iff 1).mp (by simpa using hg)
        refine hg_shift.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
        cases m with
        | zero => simp
        | succ m =>
          simp only [Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false,
            ↓reduceIte, norm_mul, Complex.norm_natCast, norm_pow]
          have hbd := hC (m + 1)
          have hρ_le : ρ ^ (-((m + 1 : ℕ) : ℤ)) ≤ ρ ^ (-(m : ℤ)) :=
            zpow_le_zpow_right₀ h1ρ.le (by omega)
          calc ((m + 1 : ℕ) : ℝ) * ‖gammaCoeff (m + 1) t‖ * ‖w‖ ^ m
              ≤ ((m + 1 : ℕ) : ℝ) * (C * ρ ^ (-((m + 1 : ℕ) : ℤ))) * ‖w‖ ^ m := by gcongr
            _ ≤ ((m + 1 : ℕ) : ℝ) * (C * ρ ^ (-(m : ℤ))) * ‖w‖ ^ m := by gcongr
            _ = C * ((m : ℝ) ^ 1 * (‖w‖ / ρ) ^ m + (‖w‖ / ρ) ^ m) := by
                rw [zpow_neg, zpow_natCast, div_pow]; simp; ring
      rw [hsumm.tsum_eq_zero_add]
      simp
    have h_pnat : (∑' n : ℕ+, (n : ℂ) * t n * w ^ ((n : ℕ) - 1)) =
        ∑' j : ℕ, ((j + 1 : ℂ)) * t ⟨j + 1, Nat.succ_pos j⟩ * w ^ j := by
      let e : ℕ ≃ ℕ+ := ⟨fun j ↦ (⟨j + 1, Nat.succ_pos j⟩ : ℕ+), fun n ↦ n - 1,
        fun j ↦ by simp, fun n ↦ Subtype.ext (Nat.sub_add_cancel n.pos)⟩
      rw [← e.tsum_eq]
      congr 1 with j
      have he : e j = ⟨j + 1, Nat.succ_pos j⟩ := rfl
      rw [he]; simp
    rw [h_shift, h_pnat]
    have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hnorm1 hnorm2
    rw [hcauchy]
    congr 1 with m
    rw [gammaCoeff_succ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (((a + 1 : ℂ)) * t ⟨a + 1, Nat.succ_pos a⟩ * w ^ a) *
        (gammaCoeff b t * w ^ b))]
    have hm_ne : ((m + 1 : ℂ)) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : w ^ j * w ^ (m - j) = w ^ m := by rw [← pow_add, Nat.add_sub_of_le hj_le]
    calc ((j + 1 : ℂ)) * t ⟨j + 1, Nat.succ_pos j⟩ * gammaCoeff (m - j) t * w ^ m
        = ((j + 1 : ℂ)) * t ⟨j + 1, Nat.succ_pos j⟩ * gammaCoeff (m - j) t *
            (w ^ j * w ^ (m - j)) := by rw [hpow]
      _ = ((j + 1 : ℂ)) * t ⟨j + 1, Nat.succ_pos j⟩ * w ^ j *
            (gammaCoeff (m - j) t * w ^ (m - j)) := by ring
  let h : ℂ → ℂ := fun w ↦ f w * Complex.exp (-g w)
  have hh_deriv : ∀ w ∈ Metric.ball (0 : ℂ) ρ, HasDerivAt h 0 w := by
    intro w hw
    have hdf := hf_deriv w hw
    have hdg := (hg_deriv w hw).neg
    have hdexp := Complex.hasDerivAt_exp (-g w)
    have hdcomp := hdexp.comp w hdg
    refine (hdf.mul hdcomp).congr_deriv ?_
    dsimp only [Pi.mul_apply, Function.comp_apply, Pi.neg_apply]
    rw [hode w hw]
    ring
  have hh_const : h z = h 0 := by
    refine Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (convex_ball (0 : ℂ) ρ) ?_ ?_
      (Metric.mem_ball.mpr (by simpa using hzρ)) (Metric.mem_ball_self hρ0)
    · intro w hw
      exact (hh_deriv w hw).differentiableAt.differentiableWithinAt
    · intro w hw
      have hfd := (hh_deriv w hw).hasFDerivAt.hasFDerivWithinAt (s := Metric.ball (0 : ℂ) ρ)
      rw [hfd.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hw)]
      simp
  have hh0 : h 0 = 1 := by
    have hf0 : f 0 = 1 := by
      dsimp only [f]
      rw [tsum_eq_single 0]
      · simp
      · intro m hm; simp [zero_pow hm]
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      have hzero : (fun n : ℕ+ ↦ t n * (0 : ℂ) ^ (n : ℕ)) = fun _ ↦ 0 := by
        ext n; simp [zero_pow n.ne_zero]
      rw [hzero, tsum_zero]
    simp [h, hf0, hg0]
  have hfz : f z * Complex.exp (-g z) = 1 := hh_const.trans hh0
  have hfz_eq : f z = gammaFn z t := by
    calc f z = (f z * Complex.exp (-g z)) * Complex.exp (g z) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = 1 * gammaFn z t := by rw [hfz, gammaFn_def]
      _ = gammaFn z t := one_mul _
  have hsum_z := hsum_series z hzρ
  convert hsum_z.hasSum
  exact hfz_eq.symm

/-- Laurent coefficients $J_k(t, t')$ of $J(z; t, t') = \gamma(z, t) \gamma(z^{-1}, -t')$. -/
noncomputable def jCoeff (k : ℤ) (t t' : ParamSeq) : ℂ :=
  ∑' s : ℕ, if 0 ≤ k + (s : ℤ) then gammaCoeff (k + (s : ℤ)).toNat t * gammaCoeff s (-t') else 0

lemma jCoeff_def (k : ℤ) (t t' : ParamSeq) :
    jCoeff k t t' =
      ∑' s : ℕ, if 0 ≤ k + (s : ℤ) then
        gammaCoeff (k + (s : ℤ)).toNat t * gammaCoeff s (-t') else 0 := by rfl

/-- Equation `(eq:J3)`: $J_{-k}(-t, -t') = J_k(t', t)$. -/
lemma jCoeff_neg_neg_neg (k : ℤ) (t t' : ParamSeq) :
    jCoeff (-k) (-t) (-t') = jCoeff k t' t := by
  simp only [jCoeff_def, neg_neg]
  let f : ℕ × ℕ → ℂ := fun p ↦
    if (p.1 : ℤ) - (p.2 : ℤ) = -k then gammaCoeff p.1 (-t) * gammaCoeff p.2 t' else 0
  let g1 : ℕ → ℂ := fun s ↦
    if 0 ≤ -k + (s : ℤ) then gammaCoeff (-k + (s : ℤ)).toNat (-t) * gammaCoeff s t' else 0
  let g2 : ℕ → ℂ := fun s ↦
    if 0 ≤ k + (s : ℤ) then gammaCoeff (k + (s : ℤ)).toNat t' * gammaCoeff s (-t) else 0
  have h1 : ∑' s : ℕ, g1 s = ∑' p : ℕ × ℕ, f p := by
    let i : ℕ → ℕ × ℕ := fun s ↦ ((-k + (s : ℤ)).toNat, s)
    have hi : Function.Injective i := fun a b h ↦ (Prod.mk.inj h).2
    have heq : g1 = f ∘ i := funext fun s ↦ by
      dsimp only [Function.comp_apply, i, f, g1]
      by_cases h2 : 0 ≤ -k + (s : ℤ)
      · have h1 : (((-k + (s : ℤ)).toNat : ℕ) : ℤ) - (s : ℤ) = -k := by omega
        rw [ite_eq_left h2, ite_eq_left h1]
      · have h1 : ¬ ((((-k + (s : ℤ)).toNat : ℕ) : ℤ) - (s : ℤ) = -k) := by omega
        rw [ite_eq_right h2, ite_eq_right h1]
    rw [heq]
    refine hi.tsum_eq ?_
    rintro ⟨a, b⟩ hne
    simp only [Function.mem_support, ne_eq, f] at hne
    split_ifs at hne with hdiff
    · refine ⟨b, ?_⟩
      have ha : (-k + (b : ℤ)).toNat = a := by omega
      simp [i, ha]
    · exact absurd rfl hne
  have h2 : ∑' s : ℕ, g2 s = ∑' p : ℕ × ℕ, f p := by
    let i : ℕ → ℕ × ℕ := fun s ↦ (s, (k + (s : ℤ)).toNat)
    have hi : Function.Injective i := fun a b h ↦ (Prod.mk.inj h).1
    have heq : g2 = f ∘ i := funext fun s ↦ by
      dsimp only [Function.comp_apply, i, f, g2]
      by_cases h2 : 0 ≤ k + (s : ℤ)
      · have h1 : (s : ℤ) - (((k + (s : ℤ)).toNat : ℕ) : ℤ) = -k := by omega
        rw [ite_eq_left h2, ite_eq_left h1, mul_comm]
      · have h1 : ¬ ((s : ℤ) - (((k + (s : ℤ)).toNat : ℕ) : ℤ) = -k) := by omega
        rw [ite_eq_right h2, ite_eq_right h1]
    rw [heq]
    refine hi.tsum_eq ?_
    rintro ⟨a, b⟩ hne
    simp only [Function.mem_support, ne_eq, f] at hne
    split_ifs at hne with hdiff
    · refine ⟨a, ?_⟩
      have hb : (k + (a : ℤ)).toNat = b := by omega
      simp [i, hb]
    · exact absurd rfl hne
  exact h1.trans h2.symm

/-- Two-sided geometric decay bound `‖jCoeff k t t'‖ ≤ C * r ^ (-|k|)` for `r = √ρ > 1`. -/
lemma norm_jCoeff_le {t t' : ParamSeq} {R₁ R₂ ρ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    (hρ1 : 1 < ρ) (hρR₁ : ρ < R₁) (hρR₂ : ρ < R₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℤ, ‖jCoeff k t t'‖ ≤ C * (Real.sqrt ρ) ^ (-|k|) := by
  obtain ⟨C₁, _, hbd₁⟩ := norm_gammaCoeff_le ht hρ1 hρR₁
  obtain ⟨C₂, _, hbd₂⟩ := norm_gammaCoeff_le (hasAnalyticRadius_neg ht') hρ1 hρR₂
  have hρ0 : 0 < ρ := by linarith
  set r : ℝ := Real.sqrt ρ
  have hr1 : 1 < r := (Real.lt_sqrt (by norm_num)).mpr (by simpa using hρ1)
  have hr0 : 0 < r := by linarith
  have hr_sq : r ^ 2 = ρ := Real.sq_sqrt hρ0.le
  have hrinv_lt : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
  have hgeom : Summable (fun s : ℕ ↦ (r⁻¹) ^ s) :=
    summable_geometric_of_lt_one (inv_nonneg.mpr hr0.le) hrinv_lt
  set S : ℝ := ∑' s : ℕ, (r⁻¹) ^ s
  refine ⟨C₁ * C₂ * S, by positivity, fun k ↦ ?_⟩
  rw [jCoeff_def]
  have hterm_le : ∀ s : ℕ,
      ‖if 0 ≤ k + (s : ℤ) then gammaCoeff (k + (s : ℤ)).toNat t * gammaCoeff s (-t') else 0‖ ≤
        (C₁ * C₂ * r ^ (-|k|)) * (r⁻¹) ^ s := by
    intro s
    split_ifs with hks
    · rw [norm_mul]
      have h1 := hbd₁ (k + (s : ℤ)).toNat
      have h2 := hbd₂ s
      have hnonneg1 : 0 ≤ C₁ * ρ ^ (-(((k + (s : ℤ)).toNat : ℕ) : ℤ)) := by positivity
      have hexp :
          ρ ^ (-(((k + (s : ℤ)).toNat : ℕ) : ℤ)) * ρ ^ (-(s : ℤ)) ≤
            r ^ (-|k|) * (r⁻¹) ^ s := by
        have hnat : (((k + (s : ℤ)).toNat : ℕ) : ℤ) = k + (s : ℤ) := Int.toNat_of_nonneg hks
        have hρ_pow : ∀ m : ℤ, ρ ^ m = r ^ ((2 : ℤ) * m) := fun m ↦ by
          rw [← hr_sq, ← zpow_natCast r 2, ← zpow_mul]; norm_cast
        rw [hnat, hρ_pow, hρ_pow, ← zpow_natCast, inv_zpow',
          ← zpow_add₀ hr0.ne', ← zpow_add₀ hr0.ne']
        refine zpow_le_zpow_right₀ hr1.le ?_
        rcases lt_or_ge k 0 with hk | hk
        · rw [abs_of_neg hk]; omega
        · rw [abs_of_nonneg hk]; omega
      calc ‖gammaCoeff (k + (s : ℤ)).toNat t‖ * ‖gammaCoeff s (-t')‖
          ≤ (C₁ * ρ ^ (-(((k + (s : ℤ)).toNat : ℕ) : ℤ))) * (C₂ * ρ ^ (-(s : ℤ))) :=
            mul_le_mul h1 h2 (norm_nonneg _) hnonneg1
        _ = (C₁ * C₂) * (ρ ^ (-(((k + (s : ℤ)).toNat : ℕ) : ℤ)) * ρ ^ (-(s : ℤ))) := by ring
        _ ≤ (C₁ * C₂) * (r ^ (-|k|) * (r⁻¹) ^ s) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = (C₁ * C₂ * r ^ (-|k|)) * (r⁻¹) ^ s := by ring
    · rw [norm_zero]
      positivity
  calc ‖∑' s : ℕ, if 0 ≤ k + (s : ℤ) then
          gammaCoeff (k + (s : ℤ)).toNat t * gammaCoeff s (-t') else 0‖
      ≤ ∑' s : ℕ, ‖if 0 ≤ k + (s : ℤ) then
          gammaCoeff (k + (s : ℤ)).toNat t * gammaCoeff s (-t') else 0‖ :=
        norm_tsum_le_tsum_norm ((hgeom.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le)
    _ ≤ ∑' s : ℕ, (C₁ * C₂ * r ^ (-|k|)) * (r⁻¹) ^ s :=
        ((hgeom.mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le).tsum_le_tsum
          hterm_le (hgeom.mul_left _)
    _ = (C₁ * C₂ * r ^ (-|k|)) * S := tsum_mul_left
    _ = (C₁ * C₂ * S) * r ^ (-|k|) := by ring

/-- Laurent series expansion $\sum_{k \in \mathbb{Z}} J_k(t, t') z^k = J(z; t, t')$ in the annulus
`R₂⁻¹ < ‖z‖ < R₁`. -/
lemma hasSum_jCoeff {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    {z : ℂ} (hz1 : ‖z‖ < R₁) (hz2 : R₂⁻¹ < ‖z‖) :
    HasSum (fun k : ℤ ↦ jCoeff k t t' * z ^ k) (jFn z t t') := by
  have hR₂_pos : 0 < R₂ := by linarith [ht'.1]
  have hz_pos : 0 < ‖z‖ := lt_trans (inv_pos.mpr hR₂_pos) hz2
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hz_inv : ‖z⁻¹‖ < R₂ := by
    rw [norm_inv]
    exact (inv_lt_comm₀ hR₂_pos hz_pos).mp hz2
  have hs1 := hasSum_gammaCoeff ht hz1
  have hs2 := hasSum_gammaCoeff (hasAnalyticRadius_neg ht') hz_inv
  obtain ⟨ρ₁, hρ₁1, hρ₁R⟩ : ∃ ρ, max 1 ‖z‖ < ρ ∧ ρ < R₁ := exists_between (max_lt ht.1 hz1)
  obtain ⟨ρ₂, hρ₂1, hρ₂R⟩ : ∃ ρ, max 1 ‖z⁻¹‖ < ρ ∧ ρ < R₂ := exists_between (max_lt ht'.1 hz_inv)
  obtain ⟨C₁, _, hC₁⟩ := norm_gammaCoeff_le ht (lt_of_le_of_lt (le_max_left _ _) hρ₁1) hρ₁R
  obtain ⟨C₂, _, hC₂⟩ := norm_gammaCoeff_le (hasAnalyticRadius_neg ht')
    (lt_of_le_of_lt (le_max_left _ _) hρ₂1) hρ₂R
  have hρ₁_pos : 0 < ρ₁ := by linarith [le_max_left (1 : ℝ) ‖z‖, hρ₁1]
  have hρ₂_pos : 0 < ρ₂ := by linarith [le_max_left (1 : ℝ) ‖z⁻¹‖, hρ₂1]
  have hsum1 : Summable (fun a : ℕ ↦ ‖gammaCoeff a t * z ^ a‖) := by
    have hq : ‖‖z‖ / ρ₁‖ < 1 := by
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg z) hρ₁_pos.le)]
      exact (div_lt_one hρ₁_pos).mpr (lt_of_le_of_lt (le_max_right _ _) hρ₁1)
    refine ((summable_geometric_of_norm_lt_one hq).mul_left C₁).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun a ↦ ?_
    rw [norm_mul, norm_pow]
    calc ‖gammaCoeff a t‖ * ‖z‖ ^ a ≤ (C₁ * ρ₁ ^ (-(a : ℤ))) * ‖z‖ ^ a :=
          mul_le_mul_of_nonneg_right (hC₁ a) (pow_nonneg (norm_nonneg z) a)
      _ = C₁ * (‖z‖ / ρ₁) ^ a := by rw [zpow_neg, zpow_natCast, div_pow]; ring
  have hsum2 : Summable (fun s : ℕ ↦ ‖gammaCoeff s (-t') * (z⁻¹) ^ s‖) := by
    have hq : ‖‖z⁻¹‖ / ρ₂‖ < 1 := by
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg z⁻¹) hρ₂_pos.le)]
      exact (div_lt_one hρ₂_pos).mpr (lt_of_le_of_lt (le_max_right _ _) hρ₂1)
    refine ((summable_geometric_of_norm_lt_one hq).mul_left C₂).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun s ↦ ?_
    rw [norm_mul, norm_pow]
    calc ‖gammaCoeff s (-t')‖ * ‖z⁻¹‖ ^ s ≤ (C₂ * ρ₂ ^ (-(s : ℤ))) * ‖z⁻¹‖ ^ s :=
          mul_le_mul_of_nonneg_right (hC₂ s) (pow_nonneg (norm_nonneg z⁻¹) s)
      _ = C₂ * (‖z⁻¹‖ / ρ₂) ^ s := by rw [zpow_neg, zpow_natCast, div_pow]; ring
  have hprod : HasSum (fun p : ℕ × ℕ ↦
      (gammaCoeff p.1 t * z ^ p.1) * (gammaCoeff p.2 (-t') * (z⁻¹) ^ p.2))
      (jFn z t t') := by
    rw [jFn_eq_mul_neg, ← hs1.tsum_eq, ← hs2.tsum_eq, tsum_mul_tsum_of_summable_norm hsum1 hsum2]
    exact (summable_mul_of_summable_norm hsum1 hsum2).hasSum
  let φ : ℕ × ℕ → ℤ := fun p ↦ (p.1 : ℤ) - (p.2 : ℤ)
  have hsigma : HasSum (fun q : (k : ℤ) × { p : ℕ × ℕ // φ p = k } ↦
      (gammaCoeff q.2.1.1 t * z ^ q.2.1.1) * (gammaCoeff q.2.1.2 (-t') * (z⁻¹) ^ q.2.1.2))
      (jFn z t t') :=
    (Equiv.sigmaFiberEquiv φ).hasSum_iff.mpr hprod
  have hfiber : ∀ k : ℤ, HasSum (fun p : { p : ℕ × ℕ // φ p = k } ↦
      (gammaCoeff p.1.1 t * z ^ p.1.1) * (gammaCoeff p.1.2 (-t') * (z⁻¹) ^ p.1.2))
      (jCoeff k t t' * z ^ k) := by
    intro k
    have hsumm_p : Summable (fun p : { p : ℕ × ℕ // φ p = k } ↦
        (gammaCoeff p.1.1 t * z ^ p.1.1) * (gammaCoeff p.1.2 (-t') * (z⁻¹) ^ p.1.2)) :=
      hprod.summable.comp_injective Subtype.val_injective
    have htsum_eq : (∑' p : { p : ℕ × ℕ // φ p = k },
        (gammaCoeff p.1.1 t * z ^ p.1.1) * (gammaCoeff p.1.2 (-t') * (z⁻¹) ^ p.1.2)) =
        jCoeff k t t' * z ^ k := by
      rw [jCoeff_def, ← tsum_mul_right]
      let f_p : { p : ℕ × ℕ // φ p = k } → ℂ := fun p ↦
        (gammaCoeff p.1.1 t * z ^ p.1.1) * (gammaCoeff p.1.2 (-t') * (z⁻¹) ^ p.1.2)
      let g_s : ℕ → ℂ := fun s ↦
        (if 0 ≤ k + (s : ℤ) then
          gammaCoeff (k + (s : ℤ)).toNat t * gammaCoeff s (-t') else 0) * z ^ k
      change ∑' p : { p : ℕ × ℕ // φ p = k }, f_p p = ∑' s : ℕ, g_s s
      refine tsum_eq_tsum_of_ne_zero_bij (f := f_p) (g := g_s)
        (fun s ↦ ⟨((k + (s.1 : ℤ)).toNat, s.1), by
          have hs := s.2
          have hks : 0 ≤ k + (s.1 : ℤ) := by
            by_contra hlt
            apply hs
            dsimp [g_s]
            split_ifs with hks2
            · exact False.elim (hlt hks2)
            · simp
          dsimp only [φ]; omega⟩)
        (fun a b h ↦ Subtype.ext (Prod.mk.inj (Subtype.mk.inj h)).2) ?_ ?_
      · rintro ⟨⟨a, b⟩, hab_phi⟩ hab
        simp only [Function.mem_support, ne_eq] at hab
        simp only [φ] at hab_phi
        have hks : 0 ≤ k + (b : ℤ) := by omega
        have ha : (k + (b : ℤ)).toNat = a := by omega
        refine ⟨⟨b, ?_⟩, ?_⟩
        · intro h0
          dsimp [g_s] at h0
          split_ifs at h0
          rw [ha] at h0
          have hfp : f_p ⟨(a, b), hab_phi⟩ = (gammaCoeff a t * gammaCoeff b (-t')) * z ^ k := by
            dsimp [f_p]
            rw [← zpow_natCast z a, ← zpow_natCast (z⁻¹) b, inv_zpow, ← zpow_neg,
              mul_mul_mul_comm, ← zpow_add₀ hz_ne, ← sub_eq_add_neg, hab_phi]
          exact hab (hfp.trans h0)
        · exact Subtype.ext (Prod.ext ha rfl)
      · rintro ⟨m, hm⟩
        have hks : 0 ≤ k + (m : ℤ) := by
          by_contra hlt
          apply hm
          dsimp [g_s]
          split_ifs
          simp
        dsimp [f_p, g_s]
        split_ifs
        have ha : (((k + (m : ℤ)).toNat : ℕ) : ℤ) - (m : ℤ) = k := by omega
        rw [← zpow_natCast z _, ← zpow_natCast (z⁻¹) m, inv_zpow, ← zpow_neg,
          mul_mul_mul_comm, ← zpow_add₀ hz_ne]
        congr 2
    rw [← htsum_eq]
    exact hsumm_p.hasSum
  exact hsigma.sigma hfiber

/-- Equation `(eq:J4)`: $\sum_{k \in \mathbb{Z}} J_k(-t, -t') z^k = J(z; t, t')^{-1}$ in the
annulus `R₂⁻¹ < ‖z‖ < R₁`. -/
lemma hasSum_jCoeff_neg_neg_inv {t t' : ParamSeq} {R₁ R₂ : ℝ}
    (ht : HasAnalyticRadius t R₁) (ht' : HasAnalyticRadius t' R₂)
    {z : ℂ} (hz1 : ‖z‖ < R₁) (hz2 : R₂⁻¹ < ‖z‖) :
    HasSum (fun k : ℤ ↦ jCoeff k (-t) (-t') * z ^ k) (jFn z t t')⁻¹ := by
  rw [← jFn_neg_neg]
  exact hasSum_jCoeff (hasAnalyticRadius_neg ht) (hasAnalyticRadius_neg ht') hz1 hz2

/-- Correlation kernel $K_{t,t',\sigma}(x, y) := \sum_{k \in \mathbb{Z}'} \sigma(k) J_{x+k}(t,t')
J_{-y-k}(-t,-t')$ from equation `(eq:defK)`. -/
noncomputable def kernelCoeff (t t' : ParamSeq) (σ : HalfInt → ℂ) (x y : HalfInt) : ℂ :=
  ∑' k : HalfInt, σ k * jCoeff (x.addToInt k) t t' * jCoeff (-y.addToInt k) (-t) (-t')

lemma kernelCoeff_def (t t' : ParamSeq) (σ : HalfInt → ℂ) (x y : HalfInt) :
    kernelCoeff t t' σ x y =
      ∑' k : HalfInt, σ k * jCoeff (x.addToInt k) t t' * jCoeff (-y.addToInt k) (-t) (-t') := by
  rfl

/-- Equation `(eq:symK)`: $K_{t', t, \sigma}(x, y) = K_{t, t', \sigma}(y, x)$. -/
lemma kernelCoeff_swap_params_transpose (t t' : ParamSeq) (σ : HalfInt → ℂ) (x y : HalfInt) :
    kernelCoeff t' t σ x y = kernelCoeff t t' σ y x := by
  simp only [kernelCoeff_def]
  congr 1 with k
  rw [← jCoeff_neg_neg_neg (x.addToInt k) t t', ← jCoeff_neg_neg_neg (-y.addToInt k) (-t) (-t'),
    neg_neg, neg_neg, neg_neg, HalfInt.addToInt_comm x k, HalfInt.addToInt_comm y k]
  ring

end Papers.arxiv_2403_18141
