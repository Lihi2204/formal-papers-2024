module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghafouri, George Biros, "Inverse
   Problem Regularization for 3D Multi-Species Tumor Growth Models", arXiv:2408.13903 (v1),
   https://arxiv.org/abs/2408.13903v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2408_13903.ForwardPDE
public import Papers.arxiv_2408_13903.Model
public import Papers.arxiv_2408_13903.PeriodicCalculus
public import Papers.arxiv_2408_13903.Regularization

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Reconstruction Performance Measures and Hypoxic/Necrotic Plateau Sensitivity

Formalizes all seven quantitative reconstruction performance measures (`results.tex:17-55`) and
the hypoxic/necrotic plateau sensitivity analysis explaining the ill-posedness of `γ₀`
(`results.tex:88`) in Ghafouri and Biros (`arXiv:2408.13903v1`).

## Main declarations

* `paramRelError`, `avgParamRelErrorVec`, `avgParamRelError`: scalar and average relative parameter
  errors `e_ι`, `e_q` (`results.tex` (i)).
* `speciesRelL2Error`, `icRelL2Error`: relative `L²(Ω)` errors `μ_{s, L₂}` and `μ_{0, L₂}` on
  `omegaBox d` (`results.tex` (ii)–(iii)).
* `discreteL1Norm`, `icRelL1Error`, `projectAlongAxis`, `icProjectedRelL1Error`: discrete `ℓ₁`
  error `μ_{0, ℓ₁}` and axial projection error `μ_{0, ℓ₁}^a` (`results.tex` (iv)–(v)), with
  `μ_{0, ℓ₁}^a ≤ μ_{0, ℓ₁}` for nonnegative reference concentrations.
* `diceScore`, `tumorCoreDiceScore`: Dice similarity scores `π_s` and `π_tc` (`results.tex`
  (vi)–(vii)), with `[0, 1]` bounds, symmetry, and disjointness/equality characterizations.
* `gammaFn_hypoxic_plateau`, `necroticTransitionRate_strictMono_gamma0`,
  `hasDerivAt_obsN_misfit_of_stationary`, `obsN_misfit_logistic_deriv_bound`,
  `tendsto_obsN_misfit_logistic_deriv_zero`: monotonicity of `γ(o)` and `(1 - n) γ(o)` vs.
  vanishing and exponentially decaying `γ₀`-sensitivity on the necrotic plateau.

## Source correspondence

* `results.tex` (Performance measures (i)–(vii), Eqs. (25)–(31); Section 3.1.1 `γ₀` sensitivity).

## Formalization notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2408_13903

open Filter
open scoped Topology

noncomputable section

/-! ### Reconstruction Performance Measures (`results.tex:17-55`) -/

/-- Relative error `e_ι = |ι_rec - ι*| / |ι*|` for a scalar model coefficient, guarded at
`ι* = 0`. -/
def paramRelError (ιRec ιStar : ℝ) : ℝ :=
  if ιStar = 0 then 0 else |ιRec - ιStar| / |ιStar|

theorem paramRelError_def (ιRec ιStar : ℝ) :
    paramRelError ιRec ιStar = if ιStar = 0 then 0 else |ιRec - ιStar| / |ιStar| := rfl

theorem paramRelError_of_ne_zero (ιRec : ℝ) {ιStar : ℝ} (h : ιStar ≠ 0) :
    paramRelError ιRec ιStar = |ιRec - ιStar| / |ιStar| := by
  rw [paramRelError_def]
  split_ifs with h0
  · exact absurd h0 h
  · rfl

theorem paramRelError_nonneg (ιRec ιStar : ℝ) : 0 ≤ paramRelError ιRec ιStar := by
  rw [paramRelError_def]; split_ifs <;> positivity

@[simp]
theorem paramRelError_self (ι : ℝ) : paramRelError ι ι = 0 := by
  rw [paramRelError_def]; split_ifs <;> simp

theorem paramRelError_eq_zero_iff (ιRec : ℝ) {ιStar : ℝ} (h : ιStar ≠ 0) :
    paramRelError ιRec ιStar = 0 ↔ ιRec = ιStar := by
  rw [paramRelError_of_ne_zero ιRec h, div_eq_zero_iff, abs_eq_zero, abs_eq_zero, sub_eq_zero]
  simp [h]

/-- Average relative parameter error `e_q` across a 10-component coefficient vector. -/
def avgParamRelErrorVec (qRec qStar : Fin 10 → ℝ) : ℝ :=
  (∑ j : Fin 10, paramRelError (qRec j) (qStar j)) / 10

theorem avgParamRelErrorVec_def (qRec qStar : Fin 10 → ℝ) :
    avgParamRelErrorVec qRec qStar = (∑ j : Fin 10, paramRelError (qRec j) (qStar j)) / 10 := rfl

/-- Average relative parameter error `e_q` between reconstructed and ground-truth
`ModelParams`. -/
def avgParamRelError (qRec qStar : ModelParams) : ℝ :=
  avgParamRelErrorVec qRec.toVec qStar.toVec

theorem avgParamRelError_def (qRec qStar : ModelParams) :
    avgParamRelError qRec qStar =
      (∑ j : Fin 10, paramRelError (qRec.toVec j) (qStar.toVec j)) / 10 := rfl

theorem avgParamRelError_nonneg (qRec qStar : ModelParams) :
    0 ≤ avgParamRelError qRec qStar := by
  rw [avgParamRelError_def]
  exact div_nonneg (Finset.sum_nonneg fun j _ ↦ paramRelError_nonneg _ _) (by norm_num)

@[simp]
theorem avgParamRelError_self (q : ModelParams) : avgParamRelError q q = 0 := by
  simp [avgParamRelError_def]

theorem avgParamRelError_eq_zero_iff (qRec : ModelParams) {qStar : ModelParams}
    (hne : ∀ j : Fin 10, qStar.toVec j ≠ 0) :
    avgParamRelError qRec qStar = 0 ↔ qRec = qStar := by
  rw [avgParamRelError_def, div_eq_zero_iff,
    Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ paramRelError_nonneg _ _)]
  simp only [Finset.mem_univ, forall_true_left, show (10 : ℝ) ≠ 0 by norm_num, or_false]
  constructor
  · intro h
    rw [← ModelParams.toVec_inj]
    ext j
    exact (paramRelError_eq_zero_iff (qRec.toVec j) (hne j)).mp (h j)
  · intro h j; subst h; exact paramRelError_self _

theorem avgParamRelError_eq_zero_iff_of_isPhysical (qRec : ModelParams) {qStar : ModelParams}
    (hq : qStar.IsPhysical) :
    avgParamRelError qRec qStar = 0 ↔ qRec = qStar :=
  avgParamRelError_eq_zero_iff qRec (ModelParams.toVec_ne_zero_of_isPhysical hq)

/-- Relative `L²(Ω)` error `μ_{s, L₂}` for a final-time species field on `omegaBox d`, guarded at
zero reference norm. -/
def speciesRelL2Error (d : ℕ) (sRec sStar : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  if boxL2Norm d sStar = 0 then 0
  else boxL2Norm d (fun x ↦ sRec x - sStar x) / boxL2Norm d sStar

theorem speciesRelL2Error_def (d : ℕ) (sRec sStar : EuclideanSpace ℝ (Fin d) → ℝ) :
    speciesRelL2Error d sRec sStar =
      if boxL2Norm d sStar = 0 then 0
      else boxL2Norm d (fun x ↦ sRec x - sStar x) / boxL2Norm d sStar := rfl

theorem speciesRelL2Error_nonneg (d : ℕ) (sRec sStar : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ speciesRelL2Error d sRec sStar := by
  rw [speciesRelL2Error_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (boxL2Norm_nonneg _ _) (boxL2Norm_nonneg _ _)

@[simp]
theorem speciesRelL2Error_self (d : ℕ) (s : EuclideanSpace ℝ (Fin d) → ℝ) :
    speciesRelL2Error d s s = 0 := by
  rw [speciesRelL2Error_def]
  have h0 : boxL2Norm d (fun x ↦ s x - s x) = 0 := by simp [boxL2Norm_def, boxL2NormSq_def]
  split_ifs
  · rfl
  · rw [h0, zero_div]

theorem speciesRelL2Error_eq_zero_iff {d : ℕ} {sRec sStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hRec : ContinuousOn sRec (omegaBox d)) (hStar : ContinuousOn sStar (omegaBox d))
    (hne : ∃ x ∈ omegaBox d, sStar x ≠ 0) :
    speciesRelL2Error d sRec sStar = 0 ↔ ∀ x ∈ omegaBox d, sRec x = sStar x := by
  have hnorm_ne : boxL2Norm d sStar ≠ 0 := by
    intro h0
    rcases hne with ⟨x, hx, hxn⟩
    exact hxn ((boxL2Norm_eq_zero_iff hStar).mp h0 x hx)
  rw [speciesRelL2Error_def]
  split_ifs with h0
  · exact absurd h0 hnorm_ne
  · rw [div_eq_zero_iff, show (fun x ↦ sRec x - sStar x) = sRec - sStar from rfl,
      boxL2Norm_eq_zero_iff (hRec.sub hStar)]
    simp only [hnorm_ne, or_false, Pi.sub_apply, sub_eq_zero]

/-- Relative `L²(Ω)` error `μ_{0, L₂}` for the initial tumor concentration on `omegaBox d`. -/
def icRelL2Error (d : ℕ) (pRec₀ pStar₀ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  speciesRelL2Error d pRec₀ pStar₀

theorem icRelL2Error_def (d : ℕ) (pRec₀ pStar₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    icRelL2Error d pRec₀ pStar₀ = speciesRelL2Error d pRec₀ pStar₀ := rfl

theorem icRelL2Error_nonneg (d : ℕ) (pRec₀ pStar₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ icRelL2Error d pRec₀ pStar₀ :=
  speciesRelL2Error_nonneg d pRec₀ pStar₀

@[simp]
theorem icRelL2Error_self (d : ℕ) (p₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    icRelL2Error d p₀ p₀ = 0 :=
  speciesRelL2Error_self d p₀

theorem icRelL2Error_eq_zero_iff {d : ℕ} {pRec₀ pStar₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hRec : ContinuousOn pRec₀ (omegaBox d)) (hStar : ContinuousOn pStar₀ (omegaBox d))
    (hne : ∃ x ∈ omegaBox d, pStar₀ x ≠ 0) :
    icRelL2Error d pRec₀ pStar₀ = 0 ↔ ∀ x ∈ omegaBox d, pRec₀ x = pStar₀ x :=
  speciesRelL2Error_eq_zero_iff hRec hStar hne

/-- Discrete `ℓ₁` norm `∑ i, |v i|` on a finite index set `ι`. -/
def discreteL1Norm {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  ∑ i : ι, |v i|

theorem discreteL1Norm_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    discreteL1Norm v = ∑ i : ι, |v i| := rfl

theorem discreteL1Norm_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ discreteL1Norm v :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem discreteL1Norm_eq_zero_iff {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    discreteL1Norm v = 0 ↔ v = 0 := by
  rw [discreteL1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)]
  simp [funext_iff]

/-- Relative `ℓ₁` error `μ_{0, ℓ₁}` in the initial tumor parameterization, guarded at `p₀* = 0`. -/
def icRelL1Error {ι : Type*} [Fintype ι] (pRec pStar : ι → ℝ) : ℝ :=
  if discreteL1Norm pStar = 0 then 0
  else discreteL1Norm (fun i ↦ pRec i - pStar i) / discreteL1Norm pStar

theorem icRelL1Error_def {ι : Type*} [Fintype ι] (pRec pStar : ι → ℝ) :
    icRelL1Error pRec pStar =
      if discreteL1Norm pStar = 0 then 0
      else discreteL1Norm (fun i ↦ pRec i - pStar i) / discreteL1Norm pStar := rfl

theorem icRelL1Error_nonneg {ι : Type*} [Fintype ι] (pRec pStar : ι → ℝ) :
    0 ≤ icRelL1Error pRec pStar := by
  rw [icRelL1Error_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (discreteL1Norm_nonneg _) (discreteL1Norm_nonneg _)

@[simp]
theorem icRelL1Error_self {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    icRelL1Error p p = 0 := by
  rw [icRelL1Error_def]
  have h0 : discreteL1Norm (fun i : ι ↦ p i - p i) = 0 := by simp [discreteL1Norm_def]
  split_ifs
  · rfl
  · rw [h0, zero_div]

theorem icRelL1Error_eq_zero_iff {ι : Type*} [Fintype ι] (pRec : ι → ℝ) {pStar : ι → ℝ}
    (hne : pStar ≠ 0) :
    icRelL1Error pRec pStar = 0 ↔ pRec = pStar := by
  have hnorm_ne : discreteL1Norm pStar ≠ 0 := by rwa [ne_eq, discreteL1Norm_eq_zero_iff]
  rw [icRelL1Error_def]
  split_ifs with h0
  · exact absurd h0 hnorm_ne
  · rw [div_eq_zero_iff, discreteL1Norm_eq_zero_iff]
    simp [hnorm_ne, funext_iff, sub_eq_zero]

/-- Discrete projection (summation) of a 3D grid field `p` along coordinate axis `a : Fin 3`. -/
def projectAlongAxis {n : Fin 3 → ℕ} (a : Fin 3)
    (p : ((k : Fin 3) → Fin (n k)) → ℝ)
    (y : (j : Fin 2) → Fin (n (a.succAbove j))) : ℝ :=
  ∑ x_a : Fin (n a), p (a.insertNth x_a y)

theorem projectAlongAxis_def {n : Fin 3 → ℕ} (a : Fin 3)
    (p : ((k : Fin 3) → Fin (n k)) → ℝ)
    (y : (j : Fin 2) → Fin (n (a.succAbove j))) :
    projectAlongAxis a p y = ∑ x_a : Fin (n a), p (a.insertNth x_a y) := rfl

theorem projectAlongAxis_sub {n : Fin 3 → ℕ} (a : Fin 3)
    (p₁ p₂ : ((k : Fin 3) → Fin (n k)) → ℝ) :
    projectAlongAxis a (fun z ↦ p₁ z - p₂ z) =
      fun y ↦ projectAlongAxis a p₁ y - projectAlongAxis a p₂ y := by
  ext y; simp only [projectAlongAxis_def, Finset.sum_sub_distrib]

theorem discreteL1Norm_projectAlongAxis_le {n : Fin 3 → ℕ} (a : Fin 3)
    (p : ((k : Fin 3) → Fin (n k)) → ℝ) :
    discreteL1Norm (projectAlongAxis a p) ≤ discreteL1Norm p := by
  rw [discreteL1Norm_def, discreteL1Norm_def]
  have htri : ∑ y : (j : Fin 2) → Fin (n (a.succAbove j)), |projectAlongAxis a p y| ≤
      ∑ y : (j : Fin 2) → Fin (n (a.succAbove j)),
        ∑ x_a : Fin (n a), |p (a.insertNth x_a y)| :=
    Finset.sum_le_sum fun y _ ↦ Finset.abs_sum_le_sum_abs _ _
  refine htri.trans_eq ?_
  rw [Finset.sum_comm]
  exact (Fintype.sum_prod_type (fun xy : Fin (n a) × ((j : Fin 2) → Fin (n (a.succAbove j))) ↦
      |p (a.insertNth xy.1 xy.2)|)).symm.trans
    (Fintype.sum_equiv (Fin.insertNthEquiv (fun k : Fin 3 ↦ Fin (n k)) a)
      (fun xy ↦ |p (a.insertNth xy.1 xy.2)|) (fun z ↦ |p z|) fun _ ↦ rfl)

theorem discreteL1Norm_projectAlongAxis_of_nonneg {n : Fin 3 → ℕ} (a : Fin 3)
    {p : ((k : Fin 3) → Fin (n k)) → ℝ} (hp : ∀ z, 0 ≤ p z) :
    discreteL1Norm (projectAlongAxis a p) = discreteL1Norm p := by
  rw [discreteL1Norm_def, discreteL1Norm_def]
  have hsum : ∑ y : (j : Fin 2) → Fin (n (a.succAbove j)), |projectAlongAxis a p y| =
      ∑ y : (j : Fin 2) → Fin (n (a.succAbove j)),
        ∑ x_a : Fin (n a), |p (a.insertNth x_a y)| := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [projectAlongAxis_def, abs_of_nonneg (Finset.sum_nonneg fun x_a _ ↦ hp _)]
    exact Finset.sum_congr rfl fun x_a _ ↦ (abs_of_nonneg (hp _)).symm
  rw [hsum, Finset.sum_comm]
  exact (Fintype.sum_prod_type (fun xy : Fin (n a) × ((j : Fin 2) → Fin (n (a.succAbove j))) ↦
      |p (a.insertNth xy.1 xy.2)|)).symm.trans
    (Fintype.sum_equiv (Fin.insertNthEquiv (fun k : Fin 3 ↦ Fin (n k)) a)
      (fun xy ↦ |p (a.insertNth xy.1 xy.2)|) (fun z ↦ |p z|) fun _ ↦ rfl)

/-- Relative `ℓ₁` error `μ_{0, ℓ₁}^a` for projected initial condition along axis `a : Fin 3`. -/
def icProjectedRelL1Error {n : Fin 3 → ℕ} (a : Fin 3)
    (pRec pStar : ((k : Fin 3) → Fin (n k)) → ℝ) : ℝ :=
  if discreteL1Norm (projectAlongAxis a pStar) = 0 then 0
  else discreteL1Norm (projectAlongAxis a (fun z ↦ pRec z - pStar z)) /
    discreteL1Norm (projectAlongAxis a pStar)

theorem icProjectedRelL1Error_def {n : Fin 3 → ℕ} (a : Fin 3)
    (pRec pStar : ((k : Fin 3) → Fin (n k)) → ℝ) :
    icProjectedRelL1Error a pRec pStar =
      if discreteL1Norm (projectAlongAxis a pStar) = 0 then 0
      else discreteL1Norm (projectAlongAxis a (fun z ↦ pRec z - pStar z)) /
        discreteL1Norm (projectAlongAxis a pStar) := rfl

theorem icProjectedRelL1Error_nonneg {n : Fin 3 → ℕ} (a : Fin 3)
    (pRec pStar : ((k : Fin 3) → Fin (n k)) → ℝ) :
    0 ≤ icProjectedRelL1Error a pRec pStar := by
  rw [icProjectedRelL1Error_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (discreteL1Norm_nonneg _) (discreteL1Norm_nonneg _)

@[simp]
theorem icProjectedRelL1Error_self {n : Fin 3 → ℕ} (a : Fin 3)
    (p : ((k : Fin 3) → Fin (n k)) → ℝ) :
    icProjectedRelL1Error a p p = 0 := by
  rw [icProjectedRelL1Error_def]
  have h0 : discreteL1Norm (projectAlongAxis a (fun z ↦ p z - p z)) = 0 := by
    simp [discreteL1Norm_def, projectAlongAxis_def]
  split_ifs
  · rfl
  · rw [h0, zero_div]

/-- Projection along an axis reduces relative `ℓ₁` error when `pStar ≥ 0`:
`μ_{0, ℓ₁}^a ≤ μ_{0, ℓ₁}`. -/
theorem icProjectedRelL1Error_le_icRelL1Error {n : Fin 3 → ℕ} (a : Fin 3)
    (pRec : ((k : Fin 3) → Fin (n k)) → ℝ) {pStar : ((k : Fin 3) → Fin (n k)) → ℝ}
    (hp : ∀ z, 0 ≤ pStar z) :
    icProjectedRelL1Error a pRec pStar ≤ icRelL1Error pRec pStar := by
  rw [icProjectedRelL1Error_def, icRelL1Error_def,
    discreteL1Norm_projectAlongAxis_of_nonneg a hp]
  split_ifs
  · exact le_rfl
  · exact div_le_div_of_nonneg_right
      (discreteL1Norm_projectAlongAxis_le a _) (discreteL1Norm_nonneg pStar)

/-- Dice similarity score `π_s = 2 |A ∩ B| / (|A| + |B|)`, guarded at `A = B = ∅`. -/
def diceScore {α : Type*} [DecidableEq α] (A B : Finset α) : ℝ :=
  if A.card + B.card = 0 then 0
  else (2 * (A ∩ B).card : ℝ) / (A.card + B.card : ℝ)

theorem diceScore_def {α : Type*} [DecidableEq α] (A B : Finset α) :
    diceScore A B =
      if A.card + B.card = 0 then 0
      else (2 * (A ∩ B).card : ℝ) / (A.card + B.card : ℝ) := rfl

theorem diceScore_nonneg {α : Type*} [DecidableEq α] (A B : Finset α) :
    0 ≤ diceScore A B := by
  rw [diceScore_def]; split_ifs <;> positivity

theorem diceScore_le_one {α : Type*} [DecidableEq α] (A B : Finset α) :
    diceScore A B ≤ 1 := by
  rw [diceScore_def]
  split_ifs with h0
  · exact zero_le_one
  · have hpos : (0 : ℝ) < (A.card + B.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    rw [div_le_one hpos]
    have h1 : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
    have h2 : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
    exact_mod_cast Nat.le_trans (by omega : 2 * (A ∩ B).card ≤ (A ∩ B).card + (A ∩ B).card)
      (Nat.add_le_add h1 h2)

theorem diceScore_comm {α : Type*} [DecidableEq α] (A B : Finset α) :
    diceScore A B = diceScore B A := by
  rw [diceScore_def, diceScore_def, Finset.inter_comm, Nat.add_comm A.card B.card]
  simp only [add_comm]

theorem diceScore_self_of_nonempty {α : Type*} [DecidableEq α] {A : Finset α}
    (hA : A.Nonempty) : diceScore A A = 1 := by
  have hne : A.card + A.card ≠ 0 := by have := hA.card_pos; omega
  rw [diceScore_def]
  split_ifs with h0
  · exact absurd h0 hne
  · rw [Finset.inter_self]
    have hpos : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
    field_simp [hpos]; ring

private lemma card_add_ne_zero_of_union_nonempty {α : Type*} [DecidableEq α] {A B : Finset α}
    (hAB : (A ∪ B).Nonempty) : A.card + B.card ≠ 0 := by
  intro h0
  have hA0 : A = ∅ := Finset.card_eq_zero.mp (by omega)
  have hB0 : B = ∅ := Finset.card_eq_zero.mp (by omega)
  rw [hA0, hB0, Finset.empty_union] at hAB
  exact Finset.not_nonempty_empty hAB

theorem diceScore_eq_zero_iff {α : Type*} [DecidableEq α] {A B : Finset α}
    (hAB : (A ∪ B).Nonempty) :
    diceScore A B = 0 ↔ Disjoint A B := by
  have hne := card_add_ne_zero_of_union_nonempty hAB
  have hne_r : (A.card + B.card : ℝ) ≠ 0 := by exact_mod_cast hne
  rw [diceScore_def]
  split_ifs with h0
  · exact absurd h0 hne
  · rw [div_eq_zero_iff, or_iff_left hne_r]
    norm_cast
    simp [Finset.disjoint_iff_inter_eq_empty]

theorem diceScore_eq_one_iff {α : Type*} [DecidableEq α] {A B : Finset α}
    (hAB : (A ∪ B).Nonempty) :
    diceScore A B = 1 ↔ A = B := by
  have hne := card_add_ne_zero_of_union_nonempty hAB
  have hpos : (0 : ℝ) < (A.card + B.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
  rw [diceScore_def]
  split_ifs with h0
  · exact absurd h0 hne
  · rw [div_eq_one_iff_eq hpos.ne']
    norm_cast
    constructor
    · intro hcard
      have h1 : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
      have h2 : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
      exact (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega))
    · rintro rfl; rw [Finset.inter_self]; omega

/-- Tumor-core Dice similarity score `π_tc = diceScore (pRec ∪ nRec) (pStar ∪ nStar)`. -/
def tumorCoreDiceScore {α : Type*} [DecidableEq α]
    (pRec nRec pStar nStar : Finset α) : ℝ :=
  diceScore (pRec ∪ nRec) (pStar ∪ nStar)

theorem tumorCoreDiceScore_def {α : Type*} [DecidableEq α]
    (pRec nRec pStar nStar : Finset α) :
    tumorCoreDiceScore pRec nRec pStar nStar = diceScore (pRec ∪ nRec) (pStar ∪ nStar) := rfl

theorem tumorCoreDiceScore_nonneg {α : Type*} [DecidableEq α]
    (pRec nRec pStar nStar : Finset α) :
    0 ≤ tumorCoreDiceScore pRec nRec pStar nStar :=
  diceScore_nonneg _ _

theorem tumorCoreDiceScore_le_one {α : Type*} [DecidableEq α]
    (pRec nRec pStar nStar : Finset α) :
    tumorCoreDiceScore pRec nRec pStar nStar ≤ 1 :=
  diceScore_le_one _ _

theorem tumorCoreDiceScore_comm {α : Type*} [DecidableEq α]
    (pRec nRec pStar nStar : Finset α) :
    tumorCoreDiceScore pRec nRec pStar nStar =
      tumorCoreDiceScore pStar nStar pRec nRec :=
  diceScore_comm _ _

theorem tumorCoreDiceScore_eq_one_iff {α : Type*} [DecidableEq α]
    {pRec nRec pStar nStar : Finset α}
    (hne : ((pRec ∪ nRec) ∪ (pStar ∪ nStar)).Nonempty) :
    tumorCoreDiceScore pRec nRec pStar nStar = 1 ↔ pRec ∪ nRec = pStar ∪ nStar :=
  diceScore_eq_one_iff hne

/-! ### Hypoxic and Necrotic Plateau Sensitivity (`results.tex:88`) -/

/-- `gammaFn` is monotone in the hypoxic deficit `o_h - o` when `0 ≤ γ₀`. -/
theorem gammaFn_mono_ohyp_sub {q₁ q₂ : ModelParams} (hγ : 0 ≤ q₁.γ₀) (hγeq : q₁.γ₀ = q₂.γ₀)
    {o₁ o₂ : ℝ} (hle : q₁.ohyp - o₁ ≤ q₂.ohyp - o₂) :
    gammaFn q₁ o₁ ≤ gammaFn q₂ o₂ := by
  rw [gammaFn_def, gammaFn_def, hγeq]
  have hω : 0 < omegaStandard := by rw [omegaStandard_def]; norm_num
  exact mul_le_mul_of_nonneg_left ((smoothHeaviside_strictMono hω).monotone hle) (hγeq ▸ hγ)

/-- `gammaFn` is strictly monotone in `o_h - o` when `0 < γ₀`. -/
theorem gammaFn_strictMono_ohyp_sub {q₁ q₂ : ModelParams} (hγ : 0 < q₁.γ₀) (hγeq : q₁.γ₀ = q₂.γ₀)
    {o₁ o₂ : ℝ} (hlt : q₁.ohyp - o₁ < q₂.ohyp - o₂) :
    gammaFn q₁ o₁ < gammaFn q₂ o₂ := by
  rw [gammaFn_def, gammaFn_def, hγeq]
  have hω : 0 < omegaStandard := by rw [omegaStandard_def]; norm_num
  exact mul_lt_mul_of_pos_left (smoothHeaviside_strictMono hω hlt) (hγeq ▸ hγ)

theorem gammaFn_antitone_oxygen {q : ModelParams} (hγ : 0 ≤ q.γ₀) :
    Antitone (gammaFn q) := fun _ _ hle ↦
  gammaFn_mono_ohyp_sub hγ rfl (sub_le_sub_left hle q.ohyp)

theorem gammaFn_strictAnti_oxygen {q : ModelParams} (hγ : 0 < q.γ₀) :
    StrictAnti (gammaFn q) := fun _ _ hlt ↦
  gammaFn_strictMono_ohyp_sub hγ rfl (sub_lt_sub_left hlt q.ohyp)

theorem gammaFn_lt_of_pos {q : ModelParams} (hγ : 0 < q.γ₀) (o : ℝ) :
    gammaFn q o < q.γ₀ := by
  rw [gammaFn_def]
  exact mul_lt_of_lt_one_right hγ (smoothHeaviside_lt_one omegaStandard (q.ohyp - o))

/-- Hypoxic plateau bound `0 ≤ γ₀ - γ(o) ≤ γ₀ exp(-ω (o_h - o))`. -/
theorem gammaFn_hypoxic_plateau {q : ModelParams} (hγ : 0 ≤ q.γ₀) (o : ℝ) :
    0 ≤ q.γ₀ - gammaFn q o ∧
      q.γ₀ - gammaFn q o ≤ q.γ₀ * Real.exp (-omegaStandard * (q.ohyp - o)) := by
  refine ⟨sub_nonneg.mpr (gammaFn_le hγ o), ?_⟩
  rw [gammaFn_def, show q.γ₀ - q.γ₀ * smoothHeaviside omegaStandard (q.ohyp - o) =
      q.γ₀ * (1 - smoothHeaviside omegaStandard (q.ohyp - o)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hγ
  rw [← smoothHeaviside_neg, smoothHeaviside_eq_inv]
  have hexp_pos : 0 < Real.exp (omegaStandard * (q.ohyp - o)) := Real.exp_pos _
  have hinv := inv_anti₀ hexp_pos (by linarith : Real.exp (omegaStandard * (q.ohyp - o)) ≤
    1 + Real.exp (omegaStandard * (q.ohyp - o)))
  rw [show -(omegaStandard * -(q.ohyp - o)) = omegaStandard * (q.ohyp - o) by ring,
    show -omegaStandard * (q.ohyp - o) = -(omegaStandard * (q.ohyp - o)) by ring, Real.exp_neg]
  exact hinv

/-- Necrotic conversion factor `(1 - n) * γ(o)` governing `∂_t n = (1 - n) * γ(o) * (i + p)`. -/
def necroticTransitionRate (q : ModelParams) (n o : ℝ) : ℝ :=
  (1 - n) * gammaFn q o

theorem necroticTransitionRate_def (q : ModelParams) (n o : ℝ) :
    necroticTransitionRate q n o = (1 - n) * gammaFn q o := rfl

theorem necroticTransitionRate_eq_zero_at_one (q : ModelParams) (o : ℝ) :
    necroticTransitionRate q 1 o = 0 := by
  simp [necroticTransitionRate_def]

/-- For `n < 1`, `(1 - n) * γ(o)` is strictly increasing in `γ₀`. -/
theorem necroticTransitionRate_strictMono_gamma0 (q : ModelParams) {n : ℝ} (hn : n < 1) (o : ℝ)
    {γ₁ γ₂ : ℝ} (hγ : γ₁ < γ₂) :
    necroticTransitionRate { q with γ₀ := γ₁ } n o <
      necroticTransitionRate { q with γ₀ := γ₂ } n o := by
  rw [necroticTransitionRate_def, necroticTransitionRate_def, gammaFn_def, gammaFn_def]
  exact mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_right hγ (smoothHeaviside_pos omegaStandard (q.ohyp - o)))
    (sub_pos.mpr hn)

theorem necroticTransitionRate_hypoxic_gap (q : ModelParams) {n : ℝ} (hn : n < 1)
    {o : ℝ} (ho : o < q.ohyp) {γ₁ γ₂ : ℝ} (hγ : γ₁ < γ₂) :
    ((1 - n) / 2) * (γ₂ - γ₁) <
      necroticTransitionRate { q with γ₀ := γ₂ } n o -
        necroticTransitionRate { q with γ₀ := γ₁ } n o := by
  rw [necroticTransitionRate_def, necroticTransitionRate_def, gammaFn_def, gammaFn_def]
  have hω : 0 < omegaStandard := by rw [omegaStandard_def]; norm_num
  have hH_half : (1 / 2 : ℝ) < smoothHeaviside omegaStandard (q.ohyp - o) := by
    have h0 : smoothHeaviside omegaStandard 0 = (1 / 2 : ℝ) := by
      rw [smoothHeaviside_eq_inv]; norm_num
    rw [← h0]
    exact smoothHeaviside_strictMono hω (sub_pos.mpr ho)
  rw [show (1 - n) * (γ₂ * smoothHeaviside omegaStandard (q.ohyp - o)) -
      (1 - n) * (γ₁ * smoothHeaviside omegaStandard (q.ohyp - o)) =
      smoothHeaviside omegaStandard (q.ohyp - o) * ((1 - n) * (γ₂ - γ₁)) by ring]
  have hmul := mul_lt_mul_of_pos_right hH_half (mul_pos (sub_pos.mpr hn) (sub_pos.mpr hγ))
  linarith

/-- On a fully necrotic point `s.n t x = 1` in a 3D forward solution, `nt t x = 0`. -/
theorem forward3D_nt_eq_zero_of_n_eq_one {q : ModelParams}
    {p₀ w₀ g₀ f₀ : EuclideanSpace ℝ (Fin 3) → ℝ} {s : ForwardState3D}
    {pt it nt ot wt gt : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hsol : IsForwardSolution3D q p₀ w₀ g₀ f₀ s pt it nt ot wt gt)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ omegaBox 3)
    (hn : s.n t x = 1) :
    nt t x = 0 := by
  have hpde := hsol.pde_n t ht x hx; rw [hn] at hpde; linarith

/-- On a fully necrotic point `s.n t x = 1` in a 1D forward solution, `nt t x = 0`. -/
theorem forward1D_nt_eq_zero_of_n_eq_one {q : ModelParams}
    {p₀ : EuclideanSpace ℝ (Fin 1) → ℝ} {s : ForwardState1D}
    {pt it nt ot wt : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hsol : IsForwardSolution1D q p₀ s pt it nt ot wt)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ omegaBox 1)
    (hn : s.n t x = 1) :
    nt t x = 0 := by
  have hpde := hsol.pde_n t ht x hx; rw [hn] at hpde; linarith

private lemma smoothHeavisideDeriv_le_quarter {ω : ℝ} (hω : 0 ≤ ω) (x : ℝ) :
    0 ≤ smoothHeavisideDeriv ω x ∧ smoothHeavisideDeriv ω x ≤ ω / 4 := by
  rw [smoothHeavisideDeriv_def]
  have h0 := smoothHeaviside_nonneg ω x
  have h1sub : 0 ≤ 1 - smoothHeaviside ω x := sub_nonneg.mpr (smoothHeaviside_le_one ω x)
  refine ⟨by positivity, ?_⟩
  have hquad : smoothHeaviside ω x * (1 - smoothHeaviside ω x) ≤ (1 / 4 : ℝ) := by
    nlinarith [sq_nonneg (smoothHeaviside ω x - 1 / 2)]
  linarith [mul_le_mul_of_nonneg_left hquad hω]

private lemma hasDerivAt_H_chain {f : ℝ → ℝ} {ω c f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun x ↦ smoothHeaviside ω (f x - c))
      (smoothHeavisideDeriv ω (f t - c) * f') t := by
  have h := (hasDerivAt_smoothHeaviside ω (f t - c)).comp t (hf.sub_const c)
  change HasDerivAt (fun x ↦ smoothHeaviside ω (f x - c)) _ t at h
  rw [smoothHeavisideDeriv_def]
  convert h using 1

private lemma hasDerivAt_H_diff {f g : ℝ → ℝ} {ω f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun x ↦ smoothHeaviside ω (f x - g x))
      (smoothHeavisideDeriv ω (f t - g t) * (f' - g')) t := by
  have h := (hasDerivAt_smoothHeaviside ω (f t - g t)).comp t (hf.fun_sub hg)
  change HasDerivAt (fun x ↦ smoothHeaviside ω (f x - g x)) _ t at h
  rw [smoothHeavisideDeriv_def]
  convert h using 1

private lemma hasDerivAt_obsN_chain {p i n : ℝ → ℝ} {p' i' n' t w g f : ℝ}
    (hp : HasDerivAt p p' t) (hi : HasDerivAt i i' t) (hn : HasDerivAt n n' t) :
    HasDerivAt (fun x ↦ obsN (p x) (i x) (n x) w g f)
      (((smoothHeavisideDeriv omegaStandard (n t - p t) * (n' - p')) *
            smoothHeaviside omegaStandard (n t - i t) +
          smoothHeaviside omegaStandard (n t - p t) *
            (smoothHeavisideDeriv omegaStandard (n t - i t) * (n' - i'))) *
          obsC (p t + i t + n t) w g f +
        smoothHeaviside omegaStandard (n t - p t) * smoothHeaviside omegaStandard (n t - i t) *
          ((smoothHeavisideDeriv omegaStandard (p t + i t + n t - w) * (p' + i' + n')) *
              smoothHeaviside omegaStandard (p t + i t + n t - g) *
              smoothHeaviside omegaStandard (p t + i t + n t - f) +
            smoothHeaviside omegaStandard (p t + i t + n t - w) *
              (smoothHeavisideDeriv omegaStandard (p t + i t + n t - g) * (p' + i' + n')) *
              smoothHeaviside omegaStandard (p t + i t + n t - f) +
            smoothHeaviside omegaStandard (p t + i t + n t - w) *
              smoothHeaviside omegaStandard (p t + i t + n t - g) *
              (smoothHeavisideDeriv omegaStandard (p t + i t + n t - f) * (p' + i' + n')))) t := by
  have h1d := hasDerivAt_H_diff (ω := omegaStandard) hn hp
  have h2d := hasDerivAt_H_diff (ω := omegaStandard) hn hi
  have hcd := (hp.fun_add hi).fun_add hn
  have hcwd := hasDerivAt_H_chain (ω := omegaStandard) (c := w) hcd
  have hcgd := hasDerivAt_H_chain (ω := omegaStandard) (c := g) hcd
  have hcfd := hasDerivAt_H_chain (ω := omegaStandard) (c := f) hcd
  have hobsC := (hcwd.fun_mul hcgd).fun_mul hcfd
  have heqC : (fun x ↦ smoothHeaviside omegaStandard (p x + i x + n x - w) *
      smoothHeaviside omegaStandard (p x + i x + n x - g) *
      smoothHeaviside omegaStandard (p x + i x + n x - f)) =
      fun x ↦ obsC (p x + i x + n x) w g f := by ext x; rw [obsC_def]
  rw [heqC] at hobsC
  have hobsN := (h1d.fun_mul h2d).fun_mul hobsC
  have heqN : (fun x ↦ smoothHeaviside omegaStandard (n x - p x) *
      smoothHeaviside omegaStandard (n x - i x) * obsC (p x + i x + n x) w g f) =
      fun x ↦ obsN (p x) (i x) (n x) w g f := by ext x; rw [obsN_def]
  rw [heqN] at hobsN
  convert hobsN using 1
  ring

private lemma abs_obsNDerivN_le (p i n w g f : ℝ) :
    |obsNDerivN p i n w g f| ≤ 40 := by
  have heq := (hasDerivAt_obsN_n p i n w g f).unique
    (hasDerivAt_obsN_chain (hasDerivAt_const n p) (hasDerivAt_const n i) (hasDerivAt_id n)
      (w := w) (g := g) (f := f))
  have hω : (0 : ℝ) ≤ omegaStandard := by rw [omegaStandard_def]; norm_num
  have hω4 : omegaStandard / 4 = 8 := by rw [omegaStandard_def]; norm_num
  have hd_bd : ∀ z, 0 ≤ smoothHeavisideDeriv omegaStandard z ∧
      smoothHeavisideDeriv omegaStandard z ≤ 8 := fun z ↦ by
    simpa [hω4] using smoothHeavisideDeriv_le_quarter hω z
  have hh_bd : ∀ z, 0 ≤ smoothHeaviside omegaStandard z ∧
      smoothHeaviside omegaStandard z ≤ 1 := fun z ↦
    ⟨smoothHeaviside_nonneg _ _, smoothHeaviside_le_one _ _⟩
  have hoc_bd : 0 ≤ obsC (p + i + n) w g f ∧ obsC (p + i + n) w g f ≤ 1 :=
    ⟨(obsC_pos _ _ _ _).le, (obsC_lt_one _ _ _ _).le⟩
  have h_pos : 0 ≤ obsNDerivN p i n w g f := by
    rw [heq]
    have := (hd_bd (n - p)).1; have := (hd_bd (n - i)).1
    have := (hd_bd (p + i + n - w)).1; have := (hd_bd (p + i + n - g)).1
    have := (hd_bd (p + i + n - f)).1; have := (hh_bd (n - p)).1
    have := (hh_bd (n - i)).1; have := (hh_bd (p + i + n - w)).1
    have := (hh_bd (p + i + n - g)).1; have := (hh_bd (p + i + n - f)).1; have := hoc_bd.1
    simp only [sub_zero, zero_add, mul_one]; positivity
  have h_le : obsNDerivN p i n w g f ≤ 40 := by
    rw [heq]
    simp only [sub_zero, zero_add, mul_one]
    have h1 := (hd_bd (n - p)).1; have h1' := (hd_bd (n - p)).2
    have h2 := (hd_bd (n - i)).1; have h2' := (hd_bd (n - i)).2
    have h3 := (hh_bd (n - p)).1; have h3' := (hh_bd (n - p)).2
    have h4 := (hh_bd (n - i)).1; have h4' := (hh_bd (n - i)).2
    have h5 := hoc_bd.1; have h5' := hoc_bd.2
    have h6 := (hd_bd (p + i + n - w)).1; have h6' := (hd_bd (p + i + n - w)).2
    have h7 := (hd_bd (p + i + n - g)).1; have h7' := (hd_bd (p + i + n - g)).2
    have h8 := (hd_bd (p + i + n - f)).1; have h8' := (hd_bd (p + i + n - f)).2
    have h9 := (hh_bd (p + i + n - w)).1; have h9' := (hh_bd (p + i + n - w)).2
    have h10 := (hh_bd (p + i + n - g)).1; have h10' := (hh_bd (p + i + n - g)).2
    have h11 := (hh_bd (p + i + n - f)).1; have h11' := (hh_bd (p + i + n - f)).2
    have hbd : (smoothHeavisideDeriv omegaStandard (n - p) *
            smoothHeaviside omegaStandard (n - i) +
          smoothHeaviside omegaStandard (n - p) *
            smoothHeavisideDeriv omegaStandard (n - i)) *
          obsC (p + i + n) w g f +
        smoothHeaviside omegaStandard (n - p) * smoothHeaviside omegaStandard (n - i) *
          (smoothHeavisideDeriv omegaStandard (p + i + n - w) *
              smoothHeaviside omegaStandard (p + i + n - g) *
              smoothHeaviside omegaStandard (p + i + n - f) +
            smoothHeaviside omegaStandard (p + i + n - w) *
              smoothHeavisideDeriv omegaStandard (p + i + n - g) *
              smoothHeaviside omegaStandard (p + i + n - f) +
            smoothHeaviside omegaStandard (p + i + n - w) *
              smoothHeaviside omegaStandard (p + i + n - g) *
              smoothHeavisideDeriv omegaStandard (p + i + n - f)) ≤
        (8 * 1 + 1 * 8) * 1 + 1 * 1 * (8 * 1 * 1 + 1 * 8 * 1 + 1 * 1 * 8) := by gcongr
    linarith
  rwa [abs_of_nonneg h_pos]

/-- When `(p, i, n)` are stationary with respect to `γ₀`, `∂/∂γ₀ ((O_n - n_d)²) = 0`. -/
theorem hasDerivAt_obsN_misfit_of_stationary {p i n : ℝ → ℝ} {γ₀ w g f nd : ℝ}
    (hp : HasDerivAt p 0 γ₀) (hi : HasDerivAt i 0 γ₀) (hn : HasDerivAt n 0 γ₀) :
    HasDerivAt (fun γ ↦ (obsN (p γ) (i γ) (n γ) w g f - nd) ^ 2) 0 γ₀ := by
  have hobs := hasDerivAt_obsN_chain hp hi hn (w := w) (g := g) (f := f)
  simp only [sub_zero, add_zero, mul_zero, zero_mul] at hobs
  have hsq := (hobs.sub_const nd).fun_mul (hobs.sub_const nd)
  simpa only [sq, mul_zero, zero_mul, add_zero] using hsq

/-- Derivative of `(O_n - n_d)²` with respect to `γ₀` when `n(γ₀)` varies smoothly. -/
theorem hasDerivAt_obsN_misfit_of_necrotic_only {n : ℝ → ℝ} {γ₀ n' p i w g f nd : ℝ}
    (hn : HasDerivAt n n' γ₀) :
    HasDerivAt (fun γ ↦ (obsN p i (n γ) w g f - nd) ^ 2)
      (2 * (obsN p i (n γ₀) w g f - nd) * (obsNDerivN p i (n γ₀) w g f * n')) γ₀ := by
  have hobs := (hasDerivAt_obsN_n p i (n γ₀) w g f).comp γ₀ hn
  change HasDerivAt (fun γ ↦ obsN p i (n γ) w g f) _ γ₀ at hobs
  have hsq := (hobs.sub_const nd).fun_mul (hobs.sub_const nd)
  simp only [← sq] at hsq
  convert hsq using 1; ring

/-- Local necrotic logistic profile `n(γ₀) = 1 - exp(-γ₀ * c_o * M)` solving
`∂_t n = γ(o) M (1 - n)`, `n(0) = 0` at `t = 1`. -/
def necroticLogisticProfile (γ₀ c_o M : ℝ) : ℝ :=
  1 - Real.exp (-(γ₀ * c_o * M))

theorem necroticLogisticProfile_def (γ₀ c_o M : ℝ) :
    necroticLogisticProfile γ₀ c_o M = 1 - Real.exp (-(γ₀ * c_o * M)) := rfl

theorem one_sub_necroticLogisticProfile (γ₀ c_o M : ℝ) :
    1 - necroticLogisticProfile γ₀ c_o M = Real.exp (-(γ₀ * c_o * M)) := by
  rw [necroticLogisticProfile_def]; ring

theorem hasDerivAt_necroticLogisticProfile (γ₀ c_o M : ℝ) :
    HasDerivAt (fun γ ↦ necroticLogisticProfile γ c_o M)
      (c_o * M * Real.exp (-(γ₀ * c_o * M))) γ₀ := by
  have hlin : HasDerivAt (fun γ : ℝ ↦ -(γ * c_o * M)) (-(c_o * M)) γ₀ := by
    have h := ((hasDerivAt_id γ₀).mul_const (c_o * M)).neg
    convert h using 1
    · ext γ; dsimp; ring
    · simp
  have hsub := hlin.exp.const_sub 1
  change HasDerivAt (fun γ ↦ necroticLogisticProfile γ c_o M) _ γ₀ at hsub
  convert hsub using 1; ring

/-- Exponential decay of the `γ₀`-sensitivity of `(O_n - n_d)²` along `necroticLogisticProfile`. -/
theorem obsN_misfit_logistic_deriv_bound (p i w g f₀ nd γ₀ : ℝ)
    {c_o M : ℝ} (hc : 0 ≤ c_o) (hM : 0 ≤ M) :
    |deriv (fun γ ↦ (obsN p i (necroticLogisticProfile γ c_o M) w g f₀ - nd) ^ 2) γ₀| ≤
      80 * (1 + |nd|) * (c_o * M) * Real.exp (-(γ₀ * c_o * M)) := by
  have hd_f := hasDerivAt_obsN_misfit_of_necrotic_only (p := p) (i := i) (w := w) (g := g)
    (f := f₀) (nd := nd) (hasDerivAt_necroticLogisticProfile γ₀ c_o M)
  rw [hd_f.deriv]
  set n₀ := necroticLogisticProfile γ₀ c_o M
  have hobs_lt : |obsN p i n₀ w g f₀ - nd| ≤ 1 + |nd| := by
    have h0 := (obsN_pos p i n₀ w g f₀).le
    have h1 : obsN p i n₀ w g f₀ ≤ 1 := by
      linarith [obsP_pos p i n₀ w g f₀, obsP_add_obsN_lt_one p i n₀ w g f₀]
    have hnorm : |obsN p i n₀ w g f₀| ≤ 1 := abs_le.mpr ⟨by linarith, h1⟩
    calc |obsN p i n₀ w g f₀ - nd| ≤ |obsN p i n₀ w g f₀| + |nd| := abs_sub _ _
      _ ≤ 1 + |nd| := add_le_add hnorm le_rfl
  have hdn_bd := abs_obsNDerivN_le p i n₀ w g f₀
  have hrate_nn : 0 ≤ c_o * M * Real.exp (-(γ₀ * c_o * M)) := by
    have := Real.exp_pos (-(γ₀ * c_o * M)); positivity
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_nonneg hrate_nn]
  calc 2 * |obsN p i n₀ w g f₀ - nd| *
        (|obsNDerivN p i n₀ w g f₀| * (c_o * M * Real.exp (-(γ₀ * c_o * M))))
      ≤ 2 * (1 + |nd|) * (40 * (c_o * M * Real.exp (-(γ₀ * c_o * M)))) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hobs_lt (by norm_num))
          (mul_le_mul_of_nonneg_right hdn_bd hrate_nn) (by positivity) (by positivity)
    _ = 80 * (1 + |nd|) * (c_o * M) * Real.exp (-(γ₀ * c_o * M)) := by ring

/-- As `γ₀ → +∞` (`0 < c_o`, `0 < M`), the un-necroticized fraction `1 - n(γ₀)` vanishes
exponentially. -/
theorem tendsto_one_sub_necroticLogisticProfile_zero {c_o M : ℝ} (hc : 0 < c_o) (hM : 0 < M) :
    Tendsto (fun γ ↦ 1 - necroticLogisticProfile γ c_o M) atTop (𝓝 0) := by
  have hcm : 0 < c_o * M := mul_pos hc hM
  have hlin : Tendsto (fun γ : ℝ ↦ -(γ * c_o * M)) atTop atBot := by
    convert tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hcm) using 1
    ext γ; simp [mul_assoc]
  have hexp : Tendsto (fun γ : ℝ ↦ Real.exp (-(γ * c_o * M))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  simpa only [one_sub_necroticLogisticProfile] using hexp

/-- As `γ₀ → +∞` (`0 < c_o`, `0 < M`), the `γ₀`-derivative of `(O_n - n_d)²` vanishes
exponentially. -/
theorem tendsto_obsN_misfit_logistic_deriv_zero (p i w g f₀ nd : ℝ)
    {c_o M : ℝ} (hc : 0 < c_o) (hM : 0 < M) :
    Tendsto
      (fun γ ↦ deriv (fun γ' ↦ (obsN p i (necroticLogisticProfile γ' c_o M) w g f₀ - nd) ^ 2) γ)
      atTop (𝓝 0) := by
  have hexp : Tendsto (fun γ : ℝ ↦ Real.exp (-(γ * c_o * M))) atTop (𝓝 0) := by
    simpa only [one_sub_necroticLogisticProfile] using
      tendsto_one_sub_necroticLogisticProfile_zero hc hM
  have hbound : Tendsto
      (fun γ : ℝ ↦ 80 * (1 + |nd|) * (c_o * M) * Real.exp (-(γ * c_o * M))) atTop (𝓝 0) := by
    simpa using hexp.const_mul (80 * (1 + |nd|) * (c_o * M))
  refine squeeze_zero_norm ?_ hbound
  intro γ
  simpa [Real.norm_eq_abs] using obsN_misfit_logistic_deriv_bound p i w g f₀ nd γ hc.le hM.le

end

end Papers.arxiv_2408_13903
