module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Henderson, Yuta Nagano, Martina
   Milighetti, Andreas Tiffeau-Mayer, "Limits on Inferring T-cell Specificity from Partial
   Information", arXiv:2404.12565 (v1), https://arxiv.org/abs/2404.12565v1, DOI:
   https://doi.org/10.1073/pnas.2408696121. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import PaperLib.InformationTheory.Renyi.Coincidence

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Coincidence Information-Theoretic Framework for Sequence Features

Formalizes Section 1 and Appendices A–B of Henderson, Nagano, Milighetti, and Tiffeau-Mayer,
*Limits on Inferring T-cell Specificity from Partial Information* (`arXiv:2404.12565v1`),
including discrete feature pushforwards `P.map X`, Simpson's effective diversity
$D(X) = 1 / p_C[P(X)]$, general order-$\alpha$ Rényi entropy and Jizba–Arimitsu conditional
Rényi entropy, specialization at $\alpha = 2$ to coincidence entropy, conditional coincidence
entropy, coincidence mutual information (relevancy), conditional mutual information, and
interaction information (redundancy and synergy identities).

## Main declarations

- `Papers.arxiv_2404_12565.featureCoincidenceProb`,
  `Papers.arxiv_2404_12565.effectiveSpeciesCount`.
- `Papers.arxiv_2404_12565.renyiEntropyBits`,
  `Papers.arxiv_2404_12565.renyiEntropyBits_zero_eq`,
  `Papers.arxiv_2404_12565.renyiEntropyBits_pure`,
  `Papers.arxiv_2404_12565.renyiEscortWeight`,
  `Papers.arxiv_2404_12565.condRenyiEntropyBits`,
  `Papers.arxiv_2404_12565.renyiEntropyBits_chain`,
  `Papers.arxiv_2404_12565.condRenyiEntropyBits_two_eq`.
- `Papers.arxiv_2404_12565.featureCoincidenceEntropy`,
  `Papers.arxiv_2404_12565.featureCondCoincidenceEntropy`,
  `Papers.arxiv_2404_12565.featureRenyiEntropy_chain`,
  `Papers.arxiv_2404_12565.featureCoincidenceEntropy_chain`,
  `Papers.arxiv_2404_12565.featureRelevancy`,
  `Papers.arxiv_2404_12565.featureCondMutualInfo`,
  `Papers.arxiv_2404_12565.featureInteractionInfo`.
- `Papers.arxiv_2404_12565.featureInteractionInfo_eq_cond_sub_left`,
  `Papers.arxiv_2404_12565.featureInteractionInfo_eq_cond_sub_right`,
  `Papers.arxiv_2404_12565.featureInteractionInfo_eq_cond_xy_sub_xy`,
  `Papers.arxiv_2404_12565.featureInteractionInfo_of_full_redundancy`.

## Source correspondence

In `main.tex` (`arXiv:2404.12565v1`):
- Section 1.1 (`main.tex:95-105`, Eq. 1): `featureCoincidenceProb`, `effectiveSpeciesCount`,
  `featureCoincidenceProb_mul_effectiveSpeciesCount`.
- Section 1.2 & Appendix A (`main.tex:106-126`, `main.tex:347-371`, Eqs. 3–4, A1–A5):
  `renyiEntropyBits`, `renyiEntropyBits_two_eq`, `renyiEntropyBits_zero_eq`, `renyiEscortWeight`,
  `renyiEscortWeight_two_eq`, `sum_renyiEscortWeight`, `condRenyiEntropyBits`,
  `condRenyiEntropyBits_two_eq`, `renyiEntropyBits_chain`, `featureRenyiEntropy_chain`,
  `featureCoincidenceEntropy`.
- Section 1.3 & Appendix A (`main.tex:127-155`, `main.tex:372-393`, Eqs. 5–9, A6–A10):
  `featureCondCoincidenceProb`, `featureCondCoincidenceEntropy`, `featureRelevancy`,
  `featureRelevancy_eq_sub_cond_entropy`, `featureRelevancy_symm`,
  `featureCoincidenceEntropy_chain`, `featureCondCoincidenceProb_bayes`.
- Section 1.4 & Appendix B (`main.tex:156-172`, `main.tex:394-415`, Eqs. 10–11, B1–B5):
  `featureCondMutualInfo`, `featureInteractionInfo`,
  `featureInteractionInfo_eq_cond_sub_left`, `featureInteractionInfo_eq_cond_sub_right`,
  `featureInteractionInfo_eq_cond_xy_sub_xy`, `featureCondMutualInfo_eq_add_interaction`,
  `featureInteractionInfo_of_full_redundancy`.

## Formalization Notes

For general Rényi order $\alpha \neq 1$, `renyiEntropyBits` and `renyiEscortWeight` explicitly
restrict their sums to the distribution's support (`p x ≠ 0`) rather than summing `(p x).toReal ^ α`
over zero-probability outcomes; this matches Hartley entropy $\log_2 |\mathrm{supp}(p)|$ at
$\alpha = 0$ and avoids `0 ^ α` totalizations for $\alpha \le 0$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal
open InformationTheory

namespace Papers.arxiv_2404_12565

section GeneralRenyi

variable {X Y : Type*}

private lemma tsum_rpow_toReal_pos [Finite X] (α : ℝ) (p : PMF X) :
    0 < ∑' x, if p x = 0 then 0 else (p x).toReal ^ α := by
  have := Fintype.ofFinite X
  rw [tsum_fintype]
  obtain ⟨x₀, hx₀⟩ := p.support_nonempty
  have hx₀' : p x₀ ≠ 0 := hx₀
  have hpos₀ : 0 < (p x₀).toReal := ENNReal.toReal_pos hx₀' (p.apply_ne_top x₀)
  have hterm : ∀ x : X, 0 ≤ if p x = 0 then 0 else (p x).toReal ^ α := fun x ↦ by
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg ENNReal.toReal_nonneg α
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun x _ ↦ hterm x) (Finset.mem_univ x₀))
  simp [hx₀', Real.rpow_pos_of_pos hpos₀ α]

/-- Support-restricted Rényi entropy of order $\alpha \neq 1$ in bits,
$H_\alpha[P(X)] = \frac{1}{1 - \alpha} \log_2 \sum_{x \in \mathrm{supp}(P)} P(x)^\alpha$
(Eq. 3). Summing only over `p x ≠ 0` avoids `0 ^ α` totalizations for `α ≤ 0` and agrees with
Hartley entropy $\log_2 |\mathrm{supp}(P)|$ at $\alpha = 0$. -/
@[expose] def renyiEntropyBits (α : ℝ) (p : PMF X) : ℝ :=
  (1 / (1 - α)) * Real.logb 2 (∑' x, if p x = 0 then 0 else (p x).toReal ^ α)

/-- Definitional unfolding of `renyiEntropyBits α p`. -/
lemma renyiEntropyBits_def (α : ℝ) (p : PMF X) :
    renyiEntropyBits α p =
      (1 / (1 - α)) * Real.logb 2 (∑' x, if p x = 0 then 0 else (p x).toReal ^ α) := rfl

/-- At order $\alpha = 2$, `renyiEntropyBits 2 p` coincides with `pmfCoincidenceEntropy p`
(Eq. 4). -/
theorem renyiEntropyBits_two_eq (p : PMF X) :
    renyiEntropyBits 2 p = pmfCoincidenceEntropy p := by
  rw [renyiEntropyBits_def, pmfCoincidenceEntropy_def, pmfCoincidenceProb_def]
  have hsum : (∑' x, if p x = 0 then 0 else (p x).toReal ^ (2 : ℝ)) =
      ∑' x, (p x).toReal ^ (2 : ℕ) := by
    refine tsum_congr fun x ↦ ?_
    split_ifs with hx
    · simp [hx]
    · exact Real.rpow_two (p x).toReal
  rw [hsum]
  norm_num

/-- At order $\alpha = 0$, `renyiEntropyBits 0 p` equals the Hartley entropy
$\log_2 |\mathrm{supp}(p)|$ in bits. -/
theorem renyiEntropyBits_zero_eq [Finite X] (p : PMF X) :
    renyiEntropyBits 0 p = Real.logb 2 p.support.ncard := by
  classical
  have := Fintype.ofFinite X
  rw [renyiEntropyBits_def, sub_zero, div_one, one_mul, tsum_fintype]
  have hsum : (∑ x : X, if p x = 0 then (0 : ℝ) else (p x).toReal ^ (0 : ℝ)) =
      (p.support.ncard : ℝ) := by
    have hpt : ∀ x : X, (if p x = 0 then (0 : ℝ) else (p x).toReal ^ (0 : ℝ)) =
        if x ∈ p.support then (1 : ℝ) else 0 := fun x ↦ by
      by_cases hx : p x = 0
      · simp [hx]
      · simp [hx, PMF.mem_support_iff]
    simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  rw [hsum]

/-- A point mass `PMF.pure a` has zero Rényi entropy for any order $\alpha$. -/
theorem renyiEntropyBits_pure (α : ℝ) (a : X) :
    renyiEntropyBits α (PMF.pure a) = 0 := by
  rw [renyiEntropyBits_def, tsum_eq_single a]
  · simp
  · intro x hx
    simp [hx]

/-- Support-restricted generalized Rényi escort weighting factor
$\rho_\alpha(y) = P(y)^\alpha / \sum_{y' \in \mathrm{supp}(P)} P(y')^\alpha$ for
$y \in \mathrm{supp}(P)$ and $0$ otherwise (Eq. A2). -/
@[expose] def renyiEscortWeight (α : ℝ) (p : PMF Y) (y : Y) : ℝ :=
  (if p y = 0 then 0 else (p y).toReal ^ α) /
    ∑' y', if p y' = 0 then 0 else (p y').toReal ^ α

/-- Definitional unfolding of `renyiEscortWeight α p y`. -/
lemma renyiEscortWeight_def (α : ℝ) (p : PMF Y) (y : Y) :
    renyiEscortWeight α p y =
      (if p y = 0 then 0 else (p y).toReal ^ α) /
        ∑' y', if p y' = 0 then 0 else (p y').toReal ^ α := rfl

/-- Zero-probability outcomes receive zero escort weight for every order $\alpha$. -/
theorem renyiEscortWeight_apply_eq_zero {α : ℝ} {p : PMF Y} {y : Y} (hy : p y = 0) :
    renyiEscortWeight α p y = 0 := by
  simp [renyiEscortWeight_def, hy]

/-- Generalized Rényi escort weights are nonnegative. -/
theorem renyiEscortWeight_nonneg (α : ℝ) (p : PMF Y) (y : Y) :
    0 ≤ renyiEscortWeight α p y := by
  have hterm : ∀ y' : Y, 0 ≤ if p y' = 0 then 0 else (p y').toReal ^ α := fun y' ↦ by
    split_ifs
    · exact le_rfl
    · exact Real.rpow_nonneg ENNReal.toReal_nonneg α
  exact div_nonneg (hterm y) (tsum_nonneg hterm)

/-- On a finite type, generalized Rényi escort weights $\rho_\alpha(y)$ sum to `1`. -/
theorem sum_renyiEscortWeight [Fintype Y] (α : ℝ) (p : PMF Y) :
    ∑ y : Y, renyiEscortWeight α p y = 1 := by
  have hpos : (∑' y', if p y' = 0 then 0 else (p y').toReal ^ α) ≠ 0 :=
    (tsum_rpow_toReal_pos α p).ne'
  have hsum : (∑ y : Y, if p y = 0 then 0 else (p y).toReal ^ α) =
      ∑' y', if p y' = 0 then 0 else (p y').toReal ^ α := (tsum_fintype _).symm
  simp only [renyiEscortWeight_def, ← Finset.sum_div]
  rw [hsum, div_self hpos]

/-- At order $\alpha = 2$, `renyiEscortWeight 2 p y` equals `renyiTwoWeight p y` (Eq. 7). -/
theorem renyiEscortWeight_two_eq (p : PMF Y) (y : Y) :
    renyiEscortWeight 2 p y = renyiTwoWeight p y := by
  rw [renyiEscortWeight_def, renyiTwoWeight_def, pmfCoincidenceProb_def]
  have hpt : ∀ y' : Y, (if p y' = 0 then 0 else (p y').toReal ^ (2 : ℝ)) =
      (p y').toReal ^ (2 : ℕ) := fun y' ↦ by
    split_ifs with hy'
    · simp [hy']
    · exact Real.rpow_two (p y').toReal
  have hsum : (∑' y', if p y' = 0 then 0 else (p y').toReal ^ (2 : ℝ)) =
      ∑' y', (p y').toReal ^ (2 : ℕ) := tsum_congr hpt
  rw [hpt y, hsum]

/-- Support-restricted Jizba–Arimitsu / Ilić–Stanković conditional Rényi entropy of order
$\alpha \neq 1$ in bits with exponential link $f(x) = 2^{(1 - \alpha)x}$ (Eqs. A1–A3). -/
@[expose] def condRenyiEntropyBits (α : ℝ) (pY : PMF Y) (pXgY : Y → PMF X) : ℝ :=
  (1 / (1 - α)) *
    Real.logb 2 (∑' y, renyiEscortWeight α pY y * (2 : ℝ) ^ ((1 - α) * renyiEntropyBits α (pXgY y)))

/-- Definitional unfolding of `condRenyiEntropyBits α pY pXgY`. -/
lemma condRenyiEntropyBits_def (α : ℝ) (pY : PMF Y) (pXgY : Y → PMF X) :
    condRenyiEntropyBits α pY pXgY =
      (1 / (1 - α)) *
        Real.logb 2
          (∑' y, renyiEscortWeight α pY y * (2 : ℝ) ^ ((1 - α) * renyiEntropyBits α (pXgY y))) :=
  rfl

/-- Specialization of `condRenyiEntropyBits` at $\alpha = 2$ recovers
`pmfCondCoincidenceEntropy pY pXgY` (Eqs. A6–A8). -/
theorem condRenyiEntropyBits_two_eq [Finite X] (pY : PMF Y) (pXgY : Y → PMF X) :
    condRenyiEntropyBits 2 pY pXgY = pmfCondCoincidenceEntropy pY pXgY := by
  rw [condRenyiEntropyBits_def, pmfCondCoincidenceEntropy_def, pmfCondCoincidenceProb_def]
  have hterm : ∀ y : Y,
      renyiEscortWeight 2 pY y * (2 : ℝ) ^ ((1 - (2 : ℝ)) * renyiEntropyBits 2 (pXgY y)) =
      renyiTwoWeight pY y * pmfCoincidenceProb (pXgY y) := by
    intro y
    rw [renyiEscortWeight_two_eq, renyiEntropyBits_two_eq, pmfCoincidenceEntropy_def]
    have hexp : (1 - (2 : ℝ)) * (-Real.logb 2 (pmfCoincidenceProb (pXgY y))) =
        Real.logb 2 (pmfCoincidenceProb (pXgY y)) := by ring
    rw [hexp, Real.rpow_logb (by norm_num) (by norm_num) (pmfCoincidenceProb_pos (pXgY y))]
  simp_rw [hterm]
  norm_num

/-- General-order additive chain rule for support-restricted Jizba–Arimitsu conditional Rényi
entropy $H_\alpha[P(X, Y)] = H_\alpha[P(X)] + H_\alpha[P(Y \mid X)]$ for all $\alpha \neq 1$
(Appendix A, Eq. A4). -/
theorem renyiEntropyBits_chain [Finite X] [Finite Y] (α : ℝ) (hα : α ≠ 1)
    (p : PMF (X × Y)) (pYgX : X → PMF Y)
    (hcond : ∀ x y, (p (x, y)).toReal = ((p.map Prod.fst) x).toReal * (pYgX x y).toReal) :
    renyiEntropyBits α p =
      renyiEntropyBits α (p.map Prod.fst) + condRenyiEntropyBits α (p.map Prod.fst) pYgX := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have hSXY_pos : 0 < ∑' xy : X × Y, if p xy = 0 then 0 else (p xy).toReal ^ α :=
    tsum_rpow_toReal_pos α p
  have hSX_pos :
      0 < ∑' x : X, if (p.map Prod.fst) x = 0 then 0 else ((p.map Prod.fst) x).toReal ^ α :=
    tsum_rpow_toReal_pos α (p.map Prod.fst)
  have hinner : ∀ x : X,
      renyiEscortWeight α (p.map Prod.fst) x *
          (2 : ℝ) ^ ((1 - α) * renyiEntropyBits α (pYgX x)) =
        (∑ y : Y, if p (x, y) = 0 then 0 else (p (x, y)).toReal ^ α) /
          ∑' x', if (p.map Prod.fst) x' = 0 then 0 else ((p.map Prod.fst) x').toReal ^ α := by
    intro x
    have hSy_pos : 0 < ∑' y : Y, if pYgX x y = 0 then 0 else (pYgX x y).toReal ^ α :=
      tsum_rpow_toReal_pos α (pYgX x)
    have hexp : (1 - α) * renyiEntropyBits α (pYgX x) =
        Real.logb 2 (∑' y : Y, if pYgX x y = 0 then 0 else (pYgX x y).toReal ^ α) := by
      rw [renyiEntropyBits_def, ← mul_assoc, mul_one_div_cancel h1α, one_mul]
    rw [hexp, Real.rpow_logb (by norm_num) (by norm_num) hSy_pos, renyiEscortWeight_def,
      div_mul_eq_mul_div]
    congr 1
    rw [tsum_fintype]
    by_cases hx : (p.map Prod.fst) x = 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), zero_mul]
      symm
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      have hreal : (p (x, y)).toReal = 0 := by
        rw [hcond x y, hx, ENNReal.toReal_zero, zero_mul]
      have hzero : p (x, y) = 0 :=
        (ENNReal.toReal_eq_zero_iff (p (x, y))).1 hreal |>.resolve_right (p.apply_ne_top _)
      simp [hzero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx), Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : pYgX x y = 0
      · have hreal : (p (x, y)).toReal = 0 := by
          rw [hcond x y, hy, ENNReal.toReal_zero, mul_zero]
        have hzero : p (x, y) = 0 :=
          (ENNReal.toReal_eq_zero_iff (p (x, y))).1 hreal |>.resolve_right (p.apply_ne_top _)
        simp [hy, hzero]
      · have hxpos : 0 < ((p.map Prod.fst) x).toReal :=
          ENNReal.toReal_pos hx ((p.map Prod.fst).apply_ne_top x)
        have hypos : 0 < (pYgX x y).toReal :=
          ENNReal.toReal_pos hy ((pYgX x).apply_ne_top y)
        have hxypos : 0 < (p (x, y)).toReal := by
          rw [hcond x y]
          exact mul_pos hxpos hypos
        have hxy : p (x, y) ≠ 0 := by
          intro h0
          rw [h0, ENNReal.toReal_zero] at hxypos
          exact lt_irrefl 0 hxypos
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hy),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hxy),
          hcond x y, Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg]
  have hsum :
      (∑' x : X, renyiEscortWeight α (p.map Prod.fst) x *
          (2 : ℝ) ^ ((1 - α) * renyiEntropyBits α (pYgX x))) =
        (∑' xy : X × Y, if p xy = 0 then 0 else (p xy).toReal ^ α) /
          ∑' x' : X, if (p.map Prod.fst) x' = 0 then 0 else ((p.map Prod.fst) x').toReal ^ α := by
    rw [tsum_fintype]
    simp_rw [hinner, ← Finset.sum_div, tsum_fintype, Fintype.sum_prod_type]
  rw [condRenyiEntropyBits_def, hsum, Real.logb_div hSXY_pos.ne' hSX_pos.ne',
    renyiEntropyBits_def, renyiEntropyBits_def]
  ring

/-- Symmetric general-order additive chain rule
$H_\alpha[P(X, Y)] = H_\alpha[P(Y)] + H_\alpha[P(X \mid Y)]$ for all $\alpha \neq 1$
(Appendix A, Eq. A4). -/
theorem renyiEntropyBits_chain_right [Finite X] [Finite Y] (α : ℝ) (hα : α ≠ 1)
    (p : PMF (X × Y)) (pXgY : Y → PMF X)
    (hcond : ∀ x y, (p (x, y)).toReal = ((p.map Prod.snd) y).toReal * (pXgY y x).toReal) :
    renyiEntropyBits α p =
      renyiEntropyBits α (p.map Prod.snd) + condRenyiEntropyBits α (p.map Prod.snd) pXgY := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  have hmap : ∀ y x, (p.map Prod.swap) (y, x) = p (x, y) := fun y x ↦ by
    rw [PMF.map_apply, tsum_eq_single (x, y)]
    · simp
    · intro z hz
      have hne : (y, x) ≠ z.swap := fun h ↦
        hz (Prod.ext (Prod.mk.inj h).2.symm (Prod.mk.inj h).1.symm)
      simp [hne]
  have hswap : renyiEntropyBits α p = renyiEntropyBits α (p.map Prod.swap) := by
    rw [renyiEntropyBits_def, renyiEntropyBits_def]
    congr 2
    rw [tsum_fintype, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_prod_type]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hmap y x]
  have hfst : (p.map Prod.swap).map Prod.fst = p.map Prod.snd := by
    rw [PMF.map_comp]; rfl
  have hchain := renyiEntropyBits_chain α hα (p.map Prod.swap) pXgY fun y x ↦ by
    rw [hfst, hmap y x]
    exact hcond x y
  rw [hfst] at hchain
  exact hswap.trans hchain

/-- Non-collapse witness for general-order Rényi entropy and additivity on `Bool × Bool`:
for any $\alpha \neq 1$, uniform `Bool` has $H_\alpha = 1$ bit and uniform `Bool × Bool` satisfies
$H_\alpha = 2 = 1 + 1$. -/
theorem renyiEntropyBits_uniform_bool_witness (α : ℝ) (hα : α ≠ 1) :
    let uB : PMF Bool :=
      PMF.ofFintype (Function.const Bool (2 : ℝ≥0∞)⁻¹) (by
        simp only [Fintype.sum_bool, Function.const_apply]
        exact ENNReal.inv_two_add_inv_two)
    let uBB : PMF (Bool × Bool) := uB.prod uB
    renyiEntropyBits α uB = 1 ∧
      condRenyiEntropyBits α (uBB.map Prod.fst) (fun _ ↦ uB) = 1 ∧
      renyiEntropyBits α uBB = 2 := by
  intro uB uBB
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα.symm
  have huB_ne : ∀ b : Bool, uB b ≠ 0 := fun b ↦ by
    simp [uB]
  have huB : ∀ b : Bool, (uB b).toReal = (2 : ℝ)⁻¹ := fun b ↦ by
    simp [uB]
  have hsumB :
      (∑' b : Bool, if uB b = 0 then 0 else (uB b).toReal ^ α) = 2 * (2 : ℝ)⁻¹ ^ α := by
    rw [tsum_fintype, Fintype.sum_bool]
    simp [huB_ne true, huB_ne false, huB true, huB false, two_mul]
  have hEntB : renyiEntropyBits α uB = 1 := by
    rw [renyiEntropyBits_def, hsumB, Real.logb_mul (by norm_num)
        (Real.rpow_pos_of_pos (by norm_num) α).ne',
      Real.logb_self_eq_one (by norm_num), Real.inv_rpow (by norm_num),
      Real.logb_inv, Real.logb_rpow (by norm_num) (by norm_num)]
    have : 1 + -α = 1 - α := by ring
    rw [this, one_div_mul_cancel h1α]
  have huBB_ne : ∀ z : Bool × Bool, uBB z ≠ 0 := fun z ↦ by
    simp [uBB, uB, PMF.prod_apply]
  have huBB : ∀ z : Bool × Bool, (uBB z).toReal = (2 : ℝ) ^ (-2 : ℝ) := fun z ↦ by
    simp [uBB, uB, PMF.prod_apply]
    norm_num
  have hfst : uBB.map Prod.fst = uB := by
    ext b
    have hs : (uBB.map Prod.fst) b = 2 * ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) := by
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
      cases b <;> simp [uBB, uB, PMF.prod_apply]
    rw [hs, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rfl
  have hcond : ∀ x y, (uBB (x, y)).toReal = ((uBB.map Prod.fst) x).toReal * (uB y).toReal := by
    intro x y
    rw [hfst, PMF.prod_apply, ENNReal.toReal_mul]
  have hsumBB :
      (∑' z : Bool × Bool, if uBB z = 0 then 0 else (uBB z).toReal ^ α) =
        4 * ((2 : ℝ) ^ (-2 : ℝ)) ^ α := by
    rw [tsum_fintype]
    have hpt : ∀ z : Bool × Bool,
        (if uBB z = 0 then 0 else (uBB z).toReal ^ α) = ((2 : ℝ) ^ (-2 : ℝ)) ^ α := fun z ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (huBB_ne z)), huBB z]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
      nsmul_eq_mul]
    norm_num
  have hEntBB : renyiEntropyBits α uBB = 2 := by
    rw [renyiEntropyBits_def, hsumBB, Real.logb_mul (by norm_num)
        (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (by norm_num) _) α).ne',
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num),
      ← Real.rpow_mul (by norm_num), Real.logb_rpow (by norm_num) (by norm_num)]
    have : (2 : ℝ) + -2 * α = 2 * (1 - α) := by ring
    rw [this, one_div, mul_comm, mul_assoc, mul_inv_cancel₀ h1α, mul_one]
  have hchain := renyiEntropyBits_chain α hα uBB (fun _ ↦ uB) hcond
  rw [hfst, hEntB, hEntBB] at hchain
  refine ⟨hEntB, ?_, hEntBB⟩
  rw [hfst]
  linarith

/-- Support-restriction witness at $\alpha = 0$ with zero-probability outcomes and on `ℕ`:
a distribution on `Fin 3` supported on `{0, 1}` has Hartley entropy `1` bit (not `log_2 3`)
and escort weight `0` on `2`; a two-point distribution on `ℕ` has Hartley entropy `1` bit;
and a correlated `Bool × Fin 3` distribution satisfies the `α = 0` chain rule `1 = 1 + 0`. -/
theorem renyiEntropyBits_zero_support_witness :
    let uB : PMF Bool :=
      PMF.ofFintype (Function.const Bool (2 : ℝ≥0∞)⁻¹) (by
        simp only [Fintype.sum_bool, Function.const_apply]
        exact ENNReal.inv_two_add_inv_two)
    let p3 : PMF (Fin 3) :=
      PMF.ofFintype (fun i : Fin 3 ↦ if i.val < 2 then (2 : ℝ≥0∞)⁻¹ else 0) (by
        rw [Fin.sum_univ_three]
        simp [ENNReal.inv_two_add_inv_two])
    let u2 : PMF ℕ := uB.map (fun b : Bool ↦ if b then (0 : ℕ) else 1)
    let q : PMF (Bool × Fin 3) :=
      PMF.ofFintype (fun z : Bool × Fin 3 ↦
        if z = (true, 0) ∨ z = (false, 1) then (2 : ℝ≥0∞)⁻¹ else 0) (by
        rw [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_three, Fin.sum_univ_three]
        simp [ENNReal.inv_two_add_inv_two])
    let qYgX : Bool → PMF (Fin 3) := fun b ↦ if b then PMF.pure 0 else PMF.pure 1
    renyiEntropyBits 0 p3 = 1 ∧
      renyiEscortWeight 0 p3 2 = 0 ∧
      renyiEntropyBits 0 u2 = 1 ∧
      renyiEntropyBits 0 q = 1 ∧
      renyiEntropyBits 0 (q.map Prod.fst) = 1 ∧
      condRenyiEntropyBits 0 (q.map Prod.fst) qYgX = 0 := by
  intro uB p3 u2 q qYgX
  have hp3_0 : p3 0 = (2 : ℝ≥0∞)⁻¹ := by simp [p3]
  have hp3_1 : p3 1 = (2 : ℝ≥0∞)⁻¹ := by simp [p3]
  have hp3_2 : p3 2 = 0 := by simp [p3]
  have hp3_ent : renyiEntropyBits 0 p3 = 1 := by
    rw [renyiEntropyBits_def, sub_zero, div_one, one_mul, tsum_fintype, Fin.sum_univ_three]
    simp [hp3_0, hp3_1, hp3_2]
    norm_num
  have hp3_w2 : renyiEscortWeight 0 p3 2 = 0 := renyiEscortWeight_apply_eq_zero hp3_2
  have hu2_apply : ∀ n : ℕ, u2 n = if n = 0 ∨ n = 1 then (2 : ℝ≥0∞)⁻¹ else 0 := by
    intro n
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
    rcases n with _ | _ | n <;> simp [uB]
  have hu2_ent : renyiEntropyBits 0 u2 = 1 := by
    rw [renyiEntropyBits_def, sub_zero, div_one, one_mul]
    have hsum : (∑' n : ℕ, if u2 n = 0 then (0 : ℝ) else (u2 n).toReal ^ (0 : ℝ)) = 2 := by
      have hfin : ∀ n ∉ ({0, 1} : Finset ℕ),
          (if u2 n = 0 then (0 : ℝ) else (u2 n).toReal ^ (0 : ℝ)) = 0 := by
        intro n hn
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        rw [hu2_apply n]
        simp [hn.1, hn.2]
      rw [tsum_eq_sum hfin, Finset.sum_pair (by omega)]
      simp [hu2_apply 0, hu2_apply 1]
      norm_num
    rw [hsum, Real.logb_self_eq_one (by norm_num)]
  have hq_ent : renyiEntropyBits 0 q = 1 := by
    rw [renyiEntropyBits_def, sub_zero, div_one, one_mul, tsum_fintype, Fintype.sum_prod_type,
      Fintype.sum_bool, Fin.sum_univ_three, Fin.sum_univ_three]
    simp [q]
    norm_num
  have hq_fst : ∀ b : Bool, (q.map Prod.fst) b = (2 : ℝ≥0∞)⁻¹ := by
    intro b
    rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool,
      Fin.sum_univ_three, Fin.sum_univ_three]
    cases b <;> simp [q]
  have hq_fst_ent : renyiEntropyBits 0 (q.map Prod.fst) = 1 := by
    rw [renyiEntropyBits_def, sub_zero, div_one, one_mul, tsum_fintype, Fintype.sum_bool]
    simp [hq_fst true, hq_fst false]
    norm_num
  have hq_cond : condRenyiEntropyBits 0 (q.map Prod.fst) qYgX = 0 := by
    have hq_cond_rel : ∀ x y,
        (q (x, y)).toReal = ((q.map Prod.fst) x).toReal * (qYgX x y).toReal := by
      intro x y
      rw [hq_fst x]
      fin_cases x <;> fin_cases y <;> simp [q, qYgX]
    have hchain := renyiEntropyBits_chain 0 (by norm_num) q qYgX hq_cond_rel
    linarith
  exact ⟨hp3_ent, hp3_w2, hu2_ent, hq_ent, hq_fst_ent, hq_cond⟩

end GeneralRenyi

section FeatureInformation

variable {Ω α β γ : Type*}

/-- Coincidence probability $p_C[P(X)]$ of a discrete feature random variable
$X : \Omega \to \alpha$ under repertoire distribution $P : \mathrm{PMF}\ \Omega$ (Eq. 1). -/
@[expose] def featureCoincidenceProb (P : PMF Ω) (X : Ω → α) : ℝ :=
  pmfCoincidenceProb (P.map X)

/-- Definitional unfolding of `featureCoincidenceProb P X`. -/
lemma featureCoincidenceProb_def (P : PMF Ω) (X : Ω → α) :
    featureCoincidenceProb P X = pmfCoincidenceProb (P.map X) := rfl

/-- Simpson's effective number of distinct feature categories $D(X) = 1 / p_C[P(X)]$
(Section 1.1). -/
@[expose] def effectiveSpeciesCount (P : PMF Ω) (X : Ω → α) : ℝ :=
  1 / featureCoincidenceProb P X

/-- Definitional unfolding of `effectiveSpeciesCount P X`. -/
lemma effectiveSpeciesCount_def (P : PMF Ω) (X : Ω → α) :
    effectiveSpeciesCount P X = 1 / featureCoincidenceProb P X := rfl

/-- Product identity $p_C[P(X)] \cdot D(X) = 1$ on finite feature spaces. -/
theorem featureCoincidenceProb_mul_effectiveSpeciesCount [Finite α] (P : PMF Ω) (X : Ω → α) :
    featureCoincidenceProb P X * effectiveSpeciesCount P X = 1 := by
  rw [effectiveSpeciesCount_def, featureCoincidenceProb_def]
  exact mul_one_div_cancel (pmfCoincidenceProb_pos (P.map X)).ne'

/-- Coincidence entropy $H_2[P(X)] = -\log_2 p_C[P(X)]$ of a feature $X$ (Eq. 4). -/
@[expose] def featureCoincidenceEntropy (P : PMF Ω) (X : Ω → α) : ℝ :=
  pmfCoincidenceEntropy (P.map X)

/-- Definitional unfolding of `featureCoincidenceEntropy P X`. -/
lemma featureCoincidenceEntropy_def (P : PMF Ω) (X : Ω → α) :
    featureCoincidenceEntropy P X = pmfCoincidenceEntropy (P.map X) := rfl

/-- Conditional coincidence probability $p_C[P(X \mid Y)]$ given a conditional kernel
`pXgY : β → PMF α` (Eq. 6). -/
@[expose] def featureCondCoincidenceProb (P : PMF Ω) (Y : Ω → β) (pXgY : β → PMF α) : ℝ :=
  pmfCondCoincidenceProb (P.map Y) pXgY

/-- Definitional unfolding of `featureCondCoincidenceProb P Y pXgY`. -/
lemma featureCondCoincidenceProb_def (P : PMF Ω) (Y : Ω → β) (pXgY : β → PMF α) :
    featureCondCoincidenceProb P Y pXgY = pmfCondCoincidenceProb (P.map Y) pXgY := rfl

/-- Conditional coincidence entropy $H_2[P(X \mid Y)] = -\log_2 p_C[P(X \mid Y)]$ (Eq. 5). -/
@[expose] def featureCondCoincidenceEntropy (P : PMF Ω) (Y : Ω → β) (pXgY : β → PMF α) : ℝ :=
  pmfCondCoincidenceEntropy (P.map Y) pXgY

/-- Definitional unfolding of `featureCondCoincidenceEntropy P Y pXgY`. -/
lemma featureCondCoincidenceEntropy_def (P : PMF Ω) (Y : Ω → β) (pXgY : β → PMF α) :
    featureCondCoincidenceEntropy P Y pXgY = pmfCondCoincidenceEntropy (P.map Y) pXgY := rfl

/-- General-order additive chain rule for joint feature Rényi entropy
$H_r[P(X, Y)] = H_r[P(X)] + H_r[P(Y \mid X)]$ for any $r \neq 1$ (Appendix A, Eq. A4). -/
theorem featureRenyiEntropy_chain [Finite α] [Finite β] (P : PMF Ω) (r : ℝ) (hr : r ≠ 1)
    (X : Ω → α) (Y : Ω → β) (pYgX : α → PMF β)
    (hcond : ∀ x y,
      ((P.map (fun ω ↦ (X ω, Y ω))) (x, y)).toReal =
        ((P.map X) x).toReal * (pYgX x y).toReal) :
    renyiEntropyBits r (P.map (fun ω ↦ (X ω, Y ω))) =
      renyiEntropyBits r (P.map X) + condRenyiEntropyBits r (P.map X) pYgX := by
  have hfst : (P.map (fun ω ↦ (X ω, Y ω))).map Prod.fst = P.map X := by
    rw [PMF.map_comp]; rfl
  rw [← hfst]
  exact renyiEntropyBits_chain r hr (P.map (fun ω ↦ (X ω, Y ω))) pYgX fun x y ↦ by
    rw [hfst]; exact hcond x y

/-- Symmetric general-order additive chain rule for joint feature Rényi entropy
$H_r[P(X, Y)] = H_r[P(Y)] + H_r[P(X \mid Y)]$ for any $r \neq 1$ (Appendix A, Eq. A4). -/
theorem featureRenyiEntropy_chain_snd [Finite α] [Finite β] (P : PMF Ω) (r : ℝ) (hr : r ≠ 1)
    (X : Ω → α) (Y : Ω → β) (pXgY : β → PMF α)
    (hcond : ∀ x y,
      ((P.map (fun ω ↦ (X ω, Y ω))) (x, y)).toReal =
        ((P.map Y) y).toReal * (pXgY y x).toReal) :
    renyiEntropyBits r (P.map (fun ω ↦ (X ω, Y ω))) =
      renyiEntropyBits r (P.map Y) + condRenyiEntropyBits r (P.map Y) pXgY := by
  have hsnd : (P.map (fun ω ↦ (X ω, Y ω))).map Prod.snd = P.map Y := by
    rw [PMF.map_comp]; rfl
  rw [← hsnd]
  exact renyiEntropyBits_chain_right r hr (P.map (fun ω ↦ (X ω, Y ω))) pXgY fun x y ↦ by
    rw [hsnd]; exact hcond x y

/-- Additive chain rule for joint feature coincidence entropy
$H_2[P(X, Y)] = H_2[P(Y)] + H_2[P(X \mid Y)]$ (Section 1.3 & Eq. A4). -/
theorem featureCoincidenceEntropy_chain [Finite α] [Finite β] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (pXgY : β → PMF α)
    (hcond : ∀ x y,
      ((P.map (fun ω ↦ (X ω, Y ω))) (x, y)).toReal =
        ((P.map Y) y).toReal * (pXgY y x).toReal) :
    featureCoincidenceEntropy P (fun ω ↦ (X ω, Y ω)) =
      featureCoincidenceEntropy P Y + featureCondCoincidenceEntropy P Y pXgY := by
  have hfst : (P.map (fun ω ↦ (X ω, Y ω))).map Prod.snd = P.map Y := by
    rw [PMF.map_comp]; rfl
  rw [featureCoincidenceEntropy_def, featureCoincidenceEntropy_def,
    featureCondCoincidenceEntropy_def, ← hfst]
  exact pmfCoincidenceEntropy_eq_add_cond (P.map (fun ω ↦ (X ω, Y ω))) pXgY fun x y ↦ by
    rw [hfst]; exact hcond x y

/-- Bayes' theorem for conditional feature coincidence probabilities
$p_C[P(X \mid Y)] = p_C[P(Y \mid X)] p_C[P(X)] / p_C[P(Y)]$ (Eq. A10). -/
theorem featureCondCoincidenceProb_bayes [Finite α] [Finite β] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (pXgY : β → PMF α) (pYgX : α → PMF β)
    (hx : ∀ x y,
      ((P.map (fun ω ↦ (X ω, Y ω))) (x, y)).toReal =
        ((P.map Y) y).toReal * (pXgY y x).toReal)
    (hy : ∀ x y,
      ((P.map (fun ω ↦ (X ω, Y ω))) (x, y)).toReal =
        ((P.map X) x).toReal * (pYgX x y).toReal) :
    featureCondCoincidenceProb P Y pXgY =
      featureCondCoincidenceProb P X pYgX *
        featureCoincidenceProb P X / featureCoincidenceProb P Y := by
  have hfst : (P.map (fun ω ↦ (X ω, Y ω))).map Prod.fst = P.map X := by
    rw [PMF.map_comp]; rfl
  have hsnd : (P.map (fun ω ↦ (X ω, Y ω))).map Prod.snd = P.map Y := by
    rw [PMF.map_comp]; rfl
  rw [featureCondCoincidenceProb_def, featureCondCoincidenceProb_def,
    featureCoincidenceProb_def, featureCoincidenceProb_def, ← hfst, ← hsnd]
  exact pmfCondCoincidenceProb_bayes (P.map (fun ω ↦ (X ω, Y ω))) pXgY pYgX
    (fun x y ↦ by rw [hsnd]; exact hx x y)
    (fun x y ↦ by rw [hfst]; exact hy x y)

/-- Feature relevancy (coincidence mutual information) $I_2(X, Y)$ in bits (Eq. 9). -/
@[expose] def featureRelevancy (P : PMF Ω) (X : Ω → α) (Y : Ω → β) : ℝ :=
  pmfJointCoincidenceMutualInfo (P.map (fun ω ↦ (X ω, Y ω)))

/-- Definitional unfolding of `featureRelevancy P X Y`. -/
lemma featureRelevancy_def (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    featureRelevancy P X Y = pmfJointCoincidenceMutualInfo (P.map (fun ω ↦ (X ω, Y ω))) := rfl

/-- Feature relevancy expressed via conditional coincidence entropy
$I_2(X, Y) = H_2[P(X)] - H_2[P(X \mid Y)]$ (Eq. 9). -/
theorem featureRelevancy_eq_sub_cond_entropy [Finite α] [Finite β] (P : PMF Ω)
    (X : Ω → α) (Y : Ω → β) (pXgY : β → PMF α)
    (hcond : ∀ x y,
      ((P.map (fun ω ↦ (X ω, Y ω))) (x, y)).toReal =
        ((P.map Y) y).toReal * (pXgY y x).toReal) :
    featureRelevancy P X Y =
      featureCoincidenceEntropy P X - featureCondCoincidenceEntropy P Y pXgY := by
  have hfst : (P.map (fun ω ↦ (X ω, Y ω))).map Prod.fst = P.map X := by
    rw [PMF.map_comp]; rfl
  have hsnd : (P.map (fun ω ↦ (X ω, Y ω))).map Prod.snd = P.map Y := by
    rw [PMF.map_comp]; rfl
  rw [featureRelevancy_def, featureCoincidenceEntropy_def, featureCondCoincidenceEntropy_def,
    ← hfst, ← hsnd,
    ← pmfCoincidenceMutualInfo_eq_joint _ pXgY (fun x y ↦ by rw [hsnd]; exact hcond x y)]
  exact pmfCoincidenceMutualInfo_eq_sub_entropy _ _ pXgY

/-- Symmetry of coincidence mutual information: $I_2(Y, X) = I_2(X, Y)$ (Section 1.3). -/
theorem featureRelevancy_symm (P : PMF Ω) (X : Ω → α) (Y : Ω → β) :
    featureRelevancy P Y X = featureRelevancy P X Y := by
  have hswap : P.map (fun ω ↦ (Y ω, X ω)) = (P.map (fun ω ↦ (X ω, Y ω))).map Prod.swap := by
    rw [PMF.map_comp]; rfl
  rw [featureRelevancy_def, featureRelevancy_def, hswap]
  exact pmfJointCoincidenceMutualInfo_swap _

/-- Conditional coincidence mutual information $I_2(X, \Pi \mid Y)$ in bits (Eq. 10). -/
@[expose] def featureCondMutualInfo (P : PMF Ω) (X : Ω → α) (Pi : Ω → γ) (Y : Ω → β) : ℝ :=
  pmfCondCoincidenceMutualInfo (P.map (fun ω ↦ (X ω, Pi ω, Y ω)))

/-- Definitional unfolding of `featureCondMutualInfo P X Pi Y`. -/
lemma featureCondMutualInfo_def (P : PMF Ω) (X : Ω → α) (Pi : Ω → γ) (Y : Ω → β) :
    featureCondMutualInfo P X Pi Y =
      pmfCondCoincidenceMutualInfo (P.map (fun ω ↦ (X ω, Pi ω, Y ω))) := rfl

/-- Coincidence interaction information $I_{2,\mathrm{int}}(X, Y \mid \Pi)$ in bits (Eq. 11). -/
@[expose] def featureInteractionInfo (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Pi : Ω → γ) : ℝ :=
  pmfCoincidenceInteractionInfo (P.map (fun ω ↦ (X ω, Y ω, Pi ω)))

/-- Definitional unfolding of `featureInteractionInfo P X Y Pi`. -/
lemma featureInteractionInfo_def (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Pi : Ω → γ) :
    featureInteractionInfo P X Y Pi =
      pmfCoincidenceInteractionInfo (P.map (fun ω ↦ (X ω, Y ω, Pi ω))) := rfl

/-- Interaction information expressed via conditional mutual information given $Y$:
$I_{2,\mathrm{int}}(X, Y \mid \Pi) = I_2(X, \Pi \mid Y) - I_2(X, \Pi)$ (Eq. B1). -/
theorem featureInteractionInfo_eq_cond_sub_left [Finite α] [Finite β] [Finite γ]
    (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Pi : Ω → γ) :
    featureInteractionInfo P X Y Pi =
      featureCondMutualInfo P X Pi Y - featureRelevancy P X Pi := by
  rw [featureInteractionInfo_def, featureCondMutualInfo_def, featureRelevancy_def,
    pmfCoincidenceInteractionInfo_eq_cond_sub_left]
  simp only [PMF.map_comp, Function.comp_def]

/-- Interaction information expressed via conditional mutual information given $X$:
$I_{2,\mathrm{int}}(X, Y \mid \Pi) = I_2(Y, \Pi \mid X) - I_2(Y, \Pi)$ (Eq. B2). -/
theorem featureInteractionInfo_eq_cond_sub_right [Finite α] [Finite β] [Finite γ]
    (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Pi : Ω → γ) :
    featureInteractionInfo P X Y Pi =
      featureCondMutualInfo P Y Pi X - featureRelevancy P Y Pi := by
  rw [featureInteractionInfo_def, featureCondMutualInfo_def, featureRelevancy_def,
    pmfCoincidenceInteractionInfo_eq_cond_sub_right]
  simp only [PMF.map_comp, Function.comp_def]

/-- Interaction information expressed as change in mutual information between $X$ and $Y$
when conditioned on $\Pi$:
$I_{2,\mathrm{int}}(X, Y \mid \Pi) = I_2(X, Y \mid \Pi) - I_2(X, Y)$ (Eq. B3). -/
theorem featureInteractionInfo_eq_cond_xy_sub_xy [Finite α] [Finite β] [Finite γ]
    (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Pi : Ω → γ) :
    featureInteractionInfo P X Y Pi =
      featureCondMutualInfo P X Y Pi - featureRelevancy P X Y := by
  rw [featureInteractionInfo_def, featureCondMutualInfo_def, featureRelevancy_def,
    pmfCoincidenceInteractionInfo_eq_cond_xy_sub_xy]
  simp only [PMF.map_comp, Function.comp_def]

/-- Additive decomposition of conditional mutual information
$I_2(X, \Pi \mid Y) = I_2(X, \Pi) + I_{2,\mathrm{int}}(X, Y \mid \Pi)$ (Eq. B5). -/
theorem featureCondMutualInfo_eq_add_interaction [Finite α] [Finite β] [Finite γ]
    (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Pi : Ω → γ) :
    featureCondMutualInfo P X Pi Y =
      featureRelevancy P X Pi + featureInteractionInfo P X Y Pi := by
  rw [featureInteractionInfo_eq_cond_sub_left]
  ring

/-- When $X$ is fully redundant in the context of $Y$ ($I_2(X, \Pi \mid Y) = 0$),
interaction information equals $-I_2(X, \Pi)$ (Appendix B). -/
theorem featureInteractionInfo_of_full_redundancy [Finite α] [Finite β] [Finite γ]
    (P : PMF Ω) (X : Ω → α) (Y : Ω → β) (Pi : Ω → γ)
    (hred : featureCondMutualInfo P X Pi Y = 0) :
    featureInteractionInfo P X Y Pi = -featureRelevancy P X Pi := by
  rw [featureInteractionInfo_eq_cond_sub_left, hred, zero_sub]

end FeatureInformation

end Papers.arxiv_2404_12565
