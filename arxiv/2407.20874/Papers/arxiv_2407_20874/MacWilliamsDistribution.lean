module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Zheng, Fengxia Liu, Kun Tian, "On
   the MacWilliams Theorem over Codes and Lattices", arXiv:2407.20874,
   https://arxiv.org/abs/2407.20874. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Papers.arxiv_2407_20874.MatrixFourier
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Order.Basic
import TauCeti.InformationTheory.Coding.Weight.Enumerator

/-!
# MacWilliams Distribution and the Smoothing Parameter for Linear Codes

Formalization of Section 1.2, Section 3, and the smoothing-parameter lower bound in Section 5
of Zheng–Liu–Tian (`arXiv:2407.20874`), "On the MacWilliams Theorem over Codes and Lattices".

## Main definitions

* `Papers.arxiv_2407_20874.macWilliamsCodePMF`: the MacWilliams distribution
  $p(x) = z^{w(x)} / W_C(z)$ on a linear code $C \subseteq F_q^\iota$ (`main.tex:84`).
* `Papers.arxiv_2407_20874.macWilliamsQuotientPMF`: the induced quotient distribution $D_C$
  on $F_q^\iota / C$ with probabilities $g(x) = \sum_{c \in C} z^{w(x+c)} / (1 + (q-1)z)^n$
  (`main.tex:88`).
* `Papers.arxiv_2407_20874.dualErrorSum`: the dual weight sum
  $\sum_{x \in C^\perp \setminus \{0\}} \left(\frac{1-z}{1+(q-1)z}\right)^{w(x)}$.
* `Papers.arxiv_2407_20874.smoothingParameter`: Definition 1.1 (`main.tex:97`, Eq. 1.4 / 3.1),
  $\eta_\epsilon(C) = \inf \{z \in (0, 1) \mid \mathrm{dualErrorSum}(C, z) < \epsilon\}$.

## Main results

* `Papers.arxiv_2407_20874.sum_pow_hammingNorm_eq` (`main.tex:283`):
  $\sum_{x \in F_q^n} z^{w(x)} = (1 + (q-1)z)^n$.
* `Papers.arxiv_2407_20874.macWilliamsQuotientProb_eq_fourier` (`main.tex:329`): exact Fourier
  expansion of $g(x)$ over $C^\perp$.
* `Papers.arxiv_2407_20874.proposition_3_1` (Proposition 3.1, `main.tex:293-296`): for every
  $\epsilon > 0$ and $\eta_\epsilon(C) \le z < 1$,
  $\Delta(D_C, U(F_q^n / C)) \le \frac{1}{2} \epsilon$, via
  `Cslib.Probability.PMF.instMetricSpace`.
* `Papers.arxiv_2407_20874.theorem_2` (Theorem 2, `main.tex:102`) and
  `Papers.arxiv_2407_20874.tendsto_dist_macWilliamsQuotientPMF_uniform`: statistical closeness of
  $D_C$ to the uniform distribution $U(F_q^n / C)$.
* `Papers.arxiv_2407_20874.smoothingParameter_ge_rough_bound` (Conclusion, `main.tex:596`):
  $\eta_\epsilon(C) \ge \left[\left(\frac{q^{n-k}}{1+\epsilon}\right)^{1/n} - 1\right] / (q - 1)$.
-/

public section

namespace Papers.arxiv_2407_20874

open Finset Filter Topology
open scoped NNReal Cslib.Probability.PMF

variable {ι F : Type*} [Fintype ι] [Field F] [Fintype F] [DecidableEq F]

/-! ### Sum of Weights and the MacWilliams Distributions (`main.tex:82-93, 283`) -/

/-- The identity $\sum_{x \in F_q^n} z^{w(x)} = (1 + (q - 1) z)^n$ (`main.tex:283`) in any
commutative ring `R`. -/
theorem sum_pow_hammingNorm_eq [DecidableEq ι] {R : Type*} [CommRing R] (z : R) :
    ∑ x : ι → F, z ^ hammingNorm x =
      (1 + ((Fintype.card F : R) - 1) * z) ^ Fintype.card ι := by
  have huniv := congrArg (MvPolynomial.aeval ![1, z])
    (TauCeti.weightEnumerator_univ (ι := ι) (R := F))
  rw [Set.weightEnumerator_eq_sum Set.finite_univ] at huniv
  simpa [Nat.card_eq_fintype_card, map_sum, map_mul, map_pow, map_add, map_sub] using huniv

omit [Fintype F] in
/-- For `0 ≤ z`, the weight enumerator `W_C(z)` of any linear code is at least `1`
(hence positive). -/
theorem one_le_univariateWeightEnumerator [Finite F]
    (C : TauCeti.LinearCode F ι) {z : ℝ} (hz : 0 ≤ z) :
    1 ≤ univariateWeightEnumerator C z := by
  rw [univariateWeightEnumerator_eq_sum]
  have h0 : (0 : ι → F) ∈ (C : Set (ι → F)).toFinite.toFinset := by simp
  calc
    (1 : ℝ) = z ^ hammingNorm (0 : ι → F) := by simp
    _ ≤ ∑ x ∈ (C : Set (ι → F)).toFinite.toFinset, z ^ hammingNorm x :=
      Finset.single_le_sum (fun x _ ↦ pow_nonneg hz _) h0

omit [DecidableEq F] in
/-- For `0 ≤ z`, the normalizing denominator `(1 + (q - 1) z)^n` is strictly positive. -/
theorem normFactor_pos {z : ℝ} (hz : 0 ≤ z) :
    0 < (1 + ((Fintype.card F : ℝ) - 1) * z) ^ Fintype.card ι := by
  have hq : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.one_lt_card
  have hbase : 0 < 1 + ((Fintype.card F : ℝ) - 1) * z := by nlinarith
  exact pow_pos hbase _

/-- The MacWilliams probability mass function on a linear code $C \subseteq F_q^\iota$
(`main.tex:84`): $p(x) = z^{w(x)} / W_C(z)$ for $x \in C$. -/
noncomputable def macWilliamsCodePMF (C : TauCeti.LinearCode F ι) {z : ℝ} (hz : 0 ≤ z) :
    PMF C :=
  ⟨fun x ↦ ENNReal.ofReal (z ^ hammingNorm (x : ι → F) / univariateWeightEnumerator C z), by
    classical
    let _ : Fintype C := Fintype.ofFinite C
    have hpos : 0 < univariateWeightEnumerator C z :=
      lt_of_lt_of_le zero_lt_one (one_le_univariateWeightEnumerator C hz)
    have hsum : ∑ x : C, z ^ hammingNorm (x : ι → F) / univariateWeightEnumerator C z = 1 := by
      rw [← Finset.sum_div]
      have hsub : ∑ x : C, z ^ hammingNorm (x : ι → F) = univariateWeightEnumerator C z := by
        rw [univariateWeightEnumerator_eq_sum]
        exact (Finset.sum_subtype (C : Set (ι → F)).toFinite.toFinset
          (fun _ ↦ Set.Finite.mem_toFinset _) (fun c ↦ z ^ hammingNorm c)).symm
      rw [hsub, div_self hpos.ne']
    have h1 : (∑ x : C,
        ENNReal.ofReal (z ^ hammingNorm (x : ι → F) / univariateWeightEnumerator C z)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ div_nonneg (pow_nonneg hz _) hpos.le,
        hsum, ENNReal.ofReal_one]
    rw [← h1]
    exact hasSum_fintype _⟩

/-- Pointwise evaluation of `macWilliamsCodePMF` as a real probability (`main.tex:84`). -/
theorem macWilliamsCodePMF_toReal (C : TauCeti.LinearCode F ι) {z : ℝ} (hz : 0 ≤ z) (x : C) :
    (macWilliamsCodePMF C hz x).toReal =
      z ^ hammingNorm (x : ι → F) / univariateWeightEnumerator C z := by
  have hpos : 0 < univariateWeightEnumerator C z :=
    lt_of_lt_of_le zero_lt_one (one_le_univariateWeightEnumerator C hz)
  rw [macWilliamsCodePMF]
  exact ENNReal.toReal_ofReal (div_nonneg (pow_nonneg hz _) hpos.le)

omit [Fintype F] in
/-- Sum of `z^{w(x + c)}` over `c ∈ C` depends only on the coset `x + C ∈ F_q^\iota / C`. -/
private theorem coset_weight_sum_wd [Finite F] (C : TauCeti.LinearCode F ι) (z : ℝ)
    (x y : ι → F) (hxy : x - y ∈ C) :
    ∑ c ∈ (C : Set (ι → F)).toFinite.toFinset, z ^ hammingNorm (x + c) =
      ∑ c ∈ (C : Set (ι → F)).toFinite.toFinset, z ^ hammingNorm (y + c) := by
  classical
  refine Finset.sum_bij (fun c _ ↦ (x - y) + c) ?_ ?_ ?_ ?_
  · intro c hc
    simp only [Set.Finite.mem_toFinset, SetLike.mem_coe] at hc ⊢
    exact C.add_mem hxy hc
  · intro c₁ _ c₂ _ h
    exact add_left_cancel h
  · intro c hc
    refine ⟨c - (x - y), ?_, by abel⟩
    simp only [Set.Finite.mem_toFinset, SetLike.mem_coe] at hc ⊢
    exact C.sub_mem hc hxy
  · intro c _
    congr 1
    rw [← add_assoc, add_sub_cancel]

/-- Coset weight sum $\sum_{c \in C} z^{w(x + c)}$, well-defined on the quotient space
$F_q^\iota / C$. -/
noncomputable def cosetWeightSum (C : TauCeti.LinearCode F ι) (z : ℝ)
    (q : (ι → F) ⧸ C) : ℝ :=
  Quotient.liftOn' q
    (fun x ↦ ∑ c ∈ (C : Set (ι → F)).toFinite.toFinset, z ^ hammingNorm (x + c))
    (fun a b hab ↦ by
      have hba : -a + b ∈ C := (QuotientAddGroup.leftRel_apply (s := C.toAddSubgroup)).mp hab
      have hmem : a - b ∈ C := by
        have hneg : -(-a + b) ∈ C := C.neg_mem hba
        simpa [sub_eq_add_neg, add_comm] using hneg
      exact coset_weight_sum_wd C z a b hmem)

/-- Evaluation of `cosetWeightSum` on a quotient class `Submodule.Quotient.mk x`. -/
@[simp]
theorem cosetWeightSum_mk (C : TauCeti.LinearCode F ι) (z : ℝ) (x : ι → F) :
    cosetWeightSum C z (Submodule.Quotient.mk x) =
      ∑ c ∈ (C : Set (ι → F)).toFinite.toFinset, z ^ hammingNorm (x + c) := by
  rw [cosetWeightSum]
  rfl

/-- Real-valued probability function $g(x) = \sum_{c \in C} z^{w(x+c)} / (1 + (q-1)z)^n$ of the
quotient distribution $D_C$ on $F_q^\iota / C$ (`main.tex:88, 288`). -/
noncomputable def macWilliamsQuotientProb (C : TauCeti.LinearCode F ι) (z : ℝ)
    (q : (ι → F) ⧸ C) : ℝ :=
  cosetWeightSum C z q / (1 + ((Fintype.card F : ℝ) - 1) * z) ^ Fintype.card ι

/-- Summing `cosetWeightSum C z` over all cosets in `F_q^\iota / C` recovers
$\sum_{y \in F_q^\iota} z^{w(y)} = (1 + (q-1)z)^n$. -/
theorem sum_cosetWeightSum (C : TauCeti.LinearCode F ι) [Fintype ((ι → F) ⧸ C)] (z : ℝ) :
    ∑ q : (ι → F) ⧸ C, cosetWeightSum C z q =
      (1 + ((Fintype.card F : ℝ) - 1) * z) ^ Fintype.card ι := by
  classical
  rw [← sum_pow_hammingNorm_eq (ι := ι) (F := F) z]
  rw [← Fintype.sum_fiberwise (Submodule.Quotient.mk (p := C)) (fun y ↦ z ^ hammingNorm y)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    rw [cosetWeightSum_mk]
    refine Finset.sum_bij (fun c hc ↦ ⟨x + c, ?_⟩) ?_ ?_ ?_ ?_
    · simp only [Submodule.Quotient.mk_add]
      have hc' : (Submodule.Quotient.mk c : (ι → F) ⧸ C) = 0 :=
        (Submodule.Quotient.mk_eq_zero C).mpr (by simpa using hc)
      rw [hc', add_zero]
    · intro _ _; exact Finset.mem_univ _
    · intro c₁ _ c₂ _ h
      exact add_left_cancel (congrArg Subtype.val h)
    · intro ⟨y, hy⟩ _
      have hdiff : y - x ∈ C := by
        have hq : (Submodule.Quotient.mk (y - x) : (ι → F) ⧸ C) = 0 := by
          rw [Submodule.Quotient.mk_sub, hy, sub_self]
        exact (Submodule.Quotient.mk_eq_zero C).mp hq
      refine ⟨y - x, ?_, ?_⟩
      · simpa using hdiff
      · ext; simp
    · intro c _; rfl

/-- Normalization of $g(x)$ over the quotient space (`main.tex:92`):
$\sum_{x \in F_q^n / C} g(x) = 1$. -/
theorem sum_macWilliamsQuotientProb (C : TauCeti.LinearCode F ι) [Fintype ((ι → F) ⧸ C)]
    {z : ℝ} (hz : 0 ≤ z) :
    ∑ q : (ι → F) ⧸ C, macWilliamsQuotientProb C z q = 1 := by
  simp only [macWilliamsQuotientProb, ← Finset.sum_div, sum_cosetWeightSum]
  exact div_self (normFactor_pos (ι := ι) (F := F) hz).ne'

/-- Nonnegativity of `macWilliamsQuotientProb` for `0 ≤ z`. -/
theorem macWilliamsQuotientProb_nonneg (C : TauCeti.LinearCode F ι) {z : ℝ} (hz : 0 ≤ z)
    (q : (ι → F) ⧸ C) : 0 ≤ macWilliamsQuotientProb C z q := by
  induction q using Submodule.Quotient.induction_on with
  | H x =>
    rw [macWilliamsQuotientProb, cosetWeightSum_mk]
    exact div_nonneg (Finset.sum_nonneg fun c _ ↦ pow_nonneg hz _)
      (normFactor_pos (ι := ι) (F := F) hz).le

/-- The discrete random variable $D_C$ over $F_q^\iota / C$ (`main.tex:86-93`), packaged as a
Mathlib `PMF ((ι → F) ⧸ C)`. -/
noncomputable def macWilliamsQuotientPMF (C : TauCeti.LinearCode F ι) {z : ℝ} (hz : 0 ≤ z) :
    PMF ((ι → F) ⧸ C) :=
  ⟨fun q ↦ ENNReal.ofReal (macWilliamsQuotientProb C z q), by
    classical
    let _ : Fintype ((ι → F) ⧸ C) := Fintype.ofFinite _
    have h1 : (∑ q : (ι → F) ⧸ C, ENNReal.ofReal (macWilliamsQuotientProb C z q)) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg fun q _ ↦ macWilliamsQuotientProb_nonneg C hz q,
        sum_macWilliamsQuotientProb C hz, ENNReal.ofReal_one]
    rw [← h1]
    exact hasSum_fintype _⟩

/-- Pointwise evaluation of `macWilliamsQuotientPMF` as a real probability (`main.tex:88`). -/
theorem macWilliamsQuotientPMF_toReal (C : TauCeti.LinearCode F ι) {z : ℝ} (hz : 0 ≤ z)
    (q : (ι → F) ⧸ C) :
    (macWilliamsQuotientPMF C hz q).toReal = macWilliamsQuotientProb C z q := by
  rw [macWilliamsQuotientPMF]
  exact ENNReal.toReal_ofReal (macWilliamsQuotientProb_nonneg C hz q)

omit [Fintype F] [DecidableEq F] in
/-- Cardinality identity $|F_q^\iota / C| = |C^\perp|$ used in Section 3 (`main.tex:333`). -/
theorem natCard_quotient_eq_natCard_euclideanDual [Finite F] (C : TauCeti.LinearCode F ι) :
    Nat.card ((ι → F) ⧸ C) = Nat.card C.euclideanDual := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have hlag : Nat.card ((ι → F) ⧸ C) * Nat.card C = Nat.card (ι → F) := by
    have hmul := AddSubgroup.index_mul_card C.toAddSubgroup
    rw [AddSubgroup.index] at hmul
    exact hmul
  have hdual := Submodule.natCard_mul_natCard_euclideanDual C
  have hpow : Nat.card (ι → F) = Nat.card F ^ Fintype.card ι := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Nat.card_eq_fintype_card]
  rw [hpow] at hlag
  have hcpos : 0 < Nat.card C := Nat.card_pos
  have heq : Nat.card ((ι → F) ⧸ C) * Nat.card C = Nat.card C.euclideanDual * Nat.card C := by
    rw [hlag, mul_comm, hdual]
  exact Nat.eq_of_mul_eq_mul_right hcpos heq

/-! ### Definition 1.1: The Smoothing Parameter $\eta_\epsilon(C)$ (`main.tex:95-98, 276-279`) -/

/-- The dual weight error sum
$\sum_{x \in C^\perp \setminus \{0\}} \left(\frac{1-z}{1+(q-1)z}\right)^{w(x)}$
appearing in Definition 1.1 (`main.tex:97`). -/
noncomputable def dualErrorSum (C : TauCeti.LinearCode F ι) (z : ℝ) : ℝ :=
  ∑ x ∈ (C.euclideanDual : Set (ι → F)).toFinite.toFinset.erase 0,
    ((1 - z) / (1 + ((Fintype.card F : ℝ) - 1) * z)) ^ hammingNorm x

/-- **Definition 1.1** (`main.tex:95-98`, Eq. 1.4 / 3.1): the smoothing parameter $\eta_\epsilon(C)$
of a linear code $C \subseteq F_q^\iota$, defined as the infimum of all $z \in (0, 1)$ for which
$\sum_{x \in C^\perp \setminus \{0\}} \left(\frac{1-z}{1+(q-1)z}\right)^{w(x)} < \epsilon$. -/
noncomputable def smoothingParameter (C : TauCeti.LinearCode F ι) (ε : ℝ) : ℝ :=
  sInf {z : ℝ | 0 < z ∧ z < 1 ∧ dualErrorSum C z < ε}

omit [DecidableEq F] in
/-- The Möbius transform $\phi(z) = \frac{1-z}{1+(q-1)z}$ is antitone on `[0, ∞)`. -/
private theorem mobius_antitone {z₁ z₂ : ℝ} (hz₁ : 0 ≤ z₁) (hle : z₁ ≤ z₂) :
    (1 - z₂) / (1 + ((Fintype.card F : ℝ) - 1) * z₂) ≤
      (1 - z₁) / (1 + ((Fintype.card F : ℝ) - 1) * z₁) := by
  have hq : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hd₁ : 0 < 1 + ((Fintype.card F : ℝ) - 1) * z₁ := by nlinarith
  have hd₂ : 0 < 1 + ((Fintype.card F : ℝ) - 1) * z₂ := by nlinarith
  rw [div_le_div_iff₀ hd₂ hd₁]
  nlinarith

/-- Nonnegativity of `dualErrorSum C z` on `[0, 1]`. -/
theorem dualErrorSum_nonneg (C : TauCeti.LinearCode F ι) {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    0 ≤ dualErrorSum C z := by
  have hq : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hd : 0 < 1 + ((Fintype.card F : ℝ) - 1) * z := by nlinarith
  exact Finset.sum_nonneg fun x _ ↦ pow_nonneg (div_nonneg (by linarith) hd.le) _

/-- `dualErrorSum C` is antitone on `[0, 1]`. -/
theorem dualErrorSum_antitoneOn (C : TauCeti.LinearCode F ι) :
    AntitoneOn (dualErrorSum C) (Set.Icc 0 1) := by
  intro z₁ hz₁ z₂ hz₂ hle
  have hq : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hd₂ : 0 < 1 + ((Fintype.card F : ℝ) - 1) * z₂ := by nlinarith [hz₂.1]
  have hnonneg : 0 ≤ (1 - z₂) / (1 + ((Fintype.card F : ℝ) - 1) * z₂) :=
    div_nonneg (by linarith [hz₂.2]) hd₂.le
  exact Finset.sum_le_sum fun x _ ↦
    pow_le_pow_left₀ hnonneg (mobius_antitone (F := F) hz₁.1 hle) _

/-- `dualErrorSum C` vanishes at `z = 1`. -/
@[simp]
theorem dualErrorSum_one (C : TauCeti.LinearCode F ι) : dualErrorSum C 1 = 0 := by
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hne : x ≠ 0 := Finset.ne_of_mem_erase hx
  have hw : hammingNorm x ≠ 0 := by simpa [hammingNorm_eq_zero] using hne
  simp [hw]

/-- `dualErrorSum C` is continuous on `[0, 1]`. -/
theorem continuousOn_dualErrorSum (C : TauCeti.LinearCode F ι) :
    ContinuousOn (dualErrorSum C) (Set.Icc 0 1) := by
  refine continuousOn_finsetSum _ fun x _ ↦ ContinuousOn.pow ?_ _
  refine ContinuousOn.div (continuousOn_const.sub continuousOn_id)
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun z hz ↦ ?_
  have hq : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  linarith [mul_nonneg (show (0 : ℝ) ≤ (Fintype.card F : ℝ) - 1 by linarith) hz.1]

/-- For every `ε > 0`, the defining set `{z ∈ (0, 1) | dualErrorSum C z < ε}` of the smoothing
parameter is nonempty. -/
theorem smoothingSet_nonempty (C : TauCeti.LinearCode F ι) {ε : ℝ} (hε : 0 < ε) :
    {z : ℝ | 0 < z ∧ z < 1 ∧ dualErrorSum C z < ε}.Nonempty := by
  set M : ℝ := ((C.euclideanDual : Set (ι → F)).toFinite.toFinset.erase 0).card + 1
  have hM : 0 < M := by positivity
  set z : ℝ := max (1 / 2 : ℝ) (1 - ε / (2 * M))
  have hz0 : 0 < z := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hz1 : z < 1 := max_lt (by norm_num) (by linarith [div_pos hε (mul_pos zero_lt_two hM)])
  refine ⟨z, hz0, hz1, ?_⟩
  have hq : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hd : 1 ≤ 1 + ((Fintype.card F : ℝ) - 1) * z := by nlinarith
  have hphi_nonneg : 0 ≤ (1 - z) / (1 + ((Fintype.card F : ℝ) - 1) * z) :=
    div_nonneg (by linarith) (by linarith)
  have hphi_le : (1 - z) / (1 + ((Fintype.card F : ℝ) - 1) * z) ≤ 1 - z :=
    div_le_self (by linarith) hd
  have hterm : ∀ x ∈ (C.euclideanDual : Set (ι → F)).toFinite.toFinset.erase 0,
      ((1 - z) / (1 + ((Fintype.card F : ℝ) - 1) * z)) ^ hammingNorm x ≤ 1 - z := by
    intro x hx
    have hne : x ≠ 0 := Finset.ne_of_mem_erase hx
    have hw : 1 ≤ hammingNorm x :=
      Nat.one_le_iff_ne_zero.mpr (by simpa [hammingNorm_eq_zero] using hne)
    calc
      ((1 - z) / (1 + ((Fintype.card F : ℝ) - 1) * z)) ^ hammingNorm x
          ≤ (1 - z) ^ hammingNorm x := pow_le_pow_left₀ hphi_nonneg hphi_le _
      _ ≤ (1 - z) ^ 1 := pow_le_pow_of_le_one (by linarith) (by linarith) hw
      _ = 1 - z := pow_one _
  have hsum : dualErrorSum C z ≤
      ((C.euclideanDual : Set (ι → F)).toFinite.toFinset.erase 0).card * (1 - z) := by
    calc
      dualErrorSum C z
          ≤ ∑ _x ∈ (C.euclideanDual : Set (ι → F)).toFinite.toFinset.erase 0, (1 - z) :=
        Finset.sum_le_sum hterm
      _ = _ := by simp; ring
  have h1z : 1 - z ≤ ε / (2 * M) := by
    have : 1 - ε / (2 * M) ≤ z := le_max_right _ _
    linarith
  have hcard : (((C.euclideanDual : Set (ι → F)).toFinite.toFinset.erase 0).card : ℝ) < M := by
    simp [M]
  calc
    dualErrorSum C z
        ≤ ((C.euclideanDual : Set (ι → F)).toFinite.toFinset.erase 0).card * (1 - z) := hsum
    _ ≤ M * (ε / (2 * M)) := by
      exact mul_le_mul hcard.le h1z (by linarith) hM.le
    _ = ε / 2 := by field_simp [hM.ne']
    _ < ε := by linarith

/-- The smoothing parameter is always nonnegative: `0 ≤ η_ε(C)`. -/
theorem smoothingParameter_nonneg (C : TauCeti.LinearCode F ι) (ε : ℝ) :
    0 ≤ smoothingParameter C ε :=
  Real.sInf_nonneg fun _ hz ↦ hz.1.le

/-- For `ε > 0`, the smoothing parameter is strictly less than `1`: `η_ε(C) < 1`. -/
theorem smoothingParameter_lt_one (C : TauCeti.LinearCode F ι) {ε : ℝ} (hε : 0 < ε) :
    smoothingParameter C ε < 1 := by
  obtain ⟨z, hz⟩ := smoothingSet_nonempty C hε
  have hbdd : BddBelow {z : ℝ | 0 < z ∧ z < 1 ∧ dualErrorSum C z < ε} :=
    ⟨0, fun _ h ↦ h.1.le⟩
  exact lt_of_le_of_lt (csInf_le hbdd hz) hz.2.1

/-- Upper bound on the smoothing parameter from an explicit witness `z ∈ (0, 1)` satisfying
`dualErrorSum C z < ε`. -/
theorem smoothingParameter_le_of_dualErrorSum_lt (C : TauCeti.LinearCode F ι) {ε z : ℝ}
    (hz0 : 0 < z) (hz1 : z < 1) (hsum : dualErrorSum C z < ε) :
    smoothingParameter C ε ≤ z :=
  csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hz0, hz1, hsum⟩

/-- Upper bound on `dualErrorSum C z` when every nonzero dual codeword contributes at most `B`. -/
theorem dualErrorSum_le_of_forall_le (C : TauCeti.LinearCode F ι) {z B : ℝ}
    (h : ∀ x ∈ (C.euclideanDual : Set (ι → F)).toFinite.toFinset.erase 0,
      ((1 - z) / (1 + ((Fintype.card F : ℝ) - 1) * z)) ^ hammingNorm x ≤ B) :
    dualErrorSum C z ≤ ((C.euclideanDual : Set (ι → F)).toFinite.toFinset.erase 0).card * B := by
  calc
    dualErrorSum C z
        ≤ ∑ _x ∈ (C.euclideanDual : Set (ι → F)).toFinite.toFinset.erase 0, B :=
          Finset.sum_le_sum h
    _ = ((C.euclideanDual : Set (ι → F)).toFinite.toFinset.erase 0).card * B := by simp

/-- The open strict-inequality set in Definition 1.1 (`main.tex:97`) never has a least element
(hence the canonical formalization uses `sInf` rather than `min`). -/
theorem not_exists_isLeast_smoothingSet (C : TauCeti.LinearCode F ι) (ε : ℝ) :
    ¬ ∃ z, IsLeast {w : ℝ | 0 < w ∧ w < 1 ∧ dualErrorSum C w < ε} z := by
  rintro ⟨z, ⟨hz0, hz1, hzε⟩, hmin⟩
  have hcont : ContinuousWithinAt (dualErrorSum C) (Set.Icc 0 1) z :=
    continuousOn_dualErrorSum C z ⟨hz0.le, hz1.le⟩
  have hmem : Set.Iio ε ∈ 𝓝 (dualErrorSum C z) := Iio_mem_nhds hzε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp (hcont hmem)
  set w : ℝ := max (z / 2) (z - δ / 2)
  have hw0 : 0 < w := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hwz : w < z := max_lt (by linarith) (by linarith)
  have hw1 : w < 1 := hwz.trans hz1
  have hwdist : dist w z < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have : z - δ / 2 ≤ w := le_max_right _ _
    linarith
  have hwε : dualErrorSum C w < ε := hball ⟨hwdist, ⟨hw0.le, hw1.le⟩⟩
  exact not_lt_of_ge (hmin ⟨hw0, hw1, hwε⟩) hwz

/-- Key characterization (`main.tex:344-347`): for every `ε > 0` and `η_ε(C) ≤ z < 1`,
`dualErrorSum C z ≤ ε`. -/
theorem dualErrorSum_le_of_smoothingParameter_le (C : TauCeti.LinearCode F ι) {ε z : ℝ}
    (hε : 0 < ε) (hz₁ : smoothingParameter C ε ≤ z) (hz₂ : z < 1) :
    dualErrorSum C z ≤ ε := by
  have hS : {w : ℝ | 0 < w ∧ w < 1 ∧ dualErrorSum C w < ε}.Nonempty :=
    smoothingSet_nonempty C hε
  have hbdd : BddBelow {w : ℝ | 0 < w ∧ w < 1 ∧ dualErrorSum C w < ε} :=
    ⟨0, fun _ h ↦ h.1.le⟩
  have hgt : ∀ w, smoothingParameter C ε < w → w < 1 → dualErrorSum C w ≤ ε := by
    intro w hw1 hw2
    obtain ⟨w', hw'mem, hw'lt⟩ := (csInf_lt_iff hbdd hS).mp hw1
    have hanti := dualErrorSum_antitoneOn C ⟨hw'mem.1.le, hw'mem.2.1.le⟩
      ⟨(lt_trans hw'mem.1 hw'lt).le, hw2.le⟩ hw'lt.le
    exact hanti.trans hw'mem.2.2.le
  rcases lt_or_eq_of_le hz₁ with hlt | rfl
  · exact hgt z hlt hz₂
  · -- At the boundary `z = η_ε(C)`, approach from above using continuity on `[0, 1]`.
    let seq : ℕ → ℝ := fun k ↦ smoothingParameter C ε + (1 - smoothingParameter C ε) / (k + 2)
    have hseq_mem : ∀ k, seq k ∈ Set.Icc (0 : ℝ) 1 := by
      intro k
      have h0 : 0 ≤ smoothingParameter C ε := smoothingParameter_nonneg C ε
      have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hdiv_pos : 0 < (1 - smoothingParameter C ε) / ((k : ℝ) + 2) :=
        div_pos (by linarith) hpos
      have hdiv_le : (1 - smoothingParameter C ε) / ((k : ℝ) + 2) ≤ 1 - smoothingParameter C ε :=
        div_le_self (by linarith) (by linarith)
      exact ⟨by dsimp [seq]; linarith, by dsimp [seq]; linarith⟩
    have hseq_le : ∀ k, dualErrorSum C (seq k) ≤ ε := by
      intro k
      have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hdiv_pos : 0 < (1 - smoothingParameter C ε) / ((k : ℝ) + 2) :=
        div_pos (by linarith) hpos
      have hdiv_lt : (1 - smoothingParameter C ε) / ((k : ℝ) + 2) < 1 - smoothingParameter C ε :=
        div_lt_self (by linarith) (by linarith)
      exact hgt (seq k) (by dsimp [seq]; linarith) (by dsimp [seq]; linarith)
    have htend_seq : Tendsto seq atTop (𝓝[Set.Icc (0 : ℝ) 1] (smoothingParameter C ε)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall hseq_mem⟩
      have h0 : Tendsto (fun k : ℕ ↦ (1 - smoothingParameter C ε) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [seq] using tendsto_const_nhds.add h0
    have hcont : ContinuousWithinAt (dualErrorSum C) (Set.Icc 0 1) (smoothingParameter C ε) :=
      continuousOn_dualErrorSum C _ ⟨smoothingParameter_nonneg C ε, hz₂.le⟩
    exact le_of_tendsto (hcont.tendsto.comp htend_seq) (Eventually.of_forall hseq_le)

/-! ### Complex Unit-Modulus Additive Character and Proposition 3.1 (`main.tex:293-353`) -/

/-- Canonical nontrivial unit-modulus complex additive character of a finite field `F`, defined by
composing `ZMod.stdAddChar` with the field trace `F → ZMod (ringChar F)`. -/
private noncomputable def finiteFieldComplexAddChar : AddChar F ℂ := by
  let p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F _⟩
  let _ : NeZero p := ⟨hp.1.ne_zero⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  exact (ZMod.stdAddChar (N := p)).compAddMonoidHom (Algebra.trace (ZMod p) F).toAddMonoidHom

omit [DecidableEq F] in
private theorem finiteFieldComplexAddChar_ne_one :
    finiteFieldComplexAddChar (F := F) ≠ 1 := by
  let p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F _⟩
  let _ : NeZero p := ⟨hp.1.ne_zero⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  obtain ⟨a, ha⟩ := FiniteField.trace_to_zmod_nondegenerate F one_ne_zero
  rw [one_mul] at ha
  refine AddChar.ne_one_iff.mpr ⟨a, fun hf ↦ ?_⟩
  have hprim : (ZMod.stdAddChar (N := p)).IsPrimitive := ZMod.isPrimitive_stdAddChar p
  exact ha ((hprim.zmod_char_eq_one_iff p (Algebra.trace (ZMod p) F a)).mp hf)

omit [DecidableEq F] in
private theorem norm_finiteFieldComplexAddChar (a : F) :
    ‖finiteFieldComplexAddChar (F := F) a‖ = 1 := by
  let p := ringChar F
  have hp : Fact p.Prime := ⟨CharP.char_is_prime F _⟩
  let _ : NeZero p := ⟨hp.1.ne_zero⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  change ‖(ZMod.toCircle (N := p) (Algebra.trace (ZMod p) F a) : ℂ)‖ = 1
  exact Circle.norm_coe _

/-- Fourier transform of the shifted normalized weight function (`main.tex:319-322`):
for `f(ξ) = z^{w(x + ξ)} / (1 + (q-1)z)^n`,
$$\mathrm{FT}f(c) = \left(\frac{1 - z}{1 + (q-1)z}\right)^{w(c)} \psi(-\langle x, c \rangle).$$ -/
theorem vectorFourierTransform_shifted_weight {K : Type*} [Field K]
    {ψ : AddChar F K} (hψ : ψ ≠ 1) {z : K}
    (hz : 1 + ((Fintype.card F : K) - 1) * z ≠ 0) (x c : ι → F) :
    vectorFourierTransform ψ
        (fun ξ ↦ z ^ hammingNorm (x + ξ) / (1 + ((Fintype.card F : K) - 1) * z) ^ Fintype.card ι)
        c =
      ((1 - z) / (1 + ((Fintype.card F : K) - 1) * z)) ^ hammingNorm c * ψ (-(x ⬝ᵥ c)) := by
  classical
  -- Step 1: Change variable `ξ₁ = x + ξ` (`main.tex:317-319`).
  have hshift :
      vectorFourierTransform ψ
          (fun ξ ↦ z ^ hammingNorm (x + ξ) /
            (1 + ((Fintype.card F : K) - 1) * z) ^ Fintype.card ι) c =
        ψ (-(x ⬝ᵥ c)) / (1 + ((Fintype.card F : K) - 1) * z) ^ Fintype.card ι *
          ∑ ξ₁ : ι → F, z ^ hammingNorm ξ₁ * ψ (c ⬝ᵥ ξ₁) := by
    rw [vectorFourierTransform_eq_sum, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft x) _ _ fun ξ ↦ ?_
    change z ^ hammingNorm (x + ξ) / (1 + ((Fintype.card F : K) - 1) * z) ^ Fintype.card ι *
        ψ (c ⬝ᵥ ξ) =
      ψ (-(x ⬝ᵥ c)) / (1 + ((Fintype.card F : K) - 1) * z) ^ Fintype.card ι *
        (z ^ hammingNorm (x + ξ) * ψ (c ⬝ᵥ (x + ξ)))
    have hchar : ψ (c ⬝ᵥ ξ) = ψ (-(x ⬝ᵥ c)) * ψ (c ⬝ᵥ (x + ξ)) := by
      rw [← AddChar.map_add_eq_mul, dotProduct_add, dotProduct_comm c x, neg_add_cancel_left]
    rw [hchar]
    ring
  rw [hshift]
  -- Step 2: Apply Eq. (2.4) (`matrixFourierTransform_effectiveWeight`) with `m = 1` (`κ = Unit`).
  have hm1 :
      ∑ ξ₁ : ι → F, z ^ hammingNorm ξ₁ * ψ (c ⬝ᵥ ξ₁) =
        (1 + ((Fintype.card F : K) - 1) * z) ^ Fintype.card ι *
          ((1 - z) / (1 + ((Fintype.card F : K) - 1) * z)) ^ hammingNorm c := by
    have h24 := matrixFourierTransform_effectiveWeight (κ := Unit) (ι := ι) hψ
      (z := z) (by simpa using hz) (Matrix.of fun _ : Unit ↦ c)
    have hew_c : effectiveLengthWeight (Matrix.of fun _ : Unit ↦ c) = hammingNorm c := by
      simp only [effectiveLengthWeight_eq_card_filter, hammingNorm]
      congr 1; ext j; simp
    have hft :
        matrixFourierTransform ψ (fun ξ : Matrix Unit ι F ↦ z ^ effectiveLengthWeight ξ)
            (Matrix.of fun _ : Unit ↦ c) =
          ∑ ξ₁ : ι → F, z ^ hammingNorm ξ₁ * ψ (c ⬝ᵥ ξ₁) := by
      rw [matrixFourierTransform_eq_sum]
      refine Fintype.sum_equiv
        { toFun := fun M ↦ M ()
          invFun := fun v ↦ Matrix.of fun _ ↦ v
          left_inv := fun M ↦ by ext i j; cases i; rfl
          right_inv := fun v ↦ rfl } _ _ fun M ↦ ?_
      have hew_M : effectiveLengthWeight M = hammingNorm (M ()) := by
        simp only [effectiveLengthWeight_eq_card_filter, hammingNorm]
        congr 1; ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi⟩ ↦ by cases i; exact hi, fun h ↦ ⟨(), h⟩⟩
      have hpair : matrixPairing (Matrix.of fun _ : Unit ↦ c) M = c ⬝ᵥ M () := by
        rw [matrixPairing_eq_sum_rows]
        simp only [Finset.univ_unique, Finset.sum_singleton]
        rfl
      rw [hew_M, hpair]
      rfl
    rw [hft, hew_c] at h24
    simpa using h24
  rw [hm1]
  have hpow_ne : (1 + ((Fintype.card F : K) - 1) * z) ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero _ hz
  field_simp [hpow_ne]

/-- Exact Fourier expansion of the quotient probability $g(x)$ (`main.tex:329`):
$$g(x) = \frac{1}{|C^\perp|} \sum_{c \in C^\perp}
  \left(\frac{1 - z}{1 + (q-1)z}\right)^{w(c)} \psi(-\langle x, c \rangle).$$ -/
theorem macWilliamsQuotientProb_eq_fourier (C : TauCeti.LinearCode F ι) {z : ℝ} (hz : 0 ≤ z)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (x : ι → F) :
    (macWilliamsQuotientProb C z (Submodule.Quotient.mk x) : ℂ) =
      (Nat.card C.euclideanDual : ℂ)⁻¹ *
        ∑ c ∈ (C.euclideanDual : Set (ι → F)).toFinite.toFinset,
          (((1 - z) / (1 + ((Fintype.card F : ℝ) - 1) * z)) : ℂ) ^ hammingNorm c *
            ψ (-(x ⬝ᵥ c)) := by
  have hq : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hden_real : 0 < 1 + ((Fintype.card F : ℝ) - 1) * z := by nlinarith
  have hden_complex : (1 + ((Fintype.card F : ℂ) - 1) * (z : ℂ)) ≠ 0 := by
    exact_mod_cast hden_real.ne'
  let f : (ι → F) → ℂ := fun ξ ↦
    (z : ℂ) ^ hammingNorm (x + ξ) / (1 + ((Fintype.card F : ℂ) - 1) * (z : ℂ)) ^ Fintype.card ι
  have hpois := poisson_summation_linearCode hψ C.euclideanDual f
  rw [Submodule.euclideanDual_euclideanDual] at hpois
  have hlhs :
      (macWilliamsQuotientProb C z (Submodule.Quotient.mk x) : ℂ) =
        ∑ c ∈ (C : Set (ι → F)).toFinite.toFinset, f c := by
    simp only [macWilliamsQuotientProb, cosetWeightSum_mk, f, Finset.sum_div]
    push_cast
    rfl
  rw [hlhs, hpois]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hft := vectorFourierTransform_shifted_weight hψ hden_complex x c
  simpa [f] using hft

/-- Pointwise uniform deviation bound (`main.tex:333-343`):
$\Delta(D_C, U(F_q^\iota / C)) \le \frac{1}{2} \mathrm{dualErrorSum}(C, z)$ for $0 \le z \le 1$. -/
theorem dist_macWilliamsQuotientPMF_uniform_le
    (C : TauCeti.LinearCode F ι) [Fintype ((ι → F) ⧸ C)] {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z ≤ 1) :
    dist (macWilliamsQuotientPMF C hz₀) (Cslib.Probability.PMF.uniformOfFintype ((ι → F) ⧸ C)) ≤
      dualErrorSum C z / 2 := by
  rw [Cslib.Probability.PMF.dist_eq]
  have hcard : (Fintype.card ((ι → F) ⧸ C) : ℝ) = (Nat.card C.euclideanDual : ℝ) := by
    rw [← Nat.card_eq_fintype_card, natCard_quotient_eq_natCard_euclideanDual]
  have hdual_pos : (0 : ℝ) < (Nat.card C.euclideanDual : ℝ) :=
    Nat.cast_pos.mpr Nat.card_pos
  have hpoint : ∀ q : (ι → F) ⧸ C,
      |(macWilliamsQuotientPMF C hz₀ q).toReal -
          (Cslib.Probability.PMF.uniformOfFintype ((ι → F) ⧸ C) q).toReal| ≤
        dualErrorSum C z / (Nat.card C.euclideanDual : ℝ) := by
    intro q
    induction q using Submodule.Quotient.induction_on with
    | H x =>
      rw [macWilliamsQuotientPMF_toReal, Cslib.Probability.PMF.uniformOfFintype_apply,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard]
      let ψ := finiteFieldComplexAddChar (F := F)
      have hψ := finiteFieldComplexAddChar_ne_one (F := F)
      have hf := macWilliamsQuotientProb_eq_fourier C hz₀ hψ x
      have h0mem : (0 : ι → F) ∈ (C.euclideanDual : Set (ι → F)).toFinite.toFinset := by simp
      have hsplit :
          ∑ c ∈ (C.euclideanDual : Set (ι → F)).toFinite.toFinset,
              (((1 - z) / (1 + ((Fintype.card F : ℝ) - 1) * z)) : ℂ) ^ hammingNorm c *
                ψ (-(x ⬝ᵥ c)) =
            1 + ∑ c ∈ (C.euclideanDual : Set (ι → F)).toFinite.toFinset.erase 0,
              (((1 - z) / (1 + ((Fintype.card F : ℝ) - 1) * z)) : ℂ) ^ hammingNorm c *
                ψ (-(x ⬝ᵥ c)) := by
        rw [← Finset.add_sum_erase _ _ h0mem]
        simp
      have hdiff :
          ((macWilliamsQuotientProb C z (Submodule.Quotient.mk x) -
              (Nat.card C.euclideanDual : ℝ)⁻¹ : ℝ) : ℂ) =
            (Nat.card C.euclideanDual : ℂ)⁻¹ *
              ∑ c ∈ (C.euclideanDual : Set (ι → F)).toFinite.toFinset.erase 0,
                (((1 - z) / (1 + ((Fintype.card F : ℝ) - 1) * z)) : ℂ) ^ hammingNorm c *
                  ψ (-(x ⬝ᵥ c)) := by
        rw [Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_natCast, hf, hsplit,
          mul_add, mul_one, add_sub_cancel_left]
      have habs :
          |macWilliamsQuotientProb C z (Submodule.Quotient.mk x) -
              (Nat.card C.euclideanDual : ℝ)⁻¹| =
            ‖((macWilliamsQuotientProb C z (Submodule.Quotient.mk x) -
              (Nat.card C.euclideanDual : ℝ)⁻¹ : ℝ) : ℂ)‖ :=
        (Complex.norm_real _).symm
      rw [habs, hdiff, norm_mul, norm_inv, Complex.norm_natCast]
      conv_rhs => rw [div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hdual_pos.le)
      calc
        ‖∑ c ∈ (C.euclideanDual : Set (ι → F)).toFinite.toFinset.erase 0,
            (((1 - z) / (1 + ((Fintype.card F : ℝ) - 1) * z)) : ℂ) ^ hammingNorm c *
              ψ (-(x ⬝ᵥ c))‖
            ≤ ∑ c ∈ (C.euclideanDual : Set (ι → F)).toFinite.toFinset.erase 0,
                ‖(((1 - z) / (1 + ((Fintype.card F : ℝ) - 1) * z)) : ℂ) ^ hammingNorm c *
                  ψ (-(x ⬝ᵥ c))‖ := norm_sum_le _ _
        _ = dualErrorSum C z := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [norm_mul, norm_pow, norm_finiteFieldComplexAddChar, mul_one]
          have hq : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
          have hd : 0 < 1 + ((Fintype.card F : ℝ) - 1) * z := by nlinarith
          have hcast :
              (1 - (z : ℂ)) / (1 + (((Fintype.card F : ℝ) : ℂ) - 1) * (z : ℂ)) =
                (((1 - z) / (1 + ((Fintype.card F : ℝ) - 1) * z) : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hcast, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (by linarith) hd.le)]
  have hsum :
      ∑ q : (ι → F) ⧸ C,
          |(macWilliamsQuotientPMF C hz₀ q).toReal -
            (Cslib.Probability.PMF.uniformOfFintype ((ι → F) ⧸ C) q).toReal| ≤
        dualErrorSum C z := by
    calc
      _ ≤ ∑ _q : (ι → F) ⧸ C, dualErrorSum C z / (Nat.card C.euclideanDual : ℝ) :=
        Finset.sum_le_sum fun q _ ↦ hpoint q
      _ = (Fintype.card ((ι → F) ⧸ C) : ℝ) *
            (dualErrorSum C z / (Nat.card C.euclideanDual : ℝ)) := by simp
      _ = dualErrorSum C z := by
        rw [hcard, mul_div_cancel₀ _ hdual_pos.ne']
  exact div_le_div_of_nonneg_right hsum zero_le_two

/-- **Proposition 3.1** (`main.tex:293-296`): for any linear code $C \subseteq F_q^\iota$, any
$\epsilon > 0$, and any $z$ with $\eta_\epsilon(C) \le z < 1$, the statistical distance between
$D_C$ and the uniform distribution $U(F_q^\iota / C)$ satisfies
$$\Delta(D_C, U(F_q^\iota / C)) \le \frac{1}{2} \epsilon.$$ -/
theorem proposition_3_1
    (C : TauCeti.LinearCode F ι) [Fintype ((ι → F) ⧸ C)] {ε z : ℝ} (hε : 0 < ε)
    (hz₁ : smoothingParameter C ε ≤ z) (hz₂ : z < 1) :
    dist (macWilliamsQuotientPMF C ((smoothingParameter_nonneg C ε).trans hz₁))
      (Cslib.Probability.PMF.uniformOfFintype ((ι → F) ⧸ C)) ≤ ε / 2 := by
  have hle := dist_macWilliamsQuotientPMF_uniform_le C
    ((smoothingParameter_nonneg C ε).trans hz₁) hz₂.le
  have herr := dualErrorSum_le_of_smoothingParameter_le C hε hz₁ hz₂
  linarith

/-- Proposition 3.1 phrased via `Cslib.Probability.PMF.StatisticallyClose`. -/
theorem proposition_3_1_statisticallyClose
    (C : TauCeti.LinearCode F ι) [Fintype ((ι → F) ⧸ C)] {ε : ℝ≥0} {z : ℝ} (hε : 0 < ε)
    (hz₁ : smoothingParameter C ε ≤ z) (hz₂ : z < 1) :
    Cslib.Probability.PMF.StatisticallyClose
      (macWilliamsQuotientPMF C ((smoothingParameter_nonneg C ε).trans hz₁))
      (Cslib.Probability.PMF.uniformOfFintype ((ι → F) ⧸ C)) (ε / 2) :=
  show dist _ _ ≤ ((ε / 2 : ℝ≥0) : ℝ) by
    simpa only [NNReal.coe_div, NNReal.coe_ofNat] using
      proposition_3_1 C (NNReal.coe_pos.mpr hε) hz₁ hz₂

/-- **Theorem 2** (`main.tex:102`): the MacWilliams quotient distribution $D_C$ over $F_q^\iota / C$
is statistically close to the uniform distribution $U(F_q^\iota / C)$ — for every $\delta > 0$,
there exists $z \in (0, 1)$ (in fact every $z \in (\eta_\delta(C), 1)$) with
$\Delta(D_C(z), U(F_q^\iota / C)) < \delta$. -/
theorem theorem_2 (C : TauCeti.LinearCode F ι) [Fintype ((ι → F) ⧸ C)] :
    ∀ δ > 0, ∃ z : ℝ, ∃ hz : 0 < z ∧ z < 1,
      dist (macWilliamsQuotientPMF C hz.1.le)
        (Cslib.Probability.PMF.uniformOfFintype ((ι → F) ⧸ C)) < δ := by
  intro δ hδ
  have hlt : smoothingParameter C δ < 1 := smoothingParameter_lt_one C hδ
  have hnn : 0 ≤ smoothingParameter C δ := smoothingParameter_nonneg C δ
  let z : ℝ := (smoothingParameter C δ + 1) / 2
  have hz0 : 0 < z := by dsimp [z]; linarith
  have hz1 : z < 1 := by dsimp [z]; linarith
  have hge : smoothingParameter C δ ≤ z := by dsimp [z]; linarith
  refine ⟨z, ⟨hz0, hz1⟩, ?_⟩
  have hprop := proposition_3_1 C hδ hge hz1
  linarith

/-- Limit formulation of Theorem 2: as $z \to 1^-$, the statistical distance
$\Delta(D_C(z), U(F_q^\iota / C))$ tends to `0`. -/
theorem tendsto_dist_macWilliamsQuotientPMF_uniform
    (C : TauCeti.LinearCode F ι) [Fintype ((ι → F) ⧸ C)] :
    Tendsto
      (fun z : ℝ ↦ if hz : 0 ≤ z then
        dist (macWilliamsQuotientPMF C hz) (Cslib.Probability.PMF.uniformOfFintype ((ι → F) ⧸ C))
        else 0)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hlt : smoothingParameter C δ < 1 := smoothingParameter_lt_one C hδ
  have hnn : 0 ≤ smoothingParameter C δ := smoothingParameter_nonneg C δ
  filter_upwards [Ioo_mem_nhdsLT hlt] with z hz
  have hz0 : 0 ≤ z := hnn.trans hz.1.le
  rw [dite_eq_left hz0, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  have hprop := proposition_3_1 C hδ hz.1.le hz.2
  linarith

/-! ### Conclusion Remark: Rough Lower Bound for $\eta_\epsilon(C)$ (`main.tex:596`) -/

/-- Conclusion lower bound (`main.tex:596`): for any linear code $C \subseteq F_q^n$ ($n \ge 1$) of
dimension $k = \mathrm{finrank}_{F_q}(C)$ and any $\epsilon > 0$,
$$\eta_\epsilon(C) \ge
  \frac{\left(\frac{q^{n - k}}{1 + \epsilon}\right)^{1/n} - 1}{q - 1}.$$ -/
theorem smoothingParameter_ge_rough_bound [Nonempty ι] (C : TauCeti.LinearCode F ι)
    {ε : ℝ} (hε : 0 < ε) :
    (((Fintype.card F : ℝ) ^ (Fintype.card ι - Module.finrank F C) / (1 + ε)) ^
        ((Fintype.card ι : ℝ)⁻¹) - 1) / ((Fintype.card F : ℝ) - 1) ≤
      smoothingParameter C ε := by
  have hS : {z : ℝ | 0 < z ∧ z < 1 ∧ dualErrorSum C z < ε}.Nonempty :=
    smoothingSet_nonempty C hε
  refine le_csInf hS ?_
  rintro z ⟨hz0, hz1, hzε⟩
  have hq : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq1 : 0 < (Fintype.card F : ℝ) - 1 := by linarith
  have hden : 0 < 1 + ((Fintype.card F : ℝ) - 1) * z := by nlinarith
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  -- Step 1: Express `1 + dualErrorSum C z` as `W_{C⊥}(w)` with `w = (1 - z) / (1 + (q - 1) z)`.
  set w : ℝ := (1 - z) / (1 + ((Fintype.card F : ℝ) - 1) * z)
  have h1w : 1 + ((Fintype.card F : ℝ) - 1) * w =
      (Fintype.card F : ℝ) / (1 + ((Fintype.card F : ℝ) - 1) * z) := by
    dsimp [w]; field_simp [hden.ne']; ring
  have h1w_ne : 1 + ((Fintype.card F : ℝ) - 1) * w ≠ 0 := by
    rw [h1w]; exact div_ne_zero (by linarith) hden.ne'
  have hinv : (1 - w) / (1 + ((Fintype.card F : ℝ) - 1) * w) = z := by
    rw [h1w]; dsimp [w]; field_simp [hden.ne', show (Fintype.card F : ℝ) ≠ 0 by linarith]; ring
  have hWdual : 1 + dualErrorSum C z = univariateWeightEnumerator C.euclideanDual w := by
    rw [univariateWeightEnumerator_eq_sum, dualErrorSum]
    have h0mem : (0 : ι → F) ∈ (C.euclideanDual : Set (ι → F)).toFinite.toFinset := by simp
    rw [← Finset.add_sum_erase _ _ h0mem]
    simp [w]
  -- Step 2: Apply the MacWilliams identity (Eq. 1.1) and `1 ≤ W_C(z)`.
  have hcard_C : (Nat.card C : ℝ) = (Fintype.card F : ℝ) ^ Module.finrank F C := by
    classical
    let _ : Fintype C := Fintype.ofFinite C
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := C), Nat.cast_pow]
  have hdim_le : Module.finrank F C ≤ Fintype.card ι := by
    have hdim := Submodule.finrank_add_finrank_euclideanDual C
    omega
  have hmwC := macWilliams_univariate (K := ℝ) C h1w_ne
  rw [hinv, h1w] at hmwC
  have hWge : 1 ≤ univariateWeightEnumerator C z := one_le_univariateWeightEnumerator C hz0.le
  have hbound :
      (Fintype.card F : ℝ) ^ (Fintype.card ι - Module.finrank F C) /
          (1 + ((Fintype.card F : ℝ) - 1) * z) ^ Fintype.card ι ≤ 1 + ε := by
    have h1 :
        (Fintype.card F : ℝ) ^ (Fintype.card ι - Module.finrank F C) /
            (1 + ((Fintype.card F : ℝ) - 1) * z) ^ Fintype.card ι =
          (Nat.card C : ℝ)⁻¹ *
            ((Fintype.card F : ℝ) / (1 + ((Fintype.card F : ℝ) - 1) * z)) ^ Fintype.card ι := by
      rw [hcard_C, div_pow]
      have hpow : (Fintype.card F : ℝ) ^ Fintype.card ι =
          (Fintype.card F : ℝ) ^ Module.finrank F C *
            (Fintype.card F : ℝ) ^ (Fintype.card ι - Module.finrank F C) := by
        rw [← pow_add, Nat.add_sub_of_le hdim_le]
      rw [hpow]
      have hne1 : (Fintype.card F : ℝ) ^ Module.finrank F C ≠ 0 := pow_ne_zero _ (by linarith)
      field_simp [hne1, hden.ne']
    have hcoeff_nonneg :
        0 ≤ (Nat.card C : ℝ)⁻¹ *
          ((Fintype.card F : ℝ) / (1 + ((Fintype.card F : ℝ) - 1) * z)) ^ Fintype.card ι := by
      positivity
    calc
      (Fintype.card F : ℝ) ^ (Fintype.card ι - Module.finrank F C) /
          (1 + ((Fintype.card F : ℝ) - 1) * z) ^ Fintype.card ι
          = (Nat.card C : ℝ)⁻¹ *
              ((Fintype.card F : ℝ) / (1 + ((Fintype.card F : ℝ) - 1) * z)) ^
                Fintype.card ι * 1 := by
            rw [h1, mul_one]
      _ ≤ (Nat.card C : ℝ)⁻¹ *
            ((Fintype.card F : ℝ) / (1 + ((Fintype.card F : ℝ) - 1) * z)) ^ Fintype.card ι *
            univariateWeightEnumerator C z :=
          mul_le_mul_of_nonneg_left hWge hcoeff_nonneg
      _ = univariateWeightEnumerator C.euclideanDual w := by rw [hmwC, mul_assoc]
      _ = 1 + dualErrorSum C z := hWdual.symm
      _ ≤ 1 + ε := by linarith
  -- Step 3: Take `n`-th roots and solve for `z`.
  have hpow_le :
      (Fintype.card F : ℝ) ^ (Fintype.card ι - Module.finrank F C) / (1 + ε) ≤
        (1 + ((Fintype.card F : ℝ) - 1) * z) ^ Fintype.card ι := by
    rw [div_le_iff₀ (by linarith)]
    have := (div_le_iff₀ (pow_pos hden _)).mp hbound
    linarith
  have hrpow :
      ((Fintype.card F : ℝ) ^ (Fintype.card ι - Module.finrank F C) / (1 + ε)) ^
          ((Fintype.card ι : ℝ)⁻¹) ≤
        1 + ((Fintype.card F : ℝ) - 1) * z := by
    have h1 := Real.rpow_le_rpow (by positivity) hpow_le (inv_nonneg.mpr hn_pos.le)
    rw [← Real.rpow_natCast (1 + ((Fintype.card F : ℝ) - 1) * z) (Fintype.card ι),
      ← Real.rpow_mul hden.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one] at h1
    exact h1
  rw [div_le_iff₀ hq1]
  linarith

end Papers.arxiv_2407_20874
