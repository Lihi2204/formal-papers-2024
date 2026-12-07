module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochem Hoogendijk, Ivan Kryven, Camillo
   Schenone, "Gelation and localization in multicomponent coagulation with multiplicative kernel
   through branching processes", arXiv:2401.12844 (v1), https://arxiv.org/abs/2401.12844.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BranchingProcess.MultitypeProgeny
public import PaperLib.Combinatorics.Analytic.MultivariateLagrangeInversion

import Papers.arxiv_2401_12844.Defs
import Papers.arxiv_2401_12844.GeneratingPDEConverse
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Coagulation Multitype Branching Process and Multivariate Lagrange–Good Formula

Formalization of the multitype Poisson branching process associated with the multicomponent
multiplicative Smoluchowski equation (`arXiv:2401.12844v1`, Section 2 eq. (2.7), lines 217–219),
the implicit system (Section 3.3 eq. (3.19), lines 406–412), and Lemma 3.2
(`lem:lagrange_inversion_cor`, Section 3.4 eqs. (3.26)–(3.27), lines 466–472) expressing
$\mathbb{P}_t(\mathbf{T}^{(i)} = \mathbf{n})$ via Good's multivariate Lagrange inversion theorem.

## Main declarations

* `Papers.«arxiv-2401.12844».coagOffspringRate`, `Papers.«arxiv-2401.12844».coagOffspringPMF`,
  `Papers.«arxiv-2401.12844».coagProgenyProb`, `Papers.«arxiv-2401.12844».coagProgenyPGF`,
  `Papers.«arxiv-2401.12844».coagBranchingGF`: offspring distributions, total progeny
  probabilities, probability generating functions, and the candidate PDE solution
  $u_i(t, \mathbf{x}) = p_i G_{\mathbf{T}^{(i)}}(e^{-x_1}, \ldots, e^{-x_m})$.
* `Papers.arxiv_2401_12844.multitypeOffspringSeries`,
  `Papers.arxiv_2401_12844.multitypeProgenySeries`,
  `Papers.arxiv_2401_12844.multitypeProgenySeries_eq_multivariateLagrange`,
  `Papers.arxiv_2401_12844.multitypeProgenyProb_eq_coeff_lagrange`,
  `Papers.arxiv_2401_12844.coagOffspringSeries`, `Papers.arxiv_2401_12844.coagProgenySeries`,
  `Papers.arxiv_2401_12844.coagProgenySeries_eq_multivariateLagrange`,
  `Papers.arxiv_2401_12844.coagProgenyPGF_eq_mul_prod_of_summable`: formal multivariate
  generating series, identification with `MvPowerSeries.multivariateLagrange`, Good's
  functional equation whenever the progeny generating series converges at $\mathbf{s} \ge 0$, and
  Lemma 3.2 expressing $\mathbb{P}(\mathbf{T}^{(i)} = \mathbf{n})$ via Good's multivariate
  Lagrange inversion for general multitype branching processes and the coagulation Poisson case.
* `Papers.arxiv_2401_12844.coagProgenyProb_eq_coeff_lagrange`: Poisson specialization of Lemma 3.2.

## Source correspondence

Corresponds to `multicomponent_smoluchowski_through_pde.tex`
(`arXiv:2401.12844v1`), Section 2 (eq. (2.7)), Section 3.3 (Eq. (3.19)), and
Section 3.4 (Lemma 3.2).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix Nat NNReal Topology

namespace Papers.arxiv_2401_12844

/-! ### 1. Coagulation Multitype Branching Process and Generating Functions -/

section BranchingSetup

/-- Offspring rate $\lambda_{kl}(t) = \max(0, t A_{kl} p_l)$ of type-$l$ children born to a
type-$k$ individual at time $t$. -/
def coagOffspringRate {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (k l : Fin m) : ℝ :=
  max 0 (t * A k l * p l)

theorem coagOffspringRate_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (k l : Fin m) :
    coagOffspringRate A p t k l = max 0 (t * A k l * p l) := (rfl)

theorem coagOffspringRate_eq_of_nonneg {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i) (k l : Fin m) :
    coagOffspringRate A p t k l = t * A k l * p l :=
  max_eq_right (mul_nonneg (mul_nonneg ht (hA k l)) (hp l))

/-- Independent Poisson offspring PMF family for the multitype branching process associated with
kernel matrix $A$, monodisperse weights $p$, and time parameter $t$. -/
def coagOffspringPMF {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) : Fin m → PMF (Fin m → ℕ) :=
  poissonOffspringPMF fun k l ↦ Real.toNNReal (coagOffspringRate A p t k l)

theorem coagOffspringPMF_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) :
    coagOffspringPMF A p t =
      poissonOffspringPMF fun k l ↦ Real.toNNReal (coagOffspringRate A p t k l) := (rfl)

theorem coagOffspringPMF_apply {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i)
    (k : Fin m) (y : Fin m → ℕ) :
    ((coagOffspringPMF A p t k) y).toReal =
      ∏ l : Fin m, Real.exp (-(t * A k l * p l)) * (t * A k l * p l) ^ (y l) / (y l)! := by
  rw [coagOffspringPMF_def, poissonOffspringPMF_apply]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have hr : (Real.toNNReal (coagOffspringRate A p t k l) : ℝ) = t * A k l * p l := by
    rw [coagOffspringRate_eq_of_nonneg ht hA hp,
      Real.coe_toNNReal _ (mul_nonneg (mul_nonneg ht (hA k l)) (hp l))]
  rw [hr]

/-- Offspring probability generating function $G_{\mathbf{X}_k}(\mathbf{s}) =
\prod_{l=1}^m \exp(t A_{kl} p_l (s_l - 1))$. -/
theorem multitypeOffspringPGF_coagOffspringPMF {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} {t : ℝ} (ht : 0 ≤ t) (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i)
    (k : Fin m) (s : Fin m → ℝ) :
    multitypeOffspringPGF (coagOffspringPMF A p t) k s =
      ∏ l : Fin m, Real.exp (t * A k l * p l * (s l - 1)) := by
  rw [coagOffspringPMF_def, multitypeOffspringPGF_poissonOffspringPMF, Real.exp_sum]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  have hr : (Real.toNNReal (coagOffspringRate A p t k l) : ℝ) = t * A k l * p l := by
    rw [coagOffspringRate_eq_of_nonneg ht hA hp,
      Real.coe_toNNReal _ (mul_nonneg (mul_nonneg ht (hA k l)) (hp l))]
  rw [hr]

/-- Total progeny probability $\mathbb{P}_t(\mathbf{T}^{(i)} = \mathbf{n})$ for the multitype
branching process started from type $i$. -/
def coagProgenyProb {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (i : Fin m) (n : Fin m → ℕ) : ℝ :=
  multitypeProgenyProb (coagOffspringPMF A p t) i n

theorem coagProgenyProb_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (i : Fin m) (n : Fin m → ℕ) :
    coagProgenyProb A p t i n = multitypeProgenyProb (coagOffspringPMF A p t) i n := (rfl)

theorem coagProgenyProb_nonneg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (i : Fin m) (n : Fin m → ℕ) :
    0 ≤ coagProgenyProb A p t i n :=
  measureReal_nonneg

theorem coagProgenyProb_le_one {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (i : Fin m) (n : Fin m → ℕ) :
    coagProgenyProb A p t i n ≤ 1 :=
  measureReal_le_one

theorem multitypeProgenyProb_zero {m : ℕ} (offspring : Fin m → PMF (Fin m → ℕ)) (i : Fin m) :
    multitypeProgenyProb offspring i 0 = 0 := by
  rw [multitypeProgenyProb_def]
  have hempty : {ω : MultitypeProgenySample (Fin m) |
      IsMultitypeExtinct i ω ∧ multitypeFiniteProgeny i ω = 0} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hex h0
    have hsum : Summable (fun s : ℕ ↦ (multitypeGenVec i s ω i : ℕ∞)) :=
      (hasSum_of_isLUB _ isLUB_iSup).summable
    have hge : (multitypeGenVec i 0 ω i : ℕ∞) ≤ multitypeTotalProgeny i ω i :=
      hsum.le_tsum 0 (fun _ _ ↦ bot_le)
    have hz0 : multitypeGenVec i 0 ω i = 1 := by simp
    have h0i := congrFun h0 i
    simp only [multitypeFiniteProgeny_apply, Pi.zero_apply,
      ENat.toNat_eq_zero] at h0i
    rcases h0i with hzero | htop
    · rw [hz0, Nat.cast_one, hzero] at hge
      exact not_le.mpr zero_lt_one hge
    · have hlt := (isMultitypeExtinct_iff i ω).mp hex i
      rw [htop] at hlt
      exact lt_irrefl ⊤ hlt
  simp [hempty]

theorem coagProgenyProb_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (i : Fin m) :
    coagProgenyProb A p t i 0 = 0 :=
  multitypeProgenyProb_zero (coagOffspringPMF A p t) i

/-- Total progeny probability generating function $G_{\mathbf{T}^{(i)}}(\mathbf{s})$ at time $t$. -/
def coagProgenyPGF {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (i : Fin m) (s : Fin m → ℝ) : ℝ :=
  multitypeProgenyPGF (coagOffspringPMF A p t) i s

theorem coagProgenyPGF_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (i : Fin m) (s : Fin m → ℝ) :
    coagProgenyPGF A p t i s = multitypeProgenyPGF (coagOffspringPMF A p t) i s := (rfl)

/-- Implicit functional system $G_{\mathbf{T}^{(k)}}(\mathbf{s}) = s_k
\prod_{l=1}^m \exp(t A_{kl} p_l (G_{\mathbf{T}^{(l)}}(\mathbf{s}) - 1))$ for
$\mathbf{s} \in [0, 1]^m$. -/
theorem coagProgenyPGF_eq_mul_prod {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    {t : ℝ} (ht : 0 ≤ t) (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i)
    (k : Fin m) {s : Fin m → ℝ} (hs : ∀ j : Fin m, s j ∈ Set.Icc (0 : ℝ) 1) :
    coagProgenyPGF A p t k s =
      s k * ∏ l : Fin m, Real.exp (t * A k l * p l * (coagProgenyPGF A p t l s - 1)) := by
  rw [coagProgenyPGF_def, multitypeProgenyPGF_eq_mul_offspringPGF (coagOffspringPMF A p t) k hs,
    multitypeOffspringPGF_coagOffspringPMF ht hA hp]
  rfl

/-- Candidate PDE solution $u_i(t, \mathbf{x}) := p_i G_{\mathbf{T}^{(i)}}(e^{-x_1}, \ldots,
e^{-x_m})$. -/
def coagBranchingGF {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  p i * coagProgenyPGF A p t i (fun j ↦ Real.exp (-x j))

theorem coagBranchingGF_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (x : Fin m → ℝ) (i : Fin m) :
    coagBranchingGF A p t x i = p i * coagProgenyPGF A p t i (fun j ↦ Real.exp (-x j)) := (rfl)

theorem coagBranchingGF_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (x : Fin m → ℝ) (i : Fin m) :
    coagBranchingGF A p t x i = p i * coagProgenyPGF A p t i (fun j ↦ Real.exp (-x j)) := (rfl)

end BranchingSetup

/-! ### 2. Formal Power Series Bridge and Lemma 3.2 (`lem:lagrange_inversion_cor`) -/

section LagrangeBridge

/-- Formal multivariate offspring generating series for an arbitrary multitype branching process
$\Phi_k(X) = \sum_{\alpha \in \mathbb{N}_0^m} \mathbb{P}(\mathbf{X}_k = \alpha) X^\alpha$. -/
def multitypeOffspringSeries {m : ℕ} (offspring : Fin m → PMF (Fin m → ℕ))
    (k : Fin m) : MvPowerSeries (Fin m) ℝ :=
  fun α : Fin m →₀ ℕ ↦ ((offspring k) (fun j ↦ α j)).toReal

theorem multitypeOffspringSeries_def {m : ℕ} (offspring : Fin m → PMF (Fin m → ℕ))
    (k : Fin m) :
    multitypeOffspringSeries offspring k =
      (fun α : Fin m →₀ ℕ ↦ ((offspring k) (fun j ↦ α j)).toReal) := (rfl)

/-- Formal multivariate total-progeny generating series for an arbitrary multitype branching
process $G_k(X) = \sum_{\alpha \in \mathbb{N}_0^m} \mathbb{P}(\mathbf{T}^{(k)} = \alpha)
X^\alpha$. -/
def multitypeProgenySeries {m : ℕ} (offspring : Fin m → PMF (Fin m → ℕ))
    (k : Fin m) : MvPowerSeries (Fin m) ℝ :=
  fun α : Fin m →₀ ℕ ↦ multitypeProgenyProb offspring k (fun j ↦ α j)

theorem coeff_multitypeOffspringSeries {m : ℕ} (offspring : Fin m → PMF (Fin m → ℕ))
    (k : Fin m) (α : Fin m →₀ ℕ) :
    MvPowerSeries.coeff α (multitypeOffspringSeries offspring k) =
      ((offspring k) (fun j ↦ α j)).toReal := (rfl)

theorem coeff_multitypeProgenySeries {m : ℕ} (offspring : Fin m → PMF (Fin m → ℕ))
    (k : Fin m) (α : Fin m →₀ ℕ) :
    MvPowerSeries.coeff α (multitypeProgenySeries offspring k) =
      multitypeProgenyProb offspring k (fun j ↦ α j) := (rfl)

theorem coeff_multitypeOffspringSeries_nonneg {m : ℕ} (offspring : Fin m → PMF (Fin m → ℕ))
    (k : Fin m) (α : Fin m →₀ ℕ) :
    0 ≤ MvPowerSeries.coeff α (multitypeOffspringSeries offspring k) := by
  rw [coeff_multitypeOffspringSeries]
  positivity

theorem coeff_multitypeProgenySeries_nonneg {m : ℕ} (offspring : Fin m → PMF (Fin m → ℕ))
    (k : Fin m) (α : Fin m →₀ ℕ) :
    0 ≤ MvPowerSeries.coeff α (multitypeProgenySeries offspring k) :=
  measureReal_nonneg

/-- Formal multivariate offspring generating series $\Phi_k(X) = \sum_{\alpha \in \mathbb{N}_0^m}
\mathbb{P}_t(\mathbf{X}_k = \alpha) X^\alpha$. -/
def coagOffspringSeries {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (k : Fin m) : MvPowerSeries (Fin m) ℝ :=
  multitypeOffspringSeries (coagOffspringPMF A p t) k

theorem coagOffspringSeries_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (k : Fin m) :
    coagOffspringSeries A p t k = multitypeOffspringSeries (coagOffspringPMF A p t) k := (rfl)

/-- Formal multivariate total-progeny generating series $G_k(X) = \sum_{\alpha \in \mathbb{N}_0^m}
\mathbb{P}_t(\mathbf{T}^{(k)} = \alpha) X^\alpha$. -/
def coagProgenySeries {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (k : Fin m) : MvPowerSeries (Fin m) ℝ :=
  multitypeProgenySeries (coagOffspringPMF A p t) k

theorem coeff_coagOffspringSeries {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) (t : ℝ) (k : Fin m) (α : Fin m →₀ ℕ) :
    MvPowerSeries.coeff α (coagOffspringSeries A p t k) =
      ((coagOffspringPMF A p t k) (fun j ↦ α j)).toReal := (rfl)

theorem coeff_coagProgenySeries {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) (t : ℝ) (k : Fin m) (α : Fin m →₀ ℕ) :
    MvPowerSeries.coeff α (coagProgenySeries A p t k) =
      coagProgenyProb A p t k (fun j ↦ α j) := (rfl)

theorem isUnit_constantCoeff_coagOffspringSeries {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} {t : ℝ} (ht : 0 ≤ t) (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i)
    (k : Fin m) :
    IsUnit (MvPowerSeries.constantCoeff (coagOffspringSeries A p t k)) := by
  have h0 : MvPowerSeries.constantCoeff (coagOffspringSeries A p t k) =
      ((coagOffspringPMF A p t k) 0).toReal := rfl
  rw [h0, coagOffspringPMF_apply ht hA hp]
  simp only [Pi.zero_apply, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  exact (Finset.prod_pos fun l _ ↦ Real.exp_pos _).ne'.isUnit

theorem coeff_coagOffspringSeries_nonneg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) (t : ℝ) (k : Fin m) (α : Fin m →₀ ℕ) :
    0 ≤ MvPowerSeries.coeff α (coagOffspringSeries A p t k) :=
  coeff_multitypeOffspringSeries_nonneg _ k α

theorem coeff_coagProgenySeries_nonneg {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) (t : ℝ) (k : Fin m) (α : Fin m →₀ ℕ) :
    0 ≤ MvPowerSeries.coeff α (coagProgenySeries A p t k) :=
  coagProgenyProb_nonneg A p t k (fun j ↦ α j)

private lemma coeff_subst_nonneg {m : ℕ} {F : MvPowerSeries (Fin m) ℝ}
    {G : Fin m → MvPowerSeries (Fin m) ℝ}
    (hF : ∀ α, 0 ≤ MvPowerSeries.coeff α F) (hG : ∀ j α, 0 ≤ MvPowerSeries.coeff α (G j))
    (hG0 : ∀ j, MvPowerSeries.constantCoeff (G j) = 0) (α : Fin m →₀ ℕ) :
    0 ≤ MvPowerSeries.coeff α (F.subst G) := by
  have hhas : MvPowerSeries.HasSubst G := MvPowerSeries.hasSubst_of_constantCoeff_zero hG0
  rw [MvPowerSeries.coeff_subst hhas]
  refine finsum_nonneg fun β ↦ mul_nonneg (hF β) ?_
  have hprod_nn : ∀ (s : Finset (Fin m)) (γ : Fin m →₀ ℕ),
      0 ≤ MvPowerSeries.coeff γ (∏ j ∈ s, G j ^ β j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro γ
      rw [Finset.prod_empty, MvPowerSeries.coeff_one]
      split_ifs <;> positivity
    | @insert a s ha ih =>
      intro γ
      rw [Finset.prod_insert ha, MvPowerSeries.coeff_mul]
      have hpow_nn : ∀ (c : ℕ) (δ : Fin m →₀ ℕ), 0 ≤ MvPowerSeries.coeff δ (G a ^ c) := by
        intro c
        induction c with
        | zero =>
          intro δ
          rw [pow_zero, MvPowerSeries.coeff_one]
          split_ifs <;> positivity
        | succ d ihd =>
          intro δ
          rw [pow_succ, MvPowerSeries.coeff_mul]
          exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (ihd r.1) (hG a r.2)
      exact Finset.sum_nonneg fun q _ ↦ mul_nonneg (hpow_nn (β a) q.1) (ih q.2)
  rw [Finsupp.prod]
  have hsub : (∏ j ∈ β.support, G j ^ β j) = ∏ j : Fin m, G j ^ β j :=
    Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ by
      rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
  rw [hsub]
  exact hprod_nn Finset.univ α

private lemma eval_truncTotal_eq_sum {m : ℕ} (P : MvPowerSeries (Fin m) ℝ)
    (s : Fin m → ℝ) (N : ℕ) :
    MvPolynomial.eval s (P.truncTotal N) =
      ∑ α ∈ (P.truncTotal N).support,
        MvPowerSeries.coeff α P * ∏ j : Fin m, s j ^ α j := by
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hdeg : α.degree < N := by
    by_contra hnot
    exact MvPolynomial.mem_support_iff.mp hα
      (MvPowerSeries.coeff_truncTotal_eq_zero P (not_lt.mp hnot))
  rw [MvPowerSeries.coeff_truncTotal _ hdeg]

/-- Monotonicity of polynomial evaluations of total-degree truncations on $\mathbb{R}_{\ge 0}^m$. -/
theorem eval_truncTotal_mono {m : ℕ} {P : MvPowerSeries (Fin m) ℝ}
    (hP : ∀ α, 0 ≤ MvPowerSeries.coeff α P) {s : Fin m → ℝ} (hs : ∀ j, 0 ≤ s j)
    {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    MvPolynomial.eval s (P.truncTotal N₁) ≤ MvPolynomial.eval s (P.truncTotal N₂) := by
  rw [eval_truncTotal_eq_sum, eval_truncTotal_eq_sum]
  have hsub : (P.truncTotal N₁).support ⊆ (P.truncTotal N₂).support := by
    intro α hα
    rw [MvPolynomial.mem_support_iff] at hα ⊢
    have hdeg₁ : α.degree < N₁ := by
      by_contra hnot
      exact hα (MvPowerSeries.coeff_truncTotal_eq_zero P (not_lt.mp hnot))
    rw [MvPowerSeries.coeff_truncTotal _ hdeg₁] at hα
    rw [MvPowerSeries.coeff_truncTotal _ (lt_of_lt_of_le hdeg₁ hN)]
    exact hα
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun α _ _ ↦
    mul_nonneg (hP α) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hs j) _)

/-- Convergence of polynomial evaluations of total-degree truncations to the infinite series. -/
theorem tendsto_eval_truncTotal {m : ℕ} {P : MvPowerSeries (Fin m) ℝ}
    (hP : ∀ α, 0 ≤ MvPowerSeries.coeff α P) {s : Fin m → ℝ} (hs : ∀ j, 0 ≤ s j)
    (hsum : Summable (fun α : Fin m →₀ ℕ ↦ MvPowerSeries.coeff α P * ∏ j : Fin m, s j ^ α j)) :
    Tendsto (fun N : ℕ ↦ MvPolynomial.eval s (P.truncTotal N)) atTop
      (𝓝 (∑' α : Fin m →₀ ℕ, MvPowerSeries.coeff α P * ∏ j : Fin m, s j ^ α j)) := by
  simp_rw [eval_truncTotal_eq_sum]
  have hexh : ∀ (K : Finset (Fin m →₀ ℕ)), ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∑ α ∈ K, MvPowerSeries.coeff α P * ∏ j : Fin m, s j ^ α j ≤
        ∑ α ∈ (P.truncTotal N).support,
          MvPowerSeries.coeff α P * ∏ j : Fin m, s j ^ α j := by
    intro K
    refine ⟨(K.sup fun α ↦ α.degree) + 1, fun N hN ↦ ?_⟩
    classical
    rw [← Finset.sum_filter_ne_zero]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun α hα ↦ ?_) (fun α _ _ ↦
      mul_nonneg (hP α) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hs j) _))
    rw [Finset.mem_filter] at hα
    have hdeg : α.degree < N := Nat.lt_of_le_of_lt (Finset.le_sup hα.1) (Nat.lt_of_succ_le hN)
    rw [MvPolynomial.mem_support_iff, MvPowerSeries.coeff_truncTotal _ hdeg]
    exact left_ne_zero_of_mul hα.2
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ Eventually.of_forall fun N ↦ ?_⟩
  · obtain ⟨K, hK⟩ := (hsum.hasSum.eventually (Ioi_mem_nhds ha)).exists
    obtain ⟨N₀, hN₀⟩ := hexh K
    exact eventually_atTop.mpr ⟨N₀, fun N hN ↦ lt_of_lt_of_le hK (hN₀ N hN)⟩
  · exact (hsum.sum_le_tsum _ fun α _ ↦
      mul_nonneg (hP α) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hs j) _)).trans_lt hb

/-- Uniqueness of formal multivariate power series with nonnegative coefficients agreeing on
$[0, 1]^m$. -/
theorem eq_of_nonneg_coeff_eval_eq_on_Icc {m : ℕ} {P Q : MvPowerSeries (Fin m) ℝ}
    (hP : ∀ α, 0 ≤ MvPowerSeries.coeff α P) (hQ : ∀ α, 0 ≤ MvPowerSeries.coeff α Q)
    (hsumP : Summable (fun α : Fin m →₀ ℕ ↦ MvPowerSeries.coeff α P))
    (hsumQ : Summable (fun α : Fin m →₀ ℕ ↦ MvPowerSeries.coeff α Q))
    (heq : ∀ s : Fin m → ℝ, (∀ j : Fin m, s j ∈ Set.Icc (0 : ℝ) 1) →
      (∑' α : Fin m →₀ ℕ, MvPowerSeries.coeff α P * ∏ j : Fin m, s j ^ α j) =
      (∑' α : Fin m →₀ ℕ, MvPowerSeries.coeff α Q * ∏ j : Fin m, s j ^ α j)) :
    P = Q := by
  let e : (Fin m → ℕ) ≃ (Fin m →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  let a : (Fin m → ℕ) → ℝ := fun n ↦ MvPowerSeries.coeff (e n) P - MvPowerSeries.coeff (e n) Q
  have ha_sum1 : Summable (fun n : Fin m → ℕ ↦
      |a n| * Real.exp (-dotProduct (fun _ ↦ (1 : ℝ)) fun j ↦ (n j : ℝ))) := by
    have hPQ : Summable (fun n : Fin m → ℕ ↦
        MvPowerSeries.coeff (e n) P + MvPowerSeries.coeff (e n) Q) :=
      (e.summable_iff.mpr hsumP).add (e.summable_iff.mpr hsumQ)
    refine hPQ.of_nonneg_of_le (fun n ↦ mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) fun n ↦ ?_
    have habs : |a n| ≤ MvPowerSeries.coeff (e n) P + MvPowerSeries.coeff (e n) Q := by
      dsimp only [a]
      calc
        |MvPowerSeries.coeff (e n) P - MvPowerSeries.coeff (e n) Q|
          ≤ |MvPowerSeries.coeff (e n) P| + |MvPowerSeries.coeff (e n) Q| := abs_sub _ _
        _ = MvPowerSeries.coeff (e n) P + MvPowerSeries.coeff (e n) Q := by
            rw [abs_of_nonneg (hP _), abs_of_nonneg (hQ _)]
    have hexp_le : Real.exp (-dotProduct (fun _ ↦ (1 : ℝ)) fun j ↦ (n j : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      refine neg_nonpos.mpr (Finset.sum_nonneg fun j _ ↦ ?_)
      positivity
    calc
      |a n| * Real.exp (-dotProduct (fun _ ↦ (1 : ℝ)) fun j ↦ (n j : ℝ))
        ≤ (MvPowerSeries.coeff (e n) P + MvPowerSeries.coeff (e n) Q) * 1 :=
          mul_le_mul habs hexp_le (Real.exp_pos _).le (add_nonneg (hP _) (hQ _))
      _ = MvPowerSeries.coeff (e n) P + MvPowerSeries.coeff (e n) Q := mul_one _
  have ha_zero : ∀ x : Fin m → ℝ, (∀ j : Fin m, 1 ≤ x j) →
      (∑' n : Fin m → ℕ, a n * Real.exp (-dotProduct x fun j ↦ (n j : ℝ))) = 0 := by
    intro x hx
    let s : Fin m → ℝ := fun j ↦ Real.exp (-x j)
    have hs : ∀ j : Fin m, s j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [hx j])⟩
    have hexp_prod : ∀ n : Fin m → ℕ,
        Real.exp (-dotProduct x fun j ↦ (n j : ℝ)) = ∏ j : Fin m, s j ^ (e n j) := by
      intro n
      dsimp only [s, dotProduct]
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hej : e n j = n j := rfl
      rw [hej, ← Real.exp_nat_mul]
      congr 1
      ring
    have hP_s : Summable (fun n : Fin m → ℕ ↦
        MvPowerSeries.coeff (e n) P * ∏ j : Fin m, s j ^ (e n j)) := by
      refine (e.summable_iff.mpr hsumP).of_nonneg_of_le
        (fun _ ↦ mul_nonneg (hP _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hs j).1 _))
        fun n ↦ ?_
      calc
        MvPowerSeries.coeff (e n) P * ∏ j : Fin m, s j ^ (e n j)
          ≤ MvPowerSeries.coeff (e n) P * 1 :=
            mul_le_mul_of_nonneg_left
              (Finset.prod_le_one₀ (fun j _ ↦ pow_nonneg (hs j).1 _)
                (fun j _ ↦ pow_le_one₀ (hs j).1 (hs j).2)) (hP _)
        _ = MvPowerSeries.coeff (e n) P := mul_one _
    have hQ_s : Summable (fun n : Fin m → ℕ ↦
        MvPowerSeries.coeff (e n) Q * ∏ j : Fin m, s j ^ (e n j)) := by
      refine (e.summable_iff.mpr hsumQ).of_nonneg_of_le
        (fun _ ↦ mul_nonneg (hQ _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hs j).1 _))
        fun n ↦ ?_
      calc
        MvPowerSeries.coeff (e n) Q * ∏ j : Fin m, s j ^ (e n j)
          ≤ MvPowerSeries.coeff (e n) Q * 1 :=
            mul_le_mul_of_nonneg_left
              (Finset.prod_le_one₀ (fun j _ ↦ pow_nonneg (hs j).1 _)
                (fun j _ ↦ pow_le_one₀ (hs j).1 (hs j).2)) (hQ _)
        _ = MvPowerSeries.coeff (e n) Q := mul_one _
    have heq_s := heq s hs
    rw [← e.tsum_eq (fun α ↦ MvPowerSeries.coeff α P * ∏ j : Fin m, s j ^ α j),
      ← e.tsum_eq (fun α ↦ MvPowerSeries.coeff α Q * ∏ j : Fin m, s j ^ α j)] at heq_s
    have hsub := hP_s.tsum_sub hQ_s
    rw [heq_s, sub_self] at hsub
    refine Eq.trans ?_ hsub
    refine tsum_congr fun n ↦ ?_
    rw [hexp_prod]
    dsimp only [a]
    ring
  ext α
  have h0 := eq_zero_of_tsum_exp_neg_dotProduct_eq_zero ha_sum1 ha_zero (e.symm α)
  dsimp only [a] at h0
  rw [e.apply_symm_apply] at h0
  exact sub_eq_zero.mp h0

/-- Identity `multitypeProgenySeries = MvPowerSeries.multivariateLagrange multitypeOffspringSeries`
connecting an arbitrary multitype branching process to formal multivariate Lagrange inversion. -/
theorem multitypeProgenySeries_eq_multivariateLagrange {m : ℕ}
    (offspring : Fin m → PMF (Fin m → ℕ)) :
    multitypeProgenySeries offspring =
      MvPowerSeries.multivariateLagrange (multitypeOffspringSeries offspring) := by
  let F := multitypeOffspringSeries offspring
  let G := multitypeProgenySeries offspring
  have hG0 : ∀ k : Fin m, MvPowerSeries.constantCoeff (G k) = 0 := fun k ↦ by
    change multitypeProgenyProb offspring k 0 = 0
    exact multitypeProgenyProb_zero offspring k
  refine (MvPowerSeries.eq_multivariateLagrange_iff F (w := G)).mpr ⟨hG0, fun k ↦ ?_⟩
  let Rhs : MvPowerSeries (Fin m) ℝ := MvPowerSeries.X k * (F k).subst G
  have hF_nn : ∀ j α, 0 ≤ MvPowerSeries.coeff α (F j) :=
    coeff_multitypeOffspringSeries_nonneg offspring
  have hG_nn : ∀ j α, 0 ≤ MvPowerSeries.coeff α (G j) :=
    coeff_multitypeProgenySeries_nonneg offspring
  have hRhs_nn : ∀ α, 0 ≤ MvPowerSeries.coeff α Rhs := by
    intro α
    dsimp only [Rhs]
    rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
    split_ifs
    · simp only [one_mul]
      exact coeff_subst_nonneg (hF_nn k) hG_nn hG0 _
    · exact le_rfl
  let e : (Fin m → ℕ) ≃ (Fin m →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  have hF_sum : ∀ j : Fin m, Summable (fun α : Fin m →₀ ℕ ↦ MvPowerSeries.coeff α (F j)) := by
    intro j
    rw [← e.summable_iff]
    exact (ENNReal.summable_toReal (PMF.tsum_coe_ne_top (offspring j))).congr fun _ ↦ rfl
  have hG_sum : ∀ j : Fin m, Summable (fun α : Fin m →₀ ℕ ↦ MvPowerSeries.coeff α (G j)) := by
    intro j
    rw [← e.summable_iff]
    refine (summable_multitypeProgenyPGF offspring j
      (s := fun _ ↦ (1 : ℝ)) (fun _ ↦ by norm_num)).congr ?_
    intro n
    simp only [one_pow, Finset.prod_const_one, mul_one]
    rfl
  have hRhs_eval : ∀ s : Fin m → ℝ, (∀ j : Fin m, s j ∈ Set.Icc (0 : ℝ) 1) →
      Summable (fun α : Fin m →₀ ℕ ↦ MvPowerSeries.coeff α Rhs * ∏ j : Fin m, s j ^ α j) ∧
      (∑' α : Fin m →₀ ℕ, MvPowerSeries.coeff α Rhs * ∏ j : Fin m, s j ^ α j) =
        s k * multitypeOffspringPGF offspring k
          (fun j ↦ multitypeProgenyPGF offspring j s) := by
    intro s hs
    have hG_pg_nn : ∀ j : Fin m, 0 ≤ multitypeProgenyPGF offspring j s := fun j ↦
      tsum_nonneg fun _ ↦ mul_nonneg measureReal_nonneg
        (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l).1 _)
    have hG_pg_le_one : ∀ j : Fin m, multitypeProgenyPGF offspring j s ≤ 1 := by
      intro j
      calc
        multitypeProgenyPGF offspring j s
          ≤ ∑' n : Fin m → ℕ, multitypeProgenyProb offspring j n := by
              refine (summable_multitypeProgenyPGF offspring j (fun l ↦ by
                rw [abs_of_nonneg (hs l).1]; exact (hs l).2)).tsum_le_tsum
                (fun n ↦ mul_le_of_le_one_right measureReal_nonneg
                  (Finset.prod_le_one₀ (fun l _ ↦ pow_nonneg (hs l).1 _)
                    fun l _ ↦ pow_le_one₀ (hs l).1 (hs l).2)) ?_
              exact e.summable_iff.mpr (hG_sum j)
        _ = multitypeExtinctionProb offspring j :=
              tsum_multitypeProgenyProb_eq_extinctionProb _ j
        _ ≤ 1 := measureReal_le_one
    have hG_eval_s : ∀ j : Fin m,
        (∑' α : Fin m →₀ ℕ, MvPowerSeries.coeff α (G j) * ∏ l : Fin m, s l ^ α l) =
          multitypeProgenyPGF offspring j s := by
      intro j
      rw [← e.tsum_eq, multitypeProgenyPGF_def]
      rfl
    have hG_sum_s : ∀ j : Fin m,
        Summable (fun α : Fin m →₀ ℕ ↦ MvPowerSeries.coeff α (G j) * ∏ l : Fin m, s l ^ α l) := by
      intro j
      refine (hG_sum j).of_nonneg_of_le
        (fun _ ↦ mul_nonneg (hG_nn j _) (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l).1 _))
        fun α ↦ ?_
      simpa using mul_le_mul_of_nonneg_left
        (Finset.prod_le_one₀ (fun l _ ↦ pow_nonneg (hs l).1 _)
          (fun l _ ↦ pow_le_one₀ (hs l).1 (hs l).2)) (hG_nn j α)
    have hF_eval_g : (∑' α : Fin m →₀ ℕ, MvPowerSeries.coeff α (F k) *
        ∏ j : Fin m, multitypeProgenyPGF offspring j s ^ α j) =
        multitypeOffspringPGF offspring k (fun j ↦ multitypeProgenyPGF offspring j s) := by
      rw [← e.tsum_eq, multitypeOffspringPGF_def]
      rfl
    have hF_sum_g : Summable (fun α : Fin m →₀ ℕ ↦ MvPowerSeries.coeff α (F k) *
        ∏ j : Fin m, multitypeProgenyPGF offspring j s ^ α j) := by
      refine (hF_sum k).of_nonneg_of_le
        (fun _ ↦ mul_nonneg (hF_nn k _) (Finset.prod_nonneg fun j _ ↦
          pow_nonneg (hG_pg_nn j) _))
        fun α ↦ ?_
      simpa using mul_le_mul_of_nonneg_left
        (Finset.prod_le_one₀ (fun j _ ↦ pow_nonneg (hG_pg_nn j) _)
          (fun j _ ↦ pow_le_one₀ (hG_pg_nn j) (hG_pg_le_one j))) (hF_nn k α)
    have hF_off_le_one : ∀ u : Fin m → ℝ, (∀ j : Fin m, u j ∈ Set.Icc (0 : ℝ) 1) →
        multitypeOffspringPGF offspring k u ≤ 1 := by
      intro u hu
      have hF_pmf_sum : Summable (fun y : Fin m → ℕ ↦ ((offspring k) y).toReal) :=
        ENNReal.summable_toReal (PMF.tsum_coe_ne_top (offspring k))
      have hsum_u : Summable (fun y : Fin m → ℕ ↦
          ((offspring k) y).toReal * ∏ j : Fin m, u j ^ y j) := by
        refine hF_pmf_sum.of_nonneg_of_le
          (fun y ↦ mul_nonneg ENNReal.toReal_nonneg
            (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hu j).1 _)) fun y ↦ ?_
        simpa using mul_le_mul_of_nonneg_left
          (Finset.prod_le_one₀ (fun j _ ↦ pow_nonneg (hu j).1 _)
            fun j _ ↦ pow_le_one₀ (hu j).1 (hu j).2)
          (ENNReal.toReal_nonneg (a := (offspring k) y))
      calc
        multitypeOffspringPGF offspring k u
          ≤ ∑' y : Fin m → ℕ, ((offspring k) y).toReal :=
              hsum_u.tsum_le_tsum (fun y ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg
                (Finset.prod_le_one₀ (fun j _ ↦ pow_nonneg (hu j).1 _)
                  fun j _ ↦ pow_le_one₀ (hu j).1 (hu j).2)) hF_pmf_sum
        _ = (∑' y : Fin m → ℕ, (offspring k) y).toReal :=
              (ENNReal.tsum_toReal_eq (fun y ↦ PMF.apply_ne_top _ y)).symm
        _ = 1 := by simp [(offspring k).tsum_coe]
    let approx : ℕ → MvPowerSeries (Fin m) ℝ := fun N ↦
      MvPowerSeries.X k * ((F k).truncTotal N).toMvPowerSeries.subst
        (fun j ↦ ((G j).truncTotal N).toMvPowerSeries)
    have happrox_nn : ∀ N α, 0 ≤ MvPowerSeries.coeff α (approx N) := by
      intro N α
      dsimp only [approx]
      rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul]
      split_ifs
      · simp only [one_mul]
        refine coeff_subst_nonneg (fun β ↦ ?_) (fun j β ↦ ?_) (fun j ↦ ?_) _
        · rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_ite]
          split_ifs
          · exact hF_nn k β
          · exact le_rfl
        · rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_ite]
          split_ifs
          · exact hG_nn j β
          · exact le_rfl
        · rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
            MvPowerSeries.coeff_truncTotal_eq_ite]
          split_ifs
          · exact hG0 j
          · rfl
      · exact le_rfl
    have happrox_coeff_le :
        ∀ N α, MvPowerSeries.coeff α (approx N) ≤ MvPowerSeries.coeff α Rhs := by
      intro N α
      dsimp only [approx, Rhs]
      rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_monomial_mul]
      split_ifs with hle
      · set d := α - Finsupp.single k 1
        have hGtrunc0 :
            ∀ j, MvPowerSeries.constantCoeff (((G j).truncTotal N).toMvPowerSeries) = 0 := by
          intro j
          rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
            MvPowerSeries.coeff_truncTotal_eq_ite]
          split_ifs
          · exact hG0 j
          · rfl
        rw [MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hGtrunc0),
          MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hG0)]
        have hfin_F : ∀ β : Fin m →₀ ℕ,
            MvPowerSeries.coeff β ((F k).truncTotal N).toMvPowerSeries ≤
              MvPowerSeries.coeff β (F k) := by
          intro β
          rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_ite]
          split_ifs
          · exact le_rfl
          · exact hF_nn k β
        have hfin_G : ∀ j β,
            MvPowerSeries.coeff β ((G j).truncTotal N).toMvPowerSeries ≤
              MvPowerSeries.coeff β (G j) := by
          intro j β
          rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_ite]
          split_ifs
          · exact le_rfl
          · exact hG_nn j β
        have hfin_G_nn : ∀ j β,
            0 ≤ MvPowerSeries.coeff β ((G j).truncTotal N).toMvPowerSeries := by
          intro j β
          rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_ite]
          split_ifs
          · exact hG_nn j β
          · exact le_rfl
        have hprod_le : ∀ (u : Finset (Fin m)) (β : Fin m →₀ ℕ) (γ : Fin m →₀ ℕ),
            0 ≤ MvPowerSeries.coeff γ (∏ j ∈ u, ((G j).truncTotal N).toMvPowerSeries ^ β j) ∧
            MvPowerSeries.coeff γ (∏ j ∈ u, ((G j).truncTotal N).toMvPowerSeries ^ β j) ≤
              MvPowerSeries.coeff γ (∏ j ∈ u, G j ^ β j) := by
          intro u
          induction u using Finset.induction_on with
          | empty =>
            intro β γ
            simp only [Finset.prod_empty, MvPowerSeries.coeff_one]
            split_ifs <;> exact ⟨by positivity, le_rfl⟩
          | @insert a u ha ih =>
            intro β γ
            rw [Finset.prod_insert ha, Finset.prod_insert ha, MvPowerSeries.coeff_mul,
              MvPowerSeries.coeff_mul]
            have hpow_le : ∀ (c : ℕ) (δ : Fin m →₀ ℕ),
                0 ≤ MvPowerSeries.coeff δ (((G a).truncTotal N).toMvPowerSeries ^ c) ∧
                MvPowerSeries.coeff δ (((G a).truncTotal N).toMvPowerSeries ^ c) ≤
                  MvPowerSeries.coeff δ (G a ^ c) := by
              intro c
              induction c with
              | zero =>
                intro δ
                simp only [pow_zero, MvPowerSeries.coeff_one]
                split_ifs <;> exact ⟨by positivity, le_rfl⟩
              | succ c ihc =>
                intro δ
                rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
                refine ⟨Finset.sum_nonneg fun r _ ↦ mul_nonneg (ihc r.1).1 (hfin_G_nn a r.2),
                  Finset.sum_le_sum fun r _ ↦ mul_le_mul (ihc r.1).2 (hfin_G a r.2)
                    (hfin_G_nn a r.2) ((ihc r.1).1.trans (ihc r.1).2)⟩
            refine ⟨Finset.sum_nonneg fun q _ ↦
                mul_nonneg (hpow_le (β a) q.1).1 (ih β q.2).1,
              Finset.sum_le_sum fun q _ ↦ mul_le_mul (hpow_le (β a) q.1).2 (ih β q.2).2
                (ih β q.2).1 ((hpow_le (β a) q.1).1.trans (hpow_le (β a) q.1).2)⟩
        have hsum_eq : (∑ᶠ β : Fin m →₀ ℕ,
            MvPowerSeries.coeff β ((F k).truncTotal N).toMvPowerSeries *
              MvPowerSeries.coeff d (∏ j : Fin m, ((G j).truncTotal N).toMvPowerSeries ^ β j)) =
            ∑ β ∈ ((F k).truncTotal N).support,
              MvPowerSeries.coeff β ((F k).truncTotal N).toMvPowerSeries *
                MvPowerSeries.coeff d
                  (∏ j : Fin m, ((G j).truncTotal N).toMvPowerSeries ^ β j) := by
          refine finsum_eq_sum_of_support_subset _ fun β hβ ↦ ?_
          rw [Function.mem_support] at hβ
          rw [Finset.mem_coe, MvPolynomial.mem_support_iff]
          intro h0
          apply hβ
          rw [MvPolynomial.coeff_coe, h0, zero_mul]
        have hprod_fintype : ∀ (β : Fin m →₀ ℕ) (u : Fin m → MvPowerSeries (Fin m) ℝ),
            (β.prod fun j c ↦ u j ^ c) = ∏ j : Fin m, u j ^ β j := by
          intro β u
          rw [Finsupp.prod]
          refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
          rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
        simp only [one_mul, smul_eq_mul, hprod_fintype]
        rw [hsum_eq]
        have hfin_rhs : ∀ β ∈ ((F k).truncTotal N).support,
            MvPowerSeries.coeff β ((F k).truncTotal N).toMvPowerSeries *
              MvPowerSeries.coeff d (∏ j : Fin m, ((G j).truncTotal N).toMvPowerSeries ^ β j) ≤
            MvPowerSeries.coeff β (F k) * MvPowerSeries.coeff d (∏ j : Fin m, G j ^ β j) := by
          intro β _
          exact mul_le_mul (hfin_F β) (hprod_le Finset.univ β d).2
            (hprod_le Finset.univ β d).1 (hF_nn k β)
        have hhas_rhs := MvPowerSeries.coeff_subst_finite
          (MvPowerSeries.hasSubst_of_constantCoeff_zero hG0) (F k) d
        simp only [smul_eq_mul, hprod_fintype] at hhas_rhs
        rw [finsum_eq_sum _ hhas_rhs]
        refine (Finset.sum_le_sum hfin_rhs).trans ?_
        classical
        rw [← Finset.sum_filter_ne_zero]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun β hβ ↦ hhas_rhs.mem_toFinset.mpr (Finset.mem_filter.mp hβ).2)
          fun β _ _ ↦
            mul_nonneg (hF_nn k β) ((hprod_le Finset.univ β d).1.trans (hprod_le Finset.univ β d).2)
      · exact le_rfl
    have happrox_poly : ∀ N : ℕ,
        approx N =
          (MvPolynomial.X k * MvPolynomial.aeval (fun j ↦ (G j).truncTotal N)
            ((F k).truncTotal N)).toMvPowerSeries := by
      intro N
      dsimp only [approx]
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, MvPowerSeries.subst_coe]
      congr 1
      induction ((F k).truncTotal N) using MvPolynomial.induction_on with
      | C a => simp [MvPolynomial.coe_C]; rfl
      | add p₁ p₂ hp₁ hp₂ => simp [map_add, MvPolynomial.coe_add, hp₁, hp₂]
      | mul_X p₁ j hp₁ => simp [map_mul, MvPolynomial.coe_mul, hp₁]
    have hdeg_of_mem_trunc : ∀ {P : MvPowerSeries (Fin m) ℝ} {N : ℕ} {α : Fin m →₀ ℕ},
        α ∈ (P.truncTotal N).support → α.degree < N := by
      intro P N α hα
      by_contra hnot
      exact MvPolynomial.mem_support_iff.mp hα
        (MvPowerSeries.coeff_truncTotal_eq_zero P (not_lt.mp hnot))
    have hK_eq_approx : ∀ (K : Finset (Fin m →₀ ℕ)),
        let N : ℕ := (K.sup fun α ↦ α.degree) + 2
        ∑ α ∈ K, MvPowerSeries.coeff α Rhs * ∏ j : Fin m, s j ^ α j =
          ∑ α ∈ K, MvPowerSeries.coeff α (approx N) * ∏ j : Fin m, s j ^ α j := by
      intro K N
      refine Finset.sum_congr rfl fun α hα ↦ ?_
      congr 1
      have hsup : α.degree ≤ K.sup fun α ↦ α.degree := Finset.le_sup hα
      have hdeg : α.degree < N := Nat.lt_of_le_of_lt hsup (Nat.lt_add_of_pos_right (by omega))
      dsimp only [approx, Rhs]
      rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_monomial_mul]
      split_ifs with hle
      · have hd_le : (α - Finsupp.single k 1).degree ≤ α.degree :=
          Finsupp.degree_mono tsub_le_self
        have hd_deg : (α - Finsupp.single k 1).degree < N := lt_of_le_of_lt hd_le hdeg
        have htr : ((F k).subst G).truncTotal N =
            (((F k).truncTotal N).toMvPowerSeries.subst
              (fun j ↦ ((G j).truncTotal N).toMvPowerSeries)).truncTotal N :=
          MvPowerSeries.truncTotal_subst hG0
        have h1 := congr_arg (fun p : MvPolynomial (Fin m) ℝ ↦ p.coeff (α - Finsupp.single k 1)) htr
        rw [MvPowerSeries.coeff_truncTotal _ hd_deg,
          MvPowerSeries.coeff_truncTotal _ hd_deg] at h1
        simp only [one_mul]
        exact h1
      · rfl
    have heval_comp : (MvPolynomial.eval s).comp (algebraMap ℝ (MvPolynomial (Fin m) ℝ)) =
        RingHom.id ℝ := by
      ext x
      simp
    have hRhs_sum_s : Summable (fun α : Fin m →₀ ℕ ↦
        MvPowerSeries.coeff α Rhs * ∏ j : Fin m, s j ^ α j) := by
      refine summable_of_sum_le (c := (1 : ℝ))
        (fun α ↦ mul_nonneg (hRhs_nn α) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hs j).1 _))
        fun K ↦ ?_
      let N : ℕ := (K.sup fun α ↦ α.degree) + 2
      rw [hK_eq_approx K]
      let P : MvPolynomial (Fin m) ℝ := (F k).truncTotal N
      let Q : Fin m → MvPolynomial (Fin m) ℝ := fun j ↦ (G j).truncTotal N
      have hsum_le_poly : ∑ α ∈ K, MvPowerSeries.coeff α (approx N) * ∏ j : Fin m, s j ^ α j ≤
          MvPolynomial.eval s (MvPolynomial.X k * MvPolynomial.aeval Q P) := by
        have hrew : ∀ α ∈ K, MvPowerSeries.coeff α (approx N) * ∏ j : Fin m, s j ^ α j =
            (MvPolynomial.X k * MvPolynomial.aeval Q P).coeff α * ∏ j : Fin m, s j ^ α j := by
          intro α _
          rw [← MvPolynomial.coeff_coe, ← happrox_poly N]
        rw [Finset.sum_congr rfl hrew, MvPolynomial.eval_eq']
        classical
        rw [← Finset.sum_filter_ne_zero]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun α hα ↦ ?_) fun α _ _ ↦ ?_
        · exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul (Finset.mem_filter.mp hα).2)
        · rw [← MvPolynomial.coeff_coe, ← happrox_poly N]
          exact mul_nonneg (happrox_nn N α) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hs j).1 _)
      refine hsum_le_poly.trans ?_
      simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_def, MvPolynomial.eval_eval₂,
        heval_comp]
      have hQ_eval : ∀ j : Fin m, MvPolynomial.eval s (Q j) ∈ Set.Icc (0 : ℝ) 1 := by
        intro j
        refine ⟨?_, ?_⟩
        · rw [eval_truncTotal_eq_sum]
          exact Finset.sum_nonneg fun α _ ↦
            mul_nonneg (hG_nn j α) (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l).1 _)
        · calc
            MvPolynomial.eval s (Q j)
              ≤ ∑' α : Fin m →₀ ℕ, MvPowerSeries.coeff α (G j) * ∏ l : Fin m, s l ^ α l := by
                  rw [eval_truncTotal_eq_sum]
                  exact (hG_sum_s j).sum_le_tsum _ fun α _ ↦
                    mul_nonneg (hG_nn j α) (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l).1 _)
            _ = multitypeProgenyPGF offspring j s := hG_eval_s j
            _ ≤ 1 := hG_pg_le_one j
      calc
        s k * MvPolynomial.eval (fun j ↦ MvPolynomial.eval s (Q j)) P
          ≤ s k * ∑' α : Fin m →₀ ℕ, MvPowerSeries.coeff α (F k) *
              ∏ j : Fin m, MvPolynomial.eval s (Q j) ^ α j := by
              refine mul_le_mul_of_nonneg_left ?_ (hs k).1
              have hF_q : Summable (fun α : Fin m →₀ ℕ ↦
                  MvPowerSeries.coeff α (F k) * ∏ j : Fin m, MvPolynomial.eval s (Q j) ^ α j) := by
                refine (hF_sum k).of_nonneg_of_le
                  (fun _ ↦ mul_nonneg (hF_nn k _)
                    (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hQ_eval j).1 _))
                  fun α ↦ ?_
                simpa using mul_le_mul_of_nonneg_left
                  (Finset.prod_le_one₀ (fun j _ ↦ pow_nonneg (hQ_eval j).1 _)
                    (fun j _ ↦ pow_le_one₀ (hQ_eval j).1 (hQ_eval j).2)) (hF_nn k α)
              rw [eval_truncTotal_eq_sum]
              exact hF_q.sum_le_tsum _ fun α _ ↦
                mul_nonneg (hF_nn k α) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hQ_eval j).1 _)
        _ ≤ s k * 1 := by
              refine mul_le_mul_of_nonneg_left ?_ (hs k).1
              have hF_q_eq : (∑' α : Fin m →₀ ℕ,
                  MvPowerSeries.coeff α (F k) * ∏ j : Fin m, MvPolynomial.eval s (Q j) ^ α j) =
                  multitypeOffspringPGF offspring k
                    (fun j ↦ MvPolynomial.eval s (Q j)) := by
                rw [← e.tsum_eq, multitypeOffspringPGF_def]
                rfl
              rw [hF_q_eq]
              exact hF_off_le_one _ hQ_eval
        _ ≤ 1 := by linarith [(hs k).2]
    refine ⟨hRhs_sum_s, ?_⟩
    have happrox_sum_s : ∀ N : ℕ,
        Summable (fun α : Fin m →₀ ℕ ↦
          MvPowerSeries.coeff α (approx N) * ∏ j : Fin m, s j ^ α j) := fun N ↦
      hRhs_sum_s.of_nonneg_of_le
        (fun α ↦ mul_nonneg (happrox_nn N α) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hs j).1 _))
        fun α ↦ mul_le_mul_of_nonneg_right (happrox_coeff_le N α)
          (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hs j).1 _)
    have happrox_eval : ∀ N : ℕ,
        (∑' α : Fin m →₀ ℕ, MvPowerSeries.coeff α (approx N) * ∏ j : Fin m, s j ^ α j) =
          s k * MvPolynomial.eval (fun j ↦ MvPolynomial.eval s ((G j).truncTotal N))
            ((F k).truncTotal N) := by
      intro N
      let P : MvPolynomial (Fin m) ℝ := (F k).truncTotal N
      let Q : Fin m → MvPolynomial (Fin m) ℝ := fun j ↦ (G j).truncTotal N
      let Rpoly : MvPolynomial (Fin m) ℝ := MvPolynomial.X k * MvPolynomial.aeval Q P
      rw [tsum_eq_sum (s := Rpoly.support) (fun α hα ↦ by
        rw [happrox_poly N, MvPolynomial.coeff_coe,
          MvPolynomial.notMem_support_iff.mp hα, zero_mul])]
      have hsum_poly : ∑ α ∈ Rpoly.support,
          MvPowerSeries.coeff α (approx N) * ∏ j : Fin m, s j ^ α j =
          MvPolynomial.eval s Rpoly := by
        rw [MvPolynomial.eval_eq']
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [happrox_poly N, MvPolynomial.coeff_coe]
      rw [hsum_poly]
      dsimp only [Rpoly, P, Q]
      simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_def, MvPolynomial.eval_eval₂,
        heval_comp]
      rfl
    apply le_antisymm
    · refine hRhs_sum_s.tsum_le_of_sum_le fun K ↦ ?_
      let N : ℕ := (K.sup fun α ↦ α.degree) + 2
      rw [hK_eq_approx K]
      calc
        ∑ α ∈ K, MvPowerSeries.coeff α (approx N) * ∏ j : Fin m, s j ^ α j
          ≤ ∑' α : Fin m →₀ ℕ, MvPowerSeries.coeff α (approx N) * ∏ j : Fin m, s j ^ α j :=
              (happrox_sum_s N).sum_le_tsum _ fun α _ ↦
                mul_nonneg (happrox_nn N α) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hs j).1 _)
        _ = s k * MvPolynomial.eval (fun j ↦ MvPolynomial.eval s ((G j).truncTotal N))
              ((F k).truncTotal N) := happrox_eval N
        _ ≤ s k * ∑' α : Fin m →₀ ℕ, MvPowerSeries.coeff α (F k) *
              ∏ j : Fin m, multitypeProgenyPGF offspring j s ^ α j := by
              refine mul_le_mul_of_nonneg_left ?_ (hs k).1
              have hmono : MvPolynomial.eval (fun j ↦ MvPolynomial.eval s ((G j).truncTotal N))
                  ((F k).truncTotal N) ≤
                  MvPolynomial.eval (fun j ↦ multitypeProgenyPGF offspring j s)
                    ((F k).truncTotal N) := by
                rw [eval_truncTotal_eq_sum, eval_truncTotal_eq_sum]
                refine Finset.sum_le_sum fun α _ ↦ ?_
                have hG_trunc_nn : ∀ j : Fin m,
                    0 ≤ MvPolynomial.eval s ((G j).truncTotal N) := by
                  intro j
                  rw [eval_truncTotal_eq_sum]
                  exact Finset.sum_nonneg fun β _ ↦
                    mul_nonneg (hG_nn j β) (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l).1 _)
                refine mul_le_mul_of_nonneg_left
                  (Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (hG_trunc_nn j) (α j)) fun j _ ↦ ?_)
                  (hF_nn k α)
                refine pow_le_pow_left₀ (hG_trunc_nn j) ?_ _
                rw [← hG_eval_s j, eval_truncTotal_eq_sum]
                exact (hG_sum_s j).sum_le_tsum _ fun β _ ↦
                  mul_nonneg (hG_nn j β) (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l).1 _)
              refine hmono.trans ?_
              rw [eval_truncTotal_eq_sum]
              exact hF_sum_g.sum_le_tsum _ fun α _ ↦
                mul_nonneg (hF_nn k α) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hG_pg_nn j) _)
        _ = s k * multitypeOffspringPGF offspring k
              (fun j ↦ multitypeProgenyPGF offspring j s) := by rw [hF_eval_g]
    · rw [← hF_eval_g]
      have hlim_M : Tendsto (fun M : ℕ ↦
          s k * MvPolynomial.eval (fun j ↦ multitypeProgenyPGF offspring j s)
            ((F k).truncTotal M))
          atTop
          (𝓝 (s k * ∑' α : Fin m →₀ ℕ, MvPowerSeries.coeff α (F k) *
            ∏ j : Fin m, multitypeProgenyPGF offspring j s ^ α j)) :=
        tendsto_const_nhds.mul (tendsto_eval_truncTotal (hF_nn k) hG_pg_nn hF_sum_g)
      refine le_of_tendsto' hlim_M fun M ↦ ?_
      have hlim_N : Tendsto (fun N : ℕ ↦
          s k * MvPolynomial.eval (fun j ↦ MvPolynomial.eval s ((G j).truncTotal N))
            ((F k).truncTotal M))
          atTop
          (𝓝 (s k *
            MvPolynomial.eval (fun j ↦ multitypeProgenyPGF offspring j s)
              ((F k).truncTotal M))) := by
        refine tendsto_const_nhds.mul ?_
        have hcont : Continuous (fun g : Fin m → ℝ ↦ MvPolynomial.eval g ((F k).truncTotal M)) := by
          simp only [MvPolynomial.eval_eq']
          fun_prop
        refine (hcont.tendsto _).comp (tendsto_pi_nhds.mpr fun j ↦ ?_)
        rw [← hG_eval_s j]
        exact tendsto_eval_truncTotal (hG_nn j) (fun l ↦ (hs l).1) (hG_sum_s j)
      refine le_of_tendsto hlim_N ?_
      filter_upwards [eventually_ge_atTop M] with N hMN
      have hle1 : s k * MvPolynomial.eval (fun j ↦ MvPolynomial.eval s ((G j).truncTotal N))
          ((F k).truncTotal M) ≤
          s k * MvPolynomial.eval (fun j ↦ MvPolynomial.eval s ((G j).truncTotal N))
            ((F k).truncTotal N) :=
        mul_le_mul_of_nonneg_left
          (eval_truncTotal_mono (hF_nn k) (fun j ↦ by
            rw [eval_truncTotal_eq_sum]
            exact Finset.sum_nonneg fun β _ ↦
              mul_nonneg (hG_nn j β) (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l).1 _)) hMN)
          (hs k).1
      rw [← happrox_eval N] at hle1
      exact hle1.trans ((happrox_sum_s N).tsum_le_tsum
        (fun α ↦ mul_le_mul_of_nonneg_right (happrox_coeff_le N α)
          (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hs j).1 _)) hRhs_sum_s)
  refine eq_of_nonneg_coeff_eval_eq_on_Icc (hG_nn k) hRhs_nn (hG_sum k) ?_ fun s hs ↦ ?_
  · have h1 := (hRhs_eval (fun _ ↦ 1) (fun _ ↦ ⟨zero_le_one, le_rfl⟩)).1
    simpa using h1
  · rw [(hRhs_eval s hs).2]
    have hG_eval_s : (∑' α : Fin m →₀ ℕ, MvPowerSeries.coeff α (G k) * ∏ j : Fin m, s j ^ α j) =
        multitypeProgenyPGF offspring k s := by
      rw [← e.tsum_eq, multitypeProgenyPGF_def]
      rfl
    rw [hG_eval_s, multitypeProgenyPGF_eq_mul_offspringPGF offspring k hs]

/-- Identity `coagProgenySeries = MvPowerSeries.multivariateLagrange coagOffspringSeries`
connecting the multitype coagulation branching process to formal multivariate Lagrange inversion. -/
theorem coagProgenySeries_eq_multivariateLagrange {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) (t : ℝ) :
    coagProgenySeries A p t = MvPowerSeries.multivariateLagrange (coagOffspringSeries A p t) :=
  multitypeProgenySeries_eq_multivariateLagrange (coagOffspringPMF A p t)

private noncomputable def coagPolyPicard {m : ℕ} (F : Fin m → MvPowerSeries (Fin m) ℝ) :
    ℕ → Fin m → MvPolynomial (Fin m) ℝ
  | 0, _ => 0
  | d + 1, i =>
    MvPolynomial.X i * MvPolynomial.aeval (coagPolyPicard F d) ((F i).truncTotal (d + 1))

private lemma coagPolyPicard_coe_succ {m : ℕ} (F : Fin m → MvPowerSeries (Fin m) ℝ)
    (d : ℕ) (i : Fin m) :
    (coagPolyPicard F (d + 1) i : MvPowerSeries (Fin m) ℝ) =
      MvPowerSeries.X i * ((F i).truncTotal (d + 1)).toMvPowerSeries.subst
        (fun j ↦ (coagPolyPicard F d j : MvPowerSeries (Fin m) ℝ)) := by
  dsimp only [coagPolyPicard]
  rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, MvPowerSeries.subst_coe]
  congr 1
  induction ((F i).truncTotal (d + 1)) using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.coe_C]; rfl
  | add p₁ p₂ hp₁ hp₂ => simp [map_add, MvPolynomial.coe_add, hp₁, hp₂]
  | mul_X p₁ j hp₁ => simp [map_mul, MvPolynomial.coe_mul, hp₁]

private lemma constantCoeff_coagPolyPicard {m : ℕ} (F : Fin m → MvPowerSeries (Fin m) ℝ) :
    ∀ (d : ℕ) (i : Fin m),
      MvPowerSeries.constantCoeff (coagPolyPicard F d i : MvPowerSeries (Fin m) ℝ) = 0
  | 0, i => by simp [coagPolyPicard]
  | d + 1, i => by
    rw [coagPolyPicard_coe_succ, map_mul, MvPowerSeries.constantCoeff_X, zero_mul]

private lemma coeff_subst_mono_of_nonneg {m : ℕ}
    {P Q : MvPowerSeries (Fin m) ℝ} {u v : Fin m → MvPowerSeries (Fin m) ℝ}
    (hP_nn : ∀ β, 0 ≤ MvPowerSeries.coeff β P)
    (hPQ : ∀ β, MvPowerSeries.coeff β P ≤ MvPowerSeries.coeff β Q)
    (hu_nn : ∀ j β, 0 ≤ MvPowerSeries.coeff β (u j))
    (huv : ∀ j β, MvPowerSeries.coeff β (u j) ≤ MvPowerSeries.coeff β (v j))
    (hu0 : ∀ j, MvPowerSeries.constantCoeff (u j) = 0)
    (hv0 : ∀ j, MvPowerSeries.constantCoeff (v j) = 0)
    (d : Fin m →₀ ℕ) :
    0 ≤ MvPowerSeries.coeff d (P.subst u) ∧
      MvPowerSeries.coeff d (P.subst u) ≤ MvPowerSeries.coeff d (Q.subst v) := by
  classical
  have hprod_le : ∀ (s : Finset (Fin m)) (β : Fin m →₀ ℕ) (γ : Fin m →₀ ℕ),
      0 ≤ MvPowerSeries.coeff γ (∏ j ∈ s, u j ^ β j) ∧
      MvPowerSeries.coeff γ (∏ j ∈ s, u j ^ β j) ≤
        MvPowerSeries.coeff γ (∏ j ∈ s, v j ^ β j) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro β γ
      simp only [Finset.prod_empty, MvPowerSeries.coeff_one]
      split_ifs <;> exact ⟨by positivity, le_rfl⟩
    | @insert a s ha ih =>
      intro β γ
      rw [Finset.prod_insert ha, Finset.prod_insert ha, MvPowerSeries.coeff_mul,
        MvPowerSeries.coeff_mul]
      have hpow_le : ∀ (c : ℕ) (δ : Fin m →₀ ℕ),
          0 ≤ MvPowerSeries.coeff δ (u a ^ c) ∧
          MvPowerSeries.coeff δ (u a ^ c) ≤ MvPowerSeries.coeff δ (v a ^ c) := by
        intro c
        induction c with
        | zero =>
          intro δ
          simp only [pow_zero, MvPowerSeries.coeff_one]
          split_ifs <;> exact ⟨by positivity, le_rfl⟩
        | succ c ihc =>
          intro δ
          rw [pow_succ, pow_succ, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
          refine ⟨Finset.sum_nonneg fun r _ ↦ mul_nonneg (ihc r.1).1 (hu_nn a r.2),
            Finset.sum_le_sum fun r _ ↦ mul_le_mul (ihc r.1).2 (huv a r.2) (hu_nn a r.2)
              ((ihc r.1).1.trans (ihc r.1).2)⟩
      refine ⟨Finset.sum_nonneg fun q _ ↦ mul_nonneg (hpow_le (β a) q.1).1 (ih β q.2).1,
        Finset.sum_le_sum fun q _ ↦ mul_le_mul (hpow_le (β a) q.1).2 (ih β q.2).2
          (ih β q.2).1 ((hpow_le (β a) q.1).1.trans (hpow_le (β a) q.1).2)⟩
  have hprod_fintype : ∀ (β : Fin m →₀ ℕ) (w : Fin m → MvPowerSeries (Fin m) ℝ),
      (β.prod fun j c ↦ w j ^ c) = ∏ j : Fin m, w j ^ β j := by
    intro β w
    rw [Finsupp.prod]
    refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hj, pow_zero]
  rw [MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hu0),
    MvPowerSeries.coeff_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hv0)]
  have hhasP :=
    MvPowerSeries.coeff_subst_finite (MvPowerSeries.hasSubst_of_constantCoeff_zero hu0) P d
  have hhasQ :=
    MvPowerSeries.coeff_subst_finite (MvPowerSeries.hasSubst_of_constantCoeff_zero hv0) Q d
  simp only [smul_eq_mul, hprod_fintype] at hhasP hhasQ ⊢
  refine ⟨finsum_nonneg fun β ↦ mul_nonneg (hP_nn β) (hprod_le Finset.univ β d).1, ?_⟩
  let S : Finset (Fin m →₀ ℕ) := hhasP.toFinset ∪ hhasQ.toFinset
  rw [finsum_eq_sum_of_support_subset _ (fun β hβ ↦ Finset.mem_union_left _
      (hhasP.mem_toFinset.mpr (Function.mem_support.mp hβ))),
    finsum_eq_sum_of_support_subset _ (fun β hβ ↦ Finset.mem_union_right _
      (hhasQ.mem_toFinset.mpr (Function.mem_support.mp hβ)))]
  refine Finset.sum_le_sum fun β _ ↦ mul_le_mul (hPQ β) (hprod_le Finset.univ β d).2
    (hprod_le Finset.univ β d).1 ((hP_nn β).trans (hPQ β))

private lemma coeff_coagPolyPicard_props {m : ℕ}
    {F G : Fin m → MvPowerSeries (Fin m) ℝ}
    (hF_nn : ∀ j α, 0 ≤ MvPowerSeries.coeff α (F j))
    (hG_nn : ∀ j α, 0 ≤ MvPowerSeries.coeff α (G j))
    (hG0 : ∀ j, MvPowerSeries.constantCoeff (G j) = 0)
    (hG_fix : ∀ k, G k = MvPowerSeries.X k * (F k).subst G) :
    ∀ (d : ℕ) (i : Fin m) (α : Fin m →₀ ℕ),
      0 ≤ (coagPolyPicard F d i).coeff α ∧
      (coagPolyPicard F d i).coeff α ≤ MvPowerSeries.coeff α (G i) ∧
      (α.degree ≤ d → (coagPolyPicard F d i).coeff α = MvPowerSeries.coeff α (G i))
  | 0, i, α => by
    refine ⟨le_rfl, hG_nn i α, fun hdeg ↦ ?_⟩
    have hα0 : α = 0 := by
      ext j
      have hj : α j ≤ α.degree := by
        by_cases hjs : j ∈ α.support
        · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hjs
        · rw [Finsupp.notMem_support_iff.mp hjs]
          exact Nat.zero_le _
      exact Nat.eq_zero_of_le_zero (hj.trans hdeg)
    subst hα0
    simp [coagPolyPicard, MvPowerSeries.coeff_zero_eq_constantCoeff, hG0 i]
  | d + 1, i, α => by
    have ih := coeff_coagPolyPicard_props hF_nn hG_nn hG0 hG_fix d
    rw [← MvPolynomial.coeff_coe, coagPolyPicard_coe_succ]
    conv_rhs => rw [hG_fix i]
    classical
    rw [MvPowerSeries.X_def, MvPowerSeries.coeff_monomial_mul, MvPowerSeries.coeff_monomial_mul]
    split_ifs with hle
    · simp only [one_mul]
      let α' := α - Finsupp.single i 1
      have hfin_nn : ∀ β, 0 ≤ MvPowerSeries.coeff β ((F i).truncTotal (d + 1)).toMvPowerSeries :=
        fun β ↦ by
          rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_ite]
          split_ifs
          · exact hF_nn i β
          · exact le_rfl
      have hfin_le : ∀ β, MvPowerSeries.coeff β ((F i).truncTotal (d + 1)).toMvPowerSeries ≤
          MvPowerSeries.coeff β (F i) := fun β ↦ by
        rw [MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal_eq_ite]
        split_ifs
        · exact le_rfl
        · exact hF_nn i β
      have hm := coeff_subst_mono_of_nonneg hfin_nn hfin_le
        (fun j β ↦ by rw [MvPolynomial.coeff_coe]; exact (ih j β).1)
        (fun j β ↦ by rw [MvPolynomial.coeff_coe]; exact (ih j β).2.1)
        (constantCoeff_coagPolyPicard F d) hG0 α'
      refine ⟨hm.1, hm.2, fun hdeg ↦ ?_⟩
      have hsub_add : α' + Finsupp.single i 1 = α := tsub_add_cancel_of_le hle
      have hdeg' : α'.degree < d + 1 := by
        have hadd : α'.degree + 1 = α.degree := by
          conv_rhs => rw [← hsub_add, map_add, Finsupp.degree_single]
        omega
      have htrG : ((F i).subst G).truncTotal (d + 1) =
          (((F i).truncTotal (d + 1)).toMvPowerSeries.subst
            (fun j ↦ ((G j).truncTotal (d + 1)).toMvPowerSeries)).truncTotal (d + 1) :=
        MvPowerSeries.truncTotal_subst hG0
      have htrP :
          (((F i).truncTotal (d + 1)).toMvPowerSeries.subst
            (fun j ↦ (coagPolyPicard F d j : MvPowerSeries (Fin m) ℝ))).truncTotal (d + 1) =
          ((((F i).truncTotal (d + 1)).toMvPowerSeries.truncTotal (d + 1)).toMvPowerSeries.subst
            (fun j ↦
              ((coagPolyPicard F d j : MvPowerSeries (Fin m) ℝ).truncTotal
                (d + 1)).toMvPowerSeries)).truncTotal (d + 1) :=
        MvPowerSeries.truncTotal_subst (constantCoeff_coagPolyPicard F d)
      have htruncF :
          ((F i).truncTotal (d + 1)).toMvPowerSeries.truncTotal (d + 1) =
            (F i).truncTotal (d + 1) := by
        ext β
        by_cases hβ : β.degree < d + 1
        · rw [MvPowerSeries.coeff_truncTotal _ hβ, MvPolynomial.coeff_coe,
            MvPowerSeries.coeff_truncTotal _ hβ]
        · rw [MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hβ),
            MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hβ)]
      have htruncGP :
          (fun j ↦ ((G j).truncTotal (d + 1)).toMvPowerSeries) =
            fun j ↦ ((coagPolyPicard F d j : MvPowerSeries (Fin m) ℝ).truncTotal
              (d + 1)).toMvPowerSeries := by
        funext j
        ext β
        by_cases hβ : β.degree < d + 1
        · simp only [MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hβ]
          exact (ih j β).2.2 (Nat.lt_succ_iff.mp hβ) |>.symm
        · simp only [MvPolynomial.coeff_coe,
            MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hβ)]
      rw [htruncF, ← htruncGP, ← htrG] at htrP
      have hcoeff := congr_arg (fun q : MvPolynomial (Fin m) ℝ ↦ q.coeff α') htrP
      rwa [MvPowerSeries.coeff_truncTotal _ hdeg', MvPowerSeries.coeff_truncTotal _ hdeg'] at hcoeff
    · exact ⟨le_rfl, le_rfl, fun _ ↦ rfl⟩

private lemma summable_fin_prod_of_nonneg :
    ∀ {m : ℕ} {f : Fin m → ℕ → ℝ}, (∀ j k, 0 ≤ f j k) → (∀ j, Summable (f j)) →
      Summable (fun y : Fin m → ℕ ↦ ∏ j : Fin m, f j (y j))
  | 0, f, _, _ => by
    have hfun : (fun y : Fin 0 → ℕ ↦ ∏ j : Fin 0, f j (y j)) = fun _ ↦ (1 : ℝ) := by
      ext y; simp
    rw [hfun]
    exact (hasSum_unique _).summable
  | m + 1, f, hf, hsum => by
    let e : ℕ × (Fin m → ℕ) ≃ (Fin (m + 1) → ℕ) := Fin.consEquiv (fun _ ↦ ℕ)
    have ih := summable_fin_prod_of_nonneg (f := fun j ↦ f j.succ)
      (fun j ↦ hf j.succ) (fun j ↦ hsum j.succ)
    have hprod : Summable (fun p : ℕ × (Fin m → ℕ) ↦ f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j)) :=
      (hsum 0).mul_of_nonneg ih (hf 0) fun y ↦ Finset.prod_nonneg fun j _ ↦ hf j.succ (y j)
    refine e.summable_iff.mp (hprod.congr fun ⟨k, y⟩ ↦ ?_)
    simp [e, Fin.prod_univ_succ]

/-- Summability and closed-form evaluation of `coagOffspringSeries A p t k` at any nonnegative
vector `u : Fin m → ℝ`. -/
theorem summable_coagOffspringSeries_eval {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} {t : ℝ} (ht : 0 ≤ t) (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i)
    (k : Fin m) {u : Fin m → ℝ} (hu : ∀ j : Fin m, 0 ≤ u j) :
    Summable (fun α : Fin m →₀ ℕ ↦
      MvPowerSeries.coeff α (coagOffspringSeries A p t k) * ∏ j : Fin m, u j ^ α j) ∧
    (∑' α : Fin m →₀ ℕ,
      MvPowerSeries.coeff α (coagOffspringSeries A p t k) * ∏ j : Fin m, u j ^ α j) =
      ∏ l : Fin m, Real.exp (t * A k l * p l * (u l - 1)) := by
  let e : (Fin m → ℕ) ≃ (Fin m →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  let f : Fin m → ℕ → ℝ := fun l r ↦
    Real.exp (-(t * A k l * p l)) * ((t * A k l * p l * u l) ^ r / (r ! : ℝ))
  have hf_nn : ∀ l r, 0 ≤ f l r := fun l r ↦ by
    have h1 := mul_nonneg (mul_nonneg (mul_nonneg ht (hA k l)) (hp l)) (hu l)
    dsimp only [f]
    positivity
  have hf_sum : ∀ l : Fin m, Summable (f l) := fun l ↦
    (Real.summable_pow_div_factorial (t * A k l * p l * u l)).mul_left _
  have hprod_sum : Summable (fun y : Fin m → ℕ ↦ ∏ l : Fin m, f l (y l)) :=
    summable_fin_prod_of_nonneg hf_nn hf_sum
  have hterm_eq : ∀ y : Fin m → ℕ,
      MvPowerSeries.coeff (e y) (coagOffspringSeries A p t k) * ∏ l : Fin m, u l ^ (e y l) =
        ∏ l : Fin m, f l (y l) := fun y ↦ by
    have heval : MvPowerSeries.coeff (e y) (coagOffspringSeries A p t k) =
        ((coagOffspringPMF A p t k) y).toReal := rfl
    rw [heval, coagOffspringPMF_apply ht hA hp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hel : e y l = y l := rfl
    rw [hel, mul_pow]
    dsimp only [f]
    ring
  have hsum : Summable (fun α : Fin m →₀ ℕ ↦
      MvPowerSeries.coeff α (coagOffspringSeries A p t k) * ∏ j : Fin m, u j ^ α j) :=
    e.summable_iff.mp (hprod_sum.congr fun y ↦ (hterm_eq y).symm)
  refine ⟨hsum, ?_⟩
  rw [← e.tsum_eq, ← multitypeOffspringPGF_coagOffspringPMF ht hA hp k u, multitypeOffspringPGF_def]
  rfl

/-- Sufficient majorant criterion for convergence of the total progeny PGF at any nonnegative
argument `s : Fin m → ℝ`. -/
theorem summable_coagProgenyProb_of_majorant {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} {t : ℝ} (ht : 0 ≤ t) (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i)
    {s y : Fin m → ℝ} (hs : ∀ j : Fin m, 0 ≤ s j) (hy : ∀ j : Fin m, 0 ≤ y j)
    (hmaj : ∀ i : Fin m, s i * ∏ l : Fin m, Real.exp (t * A i l * p l * (y l - 1)) ≤ y i)
    (k : Fin m) :
    Summable (fun n : Fin m → ℕ ↦ coagProgenyProb A p t k n * ∏ l : Fin m, s l ^ n l) ∧
      coagProgenyPGF A p t k s ≤ y k := by
  let F := coagOffspringSeries A p t
  let G := coagProgenySeries A p t
  have hF_nn : ∀ j α, 0 ≤ MvPowerSeries.coeff α (F j) := coeff_coagOffspringSeries_nonneg A p t
  have hG_nn : ∀ j α, 0 ≤ MvPowerSeries.coeff α (G j) := coeff_coagProgenySeries_nonneg A p t
  have hG0 : ∀ j, MvPowerSeries.constantCoeff (G j) = 0 := fun j ↦ by
    change coagProgenyProb A p t j 0 = 0
    exact coagProgenyProb_zero A p t j
  have hG_fix : ∀ j, G j = MvPowerSeries.X j * (F j).subst G := by
    intro j
    dsimp only [G, F]
    rw [coagProgenySeries_eq_multivariateLagrange A p t]
    exact MvPowerSeries.multivariateLagrange_eq_X_mul_subst (coagOffspringSeries A p t) j
  have hprops := coeff_coagPolyPicard_props hF_nn hG_nn hG0 hG_fix
  have heval_le : ∀ (d : ℕ) (i : Fin m),
      0 ≤ MvPolynomial.eval s (coagPolyPicard F d i) ∧
      MvPolynomial.eval s (coagPolyPicard F d i) ≤ y i := by
    intro d
    induction d with
    | zero =>
      intro i
      simpa [coagPolyPicard] using hy i
    | succ d ih =>
      intro i
      refine ⟨?_, ?_⟩
      · rw [MvPolynomial.eval_eq']
        exact Finset.sum_nonneg fun α _ ↦
          mul_nonneg (hprops (d + 1) i α).1 (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hs j) _)
      · dsimp only [coagPolyPicard]
        simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_def, MvPolynomial.eval_eval₂]
        have heval_comp : (MvPolynomial.eval s).comp (algebraMap ℝ (MvPolynomial (Fin m) ℝ)) =
            RingHom.id ℝ := by
          ext x; simp
        rw [heval_comp]
        obtain ⟨hF_sum_y, hF_eq_y⟩ := summable_coagOffspringSeries_eval ht hA hp i hy
        have h1 : MvPolynomial.eval (fun j ↦ MvPolynomial.eval s (coagPolyPicard F d j))
            ((F i).truncTotal (d + 1)) ≤
            MvPolynomial.eval y ((F i).truncTotal (d + 1)) := by
          rw [eval_truncTotal_eq_sum, eval_truncTotal_eq_sum]
          refine Finset.sum_le_sum fun α _ ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (ih j).1 _) fun j _ ↦
              pow_le_pow_left₀ (ih j).1 (ih j).2 _)
            (hF_nn i α)
        have h2 : MvPolynomial.eval y ((F i).truncTotal (d + 1)) ≤
            ∏ l : Fin m, Real.exp (t * A i l * p l * (y l - 1)) := by
          rw [← hF_eq_y, eval_truncTotal_eq_sum]
          exact hF_sum_y.sum_le_tsum _ fun α _ ↦
            mul_nonneg (hF_nn i α) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hy j) _)
        calc
          s i * MvPolynomial.eval (fun j ↦ MvPolynomial.eval s (coagPolyPicard F d j))
              ((F i).truncTotal (d + 1))
            ≤ s i * ∏ l : Fin m, Real.exp (t * A i l * p l * (y l - 1)) :=
                mul_le_mul_of_nonneg_left (h1.trans h2) (hs i)
          _ ≤ y i := hmaj i
  have hK_le : ∀ K : Finset (Fin m →₀ ℕ),
      ∑ α ∈ K, MvPowerSeries.coeff α (G k) * ∏ j : Fin m, s j ^ α j ≤ y k := by
    intro K
    let d : ℕ := K.sup fun α ↦ α.degree
    have hrew : ∀ α ∈ K, MvPowerSeries.coeff α (G k) * ∏ j : Fin m, s j ^ α j =
        (coagPolyPicard F d k).coeff α * ∏ j : Fin m, s j ^ α j := fun α hα ↦ by
      rw [(hprops d k α).2.2 (Finset.le_sup hα)]
    rw [Finset.sum_congr rfl hrew]
    classical
    rw [← Finset.sum_filter_ne_zero]
    calc
      ∑ α ∈ K with (coagPolyPicard F d k).coeff α * ∏ j : Fin m, s j ^ α j ≠ 0,
          (coagPolyPicard F d k).coeff α * ∏ j : Fin m, s j ^ α j
        ≤ ∑ α ∈ (coagPolyPicard F d k).support,
            (coagPolyPicard F d k).coeff α * ∏ j : Fin m, s j ^ α j :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun α hα ↦ MvPolynomial.mem_support_iff.mpr
              (left_ne_zero_of_mul (Finset.mem_filter.mp hα).2))
            fun α _ _ ↦ mul_nonneg (hprops d k α).1
              (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hs j) _)
      _ = MvPolynomial.eval s (coagPolyPicard F d k) := (MvPolynomial.eval_eq' _ _).symm
      _ ≤ y k := (heval_le d k).2
  let e : (Fin m → ℕ) ≃ (Fin m →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  have hsum_alpha : Summable (fun α : Fin m →₀ ℕ ↦
      MvPowerSeries.coeff α (G k) * ∏ j : Fin m, s j ^ α j) :=
    summable_of_sum_le
      (fun α ↦ mul_nonneg (hG_nn k α) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hs j) _))
      hK_le
  have hsum_n : Summable (fun n : Fin m → ℕ ↦
      coagProgenyProb A p t k n * ∏ l : Fin m, s l ^ n l) :=
    e.summable_iff.mpr (hsum_alpha.congr fun α ↦ rfl)
  refine ⟨hsum_n, ?_⟩
  have htsum : (∑' n : Fin m → ℕ, coagProgenyProb A p t k n * ∏ l : Fin m, s l ^ n l) =
      ∑' α : Fin m →₀ ℕ, MvPowerSeries.coeff α (G k) * ∏ j : Fin m, s j ^ α j :=
    e.tsum_eq (fun α ↦ MvPowerSeries.coeff α (G k) * ∏ j : Fin m, s j ^ α j)
  rw [coagProgenyPGF_def, multitypeProgenyPGF_def]
  exact htsum.trans_le (hsum_alpha.tsum_le_of_sum_le hK_le)

/-- Implicit functional system
$G_{\mathbf{T}^{(k)}}(\mathbf{s}) = s_k \prod_{l=1}^m \exp(t A_{kl} p_l
(G_{\mathbf{T}^{(l)}}(\mathbf{s}) - 1))$ whenever $\mathbf{s} \ge 0$ and the total progeny
generating series converges for every starting type. -/
theorem coagProgenyPGF_eq_mul_prod_of_summable {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} {t : ℝ} (ht : 0 ≤ t) (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i)
    (k : Fin m) {s : Fin m → ℝ} (hs : ∀ j : Fin m, 0 ≤ s j)
    (hsum : ∀ j : Fin m,
      Summable (fun n : Fin m → ℕ ↦ coagProgenyProb A p t j n * ∏ l : Fin m, s l ^ n l)) :
    coagProgenyPGF A p t k s =
      s k * ∏ l : Fin m, Real.exp (t * A k l * p l * (coagProgenyPGF A p t l s - 1)) := by
  let F := coagOffspringSeries A p t
  let G := coagProgenySeries A p t
  have hF_nn : ∀ j α, 0 ≤ MvPowerSeries.coeff α (F j) := coeff_coagOffspringSeries_nonneg A p t
  have hG_nn : ∀ j α, 0 ≤ MvPowerSeries.coeff α (G j) := coeff_coagProgenySeries_nonneg A p t
  have hG0 : ∀ j, MvPowerSeries.constantCoeff (G j) = 0 := fun j ↦ by
    change coagProgenyProb A p t j 0 = 0
    exact coagProgenyProb_zero A p t j
  have hG_fix : ∀ j, G j = MvPowerSeries.X j * (F j).subst G := by
    intro j
    dsimp only [G, F]
    rw [coagProgenySeries_eq_multivariateLagrange A p t]
    exact MvPowerSeries.multivariateLagrange_eq_X_mul_subst (coagOffspringSeries A p t) j
  have hprops := coeff_coagPolyPicard_props hF_nn hG_nn hG0 hG_fix
  let e : (Fin m → ℕ) ≃ (Fin m →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  have hG_sum_s : ∀ j : Fin m,
      Summable (fun α : Fin m →₀ ℕ ↦ MvPowerSeries.coeff α (G j) * ∏ l : Fin m, s l ^ α l) :=
    fun j ↦ e.summable_iff.mp ((hsum j).congr fun n ↦ rfl)
  have hG_eval_s : ∀ j : Fin m,
      (∑' α : Fin m →₀ ℕ, MvPowerSeries.coeff α (G j) * ∏ l : Fin m, s l ^ α l) =
        coagProgenyPGF A p t j s := fun j ↦ by
    rw [← e.tsum_eq, coagProgenyPGF_def, multitypeProgenyPGF_def]
    rfl
  let g : Fin m → ℝ := fun j ↦ coagProgenyPGF A p t j s
  have hg_nn : ∀ j : Fin m, 0 ≤ g j := fun j ↦ by
    dsimp only [g]
    rw [← hG_eval_s j]
    exact tsum_nonneg fun α ↦
      mul_nonneg (hG_nn j α) (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l) _)
  obtain ⟨hF_sum_g, hF_eq_g⟩ := summable_coagOffspringSeries_eval ht hA hp k hg_nn
  have heval_comp : (MvPolynomial.eval s).comp (algebraMap ℝ (MvPolynomial (Fin m) ℝ)) =
      RingHom.id ℝ := by
    ext x; simp
  have heval_picard_le : ∀ (d : ℕ) (j : Fin m),
      0 ≤ MvPolynomial.eval s (coagPolyPicard F d j) ∧
      MvPolynomial.eval s (coagPolyPicard F d j) ≤ g j := by
    intro d j
    rw [MvPolynomial.eval_eq']
    refine ⟨Finset.sum_nonneg fun α _ ↦
        mul_nonneg (hprops d j α).1 (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l) _), ?_⟩
    dsimp only [g]
    rw [← hG_eval_s j]
    refine ((hG_sum_s j).sum_le_tsum (coagPolyPicard F d j).support fun α _ ↦
      mul_nonneg (hG_nn j α) (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l) _)).trans' ?_
    exact Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_right (hprops d j α).2.1
      (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l) _)
  have heval_succ : ∀ d : ℕ, MvPolynomial.eval s (coagPolyPicard F (d + 1) k) =
      s k * MvPolynomial.eval (fun j ↦ MvPolynomial.eval s (coagPolyPicard F d j))
        ((F k).truncTotal (d + 1)) := by
    intro d
    dsimp only [coagPolyPicard]
    simp only [map_mul, MvPolynomial.eval_X, MvPolynomial.aeval_def, MvPolynomial.eval_eval₂,
      heval_comp]
    rfl
  apply le_antisymm
  · rw [← hG_eval_s k]
    refine (hG_sum_s k).tsum_le_of_sum_le fun K ↦ ?_
    let d : ℕ := K.sup fun α ↦ α.degree
    have hrew : ∀ α ∈ K, MvPowerSeries.coeff α (G k) * ∏ l : Fin m, s l ^ α l =
        (coagPolyPicard F (d + 1) k).coeff α * ∏ l : Fin m, s l ^ α l := by
      intro α hα
      rw [(hprops (d + 1) k α).2.2 ((Finset.le_sup hα).trans (Nat.le_succ _))]
    rw [Finset.sum_congr rfl hrew]
    classical
    rw [← Finset.sum_filter_ne_zero]
    calc
      ∑ α ∈ K with (coagPolyPicard F (d + 1) k).coeff α * ∏ l : Fin m, s l ^ α l ≠ 0,
          (coagPolyPicard F (d + 1) k).coeff α * ∏ l : Fin m, s l ^ α l
        ≤ ∑ α ∈ (coagPolyPicard F (d + 1) k).support,
            (coagPolyPicard F (d + 1) k).coeff α * ∏ l : Fin m, s l ^ α l :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun α hα ↦ MvPolynomial.mem_support_iff.mpr
              (left_ne_zero_of_mul (Finset.mem_filter.mp hα).2))
            fun α _ _ ↦ mul_nonneg (hprops (d + 1) k α).1
              (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l) _)
      _ = MvPolynomial.eval s (coagPolyPicard F (d + 1) k) := (MvPolynomial.eval_eq' _ _).symm
      _ = s k * MvPolynomial.eval (fun j ↦ MvPolynomial.eval s (coagPolyPicard F d j))
            ((F k).truncTotal (d + 1)) := heval_succ d
      _ ≤ s k * MvPolynomial.eval g ((F k).truncTotal (d + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (hs k)
          rw [eval_truncTotal_eq_sum, eval_truncTotal_eq_sum]
          refine Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (heval_picard_le d j).1 _) fun j _ ↦
              pow_le_pow_left₀ (heval_picard_le d j).1 (heval_picard_le d j).2 _)
            (hF_nn k α)
      _ ≤ s k * ∏ l : Fin m, Real.exp (t * A k l * p l * (g l - 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (hs k)
          rw [← hF_eq_g, eval_truncTotal_eq_sum]
          exact hF_sum_g.sum_le_tsum _ fun α _ ↦
            mul_nonneg (hF_nn k α) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hg_nn j) _)
  · rw [← hF_eq_g]
    have hlim_M : Tendsto (fun M : ℕ ↦ s k * MvPolynomial.eval g ((F k).truncTotal M))
        atTop (𝓝 (s k * ∑' α : Fin m →₀ ℕ,
          MvPowerSeries.coeff α (F k) * ∏ j : Fin m, g j ^ α j)) :=
      tendsto_const_nhds.mul (tendsto_eval_truncTotal (hF_nn k) hg_nn hF_sum_g)
    refine le_of_tendsto' hlim_M fun M ↦ ?_
    have hlim_d : Tendsto (fun d : ℕ ↦
        s k * MvPolynomial.eval (fun j ↦ MvPolynomial.eval s (coagPolyPicard F d j))
          ((F k).truncTotal M))
        atTop (𝓝 (s k * MvPolynomial.eval g ((F k).truncTotal M))) := by
      refine tendsto_const_nhds.mul ?_
      have hcont : Continuous (fun u : Fin m → ℝ ↦ MvPolynomial.eval u ((F k).truncTotal M)) := by
        simp only [MvPolynomial.eval_eq']
        fun_prop
      refine (hcont.tendsto _).comp (tendsto_pi_nhds.mpr fun j ↦ ?_)
      rw [tendsto_order]
      refine ⟨fun a ha ↦ ?_, fun b hb ↦ Eventually.of_forall fun d ↦
        (heval_picard_le d j).2.trans_lt hb⟩
      dsimp only [g] at ha
      rw [← hG_eval_s j] at ha
      obtain ⟨K, hK⟩ := ((hG_sum_s j).hasSum.eventually (Ioi_mem_nhds ha)).exists
      refine eventually_atTop.mpr ⟨K.sup fun α ↦ α.degree, fun d hd ↦ lt_of_lt_of_le hK ?_⟩
      have hrew : ∀ α ∈ K, MvPowerSeries.coeff α (G j) * ∏ l : Fin m, s l ^ α l =
          (coagPolyPicard F d j).coeff α * ∏ l : Fin m, s l ^ α l := fun α hα ↦ by
        rw [(hprops d j α).2.2 ((Finset.le_sup hα).trans hd)]
      rw [Finset.sum_congr rfl hrew]
      classical
      rw [← Finset.sum_filter_ne_zero]
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (fun α hα ↦ MvPolynomial.mem_support_iff.mpr
          (left_ne_zero_of_mul (Finset.mem_filter.mp hα).2))
        fun α _ _ ↦ mul_nonneg (hprops d j α).1
          (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hs l) _)).trans_eq ?_
      exact (MvPolynomial.eval_eq' _ _).symm
    refine le_of_tendsto hlim_d ?_
    filter_upwards [eventually_ge_atTop M] with d hMd
    have hle1 : s k * MvPolynomial.eval (fun j ↦ MvPolynomial.eval s (coagPolyPicard F d j))
        ((F k).truncTotal M) ≤
        s k * MvPolynomial.eval (fun j ↦ MvPolynomial.eval s (coagPolyPicard F d j))
          ((F k).truncTotal (d + 1)) :=
      mul_le_mul_of_nonneg_left (eval_truncTotal_mono (hF_nn k) (fun j ↦ (heval_picard_le d j).1)
        (hMd.trans (Nat.le_succ d))) (hs k)
    rw [← heval_succ d] at hle1
    exact hle1.trans (heval_picard_le (d + 1) k).2

/-- **Lemma 3.2 (`lem:lagrange_inversion_cor`)**: multivariate Lagrange–Good coefficient
representation of total progeny probabilities for an arbitrary multitype branching process:
$$\mathbb{P}(\mathbf{T}^{(i)} = \mathbf{n}) =
[\mathbf{X}^{\mathbf{n}}]\, X_i \det J_\Phi(\mathbf{X}) \prod_{k=1}^m \Phi_k(\mathbf{X})^{n_k}.$$ -/
theorem multitypeProgenyProb_eq_coeff_lagrange {m : ℕ}
    (offspring : Fin m → PMF (Fin m → ℕ))
    (h0 : ∀ k : Fin m, IsUnit (MvPowerSeries.constantCoeff (multitypeOffspringSeries offspring k)))
    (i : Fin m) (n : Fin m → ℕ) :
    multitypeProgenyProb offspring i n =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n)
        (MvPowerSeries.X i *
          (MvPowerSeries.goodJacobian (multitypeOffspringSeries offspring) h0).det *
          ∏ k : Fin m, multitypeOffspringSeries offspring k ^ n k) := by
  let e : (Fin m → ℕ) ≃ (Fin m →₀ ℕ) := Finsupp.equivFunOnFinite.symm
  have hcoeff : multitypeProgenyProb offspring i n =
      MvPowerSeries.coeff (e n) (multitypeProgenySeries offspring i) := rfl
  rw [hcoeff, multitypeProgenySeries_eq_multivariateLagrange offspring,
    MvPowerSeries.coeff_multivariateLagrange (multitypeOffspringSeries offspring) h0 i (e n)]
  rfl

/-- Multivariate Lagrange–Good coefficient representation of total progeny probabilities:
$$\mathbb{P}_t(\mathbf{T}^{(i)} = \mathbf{n}) =
[\mathbf{X}^{\mathbf{n}}]\, X_i \det J_\Phi(\mathbf{X}) \prod_{k=1}^m \Phi_k(\mathbf{X})^{n_k}.$$ -/
theorem coagProgenyProb_eq_coeff_lagrange {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} {t : ℝ} (ht : 0 ≤ t) (hA : ∀ i j, 0 ≤ A i j) (hp : ∀ i, 0 ≤ p i)
    (i : Fin m) (n : Fin m → ℕ) :
    coagProgenyProb A p t i n =
      MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm n)
        (MvPowerSeries.X i *
          (MvPowerSeries.goodJacobian (coagOffspringSeries A p t)
            (fun k ↦ isUnit_constantCoeff_coagOffspringSeries ht hA hp k)).det *
          ∏ k : Fin m, coagOffspringSeries A p t k ^ n k) :=
  multitypeProgenyProb_eq_coeff_lagrange (coagOffspringPMF A p t)
    (fun k ↦ isUnit_constantCoeff_coagOffspringSeries ht hA hp k) i n

end LagrangeBridge

end Papers.arxiv_2401_12844
