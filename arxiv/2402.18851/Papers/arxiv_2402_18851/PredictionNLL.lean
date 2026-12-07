module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vrishabh Patil, Kara Hoppe, Yonatan Mintz,
   "Applications of 0-1 Neural Networks in Prescription and Prediction", arXiv:2402.18851 (v1),
   https://arxiv.org/abs/2402.18851, DOI: https://doi.org/10.1007/s10729-025-09751-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import PaperLib.Optimization.BigM.IntervalIndicator
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Softmax Negative Log-Likelihood Linearization and Diversifying Constraints

This module formalizes the predictive classification mixed-integer linear programming (MIP)
formulation from Appendix A.1 and Appendix B.2 (`lines 756–769`) of Vrishabh
Patil, Kara Hoppe, and Yonatan Mintz, *"Applications of 0-1 Neural Networks in Prescription and
Prediction"* (`arXiv:2402.18851v1`), under standard Lean axioms:

1. **Softmax activation and negative log-likelihood loss**: `Papers.arxiv_2402_18851.partitionFun`,
   `Papers.arxiv_2402_18851.logPartition`, and `Papers.arxiv_2402_18851.softmax` (defined via
   `Finset.softmax`), together with `Papers.arxiv_2402_18851.nllLoss`
   ($-\log(\prod_{i=1}^n \varphi(h_{i,j,L})^{\mathbb{1}[Y_i = j]})$)
   ($\varphi(h_{i,j,L}) = \exp(h_{i,j,L}) / \sum_{j' \in J} \exp(h_{i,j',L})$), its
   logarithmic log-sum-exp expansion (`Papers.arxiv_2402_18851.nllLoss_eq_sum`, via
   `Papers.arxiv_2402_18851.log_softmax` and `Finset.logSumExp`) and nonnegativity
   (`Papers.arxiv_2402_18851.nllLoss_nonneg`).
2. **Log-sum-exp sandwich bounds and Proposition 7**:
   `Papers.arxiv_2402_18851.maxLogit`, epigraph equivalence
   `Papers.arxiv_2402_18851.maxLogit_le_iff`, the linearized epigraph objective
   `Papers.arxiv_2402_18851.linearNllObjWith` and eliminated optimum
   `Papers.arxiv_2402_18851.linearNllObj` (Eq. (29)), the pointwise additive error bound
   `Papers.arxiv_2402_18851.prop_nll` derived directly from `Finset.sup'_le_logSumExp` and
   `Finset.logSumExp_le_sup'_add_log_card`, and the optimal-value feasible-set sandwich bound
   `Papers.arxiv_2402_18851.prop_nll_inf_feasible`.
3. **Diversifying constraints and linear output layer (Eqs. (30)–(34))**:
   `Papers.arxiv_2402_18851.IsDiversified` (noting that
   $h_{i,j,L} + h_{i,j',L} - 2 h_{i,j,L} = 2\big(\frac{h_{i,j,L} + h_{i,j',L}}{2} - h_{i,j,L}\big)
   = h_{i,j',L} - h_{i,j,L}$ clears denominators from the average comparison on line 704), exact
   equivalence with pairwise margin separation $|h_{i,j',L} - h_{i,j,L}| \ge \varepsilon$
   (`Papers.arxiv_2402_18851.isDiversified_iff_abs_sub_ge`), unique argmax class selection
   (`Papers.arxiv_2402_18851.IsDiversified.existsUnique_maxLogit`), and linear output layer
   equality (`Papers.arxiv_2402_18851.IsLinearOutputLayer`).

## Main declarations

- `Papers.arxiv_2402_18851.partitionFun`, `Papers.arxiv_2402_18851.partitionFun_apply`,
  `Papers.arxiv_2402_18851.logPartition`, `Papers.arxiv_2402_18851.logPartition_apply`,
  `Papers.arxiv_2402_18851.softmax`, `Papers.arxiv_2402_18851.softmax_pos`,
  `Papers.arxiv_2402_18851.log_softmax`
- `Papers.arxiv_2402_18851.nllLoss`, `Papers.arxiv_2402_18851.nllLoss_eq_sum`,
  `Papers.arxiv_2402_18851.nllLoss_nonneg`
- `Papers.arxiv_2402_18851.maxLogit`, `Papers.arxiv_2402_18851.le_maxLogit`,
  `Papers.arxiv_2402_18851.maxLogit_le_iff`
- `Papers.arxiv_2402_18851.linearNllObjWith`, `Papers.arxiv_2402_18851.linearNllObj`,
  `Papers.arxiv_2402_18851.linearNllObj_nonneg`,
  `Papers.arxiv_2402_18851.linearNllObj_le_linearNllObjWith`,
  `Papers.arxiv_2402_18851.linearNllObjWith_maxLogit`,
  `Papers.arxiv_2402_18851.prop_nll`, `Papers.arxiv_2402_18851.prop_nll_inf_feasible`
- `Papers.arxiv_2402_18851.IsDiversified`,
  `Papers.arxiv_2402_18851.isDiversified_iff_abs_sub_ge`,
  `Papers.arxiv_2402_18851.IsDiversified.existsUnique_maxLogit`,
  `Papers.arxiv_2402_18851.IsLinearOutputLayer`

## Source correspondence

- Appendix A.1 (`lines 684–713`, Eqs. (29)–(34)) and Appendix B.2 (`lines 756–769`):
  Proposition 7 corresponds to `Papers.arxiv_2402_18851.prop_nll` and
  `Papers.arxiv_2402_18851.prop_nll_inf_feasible`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_18851

/-! ### 1. Softmax Negative Log-Likelihood Loss -/

section SoftmaxAndNLL

variable {J : Type*} [Fintype J]

/-- Partition function $Z(\beta, h) = \sum_{j \in J} \exp(\beta h_j)$. -/
noncomputable def partitionFun (h : J → ℝ) (β : ℝ := 1) : ℝ :=
  ∑ j : J, Real.exp (β * h j)

/-- Log-partition function $\log Z(\beta, h)$. -/
noncomputable def logPartition (h : J → ℝ) (β : ℝ := 1) : ℝ :=
  Real.log (partitionFun h β)

/-- Softmax probability distribution $\varphi(h)_j = \exp(h_j) / \sum_{j'} \exp(h_{j'})$,
implemented via `Finset.softmax`. -/
noncomputable def softmax (h : J → ℝ) (j : J) : ℝ :=
  (Finset.univ : Finset J).softmax h j

/-- Definitional expansion of `Papers.arxiv_2402_18851.partitionFun`. -/
theorem partitionFun_apply (h : J → ℝ) (β : ℝ := 1) :
    partitionFun h β = ∑ j : J, Real.exp (β * h j) := by rfl

/-- Definitional expansion of `Papers.arxiv_2402_18851.logPartition`. -/
theorem logPartition_apply (h : J → ℝ) (β : ℝ := 1) :
    logPartition h β = Real.log (partitionFun h β) := by rfl

/-- Definitional expansion of `Papers.arxiv_2402_18851.softmax`. -/
theorem softmax_def (h : J → ℝ) (j : J) :
    softmax h j = (Finset.univ : Finset J).softmax h j := by rfl

/-- Positivity of `Papers.arxiv_2402_18851.softmax` over a nonempty finite type. -/
theorem softmax_pos [Nonempty J] (h : J → ℝ) (j : J) : 0 < softmax h j :=
  Finset.softmax_pos Finset.univ_nonempty h j

/-- Logarithm of `Papers.arxiv_2402_18851.softmax`. -/
theorem log_softmax [Nonempty J] (h : J → ℝ) (j : J) :
    Real.log (softmax h j) = h j - logPartition h := by
  rw [softmax_def, Finset.log_softmax Finset.univ_nonempty h j, logPartition_apply,
    partitionFun_apply, Finset.logSumExp_def]
  simp only [one_mul]

/-- Multinomial negative log-likelihood loss over `n` samples with class labels `y_i ∈ J` using
`Papers.arxiv_2402_18851.softmax`:
$-\log\big(\prod_{i=1}^n \prod_{j \in J} \varphi(h_i)_j^{\mathbb{1}[y_i = j]}\big)$. -/
noncomputable def nllLoss {n : ℕ} [DecidableEq J] (h : Fin n → J → ℝ) (y : Fin n → J) : ℝ :=
  - Real.log (∏ i : Fin n, ∏ j : J,
    (softmax (h i) j) ^ (if y i = j then (1 : ℕ) else 0))

theorem nllLoss_def {n : ℕ} [DecidableEq J] (h : Fin n → J → ℝ) (y : Fin n → J) :
    nllLoss h y =
      - Real.log (∏ i : Fin n, ∏ j : J,
        (softmax (h i) j) ^ (if y i = j then (1 : ℕ) else 0)) := by
  rfl

/-- Exact additive form of the softmax negative log-likelihood loss via
`Papers.arxiv_2402_18851.log_softmax` and `Finset.logSumExp`:
$\mathrm{NLL}(h, y) = \sum_{i=1}^n \big(\log \sum_{j' \in J} \exp(h_{i,j'}) - h_{i, y_i}\big)$. -/
theorem nllLoss_eq_sum {n : ℕ} [Nonempty J] [DecidableEq J]
    (h : Fin n → J → ℝ) (y : Fin n → J) :
    nllLoss h y = ∑ i : Fin n, ((Finset.univ : Finset J).logSumExp (h i) - h i (y i)) := by
  have hprod : (∏ i : Fin n, ∏ j : J,
        (softmax (h i) j) ^ (if y i = j then (1 : ℕ) else 0)) =
      ∏ i : Fin n, softmax (h i) (y i) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp
  rw [nllLoss_def, hprod, Real.log_prod
    (fun i _ ↦ (softmax_pos (h i) (y i)).ne'),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [log_softmax (h i) (y i), logPartition_apply, partitionFun_apply]
  simp only [one_mul, Finset.logSumExp_def]
  ring

end SoftmaxAndNLL

/-! ### 2. Log-Sum-Exp Bounds and Epigraph Linearization -/

section LogSumExpAndEpigraph

variable {J : Type*} [Fintype J] [Nonempty J]

/-- Maximum output logit $\max_{j \in J} h_j$ over a nonempty finite class set `J`. -/
def maxLogit (h : J → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty h

theorem maxLogit_def (h : J → ℝ) :
    maxLogit h = Finset.univ.sup' Finset.univ_nonempty h := by rfl

/-- Every class logit is bounded above by `maxLogit h`. -/
theorem le_maxLogit (h : J → ℝ) (j : J) : h j ≤ maxLogit h :=
  Finset.le_sup' h (Finset.mem_univ j)

/-- Epigraph characterization of `maxLogit h`:
$\max_{j \in J} h_j \le \omega \iff \forall j \in J,\ h_j \le \omega$. -/
@[simp, grind =]
theorem maxLogit_le_iff (h : J → ℝ) (ω : ℝ) : maxLogit h ≤ ω ↔ ∀ j : J, h j ≤ ω := by
  simp [maxLogit_def]

omit [Nonempty J] in
/-- Linearized negative log-likelihood surrogate objective with explicit epigraph variables `ω`:
$\sum_{i=1}^n \sum_{j \in J} \mathbb{1}[Y_i = j] (\omega_i - h_{i,j})$. -/
def linearNllObjWith {n : ℕ} [DecidableEq J]
    (h : Fin n → J → ℝ) (ω : Fin n → ℝ) (y : Fin n → J) : ℝ :=
  ∑ i : Fin n, ∑ j : J, (if y i = j then (1 : ℝ) else 0) * (ω i - h i j)

omit [Nonempty J] in
theorem linearNllObjWith_def {n : ℕ} [DecidableEq J]
    (h : Fin n → J → ℝ) (ω : Fin n → ℝ) (y : Fin n → J) :
    linearNllObjWith h ω y =
      ∑ i : Fin n, ∑ j : J, (if y i = j then (1 : ℝ) else 0) * (ω i - h i j) := by rfl

omit [Nonempty J] in
/-- Simplification of `linearNllObjWith` by summing out the indicator $\mathbb{1}[Y_i = j]$. -/
theorem linearNllObjWith_eq_sum {n : ℕ} [DecidableEq J]
    (h : Fin n → J → ℝ) (ω : Fin n → ℝ) (y : Fin n → J) :
    linearNllObjWith h ω y = ∑ i : Fin n, (ω i - h i (y i)) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp

/-- Eliminated epigraph objective $\sum_{i=1}^n (\max_{j' \in J} h_{i,j'} - h_{i, y_i})$, equal
to the minimum of `linearNllObjWith h ω y` over $\omega_i \ge h_{i,j'}$. -/
def linearNllObj {n : ℕ} (h : Fin n → J → ℝ) (y : Fin n → J) : ℝ :=
  ∑ i : Fin n, (maxLogit (h i) - h i (y i))

theorem linearNllObj_def {n : ℕ} (h : Fin n → J → ℝ) (y : Fin n → J) :
    linearNllObj h y = ∑ i : Fin n, (maxLogit (h i) - h i (y i)) := by rfl

/-- The eliminated epigraph objective `linearNllObj h y` is always nonnegative. -/
theorem linearNllObj_nonneg {n : ℕ} (h : Fin n → J → ℝ) (y : Fin n → J) :
    0 ≤ linearNllObj h y :=
  Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (le_maxLogit (h i) (y i))

/-- Epigraph optimality: `linearNllObj h y` is a lower bound on `linearNllObjWith h ω y` whenever
`∀ i j', h i j' ≤ ω i`. -/
theorem linearNllObj_le_linearNllObjWith {n : ℕ} [DecidableEq J]
    {h : Fin n → J → ℝ} {ω : Fin n → ℝ} (hω : ∀ i j', h i j' ≤ ω i) (y : Fin n → J) :
    linearNllObj h y ≤ linearNllObjWith h ω y := by
  rw [linearNllObj_def, linearNllObjWith_eq_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact sub_le_sub_right ((maxLogit_le_iff (h i) (ω i)).mpr (hω i)) (h i (y i))

/-- Attainment of `linearNllObj h y` at the tight epigraph assignment `ω i = maxLogit (h i)`. -/
theorem linearNllObjWith_maxLogit {n : ℕ} [DecidableEq J]
    (h : Fin n → J → ℝ) (y : Fin n → J) :
    linearNllObjWith h (fun i ↦ maxLogit (h i)) y = linearNllObj h y := by
  rw [linearNllObjWith_eq_sum, linearNllObj_def]

/-- For any output logits `h : Fin n → J → ℝ` and class labels `y : Fin n → J`, the softmax
negative log-likelihood loss `nllLoss h y` lies between `linearNllObj h y` and
`linearNllObj h y + n * log |J|`, with nonnegative additive error bound `0 ≤ n * log |J|`. -/
theorem prop_nll {n : ℕ} [DecidableEq J] (h : Fin n → J → ℝ) (y : Fin n → J) :
    linearNllObj h y ≤ nllLoss h y ∧
      nllLoss h y ≤ linearNllObj h y + (n : ℝ) * Real.log (Fintype.card J) ∧
      0 ≤ (n : ℝ) * Real.log (Fintype.card J) := by
  rw [nllLoss_eq_sum, linearNllObj_def]
  refine ⟨?_, ?_, ?_⟩
  · refine Finset.sum_le_sum fun i _ ↦ ?_
    exact sub_le_sub_right (Finset.sup'_le_logSumExp Finset.univ_nonempty (h i)) (h i (y i))
  · have hsum_le : ∑ i : Fin n, ((Finset.univ : Finset J).logSumExp (h i) - h i (y i)) ≤
        ∑ i : Fin n, ((maxLogit (h i) - h i (y i)) + Real.log (Fintype.card J)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hup := Finset.logSumExp_le_sup'_add_log_card (Finset.univ_nonempty (α := J)) (h i)
      rw [Finset.card_univ] at hup
      rw [maxLogit_def]
      linarith
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum_le
    exact hsum_le
  · have hone : (1 : ℝ) ≤ Fintype.card J := Nat.one_le_cast.mpr Fintype.card_pos
    exact mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg hone)

/-- The multinomial negative log-likelihood loss `nllLoss h y` is always nonnegative. -/
theorem nllLoss_nonneg {n : ℕ} [DecidableEq J] (h : Fin n → J → ℝ) (y : Fin n → J) :
    0 ≤ nllLoss h y :=
  (linearNllObj_nonneg h y).trans (prop_nll h y).1

/-- Optimal-value additive approximation over any nonempty feasible logit family `H`: both the
true NLL infimum and the linear epigraph infimum over `{(h, ω) | h ∈ H ∧ ∀ i j', h i j' ≤ ω i}`
are nonnegative, the joint `(h, ω)` epigraph infimum equals the `maxLogit`-eliminated infimum,
and the NLL optimal value lies within `[0, n * log |J|]` of the linear epigraph optimal value. -/
theorem prop_nll_inf_feasible {n : ℕ} [DecidableEq J]
    {H : Set (Fin n → J → ℝ)} (hH : H.Nonempty) (y : Fin n → J) :
    let epiSet : Set ((Fin n → J → ℝ) × (Fin n → ℝ)) :=
      {p | p.1 ∈ H ∧ ∀ i j', p.1 i j' ≤ p.2 i}
    0 ≤ sInf ((fun h ↦ nllLoss h y) '' H) ∧
      0 ≤ sInf ((fun p ↦ linearNllObjWith p.1 p.2 y) '' epiSet) ∧
      sInf ((fun p ↦ linearNllObjWith p.1 p.2 y) '' epiSet) =
        sInf ((fun h ↦ linearNllObj h y) '' H) ∧
      sInf ((fun h ↦ linearNllObj h y) '' H) ≤ sInf ((fun h ↦ nllLoss h y) '' H) ∧
      sInf ((fun h ↦ nllLoss h y) '' H) ≤
        sInf ((fun h ↦ linearNllObj h y) '' H) + (n : ℝ) * Real.log (Fintype.card J) := by
  intro epiSet
  rcases hH with ⟨h₀, hh₀⟩
  have hNll_ne : ((fun h ↦ nllLoss h y) '' H).Nonempty := ⟨nllLoss h₀ y, h₀, hh₀, rfl⟩
  have hLin_ne : ((fun h ↦ linearNllObj h y) '' H).Nonempty := ⟨linearNllObj h₀ y, h₀, hh₀, rfl⟩
  have hEpi_ne : ((fun p ↦ linearNllObjWith p.1 p.2 y) '' epiSet).Nonempty :=
    ⟨linearNllObjWith h₀ (fun i ↦ maxLogit (h₀ i)) y,
      (h₀, fun i ↦ maxLogit (h₀ i)), ⟨hh₀, fun i j' ↦ le_maxLogit (h₀ i) j'⟩, rfl⟩
  have hNll_bdd : BddBelow ((fun h ↦ nllLoss h y) '' H) :=
    ⟨0, by rintro _ ⟨h, _, rfl⟩; exact nllLoss_nonneg h y⟩
  have hLin_bdd : BddBelow ((fun h ↦ linearNllObj h y) '' H) :=
    ⟨0, by rintro _ ⟨h, _, rfl⟩; exact linearNllObj_nonneg h y⟩
  have hEpi_bdd : BddBelow ((fun p ↦ linearNllObjWith p.1 p.2 y) '' epiSet) :=
    ⟨0, by
      rintro _ ⟨p, ⟨_, hp⟩, rfl⟩
      exact (linearNllObj_nonneg p.1 y).trans (linearNllObj_le_linearNllObjWith hp y)⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact le_csInf hNll_ne (by rintro _ ⟨h, _, rfl⟩; exact nllLoss_nonneg h y)
  · exact le_csInf hEpi_ne (by
      rintro _ ⟨p, ⟨_, hp⟩, rfl⟩
      exact (linearNllObj_nonneg p.1 y).trans (linearNllObj_le_linearNllObjWith hp y))
  · refine le_antisymm ?_ ?_
    · refine le_csInf hLin_ne ?_
      rintro _ ⟨h, hh, rfl⟩
      dsimp only
      rw [← linearNllObjWith_maxLogit h y]
      exact csInf_le hEpi_bdd ⟨(h, fun i ↦ maxLogit (h i)),
        ⟨hh, fun i j' ↦ le_maxLogit (h i) j'⟩, rfl⟩
    · refine le_csInf hEpi_ne ?_
      rintro _ ⟨p, ⟨hpH, hpω⟩, rfl⟩
      exact (csInf_le hLin_bdd ⟨p.1, hpH, rfl⟩).trans (linearNllObj_le_linearNllObjWith hpω y)
  · refine le_csInf hNll_ne ?_
    rintro _ ⟨h, hh, rfl⟩
    exact (csInf_le hLin_bdd ⟨h, hh, rfl⟩).trans (prop_nll h y).1
  · rw [← sub_le_iff_le_add]
    refine le_csInf hLin_ne ?_
    rintro _ ⟨h, hh, rfl⟩
    have hle := (csInf_le hNll_bdd ⟨h, hh, rfl⟩).trans (prop_nll h y).2.1
    linarith

end LogSumExpAndEpigraph

/-! ### 3. Diversifying Constraints and Linear Output Layer -/

section DiversifyingConstraints

variable {J : Type*}

/-- Pairwise diversifying big-$M$ constraints on output logits: for every ordered pair `j ≠ j'`,
`r j j'` is binary and `h j + h j' - 2 * h j` satisfies `≤ -ε + M * r j j'` and
`≥ ε - M * (1 - r j j')`. -/
def IsDiversified (M ε : ℝ) (h : J → ℝ) (r : J → J → ℝ) : Prop :=
  ∀ j j', j ≠ j' →
    Optimization.IsBinary (r j j') ∧
    h j + h j' - 2 * h j ≤ -ε + M * r j j' ∧
    h j + h j' - 2 * h j ≥ ε - M * (1 - r j j')

theorem isDiversified_def (M ε : ℝ) (h : J → ℝ) (r : J → J → ℝ) :
    IsDiversified M ε h r =
      ∀ j j', j ≠ j' →
        Optimization.IsBinary (r j j') ∧
        h j + h j' - 2 * h j ≤ -ε + M * r j j' ∧
        h j + h j' - 2 * h j ≥ ε - M * (1 - r j j') := by rfl

@[simp, grind =]
theorem isDiversified_iff (M ε : ℝ) (h : J → ℝ) (r : J → J → ℝ) :
    IsDiversified M ε h r ↔
      ∀ j j', j ≠ j' →
        Optimization.IsBinary (r j j') ∧
        h j + h j' - 2 * h j ≤ -ε + M * r j j' ∧
        h j + h j' - 2 * h j ≥ ε - M * (1 - r j j') := by rfl

/-- Exact characterization of `IsDiversified`: for `0 < ε` and `|h j' - h j| ≤ M - ε`, there
exists binary `r` satisfying `IsDiversified M ε h r` if and only if all distinct class logits
are separated by at least `ε` (`∀ j ≠ j', ε ≤ |h j' - h j|`). -/
theorem isDiversified_iff_abs_sub_ge {M ε : ℝ} (hε : 0 < ε)
    {h : J → ℝ} (hM : ∀ j j', j ≠ j' → |h j' - h j| ≤ M - ε) :
    (∃ r : J → J → ℝ, IsDiversified M ε h r) ↔ ∀ j j', j ≠ j' → ε ≤ |h j' - h j| := by
  classical
  constructor
  · rintro ⟨r, hr⟩ j j' hne
    rcases hr j j' hne with ⟨hrBin, h1, h2⟩
    have halg : h j + h j' - 2 * h j = h j' - h j := by ring
    rw [halg] at h1 h2
    rcases hrBin with hr0 | hr1
    · rw [hr0, mul_zero, add_zero] at h1
      have habs : |h j' - h j| = -(h j' - h j) := abs_of_neg (by linarith)
      linarith
    · rw [hr1, sub_self, mul_zero, sub_zero] at h2
      have habs : |h j' - h j| = h j' - h j := abs_of_pos (by linarith)
      linarith
  · intro hsep
    refine ⟨fun j j' ↦ if 0 ≤ h j' - h j then 1 else 0, fun j j' hne ↦ ?_⟩
    refine ⟨Optimization.isBinary_ite _, ?_, ?_⟩
    · have halg : h j + h j' - 2 * h j = h j' - h j := by ring
      rw [halg]
      have hbd := abs_le.mp (hM j j' hne)
      dsimp only
      split_ifs with hpos
      · have hge : ε ≤ h j' - h j := by
          have := hsep j j' hne
          rwa [abs_of_nonneg hpos] at this
        linarith [hbd.2]
      · have hneg : h j' - h j < 0 := not_le.mp hpos
        have hle : h j' - h j ≤ -ε := by
          have := hsep j j' hne
          rw [abs_of_neg hneg] at this
          linarith
        linarith
    · have halg : h j + h j' - 2 * h j = h j' - h j := by ring
      rw [halg]
      have hbd := abs_le.mp (hM j j' hne)
      dsimp only
      split_ifs with hpos
      · have hge : ε ≤ h j' - h j := by
          have := hsep j j' hne
          rwa [abs_of_nonneg hpos] at this
        linarith
      · have hneg : h j' - h j < 0 := not_le.mp hpos
        have hle : h j' - h j ≤ -ε := by
          have := hsep j j' hne
          rw [abs_of_neg hneg] at this
          linarith
        linarith [hbd.1]

/-- Unique argmax guarantee under diversifying constraints: when `0 < ε` and
`IsDiversified M ε h r`, there exists a unique class `jStar : J` attaining `maxLogit h`, and every
other class `j ≠ jStar` satisfies `h j ≤ maxLogit h - ε`. -/
theorem IsDiversified.existsUnique_maxLogit [Fintype J] [Nonempty J] {M ε : ℝ} (hε : 0 < ε)
    {h : J → ℝ} {r : J → J → ℝ} (hdiv : IsDiversified M ε h r) :
    ∃! jStar : J, h jStar = maxLogit h ∧ ∀ j, j ≠ jStar → h j ≤ maxLogit h - ε := by
  rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty h with ⟨jStar, _, hjStar⟩
  have hmax : h jStar = maxLogit h := hjStar.symm
  have hgap : ∀ j, j ≠ jStar → h j ≤ maxLogit h - ε := by
    intro j hne
    rcases hdiv j jStar hne with ⟨hrBin, h1, h2⟩
    have halg : h j + h jStar - 2 * h j = h jStar - h j := by ring
    rw [halg, hmax] at h1 h2
    rcases hrBin with hr0 | hr1
    · rw [hr0, mul_zero, add_zero] at h1
      have hle : h j ≤ maxLogit h := hmax ▸ le_maxLogit h j
      linarith
    · rw [hr1, sub_self, mul_zero, sub_zero] at h2
      linarith
  refine ⟨jStar, ⟨hmax, hgap⟩, fun j' ⟨hj', _⟩ ↦ ?_⟩
  by_contra hne
  have := hgap j' hne
  linarith

/-- Linear output layer two-sided inequality constraints:
`hOut i j ≤ (∑ k', zOut i j k') + βOut j` and `hOut i j ≥ (∑ k', zOut i j k') + βOut j`. -/
def IsLinearOutputLayer {n K : ℕ} (hOut : Fin n → J → ℝ)
    (zOut : Fin n → J → Fin K → ℝ) (βOut : J → ℝ) : Prop :=
  ∀ i j, hOut i j ≤ (∑ k' : Fin K, zOut i j k') + βOut j ∧
    hOut i j ≥ (∑ k' : Fin K, zOut i j k') + βOut j

theorem isLinearOutputLayer_def {n K : ℕ} (hOut : Fin n → J → ℝ)
    (zOut : Fin n → J → Fin K → ℝ) (βOut : J → ℝ) :
    IsLinearOutputLayer hOut zOut βOut =
      ∀ i j, hOut i j ≤ (∑ k' : Fin K, zOut i j k') + βOut j ∧
        hOut i j ≥ (∑ k' : Fin K, zOut i j k') + βOut j := by rfl

/-- The two inequalities of `IsLinearOutputLayer` hold if and only if exact equality holds. -/
@[simp, grind =]
theorem isLinearOutputLayer_iff {n K : ℕ} (hOut : Fin n → J → ℝ)
    (zOut : Fin n → J → Fin K → ℝ) (βOut : J → ℝ) :
    IsLinearOutputLayer hOut zOut βOut ↔
      ∀ i j, hOut i j = (∑ k' : Fin K, zOut i j k') + βOut j := by
  rw [isLinearOutputLayer_def]
  exact forall₂_congr fun _ _ ↦ le_antisymm_iff.symm

end DiversifyingConstraints

end Papers.arxiv_2402_18851
