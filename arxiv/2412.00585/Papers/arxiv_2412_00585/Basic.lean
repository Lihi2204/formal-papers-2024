module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaming Liang, "Primal-dual proximal bundle
   and conditional gradient methods for convex problems", arXiv:2412.00585,
   https://arxiv.org/abs/2412.00585, DOI: https://doi.org/10.1007/s10107-025-02307-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.CompositeConditionalGradient
public import PaperLib.Optimization.FirstOrder.ProximalBundle.Subdifferential
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Data.EReal.Basic
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Convex.EffectiveDomain

/-!
# Foundational Definitions and Elementary Inequalities for `arxiv-2412.00585`

Shared Hilbert-space definitions, convex-oracle predicates, affine linearizations, proximal and
ball-constrained regularizers, quadratic growth at proximal subproblem minimizers, Jensen
averaging, and elementary weight/summation lemmas used throughout the formalization of
`arXiv:2412.00585`.

## Main declarations

* `Papers.arxiv_2412_00585.IsClosedConvex`: proper lower-semicontinuous convex extended-real
  function (`\overline{\mathrm{Conv}}`).
* `Papers.arxiv_2412_00585.IsCncoOracle`: standing CNCO assumptions (A1)–(A2) and domain
  inclusion `\mathrm{dom}\,h \subset \mathrm{dom}\,f`.
* `Papers.arxiv_2412_00585.linearization`, `Papers.arxiv_2412_00585.erealLinearization`,
  `Papers.arxiv_2412_00585.toReal_sub_linearization_le`: affine linearization `\ell_f(\cdot; x)`
  and the `2 M ‖x - y‖` gap estimate.
* `Papers.arxiv_2412_00585.proxRegularizer`, `Papers.arxiv_2412_00585.proxObjective`,
  `Papers.arxiv_2412_00585.ballConstrainedRegularizer`,
  `Papers.arxiv_2412_00585.ballConstrainedObjective`: proximal regularizer `h^\lambda`, proximal
  objective `\phi^\lambda`, and ball-constrained regularizer/objective `\hat h`, `\hat \phi`.
* `Papers.arxiv_2412_00585.toReal_add_proxRegularizer_quad_growth`: `\lambda^{-1}`-strong
  convexity quadratic growth at any minimizer of `\Gamma + h^\lambda`.
* `Papers.arxiv_2412_00585.triWeight`, `Papers.arxiv_2412_00585.pdcpWeight`,
  `Papers.arxiv_2412_00585.sum_inv_sqrt_Icc_le`, `Papers.arxiv_2412_00585.avgIcc`,
  `Papers.arxiv_2412_00585.toReal_avgIcc_le`: triangular weights `A_j = j(j+1)/2`,
  `\tau_j = j/(j+2)`, inverse square-root sum bound, and Jensen averaging for extended-real
  convex functions.

## Source correspondence

Read against `main.tex` (`arXiv:2412.00585`):

* Section 1.1, `\label{linfdef}`: `IsClosedConvex`, `linearization`,
  `erealLinearization`.
* Section 2, (A1)–(A2), `\label{eq:new}`: `IsCncoOracle`, `toReal_sub_linearization_le`,
  `proxRegularizer`, `proxObjective`, `ballConstrainedRegularizer`, `ballConstrainedObjective`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_00585

private lemma ereal_add_ne_top_iff {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    a + b ≠ ⊤ ↔ a ≠ ⊤ ∧ b ≠ ⊤ := by
  induction a <;> induction b <;> simp_all [← EReal.coe_add]

private lemma lowerSemicontinuous_add_coe {E : Type*} [TopologicalSpace E]
    {h : E → EReal} {g : E → ℝ} (hbot_all : ∀ u, h u ≠ ⊥)
    (hh : LowerSemicontinuous h) (hg : Continuous g) :
    LowerSemicontinuous (fun u ↦ h u + (g u : EReal)) := by
  intro x y hy
  induction y with
  | bot =>
    exact Filter.Eventually.of_forall (fun u ↦
      lt_of_le_of_ne bot_le (Ne.symm (EReal.add_ne_bot_iff.mpr ⟨hbot_all u, EReal.coe_ne_bot _⟩)))
  | top => exact absurd hy (not_lt_of_ge le_top)
  | coe r =>
    have hy' : (r : EReal) < h x + (g x : EReal) := hy
    have hgt : ((r - g x : ℝ) : EReal) < h x := by
      rcases eq_or_ne (h x) ⊤ with htop | htop
      · rw [htop]; exact EReal.coe_lt_top _
      · have hbot := hbot_all x
        rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hy'
        rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff]
        linarith
    obtain ⟨t, ht1, ht2⟩ := exists_between hgt
    cases t with
    | bot => exact absurd ht1 (not_lt_of_ge bot_le)
    | top => exact absurd ht2 (not_lt_of_ge le_top)
    | coe s =>
      have hs : r - g x < s := EReal.coe_lt_coe_iff.mp ht1
      set δ := (s - (r - g x)) / 2 with hδ_def
      have hδ : 0 < δ := by rw [hδ_def]; linarith
      have h1 : ∀ᶠ u in 𝓝 x, (s : EReal) < h u := hh x s ht2
      have h2 : ∀ᶠ u in 𝓝 x, g x - δ < g u :=
        hg.continuousAt.eventually (Ioi_mem_nhds (by linarith))
      filter_upwards [h1, h2] with u hu1 hu2
      change (r : EReal) < h u + (g u : EReal)
      rcases eq_or_ne (h u) ⊤ with htop | htop
      · rw [htop, EReal.top_add_coe]; exact EReal.coe_lt_top r
      · have hbot := hbot_all u
        rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.coe_lt_coe_iff]
        have hu1' : s < (h u).toReal := by
          rwa [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff] at hu1
        linarith

/-! ### Elementary scalar inequalities and weight sequences -/

/-- Triangular weight sequence `A_j = j(j + 1) / 2`. -/
def triWeight (j : ℕ) : ℝ := (j : ℝ) * ((j : ℝ) + 1) / 2

/-- Defining formula for `triWeight`. -/
theorem triWeight_def (j : ℕ) : triWeight j = (j : ℝ) * ((j : ℝ) + 1) / 2 := by rfl

@[simp] theorem triWeight_zero : triWeight 0 = 0 := by simp [triWeight_def]

@[simp] theorem triWeight_one : triWeight 1 = 1 := by norm_num [triWeight_def]

@[simp] theorem triWeight_two : triWeight 2 = 3 := by norm_num [triWeight_def]

/-- Recurrence `A_{j+1} = A_j + (j + 1)`. -/
theorem triWeight_succ (j : ℕ) : triWeight (j + 1) = triWeight j + ((j : ℝ) + 1) := by
  simp only [triWeight_def, Nat.cast_add, Nat.cast_one]
  ring

/-- Positivity `0 < A_j` for `1 ≤ j`. -/
theorem triWeight_pos {j : ℕ} (hj : 1 ≤ j) : 0 < triWeight j := by
  rw [triWeight_def]
  have h1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  positivity

/-- Standard PDCP/CG convex combination weight `\tau_j = j / (j + 2)`. -/
def pdcpWeight (j : ℕ) : ℝ := (j : ℝ) / ((j : ℝ) + 2)

/-- Defining formula for `pdcpWeight`. -/
theorem pdcpWeight_def (j : ℕ) : pdcpWeight j = (j : ℝ) / ((j : ℝ) + 2) := by rfl

/-- `0 ≤ \tau_j ≤ 1` for every `j`. -/
theorem pdcpWeight_mem_Icc (j : ℕ) : pdcpWeight j ∈ Icc (0 : ℝ) 1 := by
  rw [pdcpWeight_def]
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  linarith

/-- Complement identity `1 - \tau_j = 2 / (j + 2)`. -/
theorem one_sub_pdcpWeight (j : ℕ) : 1 - pdcpWeight j = 2 / ((j : ℝ) + 2) := by
  rw [pdcpWeight_def]
  have hpos : (j : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hpos]
  ring

/-- Ratio identity `\tau_j = A_j / A_{j+1}` for every `j`. -/
theorem pdcpWeight_eq_triWeight_div (j : ℕ) :
    pdcpWeight j = triWeight j / triWeight (j + 1) := by
  rw [pdcpWeight_def, triWeight_def, triWeight_def]
  push_cast
  have h1 : (j : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (j : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

/-- Complement weight identity `A_{j+1} * (1 - \tau_j) = j + 1`. -/
theorem triWeight_succ_mul_one_sub_pdcpWeight (j : ℕ) :
    triWeight (j + 1) * (1 - pdcpWeight j) = (j : ℝ) + 1 := by
  rw [triWeight_def, one_sub_pdcpWeight]
  push_cast
  have h2 : (j : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h2]
  ring

/-- Complement weight product `A_{j+1} * \tau_j = A_j`. -/
theorem triWeight_succ_mul_pdcpWeight (j : ℕ) :
    triWeight (j + 1) * pdcpWeight j = triWeight j := by
  rw [pdcpWeight_eq_triWeight_div, mul_div_cancel₀ _ (ne_of_gt (triWeight_pos (Nat.succ_pos j)))]

/-- Quadratic completion bound `2 M a - a^2 / (2 \lambda) ≤ 2 \lambda M^2` for `\lambda > 0`. -/
theorem two_mul_sub_sq_div_le {lam : ℝ} (hlam : 0 < lam) (M a : ℝ) :
    2 * M * a - a ^ 2 / (2 * lam) ≤ 2 * lam * M ^ 2 := by
  have hsq : 0 ≤ (a - 2 * lam * M) ^ 2 / (2 * lam) := by positivity
  have hid : 2 * lam * M ^ 2 - (2 * M * a - a ^ 2 / (2 * lam)) =
      (a - 2 * lam * M) ^ 2 / (2 * lam) := by
    field_simp [ne_of_gt hlam]
    ring
  linarith

/-- Scaled quadratic completion `c * a - b * a^2 ≤ c^2 / (4 b)` for `b > 0`. -/
theorem mul_sub_mul_sq_le {b : ℝ} (hb : 0 < b) (c a : ℝ) :
    c * a - b * a ^ 2 ≤ c ^ 2 / (4 * b) := by
  have hsq : 0 ≤ (2 * b * a - c) ^ 2 / (4 * b) := by positivity
  have hid : c ^ 2 / (4 * b) - (c * a - b * a ^ 2) = (2 * b * a - c) ^ 2 / (4 * b) := by
    field_simp [ne_of_gt hb]
    ring
  linarith

/-- Subadditivity of square root: `√(a + b) ≤ √a + √b` for `a, b ≥ 0`. -/
theorem sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hnonneg : 0 ≤ Real.sqrt a + Real.sqrt b := by positivity
  rw [← Real.sqrt_sq hnonneg]
  apply Real.sqrt_le_sqrt
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

/-- Discrete integral comparison `\sum_{i=1}^k 1 / √i ≤ 2 √k` for every `k : ℕ`. -/
theorem sum_inv_sqrt_Icc_le (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 k, (1 : ℝ) / Real.sqrt (i : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnot]
    have hstep : (1 : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        2 * Real.sqrt ((n + 1 : ℕ) : ℝ) - 2 * Real.sqrt (n : ℝ) := by
      have hpos : 0 < Real.sqrt ((n + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hdiff : (Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ)) *
          (Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ)) = 1 := by
        have h1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) + 1 := by
          rw [Real.sq_sqrt (by positivity)]; push_cast; ring
        have h2 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
        nlinarith
      have hle : Real.sqrt ((n + 1 : ℕ) : ℝ) + Real.sqrt (n : ℝ) ≤
          2 * Real.sqrt ((n + 1 : ℕ) : ℝ) := by
        have : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
        linarith
      have hsub_nonneg : 0 ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) - Real.sqrt (n : ℝ) := by
        have : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
        linarith
      rw [div_le_iff₀ hpos]
      have hmul := mul_le_mul_of_nonneg_right hle hsub_nonneg
      nlinarith
    linarith

section NormedSpaceDefs

variable {H : Type*} [NormedAddCommGroup H]

/-- Proximal regularizer `h^\lambda(u) = h(u) + \|u - x_0\|^2 / (2 \lambda)` (eq. `eq:hlam`). -/
def proxRegularizer (h : H → EReal) (lam : ℝ) (x₀ u : H) : EReal :=
  h u + ((‖u - x₀‖ ^ 2 / (2 * lam) : ℝ) : EReal)

/-- Defining formula for `proxRegularizer`. -/
theorem proxRegularizer_def (h : H → EReal) (lam : ℝ) (x₀ u : H) :
    proxRegularizer h lam x₀ u = h u + ((‖u - x₀‖ ^ 2 / (2 * lam) : ℝ) : EReal) := by rfl

theorem proxRegularizer_ne_bot {h : H → EReal} {u : H} (hu : h u ≠ ⊥) (lam : ℝ) (x₀ : H) :
    proxRegularizer h lam x₀ u ≠ ⊥ := by
  rw [proxRegularizer_def]
  exact EReal.add_ne_bot_iff.mpr ⟨hu, EReal.coe_ne_bot _⟩

@[simp] theorem proxRegularizer_ne_top_iff {h : H → EReal} {u : H} (hu : h u ≠ ⊥)
    (lam : ℝ) (x₀ : H) : proxRegularizer h lam x₀ u ≠ ⊤ ↔ h u ≠ ⊤ := by
  rw [proxRegularizer_def, ereal_add_ne_top_iff hu (EReal.coe_ne_bot _)]
  simp

theorem toReal_proxRegularizer {h : H → EReal} {u : H} (hbot : h u ≠ ⊥) (htop : h u ≠ ⊤)
    (lam : ℝ) (x₀ : H) :
    (proxRegularizer h lam x₀ u).toReal = (h u).toReal + ‖u - x₀‖ ^ 2 / (2 * lam) := by
  rw [proxRegularizer_def, EReal.toReal_add htop hbot (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_coe]

/-- Proximal subproblem objective `\phi^\lambda(u) = f(u) + h^\lambda(u)` (eq. `eq:phi-lam`). -/
def proxObjective (f h : H → EReal) (lam : ℝ) (x₀ u : H) : EReal :=
  f u + proxRegularizer h lam x₀ u

/-- Defining formula for `proxObjective`. -/
theorem proxObjective_def (f h : H → EReal) (lam : ℝ) (x₀ u : H) :
    proxObjective f h lam x₀ u = f u + proxRegularizer h lam x₀ u := by rfl

theorem proxObjective_ne_bot {f h : H → EReal} {u : H} (hf : f u ≠ ⊥) (hh : h u ≠ ⊥)
    (lam : ℝ) (x₀ : H) : proxObjective f h lam x₀ u ≠ ⊥ := by
  rw [proxObjective_def]
  exact EReal.add_ne_bot_iff.mpr ⟨hf, proxRegularizer_ne_bot hh lam x₀⟩

theorem toReal_proxObjective {f h : H → EReal} {u : H}
    (hf_bot : f u ≠ ⊥) (hf_top : f u ≠ ⊤) (hh_bot : h u ≠ ⊥) (hh_top : h u ≠ ⊤)
    (lam : ℝ) (x₀ : H) :
    (proxObjective f h lam x₀ u).toReal =
      (f u).toReal + (h u).toReal + ‖u - x₀‖ ^ 2 / (2 * lam) := by
  rw [proxObjective_def,
    EReal.toReal_add hf_top hf_bot ((proxRegularizer_ne_top_iff hh_bot lam x₀).mpr hh_top)
      (proxRegularizer_ne_bot hh_bot lam x₀),
    toReal_proxRegularizer hh_bot hh_top, add_assoc]

/-- Ball-constrained regularizer `\hat h(u) = h(u) + I_{B(x_0, r)}(u)`. -/
def ballConstrainedRegularizer (h : H → EReal) (x₀ : H) (r : ℝ) (u : H) : EReal :=
  h u + VariationalAnalysis.charIndicator (Metric.closedBall x₀ r) u

/-- Defining formula for `ballConstrainedRegularizer`. -/
theorem ballConstrainedRegularizer_def (h : H → EReal) (x₀ : H) (r : ℝ) (u : H) :
    ballConstrainedRegularizer h x₀ r u =
      h u + VariationalAnalysis.charIndicator (Metric.closedBall x₀ r) u := by rfl

theorem ballConstrainedRegularizer_ne_bot {h : H → EReal} {u : H} (hu : h u ≠ ⊥)
    (x₀ : H) (r : ℝ) : ballConstrainedRegularizer h x₀ r u ≠ ⊥ := by
  rw [ballConstrainedRegularizer_def]
  exact EReal.add_ne_bot_iff.mpr ⟨hu, VariationalAnalysis.charIndicator_ne_bot _ _⟩

theorem ballConstrainedRegularizer_of_mem (h : H → EReal) (x₀ : H) (r : ℝ) {u : H}
    (hu : u ∈ Metric.closedBall x₀ r) :
    ballConstrainedRegularizer h x₀ r u = h u := by
  rw [ballConstrainedRegularizer_def, VariationalAnalysis.charIndicator_of_mem hu, add_zero]

theorem ballConstrainedRegularizer_of_notMem {h : H → EReal} {u : H} (hbot : h u ≠ ⊥)
    (x₀ : H) (r : ℝ) (hu : u ∉ Metric.closedBall x₀ r) :
    ballConstrainedRegularizer h x₀ r u = ⊤ := by
  rw [ballConstrainedRegularizer_def, VariationalAnalysis.charIndicator_of_notMem hu,
    EReal.add_top_of_ne_bot hbot]

theorem ballConstrainedRegularizer_ne_top_iff {h : H → EReal} {u : H} (hbot : h u ≠ ⊥)
    (x₀ : H) (r : ℝ) :
    ballConstrainedRegularizer h x₀ r u ≠ ⊤ ↔ h u ≠ ⊤ ∧ u ∈ Metric.closedBall x₀ r := by
  rw [ballConstrainedRegularizer_def,
    ereal_add_ne_top_iff hbot (VariationalAnalysis.charIndicator_ne_bot _ _)]
  simp [VariationalAnalysis.charIndicator_eq_top_iff]

/-- Ball-constrained objective `\hat \phi(u) = f(u) + \hat h(u)`. -/
def ballConstrainedObjective (f h : H → EReal) (x₀ : H) (r : ℝ) (u : H) : EReal :=
  f u + ballConstrainedRegularizer h x₀ r u

/-- Defining formula for `ballConstrainedObjective`. -/
theorem ballConstrainedObjective_def (f h : H → EReal) (x₀ : H) (r : ℝ) (u : H) :
    ballConstrainedObjective f h x₀ r u = f u + ballConstrainedRegularizer h x₀ r u := by rfl

theorem ballConstrainedObjective_of_mem (f h : H → EReal) (x₀ : H) (r : ℝ) {u : H}
    (hu : u ∈ Metric.closedBall x₀ r) :
    ballConstrainedObjective f h x₀ r u = f u + h u := by
  rw [ballConstrainedObjective_def, ballConstrainedRegularizer_of_mem h x₀ r hu]

end NormedSpaceDefs

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Inner-product identity `‖a - b‖^2 + 2 ⟪c - a, a - b⟫ = ‖b - c‖^2 - ‖a - c‖^2`. -/
theorem norm_sub_sq_add_two_inner_eq (a b c : H) :
    ‖a - b‖ ^ 2 + 2 * ⟪c - a, a - b⟫ = ‖b - c‖ ^ 2 - ‖a - c‖ ^ 2 := by
  have h1 : b - c = (b - a) + (a - c) := by abel
  rw [h1, norm_add_sq_real, norm_sub_rev b a]
  have h2 : ⟪b - a, a - c⟫ = ⟪c - a, a - b⟫ := by
    rw [real_inner_comm, ← inner_neg_neg, neg_sub, neg_sub]
  linarith

/-- Norm-square telescoping identity
`‖a - b‖^2 / 2 + ⟪a, b - a⟫ = (‖b‖^2 - ‖a‖^2) / 2`. -/
theorem half_norm_sub_sq_add_inner_eq (a b : H) :
    ‖a - b‖ ^ 2 / 2 + ⟪a, b - a⟫ = (‖b‖ ^ 2 - ‖a‖ ^ 2) / 2 := by
  rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm b a]
  ring

/-! ### Closed convex functions and CNCO oracle predicate -/

/-- The class `\overline{\mathrm{Conv}}(H)` of proper, lower-semicontinuous, convex functions
`g : H → EReal`. -/
def IsClosedConvex (g : H → EReal) : Prop :=
  VariationalAnalysis.IsProperPotential g ∧
    Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} ∧
    LowerSemicontinuous g

/-- Defining formula for `IsClosedConvex`. -/
theorem isClosedConvex_def (g : H → EReal) :
    IsClosedConvex g =
      (VariationalAnalysis.IsProperPotential g ∧
        Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} ∧
        LowerSemicontinuous g) := by rfl

@[simp] theorem isClosedConvex_iff {g : H → EReal} :
    IsClosedConvex g ↔
      VariationalAnalysis.IsProperPotential g ∧
        Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} ∧
        LowerSemicontinuous g := by rw [isClosedConvex_def]

theorem IsClosedConvex.proper {g : H → EReal} (hg : IsClosedConvex g) :
    VariationalAnalysis.IsProperPotential g := (isClosedConvex_iff.mp hg).1

theorem IsClosedConvex.ne_bot {g : H → EReal} (hg : IsClosedConvex g) (x : H) :
    g x ≠ ⊥ := hg.proper.ne_bot x

theorem IsClosedConvex.exists_ne_top {g : H → EReal} (hg : IsClosedConvex g) :
    ∃ x, g x ≠ ⊤ := hg.proper.exists_ne_top

theorem IsClosedConvex.convex_epigraph {g : H → EReal} (hg : IsClosedConvex g) :
    Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} := (isClosedConvex_iff.mp hg).2.1

theorem IsClosedConvex.lowerSemicontinuous {g : H → EReal} (hg : IsClosedConvex g) :
    LowerSemicontinuous g := (isClosedConvex_iff.mp hg).2.2

theorem IsClosedConvex.convex_dom {g : H → EReal} (hg : IsClosedConvex g) :
    Convex ℝ {x : H | g x ≠ ⊤} :=
  TauCeti.convex_setOf_ne_top hg.convex_epigraph

theorem IsClosedConvex.convexOn_toReal {g : H → EReal} (hg : IsClosedConvex g) :
    ConvexOn ℝ {x : H | g x ≠ ⊤} (fun x ↦ (g x).toReal) :=
  TauCeti.convexOn_toReal hg.convex_epigraph hg.ne_bot

/-- Standing CNCO oracle assumptions (A1)–(A2) together with `f, h ∈ \overline{\mathrm{Conv}}(H)`
and `\mathrm{dom}\,h \subset \mathrm{dom}\,f`. -/
def IsCncoOracle (f h : H → EReal) (f' : H → H) (M : ℝ) : Prop :=
  IsClosedConvex f ∧ IsClosedConvex h ∧
    (∀ x, h x ≠ ⊤ → f x ≠ ⊤) ∧ 0 < M ∧
    (∀ x, h x ≠ ⊤ → f' x ∈ TauCeti.subdifferential (innerₗ H) f x) ∧
    (∀ x, h x ≠ ⊤ → ‖f' x‖ ≤ M)

/-- Defining formula for `IsCncoOracle`. -/
theorem isCncoOracle_def (f h : H → EReal) (f' : H → H) (M : ℝ) :
    IsCncoOracle f h f' M =
      (IsClosedConvex f ∧ IsClosedConvex h ∧
        (∀ x, h x ≠ ⊤ → f x ≠ ⊤) ∧ 0 < M ∧
        (∀ x, h x ≠ ⊤ → f' x ∈ TauCeti.subdifferential (innerₗ H) f x) ∧
        (∀ x, h x ≠ ⊤ → ‖f' x‖ ≤ M)) := by rfl

@[simp] theorem isCncoOracle_iff {f h : H → EReal} {f' : H → H} {M : ℝ} :
    IsCncoOracle f h f' M ↔
      IsClosedConvex f ∧ IsClosedConvex h ∧
        (∀ x, h x ≠ ⊤ → f x ≠ ⊤) ∧ 0 < M ∧
        (∀ x, h x ≠ ⊤ → f' x ∈ TauCeti.subdifferential (innerₗ H) f x) ∧
        (∀ x, h x ≠ ⊤ → ‖f' x‖ ≤ M) := by rw [isCncoOracle_def]

theorem IsCncoOracle.closedConvex_f {f h : H → EReal} {f' : H → H} {M : ℝ}
    (ho : IsCncoOracle f h f' M) : IsClosedConvex f := (isCncoOracle_iff.mp ho).1

theorem IsCncoOracle.closedConvex_h {f h : H → EReal} {f' : H → H} {M : ℝ}
    (ho : IsCncoOracle f h f' M) : IsClosedConvex h := (isCncoOracle_iff.mp ho).2.1

theorem IsCncoOracle.dom_subset {f h : H → EReal} {f' : H → H} {M : ℝ}
    (ho : IsCncoOracle f h f' M) {x : H} (hx : h x ≠ ⊤) : f x ≠ ⊤ :=
  (isCncoOracle_iff.mp ho).2.2.1 x hx

theorem IsCncoOracle.M_pos {f h : H → EReal} {f' : H → H} {M : ℝ}
    (ho : IsCncoOracle f h f' M) : 0 < M := (isCncoOracle_iff.mp ho).2.2.2.1

theorem IsCncoOracle.subgrad {f h : H → EReal} {f' : H → H} {M : ℝ}
    (ho : IsCncoOracle f h f' M) {x : H} (hx : h x ≠ ⊤) :
    f' x ∈ TauCeti.subdifferential (innerₗ H) f x := (isCncoOracle_iff.mp ho).2.2.2.2.1 x hx

theorem IsCncoOracle.norm_subgrad_le {f h : H → EReal} {f' : H → H} {M : ℝ}
    (ho : IsCncoOracle f h f' M) {x : H} (hx : h x ≠ ⊤) : ‖f' x‖ ≤ M :=
  (isCncoOracle_iff.mp ho).2.2.2.2.2 x hx

/-! ### Linearization -/

/-- Affine linearization `\ell_f(u; x) = f(x) + \langle f'(x), u - x \rangle`. -/
def linearization (f : H → EReal) (f' : H → H) (x u : H) : ℝ :=
  (f x).toReal + ⟪f' x, u - x⟫

/-- Defining formula for `linearization`. -/
theorem linearization_def (f : H → EReal) (f' : H → H) (x u : H) :
    linearization f f' x u = (f x).toReal + ⟪f' x, u - x⟫ := by rfl

@[simp] theorem linearization_self (f : H → EReal) (f' : H → H) (x : H) :
    linearization f f' x x = (f x).toReal := by
  simp [linearization_def]

/-- Extended-real affine linearization `u ↦ (\ell_f(u; x) : EReal)`. -/
def erealLinearization (f : H → EReal) (f' : H → H) (x u : H) : EReal :=
  (linearization f f' x u : EReal)

/-- Defining formula for `erealLinearization`. -/
theorem erealLinearization_def (f : H → EReal) (f' : H → H) (x u : H) :
    erealLinearization f f' x u = (linearization f f' x u : EReal) := by rfl

@[simp] theorem erealLinearization_ne_bot (f : H → EReal) (f' : H → H) (x u : H) :
    erealLinearization f f' x u ≠ ⊥ := by
  rw [erealLinearization_def]; exact EReal.coe_ne_bot _

@[simp] theorem erealLinearization_ne_top (f : H → EReal) (f' : H → H) (x u : H) :
    erealLinearization f f' x u ≠ ⊤ := by
  rw [erealLinearization_def]; exact EReal.coe_ne_top _

@[simp] theorem toReal_erealLinearization (f : H → EReal) (f' : H → H) (x u : H) :
    (erealLinearization f f' x u).toReal = linearization f f' x u := by
  rw [erealLinearization_def, EReal.toReal_coe]

/-- Supporting lower bound `\ell_f(u; x) ≤ f(u)` in `ℝ` when `f'(x) ∈ \partial f(x)`. -/
theorem linearization_le_toReal {f : H → EReal} {f' : H → H} {x u : H}
    (hsub : f' x ∈ TauCeti.subdifferential (innerₗ H) f x) (hu : f u ≠ ⊤) :
    linearization f f' x u ≤ (f u).toReal := by
  rw [linearization_def, real_inner_comm]
  exact TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub hu

/-- Supporting lower bound `\ell_f(\cdot; x) ≤ f` in `EReal` when `f'(x) ∈ \partial f(x)`. -/
theorem erealLinearization_le {f : H → EReal} {f' : H → H} {x : H}
    (hsub : f' x ∈ TauCeti.subdifferential (innerₗ H) f x) (u : H) :
    erealLinearization f f' x u ≤ f u := by
  have h1 := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hsub u
  have hbot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hsub
  have htop := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hsub
  rw [erealLinearization_def, linearization_def, real_inner_comm, EReal.coe_add,
    EReal.coe_toReal htop hbot]
  exact h1

/-- Equation (`ineq:f`): `f(x) - \ell_f(x; y) ≤ 2 M ‖x - y‖` for `x, y ∈ \mathrm{dom}\,h`. -/
theorem toReal_sub_linearization_le {f h : H → EReal} {f' : H → H} {M : ℝ}
    (ho : IsCncoOracle f h f' M) {x y : H} (hx : h x ≠ ⊤) (hy : h y ≠ ⊤) :
    (f x).toReal - linearization f f' y x ≤ 2 * M * ‖x - y‖ := by
  have h1 : (f x).toReal + ⟪f' x, y - x⟫ ≤ (f y).toReal := by
    have := linearization_le_toReal (ho.subgrad hx) (ho.dom_subset hy)
    rwa [linearization_def] at this
  have h2 : (f x).toReal - (f y).toReal ≤ ⟪f' x, x - y⟫ := by
    rw [show x - y = -(y - x) by abel, inner_neg_right]; linarith
  have hcs1 : ⟪f' x, x - y⟫ ≤ M * ‖x - y‖ :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (ho.norm_subgrad_le hx) (norm_nonneg _))
  have hcs2 : -⟪f' y, x - y⟫ ≤ M * ‖x - y‖ := by
    rw [← inner_neg_left]
    exact (real_inner_le_norm _ _).trans (by
      rw [norm_neg]; exact mul_le_mul_of_nonneg_right (ho.norm_subgrad_le hy) (norm_nonneg _))
  rw [linearization_def]
  linarith

/-- `M`-Lipschitzness of `\ell_f(\cdot; x)` when `‖f'(x)‖ ≤ M`. -/
theorem abs_linearization_sub_le {f : H → EReal} {f' : H → H} {M : ℝ} {x : H}
    (hM : ‖f' x‖ ≤ M) (u v : H) :
    |linearization f f' x u - linearization f f' x v| ≤ M * ‖u - v‖ := by
  have hsub : linearization f f' x u - linearization f f' x v = ⟪f' x, u - v⟫ := by
    rw [linearization_def, linearization_def, add_sub_add_left_eq_sub, ← inner_sub_right,
      show u - x - (v - x) = u - v by abel]
  rw [hsub]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right hM (norm_nonneg _))

/-- Every extended-real linearization lies in `\overline{\mathrm{Conv}}(H)`. -/
theorem isClosedConvex_erealLinearization (f : H → EReal) (f' : H → H) (x : H) :
    IsClosedConvex (erealLinearization f f' x) := by
  have heq : erealLinearization f f' x =
      PaperLib.Optimization.compositeLinearModel (fun _ ↦ (0 : EReal)) (f x).toReal (f' x) x := by
    ext u
    simp [erealLinearization_def, linearization_def,
      PaperLib.Optimization.compositeLinearModel_apply]
  rw [heq, isClosedConvex_iff]
  refine ⟨PaperLib.Optimization.isProperPotential_compositeLinearModel
      ⟨fun _ ↦ EReal.zero_ne_bot, ⟨0, EReal.zero_ne_top⟩⟩ _ _ _,
    PaperLib.Optimization.convex_epigraph_compositeLinearModel ?_ _ _ _,
    PaperLib.Optimization.lowerSemicontinuous_compositeLinearModel lowerSemicontinuous_const _ _ _⟩
  have h0 : {p : H × ℝ | (0 : EReal) ≤ (p.2 : EReal)} = {p : H × ℝ | 0 ≤ p.2} := by
    ext p; simp
  rw [h0]
  intro p hp q hq a b ha hb _
  simp only [mem_ofPred_eq, Prod.smul_snd, Prod.snd_add, smul_eq_mul] at hp hq ⊢
  nlinarith

/-- The subdifferential of the affine linearization `\ell_f(\cdot; x)` at any point `u` is
`{f'(x)}`. -/
theorem mem_subdifferential_erealLinearization_iff (f : H → EReal) (f' : H → H) (x u s : H) :
    s ∈ TauCeti.subdifferential (innerₗ H) (erealLinearization f f' x) u ↔ s = f' x := by
  have heq : erealLinearization f f' x = fun z ↦ (linearization f f' x z : EReal) := by
    ext z; exact erealLinearization_def f f' x z
  rw [heq, TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro h
    have h0 : ∀ w : H, ⟪w, s - f' x⟫ ≤ 0 := by
      intro w
      have hw := h (u + w)
      simp only [linearization_def, innerₗ_apply_apply] at hw
      have h1 : u + w - x = (u - x) + w := by abel
      have h2 : u + w - u = w := by abel
      rw [h1, h2, inner_add_right] at hw
      rw [inner_sub_right, real_inner_comm (f' x) w]
      linarith
    have hnorm : ‖s - f' x‖ ^ 2 ≤ 0 := by
      have := h0 (s - f' x)
      rwa [real_inner_self_eq_norm_sq] at this
    have hzero : ‖s - f' x‖ = 0 := by nlinarith [norm_nonneg (s - f' x)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hzero)
  · rintro rfl z
    simp only [linearization_def, innerₗ_apply_apply]
    have h1 : z - x = (u - x) + (z - u) := by abel
    rw [h1, inner_add_right, real_inner_comm (z - u) (f' x)]
    linarith

/-! ### Strong convexity and subdifferential calculus for `h^\lambda` -/

/-- Strong convexity of `u ↦ (h^\lambda u).toReal` on `\mathrm{dom}\,h` with modulus
`1 / \lambda`. -/
theorem strongConvexOn_toReal_proxRegularizer {h : H → EReal} (hh : IsClosedConvex h)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : H) :
    StrongConvexOn {u : H | h u ≠ ⊤} (1 / lam) (fun u ↦ (proxRegularizer h lam x₀ u).toReal) := by
  have hquad := Optimization.strongConvexOn_norm_sub_sq_div (H := H) convex_univ x₀ hlam
  refine ⟨hh.convex_dom, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmem : h (a • x + b • y) ≠ ⊤ := hh.convex_dom hx hy ha hb hab
  have h1 := hh.convexOn_toReal.2 hx hy ha hb hab
  have h2 := hquad.2 (mem_univ x) (mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h1 h2 ⊢
  rw [toReal_proxRegularizer (hh.ne_bot _) hmem, toReal_proxRegularizer (hh.ne_bot _) hx,
    toReal_proxRegularizer (hh.ne_bot _) hy]
  linarith

/-- `h^\lambda \in \overline{\mathrm{Conv}}(H)` whenever `h \in \overline{\mathrm{Conv}}(H)` and
`\lambda > 0`. -/
theorem isClosedConvex_proxRegularizer {h : H → EReal} (hh : IsClosedConvex h)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : H) :
    IsClosedConvex (proxRegularizer h lam x₀) := by
  rw [isClosedConvex_iff]
  refine ⟨⟨fun u ↦ proxRegularizer_ne_bot (hh.ne_bot u) lam x₀, ?_⟩, ?_, ?_⟩
  · obtain ⟨z₀, hz₀⟩ := hh.exists_ne_top
    exact ⟨z₀, (proxRegularizer_ne_top_iff (hh.ne_bot z₀) lam x₀).mpr hz₀⟩
  · intro p hp q hq a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul] at hp hq ⊢
    have hp_top : proxRegularizer h lam x₀ p.1 ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top p.2) hp
    have hq_top : proxRegularizer h lam x₀ q.1 ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top q.2) hq
    have hp_h : h p.1 ≠ ⊤ := (proxRegularizer_ne_top_iff (hh.ne_bot p.1) lam x₀).mp hp_top
    have hq_h : h q.1 ≠ ⊤ := (proxRegularizer_ne_top_iff (hh.ne_bot q.1) lam x₀).mp hq_top
    have hmem : h (a • p.1 + b • q.1) ≠ ⊤ := hh.convex_dom hp_h hq_h ha hb hab
    have hconv := (strongConvexOn_toReal_proxRegularizer hh hlam x₀).convexOn
      (fun r ↦ by positivity)
    have hle := hconv.2 hp_h hq_h ha hb hab
    simp only [smul_eq_mul] at hle
    have hp_r : (proxRegularizer h lam x₀ p.1).toReal ≤ p.2 := by
      rw [← EReal.coe_le_coe_iff,
        EReal.coe_toReal hp_top (proxRegularizer_ne_bot (hh.ne_bot _) _ _)]
      exact hp
    have hq_r : (proxRegularizer h lam x₀ q.1).toReal ≤ q.2 := by
      rw [← EReal.coe_le_coe_iff,
        EReal.coe_toReal hq_top (proxRegularizer_ne_bot (hh.ne_bot _) _ _)]
      exact hq
    have hcomb_top : proxRegularizer h lam x₀ (a • p.1 + b • q.1) ≠ ⊤ :=
      (proxRegularizer_ne_top_iff (hh.ne_bot _) lam x₀).mpr hmem
    rw [← EReal.coe_toReal hcomb_top (proxRegularizer_ne_bot (hh.ne_bot _) _ _),
      EReal.coe_le_coe_iff]
    nlinarith
  · have heq : proxRegularizer h lam x₀ =
        fun u ↦ h u + ((‖u - x₀‖ ^ 2 / (2 * lam) : ℝ) : EReal) := by
      ext u; exact proxRegularizer_def h lam x₀ u
    rw [heq]
    have hcont : Continuous (fun u : H ↦ ‖u - x₀‖ ^ 2 / (2 * lam)) :=
      ((continuous_id.sub continuous_const).norm.pow 2).div_const (2 * lam)
    exact lowerSemicontinuous_add_coe hh.ne_bot hh.lowerSemicontinuous hcont

/-- Subdifferential equivalence for `h^\lambda`:
`v ∈ \partial h^\lambda(x) ↔ v + \lambda^{-1}(x_0 - x) ∈ \partial h(x)`. -/
theorem mem_subdifferential_proxRegularizer_iff {h : H → EReal} (hh : IsClosedConvex h)
    {lam : ℝ} (hlam : 0 < lam) (x₀ x v : H) :
    v ∈ TauCeti.subdifferential (innerₗ H) (proxRegularizer h lam x₀) x ↔
      v + lam⁻¹ • (x₀ - x) ∈ TauCeti.subdifferential (innerₗ H) h x := by
  have hiff_real : ∀ (g : H → EReal) (w : H), (∀ z, g z ≠ ⊥) →
      (w ∈ TauCeti.subdifferential (innerₗ H) g x ↔
        g x ≠ ⊤ ∧ ∀ z, g z ≠ ⊤ → (g x).toReal + ⟪z - x, w⟫ ≤ (g z).toReal) := by
    intro g w hg
    constructor
    · intro hw
      exact ⟨TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hw, fun z hz ↦
        TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hw hz⟩
    · rintro ⟨hx, hle⟩
      exact (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (innerₗ H) hg hx).mpr hle
  rw [hiff_real _ _ (fun z ↦ proxRegularizer_ne_bot (hh.ne_bot z) lam x₀),
    hiff_real _ _ hh.ne_bot, proxRegularizer_ne_top_iff (hh.ne_bot x)]
  constructor
  · rintro ⟨hx, hle⟩
    refine ⟨hx, fun z hz ↦ ?_⟩
    have hstep : ∀ t : ℝ, 0 < t → t ≤ 1 →
        (h x).toReal + ⟪z - x, v + lam⁻¹ • (x₀ - x)⟫ ≤
          (h z).toReal + t * (‖z - x‖ ^ 2 / (2 * lam)) := by
      intro t ht0 ht1
      set u := (1 - t) • x + t • z with hu_def
      have hu_dom : h u ≠ ⊤ := hh.convex_dom hx hz (by linarith) (le_of_lt ht0) (by ring)
      have hu_le := hle u ((proxRegularizer_ne_top_iff (hh.ne_bot u) lam x₀).mpr hu_dom)
      rw [toReal_proxRegularizer (hh.ne_bot x) hx, toReal_proxRegularizer (hh.ne_bot u) hu_dom]
        at hu_le
      have hconv_u : (h u).toReal ≤ (1 - t) * (h x).toReal + t * (h z).toReal := by
        simpa [hu_def, smul_eq_mul] using hh.convexOn_toReal.2 hx hz (by linarith) (le_of_lt ht0)
          (by ring)
      have hux : u - x = t • (z - x) := by
        rw [hu_def, sub_smul, one_smul, smul_sub]; abel
      have hux₀ : u - x₀ = (x - x₀) + t • (z - x) := by
        rw [← hux]; abel
      have hnorm : ‖u - x₀‖ ^ 2 =
          ‖x - x₀‖ ^ 2 + 2 * t * ⟪x - x₀, z - x⟫ + t ^ 2 * ‖z - x‖ ^ 2 := by
        rw [hux₀, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (le_of_lt ht0)]
        ring
      have hcomb : t * ((h x).toReal + ⟪z - x, v⟫ - (h z).toReal) ≤
          (2 * t * ⟪x - x₀, z - x⟫ + t ^ 2 * ‖z - x‖ ^ 2) / (2 * lam) := by
        rw [hux, inner_smul_left] at hu_le
        simp only [conj_trivial] at hu_le
        rw [hnorm] at hu_le
        have hdiv_split : (‖x - x₀‖ ^ 2 + 2 * t * ⟪x - x₀, z - x⟫ + t ^ 2 * ‖z - x‖ ^ 2) /
            (2 * lam) = ‖x - x₀‖ ^ 2 / (2 * lam) +
            (2 * t * ⟪x - x₀, z - x⟫ + t ^ 2 * ‖z - x‖ ^ 2) / (2 * lam) := by ring
        rw [hdiv_split] at hu_le
        nlinarith
      have hdiv : (h x).toReal + ⟪z - x, v⟫ - (h z).toReal ≤
          (2 * ⟪x - x₀, z - x⟫ + t * ‖z - x‖ ^ 2) / (2 * lam) := by
        have hmul : t * ((h x).toReal + ⟪z - x, v⟫ - (h z).toReal) ≤
            t * ((2 * ⟪x - x₀, z - x⟫ + t * ‖z - x‖ ^ 2) / (2 * lam)) := by
          have hrew : t * ((2 * ⟪x - x₀, z - x⟫ + t * ‖z - x‖ ^ 2) / (2 * lam)) =
              (2 * t * ⟪x - x₀, z - x⟫ + t ^ 2 * ‖z - x‖ ^ 2) / (2 * lam) := by ring
          linarith
        exact le_of_mul_le_mul_left hmul ht0
      have hinn : ⟪z - x, lam⁻¹ • (x₀ - x)⟫ = -(2 * ⟪x - x₀, z - x⟫ / (2 * lam)) := by
        rw [inner_smul_right, show x₀ - x = -(x - x₀) by abel, inner_neg_right,
          real_inner_comm (z - x) (x - x₀)]
        field_simp [ne_of_gt hlam]
      rw [inner_add_right, hinn]
      have hsplit : (2 * ⟪x - x₀, z - x⟫ + t * ‖z - x‖ ^ 2) / (2 * lam) =
          2 * ⟪x - x₀, z - x⟫ / (2 * lam) + t * (‖z - x‖ ^ 2 / (2 * lam)) := by ring
      linarith
    by_contra hlt
    push Not at hlt
    set δ := (h x).toReal + ⟪z - x, v + lam⁻¹ • (x₀ - x)⟫ - (h z).toReal
    have hδ_pos : 0 < δ := by linarith
    set c := ‖z - x‖ ^ 2 / (2 * lam)
    have hc_nonneg : 0 ≤ c := by positivity
    set t := min 1 (δ / (2 * (c + 1)))
    have ht0 : 0 < t := lt_min zero_lt_one (by positivity)
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht_le : t ≤ δ / (2 * (c + 1)) := min_le_right _ _
    have hbound := hstep t ht0 ht1
    have htc : t * c ≤ δ / 2 := by
      calc t * c ≤ (δ / (2 * (c + 1))) * c := mul_le_mul_of_nonneg_right ht_le hc_nonneg
        _ = (δ / 2) * (c / (c + 1)) := by field_simp
        _ ≤ (δ / 2) * 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [div_le_one (by positivity)]; linarith
        _ = δ / 2 := mul_one _
    linarith
  · rintro ⟨hx, hle⟩
    refine ⟨hx, fun z hz ↦ ?_⟩
    have hz_h : h z ≠ ⊤ := (proxRegularizer_ne_top_iff (hh.ne_bot z) lam x₀).mp hz
    rw [toReal_proxRegularizer (hh.ne_bot x) hx, toReal_proxRegularizer (hh.ne_bot z) hz_h]
    have hsub := hle z hz_h
    rw [inner_add_right, inner_smul_right] at hsub
    have hquad : ‖z - x₀‖ ^ 2 - ‖x - x₀‖ ^ 2 =
        2 * ⟪z - x, x - x₀⟫ + ‖z - x‖ ^ 2 := by
      have : z - x₀ = (z - x) + (x - x₀) := by abel
      rw [this, norm_add_sq_real]; ring
    have hnonneg : 0 ≤ ‖z - x‖ ^ 2 / (2 * lam) := by positivity
    have hinner : ⟪z - x, x₀ - x⟫ = -⟪z - x, x - x₀⟫ := by
      rw [show x₀ - x = -(x - x₀) by abel, inner_neg_right]
    rw [hinner] at hsub
    have hdiff : ‖z - x₀‖ ^ 2 / (2 * lam) - ‖x - x₀‖ ^ 2 / (2 * lam) =
        lam⁻¹ * ⟪z - x, x - x₀⟫ + ‖z - x‖ ^ 2 / (2 * lam) := by
      rw [← sub_div, hquad]
      field_simp [ne_of_gt hlam]
    linarith

/-- Convexity of `u ↦ (\phi^\lambda u).toReal` on `\mathrm{dom}\,h` when
`\mathrm{dom}\,h \subset \mathrm{dom}\,f`. -/
theorem convexOn_toReal_proxObjective {f h : H → EReal} (hf : IsClosedConvex f)
    (hh : IsClosedConvex h) (hdom : ∀ u, h u ≠ ⊤ → f u ≠ ⊤)
    {lam : ℝ} (hlam : 0 < lam) (x₀ : H) :
    ConvexOn ℝ {u : H | h u ≠ ⊤} (fun u ↦ (proxObjective f h lam x₀ u).toReal) := by
  have hf_on : ConvexOn ℝ {u : H | h u ≠ ⊤} (fun u ↦ (f u).toReal) :=
    hf.convexOn_toReal.subset (fun u hu ↦ hdom u hu) hh.convex_dom
  have hh_on : ConvexOn ℝ {u : H | h u ≠ ⊤} (fun u ↦ (proxRegularizer h lam x₀ u).toReal) :=
    (strongConvexOn_toReal_proxRegularizer hh hlam x₀).convexOn (fun r ↦ by positivity)
  have hsum := hf_on.add hh_on
  refine ⟨hh.convex_dom, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmem := hh.convex_dom hx hy ha hb hab
  have hstep := hsum.2 hx hy ha hb hab
  simp only [Pi.add_apply, smul_eq_mul] at hstep ⊢
  rw [toReal_proxObjective (hf.ne_bot _) (hdom _ hmem) (hh.ne_bot _) hmem,
    toReal_proxObjective (hf.ne_bot _) (hdom _ hx) (hh.ne_bot _) hx,
    toReal_proxObjective (hf.ne_bot _) (hdom _ hy) (hh.ne_bot _) hy]
  rw [toReal_proxRegularizer (hh.ne_bot _) hmem,
    toReal_proxRegularizer (hh.ne_bot _) hx,
    toReal_proxRegularizer (hh.ne_bot _) hy] at hstep
  linarith

/-! ### Quadratic growth at proximal subproblem minimizers -/

/-- Strong-convexity quadratic growth at any minimizer `xStar` of `\Gamma + h^\lambda`
(Theorem 5.25(b) of Beck 2017). -/
theorem toReal_add_proxRegularizer_quad_growth {Γ h : H → EReal}
    (hΓ_bot : ∀ u, Γ u ≠ ⊥) (hh_bot : ∀ u, h u ≠ ⊥)
    (hΓ_conv : Convex ℝ {p : H × ℝ | Γ p.1 ≤ (p.2 : EReal)})
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ (p.2 : EReal)})
    {lam : ℝ} (hlam : 0 < lam) {x₀ xStar : H}
    (hΓ_star : Γ xStar ≠ ⊤) (hh_star : h xStar ≠ ⊤)
    (hmin : ∀ u : H,
      Γ xStar + proxRegularizer h lam x₀ xStar ≤ Γ u + proxRegularizer h lam x₀ u)
    {u : H} (hΓ_u : Γ u ≠ ⊤) (hh_u : h u ≠ ⊤) :
    (Γ xStar).toReal + (proxRegularizer h lam x₀ xStar).toReal +
        ‖u - xStar‖ ^ 2 / (2 * lam) ≤
      (Γ u).toReal + (proxRegularizer h lam x₀ u).toReal := by
  set F : H → EReal := fun z ↦ Γ z + h z
  have hF_bot : ∀ z, F z ≠ ⊥ := fun z ↦ EReal.add_ne_bot_iff.mpr ⟨hΓ_bot z, hh_bot z⟩
  have hF_conv : Convex ℝ {p : H × ℝ | F p.1 ≤ (p.2 : EReal)} := by
    intro p hp q hq a b ha hb hab
    simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, F] at hp hq ⊢
    have hp_top : Γ p.1 + h p.1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hp
    have hq_top : Γ q.1 + h q.1 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hq
    obtain ⟨hΓp, hhp⟩ := (ereal_add_ne_top_iff (hΓ_bot p.1) (hh_bot p.1)).mp hp_top
    obtain ⟨hΓq, hhq⟩ := (ereal_add_ne_top_iff (hΓ_bot q.1) (hh_bot q.1)).mp hq_top
    have h1 := TauCeti.le_coe_of_convex_epigraph hΓ_conv hΓp hΓq ha hb hab
    have h2 := TauCeti.le_coe_of_convex_epigraph hh_conv hhp hhq ha hb hab
    have hp_r : (Γ p.1).toReal + (h p.1).toReal ≤ p.2 := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hΓp (hΓ_bot _),
        EReal.coe_toReal hhp (hh_bot _)]
      exact hp
    have hq_r : (Γ q.1).toReal + (h q.1).toReal ≤ q.2 := by
      rw [← EReal.coe_le_coe_iff, EReal.coe_add, EReal.coe_toReal hΓq (hΓ_bot _),
        EReal.coe_toReal hhq (hh_bot _)]
      exact hq
    calc Γ (a • p.1 + b • q.1) + h (a • p.1 + b • q.1)
        ≤ (((a * (Γ p.1).toReal + b * (Γ q.1).toReal) +
            (a * (h p.1).toReal + b * (h q.1).toReal) : ℝ) : EReal) := by
          rw [EReal.coe_add]; exact add_le_add h1 h2
      _ ≤ ((a * p.2 + b * q.2 : ℝ) : EReal) := by
          rw [EReal.coe_le_coe_iff]; nlinarith
  have hminF : ∀ z : H, F xStar + ((‖xStar - x₀‖ ^ 2 / (2 * lam) : ℝ) : EReal) ≤
      F z + ((‖z - x₀‖ ^ 2 / (2 * lam) : ℝ) : EReal) := by
    intro z
    have hz := hmin z
    simp only [proxRegularizer_def, F] at hz ⊢
    rwa [add_assoc, add_assoc]
  have hFu_top : F u ≠ ⊤ := (ereal_add_ne_top_iff (hΓ_bot u) (hh_bot u)).mpr ⟨hΓ_u, hh_u⟩
  have hgrowth :=
    PaperLib.Optimization.le_add_norm_sq_of_forall_le hF_bot hF_conv hlam hminF hFu_top
  have hF_star_r : (F xStar).toReal = (Γ xStar).toReal + (h xStar).toReal :=
    EReal.toReal_add hΓ_star (hΓ_bot xStar) hh_star (hh_bot xStar)
  have hF_u_r : (F u).toReal = (Γ u).toReal + (h u).toReal :=
    EReal.toReal_add hΓ_u (hΓ_bot u) hh_u (hh_bot u)
  rw [toReal_proxRegularizer (hh_bot xStar) hh_star, toReal_proxRegularizer (hh_bot u) hh_u]
  linarith

/-! ### Jensen averaging for extended-real convex functions -/

/-- Unweighted average over `Finset.Icc 1 k`. -/
def avgIcc (x : ℕ → H) (k : ℕ) : H :=
  ((k : ℝ)⁻¹) • ∑ i ∈ Finset.Icc 1 k, x i

/-- Defining formula for `avgIcc`. -/
theorem avgIcc_def (x : ℕ → H) (k : ℕ) :
    avgIcc x k = ((k : ℝ)⁻¹) • ∑ i ∈ Finset.Icc 1 k, x i := by rfl

/-- Convex-combination membership for `avgIcc`. -/
theorem avgIcc_mem_of_convex {S : Set H} (hS : Convex ℝ S) {x : ℕ → H} {k : ℕ}
    (hk : 1 ≤ k) (hx : ∀ i ∈ Finset.Icc 1 k, x i ∈ S) :
    avgIcc x k ∈ S := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsum_w : ∑ _i ∈ Finset.Icc 1 k, (k : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_inv_cancel₀ (ne_of_gt hk_pos)]
  rw [avgIcc_def, Finset.smul_sum]
  exact hS.sum_mem (fun _ _ ↦ by positivity) hsum_w hx

/-- Jensen inequality for `EReal` convex-epigraph functions on `avgIcc`. -/
theorem toReal_avgIcc_le {g : H → EReal}
    (hg_bot : ∀ z, g z ≠ ⊥) (hg_conv : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)})
    {x : ℕ → H} {k : ℕ} (hk : 1 ≤ k) (hx : ∀ i ∈ Finset.Icc 1 k, g (x i) ≠ ⊤) :
    g (avgIcc x k) ≠ ⊤ ∧
      (g (avgIcc x k)).toReal ≤ ((k : ℝ)⁻¹) * ∑ i ∈ Finset.Icc 1 k, (g (x i)).toReal := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hsum_w : ∑ _i ∈ Finset.Icc 1 k, (k : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
      mul_inv_cancel₀ (ne_of_gt hk_pos)]
  have hdom : Convex ℝ {z : H | g z ≠ ⊤} := TauCeti.convex_setOf_ne_top hg_conv
  have hmem : avgIcc x k ∈ {z : H | g z ≠ ⊤} := avgIcc_mem_of_convex hdom hk hx
  refine ⟨hmem, ?_⟩
  have hconvOn : ConvexOn ℝ {z : H | g z ≠ ⊤} (fun z ↦ (g z).toReal) :=
    TauCeti.convexOn_toReal hg_conv hg_bot
  have hj := hconvOn.map_sum_le (t := Finset.Icc 1 k) (w := fun _ ↦ (k : ℝ)⁻¹) (p := x)
    (fun _ _ ↦ by positivity) hsum_w hx
  rw [avgIcc_def, Finset.smul_sum]
  simpa [Finset.mul_sum, smul_eq_mul] using hj

end HilbertSpace

end Papers.arxiv_2412_00585
