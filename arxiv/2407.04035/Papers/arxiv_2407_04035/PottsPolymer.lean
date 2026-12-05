module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula M. S. Fialho, Emanuel Juliano, Aldo
   Procacci, "A remark on the Whitney Broken Circuit Theorem", arXiv:2407.04035 (v1),
   https://arxiv.org/abs/2407.04035v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Papers.arxiv_2407_04035.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat

/-!
# Antiferromagnetic Potts Model and Polymer Gas Representation

This module develops under standard Lean axioms the statistical-mechanical representation of the
chromatic polynomial via the zero-temperature antiferromagnetic `q`-state Potts model and its
hard-core polymer gas Mayer expansion from Paula M. S. Fialho, Emanuel Juliano, and Aldo Procacci,
*"A remark on the Whitney Broken Circuit Theorem"* (`arXiv:2407.04035v1`, Section 2 and Appendix):

1. **Finite-temperature `q`-state Potts model**: `kroneckerDelta`, `edgeKronecker`, `pottsEnergy`,
   `pottsPartition`, and `pottsProb`, together with strict positivity of the partition function
   and normalization of the Gibbs probability distribution.
2. **Antiferromagnetic zero-temperature Potts model**: extended-real couplings `zeroTempCoupling`
   on `offDiagPairs`, extended Boltzmann weights `expNegENNReal`, `pottsZeroTempPartition`, and
   `pottsZeroTempProb`, proving both the exact equality with `(properColorings G q).card` and
   `G.chromaticPolynomial.eval (q : ℤ)` and the analytic `β → +∞` (`Filter.atTop`) zero-temperature
   limits for `J < 0`.
3. **Mayer cluster expansion and polymer gas representation**: `disjointNontrivialConfigs`,
   `mayerEdgeFactor`, `mayerActivity`, `polymerActivity`, and `polymerPartition`, establishing the
   Appendix Mayer expansion, color-summation identities, and the hard-core polymer gas
   representation of the zero-temperature Potts partition function and chromatic polynomial.

## Main declarations

- `Papers.arxiv_2407_04035.kroneckerDelta`, `Papers.arxiv_2407_04035.edgeKronecker`,
  `Papers.arxiv_2407_04035.pottsEnergy`, `Papers.arxiv_2407_04035.pottsPartition`,
  `Papers.arxiv_2407_04035.pottsProb`, `Papers.arxiv_2407_04035.sum_pottsProb_eq_one`
- `Papers.arxiv_2407_04035.offDiagPairs`, `Papers.arxiv_2407_04035.zeroTempCoupling`,
  `Papers.arxiv_2407_04035.edgeKroneckerENNReal`, `Papers.arxiv_2407_04035.expNegENNReal`,
  `Papers.arxiv_2407_04035.pottsZeroTempPartition`,
  `Papers.arxiv_2407_04035.pottsZeroTempProb`,
  `Papers.arxiv_2407_04035.pottsZeroTempPartition_eq_card_properColorings`,
  `Papers.arxiv_2407_04035.pottsZeroTempPartition_eq_chromaticPolynomial`,
  `Papers.arxiv_2407_04035.tendsto_pottsPartition_atTop_of_neg`,
  `Papers.arxiv_2407_04035.tendsto_pottsProb_atTop_of_neg`
- `Papers.arxiv_2407_04035.disjointNontrivialConfigs`,
  `Papers.arxiv_2407_04035.mayerEdgeFactor`, `Papers.arxiv_2407_04035.mayerActivity`,
  `Papers.arxiv_2407_04035.sum_prod_edgeKronecker_eq_q`,
  `Papers.arxiv_2407_04035.sum_mayerActivity_eq`
- `Papers.arxiv_2407_04035.polymerActivity`, `Papers.arxiv_2407_04035.polymerPartition`,
  `Papers.arxiv_2407_04035.polymerPartition_eq_sum_polymerGasConfigs`,
  `Papers.arxiv_2407_04035.pottsZeroTempPartition_eq_polymerPartition`,
  `Papers.arxiv_2407_04035.chromaticPolynomial_eval_nat_eq_polymerPartition`

## Source correspondence

- `main.tex` (`arXiv:2407.04035v1`, Section 2, lines 434–510, and
  Appendix, lines 558–656):
  - Lines 438–462, `(2.1)`, and `(2.2)`: `kroneckerDelta`,
    `edgeKronecker`, `pottsEnergy`, `pottsPartition`, `pottsProb`, `pottsPartition_pos`,
    `sum_pottsProb_eq_one`
  - Lines 463–476, `(2.3)`, `(A.1)`, and `(A.2)`: `offDiagPairs`, `zeroTempCoupling`,
    `edgeKroneckerENNReal`, `expNegENNReal`,
    `pottsZeroTempPartition`, `pottsZeroTempProb`,
    `pottsZeroTempPartition_eq_card_properColorings`,
    `pottsZeroTempPartition_eq_chromaticPolynomial`, `tendsto_pottsBoltzmann_atTop_of_neg`,
    `tendsto_pottsPartition_atTop_of_neg`, `tendsto_pottsProb_atTop_of_neg`,
    `pottsZeroTempProb_ne_zero_iff`, `pottsZeroTempProb_eq_inv_of_mem_properColorings`
  - Lines 575–640, `(A.3)`, `(A.4)`, and `(A.5)`: `disjointNontrivialConfigs`,
    `mayerEdgeFactor`, `mayerActivity`,
    `expNegENNReal_sum_eq_sum_mayerActivity`, `expNegENNReal_sum_eq_one_add_tsum_mayerActivity`,
    `chromaticPolynomial_eq_sum_mayerActivity`,
    `chromaticPolynomial_eq_one_add_tsum_mayerActivity`, `sum_prod_edgeKronecker_eq_q`,
    `sum_connectedGraphs_zeroTempCoupling_eq`, `sum_mayerActivity_eq`
  - Proposition 2.1, `(2.4)`, `(2.5)`, and
    `(2.6)`: `polymerActivity`, `polymerPartition`,
    `summable_polymerPartition_term`, `polymerPartition_eq_one_add_tsum`,
    `polymerPartition_eq_sum_polymerGasConfigs`, `pottsZeroTempPartition_eq_polymerPartition`,
    `chromaticPolynomial_eval_nat_eq_polymerPartition`

## Formalization Notes

None.
-/

public section

open Filter Polynomial

namespace Papers.arxiv_2407_04035

/-! ### 1. Finite-temperature `q`-state Potts model -/

/-- Real-valued Kronecker symbol `\delta_{a b}`, equal to `1` if `a = b` and `0` otherwise. -/
noncomputable def kroneckerDelta {α : Type*} (a b : α) : ℝ :=
  have _ := Classical.propDecidable (a = b)
  if a = b then 1 else 0

/-- Definitional unfolding of `kroneckerDelta`. -/
theorem kroneckerDelta_def {α : Type*} (a b : α) :
    kroneckerDelta a b =
      have _ := Classical.propDecidable (a = b)
      if a = b then 1 else 0 := by rfl

/-- Evaluating `kroneckerDelta` on equal arguments gives `1`. -/
@[simp, grind =] theorem kroneckerDelta_self {α : Type*} (a : α) :
    kroneckerDelta a a = 1 := by
  simp [kroneckerDelta]

/-- Evaluating `kroneckerDelta` on equal arguments `a = b` gives `1`. -/
theorem kroneckerDelta_of_eq {α : Type*} {a b : α} (h : a = b) :
    kroneckerDelta a b = 1 := by
  subst h; exact kroneckerDelta_self a

/-- Evaluating `kroneckerDelta` on distinct arguments gives `0`. -/
theorem kroneckerDelta_of_ne {α : Type*} {a b : α} (h : a ≠ b) :
    kroneckerDelta a b = 0 := by
  simp [kroneckerDelta, h]

/-- Symmetry of `kroneckerDelta`. -/
theorem kroneckerDelta_symm {α : Type*} (a b : α) :
    kroneckerDelta a b = kroneckerDelta b a := by
  by_cases h : a = b
  · subst h; rfl
  · rw [kroneckerDelta_of_ne h, kroneckerDelta_of_ne (Ne.symm h)]

/-- `kroneckerDelta` is always nonnegative. -/
theorem kroneckerDelta_nonneg {α : Type*} (a b : α) : 0 ≤ kroneckerDelta a b := by
  by_cases h : a = b
  · rw [kroneckerDelta_of_eq h]; exact zero_le_one
  · rw [kroneckerDelta_of_ne h]

/-- Edge Kronecker observable `\delta_{\sigma_x \sigma_y}` lifted to unordered vertex pairs
`e : Sym2 V`. -/
noncomputable def edgeKronecker {V α : Type*} (σ : V → α) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun x y ↦ kroneckerDelta (σ x) (σ y), fun x y ↦ kroneckerDelta_symm (σ x) (σ y)⟩ e

/-- Definitional unfolding of `edgeKronecker`. -/
theorem edgeKronecker_def {V α : Type*} (σ : V → α) (e : Sym2 V) :
    edgeKronecker σ e =
      Sym2.lift ⟨fun x y ↦ kroneckerDelta (σ x) (σ y),
        fun x y ↦ kroneckerDelta_symm (σ x) (σ y)⟩ e := by rfl

/-- Evaluating `edgeKronecker` on an unordered pair `s(x, y)` gives
`kroneckerDelta (σ x) (σ y)`. -/
@[simp, grind =] theorem edgeKronecker_mk {V α : Type*} (σ : V → α) (x y : V) :
    edgeKronecker σ s(x, y) = kroneckerDelta (σ x) (σ y) := by rfl

/-- `edgeKronecker` is nonnegative on every pair. -/
theorem edgeKronecker_nonneg {V α : Type*} (σ : V → α) (e : Sym2 V) :
    0 ≤ edgeKronecker σ e := by
  induction e with | h x y => exact kroneckerDelta_nonneg (σ x) (σ y)

/-- Energy `H_{\mathbb{G}}(\bm{\sigma}) = -J \sum_{\{x,y\}\in\mathbb{E}} \delta_{\sigma_x\sigma_y}`
of a spin configuration `σ : V → Fin q` in the `q`-state Potts model on `G` with coupling `J`. -/
noncomputable def pottsEnergy {V : Type*} [Fintype V] {q : ℕ} (G : SimpleGraph V) (J : ℝ)
    (σ : V → Fin q) : ℝ :=
  -J * ∑ e ∈ graphEdges G, edgeKronecker σ e

/-- Definitional unfolding of `pottsEnergy`. -/
theorem pottsEnergy_def {V : Type*} [Fintype V] {q : ℕ} (G : SimpleGraph V) (J : ℝ)
    (σ : V → Fin q) :
    pottsEnergy G J σ = -J * ∑ e ∈ graphEdges G, edgeKronecker σ e := by rfl

/-- Every proper coloring `σ ∈ properColorings G q` has zero Potts energy. -/
@[simp] theorem pottsEnergy_of_mem_properColorings {V : Type*} [Fintype V] {q : ℕ}
    {G : SimpleGraph V} (J : ℝ) {σ : V → Fin q} (hσ : σ ∈ properColorings G q) :
    pottsEnergy G J σ = 0 := by
  rw [pottsEnergy_def]
  have hsum : ∑ e ∈ graphEdges G, edgeKronecker σ e = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    induction e with | h x y =>
      exact kroneckerDelta_of_ne (mem_properColorings.mp hσ (mk_mem_graphEdges.mp he))
  rw [hsum, mul_zero]

/-- In the antiferromagnetic regime `J < 0`, every spin configuration has nonnegative Potts energy,
and improper configurations have strictly positive Potts energy. -/
theorem pottsEnergy_nonneg_of_neg {V : Type*} [Fintype V] {q : ℕ} (G : SimpleGraph V) {J : ℝ}
    (hJ : J < 0) (σ : V → Fin q) :
    0 ≤ pottsEnergy G J σ ∧ (σ ∉ properColorings G q → 0 < pottsEnergy G J σ) := by
  refine ⟨?_, fun hnot ↦ ?_⟩
  · rw [pottsEnergy_def]
    exact mul_nonneg (neg_nonneg.mpr hJ.le)
      (Finset.sum_nonneg fun e _ ↦ edgeKronecker_nonneg σ e)
  · rw [mem_properColorings] at hnot
    push Not at hnot
    obtain ⟨x, y, hxy, heq⟩ := hnot
    rw [pottsEnergy_def]
    refine mul_pos (neg_pos.mpr hJ) ?_
    refine Finset.sum_pos' (fun e _ ↦ edgeKronecker_nonneg σ e)
      ⟨s(x, y), mk_mem_graphEdges.mpr hxy, ?_⟩
    rw [edgeKronecker_mk, kroneckerDelta_of_eq heq]
    exact zero_lt_one

/-- Strict positivity of `pottsEnergy` on improper configurations when `J < 0`. -/
theorem pottsEnergy_pos_of_neg_of_notMem_properColorings {V : Type*} [Fintype V] {q : ℕ}
    {G : SimpleGraph V} {J : ℝ} (hJ : J < 0) {σ : V → Fin q}
    (hσ : σ ∉ properColorings G q) : 0 < pottsEnergy G J σ :=
  (pottsEnergy_nonneg_of_neg G hJ σ).2 hσ

/-- Finite-temperature partition function `Z_{\mathbb{G}}(q, \beta)` of the `q`-state Potts model
on `G` with coupling `J` at inverse temperature `β`. -/
noncomputable def pottsPartition {V : Type*} [Fintype V] (G : SimpleGraph V) (J : ℝ) (q : ℕ)
    (β : ℝ) : ℝ :=
  ∑ σ ∈ vertexColorings V q, Real.exp (-β * pottsEnergy G J σ)

/-- Definitional unfolding of `pottsPartition`. -/
theorem pottsPartition_def {V : Type*} [Fintype V] (G : SimpleGraph V) (J : ℝ) (q : ℕ)
    (β : ℝ) :
    pottsPartition G J q β =
      ∑ σ ∈ vertexColorings V q, Real.exp (-β * pottsEnergy G J σ) := by rfl

/-- `pottsPartition` is nonnegative for all parameters. -/
theorem pottsPartition_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (J : ℝ) (q : ℕ)
    (β : ℝ) : 0 ≤ pottsPartition G J q β :=
  Finset.sum_nonneg fun _ _ ↦ Real.exp_nonneg _

/-- `pottsPartition G J q β` is strictly positive whenever `0 < q` or `IsEmpty V`. -/
theorem pottsPartition_pos {V : Type*} [Fintype V] (G : SimpleGraph V) (J : ℝ) {q : ℕ}
    (β : ℝ) (h : 0 < q ∨ IsEmpty V) : 0 < pottsPartition G J q β := by
  have hne : (vertexColorings V q).Nonempty := by
    rcases h with hq | hempty
    · exact ⟨fun _ ↦ ⟨0, hq⟩, mem_vertexColorings _⟩
    · exact ⟨fun v ↦ False.elim (hempty.false v), mem_vertexColorings _⟩
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hne

/-- `pottsPartition G J q β` is strictly positive for any positive number of states `0 < q`. -/
theorem pottsPartition_pos_of_pos {V : Type*} [Fintype V] (G : SimpleGraph V) (J : ℝ) {q : ℕ}
    (hq : 0 < q) (β : ℝ) : 0 < pottsPartition G J q β :=
  pottsPartition_pos G J β (.inl hq)

/-- Finite-temperature Gibbs probability `\mathrm{Prob}(\bm{\sigma})` of a spin configuration
`σ : V → Fin q` in the `q`-state Potts model on `G`. -/
noncomputable def pottsProb {V : Type*} [Fintype V] (G : SimpleGraph V) (J : ℝ) (q : ℕ)
    (β : ℝ) (σ : V → Fin q) : ℝ :=
  Real.exp (-β * pottsEnergy G J σ) / pottsPartition G J q β

/-- Definitional unfolding of `pottsProb`. -/
theorem pottsProb_def {V : Type*} [Fintype V] (G : SimpleGraph V) (J : ℝ) (q : ℕ) (β : ℝ)
    (σ : V → Fin q) :
    pottsProb G J q β σ = Real.exp (-β * pottsEnergy G J σ) / pottsPartition G J q β := by rfl

/-- Finite-temperature Gibbs probabilities are nonnegative. -/
theorem pottsProb_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V) (J : ℝ) (q : ℕ) (β : ℝ)
    (σ : V → Fin q) : 0 ≤ pottsProb G J q β σ :=
  div_nonneg (Real.exp_nonneg _) (pottsPartition_nonneg G J q β)

/-- When `0 < q`, the Gibbs probabilities `pottsProb G J q β` sum to `1` over all vertex
colorings. -/
theorem sum_pottsProb_eq_one {V : Type*} [Fintype V] (G : SimpleGraph V) (J : ℝ) {q : ℕ}
    (hq : 0 < q) (β : ℝ) :
    ∑ σ ∈ vertexColorings V q, pottsProb G J q β σ = 1 := by
  simp_rw [pottsProb_def, div_eq_mul_inv, ← Finset.sum_mul, ← pottsPartition_def]
  exact mul_inv_cancel₀ (pottsPartition_pos_of_pos G J hq β).ne'

/-! ### 2. Antiferromagnetic zero-temperature Potts model -/

/-- Finite set of all `2`-element subsets `{x, y} ⊂ V`, represented as non-diagonal elements of
`Sym2 V`. -/
noncomputable def offDiagPairs (V : Type*) [Fintype V] : Finset (Sym2 V) :=
  (Set.toFinite {e : Sym2 V | ¬ e.IsDiag}).toFinset

/-- Definitional unfolding of `offDiagPairs`. -/
theorem offDiagPairs_def (V : Type*) [Fintype V] :
    offDiagPairs V = (Set.toFinite {e : Sym2 V | ¬ e.IsDiag}).toFinset := by rfl

/-- Membership in `offDiagPairs V` characterizes non-diagonal unordered pairs. -/
@[simp, grind =] theorem mem_offDiagPairs {V : Type*} [Fintype V] {e : Sym2 V} :
    e ∈ offDiagPairs V ↔ ¬ e.IsDiag :=
  (Set.toFinite _).mem_toFinset

/-- `s(x, y) ∈ offDiagPairs V` holds iff `x ≠ y`. -/
theorem mk_mem_offDiagPairs {V : Type*} [Fintype V] {x y : V} :
    s(x, y) ∈ offDiagPairs V ↔ x ≠ y := by
  rw [mem_offDiagPairs, Sym2.mk_isDiag_iff]

/-- Every edge of `G` belongs to `offDiagPairs V`. -/
theorem graphEdges_subset_offDiagPairs {V : Type*} [Fintype V] (G : SimpleGraph V) :
    graphEdges G ⊆ offDiagPairs V := fun _ he ↦
  mem_offDiagPairs.mpr (G.not_isDiag_of_mem_edgeSet (mem_graphEdges.mp he))

/-- The edges of the complete graph `⊤` on `V` coincide with `offDiagPairs V`. -/
theorem graphEdges_top (V : Type*) [Fintype V] :
    graphEdges (⊤ : SimpleGraph V) = offDiagPairs V := by
  ext e
  induction e with | h x y =>
    rw [mk_mem_graphEdges, SimpleGraph.top_adj, mk_mem_offDiagPairs]

/-- Zero-temperature antiferromagnetic coupling `J_{xy} \in [0, +\infty]`, equal to `⊤` on edges of
`G` and `0` otherwise. -/
noncomputable def zeroTempCoupling {V : Type*} [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    ENNReal :=
  have _ := Classical.propDecidable (e ∈ graphEdges G)
  if e ∈ graphEdges G then ⊤ else 0

/-- Definitional unfolding of `zeroTempCoupling`. -/
theorem zeroTempCoupling_def {V : Type*} [Fintype V] (G : SimpleGraph V) (e : Sym2 V) :
    zeroTempCoupling G e =
      have _ := Classical.propDecidable (e ∈ graphEdges G)
      if e ∈ graphEdges G then ⊤ else 0 := by rfl

/-- On an edge `e ∈ graphEdges G`, `zeroTempCoupling G e = ⊤`. -/
theorem zeroTempCoupling_of_mem {V : Type*} [Fintype V] {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∈ graphEdges G) : zeroTempCoupling G e = ⊤ := by
  simp [zeroTempCoupling, he]

/-- Outside `graphEdges G`, `zeroTempCoupling G e = 0`. -/
theorem zeroTempCoupling_of_notMem {V : Type*} [Fintype V] {G : SimpleGraph V} {e : Sym2 V}
    (he : e ∉ graphEdges G) : zeroTempCoupling G e = 0 := by
  simp [zeroTempCoupling, he]

/-- Extended-nonnegative-real Kronecker observable `\delta_{\sigma_x \sigma_y} \in [0, +\infty]` on
`e : Sym2 V`, equal to `1` on monochromatic pairs and `0` otherwise. -/
noncomputable def edgeKroneckerENNReal {V α : Type*} (σ : V → α) (e : Sym2 V) : ENNReal :=
  ENNReal.ofReal (edgeKronecker σ e)

/-- Definitional unfolding of `edgeKroneckerENNReal`. -/
theorem edgeKroneckerENNReal_def {V α : Type*} (σ : V → α) (e : Sym2 V) :
    edgeKroneckerENNReal σ e = ENNReal.ofReal (edgeKronecker σ e) := by rfl

/-- Evaluating `edgeKroneckerENNReal` on `s(x, y)` gives
`ENNReal.ofReal (kroneckerDelta (σ x) (σ y))`. -/
@[simp, grind =] theorem edgeKroneckerENNReal_mk {V α : Type*} (σ : V → α) (x y : V) :
    edgeKroneckerENNReal σ s(x, y) = ENNReal.ofReal (kroneckerDelta (σ x) (σ y)) := by rfl

/-- On monochromatic pairs `σ x = σ y`, `edgeKroneckerENNReal σ s(x, y) = 1`. -/
theorem edgeKroneckerENNReal_mk_of_eq {V α : Type*} {σ : V → α} {x y : V} (h : σ x = σ y) :
    edgeKroneckerENNReal σ s(x, y) = 1 := by
  rw [edgeKroneckerENNReal_mk, kroneckerDelta_of_eq h, ENNReal.ofReal_one]

/-- On bichromatic pairs `σ x ≠ σ y`, `edgeKroneckerENNReal σ s(x, y) = 0`. -/
theorem edgeKroneckerENNReal_mk_of_ne {V α : Type*} {σ : V → α} {x y : V} (h : σ x ≠ σ y) :
    edgeKroneckerENNReal σ s(x, y) = 0 := by
  rw [edgeKroneckerENNReal_mk, kroneckerDelta_of_ne h, ENNReal.ofReal_zero]

/-- Extended Boltzmann exponential `x \mapsto e^{-x}` on `ENNReal`, sending `⊤` to `0` and finite
`x` to `Real.exp (-x.toReal)`. -/
noncomputable def expNegENNReal (x : ENNReal) : ℝ :=
  have _ := Classical.propDecidable (x = ⊤)
  if x = ⊤ then 0 else Real.exp (-x.toReal)

/-- Definitional unfolding of `expNegENNReal`. -/
theorem expNegENNReal_def (x : ENNReal) :
    expNegENNReal x =
      have _ := Classical.propDecidable (x = ⊤)
      if x = ⊤ then 0 else Real.exp (-x.toReal) := by rfl

/-- `expNegENNReal 0 = 1`. -/
@[simp, grind =] theorem expNegENNReal_zero : expNegENNReal 0 = 1 := by
  simp [expNegENNReal]

/-- `expNegENNReal ⊤ = 0`. -/
@[simp, grind =] theorem expNegENNReal_top : expNegENNReal ⊤ = 0 := by
  simp [expNegENNReal]

/-- `expNegENNReal` converts addition in `ENNReal` into multiplication in `ℝ`. -/
theorem expNegENNReal_add (x y : ENNReal) :
    expNegENNReal (x + y) = expNegENNReal x * expNegENNReal y := by
  by_cases hx : x = ⊤
  · simp [hx]
  · by_cases hy : y = ⊤
    · simp [hy]
    · have hxy : x + y ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨hx, hy⟩
      simp only [expNegENNReal, hx, hy, hxy, ↓reduceIte]
      rw [ENNReal.toReal_add hx hy, neg_add, Real.exp_add]

/-- `expNegENNReal` converts a finite sum in `ENNReal` into a finite product in `ℝ`. -/
theorem expNegENNReal_sum {ι : Type*} (s : Finset ι) (f : ι → ENNReal) :
    expNegENNReal (∑ i ∈ s, f i) = ∏ i ∈ s, expNegENNReal (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, expNegENNReal_add, Finset.prod_insert ha, ih]

/-- Partition function `Z_{\mathbb{G}}(q)|_{\beta = +\infty, J < 0}` of the `q`-state
antiferromagnetic Potts model on `G` at zero temperature. -/
noncomputable def pottsZeroTempPartition {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ) :
    ℝ :=
  ∑ σ ∈ vertexColorings V q,
    expNegENNReal (∑ e ∈ offDiagPairs V, zeroTempCoupling G e * edgeKroneckerENNReal σ e)

/-- Definitional unfolding of `pottsZeroTempPartition`. -/
theorem pottsZeroTempPartition_def {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ) :
    pottsZeroTempPartition G q =
      ∑ σ ∈ vertexColorings V q,
        expNegENNReal (∑ e ∈ offDiagPairs V,
          zeroTempCoupling G e * edgeKroneckerENNReal σ e) := by rfl

/-- On a proper coloring `σ ∈ properColorings G q`, the zero-temperature Boltzmann weight is `1`. -/
theorem pottsZeroTempBoltzmann_of_mem_properColorings {V : Type*} [Fintype V] {q : ℕ}
    {G : SimpleGraph V} {σ : V → Fin q} (hσ : σ ∈ properColorings G q) :
    expNegENNReal (∑ e ∈ offDiagPairs V, zeroTempCoupling G e * edgeKroneckerENNReal σ e) = 1 := by
  have hsum : ∑ e ∈ offDiagPairs V, zeroTempCoupling G e * edgeKroneckerENNReal σ e = 0 := by
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases heG : e ∈ graphEdges G
    · induction e with | h x y =>
        rw [edgeKroneckerENNReal_mk_of_ne (mem_properColorings.mp hσ (mk_mem_graphEdges.mp heG)),
          mul_zero]
    · rw [zeroTempCoupling_of_notMem heG, zero_mul]
  rw [hsum, expNegENNReal_zero]

/-- On an improper coloring `σ ∉ properColorings G q`, the zero-temperature Boltzmann weight is
`0`. -/
theorem pottsZeroTempBoltzmann_of_notMem_properColorings {V : Type*} [Fintype V] {q : ℕ}
    {G : SimpleGraph V} {σ : V → Fin q} (hσ : σ ∉ properColorings G q) :
    expNegENNReal (∑ e ∈ offDiagPairs V, zeroTempCoupling G e * edgeKroneckerENNReal σ e) = 0 := by
  rw [mem_properColorings] at hσ
  push Not at hσ
  obtain ⟨x, y, hxy, heq⟩ := hσ
  have heG : s(x, y) ∈ graphEdges G := mk_mem_graphEdges.mpr hxy
  have heOff : s(x, y) ∈ offDiagPairs V := graphEdges_subset_offDiagPairs G heG
  have htop :
      ∑ e ∈ offDiagPairs V, zeroTempCoupling G e * edgeKroneckerENNReal σ e = ⊤ := by
    refine top_unique ?_
    calc
      (⊤ : ENNReal) = zeroTempCoupling G s(x, y) * edgeKroneckerENNReal σ s(x, y) := by
        rw [zeroTempCoupling_of_mem heG, edgeKroneckerENNReal_mk_of_eq heq, mul_one]
      _ ≤ ∑ e ∈ offDiagPairs V, zeroTempCoupling G e * edgeKroneckerENNReal σ e :=
        Finset.single_le_sum (f := fun e ↦ zeroTempCoupling G e * edgeKroneckerENNReal σ e)
          (fun _ _ ↦ zero_le) heOff
  rw [htop, expNegENNReal_top]

/-- Indicator characterization of the zero-temperature Boltzmann weight: `1` on proper colorings and
`0` otherwise. -/
theorem pottsZeroTempBoltzmann_eq_ite {V : Type*} [Fintype V] {q : ℕ} (G : SimpleGraph V)
    (σ : V → Fin q) :
    expNegENNReal (∑ e ∈ offDiagPairs V, zeroTempCoupling G e * edgeKroneckerENNReal σ e) =
      have _ := Classical.propDecidable (σ ∈ properColorings G q)
      if σ ∈ properColorings G q then 1 else 0 := by
  by_cases hσ : σ ∈ properColorings G q
  · simp [hσ, pottsZeroTempBoltzmann_of_mem_properColorings hσ]
  · simp [hσ, pottsZeroTempBoltzmann_of_notMem_properColorings hσ]

/-- The zero-temperature antiferromagnetic Potts partition function equals the number of proper
`q`-colorings of `G`. -/
theorem pottsZeroTempPartition_eq_card_properColorings {V : Type*} [Fintype V]
    (G : SimpleGraph V) (q : ℕ) :
    pottsZeroTempPartition G q = ((properColorings G q).card : ℝ) := by
  classical
  rw [pottsZeroTempPartition_def]
  have hcongr : ∀ σ ∈ vertexColorings V q,
      expNegENNReal (∑ e ∈ offDiagPairs V, zeroTempCoupling G e * edgeKroneckerENNReal σ e) =
        if σ ∈ properColorings G q then (1 : ℝ) else 0 := fun σ _ ↦ by
    by_cases hσ : σ ∈ properColorings G q
    · simp [hσ, pottsZeroTempBoltzmann_of_mem_properColorings hσ]
    · simp [hσ, pottsZeroTempBoltzmann_of_notMem_properColorings hσ]
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
  have hfilt : (vertexColorings V q).filter (· ∈ properColorings G q) = properColorings G q := by
    ext σ
    simp only [Finset.mem_filter, mem_vertexColorings, true_and]
  rw [hfilt, Finset.sum_const, nsmul_one]

/-- The zero-temperature antiferromagnetic Potts partition function coincides with the chromatic
polynomial of `G` evaluated at `q`. -/
theorem pottsZeroTempPartition_eq_chromaticPolynomial {V : Type*} [Fintype V]
    (G : SimpleGraph V) (q : ℕ) :
    pottsZeroTempPartition G q = ((G.chromaticPolynomial.eval (q : ℤ) : ℤ) : ℝ) := by
  rw [pottsZeroTempPartition_eq_card_properColorings,
    eval_chromaticPolynomial_eq_card_properColorings, Int.cast_natCast]

/-- As `β → +∞` (`Filter.atTop`) in the antiferromagnetic regime `J < 0`, each finite-temperature
Boltzmann weight converges to its zero-temperature extended-real counterpart. -/
theorem tendsto_pottsBoltzmann_atTop_of_neg {V : Type*} [Fintype V] {q : ℕ} (G : SimpleGraph V)
    {J : ℝ} (hJ : J < 0) (σ : V → Fin q) :
    Tendsto (fun β : ℝ ↦ Real.exp (-β * pottsEnergy G J σ)) atTop
      (nhds (expNegENNReal
        (∑ e ∈ offDiagPairs V, zeroTempCoupling G e * edgeKroneckerENNReal σ e))) := by
  by_cases hσ : σ ∈ properColorings G q
  · simp only [pottsEnergy_of_mem_properColorings J hσ, mul_zero, Real.exp_zero,
      pottsZeroTempBoltzmann_of_mem_properColorings hσ]
    exact tendsto_const_nhds
  · rw [pottsZeroTempBoltzmann_of_notMem_properColorings hσ]
    have hpos : 0 < pottsEnergy G J σ := pottsEnergy_pos_of_neg_of_notMem_properColorings hJ hσ
    have hbot : Tendsto (fun β : ℝ ↦ -β * pottsEnergy G J σ) atTop atBot := by
      have htop : Tendsto (fun β : ℝ ↦ β * pottsEnergy G J σ) atTop atTop :=
        tendsto_id.atTop_mul_const hpos
      exact (tendsto_neg_atTop_atBot.comp htop).congr fun β ↦ (neg_mul β _).symm
    exact Real.tendsto_exp_atBot.comp hbot

/-- As `β → +∞` (`Filter.atTop`) for `J < 0`, `pottsPartition G J q β` converges to
`pottsZeroTempPartition G q`. -/
theorem tendsto_pottsPartition_atTop_of_neg {V : Type*} [Fintype V] (G : SimpleGraph V) {J : ℝ}
    (hJ : J < 0) (q : ℕ) :
    Tendsto (pottsPartition G J q) atTop (nhds (pottsZeroTempPartition G q)) := by
  classical
  rw [pottsZeroTempPartition_def]
  change Tendsto (fun β : ℝ ↦ ∑ σ ∈ vertexColorings V q, Real.exp (-β * pottsEnergy G J σ))
    atTop _
  suffices ∀ s : Finset (V → Fin q),
      Tendsto (fun β : ℝ ↦ ∑ σ ∈ s, Real.exp (-β * pottsEnergy G J σ)) atTop
        (nhds (∑ σ ∈ s, expNegENNReal
          (∑ e ∈ offDiagPairs V, zeroTempCoupling G e * edgeKroneckerENNReal σ e))) from
    this (vertexColorings V q)
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert σ t hσ ih =>
    simp_rw [Finset.sum_insert hσ]
    exact (tendsto_pottsBoltzmann_atTop_of_neg G hJ σ).add ih

/-- Zero-temperature Gibbs probability of a spin configuration `σ : V → Fin q` in the
antiferromagnetic Potts model on `G`. -/
noncomputable def pottsZeroTempProb {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ)
    (σ : V → Fin q) : ℝ :=
  expNegENNReal (∑ e ∈ offDiagPairs V, zeroTempCoupling G e * edgeKroneckerENNReal σ e) /
    pottsZeroTempPartition G q

/-- Definitional unfolding of `pottsZeroTempProb`. -/
theorem pottsZeroTempProb_def {V : Type*} [Fintype V] (G : SimpleGraph V) (q : ℕ)
    (σ : V → Fin q) :
    pottsZeroTempProb G q σ =
      expNegENNReal (∑ e ∈ offDiagPairs V, zeroTempCoupling G e * edgeKroneckerENNReal σ e) /
        pottsZeroTempPartition G q := by rfl

/-- When `J < 0` and `G` admits at least one proper `q`-coloring, the finite-temperature Gibbs
probability `pottsProb G J q β σ` converges as `β → +∞` to `pottsZeroTempProb G q σ`. -/
theorem tendsto_pottsProb_atTop_of_neg {V : Type*} [Fintype V] {G : SimpleGraph V} {J : ℝ}
    (hJ : J < 0) {q : ℕ} (hcol : (properColorings G q).Nonempty) (σ : V → Fin q) :
    Tendsto (fun β : ℝ ↦ pottsProb G J q β σ) atTop (nhds (pottsZeroTempProb G q σ)) := by
  have hne : pottsZeroTempPartition G q ≠ 0 := by
    rw [pottsZeroTempPartition_eq_card_properColorings]
    exact Nat.cast_ne_zero.mpr hcol.card_pos.ne'
  exact (tendsto_pottsBoltzmann_atTop_of_neg G hJ σ).div
    (tendsto_pottsPartition_atTop_of_neg G hJ q) hne

/-- The zero-temperature Gibbs probability of `σ` is nonzero if and only if `σ` is a proper
`q`-coloring of `G`. -/
theorem pottsZeroTempProb_ne_zero_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {q : ℕ}
    {σ : V → Fin q} :
    pottsZeroTempProb G q σ ≠ 0 ↔ σ ∈ properColorings G q := by
  rw [pottsZeroTempProb_def]
  refine ⟨fun hne ↦ by_contra fun hnot ↦ ?_, fun hσ ↦ ?_⟩
  · rw [pottsZeroTempBoltzmann_of_notMem_properColorings hnot, zero_div] at hne
    exact hne rfl
  · rw [pottsZeroTempBoltzmann_of_mem_properColorings hσ,
      pottsZeroTempPartition_eq_card_properColorings]
    have hcard : 0 < (properColorings G q).card := Finset.card_pos.mpr ⟨σ, hσ⟩
    exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr hcard.ne')

/-- Every proper coloring `σ ∈ properColorings G q` has uniform zero-temperature Gibbs probability
`1 / pottsZeroTempPartition G q`. -/
theorem pottsZeroTempProb_eq_inv_of_mem_properColorings {V : Type*} [Fintype V] {G : SimpleGraph V}
    {q : ℕ} {σ : V → Fin q} (hσ : σ ∈ properColorings G q) :
    pottsZeroTempProb G q σ = 1 / pottsZeroTempPartition G q := by
  rw [pottsZeroTempProb_def, pottsZeroTempBoltzmann_of_mem_properColorings hσ]

/-! ### 3. Mayer cluster expansion and color summation identities -/

/-- Finite set of all pairwise disjoint families `S` of vertex subsets `R ⊆ V` with `2 ≤ R.card`. -/
noncomputable def disjointNontrivialConfigs (V : Type*) [Fintype V] :
    Finset (Finset (Finset V)) :=
  (Set.toFinite {S : Finset (Finset V) |
    (∀ R ∈ S, 2 ≤ R.card) ∧ (S : Set (Finset V)).PairwiseDisjoint id}).toFinset

/-- Definitional unfolding of `disjointNontrivialConfigs`. -/
theorem disjointNontrivialConfigs_def (V : Type*) [Fintype V] :
    disjointNontrivialConfigs V =
      (Set.toFinite {S : Finset (Finset V) |
        (∀ R ∈ S, 2 ≤ R.card) ∧ (S : Set (Finset V)).PairwiseDisjoint id}).toFinset := by rfl

/-- Membership characterization of `disjointNontrivialConfigs V`. -/
@[simp, grind =] theorem mem_disjointNontrivialConfigs {V : Type*} [Fintype V]
    {S : Finset (Finset V)} :
    S ∈ disjointNontrivialConfigs V ↔
      (∀ R ∈ S, 2 ≤ R.card) ∧ (S : Set (Finset V)).PairwiseDisjoint id :=
  (Set.toFinite _).mem_toFinset

/-- The empty family belongs to `disjointNontrivialConfigs V`. -/
theorem empty_mem_disjointNontrivialConfigs (V : Type*) [Fintype V] :
    ∅ ∈ disjointNontrivialConfigs V := by simp

/-- On the complete graph `⊤`, `polymers ⊤` consists of all `R : Finset V` with `2 ≤ R.card`. -/
theorem mem_polymers_top {V : Type*} [Fintype V] {R : Finset V} :
    R ∈ polymers (⊤ : SimpleGraph V) ↔ 2 ≤ R.card := by
  rw [mem_polymers, inducedGraph_top]
  refine ⟨fun h ↦ h.2, fun hcard ↦ ⟨?_, hcard⟩⟩
  have hne : R.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₀, hx₀⟩ := hne
  have _ : Nonempty R := ⟨⟨x₀, hx₀⟩⟩
  rw [(⊤ : SimpleGraph R).connected_iff_exists_forall_reachable]
  refine ⟨⟨x₀, hx₀⟩, fun y ↦ ?_⟩
  by_cases hxy : (⟨x₀, hx₀⟩ : R) = y
  · rw [hxy]
  · exact SimpleGraph.Adj.reachable hxy

/-- `polymerGasConfigs (⊤ : SimpleGraph V)` coincides with `disjointNontrivialConfigs V`. -/
theorem polymerGasConfigs_top (V : Type*) [Fintype V] :
    polymerGasConfigs (⊤ : SimpleGraph V) = disjointNontrivialConfigs V := by
  ext S
  simp only [mem_polymerGasConfigs, mem_disjointNontrivialConfigs, Finset.subset_iff,
    mem_polymers_top]

/-- Every hard-core polymer configuration on `G` belongs to `disjointNontrivialConfigs V`. -/
theorem polymerGasConfigs_subset_disjointNontrivialConfigs {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    polymerGasConfigs G ⊆ disjointNontrivialConfigs V := fun _ hS ↦
  mem_disjointNontrivialConfigs.mpr
    ⟨fun _ hR ↦ (mem_polymers.mp ((mem_polymerGasConfigs.mp hS).1 hR)).2,
      (mem_polymerGasConfigs.mp hS).2⟩

private lemma card_sum_le_card_of_mem_disjointNontrivialConfigs {V : Type*} [Fintype V]
    {S : Finset (Finset V)} (hS : S ∈ disjointNontrivialConfigs V) :
    ∑ R ∈ S, R.card ≤ Fintype.card V := by
  classical
  have hdisj := (mem_disjointNontrivialConfigs.mp hS).2
  have hbi : (S.biUnion id).card = ∑ R ∈ S, R.card := Finset.card_biUnion hdisj
  rw [← hbi]
  exact Finset.card_le_univ _

private lemma card_le_card_of_mem_disjointNontrivialConfigs {V : Type*} [Fintype V]
    {S : Finset (Finset V)} (hS : S ∈ disjointNontrivialConfigs V) :
    S.card ≤ Fintype.card V := by
  have h2 : ∀ R ∈ S, 1 ≤ R.card := fun R hR ↦ by
    have := (mem_disjointNontrivialConfigs.mp hS).1 R hR; omega
  calc
    S.card = ∑ _ ∈ S, 1 := Finset.card_eq_sum_ones S
    _ ≤ ∑ R ∈ S, R.card := Finset.sum_le_sum h2
    _ ≤ Fintype.card V := card_sum_le_card_of_mem_disjointNontrivialConfigs hS

private lemma filter_card_eq_empty_of_gt {V : Type*} [Fintype V]
    {C : Finset (Finset (Finset V))} (hC : C ⊆ disjointNontrivialConfigs V) {k : ℕ}
    (hk : Fintype.card V < k) :
    C.filter (fun S ↦ S.card = k) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro S hSC hcard
  have hle := card_le_card_of_mem_disjointNontrivialConfigs (hC hSC)
  omega

private noncomputable def boundedPosIndices (n : ℕ) : Finset {k : ℕ // 1 ≤ k} :=
  (Finset.Icc 1 n).attach.map
    ⟨fun x ↦ ⟨x.1, (Finset.mem_Icc.mp x.2).1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩

private lemma mem_boundedPosIndices {n : ℕ} {k : {k : ℕ // 1 ≤ k}} :
    k ∈ boundedPosIndices n ↔ k.1 ≤ n := by
  simp only [boundedPosIndices, Finset.mem_map, Finset.mem_attach, true_and,
    Subtype.exists, Finset.mem_Icc]
  exact ⟨fun ⟨a, ⟨_, han⟩, hk⟩ ↦ hk ▸ han, fun hkn ↦ ⟨k.1, ⟨k.2, hkn⟩, rfl⟩⟩

private lemma summable_filter_card_of_subset {V M : Type*} [Fintype V] [AddCommMonoid M]
    [TopologicalSpace M] {C : Finset (Finset (Finset V))}
    (hC : C ⊆ disjointNontrivialConfigs V) (f : Finset (Finset V) → M) :
    Summable (fun k : {k : ℕ // 1 ≤ k} ↦ ∑ S ∈ C.filter (fun S ↦ S.card = k.1), f S) := by
  refine summable_of_ne_finset_zero (s := boundedPosIndices (Fintype.card V)) fun k hk ↦ ?_
  rw [mem_boundedPosIndices, not_le] at hk
  rw [filter_card_eq_empty_of_gt hC hk, Finset.sum_empty]

private lemma sum_boundedPosIndices_eq_sum {V M : Type*} [Fintype V] [AddCommMonoid M]
    {C : Finset (Finset (Finset V))} (hC : C ⊆ disjointNontrivialConfigs V) (hempty : ∅ ∈ C)
    (f : Finset (Finset V) → M) (hone : M) (hf_empty : f ∅ = hone) :
    ∑ S ∈ C, f S =
      hone + ∑ k ∈ boundedPosIndices (Fintype.card V),
        ∑ S ∈ C.filter (fun S ↦ S.card = k.1), f S := by
  classical
  rw [← Finset.sum_biUnion]
  · have hbi :
        (boundedPosIndices (Fintype.card V)).biUnion
          (fun k ↦ C.filter (fun S ↦ S.card = k.1)) = C.erase ∅ := by
      ext S
      simp only [Finset.mem_biUnion, mem_boundedPosIndices, Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨k, _, hSC, hcard⟩ ↦ ⟨?_, hSC⟩, fun ⟨hne, hSC⟩ ↦ ?_⟩
      · intro hS0
        rw [hS0, Finset.card_empty] at hcard
        have hk2 := k.2
        omega
      · have hpos : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
        exact ⟨⟨S.card, hpos⟩, card_le_card_of_mem_disjointNontrivialConfigs (hC hSC), hSC, rfl⟩
    rw [hbi, ← hf_empty, add_comm, Finset.sum_erase_add _ _ hempty]
  · intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro S hS₁ hS₂
    exact hne (Subtype.ext ((Finset.mem_filter.mp hS₁).2.symm.trans (Finset.mem_filter.mp hS₂).2))

private lemma sum_eq_one_add_tsum_of_subset {V M : Type*} [Fintype V] [AddCommMonoid M]
    [TopologicalSpace M] {C : Finset (Finset (Finset V))}
    (hC : C ⊆ disjointNontrivialConfigs V) (hempty : ∅ ∈ C) (f : Finset (Finset V) → M)
    (hone : M) (hf_empty : f ∅ = hone) :
    ∑ S ∈ C, f S =
      hone + ∑' k : {k : ℕ // 1 ≤ k}, ∑ S ∈ C.filter (fun S ↦ S.card = k.1), f S := by
  have htsum :
      (∑' k : {k : ℕ // 1 ≤ k}, ∑ S ∈ C.filter (fun S ↦ S.card = k.1), f S) =
        ∑ k ∈ boundedPosIndices (Fintype.card V),
          ∑ S ∈ C.filter (fun S ↦ S.card = k.1), f S := by
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [mem_boundedPosIndices, not_le] at hk
    rw [filter_card_eq_empty_of_gt hC hk, Finset.sum_empty]
  rw [htsum]
  exact sum_boundedPosIndices_eq_sum hC hempty f hone hf_empty

private lemma sum_eq_one_add_finsum_of_subset {V M : Type*} [Fintype V] [AddCommMonoid M]
    {C : Finset (Finset (Finset V))} (hC : C ⊆ disjointNontrivialConfigs V) (hempty : ∅ ∈ C)
    (f : Finset (Finset V) → M) (hone : M) (hf_empty : f ∅ = hone) :
    ∑ S ∈ C, f S =
      hone + ∑ᶠ k : {k : ℕ // 1 ≤ k}, ∑ S ∈ C.filter (fun S ↦ S.card = k.1), f S := by
  have hfinsum :
      (∑ᶠ k : {k : ℕ // 1 ≤ k}, ∑ S ∈ C.filter (fun S ↦ S.card = k.1), f S) =
        ∑ k ∈ boundedPosIndices (Fintype.card V),
          ∑ S ∈ C.filter (fun S ↦ S.card = k.1), f S := by
    refine finsum_eq_sum_of_support_subset _ fun k hk ↦ ?_
    rw [Finset.mem_coe, mem_boundedPosIndices]
    by_contra hgt
    rw [not_le] at hgt
    rw [Function.mem_support] at hk
    exact hk (by rw [filter_card_eq_empty_of_gt hC hgt, Finset.sum_empty])
  rw [hfinsum]
  exact sum_boundedPosIndices_eq_sum hC hempty f hone hf_empty

/-- Mayer edge factor `e^{-J_{xy} \delta_{\sigma_x \sigma_y}} - 1` on an unordered pair `e : Sym2 R`
for a restricted spin configuration `σR : R → Fin q`. -/
noncomputable def mayerEdgeFactor {V : Type*} [Fintype V] (G : SimpleGraph V) {R : Finset V}
    {q : ℕ} (σR : R → Fin q) (e : Sym2 R) : ℝ :=
  expNegENNReal (zeroTempCoupling G (Sym2.map Subtype.val e) * edgeKroneckerENNReal σR e) - 1

/-- Definitional unfolding of `mayerEdgeFactor`. -/
theorem mayerEdgeFactor_def {V : Type*} [Fintype V] (G : SimpleGraph V) {R : Finset V} {q : ℕ}
    (σR : R → Fin q) (e : Sym2 R) :
    mayerEdgeFactor G σR e =
      expNegENNReal (zeroTempCoupling G (Sym2.map Subtype.val e) * edgeKroneckerENNReal σR e) -
        1 := by rfl

/-- Evaluating `mayerEdgeFactor` on `s(x, y)` factors out `kroneckerDelta (σR x) (σR y)`. -/
theorem mayerEdgeFactor_eq_edgeKronecker_mul {V : Type*} [Fintype V] (G : SimpleGraph V)
    {R : Finset V} {q : ℕ} (σR : R → Fin q) (e : Sym2 R) :
    mayerEdgeFactor G σR e =
      edgeKronecker σR e *
        (expNegENNReal (zeroTempCoupling G (Sym2.map Subtype.val e)) - 1) := by
  induction e with | h x y =>
    rw [mayerEdgeFactor_def, edgeKronecker_mk]
    by_cases hxy : σR x = σR y
    · rw [kroneckerDelta_of_eq hxy, edgeKroneckerENNReal_mk_of_eq hxy, mul_one, one_mul]
    · rw [kroneckerDelta_of_ne hxy, edgeKroneckerENNReal_mk_of_ne hxy, mul_zero,
        expNegENNReal_zero, sub_self, zero_mul]

/-- Mayer cluster weight `\rho(R, \bm{\sigma}_R)` summed over all connected simple graphs `g` with
vertex set `R`. -/
noncomputable def mayerActivity {V : Type*} [Fintype V] (G : SimpleGraph V) (R : Finset V) {q : ℕ}
    (σR : R → Fin q) : ℝ :=
  ∑ g ∈ connectedSpanningSubgraphs (⊤ : SimpleGraph V) R,
    ∏ e ∈ graphEdges g, mayerEdgeFactor G σR e

/-- Definitional unfolding of `mayerActivity`. -/
theorem mayerActivity_def {V : Type*} [Fintype V] (G : SimpleGraph V) (R : Finset V) {q : ℕ}
    (σR : R → Fin q) :
    mayerActivity G R σR =
      ∑ g ∈ connectedSpanningSubgraphs (⊤ : SimpleGraph V) R,
        ∏ e ∈ graphEdges g, mayerEdgeFactor G σR e := by rfl

private lemma prod_add_one_eq_sum_powerset {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    ∏ i ∈ s, (w i + 1) = ∑ t ∈ s.powerset, ∏ i ∈ t, w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, add_mul, one_mul, add_comm, Finset.powerset_insert,
      Finset.sum_union]
    · congr 1
      rw [Finset.sum_image
        (fun x hx y hy hxy ↦ Finset.insert_erase_invOn.2.injOn
          (fun h ↦ ha (Finset.mem_powerset.mp hx h))
          (fun h ↦ ha (Finset.mem_powerset.mp hy h)) hxy), Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      exact (Finset.prod_insert (fun h ↦ ha (Finset.mem_powerset.mp ht h))).symm
    · rw [Finset.disjoint_left]
      intro t ht₁ ht₂
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp ht₂
      exact ha (Finset.mem_powerset.mp ht₁ (Finset.mem_insert_self a _))

private def inducedIsoComp {V : Type*} {H : SimpleGraph V} {R : Finset V}
    {c : H.ConnectedComponent} (hRc : (R : Set V) = c.supp) :
    inducedGraph H R ≃g c.toSimpleGraph where
  toFun x := ⟨x.1, by change x.1 ∈ c.supp; rw [← hRc]; exact x.2⟩
  invFun y := ⟨y.1, by rw [← Finset.mem_coe, hRc]; exact y.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

private lemma inducedGraph_mem_connectedTop_of_mem_nontrivial {V : Type*} [Fintype V]
    {E : Finset (Sym2 V)} {R : Finset V} (hR : R ∈ nontrivialComponentSets E) :
    inducedGraph (spanningGraphOfEdges E) R ∈ connectedSpanningSubgraphs (⊤ : SimpleGraph V) R := by
  obtain ⟨_, c, hRc⟩ := mem_nontrivialComponentSets.mp hR
  exact mem_connectedSpanningSubgraphs_top.mpr
    ((inducedIsoComp hRc).connected_iff.mpr c.connected_toSimpleGraph)

private lemma pairwiseDisjoint_attach_spanned {V : Type*} [Fintype V]
    (S : disjointNontrivialConfigs V)
    (g : ∀ R : S.1, connectedSpanningSubgraphs (⊤ : SimpleGraph V) R.1) :
    (S.1.attach : Set {R // R ∈ S.1}).PairwiseDisjoint (fun R ↦ spannedEdges (g R).1) := by
  intro R₁ _ R₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro e he₁ he₂
  obtain ⟨e', -, rfl⟩ := mem_spannedEdges.mp he₁
  induction e' with | h x y =>
    exact Finset.disjoint_left.mp
      ((mem_disjointNontrivialConfigs.mp S.2).2 R₁.2 R₂.2 (Subtype.coe_ne_coe.mpr hne)) x.2
      (mem_of_mem_spannedEdges he₂ (Sym2.mem_mk_left x.1 y.1))

private noncomputable def edgesOfConnectedComponents {V : Type*} [Fintype V]
    (S : disjointNontrivialConfigs V)
    (g : ∀ R : S.1, connectedSpanningSubgraphs (⊤ : SimpleGraph V) R.1) : Finset (Sym2 V) :=
  S.1.attach.disjiUnion (fun R ↦ spannedEdges (g R).1) (pairwiseDisjoint_attach_spanned S g)

private lemma edgesOfConnectedComponents_subset {V : Type*} [Fintype V]
    (S : disjointNontrivialConfigs V)
    (g : ∀ R : S.1, connectedSpanningSubgraphs (⊤ : SimpleGraph V) R.1) :
    edgesOfConnectedComponents S g ⊆ offDiagPairs V := by
  rw [← graphEdges_top]
  intro e he
  rw [edgesOfConnectedComponents, Finset.mem_disjiUnion] at he
  obtain ⟨R, _, heR⟩ := he
  exact spannedEdges_subset_graphEdges (mem_connectedSpanningSubgraphs.mp (g R).2).1 heR

private lemma spanning_edgesOfConnectedComponents_adj {V : Type*} [Fintype V]
    (S : disjointNontrivialConfigs V)
    (g : ∀ R : S.1, connectedSpanningSubgraphs (⊤ : SimpleGraph V) R.1) {u v : V} :
    (spanningGraphOfEdges (edgesOfConnectedComponents S g)).Adj u v ↔
      ∃ (R : S.1) (hu : u ∈ R.1) (hv : v ∈ R.1), (g R).1.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  rw [spanningGraphOfEdges_adj, edgesOfConnectedComponents, Finset.mem_disjiUnion]
  refine ⟨fun ⟨⟨R, _, hm⟩, _⟩ ↦ ?_, fun ⟨R, hu, hv, hadj⟩ ↦
    ⟨⟨R, Finset.mem_attach _ R, mk_mem_spannedEdges.mpr ⟨hu, hv, hadj⟩⟩,
      fun heq ↦ hadj.ne (Subtype.ext heq)⟩⟩
  obtain ⟨hu, hv, hadj⟩ := mk_mem_spannedEdges.mp hm
  exact ⟨R, hu, hv, hadj⟩

private lemma induced_edgesOfConnectedComponents_eq {V : Type*} [Fintype V]
    (S : disjointNontrivialConfigs V)
    (g : ∀ R : S.1, connectedSpanningSubgraphs (⊤ : SimpleGraph V) R.1) (R₀ : S.1) :
    inducedGraph (spanningGraphOfEdges (edgesOfConnectedComponents S g)) R₀.1 = (g R₀).1 := by
  ext x y
  rw [inducedGraph_adj, spanning_edgesOfConnectedComponents_adj]
  refine ⟨fun ⟨R, hxR, _, hadj⟩ ↦ ?_, fun hadj ↦ ⟨R₀, x.2, y.2, hadj⟩⟩
  have hRR₀ : R = R₀ := by_contra fun hne ↦ Finset.disjoint_left.mp
    ((mem_disjointNontrivialConfigs.mp S.2).2 R.2 R₀.2 (Subtype.coe_ne_coe.mpr hne)) hxR x.2
  subst hRR₀
  exact hadj

private lemma reachable_edgesOfConnectedComponents_mem {V : Type*} [Fintype V]
    (S : disjointNontrivialConfigs V)
    (g : ∀ R : S.1, connectedSpanningSubgraphs (⊤ : SimpleGraph V) R.1) (R₀ : S.1) {u v : V}
    (hu : u ∈ R₀.1)
    (hr : (spanningGraphOfEdges (edgesOfConnectedComponents S g)).Reachable u v) :
    v ∈ R₀.1 := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact hu
  | @cons a b _ hadj _ ih =>
    obtain ⟨R, haR, hbR, _⟩ := (spanning_edgesOfConnectedComponents_adj S g).mp hadj
    have hRR₀ : R = R₀ := by_contra fun hne ↦ Finset.disjoint_left.mp
      ((mem_disjointNontrivialConfigs.mp S.2).2 R.2 R₀.2 (Subtype.coe_ne_coe.mpr hne)) haR hu
    subst hRR₀
    exact ih hbR

private lemma supp_comp_of_mem_config {V : Type*} [Fintype V]
    (S : disjointNontrivialConfigs V)
    (g : ∀ R : S.1, connectedSpanningSubgraphs (⊤ : SimpleGraph V) R.1) (R₀ : S.1) {u : V}
    (hu : u ∈ R₀.1) :
    ((spanningGraphOfEdges (edgesOfConnectedComponents S g)).connectedComponentMk u).supp =
      (R₀.1 : Set V) := by
  ext v
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
    Finset.mem_coe]
  refine ⟨fun hvu ↦ reachable_edgesOfConnectedComponents_mem S g R₀ hu hvu.symm, fun hv ↦ ?_⟩
  have hconn : (inducedGraph (spanningGraphOfEdges (edgesOfConnectedComponents S g))
      R₀.1).Connected := by
    rw [induced_edgesOfConnectedComponents_eq S g R₀]
    exact mem_connectedSpanningSubgraphs_top.mp (g R₀).2
  obtain ⟨p⟩ := hconn ⟨v, hv⟩ ⟨u, hu⟩
  exact ⟨p.map (SimpleGraph.Embedding.induce (R₀.1 : Set V)).toHom⟩

private lemma supp_comp_of_notMem_config {V : Type*} [Fintype V]
    (S : disjointNontrivialConfigs V)
    (g : ∀ R : S.1, connectedSpanningSubgraphs (⊤ : SimpleGraph V) R.1) {u : V}
    (hu : ∀ R : S.1, u ∉ R.1) :
    ((spanningGraphOfEdges (edgesOfConnectedComponents S g)).connectedComponentMk u).supp =
      {u} := by
  ext v
  simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
    Set.mem_singleton_iff]
  refine ⟨fun hvu ↦ ?_, fun h ↦ h ▸ SimpleGraph.Reachable.rfl⟩
  obtain ⟨p⟩ := hvu.symm
  cases p with
  | nil => rfl
  | @cons _ _ _ hadj _ =>
    obtain ⟨R, huR, _, _⟩ := (spanning_edgesOfConnectedComponents_adj S g).mp hadj
    exact False.elim (hu R huR)

private lemma nontrivialComponentSets_edgesOfConnectedComponents {V : Type*} [Fintype V]
    (S : disjointNontrivialConfigs V)
    (g : ∀ R : S.1, connectedSpanningSubgraphs (⊤ : SimpleGraph V) R.1) :
    nontrivialComponentSets (edgesOfConnectedComponents S g) = S.1 := by
  ext R
  rw [mem_nontrivialComponentSets]
  refine ⟨fun ⟨hcard, c, hRc⟩ ↦ ?_, fun hRS ↦ ?_⟩
  · refine SimpleGraph.ConnectedComponent.ind (fun u hc ↦ ?_) c hRc
    by_cases hex : ∃ R₀ : S.1, u ∈ R₀.1
    · obtain ⟨R₀, hu⟩ := hex
      exact (Finset.coe_inj.mp (hc.trans (supp_comp_of_mem_config S g R₀ hu))) ▸ R₀.2
    · push Not at hex
      have hR1 : R.card = 1 := by
        rw [← Set.ncard_coe_finset, hc, supp_comp_of_notMem_config S g hex, Set.ncard_singleton]
      omega
  · have hcard : 2 ≤ R.card := (mem_disjointNontrivialConfigs.mp S.2).1 R hRS
    obtain ⟨u, hu⟩ : R.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨hcard,
      (spanningGraphOfEdges (edgesOfConnectedComponents S g)).connectedComponentMk u,
      (supp_comp_of_mem_config S g ⟨R, hRS⟩ hu).symm⟩

private lemma pairwiseDisjoint_spanned {V : Type*} {S : Finset (Finset V)}
    (hdisj : (S : Set (Finset V)).PairwiseDisjoint id) (g : ∀ R : Finset V, SimpleGraph R) :
    (S : Set (Finset V)).PairwiseDisjoint (fun R ↦ spannedEdges (g R)) := by
  intro R₁ hR₁ R₂ hR₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro e he₁ he₂
  obtain ⟨e', -, rfl⟩ := mem_spannedEdges.mp he₁
  induction e' with | h x y =>
    exact Finset.disjoint_left.mp (hdisj hR₁ hR₂ hne) x.2
      (mem_of_mem_spannedEdges he₂ (Sym2.mem_mk_left x.1 y.1))

private lemma disjiUnion_spanned_of_subset_offDiagPairs {V : Type*} [Fintype V]
    {E : Finset (Sym2 V)} (hE : E ⊆ offDiagPairs V) :
    (nontrivialComponentSets E).disjiUnion
      (fun R ↦ spannedEdges (inducedGraph (spanningGraphOfEdges E) R))
      (pairwiseDisjoint_spanned (pairwiseDisjoint_nontrivialComponentSets E) _) = E := by
  ext e
  rw [Finset.mem_disjiUnion]
  induction e with | h u v =>
    refine ⟨fun ⟨_, _, heR⟩ ↦ ?_, fun heE ↦ ?_⟩
    · obtain ⟨_, _, hadj⟩ := mk_mem_spannedEdges.mp heR
      exact (spanningGraphOfEdges_adj.mp hadj).1
    · have huv_ne : u ≠ v := mk_mem_offDiagPairs.mp (hE heE)
      have huvE : (spanningGraphOfEdges E).Adj u v := spanningGraphOfEdges_adj.mpr ⟨heE, huv_ne⟩
      let c := (spanningGraphOfEdges E).connectedComponentMk u
      let R := (Set.toFinite c.supp).toFinset
      have huR : u ∈ R := (Set.toFinite c.supp).mem_toFinset.mpr rfl
      have hvR : v ∈ R := (Set.toFinite c.supp).mem_toFinset.mpr
        (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huvE.symm)
      exact ⟨R, mem_nontrivialComponentSets.mpr ⟨Finset.one_lt_card.mpr ⟨u, huR, v, hvR, huv_ne⟩,
        c, (Set.toFinite c.supp).coe_toFinset⟩, mk_mem_spannedEdges.mpr ⟨huR, hvR, huvE⟩⟩

private noncomputable def powersetOffDiagEquivSigmaConnected (V : Type*) [Fintype V] :
    (offDiagPairs V).powerset ≃
      (S : disjointNontrivialConfigs V) ×
        (∀ R : S.1, connectedSpanningSubgraphs (⊤ : SimpleGraph V) R.1) where
  toFun E :=
    ⟨⟨nontrivialComponentSets E.1, mem_disjointNontrivialConfigs.mpr
        ⟨fun _ hR ↦ (mem_nontrivialComponentSets.mp hR).1,
          pairwiseDisjoint_nontrivialComponentSets E.1⟩⟩,
      fun R ↦ ⟨inducedGraph (spanningGraphOfEdges E.1) R.1,
        inducedGraph_mem_connectedTop_of_mem_nontrivial R.2⟩⟩
  invFun p :=
    ⟨edgesOfConnectedComponents p.1 p.2,
      Finset.mem_powerset.mpr (edgesOfConnectedComponents_subset p.1 p.2)⟩
  left_inv E := by
    ext e
    change e ∈ edgesOfConnectedComponents _ _ ↔ e ∈ E.1
    rw [edgesOfConnectedComponents, Finset.mem_disjiUnion]
    conv_rhs => rw [← disjiUnion_spanned_of_subset_offDiagPairs (Finset.mem_powerset.mp E.2)]
    rw [Finset.mem_disjiUnion]
    exact ⟨fun ⟨R, _, he⟩ ↦ ⟨R.1, R.2, he⟩,
      fun ⟨R, hR, he⟩ ↦ ⟨⟨R, hR⟩, Finset.mem_attach _ _, he⟩⟩
  right_inv := fun ⟨S, g⟩ ↦ by
    have hS : nontrivialComponentSets (edgesOfConnectedComponents S g) = S.1 :=
      nontrivialComponentSets_edgesOfConnectedComponents S g
    have hsig :
        ∀ (S' : disjointNontrivialConfigs V) (hSS' : S' = S)
          (g' : ∀ R : S'.1, connectedSpanningSubgraphs (⊤ : SimpleGraph V) R.1),
          (∀ (R : Finset V) (hR' : R ∈ S'.1) (hR : R ∈ S.1),
            (g' ⟨R, hR'⟩).1 = (g ⟨R, hR⟩).1) →
          (⟨S', g'⟩ : (S : disjointNontrivialConfigs V) ×
            (∀ R : S.1, connectedSpanningSubgraphs (⊤ : SimpleGraph V) R.1)) = ⟨S, g⟩ := by
      rintro _ rfl g' hg'
      congr 1; funext ⟨R, hR⟩; exact Subtype.ext (hg' R hR hR)
    exact hsig _ (Subtype.ext hS) _ fun R _ hR ↦
      induced_edgesOfConnectedComponents_eq S g ⟨R, hR⟩

private lemma edgeKroneckerENNReal_restrict {V α : Type*} (σ : V → α) (R : Finset V)
    (e : Sym2 R) :
    edgeKroneckerENNReal (fun x : R ↦ σ x.1) e =
      edgeKroneckerENNReal σ (Sym2.map Subtype.val e) := by
  induction e with | h x y => rfl

/-- **Mayer cluster expansion identity**: the zero-temperature Boltzmann weight of `σ` expands as a
sum over pairwise disjoint families `S ∈ disjointNontrivialConfigs V` of products of Mayer
activities `mayerActivity G R`. -/
theorem expNegENNReal_sum_eq_sum_mayerActivity {V : Type*} [Fintype V] (G : SimpleGraph V)
    {q : ℕ} (σ : V → Fin q) :
    expNegENNReal (∑ e ∈ offDiagPairs V, zeroTempCoupling G e * edgeKroneckerENNReal σ e) =
      ∑ S ∈ disjointNontrivialConfigs V, ∏ R ∈ S, mayerActivity G R (fun x : R ↦ σ x.1) := by
  classical
  let w : Sym2 V → ℝ := fun e ↦
    expNegENNReal (zeroTempCoupling G e * edgeKroneckerENNReal σ e) - 1
  have hw : ∀ e : Sym2 V,
      expNegENNReal (zeroTempCoupling G e * edgeKroneckerENNReal σ e) = w e + 1 :=
    fun e ↦ (sub_add_cancel _ 1).symm
  rw [expNegENNReal_sum]
  simp_rw [hw]
  rw [prod_add_one_eq_sum_powerset, ← Finset.sum_coe_sort ((offDiagPairs V).powerset),
    Fintype.sum_equiv (powersetOffDiagEquivSigmaConnected V) _
      (fun p ↦ ∏ R : p.1.1, ∏ e ∈ graphEdges (p.2 R).1,
        mayerEdgeFactor G (fun x : R.1 ↦ σ x.1) e)]
  · rw [Fintype.sum_sigma]
    have hcongr : ∀ S : disjointNontrivialConfigs V,
        (∑ g : (∀ R : S.1, connectedSpanningSubgraphs (⊤ : SimpleGraph V) R.1),
          ∏ R : S.1, ∏ e ∈ graphEdges (g R).1, mayerEdgeFactor G (fun x : R.1 ↦ σ x.1) e) =
          ∏ R ∈ S.1, mayerActivity G R (fun x : R ↦ σ x.1) := fun S ↦ by
      rw [(Fintype.prod_sum (fun (R : S.1)
          (h : connectedSpanningSubgraphs (⊤ : SimpleGraph V) R.1) ↦
          ∏ e ∈ graphEdges h.1, mayerEdgeFactor G (fun x : R.1 ↦ σ x.1) e)).symm,
        ← Finset.prod_coe_sort S.1 (fun R ↦ mayerActivity G R (fun x : R ↦ σ x.1))]
      refine Finset.prod_congr rfl fun R _ ↦ ?_
      rw [mayerActivity_def]
      exact Finset.sum_coe_sort (connectedSpanningSubgraphs (⊤ : SimpleGraph V) R.1)
        (fun g ↦ ∏ e ∈ graphEdges g, mayerEdgeFactor G (fun x : R.1 ↦ σ x.1) e)
    simp_rw [hcongr]
    exact Finset.sum_coe_sort (disjointNontrivialConfigs V)
      (fun S ↦ ∏ R ∈ S, mayerActivity G R (fun x : R ↦ σ x.1))
  · intro E
    rcases hp : powersetOffDiagEquivSigmaConnected V E with ⟨S, g⟩
    have hE : E = (powersetOffDiagEquivSigmaConnected V).symm ⟨S, g⟩ := by
      rw [← hp, Equiv.symm_apply_apply]
    conv_lhs => rw [hE]
    change (∏ e ∈ edgesOfConnectedComponents S g, w e) =
      ∏ R : S.1, ∏ e ∈ graphEdges (g R).1, mayerEdgeFactor G (fun x : R.1 ↦ σ x.1) e
    rw [edgesOfConnectedComponents, Finset.prod_disjiUnion, Finset.univ_eq_attach]
    refine Finset.prod_congr rfl fun R _ ↦ ?_
    rw [spannedEdges_def, Finset.prod_map]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    change w (Sym2.map Subtype.val e) = mayerEdgeFactor G (fun x : R.1 ↦ σ x.1) e
    rw [mayerEdgeFactor_def, edgeKroneckerENNReal_restrict]

/-- Summability of the `k`-cluster Mayer series for any spin configuration `σ`. -/
theorem summable_mayerActivity_cluster {V : Type*} [Fintype V] (G : SimpleGraph V) {q : ℕ}
    (σ : V → Fin q) :
    Summable (fun k : {k : ℕ // 1 ≤ k} ↦
      ∑ S ∈ (disjointNontrivialConfigs V).filter (fun S ↦ S.card = k.1),
        ∏ R ∈ S, mayerActivity G R (fun x : R ↦ σ x.1)) :=
  summable_filter_card_of_subset Finset.Subset.rfl _

/-- Series (`1 + ∑' k ≥ 1`) formulation of the Mayer cluster expansion identity. -/
theorem expNegENNReal_sum_eq_one_add_tsum_mayerActivity {V : Type*} [Fintype V]
    (G : SimpleGraph V) {q : ℕ} (σ : V → Fin q) :
    expNegENNReal (∑ e ∈ offDiagPairs V, zeroTempCoupling G e * edgeKroneckerENNReal σ e) =
      1 + ∑' k : {k : ℕ // 1 ≤ k},
        ∑ S ∈ (disjointNontrivialConfigs V).filter (fun S ↦ S.card = k.1),
          ∏ R ∈ S, mayerActivity G R (fun x : R ↦ σ x.1) := by
  rw [expNegENNReal_sum_eq_sum_mayerActivity]
  exact sum_eq_one_add_tsum_of_subset Finset.Subset.rfl (empty_mem_disjointNontrivialConfigs V) _
    1 Finset.prod_empty

private noncomputable def coloringSplitEquiv {V : Type*} [DecidableEq V]
    {S : Finset (Finset V)} (hdisj : (S : Set (Finset V)).PairwiseDisjoint id) (q : ℕ) :
    (V → Fin q) ≃ (∀ R : S, R.1 → Fin q) × ({v : V // v ∉ S.biUnion id} → Fin q) where
  toFun σ := (fun R x ↦ σ x.1, fun v ↦ σ v.1)
  invFun fg v :=
    if hv : ∃ R : S, v ∈ R.1 then
      fg.1 hv.choose ⟨v, hv.choose_spec⟩
    else
      fg.2 ⟨v, by
        rw [Finset.mem_biUnion]
        rintro ⟨R, hRS, hvR⟩
        exact hv ⟨⟨R, hRS⟩, hvR⟩⟩
  left_inv σ := by
    funext v
    dsimp only
    split_ifs with hv <;> rfl
  right_inv := fun ⟨f, g⟩ ↦ by
    refine Prod.ext (funext fun R₀ ↦ funext fun x ↦ ?_) (funext fun v ↦ ?_)
    · dsimp only
      split_ifs with hv
      · have hRR₀ : hv.choose = R₀ := by_contra fun hne ↦ Finset.disjoint_left.mp
          (hdisj hv.choose.2 R₀.2 (Subtype.coe_ne_coe.mpr hne)) hv.choose_spec x.2
        have hval : ∀ (R₁ : S) (hx₁ : x.1 ∈ R₁.1), R₁ = R₀ → f R₁ ⟨x.1, hx₁⟩ = f R₀ x := by
          rintro _ _ rfl; rfl
        exact hval hv.choose hv.choose_spec hRR₀
      · exact False.elim (hv ⟨R₀, x.2⟩)
    · dsimp only
      split_ifs with hv
      · exact False.elim (v.2 (Finset.mem_biUnion.mpr ⟨hv.choose.1, hv.choose.2, hv.choose_spec⟩))
      · rfl

private lemma sum_vertexColorings_prod_mayerActivity {V : Type*} [Fintype V] (G : SimpleGraph V)
    {S : Finset (Finset V)} (hS : S ∈ disjointNontrivialConfigs V) (q : ℕ) :
    ∑ σ ∈ vertexColorings V q, ∏ R ∈ S, mayerActivity G R (fun x : R ↦ σ x.1) =
      (q : ℝ) ^ (Fintype.card V - ∑ R ∈ S, R.card) *
        ∏ R ∈ S, ∑ σR ∈ vertexColorings R q, mayerActivity G R σR := by
  classical
  have hdisj := (mem_disjointNontrivialConfigs.mp hS).2
  have huniv : vertexColorings V q = Finset.univ := by ext σ; simp
  rw [huniv, Fintype.sum_equiv (coloringSplitEquiv hdisj q) _
    (fun fg ↦ ∏ R : S, mayerActivity G R.1 (fg.1 R))]
  · rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← Finset.mul_sum]
    have hcard_compl :
        Fintype.card ({v : V // v ∉ S.biUnion id} → Fin q) =
          q ^ (Fintype.card V - ∑ R ∈ S, R.card) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      congr 1
      have hsub : {v : V // v ∉ S.biUnion id} ≃ (Finset.univ \ S.biUnion id : Finset V) :=
        { toFun := fun v ↦ ⟨v.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, v.2⟩⟩
          invFun := fun v ↦ ⟨v.1, (Finset.mem_sdiff.mp v.2).2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
      rw [Fintype.card_congr hsub, Fintype.card_coe, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Finset.card_biUnion hdisj]
      rfl
    rw [hcard_compl, Nat.cast_pow, ← Fintype.prod_sum, ← Finset.prod_coe_sort S]
    congr 1
    refine Finset.prod_congr rfl fun R _ ↦ ?_
    have hunivR : vertexColorings R q = Finset.univ := by ext σR; simp
    rw [hunivR]
  · intro σ
    rw [← Finset.prod_coe_sort S]
    rfl

/-- **Factored Mayer expansion of the chromatic polynomial**: for `0 < q`, `P_{\mathbb{G}}(q)`
equals `q^{|V|}` times the sum over `S ∈ disjointNontrivialConfigs V` of normalized color-summed
Mayer activities. -/
theorem chromaticPolynomial_eq_sum_mayerActivity {V : Type*} [Fintype V] (G : SimpleGraph V)
    {q : ℕ} (hq : 0 < q) :
    ((G.chromaticPolynomial.eval (q : ℤ) : ℤ) : ℝ) =
      (q : ℝ) ^ Fintype.card V *
        ∑ S ∈ disjointNontrivialConfigs V,
          ∏ R ∈ S, ((1 / (q : ℝ) ^ R.card) *
            ∑ σR ∈ vertexColorings R q, mayerActivity G R σR) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [← pottsZeroTempPartition_eq_chromaticPolynomial, pottsZeroTempPartition_def]
  simp_rw [expNegENNReal_sum_eq_sum_mayerActivity]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [sum_vertexColorings_prod_mayerActivity G hS q, Finset.prod_mul_distrib]
  have hle : ∑ R ∈ S, R.card ≤ Fintype.card V :=
    card_sum_le_card_of_mem_disjointNontrivialConfigs hS
  have hpow_prod : ∏ R ∈ S, (1 / (q : ℝ) ^ R.card) = 1 / (q : ℝ) ^ (∑ R ∈ S, R.card) := by
    simp only [one_div, Finset.prod_inv_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hpow_prod, ← mul_assoc]
  congr 1
  have hsplit : Fintype.card V = (Fintype.card V - ∑ R ∈ S, R.card) + ∑ R ∈ S, R.card :=
    (Nat.sub_add_cancel hle).symm
  conv_rhs => rw [hsplit, pow_add]
  have hpow_ne : (q : ℝ) ^ (∑ R ∈ S, R.card) ≠ 0 := pow_ne_zero _ hq0
  rw [mul_assoc, mul_one_div_cancel hpow_ne, mul_one]

/-- Summability of the normalized `k`-cluster Mayer series for `P_{\mathbb{G}}(q)`. -/
theorem summable_chromaticPolynomial_mayer_cluster {V : Type*} [Fintype V] (G : SimpleGraph V)
    (q : ℕ) :
    Summable (fun k : {k : ℕ // 1 ≤ k} ↦
      ∑ S ∈ (disjointNontrivialConfigs V).filter (fun S ↦ S.card = k.1),
        ∏ R ∈ S, ((1 / (q : ℝ) ^ R.card) *
          ∑ σR ∈ vertexColorings R q, mayerActivity G R σR)) :=
  summable_filter_card_of_subset Finset.Subset.rfl _

/-- Series (`1 + ∑' k ≥ 1`) form of the factored Mayer expansion of `P_{\mathbb{G}}(q)`. -/
theorem chromaticPolynomial_eq_one_add_tsum_mayerActivity {V : Type*} [Fintype V]
    (G : SimpleGraph V) {q : ℕ} (hq : 0 < q) :
    ((G.chromaticPolynomial.eval (q : ℤ) : ℤ) : ℝ) =
      (q : ℝ) ^ Fintype.card V *
        (1 + ∑' k : {k : ℕ // 1 ≤ k},
          ∑ S ∈ (disjointNontrivialConfigs V).filter (fun S ↦ S.card = k.1),
            ∏ R ∈ S, ((1 / (q : ℝ) ^ R.card) *
              ∑ σR ∈ vertexColorings R q, mayerActivity G R σR)) := by
  rw [chromaticPolynomial_eq_sum_mayerActivity G hq]
  congr 1
  exact sum_eq_one_add_tsum_of_subset Finset.Subset.rfl (empty_mem_disjointNontrivialConfigs V) _
    1 Finset.prod_empty

private lemma exists_adj_ne_of_walk {W α : Type*} {g : SimpleGraph W} {σ : W → α} :
    ∀ {u v : W}, g.Walk u v → σ u ≠ σ v → ∃ x y : W, g.Adj x y ∧ σ x ≠ σ y
  | _, _, .nil, hne => False.elim (hne rfl)
  | u, v, .cons (v := w) hadj p, hne => by
      by_cases huw : σ u = σ w
      · exact exists_adj_ne_of_walk p (huw ▸ hne)
      · exact ⟨u, w, hadj, huw⟩

/-- For any `R : Finset V` with `2 ≤ R.card` and any connected graph `g : SimpleGraph R`, summing
`∏ e ∈ graphEdges g, edgeKronecker σR e` over all `q`-colorings of `R` yields `q`. -/
theorem sum_prod_edgeKronecker_eq_q {V : Type*} {R : Finset V} (hR : 2 ≤ R.card)
    {g : SimpleGraph R} (hg : g.Connected) (q : ℕ) :
    ∑ σR ∈ vertexColorings R q, ∏ e ∈ graphEdges g, edgeKronecker σR e = (q : ℝ) := by
  classical
  obtain ⟨u₀, hu₀⟩ : R.Nonempty := Finset.card_pos.mp (by omega)
  let x₀ : R := ⟨u₀, hu₀⟩
  let constEmb : Fin q ↪ (R → Fin q) :=
    ⟨fun c _ ↦ c, fun _ _ h ↦ congrFun h x₀⟩
  have hprod : ∀ σR : R → Fin q,
      (∏ e ∈ graphEdges g, edgeKronecker σR e) =
        if σR ∈ Finset.univ.map constEmb then 1 else 0 := fun σR ↦ by
    split_ifs with hconst
    · obtain ⟨c, -, rfl⟩ := Finset.mem_map.mp hconst
      refine Finset.prod_eq_one fun e _ ↦ ?_
      induction e with | h x y => exact kroneckerDelta_self c
    · have hnotconst : ∃ y : R, σR x₀ ≠ σR y := by
        by_contra hall
        push Not at hall
        refine hconst (Finset.mem_map.mpr ⟨σR x₀, Finset.mem_univ _, funext fun y ↦ ?_⟩)
        exact hall y
      obtain ⟨y, hne⟩ := hnotconst
      obtain ⟨p⟩ := hg x₀ y
      obtain ⟨x, z, hxz, hne_xz⟩ := exists_adj_ne_of_walk p hne
      refine Finset.prod_eq_zero (mk_mem_graphEdges.mpr hxz) ?_
      rw [edgeKronecker_mk, kroneckerDelta_of_ne hne_xz]
  have hsub : Finset.univ.map constEmb ⊆ vertexColorings R q := fun σR _ ↦ mem_vertexColorings σR
  rw [Finset.sum_congr rfl fun σR _ ↦ hprod σR, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub, Finset.sum_const, nsmul_one,
    Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Summing `∏ e ∈ graphEdges g, (expNegENNReal (zeroTempCoupling G (Sym2.map Subtype.val e)) - 1)`
over all connected graphs `g` on `R` yields `∑ g ∈ connectedSpanningSubgraphs G R, (-1)^{|E_g|}`. -/
theorem sum_connectedGraphs_zeroTempCoupling_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (R : Finset V) :
    ∑ g ∈ connectedSpanningSubgraphs (⊤ : SimpleGraph V) R,
      ∏ e ∈ graphEdges g, (expNegENNReal (zeroTempCoupling G (Sym2.map Subtype.val e)) - 1) =
      ∑ g ∈ connectedSpanningSubgraphs G R, (-1 : ℝ) ^ (spannedEdges g).card := by
  have hsub : connectedSpanningSubgraphs G R ⊆ connectedSpanningSubgraphs (⊤ : SimpleGraph V) R :=
    fun g hg ↦ mem_connectedSpanningSubgraphs_top.mpr (mem_connectedSpanningSubgraphs.mp hg).2
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun g hg ↦ ?_
    have hgle : g ≤ inducedGraph G R := (mem_connectedSpanningSubgraphs.mp hg).1
    have hfac : ∀ e ∈ graphEdges g,
        expNegENNReal (zeroTempCoupling G (Sym2.map Subtype.val e)) - 1 = -1 := fun e he ↦ by
      induction e with | h x y =>
        have hadjG : G.Adj x.1 y.1 := inducedGraph_adj.mp (hgle (mk_mem_graphEdges.mp he))
        rw [Sym2.map_mk, zeroTempCoupling_of_mem (mk_mem_graphEdges.mpr hadjG), expNegENNReal_top,
          zero_sub]
    rw [Finset.prod_congr rfl hfac, Finset.prod_const, card_spannedEdges]
  · intro g hg_top hg_not
    have hnot_le : ¬ g ≤ inducedGraph G R := fun hle ↦
      hg_not (mem_connectedSpanningSubgraphs.mpr
        ⟨hle, mem_connectedSpanningSubgraphs_top.mp hg_top⟩)
    have hex : ∃ x y : R, g.Adj x y ∧ ¬ G.Adj x.1 y.1 := by
      by_contra hall
      push Not at hall
      exact hnot_le fun x y hxy ↦ inducedGraph_adj.mpr (hall x y hxy)
    obtain ⟨x, y, hxy_g, hxy_notG⟩ := hex
    refine Finset.prod_eq_zero (mk_mem_graphEdges.mpr hxy_g) ?_
    have hnot_mem : s(x.1, y.1) ∉ graphEdges G := fun hm ↦ hxy_notG (mk_mem_graphEdges.mp hm)
    rw [Sym2.map_mk, zeroTempCoupling_of_notMem hnot_mem, expNegENNReal_zero, sub_self]

/-- When `inducedGraph G R` is disconnected, `connectedSpanningSubgraphs G R` is empty. -/
theorem connectedSpanningSubgraphs_eq_empty_of_not_connected {V : Type*} {G : SimpleGraph V}
    {R : Finset V} (hnc : ¬ (inducedGraph G R).Connected) :
    connectedSpanningSubgraphs G R = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro g hg
  obtain ⟨hle, hconn⟩ := mem_connectedSpanningSubgraphs.mp hg
  exact hnc (hconn.mono hle)

/-- **Color-summed Mayer activity identity**: for `R : Finset V` with `2 ≤ R.card`, summing
`mayerActivity G R σR` over `σR ∈ vertexColorings R q` yields
`q * ∑ g ∈ connectedSpanningSubgraphs G R, (-1)^{|E_g|}` when `inducedGraph G R` is connected, and
`0` otherwise. -/
theorem sum_mayerActivity_eq {V : Type*} [Fintype V] (G : SimpleGraph V) {R : Finset V}
    (hR : 2 ≤ R.card) (q : ℕ) :
    ∑ σR ∈ vertexColorings R q, mayerActivity G R σR =
      have _ := Classical.propDecidable (inducedGraph G R).Connected
      if (inducedGraph G R).Connected then
        (q : ℝ) * ∑ g ∈ connectedSpanningSubgraphs G R, (-1 : ℝ) ^ (spannedEdges g).card
      else 0 := by
  simp_rw [mayerActivity_def]
  rw [Finset.sum_comm]
  have hcongr : ∀ g ∈ connectedSpanningSubgraphs (⊤ : SimpleGraph V) R,
      (∑ σR ∈ vertexColorings R q, ∏ e ∈ graphEdges g, mayerEdgeFactor G σR e) =
        (q : ℝ) *
          ∏ e ∈ graphEdges g,
            (expNegENNReal (zeroTempCoupling G (Sym2.map Subtype.val e)) - 1) := fun g hg ↦ by
    simp_rw [mayerEdgeFactor_eq_edgeKronecker_mul, Finset.prod_mul_distrib]
    rw [← Finset.sum_mul, sum_prod_edgeKronecker_eq_q hR
      (mem_connectedSpanningSubgraphs_top.mp hg) q]
  rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, sum_connectedGraphs_zeroTempCoupling_eq]
  by_cases hconn : (inducedGraph G R).Connected
  · simp [hconn]
  · simp [hconn, connectedSpanningSubgraphs_eq_empty_of_not_connected hconn]

/-- Color-summed Mayer activity when `inducedGraph G R` is connected. -/
theorem sum_mayerActivity_of_connected {V : Type*} [Fintype V] (G : SimpleGraph V) {R : Finset V}
    (hR : 2 ≤ R.card) (hconn : (inducedGraph G R).Connected) (q : ℕ) :
    ∑ σR ∈ vertexColorings R q, mayerActivity G R σR =
      (q : ℝ) * ∑ g ∈ connectedSpanningSubgraphs G R, (-1 : ℝ) ^ (spannedEdges g).card := by
  rw [sum_mayerActivity_eq G hR q]
  simp [hconn]

/-- Color-summed Mayer activity vanishes when `inducedGraph G R` is disconnected. -/
theorem sum_mayerActivity_of_not_connected {V : Type*} [Fintype V] (G : SimpleGraph V)
    {R : Finset V} (hR : 2 ≤ R.card) (hnc : ¬ (inducedGraph G R).Connected) (q : ℕ) :
    ∑ σR ∈ vertexColorings R q, mayerActivity G R σR = 0 := by
  rw [sum_mayerActivity_eq G hR q]
  simp [hnc]

/-! ### 4. Hard-core polymer gas partition function and main representation -/

/-- Polymer activity
`z(R, q) = \frac{1}{q^{|R|-1}} \sum_{g \in \mathcal{C}_{\mathbb{G}|_R}} (-1)^{|E_g|}` of a vertex
subset `R : Finset V` at parameter `q : K`. -/
noncomputable def polymerActivity {V K : Type*} [Field K] (G : SimpleGraph V) (R : Finset V)
    (q : K) : K :=
  (1 / q ^ (R.card - 1)) * ∑ g ∈ connectedSpanningSubgraphs G R, (-1 : K) ^ (spannedEdges g).card

/-- Definitional unfolding of `polymerActivity`. -/
theorem polymerActivity_def {V K : Type*} [Field K] (G : SimpleGraph V) (R : Finset V) (q : K) :
    polymerActivity G R q =
      (1 / q ^ (R.card - 1)) *
        ∑ g ∈ connectedSpanningSubgraphs G R, (-1 : K) ^ (spannedEdges g).card := by rfl

/-- Grand canonical partition function `\Xi_{\mathbb{G}}(q)` of the hard-core polymer gas on `G`
over a field `K`. -/
noncomputable def polymerPartition {V K : Type*} [Fintype V] [Field K] (G : SimpleGraph V)
    (q : K) : K :=
  1 + ∑ᶠ k : {k : ℕ // 1 ≤ k},
    ∑ S ∈ (polymerGasConfigs G).filter (fun S ↦ S.card = k.1),
      ∏ R ∈ S, polymerActivity G R q

/-- Definitional unfolding of `polymerPartition`. -/
theorem polymerPartition_def {V K : Type*} [Fintype V] [Field K] (G : SimpleGraph V) (q : K) :
    polymerPartition G q =
      1 + ∑ᶠ k : {k : ℕ // 1 ≤ k},
        ∑ S ∈ (polymerGasConfigs G).filter (fun S ↦ S.card = k.1),
          ∏ R ∈ S, polymerActivity G R q := by rfl

/-- Summability of the `k`-polymer cluster term in `polymerPartition` over any field equipped with
a topology. -/
theorem summable_polymerPartition_term {V K : Type*} [Fintype V] [Field K] [TopologicalSpace K]
    (G : SimpleGraph V) (q : K) :
    Summable (fun k : {k : ℕ // 1 ≤ k} ↦
      ∑ S ∈ (polymerGasConfigs G).filter (fun S ↦ S.card = k.1),
        ∏ R ∈ S, polymerActivity G R q) :=
  summable_filter_card_of_subset (polymerGasConfigs_subset_disjointNontrivialConfigs G) _

/-- `polymerPartition G q` equals the finite sum over all hard-core polymer configurations
`S ∈ polymerGasConfigs G` (with `∅` contributing `1`). -/
@[simp, grind =] theorem polymerPartition_eq_sum_polymerGasConfigs {V K : Type*} [Fintype V]
    [Field K] (G : SimpleGraph V) (q : K) :
    polymerPartition G q = ∑ S ∈ polymerGasConfigs G, ∏ R ∈ S, polymerActivity G R q := by
  rw [polymerPartition_def]
  exact (sum_eq_one_add_finsum_of_subset (polymerGasConfigs_subset_disjointNontrivialConfigs G)
    (empty_mem_polymerGasConfigs G) _ 1 Finset.prod_empty).symm

/-- Topological series (`1 + ∑' k ≥ 1`) representation of `polymerPartition G q`. -/
theorem polymerPartition_eq_one_add_tsum {V K : Type*} [Fintype V] [Field K] [TopologicalSpace K]
    (G : SimpleGraph V) (q : K) :
    polymerPartition G q =
      1 + ∑' k : {k : ℕ // 1 ≤ k},
        ∑ S ∈ (polymerGasConfigs G).filter (fun S ↦ S.card = k.1),
          ∏ R ∈ S, polymerActivity G R q := by
  rw [polymerPartition_eq_sum_polymerGasConfigs]
  exact sum_eq_one_add_tsum_of_subset (polymerGasConfigs_subset_disjointNontrivialConfigs G)
    (empty_mem_polymerGasConfigs G) _ 1 Finset.prod_empty

/-- **Polymer gas representation of the chromatic polynomial**: for every `q : ℕ` with `0 < q`,
`P_{\mathbb{G}}(q) = q^{|V|} \Xi_{\mathbb{G}}(q)`. -/
theorem chromaticPolynomial_eval_nat_eq_polymerPartition {V : Type*} [Fintype V]
    (G : SimpleGraph V) {q : ℕ} (hq : 0 < q) :
    ((G.chromaticPolynomial.eval (q : ℤ) : ℤ) : ℝ) =
      (q : ℝ) ^ Fintype.card V * polymerPartition G (q : ℝ) := by
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  rw [chromaticPolynomial_eq_sum_mayerActivity G hq, polymerPartition_eq_sum_polymerGasConfigs]
  congr 1
  rw [← Finset.sum_subset (polymerGasConfigs_subset_disjointNontrivialConfigs G)]
  · refine Finset.sum_congr rfl fun S hS ↦ ?_
    refine Finset.prod_congr rfl fun R hRS ↦ ?_
    have hpoly : R ∈ polymers G := (mem_polymerGasConfigs.mp hS).1 hRS
    obtain ⟨hconn, hR⟩ := mem_polymers.mp hpoly
    rw [sum_mayerActivity_of_connected G hR hconn q, polymerActivity_def]
    have hcard : R.card = (R.card - 1) + 1 := by omega
    conv_lhs => rw [hcard, pow_succ]
    rw [one_div_mul_eq_div, mul_comm ((q : ℝ) ^ (R.card - 1)) (q : ℝ),
      mul_div_mul_left _ _ hq0, ← one_div_mul_eq_div]
  · intro S hS_disj hS_not
    have hex_not : ∃ R ∈ S, R ∉ polymers G := by
      by_contra hall
      push Not at hall
      exact hS_not (mem_polymerGasConfigs.mpr
        ⟨hall, (mem_disjointNontrivialConfigs.mp hS_disj).2⟩)
    obtain ⟨R₀, hR₀S, hR₀_not⟩ := hex_not
    have hR₀_card : 2 ≤ R₀.card := (mem_disjointNontrivialConfigs.mp hS_disj).1 R₀ hR₀S
    have hR₀_nc : ¬ (inducedGraph G R₀).Connected := fun hc ↦
      hR₀_not (mem_polymers.mpr ⟨hc, hR₀_card⟩)
    refine Finset.prod_eq_zero hR₀S ?_
    rw [sum_mayerActivity_of_not_connected G hR₀_card hR₀_nc q, mul_zero]

/-- **Polymer gas representation of the zero-temperature antiferromagnetic Potts partition
function**: for every `q : ℕ` with `0 < q`,
`Z_{\mathbb{G}}(q)|_{\beta = +\infty, J < 0} = q^{|V|} \Xi_{\mathbb{G}}(q)`. -/
theorem pottsZeroTempPartition_eq_polymerPartition {V : Type*} [Fintype V]
    (G : SimpleGraph V) {q : ℕ} (hq : 0 < q) :
    pottsZeroTempPartition G q = (q : ℝ) ^ Fintype.card V * polymerPartition G (q : ℝ) := by
  rw [pottsZeroTempPartition_eq_chromaticPolynomial,
    chromaticPolynomial_eval_nat_eq_polymerPartition G hq]

end Papers.arxiv_2407_04035
