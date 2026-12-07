module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, V. Lalitha, "An
   Analysis of RPA Decoding of Reed-Muller Codes Over the BSC", arXiv:2412.08129 (v2),
   https://arxiv.org/abs/2412.08129v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2412_08129.FirstOrderFHT
public import Papers.arxiv_2412_08129.SubspaceConcentration

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Aggregation Analysis and Error Bounds for Second-Order Reed–Muller RPA Decoding

Binary Reed–Muller dimension and minimum-distance parameters, one-dimensional projection good
events and disagreement observables, Hoeffding concentration, conditional and unconditional
flip convergence, single-iteration Recursive Projection-Aggregation (RPA) bounds, deterministic
half-distance recovery, and two-iteration error bounds for second-order Reed–Muller codes over
the binary symmetric channel (V. Arvind Rameshwar and V. Lalitha, *An Analysis of RPA Decoding
of Reed-Muller Codes Over the BSC*, `arXiv:2412.08129v2`), proved under standard Lean axioms.

## Main declarations

* `finrank_rmCode`, `hammingMinDist_rmCode`: dimension and minimum distance of binary RM codes.
* `goodEvent1`, `zero_mem_goodEvent1`, `measureReal_goodEvent1_pos`, `phiBar1`, `phiBarInfty1`,
  `nonzeroVecEquivOneSubspaces`, `aggCount_zero_one_eq_ite`, `phiBar1_eq_erase_sum`: good event
  and one-dimensional disagreement observables.
* `lem_flip`, `measureReal_aggStep_zero_ne_zero_le`, `if_half_lt_phiBarInfty1_eq`, `prop_flip`,
  `prop_flip_eq_self`: Hoeffding concentration and conditional flip convergence.
* `thm_agg_sharp`, `thm_agg`, `cor_agg_sharp`, `cor_agg`, `cor_agg_rpaDecode`,
  `cor_agg_errorProb`: full-word flip convergence and single-iteration RPA bounds.
* `hammingNorm_subspaceProj_le`, `rpaStep_eq_zero_of_hammingNorm_lt`,
  `rpaDecode_eq_zero_of_hammingNorm_rpaStep_lt`, `lem_agg2`, `lem_agg2_errorProb`,
  `cor_agg_nonvacuous_witness`: half-minimum-distance recovery, two-iteration bounds, and witness.

## Source correspondence

* `Preliminaries.tex`: line 28 (`finrank_rmCode`,
  `hammingMinDist_rmCode`).
* `second-order.tex`: lines 124–139 (`goodEvent1`, `phiBar1`,
  `phiBarInfty1`, `aggCount_zero_one_eq_ite`), 140–146 (`\label{prop:flip}`, `prop_flip`,
  `prop_flip_eq_self`), 148–179 (`\label{lem:flip}`,
  `phiBar1_eq_erase_sum`, `lem_flip`), 248–270 (`\label{thm:agg}`, `thm_agg_sharp`, `thm_agg`),
  279–285
  (`\label{cor:agg}`, `cor_agg_sharp`, `cor_agg`, `cor_agg_rpaDecode`, `cor_agg_errorProb`), and
  289–304 (`\label{lem:agg2}`, `rpaStep_eq_zero_of_hammingNorm_lt`, `lem_agg2`,
  `lem_agg2_errorProb`).

## Formalization Notes

None in the results formalized in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators unitInterval

namespace Papers.arxiv_2412_08129

private lemma zmodTwo_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl]

/-! ### 1. Dimension and minimum Hamming distance of binary Reed–Muller codes -/

/-- Dimension of $\mathrm{RM}(m, r)$ over $\mathbb{F}_2$: $\sum_{i=0}^r \binom{m}{i}$. -/
theorem finrank_rmCode (m r : ℕ) :
    Module.finrank (ZMod 2) (rmCode m r) = ∑ i ∈ Finset.range (r + 1), m.choose i := by
  rw [rmCode_def, TauCeti.finrank_reedMullerCode, ZMod.card]
  let E := (TauCeti.reducedExponents 2 m).filter fun i ↦ (∑ j, i j : ℤ) ≤ (r : ℤ)
  let P := (Finset.univ : Finset (Fin m)).powerset.filter fun S ↦ S.card ≤ r
  have hEP : E.card = P.card := Finset.card_bij (fun i _ ↦ Finset.univ.filter fun j ↦ i j = 1)
    (fun i hi ↦ by
      rw [Finset.mem_filter, TauCeti.mem_reducedExponents_iff] at hi
      have hsum : (Finset.univ.filter fun j ↦ i j = 1).card = ∑ j : Fin m, i j := by
        rw [Finset.card_filter]
        exact Finset.sum_congr rfl fun j _ ↦ by have := hi.1 j; interval_cases i j <;> simp
      have hle : ∑ j : Fin m, i j ≤ r := by exact_mod_cast hi.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hsum ▸ hle⟩)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by
      rw [Finset.mem_filter, TauCeti.mem_reducedExponents_iff] at hi₁ hi₂
      ext j; have hmem := Finset.ext_iff.mp h j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      have := hi₁.1 j; have := hi₂.1 j; interval_cases i₁ j <;> interval_cases i₂ j <;> simp_all)
    (fun S hS ↦ ⟨fun j ↦ if j ∈ S then 1 else 0, by
      rw [Finset.mem_filter] at hS; rw [Finset.mem_filter, TauCeti.mem_reducedExponents_iff]
      refine ⟨fun j ↦ by split_ifs <;> omega, ?_⟩
      have hsum : (∑ j : Fin m, if j ∈ S then (1 : ℕ) else 0) = S.card := by
        rw [← Finset.card_filter]; simp
      exact_mod_cast hsum.trans_le hS.2, by ext j; simp⟩)
  have hP : P = (Finset.range (r + 1)).biUnion
      fun k ↦ (Finset.univ : Finset (Fin m)).powersetCard k := by
    ext S; simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Nat.lt_succ_iff]
    exact ⟨fun h ↦ ⟨S.card, h, rfl⟩, fun ⟨_, hk, hcard⟩ ↦ hcard ▸ hk⟩
  change E.card = _; rw [hEP, hP, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun k _ ↦ by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · exact fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun S h₁ h₂ ↦ hne
      ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)

/-- For $r \le m$, the minimum Hamming distance of $\mathrm{RM}(m, r)$ equals $2^{m - r}$. -/
theorem hammingMinDist_rmCode {m r : ℕ} (hrm : r ≤ m) :
    Set.hammingMinDist (rmCode m r : Set ((Fin m → ZMod 2) → ZMod 2)) = 2 ^ (m - r) := by
  rw [rmCode_def]; exact TauCeti.hammingMinDist_reedMullerCode_zmod_two hrm

/-! ### 2. Good event and one-dimensional disagreement observables -/

/-- The event where maximum-likelihood decoding recovers the zero codeword on every
one-dimensional coset projection of `y`. -/
def goodEvent1 (m : ℕ) : Set ((Fin m → ZMod 2) → ZMod 2) :=
  {y | ∀ B : kSubspaces m 1, mlDecode (m - 1) (subspaceProj B y) = 0}

/-- Definitional expansion of `goodEvent1`. -/
theorem goodEvent1_def (m : ℕ) :
    goodEvent1 m = {y | ∀ B : kSubspaces m 1, mlDecode (m - 1) (subspaceProj B y) = 0} := by rfl

/-- Membership characterization for `goodEvent1`. -/
@[simp] theorem mem_goodEvent1_iff {m : ℕ} {y : (Fin m → ZMod 2) → ZMod 2} :
    y ∈ goodEvent1 m ↔ ∀ B : kSubspaces m 1, mlDecode (m - 1) (subspaceProj B y) = 0 := by rfl

/-- The all-zeros word belongs to `goodEvent1 m`. -/
theorem zero_mem_goodEvent1 (m : ℕ) : (0 : (Fin m → ZMod 2) → ZMod 2) ∈ goodEvent1 m := by
  simp

/-- When $p < 1$, `goodEvent1 m` has strictly positive real probability under `bscMeasure m p`. -/
theorem measureReal_goodEvent1_pos {m : ℕ} {p : unitInterval} (hp : (p : ℝ) < 1) :
    0 < (bscMeasure m p).real (goodEvent1 m) := by
  have hsub : ({0} : Set ((Fin m → ZMod 2) → ZMod 2)) ⊆ goodEvent1 m := fun y hy ↦ by
    rw [Set.mem_singleton_iff.mp hy]; exact zero_mem_goodEvent1 m
  refine lt_of_lt_of_le ?_ (measureReal_mono hsub)
  have h0 : (bernoulliMeasure (1 : ZMod 2) 0 p) {0} = ENNReal.ofReal (1 - (p : ℝ)) := by
    have hsp : (unitInterval.toNNReal (σ p) : ENNReal) = ENNReal.ofReal (1 - (p : ℝ)) := by
      rw [← unitInterval.coe_symm_eq]; exact ENNReal.ofReal_coe_nnreal.symm
    rw [bernoulliMeasure_def]; simp [Measure.dirac_apply' _ (measurableSet_singleton _), hsp]
  have hsing : (bscMeasure m p) {0} = ENNReal.ofReal ((1 - (p : ℝ)) ^ (2 ^ m)) := by
    rw [bscMeasure_def, Measure.pi_singleton]
    simp only [Pi.zero_apply, h0, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
    exact (ENNReal.ofReal_pow (by linarith [p.2.2]) _).symm
  rw [Measure.real_def, hsing, ENNReal.toReal_ofReal (pow_nonneg (by linarith) _)]
  exact pow_pos (by linarith) _

/-- When $p < 1$, `goodEvent1 m` has nonzero measure under `bscMeasure m p`. -/
theorem measure_goodEvent1_ne_zero {m : ℕ} {p : unitInterval} (hp : (p : ℝ) < 1) :
    bscMeasure m p (goodEvent1 m) ≠ 0 := fun h0 ↦ by
  have hpos := measureReal_goodEvent1_pos (m := m) hp
  rw [Measure.real_def, h0, ENNReal.toReal_zero] at hpos; exact lt_irrefl 0 hpos

/-- Normalized disagreement count $\overline{\phi}(\mathbf{x}) = \phi(\mathbf{x}) / (2^m - 1)$
across one-dimensional subspaces against zero projection estimates. -/
def phiBar1 {m : ℕ} (y : (Fin m → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2) : ℝ :=
  phiBarHigh (k := 1) y x

/-- Definitional expansion of `phiBar1` in terms of `phiBarHigh`. -/
theorem phiBar1_def {m : ℕ} (y : (Fin m → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2) :
    phiBar1 y x = phiBarHigh (k := 1) y x := by rfl

/-- Explicit quotient formula for `phiBar1` with denominator $2^m - 1$. -/
theorem phiBar1_eq_div {m : ℕ} (y : (Fin m → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2) :
    phiBar1 y x = (aggCount y (0 : kSubspaces m 1 → (Fin (m - 1) → ZMod 2) → ZMod 2) x : ℝ) /
      ((2 ^ m : ℝ) - 1) := by
  rw [phiBar1_def, phiBarHigh_def, nSubspaces_one, Nat.cast_sub Nat.one_le_two_pow,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-- Asymptotic one-dimensional disagreement fraction $\overline{\phi}_\infty(\mathbf{x})$. -/
def phiBarInfty1 {m : ℕ} (p : ℝ) (y : (Fin m → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2) : ℝ :=
  phiBarInftyHigh 1 p y x

/-- Definitional expansion of `phiBarInfty1` in terms of `phiBarInftyHigh`. -/
theorem phiBarInfty1_def {m : ℕ} (p : ℝ) (y : (Fin m → ZMod 2) → ZMod 2)
    (x : Fin m → ZMod 2) : phiBarInfty1 p y x = phiBarInftyHigh 1 p y x := by rfl

private lemma pHat_one (p : ℝ) : pHat p 1 = p := by rw [pHat_def]; norm_num

/-- Conditional value of `phiBarInfty1`: `p` when `y x = 0` and `1 - p` when `y x = 1`. -/
theorem phiBarInfty1_eq_ite {m : ℕ} (p : ℝ) (y : (Fin m → ZMod 2) → ZMod 2)
    (x : Fin m → ZMod 2) : phiBarInfty1 p y x = if y x = 0 then p else 1 - p := by
  rw [phiBarInfty1_def, phiBarInftyHigh_def, pHat_one]

/-- Convex-combination expression $p(1 - Y_{\mathbf{x}}) + (1 - p) Y_{\mathbf{x}}$ for
`phiBarInfty1`. -/
theorem phiBarInfty1_eq {m : ℕ} (p : ℝ) (y : (Fin m → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2) :
    phiBarInfty1 p y x = p * (1 - if y x = 1 then (1 : ℝ) else 0) +
      (1 - p) * (if y x = 1 then (1 : ℝ) else 0) := by
  rw [phiBarInfty1_def, phiBarInftyHigh_eq, pHat_one]

private lemma existsUnique_nonzero_mem_oneSubspace {m : ℕ} (B : kSubspaces m 1) :
    ∃! b : Fin m → ZMod 2, b ∈ B.1 ∧ b ≠ 0 := by
  have hcard : Nat.card B.1 = 2 := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, B.2, pow_one]
  have _ : Nontrivial B.1 := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨⟨b, hbB⟩, hb0⟩ := exists_ne (0 : B.1)
  have hb_ne : b ≠ 0 := fun h ↦ hb0 (Subtype.ext h)
  refine ⟨b, ⟨hbB, hb_ne⟩, fun w ⟨hwB, hw_ne⟩ ↦ ?_⟩
  have hspan : (ZMod 2 ∙ b) = B.1 := Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem b B.1).mpr hbB)
    (by rw [finrank_span_singleton hb_ne, B.2])
  rw [← hspan, Submodule.mem_span_singleton] at hwB; rcases hwB with ⟨c, rfl⟩
  rcases zmodTwo_cases c with rfl | rfl
  · exact False.elim (hw_ne (zero_smul (ZMod 2) b))
  · exact one_smul (ZMod 2) b

/-- Bijection between nonzero vectors in $\mathbb{F}_2^m$ and one-dimensional subspaces of
$\mathbb{F}_2^m$, sending `b` to `ZMod 2 ∙ b`. -/
def nonzeroVecEquivOneSubspaces (m : ℕ) : {b : Fin m → ZMod 2 // b ≠ 0} ≃ kSubspaces m 1 where
  toFun b := ⟨ZMod 2 ∙ b.1, finrank_span_singleton b.2⟩
  invFun B := ⟨(existsUnique_nonzero_mem_oneSubspace B).choose,
    (existsUnique_nonzero_mem_oneSubspace B).choose_spec.1.2⟩
  left_inv b := Subtype.ext ((existsUnique_nonzero_mem_oneSubspace
    ⟨ZMod 2 ∙ b.1, finrank_span_singleton b.2⟩).choose_spec.2 b.1
    ⟨Submodule.mem_span_singleton_self b.1, b.2⟩).symm
  right_inv B := Subtype.ext <| by
    have hspec := (existsUnique_nonzero_mem_oneSubspace B).choose_spec.1
    exact Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ B.1).mpr hspec.1)
      (by rw [finrank_span_singleton hspec.2, B.2])

private lemma puncturedParitySum_one_eq_sum_erase {m : ℕ} (y : (Fin m → ZMod 2) → ZMod 2)
    (x : Fin m → ZMod 2) :
    puncturedParitySum 1 y x =
      ∑ z ∈ Finset.univ.erase x, if y z = 1 then (1 : ℝ) else 0 := by
  classical
  cases nonempty_fintype (kSubspaces m 1)
  rw [puncturedParitySum_def, finsum_eq_sum_of_fintype,
    ← (nonzeroVecEquivOneSubspaces m).sum_comp]
  have hcoset (b : {b : Fin m → ZMod 2 // b ≠ 0}) :
      cosetPuncturedParity (nonzeroVecEquivOneSubspaces m b) y x = y (x + b.1) := by
    rw [cosetPuncturedParity_eq_sum, show (Finset.univ.filter fun v : Fin m → ZMod 2 ↦
        v ∈ (nonzeroVecEquivOneSubspaces m b).1 ∧ v ≠ 0) = {b.1} from by
      ext v; simp only [nonzeroVecEquivOneSubspaces, Equiv.coe_fn_mk, Finset.mem_filter,
        Finset.mem_univ, true_and, Submodule.mem_span_singleton, Finset.mem_singleton]
      refine ⟨fun ⟨⟨c, hc⟩, hv0⟩ ↦ ?_, fun hv ↦ ⟨⟨1, by rw [one_smul, hv]⟩, hv ▸ b.2⟩⟩
      subst hc; rcases zmodTwo_cases c with rfl | rfl
      · exact False.elim (hv0 (zero_smul (ZMod 2) b.1))
      · exact one_smul (ZMod 2) b.1, Finset.sum_singleton]
  simp_rw [hcoset]
  exact Finset.sum_bij (fun b _ ↦ x + b.1)
    (fun b _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ b.2 (add_left_cancel (h.trans (add_zero x).symm)),
      Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext (add_left_cancel h))
    (fun z hz ↦ ⟨⟨z - x, sub_ne_zero.mpr (Finset.mem_erase.mp hz).1⟩, Finset.mem_univ _,
      add_sub_cancel x z⟩)
    (fun _ _ ↦ rfl)

/-- Case decomposition of the one-dimensional disagreement count against zero projection estimates
into punctured-hypercube sums over $\mathbf{z} \ne \mathbf{x}$. -/
theorem aggCount_zero_one_eq_ite {m : ℕ} (y : (Fin m → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2) :
    (aggCount y (0 : kSubspaces m 1 → (Fin (m - 1) → ZMod 2) → ZMod 2) x : ℝ) =
      if y x = 0 then ∑ z ∈ Finset.univ.erase x, (if y z = 1 then (1 : ℝ) else 0)
      else ((2 ^ m : ℝ) - 1) - ∑ z ∈ Finset.univ.erase x, (if y z = 1 then (1 : ℝ) else 0) := by
  rw [aggCount_zero_eq_ite, puncturedParitySum_one_eq_sum_erase, nSubspaces_one,
    Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-- Convex-combination representation of `phiBar1 y x` in terms of the punctured-hypercube average
$\frac{1}{2^m - 1} \sum_{\mathbf{z} \ne \mathbf{x}} Y_{\mathbf{z}}$ for $1 \le m$. -/
theorem phiBar1_eq_erase_sum {m : ℕ} (hm : 1 ≤ m) (y : (Fin m → ZMod 2) → ZMod 2)
    (x : Fin m → ZMod 2) :
    phiBar1 y x =
      ((∑ z ∈ Finset.univ.erase x, if y z = 1 then (1 : ℝ) else 0) / ((2 ^ m : ℝ) - 1)) *
        (1 - if y x = 1 then (1 : ℝ) else 0) +
      (if y x = 1 then (1 : ℝ) else 0) *
        (1 - (∑ z ∈ Finset.univ.erase x, if y z = 1 then (1 : ℝ) else 0) /
          ((2 ^ m : ℝ) - 1)) := by
  have h2m : (2 : ℝ) ≤ (2 ^ m : ℝ) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
  rw [phiBar1_eq_div, aggCount_zero_one_eq_ite]
  rcases zmodTwo_cases (y x) with hx | hx
  · simp [hx]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [hx, h10, ↓reduceIte, sub_self, mul_zero, zero_add, one_mul]
    rw [sub_div, div_self (by linarith)]

/-! ### 3. Hoeffding concentration of `phiBar1` and zero-estimate aggregation tail -/

private lemma abs_phiBar1_sub_phiBarInfty1 {m : ℕ} (hm : 1 ≤ m) (p : ℝ)
    (y : (Fin m → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2) :
    |phiBar1 y x - phiBarInfty1 p y x| =
      |(∑ z ∈ Finset.univ.erase x, if y z = 1 then (1 : ℝ) else 0) / ((2 ^ m : ℝ) - 1) - p| := by
  rw [phiBar1_def, phiBarInfty1_def, abs_phiBarHigh_sub_phiBarInftyHigh hm,
    puncturedParitySum_one_eq_sum_erase, nSubspaces_one, Nat.cast_sub Nat.one_le_two_pow,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pHat_one]

/-- Hoeffding concentration of `phiBar1 y x` around `phiBarInfty1 p y x` for $1 \le m$ and
$\varepsilon > 0$. -/
theorem lem_flip {m : ℕ} (hm : 1 ≤ m) (p : unitInterval) (x : Fin m → ZMod 2) {ε : ℝ}
    (hε : 0 < ε) :
    (bscMeasure m p).real {y | |phiBar1 y x - phiBarInfty1 (p : ℝ) y x| ≤ ε} ≥
      1 - 2 * Real.exp (-2 * ((2 ^ m : ℝ) - 1) * ε ^ 2) := by
  have h2m : (2 : ℝ) ≤ (2 ^ m : ℝ) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
  have hden_pos : (0 : ℝ) < (2 ^ m : ℝ) - 1 := by linarith
  let g : ((Fin m → ZMod 2) → ZMod 2) → ℝ := fun y ↦
    (∑ z ∈ Finset.univ.erase x, if y z = 1 then (1 : ℝ) else 0) / ((2 ^ m : ℝ) - 1)
  let c : (Fin m → ZMod 2) → ℝ := fun z ↦ if z = x then 0 else 1 / ((2 ^ m : ℝ) - 1)
  have hbd : HasBoundedDifferences g c := by
    rw [hasBoundedDifferences_iff]; intro z₀ u v huv
    by_cases hzx : z₀ = x
    · subst hzx; have heq : g u = g v := congrArg (· / ((2 ^ m : ℝ) - 1))
        (Finset.sum_congr rfl fun z hz ↦ by rw [huv z (Finset.mem_erase.mp hz).1])
      simp [c, heq]
    · simp only [c, hzx, ↓reduceIte]; dsimp only [g]
      rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hden_pos,
        Finset.sum_eq_single z₀ (fun z _ hzz₀ ↦ by simp [huv z hzz₀])
          (fun hnot ↦ False.elim (hnot (Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ _⟩)))]
      exact div_le_div_of_nonneg_right (by split_ifs <;> norm_num) hden_pos.le
  have hint : ∫ y, g y ∂(bscMeasure m p) = (p : ℝ) := by
    rw [show g = fun y ↦ puncturedParitySum 1 y x / ((2 ^ m : ℝ) - 1) from funext fun y ↦ by
        dsimp only [g]; rw [puncturedParitySum_one_eq_sum_erase],
      integral_div, integral_puncturedParitySum, nSubspaces_one, Nat.cast_sub Nat.one_le_two_pow,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, pHat_one, mul_div_cancel_left₀ _ hden_pos.ne']
  have hsum_c : (∑ z : Fin m → ZMod 2, (c z) ^ 2) = 1 / ((2 ^ m : ℝ) - 1) := by
    simp_rw [show ∀ z : Fin m → ZMod 2,
        (c z) ^ 2 = if z ∈ Finset.univ.erase x then (1 / ((2 ^ m : ℝ) - 1)) ^ 2 else 0 from
        fun z ↦ by dsimp only [c]; by_cases hzx : z = x <;> simp [hzx],
      Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, ZMod.card, nsmul_eq_mul, Nat.cast_sub Nat.one_le_two_pow,
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    field_simp [hden_pos.ne']
  let E := {y : (Fin m → ZMod 2) → ZMod 2 | |phiBar1 y x - phiBarInfty1 (p : ℝ) y x| ≤ ε}
  have hsub : Eᶜ ⊆ {y | ε ≤ |g y - ∫ z, g z ∂(bscMeasure m p)|} := fun y hy ↦ by
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy ⊢
    rw [hint, ← abs_phiBar1_sub_phiBarInfty1 hm]; exact hy.le
  have hcompl : (bscMeasure m p).real Eᶜ ≤ 2 * Real.exp (-2 * ((2 ^ m : ℝ) - 1) * ε ^ 2) :=
    (measureReal_mono hsub).trans <| by
      rw [bscMeasure_def]
      refine (hbd.measureReal_abs_sub_integral_ge_le _ Measurable.of_discrete hε.le).trans_eq ?_
      congr 2; rw [hsum_c]; field_simp [hden_pos.ne']
  linarith [probReal_compl_eq_one_sub (μ := bscMeasure m p) (measurableSet_binaryWord m E)]

/-- When $p < 1 / 2$, the threshold indicator $\mathbf{1}\{\overline{\phi}_\infty > 1/2\}$ equals
$Y_{\mathbf{x}}$ at every coordinate $\mathbf{x}$. -/
theorem if_half_lt_phiBarInfty1_eq {m : ℕ} {p : ℝ} (hp : p < 1 / 2)
    (y : (Fin m → ZMod 2) → ZMod 2) (x : Fin m → ZMod 2) :
    (if (1 / 2 : ℝ) < phiBarInfty1 p y x then (1 : ZMod 2) else 0) = y x := by
  rw [phiBarInfty1_eq_ite]; rcases zmodTwo_cases (y x) with hx | hx
  · simp only [hx, ↓reduceIte]; split_ifs with h <;> [linarith; rfl]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [hx, h10, ↓reduceIte]; split_ifs with h <;> [rfl; linarith]

/-- Unconditional upper bound on the probability that one-dimensional aggregation with exact zero
projection estimates fails to recover the zero word on `bscMeasure m p`. -/
theorem measureReal_aggStep_zero_ne_zero_le {m : ℕ} (hm : 1 ≤ m) {p : unitInterval}
    (hp : (p : ℝ) < 1 / 2) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2 - (p : ℝ)) :
    (bscMeasure m p).real
        {y | aggStep y (0 : kSubspaces m 1 → (Fin (m - 1) → ZMod 2) → ZMod 2) ≠ 0} ≤
      2 * (2 ^ m : ℝ) * Real.exp (-2 * ((2 ^ m : ℝ) - 1) * ε ^ 2) := by
  let Z : kSubspaces m 1 → (Fin (m - 1) → ZMod 2) → ZMod 2 := 0
  let E (x : Fin m → ZMod 2) :=
    {y : (Fin m → ZMod 2) → ZMod 2 | |phiBar1 y x - phiBarInfty1 (p : ℝ) y x| ≤ ε}
  have hsub : {y | aggStep y Z ≠ 0} ⊆ ⋃ x : Fin m → ZMod 2, (E x)ᶜ := fun y hy ↦ by
    by_contra hgood; simp only [Set.mem_iUnion, Set.mem_compl_iff, not_exists, not_not] at hgood
    refine hy (funext fun x ↦ ?_)
    have hflip : aggFlip y Z x = if (1 / 2 : ℝ) < phiBarInfty1 (p : ℝ) y x then 1 else 0 := by
      rw [if_half_lt_phiBarInfty1_eq hp]
      exact aggFlip_eq_of_phiBarHigh_close hm rfl (hgood x) (by rwa [pHat_one])
    rw [aggStep_def, Pi.add_apply, hflip, if_half_lt_phiBarInfty1_eq hp,
      CharTwo.add_self_eq_zero, Pi.zero_apply]
  have hEc (x : Fin m → ZMod 2) :
      (bscMeasure m p).real (E x)ᶜ ≤ 2 * Real.exp (-2 * ((2 ^ m : ℝ) - 1) * ε ^ 2) := by
    linarith [lem_flip hm p x hε0,
      probReal_compl_eq_one_sub (μ := bscMeasure m p) (measurableSet_binaryWord m (E x))]
  exact ((measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)).trans
    ((Finset.sum_le_sum fun x _ ↦ hEc x).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; ring))

/-! ### 4. Conditional coordinatewise flip convergence given `goodEvent1` -/

private lemma measureReal_le_one_of_prob {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (S : Set Ω) : μ.real S ≤ 1 :=
  (measureReal_mono (Set.subset_univ S)).trans_eq probReal_univ

private lemma cond_measureReal_ge_of_inter_subset {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G A E : Set Ω} (hG : MeasurableSet G)
    (hG_pos : 0 < μ.real G) (hsub : G ∩ E ⊆ G ∩ A) :
    μ.real E - μ.real Gᶜ ≤ (ProbabilityTheory.cond μ G).real A := by
  classical
  have hcond : (ProbabilityTheory.cond μ G).real A = μ.real (G ∩ A) / μ.real G := by
    rw [Measure.real_def, ProbabilityTheory.cond_apply hG μ A, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← Measure.real_def, ← Measure.real_def, inv_mul_eq_div]
  have hdiv : μ.real (G ∩ A) ≤ μ.real (G ∩ A) / μ.real G :=
    (le_div_iff₀ hG_pos).mpr
      (mul_le_of_le_one_right measureReal_nonneg (measureReal_le_one_of_prob μ G))
  have hunion : E ⊆ (G ∩ E) ∪ Gᶜ := fun y hy ↦
    if hyG : y ∈ G then Or.inl ⟨hyG, hy⟩ else Or.inr hyG
  have hE : μ.real E ≤ μ.real (G ∩ E) + μ.real Gᶜ :=
    (measureReal_mono hunion).trans (measureReal_union_le _ _)
  have hGE : μ.real (G ∩ E) ≤ μ.real (G ∩ A) := measureReal_mono hsub
  linarith

private lemma two_mul_exp_hoeffding_le {m : ℕ} (hm : 1 ≤ m) (ε : ℝ) :
    2 * Real.exp (-2 * ((2 ^ m : ℝ) - 1) * ε ^ 2) ≤
      8 * (2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) := by
  have hN : (2 : ℝ) ≤ (2 ^ m : ℝ) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
  have hexp : Real.exp (-2 * ((2 ^ m : ℝ) - 1) * ε ^ 2) ≤
      Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) := by
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith : (2 ^ m : ℝ) / 8 ≤ 2 * ((2 ^ m : ℝ) - 1)) (sq_nonneg ε)
    linarith
  exact mul_le_mul (by nlinarith) hexp (Real.exp_pos _).le (by nlinarith)

/-- Conditional convergence of the one-dimensional majority-vote flip indicator at coordinate
$\mathbf{x}$ given `goodEvent1 m` for $p \in (0, 1 / 2)$ and $0 < \varepsilon < \eta(p)$. -/
theorem prop_flip {m : ℕ} (hm : 1 ≤ m) {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2))
    (x : Fin m → ZMod 2) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < eta (p : ℝ)) :
    (ProbabilityTheory.cond (bscMeasure m p) (goodEvent1 m)).real
        {y | aggFlip y (fun B ↦ mlDecode (m - 1) (subspaceProj B y)) x =
          if (1 / 2 : ℝ) < phiBarInfty1 (p : ℝ) y x then 1 else 0} ≥
      1 - 16 * (2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) := by
  let μ := bscMeasure m p; let G := goodEvent1 m
  let E := {y : (Fin m → ZMod 2) → ZMod 2 | |phiBar1 y x - phiBarInfty1 (p : ℝ) y x| ≤ ε}
  let A := {y : (Fin m → ZMod 2) → ZMod 2 |
    aggFlip y (fun B ↦ mlDecode (m - 1) (subspaceProj B y)) x =
      if (1 / 2 : ℝ) < phiBarInfty1 (p : ℝ) y x then 1 else 0}
  have hε_half : ε < 1 / 2 - pHat (p : ℝ) 1 := by
    rw [pHat_one]; exact hε1.trans_le (eta_le_half_sub hp.1.le hp.2.le)
  have hsub : G ∩ E ⊆ G ∩ A := fun y ⟨hyG, hyE⟩ ↦ ⟨hyG, by
    change aggFlip y _ x = _; rw [if_half_lt_phiBarInfty1_eq hp.2]
    exact aggFlip_eq_of_phiBarHigh_close hm (funext fun B ↦ (mem_goodEvent1_iff.mp hyG) B)
      hyE hε_half⟩
  have hcond := cond_measureReal_ge_of_inter_subset μ (measurableSet_binaryWord m G)
    (measureReal_goodEvent1_pos (by linarith [hp.2] : (p : ℝ) < 1)) hsub
  have hG : μ.real G ≥
      1 - 8 * (2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) :=
    prop_decode2 p hε0 hε1
  have hGc : μ.real Gᶜ ≤
      8 * (2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) := by
    linarith [probReal_compl_eq_one_sub (μ := μ) (measurableSet_binaryWord m G)]
  change (ProbabilityTheory.cond μ G).real A ≥ _
  linarith [lem_flip hm p x hε0, two_mul_exp_hoeffding_le hm ε]

/-- Conditional coordinatewise equality `aggFlip y projEst x = y x` given `goodEvent1 m` for
$p \in (0, 1 / 2)$ and $0 < \varepsilon < \eta(p)$. -/
theorem prop_flip_eq_self {m : ℕ} (hm : 1 ≤ m) {p : unitInterval}
    (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) (x : Fin m → ZMod 2) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < eta (p : ℝ)) :
    (ProbabilityTheory.cond (bscMeasure m p) (goodEvent1 m)).real
        {y | aggFlip y (fun B ↦ mlDecode (m - 1) (subspaceProj B y)) x = y x} ≥
      1 - 16 * (2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) := by
  simpa only [if_half_lt_phiBarInfty1_eq hp.2] using prop_flip hm hp x hε0 hε1

/-! ### 5. Full-word flip convergence and single-iteration RPA error bounds -/

private lemma measureReal_ge_of_cond_compl_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {G S : Set Ω} (hG : MeasurableSet G)
    (hS : MeasurableSet S) (hG_ne : μ G ≠ 0) {a b : ℝ}
    (hSc : (ProbabilityTheory.cond μ G).real Sᶜ ≤ a) (hG_lb : 1 - b ≤ μ.real G) :
    1 - (a + b) ≤ μ.real S := by
  let μG := ProbabilityTheory.cond μ G
  have _ : IsProbabilityMeasure μG := ProbabilityTheory.cond_isProbabilityMeasure hG_ne
  have hmul : μ.real (G ∩ S) = μG.real S * μ.real G := by
    rw [Measure.real_def, ← ProbabilityTheory.cond_mul_eq_inter hG S μ, ENNReal.toReal_mul,
      ← Measure.real_def, ← Measure.real_def]
  have hS_eq : μG.real S = 1 - μG.real Sᶜ := by
    linarith [probReal_compl_eq_one_sub (μ := μG) hS]
  rw [hS_eq, sub_mul, one_mul] at hmul
  have hGS_le : μ.real (G ∩ S) ≤ μ.real S := measureReal_mono Set.inter_subset_right
  have hprod_le : μG.real Sᶜ * μ.real G ≤ a :=
    (mul_le_mul_of_nonneg_left (measureReal_le_one_of_prob μ G) measureReal_nonneg).trans
      ((mul_one _).trans_le hSc)
  linarith

private lemma sum_cond_flip_ne_le {m : ℕ} (hm : 1 ≤ m) {p : unitInterval}
    (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < eta (p : ℝ)) :
    ∑ x : Fin m → ZMod 2,
        (ProbabilityTheory.cond (bscMeasure m p) (goodEvent1 m)).real
          {y | aggFlip y (fun B ↦ mlDecode (m - 1) (subspaceProj B y)) x = y x}ᶜ ≤
      16 * (2 ^ m : ℝ) ^ 2 * ((2 ^ m : ℝ) - 1) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) := by
  let μG := ProbabilityTheory.cond (bscMeasure m p) (goodEvent1 m)
  have _ : IsProbabilityMeasure μG := ProbabilityTheory.cond_isProbabilityMeasure
    (measure_goodEvent1_ne_zero (by linarith [hp.2] : (p : ℝ) < 1))
  let F (x : Fin m → ZMod 2) :=
    {y : (Fin m → ZMod 2) → ZMod 2 |
      aggFlip y (fun B ↦ mlDecode (m - 1) (subspaceProj B y)) x = y x}
  have hFc (x : Fin m → ZMod 2) :
      μG.real (F x)ᶜ ≤
        16 * (2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) := by
    linarith [prop_flip_eq_self hm hp x hε0 hε1,
      probReal_compl_eq_one_sub (μ := μG) (measurableSet_binaryWord m (F x))]
  exact (Finset.sum_le_sum fun x _ ↦ hFc x).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; ring)

/-- Sharp unconditional lower bound on the probability that the one-dimensional majority-vote flip
vector equals the received word $\mathbf{Y}$ across all $2^m$ coordinates. -/
theorem thm_agg_sharp {m : ℕ} (hm : 1 ≤ m) {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < eta (p : ℝ)) :
    (bscMeasure m p).real
        {y | aggFlip y (fun B ↦ mlDecode (m - 1) (subspaceProj B y)) = y} ≥
      1 - (16 * (2 ^ m : ℝ) ^ 2 + 8 * (2 ^ m : ℝ)) * ((2 ^ m : ℝ) - 1) *
        Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) := by
  let μ := bscMeasure m p; let G := goodEvent1 m; let μG := ProbabilityTheory.cond μ G
  have hG_ne : μ G ≠ 0 := measure_goodEvent1_ne_zero (by linarith [hp.2] : (p : ℝ) < 1)
  let F (x : Fin m → ZMod 2) :=
    {y : (Fin m → ZMod 2) → ZMod 2 |
      aggFlip y (fun B ↦ mlDecode (m - 1) (subspaceProj B y)) x = y x}
  let S := {y : (Fin m → ZMod 2) → ZMod 2 |
    aggFlip y (fun B ↦ mlDecode (m - 1) (subspaceProj B y)) = y}
  have hcompl_eq : Sᶜ = ⋃ x : Fin m → ZMod 2, (F x)ᶜ := by ext y; simp [S, F, funext_iff]
  have hSc : μG.real Sᶜ ≤
      16 * (2 ^ m : ℝ) ^ 2 * ((2 ^ m : ℝ) - 1) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) :=
    hcompl_eq ▸ (measureReal_iUnion_fintype_le _).trans (sum_cond_flip_ne_le hm hp hε0 hε1)
  have hmain := measureReal_ge_of_cond_compl_le μ (measurableSet_binaryWord m G)
    (measurableSet_binaryWord m S) hG_ne hSc (prop_decode2 p hε0 hε1)
  change μ.real S ≥ _; linarith

/-- Unconditional lower bound $1 - 32 \cdot 2^{3m} \exp(-2^m \varepsilon^2 / 8)$ on the
probability that the one-dimensional majority-vote flip vector equals $\mathbf{Y}$. -/
theorem thm_agg {m : ℕ} (hm : 1 ≤ m) {p : unitInterval} (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2))
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < eta (p : ℝ)) :
    (bscMeasure m p).real
        {y | aggFlip y (fun B ↦ mlDecode (m - 1) (subspaceProj B y)) = y} ≥
      1 - 32 * ((2 ^ m : ℝ) ^ 3) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) := by
  have hN : (2 : ℝ) ≤ (2 ^ m : ℝ) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
  have hpoly : (16 * (2 ^ m : ℝ) ^ 2 + 8 * (2 ^ m : ℝ)) * ((2 ^ m : ℝ) - 1) ≤
      32 * ((2 ^ m : ℝ) ^ 3) := by nlinarith
  linarith [thm_agg_sharp hm hp hε0 hε1,
    mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-(2 ^ m : ℝ) * ε ^ 2 / 8)).le]

/-- Reduction of a single outer RPA step on $\mathrm{RM}(m, 2)$ with $1$-dimensional subspaces to
`aggStep` with first-order ML projection estimates. -/
theorem rpaStep_two_one_eq (m M_iter : ℕ) (y : (Fin m → ZMod 2) → ZMod 2) :
    rpaStep m 2 1 M_iter y = aggStep y (fun B ↦ mlDecode (m - 1) (subspaceProj B y)) := by
  rw [rpaStep_def]; simp

private lemma rpaStep_two_one_eq_zero_iff (m M_iter : ℕ) (y : (Fin m → ZMod 2) → ZMod 2) :
    rpaStep m 2 1 M_iter y = 0 ↔
      aggFlip y (fun B ↦ mlDecode (m - 1) (subspaceProj B y)) = y := by
  rw [rpaStep_two_one_eq, aggStep_def]
  refine ⟨fun h ↦ funext fun x ↦ ?_, fun h ↦ by rw [h]; ext x; simp [CharTwo.add_self_eq_zero]⟩
  have hx := congrFun h x; simp only [Pi.add_apply, Pi.zero_apply] at hx
  rcases zmodTwo_cases (y x) with hy | hy <;>
    rcases zmodTwo_cases (aggFlip y (fun B ↦ mlDecode (m - 1) (subspaceProj B y)) x) with
      hf | hf <;> simp_all

/-- Sharp single-iteration recovery probability bound for `rpaStep m 2 1 M_iter` on
$\mathrm{RM}(m, 2)$ under $\mathrm{BSC}(p)$. -/
theorem cor_agg_sharp {m : ℕ} (hm : 1 ≤ m) (M_iter : ℕ) {p : unitInterval}
    (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < eta (p : ℝ)) :
    (bscMeasure m p).real {y | rpaStep m 2 1 M_iter y = 0} ≥
      1 - (16 * (2 ^ m : ℝ) ^ 2 + 8 * (2 ^ m : ℝ)) * ((2 ^ m : ℝ) - 1) *
        Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) := by
  simpa only [rpaStep_two_one_eq_zero_iff] using thm_agg_sharp hm hp hε0 hε1

/-- Single-iteration recovery probability bound $1 - 32 \cdot 2^{3m} \exp(-2^m \varepsilon^2 / 8)$
for `rpaStep m 2 1 M_iter` on $\mathrm{RM}(m, 2)$ under $\mathrm{BSC}(p)$. -/
theorem cor_agg {m : ℕ} (hm : 1 ≤ m) (M_iter : ℕ) {p : unitInterval}
    (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < eta (p : ℝ)) :
    (bscMeasure m p).real {y | rpaStep m 2 1 M_iter y = 0} ≥
      1 - 32 * ((2 ^ m : ℝ) ^ 3) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) := by
  simpa only [rpaStep_two_one_eq_zero_iff] using thm_agg hm hp hε0 hε1

/-- Full-decoder recovery probability lower bound for `rpaDecode m 2 1 M_iter` whenever
$1 \le M_{\mathrm{iter}}$. -/
theorem cor_agg_rpaDecode {m M_iter : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M_iter) {p : unitInterval}
    (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < eta (p : ℝ)) :
    (bscMeasure m p).real {y | rpaDecode m 2 1 M_iter y = 0} ≥
      1 - 32 * ((2 ^ m : ℝ) ^ 3) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) :=
  (cor_agg hm M_iter hp hε0 hε1).trans
    (measureReal_mono fun _ hy ↦ rpaDecode_eq_zero_of_first_step hM hy)

private lemma rpaCodeErrorProb_two_one_le_of_ge {m M_iter : ℕ} (p : unitInterval) {B : ℝ}
    (h : 1 - B ≤ (bscMeasure m p).real {y | rpaDecode m 2 1 M_iter y = 0}) :
    rpaCodeErrorProb m 2 1 M_iter p ≤ B := by
  rw [rpaCodeErrorProb_eq_zero (by omega) (by omega) (one_dvd _) p, rpaErrorProb_def]
  simp only [zero_add]
  let S := {y : (Fin m → ZMod 2) → ZMod 2 | rpaDecode m 2 1 M_iter y = 0}
  change (bscMeasure m p).real Sᶜ ≤ B
  linarith [probReal_compl_eq_one_sub (μ := bscMeasure m p) (measurableSet_binaryWord m S)]

/-- Uniform-codeword RPA decoding error probability bound for $\mathrm{RM}(m, 2)$ with
$1$-dimensional subspaces and $1 \le M_{\mathrm{iter}}$. -/
theorem cor_agg_errorProb {m M_iter : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M_iter) {p : unitInterval}
    (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < eta (p : ℝ)) :
    rpaCodeErrorProb m 2 1 M_iter p ≤
      32 * ((2 ^ m : ℝ) ^ 3) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) :=
  rpaCodeErrorProb_two_one_le_of_ge p (cor_agg_rpaDecode hm hM hp hε0 hε1)

/-! ### 6. Half-minimum-distance recovery and two-iteration RPA error bound -/

/-- Projecting a binary word onto the cosets of any $k$-dimensional subspace cannot increase its
Hamming weight. -/
theorem hammingNorm_subspaceProj_le {m k : ℕ} (B : kSubspaces m k)
    (y : (Fin m → ZMod 2) → ZMod 2) :
    hammingNorm (subspaceProj B y) ≤ hammingNorm y := by
  classical
  let π : (Fin m → ZMod 2) → (Fin (m - k) → ZMod 2) :=
    fun x ↦ quotEquiv B (Submodule.Quotient.mk x)
  let Sp := Finset.univ.filter fun z : Fin (m - k) → ZMod 2 ↦ subspaceProj B y z ≠ 0
  let Sy := Finset.univ.filter fun x : Fin m → ZMod 2 ↦ y x ≠ 0
  have hsub : Sp ⊆ Sy.image π := fun z hz ↦ by
    have hzne : subspaceProj B y z ≠ 0 := (Finset.mem_filter.mp hz).2
    obtain ⟨x₀, hx₀⟩ := Submodule.Quotient.mk_surjective B.1 ((quotEquiv B).symm z)
    have hπx₀ : π x₀ = z := by simp [π, hx₀]
    rw [← hπx₀, subspaceProj_quotEquiv_mk] at hzne
    obtain ⟨b, hbB, hyb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hzne
    refine Finset.mem_image.mpr ⟨x₀ + b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyb⟩, ?_⟩
    have hb0 : Submodule.Quotient.mk (p := B.1) b = 0 :=
      (Submodule.Quotient.mk_eq_zero B.1).mpr (Finset.mem_filter.mp hbB).2
    simp [π, Submodule.Quotient.mk_add, hb0, hx₀]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma two_pow_eq_eight_mul_sub_three {m : ℕ} (hm : 3 ≤ m) :
    (2 ^ m : ℝ) = 8 * (2 ^ (m - 3) : ℝ) := by
  have hm_eq : m = (m - 3) + 3 := by omega
  calc (2 ^ m : ℝ) = (2 ^ ((m - 3) + 3) : ℝ) := by rw [← hm_eq]
    _ = 8 * (2 ^ (m - 3) : ℝ) := by rw [pow_add]; norm_num; ring

/-- Deterministic single-step RPA error correction for $\mathrm{RM}(m, 2)$ ($3 \le m$): every word
of Hamming weight strictly below $2^{m - 3}$ is mapped to zero in one RPA step. -/
theorem rpaStep_eq_zero_of_hammingNorm_lt {m M_iter : ℕ} (hm : 3 ≤ m)
    {y : (Fin m → ZMod 2) → ZMod 2} (hy : hammingNorm y < 2 ^ (m - 3)) :
    rpaStep m 2 1 M_iter y = 0 := by
  have hproj : (fun B : kSubspaces m 1 ↦ mlDecode (m - 1) (subspaceProj B y)) = 0 := funext
    fun B ↦ mlDecode_eq_zero_of_lt_half_minDist (by omega)
      ((hammingNorm_subspaceProj_le B y).trans_lt (by simpa [show m - 1 - 2 = m - 3 by omega]))
  rw [rpaStep_two_one_eq_zero_iff, hproj]; ext x
  let S : ℝ := ∑ z ∈ Finset.univ.erase x, if y z = 1 then (1 : ℝ) else 0
  have hS_le : S ≤ (hammingNorm y : ℝ) := by
    rw [show S = (((Finset.univ.erase x).filter fun z ↦ y z = 1).card : ℝ) by
      simp [S, Finset.sum_boole]]
    exact_mod_cast (Finset.card_le_card fun z hz ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ z, by rw [(Finset.mem_filter.mp hz).2]; decide⟩ :
      ((Finset.univ.erase x).filter fun z ↦ y z = 1).card ≤
        (Finset.univ.filter fun z ↦ y z ≠ 0).card)
  have hpow8 := two_pow_eq_eight_mul_sub_three hm
  have hpow_ge : (1 : ℝ) ≤ (2 ^ (m - 3) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hhy_le : (hammingNorm y : ℝ) + 1 ≤ (2 ^ (m - 3) : ℝ) := by exact_mod_cast hy
  have h2S_lt : 2 * S < (2 ^ m : ℝ) - 1 := by linarith
  have hagg := aggCount_zero_one_eq_ite y x
  change aggFlip y 0 x = y x; rw [aggFlip_def, nSubspaces_one]
  rcases zmodTwo_cases (y x) with hx | hx
  · have hnot : ¬ (2 ^ m - 1 <
        2 * aggCount y (0 : kSubspaces m 1 → (Fin (m - 1) → ZMod 2) → ZMod 2) x) := by
      rw [← Nat.cast_lt (α := ℝ), Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, hagg]; simp only [hx, ↓reduceIte]; linarith
    simp [hx, hnot]
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hyes : 2 ^ m - 1 <
        2 * aggCount y (0 : kSubspaces m 1 → (Fin (m - 1) → ZMod 2) → ZMod 2) x := by
      rw [← Nat.cast_lt (α := ℝ), Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, hagg]
      simp only [hx, h10, ↓reduceIte]; linarith
    simp [hx, hyes]

/-- If the first RPA step reduces the Hamming weight strictly below $2^{m - 3}$ ($3 \le m$) and
$2 \le M_{\mathrm{iter}}$, then `rpaDecode` outputs zero. -/
theorem rpaDecode_eq_zero_of_hammingNorm_rpaStep_lt {m M_iter : ℕ} (hm : 3 ≤ m)
    (hM : 2 ≤ M_iter) {y : (Fin m → ZMod 2) → ZMod 2}
    (hy : hammingNorm (rpaStep m 2 1 M_iter y) < 2 ^ (m - 3)) :
    rpaDecode m 2 1 M_iter y = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, M_iter = n + 2 := ⟨M_iter - 2, by omega⟩
  let y₁ := rpaStep m 2 1 (n + 2) y
  rw [rpaDecode_def, show n + 2 = (n + 1) + 1 from rfl, rpaLoop_succ_iter]
  change (if y₁ = y then y else rpaLoop m 2 1 (n + 2) (n + 1) y₁) = 0
  split_ifs with hfix
  · exact hfix.symm.trans (rpaStep_eq_zero_of_hammingNorm_lt hm (hfix ▸ hy))
  · rw [rpaLoop_succ_iter, rpaStep_eq_zero_of_hammingNorm_lt hm hy]
    split_ifs with h0 <;> [exact h0.symm; exact rpaLoop_zero _ _ _ _ _]

private lemma integral_finset_sum_of_finite {Ω ι : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ] (s : Finset ι)
    (g : ι → Ω → ℝ) : ∫ y, (∑ i ∈ s, g i y) ∂μ = ∑ i ∈ s, ∫ y, g i y ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih =>
    simp_rw [Finset.sum_cons]; rw [integral_add Integrable.of_finite Integrable.of_finite, ih]

/-- Improved two-iteration RPA recovery probability lower bound
$1 - 256 \cdot 2^{2m} \exp(-2^m \varepsilon^2 / 8)$ for $\mathrm{RM}(m, 2)$ ($2 \le m$,
$2 \le M_{\mathrm{iter}}$) over $\mathrm{BSC}(p)$. -/
theorem lem_agg2 {m M_iter : ℕ} (hm : 2 ≤ m) (hM : 2 ≤ M_iter) {p : unitInterval}
    (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < eta (p : ℝ)) :
    (bscMeasure m p).real {y | rpaDecode m 2 1 M_iter y = 0} ≥
      1 - 256 * ((2 ^ m : ℝ) ^ 2) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) := by
  rcases eq_or_lt_of_le hm with rfl | hm3
  · have heta_lt : eta (p : ℝ) < 1 / 2 := by
      rw [eta_eq_sq_div_two]; have h1 : 0 < 1 - 2 * (p : ℝ) := by linarith [hp.2]
      linarith [pow_lt_one₀ h1.le (by linarith [hp.1]) (by norm_num : 2 ≠ 0)]
    have hsq : ε ^ 2 < 1 / 4 := by nlinarith [hε1.trans heta_lt]
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have hexp_lb : (1 / 2 : ℝ) ≤ Real.exp (-(2 ^ 2 : ℝ) * ε ^ 2 / 8) :=
      hhalf.trans (Real.exp_le_exp.mpr (by norm_num; linarith))
    have hrhs : 1 - 256 * ((2 ^ 2 : ℝ) ^ 2) * Real.exp (-(2 ^ 2 : ℝ) * ε ^ 2 / 8) < 0 := by
      norm_num at hexp_lb ⊢; linarith
    exact hrhs.le.trans measureReal_nonneg
  · have hm3' : 3 ≤ m := hm3
    let μ := bscMeasure m p; let G := goodEvent1 m; let μG := ProbabilityTheory.cond μ G
    have hG_ne : μ G ≠ 0 := measure_goodEvent1_ne_zero (by linarith [hp.2] : (p : ℝ) < 1)
    have _ : IsProbabilityMeasure μG := ProbabilityTheory.cond_isProbabilityMeasure hG_ne
    let W := {y : (Fin m → ZMod 2) → ZMod 2 | hammingNorm (rpaStep m 2 1 M_iter y) < 2 ^ (m - 3)}
    let F (x : Fin m → ZMod 2) :=
      {y : (Fin m → ZMod 2) → ZMod 2 |
        aggFlip y (fun B ↦ mlDecode (m - 1) (subspaceProj B y)) x = y x}
    have hmarkov_pt (y : (Fin m → ZMod 2) → ZMod 2) :
        (2 ^ (m - 3) : ℝ) * Wᶜ.indicator (fun _ ↦ (1 : ℝ)) y ≤
          ∑ x : Fin m → ZMod 2, (F x)ᶜ.indicator (fun _ ↦ (1 : ℝ)) y := by
      have hnorm : (hammingNorm (rpaStep m 2 1 M_iter y) : ℝ) =
          ∑ x : Fin m → ZMod 2, (F x)ᶜ.indicator (fun _ ↦ (1 : ℝ)) y := by
        rw [rpaStep_two_one_eq, aggStep_def]
        change ((Finset.univ.filter fun x ↦
            (y + aggFlip y (fun B ↦ mlDecode (m - 1) (subspaceProj B y))) x ≠ 0).card : ℝ) = _
        rw [← Finset.sum_boole]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [F, Pi.add_apply, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.indicator_apply]
        rcases zmodTwo_cases (y x) with hy | hy <;>
          rcases zmodTwo_cases (aggFlip y (fun B ↦ mlDecode (m - 1) (subspaceProj B y)) x) with
            hf | hf <;> simp [hy, hf, CharTwo.add_self_eq_zero]
      rw [← hnorm]; by_cases hy : y ∈ Wᶜ
      · rw [Set.indicator_of_mem hy, mul_one]
        simp only [W, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hy; exact_mod_cast hy
      · rw [Set.indicator_of_notMem hy, mul_zero]; exact Nat.cast_nonneg _
    have hint_le : (2 ^ (m - 3) : ℝ) * μG.real Wᶜ ≤ ∑ x : Fin m → ZMod 2, μG.real (F x)ᶜ := by
      have h1 := integral_mono (μ := μG) Integrable.of_finite Integrable.of_finite hmarkov_pt
      rw [integral_const_mul, integral_indicator_const (1 : ℝ) (measurableSet_binaryWord m Wᶜ),
        smul_eq_mul, mul_one, integral_finset_sum_of_finite] at h1
      exact h1.trans_eq (Finset.sum_congr rfl fun x _ ↦ by
        rw [integral_indicator_const (1 : ℝ) (measurableSet_binaryWord m (F x)ᶜ),
          smul_eq_mul, mul_one])
    have hpow8 := two_pow_eq_eight_mul_sub_three hm3'
    have hWc : μG.real Wᶜ ≤
        128 * (2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) := by
      have hcomb := hint_le.trans (sum_cond_flip_ne_le (by omega) hp hε0 hε1)
      rw [hpow8] at hcomb ⊢
      have hrew : 16 * (8 * (2 ^ (m - 3) : ℝ)) ^ 2 * (8 * (2 ^ (m - 3) : ℝ) - 1) *
          Real.exp (-(8 * (2 ^ (m - 3) : ℝ)) * ε ^ 2 / 8) =
          (2 ^ (m - 3) : ℝ) * (128 * (8 * (2 ^ (m - 3) : ℝ)) * (8 * (2 ^ (m - 3) : ℝ) - 1) *
            Real.exp (-(8 * (2 ^ (m - 3) : ℝ)) * ε ^ 2 / 8)) := by ring
      rw [hrew] at hcomb; exact le_of_mul_le_mul_left hcomb (by positivity)
    have hW_lb := measureReal_ge_of_cond_compl_le μ (measurableSet_binaryWord m G)
      (measurableSet_binaryWord m W) hG_ne hWc (prop_decode2 p hε0 hε1)
    have hW_ge : 1 - 256 * ((2 ^ m : ℝ) ^ 2) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) ≤
        μ.real W := by
      have hN : (1 : ℝ) ≤ (2 ^ m : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      have hpoly : 136 * (2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1) ≤ 256 * ((2 ^ m : ℝ) ^ 2) := by
        nlinarith
      linarith [mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-(2 ^ m : ℝ) * ε ^ 2 / 8)).le]
    exact hW_ge.trans (measureReal_mono fun _ hy ↦
      rpaDecode_eq_zero_of_hammingNorm_rpaStep_lt hm3' hM hy)

/-- Uniform-codeword two-iteration RPA decoding error probability bound
$256 \cdot 2^{2m} \exp(-2^m \varepsilon^2 / 8)$ for $\mathrm{RM}(m, 2)$ ($2 \le m$,
$2 \le M_{\mathrm{iter}}$). -/
theorem lem_agg2_errorProb {m M_iter : ℕ} (hm : 2 ≤ m) (hM : 2 ≤ M_iter) {p : unitInterval}
    (hp : (p : ℝ) ∈ Set.Ioo 0 (1 / 2)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < eta (p : ℝ)) :
    rpaCodeErrorProb m 2 1 M_iter p ≤
      256 * ((2 ^ m : ℝ) ^ 2) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) :=
  rpaCodeErrorProb_two_one_le_of_ge p (lem_agg2 hm hM hp hε0 hε1)

/-- Concrete non-vacuity witness at $m = 14$, $p = 1 / 10$, and $\varepsilon = 1 / 4$: all
hypotheses hold and the single-iteration probability lower bound is strictly positive. -/
theorem cor_agg_nonvacuous_witness :
    let p : unitInterval := ⟨1 / 10, by constructor <;> norm_num⟩
    (p : ℝ) ∈ Set.Ioo 0 (1 / 2) ∧ (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < eta (p : ℝ) ∧
    0 < 1 - 32 * ((2 ^ 14 : ℝ) ^ 3) * Real.exp (-(2 ^ 14 : ℝ) * (1 / 4 : ℝ) ^ 2 / 8) ∧
    0 < (bscMeasure 14 p).real {y | rpaStep 14 2 1 1 y = 0} := by
  dsimp only
  have hp : ((⟨1 / 10, by constructor <;> norm_num⟩ : unitInterval) : ℝ) ∈ Set.Ioo 0 (1 / 2) := by
    simp [Set.mem_Ioo]; norm_num
  have hε0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hε1 : (1 / 4 : ℝ) < eta (1 / 10 : ℝ) := by rw [eta_def]; norm_num
  have hpos : 0 < 1 - 32 * ((2 ^ 14 : ℝ) ^ 3) *
      Real.exp (-(2 ^ 14 : ℝ) * (1 / 4 : ℝ) ^ 2 / 8) := by
    have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hlt : (2 : ℝ) ^ 47 < Real.exp 128 :=
      ((pow_le_pow_left₀ (by norm_num) h2_le_exp 47).trans_eq
        (Real.exp_nat_mul 1 47).symm).trans_lt (Real.exp_lt_exp.mpr (by norm_num))
    have hprod : (2 : ℝ) ^ 47 * Real.exp (-128 : ℝ) < 1 :=
      (mul_lt_mul_of_pos_right hlt (Real.exp_pos _)).trans_eq (by rw [← Real.exp_add]; norm_num)
    have heq : 32 * ((2 ^ 14 : ℝ) ^ 3) * Real.exp (-(2 ^ 14 : ℝ) * (1 / 4 : ℝ) ^ 2 / 8) =
        (2 : ℝ) ^ 47 * Real.exp (-128 : ℝ) := by norm_num
    linarith
  exact ⟨hp, hε0, hε1, hpos, hpos.trans_le (cor_agg (by norm_num : 1 ≤ 14) 1 hp hε0 hε1)⟩

end Papers.arxiv_2412_08129

end
