module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, V. Lalitha, "An
   Analysis of RPA Decoding of Reed-Muller Codes Over the BSC", arXiv:2412.08129 (v1),
   https://arxiv.org/abs/2412.08129v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import Papers.arxiv_2412_08129.Defs

import PaperLib.Probability.Concentration.BernoulliBoundedDifferences
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Iterated Coset Projection Laws and First-Order FHT Concentration

This module formalizes the projection-aggregation tree paths, iterated coset projections, exact
product Bernoulli distribution laws under single-step and iterated subspace projections, and
concentration bounds for first-order Reed–Muller maximum-likelihood (Fast Hadamard Transform)
decoding over the binary symmetric channel (V. Arvind Rameshwar and V. Lalitha, *An Analysis of
RPA Decoding of Reed-Muller Codes Over the BSC*, `arXiv:2412.08129v1`, Sections IV.A, V, and VI),
proved under standard Lean axioms.

## Main declarations

* `projDim`, `SubspacePath`, `natCard_subspacePath`, `natCard_subspacePath_one`, `iteratedProj`,
  `iteratedProj_mem_rmCode`: projection-aggregation tree paths, path counts, iterated coset
  projections, and Reed–Muller code closure.
* `pIterUnit`, `integral_bitToSign_sum_bscMeasure`, `measureReal_sum_eq_one_bscMeasure`,
  `map_subspaceProj_bscMeasure`, `lem_ptree_high`, `lem_ptree`: parity expectations and exact
  $\mathrm{Ber}^{\otimes N_k^{(j)}}(p_k^{(j)})$ laws of projected BSC words (Lemmas V.1 and VI.1).
* `integral_boolInner_walshChi_zero`, `integral_boolInner_walshChi_of_ne_zero`,
  `hasBoundedDifferences_boolInner_walshChi`: Walsh correlation expectations and bounded
  differences on $\mathrm{BSC}(q)$.
* `lem_decodezero`, `lem_decodenotzero`, `thm_decode1_walsh`, `thm_decode1`, `prop_decode2_walsh`,
  `prop_decode2`: Section IV.A Hoeffding concentration lemmas, single-projection ML decoding bound
  (Theorem IV.2), and all-projections union bound (Proposition IV.3).
* `walsh_max_ge_hoeffding`, `mlDecode_eq_zero_ge_hoeffding`, `lem_decode1_higher`,
  `mlDecode_ne_zero_le_raginskySason`: general first-order leaf ML bounds via Hoeffding (Lemma VI.2)
  and Kearns–Saul / Raginsky–Sason.

## Source correspondence

* `higher-order.tex`: lines 6–17 (`projDim`, `SubspacePath`,
  `iteratedProj`, `iteratedProj_mem_rmCode`) and 21–27 (`\label{lem:ptree}`, `lem_ptree`).
* `second-order.tex`: lines 4 (`map_subspaceProj_bscMeasure`),
  47–53 (`\label{thm:decode1}`, `thm_decode1_walsh`, `thm_decode1`), 58–64
  (`\label{lem:decodezero}`, `lem_decodezero`), 73–79 (`\label{lem:decodenotzero}`,
  `lem_decodenotzero`), and 108–118 (`\label{prop:decode2}`, `prop_decode2_walsh`, `prop_decode2`).
* `higher-subspaces.tex`: lines 16–20 (`SubspacePath`,
  `iteratedProj`), 28–34 (`\label{lem:ptree-high}`, `lem_ptree_high`), and 36–42
  (`\label{lem:decode1-higher}`, `lem_decode1_higher`, `mlDecode_ne_zero_le_raginskySason`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

namespace Papers.arxiv_2412_08129

private lemma zmodTwo_cases (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> [exact Or.inl rfl; exact Or.inr rfl]

/-! ### 1. Projection-aggregation tree paths and iterated coset projections -/

/-- Ambient coordinate dimension $m - kj$ after $j$ projection steps of subspace dimension $k$. -/
@[expose, simp] def projDim (m k : ℕ) : ℕ → ℕ
  | 0 => m
  | j + 1 => projDim m k j - k

/-- Closed-form expression `projDim m k j = m - k * j` for the ambient dimension at depth `j`. -/
theorem projDim_eq (m k j : ℕ) : projDim m k j = m - k * j := by
  induction j with
  | zero => simp [projDim]
  | succ j ih => rw [projDim, ih, Nat.mul_succ, Nat.sub_sub]

/-- Root-to-node path of $j$ successive $k$-dimensional subspaces in the projection-aggregation
tree. -/
inductive SubspacePath (m k : ℕ) : ℕ → Type
  | nil : SubspacePath m k 0
  | snoc {j : ℕ} (init : SubspacePath m k j) (B : kSubspaces (projDim m k j) k) :
      SubspacePath m k (j + 1)

private def subspacePathZeroEquiv (m k : ℕ) : SubspacePath m k 0 ≃ Unit :=
  ⟨fun | .nil => (), fun _ ↦ .nil, fun s ↦ by cases s; rfl, fun u ↦ by cases u; rfl⟩

private def subspacePathSuccEquiv (m k j : ℕ) :
    SubspacePath m k (j + 1) ≃ SubspacePath m k j × kSubspaces (projDim m k j) k :=
  ⟨fun | .snoc init B => (init, B), fun p ↦ .snoc p.1 p.2,
    fun s ↦ by cases s; rfl, fun p ↦ by cases p; rfl⟩

/-- `SubspacePath m k j` is finite at every depth `j`. -/
instance instFiniteSubspacePath (m k : ℕ) : ∀ j : ℕ, Finite (SubspacePath m k j)
  | 0 => Finite.of_equiv Unit (subspacePathZeroEquiv m k).symm
  | j + 1 =>
    let _ : Finite (SubspacePath m k j) := instFiniteSubspacePath m k j
    Finite.of_equiv _ (subspacePathSuccEquiv m k j).symm

/-- Noncomputable `Fintype` instance on `SubspacePath m k j`. -/
instance instFintypeSubspacePath (m k j : ℕ) : Fintype (SubspacePath m k j) :=
  Fintype.ofFinite (SubspacePath m k j)

/-- Exact number of subspace paths of depth $j$: $\prod_{i=0}^{j-1} n_{k, m - ki}$. -/
theorem natCard_subspacePath (m k j : ℕ) :
    Nat.card (SubspacePath m k j) = ∏ i ∈ Finset.range j, nSubspaces k (m - k * i) := by
  induction j with
  | zero => rw [Nat.card_congr (subspacePathZeroEquiv m k)]; simp
  | succ j ih =>
    rw [Nat.card_congr (subspacePathSuccEquiv m k j), Nat.card_prod, ih, natCard_kSubspaces,
      projDim_eq, Finset.prod_range_succ]

/-- Number of $1$-dimensional subspace paths of depth $j$: $\prod_{i=0}^{j-1} (2^{m - i} - 1)$. -/
theorem natCard_subspacePath_one (m j : ℕ) :
    Nat.card (SubspacePath m 1 j) = ∏ i ∈ Finset.range j, (2 ^ (m - i) - 1) := by
  rw [natCard_subspacePath]; exact Finset.prod_congr rfl fun _ _ ↦ by rw [nSubspaces_one, one_mul]

/-- Iterated coset projection $\mathbf{y}_{/(\mathbb{S}^{(1)}, \dots, \mathbb{S}^{(j)})}$ along a
path `S : SubspacePath m k j`. -/
@[expose] def iteratedProj {m k : ℕ} : ∀ {j : ℕ}, SubspacePath m k j →
    ((Fin m → ZMod 2) → ZMod 2) → ((Fin (projDim m k j) → ZMod 2) → ZMod 2)
  | 0, .nil, y => y
  | _ + 1, .snoc init B, y => subspaceProj B (iteratedProj init y)

@[simp] theorem iteratedProj_nil {m k : ℕ} (y : (Fin m → ZMod 2) → ZMod 2) :
    iteratedProj (.nil : SubspacePath m k 0) y = y := rfl
@[simp] theorem iteratedProj_snoc {m k j : ℕ} (init : SubspacePath m k j)
    (B : kSubspaces (projDim m k j) k) (y : (Fin m → ZMod 2) → ZMod 2) :
    iteratedProj (.snoc init B) y = subspaceProj B (iteratedProj init y) := rfl
@[simp] theorem iteratedProj_zero {m k j : ℕ} (S : SubspacePath m k j) :
    iteratedProj S 0 = 0 := by
  induction S with
  | nil => rfl
  | snoc _ B ih => simp only [iteratedProj_snoc, ih, subspaceProj_zero]; rfl
@[simp] theorem iteratedProj_add {m k j : ℕ} (S : SubspacePath m k j)
    (y₁ y₂ : (Fin m → ZMod 2) → ZMod 2) :
    iteratedProj S (y₁ + y₂) = iteratedProj S y₁ + iteratedProj S y₂ := by
  induction S with
  | nil => rfl
  | snoc _ B ih => simp only [iteratedProj_snoc, ih, subspaceProj_add]; rfl

/-- Closure of binary Reed–Muller codes under iterated subspace projection:
if `c ∈ rmCode m r`, then `iteratedProj S c ∈ rmCode (projDim m k j) (r - k * j)`. -/
theorem iteratedProj_mem_rmCode {m k j : ℕ} (r : ℤ) (S : SubspacePath m k j)
    {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ rmCode m r) :
    iteratedProj S c ∈ rmCode (projDim m k j) (r - k * j) := by
  induction S with
  | nil => dsimp only [projDim, iteratedProj]; rwa [Nat.cast_zero, mul_zero, sub_zero]
  | @snoc j _ B ih =>
    have heq : r - (k : ℤ) * ((j + 1 : ℕ) : ℤ) = r - (k : ℤ) * (j : ℤ) - k := by push_cast; ring
    rw [heq]; exact subspaceProj_mem_rmCode (r - (k : ℤ) * (j : ℤ)) B ih

/-! ### 2. Single-step and iterated BSC projection distributions -/

/-- Iterated BSC crossover probability $p^{(j)} = \frac{1}{2}(1 - (1 - 2p)^{2^j}) \in [0, 1]$
bundled in `unitInterval`. -/
@[expose] def pIterUnit (p : unitInterval) (j : ℕ) : unitInterval :=
  ⟨pIter (p : ℝ) j, pIter_mem_unitInterval p.2.1 p.2.2 j⟩
@[simp] theorem coe_pIterUnit (p : unitInterval) (j : ℕ) :
    (pIterUnit p j : ℝ) = pIter (p : ℝ) j := rfl
@[simp] theorem pIterUnit_zero (p : unitInterval) : pIterUnit p 0 = p :=
  Subtype.ext (pIter_zero (p : ℝ))
theorem pIterUnit_add (p : unitInterval) (j k : ℕ) :
    pIterUnit (pIterUnit p j) k = pIterUnit p (j + k) := Subtype.ext (pIter_add (p : ℝ) j k)

private lemma bitToSign_sum {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    bitToSign (∑ x ∈ s, f x) = ∏ x ∈ s, bitToSign (f x) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons _ _ _ ih => rw [Finset.sum_cons, bitToSign_add, Finset.prod_cons, ih]

private lemma integral_bitToSign_sum_pi {ι : Type*} [Fintype ι] (p : unitInterval)
    (A : Finset ι) :
    ∫ y : ι → ZMod 2, bitToSign (∑ x ∈ A, y x)
        ∂(Measure.pi fun _ : ι ↦ bernoulliMeasure (1 : ZMod 2) 0 p) =
      (1 - 2 * (p : ℝ)) ^ A.card := by
  classical
  have h1 : ∫ b, bitToSign b ∂bernoulliMeasure (1 : ZMod 2) 0 p = 1 - 2 * (p : ℝ) := by
    rw [integral_bernoulliMeasure]; simp; ring
  have hprod (y : ι → ZMod 2) :
      bitToSign (∑ x ∈ A, y x) = ∏ x : ι, (if x ∈ A then bitToSign (y x) else 1) := by
    rw [bitToSign_sum, Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [hprod]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun x (b : ZMod 2) ↦ if x ∈ A then bitToSign b else 1)]
  have hfac (x : ι) :
      (∫ b, (if x ∈ A then bitToSign b else 1) ∂bernoulliMeasure (1 : ZMod 2) 0 p) =
        if x ∈ A then 1 - 2 * (p : ℝ) else 1 := by split_ifs <;> simp [h1]
  simp_rw [hfac]; rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

private lemma measureReal_eq_one_of_integral_bitToSign {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {f : Ω → ZMod 2} (hf : Measurable f) :
    μ.real {y | f y = 1} = (1 - ∫ y, bitToSign (f y) ∂μ) / 2 := by
  let S : Set Ω := {y | f y = 1}
  have hs : MeasurableSet S := hf (measurableSet_singleton 1)
  have hpt (y : Ω) : bitToSign (f y) = (1 : ℝ) - (2 : ℝ) * (S.indicator (fun _ ↦ (1 : ℝ)) y) := by
    rcases zmodTwo_cases (f y) with h | h <;> simp [S, Set.indicator, h]; norm_num
  have hint : Integrable (S.indicator fun _ ↦ (1 : ℝ)) μ := (integrable_const (1 : ℝ)).indicator hs
  have hcalc : ∫ y, bitToSign (f y) ∂μ = 1 - 2 * μ.real S := by
    simp_rw [hpt]
    rw [integral_sub (integrable_const 1) (hint.const_mul 2), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_indicator_const (1 : ℝ) hs, smul_eq_mul, mul_one]
  linarith

/-- Parity expectation $\mathbb{E}[(-1)^{\sum_{x \in A} Y_x}] = (1 - 2p)^{|A|}$. -/
theorem integral_bitToSign_sum_bscMeasure {n : ℕ} (p : unitInterval)
    (A : Finset (Fin n → ZMod 2)) :
    ∫ y, bitToSign (∑ x ∈ A, y x) ∂(bscMeasure n p) = (1 - 2 * (p : ℝ)) ^ A.card := by
  rw [bscMeasure_def]; exact integral_bitToSign_sum_pi p A

/-- Odd-parity probability $\Pr[\bigoplus_{x \in A} Y_x = 1] = \frac{1}{2}(1 - (1 - 2p)^{|A|})$. -/
theorem measureReal_sum_eq_one_bscMeasure {n : ℕ} (p : unitInterval)
    (A : Finset (Fin n → ZMod 2)) :
    (bscMeasure n p).real {y | ∑ x ∈ A, y x = 1} = (1 - (1 - 2 * (p : ℝ)) ^ A.card) / 2 := by
  rw [measureReal_eq_one_of_integral_bitToSign (bscMeasure n p) Measurable.of_discrete,
    integral_bitToSign_sum_bscMeasure]

private lemma measurePreserving_sum_pi_bernoulli {ι : Type*} [Fintype ι] {k : ℕ}
    (hcard : Fintype.card ι = 2 ^ k) (p : unitInterval) :
    MeasurePreserving (fun w : ι → ZMod 2 ↦ ∑ i : ι, w i)
      (Measure.pi fun _ : ι ↦ bernoulliMeasure (1 : ZMod 2) 0 p)
      (bernoulliMeasure (1 : ZMod 2) 0 (pIterUnit p k)) := by
  let P := Measure.pi fun _ : ι ↦ bernoulliMeasure (1 : ZMod 2) 0 p
  let f : (ι → ZMod 2) → ZMod 2 := fun w ↦ ∑ i : ι, w i
  let S : Set (ι → ZMod 2) := f ⁻¹' {1}
  have hf : Measurable f := Measurable.of_discrete
  refine ⟨hf, ?_⟩
  have hind : f = S.indicator (1 : (ι → ZMod 2) → ZMod 2) := by
    ext w; rcases zmodTwo_cases (f w) with h | h <;> simp [S, Set.indicator, h]
  have hprob : P.real S = (pIterUnit p k : ℝ) := by
    change P.real {w | f w = 1} = (pIterUnit p k : ℝ)
    rw [measureReal_eq_one_of_integral_bitToSign P hf, integral_bitToSign_sum_pi p Finset.univ,
      Finset.card_univ, hcard, coe_pIterUnit, pIter_def]
  have hlaw := (hasLaw_indicator_one_bernoulliMeasure (M := ZMod 2) (P := P) (s := S)
    (hf (measurableSet_singleton 1)).nullMeasurableSet).map_eq
  rw [← hind] at hlaw
  exact hlaw.trans (congrArg (bernoulliMeasure (1 : ZMod 2) 0) (Subtype.ext hprob))

/-- Single-step BSC projection law: projecting $\mathbf{Y} \sim \mathrm{Ber}^{\otimes 2^m}(p)$ onto
the cosets of a $k$-dimensional subspace $B$ yields $\mathrm{Ber}^{\otimes 2^{m - k}}(p^{(k)})$.
-/
theorem map_subspaceProj_bscMeasure {m k : ℕ} (B : kSubspaces m k) (p : unitInterval) :
    (bscMeasure m p).map (subspaceProj B) = bscMeasure (m - k) (pIterUnit p k) := by
  let _ : Fintype B.1 := Fintype.ofFinite B.1
  let π : (Fin m → ZMod 2) → (Fin (m - k) → ZMod 2) :=
    fun x ↦ quotEquiv B (Submodule.Quotient.mk x)
  have hfib (z : Fin (m - k) → ZMod 2) :
      ∃ e : B.1 ≃ {x : Fin m → ZMod 2 // π x = z},
        ∀ y : (Fin m → ZMod 2) → ZMod 2, subspaceProj B y z = ∑ x : {x // π x = z}, y x.1 := by
    obtain ⟨x₀, hx₀⟩ := Submodule.Quotient.mk_surjective B.1 ((quotEquiv B).symm z)
    have hmem (x : Fin m → ZMod 2) : π x = z ↔ x - x₀ ∈ B.1 := by
      simp only [π, ← Submodule.Quotient.mk_eq_zero B.1, Submodule.Quotient.mk_sub, sub_eq_zero]
      exact ⟨fun h ↦ (quotEquiv B).injective (by rw [h, hx₀, LinearEquiv.apply_symm_apply]),
        fun h ↦ by rw [h, hx₀, LinearEquiv.apply_symm_apply]⟩
    let e : B.1 ≃ {x : Fin m → ZMod 2 // π x = z} :=
      ⟨fun b ↦ ⟨x₀ + b.1, (hmem _).mpr (by simp [b.2])⟩, fun x ↦ ⟨x.1 - x₀, (hmem x.1).mp x.2⟩,
        fun b ↦ Subtype.ext (add_sub_cancel_left x₀ b.1),
        fun x ↦ Subtype.ext (add_sub_cancel x₀ x.1)⟩
    refine ⟨e, fun y ↦ ?_⟩
    rw [subspaceProj_def]; dsimp only
    rw [← hx₀, cosetSum_mk_finsum, finsum_eq_sum_of_fintype]
    exact e.sum_comp fun x : {x // π x = z} ↦ y x.1
  have hcardB : Fintype.card B.1 = 2 ^ k := by
    rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2),
      Nat.card_zmod, B.2]
  have hmp : MeasurePreserving (fun (y : (Fin m → ZMod 2) → ZMod 2) z ↦ ∑ x : {x // π x = z}, y x.1)
      (bscMeasure m p) (bscMeasure (m - k) (pIterUnit p k)) := by
    rw [bscMeasure_def, bscMeasure_def]
    refine TauCeti.measurePreserving_pi_fiberwise π (fun _ ↦ bernoulliMeasure (1 : ZMod 2) 0 p)
      (fun _ ↦ bernoulliMeasure (1 : ZMod 2) 0 (pIterUnit p k)) fun z ↦ ?_
    obtain ⟨e, _⟩ := hfib z
    exact measurePreserving_sum_pi_bernoulli ((Fintype.card_congr e.symm).trans hcardB) p
  have heq : subspaceProj B = fun y z ↦ ∑ x : {x // π x = z}, y x.1 := by
    ext y z; exact (hfib z).choose_spec y
  rw [heq]; exact hmp.map_eq

/-- Iterated BSC projection law: for any path `S` of $j$ successive $k$-dimensional subspaces,
$\mathbf{Y}_{/S} \sim \mathrm{Ber}^{\otimes 2^{\mathrm{projDim}(m, k, j)}}(p^{(kj)})$. -/
theorem lem_ptree_high {m k j : ℕ} (S : SubspacePath m k j) (p : unitInterval) :
    (bscMeasure m p).map (iteratedProj S) =
      bscMeasure (projDim m k j) (pIterUnit p (k * j)) := by
  induction S with
  | nil =>
    change (bscMeasure m p).map id = bscMeasure m (pIterUnit p (k * 0))
    rw [Measure.map_id, mul_zero, pIterUnit_zero]
  | @snoc j init B ih =>
    change (bscMeasure m p).map (subspaceProj B ∘ iteratedProj init) = _
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, ih,
      map_subspaceProj_bscMeasure, pIterUnit_add, Nat.mul_succ]; rfl

/-- One-dimensional specialization of `lem_ptree_high`. -/
theorem lem_ptree {m j : ℕ} (S : SubspacePath m 1 j) (p : unitInterval) :
    (bscMeasure m p).map (iteratedProj S) = bscMeasure (projDim m 1 j) (pIterUnit p j) := by
  simpa using lem_ptree_high S p

/-! ### 3. Walsh inner-product expectations, bounded differences, and Hoeffding tails -/

private lemma abs_bitToSign (b : ZMod 2) : |bitToSign b| = 1 := by
  rcases zmodTwo_cases b with rfl | rfl <;> simp

private def partialSignSum {n : ℕ} (S : Finset (Fin n → ZMod 2))
    (y : (Fin n → ZMod 2) → ZMod 2) : ℝ :=
  (1 / (2 ^ n : ℝ)) * ∑ x ∈ S, signVec y x

private lemma integral_partialSignSum {n : ℕ} (q : unitInterval) (S : Finset (Fin n → ZMod 2)) :
    ∫ y, partialSignSum S y ∂(bscMeasure n q) =
      ((S.card : ℝ) / (2 ^ n : ℝ)) * (1 - 2 * (q : ℝ)) := by
  have h1 (x : Fin n → ZMod 2) : ∫ y, signVec y x ∂(bscMeasure n q) = 1 - 2 * (q : ℝ) := by
    simpa using integral_bitToSign_sum_bscMeasure q {x}
  have hsum : ∫ y, (∑ x ∈ S, signVec y x) ∂(bscMeasure n q) =
      ∑ x ∈ S, ∫ y, signVec y x ∂(bscMeasure n q) := by
    induction S using Finset.cons_induction with
    | empty => simp
    | cons _ _ _ ih =>
      simp_rw [Finset.sum_cons]; rw [integral_add Integrable.of_finite Integrable.of_finite, ih]
  simp only [partialSignSum]; rw [integral_const_mul, hsum]
  simp_rw [h1, Finset.sum_const, nsmul_eq_mul]; ring

private lemma boolInner_walshChi_eq_sub_partialSignSum {n : ℕ} (s : Fin n → ZMod 2)
    (y : (Fin n → ZMod 2) → ZMod 2) :
    boolInner (signVec y) (walshChi s) =
      partialSignSum (Finset.univ.filter fun x ↦ walshChi s x = 1) y -
        partialSignSum (Finset.univ.filter fun x ↦ walshChi s x = -1) y := by
  let S₁ := Finset.univ.filter fun x : Fin n → ZMod 2 ↦ walshChi s x = 1
  let S₂ := Finset.univ.filter fun x : Fin n → ZMod 2 ↦ walshChi s x = -1
  have hdisj : Disjoint S₁ S₂ := disjoint_left.mpr fun x h₁ h₂ ↦ by
    simp only [S₁, S₂, Finset.mem_filter] at h₁ h₂; linarith [h₁.2, h₂.2]
  have hunion : S₁ ∪ S₂ = Finset.univ := by ext x; simp [S₁, S₂, walshChi_def, bitToSign_mem_pair]
  have h₁ : (∑ x ∈ S₁, signVec y x * walshChi s x) = ∑ x ∈ S₁, signVec y x :=
    Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2, mul_one]
  have h₂ : (∑ x ∈ S₂, signVec y x * walshChi s x) = -∑ x ∈ S₂, signVec y x := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2, mul_neg_one]
  conv_lhs => rw [boolInner_def, ← hunion, Finset.sum_union hdisj, h₁, h₂]
  dsimp only [partialSignSum, S₁, S₂]; ring

private lemma hasBoundedDifferences_partialSignSum {n : ℕ} (S : Finset (Fin n → ZMod 2)) :
    HasBoundedDifferences (partialSignSum S)
      (fun x ↦ if x ∈ S then (2 : ℝ) / (2 ^ n : ℝ) else 0) := by
  rw [hasBoundedDifferences_iff]; intro x₀ y y' hyy'
  simp only [partialSignSum, ← mul_sub, ← Finset.sum_sub_distrib]
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 ^ n : ℝ))]
  by_cases hx₀ : x₀ ∈ S
  · simp only [hx₀, ↓reduceIte]
    rw [Finset.sum_eq_single x₀ (fun x _ hx ↦ by simp [Function.comp_apply, hyy' x hx])
      (fun h ↦ False.elim (h hx₀))]
    have hle : |signVec y x₀ - signVec y' x₀| ≤ 2 :=
      (abs_sub _ _).trans (by simp [Function.comp_apply, abs_bitToSign]; norm_num)
    exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)
  · simp only [hx₀, ↓reduceIte]
    rw [Finset.sum_eq_zero fun x hx ↦ by
      simp [Function.comp_apply, hyy' x (ne_of_mem_of_not_mem hx hx₀)], abs_zero, mul_zero]

/-- Expectation $\mathbb{E}[\langle \mathbf{Y}^{\pm}, \chi_{\mathbf{0}} \rangle] = 1 - 2q$ under
`bscMeasure n q`. -/
theorem integral_boolInner_walshChi_zero {n : ℕ} (q : unitInterval) :
    ∫ y, boolInner (signVec y) (walshChi 0) ∂(bscMeasure n q) = 1 - 2 * (q : ℝ) := by
  have heq : (fun y : (Fin n → ZMod 2) → ZMod 2 ↦ boolInner (signVec y) (walshChi 0)) =
      partialSignSum Finset.univ := by ext y; simp [boolInner_def, partialSignSum]
  rw [heq, integral_partialSignSum, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity : (2 ^ n : ℝ) ≠ 0), one_mul]

/-- Expectation $\mathbb{E}[\langle \mathbf{Y}^{\pm}, \chi_{\mathbf{s}} \rangle] = 0$ for
$\mathbf{s} \ne \mathbf{0}$ under `bscMeasure n q`. -/
theorem integral_boolInner_walshChi_of_ne_zero {n : ℕ} (q : unitInterval)
    {s : Fin n → ZMod 2} (hs : s ≠ 0) :
    ∫ y, boolInner (signVec y) (walshChi s) ∂(bscMeasure n q) = 0 := by
  obtain ⟨hc₁, hc₂⟩ := card_walshChi_eq_one_and_neg_one hs
  simp_rw [boolInner_walshChi_eq_sub_partialSignSum s]
  rw [integral_sub Integrable.of_finite Integrable.of_finite, integral_partialSignSum,
    integral_partialSignSum, hc₁, hc₂, sub_self]

/-- Coordinatewise bounded differences of $\mathbf{y} \mapsto \langle \mathbf{y}^{\pm},
\chi_{\mathbf{s}} \rangle$ with constant $2 / 2^n$. -/
theorem hasBoundedDifferences_boolInner_walshChi {n : ℕ} (s : Fin n → ZMod 2) :
    HasBoundedDifferences
      (fun y : (Fin n → ZMod 2) → ZMod 2 ↦ boolInner (signVec y) (walshChi s))
      (fun _ ↦ (2 : ℝ) / (2 ^ n : ℝ)) := by
  rw [hasBoundedDifferences_iff]; intro x₀ y y' hyy'
  simp only [boolInner_def, ← mul_sub, ← Finset.sum_sub_distrib, ← sub_mul]
  rw [Finset.sum_eq_single x₀ (fun x _ hx ↦ by simp [Function.comp_apply, hyy' x hx]) (by simp),
    abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 ^ n : ℝ)), walshChi_def,
    abs_bitToSign, mul_one]
  have hle : |signVec y x₀ - signVec y' x₀| ≤ 2 :=
    (abs_sub _ _).trans (by simp [Function.comp_apply, abs_bitToSign]; norm_num)
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (by ring)

private lemma measureReal_abs_walshChi_zero_sub_le_ge {n : ℕ} (q : unitInterval) {ε : ℝ}
    (hε : 0 ≤ ε) :
    (bscMeasure n q).real
        {y | |boolInner (signVec y) (walshChi 0) - (1 - 2 * (q : ℝ))| ≤ ε} ≥
      1 - 2 * Real.exp (-(2 ^ n : ℝ) * ε ^ 2 / 2) := by
  let S := {y : (Fin n → ZMod 2) → ZMod 2 |
    |boolInner (signVec y) (walshChi 0) - (1 - 2 * (q : ℝ))| ≤ ε}
  have hcompl : (bscMeasure n q).real Sᶜ ≤ 2 * Real.exp (-(2 ^ n : ℝ) * ε ^ 2 / 2) := by
    have hsub : Sᶜ ⊆ {y | ε ≤ |boolInner (signVec y) (walshChi 0) -
        ∫ z, boolInner (signVec z) (walshChi 0) ∂(bscMeasure n q)|} := fun y hy ↦ by
      simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hy ⊢
      rw [integral_boolInner_walshChi_zero]; exact hy.le
    refine (measureReal_mono hsub).trans ?_; rw [bscMeasure_def]
    refine ((hasBoundedDifferences_boolInner_walshChi 0).measureReal_abs_sub_integral_ge_le
      _ Measurable.of_discrete hε).trans_eq ?_
    congr 2; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have : (2 ^ n : ℝ) ≠ 0 := by positivity
    field_simp
  linarith [probReal_compl_eq_one_sub (μ := bscMeasure n q) (measurableSet_binaryWord n S)]

private lemma two_pow_pred_eq_div_two {m : ℕ} (hm : 1 ≤ m) :
    (2 ^ (m - 1) : ℝ) = (2 ^ m : ℝ) / 2 := by
  have : (2 ^ m : ℝ) = 2 * (2 ^ (m - 1) : ℝ) := by rw [← pow_succ', Nat.sub_add_cancel hm]
  linarith

private lemma measureReal_abs_walshChi_ne_zero_le_ge {n : ℕ} (q : unitInterval)
    {s : Fin n → ZMod 2} (hs : s ≠ 0) {ε : ℝ} (hε : 0 ≤ ε) :
    (bscMeasure n q).real {y | |boolInner (signVec y) (walshChi s)| ≤ ε} ≥
      1 - 4 * Real.exp (-(2 ^ n : ℝ) * ε ^ 2 / 4) := by
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun hn0 ↦ hs (by subst hn0; ext i; exact i.elim0)
  have hpow := two_pow_pred_eq_div_two hn1
  let S₁ := Finset.univ.filter fun x : Fin n → ZMod 2 ↦ walshChi s x = 1
  let S₂ := Finset.univ.filter fun x : Fin n → ZMod 2 ↦ walshChi s x = -1
  obtain ⟨hc₁, hc₂⟩ := card_walshChi_eq_one_and_neg_one hs
  have hpart_tail (T : Finset (Fin n → ZMod 2)) (hcT : T.card = 2 ^ (n - 1)) :
      (bscMeasure n q).real
          {y | ε / 2 ≤ |partialSignSum T y - ∫ z, partialSignSum T z ∂(bscMeasure n q)|} ≤
        2 * Real.exp (-(2 ^ n : ℝ) * ε ^ 2 / 4) := by
    rw [bscMeasure_def]
    refine ((hasBoundedDifferences_partialSignSum T).measureReal_abs_sub_integral_ge_le
      _ Measurable.of_discrete (div_nonneg hε zero_le_two)).trans_eq ?_
    congr 2
    have hsum : (∑ x : Fin n → ZMod 2, (if x ∈ T then (2 : ℝ) / (2 ^ n : ℝ) else 0) ^ 2) =
        2 / (2 ^ n : ℝ) := by
      have hite (x : Fin n → ZMod 2) :
          (if x ∈ T then (2 : ℝ) / (2 ^ n : ℝ) else 0) ^ 2 =
            if x ∈ T then ((2 : ℝ) / (2 ^ n : ℝ)) ^ 2 else 0 := by split_ifs <;> ring
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hcT, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, hpow]
      have : (2 ^ n : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hsum]; have : (2 ^ n : ℝ) ≠ 0 := by positivity
    field_simp; ring
  have hsplit (y : (Fin n → ZMod 2) → ZMod 2) :
      boolInner (signVec y) (walshChi s) =
        (partialSignSum S₁ y - ∫ z, partialSignSum S₁ z ∂(bscMeasure n q)) -
          (partialSignSum S₂ y - ∫ z, partialSignSum S₂ z ∂(bscMeasure n q)) := by
    rw [boolInner_walshChi_eq_sub_partialSignSum s y, integral_partialSignSum,
      integral_partialSignSum, hc₁, hc₂]; ring
  let E := {y : (Fin n → ZMod 2) → ZMod 2 | |boolInner (signVec y) (walshChi s)| ≤ ε}
  have hsub : Eᶜ ⊆
      {y | ε / 2 ≤ |partialSignSum S₁ y - ∫ z, partialSignSum S₁ z ∂(bscMeasure n q)|} ∪
      {y | ε / 2 ≤ |partialSignSum S₂ y - ∫ z, partialSignSum S₂ z ∂(bscMeasure n q)|} := by
    intro y hy; by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have habs : |boolInner (signVec y) (walshChi s)| ≤ ε := by
      rw [hsplit y]; exact (abs_sub _ _).trans (by linarith [hnot.1, hnot.2])
    exact hy habs
  have hcompl : (bscMeasure n q).real Eᶜ ≤ 4 * Real.exp (-(2 ^ n : ℝ) * ε ^ 2 / 4) :=
    ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
      ((add_le_add (hpart_tail S₁ hc₁) (hpart_tail S₂ hc₂)).trans_eq (by ring))
  linarith [probReal_compl_eq_one_sub (μ := bscMeasure n q) (measurableSet_binaryWord n E)]

/-! ### 4. First-order Walsh inner-product concentration and ML decoding bounds -/

/-- For any $1$-dimensional subspace $B$ and $\varepsilon > 0$,
$|\langle \mathbf{Y}^{\pm}_{/B}, \chi_{\mathbf{0}} \rangle - (1 - 4p(1 - p))| \le \varepsilon$
holds with probability at least $1 - 2e^{-2^m \varepsilon^2 / 4}$. -/
theorem lem_decodezero {m : ℕ} (p : unitInterval) (B : kSubspaces m 1) {ε : ℝ} (hε : 0 < ε) :
    (bscMeasure m p).real
        {y | |boolInner (signVec (subspaceProj B y)) (walshChi 0) -
          (1 - 4 * (p : ℝ) * (1 - (p : ℝ)))| ≤ ε} ≥
      1 - 2 * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 4) := by
  let T := {w : (Fin (m - 1) → ZMod 2) → ZMod 2 |
    |boolInner (signVec w) (walshChi 0) - (1 - 2 * (pIterUnit p 1 : ℝ))| ≤ ε}
  have hmean : 1 - 2 * (pIterUnit p 1 : ℝ) = 1 - 4 * (p : ℝ) * (1 - (p : ℝ)) := by
    rw [coe_pIterUnit, pIter_one]; ring
  simp_rw [← hmean]; change (bscMeasure m p).real (subspaceProj B ⁻¹' T) ≥ _
  rw [← map_measureReal_apply Measurable.of_discrete (measurableSet_binaryWord _ T),
    map_subspaceProj_bscMeasure B p]
  refine (measureReal_abs_walshChi_zero_sub_le_ge (pIterUnit p 1) hε.le).trans' (le_of_eq ?_)
  rw [two_pow_pred_eq_div_two (kSubspaces_le B)]; ring_nf

/-- For any $1$-dimensional subspace $B$, $\mathbf{s} \ne \mathbf{0}$, and $\varepsilon > 0$,
$|\langle \mathbf{Y}^{\pm}_{/B}, \chi_{\mathbf{s}} \rangle| \le \varepsilon$ holds with probability
at least $1 - 4e^{-2^m \varepsilon^2 / 8}$. -/
theorem lem_decodenotzero {m : ℕ} (p : unitInterval) (B : kSubspaces m 1)
    {s : Fin (m - 1) → ZMod 2} (hs : s ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    (bscMeasure m p).real
        {y | |boolInner (signVec (subspaceProj B y)) (walshChi s)| ≤ ε} ≥
      1 - 4 * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) := by
  let T := {w : (Fin (m - 1) → ZMod 2) → ZMod 2 | |boolInner (signVec w) (walshChi s)| ≤ ε}
  change (bscMeasure m p).real (subspaceProj B ⁻¹' T) ≥ _
  rw [← map_measureReal_apply Measurable.of_discrete (measurableSet_binaryWord _ T),
    map_subspaceProj_bscMeasure B p]
  refine (measureReal_abs_walshChi_ne_zero_le_ge (pIterUnit p 1) hs hε.le).trans' (le_of_eq ?_)
  rw [two_pow_pred_eq_div_two (kSubspaces_le B)]; ring_nf

private abbrev IsWalshZeroMax {n : ℕ} (y : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ (s : Fin n → ZMod 2) (σ : ℝ), (σ = 1 ∨ σ = -1) → (s, σ) ≠ (0, 1) →
    boolInner (signVec y) (fun x ↦ σ * walshChi s x) < boolInner (signVec y) (walshChi 0)

private lemma mlDecode_eq_zero_of_walsh_max {n : ℕ} {y : (Fin n → ZMod 2) → ZMod 2}
    (h : IsWalshZeroMax y) : mlDecode n y = 0 := by
  refine mlDecode_eq_zero_of_unique ?_ fun s hs ↦ abs_lt.mpr ⟨?_, ?_⟩
  · have hneg := h 0 (-1) (Or.inr rfl) (by intro hc; norm_num at hc)
    rw [boolInner_smul_right] at hneg; linarith
  · have hneg := h s (-1) (Or.inr rfl) fun hc ↦ hs (Prod.mk.inj hc).1
    rw [boolInner_smul_right] at hneg; linarith
  · simpa [boolInner_smul_right] using h s 1 (Or.inl rfl) fun hc ↦ hs (Prod.mk.inj hc).1

/-- General Hoeffding lower bound on the probability that $(\mathbf{0}, 1)$ strictly maximizes
$\langle \mathbf{Y}^{\pm}, \sigma \chi_{\mathbf{s}} \rangle$ under `bscMeasure n q`. -/
theorem walsh_max_ge_hoeffding {n : ℕ} (q : unitInterval) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < etaBar (q : ℝ)) :
    (bscMeasure n q).real
        {y | ∀ (s : Fin n → ZMod 2) (σ : ℝ), (σ = 1 ∨ σ = -1) → (s, σ) ≠ (0, 1) →
          boolInner (signVec y) (fun x ↦ σ * walshChi s x) <
            boolInner (signVec y) (walshChi 0)} ≥
      1 - 16 * (2 ^ n : ℝ) * Real.exp (-(2 ^ n : ℝ) * ε ^ 2 / 4) := by
  let W := {y : (Fin n → ZMod 2) → ZMod 2 | IsWalshZeroMax y}
  let E₀ := {y : (Fin n → ZMod 2) → ZMod 2 |
    |boolInner (signVec y) (walshChi 0) - (1 - 2 * (q : ℝ))| ≤ ε}
  let E (s : Fin n → ZMod 2) := {y : (Fin n → ZMod 2) → ZMod 2 |
    |boolInner (signVec y) (walshChi s)| ≤ ε}
  let nz : Finset (Fin n → ZMod 2) := Finset.univ.filter (· ≠ 0)
  have hgap : ε < (1 - 2 * (q : ℝ)) - ε := by rw [etaBar_def] at hε1; linarith
  have hsub : Wᶜ ⊆ E₀ᶜ ∪ ⋃ s ∈ nz, (E s)ᶜ := by
    intro y hy; by_contra hgood
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_compl_iff, not_or, not_exists,
      not_not] at hgood
    rcases hgood with ⟨hy0, hys⟩; dsimp only [E₀, Set.mem_ofPred_eq] at hy0
    refine hy fun s σ hσ hne ↦ ?_
    have h0_lb : (1 - 2 * (q : ℝ)) - ε ≤ boolInner (signVec y) (walshChi 0) :=
      by linarith [(abs_le.mp hy0).1]
    rw [boolInner_smul_right]
    by_cases hs0 : s = 0
    · subst hs0; rcases hσ with rfl | rfl <;> [exact False.elim (hne rfl); linarith]
    · have habs : |boolInner (signVec y) (walshChi s)| ≤ ε :=
        hys s (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs0⟩)
      rcases hσ with rfl | rfl <;>
        linarith [le_abs_self (boolInner (signVec y) (walshChi s)),
          neg_le_abs (boolInner (signVec y) (walshChi s))]
  have hE₀c : (bscMeasure n q).real E₀ᶜ ≤ 2 * Real.exp (-(2 ^ n : ℝ) * ε ^ 2 / 4) := by
    have h1 := measureReal_abs_walshChi_zero_sub_le_ge (n := n) q hε0.le
    have hexp : Real.exp (-(2 ^ n : ℝ) * ε ^ 2 / 2) ≤ Real.exp (-(2 ^ n : ℝ) * ε ^ 2 / 4) :=
      Real.exp_le_exp.mpr (by linarith [show 0 ≤ (2 ^ n : ℝ) * ε ^ 2 by positivity])
    linarith [probReal_compl_eq_one_sub (μ := bscMeasure n q) (measurableSet_binaryWord n E₀)]
  have hEc (s : Fin n → ZMod 2) (hs : s ∈ nz) :
      (bscMeasure n q).real (E s)ᶜ ≤ 4 * Real.exp (-(2 ^ n : ℝ) * ε ^ 2 / 4) := by
    have h1 := measureReal_abs_walshChi_ne_zero_le_ge q (Finset.mem_filter.mp hs).2 hε0.le
    linarith [probReal_compl_eq_one_sub (μ := bscMeasure n q) (measurableSet_binaryWord n (E s))]
  have hcard_le : (nz.card : ℝ) ≤ (2 ^ n : ℝ) := by
    exact_mod_cast (Finset.card_le_univ nz).trans_eq (by simp)
  have hpow_pos : (1 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  have hWc : (bscMeasure n q).real Wᶜ ≤ 16 * (2 ^ n : ℝ) * Real.exp (-(2 ^ n : ℝ) * ε ^ 2 / 4) := by
    calc
      (bscMeasure n q).real Wᶜ ≤
          (bscMeasure n q).real E₀ᶜ + ∑ s ∈ nz, (bscMeasure n q).real (E s)ᶜ :=
        (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
          (add_le_add_right (measureReal_biUnion_finset_le nz fun s ↦ (E s)ᶜ) _))
      _ ≤ 2 * Real.exp (-(2 ^ n : ℝ) * ε ^ 2 / 4) +
            ∑ _s ∈ nz, 4 * Real.exp (-(2 ^ n : ℝ) * ε ^ 2 / 4) :=
        add_le_add hE₀c (Finset.sum_le_sum hEc)
      _ = (2 + 4 * (nz.card : ℝ)) * Real.exp (-(2 ^ n : ℝ) * ε ^ 2 / 4) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 16 * (2 ^ n : ℝ) * Real.exp (-(2 ^ n : ℝ) * ε ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
  change (bscMeasure n q).real W ≥ _
  linarith [probReal_compl_eq_one_sub (μ := bscMeasure n q) (measurableSet_binaryWord n W)]

/-- General Hoeffding lower bound on `mlDecode n y = 0` under `bscMeasure n q` for any
$0 < \varepsilon < \overline{\eta}(q)$. -/
theorem mlDecode_eq_zero_ge_hoeffding {n : ℕ} (q : unitInterval) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < etaBar (q : ℝ)) :
    (bscMeasure n q).real {y | mlDecode n y = 0} ≥
      1 - 16 * (2 ^ n : ℝ) * Real.exp (-(2 ^ n : ℝ) * ε ^ 2 / 4) :=
  (walsh_max_ge_hoeffding q hε0 hε1).trans
    (measureReal_mono fun _ hy ↦ mlDecode_eq_zero_of_walsh_max hy)

/-- Single-projection Walsh unique-maximization lower bound: for any $1$-dimensional subspace
$B$ and $0 < \varepsilon < \eta(p)$, $(\mathbf{0}, 1)$ strictly maximizes the Walsh inner product
of $\mathbf{Y}^{\pm}_{/B}$ with probability at least
$1 - 8 \cdot 2^m e^{-2^m \varepsilon^2 / 8}$. -/
theorem thm_decode1_walsh {m : ℕ} (p : unitInterval) (B : kSubspaces m 1) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < eta (p : ℝ)) :
    (bscMeasure m p).real
        {y | ∀ (s : Fin (m - 1) → ZMod 2) (σ : ℝ), (σ = 1 ∨ σ = -1) → (s, σ) ≠ (0, 1) →
          boolInner (signVec (subspaceProj B y)) (fun x ↦ σ * walshChi s x) <
            boolInner (signVec (subspaceProj B y)) (walshChi 0)} ≥
      1 - 8 * (2 ^ m : ℝ) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) := by
  let T := {w : (Fin (m - 1) → ZMod 2) → ZMod 2 | IsWalshZeroMax w}
  have hε1' : ε < etaBar (pIterUnit p 1 : ℝ) := by
    rwa [coe_pIterUnit, pIter_one, ← eta_eq_etaBar_sq]
  change (bscMeasure m p).real (subspaceProj B ⁻¹' T) ≥ _
  rw [← map_measureReal_apply Measurable.of_discrete (measurableSet_binaryWord _ T),
    map_subspaceProj_bscMeasure B p]
  refine (walsh_max_ge_hoeffding (pIterUnit p 1) hε0 hε1').trans' (le_of_eq ?_)
  rw [two_pow_pred_eq_div_two (kSubspaces_le B)]; ring_nf

/-- Single-projection ML decoding lower bound: for any $1$-dimensional subspace $B$ and
$0 < \varepsilon < \eta(p)$, `mlDecode (m - 1) (subspaceProj B y) = 0` holds with probability at
least $1 - 8 \cdot 2^m e^{-2^m \varepsilon^2 / 8}$. -/
theorem thm_decode1 {m : ℕ} (p : unitInterval) (B : kSubspaces m 1) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < eta (p : ℝ)) :
    (bscMeasure m p).real {y | mlDecode (m - 1) (subspaceProj B y) = 0} ≥
      1 - 8 * (2 ^ m : ℝ) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) :=
  (thm_decode1_walsh p B hε0 hε1).trans
    (measureReal_mono fun _ hy ↦ mlDecode_eq_zero_of_walsh_max hy)

/-- Simultaneous Walsh unique maximization across all $2^m - 1$ one-dimensional subspaces holds
with probability at least $1 - 8 \cdot 2^m (2^m - 1) e^{-2^m \varepsilon^2 / 8}$. -/
theorem prop_decode2_walsh {m : ℕ} (p : unitInterval) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < eta (p : ℝ)) :
    (bscMeasure m p).real
        {y | ∀ B : kSubspaces m 1, ∀ (s : Fin (m - 1) → ZMod 2) (σ : ℝ),
          (σ = 1 ∨ σ = -1) → (s, σ) ≠ (0, 1) →
            boolInner (signVec (subspaceProj B y)) (fun x ↦ σ * walshChi s x) <
              boolInner (signVec (subspaceProj B y)) (walshChi 0)} ≥
      1 - 8 * (2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) := by
  let _ : Fintype (kSubspaces m 1) := Fintype.ofFinite (kSubspaces m 1)
  let G (B : kSubspaces m 1) := {y : (Fin m → ZMod 2) → ZMod 2 | IsWalshZeroMax (subspaceProj B y)}
  let A := {y : (Fin m → ZMod 2) → ZMod 2 | ∀ B : kSubspaces m 1, y ∈ G B}
  have hcompl_eq : Aᶜ = ⋃ B : kSubspaces m 1, (G B)ᶜ := by ext y; simp [A]
  have hBc (B : kSubspaces m 1) :
      (bscMeasure m p).real (G B)ᶜ ≤ 8 * (2 ^ m : ℝ) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) := by
    have h1 := thm_decode1_walsh p B hε0 hε1
    linarith [probReal_compl_eq_one_sub (μ := bscMeasure m p) (measurableSet_binaryWord m (G B))]
  have hcard : (Fintype.card (kSubspaces m 1) : ℝ) = (2 ^ m : ℝ) - 1 := by
    rw [card_kSubspaces, nSubspaces_one, Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one]
  have hAc : (bscMeasure m p).real Aᶜ ≤
      8 * (2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) := by
    calc
      (bscMeasure m p).real Aᶜ ≤ ∑ B : kSubspaces m 1, (bscMeasure m p).real (G B)ᶜ := by
        rw [hcompl_eq]; exact measureReal_iUnion_fintype_le fun B ↦ (G B)ᶜ
      _ ≤ ∑ _B : kSubspaces m 1, 8 * (2 ^ m : ℝ) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) :=
        Finset.sum_le_sum fun B _ ↦ hBc B
      _ = 8 * (2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
  change (bscMeasure m p).real A ≥ _
  linarith [probReal_compl_eq_one_sub (μ := bscMeasure m p) (measurableSet_binaryWord m A)]

/-- Simultaneous ML decoding across all $2^m - 1$ one-dimensional projections: for any
$0 < \varepsilon < \eta(p)$, all $2^m - 1$ projections decode to $\mathbf{0}$ under
`mlDecode (m - 1)` with probability at least
$1 - 8 \cdot 2^m (2^m - 1) e^{-2^m \varepsilon^2 / 8}$. -/
theorem prop_decode2 {m : ℕ} (p : unitInterval) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < eta (p : ℝ)) :
    (bscMeasure m p).real
        {y | ∀ B : kSubspaces m 1, mlDecode (m - 1) (subspaceProj B y) = 0} ≥
      1 - 8 * (2 ^ m : ℝ) * ((2 ^ m : ℝ) - 1) * Real.exp (-(2 ^ m : ℝ) * ε ^ 2 / 8) :=
  (prop_decode2_walsh p hε0 hε1).trans
    (measureReal_mono fun _ hy B ↦ mlDecode_eq_zero_of_walsh_max (hy B))

/-! ### 5. Section VI higher-subspace leaf ML bounds (Hoeffding and Kearns–Saul) -/

/-- Leaf ML decoding lower bound at any leaf path `S` of depth $(r - 1) / k$ (when $k \mid r - 1$):
`mlDecode` recovers $\mathbf{0}$ on $\mathbf{Y}_{/S}$ with probability at least
$1 - 16 \cdot 2^{m - (r - 1)} \exp(-2^{m - (r - 1)} \varepsilon^2 / 4)$ for every
$0 < \varepsilon < \overline{\eta}(p^{(r - 1)})$. -/
theorem lem_decode1_higher {m r k : ℕ} (hdvd : k ∣ r - 1)
    (S : SubspacePath m k ((r - 1) / k)) (p : unitInterval) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < etaBar (pIter (p : ℝ) (r - 1))) :
    (bscMeasure m p).real
        {y | mlDecode (projDim m k ((r - 1) / k)) (iteratedProj S y) = 0} ≥
      1 - 16 * (2 ^ (m - (r - 1)) : ℝ) * Real.exp (-(2 ^ (m - (r - 1)) : ℝ) * ε ^ 2 / 4) := by
  have hk_mul : k * ((r - 1) / k) = r - 1 := Nat.mul_div_cancel' hdvd
  have hdim : projDim m k ((r - 1) / k) = m - (r - 1) := by rw [projDim_eq, hk_mul]
  let d := projDim m k ((r - 1) / k)
  let T := {w : (Fin d → ZMod 2) → ZMod 2 | mlDecode d w = 0}
  have hε1' : ε < etaBar (pIterUnit p (k * ((r - 1) / k)) : ℝ) := by rwa [coe_pIterUnit, hk_mul]
  change (bscMeasure m p).real (iteratedProj S ⁻¹' T) ≥ _
  rw [← map_measureReal_apply Measurable.of_discrete (measurableSet_binaryWord d T),
    lem_ptree_high S p]
  refine (mlDecode_eq_zero_ge_hoeffding (n := d) (pIterUnit p (k * ((r - 1) / k))) hε0 hε1').trans'
    (le_of_eq ?_)
  dsimp only [d]; rw [hdim]

/-- **Kearns–Saul / Raginsky–Sason first-order ML decoding error bound**: for $q \in (0, 1 / 2)$
and $0 < \varepsilon < \overline{\eta}(q)$, the probability that `mlDecode n` fails to output
$\mathbf{0}$ on `bscMeasure n q` is at most
$2 \cdot 2^n \exp(-\ln(\frac{1 - q}{q}) \cdot 2^n \varepsilon^2 / (4(1 - 2q)))$. -/
theorem mlDecode_ne_zero_le_raginskySason (n : ℕ) {q : unitInterval}
    (hq : (q : ℝ) ∈ Set.Ioo 0 (1 / 2)) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < etaBar (q : ℝ)) :
    (bscMeasure n q).real {y | mlDecode n y ≠ 0} ≤
      2 * (2 ^ n : ℝ) * Real.exp (-Real.log ((1 - (q : ℝ)) / (q : ℝ)) *
        (2 ^ n : ℝ) * ε ^ 2 / (4 * (1 - 2 * (q : ℝ)))) := by
  let f (s : Fin n → ZMod 2) (y : (Fin n → ZMod 2) → ZMod 2) : ℝ :=
    boolInner (signVec y) (walshChi s)
  let μs (s : Fin n → ZMod 2) : ℝ := ∫ y, f s y ∂(bscMeasure n q)
  have hsub : {y : (Fin n → ZMod 2) → ZMod 2 | mlDecode n y ≠ 0} ⊆
      ⋃ s : Fin n → ZMod 2, {y | ε < |f s y - μs s|} := by
    intro y hy; by_contra hgood
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hgood
    have hgap : ε < (1 - 2 * (q : ℝ)) - ε := by rw [etaBar_def] at hε1; linarith
    have h0 : |f 0 y - (1 - 2 * (q : ℝ))| ≤ ε := by
      simpa [μs, f, integral_boolInner_walshChi_zero] using hgood 0
    have h0_lb : (1 - 2 * (q : ℝ)) - ε ≤ f 0 y := by linarith [(abs_le.mp h0).1]
    refine hy (mlDecode_eq_zero_of_unique (by linarith) fun s hs ↦ ?_)
    have hs_le : |f s y| ≤ ε := by
      simpa [μs, f, integral_boolInner_walshChi_of_ne_zero q hs] using hgood s
    linarith
  have htail (s : Fin n → ZMod 2) :
      (bscMeasure n q).real {y | ε < |f s y - μs s|} ≤
        2 * Real.exp (-Real.log ((1 - (q : ℝ)) / (q : ℝ)) * (2 ^ n : ℝ) * ε ^ 2 /
          (4 * (1 - 2 * (q : ℝ)))) := by
    dsimp only [μs]; rw [bscMeasure_def]
    have hbd := hasBoundedDifferences_boolInner_walshChi s
    refine (hbd.measureReal_abs_sub_integral_gt_le_raginskySason
      (1 : ZMod 2) 0 hq Measurable.of_discrete hε0.le).trans_eq ?_
    congr 2
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
    have hpow : (2 ^ n : ℝ) ≠ 0 := by positivity
    have h12q : 1 - 2 * (q : ℝ) ≠ 0 := by linarith [hq.2]
    field_simp [hpow, h12q]; ring
  calc
    (bscMeasure n q).real {y | mlDecode n y ≠ 0} ≤
        ∑ s : Fin n → ZMod 2, (bscMeasure n q).real {y | ε < |f s y - μs s|} :=
      (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ _s : Fin n → ZMod 2, 2 * Real.exp (-Real.log ((1 - (q : ℝ)) / (q : ℝ)) *
          (2 ^ n : ℝ) * ε ^ 2 / (4 * (1 - 2 * (q : ℝ)))) :=
      Finset.sum_le_sum fun s _ ↦ htail s
    _ = 2 * (2 ^ n : ℝ) * Real.exp (-Real.log ((1 - (q : ℝ)) / (q : ℝ)) *
          (2 ^ n : ℝ) * ε ^ 2 / (4 * (1 - 2 * (q : ℝ)))) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
        nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]; ring

end Papers.arxiv_2412_08129

end
