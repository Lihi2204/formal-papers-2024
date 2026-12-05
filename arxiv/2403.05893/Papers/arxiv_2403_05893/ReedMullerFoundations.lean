module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreyas Jain, V. Arvind Rameshwar, Navin
   Kashyap, "Estimating the Weight Enumerators of Reed-Muller Codes via Sampling",
   arXiv:2403.05893 (v1), https://arxiv.org/abs/2403.05893v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.DivisibleCode
public import PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight
public import PaperLib.InformationTheory.Coding.ReedMuller.WeightEnumerator
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.InformationTheory.Coding.Binary.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Binary Reed–Muller Foundations, McEliece Divisibility, and Flat Sampling

This module bridges `TauCeti.reedMullerCode` over $\mathbb{F}_2$ (`ZMod 2`) to the definitions and
properties in Section II-A (`preliminaries.tex`), Section III-B (`mainresults.tex`), and Section IV
(`numerics.tex`) of Jain–Rameshwar–Kashyap (`arXiv:2403.05893v1`):

* Boolean polynomial evaluation characterization, linear independence of square-free monomial
  evaluations, exact dimension $\binom{m}{\le r} = \sum_{i=0}^r \binom{m}{i}$, and cardinality
  $2^{\binom{m}{\le r}}$.
* Euclidean dual `RM(m, m - r - 1)`, self-duality of `RM(m, (m - 1) / 2)` for odd `m ≥ 1`,
  maximality of dimension among `r ≤ (m - 1) / 2`, and weight distribution symmetry.
* McEliece weight divisibility by `2 ^ (Nat.ceilDiv m r - 1)` for `1 ≤ r ≤ m`, and double
  evenness (`4 ∣ w_H(c)`) of self-dual `RM(m, (m - 1) / 2)` for odd `m ≥ 3`.
* Minimum distance `2 ^ (m - r)`, minimum-weight flat span, and exact uniform sampling of
  minimum-weight codewords via full-rank `(m - r) × m` matrices and shifts `b ∈ 𝔽_2^m`.

## Source correspondence

* `preliminaries.tex:45-57`: `rmCode`, `rmDim`, `mem_rmCode_iff_exists_eval`, `finrank_rmCode`,
  `card_rmCode`, `euclideanDual_rmCode`, `hammingMinDist_rmCode`, `rmCode_eq_span_rmMinWeightSet`.
* `mainresults.tex:132-133, 157-159`: `FullRankAffineMatrix`, `flatSampleMap`,
  `card_fiber_flatSampleMap`, `pmf_map_flatSampleMap_uniform`.
* `numerics.tex:124, 315`: `isSelfDual_rmCode_odd`, `finrank_rmCode_le_selfDual`,
  `rmCode_weightDistribution_symm`, `isDivisible_rmCode`, `isDoublyEven_rmCode_selfDual`.

## Formalization Notes

* `numerics.tex:124`: 4-divisibility of self-dual `RM(m, (m - 1) / 2)` fails at `m = 1` (since
  `RM(1, 0)` has the all-ones codeword of weight `2`), and holds for all odd `m ≥ 3`
  (`isDoublyEven_rmCode_selfDual`). Formal counterexample in `Errata.lean`.
-/

public section

namespace Papers.arxiv_2403_05893

open Finset Matrix MvPolynomial Submodule TauCeti
open scoped BigOperators ENNReal

/-! ### 1. Reed–Muller codes, dimension, and polynomial evaluation -/

/-- The `r`-th order binary Reed–Muller code `RM(m, r)` of length `2^m`, backed by the canonical
`TauCeti.reedMullerCode (ZMod 2) (r : ℤ) m` carrier. -/
@[expose] noncomputable def rmCode (m r : ℕ) : LinearCode (ZMod 2) (Fin m → ZMod 2) :=
  reedMullerCode (ZMod 2) (r : ℤ) m

lemma rmCode_def (m r : ℕ) : rmCode m r = reedMullerCode (ZMod 2) (r : ℤ) m := rfl

/-- Canonical `Fintype` instance on codewords of `RM(m, r)`. -/
noncomputable instance instFintypeRmCode (m r : ℕ) : Fintype ↥(rmCode m r) :=
  Fintype.ofFinite _

/-- Dimension formula $\binom{m}{\le r} := \sum_{i = 0}^r \binom{m}{i}$ for `RM(m, r)`. -/
@[expose] def rmDim (m r : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (r + 1), m.choose i

lemma rmDim_def (m r : ℕ) : rmDim m r = ∑ i ∈ Finset.range (r + 1), m.choose i := rfl

@[simp] lemma rmDim_zero_right (m : ℕ) : rmDim m 0 = 1 := by
  simp [rmDim_def]

@[simp] lemma rmDim_self (m : ℕ) : rmDim m m = 2 ^ m := by
  simpa [rmDim_def] using Nat.sum_range_choose m

lemma rmDim_succ_succ (m r : ℕ) : rmDim (m + 1) (r + 1) = rmDim m (r + 1) + rmDim m r := by
  rw [rmDim_def, Finset.sum_range_succ' (fun i ↦ (m + 1).choose i) (r + 1), Nat.choose_zero_right]
  have hpas : ∑ i ∈ Finset.range (r + 1), (m + 1).choose (i + 1) =
      ∑ i ∈ Finset.range (r + 1), m.choose i + ∑ i ∈ Finset.range (r + 1), m.choose (i + 1) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.choose_succ_succ, add_comm (m.choose i)]
  have h1 : 1 + ∑ i ∈ Finset.range (r + 1), m.choose (i + 1) =
      ∑ i ∈ Finset.range (r + 2), m.choose i := by
    rw [Finset.sum_range_succ' (fun i ↦ m.choose i) (r + 1), Nat.choose_zero_right]; ring
  rw [hpas, rmDim_def, rmDim_def]; linarith

lemma rmDim_eq_self_of_le {m r : ℕ} (h : m ≤ r) : rmDim m r = 2 ^ m := by
  rw [rmDim_def]
  have hsplit := Finset.sum_range_add_sum_Ico (fun i ↦ m.choose i) (show m + 1 ≤ r + 1 by omega)
  have hzero : ∑ i ∈ Finset.Ico (m + 1) (r + 1), m.choose i = 0 :=
    Finset.sum_eq_zero fun i hi ↦
      Nat.choose_eq_zero_of_lt (Nat.lt_of_succ_le (Finset.mem_Ico.mp hi).1)
  rw [hzero, add_zero] at hsplit
  rw [← hsplit, Nat.sum_range_choose]

lemma rmDim_mono {m r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : rmDim m r₁ ≤ rmDim m r₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ Nat.zero_le _

/-- Characterization of `RM(m, r)` as evaluation vectors of polynomials `f ∈ 𝔽_2[x_1, ..., x_m]`
of total degree at most `r` (`preliminaries.tex:49-55`). -/
theorem mem_rmCode_iff_exists_eval {m r : ℕ} {c : (Fin m → ZMod 2) → ZMod 2} :
    c ∈ rmCode m r ↔ ∃ f : MvPolynomial (Fin m) (ZMod 2),
      f.totalDegree ≤ r ∧ evalFuncLinearMap (ZMod 2) m f = c := by
  refine ⟨fun hc ↦ ?_,
    fun ⟨f, hf, hfc⟩ ↦ hfc ▸ eval_mem_reedMullerCode_of_totalDegree_le (ZMod 2) hf⟩
  rw [rmCode_def, reedMullerCode_def] at hc
  refine Submodule.span_induction ?_ ⟨0, by simp, map_zero _⟩
    (fun _ _ _ _ ⟨f, hf, hfc⟩ ⟨g, hg, hgc⟩ ↦
      ⟨f + g, (MvPolynomial.totalDegree_add f g).trans (max_le hf hg), by
        rw [map_add, hfc, hgc]⟩)
    (fun a _ _ ⟨f, hf, hfc⟩ ↦
      ⟨a • f, (MvPolynomial.totalDegree_smul_le a f).trans hf, by rw [map_smul, hfc]⟩) hc
  rintro _ ⟨i, hi, rfl⟩
  rw [ZMod.card, Finset.mem_coe, mem_reducedExponentsLE_iff] at hi
  refine ⟨MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm i) 1, ?_,
    evalFuncLinearMap_monomial_one (ZMod 2) _⟩
  rw [MvPolynomial.totalDegree_monomial _ one_ne_zero, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  have hsum : (∑ j : Fin m, Finsupp.equivFunOnFinite.symm i j) = ∑ j : Fin m, i j :=
    Finset.sum_congr rfl fun j _ ↦ rfl
  rw [hsum]
  have hi2 : (∑ j : Fin m, (i j : ℤ)) ≤ r := hi.2
  rw [← Nat.cast_sum] at hi2
  exact Int.ofNat_le.mp hi2

/-- The evaluation vectors of distinct square-free monomials in `m` variables are linearly
independent over `𝔽_2` (`preliminaries.tex:57`). -/
theorem linearIndependent_rmMonomials (m r : ℕ) :
    LinearIndependent (ZMod 2) (fun e : {i // i ∈ reducedExponentsLE 2 r m} ↦
      monomialFun (ZMod 2) e.1) := by
  have hb := (reedMullerCodeBasis (ZMod 2) (r : ℤ) m).linearIndependent
  have hmap : (fun e : {i // i ∈ reducedExponentsLE 2 r m} ↦ monomialFun (ZMod 2) e.1) =
      (reedMullerCode (ZMod 2) (r : ℤ) m).subtype ∘
        (fun e : {i // i ∈ reducedExponentsLE 2 r m} ↦
          reedMullerCodeBasis (ZMod 2) (r : ℤ) m ⟨e.1, by simp [ZMod.card]⟩) := by
    ext e x
    simp [coe_reedMullerCodeBasis_apply]
  rw [hmap]
  refine (LinearMap.linearIndependent_iff (reedMullerCode (ZMod 2) (r : ℤ) m).subtype
    (Submodule.ker_subtype _)).mpr ?_
  have heq : (fun e : {i // i ∈ reducedExponentsLE 2 r m} ↦
      reedMullerCodeBasis (ZMod 2) (r : ℤ) m ⟨e.1, by simp [ZMod.card]⟩) =
      reedMullerCodeBasis (ZMod 2) (r : ℤ) m ∘
        (fun e ↦ ⟨e.1, by simp [ZMod.card]⟩) := rfl
  rw [heq]
  exact hb.comp _ fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h)

/-- Exact dimension of `RM(m, r)`: `finrank 𝔽_2 (RM(m, r)) = ∑ i ∈ range (r + 1), m.choose i`
(`preliminaries.tex:57`). -/
theorem finrank_rmCode (m r : ℕ) : Module.finrank (ZMod 2) (rmCode m r) = rmDim m r := by
  rw [rmCode_def, finrank_reedMullerCode, ZMod.card]
  have hequiv : {e : Fin m → ℕ // e ∈ (reducedExponents 2 m).filter fun i ↦ (∑ j, i j : ℤ) ≤ r} ≃
      {S : Finset (Fin m) // #S ≤ r} :=
    { toFun := fun e ↦ ⟨Finset.univ.filter (fun j ↦ e.1 j = 1), by
        have hmem := Finset.mem_filter.mp e.2
        have hred := mem_reducedExponents_iff.mp hmem.1
        have hcard : #(Finset.univ.filter (fun j : Fin m ↦ e.1 j = 1)) = ∑ j : Fin m, e.1 j := by
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj := hred j
          interval_cases h : e.1 j <;> simp
        rw [hcard]
        have hle : (∑ j : Fin m, (e.1 j : ℤ)) ≤ r := hmem.2
        rw [← Nat.cast_sum] at hle
        exact Int.ofNat_le.mp hle⟩
      invFun := fun S ↦ ⟨fun j ↦ if j ∈ S.1 then 1 else 0, by
        refine Finset.mem_filter.mpr
          ⟨mem_reducedExponents_iff.mpr fun j ↦ by split_ifs <;> omega, ?_⟩
        have hnat : (∑ j : Fin m, if j ∈ S.1 then (1 : ℕ) else 0) = #S.1 := by
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        dsimp
        rw [← Nat.cast_sum, hnat]
        exact Int.ofNat_le.mpr S.2⟩
      left_inv := fun e ↦ Subtype.ext (funext fun j ↦ by
        have hred := mem_reducedExponents_iff.mp (Finset.mem_filter.mp e.2).1 j
        dsimp
        interval_cases h : e.1 j
        · simp [h]
        · simp [h])
      right_inv := fun S ↦ Subtype.ext (by ext j; simp) }
  have hcard1 : #((reducedExponents 2 m).filter fun i ↦ (∑ j, i j : ℤ) ≤ r) =
      Fintype.card {S : Finset (Fin m) // #S ≤ r} := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr hequiv
  have hcard2 : Fintype.card {S : Finset (Fin m) // #S ≤ r} = rmDim m r := by
    have hset : (Finset.univ.filter (fun S : Finset (Fin m) ↦ #S ≤ r)) =
        (Finset.range (r + 1)).biUnion (fun i ↦ Finset.univ.powersetCard i) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun h ↦ ⟨#S, by omega, rfl⟩, fun ⟨i, hi, heq⟩ ↦ heq ▸ by omega⟩
    rw [Fintype.card_subtype, hset, Finset.card_biUnion]
    · simp_rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; rfl
    · intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]
      intro S hiS hjS; rw [Finset.mem_powersetCard] at hiS hjS; exact hij (hiS.2.symm.trans hjS.2)
  exact hcard1.trans hcard2

/-- Number of codewords in `RM(m, r)`: `|RM(m, r)| = 2 ^ rmDim m r`. -/
theorem card_rmCode (m r : ℕ) : Nat.card (rmCode m r) = 2 ^ rmDim m r := by
  have : Module.Finite (ZMod 2) ↥(rmCode m r) := Module.finite_iff_finite.mpr inferInstance
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, finrank_rmCode]

/-! ### 2. Duality, self-duality, weight symmetry, and minimum-weight span -/

/-- Euclidean dual of `RM(m, r)` is `RM(m, m - r - 1)` for `r < m` (`preliminaries.tex:57`). -/
theorem euclideanDual_rmCode {m r : ℕ} (hrm : r < m) :
    Submodule.euclideanDual (rmCode m r) = rmCode m (m - r - 1) := by
  rw [rmCode_def, rmCode_def, euclideanDual_reedMullerCode, ZMod.card]
  congr 1; simp only [Nat.cast_ofNat]; omega

/-- For odd `m ≥ 1`, `RM(m, (m - 1) / 2)` is self-dual (`numerics.tex:124`). -/
theorem isSelfDual_rmCode_odd {m : ℕ} (hm_odd : Odd m) :
    Submodule.IsSelfDual (rmCode m ((m - 1) / 2)) := by
  rw [Submodule.isSelfDual_iff, eq_comm]
  have hm_pos : 1 ≤ m := by rcases hm_odd with ⟨k, rfl⟩; omega
  have hlt : (m - 1) / 2 < m := by omega
  rw [euclideanDual_rmCode hlt]
  congr 1; rcases hm_odd with ⟨k, rfl⟩; omega

/-- Self-dual `RM(m, (m - 1) / 2)` has the largest dimension among all `RM(m, r)` with
`r ≤ (m - 1) / 2` (`numerics.tex:124`). -/
theorem finrank_rmCode_le_selfDual {m r : ℕ} (hr : r ≤ (m - 1) / 2) :
    Module.finrank (ZMod 2) (rmCode m r) ≤ Module.finrank (ZMod 2) (rmCode m ((m - 1) / 2)) := by
  rw [finrank_rmCode, finrank_rmCode]; exact rmDim_mono hr

/-- Weight distribution symmetry for binary Reed–Muller codes: `A_{m,r}(w) = A_{m,r}(2^m - w)`
(`numerics.tex:124`). -/
theorem rmCode_weightDistribution_symm (m r : ℕ) {w : ℕ} (hw : w ≤ 2 ^ m) :
    (rmCode m r : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution (2 ^ m - w) =
      (rmCode m r : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution w := by
  rw [rmCode_def, ← ReedMuller.reedMullerWeightMultiplicity_eq_weightDistribution,
    ← ReedMuller.reedMullerWeightMultiplicity_eq_weightDistribution]
  exact ReedMuller.reedMullerWeightMultiplicity_zmod_two_sub (Int.natCast_nonneg r) w hw

/-- Minimum Hamming distance of `RM(m, r)` is `2 ^ (m - r)` for `r ≤ m` (`preliminaries.tex:57`). -/
theorem hammingMinDist_rmCode {m r : ℕ} (hrm : r ≤ m) :
    Set.hammingMinDist (rmCode m r : Set ((Fin m → ZMod 2) → ZMod 2)) = 2 ^ (m - r) :=
  hammingMinDist_reedMullerCode_zmod_two hrm

/-- The set of minimum-weight codewords `Δ` of `RM(m, r)` (`preliminaries.tex:57`,
`mainresults.tex:123`). -/
@[expose] def rmMinWeightSet (m r : ℕ) : Set ((Fin m → ZMod 2) → ZMod 2) :=
  {c | c ∈ rmCode m r ∧ hammingNorm c = 2 ^ (m - r)}

lemma mem_rmMinWeightSet_iff {m r : ℕ} {c : (Fin m → ZMod 2) → ZMod 2} :
    c ∈ rmMinWeightSet m r ↔ c ∈ rmCode m r ∧ hammingNorm c = 2 ^ (m - r) := Iff.rfl

/-- Every minimum-weight codeword of `RM(m, r)` is the indicator of an `(m - r)`-dimensional
affine subspace of `𝔽_2^m` (`preliminaries.tex:57`). -/
theorem mem_rmMinWeightSet_iff_flatIndicator {m r : ℕ} (hrm : r ≤ m)
    {c : (Fin m → ZMod 2) → ZMod 2} :
    c ∈ rmMinWeightSet m r ↔ ∃ L : AffineSubspace (ZMod 2) (Fin m → ZMod 2),
      (L : Set (Fin m → ZMod 2)).Nonempty ∧ Module.finrank (ZMod 2) L.direction = m - r ∧
        c = flatIndicator (ZMod 2) (L : Set (Fin m → ZMod 2)) :=
  mem_reedMullerCode_and_hammingNorm_eq_iff hrm c

/-- Minimum-weight codewords span `RM(m, r)` for `r ≤ m` (`preliminaries.tex:57`). -/
theorem rmCode_eq_span_rmMinWeightSet {m r : ℕ} (hrm : r ≤ m) :
    rmCode m r = Submodule.span (ZMod 2) (rmMinWeightSet m r) := by
  rw [rmCode_def, reedMullerCode_eq_span_flatIndicator hrm]
  congr 1; ext c; exact (mem_rmMinWeightSet_iff_flatIndicator hrm).symm

/-- Nonemptiness of `rmMinWeightSet m r` for `r ≤ m`. -/
theorem rmMinWeightSet_nonempty {m r : ℕ} (hrm : r ≤ m) : (rmMinWeightSet m r).Nonempty := by
  let S : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.1 < r)
  have hS : #S = r := by
    rw [Finset.card_filter]
    have hsum : (∑ i : Fin m, if i.1 < r then 1 else 0) =
        ∑ i ∈ Finset.range m, if i < r then 1 else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if i < r then 1 else 0)]
    rw [hsum, ← Finset.card_filter]
    have hf : (Finset.range m).filter (fun i ↦ i < r) = Finset.range r := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hf, Finset.card_range]
  refine ⟨flatIndicator (ZMod 2) (coordZeroFlat S : Set (Fin m → ZMod 2)),
    (mem_rmMinWeightSet_iff_flatIndicator hrm).mpr
      ⟨coordZeroFlat S, coordAffineSubspace_nonempty S 0, ?_, rfl⟩⟩
  rw [finrank_direction_coordZeroFlat, hS]

/-! ### 3. Uniform random `(m - r)`-flat sampling (`alg:sample` Steps 5–6) -/

/-- Full-rank `(m - r) × m` binary matrices used in Step 5 of `alg:sample`
(`mainresults.tex:157-159`). -/
abbrev FullRankAffineMatrix (m r : ℕ) : Type :=
  {A : Matrix (Fin (m - r)) (Fin m) (ZMod 2) // A.rank = m - r}

/-- Affine flat determined by `(A, b)` in Step 6 of `alg:sample`:
`H = {z : z = x ᵥ* A + b for some x ∈ 𝔽_2^(m-r)}`. -/
noncomputable def sampleAffineFlat {m r : ℕ} (A : Matrix (Fin (m - r)) (Fin m) (ZMod 2))
    (b : Fin m → ZMod 2) : AffineSubspace (ZMod 2) (Fin m → ZMod 2) :=
  AffineSubspace.mk' b (Submodule.span (ZMod 2) (Set.range A.row))

@[simp] lemma mem_sampleAffineFlat_iff {m r : ℕ} {A : Matrix (Fin (m - r)) (Fin m) (ZMod 2)}
    {b z : Fin m → ZMod 2} :
    z ∈ sampleAffineFlat A b ↔ ∃ x : Fin (m - r) → ZMod 2, x ᵥ* A + b = z := by
  rw [sampleAffineFlat, AffineSubspace.mem_mk', vsub_eq_sub, ← range_vecMulLinear,
    LinearMap.mem_range]
  constructor
  · rintro ⟨x, hx⟩
    rw [Matrix.vecMulLinear_apply] at hx
    exact ⟨x, by rw [hx, sub_add_cancel]⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, by simp only [Matrix.vecMulLinear_apply, ← hx, add_sub_cancel_right]⟩

/-- Indicator codeword produced by Steps 5–7 of `alg:sample` (`mainresults.tex:157-159`). -/
noncomputable def flatSampleMap (m r : ℕ) :
    FullRankAffineMatrix m r × (Fin m → ZMod 2) → ((Fin m → ZMod 2) → ZMod 2) :=
  fun p ↦ flatIndicator (ZMod 2) (sampleAffineFlat p.1.1 p.2 : Set (Fin m → ZMod 2))

lemma flatSampleMap_mem_rmMinWeightSet {m r : ℕ} (hrm : r ≤ m)
    (p : FullRankAffineMatrix m r × (Fin m → ZMod 2)) :
    flatSampleMap m r p ∈ rmMinWeightSet m r := by
  refine (mem_rmMinWeightSet_iff_flatIndicator hrm).mpr
    ⟨sampleAffineFlat p.1.1 p.2, ⟨p.2, AffineSubspace.self_mem_mk' _ _⟩, ?_, rfl⟩
  rw [sampleAffineFlat, AffineSubspace.direction_mk', ← Matrix.rank_eq_finrank_span_row, p.1.2]

private lemma fullRank_rowSpan_equiv_gl {m k : ℕ} (L : Submodule (ZMod 2) (Fin m → ZMod 2))
    (hL : Module.finrank (ZMod 2) L = k) :
    Nonempty (GL (Fin k) (ZMod 2) ≃
      {A : Matrix (Fin k) (Fin m) (ZMod 2) //
        A.rank = k ∧ Submodule.span (ZMod 2) (Set.range A.row) = L}) := by
  classical
  let B₀ : Module.Basis (Fin k) (ZMod 2) L := Module.finBasisOfFinrankEq (ZMod 2) L hL
  let M₀ : Matrix (Fin k) (Fin m) (ZMod 2) := Matrix.of fun i j ↦ (B₀ i : Fin m → ZMod 2) j
  have hM₀_span : Submodule.span (ZMod 2) (Set.range M₀.row) = L := by
    apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (B₀ i).2
    · intro x hx
      have hx' : (⟨x, hx⟩ : L) ∈ Submodule.span (ZMod 2) (Set.range B₀) := by
        rw [B₀.span_eq]; trivial
      have hmap : ∀ y : L, y ∈ Submodule.span (ZMod 2) (Set.range B₀) →
          (y : Fin m → ZMod 2) ∈ Submodule.span (ZMod 2) (Set.range M₀.row) := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem z hz =>
          rcases hz with ⟨i, rfl⟩
          exact Submodule.subset_span ⟨i, rfl⟩
        | zero => exact zero_mem _
        | add _ _ _ _ ha hb => exact add_mem ha hb
        | smul a _ _ ha => exact smul_mem _ a ha
      exact hmap ⟨x, hx⟩ hx'
  have htoFun_spec (g : GL (Fin k) (ZMod 2)) :
      (g.val * M₀).rank = k ∧ Submodule.span (ZMod 2) (Set.range (g.val * M₀).row) = L := by
    have hspan : Submodule.span (ZMod 2) (Set.range (g.val * M₀).row) = L := by
      apply le_antisymm
      · rw [← hM₀_span, Submodule.span_le]; rintro _ ⟨i, rfl⟩
        rw [show (g.val * M₀).row i = ∑ j : Fin k, g.val i j • M₀.row j from by
          ext c; simp [Matrix.row_apply, Matrix.mul_apply, smul_eq_mul]]
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · rw [← hM₀_span, Submodule.span_le]; rintro _ ⟨i, rfl⟩
        have hM : M₀ = (g⁻¹).val * (g.val * M₀) := by simp [← Matrix.mul_assoc]
        have hrow_eq : M₀.row i = ∑ j : Fin k, (g⁻¹).val i j • (g.val * M₀).row j := by
          ext c
          have hm := congrFun (congrFun hM i) c
          simpa [Matrix.row_apply, Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul] using hm
        rw [hrow_eq]
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    exact ⟨by rw [Matrix.rank_eq_finrank_span_row, hspan, hL], hspan⟩
  have hinj : Function.Injective (fun g : GL (Fin k) (ZMod 2) ↦ g.val * M₀) := by
    intro g₁ g₂ h
    ext i j
    have hrow : (g₁.val * M₀).row i = (g₂.val * M₀).row i := congrArg (fun M ↦ M.row i) h
    have hlin : (∑ s : Fin k, g₁.val i s • B₀ s) = ∑ s : Fin k, g₂.val i s • B₀ s := by
      apply Subtype.ext
      ext c
      have hc := congrFun hrow c
      simp only [Matrix.row_apply, Matrix.mul_apply, M₀, Matrix.of_apply] at hc
      simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul] using hc
    have hc := congrArg (fun v ↦ B₀.repr v j) hlin
    simpa [map_sum, map_smul, Finsupp.single_apply] using hc
  have hsurj : ∀ A : {A : Matrix (Fin k) (Fin m) (ZMod 2) //
      A.rank = k ∧ Submodule.span (ZMod 2) (Set.range A.row) = L},
      ∃ g : GL (Fin k) (ZMod 2), g.val * M₀ = A.1 := by
    rintro ⟨A, hArank, hAspan⟩
    have hmem : ∀ i, A.row i ∈ L := fun i ↦ hAspan ▸ Submodule.subset_span ⟨i, rfl⟩
    let P : Matrix (Fin k) (Fin k) (ZMod 2) :=
      Matrix.of fun i j ↦ B₀.repr ⟨A.row i, hmem i⟩ j
    have hPM : P * M₀ = A := by
      ext i c
      have hcomb := B₀.sum_repr ⟨A.row i, hmem i⟩
      have hc := congrArg (fun v : L ↦ (v : Fin m → ZMod 2) c) hcomb
      simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply,
        smul_eq_mul] at hc
      simpa [P, M₀, Matrix.mul_apply, Matrix.row_apply] using hc
    have hliP : LinearIndependent (ZMod 2) P.row := by
      have hliA : LinearIndependent (ZMod 2) A.row := by
        rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
          ← Matrix.rank_eq_finrank_span_row, hArank, Fintype.card_fin]
      rw [← hPM] at hliA
      rw [Fintype.linearIndependent_iff] at hliA ⊢
      intro f hf j
      apply hliA f _ j
      ext c
      have hsum : (∑ i : Fin k, f i • (P * M₀).row i) c =
          ∑ l : Fin k, (∑ i : Fin k, f i * P i l) * M₀ l c := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, Matrix.mul_apply,
          Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]
      exact Finset.sum_eq_zero fun l _ ↦ by
        have hfl := congrFun hf l
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply,
          Pi.zero_apply] at hfl
        rw [hfl, zero_mul]
    have hPunit : IsUnit P := Matrix.linearIndependent_row_iff_isUnit.mp hliP
    exact ⟨hPunit.unit, by simp [hPM]⟩
  let f : GL (Fin k) (ZMod 2) → {A : Matrix (Fin k) (Fin m) (ZMod 2) //
      A.rank = k ∧ Submodule.span (ZMod 2) (Set.range A.row) = L} :=
    fun g ↦ ⟨g.val * M₀, htoFun_spec g⟩
  refine ⟨Equiv.ofBijective f ⟨fun _ _ h ↦ hinj (congrArg Subtype.val h), fun A ↦ ?_⟩⟩
  obtain ⟨g, hg⟩ := hsurj A
  exact ⟨g, Subtype.ext hg⟩

/-- Exact constant fiber cardinality for `flatSampleMap m r` over every minimum-weight codeword:
each `c̄ ∈ rmMinWeightSet m r` has `Fintype.card (GL (Fin (m - r)) (ZMod 2)) * 2 ^ (m - r)`
preimages `(A, b)` (`preliminaries.tex:57`, `mainresults.tex:132-133, 157-159`). -/
theorem card_fiber_flatSampleMap {m r : ℕ} (hrm : r ≤ m)
    {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ rmMinWeightSet m r) :
    Fintype.card {p : FullRankAffineMatrix m r × (Fin m → ZMod 2) // flatSampleMap m r p = c} =
      Fintype.card (GL (Fin (m - r)) (ZMod 2)) * 2 ^ (m - r) := by
  classical
  obtain ⟨L, hLne, hLdim, rfl⟩ := (mem_rmMinWeightSet_iff_flatIndicator hrm).mp hc
  obtain ⟨eA⟩ := fullRank_rowSpan_equiv_gl L.direction hLdim
  have heq : {p : FullRankAffineMatrix m r × (Fin m → ZMod 2) //
      flatSampleMap m r p = flatIndicator (ZMod 2) (L : Set (Fin m → ZMod 2))} ≃
      {A : Matrix (Fin (m - r)) (Fin m) (ZMod 2) //
        A.rank = m - r ∧ Submodule.span (ZMod 2) (Set.range A.row) = L.direction} ×
      ↥L :=
    { toFun := fun p ↦
        have hflat : sampleAffineFlat p.1.1.1 p.1.2 = L := by
          apply SetLike.coe_injective
          exact flatIndicator_injective (ZMod 2) (Fin m → ZMod 2) p.2
        ⟨⟨p.1.1.1, p.1.1.2, by
          simpa [sampleAffineFlat] using congrArg AffineSubspace.direction hflat⟩,
         ⟨p.1.2, by
           have hb : p.1.2 ∈ sampleAffineFlat p.1.1.1 p.1.2 := AffineSubspace.self_mem_mk' _ _
           rwa [hflat] at hb⟩⟩
      invFun := fun q ↦ ⟨(⟨q.1.1, q.1.2.1⟩, q.2.1), by
        dsimp [flatSampleMap, sampleAffineFlat]
        rw [q.1.2.2, AffineSubspace.mk'_eq q.2.2]⟩
      left_inv := fun ⟨⟨⟨A, hA⟩, b⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨A, hA⟩, ⟨b, hb⟩⟩ ↦ rfl }
  have hLcard : Fintype.card ↥L = 2 ^ (m - r) := by
    rw [← Nat.card_eq_fintype_card, AffineSubspace.card_eq_pow_finrank_direction hLne, hLdim,
      ZMod.card]
  rw [Fintype.card_congr heq, Fintype.card_prod, Fintype.card_congr eA.symm, hLcard]

/-- `FullRankAffineMatrix m r` is nonempty for all `m r : ℕ`, witnessed by the `(m - r) × m`
coordinate projection matrix. -/
instance instNonemptyFullRankAffineMatrix (m r : ℕ) : Nonempty (FullRankAffineMatrix m r) := by
  let A : Matrix (Fin (m - r)) (Fin m) (ZMod 2) :=
    Matrix.of fun i j ↦ if i.1 = j.1 then 1 else 0
  have hli : LinearIndependent (ZMod 2) A.row := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    have hi := congrFun hf ⟨i.1, by omega⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply, A, Matrix.of_apply,
      Pi.zero_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro k _ hki
      have hne : k.1 ≠ i.1 := fun h ↦ hki (Fin.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hrank : A.rank = m - r := by
    rw [Matrix.rank_eq_finrank_span_row, ← Set.finrank,
      ← linearIndependent_iff_card_eq_finrank_span.mp hli, Fintype.card_fin]
  exact ⟨⟨A, hrank⟩⟩

/-- Uniform probability mass function over `FullRankAffineMatrix m r × (Fin m → ZMod 2)` in
Step 5 of `alg:sample` (`mainresults.tex:157`). -/
@[expose] noncomputable def uniformAffineSamplePMF (m r : ℕ) :
    PMF (FullRankAffineMatrix m r × (Fin m → ZMod 2)) :=
  let α := FullRankAffineMatrix m r × (Fin m → ZMod 2)
  PMF.ofFintype (fun _ : α ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') (ENNReal.natCast_ne_top _)])

@[simp] lemma uniformAffineSamplePMF_apply (m r : ℕ)
    (p : FullRankAffineMatrix m r × (Fin m → ZMod 2)) :
    uniformAffineSamplePMF m r p =
      (Fintype.card (FullRankAffineMatrix m r × (Fin m → ZMod 2)) : ℝ≥0∞)⁻¹ :=
  rfl

/-- Uniform distribution property of `alg:sample` Steps 5–7: sampling `(A, b)` uniformly and
mapping via `flatSampleMap m r` assigns equal probability `1 / |Δ|` to every `c̄ ∈ Δ`
(`mainresults.tex:132-133, 157-159`). -/
theorem pmf_map_flatSampleMap_uniform {m r : ℕ} (hrm : r ≤ m)
    {c : (Fin m → ZMod 2) → ZMod 2} (hc : c ∈ rmMinWeightSet m r) :
    ((uniformAffineSamplePMF m r).map (flatSampleMap m r)) c =
      ((Nat.card (rmMinWeightSet m r) : ℕ) : ℝ≥0∞)⁻¹ := by
  classical
  let α := FullRankAffineMatrix m r × (Fin m → ZMod 2)
  let N : ℕ := Fintype.card α
  let F : ℕ := Fintype.card (GL (Fin (m - r)) (ZMod 2)) * 2 ^ (m - r)
  have hF_pos : 0 < F := Nat.mul_pos Fintype.card_pos (by positivity)
  have hcard_fib : ∀ d ∈ rmMinWeightSet m r,
      Fintype.card {p : α // flatSampleMap m r p = d} = F :=
    fun d hd ↦ card_fiber_flatSampleMap hrm hd
  have hpart : ∑ d : ↥(rmMinWeightSet m r),
      Fintype.card {p : α // flatSampleMap m r p = d.1} = N := by
    have hf : ∀ p ∈ (Finset.univ : Finset α),
        (⟨flatSampleMap m r p, flatSampleMap_mem_rmMinWeightSet hrm p⟩ :
          ↥(rmMinWeightSet m r)) ∈ Finset.univ := fun _ _ ↦ Finset.mem_univ _
    have hfw := Finset.card_eq_sum_card_fiberwise hf
    rw [Finset.card_univ] at hfw
    rw [show N = Fintype.card α from rfl, hfw]
    symm
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Fintype.card_subtype]
    congr 1; ext p; simp [Subtype.ext_iff]
  have hN : N = Fintype.card (rmMinWeightSet m r) * F := by
    rw [← hpart, Finset.sum_congr rfl (fun d _ ↦ hcard_fib d.1 d.2), Finset.sum_const,
      Finset.card_univ, smul_eq_mul]
  rw [PMF.map_apply, tsum_fintype]
  simp only [uniformAffineSamplePMF_apply]
  trans ∑ _ ∈ Finset.univ.filter (fun p : α ↦ flatSampleMap m r p = c), (N : ℝ≥0∞)⁻¹
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : flatSampleMap m r p = c
    · simp only [hp, ↓reduceIte]; rfl
    · have hne : c ≠ flatSampleMap m r p := Ne.symm hp
      simp only [hp, hne, ↓reduceIte]
  · have hcard_f : #(Finset.univ.filter (fun p : α ↦ flatSampleMap m r p = c)) = F := by
      rw [← Fintype.card_subtype]
      exact hcard_fib c hc
    have hMW_pos : 0 < Fintype.card (rmMinWeightSet m r) :=
      let ⟨c₀, hc₀⟩ := rmMinWeightSet_nonempty hrm
      Fintype.card_pos_iff.mpr ⟨⟨c₀, hc₀⟩⟩
    have hmul : ((Fintype.card (rmMinWeightSet m r) * F : ℕ) : ℝ≥0∞) =
        (Fintype.card (rmMinWeightSet m r) : ℝ≥0∞) * (F : ℝ≥0∞) := Nat.cast_mul _ _
    rw [Finset.sum_const, hcard_f, nsmul_eq_mul, Nat.card_eq_fintype_card, hN, hmul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hMW_pos.ne'))
        (Or.inl (ENNReal.natCast_ne_top _)),
      ← mul_assoc, mul_comm (F : ℝ≥0∞) _, mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hF_pos.ne') (ENNReal.natCast_ne_top _),
      mul_one]

/-! ### 4. McEliece weight divisibility (`numerics.tex:124, 315`) -/

private lemma parityBit_eq_sum_powerset {α : Type*} [DecidableEq α] (s : Finset α)
    (a : α → ℤ) (ha : ∀ i ∈ s, a i = 0 ∨ a i = 1) :
    (if (∑ i ∈ s, a i) % 2 = 0 then (0 : ℤ) else 1) =
      ∑ J ∈ s.powerset.erase ∅, (-1 : ℤ) ^ (#J - 1) * 2 ^ (#J - 1) * ∏ j ∈ J, a j := by
  have hprod :
      ∏ i ∈ s, (1 - 2 * a i) = 1 - 2 * (if (∑ i ∈ s, a i) % 2 = 0 then (0 : ℤ) else 1) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      have ha_s : ∀ j ∈ s, a j = 0 ∨ a j = 1 := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
      rw [Finset.prod_insert his, ih ha_s, Finset.sum_insert his]
      rcases ha i (Finset.mem_insert_self i s) with hi0 | hi1
      · rw [hi0]; norm_num
      · rw [hi1]; ring_nf; split_ifs <;> omega
  have hexp : ∏ i ∈ s, (1 - 2 * a i) =
      ∑ J ∈ s.powerset, (-2 : ℤ) ^ #J * ∏ j ∈ J, a j := by
    have h1 := Finset.prod_add (s := s) (f := fun i ↦ -2 * a i) (g := fun _ ↦ (1 : ℤ))
    have hsub : (fun i ↦ (1 : ℤ) - 2 * a i) = fun i ↦ (-2 * a i) + 1 := funext fun i ↦ by ring
    rw [hsub, h1]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
  rw [← Finset.add_sum_erase s.powerset (fun J ↦ (-2 : ℤ) ^ #J * ∏ j ∈ J, a j)
    (Finset.mem_powerset.mpr (Finset.empty_subset s)), Finset.card_empty, Finset.prod_empty,
    pow_zero, mul_one] at hexp
  have h2 : 2 * (if (∑ i ∈ s, a i) % 2 = 0 then (0 : ℤ) else 1) =
      ∑ J ∈ s.powerset.erase ∅, 2 * ((-1 : ℤ) ^ (#J - 1) * 2 ^ (#J - 1) * ∏ j ∈ J, a j) := by
    have heq : -(∑ J ∈ s.powerset.erase ∅, (-2 : ℤ) ^ #J * ∏ j ∈ J, a j) =
        ∑ J ∈ s.powerset.erase ∅, 2 * ((-1 : ℤ) ^ (#J - 1) * 2 ^ (#J - 1) * ∏ j ∈ J, a j) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun J hJ ↦ ?_
      have hJpos : 1 ≤ #J := Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1)
      have hsplit : (-2 : ℤ) ^ #J = (-2 : ℤ) * (-2 : ℤ) ^ (#J - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hJpos]
      rw [hsplit, show (-2 : ℤ) ^ (#J - 1) = (-1 : ℤ) ^ (#J - 1) * (2 : ℤ) ^ (#J - 1) by
        rw [← mul_pow]; norm_num]
      ring
    linarith [hprod, hexp]
  rw [← Finset.mul_sum] at h2
  exact mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0) h2

private lemma mceliece_exponent_bound {m r k u : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) (hk : 1 ≤ k)
    (hu_m : u ≤ m) (hu_kr : u ≤ k * r) :
    m ⌈/⌉ r - 1 ≤ (k - 1) + (m - u) := by
  set q := m ⌈/⌉ r - 1
  have hm_pos : 1 ≤ m := le_trans hr hrm
  have hceil_pos : 1 ≤ m ⌈/⌉ r := by
    rw [Nat.ceilDiv_eq_add_pred_div, Nat.le_div_iff_mul_le hr]; omega
  have hqr_lt : q * r < m := by
    have hq1 : q < m ⌈/⌉ r := Nat.sub_lt hceil_pos Nat.one_pos
    by_contra hnot; push Not at hnot
    have hle : m ⌈/⌉ r ≤ q := (ceilDiv_le_iff_le_mul hr).mpr (by rw [mul_comm]; exact hnot)
    omega
  by_cases hkq : q + 1 ≤ k
  · omega
  · have hk_le : k ≤ q := by omega
    have hkr_le : k * (r - 1) ≤ q * (r - 1) := Nat.mul_le_mul_right (r - 1) hk_le
    have hqr_eq : q * r = q * (r - 1) + q := by
      have : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
      calc q * r = q * ((r - 1) + 1) := by rw [← this]
        _ = q * (r - 1) + q := by ring
    have hkr_eq : k * r = k * (r - 1) + k := by
      have : r = (r - 1) + 1 := (Nat.sub_add_cancel hr).symm
      calc k * r = k * ((r - 1) + 1) := by rw [← this]
        _ = k * (r - 1) + k := by ring
    omega

/-- **McEliece weight divisibility theorem** (`[mws, Cor. 13, Chap. 15, p. 447]`, cited in
`numerics.tex:315`): for `1 ≤ r ≤ m`, every codeword of `RM(m, r)` has Hamming weight divisible by
`2 ^ (m ⌈/⌉ r - 1)`. -/
theorem isDivisible_rmCode {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    (rmCode m r).IsDivisible (2 ^ (m ⌈/⌉ r - 1)) := by
  classical
  rw [LinearCode.isDivisible_iff]
  intro c hc
  rw [rmCode_def, reedMullerCode_def, ZMod.card] at hc
  have hfin : c ∈ Submodule.span (ZMod 2)
      ((monomialFun (ZMod 2)) '' (reducedExponentsLE 2 (r : ℤ) m : Set (Fin m → ℕ))) := hc
  rw [Finsupp.mem_span_image_iff_linearCombination] at hfin
  rcases hfin with ⟨l, hl_supp, rfl⟩
  let s : Finset (Fin m → ℕ) := l.support
  have hc_eq : (Finsupp.linearCombination (ZMod 2) (monomialFun (ZMod 2))) l =
      ∑ e ∈ s, l e • monomialFun (ZMod 2) e := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
  have hz : ∀ e ∈ s, l e = 1 := fun e he ↦ by
    have hne : l e ≠ 0 := Finsupp.mem_support_iff.mp he
    have hl01 : l e = 0 ∨ l e = 1 := by
      generalize l e = v
      fin_cases v
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hl01 with h0 | h1
    · exact absurd h0 hne
    · exact h1
  have hc_sum : (Finsupp.linearCombination (ZMod 2) (monomialFun (ZMod 2))) l =
      ∑ e ∈ s, monomialFun (ZMod 2) e := by
    rw [hc_eq]; refine Finset.sum_congr rfl fun e he ↦ by rw [hz e he, one_smul]
  rw [hc_sum]
  let S_of (e : Fin m → ℕ) : Finset (Fin m) := Finset.univ.filter (fun j ↦ e j = 1)
  have he_le (e : Fin m → ℕ) (he : e ∈ s) : #(S_of e) ≤ r := by
    have hmem : e ∈ reducedExponentsLE 2 (r : ℤ) m := hl_supp (Finset.mem_coe.mpr he)
    rw [mem_reducedExponentsLE_iff] at hmem
    have hcard : #(S_of e) = ∑ j : Fin m, e j := by
      rw [Finset.card_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hj := hmem.1 j; interval_cases h : e j <;> simp
    rw [hcard]
    have hle := hmem.2
    rw [← Nat.cast_sum] at hle
    exact Int.ofNat_le.mp hle
  have hmon_eq (e : Fin m → ℕ) (he : e ∈ s) :
      monomialFun (ZMod 2) e =
        flatIndicator (ZMod 2) (coordOneFlat (S_of e) : Set (Fin m → ZMod 2)) := by
    have hmem := mem_reducedExponentsLE_iff.mp (hl_supp (Finset.mem_coe.mpr he))
    have he_ind : e = fun j ↦ if j ∈ S_of e then 1 else 0 := funext fun j ↦ by
      have hj := hmem.1 j; simp only [S_of, Finset.mem_filter, Finset.mem_univ, true_and]
      interval_cases h : e j <;> simp
    conv_lhs => rw [he_ind]
    exact monomialFun_indicator_eq_flatIndicator_coordOneFlat (S_of e)
  have hsum_eq : ∑ e ∈ s, monomialFun (ZMod 2) e =
      ∑ e ∈ s, flatIndicator (ZMod 2) (coordOneFlat (S_of e) : Set (Fin m → ZMod 2)) :=
    Finset.sum_congr rfl fun e he ↦ hmon_eq e he
  rw [hsum_eq]
  let ind (e : Fin m → ℕ) (x : Fin m → ZMod 2) : ℤ :=
    if x ∈ (coordOneFlat (S_of e) : Set (Fin m → ZMod 2)) then 1 else 0
  have hind_01 (e : Fin m → ℕ) (x : Fin m → ZMod 2) : ind e x = 0 ∨ ind e x = 1 := by
    dsimp [ind]; split_ifs <;> simp
  have hw_eq : (hammingNorm (∑ e ∈ s, flatIndicator (ZMod 2)
      (coordOneFlat (S_of e) : Set (Fin m → ZMod 2))) : ℤ) =
      ∑ x : Fin m → ZMod 2, if (∑ e ∈ s, ind e x) % 2 = 0 then (0 : ℤ) else 1 := by
    rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hz_eval : (∑ e ∈ s, flatIndicator (ZMod 2)
        (coordOneFlat (S_of e) : Set (Fin m → ZMod 2))) x =
        ((∑ e ∈ s, ind e x : ℤ) : ZMod 2) := by
      simp only [Finset.sum_apply, Int.cast_sum, ind, flatIndicator_apply]
      refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> simp
    by_cases hdiv : (2 : ℤ) ∣ ∑ e ∈ s, ind e x
    · have h0 : (∑ e ∈ s, flatIndicator (ZMod 2)
          (coordOneFlat (S_of e) : Set (Fin m → ZMod 2))) x = 0 :=
        hz_eval ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr hdiv
      have hmod : (∑ e ∈ s, ind e x) % 2 = 0 := Int.emod_eq_zero_of_dvd hdiv
      have hL : (if (∑ e ∈ s, flatIndicator (ZMod 2)
          (coordOneFlat (S_of e) : Set (Fin m → ZMod 2))) x ≠ 0 then (1 : ℕ) else 0) = 0 := by
        split_ifs with h
        · exact absurd h0 h
        · rfl
      have hR : (if (∑ e ∈ s, ind e x) % 2 = 0 then (0 : ℤ) else 1) = 0 := by simp [hmod]
      rw [hL, hR, Nat.cast_zero]
    · have hne : (∑ e ∈ s, flatIndicator (ZMod 2)
          (coordOneFlat (S_of e) : Set (Fin m → ZMod 2))) x ≠ 0 := by
        intro h0
        rw [hz_eval, ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
        exact hdiv h0
      have hmod : (∑ e ∈ s, ind e x) % 2 ≠ 0 := fun h ↦ hdiv (Int.dvd_of_emod_eq_zero h)
      have hL : (if (∑ e ∈ s, flatIndicator (ZMod 2)
          (coordOneFlat (S_of e) : Set (Fin m → ZMod 2))) x ≠ 0 then (1 : ℕ) else 0) = 1 :=
        ite_eq_left_iff.mpr fun h ↦ absurd hne h
      have hR : (if (∑ e ∈ s, ind e x) % 2 = 0 then (0 : ℤ) else 1) = 1 := by
        split_ifs with h
        · exact absurd h hmod
        · rfl
      rw [hL, hR, Nat.cast_one]
  set q := m ⌈/⌉ r - 1
  rw [← Int.ofNat_dvd, hw_eq]
  simp_rw [fun x ↦ parityBit_eq_sum_powerset s (fun e ↦ ind e x) (fun e _ ↦ hind_01 e x)]
  rw [Finset.sum_comm]
  refine Finset.dvd_sum fun J hJ ↦ ?_
  have hJ_ne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1
  have hJ_sub : J ⊆ s := Finset.mem_powerset.mp (Finset.mem_erase.mp hJ).2
  have hsum_ind : (∑ x : Fin m → ZMod 2,
      (-1 : ℤ) ^ (#J - 1) * 2 ^ (#J - 1) * ∏ e ∈ J, ind e x) =
      (-1 : ℤ) ^ (#J - 1) * 2 ^ (#J - 1) *
        ((coordOneFlat (J.biUnion S_of) : Set (Fin m → ZMod 2)).ncard : ℤ) := by
    rw [← Finset.mul_sum]; congr 1
    have hprod_ind (x : Fin m → ZMod 2) : ∏ e ∈ J, ind e x =
        if x ∈ (coordOneFlat (J.biUnion S_of) : Set (Fin m → ZMod 2)) then 1 else 0 := by
      by_cases hx : x ∈ (coordOneFlat (J.biUnion S_of) : Set (Fin m → ZMod 2))
      · simp only [hx, ↓reduceIte]
        rw [SetLike.mem_coe, mem_coordOneFlat_iff] at hx
        exact Finset.prod_eq_one fun e he ↦ by
          have hmem : x ∈ (coordOneFlat (S_of e) : Set (Fin m → ZMod 2)) :=
            SetLike.mem_coe.mpr (mem_coordOneFlat_iff.mpr fun j hj ↦
              hx j (Finset.mem_biUnion.mpr ⟨e, he, hj⟩))
          simp only [ind, ite_eq_left_iff]
          exact fun h ↦ absurd hmem h
      · simp only [hx, ↓reduceIte]
        rw [SetLike.mem_coe, mem_coordOneFlat_iff] at hx; push Not at hx
        rcases hx with ⟨j, hj, hxj⟩
        rcases Finset.mem_biUnion.mp hj with ⟨e, heJ, hje⟩
        exact Finset.prod_eq_zero heJ (by
          have hnmem : x ∉ (coordOneFlat (S_of e) : Set (Fin m → ZMod 2)) := fun h ↦
            hxj (mem_coordOneFlat_iff.mp (SetLike.mem_coe.mp h) j hje)
          simp only [ind, ite_eq_right_iff]
          exact fun h ↦ absurd h hnmem)
    simp_rw [hprod_ind]
    have hncard : (coordOneFlat (J.biUnion S_of) : Set (Fin m → ZMod 2)).ncard =
        ∑ x : Fin m → ZMod 2,
          if x ∈ (coordOneFlat (J.biUnion S_of) : Set (Fin m → ZMod 2)) then 1 else 0 := by
      rw [Set.ncard_eq_toFinset_card', Finset.sum_ite, Finset.sum_const_zero, add_zero,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1; ext x; simp
    rw [hncard, Nat.cast_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  rw [hsum_ind]
  have hncard_val : (coordOneFlat (J.biUnion S_of) : Set (Fin m → ZMod 2)).ncard =
      2 ^ (m - #(J.biUnion S_of)) := by
    rw [coordOneFlat_def, ncard_affineSubspace_eq_pow_finrank_direction
      (coordAffineSubspace_nonempty _ 1), ← coordOneFlat_def, finrank_direction_coordOneFlat]
  rw [hncard_val, Nat.cast_pow, Nat.cast_ofNat]
  have hunion_le_m : #(J.biUnion S_of) ≤ m :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have hunion_le_kr : #(J.biUnion S_of) ≤ #J * r :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun e he ↦ he_le e (hJ_sub he)).trans_eq (by
      simp [Finset.sum_const, smul_eq_mul]))
  have hexp_le : q ≤ (#J - 1) + (m - #(J.biUnion S_of)) :=
    mceliece_exponent_bound hr hrm (Finset.card_pos.mpr hJ_ne) hunion_le_m hunion_le_kr
  have hdvd : (2 : ℤ) ^ q ∣ 2 ^ (#J - 1) * 2 ^ (m - #(J.biUnion S_of)) := by
    rw [← pow_add]; exact pow_dvd_pow 2 hexp_le
  rcases hdvd with ⟨t, ht⟩
  refine ⟨(-1 : ℤ) ^ (#J - 1) * t, ?_⟩
  calc (-1 : ℤ) ^ (#J - 1) * 2 ^ (#J - 1) * 2 ^ (m - #(J.biUnion S_of))
      = (-1 : ℤ) ^ (#J - 1) * (2 ^ (#J - 1) * 2 ^ (m - #(J.biUnion S_of))) := by ring
    _ = (-1 : ℤ) ^ (#J - 1) * (2 ^ q * t) := by rw [ht]
    _ = (2 ^ q : ℕ) * ((-1 : ℤ) ^ (#J - 1) * t) := by push_cast; ring

/-- For odd `m ≥ 3`, the self-dual Reed–Muller code `RM(m, (m - 1) / 2)` is doubly even, i.e.,
every codeword has Hamming weight divisible by `4` (`numerics.tex:124`). -/
theorem isDoublyEven_rmCode_selfDual {m : ℕ} (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    BinaryCode.IsDoublyEven (rmCode m ((m - 1) / 2)) := by
  rw [← LinearCode.isDivisible_four_iff_isDoublyEven]
  have hr1 : 1 ≤ (m - 1) / 2 := by omega
  have hrm : (m - 1) / 2 ≤ m := by omega
  have hdiv := isDivisible_rmCode hr1 hrm
  have hceil : m ⌈/⌉ ((m - 1) / 2) = 3 := by
    rcases hm_odd with ⟨k, rfl⟩
    have hk : 1 ≤ k := by omega
    rw [show (2 * k + 1 - 1) / 2 = k by omega, Nat.ceilDiv_eq_add_pred_div]
    rw [show 2 * k + 1 + k - 1 = 3 * k by omega, Nat.mul_div_left 3 hk]
  rw [hceil] at hdiv
  simpa using hdiv

end Papers.arxiv_2403_05893
