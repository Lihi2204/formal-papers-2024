module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahir Bilen Can, "MDS Stabilizer Poset
   Codes", arXiv:2410.20993 (v1), https://arxiv.org/abs/2410.20993v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.PosetCode
public import PaperLib.InformationTheory.Coding.ReedSolomon
public import PaperLib.InformationTheory.Quantum.QuadraticExtension

import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FinCases

/-!
# Classical, Poset-Metric, Additive, and Subfield-Linear Poset Codes

This module formalizes under standard Lean axioms the classical coding preliminaries, poset
metrics, additive poset codes, and subfield-linear Singleton bounds from Sections 2.1, 2.3, 3,
and 7 of Mahir Bilen Can, *"MDS Stabilizer Poset Codes"* (`arXiv:2410.20993v1`).

## Main declarations

* **Classical codes & Reed–Solomon evaluation codes (§2.1)**:
  * `Papers.arxiv_2410_20993.singleton_bound_classical`: nonlinear Singleton bound for nonempty
    codes over finite fields.
  * `Papers.arxiv_2410_20993.reedSolomonUnitsEval`,
    `Papers.arxiv_2410_20993.reedSolomonUnitsEval_injective`,
    `Papers.arxiv_2410_20993.reedSolomonUnitsCode`,
    `Papers.arxiv_2410_20993.finrank_reedSolomonUnitsCode`,
    `Papers.arxiv_2410_20993.hammingMinDist_reedSolomonUnitsCode`,
    `Papers.arxiv_2410_20993.isMDS_reedSolomonUnitsCode`,
    `Papers.arxiv_2410_20993.reedSolomonUnitsCode_zero_not_isMDS`,
    `Papers.arxiv_2410_20993.reedSolomonUnitsCode_zmod_three_discrepancy`: Reed–Solomon codes
    evaluated on `Fˣ` of length `Fintype.card F - 1`, their exact dimension `k`, minimum Hamming
    distance `Fintype.card F - k`, MDS optimality for `1 ≤ k ≤ Fintype.card F - 1` (and failure
    at `k = 0`), and the explicit `ZMod 3` witness repairing the `q - k + 1` slip in the source.
* **Poset metrics, lower-set balls, and `q`-dimension (§2.3)**:
  * `Papers.arxiv_2410_20993.figure1DivisorValue`, `Papers.arxiv_2410_20993.figure1Poset`,
    `Papers.arxiv_2410_20993.figure1WitnessWord`,
    `Papers.arxiv_2410_20993.posetSupport_figure1WitnessWord`,
    `Papers.arxiv_2410_20993.posetWeight_figure1WitnessWord`: the divisibility poset on
    `{1, 2, 3, 4, 6, 8, 12, 24}` and its support ideal `{0, 1, 2, 3, 4, 5}` of weight `6`.
  * `Papers.arxiv_2410_20993.posetDist_antichain_eq_hammingDist`,
    `Papers.arxiv_2410_20993.hyun_kim_singleton_bound`: antichain reduction to Hamming
    distance and the Hyun–Kim–Singleton bound.
  * `Papers.arxiv_2410_20993.qDim`, `Papers.arxiv_2410_20993.qDim_linearCode_eq_finrank`,
    `Papers.arxiv_2410_20993.qDim_isMDSPosetCode_eq`,
    `Papers.arxiv_2410_20993.qDim_isMDSPosetCode_eq_of_nontrivial`,
    `Papers.arxiv_2410_20993.nonlinearMDSWitnessCode`,
    `Papers.arxiv_2410_20993.nonlinearMDSPosetCode_witness`: `q`-dimension, integrality for
    linear and MDS poset codes, and an explicit 3-word nonlinear MDS poset code over `ZMod 3`.
  * `Papers.arxiv_2410_20993.idealBall_subspace_finrank`,
    `Papers.arxiv_2410_20993.idealBall_eq_coset`,
    `Papers.arxiv_2410_20993.idealBall_eq_or_disjoint`,
    `Papers.arxiv_2410_20993.idealBall_eq_iff`,
    `Papers.arxiv_2410_20993.univ_eq_iUnion_idealBall`,
    `Papers.arxiv_2410_20993.pairwiseDisjoint_idealBall`: structural properties of `I`-balls.
* **Additive poset codes, isometry, pureness, and quotient-complement invariance (§3)**:
  * `Papers.arxiv_2410_20993.symplecticPosetWeight_subadditive`,
    `Papers.arxiv_2410_20993.symplecticToQuadratic_isometry`,
    `Papers.arxiv_2410_20993.symplecticToQuadratic_weight`: subadditivity of symplectic poset
    weight and the `{1, γ}` coordinate isometry between `(J → F) × (J → F)` and `J → E`.
  * `Papers.arxiv_2410_20993.additive_mds_posetCode_iff_logb`,
    `Papers.arxiv_2410_20993.additive_mds_posetCode_iff_nat`,
    `Papers.arxiv_2410_20993.additive_mds_posetCode_iff_qDim`: Hyun–Kim characterization of
    additive MDS poset codes via integrality of `q`-dimension and `I`-perfection.
  * `Papers.arxiv_2410_20993.IsTraceAlternatingPosetPure`,
    `Papers.arxiv_2410_20993.IsSymplecticPosetPure`,
    `Papers.arxiv_2410_20993.isTraceAlternatingPosetPure_iff_isSymplecticPosetPure`,
    `Papers.arxiv_2410_20993.quotient_compl_posetMinDist_eq`: `P`-pureness and `ΔP`-pureness,
    their equivalence under the quadratic-extension isometry, and minimum poset distance
    invariance on `D \ C` when `2 < Nat.card (D ⧸ C.addSubgroupOf D)`.
* **Subfield-linear Singleton bounds (§7)**:
  * `Papers.arxiv_2410_20993.posetMinDist_le_ceil_subfield_linear`,
    `Papers.arxiv_2410_20993.posetMinDist_le_ceil_subfield_linear_nat`,
    `Papers.arxiv_2410_20993.hammingMinDist_le_ceil_subfield_linear`,
    `Papers.arxiv_2410_20993.hammingMinDist_le_ceil_subfield_linear_nat`,
    `Papers.arxiv_2410_20993.symplecticPosetMinDist_le_ceil_linear`,
    `Papers.arxiv_2410_20993.symplecticPosetMinDist_le_ceil_linear_nat`: ceiling Singleton
    bounds for `F`-linear codes in `J → E` (poset and Hamming metrics) and in
    `(J → F) × (J → F)` (symplectic poset metric).

## Source correspondence

* `smds.tex` (`arXiv:2410.20993v1`):
  * Section 2.1 (lines 294–334): Singleton bound (`singleton_bound_classical`) and Reed–Solomon
    evaluation code over `Fˣ` (`reedSolomonUnitsCode`, `finrank_reedSolomonUnitsCode`,
    `hammingMinDist_reedSolomonUnitsCode`, `isMDS_reedSolomonUnitsCode`).
  * Section 2.3 (lines 452–612): Figure 1 (Example 2.6), antichain Hamming
    reduction (Example 2.8), Lemma 2.1, Definition 2.10, Remark 2.11, Definition 2.12, and
    Lemma 2.2.
  * Section 3 (lines 663–844): symplectic weight subadditivity (Lemma 3.1), Lemma 3.2,
    Theorem 3.3, Definition 3.3, Remark 3.4 (part 1), and Lemma 3.4.
  * Section 7 (lines 1117–1151): Proposition 7.2 (parts 1 and 2) and
    Corollary 7.1.

## Formalization Notes

* In Section 2.1 (Example 2.2, lines 324–334), the Reed–Solomon code `RS_k` evaluated on the
  `q - 1` nonzero elements `F_qˣ` has block length `n = q - 1` and dimension `k` (for
  `0 ≤ k ≤ q - 1`): for `1 ≤ k ≤ q - 1`, its true minimum Hamming distance is
  `(q - 1) - k + 1 = q - k` rather than `q - k + 1`, and at `k = 0` it equals `⊥` and is not MDS
  (see `hammingMinDist_reedSolomonUnitsCode`, `reedSolomonUnitsCode_zero_not_isMDS`, and the
  `ZMod 3` witness `reedSolomonUnitsCode_zmod_three_discrepancy`).
-/

public section

open scoped Pointwise
open PaperLib

namespace Papers.arxiv_2410_20993

/-! ### Section 2.1: Classical Codes, Singleton Bound, and Reed–Solomon Evaluation Codes -/

section ClassicalCodes

/-- **Classical Singleton bound**: any nonempty code `C : Set (ι → F)` over a finite field `F`
satisfies `Nat.card C ≤ (Nat.card F) ^ (Fintype.card ι - Set.hammingMinDist C + 1)`. -/
theorem singleton_bound_classical {ι F : Type*} [Fintype ι] [Field F] [Finite F]
    [DecidableEq F] {C : Set (ι → F)} (hC : C.Nonempty) :
    Nat.card C ≤ (Nat.card F) ^ (Fintype.card ι - Set.hammingMinDist C + 1) := by
  let _ := Fintype.ofFinite F
  rw [@Nat.card_eq_fintype_card F]
  by_cases hnt : C.Nontrivial
  · exact Set.natCard_le_pow_card_sub_hammingMinDist_add_one hnt
  · obtain ⟨u, hu⟩ := hC
    have hC_eq : C = {u} :=
      Set.ext fun v ↦ ⟨fun hv ↦ by_contra fun hvu ↦ hnt ⟨v, hv, u, hu, hvu⟩, fun h ↦ h ▸ hu⟩
    rw [hC_eq, Nat.card_unique]
    exact Nat.one_le_pow _ _ Fintype.card_pos

/-- Evaluation locus `Fˣ → F` embedding the multiplicative group `Fˣ` into `F`. -/
@[expose, nolint defsWithUnderscore]
def reedSolomonUnitsEval (F : Type*) [Field F] : Fˣ → F := fun u ↦ (u : F)

/-- Definitional equation for `reedSolomonUnitsEval`. -/
theorem reedSolomonUnitsEval_def (F : Type*) [Field F] :
    reedSolomonUnitsEval F = fun u : Fˣ ↦ (u : F) := rfl

/-- Pointwise evaluation of `reedSolomonUnitsEval`. -/
@[simp, grind =]
theorem reedSolomonUnitsEval_apply (F : Type*) [Field F] (u : Fˣ) :
    reedSolomonUnitsEval F u = (u : F) := rfl

/-- The evaluation locus `reedSolomonUnitsEval F : Fˣ → F` is injective. -/
theorem reedSolomonUnitsEval_injective (F : Type*) [Field F] :
    Function.Injective (reedSolomonUnitsEval F) := Units.val_injective

/-- The Reed–Solomon evaluation code of order `k` over the multiplicative group `Fˣ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def reedSolomonUnitsCode (F : Type*) [Field F] (k : ℕ) :
    TauCeti.LinearCode F Fˣ :=
  TauCeti.reedSolomonCode (reedSolomonUnitsEval F) k

/-- Definitional equation for `reedSolomonUnitsCode`. -/
theorem reedSolomonUnitsCode_def (F : Type*) [Field F] (k : ℕ) :
    reedSolomonUnitsCode F k = TauCeti.reedSolomonCode (reedSolomonUnitsEval F) k := rfl

/-- Membership characterization of `reedSolomonUnitsCode F k`. -/
@[simp, grind =]
theorem mem_reedSolomonUnitsCode {F : Type*} [Field F] {k : ℕ} {x : Fˣ → F} :
    x ∈ reedSolomonUnitsCode F k ↔
      ∃ f : Polynomial F, f ∈ Polynomial.degreeLT F k ∧ ∀ u : Fˣ, f.eval (u : F) = x u := by
  simp [reedSolomonUnitsCode_def, TauCeti.mem_reedSolomonCode]

/-- For `k ≤ Fintype.card F - 1`, `reedSolomonUnitsCode F k` has `F`-dimension `k`. -/
@[simp]
theorem finrank_reedSolomonUnitsCode {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hk : k ≤ Fintype.card F - 1) :
    Module.finrank F (reedSolomonUnitsCode F k) = k := by
  classical
  rw [reedSolomonUnitsCode_def]
  exact TauCeti.finrank_reedSolomonCode (reedSolomonUnitsEval_injective F)
    (by simpa [Fintype.card_units] using hk)

/-- For `1 ≤ k` and `k ≤ Fintype.card F - 1`, the minimum Hamming distance of
`reedSolomonUnitsCode F k` is `Fintype.card F - k` (repairing the `q - k + 1` slip in the
source). -/
@[simp]
theorem hammingMinDist_reedSolomonUnitsCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card F - 1) :
    Set.hammingMinDist (reedSolomonUnitsCode F k : Set (Fˣ → F)) = Fintype.card F - k := by
  rw [reedSolomonUnitsCode_def,
    TauCeti.hammingMinDist_reedSolomonCode (reedSolomonUnitsEval_injective F) hk1
      (by simpa [Fintype.card_units] using hk),
    Fintype.card_units]
  omega

/-- For `1 ≤ k` and `k ≤ Fintype.card F - 1`, `reedSolomonUnitsCode F k` is an MDS linear
code. -/
theorem isMDS_reedSolomonUnitsCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ Fintype.card F - 1) :
    TauCeti.IsMDS (reedSolomonUnitsCode F k) := by
  rw [reedSolomonUnitsCode_def]
  exact TauCeti.isMDS_reedSolomonCode (reedSolomonUnitsEval_injective F) hk1
    (by simpa [Fintype.card_units] using hk)

/-- For `k = 0`, `reedSolomonUnitsCode F 0` is the zero subspace `⊥`, which is not MDS. -/
theorem reedSolomonUnitsCode_zero_not_isMDS (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    reedSolomonUnitsCode F 0 = ⊥ ∧ ¬ TauCeti.IsMDS (reedSolomonUnitsCode F 0) := by
  rw [reedSolomonUnitsCode_def, TauCeti.reedSolomonCode_zero]
  exact ⟨rfl, TauCeti.not_isMDS_bot⟩

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Explicit `ZMod 3` (`q = 3`, `k = 1`) discrepancy witness: `reedSolomonUnitsCode (ZMod 3) 1`
has minimum Hamming distance `2`, whereas `Fintype.card (ZMod 3) - 1 + 1 = 3`. -/
theorem reedSolomonUnitsCode_zmod_three_discrepancy :
    Set.hammingMinDist (reedSolomonUnitsCode (ZMod 3) 1 : Set ((ZMod 3)ˣ → ZMod 3)) = 2 ∧
      Set.hammingMinDist (reedSolomonUnitsCode (ZMod 3) 1 : Set ((ZMod 3)ˣ → ZMod 3)) ≠
        Fintype.card (ZMod 3) - 1 + 1 := by
  have hdist : Set.hammingMinDist
      (reedSolomonUnitsCode (ZMod 3) 1 : Set ((ZMod 3)ˣ → ZMod 3)) = 2 := by
    rw [hammingMinDist_reedSolomonUnitsCode (F := ZMod 3) le_rfl (by decide), ZMod.card 3]
  refine ⟨hdist, ?_⟩
  rw [hdist, ZMod.card 3]
  decide

end ClassicalCodes

/-! ### Section 2.3: Poset Metrics, Lower-Set Balls, and `q`-Dimension -/

section PosetMetrics

/-- Divisor labels `![1, 2, 3, 4, 6, 8, 12, 24]` defining a divisibility partial order on `Fin 8`.
-/
@[expose, nolint defsWithUnderscore]
def figure1DivisorValue : Fin 8 → ℕ := ![1, 2, 3, 4, 6, 8, 12, 24]

/-- Definitional equation for `figure1DivisorValue`. -/
theorem figure1DivisorValue_def :
    figure1DivisorValue = ![1, 2, 3, 4, 6, 8, 12, 24] := rfl

/-- The divisibility partial order on `Fin 8` induced by `figure1DivisorValue`. -/
@[expose, instance_reducible, nolint defsWithUnderscore]
def figure1Poset : PartialOrder (Fin 8) where
  le i j := figure1DivisorValue i ∣ figure1DivisorValue j
  lt i j := figure1DivisorValue i ∣ figure1DivisorValue j ∧
    ¬ figure1DivisorValue j ∣ figure1DivisorValue i
  le_refl _ := dvd_rfl
  le_trans _ _ _ := dvd_trans
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm := by decide

/-- Order characterization in `figure1Poset`: `i ≤ j` iff `figure1DivisorValue i` divides
`figure1DivisorValue j`. -/
@[simp, grind =]
theorem figure1Poset_le_iff (i j : Fin 8) :
    figure1Poset.le i j ↔ figure1DivisorValue i ∣ figure1DivisorValue j := Iff.rfl

/-- Word `![0, 0, 0, 0, 1, 1, 0, 0]` on `Fin 8` over `F` supported on indices `{4, 5}`
(corresponding to `{5, 6}` in 1-based indexing). -/
@[expose, nolint defsWithUnderscore]
def figure1WitnessWord (F : Type*) [Zero F] [One F] : Fin 8 → F := ![0, 0, 0, 0, 1, 1, 0, 0]

/-- Definitional equation for `figure1WitnessWord`. -/
theorem figure1WitnessWord_def (F : Type*) [Zero F] [One F] :
    figure1WitnessWord F = ![0, 0, 0, 0, 1, 1, 0, 0] := rfl

/-- Under `figure1Poset`, when `(1 : F) ≠ 0`, the support ideal of `figure1WitnessWord F` is
`{0, 1, 2, 3, 4, 5}` (corresponding to `{1, 2, 3, 4, 5, 6}` in 1-based indexing). -/
theorem posetSupport_figure1WitnessWord (F : Type*) [Zero F] [One F] [NeZero (1 : F)] :
    (PosetCode.posetSupport figure1Poset (figure1WitnessWord F) : Set (Fin 8)) =
      {0, 1, 2, 3, 4, 5} := by
  ext i
  rw [SetLike.mem_coe, PosetCode.mem_posetSupport_iff]
  simp only [figure1Poset_le_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  have h1 : (1 : F) ≠ 0 := NeZero.ne (1 : F)
  constructor
  · rintro ⟨j, hj, hij⟩
    fin_cases j <;> simp [figure1WitnessWord_def] at hj
    · revert hij; fin_cases i <;> decide
    · revert hij; fin_cases i <;> decide
  · intro hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨4, by simp [figure1WitnessWord_def, h1], by decide⟩
    · exact ⟨4, by simp [figure1WitnessWord_def, h1], by decide⟩
    · exact ⟨4, by simp [figure1WitnessWord_def, h1], by decide⟩
    · exact ⟨5, by simp [figure1WitnessWord_def, h1], by decide⟩
    · exact ⟨4, by simp [figure1WitnessWord_def, h1], by decide⟩
    · exact ⟨5, by simp [figure1WitnessWord_def, h1], by decide⟩

/-- Under `figure1Poset`, when `(1 : F) ≠ 0`, the poset weight of `figure1WitnessWord F` is `6`.
-/
theorem posetWeight_figure1WitnessWord (F : Type*) [Zero F] [One F] [NeZero (1 : F)] :
    PosetCode.posetWeight figure1Poset (figure1WitnessWord F) = 6 := by
  rw [PosetCode.posetWeight_def]
  change Nat.card (PosetCode.posetSupport figure1Poset (figure1WitnessWord F) : Set (Fin 8)) = 6
  rw [posetSupport_figure1WitnessWord]
  have hset : ({0, 1, 2, 3, 4, 5} : Set (Fin 8)) =
      (({0, 1, 2, 3, 4, 5} : Finset (Fin 8)) : Set (Fin 8)) := by
    ext x; simp
  rw [Nat.card_coe_set_eq, hset, Set.ncard_coe_finset]
  decide

/-- Under the antichain order `PosetCode.discreteOrder ι`, poset distance coincides with Hamming
distance. -/
theorem posetDist_antichain_eq_hammingDist {ι A : Type*} [Fintype ι] [AddCommGroup A]
    [DecidableEq A] (u v : ι → A) :
    PosetCode.posetDist (PosetCode.discreteOrder ι) u v = hammingDist u v :=
  PosetCode.posetDist_discreteOrder u v

/-- **Hyun–Kim–Singleton bound**: for any nonempty poset code `C : Set (ι → F)` over a finite
field `F`, `Nat.card C ≤ (Nat.card F) ^ (Fintype.card ι - PosetCode.posetMinDist P C + 1)`. -/
theorem hyun_kim_singleton_bound {ι F : Type*} (P : PartialOrder ι) [Fintype ι]
    [Field F] [Finite F] {C : Set (ι → F)} (hC : C.Nonempty) :
    Nat.card C ≤ (Nat.card F) ^ (Fintype.card ι - PosetCode.posetMinDist P C + 1) :=
  PosetCode.natCard_le_pow_sub_posetMinDist_add_one P hC

/-- The `q`-dimension `Real.logb (Nat.card F) (Nat.card C)` of a code `C : Set α` over a
finite field `F`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def qDim (F : Type*) {α : Type*} (C : Set α) : ℝ :=
  Real.logb (Nat.card F) (Nat.card C)

/-- Definitional equation for `qDim`. -/
theorem qDim_def (F : Type*) {α : Type*} (C : Set α) :
    qDim F C = Real.logb (Nat.card F) (Nat.card C) := rfl

/-- For a linear code `C : TauCeti.LinearCode F ι` over a finite field `F`, its `q`-dimension
equals its `F`-vector space dimension `Module.finrank F C`. -/
theorem qDim_linearCode_eq_finrank {ι F : Type*} [Finite ι] [Field F] [Finite F]
    (C : TauCeti.LinearCode F ι) :
    qDim F (C : Set (ι → F)) = Module.finrank F C := by
  let _ := Fintype.ofFinite F
  let _ := Fintype.ofFinite C
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by
    exact_mod_cast (Finite.one_lt_card_iff_nontrivial.mpr inferInstance : 1 < Nat.card F)
  have hcard : Nat.card (C : Set (ι → F)) = (Nat.card F) ^ Module.finrank F C := by
    change Nat.card C = (Nat.card F) ^ Module.finrank F C
    rw [@Nat.card_eq_fintype_card C, @Nat.card_eq_fintype_card F,
      Module.card_eq_pow_finrank (K := F) (V := C)]
  rw [qDim_def, hcard, Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hq, mul_one]

/-- For any MDS poset code `C : Set (ι → F)` over a finite field `F`, its `q`-dimension is
the integer `Fintype.card ι + 1 - PosetCode.posetMinDist P C`. -/
theorem qDim_isMDSPosetCode_eq {ι F : Type*} (P : PartialOrder ι) [Fintype ι]
    [Field F] [Finite F] {C : Set (ι → F)} (hMDS : PosetCode.IsMDSPosetCode ι P F C) :
    qDim F C = ((Fintype.card ι + 1 - PosetCode.posetMinDist P C : ℕ) : ℝ) := by
  have hq : (1 : ℝ) < (Nat.card F : ℝ) := by
    exact_mod_cast (Finite.one_lt_card_iff_nontrivial.mpr inferInstance : 1 < Nat.card F)
  rw [qDim_def, hMDS.2, Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hq, mul_one]

/-- For any nontrivial MDS poset code `C : Set (ι → F)` over a finite field `F`, its
`q`-dimension equals `Fintype.card ι - PosetCode.posetMinDist P C + 1`. -/
theorem qDim_isMDSPosetCode_eq_of_nontrivial {ι F : Type*} (P : PartialOrder ι) [Fintype ι]
    [Field F] [Finite F] {C : Set (ι → F)} (hC : C.Nontrivial)
    (hMDS : PosetCode.IsMDSPosetCode ι P F C) :
    qDim F C = ((Fintype.card ι - PosetCode.posetMinDist P C + 1 : ℕ) : ℝ) := by
  have hle := PosetCode.posetMinDist_le_card_of_nontrivial P hC
  rw [qDim_isMDSPosetCode_eq P hMDS]
  congr 1
  omega

/-- Explicit 3-word nonlinear code `{![1, 0], ![0, 1], ![2, 2]}` in `Fin 2 → ZMod 3`. -/
@[expose, nolint defsWithUnderscore]
def nonlinearMDSWitnessCode : Set (Fin 2 → ZMod 3) := {![1, 0], ![0, 1], ![2, 2]}

/-- Definitional equation for `nonlinearMDSWitnessCode`. -/
theorem nonlinearMDSWitnessCode_def :
    nonlinearMDSWitnessCode = {![1, 0], ![0, 1], ![2, 2]} := rfl

/-- Witness of a nonlinear MDS poset code with `3` codewords in `Fin 2 → ZMod 3`: it does not
contain `0` (hence is neither additive nor `ZMod 3`-linear), yet is an MDS poset code with
`posetMinDist = 2` and `qDim = 1`. -/
theorem nonlinearMDSPosetCode_witness :
    Nat.card nonlinearMDSWitnessCode = 3 ∧
      (0 : Fin 2 → ZMod 3) ∉ nonlinearMDSWitnessCode ∧
      (¬ ∃ V : Submodule (ZMod 3) (Fin 2 → ZMod 3),
        (V : Set (Fin 2 → ZMod 3)) = nonlinearMDSWitnessCode) ∧
      PosetCode.IsMDSPosetCode (Fin 2) (inferInstance : PartialOrder (Fin 2)) (ZMod 3)
        nonlinearMDSWitnessCode ∧
      qDim (ZMod 3) nonlinearMDSWitnessCode = 1 := by
  let P : PartialOrder (Fin 2) := inferInstance
  have h0 : (0 : Fin 2 → ZMod 3) ∉ nonlinearMDSWitnessCode := by
    simp only [nonlinearMDSWitnessCode_def, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  have hnot_lin : ¬ ∃ V : Submodule (ZMod 3) (Fin 2 → ZMod 3),
      (V : Set (Fin 2 → ZMod 3)) = nonlinearMDSWitnessCode := by
    rintro ⟨V, hV⟩
    exact h0 (hV ▸ V.zero_mem)
  have hfin : nonlinearMDSWitnessCode =
      (({![1, 0], ![0, 1], ![2, 2]} : Finset (Fin 2 → ZMod 3)) : Set (Fin 2 → ZMod 3)) := by
    ext x; simp [nonlinearMDSWitnessCode_def]
  have hcard : Nat.card nonlinearMDSWitnessCode = 3 := by
    rw [Nat.card_coe_set_eq, hfin, Set.ncard_coe_finset]
    decide
  have hnt : nonlinearMDSWitnessCode.Nontrivial :=
    ⟨![1, 0], by simp [nonlinearMDSWitnessCode_def],
     ![0, 1], by simp [nonlinearMDSWitnessCode_def], by decide⟩
  have hdist : PosetCode.posetMinDist P nonlinearMDSWitnessCode = 2 := by
    have hle := PosetCode.posetMinDist_le_card_of_nontrivial P hnt
    rw [Fintype.card_fin] at hle
    have hge : 2 ≤ PosetCode.posetMinDist P nonlinearMDSWitnessCode := by
      rw [PosetCode.le_posetMinDist_iff P hnt]
      intro u hu v hv huv
      simp only [nonlinearMDSWitnessCode_def, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
      have hsupp : Function.support (u - v) = Set.univ := by
        ext i
        simp only [Function.mem_support, Pi.sub_apply, Set.mem_univ, iff_true]
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
          fin_cases i <;> revert huv <;> decide
      have hps : (PosetCode.posetSupport P (u - v) : Set (Fin 2)) = Set.univ :=
        Set.eq_univ_of_univ_subset (hsupp ▸ PosetCode.support_subset_posetSupport P (u - v))
      rw [PosetCode.posetDist_def, PosetCode.posetWeight_def]
      change 2 ≤ Nat.card (PosetCode.posetSupport P (u - v) : Set (Fin 2))
      rw [Nat.card_coe_set_eq, hps, Set.ncard_univ, Nat.card_fin]
    omega
  have hMDS : PosetCode.IsMDSPosetCode (Fin 2) P (ZMod 3) nonlinearMDSWitnessCode := by
    rw [PosetCode.isMDSPosetCode_def, hcard, hdist, Nat.card_zmod, Fintype.card_fin]
    exact ⟨⟨![1, 0], by simp [nonlinearMDSWitnessCode_def]⟩, rfl⟩
  have hqdim : qDim (ZMod 3) nonlinearMDSWitnessCode = 1 := by
    rw [qDim_isMDSPosetCode_eq P hMDS, hdist, Fintype.card_fin]
    norm_num
  exact ⟨hcard, h0, hnot_lin, hMDS, hqdim⟩

/-- The `I`-ball around `0` is the `F`-vector subspace `PosetCode.posetZeroBall P I` of
dimension `Nat.card I`. -/
theorem idealBall_subspace_finrank {ι F : Type*} (P : PartialOrder ι) [Field F] [Finite ι]
    (I : @LowerSet ι P.toLE) :
    (PosetCode.posetZeroBall (F := F) P I : Set (ι → F)) = PosetCode.posetBall P I 0 ∧
      Module.finrank F (PosetCode.posetZeroBall (F := F) P I) = Nat.card I :=
  ⟨PosetCode.coe_posetZeroBall P I, PosetCode.finrank_posetZeroBall P I⟩

/-- Every `I`-ball `PosetCode.posetBall P I u` is the coset `u +ᵥ PosetCode.posetZeroBall P I`. -/
theorem idealBall_eq_coset {ι F : Type*} (P : PartialOrder ι) [Ring F]
    (I : @LowerSet ι P.toLE) (u : ι → F) :
    PosetCode.posetBall P I u = u +ᵥ (PosetCode.posetZeroBall (F := F) P I : Set (ι → F)) :=
  PosetCode.posetBall_eq_vadd_posetZeroBall (F := F) P I u

/-- Any two `I`-balls `PosetCode.posetBall P I u` and `PosetCode.posetBall P I v` are either
identical or disjoint. -/
theorem idealBall_eq_or_disjoint {ι A : Type*} (P : PartialOrder ι) [AddGroup A]
    (I : @LowerSet ι P.toLE) (u v : ι → A) :
    PosetCode.posetBall P I u = PosetCode.posetBall P I v ∨
      Disjoint (PosetCode.posetBall P I u) (PosetCode.posetBall P I v) :=
  PosetCode.posetBall_eq_or_disjoint P I u v

/-- Two `I`-balls coincide iff `PosetCode.posetSupport P (u - v) ≤ I`. -/
theorem idealBall_eq_iff {ι A : Type*} (P : PartialOrder ι) [AddGroup A]
    (I : @LowerSet ι P.toLE) (u v : ι → A) :
    PosetCode.posetBall P I u = PosetCode.posetBall P I v ↔
      PosetCode.posetSupport P (u - v) ≤ I :=
  PosetCode.posetBall_eq_iff P I u v

/-- The ambient space `ι → F` is the union of the `I`-ball cosets indexed by
`(ι → F) ⧸ PosetCode.posetZeroBall P I`. -/
theorem univ_eq_iUnion_idealBall {ι F : Type*} (P : PartialOrder ι) [Ring F]
    (I : @LowerSet ι P.toLE) :
    (Set.univ : Set (ι → F)) =
      ⋃ q : (ι → F) ⧸ PosetCode.posetZeroBall (F := F) P I,
        PosetCode.posetBallCoset P I q :=
  (PosetCode.iUnion_quotient_posetZeroBall P I).symm

/-- Distinct cosets in `(ι → F) ⧸ PosetCode.posetZeroBall P I` yield pairwise disjoint `I`-balls.
-/
theorem pairwiseDisjoint_idealBall {ι F : Type*} (P : PartialOrder ι) [Ring F]
    (I : @LowerSet ι P.toLE) :
    (Set.univ : Set ((ι → F) ⧸ PosetCode.posetZeroBall (F := F) P I)).PairwiseDisjoint
      (PosetCode.posetBallCoset P I) :=
  PosetCode.pairwiseDisjoint_quotient_posetZeroBall P I

end PosetMetrics

/-! ### Section 3: Additive Poset Codes, Isometry, Pureness, and Quotient Complements -/

section AdditivePosetCodes

/-- Subadditivity of the symplectic poset weight `QuantumInformation.symplecticPosetWeight`. -/
theorem symplecticPosetWeight_subadditive {ι A : Type*} (P : PartialOrder ι) [Finite ι]
    [AddZeroClass A] (u v : (ι → A) × (ι → A)) :
    QuantumInformation.symplecticPosetWeight P (u + v) ≤
      QuantumInformation.symplecticPosetWeight P u + QuantumInformation.symplecticPosetWeight P v :=
  QuantumInformation.symplecticPosetWeight_add_le P u v

/-- The `{1, γ}` coordinate equivalence `QuantumInformation.symplecticToQuadraticEquiv` is an
isometry from `((J → F) × (J → F), QuantumInformation.symplecticPosetDist P)` to
`(J → E, PosetCode.posetDist P)`. -/
theorem symplecticToQuadratic_isometry (F E : Type*) [Field F]
    [Field E] [Algebra F E] (hEF : Module.finrank F E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap F E)) {J : Type*} (P : PartialOrder J)
    (u v : (J → F) × (J → F)) :
    PosetCode.posetDist P (QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J u)
        (QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J v) =
      QuantumInformation.symplecticPosetDist P u v :=
  QuantumInformation.posetDist_symplecticToQuadraticEquiv F E hEF hγ P u v

/-- The `{1, γ}` coordinate equivalence `QuantumInformation.symplecticToQuadraticEquiv` preserves
weight. -/
theorem symplecticToQuadratic_weight (F E : Type*) [Field F]
    [Field E] [Algebra F E] (hEF : Module.finrank F E = 2)
    {γ : E} (hγ : γ ∉ Set.range (algebraMap F E)) {J : Type*} (P : PartialOrder J)
    (w : (J → F) × (J → F)) :
    PosetCode.posetWeight P (QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J w) =
      QuantumInformation.symplecticPosetWeight P w :=
  QuantumInformation.posetWeight_symplecticToQuadraticEquiv F E hEF hγ P w

/-- **Characterization of additive MDS poset codes (logarithmic form)**: an additive code
`D : AddSubgroup (ι → F)` is an MDS poset code iff `Real.logb (Nat.card F) (Nat.card D)` is an
integer `k` and `D` is `I`-ideal-perfect for every lower set `I` of cardinality
`Fintype.card ι - k`. -/
theorem additive_mds_posetCode_iff_logb {ι F : Type*}
    (P : PartialOrder ι) [Fintype ι] [Field F] [Finite F] (D : AddSubgroup (ι → F)) :
    PosetCode.IsMDSPosetCode ι P F (D : Set (ι → F)) ↔
      (∃ k : ℤ, Real.logb (Nat.card F) (Nat.card D) = k) ∧
        ∀ I : @LowerSet ι P.toLE,
          (Nat.card I : ℝ) = Fintype.card ι - Real.logb (Nat.card F) (Nat.card D) →
          PosetCode.IsIdealPerfectPosetCode P I (D : Set (ι → F)) :=
  PosetCode.isMDSPosetCode_addSubgroup_iff_logb P D

/-- **Characterization of additive MDS poset codes (`qDim` form)**: an additive code
`D : AddSubgroup (ι → F)` is an MDS poset code iff `qDim F (D : Set (ι → F))` is an integer
and `D` is `I`-ideal-perfect for every lower set `I` of cardinality
`Fintype.card ι - qDim F (D : Set (ι → F))`. -/
theorem additive_mds_posetCode_iff_qDim {ι F : Type*}
    (P : PartialOrder ι) [Fintype ι] [Field F] [Finite F] (D : AddSubgroup (ι → F)) :
    PosetCode.IsMDSPosetCode ι P F (D : Set (ι → F)) ↔
      (∃ k : ℤ, qDim F (D : Set (ι → F)) = k) ∧
        ∀ I : @LowerSet ι P.toLE,
          (Nat.card I : ℝ) = Fintype.card ι - qDim F (D : Set (ι → F)) →
          PosetCode.IsIdealPerfectPosetCode P I (D : Set (ι → F)) := by
  simpa [qDim_def, Nat.card_coe_set_eq] using additive_mds_posetCode_iff_logb P D

/-- **Characterization of additive MDS poset codes (natural-number form)**: an additive code
`D : AddSubgroup (ι → F)` is an MDS poset code iff there exists `k : ℕ` with
`Nat.card D = (Nat.card F) ^ k` such that `D` is `I`-ideal-perfect for every lower set `I` of
cardinality `Fintype.card ι - k`. -/
theorem additive_mds_posetCode_iff_nat {ι F : Type*}
    (P : PartialOrder ι) [Fintype ι] [Field F] [Finite F] (D : AddSubgroup (ι → F)) :
    PosetCode.IsMDSPosetCode ι P F (D : Set (ι → F)) ↔
      ∃ k : ℕ, Nat.card D = (Nat.card F) ^ k ∧
        ∀ I : @LowerSet ι P.toLE, Nat.card I = Fintype.card ι - k →
          PosetCode.IsIdealPerfectPosetCode P I (D : Set (ι → F)) :=
  PosetCode.isMDSPosetCode_addSubgroup_iff_forall_isIdealPerfectPosetCode P D

/-- An additive code `D : AddSubgroup (J → E)` over a quadratic extension `E / F` is
`P`-pure with respect to the trace-alternating form if
`PosetCode.posetMinDist P D ≤ PosetCode.posetMinDist P (traceAlternatingDual p F E hEF hγ D)`. -/
@[nolint defsWithUnderscore]
def IsTraceAlternatingPosetPure (p : ℕ) [Fact p.Prime] (F E : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] [Field E] [Finite E] [Algebra F E]
    (hEF : Module.finrank F E = 2) {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    {J : Type*} [Fintype J] (P : PartialOrder J) (D : AddSubgroup (J → E)) : Prop :=
  PosetCode.posetMinDist P (D : Set (J → E)) ≤
    PosetCode.posetMinDist P (AddSubgroup.traceAlternatingDual p F E hEF hγ D : Set (J → E))

/-- Definitional unfolding of `IsTraceAlternatingPosetPure`. -/
theorem isTraceAlternatingPosetPure_def (p : ℕ) [Fact p.Prime] (F E : Type*)
    [Field F] [Fintype F] [Algebra (ZMod p) F] [Field E] [Finite E] [Algebra F E]
    (hEF : Module.finrank F E = 2) {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    {J : Type*} [Fintype J] (P : PartialOrder J) (D : AddSubgroup (J → E)) :
    IsTraceAlternatingPosetPure p F E hEF hγ P D ↔
      PosetCode.posetMinDist P (D : Set (J → E)) ≤
        PosetCode.posetMinDist P
          (AddSubgroup.traceAlternatingDual p F E hEF hγ D : Set (J → E)) :=
  Iff.rfl

/-- An additive symplectic code `C : AddSubgroup ((J → F) × (J → F))` is `ΔP`-pure with
respect to the trace-symplectic form if
`QuantumInformation.symplecticPosetMinDist P C ≤
  QuantumInformation.symplecticPosetMinDist P (C.symplecticDual p)`. -/
@[nolint defsWithUnderscore]
def IsSymplecticPosetPure (p : ℕ) [Fact p.Prime] {F J : Type*}
    [Field F] [Algebra (ZMod p) F] [Fintype J] (P : PartialOrder J)
    (C : AddSubgroup ((J → F) × (J → F))) : Prop :=
  QuantumInformation.symplecticPosetMinDist P (C : Set ((J → F) × (J → F))) ≤
    QuantumInformation.symplecticPosetMinDist P (C.symplecticDual p : Set ((J → F) × (J → F)))

/-- Definitional unfolding of `IsSymplecticPosetPure`. -/
theorem isSymplecticPosetPure_def (p : ℕ) [Fact p.Prime] {F J : Type*}
    [Field F] [Algebra (ZMod p) F] [Fintype J] (P : PartialOrder J)
    (C : AddSubgroup ((J → F) × (J → F))) :
    IsSymplecticPosetPure p P C ↔
      QuantumInformation.symplecticPosetMinDist P (C : Set ((J → F) × (J → F))) ≤
        QuantumInformation.symplecticPosetMinDist P
          (C.symplecticDual p : Set ((J → F) × (J → F))) :=
  Iff.rfl

/-- Under the `{1, γ}` coordinate isometry `QuantumInformation.symplecticToQuadraticEquiv`, an
code `D ≤ J → E` is `P`-pure iff its preimage `D.comap ψ` in `(J → F) × (J → F)` is
`ΔP`-pure. -/
theorem isTraceAlternatingPosetPure_iff_isSymplecticPosetPure (p : ℕ) [Fact p.Prime]
    (F E : Type*) [Field F] [Fintype F] [Algebra (ZMod p) F] [Field E] [Finite E] [Algebra F E]
    (hEF : Module.finrank F E = 2) {γ : E} (hγ : γ ∉ Set.range (algebraMap F E))
    {J : Type*} [Fintype J] (P : PartialOrder J) (D : AddSubgroup (J → E)) :
    IsTraceAlternatingPosetPure p F E hEF hγ P D ↔
      IsSymplecticPosetPure p P
        (D.comap
          (QuantumInformation.symplecticToQuadraticEquiv
            F E hEF hγ J).toAddEquiv.toAddMonoidHom) := by
  let e := QuantumInformation.symplecticToQuadraticEquiv F E hEF hγ J
  let C : AddSubgroup ((J → F) × (J → F)) := D.comap e.toAddEquiv.toAddMonoidHom
  have hsurj : Function.Surjective e := e.surjective
  have hC_img : (e '' (C : Set ((J → F) × (J → F)))) = (D : Set (J → E)) :=
    Set.image_preimage_eq (D : Set (J → E)) hsurj
  have hdual_eq : C.symplecticDual p =
      (AddSubgroup.traceAlternatingDual p F E hEF hγ D).comap
        e.toAddEquiv.toAddMonoidHom :=
    AddSubgroup.symplecticDual_comap_eq_comap_traceAlternatingDual p F E hEF hγ D
  have hdual_img : (e '' (C.symplecticDual p : Set ((J → F) × (J → F)))) =
      (AddSubgroup.traceAlternatingDual p F E hEF hγ D : Set (J → E)) := by
    rw [hdual_eq]
    exact Set.image_preimage_eq _ hsurj
  have hd₁ : QuantumInformation.symplecticPosetMinDist P (C : Set ((J → F) × (J → F))) =
      PosetCode.posetMinDist P (D : Set (J → E)) := by
    rw [← QuantumInformation.posetMinDist_image_symplecticToQuadraticEquiv F E hEF hγ P, hC_img]
  have hd₂ : QuantumInformation.symplecticPosetMinDist P
      (C.symplecticDual p : Set ((J → F) × (J → F))) =
      PosetCode.posetMinDist P
        (AddSubgroup.traceAlternatingDual p F E hEF hγ D : Set (J → E)) := by
    rw [← QuantumInformation.posetMinDist_image_symplecticToQuadraticEquiv F E hEF hγ P, hdual_img]
  rw [isTraceAlternatingPosetPure_def, isSymplecticPosetPure_def, hd₁, hd₂]

/-- Non-vacuity witness for `IsTraceAlternatingPosetPure` and `IsSymplecticPosetPure`: over
`F = ZMod 2` with a quadratic extension `E / ZMod 2`, the full code `⊤ : AddSubgroup (Fin 2 → E)`
is `P`-pure and its symplectic preimage is `ΔP`-pure. -/
theorem exists_isTraceAlternatingPosetPure_and_isSymplecticPosetPure :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 2) E)
      (hEF : Module.finrank (ZMod 2) E = 2) (γ : E) (hγ : γ ∉ Set.range (algebraMap (ZMod 2) E)),
      IsTraceAlternatingPosetPure 2 (ZMod 2) E hEF hγ
        (inferInstance : PartialOrder (Fin 2)) (⊤ : AddSubgroup (Fin 2 → E)) ∧
      IsSymplecticPosetPure 2 (inferInstance : PartialOrder (Fin 2))
        ((⊤ : AddSubgroup (Fin 2 → E)).comap
          (QuantumInformation.symplecticToQuadraticEquiv (ZMod 2) E hEF hγ
            (Fin 2)).toAddEquiv.toAddMonoidHom) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨E, _, _, _, hEF, γ, hγ⟩ := FiniteField.exists_quadraticExtension (ZMod 2)
  let P : PartialOrder (Fin 2) := inferInstance
  have hpure : IsTraceAlternatingPosetPure 2 (ZMod 2) E hEF hγ P
      (⊤ : AddSubgroup (Fin 2 → E)) := by
    rw [isTraceAlternatingPosetPure_def]
    let u : Fin 2 → E := ![1, 0]
    have hu0 : u ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
    have hps : (PosetCode.posetSupport P u : Set (Fin 2)) = {0} := by
      ext i
      rw [SetLike.mem_coe, PosetCode.mem_posetSupport_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, hj, hij⟩
        fin_cases j
        · exact Fin.le_zero_iff.mp hij
        · exact absurd rfl hj
      · rintro rfl
        exact ⟨0, one_ne_zero, le_rfl⟩
    have hwt : PosetCode.posetWeight P u = 1 := by
      rw [PosetCode.posetWeight_def]
      change Nat.card (PosetCode.posetSupport P u : Set (Fin 2)) = 1
      rw [Nat.card_coe_set_eq, hps, Set.ncard_singleton]
    have hle : PosetCode.posetMinDist P ((⊤ : AddSubgroup (Fin 2 → E)) : Set (Fin 2 → E)) ≤ 1 := by
      have h1 := PosetCode.posetMinDist_le P (show u ∈ (⊤ : AddSubgroup (Fin 2 → E)) from trivial)
        (⊤ : AddSubgroup (Fin 2 → E)).zero_mem hu0
      simpa [PosetCode.posetDist_def, hwt] using h1
    have hge := PosetCode.posetMinDist_pos_of_nonempty P
      ⟨0, (AddSubgroup.traceAlternatingDual 2 (ZMod 2) E hEF hγ ⊤).zero_mem⟩
    omega
  exact ⟨E, inferInstance, inferInstance, inferInstance, hEF, γ, hγ, hpure,
    (isTraceAlternatingPosetPure_iff_isSymplecticPosetPure 2 (ZMod 2) E hEF hγ P ⊤).mp hpure⟩

/-- When `C ≤ D` are additive codes in `J → E` and `2 < Nat.card (D ⧸ C.addSubgroupOf D)`,
removing `C` from `D` preserves the minimum poset distance:
`PosetCode.posetMinDist P ((D : Set (J → E)) \ C) = PosetCode.posetMinDist P (D : Set (J → E))`. -/
theorem quotient_compl_posetMinDist_eq {J E : Type*} (P : PartialOrder J) [Fintype J]
    [Field E] {C D : AddSubgroup (J → E)}
    (hCD : C ≤ D) (hquot : 2 < Nat.card (D ⧸ C.addSubgroupOf D)) :
    PosetCode.posetMinDist P ((D : Set (J → E)) \ C) =
      PosetCode.posetMinDist P (D : Set (J → E)) :=
  PosetCode.posetMinDist_sdiff_eq_of_two_lt_natCard_quotient P hCD hquot

/-- Submodule formulation of `quotient_compl_posetMinDist_eq`: for `F`-linear codes `C ≤ D` in
`J → E` with `2 < Nat.card (D ⧸ C.submoduleOf D)`, removing `C` from `D` preserves the minimum
poset distance. -/
theorem quotient_compl_posetMinDist_eq_submodule {J F E : Type*} (P : PartialOrder J)
    [Fintype J] [Field F] [Field E] [Algebra F E] {C D : Submodule F (J → E)}
    (hCD : C ≤ D) (hquot : 2 < Nat.card (D ⧸ C.submoduleOf D)) :
    PosetCode.posetMinDist P ((D : Set (J → E)) \ C) =
      PosetCode.posetMinDist P (D : Set (J → E)) := by
  let eQ : (D ⧸ C.submoduleOf D) ≃
      (D.toAddSubgroup ⧸ C.toAddSubgroup.addSubgroupOf D.toAddSubgroup) :=
    { toFun := QuotientAddGroup.lift (C.submoduleOf D).toAddSubgroup
        { toFun := fun x ↦ QuotientAddGroup.mk ⟨x.1, x.2⟩
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
        (fun x hx ↦ (QuotientAddGroup.eq_zero_iff _).mpr hx)
      invFun := QuotientAddGroup.lift (C.toAddSubgroup.addSubgroupOf D.toAddSubgroup)
        { toFun := fun x ↦ Submodule.Quotient.mk ⟨x.1, x.2⟩
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
        (fun x hx ↦ (Submodule.Quotient.mk_eq_zero _).mpr hx)
      left_inv := fun q ↦ by
        induction q using Submodule.Quotient.induction_on with
        | H x => rfl
      right_inv := fun q ↦ by
        induction q using QuotientAddGroup.induction_on with
        | H x => rfl }
  have hquot' :
      2 < Nat.card (D.toAddSubgroup ⧸ C.toAddSubgroup.addSubgroupOf D.toAddSubgroup) := by
    rwa [← Nat.card_congr eQ]
  exact quotient_compl_posetMinDist_eq P (show C.toAddSubgroup ≤ D.toAddSubgroup from hCD) hquot'

end AdditivePosetCodes

/-! ### Section 7: Subfield-Linear Singleton Bounds -/

section SubfieldLinearSingleton

/-- **Subfield-linear Singleton bound (poset metric, integer form)**: for a finite-degree field
extension `E / F` and an `F`-linear code `D : Submodule F (J → E)`,
`(PosetCode.posetMinDist P (D : Set (J → E)) : ℤ) ≤
  Fintype.card J - Nat.ceil ((Module.finrank F D : ℚ) / Module.finrank F E) + 1`. -/
theorem posetMinDist_le_ceil_subfield_linear {J F E : Type*} (P : PartialOrder J) [Fintype J]
    [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] (D : Submodule F (J → E)) :
    (PosetCode.posetMinDist P (D : Set (J → E)) : ℤ) ≤
      Fintype.card J - Nat.ceil ((Module.finrank F D : ℚ) / Module.finrank F E) + 1 :=
  PosetCode.posetMinDist_le_ceil_of_subfield_linear P D

/-- **Subfield-linear Singleton bound (poset metric, natural-number form)**: for a finite-degree
field extension `E / F` and an `F`-linear code `D : Submodule F (J → E)`,
`PosetCode.posetMinDist P (D : Set (J → E)) ≤
  Fintype.card J - Nat.ceil ((Module.finrank F D : ℚ) / Module.finrank F E) + 1`. -/
theorem posetMinDist_le_ceil_subfield_linear_nat {J F E : Type*} (P : PartialOrder J)
    [Fintype J] [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (D : Submodule F (J → E)) :
    PosetCode.posetMinDist P (D : Set (J → E)) ≤
      Fintype.card J - Nat.ceil ((Module.finrank F D : ℚ) / Module.finrank F E) + 1 := by
  have h := posetMinDist_le_ceil_subfield_linear P D
  omega

/-- **Subfield-linear Singleton bound (Hamming metric, integer form)**: specializing
`posetMinDist_le_ceil_subfield_linear` to the antichain order yields
`(Set.hammingMinDist (D : Set (J → E)) : ℤ) ≤
  Fintype.card J - Nat.ceil ((Module.finrank F D : ℚ) / Module.finrank F E) + 1`. -/
theorem hammingMinDist_le_ceil_subfield_linear {J F E : Type*} [Fintype J]
    [Field F] [Field E] [DecidableEq E] [Algebra F E] [FiniteDimensional F E]
    (D : Submodule F (J → E)) :
    (Set.hammingMinDist (D : Set (J → E)) : ℤ) ≤
      Fintype.card J - Nat.ceil ((Module.finrank F D : ℚ) / Module.finrank F E) + 1 := by
  by_cases hD : D = ⊥
  · subst hD
    have hbot : ((⊥ : Submodule F (J → E)) : Set (J → E)) = {0} := by ext x; simp
    rw [hbot, Set.hammingMinDist_singleton, finrank_bot]
    simp
    omega
  · obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hD
    have hnt : (D : Set (J → E)).Nontrivial := ⟨u, hu, 0, D.zero_mem, hu0⟩
    rw [← PosetCode.posetMinDist_discreteOrder hnt]
    exact posetMinDist_le_ceil_subfield_linear (PosetCode.discreteOrder J) D

/-- **Subfield-linear Singleton bound (Hamming metric, natural-number form)**: for a
finite-degree field extension `E / F` and an `F`-linear code `D : Submodule F (J → E)`,
`Set.hammingMinDist (D : Set (J → E)) ≤
  Fintype.card J - Nat.ceil ((Module.finrank F D : ℚ) / Module.finrank F E) + 1`. -/
theorem hammingMinDist_le_ceil_subfield_linear_nat {J F E : Type*} [Fintype J]
    [Field F] [Field E] [DecidableEq E] [Algebra F E] [FiniteDimensional F E]
    (D : Submodule F (J → E)) :
    Set.hammingMinDist (D : Set (J → E)) ≤
      Fintype.card J - Nat.ceil ((Module.finrank F D : ℚ) / Module.finrank F E) + 1 := by
  have h := hammingMinDist_le_ceil_subfield_linear D
  omega

/-- **Symplectic poset-metric Singleton bound (integer form)**: for any `F`-linear subspace
`C : Submodule F ((J → F) × (J → F))`,
`(QuantumInformation.symplecticPosetMinDist P (C : Set ((J → F) × (J → F))) : ℤ) ≤
  Fintype.card J - Nat.ceil ((Module.finrank F C : ℚ) / 2) + 1`. -/
theorem symplecticPosetMinDist_le_ceil_linear {J F : Type*} (P : PartialOrder J) [Fintype J]
    [Field F] (C : Submodule F ((J → F) × (J → F))) :
    (QuantumInformation.symplecticPosetMinDist P (C : Set ((J → F) × (J → F))) : ℤ) ≤
      Fintype.card J - Nat.ceil ((Module.finrank F C : ℚ) / 2) + 1 := by
  have hmul : Module.finrank F C ≤
      (Fintype.card J + 1 -
        QuantumInformation.symplecticPosetMinDist P (C : Set ((J → F) × (J → F)))) * 2 := by
    by_cases hC : C = ⊥
    · subst hC; simp
    · have hC_sub : C.toAddSubgroup ≠ ⊥ :=
        fun h ↦ hC (Submodule.ext fun x ↦ AddSubgroup.ext_iff.mp h x)
      have hnt : (C : Set ((J → F) × (J → F))).Nontrivial := by
        obtain ⟨u, hu, hu0⟩ := C.toAddSubgroup.bot_or_exists_ne_zero.resolve_left hC_sub
        exact ⟨u, hu, 0, C.zero_mem, hu0⟩
      have hd_pos := QuantumInformation.symplecticPosetMinDist_pos_of_nonempty P ⟨0, C.zero_mem⟩
      have hd_le := QuantumInformation.symplecticPosetMinDist_le_card_of_nontrivial P hnt
      obtain ⟨I, hI_card⟩ := PosetCode.exists_lowerSet_card_eq P
        (show QuantumInformation.symplecticPosetMinDist P (C : Set ((J → F) × (J → F))) - 1 ≤
          Fintype.card J by omega)
      classical
      let _ := Fintype.ofFinite ↥(I : Set J)ᶜ
      let res : C →ₗ[F] ((↥(I : Set J)ᶜ → F) × (↥(I : Set J)ᶜ → F)) :=
        { toFun := fun u ↦ (fun j ↦ u.1.1 j.1, fun j ↦ u.1.2 j.1)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hinj : Function.Injective res := by
        rw [injective_iff_map_eq_zero]
        intro u hu
        by_contra hu0
        have hu0' : u.1 ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
        have h1 : (fun j : ↥(I : Set J)ᶜ ↦ u.1.1 j.1) = 0 := (Prod.ext_iff.mp hu).1
        have h2 : (fun j : ↥(I : Set J)ᶜ ↦ u.1.2 j.1) = 0 := (Prod.ext_iff.mp hu).2
        have hsupp : Function.support u.1.1 ∪ Function.support u.1.2 ⊆ (I : Set J) := by
          rintro j (hj | hj) <;> by_contra hjC
          · exact hj (congrFun h1 ⟨j, hjC⟩)
          · exact hj (congrFun h2 ⟨j, hjC⟩)
        let _ : Preorder J := P.toPreorder
        have hle : @_root_.lowerClosure J P.toPreorder
            (Function.support u.1.1 ∪ Function.support u.1.2) ≤ I :=
          lowerClosure_le.mpr hsupp
        have hwt_le : QuantumInformation.symplecticPosetWeight P u.1 ≤
            QuantumInformation.symplecticPosetMinDist P (C : Set ((J → F) × (J → F))) - 1 := by
          rw [← hI_card, QuantumInformation.symplecticPosetWeight_def]
          exact Nat.card_le_card_of_injective (Set.inclusion hle) (Set.inclusion_injective hle)
        have hmin_le :=
          (QuantumInformation.le_symplecticPosetMinDist_addSubgroup_iff
            P hC_sub).mp le_rfl u.1 u.2 hu0'
        rw [Submodule.coe_toAddSubgroup] at hmin_le
        omega
      have hfin := LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, ← two_mul,
        mul_comm 2 _] at hfin
      have hcompl_card : Fintype.card ↥(I : Set J)ᶜ =
          Fintype.card J + 1 -
            QuantumInformation.symplecticPosetMinDist P (C : Set ((J → F) × (J → F))) := by
        have hsum := Set.ncard_add_ncard_compl (I : Set J)
        change Nat.card (I : Set J) = _ at hI_card
        rw [@Nat.card_eq_fintype_card J, ← Nat.card_coe_set_eq, hI_card,
          ← Set.fintypeCard_eq_ncard (I : Set J)ᶜ] at hsum
        omega
      rwa [hcompl_card] at hfin
  have hdiv : (Module.finrank F C : ℚ) / 2 ≤
      ((Fintype.card J + 1 -
        QuantumInformation.symplecticPosetMinDist P (C : Set ((J → F) × (J → F))) : ℕ) : ℚ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast hmul
  have hceil := Nat.ceil_le.mpr hdiv
  have hd_le :=
    QuantumInformation.symplecticPosetMinDist_le_card_add_one P (C : Set ((J → F) × (J → F)))
  omega

/-- **Symplectic poset-metric Singleton bound (natural-number form)**: for any `F`-linear
subspace `C : Submodule F ((J → F) × (J → F))`,
`QuantumInformation.symplecticPosetMinDist P (C : Set ((J → F) × (J → F))) ≤
  Fintype.card J - Nat.ceil ((Module.finrank F C : ℚ) / 2) + 1`. -/
theorem symplecticPosetMinDist_le_ceil_linear_nat {J F : Type*} (P : PartialOrder J) [Fintype J]
    [Field F] (C : Submodule F ((J → F) × (J → F))) :
    QuantumInformation.symplecticPosetMinDist P (C : Set ((J → F) × (J → F))) ≤
      Fintype.card J - Nat.ceil ((Module.finrank F C : ℚ) / 2) + 1 := by
  have h := symplecticPosetMinDist_le_ceil_linear P C
  omega

end SubfieldLinearSingleton

end Papers.arxiv_2410_20993
