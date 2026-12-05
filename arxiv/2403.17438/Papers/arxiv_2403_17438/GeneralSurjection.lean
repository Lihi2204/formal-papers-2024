module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Thomas Selig, Haoyue Zhu, "Parking functions and {\L}ukasiewicz paths", arXiv:2403.17438,
   https://arxiv.org/abs/2403.17438, DOI: https://doi.org/10.47443/dml.2024.070. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2403_17438.MainBijection

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FinCases

/-!
# Step-Labelling Partition Bijection, General Surjection, and `Fin 12` Benchmarks

This module formalizes the remainder of Section 2 of Selig and Zhu (`arXiv:2403.17438`):
1. **Step-labelling partition bijection**: labelling the `j`-th step of
   a Łukasiewicz path `ℓ : LukasiewiczPath n` by a subset of `Fin n` of cardinality
   `(ℓ.steps j + 1).toNat` so that the label sets partition `Finset.univ`, giving an explicit
   equivalence `lukasiewiczStepLabellingEquivFiber` with the fiber `{ p // pfToLuk p = ℓ }` and
   a sigma-type bijection `parkingFunctionEquivSigmaStepLabelling` with `ParkingFunction n`.
2. **General surjection, total displacement, and permutation fibers**:
   surjectivity `pfToLuk_surjective`, total-displacement preservation
   `totalDisplacement_eq_area_pfToLuk`, and the permutation-orbit fiber characterization
   `pfToLuk_fiber_eq_range_perm` bundled in `thm_surj_PF_luk`.
3. **Worked `Fin 12` benchmarks**:
   the non-decreasing parking function `example21IncPF` (`(1, 1, 1, 3, 4, 4, 7, 8, 8, 8, 8, 12)`
   in `1`-indexed notation) and the general parking function `remark23PF`
   (`(8, 1, 1, 12, 3, 4, 8, 4, 7, 1, 8, 8)` in `1`-indexed notation) together with its explicit
   step labelling `remark23StepLabelling` on `fig3Example`.

## Main declarations

* **Step-labelling partition bijection**:
  `Papers.arxiv_2403_17438.LukasiewiczStepLabelling`,
  `Papers.arxiv_2403_17438.LukasiewiczStepLabelling.ext`,
  `Papers.arxiv_2403_17438.LukasiewiczStepLabelling.existsUnique_mem`,
  `Papers.arxiv_2403_17438.LukasiewiczStepLabelling.spot`,
  `Papers.arxiv_2403_17438.lukasiewiczStepLabellingEquivFiber`,
  `Papers.arxiv_2403_17438.parkingFunctionEquivSigmaStepLabelling`.
* **General surjection and fiber theorems**:
  `Papers.arxiv_2403_17438.pfToLuk_surjective`,
  `Papers.arxiv_2403_17438.pfToLuk_eq_iff_exists_perm`,
  `Papers.arxiv_2403_17438.pfToLuk_fiber_eq_range_perm`,
  `Papers.arxiv_2403_17438.totalDisplacement_eq_area_pfToLuk`,
  `Papers.arxiv_2403_17438.thm_surj_PF_luk`.
* **Worked `Fin 12` examples**:
  `Papers.arxiv_2403_17438.example21Pref`,
  `Papers.arxiv_2403_17438.example21IncPF`,
  `Papers.arxiv_2403_17438.pfToLuk_example21IncPF`,
  `Papers.arxiv_2403_17438.carDisplacement_example21IncPF`,
  `Papers.arxiv_2403_17438.totalDisplacement_example21IncPF`,
  `Papers.arxiv_2403_17438.maxDisplacement_example21IncPF`,
  `Papers.arxiv_2403_17438.remark23Pref`,
  `Papers.arxiv_2403_17438.remark23PF`,
  `Papers.arxiv_2403_17438.pfToLuk_remark23PF`,
  `Papers.arxiv_2403_17438.parkingOutcome_remark23PF`,
  `Papers.arxiv_2403_17438.carDisplacement_remark23PF`,
  `Papers.arxiv_2403_17438.maxDisplacement_remark23PF`,
  `Papers.arxiv_2403_17438.maxDisplacement_remark23PF_ne_height`,
  `Papers.arxiv_2403_17438.totalDisplacement_remark23PF`,
  `Papers.arxiv_2403_17438.remark23StepLabelling`,
  `Papers.arxiv_2403_17438.lukasiewiczStepLabellingEquivFiber_remark23StepLabelling`.

## Source correspondence

*  (lines 593–597): `LukasiewiczStepLabelling`,
  `LukasiewiczStepLabelling.existsUnique_mem`, `lukasiewiczStepLabellingEquivFiber`,
  `parkingFunctionEquivSigmaStepLabelling`, `remark23Pref`, `remark23PF`, `pfToLuk_remark23PF`,
  `parkingOutcome_remark23PF`, `carDisplacement_remark23PF`, `maxDisplacement_remark23PF`,
  `maxDisplacement_remark23PF_ne_height`, `totalDisplacement_remark23PF`,
  `remark23StepLabelling`, `lukasiewiczStepLabellingEquivFiber_remark23StepLabelling`.
*  (lines 599–608): `pfToLuk_surjective`,
  `pfToLuk_eq_iff_exists_perm`, `pfToLuk_fiber_eq_range_perm`,
  `totalDisplacement_eq_area_pfToLuk`, `thm_surj_PF_luk`.
*  (lines 460–462): `example21Pref`, `example21IncPF`,
  `pfToLuk_example21IncPF`, `carDisplacement_example21IncPF`, `totalDisplacement_example21IncPF`,
  `maxDisplacement_example21IncPF`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2403_17438

public section

open Combinatorics Finset

/-! ### 1. Step-Labelling Partition Bijection -/

/-- A step labelling of a Łukasiewicz path `ℓ : LukasiewiczPath n` assigns to each step `j` a
subset `label j ⊆ Fin n` of size `(ℓ.steps j + 1).toNat` (empty when `ℓ.steps j = -1`) such that
the sets `label j` form a partition of `Finset.univ`. -/
@[ext]
structure LukasiewiczStepLabelling {n : ℕ} (ℓ : LukasiewiczPath n) : Type where
  /-- Subset of cars assigned to step `j` (those preferring spot `j`). -/
  label : Fin n → Finset (Fin n)
  /-- Step `j` receives `(ℓ.steps j + 1).toNat` car labels. -/
  card_label : ∀ j : Fin n, (label j).card = (ℓ.steps j + 1).toNat
  /-- Distinct steps receive disjoint car-label sets. -/
  pairwise_disjoint : ∀ j₁ j₂ : Fin n, j₁ ≠ j₂ → Disjoint (label j₁) (label j₂)
  /-- The label sets across all steps partition `Finset.univ`. -/
  biUnion_eq_univ : Finset.univ.biUnion label = Finset.univ

/-- Decidable equality for `LukasiewiczStepLabelling` via `label` extensionality. -/
instance LukasiewiczStepLabelling.instDecidableEq {n : ℕ} (ℓ : LukasiewiczPath n) :
    DecidableEq (LukasiewiczStepLabelling ℓ) := fun L₁ L₂ ↦
  decidable_of_iff (L₁.label = L₂.label) LukasiewiczStepLabelling.ext_iff.symm

/-- Every car `i : Fin n` belongs to the label set `L.label j` of a unique step `j : Fin n`. -/
theorem LukasiewiczStepLabelling.existsUnique_mem {n : ℕ} {ℓ : LukasiewiczPath n}
    (L : LukasiewiczStepLabelling ℓ) (i : Fin n) :
    ∃! j : Fin n, i ∈ L.label j := by
  have hi : i ∈ Finset.univ.biUnion L.label := L.biUnion_eq_univ.symm ▸ Finset.mem_univ i
  obtain ⟨j, _, hij⟩ := Finset.mem_biUnion.mp hi
  refine ⟨j, hij, fun j' hij' ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (L.pairwise_disjoint j' j hne) hij' hij

/-- The unique preferred spot `j : Fin n` whose step label in `L` contains car `i`. -/
@[expose]
noncomputable def LukasiewiczStepLabelling.spot {n : ℕ} {ℓ : LukasiewiczPath n}
    (L : LukasiewiczStepLabelling ℓ) (i : Fin n) : Fin n :=
  (L.existsUnique_mem i).choose

/-- Definitional unfolding of `LukasiewiczStepLabelling.spot`. -/
theorem LukasiewiczStepLabelling.spot_def {n : ℕ} {ℓ : LukasiewiczPath n}
    (L : LukasiewiczStepLabelling ℓ) (i : Fin n) :
    L.spot i = (L.existsUnique_mem i).choose :=
  rfl

/-- Car `i` belongs to `L.label (L.spot i)`. -/
theorem LukasiewiczStepLabelling.mem_label_spot {n : ℕ} {ℓ : LukasiewiczPath n}
    (L : LukasiewiczStepLabelling ℓ) (i : Fin n) :
    i ∈ L.label (L.spot i) :=
  (L.existsUnique_mem i).choose_spec.1

/-- `L.spot i = j` if and only if car `i` belongs to `L.label j`. -/
@[simp]
theorem LukasiewiczStepLabelling.spot_eq_iff {n : ℕ} {ℓ : LukasiewiczPath n}
    (L : LukasiewiczStepLabelling ℓ) (i j : Fin n) :
    L.spot i = j ↔ i ∈ L.label j := by
  constructor
  · rintro rfl
    exact L.mem_label_spot i
  · intro hij
    exact ((L.existsUnique_mem i).choose_spec.2 j hij).symm

private theorem prefCount_spot {n : ℕ} {ℓ : LukasiewiczPath n}
    (L : LukasiewiczStepLabelling ℓ) (j : Fin n) :
    prefCount L.spot j = (ℓ.steps j + 1).toNat := by
  rw [prefCount_def]
  have hfilt : (Finset.univ.filter fun i : Fin n ↦ L.spot i = j) = L.label j := by
    ext i
    simp
  rw [hfilt, L.card_label]

private theorem sum_ite_lt_one_int (n k : ℕ) (hk : k ≤ n) :
    (∑ j : Fin n, if (j : ℕ) < k then (1 : ℤ) else 0) = (k : ℤ) := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j < k then (1 : ℤ) else 0), ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_one,
    show (Finset.range n).filter (· < k) = Finset.range k from by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]
      omega,
    Finset.card_range]

private theorem isParkingFunction_spot {n : ℕ} {ℓ : LukasiewiczPath n}
    (L : LukasiewiczStepLabelling ℓ) :
    IsParkingFunction L.spot := by
  rw [isParkingFunction_iff_card_lt_ge]
  intro k hk
  have hfilt :
      (Finset.univ.filter fun i : Fin n ↦ (L.spot i : ℕ) < k) =
        Finset.univ.filter fun i : Fin n ↦
          L.spot i ∈ Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k := by
    ext i
    simp
  rw [hfilt, ← sum_prefCount_eq_card_filter]
  have hsum_ite :
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k), prefCount L.spot j) =
        ∑ j : Fin n, if (j : ℕ) < k then (ℓ.steps j + 1).toNat else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ prefCount_spot L j
  have hcast :
      ((∑ j : Fin n, if (j : ℕ) < k then (ℓ.steps j + 1).toNat else 0 : ℕ) : ℤ) =
        (ℓ.prefixHeight k : ℤ) + (k : ℤ) := by
    rw [Nat.cast_sum, ℓ.intCast_prefixHeight k, ← sum_ite_lt_one_int n k hk,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hge := ℓ.step_ge j
    split_ifs <;> omega
  omega

private theorem pfToLuk_spot {n : ℕ} {ℓ : LukasiewiczPath n}
    (L : LukasiewiczStepLabelling ℓ) :
    pfToLuk ⟨L.spot, isParkingFunction_spot L⟩ = ℓ := by
  ext j
  rw [steps_pfToLuk, prefCount_spot]
  have hge := ℓ.step_ge j
  omega

/-- Explicit equivalence between step labellings of `ℓ : LukasiewiczPath n` and parking functions
in the fiber `{ p : ParkingFunction n // pfToLuk p = ℓ }`. -/
@[expose]
noncomputable def lukasiewiczStepLabellingEquivFiber {n : ℕ} (ℓ : LukasiewiczPath n) :
    LukasiewiczStepLabelling ℓ ≃ { p : ParkingFunction n // pfToLuk p = ℓ } where
  toFun L := ⟨⟨L.spot, by exact isParkingFunction_spot L⟩, by exact pfToLuk_spot L⟩
  invFun p :=
    { label := fun j ↦ Finset.univ.filter fun i : Fin n ↦ p.1.1 i = j
      card_label := fun j ↦ by
        have hstep : (pfToLuk p.1).steps j = ℓ.steps j := congrArg (fun x ↦ x.steps j) p.2
        rw [steps_pfToLuk, prefCount_def] at hstep
        omega
      pairwise_disjoint := fun j₁ j₂ hne ↦
        Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ hne (h1.symm.trans h2)
      biUnion_eq_univ := by
        ext i
        simp }
  left_inv L := by
    ext j i
    simp
  right_inv p := by
    refine Subtype.ext (Subtype.ext (funext fun i ↦ ?_))
    dsimp only
    rw [LukasiewiczStepLabelling.spot_eq_iff]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩

/-- Underlying preference vector of `lukasiewiczStepLabellingEquivFiber ℓ L`. -/
@[simp, grind =]
theorem lukasiewiczStepLabellingEquivFiber_apply_coe {n : ℕ} (ℓ : LukasiewiczPath n)
    (L : LukasiewiczStepLabelling ℓ) :
    (lukasiewiczStepLabellingEquivFiber ℓ L).1.1 = L.spot :=
  rfl

/-- Label set of `(lukasiewiczStepLabellingEquivFiber ℓ).symm p` at step `j`. -/
@[simp, grind =]
theorem lukasiewiczStepLabellingEquivFiber_symm_apply_label {n : ℕ} (ℓ : LukasiewiczPath n)
    (p : { p : ParkingFunction n // pfToLuk p = ℓ }) (j : Fin n) :
    ((lukasiewiczStepLabellingEquivFiber ℓ).symm p).label j =
      Finset.univ.filter fun i : Fin n ↦ p.1.1 i = j :=
  rfl

/-- Equivalence between `ParkingFunction n` and pairs `(ℓ, L)` consisting of a Łukasiewicz path
`ℓ : LukasiewiczPath n` and a step labelling `L : LukasiewiczStepLabelling ℓ`. -/
@[expose]
noncomputable def parkingFunctionEquivSigmaStepLabelling (n : ℕ) :
    ParkingFunction n ≃ Σ ℓ : LukasiewiczPath n, LukasiewiczStepLabelling ℓ :=
  (Equiv.sigmaFiberEquiv (pfToLuk (n := n))).symm.trans
    (Equiv.sigmaCongrRight fun ℓ : LukasiewiczPath n ↦
      (lukasiewiczStepLabellingEquivFiber ℓ).symm)

/-- Forward application of `parkingFunctionEquivSigmaStepLabelling`. -/
@[simp, grind =]
theorem parkingFunctionEquivSigmaStepLabelling_apply {n : ℕ} (p : ParkingFunction n) :
    parkingFunctionEquivSigmaStepLabelling n p =
      ⟨pfToLuk p, (lukasiewiczStepLabellingEquivFiber (pfToLuk p)).symm ⟨p, rfl⟩⟩ :=
  rfl

/-- Inverse application of `parkingFunctionEquivSigmaStepLabelling`. -/
@[simp, grind =]
theorem parkingFunctionEquivSigmaStepLabelling_symm_apply {n : ℕ}
    (x : Σ ℓ : LukasiewiczPath n, LukasiewiczStepLabelling ℓ) :
    (parkingFunctionEquivSigmaStepLabelling n).symm x =
      (lukasiewiczStepLabellingEquivFiber x.1 x.2).1 :=
  rfl

/-! ### 2. General Surjection, Total Displacement,
  and Permutation Fibers -/

/-- The map `pfToLuk : ParkingFunction n → LukasiewiczPath n` is surjective. -/
theorem pfToLuk_surjective (n : ℕ) : Function.Surjective (pfToLuk (n := n)) :=
  fun ℓ ↦ ⟨(lukToPF ℓ).toParkingFunction, pfToLuk_lukToPF ℓ⟩

/-- A parking function `p` maps to `ℓ` under `pfToLuk` if and only if `p.1` is obtained by
permuting the coordinates of `(lukToPF ℓ).1`. -/
theorem pfToLuk_eq_iff_exists_perm {n : ℕ} (p : ParkingFunction n) (ℓ : LukasiewiczPath n) :
    pfToLuk p = ℓ ↔ ∃ σ : Equiv.Perm (Fin n), p.1 = (lukToPF ℓ).1 ∘ σ := by
  constructor
  · intro h
    let τ : Equiv.Perm (Fin n) := Tuple.sort p.1
    let pInc : NonDecreasingParkingFunction n :=
      ⟨p.1 ∘ τ, (isParkingFunction_comp_equiv p.1 τ).mpr p.2, Tuple.monotone_sort p.1⟩
    have hpInc : pfToLuk pInc.toParkingFunction = ℓ := by
      have h1 : pInc.toParkingFunction = ⟨p.1 ∘ τ, (isParkingFunction_comp_equiv p.1 τ).mpr p.2⟩ :=
        Subtype.ext (NonDecreasingParkingFunction.toParkingFunction_coe pInc)
      rw [h1, pfToLuk_comp_equiv p τ, h]
    have hluk : lukToPF ℓ = pInc := by
      rw [← hpInc]
      exact lukToPF_pfToLuk pInc
    refine ⟨τ.symm, ?_⟩
    ext i
    have hval : (lukToPF ℓ).1 (τ.symm i) = pInc.1 (τ.symm i) :=
      congrFun (congrArg Subtype.val hluk) (τ.symm i)
    dsimp [pInc] at hval
    simp [hval]
  · rintro ⟨σ, hσ⟩
    have hcoe : (lukToPF ℓ).1 = (lukToPF ℓ).toParkingFunction.1 :=
      (NonDecreasingParkingFunction.toParkingFunction_coe (lukToPF ℓ)).symm
    have hσ' : p.1 = (lukToPF ℓ).toParkingFunction.1 ∘ σ := hcoe ▸ hσ
    have hp :
        p = ⟨(lukToPF ℓ).toParkingFunction.1 ∘ σ,
          (isParkingFunction_comp_equiv (lukToPF ℓ).toParkingFunction.1 σ).mpr
            (lukToPF ℓ).toParkingFunction.2⟩ :=
      Subtype.ext hσ'
    rw [hp, pfToLuk_comp_equiv (lukToPF ℓ).toParkingFunction σ, pfToLuk_lukToPF ℓ]

/-- For every Łukasiewicz path `ℓ : LukasiewiczPath n`, the fiber `{ p | pfToLuk p = ℓ }` equals
the set of all coordinate permutations of `lukToPF ℓ`. -/
theorem pfToLuk_fiber_eq_range_perm {n : ℕ} (ℓ : LukasiewiczPath n) :
    { p : ParkingFunction n | pfToLuk p = ℓ } =
      Set.range fun σ : Equiv.Perm (Fin n) ↦
        ⟨(lukToPF ℓ).1 ∘ σ,
          (isParkingFunction_comp_equiv (lukToPF ℓ).1 σ).mpr (lukToPF ℓ).2.1⟩ := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_range, Subtype.ext_iff]
  rw [pfToLuk_eq_iff_exists_perm p ℓ]
  exact exists_congr fun _ ↦ eq_comm

/-- For any parking function `p : ParkingFunction n`, its total displacement equals the area of
the corresponding Łukasiewicz path `pfToLuk p`. -/
theorem totalDisplacement_eq_area_pfToLuk {n : ℕ} (p : ParkingFunction n) :
    totalDisplacement p.2 = lukArea (pfToLuk p) := by
  let τ : Equiv.Perm (Fin n) := Tuple.sort p.1
  let pInc : NonDecreasingParkingFunction n :=
    ⟨p.1 ∘ τ, (isParkingFunction_comp_equiv p.1 τ).mpr p.2, Tuple.monotone_sort p.1⟩
  have hdisp : totalDisplacement pInc.2.1 = totalDisplacement p.2 :=
    totalDisplacement_comp_equiv p.1 p.2 τ
  have harea : totalDisplacement pInc.2.1 = lukArea (pfToLuk pInc.toParkingFunction) :=
    totalDisplacement_eq_area_pfToLuk_of_monotone pInc
  have hluk : pfToLuk pInc.toParkingFunction = pfToLuk p := by
    have h1 : pInc.toParkingFunction = ⟨p.1 ∘ τ, (isParkingFunction_comp_equiv p.1 τ).mpr p.2⟩ :=
      Subtype.ext (NonDecreasingParkingFunction.toParkingFunction_coe pInc)
    rw [h1, pfToLuk_comp_equiv p τ]
  rw [← hdisp, harea, hluk]

/-- Theorem 2.3: `pfToLuk` is surjective, maps total displacement to
path area on all parking functions, and has permutation-orbit fibers `{ p | pfToLuk p = ℓ }`. -/
theorem thm_surj_PF_luk (n : ℕ) :
    Function.Surjective (pfToLuk (n := n)) ∧
      (∀ p : ParkingFunction n, totalDisplacement p.2 = lukArea (pfToLuk p)) ∧
      (∀ ℓ : LukasiewiczPath n,
        { p : ParkingFunction n | pfToLuk p = ℓ } =
          Set.range fun σ : Equiv.Perm (Fin n) ↦
            ⟨(lukToPF ℓ).1 ∘ σ,
              (isParkingFunction_comp_equiv (lukToPF ℓ).1 σ).mpr (lukToPF ℓ).2.1⟩) :=
  ⟨pfToLuk_surjective n, totalDisplacement_eq_area_pfToLuk, pfToLuk_fiber_eq_range_perm⟩

/-! ### 3. Concrete `Fin 12` Examples ( and ) -/

/-- Zero-indexed preference vector `![0, 0, 0, 2, 3, 3, 6, 7, 7, 7, 7, 11]` for the `1`-indexed
non-decreasing parking function `p = (1, 1, 1, 3, 4, 4, 7, 8, 8, 8, 8, 12)` in Example 2.1. -/
@[expose]
def example21Pref : Fin 12 → Fin 12 :=
  ![0, 0, 0, 2, 3, 3, 6, 7, 7, 7, 7, 11]

/-- Definitional unfolding of `example21Pref`. -/
theorem example21Pref_def :
    example21Pref = ![0, 0, 0, 2, 3, 3, 6, 7, 7, 7, 7, 11] :=
  rfl

/-- Verification that `example21Pref` is a parking function. -/
theorem isParkingFunction_example21Pref : IsParkingFunction example21Pref := by
  decide

/-- Verification that `example21Pref` is monotone. -/
theorem monotone_example21Pref : Monotone example21Pref := by
  decide

/-- Bundled non-decreasing parking function for Example 2.1. -/
@[expose]
def example21IncPF : NonDecreasingParkingFunction 12 :=
  ⟨example21Pref, isParkingFunction_example21Pref, monotone_example21Pref⟩

/-- Definitional unfolding of `example21IncPF`. -/
theorem example21IncPF_def :
    example21IncPF = ⟨example21Pref, isParkingFunction_example21Pref, monotone_example21Pref⟩ :=
  rfl

/-- `pfToLuk` maps `example21IncPF` to `fig3Example`. -/
@[simp]
theorem pfToLuk_example21IncPF :
    pfToLuk example21IncPF.toParkingFunction = fig3Example := by
  ext i
  fin_cases i <;>
    (rw [steps_pfToLuk, NonDecreasingParkingFunction.toParkingFunction_coe, prefCount_def]; decide)

/-- `lukToPF` maps `fig3Example` back to `example21IncPF`. -/
@[simp]
theorem lukToPF_fig3Example : lukToPF fig3Example = example21IncPF := by
  rw [← pfToLuk_example21IncPF, lukToPF_pfToLuk]

/-- Pointwise evaluation of the displacement vector for `example21IncPF`. -/
@[simp, grind =]
theorem carDisplacement_example21IncPF_apply (i : Fin 12) :
    carDisplacement example21IncPF.2.1 i =
      (![0, 1, 2, 1, 1, 2, 0, 0, 1, 2, 3, 0] : Fin 12 → ℕ) i := by
  rw [carDisplacement_of_monotone example21IncPF.2.1 example21IncPF.2.2 i]
  fin_cases i <;> decide

/-- Displacement vector `(0, 1, 2, 1, 1, 2, 0, 0, 1, 2, 3, 0)` for `example21IncPF`. -/
theorem carDisplacement_example21IncPF :
    carDisplacement example21IncPF.2.1 = ![0, 1, 2, 1, 1, 2, 0, 0, 1, 2, 3, 0] :=
  funext carDisplacement_example21IncPF_apply

/-- Total displacement of `example21IncPF` equals `13`. -/
theorem totalDisplacement_example21IncPF :
    totalDisplacement example21IncPF.2.1 = 13 := by
  rw [totalDisplacement_eq_area_pfToLuk_of_monotone, pfToLuk_example21IncPF, lukArea_fig3Example]

/-- Maximum displacement of `example21IncPF` equals `3`. -/
theorem maxDisplacement_example21IncPF :
    maxDisplacement example21IncPF.2.1 = 3 := by
  rw [maxDisplacement_eq_height_pfToLuk, pfToLuk_example21IncPF, lukHeight_fig3Example]

/-- Zero-indexed preference vector `![7, 0, 0, 11, 2, 3, 7, 3, 6, 0, 7, 7]` for the `1`-indexed
parking function `p = (8, 1, 1, 12, 3, 4, 8, 4, 7, 1, 8, 8)` in Remark 2.3. -/
@[expose]
def remark23Pref : Fin 12 → Fin 12 :=
  ![7, 0, 0, 11, 2, 3, 7, 3, 6, 0, 7, 7]

/-- Definitional unfolding of `remark23Pref`. -/
theorem remark23Pref_def :
    remark23Pref = ![7, 0, 0, 11, 2, 3, 7, 3, 6, 0, 7, 7] :=
  rfl

/-- Verification that `remark23Pref` is a parking function. -/
theorem isParkingFunction_remark23Pref : IsParkingFunction remark23Pref := by
  decide

/-- Bundled parking function for Remark 2.3. -/
@[expose]
def remark23PF : ParkingFunction 12 :=
  ⟨remark23Pref, isParkingFunction_remark23Pref⟩

/-- Definitional unfolding of `remark23PF`. -/
theorem remark23PF_def :
    remark23PF = ⟨remark23Pref, isParkingFunction_remark23Pref⟩ :=
  rfl

/-- `pfToLuk` maps `remark23PF` to `fig3Example`. -/
@[simp]
theorem pfToLuk_remark23PF : pfToLuk remark23PF = fig3Example := by
  ext i
  fin_cases i <;> (rw [steps_pfToLuk, prefCount_def]; decide)

/-- Pointwise evaluation of the sequential parking outcome for `remark23PF`. -/
@[simp, grind =]
theorem parkingOutcome_remark23PF_apply (i : Fin 12) :
    parkingOutcome remark23PF.2 i =
      (![7, 0, 1, 11, 2, 3, 8, 4, 6, 5, 9, 10] : Fin 12 → Fin 12) i := by
  fin_cases i <;>
    exact parkingOutcome_eq_of_parkCar?_eq_some remark23PF.2 (by decide)

/-- Sequential parking outcome `(7, 0, 1, 11, 2, 3, 8, 4, 6, 5, 9, 10)` (`1`-indexed
`(8, 1, 2, 12, 3, 4, 9, 5, 7, 6, 10, 11)`) for `remark23PF`. -/
theorem parkingOutcome_remark23PF :
    (parkingOutcome remark23PF.2 : Fin 12 → Fin 12) = ![7, 0, 1, 11, 2, 3, 8, 4, 6, 5, 9, 10] :=
  funext parkingOutcome_remark23PF_apply

/-- Pointwise evaluation of the displacement vector for `remark23PF`. -/
@[simp, grind =]
theorem carDisplacement_remark23PF_apply (i : Fin 12) :
    carDisplacement remark23PF.2 i =
      (![0, 0, 1, 0, 0, 0, 1, 1, 0, 5, 2, 3] : Fin 12 → ℕ) i := by
  rw [carDisplacement_def, parkingOutcome_remark23PF_apply]
  fin_cases i <;> decide

/-- Displacement vector `(0, 0, 1, 0, 0, 0, 1, 1, 0, 5, 2, 3)` for `remark23PF`. -/
theorem carDisplacement_remark23PF :
    carDisplacement remark23PF.2 = ![0, 0, 1, 0, 0, 0, 1, 1, 0, 5, 2, 3] :=
  funext carDisplacement_remark23PF_apply

/-- Maximum displacement of `remark23PF` equals `5`. -/
theorem maxDisplacement_remark23PF : maxDisplacement remark23PF.2 = 5 := by
  rw [maxDisplacement_def, Finset.sup_congr rfl fun i _ ↦ carDisplacement_remark23PF_apply i]
  decide

/-- For the non-monotone parking function `remark23PF`, maximum displacement (`5`) differs from
the height of `pfToLuk remark23PF` (`3`). -/
theorem maxDisplacement_remark23PF_ne_height :
    maxDisplacement remark23PF.2 ≠ lukHeight (pfToLuk remark23PF) := by
  rw [maxDisplacement_remark23PF, pfToLuk_remark23PF, lukHeight_fig3Example]
  decide

/-- Total displacement of `remark23PF` equals `13`, matching `lukArea fig3Example`. -/
theorem totalDisplacement_remark23PF : totalDisplacement remark23PF.2 = 13 := by
  rw [totalDisplacement_eq_area_pfToLuk, pfToLuk_remark23PF, lukArea_fig3Example]

/-- Explicit step labelling of `fig3Example` from Remark 2.3:
`(2^{1,2,9}, -1, 0^{4}, 1^{5,7}, -1, -1, 0^{8}, 3^{0,6,10,11}, -1, -1, -1, 0^{3})` in
`0`-indexed coordinates. -/
@[expose]
def remark23StepLabelling : LukasiewiczStepLabelling fig3Example where
  label := ![{1, 2, 9}, ∅, {4}, {5, 7}, ∅, ∅, {8}, {0, 6, 10, 11}, ∅, ∅, ∅, {3}]
  card_label := by decide
  pairwise_disjoint := by decide
  biUnion_eq_univ := by decide

/-- `lukasiewiczStepLabellingEquivFiber fig3Example` maps `remark23StepLabelling` to
`remark23PF`. -/
theorem lukasiewiczStepLabellingEquivFiber_remark23StepLabelling :
    lukasiewiczStepLabellingEquivFiber fig3Example remark23StepLabelling =
      ⟨remark23PF, pfToLuk_remark23PF⟩ := by
  rw [← Equiv.eq_symm_apply]
  refine LukasiewiczStepLabelling.ext (funext fun j ↦ ?_)
  fin_cases j <;> (rw [lukasiewiczStepLabellingEquivFiber_symm_apply_label]; decide)

end

end Papers.arxiv_2403_17438
