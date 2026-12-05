module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilson C. Bernardes, Fernanda M.
   Vasconcellos, "Li-Yorke Chaotic Weighted Composition Operators", arXiv:2407.19091,
   https://arxiv.org/abs/2407.19091. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19091.FrechetShiftChaos
public import Papers.arxiv_2407_19091.C0Shifts
public import Papers.arxiv_2407_19091.LpShifts
public import PaperLib.Analysis.LocallyConvex.KotheSeqSpace.Shift
public import PaperLib.Analysis.LocallyConvex.KotheSeqSpace.FrechetBasis

import PaperLib.Analysis.LocallyConvex.KotheSeqSpace.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Li--Yorke Chaos for Weighted Shifts on K\"othe Sequence Spaces

Formalization of the K\"othe sequence space results from Section 4 of Bernardes and Vasconcellos,
"Li-Yorke Chaotic Weighted Composition Operators" (`arXiv:2407.19091`), using only standard Lean
axioms:

- `Papers.arxiv_2407_19091.kotheLYT1`: matrix-entry characterization of Li--Yorke chaos for
  unilateral weighted backward shifts `B_w` on $\lambda_p(A, \mathbb{N})$ ($p \in \{0\} \cup
  [1, \infty)$).
- `Papers.arxiv_2407_19091.kotheLYT2`: matrix-entry characterization of Li--Yorke chaos for
  bilateral weighted backward shifts `B_w` on $\lambda_p(A, \mathbb{Z})$ ($p \in \{0\} \cup
  [1, \infty)$).
- `Papers.arxiv_2407_19091.example1_c0UniShiftOp`, `example1_c0BiShiftOp`,
  `example1_lpUniShiftOp`, `example1_lpBiShiftOp`: specialization to `constOneMatrix`, recovering
  the nonzero-weight characterizations on $c_0$ and $\ell^p$.
- `Papers.arxiv_2407_19091.example2Weight`,
  `Papers.arxiv_2407_19091.example2_rapidlyDecreasing_liYorke_not_hypercyclic`: bilateral
  weighted shift on $s(\mathbb{Z}) = \lambda_1(A, \mathbb{Z})$ with $a_{j,k} = (|j| + 1)^{k+1}$
  that is densely Li--Yorke chaotic yet not hypercyclic.

## Source correspondence

Corresponds to `main.tex` lines 1055--1306 (`\ref{Kothe-Eq1}`,
`\ref{Kothe-LY-T1}`, `\ref{Kothe-LY-T2}`, Example 1, and Example 2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19091

open Dynamics Filter Set Topology SequenceSpace KotheSeqSpace
open scoped BigOperators ENNReal NNReal ZeroAtInfty

section KotheShiftBridges

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma isUniBackwardInv_kothe {A : ℕ → ℕ → ℝ} {p : ℝ} [ValidParams A p]
    (w : ℕ → 𝕜) (hBw : UniBwDefined A (shiftWeightNat w)) :
    @IsUniBackwardInv 𝕜 (KotheSeqSpace 𝕜 A p) _ _ _ _ (isFrechetSequenceSpace A p)
      (shiftWeightNat w) := by
  let _ := isFrechetSequenceSpace (𝕜 := 𝕜) A p
  intro x
  refine ⟨uniWeightedBackwardShiftCLM (A := A) (p := p) (shiftWeightNat w) hBw x, fun j ↦ ?_⟩
  rw [seqCoord_apply, uniWeightedBackwardShiftCLM_apply, seqCoord_apply]

private lemma kotheUniShift_eq_paperUniShift {A : ℕ → ℕ → ℝ} {p : ℝ} [ValidParams A p]
    (w : ℕ → 𝕜) (hBw : UniBwDefined A (shiftWeightNat w)) :
    let _ := isFrechetSequenceSpace (𝕜 := 𝕜) A p
    uniWeightedBackwardShiftCLM (A := A) (p := p) (shiftWeightNat w) hBw =
      paperUniShift (𝕜 := 𝕜) (X := KotheSeqSpace 𝕜 A p) w (isUniBackwardInv_kothe w hBw) := by
  let _ := isFrechetSequenceSpace (𝕜 := 𝕜) A p
  ext x j
  rw [uniWeightedBackwardShiftCLM_apply, shiftWeightNat_succ, ← seqCoord_apply A p j,
    seqCoord_paperUniShift, seqCoord_apply]

private lemma isBiBackwardInv_kothe {A : ℤ → ℕ → ℝ} {p : ℝ} [ValidParams A p]
    (w : ℤ → 𝕜) (hBw : BwDefined A (shiftWeightInt w)) :
    @IsBiBackwardInv 𝕜 (KotheSeqSpace 𝕜 A p) _ _ _ _ (isFrechetSequenceSpace A p)
      (shiftWeightInt w) := by
  let _ := isFrechetSequenceSpace (𝕜 := 𝕜) A p
  intro x
  refine ⟨biWeightedBackwardShiftCLM (A := A) (p := p) (shiftWeightInt w) hBw x, fun j ↦ ?_⟩
  rw [seqCoord_apply, biWeightedBackwardShiftCLM_apply, seqCoord_apply]

private lemma kotheBiShift_eq_paperBiShift {A : ℤ → ℕ → ℝ} {p : ℝ} [ValidParams A p]
    (w : ℤ → 𝕜) (hBw : BwDefined A (shiftWeightInt w)) :
    let _ := isFrechetSequenceSpace (𝕜 := 𝕜) A p
    biWeightedBackwardShiftCLM (A := A) (p := p) (shiftWeightInt w) hBw =
      paperBiShift (𝕜 := 𝕜) (X := KotheSeqSpace 𝕜 A p) w (isBiBackwardInv_kothe w hBw) := by
  let _ := isFrechetSequenceSpace (𝕜 := 𝕜) A p
  ext x j
  rw [biWeightedBackwardShiftCLM_apply, shiftWeightInt_apply, add_sub_cancel_right,
    ← seqCoord_apply A p j, seqCoord_paperBiShift, seqCoord_apply]

private lemma prod_range_neg_sub_one_eq_Ico (w : ℤ → 𝕜) (m : ℕ) :
    (∏ r ∈ Finset.range m, w (-(r : ℤ) - 1)) = ∏ r ∈ Finset.Ico (-(m : ℤ)) 0, w r :=
  Finset.prod_nbij' (fun r ↦ -(r : ℤ) - 1) (fun j ↦ (-j - 1).toNat)
    (fun _ hr ↦ Finset.mem_Ico.mpr ⟨by have := Finset.mem_range.mp hr; omega, by omega⟩)
    (fun _ hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
    (fun _ _ ↦ by omega)
    (fun _ hj ↦ by have := Finset.mem_Ico.mp hj; omega)
    (fun _ _ ↦ rfl)

private lemma kothe_tendsto_neg_subseq_iff {A : ℤ → ℕ → ℝ} {p : ℝ} [h : ValidParams A p]
    (w : ℤ → 𝕜) (n : ℕ → ℕ) :
    let _ := isFrechetSequenceSpace (𝕜 := 𝕜) A p
    let _ := hasBilateralBasisInt (𝕜 := 𝕜) A p
    Tendsto (fun i : ℕ ↦ (∏ r ∈ Finset.range (n i), w (-(r : ℤ) - 1)) •
      HasBilateralBasisInt.e (𝕜 := 𝕜) (E := KotheSeqSpace 𝕜 A p) (-(n i : ℤ)))
        atTop (nhds 0) ↔
      ∀ k : ℕ, Tendsto (fun i : ℕ ↦ A (-(n i : ℤ)) k *
        ∏ r ∈ Finset.Ico (-(n i : ℤ)) 0, ‖w r‖) atTop (nhds 0) := by
  let _ := isFrechetSequenceSpace (𝕜 := 𝕜) A p
  let _ := hasBilateralBasisInt (𝕜 := 𝕜) A p
  have hsem (k i : ℕ) :
      seminorm 𝕜 A p k ((∏ r ∈ Finset.range (n i), w (-(r : ℤ) - 1)) •
        HasBilateralBasisInt.e (𝕜 := 𝕜) (E := KotheSeqSpace 𝕜 A p) (-(n i : ℤ))) =
        A (-(n i : ℤ)) k * ∏ r ∈ Finset.Ico (-(n i : ℤ)) 0, ‖w r‖ := by
    rw [hasBilateralBasisInt_e, smul_single_one, seminorm_single,
      prod_range_neg_sub_one_eq_Ico, norm_prod, mul_comm]
  constructor
  · intro ht k
    rw [Metric.tendsto_atTop]; intro ε hε
    have ht' := ((KotheSeqSpace.withSeminorms 𝕜 A p).tendsto_nhds _ 0).mp ht k ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp ht'
    refine ⟨N, fun i hi ↦ ?_⟩
    have hlt := hN i hi
    rw [sub_zero, hsem k i] at hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
      (h.isKotheMatrix.nonneg _ k) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))]
    exact hlt
  · intro hall
    rw [(KotheSeqSpace.withSeminorms 𝕜 A p).tendsto_nhds _ 0]; intro k ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hall k) ε hε
    refine eventually_atTop.mpr ⟨N, fun i hi ↦ ?_⟩
    have hlt := hN i hi
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg
      (h.isKotheMatrix.nonneg _ k) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))] at hlt
    rwa [sub_zero, hsem k i]

private lemma prod_Icc_int_split_k {M : Type*} [CommMonoid M] (u : ℤ → M) {a m b : ℤ}
    (ham : a - 1 ≤ m) (hmb : m ≤ b) :
    (∏ r ∈ Finset.Icc a m, u r) * (∏ r ∈ Finset.Icc (m + 1) b, u r) =
      ∏ r ∈ Finset.Icc a b, u r := by
  rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    simp only [Finset.mem_Icc] at hx₁ hx₂; omega)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega

private lemma uniShift_pow_single_Icc {A : ℕ → ℕ → ℝ} {p : ℝ} [ValidParams A p]
    (w : ℕ → 𝕜) (hBw : UniBwDefined A (shiftWeightNat w)) {i j : ℕ} (hij : i ≤ j) :
    ((uniWeightedBackwardShiftCLM (A := A) (p := p) (shiftWeightNat w) hBw ^ (j - i + 1))
        (single (j + 1) (1 : 𝕜))) =
      (∏ r ∈ Finset.Icc i j, w r) • single (A := A) (p := p) i (1 : 𝕜) := by
  classical
  refine ext_of_forall fun m ↦ ?_
  rw [uniWeightedBackwardShiftCLM_pow_apply, coe_smul, smul_eq_mul, single_apply, single_apply]
  by_cases hm : m = i
  · subst hm
    have heq : m + (j - m + 1) = j + 1 := by omega
    simp only [heq, ite_true, mul_one]
    refine Finset.prod_nbij' (fun t ↦ m + t) (fun r ↦ r - m)
      (fun _ ht ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, by
        have := Finset.mem_range.mp ht; omega⟩)
      (fun _ hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
      (fun _ _ ↦ Nat.add_sub_cancel_left _ _)
      (fun _ hr ↦ Nat.add_sub_cancel' (Finset.mem_Icc.mp hr).1)
      (fun _ _ ↦ by simp [shiftWeightNat_succ])
  · have hne : m + (j - i + 1) ≠ j + 1 := by omega
    simp only [hne, hm, ite_false, mul_zero]

private lemma biShift_pow_single_Icc {A : ℤ → ℕ → ℝ} {p : ℝ} [ValidParams A p]
    (w : ℤ → 𝕜) (hBw : BwDefined A (shiftWeightInt w)) {i j : ℤ} (hij : i ≤ j) :
    ((biWeightedBackwardShiftCLM (A := A) (p := p) (shiftWeightInt w) hBw ^
          ((j - i).toNat + 1))
        (single (j + 1) (1 : 𝕜))) =
      (∏ r ∈ Finset.Icc i j, w r) • single (A := A) (p := p) i (1 : 𝕜) := by
  classical
  refine ext_of_forall fun m ↦ ?_
  rw [biWeightedBackwardShiftCLM_pow_apply, coe_smul, smul_eq_mul, single_apply, single_apply]
  by_cases hm : m = i
  · subst hm
    have heq : m + (((j - m).toNat + 1 : ℕ) : ℤ) = j + 1 := by omega
    simp only [heq, ite_true, mul_one]
    refine Finset.prod_nbij' (fun t ↦ m + (t : ℤ)) (fun r ↦ (r - m).toNat)
      (fun _ ht ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩)
      (fun _ hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
      (fun _ _ ↦ by omega)
      (fun _ hr ↦ by have := Finset.mem_Icc.mp hr; omega)
      (fun _ _ ↦ by simp [shiftWeightInt_apply])
  · have hne : m + (((j - i).toNat + 1 : ℕ) : ℤ) ≠ j + 1 := by omega
    simp only [hne, hm, ite_false, mul_zero]

private lemma uniShift_pow_apply_Icc {A : ℕ → ℕ → ℝ} {p : ℝ} [ValidParams A p]
    (w : ℕ → 𝕜) (hBw : UniBwDefined A (shiftWeightNat w)) (n : ℕ)
    (x : KotheSeqSpace 𝕜 A p) (i : ℕ) :
    ((uniWeightedBackwardShiftCLM (A := A) (p := p) (shiftWeightNat w) hBw ^ (n + 1)) x) i =
      (∏ r ∈ Finset.Icc i (i + n), w r) * x (i + n + 1) := by
  rw [uniWeightedBackwardShiftCLM_pow_apply, show i + (n + 1) = i + n + 1 by omega]
  refine congrArg (· * _) (Finset.prod_nbij' (fun t ↦ i + t) (fun r ↦ r - i)
    (fun _ ht ↦ Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, by
      have := Finset.mem_range.mp ht; omega⟩)
    (fun _ hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
    (fun _ _ ↦ Nat.add_sub_cancel_left _ _)
    (fun _ hr ↦ Nat.add_sub_cancel' (Finset.mem_Icc.mp hr).1)
    (fun _ _ ↦ by simp [shiftWeightNat_succ]))

private lemma biShift_pow_apply_Icc {A : ℤ → ℕ → ℝ} {p : ℝ} [ValidParams A p]
    (w : ℤ → 𝕜) (hBw : BwDefined A (shiftWeightInt w)) (n : ℕ)
    (x : KotheSeqSpace 𝕜 A p) (i : ℤ) :
    ((biWeightedBackwardShiftCLM (A := A) (p := p) (shiftWeightInt w) hBw ^ (n + 1)) x) i =
      (∏ r ∈ Finset.Icc i (i + (n : ℤ)), w r) * x (i + (n : ℤ) + 1) := by
  rw [biWeightedBackwardShiftCLM_pow_apply,
    show i + ((n + 1 : ℕ) : ℤ) = i + (n : ℤ) + 1 by omega]
  refine congrArg (· * _) (Finset.prod_nbij' (fun t ↦ i + (t : ℤ)) (fun r ↦ (r - i).toNat)
    (fun _ ht ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩)
    (fun _ hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
    (fun _ _ ↦ by omega)
    (fun _ hr ↦ by have := Finset.mem_Icc.mp hr; omega)
    (fun _ _ ↦ by simp [shiftWeightInt_apply]))

private noncomputable def kotheSeqWitness {J : Type*} (A : J → ℕ → ℝ) (t : ℕ → ℕ)
    (pos : ℕ → J) (j : J) : 𝕜 :=
  @dite _ (∃ s : ℕ, j = pos s) (Classical.propDecidable _)
    (fun h ↦ (((((2 : ℝ) ^ (Classical.choose h + 1) *
      A (pos (Classical.choose h)) (t (Classical.choose h)))⁻¹ : ℝ) : ℝ) : 𝕜))
    (fun _ ↦ 0)

private lemma kotheSeqWitness_apply_pos {J : Type*} (A : J → ℕ → ℝ) (t : ℕ → ℕ)
    {pos : ℕ → J} (hpos : Function.Injective pos) (s : ℕ) :
    kotheSeqWitness (𝕜 := 𝕜) A t pos (pos s) =
      ((((2 : ℝ) ^ (s + 1) * A (pos s) (t s))⁻¹ : ℝ) : 𝕜) := by
  classical
  dsimp only [kotheSeqWitness]
  split_ifs with h
  · rw [hpos (Classical.choose_spec h).symm]
  · exact absurd ⟨s, rfl⟩ h

private lemma kotheSeqWitness_norm_pos {J : Type*} {A : J → ℕ → ℝ} (hA : ∀ j k, 0 < A j k)
    (t : ℕ → ℕ) {pos : ℕ → J} (hpos : Function.Injective pos) (s : ℕ) :
    ‖kotheSeqWitness (𝕜 := 𝕜) A t pos (pos s)‖ =
      ((2 : ℝ) ^ (s + 1) * A (pos s) (t s))⁻¹ := by
  rw [kotheSeqWitness_apply_pos A t hpos s, RCLike.norm_ofReal, abs_of_nonneg]
  exact inv_nonneg.mpr (mul_nonneg (by positivity) (hA _ _).le)

private lemma isKotheSeq_kotheSeqWitness {J : Type*} {A : J → ℕ → ℝ} {p : ℝ}
    [h : ValidParams A p] (hA_pos : ∀ j k, 0 < A j k)
    {t : ℕ → ℕ} (ht : StrictMono t) {pos : ℕ → J} (hpos : Function.Injective pos) :
    IsKotheSeq 𝕜 A p (kotheSeqWitness (𝕜 := 𝕜) A t pos) := by
  classical
  let x : J → 𝕜 := kotheSeqWitness (𝕜 := 𝕜) A t pos
  rcases h.exponent_valid with rfl | hp1
  · rw [isKotheSeq_zero_iff]; intro ℓ
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨s₁, hs₁⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    let N : ℕ := max ℓ s₁
    let S : Finset J := (Finset.range N).image pos
    refine Filter.mem_cofinite.mpr ((S.finite_toSet).subset fun j hj ↦ ?_)
    by_contra hjS
    have hlt : ‖x j‖ * A j ℓ < ε := by
      by_cases hex : ∃ s : ℕ, j = pos s
      · obtain ⟨s, rfl⟩ := hex
        have hsN : N ≤ s := by
          by_contra! hlt_N
          exact hjS (Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hlt_N, rfl⟩)
        have hℓt : ℓ ≤ t s := (le_max_left ℓ s₁ |>.trans hsN).trans (ht.id_le s)
        have hs1 : s₁ ≤ s := (le_max_right ℓ s₁).trans hsN
        rw [kotheSeqWitness_norm_pos hA_pos t hpos s]
        have hinv0 : 0 ≤ ((2 : ℝ) ^ (s + 1) * A (pos s) (t s))⁻¹ :=
          inv_nonneg.mpr (mul_nonneg (by positivity) (hA_pos _ _).le)
        calc ((2 : ℝ) ^ (s + 1) * A (pos s) (t s))⁻¹ * A (pos s) ℓ
            ≤ ((2 : ℝ) ^ (s + 1) * A (pos s) (t s))⁻¹ * A (pos s) (t s) :=
              mul_le_mul_of_nonneg_left (h.isKotheMatrix.monotone (pos s) hℓt) hinv0
          _ = ((2 : ℝ) ^ (s + 1))⁻¹ := by
              rw [mul_inv, mul_assoc, inv_mul_cancel₀ (hA_pos _ _).ne', mul_one]
          _ = (1 / 2 : ℝ) ^ (s + 1) := by rw [one_div, inv_pow]
          _ ≤ (1 / 2 : ℝ) ^ s₁ := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ < ε := hs₁
      · have hx0 : x j = 0 := by
          dsimp only [x, kotheSeqWitness]
          split_ifs
          rfl
        rw [hx0, norm_zero, zero_mul]; exact hε
    exact hj (by
      simpa only [Set.mem_ofPred_eq, Real.dist_eq, sub_zero,
        (abs_of_nonneg (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg _ _)))] using hlt)
  · rw [isKotheSeq_of_one_le_iff hp1]; intro ℓ
    let g : J → ℝ := fun j ↦ (‖x j‖ * A j ℓ) ^ p
    let S₁ : Finset J := (Finset.range ℓ).image pos
    let r : ℝ := (2 : ℝ) ^ (-p)
    have hr_nonneg : 0 ≤ r := Real.rpow_nonneg (by norm_num) (-p)
    have hr_lt : r < 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_lt
        (by norm_num : (1 : ℝ) < 2) (by linarith : -p < 0)
    have hsum_r : Summable (fun s : ℕ ↦ r ^ (s + 1)) :=
      (summable_geometric_of_lt_one hr_nonneg hr_lt).mul_right r |>.congr fun s ↦ by
        rw [pow_succ]
    refine summable_of_sum_le (fun j ↦ Real.rpow_nonneg
      (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg _ _)) p) (c := (∑ j ∈ S₁, g j) +
        ∑' s : ℕ, r ^ (s + 1)) fun u ↦ ?_
    have hu_split : ∑ j ∈ u, g j = (∑ j ∈ u ∩ S₁, g j) + ∑ j ∈ u \ S₁, g j := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ ha hb ↦
        (Finset.mem_sdiff.mp hb).2 (Finset.mem_inter.mp ha).2)]
      congr 1; ext a; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have h1 : ∑ j ∈ u ∩ S₁, g j ≤ ∑ j ∈ S₁, g j :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        fun _ _ _ ↦ Real.rpow_nonneg (mul_nonneg (norm_nonneg _) (h.isKotheMatrix.nonneg _ _)) p
    let u₂ : Finset J := (u \ S₁).filter (fun j ↦ ∃ s : ℕ, j = pos s)
    let idx : J → ℕ := fun j ↦ if h : ∃ s : ℕ, j = pos s then Classical.choose h else 0
    have hidx_pos : ∀ j ∈ u₂, pos (idx j) = j := fun j hj ↦ by
      have hex : ∃ s : ℕ, j = pos s := (Finset.mem_filter.mp hj).2
      dsimp only [idx]
      rw [dite_eq_left hex]
      exact (Classical.choose_spec hex).symm
    have hidx_inj : Set.InjOn idx u₂ := fun a ha b hb hab ↦ by
      rw [← hidx_pos a ha, hab, hidx_pos b hb]
    have h2 : ∑ j ∈ u \ S₁, g j ≤ ∑' s : ℕ, r ^ (s + 1) := by
      calc ∑ j ∈ u \ S₁, g j
          = ∑ j ∈ u₂, g j := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hjn ↦ ?_
            have hex : ¬ ∃ s : ℕ, j = pos s := fun h' ↦ hjn (Finset.mem_filter.mpr ⟨hj, h'⟩)
            have hx0 : x j = 0 := by
              dsimp only [x, kotheSeqWitness]
              split_ifs
              rfl
            have hp0 : p ≠ 0 := by linarith
            simp only [g, hx0, norm_zero, zero_mul, Real.zero_rpow hp0]
        _ ≤ ∑ j ∈ u₂, r ^ (idx j + 1) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hs_ge : ℓ ≤ idx j := by
              by_contra! hs_lt
              have hjS : j ∈ S₁ := Finset.mem_image.mpr
                ⟨idx j, Finset.mem_range.mpr hs_lt, hidx_pos j hj⟩
              exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).2 hjS
            have hℓt : ℓ ≤ t (idx j) := hs_ge.trans (ht.id_le (idx j))
            nth_rw 1 [← hidx_pos j hj]; dsimp only [g, x]
            rw [kotheSeqWitness_norm_pos hA_pos t hpos (idx j)]
            have hinv0 : 0 ≤ ((2 : ℝ) ^ (idx j + 1) * A (pos (idx j)) (t (idx j)))⁻¹ :=
              inv_nonneg.mpr (mul_nonneg (by positivity) (hA_pos _ _).le)
            have hle_half : ((2 : ℝ) ^ (idx j + 1) * A (pos (idx j)) (t (idx j)))⁻¹ *
                A (pos (idx j)) ℓ ≤ ((2 : ℝ) ^ (idx j + 1))⁻¹ := by
              calc ((2 : ℝ) ^ (idx j + 1) * A (pos (idx j)) (t (idx j)))⁻¹ * A (pos (idx j)) ℓ
                  ≤ ((2 : ℝ) ^ (idx j + 1) * A (pos (idx j)) (t (idx j)))⁻¹ *
                      A (pos (idx j)) (t (idx j)) :=
                    mul_le_mul_of_nonneg_left
                      (h.isKotheMatrix.monotone (pos (idx j)) hℓt) hinv0
                _ = ((2 : ℝ) ^ (idx j + 1))⁻¹ := by
                    rw [mul_inv, mul_assoc, inv_mul_cancel₀ (hA_pos _ _).ne', mul_one]
            calc (((2 : ℝ) ^ (idx j + 1) * A (pos (idx j)) (t (idx j)))⁻¹ *
                    A (pos (idx j)) ℓ) ^ p
                ≤ (((2 : ℝ) ^ (idx j + 1))⁻¹) ^ p :=
                  Real.rpow_le_rpow (mul_nonneg hinv0 (hA_pos _ _).le) hle_half (by linarith)
              _ = r ^ (idx j + 1) := by
                  rw [← Real.rpow_natCast (2 : ℝ) (idx j + 1),
                    ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
                    ← Real.rpow_mul (by norm_num),
                    ← Real.rpow_natCast r (idx j + 1),
                    show r = (2 : ℝ) ^ (-p) from rfl, ← Real.rpow_mul (by norm_num)]
                  congr 1; ring
        _ = ∑ s ∈ u₂.image idx, r ^ (s + 1) :=
            (Finset.sum_image (f := fun s ↦ r ^ (s + 1)) hidx_inj).symm
        _ ≤ ∑' s : ℕ, r ^ (s + 1) := hsum_r.sum_le_tsum _ fun _ _ ↦ pow_nonneg hr_nonneg _
    linarith

end KotheShiftBridges

section KotheMainTheorems

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma kotheUni_pow_matrix_bound {A : ℕ → ℕ → ℝ} {p : ℝ} [h : ValidParams A p]
    (hA_pos : ∀ j k, 0 < A j k) (w : ℕ → 𝕜) (hBw : UniBwDefined A (shiftWeightNat w))
    (k : ℕ) :
    ∃ (r : ℕ → ℕ) (C : ℕ → ℝ), StrictMono r ∧ (∀ n, 0 < C n) ∧
      ∀ (n : ℕ) {i j : ℕ}, i ≤ j → j - i + 1 = n →
        A i k * (∏ q ∈ Finset.Icc i j, ‖w q‖) / A (j + 1) (r n) ≤ C n := by
  let B := uniWeightedBackwardShiftCLM (A := A) (p := p) (shiftWeightNat w) hBw
  choose m₀ C₀ hC₀ hbd₀ using fun n : ℕ ↦
    exists_seminorm_bound_of_continuous (B ^ n : KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p) k
  let r : ℕ → ℕ := Nat.rec (m₀ 0) fun n prev ↦ max (m₀ (n + 1)) (prev + 1)
  have hr_mono : StrictMono r := strictMono_nat_of_lt_succ fun n ↦
    lt_of_lt_of_le (Nat.lt_succ_self (r n)) (le_max_right (m₀ (n + 1)) (r n + 1))
  have hm_le (n : ℕ) : m₀ n ≤ r n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left (m₀ (n + 1)) (r n + 1)
  let C : ℕ → ℝ := fun n ↦ max (C₀ n) 1
  refine ⟨r, C, hr_mono, fun n ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun n i j hij hn ↦ ?_⟩
  subst hn
  have hle := hbd₀ (j - i + 1) (single (j + 1) (1 : 𝕜))
  have hpow : ((B ^ (j - i + 1)) (single (j + 1) (1 : 𝕜))) =
      (∏ q ∈ Finset.Icc i j, w q) • single (A := A) (p := p) i (1 : 𝕜) :=
    uniShift_pow_single_Icc w hBw hij
  rw [hpow, smul_single_one, seminorm_single, seminorm_single, norm_one, one_mul, norm_prod] at hle
  have hle' : A i k * (∏ q ∈ Finset.Icc i j, ‖w q‖) ≤ C (j - i + 1) * A (j + 1) (r (j - i + 1)) :=
    calc A i k * (∏ q ∈ Finset.Icc i j, ‖w q‖)
        = (∏ q ∈ Finset.Icc i j, ‖w q‖) * A i k := mul_comm _ _
      _ ≤ C₀ (j - i + 1) * A (j + 1) (m₀ (j - i + 1)) := hle
      _ ≤ C (j - i + 1) * A (j + 1) (m₀ (j - i + 1)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (hA_pos _ _).le
      _ ≤ C (j - i + 1) * A (j + 1) (r (j - i + 1)) :=
          mul_le_mul_of_nonneg_left (h.isKotheMatrix.monotone _ (hm_le _))
            (lt_of_lt_of_le zero_lt_one (le_max_right (C₀ _) 1)).le
  exact (div_le_iff₀ (hA_pos _ _)).mpr hle'

private lemma kotheBi_pow_matrix_bound {A : ℤ → ℕ → ℝ} {p : ℝ} [h : ValidParams A p]
    (hA_pos : ∀ j k, 0 < A j k) (w : ℤ → 𝕜) (hBw : BwDefined A (shiftWeightInt w))
    (k : ℕ) :
    ∃ (r : ℕ → ℕ) (C : ℕ → ℝ), StrictMono r ∧ (∀ n, 0 < C n) ∧
      ∀ (n : ℕ) {i j : ℤ}, i ≤ j → (j - i).toNat + 1 = n →
        A i k * (∏ q ∈ Finset.Icc i j, ‖w q‖) / A (j + 1) (r n) ≤ C n := by
  let B := biWeightedBackwardShiftCLM (A := A) (p := p) (shiftWeightInt w) hBw
  choose m₀ C₀ hC₀ hbd₀ using fun n : ℕ ↦
    exists_seminorm_bound_of_continuous (B ^ n : KotheSeqSpace 𝕜 A p →L[𝕜] KotheSeqSpace 𝕜 A p) k
  let r : ℕ → ℕ := Nat.rec (m₀ 0) fun n prev ↦ max (m₀ (n + 1)) (prev + 1)
  have hr_mono : StrictMono r := strictMono_nat_of_lt_succ fun n ↦
    lt_of_lt_of_le (Nat.lt_succ_self (r n)) (le_max_right (m₀ (n + 1)) (r n + 1))
  have hm_le (n : ℕ) : m₀ n ≤ r n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_max_left (m₀ (n + 1)) (r n + 1)
  let C : ℕ → ℝ := fun n ↦ max (C₀ n) 1
  refine ⟨r, C, hr_mono, fun n ↦ lt_of_lt_of_le zero_lt_one (le_max_right _ _),
    fun n i j hij hn ↦ ?_⟩
  subst hn
  have hle := hbd₀ ((j - i).toNat + 1) (single (j + 1) (1 : 𝕜))
  have hpow : ((B ^ ((j - i).toNat + 1)) (single (j + 1) (1 : 𝕜))) =
      (∏ q ∈ Finset.Icc i j, w q) • single (A := A) (p := p) i (1 : 𝕜) :=
    biShift_pow_single_Icc w hBw hij
  rw [hpow, smul_single_one, seminorm_single, seminorm_single, norm_one, one_mul, norm_prod] at hle
  have hle' : A i k * (∏ q ∈ Finset.Icc i j, ‖w q‖) ≤
      C ((j - i).toNat + 1) * A (j + 1) (r ((j - i).toNat + 1)) :=
    calc A i k * (∏ q ∈ Finset.Icc i j, ‖w q‖)
        = (∏ q ∈ Finset.Icc i j, ‖w q‖) * A i k := mul_comm _ _
      _ ≤ C₀ ((j - i).toNat + 1) * A (j + 1) (m₀ ((j - i).toNat + 1)) := hle
      _ ≤ C ((j - i).toNat + 1) * A (j + 1) (m₀ ((j - i).toNat + 1)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (hA_pos _ _).le
      _ ≤ C ((j - i).toNat + 1) * A (j + 1) (r ((j - i).toNat + 1)) :=
          mul_le_mul_of_nonneg_left (h.isKotheMatrix.monotone _ (hm_le _))
            (lt_of_lt_of_le zero_lt_one (le_max_right (C₀ _) 1)).le
  exact (div_le_iff₀ (hA_pos _ _)).mpr hle'

/-- **Theorem `Kothe-LY-T1`** (`main.tex` lines 1097--1106): let $A = (a_{j,k})$ be a K\"othe
matrix on $\mathbb{N}$ with positive entries, $p \in \{0\} \cup [1, \infty)$, and $w$ a sequence
of nonzero scalars such that the unilateral weighted backward shift $B_w$ is well-defined on
$\lambda_p(A, \mathbb{N})$. Then $B_w$ is Li--Yorke chaotic if and only if there exists $k \in
\mathbb{N}$ such that $\sup \{ a_{i,k} |w_i \cdots w_j| / a_{j+1,\ell} : i \le j \} = \infty$
for all $\ell \in \mathbb{N}$. -/
theorem kotheLYT1 (A : ℕ → ℕ → ℝ) {p : ℝ} [h : ValidParams A p]
    (hA_pos : ∀ j k, 0 < A j k) (w : ℕ → 𝕜) (_hw : ∀ n : ℕ, w n ≠ 0)
    (hBw : UniBwDefined A (shiftWeightNat w)) :
    IsLiYorkeChaotic (uniWeightedBackwardShiftCLM (A := A) (p := p) (shiftWeightNat w) hBw) ↔
      ∃ k : ℕ, ∀ ℓ : ℕ, ¬ BddAbove (Set.range fun q : {q : ℕ × ℕ // q.1 ≤ q.2} ↦
        A q.1.1 k * (∏ r ∈ Finset.Icc q.1.1 q.1.2, ‖w r‖) / A (q.1.2 + 1) ℓ) := by
  let _ := isFrechetSequenceSpace (𝕜 := 𝕜) A p
  let _ := hasCanonicalBasisNat (𝕜 := 𝕜) A p
  have : Uncountable 𝕜 := uncountable_of_rcLike 𝕜
  let B := uniWeightedBackwardShiftCLM (A := A) (p := p) (shiftWeightNat w) hBw
  constructor
  · intro hLY
    by_contra! hall
    obtain ⟨x, hx_irr⟩ := (isLiYorkeChaotic_iff_exists_isIrregularVector B).mp hLY
    obtain ⟨_, k, hk_unb⟩ := (isIrregularVector_iff_withSeminorms (withSeminorms 𝕜 A p) B x).mp
      hx_irr
    obtain ⟨ℓ, D₀, hD₀⟩ := hall k
    let D : ℝ := max D₀ 0
    have hD0 : 0 ≤ D := le_max_right D₀ 0
    have hle_mat : ∀ i j : ℕ, i ≤ j →
        A i k * (∏ r ∈ Finset.Icc i j, ‖w r‖) ≤ D * A (j + 1) ℓ := fun i j hij ↦
      (div_le_iff₀ (hA_pos (j + 1) ℓ)).mp ((hD₀ ⟨⟨(i, j), hij⟩, rfl⟩).trans (le_max_left D₀ 0))
    refine hk_unb ⟨max (seminorm 𝕜 A p k x) (D * seminorm 𝕜 A p ℓ x), ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => simp
    | succ m =>
      have hsem_le := seminorm_comp_weighted_le (𝕜 := 𝕜) (A := A) (p := p)
        (σ := fun j : ℕ ↦ j + m + 1) (fun _ _ h1 ↦ by dsimp only at h1; omega)
        (c := fun j : ℕ ↦ ∏ r ∈ Finset.Icc j (j + m), w r) (k := k) (m := ℓ) hD0
        (fun j ↦ by rw [norm_prod]; exact hle_mat j (j + m) (Nat.le_add_right j m))
        (x := x) (y := (B ^ (m + 1)) x) (uniShift_pow_apply_Icc w hBw m x)
      exact hsem_le.trans (le_max_right _ _)
  · rintro ⟨k, hk_unb⟩
    classical
    obtain ⟨r, C, hr_mono, hC_pos, hF1⟩ := kotheUni_pow_matrix_bound (p := p) hA_pos w hBw k
    let ratio (i j ℓ : ℕ) : ℝ := A i k * (∏ q ∈ Finset.Icc i j, ‖w q‖) / A (j + 1) ℓ
    have hC_bound : ∀ (N t : ℕ), 1 ≤ N → r N ≤ t →
        ∃ Cmax : ℝ, 0 < Cmax ∧ ∀ i j : ℕ, i ≤ j → j - i + 1 ≤ N → ratio i j t ≤ Cmax := by
      intro N t hN hrt
      let s := Finset.Icc 1 N
      have hs_ne : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
      refine ⟨s.sup' hs_ne C, lt_of_lt_of_le (hC_pos 1)
        (Finset.le_sup' C (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)), fun i j hij hlen ↦ ?_⟩
      have hle_r : A (j + 1) (r (j - i + 1)) ≤ A (j + 1) t :=
        h.isKotheMatrix.monotone (j + 1) ((hr_mono.monotone hlen).trans hrt)
      have hdiv_le : ratio i j t ≤ ratio i j (r (j - i + 1)) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (hA_pos i k).le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
          (hA_pos _ _) hle_r
      exact hdiv_le.trans ((hF1 (j - i + 1) hij rfl).trans
        (Finset.le_sup' C (Finset.mem_Icc.mpr ⟨by omega, hlen⟩)))
    have hstep (s t_prev n_prev : ℕ) (j_seen : Finset ℕ) :
        ∃ (t_next i_next j_next : ℕ),
          t_prev < t_next ∧ i_next ≤ j_next ∧ n_prev < j_next - i_next + 1 ∧
          j_next ∉ j_seen ∧ (2 : ℝ) ^ (s + 1) < ratio i_next j_next t_next := by
      let t' : ℕ := max t_prev (r (n_prev + 1)) + 1
      obtain ⟨Cmax, _, hCmax⟩ := hC_bound (n_prev + 1) t' (by omega)
        (le_trans (le_max_right _ _) (Nat.le_succ _))
      have hK : ∀ j : ℕ, ∃ K : ℝ, ∀ i : ℕ, i ≤ j → ratio i j t' ≤ K := fun j ↦
        ⟨(Finset.Icc 0 j).sup' ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le j⟩⟩
          (fun i ↦ ratio i j t'), fun i hij ↦
            Finset.le_sup' (fun i ↦ ratio i j t') (Finset.mem_Icc.mpr ⟨Nat.zero_le i, hij⟩)⟩
      let K : ℕ → ℝ := fun j ↦ Classical.choose (hK j)
      let Kbound : ℝ := if hne : j_seen.Nonempty then j_seen.sup' hne K else 0
      let Bnd : ℝ := max Cmax (max Kbound ((2 : ℝ) ^ (s + 1)))
      have hex : ∃ (i' j' : ℕ), i' ≤ j' ∧ Bnd < ratio i' j' t' := by
        by_contra! hall
        exact hk_unb t' ⟨Bnd, by rintro _ ⟨⟨⟨i', j'⟩, hij'⟩, rfl⟩; exact hall i' j' hij'⟩
      obtain ⟨i', j', hij', hgt⟩ := hex
      have hnot : j' ∉ j_seen := fun hj ↦ by
        have hj_le : ratio i' j' t' ≤ Kbound := by
          have hne : j_seen.Nonempty := ⟨j', hj⟩
          dsimp only [Kbound]; rw [dite_eq_left hne]
          exact (Classical.choose_spec (hK j') i' hij').trans (Finset.le_sup' K hj)
        exact not_lt_of_ge hj_le ((le_max_left _ _ |>.trans (le_max_right Cmax _)).trans_lt hgt)
      have hn_gt : n_prev < j' - i' + 1 := by
        by_contra! hn_le
        exact not_lt_of_ge (hCmax i' j' hij' (by omega)) ((le_max_left Cmax _).trans_lt hgt)
      exact ⟨t', i', j', lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self _),
        hij', hn_gt, hnot, (le_max_right Kbound _ |>.trans (le_max_right Cmax _)).trans_lt hgt⟩
    let stepFn (s t_prev n_prev : ℕ) (j_seen : Finset ℕ) : ℕ × ℕ × ℕ :=
      ⟨Classical.choose (hstep s t_prev n_prev j_seen),
        Classical.choose (Classical.choose_spec (hstep s t_prev n_prev j_seen)),
        Classical.choose (Classical.choose_spec (Classical.choose_spec
          (hstep s t_prev n_prev j_seen)))⟩
    let p0 := stepFn 0 0 0 ∅
    let build : ℕ → (ℕ × ℕ × ℕ × Finset ℕ) :=
      Nat.rec (p0.1, p0.2.1, p0.2.2, {p0.2.2}) fun s prev ↦
        let ps := stepFn (s + 1) prev.1 (prev.2.2.1 - prev.2.1 + 1) prev.2.2.2
        (ps.1, ps.2.1, ps.2.2, insert ps.2.2 prev.2.2.2)
    have hbuild_spec (s : ℕ) :
        let b := build s
        b.2.1 ≤ b.2.2.1 ∧ (2 : ℝ) ^ (s + 1) < ratio b.2.1 b.2.2.1 b.1 ∧
          b.2.2.1 ∈ b.2.2.2 := by
      cases s with
      | zero =>
        have h0 := Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (hstep 0 0 0 ∅)))
        exact ⟨h0.2.1, h0.2.2.2.2, Finset.mem_singleton_self _⟩
      | succ s =>
        have hs := Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (hstep (s + 1) (build s).1
            ((build s).2.2.1 - (build s).2.1 + 1) (build s).2.2.2)))
        exact ⟨hs.2.1, hs.2.2.2.2, Finset.mem_insert_self _ _⟩
    let tSeq : ℕ → ℕ := fun s ↦ (build s).1
    let iSeq : ℕ → ℕ := fun s ↦ (build s).2.1
    let jSeq : ℕ → ℕ := fun s ↦ (build s).2.2.1
    let nSeq : ℕ → ℕ := fun s ↦ jSeq s - iSeq s + 1
    have ht_mono : StrictMono tSeq := strictMono_nat_of_lt_succ fun s ↦
      (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hstep (s + 1) (build s).1
          ((build s).2.2.1 - (build s).2.1 + 1) (build s).2.2.2)))).1
    have hn_mono : StrictMono nSeq := strictMono_nat_of_lt_succ fun s ↦
      (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hstep (s + 1) (build s).1
          ((build s).2.2.1 - (build s).2.1 + 1) (build s).2.2.2)))).2.2.1
    have hseen_sub : ∀ a b : ℕ, a ≤ b → (build a).2.2.2 ⊆ (build b).2.2.2 := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => exact Subset.rfl
      | succ m _ ih => exact ih.trans (Finset.subset_insert _ _)
    have hj_inj : Function.Injective jSeq := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
        have ha_mem : jSeq a ∈ (build m).2.2.2 :=
          hseen_sub a m (by omega) (hbuild_spec a).2.2
        have hm_not : jSeq (m + 1) ∉ (build m).2.2.2 :=
          (Classical.choose_spec (Classical.choose_spec
            (Classical.choose_spec (hstep (m + 1) (build m).1
              ((build m).2.2.1 - (build m).2.1 + 1) (build m).2.2.2)))).2.2.2.1
        exact hm_not (hab ▸ ha_mem)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
        have hb_mem : jSeq b ∈ (build m).2.2.2 :=
          hseen_sub b m (by omega) (hbuild_spec b).2.2
        have hm_not : jSeq (m + 1) ∉ (build m).2.2.2 :=
          (Classical.choose_spec (Classical.choose_spec
            (Classical.choose_spec (hstep (m + 1) (build m).1
              ((build m).2.2.1 - (build m).2.1 + 1) (build m).2.2.2)))).2.2.2.1
        exact hm_not (hab.symm ▸ hb_mem)
    let pos : ℕ → ℕ := fun s ↦ jSeq s + 1
    have hpos_inj : Function.Injective pos := fun _ _ h1 ↦ hj_inj (Nat.succ.inj h1)
    let x : KotheSeqSpace 𝕜 A p :=
      ⟨kotheSeqWitness (𝕜 := 𝕜) A tSeq pos, isKotheSeq_kotheSeqWitness hA_pos ht_mono hpos_inj⟩
    have hnorm_gt (s : ℕ) : 1 < seminorm 𝕜 A p k ((B ^ nSeq s) x) := by
      have hij_s : iSeq s ≤ jSeq s := (hbuild_spec s).1
      have hcoord_eq : ((B ^ nSeq s) x) (iSeq s) =
          (∏ q ∈ Finset.Icc (iSeq s) (jSeq s), w q) * x (jSeq s + 1) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.succ_ne_zero (jSeq s - iSeq s))
        have hm_eq : nSeq s = m + 1 := hm
        have hj_eq : iSeq s + m = jSeq s := by dsimp only [nSeq] at hm_eq; omega
        rw [hm_eq, uniShift_pow_apply_Icc w hBw m x (iSeq s), hj_eq]
      have hx_norm : ‖x (jSeq s + 1)‖ = ((2 : ℝ) ^ (s + 1) * A (jSeq s + 1) (tSeq s))⁻¹ :=
        kotheSeqWitness_norm_pos hA_pos tSeq hpos_inj s
      have hle_sem := norm_coord_mul_le_seminorm k ((B ^ nSeq s) x) (iSeq s)
      have hmul_gt : 1 < ‖((B ^ nSeq s) x) (iSeq s)‖ * A (iSeq s) k := by
        rw [hcoord_eq, norm_mul, norm_prod, hx_norm]
        have hgt := (hbuild_spec s).2.1
        dsimp only [ratio] at hgt
        rw [lt_div_iff₀ (hA_pos (jSeq s + 1) (tSeq s))] at hgt
        have hgt1 : (1 : ℝ) < (A (iSeq s) k * ∏ q ∈ Finset.Icc (iSeq s) (jSeq s), ‖w q‖) *
            ((2 : ℝ) ^ (s + 1) * A (jSeq s + 1) (tSeq s))⁻¹ := by
          rw [← div_eq_mul_inv, one_lt_div (mul_pos (by positivity) (hA_pos _ _))]
          exact hgt
        refine hgt1.trans_eq ?_; ring
      exact hmul_gt.trans_le hle_sem
    have hnot_lim : ¬ Tendsto (fun n : ℕ ↦ (B ^ n) x) atTop (nhds 0) := fun hlim ↦ by
      have hlim_sem := (hlim.comp hn_mono.tendsto_atTop)
      have ht0 := ((KotheSeqSpace.withSeminorms 𝕜 A p).tendsto_nhds _ 0).mp hlim_sem k 1 zero_lt_one
      obtain ⟨S, hS⟩ := eventually_atTop.mp ht0
      have h1 := hS S le_rfl
      rw [Function.comp_def, sub_zero] at h1
      dsimp only at h1
      exact not_lt_of_gt (hnorm_gt S) h1
    rw [kotheUniShift_eq_paperUniShift w hBw]
    exact (uwbs_isLiYorkeChaotic_iff (𝕜 := 𝕜) (X := KotheSeqSpace 𝕜 A p)
      w _hw (isUniBackwardInv_kothe w hBw)).mpr ⟨x, by
        simpa only [B, kotheUniShift_eq_paperUniShift w hBw] using hnot_lim⟩

/-- Dense Li--Yorke chaos equivalence for `kotheLYT1`. -/
theorem kotheLYT1_isDenselyLiYorkeChaotic_iff (A : ℕ → ℕ → ℝ) {p : ℝ} [ValidParams A p]
    (hA_pos : ∀ j k, 0 < A j k) (w : ℕ → 𝕜) (hw : ∀ n : ℕ, w n ≠ 0)
    (hBw : UniBwDefined A (shiftWeightNat w)) :
    IsDenselyLiYorkeChaotic
        (uniWeightedBackwardShiftCLM (A := A) (p := p) (shiftWeightNat w) hBw) ↔
      ∃ k : ℕ, ∀ ℓ : ℕ, ¬ BddAbove (Set.range fun q : {q : ℕ × ℕ // q.1 ≤ q.2} ↦
        A q.1.1 k * (∏ r ∈ Finset.Icc q.1.1 q.1.2, ‖w r‖) / A (q.1.2 + 1) ℓ) := by
  let _ := isFrechetSequenceSpace (𝕜 := 𝕜) A p
  let _ := hasCanonicalBasisNat (𝕜 := 𝕜) A p
  rw [← kotheLYT1 A (p := p) hA_pos w hw hBw, kotheUniShift_eq_paperUniShift w hBw]
  exact ⟨fun hd ↦ hd.isLiYorkeChaotic, fun hc ↦
    (uwbs (𝕜 := 𝕜) (X := KotheSeqSpace 𝕜 A p) w hw
      (isUniBackwardInv_kothe (A := A) (p := p) w hBw)).elim id fun h0 ↦
      absurd ((uwbs_isLiYorkeChaotic_iff (𝕜 := 𝕜) (X := KotheSeqSpace 𝕜 A p) w hw
        (isUniBackwardInv_kothe (A := A) (p := p) w hBw)).mp hc) (by
        rintro ⟨x, hx⟩; exact hx (h0 x))⟩

/-- **Theorem `Kothe-LY-T2`** (`main.tex` lines 1110--1247): let $A = (a_{j,k})$ be a K\"othe
matrix on $\mathbb{Z}$ with positive entries, $p \in \{0\} \cup [1, \infty)$, and $w$ a sequence
of nonzero scalars such that the bilateral weighted backward shift $B_w$ is well-defined on
$\lambda_p(A, \mathbb{Z})$. Then $B_w$ is Li--Yorke chaotic if and only if
(a) $(a_{-n_i, k} |w_{-n_i} \cdots w_{-1}|)_{i \in \mathbb{N}} \to 0$ for all $k$ along some
strictly increasing sequence $n_i \ge 1$, and
(b) $\exists k, \forall \ell, \sup \{ a_{i,k} |w_i \cdots w_j| / a_{j+1,\ell} : i \le j \} =
\infty$. -/
theorem kotheLYT2 (A : ℤ → ℕ → ℝ) {p : ℝ} [h : ValidParams A p]
    (hA_pos : ∀ j k, 0 < A j k) (w : ℤ → 𝕜) (hw : ∀ n : ℤ, w n ≠ 0)
    (hBw : BwDefined A (shiftWeightInt w)) :
    IsLiYorkeChaotic (biWeightedBackwardShiftCLM (A := A) (p := p) (shiftWeightInt w) hBw) ↔
      (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i, 1 ≤ n i) ∧ ∀ k : ℕ,
        Tendsto (fun i ↦ A (-(n i : ℤ)) k * ∏ r ∈ Finset.Ico (-(n i : ℤ)) 0, ‖w r‖)
          atTop (nhds 0)) ∧
      ∃ k : ℕ, ∀ ℓ : ℕ, ¬ BddAbove (Set.range fun q : {q : ℤ × ℤ // q.1 ≤ q.2} ↦
        A q.1.1 k * (∏ r ∈ Finset.Icc q.1.1 q.1.2, ‖w r‖) / A (q.1.2 + 1) ℓ) := by
  let _ := isFrechetSequenceSpace (𝕜 := 𝕜) A p
  let _ := hasBilateralBasisInt (𝕜 := 𝕜) A p
  have : Uncountable 𝕜 := uncountable_of_rcLike 𝕜
  let B := biWeightedBackwardShiftCLM (A := A) (p := p) (shiftWeightInt w) hBw
  constructor
  · intro hLY
    have hLY' : IsLiYorkeChaotic (paperBiShift (𝕜 := 𝕜) (X := KotheSeqSpace 𝕜 A p) w
        (isBiBackwardInv_kothe w hBw)) := by
      rwa [← kotheBiShift_eq_paperBiShift w hBw]
    obtain ⟨⟨n, hn_mono, hn1, hlim⟩, _⟩ :=
      (bwbsThm (𝕜 := 𝕜) (X := KotheSeqSpace 𝕜 A p) w hw (isBiBackwardInv_kothe w hBw)).mp hLY'
    refine ⟨⟨n, hn_mono, hn1, (kothe_tendsto_neg_subseq_iff w n).mp hlim⟩, ?_⟩
    by_contra! hall
    obtain ⟨x, hx_irr⟩ := (isLiYorkeChaotic_iff_exists_isIrregularVector B).mp hLY
    obtain ⟨_, k, hk_unb⟩ := (isIrregularVector_iff_withSeminorms (withSeminorms 𝕜 A p) B x).mp
      hx_irr
    obtain ⟨ℓ, D₀, hD₀⟩ := hall k
    let D : ℝ := max D₀ 0
    have hD0 : 0 ≤ D := le_max_right D₀ 0
    have hle_mat : ∀ i j : ℤ, i ≤ j →
        A i k * (∏ r ∈ Finset.Icc i j, ‖w r‖) ≤ D * A (j + 1) ℓ := fun i j hij ↦
      (div_le_iff₀ (hA_pos (j + 1) ℓ)).mp ((hD₀ ⟨⟨(i, j), hij⟩, rfl⟩).trans (le_max_left D₀ 0))
    refine hk_unb ⟨max (seminorm 𝕜 A p k x) (D * seminorm 𝕜 A p ℓ x), ?_⟩
    rintro _ ⟨m, rfl⟩
    cases m with
    | zero => simp
    | succ m =>
      have hsem_le := seminorm_comp_weighted_le (𝕜 := 𝕜) (A := A) (p := p)
        (σ := fun j : ℤ ↦ j + (m : ℤ) + 1) (fun _ _ h1 ↦ by dsimp only at h1; omega)
        (c := fun j : ℤ ↦ ∏ r ∈ Finset.Icc j (j + (m : ℤ)), w r) (k := k) (m := ℓ) hD0
        (fun j ↦ by rw [norm_prod]; exact hle_mat j (j + (m : ℤ)) (by omega))
        (x := x) (y := (B ^ (m + 1)) x) (biShift_pow_apply_Icc w hBw m x)
      exact hsem_le.trans (le_max_right _ _)
  · rintro ⟨⟨n_sub, hn_sub_mono, hn_sub_1, hn_sub_lim⟩, ⟨k, hk_unb⟩⟩
    classical
    obtain ⟨r, C, hr_mono, hC_pos, hF1⟩ := kotheBi_pow_matrix_bound (p := p) hA_pos w hBw k
    let ratio (i j : ℤ) (ℓ : ℕ) : ℝ := A i k * (∏ q ∈ Finset.Icc i j, ‖w q‖) / A (j + 1) ℓ
    have hC_bound : ∀ (N t : ℕ), 1 ≤ N → r N ≤ t →
        ∃ Cmax : ℝ, 0 < Cmax ∧ ∀ i j : ℤ, i ≤ j → (j - i).toNat + 1 ≤ N →
          ratio i j t ≤ Cmax := by
      intro N t hN hrt
      let s := Finset.Icc 1 N
      have hs_ne : s.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩
      refine ⟨s.sup' hs_ne C, lt_of_lt_of_le (hC_pos 1)
        (Finset.le_sup' C (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩)), fun i j hij hlen ↦ ?_⟩
      have hle_r : A (j + 1) (r ((j - i).toNat + 1)) ≤ A (j + 1) t :=
        h.isKotheMatrix.monotone (j + 1) ((hr_mono.monotone hlen).trans hrt)
      have hdiv_le : ratio i j t ≤ ratio i j (r ((j - i).toNat + 1)) :=
        div_le_div_of_nonneg_left
          (mul_nonneg (hA_pos i k).le (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
          (hA_pos _ _) hle_r
      exact hdiv_le.trans ((hF1 ((j - i).toNat + 1) hij rfl).trans
        (Finset.le_sup' C (Finset.mem_Icc.mpr ⟨by omega, hlen⟩)))
    have hstep (s t_prev n_prev : ℕ) (j_seen : Finset ℤ) :
        ∃ (t_next : ℕ) (i_next j_next : ℤ),
          t_prev < t_next ∧ i_next ≤ j_next ∧ n_prev < (j_next - i_next).toNat + 1 ∧
          j_next ∉ j_seen ∧ (2 : ℝ) ^ (s + 1) < ratio i_next j_next t_next := by
      let t' : ℕ := max t_prev (r (n_prev + 1)) + 1
      obtain ⟨Cmax, _, hCmax⟩ := hC_bound (n_prev + 1) t' (by omega)
        (le_trans (le_max_right _ _) (Nat.le_succ _))
      by_cases hCase1 : ∃ j₀ : ℤ, ¬ BddAbove (Set.range fun i : {i : ℤ // i ≤ j₀} ↦ ratio i.1 j₀ t')
      · obtain ⟨j₀, hj₀_unb⟩ := hCase1
        let j' : ℤ := (if hne : j_seen.Nonempty then max (j_seen.sup' hne id) j₀ else j₀) + 1
        have hnot : j' ∉ j_seen := fun hj ↦ by
          have hne : j_seen.Nonempty := ⟨j', hj⟩
          have hle : j_seen.sup' hne id < j' := by
            dsimp only [j']; rw [dite_eq_left hne]
            exact lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
          exact not_lt_of_ge (Finset.le_sup' id hj) hle
        have hj₀_lt : j₀ < j' := by
          dsimp only [j']; split_ifs
          · exact lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
          · exact lt_add_one j₀
        let c : ℝ := A (j₀ + 1) t' * (∏ q ∈ Finset.Icc (j₀ + 1) j', ‖w q‖) / A (j' + 1) t'
        have hc_pos : 0 < c := div_pos (mul_pos (hA_pos _ _)
          (Finset.prod_pos fun q _ ↦ norm_pos_iff.mpr (hw q))) (hA_pos _ _)
        have hmul_eq : ∀ i : ℤ, i ≤ j₀ → ratio i j' t' = ratio i j₀ t' * c := fun i hij₀ ↦ by
          dsimp only [ratio, c]
          rw [← prod_Icc_int_split_k (fun q ↦ ‖w q‖) (by omega : i - 1 ≤ j₀)
            (by omega : j₀ ≤ j')]
          have hA_ne : A (j₀ + 1) t' ≠ 0 := (hA_pos _ _).ne'
          field_simp [hA_ne]
        have hj'_unb : ¬ BddAbove (Set.range fun i : {i : ℤ // i ≤ j'} ↦ ratio i.1 j' t') := by
          rintro ⟨Bnd, hBnd⟩
          refine hj₀_unb ⟨Bnd / c, ?_⟩
          rintro _ ⟨⟨i, hij₀⟩, rfl⟩
          have hle := hBnd ⟨⟨i, hij₀.trans hj₀_lt.le⟩, rfl⟩
          dsimp only at hle
          rw [hmul_eq i hij₀] at hle
          exact (le_div_iff₀ hc_pos).mpr hle
        have hex : ∃ i' : ℤ, i' ≤ j' ∧ max Cmax ((2 : ℝ) ^ (s + 1)) < ratio i' j' t' := by
          by_contra! hall
          exact hj'_unb ⟨max Cmax ((2 : ℝ) ^ (s + 1)),
            by rintro _ ⟨⟨i', hi'⟩, rfl⟩; exact hall i' hi'⟩
        obtain ⟨i', hij', hgt⟩ := hex
        have hn_gt : n_prev < (j' - i').toNat + 1 := by
          by_contra! hn_le
          exact not_lt_of_ge (hCmax i' j' hij' (by omega)) ((le_max_left _ _).trans_lt hgt)
        exact ⟨t', i', j', lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self _), hij', hn_gt,
          hnot, (le_max_right _ _).trans_lt hgt⟩
      · push Not at hCase1
        let K : ℤ → ℝ := fun j ↦ Classical.choose (hCase1 j)
        let Kbound : ℝ := if hne : j_seen.Nonempty then j_seen.sup' hne K else 0
        let Bnd : ℝ := max Cmax (max Kbound ((2 : ℝ) ^ (s + 1)))
        have hex : ∃ (i' j' : ℤ), i' ≤ j' ∧ Bnd < ratio i' j' t' := by
          by_contra! hall
          exact hk_unb t' ⟨Bnd, by rintro _ ⟨⟨⟨i', j'⟩, hij'⟩, rfl⟩; exact hall i' j' hij'⟩
        obtain ⟨i', j', hij', hgt⟩ := hex
        have hnot : j' ∉ j_seen := fun hj ↦ by
          have hj_le : ratio i' j' t' ≤ Kbound := by
            have hne : j_seen.Nonempty := ⟨j', hj⟩
            dsimp only [Kbound]; rw [dite_eq_left hne]
            have hK := Classical.choose_spec (hCase1 j')
            exact (hK ⟨⟨i', hij'⟩, rfl⟩).trans (Finset.le_sup' K hj)
          exact not_lt_of_ge hj_le ((le_max_left _ _ |>.trans (le_max_right Cmax _)).trans_lt hgt)
        have hn_gt : n_prev < (j' - i').toNat + 1 := by
          by_contra! hn_le
          exact not_lt_of_ge (hCmax i' j' hij' (by omega)) ((le_max_left Cmax _).trans_lt hgt)
        exact ⟨t', i', j', lt_of_le_of_lt (le_max_left _ _) (Nat.lt_succ_self _),
          hij', hn_gt, hnot, (le_max_right Kbound _ |>.trans (le_max_right Cmax _)).trans_lt hgt⟩
    let stepFn (s t_prev n_prev : ℕ) (j_seen : Finset ℤ) : ℕ × ℤ × ℤ :=
      ⟨Classical.choose (hstep s t_prev n_prev j_seen),
        Classical.choose (Classical.choose_spec (hstep s t_prev n_prev j_seen)),
        Classical.choose (Classical.choose_spec (Classical.choose_spec
          (hstep s t_prev n_prev j_seen)))⟩
    let p0 := stepFn 0 0 0 ∅
    let build : ℕ → (ℕ × ℤ × ℤ × Finset ℤ) :=
      Nat.rec (p0.1, p0.2.1, p0.2.2, {p0.2.2}) fun s prev ↦
        let ps := stepFn (s + 1) prev.1 ((prev.2.2.1 - prev.2.1).toNat + 1) prev.2.2.2
        (ps.1, ps.2.1, ps.2.2, insert ps.2.2 prev.2.2.2)
    have hbuild_spec (s : ℕ) :
        let b := build s
        b.2.1 ≤ b.2.2.1 ∧ (2 : ℝ) ^ (s + 1) < ratio b.2.1 b.2.2.1 b.1 ∧
          b.2.2.1 ∈ b.2.2.2 := by
      cases s with
      | zero =>
        have h0 := Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (hstep 0 0 0 ∅)))
        exact ⟨h0.2.1, h0.2.2.2.2, Finset.mem_singleton_self _⟩
      | succ s =>
        have hs := Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (hstep (s + 1) (build s).1
            (((build s).2.2.1 - (build s).2.1).toNat + 1) (build s).2.2.2)))
        exact ⟨hs.2.1, hs.2.2.2.2, Finset.mem_insert_self _ _⟩
    let tSeq : ℕ → ℕ := fun s ↦ (build s).1
    let iSeq : ℕ → ℤ := fun s ↦ (build s).2.1
    let jSeq : ℕ → ℤ := fun s ↦ (build s).2.2.1
    let nSeq : ℕ → ℕ := fun s ↦ (jSeq s - iSeq s).toNat + 1
    have ht_mono : StrictMono tSeq := strictMono_nat_of_lt_succ fun s ↦
      (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hstep (s + 1) (build s).1
          (((build s).2.2.1 - (build s).2.1).toNat + 1) (build s).2.2.2)))).1
    have hn_mono : StrictMono nSeq := strictMono_nat_of_lt_succ fun s ↦
      (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (hstep (s + 1) (build s).1
          (((build s).2.2.1 - (build s).2.1).toNat + 1) (build s).2.2.2)))).2.2.1
    have hseen_sub : ∀ a b : ℕ, a ≤ b → (build a).2.2.2 ⊆ (build b).2.2.2 := by
      intro a b hab
      induction b, hab using Nat.le_induction with
      | base => exact Subset.rfl
      | succ m _ ih => exact ih.trans (Finset.subset_insert _ _)
    have hj_inj : Function.Injective jSeq := by
      intro a b hab
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
        have ha_mem : jSeq a ∈ (build m).2.2.2 :=
          hseen_sub a m (by omega) (hbuild_spec a).2.2
        have hm_not : jSeq (m + 1) ∉ (build m).2.2.2 :=
          (Classical.choose_spec (Classical.choose_spec
            (Classical.choose_spec (hstep (m + 1) (build m).1
              (((build m).2.2.1 - (build m).2.1).toNat + 1) (build m).2.2.2)))).2.2.2.1
        exact hm_not (hab ▸ ha_mem)
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
        have hb_mem : jSeq b ∈ (build m).2.2.2 :=
          hseen_sub b m (by omega) (hbuild_spec b).2.2
        have hm_not : jSeq (m + 1) ∉ (build m).2.2.2 :=
          (Classical.choose_spec (Classical.choose_spec
            (Classical.choose_spec (hstep (m + 1) (build m).1
              (((build m).2.2.1 - (build m).2.1).toNat + 1) (build m).2.2.2)))).2.2.2.1
        exact hm_not (hab.symm ▸ hb_mem)
    let pos : ℕ → ℤ := fun s ↦ jSeq s + 1
    have hpos_inj : Function.Injective pos := fun _ _ h1 ↦
      hj_inj (by dsimp only [pos] at h1; omega)
    let x : KotheSeqSpace 𝕜 A p :=
      ⟨kotheSeqWitness (𝕜 := 𝕜) A tSeq pos, isKotheSeq_kotheSeqWitness hA_pos ht_mono hpos_inj⟩
    have hnorm_gt (s : ℕ) : 1 < seminorm 𝕜 A p k ((B ^ nSeq s) x) := by
      have hij_s : iSeq s ≤ jSeq s := (hbuild_spec s).1
      have hcoord_eq : ((B ^ nSeq s) x) (iSeq s) =
          (∏ q ∈ Finset.Icc (iSeq s) (jSeq s), w q) * x (jSeq s + 1) := by
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
          (Nat.succ_ne_zero (jSeq s - iSeq s).toNat)
        have hm_eq : nSeq s = m + 1 := hm
        have hj_eq : iSeq s + (m : ℤ) = jSeq s := by dsimp only [nSeq] at hm_eq; omega
        rw [hm_eq, biShift_pow_apply_Icc w hBw m x (iSeq s), hj_eq]
      have hx_norm : ‖x (jSeq s + 1)‖ = ((2 : ℝ) ^ (s + 1) * A (jSeq s + 1) (tSeq s))⁻¹ :=
        kotheSeqWitness_norm_pos hA_pos tSeq hpos_inj s
      have hle_sem := norm_coord_mul_le_seminorm k ((B ^ nSeq s) x) (iSeq s)
      have hmul_gt : 1 < ‖((B ^ nSeq s) x) (iSeq s)‖ * A (iSeq s) k := by
        rw [hcoord_eq, norm_mul, norm_prod, hx_norm]
        have hgt := (hbuild_spec s).2.1
        dsimp only [ratio] at hgt
        rw [lt_div_iff₀ (hA_pos (jSeq s + 1) (tSeq s))] at hgt
        have hgt1 : (1 : ℝ) < (A (iSeq s) k * ∏ q ∈ Finset.Icc (iSeq s) (jSeq s), ‖w q‖) *
            ((2 : ℝ) ^ (s + 1) * A (jSeq s + 1) (tSeq s))⁻¹ := by
          rw [← div_eq_mul_inv, one_lt_div (mul_pos (by positivity) (hA_pos _ _))]
          exact hgt
        refine hgt1.trans_eq ?_; ring
      exact hmul_gt.trans_le hle_sem
    have hnot_lim : ¬ Tendsto (fun n : ℕ ↦ (B ^ n) x) atTop (nhds 0) := fun hlim ↦ by
      have hlim_sem := hlim.comp hn_mono.tendsto_atTop
      have ht0 := ((KotheSeqSpace.withSeminorms 𝕜 A p).tendsto_nhds _ 0).mp hlim_sem k 1 zero_lt_one
      obtain ⟨S, hS⟩ := eventually_atTop.mp ht0
      have h1 := hS S le_rfl
      rw [Function.comp_def, sub_zero] at h1
      dsimp only at h1
      exact not_lt_of_gt (hnorm_gt S) h1
    rw [kotheBiShift_eq_paperBiShift w hBw]
    exact (bwbsThm (𝕜 := 𝕜) (X := KotheSeqSpace 𝕜 A p) w hw (isBiBackwardInv_kothe w hBw)).mpr
      ⟨⟨n_sub, hn_sub_mono, hn_sub_1, (kothe_tendsto_neg_subseq_iff w n_sub).mpr hn_sub_lim⟩,
        ⟨x, by simpa only [B, kotheBiShift_eq_paperBiShift w hBw] using hnot_lim⟩⟩

/-- Dense Li--Yorke chaos equivalence for `kotheLYT2`. -/
theorem kotheLYT2_isDenselyLiYorkeChaotic_iff (A : ℤ → ℕ → ℝ) {p : ℝ} [ValidParams A p]
    (hA_pos : ∀ j k, 0 < A j k) (w : ℤ → 𝕜) (hw : ∀ n : ℤ, w n ≠ 0)
    (hBw : BwDefined A (shiftWeightInt w)) :
    IsDenselyLiYorkeChaotic
        (biWeightedBackwardShiftCLM (A := A) (p := p) (shiftWeightInt w) hBw) ↔
      (∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i, 1 ≤ n i) ∧ ∀ k : ℕ,
        Tendsto (fun i ↦ A (-(n i : ℤ)) k * ∏ r ∈ Finset.Ico (-(n i : ℤ)) 0, ‖w r‖)
          atTop (nhds 0)) ∧
      ∃ k : ℕ, ∀ ℓ : ℕ, ¬ BddAbove (Set.range fun q : {q : ℤ × ℤ // q.1 ≤ q.2} ↦
        A q.1.1 k * (∏ r ∈ Finset.Icc q.1.1 q.1.2, ‖w r‖) / A (q.1.2 + 1) ℓ) := by
  let _ := isFrechetSequenceSpace (𝕜 := 𝕜) A p
  let _ := hasBilateralBasisInt (𝕜 := 𝕜) A p
  rw [← kotheLYT2 A (p := p) hA_pos w hw hBw, kotheBiShift_eq_paperBiShift w hBw]
  refine ⟨fun hd ↦ hd.isLiYorkeChaotic, fun hc ↦ ?_⟩
  obtain ⟨⟨n, hn_mono, hn1, hn_lim⟩, ⟨x, hx⟩⟩ :=
    (bwbsThm (𝕜 := 𝕜) (X := KotheSeqSpace 𝕜 A p) w hw
      (isBiBackwardInv_kothe (A := A) (p := p) w hBw)).mp hc
  exact (bwbs (𝕜 := 𝕜) (X := KotheSeqSpace 𝕜 A p) w hw
    (isBiBackwardInv_kothe (A := A) (p := p) w hBw) ⟨n, hn_mono, hn1, hn_lim⟩).elim
    id fun h0 ↦ absurd (h0 x) hx

end KotheMainTheorems

section Example1

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma uniBwDefined_constOne_of_bdd {w : ℕ → 𝕜}
    (hwb : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) :
    UniBwDefined (constOneMatrix ℕ) (shiftWeightNat w) := by
  obtain ⟨M₀, hM₀⟩ := hwb
  intro k
  refine ⟨0, fun _ h ↦ absurd h one_ne_zero, ?_⟩
  simp only [constOneMatrix_apply]
  rw [iSup_kotheRatio_mul_lt_top_iff (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one)
    (fun _ ↦ norm_nonneg _)]
  exact ⟨max M₀ 0, le_max_right _ _, fun j ↦ by
    simpa only [one_mul, mul_one, shiftWeightNat_succ] using
      (hM₀ ⟨j, rfl⟩).trans (le_max_left M₀ 0)⟩

private lemma bwDefined_constOne_of_bdd {w : ℤ → 𝕜}
    (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) :
    BwDefined (constOneMatrix ℤ) (shiftWeightInt w) := by
  obtain ⟨M₀, hM₀⟩ := hwb
  refine bwDefined_constOne_iff.mpr ⟨max M₀ 0, le_max_right _ _, fun j ↦ ?_⟩
  rw [shiftWeightInt_apply]; exact (hM₀ ⟨j - 1, rfl⟩).trans (le_max_left M₀ 0)

private lemma liminf_ennreal_eq_zero_iff_exists_subseq {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) :
    Filter.liminf (fun n ↦ ENNReal.ofReal (u n)) atTop = 0 ↔
      ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i, 1 ≤ n i) ∧
        Tendsto (fun i ↦ u (n i)) atTop (nhds 0) := by
  rw [ennreal_liminf_eq_zero_iff_frequently]
  constructor
  · intro hfreq
    choose nxt hnxt using fun (k N : ℕ) ↦
      Filter.frequently_atTop.mp (hfreq (1 / ((k : ℝ) + 1)) (by positivity)) N
    let n : ℕ → ℕ := Nat.rec (nxt 0 1) fun k prev ↦ nxt (k + 1) (prev + 1)
    have hn_mono : StrictMono n := strictMono_nat_of_lt_succ fun k ↦
      lt_of_lt_of_le (Nat.lt_succ_self (n k)) (hnxt (k + 1) (n k + 1)).1
    have hn1 : ∀ i, 1 ≤ n i := fun i ↦ by
      cases i with
      | zero => exact (hnxt 0 1).1
      | succ i => exact (hn_mono.monotone (Nat.zero_le (i + 1))).trans' (hnxt 0 1).1
    have hn_bd (i : ℕ) : u (n i) < 1 / ((i : ℝ) + 1) := by
      cases i with
      | zero => exact (hnxt 0 1).2
      | succ i => exact (hnxt (i + 1) (n i + 1)).2
    refine ⟨n, hn_mono, hn1, tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      (fun i ↦ hu (n i)) (fun i ↦ (hn_bd i).le)⟩
  · rintro ⟨n, hn_mono, _, hn_lim⟩ ε hε
    rw [Filter.frequently_atTop]; intro N
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hn_mono.tendsto_atTop.eventually_ge_atTop N)
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp hn_lim ε hε
    refine ⟨n (max K J), hK _ (le_max_left K J), ?_⟩
    have hlt := hJ (max K J) (le_max_right K J)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hu _)] at hlt

/-- **Example 1 ($c_0(\mathbb{N})$)** (`main.tex` lines 1257--1267): for nonzero bounded weights,
`kotheLYT1` on `KotheSeqSpace 𝕜 (constOneMatrix ℕ) 0` recovers `corLYCX1` via `equivC0`. -/
theorem example1_c0UniShiftOp (w : ℕ → 𝕜) (hwb : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖))
    (hw : ∀ n : ℕ, w n ≠ 0) :
    IsLiYorkeChaotic (c0UniShiftOp w hwb) ↔
      ¬ BddAbove (Set.range fun q : {q : ℕ × ℕ // q.1 ≤ q.2} ↦
        ∏ r ∈ Finset.Icc q.1.1 q.1.2, ‖w r‖) := by
  let hBw := uniBwDefined_constOne_of_bdd hwb
  let e : KotheSeqSpace 𝕜 (constOneMatrix ℕ) 0 ≃L[𝕜] C₀(ℕ, 𝕜) := equivC0
  have hconj : c0UniShiftOp w hwb =
      (e : KotheSeqSpace 𝕜 (constOneMatrix ℕ) 0 →L[𝕜] C₀(ℕ, 𝕜)).comp
        ((uniWeightedBackwardShiftCLM (A := constOneMatrix ℕ) (p := 0) (shiftWeightNat w) hBw).comp
          (e.symm : C₀(ℕ, 𝕜) →L[𝕜] KotheSeqSpace 𝕜 (constOneMatrix ℕ) 0)) := by
    ext f j
    simp [e, c0UniShiftOp_apply, uniWeightedBackwardShiftCLM_apply, shiftWeightNat_succ]
  rw [hconj, isLiYorkeChaotic_conj_clm, kotheLYT1 (constOneMatrix ℕ)
    (fun _ _ ↦ zero_lt_one) w hw hBw]
  simp only [constOneMatrix_apply, one_mul, div_one, exists_const, forall_const]

/-- **Example 1 ($c_0(\mathbb{Z})$)** (`main.tex` lines 1257--1267): for nonzero bounded weights,
`kotheLYT2` on `KotheSeqSpace 𝕜 (constOneMatrix ℤ) 0` recovers `corLYCX2` via `equivC0`. -/
theorem example1_c0BiShiftOp (w : ℤ → 𝕜) (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖))
    (hw : ∀ n : ℤ, w n ≠ 0) :
    IsLiYorkeChaotic (c0BiShiftOp w hwb) ↔
      Filter.liminf (fun n : ℕ ↦ ∏ k ∈ Finset.Ico (-(n : ℤ)) 0, (‖w k‖₊ : ℝ≥0∞)) atTop = 0 ∧
      ¬ BddAbove (Set.range fun q : {q : ℤ × ℤ // q.1 ≤ q.2} ↦
        ∏ r ∈ Finset.Icc q.1.1 q.1.2, ‖w r‖) := by
  let hBw := bwDefined_constOne_of_bdd hwb
  let e : KotheSeqSpace 𝕜 (constOneMatrix ℤ) 0 ≃L[𝕜] C₀(ℤ, 𝕜) := equivC0
  have hconj : c0BiShiftOp w hwb =
      (e : KotheSeqSpace 𝕜 (constOneMatrix ℤ) 0 →L[𝕜] C₀(ℤ, 𝕜)).comp
        ((biWeightedBackwardShiftCLM (A := constOneMatrix ℤ) (p := 0) (shiftWeightInt w) hBw).comp
          (e.symm : C₀(ℤ, 𝕜) →L[𝕜] KotheSeqSpace 𝕜 (constOneMatrix ℤ) 0)) := by
    ext f j
    simp [e, c0BiShiftOp_apply, biWeightedBackwardShiftCLM_apply, shiftWeightInt_apply]
  rw [hconj, isLiYorkeChaotic_conj_clm, kotheLYT2 (constOneMatrix ℤ)
    (fun _ _ ↦ zero_lt_one) w hw hBw]
  simp only [constOneMatrix_apply, one_mul, div_one, exists_const, forall_const]
  refine and_congr_left fun _ ↦ ?_
  have hprod_eq (n : ℕ) : (∏ r ∈ Finset.Ico (-(n : ℤ)) 0, (‖w r‖₊ : ℝ≥0∞)) =
      ENNReal.ofReal (∏ r ∈ Finset.Ico (-(n : ℤ)) 0, ‖w r‖) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [← coe_nnNorm (w r), ENNReal.ofReal_coe_nnreal]
  simp_rw [hprod_eq]
  exact (liminf_ennreal_eq_zero_iff_exists_subseq
    (u := fun n : ℕ ↦ ∏ r ∈ Finset.Ico (-(n : ℤ)) 0, ‖w r‖)
    fun n ↦ Finset.prod_nonneg fun r _ ↦ norm_nonneg (w r)).symm

/-- **Example 1 ($\ell^p(\mathbb{N})$)** (`main.tex` lines 1257--1267): for $1 \le p < \infty$ and
nonzero bounded weights, `kotheLYT1` on `KotheSeqSpace 𝕜 (constOneMatrix ℕ) p` recovers `corLY2`
via `equivLp`. -/
theorem example1_lpUniShiftOp {p : ℝ} (hp : 1 ≤ p) (w : ℕ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℕ ↦ ‖w n‖)) (hw : ∀ n : ℕ, w n ≠ 0) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
    IsLiYorkeChaotic (lpUniShiftOp (ENNReal.ofReal p) w hwb) ↔
      ¬ BddAbove (Set.range fun q : {q : ℕ × ℕ // q.1 ≤ q.2} ↦
        ∏ r ∈ Finset.Icc q.1.1 q.1.2, ‖w r‖) := by
  intro _
  let _ : ValidParams (constOneMatrix ℕ) p := validParams_constOne hp
  let hBw := uniBwDefined_constOne_of_bdd hwb
  let e : KotheSeqSpace 𝕜 (constOneMatrix ℕ) p ≃L[𝕜] lp (fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal p) :=
    equivLp hp
  have hconj : lpUniShiftOp (ENNReal.ofReal p) w hwb =
      (e : KotheSeqSpace 𝕜 (constOneMatrix ℕ) p →L[𝕜]
          lp (fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal p)).comp
        ((uniWeightedBackwardShiftCLM (A := constOneMatrix ℕ) (p := p) (shiftWeightNat w) hBw).comp
          (e.symm : lp (fun _ : ℕ ↦ 𝕜) (ENNReal.ofReal p) →L[𝕜]
            KotheSeqSpace 𝕜 (constOneMatrix ℕ) p)) := by
    ext f j
    simp [e, lpUniShiftOp_apply, uniWeightedBackwardShiftCLM_apply, shiftWeightNat_succ]
  rw [hconj, isLiYorkeChaotic_conj_clm, kotheLYT1 (constOneMatrix ℕ)
    (fun _ _ ↦ zero_lt_one) w hw hBw]
  simp only [constOneMatrix_apply, one_mul, div_one, exists_const, forall_const]

/-- **Example 1 ($\ell^p(\mathbb{Z})$)** (`main.tex` lines 1257--1267): for $1 \le p < \infty$ and
nonzero bounded weights, `kotheLYT2` on `KotheSeqSpace 𝕜 (constOneMatrix ℤ) p` recovers `corLY3`
via `equivLp`. -/
theorem example1_lpBiShiftOp {p : ℝ} (hp : 1 ≤ p) (w : ℤ → 𝕜)
    (hwb : BddAbove (Set.range fun n : ℤ ↦ ‖w n‖)) (hw : ∀ n : ℤ, w n ≠ 0) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := ⟨by simpa using ENNReal.ofReal_le_ofReal hp⟩
    IsLiYorkeChaotic (lpBiShiftOp (ENNReal.ofReal p) w hwb) ↔
      Filter.liminf (fun n : ℕ ↦ ∏ k ∈ Finset.Ico (-(n : ℤ)) 0, (‖w k‖₊ : ℝ≥0∞)) atTop = 0 ∧
      ¬ BddAbove (Set.range fun q : {q : ℤ × ℤ // q.1 ≤ q.2} ↦
        ∏ r ∈ Finset.Icc q.1.1 q.1.2, ‖w r‖) := by
  intro _
  let _ : ValidParams (constOneMatrix ℤ) p := validParams_constOne hp
  let hBw := bwDefined_constOne_of_bdd hwb
  let e : KotheSeqSpace 𝕜 (constOneMatrix ℤ) p ≃L[𝕜] lp (fun _ : ℤ ↦ 𝕜) (ENNReal.ofReal p) :=
    equivLp hp
  have hconj : lpBiShiftOp (ENNReal.ofReal p) w hwb =
      (e : KotheSeqSpace 𝕜 (constOneMatrix ℤ) p →L[𝕜]
          lp (fun _ : ℤ ↦ 𝕜) (ENNReal.ofReal p)).comp
        ((biWeightedBackwardShiftCLM (A := constOneMatrix ℤ) (p := p) (shiftWeightInt w) hBw).comp
          (e.symm : lp (fun _ : ℤ ↦ 𝕜) (ENNReal.ofReal p) →L[𝕜]
            KotheSeqSpace 𝕜 (constOneMatrix ℤ) p)) := by
    ext f j
    simp [e, lpBiShiftOp_apply, biWeightedBackwardShiftCLM_apply, shiftWeightInt_apply]
  rw [hconj, isLiYorkeChaotic_conj_clm, kotheLYT2 (constOneMatrix ℤ)
    (fun _ _ ↦ zero_lt_one) w hw hBw]
  simp only [constOneMatrix_apply, one_mul, div_one, exists_const, forall_const]
  refine and_congr_left fun _ ↦ ?_
  have hprod_eq (n : ℕ) : (∏ r ∈ Finset.Ico (-(n : ℤ)) 0, (‖w r‖₊ : ℝ≥0∞)) =
      ENNReal.ofReal (∏ r ∈ Finset.Ico (-(n : ℤ)) 0, ‖w r‖) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [← coe_nnNorm (w r), ENNReal.ofReal_coe_nnreal]
  simp_rw [hprod_eq]
  exact (liminf_ennreal_eq_zero_iff_exists_subseq
    (u := fun n : ℕ ↦ ∏ r ∈ Finset.Ico (-(n : ℤ)) 0, ‖w r‖)
    fun n ↦ Finset.prod_nonneg fun r _ ↦ norm_nonneg (w r)).symm

end Example1

section Example2

private def ex2Block (k : ℕ) : ℕ := (Nat.sqrt (4 * k + 1) + 1) / 2

/-- Weight sequence of Example 2 (`main.tex` lines 1276--1281): `w (-n) = 1/2` for `n ≥ 0`, and
for `n ≥ 1` the `m`-th block `[m*(m-1)+1, m*(m+1)]` consists of `m` copies of `1/2` followed by
`m` copies of `2`. -/
noncomputable def example2Weight (𝕜 : Type*) [Div 𝕜] [One 𝕜] [OfNat 𝕜 2] (j : ℤ) : 𝕜 :=
  if j ≤ 0 then (1 / 2 : 𝕜)
  else if j.toNat ≤ (ex2Block (j.toNat - 1)) ^ 2 then (1 / 2 : 𝕜) else (2 : 𝕜)

private lemma ex2Block_bounds (k : ℕ) :
    1 ≤ ex2Block k ∧ (ex2Block k - 1) * ex2Block k ≤ k ∧ k < ex2Block k * (ex2Block k + 1) := by
  dsimp only [ex2Block]
  set s := Nat.sqrt (4 * k + 1)
  have hs1 : 1 ≤ s := Nat.sqrt_one ▸ Nat.sqrt_le_sqrt (by omega)
  have hlo : s * s ≤ 4 * k + 1 := Nat.sqrt_le (4 * k + 1)
  have hhi : 4 * k + 1 < (s + 1) * (s + 1) := Nat.lt_succ_sqrt (4 * k + 1)
  set m := (s + 1) / 2
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hcases : s = 2 * m' + 1 ∨ s = 2 * (m' + 1) := by omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [hm', Nat.succ_sub_one]; rcases hcases with h | h <;> nlinarith
  · rw [hm']; rcases hcases with h | h <;> nlinarith

private lemma ex2Block_eq_of_mem {k m : ℕ} (hm : 1 ≤ m) (hlo : (m - 1) * m ≤ k)
    (hhi : k < m * (m + 1)) : ex2Block k = m := by
  obtain ⟨_, hb_lo, hb_hi⟩ := ex2Block_bounds k; set b := ex2Block k; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : b * (b + 1) ≤ (m - 1) * m := Nat.mul_le_mul (by omega) hlt; omega
  · have : m * (m + 1) ≤ (b - 1) * b := Nat.mul_le_mul (by omega) hgt; omega

variable (𝕜 : Type*) [RCLike 𝕜]

private lemma norm_two_rcLike : ‖(2 : 𝕜)‖ = 2 := by
  rw [← Nat.cast_ofNat (R := 𝕜), RCLike.norm_natCast]; norm_num

private lemma example2Weight_ne_zero (j : ℤ) : example2Weight 𝕜 j ≠ 0 := by
  dsimp only [example2Weight]; split_ifs <;> norm_num

private lemma example2Weight_norm_nonpos {j : ℤ} (hj : j ≤ 0) :
    ‖example2Weight 𝕜 j‖ = 1 / 2 := by
  dsimp only [example2Weight]
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, norm_div, norm_one, norm_two_rcLike]

private lemma example2Weight_norm_le_two (j : ℤ) : ‖example2Weight 𝕜 j‖ ≤ 2 := by
  dsimp only [example2Weight]; split_ifs
  · rw [norm_div, norm_one, norm_two_rcLike]; norm_num
  · rw [norm_div, norm_one, norm_two_rcLike]; norm_num
  · rw [norm_two_rcLike]

private lemma example2Weight_norm_half_block {m r : ℕ} (hm : 1 ≤ m)
    (hr_lo : (m - 1) * m + 1 ≤ r) (hr_hi : r ≤ m ^ 2) :
    ‖example2Weight 𝕜 (r : ℤ)‖ = 1 / 2 := by
  have hr1 : 1 ≤ r := by
    have : 1 ≤ m ^ 2 := Nat.one_le_pow 2 m hm
    nlinarith [Nat.sub_le m 1]
  have hr_lt : r - 1 < m * (m + 1) := by nlinarith [Nat.sub_add_cancel hr1]
  have hb : ex2Block (r - 1) = m := ex2Block_eq_of_mem hm (by omega) hr_lt
  dsimp only [example2Weight]
  rw [ite_eq_right_iff.mpr (by omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd (by rw [Int.toNat_natCast, hb]; exact hr_hi) h),
    norm_div, norm_one, norm_two_rcLike]

private lemma example2Weight_norm_two_block {m r : ℕ} (hm : 1 ≤ m)
    (hr_lo : m ^ 2 + 1 ≤ r) (hr_hi : r ≤ m * (m + 1)) :
    ‖example2Weight 𝕜 (r : ℤ)‖ = 2 := by
  have hr1 : 1 ≤ r := by omega
  have hlo' : (m - 1) * m ≤ r - 1 := by
    nlinarith [Nat.sub_add_cancel hm, Nat.sub_add_cancel hr1]
  have hb : ex2Block (r - 1) = m := ex2Block_eq_of_mem hm hlo' (by omega)
  dsimp only [example2Weight]
  rw [ite_eq_right_iff.mpr (by omega),
    ite_eq_right_iff.mpr (by rw [Int.toNat_natCast, hb]; omega), norm_two_rcLike]

/-- Well-definedness of the bilateral weighted backward shift with `example2Weight` on `s(ℤ)`. -/
theorem example2_bwDefined :
    BwDefined rapidlyDecreasingMatrix (shiftWeightInt (example2Weight 𝕜)) := by
  refine (bwDefined_iff_exists_le isKotheMatrix_rapidlyDecreasing.nonneg
    (fun j ↦ by rw [shiftWeightInt_apply]; exact example2Weight_ne_zero 𝕜 _)).mpr fun k ↦ ?_
  refine ⟨k, 2 * (2 : ℝ) ^ (k + 1), by positivity, fun j ↦ ?_⟩
  rw [shiftWeightInt_apply, add_sub_cancel_right, rapidlyDecreasingMatrix_apply,
    rapidlyDecreasingMatrix_apply]
  have habs : |(j : ℝ)| + 1 ≤ 2 * (|((j + 1 : ℤ) : ℝ)| + 1) := by
    have h1 : |(j : ℝ)| ≤ |(j : ℝ) + 1| + 1 := by simpa using abs_add_le ((j : ℝ) + 1) (-1)
    rw [Int.cast_add, Int.cast_one]
    linarith [abs_nonneg ((j : ℝ) + 1)]
  have hpow : (|(j : ℝ)| + 1) ^ (k + 1) ≤
      (2 : ℝ) ^ (k + 1) * (|((j + 1 : ℤ) : ℝ)| + 1) ^ (k + 1) :=
    (pow_le_pow_left₀ (by positivity) habs (k + 1)).trans_eq (mul_pow _ _ _)
  calc (|(j : ℝ)| + 1) ^ (k + 1) * ‖example2Weight 𝕜 j‖
      ≤ (|(j : ℝ)| + 1) ^ (k + 1) * 2 :=
        mul_le_mul_of_nonneg_left (example2Weight_norm_le_two 𝕜 j) (by positivity)
    _ ≤ ((2 : ℝ) ^ (k + 1) * (|((j + 1 : ℤ) : ℝ)| + 1) ^ (k + 1)) * 2 :=
        mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = 2 * (2 : ℝ) ^ (k + 1) * (|((j + 1 : ℤ) : ℝ)| + 1) ^ (k + 1) := by ring

private lemma example2_prod_block_end (m : ℕ) :
    ∏ r ∈ Finset.Icc (1 : ℤ) ((m * (m + 1) : ℕ) : ℤ), ‖example2Weight 𝕜 r‖ = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have hsplit1 := prod_Icc_int_split_k (fun r ↦ ‖example2Weight 𝕜 r‖)
      (a := 1) (m := ((m * (m + 1) : ℕ) : ℤ))
      (b := (((m + 1) * (m + 2) : ℕ) : ℤ))
      (by omega) (by exact_mod_cast (by nlinarith : m * (m + 1) ≤ (m + 1) * (m + 2)))
    have hsplit2 := prod_Icc_int_split_k (fun r ↦ ‖example2Weight 𝕜 r‖)
      (a := ((m * (m + 1) : ℕ) : ℤ) + 1) (m := (((m + 1) ^ 2 : ℕ) : ℤ))
      (b := (((m + 1) * (m + 2) : ℕ) : ℤ))
      (by push_cast; nlinarith)
      (by exact_mod_cast (by nlinarith : (m + 1) ^ 2 ≤ (m + 1) * (m + 2)))
    have hhalf : ∏ r ∈ Finset.Icc (((m * (m + 1) : ℕ) : ℤ) + 1) (((m + 1) ^ 2 : ℕ) : ℤ),
        ‖example2Weight 𝕜 r‖ = (1 / 2 : ℝ) ^ (m + 1) := by
      have h1 : ∀ r ∈ Finset.Icc (((m * (m + 1) : ℕ) : ℤ) + 1) (((m + 1) ^ 2 : ℕ) : ℤ),
          ‖example2Weight 𝕜 r‖ = 1 / 2 := fun r hr ↦ by
        rw [Finset.mem_Icc] at hr
        obtain ⟨r₀, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (by positivity) hr.1)
        have hr' : m * (m + 1) + 1 ≤ r₀ ∧ r₀ ≤ (m + 1) ^ 2 := by exact_mod_cast hr
        exact example2Weight_norm_half_block 𝕜 hm1 (by simpa using hr'.1) hr'.2
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Int.card_Icc,
        show (((m + 1) ^ 2 : ℕ) : ℤ) + 1 - (((m * (m + 1) : ℕ) : ℤ) + 1) =
          ((m + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    have htwo : ∏ r ∈ Finset.Icc ((((m + 1) ^ 2 : ℕ) : ℤ) + 1) (((m + 1) * (m + 2) : ℕ) : ℤ),
        ‖example2Weight 𝕜 r‖ = (2 : ℝ) ^ (m + 1) := by
      have h1 : ∀ r ∈ Finset.Icc ((((m + 1) ^ 2 : ℕ) : ℤ) + 1) (((m + 1) * (m + 2) : ℕ) : ℤ),
          ‖example2Weight 𝕜 r‖ = 2 := fun r hr ↦ by
        rw [Finset.mem_Icc] at hr
        obtain ⟨r₀, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (by positivity) hr.1)
        have hr' : (m + 1) ^ 2 + 1 ≤ r₀ ∧ r₀ ≤ (m + 1) * (m + 2) := by exact_mod_cast hr
        exact example2Weight_norm_two_block 𝕜 hm1 hr'.1
          (by simpa only [show m + 1 + 1 = m + 2 by ring] using hr'.2)
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Int.card_Icc,
        show (((m + 1) * (m + 2) : ℕ) : ℤ) + 1 - ((((m + 1) ^ 2 : ℕ) : ℤ) + 1) =
          ((m + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
    rw [show (m + 1) * (m + 1 + 1) = (m + 1) * (m + 2) by ring, ← hsplit1, ih, one_mul,
      ← hsplit2, hhalf, htwo, ← mul_pow]; norm_num

private lemma example2_prod_pos_le_one (n : ℕ) :
    ∏ r ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖example2Weight 𝕜 r‖ ≤ 1 := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  · obtain ⟨hm1, hm_lo, hm_hi⟩ := ex2Block_bounds (n - 1)
    set m := ex2Block (n - 1)
    by_cases hhalf : n ≤ m ^ 2
    · have hsplit := prod_Icc_int_split_k (fun r ↦ ‖example2Weight 𝕜 r‖)
        (a := 1) (m := (((m - 1) * m : ℕ) : ℤ)) (b := (n : ℤ))
        (by omega) (by exact_mod_cast (by omega : (m - 1) * m ≤ n))
      have h1 : ∀ r ∈ Finset.Icc ((((m - 1) * m : ℕ) : ℤ) + 1) (n : ℤ),
          ‖example2Weight 𝕜 r‖ = 1 / 2 := fun r hr ↦ by
        rw [Finset.mem_Icc] at hr
        obtain ⟨r₀, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (by positivity) hr.1)
        have hr' : (m - 1) * m + 1 ≤ r₀ ∧ r₀ ≤ n := by exact_mod_cast hr
        exact example2Weight_norm_half_block 𝕜 hm1 hr'.1 (hr'.2.trans hhalf)
      have hblk : ∏ r ∈ Finset.Icc (1 : ℤ) (((m - 1) * m : ℕ) : ℤ),
          ‖example2Weight 𝕜 r‖ = 1 := by
        rw [show ((m - 1) * m : ℕ) = (m - 1) * ((m - 1) + 1) by rw [Nat.sub_add_cancel hm1]]
        exact example2_prod_block_end 𝕜 (m - 1)
      rw [← hsplit, hblk, one_mul, Finset.prod_congr rfl h1, Finset.prod_const]
      exact pow_le_one₀ (by norm_num) (by norm_num)
    · have hsplit := prod_Icc_int_split_k (fun r ↦ ‖example2Weight 𝕜 r‖)
        (a := 1) (m := (n : ℤ)) (b := ((m * (m + 1) : ℕ) : ℤ)) (by omega) (by omega)
      have htail_eq : ∏ r ∈ Finset.Icc ((n : ℤ) + 1) ((m * (m + 1) : ℕ) : ℤ),
          ‖example2Weight 𝕜 r‖ =
          (2 : ℝ) ^ (Finset.Icc ((n : ℤ) + 1) ((m * (m + 1) : ℕ) : ℤ)).card := by
        refine (Finset.prod_congr rfl fun r hr ↦ ?_).trans (Finset.prod_const (2 : ℝ))
        rw [Finset.mem_Icc] at hr
        obtain ⟨r₀, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (by positivity) hr.1)
        have hr' : n + 1 ≤ r₀ ∧ r₀ ≤ m * (m + 1) := by exact_mod_cast hr
        exact example2Weight_norm_two_block 𝕜 hm1 (by omega) hr'.2
      have htail_ge : 1 ≤ ∏ r ∈ Finset.Icc ((n : ℤ) + 1) ((m * (m + 1) : ℕ) : ℤ),
          ‖example2Weight 𝕜 r‖ := by
        rw [htail_eq]; exact one_le_pow₀ (by norm_num)
      have h1 : (∏ r ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖example2Weight 𝕜 r‖) * 1 ≤
          (∏ r ∈ Finset.Icc (1 : ℤ) (n : ℤ), ‖example2Weight 𝕜 r‖) *
            ∏ r ∈ Finset.Icc ((n : ℤ) + 1) ((m * (m + 1) : ℕ) : ℤ), ‖example2Weight 𝕜 r‖ :=
        mul_le_mul_of_nonneg_left htail_ge (Finset.prod_nonneg fun r _ ↦ norm_nonneg _)
      rw [mul_one, hsplit, example2_prod_block_end] at h1
      exact h1

/-- **Example 2** (`main.tex` lines 1269--1305): on $s(\mathbb{Z})$, the bilateral weighted
backward shift with `example2Weight` is densely Li--Yorke chaotic (hence Li--Yorke chaotic) yet
not hypercyclic. -/
theorem example2_rapidlyDecreasing_liYorke_not_hypercyclic :
    let B := biWeightedBackwardShiftCLM (A := rapidlyDecreasingMatrix) (p := 1)
      (shiftWeightInt (example2Weight 𝕜)) (example2_bwDefined 𝕜)
    IsDenselyLiYorkeChaotic B ∧ IsLiYorkeChaotic B ∧ ¬ IsHypercyclic B := by
  intro B
  have hA_pos : ∀ j k, 0 < rapidlyDecreasingMatrix j k := fun j k ↦ by
    rw [rapidlyDecreasingMatrix_apply]
    have h0 : (0 : ℝ) ≤ |(j : ℝ)| := abs_nonneg _
    exact pow_pos (by linarith) _
  have ha : ∃ n : ℕ → ℕ, StrictMono n ∧ (∀ i, 1 ≤ n i) ∧ ∀ k : ℕ,
      Tendsto (fun i ↦ rapidlyDecreasingMatrix (-(n i : ℤ)) k *
        ∏ r ∈ Finset.Ico (-(n i : ℤ)) 0, ‖example2Weight 𝕜 r‖) atTop (nhds 0) := by
    refine ⟨fun i ↦ i + 1, fun _ _ h ↦ Nat.add_lt_add_right h 1, fun i ↦ Nat.le_add_left 1 i,
      fun k ↦ ?_⟩
    have hprod_eq (i : ℕ) : ∏ r ∈ Finset.Ico (-((i + 1 : ℕ) : ℤ)) 0, ‖example2Weight 𝕜 r‖ =
        (1 / 2 : ℝ) ^ (i + 1) := by
      have h1 : ∀ r ∈ Finset.Ico (-((i + 1 : ℕ) : ℤ)) 0, ‖example2Weight 𝕜 r‖ = 1 / 2 :=
        fun r hr ↦ example2Weight_norm_nonpos 𝕜 (Finset.mem_Ico.mp hr).2.le
      rw [Finset.prod_congr rfl h1, Finset.prod_const, Int.card_Ico, zero_sub, neg_neg,
        Int.toNat_natCast]
    have hlim_pow : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ n)) atTop (nhds 0) :=
      tendsto_pow_const_mul_const_pow_of_abs_lt_one (k + 1) (by norm_num)
    have hbound (i : ℕ) : rapidlyDecreasingMatrix (-((i + 1 : ℕ) : ℤ)) k *
        ∏ r ∈ Finset.Ico (-((i + 1 : ℕ) : ℤ)) 0, ‖example2Weight 𝕜 r‖ =
        2 * (((i + 2 : ℕ) : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (i + 2)) := by
      rw [hprod_eq i, rapidlyDecreasingMatrix_apply, Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg _), pow_succ (1 / 2 : ℝ) (i + 1)]
      push_cast; ring
    simp_rw [hbound]
    simpa only [Function.comp_def, mul_zero] using
      (hlim_pow.comp (tendsto_add_atTop_nat 2)).const_mul 2
  have hb : ∃ k : ℕ, ∀ ℓ : ℕ, ¬ BddAbove (Set.range fun q : {q : ℤ × ℤ // q.1 ≤ q.2} ↦
      rapidlyDecreasingMatrix q.1.1 k * (∏ r ∈ Finset.Icc q.1.1 q.1.2, ‖example2Weight 𝕜 r‖) /
        rapidlyDecreasingMatrix (q.1.2 + 1) ℓ) := by
    refine ⟨0, fun ℓ ⟨C, hC⟩ ↦ ?_⟩
    have hpow_lim : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (2 * ℓ + 2) / (2 : ℝ) ^ m) atTop (nhds 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt (2 * ℓ + 2) one_lt_two
    have hratio_ge (m : ℕ) (hm : 2 ≤ m) :
        (2 : ℝ) ^ m / ((4 * m : ℝ) ^ (2 * ℓ + 2)) ≤ C := by
      let i : ℤ := ((m ^ 2 + 1 : ℕ) : ℤ)
      let j : ℤ := ((m ^ 2 + m : ℕ) : ℤ)
      have hle := hC ⟨⟨(i, j), by dsimp only [i, j]; omega⟩, rfl⟩
      dsimp only at hle
      have hprod : ∏ r ∈ Finset.Icc i j, ‖example2Weight 𝕜 r‖ = (2 : ℝ) ^ m := by
        have h1 : ∀ r ∈ Finset.Icc i j, ‖example2Weight 𝕜 r‖ = 2 := fun r hr ↦ by
          rw [Finset.mem_Icc] at hr
          dsimp only [i, j] at hr
          have hr0 : (0 : ℤ) ≤ r := le_trans (Int.natCast_nonneg _) hr.1
          obtain ⟨r₀, rfl⟩ := Int.eq_ofNat_of_zero_le hr0
          have hr1 : m ^ 2 + 1 ≤ r₀ := by exact_mod_cast hr.1
          have hr2 : r₀ ≤ m * (m + 1) := by
            have : r₀ ≤ m ^ 2 + m := by exact_mod_cast hr.2
            nlinarith
          exact example2Weight_norm_two_block 𝕜 (by omega) hr1 hr2
        rw [Finset.prod_congr rfl h1, Finset.prod_const, Int.card_Icc,
          show j + 1 - i = (m : ℤ) by dsimp only [i, j]; push_cast; ring, Int.toNat_natCast]
      have hAi : (1 : ℝ) ≤ rapidlyDecreasingMatrix i 0 := by
        rw [rapidlyDecreasingMatrix_apply, zero_add, pow_one]
        have h0 : (0 : ℝ) ≤ |(i : ℝ)| := abs_nonneg _
        linarith
      have hAj_le : rapidlyDecreasingMatrix (j + 1) ℓ ≤ ((4 * m : ℝ) ^ (2 * ℓ + 2)) := by
        have hj1 : |((j + 1 : ℤ) : ℝ)| = (m : ℝ) ^ 2 + (m : ℝ) + 1 := by
          dsimp only [j]; push_cast; rw [abs_of_nonneg (by positivity)]
        rw [rapidlyDecreasingMatrix_apply, hj1]
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hbase : (m : ℝ) ^ 2 + (m : ℝ) + 1 + 1 ≤ (2 * (m : ℝ)) ^ 2 := by nlinarith
        calc (((m : ℝ) ^ 2 + (m : ℝ) + 1 + 1) ^ (ℓ + 1))
            ≤ ((2 * (m : ℝ)) ^ 2) ^ (ℓ + 1) := pow_le_pow_left₀ (by positivity) hbase _
          _ = (2 * (m : ℝ)) ^ (2 * ℓ + 2) := by rw [← pow_mul]; ring_nf
          _ ≤ (4 * (m : ℝ)) ^ (2 * ℓ + 2) :=
              pow_le_pow_left₀ (by positivity) (by linarith) _
      calc (2 : ℝ) ^ m / ((4 * m : ℝ) ^ (2 * ℓ + 2))
          ≤ rapidlyDecreasingMatrix i 0 * (2 : ℝ) ^ m / rapidlyDecreasingMatrix (j + 1) ℓ :=
            div_le_div₀ (by positivity)
              (le_mul_of_one_le_left (by positivity) hAi) (hA_pos _ _) hAj_le
        _ ≤ C := hprod ▸ hle
    have hdiv_ge (m : ℕ) (hm : 2 ≤ m) :
        ((4 : ℝ) ^ (2 * ℓ + 2))⁻¹ * ((m : ℝ) ^ (2 * ℓ + 2) / (2 : ℝ) ^ m)⁻¹ ≤ C := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      refine le_trans (le_of_eq ?_) (hratio_ge m hm)
      rw [mul_pow]; field_simp
    have hlt_inv : (0 : ℝ) < ((max C 1) * (4 : ℝ) ^ (2 * ℓ + 2))⁻¹ := by
      positivity [le_max_right C 1]
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hpow_lim.eventually (Iio_mem_nhds hlt_inv))
    let m := max M 2
    have hm_pos : (0 : ℝ) < ((m : ℝ) ^ (2 * ℓ + 2) / (2 : ℝ) ^ m) := by positivity
    have h1 := hM m (le_max_left M 2)
    have h2 : (max C 1) * (4 : ℝ) ^ (2 * ℓ + 2) <
        ((m : ℝ) ^ (2 * ℓ + 2) / (2 : ℝ) ^ m)⁻¹ := (lt_inv_comm₀ hm_pos (by positivity)).mp h1
    have h3 : max C 1 < ((4 : ℝ) ^ (2 * ℓ + 2))⁻¹ * ((m : ℝ) ^ (2 * ℓ + 2) / (2 : ℝ) ^ m)⁻¹ := by
      rw [inv_mul_eq_div, lt_div_iff₀ (by positivity)]; exact h2
    exact not_lt_of_ge ((hdiv_ge m (le_max_right M 2)).trans (le_max_left C 1)) h3
  have hd : IsDenselyLiYorkeChaotic B :=
    (kotheLYT2_isDenselyLiYorkeChaotic_iff rapidlyDecreasingMatrix hA_pos
      (example2Weight 𝕜) (example2Weight_ne_zero 𝕜) (example2_bwDefined 𝕜)).mpr ⟨ha, hb⟩
  have hnot_hyp : ¬ IsHypercyclic B := fun hhyp ↦ by
    let s0 := seminorm 𝕜 rapidlyDecreasingMatrix 1 0
    let U : Set (KotheSeqSpace 𝕜 rapidlyDecreasingMatrix 1) := {x | s0 x < 1 / 4}
    let V : Set (KotheSeqSpace 𝕜 rapidlyDecreasingMatrix 1) := {x | s0 (x - single 1 1) < 1 / 4}
    have hU_open : IsOpen U :=
      isOpen_lt ((withSeminorms 𝕜 rapidlyDecreasingMatrix 1).continuous_seminorm 0)
        continuous_const
    have hV_open : IsOpen V :=
      isOpen_lt (((withSeminorms 𝕜 rapidlyDecreasingMatrix 1).continuous_seminorm 0).comp
        (continuous_id.sub continuous_const)) continuous_const
    have hU_ne : U.Nonempty := ⟨0, by dsimp only [U, s0]; simp⟩
    have hV_ne : V.Nonempty := ⟨single 1 1, by dsimp only [V, s0]; simp⟩
    obtain ⟨n, _, ⟨u, huU, rfl⟩, huV⟩ := (isTopologicallyTransitive_clm_iff B).mp
      hhyp.isTopologicallyTransitive U V hU_open hU_ne hV_open hV_ne
    have hA10 : rapidlyDecreasingMatrix 1 0 = 2 := by
      rw [rapidlyDecreasingMatrix_apply]; norm_num
    have hsub_le : ‖((B ^ n) u) 1 - 1‖ * 2 < 1 / 4 := by
      have hcoord := norm_coord_mul_le_seminorm (𝕜 := 𝕜) 0 ((B ^ n) u - single (1 : ℤ) (1 : 𝕜)) 1
      rw [coe_sub, single_apply_self, hA10] at hcoord
      exact hcoord.trans_lt huV
    have hge_half : 1 / 2 ≤ ‖((B ^ n) u) 1‖ := by
      have hnorm_sub : ‖(1 : 𝕜)‖ - ‖((B ^ n) u) 1‖ ≤ ‖((B ^ n) u) 1 - 1‖ := by
        simpa only [norm_sub_rev] using norm_sub_norm_le (1 : 𝕜) (((B ^ n) u) 1)
      rw [norm_one] at hnorm_sub; linarith
    have hcoord_n : ‖((B ^ n) u) 1‖ ≤ ‖u (1 + (n : ℤ))‖ := by
      cases n with
      | zero => simp
      | succ m =>
        rw [biShift_pow_apply_Icc (example2Weight 𝕜) (example2_bwDefined 𝕜) m u 1,
          show 1 + (m : ℤ) + 1 = 1 + ((m + 1 : ℕ) : ℤ) by omega, norm_mul, norm_prod]
        have hm1 : (∏ r ∈ Finset.Icc (1 : ℤ) (1 + (m : ℤ)), ‖example2Weight 𝕜 r‖) ≤ 1 := by
          simpa only [show 1 + (m : ℤ) = ((m + 1 : ℕ) : ℤ) by omega] using
            example2_prod_pos_le_one 𝕜 (m + 1)
        exact (mul_le_mul_of_nonneg_right hm1 (norm_nonneg _)).trans (one_mul _).le
    have hAn : (2 : ℝ) ≤ rapidlyDecreasingMatrix (1 + (n : ℤ)) 0 := by
      have h1n : |((1 + (n : ℤ) : ℤ) : ℝ)| = 1 + (n : ℝ) := by
        push_cast; rw [abs_of_nonneg (by positivity)]
      rw [rapidlyDecreasingMatrix_apply, zero_add, pow_one, h1n]
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have h_u_sem := norm_coord_mul_le_seminorm (𝕜 := 𝕜) 0 u (1 + (n : ℤ))
    have hlow : (1 : ℝ) ≤ ‖u (1 + (n : ℤ))‖ * rapidlyDecreasingMatrix (1 + (n : ℤ)) 0 :=
      calc (1 : ℝ) = (1 / 2) * 2 := by norm_num
        _ ≤ ‖u (1 + (n : ℤ))‖ * rapidlyDecreasingMatrix (1 + (n : ℤ)) 0 :=
            mul_le_mul (hge_half.trans hcoord_n) hAn (by norm_num) (norm_nonneg _)
    have hu_lt : s0 u < 1 / 4 := huU
    linarith [h_u_sem.trans_lt hu_lt]
  exact ⟨hd, hd.isLiYorkeChaotic, hnot_hyp⟩

end Example2

end Papers.arxiv_2407_19091
