module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farzan Byramji, Vatsal Jha, Chandrima
   Kayal, Rajat Mittal, "Relations between monotone complexity measures based on decision tree
   complexity", arXiv:2406.07859, https://arxiv.org/abs/2406.07859. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07859.Basic
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Computability.QueryComplexity.Relations
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Algebra.BigOperators.Field

/-!
# Symmetric and Monotone Equality, LP Strong Duality, and KLMY Greedy Hitting Set

This module formalizes:
* **Theorem `thm:symm_monotone`** (`arXiv:2406.07859`, Section 3 & Appendix D):
  for any monotone or symmetric Boolean function `f`,
  `ms(f) = mbs(f) = fmbs(f) = MCC(f)`.
* **LP Strong Duality**: `fbs(f, x) = FC(f, x)` via Farkas' lemma (`Matrix.exists_mulVec_le_iff`).
* **Unconditional KLMY Greedy Hitting Set Bound** ([KLMY21], cited in `arXiv:2406.07859`):
  `MCC(f) ≤ fmbs(f) · (log(spar(f)) + 1)` and `MCC(f) ≤ (1 + (log 2)⁻¹) · fmbs(f) · log(spar(f))`.
* Explicit sparsity and monotone complexity of `OR_n` (Appendix D tightness witness).

## Main results

* `monotone_measures_eq_of_isMonotoneBool_or_isSymmetric`: Theorem `thm:symm_monotone`.
* `fractionalBlockSensitivityAt_eq_fractionalCertificateAt`:
  LP strong duality `fbs(f, x) = FC(f, x)`.
* `sparsity_restrictOnSupport_le`: `spar(f_x) ≤ spar(f)`.
* `monotoneCertificate_le_fmbs_mul_log_sparsity_add_one`: KLMY greedy hitting set bound.
* `monotoneCertificate_le_const_mul_fmbs_mul_log_sparsity`: multiplicative form for `2 ≤ spar(f)`.
* `sparsity_orFun`, `monotoneSensitivity_orFun`, `monotoneCertificate_orFun`: `OR_n` values.
-/

public section

namespace Papers.arxiv_2406_07859

open Finset Matrix Cslib Cslib.BitString Cslib.QueryComplexity

/-! ### Theorem `thm:symm_monotone`: Equality for monotone and symmetric Boolean functions -/

/-- For a monotonically increasing Boolean function `f`, `MCC(f) ≤ ms(f)`. -/
private theorem monotoneCertificate_le_monotoneSensitivity_of_monotone {n : ℕ}
    {f : BooleanFunction n} (hf : Monotone f) :
    monotoneCertificate f ≤ monotoneSensitivity f := by
  classical
  refine monotoneCertificate_le_iff.mpr fun x ↦ ?_
  cases hfx : f x
  · obtain ⟨S, hS, hScard⟩ := exists_isMonotoneCertificate_card_eq f x
    let y : BitString n := fun i ↦ if i ∈ S then false else true
    have hxy : x ≤ y := fun i ↦ by
      cases hxi : x i
      · exact Bool.false_le _
      · have hiS : i ∉ S := fun hi ↦ Bool.false_ne_true ((hS.1 i hi).symm.trans hxi)
        simp [y, hiS]
    have hfy : f y = false := (hS.2 y hxy fun i hi ↦ by simp [y, hi]).trans hfx
    have hsens : ∀ i ∈ S, IsMonotoneSensitiveCoord f y i := by
      intro i hi
      have hyi : y i = false := by simp [y, hi]
      refine ⟨hyi, ?_⟩
      rw [isSensitiveCoord_iff, hyi, Bool.not_false, hfy]
      have hnotcert : ¬IsMonotoneCertificate f x (S.erase i) := by
        intro hc
        have hle := monotoneCertificateAt_le hc
        rw [Finset.card_erase_of_mem hi, hScard] at hle
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i, hi⟩
        omega
      have hex : ∃ z : BitString n, x ≤ z ∧ (∀ j ∈ S.erase i, z j = false) ∧ f z ≠ f x := by
        by_contra hall
        push Not at hall
        exact hnotcert ⟨fun j hj ↦ hS.1 j (Finset.mem_of_mem_erase hj), hall⟩
      obtain ⟨z, _, hz0, hfz_ne⟩ := hex
      have hfz : f z = true := by
        rw [hfx] at hfz_ne
        cases hv : f z <;> simp_all
      have hzy : z ≤ Function.update y i true := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simp
        · by_cases hjS : j ∈ S
          · rw [hz0 j (Finset.mem_erase.mpr ⟨hj, hjS⟩)]; exact Bool.false_le _
          · simp [y, hj, hjS]
      have hfy' : f (Function.update y i true) = true := by
        have hle := hf hzy
        rw [hfz] at hle
        cases hv : f (Function.update y i true)
        · rw [hv] at hle; exact absurd hle (show ¬(true ≤ false) by decide)
        · rfl
      rw [hfy']; decide
    rw [← hScard]
    exact (card_le_monotoneSensitivityAt hsens).trans
      (monotoneSensitivityAt_le_monotoneSensitivity f y)
  · have hcert0 : IsMonotoneCertificate f x ∅ := by
      refine ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun y hxy _ ↦ ?_⟩
      have hle := hf hxy
      rw [hfx] at hle
      cases hv : f y
      · rw [hv] at hle; exact absurd hle (show ¬(true ≤ false) by decide)
      · exact hfx.symm
    exact ((monotoneCertificateAt_le hcert0).trans_eq Finset.card_empty).trans (Nat.zero_le _)

/-- For any monotone (increasing or decreasing) Boolean function `f`, `ms(f) = MCC(f)`. -/
theorem monotoneSensitivity_eq_monotoneCertificate_of_isMonotoneBool {n : ℕ}
    {f : BooleanFunction n} (hf : IsMonotoneBool f) :
    monotoneSensitivity f = monotoneCertificate f := by
  refine le_antisymm
    ((monotoneSensitivity_le_monotoneBlockSensitivity f).trans
      (monotoneBlockSensitivity_le_monotoneCertificate f)) ?_
  rcases hf with hmono | hanti
  · exact monotoneCertificate_le_monotoneSensitivity_of_monotone hmono
  · have hmono : Monotone (fun x ↦ !f x) := fun x y hxy ↦ by
      have h := hanti hxy
      cases hx : f x <;> cases hy : f y <;> simp_all
    rw [← monotoneCertificate_not f, ← monotoneSensitivity_not f]
    exact monotoneCertificate_le_monotoneSensitivity_of_monotone hmono

/-- For any symmetric Boolean function `f`, `ms(f) = MCC(f)`. -/
theorem monotoneSensitivity_eq_monotoneCertificate_of_isSymmetric {n : ℕ}
    {f : BooleanFunction n} (hf : f.IsSymmetric) :
    monotoneSensitivity f = monotoneCertificate f := by
  classical
  obtain ⟨a, ha⟩ := hf.exists_eq_comp_weight
  refine le_antisymm
    ((monotoneSensitivity_le_monotoneBlockSensitivity f).trans
      (monotoneBlockSensitivity_le_monotoneCertificate f)) ?_
  refine monotoneCertificate_le_iff.mpr fun x ↦ ?_
  let flips : Finset ℕ := (Finset.Ioc (weight x) n).filter fun k ↦ a k ≠ a (weight x)
  by_cases hflips : flips.Nonempty
  · obtain ⟨k₁, hk₁_mem, hk₁_min⟩ := Finset.exists_min_image flips id hflips
    dsimp only [id] at hk₁_min
    have hk₁_prop := Finset.mem_filter.mp hk₁_mem
    have hk₁_ioc := Finset.mem_Ioc.mp hk₁_prop.1
    have hwx_lt : weight x < k₁ := hk₁_ioc.1
    have hk₁_le : k₁ ≤ n := hk₁_ioc.2
    have hak₁_ne : a k₁ ≠ a (weight x) := hk₁_prop.2
    have hpred_eq : a (k₁ - 1) = a (weight x) := by
      by_cases hbase : weight x = k₁ - 1
      · rw [hbase]
      · by_contra hne
        have hmem : k₁ - 1 ∈ flips := Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hne⟩
        have hle := hk₁_min (k₁ - 1) hmem
        omega
    obtain ⟨y, hy_mem⟩ := weightLayer_nonempty (n := n) (k := k₁ - 1) (by omega)
    have hwy : weight y = k₁ - 1 := mem_weightLayer.mp hy_mem
    have hsens_y : ∀ i ∈ zeroCoords y, IsMonotoneSensitiveCoord f y i := by
      intro i hi
      have hyi : y i = false := mem_zeroCoords.mp hi
      refine ⟨hyi, ?_⟩
      rw [isSensitiveCoord_iff, hyi, Bool.not_false, ← ha, ← ha, weight_update_true hyi, hwy]
      rw [show k₁ - 1 + 1 = k₁ by omega, hpred_eq]
      exact hak₁_ne
    have hms_ge : n - (k₁ - 1) ≤ monotoneSensitivity f := by
      have hcard : (zeroCoords y).card = n - (k₁ - 1) := by rw [card_zeroCoords, hwy]
      rw [← hcard]
      exact (card_le_monotoneSensitivityAt hsens_y).trans
        (monotoneSensitivityAt_le_monotoneSensitivity f y)
    have hsub_le : n - (k₁ - 1) ≤ (zeroCoords x).card := by
      rw [card_zeroCoords]; omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hsub_le
    have hcert : IsMonotoneCertificate f x S := by
      refine ⟨fun i hi ↦ mem_zeroCoords.mp (hSsub hi), fun z hxz hz0 ↦ ?_⟩
      have hSsub_z : S ⊆ zeroCoords z := fun i hi ↦ mem_zeroCoords.mpr (hz0 i hi)
      have hcard_le : n - (k₁ - 1) ≤ n - weight z := by
        rw [← card_zeroCoords, ← hScard]; exact Finset.card_le_card hSsub_z
      have hwz_le : weight z ≤ k₁ - 1 := by
        have := weight_le_length z; omega
      have hwx_le : weight x ≤ weight z := monotone_weight hxz
      rw [← ha, ← ha]
      by_cases heq : weight z = weight x
      · rw [heq]
      · by_contra hne
        have hmem : weight z ∈ flips := Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨by omega, weight_le_length z⟩, hne⟩
        have hmin := hk₁_min (weight z) hmem
        omega
    exact ((monotoneCertificateAt_le hcert).trans_eq hScard).trans hms_ge
  · have hcert0 : IsMonotoneCertificate f x ∅ := by
      refine ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun z hxz _ ↦ ?_⟩
      rw [← ha, ← ha]
      have hwx_le : weight x ≤ weight z := monotone_weight hxz
      by_cases heq : weight z = weight x
      · rw [heq]
      · by_contra hne
        exact hflips ⟨weight z, Finset.mem_filter.mpr
          ⟨Finset.mem_Ioc.mpr ⟨by omega, weight_le_length z⟩, hne⟩⟩
    exact ((monotoneCertificateAt_le hcert0).trans_eq Finset.card_empty).trans (Nat.zero_le _)

/-- **Theorem `thm:symm_monotone`** (`arXiv:2406.07859`, Section 3 & Appendix D):
if `f` is monotone or symmetric, then `ms(f) = mbs(f) = fmbs(f) = MCC(f)`. -/
theorem monotone_measures_eq_of_isMonotoneBool_or_isSymmetric {n : ℕ} {f : BooleanFunction n}
    (hf : IsMonotoneBool f ∨ f.IsSymmetric) :
    monotoneSensitivity f = monotoneBlockSensitivity f ∧
      (monotoneBlockSensitivity f : ℝ) = fractionalMonotoneBlockSensitivity f ∧
      fractionalMonotoneBlockSensitivity f = (monotoneCertificate f : ℝ) := by
  have heq : monotoneSensitivity f = monotoneCertificate f := by
    rcases hf with hm | hs
    · exact monotoneSensitivity_eq_monotoneCertificate_of_isMonotoneBool hm
    · exact monotoneSensitivity_eq_monotoneCertificate_of_isSymmetric hs
  have h1 := monotoneSensitivity_le_monotoneBlockSensitivity f
  have h2 := monotoneBlockSensitivity_le_monotoneCertificate f
  have hmb : monotoneBlockSensitivity f = monotoneCertificate f := le_antisymm h2 (heq ▸ h1)
  have h3 := monotoneBlockSensitivity_le_fractionalMonotoneBlockSensitivity f
  have h4 := fractionalMonotoneBlockSensitivity_le_monotoneCertificate f
  refine ⟨heq.trans hmb.symm, ?_, ?_⟩
  · exact le_antisymm h3 (hmb ▸ h4)
  · exact le_antisymm h4 (hmb ▸ h3)

/-! ### LP Strong Duality: `fbs(f, x) = FC(f, x)` via Farkas' lemma -/

/-- **LP Strong Duality**: fractional block sensitivity equals fractional certificate complexity
at every input, `fbs(f, x) = FC(f, x)`. -/
theorem fractionalBlockSensitivityAt_eq_fractionalCertificateAt {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    fractionalBlockSensitivityAt f x = fractionalCertificateAt f x := by
  classical
  refine le_antisymm (fractionalBlockSensitivityAt_le_fractionalCertificateAt f x) ?_
  set t := fractionalBlockSensitivityAt f x
  suffices hraw : ∃ c : Fin n → ℝ,
      (∀ i, 0 ≤ c i) ∧ (∀ B, IsSensitiveBlock f x B → 1 ≤ ∑ i ∈ B, c i) ∧ ∑ i, c i ≤ t by
    obtain ⟨c, hc0, hcov, hsum⟩ := hraw
    let c' : Fin n → ℝ := fun i ↦ min (c i) 1
    have hc' : IsFractionalCertificate f x c' := by
      refine ⟨fun i ↦ le_min (hc0 i) zero_le_one, fun i ↦ min_le_right _ _, fun B hB ↦ ?_⟩
      by_cases hex : ∃ i ∈ B, 1 ≤ c i
      · obtain ⟨i, hiB, hci⟩ := hex
        calc (1 : ℝ) = c' i := (min_eq_right hci).symm
          _ ≤ ∑ j ∈ B, c' j := Finset.single_le_sum (fun j _ ↦ le_min (hc0 j) zero_le_one) hiB
      · push Not at hex
        have heq : ∑ i ∈ B, c' i = ∑ i ∈ B, c i :=
          Finset.sum_congr rfl fun i hi ↦ min_eq_left (hex i hi).le
        rw [heq]
        exact hcov B hB
    exact (fractionalCertificateAt_le_sum hc').trans
      ((Finset.sum_le_sum fun i _ ↦ min_le_left (c i) 1).trans hsum)
  let S := {B : Block n // IsSensitiveBlock f x B}
  let A : Matrix (Unit ⊕ S ⊕ Fin n) (Fin n) ℝ := fun r i ↦
    match r with
    | Sum.inl () => 1
    | Sum.inr (Sum.inl B) => if i ∈ B.1 then -1 else 0
    | Sum.inr (Sum.inr j) => if i = j then -1 else 0
  let rhs : Unit ⊕ S ⊕ Fin n → ℝ := fun r ↦
    match r with
    | Sum.inl () => t
    | Sum.inr (Sum.inl _) => -1
    | Sum.inr (Sum.inr _) => 0
  have hex_farkas : ∃ c : Fin n → ℝ, A *ᵥ c ≤ rhs := by
    rw [Matrix.exists_mulVec_le_iff]
    intro y hy0 hyA
    let lam : ℝ := y (Sum.inl ())
    let w : S → ℝ := fun B ↦ y (Sum.inr (Sum.inl B))
    let u : Fin n → ℝ := fun i ↦ y (Sum.inr (Sum.inr i))
    have hlam0 : 0 ≤ lam := hy0 (Sum.inl ())
    have hw0 : ∀ B, 0 ≤ w B := fun B ↦ hy0 (Sum.inr (Sum.inl B))
    have hu0 : ∀ i, 0 ≤ u i := fun i ↦ hy0 (Sum.inr (Sum.inr i))
    have hcoord : ∀ i : Fin n,
        ∑ B ∈ Finset.univ.filter (fun B : S ↦ i ∈ B.1), w B ≤ lam := by
      intro i
      have hi := congrFun hyA i
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, Fintype.sum_sum_type,
        Fintype.sum_unique] at hi
      have hu_term : ∑ j : Fin n, u j * (if i = j then (-1 : ℝ) else 0) = -u i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · simp
      have hw_term : ∑ B : S, w B * (if i ∈ B.1 then (-1 : ℝ) else 0) =
          -(∑ B ∈ Finset.univ.filter (fun B : S ↦ i ∈ B.1), w B) := by
        rw [← Finset.sum_neg_distrib, Finset.sum_filter]
        refine Finset.sum_congr rfl fun B _ ↦ ?_
        split_ifs <;> ring
      change lam * 1 + (∑ B : S, w B * (if i ∈ B.1 then (-1 : ℝ) else 0) +
          ∑ j : Fin n, u j * (if i = j then (-1 : ℝ) else 0)) = 0 at hi
      rw [hw_term, hu_term] at hi
      linarith [hu0 i]
    have hdot : y ⬝ᵥ rhs = lam * t - ∑ B : S, w B := by
      simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_unique]
      change lam * t + ((∑ B : S, w B * (-1)) + ∑ j : Fin n, u j * 0) = lam * t - ∑ B : S, w B
      simp [sub_eq_add_neg]
    rw [hdot]
    by_cases hlam : lam = 0
    · have hwzero : ∀ B : S, w B = 0 := fun B ↦ by
        obtain ⟨i, hi⟩ := B.2.nonempty
        have hle := hcoord i
        rw [hlam] at hle
        have hsing : w B ≤ ∑ C ∈ Finset.univ.filter (fun C : S ↦ i ∈ C.1), w C :=
          Finset.single_le_sum (fun C _ ↦ hw0 C) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
        linarith [hw0 B]
      simp [hlam, hwzero]
    · have hlam_pos : 0 < lam := lt_of_le_of_ne hlam0 (Ne.symm hlam)
      let b : Block n → ℝ := fun B ↦
        if hB : IsSensitiveBlock f x B then w ⟨B, hB⟩ / lam else 0
      have hb : IsFractionalBlockWeight f x b := by
        refine isFractionalBlockWeight_of_coord_le (fun B ↦ ?_) (fun B hB ↦ ?_) (fun i ↦ ?_)
        · dsimp [b]; split_ifs with hB; exacts [div_nonneg (hw0 _) hlam_pos.le, le_rfl]
        · simp only [b, hB, ↓reduceDIte]
        · have hsub : ∑ B ∈ Finset.univ.filter (fun B : Block n ↦ i ∈ B), b B =
              (∑ B ∈ Finset.univ.filter (fun B : S ↦ i ∈ B.1), w B) / lam := by
            rw [Finset.sum_div]
            rw [← Finset.sum_filter_of_ne (p := fun B : Block n ↦ IsSensitiveBlock f x B)]
            · refine Finset.sum_bij (fun B hB ↦ ⟨B, (Finset.mem_filter.mp hB).2⟩)
                ?_ ?_ ?_ ?_
              · intro B hB
                rw [Finset.mem_filter] at hB ⊢
                exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hB.1).2⟩
              · intro _ _ _ _ h; exact congrArg Subtype.val h
              · intro B hB
                rw [Finset.mem_filter] at hB
                exact ⟨B.1, Finset.mem_filter.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB.2⟩, B.2⟩, rfl⟩
              · intro B hB
                simp only [b, (Finset.mem_filter.mp hB).2, ↓reduceDIte]
            · intro B _ hnz
              by_contra hnot
              exact hnz (by simp only [b, hnot, ↓reduceDIte])
          rw [hsub, div_le_one hlam_pos]
          exact hcoord i
      have hsum_b : ∑ B : Block n, b B = (∑ B : S, w B) / lam := by
        rw [Finset.sum_div]
        rw [← Finset.sum_filter_of_ne (p := fun B : Block n ↦ IsSensitiveBlock f x B)]
        · refine Finset.sum_bij (fun B hB ↦ ⟨B, (Finset.mem_filter.mp hB).2⟩)
            (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
            (fun B _ ↦ ⟨B.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, B.2⟩, rfl⟩)
            (fun B hB ↦ by simp only [b, (Finset.mem_filter.mp hB).2, ↓reduceDIte])
        · intro B _ hnz
          by_contra hnot
          exact hnz (by simp only [b, hnot, ↓reduceDIte])
      have hle_t : (∑ B : S, w B) / lam ≤ t := hsum_b ▸ sum_le_fractionalBlockSensitivityAt hb
      have hmul := (div_le_iff₀ hlam_pos).mp hle_t
      linarith
  obtain ⟨c, hc⟩ := hex_farkas
  refine ⟨c, fun j ↦ ?_, fun B hB ↦ ?_, ?_⟩
  · have hj := hc (Sum.inr (Sum.inr j))
    simp only [Matrix.mulVec, dotProduct, A, rhs] at hj
    have hsum : ∑ i : Fin n, (if i = j then (-1 : ℝ) else 0) * c i = -c j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij; simp [hij]
      · simp
    linarith
  · have hB' := hc (Sum.inr (Sum.inl ⟨B, hB⟩))
    simp only [Matrix.mulVec, dotProduct, A, rhs] at hB'
    have hsum : ∑ i : Fin n, (if i ∈ B then (-1 : ℝ) else 0) * c i = -(∑ i ∈ B, c i) := by
      have hfilt : -(∑ i ∈ B, c i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ∈ B), -c i := by
        rw [← Finset.sum_neg_distrib]
        congr 1; ext i; simp
      rw [hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    linarith
  · have h0 := hc (Sum.inl ())
    simpa [Matrix.mulVec, dotProduct, A, rhs] using h0

/-! ### Unconditional KLMY Greedy Hitting Set Bound (`MCC ≤ fmbs · (log(spar) + 1)`) -/

/-- Supporting a Boolean function on `supp(x)` never increases its polynomial sparsity:
`spar(f_x) ≤ spar(f)`. -/
theorem sparsity_restrictOnSupport_le {n : ℕ} (f : BooleanFunction n) (x : BitString n) :
    sparsity (restrictOnSupport f x) ≤ sparsity f := by
  classical
  have hmon_eval : ∀ (T : Finset (Fin n)) (u : BitString (n - weight x)),
      monomial ℝ T (embedZero x u) = monomial ℝ (pullbackZero x T) u := by
    intro T u
    rw [monomial_apply, monomial_apply]
    have hiff : (∀ i ∈ T, embedZero x u i = true) ↔ ∀ k ∈ pullbackZero x T, u k = true := by
      constructor
      · intro h k hk
        have hmem : zeroEmb x k ∈ T := mem_pullbackZero.mp hk
        have h' := h (zeroEmb x k) hmem
        rwa [embedZero_apply_zeroEmb] at h'
      · intro h i hi
        cases hxi : x i
        · obtain ⟨k, rfl⟩ := exists_zeroEmb_eq hxi
          rw [embedZero_apply_zeroEmb]
          exact h k (mem_pullbackZero.mpr hi)
        · exact embedZero_apply_of_true x u hxi
    by_cases h2 : ∀ k ∈ pullbackZero x T, u k = true
    · have h1 := hiff.mpr h2; split_ifs; rfl
    · have h1 : ¬∀ i ∈ T, embedZero x u i = true := fun h ↦ h2 (hiff.mp h)
      split_ifs; rfl
  let c : Finset (Fin (n - weight x)) → ℝ := fun U ↦
    ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) ↦ pullbackZero x T = U), monomialCoeff f T
  have hc : ∀ u : BitString (n - weight x),
      bitVal ℝ (restrictOnSupport f x u) =
        ∑ U : Finset (Fin (n - weight x)), c U * monomial ℝ U u := by
    intro u
    rw [restrictOnSupport_apply, bitVal_eq_sum_monomialCoeff]
    rw [← Finset.sum_fiberwise_of_maps_to (g := pullbackZero x) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    simp only [c, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [hmon_eval, (Finset.mem_filter.mp hT).2]
  have hcoeff : ∀ U, monomialCoeff (restrictOnSupport f x) U = c U :=
    monomialCoeff_eq_of_eq_sum (restrictOnSupport f x) c hc
  have hsub : monomialSupport (restrictOnSupport f x) ⊆
      (monomialSupport f).image (pullbackZero x) := by
    intro U hU
    obtain ⟨hUne, hUnz⟩ := mem_monomialSupport.mp hU
    rw [hcoeff U] at hUnz
    obtain ⟨T, hTmem, hTnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hUnz
    have hTpb : pullbackZero x T = U := (Finset.mem_filter.mp hTmem).2
    have hTne : T.Nonempty := by
      obtain ⟨k, hk⟩ := hUne
      rw [← hTpb] at hk
      exact ⟨zeroEmb x k, mem_pullbackZero.mp hk⟩
    exact Finset.mem_image.mpr ⟨T, mem_monomialSupport.mpr ⟨hTne, hTnz⟩, hTpb⟩
  rw [sparsity_eq_card_monomialSupport, sparsity_eq_card_monomialSupport]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Every nonempty monomial with nonzero coefficient in `h` contains a sensitive block of `h` at
`0^m`. -/
private theorem exists_isSensitiveBlock_subset_of_mem_monomialSupport {m : ℕ}
    {h : BooleanFunction m} {S : Finset (Fin m)} (hS : S ∈ monomialSupport h) :
    ∃ B ⊆ S, IsSensitiveBlock h (fun _ ↦ false) B := by
  classical
  let cands := S.powerset.filter fun T ↦ T ∈ monomialSupport h
  have hne : cands.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Subset.rfl, hS⟩⟩
  obtain ⟨B, hBmem, hBmin⟩ := Finset.exists_min_image cands Finset.card hne
  have hBsub : B ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hBmem).1
  have hBsupp : B ∈ monomialSupport h := (Finset.mem_filter.mp hBmem).2
  obtain ⟨hBne, hBnz⟩ := mem_monomialSupport.mp hBsupp
  refine ⟨B, hBsub, ?_⟩
  rw [isSensitiveBlock_iff]
  intro heq
  have hflip : flipBlock B (fun _ ↦ false) = fun i ↦ decide (i ∈ B) := by
    funext i
    by_cases hi : i ∈ B
    · rw [flipBlock_apply_of_mem hi]; simp [hi]
    · rw [flipBlock_apply_of_notMem hi]; simp [hi]
  have hval0 : bitVal ℝ (h (fun _ ↦ false)) = monomialCoeff h ∅ := by
    rw [bitVal_eq_sum_monomialCoeff, Finset.sum_eq_single ∅]
    · simp [monomial_empty]
    · intro T _ hT
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hT
      have hm0 : monomial ℝ T (fun _ ↦ false) = 0 := by
        rw [monomial_apply]
        simpa [Bool.false_eq_true] using ⟨i, hi⟩
      rw [hm0, mul_zero]
    · simp
  have hvalB : bitVal ℝ (h (flipBlock B (fun _ ↦ false))) =
      monomialCoeff h ∅ + monomialCoeff h B := by
    rw [hflip, bitVal_eq_sum_monomialCoeff]
    have hsum : ∑ T : Finset (Fin m), monomialCoeff h T * monomial ℝ T (fun i ↦ decide (i ∈ B)) =
        ∑ T ∈ ({∅, B} : Finset (Finset (Fin m))),
          monomialCoeff h T * monomial ℝ T (fun i ↦ decide (i ∈ B)) := by
      refine (Finset.sum_subset (Finset.subset_univ _) fun T _ hTnot ↦ ?_).symm
      have hTne0 : T ≠ ∅ := fun h0 ↦ hTnot (by simp [h0])
      have hTneB : T ≠ B := fun hB' ↦ hTnot (by simp [hB'])
      by_cases hTB : T ⊆ B
      · have hTss : T ⊂ B := Finset.ssubset_iff_subset_ne.mpr ⟨hTB, hTneB⟩
        have hT0 : monomialCoeff h T = 0 := by
          by_contra hTnz
          have hTcand : T ∈ cands := Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (hTB.trans hBsub),
              mem_monomialSupport.mpr ⟨Finset.nonempty_iff_ne_empty.mpr hTne0, hTnz⟩⟩
          exact not_lt_of_ge (hBmin T hTcand) (Finset.card_lt_card hTss)
        rw [hT0, zero_mul]
      · have hm0 : monomial ℝ T (fun i ↦ decide (i ∈ B)) = 0 := by
          rw [monomial_apply]
          split_ifs with hall
          · exact absurd (fun i hi ↦ of_decide_eq_true (hall i hi)) hTB
          · rfl
        rw [hm0, mul_zero]
    have hm0 : monomial ℝ ∅ (fun i : Fin m ↦ decide (i ∈ B)) = 1 := by simp [monomial_empty]
    have hmB : monomial ℝ B (fun i : Fin m ↦ decide (i ∈ B)) = 1 := by
      rw [monomial_apply]; simp
    rw [hsum, Finset.sum_pair hBne.ne_empty.symm, hm0, hmB, mul_one, mul_one]
  have hbit := congrArg (bitVal ℝ) heq
  rw [hvalB, hval0] at hbit
  exact hBnz (by linarith)

/-- Greedy hitting-set rounding: if `c ≥ 0` fractionally hits a nonempty family `𝒰` of nonempty
sets with total weight `k = ∑ i, c i`, then `𝒰` has a hitting set of size at most
`k · log(#𝒰) + 1`. -/
private theorem exists_hittingSet_card_le_of_fractional {m : ℕ}
    {c : Fin m → ℝ} (hc0 : ∀ i, 0 ≤ c i) :
    ∀ (N : ℕ) (𝒰 : Finset (Finset (Fin m))),
      𝒰.card = N → 𝒰.Nonempty →
      (∀ S ∈ 𝒰, 1 ≤ ∑ i ∈ S, c i) →
      ∃ H : Finset (Fin m), (∀ S ∈ 𝒰, (H ∩ S).Nonempty) ∧
        (H.card : ℝ) ≤ (∑ i, c i) * Real.log (𝒰.card : ℝ) + 1 := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro 𝒰 hcard hne hcov
    set k := ∑ i : Fin m, c i
    have hk1 : 1 ≤ k := by
      obtain ⟨S, hS⟩ := hne
      exact (hcov S hS).trans (Finset.sum_le_univ_sum_of_nonneg hc0)
    have hk_pos : 0 < k := lt_of_lt_of_le zero_lt_one hk1
    have hN_pos : (0 : ℝ) < (𝒰.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    let deg (i : Fin m) : ℕ := (𝒰.filter fun S ↦ i ∈ S).card
    have hdouble : (𝒰.card : ℝ) ≤ ∑ i : Fin m, c i * (deg i : ℝ) := by
      calc (𝒰.card : ℝ) = ∑ _S ∈ 𝒰, (1 : ℝ) := by simp
        _ ≤ ∑ S ∈ 𝒰, ∑ i ∈ S, c i := Finset.sum_le_sum fun S hS ↦ hcov S hS
        _ = ∑ S ∈ 𝒰, ∑ i : Fin m, if i ∈ S then c i else 0 := by
            refine Finset.sum_congr rfl fun S _ ↦ ?_
            rw [← Finset.sum_filter]
            congr 1; ext i; simp
        _ = ∑ i : Fin m, ∑ S ∈ 𝒰, if i ∈ S then c i else 0 := Finset.sum_comm
        _ = ∑ i : Fin m, c i * (deg i : ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hex_i : ∃ i₀ : Fin m, (𝒰.card : ℝ) / k ≤ (deg i₀ : ℝ) := by
      by_contra hall
      push Not at hall
      have hex_pos : ∃ i : Fin m, 0 < c i := by
        by_contra hc_zero
        push Not at hc_zero
        have hk0 : k = 0 := Finset.sum_eq_zero fun i _ ↦ le_antisymm (hc_zero i) (hc0 i)
        linarith
      obtain ⟨i₁, hi₁⟩ := hex_pos
      have hlt : ∑ i : Fin m, c i * (deg i : ℝ) < ∑ i : Fin m, c i * ((𝒰.card : ℝ) / k) := by
        refine Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hall i).le (hc0 i))
          ⟨i₁, Finset.mem_univ _, mul_lt_mul_of_pos_left (hall i₁) hi₁⟩
      rw [← Finset.sum_mul, mul_div_cancel₀ _ hk_pos.ne'] at hlt
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_i
    let 𝒰' := 𝒰.filter fun S ↦ i₀ ∉ S
    have hsplit : 𝒰'.card + deg i₀ = 𝒰.card := by
      have hdisj : Disjoint 𝒰' (𝒰.filter fun S ↦ i₀ ∈ S) := by
        rw [Finset.disjoint_left]
        intro S h1 h2
        exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      have hunion : 𝒰' ∪ (𝒰.filter fun S ↦ i₀ ∈ S) = 𝒰 := by
        ext S
        simp only [Finset.mem_union, Finset.mem_filter, 𝒰']
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hdeg_pos : 0 < deg i₀ := by
      have hdiv_pos : (0 : ℝ) < (𝒰.card : ℝ) / k := div_pos hN_pos hk_pos
      exact_mod_cast (hdiv_pos.trans_le hi₀)
    by_cases h𝒰' : 𝒰'.Nonempty
    · have hlt_N : 𝒰'.card < N := by omega
      obtain ⟨H', hH'hit, hH'card⟩ := ih 𝒰'.card hlt_N 𝒰' rfl h𝒰'
        (fun S hS ↦ hcov S (Finset.mem_filter.mp hS).1)
      have h𝒰'_pos : (0 : ℝ) < (𝒰'.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr h𝒰')
      have h𝒰'_le : (𝒰'.card : ℝ) ≤ (𝒰.card : ℝ) * Real.exp (-(1 / k)) := by
        have hstep1 : (𝒰'.card : ℝ) ≤ (𝒰.card : ℝ) * (1 - 1 / k) := by
          have hcast : (𝒰'.card : ℝ) + (deg i₀ : ℝ) = (𝒰.card : ℝ) := by exact_mod_cast hsplit
          have hdiv : (𝒰.card : ℝ) * (1 - 1 / k) = (𝒰.card : ℝ) - (𝒰.card : ℝ) / k := by ring
          linarith
        have hexp : 1 - 1 / k ≤ Real.exp (-(1 / k)) := by
          linarith [Real.add_one_le_exp (-(1 / k))]
        exact hstep1.trans (mul_le_mul_of_nonneg_left hexp hN_pos.le)
      have hlog_le : Real.log (𝒰'.card : ℝ) ≤ Real.log (𝒰.card : ℝ) - 1 / k := by
        have h1 := Real.log_le_log h𝒰'_pos h𝒰'_le
        rw [Real.log_mul hN_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
        linarith
      refine ⟨insert i₀ H', fun S hS ↦ ?_, ?_⟩
      · by_cases hiS : i₀ ∈ S
        · exact ⟨i₀, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hiS⟩⟩
        · obtain ⟨j, hj⟩ := hH'hit S (Finset.mem_filter.mpr ⟨hS, hiS⟩)
          rw [Finset.mem_inter] at hj
          exact ⟨j, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hj.1, hj.2⟩⟩
      · have hins : ((insert i₀ H').card : ℝ) ≤ (H'.card : ℝ) + 1 := by
          exact_mod_cast Finset.card_insert_le i₀ H'
        have hmul : k * Real.log (𝒰'.card : ℝ) ≤ k * Real.log (𝒰.card : ℝ) - 1 := by
          have h := mul_le_mul_of_nonneg_left hlog_le hk_pos.le
          have hcancel : k * (Real.log (𝒰.card : ℝ) - 1 / k) = k * Real.log (𝒰.card : ℝ) - 1 := by
            field_simp [hk_pos.ne']
          linarith
        linarith
    · refine ⟨{i₀}, fun S hS ↦ ?_, ?_⟩
      · have hiS : i₀ ∈ S := by
          by_contra hnot
          exact h𝒰' ⟨S, Finset.mem_filter.mpr ⟨hS, hnot⟩⟩
        exact ⟨i₀, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self _, hiS⟩⟩
      · have h1le : (1 : ℝ) ≤ (𝒰.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
        have hlog0 : 0 ≤ Real.log (𝒰.card : ℝ) := Real.log_nonneg h1le
        simp only [Finset.card_singleton, Nat.cast_one]
        nlinarith only [hk_pos, hlog0]

/-- Pointwise KLMY greedy hitting-set bound:
`MCC(f, x) ≤ fmbs(f, x) · log(spar(f)) + 1`. -/
theorem monotoneCertificateAt_le_fmbsAt_mul_log_sparsity_add_one {n : ℕ}
    (f : BooleanFunction n) (x : BitString n) :
    (monotoneCertificateAt f x : ℝ) ≤
      fractionalMonotoneBlockSensitivityAt f x * Real.log (sparsity f : ℝ) + 1 := by
  let h := restrictOnSupport f x
  rw [monotoneCertificateAt_eq_certificateComplexityAt_restrict,
    fractionalMonotoneBlockSensitivityAt_eq_fractionalBlockSensitivityAt_restrict]
  by_cases hsupp : (monomialSupport h).Nonempty
  · obtain ⟨c, hc, hc_opt⟩ := exists_optimal_fractionalCertificate h (fun _ ↦ false)
    have hcov : ∀ S ∈ monomialSupport h, 1 ≤ ∑ i ∈ S, c i := fun S hS ↦ by
      obtain ⟨B, hBS, hBsens⟩ := exists_isSensitiveBlock_subset_of_mem_monomialSupport hS
      exact (hc.2.2 B hBsens).trans (Finset.sum_le_sum_of_subset_of_nonneg hBS fun i _ _ ↦ hc.1 i)
    obtain ⟨H, hHhit, hHcard⟩ :=
      exists_hittingSet_card_le_of_fractional hc.1 (monomialSupport h).card (monomialSupport h)
        rfl hsupp hcov
    have hcert : IsCertificate h (fun _ ↦ false) H := by
      intro u hu
      have hbit : bitVal ℝ (h u) = bitVal ℝ (h (fun _ ↦ false)) := by
        have heval : ∀ v : BitString (n - weight x),
            (∀ i ∈ H, v i = false) → bitVal ℝ (h v) = monomialCoeff h ∅ := fun v hv ↦ by
          rw [bitVal_eq_sum_monomialCoeff, Finset.sum_eq_single ∅]
          · simp [monomial_empty]
          · intro S _ hSne
            by_cases hSnz : monomialCoeff h S = 0
            · rw [hSnz, zero_mul]
            · have hSmem : S ∈ monomialSupport h :=
                mem_monomialSupport.mpr ⟨Finset.nonempty_iff_ne_empty.mpr hSne, hSnz⟩
              obtain ⟨i, hi⟩ := hHhit S hSmem
              rw [Finset.mem_inter] at hi
              have hm0 : monomial ℝ S v = 0 := by
                rw [monomial_apply]
                split_ifs with hall
                · exact absurd ((hv i hi.1).symm.trans (hall i hi.2)) (by decide)
                · rfl
              rw [hm0, mul_zero]
          · simp
        rw [heval u hu, heval (fun _ ↦ false) (fun _ _ ↦ rfl)]
      cases h1 : h u <;> cases h2 : h (fun _ ↦ false) <;> simp_all
    have hle_H : (certificateComplexityAt h (fun _ ↦ false) : ℝ) ≤ (H.card : ℝ) := by
      exact_mod_cast certificateComplexityAt_le hcert
    have hfc_eq : ∑ i, c i = fractionalBlockSensitivityAt h (fun _ ↦ false) := by
      rw [hc_opt, fractionalBlockSensitivityAt_eq_fractionalCertificateAt]
    have hspar_le : (monomialSupport h).card ≤ sparsity f := by
      rw [← sparsity_eq_card_monomialSupport]
      exact sparsity_restrictOnSupport_le f x
    have hlog_le : Real.log ((monomialSupport h).card : ℝ) ≤ Real.log (sparsity f : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (Finset.card_pos.mpr hsupp)) (by exact_mod_cast hspar_le)
    calc (certificateComplexityAt h (fun _ ↦ false) : ℝ)
        ≤ (H.card : ℝ) := hle_H
      _ ≤ (∑ i, c i) * Real.log ((monomialSupport h).card : ℝ) + 1 := hHcard
      _ = fractionalBlockSensitivityAt h (fun _ ↦ false) *
            Real.log ((monomialSupport h).card : ℝ) + 1 := by rw [hfc_eq]
      _ ≤ fractionalBlockSensitivityAt h (fun _ ↦ false) * Real.log (sparsity f : ℝ) + 1 := by
            have := fractionalBlockSensitivityAt_nonneg h (fun _ ↦ false)
            nlinarith only [this, hlog_le]
  · have hconst : ∀ u : BitString (n - weight x), h u = h (fun _ ↦ false) := fun u ↦ by
      have heval : ∀ v : BitString (n - weight x), bitVal ℝ (h v) = monomialCoeff h ∅ := fun v ↦ by
        rw [bitVal_eq_sum_monomialCoeff, Finset.sum_eq_single ∅]
        · simp [monomial_empty]
        · intro S _ hSne
          have hS0 : monomialCoeff h S = 0 := by
            by_contra hSnz
            exact hsupp ⟨S, mem_monomialSupport.mpr ⟨Finset.nonempty_iff_ne_empty.mpr hSne, hSnz⟩⟩
          rw [hS0, zero_mul]
        · simp
      have hbit : bitVal ℝ (h u) = bitVal ℝ (h (fun _ ↦ false)) := by rw [heval u, heval _]
      cases h1 : h u <;> cases h2 : h (fun _ ↦ false) <;> simp_all
    have hcert0 : IsCertificate h (fun _ ↦ false) ∅ := fun u _ ↦ hconst u
    have hC0 : certificateComplexityAt h (fun _ ↦ false) = 0 :=
      Nat.eq_zero_of_le_zero ((certificateComplexityAt_le hcert0).trans_eq Finset.card_empty)
    rw [hC0]
    have hfb0 : fractionalBlockSensitivityAt h (fun _ ↦ false) = 0 := by
      refine le_antisymm ?_ (fractionalBlockSensitivityAt_nonneg _ _)
      simpa [hC0] using fractionalBlockSensitivityAt_le_certificateComplexityAt h (fun _ ↦ false)
    rw [hfb0]; norm_num

/-- **Unconditional KLMY Greedy Hitting Set Bound** ([KLMY21], cited in `arXiv:2406.07859`):
`MCC(f) ≤ fmbs(f) · (log(spar(f)) + 1)` for every Boolean function `f`. -/
theorem monotoneCertificate_le_fmbs_mul_log_sparsity_add_one {n : ℕ} (f : BooleanFunction n) :
    (monotoneCertificate f : ℝ) ≤
      fractionalMonotoneBlockSensitivity f * (Real.log (sparsity f : ℝ) + 1) := by
  by_cases hconst : ∀ x y, f x = f y
  · have h0 : f = fun _ ↦ f (fun _ ↦ false) := funext fun x ↦ hconst x _
    have hmcc0 : monotoneCertificate f = 0 := by rw [h0]; exact monotoneCertificate_const _
    have hspar0 : sparsity f = 0 := by rw [h0]; exact sparsity_const _
    rw [hmcc0, hspar0]
    simp [fractionalMonotoneBlockSensitivity_nonneg f]
  · push Not at hconst
    have hmbs1 : 1 ≤ monotoneBlockSensitivity f := by
      by_contra hlt
      have hmbs0 : monotoneBlockSensitivity f = 0 := by omega
      obtain ⟨x, y, hxy⟩ := hconst
      exact hxy ((monotoneBlockSensitivity_eq_zero_iff f).mp hmbs0 x y)
    have hfmbs1 : 1 ≤ fractionalMonotoneBlockSensitivity f :=
      (by exact_mod_cast hmbs1 : (1 : ℝ) ≤ (monotoneBlockSensitivity f : ℝ)).trans
        (monotoneBlockSensitivity_le_fractionalMonotoneBlockSensitivity f)
    have hspar1 : 1 ≤ sparsity f := sparsity_pos_of_nonconstant hconst
    have hlog0 : 0 ≤ Real.log (sparsity f : ℝ) := Real.log_nonneg (by exact_mod_cast hspar1)
    have hMCC : ∀ x, (monotoneCertificateAt f x : ℝ) ≤
        fractionalMonotoneBlockSensitivity f * (Real.log (sparsity f : ℝ) + 1) := fun x ↦ by
      have h1 := monotoneCertificateAt_le_fmbsAt_mul_log_sparsity_add_one f x
      have h2 := fractionalMonotoneBlockSensitivityAt_le_fractionalMonotoneBlockSensitivity f x
      nlinarith only [h1, h2, hfmbs1, hlog0]
    obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (monotoneCertificateAt f)
    have hopt : monotoneCertificate f = monotoneCertificateAt f x := by
      refine le_antisymm (monotoneCertificate_le_iff.mpr fun y ↦ ?_)
        (monotoneCertificateAt_le_monotoneCertificate f x)
      rw [← hx]
      exact Finset.le_sup (Finset.mem_univ y)
    rw [hopt]
    exact hMCC x

/-- Multiplicative KLMY bound when `2 ≤ spar(f)`:
`MCC(f) ≤ (1 + 1 / log 2) · fmbs(f) · log(spar(f))`. -/
theorem monotoneCertificate_le_const_mul_fmbs_mul_log_sparsity {n : ℕ} {f : BooleanFunction n}
    (hspar : 2 ≤ sparsity f) :
    (monotoneCertificate f : ℝ) ≤
      (1 + (Real.log 2)⁻¹) * fractionalMonotoneBlockSensitivity f * Real.log (sparsity f : ℝ) := by
  have h1 := monotoneCertificate_le_fmbs_mul_log_sparsity_add_one f
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log (sparsity f : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hspar)
  have hone_le : 1 ≤ (Real.log 2)⁻¹ * Real.log (sparsity f : ℝ) := by
    rw [inv_mul_eq_div, one_le_div hlog2]
    exact hlog_ge
  have hfmbs0 : 0 ≤ fractionalMonotoneBlockSensitivity f :=
    fractionalMonotoneBlockSensitivity_nonneg f
  calc (monotoneCertificate f : ℝ)
      ≤ fractionalMonotoneBlockSensitivity f * (Real.log (sparsity f : ℝ) + 1) := h1
    _ ≤ fractionalMonotoneBlockSensitivity f *
          (Real.log (sparsity f : ℝ) + (Real.log 2)⁻¹ * Real.log (sparsity f : ℝ)) := by
          gcongr
    _ = (1 + (Real.log 2)⁻¹) * fractionalMonotoneBlockSensitivity f *
          Real.log (sparsity f : ℝ) := by ring

/-! ### Tightness Witness for Symmetric Functions: `OR_n` (Appendix D, L1611) -/

/-- The `n`-bit disjunction `OR_n`, realized via the canonical `Cslib.threshold n 1`. -/
abbrev orFun (n : ℕ) : BooleanFunction n := threshold n 1

/-- The `n`-bit conjunction `AND_n`, realized via the canonical `Cslib.threshold n n`. -/
abbrev andFun (n : ℕ) : BooleanFunction n := threshold n n

/-- Pointwise evaluation of `orFun`. -/
theorem orFun_apply {n : ℕ} (x : BitString n) :
    orFun n x = decide (∃ i : Fin n, x i = true) := by
  rw [orFun, threshold_one_right]

/-- Pointwise evaluation of `andFun`. -/
theorem andFun_apply {n : ℕ} (x : BitString n) :
    andFun n x = decide (∀ i : Fin n, x i = true) := by
  rw [andFun, threshold_self]

/-- `OR_n` is symmetric. -/
theorem isSymmetric_orFun (n : ℕ) : (orFun n).IsSymmetric :=
  isSymmetric_threshold 1

/-- `OR_n` is monotone. -/
theorem isMonotoneBool_orFun (n : ℕ) : IsMonotoneBool (orFun n) :=
  Or.inl (monotone_threshold 1)

/-- `AND_n` is monotone. -/
theorem isMonotoneBool_andFun (n : ℕ) : IsMonotoneBool (andFun n) :=
  Or.inl (monotone_threshold n)

/-- Product expansion `∏_{i ∈ s} (1 - a i) = ∑_{U ⊆ s} (-1)^{#U} ∏_{i ∈ U} a i`. -/
private theorem prod_one_sub_eq_sum_powerset {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) :
    ∏ i ∈ s, (1 - a i) = ∑ U ∈ s.powerset, (-1 : ℝ) ^ U.card * ∏ i ∈ U, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hmul : (1 - a j) * ∑ U ∈ s.powerset, (-1 : ℝ) ^ U.card * ∏ i ∈ U, a i =
            (∑ U ∈ s.powerset, (-1 : ℝ) ^ U.card * ∏ i ∈ U, a i) +
            ∑ U ∈ s.powerset, (-1 : ℝ) ^ (U.card + 1) * (a j * ∏ i ∈ U, a i) := by
          rw [sub_mul, one_mul, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
          congr 1
          refine Finset.sum_congr rfl fun U _ ↦ by rw [pow_succ]; ring
        rw [hmul]
        congr 1
        refine Finset.sum_congr rfl fun U hU ↦ ?_
        have hjU : j ∉ U := fun h ↦ hj (Finset.mem_powerset.mp hU h)
        rw [Finset.card_insert_of_notMem hjU, Finset.prod_insert hjU]
      · intro U₁ hU₁ U₂ hU₂ heq
        have hj1 : j ∉ U₁ := fun h ↦ hj (Finset.mem_powerset.mp hU₁ h)
        have hj2 : j ∉ U₂ := fun h ↦ hj (Finset.mem_powerset.mp hU₂ h)
        have := congrArg (fun T ↦ T.erase j) heq
        rwa [Finset.erase_insert hj1, Finset.erase_insert hj2] at this
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      obtain ⟨U, _, rfl⟩ := Finset.mem_image.mp hT2
      exact hj (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self j U))

/-- Multilinear polynomial coefficients of `OR_n`: `α_∅ = 0` and `α_S = (-1)^{#S + 1}` for
`S ≠ ∅`. -/
theorem monomialCoeff_orFun (n : ℕ) (S : Finset (Fin n)) :
    monomialCoeff (orFun n) S = if S.Nonempty then (-1 : ℝ) ^ (S.card + 1) else 0 := by
  classical
  apply monomialCoeff_eq_of_eq_sum (orFun n)
    (fun U ↦ if U.Nonempty then (-1 : ℝ) ^ (U.card + 1) else 0)
  intro x
  have hprod : ∏ i : Fin n, (1 - bitVal ℝ (x i)) =
      ∑ U : Finset (Fin n), (-1 : ℝ) ^ U.card * monomial ℝ U x := by
    rw [prod_one_sub_eq_sum_powerset]
    have hp : (Finset.univ : Finset (Fin n)).powerset = Finset.univ := by ext U; simp
    rw [hp]
    rfl
  have hor_val : bitVal ℝ (orFun n x) = 1 - ∏ i : Fin n, (1 - bitVal ℝ (x i)) := by
    rw [orFun, threshold_one_right]
    by_cases hex : ∃ i : Fin n, x i = true
    · obtain ⟨i₀, hi₀⟩ := hex
      have h0 : ∏ i : Fin n, (1 - bitVal ℝ (x i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      have hex' : ∃ i : Fin n, x i = true := ⟨i₀, hi₀⟩
      simp [hex', h0]
    · push Not at hex
      have h1 : ∏ i : Fin n, (1 - bitVal ℝ (x i)) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by
          have hi : x i = false := Bool.eq_false_iff.mpr (hex i)
          simp [hi]
      have hnot : ¬∃ i : Fin n, x i = true := by push Not; exact hex
      simp [hnot, h1]
  rw [hor_val, hprod]
  have hsplit : ∑ U : Finset (Fin n), (-1 : ℝ) ^ U.card * monomial ℝ U x =
      1 + ∑ U ∈ Finset.univ.erase ∅, (-1 : ℝ) ^ U.card * monomial ℝ U x := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)]
    simp [monomial_empty]
  have hrhs : ∑ U : Finset (Fin n),
      (if U.Nonempty then (-1 : ℝ) ^ (U.card + 1) else 0) * monomial ℝ U x =
      ∑ U ∈ Finset.univ.erase ∅, (-1 : ℝ) ^ (U.card + 1) * monomial ℝ U x := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ∅)]
    simp only [Finset.not_nonempty_empty, ↓reduceIte, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    have hUne : U.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hU).1
    simp [hUne]
  rw [hsplit, hrhs]
  have hneg : -(∑ U ∈ Finset.univ.erase (∅ : Finset (Fin n)),
      (-1 : ℝ) ^ U.card * monomial ℝ U x) =
      ∑ U ∈ Finset.univ.erase (∅ : Finset (Fin n)),
        (-1 : ℝ) ^ (U.card + 1) * monomial ℝ U x := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun U _ ↦ by rw [pow_succ]; ring
  linarith

/-- Sparsity of `OR_n`: `spar(OR_n) = 2^n - 1` (`arXiv:2406.07859`, Appendix D, L1611). -/
theorem sparsity_orFun (n : ℕ) : sparsity (orFun n) = 2 ^ n - 1 := by
  classical
  rw [sparsity_eq_card_monomialSupport]
  have hset : monomialSupport (orFun n) = Finset.univ.erase ∅ := by
    ext S
    rw [mem_monomialSupport, monomialCoeff_orFun, Finset.mem_erase]
    constructor
    · rintro ⟨hSne, _⟩
      exact ⟨hSne.ne_empty, Finset.mem_univ _⟩
    · rintro ⟨hSne, _⟩
      have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSne
      refine ⟨hne, ?_⟩
      simp only [hne, ↓reduceIte]
      exact pow_ne_zero _ (by norm_num)
  rw [hset, Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ, Fintype.card_finset,
    Fintype.card_fin]

/-- Monotone complexity of `OR_n`: `ms(OR_n) = MCC(OR_n) = n` (`arXiv:2406.07859`, Appendix D,
L1611). -/
theorem monotoneSensitivity_orFun (n : ℕ) : monotoneSensitivity (orFun n) = n := by
  refine le_antisymm ?_ ?_
  · refine monotoneSensitivity_le_iff.mpr fun x ↦ ?_
    rw [monotoneSensitivityAt_eq_card]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  · have hsens : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        IsMonotoneSensitiveCoord (orFun n) (fun _ ↦ false) i := fun i _ ↦ by
      refine ⟨rfl, ?_⟩
      rw [isSensitiveCoord_iff, Bool.not_false, orFun, threshold_one_right, threshold_one_right]
      have hex : ∃ j : Fin n, Function.update (fun _ ↦ false) i true j = true :=
        ⟨i, Function.update_self _ _ _⟩
      simp [hex]
    have hle := (card_le_monotoneSensitivityAt hsens).trans
      (monotoneSensitivityAt_le_monotoneSensitivity (orFun n) (fun _ ↦ false))
    simpa using hle

/-- Monotone certificate complexity of `OR_n`: `MCC(OR_n) = n`. -/
theorem monotoneCertificate_orFun (n : ℕ) : monotoneCertificate (orFun n) = n := by
  rw [← monotoneSensitivity_eq_monotoneCertificate_of_isSymmetric (isSymmetric_orFun n)]
  exact monotoneSensitivity_orFun n

end Papers.arxiv_2406_07859
