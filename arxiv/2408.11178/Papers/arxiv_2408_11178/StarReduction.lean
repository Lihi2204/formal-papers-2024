module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Bian, Jeroen S. W. Lamb, Tiago
   Pereira, "Mean-field and Fluctuations for Hub Dynamics in Heterogeneous Random Networks",
   arXiv:2408.11178, https://arxiv.org/abs/2408.11178, DOI:
   https://doi.org/10.1007/s00220-025-05335-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11178.StarDecomposition

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Low-Frequency Bad-Set Control and Mean-Field Reduction on the Star Network

Proves the low-frequency bad-set estimate (`lemma:zeta3`), the finite-time window union bounds for
both general $C^4$ couplings and the single-Fourier-mode sinusoidal coupling, the abstract
mean-field reduction theorem on the star network (`thm:star`), and its sharp single-mode
specialization for `exampleCoupling`.

## Main declarations

* **Low-mode & finite-window bounds**: `norm_starZetaL_le_of_not_mem_badSet`,
  `starZetaL_badFreq_le` (`lemma:zeta3`), `star_badEvent_measureReal_le`,
  `star_singleMode_window_measureReal_le`.
* **Star reduction theorems**: `star_reduction_theorem` (`thm:star`),
  `star_reduction_theorem_sSup`, `star_singleMode_reduction_theorem`.

## Source correspondence

Formalizes Section 2.1 (`lemma:zeta3`, `thm:star`) and the star reduction estimates in Appendix A
(`thm:star_ACS`(ii), `sec:proof_theorem_A`) of
`reduction_CMP_f2.tex`.
-/

public section

open scoped Real NNReal Topology

namespace Papers.arxiv_2408_11178

open MeasureTheory Filter

/-! ## Section 1: Low-Frequency Mode Control (`lemma:zeta3`) and Window Union Bounds -/

section LowModeControl

variable {Ω : Type*}

private noncomputable def modeTrig (b : Bool) (k : ℕ) : C(UnitAddCircle, ℝ) :=
  if b then fourierSin k else fourierCos k

private lemma norm_modeTrig_eq_one (b : Bool) {k : ℕ} (hk : 1 ≤ k) : ‖modeTrig b k‖ = 1 := by
  cases b
  · exact norm_fourierCos_eq_one k
  · exact norm_fourierSin_eq_one hk

private noncomputable def starFourierModeFluct (L : ℕ) (m : Measure UnitAddCircle) (n₂ : ℤ)
    (y : Fin L → UnitAddCircle) : ℂ :=
  (L : ℂ)⁻¹ * ∑ j : Fin L, fourier n₂ (y j) - ∫ u : UnitAddCircle, fourier n₂ u ∂m

private lemma norm_fourier_eq_one (n : ℤ) (u : UnitAddCircle) : ‖fourier n u‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

private lemma norm_starFourierModeFluct_le_of_not_mem_badSet {L : ℕ} (m : Measure UnitAddCircle)
    [IsProbabilityMeasure m] {n : ℤ} {εb : ℝ} (hεb : 0 ≤ εb) {y : Fin L → UnitAddCircle}
    (hcos : y ∉ badSet Finset.univ m εb (fourierCos n.natAbs))
    (hsin : y ∉ badSet Finset.univ m εb (fourierSin n.natAbs)) :
    ‖starFourierModeFluct L m n y‖ ≤ Real.sqrt 2 * εb := by
  simpa [starFourierModeFluct] using norm_fourierModeDiff_le_of_not_badSets hεb hcos hsin

private lemma natAbs_cast_eq_abs (n : ℤ) : ((n.natAbs : ℕ) : ℝ) = |(n : ℝ)| := by
  rcases le_total 0 n with h0 | h0
  · rw [abs_of_nonneg (by exact_mod_cast h0), ← Int.cast_natCast, Int.natAbs_of_nonneg h0]
  · rw [abs_of_nonpos (by exact_mod_cast h0), ← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos h0,
      Int.cast_neg]

private lemma summable_nat_inv_sq : Summable fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := by
  simpa [one_div] using hasSum_zeta_two.summable

private lemma summable_nat_inv_cube : Summable fun n : ℕ ↦ ((n : ℝ) ^ 3)⁻¹ := by
  refine summable_nat_inv_sq.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  cases n with
  | zero => simp
  | succ k =>
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg ((k + 1 : ℕ) : ℝ)])

private lemma summable_nat_inv_pow_four : Summable fun n : ℕ ↦ ((n : ℝ) ^ 4)⁻¹ := by
  refine summable_nat_inv_sq.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  cases n with
  | zero => simp
  | succ k =>
    have hk : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hsq : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    exact inv_anti₀ (by positivity) (by nlinarith)

private lemma summable_int_inv_pow_four : Summable fun n : ℤ ↦ ((n : ℝ) ^ 4)⁻¹ := by
  have hs2 : Summable fun n : ℤ ↦ ((n : ℝ) ^ 2)⁻¹ :=
    summable_int_iff_summable_nat_and_neg.mpr
      ⟨summable_nat_inv_sq, by simpa using summable_nat_inv_sq⟩
  refine hs2.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← natAbs_cast_eq_abs]; exact_mod_cast Int.natAbs_pos.mpr hn
    have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith
    exact inv_anti₀ (by positivity) (by nlinarith)

private lemma tsum_nat_inv_cube_le : ∑' n : ℕ, ((n : ℝ) ^ 3)⁻¹ ≤ 263 / 216 := by
  have hsplit := summable_nat_inv_cube.sum_add_tsum_nat_add 4
  have htail : ∑' k : ℕ, (((k + 4 : ℕ) : ℝ) ^ 3)⁻¹ ≤ 1 / 18 := by
    refine ((summable_nat_add_iff 4).mpr summable_nat_inv_cube).tsum_le_of_sum_range_le fun N ↦ ?_
    have hstep : ∀ k : ℕ, (((k + 4 : ℕ) : ℝ) ^ 3)⁻¹ ≤
        (2 * ((k + 3 : ℕ) : ℝ) ^ 2)⁻¹ - (2 * ((k + 4 : ℕ) : ℝ) ^ 2)⁻¹ := fun k ↦ by
      have ha : (0 : ℝ) < ((k + 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hb : (0 : ℝ) < ((k + 4 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hba : ((k + 4 : ℕ) : ℝ) = ((k + 3 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hdiff : (2 * ((k + 3 : ℕ) : ℝ) ^ 2)⁻¹ - (2 * ((k + 4 : ℕ) : ℝ) ^ 2)⁻¹ =
          (2 * ((k + 3 : ℕ) : ℝ) + 1) / (2 * ((k + 3 : ℕ) : ℝ) ^ 2 * ((k + 4 : ℕ) : ℝ) ^ 2) := by
        field_simp; rw [hba]; ring
      rw [hdiff, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity), hba]; nlinarith
    calc ∑ k ∈ Finset.range N, (((k + 4 : ℕ) : ℝ) ^ 3)⁻¹
        ≤ ∑ k ∈ Finset.range N,
            ((2 * ((k + 3 : ℕ) : ℝ) ^ 2)⁻¹ - (2 * ((k + 4 : ℕ) : ℝ) ^ 2)⁻¹) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = (2 * ((0 + 3 : ℕ) : ℝ) ^ 2)⁻¹ - (2 * ((N + 3 : ℕ) : ℝ) ^ 2)⁻¹ :=
          Finset.sum_range_sub' (fun k ↦ (2 * ((k + 3 : ℕ) : ℝ) ^ 2)⁻¹) N
      _ ≤ 1 / 18 := by
          rw [show (2 * ((0 + 3 : ℕ) : ℝ) ^ 2)⁻¹ = (1 / 18 : ℝ) by norm_num]
          exact sub_le_self _ (by positivity)
  have hhead : ∑ i ∈ Finset.range 4, ((i : ℝ) ^ 3)⁻¹ = 251 / 216 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num
  linarith

private lemma tsum_nat_inv_pow_four_ge_one : (1 : ℝ) ≤ ∑' n : ℕ, ((n : ℝ) ^ 4)⁻¹ := by
  simpa using summable_nat_inv_pow_four.le_tsum 1 (fun _ _ ↦ by positivity)

private lemma tsum_int_pos_eq_two_mul_nat {g : ℕ → ℝ} (hg0 : ∀ k, 0 ≤ g k)
    (hg : Summable fun k : ℕ ↦ g (k + 1)) :
    ∑' n : {n : ℤ // (0 : ℤ) < |n|}, g n.1.natAbs = 2 * ∑' k : ℕ, g (k + 1) := by
  let e : Bool × ℕ ≃ {n : ℤ // (0 : ℤ) < |n|} :=
    { toFun := fun p ↦
        if p.1 then ⟨-((p.2 + 1 : ℕ) : ℤ), by
          rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Nat.succ_pos p.2⟩
        else ⟨((p.2 + 1 : ℕ) : ℤ), by
          rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast Nat.succ_pos p.2⟩
      invFun := fun ⟨n, _⟩ ↦ (n < 0, n.natAbs - 1)
      left_inv := fun ⟨b, k⟩ ↦ by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.natAbs_natCast, add_tsub_cancel_right]
          exact Prod.ext (decide_eq_false (by omega)) rfl
        · simp only [↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast, add_tsub_cancel_right]
          exact Prod.ext (decide_eq_true (by omega)) rfl
      right_inv := fun ⟨n, hn⟩ ↦ by
        apply Subtype.ext
        have hlt : 1 ≤ n.natAbs := by
          have : (0 : ℤ) < (n.natAbs : ℤ) := by rwa [← Int.natCast_natAbs] at hn
          omega
        by_cases hneg : n < 0
        · simp only [hneg, decide_true, ↓reduceIte, Nat.sub_add_cancel hlt]; omega
        · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.sub_add_cancel hlt]
          omega }
  rw [← e.tsum_eq]
  have hval : ∀ p : Bool × ℕ, (e p).1.natAbs = p.2 + 1 := fun ⟨b, _⟩ ↦ by
    cases b <;> simp [e] <;> omega
  simp_rw [hval]
  have hprod : Summable fun p : Bool × ℕ ↦ g (p.2 + 1) :=
    (summable_prod_of_nonneg (fun _ ↦ hg0 _)).mpr ⟨fun _ ↦ hg, Summable.of_finite⟩
  rw [hprod.tsum_prod]; simp [two_mul]

private lemma sum_max_pow_four_bound {D : ℕ} :
    ∑ n₂ ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).erase 0,
      (((n₂ : ℝ) ^ 4)⁻¹ +
        ∑' n₁ : {n : ℤ // n ≠ 0}, ((max |(n₁.1 : ℝ)| |(n₂ : ℝ)|) ^ 4)⁻¹) ≤
    8 * ∑' k : ℕ, ((k : ℝ) ^ 3)⁻¹ - 2 * ∑' k : ℕ, ((k : ℝ) ^ 4)⁻¹ := by
  have hterm : ∀ k : ℕ, 1 ≤ k →
      ((k : ℝ) ^ 4)⁻¹ + ∑' n₁ : {n : ℤ // n ≠ 0}, ((max |(n₁.1 : ℝ)| (k : ℝ)) ^ 4)⁻¹ =
      ((k : ℝ) ^ 4)⁻¹ + 2 * ((k : ℝ) ^ 3)⁻¹ + 2 * ∑' j : ℕ, (((j + (k + 1) : ℕ) : ℝ) ^ 4)⁻¹ := by
    intro k hk
    have hpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hsumm : Summable fun m : ℕ ↦ ((max (((m + 1 : ℕ) : ℝ)) (k : ℝ)) ^ 4)⁻¹ :=
      ((summable_nat_add_iff 1).mpr summable_nat_inv_pow_four).of_nonneg_of_le
        (fun _ ↦ by positivity) fun m ↦ inv_anti₀ (by positivity) (by gcongr; exact le_max_left _ _)
    have hsym : ∑' n₁ : {n : ℤ // n ≠ 0}, ((max |(n₁.1 : ℝ)| (k : ℝ)) ^ 4)⁻¹ =
        2 * ∑' m : ℕ, ((max (((m + 1 : ℕ) : ℝ)) (k : ℝ)) ^ 4)⁻¹ := by
      have hconv : (fun n₁ : {n : ℤ // n ≠ 0} ↦ ((max |(n₁.1 : ℝ)| (k : ℝ)) ^ 4)⁻¹) =
          fun n₁ ↦ ((max ((n₁.1.natAbs : ℕ) : ℝ) (k : ℝ)) ^ 4)⁻¹ := by
        ext ⟨n₁, _⟩; rw [natAbs_cast_eq_abs]
      let e : {n : ℤ // n ≠ 0} ≃ {n : ℤ // (0 : ℤ) < |n|} :=
        Equiv.subtypeEquivRight fun n ↦ abs_pos.symm
      rw [hconv]
      have heq : ∑' n₁ : {n : ℤ // n ≠ 0}, ((max ((n₁.1.natAbs : ℕ) : ℝ) (k : ℝ)) ^ 4)⁻¹ =
          ∑' n₁ : {n : ℤ // (0 : ℤ) < |n|}, ((max ((n₁.1.natAbs : ℕ) : ℝ) (k : ℝ)) ^ 4)⁻¹ :=
        e.tsum_eq fun n : {n : ℤ // (0 : ℤ) < |n|} ↦ ((max ((n.1.natAbs : ℕ) : ℝ) (k : ℝ)) ^ 4)⁻¹
      rw [heq]
      exact tsum_int_pos_eq_two_mul_nat
        (g := fun m : ℕ ↦ ((max (m : ℝ) (k : ℝ)) ^ 4)⁻¹) (fun _ ↦ by positivity) hsumm
    have hhead : ∑ m ∈ Finset.range k, ((max (((m + 1 : ℕ) : ℝ)) (k : ℝ)) ^ 4)⁻¹ =
        ((k : ℝ) ^ 3)⁻¹ := by
      rw [Finset.sum_congr rfl fun m hm ↦ by
        rw [max_eq_right (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hm))],
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp
    have htail : ∑' j : ℕ, ((max (((j + k + 1 : ℕ) : ℝ)) (k : ℝ)) ^ 4)⁻¹ =
        ∑' j : ℕ, (((j + (k + 1) : ℕ) : ℝ) ^ 4)⁻¹ :=
      tsum_congr fun j ↦ by
        rw [max_eq_left (by exact_mod_cast (by omega : k ≤ j + k + 1)), Nat.add_assoc]
    rw [hsym, ← hsumm.sum_add_tsum_nat_add k, hhead, htail]; ring
  have hpair : ∑ n₂ ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).erase 0,
      (((n₂ : ℝ) ^ 4)⁻¹ +
        ∑' n₁ : {n : ℤ // n ≠ 0}, ((max |(n₁.1 : ℝ)| |(n₂ : ℝ)|) ^ 4)⁻¹) =
      2 * ∑ k ∈ Finset.Icc 1 D,
        (((k : ℝ) ^ 4)⁻¹ +
          ∑' n₁ : {n : ℤ // n ≠ 0}, ((max |(n₁.1 : ℝ)| (k : ℝ)) ^ 4)⁻¹) := by
    have hS : (Finset.Icc (-(D : ℤ)) (D : ℤ)).erase 0 =
        (Finset.Icc 1 D).image (fun k : ℕ ↦ (k : ℤ)) ∪
          (Finset.Icc 1 D).image (fun k : ℕ ↦ -(k : ℤ)) := by
      ext z; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hz0, hlo, hhi⟩
        by_cases hpos : 0 < z
        · exact Or.inl ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩
        · exact Or.inr ⟨z.natAbs, ⟨by omega, by omega⟩, by omega⟩
      · rintro (⟨k, ⟨hk1, hkD⟩, rfl⟩ | ⟨k, ⟨hk1, hkD⟩, rfl⟩) <;> omega
    have hdisj : Disjoint ((Finset.Icc 1 D).image (fun k : ℕ ↦ (k : ℤ)))
        ((Finset.Icc 1 D).image (fun k : ℕ ↦ -(k : ℤ))) :=
      Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
        simp only [Finset.mem_image, Finset.mem_Icc] at hz1 hz2
        rcases hz1 with ⟨k₁, ⟨h1, _⟩, rfl⟩; rcases hz2 with ⟨k₂, ⟨h2, _⟩, h3⟩; omega
    rw [hS, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h),
      Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective (neg_inj.mp h)), two_mul]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
    · exact Finset.sum_congr rfl fun k _ ↦ by
        have hpow : (-(k : ℝ)) ^ 4 = (k : ℝ) ^ 4 := by ring
        simp [hpow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hs_ite : ∀ k : ℕ, Summable fun m : ℕ ↦ if k < m then ((m : ℝ) ^ 4)⁻¹ else 0 := fun k ↦
    summable_nat_inv_pow_four.of_nonneg_of_le (fun m ↦ by split_ifs <;> positivity)
      (fun m ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hdouble : ∑ k ∈ Finset.Icc 1 D, ∑' j : ℕ, (((j + (k + 1) : ℕ) : ℝ) ^ 4)⁻¹ ≤
      ∑' j : ℕ, ((j : ℝ) ^ 3)⁻¹ - ∑' j : ℕ, ((j : ℝ) ^ 4)⁻¹ := by
    have hrewrite : ∀ k : ℕ, ∑' j : ℕ, (((j + (k + 1) : ℕ) : ℝ) ^ 4)⁻¹ =
        ∑' m : ℕ, if k < m then ((m : ℝ) ^ 4)⁻¹ else 0 := fun k ↦ by
      have h2 := (hs_ite k).sum_add_tsum_nat_add (k + 1)
      have hzero : ∑ i ∈ Finset.range (k + 1), (if k < i then ((i : ℝ) ^ 4)⁻¹ else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have : ¬ k < i := by have := Finset.mem_range.mp hi; omega
          simp [this]
      rw [hzero, zero_add] at h2
      rw [← h2]; exact tsum_congr fun j ↦ by simp [show k < j + (k + 1) by omega]
    simp_rw [hrewrite]
    rw [← Summable.tsum_finsetSum (fun k _ ↦ hs_ite k),
      ← Summable.tsum_sub summable_nat_inv_cube summable_nat_inv_pow_four]
    refine Summable.tsum_le_tsum (fun m ↦ ?_) (summable_sum fun k _ ↦ hs_ite k)
      (summable_nat_inv_cube.sub summable_nat_inv_pow_four)
    cases m with
    | zero => simp
    | succ r =>
      have hcard : ((Finset.Icc 1 D).filter (· < r + 1)).card ≤ r :=
        (Finset.card_le_card (t := Finset.Icc 1 r) fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega).trans_eq (by simp)
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have heq : (r : ℝ) * (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹ =
          (((r + 1 : ℕ) : ℝ) ^ 3)⁻¹ - (((r + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by
        have hpos : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
        field_simp; push_cast; ring
      rw [← heq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have hsum4 : ∑ k ∈ Finset.Icc 1 D, ((k : ℝ) ^ 4)⁻¹ ≤ ∑' k : ℕ, ((k : ℝ) ^ 4)⁻¹ :=
    summable_nat_inv_pow_four.sum_le_tsum _ fun _ _ ↦ by positivity
  have hsum3 : ∑ k ∈ Finset.Icc 1 D, ((k : ℝ) ^ 3)⁻¹ ≤ ∑' k : ℕ, ((k : ℝ) ^ 3)⁻¹ :=
    summable_nat_inv_cube.sum_le_tsum _ fun _ _ ↦ by positivity
  rw [hpair, Finset.sum_congr rfl fun k hk ↦ hterm k (Finset.mem_Icc.mp hk).1]
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; linarith

private lemma numerical_zetaL_constant :
    30 * Real.sqrt 2 * (8 * (263 / 216 : ℝ) - 2 * 1) / (2 * Real.pi) ^ 4 ≤ 1 / 4 := by
  have hsqrt : Real.sqrt 2 ≤ 3 / 2 := (Real.sqrt_le_iff).mpr (by norm_num)
  have hpi4 : (2 * 3.14 : ℝ) ^ 4 ≤ (2 * Real.pi) ^ 4 := by gcongr; exact Real.pi_gt_d2.le
  rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
  have h1 : 30 * Real.sqrt 2 * (8 * (263 / 216 : ℝ) - 2 * 1) * 4 ≤
      30 * (3 / 2 : ℝ) * (8 * (263 / 216 : ℝ) - 2 * 1) * 4 := by
    have : 0 ≤ (8 * (263 / 216 : ℝ) - 2 * 1) := by norm_num
    nlinarith
  have h2 : 30 * (3 / 2 : ℝ) * (8 * (263 / 216 : ℝ) - 2 * 1) * 4 ≤ (2 * 3.14 : ℝ) ^ 4 := by
    norm_num
  linarith

/-- Pointwise low-frequency control: whenever the leaf shadowing configuration avoids the `2 D`
real cosine/sine bad sets at threshold `30 / (α * K) * ε`, the low-frequency sum satisfies
`‖starZetaL L m h θ α ω x xs D t‖ ≤ ε / 4` (`lemma:zeta3`, `eq:epsilon_E`). -/
theorem norm_starZetaL_le_of_not_mem_badSet {L : ℕ} (m : Measure UnitAddCircle)
    [IsProbabilityMeasure m] {h : Ω → UnitAddCircle → UnitAddCircle → ℝ} {θ : Ω → Ω}
    {α K ε : ℝ} (hα : 0 < α) (hK : 0 < K) (hε : 0 < ε) {ω : Ω}
    {x xs : ℕ → Fin (L + 1) → UnitAddCircle} {D t : ℕ}
    (hC4 : IsTorusC4 (Function.uncurry (h (θ^[t] ω))) ∧
      torusC4Norm (Function.uncurry (h (θ^[t] ω))) ≤ K)
    (hgood : ∀ k ∈ Finset.Icc 1 D,
      (fun j : Fin L ↦ xs t j.succ) ∉
        badSet Finset.univ m (30 / (α * K) * ε) (fourierCos k) ∧
      (fun j : Fin L ↦ xs t j.succ) ∉
        badSet Finset.univ m (30 / (α * K) * ε) (fourierSin k)) :
    ‖starZetaL L m h θ α ω x xs D t‖ ≤ ε / 4 := by
  let f : UnitAddCircle × UnitAddCircle → ℝ := Function.uncurry (h (θ^[t] ω))
  let εb : ℝ := 30 / (α * K) * ε
  have hf : IsTorusC4 f := hC4.1
  have hfK : torusC4Norm f ≤ K := hC4.2
  have hpi4 : (0 : ℝ) < (2 * Real.pi) ^ 4 := by positivity
  let coeffSum : ℤ → ℂ := fun n₂ ↦ torusFourierCoeff f 0 n₂ +
    ∑' n₁ : {n : ℤ // n ≠ 0}, torusFourierCoeff f n₁.1 n₂ * fourier n₁.1 (x t 0)
  rw [starZetaL_def, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα]
  have hterm : ∀ n₂ ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).erase 0,
      ‖coeffSum n₂ * starFourierModeFluct L m n₂ (fun j ↦ xs t j.succ)‖ ≤
      K / (2 * Real.pi) ^ 4 *
        (((n₂ : ℝ) ^ 4)⁻¹ + ∑' n₁ : {n : ℤ // n ≠ 0}, ((max |(n₁.1 : ℝ)| |(n₂ : ℝ)|) ^ 4)⁻¹) *
        (Real.sqrt 2 * εb) := fun n₂ hn₂ ↦ by
    have hn₂0 : n₂ ≠ 0 := (Finset.mem_erase.mp hn₂).1
    have hnat : n₂.natAbs ∈ Finset.Icc 1 D := by
      have := Finset.mem_Icc.mp (Finset.mem_erase.mp hn₂).2; rw [Finset.mem_Icc]; omega
    have hfluct := norm_starFourierModeFluct_le_of_not_mem_badSet m (by positivity : 0 ≤ εb)
      (hgood _ hnat).1 (hgood _ hnat).2
    have h0 : ‖torusFourierCoeff f 0 n₂‖ ≤ K / (2 * Real.pi) ^ 4 * ((n₂ : ℝ) ^ 4)⁻¹ :=
      ((hf.norm_torusFourierCoeff_zero_right_le hn₂0).trans
        (div_le_div_of_nonneg_right hfK (by positivity))).trans_eq (by ring)
    have hs_left : Summable fun n₁ : ℤ ↦ ‖torusFourierCoeff f n₁ n₂‖ :=
      hf.summable_norm_torusFourierCoeff.comp_injective (i := fun n₁ : ℤ ↦ (n₁, n₂))
        fun _ _ h ↦ (Prod.mk.inj h).1
    have hs1 : Summable fun n₁ : {n : ℤ // n ≠ 0} ↦
        ‖torusFourierCoeff f n₁.1 n₂ * fourier n₁.1 (x t 0)‖ := by
      simpa only [Function.comp_def, norm_mul, norm_fourier_eq_one, mul_one] using
        hs_left.subtype (fun n : ℤ ↦ n ≠ 0)
    have hsmax : Summable fun n₁ : {n : ℤ // n ≠ 0} ↦
        ((max |(n₁.1 : ℝ)| |(n₂ : ℝ)|) ^ 4)⁻¹ :=
      (summable_int_inv_pow_four.subtype (fun n : ℤ ↦ n ≠ 0)).of_nonneg_of_le
        (fun _ ↦ by positivity) fun ⟨n₁, _⟩ ↦ by
          change ((max |(n₁ : ℝ)| |(n₂ : ℝ)|) ^ 4)⁻¹ ≤ ((n₁ : ℝ) ^ 4)⁻¹
          rw [show (n₁ : ℝ) ^ 4 = |(n₁ : ℝ)| ^ 4 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
          exact inv_anti₀ (by positivity) (by gcongr; exact le_max_left _ _)
    have h1 : ‖∑' n₁ : {n : ℤ // n ≠ 0}, torusFourierCoeff f n₁.1 n₂ * fourier n₁.1 (x t 0)‖ ≤
        K / (2 * Real.pi) ^ 4 *
          ∑' n₁ : {n : ℤ // n ≠ 0}, ((max |(n₁.1 : ℝ)| |(n₂ : ℝ)|) ^ 4)⁻¹ := by
      rw [← tsum_mul_left]
      refine (norm_tsum_le_tsum_norm hs1).trans (hs1.tsum_le_tsum (fun ⟨n₁, hn₁⟩ ↦ ?_)
        (hsmax.mul_left _))
      rw [norm_mul, norm_fourier_eq_one, mul_one]
      have hmpos : (0 : ℝ) < max |(n₁ : ℝ)| |(n₂ : ℝ)| :=
        lt_of_lt_of_le (abs_pos.mpr (Int.cast_ne_zero.mpr hn₁)) (le_max_left _ _)
      have hdiv : ‖torusFourierCoeff f n₁ n₂‖ ≤
          torusC4Norm f / ((2 * Real.pi) ^ 4 * (max |(n₁ : ℝ)| |(n₂ : ℝ)|) ^ 4) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith [hf.decay_sup n₁ n₂])
      exact (hdiv.trans (div_le_div_of_nonneg_right hfK (by positivity))).trans_eq (by ring)
    have hcoeff : ‖coeffSum n₂‖ ≤ K / (2 * Real.pi) ^ 4 *
        (((n₂ : ℝ) ^ 4)⁻¹ + ∑' n₁ : {n : ℤ // n ≠ 0}, ((max |(n₁.1 : ℝ)| |(n₂ : ℝ)|) ^ 4)⁻¹) :=
      ((norm_add_le _ _).trans (add_le_add h0 h1)).trans_eq (by ring)
    rw [norm_mul]
    exact mul_le_mul hcoeff hfluct (norm_nonneg _)
      (mul_nonneg (by positivity) (add_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)))
  have hsum_le : ∑ n₂ ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).erase 0,
      (((n₂ : ℝ) ^ 4)⁻¹ +
        ∑' n₁ : {n : ℤ // n ≠ 0}, ((max |(n₁.1 : ℝ)| |(n₂ : ℝ)|) ^ 4)⁻¹) ≤
      8 * (263 / 216 : ℝ) - 2 * 1 :=
    sum_max_pow_four_bound.trans (by linarith [tsum_nat_inv_cube_le, tsum_nat_inv_pow_four_ge_one])
  calc α * ‖∑ n₂ ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).erase 0,
            coeffSum n₂ * starFourierModeFluct L m n₂ (fun j ↦ xs t j.succ)‖
      ≤ α * ∑ n₂ ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).erase 0,
          ‖coeffSum n₂ * starFourierModeFluct L m n₂ (fun j ↦ xs t j.succ)‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ α * (K / (2 * Real.pi) ^ 4) * (Real.sqrt 2 * εb) *
          ∑ n₂ ∈ (Finset.Icc (-(D : ℤ)) (D : ℤ)).erase 0,
            (((n₂ : ℝ) ^ 4)⁻¹ +
              ∑' n₁ : {n : ℤ // n ≠ 0}, ((max |(n₁.1 : ℝ)| |(n₂ : ℝ)|) ^ 4)⁻¹) := by
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hα.le).trans_eq ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    _ ≤ α * (K / (2 * Real.pi) ^ 4) * (Real.sqrt 2 * εb) * (8 * (263 / 216 : ℝ) - 2 * 1) := by
        gcongr
    _ = (30 * Real.sqrt 2 * (8 * (263 / 216 : ℝ) - 2 * 1) / (2 * Real.pi) ^ 4) * ε := by
        dsimp only [εb]; field_simp
    _ ≤ ε / 4 := (mul_le_mul_of_nonneg_right numerical_zetaL_constant hε.le).trans_eq (by ring)

private lemma badSet_exp_eq (L : ℕ) {α K ε : ℝ} (hα : 0 < α) (hK : 0 < K) :
    -(L : ℝ) * 2⁻¹ * (1 : ℝ)⁻¹ ^ 2 * (30 / (α * K) * ε) ^ 2 =
      -(L : ℝ) * ε ^ 2 * α⁻¹ ^ 2 * (450 / K ^ 2) := by
  have hα0 : α ≠ 0 := hα.ne'; have hK0 : K ≠ 0 := hK.ne'; field_simp; ring

/-- **Lemma `lemma:zeta3`**: Under uniform orbit-wise $C^4$ control `torusC4Norm ≤ K` and
$m^{\otimes L}$-typicality of the shadowing leaf orbit, the asymptotic visit frequency of
`{t | ε / 4 < ‖starZetaL L m h θ α ω x xs D t‖}` is at most
`4 * D * exp (-L * ε^2 * α⁻¹^2 * (450 / K^2))`. -/
theorem starZetaL_badFreq_le {L : ℕ} (hL : 1 ≤ L) (m : Measure UnitAddCircle)
    [IsProbabilityMeasure m] {h : Ω → UnitAddCircle → UnitAddCircle → ℝ} {θ : Ω → Ω}
    {α K ε : ℝ} (hα : 0 < α) (hK : 0 < K) (hε : 0 < ε) {ω : Ω}
    {x xs : ℕ → Fin (L + 1) → UnitAddCircle} (D : ℕ)
    (hC4 : ∀ t, IsTorusC4 (Function.uncurry (h (θ^[t] ω))) ∧
      torusC4Norm (Function.uncurry (h (θ^[t] ω))) ≤ K)
    (htyp : ∀ f : C(Fin L → UnitAddCircle, ℝ),
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (fun j ↦ xs t j.succ))
        atTop (𝓝 (∫ y, f y ∂(Measure.pi fun _ : Fin L ↦ m)))) :
    limsup (fun T ↦ visitFreq {t : ℕ | ε / 4 < ‖starZetaL L m h θ α ω x xs D t‖} id T) atTop ≤
      4 * (D : ℝ) * Real.exp (-(L : ℝ) * ε ^ 2 * α⁻¹ ^ 2 * (450 / K ^ 2)) := by
  let u : ℕ → Fin L → UnitAddCircle := fun t j ↦ xs t j.succ
  let εb : ℝ := 30 / (α * K) * ε
  have hεb : 0 < εb := by positivity
  let idx : Finset (Bool × ℕ) := Finset.univ ×ˢ Finset.Icc 1 D
  let B : Bool × ℕ → Set (Fin L → UnitAddCircle) :=
    fun p ↦ badSet Finset.univ m εb (modeTrig p.1 p.2)
  have hsub : ∀ T : ℕ,
      visitFreq {t : ℕ | ε / 4 < ‖starZetaL L m h θ α ω x xs D t‖} id T ≤
        visitFreq (⋃ p ∈ idx, B p) u T := fun T ↦ by
    rw [visitFreq_def, visitFreq_def]
    gcongr with t
    by_cases ht : ε / 4 < ‖starZetaL L m h θ α ω x xs D t‖
    · have hu : u t ∈ ⋃ p ∈ idx, B p := by
        by_contra hnot
        have hgood : ∀ k ∈ Finset.Icc 1 D,
            u t ∉ badSet Finset.univ m εb (fourierCos k) ∧
            u t ∉ badSet Finset.univ m εb (fourierSin k) := fun k hk ↦
          ⟨fun hm ↦ hnot (Set.mem_iUnion₂.mpr ⟨(false, k),
            Finset.mem_product.mpr ⟨Finset.mem_univ false, hk⟩, hm⟩),
           fun hm ↦ hnot (Set.mem_iUnion₂.mpr ⟨(true, k),
            Finset.mem_product.mpr ⟨Finset.mem_univ true, hk⟩, hm⟩)⟩
        linarith [norm_starZetaL_le_of_not_mem_badSet (x := x) m hα hK hε (hC4 t) hgood]
      simp [ht, hu]
    · simp only [Set.mem_ofPred_eq, id_eq, ht, not_false_eq_true, Set.indicator_of_notMem]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hS : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have heach : ∀ p ∈ idx,
      limsup (fun T ↦ visitFreq (B p) u T) atTop ≤
        2 * Real.exp (-(L : ℝ) * ε ^ 2 * α⁻¹ ^ 2 * (450 / K ^ 2)) := fun p hp ↦ by
    have hnorm := norm_modeTrig_eq_one p.1 (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1
    have h1 := limsup_visitFreq_badSet_le hS (modeTrig p.1 p.2) (by rw [hnorm]; exact zero_lt_one)
      hεb htyp
    rwa [Finset.card_univ, Fintype.card_fin, hnorm, badSet_exp_eq L hα hK] at h1
  calc limsup (fun T ↦ visitFreq {t : ℕ | ε / 4 < ‖starZetaL L m h θ α ω x xs D t‖} id T) atTop
      ≤ limsup (fun T ↦ visitFreq (⋃ p ∈ idx, B p) u T) atTop :=
        limsup_le_limsup (Eventually.of_forall hsub)
          (isCoboundedUnder_le_of_le atTop (visitFreq_nonneg _ id))
          (isBoundedUnder_of ⟨1, visitFreq_le_one _ u⟩)
    _ ≤ ∑ p ∈ idx, limsup (fun T ↦ visitFreq (B p) u T) atTop := limsup_visitFreq_biUnion_le idx B u
    _ ≤ ∑ _p ∈ idx, (2 * Real.exp (-(L : ℝ) * ε ^ 2 * α⁻¹ ^ 2 * (450 / K ^ 2))) :=
        Finset.sum_le_sum heach
    _ = 4 * (D : ℝ) * Real.exp (-(L : ℝ) * ε ^ 2 * α⁻¹ ^ 2 * (450 / K ^ 2)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, idx, Finset.card_product, Finset.card_univ,
          Fintype.card_bool, Nat.card_Icc, add_tsub_cancel_right]
        push_cast; ring

/-- **Finite-time window union bound (`thm:star_ACS`(ii))**: Given a probability space `(X, μ)` and
an orbit family `xs : X → ℕ → Fin (L + 1) → UnitAddCircle` whose leaf projection at each time
`t ∈ [t₀, t₀ + T)` pushes `μ` forward to `m^{\otimes L}`, the `μ`-measure of the event that
`∃ t ∈ [t₀, t₀ + T), ε / 4 < ‖starZetaL ...‖` is at most
`4 * T * D * exp (-L * ε^2 * α⁻¹^2 * (450 / K^2))`. -/
theorem star_badEvent_measureReal_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {L : ℕ} (hL : 1 ≤ L) (m : Measure UnitAddCircle)
    [IsProbabilityMeasure m] {h : Ω → UnitAddCircle → UnitAddCircle → ℝ} {θ : Ω → Ω}
    {α K ε : ℝ} (hα : 0 < α) (hK : 0 < K) (hε : 0 < ε)
    {ωof : X → Ω} {x xs : X → ℕ → Fin (L + 1) → UnitAddCircle} (D t₀ T : ℕ)
    (hC4 : ∀ s t, IsTorusC4 (Function.uncurry (h (θ^[t] (ωof s)))) ∧
      torusC4Norm (Function.uncurry (h (θ^[t] (ωof s)))) ≤ K)
    (hmp : ∀ t ∈ Finset.Ico t₀ (t₀ + T),
      MeasurePreserving (fun s : X ↦ fun j : Fin L ↦ xs s t j.succ) μ
        (Measure.pi fun _ : Fin L ↦ m)) :
    μ.real {s : X | ∃ t ∈ Finset.Ico t₀ (t₀ + T),
        ε / 4 < ‖starZetaL L m h θ α (ωof s) (x s) (xs s) D t‖} ≤
      4 * (T : ℝ) * (D : ℝ) * Real.exp (-(L : ℝ) * ε ^ 2 * α⁻¹ ^ 2 * (450 / K ^ 2)) := by
  let εb : ℝ := 30 / (α * K) * ε
  let idx : Finset (ℕ × (Bool × ℕ)) :=
    Finset.Ico t₀ (t₀ + T) ×ˢ (Finset.univ ×ˢ Finset.Icc 1 D)
  let Q : ℕ × (Bool × ℕ) → Set X := fun q ↦
    (fun s : X ↦ fun j : Fin L ↦ xs s q.1 j.succ) ⁻¹'
      badSet Finset.univ m εb (modeTrig q.2.1 q.2.2)
  have hsub : {s : X | ∃ t ∈ Finset.Ico t₀ (t₀ + T),
        ε / 4 < ‖starZetaL L m h θ α (ωof s) (x s) (xs s) D t‖} ⊆ ⋃ q ∈ idx, Q q := by
    intro s ⟨t, ht, hgt⟩
    by_contra hnot
    have hgood : ∀ k ∈ Finset.Icc 1 D,
        (fun j : Fin L ↦ xs s t j.succ) ∉ badSet Finset.univ m εb (fourierCos k) ∧
        (fun j : Fin L ↦ xs s t j.succ) ∉ badSet Finset.univ m εb (fourierSin k) := fun k hk ↦
      ⟨fun hm ↦ hnot (Set.mem_iUnion₂.mpr ⟨(t, (false, k)), Finset.mem_product.mpr
        ⟨ht, Finset.mem_product.mpr ⟨Finset.mem_univ false, hk⟩⟩, hm⟩),
       fun hm ↦ hnot (Set.mem_iUnion₂.mpr ⟨(t, (true, k)), Finset.mem_product.mpr
        ⟨ht, Finset.mem_product.mpr ⟨Finset.mem_univ true, hk⟩⟩, hm⟩)⟩
    linarith [norm_starZetaL_le_of_not_mem_badSet (x := x s) m hα hK hε (hC4 s t) hgood]
  have hS : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have heach : ∀ q ∈ idx,
      μ.real (Q q) ≤ 2 * Real.exp (-(L : ℝ) * ε ^ 2 * α⁻¹ ^ 2 * (450 / K ^ 2)) := fun q hq ↦ by
    have ht := (Finset.mem_product.mp hq).1
    have hnorm := norm_modeTrig_eq_one q.2.1
      (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_product.mp hq).2).2).1
    have hmeas : MeasurableSet (badSet (Finset.univ : Finset (Fin L)) m εb
        (modeTrig q.2.1 q.2.2)) := by
      rw [badSet_def]
      have hg : Continuous fun y : Fin L → UnitAddCircle ↦
          |((Finset.univ : Finset (Fin L)).card : ℝ)⁻¹ *
            ∑ j : Fin L, modeTrig q.2.1 q.2.2 (y j) - ∫ u, modeTrig q.2.1 q.2.2 u ∂m| := by
        fun_prop
      exact (isOpen_lt continuous_const hg).measurableSet
    have hpre : μ.real (Q q) =
        (Measure.pi fun _ : Fin L ↦ m).real (badSet Finset.univ m εb (modeTrig q.2.1 q.2.2)) := by
      simp only [Measure.real, Q, (hmp q.1 ht).measure_preimage hmeas.nullMeasurableSet]
    rw [hpre]
    have h1 := measureReal_badSet_le (m := m) hS (modeTrig q.2.1 q.2.2)
      (by rw [hnorm]; exact zero_lt_one) (by positivity : 0 ≤ εb)
    rwa [Finset.card_univ, Fintype.card_fin, hnorm, badSet_exp_eq L hα hK] at h1
  calc μ.real {s : X | ∃ t ∈ Finset.Ico t₀ (t₀ + T),
          ε / 4 < ‖starZetaL L m h θ α (ωof s) (x s) (xs s) D t‖}
      ≤ μ.real (⋃ q ∈ idx, Q q) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ q ∈ idx, μ.real (Q q) := measureReal_biUnion_finset_le idx Q
    _ ≤ ∑ _q ∈ idx, (2 * Real.exp (-(L : ℝ) * ε ^ 2 * α⁻¹ ^ 2 * (450 / K ^ 2))) :=
        Finset.sum_le_sum heach
    _ = 4 * (T : ℝ) * (D : ℝ) * Real.exp (-(L : ℝ) * ε ^ 2 * α⁻¹ ^ 2 * (450 / K ^ 2)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, idx, Finset.card_product, Nat.card_Ico,
          add_tsub_cancel_left, Finset.card_univ, Fintype.card_bool, Nat.card_Icc,
          add_tsub_cancel_right]
        push_cast; ring

/-- **Single-mode finite-time window union bound for `exampleCoupling`** (`sec:proof_theorem_A`
item (ii)): when the leaf shadowing error is at most `δs` on `[t₀, t₀ + T)`, each leaf time-`t`
marginal pushes `μ` forward to `AddCircle.haarAddCircle^{\otimes L}`, and
`2 * π * α * δs + α * εb ≤ ε`, the probability that `|starFluctuation| > ε` at some
`t ∈ [t₀, t₀ + T)` is at most `2 * T * exp (-L * 2⁻¹ * εb^2)`. -/
theorem star_singleMode_window_measureReal_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {L : ℕ} (hL : 1 ≤ L)
    {ωof : X → Ω} {sym : Ω → Fin 4} {θ : Ω → Ω}
    {α δs εb ε : ℝ} (hα : 0 < α) (hεb : 0 ≤ εb)
    {x xs : X → ℕ → Fin (L + 1) → UnitAddCircle} (t₀ T : ℕ)
    (hshad : ∀ s, ∀ t ∈ Finset.Ico t₀ (t₀ + T), ∀ j : Fin L,
      dist (x s t j.succ) (xs s t j.succ) ≤ δs)
    (hmp : ∀ t ∈ Finset.Ico t₀ (t₀ + T),
      MeasurePreserving (fun s : X ↦ fun j : Fin L ↦ xs s t j.succ) μ
        (Measure.pi fun _ : Fin L ↦ AddCircle.haarAddCircle))
    (hε : 2 * Real.pi * α * δs + α * εb ≤ ε) :
    μ.real {s : X | ∃ t ∈ Finset.Ico t₀ (t₀ + T),
        ε < |starFluctuation L AddCircle.haarAddCircle
          (fun ω' ↦ exampleCoupling (sym ω')) α (θ^[t] (ωof s)) (x s t)|} ≤
      2 * (T : ℝ) * Real.exp (-(L : ℝ) * 2⁻¹ * εb ^ 2) := by
  let hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let Q : ℕ → Set X := fun t ↦
    (fun s : X ↦ fun j : Fin L ↦ xs s t j.succ) ⁻¹'
      badSet Finset.univ AddCircle.haarAddCircle εb (fourierSin 1)
  have hsin1 : ∀ z : UnitAddCircle, fourierSin 1 z = circleSin z := fun z ↦ by
    rw [fourierSin_apply, circleSin_def]; norm_cast
  have hsub : {s : X | ∃ t ∈ Finset.Ico t₀ (t₀ + T),
        ε < |starFluctuation L AddCircle.haarAddCircle
          (fun ω' ↦ exampleCoupling (sym ω')) α (θ^[t] (ωof s)) (x s t)|} ⊆
      ⋃ t ∈ Finset.Ico t₀ (t₀ + T), Q t := by
    intro s ⟨t, ht, hgt⟩
    refine Set.mem_iUnion₂.mpr ⟨t, ht, ?_⟩
    by_contra hnot
    have hfluct_eq : starFluctuation L AddCircle.haarAddCircle
        (fun ω' ↦ exampleCoupling (sym ω')) α (θ^[t] (ωof s)) (x s t) =
        α * ((L : ℝ)⁻¹ * ∑ j : Fin L, circleSin (x s t j.succ)) := by
      rw [starFluctuation_def, integral_exampleCoupling_haarAddCircle]
      simp_rw [exampleCoupling_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hL0 : (L : ℝ) ≠ 0 := hLpos.ne'; field_simp; ring
    have hbad_le : |(L : ℝ)⁻¹ * ∑ j : Fin L, circleSin (xs s t j.succ)| ≤ εb := by
      change (fun j : Fin L ↦ xs s t j.succ) ∉
        badSet Finset.univ AddCircle.haarAddCircle εb (fourierSin 1) at hnot
      rw [mem_badSet, not_lt, Finset.card_univ, Fintype.card_fin] at hnot
      simpa only [hsin1, integral_circleSin_haarAddCircle, sub_zero] using hnot
    have hdiff : |α * ((L : ℝ)⁻¹ * ∑ j : Fin L, circleSin (x s t j.succ)) -
        α * ((L : ℝ)⁻¹ * ∑ j : Fin L, circleSin (xs s t j.succ))| ≤ 2 * Real.pi * α * δs := by
      have heq : α * ((L : ℝ)⁻¹ * ∑ j : Fin L, circleSin (x s t j.succ)) -
          α * ((L : ℝ)⁻¹ * ∑ j : Fin L, circleSin (xs s t j.succ)) =
          α * (L : ℝ)⁻¹ *
            ∑ j : Fin L, (circleSin (x s t j.succ) - circleSin (xs s t j.succ)) := by
        rw [Finset.sum_sub_distrib]; ring
      rw [heq, abs_mul, abs_of_nonneg (mul_nonneg hα.le (inv_nonneg.mpr hLpos.le))]
      calc α * (L : ℝ)⁻¹ * |∑ j : Fin L, (circleSin (x s t j.succ) - circleSin (xs s t j.succ))|
          ≤ α * (L : ℝ)⁻¹ *
              ∑ j : Fin L, |circleSin (x s t j.succ) - circleSin (xs s t j.succ)| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ α * (L : ℝ)⁻¹ * ∑ _j : Fin L, (2 * Real.pi * δs) := by
            gcongr with j
            exact (abs_circleSin_sub_le _ _).trans
              (mul_le_mul_of_nonneg_left (hshad s t ht j) (by positivity))
        _ = 2 * Real.pi * α * δs := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hL0 : (L : ℝ) ≠ 0 := hLpos.ne'; field_simp
    have hxs_le : |α * ((L : ℝ)⁻¹ * ∑ j : Fin L, circleSin (xs s t j.succ))| ≤ α * εb := by
      rw [abs_mul, abs_of_pos hα]; exact mul_le_mul_of_nonneg_left hbad_le hα.le
    rw [hfluct_eq] at hgt
    have htri := abs_sub_abs_le_abs_sub
      (α * ((L : ℝ)⁻¹ * ∑ j : Fin L, circleSin (x s t j.succ)))
      (α * ((L : ℝ)⁻¹ * ∑ j : Fin L, circleSin (xs s t j.succ)))
    linarith
  have hS : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hnorm1 : ‖fourierSin 1‖ = 1 := norm_fourierSin_eq_one le_rfl
  have heach : ∀ t ∈ Finset.Ico t₀ (t₀ + T),
      μ.real (Q t) ≤ 2 * Real.exp (-(L : ℝ) * 2⁻¹ * εb ^ 2) := fun t ht ↦ by
    have hmeas : MeasurableSet
        (badSet (Finset.univ : Finset (Fin L)) AddCircle.haarAddCircle εb (fourierSin 1)) := by
      rw [badSet_def]
      have hg : Continuous fun y : Fin L → UnitAddCircle ↦
          |((Finset.univ : Finset (Fin L)).card : ℝ)⁻¹ * ∑ j : Fin L, fourierSin 1 (y j) -
            ∫ u, fourierSin 1 u ∂AddCircle.haarAddCircle| := by fun_prop
      exact (isOpen_lt continuous_const hg).measurableSet
    have hpre : μ.real (Q t) = (Measure.pi fun _ : Fin L ↦ AddCircle.haarAddCircle).real
        (badSet Finset.univ AddCircle.haarAddCircle εb (fourierSin 1)) := by
      simp only [Measure.real, Q, (hmp t ht).measure_preimage hmeas.nullMeasurableSet]
    rw [hpre]
    have h1 := measureReal_badSet_le (m := AddCircle.haarAddCircle) hS (fourierSin 1)
      (by rw [hnorm1]; exact zero_lt_one) hεb
    simpa [Finset.card_univ, Fintype.card_fin, hnorm1] using h1
  calc μ.real {s : X | ∃ t ∈ Finset.Ico t₀ (t₀ + T),
          ε < |starFluctuation L AddCircle.haarAddCircle
            (fun ω' ↦ exampleCoupling (sym ω')) α (θ^[t] (ωof s)) (x s t)|}
      ≤ μ.real (⋃ t ∈ Finset.Ico t₀ (t₀ + T), Q t) := measureReal_mono hsub (measure_ne_top μ _)
    _ ≤ ∑ t ∈ Finset.Ico t₀ (t₀ + T), μ.real (Q t) :=
        measureReal_biUnion_finset_le (Finset.Ico t₀ (t₀ + T)) Q
    _ ≤ ∑ _t ∈ Finset.Ico t₀ (t₀ + T), (2 * Real.exp (-(L : ℝ) * 2⁻¹ * εb ^ 2)) :=
        Finset.sum_le_sum heach
    _ = 2 * (T : ℝ) * Real.exp (-(L : ℝ) * 2⁻¹ * εb ^ 2) := by
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, add_tsub_cancel_left]
        ring

end LowModeControl

/-! ## Section 2: Reduction Theorem on a Star Network (`thm:star`) and Sharp Single-Mode Version -/

section ReductionTheorems

variable {Ω : Type*}

/-- **Reduction Theorem on a Star (`thm:star`)**: Under uniform orbit-wise $C^4$ control
`torusC4Norm (h (θ^[t] ω)) ≤ K`, second-coordinate Lipschitz constant `Lh`, leaf shadowing within
`δs` (`4 * α * Lh * δs ≤ ε`), and $m^{\otimes L}$-typicality of the shadowing leaf orbit, the star
hub fluctuation admits `ε`-reduction with exceptional asymptotic frequency at most
`4 * fourierCutoff α K ε * exp (-L * ε^2 * α⁻¹^2 * (450 / K^2))`. -/
theorem star_reduction_theorem {L : ℕ} (hL : 1 ≤ L) (m : Measure UnitAddCircle)
    [IsProbabilityMeasure m] {h : Ω → UnitAddCircle → UnitAddCircle → ℝ} {θ : Ω → Ω}
    {α K Lh δs ε : ℝ} (hα : 0 < α) (hK : 0 < K) (hLh : 0 ≤ Lh) (hε : 0 < ε)
    {ω : Ω} {x xs : ℕ → Fin (L + 1) → UnitAddCircle}
    (hC4 : ∀ t, IsTorusC4 (Function.uncurry (h (θ^[t] ω))) ∧
      torusC4Norm (Function.uncurry (h (θ^[t] ω))) ≤ K)
    (hLip : ∀ t z y₁ y₂, |h (θ^[t] ω) z y₁ - h (θ^[t] ω) z y₂| ≤ Lh * dist y₁ y₂)
    (hshad : ∀ t (j : Fin L), dist (x t j.succ) (xs t j.succ) ≤ δs)
    (htyp : ∀ f : C(Fin L → UnitAddCircle, ℝ),
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (fun j ↦ xs t j.succ))
        atTop (𝓝 (∫ y, f y ∂(Measure.pi fun _ : Fin L ↦ m))))
    (hε_shad : 4 * α * Lh * δs ≤ ε) :
    AdmitsEpsReductionWithFreq (fun t ↦ starFluctuation L m h α (θ^[t] ω) (x t)) ε
      (4 * (fourierCutoff α K ε : ℝ) *
        Real.exp (-(L : ℝ) * ε ^ 2 * α⁻¹ ^ 2 * (450 / K ^ 2))) := by
  rw [admitsEpsReductionWithFreq_iff]
  let D : ℕ := fourierCutoff α K ε
  have hsub : {t : ℕ | ε < |starFluctuation L m h α (θ^[t] ω) (x t)|} ⊆
      {t : ℕ | ε / 4 < ‖starZetaL L m h θ α ω x xs D t‖} := by
    intro t ht
    simp only [Set.mem_ofPred_eq] at ht ⊢
    have hdecomp := starFluctuation_eq_zetaD_add_zetaH_add_zetaL hL m h θ α ω x xs D t (hC4 t).1
    have hD_le := abs_starZetaD_le hL hα.le hLh hLip hshad hε_shad t
    have hH_le := norm_starZetaH_le (x := x) (xs := xs) hL m hα hK hε (le_refl D) hC4 t
    have htri : |starFluctuation L m h α (θ^[t] ω) (x t)| ≤
        |starZetaD L h θ α ω x xs t| + ‖starZetaH L m h θ α ω x xs D t‖ +
          ‖starZetaL L m h θ α ω x xs D t‖ := by
      have h1 : ‖(starFluctuation L m h α (θ^[t] ω) (x t) : ℂ)‖ =
          |starFluctuation L m h α (θ^[t] ω) (x t)| := by rw [Complex.norm_real, Real.norm_eq_abs]
      have h2 : ‖(starZetaD L h θ α ω x xs t : ℂ)‖ = |starZetaD L h θ α ω x xs t| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [← h1, hdecomp]
      have h12 := norm_add_le (starZetaD L h θ α ω x xs t : ℂ) (starZetaH L m h θ α ω x xs D t)
      exact (norm_add_le _ _).trans (by linarith)
    linarith
  exact (limsup_le_limsup (Eventually.of_forall (visitFreq_mono hsub id))
    (isCoboundedUnder_le_of_le atTop (visitFreq_nonneg _ id))
    (isBoundedUnder_of ⟨1, visitFreq_le_one _ id⟩)).trans
    (starZetaL_badFreq_le hL m hα hK hε D hC4 htyp)

/-- Specialization of `star_reduction_theorem` with explicit orbit supremum
`K = sSup (Set.range fun t ↦ torusC4Norm (Function.uncurry (h (θ^[t] ω))))` and using the
automatic Lipschitz bound `IsTorusC4.lipschitz_snd` with `Lh = K` (`thm:star`). -/
theorem star_reduction_theorem_sSup {L : ℕ} (hL : 1 ≤ L) (m : Measure UnitAddCircle)
    [IsProbabilityMeasure m] {h : Ω → UnitAddCircle → UnitAddCircle → ℝ} {θ : Ω → Ω}
    {α δs ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {ω : Ω} {x xs : ℕ → Fin (L + 1) → UnitAddCircle}
    (hC4 : ∀ t, IsTorusC4 (Function.uncurry (h (θ^[t] ω))))
    (hbdd : BddAbove (Set.range fun t ↦ torusC4Norm (Function.uncurry (h (θ^[t] ω)))))
    (hKpos : 0 < sSup (Set.range fun t ↦ torusC4Norm (Function.uncurry (h (θ^[t] ω)))))
    (hshad : ∀ t (j : Fin L), dist (x t j.succ) (xs t j.succ) ≤ δs)
    (htyp : ∀ f : C(Fin L → UnitAddCircle, ℝ),
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (fun j ↦ xs t j.succ))
        atTop (𝓝 (∫ y, f y ∂(Measure.pi fun _ : Fin L ↦ m))))
    (hε_shad : 4 * α * sSup (Set.range fun t ↦ torusC4Norm (Function.uncurry (h (θ^[t] ω)))) *
      δs ≤ ε) :
    let K := sSup (Set.range fun t ↦ torusC4Norm (Function.uncurry (h (θ^[t] ω))))
    AdmitsEpsReductionWithFreq (fun t ↦ starFluctuation L m h α (θ^[t] ω) (x t)) ε
      (4 * (fourierCutoff α K ε : ℝ) *
        Real.exp (-(L : ℝ) * ε ^ 2 * α⁻¹ ^ 2 * (450 / K ^ 2))) := by
  intro K
  have hle : ∀ t, torusC4Norm (Function.uncurry (h (θ^[t] ω))) ≤ K := fun t ↦
    le_csSup hbdd ⟨t, rfl⟩
  exact star_reduction_theorem hL m hα hKpos hKpos.le hε (fun t ↦ ⟨hC4 t, hle t⟩)
    (fun t z y₁ y₂ ↦
      ((hC4 t).lipschitz_snd z y₁ y₂).trans (mul_le_mul_of_nonneg_right (hle t) dist_nonneg))
    hshad htyp hε_shad

/-- Sharp single-Fourier-mode reduction theorem for `exampleCoupling` with Haar stationary measure
(`sec:proof_theorem_A` item (i)): since `exampleCoupling` depends on `y` solely through
`circleSin y = sin (2π y)`, no Fourier cutoff is needed and one obtains the exact bound
`2 * exp (-L * ε^2 / (8 * α^2))` whenever `4 * π * α * δs ≤ ε`. -/
theorem star_singleMode_reduction_theorem {L : ℕ} (hL : 1 ≤ L)
    {ωof : Ω → Fin 4} {θ : Ω → Ω} {α δs ε : ℝ} (hα : 0 < α) (hε : 0 < ε)
    {ω : Ω} {x xs : ℕ → Fin (L + 1) → UnitAddCircle}
    (hshad : ∀ t (j : Fin L), dist (x t j.succ) (xs t j.succ) ≤ δs)
    (htyp : ∀ f : C(Fin L → UnitAddCircle, ℝ),
      Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (fun j ↦ xs t j.succ))
        atTop (𝓝 (∫ y, f y ∂(Measure.pi fun _ : Fin L ↦ AddCircle.haarAddCircle))))
    (hε_shad : 4 * Real.pi * α * δs ≤ ε) :
    AdmitsEpsReductionWithFreq
      (fun t ↦ starFluctuation L AddCircle.haarAddCircle
        (fun ω' ↦ exampleCoupling (ωof ω')) α (θ^[t] ω) (x t))
      ε (2 * Real.exp (-(L : ℝ) * ε ^ 2 / (8 * α ^ 2))) := by
  rw [admitsEpsReductionWithFreq_iff]
  let u : ℕ → Fin L → UnitAddCircle := fun t j ↦ xs t j.succ
  let φ : C(UnitAddCircle, ℝ) := fourierSin 1
  let εb : ℝ := ε / (2 * α)
  have hεb : 0 < εb := by positivity
  have hφ_norm : ‖φ‖ = 1 := norm_fourierSin_eq_one le_rfl
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hsin1 : ∀ z : UnitAddCircle, φ z = circleSin z := fun z ↦ by
    rw [fourierSin_apply, circleSin_def]; norm_cast
  have hfluct_eq : ∀ t : ℕ,
      starFluctuation L AddCircle.haarAddCircle (fun ω' ↦ exampleCoupling (ωof ω')) α (θ^[t] ω)
        (x t) =
        α * ((L : ℝ)⁻¹ * ∑ j : Fin L, circleSin (x t j.succ)) := fun t ↦ by
    rw [starFluctuation_def, integral_exampleCoupling_haarAddCircle]
    simp_rw [exampleCoupling_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hL0 : (L : ℝ) ≠ 0 := hLpos.ne'; field_simp; ring
  have hsub : ∀ T : ℕ,
      visitFreq {t : ℕ | ε < |starFluctuation L AddCircle.haarAddCircle
          (fun ω' ↦ exampleCoupling (ωof ω')) α (θ^[t] ω) (x t)|} id T ≤
        visitFreq (badSet Finset.univ AddCircle.haarAddCircle εb φ) u T := fun T ↦ by
    rw [visitFreq_def, visitFreq_def]; gcongr with t
    by_cases ht : ε < |starFluctuation L AddCircle.haarAddCircle
        (fun ω' ↦ exampleCoupling (ωof ω')) α (θ^[t] ω) (x t)|
    · have hu : u t ∈ badSet Finset.univ AddCircle.haarAddCircle εb φ := by
        rw [mem_badSet, Finset.card_univ, Fintype.card_fin]
        simp_rw [hsin1]
        rw [integral_circleSin_haarAddCircle, sub_zero]
        have hdiff :
            |α * ((L : ℝ)⁻¹ * ∑ j : Fin L, circleSin (x t j.succ)) -
              α * ((L : ℝ)⁻¹ * ∑ j : Fin L, circleSin (xs t j.succ))| ≤ ε / 2 := by
          have heq : α * ((L : ℝ)⁻¹ * ∑ j : Fin L, circleSin (x t j.succ)) -
              α * ((L : ℝ)⁻¹ * ∑ j : Fin L, circleSin (xs t j.succ)) =
              α * (L : ℝ)⁻¹ *
                ∑ j : Fin L, (circleSin (x t j.succ) - circleSin (xs t j.succ)) := by
            rw [Finset.sum_sub_distrib]; ring
          rw [heq, abs_mul, abs_of_nonneg (mul_nonneg hα.le (inv_nonneg.mpr hLpos.le))]
          calc α * (L : ℝ)⁻¹ *
                  |∑ j : Fin L, (circleSin (x t j.succ) - circleSin (xs t j.succ))|
              ≤ α * (L : ℝ)⁻¹ *
                  ∑ j : Fin L, |circleSin (x t j.succ) - circleSin (xs t j.succ)| := by
                gcongr; exact Finset.abs_sum_le_sum_abs _ _
            _ ≤ α * (L : ℝ)⁻¹ * ∑ _j : Fin L, (2 * Real.pi * δs) := by
                gcongr with j
                exact (abs_circleSin_sub_le _ _).trans
                  (mul_le_mul_of_nonneg_left (hshad t j) (by positivity))
            _ = 2 * Real.pi * α * δs := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                have hL0 : (L : ℝ) ≠ 0 := hLpos.ne'; field_simp
            _ ≤ ε / 2 := by linarith
        rw [hfluct_eq t] at ht
        have hgt : ε / 2 < |α * ((L : ℝ)⁻¹ * ∑ j : Fin L, circleSin (xs t j.succ))| := by
          linarith [abs_sub_abs_le_abs_sub
            (α * ((L : ℝ)⁻¹ * ∑ j : Fin L, circleSin (x t j.succ)))
            (α * ((L : ℝ)⁻¹ * ∑ j : Fin L, circleSin (xs t j.succ)))]
        rw [abs_mul, abs_of_pos hα] at hgt
        dsimp only [εb]; rw [div_lt_iff₀ (by positivity)]; linarith
      simp [ht, hu]
    · simp only [Set.mem_ofPred_eq, id_eq, ht, not_false_eq_true, Set.indicator_of_notMem]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hS : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hL⟩, Finset.mem_univ _⟩
  have hlim2 := limsup_visitFreq_badSet_le hS φ (by rw [hφ_norm]; exact zero_lt_one) hεb htyp
  rw [Finset.card_univ, Fintype.card_fin, hφ_norm,
    show -(L : ℝ) * 2⁻¹ * (1 : ℝ)⁻¹ ^ 2 * εb ^ 2 = -(L : ℝ) * ε ^ 2 / (8 * α ^ 2) by
      dsimp only [εb]; have hα0 : α ≠ 0 := hα.ne'; field_simp; ring] at hlim2
  exact (limsup_le_limsup (Eventually.of_forall hsub)
    (isCoboundedUnder_le_of_le atTop (visitFreq_nonneg _ id))
    (isBoundedUnder_of ⟨1, visitFreq_le_one _ u⟩)).trans hlim2

end ReductionTheorems

end Papers.arxiv_2408_11178
