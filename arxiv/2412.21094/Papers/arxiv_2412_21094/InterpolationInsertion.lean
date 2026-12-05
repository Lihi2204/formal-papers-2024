module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Daniel Abreu, Franz Luef, and Mohammed Ziyat, "Beurling density theorems for sampling and
interpolation on the flat cylinder", arXiv:2412.21094 (v2), https://arxiv.org/abs/2412.21094
(DOI: 10.1016/j.bulsci.2026.103892). Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_21094.InterpolationLowerBound

/-!
# One-Point Insertion Stability Bound (Lemma 9)

Formalization of Lemma 9 (`L1464`–`L1474`) from Section 4 of
`Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
- One-point insertion bound `cylinderInterpolatingConst_insert_le` (with explicit kernel
  normalization factor `cylinderFockPointwiseConst α`).
- Finite and subcritical-density corollaries (`cylinderInterpolatingConst_insert_le_of_finite`,
  `cylinderInterpolatingConst_insert_le_of_upperBeurlingDensity_lt`).
- Counterexample `not_lemma9_unweighted_const_two` for `α = 500` showing that the pointwise kernel
  normalization factor cannot be omitted from the `2 * C(α) * N_2(Z)` term.

## Source correspondence

From `Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
- Lemma 9 (`L1464`–`L1474`): `cylinderInterpolatingConst_insert_le`,
  `cylinderInterpolatingConst_insert_le_of_finite`,
  `cylinderInterpolatingConst_insert_le_of_upperBeurlingDensity_lt`,
  `not_lemma9_unweighted_const_two`.

## Formalization notes

See `README.md#formalization-notes` and `not_lemma9_unweighted_const_two` below.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace Complex
open scoped Real ENNReal NNReal ComplexConjugate Pointwise lp

namespace Papers.arxiv_2412_21094

/-- Strict positivity `0 < cylinderInterpDist α ν Z z₀` automatically entails `z₀ ∉ Z`. -/
theorem notMem_of_cylinderInterpDist_pos {α ν : ℝ} [Fact (0 < α)] {Z : Set ℂ} {z₀ : ℂ}
    (hϱ : 0 < cylinderInterpDist α ν Z z₀) : z₀ ∉ Z := by
  intro hz₀
  obtain ⟨F, hFZ, _, hF_val⟩ := exists_attain_cylinderInterpDist α ν Z z₀
  rw [hFZ z₀ hz₀, norm_zero, zero_mul] at hF_val
  linarith

/-- **Lemma 9 (`L1464`–`L1474`)**: if `Z` is an interpolating set for `CylinderFockSpace α ν`,
`z₀ ∈ cylinderStrip`, and `0 < cylinderInterpDist α ν Z z₀` (which entails `z₀ ∉ Z`), then
`insert z₀ Z` is interpolating with
`N_2(insert z₀ Z) ≤ (1 + 2 * cylinderFockPointwiseConst α * N_2(Z)) / ϱ_2(z₀, Z)`. -/
theorem cylinderInterpolatingConst_insert_le {α ν : ℝ} [Fact (0 < α)]
    {Z : Set ℂ} (hi : IsCylinderFockInterpolatingSet α ν Z) {z₀ : ℂ}
    (hz₀_strip : z₀ ∈ cylinderStrip) (hϱ : 0 < cylinderInterpDist α ν Z z₀) :
    IsCylinderFockInterpolatingSet α ν (insert z₀ Z) ∧
      cylinderInterpolatingConst α ν (insert z₀ Z) ≤
        (1 + 2 * cylinderFockPointwiseConst α * cylinderInterpolatingConst α ν Z) /
          cylinderInterpDist α ν Z z₀ := by
  classical
  obtain ⟨hZ_sub, C₀, hC₀⟩ := (isCylinderFockInterpolatingSet_iff_exists_with α ν Z).mp hi
  set ϱ : ℝ := cylinderInterpDist α ν Z z₀
  set C₂ : ℝ := cylinderFockPointwiseConst α
  have hC₂_pos : 0 < C₂ := cylinderFockPointwiseConst_pos α
  obtain ⟨F₀, hF₀_Z, hF₀_norm, hF₀_val⟩ := exists_attain_cylinderInterpDist α ν Z z₀
  have hF₀_z₀_ne : F₀ z₀ ≠ 0 := fun h0 ↦ by simp [h0] at hF₀_val; linarith
  have hstep : ∀ {C : ℝ}, IsCylinderInterpolatingWith α ν Z C →
      IsCylinderInterpolatingWith α ν (insert z₀ Z) ((1 + 2 * C₂ * C) / ϱ) := by
    intro C hC
    have hC' := isCylinderInterpolatingWith_def α ν Z C ▸ hC
    have hC_pos : 0 < C := hC'.1
    have hC'_pos : 0 < (1 + 2 * C₂ * C) / ϱ := by positivity
    rw [isCylinderInterpolatingWith_def]
    refine ⟨hC'_pos, fun a ha ↦ ?_⟩
    let S : ℝ := ∑' u : ↥(insert z₀ Z), ‖a u‖ ^ 2 * Real.exp (-α * ‖(u : ℂ)‖ ^ 2)
    have hS_nn : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
    let a_Z : Z → ℂ := fun ζ ↦ a ⟨ζ.1, mem_insert_of_mem z₀ ζ.2⟩
    have hinj : Function.Injective (fun ζ : Z ↦ (⟨ζ.1, mem_insert_of_mem z₀ ζ.2⟩ :
        ↥(insert z₀ Z))) :=
      fun x y h ↦ Subtype.ext (congrArg (Subtype.val : ↥(insert z₀ Z) → ℂ) h)
    have ha_Z : Summable (fun ζ : Z ↦ ‖a_Z ζ‖ ^ 2 * Real.exp (-α * ‖(ζ : ℂ)‖ ^ 2)) :=
      ha.comp_injective hinj
    have hSZ_le : (∑' ζ : Z, ‖a_Z ζ‖ ^ 2 * Real.exp (-α * ‖(ζ : ℂ)‖ ^ 2)) ≤ S :=
      _root_.tsum_comp_le_tsum_of_inj ha (fun _ ↦ by positivity) hinj
    let u₀ : ↥(insert z₀ Z) := ⟨z₀, Set.mem_insert z₀ Z⟩
    have ha₀_le : ‖a u₀‖ * Real.exp (-(α / 2) * ‖z₀‖ ^ 2) ≤ Real.sqrt S := by
      refine Real.le_sqrt_of_sq_le ?_
      have hsq : (‖a u₀‖ * Real.exp (-(α / 2) * ‖z₀‖ ^ 2)) ^ 2 =
          ‖a u₀‖ ^ 2 * Real.exp (-α * ‖(u₀ : ℂ)‖ ^ 2) := by
        rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]; congr 2; ring
      rw [hsq]
      exact ha.le_tsum u₀ (fun _ _ ↦ by positivity)
    obtain ⟨F₁, hF₁_eq, hF₁_sq⟩ := hC'.2 a_Z ha_Z
    have hF₁_norm : ‖F₁‖ ≤ C * Real.sqrt S := by
      refine (sq_le_sq₀ (norm_nonneg F₁) (by positivity)).mp ?_
      calc ‖F₁‖ ^ 2 ≤ C ^ 2 * ∑' ζ : Z, ‖a_Z ζ‖ ^ 2 * Real.exp (-α * ‖(ζ : ℂ)‖ ^ 2) := hF₁_sq
        _ ≤ C ^ 2 * S := mul_le_mul_of_nonneg_left hSZ_le (sq_nonneg C)
        _ = (C * Real.sqrt S) ^ 2 := by rw [mul_pow, Real.sq_sqrt hS_nn]
    let c : ℂ := (a u₀ - F₁ z₀) / F₀ z₀
    let F : CylinderFockSpace α ν := F₁ + c • F₀
    have hc_norm : ‖c‖ ≤ ((1 + C₂ * C) / ϱ) * Real.sqrt S := by
      have ht2 : ‖F₁ z₀‖ * Real.exp (-(α / 2) * ‖z₀‖ ^ 2) ≤ C₂ * C * Real.sqrt S := by
        calc ‖F₁ z₀‖ * Real.exp (-(α / 2) * ‖z₀‖ ^ 2)
            ≤ (C₂ * Real.exp (α / 2 * ‖z₀‖ ^ 2) * ‖F₁‖) *
                Real.exp (-(α / 2) * ‖z₀‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (F₁.norm_apply_le z₀) (Real.exp_pos _).le
          _ = C₂ * ‖F₁‖ := by
              rw [mul_right_comm _ ‖F₁‖, mul_assoc C₂, ← Real.exp_add,
                show α / 2 * ‖z₀‖ ^ 2 + -(α / 2) * ‖z₀‖ ^ 2 = 0 by ring, Real.exp_zero, mul_one]
          _ ≤ C₂ * (C * Real.sqrt S) := mul_le_mul_of_nonneg_left hF₁_norm hC₂_pos.le
          _ = C₂ * C * Real.sqrt S := by ring
      have hnum : ‖a u₀ - F₁ z₀‖ * Real.exp (-(α / 2) * ‖z₀‖ ^ 2) ≤
          (1 + C₂ * C) * Real.sqrt S := by
        calc ‖a u₀ - F₁ z₀‖ * Real.exp (-(α / 2) * ‖z₀‖ ^ 2)
            ≤ (‖a u₀‖ + ‖F₁ z₀‖) * Real.exp (-(α / 2) * ‖z₀‖ ^ 2) :=
              mul_le_mul_of_nonneg_right (norm_sub_le _ _) (Real.exp_pos _).le
          _ = ‖a u₀‖ * Real.exp (-(α / 2) * ‖z₀‖ ^ 2) +
                ‖F₁ z₀‖ * Real.exp (-(α / 2) * ‖z₀‖ ^ 2) := add_mul _ _ _
          _ ≤ (1 + C₂ * C) * Real.sqrt S := by linarith
      dsimp only [c]
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hF₀_z₀_ne),
        ← mul_le_mul_iff_of_pos_right (Real.exp_pos (-(α / 2) * ‖z₀‖ ^ 2)),
        mul_assoc _ ‖F₀ z₀‖, hF₀_val]
      exact hnum.trans_eq (by rw [mul_right_comm _ (Real.sqrt S) ϱ, div_mul_cancel₀ _ hϱ.ne'])
    have hF_norm : ‖F‖ ≤ ((1 + 2 * C₂ * C) / ϱ) * Real.sqrt S := by
      have hvarrho_le : ϱ ≤ C₂ := cylinderInterpDist_le_cylinderFockPointwiseConst α ν Z z₀
      have hC_le : C ≤ C₂ * C / ϱ := by rw [le_div_iff₀ hϱ]; nlinarith
      calc ‖F‖ ≤ ‖F₁‖ + ‖c • F₀‖ := norm_add_le _ _
        _ ≤ C * Real.sqrt S + ‖c‖ * 1 := by
            rw [norm_smul]
            exact add_le_add hF₁_norm (mul_le_mul_of_nonneg_left hF₀_norm (norm_nonneg c))
        _ ≤ (C₂ * C / ϱ) * Real.sqrt S + ((1 + C₂ * C) / ϱ) * Real.sqrt S := by
            nlinarith [Real.sqrt_nonneg S]
        _ = ((1 + 2 * C₂ * C) / ϱ) * Real.sqrt S := by ring
    refine ⟨F, fun u ↦ ?_, ?_⟩
    · rcases mem_insert_iff.mp u.2 with hu0 | huZ
      · rw [show u = u₀ from Subtype.ext hu0, RKHS.coe_add, Pi.add_apply, RKHS.coe_smul,
          Pi.smul_apply, smul_eq_mul]
        change F₁ z₀ + c * F₀ z₀ = a u₀
        dsimp only [c]; rw [div_mul_cancel₀ _ hF₀_z₀_ne, add_sub_cancel]
      · rw [RKHS.coe_add, Pi.add_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul]
        have h1 : F₁ u.1 = a_Z ⟨u.1, huZ⟩ := hF₁_eq ⟨u.1, huZ⟩
        rw [hF₀_Z u.1 huZ, mul_zero, add_zero, h1]
    · calc ‖F‖ ^ 2 ≤ (((1 + 2 * C₂ * C) / ϱ) * Real.sqrt S) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg F) hF_norm 2
        _ = ((1 + 2 * C₂ * C) / ϱ) ^ 2 * S := by rw [mul_pow, Real.sq_sqrt hS_nn]
  refine ⟨(isCylinderFockInterpolatingSet_iff_exists_with α ν (insert z₀ Z)).mpr
      ⟨insert_subset hz₀_strip hZ_sub, _, hstep hC₀⟩,
    le_of_forall_gt_imp_ge_of_dense fun B hB ↦ ?_⟩
  rw [cylinderInterpolatingConst_def] at hB
  have hB' : sInf {C | IsCylinderInterpolatingWith α ν Z C} < (B * ϱ - 1) / (2 * C₂) := by
    have h1 : 1 + 2 * C₂ * sInf {C | IsCylinderInterpolatingWith α ν Z C} < B * ϱ :=
      (div_lt_iff₀ hϱ).mp hB
    rw [lt_div_iff₀ (by positivity)]; linarith
  obtain ⟨C, hC, hC_lt⟩ := (csInf_lt_iff
    ⟨0, fun C' h ↦ by rw [Set.mem_ofPred_eq, isCylinderInterpolatingWith_def] at h; exact h.1.le⟩
    ⟨C₀, hC₀⟩).mp hB'
  have hbound : (1 + 2 * C₂ * C) / ϱ ≤ B := by
    rw [div_le_iff₀ hϱ]
    have hmul := mul_lt_mul_of_pos_left hC_lt (by positivity : 0 < 2 * C₂)
    rw [mul_div_cancel₀ _ (by positivity : (2 * C₂ : ℝ) ≠ 0)] at hmul
    linarith
  exact (cylinderInterpolatingConst_le_of_with (hstep hC)).trans hbound

/-- Finite-set version of Lemma 9 (`L1464`–`L1474`): for any finite interpolating set `Z` and
`z₀ ∈ cylinderStrip \ Z`, positivity of `cylinderInterpDist α ν Z z₀` holds automatically. -/
theorem cylinderInterpolatingConst_insert_le_of_finite {α ν : ℝ} [Fact (0 < α)]
    {Z : Set ℂ} (hZ_fin : Z.Finite) (hi : IsCylinderFockInterpolatingSet α ν Z) {z₀ : ℂ}
    (hz₀_strip : z₀ ∈ cylinderStrip) (hz₀_not : z₀ ∉ Z) :
    IsCylinderFockInterpolatingSet α ν (insert z₀ Z) ∧
      cylinderInterpolatingConst α ν (insert z₀ Z) ≤
        (1 + 2 * cylinderFockPointwiseConst α * cylinderInterpolatingConst α ν Z) /
          cylinderInterpDist α ν Z z₀ :=
  have hZ_sub : Z ⊆ cylinderStrip := ((isCylinderFockInterpolatingSet_def α ν Z).mp hi).1
  cylinderInterpolatingConst_insert_le hi hz₀_strip
    (cylinderInterpDist_pos_of_finite hZ_fin
      (notMem_cylinderLift_of_notMem hZ_sub hz₀_strip hz₀_not))

/-- Subcritical-density version of Lemma 9 (`L1464`–`L1474`): for any separated set `Z` with
`D⁺(Z) < α / π` and `z₀ ∈ cylinderStrip \ Z`, positivity of `cylinderInterpDist α ν Z z₀` holds
automatically. -/
theorem cylinderInterpolatingConst_insert_le_of_upperBeurlingDensity_lt {α ν : ℝ}
    [Fact (0 < α)] {Z : Set ℂ} (hZ_sep : IsCylinderSeparated Z)
    (hdens : cylinderUpperBeurlingDensity Z < α / Real.pi) {z₀ : ℂ}
    (hz₀_strip : z₀ ∈ cylinderStrip) (hz₀_not : z₀ ∉ Z) :
    IsCylinderFockInterpolatingSet α ν (insert z₀ Z) ∧
      cylinderInterpolatingConst α ν (insert z₀ Z) ≤
        (1 + 2 * cylinderFockPointwiseConst α * cylinderInterpolatingConst α ν Z) /
          cylinderInterpDist α ν Z z₀ :=
  have hi : IsCylinderFockInterpolatingSet α ν Z :=
    IsCylinderFockInterpolatingSet.of_upperBeurlingDensity_lt hZ_sep hdens
  cylinderInterpolatingConst_insert_le hi hz₀_strip
    (cylinderInterpDist_pos_of_upperBeurlingDensity_lt hZ_sep hdens
      (notMem_cylinderLift_of_notMem ((isCylinderSeparated_def Z).mp hZ_sep).1 hz₀_strip hz₀_not))

/-- **Source erratum counterexample (`L1464`–`L1470`)**: without the reproducing-kernel scale factor
`cylinderFockPointwiseConst α` (which grows like `(2 α / π)^{1/4}` as `α → ∞`), the literal bound
`N_2(Z ∪ {z₀}) ≤ (1 + 2 N_2(Z)) / ϱ_2(z₀, Z)` fails, e.g. for `α = 500`, `ν = 0`,
`Z = {(1 / 500 : ℂ)}`, and `z₀ = 0`. -/
theorem not_lemma9_unweighted_const_two :
    ¬ (@cylinderInterpolatingConst 500 0 ⟨by norm_num⟩ (insert (0 : ℂ) {(1 / 500 : ℂ)}) ≤
        (1 + 2 * @cylinderInterpolatingConst 500 0 ⟨by norm_num⟩ {(1 / 500 : ℂ)}) /
          @cylinderInterpDist 500 0 ⟨by norm_num⟩ {(1 / 500 : ℂ)} 0) := by
  classical
  have : Fact ((0 : ℝ) < 500) := ⟨by norm_num⟩
  let z₁ : ℂ := (1 / 500 : ℂ)
  let Z : Set ℂ := {z₁}
  have hz₀_strip : (0 : ℂ) ∈ cylinderStrip := mem_cylinderStrip_iff.mpr ⟨le_rfl, zero_lt_one⟩
  have hz₁_strip : z₁ ∈ cylinderStrip := mem_cylinderStrip_iff.mpr (by simp [z₁]; norm_num)
  have hz₀_not : (0 : ℂ) ∉ Z := by simp [Z, z₁]
  have hZ_sub : Z ⊆ cylinderStrip := singleton_subset_iff.mpr hz₁_strip
  let K₀ := cylinderFockKernel 500 0 0
  let K₁ := cylinderFockKernel 500 0 z₁
  let k₀ := cylinderFockNormKernel 500 0 0
  let k₁ := cylinderFockNormKernel 500 0 z₁
  let r : ℝ := Real.exp (-249)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ 1 / 250 := by
    have hex : (250 : ℝ) ≤ Real.exp 249 := by linarith [Real.add_one_le_exp (249 : ℝ)]
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 250) hex
    rwa [← Real.exp_neg, ← one_div] at hinv
  have hr_lt1 : r < 1 := hr_le.trans_lt (by norm_num)
  have hfin_geom : ∀ N : ℕ, ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), r ^ k.natAbs ≤
      1 + 2 * ∑ n ∈ Finset.range N, r ^ (n + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      let S := Finset.Icc (-(N : ℤ)) (N : ℤ)
      have hIcc : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
          insert (-((N + 1 : ℕ) : ℤ)) (insert ((N + 1 : ℕ) : ℤ) S) := by
        ext k; simp only [S, Finset.mem_Icc, Finset.mem_insert]; omega
      have hn_mem : ((N + 1 : ℕ) : ℤ) ∉ S := by
        simp only [S, Finset.mem_Icc]; omega
      have hne_mem : (-((N + 1 : ℕ) : ℤ)) ∉ insert ((N + 1 : ℕ) : ℤ) S := by
        simp only [S, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert hne_mem, Finset.sum_insert hn_mem,
        Int.natAbs_neg, Int.natAbs_natCast, Finset.sum_range_succ]
      linarith
  have hsum_geom : Summable (fun k : ℤ ↦ r ^ k.natAbs) ∧
      ∑' k : ℤ, r ^ k.natAbs ≤ 1 + 1 / 100 := by
    have hfin_ub : ∀ s : Finset ℤ, ∑ k ∈ s, r ^ k.natAbs ≤ 1 + 1 / 100 := fun s ↦ by
      let N : ℕ := s.sup Int.natAbs
      have hs_sub : s ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := fun k hk ↦ by
        rw [Finset.mem_Icc]
        have hle : k.natAbs ≤ N := Finset.le_sup hk
        omega
      have hs1 : ∑ k ∈ s, r ^ k.natAbs ≤ ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), r ^ k.natAbs :=
        Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun _ _ _ ↦ pow_nonneg hr_pos.le _
      have hs2 : ∑ n ∈ Finset.range N, r ^ (n + 1) ≤ r / (1 - r) := by
        have hmul : ∑ n ∈ Finset.range N, r ^ (n + 1) = r * ∑ n ∈ Finset.range N, r ^ n := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [pow_succ']
        have hfrac : (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) := by
          rw [← neg_div_neg_eq, neg_sub, neg_sub]
        rw [hmul, geom_sum_eq hr_lt1.ne, hfrac, ← mul_one_div r (1 - r)]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_pos.le N))
            (sub_nonneg.mpr hr_lt1.le))
          hr_pos.le
      have hgeom : r / (1 - r) ≤ (1 / 250) / (1 - 1 / 250) := by
        calc r / (1 - r) ≤ (1 / 250) / (1 - r) :=
              div_le_div_of_nonneg_right hr_le (by linarith)
          _ ≤ (1 / 250) / (1 - 1 / 250) :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      linarith [hfin_geom N]
    have hsum : Summable (fun k : ℤ ↦ r ^ k.natAbs) :=
      summable_of_sum_le (fun _ ↦ pow_nonneg hr_pos.le _) hfin_ub
    exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_ub⟩
  have hterm_eq : ∀ k : ℤ, Real.exp (-249 * |(k : ℝ)|) = r ^ k.natAbs := fun k ↦ by
    dsimp only [r]
    rw [← Real.exp_nat_mul, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    congr 1; ring
  have hsum_0 : Summable (fun k : ℤ ↦ Real.exp (-250 * (k : ℝ) ^ 2)) := by
    refine hsum_geom.1.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun k ↦ ?_
    rw [← hterm_eq k]; refine Real.exp_le_exp.mpr ?_
    have hka : |(k : ℝ)| ≤ (k : ℝ) ^ 2 := by
      by_cases hk : k = 0
      · simp [hk]
      · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
        rw [← sq_abs (k : ℝ)]; nlinarith
    nlinarith
  have htsum_0_ub : ∑' k : ℤ, Real.exp (-250 * (k : ℝ) ^ 2) ≤ 1 + 1 / 100 := by
    refine (Summable.tsum_le_tsum (fun k ↦ ?_) hsum_0 hsum_geom.1).trans hsum_geom.2
    rw [← hterm_eq k]; refine Real.exp_le_exp.mpr ?_
    have hka : |(k : ℝ)| ≤ (k : ℝ) ^ 2 := by
      by_cases hk : k = 0
      · simp [hk]
      · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
        rw [← sq_abs (k : ℝ)]; nlinarith
    nlinarith
  have htsum_0_lb : 1 ≤ ∑' k : ℤ, Real.exp (-250 * (k : ℝ) ^ 2) := by
    have h0 := hsum_0.le_tsum (0 : ℤ) fun _ _ ↦ (Real.exp_pos _).le
    simpa using h0
  have hK₀_eq_tsum : ‖K₀‖ ^ 2 = (500 / Real.pi) * ∑' k : ℤ, Real.exp (-250 * (k : ℝ) ^ 2) := by
    have hper := cylinderFockKernel_eq_periodization (α := 500) (ν := 0) 0 0
    have hK₀_self : ((‖K₀‖ ^ 2 : ℝ) : ℂ) = K₀ 0 := by
      dsimp only [K₀]; rw [← inner_cylinderFockKernel_left, inner_self_eq_norm_sq_to_K]
      simp [Complex.ofReal_pow]
    have hsum_eq : (∑' k : ℤ, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ) -
          ((500 : ℝ) : ℂ) * 0 * k + ((500 : ℝ) : ℂ) * k * starRingEnd ℂ 0 -
          ((500 : ℝ) : ℂ) / 2 * (k : ℂ) ^ 2)) =
        ((∑' k : ℤ, Real.exp (-250 * (k : ℝ) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun k ↦ ?_
      rw [Complex.ofReal_exp]; congr 1; rw [map_zero]; push_cast; ring
    change K₀ 0 = _ at hper
    rw [hsum_eq, ← hK₀_self, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      ← Complex.ofReal_mul] at hper
    exact Complex.ofReal_inj.mp hper
  have hK₀_sq_le : ‖K₀‖ ^ 2 ≤ (500 / Real.pi) * (1 + 1 / 100) := by
    rw [hK₀_eq_tsum]; exact mul_le_mul_of_nonneg_left htsum_0_ub (by positivity [Real.pi_pos])
  have hK₀_lb : (11 : ℝ) ≤ ‖K₀‖ := by
    have hsq : (11 : ℝ) ^ 2 ≤ ‖K₀‖ ^ 2 := by
      have h1 : (11 : ℝ) ^ 2 ≤ 500 / Real.pi := by
        rw [le_div_iff₀ Real.pi_pos]; linarith [Real.pi_le_four]
      have h2 : 500 / Real.pi ≤ ‖K₀‖ ^ 2 :=
        calc 500 / Real.pi = (500 / Real.pi) * 1 := (mul_one _).symm
          _ ≤ (500 / Real.pi) * ∑' k : ℤ, Real.exp (-250 * (k : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left htsum_0_lb (by positivity [Real.pi_pos])
          _ = ‖K₀‖ ^ 2 := hK₀_eq_tsum.symm
      exact h1.trans h2
    exact (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp hsq
  have hnorm_z₁ : ‖z₁‖ = 1 / 500 := by simp [z₁]
  have hK₁_rel : ‖K₁‖ = ‖K₀‖ * Real.exp (1 / 1000) := by
    have hnorm_eq := norm_cylinderFockKernel_mul_exp_eq (α := 500) (ν := 0) z₁
    have hzim : (z₁ : ℂ).im = 0 := by simp [z₁]
    rw [hzim, mul_zero, add_zero, hnorm_z₁,
      show -(500 / 2 : ℝ) * (1 / 500) ^ 2 = -(1 / 1000 : ℝ) by norm_num] at hnorm_eq
    have hmul := congrArg (· * Real.exp (1 / 1000)) hnorm_eq
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
  have hN_Z : cylinderInterpolatingConst 500 0 Z ≤ 1 / 11 := by
    let cK : ℝ := (‖K₁‖ * Real.exp (-(500 / 2) * ‖z₁‖ ^ 2))⁻¹
    have hcK_eq : cK = ‖K₀‖⁻¹ := by
      dsimp only [cK]
      have hnorm_eq := norm_cylinderFockKernel_mul_exp_eq (α := 500) (ν := 0) z₁
      have hzim : (z₁ : ℂ).im = 0 := by simp [z₁]
      rw [hzim, mul_zero, add_zero] at hnorm_eq
      change (‖K₁‖ * Real.exp (-(500 / 2) * ‖z₁‖ ^ 2))⁻¹ = ‖K₀‖⁻¹
      rw [hnorm_eq]
    have hcK_le : cK ≤ 1 / 11 := by
      rw [hcK_eq]; exact (inv_anti₀ (by norm_num) hK₀_lb).trans (by norm_num)
    have hZ_with : IsCylinderInterpolatingWith 500 0 Z cK := by
      have hcK_pos : 0 < cK := inv_pos.mpr (mul_pos (norm_cylinderFockKernel_pos z₁)
        (Real.exp_pos _))
      rw [isCylinderInterpolatingWith_def]
      refine ⟨hcK_pos, fun a _ ↦ ?_⟩
      let i₁ : Z := ⟨z₁, mem_singleton z₁⟩
      have hK₁_pos : 0 < ‖K₁‖ := norm_cylinderFockKernel_pos z₁
      let F : CylinderFockSpace 500 0 := (a i₁ / ((‖K₁‖ ^ 2 : ℝ) : ℂ)) • K₁
      have hK₁_self : K₁ z₁ = ((‖K₁‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [K₁]
        rw [← inner_cylinderFockKernel_left, inner_self_eq_norm_sq_to_K]
        simp [Complex.ofReal_pow]
      refine ⟨F, fun z ↦ ?_, ?_⟩
      · have hz_eq : z = i₁ := Subtype.ext (mem_singleton_iff.mp z.2)
        rw [hz_eq, show (i₁ : ℂ) = z₁ from rfl]
        dsimp only [F]
        rw [RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, hK₁_self,
          div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hK₁_pos).ne')]
      · have hF_sq : ‖F‖ ^ 2 = ‖a i₁‖ ^ 2 / ‖K₁‖ ^ 2 := by
          dsimp only [F]
          rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
            mul_pow, div_pow]
          field_simp [(sq_pos_of_pos hK₁_pos).ne']
        have htsum : ∑' z : Z, ‖a z‖ ^ 2 * Real.exp (-500 * ‖(z : ℂ)‖ ^ 2) =
            ‖a i₁‖ ^ 2 * Real.exp (-500 * ‖z₁‖ ^ 2) := by
          have h1 : ∀ z : Z, z ≠ i₁ → ‖a z‖ ^ 2 * Real.exp (-500 * ‖(z : ℂ)‖ ^ 2) = 0 :=
            fun z hz ↦ absurd (Subtype.ext (mem_singleton_iff.mp z.2)) hz
          exact (hasSum_single i₁ h1).tsum_eq
        have hexp : Real.exp (-500 * ‖z₁‖ ^ 2) = (Real.exp (-(500 / 2) * ‖z₁‖ ^ 2)) ^ 2 := by
          rw [← Real.exp_nat_mul, Nat.cast_ofNat]; congr 1; ring
        rw [hF_sq, htsum, hexp]; dsimp only [cK]
        refine le_of_eq ?_
        field_simp [hK₁_pos.ne', (Real.exp_pos (-(500 / 2) * ‖z₁‖ ^ 2)).ne']
    exact (cylinderInterpolatingConst_le_of_with hZ_with).trans hcK_le
  have hZ_interp : IsCylinderFockInterpolatingSet 500 0 Z :=
    (isCylinderFockInterpolatingSet_def 500 0 Z).mpr ⟨hZ_sub, 1, by
      refine RKHS.isInterpolatingSet_iff.mpr ⟨zero_lt_one, fun z _ ↦ by
        rw [← cylinderFockKernel_def]; exact cylinderFockKernel_ne_zero z, fun c ↦ ?_⟩
      let i₁ : Z := ⟨z₁, mem_singleton z₁⟩
      refine ⟨(c i₁) • cylinderFockNormKernel 500 0 z₁, fun z ↦ ?_, ?_⟩
      · have hz_eq : z = i₁ := Subtype.ext (mem_singleton_iff.mp z.2)
        rw [hz_eq, ← cylinderFockKernel_def, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
          cylinderFockNormKernel_def, RKHS.normKerFun_eq_smul, ← cylinderFockKernel_def,
          RKHS.coe_smul, Pi.smul_apply, smul_eq_mul, ← inner_cylinderFockKernel_left,
          inner_self_eq_norm_sq_to_K]
        have hpos : (‖cylinderFockKernel 500 0 z₁‖ : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (norm_cylinderFockKernel_pos (α := 500) (ν := 0) z₁).ne'
        calc (c i₁ * ((‖cylinderFockKernel 500 0 z₁‖ : ℂ)⁻¹ *
              (‖cylinderFockKernel 500 0 z₁‖ : ℂ) ^ 2)) / (‖cylinderFockKernel 500 0 z₁‖ : ℂ)
            = (c i₁ * (‖cylinderFockKernel 500 0 z₁‖ : ℂ)) /
                (‖cylinderFockKernel 500 0 z₁‖ : ℂ) := by
                rw [sq, inv_mul_cancel_left₀ hpos]
          _ = c i₁ := mul_div_cancel_right₀ _ hpos
      · rw [one_mul, norm_smul, norm_cylinderFockNormKernel z₁, mul_one]
        exact (lp.norm_apply_le_norm two_ne_zero c i₁).trans_eq (by simp)⟩
  obtain ⟨hins_interp, _⟩ := cylinderInterpolatingConst_insert_le_of_finite
    (Set.finite_singleton z₁) hZ_interp hz₀_strip hz₀_not
  let s : ℝ := Real.sqrt (1 - ‖⟪k₁, k₀⟫_ℂ‖ ^ 2)
  let p : CylinderFockSpace 500 0 := K₀ - ⟪k₁, K₀⟫_ℂ • k₁
  have hk₁_def : k₁ = ((‖K₁‖ : ℝ) : ℂ)⁻¹ • K₁ := by
    dsimp only [k₁, K₁]; rw [cylinderFockNormKernel_def, RKHS.normKerFun_eq_smul,
      ← cylinderFockKernel_def]; rfl
  have hk₀_def : k₀ = ((‖K₀‖ : ℝ) : ℂ)⁻¹ • K₀ := by
    dsimp only [k₀, K₀]; rw [cylinderFockNormKernel_def, RKHS.normKerFun_eq_smul,
      ← cylinderFockKernel_def]; rfl
  have hk₀_eq : K₀ = (‖K₀‖ : ℂ) • k₀ := by
    rw [hk₀_def, smul_smul]
    have hpos : (‖K₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_cylinderFockKernel_pos 0).ne'
    simp [hpos]
  have hk₁_inner_self : ⟪k₁, k₁⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_cylinderFockNormKernel z₁]; simp
  have hp_z₁ : p z₁ = 0 := by
    have hpos : (‖K₁‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_cylinderFockKernel_pos z₁).ne'
    dsimp only [p]
    rw [RKHS.coe_sub, Pi.sub_apply, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
      ← inner_cylinderFockKernel_left, hk₁_def, RKHS.coe_smul, Pi.smul_apply, smul_eq_mul,
      inner_smul_left, map_inv₀, Complex.conj_ofReal, ← inner_cylinderFockKernel_left,
      inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    field_simp [hpos]; ring
  have hp_inner_van : ∀ F : CylinderFockSpace 500 0, F z₁ = 0 → F 0 = ⟪p, F⟫_ℂ := fun F hFz₁ ↦ by
    have hk₁_F : ⟪k₁, F⟫_ℂ = 0 := by
      rw [hk₁_def, inner_smul_left, inner_cylinderFockKernel_left, hFz₁, mul_zero]
    dsimp only [p]
    rw [inner_sub_left, inner_cylinderFockKernel_left, inner_smul_left, hk₁_F, mul_zero, sub_zero]
  have hp_inner_all : ∀ F : CylinderFockSpace 500 0,
      ⟪p, F⟫_ℂ = F 0 - ((‖K₀‖ / ‖K₁‖ : ℝ) : ℂ) * ⟪k₀, k₁⟫_ℂ * F z₁ := fun F ↦ by
    dsimp only [p]
    rw [inner_sub_left, inner_cylinderFockKernel_left, inner_smul_left]
    have h1 : starRingEnd ℂ ⟪k₁, K₀⟫_ℂ = (‖K₀‖ : ℂ) * ⟪k₀, k₁⟫_ℂ := by
      rw [inner_conj_symm]; conv_lhs => rw [hk₀_eq, inner_smul_left, Complex.conj_ofReal]
    have h2 : ⟪k₁, F⟫_ℂ = F z₁ / (‖K₁‖ : ℂ) := inner_cylinderFockNormKernel_left z₁ F
    rw [h1, h2, Complex.ofReal_div]; ring
  have hp_sq : ‖p‖ ^ 2 = ‖K₀‖ ^ 2 * (1 - ‖⟪k₁, k₀⟫_ℂ‖ ^ 2) := by
    have hk_rel : ⟪k₁, K₀⟫_ℂ = (‖K₀‖ : ℂ) * ⟪k₁, k₀⟫_ℂ := by
      conv_lhs => rw [hk₀_eq, inner_smul_right]
    have hp_orth : ⟪p, ⟪k₁, K₀⟫_ℂ • k₁⟫_ℂ = 0 := by
      dsimp only [p]
      rw [inner_sub_left, inner_smul_left, inner_smul_right, inner_smul_right, hk₁_inner_self,
        mul_one, inner_conj_symm]; ring
    have hpyth : ‖p‖ ^ 2 + ‖⟪k₁, K₀⟫_ℂ • k₁‖ ^ 2 = ‖K₀‖ ^ 2 := by
      have hsum : p + ⟪k₁, K₀⟫_ℂ • k₁ = K₀ := sub_add_cancel _ _
      have hsq := norm_add_sq (𝕜 := ℂ) p (⟪k₁, K₀⟫_ℂ • k₁)
      rw [hsum, hp_orth, map_zero, mul_zero, add_zero] at hsq; exact hsq.symm
    rw [norm_smul, norm_cylinderFockNormKernel z₁, mul_one, hk_rel, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), mul_pow] at hpyth
    linarith
  have hp_norm : ‖p‖ = ‖K₀‖ * s := by
    have h1 : 0 ≤ 1 - ‖⟪k₁, k₀⟫_ℂ‖ ^ 2 := by
      have hcs : ‖⟪k₁, k₀⟫_ℂ‖ ≤ ‖k₁‖ * ‖k₀‖ := norm_inner_le_norm k₁ k₀
      rw [norm_cylinderFockNormKernel z₁, norm_cylinderFockNormKernel 0, mul_one] at hcs
      nlinarith [norm_nonneg ⟪k₁, k₀⟫_ℂ]
    rw [← Real.sqrt_sq (norm_nonneg p), hp_sq, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _)]
  have hϱ_eq : cylinderInterpDist 500 0 Z 0 = ‖p‖ := by
    have hub : ∀ r ∈ {r : ℝ | ∃ F : CylinderFockSpace 500 0, (∀ ζ ∈ Z, F ζ = 0) ∧ ‖F‖ ≤ 1 ∧
        r = ‖F 0‖ * Real.exp (-(500 / 2) * ‖(0 : ℂ)‖ ^ 2)}, r ≤ ‖p‖ := by
      rintro _ ⟨F, hFZ, hF1, rfl⟩
      simp only [norm_zero, zero_pow two_ne_zero, mul_zero, Real.exp_zero, mul_one]
      rw [hp_inner_van F (hFZ z₁ (mem_singleton z₁))]
      exact (norm_inner_le_norm p F).trans (mul_le_of_le_one_right (norm_nonneg p) hF1)
    rw [cylinderInterpDist_def]
    refine le_antisymm (csSup_le ⟨0, 0, fun _ _ ↦ by simp, by simp, by simp⟩ hub) ?_
    by_cases hp0 : p = 0
    · rw [hp0, norm_zero]
      exact le_csSup ⟨‖p‖, hub⟩ ⟨0, fun _ _ ↦ by simp, by simp, by simp⟩
    · let F₀ : CylinderFockSpace 500 0 := ((‖p‖ : ℝ)⁻¹ : ℂ) • p
      have hF₀_norm : ‖F₀‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg p),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp0)]
      have hF₀_val : ‖F₀ 0‖ = ‖p‖ := by
        rw [hp_inner_van F₀ (by dsimp only [F₀]; simp [hp_z₁])]; dsimp only [F₀]
        rw [inner_smul_right, inner_self_eq_norm_sq_to_K, norm_mul, norm_inv, norm_pow,
          Complex.norm_real, Real.norm_of_nonneg (norm_nonneg p), RCLike.norm_ofReal,
          abs_of_nonneg (norm_nonneg p), sq, ← mul_assoc,
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp0), one_mul]
      exact le_csSup ⟨‖p‖, hub⟩
        ⟨F₀, fun ζ hζ ↦ by rw [mem_singleton_iff.mp hζ]; dsimp only [F₀]; simp [hp_z₁],
          hF₀_norm, by simp [hF₀_val]⟩
  have hϱ_pos : 0 < cylinderInterpDist 500 0 Z 0 :=
    cylinderInterpDist_pos_of_finite (Set.finite_singleton z₁)
      (notMem_cylinderLift_of_notMem hZ_sub hz₀_strip hz₀_not)
  have hexp_1000_lo : (999 / 1000 : ℝ) ≤ Real.exp (-(1 / 1000)) := by
    linarith [Real.add_one_le_exp (-(1 / 1000 : ℝ))]
  have hexp_1000_hi : Real.exp (1 / 1000) ≤ 1000 / 999 := by
    rw [show (1 / 1000 : ℝ) = -(-(1 / 1000 : ℝ)) by norm_num, Real.exp_neg]
    exact (inv_anti₀ (by norm_num) hexp_1000_lo).trans_eq (by norm_num)
  have hinner_K_re : 500 / Real.pi ≤ (⟪K₀, K₁⟫_ℂ).re := by
    have hper := cylinderFockKernel_eq_periodization (α := 500) (ν := 0) z₁ 0
    have hin : ⟪K₀, K₁⟫_ℂ = K₁ 0 := inner_cylinderFockKernel_left 0 K₁
    have hz₁c : starRingEnd ℂ z₁ = z₁ := Complex.ext (by simp [z₁]) (by simp [z₁])
    have hsum_1 : Summable (fun k : ℤ ↦ Real.exp ((k : ℝ) - 250 * (k : ℝ) ^ 2)) := by
      refine hsum_geom.1.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun k ↦ ?_
      rw [← hterm_eq k]; refine Real.exp_le_exp.mpr ?_
      have hka : |(k : ℝ)| ≤ (k : ℝ) ^ 2 := by
        by_cases hk : k = 0
        · simp [hk]
        · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
          rw [← sq_abs (k : ℝ)]; nlinarith
      nlinarith [le_abs_self (k : ℝ)]
    have htsum_1 : 1 ≤ ∑' k : ℤ, Real.exp ((k : ℝ) - 250 * (k : ℝ) ^ 2) := by
      have h0 := hsum_1.le_tsum (0 : ℤ) fun _ _ ↦ (Real.exp_pos _).le
      simpa using h0
    have hsum_eq : (∑' k : ℤ, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ) -
          ((500 : ℝ) : ℂ) * 0 * k + ((500 : ℝ) : ℂ) * k * starRingEnd ℂ z₁ -
          ((500 : ℝ) : ℂ) / 2 * (k : ℂ) ^ 2)) =
        ((∑' k : ℤ, Real.exp ((k : ℝ) - 250 * (k : ℝ) ^ 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_tsum]
      refine tsum_congr fun k ↦ ?_
      rw [hz₁c, Complex.ofReal_exp]; congr 1
      have hz₁_eq : z₁ = ((1 / 500 : ℝ) : ℂ) := by dsimp only [z₁]; push_cast; rfl
      rw [hz₁_eq]; push_cast; ring
    change K₁ 0 = _ at hper
    rw [hsum_eq, ← hin, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      ← Complex.ofReal_mul] at hper
    have hre := congrArg Complex.re hper
    rw [Complex.ofReal_re] at hre
    calc 500 / Real.pi = (500 / Real.pi) * 1 := (mul_one _).symm
      _ ≤ (500 / Real.pi) * ∑' k : ℤ, Real.exp ((k : ℝ) - 250 * (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left htsum_1 (by positivity [Real.pi_pos])
      _ = (⟪K₀, K₁⟫_ℂ).re := hre.symm
  have hinner_k_re : (98 / 100 : ℝ) ≤ (⟪k₀, k₁⟫_ℂ).re := by
    have hk_eq : ⟪k₀, k₁⟫_ℂ = ((‖K₀‖ * ‖K₁‖)⁻¹ : ℝ) • ⟪K₀, K₁⟫_ℂ := by
      rw [hk₀_def, hk₁_def, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
        Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul]; ring
    have hre : (⟪k₀, k₁⟫_ℂ).re = (⟪K₀, K₁⟫_ℂ).re / (‖K₀‖ * ‖K₁‖) := by
      rw [hk_eq, Complex.real_smul, Complex.re_ofReal_mul, inv_mul_eq_div]
    have hden_pos : 0 < ‖K₀‖ * ‖K₁‖ := mul_pos (norm_cylinderFockKernel_pos 0)
      (norm_cylinderFockKernel_pos z₁)
    have hpi : 0 < 500 / Real.pi := by positivity [Real.pi_pos]
    have hden_le : ‖K₀‖ * ‖K₁‖ ≤ (500 / Real.pi) * (102 / 100) := by
      rw [hK₁_rel, ← mul_assoc, ← sq]
      calc ‖K₀‖ ^ 2 * Real.exp (1 / 1000)
          ≤ ((500 / Real.pi) * (1 + 1 / 100)) * (1000 / 999) :=
            mul_le_mul hK₀_sq_le hexp_1000_hi (Real.exp_pos _).le (by positivity)
        _ = (500 / Real.pi) * ((1 + 1 / 100) * (1000 / 999)) := by ring
        _ ≤ (500 / Real.pi) * (102 / 100) := mul_le_mul_of_nonneg_left (by norm_num) hpi.le
    rw [hre, le_div_iff₀ hden_pos]
    calc (98 / 100 : ℝ) * (‖K₀‖ * ‖K₁‖)
        ≤ (98 / 100 : ℝ) * ((500 / Real.pi) * (102 / 100)) :=
          mul_le_mul_of_nonneg_left hden_le (by norm_num)
      _ = (9996 / 10000 : ℝ) * (500 / Real.pi) := by ring
      _ ≤ 1 * (500 / Real.pi) := mul_le_mul_of_nonneg_right (by norm_num) hpi.le
      _ = 500 / Real.pi := one_mul _
      _ ≤ (⟪K₀, K₁⟫_ℂ).re := hinner_K_re
  have hratio_ge : (999 / 1000 : ℝ) ≤ ‖K₀‖ / ‖K₁‖ := by
    rw [hK₁_rel, div_mul_eq_div_div, div_self (norm_cylinderFockKernel_pos 0).ne',
      one_div, ← Real.exp_neg]
    exact hexp_1000_lo
  have hN_ins_lb : (197 / 100) / (Real.sqrt 2 * cylinderInterpDist 500 0 Z 0) ≤
      cylinderInterpolatingConst 500 0 (insert (0 : ℂ) Z) := by
    obtain ⟨_, C₀, hC₀⟩ :=
      (isCylinderFockInterpolatingSet_iff_exists_with 500 0 (insert (0 : ℂ) Z)).mp hins_interp
    rw [cylinderInterpolatingConst_def]
    refine le_csInf ⟨C₀, hC₀⟩ fun C hC ↦ ?_
    rw [Set.mem_ofPred_eq, isCylinderInterpolatingWith_def] at hC
    let a : ↥(insert (0 : ℂ) Z) → ℂ := fun u ↦ if (u : ℂ) = 0 then 1 else -1
    have : Fintype ↥(insert (0 : ℂ) Z) := ((Set.finite_singleton z₁).insert 0).fintype
    have ha_sum : Summable (fun u : ↥(insert (0 : ℂ) Z) ↦
        ‖a u‖ ^ 2 * Real.exp (-500 * ‖(u : ℂ)‖ ^ 2)) :=
      summable_of_ne_finset_zero (s := Finset.univ) fun u hu ↦ absurd (Finset.mem_univ u) hu
    obtain ⟨F, hFa, hF_sq⟩ := hC.2 a ha_sum
    have hF0 : F 0 = 1 := by
      have := hFa ⟨0, Set.mem_insert 0 Z⟩; simpa [a] using this
    have hFz₁ : F z₁ = -1 := by
      have := hFa ⟨z₁, mem_insert_of_mem 0 (mem_singleton z₁)⟩
      simpa [a, z₁] using this
    have hS_le : ∑' u : ↥(insert (0 : ℂ) Z), ‖a u‖ ^ 2 * Real.exp (-500 * ‖(u : ℂ)‖ ^ 2) ≤ 2 := by
      let u₀ : ↥(insert (0 : ℂ) Z) := ⟨0, Set.mem_insert 0 Z⟩
      let u₁ : ↥(insert (0 : ℂ) Z) := ⟨z₁, mem_insert_of_mem 0 (mem_singleton z₁)⟩
      have huniv : (Finset.univ : Finset ↥(insert (0 : ℂ) Z)) = {u₀, u₁} := by
        ext u; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        rcases mem_insert_iff.mp u.2 with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext (mem_singleton_iff.mp h))
      have hne : u₀ ≠ u₁ := fun h ↦ by
        have := congrArg (Subtype.val : ↥(insert (0 : ℂ) Z) → ℂ) h
        simp [u₀, u₁, z₁] at this
      rw [tsum_fintype, huniv, Finset.sum_pair hne]
      have h0 : ‖a u₀‖ ^ 2 * Real.exp (-500 * ‖(u₀ : ℂ)‖ ^ 2) = 1 := by simp [u₀, a]
      have h1 : ‖a u₁‖ ^ 2 * Real.exp (-500 * ‖(u₁ : ℂ)‖ ^ 2) ≤ 1 := by
        have ha1 : ‖a u₁‖ = 1 := by simp [u₁, a, z₁]
        rw [ha1, one_pow, one_mul]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖(u₁ : ℂ)‖])
      linarith
    have hF_norm_le : ‖F‖ ≤ C * Real.sqrt 2 := by
      refine (sq_le_sq₀ (norm_nonneg F) (mul_nonneg hC.1.le (Real.sqrt_nonneg 2))).mp ?_
      calc ‖F‖ ^ 2 ≤ C ^ 2 * ∑' u : ↥(insert (0 : ℂ) Z),
              ‖a u‖ ^ 2 * Real.exp (-500 * ‖(u : ℂ)‖ ^ 2) := hF_sq
        _ ≤ C ^ 2 * 2 := mul_le_mul_of_nonneg_left hS_le (sq_nonneg C)
        _ = (C * Real.sqrt 2) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have hinner_lb : (197 / 100 : ℝ) ≤ ‖⟪p, F⟫_ℂ‖ := by
      rw [hp_inner_all F, hF0, hFz₁, mul_neg_one, sub_neg_eq_add]
      refine le_trans ?_ (Complex.re_le_norm _)
      rw [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul]
      have hmul : (999 / 1000 : ℝ) * (98 / 100) ≤ (‖K₀‖ / ‖K₁‖) * (⟪k₀, k₁⟫_ℂ).re :=
        mul_le_mul hratio_ge hinner_k_re (by norm_num) (by positivity)
      linarith
    have hcs : ‖⟪p, F⟫_ℂ‖ ≤ cylinderInterpDist 500 0 Z 0 * ‖F‖ := by
      rw [hϱ_eq]; exact norm_inner_le_norm p F
    have hprod : 197 / 100 ≤ C * (Real.sqrt 2 * cylinderInterpDist 500 0 Z 0) :=
      calc (197 / 100 : ℝ) ≤ ‖⟪p, F⟫_ℂ‖ := hinner_lb
        _ ≤ cylinderInterpDist 500 0 Z 0 * ‖F‖ := hcs
        _ ≤ cylinderInterpDist 500 0 Z 0 * (C * Real.sqrt 2) :=
              mul_le_mul_of_nonneg_left hF_norm_le (cylinderInterpDist_nonneg _ _ _ _)
        _ = C * (Real.sqrt 2 * cylinderInterpDist 500 0 Z 0) := by ring
    exact (div_le_iff₀ (by positivity)).mpr hprod
  intro hle
  have h1 : (1 + 2 * cylinderInterpolatingConst 500 0 Z) / cylinderInterpDist 500 0 Z 0 ≤
      (13 / 11) / cylinderInterpDist 500 0 Z 0 :=
    div_le_div_of_nonneg_right (by linarith) hϱ_pos.le
  have hsq2 : Real.sqrt 2 < 3 / 2 := by
    rw [show (3 / 2 : ℝ) = Real.sqrt ((3 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h2 : (13 / 11 : ℝ) / cylinderInterpDist 500 0 Z 0 <
      (197 / 100) / (Real.sqrt 2 * cylinderInterpDist 500 0 Z 0) := by
    calc (13 / 11 : ℝ) / cylinderInterpDist 500 0 Z 0
        < ((197 / 100) / Real.sqrt 2) / cylinderInterpDist 500 0 Z 0 := by
          refine div_lt_div_of_pos_right ?_ hϱ_pos
          rw [lt_div_iff₀ (by positivity)]
          calc (13 / 11 : ℝ) * Real.sqrt 2 < (13 / 11) * (3 / 2) :=
                mul_lt_mul_of_pos_left hsq2 (by norm_num)
            _ ≤ 197 / 100 := by norm_num
      _ = (197 / 100) / (Real.sqrt 2 * cylinderInterpDist 500 0 Z 0) := div_div _ _ _
  linarith

end Papers.arxiv_2412_21094
