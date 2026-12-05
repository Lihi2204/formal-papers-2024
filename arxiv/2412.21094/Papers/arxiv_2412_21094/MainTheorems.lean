module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Daniel Abreu, Franz Luef, Mohammed
   Ziyat, "Beurling density theorems for sampling and interpolation on the flat cylinder",
   arXiv:2412.21094, https://arxiv.org/abs/2412.21094, DOI:
   https://doi.org/10.1016/j.bulsci.2026.103892. Original paper copyright (c) 2027 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_21094.InterpolationErrata
public import Papers.arxiv_2412_21094.InterpolationSufficiency
public import Papers.arxiv_2412_21094.SamplingNecessity
public import Papers.arxiv_2412_21094.SamplingSufficiency

/-!
# Main Sampling, Interpolation, and Theta-Gabor Density Theorems (`arXiv:2412.21094v2`)

Assembly of the main results from Sections 1–2 of `arXiv:2412.21094`
`Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):

1. **Finite Unions of Separated Sets and the Bessel Upper Inequality (`L501`–`L511`,
   `L1030`–`L1031`)**:
   - `hasBoundedStripCounts_iff_finite_union_isCylinderSeparated`
   - `exists_bessel_bound_of_hasBoundedStripCounts`,
     `hasBoundedStripCounts_of_bessel_upper_bound`,
     `exists_bessel_bound_iff_finite_union_isCylinderSeparated`
2. **Main Sampling and Interpolation Theorems (`\label{MainSampling}`, `\label{MainInterpolation}`,
   `L592`–`L603`, `L628`–`L632`)**:
   - `mainSampling_sufficient`, `mainSampling_necessary`
   - `mainInterpolation_sufficient`, `mainInterpolation_necessary`
   - Critical-density exactness and counterexamples: `not_mainSampling_strict_iff`,
     `not_mainSampling_nonStrict_iff`, `not_sampling_of_omitted_finite_union`,
     `not_mainInterpolation_strict_iff`, `not_mainInterpolation_nonStrict_iff`
3. **Theta-Gabor Corollaries 1 & 2 (`L609`–`L626`, `L336`–`L338`, `L614`)**:
   - `corollary1_thetaGabor_frame_sufficient`, `corollary1_thetaGabor_frame_necessary`
   - `corollary2_thetaGabor_rieszSequence_sufficient`,
     `corollary2_thetaGabor_rieszSequence_necessary`
   - `not_corollary1_strict_iff`, `not_corollary2_strict_iff`,
     `not_overview_rieszSequence_gt_one`, `not_corollary1_unweighted_theta_display`
4. **Intended-Domain Non-Vacuity Witnesses**:
   - Concrete sampling, interpolating, frame, Riesz sequence, and critical Riesz basis witnesses
     for vertical lattices `vertStripLattice 0 β` at `α = π` and arbitrary `α > 0`.

## Formalization notes

See `README.md#formalization-notes` for full documentation and counterexamples regarding
critical-lattice equality (`D⁻ = α/π`, `D⁺ = α/π`), the omitted finite-union condition at
`L628`–`L632`, the overview sign typo `D⁺(Z) > 1` at `L337`, the missing `2^{1/4}` /
characteristic sign in Corollary 1 (`L614`), and Section 4 Lemmas 8–11.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace Complex Gabor
open scoped Real ENNReal NNReal ComplexConjugate Pointwise lp

namespace Papers.arxiv_2412_21094

/-! ### 1. Finite Unions of Separated Sets and the Bessel Upper Inequality (`L501`–`L511`) -/

/-- Exact equivalence between bounded strip counts (`HasBoundedStripCounts Z`) and finite unions
of cylindrically separated sets (`IsCylinderSeparated`). -/
theorem hasBoundedStripCounts_iff_finite_union_isCylinderSeparated {Z : Set ℂ} :
    HasBoundedStripCounts Z ↔
      ∃ (n : ℕ) (S : Fin n → Set ℂ), (∀ i, IsCylinderSeparated (S i)) ∧ Z = ⋃ i, S i := by
  constructor
  · intro hZ
    obtain ⟨hZ_sub, n, S, hS_ud, hSunion⟩ :=
      hasBoundedStripCounts_iff_finite_union_isUniformlyDiscrete.mp hZ
    let T : Fin (n * 2) → Set ℂ := fun k ↦
      let p := finProdFinEquiv.symm k
      if p.2 = 0 then {z ∈ S p.1 | z.re < 1 / 2} else {z ∈ S p.1 | 1 / 2 ≤ z.re}
    have hT_sub_S : ∀ k, T k ⊆ S (finProdFinEquiv.symm k).1 := fun k z hz ↦ by
      dsimp only [T] at hz; split_ifs at hz <;> exact hz.1
    have hS_sub_strip : ∀ i, S i ⊆ cylinderStrip := fun i ↦
      (subset_iUnion S i).trans (hSunion ▸ hZ_sub)
    refine ⟨n * 2, T, fun k ↦ ?_, ?_⟩
    · refine (isCylinderSeparated_def (T k)).mpr
        ⟨(hT_sub_S k).trans (hS_sub_strip _), ?_⟩
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isUniformlyDiscrete_iff.mp (hS_ud (finProdFinEquiv.symm k).1)
      refine Metric.isUniformlyDiscrete_iff.mpr ⟨min δ (1 / 2), by positivity,
        fun u₁ hu₁ u₂ hu₂ hne ↦ ?_⟩
      obtain ⟨z₁, hz₁, k₁, rfl⟩ := mem_cylinderLift_iff.mp hu₁
      obtain ⟨z₂, hz₂, k₂, rfl⟩ := mem_cylinderLift_iff.mp hu₂
      by_cases hk : k₁ = k₂
      · subst hk
        have hz_ne : z₁ ≠ z₂ := fun heq ↦ hne (by rw [heq])
        have hdist := hδ z₁ (hT_sub_S k hz₁) z₂ (hT_sub_S k hz₂) hz_ne
        calc min δ (1 / 2) ≤ δ := min_le_left _ _
          _ ≤ dist z₁ z₂ := hdist
          _ = dist (z₁ + (k₁ : ℂ)) (z₂ + (k₁ : ℂ)) := (dist_add_right z₁ z₂ (k₁ : ℂ)).symm
      · have hk_ge : (1 : ℝ) ≤ |((k₁ - k₂ : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)
        have hre_z₁ : 0 ≤ z₁.re ∧ z₁.re < 1 :=
          mem_cylinderStrip_iff.mp (hS_sub_strip _ (hT_sub_S k hz₁))
        have hre_z₂ : 0 ≤ z₂.re ∧ z₂.re < 1 :=
          mem_cylinderStrip_iff.mp (hS_sub_strip _ (hT_sub_S k hz₂))
        have hre_diff : |z₁.re - z₂.re| ≤ 1 / 2 := by
          dsimp only [T] at hz₁ hz₂
          split_ifs at hz₁ hz₂ <;> rw [abs_le] <;> constructor <;>
            linarith [hz₁.2, hz₂.2, hre_z₁.1, hre_z₁.2, hre_z₂.1, hre_z₂.2]
        have hre_u : |(z₁ + (k₁ : ℂ) - (z₂ + (k₂ : ℂ))).re| ≥ 1 / 2 := by
          have h1 : (z₁ + (k₁ : ℂ) - (z₂ + (k₂ : ℂ))).re =
              ((k₁ - k₂ : ℤ) : ℝ) + (z₁.re - z₂.re) := by simp; ring
          rw [h1]
          have htri := abs_sub_abs_le_abs_sub ((k₁ - k₂ : ℤ) : ℝ) (-(z₁.re - z₂.re))
          rw [sub_neg_eq_add, abs_neg] at htri
          linarith [htri, hk_ge, hre_diff]
        calc min δ (1 / 2) ≤ 1 / 2 := min_le_right _ _
          _ ≤ |(z₁ + (k₁ : ℂ) - (z₂ + (k₂ : ℂ))).re| := hre_u
          _ ≤ ‖z₁ + (k₁ : ℂ) - (z₂ + (k₂ : ℂ))‖ := Complex.abs_re_le_norm _
          _ = dist (z₁ + (k₁ : ℂ)) (z₂ + (k₂ : ℂ)) := (dist_eq_norm _ _).symm
    · apply subset_antisymm
      · intro z hz
        rw [hSunion, mem_iUnion] at hz
        obtain ⟨i, hi⟩ := hz
        by_cases hre : z.re < 1 / 2
        · refine mem_iUnion.mpr ⟨finProdFinEquiv (i, 0), ?_⟩
          dsimp only [T]; simp only [finProdFinEquiv.symm_apply_apply, ↓reduceIte]
          exact ⟨hi, hre⟩
        · refine mem_iUnion.mpr ⟨finProdFinEquiv (i, 1), ?_⟩
          dsimp only [T]; simp only [finProdFinEquiv.symm_apply_apply, Fin.isValue,
            Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
          exact ⟨hi, not_lt.mp hre⟩
      · exact iUnion_subset fun k ↦ (hT_sub_S k).trans (hSunion ▸ subset_iUnion S _)
  · rintro ⟨n, S, hS_sep, hSunion⟩
    exact hasBoundedStripCounts_iff_finite_union_isUniformlyDiscrete.mpr
      ⟨hSunion ▸ iUnion_subset fun i ↦ ((isCylinderSeparated_def (S i)).mp (hS_sep i)).1,
        n, S, fun i ↦ (hS_sep i).isUniformlyDiscrete, hSunion⟩

/-- **Bessel upper bound for bounded strip counts (`L504`–`L511`)**: if `HasBoundedStripCounts Z`,
there exists a uniform constant `B > 0` (independent of `F`) such that every
`F : CylinderFockSpace α ν` satisfies `∑' z : Z, ‖F z‖² exp(-α ‖z‖²) ≤ B ‖F‖²`. -/
theorem exists_bessel_bound_of_hasBoundedStripCounts (α ν : ℝ) [hα : Fact (0 < α)]
    {Z : Set ℂ} (hZ : HasBoundedStripCounts Z) :
    ∃ B : ℝ, 0 < B ∧ ∀ F : CylinderFockSpace α ν,
      Summable (fun z : Z ↦ ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) ∧
      ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) ≤ B * ‖F‖ ^ 2 := by
  classical
  have hpos : 0 < α := hα.out
  obtain ⟨n, S, hS_sep, hSunion⟩ := hasBoundedStripCounts_iff_finite_union_isCylinderSeparated.mp hZ
  have hpiece : ∀ i : Fin n, ∃ C_i : ℝ, 0 < C_i ∧
      ∀ F : CylinderFockSpace α ν,
        Summable (fun z : S i ↦ ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) ∧
        ∑' z : S i, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) ≤ C_i * ‖F‖ ^ 2 := fun i ↦ by
    obtain ⟨hSi_sub, δ₀, hδ₀, hSi_ud⟩ := (isCylinderSeparated_def (S i)).mp (hS_sep i)
    let δ : ℝ := min δ₀ 1
    have hδ : 0 < δ := lt_min hδ₀ zero_lt_one
    have hSi_ud' : Metric.IsUniformlyDiscreteWith δ (cylinderLift (S i)) :=
      Metric.isUniformlyDiscreteWith_iff.mpr ⟨hδ, fun u hu v hv hne ↦
        (min_le_left δ₀ 1).trans (hSi_ud hu hv hne)⟩
    let C_i : ℝ := 3 * (α / Real.pi) * (Real.exp (α * (δ / 2) ^ 2) / (α * (δ / 2) ^ 2))
    exact ⟨C_i, by dsimp [C_i]; positivity, fun F ↦
      tsum_norm_sq_mul_exp_le_of_isUniformlyDiscreteWith hδ (min_le_right δ₀ 1) hSi_sub hSi_ud' F⟩
  choose C hC_pos hC_bd using hpiece
  let B : ℝ := (∑ i : Fin n, C i) + 1
  have hB : 0 < B := by
    have : 0 ≤ ∑ i : Fin n, C i := Finset.sum_nonneg fun i _ ↦ (hC_pos i).le
    dsimp [B]; linarith
  refine ⟨B, hB, fun F ↦ ?_⟩
  let g : ℂ → ℝ := fun z ↦ ‖F z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)
  have hg_nn : ∀ z : ℂ, 0 ≤ g z := fun z ↦ by dsimp [g]; positivity
  have hidx : ∀ z : Z, ∃ i : Fin n, (z : ℂ) ∈ S i := fun z ↦ by
    have hz : (z : ℂ) ∈ ⋃ i, S i := hSunion ▸ z.2
    exact mem_iUnion.mp hz
  choose idxFn hidxFn using hidx
  have hfin_le : ∀ s : Finset Z, ∑ z ∈ s, g z.1 ≤ B * ‖F‖ ^ 2 := fun s ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (g := idxFn) (t := (Finset.univ : Finset (Fin n)))
      fun _ _ ↦ Finset.mem_univ _]
    have hpiece_s : ∀ i : Fin n,
        ∑ z ∈ s.filter (fun z ↦ idxFn z = i), g z.1 ≤ C i * ‖F‖ ^ 2 := fun i ↦ by
      let si := s.filter (fun z ↦ idxFn z = i)
      let f_emb : si → S i := fun z ↦ ⟨z.1.1, (Finset.mem_filter.mp z.2).2 ▸ hidxFn z.1⟩
      have hf_inj : Function.Injective f_emb := fun a b hab ↦
        Subtype.ext (Subtype.ext (congrArg (Subtype.val : S i → ℂ) hab))
      have hsum_si : ∑ z ∈ si, g z.1 = ∑ z ∈ si.attach.image f_emb, g z.1 := by
        rw [Finset.sum_image (fun a _ b _ h ↦ hf_inj h), Finset.sum_attach si (fun z ↦ g z.1)]
      rw [hsum_si]
      exact ((hC_bd i F).1.sum_le_tsum _ fun _ _ ↦ hg_nn _).trans (hC_bd i F).2
    calc ∑ i : Fin n, ∑ z ∈ s.filter (fun z ↦ idxFn z = i), g z.1
        ≤ ∑ i : Fin n, C i * ‖F‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hpiece_s i
      _ = (∑ i : Fin n, C i) * ‖F‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ B * ‖F‖ ^ 2 := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (sq_nonneg _)
  have hsum : Summable (fun z : Z ↦ g z.1) := summable_of_sum_le (fun _ ↦ hg_nn _) hfin_le
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin_le⟩

private lemma ncard_finset_biUnion_le_mt {α β : Type*} (s : Finset α) (f : α → Set β)
    (hf : ∀ a ∈ s, (f a).Finite) :
    (⋃ a ∈ s, f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hunion : (⋃ b ∈ insert a s, f b) = f a ∪ ⋃ b ∈ s, f b := by ext x; simp
    have hfin_s : (⋃ b ∈ s, f b).Finite :=
      s.finite_toSet.biUnion fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    rw [hunion, Finset.sum_insert ha]
    exact (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_left (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)) _)

/-- **Converse of the Bessel bound (`L504`–`L511`, `\cite[Lemma 7.1]{seip1}`)**: if `Z ⊆ strip`
satisfies the upper weighted `ℓ²` Bessel inequality `∑' z : Z, ‖F z‖² exp(-α ‖z‖²) ≤ B ‖F‖²`
on `CylinderFockSpace α ν`, then `Z` has bounded strip counts. -/
theorem hasBoundedStripCounts_of_bessel_upper_bound (α ν : ℝ) [hα : Fact (0 < α)]
    {Z : Set ℂ} (hZ_sub : Z ⊆ cylinderStrip) {B : ℝ}
    (hB_all : ∀ F : CylinderFockSpace α ν,
      Summable (fun z : Z ↦ ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) ∧
      ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) ≤ B * ‖F‖ ^ 2) :
    HasBoundedStripCounts Z := by
  have hpos : 0 < α := hα.out
  let c₁ : ℝ := cylinderKernelLowerBound α
  let C₂ : ℝ := cylinderFockPointwiseConst α
  let L : ℝ := Real.exp (2 * α) + α
  have hc₁ : 0 < c₁ := cylinderKernelLowerBound_pos hpos
  have hC₂ : 0 < C₂ := cylinderFockPointwiseConst_pos α
  have hL : 0 < L := by dsimp [L]; positivity
  let r₀ : ℝ := min 1 (c₁ / (2 * L * C₂))
  have hr₀ : 0 < r₀ := by dsimp [r₀]; positivity
  have hball_lb : ∀ (w₀ z : ℂ), dist z w₀ ≤ r₀ →
      (c₁ / 2) ^ 2 ≤ ‖cylinderFockNormKernel α ν w₀ z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) := by
    intro w₀ z hdist
    let Fw : ℂ → ℂ := cylinderFockNormKernel α ν w₀
    have hFw_mem : MemCylinderFockInf α ν Fw :=
      MemCylinderFockInf.of_cylinderFockSpace (cylinderFockNormKernel α ν w₀)
    have hFw_norm : cylinderFockInfNorm α Fw ≤ C₂ := by
      rw [cylinderFockInfNorm_def]
      refine Real.sSup_le (fun _ ⟨u, _, heq⟩ ↦ ?_) hC₂.le
      rw [← heq]
      have hle := (cylinderFockNormKernel α ν w₀).norm_apply_le u
      have h1 : ‖(cylinderFockNormKernel α ν w₀ : CylinderFockSpace α ν)‖ = 1 :=
        norm_cylinderFockNormKernel w₀
      rw [h1, mul_one] at hle
      calc ‖Fw u‖ * Real.exp (-(α / 2) * ‖u‖ ^ 2)
          ≤ (C₂ * Real.exp (α / 2 * ‖u‖ ^ 2)) * Real.exp (-(α / 2) * ‖u‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
        _ = C₂ := by rw [mul_assoc, ← Real.exp_add]; simp
    have hw₀_val : Fw w₀ = ((‖cylinderFockKernel α ν w₀‖ : ℝ) : ℂ) := by
      have hinner := inner_cylinderFockNormKernel_left w₀ (cylinderFockNormKernel α ν w₀)
      rw [inner_self_eq_norm_sq_to_K, norm_cylinderFockNormKernel] at hinner
      simp only [one_pow, map_one] at hinner
      have hne : (‖cylinderFockKernel α ν w₀‖ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (norm_cylinderFockKernel_pos w₀).ne'
      dsimp only [Fw]
      exact ((div_eq_iff hne).mp hinner.symm).trans (one_mul _)
    have hw₀_lb : c₁ ≤ ‖Fw w₀‖ * Real.exp (-(α / 2) * ‖w₀‖ ^ 2) := by
      rw [hw₀_val, Complex.norm_real, Real.norm_eq_abs, abs_norm]
      exact cylinderKernelLowerBound_le_norm_cylinderFockKernel_mul_exp w₀
    have hosc := hFw_mem.norm_mul_exp_sub_le hpos (z := z) (w := w₀)
      (by rw [← dist_eq_norm]; exact hdist.trans (min_le_left _ _))
    have hdiff_le : L * C₂ * ‖z - w₀‖ ≤ c₁ / 2 := by
      have h1 : ‖z - w₀‖ ≤ c₁ / (2 * L * C₂) := by
        rw [← dist_eq_norm]; exact hdist.trans (min_le_right _ _)
      have hLC : 0 < L * C₂ := mul_pos hL hC₂
      calc L * C₂ * ‖z - w₀‖ ≤ (L * C₂) * (c₁ / (2 * L * C₂)) :=
            mul_le_mul_of_nonneg_left (h1.trans_eq (by ring)) hLC.le
        _ = c₁ / 2 := by field_simp [hLC.ne']
    have hosc_bound : |‖Fw z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) -
        ‖Fw w₀‖ * Real.exp (-(α / 2) * ‖w₀‖ ^ 2)| ≤ c₁ / 2 := by
      calc _ ≤ L * cylinderFockInfNorm α Fw * ‖z - w₀‖ := hosc
        _ ≤ L * C₂ * ‖z - w₀‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hFw_norm hL.le) (norm_nonneg _)
        _ ≤ c₁ / 2 := hdiff_le
    have hz_lb : c₁ / 2 ≤ ‖Fw z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) := by
      linarith [(abs_le.mp hosc_bound).1]
    have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hz_lb
    calc (c₁ / 2) ^ 2 ≤ (‖Fw z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) ^ 2 := hsq
      _ = ‖Fw z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) := by
          rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  let M_ball : ℕ := Nat.floor (B / (c₁ / 2) ^ 2)
  have hball_count : ∀ w₀ : ℂ,
      (Z ∩ Metric.closedBall w₀ r₀).Finite ∧ (Z ∩ Metric.closedBall w₀ r₀).ncard ≤ M_ball := by
    intro w₀
    obtain ⟨hsum, hhi⟩ := hB_all (cylinderFockNormKernel α ν w₀)
    have h1 : ‖(cylinderFockNormKernel α ν w₀ : CylinderFockSpace α ν)‖ = 1 :=
      norm_cylinderFockNormKernel w₀
    rw [h1, one_pow, mul_one] at hhi
    have hfin_bound : ∀ s : Finset Z, (∀ z ∈ s, (z : ℂ) ∈ Metric.closedBall w₀ r₀) →
        s.card ≤ M_ball := fun s hs ↦ by
      have hlow : (s.card : ℝ) * (c₁ / 2) ^ 2 ≤ B := by
        calc (s.card : ℝ) * (c₁ / 2) ^ 2 = ∑ _ ∈ s, (c₁ / 2) ^ 2 := by simp
          _ ≤ ∑ z ∈ s, ‖cylinderFockNormKernel α ν w₀ z‖ ^ 2 *
                Real.exp (-α * ‖(z : ℂ)‖ ^ 2) :=
              Finset.sum_le_sum fun z hz ↦ hball_lb w₀ z (Metric.mem_closedBall.mp (hs z hz))
          _ ≤ ∑' z : Z, ‖cylinderFockNormKernel α ν w₀ z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) :=
              hsum.sum_le_tsum s (fun z _ ↦ by positivity)
          _ ≤ B := hhi
      exact Nat.le_floor ((le_div_iff₀ (by positivity)).mpr hlow)
    have hsub_fin : (Z ∩ Metric.closedBall w₀ r₀).Finite := by
      by_contra hinf
      have hinf' : (Z ∩ Metric.closedBall w₀ r₀).Infinite := hinf
      obtain ⟨s, hs_sub, hs_card⟩ := hinf'.exists_subset_card_eq (M_ball + 1)
      let f : s → Z := fun x ↦ ⟨x.1, (hs_sub x.2).1⟩
      have hf_inj : Function.Injective f := fun a b h ↦
        Subtype.ext (congrArg (Subtype.val : Z → ℂ) h)
      let sZ : Finset Z := s.attach.image f
      have hsZ_card : sZ.card = M_ball + 1 := by
        rw [Finset.card_image_of_injective s.attach hf_inj, Finset.card_attach, hs_card]
      have hle := hfin_bound sZ (fun z hz ↦ by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz; exact (hs_sub x.2).2)
      omega
    refine ⟨hsub_fin, ?_⟩
    let f : hsub_fin.toFinset → Z := fun x ↦ ⟨x.1, (hsub_fin.mem_toFinset.mp x.2).1⟩
    have hf_inj : Function.Injective f := fun a b h ↦
      Subtype.ext (congrArg (Subtype.val : Z → ℂ) h)
    let sZ : Finset Z := hsub_fin.toFinset.attach.image f
    have hsZ_card : sZ.card = (Z ∩ Metric.closedBall w₀ r₀).ncard := by
      rw [Finset.card_image_of_injective hsub_fin.toFinset.attach hf_inj, Finset.card_attach,
        Set.ncard_eq_toFinset_card _ hsub_fin]
    exact hsZ_card ▸ hfin_bound sZ fun z hz ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz; exact (hsub_fin.mem_toFinset.mp x.2).2
  let baseBox : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 1 ∧ -(1 / 2 : ℝ) ≤ z.im ∧ z.im ≤ 1 / 2}
  have hbase_comp : IsCompact baseBox := by
    have heq : baseBox = Complex.equivRealProdCLM.symm ''
        (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2 : ℝ)) (1 / 2)) := by
      ext z; simp only [baseBox, mem_ofPred_eq, mem_image, mem_prod, mem_Icc, Prod.exists]
      refine ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨z.re, z.im, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, Complex.ext rfl rfl⟩, ?_⟩
      rintro ⟨x, y, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl⟩
      simp only [Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im]
      exact ⟨h1, h2, h3, h4⟩
    rw [heq]
    exact (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
  obtain ⟨centers, hcenters⟩ := hbase_comp.elim_finite_subcover
    (fun c : ℂ ↦ Metric.ball c r₀) (fun _ ↦ Metric.isOpen_ball)
    (fun z _ ↦ mem_iUnion.mpr ⟨z, Metric.mem_ball_self hr₀⟩)
  refine (hasBoundedStripCounts_def Z).mpr ⟨hZ_sub, centers.card * M_ball, fun w _ ↦ ?_⟩
  have hsub : Z ∩ stripRect w 1 ⊆
      ⋃ c ∈ centers, (Z ∩ Metric.closedBall ((w.im : ℂ) * Complex.I + c) r₀) := by
    intro z ⟨hzZ, hz_rect⟩
    rw [mem_stripRect_iff] at hz_rect
    let u : ℂ := z - (w.im : ℂ) * Complex.I
    have hu_base : u ∈ baseBox := by
      simp only [baseBox, u, sub_re, sub_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
        mul_zero, mul_one, sub_self, sub_zero, mem_ofPred_eq]
      exact ⟨hz_rect.1.1, hz_rect.1.2.le, by linarith [hz_rect.2.1], by linarith [hz_rect.2.2]⟩
    obtain ⟨c, hcs, huc⟩ := mem_iUnion₂.mp (hcenters hu_base)
    refine mem_iUnion₂.mpr ⟨c, hcs, hzZ, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm, show z - ((w.im : ℂ) * Complex.I + c) = u - c by
      dsimp [u]; ring, ← dist_eq_norm]
    exact (Metric.mem_ball.mp huc).le
  have hfin_u : (⋃ c ∈ centers, (Z ∩ Metric.closedBall ((w.im : ℂ) * Complex.I + c) r₀)).Finite :=
    centers.finite_toSet.biUnion fun c _ ↦ (hball_count _).1
  refine ⟨hfin_u.subset hsub, (ncard_le_ncard hsub hfin_u).trans ?_⟩
  calc (⋃ c ∈ centers, (Z ∩ Metric.closedBall ((w.im : ℂ) * Complex.I + c) r₀)).ncard
      ≤ ∑ c ∈ centers, (Z ∩ Metric.closedBall ((w.im : ℂ) * Complex.I + c) r₀).ncard :=
        ncard_finset_biUnion_le_mt centers _ fun c _ ↦ (hball_count _).1
    _ ≤ ∑ _ ∈ centers, M_ball := Finset.sum_le_sum fun c _ ↦ (hball_count _).2
    _ = centers.card * M_ball := by simp

/-- **Bessel upper inequality characterization (`L504`–`L511`, `\cite[Lemma 7.1]{seip1}`)**: for
`Z ⊆ cylinderStrip`, the upper sampling inequality `∑' z : Z, ‖F z‖² exp(-α ‖z‖²) ≤ B ‖F‖²`
holds on `CylinderFockSpace α ν` if and only if `Z` is a finite union of cylindrically
separated sets. -/
theorem exists_bessel_bound_iff_finite_union_isCylinderSeparated (α ν : ℝ) [Fact (0 < α)]
    {Z : Set ℂ} (hZ_sub : Z ⊆ cylinderStrip) :
    (∃ B : ℝ, 0 < B ∧ ∀ F : CylinderFockSpace α ν,
      Summable (fun z : Z ↦ ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2)) ∧
      ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) ≤ B * ‖F‖ ^ 2) ↔
      ∃ (n : ℕ) (S : Fin n → Set ℂ), (∀ i, IsCylinderSeparated (S i)) ∧ Z = ⋃ i, S i :=
  ⟨fun ⟨_, _, hB⟩ ↦ hasBoundedStripCounts_iff_finite_union_isCylinderSeparated.mp
      (hasBoundedStripCounts_of_bessel_upper_bound α ν hZ_sub hB),
   fun h ↦ exists_bessel_bound_of_hasBoundedStripCounts α ν
      (hasBoundedStripCounts_iff_finite_union_isCylinderSeparated.mpr h)⟩

/-! ### 2. Main Sampling and Interpolation Theorems (`MainSampling`, `MainInterpolation`) -/

/-- **Theorem 1 (`\label{MainSampling}`, sufficient half, `L592`–`L597` of `arXiv:2412.21094v2`)**:
if `Z` can be expressed as a finite union of cylindrically separated sets and contains a
cylindrically separated subset `Z' ⊆ Z` with `D⁻(Z') > α / π`, then `Z` is a sampling set for
`\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})`. -/
theorem mainSampling_sufficient {α ν : ℝ} [Fact (0 < α)] {Z : Set ℂ}
    (hUnion : ∃ (n : ℕ) (S : Fin n → Set ℂ), (∀ i, IsCylinderSeparated (S i)) ∧ Z = ⋃ i, S i)
    (hSub : ∃ Z' ⊆ Z, IsCylinderSeparated Z' ∧ α / Real.pi < cylinderLowerBeurlingDensity Z') :
    IsCylinderFockSamplingSet α ν Z := by
  obtain ⟨Z', hZ'_sub, hZ'_sep, hZ'_dens⟩ := hSub
  have hZ_bdd : HasBoundedStripCounts Z :=
    hasBoundedStripCounts_iff_finite_union_isCylinderSeparated.mpr hUnion
  obtain ⟨B', _, hB'⟩ := exists_bessel_bound_of_hasBoundedStripCounts α ν hZ_bdd
  obtain ⟨_, A', _, hA', _, hSamp'⟩ :=
    (isCylinderFockSamplingSet_iff_tsum α ν Z').mp
      (IsCylinderFockSamplingSet.of_lowerBeurlingDensity_gt hZ'_sep hZ'_dens)
  let B_tot : ℝ := max B' A'
  refine (isCylinderFockSamplingSet_iff_tsum α ν Z).mpr
    ⟨((hasBoundedStripCounts_def Z).mp hZ_bdd).1, A', B_tot, hA', le_max_right _ _, fun F ↦ ?_⟩
  obtain ⟨hsum_Z, hle_Z⟩ := hB' F
  obtain ⟨hsum_Z', hlo_Z', _⟩ := hSamp' F
  let incl : Z' → Z := Set.inclusion hZ'_sub
  have hinj : Function.Injective incl := Set.inclusion_injective hZ'_sub
  have htsum_mono :
      ∑' z : Z', ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) ≤
        ∑' z : Z, ‖F z‖ ^ 2 * Real.exp (-α * ‖(z : ℂ)‖ ^ 2) :=
    hsum_Z'.tsum_le_tsum_of_inj incl hinj (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl) hsum_Z
  exact ⟨hsum_Z, hlo_Z'.trans htsum_mono,
    hle_Z.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩

/-- **Theorem 1 (`\label{MainSampling}`, sharp necessary half, `L592`–`L597`, `L668`–`L673` of
`arXiv:2412.21094v2`)**: every sampling set `Z` for
`\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})` can be expressed as a finite union of
cylindrically separated sets and contains a cylindrically separated subset `Z' ⊆ Z` with
`D⁻(Z') ≥ α / π` (and in particular `D⁻(Z) ≥ α / π`). -/
theorem mainSampling_necessary {α ν : ℝ} [Fact (0 < α)] {Z : Set ℂ}
    (hZ : IsCylinderFockSamplingSet α ν Z) :
    (∃ (n : ℕ) (S : Fin n → Set ℂ), (∀ i, IsCylinderSeparated (S i)) ∧ Z = ⋃ i, S i) ∧
    (∃ Z' ⊆ Z, IsCylinderSeparated Z' ∧ α / Real.pi ≤ cylinderLowerBeurlingDensity Z') ∧
    α / Real.pi ≤ cylinderLowerBeurlingDensity Z :=
  ⟨hasBoundedStripCounts_iff_finite_union_isCylinderSeparated.mp
      (HasBoundedStripCounts.of_isCylinderFockSamplingSet hZ),
   hZ.exists_separated_lowerBeurlingDensity_ge,
   hZ.lowerBeurlingDensity_ge⟩

/-- **Theorem 2 (`\label{MainInterpolation}`, sufficient half, `L599`–`L603`, `L1329`–`L1333` of
`arXiv:2412.21094v2`)**: if `Z` is cylindrically separated and `D⁺(Z) < α / π`, then `Z` is an
interpolating set for `\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})`. -/
theorem mainInterpolation_sufficient {α ν : ℝ} [Fact (0 < α)] {Z : Set ℂ}
    (hsep : IsCylinderSeparated Z) (hdens : cylinderUpperBeurlingDensity Z < α / Real.pi) :
    IsCylinderFockInterpolatingSet α ν Z :=
  IsCylinderFockInterpolatingSet.of_upperBeurlingDensity_lt hsep hdens

/-- **Theorem 2 (`\label{MainInterpolation}`, sharp necessary half, `L599`–`L603`, `L1539`–`L1605`
of `arXiv:2412.21094v2`)**: every interpolating set `Z` for
`\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})` is cylindrically separated and satisfies
`D⁺(Z) ≤ α / π`. -/
theorem mainInterpolation_necessary {α ν : ℝ} [Fact (0 < α)] {Z : Set ℂ}
    (hZ : IsCylinderFockInterpolatingSet α ν Z) :
    IsCylinderSeparated Z ∧ cylinderUpperBeurlingDensity Z ≤ α / Real.pi :=
  hZ.isCylinderSeparated_and_upperBeurlingDensity_le

/-- Refutation of the strict supercriticality `↔` in Theorem 1 (`\label{MainSampling}`,
`L592`–`L597` and `L628`–`L632` of `arXiv:2412.21094v2`) at `α = π`, `ν = 0`,
`Z = vertStripLattice 0 1`, which is sampling yet contains no subset `Z'` with `D⁻(Z') > 1`. -/
theorem not_mainSampling_strict_iff :
    ¬ (∀ {α ν : ℝ} [Fact (0 < α)] {Z : Set ℂ},
      IsCylinderFockSamplingSet α ν Z →
      ∃ Z' ⊆ Z, IsCylinderSeparated Z' ∧ α / Real.pi < cylinderLowerBeurlingDensity Z') := by
  intro hall
  let instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  obtain ⟨hsep, hdens, hsamp⟩ := critical_lattice_isCylinderFockSamplingSet
  obtain ⟨Z', hsub, _, hlt⟩ := @hall Real.pi 0 instPi (vertStripLattice 0 1) hsamp
  have hmono := cylinderLowerBeurlingDensity_mono hsub hsep.hasBoundedStripCounts
  rw [hdens] at hmono
  rw [div_self Real.pi_ne_zero] at hlt
  linarith

private lemma cylinderLowerBeurlingDensity_criticalLatticePunctured :
    cylinderLowerBeurlingDensity criticalLatticePunctured = 1 := by
  let Z₀ : Set ℂ := vertStripLattice 0 1
  have hZ₀_bdd : HasBoundedStripCounts Z₀ :=
    (isCylinderSeparated_vertStripLattice le_rfl zero_lt_one zero_lt_one).hasBoundedStripCounts
  have hp_bdd : HasBoundedStripCounts criticalLatticePunctured :=
    criticalLatticePunctured_isCylinderFockInterpolatingSet
      |>.isCylinderSeparated.hasBoundedStripCounts
  have hdens₀ : cylinderLowerBeurlingDensity Z₀ = 1 := by
    simpa [Z₀] using cylinderLowerBeurlingDensity_vertStripLattice le_rfl zero_lt_one zero_lt_one
  have hle : cylinderLowerBeurlingDensity criticalLatticePunctured ≤ 1 :=
    hdens₀ ▸ cylinderLowerBeurlingDensity_mono sdiff_subset hZ₀_bdd
  have hge : 1 ≤ cylinderLowerBeurlingDensity criticalLatticePunctured := by
    have hmin_ge : ∀ r : ℝ,
        cylinderMinRectCount Z₀ r ≤ cylinderMinRectCount criticalLatticePunctured r + 1 :=
      fun r ↦ by
      rcases Nat.eq_zero_or_pos (cylinderMinRectCount Z₀ r) with h0 | hpos
      · rw [h0]; exact Nat.zero_le _
      · have hk : cylinderMinRectCount Z₀ r - 1 ≤
            cylinderMinRectCount criticalLatticePunctured r := by
          refine le_cylinderMinRectCount_iff.mpr fun w hw ↦ ?_
          have hcard := cylinderMinRectCount_le_ncard Z₀ r hw
          have hsub : Z₀ ∩ stripRect w r ⊆
              (criticalLatticePunctured ∩ stripRect w r) ∪ {(0 : ℂ)} := by
            rintro z ⟨hzZ, hzr⟩
            by_cases hz0 : z = 0
            · right; exact hz0
            · left; exact ⟨⟨hzZ, hz0⟩, hzr⟩
          have hnc := (Set.ncard_le_ncard hsub
            ((hp_bdd.finite_inter_stripRect w r).union (Set.finite_singleton _))).trans
            (Set.ncard_union_le _ _)
          rw [Set.ncard_singleton] at hnc
          omega
        omega
    let u₀ : ℝ → ℝ := fun r ↦ (cylinderMinRectCount Z₀ r : ℝ) / r
    let u : ℝ → ℝ := fun r ↦ (cylinderMinRectCount criticalLatticePunctured r : ℝ) / r
    have hu₀_bdd : Filter.IsBoundedUnder (· ≥ ·) atTop u₀ :=
      ⟨0, eventually_ge_atTop (1 : ℝ) |>.mono fun r hr ↦ by dsimp [u₀]; positivity⟩
    have hu_cob : Filter.IsCoboundedUnder (· ≥ ·) atTop u := by
      obtain ⟨C, _, hC⟩ := hp_bdd.exists_ratio_bound_on_Ici_one
      refine ⟨C, fun a ha ↦ ?_⟩; rw [Filter.eventually_map] at ha
      obtain ⟨r, hr1, hra⟩ := ((eventually_ge_atTop (1 : ℝ)).and ha).exists
      have h0 : (0 : ℂ) ∈ cylinderStrip := mem_cylinderStrip_iff.mpr ⟨le_rfl, zero_lt_one⟩
      have hmin_le : cylinderMinRectCount criticalLatticePunctured r ≤
          cylinderMaxRectCount criticalLatticePunctured r :=
        (cylinderMinRectCount_le_ncard criticalLatticePunctured r h0).trans
          (ncard_le_cylinderMaxRectCount hp_bdd (by linarith) h0)
      have hrat : u r ≤ (cylinderMaxRectCount criticalLatticePunctured r : ℝ) / r :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr hmin_le) (by linarith)
      exact hra.trans (hrat.trans (hC r hr1))
    rw [cylinderLowerBeurlingDensity_def]
    refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ le_liminf_of_le hu_cob ?_
    let a' : ℝ := (a + 1) / 2
    have ha' : a' < Filter.liminf u₀ atTop := by
      rw [← cylinderLowerBeurlingDensity_def, hdens₀]; dsimp [a']; linarith
    have hev₁ : ∀ᶠ r : ℝ in atTop, a' < u₀ r := eventually_lt_of_lt_liminf ha' hu₀_bdd
    have hev₂ : ∀ᶠ r : ℝ in atTop, max 1 (2 / (1 - a)) < r :=
      eventually_gt_atTop (max 1 (2 / (1 - a)))
    filter_upwards [hev₁, hev₂] with r hr1 hr2
    have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hr2.le)
    have h2r : 2 / (1 - a) < r := lt_of_le_of_lt (le_max_right _ _) hr2
    have hinv_lt : 1 / r < (1 - a) / 2 := by
      rw [div_lt_iff₀ hr_pos]; have := (div_lt_iff₀ (by linarith : 0 < 1 - a)).mp h2r; linarith
    have hmin_r : u₀ r ≤ u r + 1 / r := by
      dsimp [u₀, u]; rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hr_pos.le
      exact_mod_cast hmin_ge r
    dsimp [a'] at hr1; linarith
  exact le_antisymm hle hge

/-- Sharpness at the critical threshold: `criticalLatticePunctured` is cylindrically separated
with `D⁻(criticalLatticePunctured) = 1 = π / π`, yet is NOT a sampling set for
`CylinderFockSpace Real.pi 0` (since `criticalExtremalFun ≠ 0` vanishes on it). -/
theorem not_mainSampling_nonStrict_iff :
    IsCylinderSeparated criticalLatticePunctured ∧
      cylinderLowerBeurlingDensity criticalLatticePunctured = Real.pi / Real.pi ∧
      ¬ @IsCylinderFockSamplingSet Real.pi 0 ⟨Real.pi_pos⟩ criticalLatticePunctured := by
  let instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  refine ⟨criticalLatticePunctured_isCylinderFockInterpolatingSet.isCylinderSeparated,
    cylinderLowerBeurlingDensity_criticalLatticePunctured.trans (div_self Real.pi_ne_zero).symm,
    fun hsamp ↦ ?_⟩
  obtain ⟨_, A, _, hA, _, hF⟩ := (isCylinderFockSamplingSet_iff_tsum Real.pi 0 _).mp hsamp
  have hnorm_pos : 0 < ‖criticalExtremalFun‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr criticalExtremalFun_ne_zero)
  have hzero : (∑' z : criticalLatticePunctured,
      ‖criticalExtremalFun z‖ ^ 2 * Real.exp (-Real.pi * ‖(z : ℂ)‖ ^ 2)) = 0 := by
    simp_rw [show ∀ z : criticalLatticePunctured,
        ‖criticalExtremalFun z‖ ^ 2 * Real.exp (-Real.pi * ‖(z : ℂ)‖ ^ 2) = 0 from fun z ↦ by
      rw [criticalExtremalFun_eq_zero_on z.1 z.2, norm_zero, zero_pow two_ne_zero, zero_mul]]
    exact tsum_zero
  linarith [(hF criticalExtremalFun).2.1, mul_pos hA hnorm_pos]

/-- Refutation of `L628`–`L632` of `arXiv:2412.21094v2` omitting the finite-union-of-separated
sets requirement: adding a convergent sequence `1/2 + i / (n + 1)` to `vertStripLattice 0 (1/2)`
yields a subset of `cylinderStrip` containing a separated set of density `2 > 1 = π/π` that is
not sampling for `CylinderFockSpace Real.pi 0`. -/
theorem not_sampling_of_omitted_finite_union :
    let Z : Set ℂ := vertStripLattice 0 (1 / 2) ∪
      {z : ℂ | ∃ n : ℕ, z = (1 / 2 : ℂ) + (((n : ℝ) + 1)⁻¹ : ℝ) * Complex.I}
    Z ⊆ cylinderStrip ∧
      (∃ Z' ⊆ Z, IsCylinderSeparated Z' ∧
        Real.pi / Real.pi < cylinderLowerBeurlingDensity Z') ∧
      ¬ @IsCylinderFockSamplingSet Real.pi 0 ⟨Real.pi_pos⟩ Z := by
  let Z : Set ℂ := vertStripLattice 0 (1 / 2) ∪
    {z : ℂ | ∃ n : ℕ, z = (1 / 2 : ℂ) + (((n : ℝ) + 1)⁻¹ : ℝ) * Complex.I}
  let instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hZ_sub : Z ⊆ cylinderStrip := by
    rintro z (hz | ⟨n, rfl⟩)
    · exact vertStripLattice_subset_cylinderStrip le_rfl zero_lt_one hz
    · exact mem_cylinderStrip_iff.mpr (by simp; norm_num)
  refine ⟨hZ_sub, ⟨vertStripLattice 0 (1 / 2), subset_union_left,
      isCylinderSeparated_vertStripLattice le_rfl zero_lt_one (by norm_num), ?_⟩, fun hsamp ↦ ?_⟩
  · have hdens := cylinderLowerBeurlingDensity_vertStripLattice le_rfl zero_lt_one
      (by norm_num : (0 : ℝ) < 1 / 2)
    rw [hdens, div_self Real.pi_ne_zero]; norm_num
  · have hbdd := HasBoundedStripCounts.of_isCylinderFockSamplingSet hsamp
    have hfin := hbdd.finite_inter_stripRect (1 / 2 : ℂ) 1
    let seq : ℕ → ℂ := fun n ↦ (1 / 2 : ℂ) + (((n : ℝ) + 2)⁻¹ : ℝ) * Complex.I
    have hseq_im : ∀ n : ℕ, (seq n).im = ((n : ℝ) + 2)⁻¹ := fun n ↦ by
      dsimp [seq]
      rw [show (1 / 2 : ℂ).im = 0 by norm_num, zero_add, mul_im, ofReal_re, ofReal_im,
        I_re, I_im, mul_one, mul_zero, add_zero]
    have hinj : Function.Injective seq := fun m n hmn ↦ by
      have him := congrArg Complex.im hmn
      rw [hseq_im, hseq_im] at him
      have h1 : (m : ℝ) + 2 = (n : ℝ) + 2 := inv_injective him
      exact_mod_cast (by linarith : (m : ℝ) = (n : ℝ))
    have hsub : Set.range seq ⊆ Z ∩ stripRect (1 / 2 : ℂ) 1 := by
      rintro _ ⟨n, rfl⟩
      refine ⟨Or.inr ⟨n + 1, by dsimp [seq]; push_cast; ring_nf⟩,
        mem_stripRect_iff.mpr ⟨mem_cylinderStrip_iff.mpr (by simp [seq]; norm_num), ?_, ?_⟩⟩
      · have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
        rw [hseq_im]; simp only [div_ofNat_im, one_im, zero_div]; linarith
      · have hle : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
          rw [← one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith [(by positivity : (0 : ℝ) ≤ n)])
        rw [hseq_im]; simp only [div_ofNat_im, one_im, zero_div]; linarith
    exact (hfin.subset hsub).not_infinite (Set.infinite_range_of_injective hinj)

/-- Refutation of the strict subcriticality `↔` in Theorem 2 (`\label{MainInterpolation}`,
`L599`–`L603` of `arXiv:2412.21094v2`) at `α = π`, `ν = 0`, `Z = vertStripLattice 0 1`, which
is interpolating yet has `D⁺(Z) = 1 = π / π`. -/
theorem not_mainInterpolation_strict_iff :
    ¬ (∀ {α ν : ℝ} [Fact (0 < α)] {Z : Set ℂ},
      IsCylinderFockInterpolatingSet α ν Z →
      cylinderUpperBeurlingDensity Z < α / Real.pi) := fun hall ↦
  not_theorem7_strict_upperBeurlingDensity fun _ _ _ _ hZ ↦ hall hZ

/-- Sharpness at the critical threshold: `insert (1 / 2) (vertStripLattice 0 1)` is
cylindrically separated with `D⁺(insert (1 / 2) (vertStripLattice 0 1)) = 1 = π / π`, yet is NOT
an interpolating set for `CylinderFockSpace Real.pi 0`. -/
theorem not_mainInterpolation_nonStrict_iff :
    let Z₁ : Set ℂ := insert (1 / 2 : ℂ) (vertStripLattice 0 1)
    IsCylinderSeparated Z₁ ∧
      cylinderUpperBeurlingDensity Z₁ = Real.pi / Real.pi ∧
      ¬ @IsCylinderFockInterpolatingSet Real.pi 0 ⟨Real.pi_pos⟩ Z₁ := by
  let Z₀ : Set ℂ := vertStripLattice 0 1
  let Z₁ : Set ℂ := insert (1 / 2 : ℂ) Z₀
  let instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hZ₁_sub : Z₁ ⊆ cylinderStrip :=
    insert_subset (mem_cylinderStrip_iff.mpr (by norm_num))
      (vertStripLattice_subset_cylinderStrip le_rfl zero_lt_one)
  have hZ₁_sep : IsCylinderSeparated Z₁ := by
    refine (isCylinderSeparated_def Z₁).mpr ⟨hZ₁_sub, Metric.isUniformlyDiscrete_iff.mpr
      ⟨1 / 2, by norm_num, fun u₁ hu₁ u₂ hu₂ hne ↦ ?_⟩⟩
    obtain ⟨z₁, hz₁, k₁, rfl⟩ := mem_cylinderLift_iff.mp hu₁
    obtain ⟨z₂, hz₂, k₂, rfl⟩ := mem_cylinderLift_iff.mp hu₂
    have hre_half : ∀ m : ℤ, (1 / 2 : ℝ) ≤ |(1 / 2 : ℝ) + (m : ℝ)| := fun m ↦ by
      rcases le_or_gt 0 m with hm | hm
      · have : (0 : ℝ) ≤ (m : ℝ) := Int.cast_nonneg hm
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
        rw [abs_of_nonpos (by linarith)]; linarith
    rcases mem_insert_iff.mp hz₁ with rfl | hz₁ <;>
        rcases mem_insert_iff.mp hz₂ with rfl | hz₂
    · have hk : k₁ ≠ k₂ := fun h ↦ hne (by rw [h])
      have h1 : (1 : ℝ) ≤ |((k₁ - k₂ : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)
      calc (1 / 2 : ℝ) ≤ 1 := by norm_num
        _ ≤ |((k₁ - k₂ : ℤ) : ℝ)| := h1
        _ = |((1 / 2 + (k₁ : ℂ)) - (1 / 2 + (k₂ : ℂ))).re| := by simp
        _ ≤ dist (1 / 2 + (k₁ : ℂ)) (1 / 2 + (k₂ : ℂ)) := by
            rw [dist_eq_norm]; exact Complex.abs_re_le_norm _
    · obtain ⟨n₂, rfl⟩ := mem_vertStripLattice_iff.mp hz₂
      have hre : (1 / 2 + (k₁ : ℂ) - ((0 : ℂ) + ((1 * (n₂ : ℝ) : ℝ) : ℂ) * Complex.I +
          (k₂ : ℂ))).re = (1 / 2 : ℝ) + ((k₁ - k₂ : ℤ) : ℝ) := by simp; ring
      calc (1 / 2 : ℝ) ≤ |(1 / 2 : ℝ) + ((k₁ - k₂ : ℤ) : ℝ)| := hre_half _
        _ = |(1 / 2 + (k₁ : ℂ) - ((0 : ℂ) + ((1 * (n₂ : ℝ) : ℝ) : ℂ) * Complex.I +
              (k₂ : ℂ))).re| := by rw [hre]
        _ ≤ dist _ _ := by rw [dist_eq_norm]; exact Complex.abs_re_le_norm _
    · obtain ⟨n₁, rfl⟩ := mem_vertStripLattice_iff.mp hz₁
      have hre : ((0 : ℂ) + ((1 * (n₁ : ℝ) : ℝ) : ℂ) * Complex.I + (k₁ : ℂ) -
          (1 / 2 + (k₂ : ℂ))).re = -((1 / 2 : ℝ) + ((k₂ - k₁ : ℤ) : ℝ)) := by simp; ring
      calc (1 / 2 : ℝ) ≤ |(1 / 2 : ℝ) + ((k₂ - k₁ : ℤ) : ℝ)| := hre_half _
        _ = |((0 : ℂ) + ((1 * (n₁ : ℝ) : ℝ) : ℂ) * Complex.I + (k₁ : ℂ) -
              (1 / 2 + (k₂ : ℂ))).re| := by rw [hre, abs_neg]
        _ ≤ dist _ _ := by rw [dist_eq_norm]; exact Complex.abs_re_le_norm _
    · obtain ⟨n₁, rfl⟩ := mem_vertStripLattice_iff.mp hz₁
      obtain ⟨n₂, rfl⟩ := mem_vertStripLattice_iff.mp hz₂
      by_cases hn : n₁ = n₂
      · subst hn
        have hk : k₁ ≠ k₂ := fun h ↦ hne (by rw [h])
        have h2 : (1 : ℝ) ≤ |((k₁ - k₂ : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk)
        calc (1 / 2 : ℝ) ≤ 1 := by norm_num
          _ ≤ |((k₁ - k₂ : ℤ) : ℝ)| := h2
          _ = |(((0 : ℂ) + ((1 * (n₁ : ℝ) : ℝ) : ℂ) * Complex.I + (k₁ : ℂ)) -
                ((0 : ℂ) + ((1 * (n₁ : ℝ) : ℝ) : ℂ) * Complex.I + (k₂ : ℂ))).re| := by simp
          _ ≤ dist _ _ := by rw [dist_eq_norm]; exact Complex.abs_re_le_norm _
      · have h2 : (1 : ℝ) ≤ |((n₁ - n₂ : ℤ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)
        have him : (((0 : ℂ) + ((1 * (n₁ : ℝ) : ℝ) : ℂ) * Complex.I + (k₁ : ℂ)) -
            ((0 : ℂ) + ((1 * (n₂ : ℝ) : ℝ) : ℂ) * Complex.I + (k₂ : ℂ))).im =
            ((n₁ - n₂ : ℤ) : ℝ) := by simp
        calc (1 / 2 : ℝ) ≤ 1 := by norm_num
          _ ≤ |((n₁ - n₂ : ℤ) : ℝ)| := h2
          _ = |((((0 : ℂ) + ((1 * (n₁ : ℝ) : ℝ) : ℂ) * Complex.I + (k₁ : ℂ)) -
                ((0 : ℂ) + ((1 * (n₂ : ℝ) : ℝ) : ℂ) * Complex.I + (k₂ : ℂ))).im)| := by rw [him]
          _ ≤ dist _ _ := by rw [dist_eq_norm]; exact Complex.abs_im_le_norm _
  have hZ₀_bdd : HasBoundedStripCounts Z₀ :=
    (isCylinderSeparated_vertStripLattice le_rfl zero_lt_one zero_lt_one).hasBoundedStripCounts
  have hZ₁_bdd : HasBoundedStripCounts Z₁ := hZ₁_sep.hasBoundedStripCounts
  have hdens₀ : cylinderUpperBeurlingDensity Z₀ = 1 := by
    simpa [Z₀] using cylinderUpperBeurlingDensity_vertStripLattice le_rfl zero_lt_one zero_lt_one
  have hdens₁ : cylinderUpperBeurlingDensity Z₁ = 1 := by
    have hge : 1 ≤ cylinderUpperBeurlingDensity Z₁ :=
      hdens₀ ▸ cylinderUpperBeurlingDensity_mono (subset_insert _ _) hZ₁_bdd
    have hle : cylinderUpperBeurlingDensity Z₁ ≤ 1 := by
      let u₀ : ℝ → ℝ := fun r ↦ (cylinderMaxRectCount Z₀ r : ℝ) / r
      let u₁ : ℝ → ℝ := fun r ↦ (cylinderMaxRectCount Z₁ r : ℝ) / r
      have hmax_le : ∀ {r : ℝ}, 0 < r →
          cylinderMaxRectCount Z₁ r ≤ cylinderMaxRectCount Z₀ r + 1 := fun {r} hr ↦ by
        refine (cylinderMaxRectCount_le_iff hZ₁_bdd hr).mpr fun w hw ↦ ?_
        have hsub : Z₁ ∩ stripRect w r ⊆ (Z₀ ∩ stripRect w r) ∪ {(1 / 2 : ℂ)} := by
          rintro z ⟨hz₁, hzr⟩
          rcases mem_insert_iff.mp hz₁ with rfl | hz₀
          · right; exact rfl
          · left; exact ⟨hz₀, hzr⟩
        have hnc := (Set.ncard_le_ncard hsub
          ((hZ₀_bdd.finite_inter_stripRect w r).union (Set.finite_singleton _))).trans
          (Set.ncard_union_le _ _)
        rw [Set.ncard_singleton] at hnc
        exact hnc.trans (Nat.add_le_add_right (ncard_le_cylinderMaxRectCount hZ₀_bdd hr hw) 1)
      obtain ⟨C₀, _, hC₀⟩ := hZ₀_bdd.exists_ratio_bound_on_Ici_one
      have hu₀_bdd : Filter.IsBoundedUnder (· ≤ ·) atTop u₀ :=
        ⟨C₀, eventually_ge_atTop (1 : ℝ) |>.mono fun r hr ↦ hC₀ r hr⟩
      have hu₁_cob : Filter.IsCoboundedUnder (· ≤ ·) atTop u₁ :=
        ⟨0, fun a ha ↦ by
          rw [Filter.eventually_map] at ha
          obtain ⟨r, hr, hra⟩ := ((eventually_ge_atTop (1 : ℝ)).and ha).exists
          have hnn : 0 ≤ u₁ r := by dsimp [u₁]; positivity
          exact hnn.trans hra⟩
      rw [cylinderUpperBeurlingDensity_def]
      refine le_of_forall_pos_le_add fun ε hε ↦ limsup_le_of_le hu₁_cob ?_
      have hlt : Filter.limsup u₀ atTop < 1 + ε / 2 := by
        rw [← cylinderUpperBeurlingDensity_def, hdens₀]; linarith
      have hev₁ : ∀ᶠ r : ℝ in atTop, u₀ r < 1 + ε / 2 := eventually_lt_of_limsup_lt hlt hu₀_bdd
      have hev₂ : ∀ᶠ r : ℝ in atTop, max 1 (2 / ε) < r := eventually_gt_atTop (max 1 (2 / ε))
      filter_upwards [hev₁, hev₂] with r hr1 hr2
      have hr1_ge : 1 < r := lt_of_le_of_lt (le_max_left _ _) hr2
      have hr_pos : 0 < r := by linarith
      have h2r : 2 / ε < r := lt_of_le_of_lt (le_max_right _ _) hr2
      have hinv : 1 / r < ε / 2 := by
        rw [div_lt_iff₀ hr_pos]; have := (div_lt_iff₀ hε).mp h2r; linarith
      have hle_u : u₁ r ≤ u₀ r + 1 / r := by
        dsimp [u₁, u₀]; rw [← add_div]; refine div_le_div_of_nonneg_right ?_ hr_pos.le
        exact_mod_cast hmax_le hr_pos
      linarith
    exact le_antisymm hle hge
  refine ⟨hZ₁_sep, hdens₁.trans (div_self Real.pi_ne_zero).symm, fun hint ↦ ?_⟩
  obtain ⟨_, M, hM⟩ := (isCylinderFockInterpolatingSet_def Real.pi 0 Z₁).mp hint
  let c : lp (fun _ : Z₁ ↦ ℂ) 2 := lp.single 2 ⟨1 / 2, mem_insert _ _⟩ 1
  obtain ⟨F, hFeq, _⟩ := (RKHS.isInterpolatingSet_iff.mp hM).2.2 c
  have hFz₀ : ∀ ζ ∈ Z₀, F ζ = 0 := fun ζ hζ ↦ by
    have hne : (⟨ζ, mem_insert_of_mem (1 / 2 : ℂ) hζ⟩ : Z₁) ≠ ⟨1 / 2, mem_insert _ _⟩ := by
      intro heq
      have hre := congrArg (fun x : Z₁ ↦ x.1.re) heq
      obtain ⟨k, hk⟩ := mem_vertStripLattice_iff.mp hζ
      simp [hk] at hre
    have hζ_eq := hFeq ⟨ζ, mem_insert_of_mem (1 / 2 : ℂ) hζ⟩
    have hc0 : (c : Z₁ → ℂ) ⟨ζ, mem_insert_of_mem (1 / 2 : ℂ) hζ⟩ = 0 := by
      rw [show (c : Z₁ → ℂ) = Pi.single ⟨1 / 2, mem_insert _ _⟩ 1 from lp.coeFn_single _ _ _]
      exact Pi.single_eq_of_ne hne 1
    rw [hc0] at hζ_eq
    exact (div_eq_zero_iff.mp hζ_eq).resolve_right (by
      rw [← cylinderFockKernel_def]
      exact Complex.ofReal_ne_zero.mpr (norm_cylinderFockKernel_pos ζ).ne')
  have hF0 := criticalLattice_eq_zero_of_eq_zero_on F hFz₀
  have hhalf := hFeq ⟨1 / 2, mem_insert _ _⟩
  have hc1 : (c : Z₁ → ℂ) ⟨1 / 2, mem_insert _ _⟩ = 1 := by simp [c]
  rw [hF0, RKHS.coe_zero, Pi.zero_apply, hc1, zero_div] at hhalf
  exact one_ne_zero hhalf.symm

/-! ### 3. Theta-Gabor Corollaries 1 & 2 (`L609`–`L626`, `L336`–`L338`, `L614`) -/

private lemma star_image_subset_cylinderStrip {Z : Set ℂ} (hZ : Z ⊆ cylinderStrip) :
    star '' Z ⊆ cylinderStrip := by
  rintro _ ⟨z, hz, rfl⟩
  exact mem_cylinderStrip_iff.mpr ⟨by simpa using (hZ hz).1, by simpa using (hZ hz).2⟩

private lemma reduceStrip_star_image_eq {Z : Set ℂ} (hZ : Z ⊆ cylinderStrip) :
    (fun z : ℂ ↦ reduceStrip (star z)) '' Z = star '' Z := by
  change (reduceStrip ∘ star) '' Z = star '' Z
  rw [Set.image_comp]; exact reduceStrip_image_star_of_subset hZ

private lemma isCylinderSeparated_star_image_iff {Z : Set ℂ} (hZ : Z ⊆ cylinderStrip) :
    IsCylinderSeparated (star '' Z) ↔ IsCylinderSeparated Z := by
  constructor
  · intro hs
    have h1 := hs.reduceStrip_star
    rw [reduceStrip_star_image_eq (star_image_subset_cylinderStrip hZ), Set.image_image] at h1
    simpa [star_star] using h1
  · intro hs
    have h1 := hs.reduceStrip_star
    rwa [reduceStrip_star_image_eq hZ] at h1

private lemma hasBoundedStripCounts_star_image_iff {Z : Set ℂ} :
    HasBoundedStripCounts (star '' Z) ↔ HasBoundedStripCounts Z := by
  rw [hasBoundedStripCounts_iff_finite_union_isCylinderSeparated,
    hasBoundedStripCounts_iff_finite_union_isCylinderSeparated]
  constructor
  · rintro ⟨n, S, hS, hU⟩
    refine ⟨n, fun i ↦ star '' S i, fun i ↦ ?_, ?_⟩
    · exact (isCylinderSeparated_star_image_iff ((isCylinderSeparated_def _).mp (hS i)).1).mpr
        (hS i)
    · rw [← Set.image_iUnion, ← hU, Set.image_image]; simp
  · rintro ⟨n, S, hS, hU⟩
    refine ⟨n, fun i ↦ star '' S i, fun i ↦ ?_, ?_⟩
    · exact (isCylinderSeparated_star_image_iff ((isCylinderSeparated_def _).mp (hS i)).1).mpr
        (hS i)
    · rw [← Set.image_iUnion, ← hU]

private lemma cylinderLowerBeurlingDensity_star_image {Z : Set ℂ} (hZ : Z ⊆ cylinderStrip) :
    cylinderLowerBeurlingDensity (star '' Z) = cylinderLowerBeurlingDensity Z := by
  rw [← reduceStrip_star_image_eq hZ]
  exact cylinderLowerBeurlingDensity_reduceStrip_star hZ

private lemma cylinderUpperBeurlingDensity_star_image {Z : Set ℂ} (hZ : Z ⊆ cylinderStrip) :
    cylinderUpperBeurlingDensity (star '' Z) = cylinderUpperBeurlingDensity Z := by
  rw [← reduceStrip_star_image_eq hZ]
  exact cylinderUpperBeurlingDensity_reduceStrip_star hZ

/-- **Corollary 1 (`L609`–`L620` of `arXiv:2412.21094v2`, sufficient half)**: for
`Z ⊆ cylinderStrip`, if `Z` is a finite union of cylindrically separated sets and contains a
cylindrically separated subset `Z' ⊆ Z` with `1 < D⁻(Z')`, then the theta-Gabor system
`thetaGaborFamily ν Z` is a Hilbert frame in `QuasiPeriodicL2 ν`. -/
theorem corollary1_thetaGabor_frame_sufficient (ν : ℝ) {Z : Set ℂ} (hZ : Z ⊆ cylinderStrip)
    (hUnion : ∃ (n : ℕ) (S : Fin n → Set ℂ), (∀ i, IsCylinderSeparated (S i)) ∧ Z = ⋃ i, S i)
    (hSub : ∃ Z' ⊆ Z, IsCylinderSeparated Z' ∧ 1 < cylinderLowerBeurlingDensity Z') :
    ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ (thetaGaborFamily ν Z) A B := by
  let instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  rw [isHilbertFrame_thetaGaborFamily_iff_rkhs ν Z]
  have hbdd : HasBoundedStripCounts (star '' Z) :=
    hasBoundedStripCounts_star_image_iff.mpr
      (hasBoundedStripCounts_iff_finite_union_isCylinderSeparated.mpr hUnion)
  obtain ⟨Z', hZ'_sub, hZ'_sep, hZ'_dens⟩ := hSub
  have hZ'_sub' : star '' Z' ⊆ star '' Z := Set.image_mono hZ'_sub
  have hZ'_sep' : IsCylinderSeparated (star '' Z') :=
    (isCylinderSeparated_star_image_iff (hZ'_sub.trans hZ)).mpr hZ'_sep
  have hZ'_dens' : Real.pi / Real.pi < cylinderLowerBeurlingDensity (star '' Z') := by
    rw [cylinderLowerBeurlingDensity_star_image (hZ'_sub.trans hZ), div_self Real.pi_ne_zero]
    exact hZ'_dens
  have hsamp := @mainSampling_sufficient Real.pi ν instPi (star '' Z)
    (hasBoundedStripCounts_iff_finite_union_isCylinderSeparated.mp hbdd)
    ⟨star '' Z', hZ'_sub', hZ'_sep', hZ'_dens'⟩
  exact ((@isCylinderFockSamplingSet_def Real.pi ν instPi (star '' Z)).mp hsamp).2

/-- **Corollary 1 (`L609`–`L620` of `arXiv:2412.21094v2`, sharp necessary half)**: for
`Z ⊆ cylinderStrip`, if `thetaGaborFamily ν Z` is a Hilbert frame in `QuasiPeriodicL2 ν`, then
`Z` can be expressed as a finite union of cylindrically separated sets and contains a
cylindrically separated subset `Z' ⊆ Z` with `1 ≤ D⁻(Z')` (and in particular `1 ≤ D⁻(Z)`). -/
theorem corollary1_thetaGabor_frame_necessary (ν : ℝ) {Z : Set ℂ} (hZ : Z ⊆ cylinderStrip)
    (hFrame : ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ (thetaGaborFamily ν Z) A B) :
    (∃ (n : ℕ) (S : Fin n → Set ℂ), (∀ i, IsCylinderSeparated (S i)) ∧ Z = ⋃ i, S i) ∧
    (∃ Z' ⊆ Z, IsCylinderSeparated Z' ∧ 1 ≤ cylinderLowerBeurlingDensity Z') ∧
    1 ≤ cylinderLowerBeurlingDensity Z := by
  let instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  rw [isHilbertFrame_thetaGaborFamily_iff_rkhs ν Z] at hFrame
  have hsamp : @IsCylinderFockSamplingSet Real.pi ν instPi (star '' Z) :=
    (@isCylinderFockSamplingSet_def Real.pi ν instPi (star '' Z)).mpr
      ⟨star_image_subset_cylinderStrip hZ, hFrame⟩
  obtain ⟨hUnion', ⟨W', hW'_sub, hW'_sep, hW'_dens⟩, hdens'⟩ :=
    @mainSampling_necessary Real.pi ν instPi (star '' Z) hsamp
  have hbddZ : HasBoundedStripCounts Z :=
    hasBoundedStripCounts_star_image_iff.mp
      (hasBoundedStripCounts_iff_finite_union_isCylinderSeparated.mpr hUnion')
  have hW'_strip : W' ⊆ cylinderStrip := hW'_sub.trans (star_image_subset_cylinderStrip hZ)
  have hZ'_sub : star '' W' ⊆ Z := by
    have h := Set.image_mono (f := (star : ℂ → ℂ)) hW'_sub
    rwa [Set.image_image, show (fun z : ℂ ↦ star (star z)) = id from funext star_star,
      Set.image_id] at h
  refine ⟨hasBoundedStripCounts_iff_finite_union_isCylinderSeparated.mp hbddZ,
    ⟨star '' W', hZ'_sub, (isCylinderSeparated_star_image_iff hW'_strip).mpr hW'_sep, ?_⟩, ?_⟩
  · rw [cylinderLowerBeurlingDensity_star_image hW'_strip]
    rwa [div_self Real.pi_ne_zero] at hW'_dens
  · rw [← cylinderLowerBeurlingDensity_star_image hZ]
    rwa [div_self Real.pi_ne_zero] at hdens'

/-- **Corollary 2 (`L622`–`L626` of `arXiv:2412.21094v2`, sufficient half)**: for
`Z ⊆ cylinderStrip`, if `Z` is cylindrically separated and `D⁺(Z) < 1`, then the theta-Gabor
system `thetaGaborFamily ν Z` is a Riesz sequence in `QuasiPeriodicL2 ν`. -/
theorem corollary2_thetaGabor_rieszSequence_sufficient (ν : ℝ) {Z : Set ℂ}
    (hsep : IsCylinderSeparated Z) (hdens : cylinderUpperBeurlingDensity Z < 1) :
    ∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ (thetaGaborFamily ν Z) A B := by
  let instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hZ : Z ⊆ cylinderStrip := ((isCylinderSeparated_def Z).mp hsep).1
  rw [isRieszSequence_thetaGaborFamily_iff_rkhs ν Z]
  have hint := @mainInterpolation_sufficient Real.pi ν instPi (star '' Z)
    ((isCylinderSeparated_star_image_iff hZ).mpr hsep)
    (by rw [cylinderUpperBeurlingDensity_star_image hZ, div_self Real.pi_ne_zero]; exact hdens)
  exact ((@isCylinderFockInterpolatingSet_def Real.pi ν instPi (star '' Z)).mp hint).2

/-- **Corollary 2 (`L622`–`L626` of `arXiv:2412.21094v2`, sharp necessary half)**: for
`Z ⊆ cylinderStrip`, if `thetaGaborFamily ν Z` is a Riesz sequence in `QuasiPeriodicL2 ν`, then
`Z` is cylindrically separated and satisfies `D⁺(Z) ≤ 1`. -/
theorem corollary2_thetaGabor_rieszSequence_necessary (ν : ℝ) {Z : Set ℂ} (hZ : Z ⊆ cylinderStrip)
    (hRiesz : ∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ (thetaGaborFamily ν Z) A B) :
    IsCylinderSeparated Z ∧ cylinderUpperBeurlingDensity Z ≤ 1 := by
  let instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  rw [isRieszSequence_thetaGaborFamily_iff_rkhs ν Z] at hRiesz
  have hint : @IsCylinderFockInterpolatingSet Real.pi ν instPi (star '' Z) :=
    (@isCylinderFockInterpolatingSet_def Real.pi ν instPi (star '' Z)).mpr
      ⟨star_image_subset_cylinderStrip hZ, hRiesz⟩
  obtain ⟨hsep', hdens'⟩ := @mainInterpolation_necessary Real.pi ν instPi (star '' Z) hint
  rw [isCylinderSeparated_star_image_iff hZ] at hsep'
  rw [cylinderUpperBeurlingDensity_star_image hZ, div_self Real.pi_ne_zero] at hdens'
  exact ⟨hsep', hdens'⟩

/-- Refutation of the strict supercriticality `↔` in Corollary 1 (`L609`–`L620`) at `ν = 0`,
`Z = vertStripLattice 0 1` (`thetaGaborFamily` is a Riesz basis hence a frame, yet `D⁻ = 1`). -/
theorem not_corollary1_strict_iff :
    ¬ (∀ (ν : ℝ) {Z : Set ℂ}, Z ⊆ cylinderStrip →
      (∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ (thetaGaborFamily ν Z) A B) →
      ∃ Z' ⊆ Z, IsCylinderSeparated Z' ∧ 1 < cylinderLowerBeurlingDensity Z') := by
  intro hall
  obtain ⟨A, B, hb⟩ := criticalLattice_isRieszBasis_thetaGabor
  have hsep := isCylinderSeparated_vertStripLattice le_rfl zero_lt_one zero_lt_one
  obtain ⟨Z', hsub, _, hlt⟩ := @hall 0 (vertStripLattice 0 1)
    (vertStripLattice_subset_cylinderStrip le_rfl zero_lt_one) ⟨A, B, hb.isHilbertFrame⟩
  have hmono := cylinderLowerBeurlingDensity_mono hsub hsep.hasBoundedStripCounts
  have hdens := cylinderLowerBeurlingDensity_vertStripLattice le_rfl zero_lt_one zero_lt_one
  rw [hdens] at hmono; linarith

/-- Refutation of the strict subcriticality `↔` in Corollary 2 (`L622`–`L626`) at `ν = 0`,
`Z = vertStripLattice 0 1`. -/
theorem not_corollary2_strict_iff :
    ¬ (∀ (ν : ℝ) {Z : Set ℂ}, Z ⊆ cylinderStrip →
      (∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ (thetaGaborFamily ν Z) A B) →
      cylinderUpperBeurlingDensity Z < 1) := by
  intro hall
  obtain ⟨A, B, hb⟩ := criticalLattice_isRieszBasis_thetaGabor
  have hlt := @hall 0 (vertStripLattice 0 1)
    (vertStripLattice_subset_cylinderStrip le_rfl zero_lt_one)
    ⟨A, B, (InnerProductSpace.isRieszBasis_iff.mp hb).1⟩
  have hdens := cylinderUpperBeurlingDensity_vertStripLattice le_rfl zero_lt_one zero_lt_one
  rw [hdens] at hlt; norm_num at hlt

/-- Refutation of the overview sign typo `D⁺(Z) > 1` (`L337` of `arXiv:2412.21094v2`) at
`Z = vertStripLattice 0 2`, where `thetaGaborFamily 0 Z` is a Riesz sequence yet `D⁺(Z) = 1/2`. -/
theorem not_overview_rieszSequence_gt_one :
    ∃ (Z : Set ℂ), Z ⊆ cylinderStrip ∧ IsCylinderSeparated Z ∧
      cylinderUpperBeurlingDensity Z = 1 / 2 ∧
      ∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ (thetaGaborFamily 0 Z) A B := by
  let Z : Set ℂ := vertStripLattice 0 2
  have hsep := isCylinderSeparated_vertStripLattice le_rfl zero_lt_one zero_lt_two
  have hdens : cylinderUpperBeurlingDensity Z = 1 / 2 := by
    simpa [Z] using cylinderUpperBeurlingDensity_vertStripLattice le_rfl zero_lt_one zero_lt_two
  exact ⟨Z, vertStripLattice_subset_cylinderStrip le_rfl zero_lt_one, hsep, hdens,
    corollary2_thetaGabor_rieszSequence_sufficient 0 hsep (by rw [hdens]; norm_num)⟩

/-- Refutation of the missing `2^{1/4}` amplitude factor in the Corollary 1 display (`L614` of
`arXiv:2412.21094v2`) at `ν = 0`, `z = 0`: `thetaGaborFamily 0 {(0 : ℂ)} ⟨0, rfl⟩` cannot agree
almost everywhere on `ℝ` with `t ↦ jacobiThetaChar 0 0 (-t) Complex.I`. -/
theorem not_corollary1_unweighted_theta_display :
    ¬ ((thetaGaborFamily 0 {(0 : ℂ)} ⟨0, rfl⟩ : ℝ → ℂ) =ᵐ[volume]
      fun t : ℝ ↦ jacobiThetaChar 0 0 (-t) Complex.I) := by
  intro heq
  have hcoe := coeFn_thetaGaborFamily 0 {(0 : ℂ)} ⟨0, rfl⟩
  have hae0 : (thetaGaborFamily 0 {(0 : ℂ)} ⟨0, rfl⟩ : ℝ → ℂ) =ᵐ[volume] 0 := by
    filter_upwards [heq, hcoe] with t ht1 ht2
    have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) :=
      Real.one_lt_rpow one_lt_two (by norm_num)
    have hcoef_ne : (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) - 1 ≠ 0 := by
      intro hc
      have hre := congrArg Complex.re hc
      simp only [sub_re, ofReal_re, one_re, zero_re] at hre
      linarith
    have ht2' : (thetaGaborFamily 0 {(0 : ℂ)} ⟨0, rfl⟩ : ℝ → ℂ) t =
        (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * jacobiThetaChar 0 0 (-t) Complex.I := by
      simpa only [zero_im, zero_re, sub_zero, ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
        mul_one] using ht2
    have hmul : ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) - 1) * jacobiThetaChar 0 0 (-t) Complex.I =
        0 := by
      calc ((((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) - 1) * jacobiThetaChar 0 0 (-t) Complex.I
          = (((2 : ℝ) ^ (1 / 4 : ℝ) : ℝ) : ℂ) * jacobiThetaChar 0 0 (-t) Complex.I -
              jacobiThetaChar 0 0 (-t) Complex.I := by ring
        _ = (thetaGaborFamily 0 {(0 : ℂ)} ⟨0, rfl⟩ : ℝ → ℂ) t -
              (thetaGaborFamily 0 {(0 : ℂ)} ⟨0, rfl⟩ : ℝ → ℂ) t := by rw [← ht2', ← ht1]
        _ = 0 := sub_self _
    have hj0 := (mul_eq_zero.mp hmul).resolve_left hcoef_ne
    exact ht1.trans hj0
  have hfam0 : thetaGaborFamily 0 {(0 : ℂ)} ⟨0, rfl⟩ = 0 := by
    refine QuasiPeriodicL2.ext_ae_Ico ?_
    have hzero_ae : ((0 : QuasiPeriodicL2 0) : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ico (0 : ℝ) 1)]
        (0 : ℝ → ℂ) := by
      refine (coeFn_coe_Ico (0 : QuasiPeriodicL2 0)).trans ?_
      rw [toIcoLp_zero]; exact Lp.coeFn_zero _ _ _
    filter_upwards [ae_restrict_of_ae hae0, hzero_ae] with t ht0 hzero
    exact ht0.trans hzero.symm
  let instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  let f : QuasiPeriodicL2 0 :=
    (@cylinderBargmannPi 0).symm (@cylinderFockKernel Real.pi 0 instPi 0)
  have hnorm := @norm_inner_thetaGaborFamily_eq 0 {(0 : ℂ)} ⟨0, rfl⟩ f
  rw [hfam0, inner_zero_left, norm_zero, show (⟨0, rfl⟩ : ({0} : Set ℂ)).1 = 0 from rfl,
    star_zero, (@cylinderBargmannPi 0).apply_symm_apply, norm_zero, zero_pow two_ne_zero, mul_zero,
    Real.exp_zero, mul_one, ← @inner_cylinderFockKernel_left Real.pi 0 instPi 0
      (@cylinderFockKernel Real.pi 0 instPi 0),
    inner_self_eq_norm_sq_to_K] at hnorm
  have hzero : @cylinderFockKernel Real.pi 0 instPi 0 = 0 := by simpa using hnorm.symm
  exact (@norm_cylinderFockKernel_pos Real.pi 0 instPi 0).ne' (norm_eq_zero.mpr hzero)

/-! ### 4. Intended-Domain Non-Vacuity Witnesses -/

/-- Supercritical intended-domain witness for arbitrary `α > 0`: the vertical lattice
`vertStripLattice 0 (π / (2 * α))` is cylindrically separated, has lower Beurling density
`2 * α / π > α / π`, and is a sampling set for `CylinderFockSpace α ν`. -/
theorem witness_supercritical_sampling {α ν : ℝ} [hα : Fact (0 < α)] :
    let Z : Set ℂ := vertStripLattice 0 (Real.pi / (2 * α))
    IsCylinderSeparated Z ∧
      α / Real.pi < cylinderLowerBeurlingDensity Z ∧
      IsCylinderFockSamplingSet α ν Z := by
  have hpos : 0 < α := hα.out
  have hβ : 0 < Real.pi / (2 * α) := div_pos Real.pi_pos (by positivity)
  have hsep := isCylinderSeparated_vertStripLattice le_rfl zero_lt_one hβ
  have hdens : cylinderLowerBeurlingDensity (vertStripLattice 0 (Real.pi / (2 * α))) =
      2 * α / Real.pi := by
    rw [cylinderLowerBeurlingDensity_vertStripLattice le_rfl zero_lt_one hβ, inv_div]
  have hgt :
      α / Real.pi < cylinderLowerBeurlingDensity (vertStripLattice 0 (Real.pi / (2 * α))) := by
    rw [hdens]; exact div_lt_div_of_pos_right (by linarith) Real.pi_pos
  exact ⟨hsep, hgt, IsCylinderFockSamplingSet.of_lowerBeurlingDensity_gt hsep hgt⟩

/-- Subcritical intended-domain witness for arbitrary `α > 0`: the vertical lattice
`vertStripLattice 0 (2 * π / α)` is cylindrically separated, has upper Beurling density
`α / (2 * π) < α / π`, and is an interpolating set for `CylinderFockSpace α ν`. -/
theorem witness_subcritical_interpolating {α ν : ℝ} [hα : Fact (0 < α)] :
    let Z : Set ℂ := vertStripLattice 0 (2 * Real.pi / α)
    IsCylinderSeparated Z ∧
      cylinderUpperBeurlingDensity Z < α / Real.pi ∧
      IsCylinderFockInterpolatingSet α ν Z := by
  have hpos : 0 < α := hα.out
  have hβ : 0 < 2 * Real.pi / α := div_pos (by positivity) hpos
  have hsep := isCylinderSeparated_vertStripLattice le_rfl zero_lt_one hβ
  have hdens : cylinderUpperBeurlingDensity (vertStripLattice 0 (2 * Real.pi / α)) =
      α / (2 * Real.pi) := by
    rw [cylinderUpperBeurlingDensity_vertStripLattice le_rfl zero_lt_one hβ, inv_div]
  have hlt : cylinderUpperBeurlingDensity (vertStripLattice 0 (2 * Real.pi / α)) < α / Real.pi := by
    rw [hdens, show α / (2 * Real.pi) = (1 / 2) * (α / Real.pi) by ring]
    linarith [div_pos hpos Real.pi_pos]
  exact ⟨hsep, hlt, IsCylinderFockInterpolatingSet.of_upperBeurlingDensity_lt hsep hlt⟩

/-- Joint intended-domain witness at `α = π`, `ν = 0`:
1. `vertStripLattice 0 (1 / 2)` gives a strict sampling set (`D⁻ = 2`) and theta-Gabor frame;
2. `vertStripLattice 0 2` gives a strict interpolating set (`D⁺ = 1/2`) and theta-Gabor Riesz
   sequence;
3. `vertStripLattice 0 1` gives a critical Riesz basis (`D⁻ = D⁺ = 1`) that is simultaneously
   sampling and interpolating. -/
theorem witness_pi_thetaGabor_dichotomy :
    (IsCylinderSeparated (vertStripLattice 0 (1 / 2)) ∧
      cylinderLowerBeurlingDensity (vertStripLattice 0 (1 / 2)) = 2 ∧
      (∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
        (thetaGaborFamily 0 (vertStripLattice 0 (1 / 2))) A B)) ∧
    (IsCylinderSeparated (vertStripLattice 0 2) ∧
      cylinderUpperBeurlingDensity (vertStripLattice 0 2) = 1 / 2 ∧
      (∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ
        (thetaGaborFamily 0 (vertStripLattice 0 2)) A B)) ∧
    (IsCylinderSeparated (vertStripLattice 0 1) ∧
      cylinderLowerBeurlingDensity (vertStripLattice 0 1) = 1 ∧
      cylinderUpperBeurlingDensity (vertStripLattice 0 1) = 1 ∧
      @IsCylinderFockSamplingSet Real.pi 0 ⟨Real.pi_pos⟩ (vertStripLattice 0 1) ∧
      @IsCylinderFockInterpolatingSet Real.pi 0 ⟨Real.pi_pos⟩ (vertStripLattice 0 1) ∧
      ∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ
        (thetaGaborFamily 0 (vertStripLattice 0 1)) A B) := by
  have hsep_half := isCylinderSeparated_vertStripLattice le_rfl zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hdens_half : cylinderLowerBeurlingDensity (vertStripLattice 0 (1 / 2)) = 2 := by
    simpa using cylinderLowerBeurlingDensity_vertStripLattice le_rfl zero_lt_one
      (by norm_num : (0 : ℝ) < 1 / 2)
  have hframe_half : ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame ℂ
      (thetaGaborFamily 0 (vertStripLattice 0 (1 / 2))) A B :=
    corollary1_thetaGabor_frame_sufficient 0
      (vertStripLattice_subset_cylinderStrip le_rfl zero_lt_one)
      ⟨1, fun _ ↦ vertStripLattice 0 (1 / 2), fun _ ↦ hsep_half, (Set.iUnion_const _).symm⟩
      ⟨vertStripLattice 0 (1 / 2), subset_rfl, hsep_half, by rw [hdens_half]; norm_num⟩
  have hsep_two := isCylinderSeparated_vertStripLattice le_rfl zero_lt_one zero_lt_two
  have hdens_two : cylinderUpperBeurlingDensity (vertStripLattice 0 2) = 1 / 2 := by
    simpa using cylinderUpperBeurlingDensity_vertStripLattice le_rfl zero_lt_one zero_lt_two
  have hriesz_two : ∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ
      (thetaGaborFamily 0 (vertStripLattice 0 2)) A B :=
    corollary2_thetaGabor_rieszSequence_sufficient 0 hsep_two (by rw [hdens_two]; norm_num)
  refine ⟨⟨hsep_half, hdens_half, hframe_half⟩, ⟨hsep_two, hdens_two, hriesz_two⟩,
    critical_lattice_isCylinderFockSamplingSet.1,
    critical_lattice_isCylinderFockSamplingSet.2.1,
    by simpa using cylinderUpperBeurlingDensity_vertStripLattice le_rfl zero_lt_one zero_lt_one,
    critical_lattice_isCylinderFockSamplingSet.2.2,
    criticalLattice_isCylinderFockInterpolatingSet,
    criticalLattice_isRieszBasis_thetaGabor⟩

end Papers.arxiv_2412_21094
