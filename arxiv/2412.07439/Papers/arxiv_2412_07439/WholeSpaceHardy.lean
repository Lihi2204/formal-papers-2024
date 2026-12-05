module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rama Rawat, Haripada Roy, "Fractional
   Hardy's inequality for half-spaces in the Heisenberg group", arXiv:2412.07439,
   https://arxiv.org/abs/2412.07439, DOI: https://doi.org/10.1016/j.jmaa.2025.129674. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_07439.WholeSpaceExterior

/-!
# Whole-Space Fractional Hardy Inequalities on $\mathbb{H}^n$

Formalizes the whole-space fractional Hardy inequalities on the Heisenberg group $\mathbb{H}^n$
(`HeisenbergGroupN n`) from the exterior cylinder estimates of `WholeSpaceExterior` (re-exporting
`WholeSpaceDecomposition` and `WholeSpaceExterior`):

- the complement of the vertical center axis (`horizAxisCompl`) and extended-division guard
  identity (`lintegral_wholeSpaceHardy_eq_ediv`),
- the whole-space fractional Hardy inequality in the subcritical regime ($s p + \alpha < Q - 2$,
  `fractional_hardy_wholeSpace_subcritical`),
- the whole-space fractional Hardy inequality in the supercritical regime ($s p + \alpha > Q - 2$,
  `fractional_hardy_wholeSpace_supercritical` on $C_c(\mathbb{H}^n \setminus \{z = 0\})$ and the
  ambient corollary `fractional_hardy_wholeSpace_supercritical_of_tsupport`),
- real-valued Bochner integral corollaries under finite horizontal-singular Gagliardo energy
  (`fractional_hardy_wholeSpace_subcritical_integral` and
  `fractional_hardy_wholeSpace_supercritical_integral`), and
- concrete non-vacuity witnesses showing that both regimes admit non-zero compactly supported test
  functions with strictly positive finite Hardy integral and finite horizontal-singular Gagliardo
  energy (`exists_intended_witness_wholeSpace_subcritical` and
  `exists_intended_witness_wholeSpace_supercritical`).

## Main declarations

- `Papers.arxiv_2412_07439.horizAxisCompl`,
  `Papers.arxiv_2412_07439.lintegral_wholeSpaceHardy_eq_ediv`
- `Papers.arxiv_2412_07439.fractional_hardy_wholeSpace_subcritical`,
  `Papers.arxiv_2412_07439.fractional_hardy_wholeSpace_subcritical_integral`
- `Papers.arxiv_2412_07439.fractional_hardy_wholeSpace_supercritical`,
  `Papers.arxiv_2412_07439.fractional_hardy_wholeSpace_supercritical_of_tsupport`,
  `Papers.arxiv_2412_07439.fractional_hardy_wholeSpace_supercritical_integral`
- `Papers.arxiv_2412_07439.exists_intended_witness_wholeSpace_subcritical`,
  `Papers.arxiv_2412_07439.exists_intended_witness_wholeSpace_supercritical`

## Source correspondence

- `main.tex` (`arXiv:2412.07439`):
  - Section 1 (`\label{thm 1.2}`, lines 247–251) & Section 3 (lines 650–660):
    `Papers.arxiv_2412_07439.fractional_hardy_wholeSpace_subcritical`,
    `Papers.arxiv_2412_07439.fractional_hardy_wholeSpace_supercritical`,
    `Papers.arxiv_2412_07439.fractional_hardy_wholeSpace_supercritical_of_tsupport`.

## Formalization Notes

None in the whole-space theorem statements; see `WholeSpaceExterior.lean`, `WholeSpaceErratum.lean`,
and `README.md` (`## Formalization Notes`) for the repaired inner domain $B_z(0, r)^c$ in the
supercritical exterior cylinder estimate used to deduce
`fractional_hardy_wholeSpace_supercritical`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped CompactlySupported ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_07439

open HeisenbergGroupN

/-! ### 1. Whole-Space Fractional Hardy Inequalities and Bochner Corollaries -/

section WholeSpaceHardy
variable {n : ℕ}

/-- Complement of the vertical center axis $\{\xi \in \mathbb{H}^n : z \ne 0\}$. -/
def horizAxisCompl (n : ℕ) : Set (HeisenbergGroupN n) := {ξ | horizProj ξ ≠ 0}

/-- Definitional unfolding of `horizAxisCompl`. -/
theorem horizAxisCompl_def (n : ℕ) :
    horizAxisCompl n = {ξ : HeisenbergGroupN n | horizProj ξ ≠ 0} := by rfl

@[simp, grind =] theorem mem_horizAxisCompl_iff {ξ : HeisenbergGroupN n} :
    ξ ∈ horizAxisCompl n ↔ horizProj ξ ≠ 0 := by rfl

/-- `horizAxisCompl n` is an open subset of `HeisenbergGroupN n`. -/
theorem isOpen_horizAxisCompl : IsOpen (horizAxisCompl n) :=
  (isClosed_singleton (x := (0 : HorizSpace n))).preimage continuous_horizProj |>.isOpen_compl

/-- **Extended-division guard identity** for the whole-space Hardy integrand: for $n \ge 1$, the
`ℝ`-division inside `ENNReal.ofReal` agrees with extended-real division in `ℝ≥0∞` because
$\{z = 0\}$ has zero Haar volume. -/
theorem lintegral_wholeSpaceHardy_eq_ediv [NeZero n] (p s α : ℝ)
    (f : HeisenbergGroupN n → ℝ) :
    ∫⁻ ξ, ENNReal.ofReal (|f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α)) =
      ∫⁻ ξ, ENNReal.ofReal (|f ξ| ^ p) /
        (ENNReal.ofReal (koranyiNorm ξ ^ (s * p)) * ENNReal.ofReal (‖horizProj ξ‖ ^ α)) := by
  refine lintegral_congr_ae ?_
  have hae : ∀ᵐ ξ : HeisenbergGroupN n, horizProj ξ ≠ 0 := by
    rw [ae_iff, show {ξ : HeisenbergGroupN n | ¬horizProj ξ ≠ 0} = {ξ | horizProj ξ = 0} by
      ext; simp]
    exact volume_horizProj_eq_zero 0
  filter_upwards [hae] with ξ hne
  have hz : 0 < ‖horizProj ξ‖ := norm_pos_iff.mpr hne
  have hd : 0 < koranyiNorm ξ := hz.trans_le (norm_horizProj_le_koranyiNorm ξ)
  have h1 : 0 < koranyiNorm ξ ^ (s * p) := Real.rpow_pos_of_pos hd _
  have h2 : 0 < ‖horizProj ξ‖ ^ α := Real.rpow_pos_of_pos hz α
  rw [ENNReal.ofReal_div_of_pos (mul_pos h1 h2), ENNReal.ofReal_mul h1.le]

/-- **Whole-space fractional Hardy inequality (subcritical regime $s p + \alpha < Q - 2$)**: for
$n \ge 1$, $p \ge 1$, $s \in (0, 1)$, $\alpha \ge 0$ with $s p + \alpha < Q - 2$, there exists
$C > 0$ depending only on $n, p, s, \alpha$ such that for all $f \in C_c(\mathbb{H}^n)$,
$\int_{\mathbb{H}^n} |f(\xi)|^p (d(\xi)^{sp} \|z\|^\alpha)^{-1} \, d\xi \le
C \mathcal{E}_{\mathbb{H}^n}(f)$. -/
theorem fractional_hardy_wholeSpace_subcritical [NeZero n] {p s α : ℝ}
    (hp : 1 ≤ p) (hs : s ∈ Set.Ioo 0 1) (hα : 0 ≤ α)
    (hsub : s * p + α < (homDimNat n : ℝ) - 2) :
    ∃ C > 0, ∀ f : C_c(HeisenbergGroupN n, ℝ),
      ∫⁻ ξ, ENNReal.ofReal (|f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α)) ≤
        ENNReal.ofReal C * horizGagliardoEnergy Set.univ p s α f := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hsp_nn : 0 ≤ s * p := mul_nonneg hs.1.le hp_pos.le
  obtain ⟨C, hC, h31⟩ := lemma_3_1 (n := n) hp hs hα hsub
  refine ⟨C, hC, fun f ↦ ?_⟩
  let g : HeisenbergGroupN n → ℝ≥0∞ :=
    fun ξ ↦ ENNReal.ofReal (|f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α))
  let S : ℕ → Set (HeisenbergGroupN n) := fun k ↦ (horizCylinder 0 (((k : ℝ) + 1)⁻¹))ᶜ
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦ (measurableSet_horizCylinder 0 _).compl
  have hS_mono : Monotone S := fun i j hij ξ hξ ↦ by
    simp only [S, Set.mem_compl_iff, mem_horizCylinder_iff, sub_zero, not_lt] at *
    have hinv : ((j : ℝ) + 1)⁻¹ ≤ ((i : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
    exact hinv.trans hξ
  have hS_union : (⋃ k : ℕ, S k) = horizAxisCompl n := by
    ext ξ; simp only [S, Set.mem_iUnion, Set.mem_compl_iff, mem_horizCylinder_iff, sub_zero,
      not_lt, mem_horizAxisCompl_iff]
    refine ⟨fun ⟨k, hk⟩ hz ↦ ?_, fun hne ↦ ?_⟩
    · rw [hz, norm_zero] at hk; exact not_lt_of_ge hk (inv_pos.mpr (by positivity))
    · obtain ⟨k, hk⟩ := exists_nat_gt ‖horizProj ξ‖⁻¹
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      exact ⟨k, (inv_le_comm₀ (norm_pos_iff.mpr hne) hpos).mp (by linarith)⟩
  have hnull : volume (Set.univ \ horizAxisCompl n) = 0 := by
    have heq : Set.univ \ horizAxisCompl n = {ξ : HeisenbergGroupN n | horizProj ξ = 0} := by
      ext ξ; simp [horizAxisCompl_def]
    rw [heq]; exact volume_horizProj_eq_zero 0
  have hae : horizAxisCompl n =ᵐ[volume] (Set.univ : Set (HeisenbergGroupN n)) :=
    (ae_subset.mpr (by rw [sdiff_univ, measure_empty])).antisymm (ae_subset.mpr hnull)
  rw [← Measure.restrict_univ (μ := volume), ← setLIntegral_congr hae, ← hS_union,
    setLIntegral_iUnion_of_directed g hS_mono.directed_le]
  refine iSup_le fun k ↦ ?_
  have hrk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
  have hpt : ∀ ξ ∈ S k, g ξ ≤ ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) := by
    intro ξ hξ
    have hz_pos : 0 < ‖horizProj ξ‖ := lt_of_lt_of_le hrk <| by
      simpa only [S, Set.mem_compl_iff, mem_horizCylinder_iff, sub_zero, not_lt] using hξ
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_add hz_pos]
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) p)
      (mul_pos (Real.rpow_pos_of_pos hz_pos _) (Real.rpow_pos_of_pos hz_pos _))
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hz_pos.le (norm_horizProj_le_koranyiNorm ξ) hsp_nn)
        (Real.rpow_nonneg hz_pos.le α))
  exact (setLIntegral_mono' (hS_meas k) hpt).trans <| (h31 hrk f).trans <|
    mul_le_mul_right (horizGagliardoEnergy_mono_set (Set.subset_univ _) p s α f) _

/-- **Whole-space fractional Hardy inequality (supercritical regime $s p + \alpha > Q - 2$)**: for
$n \ge 1$, $p \ge 1$, $s \in (0, 1)$, $\alpha \ge 0$ with $s p + \alpha > Q - 2$, there exists
$C > 0$ depending only on $n, p, s, \alpha$ such that for all
$f \in C_c(\mathbb{H}^n \setminus \{z = 0\})$,
$\int_{\mathbb{H}^n} |f(\xi)|^p (d(\xi)^{sp} \|z\|^\alpha)^{-1} \, d\xi \le
C \mathcal{E}_{\mathbb{H}^n}(f)$. -/
theorem fractional_hardy_wholeSpace_supercritical [NeZero n] {p s α : ℝ}
    (hp : 1 ≤ p) (hs : s ∈ Set.Ioo 0 1) (hα : 0 ≤ α)
    (hsup : (homDimNat n : ℝ) - 2 < s * p + α) :
    ∃ C > 0, ∀ f : C_c(↥(horizAxisCompl n), ℝ),
      ∫⁻ ξ, ENNReal.ofReal
          (|extendZero f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α)) ≤
        ENNReal.ofReal C * horizGagliardoEnergy Set.univ p s α (extendZero f) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hsp_nn : 0 ≤ s * p := mul_nonneg hs.1.le hp_pos.le
  obtain ⟨C, hC, m, h32⟩ := lemma_3_2 (n := n) hp hs hα hsup
  refine ⟨C, hC, fun f ↦ ?_⟩
  let F : C_c(HeisenbergGroupN n, ℝ) := extendZeroCc isOpen_horizAxisCompl f
  have hK_cpt : IsCompact (tsupport (extendZero f)) := hasCompactSupport_extendZero f
  have hK_sub : tsupport (extendZero f) ⊆ horizAxisCompl n := tsupport_extendZero_subset f
  by_cases hKne : (tsupport (extendZero f)).Nonempty
  · obtain ⟨ξmin, hξmin, hmin⟩ := hK_cpt.exists_isMinOn hKne continuous_horizProj.norm.continuousOn
    have hδ_pos : 0 < ‖horizProj ξmin‖ := norm_pos_iff.mpr (hK_sub hξmin)
    let r : ℝ := ‖horizProj ξmin‖ / (2 ^ (m + 1))
    have hr : 0 < r := by positivity
    have h2mr_lt : 2 ^ m * r < ‖horizProj ξmin‖ := by
      dsimp only [r]; rw [pow_succ]
      have h2m : (0 : ℝ) < 2 ^ m := by positivity
      have : 2 ^ m * (‖horizProj ξmin‖ / (2 ^ m * 2)) = ‖horizProj ξmin‖ / 2 := by field_simp
      linarith
    have hvanish_B : ∀ ξ ∈ horizCylinder (0 : HorizSpace n) (2 ^ m * r), extendZero f ξ = 0 := by
      intro ξ hξ; apply image_eq_zero_of_notMem_tsupport; intro hmem
      have hge : ‖horizProj ξmin‖ ≤ ‖horizProj ξ‖ := hmin hmem
      have hlt : ‖horizProj ξ‖ < 2 ^ m * r := by
        simpa only [mem_horizCylinder_iff, sub_zero] using hξ
      linarith
    let Bc : Set (HeisenbergGroupN n) := (horizCylinder 0 (2 ^ m * r))ᶜ
    have hBc_meas : MeasurableSet Bc := (measurableSet_horizCylinder 0 _).compl
    have hLHS_eq : (∫⁻ ξ, ENNReal.ofReal
        (|extendZero f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α))) =
        ∫⁻ ξ in Bc, ENNReal.ofReal
          (|extendZero f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α)) := by
      rw [← lintegral_add_compl _ (measurableSet_horizCylinder 0 (2 ^ m * r))]
      have hzero : (∫⁻ ξ in horizCylinder 0 (2 ^ m * r), ENNReal.ofReal
          (|extendZero f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α))) = 0 := by
        rw [setLIntegral_congr_fun (measurableSet_horizCylinder 0 _)
          (g := fun _ ↦ (0 : ℝ≥0∞)) fun ξ hξ ↦ by
            simp [hvanish_B ξ hξ, Real.zero_rpow hp_pos.ne'], lintegral_zero]
      rw [hzero, zero_add]
    have hA_zero : (∫⁻ ξ in horizCylinder 0 (2 ^ m * r) \ horizCylinder 0 r,
        ENNReal.ofReal (|F ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α))) = 0 := by
      rw [setLIntegral_congr_fun ((measurableSet_horizCylinder 0 _).diff
          (measurableSet_horizCylinder 0 _)) (g := fun _ ↦ (0 : ℝ≥0∞)) fun ξ hξ ↦ by
        simp [F, hvanish_B ξ hξ.1, Real.zero_rpow hp_pos.ne'], lintegral_zero]
    have hpt : ∀ ξ ∈ Bc, ENNReal.ofReal
        (|extendZero f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α)) ≤
        ENNReal.ofReal (|F ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) := by
      intro ξ hξ
      have hge : 2 ^ m * r ≤ ‖horizProj ξ‖ := by
        simpa only [Bc, Set.mem_compl_iff, mem_horizCylinder_iff, sub_zero, not_lt] using hξ
      have hz_pos : 0 < ‖horizProj ξ‖ := (by positivity : (0 : ℝ) < 2 ^ m * r).trans_le hge
      refine ENNReal.ofReal_le_ofReal ?_
      rw [coe_extendZeroCc, Real.rpow_add hz_pos]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) p)
        (mul_pos (Real.rpow_pos_of_pos hz_pos _) (Real.rpow_pos_of_pos hz_pos _))
        (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hz_pos.le (norm_horizProj_le_koranyiNorm ξ) hsp_nn)
          (Real.rpow_nonneg hz_pos.le α))
    rw [hLHS_eq]
    calc ∫⁻ ξ in Bc, ENNReal.ofReal
          (|extendZero f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α))
        ≤ ∫⁻ ξ in Bc, ENNReal.ofReal (|F ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) :=
          setLIntegral_mono' hBc_meas hpt
      _ ≤ ENNReal.ofReal C * (horizGagliardoEnergy (horizCylinder 0 r)ᶜ p s α F + 0) :=
          hA_zero ▸ h32 hr F
      _ = ENNReal.ofReal C * horizGagliardoEnergy (horizCylinder 0 r)ᶜ p s α (extendZero f) := by
          rw [add_zero, coe_extendZeroCc]
      _ ≤ ENNReal.ofReal C * horizGagliardoEnergy Set.univ p s α (extendZero f) :=
          mul_le_mul_right (horizGagliardoEnergy_mono_set (Set.subset_univ _) p s α _) _
  · have hzero : ∀ ξ : HeisenbergGroupN n, extendZero f ξ = 0 := fun ξ ↦
      image_eq_zero_of_notMem_tsupport (by rw [Set.not_nonempty_iff_eq_empty.mp hKne]; simp)
    simp [hzero, Real.zero_rpow hp_pos.ne']

private noncomputable def restrictToHorizAxisCompl (f : C_c(HeisenbergGroupN n, ℝ))
    (hf : tsupport f ⊆ horizAxisCompl n) : C_c(↥(horizAxisCompl n), ℝ) :=
  ⟨⟨fun x ↦ f x.1, f.continuous.comp continuous_subtype_val⟩, by
    have hK : IsCompact (Subtype.val ⁻¹' tsupport f : Set ↥(horizAxisCompl n)) :=
      (isOpen_horizAxisCompl.isOpenEmbedding_subtypeVal.toIsInducing.isCompact_preimage_iff
        (by rw [Subtype.range_coe_subtype]; exact hf)).mpr f.hasCompactSupport.isCompact
    exact HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ subset_tsupport f hx⟩

/-- Ambient `C_c(HeisenbergGroupN n, ℝ)` formulation of the supercritical whole-space fractional
Hardy inequality for functions whose topological support avoids `{ξ | horizProj ξ = 0}`. -/
theorem fractional_hardy_wholeSpace_supercritical_of_tsupport [NeZero n] {p s α : ℝ}
    (hp : 1 ≤ p) (hs : s ∈ Set.Ioo 0 1) (hα : 0 ≤ α)
    (hsup : (homDimNat n : ℝ) - 2 < s * p + α) :
    ∃ C > 0, ∀ f : C_c(HeisenbergGroupN n, ℝ), tsupport f ⊆ horizAxisCompl n →
      ∫⁻ ξ, ENNReal.ofReal (|f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α)) ≤
        ENNReal.ofReal C * horizGagliardoEnergy Set.univ p s α f := by
  obtain ⟨C, hC, h⟩ := fractional_hardy_wholeSpace_supercritical (n := n) hp hs hα hsup
  refine ⟨C, hC, fun f hf ↦ ?_⟩
  let g := restrictToHorizAxisCompl f hf
  have hext : extendZero g = f := by
    ext ξ; by_cases hξ : ξ ∈ horizAxisCompl n
    · exact extendZero_coe g ⟨ξ, hξ⟩
    · rw [extendZero_of_notMem g hξ]
      exact (image_eq_zero_of_notMem_tsupport fun hmem ↦ hξ (hf hmem)).symm
  simpa only [hext] using h g

private lemma bochner_wholeSpaceHardy_of_lintegral {p s α C : ℝ}
    (hC : 0 < C) {f : HeisenbergGroupN n → ℝ} (hf : Continuous f)
    (hE : horizGagliardoEnergy Set.univ p s α f < ⊤)
    (hineq : ∫⁻ ξ, ENNReal.ofReal
        (|f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α)) ≤
        ENNReal.ofReal C * horizGagliardoEnergy Set.univ p s α f) :
    Integrable (fun ξ ↦ |f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α)) ∧
      ∫ ξ, |f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α) ≤
        C * (horizGagliardoEnergy Set.univ p s α f).toReal := by
  let g : HeisenbergGroupN n → ℝ :=
    fun ξ ↦ |f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α)
  have hg_nn : ∀ ξ, 0 ≤ g ξ := fun ξ ↦ div_nonneg (Real.rpow_nonneg (abs_nonneg _) p)
    (mul_nonneg (Real.rpow_nonneg (koranyiNorm_nonneg ξ) _) (Real.rpow_nonneg (norm_nonneg _) α))
  have hkn_meas : Measurable (koranyiNorm (n := n)) := by
    rw [show (koranyiNorm : HeisenbergGroupN n → ℝ) = fun η ↦ dist 1 η by ext; simp]
    exact (continuous_const.dist continuous_id).measurable
  have hg_meas : Measurable g :=
    ((continuous_abs.measurable.comp hf.measurable).pow_const p).div
      ((hkn_meas.pow_const (s * p)).mul (measurable_horizProj.norm.pow_const α))
  have hg_lt : ∫⁻ ξ, ENNReal.ofReal (g ξ) < ⊤ :=
    hineq.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE)
  have hint : Integrable g := ⟨hg_meas.aestronglyMeasurable, by
    rw [HasFiniteIntegral]
    have heq : (fun ξ ↦ ‖g ξ‖ₑ) = fun ξ ↦ ENNReal.ofReal (g ξ) := by
      ext ξ; rw [Real.eNorm_eq_ofReal (hg_nn ξ)]
    rwa [heq]⟩
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg_nn)
    hg_meas.aestronglyMeasurable]
  calc (∫⁻ ξ, ENNReal.ofReal (g ξ)).toReal
      ≤ (ENNReal.ofReal C * horizGagliardoEnergy Set.univ p s α f).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE.ne) hineq
    _ = C * (horizGagliardoEnergy Set.univ p s α f).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le]

/-- Real-valued Bochner integral form of the subcritical whole-space fractional Hardy inequality
under finite horizontal-singular Gagliardo energy. -/
theorem fractional_hardy_wholeSpace_subcritical_integral [NeZero n] {p s α : ℝ}
    (hp : 1 ≤ p) (hs : s ∈ Set.Ioo 0 1) (hα : 0 ≤ α)
    (hsub : s * p + α < (homDimNat n : ℝ) - 2) :
    ∃ C > 0, ∀ f : C_c(HeisenbergGroupN n, ℝ),
      horizGagliardoEnergy Set.univ p s α f < ⊤ →
      Integrable (fun ξ ↦ |f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α)) ∧
        ∫ ξ, |f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α) ≤
          C * (horizGagliardoEnergy Set.univ p s α f).toReal := by
  obtain ⟨C, hC, h⟩ := fractional_hardy_wholeSpace_subcritical (n := n) hp hs hα hsub
  exact ⟨C, hC, fun f hE ↦ bochner_wholeSpaceHardy_of_lintegral hC f.continuous hE (h f)⟩

/-- Real-valued Bochner integral form of the supercritical whole-space fractional Hardy inequality
under finite horizontal-singular Gagliardo energy. -/
theorem fractional_hardy_wholeSpace_supercritical_integral [NeZero n] {p s α : ℝ}
    (hp : 1 ≤ p) (hs : s ∈ Set.Ioo 0 1) (hα : 0 ≤ α)
    (hsup : (homDimNat n : ℝ) - 2 < s * p + α) :
    ∃ C > 0, ∀ f : C_c(↥(horizAxisCompl n), ℝ),
      horizGagliardoEnergy Set.univ p s α (extendZero f) < ⊤ →
      Integrable (fun ξ ↦ |extendZero f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α)) ∧
        ∫ ξ, |extendZero f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α) ≤
          C * (horizGagliardoEnergy Set.univ p s α (extendZero f)).toReal := by
  obtain ⟨C, hC, h⟩ := fractional_hardy_wholeSpace_supercritical (n := n) hp hs hα hsup
  exact ⟨C, hC, fun f hE ↦ bochner_wholeSpaceHardy_of_lintegral hC
    (continuous_extendZero isOpen_horizAxisCompl f) hE (h f)⟩

end WholeSpaceHardy

/-! ### 2. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses
variable {n : ℕ}

private lemma lintegral_wholeSpace_koranyiTent_pos [NeZero n] (ξ₀ : HeisenbergGroupN n)
    {R p s α : ℝ} (hR : 0 < R) (hp : 0 < p) (hsp : 0 ≤ s * p) (hα : 0 ≤ α) :
    0 < ∫⁻ ξ, ENNReal.ofReal
      (|koranyiTent ξ₀ R ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α)) := by
  let B := Metric.ball ξ₀ (R / 2)
  let N₀ : Set (HeisenbergGroupN n) := {ξ | horizProj ξ = 0}
  have hB_pos : 0 < volume (B \ N₀) := by
    rw [measure_sdiff_null (volume_horizProj_eq_zero 0)]
    exact Metric.measure_ball_pos volume ξ₀ (half_pos hR)
  let K : ℝ := koranyiNorm ξ₀ + R / 2
  have hK_pos : 0 < K := add_pos_of_nonneg_of_pos (koranyiNorm_nonneg ξ₀) (half_pos hR)
  let c : ℝ := (R / 2) ^ p / (K ^ (s * p) * K ^ α)
  have hc_pos : 0 < c := by positivity
  have hpt : ∀ ξ ∈ B \ N₀, ENNReal.ofReal c ≤ ENNReal.ofReal
      (|koranyiTent ξ₀ R ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α)) := by
    intro ξ ⟨hξB, hξz⟩
    have hd_lt : dist ξ ξ₀ < R / 2 := Metric.mem_ball.mp hξB
    have hval_ge : R / 2 ≤ |koranyiTent ξ₀ R ξ| := by
      rw [abs_of_nonneg (koranyiTent_nonneg ξ₀ R ξ), koranyiTent_def]
      exact (by linarith : R / 2 ≤ R - dist ξ ξ₀).trans (le_max_right 0 _)
    have hz_pos : 0 < ‖horizProj ξ‖ := norm_pos_iff.mpr hξz
    have hk_pos : 0 < koranyiNorm ξ := hz_pos.trans_le (norm_horizProj_le_koranyiNorm ξ)
    have hk_le : koranyiNorm ξ ≤ K := by
      have htri : dist ξ 1 ≤ dist ξ ξ₀ + dist ξ₀ 1 := dist_triangle ξ ξ₀ 1
      rw [HeisenbergGroupN.dist_one_right, HeisenbergGroupN.dist_one_right] at htri
      dsimp only [K]; linarith
    have hz_le : ‖horizProj ξ‖ ≤ K := (norm_horizProj_le_koranyiNorm ξ).trans hk_le
    refine ENNReal.ofReal_le_ofReal (div_le_div₀ (by positivity)
      (Real.rpow_le_rpow (half_pos hR).le hval_ge hp.le)
      (mul_pos (Real.rpow_pos_of_pos hk_pos _) (Real.rpow_pos_of_pos hz_pos _))
      (mul_le_mul (Real.rpow_le_rpow hk_pos.le hk_le hsp)
        (Real.rpow_le_rpow hz_pos.le hz_le hα) (Real.rpow_nonneg hz_pos.le α)
        (Real.rpow_nonneg hK_pos.le _)))
  have hBN₀_meas : MeasurableSet (B \ N₀) :=
    measurableSet_ball.diff (measurable_horizProj (measurableSet_singleton 0))
  calc 0 < ENNReal.ofReal c * volume (B \ N₀) :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc_pos).ne' hB_pos.ne'
    _ = ∫⁻ _ in B \ N₀, ENNReal.ofReal c := by rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ∫⁻ ξ in B \ N₀, ENNReal.ofReal
          (|koranyiTent ξ₀ R ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α)) :=
        setLIntegral_mono' hBN₀_meas hpt
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- **Non-vacuity witness for the subcritical whole-space fractional Hardy inequality**: at
$p = 2$, $s = 1/4$, $\alpha = 1/4$, the parameters satisfy all hypotheses of
`fractional_hardy_wholeSpace_subcritical`, and the compactly supported Korányi tent
`koranyiTent 1 1` has strictly positive finite Hardy integral and finite horizontal-singular
Gagliardo energy. -/
theorem exists_intended_witness_wholeSpace_subcritical [NeZero n] :
    let p : ℝ := 2
    let s : ℝ := 1 / 4
    let α : ℝ := 1 / 4
    1 ≤ p ∧ s ∈ Set.Ioo 0 1 ∧ 0 ≤ α ∧ s * p + α < (homDimNat n : ℝ) - 2 ∧
      ∃ f : C_c(HeisenbergGroupN n, ℝ),
        0 < ∫⁻ ξ, ENNReal.ofReal (|f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α)) ∧
        ∫⁻ ξ, ENNReal.ofReal (|f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α)) < ⊤ ∧
        horizGagliardoEnergy Set.univ p s α f < ⊤ := by
  dsimp only
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr NeZero.one_le
  have hQ : (homDimNat n : ℝ) = 2 * (n : ℝ) + 2 := by push_cast; ring
  have hp : (1 : ℝ) ≤ 2 := by norm_num
  have hs : (1 / 4 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hα : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hsub : (1 / 4 : ℝ) * 2 + 1 / 4 < (homDimNat n : ℝ) - 2 := by linarith
  refine ⟨hp, hs, hα, hsub, ⟨⟨koranyiTent 1 1, continuous_koranyiTent 1 1⟩,
    hasCompactSupport_koranyiTent 1 1⟩, ?_, ?_, ?_⟩
  · exact lintegral_wholeSpace_koranyiTent_pos 1 zero_lt_one zero_lt_two (by norm_num) hα
  · obtain ⟨C, _, hC⟩ := fractional_hardy_wholeSpace_subcritical (n := n) hp hs hα hsub
    have hE := horizGagliardoEnergy_koranyiTent_lt_top (n := n) (Ω := Set.univ) (ξ₀ := 1)
      (R := 1) (p := 2) (s := 1 / 4) (α := 1 / 4)
      zero_lt_one zero_lt_two hs.1 hα (by linarith) (by norm_num)
    exact (hC ⟨⟨koranyiTent 1 1, continuous_koranyiTent 1 1⟩,
      hasCompactSupport_koranyiTent 1 1⟩).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE)
  · exact horizGagliardoEnergy_koranyiTent_lt_top zero_lt_one zero_lt_two hs.1 hα
      (by linarith) (by norm_num)

/-- **Non-vacuity witness for the supercritical whole-space fractional Hardy inequality**: at
$p = 4n + 2$, $s = 1/2$, $\alpha = 1/2$, the parameters satisfy all hypotheses of
`fractional_hardy_wholeSpace_supercritical`, and a translated Korányi tent of radius $1/2$ centered
at horizontal norm $2$ yields a test function in $C_c(\mathbb{H}^n \setminus \{z = 0\})$ with
strictly positive finite Hardy integral and finite horizontal-singular Gagliardo energy. -/
theorem exists_intended_witness_wholeSpace_supercritical [NeZero n] :
    let p : ℝ := 4 * (n : ℝ) + 2
    let s : ℝ := 1 / 2
    let α : ℝ := 1 / 2
    1 ≤ p ∧ s ∈ Set.Ioo 0 1 ∧ 0 ≤ α ∧ (homDimNat n : ℝ) - 2 < s * p + α ∧
      ∃ f : C_c(↥(horizAxisCompl n), ℝ),
        0 < ∫⁻ ξ, ENNReal.ofReal
          (|extendZero f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α)) ∧
        ∫⁻ ξ, ENNReal.ofReal
          (|extendZero f ξ| ^ p / (koranyiNorm ξ ^ (s * p) * ‖horizProj ξ‖ ^ α)) < ⊤ ∧
        horizGagliardoEnergy Set.univ p s α (extendZero f) < ⊤ := by
  dsimp only
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr NeZero.one_le
  have hQ : (homDimNat n : ℝ) = 2 * (n : ℝ) + 2 := by push_cast; ring
  have hp : 1 ≤ 4 * (n : ℝ) + 2 := by linarith
  have hs : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hα : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hsup : (homDimNat n : ℝ) - 2 < (1 / 2 : ℝ) * (4 * (n : ℝ) + 2) + 1 / 2 := by linarith
  let ξ₀ : HeisenbergGroupN n := ⟨EuclideanSpace.single 0 2, 0, 0⟩
  have hξ₀_norm : ‖horizProj ξ₀‖ = 2 := by
    have hsq : ‖horizProj ξ₀‖ ^ 2 = 2 ^ 2 := by rw [norm_horizProj_sq]; simp [ξ₀]
    nlinarith [norm_nonneg (horizProj ξ₀)]
  have htsupp : tsupport (koranyiTent ξ₀ (1 / 2)) ⊆ horizAxisCompl n := fun ξ hξ hz ↦ by
    have hd : dist ξ ξ₀ ≤ 1 / 2 :=
      Metric.mem_closedBall.mp (tsupport_koranyiTent_subset_closedBall ξ₀ (1 / 2) hξ)
    have hdiff : ‖horizProj ξ - horizProj ξ₀‖ ≤ 1 / 2 :=
      (norm_horizProj_sub_le_dist ξ ξ₀).trans hd
    rw [hz, zero_sub, norm_neg, hξ₀_norm] at hdiff; linarith
  let tentCc : C_c(HeisenbergGroupN n, ℝ) :=
    ⟨⟨koranyiTent ξ₀ (1 / 2), continuous_koranyiTent ξ₀ (1 / 2)⟩,
      hasCompactSupport_koranyiTent ξ₀ (1 / 2)⟩
  let f : C_c(↥(horizAxisCompl n), ℝ) := restrictToHorizAxisCompl tentCc htsupp
  have hext : extendZero f = koranyiTent ξ₀ (1 / 2) := by
    ext ξ; by_cases hξ : ξ ∈ horizAxisCompl n
    · exact extendZero_coe f ⟨ξ, hξ⟩
    · rw [extendZero_of_notMem f hξ]
      exact (image_eq_zero_of_notMem_tsupport fun hmem ↦ hξ (htsupp hmem)).symm
  have hE : horizGagliardoEnergy Set.univ (4 * (n : ℝ) + 2) (1 / 2) (1 / 2)
      (koranyiTent ξ₀ (1 / 2)) < ⊤ :=
    horizGagliardoEnergy_koranyiTent_lt_top (by norm_num) (by linarith) hs.1 hα
      (by linarith) (by linarith)
  refine ⟨hp, hs, hα, hsup, f, ?_, ?_, hext ▸ hE⟩
  · rw [hext]
    exact lintegral_wholeSpace_koranyiTent_pos ξ₀ (by norm_num) (by linarith) (by linarith) hα
  · obtain ⟨C, _, hC⟩ := fractional_hardy_wholeSpace_supercritical (n := n) hp hs hα hsup
    exact (hC f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hext ▸ hE))

end NonVacuityWitnesses

end Papers.arxiv_2412_07439
