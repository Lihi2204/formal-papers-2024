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

public import Papers.arxiv_2412_07439.TentEnergy

/-!
# Whole-Space Localized Bad Sets, Chebyshev Shifting, and Cylindrical Cell Decompositions

Develops the localized good/bad set machinery and dyadic cylindrical decomposition of
$\mathbb{H}^n$ (`HeisenbergGroupN n`) used in the whole-space fractional Hardy inequalities:
the localized high-oscillation bad set $G(f, \mathscr{D}, R, S)$ (`wholeSpaceBadSet`), its Borel
measurability via Tonelli's theorem (`measurableSet_wholeSpaceBadSet`), the good-set fractional
energy bound (`property_4`), the near-level-set Chebyshev measure lower bound (`property_5`),
the weighted $L^p$ shifting inequality from bad-set intersections to comparable neighbor sets
(`property_6`), and the decomposition of exterior horizontal cylinders $B_z(0, r)^c$ into dyadic
cylindrical shells $A_j$ (`cylShell`) and anisotropic cylindrical cells $J_j^{k,\ell}$
(`cylCell`) together with their exact Haar volumes, disjointness, and almost-everywhere covering.

## Main declarations

- `Papers.arxiv_2412_07439.wholeSpaceBadSet`,
  `Papers.arxiv_2412_07439.mem_wholeSpaceBadSet_iff_div`,
  `Papers.arxiv_2412_07439.measurableSet_wholeSpaceBadSet`
- `Papers.arxiv_2412_07439.property_4_subset`, `Papers.arxiv_2412_07439.property_4`,
  `Papers.arxiv_2412_07439.property_5`, `Papers.arxiv_2412_07439.property_6`
- `Papers.arxiv_2412_07439.cylShell`,
  `Papers.arxiv_2412_07439.compl_horizCylinder_eq_iUnion_cylShell`,
  `Papers.arxiv_2412_07439.horizCylinder_diff_eq_biUnion_cylShell`,
  `Papers.arxiv_2412_07439.cylCell`, `Papers.arxiv_2412_07439.volume_cylCell`,
  `Papers.arxiv_2412_07439.volume_cylShell_diff_iUnion_cylCell`

## Source correspondence

- `main.tex` (`arXiv:2412.07439`):
  - Section 3 (`\label{set F2}`,
    lines 559–578):
    `Papers.arxiv_2412_07439.wholeSpaceBadSet`,
    `Papers.arxiv_2412_07439.mem_wholeSpaceBadSet_iff_div`,
    `Papers.arxiv_2412_07439.measurableSet_wholeSpaceBadSet`,
    `Papers.arxiv_2412_07439.property_4`, `Papers.arxiv_2412_07439.property_5`,
    `Papers.arxiv_2412_07439.property_6`.
  - Section 3 (cylindrical shells $A_j$ and cells $J_j^{k,\ell}$, lines 580–601 & 622–629):
    `Papers.arxiv_2412_07439.cylShell`, `Papers.arxiv_2412_07439.cylCell`,
    `Papers.arxiv_2412_07439.volume_cylCell`,
    `Papers.arxiv_2412_07439.volume_cylShell_diff_iUnion_cylCell`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped CompactlySupported ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_07439

open HeisenbergGroupN

/-! ### 1. Whole-Space Bad Set and Borel Measurability -/

section WholeSpaceBadSet
variable {n : ℕ}

/-- Localized bad set $G(f, \mathscr{D}, R, S)$ of points $\xi \in \mathscr{D}$ where the local
mean $L^p$ oscillation of $f$ on $B(\xi, R \|z\|) \cap \mathscr{D}$ is strictly dominated by
$S \|z\|^Q |f(\xi)|^p / 2^{p+1}$. -/
noncomputable def wholeSpaceBadSet (D : Set (HeisenbergGroupN n)) (p R S : ℝ)
    (f : HeisenbergGroupN n → ℝ) : Set (HeisenbergGroupN n) :=
  {ξ ∈ D | ENNReal.ofReal (2 ^ (p + 1)) * (∫⁻ ξ' in Metric.ball ξ (R * ‖horizProj ξ‖) ∩ D,
      ENNReal.ofReal (|f ξ - f ξ'| ^ p)) <
    ENNReal.ofReal (S * ‖horizProj ξ‖ ^ homDimNat n * |f ξ| ^ p)}

/-- Definitional unfolding of `wholeSpaceBadSet`. -/
theorem wholeSpaceBadSet_def (D : Set (HeisenbergGroupN n)) (p R S : ℝ)
    (f : HeisenbergGroupN n → ℝ) :
    wholeSpaceBadSet D p R S f =
      {ξ ∈ D | ENNReal.ofReal (2 ^ (p + 1)) * (∫⁻ ξ' in Metric.ball ξ (R * ‖horizProj ξ‖) ∩ D,
          ENNReal.ofReal (|f ξ - f ξ'| ^ p)) <
        ENNReal.ofReal (S * ‖horizProj ξ‖ ^ homDimNat n * |f ξ| ^ p)} := by rfl

@[simp, grind =] theorem mem_wholeSpaceBadSet_iff {D : Set (HeisenbergGroupN n)}
    {p R S : ℝ} {f : HeisenbergGroupN n → ℝ} {ξ : HeisenbergGroupN n} :
    ξ ∈ wholeSpaceBadSet D p R S f ↔
      ξ ∈ D ∧ ENNReal.ofReal (2 ^ (p + 1)) * (∫⁻ ξ' in Metric.ball ξ (R * ‖horizProj ξ‖) ∩ D,
          ENNReal.ofReal (|f ξ - f ξ'| ^ p)) <
        ENNReal.ofReal (S * ‖horizProj ξ‖ ^ homDimNat n * |f ξ| ^ p) := by rfl

/-- Every point of `wholeSpaceBadSet D p R S f` lies outside `{ξ | horizProj ξ = 0}`. -/
theorem horizProj_ne_zero_of_mem_wholeSpaceBadSet {D : Set (HeisenbergGroupN n)}
    {p R S : ℝ} {f : HeisenbergGroupN n → ℝ} {ξ : HeisenbergGroupN n}
    (hξ : ξ ∈ wholeSpaceBadSet D p R S f) : horizProj ξ ≠ 0 := by
  intro hz
  have hQ : homDimNat n ≠ 0 := by
    have h : (homDimNat n : ℝ) = 2 * (n : ℝ) + 2 := by push_cast; ring
    exact Nat.cast_ne_zero.mp (by linarith [Nat.cast_nonneg (α := ℝ) n] : (homDimNat n : ℝ) ≠ 0)
  have hlt := hξ.2; rw [hz, norm_zero, zero_pow hQ] at hlt; simp at hlt

/-- For $p > 0$, every point of `wholeSpaceBadSet D p R S f` satisfies $0 < |f(\xi)|$. -/
theorem abs_pos_of_mem_wholeSpaceBadSet {D : Set (HeisenbergGroupN n)}
    {p R S : ℝ} {f : HeisenbergGroupN n → ℝ} {ξ : HeisenbergGroupN n}
    (hp : 0 < p) (hξ : ξ ∈ wholeSpaceBadSet D p R S f) : 0 < |f ξ| := by
  by_contra hle; have hlt := hξ.2
  rw [le_antisymm (not_lt.mp hle) (abs_nonneg _), Real.zero_rpow hp.ne', mul_zero,
    ENNReal.ofReal_zero] at hlt
  exact not_lt_zero hlt

/-- Divided-constant characterization of membership in `wholeSpaceBadSet D p R S f` when $S > 0$
and `horizProj ξ ≠ 0`, matching $|f(\xi)|^p > \frac{2^{p+1}}{S \|z\|^Q} \int_{B(\xi, R\|z\|) \cap
\mathscr{D}} |f(\xi) - f(\xi')|^p \, d\xi'$. -/
theorem mem_wholeSpaceBadSet_iff_div {D : Set (HeisenbergGroupN n)}
    {p R S : ℝ} {f : HeisenbergGroupN n → ℝ} {ξ : HeisenbergGroupN n}
    (hS : 0 < S) (hz : horizProj ξ ≠ 0) :
    ξ ∈ wholeSpaceBadSet D p R S f ↔
      ξ ∈ D ∧ ENNReal.ofReal (2 ^ (p + 1) / (S * ‖horizProj ξ‖ ^ homDimNat n)) *
        (∫⁻ ξ' in Metric.ball ξ (R * ‖horizProj ξ‖) ∩ D, ENNReal.ofReal (|f ξ - f ξ'| ^ p)) <
        ENNReal.ofReal (|f ξ| ^ p) := by
  rw [mem_wholeSpaceBadSet_iff]; refine and_congr_right' ?_
  have hz_pos : 0 < ‖horizProj ξ‖ := norm_pos_iff.mpr hz
  have hd_pos : 0 < S * ‖horizProj ξ‖ ^ homDimNat n := by positivity
  let b : ℝ≥0∞ := ENNReal.ofReal (S * ‖horizProj ξ‖ ^ homDimNat n)
  let binv : ℝ≥0∞ := ENNReal.ofReal ((S * ‖horizProj ξ‖ ^ homDimNat n)⁻¹)
  have hb_inv : binv * b = 1 := by
    dsimp only [b, binv]
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hd_pos.ne', ENNReal.ofReal_one]
  have hcoeff1 : binv * ENNReal.ofReal (2 ^ (p + 1)) =
      ENNReal.ofReal (2 ^ (p + 1) / (S * ‖horizProj ξ‖ ^ homDimNat n)) := by
    dsimp only [binv]; rw [← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]
  have hcoeff2 : b * ENNReal.ofReal (2 ^ (p + 1) / (S * ‖horizProj ξ‖ ^ homDimNat n)) =
      ENNReal.ofReal (2 ^ (p + 1)) := by
    dsimp only [b]; rw [← ENNReal.ofReal_mul hd_pos.le, mul_div_cancel₀ _ hd_pos.ne']
  rw [ENNReal.ofReal_mul hd_pos.le]; constructor <;> intro h
  · have hm := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr (inv_pos.mpr hd_pos)).ne'
      ENNReal.ofReal_ne_top h
    rwa [← mul_assoc, hcoeff1, ← mul_assoc, hb_inv, one_mul] at hm
  · have hm := ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hd_pos).ne'
      ENNReal.ofReal_ne_top h
    rwa [← mul_assoc, hcoeff2] at hm

/-- Borel measurability of `wholeSpaceBadSet D p R S f` when `D` and `f` are measurable. -/
theorem measurableSet_wholeSpaceBadSet {D : Set (HeisenbergGroupN n)} {p R S : ℝ}
    {f : HeisenbergGroupN n → ℝ} (hD : MeasurableSet D) (hf : Measurable f) :
    MeasurableSet (wholeSpaceBadSet D p R S f) := by
  let U : Set (HeisenbergGroupN n × HeisenbergGroupN n) := {q | dist q.2 q.1 < R * ‖horizProj q.1‖}
  have hU : MeasurableSet U := (isOpen_lt (continuous_snd.dist continuous_fst)
    (continuous_const.mul (continuous_horizProj.comp continuous_fst).norm)).measurableSet
  let W : Set (HeisenbergGroupN n × HeisenbergGroupN n) := U ∩ (Set.univ ×ˢ D)
  let K : HeisenbergGroupN n × HeisenbergGroupN n → ℝ≥0∞ :=
    W.indicator fun q ↦ ENNReal.ofReal (|f q.1 - f q.2| ^ p)
  have hK : Measurable K := (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp
    ((hf.comp measurable_fst).sub (hf.comp measurable_snd))).pow_const p)).indicator
    (hU.inter (MeasurableSet.univ.prod hD))
  have hI_eq : ∀ ξ : HeisenbergGroupN n, ∫⁻ ξ', K (ξ, ξ') =
      ∫⁻ ξ' in Metric.ball ξ (R * ‖horizProj ξ‖) ∩ D, ENNReal.ofReal (|f ξ - f ξ'| ^ p) := by
    intro ξ; rw [← lintegral_indicator (measurableSet_ball.inter hD)]
    refine lintegral_congr fun ξ' ↦ ?_
    by_cases hmem : ξ' ∈ Metric.ball ξ (R * ‖horizProj ξ‖) ∩ D
    · have hWmem : (ξ, ξ') ∈ W := ⟨hmem.1, trivial, hmem.2⟩
      dsimp only [K]; rw [Set.indicator_of_mem hWmem, Set.indicator_of_mem hmem]
    · have hWnmem : (ξ, ξ') ∉ W := fun h ↦ hmem ⟨h.1, h.2.2⟩
      dsimp only [K]; rw [Set.indicator_of_notMem hWnmem, Set.indicator_of_notMem hmem]
  have hRHS : Measurable fun ξ : HeisenbergGroupN n ↦
      ENNReal.ofReal (S * ‖horizProj ξ‖ ^ homDimNat n * |f ξ| ^ p) :=
    ENNReal.measurable_ofReal.comp ((measurable_const.mul
      (measurable_horizProj.norm.pow_const (homDimNat n))).mul
      ((continuous_abs.measurable.comp hf).pow_const p))
  have hset : wholeSpaceBadSet D p R S f =
      D ∩ {ξ | ENNReal.ofReal (2 ^ (p + 1)) * (∫⁻ ξ', K (ξ, ξ')) <
        ENNReal.ofReal (S * ‖horizProj ξ‖ ^ homDimNat n * |f ξ| ^ p)} := by
    ext ξ; simp only [mem_wholeSpaceBadSet_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, hI_eq]
  rw [hset]; exact hD.inter (measurableSet_lt (measurable_const.mul hK.lintegral_prod_right') hRHS)

end WholeSpaceBadSet

/-! ### 2. Good-Set Energy Estimate, Level-Set Measure, and Bad-Set Shifting -/

section BadSetProperties
variable {n : ℕ}

private lemma goodSet_pointwise_le [NeZero n] {D : Set (HeisenbergGroupN n)} {p s α R S : ℝ}
    {f : HeisenbergGroupN n → ℝ} (hD : MeasurableSet D) (hp : 0 < p) (hs : 0 < s) (hα : 0 ≤ α)
    (hR : 0 < R) (hS : 0 < S) {ξ : HeisenbergGroupN n}
    (hξ : ξ ∈ D \ wholeSpaceBadSet D p R S f) (hz : horizProj ξ ≠ 0) :
    ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) ≤
      ENNReal.ofReal (2 ^ (p + 1) * R ^ ((homDimNat n : ℝ) + s * p + α) / S) *
        ∫⁻ ξ' in D, ENNReal.ofReal (|f ξ - f ξ'| ^ p /
          (dist ξ ξ' ^ ((homDimNat n : ℝ) + s * p) * ‖horizProj ξ - horizProj ξ'‖ ^ α)) := by
  let z : ℝ := ‖horizProj ξ‖
  have hz_pos : 0 < z := norm_pos_iff.mpr hz
  have hRz_pos : 0 < R * z := mul_pos hR hz_pos
  let Q : ℝ := homDimNat n
  let β : ℝ := Q + s * p
  have hQ_pos : 0 < Q := by
    have : Q = 2 * (n : ℝ) + 2 := by dsimp only [Q]; push_cast; ring
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hβ_nn : 0 ≤ β := (add_pos hQ_pos (mul_pos hs hp)).le
  let I : ℝ≥0∞ := ∫⁻ ξ' in Metric.ball ξ (R * z) ∩ D, ENNReal.ofReal (|f ξ - f ξ'| ^ p)
  have hgood : ENNReal.ofReal (S * z ^ homDimNat n * |f ξ| ^ p) ≤
      ENNReal.ofReal (2 ^ (p + 1)) * I := by
    by_contra hlt; exact hξ.2 ⟨hξ.1, not_le.mp hlt⟩
  have hball_le : ENNReal.ofReal (((R * z) ^ (β + α))⁻¹) * I ≤ ∫⁻ ξ' in D, ENNReal.ofReal
      (|f ξ - f ξ'| ^ p / (dist ξ ξ' ^ β * ‖horizProj ξ - horizProj ξ'‖ ^ α)) := by
    dsimp only [I]; rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono_ae ?_).trans (lintegral_mono_set inter_subset_right)
    filter_upwards [ae_horizProj_ne (Metric.ball ξ (R * z) ∩ D) ξ,
      ae_restrict_mem (measurableSet_ball.inter hD)] with ξ' hne hmem
    have hhz : 0 < ‖horizProj ξ - horizProj ξ'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    have hhd : 0 < dist ξ ξ' := hhz.trans_le (norm_horizProj_sub_le_dist ξ ξ')
    have hd_lt : dist ξ ξ' < R * z := dist_comm ξ ξ' ▸ Metric.mem_ball.mp hmem.1
    have hden_le : dist ξ ξ' ^ β * ‖horizProj ξ - horizProj ξ'‖ ^ α ≤ (R * z) ^ (β + α) := by
      rw [Real.rpow_add hRz_pos]
      exact mul_le_mul (Real.rpow_le_rpow hhd.le hd_lt.le hβ_nn)
        (Real.rpow_le_rpow hhz.le ((norm_horizProj_sub_le_dist ξ ξ').trans hd_lt.le) hα)
        (Real.rpow_nonneg hhz.le α) (Real.rpow_nonneg hRz_pos.le β)
    rw [← ENNReal.ofReal_mul (by positivity), inv_mul_eq_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) p)
      (mul_pos (Real.rpow_pos_of_pos hhd β) (Real.rpow_pos_of_pos hhz α)) hden_le)
  have hid : |f ξ| ^ p / z ^ (s * p + α) = (2 ^ (p + 1) * R ^ (β + α) / S) *
      ((2 ^ (p + 1))⁻¹ * ((R * z) ^ (β + α))⁻¹ * (S * z ^ homDimNat n * |f ξ| ^ p)) := by
    have hzQ : z ^ homDimNat n = z ^ Q := (Real.rpow_natCast z (homDimNat n)).symm
    have hRz_pow : (R * z) ^ (β + α) = R ^ (β + α) * (z ^ Q * z ^ (s * p + α)) := by
      rw [Real.mul_rpow hR.le hz_pos.le, show β + α = Q + (s * p + α) by dsimp only [β]; ring,
        Real.rpow_add hz_pos]
    have := (Real.rpow_pos_of_pos zero_lt_two (p + 1)).ne'
    have := (Real.rpow_pos_of_pos hR (β + α)).ne'
    have := (Real.rpow_pos_of_pos hz_pos Q).ne'
    have := (Real.rpow_pos_of_pos hz_pos (s * p + α)).ne'
    have := hS.ne'; rw [hzQ, hRz_pow]; field_simp
  let A2inv : ℝ≥0∞ := ENNReal.ofReal ((2 ^ (p + 1))⁻¹)
  let A2 : ℝ≥0∞ := ENNReal.ofReal (2 ^ (p + 1))
  let ARz : ℝ≥0∞ := ENNReal.ofReal (((R * z) ^ (β + α))⁻¹)
  have h2_cancel : A2inv * A2 = 1 := by
    dsimp only [A2inv, A2]; rw [← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ (Real.rpow_pos_of_pos zero_lt_two _).ne', ENNReal.ofReal_one]
  calc ENNReal.ofReal (|f ξ| ^ p / z ^ (s * p + α))
      = ENNReal.ofReal (2 ^ (p + 1) * R ^ (β + α) / S) *
          (A2inv * ARz * ENNReal.ofReal (S * z ^ homDimNat n * |f ξ| ^ p)) := by
        rw [hid, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal (2 ^ (p + 1) * R ^ (β + α) / S) * (A2inv * ARz * (A2 * I)) := by gcongr
    _ = ENNReal.ofReal (2 ^ (p + 1) * R ^ (β + α) / S) * (ARz * I) := by
        congr 1; rw [show A2inv * ARz * (A2 * I) = (A2inv * A2) * (ARz * I) by ring,
          h2_cancel, one_mul]
    _ ≤ ENNReal.ofReal (2 ^ (p + 1) * R ^ (β + α) / S) * ∫⁻ ξ' in D, ENNReal.ofReal
          (|f ξ - f ξ'| ^ p / (dist ξ ξ' ^ β * ‖horizProj ξ - horizProj ξ'‖ ^ α)) := by gcongr

/-- On any measurable subset `M` of `D \ wholeSpaceBadSet D p R S f`, the weighted $L^p$ integral
of $f$ is controlled by the asymmetric fractional Gagliardo integral over `M × D`. -/
theorem property_4_subset [NeZero n] {D M : Set (HeisenbergGroupN n)} {p s α R S : ℝ}
    {f : HeisenbergGroupN n → ℝ} (hD : MeasurableSet D) (hM : MeasurableSet M)
    (hsub : M ⊆ D \ wholeSpaceBadSet D p R S f)
    (hp : 0 < p) (hs : 0 < s) (hα : 0 ≤ α) (hR : 0 < R) (hS : 0 < S) :
    ∫⁻ ξ in M, ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) ≤
      ENNReal.ofReal (2 ^ (p + 1) * R ^ ((homDimNat n : ℝ) + s * p + α) / S) *
        ∫⁻ ξ in M, ∫⁻ ξ' in D, ENNReal.ofReal (|f ξ - f ξ'| ^ p /
          (dist ξ ξ' ^ ((homDimNat n : ℝ) + s * p) * ‖horizProj ξ - horizProj ξ'‖ ^ α)) := by
  let N₀ : Set (HeisenbergGroupN n) := {ξ | horizProj ξ = 0}
  rw [← setLIntegral_congr (sdiff_ae_eq_self.mpr
      (measure_mono_null inter_subset_right (volume_horizProj_eq_zero 0))),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (setLIntegral_mono' (hM.diff (measurable_horizProj (measurableSet_singleton 0)))
    fun ξ hξ ↦ goodSet_pointwise_le hD hp hs hα hR hS (hsub hξ.1) hξ.2).trans
    (lintegral_mono_set sdiff_subset)

/-- Good-set weighted $L^p$ estimate bounding the integral over `D \ wholeSpaceBadSet D p R S f` by
the asymmetric fractional Gagliardo integral over `(D \ G) × D`. -/
theorem property_4 [NeZero n] {D : Set (HeisenbergGroupN n)} {p s α R S : ℝ}
    {f : HeisenbergGroupN n → ℝ} (hD : MeasurableSet D) (hf : Measurable f)
    (hp : 0 < p) (hs : 0 < s) (hα : 0 ≤ α) (hR : 0 < R) (hS : 0 < S) :
    ∫⁻ ξ in D \ wholeSpaceBadSet D p R S f,
        ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) ≤
      ENNReal.ofReal (2 ^ (p + 1) * R ^ ((homDimNat n : ℝ) + s * p + α) / S) *
        ∫⁻ ξ in D \ wholeSpaceBadSet D p R S f, ∫⁻ ξ' in D, ENNReal.ofReal (|f ξ - f ξ'| ^ p /
          (dist ξ ξ' ^ ((homDimNat n : ℝ) + s * p) * ‖horizProj ξ - horizProj ξ'‖ ^ α)) :=
  property_4_subset hD (hD.diff (measurableSet_wholeSpaceBadSet hD hf)) Subset.rfl hp hs hα hR hS

/-- Near-level-set Chebyshev measure lower bounds: for `ξ ∈ wholeSpaceBadSet D p R S f` and any
measurable subset `E ⊆ B(ξ, R ‖horizProj ξ‖) ∩ D` of volume at least `S ‖horizProj ξ‖ ^ Q`, the
level-comparable subset `nearLevelSet f E ξ` satisfies both
`vol(E) - S ‖horizProj ξ‖ ^ Q / 2 ≤ vol(E*(ξ))` and `vol(E) / 2 ≤ vol(E*(ξ))`. -/
theorem property_5 {D E : Set (HeisenbergGroupN n)} {p R S : ℝ}
    {f : HeisenbergGroupN n → ℝ} {ξ : HeisenbergGroupN n}
    (hp : 0 < p) (hR : 0 < R) (hS : 0 < S) (hf : Measurable f) (hE : MeasurableSet E)
    (hξ : ξ ∈ wholeSpaceBadSet D p R S f)
    (hE_sub : E ⊆ Metric.ball ξ (R * ‖horizProj ξ‖) ∩ D)
    (hE_vol : ENNReal.ofReal (S * ‖horizProj ξ‖ ^ homDimNat n) ≤ volume E) :
    (volume E).toReal - S * ‖horizProj ξ‖ ^ homDimNat n / 2 ≤
        (volume (nearLevelSet f E ξ)).toReal ∧
      volume E / 2 ≤ volume (nearLevelSet f E ξ) := by
  have hz_pos : 0 < ‖horizProj ξ‖ := norm_pos_iff.mpr (horizProj_ne_zero_of_mem_wholeSpaceBadSet hξ)
  have hfp_pos : 0 < |f ξ| ^ p := Real.rpow_pos_of_pos (abs_pos_of_mem_wholeSpaceBadSet hp hξ) p
  have hE_lt_top : volume E < ⊤ := (measure_mono (hE_sub.trans inter_subset_left)).trans_lt <| by
    rw [volume_ball_eq ξ (mul_pos hR hz_pos).le]
    exact ENNReal.mul_lt_top (unitKoranyiBallVol_lt_top n) ENNReal.ofReal_lt_top
  let Es : Set (HeisenbergGroupN n) := nearLevelSet f E ξ
  have hEs_meas : MeasurableSet Es := measurableSet_nearLevelSet hf hE ξ
  have hEs_sub : Es ⊆ E := nearLevelSet_subset f E ξ
  have hint : ENNReal.ofReal (|f ξ| ^ p) * volume (E \ Es) ≤ ENNReal.ofReal (2 ^ p) *
      ∫⁻ ξ' in Metric.ball ξ (R * ‖horizProj ξ‖) ∩ D, ENNReal.ofReal (|f ξ - f ξ'| ^ p) := by
    calc ENNReal.ofReal (|f ξ| ^ p) * volume (E \ Es)
        = ∫⁻ _ in E \ Es, ENNReal.ofReal (|f ξ| ^ p) := by
          rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ ξ' in E \ Es, ENNReal.ofReal (2 ^ p) * ENNReal.ofReal (|f ξ - f ξ'| ^ p) :=
          setLIntegral_mono' (hE.diff hEs_meas) fun ξ' ⟨hξ'E, hξ'not⟩ ↦ by
            have hgap : |f ξ| / 2 ≤ |f ξ - f ξ'| := by
              rw [mem_nearLevelSet_iff] at hξ'not; push Not at hξ'not
              have htri1 := abs_sub_abs_le_abs_sub (f ξ) (f ξ')
              have htri2 : |f ξ'| - |f ξ| ≤ |f ξ - f ξ'| := by
                rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub (f ξ') (f ξ)
              by_cases hlow : |f ξ| / 2 ≤ |f ξ'| <;> [linarith [hξ'not hξ'E hlow]; linarith]
            rw [← ENNReal.ofReal_mul (by positivity)]
            have hrp := Real.rpow_le_rpow (by positivity) hgap hp.le
            rw [Real.div_rpow (abs_nonneg _) zero_le_two, div_le_iff₀ (by positivity)] at hrp
            exact ENNReal.ofReal_le_ofReal (by linarith)
      _ = ENNReal.ofReal (2 ^ p) * ∫⁻ ξ' in E \ Es, ENNReal.ofReal (|f ξ - f ξ'| ^ p) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (2 ^ p) *
            ∫⁻ ξ' in Metric.ball ξ (R * ‖horizProj ξ‖) ∩ D, ENNReal.ofReal (|f ξ - f ξ'| ^ p) := by
          gcongr; exact sdiff_subset.trans hE_sub
  have hdiff_le : volume (E \ Es) ≤ ENNReal.ofReal (S * ‖horizProj ξ‖ ^ homDimNat n / 2) := by
    let c := ENNReal.ofReal ((2 * |f ξ| ^ p)⁻¹)
    have h2p1 : ENNReal.ofReal 2 * ENNReal.ofReal (2 ^ p) = ENNReal.ofReal (2 ^ (p + 1)) := by
      rw [← ENNReal.ofReal_mul zero_le_two, mul_comm, ← Real.rpow_add_one zero_lt_two.ne' p]
    have hc_lhs : c * (ENNReal.ofReal 2 * (ENNReal.ofReal (|f ξ| ^ p) * volume (E \ Es))) =
        volume (E \ Es) := by
      rw [show c * (ENNReal.ofReal 2 * (ENNReal.ofReal (|f ξ| ^ p) * volume (E \ Es))) =
        (c * (ENNReal.ofReal 2 * ENNReal.ofReal (|f ξ| ^ p))) * volume (E \ Es) by ring]
      dsimp only [c]; rw [← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]
    have hchain : ENNReal.ofReal 2 * (ENNReal.ofReal (|f ξ| ^ p) * volume (E \ Es)) ≤
        ENNReal.ofReal (S * ‖horizProj ξ‖ ^ homDimNat n * |f ξ| ^ p) := by
      calc ENNReal.ofReal 2 * (ENNReal.ofReal (|f ξ| ^ p) * volume (E \ Es))
          ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (2 ^ p) * ∫⁻ ξ' in
              Metric.ball ξ (R * ‖horizProj ξ‖) ∩ D, ENNReal.ofReal (|f ξ - f ξ'| ^ p)) := by gcongr
        _ = ENNReal.ofReal (2 ^ (p + 1)) * ∫⁻ ξ' in Metric.ball ξ (R * ‖horizProj ξ‖) ∩ D,
              ENNReal.ofReal (|f ξ - f ξ'| ^ p) := by rw [← mul_assoc, h2p1]
        _ ≤ ENNReal.ofReal (S * ‖horizProj ξ‖ ^ homDimNat n * |f ξ| ^ p) := hξ.2.le
    calc volume (E \ Es)
        = c * (ENNReal.ofReal 2 * (ENNReal.ofReal (|f ξ| ^ p) * volume (E \ Es))) := hc_lhs.symm
      _ ≤ c * ENNReal.ofReal (S * ‖horizProj ξ‖ ^ homDimNat n * |f ξ| ^ p) := by gcongr
      _ = ENNReal.ofReal (S * ‖horizProj ξ‖ ^ homDimNat n / 2) := by
          dsimp only [c]; rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; have := hfp_pos.ne'; field_simp
  have hsplit : volume E = volume Es + volume (E \ Es) := by
    rw [← measure_union disjoint_sdiff_self_right (hE.diff hEs_meas), union_sdiff_cancel hEs_sub]
  refine ⟨?_, ?_⟩
  · have hEs_lt : volume Es < ⊤ := (measure_mono hEs_sub).trans_lt hE_lt_top
    have hdiff_lt : volume (E \ Es) < ⊤ := (measure_mono sdiff_subset).trans_lt hE_lt_top
    have hsplit_real : (volume E).toReal = (volume Es).toReal + (volume (E \ Es)).toReal := by
      rw [hsplit, ENNReal.toReal_add hEs_lt.ne hdiff_lt.ne]
    linarith [ENNReal.toReal_le_of_le_ofReal (by positivity) hdiff_le]
  · have hdiv : ENNReal.ofReal (S * ‖horizProj ξ‖ ^ homDimNat n / 2) =
        ENNReal.ofReal (S * ‖horizProj ξ‖ ^ homDimNat n) / 2 := by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    have hdiff_half : volume (E \ Es) ≤ volume E / 2 :=
      hdiff_le.trans (hdiv ▸ ENNReal.div_le_div_right hE_vol 2)
    refine (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hE_lt_top.ne two_ne_zero)).mp ?_
    calc volume E / 2 + volume E / 2 = volume E := ENNReal.add_halves (volume E)
      _ = volume Es + volume (E \ Es) := hsplit
      _ ≤ volume Es + volume E / 2 := by gcongr

/-- Bad-set shifting estimate: if $E_1 \subseteq \mathscr{D}$ has finite volume with
$\inf_{\xi \in E_1} \|z\| > 0$ and $E_2 \subseteq B(\xi, R \|z\|) \cap \mathscr{D}$ has volume at
least $S \|z\|^Q$ for every $\xi \in E_1$, then the weighted $L^p$ integral of $f$ on $E_1 \cap G$
is controlled by the weighted $L^p$ integral on $E_2$. -/
theorem property_6 {D E₁ E₂ : Set (HeisenbergGroupN n)} {p s α R S : ℝ}
    (hp : 0 < p) (hspα : 0 ≤ s * p + α) (hR : 0 < R) (hS : 0 < S)
    (hD : MeasurableSet D) (hE₁ : MeasurableSet E₁) (hE₂_meas : MeasurableSet E₂)
    (hE₁_sub : E₁ ⊆ D) (hE₁_fin : volume E₁ ≠ ⊤)
    (hInf : 0 < sInf ((fun ξ ↦ ‖horizProj ξ‖) '' E₁))
    (f : C_c(HeisenbergGroupN n, ℝ))
    (hE₂ : ∀ ξ ∈ E₁, E₂ ⊆ Metric.ball ξ (R * ‖horizProj ξ‖) ∩ D ∧
      ENNReal.ofReal (S * ‖horizProj ξ‖ ^ homDimNat n) ≤ volume E₂) :
    ∫⁻ ξ in E₁ ∩ wholeSpaceBadSet D p R S f,
        ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) ≤
      ENNReal.ofReal (2 ^ (p + 1) * ((volume E₁).toReal / (volume E₂).toReal) *
        (sSup ((fun ξ' ↦ ‖horizProj ξ'‖) '' E₂) /
          sInf ((fun ξ ↦ ‖horizProj ξ‖) '' E₁)) ^ (s * p + α)) *
      ∫⁻ ξ' in E₂, ENNReal.ofReal (|f ξ'| ^ p / ‖horizProj ξ'‖ ^ (s * p + α)) := by
  let w₁ : ℝ := sInf ((fun ξ ↦ ‖horizProj ξ‖) '' E₁)
  let w₂ : ℝ := sSup ((fun ξ' ↦ ‖horizProj ξ'‖) '' E₂)
  have hw₁_pos : 0 < w₁ := hInf
  have hE₁_ne : E₁.Nonempty := by
    by_contra hemp
    simp [Set.not_nonempty_iff_eq_empty.mp hemp] at hInf
  have hbdd₁ : BddBelow ((fun ξ ↦ ‖horizProj ξ‖) '' E₁) :=
    ⟨0, by rintro _ ⟨ξ, _, rfl⟩; exact norm_nonneg _⟩
  have hw₁ : ∀ ξ ∈ E₁, w₁ ≤ ‖horizProj ξ‖ := fun ξ hξ ↦ csInf_le hbdd₁ ⟨ξ, hξ, rfl⟩
  obtain ⟨ξ₀, hξ₀⟩ := hE₁_ne
  have hbdd₂ : BddAbove ((fun ξ' ↦ ‖horizProj ξ'‖) '' E₂) := by
    refine ⟨‖horizProj ξ₀‖ + R * ‖horizProj ξ₀‖, ?_⟩
    rintro _ ⟨ξ', hξ', rfl⟩
    have hball : dist ξ' ξ₀ < R * ‖horizProj ξ₀‖ := Metric.mem_ball.mp ((hE₂ ξ₀ hξ₀).1 hξ').1
    linarith [(norm_sub_norm_le (horizProj ξ') (horizProj ξ₀)).trans
      (norm_horizProj_sub_le_dist ξ' ξ₀)]
  have hw₂ : ∀ ξ' ∈ E₂, ‖horizProj ξ'‖ ≤ w₂ := fun ξ' hξ' ↦ le_csSup hbdd₂ ⟨ξ', hξ', rfl⟩
  let G : Set (HeisenbergGroupN n) := wholeSpaceBadSet D p R S f
  have hG_meas : MeasurableSet G := measurableSet_wholeSpaceBadSet hD f.continuous.measurable
  by_cases hne : (E₁ ∩ G).Nonempty
  · by_cases hV₁ : volume E₁ = 0
    · rw [Measure.restrict_eq_zero.mpr (measure_mono_null inter_subset_left hV₁),
        lintegral_zero_measure]; exact bot_le
    · have ⟨ξ₁, hξ₁⟩ := hne
      have hz₁_pos : 0 < ‖horizProj ξ₁‖ := hw₁_pos.trans_le (hw₁ ξ₁ hξ₁.1)
      have hn_ne : NeZero n := ⟨fun hn ↦ by
        subst hn
        have hsq : ‖horizProj ξ₁‖ ^ 2 = 0 := by
          rw [norm_horizProj_sq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; simp
        nlinarith [sq_pos_of_pos hz₁_pos]⟩
      have hE₂_lt_top : volume E₂ < ⊤ :=
        (measure_mono ((hE₂ ξ₁ hξ₁.1).1.trans inter_subset_left)).trans_lt <| by
          rw [volume_ball_eq ξ₁ (mul_pos hR hz₁_pos).le]
          exact ENNReal.mul_lt_top (unitKoranyiBallVol_lt_top n) ENNReal.ofReal_lt_top
      have hE₂_pos : 0 < volume E₂ :=
        (ENNReal.ofReal_pos.mpr (by positivity)).trans_le (hE₂ ξ₁ hξ₁.1).2
      have hV₁_pos : 0 < (volume E₁).toReal := ENNReal.toReal_pos hV₁ hE₁_fin
      have hV₂_pos : 0 < (volume E₂).toReal := ENNReal.toReal_pos hE₂_pos.ne' hE₂_lt_top.ne
      let N₀ : Set (HeisenbergGroupN n) := {ξ' | horizProj ξ' = 0}
      have hN₀_meas : MeasurableSet N₀ := measurable_horizProj (measurableSet_singleton 0)
      have hN₀_null : volume N₀ = 0 := volume_horizProj_eq_zero 0
      have hE₂_off_pos : 0 < volume (E₂ \ N₀) := by rwa [measure_sdiff_null hN₀_null]
      obtain ⟨ξ'₀, hξ'₀⟩ := nonempty_of_measure_ne_zero hE₂_off_pos.ne'
      have hw₂_pos : 0 < w₂ := (norm_pos_iff.mpr hξ'₀.2).trans_le (hw₂ ξ'₀ hξ'₀.1)
      obtain ⟨Bf, hBf⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
      have hbdd : BddAbove ((fun ξ ↦ |f ξ|) '' (E₁ ∩ G)) :=
        ⟨Bf, by rintro _ ⟨ξ, _, rfl⟩; simpa only [Real.norm_eq_abs] using hBf ξ⟩
      let M : ℝ := sSup ((fun ξ ↦ |f ξ|) '' (E₁ ∩ G))
      have hM_pos : 0 < M :=
        (abs_pos_of_mem_wholeSpaceBadSet hp hξ₁.2).trans_le (le_csSup hbdd ⟨ξ₁, hξ₁, rfl⟩)
      let K : ℝ := 2 ^ (p + 1) * ((volume E₁).toReal / (volume E₂).toReal) * (w₂ / w₁) ^ (s * p + α)
      have hK_pos : 0 < K := by positivity
      let LHS : ℝ≥0∞ := ∫⁻ ξ in E₁ ∩ G, ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α))
      let RHS : ℝ≥0∞ := ∫⁻ ξ' in E₂, ENNReal.ofReal (|f ξ'| ^ p / ‖horizProj ξ'‖ ^ (s * p + α))
      have hstep : ∀ η : ℝ, 1 < η → LHS ≤ ENNReal.ofReal (η ^ p) * (ENNReal.ofReal K * RHS) := by
        intro η hη; have hη_pos : 0 < η := zero_lt_one.trans hη
        obtain ⟨_, ⟨ξη, hξη, rfl⟩, hξη_gt⟩ :=
          exists_lt_of_lt_csSup (Set.Nonempty.image _ hne) (div_lt_self hM_pos hη)
        have hM_le : M ≤ η * |f ξη| := by have := (div_lt_iff₀ hη_pos).mp hξη_gt; linarith
        have hLHS_le : LHS ≤
            ENNReal.ofReal ((η ^ p * |f ξη| ^ p / w₁ ^ (s * p + α)) * (volume E₁).toReal) := by
          rw [ENNReal.ofReal_mul (by positivity)]
          calc LHS ≤ ∫⁻ _ in E₁ ∩ G, ENNReal.ofReal (η ^ p * |f ξη| ^ p / w₁ ^ (s * p + α)) :=
                setLIntegral_mono' (hE₁.inter hG_meas) fun ξ hξ ↦ ENNReal.ofReal_le_ofReal
                  (div_le_div₀ (by positivity) ((Real.rpow_le_rpow (abs_nonneg _)
                    ((le_csSup hbdd ⟨ξ, hξ, rfl⟩).trans hM_le) hp.le).trans_eq
                    (Real.mul_rpow hη_pos.le (abs_nonneg _)))
                    (Real.rpow_pos_of_pos hw₁_pos _)
                    (Real.rpow_le_rpow hw₁_pos.le (hw₁ ξ hξ.1) hspα))
            _ = ENNReal.ofReal (η ^ p * |f ξη| ^ p / w₁ ^ (s * p + α)) * volume (E₁ ∩ G) := by
                rw [lintegral_const, Measure.restrict_apply_univ]
            _ ≤ ENNReal.ofReal (η ^ p * |f ξη| ^ p / w₁ ^ (s * p + α)) *
                  ENNReal.ofReal (volume E₁).toReal := by
                gcongr; exact (measure_mono inter_subset_left).trans_eq
                  (ENNReal.ofReal_toReal hE₁_fin).symm
        let Es : Set (HeisenbergGroupN n) := nearLevelSet f E₂ ξη
        have hEs_meas : MeasurableSet Es :=
          measurableSet_nearLevelSet f.continuous.measurable hE₂_meas ξη
        have hEs_off_vol : ENNReal.ofReal ((volume E₂).toReal / 2) ≤ volume (Es \ N₀) := by
          rw [measure_sdiff_null hN₀_null, ENNReal.ofReal_div_of_pos zero_lt_two,
            ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hE₂_lt_top.ne]
          exact (property_5 hp hR hS f.continuous.measurable hE₂_meas hξη.2
            (hE₂ ξη hξη.1).1 (hE₂ ξη hξη.1).2).2
        have hRHS_ge : ENNReal.ofReal
            (((|f ξη| ^ p / 2 ^ p) / w₂ ^ (s * p + α)) * ((volume E₂).toReal / 2)) ≤ RHS := by
          rw [ENNReal.ofReal_mul (by positivity)]
          calc ENNReal.ofReal ((|f ξη| ^ p / 2 ^ p) / w₂ ^ (s * p + α)) *
                ENNReal.ofReal ((volume E₂).toReal / 2)
              ≤ ENNReal.ofReal ((|f ξη| ^ p / 2 ^ p) / w₂ ^ (s * p + α)) * volume (Es \ N₀) := by
                gcongr
            _ = ∫⁻ _ in Es \ N₀, ENNReal.ofReal ((|f ξη| ^ p / 2 ^ p) / w₂ ^ (s * p + α)) := by
                rw [lintegral_const, Measure.restrict_apply_univ]
            _ ≤ ∫⁻ ξ' in Es \ N₀, ENNReal.ofReal (|f ξ'| ^ p / ‖horizProj ξ'‖ ^ (s * p + α)) :=
                setLIntegral_mono' (hEs_meas.diff hN₀_meas) fun ξ' ⟨hξ'Es, hξ'z⟩ ↦ by
                  obtain ⟨hξ'E₂, hlow, _⟩ := mem_nearLevelSet_iff.mp hξ'Es
                  have hz'_pos : 0 < ‖horizProj ξ'‖ := norm_pos_iff.mpr hξ'z
                  refine ENNReal.ofReal_le_ofReal (div_le_div₀ (Real.rpow_nonneg (abs_nonneg _) p)
                    ?_ (Real.rpow_pos_of_pos hz'_pos _)
                    (Real.rpow_le_rpow hz'_pos.le (hw₂ ξ' hξ'E₂) hspα))
                  rw [← Real.div_rpow (abs_nonneg _) zero_le_two]
                  exact Real.rpow_le_rpow (by positivity) hlow hp.le
            _ ≤ RHS := lintegral_mono_set (sdiff_subset.trans (nearLevelSet_subset f E₂ ξη))
        have halg : (η ^ p * |f ξη| ^ p / w₁ ^ (s * p + α)) * (volume E₁).toReal =
            η ^ p * (K * (((|f ξη| ^ p / 2 ^ p) / w₂ ^ (s * p + α)) *
              ((volume E₂).toReal / 2))) := by
          have := (Real.rpow_pos_of_pos hw₁_pos (s * p + α)).ne'
          have := (Real.rpow_pos_of_pos hw₂_pos (s * p + α)).ne'
          have := (Real.rpow_pos_of_pos zero_lt_two p).ne'
          have := hV₂_pos.ne'
          dsimp only [K]; rw [Real.rpow_add_one zero_lt_two.ne' p,
            Real.div_rpow hw₂_pos.le hw₁_pos.le]; field_simp
        calc LHS ≤ ENNReal.ofReal ((η ^ p * |f ξη| ^ p / w₁ ^ (s * p + α)) * (volume E₁).toReal) :=
              hLHS_le
          _ = ENNReal.ofReal (η ^ p) * (ENNReal.ofReal K * ENNReal.ofReal
                (((|f ξη| ^ p / 2 ^ p) / w₂ ^ (s * p + α)) * ((volume E₂).toReal / 2))) := by
              rw [halg, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hK_pos.le]
          _ ≤ ENNReal.ofReal (η ^ p) * (ENNReal.ofReal K * RHS) := by gcongr
      have hE₁_eq : E₁ ∩ G = (E₁ ∩ D) ∩ G := by rw [Set.inter_eq_self_of_subset_left hE₁_sub]
      rw [hE₁_eq, Set.inter_eq_self_of_subset_left hE₁_sub]; change LHS ≤ ENNReal.ofReal K * RHS
      by_cases hRHS : RHS = ⊤
      · rw [hRHS, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK_pos).ne']; exact le_top
      · have htend_pow : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (η ^ p)) (𝓝[>] 1)
            (𝓝 (ENNReal.ofReal ((1 : ℝ) ^ p))) :=
          (ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
            (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).continuousWithinAt).tendsto
        have htend := ENNReal.Tendsto.mul_const htend_pow
          (Or.inr (ENNReal.mul_ne_top (a := ENNReal.ofReal K) ENNReal.ofReal_ne_top hRHS))
        simpa only [Real.one_rpow, ENNReal.ofReal_one, one_mul] using
          ge_of_tendsto htend (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall hstep))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Measure.restrict_empty, lintegral_zero_measure]
    exact bot_le

end BadSetProperties

/-! ### 3. Dyadic Cylindrical Shells and Anisotropic Cylindrical Cells -/

section CylindricalDecomposition
variable {n : ℕ}

/-- Dyadic cylindrical shell $A_j = B_z(0, 2^{j+1} r) \setminus B_z(0, 2^j r)$. -/
def cylShell (r : ℝ) (j : ℕ) : Set (HeisenbergGroupN n) :=
  horizCylinder 0 (2 ^ (j + 1) * r) \ horizCylinder 0 (2 ^ j * r)

/-- Definitional unfolding of `cylShell`. -/
theorem cylShell_def (r : ℝ) (j : ℕ) :
    cylShell (n := n) r j =
      horizCylinder 0 (2 ^ (j + 1) * r) \ horizCylinder 0 (2 ^ j * r) := by rfl

@[simp, grind =] theorem mem_cylShell_iff {r : ℝ} {j : ℕ} {ξ : HeisenbergGroupN n} :
    ξ ∈ cylShell r j ↔ 2 ^ j * r ≤ ‖horizProj ξ‖ ∧ ‖horizProj ξ‖ < 2 ^ (j + 1) * r := by
  simp only [cylShell_def, Set.mem_sdiff, mem_horizCylinder_iff, sub_zero, not_lt, and_comm]

/-- Every dyadic cylindrical shell `cylShell r j` is Borel measurable. -/
theorem measurableSet_cylShell (r : ℝ) (j : ℕ) : MeasurableSet (cylShell (n := n) r j) :=
  (measurableSet_horizCylinder 0 _).diff (measurableSet_horizCylinder 0 _)

/-- Shifting the radius of `cylShell` by $2^m$ shifts the shell index by $m$. -/
theorem cylShell_two_pow_mul (r : ℝ) (m j : ℕ) :
    cylShell (n := n) (2 ^ m * r) j = cylShell r (j + m) := by
  ext ξ; simp only [mem_cylShell_iff]
  rw [show (2 : ℝ) ^ j * (2 ^ m * r) = 2 ^ (j + m) * r by rw [pow_add]; ring,
    show (2 : ℝ) ^ (j + 1) * (2 ^ m * r) = 2 ^ (j + m + 1) * r by
      rw [show j + m + 1 = (j + 1) + m by omega, pow_add]; ring]

/-- Pairwise disjointness of `cylShell r j` across $j \in \mathbb{N}$. -/
theorem pairwise_disjoint_cylShell (r : ℝ) : Pairwise (Disjoint on cylShell (n := n) r) := by
  intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro ξ hξi hξj
  rw [mem_cylShell_iff] at hξi hξj
  rcases le_or_gt r 0 with hr | hr
  · linarith [norm_nonneg (horizProj ξ),
      mul_nonpos_of_nonneg_of_nonpos (by positivity : (0 : ℝ) ≤ 2 ^ (i + 1)) hr]
  · rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : (2 : ℝ) ^ (i + 1) * r ≤ 2 ^ j * r := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hlt)) hr.le
      linarith
    · have hpow : (2 : ℝ) ^ (j + 1) * r ≤ 2 ^ i * r := mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hgt)) hr.le
      linarith

/-- For $r > 0$, the exterior horizontal cylinder $B_z(0, r)^c$ is the countable union of the
dyadic shells `cylShell r j`. -/
theorem compl_horizCylinder_eq_iUnion_cylShell {r : ℝ} (hr : 0 < r) :
    (horizCylinder (0 : HorizSpace n) r)ᶜ = ⋃ j : ℕ, cylShell r j := by
  classical
  ext ξ; simp only [Set.mem_compl_iff, mem_horizCylinder_iff, sub_zero, not_lt, Set.mem_iUnion,
    mem_cylShell_iff]
  refine ⟨fun hge ↦ ?_, fun ⟨j, hj1, _⟩ ↦ ?_⟩
  · have hex : ∃ k : ℕ, ‖horizProj ξ‖ < 2 ^ (k + 1) * r := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖horizProj ξ‖ / r) one_lt_two
      exact ⟨k, (div_lt_iff₀ hr).mp
        (hk.trans_le (pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (Nat.le_succ k)))⟩
    let j := Nat.find hex
    refine ⟨j, ?_, Nat.find_spec hex⟩
    rcases eq_or_ne j 0 with hj0 | hjpos
    · simpa only [hj0, pow_zero, one_mul] using hge
    · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hjpos
      have hj'_lt : j' < Nat.find hex := by omega
      simpa only [hj', not_lt] using Nat.find_min hex hj'_lt
  · exact (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2)) hr.le :
      r ≤ 2 ^ j * r).trans hj1

/-- Telescoping finite union of the first $m$ cylindrical shells `cylShell r j` for $r \ge 0$. -/
theorem horizCylinder_diff_eq_biUnion_cylShell {r : ℝ} (hr : 0 ≤ r) (m : ℕ) :
    horizCylinder (0 : HorizSpace n) (2 ^ m * r) \ horizCylinder 0 r =
      ⋃ j ∈ Finset.range m, cylShell r j := by
  rcases hr.eq_or_lt with rfl | hrpos
  · ext ξ; simp [mem_cylShell_iff]
  · ext ξ
    simp only [Set.mem_sdiff, mem_horizCylinder_iff, sub_zero, not_lt, Set.mem_iUnion,
      Finset.mem_range, mem_cylShell_iff]
    refine ⟨fun ⟨hlt, hge⟩ ↦ ?_, fun ⟨j, hj, hj1, hj2⟩ ↦ ?_⟩
    · have hmem : ξ ∈ ⋃ j : ℕ, cylShell r j := by
        rw [← compl_horizCylinder_eq_iUnion_cylShell hrpos]
        simpa only [Set.mem_compl_iff, mem_horizCylinder_iff, sub_zero, not_lt] using hge
      obtain ⟨j, hsh⟩ := Set.mem_iUnion.mp hmem
      obtain ⟨hj1, hj2⟩ := mem_cylShell_iff.mp hsh
      refine ⟨j, lt_of_not_ge fun hjm ↦ ?_, hj1, hj2⟩
      have hpow : (2 : ℝ) ^ m * r ≤ 2 ^ j * r :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) hjm) hrpos.le
      linarith
    · exact ⟨hj2.trans_le (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hj)) hrpos.le),
        (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2)) hrpos.le :
          r ≤ 2 ^ j * r).trans hj1⟩

/-- Anisotropic cylindrical cell
$J_j^{k,\ell} = \{\xi \in \mathbb{H}^n : 2^j r < \|z\| < 2^{j+1} r,\ \ell 2^{2k} r^2 < \tau <
(\ell + 1) 2^{2k} r^2\}$. -/
def cylCell (r : ℝ) (j k : ℕ) (ℓ : ℤ) : Set (HeisenbergGroupN n) :=
  {ξ | 2 ^ j * r < ‖horizProj ξ‖ ∧ ‖horizProj ξ‖ < 2 ^ (j + 1) * r ∧
    (ℓ : ℝ) * (2 ^ (2 * k) * r ^ 2) < ξ.τ ∧
    ξ.τ < ((ℓ : ℝ) + 1) * (2 ^ (2 * k) * r ^ 2)}

/-- Definitional unfolding of `cylCell`. -/
theorem cylCell_def (r : ℝ) (j k : ℕ) (ℓ : ℤ) :
    cylCell (n := n) r j k ℓ =
      {ξ | 2 ^ j * r < ‖horizProj ξ‖ ∧ ‖horizProj ξ‖ < 2 ^ (j + 1) * r ∧
        (ℓ : ℝ) * (2 ^ (2 * k) * r ^ 2) < ξ.τ ∧
        ξ.τ < ((ℓ : ℝ) + 1) * (2 ^ (2 * k) * r ^ 2)} := by rfl

@[simp, grind =] theorem mem_cylCell_iff {r : ℝ} {j k : ℕ} {ℓ : ℤ} {ξ : HeisenbergGroupN n} :
    ξ ∈ cylCell r j k ℓ ↔
      2 ^ j * r < ‖horizProj ξ‖ ∧ ‖horizProj ξ‖ < 2 ^ (j + 1) * r ∧
        (ℓ : ℝ) * (2 ^ (2 * k) * r ^ 2) < ξ.τ ∧
        ξ.τ < ((ℓ : ℝ) + 1) * (2 ^ (2 * k) * r ^ 2) := by rfl

/-- Every cylindrical cell `cylCell r j k ℓ` is open. -/
theorem isOpen_cylCell (r : ℝ) (j k : ℕ) (ℓ : ℤ) : IsOpen (cylCell (n := n) r j k ℓ) :=
  (isOpen_lt continuous_const continuous_horizProj.norm).inter <|
    (isOpen_lt continuous_horizProj.norm continuous_const).inter <|
      (isOpen_lt continuous_const continuous_τ).inter (isOpen_lt continuous_τ continuous_const)

/-- Every cylindrical cell `cylCell r j k ℓ` is Borel measurable. -/
theorem measurableSet_cylCell (r : ℝ) (j k : ℕ) (ℓ : ℤ) :
    MeasurableSet (cylCell (n := n) r j k ℓ) :=
  (isOpen_cylCell r j k ℓ).measurableSet

/-- Inclusion `cylCell r j k ℓ ⊆ cylShell r j`. -/
theorem cylCell_subset_cylShell (r : ℝ) (j k : ℕ) (ℓ : ℤ) :
    cylCell (n := n) r j k ℓ ⊆ cylShell r j :=
  fun _ hξ ↦ mem_cylShell_iff.mpr ⟨hξ.1.le, hξ.2.1⟩

/-- Pairwise disjointness of `cylCell r j k ℓ` across vertical indices $\ell \in \mathbb{Z}$. -/
theorem pairwise_disjoint_cylCell (r : ℝ) (j k : ℕ) :
    Pairwise (Disjoint on cylCell (n := n) r j k) := by
  intro ℓ₁ ℓ₂ hne; rw [Function.onFun, Set.disjoint_left]; intro ξ h₁ h₂
  have hh_nn : 0 ≤ (2 : ℝ) ^ (2 * k) * r ^ 2 := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((ℓ₁ : ℝ) + 1) ≤ (ℓ₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    linarith [h₁.2.2.2, h₂.2.2.1, mul_le_mul_of_nonneg_right hle hh_nn]
  · have hle : ((ℓ₂ : ℝ) + 1) ≤ (ℓ₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    linarith [h₂.2.2.2, h₁.2.2.1, mul_le_mul_of_nonneg_right hle hh_nn]

/-- For $n \ge 1$ and $r > 0$, the cells `cylCell r j k ℓ` ($\ell \in \mathbb{Z}$) partition the
shell `cylShell r j` up to a set of Haar volume zero. -/
theorem volume_cylShell_diff_iUnion_cylCell [NeZero n] {r : ℝ} (hr : 0 < r) (j k : ℕ) :
    volume (cylShell (n := n) r j \ ⋃ ℓ : ℤ, cylCell r j k ℓ) = 0 := by
  let h : ℝ := 2 ^ (2 * k) * r ^ 2
  have hh : 0 < h := by positivity
  have hsub : cylShell (n := n) r j \ (⋃ ℓ : ℤ, cylCell r j k ℓ) ⊆
      {ξ | ‖horizProj ξ‖ = 2 ^ j * r} ∪ ⋃ ℓ : ℤ, {ξ | ξ.τ = (ℓ : ℝ) * h} := by
    intro ξ ⟨hsh, hnot⟩; rw [mem_cylShell_iff] at hsh
    rcases hsh.1.eq_or_lt with heq | hlt
    · exact Or.inl heq.symm
    · refine Or.inr (Set.mem_iUnion.mpr ⟨⌊ξ.τ / h⌋, ?_⟩)
      have hfl_le : (⌊ξ.τ / h⌋ : ℝ) * h ≤ ξ.τ := (le_div_iff₀ hh).mp (Int.floor_le (ξ.τ / h))
      have hlt_fl : ξ.τ < ((⌊ξ.τ / h⌋ : ℝ) + 1) * h :=
        (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (ξ.τ / h))
      exact hfl_le.eq_or_lt.elim Eq.symm fun hτlt ↦
        False.elim (hnot (Set.mem_iUnion.mpr ⟨⌊ξ.τ / h⌋, hlt, hsh.2, hτlt, hlt_fl⟩))
  exact measure_mono_null hsub <| measure_union_null (volume_norm_horizProj_eq_zero (2 ^ j * r))
    (measure_iUnion_null fun ℓ ↦ volume_τ_eq_zero ((ℓ : ℝ) * h))

/-- Exact Haar volume of `cylCell r j k ℓ` for $n \ge 1$ and $r > 0$. -/
theorem volume_cylCell [NeZero n] {r : ℝ} (hr : 0 < r) (j k : ℕ) (ℓ : ℤ) :
    volume (cylCell (n := n) r j k ℓ) =
      ENNReal.ofReal ((2 ^ (j * (2 * n)) * r ^ (2 * n) * (2 ^ (2 * n) - 1) *
        (volume (Metric.ball (0 : HorizSpace n) 1)).toReal) * (2 ^ (2 * k) * r ^ 2)) := by
  have hnt : Nontrivial (HorizSpace n) := ⟨0, WithLp.toLp 2 (EuclideanSpace.single 0 1, 0),
    fun h ↦ by simpa using congrArg (fun z : HorizSpace n ↦ z.fst 0) h⟩
  let v₁ : ℝ := (volume (Metric.ball (0 : HorizSpace n) 1)).toReal
  have hv₁_eq : volume (Metric.ball (0 : HorizSpace n) 1) = ENNReal.ofReal v₁ :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  let Sz : Set (HorizSpace n) :=
    Metric.ball (0 : HorizSpace n) (2 ^ (j + 1) * r) \ Metric.closedBall 0 (2 ^ j * r)
  let h : ℝ := 2 ^ (2 * k) * r ^ 2
  let Sτ : Set ℝ := Set.Ioo ((ℓ : ℝ) * h) (((ℓ : ℝ) + 1) * h)
  have hset : cylCell (n := n) r j k ℓ = {ξ | horizProj ξ ∈ Sz ∧ ξ.τ ∈ Sτ} := by
    ext ξ; simp only [mem_cylCell_iff, Sz, Sτ, h, Set.mem_ofPred_eq, Set.mem_sdiff,
      Metric.mem_ball, Metric.mem_closedBall, dist_zero_right, not_le, Set.mem_Ioo]; tauto
  have hsub : Metric.closedBall (0 : HorizSpace n) (2 ^ j * r) ⊆ Metric.ball 0 (2 ^ (j + 1) * r) :=
    Metric.closedBall_subset_ball (by have : (0 : ℝ) < 2 ^ j * r := by positivity
                                      rw [pow_succ]; linarith)
  have hball_vol : ∀ {ρ : ℝ}, 0 ≤ ρ →
      volume (Metric.ball (0 : HorizSpace n) ρ) = ENNReal.ofReal (ρ ^ (2 * n) * v₁) := fun hρ ↦ by
    rw [Measure.addHaar_ball volume (0 : HorizSpace n) hρ, finrank_horizSpace, hv₁_eq,
      ← ENNReal.ofReal_mul (pow_nonneg hρ _)]
  have hSz_vol : volume Sz =
      ENNReal.ofReal (2 ^ (j * (2 * n)) * r ^ (2 * n) * (2 ^ (2 * n) - 1) * v₁) := by
    dsimp only [Sz]
    rw [measure_sdiff hsub isClosed_closedBall.measurableSet.nullMeasurableSet
        measure_closedBall_lt_top.ne,
      Measure.addHaar_closedBall_eq_addHaar_ball volume (0 : HorizSpace n) (2 ^ j * r),
      hball_vol (by positivity), hball_vol (by positivity),
      ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1; rw [pow_succ, mul_assoc (2 ^ j) 2 r, mul_comm 2 r, ← mul_assoc, mul_pow, mul_pow,
      ← pow_mul]; ring
  have hSτ_vol : volume Sτ = ENNReal.ofReal h := by
    dsimp only [Sτ]; rw [Real.volume_Ioo]; congr 1; ring
  have hSz_nn : 0 ≤ 2 ^ (j * (2 * n)) * r ^ (2 * n) * (2 ^ (2 * n) - 1) * v₁ :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_pow₀ (by norm_num))))
      ENNReal.toReal_nonneg
  rw [hset, volume_preimage_horizProj_prod_τ, hSz_vol, hSτ_vol, ← ENNReal.ofReal_mul hSz_nn]

/-- For $n \ge 1$ and $r > 0$, every cylindrical cell `cylCell r j k ℓ` is nonempty. -/
theorem cylCell_nonempty [NeZero n] {r : ℝ} (hr : 0 < r) (j k : ℕ) (ℓ : ℤ) :
    (cylCell (n := n) r j k ℓ).Nonempty := by
  refine nonempty_of_measure_ne_zero (μ := volume) ?_
  rw [volume_cylCell hr j k ℓ]
  have hv₁_pos : 0 < (volume (Metric.ball (0 : HorizSpace n) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne
  have hsub_pos : (0 : ℝ) < 2 ^ (2 * n) - 1 :=
    sub_pos.mpr (one_lt_pow₀ one_lt_two (mul_ne_zero two_ne_zero (NeZero.ne n)))
  exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'

end CylindricalDecomposition

end Papers.arxiv_2412_07439
