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

public import Papers.arxiv_2412_07439.FractionalSobolev

/-!
# Anisotropic Neighborhoods, Localized Bad Sets, Chebyshev Shifting, and Dyadic Slices

Formalizes the anisotropic neighborhood $\Sigma_{R_1, R_2}(\xi)$ (`halfSpaceNghd`), the localized
high-oscillation bad set $F(f, \mathscr{D}, R_1, R_2, S)$ (`halfSpaceBadSet`), its Borel
measurability, the three integral and Chebyshev measure-comparison estimates on $\mathbb{H}^n_+$
(`property_1`, `property_2`, `property_3`), and the transverse base space $\Omega_{x_1}$
(`HorizBase`), prism domains $\mathcal{Q}(E, \rho)$ (`halfSpacePrism`), truncated half-space
$\mathcal{Q}(\rho)$ (`truncHalfSpace`), and dyadic $x_1$-slices $\mathcal{A}_j$ (`xSlice`).

## Main declarations

- `Papers.arxiv_2412_07439.abs_x_zero_le_norm_horizProj`,
  `Papers.arxiv_2412_07439.norm_horizProj_pos_of_mem_halfSpaceX`
- `Papers.arxiv_2412_07439.halfSpaceNghd`, `Papers.arxiv_2412_07439.halfSpaceNghd_eq_rpow`,
  `Papers.arxiv_2412_07439.isOpen_halfSpaceNghd`,
  `Papers.arxiv_2412_07439.measurableSet_halfSpaceNghd`
- `Papers.arxiv_2412_07439.halfSpaceBadSet`,
  `Papers.arxiv_2412_07439.mem_halfSpaceBadSet_iff_div`,
  `Papers.arxiv_2412_07439.measurableSet_halfSpaceBadSet`
- `Papers.arxiv_2412_07439.property_1`, `Papers.arxiv_2412_07439.property_2`,
  `Papers.arxiv_2412_07439.property_3`
- `Papers.arxiv_2412_07439.HorizBase`, `Papers.arxiv_2412_07439.baseProj`,
  `Papers.arxiv_2412_07439.halfSpacePrism`, `Papers.arxiv_2412_07439.baseCube`,
  `Papers.arxiv_2412_07439.baseBox`, `Papers.arxiv_2412_07439.truncHalfSpace`,
  `Papers.arxiv_2412_07439.xSlice`, `Papers.arxiv_2412_07439.iUnion_xSlice`

## Source correspondence

- `main.tex` (`arXiv:2412.07439`):
  - Section 2 (`\label{set F1}`, lines 311–478):
    `Papers.arxiv_2412_07439.halfSpaceNghd`, `Papers.arxiv_2412_07439.halfSpaceBadSet`,
    `Papers.arxiv_2412_07439.property_1`, `Papers.arxiv_2412_07439.property_2`,
    `Papers.arxiv_2412_07439.property_3`, `Papers.arxiv_2412_07439.halfSpacePrism`,
    `Papers.arxiv_2412_07439.truncHalfSpace`, `Papers.arxiv_2412_07439.xSlice`.

## Formalization Notes

None in this module (see `HalfSpaceDecomposition.lean` for Section 2 cell-clipping and $j = 0$
errata).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_07439

open HeisenbergGroupN

/-! ### 1. Horizontal Norm Dominance, Anisotropic Neighborhoods, and Bad Set -/

section BadSet
variable {n : ℕ}

/-- For $n \ge 1$, the absolute first horizontal coordinate `|ξ.x 0|` is bounded above by the
Euclidean horizontal norm `‖horizProj ξ‖`. -/
theorem abs_x_zero_le_norm_horizProj [NeZero n] (ξ : HeisenbergGroupN n) :
    |ξ.x 0| ≤ ‖horizProj ξ‖ := by
  have hx0 : |ξ.x 0| ≤ ‖ξ.x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ.x 0
  exact hx0.trans (le_of_sq_le_sq (by rw [norm_horizProj_sq]; linarith [sq_nonneg ‖ξ.y‖])
    (norm_nonneg (horizProj ξ)))

/-- First horizontal coordinate upper bound `ξ.x 0 ≤ ‖horizProj ξ‖` for $n \ge 1$. -/
theorem x_zero_le_norm_horizProj [NeZero n] (ξ : HeisenbergGroupN n) :
    ξ.x 0 ≤ ‖horizProj ξ‖ :=
  (le_abs_self (ξ.x 0)).trans (abs_x_zero_le_norm_horizProj ξ)

/-- Every point `ξ ∈ halfSpaceX n` has strictly positive horizontal norm `0 < ‖horizProj ξ‖`. -/
theorem norm_horizProj_pos_of_mem_halfSpaceX [NeZero n] {ξ : HeisenbergGroupN n}
    (hξ : ξ ∈ halfSpaceX n) : 0 < ‖horizProj ξ‖ :=
  (mem_halfSpaceX_iff.mp hξ).trans_le (x_zero_le_norm_horizProj ξ)

/-- Anisotropic neighborhood
$\Sigma_{R_1, R_2}(\xi) = \{\xi' \in \mathbb{H}^n :
  d(\xi, \xi') < R_1 \sqrt{x_1} \sqrt{\|z\|}\ \text{and}\ \|z' - z\| < R_2 x_1\}$. -/
def halfSpaceNghd [NeZero n] (R₁ R₂ : ℝ) (ξ : HeisenbergGroupN n) : Set (HeisenbergGroupN n) :=
  {ξ' | dist ξ ξ' < R₁ * Real.sqrt (ξ.x 0) * Real.sqrt ‖horizProj ξ‖ ∧
    ‖horizProj ξ' - horizProj ξ‖ < R₂ * ξ.x 0}

/-- Definitional unfolding of `halfSpaceNghd`. -/
theorem halfSpaceNghd_def [NeZero n] (R₁ R₂ : ℝ) (ξ : HeisenbergGroupN n) :
    halfSpaceNghd R₁ R₂ ξ =
      {ξ' | dist ξ ξ' < R₁ * Real.sqrt (ξ.x 0) * Real.sqrt ‖horizProj ξ‖ ∧
        ‖horizProj ξ' - horizProj ξ‖ < R₂ * ξ.x 0} := by rfl

@[simp, grind =] theorem mem_halfSpaceNghd_iff [NeZero n] {R₁ R₂ : ℝ} {ξ ξ' : HeisenbergGroupN n} :
    ξ' ∈ halfSpaceNghd R₁ R₂ ξ ↔
      dist ξ ξ' < R₁ * Real.sqrt (ξ.x 0) * Real.sqrt ‖horizProj ξ‖ ∧
        ‖horizProj ξ' - horizProj ξ‖ < R₂ * ξ.x 0 := by rfl

/-- Representation of `halfSpaceNghd` using fractional powers `(ξ.x 0) ^ (1 / 2)` and
`‖horizProj ξ‖ ^ (1 / 2)`. -/
theorem halfSpaceNghd_eq_rpow [NeZero n] (R₁ R₂ : ℝ) (ξ : HeisenbergGroupN n) :
    halfSpaceNghd R₁ R₂ ξ =
      {ξ' | dist ξ ξ' < R₁ * (ξ.x 0) ^ (1 / 2 : ℝ) * ‖horizProj ξ‖ ^ (1 / 2 : ℝ) ∧
        ‖horizProj ξ' - horizProj ξ‖ < R₂ * ξ.x 0} := by
  simp only [halfSpaceNghd_def, Real.sqrt_eq_rpow]

/-- Every anisotropic neighborhood `halfSpaceNghd R₁ R₂ ξ` is open in `HeisenbergGroupN n`. -/
theorem isOpen_halfSpaceNghd [NeZero n] (R₁ R₂ : ℝ) (ξ : HeisenbergGroupN n) :
    IsOpen (halfSpaceNghd R₁ R₂ ξ) :=
  (isOpen_lt (continuous_const.dist continuous_id) continuous_const).inter
    (isOpen_lt (continuous_norm.comp (continuous_horizProj.sub continuous_const)) continuous_const)

/-- Every anisotropic neighborhood `halfSpaceNghd R₁ R₂ ξ` is Borel measurable. -/
theorem measurableSet_halfSpaceNghd [NeZero n] (R₁ R₂ : ℝ) (ξ : HeisenbergGroupN n) :
    MeasurableSet (halfSpaceNghd R₁ R₂ ξ) :=
  (isOpen_halfSpaceNghd R₁ R₂ ξ).measurableSet

/-- `halfSpaceNghd R₁ R₂ ξ` is contained in the Korányi ball of radius
`R₁ * √(ξ.x 0) * √‖horizProj ξ‖` centered at `ξ`. -/
theorem halfSpaceNghd_subset_ball [NeZero n] (R₁ R₂ : ℝ) (ξ : HeisenbergGroupN n) :
    halfSpaceNghd R₁ R₂ ξ ⊆
      Metric.ball ξ (R₁ * Real.sqrt (ξ.x 0) * Real.sqrt ‖horizProj ξ‖) :=
  fun _ h ↦ by simpa [Metric.mem_ball, dist_comm] using h.1

private theorem volume_halfSpaceNghd_lt_top [NeZero n] (R₁ R₂ : ℝ) (ξ : HeisenbergGroupN n) :
    volume (halfSpaceNghd R₁ R₂ ξ) < ⊤ :=
  (measure_mono (halfSpaceNghd_subset_ball R₁ R₂ ξ)).trans_lt measure_ball_lt_top

/-- Localized high-value / low-oscillation bad set $F(f, D, R_1, R_2, S) \subseteq D$ consisting of
points `ξ ∈ D` where `2^(p+1) ∫_{\Sigma_{R_1, R_2}(ξ) ∩ D} |f ξ - f ξ'|^p dξ'` is strictly bounded
by `S * (ξ.x 0)^(Q - 1) * ‖horizProj ξ‖ * |f ξ|^p` in `ℝ≥0∞`. -/
def halfSpaceBadSet [NeZero n] (D : Set (HeisenbergGroupN n)) (p R₁ R₂ S : ℝ)
    (f : HeisenbergGroupN n → ℝ) : Set (HeisenbergGroupN n) :=
  {ξ ∈ D | ENNReal.ofReal (2 ^ (p + 1)) *
      (∫⁻ ξ' in halfSpaceNghd R₁ R₂ ξ ∩ D, ENNReal.ofReal (|f ξ - f ξ'| ^ p)) <
    ENNReal.ofReal (S * (ξ.x 0) ^ (homDimNat n - 1) * ‖horizProj ξ‖ * |f ξ| ^ p)}

/-- Definitional unfolding of `halfSpaceBadSet`. -/
theorem halfSpaceBadSet_def [NeZero n] (D : Set (HeisenbergGroupN n)) (p R₁ R₂ S : ℝ)
    (f : HeisenbergGroupN n → ℝ) :
    halfSpaceBadSet D p R₁ R₂ S f =
      {ξ ∈ D | ENNReal.ofReal (2 ^ (p + 1)) *
          (∫⁻ ξ' in halfSpaceNghd R₁ R₂ ξ ∩ D, ENNReal.ofReal (|f ξ - f ξ'| ^ p)) <
        ENNReal.ofReal (S * (ξ.x 0) ^ (homDimNat n - 1) * ‖horizProj ξ‖ * |f ξ| ^ p)} := by rfl

@[simp, grind =] theorem mem_halfSpaceBadSet_iff [NeZero n] {D : Set (HeisenbergGroupN n)}
    {p R₁ R₂ S : ℝ} {f : HeisenbergGroupN n → ℝ} {ξ : HeisenbergGroupN n} :
    ξ ∈ halfSpaceBadSet D p R₁ R₂ S f ↔
      ξ ∈ D ∧ ENNReal.ofReal (2 ^ (p + 1)) *
          (∫⁻ ξ' in halfSpaceNghd R₁ R₂ ξ ∩ D, ENNReal.ofReal (|f ξ - f ξ'| ^ p)) <
        ENNReal.ofReal (S * (ξ.x 0) ^ (homDimNat n - 1) * ‖horizProj ξ‖ * |f ξ| ^ p) := by rfl

/-- `halfSpaceBadSet D p R₁ R₂ S f` is contained in `D`. -/
theorem halfSpaceBadSet_subset [NeZero n] (D : Set (HeisenbergGroupN n)) (p R₁ R₂ S : ℝ)
    (f : HeisenbergGroupN n → ℝ) :
    halfSpaceBadSet D p R₁ R₂ S f ⊆ D := fun _ h ↦ h.1

/-- For $p > 0$, every point `ξ ∈ halfSpaceBadSet D p R₁ R₂ S f` satisfies `0 < |f ξ|`. -/
theorem abs_pos_of_mem_halfSpaceBadSet [NeZero n] {D : Set (HeisenbergGroupN n)} {p R₁ R₂ S : ℝ}
    {f : HeisenbergGroupN n → ℝ} {ξ : HeisenbergGroupN n} (hp : 0 < p)
    (hξ : ξ ∈ halfSpaceBadSet D p R₁ R₂ S f) : 0 < |f ξ| := by
  by_contra hle
  have hlt := hξ.2
  rw [le_antisymm (not_lt.mp hle) (abs_nonneg _), Real.zero_rpow hp.ne', mul_zero,
    ENNReal.ofReal_zero] at hlt
  exact not_lt_zero hlt

/-- Divided-form characterization of `halfSpaceBadSet` when `D ⊆ halfSpaceX n` and `0 < S`. -/
theorem mem_halfSpaceBadSet_iff_div [NeZero n] {D : Set (HeisenbergGroupN n)}
    (hD : D ⊆ halfSpaceX n) {p R₁ R₂ S : ℝ} (hS : 0 < S) {f : HeisenbergGroupN n → ℝ}
    {ξ : HeisenbergGroupN n} :
    ξ ∈ halfSpaceBadSet D p R₁ R₂ S f ↔
      ξ ∈ D ∧
        ENNReal.ofReal (2 ^ (p + 1) / (S * (ξ.x 0) ^ (homDimNat n - 1) * ‖horizProj ξ‖)) *
          (∫⁻ ξ' in halfSpaceNghd R₁ R₂ ξ ∩ D, ENNReal.ofReal (|f ξ - f ξ'| ^ p)) <
        ENNReal.ofReal (|f ξ| ^ p) := by
  rw [mem_halfSpaceBadSet_iff]
  refine and_congr_right fun hξD ↦ ?_
  have hx₁ : 0 < ξ.x 0 := mem_halfSpaceX_iff.mp (hD hξD)
  have hz : 0 < ‖horizProj ξ‖ := norm_horizProj_pos_of_mem_halfSpaceX (hD hξD)
  let W : ℝ := S * (ξ.x 0) ^ (homDimNat n - 1) * ‖horizProj ξ‖
  have hW : 0 < W := by dsimp only [W]; positivity
  have h2 : ENNReal.ofReal (2 ^ (p + 1)) = ENNReal.ofReal W * ENNReal.ofReal (2 ^ (p + 1) / W) := by
    rw [← ENNReal.ofReal_mul hW.le, mul_div_cancel₀ _ hW.ne']
  change ENNReal.ofReal (2 ^ (p + 1)) * _ < ENNReal.ofReal (W * |f ξ| ^ p) ↔
    ENNReal.ofReal (2 ^ (p + 1) / W) * _ < ENNReal.ofReal (|f ξ| ^ p)
  rw [h2, mul_assoc, ENNReal.ofReal_mul hW.le]
  exact ⟨fun h ↦ by by_contra hge; exact (not_le_of_gt h) (mul_le_mul_right (not_lt.mp hge) _),
    ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hW).ne' ENNReal.ofReal_ne_top⟩

/-- Borel measurability of `halfSpaceBadSet D p R₁ R₂ S f` when `D` and `f` are measurable. -/
theorem measurableSet_halfSpaceBadSet [NeZero n] {D : Set (HeisenbergGroupN n)}
    (hD : MeasurableSet D) {f : HeisenbergGroupN n → ℝ} (hf : Measurable f)
    (p R₁ R₂ S : ℝ) : MeasurableSet (halfSpaceBadSet D p R₁ R₂ S f) := by
  classical
  have hx0_cont : Continuous (fun ξ : HeisenbergGroupN n ↦ ξ.x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0).comp continuous_x
  let U : Set (HeisenbergGroupN n × HeisenbergGroupN n) :=
    {q | dist q.1 q.2 < R₁ * Real.sqrt (q.1.x 0) * Real.sqrt ‖horizProj q.1‖ ∧
      ‖horizProj q.2 - horizProj q.1‖ < R₂ * q.1.x 0} ∩ (Prod.snd ⁻¹' D)
  have hU : MeasurableSet U :=
    ((isOpen_lt (continuous_fst.dist continuous_snd)
      ((continuous_const.mul (Real.continuous_sqrt.comp (hx0_cont.comp continuous_fst))).mul
        (Real.continuous_sqrt.comp (continuous_norm.comp
          (continuous_horizProj.comp continuous_fst))))).inter
      (isOpen_lt (continuous_norm.comp ((continuous_horizProj.comp continuous_snd).sub
        (continuous_horizProj.comp continuous_fst)))
        (continuous_const.mul (hx0_cont.comp continuous_fst)))).measurableSet.inter
      (measurable_snd hD)
  let Φ : HeisenbergGroupN n × HeisenbergGroupN n → ℝ≥0∞ :=
    U.indicator fun q ↦ ENNReal.ofReal (|f q.1 - f q.2| ^ p)
  have hΦ : Measurable Φ :=
    (ENNReal.measurable_ofReal.comp ((continuous_abs.measurable.comp
      ((hf.comp measurable_fst).sub (hf.comp measurable_snd))).pow_const p)).indicator hU
  have hint_eq : ∀ ξ : HeisenbergGroupN n,
      (∫⁻ ξ' in halfSpaceNghd R₁ R₂ ξ ∩ D, ENNReal.ofReal (|f ξ - f ξ'| ^ p)) =
        ∫⁻ ξ', Φ (ξ, ξ') := fun ξ ↦ by
    rw [← lintegral_indicator ((measurableSet_halfSpaceNghd R₁ R₂ ξ).inter hD)]
    exact lintegral_congr fun ξ' ↦ by
      by_cases hmem : ξ' ∈ halfSpaceNghd R₁ R₂ ξ ∩ D <;>
        simp [Φ, hmem, show ((ξ, ξ') ∈ U) ↔ ξ' ∈ halfSpaceNghd R₁ R₂ ξ ∩ D from Iff.rfl]
  have hlhs_meas : Measurable (fun ξ : HeisenbergGroupN n ↦ ENNReal.ofReal (2 ^ (p + 1)) *
      ∫⁻ ξ' in halfSpaceNghd R₁ R₂ ξ ∩ D, ENNReal.ofReal (|f ξ - f ξ'| ^ p)) := by
    simp_rw [hint_eq]; exact measurable_const.mul hΦ.lintegral_prod_right'
  have hrhs_meas : Measurable (fun ξ : HeisenbergGroupN n ↦
      ENNReal.ofReal (S * (ξ.x 0) ^ (homDimNat n - 1) * ‖horizProj ξ‖ * |f ξ| ^ p)) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_const.mul (hx0_cont.measurable.pow_const (homDimNat n - 1))).mul
        (continuous_norm.comp continuous_horizProj).measurable).mul
        ((continuous_abs.measurable.comp hf).pow_const p))
  exact hD.inter (measurableSet_lt hlhs_meas hrhs_meas)

end BadSet

/-! ### 2. Good-Set Energy Estimate and Localized Chebyshev Shifting -/

section Properties
variable {n : ℕ}

/-- Weighted integral bound over the complement `D \ halfSpaceBadSet D p R₁ R₂ S f` in terms of the
horizontal-singular Gagliardo kernel when `((Q - 2 + s * p) / 2) ≤ α`. -/
theorem property_1 [NeZero n] {D : Set (HeisenbergGroupN n)} (hD_sub : D ⊆ halfSpaceX n)
    (hD : MeasurableSet D) {f : HeisenbergGroupN n → ℝ} (hf : Measurable f)
    {p s α R₁ R₂ S : ℝ} (hp : 0 < p) (hs : 0 < s)
    (hα : ((homDimNat n : ℝ) - 2 + s * p) / 2 ≤ α)
    (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hS : 0 < S) :
    ∫⁻ ξ in D \ halfSpaceBadSet D p R₁ R₂ S f,
        ENNReal.ofReal (|f ξ| ^ p / ((ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α)) ≤
      ENNReal.ofReal (2 ^ (p + 1) * R₁ ^ ((homDimNat n : ℝ) + s * p) * R₂ ^ α / S) *
        ∫⁻ ξ in D \ halfSpaceBadSet D p R₁ R₂ S f, ∫⁻ ξ' in D,
          ENNReal.ofReal (|f ξ - f ξ'| ^ p /
            (dist ξ ξ' ^ ((homDimNat n : ℝ) + s * p) * ‖horizProj ξ - horizProj ξ'‖ ^ α)) := by
  let Q : ℝ := homDimNat n
  have hQ_eq : Q = 2 * (n : ℝ) + 2 := by dsimp only [Q, homDimNat]; push_cast; ring
  have hn_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr NeZero.one_le
  have hsp : 0 < s * p := mul_pos hs hp
  have hQsp : 0 < Q + s * p := by linarith
  have hα_nn : 0 ≤ α := by linarith
  let C₀ : ℝ := 2 ^ (p + 1) * R₁ ^ (Q + s * p) * R₂ ^ α / S
  have hC₀_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  rw [← lintegral_const_mul' (ENNReal.ofReal C₀) _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (hD.diff (measurableSet_halfSpaceBadSet hD hf p R₁ R₂ S))
    fun ξ ⟨hξD, hξnotF⟩ ↦ ?_
  have hx₁ : 0 < ξ.x 0 := mem_halfSpaceX_iff.mp (hD_sub hξD)
  have hxz : ξ.x 0 ≤ ‖horizProj ξ‖ := x_zero_le_norm_horizProj ξ
  have hz : 0 < ‖horizProj ξ‖ := hx₁.trans_le hxz
  have hnot : ENNReal.ofReal (S * (ξ.x 0) ^ (homDimNat n - 1) * ‖horizProj ξ‖ * |f ξ| ^ p) ≤
      ENNReal.ofReal (2 ^ (p + 1)) *
        ∫⁻ ξ' in halfSpaceNghd R₁ R₂ ξ ∩ D, ENNReal.ofReal (|f ξ - f ξ'| ^ p) :=
    not_lt.mp fun hlt ↦ hξnotF ⟨hξD, hlt⟩
  let D₀ : ℝ := R₁ ^ (Q + s * p) * R₂ ^ α *
    (ξ.x 0) ^ (homDimNat n - 1) * ‖horizProj ξ‖ * ((ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α)
  have hD₀_pos : 0 < D₀ := by dsimp only [D₀]; positivity
  have hnat : ((ξ.x 0) ^ (homDimNat n - 1) : ℝ) = (ξ.x 0) ^ (Q - 1) := by
    rw [← show ((homDimNat n - 1 : ℕ) : ℝ) = Q - 1 by
      rw [show homDimNat n - 1 = 2 * n + 1 from rfl, hQ_eq]; push_cast; ring, Real.rpow_natCast]
  let θ : ℝ := α - (Q - 2 + s * p) / 2
  have hexp_le : (R₁ * Real.sqrt (ξ.x 0) * Real.sqrt ‖horizProj ξ‖) ^ (Q + s * p) *
      (R₂ * ξ.x 0) ^ α ≤ D₀ := by
    have hθ_le : (ξ.x 0) ^ θ ≤ ‖horizProj ξ‖ ^ θ :=
      Real.rpow_le_rpow hx₁.le hxz (by dsimp [θ]; linarith)
    rw [Real.mul_rpow (mul_nonneg hR₁.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _),
      Real.mul_rpow hR₁.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hx₁.le, ← Real.rpow_mul hz.le, Real.mul_rpow hR₂.le hx₁.le]
    have hx_eq : (ξ.x 0) ^ (1 / 2 * (Q + s * p)) * (ξ.x 0) ^ α =
        (ξ.x 0) ^ (Q - 1) * (ξ.x 0) ^ (s * p) * (ξ.x 0) ^ θ := by
      rw [← Real.rpow_add hx₁, ← Real.rpow_add hx₁, ← Real.rpow_add hx₁]; congr 1; dsimp [θ]; ring
    have hz_eq : ‖horizProj ξ‖ ^ θ * ‖horizProj ξ‖ ^ (1 / 2 * (Q + s * p)) =
        ‖horizProj ξ‖ * ‖horizProj ξ‖ ^ α := by
      rw [← Real.rpow_add hz, show θ + 1 / 2 * (Q + s * p) = 1 + α by dsimp [θ]; ring,
        Real.rpow_add hz, Real.rpow_one]
    dsimp only [D₀]; rw [hnat]
    calc R₁ ^ (Q + s * p) * (ξ.x 0) ^ (1 / 2 * (Q + s * p)) *
            ‖horizProj ξ‖ ^ (1 / 2 * (Q + s * p)) * (R₂ ^ α * (ξ.x 0) ^ α)
        = R₁ ^ (Q + s * p) * R₂ ^ α * ((ξ.x 0) ^ (Q - 1) * (ξ.x 0) ^ (s * p)) *
            ((ξ.x 0) ^ θ * ‖horizProj ξ‖ ^ (1 / 2 * (Q + s * p))) := by
          linear_combination
            R₁ ^ (Q + s * p) * R₂ ^ α * ‖horizProj ξ‖ ^ (1 / 2 * (Q + s * p)) * hx_eq
      _ ≤ R₁ ^ (Q + s * p) * R₂ ^ α * ((ξ.x 0) ^ (Q - 1) * (ξ.x 0) ^ (s * p)) *
            (‖horizProj ξ‖ ^ θ * ‖horizProj ξ‖ ^ (1 / 2 * (Q + s * p))) := by gcongr
      _ = R₁ ^ (Q + s * p) * R₂ ^ α * (ξ.x 0) ^ (Q - 1) * ‖horizProj ξ‖ *
            ((ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α) := by rw [hz_eq]; ring
  have hae : ∀ᵐ ξ' ∂(volume.restrict (halfSpaceNghd R₁ R₂ ξ ∩ D)),
      ENNReal.ofReal (|f ξ - f ξ'| ^ p / D₀) ≤
        ENNReal.ofReal (|f ξ - f ξ'| ^ p /
          (dist ξ ξ' ^ (Q + s * p) * ‖horizProj ξ - horizProj ξ'‖ ^ α)) := by
    filter_upwards [ae_horizProj_ne (halfSpaceNghd R₁ R₂ ξ ∩ D) ξ,
      ae_restrict_mem ((measurableSet_halfSpaceNghd R₁ R₂ ξ).inter hD)] with ξ' hne ⟨hnghd, _⟩
    have hz' : 0 < ‖horizProj ξ - horizProj ξ'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    have hd' : 0 < dist ξ ξ' := hz'.trans_le (norm_horizProj_sub_le_dist ξ ξ')
    have hden_le : dist ξ ξ' ^ (Q + s * p) * ‖horizProj ξ - horizProj ξ'‖ ^ α ≤ D₀ :=
      (mul_le_mul (Real.rpow_le_rpow hd'.le hnghd.1.le hQsp.le)
        (Real.rpow_le_rpow hz'.le (norm_sub_rev (horizProj ξ) (horizProj ξ') ▸ hnghd.2.le) hα_nn)
        (by positivity) (by positivity)).trans hexp_le
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity)
      (mul_pos (Real.rpow_pos_of_pos hd' _) (Real.rpow_pos_of_pos hz' _)) hden_le)
  have hint_le : ENNReal.ofReal D₀⁻¹ *
      (∫⁻ ξ' in halfSpaceNghd R₁ R₂ ξ ∩ D, ENNReal.ofReal (|f ξ - f ξ'| ^ p)) ≤
      ∫⁻ ξ' in D, ENNReal.ofReal (|f ξ - f ξ'| ^ p /
        (dist ξ ξ' ^ (Q + s * p) * ‖horizProj ξ - horizProj ξ'‖ ^ α)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_congr fun ξ' ↦ by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hD₀_pos.le), inv_mul_eq_div]]
    exact (lintegral_mono_ae hae).trans (lintegral_mono_set inter_subset_right)
  have hlhs_eq : ENNReal.ofReal (|f ξ| ^ p / ((ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α)) =
      ENNReal.ofReal (C₀ / 2 ^ (p + 1) * D₀⁻¹) *
        ENNReal.ofReal (S * (ξ.x 0) ^ (homDimNat n - 1) * ‖horizProj ξ‖ * |f ξ| ^ p) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [C₀, D₀]
    have : R₁ ^ (Q + s * p) ≠ 0 := (Real.rpow_pos_of_pos hR₁ _).ne'
    have : R₂ ^ α ≠ 0 := (Real.rpow_pos_of_pos hR₂ _).ne'
    have : (ξ.x 0) ^ (homDimNat n - 1) ≠ 0 := pow_ne_zero _ hx₁.ne'
    have : (ξ.x 0) ^ (s * p) ≠ 0 := (Real.rpow_pos_of_pos hx₁ _).ne'
    have : ‖horizProj ξ‖ ^ α ≠ 0 := (Real.rpow_pos_of_pos hz _).ne'
    have : (2 : ℝ) ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
    field_simp
  calc ENNReal.ofReal (|f ξ| ^ p / ((ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α))
      ≤ ENNReal.ofReal (C₀ / 2 ^ (p + 1) * D₀⁻¹) *
          (ENNReal.ofReal (2 ^ (p + 1)) *
            ∫⁻ ξ' in halfSpaceNghd R₁ R₂ ξ ∩ D, ENNReal.ofReal (|f ξ - f ξ'| ^ p)) := by
        rw [hlhs_eq]; exact mul_le_mul_right hnot _
    _ = ENNReal.ofReal C₀ * (ENNReal.ofReal D₀⁻¹ *
          ∫⁻ ξ' in halfSpaceNghd R₁ R₂ ξ ∩ D, ENNReal.ofReal (|f ξ - f ξ'| ^ p)) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2
        have : (2 : ℝ) ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
        rw [← ENNReal.ofReal_mul hC₀_nn]; congr 1; field_simp
    _ ≤ ENNReal.ofReal C₀ * ∫⁻ ξ' in D, ENNReal.ofReal (|f ξ - f ξ'| ^ p /
          (dist ξ ξ' ^ (Q + s * p) * ‖horizProj ξ - horizProj ξ'‖ ^ α)) :=
        mul_le_mul_right hint_le _

/-- Localized Chebyshev measure lower bound on `nearLevelSet f E ξ` for `ξ` in
`halfSpaceBadSet D p R₁ R₂ S f`. -/
theorem property_2 [NeZero n] {D E : Set (HeisenbergGroupN n)} {p R₁ R₂ S : ℝ}
    {f : HeisenbergGroupN n → ℝ} {ξ : HeisenbergGroupN n}
    (hD : D ⊆ halfSpaceX n) (hp : 0 < p) (hS : 0 < S) (hf : Measurable f) (hE : MeasurableSet E)
    (hξ : ξ ∈ halfSpaceBadSet D p R₁ R₂ S f) (hE_sub : E ⊆ halfSpaceNghd R₁ R₂ ξ ∩ D)
    (hE_vol : ENNReal.ofReal (S * (ξ.x 0) ^ (homDimNat n - 1) * ‖horizProj ξ‖) ≤ volume E) :
    (volume E).toReal - S * (ξ.x 0) ^ (homDimNat n - 1) * ‖horizProj ξ‖ / 2 ≤
        (volume (nearLevelSet f E ξ)).toReal ∧
      volume E / 2 ≤ volume (nearLevelSet f E ξ) := by
  have hx₁ : 0 < ξ.x 0 := mem_halfSpaceX_iff.mp (hD hξ.1)
  have hz : 0 < ‖horizProj ξ‖ := norm_horizProj_pos_of_mem_halfSpaceX (hD hξ.1)
  have hfξ : 0 < |f ξ| := abs_pos_of_mem_halfSpaceBadSet hp hξ
  let W : ℝ := S * (ξ.x 0) ^ (homDimNat n - 1) * ‖horizProj ξ‖
  have hW_pos : 0 < W := by dsimp only [W]; positivity
  let E_star : Set (HeisenbergGroupN n) := nearLevelSet f E ξ
  have hEstar_meas : MeasurableSet E_star := measurableSet_nearLevelSet hf hE ξ
  have hE_lt_top : volume E < ⊤ :=
    (measure_mono (hE_sub.trans inter_subset_left)).trans_lt (volume_halfSpaceNghd_lt_top R₁ R₂ ξ)
  have hEstar_lt_top : volume E_star < ⊤ :=
    (measure_mono (nearLevelSet_subset f E ξ)).trans_lt hE_lt_top
  have hpt : ∀ ξ' ∈ E \ E_star,
      ENNReal.ofReal (2 * |f ξ| ^ p) ≤
        ENNReal.ofReal (2 ^ (p + 1)) * ENNReal.ofReal (|f ξ - f ξ'| ^ p) := fun ξ' ⟨hξ'E, hnot⟩ ↦ by
    have hdiff : |f ξ| / 2 ≤ |f ξ - f ξ'| := by
      refine le_trans ?_ (abs_abs_sub_abs_le_abs_sub (f ξ) (f ξ'))
      by_contra hlt; obtain ⟨h1, h2⟩ := abs_lt.mp (not_le.mp hlt)
      exact hnot (mem_nearLevelSet_iff.mpr ⟨hξ'E, by linarith, by linarith⟩)
    have hrpow : (|f ξ| / 2) ^ p ≤ |f ξ - f ξ'| ^ p := Real.rpow_le_rpow (by positivity) hdiff hp.le
    rw [Real.div_rpow (abs_nonneg _) zero_le_two p, div_le_iff₀ (by positivity)] at hrpow
    rw [← ENNReal.ofReal_mul (by positivity)]; refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_add zero_lt_two, Real.rpow_one]; linarith
  let A : ℝ := 2 * |f ξ| ^ p
  have hA_pos : 0 < A := by dsimp only [A]; positivity
  have hcompl_mul : volume (E \ E_star) * ENNReal.ofReal A ≤
      ENNReal.ofReal (W / 2) * ENNReal.ofReal A := by
    calc volume (E \ E_star) * ENNReal.ofReal A
        = ∫⁻ _ in E \ E_star, ENNReal.ofReal A := by
          rw [lintegral_const, Measure.restrict_apply_univ, mul_comm]
      _ ≤ ∫⁻ ξ' in halfSpaceNghd R₁ R₂ ξ ∩ D,
            ENNReal.ofReal (2 ^ (p + 1)) * ENNReal.ofReal (|f ξ - f ξ'| ^ p) :=
          (setLIntegral_mono' (hE.diff hEstar_meas) hpt).trans
            (lintegral_mono_set (sdiff_subset.trans hE_sub))
      _ = ENNReal.ofReal (2 ^ (p + 1)) *
            ∫⁻ ξ' in halfSpaceNghd R₁ R₂ ξ ∩ D, ENNReal.ofReal (|f ξ - f ξ'| ^ p) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (W * |f ξ| ^ p) := hξ.2.le
      _ = ENNReal.ofReal (W / 2) * ENNReal.ofReal A := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [A]; ring
  have hcompl_le : volume (E \ E_star) ≤ ENNReal.ofReal (W / 2) := by
    by_contra hgt
    exact (not_le_of_gt (ENNReal.mul_lt_mul_left (ENNReal.ofReal_pos.mpr hA_pos).ne'
      ENNReal.ofReal_ne_top (not_le.mp hgt))) hcompl_mul
  have hvol_le : volume E ≤ volume E_star + ENNReal.ofReal (W / 2) := by
    conv_lhs => rw [← Set.union_sdiff_cancel (nearLevelSet_subset f E ξ)]
    rw [measure_union disjoint_sdiff_self_right (hE.diff hEstar_meas)]; gcongr
  refine ⟨?_, ?_⟩
  · have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hEstar_lt_top.ne,
      ENNReal.ofReal_ne_top⟩) hvol_le
    rw [ENNReal.toReal_add hEstar_lt_top.ne ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity)] at htr
    linarith
  · have hhalf : ENNReal.ofReal (W / 2) ≤ volume E / 2 := by
      rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
      exact ENNReal.div_le_div_right hE_vol 2
    exact (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top hE_lt_top.ne (by norm_num))).mp
      ((ENNReal.add_halves (volume E)).symm ▸ hvol_le.trans (by gcongr))

/-- Weighted integral shifting inequality from `E₁ ∩ halfSpaceBadSet D p R₁ R₂ S f` to a companion
subset `E₂` contained in `halfSpaceNghd R₁ R₂ ξ ∩ D` with volume at least `S * x₁^(Q - 1) * ‖z‖`. -/
theorem property_3 [NeZero n] {D E₁ E₂ : Set (HeisenbergGroupN n)} {p s α R₁ R₂ S : ℝ}
    {f : HeisenbergGroupN n → ℝ}
    (hD_sub : D ⊆ halfSpaceX n) (hD_meas : MeasurableSet D)
    (hp : 0 < p) (hs : 0 < s) (hα : 0 ≤ α) (hS : 0 < S)
    (hf : Measurable f) (hE₁_meas : MeasurableSet E₁) (hE₂_meas : MeasurableSet E₂)
    (hE₁_sub : E₁ ⊆ D) (hE₁_vol : volume E₁ ≠ ⊤)
    (hw_inf : 0 < sInf ((fun ξ ↦ (ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α) '' E₁))
    (hf_bdd : BddAbove ((fun ξ ↦ |f ξ|) '' (E₁ ∩ halfSpaceBadSet D p R₁ R₂ S f)))
    (hE₂ : ∀ ξ ∈ E₁, E₂ ⊆ halfSpaceNghd R₁ R₂ ξ ∩ D ∧
      ENNReal.ofReal (S * (ξ.x 0) ^ (homDimNat n - 1) * ‖horizProj ξ‖) ≤ volume E₂) :
    ∫⁻ ξ in E₁ ∩ halfSpaceBadSet D p R₁ R₂ S f,
        ENNReal.ofReal (|f ξ| ^ p / ((ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α)) ≤
      ENNReal.ofReal (2 ^ (p + 1) * ((volume E₁).toReal / (volume E₂).toReal) *
        (sSup ((fun ξ' ↦ (ξ'.x 0) ^ (s * p) * ‖horizProj ξ'‖ ^ α) '' E₂) /
          sInf ((fun ξ ↦ (ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α) '' E₁))) *
      ∫⁻ ξ' in E₂, ENNReal.ofReal (|f ξ'| ^ p / ((ξ'.x 0) ^ (s * p) * ‖horizProj ξ'‖ ^ α)) := by
  let F : Set (HeisenbergGroupN n) := halfSpaceBadSet D p R₁ R₂ S f
  let w : HeisenbergGroupN n → ℝ := fun ξ ↦ (ξ.x 0) ^ (s * p) * ‖horizProj ξ‖ ^ α
  rcases (E₁ ∩ F).eq_empty_or_nonempty with hemp | ⟨ξ₀, hξ₀⟩
  · change ∫⁻ ξ in E₁ ∩ F, _ ≤ _; rw [hemp, setLIntegral_empty]; exact zero_le
  · by_cases hvE₁0 : volume E₁ = 0
    · change ∫⁻ ξ in E₁ ∩ F, _ ≤ _
      rw [setLIntegral_measure_zero _ _ (measure_mono_null inter_subset_left hvE₁0)]; exact zero_le
    · have hvE₁_pos : 0 < (volume E₁).toReal := ENNReal.toReal_pos hvE₁0 hE₁_vol
      obtain ⟨hE₂_sub₀, hE₂_vol₀⟩ := hE₂ ξ₀ hξ₀.1
      have hx₁₀ : 0 < ξ₀.x 0 := mem_halfSpaceX_iff.mp (hD_sub (hE₁_sub hξ₀.1))
      have hz₀ : 0 < ‖horizProj ξ₀‖ :=
        norm_horizProj_pos_of_mem_halfSpaceX (hD_sub (hE₁_sub hξ₀.1))
      have hvE₂_pos_enn : 0 < volume E₂ :=
        (ENNReal.ofReal_pos.mpr (by positivity)).trans_le hE₂_vol₀
      have hvE₂_lt_top : volume E₂ < ⊤ :=
        (measure_mono (hE₂_sub₀.trans inter_subset_left)).trans_lt
          (volume_halfSpaceNghd_lt_top R₁ R₂ ξ₀)
      have hvE₂_pos : 0 < (volume E₂).toReal :=
        ENNReal.toReal_pos hvE₂_pos_enn.ne' hvE₂_lt_top.ne
      have hE₂_ne : E₂.Nonempty := nonempty_of_measure_ne_zero hvE₂_pos_enn.ne'
      have hsp : 0 < s * p := mul_pos hs hp
      have hw_bdd_above : BddAbove (w '' E₂) := by
        let B : ℝ := ‖horizProj ξ₀‖ + |R₂| * ξ₀.x 0
        refine ⟨B ^ (s * p) * B ^ α, ?_⟩
        rintro _ ⟨ξ', hξ', rfl⟩
        have hξ'D : ξ' ∈ halfSpaceX n := hD_sub (hE₂_sub₀ hξ').2
        have hx' : 0 < ξ'.x 0 := mem_halfSpaceX_iff.mp hξ'D
        have hz'_le : ‖horizProj ξ'‖ ≤ B := by
          dsimp only [B]
          linarith [(hE₂_sub₀ hξ').1.2, norm_sub_norm_le (horizProj ξ') (horizProj ξ₀),
            mul_le_mul_of_nonneg_right (le_abs_self R₂) hx₁₀.le]
        exact mul_le_mul (Real.rpow_le_rpow hx'.le ((x_zero_le_norm_horizProj ξ').trans hz'_le)
          hsp.le) (Real.rpow_le_rpow (norm_nonneg _) hz'_le hα) (by positivity) (by positivity)
      have hw_sup_pos : 0 < sSup (w '' E₂) := by
        obtain ⟨ξ'₀, hξ'₀⟩ := hE₂_ne
        have hξ'D : ξ'₀ ∈ halfSpaceX n := hD_sub (hE₂_sub₀ hξ'₀).2
        exact (mul_pos (Real.rpow_pos_of_pos (mem_halfSpaceX_iff.mp hξ'D) _)
          (Real.rpow_pos_of_pos (norm_horizProj_pos_of_mem_halfSpaceX hξ'D) _)).trans_le
          (le_csSup hw_bdd_above ⟨ξ'₀, hξ'₀, rfl⟩)
      have hw_bdd_below : BddBelow (w '' E₁) := ⟨0, by
        rintro _ ⟨ξ, hξ, rfl⟩
        exact mul_nonneg (Real.rpow_nonneg (mem_halfSpaceX_iff.mp (hD_sub (hE₁_sub hξ))).le _)
          (Real.rpow_nonneg (norm_nonneg _) _)⟩
      let M : ℝ := sSup ((fun ξ ↦ |f ξ|) '' (E₁ ∩ F))
      have hM_pos : 0 < M :=
        (abs_pos_of_mem_halfSpaceBadSet hp hξ₀.2).trans_le (le_csSup hf_bdd ⟨ξ₀, hξ₀, rfl⟩)
      let K : ℝ := 2 ^ (p + 1) * ((volume E₁).toReal / (volume E₂).toReal) *
        (sSup (w '' E₂) / sInf (w '' E₁))
      have hK_pos : 0 < K := by dsimp only [K]; positivity
      have hEF_meas : MeasurableSet (E₁ ∩ F) :=
        hE₁_meas.inter (measurableSet_halfSpaceBadSet hD_meas hf p R₁ R₂ S)
      have hlhs_le : ∫⁻ ξ in E₁ ∩ F, ENNReal.ofReal (|f ξ| ^ p / w ξ) ≤
          ENNReal.ofReal (M ^ p / sInf (w '' E₁) * (volume E₁).toReal) := by
        calc ∫⁻ ξ in E₁ ∩ F, ENNReal.ofReal (|f ξ| ^ p / w ξ)
            ≤ ∫⁻ _ in E₁ ∩ F, ENNReal.ofReal (M ^ p / sInf (w '' E₁)) :=
              setLIntegral_mono' hEF_meas fun ξ hξ ↦ by
                have hf_le := Real.rpow_le_rpow (abs_nonneg _) (le_csSup hf_bdd ⟨ξ, hξ, rfl⟩) hp.le
                have hw_ge := csInf_le hw_bdd_below ⟨ξ, hξ.1, rfl⟩
                exact ENNReal.ofReal_le_ofReal
                  ((div_le_div_of_nonneg_right hf_le (hw_inf.trans_le hw_ge).le).trans
                    (div_le_div_of_nonneg_left (by positivity) hw_inf hw_ge))
          _ ≤ ENNReal.ofReal (M ^ p / sInf (w '' E₁)) * volume E₁ := by
              rw [lintegral_const, Measure.restrict_apply_univ]
              exact mul_le_mul_right (measure_mono inter_subset_left) _
          _ = ENNReal.ofReal (M ^ p / sInf (w '' E₁) * (volume E₁).toReal) := by
              conv_lhs => rw [← ENNReal.ofReal_toReal hE₁_vol]
              rw [← ENNReal.ofReal_mul (by positivity)]
      let I₂ : ℝ≥0∞ := ∫⁻ ξ' in E₂, ENNReal.ofReal (|f ξ'| ^ p / w ξ')
      change ∫⁻ ξ in E₁ ∩ F, ENNReal.ofReal (|f ξ| ^ p / w ξ) ≤ ENNReal.ofReal K * I₂
      by_cases hI₂_top : I₂ = ⊤
      · rw [hI₂_top, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK_pos).ne']; exact le_top
      · have hR_ne_top : ENNReal.ofReal K * I₂ ≠ ⊤ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI₂_top
        have heta : ∀ η : ℝ, 1 < η →
            ∫⁻ ξ in E₁ ∩ F, ENNReal.ofReal (|f ξ| ^ p / w ξ) ≤
              ENNReal.ofReal (η ^ p) * (ENNReal.ofReal K * I₂) := fun η hη ↦ by
          have hη_pos : 0 < η := zero_lt_one.trans hη
          obtain ⟨_, ⟨ξ_η, hξ_η, rfl⟩, hlt_η⟩ :=
            exists_lt_of_lt_csSup (Set.Nonempty.image _ ⟨ξ₀, hξ₀⟩) (div_lt_self hM_pos hη)
          have hM_le : M ≤ η * |f ξ_η| := by linarith [(div_lt_iff₀ hη_pos).mp hlt_η]
          obtain ⟨hE₂_sub_η, hE₂_vol_η⟩ := hE₂ ξ_η hξ_η.1
          have hv_half : ENNReal.ofReal ((volume E₂).toReal / 2) ≤ volume (nearLevelSet f E₂ ξ_η) :=
            by
              rw [ENNReal.ofReal_div_of_pos zero_lt_two, ENNReal.ofReal_toReal hvE₂_lt_top.ne,
                ENNReal.ofReal_ofNat]
              exact (property_2 hD_sub hp hS hf hE₂_meas hξ_η.2 hE₂_sub_η hE₂_vol_η).2
          have hI₂_ge : ENNReal.ofReal ((M / (2 * η)) ^ p / sSup (w '' E₂)) *
              ENNReal.ofReal ((volume E₂).toReal / 2) ≤ I₂ := by
            calc ENNReal.ofReal ((M / (2 * η)) ^ p / sSup (w '' E₂)) *
                  ENNReal.ofReal ((volume E₂).toReal / 2)
                ≤ ∫⁻ _ in nearLevelSet f E₂ ξ_η,
                    ENNReal.ofReal ((M / (2 * η)) ^ p / sSup (w '' E₂)) := by
                  rw [lintegral_const, Measure.restrict_apply_univ]
                  exact mul_le_mul_right hv_half _
              _ ≤ ∫⁻ ξ' in nearLevelSet f E₂ ξ_η, ENNReal.ofReal (|f ξ'| ^ p / w ξ') :=
                  setLIntegral_mono' (measurableSet_nearLevelSet hf hE₂_meas ξ_η) fun ξ' hξ' ↦ by
                    obtain ⟨hξ'E₂, hξ'low, _⟩ := mem_nearLevelSet_iff.mp hξ'
                    have hfp : (M / (2 * η)) ^ p ≤ |f ξ'| ^ p := Real.rpow_le_rpow (by positivity)
                      (by rw [div_le_iff₀ (by positivity)]; nlinarith) hp.le
                    have hw_le : w ξ' ≤ sSup (w '' E₂) := le_csSup hw_bdd_above ⟨ξ', hξ'E₂, rfl⟩
                    have hξ'D : ξ' ∈ halfSpaceX n := hD_sub (hE₂_sub_η hξ'E₂).2
                    have hw'_pos : 0 < w ξ' := mul_pos
                      (Real.rpow_pos_of_pos (mem_halfSpaceX_iff.mp hξ'D) _)
                      (Real.rpow_pos_of_pos (norm_horizProj_pos_of_mem_halfSpaceX hξ'D) _)
                    exact ENNReal.ofReal_le_ofReal
                      ((div_le_div_of_nonneg_right hfp hw_sup_pos.le).trans
                        (div_le_div_of_nonneg_left (by positivity) hw'_pos hw_le))
              _ ≤ I₂ := lintegral_mono_set (nearLevelSet_subset f E₂ ξ_η)
          have halg : ENNReal.ofReal (M ^ p / sInf (w '' E₁) * (volume E₁).toReal) =
              ENNReal.ofReal (η ^ p) * ENNReal.ofReal K *
                (ENNReal.ofReal ((M / (2 * η)) ^ p / sSup (w '' E₂)) *
                  ENNReal.ofReal ((volume E₂).toReal / 2)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]; congr 1; dsimp only [K]
            rw [Real.div_rpow hM_pos.le (by positivity) p, Real.mul_rpow zero_le_two hη_pos.le,
              Real.rpow_add zero_lt_two p 1, Real.rpow_one]
            have : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two p).ne'
            have : η ^ p ≠ 0 := (Real.rpow_pos_of_pos hη_pos p).ne'
            have : (volume E₂).toReal ≠ 0 := hvE₂_pos.ne'
            have : sSup (w '' E₂) ≠ 0 := hw_sup_pos.ne'
            have : sInf (w '' E₁) ≠ 0 := hw_inf.ne'
            field_simp
          exact hlhs_le.trans ((halg ▸ mul_assoc _ _ _) ▸
            mul_le_mul_right (mul_le_mul_right hI₂_ge _) _)
        have htend : Tendsto (fun η : ℝ ↦ ENNReal.ofReal (η ^ p) * (ENNReal.ofReal K * I₂))
            (𝓝[>] 1) (𝓝 (ENNReal.ofReal ((1 : ℝ) ^ p) * (ENNReal.ofReal K * I₂))) :=
          ENNReal.Tendsto.mul_const
            ((ENNReal.continuous_ofReal.comp
              (Real.continuous_rpow_const hp.le)).continuousWithinAt.tendsto)
            (Or.inr hR_ne_top)
        simpa using ge_of_tendsto htend (eventually_nhdsWithin_of_forall heta)

end Properties

/-! ### 3. Transverse Base Space, Prisms, Truncated Half-Space, and Dyadic $x_1$-Slices -/

section PrismsAndSlices
variable {n : ℕ}

/-- Transverse coordinate space $\Omega_{x_1} = \mathbb{R}^{n-1} \times \mathbb{R}^n \times
\mathbb{R}$ recording $(x_2, \dots, x_n, y_1, \dots, y_n, \tau)$. -/
abbrev HorizBase (n : ℕ) : Type := ({i : Fin n // i.1 ≠ 0} → ℝ) × (Fin n → ℝ) × ℝ

/-- Projection `ξ = (x, y, τ) ↦ ((x_i)_{i.1 ≠ 0}, y, τ)` onto `HorizBase n`. -/
def baseProj (ξ : HeisenbergGroupN n) : HorizBase n := (fun i ↦ ξ.x i.1, fun j ↦ ξ.y j, ξ.τ)

/-- Definitional unfolding of `baseProj`. -/
theorem baseProj_def (ξ : HeisenbergGroupN n) :
    baseProj ξ = (fun i ↦ ξ.x i.1, fun j ↦ ξ.y j, ξ.τ) := by rfl

/-- Continuity of `baseProj` on `HeisenbergGroupN n`. -/
theorem continuous_baseProj : Continuous (baseProj (n := n)) :=
  (continuous_pi fun i : {i : Fin n // i.1 ≠ 0} ↦
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i.1).comp continuous_x).prodMk
    ((continuous_pi fun j : Fin n ↦
      (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp continuous_y).prodMk continuous_τ)

/-- Prism $\mathcal{Q}(E, \rho) = \{\xi \in \mathbb{H}^n : \mathrm{baseProj}(\xi) \in E\ \text{and}\
0 < x_1 < \rho\}$. -/
def halfSpacePrism [NeZero n] (E : Set (HorizBase n)) (ρ : ℝ) : Set (HeisenbergGroupN n) :=
  {ξ | baseProj ξ ∈ E ∧ 0 < ξ.x 0 ∧ ξ.x 0 < ρ}

/-- Definitional unfolding of `halfSpacePrism`. -/
theorem halfSpacePrism_def [NeZero n] (E : Set (HorizBase n)) (ρ : ℝ) :
    halfSpacePrism E ρ = {ξ | baseProj ξ ∈ E ∧ 0 < ξ.x 0 ∧ ξ.x 0 < ρ} := by rfl

@[simp, grind =] theorem mem_halfSpacePrism_iff [NeZero n] {E : Set (HorizBase n)} {ρ : ℝ}
    {ξ : HeisenbergGroupN n} :
    ξ ∈ halfSpacePrism E ρ ↔ baseProj ξ ∈ E ∧ 0 < ξ.x 0 ∧ ξ.x 0 < ρ := by rfl

/-- Centered open transverse cube $L(\rho) = (-\rho/2, \rho/2)^{2n-1}$. -/
def baseCube (n : ℕ) (ρ : ℝ) : Set (({i : Fin n // i.1 ≠ 0} → ℝ) × (Fin n → ℝ)) :=
  {w | (∀ i, |w.1 i| < ρ / 2) ∧ ∀ j, |w.2 j| < ρ / 2}

/-- Definitional unfolding of `baseCube`. -/
theorem baseCube_def (n : ℕ) (ρ : ℝ) :
    baseCube n ρ = {w | (∀ i, |w.1 i| < ρ / 2) ∧ ∀ j, |w.2 j| < ρ / 2} := by rfl

/-- Centered open anisotropic base box $K(\rho) = L(\rho) \times (-\rho^2/2, \rho^2/2)$. -/
def baseBox (n : ℕ) (ρ : ℝ) : Set (HorizBase n) :=
  {q | (q.1, q.2.1) ∈ baseCube n ρ ∧ |q.2.2| < ρ ^ 2 / 2}

/-- Definitional unfolding of `baseBox`. -/
theorem baseBox_def (n : ℕ) (ρ : ℝ) :
    baseBox n ρ = {q | (q.1, q.2.1) ∈ baseCube n ρ ∧ |q.2.2| < ρ ^ 2 / 2} := by rfl

/-- Truncated half-space prism $\mathcal{Q}(\rho) = \mathcal{Q}(K(\rho), \rho)$. -/
def truncHalfSpace [NeZero n] (ρ : ℝ) : Set (HeisenbergGroupN n) :=
  halfSpacePrism (baseBox n ρ) ρ

/-- Definitional unfolding of `truncHalfSpace`. -/
theorem truncHalfSpace_def [NeZero n] (ρ : ℝ) :
    truncHalfSpace (n := n) ρ = halfSpacePrism (baseBox n ρ) ρ := by rfl

/-- Every `truncHalfSpace ρ` is contained in `halfSpaceX n`. -/
theorem truncHalfSpace_subset_halfSpaceX [NeZero n] (ρ : ℝ) :
    truncHalfSpace (n := n) ρ ⊆ halfSpaceX n := fun _ h ↦ mem_halfSpaceX_iff.mpr h.2.1

private theorem isOpen_halfSpacePrism_baseBox [NeZero n] (ρ r : ℝ) :
    IsOpen (halfSpacePrism (baseBox n ρ) r) := by
  have hx0 : Continuous (fun ξ : HeisenbergGroupN n ↦ ξ.x 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) 0).comp continuous_x
  have h1 : IsOpen {ξ : HeisenbergGroupN n | ∀ i : {i : Fin n // i.1 ≠ 0}, |ξ.x i.1| < ρ / 2} := by
    rw [Set.ofPred_forall]; refine isOpen_iInter_of_finite fun i ↦ ?_
    have hc : Continuous (fun ξ : HeisenbergGroupN n ↦ |ξ.x i.1|) :=
      continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i.1).comp continuous_x)
    exact isOpen_lt hc continuous_const
  have h2 : IsOpen {ξ : HeisenbergGroupN n | ∀ j : Fin n, |ξ.y j| < ρ / 2} := by
    rw [Set.ofPred_forall]; refine isOpen_iInter_of_finite fun j ↦ ?_
    have hc : Continuous (fun ξ : HeisenbergGroupN n ↦ |ξ.y j|) :=
      continuous_abs.comp ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) j).comp continuous_y)
    exact isOpen_lt hc continuous_const
  have h3 : IsOpen {ξ : HeisenbergGroupN n | |ξ.τ| < ρ ^ 2 / 2 ∧ 0 < ξ.x 0 ∧ ξ.x 0 < r} :=
    (isOpen_lt (continuous_abs.comp continuous_τ) continuous_const).inter
      ((isOpen_lt continuous_const hx0).inter (isOpen_lt hx0 continuous_const))
  convert (h1.inter h2).inter h3 using 1
  ext ξ; simp [halfSpacePrism_def, baseBox_def, baseCube_def, baseProj_def, and_assoc]

/-- `truncHalfSpace ρ` is an open subset of `HeisenbergGroupN n`. -/
theorem isOpen_truncHalfSpace [NeZero n] (ρ : ℝ) : IsOpen (truncHalfSpace (n := n) ρ) :=
  isOpen_halfSpacePrism_baseBox ρ ρ

/-- `truncHalfSpace ρ` is Borel measurable. -/
theorem measurableSet_truncHalfSpace [NeZero n] (ρ : ℝ) :
    MeasurableSet (truncHalfSpace (n := n) ρ) := (isOpen_truncHalfSpace ρ).measurableSet

/-- Dyadic $x_1$-slice $\mathcal{A}_j = \mathcal{Q}(K(\rho), \rho / 2^j) \setminus
\mathcal{Q}(K(\rho), \rho / 2^{j+1})$. -/
noncomputable def xSlice [NeZero n] (ρ : ℝ) (j : ℕ) : Set (HeisenbergGroupN n) :=
  halfSpacePrism (baseBox n ρ) (ρ / 2 ^ j) \ halfSpacePrism (baseBox n ρ) (ρ / 2 ^ (j + 1))

/-- Definitional unfolding of `xSlice`. -/
theorem xSlice_def [NeZero n] (ρ : ℝ) (j : ℕ) :
    xSlice (n := n) ρ j = halfSpacePrism (baseBox n ρ) (ρ / 2 ^ j) \
      halfSpacePrism (baseBox n ρ) (ρ / 2 ^ (j + 1)) := by rfl

/-- Explicit coordinate characterization of `xSlice ρ j` for `0 < ρ`. -/
theorem mem_xSlice_iff [NeZero n] {ρ : ℝ} (hρ : 0 < ρ) {j : ℕ} {ξ : HeisenbergGroupN n} :
    ξ ∈ xSlice ρ j ↔
      baseProj ξ ∈ baseBox n ρ ∧ ρ / 2 ^ (j + 1) ≤ ξ.x 0 ∧ ξ.x 0 < ρ / 2 ^ j := by
  rw [xSlice_def, Set.mem_sdiff, mem_halfSpacePrism_iff, mem_halfSpacePrism_iff]
  exact ⟨fun ⟨⟨hb, hx0, hlt⟩, hnot⟩ ↦ ⟨hb, not_lt.mp fun h2 ↦ hnot ⟨hb, hx0, h2⟩, hlt⟩,
    fun ⟨hb, hge, hlt⟩ ↦ ⟨⟨hb, (by positivity : 0 < ρ / 2 ^ (j + 1)).trans_le hge, hlt⟩,
      fun h2 ↦ not_lt_of_ge hge h2.2.2⟩⟩

/-- Every dyadic slice `xSlice ρ j` is Borel measurable. -/
theorem measurableSet_xSlice [NeZero n] (ρ : ℝ) (j : ℕ) :
    MeasurableSet (xSlice (n := n) ρ j) :=
  (isOpen_halfSpacePrism_baseBox ρ _).measurableSet.diff
    (isOpen_halfSpacePrism_baseBox ρ _).measurableSet

/-- For `0 ≤ ρ`, every `xSlice ρ j` is contained in `truncHalfSpace ρ`. -/
theorem xSlice_subset_truncHalfSpace [NeZero n] {ρ : ℝ} (hρ : 0 ≤ ρ) (j : ℕ) :
    xSlice (n := n) ρ j ⊆ truncHalfSpace ρ := fun _ ⟨⟨hb, hx0, hlt⟩, _⟩ ↦
  ⟨hb, hx0, hlt.trans_le (div_le_self hρ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))⟩

/-- The dyadic slices `xSlice ρ j` ($j \in \mathbb{N}$) are pairwise disjoint. -/
theorem pairwise_disjoint_xSlice [NeZero n] {ρ : ℝ} (hρ : 0 < ρ) :
    Pairwise (Disjoint on xSlice (n := n) ρ) := fun j₁ j₂ hne ↦
  Set.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    rw [mem_xSlice_iff hρ] at h₁ h₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [h₁.2.1, h₂.2.2, div_le_div_of_nonneg_left hρ.le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.add_one_le_of_lt hlt))]
    · linarith [h₂.2.1, h₁.2.2, div_le_div_of_nonneg_left hρ.le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.add_one_le_of_lt hgt))]

/-- For `0 < ρ`, the union $\bigcup_{j = 0}^\infty \mathcal{A}_j$ equals `truncHalfSpace ρ`. -/
theorem iUnion_xSlice [NeZero n] {ρ : ℝ} (hρ : 0 < ρ) :
    ⋃ j : ℕ, xSlice (n := n) ρ j = truncHalfSpace ρ := by
  classical
  refine Subset.antisymm (iUnion_subset fun j ↦ xSlice_subset_truncHalfSpace hρ.le j)
    fun ξ ⟨hb, hx0, hxρ⟩ ↦ ?_
  have hex : ∃ j : ℕ, ρ / 2 ^ (j + 1) ≤ ξ.x 0 := by
    obtain ⟨m, hm⟩ := exists_nat_gt (ρ / ξ.x 0)
    have hm2 : (m : ℝ) < 2 ^ (m + 1) := by
      exact_mod_cast Nat.lt_of_lt_of_le (Nat.lt_succ_self m) (Nat.le_of_lt Nat.lt_two_pow_self)
    exact ⟨m, (div_le_iff₀ (by positivity)).mpr (by linarith [(div_lt_iff₀ hx0).mp (hm.trans hm2)])⟩
  let j₀ := Nat.find hex
  refine Set.mem_iUnion.mpr ⟨j₀, (mem_xSlice_iff hρ).mpr ⟨hb, Nat.find_spec hex, ?_⟩⟩
  rcases eq_or_ne j₀ 0 with h0 | hne
  · simpa [h0] using hxρ
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
    have hmin := not_le.mp (Nat.find_min hex (show m < j₀ by omega))
    simpa [hm] using hmin

end PrismsAndSlices

end Papers.arxiv_2412_07439
