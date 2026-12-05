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

public import Papers.arxiv_2412_07439.BoundaryDistance

/-!
# Horizontal-Singular Fractional Sobolev Spaces $W^{s,p,\alpha}(\Omega)$ in $\mathbb{H}^n$

Develops the horizontal-singular fractional Gagliardo energy
$$
\int_{\Omega}\int_{\Omega}
  \frac{|f(\xi) - f(\xi')|^p}{d(\xi^{-1} \cdot \xi')^{Q + s p} \, \|z - z'\|^\alpha}
  \, d\xi' \, d\xi
$$
on subsets $\Omega \subseteq \mathbb{H}^n$ (`HeisenbergGroupN n`), proves that almost-everywhere
distinctness of horizontal projections (`ae_horizProj_ne`) makes the $\mathbb{R}$-valued quotient
inside `ENNReal.ofReal` agree with extended-real division in `ℝ≥0∞`
(`horizGagliardoEnergy_eq_lintegral_ediv`), establishes domain monotonicity, $\alpha = 0$
reduction (`horizGagliardoEnergy_zero_alpha`), and exact Carnot dilation scaling, and defines the
fractional Sobolev spaces $W^{s,p,\alpha}(\Omega)$ (`MemHorizFracSobolev`), their norm
$\|f\|_{s,p,\alpha,\Omega}$ (`horizFracSobolevNorm`), and the $C_c^\infty(\Omega)$-closure
$W_0^{s,p,\alpha}(\Omega)$ (`MemHorizFracSobolevZero`).

## Main declarations

- `Papers.arxiv_2412_07439.horizGagliardoEnergy`, `Papers.arxiv_2412_07439.ae_horizProj_ne`,
  `Papers.arxiv_2412_07439.ae_dist_ne_zero`,
  `Papers.arxiv_2412_07439.horizGagliardoEnergy_eq_lintegral_ediv`,
  `Papers.arxiv_2412_07439.horizGagliardoEnergy_zero_alpha`,
  `Papers.arxiv_2412_07439.horizGagliardoEnergy_mono_set`,
  `Papers.arxiv_2412_07439.horizGagliardoEnergy_comp_dilation`
- `Papers.arxiv_2412_07439.eHorizGagliardoSeminorm`,
  `Papers.arxiv_2412_07439.horizGagliardoSeminorm`,
  `Papers.arxiv_2412_07439.MemHorizFracSobolev`,
  `Papers.arxiv_2412_07439.eHorizFracSobolevNorm`,
  `Papers.arxiv_2412_07439.horizFracSobolevNorm`,
  `Papers.arxiv_2412_07439.MemHorizFracSobolevZero`,
  `Papers.arxiv_2412_07439.memHorizFracSobolevZero_of_contDiff_hasCompactSupport`

## Source correspondence

- `main.tex` (`arXiv:2412.07439`):
  - Section 1 (lines 224–252), Section 2,
    and Section 3:
    `Papers.arxiv_2412_07439.horizGagliardoEnergy`,
    `Papers.arxiv_2412_07439.horizGagliardoEnergy_eq_lintegral_ediv`,
    `Papers.arxiv_2412_07439.horizGagliardoSeminorm`,
    `Papers.arxiv_2412_07439.MemHorizFracSobolev`,
    `Papers.arxiv_2412_07439.eHorizFracSobolevNorm`,
    `Papers.arxiv_2412_07439.horizFracSobolevNorm`,
    `Papers.arxiv_2412_07439.MemHorizFracSobolevZero`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped CompactlySupported ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_07439

open HeisenbergGroupN

/-! ### 1. Horizontal-Singular Fractional Gagliardo Energy -/

section HorizGagliardoEnergy
variable {n : ℕ}

/-- Extended nonnegative horizontal-singular fractional Gagliardo energy on `Ω`, integrating
`ENNReal.ofReal (|f ξ - f ξ'| ^ p / (dist ξ ξ' ^ (Q + s * p) * ‖horizProj ξ - horizProj ξ'‖ ^ α))`
over `Ω × Ω`. -/
noncomputable def horizGagliardoEnergy (Ω : Set (HeisenbergGroupN n))
    (p s α : ℝ) (f : HeisenbergGroupN n → ℝ) : ℝ≥0∞ :=
  ∫⁻ ξ in Ω, ∫⁻ ξ' in Ω, ENNReal.ofReal
    (|f ξ - f ξ'| ^ p / (dist ξ ξ' ^ ((homDimNat n : ℝ) + s * p) *
      ‖horizProj ξ - horizProj ξ'‖ ^ α))

/-- Definitional unfolding of `horizGagliardoEnergy`. -/
theorem horizGagliardoEnergy_def (Ω : Set (HeisenbergGroupN n))
    (p s α : ℝ) (f : HeisenbergGroupN n → ℝ) :
    horizGagliardoEnergy Ω p s α f =
      ∫⁻ ξ in Ω, ∫⁻ ξ' in Ω, ENNReal.ofReal
        (|f ξ - f ξ'| ^ p / (dist ξ ξ' ^ ((homDimNat n : ℝ) + s * p) *
          ‖horizProj ξ - horizProj ξ'‖ ^ α)) := by rfl

/-- For every `ξ ∈ HeisenbergGroupN n`, almost every `ξ'` in `Ω` satisfies `dist ξ ξ' ≠ 0`. -/
theorem ae_dist_ne_zero (Ω : Set (HeisenbergGroupN n)) (ξ : HeisenbergGroupN n) :
    ∀ᵐ ξ' ∂(volume.restrict Ω), dist ξ ξ' ≠ 0 := by
  rw [ae_iff, show {ξ' : HeisenbergGroupN n | ¬dist ξ ξ' ≠ 0} = {ξ} by
    ext ξ'; simp [dist_eq_zero, eq_comm]]
  exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le Ω {ξ}).trans_eq (measure_singleton ξ))

/-- For $n \ge 1$ and every `ξ ∈ HeisenbergGroupN n`, almost every `ξ'` in `Ω` has horizontal
projection distinct from `horizProj ξ`. -/
theorem ae_horizProj_ne [NeZero n] (Ω : Set (HeisenbergGroupN n)) (ξ : HeisenbergGroupN n) :
    ∀ᵐ ξ' ∂(volume.restrict Ω), horizProj ξ' ≠ horizProj ξ := by
  rw [ae_iff, show {ξ' : HeisenbergGroupN n | ¬horizProj ξ' ≠ horizProj ξ} =
      {ξ' | horizProj ξ' = horizProj ξ} by ext; simp]
  exact nonpos_iff_eq_zero.mp
    ((Measure.restrict_apply_le Ω _).trans_eq (volume_horizProj_eq_zero (horizProj ξ)))

/-- **Extended-division guard identity**: for $n \ge 1$, `horizGagliardoEnergy` agrees with the
iterated Lebesgue integral formed using extended-real division `/` in `ℝ≥0∞` (where `a / 0 = ⊤` for
`a > 0`), confirming that `ℝ`'s totalized `/ 0 = 0` on vertical lines `{horizProj ξ' = horizProj ξ}`
never masks a singularity. -/
theorem horizGagliardoEnergy_eq_lintegral_ediv [NeZero n] (Ω : Set (HeisenbergGroupN n))
    (p s α : ℝ) (f : HeisenbergGroupN n → ℝ) :
    horizGagliardoEnergy Ω p s α f =
      ∫⁻ ξ in Ω, ∫⁻ ξ' in Ω, ENNReal.ofReal (|f ξ - f ξ'| ^ p) /
        (ENNReal.ofReal (dist ξ ξ' ^ ((homDimNat n : ℝ) + s * p)) *
          ENNReal.ofReal (‖horizProj ξ - horizProj ξ'‖ ^ α)) := by
  rw [horizGagliardoEnergy_def]
  refine lintegral_congr fun ξ ↦ lintegral_congr_ae <| (ae_horizProj_ne Ω ξ).mono fun ξ' hne ↦ ?_
  dsimp only
  have hz : 0 < ‖horizProj ξ - horizProj ξ'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hd : 0 < dist ξ ξ' := hz.trans_le (norm_horizProj_sub_le_dist ξ ξ')
  have hB : 0 < dist ξ ξ' ^ ((homDimNat n : ℝ) + s * p) := Real.rpow_pos_of_pos hd _
  have hC : 0 < ‖horizProj ξ - horizProj ξ'‖ ^ α := Real.rpow_pos_of_pos hz α
  rw [ENNReal.ofReal_div_of_pos (mul_pos hB hC), ENNReal.ofReal_mul hB.le]

/-- At $\alpha = 0$, `horizGagliardoEnergy Ω p s 0 f` reduces to the unweighted Korányi fractional
Gagliardo energy over `Ω × Ω`. -/
theorem horizGagliardoEnergy_zero_alpha (Ω : Set (HeisenbergGroupN n))
    (p s : ℝ) (f : HeisenbergGroupN n → ℝ) :
    horizGagliardoEnergy Ω p s 0 f =
      ∫⁻ ξ in Ω, ∫⁻ ξ' in Ω,
        ENNReal.ofReal (|f ξ - f ξ'| ^ p / dist ξ ξ' ^ ((homDimNat n : ℝ) + s * p)) := by
  rw [horizGagliardoEnergy_def]
  exact lintegral_congr fun _ ↦ lintegral_congr fun _ ↦ by simp

/-- Domain monotonicity of `horizGagliardoEnergy`: if `Ω₁ ⊆ Ω₂`, then
`horizGagliardoEnergy Ω₁ p s α f ≤ horizGagliardoEnergy Ω₂ p s α f`. -/
theorem horizGagliardoEnergy_mono_set {Ω₁ Ω₂ : Set (HeisenbergGroupN n)} (hΩ : Ω₁ ⊆ Ω₂)
    (p s α : ℝ) (f : HeisenbergGroupN n → ℝ) :
    horizGagliardoEnergy Ω₁ p s α f ≤ horizGagliardoEnergy Ω₂ p s α f := by
  rw [horizGagliardoEnergy_def, horizGagliardoEnergy_def]
  exact (lintegral_mono fun _ ↦ lintegral_mono_set hΩ).trans (lintegral_mono_set hΩ)

private theorem measurable_dilation_aux (r : ℝ) :
    Measurable (dilation r : HeisenbergGroupN n → HeisenbergGroupN n) := by
  refine Continuous.measurable (homeomorphProd.comp_continuous_iff.mp ?_)
  change Continuous fun ξ : HeisenbergGroupN n ↦ (r • ξ.x, r • ξ.y, r ^ 2 * ξ.τ)
  exact (continuous_x.const_smul r).prodMk
    ((continuous_y.const_smul r).prodMk (continuous_const.mul continuous_τ))

private theorem setLIntegral_comp_dilation_aux {r : ℝ} (hr : 0 < r)
    (Ω : Set (HeisenbergGroupN n)) (g : HeisenbergGroupN n → ℝ≥0∞) :
    ∫⁻ ξ in Ω, g (dilation r ξ) =
      ENNReal.ofReal (r ^ (-(homDimNat n : ℝ))) * ∫⁻ η in dilation r '' Ω, g η := by
  let e : HeisenbergGroupN n ≃ᵐ HeisenbergGroupN n :=
    { toFun := dilation r, invFun := dilation r⁻¹
      left_inv := fun η ↦ by rw [dilation_dilation, inv_mul_cancel₀ hr.ne', dilation_one]
      right_inv := fun η ↦ by rw [dilation_dilation, mul_inv_cancel₀ hr.ne', dilation_one]
      measurable_toFun := measurable_dilation_aux r
      measurable_invFun := measurable_dilation_aux r⁻¹ }
  have hpre : e ⁻¹' (dilation r '' Ω) = Ω := preimage_image_eq Ω e.injective
  have hmap : Measure.map e (volume.restrict Ω) =
      ENNReal.ofReal (r ^ (-(homDimNat n : ℝ))) • volume.restrict (dilation r '' Ω) := by
    nth_rw 1 [← hpre]; rw [← e.restrict_map volume (dilation r '' Ω)]
    change (Measure.map (dilation r) volume).restrict (dilation r '' Ω) = _
    rw [map_dilation_volume hr, Measure.restrict_smul]; congr 2; push_cast; ring
  calc ∫⁻ ξ in Ω, g (dilation r ξ)
      = ∫⁻ η, g η ∂(Measure.map e (volume.restrict Ω)) :=
        (e.measurableEmbedding.lintegral_map g).symm
    _ = ENNReal.ofReal (r ^ (-(homDimNat n : ℝ))) * ∫⁻ η in dilation r '' Ω, g η := by
        rw [hmap, lintegral_smul_measure, smul_eq_mul]

/-- Anisotropic dilation scaling of `horizGagliardoEnergy` for $r > 0$, multiplying the energy on
`dilation r '' Ω` by `ENNReal.ofReal (r ^ (s * p + α - Q))`. -/
theorem horizGagliardoEnergy_comp_dilation {r : ℝ} (hr : 0 < r)
    (Ω : Set (HeisenbergGroupN n)) (p s α : ℝ) (f : HeisenbergGroupN n → ℝ) :
    horizGagliardoEnergy Ω p s α (fun ξ ↦ f (dilation r ξ)) =
      ENNReal.ofReal (r ^ (s * p + α - (homDimNat n : ℝ))) *
        horizGagliardoEnergy (dilation r '' Ω) p s α f := by
  rw [horizGagliardoEnergy_def, horizGagliardoEnergy_def]
  let β : ℝ := (homDimNat n : ℝ) + s * p
  let K : HeisenbergGroupN n → HeisenbergGroupN n → ℝ≥0∞ := fun η η' ↦
    ENNReal.ofReal (|f η - f η'| ^ p / (dist η η' ^ β * ‖horizProj η - horizProj η'‖ ^ α))
  have hrβ : r ^ β ≠ 0 := (Real.rpow_pos_of_pos hr β).ne'
  have hrα : r ^ α ≠ 0 := (Real.rpow_pos_of_pos hr α).ne'
  have hpt : ∀ ξ ξ' : HeisenbergGroupN n,
      ENNReal.ofReal (|f (dilation r ξ) - f (dilation r ξ')| ^ p /
        (dist ξ ξ' ^ β * ‖horizProj ξ - horizProj ξ'‖ ^ α)) =
        ENNReal.ofReal (r ^ (β + α)) * K (dilation r ξ) (dilation r ξ') := fun ξ ξ' ↦ by
    have hd : dist ξ ξ' ^ β = (r ^ β)⁻¹ * dist (dilation r ξ) (dilation r ξ') ^ β := by
      rw [dist_dilation, abs_of_pos hr, Real.mul_rpow hr.le dist_nonneg, inv_mul_cancel_left₀ hrβ]
    have hz : ‖horizProj ξ - horizProj ξ'‖ ^ α =
        (r ^ α)⁻¹ * ‖horizProj (dilation r ξ) - horizProj (dilation r ξ')‖ ^ α := by
      rw [horizProj_dilation, horizProj_dilation, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos hr, Real.mul_rpow hr.le (norm_nonneg _), inv_mul_cancel_left₀ hrα]
    dsimp only [K]
    rw [hd, hz, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le (β + α)), Real.rpow_add hr β α]
    congr 1; simp only [div_eq_mul_inv, mul_inv, inv_inv]; ring
  have hinner : ∀ ξ : HeisenbergGroupN n,
      (∫⁻ ξ' in Ω, ENNReal.ofReal (|f (dilation r ξ) - f (dilation r ξ')| ^ p /
        (dist ξ ξ' ^ β * ‖horizProj ξ - horizProj ξ'‖ ^ α))) =
        ENNReal.ofReal (r ^ (β + α - (homDimNat n : ℝ))) *
          ∫⁻ η' in dilation r '' Ω, K (dilation r ξ) η' := fun ξ ↦ by
    simp_rw [hpt ξ]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      setLIntegral_comp_dilation_aux hr Ω (K (dilation r ξ)), ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr, sub_eq_add_neg]
  rw [lintegral_congr hinner, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    setLIntegral_comp_dilation_aux hr Ω (fun η ↦ ∫⁻ η' in dilation r '' Ω, K η η'),
    ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), ← Real.rpow_add hr]
  congr 3; dsimp only [β]; ring

/-- For $p > 0$, any constant function has zero horizontal-singular Gagliardo energy. -/
theorem horizGagliardoEnergy_const {p : ℝ} (hp : 0 < p) (Ω : Set (HeisenbergGroupN n))
    (s α c : ℝ) : horizGagliardoEnergy Ω p s α (fun _ ↦ c) = 0 := by
  simp [horizGagliardoEnergy_def, Real.zero_rpow hp.ne']

/-- Negation invariance of `horizGagliardoEnergy`. -/
@[simp] theorem horizGagliardoEnergy_neg (Ω : Set (HeisenbergGroupN n))
    (p s α : ℝ) (f : HeisenbergGroupN n → ℝ) :
    horizGagliardoEnergy Ω p s α (-f) = horizGagliardoEnergy Ω p s α f := by
  rw [horizGagliardoEnergy_def, horizGagliardoEnergy_def]
  exact lintegral_congr fun ξ ↦ lintegral_congr fun ξ' ↦ by
    rw [Pi.neg_apply, Pi.neg_apply, show -f ξ - -f ξ' = -(f ξ - f ξ') by ring, abs_neg]

end HorizGagliardoEnergy

/-! ### 2. Fractional Sobolev Spaces $W^{s,p,\alpha}(\Omega)$ and $W_0^{s,p,\alpha}(\Omega)$ -/

section HorizFracSobolevSpaces
variable {n : ℕ}

/-- Extended nonnegative horizontal-singular fractional Gagliardo seminorm
`(horizGagliardoEnergy Ω p s α f) ^ (1 / p)`. -/
noncomputable def eHorizGagliardoSeminorm (Ω : Set (HeisenbergGroupN n))
    (p s α : ℝ) (f : HeisenbergGroupN n → ℝ) : ℝ≥0∞ :=
  horizGagliardoEnergy Ω p s α f ^ (1 / p)

/-- Definitional unfolding of `eHorizGagliardoSeminorm`. -/
theorem eHorizGagliardoSeminorm_def (Ω : Set (HeisenbergGroupN n))
    (p s α : ℝ) (f : HeisenbergGroupN n → ℝ) :
    eHorizGagliardoSeminorm Ω p s α f = horizGagliardoEnergy Ω p s α f ^ (1 / p) := by rfl

/-- Domain monotonicity of `eHorizGagliardoSeminorm` for $p \ge 0$. -/
theorem eHorizGagliardoSeminorm_mono_set {Ω₁ Ω₂ : Set (HeisenbergGroupN n)} (hΩ : Ω₁ ⊆ Ω₂)
    {p : ℝ} (hp : 0 ≤ p) (s α : ℝ) (f : HeisenbergGroupN n → ℝ) :
    eHorizGagliardoSeminorm Ω₁ p s α f ≤ eHorizGagliardoSeminorm Ω₂ p s α f := by
  exact ENNReal.rpow_le_rpow (horizGagliardoEnergy_mono_set hΩ p s α f) (one_div_nonneg.mpr hp)

/-- Real-valued horizontal-singular fractional Gagliardo seminorm `[f]_{s,p,α,Ω}`. -/
noncomputable def horizGagliardoSeminorm (Ω : Set (HeisenbergGroupN n))
    (p s α : ℝ) (f : HeisenbergGroupN n → ℝ) : ℝ :=
  (eHorizGagliardoSeminorm Ω p s α f).toReal

/-- Definitional unfolding of `horizGagliardoSeminorm`. -/
theorem horizGagliardoSeminorm_def (Ω : Set (HeisenbergGroupN n))
    (p s α : ℝ) (f : HeisenbergGroupN n → ℝ) :
    horizGagliardoSeminorm Ω p s α f = (eHorizGagliardoSeminorm Ω p s α f).toReal := by rfl

/-- Nonnegativity of `horizGagliardoSeminorm Ω p s α f`. -/
theorem horizGagliardoSeminorm_nonneg (Ω : Set (HeisenbergGroupN n))
    (p s α : ℝ) (f : HeisenbergGroupN n → ℝ) :
    0 ≤ horizGagliardoSeminorm Ω p s α f := by exact ENNReal.toReal_nonneg

/-- For $p > 0$ and finite energy, `[f]_{s,p,α,Ω} ^ p` equals
`(horizGagliardoEnergy Ω p s α f).toReal` (and lifting back via `ENNReal.ofReal` recovers
`horizGagliardoEnergy Ω p s α f` without `ENNReal.toReal ⊤ = 0` loss). -/
theorem ofReal_horizGagliardoSeminorm_rpow {Ω : Set (HeisenbergGroupN n)} {p s α : ℝ}
    {f : HeisenbergGroupN n → ℝ} (hp : 0 < p) (hfin : horizGagliardoEnergy Ω p s α f < ⊤) :
    ENNReal.ofReal (horizGagliardoSeminorm Ω p s α f ^ p) =
      horizGagliardoEnergy Ω p s α f := by
  have hsem_ne : eHorizGagliardoSeminorm Ω p s α f ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) hfin.ne).ne
  calc ENNReal.ofReal (horizGagliardoSeminorm Ω p s α f ^ p)
      = ENNReal.ofReal ((eHorizGagliardoSeminorm Ω p s α f).toReal) ^ p := by
        rw [horizGagliardoSeminorm_def, ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le]
    _ = eHorizGagliardoSeminorm Ω p s α f ^ p := by rw [ENNReal.ofReal_toReal hsem_ne]
    _ = horizGagliardoEnergy Ω p s α f := by
        rw [eHorizGagliardoSeminorm_def, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne',
          ENNReal.rpow_one]

/-- For $p > 0$ and finite energy, `[f]_{s,p,α,Ω} ^ p` equals
`(horizGagliardoEnergy Ω p s α f).toReal` (guarding against `ENNReal.toReal ⊤ = 0`). -/
theorem horizGagliardoSeminorm_rpow_eq {Ω : Set (HeisenbergGroupN n)} {p s α : ℝ}
    {f : HeisenbergGroupN n → ℝ} (hp : 0 < p) (hfin : horizGagliardoEnergy Ω p s α f < ⊤) :
    horizGagliardoSeminorm Ω p s α f ^ p = (horizGagliardoEnergy Ω p s α f).toReal := by
  rw [← ofReal_horizGagliardoSeminorm_rpow hp hfin,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (horizGagliardoSeminorm_nonneg Ω p s α f) p)]

/-- Membership predicate for the horizontal-singular fractional Sobolev space
$W^{s,p,\alpha}(\Omega)$. -/
def MemHorizFracSobolev (Ω : Set (HeisenbergGroupN n))
    (p s α : ℝ) (f : HeisenbergGroupN n → ℝ) : Prop :=
  MeasureTheory.MemLp f (ENNReal.ofReal p) (volume.restrict Ω) ∧
    eHorizGagliardoSeminorm Ω p s α f < ⊤

/-- Definitional unfolding of `MemHorizFracSobolev`. -/
theorem memHorizFracSobolev_def (Ω : Set (HeisenbergGroupN n))
    (p s α : ℝ) (f : HeisenbergGroupN n → ℝ) :
    MemHorizFracSobolev Ω p s α f =
      (MeasureTheory.MemLp f (ENNReal.ofReal p) (volume.restrict Ω) ∧
        eHorizGagliardoSeminorm Ω p s α f < ⊤) := by rfl

@[simp, grind =] theorem memHorizFracSobolev_iff {Ω : Set (HeisenbergGroupN n)} {p s α : ℝ}
    {f : HeisenbergGroupN n → ℝ} :
    MemHorizFracSobolev Ω p s α f ↔
      MeasureTheory.MemLp f (ENNReal.ofReal p) (volume.restrict Ω) ∧
        eHorizGagliardoSeminorm Ω p s α f < ⊤ := by rfl

/-- For $p > 0$, `MemHorizFracSobolev Ω p s α f` is equivalent to `MemLp` on `Ω` together with
`horizGagliardoEnergy Ω p s α f < ⊤`. -/
theorem memHorizFracSobolev_iff_energy_lt_top {Ω : Set (HeisenbergGroupN n)} {p s α : ℝ}
    {f : HeisenbergGroupN n → ℝ} (hp : 0 < p) :
    MemHorizFracSobolev Ω p s α f ↔
      MeasureTheory.MemLp f (ENNReal.ofReal p) (volume.restrict Ω) ∧
        horizGagliardoEnergy Ω p s α f < ⊤ := by
  rw [memHorizFracSobolev_iff, eHorizGagliardoSeminorm_def]
  refine and_congr_right' ⟨fun h ↦ lt_top_iff_ne_top.mpr fun htop ↦ ?_, fun h ↦
    ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp.le) h.ne⟩
  rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at h; exact lt_irrefl _ h

/-- Restriction of `MemHorizFracSobolev` to a subset `Ω₁ ⊆ Ω₂` when $p \ge 0$. -/
theorem MemHorizFracSobolev.mono_set {Ω₁ Ω₂ : Set (HeisenbergGroupN n)} {p s α : ℝ}
    {f : HeisenbergGroupN n → ℝ} (hf : MemHorizFracSobolev Ω₂ p s α f) (hΩ : Ω₁ ⊆ Ω₂)
    (hp : 0 ≤ p) :
    MemHorizFracSobolev Ω₁ p s α f := by
  exact ⟨hf.1.mono_measure (Measure.restrict_mono hΩ le_rfl),
    (eHorizGagliardoSeminorm_mono_set hΩ hp s α f).trans_lt hf.2⟩

/-- Extended nonnegative fractional Sobolev norm
`‖f‖_{s,p,α,Ω} = (‖f‖_{L^p(Ω)}^p + [f]_{s,p,α,Ω}^p)^{1/p}` in `ℝ≥0∞`, preserving `⊤` when
either the $L^p(\Omega)$ norm or the horizontal-singular Gagliardo energy is infinite. -/
noncomputable def eHorizFracSobolevNorm (Ω : Set (HeisenbergGroupN n))
    (p s α : ℝ) (f : HeisenbergGroupN n → ℝ) : ℝ≥0∞ :=
  (MeasureTheory.eLpNorm f (ENNReal.ofReal p) (volume.restrict Ω) ^ p +
    horizGagliardoEnergy Ω p s α f) ^ (1 / p)

/-- Definitional unfolding of `eHorizFracSobolevNorm`. -/
theorem eHorizFracSobolevNorm_def (Ω : Set (HeisenbergGroupN n))
    (p s α : ℝ) (f : HeisenbergGroupN n → ℝ) :
    eHorizFracSobolevNorm Ω p s α f =
      (MeasureTheory.eLpNorm f (ENNReal.ofReal p) (volume.restrict Ω) ^ p +
        horizGagliardoEnergy Ω p s α f) ^ (1 / p) := by rfl

/-- Power identity `(eHorizFracSobolevNorm Ω p s α f) ^ p = eLpNorm^p + horizGagliardoEnergy`
in `ℝ≥0∞` for $p > 0$. -/
theorem eHorizFracSobolevNorm_rpow_eq {Ω : Set (HeisenbergGroupN n)} {p s α : ℝ}
    {f : HeisenbergGroupN n → ℝ} (hp : 0 < p) :
    eHorizFracSobolevNorm Ω p s α f ^ p =
      MeasureTheory.eLpNorm f (ENNReal.ofReal p) (volume.restrict Ω) ^ p +
        horizGagliardoEnergy Ω p s α f := by
  rw [eHorizFracSobolevNorm_def, ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

/-- For $p > 0$, `eHorizFracSobolevNorm Ω p s α f < ⊤` iff both `eLpNorm` and
`horizGagliardoEnergy` are finite. -/
theorem eHorizFracSobolevNorm_lt_top_iff {Ω : Set (HeisenbergGroupN n)} {p s α : ℝ}
    {f : HeisenbergGroupN n → ℝ} (hp : 0 < p) :
    eHorizFracSobolevNorm Ω p s α f < ⊤ ↔
      MeasureTheory.eLpNorm f (ENNReal.ofReal p) (volume.restrict Ω) < ⊤ ∧
        horizGagliardoEnergy Ω p s α f < ⊤ := by
  rw [eHorizFracSobolevNorm_def, lt_top_iff_ne_top, lt_top_iff_ne_top, lt_top_iff_ne_top]
  have hinv_pos : 0 < 1 / p := one_div_pos.mpr hp
  have h1 : (MeasureTheory.eLpNorm f (ENNReal.ofReal p) (volume.restrict Ω) ^ p +
      horizGagliardoEnergy Ω p s α f) ^ (1 / p) ≠ ⊤ ↔
      MeasureTheory.eLpNorm f (ENNReal.ofReal p) (volume.restrict Ω) ^ p +
        horizGagliardoEnergy Ω p s α f ≠ ⊤ := by
    constructor
    · intro h htop; rw [htop, ENNReal.top_rpow_of_pos hinv_pos] at h; exact h rfl
    · exact fun h ↦ ENNReal.rpow_ne_top_of_nonneg hinv_pos.le h
  rw [h1, ENNReal.add_ne_top]
  refine and_congr_left' ⟨fun h htop ↦ ?_, fun h ↦ ENNReal.rpow_ne_top_of_nonneg hp.le h⟩
  rw [htop, ENNReal.top_rpow_of_pos hp] at h; exact h rfl

/-- For $p > 0$, the zero function has zero `eHorizFracSobolevNorm`. -/
theorem eHorizFracSobolevNorm_zero {p : ℝ} (hp : 0 < p) (Ω : Set (HeisenbergGroupN n)) (s α : ℝ) :
    eHorizFracSobolevNorm Ω p s α 0 = 0 := by
  rw [eHorizFracSobolevNorm_def, MeasureTheory.eLpNorm_zero,
    show (0 : HeisenbergGroupN n → ℝ) = fun _ ↦ 0 from rfl, horizGagliardoEnergy_const hp,
    ENNReal.zero_rpow_of_pos hp, add_zero, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]

/-- Real-valued norm `‖f‖_{s,p,α,Ω} = (eHorizFracSobolevNorm Ω p s α f).toReal` on
$W^{s,p,\alpha}(\Omega)$. -/
noncomputable def horizFracSobolevNorm (Ω : Set (HeisenbergGroupN n))
    (p s α : ℝ) (f : HeisenbergGroupN n → ℝ) : ℝ :=
  (eHorizFracSobolevNorm Ω p s α f).toReal

/-- Definitional unfolding of `horizFracSobolevNorm`. -/
theorem horizFracSobolevNorm_def (Ω : Set (HeisenbergGroupN n))
    (p s α : ℝ) (f : HeisenbergGroupN n → ℝ) :
    horizFracSobolevNorm Ω p s α f = (eHorizFracSobolevNorm Ω p s α f).toReal := by rfl

/-- Nonnegativity of `horizFracSobolevNorm Ω p s α f`. -/
theorem horizFracSobolevNorm_nonneg (Ω : Set (HeisenbergGroupN n))
    (p s α : ℝ) (f : HeisenbergGroupN n → ℝ) :
    0 ≤ horizFracSobolevNorm Ω p s α f := by exact ENNReal.toReal_nonneg

/-- Power identity `‖f‖_{s,p,α,Ω}^p = ‖f‖_{L^p(Ω)}^p + [f]_{s,p,α,Ω}^p` for $p > 0$ and functions
with finite $L^p(\Omega)$ norm and finite horizontal-singular Gagliardo energy (guarding against
`ENNReal.toReal ⊤ = 0`). -/
theorem horizFracSobolevNorm_rpow_eq {Ω : Set (HeisenbergGroupN n)} {p s α : ℝ}
    {f : HeisenbergGroupN n → ℝ} (hp : 0 < p)
    (hlp : MeasureTheory.eLpNorm f (ENNReal.ofReal p) (volume.restrict Ω) < ⊤)
    (hen : horizGagliardoEnergy Ω p s α f < ⊤) :
    horizFracSobolevNorm Ω p s α f ^ p =
      (MeasureTheory.eLpNorm f (ENNReal.ofReal p) (volume.restrict Ω)).toReal ^ p +
        horizGagliardoSeminorm Ω p s α f ^ p := by
  rw [horizFracSobolevNorm_def,
    ENNReal.toReal_rpow (eHorizFracSobolevNorm Ω p s α f) p,
    eHorizFracSobolevNorm_rpow_eq hp,
    ENNReal.toReal_add (ENNReal.rpow_ne_top_of_nonneg hp.le hlp.ne) hen.ne,
    ← ENNReal.toReal_rpow, horizGagliardoSeminorm_rpow_eq hp hen]

/-- When both `eLpNorm` and `horizGagliardoEnergy` are finite ($p > 0$), lifting
`horizFracSobolevNorm ^ p` back to `ℝ≥0∞` recovers `eHorizFracSobolevNorm ^ p` without
`ENNReal.toReal ⊤ = 0` loss. -/
theorem ofReal_horizFracSobolevNorm_rpow {Ω : Set (HeisenbergGroupN n)} {p s α : ℝ}
    {f : HeisenbergGroupN n → ℝ} (hp : 0 < p)
    (hlp : MeasureTheory.eLpNorm f (ENNReal.ofReal p) (volume.restrict Ω) < ⊤)
    (hen : horizGagliardoEnergy Ω p s α f < ⊤) :
    ENNReal.ofReal (horizFracSobolevNorm Ω p s α f ^ p) =
      eHorizFracSobolevNorm Ω p s α f ^ p := by
  have hlt : eHorizFracSobolevNorm Ω p s α f < ⊤ :=
    (eHorizFracSobolevNorm_lt_top_iff hp).mpr ⟨hlp, hen⟩
  rw [horizFracSobolevNorm_def, ENNReal.toReal_rpow,
    ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hp.le hlt.ne)]

/-- For $p > 0$, the zero function has zero `horizFracSobolevNorm`. -/
theorem horizFracSobolevNorm_zero {p : ℝ} (hp : 0 < p) (Ω : Set (HeisenbergGroupN n)) (s α : ℝ) :
    horizFracSobolevNorm Ω p s α 0 = 0 := by
  rw [horizFracSobolevNorm_def, eHorizFracSobolevNorm_zero hp, ENNReal.toReal_zero]

/-- Membership predicate for $W_0^{s,p,\alpha}(\Omega)$, the closure of
$C_c^\infty(\Omega) \cap W^{s,p,\alpha}(\Omega)$ in $W^{s,p,\alpha}(\Omega)$ under the
extended-real norm `eHorizFracSobolevNorm Ω p s α` (so infinite Gagliardo energy on $f - u_k$ can
never collapse to `0` under `ENNReal.toReal`). -/
def MemHorizFracSobolevZero (Ω : Set (HeisenbergGroupN n))
    (p s α : ℝ) (f : HeisenbergGroupN n → ℝ) : Prop :=
  MemHorizFracSobolev Ω p s α f ∧ ∃ u : ℕ → HeisenbergGroupN n → ℝ,
    (∀ k, MemHorizFracSobolev Ω p s α (u k) ∧ ContDiff ℝ (⊤ : ℕ∞) (u k ∘ equivProd.symm) ∧
      HasCompactSupport (u k) ∧ tsupport (u k) ⊆ Ω) ∧
    Tendsto (fun k ↦ eHorizFracSobolevNorm Ω p s α (f - u k)) atTop (𝓝 0)

/-- Definitional unfolding of `MemHorizFracSobolevZero`. -/
theorem memHorizFracSobolevZero_def (Ω : Set (HeisenbergGroupN n))
    (p s α : ℝ) (f : HeisenbergGroupN n → ℝ) :
    MemHorizFracSobolevZero Ω p s α f =
      (MemHorizFracSobolev Ω p s α f ∧ ∃ u : ℕ → HeisenbergGroupN n → ℝ,
        (∀ k, MemHorizFracSobolev Ω p s α (u k) ∧ ContDiff ℝ (⊤ : ℕ∞) (u k ∘ equivProd.symm) ∧
          HasCompactSupport (u k) ∧ tsupport (u k) ⊆ Ω) ∧
        Tendsto (fun k ↦ eHorizFracSobolevNorm Ω p s α (f - u k)) atTop (𝓝 0)) := by rfl

@[simp, grind =] theorem memHorizFracSobolevZero_iff {Ω : Set (HeisenbergGroupN n)} {p s α : ℝ}
    {f : HeisenbergGroupN n → ℝ} :
    MemHorizFracSobolevZero Ω p s α f ↔
      MemHorizFracSobolev Ω p s α f ∧ ∃ u : ℕ → HeisenbergGroupN n → ℝ,
        (∀ k, MemHorizFracSobolev Ω p s α (u k) ∧ ContDiff ℝ (⊤ : ℕ∞) (u k ∘ equivProd.symm) ∧
          HasCompactSupport (u k) ∧ tsupport (u k) ⊆ Ω) ∧
        Tendsto (fun k ↦ eHorizFracSobolevNorm Ω p s α (f - u k)) atTop (𝓝 0) := by rfl

/-- Inclusion $W_0^{s,p,\alpha}(\Omega) \subseteq W^{s,p,\alpha}(\Omega)$. -/
theorem MemHorizFracSobolevZero.memHorizFracSobolev {Ω : Set (HeisenbergGroupN n)} {p s α : ℝ}
    {f : HeisenbergGroupN n → ℝ} (hf : MemHorizFracSobolevZero Ω p s α f) :
    MemHorizFracSobolev Ω p s α f := by exact hf.1

/-- Every smooth function compactly supported in `Ω` with finite $W^{s,p,\alpha}(\Omega)$ seminorm
($p > 0$) belongs to $W_0^{s,p,\alpha}(\Omega)$. -/
theorem memHorizFracSobolevZero_of_contDiff_hasCompactSupport
    {Ω : Set (HeisenbergGroupN n)} {p s α : ℝ} {f : HeisenbergGroupN n → ℝ}
    (hp : 0 < p) (hf : MemHorizFracSobolev Ω p s α f)
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) (f ∘ equivProd.symm))
    (hsupp : HasCompactSupport f) (htsupp : tsupport f ⊆ Ω) :
    MemHorizFracSobolevZero Ω p s α f := by
  refine ⟨hf, fun _ ↦ f, fun _ ↦ ⟨hf, hsmooth, hsupp, htsupp⟩, ?_⟩
  simp_rw [sub_self, eHorizFracSobolevNorm_zero hp]; exact tendsto_const_nhds

end HorizFracSobolevSpaces

end Papers.arxiv_2412_07439
