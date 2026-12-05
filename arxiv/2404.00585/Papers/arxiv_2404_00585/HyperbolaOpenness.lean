module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksei Kulikov, "Openness of the frame set
   on the hyperbolas", arXiv:2404.00585v1, https://arxiv.org/abs/2404.00585v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00585.WienerBessel
public import Papers.arxiv_2404_00585.DilationConvergence
public import PaperLib.Analysis.SeipSamplingInterpolation.HilbertFrame

import Mathlib.Analysis.Fourier.FourierTransform

/-!
# Openness of the Gabor Frame Set on Hyperbolas

Formalization of the Hilbert frame perturbation estimate, Theorem 1.1 (main theorem), and
Remark 2.2 (general perturbation spaces including `𝓕⁻¹ W₀`) from Aleksei Kulikov,
*Openness of the frame set on the hyperbolas* (`arXiv:2404.00585v1`).

## Main declarations

- `Papers.arxiv_2404_00585.isHilbertFrame_perturbation_of_isBesselFamily`: Hilbert frame
  stability with constants `(√A - √C)²` and `(√B + √C)²` under a Bessel perturbation with
  constant `C < A` (`main.tex:246-248`).
- `Papers.arxiv_2404_00585.HasGaborBesselBound`,
  `Papers.arxiv_2404_00585.HasGaborLowerBound`: upper and lower Gabor frame bounds on `L²(ℝ)`.
- `Papers.arxiv_2404_00585.remark_abstract_space_open`: Remark 2.2 abstract space openness on
  hyperbolas `{α > 0 | (α, c / α) ∈ Gabor.gaborFrameSet g}` (`main.tex:276-278`).
- `Papers.arxiv_2404_00585.theorem_main`: Theorem 1.1 (main theorem, `main.tex:214-216`),
  openness of `{α > 0 | (α, c / α) ∈ Gabor.gaborFrameSet (fun x ↦ A x * |x| ^ γ + h x)}` for `A`
  in class `C`, `γ : ℝ`, and `h ∈ W₀`.
- `Papers.arxiv_2404_00585.theorem_main_realClassC`: Theorem 1.1 specialized to real-valued
  asymptotics `IsRealClassC A` (Definition 1, `main.tex:205-207`).
- `Papers.arxiv_2404_00585.theorem_main_fourier_wienerZero`: Remark 2.2 openness when `𝓕 h ∈ W₀`
  (`main.tex:277-278`).

## Source correspondence

From `main.tex`:
- Hilbert frame perturbation (`main.tex:246-248`): `isHilbertFrame_perturbation_of_isBesselFamily`.
- Theorem 1.1 (main theorem, `main.tex:214-216`): `theorem_main`, `theorem_main_realClassC`.
- Remark 2.2 (`main.tex:276-278`): `remark_abstract_space_open`, `theorem_main_fourier_wienerZero`.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal FourierTransform InnerProductSpace

namespace Papers.arxiv_2404_00585

private lemma lp2_norm_sq {ι : Type*} (x : lp (fun _ : ι ↦ ℂ) 2) :
    ‖x‖ ^ 2 = ∑' i : ι, ‖x i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
  simpa using h

private lemma norm_exp_two_pi_mul_I (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]; simp

/-! ### Hilbert Frame Perturbation (`main.tex:246-248`) -/

/-- Quantitative perturbation of a Hilbert frame (`main.tex:246-248`): if `v : ι → H` is a Hilbert
frame with bounds `0 < A ≤ B` and the difference family `i ↦ v i - w i` is a Bessel family with
bound `0 ≤ C < A`, then `w` is a Hilbert frame with lower bound `(√A - √C)²` and upper bound
`(√B + √C)²`. -/
theorem isHilbertFrame_perturbation_of_isBesselFamily {ι : Type*} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v w : ι → H} {A B C : ℝ}
    (hv : InnerProductSpace.IsHilbertFrame ℂ v A B)
    (hdiff : InnerProductSpace.IsBesselFamily ℂ (fun i ↦ v i - w i) C)
    (hCA : C < A) :
    InnerProductSpace.IsHilbertFrame ℂ w ((Real.sqrt A - Real.sqrt C) ^ 2)
      ((Real.sqrt B + Real.sqrt C) ^ 2) := by
  obtain ⟨hA0, hAB, hv_prop⟩ := InnerProductSpace.isHilbertFrame_iff.mp hv
  have hC0 : 0 ≤ C := hdiff.nonneg
  have hB0 : 0 ≤ B := hA0.le.trans hAB
  have hsqrt_lt : Real.sqrt C < Real.sqrt A := Real.sqrt_lt_sqrt hC0 hCA
  have hlow0 : 0 < Real.sqrt A - Real.sqrt C := sub_pos.mpr hsqrt_lt
  have hhigh_ge : Real.sqrt A - Real.sqrt C ≤ Real.sqrt B + Real.sqrt C := by
    have hAB_sqrt : Real.sqrt A ≤ Real.sqrt B := Real.sqrt_le_sqrt hAB
    have hC_sqrt : 0 ≤ Real.sqrt C := Real.sqrt_nonneg C
    linarith
  let Tv := hv.isBesselFamily.analysisCLM
  let Td := hdiff.analysisCLM
  rw [InnerProductSpace.isHilbertFrame_iff]
  refine ⟨sq_pos_of_pos hlow0, pow_le_pow_left₀ hlow0.le hhigh_ge 2, fun x ↦ ?_⟩
  have hcoord : ∀ i : ι, ⟪w i, x⟫_ℂ = (Tv x - Td x) i := by
    intro i
    simp only [Tv, Td, lp.coeFn_sub, Pi.sub_apply,
      InnerProductSpace.IsBesselFamily.analysisCLM_apply, inner_sub_left]
    ring
  have hsum : Summable (fun i : ι ↦ ‖⟪w i, x⟫_ℂ‖ ^ 2) := by
    have h1 := (Tv x - Td x).2.summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    simpa [hcoord] using h1
  have hnorm_eq : ∑' i : ι, ‖⟪w i, x⟫_ℂ‖ ^ 2 = ‖Tv x - Td x‖ ^ 2 := by
    simp_rw [hcoord]
    exact (lp2_norm_sq (Tv x - Td x)).symm
  have hTv_lo : Real.sqrt A * ‖x‖ ≤ ‖Tv x‖ := by
    have h1 : (Real.sqrt A * ‖x‖) ^ 2 ≤ ‖Tv x‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA0.le, hv.isBesselFamily.norm_analysisCLM_apply_sq]
      exact (hv_prop x).2.1
    nlinarith [norm_nonneg (Tv x), norm_nonneg x, Real.sqrt_nonneg A]
  have hTv_hi : ‖Tv x‖ ≤ Real.sqrt B * ‖x‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt hB0,
      hv.isBesselFamily.norm_analysisCLM_apply_sq]
    exact (hv_prop x).2.2
  have hTd_hi : ‖Td x‖ ≤ Real.sqrt C * ‖x‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt hC0,
      hdiff.norm_analysisCLM_apply_sq]
    exact hdiff.tsum_le x
  rw [hnorm_eq]
  refine ⟨hsum, ?_, ?_⟩
  · have htri : (Real.sqrt A - Real.sqrt C) * ‖x‖ ≤ ‖Tv x - Td x‖ := by
      have h1 : ‖Tv x‖ - ‖Td x‖ ≤ ‖Tv x - Td x‖ := norm_sub_norm_le (Tv x) (Td x)
      nlinarith [norm_nonneg x]
    calc (Real.sqrt A - Real.sqrt C) ^ 2 * ‖x‖ ^ 2
        = ((Real.sqrt A - Real.sqrt C) * ‖x‖) ^ 2 := by ring
      _ ≤ ‖Tv x - Td x‖ ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hlow0.le (norm_nonneg x)) htri 2
  · have htri : ‖Tv x - Td x‖ ≤ (Real.sqrt B + Real.sqrt C) * ‖x‖ := by
      have h1 : ‖Tv x - Td x‖ ≤ ‖Tv x‖ + ‖Td x‖ := norm_sub_le (Tv x) (Td x)
      nlinarith [norm_nonneg x]
    calc ‖Tv x - Td x‖ ^ 2
        ≤ ((Real.sqrt B + Real.sqrt C) * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ = (Real.sqrt B + Real.sqrt C) ^ 2 * ‖x‖ ^ 2 := by ring

/-! ### Gabor Upper and Lower Frame Bounds on `L²(ℝ)` (`main.tex:196-198, 218-220, 276-278`) -/

/-- Upper Gabor frame (Bessel) bound on `L²(ℝ)` for window `g` at lattice `(α, β)` with
constant `B ≥ 0` (`main.tex:196-198`). -/
def HasGaborBesselBound (g : ℝ → ℂ) (α β B : ℝ) : Prop :=
  ∃ hg : MemLp g 2 volume,
    InnerProductSpace.IsBesselFamily ℂ (Gabor.gaborSystemLp (hg.toLp g) α β) B

/-- Characterization of `HasGaborBesselBound`. -/
@[simp]
theorem hasGaborBesselBound_iff {g : ℝ → ℂ} {α β B : ℝ} :
    HasGaborBesselBound g α β B ↔
      ∃ hg : MemLp g 2 volume,
        InnerProductSpace.IsBesselFamily ℂ (Gabor.gaborSystemLp (hg.toLp g) α β) B :=
  Iff.rfl

/-- Lower Gabor frame bound on `L²(ℝ)` for window `g` at lattice `(α, β)` with constant `A > 0`
(`main.tex:196-198, 218-219`). -/
def HasGaborLowerBound (g : ℝ → ℂ) (α β A : ℝ) : Prop :=
  0 < A ∧ ∃ hg : MemLp g 2 volume, ∀ f : Lp ℂ 2 (volume : Measure ℝ),
    A * ‖f‖ ^ 2 ≤ ∑' nm : ℤ × ℤ, ‖⟪Gabor.gaborSystemLp (hg.toLp g) α β nm, f⟫_ℂ‖ ^ 2

/-- Characterization of `HasGaborLowerBound`. -/
@[simp]
theorem hasGaborLowerBound_iff {g : ℝ → ℂ} {α β A : ℝ} :
    HasGaborLowerBound g α β A ↔
      0 < A ∧ ∃ hg : MemLp g 2 volume, ∀ f : Lp ℂ 2 (volume : Measure ℝ),
        A * ‖f‖ ^ 2 ≤ ∑' nm : ℤ × ℤ, ‖⟪Gabor.gaborSystemLp (hg.toLp g) α β nm, f⟫_ℂ‖ ^ 2 :=
  Iff.rfl

private lemma memLp_two_of_memWienerAlgebra {G : ℝ → ℂ} (hG : MemWienerAlgebra G) :
    MemLp G 2 volume := by
  obtain ⟨G', hae, hG', _⟩ := hG.exists_ae_eq_memWienerShiftSpace
  exact hG'.memLp_two.ae_eq hae

private lemma hasGaborBesselBound_of_memWienerAlgebra {G : ℝ → ℂ} (hG : MemWienerAlgebra G)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ c : ℝ, 0 < c ∧ HasGaborBesselBound G α β (c * wienerNorm G ^ 2) := by
  obtain ⟨c, hc0, hc⟩ := wiener_bessel_bound hα hβ
  have hGlp : MemLp G 2 volume := memLp_two_of_memWienerAlgebra hG
  refine ⟨c, hc0, hGlp, InnerProductSpace.isBesselFamily_iff.mpr
    ⟨mul_nonneg hc0.le (sq_nonneg _), fun f ↦ ?_⟩⟩
  have h1 := hc G hG hGlp f
  exact ⟨h1.1, h1.2.trans_eq (by ring)⟩

private lemma hasGaborBesselBound_const_mul {g : ℝ → ℂ} {α β B : ℝ}
    (hb : HasGaborBesselBound g α β B) (c : ℂ) :
    HasGaborBesselBound (fun x ↦ c * g x) α β (‖c‖ ^ 2 * B) := by
  obtain ⟨hg, hB⟩ := hb
  have hcg : MemLp (fun x ↦ c * g x) 2 volume := hg.const_mul c
  have hlp : hcg.toLp (fun x ↦ c * g x) = c • hg.toLp g := Lp.ext (by
    filter_upwards [hcg.coeFn_toLp, Lp.coeFn_smul c (hg.toLp g), hg.coeFn_toLp] with x h1 h2 h3
    simp only [Pi.smul_apply, smul_eq_mul] at h2 ⊢
    rw [h1, h2, h3])
  refine ⟨hcg, InnerProductSpace.isBesselFamily_iff.mpr
    ⟨mul_nonneg (sq_nonneg _) hB.nonneg, fun f ↦ ?_⟩⟩
  have hterm : ∀ nm : ℤ × ℤ,
      ‖⟪Gabor.gaborSystemLp (hcg.toLp (fun x ↦ c * g x)) α β nm, f⟫_ℂ‖ ^ 2 =
        ‖c‖ ^ 2 * ‖⟪Gabor.gaborSystemLp (hg.toLp g) α β nm, f⟫_ℂ‖ ^ 2 := by
    intro nm
    rw [hlp, Gabor.gaborSystemLp_apply, map_smul, inner_smul_left,
      norm_mul, RCLike.norm_conj, mul_pow, ← Gabor.gaborSystemLp_apply]
  simp_rw [hterm]
  refine ⟨(hB.summable f).mul_left (‖c‖ ^ 2), ?_⟩
  rw [tsum_mul_left, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hB.tsum_le f) (sq_nonneg _)

private lemma hasGaborBesselBound_add {g₁ g₂ : ℝ → ℂ} {α β B₁ B₂ : ℝ}
    (hb₁ : HasGaborBesselBound g₁ α β B₁) (hb₂ : HasGaborBesselBound g₂ α β B₂) :
    HasGaborBesselBound (fun x ↦ g₁ x + g₂ x) α β (2 * B₁ + 2 * B₂) := by
  obtain ⟨hg₁, hB₁⟩ := hb₁
  obtain ⟨hg₂, hB₂⟩ := hb₂
  have hg12 : MemLp (fun x ↦ g₁ x + g₂ x) 2 volume := hg₁.add hg₂
  have hlp : hg12.toLp (fun x ↦ g₁ x + g₂ x) = hg₁.toLp g₁ + hg₂.toLp g₂ := Lp.ext (by
    filter_upwards [hg12.coeFn_toLp, Lp.coeFn_add (hg₁.toLp g₁) (hg₂.toLp g₂),
      hg₁.coeFn_toLp, hg₂.coeFn_toLp] with x h1 h2 h3 h4
    simp only [Pi.add_apply] at h2 ⊢
    rw [h1, h2, h3, h4])
  refine ⟨hg12, InnerProductSpace.isBesselFamily_iff.mpr
    ⟨by linarith [hB₁.nonneg, hB₂.nonneg], fun f ↦ ?_⟩⟩
  have hterm_le : ∀ nm : ℤ × ℤ,
      ‖⟪Gabor.gaborSystemLp (hg12.toLp (fun x ↦ g₁ x + g₂ x)) α β nm, f⟫_ℂ‖ ^ 2 ≤
        2 * ‖⟪Gabor.gaborSystemLp (hg₁.toLp g₁) α β nm, f⟫_ℂ‖ ^ 2 +
          2 * ‖⟪Gabor.gaborSystemLp (hg₂.toLp g₂) α β nm, f⟫_ℂ‖ ^ 2 := by
    intro nm
    rw [hlp, Gabor.gaborSystemLp_apply, map_add, inner_add_left,
      ← Gabor.gaborSystemLp_apply, ← Gabor.gaborSystemLp_apply]
    have htri := norm_add_le (⟪Gabor.gaborSystemLp (hg₁.toLp g₁) α β nm, f⟫_ℂ)
      (⟪Gabor.gaborSystemLp (hg₂.toLp g₂) α β nm, f⟫_ℂ)
    nlinarith [sq_nonneg (‖⟪Gabor.gaborSystemLp (hg₁.toLp g₁) α β nm, f⟫_ℂ‖ -
      ‖⟪Gabor.gaborSystemLp (hg₂.toLp g₂) α β nm, f⟫_ℂ‖),
      norm_nonneg (⟪Gabor.gaborSystemLp (hg₁.toLp g₁) α β nm, f⟫_ℂ +
        ⟪Gabor.gaborSystemLp (hg₂.toLp g₂) α β nm, f⟫_ℂ)]
  have hsum_rhs := ((hB₁.summable f).mul_left 2).add ((hB₂.summable f).mul_left 2)
  refine ⟨Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm_le hsum_rhs, ?_⟩
  calc ∑' nm : ℤ × ℤ, ‖⟪Gabor.gaborSystemLp (hg12.toLp (fun x ↦ g₁ x + g₂ x)) α β nm, f⟫_ℂ‖ ^ 2
      ≤ ∑' nm : ℤ × ℤ, (2 * ‖⟪Gabor.gaborSystemLp (hg₁.toLp g₁) α β nm, f⟫_ℂ‖ ^ 2 +
          2 * ‖⟪Gabor.gaborSystemLp (hg₂.toLp g₂) α β nm, f⟫_ℂ‖ ^ 2) :=
        (Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hterm_le hsum_rhs).tsum_le_tsum
          hterm_le hsum_rhs
    _ = 2 * (∑' nm : ℤ × ℤ, ‖⟪Gabor.gaborSystemLp (hg₁.toLp g₁) α β nm, f⟫_ℂ‖ ^ 2) +
          2 * (∑' nm : ℤ × ℤ, ‖⟪Gabor.gaborSystemLp (hg₂.toLp g₂) α β nm, f⟫_ℂ‖ ^ 2) := by
        rw [Summable.tsum_add ((hB₁.summable f).mul_left 2) ((hB₂.summable f).mul_left 2),
          tsum_mul_left, tsum_mul_left]
    _ ≤ 2 * (B₁ * ‖f‖ ^ 2) + 2 * (B₂ * ‖f‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (hB₁.tsum_le f) zero_le_two)
          (mul_le_mul_of_nonneg_left (hB₂.tsum_le f) zero_le_two)
    _ = (2 * B₁ + 2 * B₂) * ‖f‖ ^ 2 := by ring

private lemma memLp_comp_mul_of_pos {g : ℝ → ℂ} (hg : MemLp g 2 volume) {s : ℝ} (hs : 0 < s) :
    MemLp (fun x ↦ g (s * x)) 2 volume := by
  let D := Lp.dilateLinearIsometryEquiv ℝ ℂ s hs.ne'
  let sc : ℂ := ((|s| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  have hfin : (Module.finrank ℝ ℝ : ℝ) = 1 := by simp
  have hae : (⇑(sc • D (hg.toLp g)) : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ g (s * x) := by
    filter_upwards [Lp.coeFn_smul sc (D (hg.toLp g)),
      Lp.coeFn_dilateLinearIsometryEquiv s hs.ne' (hg.toLp g),
      (Measure.quasiMeasurePreserving_smul volume hs.ne').ae_eq_comp hg.coeFn_toLp] with
      x h1 h2 h3
    simp only [sc, D, Pi.smul_apply, smul_eq_mul, Complex.real_smul, hfin,
      Function.comp_apply] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
    have hcancel : (|s| ^ (-(1 / 2 : ℝ)) : ℝ) * (|s| ^ ((1 / 2 : ℝ)) : ℝ) = 1 := by
      rw [← Real.rpow_add (abs_pos.mpr hs.ne'), neg_add_cancel, Real.rpow_zero]
    calc ((|s| ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (((|s| ^ ((1 / 2 : ℝ)) : ℝ) : ℂ) * g (s * x))
        = ((((|s| ^ (-(1 / 2 : ℝ)) : ℝ) * (|s| ^ ((1 / 2 : ℝ)) : ℝ) : ℝ) : ℂ)) * g (s * x) := by
          push_cast; ring
      _ = g (s * x) := by rw [hcancel, Complex.ofReal_one, one_mul]
  exact (Lp.memLp (sc • D (hg.toLp g))).ae_eq hae

private lemma gaborSystemLp_sub {g₁ g₂ : ℝ → ℂ} (hg₁ : MemLp g₁ 2 volume) (hg₂ : MemLp g₂ 2 volume)
    (α β : ℝ) (nm : ℤ × ℤ) :
    Gabor.gaborSystemLp (hg₁.toLp g₁) α β nm - Gabor.gaborSystemLp (hg₂.toLp g₂) α β nm =
      Gabor.gaborSystemLp ((hg₁.sub hg₂).toLp (fun x ↦ g₁ x - g₂ x)) α β nm := by
  have hsub : MemLp (fun x ↦ g₁ x - g₂ x) 2 volume := hg₁.sub hg₂
  have hlp : hg₁.toLp g₁ - hg₂.toLp g₂ = hsub.toLp (fun x ↦ g₁ x - g₂ x) := Lp.ext (by
    filter_upwards [Lp.coeFn_sub (hg₁.toLp g₁) (hg₂.toLp g₂),
      hg₁.coeFn_toLp, hg₂.coeFn_toLp, hsub.coeFn_toLp] with x h1 h2 h3 h4
    simp only [Pi.sub_apply] at h1 ⊢
    rw [h1, h2, h3, h4])
  rw [Gabor.gaborSystemLp_apply, Gabor.gaborSystemLp_apply, Gabor.gaborSystemLp_apply,
    ← map_sub, hlp, MemLp.toLp_congr hsub (hg₁.sub hg₂) .rfl]

/-! ### Abstract Perturbation Space Openness (`Remark 2.2`, `main.tex:276-278`) -/

/-- Remark 2.2 (`main.tex:276-278`): if `h : ℝ → ℂ` satisfies a Gabor Bessel bound at every
`(α, β) ∈ (0, ∞)²` and the dilation difference `x ↦ h x - h (s * x)` has Gabor Bessel constant
tending to `0` as `s → 1`, then for any `A` in class `C`, `γ : ℝ`, `g(x) = A(x) * |x|^γ + h(x)`,
and `c > 0`, the hyperbola slice `{α > 0 | (α, c / α) ∈ Gabor.gaborFrameSet g}` is open. -/
theorem remark_abstract_space_open {A h : ℝ → ℂ} (hA : IsClassC A) (γ : ℝ)
    (hh_bessel : ∀ α β : ℝ, 0 < α → 0 < β → ∃ B : ℝ, HasGaborBesselBound h α β B)
    (hh_dil : ∀ α β : ℝ, 0 < α → 0 < β → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ s : ℝ in 𝓝 1, ∃ C : ℝ, C < ε ∧ HasGaborBesselBound (fun x ↦ h x - h (s * x)) α β C)
    {c : ℝ} (hc : 0 < c) :
    IsOpen {α : ℝ | 0 < α ∧ (α, c / α) ∈ Gabor.gaborFrameSet
      (fun x : ℝ ↦ A x * ((|x| ^ γ : ℝ) : ℂ) + h x)} := by
  let g : ℝ → ℂ := fun x ↦ A x * ((|x| ^ γ : ℝ) : ℂ) + h x
  rw [isOpen_iff_mem_nhds]
  intro α₀ ⟨hα₀, hmem₀⟩
  let β₀ : ℝ := c / α₀
  have hβ₀ : 0 < β₀ := div_pos hc hα₀
  have hframe₀ : Gabor.IsGaborFrame g α₀ β₀ := (Gabor.mem_gaborFrameSet_iff.mp hmem₀).2.2
  obtain ⟨hg_lp, hfr_lp⟩ := Gabor.isGaborFrame_iff.mp hframe₀
  obtain ⟨A_fr, B_fr, hfr⟩ := Gabor.isGaborFrameLp_iff.mp hfr_lp
  have hA_fr0 : 0 < A_fr := (InnerProductSpace.isHilbertFrame_iff.mp hfr).1
  obtain ⟨B_h, hB_h⟩ := hh_bessel α₀ β₀ hα₀ hβ₀
  obtain ⟨cW, hcW0, hcW⟩ := wiener_bessel_bound hα₀ hβ₀
  obtain ⟨hAmem, hAtend⟩ := classC_dilation_tendsto_zero hA γ
  have hscale_tend : Tendsto (fun s : ℝ ↦ ‖((1 - s ^ (-γ) : ℝ) : ℂ)‖ ^ 2 * B_h) (𝓝 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ ‖((1 - s ^ (-γ) : ℝ) : ℂ)‖ ^ 2 * B_h) 1 :=
      (((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.sub
        (continuousAt_id.rpow_const (Or.inl one_ne_zero)))).norm.pow 2).mul continuousAt_const)
    simpa using hcont.tendsto
  have hscale_ev : ∀ᶠ s : ℝ in 𝓝 1, ‖((1 - s ^ (-γ) : ℝ) : ℂ)‖ ^ 2 * B_h < A_fr / 8 :=
    hscale_tend.eventually (gt_mem_nhds (by positivity))
  have hs_pow_ev : ∀ᶠ s : ℝ in 𝓝 1, |s ^ (-γ)| ^ 2 ≤ (2 : ℝ) ^ (2 * |γ|) + 1 := by
    have hcont : ContinuousAt (fun s : ℝ ↦ |s ^ (-γ)| ^ 2) 1 :=
      ((continuousAt_id.rpow_const (Or.inl one_ne_zero)).norm.pow 2)
    have hlt : (1 : ℝ) < (2 : ℝ) ^ (2 * |γ|) + 1 := by
      have : 0 < (2 : ℝ) ^ (2 * |γ|) := Real.rpow_pos_of_pos zero_lt_two _
      linarith
    exact (hcont.tendsto.eventually (gt_mem_nhds (by simpa using hlt))).mono fun _ hs ↦ hs.le
  let M_s : ℝ := (2 : ℝ) ^ (2 * |γ|) + 1
  have hM_s0 : 0 < M_s := by
    have : 0 < (2 : ℝ) ^ (2 * |γ|) := Real.rpow_pos_of_pos zero_lt_two _
    dsimp only [M_s]; linarith
  have hA_ev : ∀ᶠ s : ℝ in 𝓝 1,
      2 * (cW * wienerNorm (fun x ↦ (A x - A (s * x)) * ((|x| ^ γ : ℝ) : ℂ)) ^ 2) < A_fr / 4 := by
    have ht : Tendsto (fun s : ℝ ↦
        2 * (cW * wienerNorm (fun x ↦ (A x - A (s * x)) * ((|x| ^ γ : ℝ) : ℂ)) ^ 2))
        (𝓝 1) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (tendsto_const_nhds.mul (hAtend.pow 2)))
    exact ht.eventually (gt_mem_nhds (by positivity))
  have hh_ev := hh_dil α₀ β₀ hα₀ hβ₀ (A_fr / (16 * M_s)) (by positivity)
  have hIoo_ev : ∀ᶠ s : ℝ in 𝓝 1, 1 / 2 < s ∧ s < 2 :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have hs_nhds : ∀ᶠ s : ℝ in 𝓝 1,
      (s * α₀, c / (s * α₀)) ∈ Gabor.gaborFrameSet g := by
    filter_upwards [hIoo_ev, hscale_ev, hs_pow_ev, hA_ev, hh_ev] with
      s ⟨hs1, hs2⟩ hsc hsp hA_b ⟨C_h, hC_h_lt, hC_h⟩
    have hs0 : 0 < s := by linarith
    let g_s : ℝ → ℂ := fun x ↦ ((s ^ (-γ) : ℝ) : ℂ) * g (s * x)
    let gDiff : ℝ → ℂ := fun x ↦ g x - g_s x
    have hg_s_lp : MemLp g_s 2 volume := (memLp_comp_mul_of_pos hg_lp hs0).const_mul _
    have hgDiff_lp : MemLp gDiff 2 volume := hg_lp.sub hg_s_lp
    have hdecomp : gDiff = fun x ↦
        (((1 - s ^ (-γ) : ℝ) : ℂ) * h x +
          ((s ^ (-γ) : ℝ) : ℂ) * (h x - h (s * x))) +
        (A x - A (s * x)) * ((|x| ^ γ : ℝ) : ℂ) := by
      funext x
      dsimp only [gDiff, g_s, g]
      have hpow : |s * x| ^ γ = s ^ γ * |x| ^ γ := by
        rw [abs_mul, abs_of_pos hs0, Real.mul_rpow hs0.le (abs_nonneg x)]
      have hcancel : s ^ (-γ) * s ^ γ = 1 := by
        rw [Real.rpow_neg hs0.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hs0 γ).ne']
      have hc_id : ((s ^ (-γ) : ℝ) : ℂ) * (A (s * x) * ((|s * x| ^ γ : ℝ) : ℂ)) =
          A (s * x) * ((|x| ^ γ : ℝ) : ℂ) := by
        rw [hpow]; push_cast
        calc ((s ^ (-γ) : ℝ) : ℂ) * (A (s * x) * (((s ^ γ : ℝ) : ℂ) * ((|x| ^ γ : ℝ) : ℂ)))
            = (((s ^ (-γ) * s ^ γ : ℝ) : ℂ)) * (A (s * x) * ((|x| ^ γ : ℝ) : ℂ)) := by
                push_cast; ring
          _ = A (s * x) * ((|x| ^ γ : ℝ) : ℂ) := by rw [hcancel, Complex.ofReal_one, one_mul]
      calc A x * ((|x| ^ γ : ℝ) : ℂ) + h x -
            ((s ^ (-γ) : ℝ) : ℂ) * (A (s * x) * ((|s * x| ^ γ : ℝ) : ℂ) + h (s * x))
          = (h x - ((s ^ (-γ) : ℝ) : ℂ) * h (s * x)) +
              (A x * ((|x| ^ γ : ℝ) : ℂ) -
                ((s ^ (-γ) : ℝ) : ℂ) * (A (s * x) * ((|s * x| ^ γ : ℝ) : ℂ))) := by ring
        _ = (((1 - s ^ (-γ) : ℝ) : ℂ) * h x +
              ((s ^ (-γ) : ℝ) : ℂ) * (h x - h (s * x))) +
              (A x - A (s * x)) * ((|x| ^ γ : ℝ) : ℂ) := by
            rw [hc_id]; push_cast; ring
    have hb_term1 := hasGaborBesselBound_const_mul hB_h ((1 - s ^ (-γ) : ℝ) : ℂ)
    have hb_term2 := hasGaborBesselBound_const_mul hC_h ((s ^ (-γ) : ℝ) : ℂ)
    have hb_hpart := hasGaborBesselBound_add hb_term1 hb_term2
    have hb_Apart : HasGaborBesselBound
        (fun x ↦ (A x - A (s * x)) * ((|x| ^ γ : ℝ) : ℂ)) α₀ β₀
        (cW * wienerNorm (fun x ↦ (A x - A (s * x)) * ((|x| ^ γ : ℝ) : ℂ)) ^ 2) := by
      have hAW : MemWienerAlgebra (fun x ↦ (A x - A (s * x)) * ((|x| ^ γ : ℝ) : ℂ)) :=
        (memContinuousWienerAlgebra_iff.mp (hAmem s hs1 hs2)).1
      have hAlp : MemLp (fun x ↦ (A x - A (s * x)) * ((|x| ^ γ : ℝ) : ℂ)) 2 volume :=
        memLp_two_of_memWienerAlgebra hAW
      refine ⟨hAlp, InnerProductSpace.isBesselFamily_iff.mpr
        ⟨mul_nonneg hcW0.le (sq_nonneg _), fun f ↦ ?_⟩⟩
      have h1 := hcW _ hAW hAlp f
      exact ⟨h1.1, h1.2.trans_eq (by ring)⟩
    have hb_tot := hasGaborBesselBound_add hb_hpart hb_Apart
    rw [← hdecomp] at hb_tot
    obtain ⟨hgDiff_lp', hB_tot⟩ := hb_tot
    let C_tot : ℝ := 2 * (2 * (‖((1 - s ^ (-γ) : ℝ) : ℂ)‖ ^ 2 * B_h) +
        2 * (‖((s ^ (-γ) : ℝ) : ℂ)‖ ^ 2 * C_h)) +
      2 * (cW * wienerNorm (fun x ↦ (A x - A (s * x)) * ((|x| ^ γ : ℝ) : ℂ)) ^ 2)
    have hC_lt : C_tot < A_fr := by
      have hnorm_sp : ‖((s ^ (-γ) : ℝ) : ℂ)‖ ^ 2 ≤ M_s := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact hsp
      have hC_h0 : 0 ≤ C_h := (Exists.choose_spec hC_h).nonneg
      have hprod : ‖((s ^ (-γ) : ℝ) : ℂ)‖ ^ 2 * C_h ≤ M_s * C_h :=
        mul_le_mul_of_nonneg_right hnorm_sp hC_h0
      have hMC : M_s * C_h < A_fr / 16 := by
        calc M_s * C_h < M_s * (A_fr / (16 * M_s)) :=
              mul_lt_mul_of_pos_left hC_h_lt hM_s0
          _ = A_fr / 16 := by field_simp [hM_s0.ne']
      dsimp only [C_tot]; linarith
    have hdiff_fam : InnerProductSpace.IsBesselFamily ℂ
        (fun nm : ℤ × ℤ ↦
          Gabor.gaborSystemLp (hg_lp.toLp g) α₀ β₀ nm -
            Gabor.gaborSystemLp (hg_s_lp.toLp g_s) α₀ β₀ nm) C_tot := by
      have hfam_eq : (fun nm : ℤ × ℤ ↦
          Gabor.gaborSystemLp (hg_lp.toLp g) α₀ β₀ nm -
            Gabor.gaborSystemLp (hg_s_lp.toLp g_s) α₀ β₀ nm) =
          Gabor.gaborSystemLp (hgDiff_lp'.toLp gDiff) α₀ β₀ := by
        funext nm
        rw [gaborSystemLp_sub hg_lp hg_s_lp α₀ β₀ nm, MemLp.toLp_congr hgDiff_lp hgDiff_lp' .rfl]
      rw [hfam_eq]; exact hB_tot
    have hfr_gs : Gabor.IsGaborFrame g_s α₀ β₀ :=
      Gabor.isGaborFrame_iff.mpr ⟨hg_s_lp, Gabor.isGaborFrameLp_iff.mpr
        ⟨_, _, isHilbertFrame_perturbation_of_isBesselFamily hfr hdiff_fam hC_lt⟩⟩
    have hsc_ne : ((s ^ (-γ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hs0 (-γ)).ne'
    have hfr_dil : Gabor.IsGaborFrame g (s * α₀) (β₀ / s) := by
      rw [← Gabor.isGaborFrame_comp_mul_iff hs0.ne',
        ← Gabor.isGaborFrame_const_mul_iff hsc_ne (fun x ↦ g (s * x))]
      exact hfr_gs
    have hβ_eq : c / (s * α₀) = β₀ / s := by
      dsimp only [β₀]; rw [div_div, mul_comm s α₀]
    rw [Gabor.mem_gaborFrameSet_iff, hβ_eq]
    exact ⟨mul_pos hs0 hα₀, div_pos hβ₀ hs0, hfr_dil⟩
  let e : ℝ ≃ₜ ℝ := Homeomorph.mulRight₀ α₀ hα₀.ne'
  have hnhds : Filter.map e (𝓝 1) = 𝓝 α₀ := by
    rw [e.map_nhds_eq 1]; simp [e]
  rw [← hnhds, Filter.mem_map]
  filter_upwards [hIoo_ev, hs_nhds] with s ⟨hs1, _⟩ hs_mem
  exact ⟨mul_pos (by linarith) hα₀, hs_mem⟩

/-! ### Main Theorem (`Theorem 1.1`, `main.tex:214-216`) -/

/-- Theorem 1.1 (main theorem, `main.tex:214-216`): let `A` belong to class `C`, `γ ∈ ℝ`, and
`h ∈ W₀`. For `g(x) = A(x) |x|^γ + h(x)` and any `c > 0`, the set of `α > 0` such that
`(α, c / α)` belongs to the Gabor frame set `ℱ_g` is open. -/
theorem theorem_main {A h : ℝ → ℂ} (hA : IsClassC A) (γ : ℝ)
    (hh : MemContinuousWienerAlgebra h) {c : ℝ} (hc : 0 < c) :
    IsOpen {α : ℝ | 0 < α ∧ (α, c / α) ∈ Gabor.gaborFrameSet
      (fun x : ℝ ↦ A x * ((|x| ^ γ : ℝ) : ℂ) + h x)} := by
  refine remark_abstract_space_open hA γ ?_ ?_ hc
  · intro α β hα hβ
    obtain ⟨_, _, hb⟩ := hasGaborBesselBound_of_memWienerAlgebra
      (memContinuousWienerAlgebra_iff.mp hh).1 hα hβ
    exact ⟨_, hb⟩
  · intro α β hα hβ ε hε
    obtain ⟨cW, hcW0, hcW⟩ := wiener_bessel_bound hα hβ
    have ht : Tendsto (fun s : ℝ ↦ cW * wienerNorm (fun x ↦ h x - h (s * x)) ^ 2)
        (𝓝 1) (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul ((wienerZero_dilation_tendsto_zero hh).pow 2))
    filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2),
      ht.eventually (gt_mem_nhds hε)] with s ⟨hs1, hs2⟩ hlt
    have hdiff_mem : MemWienerAlgebra (fun x ↦ h x - h (s * x)) := by
      have hA0 : IsClassC 0 := by
        rw [isClassC_def]
        exact ⟨continuous_zero, 1, 2, zero_lt_one, one_lt_two, 0, 0,
          fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
      have h1 := (singular_plus_wienerZero_diff_tendsto_zero hA0 0 hh).2.1 s hs1 hs2
      have heq : (fun x : ℝ ↦ h x - h (s * x)) =
          fun x : ℝ ↦ (0 : ℝ → ℂ) x * ((|x| ^ (0 : ℝ) : ℝ) : ℂ) + h x -
            ((s ^ (-(0 : ℝ)) : ℝ) : ℂ) * ((0 : ℝ → ℂ) (s * x) *
              ((|s * x| ^ (0 : ℝ) : ℝ) : ℂ) + h (s * x)) := by
        funext x; simp
      rw [heq]
      exact (memContinuousWienerAlgebra_iff.mp h1).1
    have hdiff_lp : MemLp (fun x ↦ h x - h (s * x)) 2 volume :=
      memLp_two_of_memWienerAlgebra hdiff_mem
    refine ⟨cW * wienerNorm (fun x ↦ h x - h (s * x)) ^ 2, hlt, hdiff_lp,
      InnerProductSpace.isBesselFamily_iff.mpr
        ⟨mul_nonneg hcW0.le (sq_nonneg _), fun f ↦ ?_⟩⟩
    have h1 := hcW _ hdiff_mem hdiff_lp f
    exact ⟨h1.1, h1.2.trans_eq (by ring)⟩

/-- Theorem 1.1 (`main.tex:214-216`) specialized to real asymptotic limits `IsRealClassC A`
(Definition 1, `main.tex:205-207`). -/
theorem theorem_main_realClassC {A h : ℝ → ℂ} (hA : IsRealClassC A) (γ : ℝ)
    (hh : MemContinuousWienerAlgebra h) {c : ℝ} (hc : 0 < c) :
    IsOpen {α : ℝ | 0 < α ∧ (α, c / α) ∈ Gabor.gaborFrameSet
      (fun x : ℝ ↦ A x * ((|x| ^ γ : ℝ) : ℂ) + h x)} :=
  theorem_main hA.toIsClassC γ hh hc

/-! ### Openness for `h ∈ \widehat{W₀}` (`Remark 2.2`, `main.tex:277-278`) -/

private lemma fourierTransform_comp_mul_ae {h : ℝ → ℂ} {s : ℝ} (hs : 0 < s) :
    𝓕 (fun x : ℝ ↦ h (s * x)) = fun ξ : ℝ ↦ ((s⁻¹ : ℝ) : ℂ) * (𝓕 h) (ξ / s) := by
  funext ξ
  rw [Real.fourier_eq, Real.fourier_eq]
  have h1 : ∫ v : ℝ, Real.fourierChar (-⟪v, ξ⟫_ℝ) • h (s * v) =
      s⁻¹ • ∫ u : ℝ, Real.fourierChar (-⟪u / s, ξ⟫_ℝ) • h u := by
    have := Measure.integral_comp_mul_left
      (fun u : ℝ ↦ Real.fourierChar (-⟪u / s, ξ⟫_ℝ) • h u) s
    simpa only [abs_of_pos (inv_pos.mpr hs), mul_div_cancel_left₀ _ hs.ne'] using this
  rw [h1, Complex.real_smul]
  congr 2; funext u
  have harg : -⟪u / s, ξ⟫_ℝ = -⟪u, ξ / s⟫_ℝ := by
    simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [harg]

private lemma hasGaborBesselBound_fourier_iff {h : ℝ → ℂ} (hh₁ : Integrable h volume)
    (hh₂ : MemLp h 2 volume) {α β B : ℝ} :
    HasGaborBesselBound h α β B ↔ HasGaborBesselBound (𝓕 h) β α B := by
  let Fh : ℝ → ℂ := 𝓕 h
  have hFh₂ : MemLp Fh 2 volume := hh₁.memLp_fourier_two hh₂
  have htoLp : Lp.fourierTransformₗᵢ ℝ ℂ (hh₂.toLp h) = hFh₂.toLp Fh :=
    Lp.ext ((hh₁.coeFn_fourier_toLp hh₂).trans hFh₂.coeFn_toLp.symm)
  let σ : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun km ↦ (km.2, -km.1), invFun := fun km ↦ (-km.2, km.1),
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp }
  let u : ℤ × ℤ → ℂ := fun km ↦ Complex.exp (2 * Real.pi * Complex.I * (α * km.1) * (β * km.2))
  have hu : ∀ km : ℤ × ℤ, ‖u km‖ = 1 := fun km ↦ by
    simpa only [u, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc] using
      norm_exp_two_pi_mul_I ((α * km.1) * (β * km.2))
  have hmap : (fun km ↦ Lp.fourierTransformₗᵢ ℝ ℂ
      (Gabor.gaborSystemLp (hh₂.toLp h) α β km)) =
      fun km ↦ u km • (Gabor.gaborSystemLp (hFh₂.toLp Fh) β α ∘ σ) km :=
    funext fun ⟨k, m⟩ ↦ by
      simp only [Gabor.gaborSystemLp_apply, Function.comp_apply, σ, Equiv.coe_fn_mk,
        Gabor.fourierTransform_timeFreqShiftLp, u, Int.cast_neg, mul_neg, htoLp]; push_cast; rfl
  have hb_iff : InnerProductSpace.IsBesselFamily ℂ
      (Gabor.gaborSystemLp (hh₂.toLp h) α β) B ↔
      InnerProductSpace.IsBesselFamily ℂ
      (Gabor.gaborSystemLp (hFh₂.toLp Fh) β α) B := by
    rw [← InnerProductSpace.isBesselFamily_map_linearIsometryEquiv_iff
        (Lp.fourierTransformₗᵢ ℝ ℂ), hmap]
    simp only [InnerProductSpace.isBesselFamily_iff, Function.comp_apply, inner_smul_left,
      norm_mul, RCLike.norm_conj, hu, one_mul]
    refine and_congr_right fun _ ↦ ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
    · refine ⟨σ.summable_iff.mp (h f).1, ?_⟩
      rw [← σ.tsum_eq (fun i ↦ ‖⟪Gabor.gaborSystemLp (hFh₂.toLp Fh) β α i, f⟫_ℂ‖ ^ 2)]
      exact (h f).2
    · refine ⟨σ.summable_iff.mpr (h f).1, ?_⟩
      rw [σ.tsum_eq (fun i ↦ ‖⟪Gabor.gaborSystemLp (hFh₂.toLp Fh) β α i, f⟫_ℂ‖ ^ 2)]
      exact (h f).2
  refine ⟨fun ⟨hh₂', hb⟩ ↦ ⟨hFh₂, hb_iff.mp (by rwa [MemLp.toLp_congr hh₂ hh₂' .rfl])⟩,
    fun ⟨hFh₂', hb⟩ ↦ ⟨hh₂, hb_iff.mpr (by rwa [MemLp.toLp_congr hFh₂ hFh₂' .rfl])⟩⟩

/-- Remark 2.2 (`main.tex:277-278`): Theorem 1.1 also holds when `h ∈ \widehat{W₀}`, i.e., when
`h ∈ L¹(ℝ) ∩ L²(ℝ)` and `𝓕 h ∈ W₀`. -/
theorem theorem_main_fourier_wienerZero {A h : ℝ → ℂ} (hA : IsClassC A) (γ : ℝ)
    (hh₁ : Integrable h volume) (hh₂ : MemLp h 2 volume)
    (hFh : MemContinuousWienerAlgebra (𝓕 h)) {c : ℝ} (hc : 0 < c) :
    IsOpen {α : ℝ | 0 < α ∧ (α, c / α) ∈ Gabor.gaborFrameSet
      (fun x : ℝ ↦ A x * ((|x| ^ γ : ℝ) : ℂ) + h x)} := by
  refine remark_abstract_space_open hA γ ?_ ?_ hc
  · intro α β hα hβ
    obtain ⟨_, _, hb⟩ := hasGaborBesselBound_of_memWienerAlgebra
      (memContinuousWienerAlgebra_iff.mp hFh).1 hβ hα
    exact ⟨_, (hasGaborBesselBound_fourier_iff hh₁ hh₂).mpr hb⟩
  · intro α β hα hβ ε hε
    obtain ⟨cW, hcW0, hcW⟩ := wiener_bessel_bound hβ hα
    have ht_inv : Tendsto (fun s : ℝ ↦
        cW * wienerNorm (fun ξ ↦ (𝓕 h) ξ - (((s⁻¹) ^ (-(-1 : ℝ)) : ℝ) : ℂ) *
          (𝓕 h) (s⁻¹ * ξ)) ^ 2) (𝓝 1) (𝓝 0) := by
      have hinv : Tendsto (fun s : ℝ ↦ s⁻¹) (𝓝 (1 : ℝ)) (𝓝 (1 : ℝ)) := by
        simpa using (continuousAt_inv₀ (one_ne_zero : (1 : ℝ) ≠ 0)).tendsto
      have h1 := (wienerZero_scaled_dilation_tendsto_zero hFh (-1)).comp hinv
      simpa [Function.comp_def] using (tendsto_const_nhds.mul (h1.pow 2))
    filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2),
      ht_inv.eventually (gt_mem_nhds hε)] with s ⟨hs1, hs2⟩ hlt
    have hs0 : 0 < s := by linarith
    have hhs₁ : Integrable (fun x : ℝ ↦ h (s * x)) volume :=
      hh₁.comp_mul_left' hs0.ne'
    have hhs₂ : MemLp (fun x : ℝ ↦ h (s * x)) 2 volume := memLp_comp_mul_of_pos hh₂ hs0
    have hdiff₁ : Integrable (fun x : ℝ ↦ h x - h (s * x)) volume := hh₁.sub hhs₁
    have hdiff₂ : MemLp (fun x : ℝ ↦ h x - h (s * x)) 2 volume := hh₂.sub hhs₂
    have hFdiff : 𝓕 (fun x ↦ h x - h (s * x)) =
        fun ξ ↦ (𝓕 h) ξ - (((s⁻¹) ^ (-(-1 : ℝ)) : ℝ) : ℂ) * (𝓕 h) (s⁻¹ * ξ) := by
      have hlin : ∀ ξ : ℝ, 𝓕 (fun x ↦ h x - h (s * x)) ξ = 𝓕 h ξ - 𝓕 (fun x ↦ h (s * x)) ξ := by
        intro ξ
        rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq]
        simp_rw [smul_sub]
        exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr hh₁)
          ((Real.fourierIntegral_convergent_iff ξ).mpr hhs₁)
      funext ξ
      rw [hlin ξ, fourierTransform_comp_mul_ae hs0]
      simp only [neg_neg, Real.rpow_one, inv_mul_eq_div]
    have hFdiff_mem : MemWienerAlgebra (𝓕 (fun x ↦ h x - h (s * x))) := by
      rw [hFdiff]
      have hA0 : IsClassC 0 := by
        rw [isClassC_def]
        exact ⟨continuous_zero, 1, 2, zero_lt_one, one_lt_two, 0, 0,
          fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
      have h1 := (singular_plus_wienerZero_diff_tendsto_zero hA0 (-1) hFh).2.1
        s⁻¹ (by rw [lt_inv_comm₀ (by norm_num) hs0]; linarith)
        (by rw [inv_lt_comm₀ hs0 (by norm_num)]; linarith)
      have heq : (fun ξ : ℝ ↦ (𝓕 h) ξ - (((s⁻¹) ^ (-(-1 : ℝ)) : ℝ) : ℂ) * (𝓕 h) (s⁻¹ * ξ)) =
          fun ξ : ℝ ↦ (0 : ℝ → ℂ) ξ * ((|ξ| ^ (-1 : ℝ) : ℝ) : ℂ) + (𝓕 h) ξ -
            (((s⁻¹) ^ (-(-1 : ℝ)) : ℝ) : ℂ) * ((0 : ℝ → ℂ) (s⁻¹ * ξ) *
              ((|s⁻¹ * ξ| ^ (-1 : ℝ) : ℝ) : ℂ) + (𝓕 h) (s⁻¹ * ξ)) := by
        funext ξ; simp
      rw [heq]
      exact (memContinuousWienerAlgebra_iff.mp h1).1
    have hFdiff_lp : MemLp (𝓕 (fun x ↦ h x - h (s * x))) 2 volume :=
      memLp_two_of_memWienerAlgebra hFdiff_mem
    refine ⟨_, hlt, (hasGaborBesselBound_fourier_iff hdiff₁ hdiff₂).mpr
      ⟨hFdiff_lp, InnerProductSpace.isBesselFamily_iff.mpr
        ⟨mul_nonneg hcW0.le (sq_nonneg _), fun f ↦ ?_⟩⟩⟩
    have h_est := hcW _ hFdiff_mem hFdiff_lp f
    refine ⟨h_est.1, h_est.2.trans_eq ?_⟩
    rw [hFdiff]
    simp only [neg_neg]
    ring

end Papers.arxiv_2404_00585
