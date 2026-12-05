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
# Counterexample to the Restricted Inner Domain in Supercritical Exterior Cylinder Estimates

In `main.tex` (`arXiv:2412.07439`), `\label{lemma 3.2}`
(`\label{eq 3.5}`, lines 612–617) asserts that for $p \ge 1$, $s \in (0, 1)$, $\alpha \ge 0$ with
$s p + \alpha > Q - 2$, and $r > 0$, there exist $C = C(n, p, s, \alpha) > 0$ and
$m = m(n, p, s) \in \mathbb{N}$ such that for every $f \in C_c(\mathbb{H}^n)$,
$$
\int_{B^c} \frac{|f(\xi)|^p}{\|z\|^{s p + \alpha}} \, d\xi
\le C \left(
  \int_{B^c} \int_{B^c}
    \frac{|f(\xi) - f(\xi')|^p}{d(\xi^{-1} \cdot \xi')^{Q + s p} \, \|z' - z\|^\alpha}
    \, d\xi' \, d\xi
  + \int_A \frac{|f(\xi)|^p}{\|z\|^{s p + \alpha}} \, d\xi
\right),
$$
where $B = B_z(0, 2^m r)$ and $A = B_z(0, 2^m r) \setminus B_z(0, r)$.

This module proves that the literal inequality above does not hold for any $n \ge 1$ (`[NeZero n]`)
even when $r > 0$ is fixed and $C, m$ are allowed to depend on $r$. Because both variables of the
double integral are restricted to $B^c \times B^c$, jumps of $f$ across the cylinder boundary
$\|z\| = 2^m r$ do not contribute to the Gagliardo term, while a sharp radial cutoff supported in
$\{2^m r - \varepsilon \le \|z\| \le 2^m r\}$ makes the $A$-integral arbitrarily small for fixed
vertical scale $L^2$. Dilating `koranyiTent 1 2` by $L^{-1}$ produces left-hand side growth of order
$L^2$, whereas the $B^c \times B^c$ Gagliardo energy scales as $L^{Q - (s p + \alpha)} = o(L^2)$
whenever $s p + \alpha > Q - 2$.

## Main declarations

- `Papers.arxiv_2412_07439.not_lemma_3_2_restricted_inner_domain_of_params`
- `Papers.arxiv_2412_07439.not_lemma_3_2_restricted_inner_domain`
- `Papers.arxiv_2412_07439.not_lemma_3_2_literal`

## Source correspondence

- `main.tex` (`arXiv:2412.07439`):
  - Section 3 (`\label{lemma 3.2}`, lines 612–648):
    `Papers.arxiv_2412_07439.not_lemma_3_2_restricted_inner_domain_of_params`,
    `Papers.arxiv_2412_07439.not_lemma_3_2_restricted_inner_domain`,
    `Papers.arxiv_2412_07439.not_lemma_3_2_literal`.

## Formalization Notes

- **Statement discrepancy (`\label{lemma 3.2}`, lines 615 & 646)**: The inner
  domain of the fractional Gagliardo double integral is printed as $B^c = B_z(0, 2^m r)^c$ instead
  of $\mathscr{D} = B_z(0, r)^c$ (used in the proof via $\mathscr{D} = B_z(0, r)^c$ on line 620 and
  `\label{property 4}` on line 645). Restricting both variables to $B^c \times B^c$ fails to
  control jumps across $\|z\| = 2^m r$; see `README.md` (`## Formalization Notes`). The repaired
  statement in `WholeSpaceExterior.lean` integrates over $(\xi, \xi') \in B^c \times B_z(0, r)^c$
  (or $\mathscr{D} \times \mathscr{D}$).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped CompactlySupported ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_07439

open HeisenbergGroupN

/-! ### 1. Dilated Tent and Radial Cutoff Test Family -/

section ErratumHelpers
variable {n : ℕ}

private theorem continuous_dilation_erratum (r : ℝ) :
    Continuous (dilation r : HeisenbergGroupN n → HeisenbergGroupN n) := by
  refine homeomorphProd.comp_continuous_iff.mp ?_
  have hcomp : (homeomorphProd (n := n)) ∘ dilation r =
      fun ξ : HeisenbergGroupN n ↦ (r • ξ.x, r • ξ.y, r ^ 2 * ξ.τ) := by
    ext ξ <;> simp
  rw [hcomp]
  exact (continuous_x.const_smul r).prodMk
    ((continuous_y.const_smul r).prodMk (continuous_const.mul continuous_τ))

private noncomputable def dilationHomeomorph {L : ℝ} (hL : 0 < L) :
    HeisenbergGroupN n ≃ₜ HeisenbergGroupN n where
  toFun := dilation L
  invFun := dilation L⁻¹
  left_inv ξ := by rw [dilation_dilation, inv_mul_cancel₀ hL.ne', dilation_one]
  right_inv ξ := by rw [dilation_dilation, mul_inv_cancel₀ hL.ne', dilation_one]
  continuous_toFun := continuous_dilation_erratum L
  continuous_invFun := continuous_dilation_erratum L⁻¹

private noncomputable def radialCutoff (R₀ ε u : ℝ) : ℝ :=
  min 1 (max 0 ((u - (R₀ - ε)) / ε))

private lemma continuous_radialCutoff (R₀ ε : ℝ) : Continuous (radialCutoff R₀ ε) := by
  unfold radialCutoff; fun_prop

private lemma radialCutoff_nonneg (R₀ ε u : ℝ) : 0 ≤ radialCutoff R₀ ε u :=
  le_min zero_le_one (le_max_left 0 _)

private lemma radialCutoff_le_one (R₀ ε u : ℝ) : radialCutoff R₀ ε u ≤ 1 :=
  min_le_left 1 _

private lemma radialCutoff_eq_one {R₀ ε u : ℝ} (hε : 0 < ε) (hu : R₀ ≤ u) :
    radialCutoff R₀ ε u = 1 := by
  unfold radialCutoff
  have h1 : 1 ≤ (u - (R₀ - ε)) / ε := (one_le_div hε).mpr (by linarith)
  exact min_eq_left (h1.trans (le_max_right 0 _))

private lemma radialCutoff_eq_zero {R₀ ε u : ℝ} (hε : 0 < ε) (hu : u ≤ R₀ - ε) :
    radialCutoff R₀ ε u = 0 := by
  unfold radialCutoff
  have h0 : (u - (R₀ - ε)) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le
  rw [max_eq_left h0, min_eq_right zero_le_one]

private noncomputable def cutoffTentCc {L : ℝ} (hL : 0 < L) (R₀ ε : ℝ) :
    C_c(HeisenbergGroupN n, ℝ) :=
  ⟨⟨fun ξ ↦ radialCutoff R₀ ε ‖horizProj ξ‖ * koranyiTent 1 2 (dilation L⁻¹ ξ),
    ((continuous_radialCutoff R₀ ε).comp continuous_horizProj.norm).mul
      ((continuous_koranyiTent 1 2).comp (continuous_dilation_erratum L⁻¹))⟩,
    ((hasCompactSupport_koranyiTent (1 : HeisenbergGroupN n) 2).comp_homeomorph
      (dilationHomeomorph hL).symm).of_isClosed_subset (isClosed_tsupport _)
      (closure_mono fun _ hξ h0 ↦ hξ (mul_eq_zero_of_right _ h0))⟩

private lemma cutoffTentCc_apply {L : ℝ} (hL : 0 < L) (R₀ ε : ℝ) (ξ : HeisenbergGroupN n) :
    cutoffTentCc hL R₀ ε ξ =
      radialCutoff R₀ ε ‖horizProj ξ‖ * koranyiTent 1 2 (dilation L⁻¹ ξ) := rfl

private lemma cutoffTentCc_eq_on_compl {L R₀ ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    {ξ : HeisenbergGroupN n} (hξ : ξ ∈ (horizCylinder (0 : HorizSpace n) R₀)ᶜ) :
    cutoffTentCc hL R₀ ε ξ = koranyiTent 1 2 (dilation L⁻¹ ξ) := by
  have hge : R₀ ≤ ‖horizProj ξ‖ := by
    simpa [mem_horizCylinder_iff] using hξ
  rw [cutoffTentCc_apply, radialCutoff_eq_one hε hge, one_mul]

private lemma horizGagliardoEnergy_cutoffTentCc_le {L R₀ ε p s α : ℝ} (hL : 0 < L) (hε : 0 < ε) :
    horizGagliardoEnergy (horizCylinder (0 : HorizSpace n) R₀)ᶜ p s α (cutoffTentCc hL R₀ ε) ≤
      ENNReal.ofReal (L ^ ((homDimNat n : ℝ) - (s * p + α))) *
        horizGagliardoEnergy Set.univ p s α (koranyiTent (1 : HeisenbergGroupN n) 2) := by
  let Bc : Set (HeisenbergGroupN n) := (horizCylinder (0 : HorizSpace n) R₀)ᶜ
  have hBc : MeasurableSet Bc := (measurableSet_horizCylinder 0 R₀).compl
  have hcongr : horizGagliardoEnergy Bc p s α (cutoffTentCc hL R₀ ε) =
      horizGagliardoEnergy Bc p s α (fun ξ ↦ koranyiTent 1 2 (dilation L⁻¹ ξ)) := by
    rw [horizGagliardoEnergy_def, horizGagliardoEnergy_def]
    exact setLIntegral_congr_fun hBc fun ξ hξ ↦
      setLIntegral_congr_fun hBc fun ξ' hξ' ↦ by
        rw [cutoffTentCc_eq_on_compl hL hε hξ, cutoffTentCc_eq_on_compl hL hε hξ']
  have himg : dilation L⁻¹ '' (Set.univ : Set (HeisenbergGroupN n)) = Set.univ :=
    Set.image_univ_of_surjective (dilationHomeomorph hL).symm.surjective
  have hexp : (L⁻¹) ^ (s * p + α - (homDimNat n : ℝ)) =
      L ^ ((homDimNat n : ℝ) - (s * p + α)) := by
    rw [Real.inv_rpow hL.le, ← Real.rpow_neg hL.le, neg_sub]
  calc horizGagliardoEnergy Bc p s α (cutoffTentCc hL R₀ ε)
      = horizGagliardoEnergy Bc p s α (fun ξ ↦ koranyiTent 1 2 (dilation L⁻¹ ξ)) := hcongr
    _ ≤ horizGagliardoEnergy Set.univ p s α (fun ξ ↦ koranyiTent 1 2 (dilation L⁻¹ ξ)) :=
        horizGagliardoEnergy_mono_set (Set.subset_univ Bc) p s α _
    _ = ENNReal.ofReal (L ^ ((homDimNat n : ℝ) - (s * p + α))) *
          horizGagliardoEnergy Set.univ p s α (koranyiTent 1 2) := by
        rw [horizGagliardoEnergy_comp_dilation (inv_pos.mpr hL), himg, hexp]

private lemma lintegral_compl_cutoffTentCc_ge [NeZero n] {L R₀ ε p s α : ℝ}
    (hL : 0 < L) (hR₀ : 0 < R₀) (hε : 0 < ε) (hp : 0 ≤ p) (hspα : 0 ≤ s * p + α)
    (hL_ge : 2 * (Real.sqrt (5 * (n : ℝ)) * R₀) ≤ L) :
    ENNReal.ofReal (((1 / 2) ^ p / (Real.sqrt (5 * (n : ℝ)) * R₀) ^ (s * p + α)) *
        (2 * R₀ ^ n * R₀ ^ n) * L ^ 2) ≤
      ∫⁻ ξ in (horizCylinder (0 : HorizSpace n) R₀)ᶜ,
        ENNReal.ofReal (|cutoffTentCc hL R₀ ε ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) := by
  classical
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let Kz : ℝ := Real.sqrt (5 * (n : ℝ)) * R₀
  have hKz_pos : 0 < Kz := by positivity
  let A_coord : Fin n → Set ℝ := fun i ↦ if i = 0 then Set.Icc R₀ (2 * R₀) else Set.Icc (-R₀) R₀
  let B_coord : Fin n → Set ℝ := fun _ ↦ Set.Icc (-R₀) R₀
  let I_coord : Set ℝ := Set.Icc (-(L ^ 2)) (L ^ 2)
  let U : Set (HeisenbergGroupN n) :=
    {ξ | (∀ i, ξ.x i ∈ A_coord i) ∧ (∀ i, ξ.y i ∈ B_coord i) ∧ ξ.τ ∈ I_coord}
  have hU_meas : MeasurableSet U := by
    have hU_eq : U = (⋂ i : Fin n, {ξ : HeisenbergGroupN n | ξ.x i ∈ A_coord i}) ∩
        ((⋂ i : Fin n, {ξ : HeisenbergGroupN n | ξ.y i ∈ B_coord i}) ∩
          {ξ : HeisenbergGroupN n | ξ.τ ∈ I_coord}) := by
      ext ξ; simp [U]
    rw [hU_eq]
    refine (MeasurableSet.iInter fun i : Fin n ↦ ?_).inter
      ((MeasurableSet.iInter fun i : Fin n ↦ ?_).inter (continuous_τ.measurable measurableSet_Icc))
    · refine ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_x).measurable ?_
      dsimp only [A_coord]; split_ifs <;> exact measurableSet_Icc
    · exact ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).comp continuous_y).measurable
        measurableSet_Icc
  have hU_sub : U ⊆ (horizCylinder (0 : HorizSpace n) R₀)ᶜ := fun ξ ⟨hx, _, _⟩ ↦ by
    have hx0 : R₀ ≤ ξ.x 0 := (by simpa [A_coord] using hx 0 : R₀ ≤ ξ.x 0 ∧ ξ.x 0 ≤ 2 * R₀).1
    have h1 : R₀ ≤ |ξ.x 0| := hx0.trans (le_abs_self _)
    have h2 : |ξ.x 0| ≤ ‖ξ.x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ.x 0
    have h3 : ‖ξ.x‖ ≤ ‖horizProj ξ‖ :=
      le_of_sq_le_sq (by rw [norm_horizProj_sq]; linarith [sq_nonneg ‖ξ.y‖]) (norm_nonneg _)
    rw [Set.mem_compl_iff, mem_horizCylinder_iff, sub_zero, not_lt]
    exact h1.trans (h2.trans h3)
  let c_pt : ℝ := (1 / 2) ^ p / Kz ^ (s * p + α)
  have hc_pt_nn : 0 ≤ c_pt := by positivity
  have hpt : ∀ ξ ∈ U, ENNReal.ofReal c_pt ≤
      ENNReal.ofReal (|cutoffTentCc hL R₀ ε ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) := by
    intro ξ hξ
    have ⟨hx, hy, hτ⟩ := hξ
    have hx_sq : ‖ξ.x‖ ^ 2 ≤ (n : ℝ) * (4 * R₀ ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have hi := hx i; dsimp only [A_coord] at hi
      have habs : |ξ.x i| ≤ 2 * R₀ := by
        split_ifs at hi with hi0
        · exact abs_le.mpr ⟨by linarith [hi.1], hi.2⟩
        · exact (abs_le.mpr hi).trans (by linarith)
      rw [Real.norm_eq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
    have hy_sq : ‖ξ.y‖ ^ 2 ≤ (n : ℝ) * R₀ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      rw [Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hy i)) 2
    have hz_le : ‖horizProj ξ‖ ≤ Kz := by
      refine le_of_sq_le_sq ?_ hKz_pos.le
      rw [norm_horizProj_sq]
      have hKz_sq : Kz ^ 2 = 5 * (n : ℝ) * R₀ ^ 2 := by
        dsimp only [Kz]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    have hzdil_le : ‖horizProj (dilation L⁻¹ ξ)‖ ≤ 1 / 2 := by
      rw [horizProj_dilation, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL),
        inv_mul_eq_div, div_le_iff₀ hL]
      linarith
    have hτdil_sq : (dilation L⁻¹ ξ).τ ^ 2 ≤ 1 := by
      have hτ_abs : |ξ.τ| ≤ L ^ 2 := abs_le.mpr hτ
      have h1 : |(dilation L⁻¹ ξ).τ| ≤ 1 := by
        rw [dilation_τ, abs_mul, abs_of_nonneg (sq_nonneg L⁻¹), inv_pow]
        exact (inv_mul_le_iff₀ (pow_pos hL 2)).mpr (by linarith)
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) h1 2).trans_eq (one_pow 2)
    have hkn_le : koranyiNorm (dilation L⁻¹ ξ) ≤ 3 / 2 := by
      have h4 : koranyiNorm (dilation L⁻¹ ξ) ^ 4 ≤ (3 / 2 : ℝ) ^ 4 := by
        rw [koranyiNorm_pow_four_eq_horizProj]
        have hz4 : ‖horizProj (dilation L⁻¹ ξ)‖ ^ 4 ≤ (1 / 2 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) hzdil_le 4
        linarith
      have h2 : koranyiNorm (dilation L⁻¹ ξ) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        nlinarith [sq_nonneg (koranyiNorm (dilation L⁻¹ ξ) ^ 2), sq_nonneg ((3 / 2 : ℝ) ^ 2)]
      nlinarith [koranyiNorm_nonneg (dilation L⁻¹ ξ)]
    have hf_ge : 1 / 2 ≤ |cutoffTentCc hL R₀ ε ξ| := by
      rw [cutoffTentCc_eq_on_compl hL hε (hU_sub hξ), koranyiTent_def, dist_one_right]
      have hval : 1 / 2 ≤ max (0 : ℝ) (2 - koranyiNorm (dilation L⁻¹ ξ)) :=
        (by linarith : (1 / 2 : ℝ) ≤ 2 - koranyiNorm (dilation L⁻¹ ξ)).trans (le_max_right 0 _)
      exact hval.trans (le_abs_self _)
    have hnum : (1 / 2 : ℝ) ^ p ≤ |cutoffTentCc hL R₀ ε ξ| ^ p :=
      Real.rpow_le_rpow (by positivity) hf_ge hp
    have hden_pos : 0 < ‖horizProj ξ‖ := by
      have hcompl := hU_sub hξ
      rw [Set.mem_compl_iff, mem_horizCylinder_iff, sub_zero, not_lt] at hcompl
      exact hR₀.trans_le hcompl
    have hden : ‖horizProj ξ‖ ^ (s * p + α) ≤ Kz ^ (s * p + α) :=
      Real.rpow_le_rpow hden_pos.le hz_le hspα
    exact ENNReal.ofReal_le_ofReal
      (div_le_div₀ (Real.rpow_nonneg (abs_nonneg _) p) hnum
        (Real.rpow_pos_of_pos hden_pos _) hden)
  have hvol_A : ENNReal.ofReal (R₀ ^ n) ≤ ∏ i : Fin n, volume (A_coord i) := by
    calc ENNReal.ofReal (R₀ ^ n)
        = ∏ _i : Fin n, ENNReal.ofReal R₀ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hR₀.le]
      _ ≤ ∏ i : Fin n, volume (A_coord i) := Finset.prod_le_prod fun i _ ↦ by
          dsimp only [A_coord]; split_ifs
          · rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
          · rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hvol_B : ENNReal.ofReal (R₀ ^ n) ≤ ∏ i : Fin n, volume (B_coord i) := by
    calc ENNReal.ofReal (R₀ ^ n)
        = ∏ _i : Fin n, ENNReal.ofReal R₀ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hR₀.le]
      _ ≤ ∏ i : Fin n, volume (B_coord i) := Finset.prod_le_prod fun _ _ ↦ by
          dsimp only [B_coord]; rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hvol_I : volume I_coord = ENNReal.ofReal (2 * L ^ 2) := by
    dsimp only [I_coord]; rw [Real.volume_Icc]; congr 1; ring
  have hvol_U : ENNReal.ofReal ((2 * R₀ ^ n * R₀ ^ n) * L ^ 2) ≤ volume U := by
    rw [show (2 * R₀ ^ n * R₀ ^ n) * L ^ 2 = R₀ ^ n * R₀ ^ n * (2 * L ^ 2) by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    dsimp only [U]
    rw [volume_box, hvol_I]
    gcongr
  calc ENNReal.ofReal (c_pt * (2 * R₀ ^ n * R₀ ^ n) * L ^ 2)
      = ENNReal.ofReal c_pt * ENNReal.ofReal ((2 * R₀ ^ n * R₀ ^ n) * L ^ 2) := by
        rw [mul_assoc, ENNReal.ofReal_mul hc_pt_nn]
    _ ≤ ENNReal.ofReal c_pt * volume U := by gcongr
    _ = ∫⁻ _ξ in U, ENNReal.ofReal c_pt := by rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ∫⁻ ξ in U,
          ENNReal.ofReal (|cutoffTentCc hL R₀ ε ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) :=
        setLIntegral_mono' hU_meas hpt
    _ ≤ ∫⁻ ξ in (horizCylinder (0 : HorizSpace n) R₀)ᶜ,
          ENNReal.ofReal (|cutoffTentCc hL R₀ ε ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) :=
        lintegral_mono_set hU_sub

private lemma exists_eps_lintegral_shell_cutoffTentCc_le_one {r L p s α : ℝ} {m : ℕ}
    (hr : 0 < r) (hL : 0 < L) (hp : 0 < p) (hspα : 0 ≤ s * p + α) :
    ∃ ε > 0, ∫⁻ ξ in horizCylinder (0 : HorizSpace n) (2 ^ m * r) \ horizCylinder 0 r,
      ENNReal.ofReal (|cutoffTentCc hL (2 ^ m * r) ε ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) ≤ 1 := by
  let R₀ : ℝ := 2 ^ m * r
  have h1pow : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hr_le : r ≤ R₀ := by dsimp only [R₀]; nlinarith
  have hR₀ : 0 < R₀ := hr.trans_le hr_le
  let KA : ℝ := 2 ^ p / r ^ (s * p + α)
  have hKA_nn : 0 ≤ KA := by positivity
  let v₁ : ℝ := (volume (Metric.ball (0 : HorizSpace n) 1)).toReal
  have hv₁_nn : 0 ≤ v₁ := ENNReal.toReal_nonneg
  have hv₁_eq : volume (Metric.ball (0 : HorizSpace n) 1) = ENNReal.ofReal v₁ :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  let ψ : ℝ → ℝ := fun ε ↦ KA * ((R₀ ^ (2 * n) - (R₀ - 2 * ε) ^ (2 * n)) * v₁) * (8 * L ^ 2)
  have hψ_cont : Continuous ψ := by dsimp only [ψ]; fun_prop
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp (hψ_cont.continuousAt (x := 0)) 1 zero_lt_one
  let ε : ℝ := min (δ / 2) (r / 4)
  have hε_pos : 0 < ε := lt_min (half_pos hδ) (by positivity)
  have hε_lt_r : ε < r / 3 := (min_le_right _ _).trans_lt (by linarith)
  have hR₀_sub_pos : 0 < R₀ - 2 * ε := by linarith
  refine ⟨ε, hε_pos, ?_⟩
  let A : Set (HeisenbergGroupN n) := horizCylinder (0 : HorizSpace n) R₀ \ horizCylinder 0 r
  have hA_meas : MeasurableSet A :=
    (measurableSet_horizCylinder 0 R₀).diff (measurableSet_horizCylinder 0 r)
  let S_z : Set (HorizSpace n) :=
    Metric.closedBall (0 : HorizSpace n) R₀ \ Metric.closedBall (0 : HorizSpace n) (R₀ - 2 * ε)
  let S_τ : Set ℝ := Set.Icc (-(4 * L ^ 2)) (4 * L ^ 2)
  let S : Set (HeisenbergGroupN n) := {ξ | horizProj ξ ∈ S_z ∧ ξ.τ ∈ S_τ}
  have hS_meas : MeasurableSet S :=
    (measurable_horizProj
      (isClosed_closedBall.measurableSet.diff isClosed_closedBall.measurableSet)).inter
      (continuous_τ.measurable measurableSet_Icc)
  have hpt : ∀ ξ ∈ A,
      ENNReal.ofReal (|cutoffTentCc hL R₀ ε ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) ≤
        S.indicator (fun _ ↦ ENNReal.ofReal KA) ξ := by
    intro ξ ⟨hξ_in, hξ_out⟩
    have hz_lt : ‖horizProj ξ‖ < R₀ := by simpa [mem_horizCylinder_iff] using hξ_in
    have hz_ge : r ≤ ‖horizProj ξ‖ := by
      simpa [mem_horizCylinder_iff, not_lt] using hξ_out
    by_cases hξS : ξ ∈ S
    · rw [Set.indicator_of_mem hξS]
      have hval_nn : 0 ≤ cutoffTentCc hL R₀ ε ξ :=
        mul_nonneg (radialCutoff_nonneg R₀ ε _) (koranyiTent_nonneg 1 2 _)
      have hval_le : |cutoffTentCc hL R₀ ε ξ| ≤ 2 := by
        rw [abs_of_nonneg hval_nn, cutoffTentCc_apply]
        exact (mul_le_mul (radialCutoff_le_one R₀ ε _) (koranyiTent_le 1 zero_le_two _)
          (koranyiTent_nonneg 1 2 _) zero_le_one).trans_eq (one_mul 2)
      exact ENNReal.ofReal_le_ofReal
        (div_le_div₀ (by positivity) (Real.rpow_le_rpow (abs_nonneg _) hval_le hp.le)
          (Real.rpow_pos_of_pos hr _) (Real.rpow_le_rpow hr.le hz_ge hspα))
    · rw [Set.indicator_of_notMem hξS]
      have hzero : cutoffTentCc hL R₀ ε ξ = 0 := by
        by_contra hne
        rw [cutoffTentCc_apply] at hne
        have hrc_ne : radialCutoff R₀ ε ‖horizProj ξ‖ ≠ 0 := left_ne_zero_of_mul hne
        have hkt_ne : koranyiTent 1 2 (dilation L⁻¹ ξ) ≠ 0 := right_ne_zero_of_mul hne
        have hz_gt : R₀ - 2 * ε < ‖horizProj ξ‖ := by
          have hz_ge_eps : R₀ - ε ≤ ‖horizProj ξ‖ := by
            by_contra hlt; exact hrc_ne (radialCutoff_eq_zero hε_pos (not_le.mp hlt).le)
          linarith
        have hkn_lt : koranyiNorm (dilation L⁻¹ ξ) < 2 := by
          by_contra hge
          rw [koranyiTent_def, dist_one_right] at hkt_ne
          exact hkt_ne (max_eq_left (by linarith [not_lt.mp hge]))
        have hτ_le : |ξ.τ| ≤ 4 * L ^ 2 := by
          have h1 := (abs_τ_le_koranyiNorm_sq (dilation L⁻¹ ξ)).trans
            (pow_le_pow_left₀ (koranyiNorm_nonneg _) hkn_lt.le 2)
          rw [dilation_τ, abs_mul, abs_of_nonneg (sq_nonneg L⁻¹), inv_pow,
            show (2 : ℝ) ^ 2 = 4 by norm_num] at h1
          have h2 := (inv_mul_le_iff₀ (pow_pos hL 2)).mp h1
          linarith
        exact hξS ⟨⟨by simpa [Metric.mem_closedBall] using hz_lt.le,
          by simpa [Metric.mem_closedBall, not_le] using hz_gt⟩, abs_le.mp hτ_le⟩
      simp [hzero, Real.zero_rpow hp.ne']
  have hcball_vol : ∀ {ρ : ℝ}, 0 ≤ ρ →
      volume (Metric.closedBall (0 : HorizSpace n) ρ) = ENNReal.ofReal (ρ ^ (2 * n) * v₁) := by
    intro ρ hρ
    rw [Measure.addHaar_closedBall volume (0 : HorizSpace n) hρ, finrank_horizSpace, hv₁_eq,
      ← ENNReal.ofReal_mul (pow_nonneg hρ _)]
  have hvol_Sz : volume S_z = ENNReal.ofReal ((R₀ ^ (2 * n) - (R₀ - 2 * ε) ^ (2 * n)) * v₁) := by
    dsimp only [S_z]
    rw [measure_sdiff (Metric.closedBall_subset_closedBall (by linarith))
      isClosed_closedBall.measurableSet.nullMeasurableSet measure_closedBall_lt_top.ne,
      hcball_vol hR₀.le, hcball_vol hR₀_sub_pos.le,
      ← ENNReal.ofReal_sub _ (mul_nonneg (pow_nonneg hR₀_sub_pos.le _) hv₁_nn), sub_mul]
  have hvol_Sτ : volume S_τ = ENNReal.ofReal (8 * L ^ 2) := by
    dsimp only [S_τ]; rw [Real.volume_Icc]; congr 1; ring
  have hsub_nn : 0 ≤ (R₀ ^ (2 * n) - (R₀ - 2 * ε) ^ (2 * n)) * v₁ :=
    mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hR₀_sub_pos.le (by linarith) (2 * n))) hv₁_nn
  have hψ_le_one : ψ ε ≤ 1 := by
    have hd : dist ε 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hε_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hlt := hδ_lt hd
    rw [hψ0, Real.dist_eq, sub_zero] at hlt
    exact (le_abs_self _).trans hlt.le
  calc ∫⁻ ξ in A, ENNReal.ofReal (|cutoffTentCc hL R₀ ε ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α))
      ≤ ∫⁻ ξ in A, S.indicator (fun _ ↦ ENNReal.ofReal KA) ξ := setLIntegral_mono' hA_meas hpt
    _ ≤ ∫⁻ ξ, S.indicator (fun _ ↦ ENNReal.ofReal KA) ξ := setLIntegral_le_lintegral A _
    _ = ENNReal.ofReal KA * volume S := by
        rw [lintegral_indicator hS_meas, lintegral_const, Measure.restrict_apply_univ]
    _ = ENNReal.ofReal (ψ ε) := by
        dsimp only [S, ψ]
        rw [volume_preimage_horizProj_prod_τ, hvol_Sz, hvol_Sτ, ← mul_assoc,
          ← ENNReal.ofReal_mul hKA_nn, ← ENNReal.ofReal_mul (mul_nonneg hKA_nn hsub_nn)]
    _ ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hψ_le_one

end ErratumHelpers

/-! ### 2. Disproof of the Restricted-Inner-Domain Exterior Cylinder Inequality -/

section ErratumDisproof
variable {n : ℕ}

/-- **Parametric disproof of the restricted-inner-domain supercritical exterior inequality**: for
every $n \ge 1$, $p \ge 1$, $s \in (0, 1)$, $0 \le \alpha < 2n$, $Q - 2 < s p + \alpha < p$, and
$r > 0$, there do **not** exist $C > 0$ and $m \in \mathbb{N}$ such that
$\int_{B^c} |f(\xi)|^p \|z\|^{-(sp+\alpha)} \, d\xi \le C (\mathcal{E}_{B^c}(f) +
\int_A |f(\xi)|^p \|z\|^{-(sp+\alpha)} \, d\xi)$ holds for all $f \in C_c(\mathbb{H}^n)$, where
$B = B_z(0, 2^m r)$ and $A = B_z(0, 2^m r) \setminus B_z(0, r)$. -/
theorem not_lemma_3_2_restricted_inner_domain_of_params [NeZero n] {p s α r : ℝ}
    (hp : 1 ≤ p) (hs : s ∈ Set.Ioo 0 1) (hα₀ : 0 ≤ α) (hα₁ : α < 2 * (n : ℝ))
    (hspα_gt : (homDimNat n : ℝ) - 2 < s * p + α) (hspα_lt : s * p + α < p) (hr : 0 < r) :
    ¬ ∃ C > 0, ∃ m : ℕ, ∀ f : C_c(HeisenbergGroupN n, ℝ),
      ∫⁻ ξ in (horizCylinder 0 (2 ^ m * r))ᶜ,
          ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) ≤
        ENNReal.ofReal C *
          (horizGagliardoEnergy (horizCylinder 0 (2 ^ m * r))ᶜ p s α f +
            ∫⁻ ξ in horizCylinder 0 (2 ^ m * r) \ horizCylinder 0 r,
              ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α))) := by
  rintro ⟨C, hC, m, hineq⟩
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hspα_nn : 0 ≤ s * p + α := add_nonneg (mul_nonneg hs.1.le hp_pos.le) hα₀
  have hR₀ : 0 < 2 ^ m * r := mul_pos (pow_pos zero_lt_two m) hr
  let R₀ : ℝ := 2 ^ m * r
  let E : ℝ≥0∞ := horizGagliardoEnergy Set.univ p s α (koranyiTent (1 : HeisenbergGroupN n) 2)
  have hE_lt : E < ⊤ :=
    horizGagliardoEnergy_koranyiTent_lt_top zero_lt_two hp_pos hs.1 hα₀ hα₁ hspα_lt
  let ER : ℝ := E.toReal
  have hER_nn : 0 ≤ ER := ENNReal.toReal_nonneg
  have hE_eq :
      horizGagliardoEnergy Set.univ p s α (koranyiTent (1 : HeisenbergGroupN n) 2) =
        ENNReal.ofReal ER := (ENNReal.ofReal_toReal hE_lt.ne).symm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  let Kz : ℝ := Real.sqrt (5 * (n : ℝ)) * R₀
  have hKz_pos : 0 < Kz := by positivity
  let c₀ : ℝ := ((1 / 2) ^ p / Kz ^ (s * p + α)) * (2 * R₀ ^ n * R₀ ^ n)
  have hc₀_pos : 0 < c₀ := by positivity
  let θ : ℝ := s * p + α - ((homDimNat n : ℝ) - 2)
  have hθ_pos : 0 < θ := sub_pos.mpr hspα_gt
  let M₁ : ℝ := 2 * C * (ER + 1) / c₀ + 1
  have hM₁_pos : 0 < M₁ := by positivity
  let M₂ : ℝ := Real.sqrt (2 * C / c₀) + 1
  let L : ℝ := max (2 * Kz) (max (M₁ ^ (1 / θ)) M₂)
  have hL_ge_Kz : 2 * Kz ≤ L := le_max_left _ _
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hL_ge_Kz
  obtain ⟨ε, hε_pos, hA_le⟩ :=
    exists_eps_lintegral_shell_cutoffTentCc_le_one (n := n) (m := m) hr hL hp_pos hspα_nn
  have hmain := hineq (cutoffTentCc hL R₀ ε)
  have hLHS := lintegral_compl_cutoffTentCc_ge hL hR₀ hε_pos hp_pos.le hspα_nn hL_ge_Kz
  have hE_bound := horizGagliardoEnergy_cutoffTentCc_le (n := n) (p := p) (s := s) (α := α)
    (R₀ := R₀) hL hε_pos
  have hexp_eq : (homDimNat n : ℝ) - (s * p + α) = 2 - θ := by dsimp only [θ]; ring
  rw [hE_eq, hexp_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _)] at hE_bound
  have hcomb : ENNReal.ofReal (c₀ * L ^ 2) ≤
      ENNReal.ofReal (C * (L ^ (2 - θ) * ER + 1)) := by
    calc ENNReal.ofReal (c₀ * L ^ 2)
        ≤ ∫⁻ ξ in (horizCylinder 0 R₀)ᶜ,
            ENNReal.ofReal (|cutoffTentCc hL R₀ ε ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) := hLHS
      _ ≤ ENNReal.ofReal C *
            (horizGagliardoEnergy (horizCylinder 0 R₀)ᶜ p s α (cutoffTentCc hL R₀ ε) +
              ∫⁻ ξ in horizCylinder 0 R₀ \ horizCylinder 0 r,
                ENNReal.ofReal (|cutoffTentCc hL R₀ ε ξ| ^ p /
                  ‖horizProj ξ‖ ^ (s * p + α))) := hmain
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal (L ^ (2 - θ) * ER) + ENNReal.ofReal 1) := by
          rw [ENNReal.ofReal_one]; gcongr
      _ = ENNReal.ofReal (C * (L ^ (2 - θ) * ER + 1)) := by
          rw [← ENNReal.ofReal_add (by positivity) zero_le_one, ← ENNReal.ofReal_mul hC.le]
  have hreal : c₀ * L ^ 2 ≤ C * (L ^ (2 - θ) * ER + 1) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
  have hL_ge_M₁ : M₁ ^ (1 / θ) ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hLθ_ge : M₁ ≤ L ^ θ := by
    calc M₁ = (M₁ ^ (1 / θ)) ^ θ := by
          rw [← Real.rpow_mul hM₁_pos.le, one_div_mul_cancel hθ_pos.ne', Real.rpow_one]
      _ ≤ L ^ θ := Real.rpow_le_rpow (Real.rpow_nonneg hM₁_pos.le _) hL_ge_M₁ hθ_pos.le
  have hLθ_gt : 2 * C * (ER + 1) / c₀ < L ^ θ :=
    (lt_add_one (2 * C * (ER + 1) / c₀)).trans_le hLθ_ge
  have hterm1 : C * (L ^ (2 - θ) * ER) < c₀ / 2 * L ^ 2 := by
    have hsub : L ^ (2 - θ) = L ^ 2 / L ^ θ := by
      rw [Real.rpow_sub hL, show L ^ (2 : ℝ) = L ^ 2 from Real.rpow_ofNat L 2]
    have h1 : C * ER / L ^ θ < c₀ / 2 := by
      have hdiv := (div_lt_iff₀ hc₀_pos).mp hLθ_gt
      rw [div_lt_iff₀ (Real.rpow_pos_of_pos hL θ)]
      nlinarith [hC, hER_nn]
    rw [hsub]
    have hmul := mul_lt_mul_of_pos_right h1 (pow_pos hL 2)
    calc C * (L ^ 2 / L ^ θ * ER) = C * ER / L ^ θ * L ^ 2 := by ring
      _ < c₀ / 2 * L ^ 2 := hmul
  have hL_ge_M₂ : M₂ ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hterm2 : C < c₀ / 2 * L ^ 2 := by
    have hgt : Real.sqrt (2 * C / c₀) < L :=
      (lt_add_one (Real.sqrt (2 * C / c₀))).trans_le hL_ge_M₂
    have hsq : 2 * C / c₀ < L ^ 2 := by
      calc 2 * C / c₀ = Real.sqrt (2 * C / c₀) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ < L ^ 2 := pow_lt_pow_left₀ hgt (Real.sqrt_nonneg _) two_ne_zero
    have hdiv := (div_lt_iff₀ hc₀_pos).mp hsq
    linarith
  linarith

/-- **Explicit counterexample witness (`p = 4n + 2`, `s = 1/2`, `α = 1/2`, `r = 1`)**: for every
$n \ge 1$, the concrete parameters $p = 4n + 2$, $s = 1/2$, $\alpha = 1/2$, $r = 1$ satisfy all
hypotheses $p \ge 1$, $s \in (0, 1)$, $\alpha \ge 0$, $s p + \alpha > Q - 2$, and $r > 0$, yet
neither the $r'$-uniform nor the fixed-$r = 1$ exterior cylinder inequality with restricted inner
domain $B_z(0, 2^m r)^c \times B_z(0, 2^m r)^c$ holds on $C_c(\mathbb{H}^n)$. -/
theorem not_lemma_3_2_restricted_inner_domain [NeZero n] :
    let p : ℝ := 4 * (n : ℝ) + 2
    let s : ℝ := 1 / 2
    let α : ℝ := 1 / 2
    let r : ℝ := 1
    1 ≤ p ∧ s ∈ Set.Ioo 0 1 ∧ 0 ≤ α ∧ (homDimNat n : ℝ) - 2 < s * p + α ∧ 0 < r ∧
      (¬ ∃ C > 0, ∃ m : ℕ, ∀ {r' : ℝ}, 0 < r' → ∀ f : C_c(HeisenbergGroupN n, ℝ),
        ∫⁻ ξ in (horizCylinder 0 (2 ^ m * r'))ᶜ,
            ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) ≤
          ENNReal.ofReal C *
            (horizGagliardoEnergy (horizCylinder 0 (2 ^ m * r'))ᶜ p s α f +
              ∫⁻ ξ in horizCylinder 0 (2 ^ m * r') \ horizCylinder 0 r',
                ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)))) ∧
      (¬ ∃ C > 0, ∃ m : ℕ, ∀ f : C_c(HeisenbergGroupN n, ℝ),
        ∫⁻ ξ in (horizCylinder 0 (2 ^ m * r))ᶜ,
            ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) ≤
          ENNReal.ofReal C *
            (horizGagliardoEnergy (horizCylinder 0 (2 ^ m * r))ᶜ p s α f +
              ∫⁻ ξ in horizCylinder 0 (2 ^ m * r) \ horizCylinder 0 r,
                ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)))) := by
  dsimp only
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr NeZero.one_le
  have hQ : (homDimNat n : ℝ) = 2 * (n : ℝ) + 2 := by push_cast; ring
  have hp : 1 ≤ 4 * (n : ℝ) + 2 := by linarith
  have hs : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hα₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hα₁ : (1 / 2 : ℝ) < 2 * (n : ℝ) := by linarith
  have hspα_gt : (homDimNat n : ℝ) - 2 < (1 / 2 : ℝ) * (4 * (n : ℝ) + 2) + 1 / 2 := by linarith
  have hspα_lt : (1 / 2 : ℝ) * (4 * (n : ℝ) + 2) + 1 / 2 < 4 * (n : ℝ) + 2 := by linarith
  have hr : (0 : ℝ) < 1 := zero_lt_one
  have hfixed := not_lemma_3_2_restricted_inner_domain_of_params (n := n)
    hp hs hα₀ hα₁ hspα_gt hspα_lt hr
  refine ⟨hp, hs, hα₀, hspα_gt, hr, ?_, hfixed⟩
  rintro ⟨C, hC, m, hunif⟩
  exact hfixed ⟨C, hC, m, hunif hr⟩

/-- **Negation of the literal universal supercritical exterior cylinder inequality**: for every
$n \ge 1$, it does not hold that for all $p \ge 1$, $s \in (0, 1)$, $\alpha \ge 0$ with
$s p + \alpha > Q - 2$, and $r > 0$, there exist $C > 0$ and $m \in \mathbb{N}$ bounding the
exterior weighted $L^p$ integral on $B_z(0, 2^m r)^c$ by the $B_z(0, 2^m r)^c \times
B_z(0, 2^m r)^c$ horizontal-singular Gagliardo energy plus the shell integral on
$B_z(0, 2^m r) \setminus B_z(0, r)$ for all $f \in C_c(\mathbb{H}^n)$. -/
theorem not_lemma_3_2_literal [NeZero n] :
    ¬ ∀ (p s α r : ℝ), 1 ≤ p → s ∈ Set.Ioo 0 1 → 0 ≤ α →
      (homDimNat n : ℝ) - 2 < s * p + α → 0 < r →
      ∃ C > 0, ∃ m : ℕ, ∀ f : C_c(HeisenbergGroupN n, ℝ),
        ∫⁻ ξ in (horizCylinder 0 (2 ^ m * r))ᶜ,
            ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α)) ≤
          ENNReal.ofReal C *
            (horizGagliardoEnergy (horizCylinder 0 (2 ^ m * r))ᶜ p s α f +
              ∫⁻ ξ in horizCylinder 0 (2 ^ m * r) \ horizCylinder 0 r,
                ENNReal.ofReal (|f ξ| ^ p / ‖horizProj ξ‖ ^ (s * p + α))) := by
  intro hall
  obtain ⟨hp, hs, hα₀, hspα_gt, hr, _, hfixed⟩ := not_lemma_3_2_restricted_inner_domain (n := n)
  exact hfixed (hall _ _ _ _ hp hs hα₀ hspα_gt hr)

end ErratumDisproof

end Papers.arxiv_2412_07439
