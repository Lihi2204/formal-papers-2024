module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Jörg Brüdern and Simon L. Rydin Myerson, "Expander estimates for cubes",
arXiv:2409.16795v2, https://arxiv.org/abs/2409.16795v2.
Original paper copyright (c) 2024-2025 Jörg Brüdern and Simon L. Rydin Myerson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv-2409.16795/README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2409_16795.Defs

import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Oscillatory Integral Bounds

This module formalizes the one-dimensional oscillatory integral estimates and quadratic
exponential integrals from Sections 2–4 of Jörg Brüdern and Simon L. Rydin Myerson,
*"Expander estimates for cubes"* (`arXiv:2409.16795`).

## Main declarations

- `Papers.«arxiv-2409.16795».norm_intervalIntegral_stdExp_pi_le_of_monotoneOn`,
  `Papers.«arxiv-2409.16795».norm_intervalIntegral_stdExp_le_of_monotoneOn`,
  `Papers.«arxiv-2409.16795».norm_intervalIntegral_stdExp_pi_le_of_antitoneOn`,
  `Papers.«arxiv-2409.16795».norm_intervalIntegral_stdExp_le_of_antitoneOn`,
  `Papers.«arxiv-2409.16795».norm_intervalIntegral_stdExp_le`,
  `Papers.«arxiv-2409.16795».norm_intervalIntegral_stdExp_le_of_differentiableOn`:
  Titchmarsh's first-derivative oscillatory integral bound.
- `Papers.«arxiv-2409.16795».quadOscIntegral`,
  `Papers.«arxiv-2409.16795».dyadicQuadOscIntegral`: complete and dyadic quadratic oscillatory
  integrals $I(\beta_1, \beta_2; X)$ and $J(\beta_1, \beta_2; X)$, with trivial length bounds,
  conjugation symmetries, and dyadic scaling (`dyadicQuadOscIntegral_scale`).
- `Papers.«arxiv-2409.16795».norm_dyadicQuadOscIntegral_le`,
  `Papers.«arxiv-2409.16795».norm_dyadicQuadOscIntegral_cubicDiff_le`: major-arc dyadic quadratic
  decay and differenced cubic dyadic integral decay.
- `Papers.«arxiv-2409.16795».norm_quadOscIntegral_le_four_mul_rpow`,
  `Papers.«arxiv-2409.16795».norm_quadOscIntegral_sub_ibp_le`: Vaughan's global
  $|\beta_2|^{-1/2}$ bound and second-order integration-by-parts asymptotic for non-principal
  frequencies.

## Source correspondence

- `expander-accepted-arxiv.tex` (`\label{Tit}`, lines 593–595):
  `norm_intervalIntegral_stdExp_pi_le_of_monotoneOn`,
  `norm_intervalIntegral_stdExp_le_of_monotoneOn`,
  `norm_intervalIntegral_stdExp_pi_le_of_antitoneOn`,
  `norm_intervalIntegral_stdExp_le_of_antitoneOn`, `norm_intervalIntegral_stdExp_le`,
  `norm_intervalIntegral_stdExp_le_of_differentiableOn`.
- `expander-accepted-arxiv.tex` (`\eqref{22}`, `\eqref{37}`,
  `\eqref{39}`, lines 354, 461, 495, 510, 515): `quadOscIntegral`, `norm_quadOscIntegral_le`,
  `quadOscIntegral_neg`, `dyadicQuadOscIntegral`, `norm_dyadicQuadOscIntegral_le_self`,
  `dyadicQuadOscIntegral_neg`, `dyadicQuadOscIntegral_scale`.
- `expander-accepted-arxiv.tex` (`\label{LJ}`, `\eqref{310}`,
  lines 501–516): `norm_dyadicQuadOscIntegral_le`, `norm_dyadicQuadOscIntegral_cubicDiff_le`.
- `expander-accepted-arxiv.tex` (`\cite[p. 445]{gen}`,
  `\cite[Lemma 2.2]{gen}`, lines 409, 436): `norm_quadOscIntegral_sub_ibp_le`,
  `norm_quadOscIntegral_le_four_mul_rpow`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open CircleMethod MeasureTheory intervalIntegral

/-! ### Titchmarsh first-derivative oscillatory integral bound -/

private lemma intervalIntegral_star (f : ℝ → ℂ) (a b : ℝ) :
    ∫ t in a..b, star (f t) = star (∫ t in a..b, f t) := by
  simp only [Complex.star_def, intervalIntegral_conj]

private lemma norm_twoPiI : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
  simp

private lemma norm_twoPiI_inv : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ :=
  (norm_inv _).trans (congrArg Inv.inv norm_twoPiI)

private lemma twoPi_inv_mul_two_le {C : ℝ} (hC : 0 ≤ C) :
    (2 * Real.pi)⁻¹ * (2 * C) ≤ C / 2 := by
  have hinv4 : (2 * Real.pi)⁻¹ ≤ 1 / 4 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith [Real.two_le_pi])
  nlinarith

private lemma hasDerivAt_quad (a b t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ a * u + b * u ^ 2) (a + 2 * b * t) t := by
  convert ((hasDerivAt_id t).const_mul a).add (((hasDerivAt_id t).pow 2).const_mul b) using 1 <;>
    [ext u; skip] <;> simp; ring

/-- Chain rule for $t \mapsto e(\Theta(t))$. -/
theorem hasDerivAt_stdExp_comp {Θ : ℝ → ℝ} {d x : ℝ} (hΘ : HasDerivAt Θ d x) :
    HasDerivAt (fun t ↦ stdExp (Θ t)) (2 * Real.pi * Complex.I * (d : ℂ) * stdExp (Θ x)) x := by
  have h1 := (hasDerivAt_stdExp (Θ x)).scomp x hΘ
  rw [Function.comp_def, Complex.real_smul] at h1; convert h1 using 1; ring

private lemma exists_hasDerivAt_eq_of_lt_of_gt {a b y : ℝ} {Θ Θ' : ℝ → ℝ}
    (hab : a < b) (hΘ : ∀ x ∈ Set.Icc a b, HasDerivAt Θ (Θ' x) x)
    (hy₁ : Θ' a < y) (hy₂ : y < Θ' b) : ∃ ξ ∈ Set.Ioo a b, Θ' ξ = y := by
  have hf : ∀ x ∈ Set.Icc a b, HasDerivAt (fun z ↦ Θ z - y * z) (Θ' x - y) x := fun x hx ↦ by
    convert (hΘ x hx).sub ((hasDerivAt_id x).const_mul y) using 1 <;> [ext z; skip] <;> simp
  obtain ⟨ξ, hξ_mem, hξ_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr hab.le) fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt
  have hξ_ne_a : ξ ≠ a := by
    rintro rfl; have hd := (hf ξ ⟨le_rfl, hab.le⟩).hasDerivWithinAt (s := Set.Ici ξ)
    rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left] at hd
    obtain ⟨x, hx_slope, hx_mem⟩ :=
      ((hd.eventually (Iio_mem_nhds (sub_neg.mpr hy₁))).and (Ioo_mem_nhdsGT hab)).exists
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hx_mem.1), zero_mul, sub_lt_zero] at hx_slope
    have hmin : Θ ξ - y * ξ ≤ Θ x - y * x := hξ_min ⟨hx_mem.1.le, hx_mem.2.le⟩; linarith
  have hξ_ne_b : ξ ≠ b := by
    rintro rfl; have hd := (hf ξ ⟨hab.le, le_rfl⟩).hasDerivWithinAt (s := Set.Iic ξ)
    rw [hasDerivWithinAt_iff_tendsto_slope, Set.Iic_sdiff_right] at hd
    obtain ⟨x, hx_slope, hx_mem⟩ :=
      ((hd.eventually (Ioi_mem_nhds (sub_pos.mpr hy₂))).and (Ioo_mem_nhdsLT hab)).exists
    rw [slope_def_field, div_pos_iff] at hx_slope
    have hmin : Θ ξ - y * ξ ≤ Θ x - y * x := hξ_min ⟨hx_mem.1.le, hx_mem.2.le⟩
    rcases hx_slope with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hx_mem.2]
  have hξ_Ioo : ξ ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hξ_mem.1 (Ne.symm hξ_ne_a), lt_of_le_of_ne hξ_mem.2 hξ_ne_b⟩
  exact ⟨ξ, hξ_Ioo, sub_eq_zero.mp
    ((hξ_min.isLocalMin (Icc_mem_nhds hξ_Ioo.1 hξ_Ioo.2)).hasDerivAt_eq_zero (hf ξ hξ_mem))⟩

private lemma monotoneOn_deriv_const_sign {A B Δ : ℝ} {Θ Θ' : ℝ → ℝ}
    (hAB : A < B) (hΘ : ∀ t ∈ Set.Icc A B, HasDerivAt Θ (Θ' t) t)
    (hmono : MonotoneOn Θ' (Set.Icc A B)) (hΔ : 0 < Δ)
    (hlow : ∀ t ∈ Set.Ioo A B, Δ ≤ |Θ' t|) :
    (∀ t ∈ Set.Icc A B, Δ ≤ Θ' t) ∨ (∀ t ∈ Set.Icc A B, Θ' t ≤ -Δ) := by
  let c : ℝ := (A + B) / 2
  have hc : c ∈ Set.Ioo A B := ⟨by dsimp only [c]; linarith, by dsimp only [c]; linarith⟩
  rcases le_abs.mp (hlow c hc) with hpos | hneg
  · left; intro t ht; by_cases htc : c ≤ t
    · exact hpos.trans (hmono (Set.mem_Icc_of_Ioo hc) ht htc)
    push Not at htc; by_contra hlt; push Not at hlt
    let y : ℝ := (max 0 (Θ' t) + Δ) / 2
    have hmax_lt : max 0 (Θ' t) < Δ := max_lt hΔ hlt
    obtain ⟨ξ, hξ, hξy⟩ := exists_hasDerivAt_eq_of_lt_of_gt (y := y) htc
      (fun x hx ↦ hΘ x ⟨ht.1.trans hx.1, hx.2.trans hc.2.le⟩)
      (by dsimp only [y]; linarith [le_max_right (0 : ℝ) (Θ' t)]) (by dsimp only [y]; linarith)
    have hξ_low := hlow ξ ⟨lt_of_le_of_lt ht.1 hξ.1, lt_trans hξ.2 hc.2⟩
    dsimp only [y] at hξy
    rw [hξy, abs_of_pos (by linarith [le_max_left (0 : ℝ) (Θ' t), hΔ])] at hξ_low
    linarith
  · right; intro t ht; by_cases hct : t ≤ c
    · exact (hmono ht (Set.mem_Icc_of_Ioo hc) hct).trans (by linarith)
    push Not at hct; by_contra hgt; push Not at hgt
    let y : ℝ := (min 0 (Θ' t) - Δ) / 2
    have hmin_gt : -Δ < min 0 (Θ' t) := lt_min (neg_lt_zero.mpr hΔ) hgt
    obtain ⟨ξ, hξ, hξy⟩ := exists_hasDerivAt_eq_of_lt_of_gt (y := y) hct
      (fun x hx ↦ hΘ x ⟨hc.1.le.trans hx.1, hx.2.trans ht.2⟩)
      (by dsimp only [y]; linarith) (by dsimp only [y]; linarith [min_le_right (0 : ℝ) (Θ' t)])
    have hξ_low := hlow ξ ⟨lt_trans hc.1 hξ.1, lt_of_lt_of_le hξ.2 ht.2⟩
    dsimp only [y] at hξy
    rw [hξy, abs_of_neg (by linarith [min_le_left (0 : ℝ) (Θ' t), hΔ])] at hξ_low
    linarith

private lemma sum_range_succ_mul_sub {α : Type*} [Ring α] (a b : ℕ → α) (M : ℕ) :
    ∑ k ∈ Finset.range (M + 1), a k * (b (k + 1) - b k) =
      a M * b (M + 1) - a 0 * b 0 + ∑ k ∈ Finset.range M, (a k - a (k + 1)) * b (k + 1) := by
  induction M with
  | zero => simp only [zero_add, Finset.range_one, Finset.sum_singleton, Finset.range_zero,
      Finset.sum_empty, add_zero]; noncomm_ring
  | succ M ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; noncomm_ring

private lemma abs_add_sub_le_of_le_of_le {x y z : ℝ} (hzy : z ≤ y) :
    |y| + (x - y) ≤ |z| + (x - z) := by
  rcases le_or_gt 0 y with hy0 | hy0
  · rw [abs_of_nonneg hy0]; linarith [le_abs_self z]
  · rw [abs_of_neg hy0]; linarith [neg_le_abs z]

private lemma norm_sum_antitone_mul_sub_stdExp_le {φ : ℕ → ℝ} {Θ : ℕ → ℝ} {M : ℕ} {C : ℝ}
    (hφ_anti : ∀ j k, j ≤ k → k ≤ M + 1 → φ k ≤ φ j)
    (hφ_var : |φ (M + 1)| + |φ 0| + (φ 0 - φ (M + 1)) ≤ 2 * C) :
    ‖∑ k ∈ Finset.range (M + 1), (φ k : ℂ) * (stdExp (Θ (k + 1)) - stdExp (Θ k))‖ ≤ 2 * C := by
  rw [sum_range_succ_mul_sub (fun k ↦ (φ k : ℂ)) (fun k ↦ stdExp (Θ k)) M]
  have htail : ‖∑ k ∈ Finset.range M, ((φ k : ℂ) - (φ (k + 1) : ℂ)) * stdExp (Θ (k + 1))‖ ≤
      φ 0 - φ M := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦ ?_).trans_eq
      (Finset.sum_range_sub' φ M))
    have hk_lt := Finset.mem_range.mp hk
    rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, norm_stdExp, mul_one,
      abs_of_nonneg (sub_nonneg.mpr (hφ_anti k (k + 1) (by omega) (by omega)))]
  have hbdry : ‖(φ M : ℂ) * stdExp (Θ (M + 1)) - (φ 0 : ℂ) * stdExp (Θ 0)‖ ≤ |φ M| + |φ 0| :=
    (norm_sub_le _ _).trans_eq
      (by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_stdExp, mul_one])
  have h_end := abs_add_sub_le_of_le_of_le (x := φ 0) (hφ_anti M (M + 1) (Nat.le_succ M) le_rfl)
  exact (norm_add_le _ _).trans (by linarith)

/-- Second-mean-value oscillatory integral bound for an antitone real weight $\varphi$ against
$2\pi i \Theta'(t) e(\Theta(t))$ on $[A, B]$. -/
theorem norm_integral_antitone_mul_deriv_stdExp_le {A B C M₀ : ℝ} {Θ Θ' φ : ℝ → ℝ}
    (hAB : A < B) (hΘ : ∀ t ∈ Set.Icc A B, HasDerivAt Θ (Θ' t) t)
    (hΘ'_mono : MonotoneOn Θ' (Set.Icc A B))
    (hΘ'_bdd : ∀ t ∈ Set.Icc A B, |Θ' t| ≤ M₀)
    (hφ_anti : AntitoneOn φ (Set.Icc A B))
    (hφ_var : |φ B| + |φ A| + (φ A - φ B) ≤ 2 * C) :
    ‖∫ t in A..B, (φ t : ℂ) * (2 * Real.pi * Complex.I * (Θ' t : ℂ) * stdExp (Θ t))‖ ≤
      2 * C := by
  let g' : ℝ → ℂ := fun t ↦ 2 * Real.pi * Complex.I * (Θ' t : ℂ) * stdExp (Θ t)
  have hg'_int : IntervalIntegrable g' volume A B := by
    have hΘ'_int : IntervalIntegrable (fun t ↦ (Θ' t : ℂ)) volume A B :=
      (intervalIntegrable_const (c := M₀)).mono_fun'
        (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (Set.uIoc_of_le hAB.le ▸
            ((hΘ'_mono.mono (Set.uIcc_of_le hAB.le).subset).intervalIntegrable
              (μ := volume)).1.aestronglyMeasurable))
        (by filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
            rw [Set.uIoc_of_le hAB.le] at ht; rw [Complex.norm_real, Real.norm_eq_abs]
            exact hΘ'_bdd t ⟨ht.1.le, ht.2⟩)
    exact (show g' = fun t ↦ (Θ' t : ℂ) * (2 * Real.pi * Complex.I * stdExp (Θ t)) by
      ext t; dsimp only [g']; ring) ▸ hΘ'_int.mul_continuousOn (Set.uIcc_of_le hAB.le ▸
      ContinuousOn.mul continuousOn_const (continuous_stdExp.comp_continuousOn
        fun t ht ↦ (hΘ t ht).continuousAt.continuousWithinAt))
  have hφg'_int : IntervalIntegrable (fun t ↦ (φ t : ℂ) * g' t) volume A B :=
    (intervalIntegrable_const (c := max |φ A| |φ B| * (2 * Real.pi * M₀))).mono_fun'
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable
        (Set.uIoc_of_le hAB.le ▸
          ((hφ_anti.mono (Set.uIcc_of_le hAB.le).subset).intervalIntegrable
            (μ := volume)).1.aestronglyMeasurable)).mul
        (Set.uIoc_of_le hAB.le ▸ hg'_int.1.aestronglyMeasurable))
      (by filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
          rw [Set.uIoc_of_le hAB.le] at ht
          have hφ_le : |φ t| ≤ max |φ A| |φ B| := abs_le.mpr
            ⟨by linarith [hφ_anti ⟨ht.1.le, ht.2⟩ ⟨hAB.le, le_rfl⟩ ht.2, neg_abs_le (φ B),
                neg_le_neg (le_max_right |φ A| |φ B|)],
             by linarith [hφ_anti ⟨le_rfl, hAB.le⟩ ⟨ht.1.le, ht.2⟩ ht.1.le, le_abs_self (φ A),
                le_max_left |φ A| |φ B|]⟩
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          refine mul_le_mul hφ_le ?_ (norm_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))
          dsimp only [g']; rw [norm_mul, norm_mul, norm_twoPiI, Complex.norm_real,
            Real.norm_eq_abs, norm_stdExp, mul_one]
          exact mul_le_mul_of_nonneg_left (hΘ'_bdd t ⟨ht.1.le, ht.2⟩) (by positivity))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let K₀ : ℝ := (φ A - φ B) * (2 * Real.pi * M₀) * (B - A)
  let M : ℕ := ⌊K₀ / ε⌋₊; let N : ℕ := M + 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.succ_pos M)
  obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = (B - A) / N := ⟨_, rfl⟩
  have hh_pos : 0 < h := hh_def ▸ div_pos (sub_pos.mpr hAB) hN_pos
  let t : ℕ → ℝ := fun k ↦ A + (k : ℝ) * h
  have ht0 : t 0 = A := by simp [t]
  have htN : t N = B := by dsimp only [t]; rw [hh_def, mul_div_cancel₀ _ hN_pos.ne', add_sub_cancel]
  have ht_mem : ∀ k ≤ N, t k ∈ Set.Icc A B := fun k hk ↦
    ⟨le_add_of_nonneg_right (by positivity), by
      have : (k : ℝ) ≤ N := Nat.cast_le.mpr hk
      have : (N : ℝ) * h = B - A := by rw [hh_def, mul_div_cancel₀ _ hN_pos.ne']
      dsimp only [t]; nlinarith⟩
  have htk_le : ∀ k, t k ≤ t (k + 1) := fun k ↦ by dsimp only [t]; push_cast; linarith
  have hsplit : ∫ x in A..B, (φ x : ℂ) * g' x =
      (∑ k ∈ Finset.range N, (φ (t k) : ℂ) * (stdExp (Θ (t (k + 1))) - stdExp (Θ (t k)))) +
        ∑ k ∈ Finset.range N, ∫ x in (t k)..(t (k + 1)), ((φ x - φ (t k) : ℝ) : ℂ) * g' x := by
    have hsub_int : ∀ k < N, IntervalIntegrable (fun x ↦ (φ x : ℂ) * g' x) volume
        (t k) (t (k + 1)) := fun k hk ↦ IntervalIntegrable.mono_set hφg'_int
      (Set.uIcc_of_le (htk_le k) ▸ Set.uIcc_of_le hAB.le ▸
        Set.Icc_subset_Icc (ht_mem k (by omega)).1 (ht_mem (k + 1) (by omega)).2)
    rw [← ht0, ← htN, ← sum_integral_adjacent_intervals fun k hk ↦ hsub_int k hk,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_lt := Finset.mem_range.mp hk
    have hsub_cc := Set.Icc_subset_Icc (ht_mem k (by omega)).1 (ht_mem (k + 1) (by omega)).2
    have hg'_sub := IntervalIntegrable.mono_set hg'_int
      (Set.uIcc_of_le (htk_le k) ▸ Set.uIcc_of_le hAB.le ▸ hsub_cc)
    have hconst_int : ∫ x in (t k)..(t (k + 1)), (φ (t k) : ℂ) * g' x =
        (φ (t k) : ℂ) * (stdExp (Θ (t (k + 1))) - stdExp (Θ (t k))) := by
      rw [intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt
        (fun x hx ↦ hasDerivAt_stdExp_comp (hΘ x (hsub_cc (Set.uIcc_of_le (htk_le k) ▸ hx))))
        hg'_sub]
    symm; rw [← hconst_int, ← integral_add (IntervalIntegrable.const_mul hg'_sub (φ (t k) : ℂ))
      ((IntervalIntegrable.sub (hsub_int k hk_lt)
        (IntervalIntegrable.const_mul hg'_sub (φ (t k) : ℂ))).congr_ae
        (Filter.Eventually.of_forall fun x ↦ by push_cast; ring))]
    exact integral_congr fun x _ ↦ by push_cast; ring
  have hS1 := norm_sum_antitone_mul_sub_stdExp_le (φ := fun k ↦ φ (t k)) (Θ := fun k ↦ Θ (t k))
    (M := M) (fun j k hjk hkN ↦ hφ_anti (ht_mem j (by omega)) (ht_mem k (by omega))
      (by dsimp only [t]; gcongr)) (by
        change |φ (t N)| + |φ (t 0)| + (φ (t 0) - φ (t N)) ≤ 2 * C; rwa [ht0, htN])
  have hS2 : ‖∑ k ∈ Finset.range N,
      ∫ x in (t k)..(t (k + 1)), ((φ x - φ (t k) : ℝ) : ℂ) * g' x‖ ≤ ε := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun k ↦ (φ (t k) - φ (t (k + 1))) * (2 * Real.pi * M₀) * h) fun k hk ↦ ?_).trans ?_)
    · have hk_lt := Finset.mem_range.mp hk
      refine (norm_integral_le_of_norm_le_const fun x hx ↦ ?_).trans_eq (by
        rw [show t (k + 1) - t k = h by dsimp only [t]; push_cast; ring, abs_of_pos hh_pos])
      rw [Set.uIoc_of_le (htk_le k)] at hx
      have hx_cc : x ∈ Set.Icc A B :=
        ⟨(ht_mem k (by omega)).1.trans hx.1.le, hx.2.trans (ht_mem (k + 1) (by omega)).2⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul ?_ ?_ (norm_nonneg _)
        (sub_nonneg.mpr (hφ_anti (ht_mem k (by omega)) (ht_mem (k + 1) (by omega)) (htk_le k)))
      · rw [abs_of_nonpos (sub_nonpos.mpr (hφ_anti (ht_mem k (by omega)) hx_cc hx.1.le))]
        linarith [hφ_anti hx_cc (ht_mem (k + 1) (by omega)) hx.2]
      · dsimp only [g']; rw [norm_mul, norm_mul, norm_twoPiI, Complex.norm_real,
          Real.norm_eq_abs, norm_stdExp, mul_one]
        exact mul_le_mul_of_nonneg_left (hΘ'_bdd x hx_cc) (by positivity)
    · rw [show ∑ k ∈ Finset.range N,
            (φ (t k) - φ (t (k + 1))) * (2 * Real.pi * M₀) * h = K₀ / N by
          simp_rw [← Finset.sum_mul]; rw [Finset.sum_range_sub' (fun k ↦ φ (t k)) N, ht0, htN]
          dsimp only [K₀]; rw [hh_def]; ring, div_le_iff₀ hN_pos, mul_comm, ← div_le_iff₀ hε]
      dsimp only [N]; push_cast; exact (Nat.lt_floor_add_one (K₀ / ε)).le
  rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add hS1 hS2)

/-- Titchmarsh's first-derivative oscillatory integral bound with the sharp $(\pi \Delta)^{-1}$
factor when $\Theta$ has derivative $\Theta'$ on $[A, B]$ that is monotone nondecreasing on
$[A, B]$ and satisfies $|\Theta'(t)| \ge \Delta > 0$ on $(A, B)$. -/
theorem norm_intervalIntegral_stdExp_pi_le_of_monotoneOn {A B Δ : ℝ} {Θ Θ' : ℝ → ℝ}
    (hAB : A < B) (hΘ : ∀ t ∈ Set.Icc A B, HasDerivAt Θ (Θ' t) t)
    (hmono : MonotoneOn Θ' (Set.Icc A B)) (hΔ : 0 < Δ)
    (hlow : ∀ t ∈ Set.Ioo A B, Δ ≤ |Θ' t|) :
    ‖∫ t in A..B, stdExp (Θ t)‖ ≤ 1 / (Real.pi * Δ) := by
  have hsign := monotoneOn_deriv_const_sign hAB hΘ hmono hΔ hlow
  let φ : ℝ → ℝ := fun t ↦ (Θ' t)⁻¹
  have hrew : ∫ t in A..B, stdExp (Θ t) =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t in A..B, (φ t : ℂ) * (2 * Real.pi * Complex.I * (Θ' t : ℂ) * stdExp (Θ t)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hAB.le] at ht
    have hne : (Θ' t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hsign.elim
      (fun hp ↦ (lt_of_lt_of_le hΔ (hp t ht)).ne')
      (fun hn ↦ (lt_of_le_of_lt (hn t ht) (neg_lt_zero.mpr hΔ)).ne))
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    dsimp only [φ]; push_cast; field_simp [hne, hpi]
  have hint_le := norm_integral_antitone_mul_deriv_stdExp_le (M₀ := max |Θ' A| |Θ' B|)
    (C := Δ⁻¹) (φ := φ) hAB hΘ hmono
    (fun t ht ↦ abs_le.mpr
      ⟨by linarith [hmono ⟨le_rfl, hAB.le⟩ ht ht.1, neg_abs_le (Θ' A),
          le_max_left |Θ' A| |Θ' B|],
       by linarith [hmono ht ⟨hAB.le, le_rfl⟩ ht.2, le_abs_self (Θ' B),
         le_max_right |Θ' A| |Θ' B|]⟩)
    (fun x hx y hy hxy ↦ by
      rcases hsign with hp | hn
      · dsimp only [φ]; exact inv_anti₀ (lt_of_lt_of_le hΔ (hp x hx)) (hmono hx hy hxy)
      · dsimp only [φ]; rw [← neg_le_neg_iff, ← inv_neg, ← inv_neg]
        exact inv_anti₀ (by linarith [hn y hy]) (neg_le_neg (hmono hx hy hxy)))
    (by dsimp only [φ]; rcases hsign with hp | hn
        · have hA := hp A ⟨le_rfl, hAB.le⟩; have hB := hp B ⟨hAB.le, le_rfl⟩
          rw [abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hΔ hB)),
            abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hΔ hA))]
          calc (Θ' B)⁻¹ + (Θ' A)⁻¹ + ((Θ' A)⁻¹ - (Θ' B)⁻¹) = 2 * (Θ' A)⁻¹ := by ring
            _ ≤ 2 * Δ⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hΔ hA) zero_le_two
        · have hA := hn A ⟨le_rfl, hAB.le⟩; have hB := hn B ⟨hAB.le, le_rfl⟩
          rw [abs_of_neg (inv_lt_zero.mpr (by linarith)),
            abs_of_neg (inv_lt_zero.mpr (by linarith))]
          calc -(Θ' B)⁻¹ + -(Θ' A)⁻¹ + ((Θ' A)⁻¹ - (Θ' B)⁻¹) = 2 * (-Θ' B)⁻¹ := by
                rw [inv_neg]; ring
            _ ≤ 2 * Δ⁻¹ :=
                mul_le_mul_of_nonneg_left (inv_anti₀ hΔ (by linarith)) zero_le_two)
  rw [hrew, norm_mul, norm_twoPiI_inv]
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq
    (by field_simp [Real.pi_ne_zero, hΔ.ne'])

/-- Titchmarsh's first-derivative oscillatory integral bound when $\Theta'$ is monotone
nondecreasing on $[A, B]$ and $|\Theta'(t)| \ge \Delta > 0$ on $(A, B)$:
$\bigl|\int_A^B e(\Theta(t))\,dt\bigr| \le \Delta^{-1}$. -/
theorem norm_intervalIntegral_stdExp_le_of_monotoneOn {A B Δ : ℝ} {Θ Θ' : ℝ → ℝ}
    (hAB : A < B) (hΘ : ∀ t ∈ Set.Icc A B, HasDerivAt Θ (Θ' t) t)
    (hmono : MonotoneOn Θ' (Set.Icc A B)) (hΔ : 0 < Δ)
    (hlow : ∀ t ∈ Set.Ioo A B, Δ ≤ |Θ' t|) : ‖∫ t in A..B, stdExp (Θ t)‖ ≤ 1 / Δ :=
  (norm_intervalIntegral_stdExp_pi_le_of_monotoneOn hAB hΘ hmono hΔ hlow).trans
    (one_div_le_one_div_of_le hΔ (le_mul_of_one_le_left hΔ.le (by linarith [Real.two_le_pi])))

/-- Titchmarsh's first-derivative oscillatory integral bound with the sharp $(\pi \Delta)^{-1}$
factor when $\Theta$ has derivative $\Theta'$ on $[A, B]$ that is monotone nonincreasing on
$[A, B]$ and satisfies $|\Theta'(t)| \ge \Delta > 0$ on $(A, B)$. -/
theorem norm_intervalIntegral_stdExp_pi_le_of_antitoneOn {A B Δ : ℝ} {Θ Θ' : ℝ → ℝ}
    (hAB : A < B) (hΘ : ∀ t ∈ Set.Icc A B, HasDerivAt Θ (Θ' t) t)
    (hanti : AntitoneOn Θ' (Set.Icc A B)) (hΔ : 0 < Δ)
    (hlow : ∀ t ∈ Set.Ioo A B, Δ ≤ |Θ' t|) :
    ‖∫ t in A..B, stdExp (Θ t)‖ ≤ 1 / (Real.pi * Δ) := by
  rw [← norm_star, ← intervalIntegral_star,
    show ∫ t in A..B, star (stdExp (Θ t)) = ∫ t in A..B, stdExp (-Θ t) from
      intervalIntegral.integral_congr fun t _ ↦ star_stdExp _]
  exact norm_intervalIntegral_stdExp_pi_le_of_monotoneOn hAB
    (fun t ht ↦ (hΘ t ht).neg) (fun x hx y hy hxy ↦ neg_le_neg (hanti hx hy hxy)) hΔ
    (fun t ht ↦ by simpa only [abs_neg] using hlow t ht)

/-- Titchmarsh's first-derivative oscillatory integral bound when $\Theta'$ is monotone
nonincreasing on $[A, B]$ and $|\Theta'(t)| \ge \Delta > 0$ on $(A, B)$:
$\bigl|\int_A^B e(\Theta(t))\,dt\bigr| \le \Delta^{-1}$. -/
theorem norm_intervalIntegral_stdExp_le_of_antitoneOn {A B Δ : ℝ} {Θ Θ' : ℝ → ℝ}
    (hAB : A < B) (hΘ : ∀ t ∈ Set.Icc A B, HasDerivAt Θ (Θ' t) t)
    (hanti : AntitoneOn Θ' (Set.Icc A B)) (hΔ : 0 < Δ)
    (hlow : ∀ t ∈ Set.Ioo A B, Δ ≤ |Θ' t|) : ‖∫ t in A..B, stdExp (Θ t)‖ ≤ 1 / Δ :=
  (norm_intervalIntegral_stdExp_pi_le_of_antitoneOn hAB hΘ hanti hΔ hlow).trans
    (one_div_le_one_div_of_le hΔ (le_mul_of_one_le_left hΔ.le (by linarith [Real.two_le_pi])))

/-- Titchmarsh's first-derivative oscillatory integral bound when $\Theta$ has derivative
$\Theta'$ on $[A, B]$ that is monotone (nondecreasing or nonincreasing) on $[A, B]$ and satisfies
$|\Theta'(t)| \ge \Delta > 0$ on $(A, B)$. -/
theorem norm_intervalIntegral_stdExp_le {A B Δ : ℝ} {Θ Θ' : ℝ → ℝ}
    (hAB : A < B) (hΘ : ∀ t ∈ Set.Icc A B, HasDerivAt Θ (Θ' t) t)
    (hmono : MonotoneOn Θ' (Set.Icc A B) ∨ AntitoneOn Θ' (Set.Icc A B)) (hΔ : 0 < Δ)
    (hlow : ∀ t ∈ Set.Ioo A B, Δ ≤ |Θ' t|) : ‖∫ t in A..B, stdExp (Θ t)‖ ≤ 1 / Δ :=
  hmono.elim (norm_intervalIntegral_stdExp_le_of_monotoneOn hAB hΘ · hΔ hlow)
    (norm_intervalIntegral_stdExp_le_of_antitoneOn hAB hΘ · hΔ hlow)

/-- Titchmarsh's first-derivative oscillatory integral bound for a differentiable phase
$\Theta : [A, B] \to \mathbb{R}$ ($A < B$) whose derivative $\Theta'$ is monotonic on $(A, B)$
and satisfies $|\Theta'(t)| \ge \Delta > 0$ for all $t \in (A, B)$:
$\bigl|\int_A^B e(\Theta(t))\,dt\bigr| \le \Delta^{-1}$. -/
theorem norm_intervalIntegral_stdExp_le_of_differentiableOn {A B Δ : ℝ} {Θ : ℝ → ℝ}
    (hAB : A < B) (hΘ : DifferentiableOn ℝ Θ (Set.Icc A B))
    (hmono : MonotoneOn (deriv Θ) (Set.Ioo A B) ∨ AntitoneOn (deriv Θ) (Set.Ioo A B))
    (hΔ : 0 < Δ) (hlow : ∀ t ∈ Set.Ioo A B, Δ ≤ |deriv Θ t|) :
    ‖∫ t in A..B, stdExp (Θ t)‖ ≤ 1 / Δ := by
  let f : ℝ → ℂ := fun t ↦ stdExp (Θ t)
  have hf_cont : ContinuousOn f (Set.Icc A B) :=
    continuous_stdExp.comp_continuousOn hΘ.continuousOn
  have hf_int : ∀ {u v : ℝ}, u ∈ Set.Icc A B → v ∈ Set.Icc A B → u ≤ v →
      IntervalIntegrable f volume u v := fun {u v} hu hv huv ↦
    (hf_cont.mono (Set.uIcc_of_le huv ▸ Set.Icc_subset_Icc hu.1 hv.2)).intervalIntegrable
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := min ((B - A) / 4) (ε / 2)
  have hδ_pos : 0 < δ := lt_min (by linarith) (half_pos hε)
  have hδ_le_q : δ ≤ (B - A) / 4 := min_le_left _ _
  have hδ_le_e : δ ≤ ε / 2 := min_le_right _ _
  have hmid_lt : A + δ < B - δ := by linarith
  have hsub_oo : Set.Icc (A + δ) (B - δ) ⊆ Set.Ioo A B := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmid_bound : ‖∫ t in (A + δ)..(B - δ), f t‖ ≤ 1 / Δ :=
    norm_intervalIntegral_stdExp_le hmid_lt
      (fun t ht ↦ ((hΘ t (Set.Ioo_subset_Icc_self (hsub_oo ht))).differentiableAt
        (Icc_mem_nhds (hsub_oo ht).1 (hsub_oo ht).2)).hasDerivAt)
      (hmono.imp (fun hm ↦ hm.mono hsub_oo) (fun ha ↦ ha.mono hsub_oo)) hΔ
      (fun t ht ↦ hlow t (hsub_oo (Set.Ioo_subset_Icc_self ht)))
  have hleft : ‖∫ t in A..(A + δ), f t‖ ≤ δ :=
    (norm_integral_le_of_norm_le_const fun _ _ ↦ (norm_stdExp _).le).trans_eq
      (by rw [one_mul, add_sub_cancel_left, abs_of_pos hδ_pos])
  have hright : ‖∫ t in (B - δ)..B, f t‖ ≤ δ :=
    (norm_integral_le_of_norm_le_const fun _ _ ↦ (norm_stdExp _).le).trans_eq
      (by rw [one_mul, sub_sub_cancel, abs_of_pos hδ_pos])
  have hA_mem : A ∈ Set.Icc A B := ⟨le_rfl, hAB.le⟩
  have hB_mem : B ∈ Set.Icc A B := ⟨hAB.le, le_rfl⟩
  have hAd_mem : A + δ ∈ Set.Icc A B := ⟨by linarith, by linarith⟩
  have hBd_mem : B - δ ∈ Set.Icc A B := ⟨by linarith, by linarith⟩
  change ‖∫ t in A..B, f t‖ ≤ 1 / Δ + ε
  rw [← integral_add_adjacent_intervals (hf_int hA_mem hBd_mem (by linarith))
      (hf_int hBd_mem hB_mem (by linarith)),
    ← integral_add_adjacent_intervals (hf_int hA_mem hAd_mem (by linarith))
      (hf_int hAd_mem hBd_mem hmid_lt.le)]
  linarith [norm_add_le (∫ t in A..(A + δ), f t) (∫ t in (A + δ)..(B - δ), f t),
    norm_add_le ((∫ t in A..(A + δ), f t) + ∫ t in (A + δ)..(B - δ), f t)
      (∫ t in (B - δ)..B, f t)]

/-! ### Quadratic oscillatory integrals and basic symmetries -/

/-- Complete quadratic oscillatory integral
$I(\beta_1, \beta_2; X) = \int_0^X e(\beta_1 u + \beta_2 u^2)\,du$. -/
noncomputable def quadOscIntegral (β₁ β₂ X : ℝ) : ℂ :=
  ∫ u in (0 : ℝ)..X, stdExp (β₁ * u + β₂ * u ^ 2)

/-- Definitional equality for `quadOscIntegral`. -/
theorem quadOscIntegral_def (β₁ β₂ X : ℝ) :
    quadOscIntegral β₁ β₂ X = ∫ u in (0 : ℝ)..X, stdExp (β₁ * u + β₂ * u ^ 2) := rfl

/-- Evaluation of `quadOscIntegral` at $X = 0$. -/
@[simp, grind =]
theorem quadOscIntegral_zero (β₁ β₂ : ℝ) : quadOscIntegral β₁ β₂ 0 = 0 := by
  simp [quadOscIntegral_def]

/-- Trivial length bound $|I(\beta_1, \beta_2; X)| \le X$ for $X \ge 0$. -/
theorem norm_quadOscIntegral_le {X : ℝ} (hX : 0 ≤ X) (β₁ β₂ : ℝ) :
    ‖quadOscIntegral β₁ β₂ X‖ ≤ X :=
  quadOscIntegral_def β₁ β₂ X ▸ (norm_integral_le_of_norm_le_const fun _ _ ↦
    (norm_stdExp _).le).trans_eq (by rw [one_mul, sub_zero, abs_of_nonneg hX])

/-- Complex conjugation identity $I(-\gamma, -\theta; X) = \overline{I(\gamma, \theta; X)}$. -/
theorem quadOscIntegral_neg (γ θ X : ℝ) :
    quadOscIntegral (-γ) (-θ) X = star (quadOscIntegral γ θ X) := by
  rw [quadOscIntegral_def, quadOscIntegral_def, ← intervalIntegral_star]
  exact intervalIntegral.integral_congr fun u _ ↦
    (show -γ * u + -θ * u ^ 2 = -(γ * u + θ * u ^ 2) by ring) ▸ (star_stdExp _).symm

/-- Dyadic quadratic oscillatory integral
$J(\beta_1, \beta_2; X) = \int_X^{2X} e(\beta_1 u + \beta_2 u^2)\,du$. -/
noncomputable def dyadicQuadOscIntegral (β₁ β₂ X : ℝ) : ℂ :=
  ∫ u in X..(2 * X), stdExp (β₁ * u + β₂ * u ^ 2)

/-- Definitional equality for `dyadicQuadOscIntegral`. -/
theorem dyadicQuadOscIntegral_def (β₁ β₂ X : ℝ) :
    dyadicQuadOscIntegral β₁ β₂ X = ∫ u in X..(2 * X), stdExp (β₁ * u + β₂ * u ^ 2) := rfl

/-- Evaluation of `dyadicQuadOscIntegral` at $X = 0$. -/
@[simp, grind =]
theorem dyadicQuadOscIntegral_zero (β₁ β₂ : ℝ) : dyadicQuadOscIntegral β₁ β₂ 0 = 0 := by
  simp [dyadicQuadOscIntegral_def]

/-- Trivial length bound $|J(\beta_1, \beta_2; X)| \le X$ for $X \ge 0$. -/
theorem norm_dyadicQuadOscIntegral_le_self {X : ℝ} (hX : 0 ≤ X) (β₁ β₂ : ℝ) :
    ‖dyadicQuadOscIntegral β₁ β₂ X‖ ≤ X :=
  dyadicQuadOscIntegral_def β₁ β₂ X ▸ (norm_integral_le_of_norm_le_const fun _ _ ↦
    (norm_stdExp _).le).trans_eq (by rw [one_mul, show 2 * X - X = X by ring, abs_of_nonneg hX])

/-- Complex conjugation identity $J(-\gamma, -\theta; X) = \overline{J(\gamma, \theta; X)}$. -/
theorem dyadicQuadOscIntegral_neg (γ θ X : ℝ) :
    dyadicQuadOscIntegral (-γ) (-θ) X = star (dyadicQuadOscIntegral γ θ X) := by
  rw [dyadicQuadOscIntegral_def, dyadicQuadOscIntegral_def, ← intervalIntegral_star]
  exact intervalIntegral.integral_congr fun u _ ↦
    (show -γ * u + -θ * u ^ 2 = -(γ * u + θ * u ^ 2) by ring) ▸ (star_stdExp _).symm

/-- Dyadic scaling identity $J(d\gamma, d^2\theta; X/d) = d^{-1} J(\gamma, \theta; X)$ for
$d > 0$. -/
theorem dyadicQuadOscIntegral_scale {d : ℝ} (hd : 0 < d) (γ θ X : ℝ) :
    dyadicQuadOscIntegral (d * γ) (d ^ 2 * θ) (X / d) =
      (d : ℝ)⁻¹ * dyadicQuadOscIntegral γ θ X := by
  rw [dyadicQuadOscIntegral_def, dyadicQuadOscIntegral_def,
    show ∫ u in (X / d)..(2 * (X / d)), stdExp (d * γ * u + d ^ 2 * θ * u ^ 2) =
      ∫ u in (X / d)..(2 * (X / d)), stdExp (γ * (d * u) + θ * (d * u) ^ 2) from
      intervalIntegral.integral_congr fun u _ ↦ by congr 1; ring,
    intervalIntegral.integral_comp_mul_left (fun v ↦ stdExp (γ * v + θ * v ^ 2)) hd.ne',
    Complex.real_smul, Complex.ofReal_inv]
  congr 2 <;> [exact mul_div_cancel₀ X hd.ne';
    (rw [← mul_assoc, mul_comm d 2, mul_assoc, mul_div_cancel₀ X hd.ne'])]

/-! ### Dyadic quadratic decay bounds -/

/-- Major-arc dyadic quadratic integral bound: for $X > 0$, $\beta_1 \ge 0$, and $\beta_2 > 0$,
$|J(\beta_1, \beta_2; X)| \le (X \beta_2)^{-1}$. -/
theorem norm_dyadicQuadOscIntegral_le {X β₁ β₂ : ℝ} (hX : 0 < X) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 < β₂) :
    ‖dyadicQuadOscIntegral β₁ β₂ X‖ ≤ 1 / (X * β₂) := by
  rw [dyadicQuadOscIntegral_def]
  exact norm_intervalIntegral_stdExp_le_of_monotoneOn (by linarith)
    (fun u _ ↦ hasDerivAt_quad β₁ β₂ u) (fun _ _ _ _ hxy ↦ by nlinarith) (by positivity)
    (fun u hu ↦ by rw [abs_of_pos (by nlinarith [hu.1])]; nlinarith [hu.1])

/-- Differenced cubic dyadic integral decay bound: for $X, h, d \ge 0$ and $\beta \in \mathbb{R}$,
$|J(3 h^2 d^2 \beta, 3 h d \beta; X)| \le 2 X (1 + X^2 h d |\beta|)^{-1}$. -/
theorem norm_dyadicQuadOscIntegral_cubicDiff_le {X h d : ℝ} (hX : 0 ≤ X) (hh : 0 ≤ h)
    (hd : 0 ≤ d) (β : ℝ) :
    ‖dyadicQuadOscIntegral (3 * h ^ 2 * d ^ 2 * β) (3 * h * d * β) X‖ ≤
      2 * X / (1 + X ^ 2 * h * d * |β|) := by
  rw [le_div_iff₀ (by positivity)]
  by_cases hzero : X = 0 ∨ h = 0 ∨ d = 0 ∨ β = 0
  · rw [show X ^ 2 * h * d * |β| = 0 by rcases hzero with rfl | rfl | rfl | rfl <;> simp,
      add_zero, mul_one]
    linarith [norm_dyadicQuadOscIntegral_le_self hX (3 * h ^ 2 * d ^ 2 * β) (3 * h * d * β)]
  · push Not at hzero; rcases hzero with ⟨hX0, hh0, hd0, hβ0⟩
    wlog hβ_pos : 0 < β generalizing β
    · have hβ_neg : β < 0 := lt_of_le_of_ne (not_lt.mp hβ_pos) hβ0
      have hneg_eq : dyadicQuadOscIntegral (3 * h ^ 2 * d ^ 2 * (-β)) (3 * h * d * (-β)) X =
          star (dyadicQuadOscIntegral (3 * h ^ 2 * d ^ 2 * β) (3 * h * d * β) X) := by
        rw [← dyadicQuadOscIntegral_neg]; congr 1 <;> ring
      simpa only [abs_neg, hneg_eq, norm_star] using
        this (-β) (neg_ne_zero.mpr hβ0) (neg_pos.mpr hβ_neg)
    rw [abs_of_pos hβ_pos]
    have hX_pos : 0 < X := lt_of_le_of_ne hX (Ne.symm hX0)
    have hh_pos : 0 < h := lt_of_le_of_ne hh (Ne.symm hh0)
    have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    set N : ℝ := ‖dyadicQuadOscIntegral (3 * h ^ 2 * d ^ 2 * β) (3 * h * d * β) X‖
    have hN_mul : N * (X * (3 * h * d * β)) ≤ 1 := (le_div_iff₀ (by positivity)).mp
      (norm_dyadicQuadOscIntegral_le hX_pos (by positivity) (by positivity))
    nlinarith [norm_dyadicQuadOscIntegral_le_self hX (3 * h ^ 2 * d ^ 2 * β) (3 * h * d * β),
      mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ X ^ 2 * h * d * β by positivity] :
        X ^ 2 * h * d * β ≤ 3 * (X ^ 2 * h * d * β)) (show 0 ≤ N by positivity),
      show N * (3 * (X ^ 2 * h * d * β)) = (N * (X * (3 * h * d * β))) * X by ring]

/-! ### Vaughan's oscillatory integral bounds -/

/-- Global $|\beta_2|^{-1/2}$ bound for the quadratic oscillatory integral:
for $X \ge 0$, $\beta_1 \in \mathbb{R}$, and $\beta_2 \ne 0$,
$|I(\beta_1, \beta_2; X)| \le 4 |\beta_2|^{-1/2}$. -/
theorem norm_quadOscIntegral_le_four_mul_rpow {X : ℝ} (hX : 0 ≤ X) (β₁ : ℝ) {β₂ : ℝ}
    (hβ₂ : β₂ ≠ 0) : ‖quadOscIntegral β₁ β₂ X‖ ≤ 4 * |β₂| ^ (-(1 / 2 : ℝ)) := by
  have habs_pos : 0 < |β₂| := abs_pos.mpr hβ₂
  let δ : ℝ := |β₂| ^ (-(1 / 2 : ℝ)); have hδ_pos : 0 < δ := Real.rpow_pos_of_pos habs_pos _
  have hinv_eq : 1 / (2 * |β₂| * δ) = δ / 2 := by
    have hδ_sq : |β₂| * δ = δ⁻¹ := by
      dsimp only [δ]; rw [← Real.rpow_neg habs_pos.le, neg_neg,
        ← Real.rpow_one_add' habs_pos.le (by norm_num)]; congr 1; norm_num
    rw [mul_assoc, hδ_sq, one_div, mul_inv, inv_inv]; ring
  let x₀ : ℝ := -β₁ / (2 * β₂)
  let a : ℝ := max 0 (min X (x₀ - δ)); let b : ℝ := max 0 (min X (x₀ + δ))
  have hab_le : a ≤ b := max_le_max_left 0 (min_le_min_left X (by linarith))
  have hbX : b ≤ X := max_le hX (min_le_left X _)
  let f : ℝ → ℂ := fun u ↦ stdExp (β₁ * u + β₂ * u ^ 2)
  have hΘ'_mono : ∀ u v : ℝ, MonotoneOn (fun t ↦ β₁ + 2 * β₂ * t) (Set.Icc u v) ∨
      AntitoneOn (fun t ↦ β₁ + 2 * β₂ * t) (Set.Icc u v) := fun u v ↦ (lt_or_gt_of_ne hβ₂).elim
    (fun _ ↦ Or.inr fun _ _ _ _ hxy ↦ by nlinarith)
    (fun _ ↦ Or.inl fun _ _ _ _ hxy ↦ by nlinarith)
  have hΘ'_fac : ∀ t : ℝ, |β₁ + 2 * β₂ * t| = 2 * |β₂| * |t - x₀| := fun t ↦ by
    rw [show β₁ + 2 * β₂ * t = 2 * β₂ * (t - x₀) by dsimp only [x₀]; field_simp [hβ₂]; ring,
      abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  have hleft : ‖∫ u in (0 : ℝ)..a, f u‖ ≤ δ := by
    rcases eq_or_lt_of_le (le_max_left (0 : ℝ) (min X (x₀ - δ)) : 0 ≤ a) with ha_eq | ha_pos
    · rw [ha_eq, integral_same, norm_zero]; exact hδ_pos.le
    · have ha_le_sub : a ≤ x₀ - δ := by
        have hpos : 0 < min X (x₀ - δ) := by
          by_contra hle; push Not at hle; simp [max_eq_left hle] at ha_pos
        dsimp only [a]; rw [max_eq_right hpos.le]; exact min_le_right _ _
      refine (norm_intervalIntegral_stdExp_le ha_pos (fun t _ ↦ hasDerivAt_quad β₁ β₂ t)
        (hΘ'_mono 0 a) (by positivity : 0 < 2 * |β₂| * δ) fun t ht ↦ ?_).trans (by linarith)
      rw [hΘ'_fac t]; exact mul_le_mul_of_nonneg_left
        (by rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2] : δ ≤ |t - x₀|) (by positivity)
  have hmid : ‖∫ u in a..b, f u‖ ≤ 2 * δ := by
    refine (norm_integral_le_of_norm_le_const fun u _ ↦ (norm_stdExp _).le).trans ?_
    rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hab_le)]
    have hmin_diff : min X (x₀ + δ) ≤ min X (x₀ - δ) + 2 * δ := by
      rcases le_total X (x₀ - δ) with h1 | h1
      · rw [min_eq_left h1, min_eq_left (by linarith)]; linarith
      · rw [min_eq_right h1]; exact (min_le_right _ _).trans (by linarith)
    have ha0 : 0 ≤ a := le_max_left 0 _
    have ha1 : min X (x₀ - δ) ≤ a := le_max_right 0 _
    have hb_le : b ≤ a + 2 * δ := max_le (by linarith) (hmin_diff.trans (by linarith))
    linarith
  have hright : ‖∫ u in b..X, f u‖ ≤ δ := by
    rcases eq_or_lt_of_le hbX with hb_eq | hb_lt
    · rw [hb_eq, integral_same, norm_zero]; exact hδ_pos.le
    · have hb_ge_add : x₀ + δ ≤ b := by
        have hlt : min X (x₀ + δ) < X :=
          lt_of_le_of_lt (le_max_right 0 (min X (x₀ + δ))) hb_lt
        exact (le_min ((min_lt_iff.mp hlt).resolve_left (lt_irrefl X)).le le_rfl).trans
          (le_max_right 0 _)
      refine (norm_intervalIntegral_stdExp_le hb_lt (fun t _ ↦ hasDerivAt_quad β₁ β₂ t)
        (hΘ'_mono b X) (by positivity : 0 < 2 * |β₂| * δ) fun t ht ↦ ?_).trans (by linarith)
      rw [hΘ'_fac t]; exact mul_le_mul_of_nonneg_left
        (by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1] : δ ≤ |t - x₀|) (by positivity)
  have hf_int : ∀ u v : ℝ, IntervalIntegrable f volume u v :=
    fun u v ↦ (by dsimp only [f]; fun_prop : Continuous f).intervalIntegrable u v
  rw [quadOscIntegral_def, show ‖∫ u in (0 : ℝ)..X, stdExp (β₁ * u + β₂ * u ^ 2)‖ =
      ‖∫ u in (0 : ℝ)..X, f u‖ from rfl, ← integral_add_adjacent_intervals (hf_int 0 b)
      (hf_int b X), ← integral_add_adjacent_intervals (hf_int 0 a) (hf_int a b)]
  linarith [norm_add_le (∫ u in (0 : ℝ)..a, f u) (∫ u in a..b, f u),
    norm_add_le ((∫ u in (0 : ℝ)..a, f u) + ∫ u in a..b, f u) (∫ u in b..X, f u)]

private lemma norm_integral_linear_div_stdExp_quad_le {X : ℝ} (hX_pos : 0 < X) {q : ℕ}
    (hq : 1 ≤ q) {n : ℤ} (hn : n ≠ 0) {β₁ β₂ : ℝ}
    (hβ₁ : |β₁| ≤ 1 / (2 * (q : ℝ))) (hβ₂X : |β₂| * X ≤ 1 / (5 * (q : ℝ))) :
    ‖∫ t in (0 : ℝ)..X, (((β₁ + 2 * β₂ * t) / ((n : ℝ) / q) : ℝ) : ℂ) *
        stdExp ((β₁ - (n : ℝ) / q) * t + β₂ * t ^ 2)‖ ≤ 20 * (q : ℝ) / (n : ℝ) ^ 2 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hnq_ne : (n : ℝ) / q ≠ 0 := div_ne_zero hn_ne hq_pos.ne'
  have hnq_abs : (1 : ℝ) / q ≤ |(n : ℝ) / q| := by
    rw [abs_div, abs_of_pos hq_pos]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs hn) hq_pos.le
  let ψ : ℝ → ℝ := fun t ↦ (β₁ + 2 * β₂ * t) / ((n : ℝ) / q)
  let Θ : ℝ → ℝ := fun t ↦ (β₁ - (n : ℝ) / q) * t + β₂ * t ^ 2
  let Θ' : ℝ → ℝ := fun t ↦ β₁ - (n : ℝ) / q + 2 * β₂ * t
  have hlin : ∀ t ∈ Set.Icc (0 : ℝ) X, |β₁ + 2 * β₂ * t| ≤ (9 / 10 : ℝ) * (1 / (q : ℝ)) :=
    fun t ht ↦ by
      have : |β₁ + 2 * β₂ * t| ≤ |β₁| + 2 * (|β₂| * t) := (abs_add_le _ _).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_nonneg ht.1]; ring)
      linarith [(mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)).trans hβ₂X,
        show 1 / (2 * (q : ℝ)) + 2 * (1 / (5 * (q : ℝ))) = (9 / 10 : ℝ) * (1 / (q : ℝ)) by ring]
  have hΘ'_low : ∀ t ∈ Set.Icc (0 : ℝ) X, |(n : ℝ) / q| / 10 ≤ |Θ' t| := fun t ht ↦ by
    have htri : |(n : ℝ) / q| ≤ |Θ' t| + |β₁ + 2 * β₂ * t| := by
      rw [← abs_neg, show -((n : ℝ) / q) = Θ' t - (β₁ + 2 * β₂ * t) by dsimp only [Θ']; ring]
      exact abs_sub _ _
    linarith [hlin t ht, mul_le_mul_of_nonneg_left hnq_abs (by norm_num : (0 : ℝ) ≤ 9 / 10)]
  have hΘ'_ne : ∀ t ∈ Set.Icc (0 : ℝ) X, Θ' t ≠ 0 := fun t ht ↦
    abs_pos.mp (lt_of_lt_of_le (div_pos (abs_pos.mpr hnq_ne) (by norm_num)) (hΘ'_low t ht))
  let w : ℝ → ℝ := fun t ↦ ψ t / Θ' t; let w' : ℝ → ℝ := fun t ↦ -2 * β₂ / Θ' t ^ 2
  have hw_deriv : ∀ t ∈ Set.Icc (0 : ℝ) X, HasDerivAt w (w' t) t := fun t ht ↦ by
    convert (by simpa [ψ, mul_comm, mul_left_comm, mul_assoc] using
      (((hasDerivAt_id t).const_mul (2 * β₂)).const_add β₁).div_const ((n : ℝ) / q) :
      HasDerivAt ψ ((2 * β₂) / ((n : ℝ) / q)) t).div
      (by simpa [Θ', mul_comm, mul_left_comm, mul_assoc] using
        ((hasDerivAt_id t).const_mul (2 * β₂)).const_add (β₁ - (n : ℝ) / q) :
        HasDerivAt Θ' (2 * β₂) t) (hΘ'_ne t ht) using 1
    dsimp only [w', ψ, Θ']; have hne1 := hΘ'_ne t ht; field_simp [hnq_ne, hne1]; ring
  have hw_bound : ∀ t ∈ Set.Icc (0 : ℝ) X, |w t| ≤ 9 * (q : ℝ) / (n : ℝ) ^ 2 := fun t ht ↦ by
    have hψ_le : |ψ t| ≤ (9 / 10 : ℝ) / |(n : ℝ)| := by
      dsimp only [ψ]; rw [abs_div, abs_div, abs_of_pos hq_pos, div_le_div_iff₀
        (div_pos (abs_pos.mpr hn_ne) hq_pos) (abs_pos.mpr hn_ne)]
      exact (mul_le_mul_of_nonneg_right (hlin t ht) (abs_nonneg _)).trans_eq (by ring)
    dsimp only [w]; rw [abs_div]
    refine (div_le_div₀ (by positivity) hψ_le (div_pos (abs_pos.mpr hnq_ne) (by norm_num))
      (hΘ'_low t ht)).trans_eq ?_
    rw [abs_div, abs_of_pos hq_pos]; field_simp [abs_ne_zero.mpr hn_ne, hq_pos.ne']; rw [sq_abs]
  let u₂ : ℝ → ℂ := fun t ↦ (2 * Real.pi * Complex.I)⁻¹ * (w t : ℂ)
  let u₂' : ℝ → ℂ := fun t ↦ (2 * Real.pi * Complex.I)⁻¹ * (w' t : ℂ)
  let v₂ : ℝ → ℂ := fun t ↦ stdExp (Θ t)
  let v₂' : ℝ → ℂ := fun t ↦ 2 * Real.pi * Complex.I * (Θ' t : ℂ) * stdExp (Θ t)
  have hw'_cont : ContinuousOn w' (Set.Icc (0 : ℝ) X) := ContinuousOn.div continuousOn_const
    ((by dsimp only [Θ']; fun_prop : Continuous Θ').continuousOn.pow 2)
    fun t ht ↦ pow_ne_zero 2 (hΘ'_ne t ht)
  have hibp2 : ∫ t in (0 : ℝ)..X, u₂ t * v₂' t =
      u₂ X * v₂ X - u₂ 0 * v₂ 0 - ∫ t in (0 : ℝ)..X, u₂' t * v₂ t :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t ht ↦ ((hw_deriv t (Set.uIcc_of_le hX_pos.le ▸ ht)).ofReal_comp).const_mul _)
      (fun t _ ↦ hasDerivAt_stdExp_comp (hasDerivAt_quad (β₁ - (n : ℝ) / q) β₂ t))
      ((Set.uIcc_of_le hX_pos.le ▸ (continuousOn_const (c := (2 * Real.pi * Complex.I)⁻¹)).mul
        (Complex.continuous_ofReal.comp_continuousOn hw'_cont)).intervalIntegrable)
      ((by dsimp only [v₂', Θ', Θ]; fun_prop : Continuous v₂').intervalIntegrable 0 X)
  have hlhs2 : ∫ t in (0 : ℝ)..X, u₂ t * v₂' t =
      ∫ t in (0 : ℝ)..X, (ψ t : ℂ) * stdExp (Θ t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hX_pos.le] at ht; dsimp only [u₂, v₂', w]
    have hne := Complex.ofReal_ne_zero.mpr (hΘ'_ne t ht)
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    push_cast; field_simp [hne, hpi]
  change ‖∫ t in (0 : ℝ)..X, (ψ t : ℂ) * stdExp (Θ t)‖ ≤ _; rw [← hlhs2, hibp2]
  have habs_int : ∫ t in (0 : ℝ)..X, |w' t| = |w X - w 0| := by
    have hftc := integral_eq_sub_of_hasDerivAt (Set.uIcc_of_le hX_pos.le ▸ hw_deriv)
      (Set.uIcc_of_le hX_pos.le ▸ hw'_cont).intervalIntegrable
    rcases le_or_gt 0 β₂ with hβ₂_nn | hβ₂_neg
    · have hle0 : ∀ t ∈ Set.Icc (0 : ℝ) X, w' t ≤ 0 :=
        fun t _ ↦ div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      have hneg_nn := intervalIntegral.integral_nonneg (μ := volume) hX_pos.le
        fun t ht ↦ neg_nonneg.mpr (hle0 t ⟨ht.1, ht.2⟩)
      rw [intervalIntegral.integral_neg] at hneg_nn
      rw [show ∫ t in (0 : ℝ)..X, |w' t| = -∫ t in (0 : ℝ)..X, w' t from by
          rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr_ae
            (Filter.Eventually.of_forall fun t ht ↦ by
              rw [Set.uIoc_of_le hX_pos.le] at ht
              exact abs_of_nonpos (hle0 t ⟨ht.1.le, ht.2⟩)),
        hftc, abs_of_nonpos (by linarith)]
    · have hge0 : ∀ t ∈ Set.Icc (0 : ℝ) X, 0 ≤ w' t :=
        fun t _ ↦ div_nonneg (by linarith) (sq_nonneg _)
      have hnn := intervalIntegral.integral_nonneg (μ := volume) hX_pos.le
        fun t ht ↦ hge0 t ⟨ht.1, ht.2⟩
      rw [show ∫ t in (0 : ℝ)..X, |w' t| = ∫ t in (0 : ℝ)..X, w' t from
          intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ by
            rw [Set.uIoc_of_le hX_pos.le] at ht; exact abs_of_nonneg (hge0 t ⟨ht.1.le, ht.2⟩)),
        hftc, abs_of_nonneg (hftc ▸ hnn)]
  have hw_sum : |w X| + |w 0| ≤ 18 * ((q : ℝ) / (n : ℝ) ^ 2) := by
    have h9 : 9 * (q : ℝ) / (n : ℝ) ^ 2 + 9 * (q : ℝ) / (n : ℝ) ^ 2 =
        18 * ((q : ℝ) / (n : ℝ) ^ 2) := by ring
    linarith [hw_bound X ⟨hX_pos.le, le_rfl⟩, hw_bound 0 ⟨le_rfl, hX_pos.le⟩]
  have hint_w' : ‖∫ t in (0 : ℝ)..X, u₂' t * v₂ t‖ ≤
      (2 * Real.pi)⁻¹ * (18 * ((q : ℝ) / (n : ℝ) ^ 2)) :=
    (intervalIntegral.norm_integral_le_integral_norm hX_pos.le).trans (by
      rw [show ∫ t in (0 : ℝ)..X, ‖u₂' t * v₂ t‖ =
            (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..X, |w' t| by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          dsimp only [u₂', v₂]; rw [norm_mul, norm_mul, norm_twoPiI_inv, Complex.norm_real,
            Real.norm_eq_abs, norm_stdExp, mul_one], habs_int]
      gcongr; exact (abs_sub (w X) (w 0)).trans hw_sum)
  have hbdry2 : ‖u₂ X * v₂ X - u₂ 0 * v₂ 0‖ ≤
      (2 * Real.pi)⁻¹ * (18 * ((q : ℝ) / (n : ℝ) ^ 2)) :=
    (norm_sub_le _ _).trans (by
      dsimp only [u₂, v₂]; simp only [norm_mul, norm_twoPiI_inv, Complex.norm_real,
        Real.norm_eq_abs, norm_stdExp, mul_one]
      exact (mul_add _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hw_sum (by positivity)))
  set R : ℝ := (q : ℝ) / (n : ℝ) ^ 2
  have hpi_sum : (2 * Real.pi)⁻¹ * (18 * R) + (2 * Real.pi)⁻¹ * (18 * R) =
      (2 * Real.pi)⁻¹ * (2 * (18 * R)) := by ring
  have hR_sum : (18 * R) / 2 + 11 * R = 20 * R := by ring
  have hR20 : 20 * R = 20 * (q : ℝ) / (n : ℝ) ^ 2 := by dsimp only [R]; ring
  have hR_nn : 0 ≤ R := by positivity
  linarith [(norm_sub_le (u₂ X * v₂ X - u₂ 0 * v₂ 0) (∫ t in (0 : ℝ)..X, u₂' t * v₂ t)).trans
      (add_le_add hbdry2 hint_w'), twoPi_inv_mul_two_le (show 0 ≤ 18 * R by positivity)]

/-- Second-order integration-by-parts asymptotic for non-principal frequencies:
for $X \ge 0$, $q \ge 1$, $n \in \mathbb{Z} \setminus \{0\}$, $|\beta_1| \le (2q)^{-1}$, and
$|\beta_2| \le (5qX)^{-1}$,
$\bigl|I(\beta_1 - n/q, \beta_2; X) -
\frac{e(-Xn/q) e(\beta_1 X + \beta_2 X^2) - 1}{-2\pi i (n/q)}\bigr| \le 20 q / n^2$. -/
theorem norm_quadOscIntegral_sub_ibp_le {X : ℝ} (hX : 0 ≤ X) {q : ℕ} (hq : 1 ≤ q)
    {n : ℤ} (hn : n ≠ 0) {β₁ β₂ : ℝ}
    (hβ₁ : |β₁| ≤ 1 / (2 * (q : ℝ))) (hβ₂ : |β₂| ≤ 1 / (5 * (q : ℝ) * X)) :
    ‖quadOscIntegral (β₁ - (n : ℝ) / q) β₂ X -
        ((stdExp (-X * (n : ℝ) / q) * stdExp (β₁ * X + β₂ * X ^ 2) - 1) /
          (-2 * Real.pi * Complex.I * ((n : ℝ) / q)))‖ ≤ 20 * (q : ℝ) / (n : ℝ) ^ 2 := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have hnq_ne : (n : ℝ) / q ≠ 0 := div_ne_zero hn_ne hq_pos.ne'
  rcases eq_or_lt_of_le hX with rfl | hX_pos
  · simp only [quadOscIntegral_zero, neg_zero, zero_mul, zero_div, stdExp_zero, mul_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero, one_mul, sub_self, neg_mul, norm_zero]
    positivity
  have hβ₂X : |β₂| * X ≤ 1 / (5 * (q : ℝ)) :=
    (mul_le_mul_of_nonneg_right hβ₂ hX).trans_eq (by field_simp [hq_pos.ne', hX_pos.ne'])
  let c : ℂ := -2 * Real.pi * Complex.I * (((n : ℝ) / q : ℝ) : ℂ)
  have hc_ne : c ≠ 0 :=
    mul_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero]) (Complex.ofReal_ne_zero.mpr hnq_ne)
  let u₁ : ℝ → ℂ := fun t ↦ stdExp (β₁ * t + β₂ * t ^ 2)
  let u₁' : ℝ → ℂ := fun t ↦
    2 * Real.pi * Complex.I * ((β₁ + 2 * β₂ * t : ℝ) : ℂ) * stdExp (β₁ * t + β₂ * t ^ 2)
  let v₁ : ℝ → ℂ := fun t ↦ c⁻¹ * stdExp (-((n : ℝ) / q) * t)
  let v₁' : ℝ → ℂ := fun t ↦ stdExp (-((n : ℝ) / q) * t)
  have hibp1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t _ ↦ hasDerivAt_stdExp_comp (hasDerivAt_quad β₁ β₂ t))
    (fun t _ ↦ by
      have hd := (hasDerivAt_id t).const_mul (-((n : ℝ) / q)); rw [mul_one] at hd
      have hq_c : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      convert (hasDerivAt_stdExp_comp hd).const_mul c⁻¹ using 1
      dsimp only [v₁', c]; push_cast; simp only [id_eq]; field_simp [hc_ne, hq_c, hn_ne])
    ((by dsimp only [u₁']; fun_prop : Continuous u₁').intervalIntegrable 0 X)
    ((by dsimp only [v₁']; fun_prop : Continuous v₁').intervalIntegrable 0 X)
  have hrhs1 : -∫ t in (0 : ℝ)..X, u₁' t * (c⁻¹ * stdExp (-((n : ℝ) / q) * t)) =
      ∫ t in (0 : ℝ)..X, (((β₁ + 2 * β₂ * t) / ((n : ℝ) / q) : ℝ) : ℂ) *
        stdExp ((β₁ - (n : ℝ) / q) * t + β₂ * t ^ 2) := by
    rw [← intervalIntegral.integral_neg]; refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [u₁', c]; rw [mul_assoc (2 * (Real.pi : ℂ) * Complex.I * _),
      mul_left_comm (stdExp (β₁ * t + β₂ * t ^ 2)), ← stdExp_add,
      show β₁ * t + β₂ * t ^ 2 + -((n : ℝ) / q) * t =
        (β₁ - (n : ℝ) / q) * t + β₂ * t ^ 2 by ring]
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hnqC : (((n : ℝ) / q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnq_ne
    push_cast; field_simp [hpi, hnqC]
  simp only [id_eq] at hibp1; dsimp only [u₁, v₁, v₁'] at hibp1 hrhs1
  rw [show quadOscIntegral (β₁ - (n : ℝ) / q) β₂ X = ∫ t in (0 : ℝ)..X, u₁ t * v₁' t from by
      rw [quadOscIntegral_def]; exact intervalIntegral.integral_congr fun t _ ↦ by
        dsimp only [u₁, v₁']; rw [← stdExp_add]; congr 1; ring,
    hibp1,
    show u₁ X * v₁ X - u₁ 0 * v₁ 0 = (stdExp (-X * (n : ℝ) / q) *
      stdExp (β₁ * X + β₂ * X ^ 2) - 1) / (-2 * Real.pi * Complex.I * ((n : ℝ) / q)) from by
      dsimp only [u₁, v₁, c]; simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero,
        stdExp_zero, one_mul]; rw [show -((n : ℝ) / q) * X = -X * (n : ℝ) / q by ring,
        div_eq_inv_mul]; push_cast; ring, sub_sub_cancel_left, hrhs1]
  exact norm_integral_linear_div_stdExp_quad_le hX_pos hq hn hβ₁ hβ₂X

end Papers.arxiv_2409_16795
