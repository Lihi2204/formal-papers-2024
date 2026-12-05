module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, L. Oger, J.R. Partington,
   "Linear isometries of Hol(D)", arXiv:2402.14671, https://arxiv.org/abs/2402.14671, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128619. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14671.Basic
public import PaperLib.NumberTheory.DiophantineApproximation.MinimalTypeIndex

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Spectra of Two-Seminorm Isometries of $\mathrm{Hol}(\mathbb{D})$

Formalization of Section 5.1 (`\label{Section - Spectre isométries}`, lines 884--908) of
Chalendar--Oger--Partington, *Linear isometries of $\mathrm{Hol}(\mathbb{D})$*
(`arXiv:2402.14671`, `main.tex`), proved entirely under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Exact point spectrum `pointSpectrum_rotIsoOp` of $T_{\alpha,\beta}$ (`rotIsoOp α β`).
- Complete spectrum `spectrum_rotIsoOp_of_isPeriodicRotation` when $\beta$ is periodic.
- Point spectrum, unit-circle containment `spectrum_rotIsoOp_of_isAperiodicRotation` when $\beta$
  is aperiodic.
- Definition of `DiophantineOrderSet` ($\mathcal{D}(\tau)$), equivalence to
  `TauCeti.DiophantineType (τ - 2)`, and the corrected Diophantine spectral exclusion theorem
  `spectrum_rotIsoOp_exp_diophantine` via a unified Taylor-series resolvent construction.
- Concrete periodic (`β = -1`), Diophantine (`ξ = √2`), and erratum counterexample witnesses.

## Main declarations

- `Papers.arxiv_2402_14671.pointSpectrum_rotIsoOp`
- `Papers.arxiv_2402_14671.spectrum_rotIsoOp_of_isPeriodicRotation`
- `Papers.arxiv_2402_14671.spectrum_rotIsoOp_of_isAperiodicRotation`
- `Papers.arxiv_2402_14671.infinite_pointSpectrum_rotIsoOp_of_isAperiodicRotation`
- `Papers.arxiv_2402_14671.DiophantineOrderSet`
- `Papers.arxiv_2402_14671.mem_diophantineOrderSet_iff_diophantineType`
- `Papers.arxiv_2402_14671.spectrum_rotIsoOp_exp_diophantine`
- `Papers.arxiv_2402_14671.spectrum_rotIsoOp_neg_one_witness`
- `Papers.arxiv_2402_14671.sqrt_two_mem_diophantineOrderSet`
- `Papers.arxiv_2402_14671.sqrt_two_mem_diophantineOrderSet_of_two_le`
- `Papers.arxiv_2402_14671.spectrum_rotIsoOp_exp_sqrt_two_witness`
- `Papers.arxiv_2402_14671.main_tex_907_unshifted_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2402.14671`, Section 5.1, lines 884--908):
  - Line 897 (periodic $\beta$):
    `Papers.arxiv_2402_14671.pointSpectrum_rotIsoOp`,
    `Papers.arxiv_2402_14671.spectrum_rotIsoOp_of_isPeriodicRotation`.
  - Lines 899--901 (aperiodic $\beta$):
    `Papers.arxiv_2402_14671.spectrum_rotIsoOp_of_isAperiodicRotation`,
    `Papers.arxiv_2402_14671.infinite_pointSpectrum_rotIsoOp_of_isAperiodicRotation`.
  - Lines 902--907 (Diophantine order $\tau$ and spectral exclusion):
    `Papers.arxiv_2402_14671.DiophantineOrderSet`,
    `Papers.arxiv_2402_14671.mem_diophantineOrderSet_iff_diophantineType`,
    `Papers.arxiv_2402_14671.spectrum_rotIsoOp_exp_diophantine`.

## Formalization Notes

- In `main.tex` line 907, the Diophantine spectral inclusion for $T_{\alpha,\beta}$ with
  $\beta = e^{2i\pi\xi}$ ($\xi \in \mathcal{D}(\tau)$) is stated as
  $\sigma(T_{\alpha,\beta}) \subset \{e^{2i\pi x} : x \notin \mathbb{Q}\} \cup \{1\}$, omitting
  the unimodular prefactor $\alpha$. Since $\alpha = \alpha \beta^0 \in \sigma_p(T_{\alpha,\beta})
  \subset \sigma(T_{\alpha,\beta})$, this unshifted formula fails whenever $\alpha$ is a root of
  unity other than $1$: in particular, at $\alpha = -1$ and $\xi = \sqrt{2}$, we have
  $-1 \in \sigma_p(T_{-1, \beta}) \subset \sigma(T_{-1, \beta})$, whereas $-1 = e^{2i\pi(1/2)}
  \notin \{e^{2i\pi x} : x \notin \mathbb{Q}\} \cup \{1\}$
  (`Papers.arxiv_2402_14671.main_tex_907_unshifted_counterexample`). The corrected inclusion is
  $\sigma(T_{\alpha,\beta}) \subset \{\alpha e^{2i\pi x} : x \notin \mathbb{Q}\} \cup \{\alpha\}$
  (`Papers.arxiv_2402_14671.spectrum_rotIsoOp_exp_diophantine`).
- As in Section 1, `main.tex` line 904 quantifies $q \in \mathbb{N}$ under the French convention
  $q \ge 1$ (`0 < q`), preventing division by zero in
  $\lvert p / q - \xi \rvert \ge \gamma q^{-\tau}$.
-/

public section

namespace Papers.arxiv_2402_14671

open Complex Filter Metric Set Topology
open scoped ComplexOrder

/-! ### 1. Point spectrum and periodic-rotation spectrum of `rotIsoOp α β` -/

private lemma taylorCoeff_smul_disc {r : ℝ} (hr : 0 < r) (c : ℂ) (f : HolOpenDisk r) (k : ℕ) :
    ProbabilityTheory.taylorCoeff k (c • f) = c * ProbabilityTheory.taylorCoeff k f := by
  have h0 : (0 : ℂ) ∈ ProbabilityTheory.openDisk r := by simpa using hr
  have hsmul : extendDisc (c • f) =ᶠ[𝓝 0] fun z ↦ c * extendDisc f z := by
    filter_upwards [(ProbabilityTheory.openDisk r).isOpen.mem_nhds h0] with z _
    exact extendDisc_smul c f z
  simp only [ProbabilityTheory.taylorCoeff_def, ← extendDisc_def]
  rw [hsmul.iteratedDeriv_eq, iteratedDeriv_const_mul_field, mul_div_assoc]

private lemma taylorCoeff_rotIsoOp (α β : Circle) (f : HolUnitDisc) (k : ℕ) :
    ProbabilityTheory.taylorCoeff k (rotIsoOp α β f) =
      (α : ℂ) * (β : ℂ) ^ k * ProbabilityTheory.taylorCoeff k f := by
  have hmaps : Set.MapsTo ((β : ℂ) * ·) (ball (0 : ℂ) 1) (ball 0 1) := fun z hz ↦ by
    simpa [mem_ball, dist_zero_right, norm_mul] using hz
  let g : HolUnitDisc := ofDisc (fun z ↦ extendDisc f ((β : ℂ) * z))
    ((differentiableOn_extendDisc f).comp
      (differentiable_const (β : ℂ) |>.mul differentiable_id).differentiableOn hmaps)
  have heq : rotIsoOp α β f = (α : ℂ) • g := HolOpenDisk.ext_ball fun z hz ↦ by
    rw [rotIsoOp_apply, extendDisc_smul, extendDisc_ofDisc_of_mem _ _ hz]
  rw [heq, taylorCoeff_smul_disc zero_lt_one (α : ℂ) g k]
  have hcomp := taylorCoeff_comp_smul zero_lt_one f (by simp : ‖(β : ℂ)‖ ≤ 1) k
  change (α : ℂ) * ProbabilityTheory.taylorCoeff k g = _
  rw [show ProbabilityTheory.taylorCoeff k g = (β : ℂ) ^ k * ProbabilityTheory.taylorCoeff k f
    from hcomp, mul_assoc]

/-- The point spectrum of `rotIsoOp α β` is `{α * β ^ k | k : ℕ}`. -/
theorem pointSpectrum_rotIsoOp (α β : Circle) :
    pointSpectrum (rotIsoOp α β) = {μ : ℂ | ∃ k : ℕ, μ = (α : ℂ) * (β : ℂ) ^ k} := by
  ext μ
  constructor
  · rintro ⟨f, hf0, hTf⟩
    obtain ⟨k, hk⟩ := exists_taylorCoeff_ne_zero_of_ne_zero hf0
    have hcoeff := congrArg (ProbabilityTheory.taylorCoeff k) hTf
    rw [taylorCoeff_rotIsoOp, taylorCoeff_smul_disc zero_lt_one μ f k] at hcoeff
    exact ⟨k, (mul_right_cancel₀ hk hcoeff).symm⟩
  · rintro ⟨k, rfl⟩
    refine ⟨monom 1 k, ?_, ?_⟩
    · intro h0
      have hk := congrArg (ProbabilityTheory.taylorCoeff k) h0
      rw [taylorCoeff_monom zero_lt_one k k, ProbabilityTheory.taylorCoeff_zero_fun] at hk
      simp at hk
    · refine HolOpenDisk.ext_ball fun z hz ↦ ?_
      have hbz : (β : ℂ) * z ∈ ball (0 : ℂ) 1 := by
        simpa [mem_ball, dist_zero_right, norm_mul] using hz
      rw [rotIsoOp_apply, extendDisc_monom k hbz, extendDisc_smul, extendDisc_monom k hz,
        mul_pow]
      ring

/-- For a periodic rotation `β : Circle`, the spectrum and point spectrum of `rotIsoOp α β`
coincide and equal `{α * β ^ k | k : ℕ}` (`main.tex` line 897). -/
theorem spectrum_rotIsoOp_of_isPeriodicRotation (α β : Circle)
    (hβ : IsPeriodicRotation β) :
    spectrum ℂ (rotIsoOp α β) = pointSpectrum (rotIsoOp α β) ∧
      pointSpectrum (rotIsoOp α β) = {μ : ℂ | ∃ k : ℕ, μ = (α : ℂ) * (β : ℂ) ^ k} := by
  refine ⟨?_, pointSpectrum_rotIsoOp α β⟩
  refine Subset.antisymm ?_ (pointSpectrum_subset_spectrum (rotIsoOp α β))
  intro μ hμ
  by_contra hnot
  rw [pointSpectrum_rotIsoOp] at hnot
  let N : ℕ := orderOf β
  have hfin : IsOfFinOrder β := isOfFinOrder_iff_pow_eq_one.mpr hβ
  have hN_pos : 0 < N := orderOf_pos_iff.mpr hfin
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hβN : β ^ N = 1 := pow_orderOf_eq_one β
  let coeHom : Circle →* ℂ := { toFun := (↑), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hprim : IsPrimitiveRoot (β : ℂ) N :=
    (IsPrimitiveRoot.orderOf β).map_of_injective (f := coeHom) Circle.coe_injective
  have hpow_ne : μ ^ N ≠ (α : ℂ) ^ N := by
    intro heq
    have hdiv : (μ / (α : ℂ)) ^ N = 1 := by
      rw [div_pow, heq, div_self (pow_ne_zero N (Circle.coe_ne_zero α))]
    obtain ⟨k, _, hk⟩ := hprim.eq_pow_of_pow_eq_one hdiv
    apply hnot
    refine ⟨k, ?_⟩
    rw [hk, mul_div_cancel₀ _ (Circle.coe_ne_zero α)]
  let T : HolUnitDisc →L[ℂ] HolUnitDisc := rotIsoOp α β
  have hTN : T ^ N = ((α : ℂ) ^ N) • (1 : HolUnitDisc →L[ℂ] HolUnitDisc) := by
    ext1 f
    refine HolOpenDisk.ext_ball fun z hz ↦ ?_
    change extendDisc ((rotIsoOp α β ^ N) f) z =
      extendDisc (((α : ℂ) ^ N) • f) z
    rw [rotIsoOp_pow, hβN, rotIsoOp_apply, Circle.coe_one, one_mul, extendDisc_smul,
      Circle.coe_pow]
  let x : HolUnitDisc →L[ℂ] HolUnitDisc :=
    algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ
  have hcomm : Commute x T := Algebra.commute_algebraMap_left μ T
  let S : HolUnitDisc →L[ℂ] HolUnitDisc :=
    ∑ j ∈ Finset.range N, x ^ j * T ^ (N - 1 - j)
  have hmul_r : (x - T) * S = ((μ ^ N - (α : ℂ) ^ N) • (1 : HolUnitDisc →L[ℂ] HolUnitDisc)) := by
    have hgeom := hcomm.mul_geom_sum₂ N
    rw [show x ^ N - T ^ N = (μ ^ N - (α : ℂ) ^ N) • (1 : HolUnitDisc →L[ℂ] HolUnitDisc) by
      rw [← map_pow, Algebra.algebraMap_eq_smul_one, hTN, sub_smul]] at hgeom
    exact hgeom
  have hmul_l : S * (x - T) = ((μ ^ N - (α : ℂ) ^ N) • (1 : HolUnitDisc →L[ℂ] HolUnitDisc)) := by
    have hgeom := hcomm.geom_sum₂_mul N
    rw [show x ^ N - T ^ N = (μ ^ N - (α : ℂ) ^ N) • (1 : HolUnitDisc →L[ℂ] HolUnitDisc) by
      rw [← map_pow, Algebra.algebraMap_eq_smul_one, hTN, sub_smul]] at hgeom
    exact hgeom
  let c : ℂ := (μ ^ N - (α : ℂ) ^ N)⁻¹
  have hc_ne : μ ^ N - (α : ℂ) ^ N ≠ 0 := sub_ne_zero.mpr hpow_ne
  have hunit : IsUnit (x - T) := by
    refine ⟨⟨x - T, c • S, ?_, ?_⟩, rfl⟩
    · rw [mul_smul_comm, hmul_r, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
    · rw [smul_mul_assoc, hmul_l, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  exact hμ hunit

/-! ### 2. Unified Taylor-series resolvent and aperiodic-rotation spectrum -/

private lemma extendDisc_eq_tsum_taylorCoeff (f : HolUnitDisc) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    ∑' n : ℕ, ProbabilityTheory.taylorCoeff n f * z ^ n = extendDisc f z := by
  have hts := Complex.taylorSeries_eq_on_ball' (f := extendDisc f) hz
    (differentiableOn_extendDisc f)
  refine (tsum_congr fun n ↦ ?_).trans hts
  rw [ProbabilityTheory.taylorCoeff_def, ← extendDisc_def, div_eq_inv_mul, sub_zero]

private lemma summable_nat_add_one_pow_mul_geometric {N : ℕ} {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) : Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ N * q ^ n) := by
  have hs0 : Summable (fun n : ℕ ↦ (n : ℝ) ^ N * q ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one N (by rwa [Real.norm_of_nonneg hq0.le])
  have hs1 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ N * q ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hs0
  have hs2 : Summable (fun n : ℕ ↦ ((n + 1 : ℝ) ^ N * q ^ n) * q) := by
    refine hs1.congr fun n ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    ring
  exact (summable_mul_right_iff hq0.ne').mp hs2

private lemma not_mem_spectrum_rotIsoOp_of_poly_lower_bound (α β : Circle) (μ : ℂ)
    (h0 : μ ≠ (α : ℂ)) (C : ℝ) (hC : 0 < C) (N : ℕ)
    (hbd : ∀ n : ℕ, 0 < n → C / (n : ℝ) ^ N ≤ ‖μ - (α : ℂ) * (β : ℂ) ^ n‖) :
    μ ∉ spectrum ℂ (rotIsoOp α β) := by
  have hdenom_ne : ∀ n : ℕ, μ - (α : ℂ) * (β : ℂ) ^ n ≠ 0 := fun n ↦ by
    rcases n with _ | n
    · simpa [sub_eq_zero] using h0
    · rw [← norm_pos_iff]
      exact lt_of_lt_of_le (div_pos hC (by positivity)) (hbd (n + 1) (Nat.succ_pos n))
  let M : ℝ := max ‖μ - (α : ℂ)‖⁻¹ C⁻¹
  have hM_pos : 0 < M := lt_of_lt_of_le (inv_pos.mpr hC) (le_max_right _ _)
  have hinv_le : ∀ n : ℕ, ‖(μ - (α : ℂ) * (β : ℂ) ^ n)⁻¹‖ ≤ M * (n + 1 : ℝ) ^ N := fun n ↦ by
    rw [norm_inv]
    rcases n with _ | n
    · simp only [pow_zero, mul_one, Nat.cast_zero, zero_add, one_pow]
      exact le_max_left ‖μ - (α : ℂ)‖⁻¹ C⁻¹
    · have hbd' := hbd (n + 1) (Nat.succ_pos n)
      have hdiv : ‖μ - (α : ℂ) * (β : ℂ) ^ (n + 1)‖⁻¹ ≤
          C⁻¹ * ((n + 1 : ℕ) : ℝ) ^ N := by
        have h1 := inv_anti₀ (div_pos hC (by positivity)) hbd'
        rw [inv_div, div_eq_mul_inv, mul_comm (((n + 1 : ℕ) : ℝ) ^ N) C⁻¹] at h1
        exact h1
      have hpow_le : (((n + 1 : ℕ) : ℝ) ^ N) ≤ ((n + 1 : ℕ) + 1 : ℝ) ^ N :=
        pow_le_pow_left₀ (by positivity) (by push_cast; linarith) N
      have hC_le : C⁻¹ * (((n + 1 : ℕ) : ℝ) ^ N) ≤ M * ((n + 1 : ℕ) + 1 : ℝ) ^ N :=
        mul_le_mul (le_max_right _ _) hpow_le (by positivity) hM_pos.le
      refine hdiv.trans ?_
      simpa only [Nat.cast_add, Nat.cast_one] using hC_le
  have hcoeff_summable : ∀ (f : HolUnitDisc) {r : ℝ}, 0 < r → r < 1 →
      Summable (fun n : ℕ ↦
        ‖ProbabilityTheory.taylorCoeff n f / (μ - (α : ℂ) * (β : ℂ) ^ n)‖ * r ^ n) := by
    intro f r hr0 hr1
    let s : ℝ := (r + 1) / 2
    have hs0 : 0 < s := by dsimp [s]; linarith
    have hs1 : s < 1 := by dsimp [s]; linarith
    have hrs : r < s := by dsimp [s]; linarith
    have hq0 : 0 < r / s := div_pos hr0 hs0
    have hq1 : r / s < 1 := (div_lt_one hs0).mpr hrs
    let A : ℝ := M * discSeminorm hs0.le hs1 f
    have hdom : Summable (fun n : ℕ ↦ A * ((n + 1 : ℝ) ^ N * (r / s) ^ n)) :=
      (summable_nat_add_one_pow_mul_geometric hq0 hq1).mul_left A
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le n))
      (fun n ↦ ?_) hdom
    have htc : ‖ProbabilityTheory.taylorCoeff n f‖ ≤
        discSeminorm hs0.le hs1 f / s ^ n := by
      rw [discSeminorm_eq_supNormClosedBall]
      exact ProbabilityTheory.norm_taylorCoeff_le_supNormClosedBall_div hs0 hs1 n f
    rw [norm_div, div_eq_mul_inv, mul_comm ‖ProbabilityTheory.taylorCoeff n f‖ _, ← norm_inv]
    calc ‖(μ - (α : ℂ) * (β : ℂ) ^ n)⁻¹‖ * ‖ProbabilityTheory.taylorCoeff n f‖ * r ^ n
        ≤ (M * (n + 1 : ℝ) ^ N) * (discSeminorm hs0.le hs1 f / s ^ n) * r ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr0.le n)
          exact mul_le_mul (hinv_le n) htc (norm_nonneg _) (by positivity)
      _ = A * ((n + 1 : ℝ) ^ N * (r / s) ^ n) := by
          have hpow : (r / s) ^ n = r ^ n * (s ^ n)⁻¹ := by rw [div_pow, div_eq_mul_inv]
          rw [hpow, div_eq_mul_inv]
          dsimp only [A]
          ring
  let Rfun (f : HolUnitDisc) (z : ℂ) : ℂ :=
    ∑' n : ℕ, (ProbabilityTheory.taylorCoeff n f / (μ - (α : ℂ) * (β : ℂ) ^ n)) * z ^ n
  have hRdiff : ∀ f : HolUnitDisc, DifferentiableOn ℂ (Rfun f) (ball (0 : ℂ) 1) := by
    intro f z hz
    have hzn : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz
    let r : ℝ := (‖z‖ + 1) / 2
    have hr0 : 0 < r := by dsimp [r]; linarith [norm_nonneg z]
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hzr : z ∈ ball (0 : ℂ) r := by
      rw [mem_ball, dist_zero_right]; dsimp [r]; linarith
    have hd_r : DifferentiableOn ℂ (Rfun f) (ball (0 : ℂ) r) :=
      Complex.differentiableOn_tsum_of_summable_norm (hcoeff_summable f hr0 hr1)
        (fun n ↦ (differentiable_const _ |>.mul (differentiable_id.pow n)).differentiableOn)
        isOpen_ball (fun n w hw ↦ by
          have hwn : ‖w‖ ≤ r := (mem_ball_zero_iff.mp hw).le
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwn n)
            (norm_nonneg _))
    exact ((hd_r z hzr).differentiableAt (isOpen_ball.mem_nhds hzr)).differentiableWithinAt
  let R : HolUnitDisc → HolUnitDisc := fun f ↦ ofDisc (Rfun f) (hRdiff f)
  have hsum_eval : ∀ (f : HolUnitDisc) {w : ℂ}, w ∈ ball (0 : ℂ) 1 →
      Summable (fun n : ℕ ↦
        (ProbabilityTheory.taylorCoeff n f / (μ - (α : ℂ) * (β : ℂ) ^ n)) * w ^ n) := by
    intro f w hw
    have hwn : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    let r : ℝ := (‖w‖ + 1) / 2
    have hr0 : 0 < r := by dsimp [r]; linarith [norm_nonneg w]
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hwr : ‖w‖ ≤ r := by dsimp [r]; linarith
    refine Summable.of_norm_bounded (hcoeff_summable f hr0 hr1) fun n ↦ ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg w) hwr n) (norm_nonneg _)
  let L := algebraMap ℂ (HolUnitDisc →L[ℂ] HolUnitDisc) μ - rotIsoOp α β
  rw [spectrum.mem_iff, isUnit_iff_bijective, not_not]
  refine Function.bijective_iff_has_inverse.mpr ⟨R, fun f ↦ ?_, fun f ↦ ?_⟩
  · refine HolOpenDisk.ext_ball fun z hz ↦ ?_
    have hLf : L f = μ • f - rotIsoOp α β f := by
      simp [L, Algebra.algebraMap_eq_smul_one]
    have hcoeff : ∀ n : ℕ, ProbabilityTheory.taylorCoeff n (L f) =
        (μ - (α : ℂ) * (β : ℂ) ^ n) * ProbabilityTheory.taylorCoeff n f := fun n ↦ by
      rw [hLf, ProbabilityTheory.taylorCoeff_sub zero_lt_one,
        taylorCoeff_smul_disc zero_lt_one μ f n, taylorCoeff_rotIsoOp, ← sub_mul]
    rw [show extendDisc (R (L f)) z = Rfun (L f) z from extendDisc_ofDisc_of_mem _ _ hz]
    dsimp [Rfun]
    have hcongr : ∀ n : ℕ,
        ProbabilityTheory.taylorCoeff n (L f) / (μ - (α : ℂ) * (β : ℂ) ^ n) * z ^ n =
          ProbabilityTheory.taylorCoeff n f * z ^ n := fun n ↦ by
      rw [hcoeff n, mul_div_cancel_left₀ _ (hdenom_ne n)]
    rw [tsum_congr hcongr]
    exact extendDisc_eq_tsum_taylorCoeff f hz
  · refine HolOpenDisk.ext_ball fun z hz ↦ ?_
    have hbz : (β : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      simpa [mem_ball, dist_zero_right, norm_mul] using hz
    have hL_eval : extendDisc (L (R f)) z =
        μ * Rfun f z - (α : ℂ) * Rfun f ((β : ℂ) * z) := by
      have hLR : L (R f) = μ • R f - rotIsoOp α β (R f) := by
        simp [L, Algebra.algebraMap_eq_smul_one]
      rw [hLR, extendDisc_sub, extendDisc_smul, rotIsoOp_apply]
      change μ * extendDisc (ofDisc (Rfun f) (hRdiff f)) z -
          (α : ℂ) * extendDisc (ofDisc (Rfun f) (hRdiff f)) ((β : ℂ) * z) = _
      rw [extendDisc_ofDisc_of_mem _ _ hz, extendDisc_ofDisc_of_mem _ _ hbz]
    have hs1 := (hsum_eval f hz).mul_left μ
    have hs2 := (hsum_eval f hbz).mul_left (α : ℂ)
    rw [hL_eval]
    dsimp only [Rfun]
    rw [← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_sub hs2]
    have hcongr : ∀ n : ℕ,
        μ * (ProbabilityTheory.taylorCoeff n f / (μ - (α : ℂ) * (β : ℂ) ^ n) * z ^ n) -
            (α : ℂ) * (ProbabilityTheory.taylorCoeff n f /
              (μ - (α : ℂ) * (β : ℂ) ^ n) * ((β : ℂ) * z) ^ n) =
          ProbabilityTheory.taylorCoeff n f * z ^ n := fun n ↦ by
      have hne := hdenom_ne n
      rw [mul_pow]
      field_simp [hne]
    rw [tsum_congr hcongr]
    exact extendDisc_eq_tsum_taylorCoeff f hz

/-- For an aperiodic rotation `β : Circle`, the point spectrum of `rotIsoOp α β` is
`{α * β ^ k | k : ℕ}` and the spectrum lies in the unit circle (`main.tex` lines 899--901). -/
theorem spectrum_rotIsoOp_of_isAperiodicRotation (α β : Circle)
    (_hβ : IsAperiodicRotation β) :
    pointSpectrum (rotIsoOp α β) = {μ : ℂ | ∃ k : ℕ, μ = (α : ℂ) * (β : ℂ) ^ k} ∧
      pointSpectrum (rotIsoOp α β) ⊆ spectrum ℂ (rotIsoOp α β) ∧
      spectrum ℂ (rotIsoOp α β) ⊆ {μ : ℂ | ‖μ‖ = 1} := by
  refine ⟨pointSpectrum_rotIsoOp α β, pointSpectrum_subset_spectrum (rotIsoOp α β), fun μ hμ ↦ ?_⟩
  by_contra hnorm
  have hC : 0 < |‖μ‖ - 1| := abs_pos.mpr (sub_ne_zero.mpr hnorm)
  have h0 : μ ≠ (α : ℂ) := fun h ↦ hnorm (by simp [h])
  refine not_mem_spectrum_rotIsoOp_of_poly_lower_bound α β μ h0 |‖μ‖ - 1| hC 0 (fun n _ ↦ ?_) hμ
  rw [pow_zero, div_one]
  have htri : |‖μ‖ - ‖(α : ℂ) * (β : ℂ) ^ n‖| ≤ ‖μ - (α : ℂ) * (β : ℂ) ^ n‖ :=
    abs_norm_sub_norm_le μ ((α : ℂ) * (β : ℂ) ^ n)
  simpa [norm_mul, Circle.norm_coe] using htri

/-- For an aperiodic rotation `β : Circle`, `pointSpectrum (rotIsoOp α β)` is infinite. -/
theorem infinite_pointSpectrum_rotIsoOp_of_isAperiodicRotation (α : Circle) {β : Circle}
    (hβ : IsAperiodicRotation β) : (pointSpectrum (rotIsoOp α β)).Infinite := by
  rw [pointSpectrum_rotIsoOp]
  have hinf := infinite_range_pow_of_isAperiodicRotation hβ
  have hinj : Function.Injective (fun b : Circle ↦ (α : ℂ) * (b : ℂ)) :=
    fun b₁ b₂ h ↦ Circle.coe_injective (mul_left_cancel₀ (Circle.coe_ne_zero α) h)
  refine (hinf.image hinj.injOn).mono ?_
  rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
  exact ⟨k, by simp⟩

/-! ### 3. Diophantine order sets and spectral exclusion -/

/-- Set $\mathcal{D}(\tau)$ of Diophantine real numbers of order $\tau$
(`main.tex` lines 902--905, using the French convention $q \in \mathbb{N}$ meaning `0 < q`). -/
def DiophantineOrderSet (τ : ℝ) : Set ℝ :=
  {ξ : ℝ | ∃ γ > 0, ∀ (p : ℤ) (q : ℕ), 0 < q → γ * (q : ℝ) ^ (-τ) ≤ |(p : ℝ) / q - ξ|}

theorem diophantineOrderSet_def (τ : ℝ) :
    DiophantineOrderSet τ =
      {ξ : ℝ | ∃ γ > 0, ∀ (p : ℤ) (q : ℕ), 0 < q → γ * (q : ℝ) ^ (-τ) ≤ |(p : ℝ) / q - ξ|} := by
  rfl

@[simp, grind =]
theorem mem_diophantineOrderSet_iff (τ ξ : ℝ) :
    ξ ∈ DiophantineOrderSet τ ↔
      ∃ γ > 0, ∀ (p : ℤ) (q : ℕ), 0 < q → γ * (q : ℝ) ^ (-τ) ≤ |(p : ℝ) / q - ξ| := by
  rfl

/-- Equivalence between `DiophantineOrderSet τ` and `TauCeti.DiophantineType (τ - 2)`. -/
theorem mem_diophantineOrderSet_iff_diophantineType (τ ξ : ℝ) :
    ξ ∈ DiophantineOrderSet τ ↔ TauCeti.DiophantineType (τ - 2) ξ := by
  rw [mem_diophantineOrderSet_iff, TauCeti.diophantineType_def]
  have h2τ : 2 + (τ - 2) = τ := by ring
  rw [h2τ]
  constructor
  · rintro ⟨γ, hγ, h⟩
    refine ⟨γ, hγ, fun p q hq ↦ ?_⟩
    have hq_nat : 0 < q.natAbs := Int.natAbs_pos.mpr hq
    have hq_abs : |(q : ℝ)| = (q.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hq_abs, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg q.natAbs), abs_sub_comm]
    rcases lt_trichotomy q 0 with hqn | rfl | hqp
    · have hq_int : q = -(q.natAbs : ℤ) := by
        linarith [Int.ofNat_natAbs_of_nonpos hqn.le]
      have hq_eq : (q : ℝ) = -(q.natAbs : ℝ) := by exact_mod_cast hq_int
      have hdiv : ((-p : ℤ) : ℝ) / (q.natAbs : ℝ) = (p : ℝ) / (q : ℝ) := by
        rw [hq_eq, Int.cast_neg, div_neg, neg_div]
      simpa only [← hdiv] using h (-p) q.natAbs hq_nat
    · exact absurd rfl hq
    · have hq_eq : (q : ℝ) = (q.natAbs : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg hqp.le]
      rw [hq_eq]
      exact h p q.natAbs hq_nat
  · rintro ⟨K, hK, h⟩
    refine ⟨K, hK, fun p q hq ↦ ?_⟩
    have hq_ne : (q : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hq.ne'
    have hK' := h p (q : ℤ) hq_ne
    have hq_abs : |((q : ℤ) : ℝ)| = (q : ℝ) := by simp
    rwa [hq_abs, div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg q), abs_sub_comm,
      Int.cast_natCast] at hK'

/-- Every number in `DiophantineOrderSet τ` is irrational. -/
theorem irrational_of_mem_diophantineOrderSet {τ ξ : ℝ} (hξ : ξ ∈ DiophantineOrderSet τ) :
    Irrational ξ :=
  ((mem_diophantineOrderSet_iff_diophantineType τ ξ).mp hξ).irrational

/-- Every nonempty `DiophantineOrderSet τ` has `2 ≤ τ`. -/
theorem le_of_mem_diophantineOrderSet {τ ξ : ℝ} (hξ : ξ ∈ DiophantineOrderSet τ) :
    2 ≤ τ := by
  have h0 := ((mem_diophantineOrderSet_iff_diophantineType τ ξ).mp hξ).nonneg
  linarith

private lemma norm_circle_exp_sub_one (θ : ℝ) :
    ‖(Circle.exp θ : ℂ) - 1‖ = 2 * |Real.sin (θ / 2)| := by
  have hsq : ‖(Circle.exp θ : ℂ) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    have hsub : (Circle.exp θ : ℂ) - 1 = ⟨Real.cos θ - 1, Real.sin θ⟩ := by
      apply Complex.ext
      · simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      · simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    rw [hsub, Complex.normSq_apply]
    have hcs := Real.cos_sq_add_sin_sq θ
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      rw [mul_div_cancel₀ θ two_ne_zero] at h2
      nlinarith [Real.cos_sq_add_sin_sq (θ / 2)]
    rw [mul_pow, sq_abs]
    nlinarith
  have hnn1 : 0 ≤ ‖(Circle.exp θ : ℂ) - 1‖ := norm_nonneg _
  have hnn2 : 0 ≤ 2 * |Real.sin (θ / 2)| := by positivity
  nlinarith [sq_nonneg (‖(Circle.exp θ : ℂ) - 1‖ - 2 * |Real.sin (θ / 2)|)]

/-- **Corrected Diophantine spectral exclusion** (`main.tex` lines 902--907): for
$\beta = e^{2i\pi\xi}$ with $\xi \in \mathcal{D}(\tau)$,
$\sigma(T_{\alpha,\beta}) \subset \{\alpha e^{2i\pi x} : x \notin \mathbb{Q}\} \cup \{\alpha\}$.
Note that `main.tex` line 907 omitted the factor $\alpha$ (refuted at $\alpha = -1$). -/
theorem spectrum_rotIsoOp_exp_diophantine (α : Circle) {τ ξ : ℝ}
    (hξ : ξ ∈ DiophantineOrderSet τ) :
    spectrum ℂ (rotIsoOp α (Circle.exp (2 * Real.pi * ξ))) ⊆
      {(α : ℂ) * (Circle.exp (2 * Real.pi * x) : ℂ) |
        (x : ℝ) (_ : ¬ ∃ q : ℚ, (q : ℝ) = x)} ∪ {(α : ℂ)} := by
  let β : Circle := Circle.exp (2 * Real.pi * ξ)
  have hξ_irr : Irrational ξ := irrational_of_mem_diophantineOrderSet hξ
  have hβ : IsAperiodicRotation β := (isAperiodicRotation_exp_iff ξ).mpr hξ_irr
  intro μ hμ
  have hμ_norm : ‖μ‖ = 1 :=
    (spectrum_rotIsoOp_of_isAperiodicRotation α β hβ).2.2 hμ
  by_cases hα : μ = (α : ℂ)
  · exact Or.inr hα
  left
  let u : Circle := ⟨μ / (α : ℂ), mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_div, hμ_norm, Circle.norm_coe, div_one]⟩
  let x : ℝ := Complex.arg (u : ℂ) / (2 * Real.pi)
  have hx_eq : (α : ℂ) * (Circle.exp (2 * Real.pi * x) : ℂ) = μ := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hexp : Circle.exp (2 * Real.pi * x) = u := by
      dsimp [x]; rw [mul_div_cancel₀ _ h2pi, Circle.exp_arg]
    rw [hexp]
    change (α : ℂ) * (μ / (α : ℂ)) = μ
    exact mul_div_cancel₀ μ (Circle.coe_ne_zero α)
  refine ⟨x, ?_, hx_eq⟩
  rintro ⟨q, hq⟩
  rw [← hq] at hx_eq
  obtain ⟨γ, hγ, hD⟩ := (mem_diophantineOrderSet_iff τ ξ).mp hξ
  let a : ℤ := q.num
  let b : ℕ := q.den
  have hb_pos : 0 < b := q.pos
  have hq_cast : (q : ℝ) = (a : ℝ) / (b : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
  let N : ℕ := Nat.ceil τ
  have hτ_le_N : τ ≤ (N : ℝ) := Nat.le_ceil τ
  let C : ℝ := 4 * γ * (b : ℝ) ^ (-τ)
  have hC_pos : 0 < C := by positivity
  refine not_mem_spectrum_rotIsoOp_of_poly_lower_bound α β μ hα C hC_pos N (fun n hn ↦ ?_) hμ
  have hβn : (β : ℂ) ^ n = (Circle.exp (2 * Real.pi * ((n : ℝ) * ξ)) : ℂ) := by
    rw [← Circle.coe_pow, ← Circle.exp_natCast_mul]
    congr 2; ring
  have hnorm_diff : ‖μ - (α : ℂ) * (β : ℂ) ^ n‖ =
      ‖(Circle.exp (2 * Real.pi * ((q : ℝ) - (n : ℝ) * ξ)) : ℂ) - 1‖ := by
    have hfac : μ - (α : ℂ) * (β : ℂ) ^ n =
        (α : ℂ) * (Circle.exp (2 * Real.pi * ((n : ℝ) * ξ)) : ℂ) *
          ((Circle.exp (2 * Real.pi * ((q : ℝ) - (n : ℝ) * ξ)) : ℂ) - 1) := by
      have hexp_sum : (Circle.exp (2 * Real.pi * ((n : ℝ) * ξ)) : ℂ) *
          (Circle.exp (2 * Real.pi * ((q : ℝ) - (n : ℝ) * ξ)) : ℂ) =
          (Circle.exp (2 * Real.pi * (q : ℝ)) : ℂ) := by
        rw [← Circle.coe_mul, ← Circle.exp_add]
        exact congrArg (fun θ ↦ (Circle.exp θ : ℂ)) (by ring)
      rw [← hx_eq, hβn, mul_sub, mul_one, mul_assoc (α : ℂ), hexp_sum]
    rw [hfac, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, one_mul]
  rw [hnorm_diff, norm_circle_exp_sub_one, show (2 * Real.pi * ((q : ℝ) - (n : ℝ) * ξ)) / 2 =
    Real.pi * ((q : ℝ) - (n : ℝ) * ξ) by ring]
  let t : ℝ := (q : ℝ) - (n : ℝ) * ξ
  let k : ℤ := round t
  have htk : |t - k| ≤ 1 / 2 := abs_sub_round t
  have hsin_eq : |Real.sin (Real.pi * t)| = |Real.sin (Real.pi * (t - k))| := by
    have hsub : Real.pi * (t - k) = Real.pi * t - (k : ℝ) * Real.pi := by ring
    rw [hsub, Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hsin_lb : 2 * |t - k| ≤ |Real.sin (Real.pi * t)| := by
    rw [hsin_eq]
    have hpi_bd : |Real.pi * (t - k)| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      linarith [mul_le_mul_of_nonneg_left htk Real.pi_pos.le]
    have hms := Real.mul_abs_le_abs_sin hpi_bd
    rw [abs_mul, abs_of_pos Real.pi_pos] at hms
    have hsimp : 2 / Real.pi * (Real.pi * |t - k|) = 2 * |t - k| := by
      field_simp [Real.pi_ne_zero]
    rwa [hsimp] at hms
  have ht_rewrite : t - k = (n : ℝ) * (((a - b * k : ℤ) : ℝ) / ((b * n : ℕ) : ℝ) - ξ) := by
    have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    dsimp [t]
    rw [hq_cast]
    push_cast
    field_simp [hb0, hn0]
    ring
  have hD_bn := hD (a - b * k) (b * n) (Nat.mul_pos hb_pos hn)
  have hrpow_bn : ((b * n : ℕ) : ℝ) ^ (-τ) = (b : ℝ) ^ (-τ) * (n : ℝ) ^ (-τ) := by
    push_cast
    exact Real.mul_rpow (Nat.cast_nonneg b) (Nat.cast_nonneg n)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpow_n : ((n : ℝ) ^ N)⁻¹ ≤ (n : ℝ) * (n : ℝ) ^ (-τ) := by
    have h1 : (n : ℝ) * (n : ℝ) ^ (-τ) = (n : ℝ) ^ (1 - τ) := by
      calc (n : ℝ) * (n : ℝ) ^ (-τ) = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-τ) := by
            rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 - τ) := by
            rw [← Real.rpow_add (by exact_mod_cast hn : (0 : ℝ) < n), sub_eq_add_neg]
    have h2 : ((n : ℝ) ^ N)⁻¹ = (n : ℝ) ^ (-(N : ℝ)) := by
      rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_natCast]
    rw [h1, h2]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
  have habs_tk : γ * (b : ℝ) ^ (-τ) / (n : ℝ) ^ N ≤ |t - k| := by
    rw [ht_rewrite, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc γ * (b : ℝ) ^ (-τ) / (n : ℝ) ^ N
        = γ * (b : ℝ) ^ (-τ) * ((n : ℝ) ^ N)⁻¹ := by rw [div_eq_mul_inv]
      _ ≤ γ * (b : ℝ) ^ (-τ) * ((n : ℝ) * (n : ℝ) ^ (-τ)) := by gcongr
      _ = (n : ℝ) * (γ * ((b * n : ℕ) : ℝ) ^ (-τ)) := by rw [hrpow_bn]; ring
      _ ≤ (n : ℝ) * |((a - b * k : ℤ) : ℝ) / ((b * n : ℕ) : ℝ) - ξ| := by gcongr
  calc C / (n : ℝ) ^ N
      = 4 * (γ * (b : ℝ) ^ (-τ) / (n : ℝ) ^ N) := by dsimp [C]; ring
    _ ≤ 4 * |t - k| := by gcongr
    _ ≤ 2 * |Real.sin (Real.pi * t)| := by linarith

/-! ### 4. Concrete witnesses and erratum counterexample -/

/-- For the periodic rotation `-1 : Circle` (order `2`), the spectrum of `rotIsoOp α (-1)` is
`{α, -α}`. -/
theorem spectrum_rotIsoOp_neg_one_witness (α : Circle) :
    IsPeriodicRotation (-1 : Circle) ∧
      spectrum ℂ (rotIsoOp α (-1 : Circle)) = {(α : ℂ), -(α : ℂ)} := by
  have hper : IsPeriodicRotation (-1 : Circle) := ⟨2, by norm_num, by norm_num⟩
  refine ⟨hper, ?_⟩
  rw [(spectrum_rotIsoOp_of_isPeriodicRotation α (-1) hper).1, pointSpectrum_rotIsoOp]
  ext μ
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, Circle.coe_neg, Circle.coe_one]
  constructor
  · rintro ⟨k, rfl⟩
    rcases Nat.even_or_odd k with hk | hk
    · left; simp [hk.neg_one_pow]
    · right; simp [hk.neg_one_pow]
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

/-- `Real.sqrt 2` belongs to `DiophantineOrderSet 2` (and hence to `DiophantineOrderSet τ` for
all `2 ≤ τ`). -/
theorem sqrt_two_mem_diophantineOrderSet : Real.sqrt 2 ∈ DiophantineOrderSet 2 := by
  rw [mem_diophantineOrderSet_iff_diophantineType, sub_self]
  exact TauCeti.diophantineType_zero_sqrt_two

/-- `Real.sqrt 2` belongs to `DiophantineOrderSet τ` for every `2 ≤ τ`. -/
theorem sqrt_two_mem_diophantineOrderSet_of_two_le {τ : ℝ} (hτ : 2 ≤ τ) :
    Real.sqrt 2 ∈ DiophantineOrderSet τ := by
  rw [mem_diophantineOrderSet_iff_diophantineType]
  exact TauCeti.diophantineType_zero_sqrt_two.mono (by linarith)

/-- Concrete Diophantine witness at `α = 1`, `ξ = √2`: `Circle.exp (2 * π * √2)` is aperiodic
and its spectrum satisfies the Diophantine exclusion. -/
theorem spectrum_rotIsoOp_exp_sqrt_two_witness :
    let β : Circle := Circle.exp (2 * Real.pi * Real.sqrt 2)
    IsAperiodicRotation β ∧
      pointSpectrum (rotIsoOp 1 β) = {μ : ℂ | ∃ k : ℕ, μ = (β : ℂ) ^ k} ∧
      spectrum ℂ (rotIsoOp 1 β) ⊆
        {(Circle.exp (2 * Real.pi * x) : ℂ) |
          (x : ℝ) (_ : ¬ ∃ q : ℚ, (q : ℝ) = x)} ∪ {1} := by
  intro β
  refine ⟨(isAperiodicRotation_exp_iff (Real.sqrt 2)).mpr
    (irrational_of_mem_diophantineOrderSet sqrt_two_mem_diophantineOrderSet), ?_, ?_⟩
  · simpa using pointSpectrum_rotIsoOp 1 β
  · simpa using spectrum_rotIsoOp_exp_diophantine 1 sqrt_two_mem_diophantineOrderSet

/-- **Erratum counterexample for `main.tex` line 907**: at `α = -1` and `ξ = √2`, `-1` lies in
`pointSpectrum` (hence `spectrum`) of `rotIsoOp (-1) (Circle.exp (2 * π * √2))`, refuting the
unshifted claim `σ(T_{α,β}) ⊆ {e^{2iπx} | x ∉ ℚ} ∪ {1}` of `main.tex` line 907, while the
corrected shifted inclusion holds. -/
theorem main_tex_907_unshifted_counterexample :
    let β : Circle := Circle.exp (2 * Real.pi * Real.sqrt 2)
    (-1 : ℂ) ∈ spectrum ℂ (rotIsoOp (-1 : Circle) β) ∧
      (-1 : ℂ) ∉ {(Circle.exp (2 * Real.pi * x) : ℂ) |
        (x : ℝ) (_ : ¬ ∃ q : ℚ, (q : ℝ) = x)} ∪ {(1 : ℂ)} ∧
      spectrum ℂ (rotIsoOp (-1 : Circle) β) ⊆
        {((-1 : Circle) : ℂ) * (Circle.exp (2 * Real.pi * x) : ℂ) |
          (x : ℝ) (_ : ¬ ∃ q : ℚ, (q : ℝ) = x)} ∪ {((-1 : Circle) : ℂ)} := by
  intro β
  refine ⟨?_, ?_, spectrum_rotIsoOp_exp_diophantine (-1) sqrt_two_mem_diophantineOrderSet⟩
  · refine pointSpectrum_subset_spectrum (rotIsoOp (-1 : Circle) β) ?_
    rw [pointSpectrum_rotIsoOp]
    exact ⟨0, by simp⟩
  · rintro (⟨x, hx_irr, hx_eq⟩ | h1)
    · have hexp_half : (Circle.exp (2 * Real.pi * (1 / 2 : ℝ)) : ℂ) = -1 := by
        rw [Circle.coe_exp, show (2 * Real.pi * (1 / 2 : ℝ) : ℝ) = Real.pi by ring]
        simp [Complex.exp_pi_mul_I]
      have hdiv : Circle.exp (2 * Real.pi * (x - 1 / 2)) = 1 := by
        apply Circle.coe_injective
        rw [Circle.coe_one]
        have h1 : (Circle.exp (2 * Real.pi * (x - 1 / 2)) : ℂ) =
            (Circle.exp (2 * Real.pi * x) : ℂ) *
              (Circle.exp (2 * Real.pi * (1 / 2 : ℝ)) : ℂ)⁻¹ := by
          rw [← Circle.coe_inv, ← Circle.exp_neg, ← Circle.coe_mul, ← Circle.exp_add]
          congr 2; ring
        rw [h1, hx_eq, hexp_half]
        norm_num
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.mp hdiv
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
      have hxeq : x = ((n : ℚ) + 1 / 2 : ℚ) := by
        have h' : 2 * Real.pi * (x - 1 / 2) = 2 * Real.pi * (n : ℝ) := by linarith
        have hx' := mul_left_cancel₀ h2pi h'
        push_cast
        linarith
      exact hx_irr ⟨(n : ℚ) + 1 / 2, hxeq.symm⟩
    · norm_num at h1

end Papers.arxiv_2402_14671

end
