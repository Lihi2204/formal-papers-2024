module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: CH Ramanjaneyulu, Dinesh Nayak, D K K
   Vamsi, "A Study of Quantitative Correlations Between Crucial Bio-markers and the Optimal Drug
   Regimen of Type-I Lepra Reaction", arXiv:2405.07183 (v1), https://arxiv.org/abs/2405.07183v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07183.Defs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pharmacokinetic and Cellular-Bacterial Subsystem Well-Posedness (`arXiv:2405.07183v1`)

This module establishes global Carathéodory existence, uniqueness, positive invariance, and
explicit control-independent a priori bounds for the first two tiers of the 11-compartment
Type-I Lepra reaction cascade:

1. **Pharmacokinetic 2-compartment subsystem** $(c_1, c_2) \in \mathbb{R}^2$ (`PkVec`,
   `existsUnique_pk_sol`), driven linearly by drug administration.
2. **Cellular-bacterial 3-compartment subsystem** $(S, I, B) \in \mathbb{R}^3$ (`SibVec`,
   `existsUnique_sib_sol`), preserving the nonnegative orthant and satisfying
   $S(t) + I(t) \le S(0) + I(0) + \omega T$ and $B(t) \le B(0) + \alpha (S(0) + I(0) + \omega T) T$.

## Main declarations

* `Papers.arxiv_2405_07183.abs_ofLp_le_norm`,
  `Papers.arxiv_2405_07183.abs_sub_ofLp_le_norm`,
  `Papers.arxiv_2405_07183.norm_symm_le_sum`,
  `Papers.arxiv_2405_07183.euclidCoordCLM`,
  `Papers.arxiv_2405_07183.integrableOn_ofLp`,
  `Papers.arxiv_2405_07183.aestronglyMeasurable_symm`,
  `Papers.arxiv_2405_07183.continuousOn_paste_zero`:
  Euclidean coordinate/$\ell^1$ norm bounds, coordinate CLM/measurability helpers, and zero-pasting
  continuity.
* `Papers.arxiv_2405_07183.PkVec`, `Papers.arxiv_2405_07183.SibVec`,
  `Papers.arxiv_2405_07183.CytVec`: subsystem Euclidean state spaces.
* `Papers.arxiv_2405_07183.pkDrift`, `Papers.arxiv_2405_07183.singlePkInputCLM`,
  `Papers.arxiv_2405_07183.delayPkInputCLM`, `Papers.arxiv_2405_07183.existsUnique_pk_sol`:
  2-compartment pharmacokinetic operators and well-posedness.
* `Papers.arxiv_2405_07183.sibRHS`, `Papers.arxiv_2405_07183.sibClampedRHS`,
  `Papers.arxiv_2405_07183.existsUnique_sib_sol`,
  `Papers.arxiv_2405_07183.norm_sibClampedRHS_param_sub_le`:
  3-compartment Schwann-cell and bacterial subsystem well-posedness and parameter stability.

## Source correspondence

Read against `main.tex` (`arXiv:2405.07183v1`):

* Section 2.1 (`\label{sec2equ1}`–`\label{sec2equ2}`) & Section 5.1
  (`\label{sec5equ1}`–`\label{sec5equ2}`): `pkDrift`, `singlePkInputCLM`, `delayPkInputCLM`,
  `existsUnique_pk_sol`.
* Section 2.1 (`\label{sec2equ3}`–`\label{sec2equ5}`) & Section 5.1
  (`\label{sec5equ3}`–`\label{sec5equ5}`): `sibRHS`, `existsUnique_sib_sol`.

## Formalization Notes

None in this module.
-/

@[expose] public section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2405_07183

/-! ### 1. Scalar Positivity, Clamping Helpers, and Pasting Continuity -/

private lemma nonneg_of_eq_add_intervalIntegral {T y₀ : ℝ} (hT : 0 ≤ T)
    {y v : ℝ → ℝ} (hy : ContinuousOn y (Icc 0 T)) (hv : IntegrableOn v (Icc 0 T))
    (hsol : ∀ t ∈ Icc 0 T, y t = y₀ + ∫ s in (0 : ℝ)..t, v s)
    (hy₀ : 0 ≤ y₀)
    (hpos : ∀ᵐ s ∂volume.restrict (Icc 0 T), y s < 0 → 0 ≤ v s) :
    ∀ t ∈ Icc 0 T, 0 ≤ y t := by
  intro t ht
  by_contra hlt
  push Not at hlt
  have hy0 : y 0 = y₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hsol 0 (left_mem_Icc.mpr hT)
  let S : Set ℝ := {s ∈ Icc 0 t | 0 ≤ y s}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht.1⟩, hy0 ▸ hy₀⟩
  have hSbdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  set a : ℝ := sSup S
  have ha_Icc : a ∈ Icc 0 t :=
    ⟨le_csSup hSbdd h0S, csSup_le ⟨0, h0S⟩ fun _ hs ↦ hs.1.2⟩
  have ha_IT : a ∈ Icc 0 T := ⟨ha_Icc.1, ha_Icc.2.trans ht.2⟩
  have hya_nonneg : 0 ≤ y a := by
    by_contra hya
    push Not at hya
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.continuousWithinAt_iff.mp (hy a ha_IT) (-y a / 2) (by linarith)
    obtain ⟨s, hsS, hsa⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ (sub_lt_self a hδ_pos)
    have hs_le : s ≤ a := le_csSup hSbdd hsS
    have hs_IT : s ∈ Icc 0 T := ⟨hsS.1.1, hsS.1.2.trans ht.2⟩
    have hdist_s : dist s a < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs_le)]
      linarith
    have hdist_y : dist (y s) (y a) < -y a / 2 := hδ hs_IT hdist_s
    rw [Real.dist_eq] at hdist_y
    linarith [le_abs_self (y s - y a), hsS.2]
  have hneg_Ioc : ∀ s ∈ Ioc a t, y s < 0 := fun s hs ↦ by
    by_contra hnn
    push Not at hnn
    exact hs.1.not_ge (le_csSup hSbdd ⟨⟨ha_Icc.1.trans hs.1.le, hs.2⟩, hnn⟩)
  have hi_0a : IntervalIntegrable v volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha_IT.1).mpr
      (hv.mono_set (Icc_subset_Icc_right ha_IT.2))
  have hi_at : IntervalIntegrable v volume a t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha_Icc.2).mpr
      (hv.mono_set (Icc_subset_Icc ha_IT.1 ht.2))
  have hdiff : y t - y a = ∫ s in a..t, v s := by
    rw [hsol t ht, hsol a ha_IT, ← intervalIntegral.integral_add_adjacent_intervals hi_0a hi_at]
    ring
  have hint_nn : 0 ≤ ∫ s in a..t, v s := by
    rw [intervalIntegral.integral_of_le ha_Icc.2]
    refine setIntegral_nonneg_of_ae_restrict ?_
    have hsub_Ioc : Ioc a t ⊆ Icc 0 T := fun s hs ↦ ⟨ha_Icc.1.trans hs.1.le, hs.2.trans ht.2⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Ioc hpos,
      ae_restrict_mem measurableSet_Ioc] with s hs hsmem
    exact hs (hneg_Ioc s hsmem)
  linarith

/-- Scalar clamping of `u` onto `[0, R]` via `min (max u 0) R`. -/
def clampPos (R u : ℝ) : ℝ := min (max u 0) R

/-- Symmetric scalar clamping of `u` onto `[-R, R]` via `min (max u (-R)) R`. -/
def clampSym (R u : ℝ) : ℝ := min (max u (-R)) R

private lemma clampPos_nonneg {R : ℝ} (hR : 0 ≤ R) (u : ℝ) : 0 ≤ clampPos R u :=
  le_min (le_max_right _ _) hR

private lemma clampPos_le {R : ℝ} (u : ℝ) : clampPos R u ≤ R :=
  min_le_right _ _

private lemma clampPos_of_nonpos {R u : ℝ} (hR : 0 ≤ R) (hu : u ≤ 0) : clampPos R u = 0 := by
  simp only [clampPos, max_eq_right hu, min_eq_left hR]

private lemma clampPos_eq_self {R u : ℝ} (hu0 : 0 ≤ u) (huR : u ≤ R) : clampPos R u = u := by
  simp only [clampPos, max_eq_left hu0, min_eq_left huR]

private lemma clampSym_nonpos {R u : ℝ} (hR : 0 ≤ R) (hu : u ≤ 0) : clampSym R u ≤ 0 := by
  have hmax : max u (-R) ≤ 0 := max_le hu (by linarith)
  exact (min_le_left _ _).trans hmax

private lemma clampSym_nonneg {R u : ℝ} (hR : 0 ≤ R) (hu : 0 ≤ u) : 0 ≤ clampSym R u :=
  le_min (hu.trans (le_max_left _ _)) hR

private lemma clampSym_eq_self {R u : ℝ} (huL : -R ≤ u) (huR : u ≤ R) : clampSym R u = u := by
  simp only [clampSym, max_eq_left huL, min_eq_left huR]

private lemma abs_clampSym_le {R : ℝ} (hR : 0 ≤ R) (u : ℝ) : |clampSym R u| ≤ R := by
  rw [abs_le]
  exact ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩

private lemma abs_clampPos_sub_le (R x y : ℝ) : |clampPos R x - clampPos R y| ≤ |x - y| := by
  simpa only [clampPos, NNReal.coe_one, one_mul, Real.dist_eq, id_eq] using
    ((LipschitzWith.id.max_const 0).min_const R).dist_le_mul x y

private lemma abs_clampSym_sub_le (R x y : ℝ) : |clampSym R x - clampSym R y| ≤ |x - y| := by
  simpa only [clampSym, NNReal.coe_one, one_mul, Real.dist_eq, id_eq] using
    ((LipschitzWith.id.max_const (-R)).min_const R).dist_le_mul x y

/-- Coordinate bound `|v i| ≤ ‖v‖` on `EuclideanSpace ℝ (Fin n)`. -/
theorem abs_ofLp_le_norm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |v.ofLp i| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i

/-- Coordinate difference bound `|x i - y i| ≤ ‖x - y‖` on `EuclideanSpace ℝ (Fin n)`. -/
theorem abs_sub_ofLp_le_norm {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x.ofLp i - y.ofLp i| ≤ ‖x - y‖ :=
  abs_ofLp_le_norm (x - y) i

/-- $\ell^1$-upper bound on the Euclidean $L^2$-norm of a tuple `Fin n → ℝ`. -/
theorem norm_symm_le_sum {n : ℕ} (f : Fin n → ℝ) :
    ‖(WithLp.equiv 2 (Fin n → ℝ)).symm f‖ ≤ ∑ i : Fin n, |f i| := by
  rw [PiLp.norm_eq_of_L2]
  have hsum_nn : 0 ≤ ∑ i : Fin n, |f i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  have hsq : ∑ i : Fin n, ‖f i‖ ^ 2 ≤ (∑ i : Fin n, |f i|) ^ 2 := by
    calc ∑ i : Fin n, ‖f i‖ ^ 2
        ≤ ∑ i : Fin n, |f i| * (∑ j : Fin n, |f j|) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Real.norm_eq_abs, sq]
          exact mul_le_mul_of_nonneg_left
            (Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j)) (Finset.mem_univ i))
            (abs_nonneg _)
      _ = (∑ i : Fin n, |f i|) ^ 2 := by rw [← Finset.sum_mul, sq]
  exact Real.sqrt_le_iff.mpr ⟨hsum_nn, hsq⟩

private lemma abs_mul_sub_mul_le (a₁ b₁ a₂ b₂ : ℝ) {A B : ℝ}
    (hA : |a₁| ≤ A) (hB : |b₂| ≤ B) :
    |a₁ * b₁ - a₂ * b₂| ≤ A * |b₁ - b₂| + B * |a₁ - a₂| := by
  have hid : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by ring
  rw [hid]
  calc |a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂|
      ≤ |a₁| * |b₁ - b₂| + |a₁ - a₂| * |b₂| := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
    _ ≤ A * |b₁ - b₂| + |a₁ - a₂| * B := by gcongr
    _ = A * |b₁ - b₂| + B * |a₁ - a₂| := by ring

/-- Continuous linear coordinate projection `v ↦ v.ofLp i` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def euclidCoordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ v.ofLp i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem euclidCoordCLM_apply {n : ℕ} (i : Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    euclidCoordCLM i v = v.ofLp i := by rfl

/-- Coordinate integrability of a Bochner-integrable `EuclideanSpace ℝ (Fin n)` function. -/
theorem integrableOn_ofLp {n : ℕ} {s : Set ℝ} {g : ℝ → EuclideanSpace ℝ (Fin n)}
    (hg : IntegrableOn g s) (i : Fin n) :
    IntegrableOn (fun t ↦ (g t).ofLp i) s :=
  (euclidCoordCLM i).integrableOn_comp hg

/-- `AEStronglyMeasurable` criterion for `(WithLp.equiv 2 (Fin n → ℝ)).symm ∘ F`. -/
theorem aestronglyMeasurable_symm {n : ℕ} {μ : Measure ℝ} {F : ℝ → Fin n → ℝ}
    (hF : ∀ j : Fin n, AEStronglyMeasurable (fun t ↦ F t j) μ) :
    AEStronglyMeasurable (fun t ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm (F t)) μ := by
  have heq : (fun t ↦ (WithLp.equiv 2 (Fin n → ℝ)).symm (F t)) =
      fun t ↦ ∑ j : Fin n, F t j • EuclideanSpace.single j (1 : ℝ) := by
    ext t k
    simp [EuclideanSpace.single, Pi.single_apply]
  rw [heq]
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
    (hF j).smul_const (EuclideanSpace.single j (1 : ℝ))

private lemma coord_eq_add_intervalIntegral {n : ℕ} {T : ℝ}
    {y g : ℝ → EuclideanSpace ℝ (Fin n)} {y₀ : EuclideanSpace ℝ (Fin n)}
    (hg : IntegrableOn g (Icc 0 T))
    (hsol : ∀ t ∈ Icc 0 T, y t = y₀ + ∫ s in (0 : ℝ)..t, g s) (i : Fin n) :
    ∀ t ∈ Icc 0 T, (y t).ofLp i = y₀.ofLp i + ∫ s in (0 : ℝ)..t, (g s).ofLp i := by
  intro t ht
  have hg_i : IntervalIntegrable g volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hg.mono_set (Icc_subset_Icc_right ht.2))
  have h := congrArg (euclidCoordCLM i) (hsol t ht)
  rw [map_add, ← (euclidCoordCLM i).intervalIntegral_comp_comm hg_i] at h
  exact h

/-- Pasting two continuous real functions across `0` produces a function continuous on
`Icc (-Δ) T`. -/
theorem continuousOn_paste_zero {Δ T : ℝ} {φ g : ℝ → ℝ}
    (hφ : ContinuousOn φ (Icc (-Δ) 0)) (hg : ContinuousOn g (Icc 0 T)) (h0 : φ 0 = g 0) :
    ContinuousOn (fun r ↦ if r < 0 then φ r else g r) (Icc (-Δ) T) := by
  intro r hr
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · have hmem : r ∈ Icc (-Δ) 0 := ⟨hr.1, hlt.le⟩
    have hev : (fun s ↦ if s < 0 then φ s else g s) =ᶠ[𝓝[Icc (-Δ) T] r] φ := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s (hs : s < 0)
      simp [hs]
    exact ((hφ r hmem).mono_of_mem_nhdsWithin (by
      rw [mem_nhdsWithin]
      refine ⟨Iio 0, isOpen_Iio, hlt, fun s hs ↦ ⟨hs.2.1, hs.1.le⟩⟩)).congr_of_eventuallyEq
      hev (by simp [hlt])
  · rw [ContinuousWithinAt]
    simp only [lt_irrefl, ↓reduceIte]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hφ0 : ContinuousWithinAt φ (Icc (-Δ) 0) 0 := by
      rcases le_or_gt (-Δ) 0 with hΔ | hΔ
      · exact hφ 0 ⟨hΔ, le_rfl⟩
      · exact Metric.continuousWithinAt_iff.mpr fun _ _ ↦
          ⟨1, zero_lt_one, fun _ hx _ ↦ False.elim (not_le.mpr hΔ (hx.1.trans hx.2))⟩
    have hg0 : ContinuousWithinAt g (Icc 0 T) 0 := by
      rcases le_or_gt 0 T with hT | hT
      · exact hg 0 ⟨le_rfl, hT⟩
      · exact Metric.continuousWithinAt_iff.mpr fun _ _ ↦
          ⟨1, zero_lt_one, fun _ hx _ ↦ False.elim (not_le.mpr hT (hx.1.trans hx.2))⟩
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp hφ0 ε hε
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp hg0 ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun s hs hdist ↦ ?_⟩
    split_ifs with hs0
    · rw [← h0]
      exact hδ₁ ⟨hs.1, hs0.le⟩ (hdist.trans_le (min_le_left _ _))
    · exact hδ₂ ⟨not_lt.mp hs0, hs.2⟩ (hdist.trans_le (min_le_right _ _))
  · have hmem : r ∈ Icc 0 T := ⟨hgt.le, hr.2⟩
    have hev : (fun s ↦ if s < 0 then φ s else g s) =ᶠ[𝓝[Icc (-Δ) T] r] g := by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s (hs : 0 < s)
      simp [not_lt.mpr hs.le]
    exact ((hg r hmem).mono_of_mem_nhdsWithin (by
      rw [mem_nhdsWithin]
      refine ⟨Ioi 0, isOpen_Ioi, hgt, fun s hs ↦ ⟨hs.1.le, hs.2.2⟩⟩)).congr_of_eventuallyEq
      hev (by simp [not_lt.mpr hgt.le])

/-! ### 2. Subsystem 1: Two-Compartment Drug Pharmacokinetics $(c_1, c_2)$ -/

/-- Pharmacokinetic 2-compartment state space $(c_1, c_2) \in \mathbb{R}^2$. -/
abbrev PkVec : Type := EuclideanSpace ℝ (Fin 2)

/-- Cellular-bacterial 3-compartment state space $(S, I, B) \in \mathbb{R}^3$. -/
abbrev SibVec : Type := EuclideanSpace ℝ (Fin 3)

/-- Cytokine 6-compartment state space
$(I_\gamma, T_\alpha, I_{10}, I_{12}, I_{15}, I_{17}) \in \mathbb{R}^6$. -/
abbrev CytVec : Type := EuclideanSpace ℝ (Fin 6)

/-- Drift operator of the 2-compartment pharmacokinetic subsystem. -/
noncomputable def pkDrift (K : LepraReactionKinetics) (z : PkVec) : PkVec :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![-(K.k12 + K.k1) * z.ofLp 0, K.k12 * (K.vPlasma / K.vAction) * z.ofLp 0 - K.k2 * z.ofLp 1]

theorem pkDrift_def (K : LepraReactionKinetics) (z : PkVec) :
    pkDrift K z =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        ![-(K.k12 + K.k1) * z.ofLp 0,
          K.k12 * (K.vPlasma / K.vAction) * z.ofLp 0 - K.k2 * z.ofLp 1] := by rfl

/-- Drug input continuous linear map $u \mapsto (\sum_i u_i / V_1, 0)$ for single-dosage
controls. -/
noncomputable def singlePkInputCLM (K : LepraReactionKinetics) : SingleControlVec →L[ℝ] PkVec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        ![(u.ofLp 0 + u.ofLp 1 + u.ofLp 2) / K.vPlasma, 0]
      map_add' := fun u v ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp
      map_smul' := fun c u ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp }

@[simp]
theorem singlePkInputCLM_apply_zero (K : LepraReactionKinetics) (u : SingleControlVec) :
    (singlePkInputCLM K u).ofLp 0 = (u.ofLp 0 + u.ofLp 1 + u.ofLp 2) / K.vPlasma := by rfl

@[simp]
theorem singlePkInputCLM_apply_one (K : LepraReactionKinetics) (u : SingleControlVec) :
    (singlePkInputCLM K u).ofLp 1 = 0 := by rfl

/-- Drug input continuous linear map $w \mapsto (\sum_{j=0}^5 w_j / V_1, 0)$ for effective 6-drug
vectors. -/
noncomputable def delayPkInputCLM (K : LepraReactionKinetics) : DelayControlVec →L[ℝ] PkVec :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        ![((w.ofLp 0 + w.ofLp 1 + w.ofLp 2) + (w.ofLp 3 + w.ofLp 4 + w.ofLp 5)) / K.vPlasma, 0]
      map_add' := fun u v ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp
      map_smul' := fun c u ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp }

@[simp]
theorem delayPkInputCLM_apply_zero (K : LepraReactionKinetics) (w : DelayControlVec) :
    (delayPkInputCLM K w).ofLp 0 =
      ((w.ofLp 0 + w.ofLp 1 + w.ofLp 2) + (w.ofLp 3 + w.ofLp 4 + w.ofLp 5)) / K.vPlasma := by rfl

@[simp]
theorem delayPkInputCLM_apply_one (K : LepraReactionKinetics) (w : DelayControlVec) :
    (delayPkInputCLM K w).ofLp 1 = 0 := by rfl

/-- Global Lipschitz continuity of `pkDrift K`. -/
theorem lipschitzWith_pkDrift (K : LepraReactionKinetics) :
    ∃ L : ℝ≥0, LipschitzWith L (pkDrift K) := by
  set a12 : ℝ := K.k12 * (K.vPlasma / K.vAction)
  set C : ℝ := |K.k12 + K.k1| + |a12| + |K.k2|
  have hC : 0 ≤ C := by positivity
  refine ⟨⟨C, hC⟩, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : pkDrift K x - pkDrift K y =
      (WithLp.equiv 2 (Fin 2 → ℝ)).symm
        ![-(K.k12 + K.k1) * (x.ofLp 0 - y.ofLp 0),
          a12 * (x.ofLp 0 - y.ofLp 0) - K.k2 * (x.ofLp 1 - y.ofLp 1)] := by
    ext i; fin_cases i <;> simp [pkDrift, a12] <;> ring
  rw [hsub]
  calc ‖(WithLp.equiv 2 (Fin 2 → ℝ)).symm _‖
      ≤ ∑ i : Fin 2, |![-(K.k12 + K.k1) * (x.ofLp 0 - y.ofLp 0),
          a12 * (x.ofLp 0 - y.ofLp 0) - K.k2 * (x.ofLp 1 - y.ofLp 1)] i| := norm_symm_le_sum _
    _ = |-(K.k12 + K.k1) * (x.ofLp 0 - y.ofLp 0)| +
          |a12 * (x.ofLp 0 - y.ofLp 0) - K.k2 * (x.ofLp 1 - y.ofLp 1)| := Fin.sum_univ_two _
    _ ≤ |K.k12 + K.k1| * |x.ofLp 0 - y.ofLp 0| +
          (|a12| * |x.ofLp 0 - y.ofLp 0| + |K.k2| * |x.ofLp 1 - y.ofLp 1|) := by
        gcongr
        · rw [abs_mul, abs_neg]
        · exact (abs_sub _ _).trans (add_le_add (by rw [abs_mul]) (by rw [abs_mul]))
    _ ≤ C * ‖x - y‖ := by
        have h0 : |x.ofLp 0 - y.ofLp 0| ≤ ‖x - y‖ := abs_sub_ofLp_le_norm x y 0
        have h1 : |x.ofLp 1 - y.ofLp 1| ≤ ‖x - y‖ := abs_sub_ofLp_le_norm x y 1
        dsimp only [C]
        nlinarith [abs_nonneg (K.k12 + K.k1), abs_nonneg a12, abs_nonneg K.k2]

/-- Global existence, uniqueness, nonnegativity, and explicit upper bounds for the 2-compartment
pharmacokinetic ODE driven by any bounded nonnegative measurable drug administration rate
`drugSum`. -/
theorem existsUnique_pk_sol {K : LepraReactionKinetics} (hK : NonnegKinetics K)
    {T M_in : ℝ} (hT : 0 ≤ T) (hM_in : 0 ≤ M_in)
    {drugSum : ℝ → ℝ} (hmeas : AEStronglyMeasurable drugSum (volume.restrict (Icc 0 T)))
    (hbdd : ∀ t ∈ Icc 0 T, 0 ≤ drugSum t ∧ drugSum t ≤ M_in)
    {z₀ : PkVec} (hz₀0 : 0 ≤ z₀.ofLp 0) (hz₀1 : 0 ≤ z₀.ofLp 1) :
    let mC1 := z₀.ofLp 0 + (M_in / K.vPlasma) * T
    let mC2 := z₀.ofLp 1 + K.k12 * (K.vPlasma / K.vAction) * mC1 * T
    let fPk : ℝ → PkVec → PkVec := fun t z ↦
      pkDrift K z + (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![drugSum t / K.vPlasma, 0]
    ∃ z : ℝ → PkVec,
      AbsolutelyContinuousOnInterval z 0 T ∧
      (∀ t ∈ Icc 0 T, z t = z₀ + ∫ s in (0 : ℝ)..t, fPk s (z s)) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ (z t).ofLp 0 ∧ (z t).ofLp 0 ≤ mC1 ∧
        0 ≤ (z t).ofLp 1 ∧ (z t).ofLp 1 ≤ mC2) ∧
      ∀ w : ℝ → PkVec, ContinuousOn w (Icc 0 T) →
        (∀ t ∈ Icc 0 T, w t = z₀ + ∫ s in (0 : ℝ)..t, fPk s (w s)) →
        EqOn w z (Icc 0 T) := by
  intro mC1 mC2 fPk
  rcases (nonnegKinetics_iff K).mp hK with
    ⟨hV1, hV2, hk12, hk1, hk2, -⟩
  obtain ⟨L_pk, hL_pk⟩ := lipschitzWith_pkDrift K
  let e1 : PkVec := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  have hf_eq : ∀ t z, fPk t z = pkDrift K z + (drugSum t / K.vPlasma) • e1 := by
    intro t z; ext i; fin_cases i <;> simp [fPk, e1]
  have hCara : ODE.IsCaratheodoryLipschitzOn fPk 0 T (fun _ ↦ (L_pk : ℝ)) := by
    refine ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ L_pk.2, fun z ↦ ?_, ?_, ?_⟩
    · have hm_in : AEStronglyMeasurable (fun t ↦ (drugSum t / K.vPlasma) • e1)
          (volume.restrict (Icc 0 T)) := by
        simpa only [div_eq_mul_inv] using (hmeas.mul_const K.vPlasma⁻¹).smul_const e1
      exact (aestronglyMeasurable_const.add hm_in).congr
        (Eventually.of_forall fun t ↦ (hf_eq t z).symm)
    · have hm_in : AEStronglyMeasurable (fun t ↦ (drugSum t / K.vPlasma) • e1)
          (volume.restrict (Icc 0 T)) := by
        simpa only [div_eq_mul_inv] using (hmeas.mul_const K.vPlasma⁻¹).smul_const e1
      have hm0 : AEStronglyMeasurable (fun t ↦ fPk t 0) (volume.restrict (Icc 0 T)) :=
        (aestronglyMeasurable_const.add hm_in).congr
          (Eventually.of_forall fun t ↦ (hf_eq t 0).symm)
      have hz0 : pkDrift K 0 = 0 := by ext i; fin_cases i <;> simp [pkDrift]
      refine (integrableOn_const (C := (M_in / K.vPlasma) * ‖e1‖)
        (hs := measure_Icc_lt_top.ne)).mono' hm0 ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [hf_eq, hz0, zero_add, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (hbdd t ht).1 hV1.le)]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hbdd t ht).2 hV1.le)
        (norm_nonneg _)
    · refine Eventually.of_forall fun t x y ↦ ?_
      have hdiff : fPk t x - fPk t y = pkDrift K x - pkDrift K y := by
        rw [hf_eq, hf_eq]; abel
      rw [hdiff]
      simpa only [dist_eq_norm] using hL_pk.dist_le_mul x y
  let z := hCara.forwardSol z₀
  have hz_cont : ContinuousOn z (Icc 0 T) := hCara.continuousOn_forwardSol z₀
  have hz_ac : AbsolutelyContinuousOnInterval z 0 T :=
    hCara.absolutelyContinuousOnInterval_forwardSol z₀
  have hz_sol : ∀ t ∈ Icc 0 T, z t = z₀ + ∫ s in (0 : ℝ)..t, fPk s (z s) :=
    hCara.forwardSol_eq_add_intervalIntegral z₀
  have hint_f : IntegrableOn (fun s ↦ fPk s (z s)) (Icc 0 T) := hCara.integrableOn_comp hz_cont
  have hz0_sol := coord_eq_add_intervalIntegral hint_f hz_sol 0
  have hz1_sol := coord_eq_add_intervalIntegral hint_f hz_sol 1
  have hv0_int : IntegrableOn (fun s ↦ (fPk s (z s)).ofLp 0) (Icc 0 T) :=
    integrableOn_ofLp hint_f 0
  have hv1_int : IntegrableOn (fun s ↦ (fPk s (z s)).ofLp 1) (Icc 0 T) :=
    integrableOn_ofLp hint_f 1
  have hc1_nn : ∀ t ∈ Icc 0 T, 0 ≤ (z t).ofLp 0 := by
    refine nonneg_of_eq_add_intervalIntegral hT
      ((PiLp.continuous_apply 2 _ 0).comp_continuousOn hz_cont) hv0_int hz0_sol hz₀0 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs hneg
    change 0 ≤ -(K.k12 + K.k1) * (z s).ofLp 0 + drugSum s / K.vPlasma
    have h1 : 0 ≤ drugSum s / K.vPlasma := div_nonneg (hbdd s hs).1 hV1.le
    nlinarith
  have hc2_nn : ∀ t ∈ Icc 0 T, 0 ≤ (z t).ofLp 1 := by
    refine nonneg_of_eq_add_intervalIntegral hT
      ((PiLp.continuous_apply 2 _ 1).comp_continuousOn hz_cont) hv1_int hz1_sol hz₀1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs hneg
    change 0 ≤ K.k12 * (K.vPlasma / K.vAction) * (z s).ofLp 0 - K.k2 * (z s).ofLp 1 + 0
    have hprod : 0 ≤ K.k12 * (K.vPlasma / K.vAction) * (z s).ofLp 0 :=
      mul_nonneg (mul_nonneg hk12 (div_nonneg hV1.le hV2.le)) (hc1_nn s hs)
    nlinarith
  have hc1_ub : ∀ t ∈ Icc 0 T, (z t).ofLp 0 ≤ mC1 := fun t ht ↦ by
    rw [hz0_sol t ht]
    have hi_v0 : IntervalIntegrable (fun s ↦ (fPk s (z s)).ofLp 0) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hv0_int.mono_set (Icc_subset_Icc_right ht.2))
    have hle_int : (∫ s in (0 : ℝ)..t, (fPk s (z s)).ofLp 0) ≤
        ∫ _ in (0 : ℝ)..t, (M_in / K.vPlasma) := by
      refine intervalIntegral.integral_mono_on ht.1 hi_v0 intervalIntegrable_const fun s hs ↦ ?_
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      change -(K.k12 + K.k1) * (z s).ofLp 0 + drugSum s / K.vPlasma ≤ M_in / K.vPlasma
      have h1 : drugSum s / K.vPlasma ≤ M_in / K.vPlasma :=
        div_le_div_of_nonneg_right (hbdd s hsT).2 hV1.le
      nlinarith [hc1_nn s hsT]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle_int
    have ht_mul : t * (M_in / K.vPlasma) ≤ (M_in / K.vPlasma) * T := by
      nlinarith [div_nonneg hM_in hV1.le, ht.2]
    dsimp only [mC1]
    linarith
  have hc2_ub : ∀ t ∈ Icc 0 T, (z t).ofLp 1 ≤ mC2 := fun t ht ↦ by
    rw [hz1_sol t ht]
    have hi_v1 : IntervalIntegrable (fun s ↦ (fPk s (z s)).ofLp 1) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hv1_int.mono_set (Icc_subset_Icc_right ht.2))
    set rate2 : ℝ := K.k12 * (K.vPlasma / K.vAction) * mC1
    have hrate2_nn : 0 ≤ rate2 := by
      have hmC1_nn : 0 ≤ mC1 := by dsimp only [mC1]; positivity
      dsimp only [rate2]; positivity
    have hle_int : (∫ s in (0 : ℝ)..t, (fPk s (z s)).ofLp 1) ≤ ∫ _ in (0 : ℝ)..t, rate2 := by
      refine intervalIntegral.integral_mono_on ht.1 hi_v1 intervalIntegrable_const fun s hs ↦ ?_
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      change K.k12 * (K.vPlasma / K.vAction) * (z s).ofLp 0 - K.k2 * (z s).ofLp 1 + 0 ≤ rate2
      have h1 : K.k12 * (K.vPlasma / K.vAction) * (z s).ofLp 0 ≤ rate2 :=
        mul_le_mul_of_nonneg_left (hc1_ub s hsT) (mul_nonneg hk12 (div_nonneg hV1.le hV2.le))
      nlinarith [hc2_nn s hsT]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle_int
    dsimp only [mC2]
    nlinarith [ht.2]
  exact ⟨z, hz_ac, hz_sol,
    fun t ht ↦ ⟨hc1_nn t ht, hc1_ub t ht, hc2_nn t ht, hc2_ub t ht⟩,
    fun w hw_cont hw_sol ↦ hCara.eqOn_forwardSol_of_eq_add_intervalIntegral hw_cont hw_sol⟩

/-! ### 3. Subsystem 2: Three-Compartment Cellular-Bacterial Dynamics $(S, I, B)$ -/

/-- Three-compartment Schwann-cell and bacterial velocity field $(S', I', B')$. -/
noncomputable def sibRHS (K : LepraReactionKinetics) (c1Tox c2 : ℝ) (w : SibVec) : SibVec :=
  let s := w.ofLp 0
  let i := w.ofLp 1
  let b := w.ofLp 2
  let eff := thresholdExcess c2 K.cMin
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![
    K.omega - K.beta * s * b - K.gamma * s - K.mu1 * s - K.totalToxicity * c1Tox * s,
    K.beta * s * b - K.delta * i - K.mu1 * i - K.eta * K.totalClearance * eff * i,
    K.alpha * i - K.yClear * b - K.mu2 * b - K.totalClearance * eff * b
  ]

theorem sibRHS_def (K : LepraReactionKinetics) (c1Tox c2 : ℝ) (w : SibVec) :
    sibRHS K c1Tox c2 w =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![
        K.omega - K.beta * w.ofLp 0 * w.ofLp 2 - K.gamma * w.ofLp 0 - K.mu1 * w.ofLp 0 -
          K.totalToxicity * c1Tox * w.ofLp 0,
        K.beta * w.ofLp 0 * w.ofLp 2 - K.delta * w.ofLp 1 - K.mu1 * w.ofLp 1 -
          K.eta * K.totalClearance * thresholdExcess c2 K.cMin * w.ofLp 1,
        K.alpha * w.ofLp 1 - K.yClear * w.ofLp 2 - K.mu2 * w.ofLp 2 -
          K.totalClearance * thresholdExcess c2 K.cMin * w.ofLp 2
      ] := by rfl

/-- Clamped auxiliary velocity field on `SibVec` agreeing with `sibRHS` on $[0, R]^3$. -/
noncomputable def sibClampedRHS (K : LepraReactionKinetics) (R c1Tox c2 : ℝ)
    (w : SibVec) : SibVec :=
  let sP := clampPos R (w.ofLp 0)
  let iP := clampPos R (w.ofLp 1)
  let bP := clampPos R (w.ofLp 2)
  let sS := clampSym R (w.ofLp 0)
  let iS := clampSym R (w.ofLp 1)
  let bS := clampSym R (w.ofLp 2)
  let eff := thresholdExcess c2 K.cMin
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![
    K.omega - K.beta * sP * bP - (K.gamma + K.mu1 + K.totalToxicity * c1Tox) * sS,
    K.beta * sP * bP - (K.delta + K.mu1 + K.eta * K.totalClearance * eff) * iS,
    K.alpha * iP - (K.yClear + K.mu2 + K.totalClearance * eff) * bS
  ]

theorem sibClampedRHS_eq_sibRHS {K : LepraReactionKinetics} {R c1Tox c2 : ℝ} {w : SibVec}
    (hw0 : w.ofLp 0 ∈ Icc 0 R) (hw1 : w.ofLp 1 ∈ Icc 0 R) (hw2 : w.ofLp 2 ∈ Icc 0 R) :
    sibClampedRHS K R c1Tox c2 w = sibRHS K c1Tox c2 w := by
  have hsP : clampPos R (w.ofLp 0) = w.ofLp 0 := clampPos_eq_self hw0.1 hw0.2
  have hiP : clampPos R (w.ofLp 1) = w.ofLp 1 := clampPos_eq_self hw1.1 hw1.2
  have hbP : clampPos R (w.ofLp 2) = w.ofLp 2 := clampPos_eq_self hw2.1 hw2.2
  have hsS : clampSym R (w.ofLp 0) = w.ofLp 0 :=
    clampSym_eq_self (by linarith [hw0.1, hw0.2]) hw0.2
  have hiS : clampSym R (w.ofLp 1) = w.ofLp 1 :=
    clampSym_eq_self (by linarith [hw1.1, hw1.2]) hw1.2
  have hbS : clampSym R (w.ofLp 2) = w.ofLp 2 :=
    clampSym_eq_self (by linarith [hw2.1, hw2.2]) hw2.2
  ext j
  fin_cases j <;> simp only [sibClampedRHS, sibRHS, hsP, hiP, hbP, hsS, hiS, hbS] <;>
    simp <;> ring

/-- Sensitivity of `sibClampedRHS` with respect to driving inputs `(c1Tox, c2)`. -/
theorem norm_sibClampedRHS_param_sub_le {K : LepraReactionKinetics} (hK : NonnegKinetics K)
    {R : ℝ} (hR : 0 ≤ R) (tox₁ c2₁ tox₂ c2₂ : ℝ) (w : SibVec) :
    ‖sibClampedRHS K R tox₁ c2₁ w - sibClampedRHS K R tox₂ c2₂ w‖ ≤
      K.totalToxicity * R * |tox₁ - tox₂| +
        (K.eta + 1) * K.totalClearance * R * |c2₁ - c2₂| := by
  have hToxK : 0 ≤ K.totalToxicity := hK.totalToxicity_nonneg
  have hClrK : 0 ≤ K.totalClearance := hK.totalClearance_nonneg
  rcases (nonnegKinetics_iff K).mp hK with
    ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hη, -⟩
  have heff : |thresholdExcess c2₁ K.cMin - thresholdExcess c2₂ K.cMin| ≤ |c2₁ - c2₂| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (lipschitzWith_thresholdExcess K.cMin).dist_le_mul c2₁ c2₂
  have hsub_eq : sibClampedRHS K R tox₁ c2₁ w - sibClampedRHS K R tox₂ c2₂ w =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun j ↦
        (sibClampedRHS K R tox₁ c2₁ w).ofLp j -
          (sibClampedRHS K R tox₂ c2₂ w).ofLp j := by ext j; rfl
  rw [hsub_eq]
  refine (norm_symm_le_sum _).trans ?_
  rw [Fin.sum_univ_three]
  have hs0 : |clampSym R (w.ofLp 0)| ≤ R := abs_clampSym_le hR _
  have hs1 : |clampSym R (w.ofLp 1)| ≤ R := abs_clampSym_le hR _
  have hs2 : |clampSym R (w.ofLp 2)| ≤ R := abs_clampSym_le hR _
  have hj0 : |(sibClampedRHS K R tox₁ c2₁ w).ofLp 0 -
      (sibClampedRHS K R tox₂ c2₂ w).ofLp 0| ≤ K.totalToxicity * R * |tox₁ - tox₂| := by
    have hid : (sibClampedRHS K R tox₁ c2₁ w).ofLp 0 -
        (sibClampedRHS K R tox₂ c2₂ w).ofLp 0 =
        -(K.totalToxicity * clampSym R (w.ofLp 0) * (tox₁ - tox₂)) := by
      simp only [sibClampedRHS]; simp; ring
    rw [hid, abs_neg, abs_mul, abs_mul, abs_of_nonneg hToxK]
    gcongr
  have hj1 : |(sibClampedRHS K R tox₁ c2₁ w).ofLp 1 -
      (sibClampedRHS K R tox₂ c2₂ w).ofLp 1| ≤
      K.eta * K.totalClearance * R * |c2₁ - c2₂| := by
    have hid : (sibClampedRHS K R tox₁ c2₁ w).ofLp 1 -
        (sibClampedRHS K R tox₂ c2₂ w).ofLp 1 =
        -(K.eta * K.totalClearance * clampSym R (w.ofLp 1) *
          (thresholdExcess c2₁ K.cMin - thresholdExcess c2₂ K.cMin)) := by
      simp only [sibClampedRHS]; simp; ring
    rw [hid, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hη, abs_of_nonneg hClrK]
    gcongr
  have hj2 : |(sibClampedRHS K R tox₁ c2₁ w).ofLp 2 -
      (sibClampedRHS K R tox₂ c2₂ w).ofLp 2| ≤ K.totalClearance * R * |c2₁ - c2₂| := by
    have hid : (sibClampedRHS K R tox₁ c2₁ w).ofLp 2 -
        (sibClampedRHS K R tox₂ c2₂ w).ofLp 2 =
        -(K.totalClearance * clampSym R (w.ofLp 2) *
          (thresholdExcess c2₁ K.cMin - thresholdExcess c2₂ K.cMin)) := by
      simp only [sibClampedRHS]; simp; ring
    rw [hid, abs_neg, abs_mul, abs_mul, abs_of_nonneg hClrK]
    gcongr
  linarith

private lemma norm_sibRHS_sub_le_of_bound {K : LepraReactionKinetics} (hK : NonnegKinetics K)
    {B c1Tox c2 mTox mEff : ℝ}
    (hToxB : |c1Tox| ≤ mTox) (hc2B : thresholdExcess c2 K.cMin ≤ mEff)
    {x y : SibVec} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) :
    ‖sibRHS K c1Tox c2 x - sibRHS K c1Tox c2 y‖ ≤
      (4 * K.beta * B + (K.gamma + K.mu1 + K.totalToxicity * mTox) +
        (K.delta + K.mu1 + K.eta * K.totalClearance * mEff) +
        K.alpha + (K.yClear + K.mu2 + K.totalClearance * mEff)) * ‖x - y‖ := by
  have hToxK : 0 ≤ K.totalToxicity := hK.totalToxicity_nonneg
  have hClrK : 0 ≤ K.totalClearance := hK.totalClearance_nonneg
  rcases (nonnegKinetics_iff K).mp hK with
    ⟨-, -, -, -, -, -, hβ, hγ, hμ1, hδ, -, -, -, hη, -, -, -, hα, hyc, hμ2⟩
  have hbilin : |x.ofLp 0 * x.ofLp 2 - y.ofLp 0 * y.ofLp 2| ≤ 2 * B * ‖x - y‖ := by
    have hB0 : 0 ≤ B := (norm_nonneg x).trans hx
    have h := abs_mul_sub_mul_le (x.ofLp 0) (x.ofLp 2) (y.ofLp 0) (y.ofLp 2)
      ((abs_ofLp_le_norm x 0).trans hx) ((abs_ofLp_le_norm y 2).trans hy)
    linarith [mul_le_mul_of_nonneg_left (abs_sub_ofLp_le_norm x y 0) hB0,
      mul_le_mul_of_nonneg_left (abs_sub_ofLp_le_norm x y 2) hB0]
  have hsub_eq : sibRHS K c1Tox c2 x - sibRHS K c1Tox c2 y =
      (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun j ↦
        (sibRHS K c1Tox c2 x).ofLp j - (sibRHS K c1Tox c2 y).ofLp j := by ext j; rfl
  rw [hsub_eq]
  refine (norm_symm_le_sum _).trans ?_
  rw [Fin.sum_univ_three]
  have heff_nn := thresholdExcess_nonneg c2 K.cMin
  have hmTox0 : 0 ≤ mTox := (abs_nonneg _).trans hToxB
  have hmEff0 : 0 ≤ mEff := heff_nn.trans hc2B
  have hc1_nn : 0 ≤ K.delta + K.mu1 + K.eta * K.totalClearance * thresholdExcess c2 K.cMin := by
    positivity
  have hc2_nn : 0 ≤ K.yClear + K.mu2 + K.totalClearance * thresholdExcess c2 K.cMin := by
    positivity
  have hd0 := abs_sub_ofLp_le_norm x y 0
  have hd1 := abs_sub_ofLp_le_norm x y 1
  have hd2 := abs_sub_ofLp_le_norm x y 2
  have hj0 : |(sibRHS K c1Tox c2 x).ofLp 0 - (sibRHS K c1Tox c2 y).ofLp 0| ≤
      (2 * K.beta * B + (K.gamma + K.mu1 + K.totalToxicity * mTox)) * ‖x - y‖ := by
    have hid : (sibRHS K c1Tox c2 x).ofLp 0 - (sibRHS K c1Tox c2 y).ofLp 0 =
        -(K.beta * (x.ofLp 0 * x.ofLp 2 - y.ofLp 0 * y.ofLp 2)) -
        ((K.gamma + K.mu1) + K.totalToxicity * c1Tox) * (x.ofLp 0 - y.ofLp 0) := by
      simp only [sibRHS]; simp; ring
    rw [hid]
    have hcoef_abs : |(K.gamma + K.mu1) + K.totalToxicity * c1Tox| ≤
        K.gamma + K.mu1 + K.totalToxicity * mTox := by
      calc |(K.gamma + K.mu1) + K.totalToxicity * c1Tox|
          ≤ |K.gamma + K.mu1| + |K.totalToxicity * c1Tox| := abs_add_le _ _
        _ = K.gamma + K.mu1 + K.totalToxicity * |c1Tox| := by
            rw [abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg hToxK]
        _ ≤ K.gamma + K.mu1 + K.totalToxicity * mTox := by gcongr
    calc |-(K.beta * (x.ofLp 0 * x.ofLp 2 - y.ofLp 0 * y.ofLp 2)) -
            ((K.gamma + K.mu1) + K.totalToxicity * c1Tox) * (x.ofLp 0 - y.ofLp 0)|
        ≤ K.beta * |x.ofLp 0 * x.ofLp 2 - y.ofLp 0 * y.ofLp 2| +
            |(K.gamma + K.mu1) + K.totalToxicity * c1Tox| * |x.ofLp 0 - y.ofLp 0| :=
          (abs_sub _ _).trans (by rw [abs_neg, abs_mul, abs_of_nonneg hβ, abs_mul])
      _ ≤ K.beta * (2 * B * ‖x - y‖) +
            (K.gamma + K.mu1 + K.totalToxicity * mTox) * ‖x - y‖ := by gcongr
      _ = (2 * K.beta * B + (K.gamma + K.mu1 + K.totalToxicity * mTox)) * ‖x - y‖ := by ring
  have hj1 : |(sibRHS K c1Tox c2 x).ofLp 1 - (sibRHS K c1Tox c2 y).ofLp 1| ≤
      (2 * K.beta * B + (K.delta + K.mu1 + K.eta * K.totalClearance * mEff)) * ‖x - y‖ := by
    have hid : (sibRHS K c1Tox c2 x).ofLp 1 - (sibRHS K c1Tox c2 y).ofLp 1 =
        K.beta * (x.ofLp 0 * x.ofLp 2 - y.ofLp 0 * y.ofLp 2) -
        (K.delta + K.mu1 + K.eta * K.totalClearance * thresholdExcess c2 K.cMin) *
          (x.ofLp 1 - y.ofLp 1) := by
      simp only [sibRHS]; simp; ring
    rw [hid]
    calc |K.beta * (x.ofLp 0 * x.ofLp 2 - y.ofLp 0 * y.ofLp 2) -
            (K.delta + K.mu1 + K.eta * K.totalClearance * thresholdExcess c2 K.cMin) *
              (x.ofLp 1 - y.ofLp 1)|
        ≤ K.beta * |x.ofLp 0 * x.ofLp 2 - y.ofLp 0 * y.ofLp 2| +
            (K.delta + K.mu1 + K.eta * K.totalClearance * thresholdExcess c2 K.cMin) *
              |x.ofLp 1 - y.ofLp 1| :=
          (abs_sub _ _).trans (by rw [abs_mul, abs_of_nonneg hβ, abs_mul, abs_of_nonneg hc1_nn])
      _ ≤ K.beta * (2 * B * ‖x - y‖) +
            (K.delta + K.mu1 + K.eta * K.totalClearance * mEff) * ‖x - y‖ := by gcongr
      _ = (2 * K.beta * B + (K.delta + K.mu1 + K.eta * K.totalClearance * mEff)) * ‖x - y‖ := by
          ring
  have hj2 : |(sibRHS K c1Tox c2 x).ofLp 2 - (sibRHS K c1Tox c2 y).ofLp 2| ≤
      (K.alpha + (K.yClear + K.mu2 + K.totalClearance * mEff)) * ‖x - y‖ := by
    have hid : (sibRHS K c1Tox c2 x).ofLp 2 - (sibRHS K c1Tox c2 y).ofLp 2 =
        K.alpha * (x.ofLp 1 - y.ofLp 1) -
        (K.yClear + K.mu2 + K.totalClearance * thresholdExcess c2 K.cMin) *
          (x.ofLp 2 - y.ofLp 2) := by
      simp only [sibRHS]; simp; ring
    rw [hid]
    calc |K.alpha * (x.ofLp 1 - y.ofLp 1) -
            (K.yClear + K.mu2 + K.totalClearance * thresholdExcess c2 K.cMin) *
              (x.ofLp 2 - y.ofLp 2)|
        ≤ K.alpha * |x.ofLp 1 - y.ofLp 1| +
            (K.yClear + K.mu2 + K.totalClearance * thresholdExcess c2 K.cMin) *
              |x.ofLp 2 - y.ofLp 2| :=
          (abs_sub _ _).trans (by rw [abs_mul, abs_of_nonneg hα, abs_mul, abs_of_nonneg hc2_nn])
      _ ≤ K.alpha * ‖x - y‖ + (K.yClear + K.mu2 + K.totalClearance * mEff) * ‖x - y‖ := by gcongr
      _ = (K.alpha + (K.yClear + K.mu2 + K.totalClearance * mEff)) * ‖x - y‖ := by ring
  linarith

/-- Carathéodory-Lipschitz property of `sibClampedRHS` on `[0, T]`. -/
theorem isCaratheodoryLipschitzOn_sibClamped {K : LepraReactionKinetics}
    (hK : NonnegKinetics K) {T R mTox mEff : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R)
    (hmTox : 0 ≤ mTox) (hmEff : 0 ≤ mEff)
    {c1Tox c2 : ℝ → ℝ}
    (hTox_m : AEStronglyMeasurable c1Tox (volume.restrict (Icc 0 T)))
    (hc2_m : AEStronglyMeasurable c2 (volume.restrict (Icc 0 T)))
    (hTox_b : ∀ t ∈ Icc 0 T, |c1Tox t| ≤ mTox)
    (hc2_b : ∀ t ∈ Icc 0 T, thresholdExcess (c2 t) K.cMin ≤ mEff) :
    let L_sib : ℝ := 4 * K.beta * R + (K.gamma + K.mu1 + K.totalToxicity * mTox) +
      (K.delta + K.mu1 + K.eta * K.totalClearance * mEff) +
      K.alpha + (K.yClear + K.mu2 + K.totalClearance * mEff)
    ODE.IsCaratheodoryLipschitzOn (fun t w ↦ sibClampedRHS K R (c1Tox t) (c2 t) w)
      0 T (fun _ ↦ L_sib) := by
  intro L_sib
  have hToxK : 0 ≤ K.totalToxicity := hK.totalToxicity_nonneg
  have hClrK : 0 ≤ K.totalClearance := hK.totalClearance_nonneg
  rcases (nonnegKinetics_iff K).mp hK with
    ⟨-, -, -, -, -, hω, hβ, hγ, hμ1, hδ, -, -, -, hη, -, -, -, hα, hy, hμ2⟩
  have hL0 : 0 ≤ L_sib := by dsimp only [L_sib]; positivity
  have heff_m : AEStronglyMeasurable (fun t ↦ thresholdExcess (c2 t) K.cMin)
      (volume.restrict (Icc 0 T)) :=
    (continuous_thresholdExcess K.cMin).comp_aestronglyMeasurable hc2_m
  have hm_all : ∀ w : SibVec,
      AEStronglyMeasurable (fun t ↦ sibClampedRHS K R (c1Tox t) (c2 t) w)
        (volume.restrict (Icc 0 T)) := fun w ↦ by
    refine aestronglyMeasurable_symm fun j ↦ ?_
    fin_cases j
    · change AEStronglyMeasurable (fun t ↦ K.omega - K.beta * clampPos R (w.ofLp 0) *
          clampPos R (w.ofLp 2) - (K.gamma + K.mu1 + K.totalToxicity * c1Tox t) *
          clampSym R (w.ofLp 0)) _
      exact aestronglyMeasurable_const.sub
        ((aestronglyMeasurable_const.add (hTox_m.const_mul K.totalToxicity)).mul_const _)
    · change AEStronglyMeasurable (fun t ↦ K.beta * clampPos R (w.ofLp 0) *
          clampPos R (w.ofLp 2) - (K.delta + K.mu1 + K.eta * K.totalClearance *
          thresholdExcess (c2 t) K.cMin) * clampSym R (w.ofLp 1)) _
      exact aestronglyMeasurable_const.sub
        ((aestronglyMeasurable_const.add
          (heff_m.const_mul (K.eta * K.totalClearance))).mul_const _)
    · change AEStronglyMeasurable (fun t ↦ K.alpha * clampPos R (w.ofLp 1) -
          (K.yClear + K.mu2 + K.totalClearance * thresholdExcess (c2 t) K.cMin) *
          clampSym R (w.ofLp 2)) _
      exact aestronglyMeasurable_const.sub
        ((aestronglyMeasurable_const.add (heff_m.const_mul K.totalClearance)).mul_const _)
  refine ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ hL0, hm_all, ?_, ?_⟩
  · refine (integrableOn_const (C := K.omega) (hs := measure_Icc_lt_top.ne)).mono' (hm_all 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t _
    have h0P : clampPos R 0 = 0 := clampPos_of_nonpos hR le_rfl
    have h0S : clampSym R 0 = 0 := le_antisymm (clampSym_nonpos hR le_rfl)
      (clampSym_nonneg hR le_rfl)
    calc ‖sibClampedRHS K R (c1Tox t) (c2 t) 0‖
        ≤ ∑ j : Fin 3, |(sibClampedRHS K R (c1Tox t) (c2 t) 0).ofLp j| :=
            norm_symm_le_sum _
      _ = |K.omega| + 0 + 0 := by rw [Fin.sum_univ_three]; simp [sibClampedRHS, h0P, h0S]
      _ = K.omega := by rw [add_zero, add_zero, abs_of_nonneg hω]
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht x y
    have hbilin : |clampPos R (x.ofLp 0) * clampPos R (x.ofLp 2) -
        clampPos R (y.ofLp 0) * clampPos R (y.ofLp 2)| ≤ 2 * R * ‖x - y‖ := by
      have hx0_abs : |clampPos R (x.ofLp 0)| ≤ R := by
        rw [abs_of_nonneg (clampPos_nonneg hR _)]; exact clampPos_le _
      have hy2_abs : |clampPos R (y.ofLp 2)| ≤ R := by
        rw [abs_of_nonneg (clampPos_nonneg hR _)]; exact clampPos_le _
      have h := abs_mul_sub_mul_le (clampPos R (x.ofLp 0)) (clampPos R (x.ofLp 2))
        (clampPos R (y.ofLp 0)) (clampPos R (y.ofLp 2)) hx0_abs hy2_abs
      have hd0 : |clampPos R (x.ofLp 0) - clampPos R (y.ofLp 0)| ≤ ‖x - y‖ :=
        (abs_clampPos_sub_le R _ _).trans (abs_sub_ofLp_le_norm x y 0)
      have hd2 : |clampPos R (x.ofLp 2) - clampPos R (y.ofLp 2)| ≤ ‖x - y‖ :=
        (abs_clampPos_sub_le R _ _).trans (abs_sub_ofLp_le_norm x y 2)
      nlinarith
    have hsS : |clampSym R (x.ofLp 0) - clampSym R (y.ofLp 0)| ≤ ‖x - y‖ :=
      (abs_clampSym_sub_le R _ _).trans (abs_sub_ofLp_le_norm x y 0)
    have hiS : |clampSym R (x.ofLp 1) - clampSym R (y.ofLp 1)| ≤ ‖x - y‖ :=
      (abs_clampSym_sub_le R _ _).trans (abs_sub_ofLp_le_norm x y 1)
    have hbS : |clampSym R (x.ofLp 2) - clampSym R (y.ofLp 2)| ≤ ‖x - y‖ :=
      (abs_clampSym_sub_le R _ _).trans (abs_sub_ofLp_le_norm x y 2)
    have hiP : |clampPos R (x.ofLp 1) - clampPos R (y.ofLp 1)| ≤ ‖x - y‖ :=
      (abs_clampPos_sub_le R _ _).trans (abs_sub_ofLp_le_norm x y 1)
    have hsub_eq : sibClampedRHS K R (c1Tox t) (c2 t) x - sibClampedRHS K R (c1Tox t) (c2 t) y =
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm fun j ↦
          (sibClampedRHS K R (c1Tox t) (c2 t) x).ofLp j -
            (sibClampedRHS K R (c1Tox t) (c2 t) y).ofLp j := by ext j; rfl
    rw [hsub_eq]
    refine (norm_symm_le_sum _).trans ?_
    rw [Fin.sum_univ_three]
    have heff_nn := thresholdExcess_nonneg (c2 t) K.cMin
    have hc1_nn : 0 ≤ K.delta + K.mu1 + K.eta * K.totalClearance *
        thresholdExcess (c2 t) K.cMin := by positivity
    have hc2_nn : 0 ≤ K.yClear + K.mu2 + K.totalClearance *
        thresholdExcess (c2 t) K.cMin := by positivity
    have hc0 : |(sibClampedRHS K R (c1Tox t) (c2 t) x).ofLp 0 -
        (sibClampedRHS K R (c1Tox t) (c2 t) y).ofLp 0| ≤
        (2 * K.beta * R + (K.gamma + K.mu1 + K.totalToxicity * mTox)) * ‖x - y‖ := by
      have hid0 : (sibClampedRHS K R (c1Tox t) (c2 t) x).ofLp 0 -
          (sibClampedRHS K R (c1Tox t) (c2 t) y).ofLp 0 =
          -(K.beta * (clampPos R (x.ofLp 0) * clampPos R (x.ofLp 2) -
            clampPos R (y.ofLp 0) * clampPos R (y.ofLp 2))) -
          ((K.gamma + K.mu1) + K.totalToxicity * c1Tox t) *
            (clampSym R (x.ofLp 0) - clampSym R (y.ofLp 0)) := by
        simp only [sibClampedRHS]; simp; ring
      rw [hid0]
      have hcoef_abs : |(K.gamma + K.mu1) + K.totalToxicity * c1Tox t| ≤
          K.gamma + K.mu1 + K.totalToxicity * mTox := by
        calc |(K.gamma + K.mu1) + K.totalToxicity * c1Tox t|
            ≤ |K.gamma + K.mu1| + |K.totalToxicity * c1Tox t| := abs_add_le _ _
          _ = K.gamma + K.mu1 + K.totalToxicity * |c1Tox t| := by
              rw [abs_of_nonneg (by positivity), abs_mul, abs_of_nonneg hToxK]
          _ ≤ K.gamma + K.mu1 + K.totalToxicity * mTox := by gcongr; exact hTox_b t ht
      calc |-(K.beta * (clampPos R (x.ofLp 0) * clampPos R (x.ofLp 2) -
              clampPos R (y.ofLp 0) * clampPos R (y.ofLp 2))) -
              ((K.gamma + K.mu1) + K.totalToxicity * c1Tox t) *
                (clampSym R (x.ofLp 0) - clampSym R (y.ofLp 0))|
          ≤ K.beta * |clampPos R (x.ofLp 0) * clampPos R (x.ofLp 2) -
              clampPos R (y.ofLp 0) * clampPos R (y.ofLp 2)| +
              |(K.gamma + K.mu1) + K.totalToxicity * c1Tox t| *
                |clampSym R (x.ofLp 0) - clampSym R (y.ofLp 0)| :=
            (abs_sub _ _).trans (by rw [abs_neg, abs_mul, abs_of_nonneg hβ, abs_mul])
        _ ≤ K.beta * (2 * R * ‖x - y‖) +
              (K.gamma + K.mu1 + K.totalToxicity * mTox) * ‖x - y‖ := by gcongr
        _ = (2 * K.beta * R + (K.gamma + K.mu1 + K.totalToxicity * mTox)) * ‖x - y‖ := by ring
    have hc1 : |(sibClampedRHS K R (c1Tox t) (c2 t) x).ofLp 1 -
        (sibClampedRHS K R (c1Tox t) (c2 t) y).ofLp 1| ≤
        (2 * K.beta * R + (K.delta + K.mu1 + K.eta * K.totalClearance * mEff)) * ‖x - y‖ := by
      have hid1 : (sibClampedRHS K R (c1Tox t) (c2 t) x).ofLp 1 -
          (sibClampedRHS K R (c1Tox t) (c2 t) y).ofLp 1 =
          K.beta * (clampPos R (x.ofLp 0) * clampPos R (x.ofLp 2) -
            clampPos R (y.ofLp 0) * clampPos R (y.ofLp 2)) -
          (K.delta + K.mu1 + K.eta * K.totalClearance * thresholdExcess (c2 t) K.cMin) *
            (clampSym R (x.ofLp 1) - clampSym R (y.ofLp 1)) := by
        simp only [sibClampedRHS]; simp; ring
      rw [hid1]
      calc |K.beta * (clampPos R (x.ofLp 0) * clampPos R (x.ofLp 2) -
              clampPos R (y.ofLp 0) * clampPos R (y.ofLp 2)) -
              (K.delta + K.mu1 + K.eta * K.totalClearance * thresholdExcess (c2 t) K.cMin) *
                (clampSym R (x.ofLp 1) - clampSym R (y.ofLp 1))|
          ≤ K.beta * |clampPos R (x.ofLp 0) * clampPos R (x.ofLp 2) -
              clampPos R (y.ofLp 0) * clampPos R (y.ofLp 2)| +
              (K.delta + K.mu1 + K.eta * K.totalClearance * thresholdExcess (c2 t) K.cMin) *
                |clampSym R (x.ofLp 1) - clampSym R (y.ofLp 1)| :=
            (abs_sub _ _).trans (by rw [abs_mul, abs_of_nonneg hβ, abs_mul, abs_of_nonneg hc1_nn])
        _ ≤ K.beta * (2 * R * ‖x - y‖) +
              (K.delta + K.mu1 + K.eta * K.totalClearance * mEff) * ‖x - y‖ := by
            gcongr; exact hc2_b t ht
        _ = (2 * K.beta * R + (K.delta + K.mu1 + K.eta * K.totalClearance * mEff)) * ‖x - y‖ := by
            ring
    have hc2 : |(sibClampedRHS K R (c1Tox t) (c2 t) x).ofLp 2 -
        (sibClampedRHS K R (c1Tox t) (c2 t) y).ofLp 2| ≤
        (K.alpha + (K.yClear + K.mu2 + K.totalClearance * mEff)) * ‖x - y‖ := by
      have hid2 : (sibClampedRHS K R (c1Tox t) (c2 t) x).ofLp 2 -
          (sibClampedRHS K R (c1Tox t) (c2 t) y).ofLp 2 =
          K.alpha * (clampPos R (x.ofLp 1) - clampPos R (y.ofLp 1)) -
          (K.yClear + K.mu2 + K.totalClearance * thresholdExcess (c2 t) K.cMin) *
            (clampSym R (x.ofLp 2) - clampSym R (y.ofLp 2)) := by
        simp only [sibClampedRHS]; simp; ring
      rw [hid2]
      calc |K.alpha * (clampPos R (x.ofLp 1) - clampPos R (y.ofLp 1)) -
              (K.yClear + K.mu2 + K.totalClearance * thresholdExcess (c2 t) K.cMin) *
                (clampSym R (x.ofLp 2) - clampSym R (y.ofLp 2))|
          ≤ K.alpha * |clampPos R (x.ofLp 1) - clampPos R (y.ofLp 1)| +
              (K.yClear + K.mu2 + K.totalClearance * thresholdExcess (c2 t) K.cMin) *
                |clampSym R (x.ofLp 2) - clampSym R (y.ofLp 2)| :=
            (abs_sub _ _).trans (by rw [abs_mul, abs_of_nonneg hα, abs_mul, abs_of_nonneg hc2_nn])
        _ ≤ K.alpha * ‖x - y‖ + (K.yClear + K.mu2 + K.totalClearance * mEff) * ‖x - y‖ := by
            gcongr; exact hc2_b t ht
        _ = (K.alpha + (K.yClear + K.mu2 + K.totalClearance * mEff)) * ‖x - y‖ := by ring
    dsimp only [L_sib]
    linarith

/-- Integrability of `sibRHS` along any continuous curve `w` on `Icc 0 T` for bounded measurable
driving functions `c1Tox` and `c2`. -/
theorem integrableOn_sibRHS_of_continuousOn {K : LepraReactionKinetics}
    (hK : NonnegKinetics K) {T mTox mEff : ℝ}
    {c1Tox c2 : ℝ → ℝ}
    (hTox_m : AEStronglyMeasurable c1Tox (volume.restrict (Icc 0 T)))
    (hc2_m : AEStronglyMeasurable c2 (volume.restrict (Icc 0 T)))
    (hTox_b : ∀ t ∈ Icc 0 T, |c1Tox t| ≤ mTox)
    (hc2_b : ∀ t ∈ Icc 0 T, thresholdExcess (c2 t) K.cMin ≤ mEff)
    {w : ℝ → SibVec} (hw : ContinuousOn w (Icc 0 T)) :
    IntegrableOn (fun s ↦ sibRHS K (c1Tox s) (c2 s) (w s)) (Icc 0 T) := by
  have hToxK : 0 ≤ K.totalToxicity := hK.totalToxicity_nonneg
  have hClrK : 0 ≤ K.totalClearance := hK.totalClearance_nonneg
  rcases (nonnegKinetics_iff K).mp hK with
    ⟨-, -, -, -, -, hω, hβ, hγ, hμ1, hδ, -, -, -, hη, -, -, -, hα, hy, hμ2⟩
  obtain ⟨M_w, hM_w⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  set B : ℝ := max M_w 0
  have hB : 0 ≤ B := le_max_right _ _
  have hw_B : ∀ s ∈ Icc 0 T, ‖w s‖ ≤ B := fun s hs ↦ (hM_w s hs).trans (le_max_left _ _)
  have hw0_m : AEStronglyMeasurable (fun s ↦ (w s).ofLp 0) (volume.restrict (Icc 0 T)) :=
    ((PiLp.continuous_apply 2 _ 0).comp_continuousOn hw).aestronglyMeasurable measurableSet_Icc
  have hw1_m : AEStronglyMeasurable (fun s ↦ (w s).ofLp 1) (volume.restrict (Icc 0 T)) :=
    ((PiLp.continuous_apply 2 _ 1).comp_continuousOn hw).aestronglyMeasurable measurableSet_Icc
  have hw2_m : AEStronglyMeasurable (fun s ↦ (w s).ofLp 2) (volume.restrict (Icc 0 T)) :=
    ((PiLp.continuous_apply 2 _ 2).comp_continuousOn hw).aestronglyMeasurable measurableSet_Icc
  have heff_m : AEStronglyMeasurable (fun s ↦ thresholdExcess (c2 s) K.cMin)
      (volume.restrict (Icc 0 T)) :=
    (continuous_thresholdExcess K.cMin).comp_aestronglyMeasurable hc2_m
  have hm : AEStronglyMeasurable (fun s ↦ sibRHS K (c1Tox s) (c2 s) (w s))
      (volume.restrict (Icc 0 T)) := by
    refine aestronglyMeasurable_symm fun j ↦ ?_
    fin_cases j
    · change AEStronglyMeasurable (fun s ↦ K.omega - K.beta * (w s).ofLp 0 * (w s).ofLp 2 -
          K.gamma * (w s).ofLp 0 - K.mu1 * (w s).ofLp 0 -
          K.totalToxicity * c1Tox s * (w s).ofLp 0) _
      exact (((aestronglyMeasurable_const.sub ((hw0_m.const_mul K.beta).mul hw2_m)).sub
        (hw0_m.const_mul K.gamma)).sub (hw0_m.const_mul K.mu1)).sub
        ((hTox_m.const_mul K.totalToxicity).mul hw0_m)
    · change AEStronglyMeasurable (fun s ↦ K.beta * (w s).ofLp 0 * (w s).ofLp 2 -
          K.delta * (w s).ofLp 1 - K.mu1 * (w s).ofLp 1 -
          K.eta * K.totalClearance * thresholdExcess (c2 s) K.cMin * (w s).ofLp 1) _
      exact ((((hw0_m.const_mul K.beta).mul hw2_m).sub (hw1_m.const_mul K.delta)).sub
        (hw1_m.const_mul K.mu1)).sub
        ((heff_m.const_mul (K.eta * K.totalClearance)).mul hw1_m)
    · change AEStronglyMeasurable (fun s ↦ K.alpha * (w s).ofLp 1 -
          K.yClear * (w s).ofLp 2 - K.mu2 * (w s).ofLp 2 -
          K.totalClearance * thresholdExcess (c2 s) K.cMin * (w s).ofLp 2) _
      exact (((hw1_m.const_mul K.alpha).sub (hw2_m.const_mul K.yClear)).sub
        (hw2_m.const_mul K.mu2)).sub ((heff_m.const_mul K.totalClearance).mul hw2_m)
  set L_B : ℝ := 4 * K.beta * B + (K.gamma + K.mu1 + K.totalToxicity * max mTox 0) +
    (K.delta + K.mu1 + K.eta * K.totalClearance * max mEff 0) +
    K.alpha + (K.yClear + K.mu2 + K.totalClearance * max mEff 0)
  refine (integrableOn_const (C := K.omega + L_B * B) (hs := measure_Icc_lt_top.ne)).mono' hm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  have h0_norm : ‖sibRHS K (c1Tox s) (c2 s) 0‖ ≤ K.omega := by
    calc ‖sibRHS K (c1Tox s) (c2 s) 0‖
        ≤ ∑ j : Fin 3, |(sibRHS K (c1Tox s) (c2 s) 0).ofLp j| := norm_symm_le_sum _
      _ = |K.omega| + 0 + 0 := by rw [Fin.sum_univ_three]; simp [sibRHS]
      _ = K.omega := by rw [add_zero, add_zero, abs_of_nonneg hω]
  have hlip := norm_sibRHS_sub_le_of_bound hK
    ((hTox_b s hs).trans (le_max_left mTox 0))
    ((hc2_b s hs).trans (le_max_left mEff 0)) (hw_B s hs) (by rw [norm_zero]; exact hB)
  have hL_nn : 0 ≤ L_B := by dsimp only [L_B]; positivity
  calc ‖sibRHS K (c1Tox s) (c2 s) (w s)‖
      ≤ ‖sibRHS K (c1Tox s) (c2 s) 0‖ +
          ‖sibRHS K (c1Tox s) (c2 s) (w s) - sibRHS K (c1Tox s) (c2 s) 0‖ :=
        norm_le_insert' _ _
    _ ≤ K.omega + L_B * ‖w s - 0‖ := add_le_add h0_norm hlip
    _ ≤ K.omega + L_B * B := by
        rw [sub_zero]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hw_B s hs) hL_nn)

/-- Global existence, uniqueness, nonnegativity, and conservation bounds for the 3-compartment
cellular-bacterial ODE $(S, I, B)$ on `[0, T]`. -/
theorem existsUnique_sib_sol {K : LepraReactionKinetics} (hK : NonnegKinetics K)
    {T mTox mEff : ℝ} (hT : 0 ≤ T) (hmTox : 0 ≤ mTox) (hmEff : 0 ≤ mEff)
    {c1Tox c2 : ℝ → ℝ}
    (hTox_m : AEStronglyMeasurable c1Tox (volume.restrict (Icc 0 T)))
    (hc2_cont : ContinuousOn c2 (Icc 0 T))
    (hTox_b : ∀ t ∈ Icc 0 T, 0 ≤ c1Tox t ∧ c1Tox t ≤ mTox)
    (hc2_b : ∀ t ∈ Icc 0 T, thresholdExcess (c2 t) K.cMin ≤ mEff)
    {w₀ : SibVec}
    (hw₀0 : 0 ≤ w₀.ofLp 0) (hw₀1 : 0 ≤ w₀.ofLp 1) (hw₀2 : 0 ≤ w₀.ofLp 2) :
    let mSI := w₀.ofLp 0 + w₀.ofLp 1 + K.omega * T
    let mB := w₀.ofLp 2 + K.alpha * mSI * T
    ∃ w : ℝ → SibVec,
      AbsolutelyContinuousOnInterval w 0 T ∧
      (∀ t ∈ Icc 0 T, w t = w₀ + ∫ s in (0 : ℝ)..t, sibRHS K (c1Tox s) (c2 s) (w s)) ∧
      (∀ t ∈ Icc 0 T, 0 ≤ (w t).ofLp 0 ∧ 0 ≤ (w t).ofLp 1 ∧ 0 ≤ (w t).ofLp 2 ∧
        (w t).ofLp 0 + (w t).ofLp 1 ≤ mSI ∧ (w t).ofLp 2 ≤ mB) ∧
      ∀ w' : ℝ → SibVec, ContinuousOn w' (Icc 0 T) →
        (∀ t ∈ Icc 0 T, w' t = w₀ + ∫ s in (0 : ℝ)..t, sibRHS K (c1Tox s) (c2 s) (w' s)) →
        EqOn w' w (Icc 0 T) := by
  intro mSI mB
  have hToxK : 0 ≤ K.totalToxicity := hK.totalToxicity_nonneg
  have hClrK : 0 ≤ K.totalClearance := hK.totalClearance_nonneg
  rcases (nonnegKinetics_iff K).mp hK with
    ⟨-, -, -, -, -, hω, hβ, hγ, hμ1, hδ, -, -, -, hη, -, -, -, hα, hy, hμ2⟩
  have hmSI_nn : 0 ≤ mSI := by dsimp only [mSI]; positivity
  have hmB_nn : 0 ≤ mB := by dsimp only [mB]; positivity
  set R : ℝ := mSI + mB + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hc2_m : AEStronglyMeasurable c2 (volume.restrict (Icc 0 T)) :=
    hc2_cont.aestronglyMeasurable measurableSet_Icc
  have hTox_abs : ∀ t ∈ Icc 0 T, |c1Tox t| ≤ mTox := fun t ht ↦ by
    rw [abs_of_nonneg (hTox_b t ht).1]; exact (hTox_b t ht).2
  have hCara := isCaratheodoryLipschitzOn_sibClamped hK hT hR_pos.le hmTox hmEff
    hTox_m hc2_m hTox_abs hc2_b
  let w := hCara.forwardSol w₀
  have hw_cont : ContinuousOn w (Icc 0 T) := hCara.continuousOn_forwardSol w₀
  have hw_ac : AbsolutelyContinuousOnInterval w 0 T :=
    hCara.absolutelyContinuousOnInterval_forwardSol w₀
  have hw_clamp : ∀ t ∈ Icc 0 T,
      w t = w₀ + ∫ s in (0 : ℝ)..t, sibClampedRHS K R (c1Tox s) (c2 s) (w s) :=
    hCara.forwardSol_eq_add_intervalIntegral w₀
  have hint_c : IntegrableOn (fun s ↦ sibClampedRHS K R (c1Tox s) (c2 s) (w s)) (Icc 0 T) :=
    hCara.integrableOn_comp hw_cont
  have hw0_sol := coord_eq_add_intervalIntegral hint_c hw_clamp 0
  have hw1_sol := coord_eq_add_intervalIntegral hint_c hw_clamp 1
  have hw2_sol := coord_eq_add_intervalIntegral hint_c hw_clamp 2
  have hv0_int := integrableOn_ofLp hint_c 0
  have hv1_int := integrableOn_ofLp hint_c 1
  have hv2_int := integrableOn_ofLp hint_c 2
  have hS_nn : ∀ t ∈ Icc 0 T, 0 ≤ (w t).ofLp 0 := by
    refine nonneg_of_eq_add_intervalIntegral hT
      ((PiLp.continuous_apply 2 _ 0).comp_continuousOn hw_cont) hv0_int hw0_sol hw₀0 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs hneg
    have h0P : clampPos R ((w s).ofLp 0) = 0 := clampPos_of_nonpos hR_pos.le hneg.le
    have h0S : clampSym R ((w s).ofLp 0) ≤ 0 := clampSym_nonpos hR_pos.le hneg.le
    have ht_nn := (hTox_b s hs).1
    have hcoef : 0 ≤ K.gamma + K.mu1 + K.totalToxicity * c1Tox s := by positivity
    change 0 ≤ K.omega - K.beta * clampPos R ((w s).ofLp 0) * clampPos R ((w s).ofLp 2) -
      (K.gamma + K.mu1 + K.totalToxicity * c1Tox s) * clampSym R ((w s).ofLp 0)
    rw [h0P, mul_zero, zero_mul, sub_zero]
    nlinarith
  have hI_nn : ∀ t ∈ Icc 0 T, 0 ≤ (w t).ofLp 1 := by
    refine nonneg_of_eq_add_intervalIntegral hT
      ((PiLp.continuous_apply 2 _ 1).comp_continuousOn hw_cont) hv1_int hw1_sol hw₀1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s _ hneg
    have h1S : clampSym R ((w s).ofLp 1) ≤ 0 := clampSym_nonpos hR_pos.le hneg.le
    have heff_nn := thresholdExcess_nonneg (c2 s) K.cMin
    have hcoef : 0 ≤ K.delta + K.mu1 + K.eta * K.totalClearance *
        thresholdExcess (c2 s) K.cMin := by positivity
    have hprod : 0 ≤ K.beta * clampPos R ((w s).ofLp 0) * clampPos R ((w s).ofLp 2) :=
      mul_nonneg (mul_nonneg hβ (clampPos_nonneg hR_pos.le _)) (clampPos_nonneg hR_pos.le _)
    change 0 ≤ K.beta * clampPos R ((w s).ofLp 0) * clampPos R ((w s).ofLp 2) -
      (K.delta + K.mu1 + K.eta * K.totalClearance * thresholdExcess (c2 s) K.cMin) *
        clampSym R ((w s).ofLp 1)
    nlinarith
  have hB_nn : ∀ t ∈ Icc 0 T, 0 ≤ (w t).ofLp 2 := by
    refine nonneg_of_eq_add_intervalIntegral hT
      ((PiLp.continuous_apply 2 _ 2).comp_continuousOn hw_cont) hv2_int hw2_sol hw₀2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s _ hneg
    have h2S : clampSym R ((w s).ofLp 2) ≤ 0 := clampSym_nonpos hR_pos.le hneg.le
    have heff_nn := thresholdExcess_nonneg (c2 s) K.cMin
    have hcoef : 0 ≤ K.yClear + K.mu2 + K.totalClearance *
        thresholdExcess (c2 s) K.cMin := by positivity
    have hprod : 0 ≤ K.alpha * clampPos R ((w s).ofLp 1) :=
      mul_nonneg hα (clampPos_nonneg hR_pos.le _)
    change 0 ≤ K.alpha * clampPos R ((w s).ofLp 1) -
      (K.yClear + K.mu2 + K.totalClearance * thresholdExcess (c2 s) K.cMin) *
        clampSym R ((w s).ofLp 2)
    nlinarith
  have hSI_ub : ∀ t ∈ Icc 0 T, (w t).ofLp 0 + (w t).ofLp 1 ≤ mSI := fun t ht ↦ by
    rw [hw0_sol t ht, hw1_sol t ht]
    have hi0 : IntervalIntegrable (fun s ↦ (sibClampedRHS K R (c1Tox s) (c2 s) (w s)).ofLp 0)
        volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hv0_int.mono_set (Icc_subset_Icc_right ht.2))
    have hi1 : IntervalIntegrable (fun s ↦ (sibClampedRHS K R (c1Tox s) (c2 s) (w s)).ofLp 1)
        volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hv1_int.mono_set (Icc_subset_Icc_right ht.2))
    have hsum_int : (∫ s in (0 : ℝ)..t, (sibClampedRHS K R (c1Tox s) (c2 s) (w s)).ofLp 0) +
        (∫ s in (0 : ℝ)..t, (sibClampedRHS K R (c1Tox s) (c2 s) (w s)).ofLp 1) ≤
        ∫ _ in (0 : ℝ)..t, K.omega := by
      rw [← intervalIntegral.integral_add hi0 hi1]
      refine intervalIntegral.integral_mono_on ht.1 (hi0.add hi1) intervalIntegrable_const
        fun s hs ↦ ?_
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hsS_nn : 0 ≤ clampSym R ((w s).ofLp 0) := clampSym_nonneg hR_pos.le (hS_nn s hsT)
      have hiS_nn : 0 ≤ clampSym R ((w s).ofLp 1) := clampSym_nonneg hR_pos.le (hI_nn s hsT)
      have ht_nn := (hTox_b s hsT).1
      have hc0_nn : 0 ≤ K.gamma + K.mu1 + K.totalToxicity * c1Tox s := by positivity
      have heff_nn := thresholdExcess_nonneg (c2 s) K.cMin
      have hc1_nn : 0 ≤ K.delta + K.mu1 + K.eta * K.totalClearance *
          thresholdExcess (c2 s) K.cMin := by positivity
      change (K.omega - K.beta * clampPos R ((w s).ofLp 0) * clampPos R ((w s).ofLp 2) -
          (K.gamma + K.mu1 + K.totalToxicity * c1Tox s) * clampSym R ((w s).ofLp 0)) +
        (K.beta * clampPos R ((w s).ofLp 0) * clampPos R ((w s).ofLp 2) -
          (K.delta + K.mu1 + K.eta * K.totalClearance * thresholdExcess (c2 s) K.cMin) *
            clampSym R ((w s).ofLp 1)) ≤ K.omega
      nlinarith
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hsum_int
    dsimp only [mSI]
    nlinarith [ht.2]
  have hB_ub : ∀ t ∈ Icc 0 T, (w t).ofLp 2 ≤ mB := fun t ht ↦ by
    rw [hw2_sol t ht]
    have hi2 : IntervalIntegrable (fun s ↦ (sibClampedRHS K R (c1Tox s) (c2 s) (w s)).ofLp 2)
        volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hv2_int.mono_set (Icc_subset_Icc_right ht.2))
    have hle2 : (∫ s in (0 : ℝ)..t, (sibClampedRHS K R (c1Tox s) (c2 s) (w s)).ofLp 2) ≤
        ∫ _ in (0 : ℝ)..t, (K.alpha * mSI) := by
      refine intervalIntegral.integral_mono_on ht.1 hi2 intervalIntegrable_const fun s hs ↦ ?_
      have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hbS_nn : 0 ≤ clampSym R ((w s).ofLp 2) := clampSym_nonneg hR_pos.le (hB_nn s hsT)
      have heff_nn := thresholdExcess_nonneg (c2 s) K.cMin
      have hc2_nn : 0 ≤ K.yClear + K.mu2 + K.totalClearance *
          thresholdExcess (c2 s) K.cMin := by positivity
      have hiP_le : clampPos R ((w s).ofLp 1) ≤ mSI := by
        have hI_le : (w s).ofLp 1 ≤ mSI := by linarith [hS_nn s hsT, hSI_ub s hsT]
        exact (min_le_left _ _).trans (max_le hI_le hmSI_nn)
      change K.alpha * clampPos R ((w s).ofLp 1) -
        (K.yClear + K.mu2 + K.totalClearance * thresholdExcess (c2 s) K.cMin) *
          clampSym R ((w s).ofLp 2) ≤ K.alpha * mSI
      nlinarith
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle2
    dsimp only [mB]
    linarith [mul_le_mul_of_nonneg_right ht.2 (mul_nonneg hα hmSI_nn)]
  have hw_in_R : ∀ t ∈ Icc 0 T,
      (w t).ofLp 0 ∈ Icc 0 R ∧ (w t).ofLp 1 ∈ Icc 0 R ∧ (w t).ofLp 2 ∈ Icc 0 R := fun t ht ↦ by
    have h0 := hS_nn t ht
    have h1 := hI_nn t ht
    have h2 := hB_nn t ht
    have h01 := hSI_ub t ht
    have h2u := hB_ub t ht
    refine ⟨⟨h0, by dsimp [R]; linarith⟩, ⟨h1, by dsimp [R]; linarith⟩,
      ⟨h2, by dsimp [R]; linarith⟩⟩
  have hw_unclamped : ∀ t ∈ Icc 0 T,
      w t = w₀ + ∫ s in (0 : ℝ)..t, sibRHS K (c1Tox s) (c2 s) (w s) := fun t ht ↦ by
    rw [hw_clamp t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    rcases hw_in_R s hsT with ⟨h0, h1, h2⟩
    exact sibClampedRHS_eq_sibRHS h0 h1 h2
  refine ⟨w, hw_ac, hw_unclamped,
    fun t ht ↦ ⟨hS_nn t ht, hI_nn t ht, hB_nn t ht, hSI_ub t ht, hB_ub t ht⟩,
    fun w' hw'_cont hw'_sol ↦ ?_⟩
  obtain ⟨M_w', hM_w'⟩ := isCompact_Icc.exists_bound_of_continuousOn hw'_cont
  obtain ⟨M_w, hM_w⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  set B_pair : ℝ := max (max M_w' M_w) 0
  have hB_pair : 0 ≤ B_pair := le_max_right _ _
  have hw'_B : ∀ s ∈ Icc 0 T, ‖w' s‖ ≤ B_pair := fun s hs ↦
    (hM_w' s hs).trans ((le_max_left M_w' M_w).trans (le_max_left _ 0))
  have hw_B : ∀ s ∈ Icc 0 T, ‖w s‖ ≤ B_pair := fun s hs ↦
    (hM_w s hs).trans ((le_max_right M_w' M_w).trans (le_max_left _ 0))
  set L_pair : ℝ := 4 * K.beta * B_pair + (K.gamma + K.mu1 + K.totalToxicity * mTox) +
    (K.delta + K.mu1 + K.eta * K.totalClearance * mEff) +
    K.alpha + (K.yClear + K.mu2 + K.totalClearance * mEff)
  have hL_pair : 0 ≤ L_pair := by dsimp only [L_pair]; positivity
  have hint_w' := integrableOn_sibRHS_of_continuousOn hK hTox_m hc2_m hTox_abs hc2_b hw'_cont
  have hint_w := integrableOn_sibRHS_of_continuousOn hK hTox_m hc2_m hTox_abs hc2_b hw_cont
  have hgr : ∀ t ∈ Icc 0 T,
      ‖w' t - w t‖ ≤ 0 + ∫ s in (0 : ℝ)..t, L_pair * ‖w' s - w s‖ := fun t ht ↦ by
    have hi1 : IntervalIntegrable (fun s ↦ sibRHS K (c1Tox s) (c2 s) (w' s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hint_w'.mono_set (Icc_subset_Icc_right ht.2))
    have hi2 : IntervalIntegrable (fun s ↦ sibRHS K (c1Tox s) (c2 s) (w s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hint_w.mono_set (Icc_subset_Icc_right ht.2))
    have hdiff_eq : w' t - w t = ∫ s in (0 : ℝ)..t,
        (sibRHS K (c1Tox s) (c2 s) (w' s) - sibRHS K (c1Tox s) (c2 s) (w s)) := by
      rw [hw'_sol t ht, hw_unclamped t ht, add_sub_add_left_eq_sub,
        intervalIntegral.integral_sub hi1 hi2]
    have hi_rhs : IntervalIntegrable (fun s ↦ L_pair * ‖w' s - w s‖) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (((hw'_cont.sub hw_cont).norm.const_mul L_pair).integrableOn_Icc.mono_set
          (Icc_subset_Icc_right ht.2))
    rw [zero_add, hdiff_eq]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 ?_ hi_rhs
    refine Eventually.of_forall fun s hs ↦ ?_
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    exact norm_sibRHS_sub_le_of_bound hK (hTox_abs s hsT)
      (hc2_b s hsT) (hw'_B s hsT) (hw_B s hsT)
  have hzero := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    ((hw'_cont.sub hw_cont).norm) (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ hL_pair) hgr
  intro t ht
  have hle0 : ‖w' t - w t‖ ≤ 0 := by simpa only [Pi.sub_apply, zero_mul] using hzero t ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle0)

end Papers.arxiv_2405_07183
