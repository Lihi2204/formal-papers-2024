module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elfiatoure, Mohammadali Mohammadi,
   Hien Quoc Ngo, Hyundong Shin, Michail Matthaiou, "Multiple-Target Detection in Cell-Free
   Massive MIMO-Assisted ISAC", arXiv:2404.17263 (v1), https://arxiv.org/abs/2404.17263.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17263.SpatialBeampattern

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Closed-Form Sensing Pattern, MASR, and Eq. (28) Conjugation Typo Counterexample

Closed-form sensing mainlobe and sidelobe patterns (`Eqs. (26)–(27)`), closed-form MASR equivalence
(`Eq. (28)`), and an explicit counterexample to the literal conjugation typo in Eq. `(28)` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2404_17263.pAveSenPattern_eq`,
  `Papers.arxiv_2404_17263.pAveSenDSPattern_eq_pAveSenDS`,
  `Papers.arxiv_2404_17263.pAveSenDSTPattern_eq_pAveSenDST`: `Eqs. (26)–(27)`.
- `Papers.arxiv_2404_17263.pAveSenPattern_eq_ds_add_dst`,
  `Papers.arxiv_2404_17263.pAveSenPattern_eq_dsPattern_add_dstPattern`: mainlobe/sidelobe split.
- `Papers.arxiv_2404_17263.masrOperational_eq_masrClosed`: operational `MASR_l` equals `Eq. (28)`.
- `Papers.arxiv_2404_17263.masrPaperEq28`,
  `Papers.arxiv_2404_17263.exists_eq28_transpose_counterexample`: literal `Eq. (28)` disproof.

## Source correspondence

- `Final.tex` (`arXiv:2404.17263v1`):
  - Section II-D (`L846–885`).

## Formalization Notes

- Eq. `(28)` (`L881`, `figure*` float) writes
  `|a_N^†(θ_{t,ml}) a_N^†(θ_{t,ml'})|²` instead of `|a_N^†(θ_{t,ml}) a_N(θ_{t,ml'})|²`
  (`exists_eq28_transpose_counterexample`).
-/

public section

namespace Papers.arxiv_2404_17263

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix

/-! ### Closed-Form Sensing Pattern, MASR, and `Eq. (28)` Typo Counterexample -/

private lemma dotProduct_finset_sum_right {N : ℕ} {α : Type*} (u : Fin N → ℂ) (s : Finset α)
    (f : α → Fin N → ℂ) : u ⬝ᵥ (∑ i ∈ s, f i) = ∑ i ∈ s, u ⬝ᵥ f i := by
  simp only [dotProduct, Finset.sum_apply, Finset.mul_sum]; exact Finset.sum_comm

/-- Closed-form sensing spatial beampattern power (`Eq. (26)`, `eq:T2`, `L846–850`) at target
angles `θVec m = θ m l`. -/
theorem pAveSenPattern_eq {M K L : ℕ} (τt N : ℕ) (ρ d lam : ℝ) (θ : Fin M → Fin L → ℝ)
    (a : Fin M → ℝ) (ηs : Fin M → Fin L → ℝ) (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) [∀ k, IsProbabilityMeasure (μxc k)]
    [∀ m l', IsProbabilityMeasure (μxr m l')] (hρ : 0 ≤ ρ) (ha : ∀ m, a m ≤ 1)
    (hηs : ∀ m l', 0 ≤ ηs m l') (hxr_mem : ∀ m l', MemLp (id : ℂ → ℂ) 2 (μxr m l'))
    (hxr_mean : ∀ m l', ∫ w : ℂ, w ∂μxr m l' = 0)
    (hxr_var : ∀ m l', ∫ w : ℂ, ‖w‖ ^ 2 ∂μxr m l' = 1) (l : Fin L) :
    pAveSenPattern τt N ρ d lam θ (fun m ↦ θ m l) a ηs μxc μxr =
      ρ * ∑ m : Fin M, ∑ l' : Fin L, (1 - a m) * ηs m l' *
        ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2 := by
  let c (m : Fin M) (l' : Fin L) : ℂ :=
    (Real.sqrt (1 - a m) : ℂ) * (Real.sqrt (ρ * ηs m l') : ℂ) *
      (star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N)
  have hsum (z : DownlinkSignalSpace M K L τt N) :
      ∑ m : Fin M, (Real.sqrt (1 - a m) : ℂ) *
        (star (ulaResponse d lam (θ m l) N) ⬝ᵥ txSenVec ρ d lam θ ηs z.2.2.1 m) =
        ∑ m : Fin M, ∑ l' : Fin L, c m l' * z.2.2.1 m l' := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [dotProduct_txSenVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l' _ ↦ by dsimp only [c]; ring
  rw [pAveSenPattern_def]; simp_rw [hsum]
  rw [(integral_normSq_sum_xr (τt := τt) (N := N) μxc μxr hxr_mem hxr_mean hxr_var c).2,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l' _ ↦ ?_; dsimp only [c]
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (sub_nonneg.mpr (ha m)), Real.sq_sqrt (mul_nonneg hρ (hηs m l'))]
  ring

/-- Closed-form desired sensing pattern (`Eq. (27)`, `eq:Pavsen`, `L859`):
`P^{ave}_{Sen,DS}(θ_{t,ml}) = ρ N² ∑_m (1 - a_m) η^s_{ml}`. -/
theorem pAveSenDSPattern_eq_pAveSenDS {M K L : ℕ} (τt N : ℕ) (ρ d lam : ℝ) (θ : Fin M → Fin L → ℝ)
    (a : Fin M → ℝ) (ηs : Fin M → Fin L → ℝ) (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) [∀ k, IsProbabilityMeasure (μxc k)]
    [∀ m l', IsProbabilityMeasure (μxr m l')] (l : Fin L) (hρ : 0 ≤ ρ) (ha : ∀ m, a m ≤ 1)
    (hηs : ∀ m, 0 ≤ ηs m l) (hxr_mem : ∀ m l', MemLp (id : ℂ → ℂ) 2 (μxr m l'))
    (hxr_mean : ∀ m l', ∫ w : ℂ, w ∂μxr m l' = 0)
    (hxr_var : ∀ m l', ∫ w : ℂ, ‖w‖ ^ 2 ∂μxr m l' = 1) :
    pAveSenDSPattern τt N ρ d lam θ a ηs μxc μxr l = pAveSenDS ρ N a ηs l := by
  let c (m : Fin M) (l' : Fin L) : ℂ :=
    if l' = l then (Real.sqrt (1 - a m) : ℂ) * (Real.sqrt (ρ * ηs m l) : ℂ) * (N : ℂ) else 0
  have hsum (z : DownlinkSignalSpace M K L τt N) :
      ∑ m : Fin M, (Real.sqrt (1 - a m) : ℂ) *
        (star (ulaResponse d lam (θ m l) N) ⬝ᵥ txSenTargetVec ρ d lam θ ηs z.2.2.1 m l) =
        ∑ m : Fin M, ∑ l' : Fin L, c m l' * z.2.2.1 m l' := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_eq_single l (fun l' _ hl' ↦ by simp [c, hl'])
      (fun hl ↦ absurd (Finset.mem_univ l) hl), txSenTargetVec_def, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, star_ulaResponse_dotProduct_self]
    simp only [c, ↓reduceIte]; ring
  rw [pAveSenDSPattern_def]; simp_rw [hsum]
  rw [(integral_normSq_sum_xr (τt := τt) (N := N) μxc μxr hxr_mem hxr_mean hxr_var c).2,
    pAveSenDS_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single l (fun l' _ hl' ↦ by simp [c, hl'])
    (fun hl ↦ absurd (Finset.mem_univ l) hl)]
  simp only [c, ↓reduceIte, norm_mul, mul_pow, Complex.norm_real, Complex.norm_natCast,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (sub_nonneg.mpr (ha m)),
    Real.sq_sqrt (mul_nonneg hρ (hηs m))]
  ring

/-- Closed-form sensing sidelobe distortion pattern (`Eq. (27)`, `eq:Pavsen`, `L861–862`). -/
theorem pAveSenDSTPattern_eq_pAveSenDST {M K L : ℕ} (τt N : ℕ) (ρ d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηs : Fin M → Fin L → ℝ) (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) [∀ k, IsProbabilityMeasure (μxc k)]
    [∀ m l', IsProbabilityMeasure (μxr m l')] (hρ : 0 ≤ ρ) (ha : ∀ m, a m ≤ 1)
    (hηs : ∀ m l', 0 ≤ ηs m l') (hxr_mem : ∀ m l', MemLp (id : ℂ → ℂ) 2 (μxr m l'))
    (hxr_mean : ∀ m l', ∫ w : ℂ, w ∂μxr m l' = 0)
    (hxr_var : ∀ m l', ∫ w : ℂ, ‖w‖ ^ 2 ∂μxr m l' = 1) (l : Fin L) :
    pAveSenDSTPattern τt N ρ d lam θ a ηs μxc μxr l = pAveSenDST ρ d lam N θ a ηs l := by
  let c (m : Fin M) (l' : Fin L) : ℂ :=
    if l' ∈ Finset.univ.erase l then (Real.sqrt (1 - a m) : ℂ) * (Real.sqrt (ρ * ηs m l') : ℂ) *
      (star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N) else 0
  have hsum (z : DownlinkSignalSpace M K L τt N) :
      ∑ m : Fin M, (Real.sqrt (1 - a m) : ℂ) * (star (ulaResponse d lam (θ m l) N) ⬝ᵥ
          txSenDistortionVec ρ d lam θ ηs z.2.2.1 m l) =
        ∑ m : Fin M, ∑ l' : Fin L, c m l' * z.2.2.1 m l' := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hrhs : ∑ l' : Fin L, c m l' * z.2.2.1 m l' = ∑ l' ∈ Finset.univ.erase l,
        (Real.sqrt (1 - a m) : ℂ) * (Real.sqrt (ρ * ηs m l') : ℂ) *
          (star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N) *
          z.2.2.1 m l' := by
      simp only [c, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hrhs, txSenDistortionVec_def, dotProduct_finset_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [pAveSenDSTPattern_def]; simp_rw [hsum]
  rw [(integral_normSq_sum_xr (τt := τt) (N := N) μxc μxr hxr_mem hxr_mean hxr_var c).2,
    pAveSenDST_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hc_sq (l' : Fin L) : ‖c m l'‖ ^ 2 = if l' ∈ Finset.univ.erase l then
      (1 - a m) * (ρ * ηs m l') *
        ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2 else 0 := by
    by_cases hl' : l' ∈ Finset.univ.erase l <;> simp only [c, hl', ↓reduceIte, norm_zero]
    · simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (sub_nonneg.mpr (ha m)), Real.sq_sqrt (mul_nonneg hρ (hηs m l'))]
    · ring
  simp_rw [hc_sq, Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l' _ ↦ by ring

/-- Sensing pattern mainlobe-plus-sidelobe decomposition (`Eq. (27)`, `eq:Pavsen`, `L857–863`). -/
theorem pAveSenPattern_eq_ds_add_dst {M K L : ℕ} (τt N : ℕ) (ρ d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηs : Fin M → Fin L → ℝ) (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) [∀ k, IsProbabilityMeasure (μxc k)]
    [∀ m l', IsProbabilityMeasure (μxr m l')] (hρ : 0 ≤ ρ) (ha : ∀ m, a m ≤ 1)
    (hηs : ∀ m l', 0 ≤ ηs m l') (hxr_mem : ∀ m l', MemLp (id : ℂ → ℂ) 2 (μxr m l'))
    (hxr_mean : ∀ m l', ∫ w : ℂ, w ∂μxr m l' = 0)
    (hxr_var : ∀ m l', ∫ w : ℂ, ‖w‖ ^ 2 ∂μxr m l' = 1) (l : Fin L) :
    pAveSenPattern τt N ρ d lam θ (fun m ↦ θ m l) a ηs μxc μxr =
      pAveSenDS ρ N a ηs l + pAveSenDST ρ d lam N θ a ηs l := by
  rw [pAveSenPattern_eq τt N ρ d lam θ a ηs μxc μxr hρ ha hηs hxr_mem hxr_mean hxr_var l,
    pAveSenDS_def, pAveSenDST_def]
  have hsplit (m : Fin M) : (∑ l' : Fin L, (1 - a m) * ηs m l' *
        ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2) =
      (1 - a m) * ηs m l * (N : ℝ) ^ 2 + ∑ l' ∈ Finset.univ.erase l, (1 - a m) * ηs m l' *
        ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ ulaResponse d lam (θ m l') N‖ ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ l)]
    simp [star_ulaResponse_dotProduct_self]
  simp_rw [hsplit, Finset.sum_add_distrib, mul_add, ← Finset.sum_mul]; congr 1; ring

/-- Operational split `P^{ave}_{Sen}(θ_{t,ml}) = P^{ave}_{Sen,DS} + P^{ave}_{Sen,DST}` (`L781`). -/
theorem pAveSenPattern_eq_dsPattern_add_dstPattern {M K L : ℕ} (τt N : ℕ) (ρ d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηs : Fin M → Fin L → ℝ) (μxc : Fin K → Measure ℂ)
    (μxr : Fin M → Fin L → Measure ℂ) [∀ k, IsProbabilityMeasure (μxc k)]
    [∀ m l', IsProbabilityMeasure (μxr m l')] (hρ : 0 ≤ ρ) (ha : ∀ m, a m ≤ 1)
    (hηs : ∀ m l', 0 ≤ ηs m l') (hxr_mem : ∀ m l', MemLp (id : ℂ → ℂ) 2 (μxr m l'))
    (hxr_mean : ∀ m l', ∫ w : ℂ, w ∂μxr m l' = 0)
    (hxr_var : ∀ m l', ∫ w : ℂ, ‖w‖ ^ 2 ∂μxr m l' = 1) (l : Fin L) :
    pAveSenPattern τt N ρ d lam θ (fun m ↦ θ m l) a ηs μxc μxr =
      pAveSenDSPattern τt N ρ d lam θ a ηs μxc μxr l +
        pAveSenDSTPattern τt N ρ d lam θ a ηs μxc μxr l := by
  rw [pAveSenPattern_eq_ds_add_dst τt N ρ d lam θ a ηs μxc μxr hρ ha hηs hxr_mem hxr_mean
      hxr_var l,
    pAveSenDSPattern_eq_pAveSenDS τt N ρ d lam θ a ηs μxc μxr l hρ ha (fun m ↦ hηs m l)
      hxr_mem hxr_mean hxr_var,
    pAveSenDSTPattern_eq_pAveSenDST τt N ρ d lam θ a ηs μxc μxr hρ ha hηs hxr_mem hxr_mean
      hxr_var l]

/-- Exact equivalence between operational `MASR_l` (`Eq. (22)`) and closed-form `masrClosed`
(`Eq. (28)`, `L873–882`) when `0 < ρ`. -/
theorem masrOperational_eq_masrClosed {M K L τt : ℕ} (N : ℕ) (ρ ρt : ℝ)
    (β : Fin M → Fin K → ℝ) {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    {S W : Fin M → Finset (Fin K)} (hP : IsUEPartition S W) (hN : ∀ m, (S m).card < N)
    (d lam : ℝ) (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) (μxc : Fin K → Measure ℂ) (μxr : Fin M → Fin L → Measure ℂ)
    [∀ k, IsProbabilityMeasure (μxc k)] [∀ m l', IsProbabilityMeasure (μxr m l')]
    (hτ : 0 < τt) (hρt : 0 < ρt) (hρ : 0 < ρ) (hβ : ∀ m k, 0 < β m k)
    (ha : ∀ m, a m ∈ Set.Icc 0 1) (hηc : ∀ m k, 0 ≤ ηc m k) (hηs : ∀ m l', 0 ≤ ηs m l')
    (hxc_mem : ∀ k, MemLp (id : ℂ → ℂ) 2 (μxc k))
    (hxc_mean : ∀ k, ∫ w : ℂ, w ∂μxc k = 0) (hxc_var : ∀ k, ∫ w : ℂ, ‖w‖ ^ 2 ∂μxc k = 1)
    (hxr_mem : ∀ m l', MemLp (id : ℂ → ℂ) 2 (μxr m l'))
    (hxr_mean : ∀ m l', ∫ w : ℂ, w ∂μxr m l' = 0)
    (hxr_var : ∀ m l', ∫ w : ℂ, ‖w‖ ^ 2 ∂μxr m l' = 1) (l : Fin L) :
    masrOperational N ρ ρt β Φ S W d lam θ a ηc ηs μxc μxr l =
      masrClosed d lam S W N θ a ηc ηs (fun m k ↦ mmseGain (τt : ℝ) ρt (β m k)) l := by
  rw [masrOperational_def,
    pAveSenDSPattern_eq_pAveSenDS τt N ρ d lam θ a ηs μxc μxr l hρ.le (fun m ↦ (ha m).2)
      (fun m ↦ hηs m l) hxr_mem hxr_mean hxr_var,
    pAveComPattern_eq_pAveComClosed N ρ ρt β hΦ hP hN d lam (fun m ↦ θ m l) a ηc μxc μxr
      hτ hρt hρ.le hβ (fun m ↦ (ha m).1) hηc hxc_mem hxc_mean hxc_var,
    pAveSenDSTPattern_eq_pAveSenDST τt N ρ d lam θ a ηs μxc μxr hρ.le (fun m ↦ (ha m).2) hηs
      hxr_mem hxr_mean hxr_var l,
    pAveSenDS_def, pAveComClosed_def, pAveSenDST_def, masrClosed_def, ← mul_add,
    show ρ * (N : ℝ) ^ 2 * ∑ m : Fin M, (1 - a m) * ηs m l =
      ρ * ∑ m : Fin M, (1 - a m) * (N : ℝ) ^ 2 * ηs m l from by
    rw [mul_assoc]; exact congrArg (ρ * ·) (by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring)]
  exact mul_div_mul_left _ _ hρ.ne'

/-- Paper's literal Eq. `(28)` (`L881`, `eq:MASR1`) using `|a_N^†(θ_{t,ml}) a_N^†(θ_{t,ml'})|²`
with the conjugation typo on the second steering vector. -/
noncomputable def masrPaperEq28 {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) (γ : Fin M → Fin K → ℝ) (l : Fin L) : ℝ :=
  (∑ m : Fin M, (1 - a m) * (N : ℝ) ^ 2 * ηs m l) /
    (∑ m : Fin M, ∑ k : Fin K, a m * ηc m k * γ m k * νCoeff S W N m k +
      ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
        (1 - a m) * ηs m l' * ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ
          star (ulaResponse d lam (θ m l') N)‖ ^ 2)

lemma masrPaperEq28_def {M K L : ℕ} (d lam : ℝ) (S W : Fin M → Finset (Fin K)) (N : ℕ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ηc : Fin M → Fin K → ℝ)
    (ηs : Fin M → Fin L → ℝ) (γ : Fin M → Fin K → ℝ) (l : Fin L) :
    masrPaperEq28 d lam S W N θ a ηc ηs γ l =
      (∑ m : Fin M, (1 - a m) * (N : ℝ) ^ 2 * ηs m l) /
        (∑ m : Fin M, ∑ k : Fin K, a m * ηc m k * γ m k * νCoeff S W N m k +
          ∑ m : Fin M, ∑ l' ∈ Finset.univ.erase l,
            (1 - a m) * ηs m l' * ‖star (ulaResponse d lam (θ m l) N) ⬝ᵥ
              star (ulaResponse d lam (θ m l') N)‖ ^ 2) := (rfl)

/-- Genuine `M = 2, K = 1, L = 2, N = 2, d = 1, lam = 4` counterexample disproving the paper's
literal Eq. `(28)` (`L881`) conjugation typo: `masrClosed = 4` whereas `masrPaperEq28 = 4 / 5`. -/
theorem exists_eq28_transpose_counterexample :
    ∃ (β : Fin 2 → Fin 1 → ℝ) (Φ : Matrix (Fin 1) (Fin 1) ℂ) (S W : Fin 2 → Finset (Fin 1))
      (θ : Fin 2 → Fin 2 → ℝ) (a : Fin 2 → ℝ) (ηc : Fin 2 → Fin 1 → ℝ)
      (ηs : Fin 2 → Fin 2 → ℝ) (μxc : Fin 1 → Measure ℂ) (μxr : Fin 2 → Fin 2 → Measure ℂ),
      IsUEPartition S W ∧ (∀ m, (S m).card < 2) ∧ Φᴴ * Φ = 1 ∧ (∀ m k, 0 < β m k) ∧
      (∀ m, a m ∈ Set.Icc 0 1) ∧ (∀ m k, 0 ≤ ηc m k) ∧ (∀ m l, 0 ≤ ηs m l) ∧
      IsPowerFeasible S W 2 (fun m k ↦ mmseGain 1 1 (β m k)) a ηc ηs ∧
      (∀ k, IsProbabilityMeasure (μxc k) ∧ MemLp (id : ℂ → ℂ) 2 (μxc k) ∧
        ∫ w : ℂ, w ∂μxc k = 0 ∧ ∫ w : ℂ, ‖w‖ ^ 2 ∂μxc k = 1) ∧
      (∀ m l, IsProbabilityMeasure (μxr m l) ∧ MemLp (id : ℂ → ℂ) 2 (μxr m l) ∧
        ∫ w : ℂ, w ∂μxr m l = 0 ∧ ∫ w : ℂ, ‖w‖ ^ 2 ∂μxr m l = 1) ∧
      (∀ l : Fin 2,
        masrClosed 1 4 S W 2 θ a ηc ηs (fun m k ↦ mmseGain 1 1 (β m k)) l = 4 ∧
        masrPaperEq28 1 4 S W 2 θ a ηc ηs (fun m k ↦ mmseGain 1 1 (β m k)) l = 4 / 5 ∧
        masrOperational 2 1 1 β Φ S W 1 4 θ a ηc ηs μxc μxr l ≠
          masrPaperEq28 1 4 S W 2 θ a ηc ηs (fun m k ↦ mmseGain 1 1 (β m k)) l) := by
  let β : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
  let Φ : Matrix (Fin 1) (Fin 1) ℂ := 1
  let S : Fin 2 → Finset (Fin 1) := fun _ ↦ {0}
  let W : Fin 2 → Finset (Fin 1) := fun _ ↦ ∅
  let θ : Fin 2 → Fin 2 → ℝ := fun _ l ↦ if l = 0 then Real.pi / 2 else -(Real.pi / 2)
  let a : Fin 2 → ℝ := ![1, 0]
  let ηc : Fin 2 → Fin 1 → ℝ := fun m _ ↦ if m = 0 then 1 / 2 else 0
  let ηs : Fin 2 → Fin 2 → ℝ := fun m _ ↦ if m = 1 then 1 / 4 else 0
  let μsym : Measure ℂ :=
    (2⁻¹ : ℝ≥0∞) • Measure.dirac (1 : ℂ) + (2⁻¹ : ℝ≥0∞) • Measure.dirac (-1 : ℂ)
  have hd {E : Type} [NormedAddCommGroup E] (c : ℂ) (f : ℂ → E) :
      Integrable f ((2⁻¹ : ℝ≥0∞) • Measure.dirac c) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have hint_sym {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (f : ℂ → E) : ∫ w, f w ∂μsym = (2⁻¹ : ℝ) • f 1 + (2⁻¹ : ℝ) • f (-1) := by
    dsimp only [μsym]
    rw [integral_add_measure (hd 1 f) (hd (-1) f), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]; simp [ENNReal.toReal_inv]
  have hprob : IsProbabilityMeasure μsym := ⟨by simp [μsym, ENNReal.inv_two_add_inv_two]⟩
  have hmem : MemLp (id : ℂ → ℂ) 2 μsym :=
    (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2
      ((hd 1 _).add_measure (hd (-1) _))
  have hmean : ∫ w : ℂ, w ∂μsym = 0 := by rw [hint_sym]; norm_num [Complex.real_smul]
  have hvar : ∫ w : ℂ, ‖w‖ ^ 2 ∂μsym = 1 := by rw [hint_sym]; norm_num
  let μxc : Fin 1 → Measure ℂ := fun _ ↦ μsym
  let μxr : Fin 2 → Fin 2 → Measure ℂ := fun _ _ ↦ μsym
  have hP : IsUEPartition S W := by rw [isUEPartition_iff]; intro _; constructor <;> decide
  have hN : ∀ m : Fin 2, (S m).card < 2 := fun _ ↦ by decide
  have hΦ : Φᴴ * Φ = 1 := by simp [Φ]
  have hβ : ∀ m k, 0 < β m k := fun _ _ ↦ zero_lt_one
  have ha : ∀ m, a m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ by fin_cases m <;> norm_num [a]
  have hηc : ∀ m k, 0 ≤ ηc m k := fun m _ ↦ by fin_cases m <;> norm_num [ηc]
  have hηs : ∀ m l, 0 ≤ ηs m l := fun m _ ↦ by fin_cases m <;> norm_num [ηs]
  have hγ : ∀ m k, mmseGain 1 1 (β m k) = 1 / 2 := fun _ _ ↦ by
    simp [β, mmseGain_def]; norm_num
  have hu_pos : ulaResponse 1 4 (Real.pi / 2) 2 = ![1, Complex.I] := by
    ext n; fin_cases n
    · simp [ulaResponse_apply]
    · simp only [ulaResponse_apply, Nat.cast_one, Real.sin_pi_div_two]
      rw [mul_comm Complex.I, show (2 * Real.pi * 1 / 4 * 1 * 1 : ℝ) = Real.pi / 2 by ring,
        Complex.exp_ofReal_mul_I]
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hu_neg : ulaResponse 1 4 (-(Real.pi / 2)) 2 = ![1, -Complex.I] := by
    ext n; fin_cases n
    · simp [ulaResponse_apply]
    · simp only [ulaResponse_apply, Nat.cast_one, Real.sin_neg, Real.sin_pi_div_two]
      rw [mul_comm Complex.I, show (2 * Real.pi * 1 / 4 * 1 * -1 : ℝ) = -(Real.pi / 2) by ring,
        Complex.exp_ofReal_mul_I]
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hcross_true1 :
      star (ulaResponse 1 4 (Real.pi / 2) 2) ⬝ᵥ ulaResponse 1 4 (-(Real.pi / 2)) 2 = 0 := by
    rw [hu_pos, hu_neg, dotProduct, Fin.sum_univ_two]; simp
  have hcross_true2 :
      star (ulaResponse 1 4 (-(Real.pi / 2)) 2) ⬝ᵥ ulaResponse 1 4 (Real.pi / 2) 2 = 0 := by
    rw [hu_pos, hu_neg, dotProduct, Fin.sum_univ_two]; simp
  have hcross_eq28_1 :
      star (ulaResponse 1 4 (Real.pi / 2) 2) ⬝ᵥ
        star (ulaResponse 1 4 (-(Real.pi / 2)) 2) = 2 := by
    rw [hu_pos, hu_neg, dotProduct, Fin.sum_univ_two]; simp; norm_num
  have hcross_eq28_2 :
      star (ulaResponse 1 4 (-(Real.pi / 2)) 2) ⬝ᵥ
        star (ulaResponse 1 4 (Real.pi / 2) 2) = 2 := by
    rw [hu_pos, hu_neg, dotProduct, Fin.sum_univ_two]; simp; norm_num
  have he0 : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  have he1 : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
  refine ⟨β, Φ, S, W, θ, a, ηc, ηs, μxc, μxr, hP, hN, hΦ, hβ, ha, hηc, hηs, ?_,
    fun _ ↦ ⟨hprob, hmem, hmean, hvar⟩, fun _ _ ↦ ⟨hprob, hmem, hmean, hvar⟩, ?_⟩
  · rw [isPowerFeasible_iff]
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
    · fin_cases m
      · simp [cAPPowerSum_def, νCoeff_def, S, W, ηc, a, hγ]; norm_num
      · simp [cAPPowerSum_def, νCoeff_def, S, W, ηc, a]
    · fin_cases m <;> simp [sAPPowerSum_def, ηs, a]; norm_num
  · intro l
    have : ∀ j : Fin 1, IsProbabilityMeasure (μxc j) := fun _ ↦ hprob
    have : ∀ m l', IsProbabilityMeasure (μxr m l') := fun _ _ ↦ hprob
    have hop := masrOperational_eq_masrClosed 2 1 1 β hΦ hP hN 1 4 θ a ηc ηs μxc μxr
      one_pos one_pos one_pos hβ ha hηc hηs (fun _ ↦ hmem) (fun _ ↦ hmean) (fun _ ↦ hvar)
      (fun _ _ ↦ hmem) (fun _ _ ↦ hmean) (fun _ _ ↦ hvar) l
    rw [Nat.cast_one] at hop
    have hclosed : masrClosed 1 4 S W 2 θ a ηc ηs (fun m k ↦ mmseGain 1 1 (β m k)) l = 4 := by
      rcases (by fin_cases l <;> simp : l = 0 ∨ l = 1) with rfl | rfl
      · rw [masrClosed_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one,
          Fin.sum_univ_one, he0, Finset.sum_singleton, Finset.sum_singleton]
        simp only [θ, a, ηc, ηs, hγ, νCoeff_def, S, W, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Nat.cast_ofNat]
        rw [hcross_true1]; norm_num
      · rw [masrClosed_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_one,
          Fin.sum_univ_one, he1, Finset.sum_singleton, Finset.sum_singleton]
        simp only [θ, a, ηc, ηs, hγ, νCoeff_def, S, W, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Nat.cast_ofNat]
        rw [hcross_true2]; norm_num
    have hpaper : masrPaperEq28 1 4 S W 2 θ a ηc ηs (fun m k ↦ mmseGain 1 1 (β m k)) l = 4 / 5 := by
      rcases (by fin_cases l <;> simp : l = 0 ∨ l = 1) with rfl | rfl
      · rw [masrPaperEq28_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
          Fin.sum_univ_one, Fin.sum_univ_one, he0, Finset.sum_singleton, Finset.sum_singleton]
        simp only [θ, a, ηc, ηs, hγ, νCoeff_def, S, W, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Nat.cast_ofNat]
        rw [hcross_eq28_1]; norm_num
      · rw [masrPaperEq28_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two,
          Fin.sum_univ_one, Fin.sum_univ_one, he1, Finset.sum_singleton, Finset.sum_singleton]
        simp only [θ, a, ηc, ηs, hγ, νCoeff_def, S, W, Fin.isValue, Fin.reduceEq, ↓reduceIte,
          one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          Nat.cast_ofNat]
        rw [hcross_eq28_2]; norm_num
    refine ⟨hclosed, hpaper, ?_⟩
    rw [hop, hclosed, hpaper]; norm_num

end Papers.arxiv_2404_17263
