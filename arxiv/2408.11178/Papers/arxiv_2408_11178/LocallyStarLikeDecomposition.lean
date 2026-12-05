module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Bian, Jeroen S. W. Lamb, Tiago
   Pereira, "Mean-field and Fluctuations for Hub Dynamics in Heterogeneous Random Networks",
   arXiv:2408.11178, https://arxiv.org/abs/2408.11178, DOI:
   https://doi.org/10.1007/s00220-025-05335-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11178.StarDecomposition

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Four-Term Hub Fluctuation Decomposition on Locally Star-Like Networks

Defines the four fluctuation components `lslZetaD` (decoupling), `lslZetaC` (non-low-degree
neighbors), `lslZetaH` (high Fourier modes), and `lslZetaL` (low Fourier modes) on a
$(\Delta, \delta, \nu)$-locally star-like network, proves the exact four-term decomposition of
`hubFluctuation`, and establishes the decoupling (`lemma:zeta_i1`), non-low-degree neighbor
(`lemma:zeta_i2`), and high-Fourier-mode (`lemma:zeta_i3`) bounds.

## Main declarations

* **Four-term decomposition**: `lslZetaD`, `lslZetaC`, `lslZetaH`, `lslZetaL`,
  `hubFluctuation_eq_zetaD_add_zetaC_add_shadow`,
  `hubFluctuation_eq_zetaD_add_zetaC_add_zetaH_add_zetaL`.
* **First three fluctuation estimates**: `abs_lslZetaD_le_mul`, `abs_lslZetaD_le` (`lemma:zeta_i1`),
  `abs_lslZetaC_le` (`lemma:zeta_i2`), `norm_lslZetaH_le` (`lemma:zeta_i3`).

## Source correspondence

Formalizes Section 2.2.1 (`(decoupling)`, `(non ldn)`, `(HFM)`, `(LFM)`, `lemma:zeta_i1`,
`lemma:zeta_i2`, `lemma:zeta_i3`) of `reduction_CMP_f2.tex`.
-/

public section

open scoped Real NNReal Topology

namespace Papers.arxiv_2408_11178

open MeasureTheory Filter Complex SimpleGraph

/-! ## Section 1: Graph Degree Bounds and Fourier Series Tail Helpers -/

section GraphHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Every hub `i ∈ hubSet G Δ` of a `(Δ, δ, ν)`-locally star-like graph has at least `ν * Δ`
neighbors in `lowDegSet G δ`. -/
theorem card_inter_lowDegSet_ge {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ δ : ℕ} {ν : ℝ} (hG : IsLocallyStarLike G Δ δ ν) (hΔ : 1 ≤ Δ) (hν : 0 ≤ ν)
    {i : V} (hi : i ∈ hubSet G Δ) :
    ν * (Δ : ℝ) ≤ ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ) := by
  have hdeg : 0 < G.degree i := lt_of_lt_of_le (by omega) (mem_hubSet.mp hi)
  have hΔle : (Δ : ℝ) ≤ (G.degree i : ℝ) := by exact_mod_cast mem_hubSet.mp hi
  have hνle : ν ≤ starLikeIndexAt G δ i := (isLocallyStarLike_def G Δ δ ν).mp hG i hi
  calc ν * (Δ : ℝ)
      ≤ ν * (G.degree i : ℝ) := mul_le_mul_of_nonneg_left hΔle hν
    _ ≤ starLikeIndexAt G δ i * (G.degree i : ℝ) :=
        mul_le_mul_of_nonneg_right hνle (Nat.cast_nonneg _)
    _ = ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ) :=
        starLikeIndexAt_mul_degree hdeg

/-- Every hub `i ∈ hubSet G Δ` of a `(Δ, δ, ν)`-locally star-like graph with `1 ≤ Δ` and `0 < ν`
has at least one neighbor in `lowDegSet G δ`. -/
theorem inter_lowDegSet_nonempty {G : SimpleGraph V} [DecidableRel G.Adj]
    {Δ δ : ℕ} {ν : ℝ} (hG : IsLocallyStarLike G Δ δ ν) (hΔ : 1 ≤ Δ) (hν : 0 < ν)
    {i : V} (hi : i ∈ hubSet G Δ) : (G.neighborFinset i ∩ lowDegSet G δ).Nonempty := by
  have hpos : (0 : ℝ) < ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ) :=
    lt_of_lt_of_le (mul_pos hν (Nat.cast_pos.mpr (by omega)))
      (card_inter_lowDegSet_ge hG hΔ hν.le hi)
  exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)

theorem effCoupling_nonneg {G : SimpleGraph V} [DecidableRel G.Adj]
    (δ : ℕ) {α : ℝ} (hα : 0 ≤ α) (i : V) : 0 ≤ effCoupling G δ α i := by
  rw [effCoupling_def]; positivity

theorem effCoupling_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (δ : ℕ) {α : ℝ} (hα : 0 ≤ α) (i : V) : effCoupling G δ α i ≤ α := by
  rw [effCoupling_def]
  have hfrac : ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ) / (G.maxDegree : ℝ) ≤ 1 := by
    by_cases hM : G.maxDegree = 0
    · simp [hM]
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM))]
      exact_mod_cast (Finset.card_le_card Finset.inter_subset_left).trans <|
        (G.card_neighborFinset_eq_degree i).le.trans (G.degree_le_maxDegree i)
  exact (mul_le_mul_of_nonneg_left hfrac hα).trans_eq (mul_one α)

end GraphHelpers

section ModeAndSeriesHelpers

private lemma norm_fourier_apply (n : ℤ) (x : UnitAddCircle) : ‖fourier n x‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

private lemma norm_modeDiff_le_two {V : Type*} {S : Finset V} (hS : S.Nonempty)
    {m : Measure UnitAddCircle} [IsProbabilityMeasure m] (u : V → UnitAddCircle) (n : ℤ) :
    ‖((S.card : ℂ)⁻¹ * ∑ j ∈ S, fourier n (u j) - ∫ y : UnitAddCircle, fourier n y ∂m)‖ ≤ 2 := by
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have h1 : ‖(S.card : ℂ)⁻¹ * ∑ j ∈ S, fourier n (u j)‖ ≤ 1 := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc (S.card : ℝ)⁻¹ * ‖∑ j ∈ S, fourier n (u j)‖
        ≤ (S.card : ℝ)⁻¹ * ∑ j ∈ S, ‖fourier n (u j)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = (S.card : ℝ)⁻¹ * (S.card : ℝ) := by simp
      _ = 1 := inv_mul_cancel₀ hSpos.ne'
  have h2 : ‖∫ y : UnitAddCircle, fourier n y ∂m‖ ≤ 1 :=
    (norm_integral_le_integral_norm _).trans_eq (by simp)
  exact (norm_sub_le _ _).trans (by linarith)

private lemma real_abs_int_eq_natAbs (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma sum_Icc_inv_sq_le {D N : ℕ} (hD : 1 ≤ D) :
    ∑ k ∈ Finset.Icc (D + 1) N, ((k : ℝ) ^ 2)⁻¹ ≤ (D : ℝ)⁻¹ := by
  by_cases hDN : D ≤ N
  · suffices h : ∑ k ∈ Finset.Icc (D + 1) N, ((k : ℝ) ^ 2)⁻¹ ≤ (D : ℝ)⁻¹ - (N : ℝ)⁻¹ from
      h.trans (sub_le_self _ (by positivity))
    induction N, hDN using Nat.le_induction with
    | base => simp
    | succ m _ ih =>
      have hsplit : Finset.Icc (D + 1) (m + 1) = insert (m + 1) (Finset.Icc (D + 1) m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hstep : (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast
        rw [inv_sub_inv hmpos.ne' (by positivity), inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  · simp [Finset.Icc_eq_empty (by omega : ¬ D + 1 ≤ N)]

private lemma sum_Icc_one_inv_sq_le (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, ((m : ℝ) ^ 2)⁻¹ ≤ Real.pi ^ 2 / 6 := by
  have hzeta : HasSum (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) (Real.pi ^ 2 / 6) := by
    simpa [one_div] using hasSum_zeta_two
  exact (hzeta.summable.sum_le_tsum (Finset.Icc 1 N) (fun _ _ ↦ by positivity)).trans_eq
    hzeta.tsum_eq

private lemma sum_Icc_inv_sq_int_le (a b : ℕ) :
    ∑ z ∈ (Finset.Icc (-(b : ℤ)) b).filter fun z ↦ a ≤ z.natAbs, ((z : ℝ) ^ 2)⁻¹ ≤
      2 * ∑ k ∈ Finset.Icc a b, ((k : ℝ) ^ 2)⁻¹ := by
  let S := (Finset.Icc (-(b : ℤ)) b).filter fun z ↦ a ≤ z.natAbs
  let φ : ℤ → ℕ × Bool := fun z ↦ (z.natAbs, 0 ≤ z)
  have hinj : Set.InjOn φ (S : Set ℤ) := fun z₁ _ z₂ _ heq ↦ by
    have ha' : z₁.natAbs = z₂.natAbs := congrArg Prod.fst heq
    have hs : (0 ≤ z₁) ↔ (0 ≤ z₂) := by simpa [φ] using congrArg Prod.snd heq
    omega
  have hsub : S.image φ ⊆ Finset.Icc a b ×ˢ (Finset.univ : Finset Bool) := by
    intro q hq; rcases Finset.mem_image.mp hq with ⟨z, hz, rfl⟩
    have hz1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hz).1
    have hz2 : a ≤ z.natAbs := (Finset.mem_filter.mp hz).2
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hz2, by dsimp [φ]; omega⟩, Finset.mem_univ _⟩
  have hsq : ∀ z : ℤ, ((z : ℝ) ^ 2)⁻¹ = ((z.natAbs : ℝ) ^ 2)⁻¹ := fun z ↦ by
    rw [← sq_abs (z : ℝ), real_abs_int_eq_natAbs]
  calc ∑ z ∈ S, ((z : ℝ) ^ 2)⁻¹
      = ∑ z ∈ S, (((φ z).1 : ℝ) ^ 2)⁻¹ := Finset.sum_congr rfl fun z _ ↦ hsq z
    _ = ∑ q ∈ S.image φ, ((q.1 : ℝ) ^ 2)⁻¹ :=
        (Finset.sum_image (f := fun q : ℕ × Bool ↦ ((q.1 : ℝ) ^ 2)⁻¹) hinj).symm
    _ ≤ ∑ q ∈ Finset.Icc a b ×ˢ (Finset.univ : Finset Bool), ((q.1 : ℝ) ^ 2)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = 2 * ∑ k ∈ Finset.Icc a b, ((k : ℝ) ^ 2)⁻¹ := by
        simp [Finset.sum_product, Finset.mul_sum]

private lemma tsum_norm_torusFourierCoeff_high_le {f : UnitAddCircle × UnitAddCircle → ℝ}
    (hf : IsTorusC4 f) {K : ℝ} (hK : torusC4Norm f ≤ K) (hKpos : 0 ≤ K) {D : ℕ} (hD : 1 ≤ D) :
    ∑' p : {p : ℤ × ℤ // D < p.2.natAbs}, ‖torusFourierCoeff f p.1.1 p.1.2‖ ≤
      K / (12 * Real.pi ^ 2 * (D : ℝ)) := by
  refine Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) fun s ↦ ?_
  let N : ℕ := max (D + 1) (s.sup fun p ↦ max p.1.1.natAbs p.1.2.natAbs)
  let I1 : Finset ℤ := (Finset.Icc (-(N : ℤ)) N).filter fun z ↦ 1 ≤ z.natAbs
  let I2 : Finset ℤ := (Finset.Icc (-(N : ℤ)) N).filter fun z ↦ D + 1 ≤ z.natAbs
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit := (Finset.sum_filter_add_sum_filter_not s (fun p ↦ p.1.1 = 0)
    (fun p ↦ ‖torusFourierCoeff f p.1.1 p.1.2‖)).symm
  have hI2_le : ∑ z ∈ I2, ((z : ℝ) ^ 2)⁻¹ ≤ 2 * (D : ℝ)⁻¹ :=
    (sum_Icc_inv_sq_int_le (D + 1) N).trans <|
      mul_le_mul_of_nonneg_left (sum_Icc_inv_sq_le hD) zero_le_two
  have hI1_le : ∑ z ∈ I1, ((z : ℝ) ^ 2)⁻¹ ≤ 2 * (Real.pi ^ 2 / 6) :=
    (sum_Icc_inv_sq_int_le 1 N).trans <|
      mul_le_mul_of_nonneg_left (sum_Icc_one_inv_sq_le N) zero_le_two
  have hbd₀ : ∑ p ∈ s.filter (fun p ↦ p.1.1 = 0), ‖torusFourierCoeff f p.1.1 p.1.2‖ ≤
      K / (24 * Real.pi ^ 2 * (D : ℝ)) := by
    let s₀ := s.filter fun p ↦ p.1.1 = 0
    have hinj : Set.InjOn (fun p : {p : ℤ × ℤ // D < p.2.natAbs} ↦ p.1.2) (s₀ : Set _) :=
      fun p hp q hq heq ↦ Subtype.ext <| Prod.ext
        ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) heq
    have hsub : s₀.image (fun p ↦ p.1.2) ⊆ I2 := by
      intro z hz; rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
      have hsup : p.1.2.natAbs ≤ N := (le_max_right _ _).trans <|
        (Finset.le_sup (f := fun r : {r : ℤ × ℤ // D < r.2.natAbs} ↦
          max r.1.1.natAbs r.1.2.natAbs) (Finset.mem_filter.mp hp).1).trans (le_max_right _ _)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, p.2⟩
    have hpt : ∀ p ∈ s₀, ‖torusFourierCoeff f p.1.1 p.1.2‖ ≤
        (K / (2 * Real.pi) ^ 4) * ((p.1.2 : ℝ) ^ 2)⁻¹ := fun p hp ↦ by
      have hp0 : p.1.1 = 0 := (Finset.mem_filter.mp hp).2
      have hp2ne : p.1.2 ≠ 0 := by intro h0; have := p.2; simp [h0] at this
      have h1 : (1 : ℝ) ≤ (p.1.2 : ℝ) ^ 2 := by
        rw [← sq_abs (p.1.2 : ℝ), real_abs_int_eq_natAbs]
        have : (1 : ℝ) ≤ (p.1.2.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hp2ne
        nlinarith
      rw [hp0]
      calc ‖torusFourierCoeff f 0 p.1.2‖
          ≤ torusC4Norm f / ((2 * Real.pi) ^ 4 * (p.1.2 : ℝ) ^ 4) :=
            hf.norm_torusFourierCoeff_zero_right_le hp2ne
        _ ≤ K / ((2 * Real.pi) ^ 4 * (p.1.2 : ℝ) ^ 4) := by gcongr
        _ ≤ K / ((2 * Real.pi) ^ 4 * (p.1.2 : ℝ) ^ 2) := by
            have : (p.1.2 : ℝ) ^ 2 ≤ (p.1.2 : ℝ) ^ 4 := by nlinarith
            gcongr
        _ = (K / (2 * Real.pi) ^ 4) * ((p.1.2 : ℝ) ^ 2)⁻¹ := by
            rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]; ring
    calc ∑ p ∈ s₀, ‖torusFourierCoeff f p.1.1 p.1.2‖
        ≤ ∑ p ∈ s₀, (K / (2 * Real.pi) ^ 4) * ((p.1.2 : ℝ) ^ 2)⁻¹ := Finset.sum_le_sum hpt
      _ = ∑ z ∈ s₀.image (fun p : {p : ℤ × ℤ // D < p.2.natAbs} ↦ p.1.2),
            (K / (2 * Real.pi) ^ 4) * ((z : ℝ) ^ 2)⁻¹ :=
          (Finset.sum_image (f := fun z : ℤ ↦ (K / (2 * Real.pi) ^ 4) * ((z : ℝ) ^ 2)⁻¹)
            hinj).symm
      _ ≤ ∑ z ∈ I2, (K / (2 * Real.pi) ^ 4) * ((z : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (K / (2 * Real.pi) ^ 4) * ∑ z ∈ I2, ((z : ℝ) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ (K / (2 * Real.pi) ^ 4) * (2 * (D : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hI2_le (by positivity)
      _ ≤ K / (24 * Real.pi ^ 2 * (D : ℝ)) := by
          have hpi_sq : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
          have h8 : 24 * Real.pi ^ 2 * (D : ℝ) ≤ 8 * Real.pi ^ 4 * (D : ℝ) :=
            mul_le_mul_of_nonneg_right (by nlinarith) hDpos.le
          have heq : K / (2 * Real.pi) ^ 4 * (2 * (D : ℝ)⁻¹) =
              K * (8 * Real.pi ^ 4 * (D : ℝ))⁻¹ := by field_simp; ring
          rw [heq, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h8) hKpos
  have hbd₁ : ∑ p ∈ s.filter (fun p ↦ ¬ p.1.1 = 0), ‖torusFourierCoeff f p.1.1 p.1.2‖ ≤
      K / (24 * Real.pi ^ 2 * (D : ℝ)) := by
    let s₁ := s.filter fun p ↦ ¬ p.1.1 = 0
    have hinj : Set.InjOn (Subtype.val : {p : ℤ × ℤ // D < p.2.natAbs} → ℤ × ℤ) (s₁ : Set _) :=
      fun _ _ _ _ h ↦ Subtype.ext h
    have hsub : s₁.image Subtype.val ⊆ I1 ×ˢ I2 := by
      intro q hq; rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      have hps : p ∈ s := (Finset.mem_filter.mp hp).1
      have hp1ne : p.1.1 ≠ 0 := (Finset.mem_filter.mp hp).2
      have hsup1 : p.1.1.natAbs ≤ N := (le_max_left _ _).trans <|
        (Finset.le_sup (f := fun r : {r : ℤ × ℤ // D < r.2.natAbs} ↦
          max r.1.1.natAbs r.1.2.natAbs) hps).trans (le_max_right _ _)
      have hsup2 : p.1.2.natAbs ≤ N := (le_max_right _ _).trans <|
        (Finset.le_sup (f := fun r : {r : ℤ × ℤ // D < r.2.natAbs} ↦
          max r.1.1.natAbs r.1.2.natAbs) hps).trans (le_max_right _ _)
      exact Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Int.natAbs_pos.mpr hp1ne⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, p.2⟩⟩
    have hpt : ∀ p ∈ s₁, ‖torusFourierCoeff f p.1.1 p.1.2‖ ≤
        (K / (2 * Real.pi) ^ 4) * ((p.1.1 : ℝ) ^ 2)⁻¹ * ((p.1.2 : ℝ) ^ 2)⁻¹ := fun p hp ↦ by
      have hp1ne : p.1.1 ≠ 0 := (Finset.mem_filter.mp hp).2
      have hp2ne : p.1.2 ≠ 0 := by intro h0; have := p.2; simp [h0] at this
      calc ‖torusFourierCoeff f p.1.1 p.1.2‖
          ≤ torusC4Norm f / ((2 * Real.pi) ^ 4 * (p.1.1 : ℝ) ^ 2 * (p.1.2 : ℝ) ^ 2) :=
            hf.norm_torusFourierCoeff_ne_zero_le hp1ne hp2ne
        _ ≤ K / ((2 * Real.pi) ^ 4 * (p.1.1 : ℝ) ^ 2 * (p.1.2 : ℝ) ^ 2) := by gcongr
        _ = (K / (2 * Real.pi) ^ 4) * ((p.1.1 : ℝ) ^ 2)⁻¹ * ((p.1.2 : ℝ) ^ 2)⁻¹ := by
            rw [div_eq_mul_inv, mul_inv, mul_inv, div_eq_mul_inv]; ring
    calc ∑ p ∈ s₁, ‖torusFourierCoeff f p.1.1 p.1.2‖
        ≤ ∑ p ∈ s₁, (K / (2 * Real.pi) ^ 4) * ((p.1.1 : ℝ) ^ 2)⁻¹ * ((p.1.2 : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum hpt
      _ = ∑ q ∈ s₁.image Subtype.val,
            (K / (2 * Real.pi) ^ 4) * ((q.1 : ℝ) ^ 2)⁻¹ * ((q.2 : ℝ) ^ 2)⁻¹ :=
          (Finset.sum_image
            (f := fun q : ℤ × ℤ ↦ (K / (2 * Real.pi) ^ 4) * ((q.1 : ℝ) ^ 2)⁻¹ * ((q.2 : ℝ) ^ 2)⁻¹)
            hinj).symm
      _ ≤ ∑ q ∈ I1 ×ˢ I2, (K / (2 * Real.pi) ^ 4) * ((q.1 : ℝ) ^ 2)⁻¹ * ((q.2 : ℝ) ^ 2)⁻¹ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = (K / (2 * Real.pi) ^ 4) * (∑ z ∈ I1, ((z : ℝ) ^ 2)⁻¹) * (∑ z ∈ I2, ((z : ℝ) ^ 2)⁻¹) := by
          rw [Finset.sum_product]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Finset.mul_sum]
      _ ≤ (K / (2 * Real.pi) ^ 4) * (2 * (Real.pi ^ 2 / 6)) * (2 * (D : ℝ)⁻¹) := by
          gcongr
      _ = K / (24 * Real.pi ^ 2 * (D : ℝ)) := by field_simp; ring
  have hhalf : K / (24 * Real.pi ^ 2 * (D : ℝ)) + K / (24 * Real.pi ^ 2 * (D : ℝ)) =
      K / (12 * Real.pi ^ 2 * (D : ℝ)) := by ring
  linarith

end ModeAndSeriesHelpers

/-! ## Section 2: Four-Term Hub Fluctuation Decomposition -/

section Decomposition

variable {V Ω : Type*}

/-- Decoupling fluctuation term `ζ_{i,d}` comparing the coupled low-degree neighbor trajectories
with the shadowing orbit (`thm:loc_star`, `(decoupling)`). -/
noncomputable def lslZetaD [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℕ) (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (θ : Ω → Ω) (α : ℝ) (ω : Ω)
    (x xs : ℕ → V → UnitAddCircle) (i : V) (t : ℕ) : ℝ :=
  (α / (G.maxDegree : ℝ)) *
    ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ,
      (h (θ^[t] ω) (x t i) (x t j) - h (θ^[t] ω) (x t i) (xs t j))

theorem lslZetaD_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℕ) (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (θ : Ω → Ω) (α : ℝ) (ω : Ω)
    (x xs : ℕ → V → UnitAddCircle) (i : V) (t : ℕ) :
    lslZetaD G δ h θ α ω x xs i t =
      (α / (G.maxDegree : ℝ)) *
        ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ,
          (h (θ^[t] ω) (x t i) (x t j) - h (θ^[t] ω) (x t i) (xs t j)) := by rfl

/-- Non-low-degree neighbor fluctuation term `ζ_{i,c}` gathering neighbors of `i` outside
`lowDegSet G δ` (`thm:loc_star`, `(non ldn)`). -/
noncomputable def lslZetaC [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℕ) (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (θ : Ω → Ω) (α : ℝ) (ω : Ω)
    (x : ℕ → V → UnitAddCircle) (i : V) (t : ℕ) : ℝ :=
  (α / (G.maxDegree : ℝ)) *
    ∑ j ∈ G.neighborFinset i \ lowDegSet G δ, h (θ^[t] ω) (x t i) (x t j)

theorem lslZetaC_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℕ) (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (θ : Ω → Ω) (α : ℝ) (ω : Ω)
    (x : ℕ → V → UnitAddCircle) (i : V) (t : ℕ) :
    lslZetaC G δ h θ α ω x i t =
      (α / (G.maxDegree : ℝ)) *
        ∑ j ∈ G.neighborFinset i \ lowDegSet G δ, h (θ^[t] ω) (x t i) (x t j) := by rfl

/-- High Fourier mode (`|n₂| > D`) fluctuation term `ζ_{i,h}` at hub `i`
(`thm:loc_star`, `(HFM)`). -/
noncomputable def lslZetaH [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℕ) (m : Measure UnitAddCircle) (h : Ω → UnitAddCircle → UnitAddCircle → ℝ)
    (θ : Ω → Ω) (α : ℝ) (ω : Ω) (x xs : ℕ → V → UnitAddCircle) (D : ℕ) (i : V) (t : ℕ) : ℂ :=
  (effCoupling G δ α i : ℂ) *
    ∑' p : {p : ℤ × ℤ // D < p.2.natAbs},
      torusFourierCoeff (fun q ↦ h (θ^[t] ω) q.1 q.2) p.1.1 p.1.2 * fourier p.1.1 (x t i) *
        (((G.neighborFinset i ∩ lowDegSet G δ).card : ℂ)⁻¹ *
          ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ, fourier p.1.2 (xs t j) -
          ∫ y : UnitAddCircle, fourier p.1.2 y ∂m)

theorem lslZetaH_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℕ) (m : Measure UnitAddCircle) (h : Ω → UnitAddCircle → UnitAddCircle → ℝ)
    (θ : Ω → Ω) (α : ℝ) (ω : Ω) (x xs : ℕ → V → UnitAddCircle) (D : ℕ) (i : V) (t : ℕ) :
    lslZetaH G δ m h θ α ω x xs D i t =
      (effCoupling G δ α i : ℂ) *
        ∑' p : {p : ℤ × ℤ // D < p.2.natAbs},
          torusFourierCoeff (fun q ↦ h (θ^[t] ω) q.1 q.2) p.1.1 p.1.2 * fourier p.1.1 (x t i) *
            (((G.neighborFinset i ∩ lowDegSet G δ).card : ℂ)⁻¹ *
              ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ, fourier p.1.2 (xs t j) -
              ∫ y : UnitAddCircle, fourier p.1.2 y ∂m) := by rfl

/-- Low Fourier mode (`1 ≤ |n₂| ≤ D`) fluctuation term `ζ_{i,ℓ}` at hub `i`
(`thm:loc_star`, `(LFM)`). -/
noncomputable def lslZetaL [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℕ) (m : Measure UnitAddCircle) (h : Ω → UnitAddCircle → UnitAddCircle → ℝ)
    (θ : Ω → Ω) (α : ℝ) (ω : Ω) (x xs : ℕ → V → UnitAddCircle) (D : ℕ) (i : V) (t : ℕ) : ℂ :=
  (effCoupling G δ α i : ℂ) *
    ∑' p : {p : ℤ × ℤ // 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ D},
      torusFourierCoeff (fun q ↦ h (θ^[t] ω) q.1 q.2) p.1.1 p.1.2 * fourier p.1.1 (x t i) *
        (((G.neighborFinset i ∩ lowDegSet G δ).card : ℂ)⁻¹ *
          ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ, fourier p.1.2 (xs t j) -
          ∫ y : UnitAddCircle, fourier p.1.2 y ∂m)

theorem lslZetaL_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (δ : ℕ) (m : Measure UnitAddCircle) (h : Ω → UnitAddCircle → UnitAddCircle → ℝ)
    (θ : Ω → Ω) (α : ℝ) (ω : Ω) (x xs : ℕ → V → UnitAddCircle) (D : ℕ) (i : V) (t : ℕ) :
    lslZetaL G δ m h θ α ω x xs D i t =
      (effCoupling G δ α i : ℂ) *
        ∑' p : {p : ℤ × ℤ // 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ D},
          torusFourierCoeff (fun q ↦ h (θ^[t] ω) q.1 q.2) p.1.1 p.1.2 * fourier p.1.1 (x t i) *
            (((G.neighborFinset i ∩ lowDegSet G δ).card : ℂ)⁻¹ *
              ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ, fourier p.1.2 (xs t j) -
              ∫ y : UnitAddCircle, fourier p.1.2 y ∂m) := by rfl

/-- Real pre-Fourier decomposition of `hubFluctuation` into `lslZetaD + lslZetaC` plus the
shadowing empirical deviation on `G.neighborFinset i ∩ lowDegSet G δ`. -/
theorem hubFluctuation_eq_zetaD_add_zetaC_add_shadow [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ) (m : Measure UnitAddCircle)
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (θ : Ω → Ω) (α : ℝ) (ω : Ω)
    (x xs : ℕ → V → UnitAddCircle) {i : V} (hS : (G.neighborFinset i ∩ lowDegSet G δ).Nonempty)
    (t : ℕ) :
    hubFluctuation G δ m h α (θ^[t] ω) (x t) i =
      lslZetaD G δ h θ α ω x xs i t + lslZetaC G δ h θ α ω x i t +
        effCoupling G δ α i *
          (((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ)⁻¹ *
              ∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ, h (θ^[t] ω) (x t i) (xs t j) -
            ∫ y : UnitAddCircle, h (θ^[t] ω) (x t i) y ∂m) := by
  have hS0 : ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [hubFluctuation_def, lslZetaD_def, lslZetaC_def, effCoupling_def]
  have hdisj : Disjoint (G.neighborFinset i ∩ lowDegSet G δ)
      (G.neighborFinset i \ lowDegSet G δ) :=
    Finset.disjoint_left.mpr fun _ hj1 hj2 ↦
      (Finset.mem_sdiff.mp hj2).2 (Finset.mem_inter.mp hj1).2
  have hunion : (G.neighborFinset i ∩ lowDegSet G δ) ∪ (G.neighborFinset i \ lowDegSet G δ) =
      G.neighborFinset i := by
    ext j; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hpart : ∑ j ∈ G.neighborFinset i, h (θ^[t] ω) (x t i) (x t j) =
      (∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ, h (θ^[t] ω) (x t i) (x t j)) +
      (∑ j ∈ G.neighborFinset i \ lowDegSet G δ, h (θ^[t] ω) (x t i) (x t j)) := by
    rw [← Finset.sum_union hdisj, hunion]
  rw [hpart, Finset.sum_sub_distrib]; field_simp; ring

/-- Exact four-term decomposition of `hubFluctuation` at any hub `i ∈ hubSet G Δ` of a
`(Δ, δ, ν)`-locally star-like graph (`1 ≤ Δ`, `0 < ν`) when the coupling at time `t` is `C⁴` on
`𝕋²` (`thm:loc_star`). -/
theorem hubFluctuation_eq_zetaD_add_zetaC_add_zetaH_add_zetaL [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ δ : ℕ} {ν : ℝ}
    (hG : IsLocallyStarLike G Δ δ ν) (hΔ : 1 ≤ Δ) (hν : 0 < ν)
    (m : Measure UnitAddCircle) [IsProbabilityMeasure m]
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (θ : Ω → Ω) (α : ℝ) (ω : Ω)
    (x xs : ℕ → V → UnitAddCircle) (D : ℕ) {i : V} (hi : i ∈ hubSet G Δ) (t : ℕ)
    (hf : IsTorusC4 fun q ↦ h (θ^[t] ω) q.1 q.2) :
    (hubFluctuation G δ m h α (θ^[t] ω) (x t) i : ℂ) =
      (lslZetaD G δ h θ α ω x xs i t : ℂ) + (lslZetaC G δ h θ α ω x i t : ℂ) +
        lslZetaH G δ m h θ α ω x xs D i t + lslZetaL G δ m h θ α ω x xs D i t := by
  let S : Finset V := G.neighborFinset i ∩ lowDegSet G δ
  let f : UnitAddCircle × UnitAddCircle → ℝ := fun q ↦ h (θ^[t] ω) q.1 q.2
  have hS : S.Nonempty := inter_lowDegSet_nonempty hG hΔ hν hi
  have hS0 : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [hubFluctuation_eq_zetaD_add_zetaC_add_shadow G δ m h θ α ω x xs hS t]
  push_cast
  rw [lslZetaH_def, lslZetaL_def, add_assoc ((lslZetaD _ _ _ _ _ _ _ _ _ _ : ℂ) + _), ← mul_add]
  congr 2
  let term : ℤ × ℤ → ℂ := fun p ↦
    torusFourierCoeff f p.1 p.2 * fourier p.1 (x t i) *
      ((S.card : ℂ)⁻¹ * ∑ j ∈ S, fourier p.2 (xs t j) - ∫ y : UnitAddCircle, fourier p.2 y ∂m)
  have havg : HasSum
      (fun p : ℤ × ℤ ↦ torusFourierCoeff f p.1 p.2 * fourier p.1 (x t i) *
        ((S.card : ℂ)⁻¹ * ∑ j ∈ S, fourier p.2 (xs t j)))
      ((S.card : ℂ)⁻¹ * ∑ j ∈ S, (f (x t i, xs t j) : ℂ)) :=
    ((hasSum_sum fun j (_ : j ∈ S) ↦ hf.hasSum_torusFourierSeries (x t i) (xs t j)).mul_left
      (S.card : ℂ)⁻¹).congr_fun fun p ↦ by rw [← Finset.mul_sum]; ring
  have hint : HasSum
      (fun p : ℤ × ℤ ↦ torusFourierCoeff f p.1 p.2 * fourier p.1 (x t i) *
        ∫ y : UnitAddCircle, fourier p.2 y ∂m)
      ((∫ y : UnitAddCircle, f (x t i, y) ∂m : ℝ) : ℂ) := by
    let F : ℤ × ℤ → UnitAddCircle → ℂ := fun p y ↦
      torusFourierCoeff f p.1 p.2 * fourier p.1 (x t i) * fourier p.2 y
    have hF_int : ∀ p : ℤ × ℤ, Integrable (F p) m := fun p ↦
      ((continuous_const.mul (fourier p.2).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _))
    have hF_sum : Summable fun p : ℤ × ℤ ↦ ∫ y, ‖F p y‖ ∂m := by
      have hF_norm : ∀ p : ℤ × ℤ, ∫ y, ‖F p y‖ ∂m = ‖torusFourierCoeff f p.1 p.2‖ := fun p ↦ by
        simp [F]
      simpa [hF_norm] using hf.summable_norm_torusFourierCoeff
    have hdom := hasSum_integral_of_summable_integral_norm hF_int hF_sum
    have hpt : ∀ y : UnitAddCircle, ∑' p : ℤ × ℤ, F p y = (f (x t i, y) : ℂ) := fun y ↦
      (hf.hasSum_torusFourierSeries (x t i) y).tsum_eq
    have hval : ∫ y, ∑' p : ℤ × ℤ, F p y ∂m = ((∫ y, f (x t i, y) ∂m : ℝ) : ℂ) := by
      simp_rw [hpt]; exact integral_ofReal
    rw [hval] at hdom
    exact hdom.congr_fun fun p ↦
      (integral_const_mul (torusFourierCoeff f p.1 p.2 * fourier p.1 (x t i)) _).symm
  have hdiff : HasSum term
      ((S.card : ℂ)⁻¹ * ∑ j ∈ S, (f (x t i, xs t j) : ℂ) -
        ((∫ y : UnitAddCircle, f (x t i, y) ∂m : ℝ) : ℂ)) :=
    (havg.sub hint).congr_fun fun p ↦ by simp only [term]; ring
  let A : Set (ℤ × ℤ) := {p | D < p.2.natAbs}
  let B : Set (ℤ × ℤ) := {p | 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ D}
  have hA : HasSum (A.indicator term) (∑' p : {p : ℤ × ℤ // D < p.2.natAbs}, term p.1) :=
    hasSum_subtype_iff_indicator.mp (hdiff.summable.subtype (fun p ↦ D < p.2.natAbs)).hasSum
  have hB : HasSum (B.indicator term)
      (∑' p : {p : ℤ × ℤ // 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ D}, term p.1) :=
    hasSum_subtype_iff_indicator.mp
      (hdiff.summable.subtype (fun p ↦ 1 ≤ p.2.natAbs ∧ p.2.natAbs ≤ D)).hasSum
  refine hdiff.unique ((hA.add hB).congr_fun fun p ↦ ?_)
  by_cases hp0 : p.2 = 0
  · have hzero : term p = 0 := by
      simp only [term, hp0, fourier_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
        inv_mul_cancel₀ hS0, integral_const, probReal_univ, one_smul, sub_self, mul_zero]
    simp [show p ∉ A by simp [A, hp0], show p ∉ B by simp [B, hp0], hzero]
  · have hpos : 1 ≤ p.2.natAbs := Int.natAbs_pos.mpr hp0
    by_cases hgt : D < p.2.natAbs
    · simp [show p ∈ A from hgt, show p ∉ B by simp [B]; omega]
    · simp [show p ∉ A from hgt, show p ∈ B from ⟨hpos, by omega⟩]

end Decomposition

/-! ## Section 3: First Three Fluctuation Bounds (`lemma:zeta_i1`–`lemma:zeta_i3`) -/

section CoreBounds

variable {V Ω : Type*} [Fintype V] [DecidableEq V]

/-- Decoupling bound `|lslZetaD| ≤ α * Lh * δs` from Lipschitz continuity in the second argument
and uniform shadowing of low-degree nodes (`lemma:zeta_i1`). -/
theorem abs_lslZetaD_le_mul (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ)
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (θ : Ω → Ω) {α Lh δs : ℝ}
    (hα : 0 ≤ α) (hLh : 0 ≤ Lh) (hδs : 0 ≤ δs) (ω : Ω) (x xs : ℕ → V → UnitAddCircle)
    (hLip : ∀ t z y₁ y₂, |h (θ^[t] ω) z y₁ - h (θ^[t] ω) z y₂| ≤ Lh * dist y₁ y₂)
    (hshad : ∀ t, ∀ j ∈ lowDegSet G δ, dist (x t j) (xs t j) ≤ δs) (i : V) (t : ℕ) :
    |lslZetaD G δ h θ α ω x xs i t| ≤ α * Lh * δs := by
  rw [lslZetaD_def, abs_mul, abs_of_nonneg (div_nonneg hα (Nat.cast_nonneg _))]
  have hsum : |∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ,
      (h (θ^[t] ω) (x t i) (x t j) - h (θ^[t] ω) (x t i) (xs t j))| ≤
      ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ) * (Lh * δs) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun j hj ↦ (hLip t (x t i) (x t j) (xs t j)).trans <|
        mul_le_mul_of_nonneg_left (hshad t j (Finset.mem_inter.mp hj).2) hLh).trans_eq
        (by simp [nsmul_eq_mul])
  calc (α / (G.maxDegree : ℝ)) *
          |∑ j ∈ G.neighborFinset i ∩ lowDegSet G δ,
            (h (θ^[t] ω) (x t i) (x t j) - h (θ^[t] ω) (x t i) (xs t j))|
      ≤ (α / (G.maxDegree : ℝ)) *
          (((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ) * (Lh * δs)) :=
        mul_le_mul_of_nonneg_left hsum (div_nonneg hα (Nat.cast_nonneg _))
    _ = effCoupling G δ α i * (Lh * δs) := by rw [effCoupling_def]; ring
    _ ≤ α * (Lh * δs) := mul_le_mul_of_nonneg_right (effCoupling_le δ hα i) (mul_nonneg hLh hδs)
    _ = α * Lh * δs := by ring

/-- Shadowing bound `|lslZetaD| ≤ ε / 4` whenever `4 * α * Lh * δs ≤ ε` (`lemma:zeta_i1`). -/
theorem abs_lslZetaD_le (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ)
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (θ : Ω → Ω) {α Lh δs ε : ℝ}
    (hα : 0 ≤ α) (hLh : 0 ≤ Lh) (hδs : 0 ≤ δs) (ω : Ω) (x xs : ℕ → V → UnitAddCircle)
    (hLip : ∀ t z y₁ y₂, |h (θ^[t] ω) z y₁ - h (θ^[t] ω) z y₂| ≤ Lh * dist y₁ y₂)
    (hshad : ∀ t, ∀ j ∈ lowDegSet G δ, dist (x t j) (xs t j) ≤ δs)
    (hε : 4 * α * Lh * δs ≤ ε) (i : V) (t : ℕ) :
    |lslZetaD G δ h θ α ω x xs i t| ≤ ε / 4 :=
  (abs_lslZetaD_le_mul G δ h θ hα hLh hδs ω x xs hLip hshad i t).trans (by linarith)

/-- Non-low-degree neighbor bound `|lslZetaC| ≤ α * (1 - ν) * C0` for every hub `i ∈ hubSet G Δ`
of a `(Δ, δ, ν)`-locally star-like graph (`lemma:zeta_i2`). -/
theorem abs_lslZetaC_le (G : SimpleGraph V) [DecidableRel G.Adj] {Δ δ : ℕ} {ν : ℝ}
    (hG : IsLocallyStarLike G Δ δ ν) (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (θ : Ω → Ω)
    {α C0 : ℝ} (hα : 0 ≤ α) (hC0 : 0 ≤ C0) (ω : Ω) (x : ℕ → V → UnitAddCircle)
    (hbd : ∀ t z y, |h (θ^[t] ω) z y| ≤ C0) {i : V} (hi : i ∈ hubSet G Δ) (t : ℕ) :
    |lslZetaC G δ h θ α ω x i t| ≤ α * (1 - ν) * C0 := by
  have hν1 : ν ≤ 1 :=
    ((isLocallyStarLike_def G Δ δ ν).mp hG i hi).trans (starLikeIndexAt_le_one G δ i)
  by_cases hdeg : G.degree i = 0
  · have hempty : G.neighborFinset i = ∅ :=
      Finset.card_eq_zero.mp ((G.card_neighborFinset_eq_degree i).trans hdeg)
    rw [lslZetaC_def, hempty, Finset.empty_sdiff, Finset.sum_empty, mul_zero, abs_zero]
    exact mul_nonneg (mul_nonneg hα (sub_nonneg.mpr hν1)) hC0
  · have hdegpos : 0 < G.degree i := Nat.pos_of_ne_zero hdeg
    have hmaxpos : 0 < G.maxDegree := lt_of_lt_of_le hdegpos (G.degree_le_maxDegree i)
    have hcard_add : ((G.neighborFinset i \ lowDegSet G δ).card : ℝ) +
        ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ) = (G.degree i : ℝ) := by
      exact_mod_cast (Finset.card_sdiff_add_card_inter (G.neighborFinset i) (lowDegSet G δ)).trans
        (G.card_neighborFinset_eq_degree i)
    have hinter : ν * (G.degree i : ℝ) ≤ ((G.neighborFinset i ∩ lowDegSet G δ).card : ℝ) := by
      rw [← starLikeIndexAt_mul_degree hdegpos]
      exact mul_le_mul_of_nonneg_right ((isLocallyStarLike_def G Δ δ ν).mp hG i hi)
        (Nat.cast_nonneg _)
    have hfrac : ((G.neighborFinset i \ lowDegSet G δ).card : ℝ) / (G.maxDegree : ℝ) ≤ 1 - ν :=
      (div_le_iff₀ (Nat.cast_pos.mpr hmaxpos)).mpr <|
        (show ((G.neighborFinset i \ lowDegSet G δ).card : ℝ) ≤ (1 - ν) * (G.degree i : ℝ) by
          linarith).trans <| mul_le_mul_of_nonneg_left
            (by exact_mod_cast G.degree_le_maxDegree i) (sub_nonneg.mpr hν1)
    rw [lslZetaC_def, abs_mul, abs_of_nonneg (div_nonneg hα (Nat.cast_nonneg _))]
    have hsum : |∑ j ∈ G.neighborFinset i \ lowDegSet G δ, h (θ^[t] ω) (x t i) (x t j)| ≤
        ((G.neighborFinset i \ lowDegSet G δ).card : ℝ) * C0 :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun j _ ↦ hbd t (x t i) (x t j)).trans_eq (by simp [nsmul_eq_mul])
    calc (α / (G.maxDegree : ℝ)) *
            |∑ j ∈ G.neighborFinset i \ lowDegSet G δ, h (θ^[t] ω) (x t i) (x t j)|
        ≤ (α / (G.maxDegree : ℝ)) * (((G.neighborFinset i \ lowDegSet G δ).card : ℝ) * C0) :=
          mul_le_mul_of_nonneg_left hsum (div_nonneg hα (Nat.cast_nonneg _))
      _ = α * (((G.neighborFinset i \ lowDegSet G δ).card : ℝ) / (G.maxDegree : ℝ)) * C0 := by ring
      _ ≤ α * (1 - ν) * C0 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac hα) hC0

/-- High Fourier mode bound `‖lslZetaH‖ ≤ ε / 2` for every cutoff `D ≥ fourierCutoff α K ε`
(`lemma:zeta_i3`). -/
theorem norm_lslZetaH_le (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℕ)
    (m : Measure UnitAddCircle) [IsProbabilityMeasure m]
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (θ : Ω → Ω) {α K ε : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hε : 0 < ε) (ω : Ω) (x xs : ℕ → V → UnitAddCircle)
    {D : ℕ} (hD : fourierCutoff α K ε ≤ D)
    (hC4 : ∀ t, IsTorusC4 fun q ↦ h (θ^[t] ω) q.1 q.2)
    (hK_bd : ∀ t, torusC4Norm (fun q ↦ h (θ^[t] ω) q.1 q.2) ≤ K) (i : V) (t : ℕ) :
    ‖lslZetaH G δ m h θ α ω x xs D i t‖ ≤ ε / 2 := by
  let S : Finset V := G.neighborFinset i ∩ lowDegSet G δ
  let f : UnitAddCircle × UnitAddCircle → ℝ := fun q ↦ h (θ^[t] ω) q.1 q.2
  by_cases hS : S.Nonempty
  · have hD1 : 1 ≤ D := (fourierCutoff_pos α K ε).trans hD
    have hD_real : α * K / (3 * Real.pi ^ 2 * ε) ≤ (D : ℝ) :=
      (le_fourierCutoff α K ε).trans (by exact_mod_cast hD)
    have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_norm : Summable fun p : {p : ℤ × ℤ // D < p.2.natAbs} ↦
        ‖torusFourierCoeff f p.1.1 p.1.2 * fourier p.1.1 (x t i) *
          ((S.card : ℂ)⁻¹ * ∑ j ∈ S, fourier p.1.2 (xs t j) -
            ∫ y : UnitAddCircle, fourier p.1.2 y ∂m)‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ by
        rw [norm_mul, norm_mul, norm_fourier_apply, mul_one]
        exact mul_le_mul_of_nonneg_left (norm_modeDiff_le_two hS (xs t) p.1.2) (norm_nonneg _))
        (((hC4 t).summable_norm_torusFourierCoeff.subtype _).mul_right 2)
    have htsum : ‖∑' p : {p : ℤ × ℤ // D < p.2.natAbs},
        torusFourierCoeff f p.1.1 p.1.2 * fourier p.1.1 (x t i) *
          ((S.card : ℂ)⁻¹ * ∑ j ∈ S, fourier p.1.2 (xs t j) -
            ∫ y : UnitAddCircle, fourier p.1.2 y ∂m)‖ ≤
        2 * (K / (12 * Real.pi ^ 2 * (D : ℝ))) :=
      (norm_tsum_le_tsum_norm hsum_norm).trans <|
        (hsum_norm.tsum_le_tsum (fun p ↦ by
          rw [norm_mul, norm_mul, norm_fourier_apply, mul_one, mul_comm]
          exact mul_le_mul_of_nonneg_right (norm_modeDiff_le_two hS (xs t) p.1.2) (norm_nonneg _))
          (((hC4 t).summable_norm_torusFourierCoeff.subtype _).mul_left 2)).trans <| by
            rw [tsum_mul_left]
            exact mul_le_mul_of_nonneg_left
              (tsum_norm_torusFourierCoeff_high_le (hC4 t) (hK_bd t) hK.le hD1) zero_le_two
    rw [lslZetaH_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (effCoupling_nonneg δ hα.le i)]
    calc effCoupling G δ α i * ‖∑' p : {p : ℤ × ℤ // D < p.2.natAbs},
            torusFourierCoeff f p.1.1 p.1.2 * fourier p.1.1 (x t i) *
              ((S.card : ℂ)⁻¹ * ∑ j ∈ S, fourier p.1.2 (xs t j) -
                ∫ y : UnitAddCircle, fourier p.1.2 y ∂m)‖
        ≤ α * (2 * (K / (12 * Real.pi ^ 2 * (D : ℝ)))) :=
          mul_le_mul (effCoupling_le δ hα.le i) htsum (norm_nonneg _) hα.le
      _ = α * K / (6 * Real.pi ^ 2 * (D : ℝ)) := by ring
      _ ≤ ε / 2 := by rw [div_le_iff₀ (by positivity)] at hD_real ⊢; nlinarith [Real.pi_pos]
  · have heff0 : effCoupling G δ α i = 0 := by
      rw [effCoupling_def]; simp [S, Finset.not_nonempty_iff_eq_empty.mp hS]
    rw [lslZetaH_def, heff0, Complex.ofReal_zero, zero_mul, norm_zero]; linarith

end CoreBounds

end Papers.arxiv_2408_11178
