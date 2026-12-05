module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2404_17577.DecayBounds
public import Papers.arxiv_2404_17577.LocalAlgebra
public import Papers.arxiv_2404_17577.Setup
public import Papers.arxiv_2404_17577.SpatiallyDecayingStates
public import Papers.arxiv_2404_17577.SpinSystem
public import Papers.arxiv_2404_17577.StrictlyLocal
public import Papers.arxiv_2404_17577.StrictlyLocalPoly
public import Papers.arxiv_2404_17577.StrictlyLocalPolyDecoupled

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eric B. Roon, Robert Sims, "On
   Quasi-Locality and Decay of Correlations for Long-Range Models of Open Quantum Spin Systems",
   arXiv:2404.17577, https://arxiv.org/abs/2404.17577, DOI:
   https://doi.org/10.1088/1751-8121/ad8609. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-!
# Dynamic Correlation Decay Estimates (`arxiv-2404.17577`)

Section 3.1 general and polynomial dynamic correlation decay lemmas:
- `lem_gen_cor_dec` (`lem:gen_cor_dec`, `(994)-(996)`) and its decoupled companion
  `lem_gen_cor_dec_decoupled` for `corrGenDecoupled`.
- `lem_poly_cor_dec` (`lem:poly_cor_dec`, `(1029)`) and its decoupled companion
  `lem_poly_cor_dec_decoupled` for `corrGenDecoupled`.

## Source correspondence

Cites `RoonSims_26.04.2024.tex` (`arXiv:2404.17577`):
- `\label{lem:gen_cor_dec}`, `(994)-(996)`: `lem_gen_cor_dec`, `lem_gen_cor_dec_decoupled`.
- `\label{lem:poly_cor_dec}`, `(1029)`: `lem_poly_cor_dec`, `lem_poly_cor_dec_decoupled`.

## Formalization Notes

See `SpatiallyDecayingCounterexample.lean` for why Section 3 correlation bounds require
`corrGenDecoupled` (repaired via `thm_gen_sl_app_decoupled` and
`thm_sl_app_poly_dec_decoupled_explicit`), and `StrictlyLocalPoly.lean` for the factor-of-`2`
`(840)` vs `(880)` discrepancy in `slPolyConst`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder Topology
open Filter MeasureTheory

namespace Papers.arxiv_2404_17577

section CorrelationDecay

variable {Γ : Type*} [MetricSpace Γ] [Countable Γ] [DecidableEq Γ]
  {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

omit [MetricSpace Γ] [Countable Γ] in
private lemma norm_localInclusion_le' {X Λ : Finset Γ} (h : X ⊆ Λ) (A : LocalAlg S X) :
    ‖localInclusion h A‖ ≤ ‖A‖ :=
  NonUnitalStarAlgHom.norm_apply_le (localInclusion h) A

private lemma sum_union_inflation_le {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F)
    {Λ X Y : Finset Γ} (r : ℝ) :
    ∑ w ∈ X ∪ Y, ∑ z ∈ Λ \ localInflation Λ (X ∪ Y) r, F (dist w z) ≤
      (∑ x ∈ X, ∑ y ∈ Λ \ localInflation Λ X r, F (dist x y)) +
        ∑ y ∈ Y, ∑ x ∈ Λ \ localInflation Λ Y r, F (dist x y) := by
  have hsubX : Λ \ localInflation Λ (X ∪ Y) r ⊆ Λ \ localInflation Λ X r := by
    rw [localInflation_union]
    exact Finset.sdiff_subset_sdiff (subset_refl _) Finset.subset_union_left
  have hsubY : Λ \ localInflation Λ (X ∪ Y) r ⊆ Λ \ localInflation Λ Y r := by
    rw [localInflation_union]
    exact Finset.sdiff_subset_sdiff (subset_refl _) Finset.subset_union_right
  have hunion :
      ∑ w ∈ X ∪ Y, ∑ z ∈ Λ \ localInflation Λ (X ∪ Y) r, F (dist w z) ≤
        (∑ x ∈ X, ∑ z ∈ Λ \ localInflation Λ (X ∪ Y) r, F (dist x z)) +
          ∑ y ∈ Y, ∑ z ∈ Λ \ localInflation Λ (X ∪ Y) r, F (dist y z) := by
    have h := Finset.sum_union_inter (s₁ := X) (s₂ := Y)
      (f := fun w ↦ ∑ z ∈ Λ \ localInflation Λ (X ∪ Y) r, F (dist w z))
    have hnn : 0 ≤ ∑ w ∈ X ∩ Y, ∑ z ∈ Λ \ localInflation Λ (X ∪ Y) r, F (dist w z) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le
    linarith
  refine hunion.trans (add_le_add ?_ ?_)
  · refine Finset.sum_le_sum fun x _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg hsubX fun _ _ _ ↦ (hF.pos dist_nonneg).le
  · refine Finset.sum_le_sum fun y _ ↦ ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsubY
      fun _ _ _ ↦ (hF.pos dist_nonneg).le).trans_eq ?_
    exact Finset.sum_congr rfl fun x _ ↦ by rw [dist_comm]

/-- **Lemma (`lem:gen_cor_dec`, `(994)-(996)`)** for the literal quantity `corrGen`: holds for
all `t ≥ 0` and `r ≥ 0` (in particular all `r ≥ 1`). -/
theorem lem_gen_cor_dec {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F)
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ F)
    {X Y Λ : Finset Γ} (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (A : LocalAlg S X) (B : LocalAlg S Y) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    corrGen ℒ hX hY A B r t hr ≤
      2 * ‖A‖ * ‖B‖ * fNormInteraction ℒ F *
        (t + (convConst (Γ := Γ) F + fNorm (Γ := Γ) F) / convConst (Γ := Γ) F *
          ∫ s in (0 : ℝ)..t,
            (Real.exp (fNormInteraction ℒ F * convConst (Γ := Γ) F * s) - 1)) *
        (∑ x ∈ X, ∑ y ∈ Λ \ localInflation Λ X r, F (dist x y) +
          ∑ y ∈ Y, ∑ x ∈ Λ \ localInflation Λ Y r, F (dist x y)) := by
  let K : ℝ := fNormInteraction ℒ F *
    (t + (convConst (Γ := Γ) F + fNorm (Γ := Γ) F) / convConst (Γ := Γ) F *
      ∫ s in (0 : ℝ)..t,
        (Real.exp (fNormInteraction ℒ F * convConst (Γ := Γ) F * s) - 1))
  let SX : ℝ := ∑ x ∈ X, ∑ y ∈ Λ \ localInflation Λ X r, F (dist x y)
  let SY : ℝ := ∑ y ∈ Y, ∑ x ∈ Λ \ localInflation Λ Y r, F (dist x y)
  have hB_est :
      ‖A‖ * ‖qdsSemigroup ℒ Λ t (localInclusion hY B) -
          localInclusion localInflation_subset
            (qdsSemigroup ℒ (localInflation Λ Y r) t
              (localInclusion (subset_localInflation hY hr) B))‖ ≤
        ‖A‖ * ‖B‖ * K * SY := by
    have h := thm_gen_sl_app hF hfin hY B ht hr
    have hsym : ∑ y ∈ Y, ∑ x ∈ Λ \ localInflation Λ Y r, F (dist y x) = SY :=
      Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by rw [dist_comm]
    rw [hsym] at h
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg A)).trans_eq (by dsimp [K]; ring)
  have hA_est :
      ‖B‖ * ‖qdsSemigroup ℒ Λ t (localInclusion hX A) -
          localInclusion localInflation_subset
            (qdsSemigroup ℒ (localInflation Λ X r) t
              (localInclusion (subset_localInflation hX hr) A))‖ ≤
        ‖A‖ * ‖B‖ * K * SX := by
    have h := thm_gen_sl_app hF hfin hX A ht hr
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg B)).trans_eq (by dsimp [K]; ring)
  let hXY : X ∪ Y ⊆ Λ := Finset.union_subset hX hY
  let AB : LocalAlg S (X ∪ Y) :=
    localInclusion Finset.subset_union_left A * localInclusion Finset.subset_union_right B
  have hAB_inc : localInclusion hXY AB = localInclusion hX A * localInclusion hY B := by
    simp only [AB, map_mul, localInclusion_trans]
  have hAB_norm : ‖AB‖ ≤ ‖A‖ * ‖B‖ :=
    (norm_mul_le _ _).trans (mul_le_mul (norm_localInclusion_le' _ A)
      (norm_localInclusion_le' _ B) (norm_nonneg _) (norm_nonneg _))
  have hAB_est :
      ‖qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B) -
          localInclusion localInflation_subset
            (qdsSemigroup ℒ (localInflation Λ (X ∪ Y) r) t
              (localInclusion (subset_localInflation hXY hr) AB))‖ ≤
        ‖A‖ * ‖B‖ * K * (SX + SY) := by
    rw [← hAB_inc]
    have h := thm_gen_sl_app hF hfin hXY AB ht hr
    by_cases hXYne : (X ∪ Y).Nonempty
    · obtain ⟨w₀, _⟩ := hXYne
      have : Nonempty Γ := ⟨w₀⟩
      have hCF_pos : 0 < convConst (Γ := Γ) F := convConst_pos hF
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t,
          (Real.exp (fNormInteraction ℒ F * convConst (Γ := Γ) F * s) - 1) :=
        intervalIntegral.integral_nonneg ht fun s hs ↦
          sub_nonneg.mpr (Real.one_le_exp (mul_nonneg
            (mul_nonneg (fNormInteraction_nonneg ℒ F) hCF_pos.le) hs.1))
      have hK_nn : 0 ≤ K := mul_nonneg (fNormInteraction_nonneg ℒ F)
        (add_nonneg ht (mul_nonneg
          (div_nonneg (add_nonneg hCF_pos.le (fNorm_nonneg hF)) hCF_pos.le) hint_nn))
      have hsum_nn : 0 ≤ ∑ w ∈ X ∪ Y, ∑ z ∈ Λ \ localInflation Λ (X ∪ Y) r, F (dist w z) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le
      calc _ ≤ ‖AB‖ * K * ∑ w ∈ X ∪ Y, ∑ z ∈ Λ \ localInflation Λ (X ∪ Y) r, F (dist w z) := by
            simpa [K, mul_assoc] using h
        _ ≤ (‖A‖ * ‖B‖) * K * (SX + SY) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hAB_norm hK_nn)
              (sum_union_inflation_le hF r) hsum_nn
              (mul_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg B)) hK_nn)
        _ = ‖A‖ * ‖B‖ * K * (SX + SY) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hXYne
      rcases hXYne with ⟨rfl, rfl⟩
      have hsum0 : ∑ w ∈ (∅ : Finset Γ) ∪ ∅,
          ∑ z ∈ Λ \ localInflation Λ (∅ ∪ ∅) r, F (dist w z) = 0 := by simp
      have hSX0 : SX = 0 := by simp [SX]
      have hSY0 : SY = 0 := by simp [SY]
      rw [hsum0, mul_zero] at h
      rw [hSX0, hSY0, add_zero, mul_zero]
      exact h
  rw [corrGen_def]
  calc _ ≤ ‖A‖ * ‖B‖ * K * SY + ‖A‖ * ‖B‖ * K * SX + ‖A‖ * ‖B‖ * K * (SX + SY) :=
        add_le_add (add_le_add hB_est hA_est) hAB_est
    _ = 2 * ‖A‖ * ‖B‖ * fNormInteraction ℒ F *
          (t + (convConst (Γ := Γ) F + fNorm (Γ := Γ) F) / convConst (Γ := Γ) F *
            ∫ s in (0 : ℝ)..t,
              (Real.exp (fNormInteraction ℒ F * convConst (Γ := Γ) F * s) - 1)) *
          (SX + SY) := by dsimp [K]; ring

/-- **Lemma (`lem:gen_cor_dec`, `(994)-(996)`)** for the repaired decoupled quantity
`corrGenDecoupled`, under the disjoint-inflation condition `2 * r < setDist X Y`. -/
theorem lem_gen_cor_dec_decoupled {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F)
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ F)
    {X Y Λ : Finset Γ} (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (A : LocalAlg S X) (B : LocalAlg S Y) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r)
    (hdist : 2 * r < setDist X Y) :
    corrGenDecoupled ℒ hX hY A B r t hr ≤
      2 * ‖A‖ * ‖B‖ * fNormInteraction ℒ F *
        (t + (convConst (Γ := Γ) F + fNorm (Γ := Γ) F) / convConst (Γ := Γ) F *
          ∫ s in (0 : ℝ)..t,
            (Real.exp (fNormInteraction ℒ F * convConst (Γ := Γ) F * s) - 1)) *
        (∑ x ∈ X, ∑ y ∈ Λ \ localInflation Λ X r, F (dist x y) +
          ∑ y ∈ Y, ∑ x ∈ Λ \ localInflation Λ Y r, F (dist x y)) := by
  let K : ℝ := fNormInteraction ℒ F *
    (t + (convConst (Γ := Γ) F + fNorm (Γ := Γ) F) / convConst (Γ := Γ) F *
      ∫ s in (0 : ℝ)..t,
        (Real.exp (fNormInteraction ℒ F * convConst (Γ := Γ) F * s) - 1))
  let SX : ℝ := ∑ x ∈ X, ∑ y ∈ Λ \ localInflation Λ X r, F (dist x y)
  let SY : ℝ := ∑ y ∈ Y, ∑ x ∈ Λ \ localInflation Λ Y r, F (dist x y)
  have hB_est :
      ‖A‖ * ‖qdsSemigroup ℒ Λ t (localInclusion hY B) -
          localInclusion localInflation_subset
            (qdsSemigroup ℒ (localInflation Λ Y r) t
              (localInclusion (subset_localInflation hY hr) B))‖ ≤
        ‖A‖ * ‖B‖ * K * SY := by
    have h := thm_gen_sl_app hF hfin hY B ht hr
    have hsym : ∑ y ∈ Y, ∑ x ∈ Λ \ localInflation Λ Y r, F (dist y x) = SY :=
      Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by rw [dist_comm]
    rw [hsym] at h
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg A)).trans_eq (by dsimp [K]; ring)
  have hA_est :
      ‖B‖ * ‖qdsSemigroup ℒ Λ t (localInclusion hX A) -
          localInclusion localInflation_subset
            (qdsSemigroup ℒ (localInflation Λ X r) t
              (localInclusion (subset_localInflation hX hr) A))‖ ≤
        ‖A‖ * ‖B‖ * K * SX := by
    have h := thm_gen_sl_app hF hfin hX A ht hr
    exact (mul_le_mul_of_nonneg_left h (norm_nonneg B)).trans_eq (by dsimp [K]; ring)
  have hdisj_r : Disjoint (localInflation Λ X r) (localInflation Λ Y r) :=
    disjoint_localInflation_of_two_mul_lt_setDist hdist
  have hAB_est := thm_gen_sl_app_decoupled hF hfin hX hY ht hr hdisj_r A B
  rw [corrGenDecoupled_def]
  calc _ ≤ ‖A‖ * ‖B‖ * K * SY + ‖A‖ * ‖B‖ * K * SX + ‖A‖ * ‖B‖ * K * (SX + SY) := by
        refine add_le_add (add_le_add hB_est hA_est) ?_
        simpa [K, SX, SY, mul_assoc] using hAB_est
    _ = 2 * ‖A‖ * ‖B‖ * fNormInteraction ℒ F *
          (t + (convConst (Γ := Γ) F + fNorm (Γ := Γ) F) / convConst (Γ := Γ) F *
            ∫ s in (0 : ℝ)..t,
              (Real.exp (fNormInteraction ℒ F * convConst (Γ := Γ) F * s) - 1)) *
          (SX + SY) := by dsimp [K]; ring

/-- **Lemma (`lem:poly_cor_dec`, `(1029)`)** for `corrGen`: polynomial bound on the dynamic
correlation error using the explicit constant `slPolyConst`. -/
theorem lem_poly_cor_dec {κ ν α ε δ : ℝ} (hreg : IsNuRegular Γ κ ν)
    (hα : 2 * ν + 1 < α) (hε0 : 0 < ε) (hε1 : ε < α - 2 * ν - 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδα : ν < (1 - δ) * (α - ν - 1 - ε))
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ (powerLawF α))
    {X Y Λ : Finset Γ} (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (A : LocalAlg S X) (B : LocalAlg S Y) {t r : ℝ} (hr1 : 1 ≤ r) (ht0 : 0 ≤ t)
    (ht : Real.exp 1 *
        (fNormInteraction ℒ (powerLawF α) * convConst (Γ := Γ) (powerLawF α)) * t ≤
      r ^ δ) :
    let F : ℝ → ℝ := powerLawF α
    let αε : ℝ := α - ν - 1 - ε
    let C : ℝ := slPolyConst Γ κ ν α ε δ
    corrGen ℒ hX hY A B r t (zero_le_one.trans hr1) ≤
      3 * C * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F *
        (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
  intro F αε C
  have hB0 := thm_sl_app_poly_dec_explicit hreg hα hε0 hε1 hδ0 hδ1 hδα hfin hY B hr1 ht0 ht
  have hA0 := thm_sl_app_poly_dec_explicit hreg hα hε0 hε1 hδ0 hδ1 hδα hfin hX A hr1 ht0 ht
  have hB_est :
      ‖A‖ * ‖qdsSemigroup ℒ Λ t (localInclusion hY B) -
          localInclusion localInflation_subset
            (qdsSemigroup ℒ (localInflation Λ Y r) t
              (localInclusion (subset_localInflation hY (zero_le_one.trans hr1)) B))‖ ≤
        C * ‖A‖ * ‖B‖ * (Y.card : ℝ) * fNormInteraction ℒ F *
          (t / (1 + r) ^ ((1 - δ) * αε - ν)) :=
    (mul_le_mul_of_nonneg_left hB0 (norm_nonneg A)).trans_eq (by ring)
  have hA_est :
      ‖B‖ * ‖qdsSemigroup ℒ Λ t (localInclusion hX A) -
          localInclusion localInflation_subset
            (qdsSemigroup ℒ (localInflation Λ X r) t
              (localInclusion (subset_localInflation hX (zero_le_one.trans hr1)) A))‖ ≤
        C * ‖A‖ * ‖B‖ * (X.card : ℝ) * fNormInteraction ℒ F *
          (t / (1 + r) ^ ((1 - δ) * αε - ν)) :=
    (mul_le_mul_of_nonneg_left hA0 (norm_nonneg B)).trans_eq (by ring)
  let hXY : X ∪ Y ⊆ Λ := Finset.union_subset hX hY
  let AB : LocalAlg S (X ∪ Y) :=
    localInclusion Finset.subset_union_left A * localInclusion Finset.subset_union_right B
  have hAB_inc : localInclusion hXY AB = localInclusion hX A * localInclusion hY B := by
    simp only [AB, map_mul, localInclusion_trans]
  have hAB_norm : ‖AB‖ ≤ ‖A‖ * ‖B‖ :=
    (norm_mul_le _ _).trans (mul_le_mul (norm_localInclusion_le' _ A)
      (norm_localInclusion_le' _ B) (norm_nonneg _) (norm_nonneg _))
  have hAB0 := thm_sl_app_poly_dec_explicit hreg hα hε0 hε1 hδ0 hδ1 hδα hfin hXY AB hr1 ht0 ht
  by_cases hXYne : (X ∪ Y).Nonempty
  · obtain ⟨w₀, _⟩ := hXYne
    have : Nonempty Γ := ⟨w₀⟩
    have hC_pos : 0 < C := slPolyConst_pos hreg (by linarith [hreg.nu_pos, hα]) hε0
    have hfrac_nn : 0 ≤ t / (1 + r) ^ ((1 - δ) * αε - ν) :=
      div_nonneg ht0 (Real.rpow_nonneg (by linarith) _)
    have hL_nn : 0 ≤ fNormInteraction ℒ F := fNormInteraction_nonneg ℒ F
    have hcard_le : ((X ∪ Y).card : ℝ) ≤ (X.card : ℝ) + (Y.card : ℝ) := by
      exact_mod_cast Finset.card_union_le X Y
    have hAB_est :
        ‖qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B) -
            localInclusion localInflation_subset
              (qdsSemigroup ℒ (localInflation Λ (X ∪ Y) r) t
                (localInclusion (subset_localInflation hXY (zero_le_one.trans hr1)) AB))‖ ≤
          C * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F *
            (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
      rw [← hAB_inc]
      calc _ ≤ C * ‖AB‖ * ((X ∪ Y).card : ℝ) * fNormInteraction ℒ F *
                (t / (1 + r) ^ ((1 - δ) * αε - ν)) := hAB0
        _ ≤ C * (‖A‖ * ‖B‖) * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F *
              (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hAB_norm hC_pos.le) hcard_le
                  (Nat.cast_nonneg _) (by positivity)) hL_nn) hfrac_nn
        _ = C * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F *
              (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by ring
    have hnonneg :
        0 ≤ C * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F *
          (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by positivity
    rw [corrGen_def]
    calc _ ≤ C * ‖A‖ * ‖B‖ * (Y.card : ℝ) * fNormInteraction ℒ F *
              (t / (1 + r) ^ ((1 - δ) * αε - ν)) +
            C * ‖A‖ * ‖B‖ * (X.card : ℝ) * fNormInteraction ℒ F *
              (t / (1 + r) ^ ((1 - δ) * αε - ν)) +
            C * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F *
              (t / (1 + r) ^ ((1 - δ) * αε - ν)) :=
          add_le_add (add_le_add hB_est hA_est) hAB_est
      _ = 2 * (C * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F *
            (t / (1 + r) ^ ((1 - δ) * αε - ν))) := by ring
      _ ≤ 3 * (C * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F *
            (t / (1 + r) ^ ((1 - δ) * αε - ν))) := by linarith
      _ = 3 * C * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F *
            (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hXYne
    rcases hXYne with ⟨rfl, rfl⟩
    have hcard0 : ((∅ : Finset Γ) ∪ ∅).card = 0 := by simp
    rw [hcard0] at hAB0
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_mul] at hB_est hA_est hAB0 ⊢
    rw [corrGen_def]
    have h1 : ‖A‖ * ‖qdsSemigroup ℒ Λ t (localInclusion hY B) -
        localInclusion localInflation_subset
          (qdsSemigroup ℒ (localInflation Λ (∅ : Finset Γ) r) t
            (localInclusion (subset_localInflation hY (zero_le_one.trans hr1)) B))‖ ≤ 0 := hB_est
    have h2 : ‖B‖ * ‖qdsSemigroup ℒ Λ t (localInclusion hX A) -
        localInclusion localInflation_subset
          (qdsSemigroup ℒ (localInflation Λ (∅ : Finset Γ) r) t
            (localInclusion (subset_localInflation hX (zero_le_one.trans hr1)) A))‖ ≤ 0 := hA_est
    have h3 : ‖qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B) -
        localInclusion localInflation_subset
          (qdsSemigroup ℒ (localInflation Λ ((∅ : Finset Γ) ∪ ∅) r) t
            (localInclusion (subset_localInflation (Finset.union_subset hX hY)
              (zero_le_one.trans hr1))
              (localInclusion Finset.subset_union_left A *
                localInclusion Finset.subset_union_right B)))‖ ≤ 0 := by
      rw [hAB_inc] at hAB0
      dsimp only [hXY, AB] at hAB0
      exact hAB0
    linarith

/-- **Lemma (`lem:poly_cor_dec`, `(1029)`)** for the repaired decoupled quantity
`corrGenDecoupled` under `2 * r < setDist X Y`. -/
theorem lem_poly_cor_dec_decoupled {κ ν α ε δ : ℝ} (hreg : IsNuRegular Γ κ ν)
    (hα : 2 * ν + 1 < α) (hε0 : 0 < ε) (hε1 : ε < α - 2 * ν - 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδα : ν < (1 - δ) * (α - ν - 1 - ε))
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ (powerLawF α))
    {X Y Λ : Finset Γ} (hX : X ⊆ Λ) (hY : Y ⊆ Λ)
    (A : LocalAlg S X) (B : LocalAlg S Y) {t r : ℝ} (hr1 : 1 ≤ r) (ht0 : 0 ≤ t)
    (hdist : 2 * r < setDist X Y)
    (ht : Real.exp 1 *
        (fNormInteraction ℒ (powerLawF α) * convConst (Γ := Γ) (powerLawF α)) * t ≤
      r ^ δ) :
    let F : ℝ → ℝ := powerLawF α
    let αε : ℝ := α - ν - 1 - ε
    let C : ℝ := slPolyConst Γ κ ν α ε δ
    corrGenDecoupled ℒ hX hY A B r t (zero_le_one.trans hr1) ≤
      3 * C * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F *
        (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
  intro F αε C
  have hd_pos : 0 < setDist X Y := by linarith
  have hXY_ne : (X ×ˢ Y).Nonempty := by
    by_contra hne
    simp [setDist_def, hne] at hd_pos
  have : Nonempty Γ := ⟨hXY_ne.choose.1⟩
  have hC_pos : 0 < C := slPolyConst_pos hreg (by linarith [hreg.nu_pos, hα]) hε0
  have hfrac_nn : 0 ≤ t / (1 + r) ^ ((1 - δ) * αε - ν) :=
    div_nonneg ht0 (Real.rpow_nonneg (by linarith) _)
  have hL_nn : 0 ≤ fNormInteraction ℒ F := fNormInteraction_nonneg ℒ F
  have hB0 := thm_sl_app_poly_dec_explicit hreg hα hε0 hε1 hδ0 hδ1 hδα hfin hY B hr1 ht0 ht
  have hA0 := thm_sl_app_poly_dec_explicit hreg hα hε0 hε1 hδ0 hδ1 hδα hfin hX A hr1 ht0 ht
  have hAB :=
    thm_sl_app_poly_dec_decoupled_explicit hreg hα hε0 hε1 hδ0 hδ1 hδα hfin hX hY A B
      hr1 ht0 hdist ht
  have hB_est :
      ‖A‖ * ‖qdsSemigroup ℒ Λ t (localInclusion hY B) -
          localInclusion localInflation_subset
            (qdsSemigroup ℒ (localInflation Λ Y r) t
              (localInclusion (subset_localInflation hY (zero_le_one.trans hr1)) B))‖ ≤
        C * ‖A‖ * ‖B‖ * (Y.card : ℝ) * fNormInteraction ℒ F *
          (t / (1 + r) ^ ((1 - δ) * αε - ν)) :=
    (mul_le_mul_of_nonneg_left hB0 (norm_nonneg A)).trans_eq (by ring)
  have hA_est :
      ‖B‖ * ‖qdsSemigroup ℒ Λ t (localInclusion hX A) -
          localInclusion localInflation_subset
            (qdsSemigroup ℒ (localInflation Λ X r) t
              (localInclusion (subset_localInflation hX (zero_le_one.trans hr1)) A))‖ ≤
        C * ‖A‖ * ‖B‖ * (X.card : ℝ) * fNormInteraction ℒ F *
          (t / (1 + r) ^ ((1 - δ) * αε - ν)) :=
    (mul_le_mul_of_nonneg_left hA0 (norm_nonneg B)).trans_eq (by ring)
  have hnonneg :
      0 ≤ C * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F *
        (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by positivity
  rw [corrGenDecoupled_def]
  calc _ ≤ C * ‖A‖ * ‖B‖ * (Y.card : ℝ) * fNormInteraction ℒ F *
            (t / (1 + r) ^ ((1 - δ) * αε - ν)) +
          C * ‖A‖ * ‖B‖ * (X.card : ℝ) * fNormInteraction ℒ F *
            (t / (1 + r) ^ ((1 - δ) * αε - ν)) +
          C * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F *
            (t / (1 + r) ^ ((1 - δ) * αε - ν)) :=
        add_le_add (add_le_add hB_est hA_est) hAB
    _ = 2 * (C * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F *
          (t / (1 + r) ^ ((1 - δ) * αε - ν))) := by ring
    _ ≤ 3 * (C * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F *
          (t / (1 + r) ^ ((1 - δ) * αε - ν))) := by linarith
    _ = 3 * C * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F *
          (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by ring

end CorrelationDecay

end Papers.arxiv_2404_17577
