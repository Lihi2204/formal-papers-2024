module

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Papers.arxiv_2404_17577.DecayBounds
public import Papers.arxiv_2404_17577.FiniteRangeLRB
public import Papers.arxiv_2404_17577.LocalAlgebra
public import Papers.arxiv_2404_17577.LongRangeLRB
public import Papers.arxiv_2404_17577.Setup
public import Papers.arxiv_2404_17577.SpinSystem
public import Papers.arxiv_2404_17577.StrictlyLocal
public import Papers.arxiv_2404_17577.StrictlyLocalPoly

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
# Decoupled Polynomial-Decay Strictly Local Approximations (`arxiv-2404.17577`)

Decoupled product companion to `StrictlyLocalPoly.lean` (`thm:sl_app_poly_dec`,
`RoonSims_26.04.2024.tex` lines 823–884) used in Section 3 correlation decay:
- `thm_sl_app_poly_dec_decoupled_explicit` and `thm_sl_app_poly_dec_decoupled`: decoupled strictly
  local approximation `‖T_t^Λ(AB) - T_t^{X(r)}(A) T_t^{Y(r)}(B)‖` for `2r < d(X, Y)`, using the
  explicit localization constant `slPolyConst` from proof display `(880)`.

## Source correspondence

Cites `RoonSims_26.04.2024.tex` (`arXiv:2404.17577`):
- `\label{thm:sl_app_poly_dec}`, `(836)`–`(840)`, `(880)` (decoupled product companion for
  Section 3): `thm_sl_app_poly_dec_decoupled_explicit`, `thm_sl_app_poly_dec_decoupled`.

## Formalization Notes

See `StrictlyLocalPoly.lean` for the `(840)` vs `(880)` factor-of-`2` discrepancy in
`slPolyConst`, and `SpatiallyDecayingCounterexample.lean` for why Section 3 requires the decoupled
product approximation when `2r < d(X, Y)`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder Topology
open Filter MeasureTheory

namespace Papers.arxiv_2404_17577

/-! ### 1. Helpers and middle-term decoupled estimate -/

section Helpers

private lemma norm_localInclusion_le' {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] {X Λ : Finset Γ} (h : X ⊆ Λ)
    (A : LocalAlg S X) :
    ‖localInclusion h A‖ ≤ ‖A‖ :=
  NonUnitalStarAlgHom.norm_apply_le (localInclusion h) A

private lemma sum_union_le_of_nonneg' {α : Type*} [DecidableEq α] {s t : Finset α}
    {f : α → ℝ} (hf : ∀ a ∈ s ∩ t, 0 ≤ f a) :
    ∑ a ∈ s ∪ t, f a ≤ ∑ a ∈ s, f a + ∑ a ∈ t, f a := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ a ∈ s ∩ t, f a := Finset.sum_nonneg hf
  linarith

private lemma middle_approx_diff_decoupled_le {Γ : Type*} [MetricSpace Γ] [Countable Γ]
    [DecidableEq Γ] {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    {κ ν α ε : ℝ} (hreg : IsNuRegular Γ κ ν)
    (hε0 : 0 < ε) (hε1 : ε < α - 2 * ν - 1)
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ (powerLawF α))
    (hLpos : 0 < fNormInteraction ℒ (powerLawF α))
    {X Y Λ : Finset Γ} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (hXne : X.Nonempty) (hYne : Y.Nonempty)
    (A : LocalAlg S X) (B : LocalAlg S Y)
    {t r R : ℝ} (ht0 : 0 ≤ t) (hr1 : 1 ≤ r) (hR_pos : 0 < R) (hRr : R ≤ r)
    (hexp : Real.exp 1 *
        (fNormInteraction ℒ (powerLawF α) * convConst (Γ := Γ) (powerLawF α)) * t ≤
      r / R) :
    let F : ℝ → ℝ := powerLawF α
    let αε : ℝ := α - ν - 1 - ε
    let CF : ℝ := convConst (Γ := Γ) F
    let Xr : Finset Γ := localInflation Λ X r
    let Yr : Finset Γ := localInflation Λ Y r
    let s₂R : Finset (Finset Γ) := (Xr.powerset ∪ Yr.powerset).filter fun Z ↦ setDiam Z ≤ R
    ‖qdsApproxSemigroup ℒ Λ R t (localInclusion hX A * localInclusion hY B) -
        qdsSubSemigroup ℒ Λ s₂R t (localInclusion hX A * localInclusion hY B)‖ ≤
      κ * cEpsilon ε / CF * Real.exp 1 * (CF + fNorm (Γ := Γ) F) *
        ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F *
        (t / (1 + r) ^ αε) := by
  intro F αε CF Xr Yr s₂R
  have ⟨x₀, _⟩ := hXne
  have : Nonempty Γ := ⟨x₀⟩
  have hF : IsFFunction (Γ := Γ) F :=
    isFFunction_powerLaw_of_isNuRegular hreg (by linarith [hreg.nu_pos, hε0, hε1])
  have hCF_pos : 0 < CF := convConst_pos hF
  have hr_nn : 0 ≤ r := by linarith
  have hr_pos : 0 < r := by linarith
  have hXr : Xr ⊆ Λ := localInflation_subset
  have hYr : Yr ⊆ Λ := localInflation_subset
  have hXXr : X ⊆ Xr := subset_localInflation hX hr_nn
  have hYYr : Y ⊆ Yr := subset_localInflation hY hr_nn
  have hXY : X ∪ Y ⊆ Λ := Finset.union_subset hX hY
  let AB : LocalAlg S (X ∪ Y) :=
    localInclusion Finset.subset_union_left A * localInclusion Finset.subset_union_right B
  have hAB_inc : localInclusion hXY AB = localInclusion hX A * localInclusion hY B := by
    simp only [AB, map_mul, localInclusion_trans]
  have hAB_norm : ‖AB‖ ≤ ‖A‖ * ‖B‖ :=
    (norm_mul_le _ _).trans (mul_le_mul (norm_localInclusion_le' _ A)
      (norm_localInclusion_le' _ B) (norm_nonneg _) (norm_nonneg _))
  let v : ℝ := fNormInteraction ℒ F * CF
  have hv_pos : 0 < v := mul_pos hLpos hCF_pos
  let s₁R : Finset (Finset Γ) := Λ.powerset.filter fun Z ↦ setDiam Z ≤ R
  have hs_sub : s₂R ⊆ s₁R := by
    intro Z hZ
    rcases Finset.mem_filter.mp hZ with ⟨hZu, hdiam⟩
    rcases Finset.mem_union.mp hZu with hZXr | hZYr
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hZXr).trans hXr), hdiam⟩
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hZYr).trans hYr), hdiam⟩
  let ℒ' := restrictInteraction ℒ (fun Z ↦ Z ⊆ Xr ∨ Z ⊆ Yr)
  have hfin' : HasFiniteFNorm ℒ' F := hfin.restrict _
  have hfNorm' : fNormInteraction ℒ' F ≤ fNormInteraction ℒ F :=
    fNormInteraction_restrict_le hfin _
  have hfilter' : s₁R.filter (fun Z ↦ Z ⊆ Xr ∨ Z ⊆ Yr) = s₂R := by
    ext Z
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, s₁R, s₂R]
    constructor
    · rintro ⟨⟨_, hdiam⟩, hsub⟩
      exact ⟨hsub, hdiam⟩
    · rintro ⟨hsub | hsub, hdiam⟩
      · exact ⟨⟨hsub.trans hXr, hdiam⟩, Or.inl hsub⟩
      · exact ⟨⟨hsub.trans hYr, hdiam⟩, Or.inr hsub⟩
  have hT'_eq : ∀ u : ℝ, qdsSubSemigroup ℒ Λ s₂R u = qdsApproxSemigroup ℒ' Λ R u := fun u ↦ by
    rw [qdsApproxSemigroup_restrictInteraction, hfilter']
  let k₀ : ℝ := r / R - 1
  have hk₀_nn : 0 ≤ k₀ := by
    dsimp [k₀]
    have h1rR : 1 ≤ r / R := (one_le_div hR_pos).mpr hRr
    linarith
  let Ssum : ℝ :=
    (∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y)) + ∑ y ∈ Y, ∑ x ∈ Λ \ Yr, F (dist y x)
  let cF : ℝ := ‖A‖ * ‖B‖ / CF *
    (fNormInteraction ℒ F * (CF + fNorm (Γ := Γ) F) * Ssum)
  have hpointwise : ∀ u ∈ Set.Icc (0 : ℝ) t,
      ‖qdsSubSemigroup ℒ Λ s₁R (t - u)
          ((subGen ℒ Λ s₁R - subGen ℒ Λ s₂R)
            (qdsSubSemigroup ℒ Λ s₂R u (localInclusion hX A * localInclusion hY B)))‖ ≤
        cF * expTail (v * u) k₀ := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have htu : 0 ≤ t - u := sub_nonneg.mpr hu.2
    let M_u := qdsSubSemigroup ℒ Λ s₂R u (localInclusion hX A * localInclusion hY B)
    have hM' : M_u = qdsApproxSemigroup ℒ' Λ R u (localInclusion hXY AB) := by
      dsimp [M_u]; rw [hT'_eq u, hAB_inc]
    have hdiff_sub : s₁R \ s₂R ⊆ Λ.powerset := fun Z hZ ↦
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hZ).1).1
    have hdiff_prop_X : ∀ Z ∈ s₁R \ s₂R, Disjoint Z X ∧ ¬ Z ⊆ Xr := fun Z hZ ↦ by
      rcases Finset.mem_sdiff.mp hZ with ⟨hZ1, hZ2⟩
      rcases Finset.mem_filter.mp hZ1 with ⟨hZpow, hdiam⟩
      have hZΛ : Z ⊆ Λ := Finset.mem_powerset.mp hZpow
      have hZnot : ¬ Z ⊆ Xr := fun hsub ↦
        hZ2 (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_powerset.mpr hsub), hdiam⟩)
      refine ⟨?_, hZnot⟩
      rw [Finset.disjoint_left]
      intro x hxZ hxX
      obtain ⟨z₀, hz₀Z, hz₀not⟩ := Finset.not_subset.mp hZnot
      have hgt : r < dist z₀ x := by
        by_contra! hle
        exact hz₀not (mem_localInflation.mpr ⟨hZΛ hz₀Z, x, hxX, hle⟩)
      have hle : dist z₀ x ≤ r := (dist_le_setDiam hz₀Z hxZ).trans (hdiam.trans hRr)
      linarith
    have hdiff_prop_Y : ∀ Z ∈ s₁R \ s₂R, Disjoint Z Y ∧ ¬ Z ⊆ Yr := fun Z hZ ↦ by
      rcases Finset.mem_sdiff.mp hZ with ⟨hZ1, hZ2⟩
      rcases Finset.mem_filter.mp hZ1 with ⟨hZpow, hdiam⟩
      have hZΛ : Z ⊆ Λ := Finset.mem_powerset.mp hZpow
      have hZnot : ¬ Z ⊆ Yr := fun hsub ↦
        hZ2 (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_powerset.mpr hsub), hdiam⟩)
      refine ⟨?_, hZnot⟩
      rw [Finset.disjoint_left]
      intro y hyZ hyY
      obtain ⟨z₀, hz₀Z, hz₀not⟩ := Finset.not_subset.mp hZnot
      have hgt : r < dist z₀ y := by
        by_contra! hle
        exact hz₀not (mem_localInflation.mpr ⟨hZΛ hz₀Z, y, hyY, hle⟩)
      have hle : dist z₀ y ≤ r := (dist_le_setDiam hz₀Z hyZ).trans (hdiam.trans hRr)
      linarith
    have hterm : ∀ Z ∈ s₁R \ s₂R,
        (if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0) ≤
          (‖A‖ * ‖B‖ / CF * expTail (v * u) k₀) *
            (‖ℒ.L Z‖ * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z) +
              ‖ℒ.L Z‖ * ∑ y ∈ Y, ∑ z ∈ Z, F (dist y z)) := by
      intro Z hZ
      rcases Finset.mem_sdiff.mp hZ with ⟨hZ1, _⟩
      rcases Finset.mem_filter.mp hZ1 with ⟨hZpow, hdiam⟩
      have hZΛ : Z ⊆ Λ := Finset.mem_powerset.mp hZpow
      simp only [hZΛ, ↓reduceDIte]
      obtain ⟨hdisjZX, hZnotX⟩ := hdiff_prop_X Z hZ
      obtain ⟨hdisjZY, hZnotY⟩ := hdiff_prop_Y Z hZ
      have hdisjXY_Z : Disjoint (X ∪ Y) Z :=
        Finset.disjoint_union_left.mpr ⟨hdisjZX.symm, hdisjZY.symm⟩
      obtain ⟨z₀, hz₀Z, _⟩ := Finset.not_subset.mp hZnotX
      have hZne : Z.Nonempty := ⟨z₀, hz₀Z⟩
      have hrX : r - R < setDist X Z :=
        setDist_localInflation_ge_of_diam hZΛ hXne hZnotX hdiam
      have hrY : r - R < setDist Y Z :=
        setDist_localInflation_ge_of_diam hZΛ hYne hZnotY hdiam
      have hXY_lt : r - R < setDist (X ∪ Y) Z := by
        rw [lt_setDist_iff (hXne.mono Finset.subset_union_left) hZne]
        intro w hw z hz
        rcases Finset.mem_union.mp hw with hwX | hwY
        · exact (lt_setDist_iff hXne hZne _).mp hrX w hwX z hz
        · exact (lt_setDist_iff hYne hZne _).mp hrY w hwY z hz
      have hk_le : k₀ ≤ setDist (X ∪ Y) Z / R := by
        have hlt : k₀ < setDist (X ∪ Y) Z / R := by
          have : k₀ = (r - R) / R := by dsimp [k₀]; rw [sub_div, div_self hR_pos.ne']
          rw [this]
          exact div_lt_div_of_pos_right hXY_lt hR_pos
        exact hlt.le
      have hv' : fNormInteraction ℒ' F * CF * u ≤ v * u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfNorm' hCF_pos.le) hu0
      have hv'_nn : 0 ≤ fNormInteraction ℒ' F * CF * u :=
        mul_nonneg (mul_nonneg (fNormInteraction_nonneg ℒ' F) hCF_pos.le) hu0
      have htail : expTail (fNormInteraction ℒ' F * CF * u) (setDist (X ∪ Y) Z / R) ≤
          expTail (v * u) k₀ :=
        (expTail_antitone_right hv'_nn hk_le).trans (expTail_mono_left hv'_nn hv')
      rw [hM']
      have happ := thm_appLRB hF hfin' hdisjXY_Z hXY hZΛ AB (ℒ.L Z) (ℒ.isCBZero Z) hu0 hR_pos
      have hsum_union : ∑ w ∈ X ∪ Y, ∑ z ∈ Z, F (dist w z) ≤
          (∑ x ∈ X, ∑ z ∈ Z, F (dist x z)) + ∑ y ∈ Y, ∑ z ∈ Z, F (dist y z) :=
        sum_union_le_of_nonneg' fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le
      have hsum_nn : 0 ≤ ∑ w ∈ X ∪ Y, ∑ z ∈ Z, F (dist w z) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le
      calc ‖extendMap hZΛ (ℒ.L Z) (qdsApproxSemigroup ℒ' Λ R u (localInclusion hXY AB))‖
          ≤ ‖ℒ.L Z‖ * ‖AB‖ / CF *
              expTail (fNormInteraction ℒ' F * CF * u) (setDist (X ∪ Y) Z / R) *
              ∑ w ∈ X ∪ Y, ∑ z ∈ Z, F (dist w z) := happ
        _ ≤ ‖ℒ.L Z‖ * (‖A‖ * ‖B‖) / CF * expTail (v * u) k₀ *
              ((∑ x ∈ X, ∑ z ∈ Z, F (dist x z)) + ∑ y ∈ Y, ∑ z ∈ Z, F (dist y z)) := by
            refine mul_le_mul ?_ hsum_union hsum_nn ?_
            · exact mul_le_mul
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hAB_norm (norm_nonneg _)) hCF_pos.le)
                htail (expTail_nonneg hv'_nn _)
                (div_nonneg (mul_nonneg (norm_nonneg _)
                  (mul_nonneg (norm_nonneg A) (norm_nonneg B))) hCF_pos.le)
            · exact mul_nonneg (div_nonneg (mul_nonneg (norm_nonneg _)
                (mul_nonneg (norm_nonneg A) (norm_nonneg B))) hCF_pos.le)
                (expTail_nonneg (mul_nonneg hv_pos.le hu0) _)
        _ = (‖A‖ * ‖B‖ / CF * expTail (v * u) k₀) *
              (‖ℒ.L Z‖ * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z) +
                ‖ℒ.L Z‖ * ∑ y ∈ Y, ∑ z ∈ Z, F (dist y z)) := by ring
    have hfac_nn : 0 ≤ ‖A‖ * ‖B‖ / CF * expTail (v * u) k₀ :=
      mul_nonneg (div_nonneg (mul_nonneg (norm_nonneg A) (norm_nonneg B)) hCF_pos.le)
        (expTail_nonneg (mul_nonneg hv_pos.le hu0) _)
    calc ‖qdsSubSemigroup ℒ Λ s₁R (t - u) ((subGen ℒ Λ s₁R - subGen ℒ Λ s₂R) M_u)‖
        ≤ ‖(subGen ℒ Λ s₁R - subGen ℒ Λ s₂R) M_u‖ :=
          norm_qdsSubSemigroup_apply_le ℒ Λ s₁R htu _
      _ ≤ ∑ Z ∈ s₁R \ s₂R, if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0 :=
          norm_subGen_diff_apply_le ℒ hs_sub M_u
      _ ≤ ∑ Z ∈ s₁R \ s₂R,
            (‖A‖ * ‖B‖ / CF * expTail (v * u) k₀) *
              (‖ℒ.L Z‖ * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z) +
                ‖ℒ.L Z‖ * ∑ y ∈ Y, ∑ z ∈ Z, F (dist y z)) :=
          Finset.sum_le_sum hterm
      _ = (‖A‖ * ‖B‖ / CF * expTail (v * u) k₀) *
            ((∑ x ∈ X, ∑ Z ∈ s₁R \ s₂R, ‖ℒ.L Z‖ * ∑ z ∈ Z, F (dist x z)) +
              ∑ y ∈ Y, ∑ Z ∈ s₁R \ s₂R, ‖ℒ.L Z‖ * ∑ z ∈ Z, F (dist y z)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          congr 1; congr 1
          · calc ∑ Z ∈ s₁R \ s₂R, ‖ℒ.L Z‖ * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z)
                = ∑ Z ∈ s₁R \ s₂R, ∑ x ∈ X, ‖ℒ.L Z‖ * ∑ z ∈ Z, F (dist x z) :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
              _ = ∑ x ∈ X, ∑ Z ∈ s₁R \ s₂R, ‖ℒ.L Z‖ * ∑ z ∈ Z, F (dist x z) := Finset.sum_comm
          · calc ∑ Z ∈ s₁R \ s₂R, ‖ℒ.L Z‖ * ∑ y ∈ Y, ∑ z ∈ Z, F (dist y z)
                = ∑ Z ∈ s₁R \ s₂R, ∑ y ∈ Y, ‖ℒ.L Z‖ * ∑ z ∈ Z, F (dist y z) :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
              _ = ∑ y ∈ Y, ∑ Z ∈ s₁R \ s₂R, ‖ℒ.L Z‖ * ∑ z ∈ Z, F (dist y z) := Finset.sum_comm
      _ ≤ (‖A‖ * ‖B‖ / CF * expTail (v * u) k₀) *
            ((∑ x ∈ X, fNormInteraction ℒ F * (CF + fNorm (Γ := Γ) F) *
                ∑ y ∈ Λ \ Xr, F (dist x y)) +
              ∑ y ∈ Y, fNormInteraction ℒ F * (CF + fNorm (Γ := Γ) F) *
                ∑ x ∈ Λ \ Yr, F (dist y x)) :=
          mul_le_mul_of_nonneg_left (add_le_add
            (Finset.sum_le_sum fun _ _ ↦
              lem_NOS_general hF hfin hdiff_sub hdiff_prop_X)
            (Finset.sum_le_sum fun _ _ ↦
              lem_NOS_general hF hfin hdiff_sub hdiff_prop_Y)) hfac_nn
      _ = cF * expTail (v * u) k₀ := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]; dsimp [cF, Ssum]; ring
  have hint_norm : IntervalIntegrable
      (fun u ↦ ‖qdsSubSemigroup ℒ Λ s₁R (t - u)
        ((subGen ℒ Λ s₁R - subGen ℒ Λ s₂R)
          (qdsSubSemigroup ℒ Λ s₂R u (localInclusion hX A * localInclusion hY B)))‖)
      volume 0 t :=
    (continuous_subSemigroup_duhamel ℒ Λ s₁R s₂R t
      (localInclusion hX A * localInclusion hY B)).norm.intervalIntegrable 0 t
  have hint_b : IntervalIntegrable (fun u : ℝ ↦ cF * expTail (v * u) k₀) volume 0 t :=
    (continuous_const.mul (continuous_expTail_mul_const v k₀)).intervalIntegrable 0 t
  have hcF_nn : 0 ≤ cF := by
    dsimp [cF, Ssum]
    have hfn : 0 ≤ fNorm (Γ := Γ) F := fNorm_nonneg hF
    have hsum1 : 0 ≤ ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le
    have hsum2 : 0 ≤ ∑ y ∈ Y, ∑ x ∈ Λ \ Yr, F (dist y x) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le
    positivity
  have hint_eq : (∫ u in (0 : ℝ)..t, cF * expTail (v * u) k₀) =
      cF * v⁻¹ * expTail (v * t) (r / R) := by
    rw [intervalIntegral.integral_const_mul, integral_expTail_eq hv_pos hk₀_nn]
    have hkp1 : k₀ + 1 = r / R := by dsimp [k₀]; ring
    rw [hkp1]; ring
  have hE : expTail (v * t) (r / R) ≤ v * t * Real.exp 1 := by
    have hexp_le_one : Real.exp (-r / R) * Real.exp (Real.exp 1 * v * t) ≤ 1 := by
      rw [← Real.exp_add, neg_div]
      exact Real.exp_le_one_iff.mpr (by linarith [hexp])
    calc expTail (v * t) (r / R)
        ≤ v * Real.exp (-r / R) * t * Real.exp (Real.exp 1 * v * t + 1) :=
          expTail_le_mul_exp_add_one hr_pos hv_pos.le ht0 hR_pos
      _ = v * t * Real.exp 1 * (Real.exp (-r / R) * Real.exp (Real.exp 1 * v * t)) := by
          rw [Real.exp_add]; ring
      _ ≤ v * t * Real.exp 1 * 1 := mul_le_mul_of_nonneg_left hexp_le_one (by positivity)
      _ = v * t * Real.exp 1 := mul_one _
  have hsum_X : ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y) ≤
      κ * cEpsilon ε * (X.card : ℝ) / (1 + r) ^ αε := by
    have h1 : ∀ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y) ≤ κ * cEpsilon ε / (1 + r) ^ αε := fun x hx ↦ by
      refine sum_powerLaw_le_of_dist_ge hreg hε0 hε1 hr_nn ?_ ?_
      · intro hxMem; exact (Finset.mem_sdiff.mp hxMem).2 (hXXr hx)
      · intro y hy
        rcases Finset.mem_sdiff.mp hy with ⟨hyΛ, hyNot⟩
        by_contra! hlt
        exact hyNot (mem_localInflation.mpr ⟨hyΛ, x, hx, by rw [dist_comm]; exact hlt.le⟩)
    calc ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y)
        ≤ ∑ _x ∈ X, (κ * cEpsilon ε / (1 + r) ^ αε) := Finset.sum_le_sum h1
      _ = κ * cEpsilon ε * (X.card : ℝ) / (1 + r) ^ αε := by simp; ring
  have hsum_Y : ∑ y ∈ Y, ∑ x ∈ Λ \ Yr, F (dist y x) ≤
      κ * cEpsilon ε * (Y.card : ℝ) / (1 + r) ^ αε := by
    have h1 : ∀ y ∈ Y, ∑ x ∈ Λ \ Yr, F (dist y x) ≤ κ * cEpsilon ε / (1 + r) ^ αε := fun y hy ↦ by
      refine sum_powerLaw_le_of_dist_ge hreg hε0 hε1 hr_nn ?_ ?_
      · intro hyMem; exact (Finset.mem_sdiff.mp hyMem).2 (hYYr hy)
      · intro x hx
        rcases Finset.mem_sdiff.mp hx with ⟨hxΛ, hxNot⟩
        by_contra! hlt
        exact hxNot (mem_localInflation.mpr ⟨hxΛ, y, hy, by rw [dist_comm]; exact hlt.le⟩)
    calc ∑ y ∈ Y, ∑ x ∈ Λ \ Yr, F (dist y x)
        ≤ ∑ _y ∈ Y, (κ * cEpsilon ε / (1 + r) ^ αε) := Finset.sum_le_sum h1
      _ = κ * cEpsilon ε * (Y.card : ℝ) / (1 + r) ^ αε := by simp; ring
  have hSsum_le : Ssum ≤ κ * cEpsilon ε * ((X.card : ℝ) + (Y.card : ℝ)) / (1 + r) ^ αε := by
    dsimp [Ssum]
    exact (add_le_add hsum_X hsum_Y).trans_eq (by ring)
  rw [qdsApproxSemigroup_def,
    qdsSubSemigroup_sub_eq_integral ℒ Λ s₁R s₂R t (localInclusion hX A * localInclusion hY B)]
  calc ‖∫ u in (0 : ℝ)..t,
          qdsSubSemigroup ℒ Λ s₁R (t - u)
            ((subGen ℒ Λ s₁R - subGen ℒ Λ s₂R)
              (qdsSubSemigroup ℒ Λ s₂R u (localInclusion hX A * localInclusion hY B)))‖
      ≤ ∫ u in (0 : ℝ)..t,
          ‖qdsSubSemigroup ℒ Λ s₁R (t - u)
            ((subGen ℒ Λ s₁R - subGen ℒ Λ s₂R)
              (qdsSubSemigroup ℒ Λ s₂R u (localInclusion hX A * localInclusion hY B)))‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht0
    _ ≤ ∫ u in (0 : ℝ)..t, cF * expTail (v * u) k₀ :=
        intervalIntegral.integral_mono_on ht0 hint_norm hint_b hpointwise
    _ = cF * v⁻¹ * expTail (v * t) (r / R) := hint_eq
    _ ≤ cF * v⁻¹ * (v * t * Real.exp 1) :=
        mul_le_mul_of_nonneg_left hE (mul_nonneg hcF_nn (inv_nonneg.mpr hv_pos.le))
    _ = ‖A‖ * ‖B‖ / CF * fNormInteraction ℒ F * (CF + fNorm (Γ := Γ) F) * Real.exp 1 * t *
          Ssum := by
        dsimp [cF]; field_simp [hv_pos.ne']
    _ ≤ ‖A‖ * ‖B‖ / CF * fNormInteraction ℒ F * (CF + fNorm (Γ := Γ) F) * Real.exp 1 * t *
          (κ * cEpsilon ε * ((X.card : ℝ) + (Y.card : ℝ)) / (1 + r) ^ αε) := by
        have hnn : 0 ≤ ‖A‖ * ‖B‖ / CF * fNormInteraction ℒ F * (CF + fNorm (Γ := Γ) F) *
            Real.exp 1 * t := by
          have hfn := fNorm_nonneg hF
          positivity
        exact mul_le_mul_of_nonneg_left hSsum_le hnn
    _ = κ * cEpsilon ε / CF * Real.exp 1 * (CF + fNorm (Γ := Γ) F) *
          ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F *
          (t / (1 + r) ^ αε) := by
        ring

end Helpers

/-! ### 2. Decoupled polynomial-decay strictly local approximation -/

section StrictlyLocalPolyDecoupled

variable {Γ : Type*} [MetricSpace Γ] [Countable Γ] [DecidableEq Γ]
  {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- Decoupled polynomial-decay strictly local approximation for products `A * B` with disjoint
`r`-inflations (`2 * r < setDist X Y`), using the explicit constant `slPolyConst`. -/
theorem thm_sl_app_poly_dec_decoupled_explicit {κ ν α ε δ : ℝ} (hreg : IsNuRegular Γ κ ν)
    (_hα : 2 * ν + 1 < α) (hε0 : 0 < ε) (hε1 : ε < α - 2 * ν - 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (_hδα : ν < (1 - δ) * (α - ν - 1 - ε))
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ (powerLawF α))
    {X Y Λ : Finset Γ} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (A : LocalAlg S X) (B : LocalAlg S Y)
    {t r : ℝ} (hr1 : 1 ≤ r) (ht0 : 0 ≤ t) (hdist : 2 * r < setDist X Y)
    (ht : Real.exp 1 *
        (fNormInteraction ℒ (powerLawF α) * convConst (Γ := Γ) (powerLawF α)) * t ≤
      r ^ δ) :
    let F : ℝ → ℝ := powerLawF α
    let αε : ℝ := α - ν - 1 - ε
    let C : ℝ := slPolyConst Γ κ ν α ε δ
    ‖qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B) -
        localInclusion localInflation_subset
          (qdsSemigroup ℒ (localInflation Λ X r) t
            (localInclusion (subset_localInflation hX (by linarith)) A)) *
        localInclusion localInflation_subset
          (qdsSemigroup ℒ (localInflation Λ Y r) t
            (localInclusion (subset_localInflation hY (by linarith)) B))‖ ≤
      C * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F *
        (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
  intro F αε C
  have hd_pos : 0 < setDist X Y := by linarith
  have hXY_ne : (X ×ˢ Y).Nonempty := by
    by_contra hne
    simp [setDist_def, hne] at hd_pos
  have hXne : X.Nonempty := ⟨hXY_ne.choose.1, (Finset.mem_product.mp hXY_ne.choose_spec).1⟩
  have hYne : Y.Nonempty := ⟨hXY_ne.choose.2, (Finset.mem_product.mp hXY_ne.choose_spec).2⟩
  have : Nonempty Γ := ⟨hXne.choose⟩
  have hF : IsFFunction (Γ := Γ) F :=
    isFFunction_powerLaw_of_isNuRegular hreg (by linarith [hreg.nu_pos, hε0, hε1])
  have hCF_pos : 0 < convConst (Γ := Γ) F := convConst_pos hF
  have hcε_pos : 0 < cEpsilon ε := cEpsilon_pos hε0
  have hfn_nn : 0 ≤ fNorm (Γ := Γ) F := fNorm_nonneg hF
  have hαε : 0 < αε := by dsimp [αε]; linarith [hreg.nu_pos, hε1]
  have hr_nn : 0 ≤ r := by linarith
  have h1r_pos : 0 < 1 + r := by linarith
  have h1r_ge1 : 1 ≤ 1 + r := by linarith
  rcases eq_or_lt_of_le (fNormInteraction_nonneg ℒ F) with hL0 | hLpos
  · have hTΛ := qdsSemigroup_eq_id_of_fNormInteraction_eq_zero hF hfin hL0.symm Λ t
    have hTX := qdsSemigroup_eq_id_of_fNormInteraction_eq_zero hF hfin hL0.symm
      (localInflation Λ X r) t
    have hTY := qdsSemigroup_eq_id_of_fNormInteraction_eq_zero hF hfin hL0.symm
      (localInflation Λ Y r) t
    rw [hTΛ, hTX, hTY, CompletelyBoundedMap.one_apply, CompletelyBoundedMap.one_apply,
      CompletelyBoundedMap.one_apply, localInclusion_trans, localInclusion_trans, sub_self,
      norm_zero, ← hL0]
    simp
  let CF : ℝ := convConst (Γ := Γ) F
  let v : ℝ := fNormInteraction ℒ F * CF
  let R : ℝ := r ^ (1 - δ)
  let Xr : Finset Γ := localInflation Λ X r
  let Yr : Finset Γ := localInflation Λ Y r
  have hXr : Xr ⊆ Λ := localInflation_subset
  have hYr : Yr ⊆ Λ := localInflation_subset
  have hXXr : X ⊆ Xr := subset_localInflation hX hr_nn
  have hYYr : Y ⊆ Yr := subset_localInflation hY hr_nn
  have hXY : X ∪ Y ⊆ Λ := Finset.union_subset hX hY
  have hdisj_r : Disjoint Xr Yr := disjoint_localInflation_of_two_mul_lt_setDist hdist
  let AB : LocalAlg S (X ∪ Y) :=
    localInclusion Finset.subset_union_left A * localInclusion Finset.subset_union_right B
  have hAB_inc : localInclusion hXY AB = localInclusion hX A * localInclusion hY B := by
    simp only [AB, map_mul, localInclusion_trans]
  have hAB_norm : ‖AB‖ ≤ ‖A‖ * ‖B‖ :=
    (norm_mul_le _ _).trans (mul_le_mul (norm_localInclusion_le' _ A)
      (norm_localInclusion_le' _ B) (norm_nonneg _) (norm_nonneg _))
  have hv_pos : 0 < v := mul_pos hLpos hCF_pos
  have hr_pos : 0 < r := by linarith
  have hR_pos : 0 < R := Real.rpow_pos_of_pos hr_pos (1 - δ)
  have hRr : R ≤ r := by
    calc R = r ^ (1 - δ) := rfl
      _ ≤ r ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
      _ = r := Real.rpow_one r
  have hrR_eq : r / R = r ^ δ := by
    calc r / R = r ^ (1 : ℝ) / r ^ (1 - δ) := by dsimp [R]; rw [Real.rpow_one]
      _ = r ^ (1 - (1 - δ)) := (Real.rpow_sub hr_pos 1 (1 - δ)).symm
      _ = r ^ δ := by congr 1; ring
  have hexp_le : Real.exp 1 * v * t ≤ r / R := by rw [hrR_eq]; exact ht
  have hexp_le_one : Real.exp (-r / R) * Real.exp (Real.exp 1 * v * t) ≤ 1 := by
    rw [← Real.exp_add, neg_div]
    exact Real.exp_le_one_iff.mpr (by linarith [hexp_le])
  have hG_bd : tailDecay (Γ := Γ) F (R / 2) ≤
      κ * cEpsilon ε * 2 ^ αε / (1 + r) ^ ((1 - δ) * αε) :=
    tailDecay_half_rpow_le hreg hε0 hε1 hr1 hδ0 hδ1
  have hcard_union : ((localInflation Λ (X ∪ Y) r).card : ℝ) ≤
      ((X.card : ℝ) + (Y.card : ℝ)) * κ * (1 + r) ^ ν := by
    rw [localInflation_union]
    have hc1 : ((Xr ∪ Yr).card : ℝ) ≤ (Xr.card : ℝ) + (Yr.card : ℝ) := by
      exact_mod_cast Finset.card_union_le Xr Yr
    have hcX : (Xr.card : ℝ) ≤ (X.card : ℝ) * κ * (1 + r) ^ ν :=
      card_localInflation_le_of_isNuRegular hreg Λ X hr_nn
    have hcY : (Yr.card : ℝ) ≤ (Y.card : ℝ) * κ * (1 + r) ^ ν :=
      card_localInflation_le_of_isNuRegular hreg Λ Y hr_nn
    linarith
  have hpow_add : (1 + r) ^ ((1 - δ) * αε - ν) * (1 + r) ^ ν = (1 + r) ^ ((1 - δ) * αε) := by
    rw [← Real.rpow_add h1r_pos]; congr 1; ring
  have hpow_exp1 : (1 + r) ^ ((1 - δ) * αε - ν) ≤ (1 + r) ^ ((1 - δ) * αε) * (1 + r) ^ αε := by
    have h1 : (1 + r) ^ ((1 - δ) * αε - ν) ≤ (1 + r) ^ ((1 - δ) * αε) :=
      Real.rpow_le_rpow_of_exponent_le h1r_ge1 (by linarith [hreg.nu_pos])
    have h2 : (1 : ℝ) ≤ (1 + r) ^ αε := Real.one_le_rpow h1r_ge1 hαε.le
    calc (1 + r) ^ ((1 - δ) * αε - ν)
        ≤ (1 + r) ^ ((1 - δ) * αε) := h1
      _ = (1 + r) ^ ((1 - δ) * αε) * 1 := (mul_one _).symm
      _ ≤ (1 + r) ^ ((1 - δ) * αε) * (1 + r) ^ αε :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg h1r_pos.le _)
  have hpow_exp2 : (1 + r) ^ ((1 - δ) * αε - ν) ≤ (1 + r) ^ αε := by
    refine Real.rpow_le_rpow_of_exponent_le h1r_ge1 ?_
    have : 0 ≤ δ * αε := mul_nonneg hδ0.le hαε.le
    linarith [hreg.nu_pos]
  have hsum_tail_union :
      ∑ w ∈ X ∪ Y, ∑ z ∈ Λ \ localInflation Λ (X ∪ Y) r, F (dist w z) ≤
        κ * cEpsilon ε * ((X.card : ℝ) + (Y.card : ℝ)) / (1 + r) ^ αε := by
    have hsubX : Λ \ localInflation Λ (X ∪ Y) r ⊆ Λ \ Xr := by
      rw [localInflation_union]
      exact Finset.sdiff_subset_sdiff (subset_refl _) Finset.subset_union_left
    have hsubY : Λ \ localInflation Λ (X ∪ Y) r ⊆ Λ \ Yr := by
      rw [localInflation_union]
      exact Finset.sdiff_subset_sdiff (subset_refl _) Finset.subset_union_right
    have hunion :
        ∑ w ∈ X ∪ Y, ∑ z ∈ Λ \ localInflation Λ (X ∪ Y) r, F (dist w z) ≤
          (∑ x ∈ X, ∑ z ∈ Λ \ Xr, F (dist x z)) + ∑ y ∈ Y, ∑ z ∈ Λ \ Yr, F (dist y z) := by
      have h1 : ∑ w ∈ X ∪ Y, ∑ z ∈ Λ \ localInflation Λ (X ∪ Y) r, F (dist w z) ≤
          (∑ x ∈ X, ∑ z ∈ Λ \ localInflation Λ (X ∪ Y) r, F (dist x z)) +
            ∑ y ∈ Y, ∑ z ∈ Λ \ localInflation Λ (X ∪ Y) r, F (dist y z) :=
        sum_union_le_of_nonneg' fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le
      refine h1.trans (add_le_add ?_ ?_)
      · exact Finset.sum_le_sum fun _ _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg hsubX fun _ _ _ ↦ (hF.pos dist_nonneg).le
      · exact Finset.sum_le_sum fun _ _ ↦
          Finset.sum_le_sum_of_subset_of_nonneg hsubY fun _ _ _ ↦ (hF.pos dist_nonneg).le
    have hsumX : ∑ x ∈ X, ∑ z ∈ Λ \ Xr, F (dist x z) ≤
        κ * cEpsilon ε * (X.card : ℝ) / (1 + r) ^ αε := by
      have h1 : ∀ x ∈ X, ∑ z ∈ Λ \ Xr, F (dist x z) ≤ κ * cEpsilon ε / (1 + r) ^ αε := fun x hx ↦ by
        refine sum_powerLaw_le_of_dist_ge hreg hε0 hε1 hr_nn ?_ ?_
        · intro hxMem; exact (Finset.mem_sdiff.mp hxMem).2 (hXXr hx)
        · intro z hz
          rcases Finset.mem_sdiff.mp hz with ⟨hzΛ, hzNot⟩
          by_contra! hlt
          exact hzNot (mem_localInflation.mpr ⟨hzΛ, x, hx, by rw [dist_comm]; exact hlt.le⟩)
      calc ∑ x ∈ X, ∑ z ∈ Λ \ Xr, F (dist x z)
          ≤ ∑ _x ∈ X, (κ * cEpsilon ε / (1 + r) ^ αε) := Finset.sum_le_sum h1
        _ = κ * cEpsilon ε * (X.card : ℝ) / (1 + r) ^ αε := by simp; ring
    have hsumY : ∑ y ∈ Y, ∑ z ∈ Λ \ Yr, F (dist y z) ≤
        κ * cEpsilon ε * (Y.card : ℝ) / (1 + r) ^ αε := by
      have h1 : ∀ y ∈ Y, ∑ z ∈ Λ \ Yr, F (dist y z) ≤ κ * cEpsilon ε / (1 + r) ^ αε := fun y hy ↦ by
        refine sum_powerLaw_le_of_dist_ge hreg hε0 hε1 hr_nn ?_ ?_
        · intro hyMem; exact (Finset.mem_sdiff.mp hyMem).2 (hYYr hy)
        · intro z hz
          rcases Finset.mem_sdiff.mp hz with ⟨hzΛ, hzNot⟩
          by_contra! hlt
          exact hzNot (mem_localInflation.mpr ⟨hzΛ, y, hy, by rw [dist_comm]; exact hlt.le⟩)
      calc ∑ y ∈ Y, ∑ z ∈ Λ \ Yr, F (dist y z)
          ≤ ∑ _y ∈ Y, (κ * cEpsilon ε / (1 + r) ^ αε) := Finset.sum_le_sum h1
        _ = κ * cEpsilon ε * (Y.card : ℝ) / (1 + r) ^ αε := by simp; ring
    exact hunion.trans ((add_le_add hsumX hsumY).trans_eq (by ring))
  let M : ℝ :=
    κ * cEpsilon ε / CF * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F
  have hκ0 : 0 ≤ κ := hreg.kappa_pos.le
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  let s₂R : Finset (Finset Γ) := (Xr.powerset ∪ Yr.powerset).filter fun Z ↦ setDiam Z ≤ R
  let ℒ' := restrictInteraction ℒ (fun Z ↦ Z ⊆ Xr ∨ Z ⊆ Yr)
  have hfin' : HasFiniteFNorm ℒ' F := hfin.restrict _
  have hfNorm' : fNormInteraction ℒ' F ≤ fNormInteraction ℒ F :=
    fNormInteraction_restrict_le hfin _
  have hfilter_s2 : Λ.powerset.filter (fun Z ↦ Z ⊆ Xr ∨ Z ⊆ Yr) = Xr.powerset ∪ Yr.powerset := by
    ext Z; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union]
    exact ⟨fun h ↦ h.2, fun h ↦ h.elim (fun h1 ↦ ⟨h1.trans hXr, Or.inl h1⟩)
      (fun h2 ↦ ⟨h2.trans hYr, Or.inr h2⟩)⟩
  have hfilter_s2R :
      (Λ.powerset.filter fun Z ↦ setDiam Z ≤ R).filter (fun Z ↦ Z ⊆ Xr ∨ Z ⊆ Yr) = s₂R := by
    ext Z; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_union, s₂R]
    exact ⟨fun ⟨⟨_, hdiam⟩, hsub⟩ ↦ ⟨hsub, hdiam⟩, fun ⟨hsub, hdiam⟩ ↦
      ⟨⟨hsub.elim (fun h1 ↦ h1.trans hXr) (fun h2 ↦ h2.trans hYr), hdiam⟩, hsub⟩⟩
  have hprod_eq :
      localInclusion hXr (qdsSemigroup ℒ Xr t (localInclusion hXXr A)) *
          localInclusion hYr (qdsSemigroup ℒ Yr t (localInclusion hYYr B)) =
        qdsSemigroup ℒ' Λ t (localInclusion hXY AB) := by
    rw [hAB_inc, ← localInclusion_trans hXXr hXr A, ← localInclusion_trans hYYr hYr B]
    exact (qdsSemigroup_restrictInteraction_disjoint_mul ℒ hdisj_r hXr hYr t
      (localInclusion hXXr A) (localInclusion hYYr B)).symm
  have hs2R_eq :
      qdsSubSemigroup ℒ Λ s₂R t (localInclusion hX A * localInclusion hY B) =
        qdsApproxSemigroup ℒ' Λ R t (localInclusion hXY AB) := by
    rw [qdsApproxSemigroup_restrictInteraction, hfilter_s2R, hAB_inc]
  have hdyn_helper : ∀ (ℒ₀ : DissipativeInteraction S),
      HasFiniteFNorm ℒ₀ F → fNormInteraction ℒ₀ F ≤ fNormInteraction ℒ F →
      ‖qdsSemigroup ℒ₀ Λ t (localInclusion hXY AB) -
          qdsApproxSemigroup ℒ₀ Λ R t (localInclusion hXY AB)‖ ≤
        M * (κ * 2 ^ αε * CF + κ * 2 ^ αε * cEpsilon ε) *
          (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
    intro ℒ₀ hfin₀ hfNorm₀
    rcases eq_or_lt_of_le (fNormInteraction_nonneg ℒ₀ F) with hL0' | hLpos'
    · have hdyn := thm_dyn_diff hF hfin₀ hXY AB ht0 hr_nn hR_pos
      dsimp only at hdyn
      simp only [← hL0', mul_zero, zero_mul] at hdyn
      have hgoal_nn : 0 ≤ M * (κ * 2 ^ αε * CF + κ * 2 ^ αε * cEpsilon ε) *
          (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by positivity
      exact hdyn.trans hgoal_nn
    · let v₀ := fNormInteraction ℒ₀ F * CF
      have hv₀_pos : 0 < v₀ := mul_pos hLpos' hCF_pos
      have hv₀_le : v₀ ≤ v := mul_le_mul_of_nonneg_right hfNorm₀ hCF_pos.le
      have hexp₀_le_one : Real.exp (-r / R) * Real.exp (Real.exp 1 * v₀ * t) ≤ 1 := by
        have h1 : Real.exp (Real.exp 1 * v₀ * t) ≤ Real.exp (Real.exp 1 * v * t) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hv₀_le (Real.exp_pos 1).le) ht0)
        exact (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans hexp_le_one
      have hE₀ : expTail (v₀ * t) (1 + r / R) / (v₀ * CF) ≤ t / CF := by
        have hE1 : expTail (v₀ * t) (1 + r / R) ≤ v₀ * t := by
          calc expTail (v₀ * t) (1 + r / R)
              ≤ Real.exp (-r / R) * v₀ * t * Real.exp (Real.exp 1 * v₀ * t) :=
                expTail_one_add_le hr_nn hv₀_pos.le ht0 hR_pos
            _ = v₀ * t * (Real.exp (-r / R) * Real.exp (Real.exp 1 * v₀ * t)) := by ring
            _ ≤ v₀ * t * 1 := mul_le_mul_of_nonneg_left hexp₀_le_one (mul_nonneg hv₀_pos.le ht0)
            _ = v₀ * t := mul_one _
        calc expTail (v₀ * t) (1 + r / R) / (v₀ * CF)
            ≤ (v₀ * t) / (v₀ * CF) :=
              div_le_div_of_nonneg_right hE1 (mul_nonneg hv₀_pos.le hCF_pos.le)
          _ = t / CF := by field_simp [hv₀_pos.ne', hCF_pos.ne']
      have hdyn := thm_dyn_diff hF hfin₀ hXY AB ht0 hr_nn hR_pos
      have hpart1 :
          ‖AB‖ * fNormInteraction ℒ₀ F * tailDecay (Γ := Γ) F (R / 2) *
              (t * ((localInflation Λ (X ∪ Y) r).card : ℝ)) ≤
            M * (κ * 2 ^ αε * CF) * (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
        calc ‖AB‖ * fNormInteraction ℒ₀ F * tailDecay (Γ := Γ) F (R / 2) *
                (t * ((localInflation Λ (X ∪ Y) r).card : ℝ))
            ≤ (‖A‖ * ‖B‖) * fNormInteraction ℒ F *
                (κ * cEpsilon ε * 2 ^ αε / (1 + r) ^ ((1 - δ) * αε)) *
                (t * (((X.card : ℝ) + (Y.card : ℝ)) * κ * (1 + r) ^ ν)) := by
              refine mul_le_mul
                (mul_le_mul
                  (mul_le_mul hAB_norm hfNorm₀ hLpos'.le
                    (mul_nonneg (norm_nonneg A) (norm_nonneg B)))
                  hG_bd (tailDecay_nonneg hF _) (mul_nonneg (mul_nonneg (norm_nonneg A)
                    (norm_nonneg B)) hLpos.le))
                (mul_le_mul_of_nonneg_left hcard_union ht0)
                (mul_nonneg ht0 (Nat.cast_nonneg _)) (by positivity)
          _ = M * (κ * 2 ^ αε * CF) * (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
              dsimp [M, CF]
              rw [← hpow_add]
              have h1 : (1 + r) ^ ((1 - δ) * αε - ν) ≠ 0 := (Real.rpow_pos_of_pos h1r_pos _).ne'
              have h2 : (1 + r) ^ ν ≠ 0 := (Real.rpow_pos_of_pos h1r_pos _).ne'
              field_simp [hCF_pos.ne', h1, h2]
      have hpart2 :
          ‖AB‖ * fNormInteraction ℒ₀ F * tailDecay (Γ := Γ) F (R / 2) *
              (expTail (v₀ * t) (1 + r / R) / (v₀ * CF) *
                ∑ w ∈ X ∪ Y, ∑ z ∈ Λ \ localInflation Λ (X ∪ Y) r, F (dist w z)) ≤
            M * (κ * 2 ^ αε * cEpsilon ε) * (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
        have hsum_nn : 0 ≤ ∑ w ∈ X ∪ Y, ∑ z ∈ Λ \ localInflation Λ (X ∪ Y) r, F (dist w z) :=
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le
        have hprod_nn : 0 ≤ expTail (v₀ * t) (1 + r / R) / (v₀ * CF) *
            ∑ w ∈ X ∪ Y, ∑ z ∈ Λ \ localInflation Λ (X ∪ Y) r, F (dist w z) :=
          mul_nonneg (div_nonneg (expTail_nonneg (mul_nonneg hv₀_pos.le ht0) _)
            (mul_nonneg hv₀_pos.le hCF_pos.le)) hsum_nn
        have hfrac_cmp : t / ((1 + r) ^ ((1 - δ) * αε) * (1 + r) ^ αε) ≤
            t / (1 + r) ^ ((1 - δ) * αε - ν) :=
          div_le_div_of_nonneg_left ht0 (Real.rpow_pos_of_pos h1r_pos _) hpow_exp1
        calc ‖AB‖ * fNormInteraction ℒ₀ F * tailDecay (Γ := Γ) F (R / 2) *
                (expTail (v₀ * t) (1 + r / R) / (v₀ * CF) *
                  ∑ w ∈ X ∪ Y, ∑ z ∈ Λ \ localInflation Λ (X ∪ Y) r, F (dist w z))
            ≤ (‖A‖ * ‖B‖) * fNormInteraction ℒ F *
                (κ * cEpsilon ε * 2 ^ αε / (1 + r) ^ ((1 - δ) * αε)) *
                ((t / CF) * (κ * cEpsilon ε * ((X.card : ℝ) + (Y.card : ℝ)) / (1 + r) ^ αε)) := by
              refine mul_le_mul
                (mul_le_mul
                  (mul_le_mul hAB_norm hfNorm₀ hLpos'.le
                    (mul_nonneg (norm_nonneg A) (norm_nonneg B)))
                  hG_bd (tailDecay_nonneg hF _) (mul_nonneg (mul_nonneg (norm_nonneg A)
                    (norm_nonneg B)) hLpos.le))
                (mul_le_mul hE₀ hsum_tail_union hsum_nn (div_nonneg ht0 hCF_pos.le))
                hprod_nn (by positivity)
          _ = M * (κ * 2 ^ αε * cEpsilon ε) *
                (t / ((1 + r) ^ ((1 - δ) * αε) * (1 + r) ^ αε)) := by
              dsimp [M]; ring
          _ ≤ M * (κ * 2 ^ αε * cEpsilon ε) * (t / (1 + r) ^ ((1 - δ) * αε - ν)) :=
              mul_le_mul_of_nonneg_left hfrac_cmp (by positivity)
      calc ‖qdsSemigroup ℒ₀ Λ t (localInclusion hXY AB) -
              qdsApproxSemigroup ℒ₀ Λ R t (localInclusion hXY AB)‖
          ≤ ‖AB‖ * fNormInteraction ℒ₀ F * tailDecay (Γ := Γ) F (R / 2) *
                (t * ((localInflation Λ (X ∪ Y) r).card : ℝ)) +
              ‖AB‖ * fNormInteraction ℒ₀ F * tailDecay (Γ := Γ) F (R / 2) *
                (expTail (v₀ * t) (1 + r / R) / (v₀ * CF) *
                  ∑ w ∈ X ∪ Y, ∑ z ∈ Λ \ localInflation Λ (X ∪ Y) r, F (dist w z)) := by
            simpa only [mul_add] using hdyn
        _ ≤ M * (κ * 2 ^ αε * CF) * (t / (1 + r) ^ ((1 - δ) * αε - ν)) +
              M * (κ * 2 ^ αε * cEpsilon ε) * (t / (1 + r) ^ ((1 - δ) * αε - ν)) :=
            add_le_add hpart1 hpart2
        _ = M * (κ * 2 ^ αε * CF + κ * 2 ^ αε * cEpsilon ε) *
              (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by ring
  have hterm1 :
      ‖qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B) -
          qdsApproxSemigroup ℒ Λ R t (localInclusion hX A * localInclusion hY B)‖ ≤
        M * (κ * 2 ^ αε * CF + κ * 2 ^ αε * cEpsilon ε) *
          (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
    rw [← hAB_inc]
    exact hdyn_helper ℒ hfin le_rfl
  have hterm2 :
      ‖qdsApproxSemigroup ℒ Λ R t (localInclusion hX A * localInclusion hY B) -
          qdsSubSemigroup ℒ Λ s₂R t (localInclusion hX A * localInclusion hY B)‖ ≤
        M * (Real.exp 1 * (CF + fNorm (Γ := Γ) F)) *
          (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
    have hmid := middle_approx_diff_decoupled_le hreg hε0 hε1 hfin hLpos hX hY hXne hYne A B
      ht0 hr1 hR_pos hRr hexp_le
    have hfrac_cmp : t / (1 + r) ^ αε ≤ t / (1 + r) ^ ((1 - δ) * αε - ν) :=
      div_le_div_of_nonneg_left ht0 (Real.rpow_pos_of_pos h1r_pos _) hpow_exp2
    calc ‖qdsApproxSemigroup ℒ Λ R t (localInclusion hX A * localInclusion hY B) -
            qdsSubSemigroup ℒ Λ s₂R t (localInclusion hX A * localInclusion hY B)‖
        ≤ M * (Real.exp 1 * (CF + fNorm (Γ := Γ) F)) * (t / (1 + r) ^ αε) := by
          simpa only [M, CF, F, αε] using hmid.trans_eq (by ring)
      _ ≤ M * (Real.exp 1 * (CF + fNorm (Γ := Γ) F)) *
            (t / (1 + r) ^ ((1 - δ) * αε - ν)) :=
          mul_le_mul_of_nonneg_left hfrac_cmp (by positivity)
  have hterm3 :
      ‖qdsSubSemigroup ℒ Λ s₂R t (localInclusion hX A * localInclusion hY B) -
          localInclusion hXr (qdsSemigroup ℒ Xr t (localInclusion hXXr A)) *
            localInclusion hYr (qdsSemigroup ℒ Yr t (localInclusion hYYr B))‖ ≤
        M * (κ * 2 ^ αε * CF + κ * 2 ^ αε * cEpsilon ε) *
          (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
    rw [hs2R_eq, hprod_eq, norm_sub_rev]
    exact hdyn_helper ℒ' hfin' hfNorm'
  have hpow_cmp : 2 * (2 : ℝ) ^ αε ≤ (2 : ℝ) ^ (2 * αε) * (2 : ℝ) ^ (2 - δ) := by
    rw [← Real.rpow_one_add' (by norm_num : (0 : ℝ) ≤ 2) (by linarith),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hcoeff_le :
      (κ * 2 ^ αε * CF + κ * 2 ^ αε * cEpsilon ε) +
          (κ * 2 ^ αε * CF + κ * 2 ^ αε * cEpsilon ε) ≤
        κ * 2 ^ (2 * αε) * 2 ^ (2 - δ) * (cEpsilon ε + CF) := by
    have h1 : κ * (2 * (2 : ℝ) ^ αε) * CF ≤ κ * (2 ^ (2 * αε) * 2 ^ (2 - δ)) * CF :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_cmp hκ0) hCF_pos.le
    have h2 : κ * (2 * (2 : ℝ) ^ αε) * cEpsilon ε ≤
        κ * (2 ^ (2 * αε) * 2 ^ (2 - δ)) * cEpsilon ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_cmp hκ0) hcε_pos.le
    linarith
  have htri :
      ‖qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B) -
          localInclusion hXr (qdsSemigroup ℒ Xr t (localInclusion hXXr A)) *
            localInclusion hYr (qdsSemigroup ℒ Yr t (localInclusion hYYr B))‖ ≤
        ‖qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B) -
            qdsApproxSemigroup ℒ Λ R t (localInclusion hX A * localInclusion hY B)‖ +
          ‖qdsApproxSemigroup ℒ Λ R t (localInclusion hX A * localInclusion hY B) -
              qdsSubSemigroup ℒ Λ s₂R t (localInclusion hX A * localInclusion hY B)‖ +
          ‖qdsSubSemigroup ℒ Λ s₂R t (localInclusion hX A * localInclusion hY B) -
              localInclusion hXr (qdsSemigroup ℒ Xr t (localInclusion hXXr A)) *
                localInclusion hYr (qdsSemigroup ℒ Yr t (localInclusion hYYr B))‖ := by
    have hsplit :
        qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B) -
            localInclusion hXr (qdsSemigroup ℒ Xr t (localInclusion hXXr A)) *
              localInclusion hYr (qdsSemigroup ℒ Yr t (localInclusion hYYr B)) =
          (qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B) -
              qdsApproxSemigroup ℒ Λ R t (localInclusion hX A * localInclusion hY B)) +
            (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A * localInclusion hY B) -
                qdsSubSemigroup ℒ Λ s₂R t (localInclusion hX A * localInclusion hY B)) +
            (qdsSubSemigroup ℒ Λ s₂R t (localInclusion hX A * localInclusion hY B) -
                localInclusion hXr (qdsSemigroup ℒ Xr t (localInclusion hXXr A)) *
                  localInclusion hYr (qdsSemigroup ℒ Yr t (localInclusion hYYr B))) := by abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hfrac_nn : 0 ≤ t / (1 + r) ^ ((1 - δ) * αε - ν) :=
    div_nonneg ht0 (Real.rpow_nonneg h1r_pos.le _)
  calc ‖qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B) -
          localInclusion hXr (qdsSemigroup ℒ Xr t (localInclusion hXXr A)) *
            localInclusion hYr (qdsSemigroup ℒ Yr t (localInclusion hYYr B))‖
      ≤ M * (κ * 2 ^ αε * CF + κ * 2 ^ αε * cEpsilon ε) *
            (t / (1 + r) ^ ((1 - δ) * αε - ν)) +
          M * (Real.exp 1 * (CF + fNorm (Γ := Γ) F)) *
            (t / (1 + r) ^ ((1 - δ) * αε - ν)) +
          M * (κ * 2 ^ αε * CF + κ * 2 ^ αε * cEpsilon ε) *
            (t / (1 + r) ^ ((1 - δ) * αε - ν)) :=
        htri.trans (add_le_add (add_le_add hterm1 hterm2) hterm3)
    _ = M * (((κ * 2 ^ αε * CF + κ * 2 ^ αε * cEpsilon ε) +
          (κ * 2 ^ αε * CF + κ * 2 ^ αε * cEpsilon ε)) +
          Real.exp 1 * (CF + fNorm (Γ := Γ) F)) * (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by ring
    _ ≤ M * (κ * 2 ^ (2 * αε) * 2 ^ (2 - δ) * (cEpsilon ε + CF) +
          Real.exp 1 * (CF + fNorm (Γ := Γ) F)) * (t / (1 + r) ^ ((1 - δ) * αε - ν)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add hcoeff_le le_rfl) hM_nn) hfrac_nn
    _ = C * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F *
          (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
        dsimp [C, M]; rw [slPolyConst_def]; ring

/-- Existential-constant companion to `thm_sl_app_poly_dec_decoupled_explicit`. -/
theorem thm_sl_app_poly_dec_decoupled {κ ν α ε δ : ℝ} (hreg : IsNuRegular Γ κ ν)
    (hα : 2 * ν + 1 < α) (hε0 : 0 < ε) (hε1 : ε < α - 2 * ν - 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδα : ν < (1 - δ) * (α - ν - 1 - ε))
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ (powerLawF α)) :
    let F : ℝ → ℝ := powerLawF α
    let αε : ℝ := α - ν - 1 - ε
    ∃ C : ℝ, 0 < C ∧
      ∀ {X Y Λ : Finset Γ} (hX : X ⊆ Λ) (hY : Y ⊆ Λ) (A : LocalAlg S X) (B : LocalAlg S Y)
        {t r : ℝ} (hr1 : 1 ≤ r), 0 ≤ t → 2 * r < setDist X Y →
        Real.exp 1 * (fNormInteraction ℒ F * convConst (Γ := Γ) F) * t ≤ r ^ δ →
        ‖qdsSemigroup ℒ Λ t (localInclusion hX A * localInclusion hY B) -
            localInclusion localInflation_subset
              (qdsSemigroup ℒ (localInflation Λ X r) t
                (localInclusion (subset_localInflation hX (zero_le_one.trans hr1)) A)) *
            localInclusion localInflation_subset
              (qdsSemigroup ℒ (localInflation Λ Y r) t
                (localInclusion (subset_localInflation hY (zero_le_one.trans hr1)) B))‖ ≤
          C * ‖A‖ * ‖B‖ * ((X.card : ℝ) + (Y.card : ℝ)) * fNormInteraction ℒ F *
            (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
  intro F αε
  rcases isEmpty_or_nonempty Γ with hempty | hne
  · refine ⟨1, zero_lt_one, fun {X Y Λ} _ _ _ _ {t r} hr1 _ hdist _ ↦ ?_⟩
    exfalso
    have hXe : X = ∅ := Finset.eq_empty_of_isEmpty X
    subst hXe
    have hset : setDist (∅ : Finset Γ) Y = 0 := by simp [setDist_def]
    linarith
  exact ⟨slPolyConst Γ κ ν α ε δ,
    slPolyConst_pos hreg (by linarith [hreg.nu_pos, hα]) hε0,
    fun {X Y Λ} hX hY A B {t r} hr1 ht0 hdist ht ↦
      thm_sl_app_poly_dec_decoupled_explicit hreg hα hε0 hε1 hδ0 hδ1 hδα hfin hX hY A B
        hr1 ht0 hdist ht⟩

end StrictlyLocalPolyDecoupled

end Papers.arxiv_2404_17577
