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
# Polynomial-Decay Strictly Local Approximations (`arxiv-2404.17577`)

Section 2.4 power-law strictly local approximation theorem (`thm:sl_app_poly_dec`,
`RoonSims_26.04.2024.tex` lines 823–884):
- `slPolyConst`: explicit positive polynomial localization constant matching proof display `(880)`.
- `thm_sl_app_poly_dec_explicit` and `thm_sl_app_poly_dec` (`thm:sl_app_poly_dec`, `(836)`).

The decoupled product companion `thm_sl_app_poly_dec_decoupled_explicit` and
`thm_sl_app_poly_dec_decoupled` live in `StrictlyLocalPolyDecoupled.lean`.

## Source correspondence

Cites `RoonSims_26.04.2024.tex` (`arXiv:2404.17577`):
- `\label{thm:sl_app_poly_dec}`, `(836)`–`(840)`, `(880)`:
  `slPolyConst`, `thm_sl_app_poly_dec_explicit`, `thm_sl_app_poly_dec`.

## Formalization Notes

In `thm:sl_app_poly_dec`, equation `(840)` writes `κ 2^(2 α_ε) 2^(1 - δ)` inside `C`, whereas the
proof display `(880)` produces `κ 2^(2 α_ε) 2^(2 - δ)` (a factor of `2` larger; when `α_ε < δ`, the
combined `|X(r)|` coefficient `2 * 2^α_ε` exceeds `2^(2 α_ε) 2^(1 - δ)`). Because
`1 + α_ε < 2 α_ε + (2 - δ)` holds unconditionally for `α_ε > 0` and `δ < 1`, the `(880)` constant
`slPolyConst` holds universally. In addition, proof line `L864` states `R < r` for `r ≥ 1`, though
at `r = 1` equality `R = r = 1` holds (`r - R = 0 < d(X, Z)` remains valid).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder Topology
open Filter MeasureTheory

namespace Papers.arxiv_2404_17577

/-! ### 1. Explicit constant `slPolyConst` and elementary power estimates -/

section Helpers

/-- Explicit polynomial strictly local approximation constant from proof display `(880)` of
`thm:sl_app_poly_dec`. -/
def slPolyConst (Γ : Type*) [MetricSpace Γ] (κ ν α ε δ : ℝ) : ℝ :=
  let F : ℝ → ℝ := powerLawF α
  let αε : ℝ := α - ν - 1 - ε
  let CF : ℝ := convConst (Γ := Γ) F
  κ * cEpsilon ε / CF *
    (κ * 2 ^ (2 * αε) * 2 ^ (2 - δ) * (cEpsilon ε + CF) +
      Real.exp 1 * (CF + fNorm (Γ := Γ) F))

lemma slPolyConst_def (Γ : Type*) [MetricSpace Γ] (κ ν α ε δ : ℝ) :
    slPolyConst Γ κ ν α ε δ =
      let F : ℝ → ℝ := powerLawF α
      let αε : ℝ := α - ν - 1 - ε
      let CF : ℝ := convConst (Γ := Γ) F
      κ * cEpsilon ε / CF *
        (κ * 2 ^ (2 * αε) * 2 ^ (2 - δ) * (cEpsilon ε + CF) +
          Real.exp 1 * (CF + fNorm (Γ := Γ) F)) := (rfl)

lemma slPolyConst_pos {Γ : Type*} [MetricSpace Γ] [Countable Γ] [Nonempty Γ]
    {κ ν α ε δ : ℝ} (hreg : IsNuRegular Γ κ ν) (hα : ν + 1 < α) (hε0 : 0 < ε) :
    0 < slPolyConst Γ κ ν α ε δ := by
  have hF := isFFunction_powerLaw_of_isNuRegular hreg hα
  have hκ : 0 < κ := hreg.kappa_pos
  have hcε : 0 < cEpsilon ε := cEpsilon_pos hε0
  have hCF : 0 < convConst (Γ := Γ) (powerLawF α) := convConst_pos hF
  have hnorm : 0 ≤ fNorm (Γ := Γ) (powerLawF α) := fNorm_nonneg hF
  rw [slPolyConst_def]
  positivity

private lemma norm_localInclusion_le' {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)] {X Λ : Finset Γ} (h : X ⊆ Λ)
    (A : LocalAlg S X) :
    ‖localInclusion h A‖ ≤ ‖A‖ :=
  NonUnitalStarAlgHom.norm_apply_le (localInclusion h) A

lemma tailDecay_half_rpow_le {Γ : Type*} [MetricSpace Γ] [Countable Γ]
    {κ ν α ε δ : ℝ} (hreg : IsNuRegular Γ κ ν)
    (hε0 : 0 < ε) (hε1 : ε < α - 2 * ν - 1)
    {r : ℝ} (hr : 1 ≤ r) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let F : ℝ → ℝ := powerLawF α
    let αε : ℝ := α - ν - 1 - ε
    let R : ℝ := r ^ (1 - δ)
    tailDecay (Γ := Γ) F (R / 2) ≤
      κ * cEpsilon ε * 2 ^ αε / (1 + r) ^ ((1 - δ) * αε) := by
  intro F αε R
  have hr0 : 0 ≤ r := by linarith
  have hαε : 0 < αε := by dsimp [αε]; linarith [hreg.nu_pos]
  have hR_nn : 0 ≤ R := Real.rpow_nonneg hr0 (1 - δ)
  have h1r_pos : 0 < 1 + r := by linarith
  have hG := tailDecay_powerLaw_le_exact hreg hε0 hε1 (by linarith : 0 ≤ R / 2)
  have h1R : 1 + R ≤ 2 * (1 + R / 2) := by linarith
  have hpow1 : (1 + R) ^ αε ≤ 2 ^ αε * (1 + R / 2) ^ αε := by
    calc (1 + R) ^ αε
        ≤ (2 * (1 + R / 2)) ^ αε := Real.rpow_le_rpow (by linarith) h1R hαε.le
      _ = 2 ^ αε * (1 + R / 2) ^ αε := Real.mul_rpow zero_le_two (by linarith)
  have hpow2 : (1 + r) ^ ((1 - δ) * αε) ≤ (1 + R) ^ αε := by
    rw [Real.rpow_mul h1r_pos.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg h1r_pos.le _)
      (one_add_rpow_le_one_add_rpow hr0 (by linarith)) hαε.le
  have hden_le : (1 + r) ^ ((1 - δ) * αε) ≤ 2 ^ αε * (1 + R / 2) ^ αε :=
    hpow2.trans hpow1
  have hfrac : 1 / (1 + R / 2) ^ αε ≤ 2 ^ αε / (1 + r) ^ ((1 - δ) * αε) := by
    rw [div_le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)
      (Real.rpow_pos_of_pos h1r_pos _)]
    linarith
  have hkc_nn : 0 ≤ κ * cEpsilon ε := mul_nonneg hreg.kappa_pos.le (cEpsilon_pos hε0).le
  calc tailDecay (Γ := Γ) F (R / 2)
      ≤ κ * cEpsilon ε / (1 + R / 2) ^ αε := hG
    _ = κ * cEpsilon ε * (1 / (1 + R / 2) ^ αε) := by ring
    _ ≤ κ * cEpsilon ε * (2 ^ αε / (1 + r) ^ ((1 - δ) * αε)) :=
        mul_le_mul_of_nonneg_left hfrac hkc_nn
    _ = κ * cEpsilon ε * 2 ^ αε / (1 + r) ^ ((1 - δ) * αε) := by ring

private lemma subGen_restrictInteraction {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (P : Finset Γ → Prop) [DecidablePred P]
    (s : Finset (Finset Γ)) :
    subGen (restrictInteraction ℒ P) Λ s = subGen ℒ Λ (s.filter P) := by
  rw [subGen_def, subGen_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Z _ ↦ ?_
  by_cases hP : P Z <;> split_ifs with hZ
  · simp [hP]
  · rfl
  · simp [hP, extendMap_zero]
  · rfl

lemma qdsApproxSemigroup_restrictInteraction {Γ : Type*} [MetricSpace Γ] [DecidableEq Γ]
    {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (P : Finset Γ → Prop) [DecidablePred P]
    (R t : ℝ) :
    qdsApproxSemigroup (restrictInteraction ℒ P) Λ R t =
      qdsSubSemigroup ℒ Λ ((Λ.powerset.filter fun Z ↦ setDiam Z ≤ R).filter P) t := by
  rw [qdsApproxSemigroup_def, qdsSubSemigroup_def, qdsSubSemigroup_def,
    subGen_restrictInteraction]

private def evalCBLocal' {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] {Λ : Finset Γ} (M : LocalAlg S Λ) :
    CompletelyBoundedMap ℂ (LocalAlg S Λ) (LocalAlg S Λ) →L[ℂ] LocalAlg S Λ :=
  LinearMap.mkContinuous
    { toFun := fun Φ ↦ Φ M
      map_add' := fun Φ Ψ ↦ CompletelyBoundedMap.add_apply Φ Ψ M
      map_smul' := fun c Φ ↦ CompletelyBoundedMap.smul_apply c Φ M }
    ‖M‖
    (fun Φ ↦ by
      change ‖Φ.toContinuousLinearMap M‖ ≤ ‖M‖ * ‖Φ‖
      calc ‖Φ.toContinuousLinearMap M‖
          ≤ ‖Φ.toContinuousLinearMap‖ * ‖M‖ := Φ.toContinuousLinearMap.le_opNorm M
        _ ≤ ‖Φ‖ * ‖M‖ :=
          mul_le_mul_of_nonneg_right (CompletelyBoundedMap.norm_coe_le_norm Φ) (norm_nonneg M)
        _ = ‖M‖ * ‖Φ‖ := mul_comm _ _)

private def cbToCLM'' {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] {Λ : Finset Γ} :
    CompletelyBoundedMap ℂ (LocalAlg S Λ) (LocalAlg S Λ) →L[ℂ]
      (LocalAlg S Λ →L[ℂ] LocalAlg S Λ) :=
  LinearMap.mkContinuous
    { toFun := fun Φ ↦ Φ.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
    1
    (fun Φ ↦ by simpa using CompletelyBoundedMap.norm_coe_le_norm Φ)

lemma continuous_subSemigroup_duhamel {Γ : Type*} [DecidableEq Γ] {S : Γ → Type*}
    [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    (ℒ : DissipativeInteraction S) (Λ : Finset Γ) (s₁ s₂ : Finset (Finset Γ))
    (t : ℝ) (M : LocalAlg S Λ) :
    Continuous fun u : ℝ ↦
      qdsSubSemigroup ℒ Λ s₁ (t - u)
        ((subGen ℒ Λ s₁ - subGen ℒ Λ s₂) (qdsSubSemigroup ℒ Λ s₂ u M)) := by
  let g : ℝ → LocalAlg S Λ := fun u ↦
    (subGen ℒ Λ s₁ - subGen ℒ Λ s₂) (qdsSubSemigroup ℒ Λ s₂ u M)
  have hg : Continuous g :=
    (subGen ℒ Λ s₁ - subGen ℒ Λ s₂).toContinuousLinearMap.continuous.comp
      ((evalCBLocal' M).continuous.comp (continuous_qdsSubSemigroup ℒ Λ s₂))
  have hF_op : Continuous fun u : ℝ ↦
      (qdsSubSemigroup ℒ Λ s₁ (t - u)).toContinuousLinearMap :=
    (cbToCLM'' (S := S) (Λ := Λ)).continuous.comp
      ((continuous_qdsSubSemigroup ℒ Λ s₁).comp (continuous_const.sub continuous_id))
  exact hF_op.clm_apply hg

lemma continuous_expTail_mul_const (v k : ℝ) : Continuous fun s : ℝ ↦ expTail (v * s) k := by
  have hpoly : ∀ r : ℕ, Continuous
      fun s : ℝ ↦ ∑ n ∈ Finset.range r, (v * s) ^ n / (n.factorial : ℝ) := fun r ↦ by
    induction r with
    | zero => simp [continuous_const]
    | succ r ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (((continuous_const.mul continuous_id).pow _).div_const _)
  have heq : (fun s : ℝ ↦ expTail (v * s) k) = fun s ↦
      Real.exp (v * s) - ∑ n ∈ Finset.range (Nat.ceil k), (v * s) ^ n / (n.factorial : ℝ) :=
    funext fun s ↦ expTail_eq_exp_sub_sum (v * s) k
  rw [heq]
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub (hpoly _)

private lemma L_eq_zero_of_fNormInteraction_eq_zero' {Γ : Type*} [MetricSpace Γ] [Countable Γ]
    [DecidableEq Γ] {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F) {ℒ : DissipativeInteraction S}
    (hfin : HasFiniteFNorm ℒ F) (hzero : fNormInteraction ℒ F = 0) (Z : Finset Γ) :
    ℒ.L Z = 0 := by
  by_cases hZ : Z.Nonempty
  · obtain ⟨x, hx⟩ := hZ
    have hle : ‖ℒ.L Z‖ ≤ fNormInteraction ℒ F * F (dist x x) := by
      simpa using sum_pair_le_fNormInteraction hF hfin x x {Z} (by simp [hx])
    rw [hzero, zero_mul] at hle
    exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hZ]
    exact ℒ.L_empty

lemma qdsSemigroup_eq_id_of_fNormInteraction_eq_zero {Γ : Type*} [MetricSpace Γ]
    [Countable Γ] [DecidableEq Γ] {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    {F : ℝ → ℝ} (hF : IsFFunction (Γ := Γ) F) {ℒ : DissipativeInteraction S}
    (hfin : HasFiniteFNorm ℒ F) (hzero : fNormInteraction ℒ F = 0)
    (Λ : Finset Γ) (t : ℝ) :
    qdsSemigroup ℒ Λ t = 1 := by
  have hLall := L_eq_zero_of_fNormInteraction_eq_zero' hF hfin hzero
  have hgen0 : subGen ℒ Λ Λ.powerset = 0 := by
    rw [subGen_def]
    refine Finset.sum_eq_zero fun Z _ ↦ ?_
    split_ifs <;> simp [hLall Z]
  rw [qdsSemigroup_def, qdsSubSemigroup_def, hgen0, smul_zero, NormedSpace.exp_zero]

private lemma middle_approx_diff_le {Γ : Type*} [MetricSpace Γ] [Countable Γ] [DecidableEq Γ]
    {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]
    {κ ν α ε : ℝ} (hreg : IsNuRegular Γ κ ν)
    (hε0 : 0 < ε) (hε1 : ε < α - 2 * ν - 1)
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ (powerLawF α))
    (hLpos : 0 < fNormInteraction ℒ (powerLawF α))
    {X Λ : Finset Γ} (hX : X ⊆ Λ) (hXne : X.Nonempty) (A : LocalAlg S X)
    {t r R : ℝ} (ht0 : 0 ≤ t) (hr1 : 1 ≤ r) (hR_pos : 0 < R) (hRr : R ≤ r)
    (hexp : Real.exp 1 *
        (fNormInteraction ℒ (powerLawF α) * convConst (Γ := Γ) (powerLawF α)) * t ≤
      r / R) :
    let F : ℝ → ℝ := powerLawF α
    let αε : ℝ := α - ν - 1 - ε
    let CF : ℝ := convConst (Γ := Γ) F
    let Xr : Finset Γ := localInflation Λ X r
    ‖qdsApproxSemigroup ℒ Λ R t (localInclusion hX A) -
        localInclusion localInflation_subset
          (qdsApproxSemigroup ℒ Xr R t
            (localInclusion (subset_localInflation hX (by linarith)) A))‖ ≤
      κ * cEpsilon ε / CF * Real.exp 1 * (CF + fNorm (Γ := Γ) F) *
        ‖A‖ * (X.card : ℝ) * fNormInteraction ℒ F * (t / (1 + r) ^ αε) := by
  intro F αε CF Xr
  obtain ⟨x₀, hx₀⟩ := hXne
  have hXne' : X.Nonempty := ⟨x₀, hx₀⟩
  have : Nonempty Γ := ⟨x₀⟩
  have hF : IsFFunction (Γ := Γ) F :=
    isFFunction_powerLaw_of_isNuRegular hreg (by linarith [hreg.nu_pos, hε0, hε1])
  have hCF_pos : 0 < CF := convConst_pos hF
  have hr_nn : 0 ≤ r := by linarith
  have hr_pos : 0 < r := by linarith
  have hXr : Xr ⊆ Λ := localInflation_subset
  have hXXr : X ⊆ Xr := subset_localInflation hX hr_nn
  let v : ℝ := fNormInteraction ℒ F * CF
  have hv_pos : 0 < v := mul_pos hLpos hCF_pos
  let s₁R : Finset (Finset Γ) := Λ.powerset.filter fun Z ↦ setDiam Z ≤ R
  let s₂R : Finset (Finset Γ) := Xr.powerset.filter fun Z ↦ setDiam Z ≤ R
  have hs_sub : s₂R ⊆ s₁R := by
    intro Z hZ
    rcases Finset.mem_filter.mp hZ with ⟨hZXr, hdiam⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hZXr).trans hXr), hdiam⟩
  have hloc_eq :
      localInclusion hXr (qdsApproxSemigroup ℒ Xr R t (localInclusion hXXr A)) =
        qdsSubSemigroup ℒ Λ s₂R t (localInclusion hX A) := by
    rw [← qdsSubSemigroup_powerset_filter_localInclusion ℒ hXr R t (localInclusion hXXr A),
      localInclusion_trans]
  let ℒ' := restrictInteraction ℒ (fun Z ↦ Z ⊆ Xr)
  have hfin' : HasFiniteFNorm ℒ' F := hfin.restrict _
  have hfNorm' : fNormInteraction ℒ' F ≤ fNormInteraction ℒ F :=
    fNormInteraction_restrict_le hfin _
  have hfilter' : s₁R.filter (fun Z ↦ Z ⊆ Xr) = s₂R := by
    ext Z
    simp only [Finset.mem_filter, Finset.mem_powerset, s₁R, s₂R]
    exact ⟨fun ⟨⟨_, hdiam⟩, hZXr⟩ ↦ ⟨hZXr, hdiam⟩,
      fun ⟨hZXr, hdiam⟩ ↦ ⟨⟨hZXr.trans hXr, hdiam⟩, hZXr⟩⟩
  have hT'_eq : ∀ u : ℝ, qdsSubSemigroup ℒ Λ s₂R u = qdsApproxSemigroup ℒ' Λ R u := fun u ↦ by
    rw [qdsApproxSemigroup_restrictInteraction, hfilter']
  let k₀ : ℝ := r / R - 1
  have hk₀_nn : 0 ≤ k₀ := by
    dsimp [k₀]
    have h1rR : 1 ≤ r / R := (one_le_div hR_pos).mpr hRr
    linarith
  let cF : ℝ := ‖A‖ / CF *
    (fNormInteraction ℒ F * (CF + fNorm (Γ := Γ) F) *
      ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y))
  have hpointwise : ∀ u ∈ Set.Icc (0 : ℝ) t,
      ‖qdsSubSemigroup ℒ Λ s₁R (t - u)
          ((subGen ℒ Λ s₁R - subGen ℒ Λ s₂R)
            (qdsSubSemigroup ℒ Λ s₂R u (localInclusion hX A)))‖ ≤
        cF * expTail (v * u) k₀ := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have htu : 0 ≤ t - u := sub_nonneg.mpr hu.2
    let M_u := qdsSubSemigroup ℒ Λ s₂R u (localInclusion hX A)
    have hM' : M_u = qdsApproxSemigroup ℒ' Λ R u (localInclusion hX A) := by
      dsimp [M_u]; rw [hT'_eq u]
    have hdiff_sub : s₁R \ s₂R ⊆ Λ.powerset := fun Z hZ ↦
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hZ).1).1
    have hdiff_prop : ∀ Z ∈ s₁R \ s₂R, Disjoint Z X ∧ ¬ Z ⊆ Xr := fun Z hZ ↦ by
      rcases Finset.mem_sdiff.mp hZ with ⟨hZ1, hZ2⟩
      rcases Finset.mem_filter.mp hZ1 with ⟨hZpow, hdiam⟩
      have hZΛ : Z ⊆ Λ := Finset.mem_powerset.mp hZpow
      have hZnot : ¬ Z ⊆ Xr := fun hsub ↦
        hZ2 (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hdiam⟩)
      refine ⟨?_, hZnot⟩
      rw [Finset.disjoint_left]
      intro x hxZ hxX
      obtain ⟨z₀, hz₀Z, hz₀not⟩ := Finset.not_subset.mp hZnot
      have hgt : r < dist z₀ x := by
        by_contra! hle
        exact hz₀not (mem_localInflation.mpr ⟨hZΛ hz₀Z, x, hxX, hle⟩)
      have hle : dist z₀ x ≤ r := (dist_le_setDiam hz₀Z hxZ).trans (hdiam.trans hRr)
      linarith
    have hterm : ∀ Z ∈ s₁R \ s₂R,
        (if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0) ≤
          (‖A‖ / CF * expTail (v * u) k₀) * (‖ℒ.L Z‖ * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z)) := by
      intro Z hZ
      rcases Finset.mem_sdiff.mp hZ with ⟨hZ1, _⟩
      rcases Finset.mem_filter.mp hZ1 with ⟨hZpow, hdiam⟩
      have hZΛ : Z ⊆ Λ := Finset.mem_powerset.mp hZpow
      simp only [hZΛ, ↓reduceDIte]
      obtain ⟨hdisjZX, hZnot⟩ := hdiff_prop Z hZ
      have hr_lt : r - R < setDist X Z :=
        setDist_localInflation_ge_of_diam hZΛ hXne' hZnot hdiam
      have hk_le : k₀ ≤ setDist X Z / R := by
        have hlt : k₀ < setDist X Z / R := by
          have : k₀ = (r - R) / R := by dsimp [k₀]; rw [sub_div, div_self hR_pos.ne']
          rw [this]
          exact div_lt_div_of_pos_right hr_lt hR_pos
        exact hlt.le
      have hv' : fNormInteraction ℒ' F * CF * u ≤ v * u :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfNorm' hCF_pos.le) hu0
      have hv'_nn : 0 ≤ fNormInteraction ℒ' F * CF * u :=
        mul_nonneg (mul_nonneg (fNormInteraction_nonneg ℒ' F) hCF_pos.le) hu0
      have htail : expTail (fNormInteraction ℒ' F * CF * u) (setDist X Z / R) ≤
          expTail (v * u) k₀ :=
        (expTail_antitone_right hv'_nn hk_le).trans (expTail_mono_left hv'_nn hv')
      rw [hM']
      have happ := thm_appLRB hF hfin' hdisjZX.symm hX hZΛ A (ℒ.L Z) (ℒ.isCBZero Z) hu0 hR_pos
      have hsum_nn : 0 ≤ ∑ x ∈ X, ∑ z ∈ Z, F (dist x z) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le
      calc ‖extendMap hZΛ (ℒ.L Z) (qdsApproxSemigroup ℒ' Λ R u (localInclusion hX A))‖
          ≤ ‖ℒ.L Z‖ * ‖A‖ / CF *
              expTail (fNormInteraction ℒ' F * CF * u) (setDist X Z / R) *
              ∑ x ∈ X, ∑ z ∈ Z, F (dist x z) := happ
        _ ≤ ‖ℒ.L Z‖ * ‖A‖ / CF * expTail (v * u) k₀ * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left htail
                (div_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg A)) hCF_pos.le))
              hsum_nn
        _ = (‖A‖ / CF * expTail (v * u) k₀) * (‖ℒ.L Z‖ * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z)) := by
            ring
    have hfac_nn : 0 ≤ ‖A‖ / CF * expTail (v * u) k₀ :=
      mul_nonneg (div_nonneg (norm_nonneg A) hCF_pos.le)
        (expTail_nonneg (mul_nonneg hv_pos.le hu0) _)
    calc ‖qdsSubSemigroup ℒ Λ s₁R (t - u) ((subGen ℒ Λ s₁R - subGen ℒ Λ s₂R) M_u)‖
        ≤ ‖(subGen ℒ Λ s₁R - subGen ℒ Λ s₂R) M_u‖ :=
          norm_qdsSubSemigroup_apply_le ℒ Λ s₁R htu _
      _ ≤ ∑ Z ∈ s₁R \ s₂R, if hZ : Z ⊆ Λ then ‖extendMap hZ (ℒ.L Z) M_u‖ else 0 :=
          norm_subGen_diff_apply_le ℒ hs_sub M_u
      _ ≤ ∑ Z ∈ s₁R \ s₂R,
            (‖A‖ / CF * expTail (v * u) k₀) * (‖ℒ.L Z‖ * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z)) :=
          Finset.sum_le_sum hterm
      _ = (‖A‖ / CF * expTail (v * u) k₀) *
            ∑ x ∈ X, ∑ Z ∈ s₁R \ s₂R, ‖ℒ.L Z‖ * ∑ z ∈ Z, F (dist x z) := by
          rw [← Finset.mul_sum]
          congr 1
          calc ∑ Z ∈ s₁R \ s₂R, ‖ℒ.L Z‖ * ∑ x ∈ X, ∑ z ∈ Z, F (dist x z)
              = ∑ Z ∈ s₁R \ s₂R, ∑ x ∈ X, ‖ℒ.L Z‖ * ∑ z ∈ Z, F (dist x z) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
            _ = ∑ x ∈ X, ∑ Z ∈ s₁R \ s₂R, ‖ℒ.L Z‖ * ∑ z ∈ Z, F (dist x z) := Finset.sum_comm
      _ ≤ (‖A‖ / CF * expTail (v * u) k₀) *
            ∑ x ∈ X, fNormInteraction ℒ F * (CF + fNorm (Γ := Γ) F) *
              ∑ y ∈ Λ \ Xr, F (dist x y) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x _ ↦ lem_NOS_general hF hfin hdiff_sub hdiff_prop)
            hfac_nn
      _ = cF * expTail (v * u) k₀ := by
          rw [← Finset.mul_sum]; dsimp [cF]; ring
  have hint_norm : IntervalIntegrable
      (fun u ↦ ‖qdsSubSemigroup ℒ Λ s₁R (t - u)
        ((subGen ℒ Λ s₁R - subGen ℒ Λ s₂R)
          (qdsSubSemigroup ℒ Λ s₂R u (localInclusion hX A)))‖) volume 0 t :=
    (continuous_subSemigroup_duhamel ℒ Λ s₁R s₂R t
      (localInclusion hX A)).norm.intervalIntegrable 0 t
  have hint_b : IntervalIntegrable (fun u : ℝ ↦ cF * expTail (v * u) k₀) volume 0 t :=
    (continuous_const.mul (continuous_expTail_mul_const v k₀)).intervalIntegrable 0 t
  have hcF_nn : 0 ≤ cF := by
    dsimp [cF]
    have hfn : 0 ≤ fNorm (Γ := Γ) F := fNorm_nonneg hF
    have hsum : 0 ≤ ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y) :=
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
  have hsum_tail : ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y) ≤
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
  rw [hloc_eq, qdsApproxSemigroup_def,
    qdsSubSemigroup_sub_eq_integral ℒ Λ s₁R s₂R t (localInclusion hX A)]
  calc ‖∫ u in (0 : ℝ)..t,
          qdsSubSemigroup ℒ Λ s₁R (t - u)
            ((subGen ℒ Λ s₁R - subGen ℒ Λ s₂R)
              (qdsSubSemigroup ℒ Λ s₂R u (localInclusion hX A)))‖
      ≤ ∫ u in (0 : ℝ)..t,
          ‖qdsSubSemigroup ℒ Λ s₁R (t - u)
            ((subGen ℒ Λ s₁R - subGen ℒ Λ s₂R)
              (qdsSubSemigroup ℒ Λ s₂R u (localInclusion hX A)))‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht0
    _ ≤ ∫ u in (0 : ℝ)..t, cF * expTail (v * u) k₀ :=
        intervalIntegral.integral_mono_on ht0 hint_norm hint_b hpointwise
    _ = cF * v⁻¹ * expTail (v * t) (r / R) := hint_eq
    _ ≤ cF * v⁻¹ * (v * t * Real.exp 1) :=
        mul_le_mul_of_nonneg_left hE (mul_nonneg hcF_nn (inv_nonneg.mpr hv_pos.le))
    _ = ‖A‖ / CF * fNormInteraction ℒ F * (CF + fNorm (Γ := Γ) F) * Real.exp 1 * t *
          ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y) := by
        dsimp [cF]; field_simp [hv_pos.ne']
    _ ≤ ‖A‖ / CF * fNormInteraction ℒ F * (CF + fNorm (Γ := Γ) F) * Real.exp 1 * t *
          (κ * cEpsilon ε * (X.card : ℝ) / (1 + r) ^ αε) := by
        have hnn : 0 ≤ ‖A‖ / CF * fNormInteraction ℒ F * (CF + fNorm (Γ := Γ) F) *
            Real.exp 1 * t := by
          have hfn := fNorm_nonneg hF
          positivity
        exact mul_le_mul_of_nonneg_left hsum_tail hnn
    _ = κ * cEpsilon ε / CF * Real.exp 1 * (CF + fNorm (Γ := Γ) F) *
          ‖A‖ * (X.card : ℝ) * fNormInteraction ℒ F * (t / (1 + r) ^ αε) := by
        ring

end Helpers

/-! ### 2. `thm:sl_app_poly_dec`: Polynomial-decay strictly local approximation -/

section StrictlyLocalPoly

variable {Γ : Type*} [MetricSpace Γ] [Countable Γ] [DecidableEq Γ]
  {S : Γ → Type*} [∀ x, Fintype (S x)] [∀ x, DecidableEq (S x)]

/-- **Theorem (`thm:sl_app_poly_dec`, `(836)`)** with the explicit constant `slPolyConst` from proof
display `(880)`: for a `ν`-regular metric space `(Γ, d)`, power-law decay `F(x) = (1 + x)^(-α)`
with `α > 2ν + 1`, `0 < ε < α - 2ν - 1`, `α_ε = α - ν - 1 - ε`, and `0 < δ < 1` satisfying
`(1 - δ) α_ε > ν`, any dissipative interaction `ℒ` with finite `F`-norm satisfies
`‖T_t^Λ(A) - T_t^{X(r)}(A)‖ ≤ slPolyConst Γ κ ν α ε δ * ‖A‖ * |X| * ‖ℒ‖_F *`
`t / (1 + r)^((1-δ)α_ε - ν)` for all `r ≥ 1` and `0 ≤ e v t ≤ r^δ`. -/
theorem thm_sl_app_poly_dec_explicit {κ ν α ε δ : ℝ} (hreg : IsNuRegular Γ κ ν)
    (_hα : 2 * ν + 1 < α) (hε0 : 0 < ε) (hε1 : ε < α - 2 * ν - 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (_hδα : ν < (1 - δ) * (α - ν - 1 - ε))
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ (powerLawF α))
    {X Λ : Finset Γ} (hX : X ⊆ Λ) (A : LocalAlg S X) {t r : ℝ}
    (hr1 : 1 ≤ r) (ht0 : 0 ≤ t)
    (ht : Real.exp 1 *
        (fNormInteraction ℒ (powerLawF α) * convConst (Γ := Γ) (powerLawF α)) * t ≤
      r ^ δ) :
    let F : ℝ → ℝ := powerLawF α
    let αε : ℝ := α - ν - 1 - ε
    let C : ℝ := slPolyConst Γ κ ν α ε δ
    ‖qdsSemigroup ℒ Λ t (localInclusion hX A) -
        localInclusion localInflation_subset
          (qdsSemigroup ℒ (localInflation Λ X r) t
            (localInclusion (subset_localInflation hX (by linarith)) A))‖ ≤
      C * ‖A‖ * (X.card : ℝ) * fNormInteraction ℒ F *
        (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
  intro F αε C
  have hr_nn : 0 ≤ r := by linarith
  by_cases hXne : X.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty] at hXne; subst hXne
    have hA := localAlg_empty_eq_smul_one A
    have hinc1 : localInclusion hX A = (A default default) • (1 : LocalAlg S Λ) := by
      have : localInclusion hX A =
          localInclusion hX ((A default default) • (1 : LocalAlg S ∅)) :=
        congrArg (localInclusion hX) hA
      simpa [map_smul, map_one] using this
    have hinc2 : localInclusion (subset_localInflation hX hr_nn) A =
        (A default default) • (1 : LocalAlg S (localInflation Λ ∅ r)) := by
      have : localInclusion (subset_localInflation hX hr_nn) A =
          localInclusion (subset_localInflation hX hr_nn)
            ((A default default) • (1 : LocalAlg S ∅)) :=
        congrArg (localInclusion (subset_localInflation hX hr_nn)) hA
      simpa [map_smul, map_one] using this
    rw [hinc1, hinc2, map_smul, qdsSemigroup_def, qdsSubSemigroup_one,
      map_smul, qdsSemigroup_def, qdsSubSemigroup_one, map_smul, map_one, sub_self, norm_zero]
    simp
  obtain ⟨x₀, hx₀⟩ := hXne
  have hXne' : X.Nonempty := ⟨x₀, hx₀⟩
  have : Nonempty Γ := ⟨x₀⟩
  have hF : IsFFunction (Γ := Γ) F :=
    isFFunction_powerLaw_of_isNuRegular hreg (by linarith [hreg.nu_pos, hε0, hε1])
  have hCF_pos : 0 < convConst (Γ := Γ) F := convConst_pos hF
  have hcε_pos : 0 < cEpsilon ε := cEpsilon_pos hε0
  have hfn_nn : 0 ≤ fNorm (Γ := Γ) F := fNorm_nonneg hF
  have hαε : 0 < αε := by dsimp [αε]; linarith [hreg.nu_pos, hε1]
  have h1r_pos : 0 < 1 + r := by linarith
  have h1r_ge1 : 1 ≤ 1 + r := by linarith
  rcases eq_or_lt_of_le (fNormInteraction_nonneg ℒ F) with hL0 | hLpos
  · have hT1 := qdsSemigroup_eq_id_of_fNormInteraction_eq_zero hF hfin hL0.symm Λ t
    have hT2 := qdsSemigroup_eq_id_of_fNormInteraction_eq_zero hF hfin hL0.symm
      (localInflation Λ X r) t
    rw [hT1, hT2, CompletelyBoundedMap.one_apply, CompletelyBoundedMap.one_apply,
      localInclusion_trans, sub_self, norm_zero, ← hL0]
    simp
  let CF : ℝ := convConst (Γ := Γ) F
  let v : ℝ := fNormInteraction ℒ F * CF
  let R : ℝ := r ^ (1 - δ)
  let Xr : Finset Γ := localInflation Λ X r
  have hXr : Xr ⊆ Λ := localInflation_subset
  have hXXr : X ⊆ Xr := subset_localInflation hX hr_nn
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
  have hcard : (Xr.card : ℝ) ≤ (X.card : ℝ) * κ * (1 + r) ^ ν :=
    card_localInflation_le_of_isNuRegular hreg Λ X hr_nn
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
  have hE2 : expTail (v * t) (1 + r / R) / (v * CF) ≤ t / CF := by
    have hE1 : expTail (v * t) (1 + r / R) ≤ v * t := by
      calc expTail (v * t) (1 + r / R)
          ≤ Real.exp (-r / R) * v * t * Real.exp (Real.exp 1 * v * t) :=
            expTail_one_add_le hr_nn hv_pos.le ht0 hR_pos
        _ = v * t * (Real.exp (-r / R) * Real.exp (Real.exp 1 * v * t)) := by ring
        _ ≤ v * t * 1 := mul_le_mul_of_nonneg_left hexp_le_one (mul_nonneg hv_pos.le ht0)
        _ = v * t := mul_one _
    calc expTail (v * t) (1 + r / R) / (v * CF)
        ≤ (v * t) / (v * CF) := div_le_div_of_nonneg_right hE1 (mul_nonneg hv_pos.le hCF_pos.le)
      _ = t / CF := by field_simp [hv_pos.ne', hCF_pos.ne']
  have hsum_far : ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y) ≤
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
  let M : ℝ := κ * cEpsilon ε / CF * ‖A‖ * (X.card : ℝ) * fNormInteraction ℒ F
  have hκ0 : 0 ≤ κ := hreg.kappa_pos.le
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hterm1 :
      ‖qdsSemigroup ℒ Λ t (localInclusion hX A) -
          qdsApproxSemigroup ℒ Λ R t (localInclusion hX A)‖ ≤
        M * (κ * 2 ^ αε * CF + κ * 2 ^ αε * cEpsilon ε) *
          (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
    have hdyn := thm_dyn_diff hF hfin hX A ht0 hr_nn hR_pos
    have hpart1 :
        ‖A‖ * fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) * (t * (Xr.card : ℝ)) ≤
          M * (κ * 2 ^ αε * CF) * (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
      calc ‖A‖ * fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) * (t * (Xr.card : ℝ))
          ≤ ‖A‖ * fNormInteraction ℒ F *
              (κ * cEpsilon ε * 2 ^ αε / (1 + r) ^ ((1 - δ) * αε)) *
              (t * ((X.card : ℝ) * κ * (1 + r) ^ ν)) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left hG_bd (mul_nonneg (norm_nonneg A) hLpos.le))
              (mul_le_mul_of_nonneg_left hcard ht0)
              (mul_nonneg ht0 (Nat.cast_nonneg _)) (by positivity)
          _ = M * (κ * 2 ^ αε * CF) * (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
              dsimp [M, CF]
              rw [← hpow_add]
              have h1 : (1 + r) ^ ((1 - δ) * αε - ν) ≠ 0 := (Real.rpow_pos_of_pos h1r_pos _).ne'
              have h2 : (1 + r) ^ ν ≠ 0 := (Real.rpow_pos_of_pos h1r_pos _).ne'
              field_simp [hCF_pos.ne', h1, h2]
    have hpart2 :
        ‖A‖ * fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) *
            (expTail (v * t) (1 + r / R) / (v * CF) * ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y)) ≤
          M * (κ * 2 ^ αε * cEpsilon ε) * (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
      have hsum_nn : 0 ≤ ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y) :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ (hF.pos dist_nonneg).le
      have hprod_nn : 0 ≤ expTail (v * t) (1 + r / R) / (v * CF) *
          ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y) :=
        mul_nonneg (div_nonneg (expTail_nonneg (mul_nonneg hv_pos.le ht0) _)
          (mul_nonneg hv_pos.le hCF_pos.le)) hsum_nn
      have hfrac_cmp : t / ((1 + r) ^ ((1 - δ) * αε) * (1 + r) ^ αε) ≤
          t / (1 + r) ^ ((1 - δ) * αε - ν) :=
        div_le_div_of_nonneg_left ht0 (Real.rpow_pos_of_pos h1r_pos _) hpow_exp1
      calc ‖A‖ * fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) *
              (expTail (v * t) (1 + r / R) / (v * CF) * ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y))
          ≤ ‖A‖ * fNormInteraction ℒ F *
              (κ * cEpsilon ε * 2 ^ αε / (1 + r) ^ ((1 - δ) * αε)) *
              ((t / CF) * (κ * cEpsilon ε * (X.card : ℝ) / (1 + r) ^ αε)) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left hG_bd (mul_nonneg (norm_nonneg A) hLpos.le))
              (mul_le_mul hE2 hsum_far hsum_nn (div_nonneg ht0 hCF_pos.le))
              hprod_nn (by positivity)
        _ = M * (κ * 2 ^ αε * cEpsilon ε) *
              (t / ((1 + r) ^ ((1 - δ) * αε) * (1 + r) ^ αε)) := by
            dsimp [M]; ring
        _ ≤ M * (κ * 2 ^ αε * cEpsilon ε) * (t / (1 + r) ^ ((1 - δ) * αε - ν)) :=
            mul_le_mul_of_nonneg_left hfrac_cmp (by positivity)
    calc ‖qdsSemigroup ℒ Λ t (localInclusion hX A) -
            qdsApproxSemigroup ℒ Λ R t (localInclusion hX A)‖
        ≤ ‖A‖ * fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) * (t * (Xr.card : ℝ)) +
            ‖A‖ * fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) *
              (expTail (v * t) (1 + r / R) / (v * CF) * ∑ x ∈ X, ∑ y ∈ Λ \ Xr, F (dist x y)) := by
          simpa only [mul_add] using hdyn
      _ ≤ M * (κ * 2 ^ αε * CF) * (t / (1 + r) ^ ((1 - δ) * αε - ν)) +
            M * (κ * 2 ^ αε * cEpsilon ε) * (t / (1 + r) ^ ((1 - δ) * αε - ν)) :=
          add_le_add hpart1 hpart2
      _ = M * (κ * 2 ^ αε * CF + κ * 2 ^ αε * cEpsilon ε) *
            (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by ring
  have hterm2 :
      ‖qdsApproxSemigroup ℒ Λ R t (localInclusion hX A) -
          localInclusion hXr (qdsApproxSemigroup ℒ Xr R t (localInclusion hXXr A))‖ ≤
        M * (Real.exp 1 * (CF + fNorm (Γ := Γ) F)) *
          (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
    have hmid := middle_approx_diff_le hreg hε0 hε1 hfin hLpos hX hXne' A ht0 hr1 hR_pos hRr
      hexp_le
    have hfrac_cmp : t / (1 + r) ^ αε ≤ t / (1 + r) ^ ((1 - δ) * αε - ν) :=
      div_le_div_of_nonneg_left ht0 (Real.rpow_pos_of_pos h1r_pos _) hpow_exp2
    calc ‖qdsApproxSemigroup ℒ Λ R t (localInclusion hX A) -
            localInclusion hXr (qdsApproxSemigroup ℒ Xr R t (localInclusion hXXr A))‖
        ≤ M * (Real.exp 1 * (CF + fNorm (Γ := Γ) F)) * (t / (1 + r) ^ αε) := by
          simpa only [M, CF, F, αε] using hmid.trans_eq (by ring)
      _ ≤ M * (Real.exp 1 * (CF + fNorm (Γ := Γ) F)) *
            (t / (1 + r) ^ ((1 - δ) * αε - ν)) :=
          mul_le_mul_of_nonneg_left hfrac_cmp (by positivity)
  have hterm3 :
      ‖localInclusion hXr (qdsApproxSemigroup ℒ Xr R t (localInclusion hXXr A)) -
          localInclusion hXr (qdsSemigroup ℒ Xr t (localInclusion hXXr A))‖ ≤
        M * (κ * 2 ^ αε * CF) * (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
    have hdyn := thm_dyn_diff hF hfin hXXr A ht0 hr_nn hR_pos
    have hcard_sub : ((localInflation Xr X r).card : ℝ) ≤ (Xr.card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card localInflation_subset)
    have hfar_empty : Xr \ localInflation Xr X r = ∅ := by
      ext y
      simp only [Finset.mem_sdiff, mem_localInflation, Finset.notMem_empty, iff_false, not_and,
        not_forall, Classical.not_not]
      intro hy
      exact ⟨hy, (mem_localInflation.mp hy).2⟩
    dsimp only at hdyn
    simp only [hfar_empty, Finset.sum_empty, Finset.sum_const_zero, mul_zero, add_zero] at hdyn
    have hinc_le :
        ‖localInclusion hXr (qdsApproxSemigroup ℒ Xr R t (localInclusion hXXr A)) -
            localInclusion hXr (qdsSemigroup ℒ Xr t (localInclusion hXXr A))‖ ≤
          ‖qdsSemigroup ℒ Xr t (localInclusion hXXr A) -
            qdsApproxSemigroup ℒ Xr R t (localInclusion hXXr A)‖ := by
      rw [← map_sub, norm_sub_rev]
      exact norm_localInclusion_le' hXr _
    calc ‖localInclusion hXr (qdsApproxSemigroup ℒ Xr R t (localInclusion hXXr A)) -
            localInclusion hXr (qdsSemigroup ℒ Xr t (localInclusion hXXr A))‖
        ≤ ‖qdsSemigroup ℒ Xr t (localInclusion hXXr A) -
            qdsApproxSemigroup ℒ Xr R t (localInclusion hXXr A)‖ := hinc_le
      _ ≤ ‖A‖ * fNormInteraction ℒ F * tailDecay (Γ := Γ) F (R / 2) *
            (t * ((localInflation Xr X r).card : ℝ)) := hdyn
      _ ≤ ‖A‖ * fNormInteraction ℒ F *
            (κ * cEpsilon ε * 2 ^ αε / (1 + r) ^ ((1 - δ) * αε)) *
            (t * ((X.card : ℝ) * κ * (1 + r) ^ ν)) := by
          refine mul_le_mul
            (mul_le_mul_of_nonneg_left hG_bd (mul_nonneg (norm_nonneg A) hLpos.le))
            (mul_le_mul_of_nonneg_left (hcard_sub.trans hcard) ht0)
            (mul_nonneg ht0 (Nat.cast_nonneg _)) (by positivity)
      _ = M * (κ * 2 ^ αε * CF) * (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
          dsimp [M, CF]
          rw [← hpow_add]
          have h1 : (1 + r) ^ ((1 - δ) * αε - ν) ≠ 0 := (Real.rpow_pos_of_pos h1r_pos _).ne'
          have h2 : (1 + r) ^ ν ≠ 0 := (Real.rpow_pos_of_pos h1r_pos _).ne'
          field_simp [hCF_pos.ne', h1, h2]
  have hpow_cmp : 2 * (2 : ℝ) ^ αε ≤ (2 : ℝ) ^ (2 * αε) * (2 : ℝ) ^ (2 - δ) := by
    rw [← Real.rpow_one_add' (by norm_num : (0 : ℝ) ≤ 2) (by linarith),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hpow_cmp1 : (2 : ℝ) ^ αε ≤ (2 : ℝ) ^ (2 * αε) * (2 : ℝ) ^ (2 - δ) :=
    (le_mul_of_one_le_left (by positivity) (by norm_num)).trans hpow_cmp
  have hcoeff_le :
      (κ * 2 ^ αε * CF + κ * 2 ^ αε * cEpsilon ε) + κ * 2 ^ αε * CF ≤
        κ * 2 ^ (2 * αε) * 2 ^ (2 - δ) * (cEpsilon ε + CF) := by
    have h1 : κ * (2 * (2 : ℝ) ^ αε) * CF ≤ κ * (2 ^ (2 * αε) * 2 ^ (2 - δ)) * CF :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_cmp hκ0) hCF_pos.le
    have h2 : κ * (2 : ℝ) ^ αε * cEpsilon ε ≤
        κ * (2 ^ (2 * αε) * 2 ^ (2 - δ)) * cEpsilon ε :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_cmp1 hκ0) hcε_pos.le
    linarith
  have htri :
      ‖qdsSemigroup ℒ Λ t (localInclusion hX A) -
          localInclusion hXr (qdsSemigroup ℒ Xr t (localInclusion hXXr A))‖ ≤
        ‖qdsSemigroup ℒ Λ t (localInclusion hX A) -
            qdsApproxSemigroup ℒ Λ R t (localInclusion hX A)‖ +
          ‖qdsApproxSemigroup ℒ Λ R t (localInclusion hX A) -
              localInclusion hXr (qdsApproxSemigroup ℒ Xr R t (localInclusion hXXr A))‖ +
          ‖localInclusion hXr (qdsApproxSemigroup ℒ Xr R t (localInclusion hXXr A)) -
              localInclusion hXr (qdsSemigroup ℒ Xr t (localInclusion hXXr A))‖ := by
    have hsplit :
        qdsSemigroup ℒ Λ t (localInclusion hX A) -
            localInclusion hXr (qdsSemigroup ℒ Xr t (localInclusion hXXr A)) =
          (qdsSemigroup ℒ Λ t (localInclusion hX A) -
              qdsApproxSemigroup ℒ Λ R t (localInclusion hX A)) +
            (qdsApproxSemigroup ℒ Λ R t (localInclusion hX A) -
                localInclusion hXr (qdsApproxSemigroup ℒ Xr R t (localInclusion hXXr A))) +
            (localInclusion hXr (qdsApproxSemigroup ℒ Xr R t (localInclusion hXXr A)) -
                localInclusion hXr (qdsSemigroup ℒ Xr t (localInclusion hXXr A))) := by abel
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hfrac_nn : 0 ≤ t / (1 + r) ^ ((1 - δ) * αε - ν) :=
    div_nonneg ht0 (Real.rpow_nonneg h1r_pos.le _)
  calc ‖qdsSemigroup ℒ Λ t (localInclusion hX A) -
          localInclusion hXr (qdsSemigroup ℒ Xr t (localInclusion hXXr A))‖
      ≤ M * (κ * 2 ^ αε * CF + κ * 2 ^ αε * cEpsilon ε) *
            (t / (1 + r) ^ ((1 - δ) * αε - ν)) +
          M * (Real.exp 1 * (CF + fNorm (Γ := Γ) F)) *
            (t / (1 + r) ^ ((1 - δ) * αε - ν)) +
          M * (κ * 2 ^ αε * CF) * (t / (1 + r) ^ ((1 - δ) * αε - ν)) :=
        htri.trans (add_le_add (add_le_add hterm1 hterm2) hterm3)
    _ = M * (((κ * 2 ^ αε * CF + κ * 2 ^ αε * cEpsilon ε) + κ * 2 ^ αε * CF) +
          Real.exp 1 * (CF + fNorm (Γ := Γ) F)) * (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by ring
    _ ≤ M * (κ * 2 ^ (2 * αε) * 2 ^ (2 - δ) * (cEpsilon ε + CF) +
          Real.exp 1 * (CF + fNorm (Γ := Γ) F)) * (t / (1 + r) ^ ((1 - δ) * αε - ν)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add hcoeff_le le_rfl) hM_nn) hfrac_nn
    _ = C * ‖A‖ * (X.card : ℝ) * fNormInteraction ℒ F *
          (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
        dsimp [C, M]; rw [slPolyConst_def]; ring

/-- **Theorem (`thm:sl_app_poly_dec`, `(836)`)**: existential constant `C > 0` for the
polynomial-decay strictly local approximation. -/
theorem thm_sl_app_poly_dec {κ ν α ε δ : ℝ} (hreg : IsNuRegular Γ κ ν)
    (hα : 2 * ν + 1 < α) (hε0 : 0 < ε) (hε1 : ε < α - 2 * ν - 1)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hδα : ν < (1 - δ) * (α - ν - 1 - ε))
    {ℒ : DissipativeInteraction S} (hfin : HasFiniteFNorm ℒ (powerLawF α)) :
    let F : ℝ → ℝ := powerLawF α
    let αε : ℝ := α - ν - 1 - ε
    ∃ C : ℝ, 0 < C ∧
      ∀ {X Λ : Finset Γ} (hX : X ⊆ Λ) (A : LocalAlg S X) {t r : ℝ} (hr1 : 1 ≤ r),
        0 ≤ t →
        Real.exp 1 * (fNormInteraction ℒ F * convConst (Γ := Γ) F) * t ≤ r ^ δ →
        ‖qdsSemigroup ℒ Λ t (localInclusion hX A) -
            localInclusion localInflation_subset
              (qdsSemigroup ℒ (localInflation Λ X r) t
                (localInclusion (subset_localInflation hX (by linarith)) A))‖ ≤
          C * ‖A‖ * (X.card : ℝ) * fNormInteraction ℒ F *
            (t / (1 + r) ^ ((1 - δ) * αε - ν)) := by
  intro F αε
  rcases isEmpty_or_nonempty Γ with hempty | hne
  · refine ⟨1, zero_lt_one, fun {X Λ} hX A {t r} hr1 _ _ ↦ ?_⟩
    have hXe : X = ∅ := Finset.eq_empty_of_isEmpty X
    subst hXe
    have hA := localAlg_empty_eq_smul_one A
    have hr0 : 0 ≤ r := by linarith
    have hinc1 : localInclusion hX A = (A default default) • (1 : LocalAlg S Λ) := by
      have : localInclusion hX A =
          localInclusion hX ((A default default) • (1 : LocalAlg S ∅)) :=
        congrArg (localInclusion hX) hA
      simpa [map_smul, map_one] using this
    have hinc2 : localInclusion (subset_localInflation hX hr0) A =
        (A default default) • (1 : LocalAlg S (localInflation Λ ∅ r)) := by
      have : localInclusion (subset_localInflation hX hr0) A =
          localInclusion (subset_localInflation hX hr0)
            ((A default default) • (1 : LocalAlg S ∅)) :=
        congrArg (localInclusion (subset_localInflation hX hr0)) hA
      simpa [map_smul, map_one] using this
    rw [hinc1, hinc2, map_smul, qdsSemigroup_def, qdsSubSemigroup_one,
      map_smul, qdsSemigroup_def, qdsSubSemigroup_one, map_smul, map_one, sub_self, norm_zero]
    simp
  exact ⟨slPolyConst Γ κ ν α ε δ,
    slPolyConst_pos hreg (by linarith [hreg.nu_pos, hα]) hε0,
    fun {X Λ} hX A {t r} hr1 ht0 ht ↦
      thm_sl_app_poly_dec_explicit hreg hα hε0 hε1 hδ0 hδ1 hδα hfin hX A hr1 ht0 ht⟩

end StrictlyLocalPoly

end Papers.arxiv_2404_17577
