module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Ion Necoara, "Coordinate
   descent methods beyond smoothness and separability", arXiv:2401.04640,
   https://arxiv.org/abs/2401.04640. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_04640.Defs
public import Papers.arxiv_2401_04640.SmoothingExamples
public import Papers.arxiv_2401_04640.NesterovSmoothing
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Section 3: Functional `q`-Growth Inheritance under Smoothing

This module formalizes Section 3 (`sec:qgrowth`) of Chorobura and Necoara, *Coordinate descent
methods beyond smoothness and separability* (`arXiv:2401.04640`), proving that functional
`q`-growth (`HasFunctionalQGrowthOn`, Assumption 2) is inherited by the Moreau envelope, the
forward-backward envelope, and Nesterov's smoothing, yielding Assumption 3 (`HasSmoothQGrowthOn`).

## Main declarations

- `maxBlockLip`, `nesterovLevelSet`, `nesterovGrowthSet`, `moreauQGrowthConst`, `fbQGrowthConst`:
  maximum block Lipschitz constant `L_max`, Nesterov level/growth domains (`eq:41`, `eq:42`), and
  explicit inherited growth constants (`eq:45`, `eq:46`).
- `qgrowth_quad_min_two`, `qgrowth_quad_min`: variational lower bounds on
  `(κ / q) ‖u - zBar‖^q + (c / 2) ‖u - x‖^2`.
- `isClosed_erealMinimizers`, `exists_isEuclProj_of_isClosed`: closedness of minimizer sets of
  lower semicontinuous functions and existence of Euclidean projections onto nonempty closed sets.
- `fbEnvelope_eq_min_and_minimizers`: minimum value and minimizer preservation for the
  forward-backward envelope (`eq:31`, `eq:32`).
- `theorem_qgrowth_moreau`, `theorem_qgrowth_fb`: Theorem 1 (`theo:ME&FB`, `eq:35`, `eq:45`,
  `eq:46`).
- `theorem_qgrowth_nesterov`: Theorem 2 (`theo:NS`, `eq:47`, `eq:48`).
- `corollary_qgrowth_moreau`, `corollary_qgrowth_fb`, `corollary_qgrowth_nesterov`: Corollary 1
  (`cor:1`, `eq:40`), packaging Theorems 1 and 2 into `HasSmoothQGrowthOn`.

## Source correspondence

- `Revision1-COAP.tex`, Section 3 (`sec:qgrowth`, lines 552–835).
-/

@[expose] public section

namespace Papers.arxiv_2401_04640

open Filter Set Topology
open scoped NNReal RealInnerProductSpace BigOperators

/-! ### Definitions, block-norm inequalities, and projection helpers -/

section Helpers

variable {n N : ℕ}

/-- Maximum block Lipschitz constant `L_max = max_{i = 1..N} L_i` (`sec:qgrowth`). -/
noncomputable def maxBlockLip [NeZero N] (L : Fin N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty L

lemma le_maxBlockLip [NeZero N] (L : Fin N → ℝ) (i : Fin N) :
    L i ≤ maxBlockLip L :=
  Finset.le_sup' L (Finset.mem_univ i)

lemma maxBlockLip_pos [NeZero N] {L : Fin N → ℝ} (hL : ∀ i, 0 < L i) :
    0 < maxBlockLip L :=
  (hL 0).trans_le (le_maxBlockLip L 0)

lemma maxBlockLip_const [NeZero N] (c : ℝ) :
    maxBlockLip (fun _ : Fin N ↦ c) = c := by
  refine le_antisymm ?_ (le_maxBlockLip (fun _ : Fin N ↦ c) 0)
  exact Finset.sup'_le _ _ fun _ _ ↦ le_rfl

lemma weightedNormSq_one_const (P : BlockPartition n N) (c : ℝ) (x : Euc n) :
    P.weightedNormSq (fun _ ↦ c) 1 x = c * ‖x‖ ^ 2 := by
  rw [P.weightedNormSq_one, P.norm_sq_eq_sum_proj, Finset.mul_sum]

lemma weightedNormSq_one_le_maxBlockLip_mul_norm_sq [NeZero N] (P : BlockPartition n N)
    (L : Fin N → ℝ) (x : Euc n) :
    P.weightedNormSq L 1 x ≤ maxBlockLip L * ‖x‖ ^ 2 :=
  P.weightedNormSq_one_le_mul_norm_sq (le_maxBlockLip L) x

lemma weightedNorm_one_rpow_le [NeZero N] (P : BlockPartition n N) {L : Fin N → ℝ}
    (hL : ∀ i, 0 < L i) {q : ℝ} (hq : 0 ≤ q) (x : Euc n) :
    (P.weightedNorm L 1 x) ^ q ≤ (maxBlockLip L) ^ (q / 2) * ‖x‖ ^ q := by
  have hLmax : 0 < maxBlockLip L := maxBlockLip_pos hL
  have hnorm_le : P.weightedNorm L 1 x ≤ Real.sqrt (maxBlockLip L) * ‖x‖ := by
    have hsq := weightedNormSq_one_le_maxBlockLip_mul_norm_sq P L x
    have h1 : P.weightedNorm L 1 x ≤ Real.sqrt (maxBlockLip L * ‖x‖ ^ 2) :=
      Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_mul hLmax.le, Real.sqrt_sq (norm_nonneg x)] at h1
  calc (P.weightedNorm L 1 x) ^ q
      ≤ (Real.sqrt (maxBlockLip L) * ‖x‖) ^ q :=
        Real.rpow_le_rpow (P.weightedNorm_nonneg L 1 x) hnorm_le hq
    _ = (Real.sqrt (maxBlockLip L)) ^ q * ‖x‖ ^ q :=
        Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg x)
    _ = (maxBlockLip L) ^ (q / 2) * ‖x‖ ^ q := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hLmax.le]
        ring_nf

/-- Extended level set `ℒ_F(x₀, γ) = {x | F(x) ≤ F(x₀) + γ DBar}` for Nesterov's smoothing
(`eq:41`). -/
def nesterovLevelSet (F : Euc n → ℝ) (x₀ : Euc n) (γ DBar : ℝ) : Set (Euc n) :=
  {x | F x ≤ F x₀ + γ * DBar}

/-- Nonconvex growth domain `X̂ = ℒ_{F_γ}(x₀) ∩ {x | F_γ(x) - F^* ≥ γ DBar}` for Nesterov's
smoothing (`eq:42`). -/
def nesterovGrowthSet (Fγ : Euc n → ℝ) (FStar : ℝ) (x₀ : Euc n) (γ DBar : ℝ) : Set (Euc n) :=
  levelSet Fγ x₀ ∩ {x | γ * DBar ≤ Fγ x - FStar}

/-- Inherited `2`-growth constant `κ̂` for the Moreau envelope (`eq:45`). -/
noncomputable def moreauQGrowthConst (κ γ q R : ℝ) : ℝ :=
  if q = 2 then κ * γ / (γ * κ + 1)
  else κ ^ 2 * γ ^ 2 / (κ * γ + R ^ (2 - q)) ^ 2

/-- Inherited `2`-growth constant `κ̂` for the forward-backward envelope (`eq:46`). -/
noncomputable def fbQGrowthConst (κ γ L Lmax q R : ℝ) : ℝ :=
  if q = 2 then κ * (1 - γ * L) / ((γ * κ + 1 - γ * L) * Lmax)
  else κ ^ 2 * γ * (1 - γ * L) / ((κ * γ + R ^ (2 - q) * (1 - γ * L)) ^ 2 * Lmax)

lemma moreauQGrowthConst_pos {κ γ q R : ℝ} (hκ : 0 < κ) (hγ : 0 < γ)
    (hq : q ∈ Set.Icc (1 : ℝ) 2) (hR : q < 2 → 0 < R) :
    0 < moreauQGrowthConst κ γ q R := by
  unfold moreauQGrowthConst
  split_ifs with hq2
  · positivity
  · have hRpos : 0 < R := hR (lt_of_le_of_ne hq.2 hq2)
    have hpow : 0 < R ^ (2 - q) := Real.rpow_pos_of_pos hRpos (2 - q)
    positivity

lemma fbQGrowthConst_pos {κ γ L Lmax q R : ℝ} (hκ : 0 < κ) (hγ : 0 < γ)
    (hγL : γ * L < 1) (hLmax : 0 < Lmax) (hq : q ∈ Set.Icc (1 : ℝ) 2)
    (hR : q < 2 → 0 < R) :
    0 < fbQGrowthConst κ γ L Lmax q R := by
  have h1 : 0 < 1 - γ * L := sub_pos.2 hγL
  unfold fbQGrowthConst
  split_ifs with hq2
  · have hden : 0 < γ * κ + 1 - γ * L := by linarith [mul_pos hγ hκ]
    positivity
  · have hRpos : 0 < R := hR (lt_of_le_of_ne hq.2 hq2)
    have hpow : 0 < R ^ (2 - q) := Real.rpow_pos_of_pos hRpos (2 - q)
    have hden : 0 < κ * γ + R ^ (2 - q) * (1 - γ * L) := by positivity
    positivity

/-- The global minimizer set of a lower semicontinuous extended-real function is closed. -/
theorem isClosed_erealMinimizers {F : Euc n → EReal} (hF_lsc : LowerSemicontinuous F) :
    IsClosed (erealMinimizers F) := by
  have heq : erealMinimizers F = ⋂ z : Euc n, F ⁻¹' Set.Iic (F z) := by
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
    rfl
  rw [heq]
  exact isClosed_iInter fun z ↦ hF_lsc.isClosed_preimage (F z)

/-- Every point of `ℝ^n` admits a Euclidean projection onto any nonempty closed subset. -/
theorem exists_isEuclProj_of_isClosed {C : Set (Euc n)}
    (hC_ne : C.Nonempty) (hC_cl : IsClosed C) (x : Euc n) :
    ∃ xBar, IsEuclProj C x xBar := by
  rcases hC_ne with ⟨y₀, hy₀⟩
  let K : Set (Euc n) := C ∩ Metric.closedBall x ‖x - y₀‖
  have hy₀K : y₀ ∈ K := ⟨hy₀, by simp [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]⟩
  have hK_comp : IsCompact K := (isCompact_closedBall x ‖x - y₀‖).inter_left hC_cl
  have hcont : ContinuousOn (fun y : Euc n ↦ ‖x - y‖) K :=
    (continuous_const.sub continuous_id).norm.continuousOn
  rcases hK_comp.exists_isMinOn ⟨y₀, hy₀K⟩ hcont with ⟨xBar, hxBarK, hmin⟩
  refine ⟨xBar, hxBarK.1, fun y hy ↦ ?_⟩
  by_cases hle : ‖x - y‖ ≤ ‖x - y₀‖
  · exact hmin ⟨hy, by simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hle⟩
  · exact (hmin hy₀K).trans (le_of_not_ge hle)

private lemma lowerSemicontinuous_coe_add {f : Euc n → ℝ} {ψ : Euc n → EReal}
    (hf : Continuous f) (hψ : LowerSemicontinuous ψ) :
    LowerSemicontinuous (fun x ↦ (f x : EReal) + ψ x) :=
  (continuous_coe_real_ereal.comp hf).lowerSemicontinuous.add' hψ fun x ↦
    EReal.continuousAt_add (Or.inl (EReal.coe_ne_top (f x))) (Or.inl (EReal.coe_ne_bot (f x)))

end Helpers

/-! ### Core 1D and Euclidean variational lower bounds -/

section VariationalBounds

variable {n : ℕ}

private lemma sq_div_rpow_le_rpow {R q a : ℝ} (hR : 0 < R) (hq : q ∈ Set.Icc (1 : ℝ) 2)
    (ha0 : 0 ≤ a) (haR : a ≤ R) :
    a ^ 2 / R ^ (2 - q) ≤ a ^ q := by
  have hRpow : 0 < R ^ (2 - q) := Real.rpow_pos_of_pos hR (2 - q)
  rw [div_le_iff₀ hRpow]
  rcases ha0.eq_or_lt with rfl | hapos
  · have hq0 : q ≠ 0 := by linarith [hq.1]
    simp [Real.zero_rpow hq0]
  · have h1 : a ^ (2 - q) ≤ R ^ (2 - q) :=
      Real.rpow_le_rpow ha0 haR (sub_nonneg.2 hq.2)
    have h2 : a ^ q * a ^ (2 - q) = a ^ 2 := by
      rw [← Real.rpow_add hapos]
      norm_num
    calc a ^ 2 = a ^ q * a ^ (2 - q) := h2.symm
      _ ≤ a ^ q * R ^ (2 - q) := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ha0 q)

private lemma quad_sum_ge_harmonic {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (a b : ℝ) :
    (κ * c / (2 * (κ + c))) * (a + b) ^ 2 ≤ (κ / 2) * a ^ 2 + (c / 2) * b ^ 2 := by
  have hsum : 0 < κ + c := add_pos hκ hc
  have hdiff : (κ / 2) * a ^ 2 + (c / 2) * b ^ 2 - (κ * c / (2 * (κ + c))) * (a + b) ^ 2 =
      (κ * a - c * b) ^ 2 / (2 * (κ + c)) := by
    field_simp [hsum.ne']
    ring
  have hnn : 0 ≤ (κ * a - c * b) ^ 2 / (2 * (κ + c)) := by positivity
  linarith

/-- Quadratic (`q = 2`) variational lower bound:
`min_{u ∈ ℝ^n} (κ / 2) ‖u - zBar‖^2 + (c / 2) ‖u - x‖^2 ≥ (κ c / (2 (κ + c))) ‖x - zBar‖^2`. -/
theorem qgrowth_quad_min_two {κ c : ℝ} (hκ : 0 < κ) (hc : 0 < c) (x zBar u : Euc n) :
    (κ * c / (2 * (κ + c))) * ‖x - zBar‖ ^ 2 ≤
      (κ / 2) * ‖u - zBar‖ ^ 2 + (c / 2) * ‖u - x‖ ^ 2 := by
  have htri : ‖x - zBar‖ ≤ ‖u - zBar‖ + ‖u - x‖ := by
    calc ‖x - zBar‖ = ‖(u - zBar) + (x - u)‖ := by congr 1; abel
      _ ≤ ‖u - zBar‖ + ‖x - u‖ := norm_add_le _ _
      _ = ‖u - zBar‖ + ‖u - x‖ := by rw [norm_sub_rev x u]
  have hsq : ‖x - zBar‖ ^ 2 ≤ (‖u - zBar‖ + ‖u - x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  calc (κ * c / (2 * (κ + c))) * ‖x - zBar‖ ^ 2
      ≤ (κ * c / (2 * (κ + c))) * (‖u - zBar‖ + ‖u - x‖) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ (κ / 2) * ‖u - zBar‖ ^ 2 + (c / 2) * ‖u - x‖ ^ 2 :=
        quad_sum_ge_harmonic hκ hc ‖u - zBar‖ ‖u - x‖

/-- General (`q ∈ [1, 2]`) variational lower bound under radius bound `d₀ ≤ R` and
`d₀ ≤ ‖x - zBar‖`:
`(κ / q) ‖u - zBar‖^q + (c / 2) ‖u - x‖^2 ≥ (κ^2 c / (2 (κ + c R^{2-q})^2)) d₀^2`. -/
theorem qgrowth_quad_min {κ c q R d₀ : ℝ} (hκ : 0 < κ) (hc : 0 < c)
    (hq : q ∈ Set.Icc (1 : ℝ) 2) (hR : 0 < R) (hd₀ : 0 ≤ d₀) (hdR : d₀ ≤ R)
    {x zBar : Euc n} (hd_le : d₀ ≤ ‖x - zBar‖) (u : Euc n) :
    (κ ^ 2 * c / (2 * (κ + c * R ^ (2 - q)) ^ 2)) * d₀ ^ 2 ≤
      (κ / q) * ‖u - zBar‖ ^ q + (c / 2) * ‖u - x‖ ^ 2 := by
  have hRpow : 0 < R ^ (2 - q) := Real.rpow_pos_of_pos hR (2 - q)
  have hqpos : 0 < q := by linarith [hq.1]
  let κ' : ℝ := κ / R ^ (2 - q)
  have hκ' : 0 < κ' := div_pos hκ hRpow
  have htri : d₀ ≤ ‖u - zBar‖ + ‖u - x‖ := by
    calc d₀ ≤ ‖x - zBar‖ := hd_le
      _ = ‖(u - zBar) + (x - u)‖ := by congr 1; abel
      _ ≤ ‖u - zBar‖ + ‖x - u‖ := norm_add_le _ _
      _ = ‖u - zBar‖ + ‖u - x‖ := by rw [norm_sub_rev x u]
  have hcoeff_eq : κ' * c / (2 * (κ' + c)) = κ * c / (2 * (κ + c * R ^ (2 - q))) := by
    simp only [κ']
    field_simp [hRpow.ne']
  have hcoeff_le : κ ^ 2 * c / (2 * (κ + c * R ^ (2 - q)) ^ 2) ≤ κ' * c / (2 * (κ' + c)) := by
    rw [hcoeff_eq]
    have hden : 0 < κ + c * R ^ (2 - q) := by positivity
    have hfrac : κ / (κ + c * R ^ (2 - q)) ≤ 1 :=
      (div_le_one hden).2 (by linarith [mul_pos hc hRpow])
    have hmul : (κ / (κ + c * R ^ (2 - q))) * (κ * c / (2 * (κ + c * R ^ (2 - q)))) ≤
        1 * (κ * c / (2 * (κ + c * R ^ (2 - q)))) :=
      mul_le_mul_of_nonneg_right hfrac (by positivity)
    have hrew : (κ / (κ + c * R ^ (2 - q))) * (κ * c / (2 * (κ + c * R ^ (2 - q)))) =
        κ ^ 2 * c / (2 * (κ + c * R ^ (2 - q)) ^ 2) := by
      field_simp [hden.ne']
    linarith
  have hk_div : κ / 2 ≤ κ / q :=
    div_le_div_of_nonneg_left hκ.le hqpos hq.2
  have hsharp : (κ' * c / (2 * (κ' + c))) * d₀ ^ 2 ≤
      (κ / q) * ‖u - zBar‖ ^ q + (c / 2) * ‖u - x‖ ^ 2 := by
    by_cases haR : ‖u - zBar‖ ≤ R
    · have ha_pow : ‖u - zBar‖ ^ 2 / R ^ (2 - q) ≤ ‖u - zBar‖ ^ q :=
        sq_div_rpow_le_rpow hR hq (norm_nonneg _) haR
      have hterm : (κ' / 2) * ‖u - zBar‖ ^ 2 ≤ (κ / q) * ‖u - zBar‖ ^ q := by
        calc (κ' / 2) * ‖u - zBar‖ ^ 2
            = (κ / 2) * (‖u - zBar‖ ^ 2 / R ^ (2 - q)) := by simp only [κ']; ring
          _ ≤ (κ / 2) * ‖u - zBar‖ ^ q := mul_le_mul_of_nonneg_left ha_pow (by positivity)
          _ ≤ (κ / q) * ‖u - zBar‖ ^ q :=
              mul_le_mul_of_nonneg_right hk_div (Real.rpow_nonneg (norm_nonneg _) q)
      have hsq : d₀ ^ 2 ≤ (‖u - zBar‖ + ‖u - x‖) ^ 2 := pow_le_pow_left₀ hd₀ htri 2
      calc (κ' * c / (2 * (κ' + c))) * d₀ ^ 2
          ≤ (κ' * c / (2 * (κ' + c))) * (‖u - zBar‖ + ‖u - x‖) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ ≤ (κ' / 2) * ‖u - zBar‖ ^ 2 + (c / 2) * ‖u - x‖ ^ 2 :=
            quad_sum_ge_harmonic hκ' hc ‖u - zBar‖ ‖u - x‖
        _ ≤ (κ / q) * ‖u - zBar‖ ^ q + (c / 2) * ‖u - x‖ ^ 2 := by linarith
    · have haR' : R < ‖u - zBar‖ := lt_of_not_ge haR
      have ha_pow : d₀ ^ 2 / R ^ (2 - q) ≤ ‖u - zBar‖ ^ q := by
        have h1 : d₀ ^ 2 / R ^ (2 - q) ≤ d₀ ^ q := sq_div_rpow_le_rpow hR hq hd₀ hdR
        have h2 : d₀ ^ q ≤ ‖u - zBar‖ ^ q :=
          Real.rpow_le_rpow hd₀ (hdR.trans haR'.le) hqpos.le
        exact h1.trans h2
      have hratio : κ' * c / (2 * (κ' + c)) ≤ κ' / 2 := by
        have hden' : 0 < κ' + c := add_pos hκ' hc
        have h1 : c / (κ' + c) ≤ 1 := (div_le_one hden').2 (by linarith)
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ κ' / 2)
        have h3 : (κ' / 2) * (c / (κ' + c)) = κ' * c / (2 * (κ' + c)) := by
          field_simp [hden'.ne']
        linarith
      calc (κ' * c / (2 * (κ' + c))) * d₀ ^ 2
          ≤ (κ' / 2) * d₀ ^ 2 := mul_le_mul_of_nonneg_right hratio (sq_nonneg d₀)
        _ = (κ / 2) * (d₀ ^ 2 / R ^ (2 - q)) := by simp only [κ']; ring
        _ ≤ (κ / 2) * ‖u - zBar‖ ^ q := mul_le_mul_of_nonneg_left ha_pow (by positivity)
        _ ≤ (κ / q) * ‖u - zBar‖ ^ q :=
            mul_le_mul_of_nonneg_right hk_div (Real.rpow_nonneg (norm_nonneg _) q)
        _ ≤ (κ / q) * ‖u - zBar‖ ^ q + (c / 2) * ‖u - x‖ ^ 2 := by
            linarith [show 0 ≤ (c / 2) * ‖u - x‖ ^ 2 by positivity]
  exact (mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg d₀)).trans hsharp

end VariationalBounds

/-! ### Theorem 1 (`theo:ME&FB`): Moreau and Forward-Backward Envelopes -/

section Theorem1

variable {n N : ℕ}

/-- Minimum value and minimizer preservation for the forward-backward envelope (`eq:31`, `eq:32`)
when `0 < γ` and `γ L < 1`. -/
theorem fbEnvelope_eq_min_and_minimizers {L FStar : ℝ} {f : Euc n → ℝ} {ψ : Euc n → EReal}
    {γ : NNReal} (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hψ_prop : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {p : Euc n × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ) (hγ : 0 < γ) (hγL : (γ : ℝ) * L < 1)
    (hFStar_le : ∀ x, (FStar : EReal) ≤ (f x : EReal) + ψ x)
    (hFStar_att : ∃ x₀, (f x₀ : EReal) + ψ x₀ = (FStar : EReal)) :
    (∀ x, FStar ≤ fbEnvelope f ψ γ x) ∧
      erealMinimizers (fun x ↦ (f x : EReal) + ψ x) = minimizers (fbEnvelope f ψ γ) ∧
      ∀ xStar ∈ erealMinimizers (fun x ↦ (f x : EReal) + ψ x), fbEnvelope f ψ γ xStar = FStar := by
  have hge : ∀ x, FStar ≤ fbEnvelope f ψ γ x :=
    (fbEnvelope_minimizers_subset hf hψ_prop hψ_conv hψ_lsc hγ hγL.le hFStar_le).2
  refine ⟨hge, fbEnvelope_minimizers_eq hf hψ_prop hψ_conv hψ_lsc hγ hγL, fun xStar hxStar ↦ ?_⟩
  rcases hFStar_att with ⟨x₀, hx₀⟩
  have hFx : (f xStar : EReal) + ψ xStar = (FStar : EReal) :=
    le_antisymm (hx₀ ▸ hxStar x₀) (hFStar_le xStar)
  have hle : fbEnvelope f ψ γ xStar ≤ FStar := by
    have hup := (fbEnvelope_sandwich hf hψ_prop hψ_conv hψ_lsc hγ hγL.le xStar).2
    rwa [hFx, EReal.coe_le_coe_iff] at hup
  exact le_antisymm hle (hge xStar)

/-- Theorem 1 (`theo:ME&FB`, Moreau part, `eq:35` and `eq:45`): if a proper closed convex
function `F` satisfies functional `q`-growth on `ℒ_F(x₀)` (and for `q < 2`, `‖x - xBar‖ ≤ R` on
`ℒ_{F_γ}(x₀)`), then its Moreau envelope satisfies `2`-growth with respect to `‖·‖_1` (with
block weights `L_i = γ⁻¹`) and constant `moreauQGrowthConst κ γ q R`. -/
theorem theorem_qgrowth_moreau (P : BlockPartition n N) {F : Euc n → EReal} {FStar : ℝ}
    {x₀ : Euc n} {γ : NNReal} {κ q R : ℝ}
    (hF_prop : TauCeti.IsProper F) (hF_conv : Convex ℝ {p : Euc n × ℝ | F p.1 ≤ p.2})
    (hF_lsc : LowerSemicontinuous F) (hγ : 0 < γ)
    (hF_min : (erealMinimizers F).Nonempty)
    (hqg : HasFunctionalQGrowthOn F FStar (erealLevelSet F x₀) κ q)
    (hR : q < 2 → 0 < R ∧ ∀ x ∈ levelSet (TauCeti.moreauEnvelope F γ) x₀,
      ∀ xBar, IsEuclProj (erealMinimizers F) x xBar → ‖x - xBar‖ ≤ R) :
    ∀ x ∈ levelSet (TauCeti.moreauEnvelope F γ) x₀,
      ∀ xBar, IsEuclProj (erealMinimizers F) x xBar →
        (moreauQGrowthConst κ γ q R / 2) *
            P.weightedNormSq (fun _ ↦ (γ : ℝ)⁻¹) 1 (x - xBar) ≤
          TauCeti.moreauEnvelope F γ x - FStar := by
  have hκ : 0 < κ := hqg.1
  have hγpos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.2 hγ
  have hcpos : 0 < (γ : ℝ)⁻¹ := inv_pos.2 hγpos
  have hcl : IsClosed (erealMinimizers F) := isClosed_erealMinimizers hF_lsc
  intro x hx xBar hxBar
  set z := TauCeti.proximalMap F γ x
  have hz_top : F z ≠ ⊤ := TauCeti.apply_proximalMap_ne_top hF_prop hF_conv hF_lsc hγ x
  have hz_mem : z ∈ erealLevelSet F x₀ := by
    refine ⟨⟨hz_top, hF_prop.ne_bot z⟩, ?_⟩
    exact (moreauEnvelope_sandwich hF_prop hF_conv hF_lsc hγ x).1.trans
      ((EReal.coe_le_coe_iff.2 hx).trans
        (moreauEnvelope_sandwich hF_prop hF_conv hF_lsc hγ x₀).2)
  rcases exists_isEuclProj_of_isClosed hF_min hcl z with ⟨zBar, hzBar⟩
  have hFz_ge : FStar + (κ / q) * ‖z - zBar‖ ^ q ≤ (F z).toReal := by
    have hq_z := hqg.2.2.2 z hz_mem zBar hzBar
    rwa [← EReal.coe_toReal hz_top (hF_prop.ne_bot z), EReal.coe_le_coe_iff] at hq_z
  have hM_eq := TauCeti.moreauEnvelope_eq_toReal_add_div hF_prop hF_conv hF_lsc hγ x
  have hM_ge : (κ / q) * ‖z - zBar‖ ^ q + ((γ : ℝ)⁻¹ / 2) * ‖z - x‖ ^ 2 ≤
      TauCeti.moreauEnvelope F γ x - FStar := by
    have hquad : ‖x - z‖ ^ 2 / (2 * (γ : ℝ)) = ((γ : ℝ)⁻¹ / 2) * ‖z - x‖ ^ 2 := by
      rw [norm_sub_rev x z]; field_simp [hγpos.ne']
    linarith [hM_eq, hquad]
  have hd_le : ‖x - xBar‖ ≤ ‖x - zBar‖ := hxBar.2 zBar hzBar.1
  rw [weightedNormSq_one_const, moreauQGrowthConst]
  split_ifs with hq2
  · subst hq2
    have hvar := qgrowth_quad_min_two hκ hcpos x zBar z
    have hsq : ‖x - xBar‖ ^ 2 ≤ ‖x - zBar‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hd_le 2
    have hcoeff : (κ * (γ : ℝ) / ((γ : ℝ) * κ + 1) / 2) * (γ : ℝ)⁻¹ =
        κ * (γ : ℝ)⁻¹ / (2 * (κ + (γ : ℝ)⁻¹)) := by
      have hden : (γ : ℝ) * κ + 1 ≠ 0 := by positivity
      have hden' : κ + (γ : ℝ)⁻¹ ≠ 0 := by positivity
      field_simp [hγpos.ne', hden, hden']
    calc (κ * (γ : ℝ) / ((γ : ℝ) * κ + 1) / 2) * ((γ : ℝ)⁻¹ * ‖x - xBar‖ ^ 2)
        = (κ * (γ : ℝ)⁻¹ / (2 * (κ + (γ : ℝ)⁻¹))) * ‖x - xBar‖ ^ 2 := by rw [← mul_assoc, hcoeff]
      _ ≤ (κ * (γ : ℝ)⁻¹ / (2 * (κ + (γ : ℝ)⁻¹))) * ‖x - zBar‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ (κ / 2) * ‖z - zBar‖ ^ 2 + ((γ : ℝ)⁻¹ / 2) * ‖z - x‖ ^ 2 := hvar
      _ ≤ TauCeti.moreauEnvelope F γ x - FStar := by
          simpa [Real.rpow_two] using hM_ge
  · have hqlt : q < 2 := lt_of_le_of_ne hqg.2.1.2 hq2
    rcases hR hqlt with ⟨hRpos, hRbdd⟩
    have hvar := qgrowth_quad_min hκ hcpos hqg.2.1 hRpos (norm_nonneg _)
      (hRbdd x hx xBar hxBar) hd_le z
    have hcoeff : (κ ^ 2 * (γ : ℝ) ^ 2 / (κ * (γ : ℝ) + R ^ (2 - q)) ^ 2 / 2) * (γ : ℝ)⁻¹ =
        κ ^ 2 * (γ : ℝ)⁻¹ / (2 * (κ + (γ : ℝ)⁻¹ * R ^ (2 - q)) ^ 2) := by
      have hRpow : 0 < R ^ (2 - q) := Real.rpow_pos_of_pos hRpos (2 - q)
      have hden1 : κ * (γ : ℝ) + R ^ (2 - q) ≠ 0 := by positivity
      have hden2 : κ + (γ : ℝ)⁻¹ * R ^ (2 - q) ≠ 0 := by positivity
      field_simp [hγpos.ne', hden1, hden2]
    calc (κ ^ 2 * (γ : ℝ) ^ 2 / (κ * (γ : ℝ) + R ^ (2 - q)) ^ 2 / 2) *
            ((γ : ℝ)⁻¹ * ‖x - xBar‖ ^ 2)
        = (κ ^ 2 * (γ : ℝ)⁻¹ / (2 * (κ + (γ : ℝ)⁻¹ * R ^ (2 - q)) ^ 2)) * ‖x - xBar‖ ^ 2 := by
          rw [← mul_assoc, hcoeff]
      _ ≤ (κ / q) * ‖z - zBar‖ ^ q + ((γ : ℝ)⁻¹ / 2) * ‖z - x‖ ^ 2 := hvar
      _ ≤ TauCeti.moreauEnvelope F γ x - FStar := hM_ge

/-- Theorem 1 (`theo:ME&FB`, Forward-Backward part, `eq:35` and `eq:46`): for `F = f + ψ` with
`L`-smooth (not necessarily convex) `f`, proper closed convex `ψ`, and `γ L ∈ (0, 1)`, if `F`
satisfies functional `q`-growth on `ℒ_F(x₀)` (and for `q < 2`, `‖x - xBar‖ ≤ R` on `ℒ_{F_γ}(x₀)`),
then `fbEnvelope f ψ γ` satisfies `2`-growth with respect to `‖·‖_1` (for any positive block
weights `Lfb`) and constant `fbQGrowthConst κ γ L (maxBlockLip Lfb) q R`. -/
theorem theorem_qgrowth_fb (P : BlockPartition n N) [NeZero N] {f : Euc n → ℝ} {L : ℝ}
    {ψ : Euc n → EReal} {FStar : ℝ} {x₀ : Euc n} {γ : NNReal} {Lfb : Fin N → ℝ} {κ q R : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hψ_prop : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {p : Euc n × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ) (hγ : 0 < γ) (hγL : (γ : ℝ) * L < 1)
    (hLfb : ∀ i, 0 < Lfb i)
    (hF_min : (erealMinimizers (fun x ↦ (f x : EReal) + ψ x)).Nonempty)
    (hqg : HasFunctionalQGrowthOn (fun x ↦ (f x : EReal) + ψ x) FStar
      (erealLevelSet (fun x ↦ (f x : EReal) + ψ x) x₀) κ q)
    (hR : q < 2 → 0 < R ∧ ∀ x ∈ levelSet (fbEnvelope f ψ γ) x₀,
      ∀ xBar, IsEuclProj (erealMinimizers (fun x ↦ (f x : EReal) + ψ x)) x xBar →
        ‖x - xBar‖ ≤ R) :
    ∀ x ∈ levelSet (fbEnvelope f ψ γ) x₀,
      ∀ xBar, IsEuclProj (erealMinimizers (fun x ↦ (f x : EReal) + ψ x)) x xBar →
        (fbQGrowthConst κ γ L (maxBlockLip Lfb) q R / 2) * P.weightedNormSq Lfb 1 (x - xBar) ≤
          fbEnvelope f ψ γ x - FStar := by
  let F : Euc n → EReal := fun x ↦ (f x : EReal) + ψ x
  have hκ : 0 < κ := hqg.1
  have hγpos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.2 hγ
  have h1gL : 0 < 1 - (γ : ℝ) * L := sub_pos.2 hγL
  let c : ℝ := (1 - (γ : ℝ) * L) / (γ : ℝ)
  have hcpos : 0 < c := div_pos h1gL hγpos
  have hLmax : 0 < maxBlockLip Lfb := maxBlockLip_pos hLfb
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.2 fun x ↦ (hf.2.1 x).continuousAt
  have hcl : IsClosed (erealMinimizers F) :=
    isClosed_erealMinimizers (lowerSemicontinuous_coe_add hf_cont hψ_lsc)
  intro x hx xBar hxBar
  set z := fbProx f ψ γ x
  have hz_top : ψ z ≠ ⊤ := (fbEnvelope_eq_min_obj f hψ_prop hψ_conv hψ_lsc hγ x).1
  have hFz_coe : F z = ((f z + (ψ z).toReal : ℝ) : EReal) := by
    rw [EReal.coe_add, EReal.coe_toReal hz_top (hψ_prop.ne_bot z)]
  have hz_mem : z ∈ erealLevelSet F x₀ := by
    refine ⟨⟨by rw [hFz_coe]; exact EReal.coe_ne_top _,
      by rw [hFz_coe]; exact EReal.coe_ne_bot _⟩, ?_⟩
    exact (fbEnvelope_sandwich hf hψ_prop hψ_conv hψ_lsc hγ hγL.le x).1.trans
      ((EReal.coe_le_coe_iff.2 hx).trans
        (fbEnvelope_sandwich hf hψ_prop hψ_conv hψ_lsc hγ hγL.le x₀).2)
  rcases exists_isEuclProj_of_isClosed hF_min hcl z with ⟨zBar, hzBar⟩
  have hFz_ge : FStar + (κ / q) * ‖z - zBar‖ ^ q ≤ f z + (ψ z).toReal := by
    have hq_z : ((FStar + (κ / q) * ‖z - zBar‖ ^ q : ℝ) : EReal) ≤ F z :=
      hqg.2.2.2 z hz_mem zBar hzBar
    rwa [hFz_coe, EReal.coe_le_coe_iff] at hq_z
  have hsharp := fbEnvelope_ge_apply_fbProx_add hf hψ_prop hψ_conv hψ_lsc hγ x
  have hFB_ge : (κ / q) * ‖z - zBar‖ ^ q + (c / 2) * ‖z - x‖ ^ 2 ≤
      fbEnvelope f ψ γ x - FStar := by
    change F z + ((((1 - (γ : ℝ) * L) / (2 * (γ : ℝ))) * ‖z - x‖ ^ 2 : ℝ) : EReal) ≤
      ((fbEnvelope f ψ γ x : ℝ) : EReal) at hsharp
    rw [hFz_coe, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsharp
    have hquad : ((1 - (γ : ℝ) * L) / (2 * (γ : ℝ))) * ‖z - x‖ ^ 2 = (c / 2) * ‖z - x‖ ^ 2 := by
      simp only [c]; ring
    linarith
  have hd_le : ‖x - xBar‖ ≤ ‖x - zBar‖ := hxBar.2 zBar hzBar.1
  have hw_le : P.weightedNormSq Lfb 1 (x - xBar) / maxBlockLip Lfb ≤ ‖x - xBar‖ ^ 2 :=
    (div_le_iff₀ hLmax).2 (by
      rw [mul_comm]; exact weightedNormSq_one_le_maxBlockLip_mul_norm_sq P Lfb (x - xBar))
  rw [fbQGrowthConst]
  split_ifs with hq2
  · subst hq2
    have hvar := qgrowth_quad_min_two hκ hcpos x zBar z
    have hsq : ‖x - xBar‖ ^ 2 ≤ ‖x - zBar‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hd_le 2
    have hden2 : (γ : ℝ) * κ + 1 - (γ : ℝ) * L ≠ 0 := by linarith [mul_pos hγpos hκ]
    have hcoeff : κ * c / (2 * (κ + c)) =
        κ * (1 - (γ : ℝ) * L) / (2 * ((γ : ℝ) * κ + 1 - (γ : ℝ) * L)) := by
      have hden1 : κ + c ≠ 0 := by positivity
      have hsum_eq : (γ : ℝ) * (κ + c) = (γ : ℝ) * κ + 1 - (γ : ℝ) * L := by
        simp only [c]; field_simp [hγpos.ne']; ring
      rw [← hsum_eq]
      simp only [c]; field_simp [hγpos.ne', hden1]
    calc (κ * (1 - (γ : ℝ) * L) / (((γ : ℝ) * κ + 1 - (γ : ℝ) * L) * maxBlockLip Lfb) / 2) *
            P.weightedNormSq Lfb 1 (x - xBar)
        = (κ * c / (2 * (κ + c))) * (P.weightedNormSq Lfb 1 (x - xBar) / maxBlockLip Lfb) := by
          rw [hcoeff]; field_simp [hLmax.ne', hden2]
      _ ≤ (κ * c / (2 * (κ + c))) * ‖x - xBar‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hw_le (by positivity)
      _ ≤ (κ * c / (2 * (κ + c))) * ‖x - zBar‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ ≤ (κ / 2) * ‖z - zBar‖ ^ 2 + (c / 2) * ‖z - x‖ ^ 2 := hvar
      _ ≤ fbEnvelope f ψ γ x - FStar := by
          simpa [Real.rpow_two] using hFB_ge
  · have hqlt : q < 2 := lt_of_le_of_ne hqg.2.1.2 hq2
    rcases hR hqlt with ⟨hRpos, hRbdd⟩
    have hvar := qgrowth_quad_min hκ hcpos hqg.2.1 hRpos (norm_nonneg _)
      (hRbdd x hx xBar hxBar) hd_le z
    have hRpow : 0 < R ^ (2 - q) := Real.rpow_pos_of_pos hRpos (2 - q)
    have hden2 : κ * (γ : ℝ) + R ^ (2 - q) * (1 - (γ : ℝ) * L) ≠ 0 := by positivity
    have hcoeff : κ ^ 2 * c / (2 * (κ + c * R ^ (2 - q)) ^ 2) =
        κ ^ 2 * (γ : ℝ) * (1 - (γ : ℝ) * L) /
          (2 * (κ * (γ : ℝ) + R ^ (2 - q) * (1 - (γ : ℝ) * L)) ^ 2) := by
      have hden1 : κ + c * R ^ (2 - q) ≠ 0 := by positivity
      simp only [c]; field_simp [hγpos.ne', hden1, hden2]
    calc (κ ^ 2 * (γ : ℝ) * (1 - (γ : ℝ) * L) /
            ((κ * (γ : ℝ) + R ^ (2 - q) * (1 - (γ : ℝ) * L)) ^ 2 * maxBlockLip Lfb) / 2) *
            P.weightedNormSq Lfb 1 (x - xBar)
        = (κ ^ 2 * c / (2 * (κ + c * R ^ (2 - q)) ^ 2)) *
            (P.weightedNormSq Lfb 1 (x - xBar) / maxBlockLip Lfb) := by
          rw [hcoeff]; field_simp [hLmax.ne', hden2]
      _ ≤ (κ ^ 2 * c / (2 * (κ + c * R ^ (2 - q)) ^ 2)) * ‖x - xBar‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hw_le (by positivity)
      _ ≤ (κ / q) * ‖z - zBar‖ ^ q + (c / 2) * ‖z - x‖ ^ 2 := hvar
      _ ≤ fbEnvelope f ψ γ x - FStar := hFB_ge

end Theorem1

/-! ### Theorem 2 (`theo:NS`): Nesterov's Smoothing -/

section Theorem2

variable {n m N : ℕ}

/-- Theorem 2 (`theo:NS`, `eq:47`, `eq:48`): if the composite objective `F = nesterovObj f A φ Q`
satisfies functional `q`-growth on `ℒ_F(x₀, γ)` (`nesterovLevelSet`), then its Nesterov smoothing
`F_γ = nesterovSmooth f A φ d Q γ` satisfies:
1. `(κ / (q L_max^{q/2})) ‖x - xBar‖_1^q - γ DBar ≤ F_γ(x) - F^* ≤ F_γ(x) - F_γ^*` on `ℒ_{F_γ}(x₀)`;
2. `(κ / (2 q L_max^{q/2})) ‖x - xBar‖_1^q ≤ F_γ(x) - F^* ≤ F_γ(x) - F_γ^*` on `X̂` (`eq:47`);
3. if `‖x - xBar‖ ≤ R` on `ℒ_{F_γ}(x₀)` with `R > 0`, then
   `((κ / (q L_max R^{2-q})) / 2) ‖x - xBar‖_1^2 ≤ F_γ(x) - F^* ≤ F_γ(x) - F_γ^*` on `X̂`
   (`eq:48`). -/
theorem theorem_qgrowth_nesterov (P : BlockPartition n N) [NeZero N]
    {f : Euc n → ℝ} (A : Euc n →L[ℝ] Euc m) {φ d : Euc m → ℝ} {Q : Set (Euc m)}
    {γ FStar FγStar κ q : ℝ} {x₀ : Euc n} {Lns : Fin N → ℝ}
    (hQ_ne : Q.Nonempty) (hQ_compact : IsCompact Q)
    (hφ_cont : ContinuousOn φ Q) (hd_cont : ContinuousOn d Q)
    (hd_nonneg : ∀ u ∈ Q, 0 ≤ d u) (hγ : 0 < γ)
    (hLns : ∀ i, 0 < Lns i) (hopt : FγStar ≤ FStar)
    (hqg : HasFunctionalQGrowthOn (fun x ↦ (nesterovObj f A φ Q x : EReal)) FStar
      (nesterovLevelSet (nesterovObj f A φ Q) x₀ γ (sSup (d '' Q))) κ q) :
    (∀ x ∈ levelSet (nesterovSmooth f A φ d Q γ) x₀,
      ∀ xBar, IsEuclProj (erealMinimizers (fun y ↦ (nesterovObj f A φ Q y : EReal))) x xBar →
        (κ / (q * maxBlockLip Lns ^ (q / 2))) * (P.weightedNorm Lns 1 (x - xBar)) ^ q -
            γ * sSup (d '' Q) ≤ nesterovSmooth f A φ d Q γ x - FStar ∧
          (κ / (q * maxBlockLip Lns ^ (q / 2))) * (P.weightedNorm Lns 1 (x - xBar)) ^ q -
            γ * sSup (d '' Q) ≤ nesterovSmooth f A φ d Q γ x - FγStar) ∧
    (∀ x ∈ nesterovGrowthSet (nesterovSmooth f A φ d Q γ) FStar x₀ γ (sSup (d '' Q)),
      ∀ xBar, IsEuclProj (erealMinimizers (fun y ↦ (nesterovObj f A φ Q y : EReal))) x xBar →
        (κ / (2 * q * maxBlockLip Lns ^ (q / 2))) * (P.weightedNorm Lns 1 (x - xBar)) ^ q ≤
            nesterovSmooth f A φ d Q γ x - FStar ∧
          (κ / (2 * q * maxBlockLip Lns ^ (q / 2))) * (P.weightedNorm Lns 1 (x - xBar)) ^ q ≤
            nesterovSmooth f A φ d Q γ x - FγStar) ∧
    (∀ R : ℝ, 0 < R →
      (∀ x ∈ levelSet (nesterovSmooth f A φ d Q γ) x₀,
        ∀ xBar, IsEuclProj (erealMinimizers (fun y ↦ (nesterovObj f A φ Q y : EReal))) x xBar →
          ‖x - xBar‖ ≤ R) →
      ∀ x ∈ nesterovGrowthSet (nesterovSmooth f A φ d Q γ) FStar x₀ γ (sSup (d '' Q)),
      ∀ xBar, IsEuclProj (erealMinimizers (fun y ↦ (nesterovObj f A φ Q y : EReal))) x xBar →
        ((κ / (q * maxBlockLip Lns * R ^ (2 - q))) / 2) * P.weightedNormSq Lns 1 (x - xBar) ≤
            nesterovSmooth f A φ d Q γ x - FStar ∧
          ((κ / (q * maxBlockLip Lns * R ^ (2 - q))) / 2) * P.weightedNormSq Lns 1 (x - xBar) ≤
            nesterovSmooth f A φ d Q γ x - FγStar) := by
  let F := nesterovObj f A φ Q
  let Fγ := nesterovSmooth f A φ d Q γ
  set DBar := sSup (d '' Q)
  have hsand := (nesterovSmooth_sandwich f A hQ_ne hQ_compact hφ_cont hd_cont hd_nonneg hγ).2
  have hLmax : 0 < maxBlockLip Lns := maxBlockLip_pos hLns
  have hqpos : 0 < q := by linarith [hqg.2.1.1]
  have hLpow : 0 < maxBlockLip Lns ^ (q / 2) := Real.rpow_pos_of_pos hLmax (q / 2)
  have hbase : ∀ x ∈ levelSet Fγ x₀,
      ∀ xBar, IsEuclProj (erealMinimizers (fun y ↦ (F y : EReal))) x xBar →
        (κ / q) * ‖x - xBar‖ ^ q ≤ Fγ x - FStar + γ * DBar := by
    intro x hx xBar hxBar
    have hx_mem : x ∈ nesterovLevelSet F x₀ γ DBar := by
      have h1 : F x ≤ Fγ x + γ * DBar := (hsand x).2
      have h2 : Fγ x ≤ Fγ x₀ := hx
      have h3 : Fγ x₀ ≤ F x₀ := (hsand x₀).1
      change F x ≤ F x₀ + γ * DBar
      linarith
    have hq_x := EReal.coe_le_coe_iff.1 (hqg.2.2.2 x hx_mem xBar hxBar)
    linarith [(hsand x).2]
  have hpart1 : ∀ x ∈ levelSet Fγ x₀,
      ∀ xBar, IsEuclProj (erealMinimizers (fun y ↦ (F y : EReal))) x xBar →
        (κ / (q * maxBlockLip Lns ^ (q / 2))) * (P.weightedNorm Lns 1 (x - xBar)) ^ q -
          γ * DBar ≤ Fγ x - FStar := by
    intro x hx xBar hxBar
    have hwn := weightedNorm_one_rpow_le P hLns hqpos.le (x - xBar)
    have h1 : (κ / (q * maxBlockLip Lns ^ (q / 2))) * (P.weightedNorm Lns 1 (x - xBar)) ^ q ≤
        (κ / q) * ‖x - xBar‖ ^ q := by
      calc (κ / (q * maxBlockLip Lns ^ (q / 2))) * (P.weightedNorm Lns 1 (x - xBar)) ^ q
          ≤ (κ / (q * maxBlockLip Lns ^ (q / 2))) *
              (maxBlockLip Lns ^ (q / 2) * ‖x - xBar‖ ^ q) :=
            mul_le_mul_of_nonneg_left hwn (by positivity [hqg.1])
        _ = (κ / q) * ‖x - xBar‖ ^ q := by
            field_simp [hqpos.ne', hLpow.ne']
    linarith [hbase x hx xBar hxBar]
  refine ⟨fun x hx xBar hxBar ↦ ⟨hpart1 x hx xBar hxBar, by linarith [hpart1 x hx xBar hxBar]⟩,
    fun x hx xBar hxBar ↦ ?_, fun R hRpos hRbdd x hx xBar hxBar ↦ ?_⟩
  · have h1 := hpart1 x hx.1 xBar hxBar
    have h2 : γ * DBar ≤ Fγ x - FStar := hx.2
    have hres : (κ / (2 * q * maxBlockLip Lns ^ (q / 2))) *
        (P.weightedNorm Lns 1 (x - xBar)) ^ q ≤ Fγ x - FStar := by
      have hrew : κ / (2 * q * maxBlockLip Lns ^ (q / 2)) =
          (κ / (q * maxBlockLip Lns ^ (q / 2))) / 2 := by ring
      rw [hrew]
      linarith
    exact ⟨hres, by linarith⟩
  · have h1 := hbase x hx.1 xBar hxBar
    have h2 : γ * DBar ≤ Fγ x - FStar := hx.2
    have hRpow : 0 < R ^ (2 - q) := Real.rpow_pos_of_pos hRpos (2 - q)
    have hpow : ‖x - xBar‖ ^ 2 / R ^ (2 - q) ≤ ‖x - xBar‖ ^ q :=
      sq_div_rpow_le_rpow hRpos hqg.2.1 (norm_nonneg _) (hRbdd x hx.1 xBar hxBar)
    have hw : P.weightedNormSq Lns 1 (x - xBar) / maxBlockLip Lns ≤ ‖x - xBar‖ ^ 2 :=
      (div_le_iff₀ hLmax).2 (by
        rw [mul_comm]; exact weightedNormSq_one_le_maxBlockLip_mul_norm_sq P Lns (x - xBar))
    have hres : ((κ / (q * maxBlockLip Lns * R ^ (2 - q))) / 2) *
        P.weightedNormSq Lns 1 (x - xBar) ≤ Fγ x - FStar := by
      have hchain : (κ / (q * maxBlockLip Lns * R ^ (2 - q))) *
          P.weightedNormSq Lns 1 (x - xBar) ≤ (κ / q) * ‖x - xBar‖ ^ q := by
        calc (κ / (q * maxBlockLip Lns * R ^ (2 - q))) * P.weightedNormSq Lns 1 (x - xBar)
            = (κ / (q * R ^ (2 - q))) * (P.weightedNormSq Lns 1 (x - xBar) / maxBlockLip Lns) := by
              ring
          _ ≤ (κ / (q * R ^ (2 - q))) * ‖x - xBar‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hw (by positivity [hqg.1])
          _ = (κ / q) * (‖x - xBar‖ ^ 2 / R ^ (2 - q)) := by ring
          _ ≤ (κ / q) * ‖x - xBar‖ ^ q :=
              mul_le_mul_of_nonneg_left hpow (by positivity [hqg.1])
      linarith
    exact ⟨hres, by linarith⟩

end Theorem2

/-! ### Corollary 1 (`cor:1`): Packaging into Assumption 3 (`HasSmoothQGrowthOn`) -/

section Corollary1

variable {n m N : ℕ}

private lemma smooth_qgrowth_two_term {L : Fin N → ℝ} (P : BlockPartition n N)
    (hL : ∀ i, 0 < L i) (κBar : ℝ) (v : Euc n) :
    (κBar / (2 : ℝ) ^ ((2 : ℝ) / 2)) * (P.weightedNorm L 1 v) ^ (2 : ℝ) =
      (κBar / 2) * P.weightedNormSq L 1 v := by
  have h2 : (2 : ℝ) ^ ((2 : ℝ) / 2) = 2 := by norm_num
  rw [h2, Real.rpow_two, P.weightedNorm_sq hL 1 v]

/-- Corollary 1 (`cor:1` (i), Moreau envelope): packages `theorem_qgrowth_moreau` into
`HasSmoothQGrowthOn` (Assumption 3, `eq:40`) with `qBar = 2`, `XBar = ℒ_{F_γ}(x₀)`, and
`κBar = moreauQGrowthConst κ γ q R`. -/
theorem corollary_qgrowth_moreau (P : BlockPartition n N) {F : Euc n → EReal} {FStar : ℝ}
    {x₀ : Euc n} {γ : NNReal} {κ q R : ℝ}
    (hF_prop : TauCeti.IsProper F) (hF_conv : Convex ℝ {p : Euc n × ℝ | F p.1 ≤ p.2})
    (hF_lsc : LowerSemicontinuous F) (hγ : 0 < γ)
    (hF_min : (erealMinimizers F).Nonempty)
    (hqg : HasFunctionalQGrowthOn F FStar (erealLevelSet F x₀) κ q)
    (hR : q < 2 → 0 < R ∧ ∀ x ∈ levelSet (TauCeti.moreauEnvelope F γ) x₀,
      ∀ xBar, IsEuclProj (erealMinimizers F) x xBar → ‖x - xBar‖ ≤ R) :
    HasSmoothQGrowthOn P (fun _ ↦ (γ : ℝ)⁻¹) F FStar (TauCeti.moreauEnvelope F γ)
      (levelSet (TauCeti.moreauEnvelope F γ) x₀) (moreauQGrowthConst κ γ q R) 2 := by
  have hL : ∀ _ : Fin N, 0 < (γ : ℝ)⁻¹ := fun _ ↦ inv_pos.2 (NNReal.coe_pos.2 hγ)
  refine ⟨moreauQGrowthConst_pos hqg.1 (NNReal.coe_pos.2 hγ) hqg.2.1 (fun h ↦ (hR h).1),
    ⟨by norm_num, le_rfl⟩, fun x hx xBar hxBar ↦ ?_⟩
  rw [smooth_qgrowth_two_term P hL]
  exact theorem_qgrowth_moreau P hF_prop hF_conv hF_lsc hγ hF_min hqg hR x hx xBar hxBar

/-- Corollary 1 (`cor:1` (i), Forward-Backward envelope): packages `theorem_qgrowth_fb` into
`HasSmoothQGrowthOn` (Assumption 3, `eq:40`) with `qBar = 2`, `XBar = ℒ_{F_γ}(x₀)`, and
`κBar = fbQGrowthConst κ γ L (maxBlockLip Lfb) q R`. -/
theorem corollary_qgrowth_fb (P : BlockPartition n N) [NeZero N] {f : Euc n → ℝ} {L : ℝ}
    {ψ : Euc n → EReal} {FStar : ℝ} {x₀ : Euc n} {γ : NNReal} {Lfb : Fin N → ℝ} {κ q R : ℝ}
    (hf : TauCeti.HasLipschitzGrad L f (gradient f))
    (hψ_prop : TauCeti.IsProper ψ) (hψ_conv : Convex ℝ {p : Euc n × ℝ | ψ p.1 ≤ p.2})
    (hψ_lsc : LowerSemicontinuous ψ) (hγ : 0 < γ) (hγL : (γ : ℝ) * L < 1)
    (hLfb : ∀ i, 0 < Lfb i)
    (hF_min : (erealMinimizers (fun x ↦ (f x : EReal) + ψ x)).Nonempty)
    (hqg : HasFunctionalQGrowthOn (fun x ↦ (f x : EReal) + ψ x) FStar
      (erealLevelSet (fun x ↦ (f x : EReal) + ψ x) x₀) κ q)
    (hR : q < 2 → 0 < R ∧ ∀ x ∈ levelSet (fbEnvelope f ψ γ) x₀,
      ∀ xBar, IsEuclProj (erealMinimizers (fun x ↦ (f x : EReal) + ψ x)) x xBar →
        ‖x - xBar‖ ≤ R) :
    HasSmoothQGrowthOn P Lfb (fun x ↦ (f x : EReal) + ψ x) FStar (fbEnvelope f ψ γ)
      (levelSet (fbEnvelope f ψ γ) x₀) (fbQGrowthConst κ γ L (maxBlockLip Lfb) q R) 2 := by
  refine ⟨fbQGrowthConst_pos hqg.1 (NNReal.coe_pos.2 hγ) hγL (maxBlockLip_pos hLfb) hqg.2.1
      (fun h ↦ (hR h).1),
    ⟨by norm_num, le_rfl⟩, fun x hx xBar hxBar ↦ ?_⟩
  rw [smooth_qgrowth_two_term P hLfb]
  exact theorem_qgrowth_fb P hf hψ_prop hψ_conv hψ_lsc hγ hγL hLfb hF_min hqg hR x hx xBar hxBar

/-- Corollary 1 (`cor:1` (ii), Nesterov's smoothing): packages `theorem_qgrowth_nesterov` into
`HasSmoothQGrowthOn` (Assumption 3, `eq:40`) on `X̂ = nesterovGrowthSet ...`, both with
`qBar = q`, `κBar = 2^{q/2} (κ / (2 q L_max^{q/2}))` and (under `‖x - xBar‖ ≤ R` on `ℒ_{F_γ}(x₀)`)
with `qBar = 2`, `κBar = κ / (q L_max R^{2-q})`. -/
theorem corollary_qgrowth_nesterov (P : BlockPartition n N) [NeZero N]
    {f : Euc n → ℝ} (A : Euc n →L[ℝ] Euc m) {φ d : Euc m → ℝ} {Q : Set (Euc m)}
    {γ FStar κ q : ℝ} {x₀ : Euc n} {Lns : Fin N → ℝ}
    (hQ_ne : Q.Nonempty) (hQ_compact : IsCompact Q)
    (hφ_cont : ContinuousOn φ Q) (hd_cont : ContinuousOn d Q)
    (hd_nonneg : ∀ u ∈ Q, 0 ≤ d u) (hγ : 0 < γ) (hLns : ∀ i, 0 < Lns i)
    (hqg : HasFunctionalQGrowthOn (fun x ↦ (nesterovObj f A φ Q x : EReal)) FStar
      (nesterovLevelSet (nesterovObj f A φ Q) x₀ γ (sSup (d '' Q))) κ q) :
    HasSmoothQGrowthOn P Lns (fun x ↦ (nesterovObj f A φ Q x : EReal)) FStar
        (nesterovSmooth f A φ d Q γ)
        (nesterovGrowthSet (nesterovSmooth f A φ d Q γ) FStar x₀ γ (sSup (d '' Q)))
        ((2 : ℝ) ^ (q / 2) * (κ / (2 * q * maxBlockLip Lns ^ (q / 2)))) q ∧
      ∀ R : ℝ, 0 < R →
        (∀ x ∈ levelSet (nesterovSmooth f A φ d Q γ) x₀,
          ∀ xBar, IsEuclProj (erealMinimizers (fun y ↦ (nesterovObj f A φ Q y : EReal))) x xBar →
            ‖x - xBar‖ ≤ R) →
        HasSmoothQGrowthOn P Lns (fun x ↦ (nesterovObj f A φ Q x : EReal)) FStar
          (nesterovSmooth f A φ d Q γ)
          (nesterovGrowthSet (nesterovSmooth f A φ d Q γ) FStar x₀ γ (sSup (d '' Q)))
          (κ / (q * maxBlockLip Lns * R ^ (2 - q))) 2 := by
  have hthm := theorem_qgrowth_nesterov P A hQ_ne hQ_compact hφ_cont hd_cont hd_nonneg hγ hLns
    (le_rfl : FStar ≤ FStar) hqg
  have hLmax : 0 < maxBlockLip Lns := maxBlockLip_pos hLns
  have hqpos : 0 < q := by linarith [hqg.2.1.1]
  have h2pow : 0 < (2 : ℝ) ^ (q / 2) := Real.rpow_pos_of_pos zero_lt_two (q / 2)
  have hLpow : 0 < maxBlockLip Lns ^ (q / 2) := Real.rpow_pos_of_pos hLmax (q / 2)
  refine ⟨⟨by positivity [hqg.1], hqg.2.1, fun x hx xBar hxBar ↦ ?_⟩,
    fun R hRpos hRbdd ↦ ?_⟩
  · rw [mul_div_cancel_left₀ _ h2pow.ne']
    exact (hthm.2.1 x hx xBar hxBar).1
  · have hRpow : 0 < R ^ (2 - q) := Real.rpow_pos_of_pos hRpos (2 - q)
    refine ⟨by positivity [hqg.1], ⟨by norm_num, le_rfl⟩, fun x hx xBar hxBar ↦ ?_⟩
    rw [smooth_qgrowth_two_term P hLns]
    exact (hthm.2.2 R hRpos hRbdd x hx xBar hxBar).1

end Corollary1

end Papers.arxiv_2401_04640
