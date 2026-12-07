module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikola B. Kovachki, Samuel Lanthaler,
   Hrushikesh Mhaskar, "Data Complexity Estimates for Operator Learning", arXiv:2405.15992 (v2),
   https://arxiv.org/abs/2405.15992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15992.CubeBumpMembership

/-!
# Cube Bump Norms and Dimension-Optimized Exponent Calibration (`arXiv:2405.15992v2`)

This module supplies the $L^p((0, 1)^d)$ and $C([0, 1]^d)$ bump-combination lower bounds and
dimension-optimized plateau-fraction calibration (`cubeGamma`, `cubeSamplingScale`) shared by
Theorem 2.1 (`thm:sampling_width`) and Theorem 2.2 (`thm:continous_width`) in `CubeWidths.lean`.

## Main declarations

* `Papers.«arxiv-2405.15992».sumCubeBumps_eq_on_openSubBox`,
  `Papers.«arxiv-2405.15992».sumCubeBumps_eq_on_plateauSubBox`
* `Papers.«arxiv-2405.15992».eLpNorm_sumCubeBumps_ge_top`,
  `Papers.«arxiv-2405.15992».eLpNorm_sumCubeBumps_ge_fin`,
  `Papers.«arxiv-2405.15992».norm_sumCubeBumpsCont_ge`
* `Papers.«arxiv-2405.15992».cubeGamma`, `Papers.«arxiv-2405.15992».cubeSamplingScale`,
  `Papers.«arxiv-2405.15992».cube_derivConst_mul_pow_le`,
  `Papers.«arxiv-2405.15992».cube_widthRate_mul_inv_le`

## Source correspondence

* `paper.tex` (`arXiv:2405.15992v2`), Appendix C.1
  (lines 1018–1156).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_15992

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal ContDiff Topology

/-! ### Cube Bump-Combination $L^p$ and $C([0,1]^d)$ Lower Bounds -/

theorem sumCubeBumps_eq_on_openSubBox {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ1 : γ < 1) (α : Fin (cubeCellCount hd N) → ℝ)
    (j : Fin (cubeCellCount hd N)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openSubBox hd j) :
    sumCubeBumps hd γ α x = α j * shiftedCubeBump hd γ j x := by
  rw [sumCubeBumps_def]
  refine Finset.sum_eq_single j (fun j' _ hjne ↦ ?_)
    (fun hnot ↦ (hnot (Finset.mem_univ _)).elim)
  have hx_not : x ∉ openSubBox hd j' :=
    Set.disjoint_left.mp (pairwise_disjoint_openSubBox hd hN hjne.symm) hx
  rw [shiftedCubeBump_eq_zero_of_notMem hd hN hγ1 j' hx_not, mul_zero]

theorem sumCubeBumps_eq_on_plateauSubBox {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ1 : γ < 1) (α : Fin (cubeCellCount hd N) → ℝ)
    (j : Fin (cubeCellCount hd N)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ plateauSubBox hd γ j) :
    sumCubeBumps hd γ α x = α j := by
  rw [sumCubeBumps_eq_on_openSubBox hd hN hγ1 α j
      (plateauSubBox_subset_openSubBox hd hN hγ1 j hx),
    shiftedCubeBump_eq_one_of_mem_plateauSubBox hd hN hγ1 j hx, mul_one]

theorem volume_restrict_unitOpenCube_plateauSubBox {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (j : Fin (cubeCellCount hd N)) :
    volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) (plateauSubBox hd γ j) =
      ENNReal.ofReal (γ ^ d / (cubeCellCount hd N : ℝ)) := by
  rw [Measure.restrict_apply (measurableSet_plateauSubBox hd γ j)]
  have hsub : plateauSubBox hd γ j ⊆ (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))) :=
    (plateauSubBox_subset_openSubBox hd hN hγ1 j).trans
      (openSubBox_subset_unitOpenCube hd hN j)
  rw [Set.inter_eq_left.mpr hsub, volume_plateauSubBox hd hγ0.le j]

theorem eLpNorm_sumCubeBumps_ge_top {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (α : Fin (cubeCellCount hd N) → ℝ)
    (j : Fin (cubeCellCount hd N)) :
    ENNReal.ofReal |α j| ≤
      eLpNorm (sumCubeBumps hd γ α) ⊤
        (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))) := by
  let μ := volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))
  let S : Set (EuclideanSpace ℝ (Fin d)) := plateauSubBox hd γ j
  have hS_pos : 0 < μ S := by
    rw [volume_restrict_unitOpenCube_plateauSubBox hd hN hγ0 hγ1 j, ENNReal.ofReal_pos]
    have hM : (0 : ℝ) < cubeCellCount hd N :=
      Nat.cast_pos.mpr (lt_of_lt_of_le hN (le_cubeCellCount hd))
    exact div_pos (pow_pos hγ0 d) hM
  have hcd : AEStronglyMeasurable (sumCubeBumps hd γ α) μ :=
    (contDiff_sumCubeBumps hd γ α (n := (⊤ : ℕ∞))).continuous.aestronglyMeasurable
  rw [eLpNorm_exponent_top hcd, eLpNormEssSup_eq_essSup_eNorm, essSup_eq_sInf]
  refine le_sInf fun a ha ↦ ?_
  by_contra! hlt
  have hsub : S ⊆ {x | a < ‖sumCubeBumps hd γ α x‖ₑ} := by
    intro x hx
    have hval : sumCubeBumps hd γ α x = α j :=
      sumCubeBumps_eq_on_plateauSubBox hd hN hγ1 α j hx
    simpa [hval, Real.eNorm_eq_ofReal_abs] using hlt
  have h0 : μ S = 0 := measure_mono_null hsub ha
  exact hS_pos.ne' h0

theorem eLpNorm_sumCubeBumps_ge_fin {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ⊤)
    (α : Fin (cubeCellCount hd N) → ℝ) (T : Finset (Fin (cubeCellCount hd N))) :
    ENNReal.ofReal ((γ ^ d / (cubeCellCount hd N : ℝ)) ^ (p⁻¹).toReal *
        (∑ j ∈ T, |α j| ^ p.toReal) ^ (p⁻¹).toReal) ≤
      eLpNorm (sumCubeBumps hd γ α) p
        (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))) := by
  let μ := volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hcd : AEStronglyMeasurable (sumCubeBumps hd γ α) μ :=
    (contDiff_sumCubeBumps hd γ α (n := (⊤ : ℕ∞))).continuous.aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hcd]
  let E : Fin (cubeCellCount hd N) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun j ↦ plateauSubBox hd γ j
  have hE_meas : ∀ j : Fin (cubeCellCount hd N), MeasurableSet (E j) := fun j ↦
    measurableSet_plateauSubBox hd γ j
  have hE_disj : Set.PairwiseDisjoint (↑T) E := by
    intro j _ j' _ hjne
    refine Set.disjoint_left.mpr fun x hxj hxj' ↦ ?_
    have h1 := plateauSubBox_subset_openSubBox hd hN hγ1 j hxj
    have h2 := plateauSubBox_subset_openSubBox hd hN hγ1 j' hxj'
    exact Set.disjoint_left.mp (pairwise_disjoint_openSubBox hd hN hjne) h1 h2
  have hE_eq : ∀ j ∈ T, (∫⁻ x in E j, ‖sumCubeBumps hd γ α x‖ₑ ^ p.toReal ∂μ) =
      ENNReal.ofReal (γ ^ d / (cubeCellCount hd N : ℝ) * |α j| ^ p.toReal) := by
    intro j _
    have hcongr : Set.EqOn (fun x ↦ ‖sumCubeBumps hd γ α x‖ₑ ^ p.toReal)
        (fun _ ↦ ENNReal.ofReal (|α j| ^ p.toReal)) (E j) := by
      intro x hx
      dsimp only
      rw [sumCubeBumps_eq_on_plateauSubBox hd hN hγ1 α j hx,
        Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
    rw [setLIntegral_congr_fun (hE_meas j) hcongr, setLIntegral_const,
      volume_restrict_unitOpenCube_plateauSubBox hd hN hγ0 hγ1 j,
      mul_comm, ← ENNReal.ofReal_mul (div_nonneg (pow_nonneg hγ0.le d) (Nat.cast_nonneg _))]
  have hsum_lint : ENNReal.ofReal (γ ^ d / (cubeCellCount hd N : ℝ) *
        ∑ j ∈ T, |α j| ^ p.toReal) ≤
      ∫⁻ x, ‖sumCubeBumps hd γ α x‖ₑ ^ p.toReal ∂μ := by
    calc
      ENNReal.ofReal (γ ^ d / (cubeCellCount hd N : ℝ) * ∑ j ∈ T, |α j| ^ p.toReal)
        = ∑ j ∈ T, ENNReal.ofReal (γ ^ d / (cubeCellCount hd N : ℝ) * |α j| ^ p.toReal) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
          intro j _
          exact mul_nonneg (div_nonneg (pow_nonneg hγ0.le d) (Nat.cast_nonneg _))
            (Real.rpow_nonneg (abs_nonneg _) _)
      _ = ∑ j ∈ T, ∫⁻ x in E j, ‖sumCubeBumps hd γ α x‖ₑ ^ p.toReal ∂μ := by
          refine Finset.sum_congr rfl fun j hj ↦ (hE_eq j hj).symm
      _ = ∫⁻ x in ⋃ j ∈ T, E j, ‖sumCubeBumps hd γ α x‖ₑ ^ p.toReal ∂μ :=
          (lintegral_biUnion_finset hE_disj (fun j _ ↦ hE_meas j) _).symm
      _ ≤ ∫⁻ x, ‖sumCubeBumps hd γ α x‖ₑ ^ p.toReal ∂μ :=
          setLIntegral_le_lintegral _ _
  have hpow := ENNReal.rpow_le_rpow hsum_lint (one_div_nonneg.mpr hp_pos.le)
  have hnonneg_base : 0 ≤ γ ^ d / (cubeCellCount hd N : ℝ) * ∑ j ∈ T, |α j| ^ p.toReal :=
    mul_nonneg (div_nonneg (pow_nonneg hγ0.le d) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  rw [ENNReal.ofReal_rpow_of_nonneg hnonneg_base (one_div_nonneg.mpr hp_pos.le),
    Real.mul_rpow (div_nonneg (pow_nonneg hγ0.le d) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)] at hpow
  simpa only [one_div, ENNReal.toReal_inv] using hpow

private lemma midpoint_mem_plateauSubBox {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (j : Fin (cubeCellCount hd N)) :
    let x : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun i : Fin d ↦
        (((cubeCellCoords hd j i : ℕ) : ℝ) + 1 / 2) / (cubeGridSide hd N i : ℝ)
    x ∈ plateauSubBox hd γ j ∧ x ∈ unitCube d := by
  intro x
  have hplat : x ∈ plateauSubBox hd γ j := by
    rw [mem_plateauSubBox_iff]
    intro i
    have hs : (0 : ℝ) < cubeGridSide hd N i := Nat.cast_pos.mpr (one_le_cubeGridSide hd hN i)
    change (((cubeCellCoords hd j i : ℕ) : ℝ) + (1 - γ) / 2) / (cubeGridSide hd N i : ℝ) ≤
        (((cubeCellCoords hd j i : ℕ) : ℝ) + 1 / 2) / (cubeGridSide hd N i : ℝ) ∧
      (((cubeCellCoords hd j i : ℕ) : ℝ) + 1 / 2) / (cubeGridSide hd N i : ℝ) ≤
        (((cubeCellCoords hd j i : ℕ) : ℝ) + (1 + γ) / 2) / (cubeGridSide hd N i : ℝ)
    constructor <;> exact div_le_div_of_nonneg_right (by linarith) hs.le
  refine ⟨hplat, ?_⟩
  rw [mem_unitCube]
  intro i
  have hs : (0 : ℝ) < cubeGridSide hd N i := Nat.cast_pos.mpr (one_le_cubeGridSide hd hN i)
  have hc_lt : ((cubeCellCoords hd j i : ℕ) : ℝ) + 1 ≤ (cubeGridSide hd N i : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (cubeCellCoords hd j i).2
  change 0 ≤ (((cubeCellCoords hd j i : ℕ) : ℝ) + 1 / 2) / (cubeGridSide hd N i : ℝ) ∧
    (((cubeCellCoords hd j i : ℕ) : ℝ) + 1 / 2) / (cubeGridSide hd N i : ℝ) ≤ 1
  refine ⟨div_nonneg (by positivity) hs.le, (div_le_one hs).mpr (by linarith)⟩

theorem norm_sumCubeBumpsCont_ge {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (α : Fin (cubeCellCount hd N) → ℝ)
    (j : Fin (cubeCellCount hd N)) :
    |α j| ≤ ‖sumCubeBumpsCont hd γ α‖ := by
  let x : EuclideanSpace ℝ (Fin d) :=
    WithLp.toLp 2 fun i : Fin d ↦
      (((cubeCellCoords hd j i : ℕ) : ℝ) + 1 / 2) / (cubeGridSide hd N i : ℝ)
  obtain ⟨hx_plat, hx_cube⟩ := midpoint_mem_plateauSubBox hd hN hγ0.le j
  have heval : sumCubeBumpsCont hd γ α ⟨x, hx_cube⟩ = α j := by
    rw [sumCubeBumpsCont_apply]
    exact sumCubeBumps_eq_on_plateauSubBox hd hN hγ1 α j hx_plat
  calc
    |α j| = ‖sumCubeBumpsCont hd γ α ⟨x, hx_cube⟩‖ := by rw [heval, Real.norm_eq_abs]
    _ ≤ ‖sumCubeBumpsCont hd γ α‖ := (sumCubeBumpsCont hd γ α).norm_coe_le_norm ⟨x, hx_cube⟩

/-! ### Explicit Exponent Calibration Helpers -/

/-- Dimension-optimized plateau fraction $\gamma(d, k, p)$ balancing derivative growth against
plateau volume. -/
def cubeGamma (d k : ℕ) (p : ℝ≥0∞) : ℝ :=
  if k = 0 then (1 / 2 : ℝ) ^ ((1 : ℝ) / (d : ℝ))
  else if p = ⊤ then 1 / 2
  else (d : ℝ) / ((k : ℝ) * p.toReal + (d : ℝ))

theorem cubeGamma_def (d k : ℕ) (p : ℝ≥0∞) :
    cubeGamma d k p =
      if k = 0 then (1 / 2 : ℝ) ^ ((1 : ℝ) / (d : ℝ))
      else if p = ⊤ then 1 / 2
      else (d : ℝ) / ((k : ℝ) * p.toReal + (d : ℝ)) := rfl

theorem cubeGamma_pos {d k : ℕ} (hd : 1 ≤ d) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    0 < cubeGamma d k p := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [cubeGamma_def]
  split_ifs with hk hp_top
  · positivity
  · norm_num
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
    positivity

theorem cubeGamma_lt_one {d k : ℕ} (hd : 1 ≤ d) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    cubeGamma d k p < 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [cubeGamma_def]
  split_ifs with hk hp_top
  · exact Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  · norm_num
  · have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
    rw [div_lt_one (by positivity)]
    linarith [mul_pos hk_pos hp_pos]

theorem inv_one_sub_cubeGamma_pow_le {d k : ℕ} (hd : 1 ≤ d) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    (1 - cubeGamma d k p) ^ (-(k : ℝ)) ≤
      (2 : ℝ) ^ k * (1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) := by
  by_cases hk : k = 0
  · subst hk
    simp
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    by_cases hp_top : p = ⊤
    · subst hp_top
      have hγ : cubeGamma d k ⊤ = 1 / 2 := by simp [cubeGamma_def, hk]
      rw [hγ]
      have h12 : (1 - (1 / 2 : ℝ)) ^ (-(k : ℝ)) = (2 : ℝ) ^ k := by
        have hsub : (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ := by norm_num
        rw [hsub, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv,
          Real.rpow_natCast]
      rw [h12]
      simp [Real.rpow_natCast]
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
      have hγ : cubeGamma d k p = (d : ℝ) / ((k : ℝ) * p.toReal + (d : ℝ)) := by
        simp [cubeGamma_def, hk, hp_top]
      have h1m : (1 - cubeGamma d k p)⁻¹ = 1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ) := by
        rw [hγ, ENNReal.toReal_inv]
        field_simp
        ring
      have h1m_pos : 0 < 1 - cubeGamma d k p := sub_pos.mpr (cubeGamma_lt_one hd p hp)
      rw [Real.rpow_neg h1m_pos.le, ← Real.inv_rpow h1m_pos.le, h1m]
      have h2ge : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      exact le_mul_of_one_le_left (Real.rpow_nonneg (by positivity) _) h2ge

theorem cubeGamma_rpow_inv_ge {d k : ℕ} (hd : 1 ≤ d) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    (1 / 2 : ℝ) * Real.exp (-(k : ℝ)) ≤ (cubeGamma d k p ^ d) ^ (p⁻¹).toReal := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  by_cases hk : k = 0
  · subst hk
    have hγ : cubeGamma d 0 p = (1 / 2 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by simp [cubeGamma_def]
    have hγd : cubeGamma d 0 p ^ d = 1 / 2 := by
      rw [hγ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        one_div_mul_cancel hd_pos.ne', Real.rpow_one]
    have hp_inv_le : (p⁻¹).toReal ≤ 1 := by
      rw [ENNReal.toReal_inv]
      by_cases hp_top : p = ⊤
      · simp [hp_top]
      · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp_top hp)
    rw [hγd]
    simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp_inv_le
  · have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    by_cases hp_top : p = ⊤
    · subst hp_top
      have hpos : 0 < cubeGamma d k ⊤ ^ d := pow_pos (cubeGamma_pos hd ⊤ hp) d
      simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero]
      have hexp : Real.exp (-(k : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
      have hγ : cubeGamma d k p = (d : ℝ) / ((k : ℝ) * p.toReal + (d : ℝ)) := by
        simp [cubeGamma_def, hk, hp_top]
      have hγ0 : 0 < cubeGamma d k p := cubeGamma_pos hd p hp
      have hinv : (cubeGamma d k p)⁻¹ = 1 + (k : ℝ) * p.toReal / (d : ℝ) := by
        rw [hγ]
        field_simp
        ring
      have hpow_le : (1 + (k : ℝ) * p.toReal / (d : ℝ)) ^ ((d : ℝ) / p.toReal) ≤
          Real.exp k := by
        have hexp_base : 1 + (k : ℝ) * p.toReal / (d : ℝ) ≤
            Real.exp ((k : ℝ) * p.toReal / (d : ℝ)) := by
          linarith [Real.add_one_le_exp ((k : ℝ) * p.toReal / (d : ℝ))]
        have h1 := Real.rpow_le_rpow (by positivity) hexp_base
          (by positivity : 0 ≤ (d : ℝ) / p.toReal)
        rw [← Real.exp_mul] at h1
        have hmul : (k : ℝ) * p.toReal / (d : ℝ) * ((d : ℝ) / p.toReal) = k := by
          field_simp [hd_pos.ne', hp_pos.ne']
        rwa [hmul] at h1
      have hlhs : (cubeGamma d k p ^ d) ^ (p⁻¹).toReal =
          ((1 + (k : ℝ) * p.toReal / (d : ℝ)) ^ ((d : ℝ) / p.toReal))⁻¹ := by
        have hgamm_inv : (cubeGamma d k p ^ ((d : ℝ) * p.toReal⁻¹))⁻¹ =
            (1 + (k : ℝ) * p.toReal / (d : ℝ)) ^ ((d : ℝ) / p.toReal) := by
          rw [← Real.inv_rpow hγ0.le, hinv, ← div_eq_mul_inv]
        rw [ENNReal.toReal_inv, ← Real.rpow_natCast, ← Real.rpow_mul hγ0.le, ← hgamm_inv, inv_inv]
      rw [hlhs]
      have hhalf : (1 / 2 : ℝ) * Real.exp (-(k : ℝ)) ≤ Real.exp (-(k : ℝ)) := by
        have := (Real.exp_pos (-(k : ℝ))).le
        linarith
      refine hhalf.trans ?_
      rw [Real.exp_neg]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) hpow_le

theorem cube_derivConst_mul_pow_le {d k N n cN : ℕ} (hd : 1 ≤ d)
    (hNn : N ≤ cN * n) (hcN : 1 ≤ cN) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    cubeBumpConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k /
        (1 - cubeGamma d k p) ^ k ≤
      cubeBumpConst k * ((4 : ℝ) * (cN : ℝ)) ^ k *
        ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
          (n : ℝ) ^ ((k : ℝ) / (d : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1m_pos : 0 < 1 - cubeGamma d k p := sub_pos.mpr (cubeGamma_lt_one hd p hp)
  have hinv := inv_one_sub_cubeGamma_pow_le hd (k := k) p hp
  have hN_le : (N : ℝ) ≤ (cN : ℝ) * (n : ℝ) := by exact_mod_cast hNn
  have hN_rpow : (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ≤
      (cN : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
    have hcN1 : (1 : ℝ) ≤ cN := by exact_mod_cast hcN
    calc
      (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))
        ≤ ((cN : ℝ) * (n : ℝ)) ^ ((1 : ℝ) / (d : ℝ)) :=
          Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le (by positivity)
      _ = (cN : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
          Real.mul_rpow (Nat.cast_nonneg cN) (Nat.cast_nonneg n)
      _ ≤ (cN : ℝ) * (n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          simpa using Real.rpow_le_rpow_of_exponent_le hcN1
            (div_le_one_of_le₀ hd1 (Nat.cast_nonneg d))
  have hpowN : (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k ≤
      (2 * (cN : ℝ)) ^ k * (n : ℝ) ^ ((k : ℝ) / (d : ℝ)) := by
    have h1 := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hN_rpow zero_le_two) k
    have hn_pow : ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k = (n : ℝ) ^ ((k : ℝ) / (d : ℝ)) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / (d : ℝ))),
        ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 1
      ring
    rw [mul_pow, mul_pow, mul_pow, hn_pow] at h1
    simpa only [mul_pow, mul_assoc] using h1
  have hden : ((1 - cubeGamma d k p) ^ k)⁻¹ = (1 - cubeGamma d k p) ^ (-(k : ℝ)) := by
    rw [← Real.rpow_natCast, Real.rpow_neg h1m_pos.le]
  calc
    cubeBumpConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - cubeGamma d k p) ^ k
      = cubeBumpConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k *
          (1 - cubeGamma d k p) ^ (-(k : ℝ)) := by
        rw [div_eq_mul_inv, hden]
    _ ≤ cubeBumpConst k * ((2 * (cN : ℝ)) ^ k * (n : ℝ) ^ ((k : ℝ) / (d : ℝ))) *
          ((2 : ℝ) ^ k * (1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpowN (cubeBumpConst_pos k).le)
          hinv (Real.rpow_nonneg h1m_pos.le _) ?_
        have := (cubeBumpConst_pos k).le
        positivity
    _ = cubeBumpConst k * ((4 : ℝ) * (cN : ℝ)) ^ k *
          ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
            (n : ℝ) ^ ((k : ℝ) / (d : ℝ))) := by
        rw [show ((4 : ℝ) * (cN : ℝ)) ^ k = (2 * (cN : ℝ)) ^ k * (2 : ℝ) ^ k by
          rw [← mul_pow]; congr 1; ring]
        ring

theorem cube_widthRate_mul_inv_le {d k n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (p q : ℝ≥0∞) :
    widthLowerRate d k p q n *
        ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
          (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ))) ≤ 1 := by
  by_cases hk : k = 0
  · subst hk
    rw [widthLowerRate_def]
    simp
  · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    have hbase : 0 < 1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ) := by positivity
    rw [widthLowerRate_def, ite_eq_right hk]
    have heq :
        (1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (-(k : ℝ)) *
            (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal)) * (n : ℝ) ^ (-((k : ℝ) / (d : ℝ))) *
            ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
              (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ))) = 1 := by
      calc
        (1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (-(k : ℝ)) *
            (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal)) * (n : ℝ) ^ (-((k : ℝ) / (d : ℝ))) *
            ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
              (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ)))
          = ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (-(k : ℝ)) *
              (1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ)) *
            ((d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal)) * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal)) *
            ((n : ℝ) ^ (-((k : ℝ) / (d : ℝ))) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ))) := by ring
        _ = 1 := by
          rw [← Real.rpow_add hbase, neg_add_cancel, Real.rpow_zero,
            ← Real.rpow_add hd_pos, neg_add_cancel, Real.rpow_zero,
            ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, one_mul, one_mul]
    exact heq.le

theorem cube_cellCount_rpow_inv_ge {d n N : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hN_ge : n ≤ N) (hN_le : N ≤ 2 * n) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    (1 / 4 : ℝ) ≤ ((n : ℝ) / (cubeCellCount hd N : ℝ)) ^ (p⁻¹).toReal := by
  have hM_le : cubeCellCount hd N ≤ 4 * n :=
    (cubeCellCount_le_two_mul hd (hn.trans hN_ge)).trans (by omega)
  have hM_pos : (0 : ℝ) < cubeCellCount hd N :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (hn.trans hN_ge) (le_cubeCellCount hd))
  have hratio : (1 / 4 : ℝ) ≤ (n : ℝ) / (cubeCellCount hd N : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hM_pos]
    have hM_le' : (cubeCellCount hd N : ℝ) ≤ (4 : ℝ) * (n : ℝ) := by exact_mod_cast hM_le
    linarith
  have hp_inv_le : (p⁻¹).toReal ≤ 1 := by
    rw [ENNReal.toReal_inv]
    by_cases hp_top : p = ⊤
    · simp [hp_top]
    · exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono hp_top hp)
  calc
    (1 / 4 : ℝ) = (1 / 4 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (1 / 4 : ℝ) ^ (p⁻¹).toReal :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hp_inv_le
    _ ≤ ((n : ℝ) / (cubeCellCount hd N : ℝ)) ^ (p⁻¹).toReal :=
        Real.rpow_le_rpow (by norm_num) hratio ENNReal.toReal_nonneg

/-- Dimension-independent bump scaling constant $S(k, q) > 0$. -/
def cubeSamplingScale (k : ℕ) (q : ℝ≥0∞) : ℝ :=
  (((k : ℝ) + 1) ^ (q⁻¹).toReal * cubeBumpConst k * (8 : ℝ) ^ k)⁻¹

theorem cubeSamplingScale_def (k : ℕ) (q : ℝ≥0∞) :
    cubeSamplingScale k q =
      (((k : ℝ) + 1) ^ (q⁻¹).toReal * cubeBumpConst k * (8 : ℝ) ^ k)⁻¹ := rfl

theorem cubeSamplingScale_pos (k : ℕ) (q : ℝ≥0∞) : 0 < cubeSamplingScale k q := by
  rw [cubeSamplingScale_def]
  have := cubeBumpConst_pos k
  positivity

theorem cubeSamplingScale_le_one (k : ℕ) (q : ℝ≥0∞) : cubeSamplingScale k q ≤ 1 := by
  rw [cubeSamplingScale_def]
  have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (q⁻¹).toReal :=
    Real.one_le_rpow (by linarith) ENNReal.toReal_nonneg
  have hc1 : 1 ≤ cubeBumpConst k := one_le_cubeBumpConst k
  have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hprod : 1 ≤ ((k : ℝ) + 1) ^ (q⁻¹).toReal * cubeBumpConst k * (8 : ℝ) ^ k :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hk1 hc1) h8
  exact inv_le_one_of_one_le₀ hprod

theorem cube_widthLowerRate_le_one {d k n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) (p q : ℝ≥0∞) :
    widthLowerRate d k p q n ≤ 1 := by
  by_cases hk : k = 0
  · rw [widthLowerRate_def]
    simp [hk]
  · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (-(k : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos
        (by linarith [show 0 ≤ (d : ℝ) * (p⁻¹).toReal / (k : ℝ) by positivity])
        (by linarith)
    have h2 : (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hd1
        (neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg k) ENNReal.toReal_nonneg))
    have h3 : (n : ℝ) ^ (-((k : ℝ) / (d : ℝ))) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hn1
        (neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg d)))
    rw [widthLowerRate_def, ite_eq_right hk]
    have h12 : (1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (-(k : ℝ)) *
        (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal)) ≤ 1 :=
      (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (Nat.cast_nonneg d) _)).trans
        (by simpa using h2)
    exact (mul_le_mul_of_nonneg_right h12 (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans
      (by simpa using h3)

end Papers.arxiv_2405_15992

end
