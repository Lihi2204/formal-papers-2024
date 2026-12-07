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

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Papers.arxiv_2405_15992.CubeBumpNorms
public import TauCeti.Analysis.SpecialFunctions.Integrability.Rpow

/-!
# Cube Lower $n$-Width Bounds (`arXiv:2405.15992v2`)

This module proves the finite-dimensional cube lower bounds on sampling nonlinear $n$-widths
(`thm:sampling_width`, Theorem 2.1) and continuous nonlinear $n$-widths (`thm:continous_width`,
Theorem 2.2) over $\Omega = [0, 1]^d$, together with Remark 2.3 and the cube $q < p$ counterexample
to unrestricted $W^{k,q}([0,1]^d) \hookrightarrow L^p([0,1]^d)$ inclusion:

* **Theorem 2.1 (`thm:sampling_width`)**: sampling $n$-width lower bounds `thm_sampling_width_ck`,
  `thm_sampling_width_ckZero`, `thm_sampling_width_ck_sup` (Remark 2.3), `thm_sampling_width_wkp`,
  and `thm_sampling_width_wkp_image` (under the Sobolev embedding regime ensuring continuous
  point evaluation).
* **Cube $q < p$ unboundedness counterexample**: `erratum2_cube_w01_not_memLp_two`, showing
  $x^{-1/2} / 2 \in W^{0,1}((0, 1))$ fails to belong to $L^2((0, 1))$.
* **Theorem 2.2 (`thm:continous_width`)**: Bernstein-width lower bounds
  `thm_continuous_width_wkp_ball`, `thm_continuous_width_wkp_ebound`,
  `thm_continuous_width_wkp` ($p = q$), `thm_continuous_width_wkp_sob` (Sobolev regime),
  `thm_continuous_width_ck`, `thm_continuous_width_ckZero`, and `thm_continuous_width_ck_sup`
  (Remark 2.3).

## Main declarations

* `Papers.«arxiv-2405.15992».thm_sampling_width_ck`,
  `Papers.«arxiv-2405.15992».thm_sampling_width_ckZero`,
  `Papers.«arxiv-2405.15992».thm_sampling_width_ck_sup`,
  `Papers.«arxiv-2405.15992».thm_sampling_width_wkp`,
  `Papers.«arxiv-2405.15992».thm_sampling_width_wkp_image`
* `Papers.«arxiv-2405.15992».erratum2_cube_w01_not_memLp_two`
* `Papers.«arxiv-2405.15992».thm_continuous_width_wkp_ball`,
  `Papers.«arxiv-2405.15992».thm_continuous_width_wkp_ebound`,
  `Papers.«arxiv-2405.15992».thm_continuous_width_wkp`,
  `Papers.«arxiv-2405.15992».thm_continuous_width_wkp_sob`,
  `Papers.«arxiv-2405.15992».thm_continuous_width_ck`,
  `Papers.«arxiv-2405.15992».thm_continuous_width_ckZero`,
  `Papers.«arxiv-2405.15992».thm_continuous_width_ck_sup`

## Source correspondence

* `paper.tex` (`arXiv:2405.15992v2`):
  - Section 2.2.1 (lines 173–192): Theorem 2.1 (`thm:sampling_width`), Theorem 2.2
    (`thm:continous_width`), Remark 2.3.
  - Appendix C.1 (lines 1014–1157): Proofs of Theorems 2.1 and 2.2.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_15992

open MeasureTheory Set TopologicalSpace Filter
open scoped ENNReal NNReal ContDiff Topology

/-! ### Two-Point Collision Construction and Theorem 2.1 (`thm:sampling_width`) -/

private lemma exists_cube_collision_bumps {d k n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (p q : ℝ≥0∞) (hp : 1 ≤ p) (hq : 1 ≤ q) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (z : Fin n → unitCube d) :
    let γ : ℝ := cubeGamma d k p
    let J : ℝ := cubeSamplingScale k q * widthLowerRate d k p q n
    let N : ℕ := 2 * n
    ∃ (f g : C(unitCube d, ℝ)) (β : Fin (cubeCellCount hd N) → ℝ),
      f = sumCubeBumpsCont hd γ (fun _ : Fin (cubeCellCount hd N) ↦ J) ∧
      g = sumCubeBumpsCont hd γ β ∧
      (∀ j, |β j| ≤ J) ∧
      (∀ i : Fin n, f (z i) = g (z i)) ∧
      (∃ T : Finset (Fin (cubeCellCount hd N)), n ≤ T.card ∧ ∀ j ∈ T, β j = -J) ∧
      (q = ⊤ → f ∈ ckZeroCubeUnitBall d k ∧ g ∈ ckZeroCubeUnitBall d k) ∧
      (∃ u ∈ wkpMultiUnitBall d k q,
        (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (unitOpenCube d)]
          sumCubeBumps hd γ (fun _ : Fin (cubeCellCount hd N) ↦ J)) ∧
      (∃ v ∈ wkpMultiUnitBall d k q,
        (TauCeti.Wkp.value k v : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (unitOpenCube d)]
          sumCubeBumps hd γ β) ∧
      ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(k : ℝ)) * J) ≤
        edist (contCubeToLp d p f) (contCubeToLp d p g) ∧
      (1 / 4 : ℝ) * Real.exp (-(k : ℝ)) * J ≤ dist f g := by
  classical
  intro γ J N
  have hN : 1 ≤ N := by omega
  have hγ0 : 0 < γ := cubeGamma_pos hd p hp
  have hγ1 : γ < 1 := cubeGamma_lt_one hd p hp
  have hJ_pos : 0 < J := mul_pos (cubeSamplingScale_pos k q) (widthLowerRate_pos hd hn p q)
  have hder_ck : J * (cubeBumpConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k /
      (1 - γ) ^ k) ≤
      (((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ * (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal)) := by
    have hbound := cube_derivConst_mul_pow_le hd (k := k) (N := N) (n := n) (cN := 2)
      (by simp [N]) (by norm_num) p hp
    rw [show ((4 : ℝ) * ((2 : ℕ) : ℝ)) = 8 by norm_num] at hbound
    have hrate := cube_widthRate_mul_inv_le hd hn (k := k) p q
    calc
      J * (cubeBumpConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k)
        ≤ J * (cubeBumpConst k * (8 : ℝ) ^ k *
            ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
              (n : ℝ) ^ ((k : ℝ) / (d : ℝ)))) :=
          mul_le_mul_of_nonneg_left hbound hJ_pos.le
      _ = (((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ *
            ((cubeBumpConst k * (8 : ℝ) ^ k)⁻¹ * (cubeBumpConst k * (8 : ℝ) ^ k)) *
            (widthLowerRate d k p q n *
              ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
                (n : ℝ) ^ ((k : ℝ) / (d : ℝ)))) := by
          dsimp only [J]
          rw [cubeSamplingScale_def]
          ring
      _ = (((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ *
            (widthLowerRate d k p q n *
              ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
                (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ))) *
              (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal))) := by
          have hpos_c : cubeBumpConst k * (8 : ℝ) ^ k ≠ 0 := by
            have := cubeBumpConst_pos k
            positivity
          rw [inv_mul_cancel₀ hpos_c, mul_one]
          congr 1
          have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
          calc
            widthLowerRate d k p q n *
                ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ)))
              = widthLowerRate d k p q n *
                  ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
                    ((d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) * (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal))) *
                    (n : ℝ) ^ ((k : ℝ) / (d : ℝ))) := by
                rw [← Real.rpow_add hd_pos, add_neg_cancel, Real.rpow_zero, mul_one]
            _ = widthLowerRate d k p q n *
                  ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
                    (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ))) *
                  (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal)) := by ring
      _ ≤ (((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ * (1 * (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal))) := by
          refine mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hrate (Real.rpow_nonneg (Nat.cast_nonneg d) _))
            (by positivity)
      _ = (((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ * (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal)) := by
          rw [one_mul]
  have hder_wkp : ((k : ℝ) + 1) ^ (q⁻¹).toReal * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) *
      (J * (cubeBumpConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k)) ≤ 1 := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hmul := mul_le_mul_of_nonneg_left hder_ck
      (mul_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ (k : ℝ) + 1) (q⁻¹).toReal)
        (Real.rpow_nonneg (Nat.cast_nonneg d) ((k : ℝ) * (q⁻¹).toReal)))
    refine hmul.trans_eq ?_
    have hk1_ne : ((k : ℝ) + 1) ^ (q⁻¹).toReal ≠ 0 := by positivity
    calc
      ((k : ℝ) + 1) ^ (q⁻¹).toReal * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) *
          ((((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ * (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal)))
        = (((k : ℝ) + 1) ^ (q⁻¹).toReal * (((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹) *
            ((d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) * (d : ℝ) ^ (-((k : ℝ) * (q⁻¹).toReal))) := by ring
      _ = 1 := by
        rw [mul_inv_cancel₀ hk1_ne, ← Real.rpow_add hd_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  let hit : Finset (Fin (cubeCellCount hd N)) :=
    Finset.univ.image fun i : Fin n ↦
      if hex : ∃ j : Fin (cubeCellCount hd N), (z i).1 ∈ openSubBox hd j
      then Classical.choose hex
      else ⟨0, lt_of_lt_of_le hN (le_cubeCellCount hd)⟩
  let T : Finset (Fin (cubeCellCount hd N)) := Finset.univ \ hit
  have hT_card : n ≤ T.card := by
    have hhit_le : hit.card ≤ n :=
      Finset.card_image_le.trans_eq (Finset.card_fin n)
    have huniv_card : 2 * n ≤ (Finset.univ : Finset (Fin (cubeCellCount hd N))).card := by
      simpa [Finset.card_fin, N] using le_cubeCellCount hd (N := N)
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ hit)]
    omega
  let β : Fin (cubeCellCount hd N) → ℝ := fun j ↦ if j ∈ hit then J else -J
  have hβ_bd : ∀ j, |β j| ≤ J := fun j ↦ by
    by_cases hj : j ∈ hit <;> simp [β, hj, abs_of_pos hJ_pos]
  let f : C(unitCube d, ℝ) := sumCubeBumpsCont hd γ (fun _ : Fin (cubeCellCount hd N) ↦ J)
  let g : C(unitCube d, ℝ) := sumCubeBumpsCont hd γ β
  have hfg_eq : ∀ i : Fin n, f (z i) = g (z i) := by
    intro i
    change sumCubeBumps hd γ (fun _ : Fin (cubeCellCount hd N) ↦ J) (z i).1 =
      sumCubeBumps hd γ β (z i).1
    by_cases hex : ∃ j : Fin (cubeCellCount hd N), (z i).1 ∈ openSubBox hd j
    · obtain ⟨j₀, hj₀⟩ := hex
      have hex' : ∃ j : Fin (cubeCellCount hd N), (z i).1 ∈ openSubBox hd j := ⟨j₀, hj₀⟩
      set jc := Classical.choose hex'
      have hspec : (z i).1 ∈ openSubBox hd jc := Classical.choose_spec hex'
      have hj_hit : jc ∈ hit := by
        refine Finset.mem_image.mpr ⟨i, Finset.mem_univ i, ?_⟩
        rw [dite_eq_left_of_eq_true (eq_true hex')]
      rw [sumCubeBumps_eq_on_openSubBox hd hN hγ1 (fun _ : Fin (cubeCellCount hd N) ↦ J) jc hspec,
        sumCubeBumps_eq_on_openSubBox hd hN hγ1 β jc hspec]
      simp [β, hj_hit]
    · push Not at hex
      have hf0 : sumCubeBumps hd γ (fun _ : Fin (cubeCellCount hd N) ↦ J) (z i).1 = 0 := by
        rw [sumCubeBumps_def]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [shiftedCubeBump_eq_zero_of_notMem hd hN hγ1 j (hex j), mul_zero]
      have hg0 : sumCubeBumps hd γ β (z i).1 = 0 := by
        rw [sumCubeBumps_def]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [shiftedCubeBump_eq_zero_of_notMem hd hN hγ1 j (hex j), mul_zero]
      rw [hf0, hg0]
  have hT_val : ∀ j ∈ T, β j = -J := fun j hj ↦ ite_eq_right (Finset.mem_sdiff.mp hj).2
  have hdiff_cont : f - g = sumCubeBumpsCont hd γ (fun j ↦ J - β j) := by
    ext x
    change sumCubeBumps hd γ (fun _ : Fin (cubeCellCount hd N) ↦ J) x.1 -
        sumCubeBumps hd γ β x.1 = sumCubeBumps hd γ (fun j ↦ J - β j) x.1
    rw [sumCubeBumps_def, sumCubeBumps_def, sumCubeBumps_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hed : ENNReal.ofReal ((1 / 4 : ℝ) * Real.exp (-(k : ℝ)) * J) ≤
      edist (contCubeToLp d p f) (contCubeToLp d p g) := by
    rw [Lp.edist_def]
    have hae : ((contCubeToLp d p f : EuclideanSpace ℝ (Fin d) → ℝ) -
          (contCubeToLp d p g : EuclideanSpace ℝ (Fin d) → ℝ))
        =ᵐ[volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))]
        sumCubeBumps hd γ (fun j ↦ J - β j) := by
      filter_upwards [contCubeToLp_ae_eq (d := d) p f, contCubeToLp_ae_eq (d := d) p g,
        ae_restrict_mem (unitOpenCube d).isOpen.measurableSet] with x hfx hgx hxU
      have hxC : x ∈ unitCube d := unitOpenCube_subset_unitCube d hxU
      rw [Pi.sub_apply, hfx, hgx, clampUnitCube_eq_self hxC]
      exact congrFun (congrArg (fun φ : C(unitCube d, ℝ) ↦ fun y : unitCube d ↦ φ y) hdiff_cont)
        ⟨x, hxC⟩
    rw [eLpNorm_congr_ae hae]
    have hT_ne : T.Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (Nat.zero_lt_of_ne_zero (by omega)) hT_card)
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · obtain ⟨j₀, hj₀⟩ := hT_ne
      have hge := eLpNorm_sumCubeBumps_ge_top hd hN hγ0 hγ1 (fun j ↦ J - β j) j₀
      have hval : |J - β j₀| = 2 * J := by
        rw [hT_val j₀ hj₀, sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]
      rw [hval] at hge
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) hge
      have hexp : Real.exp (-(k : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
      have hge := eLpNorm_sumCubeBumps_ge_fin hd hN hγ0 hγ1 hp hp_top (fun j ↦ J - β j) T
      have hsum_val : (∑ j ∈ T, |J - β j| ^ p.toReal) = (T.card : ℝ) * (2 * J) ^ p.toReal := by
        calc
          (∑ j ∈ T, |J - β j| ^ p.toReal) = ∑ _j ∈ T, (2 * J) ^ p.toReal := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [hT_val j hj, sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]
          _ = (T.card : ℝ) * (2 * J) ^ p.toReal := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [hsum_val, Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (by positivity) _),
        ← Real.rpow_mul (by positivity), ENNReal.toReal_inv, mul_inv_cancel₀ hp_pos.ne',
        Real.rpow_one] at hge
      have hrate_ge : (1 / 4 : ℝ) * Real.exp (-(k : ℝ)) * J ≤
          (γ ^ d / (cubeCellCount hd N : ℝ)) ^ (p⁻¹).toReal *
            ((T.card : ℝ) ^ (p⁻¹).toReal * (2 * J)) := by
        have hM_pos : (0 : ℝ) < cubeCellCount hd N :=
          Nat.cast_pos.mpr (lt_of_lt_of_le hN (le_cubeCellCount hd))
        have hsplit : (γ ^ d / (cubeCellCount hd N : ℝ)) ^ (p⁻¹).toReal *
              ((T.card : ℝ) ^ (p⁻¹).toReal * (2 * J)) =
            (γ ^ d) ^ (p⁻¹).toReal * ((T.card : ℝ) / (cubeCellCount hd N : ℝ)) ^ (p⁻¹).toReal *
              (2 * J) := by
          rw [Real.div_rpow (pow_nonneg hγ0.le d) hM_pos.le,
            Real.div_rpow (Nat.cast_nonneg _) hM_pos.le]
          ring
        have hgam := cubeGamma_rpow_inv_ge hd (k := k) p hp
        have hcell := cube_cellCount_rpow_inv_ge hd hn (N := N) (by omega) (by omega) p hp
        have hT_div : (n : ℝ) / (cubeCellCount hd N : ℝ) ≤
            (T.card : ℝ) / (cubeCellCount hd N : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hT_card) hM_pos.le
        have hcell' : (1 / 4 : ℝ) ≤ ((T.card : ℝ) / (cubeCellCount hd N : ℝ)) ^ (p⁻¹).toReal :=
          hcell.trans (Real.rpow_le_rpow (by positivity) hT_div ENNReal.toReal_nonneg)
        rw [hsplit]
        calc
          (1 / 4 : ℝ) * Real.exp (-(k : ℝ)) * J
            = ((1 / 2 : ℝ) * Real.exp (-(k : ℝ))) * (1 / 4 : ℝ) * (2 * J) := by ring
          _ ≤ (γ ^ d) ^ (p⁻¹).toReal *
                ((T.card : ℝ) / (cubeCellCount hd N : ℝ)) ^ (p⁻¹).toReal * (2 * J) := by
              refine mul_le_mul (mul_le_mul hgam hcell' (by norm_num) ?_) le_rfl
                (by positivity) ?_
              · exact Real.rpow_nonneg (pow_nonneg hγ0.le d) _
              · exact mul_nonneg (Real.rpow_nonneg (pow_nonneg hγ0.le d) _)
                  (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hM_pos.le) _)
      rw [← ENNReal.toReal_inv] at hge
      exact (ENNReal.ofReal_le_ofReal hrate_ge).trans hge
  have hdist_sup : (1 / 4 : ℝ) * Real.exp (-(k : ℝ)) * J ≤ dist f g := by
    have hT_ne : T.Nonempty :=
      Finset.card_pos.mp (lt_of_lt_of_le (Nat.zero_lt_of_ne_zero (by omega)) hT_card)
    obtain ⟨j₀, hj₀⟩ := hT_ne
    have hsup := norm_sumCubeBumpsCont_ge hd hN hγ0 hγ1 (fun j ↦ J - β j) j₀
    have hval : |J - β j₀| = 2 * J := by
      rw [hT_val j₀ hj₀, sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity)]
    rw [hval, ← hdiff_cont, ← dist_eq_norm] at hsup
    have hexp : Real.exp (-(k : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  refine ⟨f, g, β, rfl, rfl, hβ_bd, hfg_eq, ⟨T, hT_card, hT_val⟩, ?_, ?_, ?_, hed, hdist_sup⟩
  · rintro rfl
    have hder1 : J * (cubeBumpConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k /
        (1 - γ) ^ k) ≤ 1 := by
      refine hder_ck.trans ?_
      simp [ENNReal.inv_top]
    exact ⟨shiftedCubeBump_sum_mem_ckZeroCubeUnitBall hd hN hγ0 hγ1 hJ_pos.le
        (fun _ ↦ le_of_eq (abs_of_pos hJ_pos)) hder1,
      shiftedCubeBump_sum_mem_ckZeroCubeUnitBall hd hN hγ0 hγ1 hJ_pos.le hβ_bd hder1⟩
  · exact shiftedCubeBump_sum_mem_wkpMultiUnitBall hd hN hγ0 hγ1 q hJ_pos.le
      (fun _ ↦ le_of_eq (abs_of_pos hJ_pos)) hder_wkp
  · exact shiftedCubeBump_sum_mem_wkpMultiUnitBall hd hN hγ0 hγ1 q hJ_pos.le hβ_bd hder_wkp

/-- For every $k \in \mathbb{N}$, there exists $Q = Q(k) > 0$ such that for all $d \ge 1$,
$n \ge 1$, and $1 \le p \le \infty$,
$s_n(\mathcal{U}(C^k([0, 1]^d)))_{L^p} \ge Q \cdot (1 + d/(kp))^{-k} n^{-k/d}$. -/
theorem thm_sampling_width_ck (k : ℕ) :
    ∃ Q > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      ∀ (p : ℝ≥0∞), 1 ≤ p → [Fact (1 ≤ p)] →
        Q * widthLowerRate d k p ⊤ n ≤
          samplingNonlinearWidth (contCubeToLp d p '' ckCubeUnitBall d k) pointEvalWkp n := by
  refine ⟨(1 / 8 : ℝ) * Real.exp (-(k : ℝ)) * cubeSamplingScale k ⊤, ?_, ?_⟩
  · have := cubeSamplingScale_pos k ⊤
    have := Real.exp_pos (-(k : ℝ))
    positivity
  · intro d n hd hn p hp _
    refine le_samplingNonlinearWidth_of_collision_pair (isBounded_contCubeToLp_ckCubeUnitBall d k p)
      fun z ↦ ?_
    obtain ⟨f, g, _, -, -, -, hfg_eq, -, hck, -, -, hed, -⟩ :=
      exists_cube_collision_bumps hd hn p ⊤ hp le_top z
    obtain ⟨hf_ck0, hg_ck0⟩ := hck rfl
    refine ⟨contCubeToLp d p f, ⟨f, ckZeroCubeUnitBall_subset_ckCubeUnitBall d k hf_ck0, rfl⟩,
      contCubeToLp d p g, ⟨g, ckZeroCubeUnitBall_subset_ckCubeUnitBall d k hg_ck0, rfl⟩,
      fun i ↦ ?_, ?_⟩
    · rw [pointEvalWkp_contCubeToLp, pointEvalWkp_contCubeToLp, hfg_eq i]
    · rw [Lp.edist_dist] at hed
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
      rw [ENNReal.toReal_ofReal dist_nonneg] at hle
      have hnonneg : 0 ≤ (1 / 4 : ℝ) * Real.exp (-(k : ℝ)) *
          (cubeSamplingScale k ⊤ * widthLowerRate d k p ⊤ n) := by
        have := cubeSamplingScale_pos k ⊤
        have := widthLowerRate_pos hd hn p ⊤ (k := k)
        have := Real.exp_pos (-(k : ℝ))
        positivity
      rw [ENNReal.toReal_ofReal hnonneg] at hle
      linarith

/-- Sampling nonlinear $n$-width lower bound on
$\mathcal{U}(C^k_0([0, 1]^d)) \subseteq \mathcal{U}(C^k([0, 1]^d))$ in $L^p((0, 1)^d)$. -/
theorem thm_sampling_width_ckZero (k : ℕ) :
    ∃ Q > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      ∀ (p : ℝ≥0∞), 1 ≤ p → [Fact (1 ≤ p)] →
        Q * widthLowerRate d k p ⊤ n ≤
          samplingNonlinearWidth (contCubeToLp d p '' ckZeroCubeUnitBall d k) pointEvalWkp n := by
  refine ⟨(1 / 8 : ℝ) * Real.exp (-(k : ℝ)) * cubeSamplingScale k ⊤, ?_, ?_⟩
  · have := cubeSamplingScale_pos k ⊤
    have := Real.exp_pos (-(k : ℝ))
    positivity
  · intro d n hd hn p hp _
    refine le_samplingNonlinearWidth_of_collision_pair
      (isBounded_contCubeToLp_ckZeroCubeUnitBall d k p) fun z ↦ ?_
    obtain ⟨f, g, _, -, -, -, hfg_eq, -, hck, -, -, hed, -⟩ :=
      exists_cube_collision_bumps hd hn p ⊤ hp le_top z
    obtain ⟨hf_ck0, hg_ck0⟩ := hck rfl
    refine ⟨contCubeToLp d p f, ⟨f, hf_ck0, rfl⟩,
      contCubeToLp d p g, ⟨g, hg_ck0, rfl⟩, fun i ↦ ?_, ?_⟩
    · rw [pointEvalWkp_contCubeToLp, pointEvalWkp_contCubeToLp, hfg_eq i]
    · rw [Lp.edist_dist] at hed
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
      rw [ENNReal.toReal_ofReal dist_nonneg] at hle
      have hnonneg : 0 ≤ (1 / 4 : ℝ) * Real.exp (-(k : ℝ)) *
          (cubeSamplingScale k ⊤ * widthLowerRate d k p ⊤ n) := by
        have := cubeSamplingScale_pos k ⊤
        have := widthLowerRate_pos hd hn p ⊤ (k := k)
        have := Real.exp_pos (-(k : ℝ))
        positivity
      rw [ENNReal.toReal_ofReal hnonneg] at hle
      linarith

/-- Sampling width of $\mathcal{U}(C^k([0,1]^d))$ in $C([0,1]^d)$: there exists
$Q = Q(k) > 0$ independent of $d$ and $n$ such that
$s_n(\mathcal{U}(C^k([0, 1]^d)))_{C([0,1]^d)} \ge Q \cdot n^{-k/d}$. -/
theorem thm_sampling_width_ck_sup (k : ℕ) :
    ∃ Q > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      Q * widthLowerRate d k ⊤ ⊤ n ≤
        samplingNonlinearWidth (ckCubeUnitBall d k) (fun g z ↦ g z) n := by
  refine ⟨(1 / 8 : ℝ) * Real.exp (-(k : ℝ)) * cubeSamplingScale k ⊤, ?_, ?_⟩
  · have := cubeSamplingScale_pos k ⊤
    have := Real.exp_pos (-(k : ℝ))
    positivity
  · intro d n hd hn
    refine le_samplingNonlinearWidth_of_collision_pair (isBounded_ckCubeUnitBall d k) fun z ↦ ?_
    obtain ⟨f, g, _, -, -, -, hfg_eq, -, hck, -, -, -, hdist_sup⟩ :=
      exists_cube_collision_bumps hd hn ⊤ ⊤ le_top le_top z
    obtain ⟨hf_ck0, hg_ck0⟩ := hck rfl
    refine ⟨f, ckZeroCubeUnitBall_subset_ckCubeUnitBall d k hf_ck0,
      g, ckZeroCubeUnitBall_subset_ckCubeUnitBall d k hg_ck0, hfg_eq, ?_⟩
    linarith

/-- For every $k \in \mathbb{N}$ and $1 \le q \le \infty$, there exists $Q = Q(k, q) > 0$
independent of $d, p, n$ such that in the Sobolev embedding regime ensuring continuous
representatives ($k > d / q$ if $1 < q < \infty$, $k \ge 1$ if $q = \infty$, or $k \ge d$ if
$q = 1$),
$s_n(\mathcal{U}(W^{k,q}((0, 1)^d)))_{L^p} \ge Q \cdot \text{widthLowerRate}(d, k, p, q, n)$
for all $1 \le p \le \infty$. -/
theorem thm_sampling_width_wkp (k : ℕ) (q : ℝ≥0∞) (hq : 1 ≤ q) [Fact (1 ≤ q)] :
    ∃ Q > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      ((1 < q ∧ q ≠ ⊤ ∧ (d : ℝ) < (k : ℝ) * q.toReal) ∨
        (q = ⊤ ∧ 1 ≤ k) ∨ (q = 1 ∧ d ≤ k)) →
      ∀ (p : ℝ≥0∞), 1 ≤ p → [Fact (1 ≤ p)] →
        Q * widthLowerRate d k p q n ≤
          samplingNonlinearWidth (wkpUnitBallLp d k q p) pointEvalWkp n := by
  refine ⟨(1 / 8 : ℝ) * Real.exp (-(k : ℝ)) * cubeSamplingScale k q, ?_, ?_⟩
  · have := cubeSamplingScale_pos k q
    have := Real.exp_pos (-(k : ℝ))
    positivity
  · intro d n hd hn hsob p hp _
    refine le_samplingNonlinearWidth_of_collision_pair
      (isBounded_wkpUnitBallLp_of_continuous_rep hd hsob) fun z ↦ ?_
    obtain ⟨f, g, β, hf_eq, hg_eq, -, hfg_eq, -, -, ⟨u, hu, hu_ae⟩, ⟨v, hv, hv_ae⟩, hed, -⟩ :=
      exists_cube_collision_bumps hd hn p q hp hq z
    have hfu : (contCubeToLp d p f : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (unitOpenCube d)] TauCeti.Wkp.value k u := by
      filter_upwards [contCubeToLp_ae_eq (d := d) p f, hu_ae,
        ae_restrict_mem (unitOpenCube d).isOpen.measurableSet] with x hfx hux hxU
      rw [hfx, hux, clampUnitCube_eq_self (unitOpenCube_subset_unitCube d hxU), hf_eq]
      rfl
    have hgv : (contCubeToLp d p g : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (unitOpenCube d)] TauCeti.Wkp.value k v := by
      filter_upwards [contCubeToLp_ae_eq (d := d) p g, hv_ae,
        ae_restrict_mem (unitOpenCube d).isOpen.measurableSet] with x hgx hvx hxU
      rw [hgx, hvx, clampUnitCube_eq_self (unitOpenCube_subset_unitCube d hxU), hg_eq]
      rfl
    refine ⟨contCubeToLp d p f, ⟨u, hu, hfu⟩, contCubeToLp d p g, ⟨v, hv, hgv⟩,
      fun i ↦ ?_, ?_⟩
    · rw [pointEvalWkp_contCubeToLp, pointEvalWkp_contCubeToLp, hfg_eq i]
    · rw [Lp.edist_dist] at hed
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
      rw [ENNReal.toReal_ofReal dist_nonneg] at hle
      have hnonneg : 0 ≤ (1 / 4 : ℝ) * Real.exp (-(k : ℝ)) *
          (cubeSamplingScale k q * widthLowerRate d k p q n) := by
        have := cubeSamplingScale_pos k q
        have := widthLowerRate_pos hd hn p q (k := k)
        have := Real.exp_pos (-(k : ℝ))
        positivity
      rw [ENNReal.toReal_ofReal hnonneg] at hle
      linarith

/-- Image-carrier corollary of `thm_sampling_width_wkp` on
`wkpToLp d k q p '' wkpMultiUnitBall d k q`. -/
theorem thm_sampling_width_wkp_image (k : ℕ) (q : ℝ≥0∞) (hq : 1 ≤ q) [Fact (1 ≤ q)] :
    ∃ Q > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      ((1 < q ∧ q ≠ ⊤ ∧ (d : ℝ) < (k : ℝ) * q.toReal) ∨
        (q = ⊤ ∧ 1 ≤ k) ∨ (q = 1 ∧ d ≤ k)) →
      ∀ (p : ℝ≥0∞), 1 ≤ p → [Fact (1 ≤ p)] →
        Q * widthLowerRate d k p q n ≤
          samplingNonlinearWidth (wkpToLp d k q p '' wkpMultiUnitBall d k q) pointEvalWkp n := by
  refine ⟨(1 / 8 : ℝ) * Real.exp (-(k : ℝ)) * cubeSamplingScale k q, ?_, ?_⟩
  · have := cubeSamplingScale_pos k q
    have := Real.exp_pos (-(k : ℝ))
    positivity
  · intro d n hd hn hsob p hp _
    refine le_samplingNonlinearWidth_of_collision_pair
      (isBounded_wkpToLp_wkpMultiUnitBall d k (Or.inr ⟨hd, hsob⟩)) fun z ↦ ?_
    obtain ⟨f, g, β, hf_eq, hg_eq, -, hfg_eq, -, -, ⟨u, hu, hu_ae⟩, ⟨v, hv, hv_ae⟩, hed, -⟩ :=
      exists_cube_collision_bumps hd hn p q hp hq z
    have hfu_eq : wkpToLp d k q p u = contCubeToLp d p f :=
      wkpToLp_eq_contCubeToLp_of_continuous_rep hd hsob u (by
        filter_upwards [hu_ae, ae_restrict_mem (unitOpenCube d).isOpen.measurableSet]
          with x hux hxU
        rw [hux, clampUnitCube_eq_self (unitOpenCube_subset_unitCube d hxU), hf_eq]
        rfl)
    have hgv_eq : wkpToLp d k q p v = contCubeToLp d p g :=
      wkpToLp_eq_contCubeToLp_of_continuous_rep hd hsob v (by
        filter_upwards [hv_ae, ae_restrict_mem (unitOpenCube d).isOpen.measurableSet]
          with x hvx hxU
        rw [hvx, clampUnitCube_eq_self (unitOpenCube_subset_unitCube d hxU), hg_eq]
        rfl)
    refine ⟨wkpToLp d k q p u, ⟨u, hu, rfl⟩, wkpToLp d k q p v, ⟨v, hv, rfl⟩,
      fun i ↦ ?_, ?_⟩
    · rw [hfu_eq, hgv_eq, pointEvalWkp_contCubeToLp, pointEvalWkp_contCubeToLp, hfg_eq i]
    · rw [hfu_eq, hgv_eq]
      rw [Lp.edist_dist] at hed
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hed
      rw [ENNReal.toReal_ofReal dist_nonneg] at hle
      have hnonneg : 0 ≤ (1 / 4 : ℝ) * Real.exp (-(k : ℝ)) *
          (cubeSamplingScale k q * widthLowerRate d k p q n) := by
        have := cubeSamplingScale_pos k q
        have := widthLowerRate_pos hd hn p q (k := k)
        have := Real.exp_pos (-(k : ℝ))
        positivity
      rw [ENNReal.toReal_ofReal hnonneg] at hle
      linarith

/-! ### Cube $q < p$ Counterexample (`W^{0,1}((0,1)) \not\subseteq L^2((0,1))`) -/

private noncomputable def coord0MeasurableEquiv : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma coord0MeasurableEquiv_apply (x : EuclideanSpace ℝ (Fin 1)) :
    coord0MeasurableEquiv x = x 0 := rfl

private lemma measurePreserving_coord0_unitOpenCube1 :
    MeasurePreserving coord0MeasurableEquiv
      (volume.restrict (unitOpenCube 1 : Set (EuclideanSpace ℝ (Fin 1))))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hpre : coord0MeasurableEquiv ⁻¹' (Set.Ioo (0 : ℝ) 1) =
      (unitOpenCube 1 : Set (EuclideanSpace ℝ (Fin 1))) := by
    ext x
    simp [coord0MeasurableEquiv_apply, Fin.forall_fin_one]
  have hmp_base : MeasurePreserving coord0MeasurableEquiv volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))
  rw [← hpre]
  exact hmp_base.restrict_preimage measurableSet_Ioo

/-- Cube counterexample at $d = 1, k = 0, q = 1, p = 2$:
$f(x) = \frac{1}{2} x_0^{-1/2}$ satisfies
$f \in \mathcal{U}(W^{0,1}((0, 1))) = \mathcal{U}(L^1((0, 1)))$, yet
$f \notin L^2((0, 1))$. -/
theorem erratum2_cube_w01_not_memLp_two :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      (∃ u ∈ wkpMultiUnitBall 1 0 1,
        (TauCeti.Wkp.value 0 u : EuclideanSpace ℝ (Fin 1) → ℝ)
          =ᵐ[volume.restrict (unitOpenCube 1)] f) ∧
      ¬ MemLp f 2 (volume.restrict (unitOpenCube 1 : Set (EuclideanSpace ℝ (Fin 1)))) := by
  let φ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ φ (x 0)
  have hf_eq_comp : f = φ ∘ coord0MeasurableEquiv := rfl
  have hφ_mem : MemLp φ 1 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    have h1 := (TauCeti.memLp_rpow_neg_restrict_Ioo (a := (1 / 2 : ℝ)) (c := 1) (p := 1)
      zero_lt_one (by simp) (by norm_num)).const_smul (1 / 2 : ℝ)
    rwa [show ((1 / 2 : ℝ) • fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) = φ from rfl] at h1
  have hf_mem : MemLp f 1 (volume.restrict (unitOpenCube 1 : Set (EuclideanSpace ℝ (Fin 1)))) :=
    hf_eq_comp ▸ hφ_mem.comp_measurePreserving measurePreserving_coord0_unitOpenCube1
  let u : TauCeti.Wkp volume (unitOpenCube 1) 1 0 := hf_mem.toLp f
  have hu_ae : (TauCeti.Wkp.value 0 u : EuclideanSpace ℝ (Fin 1) → ℝ)
      =ᵐ[volume.restrict (unitOpenCube 1)] f := by
    rw [TauCeti.Wkp.value_zero]
    exact hf_mem.coeFn_toLp
  have hf_int_one : ∫ x in (unitOpenCube 1 : Set (EuclideanSpace ℝ (Fin 1))), |f x| = 1 := by
    have hcomp : ∫ x in (unitOpenCube 1 : Set (EuclideanSpace ℝ (Fin 1))), |f x| =
        ∫ t in Set.Ioo (0 : ℝ) 1, |φ t| := by
      simpa [f, coord0MeasurableEquiv_apply] using
        measurePreserving_coord0_unitOpenCube1.integral_comp' (fun t ↦ |φ t|)
    rw [hcomp]
    have hioo : ∫ t in Set.Ioo (0 : ℝ) 1, |φ t| = ∫ t in Set.Ioo (0 : ℝ) 1, φ t := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      rw [abs_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg ht.1.le _))]
    rw [hioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    have hrpow : ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) = 2 := by
      rw [integral_rpow (Or.inl (by norm_num))]
      norm_num
    have hmul : ∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) =
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (-(1 / 2 : ℝ)) :=
      intervalIntegral.integral_const_mul _ _
    dsimp [φ]
    rw [hmul, hrpow]
    norm_num
  have hu_eLp : eLpNorm f 1 (volume.restrict (unitOpenCube 1 : Set _)) = 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf_mem.aestronglyMeasurable]
    have hf_int : IntegrableOn f (unitOpenCube 1 : Set _) := memLp_one_iff_integrable.mp hf_mem
    have h_of : ENNReal.ofReal (∫ x in (unitOpenCube 1 : Set _), ‖f x‖) =
        ∫⁻ x in (unitOpenCube 1 : Set _), ‖f x‖ₑ :=
      ofReal_integral_norm_eq_lintegral_eNorm hf_int
    rw [← h_of]
    simp only [Real.norm_eq_abs] at hf_int_one ⊢
    rw [hf_int_one, ENNReal.ofReal_one]
  let D : (Fin 1 → ℕ) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ f
  have hD_weak : HasWeakMultiDeriv 0 (unitOpenCube 1) (TauCeti.Wkp.value 0 u) D := by
    rw [hasWeakMultiDeriv_iff]
    refine ⟨hu_ae.symm, fun ν hν φt hφt _ _ ↦ ?_⟩
    have hν0 : ν = 0 := by
      funext i
      rw [mem_multiIndexFinset_iff, multiIndexLen_def, Fin.sum_univ_one] at hν
      fin_cases i
      change ν 0 = 0
      omega
    subst hν0
    rw [multiPartialDeriv_zero, multiIndexLen_zero, pow_zero, one_mul]
    refine setIntegral_congr_ae (unitOpenCube 1).isOpen.measurableSet ?_
    filter_upwards [ae_imp_of_ae_restrict hu_ae] with x hx hxU
    rw [hx hxU]
  have hu_mem : u ∈ wkpMultiUnitBall 1 0 1 := by
    rw [mem_wkpMultiUnitBall_iff]
    refine ⟨D, fun _ _ ↦ hf_mem, hD_weak, ?_⟩
    rw [multiDerivSobolevENorm_def]
    simp only [ENNReal.one_ne_top, ENNReal.toReal_one, div_one, ENNReal.rpow_one]
    have hsingle : multiIndexFinset 1 0 = {0} := by
      ext ν
      simp only [mem_multiIndexFinset_iff, Finset.mem_singleton]
      constructor
      · intro hlen
        funext i
        rw [multiIndexLen_def, Fin.sum_univ_one] at hlen
        fin_cases i
        change ν 0 = 0
        omega
      · rintro rfl
        simp
    rw [hsingle, Finset.sum_singleton]
    exact hu_eLp.le
  refine ⟨f, ⟨u, hu_mem, hu_ae⟩, fun hf2 ↦ ?_⟩
  have hφ_mem2 : MemLp φ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    rw [memLp_iff, ← eLpNorm_comp_measurePreserving hφ_mem.aestronglyMeasurable
      measurePreserving_coord0_unitOpenCube1]
    exact hf2.eLpNorm_lt_top
  have hinv_int : IntegrableOn (fun t : ℝ ↦ t ^ (-1 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
    have hφ_sq : Integrable (fun t : ℝ ↦ φ t ^ 2) (volume.restrict (Set.Ioo 0 1)) :=
      hφ_mem2.integrable_sq
    have hmul : IntegrableOn (fun t : ℝ ↦ (4 : ℝ) * φ t ^ 2) (Set.Ioo 0 1) :=
      MeasureTheory.Integrable.const_mul hφ_sq (4 : ℝ)
    refine hmul.congr_fun ?_ measurableSet_Ioo
    intro t ht
    dsimp [φ]
    rw [mul_pow, ← mul_assoc, show (4 : ℝ) * (1 / 2 : ℝ) ^ 2 = 1 by norm_num, one_mul,
      ← Real.rpow_natCast (t ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul ht.1.le]
    norm_num
  have hnot := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := (-1 : ℝ)) zero_lt_one).mp hinv_int
  linarith

/-! ### Theorem 2.2 (`thm:continous_width`) Bernstein-Width Lower Bounds -/

private lemma cube_bernstein_subspace_base {d k n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (p : ℝ≥0∞) (hp : 1 ≤ p) [Fact (1 ≤ p)] :
    let γ : ℝ := cubeGamma d k p
    let N : ℕ := n + 1
    let M : ℕ := cubeCellCount hd N
    let cpad : EuclideanSpace ℝ (Fin (n + 1)) → Fin M → ℝ :=
      fun α j ↦ if hj : j.1 < n + 1 then α ⟨j.1, hj⟩ else 0
    ∃ (T : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
        Lp ℝ p (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))))),
      (∀ α : EuclideanSpace ℝ (Fin (n + 1)),
        T α = contCubeToLp d p (sumCubeBumpsCont hd γ (cpad α))) ∧
      (∀ α : EuclideanSpace ℝ (Fin (n + 1)), α ≠ 0 → 0 < ‖T α‖) ∧
      (∀ α : EuclideanSpace ℝ (Fin (n + 1)), ∀ j : Fin (n + 1),
        |α j| ≤ 2 * Real.exp (k : ℝ) * (M : ℝ) ^ (p⁻¹).toReal * ‖T α‖) ∧
      (∀ (q : ℝ≥0∞), 1 ≤ q → q ≠ ⊤ → q ≤ p →
        ∀ α : EuclideanSpace ℝ (Fin (n + 1)),
          (∑ j : Fin (n + 1), |α j| ^ q.toReal) ^ (q⁻¹).toReal ≤
            2 * Real.exp (k : ℝ) * (M : ℝ) ^ (q⁻¹).toReal * ‖T α‖) := by
  intro γ N M cpad
  let emb : Fin (n + 1) → Fin M := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 (le_cubeCellCount hd)⟩
  have hN : 1 ≤ N := by omega
  have hγ0 : 0 < γ := cubeGamma_pos hd p hp
  have hγ1 : γ < 1 := cubeGamma_lt_one hd p hp
  have hM_ge : n + 1 ≤ M := le_cubeCellCount hd (N := N)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le hN hM_ge)
  let bFun : Fin (n + 1) → C(unitCube d, ℝ) := fun j ↦
    ⟨fun x ↦ shiftedCubeBump hd γ (emb j) x.1,
      (contDiff_shiftedCubeBump hd γ (emb j) (n := (⊤ : ℕ∞))).continuous.comp
        continuous_subtype_val⟩
  let basisLp : Fin (n + 1) →
      Lp ℝ p (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))) :=
    fun j ↦ contCubeToLp d p (bFun j)
  let T : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
      Lp ℝ p (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))) :=
    { toFun := fun α ↦ ∑ j : Fin (n + 1), α j • basisLp j
      map_add' := fun α β ↦ by simp [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c α ↦ by simp [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
  have hT_cont : ∀ α : EuclideanSpace ℝ (Fin (n + 1)),
      T α = contCubeToLp d p (sumCubeBumpsCont hd γ (cpad α)) := by
    intro α
    have hsum_eq := sum_shiftedCubeBump_eq_sumCubeBumpsCont hd γ hM_ge bFun (fun _ _ ↦ rfl) α
    change (∑ j : Fin (n + 1), α j • contCubeToLp d p (bFun j)) =
      contCubeToLp d p (sumCubeBumpsCont hd γ (cpad α))
    rw [← hsum_eq, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul]
  have hnorm_formula : ∀ α : EuclideanSpace ℝ (Fin (n + 1)),
      ‖T α‖ = (eLpNorm (sumCubeBumps hd γ (cpad α)) p
        (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))))).toReal ∧
      eLpNorm (sumCubeBumps hd γ (cpad α)) p
        (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))) ≠ ⊤ := by
    intro α
    have hae : (contCubeToLp d p (sumCubeBumpsCont hd γ (cpad α)) :
          EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (unitOpenCube d)] sumCubeBumps hd γ (cpad α) := by
      filter_upwards [contCubeToLp_ae_eq (d := d) p (sumCubeBumpsCont hd γ (cpad α)),
        ae_restrict_mem (unitOpenCube d).isOpen.measurableSet] with x hx hxU
      rw [hx, clampUnitCube_eq_self (unitOpenCube_subset_unitCube d hxU), sumCubeBumpsCont_apply]
    refine ⟨?_, ?_⟩
    · rw [hT_cont α, Lp.norm_def, eLpNorm_congr_ae hae]
    · rw [← eLpNorm_congr_ae hae, ← hT_cont α]
      exact Lp.eLpNorm_ne_top _
  have hinv_gam : ((γ ^ d) ^ (p⁻¹).toReal)⁻¹ ≤ 2 * Real.exp (k : ℝ) := by
    have hgam := cubeGamma_rpow_inv_ge hd (k := k) p hp
    calc
      ((γ ^ d) ^ (p⁻¹).toReal)⁻¹ ≤ ((1 / 2 : ℝ) * Real.exp (-(k : ℝ)))⁻¹ :=
        inv_anti₀ (by positivity) hgam
      _ = 2 * Real.exp (k : ℝ) := by
        rw [mul_inv, Real.exp_neg, inv_inv]; norm_num
  have hLp_sub_ge : ∀ (hp_top : p ≠ ⊤) (α : EuclideanSpace ℝ (Fin (n + 1)))
      (Sset : Finset (Fin (n + 1))),
      (∑ j ∈ Sset, |α j| ^ p.toReal) ^ (p⁻¹).toReal ≤
        2 * Real.exp (k : ℝ) * (M : ℝ) ^ (p⁻¹).toReal * ‖T α‖ := by
    intro hp_top α Sset
    have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
    let Tset : Finset (Fin M) := Sset.image emb
    have hge := eLpNorm_sumCubeBumps_ge_fin hd hN hγ0 hγ1 hp hp_top (cpad α) Tset
    have ⟨hnorm_eq, hne_top⟩ := hnorm_formula α
    have hle_real := ENNReal.toReal_mono hne_top hge
    have hsum_Tset : ∑ j ∈ Tset, |cpad α j| ^ p.toReal = ∑ j ∈ Sset, |α j| ^ p.toReal := by
      refine (Finset.sum_nbij (fun j : Fin (n + 1) ↦ emb j)
        (fun _ hj ↦ Finset.mem_image_of_mem _ hj)
        (fun a _ b _ hab ↦ Fin.ext (Fin.mk.inj hab))
        (fun y hy ↦ by
          rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
          exact ⟨a, ha, rfl⟩)
        (fun j _ ↦ by simp only [cpad, emb, j.2, ↓reduceDIte])).symm
    have hnonneg_base : 0 ≤ (γ ^ d / (M : ℝ)) ^ (p⁻¹).toReal *
        (∑ j ∈ Sset, |α j| ^ p.toReal) ^ (p⁻¹).toReal :=
      mul_nonneg (Real.rpow_nonneg (div_nonneg (pow_nonneg hγ0.le d) hM_pos.le) _)
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    rw [← hnorm_eq, hsum_Tset, ENNReal.toReal_ofReal hnonneg_base] at hle_real
    have hpos1 : 0 < (γ ^ d) ^ (p⁻¹).toReal := Real.rpow_pos_of_pos (pow_pos hγ0 d) _
    have hpos2 : 0 < (M : ℝ) ^ (p⁻¹).toReal := Real.rpow_pos_of_pos hM_pos _
    have hsplit : (γ ^ d / (M : ℝ)) ^ (p⁻¹).toReal =
        (γ ^ d) ^ (p⁻¹).toReal * ((M : ℝ) ^ (p⁻¹).toReal)⁻¹ := by
      rw [Real.div_rpow (pow_nonneg hγ0.le d) hM_pos.le, div_eq_mul_inv]
    rw [hsplit] at hle_real
    calc
      (∑ j ∈ Sset, |α j| ^ p.toReal) ^ (p⁻¹).toReal
        = ((γ ^ d) ^ (p⁻¹).toReal)⁻¹ * (M : ℝ) ^ (p⁻¹).toReal *
            ((γ ^ d) ^ (p⁻¹).toReal * ((M : ℝ) ^ (p⁻¹).toReal)⁻¹ *
              (∑ j ∈ Sset, |α j| ^ p.toReal) ^ (p⁻¹).toReal) := by
          field_simp [hpos1.ne', hpos2.ne']
      _ ≤ ((γ ^ d) ^ (p⁻¹).toReal)⁻¹ * (M : ℝ) ^ (p⁻¹).toReal * ‖T α‖ :=
          mul_le_mul_of_nonneg_left hle_real (by positivity)
      _ ≤ 2 * Real.exp (k : ℝ) * (M : ℝ) ^ (p⁻¹).toReal * ‖T α‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hinv_gam hpos2.le) (norm_nonneg _)
  have hT_pos : ∀ α : EuclideanSpace ℝ (Fin (n + 1)), α ≠ 0 → 0 < ‖T α‖ := by
    intro α hα0
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 1), α j₀ ≠ 0 := by
      by_contra! hall
      exact hα0 (PiLp.ext hall)
    have ⟨hnorm_eq, hne_top⟩ := hnorm_formula α
    rw [hnorm_eq]
    refine ENNReal.toReal_pos ?_ hne_top
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · have hge := eLpNorm_sumCubeBumps_ge_top hd hN hγ0 hγ1 (cpad α) (emb j₀)
      have hval : |cpad α (emb j₀)| = |α j₀| := by simp only [cpad, emb, j₀.2, ↓reduceDIte]
      rw [hval] at hge
      exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (abs_pos.mpr hj₀)) hge).ne'
    · have hge := eLpNorm_sumCubeBumps_ge_fin hd hN hγ0 hγ1 hp hp_top (cpad α) {emb j₀}
      have hpos_rhs : 0 < (γ ^ d / (M : ℝ)) ^ (p⁻¹).toReal *
          (∑ j ∈ ({emb j₀} : Finset (Fin M)), |cpad α j| ^ p.toReal) ^ (p⁻¹).toReal := by
        rw [Finset.sum_singleton]
        simp only [emb, cpad, j₀.2, ↓reduceDIte]
        have h1 : 0 < (|α j₀| ^ p.toReal) ^ (p⁻¹).toReal :=
          Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr hj₀) _) _
        exact mul_pos (Real.rpow_pos_of_pos (div_pos (pow_pos hγ0 d) hM_pos) _) h1
      exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hpos_rhs) hge).ne'
  have hcoord_le : ∀ α : EuclideanSpace ℝ (Fin (n + 1)), ∀ j : Fin (n + 1),
      |α j| ≤ 2 * Real.exp (k : ℝ) * (M : ℝ) ^ (p⁻¹).toReal * ‖T α‖ := by
    intro α j
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · have hge := eLpNorm_sumCubeBumps_ge_top hd hN hγ0 hγ1 (cpad α) (emb j)
      have ⟨hnorm_eq, hne_top⟩ := hnorm_formula α
      have hle_real := ENNReal.toReal_mono hne_top hge
      have hval : |cpad α (emb j)| = |α j| := by simp only [cpad, emb, j.2, ↓reduceDIte]
      rw [hval, ENNReal.toReal_ofReal (abs_nonneg _), ← hnorm_eq] at hle_real
      simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero, mul_one]
      have hexp1 : (1 : ℝ) ≤ Real.exp (k : ℝ) := Real.one_le_exp (Nat.cast_nonneg k)
      calc
        |α j| ≤ ‖T α‖ := hle_real
        _ ≤ 2 * Real.exp (k : ℝ) * ‖T α‖ := by nlinarith [norm_nonneg (T α)]
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
      have hle := hLp_sub_ge hp_top α {j}
      rw [Finset.sum_singleton, ← Real.rpow_mul (abs_nonneg _), ENNReal.toReal_inv,
        mul_inv_cancel₀ hp_pos.ne', Real.rpow_one] at hle
      rwa [ENNReal.toReal_inv]
  have hlq_le : ∀ (q : ℝ≥0∞), 1 ≤ q → q ≠ ⊤ → q ≤ p →
      ∀ α : EuclideanSpace ℝ (Fin (n + 1)),
        (∑ j : Fin (n + 1), |α j| ^ q.toReal) ^ (q⁻¹).toReal ≤
          2 * Real.exp (k : ℝ) * (M : ℝ) ^ (q⁻¹).toReal * ‖T α‖ := by
    intro q hq hq_top hqp α
    have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_top
    rcases eq_or_ne p ⊤ with rfl | hp_top
    · have h_each : ∑ j : Fin (n + 1), |α j| ^ q.toReal ≤
          (2 * Real.exp (k : ℝ) * ‖T α‖) ^ q.toReal * (M : ℝ) := by
        calc
          ∑ j : Fin (n + 1), |α j| ^ q.toReal
            ≤ ∑ _j : Fin (n + 1), (2 * Real.exp (k : ℝ) * ‖T α‖) ^ q.toReal := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              have hj := hcoord_le α j
              simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero, mul_one] at hj
              exact Real.rpow_le_rpow (abs_nonneg _) hj hq_pos.le
          _ = (n + 1 : ℝ) * (2 * Real.exp (k : ℝ) * ‖T α‖) ^ q.toReal := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; rfl
          _ ≤ (M : ℝ) * (2 * Real.exp (k : ℝ) * ‖T α‖) ^ q.toReal :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hM_ge) (by positivity)
          _ = (2 * Real.exp (k : ℝ) * ‖T α‖) ^ q.toReal * (M : ℝ) := by ring
      have hback := Real.rpow_le_rpow
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) h_each
        (one_div_nonneg.mpr hq_pos.le)
      rw [Real.mul_rpow (by positivity) hM_pos.le, ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hq_pos.ne', Real.rpow_one, one_div] at hback
      rw [ENNReal.toReal_inv]
      exact hback.trans_eq (by ring)
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
      have hqp_real : q.toReal ≤ p.toReal := ENNReal.toReal_mono hp_top hqp
      have hexp_ge : 1 ≤ p.toReal / q.toReal := (one_le_div hq_pos).mpr hqp_real
      have hsum_pq := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
        (s := (Finset.univ : Finset (Fin (n + 1)))) (f := fun j ↦ |α j| ^ q.toReal)
        hexp_ge (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      simp only [Finset.card_univ] at hsum_pq
      have hpow_simp : ∀ j : Fin (n + 1), (|α j| ^ q.toReal) ^ (p.toReal / q.toReal) =
          |α j| ^ p.toReal := fun j ↦ by
        rw [← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hq_pos.ne']
      simp_rw [hpow_simp] at hsum_pq
      have hLp_p := hLp_sub_ge hp_top α Finset.univ
      have hsum_p_pow : ∑ j : Fin (n + 1), |α j| ^ p.toReal ≤
          (2 * Real.exp (k : ℝ) * (M : ℝ) ^ (p⁻¹).toReal * ‖T α‖) ^ p.toReal := by
        have h0 := Real.rpow_le_rpow (Real.rpow_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) hLp_p hp_pos.le
        rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          ENNReal.toReal_inv, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one] at h0
        rwa [ENNReal.toReal_inv]
      have hmain_pq : (∑ j : Fin (n + 1), |α j| ^ q.toReal) ^ (p.toReal / q.toReal) ≤
          (n + 1 : ℝ) ^ (p.toReal / q.toReal - 1) *
            (2 * Real.exp (k : ℝ) * (M : ℝ) ^ (p⁻¹).toReal * ‖T α‖) ^ p.toReal := by
        simpa [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
          hsum_pq.trans (mul_le_mul_of_nonneg_left hsum_p_pow
            (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have hback := Real.rpow_le_rpow (Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
        hmain_pq (one_div_nonneg.mpr hp_pos.le)
      have h_exp_lhs : (∑ j : Fin (n + 1), |α j| ^ q.toReal) ^
          (p.toReal / q.toReal * (1 / p.toReal)) =
          (∑ j : Fin (n + 1), |α j| ^ q.toReal) ^ (q⁻¹).toReal := by
        rw [ENNReal.toReal_inv]; congr 1; field_simp [hp_pos.ne', hq_pos.ne']
      rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        h_exp_lhs] at hback
      have h_exp_rhs : ((n + 1 : ℝ) ^ (p.toReal / q.toReal - 1) *
            (2 * Real.exp (k : ℝ) * (M : ℝ) ^ (p⁻¹).toReal * ‖T α‖) ^ p.toReal) ^
            (1 / p.toReal) =
          (n + 1 : ℝ) ^ ((q.toReal)⁻¹ - (p.toReal)⁻¹) *
            (2 * Real.exp (k : ℝ) * (M : ℝ) ^ (p⁻¹).toReal * ‖T α‖) := by
        rw [Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        congr 2; field_simp [hp_pos.ne', hq_pos.ne']
      rw [h_exp_rhs] at hback
      have hnM : (n + 1 : ℝ) ^ ((q.toReal)⁻¹ - (p.toReal)⁻¹) * (M : ℝ) ^ (p⁻¹).toReal ≤
          (M : ℝ) ^ (q⁻¹).toReal := by
        have hleM : (n + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
        have hexp_nn : 0 ≤ (q.toReal)⁻¹ - (p.toReal)⁻¹ := by
          have h1 : (p.toReal)⁻¹ ≤ (q.toReal)⁻¹ := inv_anti₀ hq_pos hqp_real
          linarith
        calc
          (n + 1 : ℝ) ^ ((q.toReal)⁻¹ - (p.toReal)⁻¹) * (M : ℝ) ^ (p⁻¹).toReal
            ≤ (M : ℝ) ^ ((q.toReal)⁻¹ - (p.toReal)⁻¹) * (M : ℝ) ^ (p⁻¹).toReal :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hleM hexp_nn)
                (Real.rpow_nonneg hM_pos.le _)
          _ = (M : ℝ) ^ (q⁻¹).toReal := by
              rw [← Real.rpow_add hM_pos, ENNReal.toReal_inv, ENNReal.toReal_inv, sub_add_cancel]
      calc
        (∑ j : Fin (n + 1), |α j| ^ q.toReal) ^ (q⁻¹).toReal
          ≤ (2 * Real.exp (k : ℝ) * ‖T α‖) *
              ((n + 1 : ℝ) ^ ((q.toReal)⁻¹ - (p.toReal)⁻¹) * (M : ℝ) ^ (p⁻¹).toReal) := by
            refine hback.trans_eq (by ring)
        _ ≤ (2 * Real.exp (k : ℝ) * ‖T α‖) * (M : ℝ) ^ (q⁻¹).toReal :=
            mul_le_mul_of_nonneg_left hnM (by positivity)
        _ = 2 * Real.exp (k : ℝ) * (M : ℝ) ^ (q⁻¹).toReal * ‖T α‖ := by ring
  exact ⟨T, hT_cont, hT_pos, hcoord_le, hlq_le⟩

private lemma cube_bernstein_subspace {d k n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (p q : ℝ≥0∞) (hp : 1 ≤ p) (hq : 1 ≤ q) (hqp : q ≤ p) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    let γ : ℝ := cubeGamma d k p
    let N : ℕ := n + 1
    let M : ℕ := cubeCellCount hd N
    let cpad : EuclideanSpace ℝ (Fin (n + 1)) → Fin M → ℝ :=
      fun α j ↦ if hj : j.1 < n + 1 then α ⟨j.1, hj⟩ else 0
    let r : ℝ := ((8 : ℝ) ^ k * cubeBumpConst k * ((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ *
      (1 / 8 : ℝ) * Real.exp (-(k : ℝ)) * widthLowerRate d k p q n
    ∃ (T : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
        Lp ℝ p (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))))),
      (∀ α : EuclideanSpace ℝ (Fin (n + 1)), α ≠ 0 → 0 < ‖T α‖) ∧
      (∀ α : EuclideanSpace ℝ (Fin (n + 1)), ‖T α‖ ≤ r →
        T α = contCubeToLp d p (sumCubeBumpsCont hd γ (cpad α)) ∧
        (q = ⊤ → sumCubeBumpsCont hd γ (cpad α) ∈ ckZeroCubeUnitBall d k) ∧
        (∃ u ∈ wkpMultiUnitBall d k q,
          (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ)
            =ᵐ[volume.restrict (unitOpenCube d)] sumCubeBumps hd γ (cpad α)) ∧
        ‖T α‖ ≤ 1) ∧
      0 < r := by
  intro γ N M cpad r
  obtain ⟨T, hT_cont, hT_pos, hcoord_le, hlq_le⟩ :=
    cube_bernstein_subspace_base hd hn p hp (k := k)
  have hN : 1 ≤ N := by omega
  have hγ0 : 0 < γ := cubeGamma_pos hd p hp
  have hγ1 : γ < 1 := cubeGamma_lt_one hd p hp
  have hM_ge : n + 1 ≤ M := le_cubeCellCount hd (N := N)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le hN hM_ge)
  have hr_pos : 0 < r := by
    have := cubeBumpConst_pos k
    have := widthLowerRate_pos hd hn (k := k) p q
    have := Real.exp_pos (-(k : ℝ))
    positivity
  have hr_le_1 : r ≤ 1 := by
    have hw1 : widthLowerRate d k p q n ≤ 1 := cube_widthLowerRate_le_one hd hn p q
    have h_c1 : ((8 : ℝ) ^ k * cubeBumpConst k * ((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ ≤ 1 := by
      have h8 : (1 : ℝ) ≤ (8 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hc1 : 1 ≤ cubeBumpConst k := one_le_cubeBumpConst k
      have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (q⁻¹).toReal :=
        Real.one_le_rpow (by linarith) ENNReal.toReal_nonneg
      exact inv_le_one_of_one_le₀
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h8 hc1) hk1)
    have hexp_le : Real.exp (-(k : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h_a : ((8 : ℝ) ^ k * cubeBumpConst k * ((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ *
        (1 / 8 : ℝ) ≤ 1 := by nlinarith
    have h_b : ((8 : ℝ) ^ k * cubeBumpConst k * ((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ *
        (1 / 8 : ℝ) * Real.exp (-(k : ℝ)) ≤ 1 := by nlinarith [Real.exp_pos (-(k : ℝ))]
    dsimp [r]
    nlinarith [widthLowerRate_pos hd hn (k := k) p q]
  refine ⟨T, hT_pos, fun α hTα_le ↦ ?_, hr_pos⟩
  let A : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun j : Fin (n + 1) ↦ |α j|)
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (Finset.le_sup' (fun j : Fin (n + 1) ↦ |α j|)
    (Finset.mem_univ 0))
  have hcα_bd : ∀ j : Fin M, |cpad α j| ≤ A := fun j ↦ by
    by_cases hj : j.1 < n + 1
    · simp only [cpad, hj, ↓reduceDIte]
      exact Finset.le_sup' (fun i : Fin (n + 1) ↦ |α i|) (Finset.mem_univ _)
    · dsimp [cpad]
      rw [dite_eq_right hj, abs_zero]
      exact hA0
  have hderiv_bound := cube_derivConst_mul_pow_le hd (k := k) (N := N) (n := n) (cN := 2)
    (by omega) (by norm_num) p hp
  rw [show ((4 : ℝ) * ((2 : ℕ) : ℝ)) = 8 by norm_num] at hderiv_bound
  have hrate := cube_widthRate_mul_inv_le hd hn (k := k) p q
  let Bderiv : ℝ := cubeBumpConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k
  have hBderiv0 : 0 ≤ Bderiv := by
    have := cubeBumpConst_pos k
    have : 0 < 1 - γ := sub_pos.mpr hγ1
    positivity
  have hr_mul : r * ((8 : ℝ) ^ k * cubeBumpConst k * ((k : ℝ) + 1) ^ (q⁻¹).toReal *
      ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
        (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ)))) ≤
      (1 / 8 : ℝ) * Real.exp (-(k : ℝ)) := by
    have hpos_c : (8 : ℝ) ^ k * cubeBumpConst k * ((k : ℝ) + 1) ^ (q⁻¹).toReal ≠ 0 := by
      have := cubeBumpConst_pos k
      positivity
    calc
      r * ((8 : ℝ) ^ k * cubeBumpConst k * ((k : ℝ) + 1) ^ (q⁻¹).toReal *
          ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
            (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ))))
        = (((8 : ℝ) ^ k * cubeBumpConst k * ((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ *
              ((8 : ℝ) ^ k * cubeBumpConst k * ((k : ℝ) + 1) ^ (q⁻¹).toReal)) *
            ((1 / 8 : ℝ) * Real.exp (-(k : ℝ))) *
            (widthLowerRate d k p q n *
              ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
                (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ)))) := by
          dsimp [r]; ring
      _ = ((1 / 8 : ℝ) * Real.exp (-(k : ℝ))) *
            (widthLowerRate d k p q n *
              ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
                (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ)))) := by
          rw [inv_mul_cancel₀ hpos_c, one_mul]
      _ ≤ ((1 / 8 : ℝ) * Real.exp (-(k : ℝ))) * 1 := mul_le_mul_of_nonneg_left hrate (by positivity)
      _ = (1 / 8 : ℝ) * Real.exp (-(k : ℝ)) := mul_one _
  have hexp_mul : Real.exp (k : ℝ) * Real.exp (-(k : ℝ)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hck_or_wkp : (q = ⊤ → sumCubeBumpsCont hd γ (cpad α) ∈ ckZeroCubeUnitBall d k) ∧
      (∃ u ∈ wkpMultiUnitBall d k q,
        (TauCeti.Wkp.value k u : EuclideanSpace ℝ (Fin d) → ℝ)
          =ᵐ[volume.restrict (unitOpenCube d)] sumCubeBumps hd γ (cpad α)) := by
    rcases eq_or_ne q ⊤ with rfl | hq_top
    · have hp_top : p = ⊤ := eq_top_iff.mpr hqp
      subst hp_top
      have hA_le : A ≤ 2 * Real.exp (k : ℝ) * r := by
        refine Finset.sup'_le _ _ fun j _ ↦ ?_
        have hj := hcoord_le α j
        simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero, mul_one] at hj
        exact hj.trans (mul_le_mul_of_nonneg_left hTα_le (by positivity))
      have hder1 : A * Bderiv ≤ 1 := by
        have hhd_le : A * Bderiv ≤ (2 * Real.exp (k : ℝ) * r) *
            (cubeBumpConst k * (8 : ℝ) ^ k *
              ((1 + (d : ℝ) * ((⊤ : ℝ≥0∞)⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
                (n : ℝ) ^ ((k : ℝ) / (d : ℝ)))) :=
          mul_le_mul hA_le hderiv_bound hBderiv0 (by positivity)
        refine hhd_le.trans ?_
        have hr_mul' := hr_mul
        simp only [ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, Real.rpow_zero,
          mul_one] at hr_mul' ⊢
        calc
          2 * Real.exp (k : ℝ) * r *
              (cubeBumpConst k * (8 : ℝ) ^ k *
                ((1 + 0 / (k : ℝ)) ^ (k : ℝ) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ))))
            = 2 * Real.exp (k : ℝ) * (r * ((8 : ℝ) ^ k * cubeBumpConst k *
                ((1 + 0 / (k : ℝ)) ^ (k : ℝ) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ))))) := by ring
          _ ≤ 2 * Real.exp (k : ℝ) * ((1 / 8 : ℝ) * Real.exp (-(k : ℝ))) :=
              mul_le_mul_of_nonneg_left hr_mul' (by positivity)
          _ = (1 / 4 : ℝ) * (Real.exp (k : ℝ) * Real.exp (-(k : ℝ))) := by ring
          _ ≤ 1 := by rw [hexp_mul]; norm_num
      have hg_ck := shiftedCubeBump_sum_mem_ckZeroCubeUnitBall hd hN hγ0 hγ1 hA0 hcα_bd hder1
      have hder1_top : ((k : ℝ) + 1) ^ ((⊤ : ℝ≥0∞)⁻¹).toReal *
          (d : ℝ) ^ ((k : ℝ) * ((⊤ : ℝ≥0∞)⁻¹).toReal) * (A * Bderiv) ≤ 1 := by
        simpa [ENNReal.inv_top] using hder1
      exact ⟨fun _ ↦ hg_ck, shiftedCubeBump_sum_mem_wkpMultiUnitBall hd hN hγ0 hγ1 ⊤ hA0 hcα_bd
        hder1_top⟩
    · have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hq_top
      let lq : ℝ := (∑ j : Fin (n + 1), |α j| ^ q.toReal) ^ (q⁻¹).toReal
      have hlq_le' : lq ≤ 2 * Real.exp (k : ℝ) * (M : ℝ) ^ (q⁻¹).toReal * r :=
        (hlq_le q hq hq_top hqp α).trans (mul_le_mul_of_nonneg_left hTα_le (by positivity))
      have hM_cancel : (M : ℝ) ^ (-(q⁻¹).toReal) * (M : ℝ) ^ (q⁻¹).toReal = 1 := by
        rw [← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero]
      have hprod_le : Bderiv * ((M : ℝ) ^ (-(q⁻¹).toReal) * lq) ≤
          (cubeBumpConst k * (8 : ℝ) ^ k *
            ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ)))) *
            (2 * Real.exp (k : ℝ) * r) := by
        have hlq_nn : 0 ≤ lq :=
          Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
        refine mul_le_mul hderiv_bound ?_ (mul_nonneg (Real.rpow_nonneg hM_pos.le _) hlq_nn)
          (by have := cubeBumpConst_pos k; positivity)
        calc
          (M : ℝ) ^ (-(q⁻¹).toReal) * lq
            ≤ (M : ℝ) ^ (-(q⁻¹).toReal) * (2 * Real.exp (k : ℝ) * (M : ℝ) ^ (q⁻¹).toReal * r) :=
              mul_le_mul_of_nonneg_left hlq_le' (Real.rpow_nonneg hM_pos.le _)
          _ = 2 * Real.exp (k : ℝ) * ((M : ℝ) ^ (-(q⁻¹).toReal) * (M : ℝ) ^ (q⁻¹).toReal) * r := by
              ring
          _ = 2 * Real.exp (k : ℝ) * r := by rw [hM_cancel, mul_one]
      have h_scale_bd : ((k : ℝ) + 1) ^ (q⁻¹).toReal * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) *
          (Bderiv * (M : ℝ) ^ (-(q⁻¹).toReal) * lq) ≤ 1 := by
        calc
          ((k : ℝ) + 1) ^ (q⁻¹).toReal * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) *
              (Bderiv * (M : ℝ) ^ (-(q⁻¹).toReal) * lq)
            = ((k : ℝ) + 1) ^ (q⁻¹).toReal * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) *
                (Bderiv * ((M : ℝ) ^ (-(q⁻¹).toReal) * lq)) := by ring
          _ ≤ ((k : ℝ) + 1) ^ (q⁻¹).toReal * (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) *
                ((cubeBumpConst k * (8 : ℝ) ^ k *
                  ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
                    (n : ℝ) ^ ((k : ℝ) / (d : ℝ)))) *
                  (2 * Real.exp (k : ℝ) * r)) :=
              mul_le_mul_of_nonneg_left hprod_le (by positivity)
          _ = 2 * Real.exp (k : ℝ) * (r * ((8 : ℝ) ^ k * cubeBumpConst k *
                ((k : ℝ) + 1) ^ (q⁻¹).toReal *
                ((1 + (d : ℝ) * (p⁻¹).toReal / (k : ℝ)) ^ (k : ℝ) *
                  (d : ℝ) ^ ((k : ℝ) * (q⁻¹).toReal) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ))))) := by
              ring
          _ ≤ 2 * Real.exp (k : ℝ) * ((1 / 8 : ℝ) * Real.exp (-(k : ℝ))) :=
              mul_le_mul_of_nonneg_left hr_mul (by positivity)
          _ = (1 / 4 : ℝ) * (Real.exp (k : ℝ) * Real.exp (-(k : ℝ))) := by ring
          _ ≤ 1 := by rw [hexp_mul]; norm_num
      exact ⟨fun hqt ↦ (hq_top hqt).elim,
        shiftedCubeBump_sum_mem_wkpMultiUnitBall_lqc hd hN hM_ge hγ0 hγ1 hq hq_top α h_scale_bd⟩
  exact ⟨hT_cont α, hck_or_wkp.1, hck_or_wkp.2, hTα_le.trans hr_le_1⟩

/-- Continuous nonlinear $n$-width lower bound on the $R$-ball-truncated Sobolev ball
`wkpUnitBallLp d k q p ∩ Metric.closedBall 0 R` for all $1 \le q \le p \le \infty$ and `1 ≤ R`. -/
theorem thm_continuous_width_wkp_ball (k : ℕ) (q : ℝ≥0∞) (hq : 1 ≤ q) [Fact (1 ≤ q)]
    {R : ℝ} (hR : 1 ≤ R) :
    ∃ Q > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      ∀ (p : ℝ≥0∞), 1 ≤ p → q ≤ p → [Fact (1 ≤ p)] →
        Q * widthLowerRate d k p q n ≤
          contNonlinearWidth (wkpUnitBallLp d k q p ∩ Metric.closedBall 0 R) n := by
  refine ⟨((8 : ℝ) ^ k * cubeBumpConst k * ((k : ℝ) + 1) ^ (q⁻¹).toReal)⁻¹ *
      (1 / 8 : ℝ) * Real.exp (-(k : ℝ)), ?_, ?_⟩
  · have := cubeBumpConst_pos k
    have := Real.exp_pos (-(k : ℝ))
    positivity
  · intro d n hd hn p hp hqp _
    obtain ⟨T, hT_pos, hT_mem, -⟩ := cube_bernstein_subspace hd hn p q hp hq hqp
    refine bernstein_le_contNonlinearWidth
      ((Metric.isBounded_closedBall (x := (0 : Lp ℝ p (volume.restrict (unitOpenCube d :
        Set (EuclideanSpace ℝ (Fin d))))) ) (r := R)).subset Set.inter_subset_right) T hT_pos ?_
    intro α hα
    obtain ⟨hTf, -, ⟨u, hu, hu_ae⟩, hnorm⟩ := hT_mem α hα
    have h_ae : (T α : EuclideanSpace ℝ (Fin d) → ℝ)
        =ᵐ[volume.restrict (unitOpenCube d)] TauCeti.Wkp.value k u := by
      filter_upwards [contCubeToLp_ae_eq (d := d) p (sumCubeBumpsCont hd (cubeGamma d k p) _),
        hu_ae, ae_restrict_mem (unitOpenCube d).isOpen.measurableSet] with x hx1 hx2 hxU
      rw [hTf, hx1, clampUnitCube_eq_self (unitOpenCube_subset_unitCube d hxU), hx2,
        sumCubeBumpsCont_apply]
    refine ⟨⟨u, hu, h_ae⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hnorm.trans hR

/-- Extended-real continuous nonlinear $n$-width lower bound on `wkpUnitBallLp d k q p` in
`ℝ≥0∞` for all $1 \le q \le p \le \infty$, requiring no boundedness assumptions on
`wkpUnitBallLp d k q p`. -/
theorem thm_continuous_width_wkp_ebound (k : ℕ) (q : ℝ≥0∞) (hq : 1 ≤ q) [Fact (1 ≤ q)] :
    ∃ Q > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      ∀ (p : ℝ≥0∞), 1 ≤ p → q ≤ p → [Fact (1 ≤ p)] →
        ENNReal.ofReal (Q * widthLowerRate d k p q n) ≤
          eContNonlinearWidth (wkpUnitBallLp d k q p) n := by
  obtain ⟨Q, hQ_pos, hball⟩ := thm_continuous_width_wkp_ball k q hq (R := 1) le_rfl
  refine ⟨Q, hQ_pos, fun {d n} hd hn p hp hqp _ ↦ ?_⟩
  have h1 : Q * widthLowerRate d k p q n ≤
      contNonlinearWidth (wkpUnitBallLp d k q p ∩ Metric.closedBall 0 1) n :=
    hball hd hn p hp hqp
  have he1 : ENNReal.ofReal (Q * widthLowerRate d k p q n) ≤
      eContNonlinearWidth (wkpUnitBallLp d k q p ∩ Metric.closedBall 0 1) n := by
    have hbdd : Bornology.IsBounded (wkpUnitBallLp d k q p ∩ Metric.closedBall 0 1) :=
      (Metric.isBounded_closedBall
        (x := (0 : Lp ℝ p (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d))))))
        (r := 1)).subset Set.inter_subset_right
    have hlt := eContNonlinearWidth_lt_top hbdd n
    rw [← ENNReal.ofReal_toReal hlt.ne, ← contNonlinearWidth_def]
    exact ENNReal.ofReal_le_ofReal h1
  rw [eContNonlinearWidth_def]
  refine he1.trans (le_iInf₂ fun enc dec ↦ ?_)
  let enc' : {E : Lp ℝ p (volume.restrict (unitOpenCube d : Set (EuclideanSpace ℝ (Fin d)))) →
      EuclideanSpace ℝ (Fin n) //
      ContinuousOn E (wkpUnitBallLp d k q p ∩ Metric.closedBall 0 1)} :=
    ⟨enc.1, enc.2.mono Set.inter_subset_left⟩
  have hle : eContNonlinearWidth (wkpUnitBallLp d k q p ∩ Metric.closedBall 0 1) n ≤
      eWorstError (wkpUnitBallLp d k q p ∩ Metric.closedBall 0 1) enc'.1 dec := by
    rw [eContNonlinearWidth_def]
    exact iInf_le_of_le enc' (iInf_le _ dec)
  refine hle.trans ?_
  rw [eWorstError_def]
  refine iSup₂_le fun f hf ↦ ?_
  exact edist_le_eWorstError hf.1

/-- Real-valued continuous nonlinear $n$-width lower bound on `wkpUnitBallLp d k q q`
for $p = q$ ($1 \le q \le \infty$). -/
theorem thm_continuous_width_wkp (k : ℕ) (q : ℝ≥0∞) (hq : 1 ≤ q) [Fact (1 ≤ q)] :
    ∃ Q > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      Q * widthLowerRate d k q q n ≤ contNonlinearWidth (wkpUnitBallLp d k q q) n := by
  obtain ⟨Q, hQ_pos, hbound⟩ := thm_continuous_width_wkp_ebound k q hq
  refine ⟨Q, hQ_pos, fun {d n} hd hn ↦ ?_⟩
  have hbdd := isBounded_wkpUnitBallLp_of_le d k (p := q) (q := q) le_rfl
  have hlt := eContNonlinearWidth_lt_top hbdd n
  have htoReal := ENNReal.toReal_mono hlt.ne (hbound hd hn q hq le_rfl)
  have hnonneg : 0 ≤ Q * widthLowerRate d k q q n :=
    mul_nonneg hQ_pos.le (widthLowerRate_pos hd hn q q).le
  rwa [ENNReal.toReal_ofReal hnonneg, ← contNonlinearWidth_def] at htoReal

/-- Real-valued continuous nonlinear $n$-width lower bound on `wkpUnitBallLp d k q p` in the
Sobolev-embedding regime for all $1 \le q \le p \le \infty$. -/
theorem thm_continuous_width_wkp_sob (k : ℕ) (q : ℝ≥0∞) (hq : 1 ≤ q) [Fact (1 ≤ q)] :
    ∃ Q > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      ((1 < q ∧ q ≠ ⊤ ∧ (d : ℝ) < (k : ℝ) * q.toReal) ∨
        (q = ⊤ ∧ 1 ≤ k) ∨ (q = 1 ∧ d ≤ k)) →
      ∀ (p : ℝ≥0∞), 1 ≤ p → q ≤ p → [Fact (1 ≤ p)] →
        Q * widthLowerRate d k p q n ≤ contNonlinearWidth (wkpUnitBallLp d k q p) n := by
  obtain ⟨Q, hQ_pos, hbound⟩ := thm_continuous_width_wkp_ebound k q hq
  refine ⟨Q, hQ_pos, fun {d n} hd hn hsob p hp hqp _ ↦ ?_⟩
  have hbdd := isBounded_wkpUnitBallLp_of_continuous_rep (p := p) (q := q) hd hsob
  have hlt := eContNonlinearWidth_lt_top hbdd n
  have htoReal := ENNReal.toReal_mono hlt.ne (hbound hd hn p hp hqp)
  have hnonneg : 0 ≤ Q * widthLowerRate d k p q n :=
    mul_nonneg hQ_pos.le (widthLowerRate_pos hd hn p q).le
  rwa [ENNReal.toReal_ofReal hnonneg, ← contNonlinearWidth_def] at htoReal

/-- For every $k \in \mathbb{N}$, there exists $Q = Q(k) > 0$ such that
$Q \cdot n^{-k/d} \le d_n(\mathcal{U}(C^k_0([0, 1]^d)))_{L^\infty}$ for all $d \ge 1$ and
$n \ge 1$. -/
theorem thm_continuous_width_ckZero (k : ℕ) :
    ∃ Q > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      Q * widthLowerRate d k ⊤ ⊤ n ≤
        contNonlinearWidth (contCubeToLp d ⊤ '' ckZeroCubeUnitBall d k) n := by
  refine ⟨((8 : ℝ) ^ k * cubeBumpConst k)⁻¹ * (1 / 8 : ℝ) * Real.exp (-(k : ℝ)), ?_, ?_⟩
  · have := cubeBumpConst_pos k
    have := Real.exp_pos (-(k : ℝ))
    positivity
  · intro d n hd hn
    obtain ⟨T, hT_pos, hT_mem, -⟩ := cube_bernstein_subspace hd hn ⊤ ⊤ le_top le_top le_rfl
    refine bernstein_le_contNonlinearWidth (isBounded_contCubeToLp_ckZeroCubeUnitBall d k ⊤)
      T hT_pos ?_
    intro α hα
    have hα' : ‖T α‖ ≤ ((8 : ℝ) ^ k * cubeBumpConst k * ((k : ℝ) + 1) ^ (⊤⁻¹ : ℝ≥0∞).toReal)⁻¹ *
        (1 / 8 : ℝ) * Real.exp (-(k : ℝ)) * widthLowerRate d k ⊤ ⊤ n := by
      simpa [ENNReal.inv_top] using hα
    obtain ⟨hTf, hck, -, -⟩ := hT_mem α hα'
    exact ⟨_, hck rfl, hTf.symm⟩

/-- Continuous $n$-width lower bound on $\mathcal{U}(C^k([0, 1]^d))$ in
$L^\infty((0, 1)^d)$ for all $d \ge 1$ and $n \ge 1$. -/
theorem thm_continuous_width_ck (k : ℕ) :
    ∃ Q > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      Q * widthLowerRate d k ⊤ ⊤ n ≤
        contNonlinearWidth (contCubeToLp d ⊤ '' ckCubeUnitBall d k) n := by
  refine ⟨((8 : ℝ) ^ k * cubeBumpConst k)⁻¹ * (1 / 8 : ℝ) * Real.exp (-(k : ℝ)), ?_, ?_⟩
  · have := cubeBumpConst_pos k
    have := Real.exp_pos (-(k : ℝ))
    positivity
  · intro d n hd hn
    obtain ⟨T, hT_pos, hT_mem, -⟩ := cube_bernstein_subspace hd hn ⊤ ⊤ le_top le_top le_rfl
    refine bernstein_le_contNonlinearWidth (isBounded_contCubeToLp_ckCubeUnitBall d k ⊤)
      T hT_pos ?_
    intro α hα
    have hα' : ‖T α‖ ≤ ((8 : ℝ) ^ k * cubeBumpConst k * ((k : ℝ) + 1) ^ (⊤⁻¹ : ℝ≥0∞).toReal)⁻¹ *
        (1 / 8 : ℝ) * Real.exp (-(k : ℝ)) * widthLowerRate d k ⊤ ⊤ n := by
      simpa [ENNReal.inv_top] using hα
    obtain ⟨hTf, hck, -, -⟩ := hT_mem α hα'
    exact ⟨_, ckZeroCubeUnitBall_subset_ckCubeUnitBall d k (hck rfl), hTf.symm⟩

/-- Continuous $n$-width of $\mathcal{U}(C^k([0,1]^d))$ in $C([0,1]^d)$: there exists
$Q = Q(k) > 0$ independent of $d$ and $n$ such that
$Q \cdot n^{-k/d} \le d_n(\mathcal{U}(C^k([0, 1]^d)))_{C([0,1]^d)}$ for all $d \ge 1$ and
$n \ge 1$. -/
theorem thm_continuous_width_ck_sup (k : ℕ) :
    ∃ Q > 0, ∀ {d n : ℕ}, 1 ≤ d → 1 ≤ n →
      Q * widthLowerRate d k ⊤ ⊤ n ≤
        contNonlinearWidth (ckCubeUnitBall d k) n := by
  refine ⟨((8 : ℝ) ^ k * cubeBumpConst k)⁻¹ * (1 / 8 : ℝ) * Real.exp (-(k : ℝ)), ?_, ?_⟩
  · have := cubeBumpConst_pos k
    have := Real.exp_pos (-(k : ℝ))
    positivity
  · intro d n hd hn
    let γ : ℝ := cubeGamma d k ⊤
    let N : ℕ := n + 1
    let M : ℕ := cubeCellCount hd N
    let emb : Fin (n + 1) → Fin M := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 (le_cubeCellCount hd)⟩
    let cpad : EuclideanSpace ℝ (Fin (n + 1)) → Fin M → ℝ :=
      fun α j ↦ if hj : j.1 < n + 1 then α ⟨j.1, hj⟩ else 0
    have hN : 1 ≤ N := by omega
    have hγ0 : 0 < γ := cubeGamma_pos hd ⊤ le_top
    have hγ1 : γ < 1 := cubeGamma_lt_one hd ⊤ le_top
    have hM_ge : n + 1 ≤ M := le_cubeCellCount hd (N := N)
    let bFun : Fin (n + 1) → C(unitCube d, ℝ) := fun j ↦
      ⟨fun x ↦ shiftedCubeBump hd γ (emb j) x.1,
        (contDiff_shiftedCubeBump hd γ (emb j) (n := (⊤ : ℕ∞))).continuous.comp
          continuous_subtype_val⟩
    let T : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] C(unitCube d, ℝ) :=
      { toFun := fun α ↦ ∑ j : Fin (n + 1), α j • bFun j
        map_add' := fun α β ↦ by simp [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c α ↦ by simp [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum] }
    have hT_cont : ∀ α : EuclideanSpace ℝ (Fin (n + 1)),
        T α = sumCubeBumpsCont hd γ (cpad α) :=
      fun α ↦ sum_shiftedCubeBump_eq_sumCubeBumpsCont hd γ hM_ge bFun (fun _ _ ↦ rfl) α
    have hT_pos : ∀ α : EuclideanSpace ℝ (Fin (n + 1)), α ≠ 0 → 0 < ‖T α‖ := by
      intro α hα0
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (n + 1), α j₀ ≠ 0 := by
        by_contra! hall
        exact hα0 (PiLp.ext hall)
      have hge := norm_sumCubeBumpsCont_ge hd hN hγ0 hγ1 (cpad α) (emb j₀)
      have hval : |cpad α (emb j₀)| = |α j₀| := by simp only [cpad, emb, j₀.2, ↓reduceDIte]
      rw [hT_cont α]
      exact (abs_pos.mpr hj₀).trans_le (hval ▸ hge)
    refine bernstein_le_contNonlinearWidth (isBounded_ckCubeUnitBall d k) T hT_pos ?_
    intro α hTα_le
    rw [hT_cont α]
    let A : ℝ := Finset.univ.sup' ⟨0, Finset.mem_univ _⟩ (fun j : Fin (n + 1) ↦ |α j|)
    have hA0 : 0 ≤ A := (abs_nonneg _).trans (Finset.le_sup' (fun j : Fin (n + 1) ↦ |α j|)
      (Finset.mem_univ 0))
    have hcα_bd : ∀ j : Fin M, |cpad α j| ≤ A := fun j ↦ by
      by_cases hj : j.1 < n + 1
      · simp only [cpad, hj, ↓reduceDIte]
        exact Finset.le_sup' (fun i : Fin (n + 1) ↦ |α i|) (Finset.mem_univ _)
      · dsimp [cpad]
        rw [dite_eq_right hj, abs_zero]
        exact hA0
    have hA_le : A ≤ (((8 : ℝ) ^ k * cubeBumpConst k)⁻¹ * (1 / 8 : ℝ) *
        Real.exp (-(k : ℝ)) * widthLowerRate d k ⊤ ⊤ n) := by
      refine Finset.sup'_le _ _ fun j _ ↦ ?_
      have hge := norm_sumCubeBumpsCont_ge hd hN hγ0 hγ1 (cpad α) (emb j)
      have hval : |cpad α (emb j)| = |α j| := by simp only [cpad, emb, j.2, ↓reduceDIte]
      rw [hT_cont α] at hTα_le
      exact (hval ▸ hge).trans hTα_le
    have hderiv_bound := cube_derivConst_mul_pow_le hd (k := k) (N := N) (n := n) (cN := 2)
      (by omega) (by norm_num) ⊤ le_top
    rw [show ((4 : ℝ) * ((2 : ℕ) : ℝ)) = 8 by norm_num] at hderiv_bound
    have hrate := cube_widthRate_mul_inv_le hd hn (k := k) ⊤ ⊤
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, Real.rpow_zero, mul_one]
      at hderiv_bound hrate
    have hB0 : 0 ≤ cubeBumpConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k := by
      have := cubeBumpConst_pos k
      have : 0 < 1 - γ := sub_pos.mpr hγ1
      positivity
    have hder1 : A * (cubeBumpConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k /
        (1 - γ) ^ k) ≤ 1 := by
      have hpos_c : (8 : ℝ) ^ k * cubeBumpConst k ≠ 0 := by
        have := cubeBumpConst_pos k
        positivity
      have hexp_le : Real.exp (-(k : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      calc
        A * (cubeBumpConst k * (2 * (N : ℝ) ^ ((1 : ℝ) / (d : ℝ))) ^ k / (1 - γ) ^ k)
          ≤ ((((8 : ℝ) ^ k * cubeBumpConst k)⁻¹ * (1 / 8 : ℝ) * Real.exp (-(k : ℝ)) *
              widthLowerRate d k ⊤ ⊤ n)) *
              (cubeBumpConst k * (8 : ℝ) ^ k *
                ((1 + 0 / (k : ℝ)) ^ (k : ℝ) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ)))) :=
            mul_le_mul hA_le hderiv_bound hB0 (by
              have := cubeBumpConst_pos k
              have := widthLowerRate_pos hd hn (k := k) ⊤ ⊤
              have := Real.exp_pos (-(k : ℝ))
              positivity)
        _ = (1 / 8 : ℝ) * Real.exp (-(k : ℝ)) *
              (((8 : ℝ) ^ k * cubeBumpConst k)⁻¹ * ((8 : ℝ) ^ k * cubeBumpConst k)) *
              (widthLowerRate d k ⊤ ⊤ n *
                ((1 + 0 / (k : ℝ)) ^ (k : ℝ) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ)))) := by ring
        _ = (1 / 8 : ℝ) * Real.exp (-(k : ℝ)) *
              (widthLowerRate d k ⊤ ⊤ n *
                ((1 + 0 / (k : ℝ)) ^ (k : ℝ) * (n : ℝ) ^ ((k : ℝ) / (d : ℝ)))) := by
            rw [inv_mul_cancel₀ hpos_c, mul_one]
        _ ≤ (1 / 8 : ℝ) * 1 * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) hrate ?_
              (by norm_num)
            have := widthLowerRate_pos hd hn (k := k) ⊤ ⊤
            positivity
        _ ≤ 1 := by norm_num
    exact shiftedCubeBump_sum_mem_ckCubeUnitBall hd hN hγ0 hγ1 hA0 hcα_bd hder1

end Papers.arxiv_2405_15992

end
