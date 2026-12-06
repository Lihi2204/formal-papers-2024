module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Fernández, María Medina, Angela
   Pistoia, "Blowing-up solutions to competitive critical systems in dimension 3",
   arXiv:2411.07951, https://arxiv.org/abs/2411.07951, DOI: https://doi.org/10.4171/rmi/1597.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07951.EnergyExpansion
public import Papers.arxiv_2411_07951.NonlocalNonlinear

/-!
# Linear and Nonlinear Multiplier Projection Estimates for `m ≥ 3` (`\eqref{E.proj3}`)

Establishes the direct multiplier projection functional `tildeCProj` (`\eqref{E.proj3}`, L1647)
and the sharp `O(δ_β² (1 + |β|)²)` linear and nonlinear inner-product estimates needed for
Proposition `\ref{P.reduction3}` (`\eqref{E.projection3}`, L1665–1697) of
Fernández–Medina–Pistoia (*Blowing-up solutions to competitive critical systems in dimension 3*,
`arXiv:2411.07951`).

## Main declarations

* `Papers.arxiv_2411_07951.tildeCProj`, `tildeCProj_def`,
  `tildeCProj_eq_cSol_mul_norm_sq`:
  direct reduction functional `\tilde{\mathtt{c}}(t)` (`\eqref{E.proj3}`, L1647) and its relation
  to the orthogonal projection multiplier `cSol`.
* `abs_inner_L2StarDotH1_ZktD1p0_le`:
  sharp `O(δ_β ‖ψ‖)` linear projection bound (`\ref{P.reduction3}`, L1673).
* `abs_inner_tildeN2Star_ZktD1p0_le`:
  sharp `O(δ_β² (1 + |β|)²)` nonlinear projection bound (`\ref{P.reduction3}`, L1678–1688).

## Source correspondence

* `FMP-2025-09-17.tex` (`arXiv:2411.07951`):
  * `\eqref{E.proj3}` (L1647) and proof of Proposition `\ref{P.reduction3}` (L1661–1697):
    `tildeCProj`, `tildeCProj_eq_cSol_mul_norm_sq`, `abs_inner_L2StarDotH1_ZktD1p0_le`,
    `abs_inner_tildeN2Star_ZktD1p0_le`.
-/

public section

noncomputable section

open Asymptotics ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Real Set
open TopologicalSpace Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2411_07951

private lemma fact_dual_rm : Fact ((1 : ℝ≥0∞) ≤ Sobolev.sobolevDualExp 3) :=
  ⟨Sobolev.one_le_sobolevDualExp (by omega : 3 ≤ 3)⟩

/-! ### 1. Multiplier Functional `\tilde{\mathtt{c}}(t)` and `O(δ_β² (1 + |β|)²)` Estimates -/

/-- Direct reduction projection functional `\tilde{\mathtt{c}}(t)` (`\eqref{E.proj3}`, L1647):
`⟪L₂*(ψ[t]) - \tilde{E}₂* - \tilde{N}₂*(φ[t], ψ[t]), Z_{k,t}⟫_{\dot{H}^1}`. -/
def tildeCProj (m k : ℕ) (α β : ℝ) (φSol ψSol : ℝ → ℝ → DotH1) (t : ℝ) : ℝ :=
  ⟪L2StarDotH1 k t β (ψSol β t) - tildeE2Star m k α t β -
    tildeN2Star m k α t β (φSol β t) (ψSol β t), ZktD1p0 k t β⟫_ℝ

/-- Unfolding lemma for `tildeCProj`. -/
theorem tildeCProj_def (m k : ℕ) (α β : ℝ) (φSol ψSol : ℝ → ℝ → DotH1) (t : ℝ) :
    tildeCProj m k α β φSol ψSol t =
      ⟪L2StarDotH1 k t β (ψSol β t) - tildeE2Star m k α t β -
        tildeN2Star m k α t β (φSol β t) (ψSol β t), ZktD1p0 k t β⟫_ℝ := by rfl

/-- When the second Lyapunov–Schmidt residual equals `c • P_{X_k}(Z_{k,t})`,
`tildeCProj = c * ‖P_{X_k}(Z_{k,t})‖²`. -/
theorem tildeCProj_eq_cSol_mul_norm_sq (m k : ℕ) (α β : ℝ) (φSol ψSol : ℝ → ℝ → DotH1)
    {c : ℝ} {t : ℝ}
    (hc : L2StarDotH1 k t β (ψSol β t) - tildeE2Star m k α t β -
      tildeN2Star m k α t β (φSol β t) (ψSol β t) =
      c • (Xk k).starProjection (ZktD1p0 k t β)) :
    tildeCProj m k α β φSol ψSol t = c * ‖(Xk k).starProjection (ZktD1p0 k t β)‖ ^ 2 := by
  rw [tildeCProj_def, hc, real_inner_smul_left]
  congr 1
  have horth := Submodule.starProjection_inner_eq_zero (ZktD1p0 k t β)
    ((Xk k).starProjection (ZktD1p0 k t β)) (Submodule.starProjection_apply_mem (Xk k) _)
  rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm] at horth
  linarith only [horth]

private lemma add_rpow_le_two_rpow_mul_rm {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have h1 : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h2 : max a b ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha p)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb p)
  exact (Real.rpow_le_rpow (add_nonneg ha hb) h1 hp).trans
    ((Real.mul_rpow (by norm_num) (ha.trans (le_max_left a b))).trans_le (by gcongr))

private lemma Z0tj_eq_half_Utj_sub_cube {k : ℕ} {t β : ℝ} (ht : 0 < t) (hβ : β < -Real.sqrt 2)
    (j : Fin k) (x : EuclideanSpace ℝ (Fin 3)) :
    Z0tj k t β j x =
      (1 / 2 : ℝ) * Utj k t β j x -
        (Real.sqrt 3)⁻¹ * (t * deltaBeta β) * Utj k t β j x ^ 3 := by
  let ε := t * deltaBeta β
  have hε : 0 < ε := mul_pos ht (deltaBeta_pos hβ)
  let r2 := ‖ε⁻¹ • (x - xi k t β j)‖ ^ 2
  have hr1 : 0 < 1 + r2 := by dsimp only [r2]; positivity
  have h3_inv : (Real.sqrt 3)⁻¹ * ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 3 = (3 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast _ 3,
      ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    norm_num
  have hε_cube : ε * (ε ^ (-(1 / 2 : ℝ))) ^ 3 = ε ^ (-(1 / 2 : ℝ)) := by
    rw [mul_comm, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hε.le, ← Real.rpow_add_one hε.ne']
    norm_num
  have hr_cube : ((1 + r2) ^ (-(1 / 2 : ℝ))) ^ 3 = ((1 + r2) ^ (3 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hr1.le,
      show -(1 / 2 : ℝ) * (3 : ℕ) = -(3 / 2 : ℝ) by norm_num, Real.rpow_neg hr1.le]
  have hr_half : (1 + r2) ^ (-(1 / 2 : ℝ)) = (1 + r2) * ((1 + r2) ^ (3 / 2 : ℝ))⁻¹ := by
    have hadd : (1 + r2) ^ (-(1 / 2 : ℝ)) * (1 + r2) ^ (3 / 2 : ℝ) = 1 + r2 := by
      rw [← Real.rpow_add hr1]; norm_num
    have hpos32 : 0 < (1 + r2) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hr1 _
    exact (eq_mul_inv_iff_mul_eq₀ hpos32.ne').mpr hadd
  rw [Z0tj_def, Utj_def, Z0Bubble_def, bubble_def, Z0_def, U_def]
  change ε ^ (-(1 / 2 : ℝ)) * ((3 : ℝ) ^ (1 / 4 : ℝ) * (r2 - 1) / (2 * (1 + r2) ^ (3 / 2 : ℝ))) =
    (1 / 2 : ℝ) * (ε ^ (-(1 / 2 : ℝ)) * ((3 : ℝ) ^ (1 / 4 : ℝ) * (1 + r2) ^ (-(1 / 2 : ℝ)))) -
      (Real.sqrt 3)⁻¹ * ε *
        (ε ^ (-(1 / 2 : ℝ)) * ((3 : ℝ) ^ (1 / 4 : ℝ) * (1 + r2) ^ (-(1 / 2 : ℝ)))) ^ 3
  rw [mul_pow, mul_pow, show (Real.sqrt 3)⁻¹ * ε *
        ((ε ^ (-(1 / 2 : ℝ))) ^ 3 * (((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 3 *
          ((1 + r2) ^ (-(1 / 2 : ℝ))) ^ 3)) =
      (ε * (ε ^ (-(1 / 2 : ℝ))) ^ 3) * ((Real.sqrt 3)⁻¹ * ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 3) *
        ((1 + r2) ^ (-(1 / 2 : ℝ))) ^ 3 by ring,
    hε_cube, h3_inv, hr_cube, hr_half]
  have hpos32 : 0 < (1 + r2) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hr1 _
  field_simp [hpos32.ne']
  ring

private lemma sum_Utj_four_mul_Z0tj_rot_eq {k : ℕ} (hk : 1 ≤ k) {t β : ℝ} (ht : 0 < t)
    (hβ : β < -Real.sqrt 2) (x : EuclideanSpace ℝ (Fin 3)) :
    (∑ j : Fin k, Utj k t β j (rot (2 * Real.pi / k) x) ^ 4 *
      Z0tj k t β j (rot (2 * Real.pi / k) x)) =
    ∑ j : Fin k, Utj k t β j x ^ 4 * Z0tj k t β j x := by
  have hpt (y : EuclideanSpace ℝ (Fin 3)) :
      (∑ j : Fin k, Utj k t β j y ^ 4 * Z0tj k t β j y) =
      (1 / 2 : ℝ) * (∑ j : Fin k, Utj k t β j y ^ (5 : ℝ)) -
        (Real.sqrt 3)⁻¹ * (t * deltaBeta β) * (∑ j : Fin k, Utj k t β j y ^ (7 : ℝ)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Z0tj_eq_half_Utj_sub_cube ht hβ j y,
      show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [hpt, hpt, sum_Utj_rpow_rot_eq (k := k) hk t β 5 x,
    sum_Utj_rpow_rot_eq (k := k) hk t β 7 x]

private lemma abs_sum_Utj_four_Z0tj_sub_V4_Zkt_le {k : ℕ} [NeZero k] {t β : ℝ}
    (ht : 0 ≤ t) (hβ : β < -Real.sqrt 2) (x : EuclideanSpace ℝ (Fin 3)) :
    |(∑ j : Fin k, Utj k t β j x ^ 4 * Z0tj k t β j x) - V k t β x ^ 4 * Zkt k t β x| ≤
      32 * (Utj k t β 0 x ^ 4 * (∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x) +
        (∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x) ^ 5) := by
  set a := Utj k t β (0 : Fin k) x
  set S := ∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x
  set z0 := Z0tj k t β (0 : Fin k) x
  set zS := ∑ j ∈ Finset.univ.erase (0 : Fin k), Z0tj k t β j x
  have ha : 0 ≤ a := Utj_nonneg ht hβ 0 x
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ Utj_nonneg ht hβ j x
  have hz_j (j : Fin k) : |Z0tj k t β j x| ≤ Utj k t β j x := by
    rw [Z0tj_def, Utj_def]
    exact abs_Z0Bubble_le_bubble (mul_nonneg ht (deltaBeta_pos hβ).le) _ x
  have hz0 : |z0| ≤ a := hz_j 0
  have hzS : |zS| ≤ S :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hz_j j)
  have hztot : |z0 + zS| ≤ a + S := (abs_add_le z0 zS).trans (add_le_add hz0 hzS)
  have htail : |∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x ^ 4 * Z0tj k t β j x| ≤
      S ^ 5 := by
    have hle : ∀ j ∈ Finset.univ.erase (0 : Fin k),
        |Utj k t β j x ^ 4 * Z0tj k t β j x| ≤ S ^ 4 * Utj k t β j x := fun j hj ↦ by
      have hj_le : Utj k t β j x ≤ S :=
        Finset.single_le_sum (fun i _ ↦ Utj_nonneg ht hβ i x) hj
      rw [abs_mul, abs_of_nonneg (pow_nonneg (Utj_nonneg ht hβ j x) 4)]
      exact mul_le_mul (pow_le_pow_left₀ (Utj_nonneg ht hβ j x) hj_le 4) (hz_j j)
        (abs_nonneg _) (pow_nonneg hS 4)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hle).trans_eq ?_)
    rw [← Finset.mul_sum]; ring
  have hprod (m n : ℕ) (hmn : m + n = 5) (hn1 : 1 ≤ n) : a ^ m * S ^ n ≤ a ^ 4 * S + S ^ 5 := by
    rcases le_total a S with h | h
    · exact le_add_of_nonneg_of_le (by positivity) ((mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ ha h m) (pow_nonneg hS n)).trans_eq (by rw [← pow_add, hmn]))
    · exact le_add_of_le_of_nonneg ((by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn1] :
        a ^ m * S ^ n = a ^ m * S ^ (n - 1) * S).trans_le ((by gcongr :
        a ^ m * S ^ (n - 1) * S ≤ a ^ m * a ^ (n - 1) * S).trans_eq
          (by rw [← pow_add, show m + (n - 1) = 4 by omega]))) (by positivity)
  have hV : V k t β x = a + S := V_eq_Utj_zero_add_sum t β x
  have hZ : Zkt k t β x = z0 + zS := by
    rw [Zkt_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  have hsum : (∑ j : Fin k, Utj k t β j x ^ 4 * Z0tj k t β j x) =
      a ^ 4 * z0 + ∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x ^ 4 * Z0tj k t β j x :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
  rw [abs_sub_comm, hV, hZ, hsum,
    show (a + S) ^ 4 * (z0 + zS) -
        (a ^ 4 * z0 + ∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x ^ 4 * Z0tj k t β j x) =
      a ^ 4 * zS + (4 * a ^ 3 * S + 6 * a ^ 2 * S ^ 2 + 4 * a * S ^ 3 + S ^ 4) * (z0 + zS) -
        ∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x ^ 4 * Z0tj k t β j x by ring]
  have h1 : |a ^ 4 * zS| ≤ a ^ 4 * S := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg ha 4)]
    exact mul_le_mul_of_nonneg_left hzS (pow_nonneg ha 4)
  have h2 : |(4 * a ^ 3 * S + 6 * a ^ 2 * S ^ 2 + 4 * a * S ^ 3 + S ^ 4) * (z0 + zS)| ≤
      (4 * a ^ 3 * S + 6 * a ^ 2 * S ^ 2 + 4 * a * S ^ 3 + S ^ 4) * (a + S) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hztot (by positivity)
  have htri : |a ^ 4 * zS +
        (4 * a ^ 3 * S + 6 * a ^ 2 * S ^ 2 + 4 * a * S ^ 3 + S ^ 4) * (z0 + zS) -
        ∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x ^ 4 * Z0tj k t β j x| ≤
      a ^ 4 * S + (4 * a ^ 3 * S + 6 * a ^ 2 * S ^ 2 + 4 * a * S ^ 3 + S ^ 4) * (a + S) +
        S ^ 5 :=
    ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) htail)).trans
      (add_le_add (add_le_add h1 h2) le_rfl)
  have p32 := hprod 3 2 rfl (by omega)
  have p23 := hprod 2 3 rfl (by omega)
  have p14 := hprod 1 4 rfl (by omega)
  rw [pow_one] at p14
  linarith [mul_nonneg (pow_nonneg ha 4) hS, pow_nonneg hS 5]

/-- Sharp `O(δ_β ‖ψ‖)` estimate (`\ref{P.reduction3}`, L1673): for `ψ ∈ \mathcal{K}_{k,t}^\perp`,
`|⟪L₂*(ψ), Z_{k,t}⟫| ≤ C * δ_β * ‖ψ‖` uniformly on `t ∈ [a, b]`. -/
theorem abs_inner_L2StarDotH1_ZktD1p0_le (k : ℕ) (hk : 2 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    ∃ β₀ < -Real.sqrt 2, ∃ C > 0, ∀ {β : ℝ}, β ≤ β₀ → ∀ {t : ℝ}, t ∈ Icc a b →
      ∀ {ψ : DotH1}, ψ ∈ KktPerp k t β →
        |⟪L2StarDotH1 k t β ψ, ZktD1p0 k t β⟫_ℝ| ≤ C * deltaBeta β * ‖ψ‖ := by
  let _ := fact_dual_rm
  let _ : NeZero k := ⟨by omega⟩
  have hb : 0 < b := ha.trans hab
  set S := TauCeti.sharpSobolevConst 3 2
  have hS : 0 < S := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  obtain ⟨Cp3, hCp3, hPV3⟩ := lemma_PremoselliVetois_fixed_k k hk (ν := 24 / 5) (γ := 6 / 5)
    (by norm_num) (by norm_num) (by norm_num) ha hab
  obtain ⟨Cp4, hCp4, hPV4⟩ := lemma_PremoselliVetois_fixed_k k hk (ν := 0) (γ := 6)
    (by norm_num) (by norm_num) (by norm_num) ha hab
  obtain ⟨B_δ, hB_δ⟩ := Filter.eventually_atBot.mp
    ((Metric.tendsto_nhds.mp tendsto_deltaBeta_atBot) (min (1 / (2 * b)) 1) (by positivity))
  let β₀ : ℝ := min B_δ (-Real.sqrt 2 - 1)
  have hβ₀_lt : β₀ < -Real.sqrt 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let C_lp : ℝ := ((k : ℝ) * (64 : ℝ) ^ (6 / 5 : ℝ) * (2 * Cp3 + 2 * Cp4)) ^ (5 / 6 : ℝ)
  have hClp : 0 < C_lp := by dsimp only [C_lp]; positivity
  refine ⟨β₀, hβ₀_lt, 5 * S * C_lp + 1, by positivity, fun {β} hβ_le {t} ht {ψ} hψ_K ↦ ?_⟩
  have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_le hβ₀_lt
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ := deltaBeta_pos hβ
  have htd : 0 < t * deltaBeta β := mul_pos ht0 hδ
  have hδ_lt : deltaBeta β < min (1 / (2 * b)) 1 := by
    have h0 := hB_δ β (hβ_le.trans (min_le_left _ _))
    rwa [Real.dist_eq, sub_zero, abs_of_pos hδ] at h0
  have htδ_lt1 : t * deltaBeta β < 1 := by
    have hbδ : b * deltaBeta β < b * (1 / (2 * b)) :=
      mul_lt_mul_of_pos_left (hδ_lt.trans_le (min_le_left _ _)) hb
    have hhalf : b * (1 / (2 * b)) = 1 / 2 := by field_simp [hb.ne']
    have hle : t * deltaBeta β ≤ b * deltaBeta β := mul_le_mul_of_nonneg_right ht.2 hδ.le
    linarith
  have hδ_le1 : deltaBeta β ≤ 1 := hδ_lt.le.trans (min_le_right _ _)
  have hψ_orth := (mem_KktPerp_iff.mp hψ_K).2
  have hL2 : ⟪L2StarDotH1 k t β ψ, ZktD1p0 k t β⟫_ℝ =
      (-5 : ℝ) * (∫ x, V k t β x ^ 4 * Zkt k t β x * embVal ψ x) := by
    rw [inner_L2StarDotH1 ht0 hβ, hψ_orth, zero_sub, ← neg_mul]
    congr 1
    exact integral_congr_ae ((embVal_ZktD1p0_ae ht0 hβ).mono fun x hx ↦ by
      dsimp only; rw [hx]; ring)
  have hm_j (j : Fin k) :
      MemLp (fun x ↦ Utj k t β j x ^ 4 * Z0tj k t β j x) (Sobolev.sobolevDualExp 3) volume := by
    have hu_j : MemLp (Utj k t β j) 6 volume := by
      have : Utj k t β j = bubble (t * deltaBeta β) (xi k t β j) := funext (Utj_def k t β j)
      rw [this]; exact memLp_bubble htd _
    have hz_j : MemLp (Z0tj k t β j) 6 volume := by
      have : Z0tj k t β j = Z0Bubble (t * deltaBeta β) (xi k t β j) := funext (Z0tj_def k t β j)
      rw [this]; exact memLp_Z0Bubble htd _
    exact (memLp_dual_of_five_memLp_six hu_j hu_j hu_j hu_j hz_j).ae_eq
      (ae_of_all _ fun _ ↦ by ring)
  have hm_sum : MemLp (fun x ↦ ∑ j : Fin k, Utj k t β j x ^ 4 * Z0tj k t β j x)
      (Sobolev.sobolevDualExp 3) volume :=
    memLp_finset_sum_fn Finset.univ fun j _ ↦ hm_j j
  have hm_V4Z : MemLp (fun x ↦ V k t β x ^ 4 * Zkt k t β x)
      (Sobolev.sobolevDualExp 3) volume :=
    (memLp_dual_of_five_memLp_six (memLp_V ht0 hβ) (memLp_V ht0 hβ) (memLp_V ht0 hβ)
      (memLp_V ht0 hβ) (memLp_Zkt ht0 hβ)).ae_eq (ae_of_all _ fun _ ↦ by ring)
  let gFn := fun x ↦ (∑ j : Fin k, Utj k t β j x ^ 4 * Z0tj k t β j x) -
    V k t β x ^ 4 * Zkt k t β x
  have hm_g : MemLp gFn (Sobolev.sobolevDualExp 3) volume := hm_sum.sub hm_V4Z
  have hZ_sum : (0 : ℝ) = (5 : ℝ) * (∫ x,
      (∑ j : Fin k, Utj k t β j x ^ 4 * Z0tj k t β j x) * embVal ψ x) := by
    have hz0 : ⟪ZktD1p0 k t β, ψ⟫_ℝ = 0 := by rw [real_inner_comm, hψ_orth]
    rw [← hz0, ZktD1p0_def, sum_inner]
    simp_rw [Z0tjD1p0_def, inner_Z0BubbleD1p0 htd, ← Utj_def, ← Z0tj_def]
    rw [← Finset.mul_sum,
      ← integral_finset_sum_fn _ fun j _ ↦ integrable_mul_embVal (hm_j j) ψ]
    exact congrArg ((5 : ℝ) * ·)
      (integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [Finset.sum_mul]))
  have h_id : ⟪L2StarDotH1 k t β ψ, ZktD1p0 k t β⟫_ℝ =
      5 * ∫ x, gFn x * embVal ψ x := by
    rw [hL2]
    have hsub := integral_sub (integrable_mul_embVal hm_sum ψ) (integrable_mul_embVal hm_V4Z ψ)
    calc (-5 : ℝ) * (∫ x, V k t β x ^ 4 * Zkt k t β x * embVal ψ x)
        = 0 - 5 * (∫ x, V k t β x ^ 4 * Zkt k t β x * embVal ψ x) := by ring
      _ = 5 * (∫ x, (∑ j : Fin k, Utj k t β j x ^ 4 * Z0tj k t β j x) * embVal ψ x) -
            5 * (∫ x, V k t β x ^ 4 * Zkt k t β x * embVal ψ x) := by rw [← hZ_sum]
      _ = 5 * ((∫ x, (∑ j : Fin k, Utj k t β j x ^ 4 * Z0tj k t β j x) * embVal ψ x) -
            (∫ x, V k t β x ^ 4 * Zkt k t β x * embVal ψ x)) := by ring
      _ = 5 * ∫ x, gFn x * embVal ψ x := by
          rw [← hsub]
          exact congrArg ((5 : ℝ) * ·)
            (integral_congr_ae (ae_of_all _ fun _ ↦ by dsimp only [gFn]; ring))
  have hm_g65 : MemLp (fun x ↦ |gFn x|) (ENNReal.ofReal (6 / 5 : ℝ)) volume := by
    rw [← Sobolev.sobolevDualExp_three]; exact hm_g.abs
  have hg_int : Integrable (fun x ↦ |gFn x| ^ (6 / 5 : ℝ)) volume := by
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6 / 5), Real.norm_of_nonneg
      (abs_nonneg _)] using hm_g65.integrable_norm_rpow (by simp) ENNReal.ofReal_ne_top
  have hg_rot : ∀ x, |gFn (rot (2 * Real.pi / k) x)| ^ (6 / 5 : ℝ) =
      |gFn x| ^ (6 / 5 : ℝ) := fun x ↦ by
    dsimp only [gFn]
    rw [sum_Utj_four_mul_Z0tj_rot_eq (by omega) ht0 hβ x, V_rot_eq (by omega),
      Zkt_rot_eq (by omega)]
  have hi_pv1 := integrableOn_Omega1_PremoselliVetois hk (ν := 24 / 5) (γ := 6 / 5)
    (by norm_num) (by norm_num) (by norm_num) ht0 hβ
  have hi_pv2 := integrableOn_Omega1_PremoselliVetois hk (ν := 0) (γ := 6)
    (by norm_num) (by norm_num) (by norm_num) ht0 hβ
  have hpt_g (x) : |gFn x| ^ (6 / 5 : ℝ) ≤
      (64 : ℝ) ^ (6 / 5 : ℝ) *
        (U x ^ ((6 : ℝ) - 24 / 5 - 6 / 5) * Utj k t β 0 x ^ (24 / 5 : ℝ) *
            (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ (6 / 5 : ℝ) +
          U x ^ ((6 : ℝ) - 0 - 6) * Utj k t β 0 x ^ (0 : ℝ) *
            (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ (6 : ℝ)) := by
    have hU0 := Utj_nonneg ht0.le hβ (0 : Fin k) x
    have hS_nn : 0 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x :=
      Finset.sum_nonneg fun j _ ↦ Utj_nonneg ht0.le hβ j x
    have hadd := add_rpow_le_two_rpow_mul_rm (mul_nonneg (pow_nonneg hU0 4) hS_nn)
      (pow_nonneg hS_nn 5) (by norm_num : (0 : ℝ) ≤ 6 / 5)
    refine (((Real.rpow_le_rpow (abs_nonneg _)
      (abs_sum_Utj_four_Z0tj_sub_V4_Zkt_le ht0.le hβ x) (by norm_num)).trans_eq
      (Real.mul_rpow (by norm_num) (by positivity))).trans
      (mul_le_mul_of_nonneg_left hadd (by positivity))).trans_eq ?_
    rw [← mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 32) (by norm_num : (0 : ℝ) ≤ 2),
      Real.mul_rpow (pow_nonneg hU0 4) hS_nn, ← Real.rpow_natCast (Utj k t β 0 x) 4,
      ← Real.rpow_mul hU0, ← Real.rpow_natCast (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) 5,
      ← Real.rpow_mul hS_nn]
    norm_num
  have hpv3 : ∫ x in Omega1 k t β, U x ^ ((6 : ℝ) - 24 / 5 - 6 / 5) *
      Utj k t β 0 x ^ (24 / 5 : ℝ) *
      (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ (6 / 5 : ℝ) ≤
      2 * Cp3 * deltaBeta β ^ (6 / 5 : ℝ) := by
    have hr1 : deltaBeta β ^ ((24 / 5 + 6 / 5 : ℝ) / 2) ≤ deltaBeta β ^ (6 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ_le1 (by norm_num)
    have hf2 : f2 (deltaBeta β) k (24 / 5) (6 / 5) = deltaBeta β ^ (6 / 5 : ℝ) := by
      rw [f2_def, ite_eq_right_iff.mpr (by norm_num), ite_eq_right_iff.mpr (by norm_num)]
      congr 1; norm_num
    have h0 := hPV3 hβ ht; rw [hf2] at h0
    exact h0.trans ((mul_le_mul_of_nonneg_left (add_le_add hr1 le_rfl) hCp3.le).trans_eq (by ring))
  have hpv4 : ∫ x in Omega1 k t β, U x ^ ((6 : ℝ) - 0 - 6) * Utj k t β 0 x ^ (0 : ℝ) *
      (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ (6 : ℝ) ≤
      2 * Cp4 * deltaBeta β ^ (6 / 5 : ℝ) := by
    have hr2 : deltaBeta β ^ ((0 + 6 : ℝ) / 2) ≤ deltaBeta β ^ (6 / 5 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hδ hδ_le1 (by norm_num)
    have hf2_0 : f2 (deltaBeta β) k 0 6 ≤ deltaBeta β ^ (6 / 5 : ℝ) := by
      rw [f2_def, ite_eq_left_iff.mpr (by norm_num), zero_add, zero_sub]
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have hkinv : (k : ℝ) ^ (-3 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg (by positivity), inv_le_one_iff₀]
        exact Or.inr (Real.one_le_rpow hk1 (by norm_num))
      exact (mul_le_of_le_one_right (by positivity) hkinv).trans
        (by simpa only [zero_add] using hr2)
    exact (hPV4 hβ ht).trans
      ((mul_le_mul_of_nonneg_left (add_le_add hr2 hf2_0) hCp4.le).trans_eq (by ring))
  have hint_all : ∫ x, |gFn x| ^ (6 / 5 : ℝ) ≤
      ((k : ℝ) * (64 : ℝ) ^ (6 / 5 : ℝ) * (2 * Cp3 + 2 * Cp4)) * deltaBeta β ^ (6 / 5 : ℝ) := by
    rw [integral_rot_symm_eq_mul_Omega1_of_integrable hk ht0 hβ htδ_lt1 hg_int (ae_of_all _ hg_rot)]
    have hom : ∫ x in Omega1 k t β, |gFn x| ^ (6 / 5 : ℝ) ≤
        (64 : ℝ) ^ (6 / 5 : ℝ) * (2 * Cp3 * deltaBeta β ^ (6 / 5 : ℝ) +
          2 * Cp4 * deltaBeta β ^ (6 / 5 : ℝ)) := by
      refine (integral_mono hg_int.integrableOn ((hi_pv1.add hi_pv2).const_mul _) hpt_g).trans ?_
      simp only [Pi.add_apply]
      rw [integral_const_mul, integral_add hi_pv1 hi_pv2]
      exact mul_le_mul_of_nonneg_left (add_le_add hpv3 hpv4) (by positivity)
    exact (mul_le_mul_of_nonneg_left hom (Nat.cast_nonneg k)).trans_eq (by ring)
  have hnorm_g : ‖hm_g.toLp gFn‖ ≤ C_lp * deltaBeta β := by
    have h1 := eLpNorm_toReal_le_of_rpow_integral (p := 6 / 5) (by norm_num) hm_g65
      (fun _ ↦ abs_nonneg _) (by positivity) hint_all
    rw [Lp.norm_toLp, Sobolev.sobolevDualExp_three]
    have h_eq_norm : eLpNorm gFn (ENNReal.ofReal (6 / 5)) volume =
        eLpNorm (fun x ↦ |gFn x|) (ENNReal.ofReal (6 / 5)) volume := by
      simpa only [Real.norm_eq_abs] using (eLpNorm_norm gFn hm_g.aestronglyMeasurable).symm
    rw [h_eq_norm]
    refine h1.trans_eq ?_
    rw [one_div_div, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hδ.le,
      show (6 / 5 : ℝ) * (5 / 6 : ℝ) = 1 by norm_num, Real.rpow_one]
  rw [h_id, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
  calc 5 * |∫ x, gFn x * embVal ψ x|
      ≤ 5 * (S * ‖hm_g.toLp gFn‖ * ‖ψ‖) :=
        mul_le_mul_of_nonneg_left (abs_integral_mul_embVal_le hm_g ψ) (by norm_num)
    _ ≤ 5 * (S * (C_lp * deltaBeta β) * ‖ψ‖) := by gcongr
    _ ≤ (5 * S * C_lp + 1) * deltaBeta β * ‖ψ‖ := by nlinarith [mul_nonneg hδ.le (norm_nonneg ψ)]

private lemma abs_posPart_bilin_sub_pt_le {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |max (a + u) 0 ^ 2 * max (b + v) 0 ^ 3 - a ^ 2 * b ^ 3| ≤
      8 * a * b ^ 3 * |u| + 3 * a ^ 2 * b ^ 2 * |v| + 4 * b ^ 3 * |u| ^ 2 +
        3 * a ^ 2 * b * |v| ^ 2 +
        8 * a * |u| * |v| ^ 3 + 4 * |u| ^ 2 * |v| ^ 3 + a ^ 2 * |v| ^ 3 := by
  let x := max (a + u) 0
  let y := max (b + v) 0
  have hx0 : 0 ≤ x := le_max_right _ _
  have hy0 : 0 ≤ y := le_max_right _ _
  have hx_hi : x ≤ a + |u| := max_le (by linarith [le_abs_self u]) (by positivity)
  have hy_hi : y ≤ b + |v| := max_le (by linarith [le_abs_self v]) (by positivity)
  have hdx : |x - a| ≤ |u| := abs_le.mpr
    ⟨by linarith [le_max_left (a + u) 0, neg_abs_le u], by linarith [hx_hi]⟩
  have hdy : |y - b| ≤ |v| := abs_le.mpr
    ⟨by linarith [le_max_left (b + v) 0, neg_abs_le v], by linarith [hy_hi]⟩
  have hx2 : |x ^ 2 - a ^ 2| ≤ 2 * a * |u| + |u| ^ 2 := by
    rw [show x ^ 2 - a ^ 2 = (x - a) * (x + a) by ring, abs_mul,
      abs_of_nonneg (add_nonneg hx0 ha)]
    calc |x - a| * (x + a) ≤ |u| * ((a + |u|) + a) :=
          mul_le_mul hdx (by linarith) (add_nonneg hx0 ha) (abs_nonneg u)
      _ = 2 * a * |u| + |u| ^ 2 := by ring
  have hy3 : |y ^ 3 - b ^ 3| ≤ 3 * b ^ 2 * |v| + 3 * b * |v| ^ 2 + |v| ^ 3 := by
    have hyb_nn : 0 ≤ y ^ 2 + y * b + b ^ 2 :=
      add_nonneg (add_nonneg (sq_nonneg y) (mul_nonneg hy0 hb)) (sq_nonneg b)
    rw [show y ^ 3 - b ^ 3 = (y - b) * (y ^ 2 + y * b + b ^ 2) by ring, abs_mul,
      abs_of_nonneg hyb_nn]
    have hquad : y ^ 2 + y * b + b ^ 2 ≤ 3 * b ^ 2 + 3 * b * |v| + |v| ^ 2 := by
      have hy2 : y ^ 2 ≤ (b + |v|) ^ 2 := pow_le_pow_left₀ hy0 hy_hi 2
      have hyb : y * b ≤ (b + |v|) * b := mul_le_mul_of_nonneg_right hy_hi hb
      linarith
    calc |y - b| * (y ^ 2 + y * b + b ^ 2)
        ≤ |v| * (3 * b ^ 2 + 3 * b * |v| + |v| ^ 2) :=
          mul_le_mul hdy hquad hyb_nn (abs_nonneg v)
      _ = 3 * b ^ 2 * |v| + 3 * b * |v| ^ 2 + |v| ^ 3 := by ring
  have hy_cube : y ^ 3 ≤ 4 * b ^ 3 + 4 * |v| ^ 3 := by
    calc y ^ 3 ≤ (b + |v|) ^ 3 := pow_le_pow_left₀ hy0 hy_hi 3
      _ ≤ 4 * b ^ 3 + 4 * |v| ^ 3 := by
          have h1 : (b - |v|) ^ 2 * (b + |v|) ≥ 0 := mul_nonneg (sq_nonneg _) (by positivity)
          nlinarith [abs_nonneg v]
  have hsplit : x ^ 2 * y ^ 3 - a ^ 2 * b ^ 3 =
      (x ^ 2 - a ^ 2) * y ^ 3 + a ^ 2 * (y ^ 3 - b ^ 3) := by ring
  change |x ^ 2 * y ^ 3 - a ^ 2 * b ^ 3| ≤ _
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (pow_nonneg hy0 3), abs_mul, abs_of_nonneg (sq_nonneg a)]
  have p1 : |x ^ 2 - a ^ 2| * y ^ 3 ≤
      (2 * a * |u| + |u| ^ 2) * (4 * b ^ 3 + 4 * |v| ^ 3) :=
    mul_le_mul hx2 hy_cube (pow_nonneg hy0 3) (by positivity)
  have p2 : a ^ 2 * |y ^ 3 - b ^ 3| ≤
      a ^ 2 * (3 * b ^ 2 * |v| + 3 * b * |v| ^ 2 + |v| ^ 3) :=
    mul_le_mul_of_nonneg_left hy3 (sq_nonneg a)
  linarith

private lemma integrable_add_pt {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    Integrable (fun x ↦ f x + g x) volume :=
  hf.add hg

/-- Six-fold `L⁶` Hölder integrability and `toReal` norm bound on `ℝ³`. -/
theorem integral_six_L6_toReal_le_m3 {f₁ f₂ f₃ f₄ f₅ f₆ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (h₁ : MemLp f₁ 6 volume) (h₂ : MemLp f₂ 6 volume) (h₃ : MemLp f₃ 6 volume)
    (h₄ : MemLp f₄ 6 volume) (h₅ : MemLp f₅ 6 volume) (h₆ : MemLp f₆ 6 volume)
    (n₁ : ∀ x, 0 ≤ f₁ x) (n₂ : ∀ x, 0 ≤ f₂ x) (n₃ : ∀ x, 0 ≤ f₃ x)
    (n₄ : ∀ x, 0 ≤ f₄ x) (n₅ : ∀ x, 0 ≤ f₅ x) (n₆ : ∀ x, 0 ≤ f₆ x) :
    Integrable (fun x ↦ f₁ x * f₂ x * f₃ x * f₄ x * f₅ x * f₆ x) volume ∧
    ∫ x, f₁ x * f₂ x * f₃ x * f₄ x * f₅ x * f₆ x ≤
      (eLpNorm f₁ 6 volume).toReal * (eLpNorm f₂ 6 volume).toReal *
        (eLpNorm f₃ 6 volume).toReal * (eLpNorm f₄ 6 volume).toReal *
        (eLpNorm f₅ 6 volume).toReal * (eLpNorm f₆ 6 volume).toReal := by
  let _ := fact_dual_rm
  have hm5 := memLp_dual_of_five_memLp_six h₁ h₂ h₃ h₄ h₅
  have h6' : MemLp f₆ (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) volume := by
    rw [Sobolev.ofReal_sobolevConjugate_three_two]; exact h₆
  have _ : (Sobolev.sobolevDualExp 3).HolderConjugate
      (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) :=
    Sobolev.holderConjugate_sobolevDualExp (by omega : 3 ≤ 3)
  have hint : Integrable (fun x ↦ f₁ x * f₂ x * f₃ x * f₄ x * f₅ x * f₆ x) volume :=
    memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hm5 h6')
  refine ⟨hint, ?_⟩
  have hlp5 := norm_toLp_dual_le_mul_five_six hm5 h₁ h₂ h₃ h₄ h₅ (c := 1) (by norm_num)
    (ae_of_all _ fun x ↦ by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (n₁ x) (n₂ x))
        (n₃ x)) (n₄ x)) (n₅ x)), abs_of_nonneg (n₁ x), abs_of_nonneg (n₂ x),
        abs_of_nonneg (n₃ x), abs_of_nonneg (n₄ x), abs_of_nonneg (n₅ x)]
      exact le_of_eq (by ring))
  have h_holder : eLpNorm (fun x ↦ (f₁ x * f₂ x * f₃ x * f₄ x * f₅ x) * f₆ x) 1 volume ≤
      eLpNorm (fun x ↦ f₁ x * f₂ x * f₃ x * f₄ x * f₅ x) (Sobolev.sobolevDualExp 3) volume *
        eLpNorm f₆ (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) volume := by
    simpa only [ENNReal.coe_one, one_mul] using eLpNorm_le_eLpNorm_mul_eLpNorm (μ := volume)
      (p := Sobolev.sobolevDualExp 3) (q := ENNReal.ofReal (TauCeti.sobolevConjugate 3 2))
      (r := 1) (· * ·) 1 continuous_mul hm5.aestronglyMeasurable h6'.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by rw [one_mul, nnNorm_mul])
  have h_int_eq : (∫ x, f₁ x * f₂ x * f₃ x * f₄ x * f₅ x * f₆ x) =
      (eLpNorm (fun x ↦ (f₁ x * f₂ x * f₃ x * f₄ x * f₅ x) * f₆ x) 1 volume).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
    have hnn_pt (x) : 0 ≤ f₁ x * f₂ x * f₃ x * f₄ x * f₅ x * f₆ x :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (n₁ x) (n₂ x)) (n₃ x))
        (n₄ x)) (n₅ x)) (n₆ x)
    have h_l : (∫⁻ x, ‖(f₁ x * f₂ x * f₃ x * f₄ x * f₅ x) * f₆ x‖ₑ) =
        ENNReal.ofReal (∫ x, f₁ x * f₂ x * f₃ x * f₄ x * f₅ x * f₆ x) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn_pt)]
      exact lintegral_congr_ae (ae_of_all _ fun x ↦ Real.eNorm_of_nonneg (hnn_pt x))
    rw [h_l, ENNReal.toReal_ofReal (integral_nonneg hnn_pt)]
  rw [h_int_eq]
  have h_tr := ENNReal.toReal_mono (ENNReal.mul_ne_top hm5.eLpNorm_ne_top h6'.eLpNorm_ne_top)
    h_holder
  rw [ENNReal.toReal_mul, Sobolev.ofReal_sobolevConjugate_three_two] at h_tr
  rw [Lp.norm_toLp] at hlp5
  exact h_tr.trans ((mul_le_mul_of_nonneg_right hlp5 ENNReal.toReal_nonneg).trans_eq (by ring))

private lemma integral_three_halves_six_six_le {f g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f (ENNReal.ofReal (3 / 2 : ℝ)) volume)
    (hg₁ : MemLp g₁ 6 volume) (hg₂ : MemLp g₂ 6 volume)
    (nf : ∀ x, 0 ≤ f x) (ng₁ : ∀ x, 0 ≤ g₁ x) (ng₂ : ∀ x, 0 ≤ g₂ x) :
    Integrable (fun x ↦ f x * g₁ x * g₂ x) volume ∧
    ∫ x, f x * g₁ x * g₂ x ≤
      (eLpNorm f (ENNReal.ofReal (3 / 2 : ℝ)) volume).toReal *
        (eLpNorm g₁ 6 volume).toReal * (eLpNorm g₂ 6 volume).toReal := by
  let _ := fact_dual_rm
  have hm := memLp_dual_of_three_halves_six hf hg₁
  have hg₂' : MemLp g₂ (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) volume := by
    rw [Sobolev.ofReal_sobolevConjugate_three_two]; exact hg₂
  have _ : (Sobolev.sobolevDualExp 3).HolderConjugate
      (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) :=
    Sobolev.holderConjugate_sobolevDualExp (by omega : 3 ≤ 3)
  have hint : Integrable (fun x ↦ f x * g₁ x * g₂ x) volume :=
    memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hm hg₂')
  refine ⟨hint, ?_⟩
  have hlp := norm_toLp_dual_le_mul_three_halves_six hm hf hg₁ (c := 1) (by norm_num)
    (ae_of_all _ fun x ↦ by
      rw [abs_of_nonneg (mul_nonneg (nf x) (ng₁ x)), abs_of_nonneg (nf x), abs_of_nonneg (ng₁ x)]
      ring_nf; exact le_rfl)
  have h_holder : eLpNorm (fun x ↦ (f x * g₁ x) * g₂ x) 1 volume ≤
      eLpNorm (fun x ↦ f x * g₁ x) (Sobolev.sobolevDualExp 3) volume *
        eLpNorm g₂ (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) volume := by
    simpa only [ENNReal.coe_one, one_mul] using eLpNorm_le_eLpNorm_mul_eLpNorm (μ := volume)
      (p := Sobolev.sobolevDualExp 3) (q := ENNReal.ofReal (TauCeti.sobolevConjugate 3 2))
      (r := 1) (· * ·) 1 continuous_mul hm.aestronglyMeasurable hg₂'.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by rw [one_mul, nnNorm_mul])
  have h_int_eq : (∫ x, f x * g₁ x * g₂ x) =
      (eLpNorm (fun x ↦ (f x * g₁ x) * g₂ x) 1 volume).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable]
    have hnn_pt (x) : 0 ≤ f x * g₁ x * g₂ x := mul_nonneg (mul_nonneg (nf x) (ng₁ x)) (ng₂ x)
    have h_l : (∫⁻ x, ‖(f x * g₁ x) * g₂ x‖ₑ) =
        ENNReal.ofReal (∫ x, f x * g₁ x * g₂ x) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn_pt)]
      exact lintegral_congr_ae (ae_of_all _ fun x ↦ Real.eNorm_of_nonneg (hnn_pt x))
    rw [h_l, ENNReal.toReal_ofReal (integral_nonneg hnn_pt)]
  rw [h_int_eq]
  have h_tr := ENNReal.toReal_mono (ENNReal.mul_ne_top hm.eLpNorm_ne_top hg₂'.eLpNorm_ne_top)
    h_holder
  rw [ENNReal.toReal_mul, Sobolev.ofReal_sobolevConjugate_three_two] at h_tr
  rw [Lp.norm_toLp] at hlp
  exact h_tr.trans ((mul_le_mul_of_nonneg_right hlp ENNReal.toReal_nonneg).trans_eq (by ring))

private lemma norm_toLp_beta_U_cubed_V_sq_le (k : ℕ) (hk : 2 ≤ k) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    let _ := fact_dual_rm
    ∃ β₀ < -Real.sqrt 2, ∃ C > 0, ∀ {β : ℝ} (_hβ : β < -Real.sqrt 2), β ≤ β₀ →
      ∀ {t : ℝ}, t ∈ Icc a b →
      ∀ hm : MemLp (fun x ↦ |β| * U x ^ 3 * V k t β x ^ 2) (Sobolev.sobolevDualExp 3) volume,
        ‖hm.toLp _‖ ≤ C * deltaBeta β * (1 + |β|) := by
  let _ := fact_dual_rm
  let _ : NeZero k := ⟨by omega⟩
  have hb : 0 < b := ha.trans hab
  obtain ⟨CE, hCE, h_err⟩ := prop_error k hk ha hab
  obtain ⟨Cp3, hCp3, hPV3⟩ := lemma_PremoselliVetois_fixed_k k hk (ν := 24 / 5) (γ := 6 / 5)
    (by norm_num) (by norm_num) (by norm_num) ha hab
  obtain ⟨Cp4, hCp4, hPV4⟩ := lemma_PremoselliVetois_fixed_k k hk (ν := 0) (γ := 6)
    (by norm_num) (by norm_num) (by norm_num) ha hab
  obtain ⟨B_δ, hB_δ⟩ := Filter.eventually_atBot.mp
    ((Metric.tendsto_nhds.mp tendsto_deltaBeta_atBot) (min (1 / (2 * b)) 1) (by positivity))
  let β₀ : ℝ := min B_δ (-Real.sqrt 2 - 1)
  have hβ₀_lt : β₀ < -Real.sqrt 2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let C_v5 : ℝ := ((k : ℝ) * (64 : ℝ) ^ (6 / 5 : ℝ) * (2 * Cp3 + 2 * Cp4)) ^ (5 / 6 : ℝ)
  refine ⟨β₀, hβ₀_lt, CE + C_v5 + 1, by dsimp only [C_v5]; positivity,
    fun {β} hβ hβ_le {t} ht hm ↦ ?_⟩
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ := deltaBeta_pos hβ
  have hδ_lt : deltaBeta β < min (1 / (2 * b)) 1 := by
    have h0 := hB_δ β (hβ_le.trans (min_le_left _ _))
    rwa [Real.dist_eq, sub_zero, abs_of_pos hδ] at h0
  have htδ_lt1 : t * deltaBeta β < 1 := by
    have hbδ : b * deltaBeta β < b * (1 / (2 * b)) :=
      mul_lt_mul_of_pos_left (hδ_lt.trans_le (min_le_left _ _)) hb
    have hhalf : b * (1 / (2 * b)) = 1 / 2 := by field_simp [hb.ne']
    have hle : t * deltaBeta β ≤ b * deltaBeta β := mul_le_mul_of_nonneg_right ht.2 hδ.le
    linarith
  have hδ_le1 : deltaBeta β ≤ 1 := hδ_lt.le.trans (min_le_right _ _)
  let fV5 := fun x ↦ V k t β x ^ 5 - ∑ j : Fin k, Utj k t β j x ^ 5
  have hm_V5 : MemLp fV5 (Sobolev.sobolevDualExp 3) volume :=
    ((memLp_dual_of_five_memLp_six (memLp_V ht0 hβ) (memLp_V ht0 hβ) (memLp_V ht0 hβ)
      (memLp_V ht0 hβ) (memLp_V ht0 hβ)).ae_eq (ae_of_all _ fun _ ↦ by ring)).sub
      (memLp_finset_sum_fn Finset.univ fun j _ ↦ by
        have hu_j : MemLp (Utj k t β j) 6 volume := by
          have : Utj k t β j = bubble (t * deltaBeta β) (xi k t β j) := funext (Utj_def k t β j)
          rw [this]; exact memLp_bubble (mul_pos ht0 hδ) _
        exact (memLp_dual_of_five_memLp_six hu_j hu_j hu_j hu_j hu_j).ae_eq
          (ae_of_all _ fun _ ↦ by ring))
  have hm_V5_65 : MemLp (fun x ↦ |fV5 x|) (ENNReal.ofReal (6 / 5 : ℝ)) volume := by
    rw [← Sobolev.sobolevDualExp_three]; exact hm_V5.abs
  have hv5_int : Integrable (fun x ↦ |fV5 x| ^ (6 / 5 : ℝ)) volume := by
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 6 / 5),
      Real.norm_of_nonneg (abs_nonneg _)] using hm_V5_65.integrable_norm_rpow (by simp)
      ENNReal.ofReal_ne_top
  have hv5_rot : ∀ x, |fV5 (rot (2 * Real.pi / k) x)| ^ (6 / 5 : ℝ) =
      |fV5 x| ^ (6 / 5 : ℝ) := fun x ↦ by
    dsimp only [fV5]
    rw [V_rot_eq (by omega : 1 ≤ k)]
    have hsum := sum_Utj_rpow_rot_eq (k := k) (by omega) t β 5 x
    simpa only [Real.rpow_ofNat] using
      congrArg (fun s ↦ |V k t β x ^ 5 - s| ^ (6 / 5 : ℝ)) hsum
  have hpt_v5 (x) : |fV5 x| ≤
      32 * (Utj k t β 0 x ^ 4 * (∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x) +
        (∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x) ^ 5) := by
    set a0 := Utj k t β (0 : Fin k) x
    set S0 := ∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x
    have ha0 := Utj_nonneg ht0.le hβ (0 : Fin k) x
    have hS0 : 0 ≤ S0 := Finset.sum_nonneg fun j _ ↦ Utj_nonneg ht0.le hβ j x
    have hle_sum : ∑ j : Fin k, Utj k t β j x ^ 5 ≤ V k t β x ^ 5 := by
      rw [V_def]
      calc ∑ j : Fin k, Utj k t β j x ^ 5
          ≤ ∑ j : Fin k, (∑ i : Fin k, Utj k t β i x) ^ 4 * Utj k t β j x :=
            Finset.sum_le_sum fun j _ ↦ by
              have := Finset.single_le_sum (fun i _ ↦ Utj_nonneg ht0.le hβ i x)
                (Finset.mem_univ j)
              exact (by ring : Utj k t β j x ^ 5 = Utj k t β j x ^ 4 * Utj k t β j x).trans_le
                (mul_le_mul_of_nonneg_right
                  (pow_le_pow_left₀ (Utj_nonneg ht0.le hβ j x) this 4)
                  (Utj_nonneg ht0.le hβ j x))
        _ = (∑ j : Fin k, Utj k t β j x) ^ 5 := by rw [← Finset.mul_sum]; ring
    have hprod (m n : ℕ) (hmn : m + n = 5) (hn1 : 1 ≤ n) :
        a0 ^ m * S0 ^ n ≤ a0 ^ 4 * S0 + S0 ^ 5 := by
      rcases le_total a0 S0 with h | h
      · exact le_add_of_nonneg_of_le (by positivity) ((mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ ha0 h m) (pow_nonneg hS0 n)).trans_eq (by rw [← pow_add, hmn]))
      · exact le_add_of_le_of_nonneg ((by rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hn1] :
          a0 ^ m * S0 ^ n = a0 ^ m * S0 ^ (n - 1) * S0).trans_le ((by gcongr :
          a0 ^ m * S0 ^ (n - 1) * S0 ≤ a0 ^ m * a0 ^ (n - 1) * S0).trans_eq
            (by rw [← pow_add, show m + (n - 1) = 4 by omega]))) (by positivity)
    have hsplit : ∑ j : Fin k, Utj k t β j x ^ 5 =
        a0 ^ 5 + ∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x ^ 5 :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ 0)).symm
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x ^ 5 :=
      Finset.sum_nonneg fun j _ ↦ pow_nonneg (Utj_nonneg ht0.le hβ j x) 5
    dsimp only [fV5]
    rw [abs_of_nonneg (sub_nonneg.mpr hle_sum), V_eq_Utj_zero_add_sum t β x, hsplit]
    have p32 := hprod 3 2 rfl (by omega); have p23 := hprod 2 3 rfl (by omega)
    have p14 := hprod 1 4 rfl (by omega); rw [pow_one] at p14
    linarith [mul_nonneg (pow_nonneg ha0 4) hS0, pow_nonneg hS0 5]
  have hi_pv1 := integrableOn_Omega1_PremoselliVetois hk (ν := 24 / 5) (γ := 6 / 5)
    (by norm_num) (by norm_num) (by norm_num) ht0 hβ
  have hi_pv2 := integrableOn_Omega1_PremoselliVetois hk (ν := 0) (γ := 6)
    (by norm_num) (by norm_num) (by norm_num) ht0 hβ
  have hpt_v5_rpow (x) : |fV5 x| ^ (6 / 5 : ℝ) ≤
      (64 : ℝ) ^ (6 / 5 : ℝ) *
        (U x ^ ((6 : ℝ) - 24 / 5 - 6 / 5) * Utj k t β 0 x ^ (24 / 5 : ℝ) *
            (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ (6 / 5 : ℝ) +
          U x ^ ((6 : ℝ) - 0 - 6) * Utj k t β 0 x ^ (0 : ℝ) *
            (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) ^ (6 : ℝ)) := by
    have hU0 := Utj_nonneg ht0.le hβ (0 : Fin k) x
    have hS_nn : 0 ≤ ∑ j ∈ Finset.univ.erase (0 : Fin k), Utj k t β j x :=
      Finset.sum_nonneg fun j _ ↦ Utj_nonneg ht0.le hβ j x
    have hadd := add_rpow_le_two_rpow_mul_rm (mul_nonneg (pow_nonneg hU0 4) hS_nn)
      (pow_nonneg hS_nn 5) (by norm_num : (0 : ℝ) ≤ 6 / 5)
    refine (((Real.rpow_le_rpow (abs_nonneg _) (hpt_v5 x) (by norm_num)).trans_eq
      (Real.mul_rpow (by norm_num) (by positivity))).trans
      (mul_le_mul_of_nonneg_left hadd (by positivity))).trans_eq ?_
    rw [← mul_assoc, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 32) (by norm_num : (0 : ℝ) ≤ 2),
      Real.mul_rpow (pow_nonneg hU0 4) hS_nn, ← Real.rpow_natCast (Utj k t β 0 x) 4,
      ← Real.rpow_mul hU0, ← Real.rpow_natCast (∑ j ∈ Finset.univ.erase 0, Utj k t β j x) 5,
      ← Real.rpow_mul hS_nn]
    norm_num
  have hint_v5 : ∫ x, |fV5 x| ^ (6 / 5 : ℝ) ≤
      ((k : ℝ) * (64 : ℝ) ^ (6 / 5 : ℝ) * (2 * Cp3 + 2 * Cp4)) * deltaBeta β ^ (6 / 5 : ℝ) := by
    rw [integral_rot_symm_eq_mul_Omega1_of_integrable hk ht0 hβ htδ_lt1 hv5_int
      (ae_of_all _ hv5_rot)]
    have hom : ∫ x in Omega1 k t β, |fV5 x| ^ (6 / 5 : ℝ) ≤
        (64 : ℝ) ^ (6 / 5 : ℝ) * (2 * Cp3 * deltaBeta β ^ (6 / 5 : ℝ) +
          2 * Cp4 * deltaBeta β ^ (6 / 5 : ℝ)) := by
      refine (integral_mono hv5_int.integrableOn ((hi_pv1.add hi_pv2).const_mul _)
        hpt_v5_rpow).trans ?_
      simp only [Pi.add_apply]
      rw [integral_const_mul, integral_add hi_pv1 hi_pv2]
      have hr1 : deltaBeta β ^ ((24 / 5 + 6 / 5 : ℝ) / 2) ≤ deltaBeta β ^ (6 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ_le1 (by norm_num)
      have hf2 : f2 (deltaBeta β) k (24 / 5) (6 / 5) = deltaBeta β ^ (6 / 5 : ℝ) := by
        rw [f2_def, ite_eq_right_iff.mpr (by norm_num), ite_eq_right_iff.mpr (by norm_num)]
        congr 1; norm_num
      have b3 := hPV3 hβ ht; rw [hf2] at b3
      have hpv3' : _ ≤ 2 * Cp3 * deltaBeta β ^ (6 / 5 : ℝ) :=
        b3.trans ((mul_le_mul_of_nonneg_left (add_le_add hr1 le_rfl) hCp3.le).trans_eq (by ring))
      have hr2 : deltaBeta β ^ ((0 + 6 : ℝ) / 2) ≤ deltaBeta β ^ (6 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ_le1 (by norm_num)
      have hf2_0 : f2 (deltaBeta β) k 0 6 ≤ deltaBeta β ^ (6 / 5 : ℝ) := by
        rw [f2_def, ite_eq_left_iff.mpr (by norm_num), zero_add, zero_sub]
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
        have hkinv : (k : ℝ) ^ (-3 : ℝ) ≤ 1 := by
          rw [Real.rpow_neg (by positivity), inv_le_one_iff₀]
          exact Or.inr (Real.one_le_rpow hk1 (by norm_num))
        exact (mul_le_of_le_one_right (by positivity) hkinv).trans
          (by simpa only [zero_add] using hr2)
      have hpv4' : _ ≤ 2 * Cp4 * deltaBeta β ^ (6 / 5 : ℝ) :=
        (hPV4 hβ ht).trans
          ((mul_le_mul_of_nonneg_left (add_le_add hr2 hf2_0) hCp4.le).trans_eq (by ring))
      exact mul_le_mul_of_nonneg_left (add_le_add hpv3' hpv4') (by positivity)
    exact (mul_le_mul_of_nonneg_left hom (Nat.cast_nonneg k)).trans_eq (by ring)
  have hnorm_v5 : ‖hm_V5.toLp fV5‖ ≤ C_v5 * deltaBeta β := by
    have h1 := eLpNorm_toReal_le_of_rpow_integral (p := 6 / 5) (by norm_num) hm_V5_65
      (fun _ ↦ abs_nonneg _) (by positivity) hint_v5
    rw [Lp.norm_toLp, Sobolev.sobolevDualExp_three]
    have h_eq_norm : eLpNorm fV5 (ENNReal.ofReal (6 / 5)) volume =
        eLpNorm (fun x ↦ |fV5 x|) (ENNReal.ofReal (6 / 5)) volume := by
      simpa only [Real.norm_eq_abs] using (eLpNorm_norm fV5 hm_V5.aestronglyMeasurable).symm
    rw [h_eq_norm]
    refine h1.trans_eq ?_
    rw [one_div_div, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hδ.le,
      show (6 / 5 : ℝ) * (5 / 6 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hβ_neg : β < 0 := hβ.trans (neg_lt_zero.mpr (Real.sqrt_pos.mpr two_pos))
  have hpt_tri : ∀ x, |(|β| * U x ^ 3 * V k t β x ^ 2)| ≤ |E2 k t β x| + |fV5 x| := fun x ↦ by
    have hid : |β| * U x ^ 3 * V k t β x ^ 2 = fV5 x - E2 k t β x := by
      dsimp only [fV5]; rw [E2_def, abs_of_neg hβ_neg]; ring
    rw [hid]
    exact (abs_sub _ _).trans_eq (add_comm _ _)
  have htri := norm_toLp_dual_le_add hm (memLp_E2 ht0 hβ) hm_V5 (ae_of_all _ hpt_tri)
  have hE2_le : ‖(memLp_E2 ht0 hβ).toLp (E2 k t β)‖ ≤ CE * deltaBeta β * (1 + |β|) :=
    (le_add_of_nonneg_left (norm_nonneg _)).trans (h_err hβ ht).2
  have h1β : 1 ≤ 1 + |β| := le_add_of_nonneg_right (abs_nonneg β)
  have hv5_1β : C_v5 * deltaBeta β ≤ C_v5 * deltaBeta β * (1 + |β|) :=
    le_mul_of_one_le_right (by dsimp only [C_v5]; positivity) h1β
  nlinarith [mul_nonneg hδ.le (by positivity : 0 ≤ 1 + |β|)]

private lemma integral_dual_six_le {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : MemLp f (Sobolev.sobolevDualExp 3) volume) (hg : MemLp g 6 volume)
    (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x) :
    let _ := fact_dual_rm
    Integrable (fun x ↦ f x * g x) volume ∧
    ∫ x, f x * g x ≤ ‖hf.toLp f‖ * (eLpNorm g 6 volume).toReal := by
  let _ := fact_dual_rm
  have hg' : MemLp g (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) volume := by
    rw [Sobolev.ofReal_sobolevConjugate_three_two]; exact hg
  have _ : (Sobolev.sobolevDualExp 3).HolderConjugate
      (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) :=
    Sobolev.holderConjugate_sobolevDualExp (by omega : 3 ≤ 3)
  have hint : Integrable (fun x ↦ f x * g x) volume :=
    memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hf hg')
  refine ⟨hint, ?_⟩
  have h_hold : eLpNorm (fun x ↦ f x * g x) 1 volume ≤
      eLpNorm f (Sobolev.sobolevDualExp 3) volume *
        eLpNorm g (ENNReal.ofReal (TauCeti.sobolevConjugate 3 2)) volume := by
    simpa only [ENNReal.coe_one, one_mul] using eLpNorm_le_eLpNorm_mul_eLpNorm (μ := volume)
      (p := Sobolev.sobolevDualExp 3) (q := ENNReal.ofReal (TauCeti.sobolevConjugate 3 2))
      (r := 1) (· * ·) 1 continuous_mul hf.aestronglyMeasurable hg'.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ by rw [one_mul, nnNorm_mul])
  have hnn_pt (x) : 0 ≤ f x * g x := mul_nonneg (nf x) (ng x)
  have h_eq : (∫ x, f x * g x) = (eLpNorm (fun x ↦ f x * g x) 1 volume).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
      show (∫⁻ x, ‖f x * g x‖ₑ) = ENNReal.ofReal (∫ x, f x * g x) by
        rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn_pt)]
        exact lintegral_congr_ae (ae_of_all _ fun x ↦ Real.eNorm_of_nonneg (hnn_pt x)),
      ENNReal.toReal_ofReal (integral_nonneg hnn_pt)]
  rw [h_eq, Lp.norm_toLp]
  have h_tr := ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg'.eLpNorm_ne_top) h_hold
  rwa [ENNReal.toReal_mul, Sobolev.ofReal_sobolevConjugate_three_two] at h_tr

private lemma abs_posPart_five_sub_lin_zero_le {a u : ℝ} (ha : 0 ≤ a) :
    |max (a + u) 0 ^ 5 - a ^ 5 - 5 * a ^ 4 * u| ≤ 20 * |u| ^ 2 * (a + |u|) ^ 3 := by
  have hd (d : ℝ) : HasDerivAt (fun x ↦ max (a + x) 0 ^ 5 - a ^ 5 - 5 * a ^ 4 * x)
      (5 * (max (a + d) 0 ^ 4 - a ^ 4)) d := by
    have h1 := ((hasDerivAt_posPart_pow (n := 5) (by omega) (a + d)).comp d
      ((hasDerivAt_id d).const_add a)).sub_const (a ^ 5)
    refine (h1.sub ((hasDerivAt_id d).const_mul (5 * a ^ 4))).congr_deriv ?_; push_cast; ring
  have hmvt := abs_sub_le_of_hasDerivAt_le hd (u := u) (v := 0) (M := 20 * |u| * (a + |u|) ^ 3)
    fun d hd_mem ↦ by
      have hdP := abs_mem_Ioo_min_max_le hd_mem
      rw [abs_zero, add_zero] at hdP
      have h4 := abs_posPart_pow_sub_le (n := 4) (by omega) ha (u₁ := d) (u₂ := 0)
      rw [add_zero, max_eq_left ha, abs_zero, add_zero] at h4; norm_num at h4
      have h4' : |max (a + d) 0 ^ 4 - a ^ 4| ≤ 4 * (a + |u|) ^ 3 * |u| :=
        h4.trans (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by linarith [hdP]) 3) (by norm_num)) hdP (abs_nonneg _) (by positivity))
      rw [abs_mul, abs_of_pos (by norm_num)]
      exact (mul_le_mul_of_nonneg_left h4' (by norm_num)).trans_eq (by ring)
  rw [add_zero, max_eq_left ha, sub_self, mul_zero, sub_zero, sub_zero, sub_zero] at hmvt
  exact hmvt.trans_eq (by ring)

private lemma abs_inner_N2Star_ZktD1p0_le (k : ℕ) (hk : 2 ≤ k) {D a b : ℝ}
    (hD : 0 < D) (ha : 0 < a) (hab : a < b) :
    ∃ β₀ < -Real.sqrt 2, ∃ C > 0, ∀ {β : ℝ}, β ≤ β₀ → ∀ {t : ℝ}, t ∈ Icc a b →
      ∀ {φ ψ : DotH1}, ‖φ‖ + ‖ψ‖ ≤ D * deltaBeta β * (1 + |β|) →
        |⟪N2Star k t β φ ψ, ZktD1p0 k t β⟫_ℝ| ≤ C * deltaBeta β ^ 2 * (1 + |β|) ^ 2 := by
  let _ := fact_dual_rm
  set S := TauCeti.sharpSobolevConst 3 2
  have hS : 0 < S := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  obtain ⟨CE, hCE, h_err⟩ := prop_error k hk ha hab
  obtain ⟨β₁, hβ₁, CU3V2, hCU3V2, h_u3v2⟩ := norm_toLp_beta_U_cubed_V_sq_le k hk ha hab
  obtain ⟨CU3V, hCU3V, h_u3v⟩ := eLpNorm_U_cubed_V_le k hk ha hab
  obtain ⟨CUV3, hCUV3, h_uv3⟩ := eLpNorm_U_V_cubed_le k hk ha hab
  have h_small_lim : Tendsto
      (fun β ↦ (1 + |β|) * (D * deltaBeta β * (1 + |β|))) atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have h_inv : Tendsto (fun β ↦ (4 * D) / |Real.log (deltaBeta β)|) atBot (𝓝 0) := by
      simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_abs_log_deltaBeta_atBot)
    filter_upwards [eventually_lt_atBot (-Real.sqrt 2),
      (Metric.tendsto_nhds.mp h_inv) ε hε] with β hβ hlt
    have hδ := deltaBeta_pos hβ
    have hlog2 := two_lt_abs_log_deltaBeta hβ
    have hlog_pos : 0 < |Real.log (deltaBeta β)| := by linarith
    have h1β : 1 < |β| := one_lt_abs_of_lt_neg_sqrt_two hβ
    have hle : (1 + |β|) * (D * deltaBeta β * (1 + |β|)) ≤
        (4 * D) / |Real.log (deltaBeta β)| := by
      have hsq : (1 + |β|) ^ 2 ≤ 4 * |β| ^ 2 := by nlinarith
      have hbal : deltaBeta β * |β| ^ 2 ≤ 1 / |Real.log (deltaBeta β)| := by
        have h1 := sqrt_deltaBeta_mul_abs_eq hβ
        have hδ_lt1 : Real.sqrt (deltaBeta β) * |β| ≤ 1 := by
          rw [h1]; exact div_le_one_of_le₀ (by linarith) hlog_pos.le
        have h_prod : deltaBeta β * |β| ^ 2 =
            (Real.sqrt (deltaBeta β) * |β|) * (Real.sqrt (deltaBeta β) * |β|) := by
          have := Real.mul_self_sqrt hδ.le; ring_nf; nlinarith
        rw [h_prod]
        calc (Real.sqrt (deltaBeta β) * |β|) * (Real.sqrt (deltaBeta β) * |β|)
            ≤ 1 * (1 / |Real.log (deltaBeta β)|) := by
              rw [← h1]; exact mul_le_mul_of_nonneg_right hδ_lt1 (by positivity)
          _ = 1 / |Real.log (deltaBeta β)| := one_mul _
      calc (1 + |β|) * (D * deltaBeta β * (1 + |β|))
          = D * (deltaBeta β * (1 + |β|) ^ 2) := by ring
        _ ≤ D * (deltaBeta β * (4 * |β| ^ 2)) := by gcongr
        _ = 4 * D * (deltaBeta β * |β| ^ 2) := by ring
        _ ≤ 4 * D * (1 / |Real.log (deltaBeta β)|) := by gcongr
        _ = (4 * D) / |Real.log (deltaBeta β)| := by ring
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt ⊢
    exact hle.trans_lt hlt
  obtain ⟨B_sm, hB_sm⟩ :=
    Filter.eventually_atBot.mp ((Metric.tendsto_nhds.mp h_small_lim) 1 zero_lt_one)
  let β₀ : ℝ := min β₁ B_sm
  have hβ₀_lt : β₀ < -Real.sqrt 2 := lt_of_le_of_lt (min_le_left _ _) hβ₁
  let Cv : ℝ := (k : ℝ) * S ^ (-(1 / 2 : ℝ))
  let C_tot : ℝ :=
    20 * S ^ 2 * D ^ 2 * (Cv + S) ^ 3 * Cv +
    8 * S * CU3V2 * D + 3 * S * CE * D +
    4 * CU3V * S ^ 2 * D ^ 2 + 3 * CUV3 * S ^ 2 * D ^ 2 +
    13 * (Cv + S) ^ 3 * S ^ 3 * D ^ 2 + 1
  refine ⟨β₀, hβ₀_lt, C_tot, by dsimp only [C_tot, Cv]; positivity,
    fun {β} hβ_le {t} ht {φ ψ} hbd ↦ ?_⟩
  have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_le hβ₀_lt
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ := deltaBeta_pos hβ
  have hsm : (1 + |β|) * (D * deltaBeta β * (1 + |β|)) < 1 := by
    have h0 := hB_sm β (hβ_le.trans (min_le_right _ _))
    rwa [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h0
  let R0 := deltaBeta β * (1 + |β|)
  let R := D * R0
  have hR0_nn : 0 ≤ R0 := by dsimp only [R0]; positivity
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  have hR_le1 : R ≤ 1 := by
    have h1 : 1 ≤ 1 + |β| := le_add_of_nonneg_right (abs_nonneg β)
    have h2 : R ≤ (1 + |β|) * R := le_mul_of_one_le_left hR_nn h1
    dsimp only [R, R0] at h2
    linarith only [h2, hsm]
  have hβR_le1 : |β| * R ≤ 1 := by
    have h1 : |β| * R ≤ (1 + |β|) * R :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg β]) hR_nn
    dsimp only [R, R0] at h1
    linarith only [h1, hsm]
  have hβ_sqrt : |β| * Real.sqrt (deltaBeta β) ≤ 1 := by
    have hlog2 := two_lt_abs_log_deltaBeta hβ
    rw [mul_comm, sqrt_deltaBeta_mul_abs_eq hβ]
    exact div_le_one_of_le₀ (by linarith) (by linarith)
  have hφ_R : ‖φ‖ ≤ R := (le_add_of_nonneg_right (norm_nonneg ψ)).trans
    (by simpa only [R, R0, mul_assoc] using hbd)
  have hψ_R : ‖ψ‖ ≤ R := (le_add_of_nonneg_left (norm_nonneg φ)).trans
    (by simpa only [R, R0, mul_assoc] using hbd)
  have hφ_le1 : ‖φ‖ ≤ 1 := hφ_R.trans hR_le1
  have hψ_le1 : ‖ψ‖ ≤ 1 := hψ_R.trans hR_le1
  have h_in : ⟪N2Star k t β φ ψ, ZktD1p0 k t β⟫_ℝ =
      ∫ x, N2 k t β φ ψ x * Zkt k t β x := by
    rw [N2Star_of_pos k ht0 hβ, inner_rieszInv_toLp]
    exact integral_congr_ae ((embVal_ZktD1p0_ae ht0 hβ).mono fun x hx ↦ by dsimp only; rw [hx])
  rw [h_in]
  let p := fun x ↦ |embVal ψ x|
  let q := fun x ↦ |embVal φ x|
  have hp_m : MemLp p 6 volume :=
    (memLp_embVal ψ).norm.ae_eq (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  have hq_m : MemLp q 6 volume :=
    (memLp_embVal φ).norm.ae_eq (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  have hp_raw : (eLpNorm p 6 volume).toReal ≤ S * ‖ψ‖ := by
    simpa only [p, ← Real.norm_eq_abs, eLpNorm_norm _ (memLp_embVal ψ).aestronglyMeasurable]
      using eLpNorm_six_embVal_toReal_le ψ
  have hq_raw : (eLpNorm q 6 volume).toReal ≤ S * ‖φ‖ := by
    simpa only [q, ← Real.norm_eq_abs, eLpNorm_norm _ (memLp_embVal φ).aestronglyMeasurable]
      using eLpNorm_six_embVal_toReal_le φ
  have hp_n : (eLpNorm p 6 volume).toReal ≤ S * R :=
    hp_raw.trans (mul_le_mul_of_nonneg_left hψ_R hS.le)
  have hq_n : (eLpNorm q 6 volume).toReal ≤ S * R :=
    hq_raw.trans (mul_le_mul_of_nonneg_left hφ_R hS.le)
  have hV_m := memLp_V (k := k) ht0 hβ
  have hV_n : (eLpNorm (V k t β) 6 volume).toReal ≤ Cv := eLpNorm_six_V_toReal_le ht0 hβ
  have hVp_m : MemLp (fun x ↦ V k t β x + p x) 6 volume := hV_m.add hp_m
  have hVp_n : (eLpNorm (fun x ↦ V k t β x + p x) 6 volume).toReal ≤ Cv + S := by
    have h1 := eLpNorm_six_add_toReal_le hV_m hp_m hV_n hp_raw
    nlinarith only [h1, hS.le, hψ_le1]
  have hm_bu3v2 : MemLp (fun x ↦ |β| * U x ^ 3 * V k t β x ^ 2)
      (Sobolev.sobolevDualExp 3) volume :=
    ((memLp_dual_of_five_memLp_six memLp_U memLp_U memLp_U hV_m hV_m).const_mul |β|).ae_eq
      (ae_of_all _ fun _ ↦ by ring)
  have hm_bu2v3 : MemLp (fun x ↦ |β| * U x ^ 2 * V k t β x ^ 3)
      (Sobolev.sobolevDualExp 3) volume :=
    ((memLp_dual_of_five_memLp_six memLp_U memLp_U hV_m hV_m hV_m).const_mul |β|).ae_eq
      (ae_of_all _ fun _ ↦ by ring)
  have h_bu2v3_n : ‖hm_bu2v3.toLp _‖ ≤ CE * R0 := by
    have hpt_e1 (x) : |(|β| * U x ^ 2 * V k t β x ^ 3)| ≤ |E1 k t β x| := by
      rw [E1_def, abs_mul, abs_mul, abs_mul, abs_mul, abs_abs]
    exact (norm_toLp_dual_le_of_mono hm_bu2v3 (memLp_E1 ht0 hβ) (ae_of_all _ hpt_e1)).trans
      (((le_add_of_nonneg_right (norm_nonneg _)).trans (h_err hβ ht).2).trans_eq
        (by dsimp only [R0]; ring))
  have h_bu3v2_n : ‖hm_bu3v2.toLp _‖ ≤ CU3V2 * R0 :=
    (h_u3v2 hβ (hβ_le.trans (min_le_left _ _)) ht hm_bu3v2).trans_eq (by dsimp only [R0]; ring)
  have i1 := integral_six_L6_toReal_le_m3 hp_m hp_m hVp_m hVp_m hVp_m hV_m
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
    (fun x ↦ add_nonneg (V_nonneg ht0.le hβ x) (abs_nonneg _))
    (fun x ↦ add_nonneg (V_nonneg ht0.le hβ x) (abs_nonneg _))
    (fun x ↦ add_nonneg (V_nonneg ht0.le hβ x) (abs_nonneg _)) (V_nonneg ht0.le hβ)
  have i2 := integral_dual_six_le hm_bu3v2 hp_m
    (fun x ↦ mul_nonneg (mul_nonneg (abs_nonneg β) (pow_nonneg (U_nonneg x) 3)) (sq_nonneg _))
    (fun _ ↦ abs_nonneg _)
  have i3 := integral_dual_six_le hm_bu2v3 hq_m
    (fun x ↦ mul_nonneg (mul_nonneg (abs_nonneg β) (sq_nonneg _))
      (pow_nonneg (V_nonneg ht0.le hβ x) 3))
    (fun _ ↦ abs_nonneg _)
  have i4 := integral_three_halves_six_six_le (memLp_U_cubed_V (k := k) ht0 hβ) hp_m hp_m
    (fun x ↦ mul_nonneg (pow_nonneg (U_nonneg x) 3) (V_nonneg (k := k) ht0.le hβ x))
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
  have i5 := integral_three_halves_six_six_le (memLp_U_V_cubed (k := k) ht0 hβ) hq_m hq_m
    (fun x ↦ mul_nonneg (U_nonneg x) (pow_nonneg (V_nonneg (k := k) ht0.le hβ x) 3))
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
  have i6 := integral_six_L6_toReal_le_m3 hVp_m hVp_m hVp_m hq_m hq_m hq_m
    (fun x ↦ add_nonneg (V_nonneg ht0.le hβ x) (abs_nonneg _))
    (fun x ↦ add_nonneg (V_nonneg ht0.le hβ x) (abs_nonneg _))
    (fun x ↦ add_nonneg (V_nonneg ht0.le hβ x) (abs_nonneg _))
    (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
  let dom := fun x ↦
    20 * (p x * p x * (V k t β x + p x) * (V k t β x + p x) * (V k t β x + p x) * V k t β x) +
    8 * ((|β| * U x ^ 3 * V k t β x ^ 2) * p x) +
    3 * ((|β| * U x ^ 2 * V k t β x ^ 3) * q x) +
    (4 * |β|) * ((U x ^ 3 * V k t β x) * p x * p x) +
    (3 * |β|) * ((U x * V k t β x ^ 3) * q x * q x) +
    (13 * |β|) * ((V k t β x + p x) * (V k t β x + p x) * (V k t β x + p x) * q x * q x * q x)
  have hdom_int : Integrable dom volume :=
    (((((i1.1.const_mul 20).add (i2.1.const_mul 8)).add (i3.1.const_mul 3)).add
      (i4.1.const_mul (4 * |β|))).add (i5.1.const_mul (3 * |β|))).add
      (i6.1.const_mul (13 * |β|))
  have hpt_all (x) : |N2 k t β φ ψ x * Zkt k t β x| ≤ dom x := by
    let v0 := V k t β x
    let u0 := U x
    have hv0 : 0 ≤ v0 := V_nonneg ht0.le hβ x
    have hu0 : 0 ≤ u0 := U_nonneg x
    have hp0 : 0 ≤ p x := abs_nonneg _
    have hq0 : 0 ≤ q x := abs_nonneg _
    have hz : |Zkt k t β x| ≤ v0 := abs_Zkt_le_V (k := k) ht0.le hβ x
    have ht1 := abs_posPart_five_sub_lin_zero_le hv0 (u := embVal ψ x)
    have ht2 := abs_posPart_bilin_sub_pt_le hv0 hu0 (u := embVal ψ x) (v := embVal φ x)
    have h_split : N2 k t β φ ψ x =
        (max (v0 + embVal ψ x) 0 ^ 5 - v0 ^ 5 - 5 * v0 ^ 4 * embVal ψ x) +
          β * (max (v0 + embVal ψ x) 0 ^ 2 * max (u0 + embVal φ x) 0 ^ 3 - v0 ^ 2 * u0 ^ 3) := by
      dsimp only [v0, u0]; rw [N2_def]; ring
    have h_n2 : |N2 k t β φ ψ x| ≤
        20 * p x ^ 2 * (v0 + p x) ^ 3 +
          |β| * (8 * v0 * u0 ^ 3 * p x + 3 * v0 ^ 2 * u0 ^ 2 * q x + 4 * u0 ^ 3 * p x ^ 2 +
            3 * v0 ^ 2 * u0 * q x ^ 2 +
            (8 * v0 * p x + 4 * p x ^ 2 + v0 ^ 2) * q x ^ 3) := by
      rw [h_split]
      refine (abs_add_le _ _).trans (add_le_add ht1 ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (ht2.trans_eq (by dsimp only [p, q]; ring)) (abs_nonneg β)
    have h_cubic : (8 * v0 * p x + 4 * p x ^ 2 + v0 ^ 2) * v0 ≤ 13 * (v0 + p x) ^ 3 := by
      have hcub : (v0 + p x) ^ 3 = v0 ^ 3 + 3 * v0 ^ 2 * p x + 3 * v0 * p x ^ 2 + p x ^ 3 := by
        ring
      nlinarith only [hcub, pow_nonneg hv0 3, pow_nonneg hp0 3, mul_nonneg (sq_nonneg v0) hp0,
        mul_nonneg hv0 (sq_nonneg (p x))]
    rw [abs_mul]
    calc |N2 k t β φ ψ x| * |Zkt k t β x|
        ≤ (20 * p x ^ 2 * (v0 + p x) ^ 3 +
            |β| * (8 * v0 * u0 ^ 3 * p x + 3 * v0 ^ 2 * u0 ^ 2 * q x + 4 * u0 ^ 3 * p x ^ 2 +
              3 * v0 ^ 2 * u0 * q x ^ 2 +
              (8 * v0 * p x + 4 * p x ^ 2 + v0 ^ 2) * q x ^ 3)) * v0 :=
          mul_le_mul h_n2 hz (abs_nonneg _) (by positivity)
      _ = 20 * (p x * p x * (v0 + p x) * (v0 + p x) * (v0 + p x) * v0) +
          8 * ((|β| * u0 ^ 3 * v0 ^ 2) * p x) +
          3 * ((|β| * u0 ^ 2 * v0 ^ 3) * q x) +
          (4 * |β|) * ((u0 ^ 3 * v0) * p x * p x) +
          (3 * |β|) * ((u0 * v0 ^ 3) * q x * q x) +
          |β| * (((8 * v0 * p x + 4 * p x ^ 2 + v0 ^ 2) * v0) * q x ^ 3) := by ring
      _ ≤ dom x := by
          dsimp only [dom, v0, u0]
          have h6_pt : |β| * (((8 * v0 * p x + 4 * p x ^ 2 + v0 ^ 2) * v0) * q x ^ 3) ≤
              (13 * |β|) * ((v0 + p x) * (v0 + p x) * (v0 + p x) * q x * q x * q x) := by
            calc |β| * (((8 * v0 * p x + 4 * p x ^ 2 + v0 ^ 2) * v0) * q x ^ 3)
                ≤ |β| * ((13 * (v0 + p x) ^ 3) * q x ^ 3) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right h_cubic (pow_nonneg hq0 3)) (abs_nonneg β)
              _ = (13 * |β|) * ((v0 + p x) * (v0 + p x) * (v0 + p x) * q x * q x * q x) := by ring
          dsimp only [v0] at h6_pt
          linarith only [h6_pt]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hdom_int
      (ae_of_all _ hpt_all)).trans ?_)
  dsimp only [dom]
  have ha12 := integrable_add_pt (i1.1.const_mul 20) (i2.1.const_mul 8)
  have ha123 := integrable_add_pt ha12 (i3.1.const_mul 3)
  have ha1234 := integrable_add_pt ha123 (i4.1.const_mul (4 * |β|))
  have ha12345 := integrable_add_pt ha1234 (i5.1.const_mul (3 * |β|))
  rw [integral_add ha12345 (i6.1.const_mul (13 * |β|)),
    integral_add ha1234 (i5.1.const_mul (3 * |β|)),
    integral_add ha123 (i4.1.const_mul (4 * |β|)),
    integral_add ha12 (i3.1.const_mul 3),
    integral_add (i1.1.const_mul 20) (i2.1.const_mul 8),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul]
  have b1 : 20 * ∫ x, p x * p x * (V k t β x + p x) * (V k t β x + p x) *
        (V k t β x + p x) * V k t β x ≤
      20 * S ^ 2 * D ^ 2 * (Cv + S) ^ 3 * Cv * R0 ^ 2 := by
    have h0 := i1.2.trans (by gcongr : _ ≤ (S * R) * (S * R) * (Cv + S) * (Cv + S) * (Cv + S) * Cv)
    exact (mul_le_mul_of_nonneg_left h0 (by norm_num)).trans_eq (by dsimp only [R]; ring)
  have b2 : 8 * ∫ x, (|β| * U x ^ 3 * V k t β x ^ 2) * p x ≤
      8 * S * CU3V2 * D * R0 ^ 2 := by
    have h0 := i2.2.trans (mul_le_mul h_bu3v2_n hp_n ENNReal.toReal_nonneg (by positivity))
    exact (mul_le_mul_of_nonneg_left h0 (by norm_num)).trans_eq (by dsimp only [R]; ring)
  have b3 : 3 * ∫ x, (|β| * U x ^ 2 * V k t β x ^ 3) * q x ≤
      3 * S * CE * D * R0 ^ 2 := by
    have h0 := i3.2.trans (mul_le_mul h_bu2v3_n hq_n ENNReal.toReal_nonneg (by positivity))
    exact (mul_le_mul_of_nonneg_left h0 (by norm_num)).trans_eq (by dsimp only [R]; ring)
  have b4 : (4 * |β|) * ∫ x, (U x ^ 3 * V k t β x) * p x * p x ≤
      4 * CU3V * S ^ 2 * D ^ 2 * R0 ^ 2 := by
    have hu := h_u3v hβ ht
    have h0 := i4.2.trans (by gcongr : _ ≤ (CU3V * Real.sqrt (deltaBeta β)) * (S * R) * (S * R))
    calc (4 * |β|) * ∫ x, (U x ^ 3 * V k t β x) * p x * p x
        ≤ (4 * |β|) * ((CU3V * Real.sqrt (deltaBeta β)) * (S * R) * (S * R)) :=
          mul_le_mul_of_nonneg_left h0 (by positivity)
      _ = (4 * CU3V * S ^ 2 * D ^ 2 * R0 ^ 2) * (|β| * Real.sqrt (deltaBeta β)) := by
          dsimp only [R]; ring
      _ ≤ (4 * CU3V * S ^ 2 * D ^ 2 * R0 ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hβ_sqrt (by positivity)
      _ = 4 * CU3V * S ^ 2 * D ^ 2 * R0 ^ 2 := mul_one _
  have b5 : (3 * |β|) * ∫ x, (U x * V k t β x ^ 3) * q x * q x ≤
      3 * CUV3 * S ^ 2 * D ^ 2 * R0 ^ 2 := by
    have hu := h_uv3 hβ ht
    have h0 := i5.2.trans (by gcongr : _ ≤ (CUV3 * Real.sqrt (deltaBeta β)) * (S * R) * (S * R))
    calc (3 * |β|) * ∫ x, (U x * V k t β x ^ 3) * q x * q x
        ≤ (3 * |β|) * ((CUV3 * Real.sqrt (deltaBeta β)) * (S * R) * (S * R)) :=
          mul_le_mul_of_nonneg_left h0 (by positivity)
      _ = (3 * CUV3 * S ^ 2 * D ^ 2 * R0 ^ 2) * (|β| * Real.sqrt (deltaBeta β)) := by
          dsimp only [R]; ring
      _ ≤ (3 * CUV3 * S ^ 2 * D ^ 2 * R0 ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hβ_sqrt (by positivity)
      _ = 3 * CUV3 * S ^ 2 * D ^ 2 * R0 ^ 2 := mul_one _
  have b6 : (13 * |β|) * ∫ x, (V k t β x + p x) * (V k t β x + p x) * (V k t β x + p x) *
        q x * q x * q x ≤
      13 * (Cv + S) ^ 3 * S ^ 3 * D ^ 2 * R0 ^ 2 := by
    have h0 := i6.2.trans
      (by gcongr : _ ≤ (Cv + S) * (Cv + S) * (Cv + S) * (S * R) * (S * R) * (S * R))
    calc (13 * |β|) * ∫ x, (V k t β x + p x) * (V k t β x + p x) * (V k t β x + p x) *
            q x * q x * q x
        ≤ (13 * |β|) * ((Cv + S) * (Cv + S) * (Cv + S) * (S * R) * (S * R) * (S * R)) :=
          mul_le_mul_of_nonneg_left h0 (by positivity)
      _ = (13 * (Cv + S) ^ 3 * S ^ 3 * D ^ 2 * R0 ^ 2) * (|β| * R) := by
          dsimp only [R]; ring
      _ ≤ (13 * (Cv + S) ^ 3 * S ^ 3 * D ^ 2 * R0 ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hβR_le1 (by dsimp only [Cv]; positivity)
      _ = 13 * (Cv + S) ^ 3 * S ^ 3 * D ^ 2 * R0 ^ 2 := mul_one _
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add b1 b2) b3) b4) b5) b6
  refine hsum.trans ?_
  have hle_tot : (C_tot - 1) * R0 ^ 2 ≤ C_tot * R0 ^ 2 := by
    have hsub : (C_tot - 1) * R0 ^ 2 = C_tot * R0 ^ 2 - R0 ^ 2 := by ring
    linarith only [hsub, sq_nonneg R0]
  exact (le_of_eq (by dsimp only [C_tot]; ring)).trans
    (hle_tot.trans_eq (by dsimp only [R0]; ring))

/-- Sharp `O(δ_β² (1 + |β|)²)` estimate on `|⟪\tilde{N}₂*(φ, ψ), Z_{k,t}⟫|` (`\ref{P.reduction3}`,
L1678–1688) for `‖φ‖ + ‖ψ‖ ≤ D δ_β (1 + |β|)` on `t ∈ [a, b]`. -/
theorem abs_inner_tildeN2Star_ZktD1p0_le {m k : ℕ} (hm : 3 ≤ m) (hk : 2 ≤ k) (α : ℝ)
    {D a b : ℝ} (hD : 0 < D) (ha : 0 < a) (hab : a < b) :
    ∃ β₀ < -Real.sqrt 2, ∃ C > 0, ∀ {β : ℝ}, β ≤ β₀ → ∀ {t : ℝ}, t ∈ Icc a b →
      ∀ {φ ψ : DotH1}, ‖φ‖ + ‖ψ‖ ≤ D * deltaBeta β * (1 + |β|) →
        |⟪tildeN2Star m k α t β φ ψ, ZktD1p0 k t β⟫_ℝ| ≤
          C * deltaBeta β ^ 2 * (1 + |β|) ^ 2 := by
  let _ := fact_dual_rm
  set S := TauCeti.sharpSobolevConst 3 2
  have hS : 0 < S := TauCeti.sharpSobolevConst_pos (by norm_num : (1 : ℝ) < 2) (by norm_num)
  obtain ⟨β_base, hβ_base, C_base, hC_base, h_base⟩ :=
    abs_inner_N2Star_ZktD1p0_le k hk hD ha hab
  obtain ⟨β₁, hβ₁, Cr1, hCr1, h_cr1⟩ := integral_V_rpow_mul_V_rotPoly_rpow_le hm hk
    (p := 12 / 5) (q := 18 / 5) (by norm_num) (by norm_num) (by norm_num) ha hab
  obtain ⟨β₂, hβ₂, Cr2, hCr2, h_cr2⟩ := integral_V_rpow_mul_V_rotPoly_rpow_le hm hk
    (p := 18 / 5) (q := 12 / 5) (by norm_num) (by norm_num) (by norm_num) ha hab
  have h_db_lim : Tendsto (fun β ↦ D * deltaBeta β * (1 + |β|)) atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have h1 : Tendsto (fun β ↦ (2 * D) * (Real.sqrt (deltaBeta β) / |Real.log (deltaBeta β)|))
        atBot (𝓝 0) := by
      have hs : Tendsto (fun β ↦ Real.sqrt (deltaBeta β)) atBot (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          Real.continuous_sqrt.continuousAt.tendsto.comp tendsto_deltaBeta_atBot
      have hl : Tendsto (fun β ↦ |Real.log (deltaBeta β)|⁻¹) atBot (𝓝 0) :=
        tendsto_inv_atTop_zero.comp tendsto_abs_log_deltaBeta_atBot
      simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul (hs.mul hl)
    filter_upwards [eventually_lt_atBot (-Real.sqrt 2),
      (Metric.tendsto_nhds.mp h1) ε hε] with β hβ hlt
    have hδ := deltaBeta_pos hβ
    have h1β : 1 < |β| := one_lt_abs_of_lt_neg_sqrt_two hβ
    have hle : D * deltaBeta β * (1 + |β|) ≤
        (2 * D) * (Real.sqrt (deltaBeta β) / |Real.log (deltaBeta β)|) := by
      calc D * deltaBeta β * (1 + |β|) ≤ D * deltaBeta β * (2 * |β|) := by gcongr; linarith
        _ = (2 * D) * (deltaBeta β * |β|) := by ring
        _ = (2 * D) * (Real.sqrt (deltaBeta β) / |Real.log (deltaBeta β)|) := by
            rw [deltaBeta_mul_abs_eq hβ]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt ⊢
    exact hle.trans_lt hlt
  obtain ⟨B_r, hB_r⟩ :=
    Filter.eventually_atBot.mp ((Metric.tendsto_nhds.mp h_db_lim) 1 zero_lt_one)
  let β₀ : ℝ := min (min β_base β₁) (min β₂ B_r)
  have hβ₀_lt : β₀ < -Real.sqrt 2 :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) hβ_base
  let Cv : ℝ := (k : ℝ) * S ^ (-(1 / 2 : ℝ))
  let C_r_lp1 : ℝ := (2 * Cr1) ^ (5 / 6 : ℝ)
  let C_r_lp2 : ℝ := (2 * Cr2) ^ (5 / 6 : ℝ)
  let C_one_r : ℝ :=
    8 * C_r_lp1 * S * D + 3 * C_r_lp2 * S * D +
    45 * (2 * S * D) ^ 2 * (2 * Cv + 2 * S) ^ 3 * Cv
  let C_tot : ℝ := C_base + ((m - 1 : ℕ) : ℝ) * |α| * C_one_r + 1
  refine ⟨β₀, hβ₀_lt, C_tot, by dsimp only [C_tot, C_one_r, Cv, C_r_lp1, C_r_lp2]; positivity,
    fun {β} hβ_le {t} ht {φ ψ} hbd ↦ ?_⟩
  have hβ : β < -Real.sqrt 2 := lt_of_le_of_lt hβ_le hβ₀_lt
  have ht0 : 0 < t := ha.trans_le ht.1
  have hδ := deltaBeta_pos hβ
  have hδ_lt1 : deltaBeta β ≤ 1 :=
    (deltaBeta_lt_exp_neg_two hβ).le.trans (Real.exp_le_one_iff.mpr (by norm_num))
  let R0 := deltaBeta β * (1 + |β|)
  let R := D * R0
  have hR_le1 : R ≤ 1 := by
    have h0 := hB_r β (hβ_le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h0
    exact (by simpa only [R, R0, mul_assoc] using h0.le)
  have hψ_R : ‖ψ‖ ≤ R := (le_add_of_nonneg_left (norm_nonneg φ)).trans
    (by simpa only [R, R0, mul_assoc] using hbd)
  have h1β : 1 ≤ 1 + |β| := le_add_of_nonneg_right (abs_nonneg β)
  let S_fin := Finset.univ.filter (fun r : Fin (m - 1) ↦ (r : ℕ) ≠ 0)
  have h_each_r : ∀ r ∈ S_fin,
      |⟪α • (posPartBilinRiesz (VD1p0 k t β + ψ) (rotPolyOp m k r (VD1p0 k t β + ψ)) -
          posPartBilinRiesz (VD1p0 k t β) (rotPolyOp m k r (VD1p0 k t β))),
        ZktD1p0 k t β⟫_ℝ| ≤ |α| * (C_one_r * R0 ^ 2) := fun r hr ↦ by
    have hr_ne : (r : ℕ) ≠ 0 := (Finset.mem_filter.mp hr).2
    rw [real_inner_smul_left, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
    rw [inner_sub_left, inner_posPartBilinRiesz, inner_posPartBilinRiesz]
    have hm_int1 : MemLp (fun x ↦ max (embVal (VD1p0 k t β + ψ) x) 0 ^ 2 *
          max (embVal (rotPolyOp m k r (VD1p0 k t β + ψ)) x) 0 ^ 3)
        (Sobolev.sobolevDualExp 3) volume :=
      (memLp_dual_of_five_memLp_six
        (memLp_posPart_six (memLp_embVal (VD1p0 k t β + ψ)))
        (memLp_posPart_six (memLp_embVal (VD1p0 k t β + ψ)))
        (memLp_posPart_six (memLp_embVal (rotPolyOp m k r (VD1p0 k t β + ψ))))
        (memLp_posPart_six (memLp_embVal (rotPolyOp m k r (VD1p0 k t β + ψ))))
        (memLp_posPart_six (memLp_embVal (rotPolyOp m k r (VD1p0 k t β + ψ))))).ae_eq
        (ae_of_all _ fun _ ↦ by ring)
    have hm_int2 : MemLp (fun x ↦ max (embVal (VD1p0 k t β) x) 0 ^ 2 *
          max (embVal (rotPolyOp m k r (VD1p0 k t β)) x) 0 ^ 3)
        (Sobolev.sobolevDualExp 3) volume :=
      (memLp_dual_of_five_memLp_six
        (memLp_posPart_six (memLp_embVal (VD1p0 k t β)))
        (memLp_posPart_six (memLp_embVal (VD1p0 k t β)))
        (memLp_posPart_six (memLp_embVal (rotPolyOp m k r (VD1p0 k t β))))
        (memLp_posPart_six (memLp_embVal (rotPolyOp m k r (VD1p0 k t β))))
        (memLp_posPart_six (memLp_embVal (rotPolyOp m k r (VD1p0 k t β))))).ae_eq
        (ae_of_all _ fun _ ↦ by ring)
    have h1_int := integrable_mul_embVal hm_int1 (ZktD1p0 k t β)
    have h2_int := integrable_mul_embVal hm_int2 (ZktD1p0 k t β)
    rw [← integral_sub h1_int h2_int]
    let vr := fun x ↦ V k t β (rotPoly (m - 1) k r x)
    let ψr := rotPolyOp m k r ψ
    let p := fun x ↦ |embVal ψ x|
    let pr := fun x ↦ |embVal ψr x|
    let P := fun x ↦ p x + pr x
    let Q := fun x ↦ V k t β x + vr x + P x
    have hvr_ae : embVal (rotPolyOp m k r (VD1p0 k t β)) =ᵐ[volume] vr := by
      rw [rotPolyOp_def]
      filter_upwards [embVal_d1p0Comp_nn (rotPoly (m - 1) k r) (VD1p0 k t β),
        (rotPoly (m - 1) k r).measurePreserving.quasiMeasurePreserving.ae_eq_comp
          (embVal_VD1p0_ae ht0 hβ)] with x hx1 hx2
      simp only [Function.comp_apply] at hx2
      exact hx1.trans hx2
    have hvr_m : MemLp vr 6 volume := (memLp_embVal _).ae_eq hvr_ae
    have hV_m := memLp_V (k := k) ht0 hβ
    have hp_m : MemLp p 6 volume :=
      (memLp_embVal ψ).norm.ae_eq (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
    have hpr_m : MemLp pr 6 volume :=
      (memLp_embVal ψr).norm.ae_eq (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
    have hP_m : MemLp P 6 volume := hp_m.add hpr_m
    have hVvr_m : MemLp (fun x ↦ V k t β x + vr x) 6 volume := hV_m.add hvr_m
    have hQ_m : MemLp Q 6 volume := hVvr_m.add hP_m
    have hψr_R : ‖ψr‖ ≤ R := by rw [LinearIsometryEquiv.norm_map]; exact hψ_R
    have hp_raw : (eLpNorm p 6 volume).toReal ≤ S * ‖ψ‖ := by
      simpa only [p, ← Real.norm_eq_abs, eLpNorm_norm _ (memLp_embVal ψ).aestronglyMeasurable]
        using eLpNorm_six_embVal_toReal_le ψ
    have hpr_raw : (eLpNorm pr 6 volume).toReal ≤ S * ‖ψr‖ := by
      simpa only [pr, ← Real.norm_eq_abs, eLpNorm_norm _ (memLp_embVal ψr).aestronglyMeasurable]
        using eLpNorm_six_embVal_toReal_le ψr
    have hp_n : (eLpNorm p 6 volume).toReal ≤ S * R :=
      hp_raw.trans (mul_le_mul_of_nonneg_left hψ_R hS.le)
    have hpr_n : (eLpNorm pr 6 volume).toReal ≤ S * R :=
      hpr_raw.trans (mul_le_mul_of_nonneg_left hψr_R hS.le)
    have hP_n : (eLpNorm P 6 volume).toReal ≤ 2 * S * R :=
      (eLpNorm_six_add_toReal_le hp_m hpr_m hp_n hpr_n).trans_eq (by ring)
    have hV_n : (eLpNorm (V k t β) 6 volume).toReal ≤ Cv := eLpNorm_six_V_toReal_le ht0 hβ
    have hvr_n : (eLpNorm vr 6 volume).toReal ≤ Cv := by
      have heq : eLpNorm (embVal (rotPolyOp m k r (VD1p0 k t β))) 6 volume =
          eLpNorm vr 6 volume := eLpNorm_congr_ae hvr_ae
      rw [← heq]
      refine (eLpNorm_six_embVal_toReal_le _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      have : ‖VD1p0 k t β‖ ≤ (k : ℝ) * ‖U_D1p0‖ := by
        rw [VD1p0_def]
        refine (norm_sum_le _ _).trans ?_
        have h_each_j : ∀ j : Fin k, ‖UtjD1p0 k t β j‖ ≤ ‖U_D1p0‖ := fun j ↦ by
          rw [UtjD1p0_def, norm_bubbleD1p0 (mul_pos ht0 hδ)]
        refine (Finset.sum_le_sum fun j _ ↦ h_each_j j).trans_eq ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hU_norm : S * ‖U_D1p0‖ = S ^ (-(1 / 2 : ℝ)) := by
        have hsq : ‖U_D1p0‖ ^ 2 = S ^ (-3 : ℝ) := by
          rw [← integral_U_pow_six_eq_norm_sq, integral_U_pow_six]
        have hn : ‖U_D1p0‖ = S ^ (-(3 / 2 : ℝ)) := by
          rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_eq_rpow, ← Real.rpow_mul hS.le]
          norm_num
        rw [hn, ← Real.rpow_one_add' hS.le (by norm_num)]; norm_num
      calc S * ‖VD1p0 k t β‖ ≤ S * ((k : ℝ) * ‖U_D1p0‖) := by gcongr
        _ = (k : ℝ) * (S * ‖U_D1p0‖) := by ring
        _ = Cv := by rw [hU_norm]
    have hQ_n : (eLpNorm Q 6 volume).toReal ≤ 2 * Cv + 2 * S := by
      have h1 := eLpNorm_six_add_toReal_le hVvr_m hP_m
        (eLpNorm_six_add_toReal_le hV_m hvr_m hV_n hvr_n) hP_n
      dsimp only [Q]
      nlinarith only [h1, hS.le, hR_le1]
    have hm_v2vr3 : MemLp (fun x ↦ V k t β x ^ 2 * vr x ^ 3)
        (Sobolev.sobolevDualExp 3) volume :=
      (memLp_dual_of_five_memLp_six hV_m hV_m hvr_m hvr_m hvr_m).ae_eq (ae_of_all _ fun _ ↦ by ring)
    have hm_v3vr2 : MemLp (fun x ↦ V k t β x ^ 3 * vr x ^ 2)
        (Sobolev.sobolevDualExp 3) volume :=
      (memLp_dual_of_five_memLp_six hV_m hV_m hV_m hvr_m hvr_m).ae_eq (ae_of_all _ fun _ ↦ by ring)
    have hn_v2vr3 : ‖hm_v2vr3.toLp _‖ ≤ C_r_lp1 * deltaBeta β := by
      have hm65 : MemLp (fun x ↦ V k t β x ^ 2 * vr x ^ 3) (ENNReal.ofReal (6 / 5)) volume := by
        rwa [← Sobolev.sobolevDualExp_three]
      have hcr := h_cr1 (hβ_le.trans ((min_le_left _ _).trans (min_le_right _ _))) ht r hr_ne
      have hd1 : deltaBeta β ^ ((12 / 5 : ℝ) / 2) ≤ deltaBeta β ^ (6 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ_lt1 (by norm_num)
      have hd2 : deltaBeta β ^ ((18 / 5 : ℝ) / 2) ≤ deltaBeta β ^ (6 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ_lt1 (by norm_num)
      have hint_le : ∫ x, (V k t β x ^ 2 * vr x ^ 3) ^ (6 / 5 : ℝ) ≤
          2 * Cr1 * deltaBeta β ^ (6 / 5 : ℝ) := by
        have heq_fn : (fun x ↦ (V k t β x ^ 2 * vr x ^ 3) ^ (6 / 5 : ℝ)) =
            fun x ↦ V k t β x ^ (12 / 5 : ℝ) * vr x ^ (18 / 5 : ℝ) := funext fun x ↦ by
          dsimp only [vr]
          rw [Real.mul_rpow (sq_nonneg _) (pow_nonneg (V_nonneg ht0.le hβ _) 3),
            ← Real.rpow_natCast (V k t β x) 2, ← Real.rpow_mul (V_nonneg ht0.le hβ x),
            ← Real.rpow_natCast (V k t β (rotPoly (m - 1) k r x)) 3,
            ← Real.rpow_mul (V_nonneg ht0.le hβ _)]
          norm_num
        rw [heq_fn]
        exact hcr.trans
          ((mul_le_mul_of_nonneg_left (add_le_add hd1 hd2) hCr1.le).trans_eq (by ring))
      have h1 := eLpNorm_toReal_le_of_rpow_integral (p := 6 / 5) (by norm_num) hm65
        (fun x ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (V_nonneg ht0.le hβ _) 3))
        (by positivity) hint_le
      rw [Lp.norm_toLp, Sobolev.sobolevDualExp_three]
      refine h1.trans_eq ?_
      rw [one_div_div, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hδ.le,
        show (6 / 5 : ℝ) * (5 / 6 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hn_v3vr2 : ‖hm_v3vr2.toLp _‖ ≤ C_r_lp2 * deltaBeta β := by
      have hm65 : MemLp (fun x ↦ V k t β x ^ 3 * vr x ^ 2) (ENNReal.ofReal (6 / 5)) volume := by
        rwa [← Sobolev.sobolevDualExp_three]
      have hcr := h_cr2 (hβ_le.trans ((min_le_right _ _).trans (min_le_left _ _))) ht r hr_ne
      have hd1 : deltaBeta β ^ ((18 / 5 : ℝ) / 2) ≤ deltaBeta β ^ (6 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ_lt1 (by norm_num)
      have hd2 : deltaBeta β ^ ((12 / 5 : ℝ) / 2) ≤ deltaBeta β ^ (6 / 5 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_ge hδ hδ_lt1 (by norm_num)
      have hint_le : ∫ x, (V k t β x ^ 3 * vr x ^ 2) ^ (6 / 5 : ℝ) ≤
          2 * Cr2 * deltaBeta β ^ (6 / 5 : ℝ) := by
        have heq_fn : (fun x ↦ (V k t β x ^ 3 * vr x ^ 2) ^ (6 / 5 : ℝ)) =
            fun x ↦ V k t β x ^ (18 / 5 : ℝ) * vr x ^ (12 / 5 : ℝ) := funext fun x ↦ by
          dsimp only [vr]
          rw [Real.mul_rpow (pow_nonneg (V_nonneg ht0.le hβ x) 3) (sq_nonneg _),
            ← Real.rpow_natCast (V k t β x) 3, ← Real.rpow_mul (V_nonneg ht0.le hβ x),
            ← Real.rpow_natCast (V k t β (rotPoly (m - 1) k r x)) 2,
            ← Real.rpow_mul (V_nonneg ht0.le hβ _)]
          norm_num
        rw [heq_fn]
        exact hcr.trans
          ((mul_le_mul_of_nonneg_left (add_le_add hd1 hd2) hCr2.le).trans_eq (by ring))
      have h1 := eLpNorm_toReal_le_of_rpow_integral (p := 6 / 5) (by norm_num) hm65
        (fun x ↦ mul_nonneg (pow_nonneg (V_nonneg ht0.le hβ x) 3) (sq_nonneg _))
        (by positivity) hint_le
      rw [Lp.norm_toLp, Sobolev.sobolevDualExp_three]
      refine h1.trans_eq ?_
      rw [one_div_div, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hδ.le,
        show (6 / 5 : ℝ) * (5 / 6 : ℝ) = 1 by norm_num, Real.rpow_one]
    have ir1 := integral_dual_six_le hm_v2vr3 hp_m
      (fun x ↦ mul_nonneg (sq_nonneg _) (pow_nonneg (V_nonneg ht0.le hβ _) 3))
      (fun _ ↦ abs_nonneg _)
    have ir2 := integral_dual_six_le hm_v3vr2 hpr_m
      (fun x ↦ mul_nonneg (pow_nonneg (V_nonneg ht0.le hβ x) 3) (sq_nonneg _))
      (fun _ ↦ abs_nonneg _)
    have ir3 := integral_six_L6_toReal_le_m3 hP_m hP_m hQ_m hQ_m hQ_m hV_m
      (fun _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
      (fun _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
      (fun x ↦ add_nonneg (add_nonneg (V_nonneg ht0.le hβ x) (V_nonneg ht0.le hβ _))
        (add_nonneg (abs_nonneg _) (abs_nonneg _)))
      (fun x ↦ add_nonneg (add_nonneg (V_nonneg ht0.le hβ x) (V_nonneg ht0.le hβ _))
        (add_nonneg (abs_nonneg _) (abs_nonneg _)))
      (fun x ↦ add_nonneg (add_nonneg (V_nonneg ht0.le hβ x) (V_nonneg ht0.le hβ _))
        (add_nonneg (abs_nonneg _) (abs_nonneg _)))
      (V_nonneg ht0.le hβ)
    let dom_r := fun x ↦
      8 * ((V k t β x ^ 2 * vr x ^ 3) * p x) +
      3 * ((V k t β x ^ 3 * vr x ^ 2) * pr x) +
      45 * (P x * P x * Q x * Q x * Q x * V k t β x)
    have hdom_r : Integrable dom_r volume :=
      ((ir1.1.const_mul 8).add (ir2.1.const_mul 3)).add (ir3.1.const_mul 45)
    have h_add_r : embVal (rotPolyOp m k r (VD1p0 k t β + ψ)) =ᵐ[volume]
        fun x ↦ vr x + embVal ψr x := by
      rw [lie_d1p0_map_add]
      filter_upwards [embVal_add_ae (rotPolyOp m k r (VD1p0 k t β)) ψr, hvr_ae] with x hx1 hx2
      rw [hx1, hx2]
    have hpt_r : ∀ᵐ x ∂volume,
        |max (embVal (VD1p0 k t β + ψ) x) 0 ^ 2 *
            max (embVal (rotPolyOp m k r (VD1p0 k t β + ψ)) x) 0 ^ 3 *
            embVal (ZktD1p0 k t β) x -
          max (embVal (VD1p0 k t β) x) 0 ^ 2 *
            max (embVal (rotPolyOp m k r (VD1p0 k t β)) x) 0 ^ 3 *
            embVal (ZktD1p0 k t β) x| ≤ dom_r x := by
      filter_upwards [embVal_VD1p0_ae ht0 hβ, embVal_add_ae (VD1p0 k t β) ψ,
        hvr_ae, h_add_r, embVal_ZktD1p0_ae ht0 hβ] with x hvx hv_add hvrx hvr_add hzx
      have hv0 : 0 ≤ V k t β x := V_nonneg (k := k) ht0.le hβ x
      have hvr0 : 0 ≤ vr x := V_nonneg (k := k) ht0.le hβ (rotPoly (m - 1) k r x)
      rw [hv_add, hvr_add, hvx, hvrx, hzx, max_eq_left hv0, max_eq_left hvr0, ← sub_mul, abs_mul]
      have hz := abs_Zkt_le_V (k := k) ht0.le hβ x
      have hbil := abs_posPart_bilin_sub_pt_le hv0 hvr0 (u := embVal ψ x) (v := embVal ψr x)
      have hp0 : 0 ≤ p x := abs_nonneg _
      have hpr0 : 0 ≤ pr x := abs_nonneg _
      have hP0 : 0 ≤ P x := add_nonneg hp0 hpr0
      have hQ0 : 0 ≤ Q x := add_nonneg (add_nonneg hv0 hvr0) hP0
      have hpP : p x ≤ P x := le_add_of_nonneg_right hpr0
      have hprP : pr x ≤ P x := le_add_of_nonneg_left hp0
      have hvQ : V k t β x ≤ Q x := by dsimp only [Q]; linarith only [hv0, hvr0, hP0]
      have hvrQ : vr x ≤ Q x := by dsimp only [Q]; linarith only [hv0, hvr0, hP0]
      have hPQ : P x ≤ Q x := by dsimp only [Q]; linarith only [hv0, hvr0, hP0]
      have ht_q1 : 4 * vr x ^ 3 * p x ^ 2 ≤ 4 * P x ^ 2 * Q x ^ 3 := by
        have p2 : p x ^ 2 ≤ P x ^ 2 := pow_le_pow_left₀ hp0 hpP 2
        have q3 : vr x ^ 3 ≤ Q x ^ 3 := pow_le_pow_left₀ hvr0 hvrQ 3
        calc 4 * vr x ^ 3 * p x ^ 2 = 4 * (p x ^ 2 * vr x ^ 3) := by ring
          _ ≤ 4 * (P x ^ 2 * Q x ^ 3) := mul_le_mul_of_nonneg_left
              (mul_le_mul p2 q3 (pow_nonneg hvr0 3) (sq_nonneg _)) (by norm_num)
          _ = 4 * P x ^ 2 * Q x ^ 3 := by ring
      have ht_q2 : 3 * V k t β x ^ 2 * vr x * pr x ^ 2 ≤ 3 * P x ^ 2 * Q x ^ 3 := by
        have p2 : pr x ^ 2 ≤ P x ^ 2 := pow_le_pow_left₀ hpr0 hprP 2
        have q3 : V k t β x ^ 2 * vr x ≤ Q x ^ 3 := by
          calc V k t β x ^ 2 * vr x ≤ Q x ^ 2 * Q x :=
                mul_le_mul (pow_le_pow_left₀ hv0 hvQ 2) hvrQ hvr0 (sq_nonneg _)
            _ = Q x ^ 3 := by ring
        calc 3 * V k t β x ^ 2 * vr x * pr x ^ 2 =
              3 * (pr x ^ 2 * (V k t β x ^ 2 * vr x)) := by ring
          _ ≤ 3 * (P x ^ 2 * Q x ^ 3) := mul_le_mul_of_nonneg_left
              (mul_le_mul p2 q3 (mul_nonneg (sq_nonneg _) hvr0) (sq_nonneg _)) (by norm_num)
          _ = 3 * P x ^ 2 * Q x ^ 3 := by ring
      have ht_q3 : (8 * V k t β x * p x + 4 * p x ^ 2 + V k t β x ^ 2) * pr x ^ 3 ≤
          13 * P x ^ 2 * Q x ^ 3 := by
        have h1 : 8 * V k t β x * p x * pr x ^ 3 ≤ 8 * P x ^ 2 * Q x ^ 3 := by
          have ha : p x * pr x ≤ P x ^ 2 := by
            calc p x * pr x ≤ P x * P x := mul_le_mul hpP hprP hpr0 hP0
              _ = P x ^ 2 := by ring
          have hb : V k t β x * pr x ^ 2 ≤ Q x ^ 3 := by
            calc V k t β x * pr x ^ 2 ≤ Q x * Q x ^ 2 :=
                  mul_le_mul hvQ (pow_le_pow_left₀ hpr0 (hprP.trans hPQ) 2) (sq_nonneg _) hQ0
              _ = Q x ^ 3 := by ring
          calc 8 * V k t β x * p x * pr x ^ 3 =
                8 * ((p x * pr x) * (V k t β x * pr x ^ 2)) := by ring
            _ ≤ 8 * (P x ^ 2 * Q x ^ 3) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul ha hb (mul_nonneg hv0 (sq_nonneg _)) (sq_nonneg _)) (by norm_num)
            _ = 8 * P x ^ 2 * Q x ^ 3 := by ring
        have h2 : 4 * p x ^ 2 * pr x ^ 3 ≤ 4 * P x ^ 2 * Q x ^ 3 := by
          calc 4 * p x ^ 2 * pr x ^ 3 = 4 * (p x ^ 2 * pr x ^ 3) := by ring
            _ ≤ 4 * (P x ^ 2 * Q x ^ 3) :=
                mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hp0 hpP 2)
                  (pow_le_pow_left₀ hpr0 (hprP.trans hPQ) 3) (pow_nonneg hpr0 3) (sq_nonneg _))
                  (by norm_num)
            _ = 4 * P x ^ 2 * Q x ^ 3 := by ring
        have h3 : V k t β x ^ 2 * pr x ^ 3 ≤ P x ^ 2 * Q x ^ 3 := by
          calc V k t β x ^ 2 * pr x ^ 3 = pr x ^ 2 * (V k t β x ^ 2 * pr x) := by ring
            _ ≤ P x ^ 2 * (Q x ^ 2 * Q x) :=
                mul_le_mul (pow_le_pow_left₀ hpr0 hprP 2)
                  (mul_le_mul (pow_le_pow_left₀ hv0 hvQ 2) (hprP.trans hPQ) hpr0 (sq_nonneg _))
                  (mul_nonneg (sq_nonneg _) hpr0) (sq_nonneg _)
            _ = P x ^ 2 * Q x ^ 3 := by ring
        linarith only [h1, h2, h3]
      have hbil' : |max (V k t β x + embVal ψ x) 0 ^ 2 *
            max (vr x + embVal ψr x) 0 ^ 3 - V k t β x ^ 2 * vr x ^ 3| ≤
          8 * V k t β x * vr x ^ 3 * p x + 3 * V k t β x ^ 2 * vr x ^ 2 * pr x +
            45 * P x ^ 2 * Q x ^ 3 := by
        have h0 : |max (V k t β x + embVal ψ x) 0 ^ 2 *
              max (vr x + embVal ψr x) 0 ^ 3 - V k t β x ^ 2 * vr x ^ 3| ≤
            8 * V k t β x * vr x ^ 3 * p x + 3 * V k t β x ^ 2 * vr x ^ 2 * pr x +
              4 * vr x ^ 3 * p x ^ 2 + 3 * V k t β x ^ 2 * vr x * pr x ^ 2 +
              (8 * V k t β x * p x + 4 * p x ^ 2 + V k t β x ^ 2) * pr x ^ 3 :=
          hbil.trans_eq (by dsimp only [p, pr, vr]; ring)
        have hnn_pq : 0 ≤ P x ^ 2 * Q x ^ 3 := mul_nonneg (sq_nonneg _) (pow_nonneg hQ0 3)
        linarith only [h0, ht_q1, ht_q2, ht_q3, hnn_pq]
      calc |max (V k t β x + embVal ψ x) 0 ^ 2 * max (vr x + embVal ψr x) 0 ^ 3 -
              V k t β x ^ 2 * vr x ^ 3| * |Zkt k t β x|
          ≤ (8 * V k t β x * vr x ^ 3 * p x + 3 * V k t β x ^ 2 * vr x ^ 2 * pr x +
              45 * P x ^ 2 * Q x ^ 3) * V k t β x :=
            mul_le_mul hbil' hz (abs_nonneg _) (by positivity)
        _ = dom_r x := by dsimp only [dom_r]; ring
    refine abs_integral_le_integral_abs.trans
      ((integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hdom_r hpt_r).trans ?_)
    dsimp only [dom_r]
    rw [integral_add (integrable_add_pt (ir1.1.const_mul 8) (ir2.1.const_mul 3))
        (ir3.1.const_mul 45),
      integral_add (ir1.1.const_mul 8) (ir2.1.const_mul 3),
      integral_const_mul, integral_const_mul, integral_const_mul]
    have hδ_le_R0 : deltaBeta β ≤ R0 := by dsimp only [R0]; exact le_mul_of_one_le_right hδ.le h1β
    have br1 : 8 * ∫ x, (V k t β x ^ 2 * vr x ^ 3) * p x ≤ 8 * C_r_lp1 * S * D * R0 ^ 2 := by
      have h0 := ir1.2.trans (mul_le_mul (hn_v2vr3.trans
        (mul_le_mul_of_nonneg_left hδ_le_R0 (by dsimp only [C_r_lp1]; positivity)))
        hp_n ENNReal.toReal_nonneg (by dsimp only [C_r_lp1]; positivity))
      exact (mul_le_mul_of_nonneg_left h0 (by norm_num)).trans_eq (by dsimp only [R]; ring)
    have br2 : 3 * ∫ x, (V k t β x ^ 3 * vr x ^ 2) * pr x ≤ 3 * C_r_lp2 * S * D * R0 ^ 2 := by
      have h0 := ir2.2.trans (mul_le_mul (hn_v3vr2.trans
        (mul_le_mul_of_nonneg_left hδ_le_R0 (by dsimp only [C_r_lp2]; positivity)))
        hpr_n ENNReal.toReal_nonneg (by dsimp only [C_r_lp2]; positivity))
      exact (mul_le_mul_of_nonneg_left h0 (by norm_num)).trans_eq (by dsimp only [R]; ring)
    have br3 : 45 * ∫ x, P x * P x * Q x * Q x * Q x * V k t β x ≤
        45 * (2 * S * D) ^ 2 * (2 * Cv + 2 * S) ^ 3 * Cv * R0 ^ 2 := by
      have h0 := ir3.2.trans (by gcongr : _ ≤
        (2 * S * R) * (2 * S * R) * (2 * Cv + 2 * S) * (2 * Cv + 2 * S) * (2 * Cv + 2 * S) * Cv)
      exact (mul_le_mul_of_nonneg_left h0 (by norm_num)).trans_eq (by dsimp only [R]; ring)
    dsimp only [C_one_r]; linarith only [br1, br2, br3]
  rw [tildeN2Star_def, inner_add_left, sum_inner]
  have hb0 := h_base (hβ_le.trans ((min_le_left _ _).trans (min_le_left _ _))) ht hbd
  have hsum_r : |∑ r ∈ S_fin,
        ⟪α • (posPartBilinRiesz (VD1p0 k t β + ψ) (rotPolyOp m k r (VD1p0 k t β + ψ)) -
            posPartBilinRiesz (VD1p0 k t β) (rotPolyOp m k r (VD1p0 k t β))),
          ZktD1p0 k t β⟫_ℝ| ≤ ((m - 1 : ℕ) : ℝ) * |α| * C_one_r * R0 ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum h_each_r).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (S_fin.card : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_univ S_fin).trans_eq (Fintype.card_fin (m - 1))
    calc (S_fin.card : ℝ) * (|α| * (C_one_r * R0 ^ 2))
        ≤ ((m - 1 : ℕ) : ℝ) * (|α| * (C_one_r * R0 ^ 2)) :=
          mul_le_mul_of_nonneg_right hcard
            (by dsimp only [C_one_r, Cv, C_r_lp1, C_r_lp2]; positivity)
      _ = ((m - 1 : ℕ) : ℝ) * |α| * C_one_r * R0 ^ 2 := by ring
  refine (abs_add_le _ _).trans ((add_le_add hb0 hsum_r).trans ?_)
  have h_eq1 : C_base * deltaBeta β ^ 2 * (1 + |β|) ^ 2 +
      ((m - 1 : ℕ) : ℝ) * |α| * C_one_r * R0 ^ 2 = (C_tot - 1) * R0 ^ 2 := by
    dsimp only [C_tot, R0]; ring
  have h_le1 : (C_tot - 1) * R0 ^ 2 ≤ C_tot * R0 ^ 2 := by
    have hsub : (C_tot - 1) * R0 ^ 2 = C_tot * R0 ^ 2 - R0 ^ 2 := by ring
    linarith only [hsub, sq_nonneg R0]
  exact (le_of_eq h_eq1).trans (h_le1.trans_eq (by dsimp only [R0]; ring))


end Papers.arxiv_2411_07951
