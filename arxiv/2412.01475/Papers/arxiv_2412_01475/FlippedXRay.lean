module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Haddad, "Planar radial mean bodies are
   convex", arXiv:2412.01475, https://arxiv.org/abs/2412.01475, DOI:
   https://doi.org/10.1090/proc/17444. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01475.PolygonXRay

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Flipped-Generator X-Ray Comparison for Side and Diagonal Transitions

This module analyzes the algebraic functional `altFunF K z p x` on the flipped side of a single
degenerate generator $z_0$ (parallel-side transition) or interior generator $z_{k_0}$
(parallel-diagonal transition), where $\langle z_{k_*}, R x \rangle < 0$ while every other
generator satisfies $\langle z_j, R x \rangle > 0$.

## Main declarations

- `Papers.arxiv_2412_01475.fLine`, `Papers.arxiv_2412_01475.fLine_mem_K_of_between`,
  `Papers.arxiv_2412_01475.fLine_inward_product`,
  `Papers.arxiv_2412_01475.fLine_diff_at_endpoints`,
  `Papers.arxiv_2412_01475.xrayLength_eq_sub_of_fLine_bounds`,
  `Papers.arxiv_2412_01475.altFunF_eq_sum_piece_integrals`,
  `Papers.arxiv_2412_01475.intervalIntegral_fLine_diff_rpow`.
- `Papers.arxiv_2412_01475.altFunF_le_radialMeanNorm_rpow_of_flipped_zero`,
  `Papers.arxiv_2412_01475.altFunF_rpow_le_radialMeanNorm_of_flipped_zero`: on the flipped
  half-plane of a parallel side $z_0$, $f_Z(x) \le \|x\|_{R_p K}^{-p}$ and
  $f_Z(x)^{-1/p} \le \|x\|_{R_p K}$ via subadditivity $(X + Y)^{1+p} \le X^{1+p} + Y^{1+p}$.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2412.01475`):
- Section `\label{sec_cones}`, Proposition `\label{prop_cone_union_vertex}`, equations (11)–(12)
  (subadditivity comparison of $f_Z$ and $\|\cdot\|_{R_p K}$ across a parallel side).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2412_01475

open Convex

/-! ### Side-line coordinates and elementary rpow inequalities -/

section FlippedHelpers

private lemma norm_sq_mul_inner_rotLeft' (x u v : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 * ⟪rotLeft u, v⟫ = ⟪u, rotRight x⟫ * ⟪v, x⟫ - ⟪u, x⟫ * ⟪v, rotRight x⟫ := by
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]
  rw [hnorm, inner_rotLeft_eq_det]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, star_trivial,
    rotRight_apply_zero, rotRight_apply_one]; ring

private lemma inner_rotRight_eq_inner_rotLeft' (a b : EuclideanSpace ℝ (Fin 2)) :
    ⟪a, rotRight b⟫ = ⟪b, rotLeft a⟫ := by rw [real_inner_comm, inner_rotRight_left]

private lemma rpow_add_le_add_rpow {q a b : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : (a + b) ^ q ≤ a ^ q + b ^ q := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · rcases hq0.eq_or_lt with rfl | hq_pos
    · simp
    · rw [zero_add, Real.zero_rpow hq_pos.ne', zero_add]
  rcases hb.eq_or_lt with rfl | hb_pos
  · rcases hq0.eq_or_lt with rfl | hq_pos
    · simp
    · rw [add_zero, Real.zero_rpow hq_pos.ne', add_zero]
  have hab : 0 < a + b := add_pos ha_pos hb_pos
  have ha_le : a / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
  have hb_le : b / (a + b) ≤ 1 := (div_le_one hab).mpr (by linarith)
  have h1 : a / (a + b) ≤ (a / (a + b)) ^ q :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos ha_pos hab) ha_le hq1
      |> fun h ↦ by simpa only [Real.rpow_one] using h
  have h2 : b / (a + b) ≤ (b / (a + b)) ^ q :=
    Real.rpow_le_rpow_of_exponent_ge (div_pos hb_pos hab) hb_le hq1
      |> fun h ↦ by simpa only [Real.rpow_one] using h
  have hsum : (1 : ℝ) ≤ (a / (a + b)) ^ q + (b / (a + b)) ^ q := by
    have : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hab.ne']
    linarith
  have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_pos_of_pos hab q).le
  rw [one_mul, add_mul, Real.div_rpow ha_pos.le hab.le, Real.div_rpow hb_pos.le hab.le,
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab q).ne',
    div_mul_cancel₀ _ (Real.rpow_pos_of_pos hab q).ne'] at hmul
  exact hmul

/-- Lipschitz bound for $s \mapsto s^q$ ($0 < q \le 1$) on $[c, \infty)$ ($c > 0$). -/
theorem abs_rpow_sub_le_of_ge {q c a b : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hc : 0 < c)
    (ha : c ≤ a) (hb : c ≤ b) : |a ^ q - b ^ q| ≤ q * c ^ (q - 1) * |a - b| := by
  have hmain : ∀ x y : ℝ, c ≤ x → x ≤ y → |y ^ q - x ^ q| ≤ q * c ^ (q - 1) * |y - x| := by
    intro x y hcx hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    have hcont : ContinuousOn (fun s : ℝ ↦ s ^ q) (Icc x y) :=
      ContinuousOn.rpow_const continuousOn_id fun s hs ↦
        Or.inl (lt_of_lt_of_le hc (hcx.trans hs.1)).ne'
    have hderiv : ∀ s ∈ Ioo x y, HasDerivAt (fun t : ℝ ↦ t ^ q) (q * s ^ (q - 1)) s :=
      fun s hs ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hc (hcx.trans hs.1.le)).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q)
      (fun s ↦ q * s ^ (q - 1)) hlt hcont hderiv
    have hξ_ge : c ≤ ξ := hcx.trans hξ.1.le
    have hpow_le : ξ ^ (q - 1) ≤ c ^ (q - 1) :=
      Real.rpow_le_rpow_of_nonpos hc hξ_ge (by linarith)
    have hdiff : y ^ q - x ^ q = q * ξ ^ (q - 1) * (y - x) := by
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope; linarith
    rw [hdiff, abs_mul, abs_of_pos (mul_pos hq0 (Real.rpow_pos_of_pos (hc.trans_le hξ_ge) _))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hq0.le) (abs_nonneg _)
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm (a ^ q), abs_sub_comm a]; exact hmain a b ha hab
  · exact hmain b a hb hba

/-- Lipschitz bound for $s \mapsto s^q$ ($q > 0$) on a compact positive interval $[m_0, M_0]$. -/
theorem abs_rpow_sub_le_on_Icc {q m₀ M₀ a b : ℝ} (hq : 0 < q) (hm₀ : 0 < m₀)
    (ha : a ∈ Icc m₀ M₀) (hb : b ∈ Icc m₀ M₀) :
    |a ^ q - b ^ q| ≤ q * max (m₀ ^ (q - 1)) (M₀ ^ (q - 1)) * |a - b| := by
  have hmain : ∀ x y : ℝ, x ∈ Icc m₀ M₀ → y ∈ Icc m₀ M₀ → x ≤ y →
      |y ^ q - x ^ q| ≤ q * max (m₀ ^ (q - 1)) (M₀ ^ (q - 1)) * |y - x| := by
    intro x y hx hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · simp
    have hcont : ContinuousOn (fun s : ℝ ↦ s ^ q) (Icc x y) :=
      ContinuousOn.rpow_const continuousOn_id fun s hs ↦
        Or.inl (lt_of_lt_of_le hm₀ (hx.1.trans hs.1)).ne'
    have hderiv : ∀ s ∈ Ioo x y, HasDerivAt (fun t : ℝ ↦ t ^ q) (q * s ^ (q - 1)) s :=
      fun s hs ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hm₀ (hx.1.trans hs.1.le)).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ q)
      (fun s ↦ q * s ^ (q - 1)) hlt hcont hderiv
    have hξ_mem : ξ ∈ Icc m₀ M₀ := ⟨hx.1.trans hξ.1.le, hξ.2.le.trans hy.2⟩
    have hpow_le : ξ ^ (q - 1) ≤ max (m₀ ^ (q - 1)) (M₀ ^ (q - 1)) := by
      rcases le_total 0 (q - 1) with hnn | hnp
      · exact (Real.rpow_le_rpow (hm₀.trans_le hξ_mem.1).le hξ_mem.2 hnn).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos hm₀ hξ_mem.1 hnp).trans (le_max_left _ _)
    have hdiff : y ^ q - x ^ q = q * ξ ^ (q - 1) * (y - x) := by
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hslope; linarith
    rw [hdiff, abs_mul, abs_of_pos (mul_pos hq (Real.rpow_pos_of_pos (hm₀.trans_le hξ_mem.1) _))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hq.le) (abs_nonneg _)
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm (a ^ q), abs_sub_comm a]; exact hmain a b ha hb hab
  · exact hmain b a hb ha hba

/-- Starting vertex index of the extended polygon side `altExtSide hm z r`. -/
def fStartIdx (m : ℕ) (r : Fin (m + 1)) : Fin (m + 1) :=
  if _ : r.1 = 0 then 0 else ⟨r.1 - 1, by omega⟩

/-- Definitional unfolding of `fStartIdx`. -/
theorem fStartIdx_def (m : ℕ) (r : Fin (m + 1)) :
    fStartIdx m r = if _ : r.1 = 0 then 0 else ⟨r.1 - 1, by omega⟩ :=
  rfl

/-- Ending vertex index of the extended polygon side `altExtSide hm z r`. -/
def fEndIdx (m : ℕ) (r : Fin (m + 1)) : Fin (m + 1) :=
  if _ : r.1 = m then ⟨m, by omega⟩ else ⟨r.1 + 1, by omega⟩

/-- Definitional unfolding of `fEndIdx`. -/
theorem fEndIdx_def (m : ℕ) (r : Fin (m + 1)) :
    fEndIdx m r = if _ : r.1 = m then ⟨m, by omega⟩ else ⟨r.1 + 1, by omega⟩ :=
  rfl

/-- The difference of the endpoint vertices of extended side `r` equals `altExtSide hm z r`. -/
theorem altVertex_fEnd_sub_fStart {m : ℕ} (hm : 2 ≤ m)
    (z : Fin m → EuclideanSpace ℝ (Fin 2)) (r : Fin (m + 1)) :
    altVertex z (fEndIdx m r) - altVertex z (fStartIdx m r) = altExtSide hm z r := by
  have hrlt : r.1 < m + 1 := r.2
  by_cases hr0 : r.1 = 0
  · simp only [fStartIdx, fEndIdx, hr0, ↓reduceDIte, show (0 : ℕ) ≠ m by omega, altExtSide_def]
    simpa [show (⟨0 + 1, by omega⟩ : Fin (m + 1)) = ⟨1, by omega⟩ from rfl] using
      altVertex_succ_sub z (j := 0) (by omega)
  · by_cases hrm : r.1 = m
    · simp only [fStartIdx, fEndIdx, hrm, ↓reduceDIte, altExtSide_def,
        show m ≠ 0 by omega]
      simpa [show (⟨m - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨m, by omega⟩ from
        Fin.ext (by dsimp; omega)] using altVertex_succ_sub z (j := m - 1) (by omega)
    · simp only [fStartIdx, fEndIdx, hr0, hrm, ↓reduceDIte, altExtSide_def, altSide_def]
      simpa [show (⟨r.1 - 1 + 2, by omega⟩ : Fin (m + 1)) = ⟨r.1 + 1, by omega⟩ from
        Fin.ext (by dsimp; omega)] using altVertex_add_two_sub z (j := r.1 - 1) (by omega)

private lemma altExtSide_inward_fStart {K : Set (EuclideanSpace ℝ (Fin 2))} {m : ℕ}
    {z : Fin m → EuclideanSpace ℝ (Fin 2)} (hgen : IsGeneratedBy K z) (r : Fin (m + 1))
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ K) :
    0 ≤ (-1 : ℝ) ^ (r.1 + 1) *
      ⟪y - altVertex z (fStartIdx m r), rotLeft (altExtSide hgen.two_le z r)⟫ := by
  have hm := hgen.two_le; have hrlt : r.1 < m + 1 := r.2
  have hin := altExtSide_inward_nonneg hgen r hy
  have hcyc : altPolygonCycle z (altSideCycleIdx hm r) = altVertex z (fStartIdx m r) ∨
      altPolygonCycle z (altSideCycleIdx hm r) = altVertex z (fEndIdx m r) := by
    rw [altPolygonCycle_def]
    by_cases hr0 : r.1 = 0
    · right; have hgt : ¬ (m ≤ m / 2) := by omega
      rw [show altSideCycleIdx hm r = ⟨m, by omega⟩ by simp [altSideCycleIdx_def, hr0],
        show altCycleIdx m ⟨m, by omega⟩ = ⟨1, by omega⟩ by simp [altCycleIdx_def, hgt]]
      simp only [fEndIdx, hr0, show (0 : ℕ) ≠ m by omega, ↓reduceDIte]
    · by_cases hrm : r.1 = m
      · rw [show altSideCycleIdx hm r = ⟨m / 2, by omega⟩ by
            simp [altSideCycleIdx_def, show m ≠ 0 by omega, hrm],
          show altCycleIdx m ⟨m / 2, by omega⟩ = ⟨2 * (m / 2), by omega⟩ by simp [altCycleIdx_def]]
        rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
        · right; simp only [fEndIdx, hrm, ↓reduceDIte]
          exact congrArg (altVertex z) (Fin.ext (by dsimp; omega))
        · left; simp only [fStartIdx, hr0, ↓reduceDIte]
          exact congrArg (altVertex z) (Fin.ext (by dsimp; omega))
      · rcases Nat.even_or_odd r.1 with ⟨q, hq⟩ | ⟨q, hq⟩
        · right; have hodd : r.1 % 2 ≠ 1 := by omega
          have hgt : ¬ (m - r.1 / 2 ≤ m / 2) := by omega
          rw [show altSideCycleIdx hm r = ⟨m - r.1 / 2, by omega⟩ by
              simp [altSideCycleIdx_def, hr0, hrm, hodd],
            show altCycleIdx m ⟨m - r.1 / 2, by omega⟩ =
              ⟨2 * (m - (m - r.1 / 2)) + 1, by omega⟩ by simp [altCycleIdx_def, hgt]]
          simp only [fEndIdx, hrm, ↓reduceDIte]
          exact congrArg (altVertex z) (Fin.ext (by dsimp; omega))
        · left; have hodd : r.1 % 2 = 1 := by omega
          have hle : r.1 / 2 ≤ m / 2 := by omega
          rw [show altSideCycleIdx hm r = ⟨r.1 / 2, by omega⟩ by
              simp [altSideCycleIdx_def, hr0, hrm, hodd],
            show altCycleIdx m ⟨r.1 / 2, by omega⟩ = ⟨2 * (r.1 / 2), by omega⟩ by
              simp [altCycleIdx_def, hle]]
          simp only [fStartIdx, hr0, ↓reduceDIte]
          exact congrArg (altVertex z) (Fin.ext (by dsimp; omega))
  have horth : ⟪altPolygonCycle z (altSideCycleIdx hm r) - altVertex z (fStartIdx m r),
      rotLeft (altExtSide hm z r)⟫ = 0 := by
    rcases hcyc with h1 | h2
    · rw [h1, sub_self, inner_zero_left]
    · rw [h2, altVertex_fEnd_sub_fStart hm z r, real_inner_comm, inner_rotLeft_self]
  rwa [show y - altVertex z (fStartIdx m r) = (y - altPolygonCycle z (altSideCycleIdx hm r)) +
    (altPolygonCycle z (altSideCycleIdx hm r) - altVertex z (fStartIdx m r)) by abel,
    inner_add_left, horth, add_zero]

/-- The $x$-coordinate along the supporting line of extended side `r` at height `t` along $R x$. -/
noncomputable def fLine {m : ℕ} (hm : 2 ≤ m)
    (z : Fin m → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))
    (r : Fin (m + 1)) (t : ℝ) : ℝ :=
  ⟪altVertex z (fStartIdx m r), x⟫ +
    ((t - ⟪altVertex z (fStartIdx m r), rotRight x⟫) /
      ⟪altExtSide hm z r, rotRight x⟫) * ⟪altExtSide hm z r, x⟫

/-- Definitional unfolding of `fLine`. -/
theorem fLine_def {m : ℕ} (hm : 2 ≤ m)
    (z : Fin m → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))
    (r : Fin (m + 1)) (t : ℝ) :
    fLine hm z x r t =
      ⟪altVertex z (fStartIdx m r), x⟫ +
        ((t - ⟪altVertex z (fStartIdx m r), rotRight x⟫) /
          ⟪altExtSide hm z r, rotRight x⟫) * ⟪altExtSide hm z r, x⟫ :=
  rfl

/-- Evaluation of `fLine` at the starting height of extended side `r`. -/
theorem fLine_at_start {m : ℕ} (hm : 2 ≤ m)
    (z : Fin m → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) (r : Fin (m + 1)) :
    fLine hm z x r ⟪altVertex z (fStartIdx m r), rotRight x⟫ =
      ⟪altVertex z (fStartIdx m r), x⟫ := by simp [fLine]

/-- Evaluation of `fLine` at the ending height of extended side `r`. -/
theorem fLine_at_end {m : ℕ} (hm : 2 ≤ m)
    {z : Fin m → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)} {r : Fin (m + 1)}
    (hden : ⟪altExtSide hm z r, rotRight x⟫ ≠ 0) :
    fLine hm z x r ⟪altVertex z (fEndIdx m r), rotRight x⟫ =
      ⟪altVertex z (fEndIdx m r), x⟫ := by
  rw [fLine, ← inner_sub_left, altVertex_fEnd_sub_fStart hm z r, div_self hden, one_mul,
    ← inner_add_left, ← altVertex_fEnd_sub_fStart hm z r, add_sub_cancel]

/-- Any point on the extended side segment `r` parameterized by `fLine` lies in $K$. -/
theorem fLine_mem_K_of_between {K : Set (EuclideanSpace ℝ (Fin 2))} {m : ℕ}
    {z : Fin m → EuclideanSpace ℝ (Fin 2)} (hgen : IsGeneratedBy K z)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) (r : Fin (m + 1)) {t : ℝ}
    (hden : ⟪altExtSide hgen.two_le z r, rotRight x⟫ ≠ 0)
    (hlam0 : 0 ≤ (t - ⟪altVertex z (fStartIdx m r), rotRight x⟫) /
      ⟪altExtSide hgen.two_le z r, rotRight x⟫)
    (hlam1 : (t - ⟪altVertex z (fStartIdx m r), rotRight x⟫) /
      ⟪altExtSide hgen.two_le z r, rotRight x⟫ ≤ 1) :
    t • rotRight x + fLine hgen.two_le z x r t • x ∈ K := by
  have hm := hgen.two_le
  set pA := altVertex z (fStartIdx m r); set pB := altVertex z (fEndIdx m r)
  have hsub : pB - pA = altExtSide hm z r := altVertex_fEnd_sub_fStart hm z r
  set lam := (t - ⟪pA, rotRight x⟫) / ⟪altExtSide hm z r, rotRight x⟫
  have hpt : t • rotRight x + fLine hm z x r t • x = (1 - lam) • pA + lam • pB := by
    have hrhs : (1 - lam) • pA + lam • pB = pA + lam • altExtSide hm z r := by
      rw [← hsub]; module
    rw [hrhs]; conv_rhs => rw [eq_inner_smul_add_rotRight hx (pA + lam • altExtSide hm z r)]
    have hx_c : ⟪pA + lam • altExtSide hm z r, x⟫ = fLine hm z x r t := by
      rw [inner_add_left, real_inner_smul_left]; rfl
    have hrx_c : ⟪pA + lam • altExtSide hm z r, rotRight x⟫ = t := by
      rw [inner_add_left, real_inner_smul_left]; simp only [lam]
      rw [div_mul_cancel₀ _ hden]; ring
    rw [hx_c, hrx_c, add_comm]
  rw [hpt]
  exact hgen.isConvexBody.convex (hgen.altVertex_mem _) (hgen.altVertex_mem _)
    (sub_nonneg.mpr hlam1) hlam0 (sub_add_cancel 1 lam)

/-- Signed inward half-plane bound for `fLine` on a generated polygon $K$. -/
theorem fLine_inward_product {K : Set (EuclideanSpace ℝ (Fin 2))} {m : ℕ}
    {z : Fin m → EuclideanSpace ℝ (Fin 2)} (hgen : IsGeneratedBy K z)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) (r : Fin (m + 1))
    (hden : ⟪altExtSide hgen.two_le z r, rotRight x⟫ ≠ 0)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ K) :
    0 ≤ ((-1 : ℝ) ^ (r.1 + 1) * ⟪altExtSide hgen.two_le z r, rotRight x⟫) *
      (⟪y, x⟫ - fLine hgen.two_le z x r ⟪y, rotRight x⟫) := by
  have hm := hgen.two_le; have hin := altExtSide_inward_fStart hgen r hy
  have hdet := norm_sq_mul_inner_rotLeft' x (altExtSide hm z r)
    (y - altVertex z (fStartIdx m r))
  rw [hx, one_pow, one_mul, real_inner_comm] at hdet
  have hfac : ⟪y - altVertex z (fStartIdx m r), rotLeft (altExtSide hm z r)⟫ =
      ⟪altExtSide hm z r, rotRight x⟫ * (⟪y, x⟫ - fLine hm z x r ⟪y, rotRight x⟫) := by
    rw [hdet, fLine, inner_sub_left, inner_sub_left]; field_simp [hden]; ring
  rwa [hfac, ← mul_assoc] at hin

private lemma fLine_diff_at_vertex {m : ℕ} (hm : 2 ≤ m)
    {z : Fin m → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1)
    {r : ℕ} (hr1 : 1 ≤ r) (hrm : r < m)
    (hden : ⟪altExtSide hm z ⟨r, by omega⟩, rotRight x⟫ ≠ 0) :
    let tr := ⟪altVertex z ⟨r, by omega⟩, rotRight x⟫
    (-1 : ℝ) ^ r * (fLine hm z x ⟨r, by omega⟩ tr -
      fLine hm z x ⟨r + 1, by omega⟩ tr) = ⟪altNormal z (r - 1) (by omega), x⟫⁻¹ := by
  intro tr
  have hside_r : altExtSide hm z ⟨r, by omega⟩ = altSide z (r - 1) (by omega) := by
    simpa [show (⟨r - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨r, by omega⟩ from
      Fin.ext (by dsimp; omega)] using altExtSide_mid hm z (j := r - 1) (by omega)
  have hstep : altVertex z ⟨r, by omega⟩ - altVertex z ⟨r - 1, by omega⟩ = z ⟨r - 1, by omega⟩ := by
    simpa [show (⟨r - 1 + 1, by omega⟩ : Fin (m + 1)) = ⟨r, by omega⟩ from
      Fin.ext (by dsimp; omega)] using altVertex_succ_sub z (j := r - 1) (by omega)
  have hline_rp : fLine hm z x ⟨r + 1, by omega⟩ tr = ⟪altVertex z ⟨r, by omega⟩, x⟫ := by
    have h := fLine_at_start hm z x ⟨r + 1, by omega⟩
    simpa [fStartIdx, show r + 1 ≠ 0 by omega] using h
  have hdet := norm_sq_mul_inner_rotLeft' x (altSide z (r - 1) (by omega)) (z ⟨r - 1, by omega⟩)
  rw [hx, one_pow, one_mul, altSide_def, map_add, inner_add_left, inner_rotLeft_self,
    zero_add, ← altSide_def] at hdet
  have hmul : ⟪altExtSide hm z ⟨r, by omega⟩, rotRight x⟫ *
      (fLine hm z x ⟨r, by omega⟩ tr - fLine hm z x ⟨r + 1, by omega⟩ tr) =
      -⟪rotLeft (z ⟨r - 1 + 1, by omega⟩), z ⟨r - 1, by omega⟩⟫ := by
    have h1 : tr - ⟪altVertex z ⟨r - 1, by omega⟩, rotRight x⟫ =
        ⟪z ⟨r - 1, by omega⟩, rotRight x⟫ := by rw [← inner_sub_left, hstep]
    have h2 : ⟪altVertex z ⟨r - 1, by omega⟩, x⟫ - ⟪altVertex z ⟨r, by omega⟩, x⟫ =
        -⟪z ⟨r - 1, by omega⟩, x⟫ := by rw [← inner_sub_left, ← neg_sub, inner_neg_left, hstep]
    rw [hline_rp, fLine]
    simp only [fStartIdx, show r ≠ 0 by omega, ↓reduceDIte]
    rw [h1, hside_r]
    have hden' : ⟪altSide z (r - 1) (by omega), rotRight x⟫ ≠ 0 := hside_r ▸ hden
    field_simp [hden']
    rw [show ⟪altSide z (r - 1) (by omega), rotRight x⟫ * ⟪altVertex z ⟨r - 1, by omega⟩, x⟫ +
        ⟪z ⟨r - 1, by omega⟩, rotRight x⟫ * ⟪altSide z (r - 1) (by omega), x⟫ -
        ⟪altSide z (r - 1) (by omega), rotRight x⟫ * ⟪altVertex z ⟨r, by omega⟩, x⟫ =
        ⟪altSide z (r - 1) (by omega), rotRight x⟫ *
          (⟪altVertex z ⟨r - 1, by omega⟩, x⟫ - ⟪altVertex z ⟨r, by omega⟩, x⟫) +
          ⟪z ⟨r - 1, by omega⟩, rotRight x⟫ * ⟪altSide z (r - 1) (by omega), x⟫ by ring, h2]
    linarith [hdet]
  have hnorm_x : ⟪altNormal z (r - 1) (by omega), x⟫ =
      ((-1 : ℝ) ^ (r - 1) * ⟪rotLeft (z ⟨r - 1 + 1, by omega⟩), z ⟨r - 1, by omega⟩⟫)⁻¹ *
        ⟪altExtSide hm z ⟨r, by omega⟩, rotRight x⟫ := by
    rw [altNormal_def, real_inner_smul_left, ← hside_r]; congr 1
    rw [real_inner_comm, ← inner_rotRight_eq_inner_rotLeft']
  have hpow_neg : (-1 : ℝ) ^ r = -((-1 : ℝ) ^ (r - 1)) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
    ring
  rw [hnorm_x, mul_inv, inv_inv]
  apply mul_left_cancel₀ hden
  calc ⟪altExtSide hm z ⟨r, by omega⟩, rotRight x⟫ *
        ((-1 : ℝ) ^ r * (fLine hm z x ⟨r, by omega⟩ tr -
          fLine hm z x ⟨r + 1, by omega⟩ tr))
      = (-1 : ℝ) ^ r * (⟪altExtSide hm z ⟨r, by omega⟩, rotRight x⟫ *
          (fLine hm z x ⟨r, by omega⟩ tr - fLine hm z x ⟨r + 1, by omega⟩ tr)) := by ring
    _ = (-1 : ℝ) ^ (r - 1) * ⟪rotLeft (z ⟨r - 1 + 1, by omega⟩), z ⟨r - 1, by omega⟩⟫ := by
        rw [hmul, hpow_neg]; ring
    _ = _ := by field_simp [hden]

/-- Values of the signed difference of consecutive `fLine` functions at the endpoint heights of
segment $k$. -/
theorem fLine_diff_at_endpoints {m : ℕ} (hm : 2 ≤ m)
    {z : Fin m → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1)
    (hden : ∀ r : Fin (m + 1), ⟪altExtSide hm z r, rotRight x⟫ ≠ 0) {k : ℕ} (hk : k < m) :
    let tk := ⟪altVertex z ⟨k, by omega⟩, rotRight x⟫
    let tkp := ⟪altVertex z ⟨k + 1, by omega⟩, rotRight x⟫
    (-1 : ℝ) ^ k * (fLine hm z x ⟨k, by omega⟩ tk -
      fLine hm z x ⟨k + 1, by omega⟩ tk) = altXrayVal z x k ∧
    (-1 : ℝ) ^ k * (fLine hm z x ⟨k, by omega⟩ tkp -
      fLine hm z x ⟨k + 1, by omega⟩ tkp) = altXrayVal z x (k + 1) := by
  intro tk tkp; constructor
  · by_cases hk0 : k = 0
    · subst hk0
      have h1 : fLine hm z x ⟨0, by omega⟩ ⟪altVertex z 0, rotRight x⟫ = ⟪altVertex z 0, x⟫ := by
        simpa [fStartIdx] using fLine_at_start hm z x ⟨0, by omega⟩
      have h2 : fLine hm z x ⟨1, by omega⟩ ⟪altVertex z 0, rotRight x⟫ = ⟪altVertex z 0, x⟫ := by
        simpa [fStartIdx] using fLine_at_start hm z x ⟨1, by omega⟩
      change (-1 : ℝ) ^ 0 * (fLine hm z x ⟨0, by omega⟩ ⟪altVertex z 0, rotRight x⟫ -
        fLine hm z x ⟨1, by omega⟩ ⟪altVertex z 0, rotRight x⟫) = altXrayVal z x 0
      rw [h1, h2, sub_self, mul_zero, altXrayVal_zero]
    · rw [altXrayVal_mid z x (by omega) hk]
      exact fLine_diff_at_vertex hm hx (by omega) hk (hden ⟨k, by omega⟩)
  · by_cases hkm : k + 1 = m
    · have h1 := fLine_at_end hm (hden ⟨k, by omega⟩)
      have h2 := fLine_at_end hm (hden ⟨k + 1, by omega⟩)
      have he1 : fEndIdx m ⟨k, by omega⟩ = ⟨m, by omega⟩ := by
        simp only [fEndIdx, show k ≠ m by omega, ↓reduceDIte]; exact Fin.ext (by dsimp; omega)
      have he2 : fEndIdx m ⟨k + 1, by omega⟩ = ⟨m, by omega⟩ := by
        simp only [fEndIdx, hkm, ↓reduceDIte]
      rw [he1] at h1; rw [he2] at h2
      rw [show tkp = ⟪altVertex z ⟨m, by omega⟩, rotRight x⟫ by simp [tkp, hkm],
        h1, h2, sub_self, mul_zero, altXrayVal_of_le z x (by omega)]
    · have hdiff := fLine_diff_at_vertex hm hx (by omega : 1 ≤ k + 1)
        (by omega : k + 1 < m) (hden ⟨k + 1, by omega⟩)
      have h1 : fLine hm z x ⟨k, by omega⟩ tkp = ⟪altVertex z ⟨k + 1, by omega⟩, x⟫ := by
        have h := fLine_at_end hm (hden ⟨k, by omega⟩)
        simpa [fEndIdx, show k ≠ m by omega] using h
      have h2 : fLine hm z x ⟨k + 2, by omega⟩ tkp = ⟪altVertex z ⟨k + 1, by omega⟩, x⟫ := by
        have h := fLine_at_start hm z x ⟨k + 2, by omega⟩
        simpa [fStartIdx, show k + 2 ≠ 0 by omega] using h
      have hswap : fLine hm z x ⟨k + 1, by omega⟩ tkp - fLine hm z x ⟨k + 2, by omega⟩ tkp =
          -(fLine hm z x ⟨k, by omega⟩ tkp - fLine hm z x ⟨k + 1, by omega⟩ tkp) := by
        rw [h1, h2]; ring
      change (-1 : ℝ) ^ (k + 1) * (fLine hm z x ⟨k + 1, by omega⟩ tkp -
          fLine hm z x ⟨k + 2, by omega⟩ tkp) =
          ⟪altNormal z (k + 1 - 1) (by omega), x⟫⁻¹ at hdiff
      rw [hswap, mul_neg, ← neg_mul, show -((-1 : ℝ) ^ (k + 1)) = (-1 : ℝ) ^ k by
        rw [pow_succ]; ring] at hdiff
      have hnc : altNormal z (k + 1 - 1) (by omega) = altNormal z k (by omega) := rfl
      rw [hnc] at hdiff; rwa [altXrayVal_mid z x (by omega) (by omega)]

/-- Affineness of the difference between two `fLine` functions. -/
theorem fLine_diff_affine {m : ℕ} (hm : 2 ≤ m)
    (z : Fin m → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))
    (r₁ r₂ : Fin (m + 1)) (t₀ t₁ s : ℝ) :
    let t := (1 - s) * t₀ + s * t₁
    fLine hm z x r₁ t - fLine hm z x r₂ t =
      (1 - s) * (fLine hm z x r₁ t₀ - fLine hm z x r₂ t₀) +
        s * (fLine hm z x r₁ t₁ - fLine hm z x r₂ t₁) := by
  intro t; simp only [fLine, t]; ring

/-- Computing the X-ray length of $K$ at height $t$ from matching lower and upper `fLine` bounds. -/
theorem xrayLength_eq_sub_of_fLine_bounds {K : Set (EuclideanSpace ℝ (Fin 2))} {m : ℕ}
    {z : Fin m → EuclideanSpace ℝ (Fin 2)} (hgen : IsGeneratedBy K z)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) {r₁ r₂ : Fin (m + 1)} {t : ℝ}
    (ha_mem : t • rotRight x + fLine hgen.two_le z x r₁ t • x ∈ K)
    (hb_mem : t • rotRight x + fLine hgen.two_le z x r₂ t • x ∈ K)
    (hlow : ∀ u : ℝ, t • rotRight x + u • x ∈ K → fLine hgen.two_le z x r₁ t ≤ u)
    (hhigh : ∀ u : ℝ, t • rotRight x + u • x ∈ K → u ≤ fLine hgen.two_le z x r₂ t) :
    xrayLength K x (t • rotRight x) =
      fLine hgen.two_le z x r₂ t - fLine hgen.two_le z x r₁ t := by
  set a := fLine hgen.two_le z x r₁ t; set b := fLine hgen.two_le z x r₂ t
  have hab : a ≤ b := hlow b hb_mem
  have hsec : {u : ℝ | t • rotRight x + u • x ∈ K} = Icc a b := by
    refine Subset.antisymm (fun u hu ↦ ⟨hlow u hu, hhigh u hu⟩) fun u hu ↦ ?_
    rcases eq_or_lt_of_le (hu.1.trans hu.2) with heq | hlt
    · have hua : u = a := le_antisymm (heq ▸ hu.2) hu.1; rwa [hua]
    · set lam := (u - a) / (b - a)
      have hcomb := hgen.isConvexBody.convex ha_mem hb_mem
        (sub_nonneg.mpr ((div_le_one (sub_pos.mpr hlt)).mpr (by linarith [hu.2])))
        (div_nonneg (sub_nonneg.mpr hu.1) (sub_pos.mpr hlt).le) (sub_add_cancel 1 lam)
      have hlin : (1 - lam) * a + lam * b = u := by
        simp only [lam]; field_simp [(sub_pos.mpr hlt).ne']; ring
      have hpt : (1 - lam) • (t • rotRight x + a • x) + lam • (t • rotRight x + b • x) =
          t • rotRight x + u • x := by
        calc _ = ((1 - lam) + lam) • (t • rotRight x) + ((1 - lam) * a + lam * b) • x := by module
          _ = _ := by rw [sub_add_cancel, one_smul, hlin]
      rwa [hpt] at hcomb
  rw [xrayLength_unit K hx, hsec, measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Every interior polygon side `altSide z j hj` has positive inner product with $R x$ for
$x \in C_Z'$. -/
theorem inner_altSide_rotRight_pos_of_openCone {m : ℕ} {z : Fin m → EuclideanSpace ℝ (Fin 2)}
    (hz : IsAlternating z) {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ altOpenCone z)
    {j : ℕ} (hj : j + 1 < m) : 0 < ⟪altSide z j hj, rotRight x⟫ := by
  rw [inner_rotRight_eq_inner_rotLeft', real_inner_comm,
    rotLeft_altSide_eq_smul_altNormal hz hj, real_inner_smul_left]
  exact mul_pos (hz.2 j hj) (by rw [real_inner_comm]; exact (mem_altOpenCone.mp hx).2 j hj)

/-- Uniform $m$-term piecewise-integral decomposition of `(p + 1) * volume.real K * altFunF`. -/
theorem altFunF_eq_sum_piece_integrals {K : Set (EuclideanSpace ℝ (Fin 2))} {m : ℕ}
    {z : Fin m → EuclideanSpace ℝ (Fin 2)} (hgen : IsGeneratedBy K z)
    (hnop : HasNoOppositeParallelSides K) {p : ℝ} (hp : -1 < p)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ altOpenCone z) :
    (p + 1) * volume.real K * altFunF K z p x =
      ∑ k ∈ Finset.range m, if hk : k < m then ⟪z ⟨k, hk⟩, rotRight x⟫ *
        ∫ s in (0 : ℝ)..1,
          ((1 - s) * altXrayVal z x k + s * altXrayVal z x (k + 1)) ^ (1 + p) else 0 := by
  have hm := hgen.two_le
  rw [altFunF_eq_piecewise_integral hgen hnop hp hx]
  let pieceTerm : ℕ → ℝ := fun k ↦ if hk : k < m then ⟪z ⟨k, hk⟩, rotRight x⟫ *
    ∫ s in (0 : ℝ)..1,
      ((1 - s) * altXrayVal z x k + s * altXrayVal z x (k + 1)) ^ (1 + p) else 0
  change _ = ∑ k ∈ Finset.range m, pieceTerm k
  conv_rhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ,
    show m - 1 = (m - 2) + 1 by omega, Finset.sum_range_succ']
  have hrot : ∀ (i : Fin m), ⟪z i, rotRight x⟫ = ⟪rotLeft (z i), x⟫ := fun i ↦ by
    rw [inner_rotRight_eq_inner_rotLeft', real_inner_comm]
  have h0 : pieceTerm 0 = ⟪rotLeft (z ⟨0, by omega⟩), x⟫ *
      (∫ s in (0 : ℝ)..1, (s * ⟪altNormal z 0 (by omega), x⟫⁻¹) ^ (1 + p)) := by
    simp only [pieceTerm, show (0 : ℕ) < m by omega, ↓reduceDIte, hrot, altXrayVal_zero,
      mul_zero, zero_add, altXrayVal_mid z x (by omega : 1 ≤ 1) (by omega : 1 < m), Nat.sub_self]
  have hmid : ∑ j ∈ Finset.range (m - 2), pieceTerm (j + 1) =
      ∑ j : Fin (m - 2), ⟪rotLeft (z ⟨j.1 + 1, by omega⟩), x⟫ *
        (∫ s in (0 : ℝ)..1, (⟪altNormal z j.1 (by omega), x⟫⁻¹ +
          s * (⟪altNormal z (j.1 + 1) (by omega), x⟫⁻¹ -
            ⟪altNormal z j.1 (by omega), x⟫⁻¹)) ^ (1 + p)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [pieceTerm, show j.1 + 1 < m by omega, ↓reduceDIte, hrot,
      altXrayVal_mid z x (by omega : 1 ≤ j.1 + 1) (by omega : j.1 + 1 < m),
      altXrayVal_mid z x (by omega : 1 ≤ j.1 + 1 + 1) (by omega : j.1 + 1 + 1 < m),
      Nat.add_sub_cancel]
    congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_; congr 1; ring
  have hlast : pieceTerm (m - 2 + 1) = ⟪rotLeft (z ⟨m - 1, by omega⟩), x⟫ *
      (∫ s in (0 : ℝ)..1, (s * ⟪altNormal z (m - 2) (by omega), x⟫⁻¹) ^ (1 + p)) := by
    have hnc : altNormal z (m - 2 + 1 - 1) (by omega) = altNormal z (m - 2) (by omega) := rfl
    simp only [pieceTerm, show m - 2 + 1 < m by omega, ↓reduceDIte, hrot,
      show (⟨m - 2 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; omega),
      altXrayVal_mid z x (by omega : 1 ≤ m - 2 + 1) (by omega : m - 2 + 1 < m),
      altXrayVal_of_le z x (by omega : m ≤ m - 2 + 1 + 1), mul_zero, add_zero, hnc]
    congr 1
    simpa [sub_self, sub_zero] using intervalIntegral.integral_comp_sub_left
      (fun s : ℝ ↦ (s * ⟪altNormal z (m - 2) (by omega), x⟫⁻¹) ^ (1 + p)) (1 : ℝ) (a := 0) (b := 1)
  rw [h0, hmid, hlast]; ring

/-- Rewrites the $k$-th piecewise term of `altFunF` as a signed interval integral of the
consecutive `fLine` difference over $[t_k, t_{k+1}]$. -/
theorem intervalIntegral_fLine_diff_rpow {m : ℕ} (hm : 2 ≤ m)
    {z : Fin m → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1)
    (hden : ∀ r : Fin (m + 1), ⟪altExtSide hm z r, rotRight x⟫ ≠ 0)
    (p : ℝ) {k : ℕ} (hk : k < m) (hstep : ⟪z ⟨k, hk⟩, rotRight x⟫ ≠ 0) :
    let tk := ⟪altVertex z ⟨k, by omega⟩, rotRight x⟫
    let tkp := ⟪altVertex z ⟨k + 1, by omega⟩, rotRight x⟫
    ⟪z ⟨k, hk⟩, rotRight x⟫ *
      ∫ s in (0 : ℝ)..1, ((1 - s) * altXrayVal z x k + s * altXrayVal z x (k + 1)) ^ (1 + p) =
      ∫ u in tk..tkp, ((-1 : ℝ) ^ k *
        (fLine hm z x ⟨k, by omega⟩ u - fLine hm z x ⟨k + 1, by omega⟩ u)) ^ (1 + p) := by
  intro tk tkp
  have hdiff : tkp - tk = ⟪z ⟨k, hk⟩, rotRight x⟫ := by
    rw [← inner_sub_left, altVertex_succ_sub z (j := k) hk]
  obtain ⟨hd0, hd1⟩ := fLine_diff_at_endpoints hm hx hden hk
  let F : ℝ → ℝ := fun u ↦ ((-1 : ℝ) ^ k *
    (fLine hm z x ⟨k, by omega⟩ u - fLine hm z x ⟨k + 1, by omega⟩ u)) ^ (1 + p)
  have hsub := intervalIntegral.integral_comp_mul_add (f := F) (a := (0 : ℝ)) (b := 1)
    (hdiff.symm ▸ hstep) tk
  simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hsub
  have hcongr : Set.EqOn (fun s ↦ F ((tkp - tk) * s + tk))
      (fun s ↦ ((1 - s) * altXrayVal z x k + s * altXrayVal z x (k + 1)) ^ (1 + p)) (uIcc 0 1) := by
    intro s _
    dsimp only [F]
    have ht : (tkp - tk) * s + tk = (1 - s) * tk + s * tkp := by ring
    rw [ht, fLine_diff_affine hm z x ⟨k, by omega⟩ ⟨k + 1, by omega⟩ tk tkp s,
      mul_add, mul_left_comm ((-1 : ℝ) ^ k) (1 - s), mul_left_comm ((-1 : ℝ) ^ k) s, hd0, hd1]
  rw [intervalIntegral.integral_congr hcongr] at hsub
  rw [← hdiff]
  exact ((inv_mul_eq_iff_eq_mul₀ (hdiff.symm ▸ hstep)).mp hsub.symm).symm

/-- Vanishing of the X-ray length of a generated polygon outside a bounding interval of vertex
heights. -/
theorem xrayLength_eq_zero_of_outside_vertex_bounds {K : Set (EuclideanSpace ℝ (Fin 2))}
    {m : ℕ} {z : Fin m → EuclideanSpace ℝ (Fin 2)} (hgen : IsGeneratedBy K z)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : ‖x‖ = 1) {a b : ℝ}
    (hv : ∀ j : Fin (m + 1), ⟪altVertex z j, rotRight x⟫ ∈ Icc a b)
    {t : ℝ} (ht : t ∉ Icc a b) : xrayLength K x (t • rotRight x) = 0 := by
  refine xrayLength_eq_zero_of_disjoint fun s hs_mem ↦ ht ?_
  rw [hgen.isPolygonBoundary.eq_convexHull, range_altPolygonCycle] at hs_mem
  have himg_eq : ∀ w : EuclideanSpace ℝ (Fin 2),
      (innerSL ℝ (rotRight x)).toLinearMap w = ⟪w, rotRight x⟫ := fun w ↦ by simp [real_inner_comm]
  have hbound : (innerSL ℝ (rotRight x)).toLinearMap (t • rotRight x + s • x) ∈ Icc a b := by
    refine convexHull_min (s := (innerSL ℝ (rotRight x)).toLinearMap '' range (altVertex z))
      (t := Icc a b) ?_ (convex_Icc a b : Convex ℝ _) ?_
    · rintro _ ⟨v, ⟨j, rfl⟩, rfl⟩; rw [himg_eq]; exact hv j
    · rw [← (innerSL ℝ (rotRight x)).toLinearMap.image_convexHull]
      exact ⟨t • rotRight x + s • x, hs_mem, rfl⟩
  rwa [himg_eq, (inner_add_smul_rotRight hx t s).1] at hbound

end FlippedHelpers

/-! ### Parallel-side flipped half-plane comparison -/

section FlippedSide

/-- **Flipped-side subadditivity bound**: when $z \colon \mathrm{Fin}\,m \to \mathbb{R}^2$
generates a convex polygon $K$ with no opposite parallel sides, $p \in (-1, 0)$, and
$x \in C_Z'$ satisfies $\langle z_0, R x \rangle < 0$ while $\langle z_j, R x \rangle > 0$ for
every $j \ne 0$, we have $f_Z(x) \le \|x\|_{R_p K}^{-p}$. -/
theorem altFunF_le_radialMeanNorm_rpow_of_flipped_zero
    {K : Set (EuclideanSpace ℝ (Fin 2))} {m : ℕ} {z : Fin m → EuclideanSpace ℝ (Fin 2)}
    (hgen : IsGeneratedBy K z) (hnop : HasNoOppositeParallelSides K)
    {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx_open : x ∈ altOpenCone z)
    (hz0_neg : ⟪z ⟨0, by have := hgen.two_le; omega⟩, rotRight x⟫ < 0)
    (hz_pos : ∀ j : Fin m, j.1 ≠ 0 → 0 < ⟪z j, rotRight x⟫) :
    altFunF K z p x ≤ (radialMeanNorm K p x) ^ (-p) := by
  have hm := hgen.two_le
  have hx_ne : x ≠ 0 := (mem_altOpenCone.mp hx_open).1
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx_ne
  set u : EuclideanSpace ℝ (Fin 2) := ‖x‖⁻¹ • x
  have hu_norm : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
  have hu_open : u ∈ altOpenCone z := by
    rw [mem_altOpenCone]
    exact ⟨fun h0 ↦ by simp [h0] at hu_norm, fun j hj ↦ by
      dsimp only [u]; rw [real_inner_smul_left]; exact mul_pos (inv_pos.mpr hnx)
        ((mem_altOpenCone.mp hx_open).2 j hj)⟩
  have huz0_neg : ⟪z ⟨0, by omega⟩, rotRight u⟫ < 0 := by
    dsimp only [u]; rw [map_smul, real_inner_smul_right]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hnx) hz0_neg
  have huz_pos : ∀ j : Fin m, j.1 ≠ 0 → 0 < ⟪z j, rotRight u⟫ := fun j hj ↦ by
    dsimp only [u]; rw [map_smul, real_inner_smul_right]
    exact mul_pos (inv_pos.mpr hnx) (hz_pos j hj)
  suffices hunit : altFunF K z p u ≤ (radialMeanNorm K p u) ^ (-p) by
    have hx_eq : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnx.ne']
    have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
    rw [hx_eq, altFunF_smul_pos K p hnx hu_open, radialMeanNorm_smul_pos K hp0.ne hnx u,
      Real.mul_rpow hnx.le (radialMeanNorm_pos hgen.isConvexBody hp1 hu_ne).le]
    exact mul_le_mul_of_nonneg_left hunit (Real.rpow_pos_of_pos hnx (-p)).le
  have hstep_pos : ∀ j : ℕ, 1 ≤ j → (hj : j < m) →
      ⟪altVertex z ⟨j, by omega⟩, rotRight u⟫ < ⟪altVertex z ⟨j + 1, by omega⟩, rotRight u⟫ :=
    fun j hj1 hjm ↦ by
      have : ⟪altVertex z ⟨j + 1, by omega⟩, rotRight u⟫ -
          ⟪altVertex z ⟨j, by omega⟩, rotRight u⟫ = ⟪z ⟨j, hjm⟩, rotRight u⟫ := by
        rw [← inner_sub_left, altVertex_succ_sub z hjm]
      linarith [huz_pos ⟨j, hjm⟩ (by dsimp; omega)]
  have hden_pos : ∀ r : Fin (m + 1), r.1 ≠ 0 → 0 < ⟪altExtSide hm z r, rotRight u⟫ := by
    intro r hr0
    by_cases hrm : r.1 = m
    · rw [show altExtSide hm z r = z ⟨m - 1, by omega⟩ by
        simp [altExtSide_def, show m ≠ 0 by omega, hrm]]
      exact huz_pos ⟨m - 1, by omega⟩ (by dsimp; omega)
    · rw [show altExtSide hm z r = altSide z (r.1 - 1) (by omega) by
        simp [altExtSide_def, hr0, hrm]]
      exact inner_altSide_rotRight_pos_of_openCone hgen.isAlternating hu_open (by omega)
  have hden_ne : ∀ r : Fin (m + 1), ⟪altExtSide hm z r, rotRight u⟫ ≠ 0 := fun r ↦ by
    by_cases hr0 : r.1 = 0
    · rw [show altExtSide hm z r = z ⟨0, by omega⟩ by simp [altExtSide_def, hr0]]
      exact huz0_neg.ne
    · exact (hden_pos r hr0).ne'
  let t : ℕ → ℝ := fun j ↦ ⟪altVertex z ⟨min j m, Nat.lt_succ_of_le (min_le_right j m)⟩, rotRight u⟫
  have ht0 : t 0 = 0 := by simp [t, altVertex_zero]
  have ht1_lt_t0 : t 1 < t 0 := by
    simp only [t, Nat.min_eq_left (by omega : 0 ≤ m), Nat.min_eq_left (by omega : 1 ≤ m)]
    have hdiff : ⟪altVertex z ⟨1, by omega⟩, rotRight u⟫ -
        ⟪altVertex z ⟨0, by omega⟩, rotRight u⟫ = ⟪z ⟨0, by omega⟩, rotRight u⟫ := by
      rw [← inner_sub_left]
      exact congrArg (fun v ↦ ⟪v, rotRight u⟫) (altVertex_succ_sub z (j := 0) (by omega))
    linarith [huz0_neg]
  have ht0_lt_t2 : t 0 < t 2 := by
    simp only [t, Nat.min_eq_left (by omega : 0 ≤ m), Nat.min_eq_left (by omega : 2 ≤ m)]
    have hside0 : altExtSide hm z ⟨1, by omega⟩ = altVertex z ⟨2, by omega⟩ -
        altVertex z ⟨0, by omega⟩ := by
      have h := (altVertex_fEnd_sub_fStart hm z ⟨1, by omega⟩).symm
      simpa [fStartIdx, fEndIdx, show (1 : ℕ) ≠ m by omega] using h
    have hp := hden_pos ⟨1, by omega⟩ (by simp)
    rw [hside0, inner_sub_left] at hp; linarith
  have ht_step : ∀ j : ℕ, 1 ≤ j → j < m → t j < t (j + 1) := fun j hj1 hjm ↦ by
    simp only [t, Nat.min_eq_left hjm.le, Nat.min_eq_left (by omega : j + 1 ≤ m)]
    exact hstep_pos j hj1 hjm
  have ht_mono_ge1 : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ m → t a ≤ t b := by
    intro a b ha hab hbm
    induction b with
    | zero => omega
    | succ b' ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (by omega) (by omega)).trans (ht_step b' (by omega) (by omega)).le
  have ht_Icc : ∀ j : Fin (m + 1), ⟪altVertex z j, rotRight u⟫ ∈ Icc (t 1) (t m) := fun j ↦ by
    have hj_eq : ⟪altVertex z j, rotRight u⟫ = t j.1 := by
      simp only [t, Nat.min_eq_left (by omega : j.1 ≤ m)]
    rw [hj_eq]
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hj1
    · rw [hj0]
      exact ⟨ht1_lt_t0.le, ht0_lt_t2.le.trans (ht_mono_ge1 2 m (by omega) hm le_rfl)⟩
    · exact ⟨ht_mono_ge1 1 j.1 le_rfl hj1 (by omega), ht_mono_ge1 j.1 m hj1 (by omega) le_rfl⟩
  let g : ℝ → ℝ := fun v ↦ (xrayLength K u (v • rotRight u)) ^ (1 + p)
  have hlow_side : ∀ r : Fin (m + 1), r.1 % 2 = 1 →
      ∀ v s : ℝ, v • rotRight u + s • u ∈ K → fLine hm z u r v ≤ s := by
    intro r hr_odd v s hmem
    have hpos := hden_pos r (by omega)
    have hin := fLine_inward_product hgen hu_norm r hpos.ne' hmem
    rw [(inner_add_smul_rotRight hu_norm v s).1, (inner_add_smul_rotRight hu_norm v s).2] at hin
    have hpow : (-1 : ℝ) ^ (r.1 + 1) = 1 := (Nat.even_iff.mpr (by omega)).neg_one_pow
    rw [hpow, one_mul] at hin
    linarith [nonneg_of_mul_nonneg_right hin hpos]
  have hhigh_side : ∀ r : Fin (m + 1), r.1 ≠ 0 → r.1 % 2 = 0 →
      ∀ v s : ℝ, v • rotRight u + s • u ∈ K → s ≤ fLine hm z u r v := by
    intro r hr0 hr_ev v s hmem
    have hpos := hden_pos r hr0
    have hin := fLine_inward_product hgen hu_norm r hpos.ne' hmem
    rw [(inner_add_smul_rotRight hu_norm v s).1, (inner_add_smul_rotRight hu_norm v s).2] at hin
    have hpow : (-1 : ℝ) ^ (r.1 + 1) = -1 := (Nat.odd_iff.mpr (by omega)).neg_one_pow
    rw [hpow, neg_one_mul] at hin
    have hnn : 0 ≤ -⟪altExtSide hm z r, rotRight u⟫ * (s - fLine hm z u r v) := by simpa using hin
    have hle0 : s - fLine hm z u r v ≤ 0 := by
      have := mul_nonneg_iff.mp hnn; rcases this with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · exact h2
    linarith
  have hlow_zero : ∀ v s : ℝ, v • rotRight u + s • u ∈ K →
      fLine hm z u ⟨0, by omega⟩ v ≤ s := by
    intro v s hmem
    have hin := fLine_inward_product hgen hu_norm ⟨0, by omega⟩ (hden_ne ⟨0, by omega⟩) hmem
    rw [(inner_add_smul_rotRight hu_norm v s).1, (inner_add_smul_rotRight hu_norm v s).2] at hin
    have hside0 : altExtSide hm z ⟨0, by omega⟩ = z ⟨0, by omega⟩ := by simp [altExtSide_def]
    rw [hside0] at hin
    have hpos_prod : 0 < (-1 : ℝ) ^ (0 + 1) * ⟪z ⟨0, by omega⟩, rotRight u⟫ := by
      simp; linarith
    linarith [nonneg_of_mul_nonneg_right hin hpos_prod]
  have hxray_10 : ∀ v ∈ Icc (t 1) (t 0),
      xrayLength K u (v • rotRight u) =
        fLine hm z u ⟨2, by omega⟩ v - fLine hm z u ⟨0, by omega⟩ v := by
    intro v hv
    have hmem0 : v • rotRight u + fLine hm z u ⟨0, by omega⟩ v • u ∈ K := by
      refine fLine_mem_K_of_between hgen hu_norm ⟨0, by omega⟩ (hden_ne ⟨0, by omega⟩) ?_ ?_
      · have hside0 : altExtSide hm z ⟨0, by omega⟩ = z ⟨0, by omega⟩ := by simp [altExtSide_def]
        have hst : ⟪altVertex z (fStartIdx m ⟨0, by omega⟩), rotRight u⟫ = t 0 := by
          simp [fStartIdx, t]
        rw [hside0, hst]
        exact div_nonneg_of_nonpos (sub_nonpos.mpr hv.2) huz0_neg.le
      · have hside0 : altExtSide hm z ⟨0, by omega⟩ = z ⟨0, by omega⟩ := by simp [altExtSide_def]
        have hst : ⟪altVertex z (fStartIdx m ⟨0, by omega⟩), rotRight u⟫ = t 0 := by
          simp [fStartIdx, t]
        have hdiff0 : ⟪z ⟨0, by omega⟩, rotRight u⟫ = t 1 - t 0 := by
          simp only [t, Nat.min_eq_left (by omega : 0 ≤ m), Nat.min_eq_left (by omega : 1 ≤ m)]
          rw [← inner_sub_left]
          exact congrArg (fun v ↦ ⟪v, rotRight u⟫) (altVertex_succ_sub z (j := 0) (by omega)).symm
        rw [hside0, hst, hdiff0, div_le_one_of_neg (by linarith)]
        linarith [hv.1]
    have hmem2 : v • rotRight u + fLine hm z u ⟨2, by omega⟩ v • u ∈ K := by
      have hpos2 := hden_pos ⟨2, by omega⟩ (by simp)
      have hst2 : ⟪altVertex z (fStartIdx m ⟨2, by omega⟩), rotRight u⟫ = t 1 := by
        simp [fStartIdx, t, Nat.min_eq_left (by omega : 1 ≤ m)]
      have hend2_ge : t 2 ≤ ⟪altVertex z (fEndIdx m ⟨2, by omega⟩), rotRight u⟫ := by
        by_cases hm2 : 2 = m
        · simp [fEndIdx, hm2, t]
        · simp only [fEndIdx, hm2, ↓reduceDIte]
          exact (ht_step 2 (by omega) (by omega)).le.trans_eq (by
            simp [t, Nat.min_eq_left (by omega : 3 ≤ m)])
      have hdiff2 : ⟪altExtSide hm z ⟨2, by omega⟩, rotRight u⟫ =
          ⟪altVertex z (fEndIdx m ⟨2, by omega⟩), rotRight u⟫ - t 1 := by
        rw [← hst2, ← inner_sub_left, altVertex_fEnd_sub_fStart hm z ⟨2, by omega⟩]
      refine fLine_mem_K_of_between hgen hu_norm ⟨2, by omega⟩ hpos2.ne' ?_ ?_
      · rw [hst2]; exact div_nonneg (sub_nonneg.mpr hv.1) hpos2.le
      · rw [hst2, div_le_one hpos2, hdiff2]; linarith [hv.2, ht0_lt_t2]
    exact xrayLength_eq_sub_of_fLine_bounds hgen hu_norm hmem0 hmem2
      (hlow_zero v) (hhigh_side ⟨2, by omega⟩ (by simp) (by simp) v)
  have hxray_02 : ∀ v ∈ Icc (t 0) (t 2),
      xrayLength K u (v • rotRight u) =
        fLine hm z u ⟨2, by omega⟩ v - fLine hm z u ⟨1, by omega⟩ v := by
    intro v hv
    have hmem1 : v • rotRight u + fLine hm z u ⟨1, by omega⟩ v • u ∈ K := by
      have hpos1 := hden_pos ⟨1, by omega⟩ (by simp)
      have hst1 : ⟪altVertex z (fStartIdx m ⟨1, by omega⟩), rotRight u⟫ = t 0 := by
        simp [fStartIdx, t]
      have hend1 : ⟪altVertex z (fEndIdx m ⟨1, by omega⟩), rotRight u⟫ = t 2 := by
        simp [fEndIdx, show (1 : ℕ) ≠ m by omega, t, Nat.min_eq_left hm]
      have hdiff1 : ⟪altExtSide hm z ⟨1, by omega⟩, rotRight u⟫ = t 2 - t 0 := by
        rw [← hst1, ← hend1, ← inner_sub_left, altVertex_fEnd_sub_fStart hm z ⟨1, by omega⟩]
      refine fLine_mem_K_of_between hgen hu_norm ⟨1, by omega⟩ hpos1.ne' ?_ ?_
      · rw [hst1]; exact div_nonneg (sub_nonneg.mpr hv.1) hpos1.le
      · rw [hst1, div_le_one hpos1, hdiff1]; linarith [hv.2]
    have hmem2 : v • rotRight u + fLine hm z u ⟨2, by omega⟩ v • u ∈ K := by
      have hpos2 := hden_pos ⟨2, by omega⟩ (by simp)
      have hst2 : ⟪altVertex z (fStartIdx m ⟨2, by omega⟩), rotRight u⟫ = t 1 := by
        simp [fStartIdx, t, Nat.min_eq_left (by omega : 1 ≤ m)]
      have hend2_ge : t 2 ≤ ⟪altVertex z (fEndIdx m ⟨2, by omega⟩), rotRight u⟫ := by
        by_cases hm2 : 2 = m
        · simp [fEndIdx, hm2, t]
        · simp only [fEndIdx, hm2, ↓reduceDIte]
          exact (ht_step 2 (by omega) (by omega)).le.trans_eq (by
            simp [t, Nat.min_eq_left (by omega : 3 ≤ m)])
      have hdiff2 : ⟪altExtSide hm z ⟨2, by omega⟩, rotRight u⟫ =
          ⟪altVertex z (fEndIdx m ⟨2, by omega⟩), rotRight u⟫ - t 1 := by
        rw [← hst2, ← inner_sub_left, altVertex_fEnd_sub_fStart hm z ⟨2, by omega⟩]
      refine fLine_mem_K_of_between hgen hu_norm ⟨2, by omega⟩ hpos2.ne' ?_ ?_
      · rw [hst2]; exact div_nonneg (sub_nonneg.mpr (ht1_lt_t0.le.trans hv.1)) hpos2.le
      · rw [hst2, div_le_one hpos2, hdiff2]; linarith [hv.2]
    exact xrayLength_eq_sub_of_fLine_bounds hgen hu_norm hmem1 hmem2
      (hlow_side ⟨1, by omega⟩ (by simp) v) (hhigh_side ⟨2, by omega⟩ (by simp) (by simp) v)
  have hxray_ge2 : ∀ k : ℕ, 2 ≤ k → (hk : k < m) → ∀ v ∈ Icc (t k) (t (k + 1)),
      xrayLength K u (v • rotRight u) = (-1 : ℝ) ^ k *
        (fLine hm z u ⟨k, by omega⟩ v - fLine hm z u ⟨k + 1, by omega⟩ v) := by
    intro k hk2 hkm v hv
    have hmem_k : v • rotRight u + fLine hm z u ⟨k, by omega⟩ v • u ∈ K := by
      have hpos := hden_pos ⟨k, by omega⟩ (by dsimp; omega)
      have hst : ⟪altVertex z (fStartIdx m ⟨k, by omega⟩), rotRight u⟫ = t (k - 1) := by
        simp [fStartIdx, show k ≠ 0 by omega, t, Nat.min_eq_left (by omega : k - 1 ≤ m)]
      have hend : ⟪altVertex z (fEndIdx m ⟨k, by omega⟩), rotRight u⟫ = t (k + 1) := by
        simp [fEndIdx, show k ≠ m by omega, t, Nat.min_eq_left (by omega : k + 1 ≤ m)]
      have hdiff : ⟪altExtSide hm z ⟨k, by omega⟩, rotRight u⟫ = t (k + 1) - t (k - 1) := by
        rw [← hst, ← hend, ← inner_sub_left, altVertex_fEnd_sub_fStart hm z ⟨k, by omega⟩]
      have hkm1 : t (k - 1) ≤ t k :=
        (ht_step (k - 1) (by omega) (by omega)).le.trans_eq (by congr 1; omega)
      refine fLine_mem_K_of_between hgen hu_norm ⟨k, by omega⟩ hpos.ne' ?_ ?_
      · rw [hst]; exact div_nonneg (sub_nonneg.mpr (hkm1.trans hv.1)) hpos.le
      · rw [hst, div_le_one hpos, hdiff]; linarith [hv.2]
    have hmem_kp : v • rotRight u + fLine hm z u ⟨k + 1, by omega⟩ v • u ∈ K := by
      have hpos := hden_pos ⟨k + 1, by omega⟩ (by dsimp; omega)
      have hst : ⟪altVertex z (fStartIdx m ⟨k + 1, by omega⟩), rotRight u⟫ = t k := by
        simp [fStartIdx, t, Nat.min_eq_left hkm.le]
      have hend_ge : t (k + 1) ≤ ⟪altVertex z (fEndIdx m ⟨k + 1, by omega⟩), rotRight u⟫ := by
        by_cases hkm1 : k + 1 = m
        · simp [fEndIdx, hkm1, t]
        · simp only [fEndIdx, hkm1, ↓reduceDIte]
          exact (ht_step (k + 1) (by omega) (by omega)).le.trans_eq (by
            simp [t, Nat.min_eq_left (by omega : k + 2 ≤ m)])
      have hdiff : ⟪altExtSide hm z ⟨k + 1, by omega⟩, rotRight u⟫ =
          ⟪altVertex z (fEndIdx m ⟨k + 1, by omega⟩), rotRight u⟫ - t k := by
        rw [← hst, ← inner_sub_left, altVertex_fEnd_sub_fStart hm z ⟨k + 1, by omega⟩]
      refine fLine_mem_K_of_between hgen hu_norm ⟨k + 1, by omega⟩ hpos.ne' ?_ ?_
      · rw [hst]; exact div_nonneg (sub_nonneg.mpr hv.1) hpos.le
      · rw [hst, div_le_one hpos, hdiff]; linarith [hv.2]
    rcases Nat.even_or_odd k with hk_ev | hk_odd
    · have hk_mod : k % 2 = 0 := Nat.even_iff.mp hk_ev
      rw [hk_ev.neg_one_pow, one_mul]
      exact xrayLength_eq_sub_of_fLine_bounds hgen hu_norm hmem_kp hmem_k
        (hlow_side ⟨k + 1, by omega⟩ (by dsimp; omega) v)
        (hhigh_side ⟨k, by omega⟩ (by dsimp; omega) (by dsimp; exact hk_mod) v)
    · have hk_mod : k % 2 = 1 := Nat.odd_iff.mp hk_odd
      rw [hk_odd.neg_one_pow, neg_one_mul, neg_sub]
      exact xrayLength_eq_sub_of_fLine_bounds hgen hu_norm hmem_k hmem_kp
        (hlow_side ⟨k, by omega⟩ (by dsimp; exact hk_mod) v)
        (hhigh_side ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega) v)
  have hpiece_eq : ∀ k : ℕ, (hk : k < m) →
      ⟪z ⟨k, hk⟩, rotRight u⟫ *
        ∫ s in (0 : ℝ)..1, ((1 - s) * altXrayVal z u k + s * altXrayVal z u (k + 1)) ^ (1 + p) =
        ∫ v in (t k)..(t (k + 1)), ((-1 : ℝ) ^ k *
          (fLine hm z u ⟨k, by omega⟩ v - fLine hm z u ⟨k + 1, by omega⟩ v)) ^ (1 + p) := by
    intro k hk
    have hstep_ne : ⟪z ⟨k, hk⟩, rotRight u⟫ ≠ 0 := by
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · exact huz0_neg.ne
      · exact (huz_pos ⟨k, hk⟩ (by dsimp; omega)).ne'
    simpa [t, Nat.min_eq_left hk.le, Nat.min_eq_left (by omega : k + 1 ≤ m)] using
      intervalIntegral_fLine_diff_rpow hm hu_norm hden_ne p hk hstep_ne
  have hint_fLine : ∀ (r₁ r₂ : Fin (m + 1)) (sgn a b : ℝ),
      IntervalIntegrable (fun v ↦ (sgn * (fLine hm z u r₁ v - fLine hm z u r₂ v)) ^ (1 + p))
        volume a b := fun r₁ r₂ sgn a b ↦
    (ContinuousOn.rpow_const (by unfold fLine; fun_prop)
      fun _ _ ↦ Or.inr (by linarith : 0 ≤ 1 + p)).intervalIntegrable
  have hint_diff : ∀ (r₁ r₂ : Fin (m + 1)) (a b : ℝ),
      IntervalIntegrable (fun v ↦ (fLine hm z u r₁ v - fLine hm z u r₂ v) ^ (1 + p))
        volume a b := fun r₁ r₂ a b ↦ by
    simpa only [one_mul] using hint_fLine r₁ r₂ 1 a b
  have h01_le : (∫ v in (t 0)..(t 1),
        ((-1 : ℝ) ^ 0 * (fLine hm z u ⟨0, by omega⟩ v - fLine hm z u ⟨1, by omega⟩ v)) ^ (1 + p)) +
      (∫ v in (t 1)..(t 2),
        ((-1 : ℝ) ^ 1 * (fLine hm z u ⟨1, by omega⟩ v - fLine hm z u ⟨2, by omega⟩ v)) ^ (1 + p)) ≤
      (∫ v in (t 1)..(t 0), g v) + (∫ v in (t 0)..(t 2), g v) := by
    have hflip : ∫ v in (t 0)..(t 1),
        ((-1 : ℝ) ^ 0 * (fLine hm z u ⟨0, by omega⟩ v - fLine hm z u ⟨1, by omega⟩ v)) ^ (1 + p) =
      -(∫ v in (t 1)..(t 0),
        (fLine hm z u ⟨0, by omega⟩ v - fLine hm z u ⟨1, by omega⟩ v) ^ (1 + p)) := by
      rw [intervalIntegral.integral_symm]; simp
    have hsplit : ∫ v in (t 1)..(t 2),
        ((-1 : ℝ) ^ 1 * (fLine hm z u ⟨1, by omega⟩ v - fLine hm z u ⟨2, by omega⟩ v)) ^ (1 + p) =
      (∫ v in (t 1)..(t 0),
        (fLine hm z u ⟨2, by omega⟩ v - fLine hm z u ⟨1, by omega⟩ v) ^ (1 + p)) +
      (∫ v in (t 0)..(t 2),
        (fLine hm z u ⟨2, by omega⟩ v - fLine hm z u ⟨1, by omega⟩ v) ^ (1 + p)) := by
      have hneg : ∀ v, (-1 : ℝ) ^ 1 * (fLine hm z u ⟨1, by omega⟩ v -
          fLine hm z u ⟨2, by omega⟩ v) =
          fLine hm z u ⟨2, by omega⟩ v - fLine hm z u ⟨1, by omega⟩ v := fun v ↦ by ring
      simp_rw [hneg]
      rw [intervalIntegral.integral_add_adjacent_intervals
        (hint_diff ⟨2, by omega⟩ ⟨1, by omega⟩ (t 1) (t 0))
        (hint_diff ⟨2, by omega⟩ ⟨1, by omega⟩ (t 0) (t 2))]
    have h02_eq : ∫ v in (t 0)..(t 2),
        (fLine hm z u ⟨2, by omega⟩ v - fLine hm z u ⟨1, by omega⟩ v) ^ (1 + p) =
        ∫ v in (t 0)..(t 2), g v :=
      intervalIntegral.integral_congr fun v hv ↦ by
        rw [uIcc_of_le ht0_lt_t2.le] at hv; dsimp only [g]; rw [hxray_02 v hv]
    have h10_sub : (∫ v in (t 1)..(t 0),
          (fLine hm z u ⟨2, by omega⟩ v - fLine hm z u ⟨1, by omega⟩ v) ^ (1 + p)) -
        (∫ v in (t 1)..(t 0),
          (fLine hm z u ⟨0, by omega⟩ v - fLine hm z u ⟨1, by omega⟩ v) ^ (1 + p)) ≤
        ∫ v in (t 1)..(t 0), g v := by
      have hcongr_g : ∫ v in (t 1)..(t 0), g v = ∫ v in (t 1)..(t 0),
          (fLine hm z u ⟨2, by omega⟩ v - fLine hm z u ⟨0, by omega⟩ v) ^ (1 + p) :=
        intervalIntegral.integral_congr fun v hv ↦ by
          rw [uIcc_of_le ht1_lt_t0.le] at hv; dsimp only [g]; rw [hxray_10 v hv]
      have hintZ := hint_diff ⟨2, by omega⟩ ⟨1, by omega⟩ (t 1) (t 0)
      have hintY := hint_diff ⟨0, by omega⟩ ⟨1, by omega⟩ (t 1) (t 0)
      have hintX := hint_diff ⟨2, by omega⟩ ⟨0, by omega⟩ (t 1) (t 0)
      rw [hcongr_g, ← intervalIntegral.integral_sub hintZ hintY]
      refine intervalIntegral.integral_mono_on ht1_lt_t0.le (hintZ.sub hintY) hintX fun v hv ↦ ?_
      have hX_nn : 0 ≤ fLine hm z u ⟨2, by omega⟩ v - fLine hm z u ⟨0, by omega⟩ v := by
        rw [← hxray_10 v hv, xrayLength_unit K hu_norm]; exact measureReal_nonneg
      have hY_nn : 0 ≤ fLine hm z u ⟨0, by omega⟩ v - fLine hm z u ⟨1, by omega⟩ v := by
        obtain ⟨hd0, hd1⟩ := fLine_diff_at_endpoints hm hu_norm hden_ne (k := 0) (by omega)
        set s := (v - t 0) / (t 1 - t 0)
        have hs0 : 0 ≤ s := div_nonneg_of_nonpos (sub_nonpos.mpr hv.2) (by linarith)
        have hs1 : s ≤ 1 := (div_le_one_of_neg (by linarith)).mpr (by linarith [hv.1])
        have hv_eq : (1 - s) * t 0 + s * t 1 = v := by
          simp only [s]; field_simp [(by linarith : t 1 - t 0 ≠ 0)]; ring
        have haff := fLine_diff_affine hm z u ⟨0, by omega⟩ ⟨1, by omega⟩ (t 0) (t 1) s
        dsimp only at haff; rw [hv_eq] at haff
        simp only [t, Nat.min_eq_left (by omega : 0 ≤ m), Nat.min_eq_left (by omega : 1 ≤ m)]
          at haff
        rw [pow_zero, one_mul] at hd0 hd1
        rw [haff, hd0, hd1]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs1) (altXrayVal_nonneg hu_open 0))
          (mul_nonneg hs0 (altXrayVal_nonneg hu_open 1))
      have hsum_eq : (fLine hm z u ⟨2, by omega⟩ v - fLine hm z u ⟨0, by omega⟩ v) +
          (fLine hm z u ⟨0, by omega⟩ v - fLine hm z u ⟨1, by omega⟩ v) =
          fLine hm z u ⟨2, by omega⟩ v - fLine hm z u ⟨1, by omega⟩ v := by ring
      have hsub := rpow_add_le_add_rpow (by linarith : 0 ≤ 1 + p) (by linarith : 1 + p ≤ 1)
        hX_nn hY_nn
      rw [hsum_eq] at hsub; linarith
    rw [hflip, hsplit, h02_eq]; linarith
  have hg_int_10 : IntervalIntegrable g volume (t 1) (t 0) :=
    (hint_diff ⟨2, by omega⟩ ⟨0, by omega⟩ (t 1) (t 0)).congr fun v hv ↦ by
      rw [uIoc_of_le ht1_lt_t0.le] at hv; dsimp only [g]
      exact (congrArg (· ^ (1 + p)) (hxray_10 v (Ioc_subset_Icc_self hv))).symm
  have hg_int_02 : IntervalIntegrable g volume (t 0) (t 2) :=
    (hint_diff ⟨2, by omega⟩ ⟨1, by omega⟩ (t 0) (t 2)).congr fun v hv ↦ by
      rw [uIoc_of_le ht0_lt_t2.le] at hv; dsimp only [g]
      exact (congrArg (· ^ (1 + p)) (hxray_02 v (Ioc_subset_Icc_self hv))).symm
  have hg_int_ge2 : ∀ k : ℕ, 2 ≤ k → (hkm : k < m) →
      IntervalIntegrable g volume (t k) (t (k + 1)) ∧
      ∫ v in (t k)..(t (k + 1)), ((-1 : ℝ) ^ k *
        (fLine hm z u ⟨k, by omega⟩ v - fLine hm z u ⟨k + 1, by omega⟩ v)) ^ (1 + p) =
      ∫ v in (t k)..(t (k + 1)), g v := fun k hk2 hkm ↦ by
    have hle : t k ≤ t (k + 1) := (ht_step k (by omega) hkm).le
    refine ⟨(hint_fLine ⟨k, by omega⟩ ⟨k + 1, by omega⟩ ((-1 : ℝ) ^ k) (t k) (t (k + 1))).congr
      fun v hv ↦ ?_, intervalIntegral.integral_congr fun v hv ↦ ?_⟩
    · rw [uIoc_of_le hle] at hv; dsimp only [g]
      exact (congrArg (· ^ (1 + p)) (hxray_ge2 k hk2 hkm v (Ioc_subset_Icc_self hv))).symm
    · rw [uIcc_of_le hle] at hv; dsimp only [g]
      exact (congrArg (· ^ (1 + p)) (hxray_ge2 k hk2 hkm v hv)).symm
  have htail_g : ∑ j ∈ Finset.range (m - 2), ∫ v in (t (2 + j))..(t (2 + j + 1)), g v =
      ∫ v in (t 2)..(t m), g v := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (n := m - 2)
      (a := fun j : ℕ ↦ t (2 + j)) (f := g) (μ := volume)
      fun j hj ↦ (hg_int_ge2 (2 + j) (by omega) (by omega)).1
    simpa [Nat.add_sub_cancel' hm, ← add_assoc] using hadj
  have htotal_le : (p + 1) * volume.real K * altFunF K z p u ≤ ∫ v : ℝ, g v := by
    rw [altFunF_eq_sum_piece_integrals hgen hnop hp1 hu_open]
    let piece : ℕ → ℝ := fun k ↦ if hk : k < m then ⟪z ⟨k, hk⟩, rotRight u⟫ *
      ∫ s in (0 : ℝ)..1,
        ((1 - s) * altXrayVal z u k + s * altXrayVal z u (k + 1)) ^ (1 + p) else 0
    change ∑ k ∈ Finset.range m, piece k ≤ _
    have hsum_split : ∑ k ∈ Finset.range m, piece k =
        (∫ v in (t 0)..(t 1), ((-1 : ℝ) ^ 0 *
          (fLine hm z u ⟨0, by omega⟩ v - fLine hm z u ⟨1, by omega⟩ v)) ^ (1 + p)) +
        (∫ v in (t 1)..(t 2), ((-1 : ℝ) ^ 1 *
          (fLine hm z u ⟨1, by omega⟩ v - fLine hm z u ⟨2, by omega⟩ v)) ^ (1 + p)) +
        ∑ j ∈ Finset.range (m - 2), ∫ v in (t (2 + j))..(t (2 + j + 1)), g v := by
      have hm_eq : m = 2 + (m - 2) := by omega
      have hsum2 : ∑ x ∈ Finset.range 2, piece x = piece 0 + piece 1 := by
        simp [Finset.sum_range_succ]
      conv_lhs => rw [hm_eq, Finset.sum_range_add, hsum2]
      have hp0' : piece 0 = ∫ v in (t 0)..(t 1), ((-1 : ℝ) ^ 0 *
          (fLine hm z u ⟨0, by omega⟩ v - fLine hm z u ⟨1, by omega⟩ v)) ^ (1 + p) := by
        simp only [piece, show (0 : ℕ) < m by omega, ↓reduceDIte]; exact hpiece_eq 0 (by omega)
      have hp1' : piece 1 = ∫ v in (t 1)..(t 2), ((-1 : ℝ) ^ 1 *
          (fLine hm z u ⟨1, by omega⟩ v - fLine hm z u ⟨2, by omega⟩ v)) ^ (1 + p) := by
        simp only [piece, show (1 : ℕ) < m by omega, ↓reduceDIte]; exact hpiece_eq 1 (by omega)
      have htail' : ∑ j ∈ Finset.range (m - 2), piece (2 + j) =
          ∑ j ∈ Finset.range (m - 2), ∫ v in (t (2 + j))..(t (2 + j + 1)), g v :=
        Finset.sum_congr rfl fun j hj ↦ by
          have hj' : 2 + j < m := by rw [Finset.mem_range] at hj; omega
          simp only [piece, hj', ↓reduceDIte]
          rw [hpiece_eq (2 + j) hj', (hg_int_ge2 (2 + j) (by omega) hj').2]
      rw [hp0', hp1', htail']
    have htotal_int : ∫ v : ℝ, g v = ∫ v in (t 1)..(t m), g v := by
      rw [intervalIntegral.integral_of_le (ht_mono_ge1 1 m le_rfl (by omega) le_rfl),
        ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      refine (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ ?_).symm
      dsimp only [g]
      rw [xrayLength_eq_zero_of_outside_vertex_bounds hgen hu_norm ht_Icc hv,
        Real.zero_rpow (by linarith : 1 + p ≠ 0)]
    have hg_int_2m : IntervalIntegrable g volume (t 2) (t m) :=
      IntervalIntegrable.trans_iterate_Ico (f := g) (μ := volume) (a := t) (m := 2) (n := m) hm
        fun j hj ↦ (hg_int_ge2 j hj.1 hj.2).1
    have hcomb_int : (∫ v in (t 1)..(t 0), g v) + (∫ v in (t 0)..(t 2), g v) +
        (∫ v in (t 2)..(t m), g v) = ∫ v in (t 1)..(t m), g v := by
      rw [intervalIntegral.integral_add_adjacent_intervals hg_int_10 hg_int_02,
        intervalIntegral.integral_add_adjacent_intervals (hg_int_10.trans hg_int_02) hg_int_2m]
    rw [hsum_split, htail_g, htotal_int, ← hcomb_int]; linarith
  have hnorm_u := radialMeanNorm_eq_xray_integral_planar hgen.isConvexBody hp1 hp0.ne hu_norm
  have hvol_pos : 0 < (p + 1) * volume.real K :=
    mul_pos (by linarith) hgen.isConvexBody.volumeReal_pos
  have hint_nn : 0 ≤ ((p + 1) * volume.real K)⁻¹ * ∫ v : ℝ, g v :=
    mul_nonneg (inv_nonneg.mpr hvol_pos.le)
      (MeasureTheory.integral_nonneg fun v ↦ Real.rpow_nonneg
        (by rw [xrayLength_unit K hu_norm]; exact measureReal_nonneg) _)
  have hpow_eq : (radialMeanNorm K p u) ^ (-p) = ((p + 1) * volume.real K)⁻¹ * ∫ v : ℝ, g v := by
    rw [hnorm_u, ← Real.rpow_mul hint_nn]
    have hexp : (-p⁻¹) * (-p) = 1 := by field_simp [hp0.ne]
    rw [hexp, Real.rpow_one]
  rw [hpow_eq, inv_mul_eq_div, le_div_iff₀' hvol_pos]
  exact htotal_le

/-- Corollary of `altFunF_le_radialMeanNorm_rpow_of_flipped_zero`: when $f_Z(x) \ge 0$, raising
both sides to $-1/p > 0$ yields $f_Z(x)^{-1/p} \le \|x\|_{R_p K}$. -/
theorem altFunF_rpow_le_radialMeanNorm_of_flipped_zero
    {K : Set (EuclideanSpace ℝ (Fin 2))} {m : ℕ} {z : Fin m → EuclideanSpace ℝ (Fin 2)}
    (hgen : IsGeneratedBy K z) (hnop : HasNoOppositeParallelSides K)
    {p : ℝ} (hp1 : -1 < p) (hp0 : p < 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx_open : x ∈ altOpenCone z) (hf_nn : 0 ≤ altFunF K z p x)
    (hz0_neg : ⟪z ⟨0, by have := hgen.two_le; omega⟩, rotRight x⟫ < 0)
    (hz_pos : ∀ j : Fin m, j.1 ≠ 0 → 0 < ⟪z j, rotRight x⟫) :
    (altFunF K z p x) ^ (-p⁻¹) ≤ radialMeanNorm K p x := by
  have hle := altFunF_le_radialMeanNorm_rpow_of_flipped_zero hgen hnop hp1 hp0
    hx_open hz0_neg hz_pos
  have hexp_nn : (0 : ℝ) ≤ -p⁻¹ := by rw [neg_nonneg, inv_nonpos]; exact hp0.le
  have hpow := Real.rpow_le_rpow hf_nn hle hexp_nn
  have hnorm_nn : 0 ≤ radialMeanNorm K p x :=
    (radialMeanNorm_pos hgen.isConvexBody hp1 (mem_altOpenCone.mp hx_open).1).le
  rw [← Real.rpow_mul hnorm_nn, show (-p) * (-p⁻¹) = 1 by field_simp [hp0.ne],
    Real.rpow_one] at hpow
  exact hpow

end FlippedSide

end Papers.arxiv_2412_01475
