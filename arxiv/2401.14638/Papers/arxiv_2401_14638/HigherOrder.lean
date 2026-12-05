module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Héctor A. Chang-Lara, "A Visual Approach to
   the Regularity Theory for Fully Nonlinear Elliptic Equations", arXiv:2401.14638 (v2),
   https://arxiv.org/abs/2401.14638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2401_14638.Defs
public import Papers.arxiv_2401_14638.Laplacian
public import Papers.arxiv_2401_14638.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Module.Multilinear.Topology
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Section 2 (Part 3): Multidimensional Rolle Interpolation and Higher-Order Estimates

This module formalizes Corollary 2.11 (`cor:high_ord_est`) of Héctor A. Chang-Lara,
*A Visual Approach to the Regularity Theory for Fully Nonlinear Elliptic Equations*
(`arXiv:2401.14638v2`), proved under standard Lean axioms:

- `paraboloid_rolle_interpolation`: multidimensional Rolle's theorem via a concave paraboloid
  barrier on a closed ball (used in Lemma 2.3, `lem:inter`, `main.tex:160–181`).
- `interior_higher_order_laplacian` (Corollary 2.11, `cor:high_ord_est`): interior weighted
  higher-order Hölder estimates for `D^k u` in terms of `\mathrm{osc}_Ω u` and
  `‖D^k (Δ u)‖_{L^p(Ω)}^{(k + 2 - n / p)}` for all `k : ℕ`, `p ≥ 1`, and `p > n / 2`.
-/

public section

namespace Papers.arxiv_2401_14638

open scoped ENNReal NNReal Topology ContDiff
open MeasureTheory Metric Set Filter Topology InnerProductSpace Laplacian

section HigherOrder

variable {n : ℕ}

/-! ### Multidimensional Rolle Interpolation via Concave Paraboloids -/

/-- **Multidimensional Rolle's Theorem via Concave Paraboloid** (used in Lemma 2.3, `lem:inter`,
`main.tex:160–181`): for any function `u` that is continuous on `\overline{B_r(x₁)}` and
differentiable on `B_r(x₁)` (`r > 0`), there exists an interior contact point `x₂ ∈ B_r(x₁)` with
`‖Du(x₂)‖ ≤ (2 / r) \mathrm{osc}_{\overline{B_r(x₁)}} u`. -/
theorem paraboloid_rolle_interpolation
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x₁ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) (hcont : ContinuousOn u (closedBall x₁ r))
    (hdiff : DifferentiableOn ℝ u (ball x₁ r)) :
    ∃ x₂ ∈ ball x₁ r,
      ENNReal.ofReal ‖fderiv ℝ u x₂‖ ≤ ENNReal.ofReal (2 / r) * osc u (closedBall x₁ r) := by
  have hcomp : IsCompact (closedBall x₁ r) := isCompact_closedBall x₁ r
  have hne : (closedBall x₁ r).Nonempty := ⟨x₁, mem_closedBall_self hr.le⟩
  obtain ⟨x_min, hx_min, hmin_u⟩ := hcomp.exists_isMinOn hne hcont
  obtain ⟨x_max, hx_max, hmax_u⟩ := hcomp.exists_isMaxOn hne hcont
  set m₀ : ℝ := u x_min
  set M : ℝ := u x_max - u x_min
  have hM_nn : 0 ≤ M := sub_nonneg.2 (hmin_u hx_max)
  have hM_le_osc : ENNReal.ofReal M ≤ osc u (closedBall x₁ r) := by
    rw [show M = |u x_max - u x_min| from (abs_of_nonneg hM_nn).symm]
    exact ofReal_abs_sub_le_osc hx_min hx_max
  set c : ℝ := 2 * M / r ^ 2
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x => m₀ + M + paraboloid c x₁ x
  have hφ_eq : ∀ x, φ x = m₀ + M - (M / r ^ 2) * ‖x - x₁‖ ^ 2 := fun x => by
    simp only [φ, paraboloid_def, c]; ring
  have hφ_x₁ : u x₁ ≤ φ x₁ := by
    rw [hφ_eq x₁, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, sub_zero]
    have hle : u x₁ ≤ u x_max := hmax_u (mem_closedBall_self hr.le)
    simp only [m₀, M]; linarith
  have hφ_sphere : ∀ x ∈ closedBall x₁ r, ‖x - x₁‖ = r → φ x ≤ u x := fun x hx hnorm => by
    rw [hφ_eq x, hnorm, div_mul_cancel₀ M (pow_pos hr 2).ne']
    have hle : m₀ ≤ u x := hmin_u hx
    linarith
  have hφ_cont : Continuous φ := continuous_const.add (contDiff_paraboloid c x₁).continuous
  obtain ⟨x', hx', hmin_diff⟩ := hcomp.exists_isMinOn hne (hcont.sub hφ_cont.continuousOn)
  have hx₂_ex : ∃ x₂ ∈ ball x₁ r, IsMinOn (fun x => u x - φ x) (closedBall x₁ r) x₂ := by
    by_cases hnonneg : 0 ≤ u x' - φ x'
    · refine ⟨x₁, mem_ball_self hr, isMinOn_iff.2 fun y hy => ?_⟩
      have h1 : u x' - φ x' ≤ u y - φ y := hmin_diff hy
      linarith
    · push Not at hnonneg
      have hx'_ball : x' ∈ ball x₁ r := by
        rw [mem_closedBall, dist_eq_norm] at hx'
        rw [mem_ball, dist_eq_norm]
        rcases lt_or_eq_of_le hx' with hlt | heq
        · exact hlt
        · exfalso
          have hge := hφ_sphere x' (by rw [mem_closedBall, dist_eq_norm]; exact hx') heq
          linarith
      exact ⟨x', hx'_ball, hmin_diff⟩
  obtain ⟨x₂, hx₂_ball, hmin_x₂⟩ := hx₂_ex
  have hloc : IsLocalMin (fun x => u x - φ x) x₂ :=
    hmin_x₂.isLocalMin (Filter.mem_of_superset (isOpen_ball.mem_nhds hx₂_ball)
      ball_subset_closedBall)
  have hu_diff : DifferentiableAt ℝ u x₂ :=
    hdiff.differentiableAt (isOpen_ball.mem_nhds hx₂_ball)
  have hφ_grad : HasGradientAt φ (-c • (x₂ - x₁)) x₂ := by
    have h0 := (hasGradientAt_paraboloid c x₁ x₂).hasFDerivAt.const_add (m₀ + M)
    rwa [hasGradientAt_iff_hasFDerivAt]
  have hfderiv_eq : fderiv ℝ u x₂ = fderiv ℝ φ x₂ := by
    have hsub := fderiv_sub hu_diff hφ_grad.hasFDerivAt.differentiableAt
    change fderiv ℝ (fun x => u x - φ x) x₂ = fderiv ℝ u x₂ - fderiv ℝ φ x₂ at hsub
    rw [hloc.fderiv_eq_zero] at hsub
    exact sub_eq_zero.1 hsub.symm
  have hnorm_u : ‖fderiv ℝ u x₂‖ ≤ (2 / r) * M := by
    rw [hfderiv_eq, hφ_grad.hasFDerivAt.fderiv, LinearIsometryEquiv.norm_map, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity : 0 ≤ c)]
    rw [mem_ball, dist_eq_norm] at hx₂_ball
    calc c * ‖x₂ - x₁‖ ≤ c * r := mul_le_mul_of_nonneg_left hx₂_ball.le (by positivity)
      _ = (2 / r) * M := by simp only [c]; field_simp [hr.ne']
  refine ⟨x₂, hx₂_ball, ?_⟩
  calc ENNReal.ofReal ‖fderiv ℝ u x₂‖
      ≤ ENNReal.ofReal ((2 / r) * M) := ENNReal.ofReal_le_ofReal hnorm_u
    _ = ENNReal.ofReal (2 / r) * ENNReal.ofReal M := ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (2 / r) * osc u (closedBall x₁ r) := by gcongr

/-! ### Private Auxiliary Lemmas: Absorption, Balls, and Multilinear Coordinates -/

private lemma ennreal_absorb_half {S A : ℝ≥0∞} (hS : S ≠ ⊤)
    (hle : S ≤ A + ENNReal.ofReal (1 / 2 : ℝ) * S) :
    S ≤ ENNReal.ofReal 2 * A := by
  by_cases hA : A = ⊤
  · rw [hA, ENNReal.mul_top (ENNReal.ofReal_pos.2 two_pos).ne']; exact le_top
  have hhalf_ne : ENNReal.ofReal (1 / 2 : ℝ) * S ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS
  have hreal : S.toReal ≤ A.toReal + (1 / 2 : ℝ) * S.toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hA, hhalf_ne⟩) hle
    rwa [ENNReal.toReal_add hA hhalf_ne, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by norm_num)] at h1
  calc S = ENNReal.ofReal S.toReal := (ENNReal.ofReal_toReal hS).symm
    _ ≤ ENNReal.ofReal (2 * A.toReal) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ENNReal.ofReal 2 * ENNReal.ofReal A.toReal := ENNReal.ofReal_mul zero_le_two
    _ = ENNReal.ofReal 2 * A := by rw [ENNReal.ofReal_toReal hA]

private lemma ennreal_absorb_step {S P O T : ℝ≥0∞} {a b c η C ε : ℝ}
    (hS : S ≠ ⊤) (ha : 0 ≤ a) (_hb : 0 ≤ b) (hη : a * η = 1 / 2)
    (hC : 2 * (a * c) ≤ C) (hε : 2 * b ≤ ε)
    (h1 : S ≤ ENNReal.ofReal a * P + ENNReal.ofReal b * T)
    (h2 : P ≤ ENNReal.ofReal c * O + ENNReal.ofReal η * S) :
    S ≤ ENNReal.ofReal C * O + ENNReal.ofReal ε * T := by
  have haP : ENNReal.ofReal a * P ≤
      ENNReal.ofReal (a * c) * O + ENNReal.ofReal (1 / 2 : ℝ) * S := by
    calc ENNReal.ofReal a * P
        ≤ ENNReal.ofReal a * (ENNReal.ofReal c * O + ENNReal.ofReal η * S) := by gcongr
      _ = ENNReal.ofReal (a * c) * O + ENNReal.ofReal (a * η) * S := by
          rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul ha]
      _ = ENNReal.ofReal (a * c) * O + ENNReal.ofReal (1 / 2 : ℝ) * S := by rw [hη]
  have hle_abs : S ≤ (ENNReal.ofReal (a * c) * O + ENNReal.ofReal b * T) +
      ENNReal.ofReal (1 / 2 : ℝ) * S := by
    calc S ≤ (ENNReal.ofReal (a * c) * O + ENNReal.ofReal (1 / 2 : ℝ) * S) +
              ENNReal.ofReal b * T := h1.trans (add_le_add haP le_rfl)
      _ = (ENNReal.ofReal (a * c) * O + ENNReal.ofReal b * T) +
            ENNReal.ofReal (1 / 2 : ℝ) * S := by ac_rfl
  calc S ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (a * c) * O + ENNReal.ofReal b * T) :=
        ennreal_absorb_half hS hle_abs
    _ = ENNReal.ofReal (2 * (a * c)) * O + ENNReal.ofReal (2 * b) * T := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_mul zero_le_two]
    _ ≤ ENNReal.ofReal C * O + ENNReal.ofReal ε * T :=
        add_le_add (by gcongr) (by gcongr)

private lemma radius_le_of_ball_subset [NeZero n]
    {z x₀ : EuclideanSpace ℝ (Fin n)} {ρ R : ℝ} (hρ : 0 < ρ)
    (hsub : ball z ρ ⊆ ball x₀ R) : ρ ≤ R := by
  by_contra hlt
  push Not at hlt
  let e : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have hR_nn : 0 ≤ R := (dist_nonneg.trans_lt (mem_ball.1 (hsub (mem_ball_self hρ)))).le
  set t : ℝ := (R + ρ) / 2
  have ht0 : 0 < t := by simp only [t]; linarith
  have htρ : t < ρ := by simp only [t]; linarith
  have hRt : R < t := by simp only [t]; linarith
  have hplus : z + t • e ∈ ball x₀ R := hsub <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht0.le, he,
      mul_one]
    exact htρ
  have hminus : z - t • e ∈ ball x₀ R := hsub <| by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg ht0.le, he, mul_one]
    exact htρ
  rw [mem_ball, dist_eq_norm] at hplus hminus
  have h2t : ‖(z + t • e) - (z - t • e)‖ = 2 * t := by
    have heq : (z + t • e) - (z - t • e) = (2 * t) • e := by rw [two_mul, add_smul]; abel
    rw [heq, norm_smul, Real.norm_of_nonneg (by positivity), he, mul_one]
  have htri : ‖(z + t • e) - (z - t • e)‖ < 2 * R := by
    calc ‖(z + t • e) - (z - t • e)‖
        = ‖((z + t • e) - x₀) - ((z - t • e) - x₀)‖ := by abel_nf
      _ ≤ ‖(z + t • e) - x₀‖ + ‖(z - t • e) - x₀‖ := norm_sub_le _ _
      _ < R + R := add_lt_add hplus hminus
      _ = 2 * R := by ring
  linarith

private lemma weightedHolderSeminorm_le_of_quarter {F : Type*} [NormedAddCommGroup F]
    {α β : ℝ} (hα0 : 0 < α) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → F} {B : ℝ≥0∞}
    (hB : ∀ x₀ : EuclideanSpace ℝ (Fin n), ∀ r > 0, ball x₀ r ⊆ Ω →
      ENNReal.ofReal (r ^ β) * holderSeminorm f α (ball x₀ (r / 4)) ≤ B) :
    weightedHolderSeminorm f α β Ω ≤ ENNReal.ofReal (9 * (2 : ℝ) ^ β) * B := by
  refine weightedHolderSeminorm_le_iff.2 fun x₀ r hr hsub => ?_
  rw [holderSeminorm_def]
  simp_rw [ENNReal.mul_iSup]
  refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => ?_
  by_cases hxy : y = x
  · subst hxy; simp
  have hdist_pos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
  have hdist_lt : ‖y - x‖ < r := by
    rw [mem_ball, dist_eq_norm] at hx hy
    calc ‖y - x‖ = ‖(y - x₀) - (x - x₀)‖ := by abel_nf
      _ ≤ ‖y - x₀‖ + ‖x - x₀‖ := norm_sub_le _ _
      _ < r / 2 + r / 2 := add_lt_add hy hx
      _ = r := add_halves r
  let seg : ℕ → EuclideanSpace ℝ (Fin n) := fun i => x + ((i : ℝ) / 9) • (y - x)
  have hseg_mem : ∀ i ≤ 9, seg i ∈ ball x₀ (r / 2) := fun i hi => by
    have hi0 : 0 ≤ (i : ℝ) / 9 := by positivity
    have hi1 : (i : ℝ) / 9 ≤ 1 := by
      have : (i : ℝ) ≤ 9 := by exact_mod_cast hi
      linarith
    have hconv := convex_ball x₀ (r / 2) hx hy (sub_nonneg.2 hi1) hi0 (by ring)
    have heq : (1 - (i : ℝ) / 9) • x + ((i : ℝ) / 9) • y = seg i := by
      simp only [seg, smul_sub, sub_smul, one_smul]; abel
    rwa [heq] at hconv
  have hstep_eq : ∀ i : ℕ, seg (i + 1) - seg i = ((9 : ℝ)⁻¹) • (y - x) := fun i => by
    simp only [seg, Nat.cast_add, Nat.cast_one]
    rw [add_div, add_smul, one_div]; abel
  have htri : ‖f y - f x‖ ≤ ∑ i ∈ Finset.range 9, ‖f (seg (i + 1)) - f (seg i)‖ := by
    have htele := Finset.sum_range_sub (fun i => f (seg i)) 9
    have h0 : seg 0 = x := by simp [seg]
    have h9 : seg 9 = y := by simp [seg]
    rw [h0, h9] at htele
    rw [← htele]
    exact norm_sum_le _ _
  have hstep_bound : ∀ i ∈ Finset.range 9,
      ENNReal.ofReal (r ^ β) *
        ENNReal.ofReal (‖f (seg (i + 1)) - f (seg i)‖ / ‖y - x‖ ^ α) ≤
      ENNReal.ofReal ((2 : ℝ) ^ β) * B := by
    intro i hi
    have hi_le : i ≤ 9 := (Finset.mem_range.1 hi).le
    have hball_sub : ball (seg i) (r / 2) ⊆ Ω := fun z hz => hsub <| by
      rw [mem_ball, dist_eq_norm] at hz ⊢
      have hsi := hseg_mem i hi_le
      rw [mem_ball, dist_eq_norm] at hsi
      calc ‖z - x₀‖ = ‖(z - seg i) + (seg i - x₀)‖ := by abel_nf
        _ ≤ ‖z - seg i‖ + ‖seg i - x₀‖ := norm_add_le _ _
        _ < r / 2 + r / 2 := add_lt_add hz hsi
        _ = r := add_halves r
    have hstep_mem : seg (i + 1) ∈ ball (seg i) ((r / 2) / 4) := by
      rw [mem_ball, dist_eq_norm, hstep_eq i, norm_smul, Real.norm_of_nonneg (by norm_num)]
      nlinarith
    have hB_i := hB (seg i) (r / 2) (half_pos hr) hball_sub
    have hpt := ofReal_norm_sub_div_le_holderSeminorm (u := f) (α := α)
      (mem_ball_self (by positivity : 0 < (r / 2) / 4)) hstep_mem
    have hle_div : ‖f (seg (i + 1)) - f (seg i)‖ / ‖y - x‖ ^ α ≤
        ‖f (seg (i + 1)) - f (seg i)‖ / ‖seg (i + 1) - seg i‖ ^ α := by
      rw [hstep_eq i, norm_smul, Real.norm_of_nonneg (by norm_num),
        Real.mul_rpow (by norm_num) (norm_nonneg _)]
      have h9le : (9 : ℝ)⁻¹ ^ α ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) hα0.le
      have hdenom : 0 < (9 : ℝ)⁻¹ ^ α * ‖y - x‖ ^ α :=
        mul_pos (Real.rpow_pos_of_pos (by norm_num) α) (Real.rpow_pos_of_pos hdist_pos α)
      exact div_le_div_of_nonneg_left (norm_nonneg _) hdenom
        (by nlinarith [Real.rpow_pos_of_pos hdist_pos α])
    have hr_eq : r ^ β = (2 : ℝ) ^ β * (r / 2) ^ β := by
      rw [← Real.mul_rpow (by norm_num) (half_pos hr).le]; congr 1; ring
    calc ENNReal.ofReal (r ^ β) *
            ENNReal.ofReal (‖f (seg (i + 1)) - f (seg i)‖ / ‖y - x‖ ^ α)
        ≤ ENNReal.ofReal (r ^ β) *
            ENNReal.ofReal (‖f (seg (i + 1)) - f (seg i)‖ / ‖seg (i + 1) - seg i‖ ^ α) := by
          gcongr
      _ ≤ ENNReal.ofReal (r ^ β) * holderSeminorm f α (ball (seg i) ((r / 2) / 4)) := by gcongr
      _ = ENNReal.ofReal ((2 : ℝ) ^ β) *
            (ENNReal.ofReal ((r / 2) ^ β) * holderSeminorm f α (ball (seg i) ((r / 2) / 4))) := by
          rw [hr_eq, ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), mul_assoc]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ β) * B := by gcongr
  calc ENNReal.ofReal (r ^ β) * ENNReal.ofReal (‖f y - f x‖ / ‖y - x‖ ^ α)
      ≤ ENNReal.ofReal (r ^ β) *
          ENNReal.ofReal ((∑ i ∈ Finset.range 9, ‖f (seg (i + 1)) - f (seg i)‖) /
            ‖y - x‖ ^ α) := by gcongr
    _ = ∑ i ∈ Finset.range 9, ENNReal.ofReal (r ^ β) *
          ENNReal.ofReal (‖f (seg (i + 1)) - f (seg i)‖ / ‖y - x‖ ^ α) := by
        rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
          Finset.mul_sum]
    _ ≤ ∑ _i ∈ Finset.range 9, ENNReal.ofReal ((2 : ℝ) ^ β) * B := Finset.sum_le_sum hstep_bound
    _ = ENNReal.ofReal (9 * (2 : ℝ) ^ β) * B := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
        congr 1
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg 9), Nat.cast_ofNat]

private noncomputable def basisVec (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i (1 : ℝ)

private noncomputable def basisTuple {k : ℕ} (I : Fin k → Fin n) :
    Fin k → EuclideanSpace ℝ (Fin n) :=
  fun j => basisVec (I j)

private lemma norm_basisVec (i : Fin n) : ‖basisVec i‖ = 1 := by simp [basisVec]

private lemma vec_eq_sum_basisVec (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, (v.ofLp i) • basisVec i := by
  ext j; simp [basisVec, Pi.single_apply]

private lemma abs_multilinear_coord_le_norm {k : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin n)) ℝ)
    (I : Fin k → Fin n) :
    |A (basisTuple I)| ≤ ‖A‖ := by
  simpa [basisTuple, norm_basisVec, Real.norm_eq_abs] using A.le_opNorm (basisTuple I)

private lemma norm_multilinear_le_sum_coords {k : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin n)) ℝ) :
    ‖A‖ ≤ ∑ I : Fin k → Fin n, |A (basisTuple I)| := by
  refine A.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun m => ?_
  have hm : m = fun j => ∑ i ∈ (Finset.univ : Finset (Fin n)), (m j).ofLp i • basisVec i :=
    funext fun j => vec_eq_sum_basisVec (m j)
  have hexpand : A m = ∑ I : Fin k → Fin n,
      (∏ j : Fin k, (m j).ofLp (I j)) * A (basisTuple I) := by
    conv_lhs => rw [hm]
    rw [A.map_sum_finset]
    have hpi : Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset (Fin n))) =
        Finset.univ := by ext I; simp
    rw [hpi]
    refine Finset.sum_congr rfl fun I _ => ?_
    simpa [basisTuple, smul_eq_mul] using
      A.map_smul_univ (fun j => (m j).ofLp (I j)) (basisTuple I)
  rw [hexpand, Real.norm_eq_abs]
  calc |∑ I : Fin k → Fin n, (∏ j : Fin k, (m j).ofLp (I j)) * A (basisTuple I)|
      ≤ ∑ I : Fin k → Fin n, |(∏ j : Fin k, (m j).ofLp (I j)) * A (basisTuple I)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ I : Fin k → Fin n, (∏ j : Fin k, |(m j).ofLp (I j)|) * |A (basisTuple I)| := by
        refine Finset.sum_congr rfl fun I _ => ?_; rw [abs_mul, Finset.abs_prod]
    _ ≤ ∑ I : Fin k → Fin n, (∏ j : Fin k, ‖m j‖) * |A (basisTuple I)| := by
        refine Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) fun j _ => ?_
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (m j) (I j)
    _ = (∑ I : Fin k → Fin n, |A (basisTuple I)|) * ∏ j : Fin k, ‖m j‖ := by
        rw [← Finset.mul_sum, mul_comm]

/-! ### Coordinate Partial Derivatives and Commutation with the Laplacian -/

private noncomputable def partialDeriv (k : ℕ) (I : Fin k → Fin n)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  iteratedFDeriv ℝ k u x (basisTuple I)

private lemma fderiv_apply_const {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → (F →L[ℝ] G)} {x : E} (hf : DifferentiableAt ℝ f x) (v : F) (w : E) :
    fderiv ℝ (fun y => f y v) x w = fderiv ℝ f x w v := by
  have h : HasFDerivAt (fun y => f y v)
      ((ContinuousLinearMap.apply ℝ G v).comp (fderiv ℝ f x)) x :=
    (ContinuousLinearMap.apply ℝ G v).hasFDerivAt.comp x hf.hasFDerivAt
  rw [h.fderiv]
  rfl

private lemma contDiffAt_partialDeriv {k m : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ (k + m : ℕ) u x) (I : Fin k → Fin n) :
    ContDiffAt ℝ m (partialDeriv k I u) x := by
  have h1 : ContDiffAt ℝ m (iteratedFDeriv ℝ k u) x :=
    hu.iteratedFDeriv_right (by norm_cast; omega)
  let ev : ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin n)) ℝ →L[ℝ] ℝ :=
    ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => EuclideanSpace ℝ (Fin n)) ℝ (basisTuple I)
  exact ev.contDiff.contDiffAt.comp x h1

private lemma contDiffOn_partialDeriv {k m : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ (k + m : ℕ) u Ω)
    (I : Fin k → Fin n) :
    ContDiffOn ℝ m (partialDeriv k I u) Ω := fun _ hx =>
  (contDiffAt_partialDeriv (hu.contDiffAt (hΩ.mem_nhds hx)) I).contDiffWithinAt

private lemma fderiv_partialDeriv_apply {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ (k + 1 : ℕ) u x)
    (I : Fin k → Fin n) (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (partialDeriv k I u) x v =
      iteratedFDeriv ℝ (k + 1) u x (Fin.cons v (basisTuple I)) := by
  have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k u) x :=
    hu.differentiableAt_iteratedFDeriv (by norm_cast; omega)
  have hleft := hdiff.iteratedFDeriv_succ_apply_left' (m := Fin.cons v (basisTuple I))
  change fderiv ℝ (fun y => iteratedFDeriv ℝ k u y (basisTuple I)) x v = _
  simpa using hleft.symm

private lemma norm_fderiv_partialDeriv_sub_le {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hux : ContDiffAt ℝ (k + 1 : ℕ) u x)
    (huy : ContDiffAt ℝ (k + 1 : ℕ) u y) (I : Fin k → Fin n) :
    ‖fderiv ℝ (partialDeriv k I u) y - fderiv ℝ (partialDeriv k I u) x‖ ≤
      ‖iteratedFDeriv ℝ (k + 1) u y - iteratedFDeriv ℝ (k + 1) u x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [sub_apply, fderiv_partialDeriv_apply huy I v, fderiv_partialDeriv_apply hux I v]
  let m : Fin (k + 1) → EuclideanSpace ℝ (Fin n) := Fin.cons v (basisTuple I)
  have h := (iteratedFDeriv ℝ (k + 1) u y - iteratedFDeriv ℝ (k + 1) u x).le_opNorm m
  have hprod : ∏ j : Fin (k + 1), ‖m j‖ = ‖v‖ := by
    rw [Fin.prod_univ_succ]; simp [m, basisTuple, norm_basisVec]
  simpa [m, hprod] using h

private lemma norm_fderiv_fderiv_partialDeriv_le {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ (k + 2 : ℕ) u x) (I : Fin k → Fin n) :
    ‖fderiv ℝ (fderiv ℝ (partialDeriv k I u)) x‖ ≤ ‖iteratedFDeriv ℝ (k + 2) u x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun w => ?_
  have hev : (fun y => fderiv ℝ (partialDeriv k I u) y w) =ᶠ[𝓝 x]
      fun y => iteratedFDeriv ℝ (k + 1) u y (Fin.cons w (basisTuple I)) := by
    have hne : ((k + 2 : ℕ) : WithTop ℕ∞) ≠ ↑(⊤ : ℕ∞) := fun h =>
      ENat.natCast_ne_top (k + 2) (Option.some.inj h)
    refine (hu.eventually hne).mono fun y hy => ?_
    exact fderiv_partialDeriv_apply (hy.of_le (by norm_cast; omega)) I w
  have hdiff_f : DifferentiableAt ℝ (fderiv ℝ (partialDeriv k I u)) x :=
    ((contDiffAt_partialDeriv hu I).fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hdiff_k1 : DifferentiableAt ℝ (iteratedFDeriv ℝ (k + 1) u) x :=
    hu.differentiableAt_iteratedFDeriv (by norm_cast; omega)
  let m : Fin (k + 2) → EuclideanSpace ℝ (Fin n) := Fin.cons v (Fin.cons w (basisTuple I))
  have hleft := hdiff_k1.iteratedFDeriv_succ_apply_left' (m := m)
  have heq : fderiv ℝ (fderiv ℝ (partialDeriv k I u)) x v w = iteratedFDeriv ℝ (k + 2) u x m := by
    rw [← fderiv_apply_const hdiff_f w v, hev.fderiv_eq]
    simpa [m] using hleft.symm
  rw [heq]
  have h := (iteratedFDeriv ℝ (k + 2) u x).le_opNorm m
  have hprod : ∏ j : Fin (k + 2), ‖m j‖ = ‖v‖ * ‖w‖ := by
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]; simp [m, basisTuple, norm_basisVec]
  rw [hprod] at h
  calc ‖iteratedFDeriv ℝ (k + 2) u x m‖ ≤ ‖iteratedFDeriv ℝ (k + 2) u x‖ * (‖v‖ * ‖w‖) := h
    _ = ‖iteratedFDeriv ℝ (k + 2) u x‖ * ‖v‖ * ‖w‖ := by ring

private lemma norm_iteratedFDeriv_succ_le_sum_fderiv_partialDeriv {k : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiffAt ℝ (k + 1 : ℕ) u x) :
    ‖iteratedFDeriv ℝ (k + 1) u x‖ ≤
      (n : ℝ) * ∑ I : Fin k → Fin n, ‖fderiv ℝ (partialDeriv k I u) x‖ := by
  have hle := norm_multilinear_le_sum_coords (iteratedFDeriv ℝ (k + 1) u x)
  have hbij : ∑ J : Fin (k + 1) → Fin n, |iteratedFDeriv ℝ (k + 1) u x (basisTuple J)| =
      ∑ p : Fin n × (Fin k → Fin n),
        |iteratedFDeriv ℝ (k + 1) u x (Fin.cons (basisVec p.1) (basisTuple p.2))| := by
    let e : (Fin n × (Fin k → Fin n)) ≃ (Fin (k + 1) → Fin n) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun J => (J 0, Fin.tail J)
        left_inv := fun ⟨_, _⟩ => by simp
        right_inv := fun J => Fin.cons_self_tail J }
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun p _ => ?_
    congr 2; funext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [e, basisTuple]
  rw [hbij, Fintype.sum_prod_type] at hle
  calc ‖iteratedFDeriv ℝ (k + 1) u x‖
      ≤ ∑ i : Fin n, ∑ I : Fin k → Fin n,
          |iteratedFDeriv ℝ (k + 1) u x (Fin.cons (basisVec i) (basisTuple I))| := hle
    _ ≤ ∑ _i : Fin n, ∑ I : Fin k → Fin n, ‖fderiv ℝ (partialDeriv k I u) x‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun I _ => ?_
        rw [← fderiv_partialDeriv_apply hu I (basisVec i)]
        simpa [norm_basisVec, Real.norm_eq_abs] using
          (fderiv ℝ (partialDeriv k I u) x).le_opNorm (basisVec i)
    _ = (n : ℝ) * ∑ I : Fin k → Fin n, ‖fderiv ℝ (partialDeriv k I u) x‖ := by simp

private lemma norm_iteratedFDeriv_succ_eq_fderiv {k : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ (k + 1) u x‖ = ‖fderiv ℝ (iteratedFDeriv ℝ k u) x‖ := by
  rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map]

private lemma laplacian_fderiv_apply {g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hg : ContDiffAt ℝ 3 g x) (v : EuclideanSpace ℝ (Fin n)) :
    Δ (fun y => fderiv ℝ g y v) x = fderiv ℝ (Δ g) x v := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ g) x := hg.fderiv_right (m := 2) (by decide)
  have h2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ g)) x :=
    (h1.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hΔg_fderiv : fderiv ℝ (Δ g) x v =
      TauCeti.traceL (fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x v) := by
    let tr := TauCeti.traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)
    have heq : Δ g = tr ∘ fderiv ℝ (fderiv ℝ g) :=
      funext fun y => TauCeti.laplacian_eq_traceL g y
    rw [heq, (tr.hasFDerivAt.comp x h2.hasFDerivAt).fderiv]
    rfl
  rw [TauCeti.laplacian_eq_traceL, hΔg_fderiv]
  congr 1
  ext u w
  have hnhd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 3 g y := hg.eventually (by simp)
  have hev_v : (fun y => fderiv ℝ (fun z => fderiv ℝ g z v) y w) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (fderiv ℝ g) y w v :=
    hnhd.mono fun y hy =>
      fderiv_apply_const ((hy.fderiv_right (m := 2) (by decide)).differentiableAt (by decide)) v w
  have hev_sym : (fun y => fderiv ℝ (fderiv ℝ g) y w v) =ᶠ[𝓝 x]
      fun y => fderiv ℝ (fderiv ℝ g) y v w :=
    hnhd.mono fun y hy =>
      (hy.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; decide)).eq w v
  have hev_w : ∀ z' : EuclideanSpace ℝ (Fin n),
      (fun y => fderiv ℝ (fun z => fderiv ℝ g z w) y z') =ᶠ[𝓝 x]
      fun y => fderiv ℝ (fderiv ℝ g) y z' w := fun z' =>
    hnhd.mono fun y hy =>
      fderiv_apply_const ((hy.fderiv_right (m := 2) (by decide)).differentiableAt (by decide)) w z'
  have hcd_v : ContDiffAt ℝ 2 (fun y => fderiv ℝ g y v) x :=
    (ContinuousLinearMap.apply ℝ ℝ v).contDiff.contDiffAt.comp x h1
  have hcd_w : ContDiffAt ℝ 2 (fun y => fderiv ℝ g y w) x :=
    (ContinuousLinearMap.apply ℝ ℝ w).contDiff.contDiffAt.comp x h1
  have hdiff_fv : DifferentiableAt ℝ (fderiv ℝ (fun y => fderiv ℝ g y v)) x :=
    (hcd_v.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hdiff_fw : DifferentiableAt ℝ (fderiv ℝ (fun y => fderiv ℝ g y w)) x :=
    (hcd_w.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hsym_w : IsSymmSndFDerivAt ℝ (fun y => fderiv ℝ g y w) x :=
    hcd_w.isSymmSndFDerivAt (by simp)
  have hdiff_ffg_u : DifferentiableAt ℝ (fun y => fderiv ℝ (fderiv ℝ g) y u) x :=
    h2.clm_apply (differentiableAt_const u)
  calc fderiv ℝ (fderiv ℝ (fun y => fderiv ℝ g y v)) x u w
      = fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ g z v) y w) x u :=
        (fderiv_apply_const hdiff_fv w u).symm
    _ = fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ g) y v w) x u := by
        rw [(hev_v.trans hev_sym).fderiv_eq (𝕜 := ℝ)]
    _ = fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ g z w) y v) x u := by
        rw [(hev_w v).symm.fderiv_eq (𝕜 := ℝ)]
    _ = fderiv ℝ (fderiv ℝ (fun z => fderiv ℝ g z w)) x u v := fderiv_apply_const hdiff_fw v u
    _ = fderiv ℝ (fderiv ℝ (fun z => fderiv ℝ g z w)) x v u := hsym_w.eq u v
    _ = fderiv ℝ (fun y => fderiv ℝ (fun z => fderiv ℝ g z w) y u) x v :=
        (fderiv_apply_const hdiff_fw u v).symm
    _ = fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ g) y u w) x v := by
        rw [(hev_w u).fderiv_eq (𝕜 := ℝ)]
    _ = fderiv ℝ (fun y => fderiv ℝ (fderiv ℝ g) y u) x v w := fderiv_apply_const hdiff_ffg_u w v
    _ = fderiv ℝ (fderiv ℝ (fderiv ℝ g)) x v u w := by rw [fderiv_apply_const h2 u v]

private lemma contDiffAt_laplacian {k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffAt ℝ (k + 2 : ℕ) u x) :
    ContDiffAt ℝ k (Δ u) x := by
  have heq : Δ u = fun y => TauCeti.traceL (fderiv ℝ (fderiv ℝ u) y) :=
    funext fun y => TauCeti.laplacian_eq_traceL u y
  rw [heq]
  have h1 : ContDiffAt ℝ (k + 1 : ℕ) (fderiv ℝ u) x :=
    hu.fderiv_right (m := (k + 1 : ℕ)) (by norm_cast)
  have h2 : ContDiffAt ℝ k (fderiv ℝ (fderiv ℝ u)) x :=
    h1.fderiv_right (m := k) (by norm_cast)
  exact (TauCeti.traceL (E := EuclideanSpace ℝ (Fin n)) (F := ℝ)).contDiff.contDiffAt.comp x h2

private lemma laplacian_eq_of_eventuallyEq {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hfg : f =ᶠ[𝓝 x] g) :
    Δ f x = Δ g x := by
  rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL]
  congr 1; exact hfg.fderiv.fderiv_eq

private lemma laplacian_partialDeriv :
    ∀ (k : ℕ) (I : Fin k → Fin n) {Ω : Set (EuclideanSpace ℝ (Fin n))} (_hΩ : IsOpen Ω)
      {u : EuclideanSpace ℝ (Fin n) → ℝ} (_hu : ContDiffOn ℝ (k + 2 : ℕ) u Ω)
      {x : EuclideanSpace ℝ (Fin n)} (_hx : x ∈ Ω),
      Δ (partialDeriv k I u) x = partialDeriv k I (Δ u) x
  | 0, I, _, _, u, _, x, _ => by
      have heq : partialDeriv 0 I u = u :=
        funext fun y => by simp [partialDeriv, iteratedFDeriv_zero_apply]
      rw [heq]; simp [partialDeriv, iteratedFDeriv_zero_apply]
  | k + 1, I, Ω, hΩ, u, hu, x, hx => by
      set v : EuclideanSpace ℝ (Fin n) := basisVec (I 0)
      set I' : Fin k → Fin n := Fin.tail I
      have hu_k2 : ContDiffOn ℝ (k + 2 : ℕ) u Ω := hu.of_le (by norm_cast; omega)
      have hcons : Fin.cons v (basisTuple I') = basisTuple I := by
        funext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [v, I', basisTuple, Fin.tail]
      have hpd_eq : partialDeriv (k + 1) I u =ᶠ[𝓝 x]
          fun y => fderiv ℝ (partialDeriv k I' u) y v :=
        Filter.mem_of_superset (hΩ.mem_nhds hx) fun y hy => by
          have huy : ContDiffAt ℝ (k + 1 : ℕ) u y :=
            (hu.contDiffAt (hΩ.mem_nhds hy)).of_le (by norm_cast; omega)
          have h := fderiv_partialDeriv_apply huy I' v
          rw [hcons] at h; exact h.symm
      have hcd3 : ContDiffAt ℝ 3 (partialDeriv k I' u) x :=
        contDiffAt_partialDeriv (by simpa [Nat.add_assoc] using hu.contDiffAt (hΩ.mem_nhds hx)) I'
      have hih_ev : Δ (partialDeriv k I' u) =ᶠ[𝓝 x] partialDeriv k I' (Δ u) :=
        Filter.mem_of_superset (hΩ.mem_nhds hx) fun y hy =>
          laplacian_partialDeriv k I' hΩ hu_k2 hy
      have hΔu_cd : ContDiffAt ℝ (k + 1 : ℕ) (Δ u) x :=
        contDiffAt_laplacian (by simpa [Nat.add_assoc] using hu.contDiffAt (hΩ.mem_nhds hx))
      calc Δ (partialDeriv (k + 1) I u) x
          = Δ (fun y => fderiv ℝ (partialDeriv k I' u) y v) x :=
            laplacian_eq_of_eventuallyEq hpd_eq
        _ = fderiv ℝ (Δ (partialDeriv k I' u)) x v := laplacian_fderiv_apply hcd3 v
        _ = fderiv ℝ (partialDeriv k I' (Δ u)) x v := by rw [hih_ev.fderiv_eq]
        _ = iteratedFDeriv ℝ (k + 1) (Δ u) x (Fin.cons v (basisTuple I')) :=
            fderiv_partialDeriv_apply hΔu_cd I' v
        _ = partialDeriv (k + 1) I (Δ u) x := by rw [hcons]; rfl

/-! ### Weighted Sup-Norm and Unified Iterated Rolle Interpolation -/

private noncomputable def weightedSupNorm (u : EuclideanSpace ℝ (Fin n) → ℝ) (m : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  ⨆ (x₀ : EuclideanSpace ℝ (Fin n)) (r : ℝ) (_ : 0 < r) (_ : ball x₀ r ⊆ U),
    ENNReal.ofReal (r ^ m) * ⨆ x ∈ ball x₀ (r / 2), ENNReal.ofReal ‖iteratedFDeriv ℝ m u x‖

private lemma ball_point_le_weightedSupNorm {u : EuclideanSpace ℝ (Fin n) → ℝ} {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {x₀ x : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hr : 0 < r) (hsub : ball x₀ r ⊆ U) (hx : x ∈ ball x₀ (r / 2)) :
    ENNReal.ofReal (r ^ m) * ENNReal.ofReal ‖iteratedFDeriv ℝ m u x‖ ≤
      weightedSupNorm u m U := by
  have h1 : ENNReal.ofReal ‖iteratedFDeriv ℝ m u x‖ ≤
      ⨆ y ∈ ball x₀ (r / 2), ENNReal.ofReal ‖iteratedFDeriv ℝ m u y‖ :=
    le_iSup₂_of_le x hx le_rfl
  calc ENNReal.ofReal (r ^ m) * ENNReal.ofReal ‖iteratedFDeriv ℝ m u x‖
      ≤ ENNReal.ofReal (r ^ m) *
          ⨆ y ∈ ball x₀ (r / 2), ENNReal.ofReal ‖iteratedFDeriv ℝ m u y‖ := by gcongr
    _ ≤ weightedSupNorm u m U :=
        le_iSup_of_le x₀ (le_iSup_of_le r (le_iSup_of_le hr (le_iSup_of_le hsub le_rfl)))

private lemma ball_half_subset_of_mem {x₀ x₁ : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hx₁ : x₁ ∈ ball x₀ (r / 2)) : ball x₁ (r / 2) ⊆ ball x₀ r := by
  intro z hz
  rw [mem_ball, dist_eq_norm] at hx₁ hz ⊢
  calc ‖z - x₀‖ = ‖(z - x₁) + (x₁ - x₀)‖ := by abel_nf
    _ ≤ ‖z - x₁‖ + ‖x₁ - x₀‖ := norm_add_le _ _
    _ < r / 2 + r / 2 := add_lt_add hz hx₁
    _ = r := add_halves r

private lemma mvt_ennreal_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : EuclideanSpace ℝ (Fin n) → F} {x₁ x₂ : EuclideanSpace ℝ (Fin n)} {s : ℝ}
    (hs : 0 < s) (hx₂ : x₂ ∈ ball x₁ s)
    (hdiff : ∀ z ∈ ball x₁ s, DifferentiableAt ℝ f z)
    {M : ℝ≥0∞} (hM : ∀ z ∈ ball x₁ s, ENNReal.ofReal ‖fderiv ℝ f z‖ ≤ M) :
    ENNReal.ofReal ‖f x₁ - f x₂‖ ≤ ENNReal.ofReal s * M := by
  by_cases hM_top : M = ⊤
  · rw [hM_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 hs).ne']; exact le_top
  have hbound : ∀ z ∈ ball x₁ s, ‖fderiv ℝ f z‖ ≤ M.toReal := fun z hz => by
    have h1 := ENNReal.toReal_mono hM_top (hM z hz)
    rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at h1
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le hdiff hbound (convex_ball x₁ s)
    hx₂ (mem_ball_self hs)
  rw [mem_ball, dist_eq_norm] at hx₂
  have hdist : ‖x₁ - x₂‖ < s := by rwa [norm_sub_rev]
  have hle : ‖f x₁ - f x₂‖ ≤ s * M.toReal :=
    hmvt.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hdist.le ENNReal.toReal_nonneg)
  calc ENNReal.ofReal ‖f x₁ - f x₂‖
      ≤ ENNReal.ofReal (s * M.toReal) := ENNReal.ofReal_le_ofReal hle
    _ = ENNReal.ofReal s * ENNReal.ofReal M.toReal := ENNReal.ofReal_mul hs.le
    _ = ENNReal.ofReal s * M := by rw [ENNReal.ofReal_toReal hM_top]

/-- Unified one-step interpolation for `W_{m+1}` from a bound `A` on `r^m osc(∂^m_I u)` and a
bound `B` on `r^{m+1} ‖∇(∂^m_I u)(x₁) - ∇(∂^m_I u)(x₂)‖` for `x₂ ∈ B_{δ r}(x₁)`. -/
private lemma weightedSupNorm_succ_le_of_rolle_and_diff {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ (m + 2 : ℕ) u U)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) {A B : ℝ≥0∞}
    (hosc : ∀ (x₀ x₁ : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      0 < r → ball x₀ r ⊆ U → x₁ ∈ ball x₀ (r / 2) → ∀ I : Fin m → Fin n,
        ENNReal.ofReal (r ^ m) * osc (partialDeriv m I u) (closedBall x₁ (δ * r)) ≤ A)
    (hdiff_est : ∀ (x₀ x₁ x₂ : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      0 < r → ball x₀ r ⊆ U → x₁ ∈ ball x₀ (r / 2) → x₂ ∈ ball x₁ (δ * r) →
      ∀ I : Fin m → Fin n,
        ENNReal.ofReal (r ^ (m + 1)) *
          ENNReal.ofReal ‖fderiv ℝ (partialDeriv m I u) x₁ -
            fderiv ℝ (partialDeriv m I u) x₂‖ ≤ B) :
    weightedSupNorm u (m + 1) U ≤
      ENNReal.ofReal ((n : ℝ) ^ (m + 1) * (2 / δ)) * A +
        ENNReal.ofReal ((n : ℝ) ^ (m + 1)) * B := by
  refine iSup_le fun x₀ => iSup_le fun r => iSup_le fun hr => iSup_le fun hsub => ?_
  simp_rw [ENNReal.mul_iSup]
  refine iSup_le fun x₁ => iSup_le fun hx₁ => ?_
  have hball_half : ball x₁ (r / 2) ⊆ U := (ball_half_subset_of_mem hx₁).trans hsub
  have hcb_sub : closedBall x₁ (δ * r) ⊆ ball x₁ (r / 4) := closedBall_subset_ball (by nlinarith)
  have hq_sub : ball x₁ (r / 4) ⊆ U := (ball_subset_ball (by linarith)).trans hball_half
  have hx₁U : x₁ ∈ U := hsub (ball_subset_ball (by linarith) hx₁)
  have hI_bound : ∀ I : Fin m → Fin n,
      ENNReal.ofReal (r ^ (m + 1)) * ENNReal.ofReal ‖fderiv ℝ (partialDeriv m I u) x₁‖ ≤
        ENNReal.ofReal (2 / δ) * A + B := fun I => by
    have hv_cd : ContDiffOn ℝ 2 (partialDeriv m I u) U := contDiffOn_partialDeriv hU hu I
    obtain ⟨x₂, hx₂, hrolle⟩ := paraboloid_rolle_interpolation (mul_pos hδ0 hr)
      (hv_cd.continuousOn.mono (hcb_sub.trans hq_sub))
      ((hv_cd.differentiableOn (by decide)).mono
        ((ball_subset_closedBall.trans hcb_sub).trans hq_sub))
    have htri : ENNReal.ofReal ‖fderiv ℝ (partialDeriv m I u) x₁‖ ≤
        ENNReal.ofReal ‖fderiv ℝ (partialDeriv m I u) x₂‖ +
          ENNReal.ofReal ‖fderiv ℝ (partialDeriv m I u) x₁ -
            fderiv ℝ (partialDeriv m I u) x₂‖ := by
      rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h : ‖fderiv ℝ (partialDeriv m I u) x₁‖ =
          ‖fderiv ℝ (partialDeriv m I u) x₂ +
            (fderiv ℝ (partialDeriv m I u) x₁ - fderiv ℝ (partialDeriv m I u) x₂)‖ := by abel_nf
      rw [h]; exact norm_add_le _ _
    have hterm1 : ENNReal.ofReal (r ^ (m + 1)) * ENNReal.ofReal ‖fderiv ℝ (partialDeriv m I u) x₂‖ ≤
        ENNReal.ofReal (2 / δ) * A := by
      calc ENNReal.ofReal (r ^ (m + 1)) * ENNReal.ofReal ‖fderiv ℝ (partialDeriv m I u) x₂‖
          ≤ ENNReal.ofReal (r ^ (m + 1)) *
              (ENNReal.ofReal (2 / (δ * r)) *
                osc (partialDeriv m I u) (closedBall x₁ (δ * r))) := by gcongr
        _ = ENNReal.ofReal (2 / δ) *
              (ENNReal.ofReal (r ^ m) * osc (partialDeriv m I u) (closedBall x₁ (δ * r))) := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le _),
              ← ENNReal.ofReal_mul (by positivity)]
            congr 2; rw [pow_succ]; field_simp [hr.ne', hδ0.ne']
        _ ≤ ENNReal.ofReal (2 / δ) * A := by gcongr; exact hosc x₀ x₁ r hr hsub hx₁ I
    calc ENNReal.ofReal (r ^ (m + 1)) * ENNReal.ofReal ‖fderiv ℝ (partialDeriv m I u) x₁‖
        ≤ ENNReal.ofReal (r ^ (m + 1)) *
            (ENNReal.ofReal ‖fderiv ℝ (partialDeriv m I u) x₂‖ +
              ENNReal.ofReal ‖fderiv ℝ (partialDeriv m I u) x₁ -
                fderiv ℝ (partialDeriv m I u) x₂‖) := by gcongr
      _ = ENNReal.ofReal (r ^ (m + 1)) * ENNReal.ofReal ‖fderiv ℝ (partialDeriv m I u) x₂‖ +
            ENNReal.ofReal (r ^ (m + 1)) *
              ENNReal.ofReal ‖fderiv ℝ (partialDeriv m I u) x₁ -
                fderiv ℝ (partialDeriv m I u) x₂‖ := mul_add _ _ _
      _ ≤ ENNReal.ofReal (2 / δ) * A + B :=
          add_le_add hterm1 (hdiff_est x₀ x₁ x₂ r hr hsub hx₁ hx₂ I)
  have hsum_bound := norm_iteratedFDeriv_succ_le_sum_fderiv_partialDeriv (k := m)
    ((hu.contDiffAt (hU.mem_nhds hx₁U)).of_le (by norm_cast; omega))
  calc ENNReal.ofReal (r ^ (m + 1)) * ENNReal.ofReal ‖iteratedFDeriv ℝ (m + 1) u x₁‖
      ≤ ENNReal.ofReal (r ^ (m + 1)) *
          ENNReal.ofReal ((n : ℝ) * ∑ I : Fin m → Fin n, ‖fderiv ℝ (partialDeriv m I u) x₁‖) := by
        gcongr
    _ = ENNReal.ofReal (n : ℝ) *
          ∑ I : Fin m → Fin n,
            ENNReal.ofReal (r ^ (m + 1)) * ENNReal.ofReal ‖fderiv ℝ (partialDeriv m I u) x₁‖ := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg n),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), mul_left_comm, Finset.mul_sum]
    _ ≤ ENNReal.ofReal (n : ℝ) *
          ∑ _I : Fin m → Fin n, (ENNReal.ofReal (2 / δ) * A + B) := by
        gcongr with I _; exact hI_bound I
    _ = ENNReal.ofReal ((n : ℝ) ^ (m + 1) * (2 / δ)) * A +
          ENNReal.ofReal ((n : ℝ) ^ (m + 1)) * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg n), mul_add, ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 3 <;> (push_cast; ring)

private lemma osc_partialDeriv_le_weightedSupNorm {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ x₁ : EuclideanSpace ℝ (Fin n)} {r δ : ℝ} (hr : 0 < r) (hδ1 : δ < 1 / 4)
    (hsub : ball x₀ r ⊆ U) (hx₁ : x₁ ∈ ball x₀ (r / 2)) (I : Fin m → Fin n) :
    ENNReal.ofReal (r ^ m) * osc (partialDeriv m I u) (closedBall x₁ (δ * r)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * weightedSupNorm u m U := by
  have hball_half : ball x₁ (r / 2) ⊆ U := (ball_half_subset_of_mem hx₁).trans hsub
  have hcb_sub : closedBall x₁ (δ * r) ⊆ ball x₁ ((r / 2) / 2) :=
    closedBall_subset_ball (by nlinarith)
  rw [osc_def]
  simp_rw [ENNReal.mul_iSup]
  refine iSup_le fun a => iSup_le fun ha => iSup_le fun b => iSup_le fun hb => ?_
  have hba : |partialDeriv m I u b - partialDeriv m I u a| ≤
      ‖iteratedFDeriv ℝ m u b‖ + ‖iteratedFDeriv ℝ m u a‖ :=
    (abs_sub _ _).trans (add_le_add (abs_multilinear_coord_le_norm _ I)
      (abs_multilinear_coord_le_norm _ I))
  have hpt : ∀ z ∈ closedBall x₁ (δ * r),
      ENNReal.ofReal (r ^ m) * ENNReal.ofReal ‖iteratedFDeriv ℝ m u z‖ ≤
        ENNReal.ofReal ((2 : ℝ) ^ m) * weightedSupNorm u m U := fun z hz => by
    have hp := ball_point_le_weightedSupNorm (u := u) (m := m) (half_pos hr) hball_half (hcb_sub hz)
    have hrm : r ^ m = (2 : ℝ) ^ m * (r / 2) ^ m := by rw [← mul_pow]; congr 1; ring
    calc ENNReal.ofReal (r ^ m) * ENNReal.ofReal ‖iteratedFDeriv ℝ m u z‖
        = ENNReal.ofReal ((2 : ℝ) ^ m) *
            (ENNReal.ofReal ((r / 2) ^ m) * ENNReal.ofReal ‖iteratedFDeriv ℝ m u z‖) := by
          rw [hrm, ENNReal.ofReal_mul (pow_nonneg zero_le_two _), mul_assoc]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ m) * weightedSupNorm u m U := by gcongr
  calc ENNReal.ofReal (r ^ m) * ENNReal.ofReal |partialDeriv m I u b - partialDeriv m I u a|
      ≤ ENNReal.ofReal (r ^ m) *
          (ENNReal.ofReal ‖iteratedFDeriv ℝ m u b‖ + ENNReal.ofReal ‖iteratedFDeriv ℝ m u a‖) := by
        rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]; gcongr
    _ = ENNReal.ofReal (r ^ m) * ENNReal.ofReal ‖iteratedFDeriv ℝ m u b‖ +
          ENNReal.ofReal (r ^ m) * ENNReal.ofReal ‖iteratedFDeriv ℝ m u a‖ := mul_add _ _ _
    _ ≤ ENNReal.ofReal ((2 : ℝ) ^ m) * weightedSupNorm u m U +
          ENNReal.ofReal ((2 : ℝ) ^ m) * weightedSupNorm u m U := add_le_add (hpt b hb) (hpt a ha)
    _ = ENNReal.ofReal ((2 : ℝ) ^ (m + 1)) * weightedSupNorm u m U := by
        rw [← two_mul, ← mul_assoc, pow_succ', ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

private lemma diff_partialDeriv_le_weightedSupNorm {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ (m + 2 : ℕ) u U)
    {x₀ x₁ x₂ : EuclideanSpace ℝ (Fin n)} {r δ : ℝ} (hr : 0 < r) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hsub : ball x₀ r ⊆ U) (hx₁ : x₁ ∈ ball x₀ (r / 2)) (hx₂ : x₂ ∈ ball x₁ (δ * r))
    (I : Fin m → Fin n) :
    ENNReal.ofReal (r ^ (m + 1)) *
        ENNReal.ofReal ‖fderiv ℝ (partialDeriv m I u) x₁ - fderiv ℝ (partialDeriv m I u) x₂‖ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (m + 2) * δ) * weightedSupNorm u (m + 2) U := by
  have hball_half : ball x₁ (r / 2) ⊆ U := (ball_half_subset_of_mem hx₁).trans hsub
  have hcb_sub : closedBall x₁ (δ * r) ⊆ ball x₁ ((r / 2) / 2) :=
    closedBall_subset_ball (by nlinarith)
  have hq_sub : ball x₁ ((r / 2) / 2) ⊆ U := (ball_subset_ball (by linarith)).trans hball_half
  have hv_cd : ContDiffOn ℝ 2 (partialDeriv m I u) U := contDiffOn_partialDeriv hU hu I
  have hdiff_fv : ∀ z ∈ ball x₁ (δ * r), DifferentiableAt ℝ (fderiv ℝ (partialDeriv m I u)) z :=
    fun z hz => by
      have hzU : z ∈ U := hq_sub (hcb_sub (ball_subset_closedBall hz))
      have hcd := (hv_cd.contDiffAt (hU.mem_nhds hzU)).fderiv_right (m := 1) (by decide)
      exact hcd.differentiableAt one_ne_zero
  have hM_fv : ∀ z ∈ ball x₁ (δ * r),
      ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (partialDeriv m I u)) z‖ ≤
        ENNReal.ofReal (((r / 2) ^ (m + 2))⁻¹) * weightedSupNorm u (m + 2) U := fun z hz => by
    have hz_q : z ∈ ball x₁ ((r / 2) / 2) := hcb_sub (ball_subset_closedBall hz)
    have hle2 := norm_fderiv_fderiv_partialDeriv_le (hu.contDiffAt (hU.mem_nhds (hq_sub hz_q))) I
    have hp2 := ball_point_le_weightedSupNorm (u := u) (m := m + 2) (half_pos hr) hball_half hz_q
    have hrm2 : 0 < (r / 2) ^ (m + 2) := pow_pos (half_pos hr) (m + 2)
    calc ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (partialDeriv m I u)) z‖
        ≤ ENNReal.ofReal ‖iteratedFDeriv ℝ (m + 2) u z‖ := ENNReal.ofReal_le_ofReal hle2
      _ = ENNReal.ofReal (((r / 2) ^ (m + 2))⁻¹) *
            (ENNReal.ofReal ((r / 2) ^ (m + 2)) *
              ENNReal.ofReal ‖iteratedFDeriv ℝ (m + 2) u z‖) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hrm2.le),
            inv_mul_cancel₀ hrm2.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (((r / 2) ^ (m + 2))⁻¹) * weightedSupNorm u (m + 2) U := by gcongr
  have hmvt := mvt_ennreal_bound (mul_pos hδ0 hr) hx₂ hdiff_fv hM_fv
  calc ENNReal.ofReal (r ^ (m + 1)) *
          ENNReal.ofReal ‖fderiv ℝ (partialDeriv m I u) x₁ - fderiv ℝ (partialDeriv m I u) x₂‖
      ≤ ENNReal.ofReal (r ^ (m + 1)) *
          (ENNReal.ofReal (δ * r) *
            (ENNReal.ofReal (((r / 2) ^ (m + 2))⁻¹) * weightedSupNorm u (m + 2) U)) := by gcongr
    _ = ENNReal.ofReal (r ^ (m + 1) * (δ * r) * ((r / 2) ^ (m + 2))⁻¹) *
          weightedSupNorm u (m + 2) U := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le _),
          ← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal ((2 : ℝ) ^ (m + 2) * δ) * weightedSupNorm u (m + 2) U := by
        congr 2; rw [div_pow, inv_div]
        have hrp : r ^ (m + 2) ≠ 0 := (pow_pos hr (m + 2)).ne'
        field_simp [hrp]; ring

private lemma diff_partialDeriv_le_weightedHolderSeminorm {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiffOn ℝ (m + 2 : ℕ) u U)
    {x₀ x₁ x₂ : EuclideanSpace ℝ (Fin n)} {r α δ : ℝ} (hr : 0 < r) (hα0 : 0 < α)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (hsub : ball x₀ r ⊆ U) (hx₁ : x₁ ∈ ball x₀ (r / 2)) (hx₂ : x₂ ∈ ball x₁ (δ * r))
    (I : Fin m → Fin n) :
    ENNReal.ofReal (r ^ (m + 1)) *
        ENNReal.ofReal ‖fderiv ℝ (partialDeriv m I u) x₁ - fderiv ℝ (partialDeriv m I u) x₂‖ ≤
      ENNReal.ofReal ((2 : ℝ) ^ (((m + 1 : ℕ) : ℝ) + α) * δ ^ α) *
        weightedHolderSeminorm (iteratedFDeriv ℝ (m + 1) u) α (((m + 1 : ℕ) : ℝ) + α) U := by
  by_cases h12 : x₁ = x₂
  · subst h12; simp
  set β : ℝ := ((m + 1 : ℕ) : ℝ) + α
  have hball_half : ball x₁ (r / 2) ⊆ U := (ball_half_subset_of_mem hx₁).trans hsub
  have hcb_sub : closedBall x₁ (δ * r) ⊆ ball x₁ ((r / 2) / 2) :=
    closedBall_subset_ball (by nlinarith)
  have hq_sub : ball x₁ ((r / 2) / 2) ⊆ U := (ball_subset_ball (by linarith)).trans hball_half
  have hdist_pos : 0 < ‖x₁ - x₂‖ := norm_pos_iff.2 (sub_ne_zero.2 h12)
  have hdist_lt : ‖x₁ - x₂‖ < δ * r := by
    rw [mem_ball, dist_eq_norm, norm_sub_rev] at hx₂; exact hx₂
  have hx₁_q : x₁ ∈ ball x₁ ((r / 2) / 2) := mem_ball_self (by positivity)
  have hx₂_q : x₂ ∈ ball x₁ ((r / 2) / 2) := hcb_sub (ball_subset_closedBall hx₂)
  have hpt := ofReal_norm_sub_div_le_holderSeminorm
    (u := iteratedFDeriv ℝ (m + 1) u) (α := α) hx₂_q hx₁_q
  have hS := ball_le_weightedHolderSeminorm
    (u := iteratedFDeriv ℝ (m + 1) u) (α := α) (β := β) (half_pos hr) hball_half
  have hnorm_sub := norm_fderiv_partialDeriv_sub_le
    ((hu.contDiffAt (hU.mem_nhds (hq_sub hx₂_q))).of_le (by norm_cast; omega))
    ((hu.contDiffAt (hU.mem_nhds (hq_sub hx₁_q))).of_le (by norm_cast; omega)) I
  have hpow_le : ‖x₁ - x₂‖ ^ α ≤ (δ * r) ^ α :=
    Real.rpow_le_rpow (norm_nonneg _) hdist_lt.le hα0.le
  have hr2_pos : 0 < (r / 2) ^ β := Real.rpow_pos_of_pos (half_pos hr) _
  have hdiff_h : ENNReal.ofReal ‖fderiv ℝ (partialDeriv m I u) x₁ -
        fderiv ℝ (partialDeriv m I u) x₂‖ ≤
      ENNReal.ofReal ((δ * r) ^ α * ((r / 2) ^ β)⁻¹) *
        weightedHolderSeminorm (iteratedFDeriv ℝ (m + 1) u) α β U := by
    calc ENNReal.ofReal ‖fderiv ℝ (partialDeriv m I u) x₁ - fderiv ℝ (partialDeriv m I u) x₂‖
        ≤ ENNReal.ofReal ‖iteratedFDeriv ℝ (m + 1) u x₁ - iteratedFDeriv ℝ (m + 1) u x₂‖ :=
          ENNReal.ofReal_le_ofReal hnorm_sub
      _ = ENNReal.ofReal (‖x₁ - x₂‖ ^ α) *
            ENNReal.ofReal (‖iteratedFDeriv ℝ (m + 1) u x₁ - iteratedFDeriv ℝ (m + 1) u x₂‖ /
              ‖x₁ - x₂‖ ^ α) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),
            mul_div_cancel₀ _ (Real.rpow_pos_of_pos hdist_pos α).ne']
      _ ≤ ENNReal.ofReal ((δ * r) ^ α) *
            holderSeminorm (iteratedFDeriv ℝ (m + 1) u) α (ball x₁ ((r / 2) / 2)) := by gcongr
      _ = ENNReal.ofReal ((δ * r) ^ α * ((r / 2) ^ β)⁻¹) *
            (ENNReal.ofReal ((r / 2) ^ β) *
              holderSeminorm (iteratedFDeriv ℝ (m + 1) u) α (ball x₁ ((r / 2) / 2))) := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg (mul_pos hδ0 hr).le _), mul_assoc,
            ← mul_assoc (ENNReal.ofReal (((r / 2) ^ β)⁻¹)),
            ← ENNReal.ofReal_mul (inv_nonneg.2 hr2_pos.le), inv_mul_cancel₀ hr2_pos.ne',
            ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal ((δ * r) ^ α * ((r / 2) ^ β)⁻¹) *
            weightedHolderSeminorm (iteratedFDeriv ℝ (m + 1) u) α β U := by gcongr
  calc ENNReal.ofReal (r ^ (m + 1)) *
          ENNReal.ofReal ‖fderiv ℝ (partialDeriv m I u) x₁ - fderiv ℝ (partialDeriv m I u) x₂‖
      ≤ ENNReal.ofReal (r ^ (m + 1)) *
          (ENNReal.ofReal ((δ * r) ^ α * ((r / 2) ^ β)⁻¹) *
            weightedHolderSeminorm (iteratedFDeriv ℝ (m + 1) u) α β U) := by gcongr
    _ = ENNReal.ofReal (r ^ (m + 1) * ((δ * r) ^ α * ((r / 2) ^ β)⁻¹)) *
          weightedHolderSeminorm (iteratedFDeriv ℝ (m + 1) u) α β U := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
    _ = ENNReal.ofReal ((2 : ℝ) ^ β * δ ^ α) *
          weightedHolderSeminorm (iteratedFDeriv ℝ (m + 1) u) α β U := by
        congr 2
        rw [Real.mul_rpow hδ0.le hr.le, Real.div_rpow hr.le zero_le_two, inv_div]
        have hrβ : r ^ β = r ^ (m + 1) * r ^ α := by
          simp only [β]; rw [Real.rpow_add hr, Real.rpow_natCast]
        rw [hrβ]
        field_simp [(pow_pos hr (m + 1)).ne', (Real.rpow_pos_of_pos hr α).ne']

private lemma osc_partialDeriv_zero_le {U : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ x₁ : EuclideanSpace ℝ (Fin n)} {r δ : ℝ}
    (hr : 0 < r) (hδ1 : δ < 1 / 4) (hsub : ball x₀ r ⊆ U) (hx₁ : x₁ ∈ ball x₀ (r / 2))
    (I : Fin 0 → Fin n) :
    ENNReal.ofReal (r ^ 0) * osc (partialDeriv 0 I u) (closedBall x₁ (δ * r)) ≤ osc u U := by
  have heq : partialDeriv 0 I u = u :=
    funext fun y => by simp [partialDeriv, iteratedFDeriv_zero_apply]
  rw [pow_zero, ENNReal.ofReal_one, one_mul, heq]
  exact osc_mono u ((closedBall_subset_ball (ε₂ := r / 2) (by nlinarith)).trans
    ((ball_half_subset_of_mem hx₁).trans hsub))

/-- Iterated weighted sup-norm interpolation: for every `m = j + 1 ≥ 1` and `ε > 0`,
`W_m ≤ C * osc + ε * W_{m+1}` whenever `W_1, ..., W_m < ⊤`. -/
private lemma weightedSupNorm_le_osc_add_succ [NeZero n] :
    ∀ (j : ℕ) {ε : ℝ}, 0 < ε →
      ∃ C : ℝ, 1 ≤ C ∧
        ∀ (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U →
        ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ (j + 2 : ℕ) u U →
        (∀ l : ℕ, 1 ≤ l → l ≤ j + 1 → weightedSupNorm u l U < ⊤) →
          weightedSupNorm u (j + 1) U ≤
            ENNReal.ofReal C * osc u U + ENNReal.ofReal ε * weightedSupNorm u (j + 2) U
  | 0, ε, hε => by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
      set K : ℝ := (n : ℝ) * 4
      have hK_pos : 0 < K := by positivity
      set δ : ℝ := min (1 / 8 : ℝ) (ε / K)
      have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
      have hδ1 : δ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have hKδ : K * δ ≤ ε := (le_div_iff₀' hK_pos).1 (min_le_right _ _)
      refine ⟨max 1 ((n : ℝ) * (2 / δ)), le_max_left _ _, fun U hU u hu _ => ?_⟩
      have h1 := weightedSupNorm_succ_le_of_rolle_and_diff (m := 0) hU hu hδ0 hδ1
        (fun _ _ _ hr hsub hx₁ I => osc_partialDeriv_zero_le hr hδ1 hsub hx₁ I)
        (fun _ _ _ _ hr hsub hx₁ hx₂ I =>
          diff_partialDeriv_le_weightedSupNorm hU hu hr hδ0 hδ1 hsub hx₁ hx₂ I)
      rw [pow_one, ← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
        show (n : ℝ) * ((2 : ℝ) ^ (0 + 2) * δ) = K * δ by simp only [K]; norm_num; ring] at h1
      exact h1.trans (add_le_add (by gcongr; exact le_max_right _ _) (by gcongr))
  | j + 1, ε, hε => by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
      set K : ℝ := (n : ℝ) ^ (j + 2) * (2 : ℝ) ^ (j + 3)
      have hK_pos : 0 < K := by positivity
      set δ : ℝ := min (1 / 8 : ℝ) (ε / (2 * K))
      have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
      have hδ1 : δ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have h2Kδ : 2 * (K * δ) ≤ ε := by
        have h2 : δ * (2 * K) ≤ ε :=
          (le_div_iff₀ (by positivity : 0 < 2 * K)).1 (min_le_right _ _)
        linarith
      set η : ℝ := δ / (2 * K)
      obtain ⟨C₀, _, hih⟩ := weightedSupNorm_le_osc_add_succ j (by positivity : 0 < η)
      set C : ℝ := max 1 (2 * ((K / δ) * C₀))
      refine ⟨C, le_max_left _ _, fun U hU u hu hfin => ?_⟩
      have hstep0 := weightedSupNorm_succ_le_of_rolle_and_diff (m := j + 1) hU hu hδ0 hδ1
        (fun _ _ _ hr hsub hx₁ I => osc_partialDeriv_le_weightedSupNorm hr hδ1 hsub hx₁ I)
        (fun _ _ _ _ hr hsub hx₁ hx₂ I =>
          diff_partialDeriv_le_weightedSupNorm hU hu hr hδ0 hδ1 hsub hx₁ hx₂ I)
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        show (n : ℝ) ^ (j + 1 + 1) * (2 / δ) * (2 : ℝ) ^ (j + 1 + 1) = K / δ by simp only [K]; ring,
        show (n : ℝ) ^ (j + 1 + 1) * ((2 : ℝ) ^ (j + 1 + 2) * δ) = K * δ by simp only [K]; ring]
        at hstep0
      exact ennreal_absorb_step (hfin (j + 2) (by omega) le_rfl).ne (by positivity) (by positivity)
        (by simp only [η]; field_simp [hδ0.ne', hK_pos.ne']) (le_max_right _ _) h2Kδ hstep0
        (hih U hU u (hu.of_le (by norm_cast; omega)) (fun l hl1 hl2 => hfin l hl1 (by omega)))

/-- Full Hölder interpolation for every `k = m + 1 ≥ 1`: for any `ε > 0`,
`W_{m+1} ≤ C * osc + ε * S_{m+1}` whenever `W_1, ..., W_{m+1} < ⊤`. -/
private lemma weightedSupNorm_le_osc_add_holder [NeZero n] (m : ℕ) {α ε : ℝ}
    (hα0 : 0 < α) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (U : Set (EuclideanSpace ℝ (Fin n))), IsOpen U →
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ (m + 2 : ℕ) u U →
      (∀ l : ℕ, 1 ≤ l → l ≤ m + 1 → weightedSupNorm u l U < ⊤) →
        weightedSupNorm u (m + 1) U ≤
          ENNReal.ofReal C * osc u U +
            ENNReal.ofReal ε *
              weightedHolderSeminorm (iteratedFDeriv ℝ (m + 1) u) α (((m + 1 : ℕ) : ℝ) + α) U := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  cases m with
  | zero =>
    set β : ℝ := ((1 : ℕ) : ℝ) + α
    set K : ℝ := (n : ℝ) * (2 : ℝ) ^ β
    have hK_pos : 0 < K := by positivity
    set δ : ℝ := min (1 / 8 : ℝ) ((ε / K) ^ (1 / α))
    have hδ0 : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (div_pos hε hK_pos) _)
    have hδ1 : δ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hKδα : K * δ ^ α ≤ ε := by
      have h2 : δ ^ α ≤ ε / K := by
        calc δ ^ α ≤ ((ε / K) ^ (1 / α)) ^ α := Real.rpow_le_rpow hδ0.le (min_le_right _ _) hα0.le
          _ = (ε / K) ^ ((1 / α) * α) := (Real.rpow_mul (div_pos hε hK_pos).le _ _).symm
          _ = ε / K := by rw [one_div_mul_cancel hα0.ne', Real.rpow_one]
      exact (le_div_iff₀' hK_pos).1 h2
    refine ⟨max 1 ((n : ℝ) * (2 / δ)), le_max_left _ _, fun U hU u hu _ => ?_⟩
    have h1 := weightedSupNorm_succ_le_of_rolle_and_diff (m := 0) hU hu hδ0 hδ1
      (fun _ _ _ hr hsub hx₁ I => osc_partialDeriv_zero_le hr hδ1 hsub hx₁ I)
      (fun _ _ _ _ hr hsub hx₁ hx₂ I =>
        diff_partialDeriv_le_weightedHolderSeminorm hU hu hr hα0 hδ0 hδ1 hsub hx₁ hx₂ I)
    rw [pow_one, ← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg n),
      show (n : ℝ) * ((2 : ℝ) ^ (((0 + 1 : ℕ) : ℝ) + α) * δ ^ α) = K * δ ^ α by
        simp only [K, β]; ring] at h1
    exact h1.trans (add_le_add (by gcongr; exact le_max_right _ _) (by gcongr))
  | succ j =>
    set β : ℝ := ((j + 2 : ℕ) : ℝ) + α
    set K₁ : ℝ := (n : ℝ) ^ (j + 2) * (2 : ℝ) ^ (j + 3)
    set K₂ : ℝ := (n : ℝ) ^ (j + 2) * (2 : ℝ) ^ β
    have hK₁_pos : 0 < K₁ := by positivity
    have hK₂_pos : 0 < K₂ := by positivity
    set δ : ℝ := min (1 / 8 : ℝ) ((ε / (2 * K₂)) ^ (1 / α))
    have hδ0 : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    have hδ1 : δ < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have h2K₂ : 2 * (K₂ * δ ^ α) ≤ ε := by
      have h2 : δ ^ α ≤ ε / (2 * K₂) := by
        calc δ ^ α ≤ ((ε / (2 * K₂)) ^ (1 / α)) ^ α :=
              Real.rpow_le_rpow hδ0.le (min_le_right _ _) hα0.le
          _ = (ε / (2 * K₂)) ^ ((1 / α) * α) := (Real.rpow_mul (by positivity) _ _).symm
          _ = ε / (2 * K₂) := by rw [one_div_mul_cancel hα0.ne', Real.rpow_one]
      linarith [(le_div_iff₀ (by positivity : 0 < 2 * K₂)).1 h2]
    set η : ℝ := δ / (2 * K₁)
    obtain ⟨C₀, _, hih⟩ := weightedSupNorm_le_osc_add_succ (n := n) j (by positivity : 0 < η)
    set C : ℝ := max 1 (2 * ((K₁ / δ) * C₀))
    refine ⟨C, le_max_left _ _, fun U hU u hu hfin => ?_⟩
    have hstep0 := weightedSupNorm_succ_le_of_rolle_and_diff (m := j + 1) hU hu hδ0 hδ1
      (fun _ _ _ hr hsub hx₁ I => osc_partialDeriv_le_weightedSupNorm hr hδ1 hsub hx₁ I)
      (fun _ _ _ _ hr hsub hx₁ hx₂ I =>
        diff_partialDeriv_le_weightedHolderSeminorm hU hu hr hα0 hδ0 hδ1 hsub hx₁ hx₂ I)
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      show (n : ℝ) ^ (j + 1 + 1) * (2 / δ) * (2 : ℝ) ^ (j + 1 + 1) = K₁ / δ by simp only [K₁]; ring,
      show (n : ℝ) ^ (j + 1 + 1) * ((2 : ℝ) ^ (((j + 1 + 1 : ℕ) : ℝ) + α) * δ ^ α) =
        K₂ * δ ^ α by simp only [K₂, β]; ring] at hstep0
    exact ennreal_absorb_step (hfin (j + 2) (by omega) le_rfl).ne (by positivity) (by positivity)
      (by simp only [η]; field_simp [hδ0.ne', hK₁_pos.ne']) (le_max_right _ _) h2K₂ hstep0
      (hih U hU u (hu.of_le (by norm_cast; omega)) (fun l hl1 hl2 => hfin l hl1 (by omega)))

/-! ### Local Higher-Order Laplacian Bound and Compact-Exhaustion Absorption -/

/-- Applying `interior_holder_laplacian` to every coordinate partial `partialDeriv k I u` on
`B_{r/2}(x₀)` yields `S_k ≤ C_lap * (W_k + weightedLpNorm ‖D^k Δ u‖)`. -/
private lemma weightedHolderSeminorm_le_weightedSupNorm_add_laplacian [NeZero n]
    {p : ℝ} (hp1 : 1 ≤ p) (hpn : (n : ℝ) / 2 < p) (k : ℕ) :
    ∃ α C_lap : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ C_lap ∧
      ∀ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U →
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ (k + 2 : ℕ) u U →
        weightedHolderSeminorm (iteratedFDeriv ℝ k u) α ((k : ℝ) + α) U ≤
          ENNReal.ofReal C_lap *
            (weightedSupNorm u k U +
              weightedLpNorm (fun x => ‖iteratedFDeriv ℝ k (Δ u) x‖) p
                ((k : ℝ) + 2 - (n : ℝ) / p) U) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  set γ : ℝ := 2 - (n : ℝ) / p
  have hγ : 0 < γ := two_sub_div_pos hp0 hpn
  obtain ⟨α, C₀, hα0, hα1, _, hint⟩ := interior_holder_laplacian (n := n) hp1 hpn
  set β : ℝ := (k : ℝ) + α
  set C_ball : ℝ := (n : ℝ) ^ k * (2 * (2 : ℝ) ^ α * C₀)
  set C_lap : ℝ := max 1 ((9 * (2 : ℝ) ^ β) * C_ball)
  refine ⟨α, C_lap, hα0, hα1, le_max_left _ _, fun U hU u hu => ?_⟩
  set B : ℝ≥0∞ := ENNReal.ofReal C_ball *
    (weightedSupNorm u k U +
      weightedLpNorm (fun x => ‖iteratedFDeriv ℝ k (Δ u) x‖) p ((k : ℝ) + 2 - (n : ℝ) / p) U)
  have hquarter : ∀ x₀ : EuclideanSpace ℝ (Fin n), ∀ r > 0, ball x₀ r ⊆ U →
      ENNReal.ofReal (r ^ β) * holderSeminorm (iteratedFDeriv ℝ k u) α (ball x₀ (r / 4)) ≤ B := by
    intro x₀ r hr hsub
    have hhalf_sub : ball x₀ (r / 2) ⊆ U := (ball_subset_ball (by linarith)).trans hsub
    have hcoord : ∀ I : Fin k → Fin n,
        ENNReal.ofReal (r ^ β) * holderSeminorm (partialDeriv k I u) α (ball x₀ (r / 4)) ≤
          ENNReal.ofReal (2 * (2 : ℝ) ^ α * C₀) *
            (weightedSupNorm u k U +
              weightedLpNorm (fun x => ‖iteratedFDeriv ℝ k (Δ u) x‖) p
                ((k : ℝ) + 2 - (n : ℝ) / p) U) := fun I => by
      have hv_cd : ContDiffOn ℝ 2 (partialDeriv k I u) (ball x₀ (r / 2)) :=
        (contDiffOn_partialDeriv hU hu I).mono hhalf_sub
      have hwh := hint (ball x₀ (r / 2)) isOpen_ball (partialDeriv k I u) hv_cd
      have hball_lhs := ball_le_weightedHolderSeminorm (u := partialDeriv k I u) (α := α) (β := α)
        (x₀ := x₀) (r := r / 2) (half_pos hr) subset_rfl
      rw [show (r / 2) / 2 = r / 4 by ring] at hball_lhs
      have hosc_v : ENNReal.ofReal (r ^ k) * osc (partialDeriv k I u) (ball x₀ (r / 2)) ≤
          ENNReal.ofReal 2 * weightedSupNorm u k U := by
        rw [osc_def]; simp_rw [ENNReal.mul_iSup]
        refine iSup_le fun a => iSup_le fun ha => iSup_le fun b => iSup_le fun hb => ?_
        have hba : |partialDeriv k I u b - partialDeriv k I u a| ≤
            ‖iteratedFDeriv ℝ k u b‖ + ‖iteratedFDeriv ℝ k u a‖ :=
          (abs_sub _ _).trans (add_le_add (abs_multilinear_coord_le_norm _ I)
            (abs_multilinear_coord_le_norm _ I))
        calc ENNReal.ofReal (r ^ k) * ENNReal.ofReal |partialDeriv k I u b - partialDeriv k I u a|
            ≤ ENNReal.ofReal (r ^ k) *
                (ENNReal.ofReal ‖iteratedFDeriv ℝ k u b‖ +
                  ENNReal.ofReal ‖iteratedFDeriv ℝ k u a‖) := by
              rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]; gcongr
          _ = ENNReal.ofReal (r ^ k) * ENNReal.ofReal ‖iteratedFDeriv ℝ k u b‖ +
                ENNReal.ofReal (r ^ k) * ENNReal.ofReal ‖iteratedFDeriv ℝ k u a‖ := mul_add _ _ _
          _ ≤ weightedSupNorm u k U + weightedSupNorm u k U :=
              add_le_add (ball_point_le_weightedSupNorm hr hsub hb)
                (ball_point_le_weightedSupNorm hr hsub ha)
          _ = ENNReal.ofReal 2 * weightedSupNorm u k U := by
              rw [← two_mul, ENNReal.ofReal_ofNat]
      have hlp_v : ENNReal.ofReal (r ^ k) *
            weightedLpNorm (Δ (partialDeriv k I u)) p γ (ball x₀ (r / 2)) ≤
          weightedLpNorm (fun x => ‖iteratedFDeriv ℝ k (Δ u) x‖) p
            ((k : ℝ) + 2 - (n : ℝ) / p) U := by
        rw [weightedLpNorm_def]; simp_rw [ENNReal.mul_iSup]
        refine iSup_le fun z => iSup_le fun ρ => iSup_le fun hρ => iSup_le fun hzsub => ?_
        have hρ_pow : ρ ^ γ ≤ r ^ γ :=
          Real.rpow_le_rpow hρ.le ((radius_le_of_ball_subset hρ hzsub).trans (by linarith)) hγ.le
        have hball_z_sub : ball z (ρ / 2) ⊆ ball x₀ (r / 2) :=
          (ball_subset_ball (by linarith)).trans hzsub
        have hmeas_v : AEStronglyMeasurable (Δ (partialDeriv k I u))
            (volume.restrict (ball x₀ (r / 2))) :=
          (hv_cd.continuousOn_laplacian isOpen_ball).aestronglyMeasurable measurableSet_ball
        have hlp_mono :
            eLpNorm (Δ (partialDeriv k I u)) (ENNReal.ofReal p)
              (volume.restrict (ball z (ρ / 2))) ≤
            eLpNorm (fun x => ‖iteratedFDeriv ℝ k (Δ u) x‖) (ENNReal.ofReal p)
              (volume.restrict (ball x₀ (r / 2))) := by
          refine (eLpNorm_mono_measure _ (Measure.restrict_mono hball_z_sub le_rfl)).trans ?_
          refine eLpNorm_mono_ae hmeas_v ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          rw [laplacian_partialDeriv k I hU hu (hhalf_sub hx), Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (norm_nonneg _)]
          exact abs_multilinear_coord_le_norm _ I
        have hr_exp : r ^ k * r ^ γ = r ^ ((k : ℝ) + 2 - (n : ℝ) / p) := by
          rw [← Real.rpow_natCast r k, ← Real.rpow_add hr]; congr 1; simp only [γ]; ring
        calc ENNReal.ofReal (r ^ k) *
                (ENNReal.ofReal (ρ ^ γ) *
                  eLpNorm (Δ (partialDeriv k I u)) (ENNReal.ofReal p)
                    (volume.restrict (ball z (ρ / 2))))
            ≤ ENNReal.ofReal (r ^ k) *
                (ENNReal.ofReal (r ^ γ) *
                  eLpNorm (fun x => ‖iteratedFDeriv ℝ k (Δ u) x‖) (ENNReal.ofReal p)
                    (volume.restrict (ball x₀ (r / 2)))) := by gcongr
          _ = ENNReal.ofReal (r ^ ((k : ℝ) + 2 - (n : ℝ) / p)) *
                eLpNorm (fun x => ‖iteratedFDeriv ℝ k (Δ u) x‖) (ENNReal.ofReal p)
                  (volume.restrict (ball x₀ (r / 2))) := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le _), hr_exp]
          _ ≤ weightedLpNorm (fun x => ‖iteratedFDeriv ℝ k (Δ u) x‖) p
                ((k : ℝ) + 2 - (n : ℝ) / p) U := ball_le_weightedLpNorm hr hsub
      have hrβ_eq : r ^ β = (2 : ℝ) ^ α * r ^ k * (r / 2) ^ α := by
        simp only [β]
        rw [Real.rpow_add hr, Real.rpow_natCast, Real.div_rpow hr.le zero_le_two]
        field_simp [(Real.rpow_pos_of_pos two_pos α).ne']
      calc ENNReal.ofReal (r ^ β) * holderSeminorm (partialDeriv k I u) α (ball x₀ (r / 4))
          = ENNReal.ofReal ((2 : ℝ) ^ α) * ENNReal.ofReal (r ^ k) *
              (ENNReal.ofReal ((r / 2) ^ α) *
                holderSeminorm (partialDeriv k I u) α (ball x₀ (r / 4))) := by
            rw [hrβ_eq, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), mul_assoc]
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ α) * ENNReal.ofReal (r ^ k) *
              (ENNReal.ofReal C₀ *
                (osc (partialDeriv k I u) (ball x₀ (r / 2)) +
                  weightedLpNorm (Δ (partialDeriv k I u)) p γ (ball x₀ (r / 2)))) :=
            mul_le_mul_of_nonneg_left (hball_lhs.trans hwh) zero_le
        _ = ENNReal.ofReal ((2 : ℝ) ^ α * C₀) *
              (ENNReal.ofReal (r ^ k) * osc (partialDeriv k I u) (ball x₀ (r / 2)) +
                ENNReal.ofReal (r ^ k) *
                  weightedLpNorm (Δ (partialDeriv k I u)) p γ (ball x₀ (r / 2))) := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _), mul_add]; ring
        _ ≤ ENNReal.ofReal ((2 : ℝ) ^ α * C₀) *
              (ENNReal.ofReal 2 * weightedSupNorm u k U +
                ENNReal.ofReal 2 *
                  weightedLpNorm (fun x => ‖iteratedFDeriv ℝ k (Δ u) x‖) p
                    ((k : ℝ) + 2 - (n : ℝ) / p) U) := by
            refine mul_le_mul_of_nonneg_left (add_le_add hosc_v ?_) zero_le
            calc ENNReal.ofReal (r ^ k) *
                    weightedLpNorm (Δ (partialDeriv k I u)) p γ (ball x₀ (r / 2))
                ≤ 1 * weightedLpNorm (fun x => ‖iteratedFDeriv ℝ k (Δ u) x‖) p
                    ((k : ℝ) + 2 - (n : ℝ) / p) U := by rw [one_mul]; exact hlp_v
              _ ≤ ENNReal.ofReal 2 * weightedLpNorm (fun x => ‖iteratedFDeriv ℝ k (Δ u) x‖) p
                    ((k : ℝ) + 2 - (n : ℝ) / p) U := by
                  gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
        _ = ENNReal.ofReal (2 * (2 : ℝ) ^ α * C₀) *
              (weightedSupNorm u k U +
                weightedLpNorm (fun x => ‖iteratedFDeriv ℝ k (Δ u) x‖) p
                  ((k : ℝ) + 2 - (n : ℝ) / p) U) := by
            rw [← mul_add, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring
    rw [holderSeminorm_def]; simp_rw [ENNReal.mul_iSup]
    refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => ?_
    have hnorm_sum : ‖iteratedFDeriv ℝ k u y - iteratedFDeriv ℝ k u x‖ ≤
        ∑ I : Fin k → Fin n, |partialDeriv k I u y - partialDeriv k I u x| :=
      norm_multilinear_le_sum_coords (iteratedFDeriv ℝ k u y - iteratedFDeriv ℝ k u x)
    calc ENNReal.ofReal (r ^ β) *
            ENNReal.ofReal (‖iteratedFDeriv ℝ k u y - iteratedFDeriv ℝ k u x‖ / ‖y - x‖ ^ α)
        ≤ ENNReal.ofReal (r ^ β) *
            ENNReal.ofReal ((∑ I : Fin k → Fin n, |partialDeriv k I u y - partialDeriv k I u x|) /
              ‖y - x‖ ^ α) := by gcongr
      _ = ∑ I : Fin k → Fin n,
            ENNReal.ofReal (r ^ β) *
              ENNReal.ofReal (‖partialDeriv k I u y - partialDeriv k I u x‖ / ‖y - x‖ ^ α) := by
          rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
            Finset.mul_sum]
          simp only [Real.norm_eq_abs]
      _ ≤ ∑ I : Fin k → Fin n,
            ENNReal.ofReal (r ^ β) * holderSeminorm (partialDeriv k I u) α (ball x₀ (r / 4)) :=
          Finset.sum_le_sum fun I _ => by gcongr; exact ofReal_norm_sub_div_le_holderSeminorm hx hy
      _ ≤ ∑ _I : Fin k → Fin n,
            ENNReal.ofReal (2 * (2 : ℝ) ^ α * C₀) *
              (weightedSupNorm u k U +
                weightedLpNorm (fun x => ‖iteratedFDeriv ℝ k (Δ u) x‖) p
                  ((k : ℝ) + 2 - (n : ℝ) / p) U) := Finset.sum_le_sum fun I _ => hcoord I
      _ = B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          simp only [B, C_ball, Nat.cast_pow]
  calc weightedHolderSeminorm (iteratedFDeriv ℝ k u) α β U
      ≤ ENNReal.ofReal (9 * (2 : ℝ) ^ β) * B := weightedHolderSeminorm_le_of_quarter hα0 hquarter
    _ = ENNReal.ofReal ((9 * (2 : ℝ) ^ β) * C_ball) *
          (weightedSupNorm u k U +
            weightedLpNorm (fun x => ‖iteratedFDeriv ℝ k (Δ u) x‖) p
              ((k : ℝ) + 2 - (n : ℝ) / p) U) := by
        simp only [B]; rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ENNReal.ofReal C_lap *
          (weightedSupNorm u k U +
            weightedLpNorm (fun x => ‖iteratedFDeriv ℝ k (Δ u) x‖) p
              ((k : ℝ) + 2 - (n : ℝ) / p) U) := by gcongr; exact le_max_right _ _

/-- Finiteness of `weightedSupNorm` and `weightedHolderSeminorm` on any strictly interior subball
`U = ball x₀ R` with `closedBall x₀ R ⊆ Ω`. -/
private lemma finiteness_on_subball [NeZero n] {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {k : ℕ} (hu : ContDiffOn ℝ (k + 2 : ℕ) u Ω)
    {x₀ : EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 < R) (hcb : closedBall x₀ R ⊆ Ω)
    {α : ℝ} (hα1 : α < 1) :
    (∀ j : ℕ, j ≤ k + 1 → weightedSupNorm u j (ball x₀ R) < ⊤) ∧
      weightedHolderSeminorm (iteratedFDeriv ℝ k u) α ((k : ℝ) + α) (ball x₀ R) < ⊤ := by
  have hbound_j : ∀ j : ℕ, j ≤ k + 1 →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ closedBall x₀ R, ‖iteratedFDeriv ℝ j u x‖ ≤ M := fun j hj => by
    have hcont : ContinuousOn (iteratedFDeriv ℝ j u) (closedBall x₀ R) :=
      (ContinuousOn.continuousOn_iteratedFDeriv hu hΩ (by norm_cast; omega)).mono hcb
    obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hcont
    exact ⟨max 0 M, le_max_left _ _, fun x hx => (hM x hx).trans (le_max_right _ _)⟩
  constructor
  · intro j hj
    obtain ⟨M, _, hM⟩ := hbound_j j hj
    have hle : weightedSupNorm u j (ball x₀ R) ≤ ENNReal.ofReal (R ^ j * M) := by
      refine iSup_le fun z => iSup_le fun ρ => iSup_le fun hρ => iSup_le fun hzsub => ?_
      simp_rw [ENNReal.mul_iSup]
      refine iSup_le fun x => iSup_le fun hx => ?_
      have hx_cb : x ∈ closedBall x₀ R :=
        ball_subset_closedBall (hzsub (ball_subset_ball (by linarith) hx))
      rw [← ENNReal.ofReal_mul (pow_nonneg hρ.le _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul
        (pow_le_pow_left₀ hρ.le (radius_le_of_ball_subset hρ hzsub) j) (hM x hx_cb)
        (norm_nonneg _) (pow_nonneg hR.le j))
    exact hle.trans_lt ENNReal.ofReal_lt_top
  · obtain ⟨L, hL0, hL⟩ := hbound_j (k + 1) le_rfl
    have hle : weightedHolderSeminorm (iteratedFDeriv ℝ k u) α ((k : ℝ) + α) (ball x₀ R) ≤
        ENNReal.ofReal (L * R ^ (k + 1)) := by
      refine weightedHolderSeminorm_le_iff.2 fun z ρ hρ hzsub => ?_
      have hρR : ρ ≤ R := radius_le_of_ball_subset hρ hzsub
      rw [holderSeminorm_def]; simp_rw [ENNReal.mul_iSup]
      refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => ?_
      by_cases hxy : y = x
      · subst hxy; simp
      have hdist_pos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hxy)
      have hdist_lt : ‖y - x‖ < ρ := by
        rw [mem_ball, dist_eq_norm] at hx hy
        calc ‖y - x‖ = ‖(y - z) - (x - z)‖ := by abel_nf
          _ ≤ ‖y - z‖ + ‖x - z‖ := norm_sub_le _ _
          _ < ρ / 2 + ρ / 2 := add_lt_add hy hx
          _ = ρ := add_halves ρ
      have hlip := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun w hw => (hu.contDiffAt (hΩ.mem_nhds (hcb hw))).differentiableAt_iteratedFDeriv
          (m := k) (by exact_mod_cast (by omega : k < k + 2)))
        (fun w hw => by rw [← norm_iteratedFDeriv_succ_eq_fderiv]; exact hL w hw)
        (convex_closedBall x₀ R)
        (ball_subset_closedBall (hzsub (ball_subset_ball (by linarith) hx)))
        (ball_subset_closedBall (hzsub (ball_subset_ball (by linarith) hy)))
      have hdiv_le : ‖iteratedFDeriv ℝ k u y - iteratedFDeriv ℝ k u x‖ / ‖y - x‖ ^ α ≤
          L * ρ ^ (1 - α) := by
        calc ‖iteratedFDeriv ℝ k u y - iteratedFDeriv ℝ k u x‖ / ‖y - x‖ ^ α
            ≤ (L * ‖y - x‖) / ‖y - x‖ ^ α :=
              div_le_div_of_nonneg_right hlip (Real.rpow_nonneg (norm_nonneg _) _)
          _ = L * (‖y - x‖ ^ (1 : ℝ) * ‖y - x‖ ^ (-α)) := by
              rw [Real.rpow_one, Real.rpow_neg (norm_nonneg _)]; ring
          _ = L * ‖y - x‖ ^ (1 - α) := by
              rw [← Real.rpow_add hdist_pos, ← sub_eq_add_neg]
          _ ≤ L * ρ ^ (1 - α) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (norm_nonneg _) hdist_lt.le (sub_pos.2 hα1).le) hL0
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hρ.le _)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ρ ^ ((k : ℝ) + α) * (‖iteratedFDeriv ℝ k u y - iteratedFDeriv ℝ k u x‖ / ‖y - x‖ ^ α)
          ≤ ρ ^ ((k : ℝ) + α) * (L * ρ ^ (1 - α)) :=
            mul_le_mul_of_nonneg_left hdiv_le (Real.rpow_nonneg hρ.le _)
        _ = L * (ρ ^ ((k : ℝ) + α) * ρ ^ (1 - α)) := by ring
        _ = L * ρ ^ (k + 1) := by
            rw [← Real.rpow_add hρ]
            congr 1; rw [← Real.rpow_natCast ρ (k + 1), Nat.cast_add, Nat.cast_one]; congr 1; ring
        _ ≤ L * R ^ (k + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le hρR (k + 1)) hL0
    exact hle.trans_lt ENNReal.ofReal_lt_top

/-- **Corollary 2.11 (`cor:high_ord_est`, Interior Higher Order Estimates - Laplacian)**:
given `p ≥ 1` with `p > n / 2` and any non-negative integer `k : ℕ`, there exist `α ∈ (0, 1)`
and `C ≥ 1` such that for every open set `Ω ⊆ ℝ^n` and every `C^{k+2}` function `u` on `Ω`,
`[D^k u]_{C^{0, α}(Ω)}^{(k + α)} ≤ C (\mathrm{osc}_Ω u + ‖D^k (Δ u)‖_{L^p(Ω)}^{(k + 2 - n / p)})`.
-/
theorem interior_higher_order_laplacian [NeZero n] {p : ℝ} (hp1 : 1 ≤ p)
    (hpn : (n : ℝ) / 2 < p) (k : ℕ) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 1 ≤ C ∧
      ∀ Ω : Set (EuclideanSpace ℝ (Fin n)), IsOpen Ω →
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiffOn ℝ (k + 2 : ℕ) u Ω →
        weightedHolderSeminorm (iteratedFDeriv ℝ k u) α ((k : ℝ) + α) Ω ≤
          ENNReal.ofReal C *
            (osc u Ω +
              weightedLpNorm (fun x => ‖iteratedFDeriv ℝ k (Δ u) x‖) p
                ((k : ℝ) + 2 - (n : ℝ) / p) Ω) := by
  cases k with
  | zero =>
    obtain ⟨α, C, hα0, hα1, hC1, hint⟩ := interior_holder_laplacian (n := n) hp1 hpn
    refine ⟨α, C, hα0, hα1, hC1, fun Ω hΩ u hu => ?_⟩
    have hu2 : ContDiffOn ℝ 2 u Ω := by simpa using hu
    have hnorm0 : ∀ x y : EuclideanSpace ℝ (Fin n),
        ‖iteratedFDeriv ℝ 0 u y - iteratedFDeriv ℝ 0 u x‖ = ‖u y - u x‖ := fun x y => by
      let e := continuousMultilinearCurryFin0 ℝ (EuclideanSpace ℝ (Fin n)) ℝ
      have h1 : e (iteratedFDeriv ℝ 0 u y - iteratedFDeriv ℝ 0 u x) = u y - u x := by
        rw [map_sub]; rfl
      rw [← h1, e.norm_map]
    have hwh_eq : weightedHolderSeminorm (iteratedFDeriv ℝ 0 u) α ((0 : ℕ) + α) Ω =
        weightedHolderSeminorm u α α Ω := by
      simp only [weightedHolderSeminorm_def, holderSeminorm_def, Nat.cast_zero, zero_add]
      refine iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => ?_
      congr 1
      refine iSup_congr fun x => iSup_congr fun _ => iSup_congr fun y => iSup_congr fun _ => ?_
      rw [hnorm0 x y]
    have hlp_eq : weightedLpNorm (fun x => ‖iteratedFDeriv ℝ 0 (Δ u) x‖) p
          ((0 : ℕ) + 2 - (n : ℝ) / p) Ω =
        weightedLpNorm (Δ u) p (2 - (n : ℝ) / p) Ω := by
      simp only [weightedLpNorm_def, Nat.cast_zero, zero_add]
      refine iSup_congr fun x₀ => iSup_congr fun r => iSup_congr fun hr => iSup_congr fun hsub => ?_
      congr 1
      have hf : (fun x => ‖iteratedFDeriv ℝ 0 (Δ u) x‖) = fun x => ‖Δ u x‖ :=
        funext fun _ => norm_iteratedFDeriv_zero
      have hmeas : AEStronglyMeasurable (Δ u) (volume.restrict (ball x₀ (r / 2))) :=
        ((hu2.continuousOn_laplacian hΩ).mono
          ((ball_subset_ball (by linarith)).trans hsub)).aestronglyMeasurable measurableSet_ball
      rw [hf, eLpNorm_norm (Δ u) hmeas]
    rw [hwh_eq, hlp_eq]
    exact hint Ω hΩ u hu2
  | succ m =>
    obtain ⟨α, C_lap, hα0, hα1, hClap1, hlap⟩ :=
      weightedHolderSeminorm_le_weightedSupNorm_add_laplacian (n := n) hp1 hpn (m + 1)
    have hClap_pos : 0 < C_lap := by linarith
    set ε : ℝ := 1 / (2 * C_lap)
    obtain ⟨C_int, hCint1, hint⟩ :=
      weightedSupNorm_le_osc_add_holder (n := n) m hα0 (by positivity : 0 < ε)
    set C : ℝ := 2 * (C_lap * C_int)
    have hC1 : 1 ≤ C := by linarith [one_le_mul_of_one_le_of_one_le hClap1 hCint1]
    refine ⟨α, C, hα0, hα1, hC1, fun Ω hΩ u hu => ?_⟩
    set β : ℝ := ((m + 1 : ℕ) : ℝ) + α
    set RHS : ℝ≥0∞ := ENNReal.ofReal C *
      (osc u Ω +
        weightedLpNorm (fun x => ‖iteratedFDeriv ℝ (m + 1) (Δ u) x‖) p
          (((m + 1 : ℕ) : ℝ) + 2 - (n : ℝ) / p) Ω)
    have hsubball : ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (r t : ℝ),
        0 < r → 0 < t → t < 1 → ball x₀ r ⊆ Ω →
        weightedHolderSeminorm (iteratedFDeriv ℝ (m + 1) u) α β (ball x₀ (t * r)) ≤ RHS := by
      intro x₀ r t hr ht0 ht1 hsub
      set U : Set (EuclideanSpace ℝ (Fin n)) := ball x₀ (t * r)
      have hcb : closedBall x₀ (t * r) ⊆ Ω := (closedBall_subset_ball (by nlinarith)).trans hsub
      have hU_sub : U ⊆ Ω := ball_subset_closedBall.trans hcb
      have huU : ContDiffOn ℝ ((m + 1) + 2 : ℕ) u U := hu.mono hU_sub
      obtain ⟨hW_fin, hS_fin⟩ := finiteness_on_subball hΩ hu (mul_pos ht0 hr) hcb hα1
      have h1 := hlap U isOpen_ball u huU
      rw [mul_add] at h1
      have h2 := hint U isOpen_ball u (huU.of_le (by norm_cast; omega))
        (fun l _ hl2 => hW_fin l (by omega))
      have habs := ennreal_absorb_step (C := C) (ε := C) hS_fin.ne hClap_pos.le hClap_pos.le
        (by simp only [ε]; field_simp [hClap_pos.ne']) le_rfl (by nlinarith) h1 h2
      rw [← mul_add] at habs
      exact habs.trans (by
        dsimp only [RHS]
        gcongr
        · exact osc_mono u hU_sub
        · exact weightedLpNorm_mono _ _ _ hU_sub)
    refine weightedHolderSeminorm_le_iff.2 fun x₀ r hr hsub => ?_
    rw [holderSeminorm_def]; simp_rw [ENNReal.mul_iSup]
    refine iSup_le fun x => iSup_le fun hx => iSup_le fun y => iSup_le fun hy => ?_
    let tseq : ℕ → ℝ := fun j => 1 - 1 / ((j : ℝ) + 2)
    have ht_pos : ∀ j : ℕ, 0 < tseq j := fun j => by
      have hj : (2 : ℝ) ≤ (j : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) j]
      simp only [tseq]; rw [sub_pos, div_lt_one (by linarith)]; linarith
    have ht_lt : ∀ j : ℕ, tseq j < 1 := fun j => by
      simp only [tseq]; linarith [one_div_pos.2 (by positivity : (0 : ℝ) < (j : ℝ) + 2)]
    have ht_tend : Tendsto tseq atTop (𝓝 1) := by
      have hinv : Tendsto (fun j : ℕ => ((j : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [tseq, one_div] using tendsto_const_nhds.sub hinv
    have htr_tend : Tendsto (fun j => tseq j * r / 2) atTop (𝓝 (r / 2)) := by
      simpa using ((ht_tend.mul tendsto_const_nhds).div_const (2 : ℝ))
    rw [mem_ball] at hx hy
    have hev_le : ∀ᶠ j in atTop,
        ENNReal.ofReal ((tseq j * r) ^ β) *
          ENNReal.ofReal (‖iteratedFDeriv ℝ (m + 1) u y - iteratedFDeriv ℝ (m + 1) u x‖ /
            ‖y - x‖ ^ α) ≤ RHS := by
      filter_upwards [htr_tend.eventually (Ioi_mem_nhds hx),
        htr_tend.eventually (Ioi_mem_nhds hy)] with j hxj hyj
      have hpt := ofReal_norm_sub_div_le_holderSeminorm
        (u := iteratedFDeriv ℝ (m + 1) u) (α := α) (mem_ball.2 hxj) (mem_ball.2 hyj)
      have hb := ball_le_weightedHolderSeminorm
        (u := iteratedFDeriv ℝ (m + 1) u) (α := α) (β := β)
        (x₀ := x₀) (r := tseq j * r) (mul_pos (ht_pos j) hr) subset_rfl
      calc ENNReal.ofReal ((tseq j * r) ^ β) *
              ENNReal.ofReal (‖iteratedFDeriv ℝ (m + 1) u y - iteratedFDeriv ℝ (m + 1) u x‖ /
                ‖y - x‖ ^ α)
          ≤ ENNReal.ofReal ((tseq j * r) ^ β) *
              holderSeminorm (iteratedFDeriv ℝ (m + 1) u) α (ball x₀ (tseq j * r / 2)) := by gcongr
        _ ≤ weightedHolderSeminorm (iteratedFDeriv ℝ (m + 1) u) α β (ball x₀ (tseq j * r)) := hb
        _ ≤ RHS := hsubball x₀ r (tseq j) hr (ht_pos j) (ht_lt j) hsub
    have hlim : Tendsto
        (fun j => ENNReal.ofReal ((tseq j * r) ^ β) *
          ENNReal.ofReal (‖iteratedFDeriv ℝ (m + 1) u y - iteratedFDeriv ℝ (m + 1) u x‖ /
            ‖y - x‖ ^ α))
        atTop
        (𝓝 (ENNReal.ofReal (r ^ β) *
          ENNReal.ofReal (‖iteratedFDeriv ℝ (m + 1) u y - iteratedFDeriv ℝ (m + 1) u x‖ /
            ‖y - x‖ ^ α))) := by
      have hpow : Tendsto (fun j => (tseq j * r) ^ β) atTop (𝓝 (r ^ β)) :=
        (Real.continuousAt_rpow_const r β (Or.inl hr.ne')).tendsto.comp
          (by simpa using ht_tend.mul tendsto_const_nhds)
      exact ENNReal.Tendsto.mul_const ((ENNReal.continuous_ofReal.tendsto _).comp hpow)
        (Or.inr ENNReal.ofReal_ne_top)
    exact le_of_tendsto hlim hev_le

end HigherOrder

end Papers.arxiv_2401_14638
