module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravshan Ashurov, Ilyoskhuja Sulaymonov,
   "Determining the order of time and spatial fractional derivatives", arXiv:2404.10403v1,
   https://arxiv.org/abs/2404.10403v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10403.Defs
public import Papers.arxiv_2404_10403.ForwardProblem
public import Papers.arxiv_2404_10403.MittagLefflerMonotonicity
public import Papers.arxiv_2404_10403.InverseProblemRho
public import Papers.arxiv_2404_10403.InverseProblemRhoSigma
public import Papers.arxiv_2404_10403.Errata
import PaperLib.Analysis.SpecialFunctions.MittagLeffler
import PaperLib.Analysis.SpecialFunctions.MittagLefflerBounds
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.Analysis.Spectral.HilbertScale
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Simultaneous Two-Parameter Inverse Problem (Theorem 2.7)

Section 5 (final part) of Ravshan Ashurov and Ilyoskhuja Sulaymonov,
*Determining the order of time and spatial fractional derivatives* (`arXiv:2404.10403v1`):
existence and global uniqueness of the solution $(u, \rho, \sigma)$ with
$(\rho, \sigma) \in [\rho_0, \rho_1] \times (0, \infty)$ for the two-parameter inverse problem
from single-mode observations $|\langle v_1, u(t_0)\rangle| = d_0$ and
$|\langle v_1, u(t_1)\rangle| = d_1$ (Theorem 2.7, `main.tex:293-298`, `535-721`).

## Main declarations

- `Papers.arxiv_2404_10403.two_param_inverse_problem_unique_iff_gt_one`: Theorem 2.7
  for $\lambda_1 > 1$, establishing exact necessary and sufficient curvilinear
  solvability, a coupled-strip condition repairing Eqs. (2.5) and (2.7),
  and global uniqueness on $[\rho_0, \rho_1] \times (0, \infty)$.
- `Papers.arxiv_2404_10403.two_param_inverse_problem_unique_iff_lt_one`: Theorem 2.7
  for $0 < \lambda_1 < 1$.
- `Papers.arxiv_2404_10403.two_param_inverse_problem_stdL2_witness`: non-vacuity instantiation
  on $\ell^2(\mathbb{N}, \mathbb{R})$ with `HilbertBasis.stdL2Basis`,
  $\lambda_k = (k + 2)^2$ ($\lambda_1 = 4 > 1$), and $\varphi_k = (k + 1)^{-1}$.

## Source correspondence

- Theorem 2.7 (repaired Eqs. (2.5) and (2.7), `main.tex:293-298`,
  `535-721`): `Papers.arxiv_2404_10403.two_param_inverse_problem_unique_iff_gt_one`,
  `Papers.arxiv_2404_10403.two_param_inverse_problem_unique_iff_lt_one`.
- Remark on $\lambda_1 \neq 1$ (`main.tex:283`): `two_param_inverse_problem_stdL2_witness`.
-/

public section

open scoped InnerProductSpace Real Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2404_10403

section TwoParamInverseProblem

private lemma real_Gamma_lower_bound_ge_one' :
    ∃ m > 0, ∀ {y x : ℝ}, 1 ≤ y → y ≤ x → m * Real.Gamma y ≤ Real.Gamma x := by
  have hdiff : ∀ z ∈ Set.Icc (1 : ℝ) 2, ContinuousAt Real.Gamma z := fun z hz ↦
    (Real.differentiableAt_Gamma fun k _ ↦
      by linarith [hz.1, Nat.cast_nonneg (α := ℝ) k]).continuousAt
  obtain ⟨y₀, hy₀, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (1 : ℝ) ≤ 2)) fun z hz ↦ (hdiff z hz).continuousWithinAt
  let m : ℝ := min (Real.Gamma y₀) 1
  have hm_pos : 0 < m := lt_min (Real.Gamma_pos_of_pos (by linarith [hy₀.1])) zero_lt_one
  have hm_le_one : m ≤ 1 := min_le_right _ _
  have hGamma_le_one : ∀ z ∈ Set.Icc (1 : ℝ) 2, Real.Gamma z ≤ 1 := fun z hz ↦ by
    have hconv := Real.convexOn_Gamma.2
      (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (by linarith [hz.2] : 0 ≤ 2 - z) (by linarith [hz.1] : 0 ≤ z - 1)
      (by ring : (2 - z) + (z - 1) = 1)
    rw [show (2 - z) • (1 : ℝ) + (z - 1) • (2 : ℝ) = z by simp; ring,
      smul_eq_mul, smul_eq_mul, Real.Gamma_one, Real.Gamma_two] at hconv
    linarith
  have hmono_two : MonotoneOn Real.Gamma (Set.Ici 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 2)
      (fun z (_ : 2 ≤ z) ↦ (Real.differentiableAt_Gamma fun k _ ↦
        by linarith [Nat.cast_nonneg (α := ℝ) k]).continuousAt.continuousWithinAt)
      (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · rw [interior_Ici] at hz
      have hz2 : 2 < z := Set.mem_Ioi.mp hz
      exact (Real.differentiableAt_Gamma fun k _ ↦
        by linarith [Nat.cast_nonneg (α := ℝ) k]).differentiableWithinAt
    · rw [interior_Ici] at hz
      have hz2 : 2 < z := Set.mem_Ioi.mp hz
      have hreg : ∀ k : ℕ, z ≠ -(k : ℝ) := fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hne : Real.Gamma z ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hdig : Real.digamma z = deriv Real.Gamma z / Real.Gamma z := by
        have h1 := Real.digamma_eq_deriv_log_Gamma hreg
        change Real.digamma z = deriv (fun w ↦ Real.log (Real.Gamma w)) z at h1
        rw [h1, deriv.log (Real.differentiableAt_Gamma hreg) hne]
      have hderiv : deriv Real.Gamma z = Real.Gamma z * Real.digamma z := by
        rw [hdig, mul_div_cancel₀ _ hne]
      rw [hderiv]
      have hψ := (Real.digamma_le_log_le (by linarith : 0 < z - 1)).2
      rw [sub_add_cancel] at hψ
      exact mul_nonneg (Real.Gamma_pos_of_pos (by linarith)).le
        ((Real.log_nonneg (by linarith)).trans hψ)
  refine ⟨m, hm_pos, fun {y x} hy1 hyx ↦ ?_⟩
  rcases le_or_gt 2 y with hy2 | hy2
  · exact (mul_le_mul_of_nonneg_right hm_le_one
      (Real.Gamma_pos_of_pos (by linarith)).le).trans ((one_mul _).trans_le
        (hmono_two hy2 (hy2.trans hyx) hyx))
  · rcases le_or_gt x 2 with hx2 | hx2
    · exact ((mul_le_mul_of_nonneg_left (hGamma_le_one y ⟨hy1, hy2.le⟩)
        hm_pos.le).trans_eq (mul_one _)).trans ((min_le_left _ _).trans (hmin ⟨hy1.trans hyx, hx2⟩))
    · calc m * Real.Gamma y ≤ 1 * Real.Gamma y :=
            mul_le_mul_of_nonneg_right hm_le_one (Real.Gamma_pos_of_pos (by linarith)).le
        _ ≤ 1 := by rw [one_mul]; exact hGamma_le_one y ⟨hy1, hy2.le⟩
        _ = Real.Gamma 2 := Real.Gamma_two.symm
        _ ≤ Real.Gamma x := hmono_two (le_refl 2) hx2.le hx2.le

private lemma continuousOn_mittagLeffler_pair :
    ContinuousOn (fun p : ℝ × ℝ ↦ Real.mittagLeffler p.1 p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  intro p₀ hp₀
  have hr₀ : 0 < p₀.1 := hp₀.1
  let a : ℝ := p₀.1 / 2
  let b : ℝ := p₀.1 + 1
  let R : ℝ := |p₀.2| + 1
  have ha : 0 < a := by dsimp only [a]; linarith
  have hR : 0 < R := by dsimp only [R]; positivity
  let U : Set (ℝ × ℝ) := Set.Ioo a b ×ˢ Set.Ioo (-R) R
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hp₀U : p₀ ∈ U := ⟨⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩,
    ⟨by dsimp only [R]; linarith [neg_abs_le p₀.2],
     by dsimp only [R]; linarith [le_abs_self p₀.2]⟩⟩
  obtain ⟨m, hm_pos, hm_bound⟩ := real_Gamma_lower_bound_ge_one'
  let u : ℕ → ℝ := fun n ↦ (b / m) * ((2 * R) ^ n / Real.Gamma (a * (n : ℝ) + a + 1))
  have hu_sum : Summable u := by
    have hsum_c := Complex.summable_pow_div_norm_Gamma
      (by simp [ha] : 0 < (a : ℂ).re) ((a + 1 : ℝ) : ℂ) (by positivity : 0 ≤ 2 * R)
    refine (hsum_c.mul_left (b / m)).congr fun n ↦ ?_
    dsimp only [u]
    congr 1
    rw [show (a : ℂ) * (n : ℂ) + ((a + 1 : ℝ) : ℂ) =
      ((a * (n : ℝ) + a + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le]
  have hcont_tsum : ContinuousOn
      (fun p : ℝ × ℝ ↦ ∑' n : ℕ, p.2 ^ n / Real.Gamma (p.1 * (n : ℝ) + p.1)) U := by
    refine continuousOn_tsum (fun n p hp ↦ ?_) hu_sum (fun n p hp ↦ ?_)
    · have hp1 : 0 < p.1 * (n : ℝ) + p.1 := by have := ha.trans hp.1.1; positivity
      have hΓ_cont : ContinuousAt Real.Gamma (p.1 * (n : ℝ) + p.1) :=
        (Real.differentiableAt_Gamma fun k _ ↦
          by linarith [Nat.cast_nonneg (α := ℝ) k]).continuousAt
      exact (continuous_snd.pow n).continuousAt.div
        (hΓ_cont.comp (f := fun p : ℝ × ℝ ↦ p.1 * (n : ℝ) + p.1) (by fun_prop))
        (Real.Gamma_pos_of_pos hp1).ne' |>.continuousWithinAt
    · have hp1 : 0 < p.1 := ha.trans hp.1.1
      have harg_pos : 0 < p.1 * (n : ℝ) + p.1 := by positivity
      have hy_ge1 : 1 ≤ a * (n : ℝ) + a + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hyx : a * (n : ℝ) + a + 1 ≤ p.1 * (n : ℝ) + p.1 + 1 := by
        nlinarith [hp.1.1.le, Nat.cast_nonneg (α := ℝ) n]
      have hΓ_rec : Real.Gamma (p.1 * (n : ℝ) + p.1 + 1) =
          (p.1 * (n : ℝ) + p.1) * Real.Gamma (p.1 * (n : ℝ) + p.1) :=
        Real.Gamma_add_one harg_pos.ne'
      have hΓ_low : m * Real.Gamma (a * (n : ℝ) + a + 1) ≤
          (b * 2 ^ n) * Real.Gamma (p.1 * (n : ℝ) + p.1) := by
        have h1 : p.1 * (n : ℝ) + p.1 ≤ b * 2 ^ n := by
          have hn2 : (n : ℝ) + 1 ≤ 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self (n := n)
          calc p.1 * (n : ℝ) + p.1 = p.1 * ((n : ℝ) + 1) := by ring
            _ ≤ b * 2 ^ n := by gcongr; exact hp.1.2.le
        calc m * Real.Gamma (a * (n : ℝ) + a + 1)
            ≤ Real.Gamma (p.1 * (n : ℝ) + p.1 + 1) := hm_bound hy_ge1 hyx
          _ = (p.1 * (n : ℝ) + p.1) * Real.Gamma (p.1 * (n : ℝ) + p.1) := hΓ_rec
          _ ≤ (b * 2 ^ n) * Real.Gamma (p.1 * (n : ℝ) + p.1) := by gcongr
      have hy_abs : |p.2| ≤ R := abs_le.mpr ⟨hp.2.1.le, hp.2.2.le⟩
      rw [Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_pos (Real.Gamma_pos_of_pos harg_pos)]
      have hden_pos : 0 < m * Real.Gamma (a * (n : ℝ) + a + 1) :=
        mul_pos hm_pos (Real.Gamma_pos_of_pos (by positivity))
      calc |p.2| ^ n / Real.Gamma (p.1 * (n : ℝ) + p.1)
          ≤ R ^ n / Real.Gamma (p.1 * (n : ℝ) + p.1) := by gcongr
        _ = ((b * 2 ^ n) * R ^ n) / ((b * 2 ^ n) * Real.Gamma (p.1 * (n : ℝ) + p.1)) :=
            (mul_div_mul_left (R ^ n) (Real.Gamma (p.1 * (n : ℝ) + p.1))
              (by positivity : b * 2 ^ n ≠ 0)).symm
        _ ≤ (b * (2 * R) ^ n) / (m * Real.Gamma (a * (n : ℝ) + a + 1)) := by
            rw [mul_pow, ← mul_assoc]
            exact div_le_div_of_nonneg_left (by positivity) hden_pos hΓ_low
        _ = u n := by dsimp only [u]; ring
  have hcont_U : ContinuousOn (fun p : ℝ × ℝ ↦ Real.mittagLeffler p.1 p.1 p.2) U :=
    hcont_tsum.congr fun p hp ↦
      (Real.hasSum_mittagLeffler (ha.trans hp.1.1) p.1 p.2).tsum_eq.symm
  exact (hcont_U.continuousAt (hU_open.mem_nhds hp₀U)).continuousWithinAt

private lemma continuousOn_mittagLefflerOne_pair :
    ContinuousOn (fun p : ℝ × ℝ ↦ Real.mittagLefflerOne p.1 p.2)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
  intro p₀ hp₀
  have hr₀ : 0 < p₀.1 := hp₀.1
  let a : ℝ := p₀.1 / 2
  let b : ℝ := p₀.1 + 1
  let R : ℝ := |p₀.2| + 1
  have ha : 0 < a := by dsimp only [a]; linarith
  have hR : 0 < R := by dsimp only [R]; positivity
  let U : Set (ℝ × ℝ) := Set.Ioo a b ×ˢ Set.Ioo (-R) R
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hp₀U : p₀ ∈ U := ⟨⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩,
    ⟨by dsimp only [R]; linarith [neg_abs_le p₀.2],
     by dsimp only [R]; linarith [le_abs_self p₀.2]⟩⟩
  obtain ⟨m, hm_pos, hm_bound⟩ := real_Gamma_lower_bound_ge_one'
  let u : ℕ → ℝ := fun n ↦ (1 / m) * (R ^ n / Real.Gamma (a * (n : ℝ) + 1))
  have hu_sum : Summable u := by
    have hsum_c := Complex.summable_pow_div_norm_Gamma
      (by simp [ha] : 0 < (a : ℂ).re) (1 : ℂ) hR.le
    refine (hsum_c.mul_left (1 / m)).congr fun n ↦ ?_
    dsimp only [u]
    congr 1
    rw [show (a : ℂ) * (n : ℂ) + (1 : ℂ) = ((a * (n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le]
  have hcont_tsum : ContinuousOn
      (fun p : ℝ × ℝ ↦ ∑' n : ℕ, p.2 ^ n / Real.Gamma (p.1 * (n : ℝ) + 1)) U := by
    refine continuousOn_tsum (fun n p hp ↦ ?_) hu_sum (fun n p hp ↦ ?_)
    · have hp1 : 0 < p.1 * (n : ℝ) + 1 := by have := ha.trans hp.1.1; positivity
      have hΓ_cont : ContinuousAt Real.Gamma (p.1 * (n : ℝ) + 1) :=
        (Real.differentiableAt_Gamma fun k _ ↦
          by linarith [Nat.cast_nonneg (α := ℝ) k]).continuousAt
      exact (continuous_snd.pow n).continuousAt.div
        (hΓ_cont.comp (f := fun p : ℝ × ℝ ↦ p.1 * (n : ℝ) + 1) (by fun_prop))
        (Real.Gamma_pos_of_pos hp1).ne' |>.continuousWithinAt
    · have hy_ge1 : 1 ≤ a * (n : ℝ) + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hyx : a * (n : ℝ) + 1 ≤ p.1 * (n : ℝ) + 1 := by
        nlinarith [hp.1.1.le, Nat.cast_nonneg (α := ℝ) n]
      have hΓ_low : m * Real.Gamma (a * (n : ℝ) + 1) ≤ Real.Gamma (p.1 * (n : ℝ) + 1) :=
        hm_bound hy_ge1 hyx
      have hy_abs : |p.2| ≤ R := abs_le.mpr ⟨hp.2.1.le, hp.2.2.le⟩
      have hp1 : 0 < p.1 * (n : ℝ) + 1 := by have := ha.trans hp.1.1; positivity
      have hΓp_pos : 0 < Real.Gamma (p.1 * (n : ℝ) + 1) := Real.Gamma_pos_of_pos hp1
      rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos hΓp_pos]
      have hden_pos : 0 < m * Real.Gamma (a * (n : ℝ) + 1) :=
        mul_pos hm_pos (Real.Gamma_pos_of_pos (by positivity))
      calc |p.2| ^ n / Real.Gamma (p.1 * (n : ℝ) + 1)
          ≤ R ^ n / Real.Gamma (p.1 * (n : ℝ) + 1) := by gcongr
        _ ≤ R ^ n / (m * Real.Gamma (a * (n : ℝ) + 1)) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hΓ_low
        _ = u n := by dsimp only [u]; ring
  have hcont_U : ContinuousOn (fun p : ℝ × ℝ ↦ Real.mittagLefflerOne p.1 p.2) U :=
    hcont_tsum.congr fun p hp ↦ by
      dsimp only
      rw [Real.mittagLefflerOne_def, (Real.hasSum_mittagLeffler (ha.trans hp.1.1) 1 p.2).tsum_eq]
  exact (hcont_U.continuousAt (hU_open.mem_nhds hp₀U)).continuousWithinAt

private lemma hasFDerivAt_ml_pair {lam t ρ σ : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (hρ0 : 0 < ρ) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ Real.mittagLefflerOne p.1 (-lam ^ p.2 * t ^ p.1))
      ((deriv (fun r : ℝ ↦ Real.mittagLefflerOne r (-lam ^ σ * t ^ r)) ρ) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (deriv (fun s : ℝ ↦ Real.mittagLefflerOne ρ (-lam ^ s * t ^ ρ)) σ) •
          ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ρ, σ) := by
  let g : ℝ × ℝ → ℝ := fun p ↦ Real.mittagLefflerOne p.1 (-lam ^ p.2 * t ^ p.1)
  let A : ℝ := deriv (fun r : ℝ ↦ Real.mittagLefflerOne r (-lam ^ σ * t ^ r)) ρ
  let B : ℝ := deriv (fun s : ℝ ↦ Real.mittagLefflerOne ρ (-lam ^ s * t ^ ρ)) σ
  let φ : ℝ × ℝ → ℝ := fun p ↦
    -(1 / p.1) * Real.mittagLeffler p.1 p.1 (-lam ^ p.2 * t ^ p.1) *
      (lam ^ p.2 * Real.log lam * t ^ p.1)
  have hφ_eq : ∀ p : ℝ × ℝ, 0 < p.1 → HasDerivAt (fun s : ℝ ↦ g (p.1, s)) (φ p) p.2 :=
    fun p hp1 ↦ hasDerivAt_mittagLefflerOne_sigma_chain hlam ht hp1 p.2
  have hB_eq : φ (ρ, σ) = B := (hφ_eq (ρ, σ) hρ0).deriv.symm
  have hφ_cont : ContinuousAt φ (ρ, σ) := by
    have h1 : ContinuousAt (fun p : ℝ × ℝ ↦ -(1 / p.1)) (ρ, σ) :=
      ((continuousAt_const.div continuous_fst.continuousAt hρ0.ne').neg)
    have h2 : ContinuousAt (fun p : ℝ × ℝ ↦ Real.mittagLeffler p.1 p.1 (-lam ^ p.2 * t ^ p.1))
        (ρ, σ) :=
      (continuousOn_mittagLeffler_pair.continuousAt
        (IsOpen.mem_nhds (isOpen_Ioi.prod isOpen_univ) ⟨Set.mem_Ioi.mpr hρ0, trivial⟩)).comp
        (continuous_fst.prodMk
          (((continuous_const.rpow continuous_snd fun _ ↦ Or.inl hlam.ne').neg).mul
            (continuous_const.rpow continuous_fst fun _ ↦ Or.inl ht.ne'))).continuousAt
    have h3 : ContinuousAt (fun p : ℝ × ℝ ↦ lam ^ p.2 * Real.log lam * t ^ p.1) (ρ, σ) :=
      (((continuous_const.rpow continuous_snd fun _ ↦ Or.inl hlam.ne').mul continuous_const).mul
        (continuous_const.rpow continuous_fst fun _ ↦ Or.inl ht.ne')).continuousAt
    exact (h1.mul h2).mul h3
  have hr_diff : HasDerivAt (fun r : ℝ ↦ g (r, σ)) A ρ :=
    (differentiableAt_mittagLefflerOne_neg_rpow hlam ht hρ0).hasDerivAt
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hr_diff)) (half_pos hε))
  obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.continuousAt_iff.mp hφ_cont (ε / 2) (half_pos hε)
  rw [Metric.eventually_nhds_iff]
  refine ⟨min (ρ / 2) (min δ₁ δ₂), lt_min (by linarith) (lt_min hδ₁ hδ₂), fun x hx_lt ↦ ?_⟩
  let q : ℝ × ℝ := x - (ρ, σ)
  have hx_eq : x = (ρ, σ) + q := by simp [q]
  have hq_norm : ‖q‖ < min (ρ / 2) (min δ₁ δ₂) := by simpa [q, dist_eq_norm] using hx_lt
  have hq1_le : |q.1| ≤ ‖q‖ := Real.norm_eq_abs q.1 ▸ norm_fst_le q
  have hq2_le : |q.2| ≤ ‖q‖ := Real.norm_eq_abs q.2 ▸ norm_snd_le q
  have hρq1_pos : 0 < ρ + q.1 := by
    have : |q.1| < ρ / 2 := lt_of_le_of_lt hq1_le (lt_of_lt_of_le hq_norm (min_le_left _ _))
    linarith [(abs_lt.mp this).1]
  have hterm_r : |g (ρ + q.1, σ) - g (ρ, σ) - A * q.1| ≤ (ε / 2) * ‖q‖ := by
    have hq1_d : dist (ρ + q.1) ρ < δ₁ := by
      rw [Real.dist_eq, add_sub_cancel_left]
      exact lt_of_le_of_lt hq1_le (lt_of_lt_of_le hq_norm
        ((min_le_right _ _).trans (min_le_left _ _)))
    have h1 := hδ₁_spec hq1_d
    rw [add_sub_cancel_left, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, mul_comm q.1 A] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hq1_le (by positivity))
  have hterm_s : |g (ρ + q.1, σ + q.2) - g (ρ + q.1, σ) - B * q.2| ≤ (ε / 2) * ‖q‖ := by
    rcases lt_trichotomy q.2 0 with hq2_neg | hq2_0 | hq2_pos
    · have hlt : σ + q.2 < σ := by linarith
      have hcont_s : ContinuousOn (fun s : ℝ ↦ g (ρ + q.1, s)) (Set.Icc (σ + q.2) σ) :=
        fun s _ ↦ (hφ_eq (ρ + q.1, s) hρq1_pos).continuousAt.continuousWithinAt
      obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun s : ℝ ↦ g (ρ + q.1, s)) (fun s : ℝ ↦ φ (ρ + q.1, s)) hlt hcont_s
        (fun s _ ↦ hφ_eq (ρ + q.1, s) hρq1_pos)
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
      have hdiff_eq : g (ρ + q.1, σ + q.2) - g (ρ + q.1, σ) = φ (ρ + q.1, η) * q.2 := by
        linarith [show φ (ρ + q.1, η) * (σ - (σ + q.2)) = -(φ (ρ + q.1, η) * q.2) by ring]
      have hdist_η : dist (ρ + q.1, η) (ρ, σ) < δ₂ := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        refine ⟨?_, ?_⟩
        · simpa [add_sub_cancel_left] using lt_of_le_of_lt hq1_le (lt_of_lt_of_le hq_norm
            ((min_le_right _ _).trans (min_le_right _ _)))
        · have : |η - σ| ≤ |q.2| := by
            rw [abs_of_nonpos (by linarith [hη.2]), abs_of_neg hq2_neg]; linarith [hη.1]
          exact lt_of_le_of_lt (this.trans hq2_le) (lt_of_lt_of_le hq_norm
            ((min_le_right _ _).trans (min_le_right _ _)))
      have hφ_close : |φ (ρ + q.1, η) - B| < ε / 2 := by
        rw [← hB_eq, ← Real.dist_eq]; exact hδ₂_spec hdist_η
      rw [hdiff_eq, ← sub_mul, abs_mul]
      exact mul_le_mul hφ_close.le hq2_le (abs_nonneg _) (by positivity)
    · rw [hq2_0, add_zero, sub_self, mul_zero, sub_zero, abs_zero]; positivity
    · have hlt : σ < σ + q.2 := by linarith
      have hcont_s : ContinuousOn (fun s : ℝ ↦ g (ρ + q.1, s)) (Set.Icc σ (σ + q.2)) :=
        fun s _ ↦ (hφ_eq (ρ + q.1, s) hρq1_pos).continuousAt.continuousWithinAt
      obtain ⟨η, hη, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun s : ℝ ↦ g (ρ + q.1, s)) (fun s : ℝ ↦ φ (ρ + q.1, s)) hlt hcont_s
        (fun s _ ↦ hφ_eq (ρ + q.1, s) hρq1_pos)
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
      have hdiff_eq : g (ρ + q.1, σ + q.2) - g (ρ + q.1, σ) = φ (ρ + q.1, η) * q.2 := by
        linarith [show φ (ρ + q.1, η) * (σ + q.2 - σ) = φ (ρ + q.1, η) * q.2 by ring]
      have hdist_η : dist (ρ + q.1, η) (ρ, σ) < δ₂ := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        refine ⟨?_, ?_⟩
        · simpa [add_sub_cancel_left] using lt_of_le_of_lt hq1_le (lt_of_lt_of_le hq_norm
            ((min_le_right _ _).trans (min_le_right _ _)))
        · have : |η - σ| ≤ |q.2| := by
            rw [abs_of_nonneg (by linarith [hη.1]), abs_of_pos hq2_pos]; linarith [hη.2]
          exact lt_of_le_of_lt (this.trans hq2_le) (lt_of_lt_of_le hq_norm
            ((min_le_right _ _).trans (min_le_right _ _)))
      have hφ_close : |φ (ρ + q.1, η) - B| < ε / 2 := by
        rw [← hB_eq, ← Real.dist_eq]; exact hδ₂_spec hdist_η
      rw [hdiff_eq, ← sub_mul, abs_mul]
      exact mul_le_mul hφ_close.le hq2_le (abs_nonneg _) (by positivity)
  rw [hx_eq, add_sub_cancel_left, Real.norm_eq_abs]
  have heq_alg : g ((ρ, σ) + q) - g (ρ, σ) -
      ((A • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ) q) =
      (g (ρ + q.1, σ + q.2) - g (ρ + q.1, σ) - B * q.2) +
        (g (ρ + q.1, σ) - g (ρ, σ) - A * q.1) := by
    simp only [Prod.fst_add, Prod.snd_add, add_apply, smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, g]
    ring
  rw [heq_alg]
  calc |(g (ρ + q.1, σ + q.2) - g (ρ + q.1, σ) - B * q.2) +
          (g (ρ + q.1, σ) - g (ρ, σ) - A * q.1)|
      ≤ |g (ρ + q.1, σ + q.2) - g (ρ + q.1, σ) - B * q.2| +
          |g (ρ + q.1, σ) - g (ρ, σ) - A * q.1| := abs_add_le _ _
    _ ≤ (ε / 2) * ‖q‖ + (ε / 2) * ‖q‖ := add_le_add hterm_s hterm_r
    _ = ε * ‖q‖ := by ring

private lemma hasDerivAt_implicit_curve {g₀ : ℝ × ℝ → ℝ} {σ : ℝ → ℝ} {r₀ A B : ℝ}
    (hf : HasFDerivAt g₀
      (A • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ) (r₀, σ r₀))
    (hB : B ≠ 0) (hcont : ContinuousAt σ r₀) (hconst : ∀ᶠ r in 𝓝 r₀, g₀ (r, σ r) = g₀ (r₀, σ r₀)) :
    HasDerivAt σ (-A / B) r₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhds]
  intro ε hε
  have hB_abs : 0 < |B| := abs_pos.mpr hB
  let ε₁ : ℝ := min (|B| / 2) (|B| ^ 2 * ε / (4 * (|A| + |B| + 1)))
  have hε₁ : 0 < ε₁ := lt_min (by positivity) (by positivity)
  obtain ⟨η, hη, hη_ball⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hf)) hε₁)
  have hσ_near : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), |σ (r₀ + h) - σ r₀| < η / 2 := by
    have h1 : Tendsto (fun h : ℝ ↦ σ (r₀ + h)) (𝓝 0) (𝓝 (σ r₀)) :=
      hcont.tendsto.comp
        (by simpa [Function.id_def] using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add r₀)
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp h1 (η / 2) (by linarith)
  have hconst_h : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), g₀ (r₀ + h, σ (r₀ + h)) = g₀ (r₀, σ r₀) := by
    have h1 : Tendsto (fun h : ℝ ↦ r₀ + h) (𝓝 0) (𝓝 r₀) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_add r₀
    exact h1.eventually hconst
  have hh_near : ∀ᶠ h : ℝ in 𝓝 (0 : ℝ), |h| < η / 2 := by
    simpa [Real.dist_eq] using Metric.tendsto_nhds.mp (tendsto_id (x := 𝓝 (0 : ℝ)))
      (η / 2) (by linarith)
  obtain ⟨δ, hδ, hδ_spec⟩ := Metric.eventually_nhds_iff.mp
    (hσ_near.and (hconst_h.and hh_near))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ, hδ, fun h hh_lt hh_ne ↦ ?_⟩
  obtain ⟨hk_lt, hEq, hh_lt2⟩ := hδ_spec (by simpa using hh_lt)
  let k : ℝ := σ (r₀ + h) - σ r₀
  let q : ℝ × ℝ := (h, k)
  have hq_norm : ‖q‖ < η := by
    rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨by linarith, by linarith⟩
  have hpair_eq : (r₀, σ r₀) + q = (r₀ + h, σ (r₀ + h)) := by
    ext <;> simp [q, k]
  have hdist_lt : dist ((r₀, σ r₀) + q) (r₀, σ r₀) < η := by
    rw [dist_eq_norm, add_sub_cancel_left]
    exact hq_norm
  have h1 := hη_ball hdist_lt
  rw [add_sub_cancel_left, hpair_eq, Real.norm_eq_abs] at h1
  have hlin_bound : |A * h + B * k| ≤ ε₁ * (|h| + |k|) := by
    have hrew : g₀ (r₀ + h, σ (r₀ + h)) - g₀ (r₀, σ r₀) -
        ((A • ContinuousLinearMap.fst ℝ ℝ ℝ + B • ContinuousLinearMap.snd ℝ ℝ ℝ) q) =
        -(A * h + B * k) := by
      rw [hEq]
      simp only [add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, q]
      ring
    rw [hrew, abs_neg] at h1
    have hq_le_sum : ‖q‖ ≤ |h| + |k| := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    exact h1.trans (mul_le_mul_of_nonneg_left hq_le_sum hε₁.le)
  have hlin_half : |A * h + B * k| ≤ (|B| / 2) * (|h| + |k|) :=
    hlin_bound.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hk_le_h : |k| ≤ ((2 * |A| + |B|) / |B|) * |h| := by
    have hrev : |B| * |k| - |A| * |h| ≤ |A * h + B * k| := by
      have htri := abs_sub_abs_le_abs_sub (B * k) (-(A * h))
      rw [abs_mul, abs_neg, abs_mul, sub_neg_eq_add, add_comm (B * k)] at htri
      exact htri
    have h2 : |B| * |k| ≤ (2 * |A| + |B|) * |h| := by linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hB_abs, mul_comm |k| |B|]
    exact h2
  have hsum_le : |h| + |k| ≤ (2 * (|A| + |B| + 1) / |B|) * |h| := by
    have h2 : 1 + (2 * |A| + |B|) / |B| ≤ 2 * (|A| + |B| + 1) / |B| := by
      rw [one_add_div hB_abs.ne', div_le_div_iff₀ hB_abs hB_abs]
      nlinarith
    calc |h| + |k| ≤ (1 + (2 * |A| + |B|) / |B|) * |h| := by linarith
      _ ≤ (2 * (|A| + |B| + 1) / |B|) * |h| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  rw [Real.dist_eq, smul_eq_mul]
  have hquot : |h⁻¹ * k - -A / B| = |A * h + B * k| / (|B| * |h|) := by
    have hh_ne' : h ≠ 0 := hh_ne
    have heq : h⁻¹ * k - -A / B = (A * h + B * k) / (B * h) := by
      field_simp [hh_ne', hB]
      ring
    rw [heq, abs_div, abs_mul]
  rw [hquot]
  have hh_abs_pos : 0 < |h| := abs_pos.mpr hh_ne
  have h_half : |A * h + B * k| / (|B| * |h|) ≤ ε / 2 := by
    calc |A * h + B * k| / (|B| * |h|)
        ≤ (ε₁ * (|h| + |k|)) / (|B| * |h|) := div_le_div_of_nonneg_right hlin_bound (by positivity)
      _ ≤ ((|B| ^ 2 * ε / (4 * (|A| + |B| + 1))) *
            ((2 * (|A| + |B| + 1) / |B|) * |h|)) / (|B| * |h|) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact mul_le_mul (min_le_right _ _) hsum_le (by positivity) (by positivity)
      _ = ε / 2 := by
          field_simp [hB_abs.ne', hh_abs_pos.ne', (by positivity : |A| + |B| + 1 ≠ 0)]
          ring
  linarith

private lemma exists_unique_sigma_of_gt_one {lam t ρ y : ℝ}
    (hlam : 1 < lam) (ht : 0 < t) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hy0 : 0 < y) (hy_top : y < Real.mittagLefflerOne ρ (-t ^ ρ)) :
    ∃! σ : ℝ, 0 < σ ∧ Real.mittagLefflerOne ρ (-lam ^ σ * t ^ ρ) = y := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  let f : ℝ → ℝ := fun s ↦ Real.mittagLefflerOne ρ (-lam ^ s * t ^ ρ)
  have hf_anti : StrictAnti f := strictAnti_mittagLefflerOne_sigma_of_gt_one hlam ht hρ0 hρ1.le
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_mittagLefflerOne_sigma_chain hlam0 ht hρ0 s).continuousAt
  have hf0 : f 0 = Real.mittagLefflerOne ρ (-t ^ ρ) := by simp [f]
  obtain ⟨S₀, hS₀_spec⟩ := Metric.tendsto_atTop.mp
    (tendsto_mittagLefflerOne_sigma_atTop_of_gt_one hlam ht hρ0 hρ1) (y / 2) (half_pos hy0)
  let S : ℝ := max S₀ 1
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfS : f S < y := by
    have h1 := hS₀_spec S (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at h1
    linarith [(abs_lt.mp h1).2]
  obtain ⟨σ, hσ_icc, hσ_eq⟩ := intermediate_value_Icc' hS_pos.le hf_cont.continuousOn
    ⟨hfS.le, hf0 ▸ hy_top.le⟩
  have hσ_pos : 0 < σ := by
    rcases eq_or_lt_of_le hσ_icc.1 with rfl | hlt
    · linarith [hf0]
    · exact hlt
  exact ⟨σ, ⟨hσ_pos, hσ_eq⟩, fun σ' ⟨_, hσ'⟩ ↦ hf_anti.injective (hσ'.trans hσ_eq.symm)⟩

private lemma exists_unique_sigma_of_lt_one {lam t ρ y : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (ht : 0 < t) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hy_bot : Real.mittagLefflerOne ρ (-t ^ ρ) < y) (hy1 : y < 1) :
    ∃! σ : ℝ, 0 < σ ∧ Real.mittagLefflerOne ρ (-lam ^ σ * t ^ ρ) = y := by
  let f : ℝ → ℝ := fun s ↦ Real.mittagLefflerOne ρ (-lam ^ s * t ^ ρ)
  have hf_mono : StrictMono f :=
    strictMono_mittagLefflerOne_sigma_of_lt_one hlam0 hlam1 ht hρ0 hρ1.le
  have hf_cont : Continuous f :=
    continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_mittagLefflerOne_sigma_chain hlam0 ht hρ0 s).continuousAt
  have hf0 : f 0 = Real.mittagLefflerOne ρ (-t ^ ρ) := by simp [f]
  obtain ⟨S₀, hS₀_spec⟩ := Metric.tendsto_atTop.mp
    (tendsto_mittagLefflerOne_sigma_atTop_of_lt_one (t := t) hlam0 hlam1 hρ0) ((1 - y) / 2)
    (by linarith)
  let S : ℝ := max S₀ 1
  have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfS : y < f S := by
    have h1 := hS₀_spec S (le_max_left _ _)
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).1]
  obtain ⟨σ, hσ_icc, hσ_eq⟩ := intermediate_value_Icc hS_pos.le hf_cont.continuousOn
    ⟨hf0 ▸ hy_bot.le, hfS.le⟩
  have hσ_pos : 0 < σ := by
    rcases eq_or_lt_of_le hσ_icc.1 with rfl | hlt
    · linarith [hf0]
    · exact hlt
  exact ⟨σ, ⟨hσ_pos, hσ_eq⟩, fun σ' ⟨_, hσ'⟩ ↦ hf_mono.injective (hσ'.trans hσ_eq.symm)⟩

private lemma continuousOn_implicit_sigma_of_gt_one {lam t ρa ρb y : ℝ}
    (hlam : 1 < lam) (ht : 0 < t) (hρa0 : 0 < ρa) (hρab : ρa ≤ ρb) (hρb1 : ρb < 1)
    (hy0 : 0 < y) (hy_top : ∀ ρ ∈ Set.Icc ρa ρb, y < Real.mittagLefflerOne ρ (-t ^ ρ)) :
    ∃ σ_fn : ℝ → ℝ,
      (∀ ρ ∈ Set.Icc ρa ρb, 0 < σ_fn ρ ∧ Real.mittagLefflerOne ρ (-lam ^ σ_fn ρ * t ^ ρ) = y) ∧
      ContinuousOn σ_fn (Set.Icc ρa ρb) := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  choose σ_fn hσ_pos hσ_eq using fun ρ (hρ : ρ ∈ Set.Icc ρa ρb) ↦
    (exists_unique_sigma_of_gt_one hlam ht (hρa0.trans_le hρ.1) (hρ.2.trans_lt hρb1) hy0
      (hy_top ρ hρ)).exists
  let σ_ext : ℝ → ℝ := fun ρ ↦ if hρ : ρ ∈ Set.Icc ρa ρb then σ_fn ρ hρ else 1
  refine ⟨σ_ext, fun ρ hρ ↦ ?_, ?_⟩
  · dsimp only [σ_ext]
    rw [dite_eq_left]
    · exact ⟨hσ_pos ρ hρ, hσ_eq ρ hρ⟩
    · exact hρ
  · obtain ⟨_, _, C₂, hC₂, hbound⟩ :=
      Real.exists_two_sided_mittagLefflerOne_neg_bound hρa0 hρab hρb1
    have hG_cont : ContinuousOn (fun r : ℝ ↦ Real.Gamma (1 - r)) (Set.Icc ρa ρb) := fun r hr ↦
      ((Real.differentiableAt_Gamma fun k _ ↦ by
        simp only [Pi.sub_apply, id_eq] at *
        linarith [hr.2, hρb1, Nat.cast_nonneg (α := ℝ) k]).comp r
        ((differentiableAt_const 1).sub (differentiableAt_id))).continuousAt.continuousWithinAt
    obtain ⟨rG, hrG, hG_min⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr hρab) hG_cont
    let G_min : ℝ := Real.Gamma (1 - rG)
    have hG_min_pos : 0 < G_min := Real.Gamma_pos_of_pos (by linarith [hrG.2, hρb1])
    have ht_cont : ContinuousOn (fun r : ℝ ↦ t ^ r) (Set.Icc ρa ρb) :=
      (continuous_const.rpow continuous_id fun _ ↦ Or.inl ht.ne').continuousOn
    obtain ⟨rt, hrt, ht_min⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr hρab) ht_cont
    let t_min : ℝ := t ^ rt
    have ht_min_pos : 0 < t_min := Real.rpow_pos_of_pos ht rt
    have hlim_S : Tendsto (fun S : ℝ ↦ C₂ / (G_min * (lam ^ S * t_min))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (((tendsto_rpow_atTop_of_base_gt_one lam hlam).atTop_mul_const ht_min_pos).const_mul_atTop
          hG_min_pos)
    obtain ⟨S₀, hS₀_spec⟩ := Metric.tendsto_atTop.mp hlim_S (y / 2) (half_pos hy0)
    let S : ℝ := max S₀ 1
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hσ_le_S : ∀ ρ ∈ Set.Icc ρa ρb, σ_ext ρ ∈ Set.Icc (0 : ℝ) S := by
      intro ρ hρ
      have hpos : 0 < σ_ext ρ := by
        dsimp only [σ_ext]; rw [dite_eq_left]; exact hσ_pos ρ hρ
      have heq : Real.mittagLefflerOne ρ (-lam ^ σ_ext ρ * t ^ ρ) = y := by
        dsimp only [σ_ext]; rw [dite_eq_left]; exact hσ_eq ρ hρ
      refine ⟨hpos.le, le_of_not_gt fun hgt ↦ ?_⟩
      have hml_S : Real.mittagLefflerOne ρ (-lam ^ S * t ^ ρ) < y := by
        have hX_pos : 0 < lam ^ S * t ^ ρ :=
          mul_pos (Real.rpow_pos_of_pos hlam0 S) (Real.rpow_pos_of_pos ht ρ)
        have hup := (hbound ρ hρ (lam ^ S * t ^ ρ) hX_pos.le).2
        rw [neg_mul]
        have h1 := hS₀_spec S (le_max_left _ _)
        rw [Real.dist_eq, sub_zero] at h1
        have h2 : C₂ / (Real.Gamma (1 - ρ) * (1 + lam ^ S * t ^ ρ)) ≤
            C₂ / (G_min * (lam ^ S * t_min)) := by
          refine div_le_div_of_nonneg_left hC₂.le (by positivity) ?_
          have hG1 : G_min ≤ Real.Gamma (1 - ρ) := hG_min hρ
          have ht1 : t_min ≤ t ^ ρ := ht_min hρ
          have hlamS_pos : 0 < lam ^ S := Real.rpow_pos_of_pos hlam0 S
          nlinarith [mul_pos hG_min_pos hlamS_pos]
        linarith [(abs_lt.mp h1).2]
      have hanti := strictAnti_mittagLefflerOne_sigma_of_gt_one hlam ht
        (hρa0.trans_le hρ.1) (hρ.2.trans_lt hρb1).le hgt
      linarith
    intro ρ hρ
    refine tendsto_iff_seq_tendsto.mpr fun u hu ↦ ?_
    obtain ⟨hu_lim, hu_ev⟩ := tendsto_nhdsWithin_iff.mp hu
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hu_ev
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hns.eventually (eventually_ge_atTop N₀))
    let ns' : ℕ → ℕ := fun n ↦ ns (n + N₁)
    have hns' : Tendsto ns' atTop atTop := hns.comp (tendsto_add_atTop_nat N₁)
    have hmem' : ∀ n : ℕ, u (ns' n) ∈ Set.Icc ρa ρb := fun n ↦
      hN₀ (ns (n + N₁)) (hN₁ (n + N₁) (Nat.le_add_left N₁ n))
    obtain ⟨s, _, φ, hφ_mono, hφ_lim⟩ :=
      isCompact_Icc.tendsto_subseq fun n ↦ hσ_le_S (u (ns' n)) (hmem' n)
    refine ⟨fun n ↦ φ n + N₁, ?_⟩
    let F : ℝ × ℝ → ℝ := fun p ↦ Real.mittagLefflerOne p.1 (-lam ^ p.2 * t ^ p.1)
    have hF_at : ContinuousAt F (ρ, s) :=
      (continuousOn_mittagLefflerOne_pair.comp (s := Set.Ioi (0 : ℝ) ×ˢ Set.univ)
        (continuous_fst.prodMk
          (((continuous_const.rpow continuous_snd fun _ ↦ Or.inl hlam0.ne').neg).mul
            (continuous_const.rpow continuous_fst fun _ ↦ Or.inl ht.ne'))).continuousOn
        (fun _ hp ↦ ⟨hp.1, trivial⟩)).continuousAt
        (IsOpen.mem_nhds (isOpen_Ioi.prod isOpen_univ)
          ⟨Set.mem_Ioi.mpr (hρa0.trans_le hρ.1), trivial⟩)
    have hu_sub : Tendsto (fun n ↦ u (ns' (φ n))) atTop (𝓝 ρ) :=
      (hu_lim.comp hns').comp hφ_mono.tendsto_atTop
    have hF_lim : Tendsto (fun n ↦ F (u (ns' (φ n)), σ_ext (u (ns' (φ n))))) atTop (𝓝 (F (ρ, s))) :=
      hF_at.tendsto.comp (hu_sub.prodMk_nhds hφ_lim)
    have hF_const : (fun n ↦ F (u (ns' (φ n)), σ_ext (u (ns' (φ n))))) = fun _ ↦ y := by
      ext n
      have hmem := hmem' (φ n)
      dsimp only [F, σ_ext]; rw [dite_eq_left]; exact hσ_eq _ hmem
    rw [hF_const] at hF_lim
    have hval : F (ρ, s) = y := tendsto_nhds_unique hF_lim tendsto_const_nhds
    have heq_ρ : F (ρ, σ_ext ρ) = y := by
      dsimp only [F, σ_ext]; rw [dite_eq_left]; exact hσ_eq ρ hρ
    have hs_eq : s = σ_ext ρ :=
      (strictAnti_mittagLefflerOne_sigma_of_gt_one hlam ht
        (hρa0.trans_le hρ.1) (hρ.2.trans_lt hρb1).le).injective (hval.trans heq_ρ.symm)
    simpa [Function.comp_def, ns', hs_eq] using hφ_lim

private lemma continuousOn_implicit_sigma_of_lt_one {lam t ρa ρb y : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (ht : 0 < t)
    (hρa0 : 0 < ρa) (hρab : ρa ≤ ρb) (hρb1 : ρb < 1)
    (hy_bot : ∀ ρ ∈ Set.Icc ρa ρb, Real.mittagLefflerOne ρ (-t ^ ρ) < y) (hy1 : y < 1) :
    ∃ σ_fn : ℝ → ℝ,
      (∀ ρ ∈ Set.Icc ρa ρb, 0 < σ_fn ρ ∧ Real.mittagLefflerOne ρ (-lam ^ σ_fn ρ * t ^ ρ) = y) ∧
      ContinuousOn σ_fn (Set.Icc ρa ρb) := by
  choose σ_fn hσ_pos hσ_eq using fun ρ (hρ : ρ ∈ Set.Icc ρa ρb) ↦
    (exists_unique_sigma_of_lt_one hlam0 hlam1 ht (hρa0.trans_le hρ.1) (hρ.2.trans_lt hρb1)
      (hy_bot ρ hρ) hy1).exists
  let σ_ext : ℝ → ℝ := fun ρ ↦ if hρ : ρ ∈ Set.Icc ρa ρb then σ_fn ρ hρ else 1
  refine ⟨σ_ext, fun ρ hρ ↦ ?_, ?_⟩
  · dsimp only [σ_ext]
    rw [dite_eq_left]
    · exact ⟨hσ_pos ρ hρ, hσ_eq ρ hρ⟩
    · exact hρ
  · obtain ⟨m, hm_pos, hm_bound⟩ := real_Gamma_lower_bound_ge_one'
    let w : ℕ → ℝ := fun n ↦ 1 / (m * Real.Gamma (ρa * ((n : ℝ) + 1) + 1))
    have hw_sum : Summable w := by
      have hsum_c := Complex.summable_pow_div_norm_Gamma
        (by simp [hρa0] : 0 < (ρa : ℂ).re) ((ρa + 1 : ℝ) : ℂ) zero_le_one
      refine (hsum_c.mul_left (1 / m)).congr fun n ↦ ?_
      dsimp only [w]
      rw [show (ρa : ℂ) * (n : ℂ) + ((ρa + 1 : ℝ) : ℂ) =
        ((ρa * ((n : ℝ) + 1) + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.Gamma_ofReal, Complex.norm_real,
        Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by positivity)).le, one_pow]
      ring
    let M₀ : ℝ := ∑' n : ℕ, w n
    have hM₀_nonneg : 0 ≤ M₀ := tsum_nonneg fun n ↦ by dsimp only [w]; positivity
    have hml_near_one : ∀ ρ ∈ Set.Icc ρa ρb, ∀ X ∈ Set.Icc (0 : ℝ) 1,
        1 - M₀ * X ≤ Real.mittagLefflerOne ρ (-X) := by
      intro ρ hρ X hX
      have hρ0 : 0 < ρ := hρa0.trans_le hρ.1
      have hsum_all := Real.hasSum_mittagLeffler hρ0 1 (-X)
      have htail_bound : ∀ n : ℕ,
          ‖(-X) ^ (n + 1) / Real.Gamma (ρ * ((n + 1 : ℕ) : ℝ) + 1)‖ ≤ X * w n := by
        intro n
        have hy_ge1 : 1 ≤ ρa * ((n : ℝ) + 1) + 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
        have hyx : ρa * ((n : ℝ) + 1) + 1 ≤ ρ * ((n : ℝ) + 1) + 1 := by
          nlinarith [hρ.1, Nat.cast_nonneg (α := ℝ) n]
        have hΓ_low : m * Real.Gamma (ρa * ((n : ℝ) + 1) + 1) ≤
            Real.Gamma (ρ * ((n : ℝ) + 1) + 1) := hm_bound hy_ge1 hyx
        have hden_pos : 0 < m * Real.Gamma (ρa * ((n : ℝ) + 1) + 1) :=
          mul_pos hm_pos (Real.Gamma_pos_of_pos (by positivity))
        rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg hX.1,
          abs_of_pos (Real.Gamma_pos_of_pos (by positivity)), Nat.cast_add, Nat.cast_one]
        calc X ^ (n + 1) / Real.Gamma (ρ * ((n : ℝ) + 1) + 1)
            ≤ X / Real.Gamma (ρ * ((n : ℝ) + 1) + 1) :=
              div_le_div_of_nonneg_right
                ((pow_le_pow_of_le_one hX.1 hX.2 (Nat.le_add_left 1 n)).trans_eq (pow_one X))
                (Real.Gamma_pos_of_pos (by positivity)).le
          _ ≤ X / (m * Real.Gamma (ρa * ((n : ℝ) + 1) + 1)) :=
              div_le_div_of_nonneg_left hX.1 hden_pos hΓ_low
          _ = X * w n := by dsimp only [w]; ring
      have htail_sum : Summable (fun n : ℕ ↦
          (-X) ^ (n + 1) / Real.Gamma (ρ * ((n + 1 : ℕ) : ℝ) + 1)) :=
        Summable.of_norm_bounded (hw_sum.mul_left X) htail_bound
      have htsum_le : |∑' n : ℕ, (-X) ^ (n + 1) / Real.Gamma (ρ * ((n + 1 : ℕ) : ℝ) + 1)| ≤
          M₀ * X := by
        calc |∑' n : ℕ, (-X) ^ (n + 1) / Real.Gamma (ρ * ((n + 1 : ℕ) : ℝ) + 1)|
            ≤ ∑' n : ℕ, ‖(-X) ^ (n + 1) / Real.Gamma (ρ * ((n + 1 : ℕ) : ℝ) + 1)‖ :=
              norm_tsum_le_tsum_norm htail_sum.norm
          _ ≤ ∑' n : ℕ, X * w n :=
              Summable.tsum_le_tsum htail_bound htail_sum.norm (hw_sum.mul_left X)
          _ = M₀ * X := by rw [tsum_mul_left]; ring
      rw [Real.mittagLefflerOne_def, ← hsum_all.tsum_eq, hsum_all.summable.tsum_eq_zero_add]
      simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, Real.Gamma_one, div_one]
      linarith [(abs_le.mp htsum_le).1]
    have ht_cont : ContinuousOn (fun r : ℝ ↦ t ^ r) (Set.Icc ρa ρb) :=
      (continuous_const.rpow continuous_id fun _ ↦ Or.inl ht.ne').continuousOn
    obtain ⟨rt, hrt, ht_max⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr hρab) ht_cont
    let T_max : ℝ := t ^ rt
    have hT_max_pos : 0 < T_max := Real.rpow_pos_of_pos ht rt
    let ε_X : ℝ := min 1 ((1 - y) / (2 * (M₀ + 1)))
    have hε_X : 0 < ε_X := lt_min zero_lt_one (by positivity)
    have hinv_gt1 : 1 < lam⁻¹ := one_lt_inv₀ hlam0 |>.mpr hlam1
    have hlim_lam : Tendsto (fun S : ℝ ↦ lam ^ S * T_max) atTop (𝓝 0) := by
      have h1 : Tendsto (fun S : ℝ ↦ ((lam⁻¹) ^ S)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_rpow_atTop_of_base_gt_one lam⁻¹ hinv_gt1)
      rw [show (fun S : ℝ ↦ lam ^ S * T_max) = (fun S : ℝ ↦ ((lam⁻¹) ^ S)⁻¹ * T_max) from by
        ext S; rw [Real.inv_rpow hlam0.le, inv_inv]]
      simpa using h1.mul_const T_max
    obtain ⟨S₀, hS₀_spec⟩ := Metric.tendsto_atTop.mp hlim_lam (ε_X / 2) (half_pos hε_X)
    let S : ℝ := max S₀ 1
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hσ_le_S : ∀ ρ ∈ Set.Icc ρa ρb, σ_ext ρ ∈ Set.Icc (0 : ℝ) S := by
      intro ρ hρ
      have hpos : 0 < σ_ext ρ := by
        dsimp only [σ_ext]; rw [dite_eq_left]; exact hσ_pos ρ hρ
      have heq : Real.mittagLefflerOne ρ (-lam ^ σ_ext ρ * t ^ ρ) = y := by
        dsimp only [σ_ext]; rw [dite_eq_left]; exact hσ_eq ρ hρ
      refine ⟨hpos.le, le_of_not_gt fun hgt ↦ ?_⟩
      have hX_le : lam ^ S * t ^ ρ ≤ ε_X := by
        have h1 := hS₀_spec S (le_max_left _ _)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
        have h2 : lam ^ S * t ^ ρ ≤ lam ^ S * T_max :=
          mul_le_mul_of_nonneg_left (ht_max hρ) (Real.rpow_nonneg hlam0.le S)
        linarith
      have hml_S : y < Real.mittagLefflerOne ρ (-lam ^ S * t ^ ρ) := by
        have hlow := hml_near_one ρ hρ (lam ^ S * t ^ ρ)
          ⟨by positivity, hX_le.trans (min_le_left _ _)⟩
        rw [neg_mul]
        have hM_le : M₀ * (lam ^ S * t ^ ρ) ≤ (1 - y) / 2 := by
          calc M₀ * (lam ^ S * t ^ ρ) ≤ (M₀ + 1) * ε_X :=
                mul_le_mul (by linarith) hX_le (by positivity) (by positivity)
            _ ≤ (M₀ + 1) * ((1 - y) / (2 * (M₀ + 1))) :=
                mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
            _ = (1 - y) / 2 := by field_simp [(by positivity : M₀ + 1 ≠ 0)]
        linarith
      have hmono := strictMono_mittagLefflerOne_sigma_of_lt_one hlam0 hlam1 ht
        (hρa0.trans_le hρ.1) (hρ.2.trans_lt hρb1).le hgt
      linarith
    intro ρ hρ
    refine tendsto_iff_seq_tendsto.mpr fun u hu ↦ ?_
    obtain ⟨hu_lim, hu_ev⟩ := tendsto_nhdsWithin_iff.mp hu
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hu_ev
    refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hns.eventually (eventually_ge_atTop N₀))
    let ns' : ℕ → ℕ := fun n ↦ ns (n + N₁)
    have hns' : Tendsto ns' atTop atTop := hns.comp (tendsto_add_atTop_nat N₁)
    have hmem' : ∀ n : ℕ, u (ns' n) ∈ Set.Icc ρa ρb := fun n ↦
      hN₀ (ns (n + N₁)) (hN₁ (n + N₁) (Nat.le_add_left N₁ n))
    obtain ⟨s, _, φ, hφ_mono, hφ_lim⟩ :=
      isCompact_Icc.tendsto_subseq fun n ↦ hσ_le_S (u (ns' n)) (hmem' n)
    refine ⟨fun n ↦ φ n + N₁, ?_⟩
    let F : ℝ × ℝ → ℝ := fun p ↦ Real.mittagLefflerOne p.1 (-lam ^ p.2 * t ^ p.1)
    have hF_at : ContinuousAt F (ρ, s) :=
      (continuousOn_mittagLefflerOne_pair.comp (s := Set.Ioi (0 : ℝ) ×ˢ Set.univ)
        (continuous_fst.prodMk
          (((continuous_const.rpow continuous_snd fun _ ↦ Or.inl hlam0.ne').neg).mul
            (continuous_const.rpow continuous_fst fun _ ↦ Or.inl ht.ne'))).continuousOn
        (fun _ hp ↦ ⟨hp.1, trivial⟩)).continuousAt
        (IsOpen.mem_nhds (isOpen_Ioi.prod isOpen_univ)
          ⟨Set.mem_Ioi.mpr (hρa0.trans_le hρ.1), trivial⟩)
    have hu_sub : Tendsto (fun n ↦ u (ns' (φ n))) atTop (𝓝 ρ) :=
      (hu_lim.comp hns').comp hφ_mono.tendsto_atTop
    have hF_lim : Tendsto (fun n ↦ F (u (ns' (φ n)), σ_ext (u (ns' (φ n))))) atTop (𝓝 (F (ρ, s))) :=
      hF_at.tendsto.comp (hu_sub.prodMk_nhds hφ_lim)
    have hF_const : (fun n ↦ F (u (ns' (φ n)), σ_ext (u (ns' (φ n))))) = fun _ ↦ y := by
      ext n
      have hmem := hmem' (φ n)
      dsimp only [F, σ_ext]; rw [dite_eq_left]; exact hσ_eq _ hmem
    rw [hF_const] at hF_lim
    have hval : F (ρ, s) = y := tendsto_nhds_unique hF_lim tendsto_const_nhds
    have heq_ρ : F (ρ, σ_ext ρ) = y := by
      dsimp only [F, σ_ext]; rw [dite_eq_left]; exact hσ_eq ρ hρ
    have hs_eq : s = σ_ext ρ :=
      (strictMono_mittagLefflerOne_sigma_of_lt_one hlam0 hlam1 ht
        (hρa0.trans_le hρ.1) (hρ.2.trans_lt hρb1).le).injective (hval.trans heq_ρ.symm)
    simpa [Function.comp_def, ns', hs_eq] using hφ_lim

private lemma strictAntiOn_implicit_curve_of_gt_one {lam t₀ t₁ ρa ρb y₁ : ℝ}
    (hlam : 1 < lam) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (hρa0 : 0 < ρa) (hρab : ρa ≤ ρb) (hρb1 : ρb < 1)
    (hjac : ∀ {ρ σ : ℝ}, ρ ∈ Set.Icc ρa ρb → 0 < inverseJacobianDet lam t₀ t₁ ρ σ)
    (hy₁_pos : 0 < y₁) (hy₁_top : ∀ ρ ∈ Set.Icc ρa ρb, y₁ < Real.mittagLefflerOne ρ (-t₁ ^ ρ)) :
    ∃ σ_fn : ℝ → ℝ,
      (∀ ρ ∈ Set.Icc ρa ρb, 0 < σ_fn ρ ∧ Real.mittagLefflerOne ρ (-lam ^ σ_fn ρ * t₁ ^ ρ) = y₁) ∧
      ContinuousOn σ_fn (Set.Icc ρa ρb) ∧
      StrictAntiOn (fun ρ : ℝ ↦ Real.mittagLefflerOne ρ (-lam ^ σ_fn ρ * t₀ ^ ρ))
        (Set.Icc ρa ρb) := by
  have hlam0 : 0 < lam := zero_lt_one.trans hlam
  obtain ⟨σ_fn, hσ_prop, hσ_cont⟩ :=
    continuousOn_implicit_sigma_of_gt_one hlam ht₁ hρa0 hρab hρb1 hy₁_pos hy₁_top
  refine ⟨σ_fn, hσ_prop, hσ_cont, ?_⟩
  let g₀ : ℝ × ℝ → ℝ := fun p ↦ Real.mittagLefflerOne p.1 (-lam ^ p.2 * t₀ ^ p.1)
  let ψ : ℝ → ℝ := fun ρ ↦ g₀ (ρ, σ_fn ρ)
  have hψ_cont : ContinuousOn ψ (Set.Icc ρa ρb) := by
    refine continuousOn_mittagLefflerOne_pair.comp
      (continuousOn_id.prodMk
        (((continuous_const.rpow continuous_snd fun _ ↦ Or.inl hlam0.ne').comp_continuousOn
          (continuousOn_id.prodMk hσ_cont)).neg.mul
          (continuous_const.rpow continuous_id fun _ ↦ Or.inl ht₀.ne').continuousOn)) ?_
    intro ρ hρ
    exact ⟨Set.mem_Ioi.mpr (hρa0.trans_le hρ.1), trivial⟩
  refine strictAntiOn_of_deriv_neg (convex_Icc ρa ρb) hψ_cont fun ρ hρ ↦ ?_
  rw [interior_Icc] at hρ
  have hρ_icc : ρ ∈ Set.Icc ρa ρb := ⟨hρ.1.le, hρ.2.le⟩
  have hρ0 : 0 < ρ := hρa0.trans hρ.1
  have hρ1 : ρ ≤ 1 := (hρ.2.trans hρb1).le
  let A₀ : ℝ := deriv (fun r : ℝ ↦ Real.mittagLefflerOne r (-lam ^ σ_fn ρ * t₀ ^ r)) ρ
  let B₀ : ℝ := deriv (fun s : ℝ ↦ Real.mittagLefflerOne ρ (-lam ^ s * t₀ ^ ρ)) (σ_fn ρ)
  let A₁ : ℝ := deriv (fun r : ℝ ↦ Real.mittagLefflerOne r (-lam ^ σ_fn ρ * t₁ ^ r)) ρ
  let B₁ : ℝ := deriv (fun s : ℝ ↦ Real.mittagLefflerOne ρ (-lam ^ s * t₁ ^ ρ)) (σ_fn ρ)
  have hB₁_eq : B₁ = -(1 / ρ) * Real.mittagLeffler ρ ρ (-lam ^ σ_fn ρ * t₁ ^ ρ) *
      (lam ^ σ_fn ρ * Real.log lam * t₁ ^ ρ) :=
    (hasDerivAt_mittagLefflerOne_sigma_chain hlam0 ht₁ hρ0 (σ_fn ρ)).deriv
  have hB₁_neg : B₁ < 0 := by
    rw [hB₁_eq]
    have hml_pos : 0 < Real.mittagLeffler ρ ρ (-lam ^ σ_fn ρ * t₁ ^ ρ) := by
      rw [neg_mul]
      exact Real.mittagLeffler_neg_pos hρ0 hρ1 le_rfl
        (mul_nonneg (Real.rpow_nonneg hlam0.le _) (Real.rpow_nonneg ht₁.le _))
    have hlog_pos : 0 < Real.log lam := Real.log_pos hlam
    have hpos : 0 < (1 / ρ) * Real.mittagLeffler ρ ρ (-lam ^ σ_fn ρ * t₁ ^ ρ) *
        (lam ^ σ_fn ρ * Real.log lam * t₁ ^ ρ) := by positivity
    linarith
  have hσ_diff : HasDerivAt σ_fn (-A₁ / B₁) ρ := by
    refine hasDerivAt_implicit_curve (hasFDerivAt_ml_pair hlam0 ht₁ hρ0) hB₁_neg.ne
      (hσ_cont.continuousAt (Icc_mem_nhds hρ.1 hρ.2)) ?_
    filter_upwards [Ioo_mem_nhds hρ.1 hρ.2] with r hr
    exact ((hσ_prop r ⟨hr.1.le, hr.2.le⟩).2).trans ((hσ_prop ρ hρ_icc).2).symm
  have hcurve_diff : HasDerivAt (fun r : ℝ ↦ (r, σ_fn r)) (1, -A₁ / B₁) ρ :=
    (hasDerivAt_id ρ).prodMk hσ_diff
  have hψ_diff : HasDerivAt ψ (A₀ + B₀ * (-A₁ / B₁)) ρ := by
    have hc := HasFDerivAt.comp_hasDerivAt ρ
      (hasFDerivAt_ml_pair (σ := σ_fn ρ) hlam0 ht₀ hρ0) hcurve_diff
    convert hc using 1
    · rfl
    · simp only [add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one]
      ring
  rw [hψ_diff.deriv]
  have hquot_eq : A₀ + B₀ * (-A₁ / B₁) =
      inverseJacobianDet lam t₀ t₁ ρ (σ_fn ρ) / B₁ := by
    rw [inverseJacobianDet_def]
    change A₀ + B₀ * (-A₁ / B₁) = (A₀ * B₁ - B₀ * A₁) / B₁
    field_simp [hB₁_neg.ne]; ring
  rw [hquot_eq]
  exact div_neg_of_pos_of_neg (hjac hρ_icc) hB₁_neg

private lemma strictAntiOn_implicit_curve_of_lt_one {lam t₀ t₁ ρa ρb y₁ : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam < 1) (ht₀ : 0 < t₀) (ht₁ : 0 < t₁)
    (hρa0 : 0 < ρa) (hρab : ρa ≤ ρb) (hρb1 : ρb < 1)
    (hjac : ∀ {ρ σ : ℝ}, ρ ∈ Set.Icc ρa ρb → inverseJacobianDet lam t₀ t₁ ρ σ < 0)
    (hy₁_bot : ∀ ρ ∈ Set.Icc ρa ρb, Real.mittagLefflerOne ρ (-t₁ ^ ρ) < y₁) (hy₁_one : y₁ < 1) :
    ∃ σ_fn : ℝ → ℝ,
      (∀ ρ ∈ Set.Icc ρa ρb, 0 < σ_fn ρ ∧ Real.mittagLefflerOne ρ (-lam ^ σ_fn ρ * t₁ ^ ρ) = y₁) ∧
      ContinuousOn σ_fn (Set.Icc ρa ρb) ∧
      StrictAntiOn (fun ρ : ℝ ↦ Real.mittagLefflerOne ρ (-lam ^ σ_fn ρ * t₀ ^ ρ))
        (Set.Icc ρa ρb) := by
  obtain ⟨σ_fn, hσ_prop, hσ_cont⟩ :=
    continuousOn_implicit_sigma_of_lt_one hlam0 hlam1 ht₁ hρa0 hρab hρb1 hy₁_bot hy₁_one
  refine ⟨σ_fn, hσ_prop, hσ_cont, ?_⟩
  let g₀ : ℝ × ℝ → ℝ := fun p ↦ Real.mittagLefflerOne p.1 (-lam ^ p.2 * t₀ ^ p.1)
  let ψ : ℝ → ℝ := fun ρ ↦ g₀ (ρ, σ_fn ρ)
  have hψ_cont : ContinuousOn ψ (Set.Icc ρa ρb) := by
    refine continuousOn_mittagLefflerOne_pair.comp
      (continuousOn_id.prodMk
        (((continuous_const.rpow continuous_snd fun _ ↦ Or.inl hlam0.ne').comp_continuousOn
          (continuousOn_id.prodMk hσ_cont)).neg.mul
          (continuous_const.rpow continuous_id fun _ ↦ Or.inl ht₀.ne').continuousOn)) ?_
    intro ρ hρ
    exact ⟨Set.mem_Ioi.mpr (hρa0.trans_le hρ.1), trivial⟩
  refine strictAntiOn_of_deriv_neg (convex_Icc ρa ρb) hψ_cont fun ρ hρ ↦ ?_
  rw [interior_Icc] at hρ
  have hρ_icc : ρ ∈ Set.Icc ρa ρb := ⟨hρ.1.le, hρ.2.le⟩
  have hρ0 : 0 < ρ := hρa0.trans hρ.1
  have hρ1 : ρ ≤ 1 := (hρ.2.trans hρb1).le
  let A₀ : ℝ := deriv (fun r : ℝ ↦ Real.mittagLefflerOne r (-lam ^ σ_fn ρ * t₀ ^ r)) ρ
  let B₀ : ℝ := deriv (fun s : ℝ ↦ Real.mittagLefflerOne ρ (-lam ^ s * t₀ ^ ρ)) (σ_fn ρ)
  let A₁ : ℝ := deriv (fun r : ℝ ↦ Real.mittagLefflerOne r (-lam ^ σ_fn ρ * t₁ ^ r)) ρ
  let B₁ : ℝ := deriv (fun s : ℝ ↦ Real.mittagLefflerOne ρ (-lam ^ s * t₁ ^ ρ)) (σ_fn ρ)
  have hB₁_eq : B₁ = -(1 / ρ) * Real.mittagLeffler ρ ρ (-lam ^ σ_fn ρ * t₁ ^ ρ) *
      (lam ^ σ_fn ρ * Real.log lam * t₁ ^ ρ) :=
    (hasDerivAt_mittagLefflerOne_sigma_chain hlam0 ht₁ hρ0 (σ_fn ρ)).deriv
  have hB₁_pos : 0 < B₁ := by
    rw [hB₁_eq]
    have hml_pos : 0 < Real.mittagLeffler ρ ρ (-lam ^ σ_fn ρ * t₁ ^ ρ) := by
      rw [neg_mul]
      exact Real.mittagLeffler_neg_pos hρ0 hρ1 le_rfl
        (mul_nonneg (Real.rpow_nonneg hlam0.le _) (Real.rpow_nonneg ht₁.le _))
    have hlog_neg : Real.log lam < 0 := Real.log_neg hlam0 hlam1
    have hneg : -(1 / ρ) * Real.mittagLeffler ρ ρ (-lam ^ σ_fn ρ * t₁ ^ ρ) *
        (lam ^ σ_fn ρ * Real.log lam * t₁ ^ ρ) =
        (1 / ρ) * Real.mittagLeffler ρ ρ (-lam ^ σ_fn ρ * t₁ ^ ρ) *
          (lam ^ σ_fn ρ * (-Real.log lam) * t₁ ^ ρ) := by ring
    rw [hneg]
    have : 0 < -Real.log lam := neg_pos.mpr hlog_neg
    positivity
  have hσ_diff : HasDerivAt σ_fn (-A₁ / B₁) ρ := by
    refine hasDerivAt_implicit_curve (hasFDerivAt_ml_pair hlam0 ht₁ hρ0) hB₁_pos.ne'
      (hσ_cont.continuousAt (Icc_mem_nhds hρ.1 hρ.2)) ?_
    filter_upwards [Ioo_mem_nhds hρ.1 hρ.2] with r hr
    exact ((hσ_prop r ⟨hr.1.le, hr.2.le⟩).2).trans ((hσ_prop ρ hρ_icc).2).symm
  have hcurve_diff : HasDerivAt (fun r : ℝ ↦ (r, σ_fn r)) (1, -A₁ / B₁) ρ :=
    (hasDerivAt_id ρ).prodMk hσ_diff
  have hψ_diff : HasDerivAt ψ (A₀ + B₀ * (-A₁ / B₁)) ρ := by
    have hc := HasFDerivAt.comp_hasDerivAt ρ
      (hasFDerivAt_ml_pair (σ := σ_fn ρ) hlam0 ht₀ hρ0) hcurve_diff
    convert hc using 1
    · rfl
    · simp only [add_apply, smul_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one]
      ring
  rw [hψ_diff.deriv]
  have hquot_eq : A₀ + B₀ * (-A₁ / B₁) =
      inverseJacobianDet lam t₀ t₁ ρ (σ_fn ρ) / B₁ := by
    rw [inverseJacobianDet_def]
    change A₀ + B₀ * (-A₁ / B₁) = (A₀ * B₁ - B₀ * A₁) / B₁
    field_simp [hB₁_pos.ne']; ring
  rw [hquot_eq]
  exact div_neg_of_neg_of_pos (hjac hρ_icc) hB₁_pos

/-- **Theorem 2.7 (repaired Eqs. (2.5) and (2.7), `main.tex:293-298`,
`535-721`) for $\lambda_1 > 1$**: there exist $T_1 \ge 2$ and $c_0 > 1$ such that for all
$T \ge t_0 > c_0 t_1$ with $t_1 > T_1$:
1. a strong solution $(u, \rho, \sigma)$ with
   $(\rho, \sigma) \in [\rho_0, \rho_1] \times (0, \infty)$ exists if and only if
   $(d_0 / |\varphi_1|, d_1 / |\varphi_1|)$ lies in the curvilinear image of
   $[\rho_0, \rho_1] \times (0, \infty)$;
2. for $0 < y_1 = d_1 / |\varphi_1| < E_{\rho_1}(-t_1^{\rho_1})$, letting $\sigma_a, \sigma_b > 0$
   solve $E_{\rho_0}(-\lambda_1^{\sigma_a} t_1^{\rho_0}) = y_1$ and
   $E_{\rho_1}(-\lambda_1^{\sigma_b} t_1^{\rho_1}) = y_1$, a solution exists if and only if
   $E_{\rho_1}(-\lambda_1^{\sigma_b} t_0^{\rho_1}) \le d_0 / |\varphi_1| \le
   E_{\rho_0}(-\lambda_1^{\sigma_a} t_0^{\rho_0})$;
3. any solution $(u, \rho, \sigma)$ on $[\rho_0, \rho_1] \times (0, \infty)$ is globally unique. -/
theorem two_param_inverse_problem_unique_iff_gt_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ℕ ℝ H) {eigval : ℕ → ℝ}
    (heig : IsSpectralEigenvalues eigval) (hlam1 : 1 < eigval 0) (φ : H) (hφ0 : b.repr φ 0 ≠ 0)
    {ρ₀ ρ₁ : ℝ} (hρ₀0 : 0 < ρ₀) (hρ₀₁ : ρ₀ < ρ₁) (hρ₁1 : ρ₁ < 1) :
    ∃ T₁ ≥ 2, ∃ c₀ > 1, ∀ {T t₀ t₁ d₀ d₁ : ℝ},
      T₁ < t₁ → c₀ * t₁ < t₀ → t₀ ≤ T →
      ((∃ u ρ σ, ρ ∈ Set.Icc ρ₀ ρ₁ ∧ 0 < σ ∧
          IsTwoParamInverseSolution b eigval φ T t₀ t₁ d₀ d₁ u ρ σ ∧
          DifferentiableOn ℝ
            (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u s - u 0))
            (Set.Ioo 0 T)) ↔
        (∃ ρ ∈ Set.Icc ρ₀ ρ₁, ∃ σ : ℝ, 0 < σ ∧
          Real.mittagLefflerOne ρ (-(eigval 0) ^ σ * t₀ ^ ρ) = d₀ / |b.repr φ 0| ∧
          Real.mittagLefflerOne ρ (-(eigval 0) ^ σ * t₁ ^ ρ) = d₁ / |b.repr φ 0|)) ∧
      (∀ {y₁ : ℝ}, 0 < y₁ → y₁ < Real.mittagLefflerOne ρ₁ (-t₁ ^ ρ₁) →
        y₁ = d₁ / |b.repr φ 0| →
        ∃ σ_a σ_b : ℝ,
          0 < σ_a ∧ Real.mittagLefflerOne ρ₀ (-(eigval 0) ^ σ_a * t₁ ^ ρ₀) = y₁ ∧
          0 < σ_b ∧ Real.mittagLefflerOne ρ₁ (-(eigval 0) ^ σ_b * t₁ ^ ρ₁) = y₁ ∧
          ((∃ u ρ σ, ρ ∈ Set.Icc ρ₀ ρ₁ ∧ 0 < σ ∧
              IsTwoParamInverseSolution b eigval φ T t₀ t₁ d₀ d₁ u ρ σ ∧
              DifferentiableOn ℝ
                (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u s - u 0))
                (Set.Ioo 0 T)) ↔
            (Real.mittagLefflerOne ρ₁ (-(eigval 0) ^ σ_b * t₀ ^ ρ₁) ≤ d₀ / |b.repr φ 0| ∧
              d₀ / |b.repr φ 0| ≤ Real.mittagLefflerOne ρ₀ (-(eigval 0) ^ σ_a * t₀ ^ ρ₀)))) ∧
      ∀ {u₁ ρ₁' σ₁' u₂ ρ₂' σ₂'},
        ρ₁' ∈ Set.Icc ρ₀ ρ₁ → 0 < σ₁' →
        IsTwoParamInverseSolution b eigval φ T t₀ t₁ d₀ d₁ u₁ ρ₁' σ₁' →
        DifferentiableOn ℝ
          (MeasureTheory.riemannLiouvilleIntegral (1 - ρ₁') 0 (fun s ↦ u₁ s - u₁ 0))
          (Set.Ioo 0 T) →
        ρ₂' ∈ Set.Icc ρ₀ ρ₁ → 0 < σ₂' →
        IsTwoParamInverseSolution b eigval φ T t₀ t₁ d₀ d₁ u₂ ρ₂' σ₂' →
        DifferentiableOn ℝ
          (MeasureTheory.riemannLiouvilleIntegral (1 - ρ₂') 0 (fun s ↦ u₂ s - u₂ 0))
          (Set.Ioo 0 T) →
        ρ₁' = ρ₂' ∧ σ₁' = σ₂' ∧ Set.EqOn u₁ u₂ (Set.Icc 0 T) := by
  obtain ⟨T₁, hT₁, hanti_unit⟩ :=
    exists_threshold_strictAntiOn_mittagLefflerOne zero_lt_one zero_lt_one hρ₀0 (hρ₀₁.trans hρ₁1)
  obtain ⟨c₀, hc₀, hjac_all⟩ :=
    inverseJacobianDet_pos_of_gt_one hρ₀0 hρ₀₁.le hρ₁1
  refine ⟨T₁, hT₁, c₀, hc₀, fun {T t₀ t₁ d₀ d₁} ht₁ ht₀ ht₀T ↦ ?_⟩
  have hlam0 : 0 < eigval 0 := heig.pos 0
  have ht₁_pos : 0 < t₁ := by linarith
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (mul_pos (zero_lt_one.trans hc₀) ht₁_pos) ht₀.le
  have hT_pos : 0 < T := lt_of_lt_of_le ht₀_pos ht₀T
  have ht₁T : t₁ ≤ T := le_trans (by nlinarith) ht₀T
  have hφ_abs_pos : 0 < |b.repr φ 0| := abs_pos.mpr hφ0
  obtain ⟨_, hanti_t₁_raw⟩ := hanti_unit le_rfl ht₁.le
  have hanti_t₁ : StrictAntiOn (fun r : ℝ ↦ Real.mittagLefflerOne r (-t₁ ^ r)) (Set.Icc ρ₀ 1) := by
    simpa [Real.one_rpow, one_mul] using hanti_t₁_raw
  have hobs_iff : ∀ {u ρ σ},
      IsTwoParamInverseSolution b eigval φ T t₀ t₁ d₀ d₁ u ρ σ →
      DifferentiableOn ℝ
        (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u s - u 0))
        (Set.Ioo 0 T) →
      Real.mittagLefflerOne ρ (-(eigval 0) ^ σ * t₀ ^ ρ) = d₀ / |b.repr φ 0| ∧
      Real.mittagLefflerOne ρ (-(eigval 0) ^ σ * t₁ ^ ρ) = d₁ / |b.repr φ 0| := by
    intro u ρ σ hsol hdiff
    have h0 := abs_inner_basis_zero_isForwardSolution b heig φ hsol.1.1 hsol.1.2 hT_pos
      hsol.2.2.1 hdiff ⟨ht₀_pos.le, ht₀T⟩
    have h1 := abs_inner_basis_zero_isForwardSolution b heig φ hsol.1.1 hsol.1.2 hT_pos
      hsol.2.2.1 hdiff ⟨ht₁_pos.le, ht₁T⟩
    rw [hsol.2.2.2.1] at h0
    rw [hsol.2.2.2.2] at h1
    exact ⟨(eq_div_iff hφ_abs_pos.ne').mpr (by linarith),
      (eq_div_iff hφ_abs_pos.ne').mpr (by linarith)⟩
  have hex_iff : (∃ u ρ σ, ρ ∈ Set.Icc ρ₀ ρ₁ ∧ 0 < σ ∧
      IsTwoParamInverseSolution b eigval φ T t₀ t₁ d₀ d₁ u ρ σ ∧
      DifferentiableOn ℝ
        (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u s - u 0))
        (Set.Ioo 0 T)) ↔
      (∃ ρ ∈ Set.Icc ρ₀ ρ₁, ∃ σ : ℝ, 0 < σ ∧
        Real.mittagLefflerOne ρ (-(eigval 0) ^ σ * t₀ ^ ρ) = d₀ / |b.repr φ 0| ∧
        Real.mittagLefflerOne ρ (-(eigval 0) ^ σ * t₁ ^ ρ) = d₁ / |b.repr φ 0|) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨u, ρ, σ, hρ, hσ, hsol, hdiff⟩
      exact ⟨ρ, hρ, σ, hσ, hobs_iff hsol hdiff⟩
    · rintro ⟨ρ, hρ, σ, hσ, heq0, heq1⟩
      have hρ0 : 0 < ρ := hρ₀0.trans_le hρ.1
      have hρ1 : ρ < 1 := hρ.2.trans_lt hρ₁1
      let u : ℝ → H := forwardSeries b eigval φ ρ σ
      refine ⟨u, ρ, σ, hρ, hσ, ⟨⟨hρ0, hρ1⟩, hσ,
        forwardSeries_isForwardSolution b heig φ hρ0 hρ1, ?_, ?_⟩,
        forwardSeries_differentiableOn_riemannLiouvilleIntegral b heig φ hρ0 hρ1⟩
      · dsimp only [u]
        rw [forwardSeries_inner_basis b (fun i ↦ (heig.pos i).le) φ hρ0 hρ1 ht₀_pos.le 0, abs_mul]
        have hml_pos : 0 < Real.mittagLefflerOne ρ (-(eigval 0) ^ σ * t₀ ^ ρ) := by
          rw [Real.mittagLefflerOne_def, neg_mul]
          exact Real.mittagLeffler_neg_pos (β := 1) hρ0 hρ1.le hρ1.le
            (mul_nonneg (Real.rpow_nonneg hlam0.le σ) (Real.rpow_nonneg ht₀_pos.le ρ))
        rw [abs_of_pos hml_pos, heq0, mul_div_cancel₀ _ hφ_abs_pos.ne']
      · dsimp only [u]
        rw [forwardSeries_inner_basis b (fun i ↦ (heig.pos i).le) φ hρ0 hρ1 ht₁_pos.le 0, abs_mul]
        have hml_pos : 0 < Real.mittagLefflerOne ρ (-(eigval 0) ^ σ * t₁ ^ ρ) := by
          rw [Real.mittagLefflerOne_def, neg_mul]
          exact Real.mittagLeffler_neg_pos (β := 1) hρ0 hρ1.le hρ1.le
            (mul_nonneg (Real.rpow_nonneg hlam0.le σ) (Real.rpow_nonneg ht₁_pos.le ρ))
        rw [abs_of_pos hml_pos, heq1, mul_div_cancel₀ _ hφ_abs_pos.ne']
  refine ⟨hex_iff, ?_, ?_⟩
  · intro y₁ hy₁_pos hy₁_top hy₁_eq
    have hy₁_all : ∀ ρ ∈ Set.Icc ρ₀ ρ₁, y₁ < Real.mittagLefflerOne ρ (-t₁ ^ ρ) := by
      intro ρ hρ
      exact hy₁_top.trans_le (hanti_t₁.antitoneOn
        ⟨hρ.1, hρ.2.trans hρ₁1.le⟩ ⟨hρ₀₁.le, hρ₁1.le⟩ hρ.2)
    obtain ⟨σ_fn, hσ_prop, hσ_cont, hψ_anti⟩ :=
      strictAntiOn_implicit_curve_of_gt_one hlam1 ht₀_pos ht₁_pos hρ₀0 hρ₀₁.le hρ₁1
        (fun hρ ↦ hjac_all hlam1 ht₁_pos ht₀.le hρ) hy₁_pos hy₁_all
    have hρ₀_mem : ρ₀ ∈ Set.Icc ρ₀ ρ₁ := ⟨le_rfl, hρ₀₁.le⟩
    have hρ₁_mem : ρ₁ ∈ Set.Icc ρ₀ ρ₁ := ⟨hρ₀₁.le, le_rfl⟩
    refine ⟨σ_fn ρ₀, σ_fn ρ₁, (hσ_prop ρ₀ hρ₀_mem).1, (hσ_prop ρ₀ hρ₀_mem).2,
      (hσ_prop ρ₁ hρ₁_mem).1, (hσ_prop ρ₁ hρ₁_mem).2, ?_⟩
    rw [hex_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨ρ, hρ, σ, hσ, heq0, heq1⟩
      have hρ0 : 0 < ρ := hρ₀0.trans_le hρ.1
      have hρ1 : ρ ≤ 1 := (hρ.2.trans_lt hρ₁1).le
      have hσ_eq : σ = σ_fn ρ :=
        (strictAnti_mittagLefflerOne_sigma_of_gt_one hlam1 ht₁_pos hρ0 hρ1).injective
          (heq1.trans (hy₁_eq.symm.trans (hσ_prop ρ hρ).2.symm))
      rw [← heq0, hσ_eq]
      exact ⟨hψ_anti.antitoneOn hρ hρ₁_mem hρ.2, hψ_anti.antitoneOn hρ₀_mem hρ hρ.1⟩
    · rintro ⟨hlow, hhigh⟩
      let ψ : ℝ → ℝ := fun r ↦ Real.mittagLefflerOne r (-(eigval 0) ^ σ_fn r * t₀ ^ r)
      have hψ_cont : ContinuousOn ψ (Set.Icc ρ₀ ρ₁) := by
        refine continuousOn_mittagLefflerOne_pair.comp
          (continuousOn_id.prodMk
            (((continuous_const.rpow continuous_snd fun _ ↦ Or.inl hlam0.ne').comp_continuousOn
              (continuousOn_id.prodMk hσ_cont)).neg.mul
              (continuous_const.rpow continuous_id fun _ ↦ Or.inl ht₀_pos.ne').continuousOn)) ?_
        intro r hr
        exact ⟨Set.mem_Ioi.mpr (hρ₀0.trans_le hr.1), trivial⟩
      obtain ⟨ρ, hρ, hψ_eq⟩ := intermediate_value_Icc' hρ₀₁.le hψ_cont ⟨hlow, hhigh⟩
      exact ⟨ρ, hρ, σ_fn ρ, (hσ_prop ρ hρ).1, hψ_eq, (hσ_prop ρ hρ).2.trans hy₁_eq⟩
  · suffices hle_case : ∀ {u₁ ρ₁' σ₁' u₂ ρ₂' σ₂'},
        ρ₁' ∈ Set.Icc ρ₀ ρ₁ → 0 < σ₁' →
        IsTwoParamInverseSolution b eigval φ T t₀ t₁ d₀ d₁ u₁ ρ₁' σ₁' →
        DifferentiableOn ℝ
          (MeasureTheory.riemannLiouvilleIntegral (1 - ρ₁') 0 (fun s ↦ u₁ s - u₁ 0))
          (Set.Ioo 0 T) →
        ρ₂' ∈ Set.Icc ρ₀ ρ₁ → 0 < σ₂' →
        IsTwoParamInverseSolution b eigval φ T t₀ t₁ d₀ d₁ u₂ ρ₂' σ₂' →
        DifferentiableOn ℝ
          (MeasureTheory.riemannLiouvilleIntegral (1 - ρ₂') 0 (fun s ↦ u₂ s - u₂ 0))
          (Set.Ioo 0 T) →
        ρ₁' ≤ ρ₂' →
        ρ₁' = ρ₂' ∧ σ₁' = σ₂' ∧ Set.EqOn u₁ u₂ (Set.Icc 0 T) by
      intro u₁ ρ₁' σ₁' u₂ ρ₂' σ₂' hρ₁ hσ₁ hsol₁ hdiff₁ hρ₂ hσ₂ hsol₂ hdiff₂
      rcases le_total ρ₁' ρ₂' with hle | hge
      · exact hle_case hρ₁ hσ₁ hsol₁ hdiff₁ hρ₂ hσ₂ hsol₂ hdiff₂ hle
      · obtain ⟨hρ_eq, hσ_eq, hu_eq⟩ :=
          hle_case hρ₂ hσ₂ hsol₂ hdiff₂ hρ₁ hσ₁ hsol₁ hdiff₁ hge
        exact ⟨hρ_eq.symm, hσ_eq.symm, hu_eq.symm⟩
    intro u₁ ρ₁' σ₁' u₂ ρ₂' σ₂' hρ₁ hσ₁ hsol₁ hdiff₁ hρ₂ hσ₂ hsol₂ hdiff₂ hle
    obtain ⟨heq0_1, heq1_1⟩ := hobs_iff hsol₁ hdiff₁
    obtain ⟨heq0_2, heq1_2⟩ := hobs_iff hsol₂ hdiff₂
    let y₁ : ℝ := d₁ / |b.repr φ 0|
    have hρ₂0 : 0 < ρ₂' := hρ₀0.trans_le hρ₂.1
    have hρ₂1 : ρ₂' ≤ 1 := (hρ₂.2.trans_lt hρ₁1).le
    have hy₁_pos : 0 < y₁ := by
      dsimp only [y₁]
      rw [← heq1_2, Real.mittagLefflerOne_def, neg_mul]
      exact Real.mittagLeffler_neg_pos (β := 1) hρ₂0 hρ₂1 hρ₂1
        (mul_nonneg (Real.rpow_nonneg hlam0.le _) (Real.rpow_nonneg ht₁_pos.le _))
    have hy₁_top : ∀ ρ ∈ Set.Icc ρ₁' ρ₂', y₁ < Real.mittagLefflerOne ρ (-t₁ ^ ρ) := by
      intro ρ hρ
      have hlt2 : y₁ < Real.mittagLefflerOne ρ₂' (-t₁ ^ ρ₂') := by
        dsimp only [y₁]
        rw [← heq1_2]
        have h1 := strictAnti_mittagLefflerOne_sigma_of_gt_one hlam1 ht₁_pos hρ₂0 hρ₂1 hσ₂
        simpa using h1
      exact hlt2.trans_le (hanti_t₁.antitoneOn
        ⟨hρ₁.1.trans hρ.1, hρ.2.trans (hρ₂.2.trans hρ₁1.le)⟩
        ⟨hρ₂.1, hρ₂.2.trans hρ₁1.le⟩ hρ.2)
    obtain ⟨σ_fn, hσ_prop, _, hψ_anti⟩ :=
      strictAntiOn_implicit_curve_of_gt_one hlam1 ht₀_pos ht₁_pos (hρ₀0.trans_le hρ₁.1) hle
        (hρ₂.2.trans_lt hρ₁1)
        (fun hρ ↦ hjac_all hlam1 ht₁_pos ht₀.le ⟨hρ₁.1.trans hρ.1, hρ.2.trans hρ₂.2⟩)
        hy₁_pos hy₁_top
    have hρ₁_sub : ρ₁' ∈ Set.Icc ρ₁' ρ₂' := ⟨le_rfl, hle⟩
    have hρ₂_sub : ρ₂' ∈ Set.Icc ρ₁' ρ₂' := ⟨hle, le_rfl⟩
    have hσ₁_eq : σ₁' = σ_fn ρ₁' :=
      (strictAnti_mittagLefflerOne_sigma_of_gt_one hlam1 ht₁_pos
        (hρ₀0.trans_le hρ₁.1) (hρ₁.2.trans_lt hρ₁1).le).injective
        (heq1_1.trans (hσ_prop ρ₁' hρ₁_sub).2.symm)
    have hσ₂_eq : σ₂' = σ_fn ρ₂' :=
      (strictAnti_mittagLefflerOne_sigma_of_gt_one hlam1 ht₁_pos hρ₂0 hρ₂1).injective
        (heq1_2.trans (hσ_prop ρ₂' hρ₂_sub).2.symm)
    have hψ_eq : Real.mittagLefflerOne ρ₁' (-(eigval 0) ^ σ_fn ρ₁' * t₀ ^ ρ₁') =
        Real.mittagLefflerOne ρ₂' (-(eigval 0) ^ σ_fn ρ₂' * t₀ ^ ρ₂') := by
      rw [← hσ₁_eq, ← hσ₂_eq, heq0_1, heq0_2]
    have hρ_eq : ρ₁' = ρ₂' := hψ_anti.injOn hρ₁_sub hρ₂_sub hψ_eq
    have hσ_eq : σ₁' = σ₂' := by rw [hσ₁_eq, hσ₂_eq, hρ_eq]
    refine ⟨hρ_eq, hσ_eq, fun t ht ↦ ?_⟩
    subst hρ_eq; subst hσ_eq
    rw [forward_problem_unique b heig φ hsol₁.1.1 hsol₁.1.2 hT_pos hsol₁.2.2.1 hdiff₁ t ht,
      forward_problem_unique b heig φ hsol₂.1.1 hsol₂.1.2 hT_pos hsol₂.2.2.1 hdiff₂ t ht]

/-- **Theorem 2.7 (repaired Eqs. (2.5) and (2.7), `main.tex:293-298`,
`535-721`) for $0 < \lambda_1 < 1$**: parallel characterization and global uniqueness on
$[\rho_0, \rho_1] \times (0, \infty)$ when $0 < \lambda_1 < 1$. -/
theorem two_param_inverse_problem_unique_iff_lt_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (b : HilbertBasis ℕ ℝ H) {eigval : ℕ → ℝ}
    (heig : IsSpectralEigenvalues eigval) (hlam1 : eigval 0 < 1) (φ : H) (hφ0 : b.repr φ 0 ≠ 0)
    {ρ₀ ρ₁ : ℝ} (hρ₀0 : 0 < ρ₀) (hρ₀₁ : ρ₀ < ρ₁) (hρ₁1 : ρ₁ < 1) :
    ∃ T₁ ≥ 2, ∃ c₀ > 1, ∀ {T t₀ t₁ d₀ d₁ : ℝ},
      T₁ < t₁ → c₀ * t₁ < t₀ → t₀ ≤ T →
      ((∃ u ρ σ, ρ ∈ Set.Icc ρ₀ ρ₁ ∧ 0 < σ ∧
          IsTwoParamInverseSolution b eigval φ T t₀ t₁ d₀ d₁ u ρ σ ∧
          DifferentiableOn ℝ
            (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u s - u 0))
            (Set.Ioo 0 T)) ↔
        (∃ ρ ∈ Set.Icc ρ₀ ρ₁, ∃ σ : ℝ, 0 < σ ∧
          Real.mittagLefflerOne ρ (-(eigval 0) ^ σ * t₀ ^ ρ) = d₀ / |b.repr φ 0| ∧
          Real.mittagLefflerOne ρ (-(eigval 0) ^ σ * t₁ ^ ρ) = d₁ / |b.repr φ 0|)) ∧
      (∀ {y₁ : ℝ}, Real.mittagLefflerOne ρ₀ (-t₁ ^ ρ₀) < y₁ → y₁ < 1 →
        y₁ = d₁ / |b.repr φ 0| →
        ∃ σ_a σ_b : ℝ,
          0 < σ_a ∧ Real.mittagLefflerOne ρ₀ (-(eigval 0) ^ σ_a * t₁ ^ ρ₀) = y₁ ∧
          0 < σ_b ∧ Real.mittagLefflerOne ρ₁ (-(eigval 0) ^ σ_b * t₁ ^ ρ₁) = y₁ ∧
          ((∃ u ρ σ, ρ ∈ Set.Icc ρ₀ ρ₁ ∧ 0 < σ ∧
              IsTwoParamInverseSolution b eigval φ T t₀ t₁ d₀ d₁ u ρ σ ∧
              DifferentiableOn ℝ
                (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u s - u 0))
                (Set.Ioo 0 T)) ↔
            (Real.mittagLefflerOne ρ₁ (-(eigval 0) ^ σ_b * t₀ ^ ρ₁) ≤ d₀ / |b.repr φ 0| ∧
              d₀ / |b.repr φ 0| ≤ Real.mittagLefflerOne ρ₀ (-(eigval 0) ^ σ_a * t₀ ^ ρ₀)))) ∧
      ∀ {u₁ ρ₁' σ₁' u₂ ρ₂' σ₂'},
        ρ₁' ∈ Set.Icc ρ₀ ρ₁ → 0 < σ₁' →
        IsTwoParamInverseSolution b eigval φ T t₀ t₁ d₀ d₁ u₁ ρ₁' σ₁' →
        DifferentiableOn ℝ
          (MeasureTheory.riemannLiouvilleIntegral (1 - ρ₁') 0 (fun s ↦ u₁ s - u₁ 0))
          (Set.Ioo 0 T) →
        ρ₂' ∈ Set.Icc ρ₀ ρ₁ → 0 < σ₂' →
        IsTwoParamInverseSolution b eigval φ T t₀ t₁ d₀ d₁ u₂ ρ₂' σ₂' →
        DifferentiableOn ℝ
          (MeasureTheory.riemannLiouvilleIntegral (1 - ρ₂') 0 (fun s ↦ u₂ s - u₂ 0))
          (Set.Ioo 0 T) →
        ρ₁' = ρ₂' ∧ σ₁' = σ₂' ∧ Set.EqOn u₁ u₂ (Set.Icc 0 T) := by
  obtain ⟨T₁, hT₁, hanti_unit⟩ :=
    exists_threshold_strictAntiOn_mittagLefflerOne zero_lt_one zero_lt_one hρ₀0 (hρ₀₁.trans hρ₁1)
  obtain ⟨c₀, hc₀, hjac_all⟩ :=
    inverseJacobianDet_neg_of_lt_one hρ₀0 hρ₀₁.le hρ₁1
  refine ⟨T₁, hT₁, c₀, hc₀, fun {T t₀ t₁ d₀ d₁} ht₁ ht₀ ht₀T ↦ ?_⟩
  have hlam0 : 0 < eigval 0 := heig.pos 0
  have ht₁_pos : 0 < t₁ := by linarith
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le (mul_pos (zero_lt_one.trans hc₀) ht₁_pos) ht₀.le
  have hT_pos : 0 < T := lt_of_lt_of_le ht₀_pos ht₀T
  have ht₁T : t₁ ≤ T := le_trans (by nlinarith) ht₀T
  have hφ_abs_pos : 0 < |b.repr φ 0| := abs_pos.mpr hφ0
  obtain ⟨_, hanti_t₁_raw⟩ := hanti_unit le_rfl ht₁.le
  have hanti_t₁ : StrictAntiOn (fun r : ℝ ↦ Real.mittagLefflerOne r (-t₁ ^ r)) (Set.Icc ρ₀ 1) := by
    simpa [Real.one_rpow, one_mul] using hanti_t₁_raw
  have hobs_iff : ∀ {u ρ σ},
      IsTwoParamInverseSolution b eigval φ T t₀ t₁ d₀ d₁ u ρ σ →
      DifferentiableOn ℝ
        (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u s - u 0))
        (Set.Ioo 0 T) →
      Real.mittagLefflerOne ρ (-(eigval 0) ^ σ * t₀ ^ ρ) = d₀ / |b.repr φ 0| ∧
      Real.mittagLefflerOne ρ (-(eigval 0) ^ σ * t₁ ^ ρ) = d₁ / |b.repr φ 0| := by
    intro u ρ σ hsol hdiff
    have h0 := abs_inner_basis_zero_isForwardSolution b heig φ hsol.1.1 hsol.1.2 hT_pos
      hsol.2.2.1 hdiff ⟨ht₀_pos.le, ht₀T⟩
    have h1 := abs_inner_basis_zero_isForwardSolution b heig φ hsol.1.1 hsol.1.2 hT_pos
      hsol.2.2.1 hdiff ⟨ht₁_pos.le, ht₁T⟩
    rw [hsol.2.2.2.1] at h0
    rw [hsol.2.2.2.2] at h1
    exact ⟨(eq_div_iff hφ_abs_pos.ne').mpr (by linarith),
      (eq_div_iff hφ_abs_pos.ne').mpr (by linarith)⟩
  have hex_iff : (∃ u ρ σ, ρ ∈ Set.Icc ρ₀ ρ₁ ∧ 0 < σ ∧
      IsTwoParamInverseSolution b eigval φ T t₀ t₁ d₀ d₁ u ρ σ ∧
      DifferentiableOn ℝ
        (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u s - u 0))
        (Set.Ioo 0 T)) ↔
      (∃ ρ ∈ Set.Icc ρ₀ ρ₁, ∃ σ : ℝ, 0 < σ ∧
        Real.mittagLefflerOne ρ (-(eigval 0) ^ σ * t₀ ^ ρ) = d₀ / |b.repr φ 0| ∧
        Real.mittagLefflerOne ρ (-(eigval 0) ^ σ * t₁ ^ ρ) = d₁ / |b.repr φ 0|) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨u, ρ, σ, hρ, hσ, hsol, hdiff⟩
      exact ⟨ρ, hρ, σ, hσ, hobs_iff hsol hdiff⟩
    · rintro ⟨ρ, hρ, σ, hσ, heq0, heq1⟩
      have hρ0 : 0 < ρ := hρ₀0.trans_le hρ.1
      have hρ1 : ρ < 1 := hρ.2.trans_lt hρ₁1
      let u : ℝ → H := forwardSeries b eigval φ ρ σ
      refine ⟨u, ρ, σ, hρ, hσ, ⟨⟨hρ0, hρ1⟩, hσ,
        forwardSeries_isForwardSolution b heig φ hρ0 hρ1, ?_, ?_⟩,
        forwardSeries_differentiableOn_riemannLiouvilleIntegral b heig φ hρ0 hρ1⟩
      · dsimp only [u]
        rw [forwardSeries_inner_basis b (fun i ↦ (heig.pos i).le) φ hρ0 hρ1 ht₀_pos.le 0, abs_mul]
        have hml_pos : 0 < Real.mittagLefflerOne ρ (-(eigval 0) ^ σ * t₀ ^ ρ) := by
          rw [Real.mittagLefflerOne_def, neg_mul]
          exact Real.mittagLeffler_neg_pos (β := 1) hρ0 hρ1.le hρ1.le
            (mul_nonneg (Real.rpow_nonneg hlam0.le σ) (Real.rpow_nonneg ht₀_pos.le ρ))
        rw [abs_of_pos hml_pos, heq0, mul_div_cancel₀ _ hφ_abs_pos.ne']
      · dsimp only [u]
        rw [forwardSeries_inner_basis b (fun i ↦ (heig.pos i).le) φ hρ0 hρ1 ht₁_pos.le 0, abs_mul]
        have hml_pos : 0 < Real.mittagLefflerOne ρ (-(eigval 0) ^ σ * t₁ ^ ρ) := by
          rw [Real.mittagLefflerOne_def, neg_mul]
          exact Real.mittagLeffler_neg_pos (β := 1) hρ0 hρ1.le hρ1.le
            (mul_nonneg (Real.rpow_nonneg hlam0.le σ) (Real.rpow_nonneg ht₁_pos.le ρ))
        rw [abs_of_pos hml_pos, heq1, mul_div_cancel₀ _ hφ_abs_pos.ne']
  refine ⟨hex_iff, ?_, ?_⟩
  · intro y₁ hy₁_bot hy₁_one hy₁_eq
    have hy₁_all : ∀ ρ ∈ Set.Icc ρ₀ ρ₁, Real.mittagLefflerOne ρ (-t₁ ^ ρ) < y₁ := by
      intro ρ hρ
      exact (hanti_t₁.antitoneOn ⟨le_rfl, hρ₀₁.le.trans hρ₁1.le⟩
        ⟨hρ.1, hρ.2.trans hρ₁1.le⟩ hρ.1).trans_lt hy₁_bot
    obtain ⟨σ_fn, hσ_prop, hσ_cont, hψ_anti⟩ :=
      strictAntiOn_implicit_curve_of_lt_one hlam0 hlam1 ht₀_pos ht₁_pos hρ₀0 hρ₀₁.le hρ₁1
        (fun hρ ↦ hjac_all hlam0 hlam1 ht₁_pos ht₀.le hρ) hy₁_all hy₁_one
    have hρ₀_mem : ρ₀ ∈ Set.Icc ρ₀ ρ₁ := ⟨le_rfl, hρ₀₁.le⟩
    have hρ₁_mem : ρ₁ ∈ Set.Icc ρ₀ ρ₁ := ⟨hρ₀₁.le, le_rfl⟩
    refine ⟨σ_fn ρ₀, σ_fn ρ₁, (hσ_prop ρ₀ hρ₀_mem).1, (hσ_prop ρ₀ hρ₀_mem).2,
      (hσ_prop ρ₁ hρ₁_mem).1, (hσ_prop ρ₁ hρ₁_mem).2, ?_⟩
    rw [hex_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨ρ, hρ, σ, hσ, heq0, heq1⟩
      have hρ0 : 0 < ρ := hρ₀0.trans_le hρ.1
      have hρ1 : ρ ≤ 1 := (hρ.2.trans_lt hρ₁1).le
      have hσ_eq : σ = σ_fn ρ :=
        (strictMono_mittagLefflerOne_sigma_of_lt_one hlam0 hlam1 ht₁_pos hρ0 hρ1).injective
          (heq1.trans (hy₁_eq.symm.trans (hσ_prop ρ hρ).2.symm))
      rw [← heq0, hσ_eq]
      exact ⟨hψ_anti.antitoneOn hρ hρ₁_mem hρ.2, hψ_anti.antitoneOn hρ₀_mem hρ hρ.1⟩
    · rintro ⟨hlow, hhigh⟩
      let ψ : ℝ → ℝ := fun r ↦ Real.mittagLefflerOne r (-(eigval 0) ^ σ_fn r * t₀ ^ r)
      have hψ_cont : ContinuousOn ψ (Set.Icc ρ₀ ρ₁) := by
        refine continuousOn_mittagLefflerOne_pair.comp
          (continuousOn_id.prodMk
            (((continuous_const.rpow continuous_snd fun _ ↦ Or.inl hlam0.ne').comp_continuousOn
              (continuousOn_id.prodMk hσ_cont)).neg.mul
              (continuous_const.rpow continuous_id fun _ ↦ Or.inl ht₀_pos.ne').continuousOn)) ?_
        intro r hr
        exact ⟨Set.mem_Ioi.mpr (hρ₀0.trans_le hr.1), trivial⟩
      obtain ⟨ρ, hρ, hψ_eq⟩ := intermediate_value_Icc' hρ₀₁.le hψ_cont ⟨hlow, hhigh⟩
      exact ⟨ρ, hρ, (σ_fn ρ : ℝ), (hσ_prop ρ hρ).1, hψ_eq, (hσ_prop ρ hρ).2.trans hy₁_eq⟩
  · suffices hle_case : ∀ {u₁ ρ₁' σ₁' u₂ ρ₂' σ₂'},
        ρ₁' ∈ Set.Icc ρ₀ ρ₁ → 0 < σ₁' →
        IsTwoParamInverseSolution b eigval φ T t₀ t₁ d₀ d₁ u₁ ρ₁' σ₁' →
        DifferentiableOn ℝ
          (MeasureTheory.riemannLiouvilleIntegral (1 - ρ₁') 0 (fun s ↦ u₁ s - u₁ 0))
          (Set.Ioo 0 T) →
        ρ₂' ∈ Set.Icc ρ₀ ρ₁ → 0 < σ₂' →
        IsTwoParamInverseSolution b eigval φ T t₀ t₁ d₀ d₁ u₂ ρ₂' σ₂' →
        DifferentiableOn ℝ
          (MeasureTheory.riemannLiouvilleIntegral (1 - ρ₂') 0 (fun s ↦ u₂ s - u₂ 0))
          (Set.Ioo 0 T) →
        ρ₁' ≤ ρ₂' →
        ρ₁' = ρ₂' ∧ σ₁' = σ₂' ∧ Set.EqOn u₁ u₂ (Set.Icc 0 T) by
      intro u₁ ρ₁' σ₁' u₂ ρ₂' σ₂' hρ₁ hσ₁ hsol₁ hdiff₁ hρ₂ hσ₂ hsol₂ hdiff₂
      rcases le_total ρ₁' ρ₂' with hle | hge
      · exact hle_case hρ₁ hσ₁ hsol₁ hdiff₁ hρ₂ hσ₂ hsol₂ hdiff₂ hle
      · obtain ⟨hρ_eq, hσ_eq, hu_eq⟩ :=
          hle_case hρ₂ hσ₂ hsol₂ hdiff₂ hρ₁ hσ₁ hsol₁ hdiff₁ hge
        exact ⟨hρ_eq.symm, hσ_eq.symm, hu_eq.symm⟩
    intro u₁ ρ₁' σ₁' u₂ ρ₂' σ₂' hρ₁ hσ₁ hsol₁ hdiff₁ hρ₂ hσ₂ hsol₂ hdiff₂ hle
    obtain ⟨heq0_1, heq1_1⟩ := hobs_iff hsol₁ hdiff₁
    obtain ⟨heq0_2, heq1_2⟩ := hobs_iff hsol₂ hdiff₂
    let y₁ : ℝ := d₁ / |b.repr φ 0|
    have hρ₁0 : 0 < ρ₁' := hρ₀0.trans_le hρ₁.1
    have hρ₁_le1 : ρ₁' ≤ 1 := (hρ₁.2.trans_lt hρ₁1).le
    have hρ₂0 : 0 < ρ₂' := hρ₀0.trans_le hρ₂.1
    have hρ₂1 : ρ₂' ≤ 1 := (hρ₂.2.trans_lt hρ₁1).le
    have hy₁_one : y₁ < 1 := by
      dsimp only [y₁]
      rw [← heq1_1]
      have hX_pos : 0 < (eigval 0) ^ σ₁' * t₁ ^ ρ₁' :=
        mul_pos (Real.rpow_pos_of_pos hlam0 _) (Real.rpow_pos_of_pos ht₁_pos _)
      have hanti_neg : StrictAntiOn (fun x : ℝ ↦ Real.mittagLefflerOne ρ₁' (-x)) (Set.Ici 0) :=
        strictAntiOn_of_deriv_neg (convex_Ici 0)
          ((Real.contDiff_mittagLefflerOne hρ₁0).continuous.comp continuous_neg).continuousOn
          fun x hx ↦ by
            rw [interior_Ici] at hx
            have hd := hasDerivAt_mittagLefflerOne_neg hρ₁0 hx
            rw [hd.deriv]
            have hpos : 0 < (1 / ρ₁') * Real.mittagLeffler ρ₁' ρ₁' (-x) := by
              have hml := Real.mittagLeffler_neg_pos (α := ρ₁') (β := ρ₁') hρ₁0 hρ₁_le1 le_rfl hx.le
              positivity
            linarith
      have h1 := hanti_neg (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hX_pos.le) hX_pos
      simpa [Real.mittagLefflerOne_zero, neg_mul] using h1
    have hy₁_bot : ∀ ρ ∈ Set.Icc ρ₁' ρ₂', Real.mittagLefflerOne ρ (-t₁ ^ ρ) < y₁ := by
      intro ρ hρ
      have hgt1 : Real.mittagLefflerOne ρ₁' (-t₁ ^ ρ₁') < y₁ := by
        dsimp only [y₁]
        rw [← heq1_1]
        have h1 := strictMono_mittagLefflerOne_sigma_of_lt_one hlam0 hlam1 ht₁_pos hρ₁0 hρ₁_le1 hσ₁
        simpa using h1
      exact (hanti_t₁.antitoneOn ⟨hρ₁.1, hρ₁.2.trans hρ₁1.le⟩
        ⟨hρ₁.1.trans hρ.1, hρ.2.trans (hρ₂.2.trans hρ₁1.le)⟩ hρ.1).trans_lt hgt1
    obtain ⟨σ_fn, hσ_prop, _, hψ_anti⟩ :=
      strictAntiOn_implicit_curve_of_lt_one hlam0 hlam1 ht₀_pos ht₁_pos hρ₁0 hle
        (hρ₂.2.trans_lt hρ₁1)
        (fun hρ ↦ hjac_all hlam0 hlam1 ht₁_pos ht₀.le ⟨hρ₁.1.trans hρ.1, hρ.2.trans hρ₂.2⟩)
        hy₁_bot hy₁_one
    have hρ₁_sub : ρ₁' ∈ Set.Icc ρ₁' ρ₂' := ⟨le_rfl, hle⟩
    have hρ₂_sub : ρ₂' ∈ Set.Icc ρ₁' ρ₂' := ⟨hle, le_rfl⟩
    have hσ₁_eq : σ₁' = σ_fn ρ₁' :=
      (strictMono_mittagLefflerOne_sigma_of_lt_one hlam0 hlam1 ht₁_pos hρ₁0 hρ₁_le1).injective
        (heq1_1.trans (hσ_prop ρ₁' hρ₁_sub).2.symm)
    have hσ₂_eq : σ₂' = σ_fn ρ₂' :=
      (strictMono_mittagLefflerOne_sigma_of_lt_one hlam0 hlam1 ht₁_pos hρ₂0 hρ₂1).injective
        (heq1_2.trans (hσ_prop ρ₂' hρ₂_sub).2.symm)
    have hψ_eq : Real.mittagLefflerOne ρ₁' (-(eigval 0) ^ σ_fn ρ₁' * t₀ ^ ρ₁') =
        Real.mittagLefflerOne ρ₂' (-(eigval 0) ^ σ_fn ρ₂' * t₀ ^ ρ₂') := by
      rw [← hσ₁_eq, ← hσ₂_eq, heq0_1, heq0_2]
    have hρ_eq : ρ₁' = ρ₂' := hψ_anti.injOn hρ₁_sub hρ₂_sub hψ_eq
    have hσ_eq : σ₁' = σ₂' := by rw [hσ₁_eq, hσ₂_eq, hρ_eq]
    refine ⟨hρ_eq, hσ_eq, fun t ht ↦ ?_⟩
    subst hρ_eq; subst hσ_eq
    rw [forward_problem_unique b heig φ hsol₁.1.1 hsol₁.1.2 hT_pos hsol₁.2.2.1 hdiff₁ t ht,
      forward_problem_unique b heig φ hsol₂.1.1 hsol₂.1.2 hT_pos hsol₂.2.2.1 hdiff₂ t ht]

/-- Intended-domain non-vacuity instantiation of Theorem 2.7 on $H = \ell^2(\mathbb{N}, \mathbb{R})$
with `HilbertBasis.stdL2Basis`, $\lambda_k = (k + 2)^2$ ($\lambda_1 = 4 > 1$),
$\varphi_k = (k + 1)^{-1}$, and target orders $(\rho_\star, \sigma_\star) = (1/2, 1)$. -/
theorem two_param_inverse_problem_stdL2_witness :
    ∃ (φ : lp (fun _ : ℕ ↦ ℝ) 2) (T t₀ t₁ d₀ d₁ : ℝ),
      0 < t₁ ∧ t₁ < t₀ ∧ t₀ ≤ T ∧
      (∃ u ρ σ, ρ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ∧ 0 < σ ∧
        IsTwoParamInverseSolution HilbertBasis.stdL2Basis (fun k : ℕ ↦ ((k : ℝ) + 2) ^ 2)
          φ T t₀ t₁ d₀ d₁ u ρ σ ∧
        DifferentiableOn ℝ
          (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u s - u 0))
          (Set.Ioo 0 T)) ∧
      ∀ {u ρ σ},
        ρ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) → 0 < σ →
        IsTwoParamInverseSolution HilbertBasis.stdL2Basis (fun k : ℕ ↦ ((k : ℝ) + 2) ^ 2)
          φ T t₀ t₁ d₀ d₁ u ρ σ →
        DifferentiableOn ℝ
          (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u s - u 0))
          (Set.Ioo 0 T) →
        ρ = 1 / 2 ∧ σ = 1 ∧
        Set.EqOn u
          (forwardSeries HilbertBasis.stdL2Basis (fun k : ℕ ↦ ((k : ℝ) + 2) ^ 2) φ (1 / 2) 1)
          (Set.Icc 0 T) := by
  let eigval : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2) ^ 2
  have heig : IsSpectralEigenvalues eigval := by
    refine ⟨by dsimp [eigval]; norm_num, fun a b hab ↦ ?_, ?_⟩
    · dsimp [eigval]
      have h1 : (a : ℝ) + 2 ≤ (b : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hab 2
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
    · have h1 : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp h1
  have hlam1 : 1 < eigval 0 := by dsimp [eigval]; norm_num
  have hφ_mem : Memℓp (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have hsum : Summable (fun k : ℕ ↦ (((k : ℝ) + 1)⁻¹) ^ (2 : ℝ)) := by
      have h1 : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
      have h2 : Summable (fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℝ) ^ 2) :=
        (summable_nat_add_iff 1).mpr h1
      refine h2.congr fun k ↦ ?_
      rw [Nat.cast_add, Nat.cast_one, one_div, Real.rpow_two, inv_pow]
    refine hsum.congr fun k ↦ ?_
    rw [Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, Real.rpow_two, sq_abs]
  let φ : lp (fun _ : ℕ ↦ ℝ) 2 :=
    HilbertBasis.stdL2Basis.repr.symm ⟨fun k ↦ ((k : ℝ) + 1)⁻¹, hφ_mem⟩
  have hφ0 : HilbertBasis.stdL2Basis.repr φ 0 ≠ 0 := by
    dsimp only [φ]; norm_num
  have hφ0_abs : |HilbertBasis.stdL2Basis.repr φ 0| = 1 := by
    dsimp only [φ]; norm_num
  obtain ⟨T₁, hT₁, c₀, hc₀, hmain⟩ :=
    two_param_inverse_problem_unique_iff_gt_one HilbertBasis.stdL2Basis heig hlam1 φ hφ0
      (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)
  let t₁ : ℝ := T₁ + 1
  let t₀ : ℝ := c₀ * t₁ + 1
  let T : ℝ := t₀ + 1
  let d₀ : ℝ := Real.mittagLefflerOne (1 / 2) (-(eigval 0) ^ (1 : ℝ) * t₀ ^ (1 / 2 : ℝ))
  let d₁ : ℝ := Real.mittagLefflerOne (1 / 2) (-(eigval 0) ^ (1 : ℝ) * t₁ ^ (1 / 2 : ℝ))
  have ht₁_pos : 0 < t₁ := by dsimp only [t₁]; linarith
  have ht₀_gt : c₀ * t₁ < t₀ := by dsimp only [t₀]; linarith
  have ht₁_lt_t₀ : t₁ < t₀ := by
    have : 1 * t₁ < c₀ * t₁ := mul_lt_mul_of_pos_right hc₀ ht₁_pos
    linarith
  have ht₁_gt_T₁ : T₁ < t₁ := by dsimp only [t₁]; linarith
  have ht₀_lt_T : t₀ < T := by dsimp only [T]; linarith
  obtain ⟨hex_iff, _, huniq⟩ := hmain ht₁_gt_T₁ ht₀_gt ht₀_lt_T.le
  have hex : ∃ u ρ σ, ρ ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ∧ 0 < σ ∧
      IsTwoParamInverseSolution HilbertBasis.stdL2Basis eigval φ T t₀ t₁ d₀ d₁ u ρ σ ∧
      DifferentiableOn ℝ
        (MeasureTheory.riemannLiouvilleIntegral (1 - ρ) 0 (fun s ↦ u s - u 0))
        (Set.Ioo 0 T) :=
    hex_iff.mpr ⟨1 / 2, ⟨by norm_num, by norm_num⟩, (1 : ℝ), zero_lt_one,
      by rw [hφ0_abs, div_one], by rw [hφ0_abs, div_one]⟩
  obtain ⟨u₀, ρ₀, σ₀, hρ₀, hσ₀, hsol₀, hdiff₀⟩ := hex
  refine ⟨φ, T, t₀, t₁, d₀, d₁, ht₁_pos, ht₁_lt_t₀, ht₀_lt_T.le,
    ⟨u₀, ρ₀, σ₀, hρ₀, hσ₀, hsol₀, hdiff₀⟩, fun {u ρ σ} hρ hσ hsol hdiff ↦ ?_⟩
  obtain ⟨hρ_eq, hσ_eq, hu_eq⟩ := huniq hρ hσ hsol hdiff hρ₀ hσ₀ hsol₀ hdiff₀
  have hstar_eq : ρ₀ = 1 / 2 ∧ σ₀ = 1 ∧
      Set.EqOn u₀ (forwardSeries HilbertBasis.stdL2Basis eigval φ (1 / 2) 1) (Set.Icc 0 T) := by
    have hpos0 : 0 < Real.mittagLefflerOne (1 / 2) (-(eigval 0) ^ (1 : ℝ) * t₀ ^ (1 / 2 : ℝ)) := by
      rw [Real.mittagLefflerOne_def, neg_mul]
      exact Real.mittagLeffler_neg_pos (α := 1 / 2) (β := 1)
        (by norm_num) (by norm_num) (by norm_num)
        (mul_nonneg (Real.rpow_nonneg (heig.pos 0).le _) (Real.rpow_nonneg (by linarith) _))
    have hpos1 : 0 < Real.mittagLefflerOne (1 / 2) (-(eigval 0) ^ (1 : ℝ) * t₁ ^ (1 / 2 : ℝ)) := by
      rw [Real.mittagLefflerOne_def, neg_mul]
      exact Real.mittagLeffler_neg_pos (α := 1 / 2) (β := 1)
        (by norm_num) (by norm_num) (by norm_num)
        (mul_nonneg (Real.rpow_nonneg (heig.pos 0).le _) (Real.rpow_nonneg ht₁_pos.le _))
    obtain ⟨h1, h2, h3⟩ := huniq hρ₀ hσ₀ hsol₀ hdiff₀
      ⟨by norm_num, by norm_num⟩ zero_lt_one
      ⟨⟨by norm_num, by norm_num⟩, zero_lt_one,
        forwardSeries_isForwardSolution HilbertBasis.stdL2Basis heig φ
          (ρ := 1 / 2) (σ := 1) (T := T) (by norm_num) (by norm_num),
        by
          dsimp only [d₀]
          rw [forwardSeries_inner_basis HilbertBasis.stdL2Basis (fun i ↦ (heig.pos i).le)
            φ (ρ := 1 / 2) (σ := 1) (t := t₀) (by norm_num) (by norm_num)
            (by linarith) 0, abs_mul, hφ0_abs, one_mul, abs_of_pos hpos0],
        by
          dsimp only [d₁]
          rw [forwardSeries_inner_basis HilbertBasis.stdL2Basis (fun i ↦ (heig.pos i).le)
            φ (ρ := 1 / 2) (σ := 1) (t := t₁) (by norm_num) (by norm_num)
            ht₁_pos.le 0, abs_mul, hφ0_abs, one_mul, abs_of_pos hpos1]⟩
      (forwardSeries_differentiableOn_riemannLiouvilleIntegral HilbertBasis.stdL2Basis heig φ
        (ρ := 1 / 2) (σ := 1) (T := T) (by norm_num) (by norm_num))
    exact ⟨h1, h2, h3⟩
  exact ⟨hρ_eq.trans hstar_eq.1, hσ_eq.trans hstar_eq.2.1, hu_eq.trans hstar_eq.2.2⟩

end TwoParamInverseProblem

end Papers.arxiv_2404_10403
