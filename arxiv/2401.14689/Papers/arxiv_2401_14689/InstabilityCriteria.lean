module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Berti, Alberto Maspero, Paolo
   Ventura, "First isola of modulational instability of Stokes waves in deep water",
   arXiv:2401.14689, https://arxiv.org/abs/2401.14689. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Papers.arxiv_2401_14689.Defs

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.TFAE
import TauCeti.Analysis.Analytic.IntervalIntegral
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Calculus.JointImplicitFunction

/-!
# Perturbation of Separated Eigenvalues and Abstract Instability Criteria

Section 2 (`\label{sec:mr}`, `\label{lem:appell}`) of Berti–Maspero–Ventura (*"First isola of
modulational instability of Stokes waves in deep water"*, `arXiv:2401.14689`,
`PD7.tex`): analytic big-O remainder calculus, Assumption H
(`\label{H}`), implicit curves `μ₀`, `μ_±` (`\label{impfunc}`, `\label{muexpa}`),
`instability_criterion` (`\label{instacrit}`), `(cases)`, `expnuends`, and `approximating_ellipse`
(`\label{lem:appell}`).
-/

public section
noncomputable section

open Filter Matrix Polynomial Set Topology
open scoped Topology

namespace Papers.arxiv_2401_14689

/-! ### 1. Analytic Big-O Remainders -/

section BigO1
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsAnalyticBigO1.analyticAt {R : ℝ → E} {m : ℕ} (h : IsAnalyticBigO1 R m) :
    AnalyticAt ℝ R 0 := ((IsAnalyticBigO1_def R m).1 h).1
theorem IsAnalyticBigO1.zero (m : ℕ) : IsAnalyticBigO1 (fun _ : ℝ ↦ (0 : E)) m :=
  (IsAnalyticBigO1_def _ _).2 ⟨analyticAt_const, 1, one_pos, .of_forall fun _ ↦ by simp⟩
theorem IsAnalyticBigO1.congr {R₁ R₂ : ℝ → E} {m : ℕ} (h : IsAnalyticBigO1 R₁ m)
    (heq : R₁ =ᶠ[𝓝 0] R₂) : IsAnalyticBigO1 R₂ m :=
  let ⟨ha, C, hC, hbd⟩ := (IsAnalyticBigO1_def _ _).1 h
  (IsAnalyticBigO1_def _ _).2
    ⟨ha.congr heq, C, hC, by filter_upwards [heq, hbd] with ε h1 h2; rwa [← h1]⟩
theorem IsAnalyticBigO1.smul {R : ℝ → E} {m : ℕ} (c : ℝ) (h : IsAnalyticBigO1 R m) :
    IsAnalyticBigO1 (fun ε ↦ c • R ε) m := by
  rcases (IsAnalyticBigO1_def _ _).1 h with ⟨ha, C, hC, hbd⟩
  refine (IsAnalyticBigO1_def _ _).2 ⟨analyticAt_const.smul ha, (|c| + 1) * C, by positivity, ?_⟩
  filter_upwards [hbd] with ε hε; rw [norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul (by linarith [abs_nonneg c]) hε (norm_nonneg _) (by positivity)
theorem IsAnalyticBigO1.neg {R : ℝ → E} {m : ℕ} (h : IsAnalyticBigO1 R m) :
    IsAnalyticBigO1 (fun ε ↦ -R ε) m := by simpa only [neg_one_smul] using h.smul (-1)
theorem IsAnalyticBigO1.add {R₁ R₂ : ℝ → E} {m : ℕ} (h₁ : IsAnalyticBigO1 R₁ m)
    (h₂ : IsAnalyticBigO1 R₂ m) : IsAnalyticBigO1 (fun ε ↦ R₁ ε + R₂ ε) m :=
  let ⟨ha₁, C₁, _, hb₁⟩ := (IsAnalyticBigO1_def _ _).1 h₁
  let ⟨ha₂, C₂, _, hb₂⟩ := (IsAnalyticBigO1_def _ _).1 h₂
  (IsAnalyticBigO1_def _ _).2 ⟨ha₁.add ha₂, C₁ + C₂, by positivity, by
    filter_upwards [hb₁, hb₂] with ε h1 h2; linarith [norm_add_le (R₁ ε) (R₂ ε)]⟩
theorem IsAnalyticBigO1.sub {R₁ R₂ : ℝ → E} {m : ℕ} (h₁ : IsAnalyticBigO1 R₁ m)
    (h₂ : IsAnalyticBigO1 R₂ m) : IsAnalyticBigO1 (fun ε ↦ R₁ ε - R₂ ε) m := by
  simpa only [sub_eq_add_neg] using h₁.add h₂.neg
theorem IsAnalyticBigO1.mono {R : ℝ → E} {m n : ℕ} (hmn : n ≤ m)
    (h : IsAnalyticBigO1 R m) : IsAnalyticBigO1 R n := by
  rcases (IsAnalyticBigO1_def _ _).1 h with ⟨ha, C, hC, hbd⟩
  refine (IsAnalyticBigO1_def _ _).2 ⟨ha, C, hC, ?_⟩
  filter_upwards [hbd, Metric.ball_mem_nhds (0 : ℝ) one_pos] with ε hε hb
  exact hε.trans <| mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg _)
    (by simpa [Metric.mem_ball, dist_zero_right] using hb : |ε| < 1).le hmn) hC.le
theorem IsAnalyticBigO1.eq_zero_of_pos {R : ℝ → E} {m : ℕ} (hm : 0 < m)
    (h : IsAnalyticBigO1 R m) : R 0 = 0 := by
  rcases (IsAnalyticBigO1_def _ _).1 h with ⟨_, _, _, hbd⟩; have h0 := hbd.self_of_nhds
  rwa [abs_zero, zero_pow hm.ne', mul_zero, norm_le_zero_iff] at h0
theorem IsAnalyticBigO1.const_mul {R : ℝ → ℝ} {m : ℕ} (c : ℝ) (h : IsAnalyticBigO1 R m) :
    IsAnalyticBigO1 (fun ε ↦ c * R ε) m := by simpa only [smul_eq_mul] using h.smul c
theorem IsAnalyticBigO1.mul {R₁ R₂ : ℝ → ℝ} {m₁ m₂ : ℕ} (h₁ : IsAnalyticBigO1 R₁ m₁)
    (h₂ : IsAnalyticBigO1 R₂ m₂) : IsAnalyticBigO1 (fun ε ↦ R₁ ε * R₂ ε) (m₁ + m₂) := by
  rcases (IsAnalyticBigO1_def _ _).1 h₁ with ⟨ha₁, C₁, hC₁, hb₁⟩
  rcases (IsAnalyticBigO1_def _ _).1 h₂ with ⟨ha₂, C₂, hC₂, hb₂⟩
  refine (IsAnalyticBigO1_def _ _).2 ⟨ha₁.mul ha₂, C₁ * C₂, mul_pos hC₁ hC₂, ?_⟩
  filter_upwards [hb₁, hb₂] with ε h1 h2; rw [Real.norm_eq_abs] at h1 h2 ⊢
  rw [abs_mul, pow_add, show C₁ * C₂ * (|ε| ^ m₁ * |ε| ^ m₂) = (C₁ * |ε| ^ m₁) * (C₂ * |ε| ^ m₂)
    by ring]; exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
theorem IsAnalyticBigO1.analyticAt_mul {g R : ℝ → ℝ} {m : ℕ} (hg : AnalyticAt ℝ g 0)
    (h : IsAnalyticBigO1 R m) : IsAnalyticBigO1 (fun ε ↦ g ε * R ε) m := by
  have hg0 : IsAnalyticBigO1 g 0 := (IsAnalyticBigO1_def _ _).2 ⟨hg, |g 0| + 1, by positivity, by
    filter_upwards [Metric.tendsto_nhds.1 hg.continuousAt.tendsto 1 one_pos] with ε hε
    rw [Real.dist_eq] at hε; rw [pow_zero, mul_one, Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (g ε) (g 0)]⟩
  simpa only [zero_add] using hg0.mul h
theorem IsAnalyticBigO1.mul_analyticAt {R g : ℝ → ℝ} {m : ℕ} (h : IsAnalyticBigO1 R m)
    (hg : AnalyticAt ℝ g 0) : IsAnalyticBigO1 (fun ε ↦ R ε * g ε) m := by
  simpa only [mul_comm] using h.analyticAt_mul hg
theorem IsAnalyticBigO1.of_pow_mul {g : ℝ → ℝ} (m : ℕ) (hg : AnalyticAt ℝ g 0) :
    IsAnalyticBigO1 (fun ε ↦ ε ^ m * g ε) m := IsAnalyticBigO1.mul_analyticAt
  ((IsAnalyticBigO1_def _ _).2 ⟨analyticAt_id.pow m, 1, one_pos, .of_forall fun _ ↦ by
    rw [Real.norm_eq_abs, abs_pow, one_mul]⟩) hg
/-- The monomial `ε ↦ ε^m` satisfies `IsAnalyticBigO1 _ m` at `0`. -/
theorem pow_bigO1 (m : ℕ) : IsAnalyticBigO1 (fun ε : ℝ ↦ ε ^ m) m := by
  simpa using IsAnalyticBigO1.of_pow_mul m (analyticAt_const (v := (1 : ℝ)))
theorem IsAnalyticBigO1.iteratedDeriv_eq_zero {R : ℝ → ℝ} {m : ℕ}
    (h : IsAnalyticBigO1 R m) {k : ℕ} (hk : k < m) : iteratedDeriv k R 0 = 0 := by
  rcases (IsAnalyticBigO1_def _ _).1 h with ⟨ha, C, _, hbd⟩
  have hO : R =O[𝓝 0] fun ε ↦ ε ^ m := Asymptotics.isBigO_iff.2 ⟨C, by
    filter_upwards [hbd] with ε hε; simpa [Real.norm_eq_abs, abs_pow] using hε⟩
  have hpow : analyticOrderAt (fun ε : ℝ ↦ ε ^ m) 0 = m := by
    rw [show (fun ε : ℝ ↦ ε ^ m) = (· - (0 : ℝ)) ^ m from funext fun _ ↦ by simp,
      analyticOrderAt_centeredMonomial]
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp
    (by simpa [hpow] using ha.analyticOrderAt_le_of_isBigO hO) k hk
theorem IsAnalyticBigO1.of_analyticAt_sub_sum {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    IsAnalyticBigO1
      (fun ε ↦ f ε - ∑ i ∈ Finset.range n, (ε ^ i / i.factorial) * iteratedDeriv i f 0) n := by
  obtain ⟨F, hFa, hF⟩ := hf.exists_eventuallyEq_sum_add_pow_mul n
  exact (IsAnalyticBigO1.of_pow_mul n hFa).congr (by
    filter_upwards [hF] with ε hε; simp only [smul_eq_mul] at hε ⊢; linarith)
theorem IsAnalyticBigO1.comp_isAnalyticBigO1 {R φ : ℝ → ℝ} {m k : ℕ} (hk : 0 < k)
    (hR : IsAnalyticBigO1 R m) (hφ : IsAnalyticBigO1 φ k) :
    IsAnalyticBigO1 (fun ε ↦ R (φ ε)) (m * k) := by
  have hφ0 := hφ.eq_zero_of_pos hk
  rcases (IsAnalyticBigO1_def _ _).1 hR with ⟨haR, C, hC, hRbd⟩
  rcases (IsAnalyticBigO1_def _ _).1 hφ with ⟨haφ, K, _, hφbd⟩
  have ht : Tendsto φ (𝓝 0) (𝓝 0) := by simpa [hφ0] using haφ.continuousAt.tendsto
  refine (IsAnalyticBigO1_def _ _).2 ⟨haR.comp_of_eq haφ hφ0, C * K ^ m, by positivity, ?_⟩
  filter_upwards [ht.eventually hRbd, hφbd] with ε h1 h2; rw [Real.norm_eq_abs] at h1 h2 ⊢
  rw [show C * K ^ m * |ε| ^ (m * k) = C * (K * |ε| ^ k) ^ m by rw [mul_pow, ← pow_mul]; ring]
  exact h1.trans <| mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h2 m) hC.le
theorem IsAnalyticBigO1.inv_one_add {r : ℝ → ℝ} {m : ℕ} (hm : 0 < m)
    (hr : IsAnalyticBigO1 r m) : IsAnalyticBigO1 (fun ε ↦ (1 + r ε)⁻¹ - 1) m := by
  have h1r0 : 1 + r 0 ≠ 0 := by simp [hr.eq_zero_of_pos hm]
  have ha_den : AnalyticAt ℝ (fun ε ↦ 1 + r ε) 0 := analyticAt_const.add hr.analyticAt
  refine (hr.neg.mul_analyticAt (ha_den.inv h1r0)).congr ?_
  filter_upwards [ha_den.continuousAt.eventually_ne h1r0] with ε _
  change -(r ε) * (1 + r ε)⁻¹ = (1 + r ε)⁻¹ - 1; field_simp; ring
end BigO1

section BigO2
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IsAnalyticBigO.analyticAt {R : ℝ × ℝ → E} {M : List (ℕ × ℕ)} (h : IsAnalyticBigO R M) :
    AnalyticAt ℝ R 0 := ((IsAnalyticBigO_def R M).1 h).1
theorem IsAnalyticBigO.congr {R₁ R₂ : ℝ × ℝ → E} {M : List (ℕ × ℕ)} (h : IsAnalyticBigO R₁ M)
    (heq : R₁ =ᶠ[𝓝 0] R₂) : IsAnalyticBigO R₂ M :=
  let ⟨ha, C, hC, hbd⟩ := (IsAnalyticBigO_def _ _).1 h
  (IsAnalyticBigO_def _ _).2
    ⟨ha.congr heq, C, hC, by filter_upwards [heq, hbd] with p h1 h2; rwa [← h1]⟩
theorem IsAnalyticBigO.add {R₁ R₂ : ℝ × ℝ → E} {M : List (ℕ × ℕ)}
    (h₁ : IsAnalyticBigO R₁ M) (h₂ : IsAnalyticBigO R₂ M) :
    IsAnalyticBigO (fun p ↦ R₁ p + R₂ p) M :=
  let ⟨ha₁, C₁, _, hb₁⟩ := (IsAnalyticBigO_def _ _).1 h₁
  let ⟨ha₂, C₂, _, hb₂⟩ := (IsAnalyticBigO_def _ _).1 h₂
  (IsAnalyticBigO_def _ _).2 ⟨ha₁.add ha₂, C₁ + C₂, by positivity, by
    filter_upwards [hb₁, hb₂] with p h1 h2; linarith [norm_add_le (R₁ p) (R₂ p)]⟩
theorem IsAnalyticBigO.comp_snd_zero {R : ℝ × ℝ → E} {M : List (ℕ × ℕ)}
    (h : IsAnalyticBigO R M) (hM : ∀ mn ∈ M, 1 ≤ mn.2) : ∀ᶠ δ : ℝ in 𝓝 0, R (δ, 0) = 0 := by
  rcases (IsAnalyticBigO_def _ _).1 h with ⟨_, C, _, hbd⟩
  have ht : Tendsto (fun δ : ℝ ↦ (δ, (0 : ℝ))) (𝓝 0) (𝓝 (0, 0)) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto
  filter_upwards [ht.eventually hbd] with δ hδ
  have hsum : (M.map fun mn ↦ |δ| ^ mn.1 * |(0 : ℝ)| ^ mn.2).sum = 0 := by
    rw [abs_zero]; refine List.sum_eq_zero fun x hx ↦ ?_
    obtain ⟨mn, hmn, rfl⟩ := List.mem_map.1 hx
    rw [zero_pow (by have := hM mn hmn; omega), mul_zero]
  rwa [hsum, mul_zero, norm_le_zero_iff] at hδ

private lemma list_sum_comp_two_le {M : List (ℕ × ℕ)} {d₁ d₂ m : ℕ} {x y z K₁ K₂ : ℝ}
    (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hx : |x| ≤ K₁ * |z| ^ d₁) (hy : |y| ≤ K₂ * |z| ^ d₂)
    (hz : |z| ≤ 1) (hM : ∀ mn ∈ M, m ≤ d₁ * mn.1 + d₂ * mn.2) : (M.map fun mn ↦
      |x| ^ mn.1 * |y| ^ mn.2).sum ≤ (M.map fun mn ↦ K₁ ^ mn.1 * K₂ ^ mn.2).sum * |z| ^ m := by
  induction M with | nil => simp | cons mn M ih =>
    simp only [List.map_cons, List.sum_cons, add_mul]
    have h1 := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hx mn.1)
      (pow_le_pow_left₀ (abs_nonneg _) hy mn.2) (by positivity) (by positivity)
    have h2 : (K₁ * |z| ^ d₁) ^ mn.1 * (K₂ * |z| ^ d₂) ^ mn.2 =
        K₁ ^ mn.1 * K₂ ^ mn.2 * |z| ^ (d₁ * mn.1 + d₂ * mn.2) := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, pow_add]; ring
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (abs_nonneg _) hz
      (hM mn (by simp))) (by positivity : 0 ≤ K₁ ^ mn.1 * K₂ ^ mn.2)
    exact add_le_add (h1.trans (h2 ▸ h3)) (ih fun m' hm' ↦ hM m' (List.mem_cons_of_mem _ hm'))

theorem IsAnalyticBigO.comp_pair {R : ℝ × ℝ → E} {M : List (ℕ × ℕ)} {φ₁ φ₂ : ℝ → ℝ}
    {d₁ d₂ m : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hR : IsAnalyticBigO R M)
    (hφ₁ : IsAnalyticBigO1 φ₁ d₁) (hφ₂ : IsAnalyticBigO1 φ₂ d₂)
    (hM : ∀ mn ∈ M, m ≤ d₁ * mn.1 + d₂ * mn.2) : IsAnalyticBigO1 (fun ε ↦ R (φ₁ ε, φ₂ ε)) m := by
  have h10 := hφ₁.eq_zero_of_pos hd₁; have h20 := hφ₂.eq_zero_of_pos hd₂
  rcases (IsAnalyticBigO_def _ _).1 hR with ⟨haR, C, hC, hRbd⟩
  rcases (IsAnalyticBigO1_def _ _).1 hφ₁ with ⟨ha1, K₁, hK₁, hbd₁⟩
  rcases (IsAnalyticBigO1_def _ _).1 hφ₂ with ⟨ha2, K₂, hK₂, hbd₂⟩
  have ht : Tendsto (fun ε ↦ (φ₁ ε, φ₂ ε)) (𝓝 0) (𝓝 (0, 0)) := by
    simpa [h10, h20] using (ha1.continuousAt.prodMk ha2.continuousAt).tendsto
  set C' : ℝ := C * ((M.map fun mn ↦ K₁ ^ mn.1 * K₂ ^ mn.2).sum + 1)
  have hsum0 : 0 ≤ (M.map fun mn ↦ K₁ ^ mn.1 * K₂ ^ mn.2).sum := List.sum_nonneg fun x hx ↦ by
    obtain ⟨mn, _, rfl⟩ := List.mem_map.1 hx; positivity
  refine (IsAnalyticBigO1_def _ _).2
    ⟨haR.comp_of_eq (ha1.prod ha2) (Prod.ext h10 h20), C', by positivity, ?_⟩
  filter_upwards [ht.eventually hRbd, hbd₁, hbd₂, Metric.ball_mem_nhds (0 : ℝ) one_pos]
    with ε h1 hb1 hb2 hball
  have hz : |ε| ≤ 1 := (by simpa [Metric.mem_ball, dist_zero_right] using hball : |ε| < 1).le
  have hl := mul_le_mul_of_nonneg_left (list_sum_comp_two_le hK₁.le hK₂.le hb1 hb2 hz hM) hC.le
  refine h1.trans (hl.trans ?_); simp only [C']; nlinarith [pow_nonneg (abs_nonneg ε) m]

theorem IsAnalyticBigO.comp_curve {R : ℝ × ℝ → E} {M : List (ℕ × ℕ)} {φ : ℝ → ℝ}
    {d m : ℕ} (hd : 1 ≤ d) (hR : IsAnalyticBigO R M) (hφ : IsAnalyticBigO1 φ d)
    (hM : ∀ mn ∈ M, m ≤ d * mn.1 + mn.2) : IsAnalyticBigO1 (fun ε ↦ R (φ ε, ε)) m :=
  hR.comp_pair hd le_rfl hφ
    ((IsAnalyticBigO1_def _ _).2 ⟨analyticAt_id, 1, one_pos, .of_forall fun _ ↦ by simp⟩)
    fun mn hmn ↦ by simpa using hM mn hmn

theorem IsAnalyticBigO.fderiv_fst_comp_curve {R : ℝ × ℝ → ℝ} {M : List (ℕ × ℕ)} {φ : ℝ → ℝ}
    (hR : IsAnalyticBigO R M) (hM2 : ∀ mn ∈ M, 1 ≤ mn.2) (hM3 : ∀ mn ∈ M, 3 ≤ mn.1 + mn.2)
    (hφ : IsAnalyticBigO1 φ 2) : IsAnalyticBigO1 (fun ε ↦ fderiv ℝ R (φ ε, ε) (1, 0)) 2 := by
  let D : ℝ × ℝ → ℝ × ℝ → ℝ := fun w p ↦ fderiv ℝ R p w
  have hD (w : ℝ × ℝ) : AnalyticAt ℝ (D w) 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ w).analyticAt _).comp hR.analyticAt.fderiv
  have hφ0 := hφ.eq_zero_of_pos (by decide); let g : ℝ → ℝ := fun ε ↦ D (1, 0) (φ ε, ε)
  have hg : AnalyticAt ℝ g 0 :=
    (hD _).comp_of_eq (hφ.analyticAt.prod analyticAt_id) (Prod.ext hφ0 rfl)
  have hg0 : g 0 = 0 := by
    have h0 := hR.analyticAt.differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f := fun δ : ℝ ↦ (δ, (0 : ℝ))) 0
      ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ)))
    change HasDerivAt (fun δ : ℝ ↦ R (δ, 0)) (fderiv ℝ R (0, 0) (1, 0)) 0 at h0
    have hd0 : deriv (fun δ : ℝ ↦ R (δ, 0)) 0 = 0 := by
      rw [Filter.EventuallyEq.deriv_eq (hR.comp_snd_zero hM2)]; simp
    simpa [g, D, hφ0, h0.deriv] using hd0
  have hline (u v : ℝ) :
      u * fderiv ℝ (D (1, 0)) 0 (u, v) + v * fderiv ℝ (D (0, 1)) 0 (u, v) = 0 := by
    have hlin (c : ℝ) : IsAnalyticBigO1 (fun t : ℝ ↦ c * t) 1 :=
      (pow_bigO1 1).const_mul c |>.congr (.of_forall fun t ↦ by ring)
    have h2 : iteratedDeriv 2 (fun t : ℝ ↦ R (u * t, v * t)) 0 = 0 :=
      (hR.comp_pair le_rfl le_rfl (hlin u) (hlin v) fun mn hmn ↦ by
        simpa using hM3 mn hmn).iteratedDeriv_eq_zero (k := 2) (by decide)
    have hl (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (u * s, v * s)) (u, v) t := by
      simpa using ((hasDerivAt_id t).const_mul u).prodMk ((hasDerivAt_id t).const_mul v)
    have hdev : deriv (fun t : ℝ ↦ R (u * t, v * t)) =ᶠ[𝓝 0]
        fun t ↦ u * D (1, 0) (u * t, v * t) + v * D (0, 1) (u * t, v * t) := by
      have ht : Tendsto (fun t : ℝ ↦ (u * t, v * t)) (𝓝 0) (𝓝 (0, 0)) := by
        simpa using (by fun_prop : Continuous fun t : ℝ ↦ (u * t, v * t)).tendsto 0
      filter_upwards [ht.eventually hR.analyticAt.eventually_analyticAt] with t ht
      have hfd := ht.differentiableAt.hasFDerivAt.comp_hasDerivAt
        (f := fun s : ℝ ↦ (u * s, v * s)) t (hl t)
      have hsp : (u, v) = u • ((1, 0) : ℝ × ℝ) + v • ((0, 1) : ℝ × ℝ) := by ext <;> simp
      rw [show deriv (fun s ↦ R (u * s, v * s)) t = fderiv ℝ R (u * t, v * t) (u, v) from hfd.deriv,
        hsp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [iteratedDeriv_succ', iteratedDeriv_one, hdev.deriv_eq] at h2
    have hc (w : ℝ × ℝ) : HasDerivAt (fun t ↦ D w (u * t, v * t)) (fderiv ℝ (D w) 0 (u, v)) 0 :=
      (by rw [show (u * (0 : ℝ), v * (0 : ℝ)) = 0 by simp]
          exact (hD w).differentiableAt.hasFDerivAt :
        HasFDerivAt (D w) (fderiv ℝ (D w) 0) (u * 0, v * 0)).comp_hasDerivAt
        (l := D w) (f := fun s : ℝ ↦ (u * s, v * s)) 0 (hl 0)
    rwa [((hc (1, 0)).const_mul u).fun_add ((hc (0, 1)).const_mul v) |>.deriv] at h2
  have h10 : fderiv ℝ (D (1, 0)) 0 (1, 0) = 0 := by simpa using hline 1 0
  have h01 : fderiv ℝ (D (0, 1)) 0 (0, 1) = 0 := by simpa using hline 0 1
  have h11 : fderiv ℝ (D (1, 0)) 0 (0, 1) + fderiv ℝ (D (0, 1)) 0 (1, 0) = 0 := by
    have h := hline 1 1; rw [show ((1, 1) : ℝ × ℝ) = (1, 0) + (0, 1) by ext <;> simp,
      map_add, map_add, h10, h01] at h; linarith
  have hsym : fderiv ℝ (D (1, 0)) 0 (0, 1) = fderiv ℝ (D (0, 1)) 0 (1, 0) := by
    have hda (v : ℝ × ℝ) : fderiv ℝ (D v) 0 =
        (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ R) 0) :=
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp 0
        hR.analyticAt.fderiv.differentiableAt.hasFDerivAt).fderiv
    simpa [D, hda] using (hR.analyticAt.contDiffAt.isSymmSndFDerivAt_of_omega (1, 0) (0, 1)).symm
  have hg1 : deriv g 0 = 0 := by
    have hφ1 : deriv φ 0 = 0 := by
      simpa [iteratedDeriv_one] using hφ.iteratedDeriv_eq_zero (k := 1) (by decide)
    have hφd : HasDerivAt φ 0 0 := by
      simpa [hφ1] using hφ.analyticAt.differentiableAt.hasDerivAt
    have hptφ : (φ 0, (0 : ℝ)) = 0 := Prod.ext hφ0 rfl
    have hfdg : HasFDerivAt (D (1, 0)) (fderiv ℝ (D (1, 0)) 0) (φ 0, 0) := by
      rw [hptφ]; exact (hD (1, 0)).differentiableAt.hasFDerivAt
    have hdg : HasDerivAt g (fderiv ℝ (D (1, 0)) 0 (0, 1)) 0 :=
      hfdg.comp_hasDerivAt (f := fun ε ↦ (φ ε, ε)) 0 (hφd.prodMk (hasDerivAt_id 0))
    rw [hdg.deriv]; linarith
  refine (IsAnalyticBigO1.of_analyticAt_sub_sum hg 2).congr (.of_forall fun ε ↦ ?_)
  simp [Finset.sum_range_succ, hg0, hg1, g, D]

/-- One-step Hadamard factorization in the first variable for bivariate analytic maps at `0`. -/
theorem hadamard_fst {f : ℝ × ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ q : ℝ × ℝ → ℝ, AnalyticAt ℝ q 0 ∧
      (∀ᶠ ε : ℝ in 𝓝 0, q (0, ε) = fderiv ℝ f (0, ε) (1, 0)) ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 0, f p = f (0, p.2) + p.1 * q p := by
  let L : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun t ↦ (t • ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
    ((1, 0) : ℝ × ℝ) + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((0, 1) : ℝ × ℝ)
  have hLa (t : ℝ) (p : ℝ × ℝ) : L t p = (t * p.1, p.2) := by ext <;> simp [L, smul_eq_mul]
  have hnm (t : ℝ) (ht : 0 ≤ t ∧ t ≤ 1) (p : ℝ × ℝ) : max |t * p.1| |p.2| ≤ max |p.1| |p.2| := by
    rw [abs_mul, abs_of_nonneg ht.1]; exact max_le
      ((mul_le_of_le_one_left (abs_nonneg _) ht.2).trans (le_max_left _ _)) (le_max_right _ _)
  let D₁ : ℝ × ℝ → ℝ := fun p ↦ fderiv ℝ f p (1, 0)
  let q : ℝ × ℝ → ℝ := fun p ↦ ∫ t in (0 : ℝ)..1, D₁ (L t p)
  have hD₁ : AnalyticAt ℝ D₁ 0 :=
    ((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).analyticAt _).comp hf.fderiv
  have hq : AnalyticAt ℝ q 0 := by
    refine (hD₁.intervalIntegral_comp (by fun_prop : Continuous L).aestronglyMeasurable
      (.of_forall fun t ht ↦ (L t).opNorm_le_bound zero_le_one fun p ↦ ?_)).congr
      (.of_forall fun p ↦ intervalIntegral.integral_congr fun t _ ↦ by rw [zero_add, sub_zero])
    rw [hLa, one_mul]; exact hnm t (Ioc_subset_Icc_self <| by rwa [uIoc_of_le zero_le_one] at ht) p
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hf.eventually_analyticAt
  refine ⟨q, hq, ?_, ?_⟩
  · filter_upwards [((continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually
      (Metric.ball_mem_nhds (0 : ℝ × ℝ) hρ))] with ε _
    have hL0 (t : ℝ) : L t (0, ε) = (0, ε) := by rw [hLa, mul_zero]
    simp only [q, hL0, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, D₁]
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hρ] with p hp
    have hmem (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) : (t * p.1, p.2) ∈ Metric.ball 0 ρ := by
      rw [Set.uIcc_of_le zero_le_one] at ht; rw [Metric.mem_ball, dist_zero_right] at hp ⊢
      exact lt_of_le_of_lt (hnm t ht p) hp
    have hderiv (t : ℝ) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
        HasDerivAt (fun s : ℝ ↦ f (s * p.1, p.2)) (p.1 * D₁ (t * p.1, p.2)) t := by
      have hf' := (hball _ (hmem t ht)).differentiableAt.hasFDerivAt.comp_hasDerivAt
        (f := fun s : ℝ ↦ (s * p.1, p.2)) t
        (by simpa using ((hasDerivAt_id t).mul_const p.1).prodMk (hasDerivAt_const t p.2))
      rwa [show (p.1, (0 : ℝ)) = p.1 • ((1, 0) : ℝ × ℝ) by ext <;> simp, map_smul, smul_eq_mul]
        at hf'
    have hcont : ContinuousOn (fun t : ℝ ↦ p.1 * D₁ (t * p.1, p.2)) (Set.uIcc 0 1) := fun t ht ↦
      (continuousAt_const.mul (ContinuousAt.comp_of_eq
        (((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).analyticAt _).comp
          (hball _ (hmem t ht)).fderiv).continuousAt
        (by fun_prop : Continuous fun s ↦ (s * p.1, p.2)).continuousAt rfl)).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [intervalIntegral.integral_const_mul] at hftc
    simp only [q, hLa, one_mul, zero_mul] at hftc ⊢
    linarith

/-- Two-step Hadamard expansion in the first variable for bivariate analytic maps at `0`. -/
theorem hadamard_fst_twice {g : ℝ × ℝ → ℝ} (hg : AnalyticAt ℝ g 0) :
    ∃ q₂ : ℝ × ℝ → ℝ, AnalyticAt ℝ q₂ 0 ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 0,
      g p = g (0, p.2) + p.1 * fderiv ℝ g (0, p.2) (1, 0) + p.1 ^ 2 * q₂ p := by
  obtain ⟨q₁, hq₁, hq1_0, hq1_eq⟩ := hadamard_fst hg
  obtain ⟨q₂, hq₂, _, hq2_eq⟩ := hadamard_fst hq₁
  exact ⟨q₂, hq₂, by
    filter_upwards [hq1_eq, hq2_eq, continuous_snd.continuousAt.tendsto.eventually hq1_0]
      with p h1 h2 h0; rw [h1, h2, h0]; ring⟩
end BigO2

/-! ### 2. Spectral and Analytic Properties of the 2 × 2 Matrix -/

theorem discrD_eq_neg_dPlus_mul_dMinus (H : InstabilityAssumptionH) (μ ε : ℝ) :
    discrD H μ ε = -(dPlus H μ ε * dMinus H μ ε) := by
  simp only [discrD_def, dPlus_def, dMinus_def]; ring

theorem charpoly_matL (H : InstabilityAssumptionH) (μ ε : ℝ) :
    (matL H μ ε).charpoly = (X - C (eigPlus H μ ε)) * (X - C (eigMinus H μ ε)) := by
  rw [Matrix.charpoly_fin_two]
  have htr : (matL H μ ε).trace = Complex.I * ((sumS H μ ε : ℝ) : ℂ) := by
    rw [Matrix.trace_fin_two, matL_def]; dsimp only [Matrix.of_apply]
    simp only [sumS_def]; push_cast; ring
  have hdet : (matL H μ ε).det = ((H.α (μ, ε) * H.γ (μ, ε) - H.β (μ, ε) ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two, matL_def]; dsimp only [Matrix.of_apply]
    push_cast; linear_combination -((H.α (μ, ε) : ℂ) * (H.γ (μ, ε) : ℂ)) * Complex.I_sq
  have hsum : eigPlus H μ ε + eigMinus H μ ε = Complex.I * ((sumS H μ ε : ℝ) : ℂ) := by
    simp only [eigPlus_def, eigMinus_def]; split_ifs <;> push_cast <;> ring
  have hprod : eigPlus H μ ε * eigMinus H μ ε =
      ((H.α (μ, ε) * H.γ (μ, ε) - H.β (μ, ε) ^ 2 : ℝ) : ℂ) := by
    by_cases hD : 0 ≤ discrD H μ ε <;> simp only [eigPlus_def, eigMinus_def, hD, ↓reduceIte]
    · rw [show (((Real.sqrt (discrD H μ ε) / 2 : ℝ) : ℂ) +
            Complex.I * ((sumS H μ ε / 2 : ℝ) : ℂ)) *
          (((-Real.sqrt (discrD H μ ε) / 2 : ℝ) : ℂ) +
            Complex.I * ((sumS H μ ε / 2 : ℝ) : ℂ)) =
          -((Real.sqrt (discrD H μ ε) / 2 : ℝ) : ℂ) ^ 2 +
            Complex.I ^ 2 * ((sumS H μ ε / 2 : ℝ) : ℂ) ^ 2 by push_cast; ring, Complex.I_sq]
      norm_cast; rw [div_pow, Real.sq_sqrt hD]
      simp [discrD_def, traceT_def, sumS_def]; ring
    · rw [show (Complex.I * (((sumS H μ ε + Real.sqrt (-discrD H μ ε)) / 2 : ℝ) : ℂ)) *
          (Complex.I * (((sumS H μ ε - Real.sqrt (-discrD H μ ε)) / 2 : ℝ) : ℂ)) =
          Complex.I ^ 2 * ((((sumS H μ ε) ^ 2 - Real.sqrt (-discrD H μ ε) ^ 2) / 4 : ℝ) : ℂ)
          by push_cast; ring, Complex.I_sq]
      norm_cast; rw [Real.sq_sqrt (by linarith)]
      simp [discrD_def, traceT_def, sumS_def]; ring
  rw [htr, hdet, ← hsum, ← hprod]; simp only [map_add, map_mul]; ring

theorem mem_spectrum_matL_iff (H : InstabilityAssumptionH) (μ ε : ℝ) (z : ℂ) :
    z ∈ spectrum ℂ (matL H μ ε) ↔ z = eigPlus H μ ε ∨ z = eigMinus H μ ε := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, charpoly_matL]
  simp [sub_eq_zero]
theorem eigPlus_re_ne_zero_iff (H : InstabilityAssumptionH) (μ ε : ℝ) :
    (eigPlus H μ ε).re ≠ 0 ↔ 0 < discrD H μ ε := by
  by_cases hD : 0 ≤ discrD H μ ε
  · simp [eigPlus_def, hD, hD.lt_iff_ne']
  · simp [eigPlus_def, hD, not_lt.2 (le_of_not_ge hD)]
theorem eigMinus_re_ne_zero_iff (H : InstabilityAssumptionH) (μ ε : ℝ) :
    (eigMinus H μ ε).re ≠ 0 ↔ 0 < discrD H μ ε := by
  by_cases hD : 0 ≤ discrD H μ ε
  · simp [eigMinus_def, hD, hD.lt_iff_ne']
  · simp [eigMinus_def, hD, not_lt.2 (le_of_not_ge hD)]
theorem eigPlus_re_eq_neg_eigMinus_re (H : InstabilityAssumptionH) (μ ε : ℝ) :
    (eigPlus H μ ε).re = -(eigMinus H μ ε).re := by
  by_cases hD : 0 ≤ discrD H μ ε <;> simp [eigPlus_def, eigMinus_def, hD]; ring
theorem exists_spectrum_re_ne_zero_iff (H : InstabilityAssumptionH) (μ ε : ℝ) :
    (∃ z ∈ spectrum ℂ (matL H μ ε), z.re ≠ 0) ↔ 0 < discrD H μ ε := by
  refine ⟨fun ⟨z, hz, hre⟩ ↦ ?_, fun hD ↦ ⟨eigPlus H μ ε,
    (mem_spectrum_matL_iff H μ ε _).2 (Or.inl rfl), (eigPlus_re_ne_zero_iff H μ ε).2 hD⟩⟩
  rcases (mem_spectrum_matL_iff H μ ε z).1 hz with rfl | rfl
  · exact (eigPlus_re_ne_zero_iff H μ ε).1 hre
  · exact (eigMinus_re_ne_zero_iff H μ ε).1 hre

theorem eventually_beta_snd_zero (H : InstabilityAssumptionH) :
    ∀ᶠ μ in 𝓝 H.muStar, H.β (μ, 0) = 0 := by
  have hb0 := H.expb.comp_snd_zero fun mn hmn ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmn
    rcases hmn with rfl | rfl | rfl | rfl <;> decide
  have hc : ContinuousAt (fun μ : ℝ ↦ μ - H.muStar) H.muStar :=
    continuousAt_id.sub continuousAt_const
  filter_upwards [(by simpa using hc.tendsto :
    Tendsto (fun μ ↦ μ - H.muStar) (𝓝 H.muStar) (𝓝 0)).eventually hb0] with μ hμ; simpa using hμ
theorem expT_zero (H : InstabilityAssumptionH) :
    IsAnalyticBigO1 (fun δ ↦ traceT H (H.muStar + δ) 0 - T₁ H * δ) 2 := by
  have ha0 := H.expa.comp_snd_zero fun mn hmn ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmn
    rcases hmn with rfl | rfl | rfl <;> decide
  have hc0 := H.expc.comp_snd_zero fun mn hmn ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmn
    rcases hmn with rfl | rfl | rfl <;> decide
  exact (H.γ₀_exp.sub H.α₀_exp).congr (by
    filter_upwards [ha0, hc0] with δ hδa hδc; simp only [traceT_def, T₁_def]; linarith)
theorem expT (H : InstabilityAssumptionH) : IsAnalyticBigO
    (fun p ↦ traceT H (H.muStar + p.1) p.2 - (traceT H (H.muStar + p.1) 0 + T₂ H * p.2 ^ 2))
    [(0, 3), (1, 2), (2, 1)] := by
  have ha0 := H.expa.comp_snd_zero fun mn hmn ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmn
    rcases hmn with rfl | rfl | rfl <;> decide
  have hc0 := H.expc.comp_snd_zero fun mn hmn ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmn
    rcases hmn with rfl | rfl | rfl <;> decide
  exact (H.expa.add H.expc).congr (by
    filter_upwards [continuous_fst.continuousAt.tendsto.eventually ha0,
      continuous_fst.continuousAt.tendsto.eventually hc0] with p hpa hpc
    simp only [traceT_def, T₂_def] at hpa hpc ⊢; linarith)
theorem traceT_muStar_zero (H : InstabilityAssumptionH) : traceT H H.muStar 0 = 0 := by
  simpa using (expT_zero H).eq_zero_of_pos (by decide)
theorem deriv_traceT_fst_muStar (H : InstabilityAssumptionH) :
    deriv (fun μ ↦ traceT H μ 0) H.muStar = T₁ H := by
  have haT : AnalyticAt ℝ (fun μ ↦ traceT H μ 0) H.muStar := by
    simp only [traceT_def]
    exact (H.analytic_α.fun_add H.analytic_γ).comp_of_eq
      (analyticAt_id.prod analyticAt_const) rfl
  have h1 := haT.differentiableAt.hasDerivAt.comp_of_eq 0
    ((hasDerivAt_id 0).const_add H.muStar) (by simp)
  change HasDerivAt (fun δ ↦ traceT H (H.muStar + δ) 0)
    (deriv (fun μ ↦ traceT H μ 0) H.muStar * 1) 0 at h1
  have hd0 := (h1.fun_sub ((hasDerivAt_id 0).const_mul (T₁ H))).deriv
  have h0 : deriv (fun δ ↦ traceT H (H.muStar + δ) 0 - T₁ H * δ) 0 = 0 := by
    simpa [iteratedDeriv_one] using (expT_zero H).iteratedDeriv_eq_zero (k := 1) (by decide)
  simp only [id_eq, mul_one] at hd0; linarith
theorem dPlus_muStar_zero (H : InstabilityAssumptionH) : dPlus H H.muStar 0 = 0 := by
  simp [dPlus_def, traceT_muStar_zero H, (eventually_beta_snd_zero H).self_of_nhds]
theorem dMinus_muStar_zero (H : InstabilityAssumptionH) : dMinus H H.muStar 0 = 0 := by
  simp [dMinus_def, traceT_muStar_zero H, (eventually_beta_snd_zero H).self_of_nhds]
theorem deriv_dPlus_fst_muStar (H : InstabilityAssumptionH) :
    deriv (fun μ ↦ dPlus H μ 0) H.muStar = T₁ H := by
  have heq : (fun μ ↦ dPlus H μ 0) =ᶠ[𝓝 H.muStar] (fun μ ↦ traceT H μ 0) := by
    filter_upwards [eventually_beta_snd_zero H] with μ hμ; simp [dPlus_def, hμ]
  rw [Filter.EventuallyEq.deriv_eq heq, deriv_traceT_fst_muStar]
theorem deriv_dMinus_fst_muStar (H : InstabilityAssumptionH) :
    deriv (fun μ ↦ dMinus H μ 0) H.muStar = T₁ H := by
  have heq : (fun μ ↦ dMinus H μ 0) =ᶠ[𝓝 H.muStar] (fun μ ↦ traceT H μ 0) := by
    filter_upwards [eventually_beta_snd_zero H] with μ hμ; simp [dMinus_def, hμ]
  rw [Filter.EventuallyEq.deriv_eq heq, deriv_traceT_fst_muStar]

/-! ### 3. Implicit Functions and Instability Criterion -/

private def implicitRoot (F : ℝ × ℝ → ℝ) (μ₀ d : ℝ) (hFa : AnalyticAt ℝ F (μ₀, 0))
    (hF0 : F (μ₀, 0) = 0) (hd : deriv (fun μ ↦ F (μ, 0)) μ₀ = d) (hd0 : d ≠ 0) : ℝ → ℝ :=
  Classical.choose <| AnalyticAt.exists_analyticAt_eventually_eq_zero_iff
    (f := fun p : ℝ × ℝ ↦ F (p.2, p.1)) (u := (0, μ₀))
    (hFa.comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl) hF0 (by simpa [hd] using hd0)
private lemma implicitRoot_spec (F : ℝ × ℝ → ℝ) (μ₀ d : ℝ) (hFa : AnalyticAt ℝ F (μ₀, 0))
    (hF0 : F (μ₀, 0) = 0) (hd : deriv (fun μ ↦ F (μ, 0)) μ₀ = d) (hd0 : d ≠ 0) :
    let g := implicitRoot F μ₀ d hFa hF0 hd hd0
    AnalyticAt ℝ g 0 ∧ g 0 = μ₀ ∧ (∀ᶠ ε in 𝓝 0, F (g ε, ε) = 0) :=
  let h := Classical.choose_spec <| AnalyticAt.exists_analyticAt_eventually_eq_zero_iff
    (f := fun p : ℝ × ℝ ↦ F (p.2, p.1)) (u := (0, μ₀))
    (hFa.comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl) hF0 (by simpa [hd] using hd0)
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Analytic curve `μ₀(ε)` solving `T(μ₀(ε), ε) = 0` near `ε = 0` (`\label{impfunc}`). -/
def mu0Fun (H : InstabilityAssumptionH) : ℝ → ℝ := implicitRoot (fun p ↦ traceT H p.1 p.2)
  H.muStar (T₁ H) (by simp only [traceT_def]; exact H.analytic_α.fun_add H.analytic_γ)
  (traceT_muStar_zero H) (deriv_traceT_fst_muStar H) (T₁_pos H).ne'
/-- Analytic curve `μ₊(ε)` solving `d₊(μ₊(ε), ε) = 0` near `ε = 0` (`\label{impfunc}`). -/
def muPlusFun (H : InstabilityAssumptionH) : ℝ → ℝ := implicitRoot (fun p ↦ dPlus H p.1 p.2)
  H.muStar (T₁ H) (by
    simp only [dPlus_def, traceT_def]
    exact (H.analytic_α.fun_add H.analytic_γ).fun_add (analyticAt_const.fun_mul H.analytic_β))
  (dPlus_muStar_zero H) (deriv_dPlus_fst_muStar H) (T₁_pos H).ne'
/-- Analytic curve `μ₋(ε)` solving `d₋(μ₋(ε), ε) = 0` near `ε = 0` (`\label{impfunc}`). -/
def muMinusFun (H : InstabilityAssumptionH) : ℝ → ℝ := implicitRoot (fun p ↦ dMinus H p.1 p.2)
  H.muStar (T₁ H) (by
    simp only [dMinus_def, traceT_def]
    exact (H.analytic_α.fun_add H.analytic_γ).fun_sub (analyticAt_const.fun_mul H.analytic_β))
  (dMinus_muStar_zero H) (deriv_dMinus_fst_muStar H) (T₁_pos H).ne'
/-- Lower boundary curve `μ_∧(ε) = min(μ₊(ε), μ₋(ε))` (`\label{muminmumax}`). -/
def muWedge (H : InstabilityAssumptionH) (ε : ℝ) : ℝ := min (muPlusFun H ε) (muMinusFun H ε)
theorem muWedge_def (H : InstabilityAssumptionH) (ε : ℝ) :
    muWedge H ε = min (muPlusFun H ε) (muMinusFun H ε) := by rfl
/-- Upper boundary curve `μ_∨(ε) = max(μ₊(ε), μ₋(ε))` (`\label{muminmumax}`). -/
def muVee (H : InstabilityAssumptionH) (ε : ℝ) : ℝ := max (muPlusFun H ε) (muMinusFun H ε)
theorem muVee_def (H : InstabilityAssumptionH) (ε : ℝ) :
    muVee H ε = max (muPlusFun H ε) (muMinusFun H ε) := by rfl

private lemma mu0Fun_spec (H : InstabilityAssumptionH) : AnalyticAt ℝ (mu0Fun H) 0 ∧
    mu0Fun H 0 = H.muStar ∧ ∀ᶠ ε in 𝓝 0, traceT H (mu0Fun H ε) ε = 0 := implicitRoot_spec ..
private lemma muPlusFun_spec (H : InstabilityAssumptionH) : AnalyticAt ℝ (muPlusFun H) 0 ∧
    muPlusFun H 0 = H.muStar ∧ ∀ᶠ ε in 𝓝 0, dPlus H (muPlusFun H ε) ε = 0 := implicitRoot_spec ..
private lemma muMinusFun_spec (H : InstabilityAssumptionH) : AnalyticAt ℝ (muMinusFun H) 0 ∧
    muMinusFun H 0 = H.muStar ∧ ∀ᶠ ε in 𝓝 0, dMinus H (muMinusFun H ε) ε = 0 :=
  implicitRoot_spec ..
theorem analyticAt_mu0Fun (H : InstabilityAssumptionH) : AnalyticAt ℝ (mu0Fun H) 0 :=
  (mu0Fun_spec H).1
theorem mu0Fun_zero (H : InstabilityAssumptionH) : mu0Fun H 0 = H.muStar := (mu0Fun_spec H).2.1
theorem eventually_traceT_mu0Fun (H : InstabilityAssumptionH) :
    ∀ᶠ ε in 𝓝 0, traceT H (mu0Fun H ε) ε = 0 := (mu0Fun_spec H).2.2
theorem analyticAt_muPlusFun (H : InstabilityAssumptionH) : AnalyticAt ℝ (muPlusFun H) 0 :=
  (muPlusFun_spec H).1
theorem muPlusFun_zero (H : InstabilityAssumptionH) : muPlusFun H 0 = H.muStar :=
  (muPlusFun_spec H).2.1
theorem eventually_dPlus_muPlusFun (H : InstabilityAssumptionH) :
    ∀ᶠ ε in 𝓝 0, dPlus H (muPlusFun H ε) ε = 0 := (muPlusFun_spec H).2.2
theorem analyticAt_muMinusFun (H : InstabilityAssumptionH) : AnalyticAt ℝ (muMinusFun H) 0 :=
  (muMinusFun_spec H).1
theorem muMinusFun_zero (H : InstabilityAssumptionH) : muMinusFun H 0 = H.muStar :=
  (muMinusFun_spec H).2.1
theorem eventually_dMinus_muMinusFun (H : InstabilityAssumptionH) :
    ∀ᶠ ε in 𝓝 0, dMinus H (muMinusFun H ε) ε = 0 := (muMinusFun_spec H).2.2

private lemma mu_exp_aux (H : InstabilityAssumptionH) (c : ℝ) (μf : ℝ → ℝ)
    (ha : AnalyticAt ℝ μf 0) (h0 : μf 0 = H.muStar)
    (heq : ∀ᶠ ε in 𝓝 0, traceT H (μf ε) ε + c * H.β (μf ε, ε) = 0) :
    IsAnalyticBigO1 (fun ε ↦ μf ε - (H.muStar - (T₂ H + c * H.β₁) / T₁ H * ε ^ 2)) 3 := by
  let φ : ℝ → ℝ := fun ε ↦ μf ε - H.muStar
  have hφ1 : IsAnalyticBigO1 φ 1 := by
    simpa [Finset.sum_range_one, φ, h0] using
      IsAnalyticBigO1.of_analyticAt_sub_sum (ha.sub (analyticAt_const (v := H.muStar))) 1
  have step (k : ℕ) (hk1 : 1 ≤ k) (hk : IsAnalyticBigO1 φ k) :
      IsAnalyticBigO1 (fun ε ↦ T₁ H * φ ε + (T₂ H + c * H.β₁) * ε ^ 2) (min (2 * k) 3) := by
    have hT0 := ((expT_zero H).comp_isAnalyticBigO1 hk1 hk).mono (min_le_left (2 * k) 3)
    have hT := ((expT H).comp_curve hk1 hk fun mn hmn ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmn
      rcases hmn with rfl | rfl | rfl <;> omega).mono (min_le_right (2 * k) 3)
    have hbR := (H.expb.comp_curve hk1 hk fun mn hmn ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmn
      rcases hmn with rfl | rfl | rfl | rfl <;> omega).mono (min_le_right (2 * k) 3)
    have hβdiff : IsAnalyticBigO1 (fun ε ↦ H.β (H.muStar + φ ε, ε) - H.β₁ * ε ^ 2)
        (min (2 * k) 3) :=
      (hbR.add ((((hk.mul (pow_bigO1 2)).mono (by omega)).const_mul H.β₂).add
        (((pow_bigO1 4).mono (by omega)).const_mul H.β₃))).congr (.of_forall fun ε ↦ by ring)
    exact ((hT0.add hT).add (hβdiff.const_mul c)).neg.congr (by
      filter_upwards [heq] with ε hε; simp only [φ, add_sub_cancel] at hε ⊢; linarith)
  have hne : T₁ H ≠ 0 := (T₁_pos H).ne'
  have hφ2 : IsAnalyticBigO1 φ 2 := by
    have hT1φ : IsAnalyticBigO1 (fun ε ↦ T₁ H * φ ε) 2 :=
      ((step 1 le_rfl hφ1).sub ((pow_bigO1 2).const_mul (T₂ H + c * H.β₁))).congr
        (.of_forall fun ε ↦ by ring)
    exact (hT1φ.const_mul (T₁ H)⁻¹).congr
      (.of_forall fun ε ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul])
  refine ((step 2 (by decide) hφ2).const_mul (T₁ H)⁻¹).congr (.of_forall fun ε ↦ ?_)
  simp only [φ]; field_simp [hne]; ring

theorem mu0Fun_exp (H : InstabilityAssumptionH) :
    IsAnalyticBigO1 (fun ε ↦ mu0Fun H ε - (H.muStar - (T₂ H / T₁ H) * ε ^ 2)) 3 := by
  simpa using mu_exp_aux H 0 (mu0Fun H) (analyticAt_mu0Fun H) (mu0Fun_zero H)
    (by filter_upwards [eventually_traceT_mu0Fun H] with ε hε; simpa using hε)
theorem muPlusFun_exp (H : InstabilityAssumptionH) : IsAnalyticBigO1
    (fun ε ↦ muPlusFun H ε - (H.muStar - ((T₂ H + 2 * H.β₁) / T₁ H) * ε ^ 2)) 3 := by
  refine (mu_exp_aux H 2 (muPlusFun H) (analyticAt_muPlusFun H) (muPlusFun_zero H) ?_).congr
    (.of_forall fun ε ↦ by ring)
  filter_upwards [eventually_dPlus_muPlusFun H] with ε hε; simpa [dPlus_def] using hε
theorem muMinusFun_exp (H : InstabilityAssumptionH) : IsAnalyticBigO1
    (fun ε ↦ muMinusFun H ε - (H.muStar - ((T₂ H - 2 * H.β₁) / T₁ H) * ε ^ 2)) 3 := by
  refine (mu_exp_aux H (-2) (muMinusFun H) (analyticAt_muMinusFun H) (muMinusFun_zero H)
    ?_).congr (.of_forall fun ε ↦ by ring)
  filter_upwards [eventually_dMinus_muMinusFun H] with ε hε
  simpa [dMinus_def, sub_eq_add_neg, neg_mul] using hε

private lemma mono_zero_iff {f : ℝ → ℝ} {s : Set ℝ} {a : ℝ} (hs : StrictMonoOn f s)
    (ha : a ∈ s) (hfa : f a = 0) {x : ℝ} (hx : x ∈ s) :
    (0 < f x ↔ a < x) ∧ (f x < 0 ↔ x < a) :=
  ⟨⟨fun h ↦ (lt_trichotomy x a).elim (fun h1 ↦ absurd (hs hx ha h1) (by linarith))
      (·.elim (fun heq ↦ absurd (heq ▸ hfa) h.ne') id), fun h ↦ by simpa [hfa] using hs ha hx h⟩,
   ⟨fun h ↦ (lt_trichotomy x a).elim id (·.elim (fun heq ↦ absurd (heq ▸ hfa) h.ne)
      fun h1 ↦ absurd (hs ha hx h1) (by linarith)), fun h ↦ by simpa [hfa] using hs hx ha h⟩⟩

private lemma eq_of_mono_iff {u v d : ℝ} (h : (0 < d ↔ v < u) ∧ (d < 0 ↔ u < v)) (hd : d = 0) :
    u = v := by
  by_contra hne
  exact (lt_or_gt_of_ne hne).elim (fun h1 ↦ by linarith [h.2.2 h1]) fun h1 ↦ by linarith [h.1.2 h1]

private lemma box_of_deriv_pos (H : InstabilityAssumptionH) (F : ℝ × ℝ → ℝ) (μf : ℝ → ℝ)
    (hFa : AnalyticAt ℝ F (H.muStar, 0)) (hF0 : deriv (fun μ ↦ F (μ, 0)) H.muStar = T₁ H)
    (hFeq : ∀ᶠ ε in 𝓝 0, F (μf ε, ε) = 0) :
    ∃ δ > 0, ∃ ε₀ > 0, (∀ ε, |ε| < ε₀ → F (μf ε, ε) = 0) ∧
      ∀ μ ε, |μ - H.muStar| < δ → |μf ε - H.muStar| < δ → |ε| < ε₀ →
        (0 < F (μ, ε) ↔ μf ε < μ) ∧ (F (μ, ε) < 0 ↔ μ < μf ε) := by
  have hder0 : 0 < fderiv ℝ F (H.muStar, 0) (1, 0) := by
    have h1 := hFa.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun μ : ℝ ↦ (μ, (0 : ℝ)))
      H.muStar ((hasDerivAt_id H.muStar).prodMk (hasDerivAt_const H.muStar 0))
    change HasDerivAt (fun μ ↦ F (μ, 0)) (fderiv ℝ F (H.muStar, 0) (1, 0)) H.muStar at h1
    rw [← h1.deriv, hF0]; exact T₁_pos H
  have hcnt : ContinuousAt (fun p ↦ fderiv ℝ F p (1, 0)) (H.muStar, 0) :=
    (((ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × ℝ)).analyticAt _).comp hFa.fderiv).continuousAt
  obtain ⟨δ, hδ, hbox⟩ := Metric.eventually_nhds_iff_ball.1 <|
    hFa.eventually_analyticAt.and (hcnt.eventually (Ioi_mem_nhds hder0))
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 <|
    hFeq.and (Metric.ball_mem_nhds (0 : ℝ) hδ)
  have hb (ε : ℝ) (hε : |ε| < ε₀) := hball ε (by simpa [Metric.mem_ball, dist_zero_right] using hε)
  refine ⟨δ, hδ, ε₀, hε₀, fun ε hε ↦ (hb ε hε).1, fun μ ε hμ hμε hε ↦ ?_⟩
  have hIoo {x : ℝ} (hx : |x - H.muStar| < δ) : x ∈ Ioo (H.muStar - δ) (H.muStar + δ) := by
    obtain ⟨h1, h2⟩ := abs_lt.1 hx; exact ⟨by linarith, by linarith⟩
  have hmem {μ' : ℝ} (hμ' : μ' ∈ Ioo (H.muStar - δ) (H.muStar + δ)) := hbox (μ', ε) (by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq]
    exact max_lt (abs_lt.2 ⟨by linarith [hμ'.1], by linarith [hμ'.2]⟩)
      (by simpa [Real.dist_eq] using (hb ε hε).2))
  have hmono : StrictMonoOn (fun μ' ↦ F (μ', ε)) (Ioo (H.muStar - δ) (H.muStar + δ)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun μ' hμ' ↦ ((hmem hμ').1.continuousAt.comp_of_eq
        (continuous_id.prodMk continuous_const).continuousAt rfl).continuousWithinAt)
      fun μ' hμ' ↦ by
        rw [interior_Ioo] at hμ'
        have hd := (hmem hμ').1.differentiableAt.hasFDerivAt.comp_hasDerivAt
          (f := fun x : ℝ ↦ (x, ε)) μ' ((hasDerivAt_id μ').prodMk (hasDerivAt_const μ' ε))
        change HasDerivAt (fun x ↦ F (x, ε)) (fderiv ℝ F (μ', ε) (1, 0)) μ' at hd
        rw [hd.deriv]; exact (hmem hμ').2
  exact mono_zero_iff hmono (hIoo hμε) (hb ε hε).1 (hIoo hμ)

theorem instability_box_exists (H : InstabilityAssumptionH) :
    ∃ δ₀ > 0, ∃ ε₁ > 0, AnalyticOnNhd ℝ (fun ε ↦ H.β (mu0Fun H ε, ε)) (Metric.ball 0 ε₁) ∧
      (∀ ε, |ε| < ε₁ → |mu0Fun H ε - H.muStar| < δ₀ ∧
        |muPlusFun H ε - H.muStar| < δ₀ ∧ |muMinusFun H ε - H.muStar| < δ₀) ∧
      (∀ ε, |ε| < ε₁ → traceT H (mu0Fun H ε) ε = 0 ∧
        dPlus H (muPlusFun H ε) ε = 0 ∧ dMinus H (muMinusFun H ε) ε = 0) ∧
      ∀ μ ε, |μ - H.muStar| < δ₀ → |ε| < ε₁ →
        (0 < dPlus H μ ε ↔ muPlusFun H ε < μ) ∧ (dPlus H μ ε < 0 ↔ μ < muPlusFun H ε) ∧
        (0 < dMinus H μ ε ↔ muMinusFun H ε < μ) ∧ (dMinus H μ ε < 0 ↔ μ < muMinusFun H ε) := by
  obtain ⟨δ₁, hδ₁, εp, hεp, hp0, hp⟩ := box_of_deriv_pos H (fun p ↦ dPlus H p.1 p.2)
    (muPlusFun H) (by
      simp only [dPlus_def, traceT_def]
      exact (H.analytic_α.fun_add H.analytic_γ).fun_add (analyticAt_const.fun_mul H.analytic_β))
    (deriv_dPlus_fst_muStar H) (eventually_dPlus_muPlusFun H)
  obtain ⟨δ₂, hδ₂, εm, hεm, hm0, hm⟩ := box_of_deriv_pos H (fun p ↦ dMinus H p.1 p.2)
    (muMinusFun H) (by
      simp only [dMinus_def, traceT_def]
      exact (H.analytic_α.fun_add H.analytic_γ).fun_sub (analyticAt_const.fun_mul H.analytic_β))
    (deriv_dMinus_fst_muStar H) (eventually_dMinus_muMinusFun H)
  set δ₀ := min δ₁ δ₂; have hδ₀ : 0 < δ₀ := lt_min hδ₁ hδ₂
  have hβc : AnalyticAt ℝ (fun ε ↦ H.β (mu0Fun H ε, ε)) 0 := H.analytic_β.comp_of_eq
    ((analyticAt_mu0Fun H).prod analyticAt_id) (Prod.ext (mu0Fun_zero H) rfl)
  have hnear {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hg0 : g 0 = H.muStar) :
      ∀ᶠ ε in 𝓝 (0 : ℝ), |g ε - H.muStar| < δ₀ := by
    filter_upwards [((by simpa [hg0] using hg.continuousAt.tendsto :
      Tendsto g (𝓝 0) (𝓝 H.muStar))).eventually (Metric.ball_mem_nhds H.muStar hδ₀)] with ε hε
    simpa [Real.dist_eq] using hε
  obtain ⟨εa, hεa, hba⟩ := Metric.eventually_nhds_iff_ball.1 <|
    hβc.eventually_analyticAt.and ((hnear (analyticAt_mu0Fun H) (mu0Fun_zero H)).and
      ((hnear (analyticAt_muPlusFun H) (muPlusFun_zero H)).and
        ((hnear (analyticAt_muMinusFun H) (muMinusFun_zero H)).and (eventually_traceT_mu0Fun H))))
  set ε₁ := min (min εp εm) εa; have hε₁ : 0 < ε₁ := lt_min (lt_min hεp hεm) hεa
  have ha (ε : ℝ) (hε : |ε| < ε₁) :=
    hba ε (by simpa [Metric.mem_ball, dist_zero_right] using hε.trans_le (min_le_right _ _))
  refine ⟨δ₀, hδ₀, ε₁, hε₁,
    fun ε hε ↦ (hba ε (Metric.ball_subset_ball (min_le_right _ _) hε)).1,
    fun ε hε ↦ ⟨(ha ε hε).2.1, (ha ε hε).2.2.1, (ha ε hε).2.2.2.1⟩,
    fun ε hε ↦ ⟨(ha ε hε).2.2.2.2,
      hp0 ε (hε.trans_le ((min_le_left _ _).trans (min_le_left _ _))),
      hm0 ε (hε.trans_le ((min_le_left _ _).trans (min_le_right _ _)))⟩,
    fun μ ε hμ hε ↦ ?_⟩
  have hP := hp μ ε (hμ.trans_le (min_le_left _ _)) ((ha ε hε).2.2.1.trans_le (min_le_left _ _))
    (hε.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hM := hm μ ε (hμ.trans_le (min_le_right _ _))
    ((ha ε hε).2.2.2.1.trans_le (min_le_right _ _))
    (hε.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  exact ⟨hP.1, hP.2, hM.1, hM.2⟩

theorem maxalternative (H : InstabilityAssumptionH) : ∃ ε₁ > 0, ∀ ε, |ε| < ε₁ →
      (0 < H.β (mu0Fun H ε, ε) → muPlusFun H ε < mu0Fun H ε ∧ mu0Fun H ε < muMinusFun H ε) ∧
      (H.β (mu0Fun H ε, ε) < 0 → muMinusFun H ε < mu0Fun H ε ∧ mu0Fun H ε < muPlusFun H ε) ∧
      (H.β (mu0Fun H ε, ε) = 0 → mu0Fun H ε = muPlusFun H ε ∧ muPlusFun H ε = muMinusFun H ε) ∧
      (muWedge H ε ≤ mu0Fun H ε ∧ mu0Fun H ε ≤ muVee H ε) ∧
      ((muWedge H ε < mu0Fun H ε ∧ mu0Fun H ε < muVee H ε) ↔ H.β (mu0Fun H ε, ε) ≠ 0) := by
  obtain ⟨δ₀, _, ε₁, hε₁, _, hbd, heq, hmono⟩ := instability_box_exists H
  refine ⟨ε₁, hε₁, fun ε hε ↦ ?_⟩
  have hm := hmono (mu0Fun H ε) ε (hbd ε hε).1 hε; have hT0 := (heq ε hε).1
  have hdP : dPlus H (mu0Fun H ε) ε = 2 * H.β (mu0Fun H ε, ε) := by simp [dPlus_def, hT0]
  have hdM : dMinus H (mu0Fun H ε) ε = -(2 * H.β (mu0Fun H ε, ε)) := by simp [dMinus_def, hT0]
  have hpos : 0 < H.β (mu0Fun H ε, ε) → muPlusFun H ε < mu0Fun H ε ∧ mu0Fun H ε < muMinusFun H ε :=
    fun h ↦ ⟨hm.1.1 (by linarith), hm.2.2.2.1 (by linarith)⟩
  have hneg : H.β (mu0Fun H ε, ε) < 0 → muMinusFun H ε < mu0Fun H ε ∧ mu0Fun H ε < muPlusFun H ε :=
    fun h ↦ ⟨hm.2.2.1.1 (by linarith), hm.2.1.1 (by linarith)⟩
  have heq0 :
      H.β (mu0Fun H ε, ε) = 0 → mu0Fun H ε = muPlusFun H ε ∧ muPlusFun H ε = muMinusFun H ε :=
    fun h ↦ let hp := eq_of_mono_iff ⟨hm.1, hm.2.1⟩ (by linarith)
      ⟨hp, hp.symm.trans (eq_of_mono_iff ⟨hm.2.2.1, hm.2.2.2⟩ (by linarith))⟩
  refine ⟨hpos, hneg, heq0, ?_, ?_⟩
  · rcases lt_trichotomy (H.β (mu0Fun H ε, ε)) 0 with h | h | h
    · have ⟨a, b⟩ := hneg h; simp [muWedge, muVee, le_of_lt a, le_of_lt b]
    · have ⟨a, b⟩ := heq0 h; simp [muWedge, muVee, ← a, ← b]
    · have ⟨a, b⟩ := hpos h; simp [muWedge, muVee, le_of_lt a, le_of_lt b]
  · refine ⟨fun ⟨h1, _⟩ h0 ↦ ?_, fun hne ↦ ?_⟩
    · have ⟨a, b⟩ := heq0 h0; simp only [muWedge, ← a, ← b, min_self] at h1; exact lt_irrefl _ h1
    · rcases lt_or_gt_of_ne hne with h | h
      · have ⟨a, b⟩ := hneg h; simp [muWedge, muVee, min_lt_iff, lt_max_iff, a, b]
      · have ⟨a, b⟩ := hpos h; simp [muWedge, muVee, min_lt_iff, lt_max_iff, a, b]

/-- Necessary and sufficient instability criterion (`\label{instacrit}`). -/
theorem instability_criterion (H : InstabilityAssumptionH) : ∃ δ₀ > 0, ∃ ε₁ > 0,
      let R : Set (ℝ × ℝ) := {p | |p.1 - H.muStar| < δ₀ ∧ |p.2| < ε₁ ∧ 0 < discrD H p.1 p.2}
      ([ (∃ μ ε, |μ - H.muStar| < δ₀ ∧ |ε| < ε₁ ∧ ∃ z ∈ spectrum ℂ (matL H μ ε), z.re ≠ 0),
         (∃ μ ε, |μ - H.muStar| < δ₀ ∧ |ε| < ε₁ ∧ (eigPlus H μ ε).re ≠ 0),
         R.Nonempty, (∃ ε, |ε| < ε₁ ∧ H.β (mu0Fun H ε, ε) ≠ 0),
         ¬ (∀ᶠ ε in 𝓝 0, H.β (mu0Fun H ε, ε) = 0),
         (∃ n : ℕ, iteratedDeriv n (fun ε ↦ H.β (mu0Fun H ε, ε)) 0 ≠ 0) ].TFAE) ∧
      (∀ μ ε, |μ - H.muStar| < δ₀ → |ε| < ε₁ →
        (0 < discrD H μ ε ↔ muWedge H ε < μ ∧ μ < muVee H ε) ∧
        ((eigPlus H μ ε).re ≠ 0 ↔ muWedge H ε < μ ∧ μ < muVee H ε) ∧
        ((eigMinus H μ ε).re ≠ 0 ↔ muWedge H ε < μ ∧ μ < muVee H ε) ∧
        ((μ ≤ muWedge H ε ∨ muVee H ε ≤ μ) →
          (eigPlus H μ ε).re = 0 ∧ (eigMinus H μ ε).re = 0)) := by
  obtain ⟨δ₀, hδ₀, ε₁, hε₁, hana, hbd, heq, hmono⟩ := instability_box_exists H
  have hbox_iff : ∀ μ ε, |μ - H.muStar| < δ₀ → |ε| < ε₁ →
      (0 < discrD H μ ε ↔ muWedge H ε < μ ∧ μ < muVee H ε) := fun μ ε hμ hε ↦ by
    have hm := hmono μ ε hμ hε
    rw [discrD_eq_neg_dPlus_mul_dMinus, neg_pos, mul_neg_iff, hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
    rcases le_total (muPlusFun H ε) (muMinusFun H ε) with hle | hle
    · simp only [muWedge, muVee, min_eq_left hle, max_eq_right hle]
      exact ⟨fun h ↦ h.elim id fun ⟨h1, h2⟩ ↦ by linarith, Or.inl⟩
    · simp only [muWedge, muVee, min_eq_right hle, max_eq_left hle]
      exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ by linarith) fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩,
        fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩⟩
  refine ⟨δ₀, hδ₀, ε₁, hε₁, ?_, ?_⟩
  · tfae_have 1 ↔ 2 := by simp only [exists_spectrum_re_ne_zero_iff, eigPlus_re_ne_zero_iff]
    tfae_have 2 ↔ 3 := by
      simp only [eigPlus_re_ne_zero_iff, Set.Nonempty, Set.mem_ofPred_eq, Prod.exists]
    tfae_have 3 → 4 := by
      rintro ⟨⟨μ, ε⟩, hμ, hε, hD⟩; refine ⟨ε, hε, fun hβ0 ↦ ?_⟩
      have ⟨h1, h2⟩ := (hbox_iff μ ε hμ hε).1 hD
      have hm := hmono (mu0Fun H ε) ε (hbd ε hε).1 hε; have hT0 := (heq ε hε).1
      have hp := eq_of_mono_iff ⟨hm.1, hm.2.1⟩ (by simp [dPlus_def, hT0, hβ0])
      have hq := eq_of_mono_iff ⟨hm.2.2.1, hm.2.2.2⟩ (by simp [dMinus_def, hT0, hβ0])
      simp only [muWedge, muVee, ← hp, ← hq, min_self, max_self] at h1 h2; linarith
    tfae_have 4 → 5 := fun ⟨ε, hε, hne⟩ h0 ↦ hne <|
      hana.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball (0 : ℝ) ε₁).isPreconnected
        (Metric.mem_ball_self hε₁) h0 (by simpa [Metric.mem_ball, dist_zero_right] using hε)
    tfae_have 5 → 6 := fun hne ↦ by
      by_contra! hall
      have ha0 := H.analytic_β.comp_of_eq ((analyticAt_mu0Fun H).prod analyticAt_id)
        (Prod.ext (mu0Fun_zero H) rfl)
      have htop : analyticOrderAt (fun ε ↦ H.β (mu0Fun H ε, ε)) 0 = ⊤ := by
        by_contra hntop; obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hntop
        have hm1 : ((m + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun ε ↦ H.β (mu0Fun H ε, ε)) 0 :=
          (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha0).2 fun k _ ↦ hall k
        rw [← hm] at hm1; exact Nat.not_succ_le_self m (Nat.cast_le.1 hm1)
      exact hne (analyticOrderAt_eq_top.1 htop)
    tfae_have 6 → 5 := fun ⟨n, hn⟩ h0 ↦
      hn (by simpa using Filter.EventuallyEq.iteratedDeriv_eq n h0)
    tfae_have 5 → 4 := fun hne ↦ by
      by_contra! hall; exact hne <| by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε₁] with ε hε
        exact hall ε (by simpa [Metric.mem_ball, dist_zero_right] using hε)
    tfae_have 4 → 3 := fun ⟨ε, hε, hne⟩ ↦ ⟨(mu0Fun H ε, ε), (hbd ε hε).1, hε, by
      simp only [discrD_def, (heq ε hε).1, zero_pow two_ne_zero, sub_zero]; positivity⟩
    tfae_finish
  · intro μ ε hμ hε; have hD := hbox_iff μ ε hμ hε
    refine ⟨hD, (eigPlus_re_ne_zero_iff H μ ε).trans hD,
      (eigMinus_re_ne_zero_iff H μ ε).trans hD, fun hout ↦ ?_⟩
    have hnD : ¬ 0 < discrD H μ ε := fun h ↦ by
      have ⟨h1, h2⟩ := hD.1 h; rcases hout with h3 | h3 <;> linarith
    exact ⟨not_not.1 ((eigPlus_re_ne_zero_iff H μ ε).not.2 hnD),
      not_not.1 ((eigMinus_re_ne_zero_iff H μ ε).not.2 hnD)⟩

theorem beta_mu0_expansion (H : InstabilityAssumptionH) : IsAnalyticBigO1
    (fun ε ↦ H.β (mu0Fun H ε, ε) - (H.β₁ * ε ^ 2 + (H.β₃ - H.β₂ * (T₂ H / T₁ H)) * ε ^ 4)) 5 := by
  let φ : ℝ → ℝ := fun ε ↦ mu0Fun H ε - H.muStar
  have hφdiff : IsAnalyticBigO1 (fun ε ↦ φ ε + (T₂ H / T₁ H) * ε ^ 2) 3 :=
    (mu0Fun_exp H).congr (.of_forall fun ε ↦ by simp [φ]; ring)
  have hφ2 : IsAnalyticBigO1 φ 2 := ((hφdiff.mono (by decide)).sub
    ((pow_bigO1 2).const_mul (T₂ H / T₁ H))).congr (.of_forall fun ε ↦ by ring)
  have hbR : IsAnalyticBigO1 (fun ε ↦ H.β (H.muStar + φ ε, ε) -
      (H.β₁ * ε ^ 2 + H.β₂ * φ ε * ε ^ 2 + H.β₃ * ε ^ 4)) 5 :=
    H.expb.comp_curve (by decide) hφ2 fun mn hmn ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmn
      rcases hmn with rfl | rfl | rfl | rfl <;> decide
  exact (hbR.add ((hφdiff.mul (pow_bigO1 2)).const_mul H.β₂)).congr
    (.of_forall fun ε ↦ by simp only [φ, add_sub_cancel]; ring)

private lemma beta_mu0_deriv_ne_zero (H : InstabilityAssumptionH) (n : ℕ) (P : ℝ → ℝ) (v : ℝ)
    (hv : v ≠ 0) (hP : ContDiffAt ℝ n P 0) (hPv : iteratedDeriv n P 0 = v)
    (h0 : iteratedDeriv n (fun ε ↦ H.β (mu0Fun H ε, ε) - P ε) 0 = 0) :
    iteratedDeriv n (fun ε ↦ H.β (mu0Fun H ε, ε)) 0 = v ∧
      ¬ (∀ᶠ ε in 𝓝 0, H.β (mu0Fun H ε, ε) = 0) := by
  have hf : AnalyticAt ℝ (fun ε ↦ H.β (mu0Fun H ε, ε)) 0 := H.analytic_β.comp_of_eq
    ((analyticAt_mu0Fun H).prod analyticAt_id) (Prod.ext (mu0Fun_zero H) rfl)
  have hsub := iteratedDeriv_fun_add hf.contDiffAt hP.neg (n := n)
  have hval : iteratedDeriv n (fun ε ↦ H.β (mu0Fun H ε, ε)) 0 = v := by
    change iteratedDeriv n (fun ε ↦ H.β (mu0Fun H ε, ε) + -P ε) 0 = 0 at h0
    rw [hsub] at h0; simp only [iteratedDeriv_fun_neg] at h0; linarith
  exact ⟨hval, fun hev ↦ hv (by
    have := Filter.EventuallyEq.iteratedDeriv_eq n hev; simp at this; linarith)⟩

theorem instability_case_nondegenerate (H : InstabilityAssumptionH) (hβ₁ : H.β₁ ≠ 0) :
    iteratedDeriv 2 (fun ε ↦ H.β (mu0Fun H ε, ε)) 0 = 2 * H.β₁ ∧
      ¬ (∀ᶠ ε in 𝓝 0, H.β (mu0Fun H ε, ε) = 0) :=
  beta_mu0_deriv_ne_zero H 2
    (fun ε ↦ H.β₁ * ε ^ 2 + (H.β₃ - H.β₂ * (T₂ H / T₁ H)) * ε ^ 4) (2 * H.β₁)
    (mul_ne_zero (by norm_num) hβ₁) (by fun_prop) (by
      have ha := iteratedDeriv_fun_add (by fun_prop : ContDiffAt ℝ 2 (fun ε ↦ H.β₁ * ε ^ 2) 0)
        (by fun_prop : ContDiffAt ℝ 2 (fun ε ↦ (H.β₃ - H.β₂ * (T₂ H / T₁ H)) * ε ^ 4) 0) (n := 2)
      simp only [ha, iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]; norm_num; ring)
    ((beta_mu0_expansion H).iteratedDeriv_eq_zero (k := 2) (by decide))

theorem instability_case_first_degenerate (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0)
    (hκ : H.β₃ - H.β₂ * (T₂ H / T₁ H) ≠ 0) :
    iteratedDeriv 4 (fun ε ↦ H.β (mu0Fun H ε, ε)) 0 = 24 * (H.β₃ - H.β₂ * (T₂ H / T₁ H)) ∧
      ¬ (∀ᶠ ε in 𝓝 0, H.β (mu0Fun H ε, ε) = 0) :=
  beta_mu0_deriv_ne_zero H 4
    (fun ε ↦ (H.β₃ - H.β₂ * (T₂ H / T₁ H)) * ε ^ 4) (24 * (H.β₃ - H.β₂ * (T₂ H / T₁ H)))
    (mul_ne_zero (by norm_num) hκ) (by fun_prop)
    (by simp only [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]; norm_num; ring)
    (((beta_mu0_expansion H).congr (.of_forall fun ε ↦ by
      simp only [hβ₁, zero_mul, zero_add])).iteratedDeriv_eq_zero (k := 4) (by decide))

/-! ### 4. Endpoint Expansions `expnuends` and Approximating Ellipse (`lem:appell`) -/

/-- Shifted upper boundary curve `ν₊(ε) = μ₊(ε) - μ₀(ε)` (`\label{expnuendsbis}`). -/
def nuPlusFun (H : InstabilityAssumptionH) (ε : ℝ) : ℝ := muPlusFun H ε - mu0Fun H ε
theorem nuPlusFun_def (H : InstabilityAssumptionH) (ε : ℝ) :
    nuPlusFun H ε = muPlusFun H ε - mu0Fun H ε := by rfl
/-- Shifted lower boundary curve `ν₋(ε) = μ₋(ε) - μ₀(ε)` (`\label{expnuendsbis}`). -/
def nuMinusFun (H : InstabilityAssumptionH) (ε : ℝ) : ℝ := muMinusFun H ε - mu0Fun H ε
theorem nuMinusFun_def (H : InstabilityAssumptionH) (ε : ℝ) :
    nuMinusFun H ε = muMinusFun H ε - mu0Fun H ε := by rfl
/-- Left endpoint `ν_∧(ε) = min(ν₊(ε), ν₋(ε))` (`\label{numpiu}`). -/
def nuWedge (H : InstabilityAssumptionH) (ε : ℝ) : ℝ := min (nuPlusFun H ε) (nuMinusFun H ε)
theorem nuWedge_def (H : InstabilityAssumptionH) (ε : ℝ) :
    nuWedge H ε = min (nuPlusFun H ε) (nuMinusFun H ε) := by rfl
/-- Right endpoint `ν_∨(ε) = max(ν₊(ε), ν₋(ε))` (`\label{numpiu}`). -/
def nuVee (H : InstabilityAssumptionH) (ε : ℝ) : ℝ := max (nuPlusFun H ε) (nuMinusFun H ε)
theorem nuVee_def (H : InstabilityAssumptionH) (ε : ℝ) :
    nuVee H ε = max (nuPlusFun H ε) (nuMinusFun H ε) := by rfl

theorem expnuends_bis (H : InstabilityAssumptionH) :
    IsAnalyticBigO1 (fun ε ↦ nuPlusFun H ε - (-(2 * H.β₁ / T₁ H) * ε ^ 2)) 3 ∧
      IsAnalyticBigO1 (fun ε ↦ nuMinusFun H ε - ((2 * H.β₁ / T₁ H) * ε ^ 2)) 3 :=
  ⟨((muPlusFun_exp H).sub (mu0Fun_exp H)).congr (.of_forall fun ε ↦ by simp [nuPlusFun]; ring),
   ((muMinusFun_exp H).sub (mu0Fun_exp H)).congr (.of_forall fun ε ↦ by simp [nuMinusFun]; ring)⟩

private lemma fderiv_fst_shift_add {g : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} (hg : AnalyticAt ℝ g 0)
    (hφ : AnalyticAt ℝ φ 0) (hφ0 : φ 0 = 0) : ∀ᶠ ε : ℝ in 𝓝 0,
      fderiv ℝ (fun p : ℝ × ℝ ↦ g (φ p.2 + p.1, p.2)) (0, ε) (1, 0) =
        deriv (fun x : ℝ ↦ g (x, ε)) (φ ε) := by
  let F : ℝ × ℝ → ℝ := fun p ↦ g (φ p.2 + p.1, p.2)
  have hF : AnalyticAt ℝ F 0 := hg.comp_of_eq
    ((hφ.comp_of_eq analyticAt_snd rfl).add analyticAt_fst |>.prod analyticAt_snd)
    (Prod.ext (by simp [hφ0]) rfl)
  have htend : Tendsto (fun ε : ℝ ↦ (φ ε, ε)) (𝓝 0) (𝓝 (0, 0)) := by
    simpa [hφ0] using (hφ.continuousAt.prodMk continuous_id.continuousAt).tendsto
  filter_upwards [htend.eventually hg.eventually_analyticAt,
    (continuous_const.prodMk continuous_id).continuousAt.tendsto.eventually
      hF.eventually_analyticAt] with ε h1 h2
  have hFc := h2.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun ν ↦ (ν, ε)) 0
    ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 ε))
  change HasDerivAt (fun ν ↦ F (ν, ε)) (fderiv ℝ F (0, ε) (1, 0)) 0 at hFc
  have h1' : AnalyticAt ℝ g (φ ε + 0, ε) := by simpa using h1
  have hgc := h1'.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun ν ↦ (φ ε + ν, ε)) 0
    (((hasDerivAt_id 0).const_add (φ ε)).prodMk (hasDerivAt_const 0 ε))
  change HasDerivAt (fun ν ↦ g (φ ε + ν, ε)) (fderiv ℝ g (φ ε + 0, ε) (1, 0)) 0 at hgc
  have hdg := h1.differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := fun x : ℝ ↦ (x, ε)) (φ ε) ((hasDerivAt_id (φ ε)).prodMk (hasDerivAt_const (φ ε) ε))
  change HasDerivAt (fun x ↦ g (x, ε)) (fderiv ℝ g (φ ε, ε) (1, 0)) (φ ε) at hdg
  have h2d := hgc.deriv; simp only [add_zero] at h2d
  exact hFc.deriv.symm.trans (h2d.trans hdg.deriv.symm)

private lemma expnuends_aux (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0) (c : ℝ)
    (νf : ℝ → ℝ) (hνa : AnalyticAt ℝ νf 0) (hν3 : IsAnalyticBigO1 νf 3)
    (heq : ∀ᶠ ε in 𝓝 0, traceT H (mu0Fun H ε + νf ε) ε + c * H.β (mu0Fun H ε + νf ε, ε) = 0) :
    IsAnalyticBigO1
      (fun ε ↦ νf ε - (-(c / T₁ H) * (H.β₃ - H.β₂ * (T₂ H / T₁ H)) * ε ^ 4)) 5 := by
  let φ : ℝ → ℝ := fun ε ↦ mu0Fun H ε - H.muStar
  have hφa : AnalyticAt ℝ φ 0 := (analyticAt_mu0Fun H).sub analyticAt_const
  have hφ0 : φ 0 = 0 := by simp [φ, mu0Fun_zero H]
  have hφ2 : IsAnalyticBigO1 φ 2 := ((mu0Fun_exp H).mono (by decide) |>.add
    ((pow_bigO1 2).const_mul (-(T₂ H / T₁ H)))).congr (.of_forall fun ε ↦ by simp [φ]; ring)
  let gT : ℝ × ℝ → ℝ := fun p ↦ traceT H (H.muStar + p.1) p.2
  let gb : ℝ × ℝ → ℝ := fun p ↦ H.β (H.muStar + p.1, p.2)
  have hsh {g : ℝ × ℝ → ℝ} (hg : AnalyticAt ℝ g 0) :
      AnalyticAt ℝ (fun p : ℝ × ℝ ↦ g (φ p.2 + p.1, p.2)) 0 := hg.comp_of_eq
    ((hφa.comp_of_eq analyticAt_snd rfl).add analyticAt_fst |>.prod analyticAt_snd)
    (Prod.ext (by simp [hφ0]) rfl)
  have hgTa : AnalyticAt ℝ gT 0 := by
    simp only [gT, traceT_def]
    exact (H.analytic_α.fun_add H.analytic_γ).comp_of_eq
      ((analyticAt_const.add analyticAt_fst).prod analyticAt_snd) (Prod.ext (by simp) rfl)
  have hgba : AnalyticAt ℝ gb 0 := H.analytic_β.comp_of_eq
    ((analyticAt_const.add analyticAt_fst).prod analyticAt_snd) (Prod.ext (by simp) rfl)
  let f : ℝ × ℝ → ℝ := fun p ↦ gT (φ p.2 + p.1, p.2)
  let b : ℝ × ℝ → ℝ := fun p ↦ gb (φ p.2 + p.1, p.2)
  have hfa : AnalyticAt ℝ f 0 := hsh hgTa; have hba : AnalyticAt ℝ b 0 := hsh hgba
  obtain ⟨qT, hqTa, hqTev⟩ := hadamard_fst_twice hfa
  obtain ⟨qb, hqba, hqbev⟩ := hadamard_fst_twice hba
  have htend : Tendsto (fun ε : ℝ ↦ (φ ε, ε)) (𝓝 0) (𝓝 (0, 0)) := by
    simpa [hφ0] using (hφa.continuousAt.prodMk continuous_id.continuousAt).tendsto
  have htendφ : Tendsto φ (𝓝 0) (𝓝 0) := by simpa [hφ0] using hφa.continuousAt.tendsto
  have hT_der : IsAnalyticBigO1 (fun ε ↦ fderiv ℝ f (0, ε) (1, 0) - T₁ H) 2 := by
    let R₀ : ℝ → ℝ := fun δ ↦ traceT H (H.muStar + δ) 0 - T₁ H * δ
    let RT : ℝ × ℝ → ℝ := fun p ↦ gT p - (traceT H (H.muStar + p.1) 0 + T₂ H * p.2 ^ 2)
    have hR0 : IsAnalyticBigO1 R₀ 2 := expT_zero H
    have hRT : IsAnalyticBigO RT [(0, 3), (1, 2), (2, 1)] := expT H
    have hRT' := hRT.fderiv_fst_comp_curve
      (fun mn hmn ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmn
        rcases hmn with rfl | rfl | rfl <;> decide)
      (fun mn hmn ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmn
        rcases hmn with rfl | rfl | rfl <;> decide) hφ2
    have hdR0 : IsAnalyticBigO1 (fun ε ↦ deriv R₀ (φ ε)) 2 := by
      have hd0 : deriv R₀ 0 = 0 := by
        simpa [iteratedDeriv_one] using hR0.iteratedDeriv_eq_zero (k := 1) (by decide)
      simpa using (by simpa [Finset.sum_range_one, hd0] using
        IsAnalyticBigO1.of_analyticAt_sub_sum hR0.analyticAt.deriv 1 :
          IsAnalyticBigO1 (deriv R₀) 1).comp_isAnalyticBigO1 (by decide) hφ2
    refine (hdR0.add hRT').congr ?_
    filter_upwards [fderiv_fst_shift_add hgTa hφa hφ0,
      htend.eventually hRT.analyticAt.eventually_analyticAt,
      htendφ.eventually hR0.analyticAt.eventually_analyticAt] with ε hsh h3 h4
    have h1 : HasDerivAt (fun x : ℝ ↦ T₁ H * x + T₂ H * ε ^ 2) (T₁ H) (φ ε) := by
      simpa using ((hasDerivAt_id (φ ε)).const_mul (T₁ H)).add_const (T₂ H * ε ^ 2)
    have h3d := h3.differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f := fun x : ℝ ↦ (x, ε)) (φ ε) ((hasDerivAt_id (φ ε)).prodMk (hasDerivAt_const (φ ε) ε))
    change HasDerivAt (fun x : ℝ ↦ RT (x, ε)) (fderiv ℝ RT (φ ε, ε) (1, 0)) (φ ε) at h3d
    have htot := ((h1.fun_add h4.differentiableAt.hasDerivAt).fun_add h3d).deriv
    rw [show (fun x : ℝ ↦ T₁ H * x + T₂ H * ε ^ 2 + R₀ x + RT (x, ε)) = fun x ↦ gT (x, ε) from
      funext fun x ↦ by simp [gT, RT, R₀]; ring] at htot
    rw [hsh, htot]; ring
  have hb_der : IsAnalyticBigO1 (fun ε ↦ fderiv ℝ b (0, ε) (1, 0)) 2 := by
    let Rb : ℝ × ℝ → ℝ := fun p ↦ gb p - (H.β₂ * p.1 * p.2 ^ 2 + H.β₃ * p.2 ^ 4)
    have hRb : IsAnalyticBigO Rb [(0, 5), (1, 3), (2, 2), (3, 1)] := by
      simpa [Rb, gb, hβ₁] using H.expb
    have hRb' := hRb.fderiv_fst_comp_curve
      (fun mn hmn ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmn
        rcases hmn with rfl | rfl | rfl | rfl <;> decide)
      (fun mn hmn ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmn
        rcases hmn with rfl | rfl | rfl | rfl <;> decide) hφ2
    refine (((pow_bigO1 2).const_mul H.β₂).add hRb').congr ?_
    filter_upwards [fderiv_fst_shift_add hgba hφa hφ0,
      htend.eventually hRb.analyticAt.eventually_analyticAt] with ε hsh h3
    have h1 : HasDerivAt (fun x : ℝ ↦ H.β₂ * x * ε ^ 2 + H.β₃ * ε ^ 4) (H.β₂ * ε ^ 2) (φ ε) := by
      simpa using (((hasDerivAt_id (φ ε)).const_mul H.β₂).mul_const (ε ^ 2)).add_const
        (H.β₃ * ε ^ 4)
    have h3d := h3.differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f := fun x : ℝ ↦ (x, ε)) (φ ε) ((hasDerivAt_id (φ ε)).prodMk (hasDerivAt_const (φ ε) ε))
    change HasDerivAt (fun x : ℝ ↦ Rb (x, ε)) (fderiv ℝ Rb (φ ε, ε) (1, 0)) (φ ε) at h3d
    have htot := (h1.fun_add h3d).deriv
    rw [show (fun x : ℝ ↦ H.β₂ * x * ε ^ 2 + H.β₃ * ε ^ 4 + Rb (x, ε)) = fun x ↦ gb (x, ε) from
      funext fun x ↦ by simp [gb, Rb]] at htot
    rw [hsh, htot]
  have hν0 : νf 0 = 0 := hν3.eq_zero_of_pos (by decide)
  have htendν : Tendsto (fun ε : ℝ ↦ (νf ε, ε)) (𝓝 0) (𝓝 (0, 0)) := by
    simpa [hν0] using (hνa.continuousAt.prodMk continuous_id.continuousAt).tendsto
  have hqterm {q : ℝ × ℝ → ℝ} (hq : AnalyticAt ℝ q 0) :
      IsAnalyticBigO1 (fun ε ↦ νf ε ^ 2 * q (νf ε, ε)) 5 := (((hν3.mul hν3).mul_analyticAt
    (hq.comp_of_eq (hνa.prod analyticAt_id) (Prod.ext hν0 rfl))).congr (.of_forall fun ε ↦ by
      dsimp only [Function.comp_def, id_eq]; ring)).mono (by decide)
  have hβ0_term : IsAnalyticBigO1
      (fun ε ↦ H.β (mu0Fun H ε, ε) - (H.β₃ - H.β₂ * (T₂ H / T₁ H)) * ε ^ 4) 5 := by
    simpa [hβ₁] using beta_mu0_expansion H
  have hT1ν : IsAnalyticBigO1
      (fun ε ↦ T₁ H * νf ε + c * (H.β₃ - H.β₂ * (T₂ H / T₁ H)) * ε ^ 4) 5 := by
    refine (((hν3.mul hT_der).add (hqterm hqTa)).add
      ((hβ0_term.add (hν3.mul hb_der) |>.add (hqterm hqba)).const_mul c)).neg.congr ?_
    filter_upwards [heq, eventually_traceT_mu0Fun H, htendν.eventually hqTev,
      htendν.eventually hqbev] with ε h1 h2 h3 h4
    have hf1 : f (νf ε, ε) = traceT H (mu0Fun H ε + νf ε) ε := by simp [f, gT, φ]; ring_nf
    have hf0 : f (0, ε) = traceT H (mu0Fun H ε) ε := by simp [f, gT, φ]
    have hb1 : b (νf ε, ε) = H.β (mu0Fun H ε + νf ε, ε) := by simp [b, gb, φ]; ring_nf
    have hb0 : b (0, ε) = H.β (mu0Fun H ε, ε) := by simp [b, gb, φ]
    rw [hf1, hf0] at h3; rw [hb1, hb0] at h4; linear_combination -h1 + h3 + c * h4 + h2
  have hne : T₁ H ≠ 0 := (T₁_pos H).ne'
  exact (hT1ν.const_mul (T₁ H)⁻¹).congr (.of_forall fun ε ↦ by field_simp [hne]; ring)

theorem expnuends (H : InstabilityAssumptionH) (hβ₁ : H.β₁ = 0) :
    IsAnalyticBigO1
      (fun ε ↦ nuPlusFun H ε - (-(2 / T₁ H) * (H.β₃ - H.β₂ * (T₂ H / T₁ H)) * ε ^ 4)) 5 ∧
    IsAnalyticBigO1
      (fun ε ↦ nuMinusFun H ε - ((2 / T₁ H) * (H.β₃ - H.β₂ * (T₂ H / T₁ H)) * ε ^ 4)) 5 := by
  have ⟨hp_bis, hm_bis⟩ := expnuends_bis H
  refine ⟨expnuends_aux H hβ₁ 2 (nuPlusFun H) ((analyticAt_muPlusFun H).sub (analyticAt_mu0Fun H))
      (by simpa [hβ₁] using hp_bis) (by
        filter_upwards [eventually_dPlus_muPlusFun H] with ε hε
        simpa [dPlus_def, nuPlusFun] using hε),
    (expnuends_aux H hβ₁ (-2) (nuMinusFun H)
      ((analyticAt_muMinusFun H).sub (analyticAt_mu0Fun H)) (by simpa [hβ₁] using hm_bis) (by
        filter_upwards [eventually_dMinus_muMinusFun H] with ε hε
        simpa [dMinus_def, nuMinusFun, sub_eq_add_neg, neg_mul] using hε)).congr
      (.of_forall fun ε ↦ by ring)⟩

/-- Truncated quadratic discriminant `\widetilde{D}(ν, ε)` (`\label{truncation}`). -/
def approxD (H : InstabilityAssumptionH) (rD₀ rD₁ rD₂ : ℝ → ℝ) (ν ε : ℝ) : ℝ :=
  let κ := H.β₃ - H.β₂ * (T₂ H / T₁ H)
  4 * κ ^ 2 * ε ^ 8 * (1 + rD₀ ε) - T₁ H ^ 2 * ν ^ 2 * (1 + rD₂ ε) +
    8 * H.β₂ * κ * ν * ε ^ 6 * (1 + rD₁ ε)
theorem approxD_def (H : InstabilityAssumptionH) (rD₀ rD₁ rD₂ : ℝ → ℝ) (ν ε : ℝ) :
    approxD H rD₀ rD₁ rD₂ ν ε =
      let κ := H.β₃ - H.β₂ * (T₂ H / T₁ H)
      4 * κ ^ 2 * ε ^ 8 * (1 + rD₀ ε) - T₁ H ^ 2 * ν ^ 2 * (1 + rD₂ ε) +
        8 * H.β₂ * κ * ν * ε ^ 6 * (1 + rD₁ ε) := by rfl
/-- Truncated trace difference `\widetilde{S}(ν, ε)` (`\label{truncation}`). -/
def approxS (H : InstabilityAssumptionH) (rS₀ rS₁ : ℝ → ℝ) (ν ε : ℝ) : ℝ :=
  2 * H.omegaStar + (H.γ₂ - H.α₂ - T₂ H * (H.γ₁ - H.α₁) / T₁ H) * ε ^ 2 * (1 + rS₀ ε) +
    (H.γ₁ - H.α₁) * ν * (1 + rS₁ ε)
theorem approxS_def (H : InstabilityAssumptionH) (rS₀ rS₁ : ℝ → ℝ) (ν ε : ℝ) :
    approxS H rS₀ rS₁ ν ε =
      2 * H.omegaStar + (H.γ₂ - H.α₂ - T₂ H * (H.γ₁ - H.α₁) / T₁ H) * ε ^ 2 * (1 + rS₀ ε) +
        (H.γ₁ - H.α₁) * ν * (1 + rS₁ ε) := by rfl
/-- Approximate upper eigenvalue `λ̃⁺(ν, ε)` from the truncated system (`\label{truncation}`). -/
def approxTildeLamPlus (H : InstabilityAssumptionH) (rD₀ rD₁ rD₂ rS₀ rS₁ : ℝ → ℝ)
    (ν ε : ℝ) : ℂ := ((Real.sqrt (approxD H rD₀ rD₁ rD₂ ν ε) / 2 : ℝ) : ℂ) +
  Complex.I * ((approxS H rS₀ rS₁ ν ε / 2 : ℝ) : ℂ)
theorem approxTildeLamPlus_def (H : InstabilityAssumptionH) (rD₀ rD₁ rD₂ rS₀ rS₁ : ℝ → ℝ)
    (ν ε : ℝ) : approxTildeLamPlus H rD₀ rD₁ rD₂ rS₀ rS₁ ν ε =
      ((Real.sqrt (approxD H rD₀ rD₁ rD₂ ν ε) / 2 : ℝ) : ℂ) +
        Complex.I * ((approxS H rS₀ rS₁ ν ε / 2 : ℝ) : ℂ) := by rfl
/-- Approximate lower eigenvalue `λ̃⁻(ν, ε)` from the truncated system (`\label{truncation}`). -/
def approxTildeLamMinus (H : InstabilityAssumptionH) (rD₀ rD₁ rD₂ rS₀ rS₁ : ℝ → ℝ)
    (ν ε : ℝ) : ℂ := ((-Real.sqrt (approxD H rD₀ rD₁ rD₂ ν ε) / 2 : ℝ) : ℂ) +
  Complex.I * ((approxS H rS₀ rS₁ ν ε / 2 : ℝ) : ℂ)
theorem approxTildeLamMinus_def (H : InstabilityAssumptionH) (rD₀ rD₁ rD₂ rS₀ rS₁ : ℝ → ℝ)
    (ν ε : ℝ) : approxTildeLamMinus H rD₀ rD₁ rD₂ rS₀ rS₁ ν ε =
      ((-Real.sqrt (approxD H rD₀ rD₁ rD₂ ν ε) / 2 : ℝ) : ℂ) +
        Complex.I * ((approxS H rS₀ rS₁ ν ε / 2 : ℝ) : ℂ) := by rfl
/-- Lower endpoint `ν̃_∧(ε)` of the approximate instability interval. -/
def tildeNuWedge (H : InstabilityAssumptionH) (rD₀ rD₁ rD₂ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  let κ := H.β₃ - H.β₂ * (T₂ H / T₁ H); let A := T₁ H ^ 2 * (1 + rD₂ ε)
  let B := 8 * H.β₂ * κ * ε ^ 6 * (1 + rD₁ ε); let C := 4 * κ ^ 2 * ε ^ 8 * (1 + rD₀ ε)
  (B - Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)
theorem tildeNuWedge_def (H : InstabilityAssumptionH) (rD₀ rD₁ rD₂ : ℝ → ℝ) (ε : ℝ) :
    tildeNuWedge H rD₀ rD₁ rD₂ ε =
      let κ := H.β₃ - H.β₂ * (T₂ H / T₁ H); let A := T₁ H ^ 2 * (1 + rD₂ ε)
      let B := 8 * H.β₂ * κ * ε ^ 6 * (1 + rD₁ ε); let C := 4 * κ ^ 2 * ε ^ 8 * (1 + rD₀ ε)
      (B - Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A) := by rfl
/-- Upper endpoint `ν̃_∨(ε)` of the approximate instability interval. -/
def tildeNuVee (H : InstabilityAssumptionH) (rD₀ rD₁ rD₂ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  let κ := H.β₃ - H.β₂ * (T₂ H / T₁ H); let A := T₁ H ^ 2 * (1 + rD₂ ε)
  let B := 8 * H.β₂ * κ * ε ^ 6 * (1 + rD₁ ε); let C := 4 * κ ^ 2 * ε ^ 8 * (1 + rD₀ ε)
  (B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)
theorem tildeNuVee_def (H : InstabilityAssumptionH) (rD₀ rD₁ rD₂ : ℝ → ℝ) (ε : ℝ) :
    tildeNuVee H rD₀ rD₁ rD₂ ε =
      let κ := H.β₃ - H.β₂ * (T₂ H / T₁ H); let A := T₁ H ^ 2 * (1 + rD₂ ε)
      let B := 8 * H.β₂ * κ * ε ^ 6 * (1 + rD₁ ε); let C := 4 * κ ^ 2 * ε ^ 8 * (1 + rD₀ ε)
      (B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A) := by rfl

private lemma quad_factor (A B C ν : ℝ) (hA : 0 < A) (hΔ : 0 ≤ B ^ 2 + 4 * A * C) :
    C - A * ν ^ 2 + B * ν = A * ((ν - (B - Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A)) *
      ((B + Real.sqrt (B ^ 2 + 4 * A * C)) / (2 * A) - ν)) := by
  have hsq := Real.sq_sqrt hΔ; field_simp [hA.ne']; ring_nf
  rw [show A * C * 4 + B ^ 2 = B ^ 2 + 4 * A * C by ring, hsq]; ring

/-- Approximating ellipse lemma (`\label{lem:appell}`, `\label{primeisolaeq}`,
`\label{ycentreisola1}`). -/
theorem approximating_ellipse (H : InstabilityAssumptionH) (hγα : H.γ₁ - H.α₁ ≠ 0)
    {rD₀ rD₁ rD₂ rS₀ rS₁ : ℝ → ℝ} (hrD₀ : IsAnalyticBigO1 rD₀ 1) (hrD₁ : IsAnalyticBigO1 rD₁ 1)
    (hrD₂ : IsAnalyticBigO1 rD₂ 2) (hrS₀ : IsAnalyticBigO1 rS₀ 2) (hrS₁ : IsAnalyticBigO1 rS₁ 2) :
    ∃ y₀ r_ell2 r_ell0 : ℝ → ℝ, AnalyticAt ℝ y₀ 0 ∧ IsAnalyticBigO1 (fun ε ↦ y₀ ε -
      (H.omegaStar + ((H.γ₂ - H.α₂) / 2 - T₂ H * (H.γ₁ - H.α₁) / (2 * T₁ H)) * ε ^ 2)) 4 ∧
      IsAnalyticBigO1 r_ell2 2 ∧ IsAnalyticBigO1 r_ell0 1 ∧
      (∀ᶠ ε in 𝓝 0, ∀ ν : ℝ, (0 ≤ approxD H rD₀ rD₁ rD₂ ν ε ↔
        tildeNuWedge H rD₀ rD₁ rD₂ ε ≤ ν ∧ ν ≤ tildeNuVee H rD₀ rD₁ rD₂ ε)) ∧
      (∀ᶠ ε in 𝓝 0, ∀ ν : ℝ, tildeNuWedge H rD₀ rD₁ rD₂ ε ≤ ν →
        ν ≤ tildeNuVee H rD₀ rD₁ rD₂ ε →
        (let lp := approxTildeLamPlus H rD₀ rD₁ rD₂ rS₀ rS₁ ν ε
         let lm := approxTildeLamMinus H rD₀ rD₁ rD₂ rS₀ rS₁ ν ε
         lp.re ^ 2 + (T₁ H ^ 2 * (1 + r_ell2 ε) / (H.γ₁ - H.α₁) ^ 2) * (lp.im - y₀ ε) ^ 2 =
           (H.β₃ - H.β₂ * (T₂ H / T₁ H)) ^ 2 * ε ^ 8 * (1 + r_ell0 ε) ∧
         lm.re ^ 2 + (T₁ H ^ 2 * (1 + r_ell2 ε) / (H.γ₁ - H.α₁) ^ 2) * (lm.im - y₀ ε) ^ 2 =
           (H.β₃ - H.β₂ * (T₂ H / T₁ H)) ^ 2 * ε ^ 8 * (1 + r_ell0 ε))) := by
  let κ := H.β₃ - H.β₂ * (T₂ H / T₁ H)
  let c0 := (H.γ₂ - H.α₂) / 2 - T₂ H * (H.γ₁ - H.α₁) / (2 * T₁ H)
  let tildeY : ℝ → ℝ := fun ε ↦ H.omegaStar + c0 * ε ^ 2 * (1 + rS₀ ε)
  let a : ℝ → ℝ := fun ε ↦ (1 + rD₂ ε) * (1 + rS₁ ε)⁻¹ ^ 2
  let c_coeff : ℝ := T₁ H ^ 2 / (H.γ₁ - H.α₁) ^ 2
  let b : ℝ → ℝ := fun ε ↦ (4 * H.β₂ * κ / (H.γ₁ - H.α₁)) * (1 + rD₁ ε) * (1 + rS₁ ε)⁻¹ * ε ^ 6
  let δy : ℝ → ℝ := fun ε ↦ b ε / (2 * c_coeff * a ε); let y₀ : ℝ → ℝ := fun ε ↦ tildeY ε + δy ε
  let r_ell2 : ℝ → ℝ := fun ε ↦ a ε - 1
  let r_ell0 : ℝ → ℝ := fun ε ↦
    rD₀ ε + ε ^ 4 * ((4 * H.β₂ ^ 2 / T₁ H ^ 2) * (1 + rD₁ ε) ^ 2 * (1 + rD₂ ε)⁻¹)
  have hS10 : 1 + rS₁ 0 ≠ 0 := by simp [hrS₁.eq_zero_of_pos (by decide)]
  have hD20 : 1 + rD₂ 0 ≠ 0 := by simp [hrD₂.eq_zero_of_pos (by decide)]
  have haS1i : AnalyticAt ℝ (fun ε ↦ (1 + rS₁ ε)⁻¹) 0 :=
    (analyticAt_const.add hrS₁.analyticAt).inv hS10
  have haD2i : AnalyticAt ℝ (fun ε ↦ (1 + rD₂ ε)⁻¹) 0 :=
    (analyticAt_const.add hrD₂.analyticAt).inv hD20
  have ha_ana : AnalyticAt ℝ a 0 := (analyticAt_const.add hrD₂.analyticAt).mul (haS1i.pow 2)
  have hinvS1 := hrS₁.inv_one_add (by decide)
  have h_ell2 : IsAnalyticBigO1 r_ell2 2 := by
    have hsq : IsAnalyticBigO1 (fun ε ↦ (1 + rS₁ ε)⁻¹ ^ 2 - 1) 2 :=
      ((hinvS1.const_mul 2).add ((hinvS1.mul hinvS1).mono (by decide))).congr
        (.of_forall fun ε ↦ by ring)
    exact ((hrD₂.add hsq).add ((hrD₂.mul hsq).mono (by decide))).congr
      (.of_forall fun ε ↦ by simp only [r_ell2, a]; ring)
  have h1D₁ : AnalyticAt ℝ (fun ε ↦ 1 + rD₁ ε) 0 := analyticAt_const.add hrD₁.analyticAt
  have hb6 : IsAnalyticBigO1 b 6 := ((pow_bigO1 6).analyticAt_mul
    (((analyticAt_const (v := 4 * H.β₂ * κ / (H.γ₁ - H.α₁))).mul h1D₁).mul haS1i)).congr
    (.of_forall fun ε ↦ by simp only [b, Pi.mul_apply])
  have hca0 : 2 * c_coeff * a 0 ≠ 0 := by
    have ha0 : a 0 = 1 := by
      simp [a, hrD₂.eq_zero_of_pos (by decide), hrS₁.eq_zero_of_pos (by decide)]
    have := (T₁_pos H).ne'; rw [ha0]; positivity
  have hδy6 : IsAnalyticBigO1 δy 6 :=
    (hb6.mul_analyticAt ((analyticAt_const.mul ha_ana).inv hca0)).congr
      (.of_forall fun ε ↦ by simp only [δy, div_eq_mul_inv, Pi.inv_apply, Pi.mul_apply])
  have hy₀a : AnalyticAt ℝ y₀ 0 := (analyticAt_const.add
    ((analyticAt_const.mul (analyticAt_id.pow 2)).mul
      (analyticAt_const.add hrS₀.analyticAt))).add hδy6.analyticAt
  have ht4 : IsAnalyticBigO1 (fun ε ↦ tildeY ε - (H.omegaStar + c0 * ε ^ 2)) 4 :=
    (((pow_bigO1 2).mul hrS₀).const_mul c0).congr (.of_forall fun ε ↦ by simp only [tildeY]; ring)
  have hy₀4 : IsAnalyticBigO1 (fun ε ↦ y₀ ε - (H.omegaStar + c0 * ε ^ 2)) 4 :=
    (ht4.add (hδy6.mono (by decide))).congr (.of_forall fun ε ↦ by simp only [y₀]; ring)
  have h_ell0 : IsAnalyticBigO1 r_ell0 1 := hrD₀.add (((pow_bigO1 4).mul_analyticAt
    ((analyticAt_const.mul (h1D₁.pow 2)).mul haD2i)).mono (by decide))
  have hpos_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < 1 + rD₂ ε ∧ 0 < 1 + rD₀ ε ∧ 1 + rS₁ ε ≠ 0 :=
    ((analyticAt_const.add hrD₂.analyticAt).continuousAt.eventually
      (Ioi_mem_nhds (by simp [hrD₂.eq_zero_of_pos (by decide)]))).and
      (((analyticAt_const.add hrD₀.analyticAt).continuousAt.eventually
        (Ioi_mem_nhds (by simp [hrD₀.eq_zero_of_pos (by decide)]))).and
        ((analyticAt_const.add hrS₁.analyticAt).continuousAt.eventually_ne hS10))
  have hdom : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ ν : ℝ, 0 ≤ approxD H rD₀ rD₁ rD₂ ν ε ↔
      tildeNuWedge H rD₀ rD₁ rD₂ ε ≤ ν ∧ ν ≤ tildeNuVee H rD₀ rD₁ rD₂ ε := by
    filter_upwards [hpos_ev] with ε ⟨h2, h0, _⟩ ν
    set A := T₁ H ^ 2 * (1 + rD₂ ε); set B := 8 * H.β₂ * κ * ε ^ 6 * (1 + rD₁ ε)
    set C := 4 * κ ^ 2 * ε ^ 8 * (1 + rD₀ ε)
    have hA : 0 < A := mul_pos (sq_pos_of_pos (T₁_pos H)) h2
    have hfac : approxD H rD₀ rD₁ rD₂ ν ε =
        A * ((ν - tildeNuWedge H rD₀ rD₁ rD₂ ε) * (tildeNuVee H rD₀ rD₁ rD₂ ε - ν)) := by
      have hq := quad_factor A B C ν hA (by positivity)
      simp only [approxD, tildeNuWedge, tildeNuVee, κ, A, B, C] at hq ⊢; linarith
    have hwv : tildeNuWedge H rD₀ rD₁ rD₂ ε ≤ tildeNuVee H rD₀ rD₁ rD₂ ε :=
      div_le_div_of_nonneg_right
        (by linarith [Real.sqrt_nonneg (B ^ 2 + 4 * A * C)]) (by positivity)
    rw [hfac, mul_nonneg_iff_of_pos_left hA, mul_nonneg_iff]
    refine ⟨fun h ↦ h.elim (fun ⟨a, b⟩ ↦ ⟨sub_nonneg.1 a, sub_nonneg.1 b⟩) fun ⟨a, b⟩ ↦ ?_,
      fun ⟨a, b⟩ ↦ Or.inl ⟨sub_nonneg.2 a, sub_nonneg.2 b⟩⟩
    have : ν = tildeNuWedge H rD₀ rD₁ rD₂ ε := by linarith
    subst this; exact ⟨le_rfl, hwv⟩
  refine ⟨y₀, r_ell2, r_ell0, hy₀a, hy₀4, h_ell2, h_ell0, hdom, ?_⟩
  filter_upwards [hdom, hpos_ev] with ε hεdom ⟨h2, _, hs1⟩ ν hlo hhi
  have hD : 0 ≤ approxD H rD₀ rD₁ rD₂ ν ε := (hεdom ν).2 ⟨hlo, hhi⟩
  have hre_p : (approxTildeLamPlus H rD₀ rD₁ rD₂ rS₀ rS₁ ν ε).re ^ 2 =
      approxD H rD₀ rD₁ rD₂ ν ε / 4 := by
    simp only [approxTildeLamPlus, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, zero_mul, sub_zero, Complex.ofReal_im, mul_zero,
      add_zero]
    rw [div_pow, Real.sq_sqrt hD]; norm_num
  have hre_m : (approxTildeLamMinus H rD₀ rD₁ rD₂ rS₀ rS₁ ν ε).re ^ 2 =
      approxD H rD₀ rD₁ rD₂ ν ε / 4 := by
    simp only [approxTildeLamMinus, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, zero_mul, sub_zero, Complex.ofReal_im, mul_zero,
      add_zero]
    rw [div_pow, neg_sq, Real.sq_sqrt hD]; norm_num
  have hid : approxD H rD₀ rD₁ rD₂ ν ε / 4 +
      (T₁ H ^ 2 * (1 + r_ell2 ε) / (H.γ₁ - H.α₁) ^ 2) * (approxS H rS₀ rS₁ ν ε / 2 - y₀ ε) ^ 2 =
      κ ^ 2 * ε ^ 8 * (1 + r_ell0 ε) := by
    simp only [approxD, approxS, r_ell2, r_ell0, y₀, tildeY, δy, a, b, c_coeff, c0, κ]
    field_simp [hγα, (T₁_pos H).ne', h2.ne', hs1]; ring
  dsimp only; rw [hre_p, hre_m]
  simp only [approxTildeLamPlus, approxTildeLamMinus, Complex.add_im, Complex.ofReal_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  exact ⟨hid, hid⟩

end Papers.arxiv_2401_14689

end
