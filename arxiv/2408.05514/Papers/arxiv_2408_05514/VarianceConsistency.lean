module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siyao Wang and Miles E. Lopes, "Testing
   Elliptical Models in High Dimensions", arXiv:2408.05514, https://arxiv.org/abs/2408.05514.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_05514.SampleMoments

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Probability.Independence.Integration

/-!
# Consistency of Fourth-Order Sample Covariance Trace (`lem:consistencyof4th`)

Formalizes Lemma C.6 (`lem:consistencyof4th`) together with shared `L¹`/`L²`/Cauchy–Schwarz
probability and moment helpers under standard Lean axioms.

## Main declarations

* `integral_sqrt_mul_sqrt_le`, `boundedInProb_add_one`, `tendstoInProb_div_one`,
  `tendstoInProbZero_of_integral_abs_le`, `tendstoInProbZero_of_integral_sq_le`, `tendsto_p_atTop`,
  `inner_toEuclideanLin_nonneg`, `integrable_norm_pow_obsVec_pos`: shared probability and moment
  helpers.
* `tendstoInProbZero_sampleCovFull_nu_four_sub`: consistency of `nu (sampleCovFull ...) 4`
  relative to `nu (S k) 2 ^ 2 + nu (S k) 1 ^ 4 / p k` (`lem:consistencyof4th`).

## Source correspondence

Formalizes Lemma C.6 (`lem:consistencyof4th`) of
`JASA_resubmit.tex` (`arXiv:2408.05514`).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2408_05514

/-! ### 1. Shared Analytic and Probability Helpers -/

section SharedHelpers

@[fun_prop] private lemma measurable_eucl_proj {q : ℕ} (j : Fin q) :
    Measurable (fun v : EuclideanSpace ℝ (Fin q) ↦ v j) :=
  (EuclideanSpace.proj j).continuous.measurable

/-- Bochner Cauchy–Schwarz inequality for `√f * √g`. -/
theorem integral_sqrt_mul_sqrt_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hg_nn : ∀ x, 0 ≤ g x)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hfg_meas : AEStronglyMeasurable (fun x ↦ √(f x) * √(g x)) μ) :
    Integrable (fun x ↦ √(f x) * √(g x)) μ ∧
      ∫ x, √(f x) * √(g x) ∂μ ≤ √(∫ x, f x ∂μ) * √(∫ x, g x ∂μ) := by
  have hfg_int : Integrable (fun x ↦ √(f x) * √(g x)) μ := by
    refine ((hf_int.add hg_int).div_const 2).mono' hfg_meas (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (√(f x) - √(g x)), Real.sq_sqrt (hf_nn x), Real.sq_sqrt (hg_nn x)]
  refine ⟨hfg_int, ?_⟩
  let I : ℝ := ∫ x, f x ∂μ; let J : ℝ := ∫ x, g x ∂μ; let K : ℝ := ∫ x, √(f x) * √(g x) ∂μ
  have hI_nn : 0 ≤ I := integral_nonneg hf_nn
  have hJ_nn : 0 ≤ J := integral_nonneg hg_nn
  have hK_nn : 0 ≤ K := integral_nonneg fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * I - 2 * t * K + J := by
    have hpt (x : α) : 0 ≤ t ^ 2 * f x - 2 * t * (√(f x) * √(g x)) + g x := by
      nlinarith [sq_nonneg (t * √(f x) - √(g x)), Real.sq_sqrt (hf_nn x), Real.sq_sqrt (hg_nn x)]
    have h12 : Integrable (fun x ↦ t ^ 2 * f x - 2 * t * (√(f x) * √(g x))) μ :=
      (hf_int.const_mul _).sub (hfg_int.const_mul _)
    have hsplit1 : ∫ x, (t ^ 2 * f x - 2 * t * (√(f x) * √(g x)) + g x) ∂μ =
        (∫ x, (t ^ 2 * f x - 2 * t * (√(f x) * √(g x))) ∂μ) + ∫ x, g x ∂μ :=
      integral_add h12 hg_int
    have hsplit2 : ∫ x, (t ^ 2 * f x - 2 * t * (√(f x) * √(g x))) ∂μ =
        (∫ x, t ^ 2 * f x ∂μ) - ∫ x, 2 * t * (√(f x) * √(g x)) ∂μ :=
      integral_sub (hf_int.const_mul _) (hfg_int.const_mul _)
    have heq : ∫ x, (t ^ 2 * f x - 2 * t * (√(f x) * √(g x)) + g x) ∂μ =
        t ^ 2 * I - 2 * t * K + J := by
      rw [hsplit1, hsplit2, integral_const_mul, integral_const_mul]
    exact heq ▸ integral_nonneg hpt
  have hK_sq : K ^ 2 ≤ I * J := by
    rcases hI_nn.eq_or_lt with hI0 | hI_pos
    · rcases hK_nn.eq_or_lt with hK0 | hK_pos
      · simp [← hK0, mul_nonneg hI_nn hJ_nn]
      · have hbad := hquad ((J + 1) / (2 * K))
        rw [← hI0, mul_zero, zero_sub] at hbad
        have hc : 2 * ((J + 1) / (2 * K)) * K = J + 1 := by field_simp [hK_pos.ne']
        linarith
    · have hbest := hquad (K / I)
      have hcalc : (K / I) ^ 2 * I - 2 * (K / I) * K + J = J - K ^ 2 / I := by
        field_simp [hI_pos.ne']; ring
      rw [hcalc, sub_nonneg, div_le_iff₀ hI_pos] at hbest; linarith
  calc K = √(K ^ 2) := (Real.sqrt_sq hK_nn).symm
    _ ≤ √(I * J) := Real.sqrt_le_sqrt hK_sq
    _ = √I * √J := Real.sqrt_mul hI_nn J

private lemma tendstoInProbZero_of_good_event {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsFiniteMeasure (P k)] {Z W : ∀ k, Ω k → ℝ}
    {G : ∀ k, Set (Ω k)} (hGc : Tendsto (fun k ↦ (P k).real (G k)ᶜ) atTop (𝓝 0))
    (hW : TendstoInProbZero P W) (hle : ∀ᶠ k in atTop, ∀ ω ∈ G k, |Z k ω| ≤ |W k ω|) :
    TendstoInProbZero P Z := fun ε hε ↦ by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hW ε hε).add hGc) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hle] with k hk
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  exact by_cases (fun hG : ω ∈ G k ↦ Or.inl (hω.trans (hk ω hG))) Or.inr

/-- If `X →_P 1`, then `X = O_P(1)`. -/
theorem boundedInProb_add_one {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsFiniteMeasure (P k)] {X : ∀ k, Ω k → ℝ}
    (hX : TendstoInProb P X (fun _ ↦ 1)) : BoundedInProb P X := by
  rw [tendstoInProb_def] at hX
  have hb := (BoundedInProb.of_tendstoInProbZero hX).add
    (boundedInProb_of_eventually_abs_le (P := P) (c := fun _ ↦ (1 : ℝ)) one_pos
      (Eventually.of_forall fun _ ↦ by norm_num))
  intro ε hε; obtain ⟨M, hM, hev⟩ := hb ε hε
  exact ⟨M, hM, hev.mono fun k hk ↦ by simpa only [sub_add_cancel] using hk⟩

/-- If `X →_P 1` and `Y →_P 1`, then `X / Y →_P 1`. -/
theorem tendstoInProb_div_one {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsFiniteMeasure (P k)] {X Y : ∀ k, Ω k → ℝ}
    (hX : TendstoInProb P X (fun _ ↦ 1)) (hY : TendstoInProb P Y (fun _ ↦ 1)) :
    TendstoInProb P (fun k ω ↦ X k ω / Y k ω) (fun _ ↦ 1) := by
  have hXb := boundedInProb_add_one hX
  rw [tendstoInProb_def] at hX hY ⊢
  refine ((hXb.div_sub_self_of_tendsto_one hY).add hX).mono_const_mul_le one_pos
    (Eventually.of_forall fun _ _ ↦ by rw [one_mul]; exact le_of_eq (congrArg abs (by ring)))

/-- Markov `L¹` convergence from a vanishing upper bound `u k → 0`. -/
theorem tendstoInProbZero_of_integral_abs_le {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {Z : ∀ k, Ω k → ℝ} (u : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 0))
    (hb : ∀ᶠ k in atTop, Integrable (Z k) (P k) ∧ ∫ ω, |Z k ω| ∂P k ≤ u k) :
    TendstoInProbZero P Z :=
  TendstoInProbZero.of_integral_abs_tendsto (hb.mono fun _ hk ↦ hk.1)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (hb.mono fun _ hk ↦ hk.2))

/-- Markov `L²` convergence from a vanishing upper bound `u k → 0`. -/
theorem tendstoInProbZero_of_integral_sq_le {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsFiniteMeasure (P k)] {Z : ∀ k, Ω k → ℝ} (u : ℕ → ℝ)
    (hu : Tendsto u atTop (𝓝 0))
    (hb : ∀ᶠ k in atTop, Integrable (fun ω ↦ Z k ω ^ 2) (P k) ∧ ∫ ω, Z k ω ^ 2 ∂P k ≤ u k) :
    TendstoInProbZero P Z :=
  TendstoInProbZero.of_integral_sq_tendsto (hb.mono fun _ hk ↦ hk.1)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (hb.mono fun _ hk ↦ hk.2))

/-- Dimension `p k` diverges to `+∞` under an elliptical null array. -/
theorem tendsto_p_atTop {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ} (h : IsEllipticalNullArray n p P S u ξ τ) :
    Tendsto (fun k ↦ (p k : ℝ)) atTop atTop := by
  obtain ⟨c₁, hc₁, _, _, hp_ev⟩ := h.p_asymp_n
  exact tendsto_atTop_mono' atTop (hp_ev.mono fun _ hk ↦ hk.1)
    ((tendsto_natCast_atTop_atTop.comp h.n_tendsto).const_mul_atTop hc₁)

private lemma nu_one_mul_nu_three_le_sqrt_mul_nu_two_sq {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.PosSemidef) : nu M 1 * nu M 3 ≤ √(q : ℝ) * nu M 2 ^ 2 := by
  have hnu2_nn : 0 ≤ nu M 2 := nu_nonneg hM 2
  have hsqrt : nu M 1 ≤ √(q : ℝ) * √(nu M 2) := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg q)]
    exact (Real.sqrt_sq (nu_nonneg hM 1)).symm.trans_le
      (Real.sqrt_le_sqrt (nu_one_sq_le_card_mul_nu_two hM))
  calc nu M 1 * nu M 3
      ≤ nu M 1 * (√(nu M 2) * nu M 2) :=
        mul_le_mul_of_nonneg_left (nu_three_le_sqrt_nu_two_mul_nu_two hM) (nu_nonneg hM 1)
    _ ≤ (√(q : ℝ) * √(nu M 2)) * (√(nu M 2) * nu M 2) :=
        mul_le_mul_of_nonneg_right hsqrt (mul_nonneg (Real.sqrt_nonneg _) hnu2_nn)
    _ = √(q : ℝ) * nu M 2 ^ 2 := by
        rw [mul_assoc, ← mul_assoc (√(nu M 2)), Real.mul_self_sqrt hnu2_nn, sq]

/-- Nonnegativity of `⟪v, M.toEuclideanLin v⟫` for positive semidefinite `M`. -/
theorem inner_toEuclideanLin_nonneg {q : ℕ} {M : Matrix (Fin q) (Fin q) ℝ}
    (hM : M.PosSemidef) (v : EuclideanSpace ℝ (Fin q)) :
    0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ := by
  rw [PiLp.inner_apply]
  refine (hM.dotProduct_mulVec_nonneg v.ofLp).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, mulVec, dotProduct, mul_comm]

/-- Integrability of `‖obsVec S u ξ k i ω‖ ^ m` for `1 ≤ m ≤ 16`. -/
theorem integrable_norm_pow_obsVec_pos {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ} (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (i : Fin (n k)) {m : ℕ} (hm1 : 1 ≤ m) (hm16 : m ≤ 16) :
    Integrable (fun ω ↦ ‖obsVec S u ξ k i ω‖ ^ m) (P k) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hm : (m : ℝ≥0∞) ≤ 16 := by exact_mod_cast hm16
  exact ((h.memLp_obsVec k i).mono_exponent hm).integrable_norm_pow (by omega)

private lemma integral_sum₂ {Ω α β : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype α] [Fintype β] {f : α → β → Ω → ℝ} (hf : ∀ a b, Integrable (f a b) P) :
    ∫ ω, ∑ a, ∑ b, f a b ω ∂P = ∑ a, ∑ b, ∫ ω, f a b ω ∂P := by
  rw [MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun b _ ↦ hf a b]
  exact Finset.sum_congr rfl fun a _ ↦ MeasureTheory.integral_finsetSum Finset.univ fun b _ ↦ hf a b

private lemma integral_sum₃ {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype α]
    {f : α → α → α → Ω → ℝ} (hf : ∀ a b c, Integrable (f a b c) P) :
    ∫ ω, ∑ a, ∑ b, ∑ c, f a b c ω ∂P = ∑ a, ∑ b, ∑ c, ∫ ω, f a b c ω ∂P := by
  rw [MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun b _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun c _ ↦ hf a b c]
  exact Finset.sum_congr rfl fun a _ ↦ integral_sum₂ (hf a)

private lemma integral_sum₄ {Ω α : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype α]
    {f : α → α → α → α → Ω → ℝ} (hf : ∀ a b c d, Integrable (f a b c d) P) :
    ∫ ω, ∑ a, ∑ b, ∑ c, ∑ d, f a b c d ω ∂P = ∑ a, ∑ b, ∑ c, ∑ d, ∫ ω, f a b c d ω ∂P := by
  rw [MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun b _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun c _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun d _ ↦ hf a b c d]
  exact Finset.sum_congr rfl fun a _ ↦ integral_sum₃ (hf a)

end SharedHelpers

/-! ### 2. Fourth-Order Trace Consistency (`lem:consistencyof4th`) -/

section ConsistencyOfFourth

private lemma abs_nu_four_sub_le {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    |nu A 4 - nu B 4| ≤ √(matEntryL2Sq (A ^ 2 - B ^ 2)) * √(2 * (nu A 4 + nu B 4)) := by
  let X := A ^ 2; let Y := B ^ 2
  have hX := (hA.pow 2).isHermitian.isSymm; have hY := (hB.pow 2).isHermitian.isSymm
  have hadd : (X + Y).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.add_apply]
    dsimp only [X, Y]; rw [hX.apply, hY.apply]
  have hsub : (X - Y).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.sub_apply]
    dsimp only [X, Y]; rw [hX.apply, hY.apply]
  have hdiff : nu A 4 - nu B 4 = ((X - Y) * (X + Y)).trace := by
    rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_add, Matrix.trace_mul_comm X Y, nu_def, nu_def]
    simp_rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; simp only [X, Y]; ring
  have hcs := abs_trace_mul_le_sqrt_matEntryL2Sq (A := X - Y) hadd
  rw [← hdiff] at hcs
  have hsum_l2 : matEntryL2Sq (X + Y) + matEntryL2Sq (X - Y) = 2 * (nu A 4 + nu B 4) := by
    rw [← nu_two_eq_matEntryL2Sq hadd, ← nu_two_eq_matEntryL2Sq hsub, nu_def, nu_def,
      sq, sq, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_sub, nu_def, nu_def]
    simp_rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; simp only [X, Y]; ring
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by linarith [matEntryL2Sq_nonneg (X - Y)])) (Real.sqrt_nonneg _))

private lemma matEntryL2Sq_sq_sub_sq {p : ℕ} {A B : Matrix (Fin p) (Fin p) ℝ}
    (hA : A.IsSymm) (hB : B.IsSymm) :
    matEntryL2Sq (A ^ 2 - B ^ 2) = nu A 4 - 2 * (B ^ 2 * A ^ 2).trace + nu B 4 := by
  have hA2 : (A ^ 2).IsSymm := by ext i j; simp [sq, Matrix.mul_apply, hA.apply _ _, mul_comm]
  have hB2 : (B ^ 2).IsSymm := by ext i j; simp [sq, Matrix.mul_apply, hB.apply _ _, mul_comm]
  have hsub : (A ^ 2 - B ^ 2).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.sub_apply]; rw [hA2.apply, hB2.apply]
  rw [← nu_two_eq_matEntryL2Sq hsub, nu_def, sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm (A ^ 2) (B ^ 2),
    nu_def, nu_def]
  simp_rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]; ring

private def rankOneMat {p : ℕ} (x : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun a b ↦ x a * x b

private lemma sampleCovFull_eq_smul_sum_rankOneMat {n p : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    sampleCovFull x = (n : ℝ)⁻¹ • ∑ i : Fin n, rankOneMat (x i) := by
  ext j l
  simp [sampleCovFull_apply, rankOneMat, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]

private lemma trace_mul_rankOneMat_sq {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (x y : EuclideanSpace ℝ (Fin p)) :
    (A * (rankOneMat x * rankOneMat y)).trace = ⟪x, y⟫_ℝ * ⟪y, A.toEuclideanLin x⟫_ℝ := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, rankOneMat, Matrix.of_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma trace_four_rankOneMat {p : ℕ} (x₁ x₂ x₃ x₄ : EuclideanSpace ℝ (Fin p)) :
    (rankOneMat x₁ * rankOneMat x₂ * rankOneMat x₃ * rankOneMat x₄).trace =
      ⟪x₁, x₂⟫_ℝ * ⟪x₂, x₃⟫_ℝ * ⟪x₃, x₄⟫_ℝ * ⟪x₄, x₁⟫_ℝ := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, rankOneMat, Matrix.of_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma nu_four_sampleCovFull_eq {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    nu (sampleCovFull x) 4 = (n : ℝ)⁻¹ ^ 4 * ∑ t : Fin 4 → Fin n,
      ⟪x (t 0), x (t 1)⟫_ℝ * ⟪x (t 1), x (t 2)⟫_ℝ *
        ⟪x (t 2), x (t 3)⟫_ℝ * ⟪x (t 3), x (t 0)⟫_ℝ := by
  rw [nu_def, sampleCovFull_eq_smul_sum_rankOneMat]
  let A : Matrix (Fin p) (Fin p) ℝ := ∑ i : Fin n, rankOneMat (x i)
  have hA4 : ((n : ℝ)⁻¹ • A) ^ 4 = ((n : ℝ)⁻¹ ^ 4) • (A * A * A * A) := by
    simp only [show (4 : ℕ) = 1 + 1 + 1 + 1 by rfl, pow_add, pow_one, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]; congr 1; ring
  rw [hA4, Matrix.trace_smul, smul_eq_mul]; congr 1
  simp only [A, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
  let e : (Fin n × Fin n × Fin n × Fin n) ≃ (Fin 4 → Fin n) :=
    { toFun := fun q ↦ ![q.2.2.2, q.2.2.1, q.2.1, q.1]
      invFun := fun t ↦ (t 3, t 2, t 1, t 0)
      left_inv := fun ⟨_, _, _, _⟩ ↦ rfl
      right_inv := fun t ↦ by ext i; fin_cases i <;> rfl }
  have hflat : (∑ x₁ : Fin n, ∑ x₂ : Fin n, ∑ x₃ : Fin n, ∑ x₄ : Fin n,
      (rankOneMat (x x₄) * rankOneMat (x x₃) * rankOneMat (x x₂) * rankOneMat (x x₁)).trace) =
      ∑ q : Fin n × Fin n × Fin n × Fin n,
        ⟪x q.2.2.2, x q.2.2.1⟫_ℝ * ⟪x q.2.2.1, x q.2.1⟫_ℝ *
          ⟪x q.2.1, x q.1⟫_ℝ * ⟪x q.1, x q.2.2.2⟫_ℝ := by
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦
      Finset.sum_congr rfl fun x₃ _ ↦ Finset.sum_congr rfl fun x₄ _ ↦ ?_
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (rankOneMat (x x₄)),
      ← Matrix.mul_assoc _ (rankOneMat (x x₂)), trace_four_rankOneMat]
  rw [hflat]
  exact Fintype.sum_equiv e _ (fun t ↦ ⟪x (t 0), x (t 1)⟫_ℝ * ⟪x (t 1), x (t 2)⟫_ℝ *
    ⟪x (t 2), x (t 3)⟫_ℝ * ⟪x (t 3), x (t 0)⟫_ℝ) fun _ ↦ rfl

private lemma trace_sq_mul_sampleCovFull_sq_eq {n p : ℕ}
    (B : Matrix (Fin p) (Fin p) ℝ) (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    (B * sampleCovFull x ^ 2).trace = (n : ℝ)⁻¹ ^ 2 * ∑ i₁ : Fin n, ∑ i₂ : Fin n,
      ⟪x i₁, x i₂⟫_ℝ * ⟪x i₂, B.toEuclideanLin (x i₁)⟫_ℝ := by
  rw [sampleCovFull_eq_smul_sum_rankOneMat]
  let A : Matrix (Fin p) (Fin p) ℝ := ∑ i : Fin n, rankOneMat (x i)
  have hsq : ((n : ℝ)⁻¹ • A) ^ 2 = ((n : ℝ)⁻¹ ^ 2) • (A * A) := by
    rw [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
  rw [hsq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; congr 1
  have hexp : B * (A * A) =
      ∑ i₁ : Fin n, ∑ i₂ : Fin n, B * (rankOneMat (x i₁) * rankOneMat (x i₂)) := by
    calc B * (A * A) = B * ∑ i₁ : Fin n, rankOneMat (x i₁) * A := by rw [Finset.sum_mul]
      _ = ∑ i₁ : Fin n, B * (rankOneMat (x i₁) * A) := Finset.mul_sum _ _ _
      _ = ∑ i₁ : Fin n, ∑ i₂ : Fin n, B * (rankOneMat (x i₁) * rankOneMat (x i₂)) :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
  rw [hexp, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_; rw [Matrix.trace_sum]
  exact Finset.sum_congr rfl fun i₂ _ ↦ trace_mul_rankOneMat_sq B (x i₁) (x i₂)

private lemma four_nonneg_mul_le (a b c d : ℝ) :
    a * b * c * d ≤ (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) / 4 := by
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2), sq_nonneg (a * b - c * d)]

private lemma ne_of_insert_pair_card_three {α : Type*} [DecidableEq α] {x y z : α}
    (h : ({x, y, z} : Finset α).card = 3) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have hle {u v : α} (hsub : ({x, y, z} : Finset α) ⊆ {u, v}) : False := by
    have := (Finset.card_le_card hsub).trans (Finset.card_le_two (a := u) (b := v))
    omega
  refine ⟨fun heq ↦ hle (u := y) (v := z) ?_, fun heq ↦ hle (u := y) (v := z) ?_,
    fun heq ↦ hle (u := x) (v := z) ?_⟩ <;>
  · subst heq; intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢; tauto

private lemma card_insert_four_eq_three {α : Type*} [DecidableEq α] {a b c d : α}
    (h : ({a, b, c, d} : Finset α).card = 3) :
    (a = b ∧ a ≠ c ∧ a ≠ d ∧ c ≠ d) ∨ (b = c ∧ b ≠ a ∧ b ≠ d ∧ a ≠ d) ∨
    (c = d ∧ c ≠ a ∧ c ≠ b ∧ a ≠ b) ∨ (d = a ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) ∨
    (a = c ∧ a ≠ b ∧ a ≠ d ∧ b ≠ d) ∨ (b = d ∧ b ≠ a ∧ b ≠ c ∧ a ≠ c) := by
  have hmem {u v w : α}
      (heq : ∀ x, x ∈ ({a, b, c, d} : Finset α) ↔ x ∈ ({u, v, w} : Finset α)) :
      u ≠ v ∧ u ≠ w ∧ v ≠ w :=
    ne_of_insert_pair_card_three ((Finset.ext heq) ▸ h)
  by_cases hab : a = b
  · exact Or.inl ⟨hab, hmem fun x ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, hab]; tauto⟩
  · by_cases hbc : b = c
    · exact Or.inr (Or.inl ⟨hbc, hmem fun x ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, hbc]; tauto⟩)
    · by_cases hcd : c = d
      · exact Or.inr (Or.inr (Or.inl ⟨hcd, hmem fun x ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, hcd]; tauto⟩))
      · by_cases hda : d = a
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hda, hmem fun x ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton, hda]; tauto⟩)))
        · by_cases hac : a = c
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hac, hmem fun x ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton, hac]; tauto⟩))))
          · by_cases hbd : b = d
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hbd, hmem fun x ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton, hbd]; tauto⟩))))
            · have h4 : ({a, b, c, d} : Finset α).card = 4 := by
                rw [Finset.card_insert_of_notMem (by simp [hab, hac, Ne.symm hda]),
                  Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
              omega

private lemma card_insert_four_le_two {α : Type*} [DecidableEq α] {a b c d : α}
    (h : ({a, b, c, d} : Finset α).card ≤ 2) :
    (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) ∨
    (a = b ∧ a = c) ∨ (a = b ∧ a = d) ∨ (a = c ∧ a = d) ∨ (b = c ∧ b = d) := by
  have h3 {x y z : α} (hsub : ({x, y, z} : Finset α) ⊆ {a, b, c, d}) :
      x = y ∨ x = z ∨ y = z := by
    by_contra! hne
    have hcard : ({x, y, z} : Finset α).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne.1, hne.2.1]), Finset.card_pair hne.2.2]
    have := (Finset.card_le_card hsub).trans h
    omega
  rcases h3 (by intro x hx; simp at hx ⊢; tauto : ({a, b, c} : Finset α) ⊆ {a, b, c, d}) with
    hab | hac | hbc
  · rcases h3 (by intro x hx; simp at hx ⊢; tauto : ({a, c, d} : Finset α) ⊆ {a, b, c, d}) with
      hac | had | hcd
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hab, hac⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hab, had⟩))))
    · exact Or.inl ⟨hab, hcd⟩
  · rcases h3 (by intro x hx; simp at hx ⊢; tauto : ({a, b, d} : Finset α) ⊆ {a, b, c, d}) with
      hab | had | hbd
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hab, hac⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hac, had⟩)))))
    · exact Or.inr (Or.inl ⟨hac, hbd⟩)
  · rcases h3 (by intro x hx; simp at hx ⊢; tauto : ({a, b, d} : Finset α) ⊆ {a, b, c, d}) with
      hab | had | hbd
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hab, hab.trans hbc⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨had, hbc⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hbc, hbd⟩)))))

section NullFourthTraceLemmas

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

private lemma abs_coord_mul_le_norm_sq {q : ℕ} (j l : Fin q) (v : EuclideanSpace ℝ (Fin q)) :
    |v j * v l| ≤ ‖v‖ ^ 2 := by
  rw [abs_mul, sq]
  exact mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j)
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v l) (abs_nonneg _) (norm_nonneg _)

private lemma integrable_triple_obsVec_bound (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (a b c : Fin (n k)) {f₀ f₁ f₂ : EuclideanSpace ℝ (Fin (p k)) → ℝ}
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hb₀ : ∀ v, |f₀ v| ≤ ‖v‖ ^ 4) (hb₁ : ∀ v, |f₁ v| ≤ ‖v‖ ^ 2)
    (hb₂ : ∀ v, |f₂ v| ≤ ‖v‖ ^ 2) :
    Integrable (fun ω ↦ f₀ (obsVec S u ξ k a ω)) (P k) ∧
      Integrable (fun ω ↦ f₀ (obsVec S u ξ k a ω) * f₁ (obsVec S u ξ k b ω) *
        f₂ (obsVec S u ξ k c ω)) (P k) := by
  let x := obsVec S u ξ k
  have ha4 := integrable_norm_pow_obsVec_pos h k a (m := 4) (by decide) (by decide)
  have ha8 := integrable_norm_pow_obsVec_pos h k a (m := 8) (by decide) (by decide)
  have hb8 := integrable_norm_pow_obsVec_pos h k b (m := 8) (by decide) (by decide)
  have hc8 := integrable_norm_pow_obsVec_pos h k c (m := 8) (by decide) (by decide)
  have hma := (hf₀.comp_aemeasurable (h.aemeasurable_obsVec k a)).aestronglyMeasurable
  have hmb := (hf₁.comp_aemeasurable (h.aemeasurable_obsVec k b)).aestronglyMeasurable
  have hmc := (hf₂.comp_aemeasurable (h.aemeasurable_obsVec k c)).aestronglyMeasurable
  refine ⟨ha4.mono' hma (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]; exact hb₀ (x a ω)), ?_⟩
  have hdom : Integrable (fun ω ↦
      (‖x a ω‖ ^ 8 + ‖x a ω‖ ^ 8 + ‖x b ω‖ ^ 8 + ‖x c ω‖ ^ 8) / 4) (P k) :=
    (((ha8.add ha8).add hb8).add hc8).div_const 4
  refine hdom.mono' ((hma.mul hmb).mul hmc) (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  have hmul : |f₀ (x a ω)| * |f₁ (x b ω)| * |f₂ (x c ω)| ≤
      ‖x a ω‖ ^ 2 * ‖x a ω‖ ^ 2 * ‖x b ω‖ ^ 2 * ‖x c ω‖ ^ 2 := by
    have h01 := mul_le_mul (hb₀ (x a ω)) (hb₁ (x b ω)) (abs_nonneg _) (pow_nonneg (norm_nonneg _) 4)
    exact (mul_le_mul h01 (hb₂ (x c ω)) (by positivity) (by positivity)).trans_eq (by ring)
  exact hmul.trans ((four_nonneg_mul_le _ _ _ _).trans_eq (by ring))

private lemma integral_triple_obsVec_indep (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) {a b c : Fin (n k)} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (f₀ f₁ f₂ : EuclideanSpace ℝ (Fin (p k)) → ℝ)
    (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    ∫ ω, f₀ (obsVec S u ξ k a ω) * f₁ (obsVec S u ξ k b ω) * f₂ (obsVec S u ξ k c ω) ∂P k =
      (∫ ω, f₀ (obsVec S u ξ k a ω) ∂P k) * (∫ ω, f₁ (obsVec S u ξ k b ω) ∂P k) *
        (∫ ω, f₂ (obsVec S u ξ k c ω) ∂P k) := by
  let idx : Fin 3 → Fin (n k) := fun q ↦ match q with | 0 => a | 1 => b | 2 => c
  have hidx : Function.Injective idx := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp only [idx] at hij
    · rfl
    · exact absurd hij hab
    · exact absurd hij hac
    · exact absurd hij.symm hab
    · rfl
    · exact absurd hij hbc
    · exact absurd hij.symm hac
    · exact absurd hij.symm hbc
    · rfl
  let g : Fin 3 → EuclideanSpace ℝ (Fin (p k)) → ℝ := fun q ↦
    match q with | 0 => f₀ | 1 => f₁ | 2 => f₂
  have hprod : (fun ω ↦ f₀ (obsVec S u ξ k a ω) * f₁ (obsVec S u ξ k b ω) *
      f₂ (obsVec S u ξ k c ω)) = fun ω ↦ ∏ q : Fin 3, g q (obsVec S u ξ k (idx q) ω) :=
    funext fun ω ↦ by simp only [Fin.prod_univ_three, g, idx]
  rw [hprod, ((h.iIndepFun_obsVec k).precomp hidx).integral_fun_prod_comp
    (fun q ↦ h.aemeasurable_obsVec k (idx q)) (fun q ↦ by
      fin_cases q <;> simp only [g] <;> [exact hf₀.aestronglyMeasurable;
        exact hf₁.aestronglyMeasurable; exact hf₂.aestronglyMeasurable]), Fin.prod_univ_three]

private lemma integral_T4_abs_le (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (t : Fin 4 → Fin (n k)) :
    Integrable (fun ω ↦
      ⟪obsVec S u ξ k (t 0) ω, obsVec S u ξ k (t 1) ω⟫_ℝ *
        ⟪obsVec S u ξ k (t 1) ω, obsVec S u ξ k (t 2) ω⟫_ℝ *
        ⟪obsVec S u ξ k (t 2) ω, obsVec S u ξ k (t 3) ω⟫_ℝ *
        ⟪obsVec S u ξ k (t 3) ω, obsVec S u ξ k (t 0) ω⟫_ℝ) (P k) ∧
    ∫ ω, |⟪obsVec S u ξ k (t 0) ω, obsVec S u ξ k (t 1) ω⟫_ℝ *
        ⟪obsVec S u ξ k (t 1) ω, obsVec S u ξ k (t 2) ω⟫_ℝ *
        ⟪obsVec S u ξ k (t 2) ω, obsVec S u ξ k (t 3) ω⟫_ℝ *
        ⟪obsVec S u ξ k (t 3) ω, obsVec S u ξ k (t 0) ω⟫_ℝ| ∂P k ≤
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 * gaussianQuadMoment (S k) 4 := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let n8 (i : Fin (n k)) := integrable_norm_pow_obsVec_pos h k i (m := 8) (by decide) (by decide)
  have h12 : Integrable (fun ω ↦ ‖obsVec S u ξ k (t 0) ω‖ ^ 8 + ‖obsVec S u ξ k (t 1) ω‖ ^ 8)
      (P k) := (n8 (t 0)).add (n8 (t 1))
  have h123 : Integrable (fun ω ↦ ‖obsVec S u ξ k (t 0) ω‖ ^ 8 + ‖obsVec S u ξ k (t 1) ω‖ ^ 8 +
      ‖obsVec S u ξ k (t 2) ω‖ ^ 8) (P k) := h12.add (n8 (t 2))
  have hdom : Integrable (fun ω ↦ (‖obsVec S u ξ k (t 0) ω‖ ^ 8 + ‖obsVec S u ξ k (t 1) ω‖ ^ 8 +
      ‖obsVec S u ξ k (t 2) ω‖ ^ 8 + ‖obsVec S u ξ k (t 3) ω‖ ^ 8) / 4) (P k) :=
    (h123.add (n8 (t 3))).div_const 4
  have hmeas : AEStronglyMeasurable (fun ω ↦
      ⟪obsVec S u ξ k (t 0) ω, obsVec S u ξ k (t 1) ω⟫_ℝ *
        ⟪obsVec S u ξ k (t 1) ω, obsVec S u ξ k (t 2) ω⟫_ℝ *
        ⟪obsVec S u ξ k (t 2) ω, obsVec S u ξ k (t 3) ω⟫_ℝ *
        ⟪obsVec S u ξ k (t 3) ω, obsVec S u ξ k (t 0) ω⟫_ℝ) (P k) := by
    have hm (a b : Fin 4) : AEStronglyMeasurable
        (fun ω ↦ ⟪obsVec S u ξ k (t a) ω, obsVec S u ξ k (t b) ω⟫_ℝ) (P k) :=
      ((continuous_fst.inner continuous_snd).measurable.comp_aemeasurable
        ((h.aemeasurable_obsVec k (t a)).prodMk
          (h.aemeasurable_obsVec k (t b)))).aestronglyMeasurable
    exact (((hm 0 1).mul (hm 1 2)).mul (hm 2 3)).mul (hm 3 0)
  have hpt (ω : Ω k) :
      |⟪obsVec S u ξ k (t 0) ω, obsVec S u ξ k (t 1) ω⟫_ℝ *
        ⟪obsVec S u ξ k (t 1) ω, obsVec S u ξ k (t 2) ω⟫_ℝ *
        ⟪obsVec S u ξ k (t 2) ω, obsVec S u ξ k (t 3) ω⟫_ℝ *
        ⟪obsVec S u ξ k (t 3) ω, obsVec S u ξ k (t 0) ω⟫_ℝ| ≤
      (‖obsVec S u ξ k (t 0) ω‖ ^ 8 + ‖obsVec S u ξ k (t 1) ω‖ ^ 8 +
        ‖obsVec S u ξ k (t 2) ω‖ ^ 8 + ‖obsVec S u ξ k (t 3) ω‖ ^ 8) / 4 := by
    rw [abs_mul, abs_mul, abs_mul]
    have h012 := mul_le_mul (mul_le_mul
      (abs_real_inner_le_norm (obsVec S u ξ k (t 0) ω) (obsVec S u ξ k (t 1) ω))
      (abs_real_inner_le_norm (obsVec S u ξ k (t 1) ω) (obsVec S u ξ k (t 2) ω))
      (abs_nonneg _) (by positivity))
      (abs_real_inner_le_norm (obsVec S u ξ k (t 2) ω) (obsVec S u ξ k (t 3) ω))
      (abs_nonneg _) (by positivity)
    have hprod := (mul_le_mul h012
      (abs_real_inner_le_norm (obsVec S u ξ k (t 3) ω) (obsVec S u ξ k (t 0) ω))
      (abs_nonneg _) (by positivity)).trans_eq (show _ =
      ‖obsVec S u ξ k (t 0) ω‖ ^ 2 * ‖obsVec S u ξ k (t 1) ω‖ ^ 2 *
        ‖obsVec S u ξ k (t 2) ω‖ ^ 2 * ‖obsVec S u ξ k (t 3) ω‖ ^ 2 by ring)
    exact hprod.trans ((four_nonneg_mul_le _ _ _ _).trans_eq (by ring))
  have hint := hdom.mono' hmeas (Eventually.of_forall hpt)
  refine ⟨hint, (integral_mono hint.abs hdom hpt).trans_eq ?_⟩
  rw [integral_div, integral_add h123 (n8 (t 3)), integral_add h12 (n8 (t 2)),
    integral_add (n8 (t 0)) (n8 (t 1))]
  have hm4 (i : Fin (n k)) : ∫ ω, ‖obsVec S u ξ k i ω‖ ^ 8 ∂P k =
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 * gaussianQuadMoment (S k) 4 := by
    simpa only [show 2 * 4 = 8 by rfl] using integral_norm_pow_two_mul_obsVec h k i 4 (by decide)
  rw [hm4 (t 0), hm4 (t 1), hm4 (t 2), hm4 (t 3)]; ring

private lemma integral_T4_four_distinct (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) {t : Fin 4 → Fin (n k)} (ht : Function.Injective t) :
    ∫ ω, ⟪obsVec S u ξ k (t 0) ω, obsVec S u ξ k (t 1) ω⟫_ℝ *
        ⟪obsVec S u ξ k (t 1) ω, obsVec S u ξ k (t 2) ω⟫_ℝ *
        ⟪obsVec S u ξ k (t 2) ω, obsVec S u ξ k (t 3) ω⟫_ℝ *
        ⟪obsVec S u ξ k (t 3) ω, obsVec S u ξ k (t 0) ω⟫_ℝ ∂P k = nu (S k) 4 := by
  let x := obsVec S u ξ k
  have hexp (ω : Ω k) :
      ⟪x (t 0) ω, x (t 1) ω⟫_ℝ * ⟪x (t 1) ω, x (t 2) ω⟫_ℝ *
        ⟪x (t 2) ω, x (t 3) ω⟫_ℝ * ⟪x (t 3) ω, x (t 0) ω⟫_ℝ =
      ∑ j₁ : Fin (p k), ∑ j₂ : Fin (p k), ∑ j₃ : Fin (p k), ∑ j₄ : Fin (p k),
        (x (t 0) ω j₄ * x (t 0) ω j₁) * (x (t 1) ω j₄ * x (t 1) ω j₃) *
          (x (t 2) ω j₃ * x (t 2) ω j₂) * (x (t 3) ω j₂ * x (t 3) ω j₁) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hint_prod (j₁ j₂ j₃ j₄ : Fin (p k)) : Integrable (fun ω ↦
      (x (t 0) ω j₄ * x (t 0) ω j₁) * (x (t 1) ω j₄ * x (t 1) ω j₃) *
        (x (t 2) ω j₃ * x (t 2) ω j₂) * (x (t 3) ω j₂ * x (t 3) ω j₁)) (P k) := by
    let n8 (i : Fin (n k)) := integrable_norm_pow_obsVec_pos h k i (m := 8) (by decide) (by decide)
    have hdom : Integrable (fun ω ↦
        (‖x (t 0) ω‖ ^ 8 + ‖x (t 1) ω‖ ^ 8 + ‖x (t 2) ω‖ ^ 8 + ‖x (t 3) ω‖ ^ 8) / 4) (P k) :=
      ((((n8 (t 0)).add (n8 (t 1))).add (n8 (t 2))).add (n8 (t 3))).div_const 4
    have hm (a : Fin 4) (u v : Fin (p k)) :
        AEStronglyMeasurable (fun ω ↦ x (t a) ω u * x (t a) ω v) (P k) :=
      (((EuclideanSpace.proj u).continuous.mul
        (EuclideanSpace.proj v).continuous).measurable.comp_aemeasurable
        (h.aemeasurable_obsVec k (t a))).aestronglyMeasurable
    refine hdom.mono' ((((hm 0 j₄ j₁).mul (hm 1 j₄ j₃)).mul (hm 2 j₃ j₂)).mul (hm 3 j₂ j₁))
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have h01 := mul_le_mul (abs_coord_mul_le_norm_sq j₄ j₁ (x (t 0) ω))
      (abs_coord_mul_le_norm_sq j₄ j₃ (x (t 1) ω)) (abs_nonneg _) (sq_nonneg _)
    have h012 := mul_le_mul h01 (abs_coord_mul_le_norm_sq j₃ j₂ (x (t 2) ω))
      (by positivity) (by positivity)
    exact (mul_le_mul h012 (abs_coord_mul_le_norm_sq j₂ j₁ (x (t 3) ω))
      (by positivity) (by positivity)).trans ((four_nonneg_mul_le _ _ _ _).trans_eq (by ring))
  have hind := (h.iIndepFun_obsVec k).precomp ht
  have hS_symm := (h.sigma_posSemidef k).isHermitian.isSymm
  rw [integral_congr_ae (Eventually.of_forall hexp), integral_sum₄ hint_prod]
  have hterm (j₁ j₂ j₃ j₄ : Fin (p k)) :
      ∫ ω, (x (t 0) ω j₄ * x (t 0) ω j₁) * (x (t 1) ω j₄ * x (t 1) ω j₃) *
          (x (t 2) ω j₃ * x (t 2) ω j₂) * (x (t 3) ω j₂ * x (t 3) ω j₁) ∂P k =
        S k j₁ j₄ * S k j₄ j₃ * S k j₃ j₂ * S k j₂ j₁ := by
    let g : Fin 4 → EuclideanSpace ℝ (Fin (p k)) → ℝ := fun a v ↦
      match a with | 0 => v j₄ * v j₁ | 1 => v j₄ * v j₃ | 2 => v j₃ * v j₂ | 3 => v j₂ * v j₁
    have hprod_eq : (fun ω ↦ (x (t 0) ω j₄ * x (t 0) ω j₁) * (x (t 1) ω j₄ * x (t 1) ω j₃) *
        (x (t 2) ω j₃ * x (t 2) ω j₂) * (x (t 3) ω j₂ * x (t 3) ω j₁)) =
        fun ω ↦ ∏ a : Fin 4, g a (x (t a) ω) := funext fun ω ↦ by
      simp only [Fin.prod_univ_four, g]
    rw [hprod_eq, hind.integral_fun_prod_comp (fun a ↦ h.aemeasurable_obsVec k (t a)) (fun a ↦ by
      fin_cases a <;> exact (by dsimp only [g]; fun_prop : Measurable _).aestronglyMeasurable),
      Fin.prod_univ_four]
    dsimp only [g]
    change (∫ ω, x (t 0) ω j₄ * x (t 0) ω j₁ ∂P k) * (∫ ω, x (t 1) ω j₄ * x (t 1) ω j₃ ∂P k) *
        (∫ ω, x (t 2) ω j₃ * x (t 2) ω j₂ ∂P k) * (∫ ω, x (t 3) ω j₂ * x (t 3) ω j₁ ∂P k) = _
    rw [integral_obsVec_coord_mul h k (t 0) j₄ j₁, integral_obsVec_coord_mul h k (t 1) j₄ j₃,
      integral_obsVec_coord_mul h k (t 2) j₃ j₂, integral_obsVec_coord_mul h k (t 3) j₂ j₁,
      hS_symm.apply j₄ j₁]
  simp_rw [hterm]
  rw [nu_def, show (4 : ℕ) = 1 + 1 + 1 + 1 by rfl, pow_add, pow_add, pow_add, pow_one,
    Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]

private lemma integral_norm_sq_mul_quadForm_sq_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (a : Fin (n k)) :
    ∫ ω, ‖obsVec S u ξ k a ω‖ ^ 2 *
        ⟪obsVec S u ξ k a ω, (S k ^ 2).toEuclideanLin (obsVec S u ξ k a ω)⟫_ℝ ∂P k =
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 *
        (2 * nu (S k) 4 + nu (S k) 3 * nu (S k) 1) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hid := ((h.identDistrib_obsVec k a).comp
    (u := fun v : EuclideanSpace ℝ (Fin (p k)) ↦ ‖v‖ ^ 2 * ⟪v, (S k ^ 2).toEuclideanLin v⟫_ℝ)
    (by fun_prop)).integral_eq
  dsimp only [Function.comp_def] at hid; rw [hid]
  have hnorm_eq (v : EuclideanSpace ℝ (Fin (p k))) :
      ‖v‖ ^ 2 * ⟪v, (S k ^ 2).toEuclideanLin v⟫_ℝ =
        ⟪v, (1 : Matrix (Fin (p k)) (Fin (p k)) ℝ).toEuclideanLin v⟫_ℝ *
          ⟪v, (S k ^ 2).toEuclideanLin v⟫_ℝ := by
    rw [Matrix.toLpLin_one, LinearMap.id_apply, real_inner_self_eq_norm_sq]
  simp_rw [obsVec_apply, hnorm_eq]
  have hξ4 : Integrable (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 4) (P k) :=
    (((h.xi_memLp k).mono_exponent (by norm_num : (4 : ℝ≥0∞) ≤ 16)).integrable_norm_pow
      (by decide)).congr (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (h.xi_nonneg k _ ω)])
  rw [(integral_inner_mul_inner_ellipticalObs (h.p_pos k) (h.sigma_posSemidef k)
    (h.u_hasLaw k) (h.xi_memLp k).aestronglyMeasurable.aemeasurable (h.xi_nonneg k _)
    (h.u_indep_xi k) hξ4 1 (S k ^ 2)).2,
    ((h.sigma_posSemidef k).pow 2).isHermitian.isSymm.eq]
  simp only [Matrix.one_mul]
  rw [← nu_one,
    show (S k ^ 2 * S k).trace = nu (S k) 3 by
      rw [nu_def, show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one],
    show (S k * S k ^ 2 * S k).trace = nu (S k) 4 by
      rw [nu_def, show (4 : ℕ) = 1 + 2 + 1 by rfl, pow_add, pow_add, pow_one]]
  ring

private lemma integral_quadForm_sq_obsVec (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) (a : Fin (n k)) :
    ∫ ω, ⟪obsVec S u ξ k a ω, (S k).toEuclideanLin (obsVec S u ξ k a ω)⟫_ℝ ^ 2 ∂P k =
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 * (2 * nu (S k) 4 + nu (S k) 2 ^ 2) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hid := ((h.identDistrib_obsVec k a).comp
    (u := fun v : EuclideanSpace ℝ (Fin (p k)) ↦ ⟪v, (S k).toEuclideanLin v⟫_ℝ ^ 2)
    (by fun_prop)).integral_eq
  dsimp only [Function.comp_def] at hid; rw [hid]
  simp_rw [obsVec_apply, sq]
  have hξ4 : Integrable (fun ω ↦ ξ k ⟨0, h.n_pos k⟩ ω ^ 4) (P k) :=
    (((h.xi_memLp k).mono_exponent (by norm_num : (4 : ℝ≥0∞) ≤ 16)).integrable_norm_pow
      (by decide)).congr (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [Real.norm_eq_abs, abs_of_nonneg (h.xi_nonneg k _ ω)])
  rw [(integral_inner_mul_inner_ellipticalObs (h.p_pos k) (h.sigma_posSemidef k)
    (h.u_hasLaw k) (h.xi_memLp k).aestronglyMeasurable.aemeasurable (h.xi_nonneg k _)
    (h.u_indep_xi k) hξ4 (S k) (S k)).2,
    (h.sigma_posSemidef k).isHermitian.isSymm.eq,
    show (S k * S k).trace = nu (S k) 2 by rw [nu_def, sq],
    show (S k * S k * S k * S k).trace = nu (S k) 4 by
      rw [nu_def, show (4 : ℕ) = 1 + 1 + 1 + 1 by rfl, pow_add, pow_add, pow_add, pow_one]]
  ring

private lemma integral_T4_adj (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) {a b c : Fin (n k)} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∫ ω, ‖obsVec S u ξ k a ω‖ ^ 2 * ⟪obsVec S u ξ k a ω, obsVec S u ξ k b ω⟫_ℝ *
        ⟪obsVec S u ξ k b ω, obsVec S u ξ k c ω⟫_ℝ *
        ⟪obsVec S u ξ k c ω, obsVec S u ξ k a ω⟫_ℝ ∂P k =
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 *
        (2 * nu (S k) 4 + nu (S k) 3 * nu (S k) 1) := by
  let x := obsVec S u ξ k
  have hba (j l : Fin (p k)) (v : EuclideanSpace ℝ (Fin (p k))) :
      |‖v‖ ^ 2 * (v l * v j)| ≤ ‖v‖ ^ 4 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (abs_coord_mul_le_norm_sq l j v) (sq_nonneg _)).trans_eq
      (by ring)
  have hint_fn (j m l : Fin (p k)) :=
    integrable_triple_obsVec_bound h k a b c (f₀ := fun v ↦ ‖v‖ ^ 2 * (v l * v j))
      (f₁ := fun v ↦ v l * v m) (f₂ := fun v ↦ v m * v j)
      (by fun_prop) (by fun_prop) (by fun_prop) (hba j l)
      (abs_coord_mul_le_norm_sq l m) (abs_coord_mul_le_norm_sq m j)
  have hexp (ω : Ω k) :
      ‖x a ω‖ ^ 2 * ⟪x a ω, x b ω⟫_ℝ * ⟪x b ω, x c ω⟫_ℝ * ⟪x c ω, x a ω⟫_ℝ =
      ∑ j : Fin (p k), ∑ m : Fin (p k), ∑ l : Fin (p k),
        (‖x a ω‖ ^ 2 * (x a ω l * x a ω j)) * (x b ω l * x b ω m) * (x c ω m * x c ω j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ by ring
  have hS_symm := (h.sigma_posSemidef k).isHermitian.isSymm
  rw [integral_congr_ae (Eventually.of_forall hexp), integral_sum₃ fun j m l ↦ (hint_fn j m l).2]
  have hterm (j m l : Fin (p k)) :
      ∫ ω, (‖x a ω‖ ^ 2 * (x a ω l * x a ω j)) * (x b ω l * x b ω m) * (x c ω m * x c ω j) ∂P k =
        ∫ ω, (‖x a ω‖ ^ 2 * (x a ω l * x a ω j)) * (S k l m * S k m j) ∂P k := by
    rw [integral_triple_obsVec_indep h k hab hac hbc
      (fun v ↦ ‖v‖ ^ 2 * (v l * v j)) (fun v ↦ v l * v m) (fun v ↦ v m * v j)
      (by fun_prop) (by fun_prop) (by fun_prop),
      integral_obsVec_coord_mul h k b l m, integral_obsVec_coord_mul h k c m j,
      mul_assoc, ← integral_mul_const]
  rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun l _ ↦ hterm j m l]
  rw [← integral_sum₃ fun j m l ↦ (hint_fn j m l).1.mul_const _]
  have hquad (ω : Ω k) : (∑ j : Fin (p k), ∑ m : Fin (p k), ∑ l : Fin (p k),
      (‖x a ω‖ ^ 2 * (x a ω l * x a ω j)) * (S k l m * S k m j)) =
      ‖x a ω‖ ^ 2 * ⟪x a ω, (S k ^ 2).toEuclideanLin (x a ω)⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, sq, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by
      rw [hS_symm.apply l m, hS_symm.apply m j]; ring
  rw [integral_congr_ae (Eventually.of_forall hquad)]
  exact integral_norm_sq_mul_quadForm_sq_obsVec h k a

private lemma integral_T4_alt (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) {a b c : Fin (n k)} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∫ ω, ⟪obsVec S u ξ k a ω, obsVec S u ξ k b ω⟫_ℝ ^ 2 *
        ⟪obsVec S u ξ k a ω, obsVec S u ξ k c ω⟫_ℝ ^ 2 ∂P k =
      ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 * (2 * nu (S k) 4 + nu (S k) 2 ^ 2) := by
  let x := obsVec S u ξ k
  have hba (j m l q : Fin (p k)) (v : EuclideanSpace ℝ (Fin (p k))) :
      |v q * v l * v m * v j| ≤ ‖v‖ ^ 4 := by
    rw [abs_mul, abs_mul, abs_mul]
    have h1 := mul_le_mul (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v q)
      (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v l) (abs_nonneg _) (norm_nonneg _)
    have h2 := mul_le_mul h1 (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v m)
      (by positivity) (by positivity)
    exact (mul_le_mul h2 (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v j)
      (by positivity) (by positivity)).trans_eq (by ring)
  have hint_fn (j m l q : Fin (p k)) :=
    integrable_triple_obsVec_bound h k a b c (f₀ := fun v ↦ v q * v l * v m * v j)
      (f₁ := fun v ↦ v q * v l) (f₂ := fun v ↦ v m * v j)
      (by fun_prop) (by fun_prop) (by fun_prop) (hba j m l q)
      (abs_coord_mul_le_norm_sq q l) (abs_coord_mul_le_norm_sq m j)
  have hexp (ω : Ω k) : ⟪x a ω, x b ω⟫_ℝ ^ 2 * ⟪x a ω, x c ω⟫_ℝ ^ 2 =
      ∑ j : Fin (p k), ∑ m : Fin (p k), ∑ l : Fin (p k), ∑ q : Fin (p k),
        (x a ω q * x a ω l * x a ω m * x a ω j) * (x b ω q * x b ω l) * (x c ω m * x c ω j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sq, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hS_symm := (h.sigma_posSemidef k).isHermitian.isSymm
  rw [integral_congr_ae (Eventually.of_forall hexp),
    integral_sum₄ fun j m l q ↦ (hint_fn j m l q).2]
  have hterm (j m l q : Fin (p k)) :
      ∫ ω, (x a ω q * x a ω l * x a ω m * x a ω j) *
          (x b ω q * x b ω l) * (x c ω m * x c ω j) ∂P k =
        ∫ ω, (x a ω q * x a ω l * x a ω m * x a ω j) * (S k q l * S k m j) ∂P k := by
    rw [integral_triple_obsVec_indep h k hab hac hbc
      (fun v ↦ v q * v l * v m * v j) (fun v ↦ v q * v l) (fun v ↦ v m * v j)
      (by fun_prop) (by fun_prop) (by fun_prop),
      integral_obsVec_coord_mul h k b q l, integral_obsVec_coord_mul h k c m j,
      mul_assoc, ← integral_mul_const]
  rw [Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦
    Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ hterm j m l q]
  rw [← integral_sum₄ fun j m l q ↦ (hint_fn j m l q).1.mul_const _]
  have hquad (ω : Ω k) : (∑ j : Fin (p k), ∑ m : Fin (p k), ∑ l : Fin (p k), ∑ q : Fin (p k),
      (x a ω q * x a ω l * x a ω m * x a ω j) * (S k q l * S k m j)) =
      ⟪x a ω, (S k).toEuclideanLin (x a ω)⟫_ℝ ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦
      Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        rw [hS_symm.apply q l, hS_symm.apply m j]; ring
  rw [integral_congr_ae (Eventually.of_forall hquad)]
  exact integral_quadForm_sq_obsVec h k a

private lemma integral_nu_four_sampleCovFull_le (h : IsEllipticalNullArray n p P S u ξ τ) :
    ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ k,
      Integrable (fun ω ↦ nu (sampleCovFull (sampleArr S u ξ k ω)) 4) (P k) ∧
      ∫ ω, nu (sampleCovFull (sampleArr S u ξ k ω)) 4 ∂P k ≤
        nu (S k) 4 +
          18 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2 *
            (√(p k : ℝ) / (n k : ℝ)) * nu (S k) 2 ^ 2 +
          7 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 * C₄ *
            ((n k : ℝ) ^ 2)⁻¹ * nu (S k) 1 ^ 4 := by
  obtain ⟨C₄, hC₄, hg4_le⟩ := exists_bound_gaussianQuadMoment_of_posSemidef 4
  refine ⟨C₄, hC₄, fun k ↦ ?_⟩
  classical
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
  have hp1 : (1 : ℝ) ≤ √(p k : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr (h.p_pos k))
  let x := obsVec S u ξ k
  let T : (Fin 4 → Fin (n k)) → Ω k → ℝ := fun t ω ↦
    ⟪x (t 0) ω, x (t 1) ω⟫_ℝ * ⟪x (t 1) ω, x (t 2) ω⟫_ℝ *
      ⟪x (t 2) ω, x (t 3) ω⟫_ℝ * ⟪x (t 3) ω, x (t 0) ω⟫_ℝ
  have hT_int (t : Fin 4 → Fin (n k)) : Integrable (T t) (P k) := (integral_T4_abs_le h k t).1
  have hnu_eq : (fun ω ↦ nu (sampleCovFull (sampleArr S u ξ k ω)) 4) =
      fun ω ↦ (n k : ℝ)⁻¹ ^ 4 * ∑ t : Fin 4 → Fin (n k), T t ω := funext fun ω ↦ by
    simpa [T, x, sampleArr_apply] using nu_four_sampleCovFull_eq (sampleArr S u ξ k ω)
  refine ⟨hnu_eq ▸ (MeasureTheory.integrable_finsetSum Finset.univ fun t _ ↦
      hT_int t).const_mul _, ?_⟩
  rw [hnu_eq, integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ fun t _ ↦ hT_int t]
  let imgCard : (Fin 4 → Fin (n k)) → ℕ := fun t ↦ (Finset.univ.image t).card
  let s₄ : Finset (Fin 4 → Fin (n k)) := Finset.univ.filter fun t ↦ imgCard t = 4
  let s₃ : Finset (Fin 4 → Fin (n k)) := Finset.univ.filter fun t ↦ imgCard t = 3
  let s₁₂ : Finset (Fin 4 → Fin (n k)) := Finset.univ.filter fun t ↦ imgCard t ≤ 2
  have huniv_split :
      (∑ t : Fin 4 → Fin (n k), ∫ ω, T t ω ∂P k) =
        (∑ t ∈ s₄, ∫ ω, T t ω ∂P k) + (∑ t ∈ s₃, ∫ ω, T t ω ∂P k) +
          ∑ t ∈ s₁₂, ∫ ω, T t ω ∂P k := by
    have hdisj1 : Disjoint s₄ s₃ := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hdisj2 : Disjoint (s₄ ∪ s₃) s₁₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [s₄, s₃, s₁₂, Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    have hunion : s₄ ∪ s₃ ∪ s₁₂ = Finset.univ := by
      ext t; have hle4 : imgCard t ≤ 4 := Finset.card_image_le.trans (by simp)
      simp only [s₄, s₃, s₁₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; omega
    rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have hs4_le : ∑ t ∈ s₄, ∫ ω, T t ω ∂P k ≤ (n k : ℝ) ^ 4 * nu (S k) 4 := by
    have hterm (t : Fin 4 → Fin (n k)) (ht : t ∈ s₄) : ∫ ω, T t ω ∂P k = nu (S k) 4 := by
      have hcard : (Finset.univ.image t).card = Fintype.card (Fin 4) := by
        simpa [s₄, imgCard] using (Finset.mem_filter.mp ht).2
      rw [← Finset.card_univ, Finset.card_image_iff] at hcard
      exact integral_T4_four_distinct h k fun _ _ hab ↦
        hcard (Finset.mem_coe.mpr (Finset.mem_univ _)) (Finset.mem_coe.mpr (Finset.mem_univ _)) hab
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : (s₄.card : ℝ) ≤ (n k : ℝ) ^ 4 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by
        simp [Finset.card_univ, Fintype.card_fin])
    exact mul_le_mul_of_nonneg_right hcard_le (nu_nonneg (h.sigma_posSemidef k) 4)
  have hcard_img (t : Fin 4 → Fin (n k)) : ({t 0, t 1, t 2, t 3} : Finset (Fin (n k))) =
      Finset.univ.image t := by ext a; simp [Fin.exists_fin_succ, eq_comm]
  let r₂ := ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2
  have hs3_le : ∑ t ∈ s₃, ∫ ω, T t ω ∂P k ≤
      18 * r₂ * √(p k : ℝ) * (n k : ℝ) ^ 3 * nu (S k) 2 ^ 2 := by
    have hterm_le (t : Fin 4 → Fin (n k)) (ht : t ∈ s₃) :
        ∫ ω, T t ω ∂P k ≤ 3 * r₂ * √(p k : ℝ) * nu (S k) 2 ^ 2 := by
      have hr2_nn : 0 ≤ r₂ := ellipticalRatio_nonneg _ _ _ _
      have h4 := nu_four_le_nu_two_sq (h.sigma_posSemidef k)
      have h13 : nu (S k) 3 * nu (S k) 1 ≤ √(p k : ℝ) * nu (S k) 2 ^ 2 := by
        simpa only [mul_comm] using nu_one_mul_nu_three_le_sqrt_mul_nu_two_sq (h.sigma_posSemidef k)
      have hnu2_sq_nn : 0 ≤ nu (S k) 2 ^ 2 := sq_nonneg _
      have hadj_le : r₂ * (2 * nu (S k) 4 + nu (S k) 3 * nu (S k) 1) ≤
          3 * r₂ * √(p k : ℝ) * nu (S k) 2 ^ 2 := by
        nlinarith [le_mul_of_one_le_left hnu2_sq_nn hp1]
      have halt_le : r₂ * (2 * nu (S k) 4 + nu (S k) 2 ^ 2) ≤
          3 * r₂ * √(p k : ℝ) * nu (S k) 2 ^ 2 := by
        nlinarith [le_mul_of_one_le_left hnu2_sq_nn hp1]
      have hc3 : ({t 0, t 1, t 2, t 3} : Finset (Fin (n k))).card = 3 :=
        (hcard_img t).symm ▸ (Finset.mem_filter.mp ht).2
      rcases card_insert_four_eq_three hc3 with
        ⟨h01, h02, h03, h23⟩ | ⟨h12, h10, h13, h03⟩ | ⟨h23, h20, h21, h01⟩ |
        ⟨h30, h01, h02, h12⟩ | ⟨h02, h01, h03, h13⟩ | ⟨h13, h10, h12, h02⟩
      · rw [show T t = fun ω ↦ ‖x (t 0) ω‖ ^ 2 * ⟪x (t 0) ω, x (t 2) ω⟫_ℝ *
            ⟪x (t 2) ω, x (t 3) ω⟫_ℝ * ⟪x (t 3) ω, x (t 0) ω⟫_ℝ from funext fun ω ↦ by
            simp only [T, ← h01, real_inner_self_eq_norm_sq]]
        exact (integral_T4_adj h k h02 h03 h23).trans_le hadj_le
      · rw [show T t = fun ω ↦ ‖x (t 1) ω‖ ^ 2 * ⟪x (t 1) ω, x (t 3) ω⟫_ℝ *
            ⟪x (t 3) ω, x (t 0) ω⟫_ℝ * ⟪x (t 0) ω, x (t 1) ω⟫_ℝ from funext fun ω ↦ by
            simp only [T, ← h12, real_inner_self_eq_norm_sq]; ring]
        exact (integral_T4_adj h k h13 h10 h03.symm).trans_le hadj_le
      · rw [show T t = fun ω ↦ ‖x (t 2) ω‖ ^ 2 * ⟪x (t 2) ω, x (t 0) ω⟫_ℝ *
            ⟪x (t 0) ω, x (t 1) ω⟫_ℝ * ⟪x (t 1) ω, x (t 2) ω⟫_ℝ from funext fun ω ↦ by
            simp only [T, ← h23, real_inner_self_eq_norm_sq]; ring]
        exact (integral_T4_adj h k h20 h21 h01).trans_le hadj_le
      · rw [show T t = fun ω ↦ ‖x (t 0) ω‖ ^ 2 * ⟪x (t 0) ω, x (t 1) ω⟫_ℝ *
            ⟪x (t 1) ω, x (t 2) ω⟫_ℝ * ⟪x (t 2) ω, x (t 0) ω⟫_ℝ from funext fun ω ↦ by
            simp only [T, h30, real_inner_self_eq_norm_sq]; ring]
        exact (integral_T4_adj h k h01 h02 h12).trans_le hadj_le
      · rw [show T t = fun ω ↦ ⟪x (t 0) ω, x (t 1) ω⟫_ℝ ^ 2 * ⟪x (t 0) ω, x (t 3) ω⟫_ℝ ^ 2 from
            funext fun ω ↦ by
              simp only [T, ← h02, real_inner_comm (x (t 1) ω), real_inner_comm (x (t 3) ω)]; ring]
        exact (integral_T4_alt h k h01 h03 h13).trans_le halt_le
      · rw [show T t = fun ω ↦ ⟪x (t 1) ω, x (t 0) ω⟫_ℝ ^ 2 * ⟪x (t 1) ω, x (t 2) ω⟫_ℝ ^ 2 from
            funext fun ω ↦ by
              simp only [T, ← h13, real_inner_comm (x (t 0) ω), real_inner_comm (x (t 2) ω)]; ring]
        exact (integral_T4_alt h k h10 h12 h02).trans_le halt_le
    let f3 : Fin 6 × Fin (n k) × Fin (n k) × Fin (n k) → Fin 4 → Fin (n k) := fun p ↦
      match p.1 with
      | 0 => ![p.2.1, p.2.1, p.2.2.1, p.2.2.2] | 1 => ![p.2.2.1, p.2.1, p.2.1, p.2.2.2]
      | 2 => ![p.2.2.1, p.2.2.2, p.2.1, p.2.1] | 3 => ![p.2.1, p.2.2.1, p.2.2.2, p.2.1]
      | 4 => ![p.2.1, p.2.2.1, p.2.1, p.2.2.2] | 5 => ![p.2.2.1, p.2.1, p.2.2.2, p.2.1]
    have hs3_sub : s₃ ⊆ Finset.univ.image f3 := fun t ht ↦ by
      have hc3 : ({t 0, t 1, t 2, t 3} : Finset (Fin (n k))).card = 3 :=
        (hcard_img t).symm ▸ (Finset.mem_filter.mp ht).2
      refine Finset.mem_image.mpr ?_
      rcases card_insert_four_eq_three hc3 with
        ⟨h01, _⟩ | ⟨h12, _⟩ | ⟨h23, _⟩ | ⟨h30, _⟩ | ⟨h02, _⟩ | ⟨h13, _⟩
      · exact ⟨(0, t 0, t 2, t 3), Finset.mem_univ _, by ext i; fin_cases i <;> simp [f3, h01.symm]⟩
      · exact ⟨(1, t 1, t 0, t 3), Finset.mem_univ _, by ext i; fin_cases i <;> simp [f3, h12.symm]⟩
      · exact ⟨(2, t 2, t 0, t 1), Finset.mem_univ _, by ext i; fin_cases i <;> simp [f3, h23.symm]⟩
      · exact ⟨(3, t 0, t 1, t 2), Finset.mem_univ _, by ext i; fin_cases i <;> simp [f3, h30]⟩
      · exact ⟨(4, t 0, t 1, t 3), Finset.mem_univ _, by ext i; fin_cases i <;> simp [f3, h02.symm]⟩
      · exact ⟨(5, t 1, t 0, t 2), Finset.mem_univ _, by ext i; fin_cases i <;> simp [f3, h13.symm]⟩
    have hs3_card : (s₃.card : ℝ) ≤ 6 * (n k : ℝ) ^ 3 := by
      exact_mod_cast (Finset.card_le_card hs3_sub).trans (Finset.card_image_le.trans_eq (by
        simp [Fintype.card_prod, Fintype.card_fin, pow_three]))
    have hr2_nn : 0 ≤ r₂ := ellipticalRatio_nonneg _ _ _ _
    exact (Finset.sum_le_sum hterm_le).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hs3_card (by positivity)).trans_eq (by ring))
  have hs12_le : ∑ t ∈ s₁₂, ∫ ω, T t ω ∂P k ≤
      7 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 * C₄ *
        (n k : ℝ) ^ 2 * nu (S k) 1 ^ 4 := by
    let f2 : Fin 7 × Fin (n k) × Fin (n k) → Fin 4 → Fin (n k) := fun p ↦
      match p.1 with
      | 0 => ![p.2.1, p.2.1, p.2.2, p.2.2] | 1 => ![p.2.1, p.2.2, p.2.1, p.2.2]
      | 2 => ![p.2.1, p.2.2, p.2.2, p.2.1] | 3 => ![p.2.1, p.2.1, p.2.1, p.2.2]
      | 4 => ![p.2.1, p.2.1, p.2.2, p.2.1] | 5 => ![p.2.1, p.2.2, p.2.1, p.2.1]
      | 6 => ![p.2.2, p.2.1, p.2.1, p.2.1]
    have hs12_sub : s₁₂ ⊆ Finset.univ.image f2 := fun t ht ↦ by
      have hc2 : ({t 0, t 1, t 2, t 3} : Finset (Fin (n k))).card ≤ 2 :=
        (hcard_img t).symm ▸ (Finset.mem_filter.mp ht).2
      refine Finset.mem_image.mpr ?_
      rcases card_insert_four_le_two hc2 with
        ⟨h01, h23⟩ | ⟨h02, h13⟩ | ⟨h03, h12⟩ | ⟨h01, h02⟩ |
        ⟨h01, h03⟩ | ⟨h02, h03⟩ | ⟨h12, h13⟩
      · exact ⟨(0, t 0, t 2), Finset.mem_univ _,
          by ext i; fin_cases i <;> simp [f2, h01.symm, h23.symm]⟩
      · exact ⟨(1, t 0, t 1), Finset.mem_univ _,
          by ext i; fin_cases i <;> simp [f2, h02.symm, h13.symm]⟩
      · exact ⟨(2, t 0, t 1), Finset.mem_univ _,
          by ext i; fin_cases i <;> simp [f2, h03.symm, h12.symm]⟩
      · exact ⟨(3, t 0, t 3), Finset.mem_univ _,
          by ext i; fin_cases i <;> simp [f2, h01.symm, h02.symm]⟩
      · exact ⟨(4, t 0, t 2), Finset.mem_univ _,
          by ext i; fin_cases i <;> simp [f2, h01.symm, h03.symm]⟩
      · exact ⟨(5, t 0, t 1), Finset.mem_univ _,
          by ext i; fin_cases i <;> simp [f2, h02.symm, h03.symm]⟩
      · exact ⟨(6, t 1, t 0), Finset.mem_univ _,
          by ext i; fin_cases i <;> simp [f2, h12.symm, h13.symm]⟩
    have hs12_card : (s₁₂.card : ℝ) ≤ 7 * (n k : ℝ) ^ 2 := by
      exact_mod_cast (Finset.card_le_card hs12_sub).trans (Finset.card_image_le.trans_eq (by
        simp [Fintype.card_prod, Fintype.card_fin, sq]))
    have hterm_le (t : Fin 4 → Fin (n k)) : ∫ ω, T t ω ∂P k ≤
        ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 * C₄ * nu (S k) 1 ^ 4 := by
      have h3 := hg4_le (h.sigma_posSemidef k); rw [← nu_one] at h3
      exact (((le_abs_self _).trans abs_integral_le_integral_abs).trans
        (integral_T4_abs_le h k t).2).trans ((mul_le_mul_of_nonneg_left h3
          (ellipticalRatio_nonneg _ _ _ _)).trans_eq (by ring))
    have hr4_nn := ellipticalRatio_nonneg (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4
    exact (Finset.sum_le_sum fun t _ ↦ hterm_le t).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hs12_card (by positivity)).trans_eq (by ring))
  calc (n k : ℝ)⁻¹ ^ 4 * ∑ t : Fin 4 → Fin (n k), ∫ ω, T t ω ∂P k
      = (n k : ℝ)⁻¹ ^ 4 * ((∑ t ∈ s₄, ∫ ω, T t ω ∂P k) + (∑ t ∈ s₃, ∫ ω, T t ω ∂P k) +
          ∑ t ∈ s₁₂, ∫ ω, T t ω ∂P k) := by rw [huniv_split]
    _ ≤ (n k : ℝ)⁻¹ ^ 4 * ((n k : ℝ) ^ 4 * nu (S k) 4 +
          18 * r₂ * √(p k : ℝ) * (n k : ℝ) ^ 3 * nu (S k) 2 ^ 2 +
          7 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 * C₄ *
            (n k : ℝ) ^ 2 * nu (S k) 1 ^ 4) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add hs4_le hs3_le) hs12_le) (by positivity)
    _ = nu (S k) 4 + 18 * r₂ * (√(p k : ℝ) / (n k : ℝ)) * nu (S k) 2 ^ 2 +
          7 * ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4 * C₄ *
            ((n k : ℝ) ^ 2)⁻¹ * nu (S k) 1 ^ 4 := by dsimp only [r₂]; field_simp [hn_pos.ne']

private lemma integral_trace_sq_mul_sampleCovFull_sq_ge (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) :
    Integrable (fun ω ↦ (S k ^ 2 * sampleCovFull (sampleArr S u ξ k ω) ^ 2).trace) (P k) ∧
      ((n k : ℝ) - 1) / (n k : ℝ) * nu (S k) 4 ≤
        ∫ ω, (S k ^ 2 * sampleCovFull (sampleArr S u ξ k ω) ^ 2).trace ∂P k := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
  let x := obsVec S u ξ k
  let Q : Fin (n k) → Fin (n k) → Ω k → ℝ := fun i₁ i₂ ω ↦
    ⟪x i₁ ω, x i₂ ω⟫_ℝ * ⟪x i₂ ω, (S k ^ 2).toEuclideanLin (x i₁ ω)⟫_ℝ
  have hS2_psd : (S k ^ 2).PosSemidef := (h.sigma_posSemidef k).pow 2
  let M_b : ℝ := ∑ l : Fin (p k), ∑ m : Fin (p k), |(S k ^ 2) l m|
  have hQ_int (i₁ i₂ : Fin (n k)) : Integrable (Q i₁ i₂) (P k) := by
    have hdom : Integrable (fun ω ↦ M_b * (‖x i₁ ω‖ ^ 4 + ‖x i₂ ω‖ ^ 4) / 2) (P k) :=
      (((integrable_norm_pow_obsVec_pos h k i₁ (m := 4) (by decide) (by decide)).add
        (integrable_norm_pow_obsVec_pos h k i₂ (m := 4) (by decide) (by decide))).const_mul
          M_b).div_const 2
    have hmeas : AEStronglyMeasurable (Q i₁ i₂) (P k) :=
      ((continuous_fst.inner continuous_snd).measurable.comp_aemeasurable
        ((h.aemeasurable_obsVec k i₁).prodMk (h.aemeasurable_obsVec k i₂))).aestronglyMeasurable.mul
      (((continuous_fst.inner ((S k ^ 2).toEuclideanLin.continuous_of_finiteDimensional.comp
        continuous_snd)).measurable.comp_aemeasurable
        ((h.aemeasurable_obsVec k i₂).prodMk (h.aemeasurable_obsVec k i₁))).aestronglyMeasurable)
    refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h2 : |⟪x i₂ ω, (S k ^ 2).toEuclideanLin (x i₁ ω)⟫_ℝ| ≤ M_b * (‖x i₂ ω‖ * ‖x i₁ ω‖) := by
      have hexp : ⟪x i₂ ω, (S k ^ 2).toEuclideanLin (x i₁ ω)⟫_ℝ =
          ∑ l : Fin (p k), ∑ m : Fin (p k), (S k ^ 2) l m * (x i₂ ω l * x i₁ ω m) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct]
        simp_rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp]
      calc |∑ l, ∑ m, (S k ^ 2) l m * (x i₂ ω l * x i₁ ω m)|
          ≤ ∑ l, ∑ m, |(S k ^ 2) l m * (x i₂ ω l * x i₁ ω m)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
              Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ l, ∑ m, |(S k ^ 2) l m| * (‖x i₂ ω‖ * ‖x i₁ ω‖) :=
            Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun m _ ↦ by
              rw [abs_mul, abs_mul]
              exact mul_le_mul_of_nonneg_left (mul_le_mul
                (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x i₂ ω) l)
                (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (x i₁ ω) m)
                (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
        _ = M_b * (‖x i₂ ω‖ * ‖x i₁ ω‖) := by simp only [M_b, Finset.sum_mul]
    have hmul : |⟪x i₁ ω, x i₂ ω⟫_ℝ| * |⟪x i₂ ω, (S k ^ 2).toEuclideanLin (x i₁ ω)⟫_ℝ| ≤
        M_b * (‖x i₁ ω‖ ^ 2 * ‖x i₂ ω‖ ^ 2) :=
      (mul_le_mul (abs_real_inner_le_norm _ _) h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hMb_nn : 0 ≤ M_b := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    exact hmul.trans (by nlinarith [sq_nonneg (‖x i₁ ω‖ ^ 2 - ‖x i₂ ω‖ ^ 2)])
  have heq : (fun ω ↦ (S k ^ 2 * sampleCovFull (sampleArr S u ξ k ω) ^ 2).trace) =
      fun ω ↦ (n k : ℝ)⁻¹ ^ 2 * ∑ i₁ : Fin (n k), ∑ i₂ : Fin (n k), Q i₁ i₂ ω := funext fun ω ↦ by
    rw [trace_sq_mul_sampleCovFull_sq_eq (S k ^ 2) (sampleArr S u ξ k ω)]
    simp_rw [sampleArr_apply]; rfl
  refine ⟨heq ▸ (MeasureTheory.integrable_finsetSum Finset.univ fun i₁ _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun i₂ _ ↦ hQ_int i₁ i₂).const_mul _, ?_⟩
  rw [heq, integral_const_mul, integral_sum₂ hQ_int]
  have hdiag (i : Fin (n k)) : 0 ≤ ∫ ω, Q i i ω ∂P k :=
    integral_nonneg fun ω ↦ mul_nonneg real_inner_self_nonneg
      (inner_toEuclideanLin_nonneg hS2_psd (x i ω))
  have hoff {i₁ i₂ : Fin (n k)} (hne : i₁ ≠ i₂) : ∫ ω, Q i₁ i₂ ω ∂P k = nu (S k) 4 := by
    have hexp (ω : Ω k) : Q i₁ i₂ ω = ∑ j : Fin (p k), ∑ l : Fin (p k), ∑ m : Fin (p k),
        (S k ^ 2) j l * ((x i₁ ω m * x i₁ ω l) * (x i₂ ω m * x i₂ ω j)) := by
      simp only [Q, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    have hint_t (j l m : Fin (p k)) : Integrable (fun ω ↦
        (S k ^ 2) j l * ((x i₁ ω m * x i₁ ω l) * (x i₂ ω m * x i₂ ω j))) (P k) :=
      ((((h.iIndepFun_obsVec k).indepFun hne).comp
        (φ := fun v : EuclideanSpace ℝ (Fin (p k)) ↦ v m * v l)
        (ψ := fun v : EuclideanSpace ℝ (Fin (p k)) ↦ v m * v j)
        (by fun_prop) (by fun_prop)).integrable_mul
        (integrable_obsVec_coord_mul h k i₁ m l)
        (integrable_obsVec_coord_mul h k i₂ m j)).const_mul _
    rw [integral_congr_ae (Eventually.of_forall hexp), integral_sum₃ hint_t]
    have hterm (j l m : Fin (p k)) :
        ∫ ω, (S k ^ 2) j l * ((x i₁ ω m * x i₁ ω l) * (x i₂ ω m * x i₂ ω j)) ∂P k =
          (S k ^ 2) j l * (S k m l * S k m j) := by
      let φ : EuclideanSpace ℝ (Fin (p k)) → ℝ := fun v ↦ v m * v l
      let ψ : EuclideanSpace ℝ (Fin (p k)) → ℝ := fun v ↦ v m * v j
      have hind_jl := ((h.iIndepFun_obsVec k).indepFun hne).comp (φ := φ) (ψ := ψ)
        (by dsimp only [φ]; fun_prop) (by dsimp only [ψ]; fun_prop)
      change ∫ ω, (S k ^ 2) j l * (φ (x i₁ ω) * ψ (x i₂ ω)) ∂P k = _
      rw [integral_const_mul,
        show (fun ω ↦ φ (x i₁ ω) * ψ (x i₂ ω)) = fun ω ↦ (φ ∘ x i₁) ω * (ψ ∘ x i₂) ω from rfl,
        hind_jl.integral_fun_mul_eq_mul_integral
          (integrable_obsVec_coord_mul h k i₁ m l).aestronglyMeasurable
          (integrable_obsVec_coord_mul h k i₂ m j).aestronglyMeasurable]
      change (S k ^ 2) j l * ((∫ ω, x i₁ ω m * x i₁ ω l ∂P k) *
        ∫ ω, x i₂ ω m * x i₂ ω j ∂P k) = _
      rw [integral_obsVec_coord_mul h k i₁ m l, integral_obsVec_coord_mul h k i₂ m j]
    simp_rw [hterm]
    rw [nu_def, show (4 : ℕ) = 2 + 1 + 1 by rfl, pow_add, pow_add, pow_one, Matrix.trace]
    have hS_symm := (h.sigma_posSemidef k).isHermitian.isSymm
    simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm.trans
      (Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by
        rw [hS_symm.apply m l]; ring)
  have hsplit : ∑ i₁ : Fin (n k), ∑ i₂ : Fin (n k), ∫ ω, Q i₁ i₂ ω ∂P k =
      (∑ q ∈ (Finset.univ : Finset (Fin (n k))).diag, ∫ ω, Q q.1 q.2 ω ∂P k) +
      ∑ q ∈ (Finset.univ : Finset (Fin (n k))).offDiag, ∫ ω, Q q.1 q.2 ω ∂P k := by
    rw [← Finset.sum_product', ← Finset.diag_union_offDiag,
      Finset.sum_union (Finset.disjoint_diag_offDiag _)]
  have hdiag_nn : 0 ≤ ∑ q ∈ (Finset.univ : Finset (Fin (n k))).diag, ∫ ω, Q q.1 q.2 ω ∂P k := by
    rw [Finset.sum_diag]; exact Finset.sum_nonneg fun i _ ↦ hdiag i
  have hoff_eq : ∑ q ∈ (Finset.univ : Finset (Fin (n k))).offDiag, ∫ ω, Q q.1 q.2 ω ∂P k =
      ((n k : ℝ) * ((n k : ℝ) - 1)) * nu (S k) 4 := by
    rw [Finset.sum_congr rfl fun q hq ↦ hoff (Finset.mem_offDiag.mp hq).2.2,
      Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub (Nat.le_mul_self (n k)), Nat.cast_mul]; ring
  rw [hsplit]
  calc ((n k : ℝ) - 1) / (n k : ℝ) * nu (S k) 4
      = (n k : ℝ)⁻¹ ^ 2 * (0 + ((n k : ℝ) * ((n k : ℝ) - 1)) * nu (S k) 4) := by
        field_simp [hn_pos.ne']; ring
    _ ≤ (n k : ℝ)⁻¹ ^ 2 *
          ((∑ q ∈ (Finset.univ : Finset (Fin (n k))).diag, ∫ ω, Q q.1 q.2 ω ∂P k) +
            ∑ q ∈ (Finset.univ : Finset (Fin (n k))).offDiag, ∫ ω, Q q.1 q.2 ω ∂P k) := by
        rw [hoff_eq]; exact mul_le_mul_of_nonneg_left (add_le_add hdiag_nn le_rfl) (sq_nonneg _)

/-- **Lemma C.6 (`lem:consistencyof4th`)**: fourth-order trace consistency
`(nu Σ̂ 4 - nu S 4) / (nu S 2 ^ 2 + nu S 1 ^ 4 / p) →_P 0`. -/
theorem tendstoInProbZero_sampleCovFull_nu_four_sub {n p : ℕ → ℕ} {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : ∀ k, Measure (Ω k)}
    {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
    {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
    {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}
    (h : IsEllipticalNullArray n p P S u ξ τ) :
    TendstoInProbZero P (fun k ω ↦
      (nu (sampleCovFull (sampleArr S u ξ k ω)) 4 - nu (S k) 4) /
        (nu (S k) 2 ^ 2 + nu (S k) 1 ^ 4 / (p k : ℝ))) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  obtain ⟨C₄, hC₄, hnu4_bdd⟩ := integral_nu_four_sampleCovFull_le h
  obtain ⟨_, _, c₂, hc₂, hp_ev⟩ := h.p_asymp_n
  let d (k : ℕ) : ℝ := nu (S k) 2 ^ 2 + nu (S k) 1 ^ 4 / (p k : ℝ)
  let r₂ (k : ℕ) : ℝ := ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2
  let r₄ (k : ℕ) : ℝ := ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4
  let err (k : ℕ) : ℝ := 18 * r₂ k * (√(p k : ℝ) / (n k : ℝ)) +
    7 * r₄ k * C₄ * ((p k : ℝ) / (n k : ℝ) ^ 2) + 2 / (n k : ℝ)
  have hd_pos (k : ℕ) : 0 < d k := by
    have h2 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).2.1
    have h1 := (nu_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k)).1
    have hp : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k); positivity
  have herr_lim : Tendsto err atTop (𝓝 0) := by
    have hinv_n : Tendsto (fun k ↦ ((n k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h.n_tendsto)
    have hp_sqrt_n : Tendsto (fun k ↦ √(p k : ℝ) / (n k : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ (by
        simpa [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := √c₂)).mul
          (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp
            (tendsto_natCast_atTop_atTop.comp h.n_tendsto))))
      filter_upwards [hp_ev] with k ⟨_, hpk⟩
      have hn : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
      calc √(p k : ℝ) / (n k : ℝ) ≤ √(c₂ * (n k : ℝ)) / (n k : ℝ) :=
            div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hpk) hn.le
        _ = (√c₂ * √(n k : ℝ)) / (√(n k : ℝ) * √(n k : ℝ)) := by
            rw [Real.sqrt_mul hc₂.le, Real.mul_self_sqrt hn.le]
        _ = √c₂ / √(n k : ℝ) := by field_simp [(Real.sqrt_pos.mpr hn).ne']
    have hp_n2 : Tendsto (fun k ↦ (p k : ℝ) / (n k : ℝ) ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ (by
        simpa using hinv_n.const_mul c₂)
      filter_upwards [hp_ev] with k ⟨_, hpk⟩
      have hn : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
      calc (p k : ℝ) / (n k : ℝ) ^ 2 ≤ (c₂ * (n k : ℝ)) / (n k : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hpk (sq_nonneg _)
        _ = c₂ * ((n k : ℝ))⁻¹ := by field_simp [hn.ne']
    have h1 := ((tendsto_ellipticalRatio_one h 2 (by decide)).const_mul 18).mul hp_sqrt_n
    have h2 := (((tendsto_ellipticalRatio_one h 4 (by decide)).const_mul 7).const_mul C₄).mul hp_n2
    have h3 : Tendsto (fun k ↦ 2 / (n k : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using hinv_n.const_mul 2
    have hlim := (h1.add h2).add h3; norm_num at hlim
    exact hlim.congr' (Eventually.of_forall fun k ↦ by dsimp only [err, r₂, r₄]; ring)
  let bound (k : ℕ) : ℝ := √(err k) * √(4 + 2 * err k)
  have hbound_lim : Tendsto bound atTop (𝓝 0) := by
    have h1 := (continuous_sqrt.tendsto 0).comp herr_lim
    have h2 := (continuous_sqrt.tendsto 4).comp (by simpa using herr_lim.const_mul 2 |>.const_add 4)
    simpa [bound] using h1.mul h2
  refine tendstoInProbZero_of_integral_abs_le bound hbound_lim (Eventually.of_forall fun k ↦ ?_)
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
  have hp_pos : (0 : ℝ) < p k := Nat.cast_pos.mpr (h.p_pos k)
  have hS_psd := h.sigma_posSemidef k
  have hcov_psd (ω : Ω k) := posSemidef_sampleCovFull (sampleArr S u ξ k ω)
  have hnu4_int := (hnu4_bdd k).1; have hnu4_le := (hnu4_bdd k).2
  have htr_int := (integral_trace_sq_mul_sampleCovFull_sq_ge h k).1
  have htr_ge := (integral_trace_sq_mul_sampleCovFull_sq_ge h k).2
  let f : Ω k → ℝ := fun ω ↦ matEntryL2Sq (sampleCovFull (sampleArr S u ξ k ω) ^ 2 - S k ^ 2) / d k
  let g : Ω k → ℝ := fun ω ↦ 2 * (nu (sampleCovFull (sampleArr S u ξ k ω)) 4 + nu (S k) 4) / d k
  have hf_eq (ω : Ω k) : f ω = (nu (sampleCovFull (sampleArr S u ξ k ω)) 4 -
      2 * (S k ^ 2 * sampleCovFull (sampleArr S u ξ k ω) ^ 2).trace + nu (S k) 4) / d k :=
    congrArg (· / d k) (matEntryL2Sq_sq_sub_sq
      (isSymm_sampleCovFull _) hS_psd.isHermitian.isSymm)
  have hf_int : Integrable f (P k) :=
    (show f = _ from funext hf_eq) ▸
      ((hnu4_int.sub (htr_int.const_mul 2)).add (integrable_const _)).div_const _
  have hg_int : Integrable g (P k) :=
    ((hnu4_int.add (integrable_const _)).const_mul 2).div_const _
  obtain ⟨hfg_int, hcs⟩ := integral_sqrt_mul_sqrt_le
    (fun ω ↦ div_nonneg (matEntryL2Sq_nonneg _) (hd_pos k).le)
    (fun ω ↦ div_nonneg (mul_nonneg zero_le_two (add_nonneg (nu_nonneg (hcov_psd ω) 4)
      (nu_nonneg hS_psd 4))) (hd_pos k).le)
    hf_int hg_int ((continuous_sqrt.comp_aestronglyMeasurable hf_int.aestronglyMeasurable).mul
      (continuous_sqrt.comp_aestronglyMeasurable hg_int.aestronglyMeasurable))
  have hpt (ω : Ω k) : |(nu (sampleCovFull (sampleArr S u ξ k ω)) 4 - nu (S k) 4) / d k| ≤
      √(f ω) * √(g ω) := by
    rw [abs_div, abs_of_pos (hd_pos k), ← Real.sqrt_mul (div_nonneg (matEntryL2Sq_nonneg _)
      (hd_pos k).le)]
    have hle := abs_nu_four_sub_le (hcov_psd ω) hS_psd
    rw [← Real.sqrt_mul (matEntryL2Sq_nonneg _)] at hle
    calc |nu (sampleCovFull (sampleArr S u ξ k ω)) 4 - nu (S k) 4| / d k
        ≤ √(matEntryL2Sq (sampleCovFull (sampleArr S u ξ k ω) ^ 2 - S k ^ 2) *
            (2 * (nu (sampleCovFull (sampleArr S u ξ k ω)) 4 + nu (S k) 4))) /
            √(d k ^ 2) := by
          rw [Real.sqrt_sq (hd_pos k).le]; exact div_le_div_of_nonneg_right hle (hd_pos k).le
      _ = √(f ω * g ω) := by
          rw [← Real.sqrt_div (mul_nonneg (matEntryL2Sq_nonneg _)
            (mul_nonneg zero_le_two (add_nonneg (nu_nonneg (hcov_psd ω) 4)
              (nu_nonneg hS_psd 4))))]
          congr 1; dsimp only [f, g]; ring
  have hint_Z : Integrable (fun ω ↦ (nu (sampleCovFull (sampleArr S u ξ k ω)) 4 - nu (S k) 4) /
      d k) (P k) := (hnu4_int.sub (integrable_const _)).div_const _
  have hA_le : (18 * r₂ k * (√(p k : ℝ) / (n k : ℝ)) * nu (S k) 2 ^ 2 +
      7 * r₄ k * C₄ * ((n k : ℝ) ^ 2)⁻¹ * nu (S k) 1 ^ 4) / d k ≤
      18 * r₂ k * (√(p k : ℝ) / (n k : ℝ)) + 7 * r₄ k * C₄ * ((p k : ℝ) / (n k : ℝ) ^ 2) := by
    have ht1 : (18 * r₂ k * (√(p k : ℝ) / (n k : ℝ)) * nu (S k) 2 ^ 2) / d k ≤
        18 * r₂ k * (√(p k : ℝ) / (n k : ℝ)) := by
      rw [show (18 * r₂ k * (√(p k : ℝ) / (n k : ℝ)) * nu (S k) 2 ^ 2) / d k =
        (18 * r₂ k * (√(p k : ℝ) / (n k : ℝ))) * (nu (S k) 2 ^ 2 / d k) by ring]
      exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num)
        (ellipticalRatio_nonneg _ _ _ _)) (by positivity))
        ((div_le_one (hd_pos k)).mpr (le_add_of_nonneg_right (by positivity)))
    have ht2 : (7 * r₄ k * C₄ * ((n k : ℝ) ^ 2)⁻¹ * nu (S k) 1 ^ 4) / d k ≤
        7 * r₄ k * C₄ * ((p k : ℝ) / (n k : ℝ) ^ 2) := by
      rw [show (7 * r₄ k * C₄ * ((n k : ℝ) ^ 2)⁻¹ * nu (S k) 1 ^ 4) / d k =
        (7 * r₄ k * C₄ * ((p k : ℝ) / (n k : ℝ) ^ 2)) * ((nu (S k) 1 ^ 4 / (p k : ℝ)) / d k) by
        field_simp [hp_pos.ne']]
      exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (ellipticalRatio_nonneg _ _ _ _)) hC₄.le) (by positivity))
        ((div_le_one (hd_pos k)).mpr (le_add_of_nonneg_left (sq_nonneg _)))
    rw [add_div]; linarith
  have hnu4_S_le : nu (S k) 4 ≤ d k :=
    (nu_four_le_nu_two_sq hS_psd).trans (le_add_of_nonneg_right (by positivity))
  have hIf_le : ∫ ω, f ω ∂P k ≤ err k := by
    have h_int_sub : Integrable (fun ω ↦ nu (sampleCovFull (sampleArr S u ξ k ω)) 4 -
        2 * (S k ^ 2 * sampleCovFull (sampleArr S u ξ k ω) ^ 2).trace) (P k) :=
      hnu4_int.sub (htr_int.const_mul 2)
    rw [show f = _ from funext hf_eq, integral_div]
    change (∫ ω, (nu (sampleCovFull (sampleArr S u ξ k ω)) 4 -
        2 * (S k ^ 2 * sampleCovFull (sampleArr S u ξ k ω) ^ 2).trace) + nu (S k) 4 ∂P k) /
        d k ≤ err k
    rw [integral_add h_int_sub (integrable_const _), integral_sub hnu4_int (htr_int.const_mul 2),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    have h2tr := mul_le_mul_of_nonneg_left htr_ge zero_le_two
    have hmul_eq : 2 * (((n k : ℝ) - 1) / (n k : ℝ) * nu (S k) 4) =
        2 * nu (S k) 4 - (2 / (n k : ℝ)) * nu (S k) 4 := by field_simp [hn_pos.ne']
    have hnum_le : (∫ ω, nu (sampleCovFull (sampleArr S u ξ k ω)) 4 ∂P k) -
        2 * (∫ ω, (S k ^ 2 * sampleCovFull (sampleArr S u ξ k ω) ^ 2).trace ∂P k) + nu (S k) 4 ≤
        18 * r₂ k * (√(p k : ℝ) / (n k : ℝ)) * nu (S k) 2 ^ 2 +
          7 * r₄ k * C₄ * ((n k : ℝ) ^ 2)⁻¹ * nu (S k) 1 ^ 4 + (2 / (n k : ℝ)) * nu (S k) 4 := by
      linarith
    have h2n_le : (2 / (n k : ℝ)) * (nu (S k) 4 / d k) ≤ 2 / (n k : ℝ) :=
      mul_le_of_le_one_right (by positivity) ((div_le_one (hd_pos k)).mpr hnu4_S_le)
    calc ((∫ ω, nu (sampleCovFull (sampleArr S u ξ k ω)) 4 ∂P k) -
          2 * (∫ ω, (S k ^ 2 * sampleCovFull (sampleArr S u ξ k ω) ^ 2).trace ∂P k) +
            nu (S k) 4) / d k
        ≤ (18 * r₂ k * (√(p k : ℝ) / (n k : ℝ)) * nu (S k) 2 ^ 2 +
            7 * r₄ k * C₄ * ((n k : ℝ) ^ 2)⁻¹ * nu (S k) 1 ^ 4) / d k +
            (2 / (n k : ℝ)) * (nu (S k) 4 / d k) := by
          calc _ ≤ (18 * r₂ k * (√(p k : ℝ) / (n k : ℝ)) * nu (S k) 2 ^ 2 +
                7 * r₄ k * C₄ * ((n k : ℝ) ^ 2)⁻¹ * nu (S k) 1 ^ 4 +
                  (2 / (n k : ℝ)) * nu (S k) 4) / d k :=
                div_le_div_of_nonneg_right hnum_le (hd_pos k).le
            _ = _ := by rw [add_div, mul_div_assoc]
      _ ≤ err k := by dsimp only [err]; linarith
  have hIg_le : ∫ ω, g ω ∂P k ≤ 4 + 2 * err k := by
    dsimp only [g]
    rw [integral_div, integral_const_mul, integral_add hnu4_int (integrable_const _),
      integral_const, probReal_univ, one_smul]
    have hnum_le : 2 * ((∫ ω, nu (sampleCovFull (sampleArr S u ξ k ω)) 4 ∂P k) + nu (S k) 4) ≤
        4 * d k + 2 * (18 * r₂ k * (√(p k : ℝ) / (n k : ℝ)) * nu (S k) 2 ^ 2 +
          7 * r₄ k * C₄ * ((n k : ℝ) ^ 2)⁻¹ * nu (S k) 1 ^ 4) := by linarith
    calc 2 * ((∫ ω, nu (sampleCovFull (sampleArr S u ξ k ω)) 4 ∂P k) + nu (S k) 4) / d k
        ≤ (4 * d k + 2 * (18 * r₂ k * (√(p k : ℝ) / (n k : ℝ)) * nu (S k) 2 ^ 2 +
            7 * r₄ k * C₄ * ((n k : ℝ) ^ 2)⁻¹ * nu (S k) 1 ^ 4)) / d k :=
          div_le_div_of_nonneg_right hnum_le (hd_pos k).le
      _ = 4 + 2 * ((18 * r₂ k * (√(p k : ℝ) / (n k : ℝ)) * nu (S k) 2 ^ 2 +
            7 * r₄ k * C₄ * ((n k : ℝ) ^ 2)⁻¹ * nu (S k) 1 ^ 4) / d k) := by
          rw [add_div, mul_div_cancel_right₀ _ (hd_pos k).ne', mul_div_assoc]
      _ ≤ 4 + 2 * err k := by
          dsimp only [err] at hA_le ⊢; linarith [show 0 ≤ 2 / (n k : ℝ) by positivity]
  refine ⟨hint_Z, ?_⟩
  exact ((integral_mono hint_Z.abs hfg_int hpt).trans hcs).trans
    (mul_le_mul (Real.sqrt_le_sqrt hIf_le) (Real.sqrt_le_sqrt hIg_le)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

end NullFourthTraceLemmas
end ConsistencyOfFourth

end Papers.arxiv_2408_05514
