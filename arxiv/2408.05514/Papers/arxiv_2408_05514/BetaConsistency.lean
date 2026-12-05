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

public import Papers.arxiv_2408_05514.VarianceConsistency

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration

/-!
# Consistency of `hatBeta` and Its Denominator (`lem:consistencyofg4`, `lem:consistencyofalphak`)

Formalizes the consistency of the bias-corrected fourth Gaussian quadratic moment estimator
`hatBetaDen` (`lem:consistencyofg4`) and the vanishing of the bias-correction factor `hatBeta`
(`lem:consistencyofalphak`) under the elliptical null array, using standard Lean axioms.

## Main declarations

* `hatBetaDen`, `hatBetaDen_def`, `measurable_hatBetaDen`: denominator `g₄(Σ̂) + Δ(Σ̂)` of `β̂`.
* `tendstoInProb_hatBetaDen_div_gaussianQuadMoment_four`: ratio consistency
  `hatBetaDen / g₄(S_k) →_P 1` (`lem:consistencyofg4`).
* `tendstoInProbZero_hatBeta`: consistency `hatBeta →_P 0` (`lem:consistencyofalphak`).

## Source correspondence

Formalizes Lemmas C.4 and C.5 (`lem:consistencyofalphak`, `lem:consistencyofg4`) of
`JASA_resubmit.tex` (`arXiv:2408.05514`).

## Formalization Notes

None in this module.
-/

public section
noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace MatrixOrder NNReal Topology

namespace Papers.arxiv_2408_05514

/-! ### 1. Denominator of `hatBeta` and Shared Helpers -/

section BetaDenDef

/-- Denominator `g₄(Σ̂) + Δ(Σ̂)` of the bias-correction factor `β̂`. -/
def hatBetaDen {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  gaussianQuadMoment (sampleCovFull x) 4 - divOne 12 (n : ℝ) *
    (nu (sampleCovFull x) 1 ^ 4 + 2 * nu (sampleCovFull x) 1 ^ 2 * nu (sampleCovFull x) 2 -
      divOne (nu (sampleCovFull x) 1 ^ 4) (n : ℝ))

theorem hatBetaDen_def {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    hatBetaDen x = gaussianQuadMoment (sampleCovFull x) 4 - divOne 12 (n : ℝ) *
      (nu (sampleCovFull x) 1 ^ 4 + 2 * nu (sampleCovFull x) 1 ^ 2 * nu (sampleCovFull x) 2 -
        divOne (nu (sampleCovFull x) 1 ^ 4) (n : ℝ)) := by rfl

@[fun_prop] theorem measurable_hatBetaDen {n p : ℕ} :
    Measurable (hatBetaDen (n := n) (p := p)) := by
  change Measurable fun x ↦ hatBetaDen x; simp_rw [hatBetaDen_def]; fun_prop

end BetaDenDef

section PrivateHelpers

private lemma tendstoInProbZero_of_good_event {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    {P : ∀ k, Measure (Ω k)} [∀ k, IsFiniteMeasure (P k)] {Z W : ∀ k, Ω k → ℝ}
    {G : ∀ k, Set (Ω k)} (hGc : Tendsto (fun k ↦ (P k).real (G k)ᶜ) atTop (𝓝 0))
    (hW : TendstoInProbZero P W) (hle : ∀ᶠ k in atTop, ∀ ω ∈ G k, |Z k ω| ≤ |W k ω|) :
    TendstoInProbZero P Z := fun ε hε ↦ by
  classical
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hW ε hε).add hGc) (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [hle] with k hk
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le _ _)
  exact by_cases (fun hG : ω ∈ G k ↦ Or.inl (hω.trans (hk ω hG))) Or.inr

private lemma avg_pow_le {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (m : ℕ) :
    ((n : ℝ)⁻¹ * ∑ i : Fin n, a i) ^ m ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, a i ^ m := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hconv := (convexOn_pow m).map_sum_le (t := Finset.univ)
    (w := fun _ : Fin n ↦ (n : ℝ)⁻¹) (p := a)
    (fun _ _ ↦ inv_nonneg.mpr hn_pos.le)
    (by simp [hn_pos.ne'])
    (fun i _ ↦ ha i)
  simpa only [smul_eq_mul, ← Finset.mul_sum] using hconv

private lemma abs_pow_four_sub_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ 4 - b ^ 4| ≤ 2 * √((a - b) ^ 2) * √(2 * (a ^ 6 + b ^ 6)) := by
  have hfac : a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
  have hnonneg : 0 ≤ a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 := by positivity
  have hcub : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 2 * (a ^ 3 + b ^ 3) := by
    have : 0 ≤ (a - b) ^ 2 * (a + b) := by positivity
    nlinarith
  have hsq : (a ^ 3 + b ^ 3) ^ 2 ≤ 2 * (a ^ 6 + b ^ 6) := by
    nlinarith [sq_nonneg (a ^ 3 - b ^ 3)]
  have hroot : a ^ 3 + b ^ 3 ≤ √(2 * (a ^ 6 + b ^ 6)) := by
    calc a ^ 3 + b ^ 3 = √((a ^ 3 + b ^ 3) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ √(2 * (a ^ 6 + b ^ 6)) := Real.sqrt_le_sqrt hsq
  rw [hfac, abs_mul, abs_of_nonneg hnonneg, Real.sqrt_sq_eq_abs]
  calc |a - b| * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3)
      ≤ |a - b| * (2 * (a ^ 3 + b ^ 3)) := mul_le_mul_of_nonneg_left hcub (abs_nonneg _)
    _ ≤ |a - b| * (2 * √(2 * (a ^ 6 + b ^ 6))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hroot zero_le_two) (abs_nonneg _)
    _ = 2 * |a - b| * √(2 * (a ^ 6 + b ^ 6)) := by ring

private lemma inner_sampleCovFull_eq {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p))
    (z : EuclideanSpace ℝ (Fin p)) :
    ⟪z, (sampleCovFull x).toEuclideanLin z⟫_ℝ = (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪z, x i⟫_ℝ ^ 2 := by
  have hlhs : ⟪z, (sampleCovFull x).toEuclideanLin z⟫_ℝ =
      ∑ j : Fin p, ∑ l : Fin p, sampleCovFull x j l * (z l * z j) := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs]
  simp_rw [sampleCovFull_apply]
  have hcomm : (∑ j : Fin p, ∑ i : Fin n, ∑ l : Fin p, x i j * x i l * (z l * z j)) =
      ∑ i : Fin n, ∑ j : Fin p, ∑ l : Fin p, x i j * x i l * (z l * z j) := Finset.sum_comm
  calc ∑ j : Fin p, ∑ l : Fin p, (n : ℝ)⁻¹ * (∑ i : Fin n, x i j * x i l) * (z l * z j)
      = (n : ℝ)⁻¹ * ∑ j : Fin p, ∑ l : Fin p, ∑ i : Fin n, x i j * x i l * (z l * z j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [mul_assoc, Finset.sum_mul]
    _ = (n : ℝ)⁻¹ * ∑ j : Fin p, ∑ i : Fin n, ∑ l : Fin p, x i j * x i l * (z l * z j) := by
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ j : Fin p, ∑ l : Fin p, x i j * x i l * (z l * z j) := by
        rw [hcomm]
    _ = (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪z, x i⟫_ℝ ^ 2 := by
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [sq, PiLp.inner_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma trace_sampleCovFull_eq {n p : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin p)) :
    (sampleCovFull x).trace = (n : ℝ)⁻¹ * ∑ i : Fin n, ‖x i‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, sampleCovFull_apply, ← Finset.mul_sum]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]

private lemma integrable_avg_sub_mean_sq_and_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m) {X : Fin m → Ω → ℝ}
    (hind : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X ⟨0, hm⟩) P P)
    (hL2 : MemLp (X ⟨0, hm⟩) 2 P) :
    let μ₀ := ∫ ω, X ⟨0, hm⟩ ω ∂P
    Integrable (fun ω ↦ ((m : ℝ)⁻¹ * ∑ i : Fin m, X i ω - μ₀) ^ 2) P ∧
      ∫ ω, ((m : ℝ)⁻¹ * ∑ i : Fin m, X i ω - μ₀) ^ 2 ∂P ≤
        (m : ℝ)⁻¹ * ∫ ω, X ⟨0, hm⟩ ω ^ 2 ∂P := by
  intro μ₀
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let Y : Fin m → Ω → ℝ := fun i ω ↦ X i ω - μ₀
  have hX_L2 (i : Fin m) : MemLp (X i) 2 P := (hid i).symm.memLp_snd hL2
  have hY_L2 (i : Fin m) : MemLp (Y i) 2 P := (hX_L2 i).sub (memLp_const μ₀)
  have hY_int (i : Fin m) : Integrable (Y i) P := (hY_L2 i).integrable one_le_two
  have hY_mean (i : Fin m) : ∫ ω, Y i ω ∂P = 0 := by
    rw [integral_sub ((hX_L2 i).integrable one_le_two) (integrable_const μ₀),
      (hid i).integral_eq, integral_const, probReal_univ, one_smul, sub_self]
  have hY_ind : iIndepFun Y P := hind.comp (fun _ x ↦ x - μ₀) (fun _ ↦ by fun_prop)
  have hY_prod_int (i j : Fin m) : Integrable (fun ω ↦ Y i ω * Y j ω) P :=
    (hY_L2 i).integrable_mul (hY_L2 j)
  have hrewrite (ω : Ω) :
      ((m : ℝ)⁻¹ * ∑ i : Fin m, X i ω - μ₀) ^ 2 =
        (m : ℝ)⁻¹ ^ 2 * ∑ i : Fin m, ∑ j : Fin m, Y i ω * Y j ω := by
    have hsum : (m : ℝ)⁻¹ * ∑ i : Fin m, X i ω - μ₀ = (m : ℝ)⁻¹ * ∑ i : Fin m, Y i ω := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub]
      field_simp [hm_pos.ne']
    rw [hsum, mul_pow, sq (∑ i : Fin m, Y i ω), Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  have hint : Integrable (fun ω ↦ ((m : ℝ)⁻¹ * ∑ i : Fin m, X i ω - μ₀) ^ 2) P := by
    simp_rw [hrewrite]
    exact (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hY_prod_int i j).const_mul _
  refine ⟨hint, ?_⟩
  simp_rw [hrewrite]
  rw [integral_const_mul, MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hY_prod_int i j]
  have hinner (i : Fin m) :
      ∫ ω, ∑ j : Fin m, Y i ω * Y j ω ∂P = ∫ ω, Y ⟨0, hm⟩ ω ^ 2 ∂P := by
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hY_prod_int i j,
      Finset.sum_eq_single i]
    · simp_rw [← sq]
      exact ((hid i).comp (u := fun x ↦ (x - μ₀) ^ 2) (by fun_prop)).integral_eq
    · intro j _ hji
      rw [(hY_ind.indepFun hji.symm).integral_fun_mul_eq_mul_integral
        (hY_int i).aestronglyMeasurable (hY_int j).aestronglyMeasurable, hY_mean i, zero_mul]
    · simp
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hY0_le : ∫ ω, Y ⟨0, hm⟩ ω ^ 2 ∂P ≤ ∫ ω, X ⟨0, hm⟩ ω ^ 2 ∂P := by
    have hX0_sq : Integrable (fun ω ↦ X ⟨0, hm⟩ ω ^ 2) P := (hL2.integrable_sq)
    have hX0_int : Integrable (X ⟨0, hm⟩) P := hL2.integrable one_le_two
    have h2X0 : Integrable (fun ω ↦ 2 * μ₀ * X ⟨0, hm⟩ ω) P := hX0_int.const_mul (2 * μ₀)
    have hsub : Integrable (fun ω ↦ X ⟨0, hm⟩ ω ^ 2 - 2 * μ₀ * X ⟨0, hm⟩ ω) P := hX0_sq.sub h2X0
    have hexp : ∫ ω, Y ⟨0, hm⟩ ω ^ 2 ∂P = (∫ ω, X ⟨0, hm⟩ ω ^ 2 ∂P) - μ₀ ^ 2 := by
      have h1 : (fun ω ↦ Y ⟨0, hm⟩ ω ^ 2) =
          fun ω ↦ (X ⟨0, hm⟩ ω ^ 2 - 2 * μ₀ * X ⟨0, hm⟩ ω) + μ₀ ^ 2 := funext fun ω ↦ by
        dsimp only [Y]; ring
      rw [h1, integral_add hsub (integrable_const _),
        integral_sub hX0_sq h2X0, integral_const_mul, integral_const, probReal_univ, one_smul]
      dsimp only [μ₀]; ring
    linarith [sq_nonneg μ₀]
  calc (m : ℝ)⁻¹ ^ 2 * ((m : ℝ) * ∫ ω, Y ⟨0, hm⟩ ω ^ 2 ∂P)
      = (m : ℝ)⁻¹ * ∫ ω, Y ⟨0, hm⟩ ω ^ 2 ∂P := by field_simp [hm_pos.ne']
    _ ≤ (m : ℝ)⁻¹ * ∫ ω, X ⟨0, hm⟩ ω ^ 2 ∂P :=
        mul_le_mul_of_nonneg_left hY0_le (inv_nonneg.mpr hm_pos.le)

end PrivateHelpers

/-! ### 2. Consistency of `hatBetaDen / g₄(S_k)` (`lem:consistencyofg4`) -/

section BetaDenConsistency

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

private lemma tendstoInProbZero_hatBetaDelta_div (h : IsEllipticalNullArray n p P S u ξ τ) :
    TendstoInProbZero P (fun k ω ↦
      (divOne 12 (n k : ℝ) * (nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 4 +
        2 * nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2 *
          nu (sampleCovFull (sampleArr S u ξ k ω)) 2 -
        divOne (nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 4) (n k : ℝ))) /
      gaussianQuadMoment (S k) 4) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  have hb1 : BoundedInProb P
      (fun k ω ↦ nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2 / nu (S k) 1 ^ 2) :=
    boundedInProb_add_one (tendstoInProb_sampleCovFull_nu_one_sq_div h)
  have hb2 : BoundedInProb P (fun k ω ↦
      (nu (sampleCovFull (sampleArr S u ξ k ω)) 2 -
        divOne (nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2) (n k : ℝ)) / nu (S k) 2) :=
    boundedInProb_add_one (tendstoInProb_sampleCovFull_corr_nu_two_div h)
  have h12 : TendstoInProbZero P (fun k (_ : Ω k) ↦ (12 : ℝ) / (n k : ℝ)) :=
    tendstoInProbZero_of_tendsto_zero (by
      simpa [div_eq_mul_inv, mul_zero] using
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h.n_tendsto)).const_mul
          (12 : ℝ))
  have hdom : BoundedInProb P (fun k ω ↦
      2 * (nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2 / nu (S k) 1 ^ 2) ^ 2 +
      2 * |nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2 / nu (S k) 1 ^ 2| *
        |(nu (sampleCovFull (sampleArr S u ξ k ω)) 2 -
          divOne (nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2) (n k : ℝ)) / nu (S k) 2|) := by
    have hb1_abs : BoundedInProb P
        (fun k ω ↦ |nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2 / nu (S k) 1 ^ 2|) := by
      intro ε hε; obtain ⟨M, hM, hev⟩ := hb1 ε hε
      exact ⟨M, hM, hev.mono fun k hk ↦ by simpa only [abs_abs] using hk⟩
    have hb2_abs : BoundedInProb P (fun k ω ↦
        |(nu (sampleCovFull (sampleArr S u ξ k ω)) 2 -
          divOne (nu (sampleCovFull (sampleArr S u ξ k ω)) 1 ^ 2) (n k : ℝ)) / nu (S k) 2|) := by
      intro ε hε; obtain ⟨M, hM, hev⟩ := hb2 ε hε
      exact ⟨M, hM, hev.mono fun k hk ↦ by simpa only [abs_abs] using hk⟩
    have hc2 : BoundedInProb P (fun _ (_ : Ω _) ↦ (2 : ℝ)) :=
      boundedInProb_of_eventually_abs_le (by norm_num : (0 : ℝ) < 2)
        (Eventually.of_forall fun _ ↦ by norm_num)
    have ht1 := hc2.mul (by simpa only [← sq] using hb1.mul hb1)
    have ht2 := (hc2.mul hb1_abs).mul hb2_abs
    exact ht1.add ht2
  refine (h12.mul_boundedInProb hdom).mono_const_mul_le one_pos (Eventually.of_forall fun k ω ↦ ?_)
  rw [one_mul]
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
  have hn_ge1 : (1 : ℝ) ≤ n k := Nat.one_le_cast.mpr (h.n_pos k)
  have hS_psd := h.sigma_posSemidef k
  have hnu1_pos : 0 < nu (S k) 1 :=
    (nu_pos_of_diag_pos (h.p_pos k) hS_psd (h.sigma_diag_pos k)).1
  have hnu2_pos : 0 < nu (S k) 2 :=
    (nu_pos_of_diag_pos (h.p_pos k) hS_psd (h.sigma_diag_pos k)).2.1
  have hg4_ge : nu (S k) 1 ^ 4 ≤ gaussianQuadMoment (S k) 4 := by
    rw [nu_one]; exact trace_pow_le_gaussianQuadMoment hS_psd 4
  have hg4_pos : 0 < gaussianQuadMoment (S k) 4 := lt_of_lt_of_le (by positivity) hg4_ge
  have hnu2_le : nu (S k) 2 ≤ nu (S k) 1 ^ 2 := nu_two_le_nu_one_sq hS_psd
  set a := nu (sampleCovFull (sampleArr S u ξ k ω)) 1
  set b := nu (sampleCovFull (sampleArr S u ξ k ω)) 2
  have hdiv12 : divOne 12 (n k : ℝ) = 12 / (n k : ℝ) := divOne_of_ne_zero hn_pos.ne'
  have hdiv_a4 : divOne (a ^ 4) (n k : ℝ) = a ^ 4 / (n k : ℝ) := divOne_of_ne_zero hn_pos.ne'
  have hdiv_a2 : divOne (a ^ 2) (n k : ℝ) = a ^ 2 / (n k : ℝ) := divOne_of_ne_zero hn_pos.ne'
  have halg : a ^ 4 + 2 * a ^ 2 * b - a ^ 4 / (n k : ℝ) =
      (1 + 1 / (n k : ℝ)) * a ^ 4 + 2 * a ^ 2 * (b - a ^ 2 / (n k : ℝ)) := by ring
  rw [hdiv12, hdiv_a4, hdiv_a2, halg, mul_div_assoc, abs_mul, abs_of_pos (by positivity :
    0 < 12 / (n k : ℝ)), abs_mul, abs_of_pos (by positivity : 0 < 12 / (n k : ℝ))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hratio1 : nu (S k) 1 ^ 4 / gaussianQuadMoment (S k) 4 ≤ 1 :=
    (div_le_one hg4_pos).mpr hg4_ge
  have hratio2 : nu (S k) 1 ^ 2 * nu (S k) 2 / gaussianQuadMoment (S k) 4 ≤ 1 :=
    (div_le_one hg4_pos).mpr (by
      calc nu (S k) 1 ^ 2 * nu (S k) 2 ≤ nu (S k) 1 ^ 2 * nu (S k) 1 ^ 2 :=
            mul_le_mul_of_nonneg_left hnu2_le (sq_nonneg _)
        _ = nu (S k) 1 ^ 4 := by ring
        _ ≤ gaussianQuadMoment (S k) 4 := hg4_ge)
  have hcoeff : 1 + 1 / (n k : ℝ) ≤ 2 := by
    have : 1 / (n k : ℝ) ≤ 1 := (div_le_one hn_pos).mpr hn_ge1
    linarith
  have hpart1 : |((1 + 1 / (n k : ℝ)) * a ^ 4) / gaussianQuadMoment (S k) 4| ≤
      2 * (a ^ 2 / nu (S k) 1 ^ 2) ^ 2 := by
    have heq : ((1 + 1 / (n k : ℝ)) * a ^ 4) / gaussianQuadMoment (S k) 4 =
        (1 + 1 / (n k : ℝ)) * (nu (S k) 1 ^ 4 / gaussianQuadMoment (S k) 4) *
          (a ^ 2 / nu (S k) 1 ^ 2) ^ 2 := by field_simp [hnu1_pos.ne', hg4_pos.ne']
    rw [heq, abs_of_nonneg (by positivity)]
    have hprod : (1 + 1 / (n k : ℝ)) * (nu (S k) 1 ^ 4 / gaussianQuadMoment (S k) 4) ≤ 2 := by
      calc (1 + 1 / (n k : ℝ)) * (nu (S k) 1 ^ 4 / gaussianQuadMoment (S k) 4)
          ≤ (1 + 1 / (n k : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hratio1 (by positivity)
        _ ≤ 2 := by linarith
    exact mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
  have hpart2 : |(2 * a ^ 2 * (b - a ^ 2 / (n k : ℝ))) / gaussianQuadMoment (S k) 4| ≤
      2 * |a ^ 2 / nu (S k) 1 ^ 2| * |(b - a ^ 2 / (n k : ℝ)) / nu (S k) 2| := by
    have heq : (2 * a ^ 2 * (b - a ^ 2 / (n k : ℝ))) / gaussianQuadMoment (S k) 4 =
        (nu (S k) 1 ^ 2 * nu (S k) 2 / gaussianQuadMoment (S k) 4) *
          (2 * (a ^ 2 / nu (S k) 1 ^ 2) * ((b - a ^ 2 / (n k : ℝ)) / nu (S k) 2)) := by
      field_simp [hnu1_pos.ne', hnu2_pos.ne', hg4_pos.ne']
    rw [heq, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity :
      0 ≤ nu (S k) 1 ^ 2 * nu (S k) 2 / gaussianQuadMoment (S k) 4), abs_of_pos zero_lt_two]
    calc (nu (S k) 1 ^ 2 * nu (S k) 2 / gaussianQuadMoment (S k) 4) *
          (2 * |a ^ 2 / nu (S k) 1 ^ 2| * |(b - a ^ 2 / (n k : ℝ)) / nu (S k) 2|)
        ≤ 1 * (2 * |a ^ 2 / nu (S k) 1 ^ 2| * |(b - a ^ 2 / (n k : ℝ)) / nu (S k) 2|) :=
          mul_le_mul_of_nonneg_right hratio2 (by positivity)
      _ = 2 * |a ^ 2 / nu (S k) 1 ^ 2| * |(b - a ^ 2 / (n k : ℝ)) / nu (S k) 2| := one_mul _
  have htri : |((1 + 1 / (n k : ℝ)) * a ^ 4 + 2 * a ^ 2 * (b - a ^ 2 / (n k : ℝ))) /
      gaussianQuadMoment (S k) 4| ≤
      |((1 + 1 / (n k : ℝ)) * a ^ 4) / gaussianQuadMoment (S k) 4| +
      |(2 * a ^ 2 * (b - a ^ 2 / (n k : ℝ))) / gaussianQuadMoment (S k) 4| := by
    rw [add_div]; exact abs_add_le _ _
  have hnn : 0 ≤ 2 * (a ^ 2 / nu (S k) 1 ^ 2) ^ 2 +
      2 * |a ^ 2 / nu (S k) 1 ^ 2| * |(b - a ^ 2 / (n k : ℝ)) / nu (S k) 2| := by positivity
  rw [abs_of_nonneg hnn]; linarith

private lemma integral_matEntryL2Sq_sampleCovFull_sub_le
    (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    Integrable (fun ω ↦ matEntryL2Sq (sampleCovFull (sampleArr S u ξ k ω) - S k)) (P k) ∧
      ∫ ω, matEntryL2Sq (sampleCovFull (sampleArr S u ξ k ω) - S k) ∂P k ≤
        (n k : ℝ)⁻¹ * ∫ ω, ‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 4 ∂P k := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  have hentry (j l : Fin (p k)) :
      Integrable (fun ω ↦ (sampleCovFull (sampleArr S u ξ k ω) j l - S k j l) ^ 2) (P k) ∧
        ∫ ω, (sampleCovFull (sampleArr S u ξ k ω) j l - S k j l) ^ 2 ∂P k ≤
          (n k : ℝ)⁻¹ * ∫ ω,
            (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω j * obsVec S u ξ k ⟨0, h.n_pos k⟩ ω l) ^ 2 ∂P k := by
    let X : Fin (n k) → Ω k → ℝ := fun i ω ↦ obsVec S u ξ k i ω j * obsVec S u ξ k i ω l
    have hmean : ∫ ω, X ⟨0, h.n_pos k⟩ ω ∂P k = S k j l :=
      integral_obsVec_coord_mul h k ⟨0, h.n_pos k⟩ j l
    have hind : iIndepFun X (P k) :=
      (h.iIndepFun_obsVec k).comp (fun _ v ↦ v j * v l) (fun _ ↦
        ((EuclideanSpace.proj j).continuous.mul (EuclideanSpace.proj l).continuous).measurable)
    have hid (i : Fin (n k)) : IdentDistrib (X i) (X ⟨0, h.n_pos k⟩) (P k) (P k) :=
      (h.identDistrib_obsVec k i).comp (((EuclideanSpace.proj j).continuous.mul
        (EuclideanSpace.proj l).continuous).measurable)
    have hL2 : MemLp (X ⟨0, h.n_pos k⟩) 2 (P k) := by
      have h4 := integrable_norm_pow_obsVec_pos h k ⟨0, h.n_pos k⟩ (by decide) (by decide : 4 ≤ 16)
      refine (memLp_two_iff_integrable_sq ((((EuclideanSpace.proj j).continuous.mul
        (EuclideanSpace.proj l).continuous).measurable.comp_aemeasurable
        (h.aemeasurable_obsVec k ⟨0, h.n_pos k⟩)).aestronglyMeasurable)).mpr ?_
      refine h4.mono' (((((EuclideanSpace.proj j).continuous.mul
        (EuclideanSpace.proj l).continuous).pow 2).measurable.comp_aemeasurable
        (h.aemeasurable_obsVec k ⟨0, h.n_pos k⟩)).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hjl : |obsVec S u ξ k ⟨0, h.n_pos k⟩ ω j * obsVec S u ξ k ⟨0, h.n_pos k⟩ ω l| ≤
          ‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2 := by
        rw [abs_mul, sq]
        have hj := PiLp.norm_apply_le (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω) j
        have hl := PiLp.norm_apply_le (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω) l
        rw [Real.norm_eq_abs] at hj hl
        exact mul_le_mul hj hl (abs_nonneg _) (norm_nonneg _)
      calc (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω j * obsVec S u ξ k ⟨0, h.n_pos k⟩ ω l) ^ 2
          = |obsVec S u ξ k ⟨0, h.n_pos k⟩ ω j * obsVec S u ξ k ⟨0, h.n_pos k⟩ ω l| ^ 2 :=
            (sq_abs _).symm
        _ ≤ (‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hjl 2
        _ = ‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 4 := by ring
    have hres := integrable_avg_sub_mean_sq_and_le (h.n_pos k) hind hid hL2
    simpa only [X, hmean, sampleCovFull_apply, sampleArr_apply] using hres
  have hmat_eq (ω : Ω k) : matEntryL2Sq (sampleCovFull (sampleArr S u ξ k ω) - S k) =
      ∑ j : Fin (p k), ∑ l : Fin (p k),
        (sampleCovFull (sampleArr S u ξ k ω) j l - S k j l) ^ 2 := by
    rw [matEntryL2Sq_def]; rfl
  have hint : Integrable (fun ω ↦ matEntryL2Sq (sampleCovFull (sampleArr S u ξ k ω) - S k)) (P k) :=
    by
    simp_rw [hmat_eq]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦ (hentry j l).1
  refine ⟨hint, ?_⟩
  simp_rw [hmat_eq]
  rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
    MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦ (hentry j l).1]
  have hcoord_int (j l : Fin (p k)) :
      Integrable (fun ω ↦
        (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω j * obsVec S u ξ k ⟨0, h.n_pos k⟩ ω l) ^ 2) (P k) := by
    refine (integrable_norm_pow_obsVec_pos h k ⟨0, h.n_pos k⟩ (by decide)
      (by decide : 4 ≤ 16)).mono'
      (((((EuclideanSpace.proj j).continuous.mul
        (EuclideanSpace.proj l).continuous).pow 2).measurable.comp_aemeasurable
        (h.aemeasurable_obsVec k ⟨0, h.n_pos k⟩)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hjl : |obsVec S u ξ k ⟨0, h.n_pos k⟩ ω j * obsVec S u ξ k ⟨0, h.n_pos k⟩ ω l| ≤
        ‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2 := by
      rw [abs_mul, sq]
      have hj := PiLp.norm_apply_le (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω) j
      have hl := PiLp.norm_apply_le (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω) l
      rw [Real.norm_eq_abs] at hj hl
      exact mul_le_mul hj hl (abs_nonneg _) (norm_nonneg _)
    calc (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω j * obsVec S u ξ k ⟨0, h.n_pos k⟩ ω l) ^ 2
        = |obsVec S u ξ k ⟨0, h.n_pos k⟩ ω j * obsVec S u ξ k ⟨0, h.n_pos k⟩ ω l| ^ 2 :=
          (sq_abs _).symm
      _ ≤ (‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hjl 2
      _ = ‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 4 := by ring
  calc ∑ j : Fin (p k), ∫ ω, ∑ l : Fin (p k),
          (sampleCovFull (sampleArr S u ξ k ω) j l - S k j l) ^ 2 ∂P k
      = ∑ j : Fin (p k), ∑ l : Fin (p k),
          ∫ ω, (sampleCovFull (sampleArr S u ξ k ω) j l - S k j l) ^ 2 ∂P k :=
        Finset.sum_congr rfl fun j _ ↦
          MeasureTheory.integral_finsetSum Finset.univ fun l _ ↦ (hentry j l).1
    _ ≤ ∑ j : Fin (p k), ∑ l : Fin (p k), (n k : ℝ)⁻¹ *
          ∫ ω, (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω j * obsVec S u ξ k ⟨0, h.n_pos k⟩ ω l) ^ 2 ∂P k :=
        Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun l _ ↦ (hentry j l).2
    _ = (n k : ℝ)⁻¹ * ∑ j : Fin (p k), ∑ l : Fin (p k),
          ∫ ω, (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω j * obsVec S u ξ k ⟨0, h.n_pos k⟩ ω l) ^ 2 ∂P k :=
        by simp_rw [← Finset.mul_sum]
    _ = (n k : ℝ)⁻¹ * ∫ ω, ∑ j : Fin (p k), ∑ l : Fin (p k),
          (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω j * obsVec S u ξ k ⟨0, h.n_pos k⟩ ω l) ^ 2 ∂P k := by
        congr 1
        rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
          MeasureTheory.integrable_finsetSum Finset.univ fun l _ ↦ hcoord_int j l]
        exact Finset.sum_congr rfl fun j _ ↦
          (MeasureTheory.integral_finsetSum Finset.univ fun l _ ↦ hcoord_int j l).symm
    _ = (n k : ℝ)⁻¹ * ∫ ω, ‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 4 ∂P k := by
        congr 1; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
        have hsq : ‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2 =
            ∑ j : Fin (p k), obsVec S u ξ k ⟨0, h.n_pos k⟩ ω j ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
        calc ∑ j : Fin (p k), ∑ l : Fin (p k),
              (obsVec S u ξ k ⟨0, h.n_pos k⟩ ω j * obsVec S u ξ k ⟨0, h.n_pos k⟩ ω l) ^ 2
            = (∑ j : Fin (p k), obsVec S u ξ k ⟨0, h.n_pos k⟩ ω j ^ 2) ^ 2 := by
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ ↦ by ring
          _ = ‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 4 := by rw [← hsq]; ring

private lemma integral_trace_sampleCovFull_sub_sq_le
    (h : IsEllipticalNullArray n p P S u ξ τ) (k : ℕ) :
    Integrable (fun ω ↦ ((sampleCovFull (sampleArr S u ξ k ω) - S k).trace) ^ 2) (P k) ∧
      ∫ ω, ((sampleCovFull (sampleArr S u ξ k ω) - S k).trace) ^ 2 ∂P k ≤
        (n k : ℝ)⁻¹ * ∫ ω, ‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 4 ∂P k := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let X : Fin (n k) → Ω k → ℝ := fun i ω ↦ ‖obsVec S u ξ k i ω‖ ^ 2
  have hmean : ∫ ω, X ⟨0, h.n_pos k⟩ ω ∂P k = (S k).trace := by
    have heq : (fun ω ↦ X ⟨0, h.n_pos k⟩ ω) =
        fun ω ↦ ∑ j : Fin (p k), obsVec S u ξ k ⟨0, h.n_pos k⟩ ω j ^ 2 := funext fun ω ↦ by
      dsimp only [X]; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [heq, MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
      integrable_obsVec_coord_even_pow h k ⟨0, h.n_pos k⟩ j le_rfl (by decide)]
    simp_rw [integral_obsVec_coord_sq h k ⟨0, h.n_pos k⟩, Matrix.trace, Matrix.diag_apply]
  have hind : iIndepFun X (P k) :=
    (h.iIndepFun_obsVec k).comp (fun _ v ↦ ‖v‖ ^ 2) (fun _ ↦ by fun_prop)
  have hid (i : Fin (n k)) : IdentDistrib (X i) (X ⟨0, h.n_pos k⟩) (P k) (P k) :=
    (h.identDistrib_obsVec k i).comp (u := fun v ↦ ‖v‖ ^ 2) (by fun_prop)
  have hL2 : MemLp (X ⟨0, h.n_pos k⟩) 2 (P k) := by
    refine (memLp_two_iff_integrable_sq (((continuous_norm.pow 2).measurable.comp_aemeasurable
      (h.aemeasurable_obsVec k ⟨0, h.n_pos k⟩)).aestronglyMeasurable)).mpr ?_
    change Integrable (fun ω ↦ (‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 2) ^ 2) (P k)
    simp_rw [← pow_mul]
    exact integrable_norm_pow_obsVec_pos h k ⟨0, h.n_pos k⟩ (by decide) (by decide : 4 ≤ 16)
  have hres := integrable_avg_sub_mean_sq_and_le (h.n_pos k) hind hid hL2
  have htr_eq (ω : Ω k) : (sampleCovFull (sampleArr S u ξ k ω) - S k).trace =
      (n k : ℝ)⁻¹ * ∑ i : Fin (n k), X i ω - (S k).trace := by
    rw [Matrix.trace_sub, trace_sampleCovFull_eq]; simp only [X, sampleArr_apply]
  simp_rw [htr_eq]
  simpa only [X, hmean, ← pow_mul] using hres

private lemma integrable_quadForm_sampleCovFull_prod (h : IsEllipticalNullArray n p P S u ξ τ)
    (k : ℕ) {m : ℕ} (hm1 : 1 ≤ m) (hm8 : m ≤ 8) :
    Integrable (fun q : Ω k × EuclideanSpace ℝ (Fin (p k)) ↦
      ⟪q.2, (sampleCovFull (sampleArr S u ξ k q.1)).toEuclideanLin q.2⟫_ℝ ^ m)
      ((P k).prod (stdGaussian (EuclideanSpace ℝ (Fin (p k))))) := by
  have : IsProbabilityMeasure (P k) := h.isProbabilityMeasure k
  let μ_z := stdGaussian (EuclideanSpace ℝ (Fin (p k)))
  have hmeas : AEStronglyMeasurable (fun q : Ω k × EuclideanSpace ℝ (Fin (p k)) ↦
      ⟪q.2, (sampleCovFull (sampleArr S u ξ k q.1)).toEuclideanLin q.2⟫_ℝ ^ m)
      ((P k).prod μ_z) := by
    simp_rw [inner_sampleCovFull_eq, sampleArr_apply]
    have hcoord (i : Fin (n k)) :
        AEMeasurable (fun q : Ω k × EuclideanSpace ℝ (Fin (p k)) ↦
          ⟪q.2, obsVec S u ξ k i q.1⟫_ℝ ^ 2) ((P k).prod μ_z) := by
      have hx : AEMeasurable (fun q : Ω k × EuclideanSpace ℝ (Fin (p k)) ↦
          obsVec S u ξ k i q.1) ((P k).prod μ_z) :=
        (h.aemeasurable_obsVec k i).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
      exact ((continuous_fst.inner continuous_snd).pow 2).measurable.comp_aemeasurable
        (measurable_snd.aemeasurable.prodMk hx)
    have hsum : AEMeasurable (fun q : Ω k × EuclideanSpace ℝ (Fin (p k)) ↦
        (n k : ℝ)⁻¹ * ∑ i : Fin (n k), ⟪q.2, obsVec S u ξ k i q.1⟫_ℝ ^ 2) ((P k).prod μ_z) :=
      (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hcoord i).const_mul _
    exact (hsum.pow_const m).aestronglyMeasurable
  have hdom_ω : Integrable (fun ω : Ω k ↦
      (n k : ℝ)⁻¹ * ∑ i : Fin (n k), ‖obsVec S u ξ k i ω‖ ^ (2 * m)) (P k) :=
    (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
      integrable_norm_pow_obsVec_pos h k i (by omega) (by omega)).const_mul _
  have hdom_z : Integrable (fun z : EuclideanSpace ℝ (Fin (p k)) ↦ ‖z‖ ^ (2 * m)) μ_z :=
    (IsGaussian.memLp_id μ_z (2 * m : ℕ) (ENNReal.natCast_ne_top _)).integrable_norm_pow (by omega)
  refine (hdom_ω.mul_prod hdom_z).mono' hmeas (Eventually.of_forall fun ⟨ω, z⟩ ↦ ?_)
  have hnn : 0 ≤ ⟪z, (sampleCovFull (sampleArr S u ξ k ω)).toEuclideanLin z⟫_ℝ :=
    inner_toEuclideanLin_nonneg (posSemidef_sampleCovFull _) z
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn m)]
  have hle1 : ⟪z, (sampleCovFull (sampleArr S u ξ k ω)).toEuclideanLin z⟫_ℝ ≤
      ((n k : ℝ)⁻¹ * ∑ i : Fin (n k), ‖obsVec S u ξ k i ω‖ ^ 2) * ‖z‖ ^ 2 := by
    rw [inner_sampleCovFull_eq, mul_comm _ (‖z‖ ^ 2), ← mul_assoc, mul_comm (‖z‖ ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq (Finset.mul_sum ..).symm)
      (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (n k)))
    rw [sampleArr_apply]
    calc ⟪z, obsVec S u ξ k i ω⟫_ℝ ^ 2 = |⟪z, obsVec S u ξ k i ω⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖z‖ * ‖obsVec S u ξ k i ω‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z _) 2
      _ = ‖z‖ ^ 2 * ‖obsVec S u ξ k i ω‖ ^ 2 := by ring
  calc ⟪z, (sampleCovFull (sampleArr S u ξ k ω)).toEuclideanLin z⟫_ℝ ^ m
      ≤ (((n k : ℝ)⁻¹ * ∑ i : Fin (n k), ‖obsVec S u ξ k i ω‖ ^ 2) * ‖z‖ ^ 2) ^ m :=
        pow_le_pow_left₀ hnn hle1 m
    _ = ((n k : ℝ)⁻¹ * ∑ i : Fin (n k), ‖obsVec S u ξ k i ω‖ ^ 2) ^ m * ‖z‖ ^ (2 * m) := by
        rw [mul_pow, ← pow_mul]
    _ ≤ ((n k : ℝ)⁻¹ * ∑ i : Fin (n k), (‖obsVec S u ξ k i ω‖ ^ 2) ^ m) * ‖z‖ ^ (2 * m) :=
        mul_le_mul_of_nonneg_right
          (avg_pow_le (h.n_pos k) _ (fun _ ↦ sq_nonneg _) m) (pow_nonneg (norm_nonneg z) _)
    _ = ((n k : ℝ)⁻¹ * ∑ i : Fin (n k), ‖obsVec S u ξ k i ω‖ ^ (2 * m)) * ‖z‖ ^ (2 * m) := by
        simp_rw [← pow_mul]

private lemma tendstoInProbZero_gaussianQuadMoment_four_sub_div
    (h : IsEllipticalNullArray n p P S u ξ τ) :
    TendstoInProbZero P (fun k ω ↦
      (gaussianQuadMoment (sampleCovFull (sampleArr S u ξ k ω)) 4 - gaussianQuadMoment (S k) 4) /
        gaussianQuadMoment (S k) 4) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  obtain ⟨C₆, hC₆, hbound₆⟩ := exists_bound_gaussianQuadMoment_of_posSemidef 6
  let r₂ (k : ℕ) : ℝ := ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 2
  let r₆ (k : ℕ) : ℝ := ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 6
  let bound (k : ℕ) : ℝ :=
    2 * √(9 * r₂ k / (n k : ℝ)) * √(2 * (C₆ ^ 2 * r₆ k + C₆))
  have hbound_lim : Tendsto bound atTop (𝓝 0) := by
    have hinv_n : Tendsto (fun k ↦ ((n k : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h.n_tendsto)
    have h1 : Tendsto (fun k ↦ 9 * r₂ k / (n k : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        ((tendsto_ellipticalRatio_one h 2 (by decide)).const_mul 9).mul hinv_n
    have h2 : Tendsto (fun k ↦ 2 * (C₆ ^ 2 * r₆ k + C₆)) atTop (𝓝 (2 * (C₆ ^ 2 + C₆))) := by
      simpa using (((tendsto_ellipticalRatio_one h 6 (by decide)).const_mul (C₆ ^ 2)).add
        tendsto_const_nhds).const_mul 2
    have hlim := ((continuous_sqrt.tendsto 0).comp h1 |>.const_mul 2).mul
      ((continuous_sqrt.tendsto _).comp h2)
    simpa [bound] using hlim
  refine tendstoInProbZero_of_integral_abs_le bound hbound_lim (Eventually.of_forall fun k ↦ ?_)
  let μ_z := stdGaussian (EuclideanSpace ℝ (Fin (p k)))
  let μ := (P k).prod μ_z
  have hS_psd := h.sigma_posSemidef k
  have htr_pos : 0 < (S k).trace := by
    rw [← nu_one]; exact (nu_pos_of_diag_pos (h.p_pos k) hS_psd (h.sigma_diag_pos k)).1
  have hg4_ge : (S k).trace ^ 4 ≤ gaussianQuadMoment (S k) 4 :=
    trace_pow_le_gaussianQuadMoment hS_psd 4
  have hg4_pos : 0 < gaussianQuadMoment (S k) 4 := lt_of_lt_of_le (by positivity) hg4_ge
  let A : Ω k × EuclideanSpace ℝ (Fin (p k)) → ℝ :=
    fun q ↦ ⟪q.2, (sampleCovFull (sampleArr S u ξ k q.1)).toEuclideanLin q.2⟫_ℝ
  let B : Ω k × EuclideanSpace ℝ (Fin (p k)) → ℝ :=
    fun q ↦ ⟪q.2, (S k).toEuclideanLin q.2⟫_ℝ
  have hA_nn (q) : 0 ≤ A q := inner_toEuclideanLin_nonneg (posSemidef_sampleCovFull _) q.2
  have hB_nn (q) : 0 ≤ B q := inner_toEuclideanLin_nonneg hS_psd q.2
  have hA2_int : Integrable (fun q ↦ A q ^ 2) μ :=
    integrable_quadForm_sampleCovFull_prod h k (by decide) (by decide)
  have hA4_int : Integrable (fun q ↦ A q ^ 4) μ :=
    integrable_quadForm_sampleCovFull_prod h k (by decide) (by decide)
  have hA6_int : Integrable (fun q ↦ A q ^ 6) μ :=
    integrable_quadForm_sampleCovFull_prod h k (by decide) (by decide)
  have hB_int (m : ℕ) : Integrable (fun q ↦ B q ^ m) μ := by
    simpa [B] using (integrable_const (1 : ℝ) (μ := P k)).mul_prod
      (integrable_inner_toEuclideanLin_pow_stdGaussian (S k) m)
  have hdiff4_int : Integrable (fun q ↦ |A q ^ 4 - B q ^ 4|) μ := by
    refine (hA4_int.add (hB_int 4)).mono' ((hA4_int.sub (hB_int 4)).norm.aestronglyMeasurable)
      (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_abs]
    calc |A q ^ 4 - B q ^ 4| ≤ |A q ^ 4| + |B q ^ 4| := abs_sub _ _
      _ = A q ^ 4 + B q ^ 4 := by
          rw [abs_of_nonneg (pow_nonneg (hA_nn q) 4), abs_of_nonneg (pow_nonneg (hB_nn q) 4)]
  have hpt_abs (ω : Ω k) :
      |gaussianQuadMoment (sampleCovFull (sampleArr S u ξ k ω)) 4 - gaussianQuadMoment (S k) 4| ≤
        ∫ z, |A (ω, z) ^ 4 - B (ω, z) ^ 4| ∂μ_z := by
    rw [gaussianQuadMoment_def, gaussianQuadMoment_def, ← integral_sub
      (integrable_inner_toEuclideanLin_pow_stdGaussian _ 4)
      (integrable_inner_toEuclideanLin_pow_stdGaussian _ 4)]
    exact abs_integral_le_integral_abs
  have hmeas_g4 : AEStronglyMeasurable (fun ω ↦
      (gaussianQuadMoment (sampleCovFull (sampleArr S u ξ k ω)) 4 - gaussianQuadMoment (S k) 4) /
        gaussianQuadMoment (S k) 4) (P k) :=
    (((((measurable_gaussianQuadMoment 4).comp measurable_sampleCovFull).sub measurable_const).div
      measurable_const).comp_aemeasurable (h.aemeasurable_sampleArr k)).aestronglyMeasurable
  have hint_g4 : Integrable (fun ω ↦
      (gaussianQuadMoment (sampleCovFull (sampleArr S u ξ k ω)) 4 - gaussianQuadMoment (S k) 4) /
        gaussianQuadMoment (S k) 4) (P k) := by
    refine (hdiff4_int.integral_prod_left.div_const (gaussianQuadMoment (S k) 4)).mono' hmeas_g4
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hg4_pos]
    exact div_le_div_of_nonneg_right (hpt_abs ω) hg4_pos.le
  refine ⟨hint_g4, ?_⟩
  have hF_int : Integrable (fun q ↦ (A q - B q) ^ 2) μ := by
    have hF_meas : AEStronglyMeasurable (fun q ↦ (A q - B q) ^ 2) μ := by
      have hA1 := integrable_quadForm_sampleCovFull_prod h k le_rfl (by decide)
      have hB1 := hB_int 1
      have hAB : AEStronglyMeasurable (fun q ↦ A q - B q) μ :=
        (by simpa only [pow_one] using hA1.aestronglyMeasurable :
          AEStronglyMeasurable A μ).sub
        (by simpa only [pow_one] using hB1.aestronglyMeasurable :
          AEStronglyMeasurable B μ)
      exact hAB.pow 2
    refine ((hA2_int.add (hB_int 2)).const_mul 2).mono' hF_meas (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (A q + B q)]
  have hG_int : Integrable (fun q ↦ 2 * (A q ^ 6 + B q ^ 6)) μ :=
    (hA6_int.add (hB_int 6)).const_mul 2
  have hCS := integral_sqrt_mul_sqrt_le (fun _ ↦ sq_nonneg _)
    (fun q ↦ mul_nonneg zero_le_two (add_nonneg (pow_nonneg (hA_nn q) 6) (pow_nonneg (hB_nn q) 6)))
    hF_int hG_int ((Real.continuous_sqrt.comp_aestronglyMeasurable hF_int.aestronglyMeasurable).mul
      (Real.continuous_sqrt.comp_aestronglyMeasurable hG_int.aestronglyMeasurable))
  have hprod_le : ∫ q, |A q ^ 4 - B q ^ 4| ∂μ ≤
      2 * √(∫ q, (A q - B q) ^ 2 ∂μ) * √(∫ q, 2 * (A q ^ 6 + B q ^ 6) ∂μ) := by
    calc ∫ q, |A q ^ 4 - B q ^ 4| ∂μ
        ≤ ∫ q, 2 * (√((A q - B q) ^ 2) * √(2 * (A q ^ 6 + B q ^ 6))) ∂μ :=
          integral_mono hdiff4_int (hCS.1.const_mul 2) fun q ↦ by
            simpa only [mul_assoc] using abs_pow_four_sub_le (hA_nn q) (hB_nn q)
      _ = 2 * ∫ q, √((A q - B q) ^ 2) * √(2 * (A q ^ 6 + B q ^ 6)) ∂μ := integral_const_mul _ _
      _ ≤ 2 * (√(∫ q, (A q - B q) ^ 2 ∂μ) * √(∫ q, 2 * (A q ^ 6 + B q ^ 6) ∂μ)) :=
          mul_le_mul_of_nonneg_left hCS.2 zero_le_two
      _ = 2 * √(∫ q, (A q - B q) ^ 2 ∂μ) * √(∫ q, 2 * (A q ^ 6 + B q ^ 6) ∂μ) := by ring
  have hF_bound : ∫ q, (A q - B q) ^ 2 ∂μ ≤ 9 * r₂ k * (S k).trace ^ 2 / (n k : ℝ) := by
    rw [MeasureTheory.integral_prod _ hF_int]
    have hinner (ω : Ω k) : ∫ z, (A (ω, z) - B (ω, z)) ^ 2 ∂μ_z =
        2 * matEntryL2Sq (sampleCovFull (sampleArr S u ξ k ω) - S k) +
          ((sampleCovFull (sampleArr S u ξ k ω) - S k).trace) ^ 2 := by
      have hsub (z : EuclideanSpace ℝ (Fin (p k))) :
          A (ω, z) - B (ω, z) =
            ⟪z, (sampleCovFull (sampleArr S u ξ k ω) - S k).toEuclideanLin z⟫_ℝ := by
        dsimp only [A, B]; rw [map_sub, LinearMap.sub_apply, inner_sub_right]
      simp_rw [hsub]
      rw [← gaussianQuadMoment_def, gaussianQuadMoment_two
        ((isSymm_sampleCovFull _).sub hS_psd.isHermitian.isSymm),
        nu_two_eq_matEntryL2Sq ((isSymm_sampleCovFull _).sub hS_psd.isHermitian.isSymm), nu_one]
    simp_rw [hinner]
    have hL2 := integral_matEntryL2Sq_sampleCovFull_sub_le h k
    have hTr := integral_trace_sampleCovFull_sub_sq_le h k
    rw [integral_add (hL2.1.const_mul 2) hTr.1, integral_const_mul]
    have h4 : ∫ ω, ‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 4 ∂P k ≤ 3 * r₂ k * (S k).trace ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl,
        integral_norm_pow_two_mul_obsVec h k ⟨0, h.n_pos k⟩ 2 (by decide),
        gaussianQuadMoment_two hS_psd.isHermitian.isSymm]
      have hle : 2 * nu (S k) 2 + nu (S k) 1 ^ 2 ≤ 3 * (S k).trace ^ 2 := by
        have := nu_two_le_nu_one_sq hS_psd; rw [nu_one] at this ⊢; linarith
      calc r₂ k * (2 * nu (S k) 2 + nu (S k) 1 ^ 2)
          ≤ r₂ k * (3 * (S k).trace ^ 2) :=
            mul_le_mul_of_nonneg_left hle (ellipticalRatio_nonneg _ _ _ _)
        _ = 3 * r₂ k * (S k).trace ^ 2 := by ring
    calc 2 * ∫ ω, matEntryL2Sq (sampleCovFull (sampleArr S u ξ k ω) - S k) ∂P k +
          ∫ ω, ((sampleCovFull (sampleArr S u ξ k ω) - S k).trace) ^ 2 ∂P k
        ≤ 2 * ((n k : ℝ)⁻¹ * ∫ ω, ‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 4 ∂P k) +
            (n k : ℝ)⁻¹ * ∫ ω, ‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 4 ∂P k := by
          linarith [hL2.2, hTr.2]
      _ = 3 * (n k : ℝ)⁻¹ * ∫ ω, ‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 4 ∂P k := by ring
      _ ≤ 3 * (n k : ℝ)⁻¹ * (3 * r₂ k * (S k).trace ^ 2) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 9 * r₂ k * (S k).trace ^ 2 / (n k : ℝ) := by ring
  have hG_bound : ∫ q, 2 * (A q ^ 6 + B q ^ 6) ∂μ ≤
      2 * (C₆ ^ 2 * r₆ k + C₆) * (S k).trace ^ 6 := by
    rw [integral_const_mul, integral_add hA6_int (hB_int 6)]
    have hA6_le : ∫ q, A q ^ 6 ∂μ ≤ C₆ ^ 2 * r₆ k * (S k).trace ^ 6 := by
      rw [MeasureTheory.integral_prod _ hA6_int]
      have hdom : Integrable (fun ω ↦
          C₆ * ((n k : ℝ)⁻¹ * ∑ i : Fin (n k), ‖obsVec S u ξ k i ω‖ ^ 12)) (P k) :=
        ((MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
          integrable_norm_pow_obsVec_pos h k i (by decide)
            (by decide : 12 ≤ 16)).const_mul _).const_mul C₆
      have hle_pt (ω : Ω k) :
          ∫ z, A (ω, z) ^ 6 ∂μ_z ≤
            C₆ * ((n k : ℝ)⁻¹ * ∑ i : Fin (n k), ‖obsVec S u ξ k i ω‖ ^ 12) := by
        dsimp only [A, μ_z]
        rw [← gaussianQuadMoment_def]
        calc gaussianQuadMoment (sampleCovFull (sampleArr S u ξ k ω)) 6
            ≤ C₆ * (sampleCovFull (sampleArr S u ξ k ω)).trace ^ 6 :=
              hbound₆ (posSemidef_sampleCovFull _)
          _ = C₆ * ((n k : ℝ)⁻¹ * ∑ i : Fin (n k), ‖obsVec S u ξ k i ω‖ ^ 2) ^ 6 := by
              rw [trace_sampleCovFull_eq]; simp only [sampleArr_apply]
          _ ≤ C₆ * ((n k : ℝ)⁻¹ * ∑ i : Fin (n k), (‖obsVec S u ξ k i ω‖ ^ 2) ^ 6) :=
              mul_le_mul_of_nonneg_left (avg_pow_le (h.n_pos k) _ (fun _ ↦ sq_nonneg _) 6) hC₆.le
          _ = C₆ * ((n k : ℝ)⁻¹ * ∑ i : Fin (n k), ‖obsVec S u ξ k i ω‖ ^ 12) := by
              simp_rw [← pow_mul]
      calc ∫ ω, ∫ z, A (ω, z) ^ 6 ∂μ_z ∂P k
          ≤ ∫ ω, C₆ * ((n k : ℝ)⁻¹ * ∑ i : Fin (n k), ‖obsVec S u ξ k i ω‖ ^ 12) ∂P k :=
            integral_mono hA6_int.integral_prod_left hdom hle_pt
        _ = C₆ * ((n k : ℝ)⁻¹ * ∑ i : Fin (n k), ∫ ω, ‖obsVec S u ξ k i ω‖ ^ 12 ∂P k) := by
            rw [integral_const_mul, integral_const_mul,
              MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
                integrable_norm_pow_obsVec_pos h k i (by decide) (by decide : 12 ≤ 16)]
        _ = C₆ * (r₆ k * gaussianQuadMoment (S k) 6) := by
            have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
            have hi (i : Fin (n k)) :
                ∫ ω, ‖obsVec S u ξ k i ω‖ ^ 12 ∂P k = r₆ k * gaussianQuadMoment (S k) 6 :=
              integral_norm_pow_two_mul_obsVec h k i 6 (by decide)
            simp_rw [hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
        _ ≤ C₆ * (r₆ k * (C₆ * (S k).trace ^ 6)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hbound₆ hS_psd)
              (ellipticalRatio_nonneg _ _ _ _)) hC₆.le
        _ = C₆ ^ 2 * r₆ k * (S k).trace ^ 6 := by ring
    have hB6_le : ∫ q, B q ^ 6 ∂μ ≤ C₆ * (S k).trace ^ 6 := by
      rw [MeasureTheory.integral_prod _ (hB_int 6)]
      have hB_const (ω : Ω k) : ∫ z, B (ω, z) ^ 6 ∂μ_z = gaussianQuadMoment (S k) 6 := by
        dsimp only [B, μ_z]; rw [← gaussianQuadMoment_def]
      simp_rw [hB_const, integral_const, probReal_univ, one_smul]
      exact hbound₆ hS_psd
    linarith
  have hfinal_num : ∫ ω, |gaussianQuadMoment (sampleCovFull (sampleArr S u ξ k ω)) 4 -
      gaussianQuadMoment (S k) 4| ∂P k ≤ bound k * (S k).trace ^ 4 := by
    calc ∫ ω, |gaussianQuadMoment (sampleCovFull (sampleArr S u ξ k ω)) 4 -
            gaussianQuadMoment (S k) 4| ∂P k
        ≤ ∫ ω, ∫ z, |A (ω, z) ^ 4 - B (ω, z) ^ 4| ∂μ_z ∂P k := by
          have hint_num : Integrable (fun ω ↦ |gaussianQuadMoment
              (sampleCovFull (sampleArr S u ξ k ω)) 4 - gaussianQuadMoment (S k) 4|) (P k) := by
            have h1 := (hint_g4.const_mul (gaussianQuadMoment (S k) 4)).abs
            refine h1.congr (Eventually.of_forall fun ω ↦ ?_)
            dsimp only; rw [mul_div_cancel₀ _ hg4_pos.ne']
          exact integral_mono hint_num hdiff4_int.integral_prod_left hpt_abs
      _ = ∫ q, |A q ^ 4 - B q ^ 4| ∂μ := (MeasureTheory.integral_prod _ hdiff4_int).symm
      _ ≤ 2 * √(∫ q, (A q - B q) ^ 2 ∂μ) * √(∫ q, 2 * (A q ^ 6 + B q ^ 6) ∂μ) := hprod_le
      _ ≤ 2 * √(9 * r₂ k * (S k).trace ^ 2 / (n k : ℝ)) *
            √(2 * (C₆ ^ 2 * r₆ k + C₆) * (S k).trace ^ 6) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hF_bound) zero_le_two)
            (Real.sqrt_le_sqrt hG_bound) (Real.sqrt_nonneg _) (by positivity)
      _ = bound k * (S k).trace ^ 4 := by
          have hs1 : √(9 * r₂ k * (S k).trace ^ 2 / (n k : ℝ)) =
              √(9 * r₂ k / (n k : ℝ)) * (S k).trace := by
            rw [show 9 * r₂ k * (S k).trace ^ 2 / (n k : ℝ) =
                (9 * r₂ k / (n k : ℝ)) * (S k).trace ^ 2 by ring,
              Real.sqrt_mul (div_nonneg (mul_nonneg (by norm_num)
                (ellipticalRatio_nonneg _ _ _ _)) (Nat.cast_nonneg _)),
              Real.sqrt_sq htr_pos.le]
          have hs2 : √(2 * (C₆ ^ 2 * r₆ k + C₆) * (S k).trace ^ 6) =
              √(2 * (C₆ ^ 2 * r₆ k + C₆)) * (S k).trace ^ 3 := by
            rw [show (S k).trace ^ 6 = ((S k).trace ^ 3) ^ 2 by ring,
              Real.sqrt_mul (mul_nonneg zero_le_two (add_nonneg (mul_nonneg (sq_nonneg _)
                (ellipticalRatio_nonneg _ _ _ _)) hC₆.le)),
              Real.sqrt_sq (pow_nonneg htr_pos.le 3)]
          rw [hs1, hs2]; dsimp only [bound]; ring
  calc ∫ ω, |(gaussianQuadMoment (sampleCovFull (sampleArr S u ξ k ω)) 4 -
          gaussianQuadMoment (S k) 4) / gaussianQuadMoment (S k) 4| ∂P k
      = (∫ ω, |gaussianQuadMoment (sampleCovFull (sampleArr S u ξ k ω)) 4 -
          gaussianQuadMoment (S k) 4| ∂P k) / gaussianQuadMoment (S k) 4 := by
        simp_rw [abs_div, abs_of_pos hg4_pos, integral_div]
    _ ≤ (bound k * (S k).trace ^ 4) / gaussianQuadMoment (S k) 4 :=
        div_le_div_of_nonneg_right hfinal_num hg4_pos.le
    _ ≤ bound k := by
        rw [div_le_iff₀ hg4_pos]
        exact mul_le_mul_of_nonneg_left hg4_ge (by positivity)

/-- **Lemma C.5 (`lem:consistencyofg4`)**: ratio consistency of the bias-corrected fourth Gaussian
quadratic moment estimator `hatBetaDen / g₄(S_k) →_P 1`. -/
theorem tendstoInProb_hatBetaDen_div_gaussianQuadMoment_four
    (h : IsEllipticalNullArray n p P S u ξ τ) :
    TendstoInProb P
      (fun k ω ↦ hatBetaDen (sampleArr S u ξ k ω) / gaussianQuadMoment (S k) 4)
      (fun _ ↦ 1) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  rw [tendstoInProb_def]
  have hcomb := (tendstoInProbZero_gaussianQuadMoment_four_sub_div h).sub
    (tendstoInProbZero_hatBetaDelta_div h)
  refine hcomb.mono_const_mul_le one_pos (Eventually.of_forall fun k ω ↦ ?_)
  have hg4_pos : 0 < gaussianQuadMoment (S k) 4 :=
    gaussianQuadMoment_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k) 4
  rw [one_mul, hatBetaDen_def]
  exact le_of_eq (congrArg abs (by field_simp [hg4_pos.ne']; ring))

end BetaDenConsistency

/-! ### 3. Consistency of `hatBeta` (`lem:consistencyofalphak`) -/

section HatBetaConsistency

variable {n p : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {P : ∀ k, Measure (Ω k)} {S : ∀ k, Matrix (Fin (p k)) (Fin (p k)) ℝ}
  {u : ∀ k, Fin (n k) → Ω k → Metric.sphere (0 : EuclideanSpace ℝ (Fin (p k))) 1}
  {ξ : ∀ k, Fin (n k) → Ω k → ℝ} {τ : ℝ}

/-- **Lemma C.4 (`lem:consistencyofalphak`)**: vanishing of the bias-correction factor
`hatBeta →_P 0` under the elliptical null array. -/
theorem tendstoInProbZero_hatBeta (h : IsEllipticalNullArray n p P S u ξ τ) :
    TendstoInProbZero P (fun k ω ↦ hatBeta (sampleArr S u ξ k ω)) := by
  have : ∀ k, IsProbabilityMeasure (P k) := h.isProbabilityMeasure
  obtain ⟨C₈, hC₈, hbound₈⟩ := exists_bound_gaussianQuadMoment_of_posSemidef 8
  let r₄ (k : ℕ) : ℝ := ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 4
  let r₈ (k : ℕ) : ℝ := ellipticalRatio (P k) (p k) (ξ k ⟨0, h.n_pos k⟩) 8
  let N (k : ℕ) (ω : Ω k) : ℝ := (n k : ℝ)⁻¹ * ∑ i : Fin (n k), ‖obsVec S u ξ k i ω‖ ^ 8
  let E₈ (k : ℕ) : ℝ := ∫ ω, ‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 8 ∂P k
  have hr₄_lim : Tendsto r₄ atTop (𝓝 1) := tendsto_ellipticalRatio_one h 4 (by decide)
  have hr₈_lim : Tendsto r₈ atTop (𝓝 1) := tendsto_ellipticalRatio_one h 8 (by decide)
  have hr₄_pos : ∀ᶠ k in atTop, (1 / 2 : ℝ) < r₄ k :=
    hr₄_lim.eventually (lt_mem_nhds (by norm_num))
  have hN_ratio : TendstoInProb P (fun k ω ↦ N k ω / E₈ k) (fun _ ↦ 1) := by
    rw [tendstoInProb_def]
    let u_bd (k : ℕ) : ℝ := (n k : ℝ)⁻¹ * (r₈ k * C₈ / r₄ k ^ 2)
    have hu_lim : Tendsto u_bd atTop (𝓝 0) := by
      have hinv_n : Tendsto (fun k ↦ ((n k : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp h.n_tendsto)
      have hnum : Tendsto (fun k ↦ r₈ k * C₈ / r₄ k ^ 2) atTop (𝓝 C₈) := by
        simpa only [div_eq_mul_inv, one_pow, inv_one, one_mul, mul_one] using
          (hr₈_lim.mul_const C₈).mul ((hr₄_lim.pow 2).inv₀ (by norm_num))
      simpa [u_bd] using hinv_n.mul hnum
    refine tendstoInProbZero_of_integral_sq_le u_bd hu_lim ?_
    filter_upwards [hr₄_pos] with k hkr₄
    have hS_psd := h.sigma_posSemidef k
    have htr_pos : 0 < (S k).trace := by
      rw [← nu_one]; exact (nu_pos_of_diag_pos (h.p_pos k) hS_psd (h.sigma_diag_pos k)).1
    have hg4_ge : (S k).trace ^ 4 ≤ gaussianQuadMoment (S k) 4 :=
      trace_pow_le_gaussianQuadMoment hS_psd 4
    have hE8_eq : E₈ k = r₄ k * gaussianQuadMoment (S k) 4 :=
      integral_norm_pow_two_mul_obsVec h k ⟨0, h.n_pos k⟩ 4 (by decide)
    have hE8_pos : 0 < E₈ k := by
      rw [hE8_eq]; exact mul_pos (by linarith) (lt_of_lt_of_le (by positivity) hg4_ge)
    let X : Fin (n k) → Ω k → ℝ := fun i ω ↦ ‖obsVec S u ξ k i ω‖ ^ 8
    have hind : iIndepFun X (P k) :=
      (h.iIndepFun_obsVec k).comp (fun _ v ↦ ‖v‖ ^ 8) (fun _ ↦ by fun_prop)
    have hid (i : Fin (n k)) : IdentDistrib (X i) (X ⟨0, h.n_pos k⟩) (P k) (P k) :=
      (h.identDistrib_obsVec k i).comp (u := fun v ↦ ‖v‖ ^ 8) (by fun_prop)
    have hL2 : MemLp (X ⟨0, h.n_pos k⟩) 2 (P k) := by
      refine (memLp_two_iff_integrable_sq (((continuous_norm.pow 8).measurable.comp_aemeasurable
        (h.aemeasurable_obsVec k ⟨0, h.n_pos k⟩)).aestronglyMeasurable)).mpr ?_
      change Integrable (fun ω ↦ (‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ 8) ^ 2) (P k)
      simp_rw [← pow_mul]
      exact integrable_norm_pow_obsVec_pos h k ⟨0, h.n_pos k⟩ (by decide) (by decide : 16 ≤ 16)
    have hvar := integrable_avg_sub_mean_sq_and_le (h.n_pos k) hind hid hL2
    have hsq_eq (ω : Ω k) : (N k ω / E₈ k - 1) ^ 2 = (E₈ k ^ 2)⁻¹ * (N k ω - E₈ k) ^ 2 := by
      field_simp [hE8_pos.ne']
    simp_rw [hsq_eq]
    refine ⟨hvar.1.const_mul _, ?_⟩
    rw [integral_const_mul]
    have h16 : ∫ ω, X ⟨0, h.n_pos k⟩ ω ^ 2 ∂P k ≤ r₈ k * C₈ * (S k).trace ^ 8 := by
      have heq : (fun ω ↦ X ⟨0, h.n_pos k⟩ ω ^ 2) =
          fun ω ↦ ‖obsVec S u ξ k ⟨0, h.n_pos k⟩ ω‖ ^ (2 * 8) := funext fun ω ↦ by
        dsimp only [X]; ring
      rw [heq, integral_norm_pow_two_mul_obsVec h k ⟨0, h.n_pos k⟩ 8 (by decide)]
      calc r₈ k * gaussianQuadMoment (S k) 8
          ≤ r₈ k * (C₈ * (S k).trace ^ 8) :=
            mul_le_mul_of_nonneg_left (hbound₈ hS_psd) (ellipticalRatio_nonneg _ _ _ _)
        _ = r₈ k * C₈ * (S k).trace ^ 8 := by ring
    have hE8_sq_ge : r₄ k ^ 2 * (S k).trace ^ 8 ≤ E₈ k ^ 2 := by
      rw [hE8_eq, mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc (S k).trace ^ 8 = ((S k).trace ^ 4) ^ 2 := by ring
        _ ≤ gaussianQuadMoment (S k) 4 ^ 2 := pow_le_pow_left₀ (by positivity) hg4_ge 2
    calc (E₈ k ^ 2)⁻¹ * ∫ ω, (N k ω - E₈ k) ^ 2 ∂P k
        ≤ (E₈ k ^ 2)⁻¹ * ((n k : ℝ)⁻¹ * ∫ ω, X ⟨0, h.n_pos k⟩ ω ^ 2 ∂P k) :=
          mul_le_mul_of_nonneg_left hvar.2 (inv_nonneg.mpr (sq_nonneg _))
      _ ≤ (E₈ k ^ 2)⁻¹ * ((n k : ℝ)⁻¹ * (r₈ k * C₈ * (S k).trace ^ 8)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h16 (inv_nonneg.mpr (Nat.cast_nonneg _)))
            (inv_nonneg.mpr (sq_nonneg _))
      _ = (n k : ℝ)⁻¹ * (r₈ k * C₈ * ((S k).trace ^ 8 / E₈ k ^ 2)) := by ring
      _ ≤ (n k : ℝ)⁻¹ * (r₈ k * C₈ * ((S k).trace ^ 8 / (r₄ k ^ 2 * (S k).trace ^ 8))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (ellipticalRatio_nonneg _ _ _ _) hC₈.le))
            (inv_nonneg.mpr (Nat.cast_nonneg _))
          exact div_le_div_of_nonneg_left (by positivity) (by positivity) hE8_sq_ge
      _ = u_bd k := by dsimp only [u_bd]; field_simp [htr_pos.ne', (by linarith : r₄ k ≠ 0)]
  have hN_g4 : TendstoInProb P (fun k ω ↦ N k ω / gaussianQuadMoment (S k) 4) (fun _ ↦ 1) := by
    rw [tendstoInProb_def] at hN_ratio ⊢
    have hr₄_bdd : BoundedInProb P (fun k (_ : Ω k) ↦ r₄ k) :=
      boundedInProb_of_eventually_abs_le (by norm_num : (0 : ℝ) < 2)
        ((hr₄_lim.eventually (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1)
          (by norm_num : (1 : ℝ) < 2))).mono fun k hk ↦ by
          rw [abs_of_pos hk.1]; exact hk.2.le)
    have hr₄_zero : TendstoInProbZero P (fun k (_ : Ω k) ↦ r₄ k - 1) :=
      tendstoInProbZero_of_tendsto_zero (by simpa using hr₄_lim.sub_const 1)
    refine ((hr₄_bdd.mul_tendstoInProbZero hN_ratio).add hr₄_zero).mono_const_mul_le one_pos ?_
    filter_upwards [hr₄_pos] with k hkr₄ ω
    have hE8_eq : E₈ k = r₄ k * gaussianQuadMoment (S k) 4 :=
      integral_norm_pow_two_mul_obsVec h k ⟨0, h.n_pos k⟩ 4 (by decide)
    have hg4_pos : 0 < gaussianQuadMoment (S k) 4 :=
      gaussianQuadMoment_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k) 4
    rw [one_mul, hE8_eq]
    exact le_of_eq (congrArg abs (by field_simp [hg4_pos.ne', (by linarith : r₄ k ≠ 0)]; ring))
  have hden := tendstoInProb_hatBetaDen_div_gaussianQuadMoment_four h
  have hquot := tendstoInProb_div_one hN_g4 hden
  rw [tendstoInProb_def] at hden hquot
  let G (k : ℕ) : Set (Ω k) :=
    {ω | |hatBetaDen (sampleArr S u ξ k ω) / gaussianQuadMoment (S k) 4 - 1| < 1 / 2}
  have hGc : Tendsto (fun k ↦ (P k).real (G k)ᶜ) atTop (𝓝 0) := by
    have heq (k : ℕ) : (G k)ᶜ =
        {ω | (1 / 2 : ℝ) ≤ |hatBetaDen (sampleArr S u ξ k ω) / gaussianQuadMoment (S k) 4 - 1|} :=
      by ext ω; simp [G]
    simp_rw [heq]; exact hden (1 / 2) (by norm_num)
  refine tendstoInProbZero_of_good_event hGc hquot (Eventually.of_forall fun k ω hω ↦ ?_)
  have hg4_pos : 0 < gaussianQuadMoment (S k) 4 :=
    gaussianQuadMoment_pos_of_diag_pos (h.p_pos k) (h.sigma_posSemidef k) (h.sigma_diag_pos k) 4
  have hn_pos : (0 : ℝ) < n k := Nat.cast_pos.mpr (h.n_pos k)
  have hden_pos : 0 < hatBetaDen (sampleArr S u ξ k ω) := by
    change |hatBetaDen (sampleArr S u ξ k ω) / gaussianQuadMoment (S k) 4 - 1| < 1 / 2 at hω
    have hgt : 1 / 2 < hatBetaDen (sampleArr S u ξ k ω) / gaussianQuadMoment (S k) 4 := by
      linarith [(abs_lt.mp hω).1]
    have hpos : 0 < hatBetaDen (sampleArr S u ξ k ω) / gaussianQuadMoment (S k) 4 := by linarith
    exact (div_pos_iff_of_pos_right hg4_pos).mp hpos
  have hbeta_eq : hatBeta (sampleArr S u ξ k ω) =
      1 - (N k ω / gaussianQuadMoment (S k) 4) /
        (hatBetaDen (sampleArr S u ξ k ω) / gaussianQuadMoment (S k) 4) := by
    rw [hatBeta_def, ← hatBetaDen_def, divOne_of_ne_zero hn_pos.ne',
      divOne_of_ne_zero hden_pos.ne', div_div_div_cancel_right₀ hg4_pos.ne']
    have hN_eq : (∑ i : Fin (n k), ‖sampleArr S u ξ k ω i‖ ^ 8) / (n k : ℝ) = N k ω := by
      simp only [N, sampleArr_apply, div_eq_inv_mul]
    rw [hN_eq]
  rw [hbeta_eq, abs_sub_comm]

end HatBetaConsistency

end Papers.arxiv_2408_05514
