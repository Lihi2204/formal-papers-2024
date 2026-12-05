module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Zhao, Aaron J. Molstad, Adam J.
   Rothman, "Subspace decompositions for association structure learning in multivariate
   categorical response regression", arXiv:2410.04356 (v1), https://arxiv.org/abs/2410.04356.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04356.SubspaceDecomposition
public import Papers.arxiv_2410_04356.Computation

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Standing Regularity Predicates and Pointwise Bregman Curvature Lower Bounds

Formalization of Assumptions 1, 3, `(S31)`, the Bregman remainder expansions, the truncated
quadratic envelope `truncQuad`, and the global pointwise Bregman curvature lower bounds for
Poisson and multinomial categorical response models (`arXiv:2410.04356v1`, Section 6 and
Lemma S4) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_04356

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace BigOperators

/-! ### 1. Standing Regularity Predicates (`Assumptions 1, 3, (S31)`) -/

section StandingPredicates

/-- Predictor scaling condition (Assumption 1): each predictor block `predSubvec pBlk (x i) j`
has Euclidean norm bounded by `w S j * C` for every `i`, `j`, and `S ∈ assocSpace q d`. -/
def HasPredictorScaling {q d t n : ℕ} (pBlk : Fin t → ℕ) (w : Finset (Fin q) → Fin t → ℝ)
    (C : ℝ) (x : Fin n → Fin (∑ j, pBlk j) → ℝ) : Prop :=
  ∀ i : Fin n, ∀ j : Fin t, ∀ S ∈ assocSpace q d,
    ‖WithLp.toLp 2 (predSubvec pBlk (x i) j)‖ ≤ w S j * C
theorem hasPredictorScaling_def {q d t n : ℕ} (pBlk : Fin t → ℕ)
    (w : Finset (Fin q) → Fin t → ℝ) (C : ℝ) (x : Fin n → Fin (∑ j, pBlk j) → ℝ) :
    HasPredictorScaling (q := q) (d := d) pBlk w C x = (∀ i : Fin n, ∀ j : Fin t,
      ∀ S ∈ assocSpace q d, ‖WithLp.toLp 2 (predSubvec pBlk (x i) j)‖ ≤ w S j * C) := by rfl
@[simp, grind =] theorem hasPredictorScaling_iff {q d t n : ℕ} {pBlk : Fin t → ℕ}
    {w : Finset (Fin q) → Fin t → ℝ} {C : ℝ} {x : Fin n → Fin (∑ j, pBlk j) → ℝ} :
    HasPredictorScaling (q := q) (d := d) pBlk w C x ↔ ∀ i : Fin n, ∀ j : Fin t,
      ∀ S ∈ assocSpace q d, ‖WithLp.toLp 2 (predSubvec pBlk (x i) j)‖ ≤ w S j * C := by rfl

/-- First-order Bregman remainder
`ℰ_n(ΔΘ) = loss (Θ† + ΔΘ) - loss Θ† - ⟪grad Θ†, ΔΘ⟫_ℝ`. -/
noncomputable def bregmanRem {K P : ℕ} (loss : Matrix (Fin K) (Fin P) ℝ → ℝ)
    (grad : Matrix (Fin K) (Fin P) ℝ → Matrix (Fin K) (Fin P) ℝ)
    (θDag Δθ : Matrix (Fin K) (Fin P) ℝ) : ℝ :=
  loss (θDag + Δθ) - loss θDag - ⟪grad θDag, Δθ⟫_ℝ
theorem bregmanRem_def {K P : ℕ} (loss : Matrix (Fin K) (Fin P) ℝ → ℝ)
    (grad : Matrix (Fin K) (Fin P) ℝ → Matrix (Fin K) (Fin P) ℝ)
    (θDag Δθ : Matrix (Fin K) (Fin P) ℝ) : bregmanRem loss grad θDag Δθ =
      loss (θDag + Δθ) - loss θDag - ⟪grad θDag, Δθ⟫_ℝ := by rfl
@[simp, grind =] theorem bregmanRem_apply {K P : ℕ} (loss : Matrix (Fin K) (Fin P) ℝ → ℝ)
    (grad : Matrix (Fin K) (Fin P) ℝ → Matrix (Fin K) (Fin P) ℝ)
    (θDag Δθ : Matrix (Fin K) (Fin P) ℝ) : bregmanRem loss grad θDag Δθ =
      loss (θDag + Δθ) - loss θDag - ⟪grad θDag, Δθ⟫_ℝ := by rfl

private lemma inner_avg_grad_eq {K P n : ℕ} (g : Fin n → Fin K → ℝ)
    (x : Fin n → Fin P → ℝ) (Δθ : Matrix (Fin K) (Fin P) ℝ) :
    ⟪Matrix.of fun k j ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, g i k * x i j, Δθ⟫_ℝ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, g i ⬝ᵥ (Δθ *ᵥ x i) := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.of_apply, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.sum_mul]
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Exact sample-average expansion of the multinomial Bregman remainder. -/
theorem bregmanRem_multinomialLoss {K P n : ℕ} (x : Fin n → Fin P → ℝ)
    (y : Fin n → Fin K → ℝ) (θDag Δθ : Matrix (Fin K) (Fin P) ℝ) :
    bregmanRem (multinomialLoss x y) (multinomialLossGrad x y) θDag Δθ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (∑ k : Fin K, y i k) *
        (Real.log (∑ k : Fin K, Real.exp (((θDag + Δθ) *ᵥ x i) k)) -
          Real.log (∑ k : Fin K, Real.exp ((θDag *ᵥ x i) k)) -
          softmaxProb (θDag *ᵥ x i) ⬝ᵥ (Δθ *ᵥ x i)) := by
  rw [bregmanRem_apply, multinomialLoss_apply, multinomialLoss_apply, show ⟪multinomialLossGrad
      x y θDag, Δθ⟫_ℝ = (n : ℝ)⁻¹ * ∑ i, multinomialUnitLossGrad (θDag *ᵥ x i) (y i) ⬝ᵥ
      (Δθ *ᵥ x i) from by simpa only [multinomialLossGrad_def] using inner_avg_grad_eq _ x Δθ,
    ← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [multinomialUnitLoss_apply,
    multinomialUnitLossGrad_def, Matrix.add_mulVec, dotProduct_add, sub_dotProduct, smul_dotProduct,
    smul_eq_mul]; ring

/-- Exact sample-average expansion of the Poisson Bregman remainder (independent of `y`). -/
theorem bregmanRem_poissonLoss {K P n : ℕ} (x : Fin n → Fin P → ℝ)
    (y : Fin n → Fin K → ℝ) (θDag Δθ : Matrix (Fin K) (Fin P) ℝ) :
    bregmanRem (poissonLoss x y) (poissonLossGrad x y) θDag Δθ =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∑ k : Fin K,
        Real.exp ((θDag *ᵥ x i) k) * (Real.exp ((Δθ *ᵥ x i) k) - 1 - (Δθ *ᵥ x i) k) := by
  rw [bregmanRem_apply, poissonLoss_apply, poissonLoss_apply, show ⟪poissonLossGrad x y θDag,
      Δθ⟫_ℝ = (n : ℝ)⁻¹ * ∑ i, poissonUnitLossGrad (θDag *ᵥ x i) (y i) ⬝ᵥ (Δθ *ᵥ x i) from
      by simpa only [poissonLossGrad_def] using inner_avg_grad_eq _ x Δθ,
    ← mul_sub, ← Finset.sum_sub_distrib, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  simp only [poissonUnitLoss_apply, poissonUnitLossGrad_def, poissonMean_def, Matrix.add_mulVec,
    Pi.add_apply, Real.exp_add, dotProduct, mul_add, Pi.sub_apply, sub_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  rw [show ∀ a b c d e : ℝ, -(a + b) + c - (-a + d) - (e - b) = c - d - e from
    fun _ _ _ _ _ ↦ by ring, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Restricted strong convexity condition (`\label{condition:RSC}`, Assumption 3) for a matrix
loss `loss` and gradient `grad` around `θDag` on `modelSubspace J U d` with projection `P_V`. -/
noncomputable def SatisfiesRSC {q t n : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (d : ℕ) (pBlk : Fin t → ℕ)
    (w : Finset (Fin q) → Fin t → ℝ) (P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ)
    (loss : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ → ℝ)
    (grad : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ →
      Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ)
    (θDag : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ) (R A C kappa : ℝ) : Prop :=
  let G_card := Fintype.card ({S // S ∈ assocSpace q d} × Fin t)
  let m := Finset.univ.sup fun g : {S // S ∈ assocSpace q d} × Fin t ↦
    interactionParamCount J g.1.1 * pBlk g.2
  ∀ Δθ ∈ modelSubspace J U d, ‖Δθ‖ ≤ R → (kappa / 2) * ‖P_V * Δθ‖ ^ 2 -
    A * C ^ 2 * (Real.log (G_card : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ)) *
      sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J U d pBlk w Δθ' ^ 2) ''
        {Δθ' | P_V * Δθ = P_V * Δθ'}) ≤ bregmanRem loss grad θDag Δθ
theorem satisfiesRSC_def {q t n : ℕ} (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (d : ℕ) (pBlk : Fin t → ℕ)
    (w : Finset (Fin q) → Fin t → ℝ) (P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ)
    (loss : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ → ℝ)
    (grad : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ →
      Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ)
    (θDag : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ) (R A C kappa : ℝ) :
    SatisfiesRSC (n := n) J U d pBlk w P_V loss grad θDag R A C kappa =
      (let G_card := Fintype.card ({S // S ∈ assocSpace q d} × Fin t)
      let m := Finset.univ.sup fun g : {S // S ∈ assocSpace q d} × Fin t ↦
        interactionParamCount J g.1.1 * pBlk g.2
      ∀ Δθ ∈ modelSubspace J U d, ‖Δθ‖ ≤ R → (kappa / 2) * ‖P_V * Δθ‖ ^ 2 -
        A * C ^ 2 * (Real.log (G_card : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ)) *
          sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J U d pBlk w Δθ' ^ 2) ''
            {Δθ' | P_V * Δθ = P_V * Δθ'}) ≤ bregmanRem loss grad θDag Δθ) := by rfl
@[simp, grind =] theorem satisfiesRSC_iff {q t n : ℕ} {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} {d : ℕ} {pBlk : Fin t → ℕ}
    {w : Finset (Fin q) → Fin t → ℝ} {P_V : Matrix (Fin (∏ k, J k)) (Fin (∏ k, J k)) ℝ}
    {loss : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ → ℝ}
    {grad : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ →
      Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ}
    {θDag : Matrix (Fin (∏ k, J k)) (Fin (∑ j, pBlk j)) ℝ} {R A C kappa : ℝ} :
    SatisfiesRSC (n := n) J U d pBlk w P_V loss grad θDag R A C kappa ↔
      (let G_card := Fintype.card ({S // S ∈ assocSpace q d} × Fin t)
      let m := Finset.univ.sup fun g : {S // S ∈ assocSpace q d} × Fin t ↦
        interactionParamCount J g.1.1 * pBlk g.2
      ∀ Δθ ∈ modelSubspace J U d, ‖Δθ‖ ≤ R → (kappa / 2) * ‖P_V * Δθ‖ ^ 2 -
        A * C ^ 2 * (Real.log (G_card : ℝ) / (n : ℝ) + (m : ℝ) / (n : ℝ)) *
          sInf ((fun Δθ' ↦ reparamGroupLassoPenalty J U d pBlk w Δθ' ^ 2) ''
            {Δθ' | P_V * Δθ = P_V * Δθ'}) ≤ bregmanRem loss grad θDag Δθ) := by rfl

/-- Uniform boundedness of the log-linear predictor `‖θDag *ᵥ x‖_∞ ≤ M` (`(S31)`). -/
def HasMeanLogBounded {K P : ℕ} (θDag : Matrix (Fin K) (Fin P) ℝ) (M : ℝ)
    (x : Fin P → ℝ) : Prop := ∀ k : Fin K, |(θDag *ᵥ x) k| ≤ M
theorem hasMeanLogBounded_def {K P : ℕ} (θDag : Matrix (Fin K) (Fin P) ℝ) (M : ℝ)
    (x : Fin P → ℝ) : HasMeanLogBounded θDag M x = (∀ k : Fin K, |(θDag *ᵥ x) k| ≤ M) := by rfl
@[simp, grind =] theorem hasMeanLogBounded_iff {K P : ℕ} {θDag : Matrix (Fin K) (Fin P) ℝ}
    {M : ℝ} {x : Fin P → ℝ} :
    HasMeanLogBounded θDag M x ↔ ∀ k : Fin K, |(θDag *ᵥ x) k| ≤ M := by rfl

end StandingPredicates

/-! ### 2. Truncated Quadratic and Pointwise Bregman Curvature Lower Bounds -/

section PointwiseLowerBounds

/-- Truncated quadratic envelope `ρ_T(u) = (min u (max 0 (T - u)))^2`. -/
def truncQuad (T u : ℝ) : ℝ := (min u (max 0 (T - u))) ^ 2
theorem truncQuad_def (T u : ℝ) : truncQuad T u = (min u (max 0 (T - u))) ^ 2 := by rfl
@[simp, grind =] theorem truncQuad_apply (T u : ℝ) :
    truncQuad T u = (min u (max 0 (T - u))) ^ 2 := by rfl
theorem truncQuad_zero_right (T : ℝ) : truncQuad T 0 = 0 := by simp [truncQuad_apply]
theorem truncQuad_nonneg (T u : ℝ) : 0 ≤ truncQuad T u := sq_nonneg _

theorem truncQuad_le_half_sq {T u : ℝ} (hT : 0 ≤ T) (hu : 0 ≤ u) :
    truncQuad T u ≤ (T / 2) ^ 2 := by
  rw [truncQuad_apply]; refine pow_le_pow_left₀ (le_min hu (le_max_left _ _)) ?_ 2
  exact if h : u ≤ T / 2 then (min_le_left _ _).trans h
    else (min_le_right _ _).trans (max_le (by linarith) (by linarith))

theorem truncQuad_eq_zero_of_le {T u : ℝ} (hu : 0 ≤ u) (hTu : T ≤ u) : truncQuad T u = 0 := by
  rw [truncQuad_apply, max_eq_left (sub_nonpos.mpr hTu), min_eq_right hu, sq, mul_zero]

theorem truncQuad_le_sq {T u : ℝ} (hu : 0 ≤ u) : truncQuad T u ≤ u ^ 2 :=
  truncQuad_apply T u ▸ pow_le_pow_left₀ (le_min hu (le_max_left _ _)) (min_le_left _ _) 2

theorem sq_sub_truncQuad_le {T u : ℝ} (hT : 0 < T) (hu : 0 ≤ u) :
    u ^ 2 - truncQuad T u ≤ (4 / T ^ 2) * u ^ 4 := by
  by_cases h : u ≤ T / 2
  · rw [truncQuad_apply, min_eq_left (le_trans (by linarith) (le_max_right _ _)), sub_self]
    positivity
  · push Not at h
    have h1 : 1 ≤ (4 / T ^ 2) * u ^ 2 := by
      rw [div_mul_eq_mul_div, one_le_div (sq_pos_of_pos hT)]; nlinarith
    linarith [truncQuad_nonneg T u, show u ^ 2 ≤ (4 / T ^ 2) * u ^ 4 by nlinarith [sq_nonneg u]]

theorem truncQuad_lipschitz {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T) (a b : E) :
    |truncQuad T ‖a‖ - truncQuad T ‖b‖| ≤ T * ‖a - b‖ := by
  let g : ℝ → ℝ := fun u ↦ min u (max 0 (T - u))
  have hmin : ∀ u v : ℝ, g u ≤ g v + |u - v| := fun u v ↦ by
    dsimp [g]; rw [min_add]
    have h1 : u ≤ v + |u - v| := by linarith [le_abs_self (u - v)]
    have h2 : max 0 (T - u) ≤ max 0 (T - v) + |u - v| := max_le
      (by linarith [le_max_left (0 : ℝ) (T - v), abs_nonneg (u - v)])
      (by linarith [le_max_right (0 : ℝ) (T - v), neg_le_abs (u - v)])
    exact le_min ((min_le_left _ _).trans h1) ((min_le_right _ _).trans h2)
  have hg_le : ∀ v : E, g ‖v‖ ≤ T / 2 := fun v ↦ if h : ‖v‖ ≤ T / 2 then
    (min_le_left _ _).trans h else (min_le_right _ _).trans (max_le (by linarith) (by linarith))
  rw [truncQuad_apply, truncQuad_apply,
    show g ‖a‖ ^ 2 - g ‖b‖ ^ 2 = (g ‖a‖ + g ‖b‖) * (g ‖a‖ - g ‖b‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (le_min (norm_nonneg a) (le_max_left _ _))
      (le_min (norm_nonneg b) (le_max_left _ _)))]
  exact (mul_le_mul_of_nonneg_right (by linarith [hg_le a, hg_le b]) (abs_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr ⟨by linarith [hmin ‖a‖ ‖b‖],
      by linarith [hmin ‖b‖ ‖a‖, abs_sub_comm ‖a‖ ‖b‖]⟩) hT).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le a b) hT))

private lemma exp_sub_one_sub_ge_of_ge {T x : ℝ} (hT : 0 ≤ T) (hx : -T ≤ x) :
    (Real.exp (-T) / 2) * x ^ 2 ≤ Real.exp x - 1 - x := by
  let c := Real.exp (-T); let h : ℝ → ℝ := fun t ↦ Real.exp t - 1 - t - (c / 2) * t ^ 2
  let h' : ℝ → ℝ := fun t ↦ Real.exp t - 1 - c * t
  have hh : ∀ t, HasDerivAt h (h' t) t := fun t ↦ by
    convert (((Real.hasDerivAt_exp t).fun_sub (hasDerivAt_const t 1)).fun_sub
      (hasDerivAt_id' t)).fun_sub ((hasDerivAt_pow 2 t).const_mul (c / 2)) using 1; simp [h']
    ring
  have hh' : ∀ t, HasDerivAt h' (Real.exp t - c) t := fun t ↦ by
    convert ((Real.hasDerivAt_exp t).fun_sub (hasDerivAt_const t 1)).fun_sub
      ((hasDerivAt_id' t).const_mul c) using 1; ring
  have h'_mono : MonotoneOn h' (Set.Ici (-T)) := monotoneOn_of_deriv_nonneg (convex_Ici (-T))
    (fun t _ ↦ (hh' t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hh' t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      rw [(hh' t).deriv]; exact sub_nonneg.mpr (Real.exp_le_exp.mpr (interior_subset ht))
  have h0 : (0 : ℝ) ∈ Set.Ici (-T) := Set.mem_Ici.mpr (by linarith)
  suffices 0 ≤ h x by dsimp [h, c] at this; linarith
  rcases le_total 0 x with hx0 | hx0
  · refine (by simp [h] : h 0 = 0) ▸ (monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hh t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hh t).deriv, ← (by simp [h'] : h' 0 = 0)]
        have ht0 : 0 ≤ t := interior_subset ht
        exact h'_mono h0 (Set.mem_Ici.mpr (by linarith)) ht0) (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr hx0) hx0
  · refine (by simp [h] : h 0 = 0) ▸ (antitoneOn_of_deriv_nonpos (convex_Icc (-T) 0)
      (fun t _ ↦ (hh t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hh t).deriv, ← (by simp [h'] : h' 0 = 0)]
        exact h'_mono (Set.mem_Ici.mpr (interior_subset ht).1) h0 (interior_subset ht).2)
      ⟨hx, hx0⟩ ⟨by linarith, le_rfl⟩ hx0

/-- Pointwise Poisson unit Bregman lower bound when `∀ k, -M ≤ η₀ k` and `‖δ‖₂ ≤ T`. -/
theorem bregmanUnitPois_ge_of_bdd {K : ℕ} {η₀ δ : Fin K → ℝ} {M T : ℝ} (hT : 0 ≤ T)
    (hη : ∀ k, -M ≤ η₀ k) (hδ : ‖WithLp.toLp 2 δ‖ ≤ T) :
    (Real.exp (-M - T) / 2) * ‖WithLp.toLp 2 δ‖ ^ 2 ≤
      ∑ k : Fin K, Real.exp (η₀ k) * (Real.exp (δ k) - 1 - δ k) := by
  rw [show ‖WithLp.toLp 2 δ‖ ^ 2 = ∑ k : Fin K, δ k ^ 2 by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs], Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hle := (PiLp.norm_apply_le (WithLp.toLp 2 δ) k).trans hδ; rw [Real.norm_eq_abs] at hle
  rw [show Real.exp (-M - T) / 2 * δ k ^ 2 = Real.exp (-M) * ((Real.exp (-T) / 2) * δ k ^ 2)
    by rw [show -M - T = -M + (-T) by ring, Real.exp_add]; ring]
  exact mul_le_mul (Real.exp_le_exp.mpr (hη k))
    (exp_sub_one_sub_ge_of_ge hT (abs_le.mp hle).1) (by positivity) (Real.exp_pos _).le

/-- Global truncated-quadratic Poisson unit Bregman lower bound for `r ∈ (0, R]`. -/
theorem bregmanUnitPois_ge_truncQuad {K : ℕ} {η₀ δ : Fin K → ℝ} {M R T₀ r : ℝ}
    (hT₀ : 0 ≤ T₀) (hr0 : 0 < r) (hrR : r ≤ R) (hη : ∀ k, -M ≤ η₀ k) :
    (Real.exp (-M - R * T₀) / 2) * r ^ 2 * truncQuad T₀ ‖WithLp.toLp 2 δ‖ ≤
      ∑ k : Fin K, Real.exp (η₀ k) * (Real.exp (r * δ k) - 1 - r * δ k) := by
  by_cases hle : ‖WithLp.toLp 2 δ‖ ≤ T₀
  · have hns : ‖WithLp.toLp 2 (r • δ)‖ = r * ‖WithLp.toLp 2 δ‖ := by
      rw [show WithLp.toLp 2 (r • δ) = r • WithLp.toLp 2 δ from rfl, norm_smul,
        Real.norm_of_nonneg hr0.le]
    have hlow := bregmanUnitPois_ge_of_bdd (mul_nonneg (hr0.le.trans hrR) hT₀) hη
      (hns ▸ mul_le_mul hrR hle (norm_nonneg _) (hr0.le.trans hrR))
    rw [hns] at hlow
    exact (mul_le_mul_of_nonneg_left (truncQuad_le_sq (norm_nonneg _)) (by positivity)).trans
      ((by ring : (Real.exp (-M - R * T₀) / 2) * r ^ 2 * ‖WithLp.toLp 2 δ‖ ^ 2 =
        (Real.exp (-M - R * T₀) / 2) * (r * ‖WithLp.toLp 2 δ‖) ^ 2) ▸ hlow)
  · rw [truncQuad_eq_zero_of_le (norm_nonneg _) (not_le.mp hle).le, mul_zero]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.exp_pos _).le
      (by linarith [Real.add_one_le_exp (r * δ k)])

/-- Shift invariance of the multinomial unit Bregman remainder under constant vector shifts. -/
theorem bregmanUnitMult_sub_const {K : ℕ} (hK : 0 < K) (η₀ δ : Fin K → ℝ) (c : ℝ) :
    Real.log (∑ k : Fin K, Real.exp (η₀ k + δ k)) - Real.log (∑ k : Fin K, Real.exp (η₀ k)) -
        softmaxProb η₀ ⬝ᵥ δ =
      Real.log (∑ k : Fin K, Real.exp (η₀ k + (δ k - c))) -
        Real.log (∑ k : Fin K, Real.exp (η₀ k)) - softmaxProb η₀ ⬝ᵥ (fun k ↦ δ k - c) := by
  have hS : 0 < ∑ k : Fin K, Real.exp (η₀ k + (δ k - c)) :=
    Finset.sum_pos (fun k _ ↦ Real.exp_pos _) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  rw [show (∑ k : Fin K, Real.exp (η₀ k + δ k)) =
      Real.exp c * ∑ k : Fin K, Real.exp (η₀ k + (δ k - c)) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [← Real.exp_add]; ring_nf,
    Real.log_mul (Real.exp_pos _).ne' hS.ne', Real.log_exp,
    show softmaxProb η₀ ⬝ᵥ δ = softmaxProb η₀ ⬝ᵥ (fun k ↦ δ k - c) + c by
      simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_softmaxProb hK,
        one_mul]; ring]; ring

private lemma bregmanUnitMult_lower_aux {K : ℕ} (hK : 0 < K) (η₀ δ : Fin K → ℝ) {c₀ : ℝ}
    (hc₀ : ∀ s ∈ Set.Icc (0 : ℝ) 1, c₀ ≤ ∑ k : Fin K, softmaxProb (η₀ + s • δ) k *
        (δ k - softmaxProb (η₀ + s • δ) ⬝ᵥ δ) ^ 2) :
    c₀ / 2 ≤ Real.log (∑ k : Fin K, Real.exp (η₀ k + δ k)) -
      Real.log (∑ k : Fin K, Real.exp (η₀ k)) - softmaxProb η₀ ⬝ᵥ δ := by
  let S : ℝ → ℝ := fun s ↦ ∑ k : Fin K, Real.exp (η₀ k + s * δ k)
  let S' : ℝ → ℝ := fun s ↦ ∑ k : Fin K, Real.exp (η₀ k + s * δ k) * δ k
  let φ : ℝ → ℝ := fun s ↦ Real.log (S s); let φ' : ℝ → ℝ := fun s ↦ softmaxProb (η₀ + s • δ) ⬝ᵥ δ
  let φ'' : ℝ → ℝ := fun s ↦ ∑ k : Fin K, softmaxProb (η₀ + s • δ) k * (δ k - φ' s) ^ 2
  have hS_pos : ∀ s, 0 < S s := fun s ↦
    Finset.sum_pos (fun k _ ↦ Real.exp_pos _) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hS_d : ∀ s, HasDerivAt S (S' s) s := fun s ↦ HasDerivAt.fun_sum fun k _ ↦ by
    convert (((hasDerivAt_id' s).mul_const (δ k)).const_add (η₀ k)).exp using 1; simp [mul_comm]
  have hφ_d : ∀ s, HasDerivAt φ (φ' s) s := fun s ↦ by
    convert (hS_d s).log (hS_pos s).ne' using 1
    simp only [φ', dotProduct, softmaxProb_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, S', S,
      div_eq_inv_mul, Finset.mul_sum, mul_assoc]
  have hπ_d : ∀ k s, HasDerivAt (fun t ↦ softmaxProb (η₀ + t • δ) k)
      (softmaxProb (η₀ + s • δ) k * (δ k - φ' s)) s := fun k s ↦ by
    have hS'_eq : S' s = S s * φ' s := by
      rw [show φ' s = S' s / S s by simp only [φ', dotProduct, softmaxProb_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← Finset.sum_div, S', S],
        mul_div_cancel₀ _ (hS_pos s).ne']
    convert (by convert (((hasDerivAt_id' s).mul_const (δ k)).const_add (η₀ k)).exp using 1; ring :
      HasDerivAt (fun t ↦ Real.exp (η₀ k + t * δ k)) (Real.exp (η₀ k + s * δ k) * δ k) s).fun_div
      (hS_d s) (hS_pos s).ne' using 1
    · ext t; simp [softmaxProb_apply, S]
    · simp only [softmaxProb_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, S] at *
      rw [hS'_eq]; have hne := (hS_pos s).ne'; field_simp
  have hφ'_d : ∀ s, HasDerivAt φ' (φ'' s) s := fun s ↦ by
    have horth : (∑ k : Fin K, softmaxProb (η₀ + s • δ) k * (δ k - φ' s)) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_softmaxProb hK, one_mul]
      change φ' s - φ' s = 0; ring
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ (hπ_d k s).mul_const (δ k)
    rw [show (fun t ↦ ∑ k, softmaxProb (η₀ + t • δ) k * δ k) = φ' by ext t; simp [φ', dotProduct]]
      at hsum
    convert hsum using 1
    rw [show φ'' s = φ'' s + (∑ k, softmaxProb (η₀ + s • δ) k * (δ k - φ' s)) * φ' s by
      rw [horth, zero_mul, add_zero], Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  let g : ℝ → ℝ := fun s ↦ φ s - φ 0 - φ' 0 * s - (c₀ / 2) * s ^ 2
  have hg : ∀ s, HasDerivAt g (φ' s - φ' 0 - c₀ * s) s := fun s ↦ by
    convert (((hφ_d s).fun_sub (hasDerivAt_const s (φ 0))).fun_sub
      ((hasDerivAt_id' s).const_mul (φ' 0))).fun_sub
      ((hasDerivAt_pow 2 s).const_mul (c₀ / 2)) using 1; simp; ring
  have hg01 := (monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun t _ ↦ (hg t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hg t).differentiableAt.differentiableWithinAt) fun s hs ↦ by
      rw [interior_Icc] at hs; rw [(hg s).deriv]
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ' φ'' hs.1
        (fun t _ ↦ (hφ'_d t).continuousAt.continuousWithinAt) (fun t _ ↦ hφ'_d t)
      have hc := hc₀ ξ ⟨hξ.1.le, hξ.2.le.trans hs.2.le⟩
      rw [sub_zero, eq_div_iff hs.1.ne'] at hslope; nlinarith [hs.1])
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  simp only [g, mul_zero, zero_mul, one_mul, zero_smul, add_zero, sub_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_one, one_pow, φ, S, φ'] at hg01
  linarith

/-- Nonnegativity of the multinomial unit Bregman remainder for arbitrary `η₀, δ`. -/
theorem bregmanUnitMult_nonneg {K : ℕ} (hK : 0 < K) (η₀ δ : Fin K → ℝ) :
    0 ≤ Real.log (∑ k : Fin K, Real.exp (η₀ k + δ k)) -
      Real.log (∑ k : Fin K, Real.exp (η₀ k)) - softmaxProb η₀ ⬝ᵥ δ := by
  simpa using bregmanUnitMult_lower_aux hK η₀ δ (c₀ := 0) fun s _ ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (softmaxProb_nonneg _ k) (sq_nonneg _)

/-- Pointwise multinomial unit Bregman lower bound when `‖η₀‖_∞ ≤ M` and
`‖identifiabilityProj K *ᵥ δ‖₂ ≤ T`. -/
theorem bregmanUnitMult_ge_of_bdd {K : ℕ} (hK : 0 < K) {η₀ δ : Fin K → ℝ} {M T : ℝ}
    (hη : ∀ k, |η₀ k| ≤ M) (hδ : ‖WithLp.toLp 2 (identifiabilityProj K *ᵥ δ)‖ ≤ T) :
    (1 / (2 * (K : ℝ))) * Real.exp (-2 * M - 2 * T) *
        ‖WithLp.toLp 2 (identifiabilityProj K *ᵥ δ)‖ ^ 2 ≤
      Real.log (∑ k : Fin K, Real.exp (η₀ k + δ k)) -
        Real.log (∑ k : Fin K, Real.exp (η₀ k)) - softmaxProb η₀ ⬝ᵥ δ := by
  rw [bregmanUnitMult_sub_const hK η₀ δ ((K : ℝ)⁻¹ * ∑ j : Fin K, δ j)]
  let δ_tilde := identifiabilityProj K *ᵥ δ
  have hδt : ∀ k, δ k - (K : ℝ)⁻¹ * ∑ j : Fin K, δ j = δ_tilde k := fun k ↦ by
    simp [δ_tilde, identifiabilityProj_mulVec_apply]
  simp_rw [hδt, show (fun k ↦ δ_tilde k) = δ_tilde from rfl]
  let c₀ : ℝ := (K : ℝ)⁻¹ * Real.exp (-2 * M - 2 * T) * ‖WithLp.toLp 2 δ_tilde‖ ^ 2
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [show (1 / (2 * (K : ℝ))) * Real.exp (-2 * M - 2 * T) *
      ‖WithLp.toLp 2 (identifiabilityProj K *ᵥ δ)‖ ^ 2 = c₀ / 2 by dsimp [c₀, δ_tilde]; ring]
  refine bregmanUnitMult_lower_aux hK η₀ δ_tilde fun s hs ↦ ?_
  have hbd : ∀ j : Fin K, |η₀ j + s * δ_tilde j| ≤ M + T := fun j ↦ by
    have h2 := (PiLp.norm_apply_le (WithLp.toLp 2 δ_tilde) j).trans hδ; rw [Real.norm_eq_abs] at h2
    refine (abs_add_le _ _).trans ?_; rw [abs_mul]
    linarith [hη j, mul_le_mul (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩) h2
      (abs_nonneg _) zero_le_one]
  have hπ_ge : ∀ k : Fin K,
      (K : ℝ)⁻¹ * Real.exp (-2 * M - 2 * T) ≤ softmaxProb (η₀ + s • δ_tilde) k := fun k ↦ by
    rw [softmaxProb_apply, show Real.exp (-2 * M - 2 * T) = Real.exp (-M - T) / Real.exp (M + T)
        by rw [← Real.exp_sub]; congr 1; ring, inv_mul_eq_div, div_div, mul_comm (Real.exp _) _]
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr
      (by simpa [Pi.add_apply, Pi.smul_apply] using (by linarith [(abs_le.mp (hbd k)).1])))
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hK⟩, Finset.mem_univ _⟩)
      ((Finset.sum_le_sum fun j _ ↦ Real.exp_le_exp.mpr
        (by simpa [Pi.add_apply, Pi.smul_apply] using (abs_le.mp (hbd j)).2)).trans_eq (by simp))
  have hsq_ge : ‖WithLp.toLp 2 δ_tilde‖ ^ 2 ≤
      ∑ k : Fin K, (δ_tilde k - softmaxProb (η₀ + s • δ_tilde) ⬝ᵥ δ_tilde) ^ 2 := by
    let c := softmaxProb (η₀ + s • δ_tilde) ⬝ᵥ δ_tilde
    have hexp : ∑ k : Fin K, (δ_tilde k - c) ^ 2 =
        (∑ k : Fin K, δ_tilde k ^ 2) - 2 * c * (∑ k : Fin K, δ_tilde k) + (K : ℝ) * c ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]; rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [show ‖WithLp.toLp 2 δ_tilde‖ ^ 2 = ∑ k : Fin K, δ_tilde k ^ 2 by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs], hexp,
      sum_identifiabilityProj_mulVec hK δ, mul_zero, sub_zero]
    exact le_add_of_nonneg_right (mul_nonneg hK_pos.le (sq_nonneg c))
  refine (mul_le_mul_of_nonneg_left hsq_ge (by positivity)).trans ?_; rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hπ_ge k) (sq_nonneg _)

/-- Global truncated-quadratic multinomial unit Bregman lower bound for `r ∈ (0, R]`. -/
theorem bregmanUnitMult_ge_truncQuad {K : ℕ} (hK : 0 < K) {η₀ δ : Fin K → ℝ} {M R T₀ r : ℝ}
    (hr0 : 0 < r) (hrR : r ≤ R) (hη : ∀ k, |η₀ k| ≤ M) :
    (2 * (K : ℝ))⁻¹ * Real.exp (-2 * M - 2 * R * T₀) * r ^ 2 *
        truncQuad T₀ ‖WithLp.toLp 2 (identifiabilityProj K *ᵥ δ)‖ ≤
      Real.log (∑ k : Fin K, Real.exp (η₀ k + r * δ k)) -
        Real.log (∑ k : Fin K, Real.exp (η₀ k)) - softmaxProb η₀ ⬝ᵥ (r • δ) := by
  by_cases hle : ‖WithLp.toLp 2 (identifiabilityProj K *ᵥ δ)‖ ≤ T₀
  · have hps : ‖WithLp.toLp 2 (identifiabilityProj K *ᵥ (r • δ))‖ =
        r * ‖WithLp.toLp 2 (identifiabilityProj K *ᵥ δ)‖ := by
      rw [Matrix.mulVec_smul, show WithLp.toLp 2 (r • (identifiabilityProj K *ᵥ δ)) =
        r • WithLp.toLp 2 (identifiabilityProj K *ᵥ δ) from rfl, norm_smul,
        Real.norm_of_nonneg hr0.le]
    have hlow := bregmanUnitMult_ge_of_bdd hK hη
      (hps ▸ mul_le_mul hrR hle (norm_nonneg _) (hr0.le.trans hrR))
    rw [hps] at hlow
    exact (mul_le_mul_of_nonneg_left (truncQuad_le_sq (norm_nonneg _)) (by positivity)).trans
      ((by rw [one_div]; ring_nf :
        (2 * (K : ℝ))⁻¹ * Real.exp (-2 * M - 2 * R * T₀) * r ^ 2 *
          ‖WithLp.toLp 2 (identifiabilityProj K *ᵥ δ)‖ ^ 2 =
        1 / (2 * (K : ℝ)) * Real.exp (-2 * M - 2 * (R * T₀)) *
          (r * ‖WithLp.toLp 2 (identifiabilityProj K *ᵥ δ)‖) ^ 2) ▸ hlow)
  · rw [truncQuad_eq_zero_of_le (norm_nonneg _) (not_le.mp hle).le, mul_zero]
    exact bregmanUnitMult_nonneg hK η₀ (r • δ)

end PointwiseLowerBounds

end Papers.arxiv_2410_04356
