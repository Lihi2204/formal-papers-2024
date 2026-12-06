module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongcun Song, Zimeng Wang, Xiaoming Yuan,
   Hangrui Yue, "A Single-Loop Stochastic Proximal Quasi-Newton Method for Large-Scale Nonsmooth
   Convex Optimization", arXiv:2409.16971, https://arxiv.org/abs/2409.16971 (Journal of Machine
   Learning Research, 2026). Original paper copyright (c) 2026 the author(s), licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_16971.VarianceReduction

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# SAGA Variance Reduction and Linear Convergence (arXiv:2409.16971)

SAGA stochastic gradient estimator (Eq. (4.28)), Proposition 4.9 (Section 4.3 of
`arxiv.tex`), and SAGA linear convergence corollaries from
Theorem 4.10 and Remark 4.11 (`m₁ = m₂ = 1`) in Song, Wang, Yuan,
and Yue (`arXiv:2409.16971v3`).

## Main declarations

* `Papers.arxiv_2409_16971.sagaGrad`, `sagaGrad_def`, `sagaRefUpdate`, `sagaRefUpdate_def`,
  `sagaRefUpdate_self`, `sagaRefUpdate_of_ne`, `sagaXi`, `sagaXi_def`, `sagaXi_nonneg`,
  `sagaIter`, `sagaIter_zero`, `sagaIter_succ`.
* `Papers.arxiv_2409_16971.saga_unbiased`, `saga_variance_bound`, `saga_xi_contraction`,
  `saga_hasVarianceReducedGrad`.
* `Papers.arxiv_2409_16971.saga_linear_convergence`, `saga_linear_convergence_identity`,
  `sagaIter_linear_convergence_identity`.

## Source correspondence (`arxiv.tex`)

* Section 4.3, Eq. (4.28): `sagaGrad`, `sagaRefUpdate`, `sagaXi`, `sagaIter`.
* Proposition 4.9, Eq. (4.29): `saga_unbiased`, `saga_variance_bound`,
  `saga_xi_contraction`, `saga_hasVarianceReducedGrad`.
* Theorem 4.10 and Remark 4.11 (`m₁ = m₂ = 1`) applied to SAGA:
  `saga_linear_convergence`, `saga_linear_convergence_identity`,
  `sagaIter_linear_convergence_identity` (`η ≤ m₁ / L` follows from `a = 4 * L ≥ L` via
  `stepsize_le_div_of_vr_condition`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Finset Gradient InnerProductSpace Matrix MatrixOrder NNReal
open scoped RealInnerProductSpace

namespace Papers.arxiv_2409_16971

/-! ### 1. SAGA Stochastic Gradient, Reference-Table Update, Auxiliary Sequence, and Iteration -/

section SAGADefs

variable {n : ℕ} {ι : Type*}

/-- SAGA stochastic gradient estimator
`g_comp i x - g_comp i (w i) + n⁻¹ • ∑ j, g_comp j (w j)`. -/
@[expose]
def sagaGrad (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (i : Fin n)
    (x : EuclideanSpace ℝ ι) (w : Fin n → EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  g_comp i x - g_comp i (w i) + (n : ℝ)⁻¹ • ∑ j : Fin n, g_comp j (w j)

theorem sagaGrad_def (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (i : Fin n)
    (x : EuclideanSpace ℝ ι) (w : Fin n → EuclideanSpace ℝ ι) :
    sagaGrad g_comp i x w =
      g_comp i x - g_comp i (w i) + (n : ℝ)⁻¹ • ∑ j : Fin n, g_comp j (w j) := rfl

/-- SAGA reference-table update replacing entry `i` with `x` and preserving all other entries. -/
@[expose]
def sagaRefUpdate (i : Fin n) (x : EuclideanSpace ℝ ι) (w : Fin n → EuclideanSpace ℝ ι) :
    Fin n → EuclideanSpace ℝ ι := Function.update w i x

theorem sagaRefUpdate_def (i : Fin n) (x : EuclideanSpace ℝ ι) (w : Fin n → EuclideanSpace ℝ ι) :
    sagaRefUpdate i x w = Function.update w i x := rfl

@[simp, grind =] theorem sagaRefUpdate_self (i : Fin n) (x : EuclideanSpace ℝ ι)
    (w : Fin n → EuclideanSpace ℝ ι) : sagaRefUpdate i x w i = x := by
  rw [sagaRefUpdate_def]; exact Function.update_self i x w

@[simp, grind =] theorem sagaRefUpdate_of_ne {i j : Fin n} (hji : j ≠ i)
    (x : EuclideanSpace ℝ ι) (w : Fin n → EuclideanSpace ℝ ι) : sagaRefUpdate i x w j = w j := by
  rw [sagaRefUpdate_def]; exact Function.update_of_ne hji x w

variable [Fintype ι]

/-- Auxiliary variance-reduction sequence `n⁻¹ * ∑ j, ‖g_comp j (w j) - g_comp j xStar‖ ^ 2`. -/
@[expose]
def sagaXi (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (xStar : EuclideanSpace ℝ ι) (w : Fin n → EuclideanSpace ℝ ι) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, ‖g_comp j (w j) - g_comp j xStar‖ ^ 2

theorem sagaXi_def (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (xStar : EuclideanSpace ℝ ι) (w : Fin n → EuclideanSpace ℝ ι) :
    sagaXi g_comp xStar w =
      (n : ℝ)⁻¹ * ∑ j : Fin n, ‖g_comp j (w j) - g_comp j xStar‖ ^ 2 := rfl

/-- Nonnegativity of the SAGA auxiliary functional `sagaXi`. -/
theorem sagaXi_nonneg (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (xStar : EuclideanSpace ℝ ι) (w : Fin n → EuclideanSpace ℝ ι) :
    0 ≤ sagaXi g_comp xStar w :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg n)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

variable [DecidableEq ι]

/-- Constructive SAGA proximal quasi-Newton iterate recurrence `(x_k, w_k)` initialized at
`w_0 j = x_0` and updated by the scaled proximal step with `sagaGrad` and `sagaRefUpdate`. -/
@[expose]
def sagaIter {Ω : Type*} (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (h : EuclideanSpace ℝ ι → EReal) (B : ℕ → Ω → Matrix ι ι ℝ) (η : ℝ)
    (i : ℕ → Ω → Fin n) (x₀ : Ω → EuclideanSpace ℝ ι) :
    ℕ → Ω → EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι)
  | 0, ω => (x₀ ω, fun _ ↦ x₀ ω)
  | k + 1, ω =>
      let prev := sagaIter g_comp h B η i x₀ k ω
      (scaledProx (B k ω) η h
          (prev.1 - η • (B k ω)⁻¹.toEuclideanLin (sagaGrad g_comp (i k ω) prev.1 prev.2)),
        sagaRefUpdate (i k ω) prev.1 prev.2)

@[simp, grind =] theorem sagaIter_zero {Ω : Type*}
    (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h : EuclideanSpace ℝ ι → EReal)
    (B : ℕ → Ω → Matrix ι ι ℝ) (η : ℝ) (i : ℕ → Ω → Fin n) (x₀ : Ω → EuclideanSpace ℝ ι)
    (ω : Ω) : sagaIter g_comp h B η i x₀ 0 ω = (x₀ ω, fun _ ↦ x₀ ω) := rfl

@[simp, grind =] theorem sagaIter_succ {Ω : Type*}
    (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h : EuclideanSpace ℝ ι → EReal)
    (B : ℕ → Ω → Matrix ι ι ℝ) (η : ℝ) (i : ℕ → Ω → Fin n) (x₀ : Ω → EuclideanSpace ℝ ι)
    (k : ℕ) (ω : Ω) :
    sagaIter g_comp h B η i x₀ (k + 1) ω =
      (scaledProx (B k ω) η h
          ((sagaIter g_comp h B η i x₀ k ω).1 -
            η • (B k ω)⁻¹.toEuclideanLin
              (sagaGrad g_comp (i k ω) (sagaIter g_comp h B η i x₀ k ω).1
                (sagaIter g_comp h B η i x₀ k ω).2)),
        sagaRefUpdate (i k ω) (sagaIter g_comp h B η i x₀ k ω).1
          (sagaIter g_comp h B η i x₀ k ω).2) := rfl

end SAGADefs

/-! ### 2. Unbiasedness, Conditional Variance Bound, and Auxiliary Contraction -/

section SAGAProperties

variable {n : ℕ} {Ω : Type*} {ι : Type*} [Fintype ι]

private lemma continuous_grad_of_smooth {L : ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hL : 0 < L)
    (hsm : TauCeti.HasLipschitzGrad L f g) : Continuous g :=
  (LipschitzWith.of_dist_le_mul (K := ⟨L, hL.le⟩) fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact hsm.lipschitz u v).continuous

private lemma integrable_comp_fin {E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω}
    {μP : Measure Ω} {i : Ω → Fin n} (hi : Measurable i) {F : Fin n → Ω → E}
    (hF : ∀ j, Integrable (F j) μP) : Integrable (fun ω ↦ F (i ω) ω) μP := by
  rw [show (fun ω ↦ F (i ω) ω) = ∑ j : Fin n, (i ⁻¹' ({j} : Set (Fin n))).indicator (F j) by
    ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (i ω)]
    · simp
    · intro j _ hne; simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ (i ω)) hmem]
  exact integrable_finsetSum' Finset.univ fun j _ ↦
    (hF j).indicator (hi (measurableSet_singleton j))

private lemma integrable_of_norm_sub_sq {E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω}
    {μP : Measure Ω} [IsProbabilityMeasure μP] {f : Ω → E} {c : E}
    (hf_meas : AEStronglyMeasurable f μP) (hsq : Integrable (fun ω ↦ ‖f ω - c‖ ^ 2) μP) :
    Integrable f μP := by
  refine (hsq.add (integrable_const (1 + ‖c‖))).mono' hf_meas (Eventually.of_forall fun ω ↦ ?_)
  have htri : ‖f ω‖ ≤ ‖f ω - c‖ + ‖c‖ := by
    simpa only [sub_add_cancel] using norm_add_le (f ω - c) c
  dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (‖f ω - c‖ - 1)]

omit [Fintype ι] in
private lemma integrable_refUpdate_step {mΩ : MeasurableSpace Ω} {μP : Measure Ω}
    {i : Ω → Fin n} (hi : Measurable i) {x : Ω → EuclideanSpace ℝ ι}
    {w : Ω → Fin n → EuclideanSpace ℝ ι} {φ : Fin n → EuclideanSpace ℝ ι → ℝ} (j : Fin n)
    (hx : Integrable (fun ω ↦ φ j (x ω)) μP) (hw : Integrable (fun ω ↦ φ j (w ω j)) μP) :
    Integrable (fun ω ↦ φ j (sagaRefUpdate (i ω) (x ω) (w ω) j)) μP := by
  rw [show (fun ω ↦ φ j (sagaRefUpdate (i ω) (x ω) (w ω) j)) =
      (i ⁻¹' ({j} : Set (Fin n))).indicator (fun ω ↦ φ j (x ω)) +
      (i ⁻¹' ({j} : Set (Fin n)))ᶜ.indicator (fun ω ↦ φ j (w ω j)) by
    ext ω; simp only [Pi.add_apply]; by_cases hji : j = i ω
    · subst hji; simp
    · simp [sagaRefUpdate_of_ne hji, Ne.symm hji]]
  exact (hx.indicator (hi (measurableSet_singleton j))).add
    (hw.indicator (hi (measurableSet_singleton j)).compl)

private lemma avg_norm_sagaGrad_sub_avgGrad_sq_le [NeZero n]
    (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x xStar : EuclideanSpace ℝ ι) (w : Fin n → EuclideanSpace ℝ ι) :
    (n : ℝ)⁻¹ * ∑ j : Fin n, ‖sagaGrad g_comp j x w - avgGrad g_comp x‖ ^ 2 ≤
      2 * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖g_comp j x - g_comp j xStar‖ ^ 2) +
        2 * sagaXi g_comp xStar w := by
  let u : Fin n → EuclideanSpace ℝ ι := fun j ↦ g_comp j x - g_comp j (w j)
  have hrew : ∀ j, sagaGrad g_comp j x w - avgGrad g_comp x = u j - (n : ℝ)⁻¹ • ∑ l, u l :=
    fun j ↦ by simp only [sagaGrad_def, avgGrad_def, u, Finset.sum_sub_distrib, smul_sub]; abel
  simp_rw [hrew]; refine (avg_norm_sub_avg_sq_le u).trans ?_
  have hsum : (n : ℝ)⁻¹ * ∑ j : Fin n, ‖u j‖ ^ 2 ≤
      (n : ℝ)⁻¹ * ∑ j : Fin n,
        (2 * ‖g_comp j x - g_comp j xStar‖ ^ 2 + 2 * ‖g_comp j (w j) - g_comp j xStar‖ ^ 2) := by
    refine mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun j _ ↦ ?_) (inv_nonneg.2 (Nat.cast_nonneg n))
    rw [show u j = (g_comp j x - g_comp j xStar) - (g_comp j (w j) - g_comp j xStar) by
      simp only [u]; abel]
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      (norm_sub_le (g_comp j x - g_comp j xStar) (g_comp j (w j) - g_comp j xStar)) 2
    nlinarith [sq_nonneg (‖g_comp j x - g_comp j xStar‖ - ‖g_comp j (w j) - g_comp j xStar‖)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  rw [sagaXi_def]; linarith

private lemma norm_sagaGrad_sub_avgGrad_sq_le [NeZero n]
    (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (j : Fin n) (x xStar : EuclideanSpace ℝ ι) (w : Fin n → EuclideanSpace ℝ ι) :
    ‖sagaGrad g_comp j x w - avgGrad g_comp x‖ ^ 2 ≤
      ∑ l : Fin n,
        (2 * ‖g_comp l x - g_comp l xStar‖ ^ 2 + 2 * ‖g_comp l (w l) - g_comp l xStar‖ ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (NeZero.pos n)
  have hsingle := Finset.single_le_sum
    (f := fun l ↦ ‖sagaGrad g_comp l x w - avgGrad g_comp x‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hmul := mul_le_mul_of_nonneg_left (avg_norm_sagaGrad_sub_avgGrad_sq_le g_comp x xStar w)
    hn_pos.le
  rw [sagaXi_def, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at hmul
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hrhs : (n : ℝ) * (2 * ((n : ℝ)⁻¹ * ∑ l : Fin n, ‖g_comp l x - g_comp l xStar‖ ^ 2) +
        2 * ((n : ℝ)⁻¹ * ∑ l : Fin n, ‖g_comp l (w l) - g_comp l xStar‖ ^ 2)) =
      2 * ∑ l : Fin n, ‖g_comp l x - g_comp l xStar‖ ^ 2 +
        2 * ∑ l : Fin n, ‖g_comp l (w l) - g_comp l xStar‖ ^ 2 := by field_simp [hn_pos.ne']
  linarith

private lemma avg_sagaXi_refUpdate [NeZero n]
    (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (x xStar : EuclideanSpace ℝ ι) (w : Fin n → EuclideanSpace ℝ ι) :
    (n : ℝ)⁻¹ * ∑ k : Fin n, sagaXi g_comp xStar (sagaRefUpdate k x w) =
      (1 - (n : ℝ)⁻¹) * sagaXi g_comp xStar w +
        (n : ℝ)⁻¹ * ((n : ℝ)⁻¹ * ∑ j : Fin n, ‖g_comp j x - g_comp j xStar‖ ^ 2) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  simp only [sagaXi_def, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hinner : ∀ j : Fin n, ∑ k : Fin n, ‖g_comp j (sagaRefUpdate k x w j) - g_comp j xStar‖ ^ 2 =
      ((n : ℝ) - 1) * ‖g_comp j (w j) - g_comp j xStar‖ ^ 2 +
        ‖g_comp j x - g_comp j xStar‖ ^ 2 := fun j ↦ by
    have hsplit : ∀ k : Fin n, ‖g_comp j (sagaRefUpdate k x w j) - g_comp j xStar‖ ^ 2 =
        ‖g_comp j (w j) - g_comp j xStar‖ ^ 2 + if k = j then
          ‖g_comp j x - g_comp j xStar‖ ^ 2 - ‖g_comp j (w j) - g_comp j xStar‖ ^ 2 else 0 :=
      fun k ↦ by
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [sagaRefUpdate_of_ne (Ne.symm hkj), hkj]
    simp_rw [hsplit]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  simp_rw [hinner, Finset.sum_add_distrib, ← Finset.mul_sum]; field_simp [hn]

private lemma stronglyMeasurable_sagaGrad_sub_avgGrad {m : MeasurableSpace Ω}
    {g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {x : Ω → EuclideanSpace ℝ ι} {w : Ω → Fin n → EuclideanSpace ℝ ι}
    (hgx_meas : ∀ j, StronglyMeasurable[m] (fun ω ↦ g_comp j (x ω)))
    (hgw_meas : ∀ j, StronglyMeasurable[m] (fun ω ↦ g_comp j (w ω j))) (j : Fin n) :
    StronglyMeasurable[m]
      (fun ω ↦ ‖sagaGrad g_comp j (x ω) (w ω) - avgGrad g_comp (x ω)‖ ^ 2) :=
  ((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable <|
    (((hgx_meas j).fun_sub (hgw_meas j)).fun_add
      ((Finset.stronglyMeasurable_fun_sum Finset.univ fun l _ ↦
        hgw_meas l).fun_const_smul _)).fun_sub
      ((Finset.stronglyMeasurable_fun_sum Finset.univ fun l _ ↦ hgx_meas l).fun_const_smul _)

private lemma integrable_sagaGrad_sub_avgGrad_sq [NeZero n] {m mΩ : MeasurableSpace Ω}
    {μP : Measure Ω} (hm : m ≤ mΩ) {g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {xStar : EuclideanSpace ℝ ι} {x : Ω → EuclideanSpace ℝ ι}
    {w : Ω → Fin n → EuclideanSpace ℝ ι}
    (hgx_meas : ∀ j, StronglyMeasurable[m] (fun ω ↦ g_comp j (x ω)))
    (hgw_meas : ∀ j, StronglyMeasurable[m] (fun ω ↦ g_comp j (w ω j)))
    (hx_sq : ∀ j, Integrable (fun ω ↦ ‖g_comp j (x ω) - g_comp j xStar‖ ^ 2) μP)
    (hw_sq : ∀ j, Integrable (fun ω ↦ ‖g_comp j (w ω j) - g_comp j xStar‖ ^ 2) μP) (j : Fin n) :
    Integrable (fun ω ↦ ‖sagaGrad g_comp j (x ω) (w ω) - avgGrad g_comp (x ω)‖ ^ 2) μP :=
  (integrable_finsetSum Finset.univ fun l _ ↦
    ((hx_sq l).const_mul 2).fun_add ((hw_sq l).const_mul 2)).mono'
    ((stronglyMeasurable_sagaGrad_sub_avgGrad hgx_meas hgw_meas j).mono hm).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_sagaGrad_sub_avgGrad_sq_le g_comp j (x ω) xStar (w ω))

/-- Conditional unbiasedness of the SAGA stochastic gradient estimator under uniform independent
index sampling. -/
theorem saga_unbiased [NeZero n] {m mΩ : MeasurableSpace Ω} {μP : Measure Ω}
    [IsProbabilityMeasure μP] (hm : m ≤ mΩ)
    {g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {i : Ω → Fin n}
    {x : Ω → EuclideanSpace ℝ ι} {w : Ω → Fin n → EuclideanSpace ℝ ι}
    (hi : Measurable i) (hind : Indep (MeasurableSpace.comap i inferInstance) m μP)
    (hunif : ∀ j : Fin n, μP (i ⁻¹' {j}) = (n : ENNReal)⁻¹)
    (hgx_meas : ∀ j, StronglyMeasurable[m] (fun ω ↦ g_comp j (x ω)))
    (hgw_meas : ∀ j, StronglyMeasurable[m] (fun ω ↦ g_comp j (w ω j)))
    (hgx_int : ∀ j, Integrable (fun ω ↦ g_comp j (x ω)) μP)
    (hgw_int : ∀ j, Integrable (fun ω ↦ g_comp j (w ω j)) μP) :
    μP[fun ω ↦ sagaGrad g_comp (i ω) (x ω) (w ω) | m] =ᵐ[μP] fun ω ↦ avgGrad g_comp (x ω) := by
  have hsum_m : StronglyMeasurable[m] (fun ω ↦ (n : ℝ)⁻¹ • ∑ l : Fin n, g_comp l (w ω l)) :=
    (Finset.stronglyMeasurable_fun_sum Finset.univ fun l _ ↦ hgw_meas l).fun_const_smul _
  have hsum_i : Integrable (fun ω ↦ (n : ℝ)⁻¹ • ∑ l : Fin n, g_comp l (w ω l)) μP :=
    (integrable_finsetSum Finset.univ fun l _ ↦ hgw_int l).fun_smul _
  refine (condExp_indep_uniform hm hi hind hunif (g := fun j ω ↦ sagaGrad g_comp j (x ω) (w ω))
    (fun j ↦ ((hgx_meas j).fun_sub (hgw_meas j)).fun_add hsum_m)
    (fun j ↦ ((hgx_int j).sub (hgw_int j)).add hsum_i)).trans (Eventually.of_forall fun ω ↦ ?_)
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  simp only [sagaGrad_def, avgGrad_def, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ n, smul_smul, mul_inv_cancel₀ hn, one_smul, sub_add_cancel]

/-- Conditional variance bound for the SAGA stochastic gradient estimator under convex `L`-smooth
components. -/
theorem saga_variance_bound [NeZero n] {m mΩ : MeasurableSpace Ω} {μP : Measure Ω}
    [IsProbabilityMeasure μP] (hm : m ≤ mΩ) {L : ℝ} (hL : 0 < L)
    {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    {g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {h : EuclideanSpace ℝ ι → EReal} {xStar : EuclideanSpace ℝ ι}
    (hf_conv : ∀ j, ConvexOn ℝ Set.univ (f_comp j))
    (hf_smooth : ∀ j, TauCeti.HasLipschitzGrad L (f_comp j) (g_comp j))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    {i : Ω → Fin n} {x : Ω → EuclideanSpace ℝ ι} {w : Ω → Fin n → EuclideanSpace ℝ ι}
    (hi : Measurable i) (hind : Indep (MeasurableSpace.comap i inferInstance) m μP)
    (hunif : ∀ j : Fin n, μP (i ⁻¹' {j}) = (n : ENNReal)⁻¹)
    (hx_meas : StronglyMeasurable[m] x) (hw_meas : ∀ j, StronglyMeasurable[m] (fun ω ↦ w ω j))
    (hx_top : ∀ ω, h (x ω) ≠ ⊤)
    (hx_sq : ∀ j, Integrable (fun ω ↦ ‖g_comp j (x ω) - g_comp j xStar‖ ^ 2) μP)
    (hw_sq : ∀ j, Integrable (fun ω ↦ ‖g_comp j (w ω j) - g_comp j xStar‖ ^ 2) μP) :
    μP[fun ω ↦ ‖sagaGrad g_comp (i ω) (x ω) (w ω) - avgGrad g_comp (x ω)‖ ^ 2 | m] ≤ᵐ[μP]
      fun ω ↦ 4 * L * ((compositeObj (avgObj f_comp) h (x ω)).toReal -
          (compositeObj (avgObj f_comp) h xStar).toReal) +
        2 * sagaXi g_comp xStar (w ω) := by
  have hgx_m : ∀ j, StronglyMeasurable[m] (fun ω ↦ g_comp j (x ω)) := fun j ↦
    (continuous_grad_of_smooth hL (hf_smooth j)).comp_stronglyMeasurable hx_meas
  have hgw_m : ∀ j, StronglyMeasurable[m] (fun ω ↦ g_comp j (w ω j)) := fun j ↦
    (continuous_grad_of_smooth hL (hf_smooth j)).comp_stronglyMeasurable (hw_meas j)
  filter_upwards [condExp_indep_uniform hm hi hind hunif
    (g := fun j ω ↦ ‖sagaGrad g_comp j (x ω) (w ω) - avgGrad g_comp (x ω)‖ ^ 2)
    (stronglyMeasurable_sagaGrad_sub_avgGrad hgx_m hgw_m)
    (integrable_sagaGrad_sub_avgGrad_sq hm hgx_m hgw_m hx_sq hw_sq)] with ω hω
  rw [hω, smul_eq_mul]
  linarith [avg_norm_sagaGrad_sub_avgGrad_sq_le g_comp (x ω) xStar (w ω),
    avg_norm_grad_sub_sq_le hL hf_conv hf_smooth hh_prop hh_conv hmin (hx_top ω)]

/-- One-step conditional contraction of the SAGA auxiliary functional `sagaXi` under the uniform
reference-table update `sagaRefUpdate`. -/
theorem saga_xi_contraction [NeZero n] {m mΩ : MeasurableSpace Ω} {μP : Measure Ω}
    [IsProbabilityMeasure μP] (hm : m ≤ mΩ) {L : ℝ} (hL : 0 < L)
    {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    {g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {h : EuclideanSpace ℝ ι → EReal} {xStar : EuclideanSpace ℝ ι}
    (hf_conv : ∀ j, ConvexOn ℝ Set.univ (f_comp j))
    (hf_smooth : ∀ j, TauCeti.HasLipschitzGrad L (f_comp j) (g_comp j))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    {i : Ω → Fin n} {x : Ω → EuclideanSpace ℝ ι} {w : Ω → Fin n → EuclideanSpace ℝ ι}
    (hi : Measurable i) (hind : Indep (MeasurableSpace.comap i inferInstance) m μP)
    (hunif : ∀ j : Fin n, μP (i ⁻¹' {j}) = (n : ENNReal)⁻¹)
    (hx_meas : StronglyMeasurable[m] x) (hw_meas : ∀ j, StronglyMeasurable[m] (fun ω ↦ w ω j))
    (hx_top : ∀ ω, h (x ω) ≠ ⊤)
    (hx_sq : ∀ j, Integrable (fun ω ↦ ‖g_comp j (x ω) - g_comp j xStar‖ ^ 2) μP)
    (hw_sq : ∀ j, Integrable (fun ω ↦ ‖g_comp j (w ω j) - g_comp j xStar‖ ^ 2) μP) :
    μP[fun ω ↦ sagaXi g_comp xStar (sagaRefUpdate (i ω) (x ω) (w ω)) | m] ≤ᵐ[μP]
      fun ω ↦ (1 - (n : ℝ)⁻¹) * sagaXi g_comp xStar (w ω) +
        (2 * L / n) * ((compositeObj (avgObj f_comp) h (x ω)).toReal -
          (compositeObj (avgObj f_comp) h xStar).toReal) := by
  filter_upwards [condExp_indep_uniform hm hi hind hunif
    (g := fun k ω ↦ sagaXi g_comp xStar (sagaRefUpdate k (x ω) (w ω)))
    (fun k ↦ (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ by
      by_cases hjk : j = k
      · subst hjk
        simpa only [sagaRefUpdate_self, Function.comp_apply] using
          ((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable
            (((continuous_grad_of_smooth hL (hf_smooth j)).comp_stronglyMeasurable hx_meas).fun_sub
              stronglyMeasurable_const)
      · simpa only [sagaRefUpdate_of_ne hjk, Function.comp_apply] using
          ((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable
            (((continuous_grad_of_smooth hL (hf_smooth j)).comp_stronglyMeasurable
              (hw_meas j)).fun_sub stronglyMeasurable_const)).const_mul _)
    (fun k ↦ (integrable_finsetSum Finset.univ fun j _ ↦ by
      by_cases hjk : j = k
      · subst hjk; simpa only [sagaRefUpdate_self] using hx_sq j
      · simpa only [sagaRefUpdate_of_ne hjk] using hw_sq j).const_mul _)] with ω hω
  rw [hω, smul_eq_mul, avg_sagaXi_refUpdate]
  have hmul := mul_le_mul_of_nonneg_left
    (avg_norm_grad_sub_sq_le hL hf_conv hf_smooth hh_prop hh_conv hmin (hx_top ω))
    (inv_nonneg.2 (Nat.cast_nonneg n))
  linarith [show (n : ℝ)⁻¹ * (2 * L * ((compositeObj (avgObj f_comp) h (x ω)).toReal -
      (compositeObj (avgObj f_comp) h xStar).toReal)) =
    (2 * L / n) * ((compositeObj (avgObj f_comp) h (x ω)).toReal -
      (compositeObj (avgObj f_comp) h xStar).toReal) by ring]

/-- The SAGA stochastic gradient sequence satisfies `HasVarianceReducedGrad` with constants
`a = 4 * L`, `b = 2`, `c = 2 * L / n`, `γ = n⁻¹`, and auxiliary sequence `sagaXi`. -/
theorem saga_hasVarianceReducedGrad [NeZero n] {mΩ : MeasurableSpace Ω} {μP : Measure Ω}
    [IsProbabilityMeasure μP] {ℱ : Filtration ℕ mΩ} {L : ℝ} (hL : 0 < L)
    {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    {g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {h : EuclideanSpace ℝ ι → EReal} {xStar : EuclideanSpace ℝ ι}
    (hf_conv : ∀ j, ConvexOn ℝ Set.univ (f_comp j))
    (hf_smooth : ∀ j, TauCeti.HasLipschitzGrad L (f_comp j) (g_comp j))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    {i : ℕ → Ω → Fin n} {x v : ℕ → Ω → EuclideanSpace ℝ ι}
    {w : ℕ → Ω → Fin n → EuclideanSpace ℝ ι} (hi_meas : ∀ k, Measurable (i k))
    (hi_indep : ∀ k, Indep (MeasurableSpace.comap (i k) inferInstance) (ℱ k) μP)
    (hi_unif : ∀ k (j : Fin n), μP (i k ⁻¹' {j}) = (n : ENNReal)⁻¹)
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hw_meas : ∀ k j, StronglyMeasurable[ℱ k] (fun ω ↦ w k ω j))
    (hv_eq : ∀ k ω, v k ω = sagaGrad g_comp (i k ω) (x k ω) (w k ω))
    (hw_upd : ∀ k ω, w (k + 1) ω = sagaRefUpdate (i k ω) (x k ω) (w k ω))
    (hx_top : ∀ k ω, h (x k ω) ≠ ⊤)
    (hx_sq : ∀ k j, Integrable (fun ω ↦ ‖g_comp j (x k ω) - g_comp j xStar‖ ^ 2) μP)
    (hw₀_sq : ∀ j, Integrable (fun ω ↦ ‖g_comp j (w 0 ω j) - g_comp j xStar‖ ^ 2) μP)
    (hF_int : ∀ k, Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x k ω)).toReal) μP) :
    HasVarianceReducedGrad μP ℱ (avgObj f_comp) (avgGrad g_comp) h xStar x v
      (fun k ω ↦ sagaXi g_comp xStar (w k ω)) (4 * L) 2 (2 * L / n) (n : ℝ)⁻¹ := by
  have hw_sq : ∀ k j, Integrable (fun ω ↦ ‖g_comp j (w k ω j) - g_comp j xStar‖ ^ 2) μP := by
    intro k; induction k with
    | zero => exact hw₀_sq
    | succ k ih =>
      intro j
      simpa only [hw_upd k] using integrable_refUpdate_step (hi_meas k)
        (φ := fun l z ↦ ‖g_comp l z - g_comp l xStar‖ ^ 2) j (hx_sq k j) (ih j)
  have hgx_m : ∀ k j, StronglyMeasurable[ℱ k] (fun ω ↦ g_comp j (x k ω)) := fun k j ↦
    (continuous_grad_of_smooth hL (hf_smooth j)).comp_stronglyMeasurable (hx_meas k)
  have hgw_m : ∀ k j, StronglyMeasurable[ℱ k] (fun ω ↦ g_comp j (w k ω j)) := fun k j ↦
    (continuous_grad_of_smooth hL (hf_smooth j)).comp_stronglyMeasurable (hw_meas k j)
  have hgx_i : ∀ k j, Integrable (fun ω ↦ g_comp j (x k ω)) μP := fun k j ↦
    integrable_of_norm_sub_sq ((hgx_m k j).mono (ℱ.le k)).aestronglyMeasurable (hx_sq k j)
  have hgw_i : ∀ k j, Integrable (fun ω ↦ g_comp j (w k ω j)) μP := fun k j ↦
    integrable_of_norm_sub_sq ((hgw_m k j).mono (ℱ.le k)).aestronglyMeasurable (hw_sq k j)
  refine hasVarianceReducedGrad_iff.2 ⟨by positivity, by norm_num, by positivity,
    inv_pos.2 (Nat.cast_pos.2 (NeZero.pos n)),
    inv_le_one_of_one_le₀ (Nat.one_le_cast.2 NeZero.one_le),
    fun k ω ↦ sagaXi_nonneg g_comp xStar (w k ω),
    fun k ↦ ⟨hx_meas k, (Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      ((continuous_pow 2).comp continuous_norm).comp_stronglyMeasurable
        ((hgw_m k j).fun_sub stronglyMeasurable_const)).const_mul _⟩,
    fun k ↦ ⟨by
      rw [show v k = fun ω ↦ sagaGrad g_comp (i k ω) (x k ω) (w k ω) from funext (hv_eq k)]
      exact integrable_comp_fin (hi_meas k) (F := fun j ω ↦ sagaGrad g_comp j (x k ω) (w k ω))
        fun j ↦ ((hgx_i k j).sub (hgw_i k j)).add
          ((integrable_finsetSum Finset.univ fun l _ ↦ hgw_i k l).fun_smul _),
      (integrable_finsetSum Finset.univ fun l _ ↦ hgx_i k l).fun_smul _, by
      rw [show (fun ω ↦ ‖v k ω - avgGrad g_comp (x k ω)‖ ^ 2) =
        fun ω ↦ ‖sagaGrad g_comp (i k ω) (x k ω) (w k ω) - avgGrad g_comp (x k ω)‖ ^ 2 from
        funext fun ω ↦ by rw [hv_eq k ω]]
      exact integrable_comp_fin (hi_meas k)
        (F := fun j ω ↦ ‖sagaGrad g_comp j (x k ω) (w k ω) - avgGrad g_comp (x k ω)‖ ^ 2)
        (integrable_sagaGrad_sub_avgGrad_sq (ℱ.le k) (hgx_m k) (hgw_m k) (hx_sq k) (hw_sq k)),
      (integrable_finsetSum Finset.univ fun j _ ↦ hw_sq k j).const_mul _, hF_int k⟩,
    fun k ↦ by
      rw [show v k = fun ω ↦ sagaGrad g_comp (i k ω) (x k ω) (w k ω) from funext (hv_eq k)]
      exact saga_unbiased (ℱ.le k) (hi_meas k) (hi_indep k) (hi_unif k)
        (hgx_m k) (hgw_m k) (hgx_i k) (hgw_i k),
    fun k ↦ by
      rw [show (fun ω ↦ ‖v k ω - avgGrad g_comp (x k ω)‖ ^ 2) =
        fun ω ↦ ‖sagaGrad g_comp (i k ω) (x k ω) (w k ω) - avgGrad g_comp (x k ω)‖ ^ 2 from
        funext fun ω ↦ by rw [hv_eq k ω]]
      exact saga_variance_bound (ℱ.le k) hL hf_conv hf_smooth hh_prop hh_conv hmin
        (hi_meas k) (hi_indep k) (hi_unif k) (hx_meas k) (hw_meas k) (hx_top k) (hx_sq k) (hw_sq k),
    fun k ↦ by
      rw [show (fun ω ↦ sagaXi g_comp xStar (w (k + 1) ω)) =
        fun ω ↦ sagaXi g_comp xStar (sagaRefUpdate (i k ω) (x k ω) (w k ω)) from
        funext fun ω ↦ by rw [hw_upd k ω]]
      exact saga_xi_contraction (ℱ.le k) hL hf_conv hf_smooth hh_prop hh_conv hmin (hi_meas k)
        (hi_indep k) (hi_unif k) (hx_meas k) (hw_meas k) (hx_top k) (hx_sq k) (hw_sq k)⟩

end SAGAProperties

/-! ### 3. Linear Convergence Corollaries for Proximal Quasi-Newton SAGA -/

section SAGAConvergence

variable {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private lemma posDef_of_smul_one_le' {m₁ : ℝ} {B : Matrix ι ι ℝ} (hm₁ : 0 < m₁)
    (hm₁B : m₁ • (1 : Matrix ι ι ℝ) ≤ B) : B.PosDef := by
  rw [show B = (B - m₁ • (1 : Matrix ι ι ℝ)) + m₁ • (1 : Matrix ι ι ℝ) by abel]
  exact Matrix.PosDef.posSemidef_add (Matrix.le_iff.1 hm₁B) (Matrix.PosDef.one.smul hm₁)

private lemma weightedNorm_sq_le_smul_of_loewner' {m₂ : ℝ} {B : Matrix ι ι ℝ} (hB : B.PosSemidef)
    (hBm₂ : B ≤ m₂ • (1 : Matrix ι ι ℝ)) (u : EuclideanSpace ℝ ι) :
    Matrix.weightedNorm B u ^ 2 ≤ m₂ * ‖u‖ ^ 2 := by
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.1 (Matrix.le_iff.1 hBm₂)).2 u.ofLp
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at hq
  have hinner : ⟪u, B.toEuclideanLin u⟫_ℝ = u.ofLp ⬝ᵥ (B *ᵥ u.ofLp) := by
    simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, RCLike.inner_apply,
      conj_trivial, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [Matrix.weightedNorm_sq_of_posSemidef hB, hinner, ← real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_eq_star_dotProduct]; simpa only [star_trivial] using hq

private lemma saga_vr_of_boundedHessian [NeZero n] {μP : Measure Ω} [IsProbabilityMeasure μP]
    {ℱ : Filtration ℕ mΩ} {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    {h : EuclideanSpace ℝ ι → EReal} {xStar : EuclideanSpace ℝ ι}
    {B : ℕ → Ω → Matrix ι ι ℝ} {i : ℕ → Ω → Fin n} {x : ℕ → Ω → EuclideanSpace ℝ ι}
    {w : ℕ → Ω → Fin n → EuclideanSpace ℝ ι} {μ L m₁ m₂ η : ℝ}
    (hH : HasBoundedSubsampleHessian f_comp μ L) (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hη : 0 < η) (hηL : η ≤ m₁ / L)
    (hB_bounds : ∀ k ω, m₁ • (1 : Matrix ι ι ℝ) ≤ B k ω ∧ B k ω ≤ m₂ • (1 : Matrix ι ι ℝ))
    (hi_meas : ∀ k, Measurable (i k))
    (hi_indep : ∀ k, Indep (MeasurableSpace.comap (i k) inferInstance) (ℱ k) μP)
    (hi_unif : ∀ k (j : Fin n), μP (i k ⁻¹' {j}) = (n : ENNReal)⁻¹)
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hw_meas : ∀ k j, StronglyMeasurable[ℱ k] (fun ω ↦ w k ω j))
    (hstep : ∀ k ω, x (k + 1) ω = scaledProx (B k ω) η h
      (x k ω - η • (B k ω)⁻¹.toEuclideanLin
        (sagaGrad (fun j ↦ gradient (f_comp j)) (i k ω) (x k ω) (w k ω))))
    (hw_upd : ∀ k ω, w (k + 1) ω = sagaRefUpdate (i k ω) (x k ω) (w k ω))
    (hx₀_top : ∀ ω, h (x 0 ω) ≠ ⊤) (hx₀_sq : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 2) μP)
    (hw₀_sq : ∀ j, Integrable (fun ω ↦ ‖w 0 ω j - xStar‖ ^ 2) μP)
    (hF₀_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x 0 ω)).toReal) μP) :
    TauCeti.HasLipschitzGrad L (avgObj f_comp) (avgGrad (fun j ↦ gradient (f_comp j))) ∧
      HasVarianceReducedGrad μP ℱ (avgObj f_comp) (avgGrad (fun j ↦ gradient (f_comp j))) h xStar
        x (fun k ω ↦ sagaGrad (fun j ↦ gradient (f_comp j)) (i k ω) (x k ω) (w k ω))
        (fun k ω ↦ sagaXi (fun j ↦ gradient (f_comp j)) xStar (w k ω))
        (4 * L) 2 (2 * L / n) (n : ℝ)⁻¹ := by
  let g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun j ↦ gradient (f_comp j)
  have hgrad_avg : gradient (avgObj f_comp) = avgGrad g_comp :=
    funext fun z ↦ gradient_avgObj_eq (fun j y ↦ (hH.contDiff j).differentiable (by norm_num) y) z
  have hf_sm : TauCeti.HasLipschitzGrad L (avgObj f_comp) (avgGrad g_comp) :=
    hgrad_avg ▸ hH.hasLipschitzGrad_avg
  have hμ_nn : 0 ≤ μ := hH.mu_pos.le
  have hf_conv : ConvexOn ℝ Set.univ (avgObj f_comp) :=
    hH.strongConvexOn_avg.convexOn fun z ↦ mul_nonneg (div_nonneg hμ_nn (by norm_num)) (sq_nonneg z)
  have hg_cont : ∀ j, Continuous (g_comp j) := fun j ↦
    continuous_grad_of_smooth hH.L_pos (hH.hasLipschitzGrad_comp j)
  have hlip_int : ∀ {m : MeasurableSpace Ω} {z : Ω → EuclideanSpace ℝ ι} (hm : m ≤ mΩ) (j : Fin n),
      StronglyMeasurable[m] z → Integrable (fun ω ↦ ‖z ω - xStar‖ ^ 2) μP →
      Integrable (fun ω ↦ ‖g_comp j (z ω) - g_comp j xStar‖ ^ 2) μP :=
    fun hm j hz hz_sq ↦ (hz_sq.const_mul (L ^ 2)).mono'
      (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
        ((((hg_cont j).comp_stronglyMeasurable hz).fun_sub stronglyMeasurable_const).mono
          hm).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (pow_le_pow_left₀ (norm_nonneg _)
          ((hH.hasLipschitzGrad_comp j).lipschitz _ xStar) 2).trans_eq (by ring))
  have hx_top : ∀ k ω, h (x k ω) ≠ ⊤ := fun k ↦ by
    cases k with
    | zero => exact hx₀_top
    | succ k =>
      intro ω; rw [hstep k ω]
      exact apply_scaledProx_ne_top (posDef_of_smul_one_le' hm₁ (hB_bounds k ω).1)
        hη hh_prop hh_conv hh_lsc _
  have hxStar : h xStar ≠ ⊤ := apply_isMinOn_ne_top hh_prop hmin
  let _ : MeasurableSpace (EuclideanSpace ℝ ι) := borel _
  have _ : BorelSpace (EuclideanSpace ℝ ι) := ⟨rfl⟩
  have hint : ∀ k, Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μP ∧
      (∀ j, Integrable (fun ω ↦ ‖w k ω j - xStar‖ ^ 2) μP) ∧
      Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x k ω)).toReal) μP := by
    intro k; induction k with
    | zero => exact ⟨hx₀_sq, hw₀_sq, hF₀_int⟩
    | succ k ih =>
      obtain ⟨ih_x, ih_w, _⟩ := ih
      have herr_sq : Integrable (fun ω ↦
          ‖sagaGrad g_comp (i k ω) (x k ω) (w k ω) - avgGrad g_comp (x k ω)‖ ^ 2) μP :=
        integrable_comp_fin (hi_meas k)
          (F := fun j ω ↦ ‖sagaGrad g_comp j (x k ω) (w k ω) - avgGrad g_comp (x k ω)‖ ^ 2)
          (integrable_sagaGrad_sub_avgGrad_sq (ℱ.le k)
            (fun j ↦ (hg_cont j).comp_stronglyMeasurable (hx_meas k))
            (fun j ↦ (hg_cont j).comp_stronglyMeasurable (hw_meas k j))
            (fun j ↦ hlip_int (ℱ.le k) j (hx_meas k) ih_x)
            (fun j ↦ hlip_int (ℱ.le k) j (hw_meas k j) (ih_w j)))
      let C₁ : ℝ := (m₂ / m₁ ^ 2) * η; let C₂ : ℝ := (m₂ / m₁) * (1 + η * L / m₁)
      have hx_next : Integrable (fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2) μP := by
        refine ((herr_sq.const_mul (2 * C₁ ^ 2)).fun_add (ih_x.const_mul (2 * C₂ ^ 2))).mono'
          (((continuous_pow 2).comp continuous_norm).comp_aestronglyMeasurable
            (((hx_meas (k + 1)).mono (ℱ.le (k + 1))).fun_sub
              stronglyMeasurable_const).aestronglyMeasurable)
          (Eventually.of_forall fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        set v := sagaGrad g_comp (i k ω) (x k ω) (w k ω)
        set d₁ := η • (B k ω)⁻¹.toEuclideanLin (avgGrad g_comp (x k ω) - avgGrad g_comp xStar)
        set d₂ := η • (B k ω)⁻¹.toEuclideanLin (v - avgGrad g_comp (x k ω))
        have hprox := norm_scaledProx_sub_le_of_loewner hm₁ (hB_bounds k ω).1 (hB_bounds k ω).2
          hη hh_prop hh_conv hh_lsc (x k ω - η • (B k ω)⁻¹.toEuclideanLin v)
          (xStar - η • (B k ω)⁻¹.toEuclideanLin (avgGrad g_comp xStar))
        rw [← hstep k ω, scaledProx_fixedPoint_of_isMinOn hf_conv hf_sm.hasFDerivAt hh_prop
            hh_conv hh_lsc hmin (posDef_of_smul_one_le' hm₁ (hB_bounds k ω).1) hη,
          show (x k ω - η • (B k ω)⁻¹.toEuclideanLin v) -
              (xStar - η • (B k ω)⁻¹.toEuclideanLin (avgGrad g_comp xStar)) =
            (x k ω - xStar) - d₁ - d₂ by
            simp only [d₁, d₂, map_sub, smul_sub]; abel] at hprox
        have htri := (norm_sub_le ((x k ω - xStar) - d₁) d₂).trans
          (add_le_add (norm_sub_le (x k ω - xStar) d₁) le_rfl)
        have hd₁ : ‖d₁‖ ≤ (η * L / m₁) * ‖x k ω - xStar‖ := by
          rw [norm_smul, Real.norm_of_nonneg hη.le]
          exact (mul_le_mul_of_nonneg_left ((norm_inv_toEuclideanLin_le_of_loewner hm₁
            (hB_bounds k ω).1 _).trans (mul_le_mul_of_nonneg_left
              (hf_sm.lipschitz (x k ω) xStar) (inv_nonneg.2 hm₁.le))) hη.le).trans_eq (by ring)
        have hd₂ : ‖d₂‖ ≤ (η / m₁) * ‖v - avgGrad g_comp (x k ω)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hη.le]
          exact (mul_le_mul_of_nonneg_left (norm_inv_toEuclideanLin_le_of_loewner hm₁
            (hB_bounds k ω).1 _) hη.le).trans_eq (by ring)
        have hbd : ‖x (k + 1) ω - xStar‖ ≤
            C₁ * ‖v - avgGrad g_comp (x k ω)‖ + C₂ * ‖x k ω - xStar‖ :=
          (hprox.trans (mul_le_mul_of_nonneg_left (by linarith :
            ‖(x k ω - xStar) - d₁ - d₂‖ ≤
              (η / m₁) * ‖v - avgGrad g_comp (x k ω)‖ + (1 + η * L / m₁) * ‖x k ω - xStar‖)
            (div_nonneg (hm₁.le.trans hm₁₂) hm₁.le))).trans_eq (by dsimp only [C₁, C₂]; field_simp)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hbd 2
        nlinarith [sq_nonneg (C₁ * ‖v - avgGrad g_comp (x k ω)‖ - C₂ * ‖x k ω - xStar‖)]
      have hw_next : ∀ j, Integrable (fun ω ↦ ‖w (k + 1) ω j - xStar‖ ^ 2) μP := fun j ↦ by
        simpa only [hw_upd k] using integrable_refUpdate_step (hi_meas k)
          (φ := fun _ z ↦ ‖z - xStar‖ ^ 2) j ih_x (ih_w j)
      have hF_next : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x (k + 1) ω)).toReal)
          μP := by
        have hxm : Measurable (x (k + 1)) := ((hx_meas (k + 1)).mono (ℱ.le (k + 1))).measurable
        have hsub : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x (k + 1) ω)).toReal -
            (compositeObj (avgObj f_comp) h xStar).toReal) μP := by
          refine ((ih_x.const_mul (m₂ / (2 * η))).fun_add
            ((herr_sq.fun_add hx_next).const_mul (1 / 2))).mono' (by
              rw [show (fun ω ↦ (compositeObj (avgObj f_comp) h (x (k + 1) ω)).toReal -
                  (compositeObj (avgObj f_comp) h xStar).toReal) = fun ω ↦
                  avgObj f_comp (x (k + 1) ω) + (h (x (k + 1) ω)).toReal -
                    (compositeObj (avgObj f_comp) h xStar).toReal from funext fun ω ↦ by
                      rw [compositeObj_toReal (hh_prop.ne_bot _) (hx_top (k + 1) ω)]]
              exact (((hH.contDiff_avg.continuous.measurable.comp hxm).add
                ((hh_lsc.measurable.comp hxm).ereal_toReal)).sub
                  measurable_const).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
          rw [Real.norm_of_nonneg (compositeObj_toReal_sub_nonneg hh_prop hmin (hx_top (k + 1) ω))]
          set v := sagaGrad g_comp (i k ω) (x k ω) (w k ω); set Δ := v - avgGrad g_comp (x k ω)
          have h1 := weightedNorm_sub_star_sq_le hμ_nn hH.L_pos hH.strongConvexOn_avg hf_sm
            hh_prop hh_conv hh_lsc hm₁ (hB_bounds k ω).1 (hB_bounds k ω).2 hη hηL (x k ω) v xStar
            hxStar
          rw [← hstep k ω] at h1
          have hwn_le := weightedNorm_sq_le_smul_of_loewner'
            (posDef_of_smul_one_le' hm₁ (hB_bounds k ω).1).posSemidef (hB_bounds k ω).2
            (x k ω - xStar)
          have hm₂_pos : 0 < m₂ := hm₁.trans_le hm₁₂
          have hwn_t : (1 - μ * η / m₂) * Matrix.weightedNorm (B k ω) (x k ω - xStar) ^ 2 ≤
              m₂ * ‖x k ω - xStar‖ ^ 2 := by
            nlinarith [mul_nonneg (by positivity : 0 ≤ μ * η / m₂)
              (sq_nonneg (Matrix.weightedNorm (B k ω) (x k ω - xStar)))]
          have hin : -2 * η * ⟪Δ, x (k + 1) ω - xStar⟫_ℝ ≤
              η * (‖Δ‖ ^ 2 + ‖x (k + 1) ω - xStar‖ ^ 2) := by
            have habs := (neg_le_abs _).trans (abs_real_inner_le_norm Δ (x (k + 1) ω - xStar))
            nlinarith [sq_nonneg (‖Δ‖ - ‖x (k + 1) ω - xStar‖)]
          refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * η)
          rw [show 2 * η * (m₂ / (2 * η) * ‖x k ω - xStar‖ ^ 2 +
              1 / 2 * (‖Δ‖ ^ 2 + ‖x (k + 1) ω - xStar‖ ^ 2)) =
              m₂ * ‖x k ω - xStar‖ ^ 2 + η * (‖Δ‖ ^ 2 + ‖x (k + 1) ω - xStar‖ ^ 2) by
                field_simp [hη.ne']]
          dsimp only at h1
          linarith [sq_nonneg (Matrix.weightedNorm (B k ω) (x (k + 1) ω - xStar))]
        exact (hsub.add (integrable_const (compositeObj (avgObj f_comp) h xStar).toReal)).congr
          (Eventually.of_forall fun ω ↦ by simp)
      exact ⟨hx_next, hw_next, hF_next⟩
  exact ⟨hf_sm, saga_hasVarianceReducedGrad hH.L_pos
    (fun j ↦ (hH.strongConvexOn_comp j).convexOn
      fun z ↦ mul_nonneg (div_nonneg hμ_nn (by norm_num)) (sq_nonneg z))
    (fun j ↦ hH.hasLipschitzGrad_comp j) hh_prop hh_conv hmin hi_meas hi_indep hi_unif
    hx_meas hw_meas (fun _ _ ↦ rfl) hw_upd hx_top
    (fun k j ↦ hlip_int (ℱ.le k) j (hx_meas k) (hint k).1)
    (fun j ↦ hlip_int (ℱ.le 0) j (hw_meas 0 j) (hw₀_sq j)) (fun k ↦ (hint k).2.2)⟩

/-- Linear convergence of the proximal quasi-Newton SAGA algorithm with periodic Hessian updates
every `r` steps under `HasBoundedSubsampleHessian` and uniform Loewner metric bounds
`m₁ • 1 ≤ B k ≤ m₂ • 1`. The step-size condition `η ≤ m₁ / L` is discharged automatically since
`L ≤ 4 * L`. -/
theorem saga_linear_convergence [NeZero n] {μP : Measure Ω} [IsProbabilityMeasure μP]
    {ℱ : Filtration ℕ mΩ} {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    {h : EuclideanSpace ℝ ι → EReal} {xStar : EuclideanSpace ℝ ι}
    {B : ℕ → Ω → Matrix ι ι ℝ} {i : ℕ → Ω → Fin n} {x : ℕ → Ω → EuclideanSpace ℝ ι}
    {w : ℕ → Ω → Fin n → EuclideanSpace ℝ ι} {r : ℕ} {μ L m₁ m₂ A η ρ : ℝ}
    (hr : 0 < r) (hH : HasBoundedSubsampleHessian f_comp μ L) (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    (hm₁ : 0 < m₁) (hm₁₂ : m₁ ≤ m₂) (hη : 0 < η) (hA : 0 < A) (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1)
    (hρ₁ : 1 - η * μ / m₂ ≤ ρ)
    (hρ₂ : 2 * 2 * Real.sqrt m₂ / (A * m₁ * Real.sqrt m₁) + 1 - (n : ℝ)⁻¹ ≤ ρ)
    (hρ₃ : (2 * (4 * L) * Real.sqrt m₂ / (m₁ * Real.sqrt m₁) + A * (2 * L / n)) * η ≤ 2 * ρ)
    (hcontr : (m₂ / m₁) ^ (1 / (r : ℝ)) * ρ < 1)
    (hB_meas : ∀ k, StronglyMeasurable[ℱ k] (B k))
    (hB_bounds : ∀ k ω, m₁ • (1 : Matrix ι ι ℝ) ≤ B k ω ∧ B k ω ≤ m₂ • (1 : Matrix ι ι ℝ))
    (hB_const : ∀ k ω, ¬(r ∣ k + 1) → B (k + 1) ω = B k ω) (hi_meas : ∀ k, Measurable (i k))
    (hi_indep : ∀ k, Indep (MeasurableSpace.comap (i k) inferInstance) (ℱ k) μP)
    (hi_unif : ∀ k (j : Fin n), μP (i k ⁻¹' {j}) = (n : ENNReal)⁻¹)
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hw_meas : ∀ k j, StronglyMeasurable[ℱ k] (fun ω ↦ w k ω j))
    (hstep : ∀ k ω, x (k + 1) ω = scaledProx (B k ω) η h
      (x k ω - η • (B k ω)⁻¹.toEuclideanLin
        (sagaGrad (fun j ↦ gradient (f_comp j)) (i k ω) (x k ω) (w k ω))))
    (hw_upd : ∀ k ω, w (k + 1) ω = sagaRefUpdate (i k ω) (x k ω) (w k ω))
    (hx₀_top : ∀ ω, h (x 0 ω) ≠ ⊤) (hx₀_sq : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 2) μP)
    (hw₀_sq : ∀ j, Integrable (fun ω ↦ ‖w 0 ω j - xStar‖ ^ 2) μP)
    (hF₀_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x 0 ω)).toReal) μP) :
    ∀ k : ℕ,
      ∫ ω, vrLyapunov (avgObj f_comp) h xStar A η (B k ω) (x k ω)
          (sagaXi (fun j ↦ gradient (f_comp j)) xStar (w k ω)) ∂μP ≤
        (m₂ / m₁) ^ (k / r) * ρ ^ k *
          ∫ ω, vrLyapunov (avgObj f_comp) h xStar A η (B 0 ω) (x 0 ω)
            (sagaXi (fun j ↦ gradient (f_comp j)) xStar (w 0 ω)) ∂μP ∧
      ∫ ω, vrLyapunov (avgObj f_comp) h xStar A η (B k ω) (x k ω)
          (sagaXi (fun j ↦ gradient (f_comp j)) xStar (w k ω)) ∂μP ≤
        ((m₂ / m₁) * ρ ^ r) ^ (k / r) *
          ∫ ω, vrLyapunov (avgObj f_comp) h xStar A η (B 0 ω) (x 0 ω)
            (sagaXi (fun j ↦ gradient (f_comp j)) xStar (w 0 ω)) ∂μP ∧
      ∫ ω, vrLyapunov (avgObj f_comp) h xStar A η (B k ω) (x k ω)
          (sagaXi (fun j ↦ gradient (f_comp j)) xStar (w k ω)) ∂μP ≤
        ((m₂ / m₁) ^ (1 / (r : ℝ)) * ρ) ^ k * ((m₂ / m₁) * ρ ^ r)⁻¹ *
          ∫ ω, vrLyapunov (avgObj f_comp) h xStar A η (B 0 ω) (x 0 ω)
            (sagaXi (fun j ↦ gradient (f_comp j)) xStar (w 0 ω)) ∂μP := by
  have hL := hH.L_pos
  have hηL : η ≤ m₁ / L := stepsize_le_div_of_vr_condition hL hm₁ hm₁₂
    (by linarith) hA.le (by positivity) hη hρ_lt.le hρ₃
  obtain ⟨hf_sm, hvr⟩ := saga_vr_of_boundedHessian hH hh_prop hh_conv hh_lsc hmin hm₁ hm₁₂ hη hηL
    hB_bounds hi_meas hi_indep hi_unif hx_meas hw_meas hstep hw_upd hx₀_top hx₀_sq hw₀_sq hF₀_int
  exact vr_linear_convergence hr hH.mu_pos.le hL hH.strongConvexOn_avg hf_sm hh_prop hh_conv
    hh_lsc hmin hm₁ hm₁₂ hη hηL hA hρ_pos hρ_lt hρ₁ hρ₂ hρ₃ hcontr hB_meas hB_bounds hB_const
    hvr hstep hx₀_top hx₀_sq

/-- Identity-metric specialization (`B k = 1`, `m₁ = m₂ = 1`) of proximal SAGA linear convergence:
`∫ V_k ≤ ρ ^ k * ∫ V_0` for all `k`. -/
theorem saga_linear_convergence_identity [NeZero n] {μP : Measure Ω} [IsProbabilityMeasure μP]
    {ℱ : Filtration ℕ mΩ} {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    {h : EuclideanSpace ℝ ι → EReal} {xStar : EuclideanSpace ℝ ι} {i : ℕ → Ω → Fin n}
    {x : ℕ → Ω → EuclideanSpace ℝ ι} {w : ℕ → Ω → Fin n → EuclideanSpace ℝ ι} {μ L A η ρ : ℝ}
    (hH : HasBoundedSubsampleHessian f_comp μ L) (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    (hη : 0 < η) (hA : 0 < A) (hρ_nn : 0 ≤ ρ) (hρ_le : ρ ≤ 1)
    (hρ₁ : 1 - η * μ ≤ ρ) (hρ₂ : 4 / A + 1 - (n : ℝ)⁻¹ ≤ ρ)
    (hρ₃ : (8 * L + A * (2 * L / n)) * η ≤ 2 * ρ) (hi_meas : ∀ k, Measurable (i k))
    (hi_indep : ∀ k, Indep (MeasurableSpace.comap (i k) inferInstance) (ℱ k) μP)
    (hi_unif : ∀ k (j : Fin n), μP (i k ⁻¹' {j}) = (n : ENNReal)⁻¹)
    (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hw_meas : ∀ k j, StronglyMeasurable[ℱ k] (fun ω ↦ w k ω j))
    (hstep : ∀ k ω, x (k + 1) ω = scaledProx (1 : Matrix ι ι ℝ) η h
      (x k ω - η • sagaGrad (fun j ↦ gradient (f_comp j)) (i k ω) (x k ω) (w k ω)))
    (hw_upd : ∀ k ω, w (k + 1) ω = sagaRefUpdate (i k ω) (x k ω) (w k ω))
    (hx₀_top : ∀ ω, h (x 0 ω) ≠ ⊤) (hx₀_sq : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ 2) μP)
    (hw₀_sq : ∀ j, Integrable (fun ω ↦ ‖w 0 ω j - xStar‖ ^ 2) μP)
    (hF₀_int : Integrable (fun ω ↦ (compositeObj (avgObj f_comp) h (x 0 ω)).toReal) μP) :
    ∀ k : ℕ,
      ∫ ω, vrLyapunov (avgObj f_comp) h xStar A η (1 : Matrix ι ι ℝ) (x k ω)
          (sagaXi (fun j ↦ gradient (f_comp j)) xStar (w k ω)) ∂μP ≤
        ρ ^ k *
          ∫ ω, vrLyapunov (avgObj f_comp) h xStar A η (1 : Matrix ι ι ℝ) (x 0 ω)
            (sagaXi (fun j ↦ gradient (f_comp j)) xStar (w 0 ω)) ∂μP := by
  have hL := hH.L_pos
  have hηL : η ≤ 1 / L := stepsize_le_div_of_vr_condition (a := 4 * L) (c := 2 * L / n) hL
    zero_lt_one le_rfl (by linarith) hA.le (by positivity) hη hρ_le (by simp; linarith)
  have hstep' : ∀ k ω, x (k + 1) ω = scaledProx (1 : Matrix ι ι ℝ) η h
      (x k ω - η • (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin
        (sagaGrad (fun j ↦ gradient (f_comp j)) (i k ω) (x k ω) (w k ω))) := fun k ω ↦ by
    simpa only [inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply]
      using hstep k ω
  obtain ⟨hf_sm, hvr⟩ := saga_vr_of_boundedHessian (B := fun _ _ ↦ (1 : Matrix ι ι ℝ)) hH hh_prop
    hh_conv hh_lsc hmin zero_lt_one le_rfl hη hηL (fun _ _ ↦ ⟨by simp, by simp⟩) hi_meas hi_indep
    hi_unif hx_meas hw_meas hstep' hw_upd hx₀_top hx₀_sq hw₀_sq hF₀_int
  exact vr_linear_convergence_identity hH.mu_pos.le hL hH.strongConvexOn_avg hf_sm hh_prop
    hh_conv hh_lsc hmin hη hηL hA hρ_nn hρ₁ (by linarith) (by linarith) hvr hstep hx₀_top hx₀_sq

private lemma stronglyMeasurable_of_fin_prefix {α E : Type*} [Finite α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [TopologicalSpace E] {ℱ : Filtration ℕ mΩ}
    {ξ : ℕ → Ω → α} (hξ : ∀ j, Measurable[ℱ (j + 1)] (ξ j)) {k : ℕ} {f : Ω → E}
    (hf : ∃ g : (Fin k → α) → E, ∀ ω, f ω = g (fun j : Fin k ↦ ξ j.1 ω)) :
    StronglyMeasurable[ℱ k] f := by
  classical
  obtain ⟨g, hg⟩ := hf
  have hpref : Measurable[ℱ k] (fun (ω : Ω) (j : Fin k) ↦ ξ j.1 ω) := by
    rw [@measurable_pi_iff Ω (Fin k) (fun _ ↦ α) (ℱ k) _ _]
    exact fun j ↦ (hξ j.1).mono (ℱ.mono j.2) le_rfl
  refine ⟨fun _ ↦ @SimpleFunc.mk Ω (ℱ k) E f
      (fun y ↦ by
        rw [show f ⁻¹' {y} = (fun (ω : Ω) (j : Fin k) ↦ ξ j.1 ω) ⁻¹' (g ⁻¹' {y}) by
          ext ω; simp [hg ω]]
        exact hpref .of_discrete)
      ((Set.finite_range g).subset (by rintro _ ⟨ω, rfl⟩; exact ⟨_, (hg ω).symm⟩)),
    fun _ ↦ tendsto_const_nhds⟩

private lemma sagaIter_const_factors
    (g_comp : Fin n → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (h : EuclideanSpace ℝ ι → EReal) (η : ℝ) (i : ℕ → Ω → Fin n)
    (x₀ : EuclideanSpace ℝ ι) :
    ∀ k : ℕ, ∃ g : (Fin k → Fin n) →
        EuclideanSpace ℝ ι × (Fin n → EuclideanSpace ℝ ι),
      ∀ ω : Ω,
        sagaIter g_comp h (fun _ _ ↦ (1 : Matrix ι ι ℝ)) η i (fun _ ↦ x₀) k ω =
          g (fun j : Fin k ↦ i j.1 ω)
  | 0 => ⟨fun _ ↦ (x₀, fun _ ↦ x₀), fun _ ↦ rfl⟩
  | k + 1 => by
      obtain ⟨g, hg⟩ := sagaIter_const_factors g_comp h η i x₀ k
      refine ⟨fun c ↦
        let prev := g fun j : Fin k ↦ c j.castSucc
        (scaledProx (1 : Matrix ι ι ℝ) η h
            (prev.1 - η • (1 : Matrix ι ι ℝ)⁻¹.toEuclideanLin
              (sagaGrad g_comp (c (Fin.last k)) prev.1 prev.2)),
          sagaRefUpdate (c (Fin.last k)) prev.1 prev.2), fun ω ↦ ?_⟩
      rw [sagaIter_succ, hg ω]; rfl

/-- Direct linear convergence of the constructive `sagaIter` trajectory (`B = 1`) from any
deterministic starting point `x₀` in the effective domain of `h`: iterate measurability and initial
integrability are discharged automatically from adaptedness of the sampled indices `i`. -/
theorem sagaIter_linear_convergence_identity [NeZero n] {μP : Measure Ω} [IsProbabilityMeasure μP]
    {ℱ : Filtration ℕ mΩ} {f_comp : Fin n → EuclideanSpace ℝ ι → ℝ}
    {h : EuclideanSpace ℝ ι → EReal} {xStar x₀ : EuclideanSpace ℝ ι} {i : ℕ → Ω → Fin n}
    {μ L A η ρ : ℝ}
    (hH : HasBoundedSubsampleHessian f_comp μ L) (hh_prop : TauCeti.IsProper h)
    (hh_conv : Convex ℝ {p : EuclideanSpace ℝ ι × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hmin : IsMinOn (compositeObj (avgObj f_comp) h) Set.univ xStar)
    (hx₀_top : h x₀ ≠ ⊤)
    (hη : 0 < η) (hA : 0 < A) (hρ_nn : 0 ≤ ρ) (hρ_le : ρ ≤ 1)
    (hρ₁ : 1 - η * μ ≤ ρ) (hρ₂ : 4 / A + 1 - (n : ℝ)⁻¹ ≤ ρ)
    (hρ₃ : (8 * L + A * (2 * L / n)) * η ≤ 2 * ρ)
    (hi_adapt : ∀ k, Measurable[ℱ (k + 1)] (i k))
    (hi_indep : ∀ k, Indep (MeasurableSpace.comap (i k) inferInstance) (ℱ k) μP)
    (hi_unif : ∀ k (j : Fin n), μP (i k ⁻¹' {j}) = (n : ENNReal)⁻¹) :
    let sw := sagaIter (fun j ↦ gradient (f_comp j)) h
      (fun _ _ ↦ (1 : Matrix ι ι ℝ)) η i (fun _ ↦ x₀)
    ∀ k : ℕ,
      ∫ ω, vrLyapunov (avgObj f_comp) h xStar A η (1 : Matrix ι ι ℝ) (sw k ω).1
          (sagaXi (fun j ↦ gradient (f_comp j)) xStar (sw k ω).2) ∂μP ≤
        ρ ^ k *
          vrLyapunov (avgObj f_comp) h xStar A η (1 : Matrix ι ι ℝ) x₀
            (sagaXi (fun j ↦ gradient (f_comp j)) xStar (fun _ ↦ x₀)) := by
  dsimp only
  let sw := sagaIter (fun j ↦ gradient (f_comp j)) h
    (fun _ _ ↦ (1 : Matrix ι ι ℝ)) η i (fun _ ↦ x₀)
  have hi_meas : ∀ k, Measurable (i k) := fun k ↦ (hi_adapt k).mono (ℱ.le (k + 1)) le_rfl
  have hconv := saga_linear_convergence_identity (ℱ := ℱ) (μP := μP)
    (x := fun k ω ↦ (sw k ω).1) (w := fun k ω ↦ (sw k ω).2) (i := i)
    hH hh_prop hh_conv hh_lsc hmin hη hA hρ_nn hρ_le hρ₁ hρ₂ hρ₃ hi_meas hi_indep hi_unif
    (fun k ↦ stronglyMeasurable_of_fin_prefix hi_adapt <| by
      obtain ⟨g, hg⟩ := sagaIter_const_factors (fun j ↦ gradient (f_comp j)) h η i x₀ k
      exact ⟨fun c ↦ (g c).1, fun ω ↦ by dsimp only [sw]; rw [hg ω]⟩)
    (fun k j ↦ stronglyMeasurable_of_fin_prefix hi_adapt <| by
      obtain ⟨g, hg⟩ := sagaIter_const_factors (fun j ↦ gradient (f_comp j)) h η i x₀ k
      exact ⟨fun c ↦ (g c).2 j, fun ω ↦ by dsimp only [sw]; rw [hg ω]⟩)
    (fun k ω ↦ by
      simp only [sw, sagaIter_succ, inv_one, Matrix.toEuclideanLin, Matrix.toLpLin_one,
        LinearMap.id_apply])
    (fun _ _ ↦ rfl) (fun _ ↦ hx₀_top)
    (by simpa only [sw, sagaIter_zero] using integrable_const (μ := μP) (‖x₀ - xStar‖ ^ 2))
    (fun _ ↦ by simpa only [sw, sagaIter_zero] using integrable_const (μ := μP) (‖x₀ - xStar‖ ^ 2))
    (by
      simpa only [sw, sagaIter_zero] using
        integrable_const (μ := μP) (compositeObj (avgObj f_comp) h x₀).toReal)
  intro k
  simpa only [sw, sagaIter_zero, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
    one_smul] using hconv k

end SAGAConvergence

end Papers.arxiv_2409_16971
