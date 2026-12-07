module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Sridharan, Seung Won Wilson Yoo,
   "Online Learning with Unknown Constraints", arXiv:2403.04033 (v1),
   https://arxiv.org/abs/2403.04033. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04033.PolytopicBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear Algorithm Corollaries, Big-O Reductions, and Domain Witnesses

Formalization of Corollary 5.4 (`cor:ex:linearalgorithmbound`, `sec_examples.tex`), Corollary 6.2
(`cor:ex:linearalgorithmbound`, `sec_extensions.tex`) in finite-sample and asymptotic big-O forms,
the `ℓ₁`/`ℓ_∞` dual eluder remark (`sec_examples.tex:56–58`), and concrete non-vacuity domain
witnesses (GLM link, `m = 2, d = 2` polytopic, and joint Corollary 5.4 satisfiability) for
Karthik Sridharan and Seung Won Wilson Yoo, *"Online Learning with Unknown Constraints"*
(`arXiv:2403.04033v1`), under standard Lean axioms.

## Source correspondence

- `sec_examples.tex`: Corollary 5.4 (lines 50–55), the `ℓ₁`/`ℓ_∞` eluder remark (lines 56–58), and
  Section 5.3 (Lemma 5.5, lines 61–69).
- `sec_extensions.tex`: Section 6.1, Corollary 6.2 (lines 12–17).
-/

public section

namespace Papers.arxiv_2403_04033

open MeasureTheory
open scoped ENNReal RealInnerProductSpace

/-! ### Corollary 5.4: End-to-End Single-Constraint Finite-Sample Bounds -/

/-- Logarithmic lower bound `1 / 2 ≤ log (2 + m * T / (d * δ))`. -/
theorem log_two_add_div_ge {m T d : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hT : 1 ≤ T) (hd : 1 ≤ d)
    (hδ : 0 < δ) : (1 / 2 : ℝ) ≤ Real.log (2 + (m : ℝ) * T / ((d : ℝ) * δ)) := by
  have h2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    have : Real.log (1 / 2) = -Real.log 2 := by rw [← Real.log_inv]; norm_num
    linarith
  exact h2.trans (Real.log_le_log two_pos
    (by linarith [show 0 < (m : ℝ) * T / ((d : ℝ) * δ) by positivity]))

private lemma integrable_on_supported {d : ℕ} {X_act : Set (EuclideanSpace ℝ (Fin d))}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ} {C : ℝ}
    (hX_closed : IsClosed X_act) (hμ : IsSupportedProbMeasure μ X_act)
    (hg : ContinuousOn g X_act) (hbdd : ∀ a ∈ X_act, |g a| ≤ C) : Integrable g μ := by
  have : IsProbabilityMeasure μ := (isSupportedProbMeasure_iff.mp hμ).1
  have haesm : AEStronglyMeasurable g μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem (ae_mem_of_isSupportedProbMeasure hμ)]
    exact hg.aestronglyMeasurable hX_closed.measurableSet
  refine Integrable.of_bound haesm C ((ae_mem_of_isSupportedProbMeasure hμ).mono fun a ha ↦ ?_)
  simpa [Real.norm_eq_abs] using hbdd a ha

private lemma polytopicPessimisticSet_finOne {d : ℕ}
    (X_act : Set (EuclideanSpace ℝ (Fin d))) (G : Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)) :
    polytopicPessimisticSet X_act (fun _ : Fin 1 ↦ G) = pessimisticSet X_act G () := by
  ext x; simp only [mem_polytopicPessimisticSet_iff]
  exact ⟨fun h ↦ h.2 0, fun h ↦ ⟨pessimisticSet_subset _ _ _ h, fun _ ↦ h⟩⟩

private lemma polytopicWidth_finOne {d : ℕ}
    (G : Set (EuclideanSpace ℝ (Fin d) × Unit → ℝ)) (x : EuclideanSpace ℝ (Fin d)) :
    polytopicWidth (m := 1) le_rfl (fun _ : Fin 1 ↦ G) x =
      ProbabilityTheory.classWidth G (x, ()) := by
  rw [polytopicWidth_def]
  exact le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i; rfl)
    (Finset.le_sup' (fun _ : Fin 1 ↦ ProbabilityTheory.classWidth G (x, ())) (Finset.mem_univ 0))

private lemma polytopicScaledOracleDist_finOne {Ω : Type*} {d : ℕ} (T : ℕ)
    (lam D_a D_ℓ B_y b δ : ℝ) (X_act : Set (EuclideanSpace ℝ (Fin d)))
    (a g : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (zScalar : ℕ → Ω → ℝ)
    (a_init : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    polytopicScaledOracleDist (m := 1) le_rfl T lam D_a D_ℓ B_y b δ X_act a g
        (fun _ : Fin 1 ↦ zScalar) a_init t ω =
      linearScaledOracleDist T lam D_a D_ℓ B_y b δ X_act a g zScalar a_init t ω := by
  rw [polytopicScaledOracleDist_def, linearScaledOracleDist_def]
  have hO : (fun s ω' ↦ X_act ∩ ⋂ _i : Fin 1, optimisticSet X_act
        (if s < T then linearVawVersionSpace T lam D_a B_y b (δ / (1 : ℕ)) (a · ω')
          (zScalar · ω') s else unitLinearConstraintClass d b) ()) =
      fun s ω' ↦ optimisticSet X_act
        (if s < T then linearVawVersionSpace T lam D_a B_y b δ (a · ω') (zScalar · ω') s
          else unitLinearConstraintClass d b) () :=
    funext fun s ↦ funext fun ω' ↦ by
      simp only [Nat.cast_one, div_one, Set.iInter_const]
      exact Set.inter_eq_right.mpr (optimisticSet_subset _ _ _)
  have hP : (X_act ∩ ⋂ _i : Fin 1, pessimisticSet X_act
        (if t < T then linearVawVersionSpace T lam D_a B_y b (δ / (1 : ℕ)) (a · ω)
          (zScalar · ω) t else unitLinearConstraintClass d b) ()) =
      pessimisticSet X_act
        (if t < T then linearVawVersionSpace T lam D_a B_y b δ (a · ω) (zScalar · ω) t
          else unitLinearConstraintClass d b) () := by
    simp only [Nat.cast_one, div_one, Set.iInter_const]
    exact Set.inter_eq_right.mpr (pessimisticSet_subset _ _ _)
  dsimp only; rw [hO, hP]

private lemma hindsightSafeSet_finOne_eq {d T : ℕ} (hT : 1 ≤ T)
    (X_act : Set (EuclideanSpace ℝ (Fin d))) (wStar : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    hindsightSafeSet X_act (fun p : EuclideanSpace ℝ (Fin d) × Unit ↦
        @inner ℝ _ _ wStar p.1 - b) T (fun _ ↦ ()) =
      {a' ∈ X_act | ∀ _i : Fin 1, @inner ℝ _ _ wStar a' - b ≤ 0} := by
  ext a'; simp only [mem_hindsightSafeSet_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨ha, h⟩ ↦ ⟨ha, fun _ ↦ h 0 hT⟩, fun ⟨ha, h⟩ ↦ ⟨ha, fun _ _ ↦ h 0⟩⟩

/-- **Corollary 5.4 (`cor:ex:linearalgorithmbound`, infimized finite-sample bound)**: combining VAW
online regression (with shifted observations `zScalar + b`), Algorithm 3 (projected OGD +
Carathéodory sampling), radial scaling `linearScalingMapping` (`κ_bar = D_ℓ * D_a / b`), and
`eluderComplexityBoundBounded`, with probability at least `1 - 3 * δ` every played action is
safe (`⟪wStar, a_t⟫ - b ≤ 0`) and `constrainedRegret` satisfies the Theorem 4.3 bound. -/
theorem cor_linear_algorithm_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ 𝒢 : Filtration ℕ mΩ} {d : ℕ} (hd : 1 ≤ d) {T : ℕ} (hT : 1 ≤ T)
    {b lam D_a D_ℓ B_y δ : ℝ} (hb : 0 < b) (hlam : 0 < lam) (hDa : 0 ≤ D_a) (hDℓ : 0 ≤ D_ℓ)
    (hBy : 0 ≤ B_y) (hδ : δ ∈ Set.Ioo 0 1) {X_act A₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hX_closed : IsClosed X_act) (hX_conv : Convex ℝ X_act)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act) (hX_bdd : ∀ a' ∈ X_act, ‖a'‖ ≤ D_a)
    (hA₀_ne : A₀.Nonempty) (hA₀_sub : A₀ ⊆ X_act)
    (hA₀_ball : A₀ ⊆ {a' : EuclideanSpace ℝ (Fin d) | ‖a'‖ ≤ b})
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : ‖wStar‖ ≤ 1)
    {a g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (zScalar : ℕ → Ω → ℝ)
    (a_init : EuclideanSpace ℝ (Fin d)) (ha_meas : ∀ t < T, StronglyMeasurable[𝒢 t] (a t))
    (hz_meas : ∀ t < T, StronglyMeasurable[𝒢 (t + 1)] (zScalar t))
    (ha_bdd : ∀ t < T, ∀ ω, ‖a t ω‖ ≤ D_a) (hg_bdd : ∀ t < T, ∀ ω, ‖g t ω‖ ≤ D_ℓ)
    (hz_bdd : ∀ t < T, ∀ ω, |zScalar t ω| ≤ B_y)
    (hmean : ∀ t < T, P[zScalar t | 𝒢 t] =ᵐ[P] fun ω ↦ @inner ℝ _ _ wStar (a t ω) - b)
    (hg_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω)))
    (hW_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ ProbabilityTheory.classWidth
        (linearVawVersionSpace T lam D_a B_y b δ (a · ω) (zScalar · ω) t) (a t ω, ())))
    (hcond_ℓ : ∀ t < T, P[fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω) | ℱ t] =ᵐ[P] fun ω ↦
      ∫ a', @inner ℝ _ _ (g t ω) a'
        ∂(linearScaledOracleDist T lam D_a D_ℓ B_y b δ X_act a g zScalar a_init t ω))
    (hcond_W : ∀ t < T, P[fun ω ↦ ProbabilityTheory.classWidth
        (linearVawVersionSpace T lam D_a B_y b δ (a · ω) (zScalar · ω) t) (a t ω, ()) | ℱ t] =ᵐ[P]
      fun ω ↦ ∫ a', ProbabilityTheory.classWidth
        (linearVawVersionSpace T lam D_a B_y b δ (a · ω) (zScalar · ω) t) (a', ())
        ∂(linearScaledOracleDist T lam D_a D_ℓ B_y b δ X_act a g zScalar a_init t ω))
    (ha_pess : ∀ t < T, ∀ ω, a t ω ∈ pessimisticSet X_act
      (linearVawVersionSpace T lam D_a B_y b δ (a · ω) (zScalar · ω) t) ()) :
    let regOR := linearVawRegOR d T lam D_a B_y b δ
    let B_f := D_a + b; let κ_bar := D_ℓ * D_a / b
    1 - 3 * δ ≤ P.real {ω |
      (∀ t < T, IsSafeAction (fun p : EuclideanSpace ℝ (Fin d) × Unit ↦
        @inner ℝ _ _ wStar p.1 - b) (a t ω) ()) ∧
      constrainedRegret X_act (linearLoss d Unit)
        (fun p : EuclideanSpace ℝ (Fin d) × Unit ↦ @inner ℝ _ _ wStar p.1 - b)
        T (a · ω) (fun _ ↦ ()) (g · ω) ≤
        κ_bar * eluderComplexityBoundBounded (linearActionClassSub X_act b) B_f regOR T +
          2 * D_ℓ * D_a * Real.sqrt T +
          (2 * D_ℓ * D_a + 2 * B_f * κ_bar) * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ))} := by
  dsimp only
  have h1 := cor_polytopic_algorithm_bound hd (m := 1) le_rfl hT hb hlam hDa hDℓ hBy hδ
    hX_closed hX_conv h0 hX_bdd hA₀_ne hA₀_sub hA₀_ball (wStar := fun _ ↦ wStar)
    (fun _ ↦ hwStar) (fun _ ↦ zScalar) a_init ha_meas (fun _ ↦ hz_meas) ha_bdd hg_bdd
    (fun _ ↦ hz_bdd) (fun _ ↦ hmean) hg_meas
    (fun t ht ↦ by simpa only [polytopicWidth_finOne, Nat.cast_one, div_one] using hW_meas t ht)
    (fun t ht ↦ by simpa only [polytopicScaledOracleDist_finOne] using hcond_ℓ t ht)
    (fun t ht ↦ by
      simpa only [polytopicWidth_finOne, polytopicScaledOracleDist_finOne, Nat.cast_one, div_one]
        using hcond_W t ht)
    (fun t ht ω ↦ by
      simpa only [polytopicPessimisticSet_finOne, Nat.cast_one, div_one] using ha_pess t ht ω)
  simp only [Nat.cast_one, div_one, mul_one] at h1
  refine h1.trans (measureReal_mono fun ω ⟨hsafe, hreg⟩ ↦ ⟨fun t ht ↦ hsafe 0 t ht, ?_⟩)
  rw [constrainedRegret_def, bestSafeLoss_def]
  simpa only [hindsightSafeSet_finOne_eq hT X_act wStar b] using hreg

/-- **Corollary 5.4 (`cor:ex:linearalgorithmbound`, explicit `α = 1 / √T` finite-sample bound)**.
-/
theorem cor_linear_algorithm_bound_explicit {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {ℱ 𝒢 : Filtration ℕ mΩ} {d : ℕ} (hd : 1 ≤ d) {T : ℕ} (hT : 1 ≤ T)
    {b lam D_a D_ℓ B_y δ : ℝ} (hb : 0 < b) (hlam : 0 < lam) (hDa : 0 ≤ D_a) (hDℓ : 0 ≤ D_ℓ)
    (hBy : 0 ≤ B_y) (hδ : δ ∈ Set.Ioo 0 1) {X_act A₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hX_closed : IsClosed X_act) (hX_conv : Convex ℝ X_act)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act) (hX_bdd : ∀ a' ∈ X_act, ‖a'‖ ≤ D_a)
    (hA₀_ne : A₀.Nonempty) (hA₀_sub : A₀ ⊆ X_act)
    (hA₀_ball : A₀ ⊆ {a' : EuclideanSpace ℝ (Fin d) | ‖a'‖ ≤ b})
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : ‖wStar‖ ≤ 1)
    {a g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (zScalar : ℕ → Ω → ℝ)
    (a_init : EuclideanSpace ℝ (Fin d)) (ha_meas : ∀ t < T, StronglyMeasurable[𝒢 t] (a t))
    (hz_meas : ∀ t < T, StronglyMeasurable[𝒢 (t + 1)] (zScalar t))
    (ha_bdd : ∀ t < T, ∀ ω, ‖a t ω‖ ≤ D_a) (hg_bdd : ∀ t < T, ∀ ω, ‖g t ω‖ ≤ D_ℓ)
    (hz_bdd : ∀ t < T, ∀ ω, |zScalar t ω| ≤ B_y)
    (hmean : ∀ t < T, P[zScalar t | 𝒢 t] =ᵐ[P] fun ω ↦ @inner ℝ _ _ wStar (a t ω) - b)
    (hg_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω)))
    (hW_meas : ∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ ProbabilityTheory.classWidth
        (linearVawVersionSpace T lam D_a B_y b δ (a · ω) (zScalar · ω) t) (a t ω, ())))
    (hcond_ℓ : ∀ t < T, P[fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω) | ℱ t] =ᵐ[P] fun ω ↦
      ∫ a', @inner ℝ _ _ (g t ω) a'
        ∂(linearScaledOracleDist T lam D_a D_ℓ B_y b δ X_act a g zScalar a_init t ω))
    (hcond_W : ∀ t < T, P[fun ω ↦ ProbabilityTheory.classWidth
        (linearVawVersionSpace T lam D_a B_y b δ (a · ω) (zScalar · ω) t) (a t ω, ()) | ℱ t] =ᵐ[P]
      fun ω ↦ ∫ a', ProbabilityTheory.classWidth
        (linearVawVersionSpace T lam D_a B_y b δ (a · ω) (zScalar · ω) t) (a', ())
        ∂(linearScaledOracleDist T lam D_a D_ℓ B_y b δ X_act a g zScalar a_init t ω))
    (ha_pess : ∀ t < T, ∀ ω, a t ω ∈ pessimisticSet X_act
      (linearVawVersionSpace T lam D_a B_y b δ (a · ω) (zScalar · ω) t) ()) :
    let regOR := linearVawRegOR d T lam D_a B_y b δ
    let E_dim := ⌊(2 * (d : ℝ) / Real.log (3 / 2)) *
      Real.log (5 * (1 + 4 * D_a ^ 2 * (T : ℝ)))⌋₊
    let B_f := D_a + b; let κ_bar := D_ℓ * D_a / b
    1 - 3 * δ ≤ P.real {ω |
      (∀ t < T, IsSafeAction (fun p : EuclideanSpace ℝ (Fin d) × Unit ↦
        @inner ℝ _ _ wStar p.1 - b) (a t ω) ()) ∧
      constrainedRegret X_act (linearLoss d Unit)
        (fun p : EuclideanSpace ℝ (Fin d) × Unit ↦ @inner ℝ _ _ wStar p.1 - b)
        T (a · ω) (fun _ ↦ ()) (g · ω) ≤
        κ_bar * (Real.sqrt T + (20 * regOR * Real.sqrt T + 4 * B_f) * (E_dim : ℝ)) +
          2 * D_ℓ * D_a * Real.sqrt T +
          (2 * D_ℓ * D_a + 2 * B_f * κ_bar) * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ))} := by
  dsimp only
  have hreg_nn : 0 ≤ linearVawRegOR d T lam D_a B_y b δ := by
    have h1 : 0 ≤ Real.log (1 + (T : ℝ) * D_a ^ 2 / ((d : ℝ) * lam)) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have h2 : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ.1).mpr hδ.2.le)
    rw [linearVawRegOR_def]; positivity
  have h1 := cor_linear_algorithm_bound hd hT hb hlam hDa hDℓ hBy hδ hX_closed hX_conv h0
    hX_bdd hA₀_ne hA₀_sub hA₀_ball hwStar zScalar a_init ha_meas hz_meas ha_bdd hg_bdd hz_bdd
    hmean hg_meas hW_meas hcond_ℓ hcond_W ha_pess
  have hel := eluderComplexityBoundBounded_linear_le_sqrtT hd hT hb hDa hreg_nn hX_bdd
  exact h1.trans (measureReal_mono fun ω ⟨hsafe, hreg⟩ ↦ ⟨hsafe,
    hreg.trans (by linarith [mul_le_mul_of_nonneg_left hel (by positivity : 0 ≤ D_ℓ * D_a / b)])⟩)

/-! ### Big-O Reductions for Corollaries 5.4 and 6.2 -/

/-- Logarithmic upper bound on `log (1 + T * D_a ^ 2 / (d * lam))` in terms of
`log (2 + m * T / (d * δ))`. -/
theorem log_vaw_le_mul {d T m : ℕ} {D_a lam δ : ℝ} (hd : 1 ≤ d) (hT : 1 ≤ T) (hm : 1 ≤ m)
    (hlam : 0 < lam) (hδ : δ ∈ Set.Ioo 0 1) :
    Real.log (1 + (T : ℝ) * D_a ^ 2 / ((d : ℝ) * lam)) ≤
      (2 * Real.log (1 + D_a ^ 2 / lam) + 2) * Real.log (2 + (m : ℝ) * T / ((d : ℝ) * δ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hδ0 := hδ.1; have hL_ge := log_two_add_div_ge hm hT hd hδ0
  have hTd : (T : ℝ) / d ≤ 2 + (m : ℝ) * T / ((d : ℝ) * δ) := by
    have h1 : (T : ℝ) / d ≤ (m : ℝ) * T / ((d : ℝ) * δ) := by
      rw [div_le_div_iff₀ hd_pos (mul_pos hd_pos hδ0)]
      have hmd : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
      have hTδ : (T : ℝ) * ((d : ℝ) * δ) ≤ (T : ℝ) * ((d : ℝ) * 1) := by gcongr; exact hδ.2.le
      nlinarith [mul_le_mul_of_nonneg_right hmd (by positivity : 0 ≤ (T : ℝ) * d)]
    linarith
  have hmul : 1 + (T : ℝ) * D_a ^ 2 / ((d : ℝ) * lam) ≤
      (1 + D_a ^ 2 / lam) * (2 + (m : ℝ) * T / ((d : ℝ) * δ)) := by
    rw [show 1 + (T : ℝ) * D_a ^ 2 / ((d : ℝ) * lam) = 1 + ((T : ℝ) / d) * (D_a ^ 2 / lam) by ring]
    have : 0 ≤ (m : ℝ) * T / ((d : ℝ) * δ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hTd (show 0 ≤ D_a ^ 2 / lam by positivity)]
  have hlg := (Real.log_le_log (by positivity) hmul).trans_eq
    (Real.log_mul (by positivity) (by positivity))
  have h1nn : 0 ≤ Real.log (1 + D_a ^ 2 / lam) :=
    Real.log_nonneg (by linarith [show 0 ≤ D_a ^ 2 / lam by positivity])
  nlinarith [mul_le_mul_of_nonneg_left
    (by linarith : (1 : ℝ) ≤ 2 * Real.log (2 + (m : ℝ) * T / ((d : ℝ) * δ))) h1nn]

/-- Logarithmic upper bound `log (m / δ) ≤ 3 * d * log (2 + m * T / (d * δ))`. -/
theorem log_m_inv_le {m T d : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hT : 1 ≤ T) (hd : 1 ≤ d)
    (hδ : δ ∈ Set.Ioo 0 1) :
    Real.log ((m : ℝ) / δ) ≤ 3 * (d : ℝ) * Real.log (2 + (m : ℝ) * T / ((d : ℝ) * δ)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have hδ0 := hδ.1
  set L := Real.log (2 + (m : ℝ) * T / ((d : ℝ) * δ))
  have hL_ge := log_two_add_div_ge hm hT hd hδ0
  have hmul : (m : ℝ) / δ ≤ (d : ℝ) * (2 + (m : ℝ) * T / ((d : ℝ) * δ)) := by
    have := div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hm_pos.le (Nat.one_le_cast.mpr hT)) hδ0.le
    rw [mul_add, show (d : ℝ) * ((m : ℝ) * T / ((d : ℝ) * δ)) = (m : ℝ) * T / δ by
      field_simp [hd_pos.ne', hδ0.ne']]; linarith
  have hlg := (Real.log_le_log (div_pos hm_pos hδ0) hmul).trans_eq
    (Real.log_mul hd_pos.ne' (by positivity))
  have hlogd : Real.log (d : ℝ) ≤ (d : ℝ) := (Real.log_le_sub_one_of_pos hd_pos).trans (by linarith)
  have hdL : (d : ℝ) ≤ (d : ℝ) * (2 * L) := le_mul_of_one_le_right hd_pos.le (by linarith)
  have hLd : L ≤ (d : ℝ) * L := le_mul_of_one_le_left (by linarith) (Nat.one_le_cast.mpr hd)
  linarith [show (d : ℝ) * (2 * L) + (d : ℝ) * L = 3 * (d : ℝ) * L by ring]

/-- Generic polytopic big-O bound for any online-regression regret budget `regOR` satisfying
`0 ≤ regOR ≤ K_or * d * log (2 + m * T / (d * δ))`. -/
theorem polytopic_bigO_of_regOR_le {m d T : ℕ} {b D_a D_ℓ δ regOR K_or : ℝ} (hm : 1 ≤ m)
    (hd : 1 ≤ d) (hT : 1 ≤ T) (hb : 0 < b) (hDa : 0 ≤ D_a) (hDℓ : 0 ≤ D_ℓ) (hbDa : b ≤ D_a)
    (hKor : 0 ≤ K_or) (hreg_nn : 0 ≤ regOR) (hδ : δ ∈ Set.Ioo 0 1)
    {X_act : Set (EuclideanSpace ℝ (Fin d))} (hX_bdd : ∀ a' ∈ X_act, ‖a'‖ ≤ D_a)
    (hreg_le : regOR ≤ K_or * (d : ℝ) * Real.log (2 + (m : ℝ) * T / ((d : ℝ) * δ))) :
    let B_f := D_a + b; let κ_bar := D_ℓ * D_a / b
    let C_E := (2 / Real.log (3 / 2)) * (2 * Real.log (5 * max 5 (8 * D_a ^ 2)) + 1)
    let K_U := 20 * K_or + 16 * D_a + 2
    let C := 1 + D_ℓ * D_a * (K_U + C_E * K_U + 8 * D_a * C_E) + 28 * D_ℓ * D_a * D_a
    0 < C ∧ κ_bar * eluderComplexityBoundBounded (linearActionClassSub X_act b) B_f regOR T *
        (m : ℝ) + 2 * D_ℓ * D_a * Real.sqrt T +
        (2 * D_ℓ * D_a + 2 * B_f * κ_bar) * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)) ≤
      C * ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
        Real.log (2 + (m : ℝ) * T / ((d : ℝ) * δ)) := by
  dsimp only
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h1m : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have h1d : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; have hδ0 := hδ.1
  have hc32 : (0 : ℝ) < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hL_ge := log_two_add_div_ge hm hT hd hδ0
  set L := Real.log (2 + (m : ℝ) * T / ((d : ℝ) * δ)); have hL_pos : 0 < L := by linarith
  set C_E := (2 / Real.log (3 / 2)) * (2 * Real.log (5 * max 5 (8 * D_a ^ 2)) + 1)
  set K_U := 20 * K_or + 16 * D_a + 2
  have hlog_md_le : Real.log (1 / (δ / m)) ≤ 3 * (d : ℝ) * L := by
    rw [one_div_div]; exact log_m_inv_le hm hT hd hδ
  have hlog_inv_le : Real.log (1 / δ) ≤ 3 * (d : ℝ) * L := by
    refine (Real.log_le_log (one_div_pos.mpr hδ0) ?_).trans hlog_md_le
    rw [one_div_div, div_le_div_iff₀ hδ0 hδ0]; exact mul_le_mul_of_nonneg_right h1m hδ0.le
  have hCE_pos : 0 < C_E := by
    have : 0 ≤ Real.log (5 * max 5 (8 * D_a ^ 2)) :=
      Real.log_nonneg (by linarith [le_max_left (5 : ℝ) (8 * D_a ^ 2)])
    dsimp [C_E]; positivity
  have hKU_ge : 2 ≤ K_U := by dsimp [K_U]; linarith
  refine ⟨by positivity, ?_⟩
  have hDa_b : 1 ≤ D_a / b := (one_le_div hb).mpr hbDa
  have hd2L : 1 ≤ (d : ℝ) * (2 * L) := one_le_mul_of_one_le_of_one_le h1d (by linarith)
  have hsqrtT_ge : 1 ≤ Real.sqrt T := by simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hT)
  set U : ℝ := (20 * regOR + 4 * (D_a + b) + 1) * (d : ℝ) * L
  have hU_le : U ≤ K_U * (d : ℝ) ^ 2 * L ^ 2 := by
    have h41 : 4 * (D_a + b) + 1 ≤ (16 * D_a + 2) * ((d : ℝ) * L) := by
      have h16 : 4 * (D_a + b) + 1 ≤ 8 * D_a + 1 := by linarith [hbDa]
      have h17 := le_mul_of_one_le_right (by positivity : 0 ≤ 8 * D_a + 1) hd2L
      exact h16.trans (h17.trans_eq (by ring))
    have hR : 20 * regOR + 4 * (D_a + b) + 1 ≤ K_U * ((d : ℝ) * L) := by
      have h20 := mul_le_mul_of_nonneg_left hreg_le (by norm_num : (0 : ℝ) ≤ 20)
      have hadd := add_le_add h20 h41
      rw [← add_assoc] at hadd
      exact hadd.trans_eq (by dsimp [K_U]; ring)
    rw [show U = (20 * regOR + 4 * (D_a + b) + 1) * ((d : ℝ) * L) by dsimp [U]; ring]
    exact (mul_le_mul_of_nonneg_right hR (by positivity)).trans_eq (by ring)
  have hsqrtU : Real.sqrt (U * (T : ℝ)) ≤ K_U * (d : ℝ) * Real.sqrt T * L := by
    have hKU2 : K_U ≤ K_U ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_left (by positivity) (by linarith [hKU_ge])
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hU_T : U * (T : ℝ) ≤ (K_U * (d : ℝ) ^ 2 * L ^ 2) * (Real.sqrt T) ^ 2 := by
      rw [Real.sq_sqrt hT_pos.le]; exact mul_le_mul_of_nonneg_right hU_le hT_pos.le
    have hsq_KU : (K_U * (d : ℝ) ^ 2 * L ^ 2) * (Real.sqrt T) ^ 2 ≤
        (K_U ^ 2 * (d : ℝ) ^ 2 * L ^ 2) * (Real.sqrt T) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKU2 (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
    exact (hU_T.trans hsq_KU).trans_eq (by ring)
  set P_unit : ℝ := ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T * L
  have hP_nn : 0 ≤ P_unit := by positivity
  have hel_opt := eluderComplexityBoundBounded_linear_le_optimal hd hm hT hb hDa hreg_nn hδ hX_bdd
  have hκ_el : (D_ℓ * D_a / b) *
      eluderComplexityBoundBounded (linearActionClassSub X_act b) (D_a + b) regOR T * (m : ℝ) ≤
      (D_ℓ * D_a * (K_U + C_E * K_U + 8 * D_a * C_E)) * P_unit := by
    have h4Bf : 4 * (D_a + b) * C_E * (d : ℝ) * L ≤ 8 * D_a * C_E * (d : ℝ) * Real.sqrt T * L := by
      have hdb : 4 * (D_a + b) ≤ 8 * D_a := by linarith [hbDa]
      have h1 : 4 * (D_a + b) * C_E * (d : ℝ) * L ≤ 8 * D_a * C_E * (d : ℝ) * L :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hdb hCE_pos.le) hd_pos.le) hL_pos.le
      exact (h1.trans (le_mul_of_one_le_right (by positivity) hsqrtT_ge)).trans_eq (by ring)
    have h1 := mul_le_mul_of_nonneg_left hsqrtU (by positivity : 0 ≤ 1 + C_E)
    have hel_le : eluderComplexityBoundBounded (linearActionClassSub X_act b) (D_a + b) regOR T ≤
        (K_U + C_E * K_U + 8 * D_a * C_E) * (d : ℝ) * Real.sqrt T * L := by
      dsimp only at hel_opt
      exact (hel_opt.trans (add_le_add h1 h4Bf)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hel_le (by positivity : 0 ≤ D_ℓ * D_a / b)) hm_pos.le).trans_eq
      (by dsimp [P_unit]; field_simp [hb.ne'])
  have h2_ogd : 2 * D_ℓ * D_a * Real.sqrt T ≤ (4 * D_ℓ * D_a * D_a) * P_unit := by
    have h1 : 2 * D_ℓ * D_a * Real.sqrt T ≤
        2 * D_ℓ * D_a * Real.sqrt T * ((D_a / b) * ((m : ℝ) * ((d : ℝ) * (2 * L)))) :=
      le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le hDa_b
        (one_le_mul_of_one_le_of_one_le h1m hd2L))
    exact h1.trans_eq (by dsimp [P_unit]; field_simp [hb.ne']; ring)
  have hsqrt_2T : Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)) ≤ 4 * (d : ℝ) * Real.sqrt T * L := by
    rw [show 2 * (T : ℝ) * Real.log (1 / δ) = (T : ℝ) * (2 * Real.log (1 / δ)) by ring,
      Real.sqrt_mul hT_pos.le]
    have hdL : (1 / 2 : ℝ) ≤ (d : ℝ) * L :=
      (by linarith : (1 / 2 : ℝ) ≤ 1 * L).trans (mul_le_mul_of_nonneg_right h1d hL_pos.le)
    have hsq : 2 * Real.log (1 / δ) ≤ (4 * (d : ℝ) * L) ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hlog_inv_le zero_le_two
      have h6 : 6 * ((d : ℝ) * L) ≤ 16 * ((d : ℝ) * L) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hdL (by positivity : 0 ≤ (d : ℝ) * L)
        have h0 : 0 ≤ (d : ℝ) * L := by positivity
        linarith [show 16 * ((d : ℝ) * L) ^ 2 = 16 * (((d : ℝ) * L) * ((d : ℝ) * L)) by ring]
      exact (h2.trans_eq (by ring)).trans (h6.trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩)
      (Real.sqrt_nonneg T)).trans_eq (by ring)
  have h_az : (2 * D_ℓ * D_a + 2 * (D_a + b) * (D_ℓ * D_a / b)) *
      Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)) ≤ (24 * D_ℓ * D_a * D_a) * P_unit := by
    have hc1 : 2 * D_ℓ * D_a + 2 * (D_a + b) * (D_ℓ * D_a / b) ≤ 6 * D_ℓ * D_a * D_a / b := by
      have ha1 : 2 * D_ℓ * D_a ≤ 2 * D_ℓ * D_a * (D_a / b) :=
        le_mul_of_one_le_right (by positivity) hDa_b
      have ha2 : 2 * (D_a + b) * (D_ℓ * D_a / b) ≤ 2 * (D_a + D_a) * (D_ℓ * D_a / b) := by gcongr
      exact (add_le_add ha1 ha2).trans_eq (by field_simp [hb.ne']; ring)
    have hm1 := mul_le_mul (hc1.trans (le_mul_of_one_le_right (by positivity) h1m)) hsqrt_2T
      (Real.sqrt_nonneg _) (by positivity)
    exact hm1.trans_eq (by dsimp [P_unit]; field_simp [hb.ne']; ring)
  have hC_sum : (D_ℓ * D_a * (K_U + C_E * K_U + 8 * D_a * C_E) +
        4 * D_ℓ * D_a * D_a + 24 * D_ℓ * D_a * D_a) * P_unit ≤
      (1 + D_ℓ * D_a * (K_U + C_E * K_U + 8 * D_a * C_E) + 28 * D_ℓ * D_a * D_a) * P_unit :=
    mul_le_mul_of_nonneg_right (by linarith) hP_nn
  refine (add_le_add (add_le_add hκ_el h2_ogd) h_az).trans ?_
  calc
    D_ℓ * D_a * (K_U + C_E * K_U + 8 * D_a * C_E) * P_unit + 4 * D_ℓ * D_a * D_a * P_unit +
        24 * D_ℓ * D_a * D_a * P_unit
      = (D_ℓ * D_a * (K_U + C_E * K_U + 8 * D_a * C_E) + 4 * D_ℓ * D_a * D_a +
          24 * D_ℓ * D_a * D_a) * P_unit := by ring
    _ ≤ (1 + D_ℓ * D_a * (K_U + C_E * K_U + 8 * D_a * C_E) + 28 * D_ℓ * D_a * D_a) * P_unit :=
        hC_sum
    _ = (1 + D_ℓ * D_a * (K_U + C_E * K_U + 8 * D_a * C_E) + 28 * D_ℓ * D_a * D_a) *
          ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T * L := by dsimp [P_unit]; ring

private lemma polytopic_bigO_core {m d T : ℕ} {b lam D_a D_ℓ B_y δ : ℝ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hT : 1 ≤ T) (hb : 0 < b) (hlam : 0 < lam) (hDa : 0 ≤ D_a) (hDℓ : 0 ≤ D_ℓ) (hBy : 0 ≤ B_y)
    (hbDa : b ≤ D_a) (hδ : δ ∈ Set.Ioo 0 1) {X_act : Set (EuclideanSpace ℝ (Fin d))}
    (hX_bdd : ∀ a' ∈ X_act, ‖a'‖ ≤ D_a) :
    let regOR_m := linearVawRegOR d T lam D_a B_y b (δ / m)
    let B_f := D_a + b; let κ_bar := D_ℓ * D_a / b
    let L_vaw := 2 * Real.log (1 + D_a ^ 2 / lam) + 2
    let K_or := 4 * lam + 2 * (B_y + D_a) ^ 2 * L_vaw + 40 * (B_y + D_a) ^ 2
    let C_E := (2 / Real.log (3 / 2)) * (2 * Real.log (5 * max 5 (8 * D_a ^ 2)) + 1)
    let K_U := 20 * K_or + 16 * D_a + 2
    let C := 1 + D_ℓ * D_a * (K_U + C_E * K_U + 8 * D_a * C_E) + 28 * D_ℓ * D_a * D_a
    0 < C ∧ κ_bar * eluderComplexityBoundBounded (linearActionClassSub X_act b) B_f regOR_m T *
        (m : ℝ) + 2 * D_ℓ * D_a * Real.sqrt T +
        (2 * D_ℓ * D_a + 2 * B_f * κ_bar) * Real.sqrt (2 * (T : ℝ) * Real.log (1 / δ)) ≤
      C * ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
        Real.log (2 + (m : ℝ) * T / ((d : ℝ) * δ)) := by
  dsimp only
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h1m : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have h1d : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; have hδ0 := hδ.1
  have hL_ge := log_two_add_div_ge hm hT hd hδ0
  have hlog_vaw_le := log_vaw_le_mul hd hT hm hlam hδ (D_a := D_a)
  set L := Real.log (2 + (m : ℝ) * T / ((d : ℝ) * δ))
  set L_vaw := 2 * Real.log (1 + D_a ^ 2 / lam) + 2
  set K_or := 4 * lam + 2 * (B_y + D_a) ^ 2 * L_vaw + 40 * (B_y + D_a) ^ 2
  have hLvaw_nn : 0 ≤ L_vaw := by
    have : 0 ≤ Real.log (1 + D_a ^ 2 / lam) :=
      Real.log_nonneg (by linarith [show 0 ≤ D_a ^ 2 / lam by positivity])
    linarith
  have hY_sq : (B_y + b) ^ 2 ≤ (B_y + D_a) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hreg_nn : 0 ≤ linearVawRegOR d T lam D_a B_y b (δ / m) := by
    have : 0 ≤ Real.log (1 + (T : ℝ) * D_a ^ 2 / ((d : ℝ) * lam)) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have : 0 ≤ Real.log (1 / (δ / m)) := by
      rw [one_div_div]; exact Real.log_nonneg ((one_le_div hδ0).mpr (hδ.2.le.trans h1m))
    rw [linearVawRegOR_def]; positivity
  have hreg_le : linearVawRegOR d T lam D_a B_y b (δ / m) ≤ K_or * (d : ℝ) * L := by
    rw [linearVawRegOR_def]
    have hd2L : 1 ≤ (d : ℝ) * (2 * L) := one_le_mul_of_one_le_of_one_le h1d (by linarith)
    have h1 : 2 * lam ≤ 4 * lam * (d : ℝ) * L :=
      (le_mul_of_one_le_right (by positivity) hd2L).trans_eq (by ring)
    have h2 : (B_y + b) ^ 2 * (d : ℝ) * Real.log (1 + (T : ℝ) * D_a ^ 2 / ((d : ℝ) * lam)) ≤
        (B_y + D_a) ^ 2 * ((d : ℝ) * (L_vaw * L)) := by
      rw [mul_assoc ((B_y + b) ^ 2)]
      exact mul_le_mul hY_sq (mul_le_mul_of_nonneg_left hlog_vaw_le hd_pos.le)
        (mul_nonneg hd_pos.le (Real.log_nonneg (le_add_of_nonneg_right (by positivity))))
        (by positivity)
    have h3 : (40 / 3 : ℝ) * (B_y + b) ^ 2 * Real.log (1 / (δ / m)) ≤
        40 * (B_y + D_a) ^ 2 * ((d : ℝ) * L) := by
      have hlog_md_nn : 0 ≤ Real.log (1 / (δ / m)) := by
        rw [one_div_div]; exact Real.log_nonneg ((one_le_div hδ0).mpr (hδ.2.le.trans h1m))
      have hlog_md_le : Real.log (1 / (δ / m)) ≤ 3 * (d : ℝ) * L := by
        rw [one_div_div]; exact log_m_inv_le hm hT hd hδ
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hY_sq (by positivity)) hlog_md_le hlog_md_nn
        (by positivity)).trans_eq (by ring)
    rw [mul_add]
    exact (add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left h2 zero_le_two)) h3).trans_eq
      (by dsimp [K_or]; ring)
  exact polytopic_bigO_of_regOR_le hm hd hT hb hDa hDℓ hbDa (by positivity) hreg_nn hδ hX_bdd
    hreg_le

/-- Norm bound `b ≤ D_a` inferred from `{a | ‖a‖ ≤ b} ⊆ A₀ ⊆ X_act` and `1 ≤ d`. -/
theorem ball_subset_norm_le {d : ℕ} (hd : 1 ≤ d) {b D_a : ℝ}
    {A₀ X_act : Set (EuclideanSpace ℝ (Fin d))} (hA₀_sub : A₀ ⊆ X_act)
    (hX_bdd : ∀ a' ∈ X_act, ‖a'‖ ≤ D_a) (hball : {a' : EuclideanSpace ℝ (Fin d) | ‖a'‖ ≤ b} ⊆ A₀)
    (hb : 0 ≤ b) : b ≤ D_a := by
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ b
  have he0 : ‖e0‖ = b := by simp [e0, abs_of_nonneg hb]
  exact he0 ▸ hX_bdd e0 (hA₀_sub (hball he0.le))

/-- Reduction of `log (2 + m * T / (d * δ))` to `2 * log (m * T / (d * δ))` when `2 * d ≤ m * T`
and `δ ∈ (0, 1 / 2]`. -/
theorem log_two_add_div_le_two_mul {m T d : ℕ} {δ : ℝ} (hd : 1 ≤ d) (h2d : 2 * d ≤ m * T)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Real.log (2 + (m : ℝ) * T / ((d : ℝ) * δ)) ≤ 2 * Real.log ((m : ℝ) * T / ((d : ℝ) * δ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h4 : (4 : ℝ) ≤ (m : ℝ) * T / ((d : ℝ) * δ) := by
    rw [le_div_iff₀ (mul_pos hd_pos hδ.1)]
    have : 2 * (d : ℝ) ≤ (m : ℝ) * T := by exact_mod_cast h2d
    nlinarith [hδ.2]
  have h1 := Real.log_le_log (by linarith) (by nlinarith : 2 + (m : ℝ) * T / ((d : ℝ) * δ) ≤
    ((m : ℝ) * T / ((d : ℝ) * δ)) ^ 2)
  rwa [Real.log_pow, Nat.cast_ofNat] at h1

/-- Reduction of `log (2 + m * T / (d * δ))` to `2 * log (2 + T / (d * δ))` when
`m ≤ T / (d * δ)`. -/
theorem log_two_add_mul_le_two_mul_log {m T d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hm_le : (m : ℝ) ≤ (T : ℝ) / ((d : ℝ) * δ)) :
    Real.log (2 + (m : ℝ) * T / ((d : ℝ) * δ)) ≤
      2 * Real.log (2 + (T : ℝ) / ((d : ℝ) * δ)) := by
  set r : ℝ := (T : ℝ) / ((d : ℝ) * δ)
  have hr_nn : 0 ≤ r := by positivity
  have hle : 2 + (m : ℝ) * T / ((d : ℝ) * δ) ≤ (2 + r) ^ 2 := by
    rw [show 2 + (m : ℝ) * T / ((d : ℝ) * δ) = 2 + (m : ℝ) * r by dsimp [r]; ring]
    nlinarith [mul_le_mul_of_nonneg_right hm_le hr_nn]
  have h1 := Real.log_le_log (by positivity : 0 < 2 + (m : ℝ) * T / ((d : ℝ) * δ)) hle
  rwa [Real.log_pow, Nat.cast_ofNat] at h1

/-- Worst-case `2 * D_ℓ * D_a * T` upper bound on polytopic constrained regret. -/
theorem polytopic_worst_case_regret_le {d m T : ℕ} {D_a D_ℓ b : ℝ} (hb : 0 < b)
    (hDℓ : 0 ≤ D_ℓ) {X_act : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act) (hX_bdd : ∀ a' ∈ X_act, ‖a'‖ ≤ D_a)
    {wStar : Fin m → EuclideanSpace ℝ (Fin d)} {a g : ℕ → EuclideanSpace ℝ (Fin d)}
    (ha_bdd : ∀ t < T, ‖a t‖ ≤ D_a) (hg_bdd : ∀ t < T, ‖g t‖ ≤ D_ℓ) :
    cumLoss (linearLoss d Unit) T a (fun _ ↦ ()) g -
      sInf ((fun a' ↦ fixedActionLoss (linearLoss d Unit) T a' (fun _ ↦ ()) g) ''
        {a' ∈ X_act | ∀ i : Fin m, @inner ℝ _ _ (wStar i) a' - b ≤ 0}) ≤
      2 * D_ℓ * D_a * (T : ℝ) := by
  set S_safe : Set (EuclideanSpace ℝ (Fin d)) :=
    {a' ∈ X_act | ∀ i : Fin m, @inner ℝ _ _ (wStar i) a' - b ≤ 0}
  have h0_safe : (0 : EuclideanSpace ℝ (Fin d)) ∈ S_safe :=
    ⟨h0, fun _ ↦ by simpa using hb.le⟩
  have hcum_le : cumLoss (linearLoss d Unit) T a (fun _ ↦ ()) g ≤ (T : ℝ) * (D_ℓ * D_a) := by
    rw [cumLoss_def]
    calc
      ∑ t ∈ Finset.range T, linearLoss d Unit (a t) () (g t)
        ≤ ∑ _t ∈ Finset.range T, D_ℓ * D_a := Finset.sum_le_sum fun t ht ↦ by
            rw [linearLoss_apply]
            exact (real_inner_le_norm (g t) (a t)).trans (mul_le_mul
              (hg_bdd t (Finset.mem_range.mp ht)) (ha_bdd t (Finset.mem_range.mp ht))
              (norm_nonneg _) hDℓ)
      _ = (T : ℝ) * (D_ℓ * D_a) := by simp
  have hsInf_ge : -((T : ℝ) * (D_ℓ * D_a)) ≤
      sInf ((fun a' ↦ fixedActionLoss (linearLoss d Unit) T a' (fun _ ↦ ()) g) '' S_safe) := by
    refine le_csInf (Set.Nonempty.image _ ⟨0, h0_safe⟩) ?_
    rintro _ ⟨a', ha', rfl⟩
    dsimp only; rw [fixedActionLoss_def]
    calc
      -((T : ℝ) * (D_ℓ * D_a)) = ∑ _t ∈ Finset.range T, -(D_ℓ * D_a) := by simp
      _ ≤ ∑ t ∈ Finset.range T, linearLoss d Unit a' () (g t) := Finset.sum_le_sum fun t ht ↦ by
          rw [linearLoss_apply]
          exact (abs_le.mp ((abs_real_inner_le_norm (g t) a').trans (mul_le_mul
            (hg_bdd t (Finset.mem_range.mp ht)) (hX_bdd a' ha'.1) (norm_nonneg _) hDℓ))).1
  linarith

/-- Small-horizon / many-constraint bound (`T / (d * δ) < m`) for polytopic constrained regret.
-/
theorem polytopic_caseB_bound {m d T : ℕ} {b D_a D_ℓ δ : ℝ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (hT : 1 ≤ T) (hb : 0 < b) (hDa : 0 ≤ D_a) (hDℓ : 0 ≤ D_ℓ) (hbDa : b ≤ D_a)
    (hδ : δ ∈ Set.Ioo 0 1) (hr_lt : (T : ℝ) / ((d : ℝ) * δ) < (m : ℝ)) :
    2 * D_ℓ * D_a * (T : ℝ) ≤
      (1 + 4 * D_ℓ * D_a ^ 2) * ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
        Real.log (2 + (T : ℝ) / ((d : ℝ) * δ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hT_lt : (T : ℝ) < (m : ℝ) * (d : ℝ) := by
    have h1 : (T : ℝ) < (m : ℝ) * ((d : ℝ) * δ) := (div_lt_iff₀ (mul_pos hd_pos hδ.1)).mp hr_lt
    have h2 : (m : ℝ) * ((d : ℝ) * δ) ≤ (m : ℝ) * ((d : ℝ) * 1) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hδ.2.le hd_pos.le) hm_pos.le
    linarith
  have hsqrtT_ge : 1 ≤ Real.sqrt T := by simpa using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hT)
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 + (T : ℝ) / ((d : ℝ) * δ)) := by
    simpa using log_two_add_div_ge (m := 1) le_rfl hT hd hδ.1
  have hDa_le : D_a ≤ D_a ^ 2 / b := by
    rw [le_div_iff₀ hb]
    have h1 := mul_le_mul_of_nonneg_left hbDa hDa
    linarith [show D_a * D_a = D_a ^ 2 by ring]
  have hT_le : (T : ℝ) ≤
      (m : ℝ) * (d : ℝ) * Real.sqrt T * (2 * Real.log (2 + (T : ℝ) / ((d : ℝ) * δ))) := by
    have h1 : (T : ℝ) ≤ (m : ℝ) * (d : ℝ) * Real.sqrt T :=
      hT_lt.le.trans (le_mul_of_one_le_right (by positivity) hsqrtT_ge)
    exact h1.trans (le_mul_of_one_le_right (by positivity) (by linarith))
  have hreg_le : 2 * D_ℓ * D_a * (T : ℝ) ≤
      (4 * D_ℓ * D_a ^ 2) * ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
        Real.log (2 + (T : ℝ) / ((d : ℝ) * δ)) := by
    have h1 : 2 * D_ℓ * D_a * (T : ℝ) ≤ 2 * D_ℓ * (D_a ^ 2 / b) *
        ((m : ℝ) * (d : ℝ) * Real.sqrt T * (2 * Real.log (2 + (T : ℝ) / ((d : ℝ) * δ)))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hDa_le (by positivity)) hT_le
        (Nat.cast_nonneg T) (by positivity)
    exact h1.trans_eq (by ring)
  have hP_nn : 0 ≤ ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
      Real.log (2 + (T : ℝ) / ((d : ℝ) * δ)) := by
    have : 0 ≤ Real.log (2 + (T : ℝ) / ((d : ℝ) * δ)) := by linarith
    positivity
  refine hreg_le.trans ?_
  rw [mul_assoc (4 * D_ℓ * D_a ^ 2), mul_assoc (4 * D_ℓ * D_a ^ 2),
    mul_assoc (1 + 4 * D_ℓ * D_a ^ 2), mul_assoc (1 + 4 * D_ℓ * D_a ^ 2)]
  exact mul_le_mul_of_nonneg_right (by linarith) hP_nn

universe u

/-- **Corollary 6.2 (`cor:ex:linearalgorithmbound`, unconditional polytopic big-O bound)**: given
hyperparameters `lam > 0`, `D_a, D_ℓ, B_y ≥ 0`, there exists a universal constant `C > 0`
(depending only on `lam, D_a, D_ℓ, B_y`) such that for all probability spaces, `1 ≤ m`, `1 ≤ d`,
`1 ≤ T`, `0 < b`, `δ ∈ (0, 1)`, and valid polytopic inputs, with probability at least `1 - 3 * δ`,
all `m` constraints hold on all `T` rounds and regret is
`≤ C * (m * d / b) * √T * log (2 + T / (d * δ))`. -/
theorem cor_polytopic_algorithm_bigO_unconditional {lam D_a D_ℓ B_y : ℝ} (hlam : 0 < lam)
    (hDa : 0 ≤ D_a) (hDℓ : 0 ≤ D_ℓ) (hBy : 0 ≤ B_y) :
    ∃ C > 0, ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      {ℱ 𝒢 : Filtration ℕ mΩ} {d m : ℕ} (hm : 1 ≤ m) {T : ℕ} {b δ : ℝ}
      {X_act A₀ : Set (EuclideanSpace ℝ (Fin d))} {wStar : Fin m → EuclideanSpace ℝ (Fin d)}
      {a g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (zVec : Fin m → ℕ → Ω → ℝ)
      (a_init : EuclideanSpace ℝ (Fin d)),
      1 ≤ d → 1 ≤ T → 0 < b → δ ∈ Set.Ioo 0 1 →
      IsClosed X_act → Convex ℝ X_act → (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act →
      (∀ a' ∈ X_act, ‖a'‖ ≤ D_a) → A₀.Nonempty → A₀ ⊆ X_act →
      A₀ ⊆ {a' : EuclideanSpace ℝ (Fin d) | ‖a'‖ ≤ b} →
      {a' : EuclideanSpace ℝ (Fin d) | ‖a'‖ ≤ b} ⊆ A₀ →
      (∀ i, ‖wStar i‖ ≤ 1) →
      (∀ t < T, StronglyMeasurable[𝒢 t] (a t)) →
      (∀ i, ∀ t < T, StronglyMeasurable[𝒢 (t + 1)] (zVec i t)) →
      (∀ t < T, ∀ ω, ‖a t ω‖ ≤ D_a) → (∀ t < T, ∀ ω, ‖g t ω‖ ≤ D_ℓ) →
      (∀ i, ∀ t < T, ∀ ω, |zVec i t ω| ≤ B_y) →
      (∀ i, ∀ t < T, P[zVec i t | 𝒢 t] =ᵐ[P] fun ω ↦ @inner ℝ _ _ (wStar i) (a t ω) - b) →
      (∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω))) →
      (∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ polytopicWidth hm
        (fun i ↦ linearVawVersionSpace T lam D_a B_y b (δ / m) (a · ω) (zVec i · ω) t)
        (a t ω))) →
      (∀ t < T, P[fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω) | ℱ t] =ᵐ[P] fun ω ↦
        ∫ a', @inner ℝ _ _ (g t ω) a'
          ∂(polytopicScaledOracleDist hm T lam D_a D_ℓ B_y b δ X_act a g zVec a_init t ω)) →
      (∀ t < T,
        P[fun ω ↦ polytopicWidth hm (fun i ↦
            linearVawVersionSpace T lam D_a B_y b (δ / m) (a · ω) (zVec i · ω) t) (a t ω) |
          ℱ t] =ᵐ[P]
        fun ω ↦ ∫ a', polytopicWidth hm (fun i ↦
            linearVawVersionSpace T lam D_a B_y b (δ / m) (a · ω) (zVec i · ω) t) a'
          ∂(polytopicScaledOracleDist hm T lam D_a D_ℓ B_y b δ X_act a g zVec a_init t ω)) →
      (∀ t < T, ∀ ω, a t ω ∈ polytopicPessimisticSet X_act
        (fun i ↦ linearVawVersionSpace T lam D_a B_y b (δ / m) (a · ω) (zVec i · ω) t)) →
      1 - 3 * δ ≤ P.real {ω |
        (∀ i : Fin m, ∀ t < T, IsSafeAction (fun p : EuclideanSpace ℝ (Fin d) × Unit ↦
          @inner ℝ _ _ (wStar i) p.1 - b) (a t ω) ()) ∧
        cumLoss (linearLoss d Unit) T (a · ω) (fun _ ↦ ()) (g · ω) -
          sInf ((fun a' ↦ fixedActionLoss (linearLoss d Unit) T a' (fun _ ↦ ()) (g · ω)) ''
            {a' ∈ X_act | ∀ i : Fin m, @inner ℝ _ _ (wStar i) a' - b ≤ 0}) ≤
          C * ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
            Real.log (2 + (T : ℝ) / ((d : ℝ) * δ))} := by
  let L_vaw := 2 * Real.log (1 + D_a ^ 2 / lam) + 2
  let K_or := 4 * lam + 2 * (B_y + D_a) ^ 2 * L_vaw + 40 * (B_y + D_a) ^ 2
  let C_E := (2 / Real.log (3 / 2)) * (2 * Real.log (5 * max 5 (8 * D_a ^ 2)) + 1)
  let K_U := 20 * K_or + 16 * D_a + 2
  let C_core := 1 + D_ℓ * D_a * (K_U + C_E * K_U + 8 * D_a * C_E) + 28 * D_ℓ * D_a * D_a
  let C := max (3 * C_core) (1 + 4 * D_ℓ * D_a ^ 2)
  have hC_pos : 0 < C := lt_max_of_lt_right (by positivity)
  refine ⟨C, hC_pos, fun {Ω mΩ P _ ℱ 𝒢 d m} hm {T b δ X_act A₀ wStar a g} zVec a_init hd hT
      hb hδ hX_closed hX_conv h0 hX_bdd hA₀_ne hA₀_sub hA₀_ball hball_A₀ hwStar ha_meas hz_meas
      ha_bdd hg_bdd hz_bdd hmean hg_meas hW_meas hcond_ℓ hcond_W ha_pess ↦ ?_⟩
  have hbDa := ball_subset_norm_le hd hA₀_sub hX_bdd hball_A₀ hb.le
  have hmain := cor_polytopic_algorithm_bound hd hm hT hb hlam hDa hDℓ hBy hδ hX_closed hX_conv h0
    hX_bdd hA₀_ne hA₀_sub hA₀_ball hwStar zVec a_init ha_meas hz_meas ha_bdd hg_bdd hz_bdd
    hmean hg_meas hW_meas hcond_ℓ hcond_W ha_pess
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (2 + (T : ℝ) / ((d : ℝ) * δ)) := by
    simpa using log_two_add_div_ge (m := 1) le_rfl hT hd hδ.1
  have hlog_nn : 0 ≤ Real.log (2 + (T : ℝ) / ((d : ℝ) * δ)) := by linarith
  by_cases hm_le : (m : ℝ) ≤ (T : ℝ) / ((d : ℝ) * δ)
  · obtain ⟨hC₀, hbig⟩ := polytopic_bigO_core hm hd hT hb hlam hDa hDℓ hBy hbDa hδ hX_bdd
    have hC₀' : 0 < C_core := hC₀
    have hlog := log_two_add_mul_le_two_mul_log hδ.1 hm_le
    have hle_C : 2 * C_core ≤ C := (by linarith : 2 * C_core ≤ 3 * C_core).trans (le_max_left _ _)
    refine hmain.trans (measureReal_mono fun ω ⟨hsafe, hreg⟩ ↦ ⟨hsafe, ?_⟩)
    have h1 : C_core * ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
          Real.log (2 + (m : ℝ) * T / ((d : ℝ) * δ)) ≤
        C * ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
          Real.log (2 + (T : ℝ) / ((d : ℝ) * δ)) := by
      have ha1 := mul_le_mul_of_nonneg_left hlog
        (show 0 ≤ C_core * ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T by positivity)
      have ha2 : 2 * C_core * (((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
            Real.log (2 + (T : ℝ) / ((d : ℝ) * δ))) ≤
          C * (((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
            Real.log (2 + (T : ℝ) / ((d : ℝ) * δ))) :=
        mul_le_mul_of_nonneg_right hle_C (by positivity)
      linarith [show C_core * ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
            (2 * Real.log (2 + (T : ℝ) / ((d : ℝ) * δ))) =
          2 * C_core * (((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
            Real.log (2 + (T : ℝ) / ((d : ℝ) * δ))) by ring,
        show C * ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
            Real.log (2 + (T : ℝ) / ((d : ℝ) * δ)) =
          C * (((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
            Real.log (2 + (T : ℝ) / ((d : ℝ) * δ))) by ring]
    exact (hreg.trans hbig).trans h1
  · push Not at hm_le
    have hcaseB := polytopic_caseB_bound hm hd hT hb hDa hDℓ hbDa hδ hm_le
    have hle_C : 1 + 4 * D_ℓ * D_a ^ 2 ≤ C := le_max_right _ _
    refine hmain.trans (measureReal_mono fun ω ⟨hsafe, _⟩ ↦ ⟨hsafe, ?_⟩)
    have hwc := polytopic_worst_case_regret_le (wStar := wStar) hb hDℓ h0 hX_bdd
      (fun t ht ↦ ha_bdd t ht ω) (fun t ht ↦ hg_bdd t ht ω)
    have hC_mul : (1 + 4 * D_ℓ * D_a ^ 2) * ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
          Real.log (2 + (T : ℝ) / ((d : ℝ) * δ)) ≤
        C * ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
          Real.log (2 + (T : ℝ) / ((d : ℝ) * δ)) := by
      rw [mul_assoc (1 + 4 * D_ℓ * D_a ^ 2), mul_assoc (1 + 4 * D_ℓ * D_a ^ 2),
        mul_assoc C, mul_assoc C]
      exact mul_le_mul_of_nonneg_right hle_C (by positivity)
    exact (hwc.trans hcaseB).trans hC_mul

/-- **Corollary 6.2 (`cor:ex:linearalgorithmbound`, literal `log (T / (d * δ))` regime)**: given
hyperparameters `lam > 0`, `D_a, D_ℓ, B_y ≥ 0`, there exists a universal constant `C > 0`
(depending only on `lam, D_a, D_ℓ, B_y`) such that when `2 * d ≤ T` and `δ ∈ Set.Ioc 0 (1 / 2)`,
with probability at least `1 - 3 * δ`, all `m` constraints hold on all `T` rounds and regret is
bounded by `C * (m * d / b) * √T * log (T / (d * δ))`. -/
theorem cor_polytopic_algorithm_bigO {lam D_a D_ℓ B_y : ℝ} (hlam : 0 < lam) (hDa : 0 ≤ D_a)
    (hDℓ : 0 ≤ D_ℓ) (hBy : 0 ≤ B_y) :
    ∃ C > 0, ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      {ℱ 𝒢 : Filtration ℕ mΩ} {d m : ℕ} (hm : 1 ≤ m) {T : ℕ} {b δ : ℝ}
      {X_act A₀ : Set (EuclideanSpace ℝ (Fin d))} {wStar : Fin m → EuclideanSpace ℝ (Fin d)}
      {a g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (zVec : Fin m → ℕ → Ω → ℝ)
      (a_init : EuclideanSpace ℝ (Fin d)),
      1 ≤ d → 1 ≤ T → 2 * d ≤ T → 0 < b → δ ∈ Set.Ioc 0 (1 / 2 : ℝ) →
      IsClosed X_act → Convex ℝ X_act → (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act →
      (∀ a' ∈ X_act, ‖a'‖ ≤ D_a) → A₀.Nonempty → A₀ ⊆ X_act →
      A₀ ⊆ {a' : EuclideanSpace ℝ (Fin d) | ‖a'‖ ≤ b} →
      {a' : EuclideanSpace ℝ (Fin d) | ‖a'‖ ≤ b} ⊆ A₀ →
      (∀ i, ‖wStar i‖ ≤ 1) →
      (∀ t < T, StronglyMeasurable[𝒢 t] (a t)) →
      (∀ i, ∀ t < T, StronglyMeasurable[𝒢 (t + 1)] (zVec i t)) →
      (∀ t < T, ∀ ω, ‖a t ω‖ ≤ D_a) → (∀ t < T, ∀ ω, ‖g t ω‖ ≤ D_ℓ) →
      (∀ i, ∀ t < T, ∀ ω, |zVec i t ω| ≤ B_y) →
      (∀ i, ∀ t < T, P[zVec i t | 𝒢 t] =ᵐ[P] fun ω ↦ @inner ℝ _ _ (wStar i) (a t ω) - b) →
      (∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω))) →
      (∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ polytopicWidth hm
        (fun i ↦ linearVawVersionSpace T lam D_a B_y b (δ / m) (a · ω) (zVec i · ω) t)
        (a t ω))) →
      (∀ t < T, P[fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω) | ℱ t] =ᵐ[P] fun ω ↦
        ∫ a', @inner ℝ _ _ (g t ω) a'
          ∂(polytopicScaledOracleDist hm T lam D_a D_ℓ B_y b δ X_act a g zVec a_init t ω)) →
      (∀ t < T,
        P[fun ω ↦ polytopicWidth hm (fun i ↦
            linearVawVersionSpace T lam D_a B_y b (δ / m) (a · ω) (zVec i · ω) t) (a t ω) |
          ℱ t] =ᵐ[P]
        fun ω ↦ ∫ a', polytopicWidth hm (fun i ↦
            linearVawVersionSpace T lam D_a B_y b (δ / m) (a · ω) (zVec i · ω) t) a'
          ∂(polytopicScaledOracleDist hm T lam D_a D_ℓ B_y b δ X_act a g zVec a_init t ω)) →
      (∀ t < T, ∀ ω, a t ω ∈ polytopicPessimisticSet X_act
        (fun i ↦ linearVawVersionSpace T lam D_a B_y b (δ / m) (a · ω) (zVec i · ω) t)) →
      1 - 3 * δ ≤ P.real {ω |
        (∀ i : Fin m, ∀ t < T, IsSafeAction (fun p : EuclideanSpace ℝ (Fin d) × Unit ↦
          @inner ℝ _ _ (wStar i) p.1 - b) (a t ω) ()) ∧
        cumLoss (linearLoss d Unit) T (a · ω) (fun _ ↦ ()) (g · ω) -
          sInf ((fun a' ↦ fixedActionLoss (linearLoss d Unit) T a' (fun _ ↦ ()) (g · ω)) ''
            {a' ∈ X_act | ∀ i : Fin m, @inner ℝ _ _ (wStar i) a' - b ≤ 0}) ≤
          C * ((m : ℝ) * (d : ℝ) / b) * Real.sqrt T *
            Real.log ((T : ℝ) / ((d : ℝ) * δ))} := by
  obtain ⟨C₀, hC₀, hprob⟩ := cor_polytopic_algorithm_bigO_unconditional hlam hDa hDℓ hBy
  refine ⟨2 * C₀, by linarith, fun {Ω mΩ P _ ℱ 𝒢 d m} hm {T b δ X_act A₀ wStar a g} zVec
      a_init hd hT h2d hb hδ hX_closed hX_conv h0 hX_bdd hA₀_ne hA₀_sub hA₀_ball hball_A₀ hwStar
      ha_meas hz_meas ha_bdd hg_bdd hz_bdd hmean hg_meas hW_meas hcond_ℓ hcond_W ha_pess ↦ ?_⟩
  have h1 := hprob hm zVec a_init hd hT hb ⟨hδ.1, lt_of_le_of_lt hδ.2 (by norm_num)⟩
    hX_closed hX_conv h0 hX_bdd hA₀_ne hA₀_sub hA₀_ball hball_A₀ hwStar ha_meas hz_meas ha_bdd
    hg_bdd hz_bdd hmean hg_meas hW_meas hcond_ℓ hcond_W ha_pess
  refine h1.trans (measureReal_mono fun ω ⟨hsafe, hreg⟩ ↦ ⟨hsafe, ?_⟩)
  have hlog := log_two_add_div_le_two_mul (m := 1) hd (by simpa using h2d) hδ
  simp only [Nat.cast_one, one_mul] at hlog
  exact hreg.trans ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq (by ring))

/-- **Corollary 5.4 (`cor:ex:linearalgorithmbound`, unconditional order-of-magnitude bound)**:
given hyperparameters `lam > 0`, `D_a, D_ℓ, B_y ≥ 0`, there exists a universal constant `C > 0`
(depending only on `lam, D_a, D_ℓ, B_y`) such that for all probability spaces, `1 ≤ T`, `1 ≤ d`,
`0 < b`, `δ ∈ (0, 1)`, and valid single-constraint linear inputs, with probability at least
`1 - 3 * δ`, every played action is safe and
`constrainedRegret ≤ C * (d / b) * √T * log (2 + T / (d * δ))`. -/
theorem cor_linear_algorithm_bigO_unconditional {lam D_a D_ℓ B_y : ℝ} (hlam : 0 < lam)
    (hDa : 0 ≤ D_a) (hDℓ : 0 ≤ D_ℓ) (hBy : 0 ≤ B_y) :
    ∃ C > 0, ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      {ℱ 𝒢 : Filtration ℕ mΩ} {d T : ℕ} {b δ : ℝ}
      {X_act A₀ : Set (EuclideanSpace ℝ (Fin d))} {wStar : EuclideanSpace ℝ (Fin d)}
      {a g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (zScalar : ℕ → Ω → ℝ)
      (a_init : EuclideanSpace ℝ (Fin d)),
      1 ≤ d → 1 ≤ T → 0 < b → δ ∈ Set.Ioo 0 1 →
      IsClosed X_act → Convex ℝ X_act → (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act →
      (∀ a' ∈ X_act, ‖a'‖ ≤ D_a) → A₀.Nonempty → A₀ ⊆ X_act →
      A₀ ⊆ {a' : EuclideanSpace ℝ (Fin d) | ‖a'‖ ≤ b} →
      {a' : EuclideanSpace ℝ (Fin d) | ‖a'‖ ≤ b} ⊆ A₀ →
      ‖wStar‖ ≤ 1 →
      (∀ t < T, StronglyMeasurable[𝒢 t] (a t)) →
      (∀ t < T, StronglyMeasurable[𝒢 (t + 1)] (zScalar t)) →
      (∀ t < T, ∀ ω, ‖a t ω‖ ≤ D_a) → (∀ t < T, ∀ ω, ‖g t ω‖ ≤ D_ℓ) →
      (∀ t < T, ∀ ω, |zScalar t ω| ≤ B_y) →
      (∀ t < T, P[zScalar t | 𝒢 t] =ᵐ[P] fun ω ↦ @inner ℝ _ _ wStar (a t ω) - b) →
      (∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω))) →
      (∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦
        ProbabilityTheory.classWidth
          (linearVawVersionSpace T lam D_a B_y b δ (a · ω) (zScalar · ω) t) (a t ω, ()))) →
      (∀ t < T, P[fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω) | ℱ t] =ᵐ[P] fun ω ↦
        ∫ a', @inner ℝ _ _ (g t ω) a'
          ∂(linearScaledOracleDist T lam D_a D_ℓ B_y b δ X_act a g zScalar a_init t ω)) →
      (∀ t < T,
        P[fun ω ↦ ProbabilityTheory.classWidth
            (linearVawVersionSpace T lam D_a B_y b δ (a · ω) (zScalar · ω) t) (a t ω, ()) |
          ℱ t] =ᵐ[P]
        fun ω ↦ ∫ a', ProbabilityTheory.classWidth
            (linearVawVersionSpace T lam D_a B_y b δ (a · ω) (zScalar · ω) t) (a', ())
          ∂(linearScaledOracleDist T lam D_a D_ℓ B_y b δ X_act a g zScalar a_init t ω)) →
      (∀ t < T, ∀ ω, a t ω ∈ pessimisticSet X_act
        (linearVawVersionSpace T lam D_a B_y b δ (a · ω) (zScalar · ω) t) ()) →
      1 - 3 * δ ≤ P.real {ω |
        (∀ t < T, IsSafeAction (fun p : EuclideanSpace ℝ (Fin d) × Unit ↦
          @inner ℝ _ _ wStar p.1 - b) (a t ω) ()) ∧
        constrainedRegret X_act (linearLoss d Unit)
          (fun p : EuclideanSpace ℝ (Fin d) × Unit ↦ @inner ℝ _ _ wStar p.1 - b)
          T (a · ω) (fun _ ↦ ()) (g · ω) ≤
          C * ((d : ℝ) / b) * Real.sqrt T * Real.log (2 + (T : ℝ) / ((d : ℝ) * δ))} := by
  obtain ⟨C, hC, hprob⟩ := cor_polytopic_algorithm_bigO_unconditional hlam hDa hDℓ hBy
  refine ⟨C, hC, fun {Ω mΩ P _ ℱ 𝒢 d T b δ X_act A₀ wStar a g} zScalar a_init hd hT hb hδ
      hX_closed hX_conv h0 hX_bdd hA₀_ne hA₀_sub hA₀_ball hball_A₀ hwStar ha_meas hz_meas ha_bdd
      hg_bdd hz_bdd hmean hg_meas hW_meas hcond_ℓ hcond_W ha_pess ↦ ?_⟩
  have h1 := hprob (m := 1) le_rfl (fun _ ↦ zScalar) a_init hd hT hb hδ hX_closed hX_conv h0
    hX_bdd hA₀_ne hA₀_sub hA₀_ball hball_A₀ (fun _ ↦ hwStar) ha_meas (fun _ ↦ hz_meas) ha_bdd
    hg_bdd (fun _ ↦ hz_bdd) (fun _ ↦ hmean) hg_meas
    (fun t ht ↦ by simpa only [polytopicWidth_finOne, Nat.cast_one, div_one] using hW_meas t ht)
    (fun t ht ↦ by simpa only [polytopicScaledOracleDist_finOne] using hcond_ℓ t ht)
    (fun t ht ↦ by
      simpa only [polytopicWidth_finOne, polytopicScaledOracleDist_finOne, Nat.cast_one, div_one]
        using hcond_W t ht)
    (fun t ht ω ↦ by
      simpa only [polytopicPessimisticSet_finOne, Nat.cast_one, div_one] using ha_pess t ht ω)
  simp only [Nat.cast_one, one_mul] at h1
  refine h1.trans (measureReal_mono fun ω ⟨hsafe, hreg⟩ ↦ ⟨fun t ht ↦ hsafe 0 t ht, ?_⟩)
  rw [constrainedRegret_def, bestSafeLoss_def]
  simpa only [hindsightSafeSet_finOne_eq hT X_act wStar b] using hreg

/-- **Corollary 5.4 (`cor:ex:linearalgorithmbound`, literal `log (T / (d * δ))` regime)**: given
hyperparameters `lam > 0`, `D_a, D_ℓ, B_y ≥ 0`, there exists a universal constant `C > 0`
(depending only on `lam, D_a, D_ℓ, B_y`) such that when `2 * d ≤ T` and `δ ∈ Set.Ioc 0 (1 / 2)`,
`2 + T / (d * δ) ≤ (T / (d * δ)) ^ 2` so the confidence logarithm reduces literally to
`Real.log ((T : ℝ) / ((d : ℝ) * δ))`. -/
theorem cor_linear_algorithm_bigO {lam D_a D_ℓ B_y : ℝ} (hlam : 0 < lam) (hDa : 0 ≤ D_a)
    (hDℓ : 0 ≤ D_ℓ) (hBy : 0 ≤ B_y) :
    ∃ C > 0, ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      {ℱ 𝒢 : Filtration ℕ mΩ} {d T : ℕ} {b δ : ℝ}
      {X_act A₀ : Set (EuclideanSpace ℝ (Fin d))} {wStar : EuclideanSpace ℝ (Fin d)}
      {a g : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (zScalar : ℕ → Ω → ℝ)
      (a_init : EuclideanSpace ℝ (Fin d)),
      1 ≤ d → 2 * d ≤ T → 0 < b → δ ∈ Set.Ioc 0 (1 / 2 : ℝ) →
      IsClosed X_act → Convex ℝ X_act → (0 : EuclideanSpace ℝ (Fin d)) ∈ X_act →
      (∀ a' ∈ X_act, ‖a'‖ ≤ D_a) → A₀.Nonempty → A₀ ⊆ X_act →
      A₀ ⊆ {a' : EuclideanSpace ℝ (Fin d) | ‖a'‖ ≤ b} →
      {a' : EuclideanSpace ℝ (Fin d) | ‖a'‖ ≤ b} ⊆ A₀ →
      ‖wStar‖ ≤ 1 →
      (∀ t < T, StronglyMeasurable[𝒢 t] (a t)) →
      (∀ t < T, StronglyMeasurable[𝒢 (t + 1)] (zScalar t)) →
      (∀ t < T, ∀ ω, ‖a t ω‖ ≤ D_a) → (∀ t < T, ∀ ω, ‖g t ω‖ ≤ D_ℓ) →
      (∀ t < T, ∀ ω, |zScalar t ω| ≤ B_y) →
      (∀ t < T, P[zScalar t | 𝒢 t] =ᵐ[P] fun ω ↦ @inner ℝ _ _ wStar (a t ω) - b) →
      (∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω))) →
      (∀ t < T, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦
        ProbabilityTheory.classWidth
          (linearVawVersionSpace T lam D_a B_y b δ (a · ω) (zScalar · ω) t) (a t ω, ()))) →
      (∀ t < T, P[fun ω ↦ @inner ℝ _ _ (g t ω) (a t ω) | ℱ t] =ᵐ[P] fun ω ↦
        ∫ a', @inner ℝ _ _ (g t ω) a'
          ∂(linearScaledOracleDist T lam D_a D_ℓ B_y b δ X_act a g zScalar a_init t ω)) →
      (∀ t < T,
        P[fun ω ↦ ProbabilityTheory.classWidth
            (linearVawVersionSpace T lam D_a B_y b δ (a · ω) (zScalar · ω) t) (a t ω, ()) |
          ℱ t] =ᵐ[P]
        fun ω ↦ ∫ a', ProbabilityTheory.classWidth
            (linearVawVersionSpace T lam D_a B_y b δ (a · ω) (zScalar · ω) t) (a', ())
          ∂(linearScaledOracleDist T lam D_a D_ℓ B_y b δ X_act a g zScalar a_init t ω)) →
      (∀ t < T, ∀ ω, a t ω ∈ pessimisticSet X_act
        (linearVawVersionSpace T lam D_a B_y b δ (a · ω) (zScalar · ω) t) ()) →
      1 - 3 * δ ≤ P.real {ω |
        (∀ t < T, IsSafeAction (fun p : EuclideanSpace ℝ (Fin d) × Unit ↦
          @inner ℝ _ _ wStar p.1 - b) (a t ω) ()) ∧
        constrainedRegret X_act (linearLoss d Unit)
          (fun p : EuclideanSpace ℝ (Fin d) × Unit ↦ @inner ℝ _ _ wStar p.1 - b)
          T (a · ω) (fun _ ↦ ()) (g · ω) ≤
          C * ((d : ℝ) / b) * Real.sqrt T * Real.log ((T : ℝ) / ((d : ℝ) * δ))} := by
  obtain ⟨C₀, hC₀, hprob⟩ := cor_linear_algorithm_bigO_unconditional hlam hDa hDℓ hBy
  refine ⟨2 * C₀, by linarith, fun {Ω mΩ P _ ℱ 𝒢 d T b δ X_act A₀ wStar a g} zScalar a_init hd
      h2d hb hδ hX_closed hX_conv h0 hX_bdd hA₀_ne hA₀_sub hA₀_ball hball_A₀ hwStar ha_meas
      hz_meas ha_bdd hg_bdd hz_bdd hmean hg_meas hW_meas hcond_ℓ hcond_W ha_pess ↦ ?_⟩
  have h1 := hprob zScalar a_init hd (by omega) hb ⟨hδ.1, lt_of_le_of_lt hδ.2 (by norm_num)⟩
    hX_closed hX_conv h0 hX_bdd hA₀_ne hA₀_sub hA₀_ball hball_A₀ hwStar ha_meas hz_meas ha_bdd
    hg_bdd hz_bdd hmean hg_meas hW_meas hcond_ℓ hcond_W ha_pess
  refine h1.trans (measureReal_mono fun ω ⟨hsafe, hreg⟩ ↦ ⟨hsafe, ?_⟩)
  have hlog := log_two_add_div_le_two_mul (m := 1) hd (by simpa using h2d) hδ
  simp only [Nat.cast_one, one_mul] at hlog
  exact hreg.trans ((mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq (by ring))

/-! ### Section 5.2 Remark: `ℓ₁`/`ℓ_∞` Duality and `O(log d)` Eluder Factor -/

/-- Unit `ℓ_∞`-ball linear constraint class restricted to
`{a : EuclideanSpace ℝ (Fin d) // a ∈ X_act}` (`sec_examples.tex:56–58`). -/
def linfActionClassSub {d : ℕ} (X_act : Set (EuclideanSpace ℝ (Fin d))) (b : ℝ) :
    Set ({a : EuclideanSpace ℝ (Fin d) // a ∈ X_act} → ℝ) :=
  {f | ∃ w : Fin d → ℝ, (∀ i, |w i| ≤ 1) ∧ ∀ a, f a = w ⬝ᵥ WithLp.ofLp a.1 - b}

/-- Definitional expansion of `linfActionClassSub`. -/
theorem linfActionClassSub_def {d : ℕ} (X_act : Set (EuclideanSpace ℝ (Fin d))) (b : ℝ) :
    linfActionClassSub X_act b =
      {f | ∃ w : Fin d → ℝ, (∀ i, |w i| ≤ 1) ∧ ∀ a, f a = w ⬝ᵥ WithLp.ofLp a.1 - b} := by
  rfl

/-- Membership characterization for `linfActionClassSub`. -/
@[simp]
theorem mem_linfActionClassSub_iff {d : ℕ} {X_act : Set (EuclideanSpace ℝ (Fin d))} {b : ℝ}
    {f : {a : EuclideanSpace ℝ (Fin d) // a ∈ X_act} → ℝ} :
    f ∈ linfActionClassSub X_act b ↔
      ∃ w : Fin d → ℝ, (∀ i, |w i| ≤ 1) ∧ ∀ a, f a = w ⬝ᵥ WithLp.ofLp a.1 - b := by
  rfl

/-- Euclidean norm of a vector in `EuclideanSpace ℝ (Fin d)` is bounded by its `ℓ₁` norm
`∑ i, |a i|`. -/
theorem norm_le_sum_abs {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) :
    ‖a‖ ≤ ∑ i : Fin d, |a i| := by
  have hsq : ‖a‖ ^ 2 ≤ (∑ i : Fin d, |a i|) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      ∑ i : Fin d, ‖a i‖ ^ 2
        = ∑ i : Fin d, |a i| * |a i| := by simp only [Real.norm_eq_abs, sq]
      _ ≤ ∑ i : Fin d, |a i| * (∑ j : Fin d, |a j|) := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j : Fin d ↦ |a j|)
            (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)) (abs_nonneg _)
      _ = (∑ i : Fin d, |a i|) ^ 2 := by rw [← Finset.sum_mul, sq]
  exact (sq_le_sq₀ (norm_nonneg a) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).mp hsq

/-- When the initial safe set `A₀` is the `ℓ₁` ball `{a | ∑ i, |a i| ≤ b}` (`0 < b`),
`initialSafeClass (linearConstraintClass d b) A₀` equals the unit `ℓ_∞`-ball linear constraint
class (`sec_examples.tex:56–58`). -/
theorem initialSafeClass_linearConstraintClass_l1Ball_eq {d : ℕ} {b : ℝ} (hb : 0 < b) :
    initialSafeClass (linearConstraintClass d b)
        {a : EuclideanSpace ℝ (Fin d) | (∑ i : Fin d, |a i|) ≤ b} =
      {f | ∃ w : Fin d → ℝ, (∀ i, |w i| ≤ 1) ∧ ∀ p, f p = w ⬝ᵥ WithLp.ofLp p.1 - b} := by
  have hdot : ∀ (u v : EuclideanSpace ℝ (Fin d)),
      @inner ℝ _ _ u v = (WithLp.ofLp u) ⬝ᵥ (WithLp.ofLp v) := fun u v ↦ by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  ext f
  rw [mem_initialSafeClass_iff, mem_linearConstraintClass_iff]
  constructor
  · rintro ⟨⟨w, hfw⟩, hsafe⟩
    have hdual : WithLp.ofLp w ∈
        {w' : Fin d → ℝ | ∀ a : Fin d → ℝ, (∑ i : Fin d, |a i|) ≤ b → w' ⬝ᵥ a ≤ b} := by
      intro a ha
      have hae : WithLp.toLp 2 a ∈
          {x : EuclideanSpace ℝ (Fin d) | (∑ i : Fin d, |x i|) ≤ b} := by simpa using ha
      have hle := hsafe (WithLp.toLp 2 a) hae ()
      rw [hfw (WithLp.toLp 2 a, ()), hdot] at hle
      simpa using hle
    rw [l1Ball_dual_safeParams_eq_linfUnitBall d hb] at hdual
    exact ⟨WithLp.ofLp w, hdual, fun p ↦ by rw [hfw p, hdot]⟩
  · rintro ⟨w, hw, hfw⟩
    have hdual : w ∈
        {w' : Fin d → ℝ | ∀ a : Fin d → ℝ, (∑ i : Fin d, |a i|) ≤ b → w' ⬝ᵥ a ≤ b} := by
      rwa [l1Ball_dual_safeParams_eq_linfUnitBall d hb]
    refine ⟨⟨WithLp.toLp 2 w, fun p ↦ by rw [hfw p, hdot]⟩, fun a ha _ ↦ ?_⟩
    rw [hfw (a, ())]
    linarith [hdual (WithLp.ofLp a) ha]

/-- **Logarithmic eluder dimension bound for `linfActionClassSub`** on any `D_a`-bounded action
subset `X_act ⊆ EuclideanSpace ℝ (Fin d)` (`sec_examples.tex:56–58`), obtained by embedding the
unit `ℓ_∞` parameter ball into the Euclidean ball of radius `√d`. -/
theorem eluderDim_linfActionClass_sub_le {d : ℕ} (hd : 1 ≤ d)
    {X_act : Set (EuclideanSpace ℝ (Fin d))} {b D_a ε : ℝ} (hDa : 0 ≤ D_a) (hε : 0 < ε)
    (hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ D_a) :
    ProbabilityTheory.eluderDim (linfActionClassSub X_act b) ε ≤
      (⌊(2 * (d : ℝ) / Real.log (3 / 2)) *
        Real.log (5 * (1 + 4 * (d : ℝ) * D_a ^ 2 / ε ^ 2))⌋₊ : ℕ∞) := by
  have hinner : ∀ (w : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)),
      @inner ℝ _ _ (WithLp.toLp 2 w) x = w ⬝ᵥ WithLp.ofLp x := fun w x ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  rcases hDa.eq_or_lt with rfl | hDa_pos
  · refine (ProbabilityTheory.eluderDim_le_iff.mpr fun m _ _ seq hseq ↦ ?_).trans bot_le
    cases m with
    | zero => exact bot_le
    | succ k =>
      obtain ⟨f, hf, f', hf', _, hlt⟩ := (ProbabilityTheory.isEpsIndependent_iff_exists _ _ _ _).mp
        ((ProbabilityTheory.isEpsIndependentSeq_def _ _ _).mp hseq 0)
      obtain ⟨w, _, hfw⟩ := mem_linfActionClassSub_iff.mp hf
      obtain ⟨w', _, hfw'⟩ := mem_linfActionClassSub_iff.mp hf'
      have ha0 : (seq 0).1 = 0 := norm_le_zero_iff.mp (hX_bdd (seq 0).1 (seq 0).2)
      rw [hfw (seq 0), hfw' (seq 0), ha0] at hlt
      simp only [WithLp.ofLp_zero, dotProduct_zero, sub_self] at hlt
      linarith [Real.sqrt_nonneg ((List.ofFn (fun j : Fin (0 : Fin (k + 1)).1 ↦
        seq ⟨j.1, lt_trans j.2 (0 : Fin (k + 1)).2⟩)).map (fun v ↦ (f v - f' v) ^ 2)).sum]
  · have hdim := ProbabilityTheory.eluderDim_linearClass_le d (S := Real.sqrt d) (L := D_a)
      (b := b) (ε := ε) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)) hDa_pos hε
    rw [Real.sq_sqrt (Nat.cast_nonneg d)] at hdim
    refine (ProbabilityTheory.eluderDim_le_iff.mpr fun m ε' hε' seq hseq ↦ ?_).trans hdim
    let seq' : Fin m → {a : EuclideanSpace ℝ (Fin d) // ‖a‖ ≤ D_a} :=
      fun i ↦ ⟨(seq i).1, hX_bdd (seq i).1 (seq i).2⟩
    refine ProbabilityTheory.le_eluderDim_of_isEpsIndependentSeq
      (F := ProbabilityTheory.linearActionClass d (Real.sqrt d) D_a b) hε' (seq := seq') ?_
    rw [ProbabilityTheory.isEpsIndependentSeq_def] at hseq ⊢; intro i
    obtain ⟨f, hf, f', hf', hdist, hgap⟩ :=
      (ProbabilityTheory.isEpsIndependent_iff_exists _ _ _ _).mp (hseq i)
    obtain ⟨w, hw, hfw⟩ := mem_linfActionClassSub_iff.mp hf
    obtain ⟨w', hw', hfw'⟩ := mem_linfActionClassSub_iff.mp hf'
    have hnorm_le : ∀ v : Fin d → ℝ, (∀ j, |v j| ≤ 1) →
        ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d))‖ ≤ Real.sqrt d := fun v hv ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg d)).mp ?_
      rw [Real.sq_sqrt (Nat.cast_nonneg d), EuclideanSpace.norm_sq_eq]
      calc
        ∑ j : Fin d, ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin d)) j‖ ^ 2
          = ∑ j : Fin d, |v j| ^ 2 := by simp [Real.norm_eq_abs]
        _ ≤ ∑ _j : Fin d, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun j _ ↦
            pow_le_pow_left₀ (abs_nonneg _) (hv j) 2
        _ = d := by simp
    exact (ProbabilityTheory.isEpsIndependent_iff_exists _ _ _ _).mpr
      ⟨fun a ↦ @inner ℝ _ _ (WithLp.toLp 2 w) a.1 - b,
       ProbabilityTheory.mem_linearActionClass_iff.mpr
         ⟨WithLp.toLp 2 w, hnorm_le w hw, fun _ ↦ rfl⟩,
       fun a ↦ @inner ℝ _ _ (WithLp.toLp 2 w') a.1 - b,
       ProbabilityTheory.mem_linearActionClass_iff.mpr
         ⟨WithLp.toLp 2 w', hnorm_le w' hw', fun _ ↦ rfl⟩,
       by simpa [List.map_ofFn, Function.comp_def, hfw, hfw', hinner, seq'] using hdist,
       by simpa [hfw, hfw', hinner, seq'] using hgap⟩

/-- **Eluder dimension bound for `linfActionClassSub` under an `ℓ₁`-bounded action set**: since
`‖a‖ ≤ ∑ i, |a i|` (`norm_le_sum_abs`), any action set contained in the `ℓ₁` ball of radius `D₁`
inherits the same `O(d log(d D₁² / ε²))` eluder dimension bound (`sec_examples.tex:56–58`). -/
theorem eluderDim_linfActionClass_sub_le_of_l1 {d : ℕ} (hd : 1 ≤ d)
    {X_act : Set (EuclideanSpace ℝ (Fin d))} {b D₁ ε : ℝ} (hD₁ : 0 ≤ D₁) (hε : 0 < ε)
    (hX_l1 : ∀ a ∈ X_act, (∑ i : Fin d, |a i|) ≤ D₁) :
    ProbabilityTheory.eluderDim (linfActionClassSub X_act b) ε ≤
      (⌊(2 * (d : ℝ) / Real.log (3 / 2)) *
        Real.log (5 * (1 + 4 * (d : ℝ) * D₁ ^ 2 / ε ^ 2))⌋₊ : ℕ∞) :=
  eluderDim_linfActionClass_sub_le hd hD₁ hε fun a ha ↦ (norm_le_sum_abs a).trans (hX_l1 a ha)

/-- **Multiplicative `O(log d)` factor increase** for the `ℓ_∞` parameter class over the `ℓ₂`
parameter class (`sec_examples.tex:56–58`): replacing `‖w‖₂ ≤ 1` by `‖w‖_∞ ≤ 1` multiplies the
logarithmic factor in `eluderDim_linfActionClass_sub_le` by at most `1 + log d / log 5`. -/
theorem linf_eluder_log_factor_le {d : ℕ} (hd : 1 ≤ d) {D_a ε : ℝ} (hε : 0 < ε) :
    Real.log (5 * (1 + 4 * (d : ℝ) * D_a ^ 2 / ε ^ 2)) ≤
      (1 + Real.log (d : ℝ) / Real.log 5) * Real.log (5 * (1 + 4 * D_a ^ 2 / ε ^ 2)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd_ge : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hA_nn : 0 ≤ 4 * D_a ^ 2 / ε ^ 2 :=
    div_nonneg (mul_nonneg (by norm_num) (sq_nonneg D_a)) (sq_pos_of_pos hε).le
  have hmul_le : 5 * (1 + 4 * (d : ℝ) * D_a ^ 2 / ε ^ 2) ≤
      (d : ℝ) * (5 * (1 + 4 * D_a ^ 2 / ε ^ 2)) := by
    have h5 : 5 ≤ 5 * (d : ℝ) := by linarith
    calc
      5 * (1 + 4 * (d : ℝ) * D_a ^ 2 / ε ^ 2)
        = 5 + (d : ℝ) * (5 * (4 * D_a ^ 2 / ε ^ 2)) := by ring
      _ ≤ 5 * (d : ℝ) + (d : ℝ) * (5 * (4 * D_a ^ 2 / ε ^ 2)) := add_le_add h5 le_rfl
      _ = (d : ℝ) * (5 * (1 + 4 * D_a ^ 2 / ε ^ 2)) := by ring
  have hlog_le : Real.log (5 * (1 + 4 * (d : ℝ) * D_a ^ 2 / ε ^ 2)) ≤
      Real.log (d : ℝ) + Real.log (5 * (1 + 4 * D_a ^ 2 / ε ^ 2)) :=
    (Real.log_le_log (by positivity) hmul_le).trans_eq
      (Real.log_mul hd_pos.ne' (by positivity))
  have hlog5_pos : 0 < Real.log 5 := Real.log_pos (by norm_num)
  have hlog5_le : Real.log 5 ≤ Real.log (5 * (1 + 4 * D_a ^ 2 / ε ^ 2)) :=
    Real.log_le_log (by norm_num) (by linarith [hA_nn])
  have hlogd_le : Real.log (d : ℝ) ≤
      (Real.log (d : ℝ) / Real.log 5) * Real.log (5 * (1 + 4 * D_a ^ 2 / ε ^ 2)) := by
    calc
      Real.log (d : ℝ) = (Real.log (d : ℝ) / Real.log 5) * Real.log 5 := by
        field_simp [hlog5_pos.ne']
      _ ≤ (Real.log (d : ℝ) / Real.log 5) * Real.log (5 * (1 + 4 * D_a ^ 2 / ε ^ 2)) :=
        mul_le_mul_of_nonneg_left hlog5_le (div_nonneg (Real.log_nonneg hd_ge) hlog5_pos.le)
  linarith

/-! ### Non-Vacuity Domain Witnesses (GLM Link, Polytopic `m = 2, d = 2`, Corollary 5.4) -/

/-- **Non-vacuity GLM link witness**: the smooth link `σ z = (2 / π) * arctan z` on
`Metric.closedBall 0 1 ⊆ EuclideanSpace ℝ (Fin 2)` with `b = 1 / 2`, `D_a = 1`, `D_ℓ = 1` has
`σ 0 = 0`, `c_low = (2 / π) * (4 / 13) ≤ deriv σ z ≤ c_high = 2 / π` on `[-(3 / 2), 3 / 2]`, and
inhabits `glm_optimalKappa_le` and `glm_stepTradeoff_le_zero`. -/
theorem exists_nontrivial_glm_link_witness :
    let σ : ℝ → ℝ := fun z ↦ (2 / Real.pi) * Real.arctan z
    let c_low : ℝ := (2 / Real.pi) * (4 / 13)
    let c_high : ℝ := 2 / Real.pi
    let X_act : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    σ 0 = 0 ∧ DifferentiableOn ℝ σ (Set.Icc (-(3 / 2 : ℝ)) (3 / 2)) ∧
      (∀ z ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2), c_low ≤ deriv σ z ∧ deriv σ z ≤ c_high) ∧
      0 < c_low ∧
      optimalKappa X_act (fun a _ (y : Fin 2) ↦
        if y = 0 then @inner ℝ _ _ e₀ a else -@inner ℝ _ _ e₀ a) 1
        (fun _ ↦ glmConstraintClass 2 σ (1 / 2))
        (fun _ q P_t _ _ ↦ linearScalingMapping q P_t) ≤
          ENNReal.ofReal ((c_high / c_low) * 1 * 1 / ((1 / 2) * c_low)) ∧
      stepTradeoff (fun a _ (y : Fin 2) ↦
        if y = 0 then @inner ℝ _ _ e₀ a else -@inner ℝ _ _ e₀ a)
        ((c_high / c_low) * 1 * 1 / ((1 / 2) * c_low)) (Measure.dirac 0)
        (linearScalingMapping (Measure.dirac 0)
          (pessimisticSet X_act (glmConstraintClass 2 σ (1 / 2)) ()))
        (glmConstraintClass 2 σ (1 / 2)) () ≤ 0 := by
  intro σ c_low c_high X_act e₀
  have hpi := Real.pi_pos
  have hc_low : 0 < c_low := by dsimp [c_low]; positivity
  have hdiff : Differentiable ℝ σ := (differentiable_const _).mul Real.differentiable_arctan
  have hbounds : ∀ z ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2), c_low ≤ deriv σ z ∧ deriv σ z ≤ c_high :=
    fun z hz ↦ by
      rw [((Real.hasDerivAt_arctan z).const_mul (2 / Real.pi)).deriv]; dsimp [c_low, c_high]
      have : z ^ 2 ≤ 9 / 4 := by nlinarith [hz.1, hz.2]
      exact ⟨mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).mpr (by linarith))
        (by positivity), (mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr
        (by nlinarith [sq_nonneg z])) (by positivity)).trans_eq (mul_one _)⟩
  have hIcc_eq : Set.Icc (-((1 : ℝ) + 1 / 2)) (1 + 1 / 2) = Set.Icc (-(3 / 2 : ℝ)) (3 / 2) := by
    norm_num
  have hbounds' := hIcc_eq.symm ▸ hbounds
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ (1 : ℝ) := fun a ha ↦ by
    simpa [X_act, Metric.mem_closedBall, dist_zero_right] using ha
  have hℓ_lip : ∀ a ∈ X_act, ∀ a' ∈ X_act, ∀ y : Fin 2,
      |(if y = 0 then @inner ℝ _ _ e₀ a else -@inner ℝ _ _ e₀ a) -
        (if y = 0 then @inner ℝ _ _ e₀ a' else -@inner ℝ _ _ e₀ a')| ≤ 1 * ‖a - a'‖ :=
    fun a _ a' _ y ↦ by
      split_ifs
      · rw [← inner_sub_right, one_mul]
        exact (abs_real_inner_le_norm e₀ (a - a')).trans (by simp [he₀_norm])
      · rw [neg_sub_neg, abs_sub_comm, ← inner_sub_right, one_mul]
        exact (abs_real_inner_le_norm e₀ (a - a')).trans
          (mul_le_of_le_one_left (norm_nonneg _) he₀_norm.le)
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X_act := Metric.mem_closedBall_self zero_le_one
  have hσ0 : σ 0 = 0 := by simp [σ, Real.arctan_zero]
  have h0_opt : (0 : EuclideanSpace ℝ (Fin 2)) ∈
      optimisticSet X_act (glmConstraintClass 2 σ (1 / 2)) () :=
    mem_optimisticSet_of_exists_le_zero (L := -(c_high * (1 / 2))) h0_mem (fun g hg ↦ by
      obtain ⟨w, _, hgw⟩ := mem_glmConstraintClass_iff.mp hg
      rw [hgw (0, ()), inner_zero_right, zero_sub]
      have hmv := abs_link_sub_le_of_deriv_mem_Icc hc_low.le hdiff.differentiableOn hbounds
        (u := -(1 / 2 : ℝ)) (v := 0) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      rw [hσ0, sub_zero, sub_zero, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num] at hmv
      exact (abs_le.mp hmv).1)
      ⟨fun p ↦ σ (@inner ℝ _ _ (0 : EuclideanSpace ℝ (Fin 2)) p.1 - (1 / 2 : ℝ)),
       mem_glmConstraintClass_iff.mpr ⟨0, by simp, fun _ ↦ rfl⟩, by
        have hlo := (link_sub_mem_Icc_of_deriv_mem_Icc hdiff.differentiableOn hbounds
          (u := 0) (v := -(1 / 2 : ℝ)) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
          (by norm_num)).1
        rw [hσ0, zero_sub, zero_sub, neg_neg] at hlo
        dsimp only; rw [inner_zero_right, zero_sub]
        linarith [mul_pos hc_low (by norm_num : (0 : ℝ) < 1 / 2)]⟩
  exact ⟨hσ0, hdiff.differentiableOn, hbounds, hc_low,
    glm_optimalKappa_le (b := 1 / 2) (D_ℓ := 1) (D_a := 1) (T := 1) (by norm_num) zero_le_one
      zero_le_one hc_low Metric.isClosed_closedBall (convex_closedBall 0 1) h0_mem hX_bdd
      (fun a ha a' ha' y ↦ hℓ_lip a ha a' ha' y)
      hσ0 (hIcc_eq.symm ▸ hdiff.differentiableOn) hbounds' (fun _ _ ↦ Set.Subset.rfl),
    glm_stepTradeoff_le_zero (b := 1 / 2) (D_ℓ := 1) (D_a := 1) (by norm_num) zero_le_one
      zero_le_one hc_low Metric.isClosed_closedBall (convex_closedBall 0 1) h0_mem hX_bdd
      (fun a ha a' ha' y ↦ hℓ_lip a ha a' ha' y)
      hσ0 (hIcc_eq.symm ▸ hdiff.differentiableOn) hbounds' Set.Subset.rfl
      (isSupportedProbMeasure_dirac h0_opt) le_rfl⟩

/-- **Non-vacuity polytopic witness (`m = 2, d = 2`)**: for `X_act = Metric.closedBall 0 1`,
`b = 1 / 2`, `F_t 0 = {a ↦ ⟪e₀, a⟫ - 1/2, a ↦ ⟪-e₀, a⟫ - 1/2}` and
`F_t 1 = {a ↦ ⟪e₁, a⟫ - 1/2, a ↦ ⟪-e₁, a⟫ - 1/2}`, `e₀ ∈ polytopicOptimisticSet`,
`e₀ ∉ polytopicPessimisticSet`, `1 / 5 ≤ scalingFactor (polytopicPessimisticSet X_act F_t) e₀ < 1`,
and `polytopic_stepTradeoff_le_zero` holds at `κ = 2`. -/
theorem exists_nontrivial_polytopic_witness :
    let X_act : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    ∃ F_t,
      e₀ ∈ polytopicOptimisticSet X_act F_t ∧
      e₀ ∉ polytopicPessimisticSet X_act F_t ∧
      (1 / 5 : ℝ) ≤ scalingFactor (polytopicPessimisticSet X_act F_t) e₀ ∧
      scalingFactor (polytopicPessimisticSet X_act F_t) e₀ < 1 ∧
      polytopicOptimalKappa (Y := Fin 2) (by norm_num) X_act (fun a _ _ ↦ @inner ℝ _ _ e₀ a) 1
        (fun _ ↦ F_t) linearScalingMapping ≤ 2 ∧
      polytopicStepTradeoff (Y := Fin 2) (by norm_num) (fun a _ _ ↦ @inner ℝ _ _ e₀ a) 2
        (Measure.dirac e₀)
        (linearScalingMapping (Measure.dirac e₀) (polytopicPessimisticSet X_act F_t)) F_t ≤ 0 ∧
      F_t = (fun i : Fin 2 ↦
        if i = 0 then {fun p ↦ @inner ℝ _ _ e₀ p.1 - (1 / 2 : ℝ),
          fun p ↦ @inner ℝ _ _ (-e₀) p.1 - (1 / 2 : ℝ)}
        else {fun p ↦ @inner ℝ _ _ e₁ p.1 - (1 / 2 : ℝ),
          fun p ↦ @inner ℝ _ _ (-e₁) p.1 - (1 / 2 : ℝ)}) := by
  intro X_act e₀ e₁
  refine ⟨fun i ↦
      if i = 0 then {fun p ↦ @inner ℝ _ _ e₀ p.1 - (1 / 2 : ℝ),
        fun p ↦ @inner ℝ _ _ (-e₀) p.1 - (1 / 2 : ℝ)}
      else {fun p ↦ @inner ℝ _ _ e₁ p.1 - (1 / 2 : ℝ),
        fun p ↦ @inner ℝ _ _ (-e₁) p.1 - (1 / 2 : ℝ)}, ?_⟩
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have hF_unit : ∀ i : Fin 2, (if i = 0 then {fun p ↦ @inner ℝ _ _ e₀ p.1 - (1 / 2 : ℝ),
      fun p ↦ @inner ℝ _ _ (-e₀) p.1 - (1 / 2 : ℝ)}
      else {fun p ↦ @inner ℝ _ _ e₁ p.1 - (1 / 2 : ℝ),
        fun p ↦ @inner ℝ _ _ (-e₁) p.1 - (1 / 2 : ℝ)}) ⊆
      unitLinearConstraintClass 2 (1 / 2) := fun i f hf ↦ by
    fin_cases i
    · rcases hf with rfl | rfl
      · exact mem_unitLinearConstraintClass_iff.mpr ⟨e₀, he₀.le, fun _ ↦ rfl⟩
      · exact mem_unitLinearConstraintClass_iff.mpr ⟨-e₀, by simp [he₀], fun _ ↦ rfl⟩
    · rcases hf with rfl | rfl
      · exact mem_unitLinearConstraintClass_iff.mpr ⟨e₁, he₁.le, fun _ ↦ rfl⟩
      · exact mem_unitLinearConstraintClass_iff.mpr ⟨-e₁, by simp [he₁], fun _ ↦ rfl⟩
  have hX_bdd : ∀ a ∈ X_act, ‖a‖ ≤ (1 : ℝ) := fun a ha ↦ by
    simpa [X_act, Metric.mem_closedBall, dist_zero_right] using ha
  have he₀_X : e₀ ∈ X_act := by simp [X_act, he₀]
  have h01 : @inner ℝ _ _ e₁ e₀ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_left]
  have he₀_opt : e₀ ∈ polytopicOptimisticSet X_act (fun i : Fin 2 ↦
      if i = 0 then {fun p ↦ @inner ℝ _ _ e₀ p.1 - (1 / 2 : ℝ),
        fun p ↦ @inner ℝ _ _ (-e₀) p.1 - (1 / 2 : ℝ)}
      else {fun p ↦ @inner ℝ _ _ e₁ p.1 - (1 / 2 : ℝ),
        fun p ↦ @inner ℝ _ _ (-e₁) p.1 - (1 / 2 : ℝ)}) :=
    mem_polytopicOptimisticSet_iff.mpr ⟨he₀_X, fun i ↦
      mem_optimisticSet_of_exists_le_zero (L := -(1 + 1 / 2 : ℝ)) he₀_X (fun g hg ↦
        (abs_le.mp (abs_le_of_mem_unitLinearConstraintClass
          (by norm_num) hX_bdd g (hF_unit i hg) e₀ he₀_X)).1) (by
        fin_cases i
        · exact ⟨_, Or.inr rfl, by
            dsimp; rw [inner_neg_left, real_inner_self_eq_norm_sq, he₀]; norm_num⟩
        · exact ⟨_, Or.inl rfl, by dsimp; rw [h01]; norm_num⟩)⟩
  have he₀_not_pess : e₀ ∉ polytopicPessimisticSet X_act (fun i : Fin 2 ↦
      if i = 0 then {fun p ↦ @inner ℝ _ _ e₀ p.1 - (1 / 2 : ℝ),
        fun p ↦ @inner ℝ _ _ (-e₀) p.1 - (1 / 2 : ℝ)}
      else {fun p ↦ @inner ℝ _ _ e₁ p.1 - (1 / 2 : ℝ),
        fun p ↦ @inner ℝ _ _ (-e₁) p.1 - (1 / 2 : ℝ)}) := fun hp ↦ by
    have hle := (mem_pessimisticSet_iff.mp ((mem_polytopicPessimisticSet_iff.mp hp).2 0)).2
      (fun p ↦ @inner ℝ _ _ e₀ p.1 - (1 / 2 : ℝ)) (Or.inl rfl)
    dsimp at hle; rw [real_inner_self_eq_norm_sq, he₀] at hle; norm_num at hle
  have hw_le : polytopicWidth (by norm_num : 1 ≤ 2) (fun i : Fin 2 ↦
      if i = 0 then {fun p ↦ @inner ℝ _ _ e₀ p.1 - (1 / 2 : ℝ),
        fun p ↦ @inner ℝ _ _ (-e₀) p.1 - (1 / 2 : ℝ)}
      else {fun p ↦ @inner ℝ _ _ e₁ p.1 - (1 / 2 : ℝ),
        fun p ↦ @inner ℝ _ _ (-e₁) p.1 - (1 / 2 : ℝ)}) e₀ ≤ 2 := by
    rw [polytopicWidth_def]
    exact Finset.sup'_le _ _ fun i _ ↦
      ProbabilityTheory.classWidth_le (by norm_num) fun g hg g' hg' ↦ by
        fin_cases i <;> rcases hg with rfl | rfl <;> rcases hg' with rfl | rfl <;>
          simp only [inner_neg_left, real_inner_self_eq_norm_sq, he₀, h01] <;> norm_num
  have hℓ_lip : ∀ a ∈ X_act, ∀ a' ∈ X_act, ∀ _ : Fin 2,
      |@inner ℝ _ _ e₀ a - @inner ℝ _ _ e₀ a'| ≤ 1 * ‖a - a'‖ := fun a _ a' _ _ ↦ by
    rw [← inner_sub_right, one_mul]
    exact (abs_real_inner_le_norm e₀ (a - a')).trans (by simp [he₀])
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X_act := Metric.mem_closedBall_self zero_le_one
  have h0_P : (0 : EuclideanSpace ℝ (Fin 2)) ∈ polytopicPessimisticSet X_act (fun i : Fin 2 ↦
      if i = 0 then {fun p ↦ @inner ℝ _ _ e₀ p.1 - (1 / 2 : ℝ),
        fun p ↦ @inner ℝ _ _ (-e₀) p.1 - (1 / 2 : ℝ)}
      else {fun p ↦ @inner ℝ _ _ e₁ p.1 - (1 / 2 : ℝ),
        fun p ↦ @inner ℝ _ _ (-e₁) p.1 - (1 / 2 : ℝ)}) :=
    mem_polytopicPessimisticSet_iff.mpr ⟨h0_mem, fun i ↦
      zero_mem_pessimisticSet_linear (by norm_num) h0_mem (hF_unit i)⟩
  have hdiv_le : (1 / 5 : ℝ) ≤ (1 / 2) / (1 / 2 + polytopicWidth (by norm_num)
      (fun i : Fin 2 ↦
        if i = 0 then {fun p ↦ @inner ℝ _ _ e₀ p.1 - (1 / 2 : ℝ),
          fun p ↦ @inner ℝ _ _ (-e₀) p.1 - (1 / 2 : ℝ)}
        else {fun p ↦ @inner ℝ _ _ e₁ p.1 - (1 / 2 : ℝ),
          fun p ↦ @inner ℝ _ _ (-e₁) p.1 - (1 / 2 : ℝ)}) e₀) := by
    have hnn := polytopicWidth_nonneg (d := 2) (by norm_num : 1 ≤ 2)
      (fun i : Fin 2 ↦
        if i = 0 then {fun p ↦ @inner ℝ _ _ e₀ p.1 - (1 / 2 : ℝ),
          fun p ↦ @inner ℝ _ _ (-e₀) p.1 - (1 / 2 : ℝ)}
        else {fun p ↦ @inner ℝ _ _ e₁ p.1 - (1 / 2 : ℝ),
          fun p ↦ @inner ℝ _ _ (-e₁) p.1 - (1 / 2 : ℝ)}) e₀
    rw [le_div_iff₀ (by linarith)]; linarith
  exact ⟨he₀_opt, he₀_not_pess,
    hdiv_le.trans (le_scalingFactor_polytopicPessimisticSet (by norm_num) (by norm_num) h0_mem
      (convex_closedBall 0 1) hF_unit he₀_opt),
    lt_of_le_of_ne (scalingFactor_mem_Icc _ _).2 fun h1 ↦ he₀_not_pess (by
      have hs := scalingFactor_smul_mem h0_P
        (isClosed_polytopicPessimisticSet Metric.isClosed_closedBall hF_unit) e₀
      rwa [h1, one_smul] at hs),
    (polytopic_optimalKappa_le (by norm_num) (b := 1 / 2) (D_ℓ := 1) (D_a := 1) (T := 1)
      (by norm_num) zero_le_one zero_le_one Metric.isClosed_closedBall (convex_closedBall 0 1)
      h0_mem hX_bdd hℓ_lip (fun _ _ ↦ hF_unit)).trans_eq (by
        rw [show (1 * 1 / (1 / 2 : ℝ)) = 2 by norm_num, ENNReal.ofReal_ofNat]),
    polytopic_stepTradeoff_le_zero (by norm_num) (b := 1 / 2) (D_ℓ := 1) (D_a := 1) (by norm_num)
      zero_le_one zero_le_one Metric.isClosed_closedBall (convex_closedBall 0 1) h0_mem hX_bdd
      hℓ_lip hF_unit (isSupportedProbMeasure_dirac he₀_opt) (by norm_num),
    rfl⟩

private lemma classWidth_unitLinear_two {b : ℝ} (x : EuclideanSpace ℝ (Fin 2)) :
    ProbabilityTheory.classWidth (unitLinearConstraintClass 2 b) (x, ()) = 2 * ‖x‖ := by
  have hbv := ProbabilityTheory.bddAbove_diff_of_abs_le (G := unitLinearConstraintClass 2 b)
    (u := (x, ())) (B := ‖x‖ + |b|) fun f hf ↦ by
      obtain ⟨w, hw, hfw⟩ := mem_unitLinearConstraintClass_iff.mp hf; rw [hfw (x, ())]
      linarith [abs_sub (@inner ℝ _ _ w x) b, (abs_real_inner_le_norm w x).trans
        (by simpa using mul_le_mul hw le_rfl (norm_nonneg x) zero_le_one)]
  refine le_antisymm (ProbabilityTheory.classWidth_le (by positivity) fun f hf f' hf' ↦ ?_) ?_
  · obtain ⟨w, hw, hfw⟩ := mem_unitLinearConstraintClass_iff.mp hf
    obtain ⟨w', hw', hf'w⟩ := mem_unitLinearConstraintClass_iff.mp hf'
    rw [hfw (x, ()), hf'w (x, ())]
    linarith [(real_inner_le_norm w x).trans
        (by simpa using mul_le_mul hw le_rfl (norm_nonneg x) zero_le_one),
      neg_le.mp ((abs_le.mp ((abs_real_inner_le_norm w' x).trans
        (by simpa using mul_le_mul hw' le_rfl (norm_nonneg x) zero_le_one))).1)]
  · rcases eq_or_ne x 0 with rfl | hx
    · simpa using ProbabilityTheory.classWidth_nonneg (unitLinearConstraintClass 2 b) (0, ())
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let w : EuclideanSpace ℝ (Fin 2) := (‖x‖⁻¹) • x
      have hw1 : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hx_pos.ne']
      exact (show (@inner ℝ _ _ w x - b) - (@inner ℝ _ _ (-w) x - b) = 2 * ‖x‖ by
        dsimp [w]; rw [inner_neg_left, sub_sub_sub_cancel_right, sub_neg_eq_add, ← two_mul,
          inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]; field_simp [hx_pos.ne']) ▸
        ProbabilityTheory.sub_le_classWidth hbv
          (mem_unitLinearConstraintClass_iff.mpr ⟨w, hw1.le, fun _ ↦ rfl⟩)
          (mem_unitLinearConstraintClass_iff.mpr ⟨-w, by simp [hw1], fun _ ↦ rfl⟩)

/-- **Joint satisfiability witness for Corollary 5.4 (`cor_linear_algorithm_bound`)**: on `d = 2`,
`T = 1`, `Ω = Fin 2`, fair coin measure `P` on `Fin 2`, `X_act = Metric.closedBall 0 1`,
`A₀ = Metric.closedBall 0 (1 / 2)`, `b = 1 / 2`, `wStar = e₀`, `ℱ = ⊥`, `𝒢 = ⊤`, and
`μ₀ = linearScalingMapping q₀ P₀` (the round-0 scaled distribution from Algorithm 3 + radial
scaling), matching the first and width moments via `a₀ = m₁ • e₀ + √(m₂ ^ 2 - m₁ ^ 2) • e₁`
jointly satisfies every hypothesis of `cor_linear_algorithm_bound` on a non-degenerate `d = 2`
Euclidean action space. -/
theorem exists_joint_cor_linear_algorithm_witness :
    let X_act : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let wStar : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let O₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
      optimisticSet X_act (unitLinearConstraintClass 2 (1 / 2)) ()
    let P₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
      pessimisticSet X_act (unitLinearConstraintClass 2 (1 / 2)) ()
    let q₀ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      linearConstructiveOracleDist (fun _ (_ : Fin 2) ↦ O₀) (fun _ (_ : Fin 2) ↦ wStar)
        (ogdStepSize 1 1 1) 0 0 0
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) := linearScalingMapping q₀ P₀
    let P : Measure (Fin 2) := (2⁻¹ : ℝ≥0∞) • (Measure.dirac (0 : Fin 2) + Measure.dirac 1)
    ∃ a₀ ∈ P₀,
      @inner ℝ _ _ wStar a₀ = (∫ x, @inner ℝ _ _ wStar x ∂μ₀) ∧
      ProbabilityTheory.classWidth (unitLinearConstraintClass 2 (1 / 2)) (a₀, ()) =
        (∫ x, ProbabilityTheory.classWidth (unitLinearConstraintClass 2 (1 / 2)) (x, ()) ∂μ₀) ∧
      (1 / 4 : ℝ) ≤ P.real {ω : Fin 2 |
        (∀ t < 1, IsSafeAction (fun p ↦ @inner ℝ _ _ wStar p.1 - (1 / 2 : ℝ))
          ((fun _ : Fin 2 ↦ a₀) ω) ()) ∧
        constrainedRegret X_act (linearLoss 2 _)
          (fun p ↦ @inner ℝ _ _ wStar p.1 - (1 / 2 : ℝ))
          1 (fun _ ↦ (fun _ : Fin 2 ↦ a₀) ω) (fun _ ↦ ()) (fun _ ↦ wStar) ≤
          (1 * 1 / (1 / 2 : ℝ)) * eluderComplexityBoundBounded
            (linearActionClassSub X_act (1 / 2)) (1 + 1 / 2)
            (linearVawRegOR 2 1 1 1 (3 / 2) (1 / 2) (1 / 4)) 1 +
            2 * 1 * 1 * Real.sqrt 1 +
            (2 * 1 * 1 + 2 * (1 + 1 / 2) * (1 * 1 / (1 / 2 : ℝ))) *
              Real.sqrt (2 * ((1 : ℕ) : ℝ) * Real.log (1 / (1 / 4 : ℝ)))} := by
  intro X_act wStar O₀ P₀ q₀ μ₀ P
  have : IsProbabilityMeasure P := ⟨by
    simp [P, smul_eq_mul, ENNReal.inv_two_add_inv_two]⟩
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hb : (0 : ℝ) < 1 / 2 := by norm_num
  have hw_norm : ‖wStar‖ = 1 := by simp [wStar]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hw_e₁ : @inner ℝ _ _ wStar e₁ = 0 := by simp [wStar, e₁, EuclideanSpace.inner_single_left]
  have he₁_w : @inner ℝ _ _ e₁ wStar = 0 := by rw [real_inner_comm]; exact hw_e₁
  have h0_X : (0 : EuclideanSpace ℝ (Fin 2)) ∈ X_act := Metric.mem_closedBall_self zero_le_one
  have hX_bdd : ∀ a' ∈ X_act, ‖a'‖ ≤ (1 : ℝ) := fun a' ha' ↦ by
    simpa [X_act, Metric.mem_closedBall, dist_zero_right] using ha'
  have hP₀_closed : IsClosed P₀ :=
    isClosed_pessimisticSet_linear Metric.isClosed_closedBall Set.Subset.rfl
  have h0_P₀ : (0 : EuclideanSpace ℝ (Fin 2)) ∈ P₀ :=
    zero_mem_pessimisticSet_linear hb.le h0_X Set.Subset.rfl
  have hOL₀ := satisfiesOnlineLearningOracle_linearConstructiveOracle_sharp
    P 1 le_rfl (fun _ (_ : Fin 2) ↦ O₀) (fun _ (_ : Fin 2) ↦ (0 : Fin 2))
    (fun _ (_ : Fin 2) ↦ wStar) 0 zero_le_one zero_le_one
    (fun _ _ _ ↦ isCompact_optimisticSet_linear Metric.isClosed_closedBall hX_bdd Set.Subset.rfl)
    (fun _ _ _ a' ha' ↦ hX_bdd a' (optimisticSet_subset _ _ () ha')) (fun _ _ _ ↦ hw_norm.le)
    (fun _ ↦ ⟨0, Set.mem_iInter₂.mpr fun _ _ ↦
      zero_mem_optimisticSet_linear hb.le h0_X Set.Subset.rfl⟩)
  have hsupp_μ₀ : IsSupportedProbMeasure μ₀ P₀ := isSupportedProbMeasure_linearScalingMapping
    ((satisfiesOnlineLearningOracle_iff.mp hOL₀).1 0 zero_lt_one (0 : Fin 2)) h0_P₀ hP₀_closed
  have : IsProbabilityMeasure μ₀ := (isSupportedProbMeasure_iff.mp hsupp_μ₀).1
  have hP₀_norm : ∀ x ∈ P₀, ‖x‖ ≤ 1 / 2 := fun x hxP ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · norm_num
    · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hle := (mem_pessimisticSet_iff.mp hxP).2 (fun p ↦ @inner ℝ _ _ ((‖x‖⁻¹) • x) p.1 - 1 / 2)
        (mem_unitLinearConstraintClass_iff.mpr
          ⟨(‖x‖⁻¹) • x, by simp [norm_smul, inv_mul_cancel₀ hx_pos.ne'], fun _ ↦ rfl⟩)
      dsimp only at hle
      rw [inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq,
        show ‖x‖⁻¹ * ‖x‖ ^ 2 = ‖x‖ by field_simp [hx_pos.ne']] at hle
      linarith
  have hInt_inner := integrable_on_supported Metric.isClosed_closedBall
    (hsupp_μ₀.mono (pessimisticSet_subset _ _ ()))
    (continuous_const.inner continuous_id).continuousOn fun x hx ↦
      (abs_real_inner_le_norm wStar x).trans (by simpa [hw_norm] using hX_bdd x hx)
  have hInt_norm := integrable_on_supported Metric.isClosed_closedBall
    (hsupp_μ₀.mono (pessimisticSet_subset _ _ ())) continuous_norm.continuousOn
    fun x hx ↦ by rw [abs_of_nonneg (norm_nonneg x)]; exact hX_bdd x hx
  set m₁ : ℝ := ∫ x, @inner ℝ _ _ wStar x ∂μ₀; set m₂ : ℝ := ∫ x, ‖x‖ ∂μ₀
  have hm₂_nn : 0 ≤ m₂ := integral_nonneg fun x ↦ norm_nonneg x
  have hm₁_le_m₂ : |m₁| ≤ m₂ := abs_integral_le_integral_abs.trans (integral_mono hInt_inner.abs
    hInt_norm fun x ↦ (abs_real_inner_le_norm wStar x).trans (by simp [hw_norm]))
  have hm₂_le : m₂ ≤ 1 / 2 := by
    simpa [integral_const, probReal_univ] using integral_mono_ae hInt_norm
      (integrable_const (1 / 2 : ℝ)) ((ae_mem_of_isSupportedProbMeasure hsupp_μ₀).mono hP₀_norm)
  set r : ℝ := Real.sqrt (m₂ ^ 2 - m₁ ^ 2)
  have hr_sq : r ^ 2 = m₂ ^ 2 - m₁ ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr (sq_le_sq.mpr (by rwa [abs_of_nonneg hm₂_nn])))
  let a₀ : EuclideanSpace ℝ (Fin 2) := m₁ • wStar + r • e₁
  have ha₀_norm : ‖a₀‖ = m₂ := (sq_eq_sq₀ (norm_nonneg a₀) hm₂_nn).mp (by
    rw [← real_inner_self_eq_norm_sq]; dsimp [a₀]
    rw [inner_add_left, inner_add_right, inner_add_right]
    simp only [inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq,
      hw_norm, he₁_norm, hw_e₁, he₁_w]; nlinarith [hr_sq])
  have ha₀_P₀ : a₀ ∈ P₀ := mem_pessimisticSet_iff.mpr ⟨by
    rw [Metric.mem_closedBall, dist_zero_right, ha₀_norm]; linarith, fun f hf ↦ by
    obtain ⟨w, hw, hfw⟩ := mem_unitLinearConstraintClass_iff.mp hf; rw [hfw (a₀, ())]
    linarith [(real_inner_le_norm w a₀).trans
      (mul_le_mul hw (ha₀_norm.trans_le hm₂_le) (norm_nonneg a₀) zero_le_one)]⟩
  have ha₀_inner : @inner ℝ _ _ wStar a₀ = m₁ := by
    dsimp [a₀]; rw [inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hw_norm, hw_e₁]; ring
  have ha₀_width :
      ProbabilityTheory.classWidth (unitLinearConstraintClass 2 (1 / 2)) (a₀, ()) =
        ∫ x, ProbabilityTheory.classWidth (unitLinearConstraintClass 2 (1 / 2)) (x, ()) ∂μ₀ := by
    simp_rw [classWidth_unitLinear_two, ha₀_norm, integral_const_mul]; rfl
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2)) :=
    { seq := fun _ ↦ ⊥, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ bot_le }
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace (Fin 2)) :=
    { seq := fun _ ↦ ⊤, mono' := fun _ _ _ ↦ le_rfl, le' := fun _ ↦ le_top }
  let a : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ a₀
  let g : ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ _ ↦ wStar
  let zScalar : ℕ → Fin 2 → ℝ := fun _ _ ↦ @inner ℝ _ _ wStar a₀ - 1 / 2
  have hreg_nn : 0 ≤ linearVawRegOR 2 1 1 1 (3 / 2) (1 / 2) (1 / 4) := by
    rw [linearVawRegOR_def]
    have : 0 ≤ Real.log (1 + ((1 : ℕ) : ℝ) * 1 ^ 2 / (((2 : ℕ) : ℝ) * 1)) :=
      Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have : 0 ≤ Real.log (1 / (1 / 4 : ℝ)) := Real.log_nonneg (by norm_num); positivity
  have hv0 : ∀ ω : Fin 2, linearVawVersionSpace 1 1 1 (3 / 2) (1 / 2) (1 / 4)
      (a · ω) (zScalar · ω) 0 = unitLinearConstraintClass 2 (1 / 2) := fun _ ↦ by
    rw [linearVawVersionSpace_def, versionSpace_zero _ _ _ _ hreg_nn]
  have hO_eq : (fun s ω ↦ optimisticSet X_act (if s < 1 then linearVawVersionSpace 1 1 1 (3 / 2)
      (1 / 2) (1 / 4) (a · ω) (zScalar · ω) s else unitLinearConstraintClass 2 (1 / 2)) ()) =
      fun _ (_ : Fin 2) ↦ O₀ := funext fun s ↦ funext fun ω ↦ by
    by_cases hs : s < 1
    · obtain rfl : s = 0 := by omega
      simp only [hs, ↓reduceIte, hv0 ω]; rfl
    · simp only [hs, ↓reduceIte]; rfl
  have hdist0 : ∀ ω : Fin 2,
      linearScaledOracleDist 1 1 1 1 (3 / 2) (1 / 2) (1 / 4) X_act a g zScalar 0 0 ω = μ₀ :=
    fun ω ↦ by
      rw [linearScaledOracleDist_def]
      have hsub1 : (fun s ω' ↦ optimisticSet X_act
          (if s < 1 then linearVawVersionSpace 1 1 1 (3 / 2) (1 / 2) (1 / 4) (a · ω')
            (zScalar · ω') s else unitLinearConstraintClass 2 (1 / 2)) ()) =
          fun _ _ ↦ O₀ := hO_eq
      have hsub2 : pessimisticSet X_act
          (if (0 : ℕ) < 1 then linearVawVersionSpace 1 1 1 (3 / 2) (1 / 2) (1 / 4) (a · ω)
            (zScalar · ω) 0 else unitLinearConstraintClass 2 (1 / 2)) () = P₀ := by
        simp only [zero_lt_one, ↓reduceIte, hv0 ω]; rfl
      dsimp only [g, μ₀, q₀]
      rw [hsub1, hsub2, linearConstructiveOracleDist_def, linearConstructiveOracleDist_def]
  have hmain := cor_linear_algorithm_bound (P := P) (ℱ := ℱ) (𝒢 := 𝒢)
    (d := 2) (by omega) (T := 1) le_rfl (b := 1 / 2) (lam := 1) (D_a := 1) (D_ℓ := 1)
    (B_y := 3 / 2) (δ := 1 / 4) hb zero_lt_one zero_le_one zero_le_one (by norm_num)
    ⟨by norm_num, by norm_num⟩ (X_act := X_act) (A₀ := Metric.closedBall 0 (1 / 2))
    Metric.isClosed_closedBall (convex_closedBall 0 1) h0_X hX_bdd
    ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
    (Metric.closedBall_subset_closedBall (by norm_num))
    (fun _ h ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using h)
    (wStar := wStar) hw_norm.le (a := a) (g := g) zScalar 0
    (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ _ ↦ by dsimp [a]; rw [ha₀_norm]; linarith) (fun _ _ _ ↦ hw_norm.le)
    (fun _ _ _ ↦ by
      have h1 := (abs_real_inner_le_norm wStar a₀).trans (by rw [hw_norm, one_mul, ha₀_norm])
      dsimp [zScalar]; linarith [abs_sub (@inner ℝ _ _ wStar a₀) (1 / 2 : ℝ), abs_of_pos hb])
    (fun _ _ ↦ Filter.Eventually.of_forall (congrFun (condExp_const (𝒢.le _) _)))
    (fun _ _ ↦ by dsimp [g, a]; exact stronglyMeasurable_const)
    (fun t ht ↦ by
      obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
      have hfun : (fun ω : Fin 2 ↦ ProbabilityTheory.classWidth (linearVawVersionSpace 1 1 1 (3 / 2)
          (1 / 2) (1 / 4) (a · ω) (zScalar · ω) 0) (a 0 ω, ())) = fun _ ↦
          ProbabilityTheory.classWidth (unitLinearConstraintClass 2 (1 / 2)) (a₀, ()) :=
        funext fun ω ↦ by rw [hv0 ω]
      rw [hfun]; exact stronglyMeasurable_const)
    (fun t ht ↦ Filter.Eventually.of_forall fun ω ↦ by
      obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
      dsimp; rw [hdist0 ω]
      exact (congrFun (condExp_const (ℱ.le 0) (@inner ℝ _ _ wStar a₀)) ω).trans ha₀_inner)
    (fun t ht ↦ Filter.Eventually.of_forall fun ω ↦ by
      obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
      have hfun : (fun ω' : Fin 2 ↦ ProbabilityTheory.classWidth (linearVawVersionSpace 1 1 1
          (3 / 2) (1 / 2) (1 / 4) (a · ω') (zScalar · ω') 0) (a 0 ω', ())) = fun _ ↦
          ProbabilityTheory.classWidth (unitLinearConstraintClass 2 (1 / 2)) (a₀, ()) :=
        funext fun ω' ↦ by rw [hv0 ω']
      dsimp; rw [hdist0 ω, hfun, hv0 ω]
      exact (congrFun (condExp_const (ℱ.le 0) _) ω).trans ha₀_width)
    (fun t ht ω ↦ by
      obtain rfl : t = 0 := Nat.lt_one_iff.mp ht
      rw [hv0 ω]; exact ha₀_P₀)
  refine ⟨a₀, ha₀_P₀, ha₀_inner, ha₀_width,
    (by norm_num : (1 / 4 : ℝ) ≤ 1 - 3 * (1 / 4)).trans (hmain.trans (measureReal_mono ?_))⟩
  rintro ω ⟨hsafe, hreg⟩; exact ⟨fun t ht ↦ hsafe t ht, by simpa [a, X_act] using hreg⟩

end Papers.arxiv_2403_04033
