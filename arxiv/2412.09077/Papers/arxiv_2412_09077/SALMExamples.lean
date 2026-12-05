module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ya-xiang Yuan, Yi Zhang, "A Symplectic
   Discretization Based Proximal Point Algorithm for Convex Minimization", arXiv:2412.09077,
   https://arxiv.org/abs/2412.09077. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_09077.SymplecticALM

/-!
# SALM Counterexamples and Linear Equality Constraint Applications

This module formalizes the Section 4 Corollary counterexample (`dist_{L⁻¹}(x₀, Ω)` vs
`dist_{L⁻¹}(λ₀, Ω)`), the linear equality constraint perturbation specialization, and a
non-scalar 2D intended-domain witness for Algorithm 2
from Section 4 of Yuan–Zhang (`arXiv:2412.09077v1`).

## Main declarations

* `Papers.arxiv_2412_09077.counterexample_salm_dist_x0_vs_lam0`: explicit counterexample
  showing why the Section 4 Corollary requires `λ₀` (and `k ≥ 1`) in `dist_{L⁻¹}(λ₀, Ω)`
  instead of `x₀`.
* `Papers.arxiv_2412_09077.linearConstraintPerturb`,
  `Papers.arxiv_2412_09077.isClosedProperConvexProd_linearConstraintPerturb`,
  `Papers.arxiv_2412_09077.salmLagrangian_linearConstraintPerturb`,
  `Papers.arxiv_2412_09077.isMinOn_salmSubproblemObj_linearConstraintPerturb_iff`:
  linearly constrained convex programming specialization.
* `Papers.arxiv_2412_09077.salm_linearConstraint_witness_2d`: non-scalar 2D SALM witness on
  `EuclideanSpace ℝ (Fin 2)` with anisotropic operator `L = diag(5, 2)`.

## Source correspondence

Read against `Manuscript.tex` (`arXiv:2412.09077v1`):

* Section 4, lines 730–751:
  `Papers.arxiv_2412_09077.linearConstraintPerturb`,
  `Papers.arxiv_2412_09077.isClosedProperConvexProd_linearConstraintPerturb`,
  `Papers.arxiv_2412_09077.salmLagrangian_linearConstraintPerturb`,
  `Papers.arxiv_2412_09077.isMinOn_salmSubproblemObj_linearConstraintPerturb_iff`.
* Section 4, lines 770–780 (Section 4 Corollary counterexample):
  `Papers.arxiv_2412_09077.counterexample_salm_dist_x0_vs_lam0`.

## Formalization Notes

* Section 4 Corollary (lines 770–780, `arXiv:2412.09077v1`): displays `dist_{L⁻¹}(x₀, Ω)²` in both
  bounds and writes the first bound for `L(x_k, λ_k)` without restricting to `k ≥ 1`.
  `Papers.arxiv_2412_09077.counterexample_salm_dist_x0_vs_lam0` exhibits a concrete 1D instance
  with `x₀ ∈ Ω` where both literal inequalities fail; the repaired bounds using `λ₀` and `k ≥ 1`
  are proved in `Papers.arxiv_2412_09077.SymplecticALM`.
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2412_09077

section CounterexampleSALM

private def ceSALMSeq (a b c : ℕ → ℝ) (lam₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (lam₀, lam₀)
  | k + 1 =>
    let s := ceSALMSeq a b c lam₀ k
    let lamT := (b k / (b k + 1)) * s.1 + (1 / (b k + 1)) * s.2
    let tau := c k / (b k + 1)
    let xN := lamT / (1 + tau)
    (lamT - tau * xN, s.2 - a k * xN)

/-- **Counterexample to the literal `dist_{L⁻¹}(x₀, Ω)` term in Section 4 Corollary
(`Manuscript.tex` lines 775, 778):** on `H = H' = ℝ`, `L = id`,
`φ(x, u) = (1 / 2) x²` if `x = u` else `⊤`, `a_k = 1`, `b_0 = 0`, `b_k = 1` (`k ≥ 1`), `c_k = 1`,
`A_k = a_k b_k`, `λ₀ = 2`, and saddle point `(0, 0)` with `Ω = {0}`, choosing `x₀ = 0 ∈ Ω`
(note `x₀` is uninitialized in Algorithm 2) makes both literal RHS bounds equal `0`, while
`L(0, 0) - L(x₁, λ₁) = 1 / 2 > 0` and `(a₀ c₀ - a₀² / 2) ‖u₁‖_L² = 1 / 2 > 0`. -/
theorem counterexample_salm_dist_x0_vs_lam0 :
    let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let φ : ℝ × ℝ → EReal := fun p ↦ if p.1 = p.2 then ((p.1 ^ 2 / 2 : ℝ) : EReal) else ⊤
    let a : ℕ → ℝ := fun _ ↦ 1
    let b : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1
    let c : ℕ → ℝ := fun _ ↦ 1
    let A : ℕ → ℝ := fun k ↦ a k * b k
    let lam₀ : ℝ := 2
    let x₀ : ℝ := 0
    ∃ (x u lam z : ℕ → ℝ),
      IsPosDefOp L ∧ IsClosedProperConvexProd φ ∧
        IsSPPAParamSeq a b c ∧ (∀ k, A k = a k * b k) ∧
        (∀ k, 0 ≤ A (k + 1) - A k) ∧ (∀ k, A (k + 1) - A k ≤ a k) ∧
        (∀ k, a k / 2 ≤ c k) ∧
        IsSALMSeq L φ a b c lam₀ x u lam z ∧
        IsLagrangianSaddlePoint φ 0 0 ∧
        (0 : ℝ) ∈ minimizerSet (salmDualObj φ) ∧
        (A 0 / A 1) * ((salmLagrangian φ 0 0).toReal -
            (⨅ x' : ℝ, salmLagrangian φ x' lam₀).toReal) +
          distL (posDefInv L isPosDefOp_id) x₀ (minimizerSet (salmDualObj φ)) ^ 2 / (2 * A 1) <
          (salmLagrangian φ 0 0).toReal - (salmLagrangian φ (x 1) (lam 1)).toReal ∧
        A 0 * ((salmLagrangian φ 0 0).toReal -
            (⨅ x' : ℝ, salmLagrangian φ x' lam₀).toReal) +
          (1 / 2 : ℝ) * distL (posDefInv L isPosDefOp_id) x₀ (minimizerSet (salmDualObj φ)) ^ 2 <
          ∑' k, (a k * c k - a k ^ 2 / 2) * normL L (u (k + 1)) ^ 2 := by
  intro L φ a b c A lam₀ x₀
  have hL : IsPosDefOp L := isPosDefOp_id
  have hφ : IsClosedProperConvexProd φ := by
    rw [isClosedProperConvexProd_iff]
    refine ⟨TauCeti.isProper_iff.2 ⟨fun p ↦ ?_, ⟨(0, 0), by simp [φ]⟩⟩, ?_, ?_⟩
    · by_cases h : p.1 = p.2 <;> simp [φ, h]
    · rw [lowerSemicontinuous_iff_isClosed_preimage]
      intro y
      cases y with
      | top => simp
      | bot =>
        have heq : φ ⁻¹' Set.Iic ⊥ = ∅ := by
          ext p
          by_cases h : p.1 = p.2 <;> simp [φ, h]
        rw [heq]; exact isClosed_empty
      | coe r =>
        have heq : φ ⁻¹' Set.Iic (r : EReal) =
            {p : ℝ × ℝ | p.1 = p.2} ∩ {p : ℝ × ℝ | p.1 ^ 2 / 2 ≤ r} := by
          ext p
          by_cases h : p.1 = p.2 <;> simp [φ, h]
        rw [heq]
        exact (isClosed_eq continuous_fst continuous_snd).inter
          (isClosed_le ((continuous_fst.pow 2).div_const 2) continuous_const)
    · intro p hp q hq s t hs ht hst
      simp only [Set.mem_ofPred_eq] at hp hq ⊢
      have hp_eq : p.1.1 = p.1.2 := by
        by_contra hne; simp [φ, hne] at hp
      have hq_eq : q.1.1 = q.1.2 := by
        by_contra hne; simp [φ, hne] at hq
      simp only [φ, hp_eq, ↓reduceIte, EReal.coe_le_coe_iff] at hp
      simp only [φ, hq_eq, ↓reduceIte, EReal.coe_le_coe_iff] at hq
      have hcomb : (s • p + t • q).1.1 = (s • p + t • q).1.2 := by
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, hp_eq, hq_eq]
      dsimp only [φ]
      simp only [hcomb, ↓reduceIte]
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        EReal.coe_le_coe_iff]
      have hquad_le : (s * p.1.1 + t * q.1.1) ^ 2 ≤ s * p.1.1 ^ 2 + t * q.1.1 ^ 2 := by
        have hid : s * p.1.1 ^ 2 + t * q.1.1 ^ 2 - (s * p.1.1 + t * q.1.1) ^ 2 =
            s * t * (p.1.1 - q.1.1) ^ 2 := by
          calc s * p.1.1 ^ 2 + t * q.1.1 ^ 2 - (s * p.1.1 + t * q.1.1) ^ 2
              = (s + t) * (s * p.1.1 ^ 2 + t * q.1.1 ^ 2) - (s * p.1.1 + t * q.1.1) ^ 2 := by
                  rw [hst, one_mul]
            _ = s * t * (p.1.1 - q.1.1) ^ 2 := by ring
        linarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (p.1.1 - q.1.1))]
      rw [hp_eq, hq_eq] at hquad_le
      nlinarith
  have hparam : IsSPPAParamSeq a b c := by
    rw [isSPPAParamSeq_iff]
    refine ⟨by norm_num [a], by norm_num [b], fun k hk ↦ ?_, fun k ↦ by norm_num [c]⟩
    have hk0 : k ≠ 0 := by omega
    simp [a, b, hk0]
  have hA : ∀ k, A k = a k * b k := fun _ ↦ rfl
  have hA_mono : ∀ k, 0 ≤ A (k + 1) - A k := fun k ↦ by
    cases k <;> norm_num [A, a, b]
  have hA_le : ∀ k, A (k + 1) - A k ≤ a k := fun k ↦ by
    cases k <;> norm_num [A, a, b]
  have hc_ge : ∀ k, a k / 2 ≤ c k := fun _ ↦ by norm_num [a, c]
  have hlag_val (x_v lam_v : ℝ) :
      salmLagrangian φ x_v lam_v = ((x_v ^ 2 / 2 - lam_v * x_v : ℝ) : EReal) := by
    rw [salmLagrangian_def]
    refine le_antisymm ?_ (le_iInf fun u ↦ ?_)
    · refine (iInf_le _ x_v).trans_eq ?_
      simp [φ, mul_comm, EReal.coe_sub]
    · by_cases h : x_v = u
      · subst h; simp [φ, mul_comm, EReal.coe_sub]
      · dsimp only [φ]
        simp only [h, ↓reduceIte, EReal.top_sub_coe, le_top]
  have hsaddle : IsLagrangianSaddlePoint φ 0 0 :=
    isLagrangianSaddlePoint_iff.2 fun x_v lam_v ↦ by
      rw [hlag_val, hlag_val, hlag_val, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> nlinarith [sq_nonneg x_v]
  have h0_min : (0 : ℝ) ∈ minimizerSet (salmDualObj φ) := by
    rw [mem_minimizerSet_iff]
    intro lam_v
    rw [salmDualObj_eq_neg_iInf_salmLagrangian, salmDualObj_eq_neg_iInf_salmLagrangian,
      EReal.neg_le_neg_iff]
    have hinf0 : (⨅ x' : ℝ, salmLagrangian φ x' 0) = (0 : EReal) := by
      refine le_antisymm ((iInf_le _ 0).trans_eq (by simp [hlag_val])) (le_iInf fun x' ↦ ?_)
      rw [hlag_val, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg x']
    rw [hinf0]
    exact (iInf_le _ 0).trans_eq (by simp [hlag_val])
  have hmin_sub (tau : ℝ) (htau : 0 ≤ tau) (lt : ℝ) :
      let xN := lt / (1 + tau)
      IsMinOn (salmSubproblemObj L φ tau lt) Set.univ (xN, xN) := by
    intro xN p _
    by_cases h : p.1 = p.2
    · simp only [Set.mem_ofPred_eq, salmSubproblemObj_def, φ, L, h, ↓reduceIte, normL_id,
        Real.norm_eq_abs, sq_abs, Real.inner_apply, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hxN : (1 + tau) * xN = lt := by
        dsimp only [xN]; field_simp [show (1 + tau : ℝ) ≠ 0 by linarith]
      have hdiff : ((p.2 ^ 2 / 2 : ℝ) + (tau / 2 * p.2 ^ 2 - p.2 * lt)) -
          ((xN ^ 2 / 2 : ℝ) + (tau / 2 * xN ^ 2 - xN * lt)) =
          ((1 + tau) / 2) * (p.2 - xN) ^ 2 + ((1 + tau) * xN - lt) * (p.2 - xN) := by ring
      have hge : 0 ≤ ((1 + tau) / 2) * (p.2 - xN) ^ 2 + ((1 + tau) * xN - lt) * (p.2 - xN) := by
        rw [hxN, sub_self, zero_mul, add_zero]; positivity
      linarith
    · simp only [Set.mem_ofPred_eq, salmSubproblemObj_def, φ, h, ↓reduceIte, EReal.top_add_coe,
        le_top]
  let lam : ℕ → ℝ := fun k ↦ (ceSALMSeq a b c lam₀ k).1
  let z : ℕ → ℝ := fun k ↦ (ceSALMSeq a b c lam₀ k).2
  let x : ℕ → ℝ := fun k ↦ match k with
    | 0 => x₀
    | k + 1 => (salmLamTilde b lam z k) / (1 + c k / (b k + 1))
  let u : ℕ → ℝ := x
  have hsalm : IsSALMSeq L φ a b c lam₀ x u lam z := by
    rw [isSALMSeq_iff]
    refine ⟨rfl, rfl, fun k ↦ ?_⟩
    have hlt : salmLamTilde b lam z k = (b k / (b k + 1)) * (ceSALMSeq a b c lam₀ k).1 +
        (1 / (b k + 1)) * (ceSALMSeq a b c lam₀ k).2 := salmLamTilde_def b lam z k
    have hτ : 0 ≤ c k / (b k + 1) :=
      div_nonneg (hparam.c_pos k).le (by linarith [hparam.b_nonneg k])
    refine ⟨hmin_sub (c k / (b k + 1)) hτ (salmLamTilde b lam z k), ?_, ?_⟩
    · change (ceSALMSeq a b c lam₀ (k + 1)).1 =
        salmLamTilde b lam z k - (c k / (b k + 1)) * x (k + 1)
      simp only [ceSALMSeq, hlt, x]
    · change (ceSALMSeq a b c lam₀ (k + 1)).2 =
        (ceSALMSeq a b c lam₀ k).2 - a k * x (k + 1)
      simp only [ceSALMSeq, hlt, x]
  have hx1 : x 1 = 1 := by simp [x, salmLamTilde_def, lam, z, ceSALMSeq, b, c]; norm_num
  have hlam1 : lam 1 = 1 := by simp [lam, ceSALMSeq, b, c]; norm_num
  have hA0 : A 0 = 0 := by norm_num [A, a, b]
  have hd : distL (posDefInv L hL) x₀ (minimizerSet (salmDualObj φ)) = 0 :=
    le_antisymm ((distL_le_normL_sub _ x₀ h0_min).trans_eq (by simp [x₀]))
      (distL_nonneg _ x₀ ⟨0, h0_min⟩)
  have hlhs0 : (A 0 / A 1) * ((salmLagrangian φ 0 0).toReal -
      (⨅ x' : ℝ, salmLagrangian φ x' lam₀).toReal) +
      distL (posDefInv L hL) x₀ (minimizerSet (salmDualObj φ)) ^ 2 / (2 * A 1) = 0 := by
    simp [hA0, hd]
  have hgap1 : (salmLagrangian φ 0 0).toReal - (salmLagrangian φ (x 1) (lam 1)).toReal = 1 / 2 := by
    rw [hlag_val, hlag_val, hx1, hlam1, EReal.toReal_coe, EReal.toReal_coe]; norm_num
  have hlhs_sum0 : A 0 * ((salmLagrangian φ 0 0).toReal -
      (⨅ x' : ℝ, salmLagrangian φ x' lam₀).toReal) +
      (1 / 2 : ℝ) * distL (posDefInv L hL) x₀ (minimizerSet (salmDualObj φ)) ^ 2 = 0 := by
    simp [hA0, hd]
  have hsum_u : Summable (fun k ↦ (a k * c k - a k ^ 2 / 2) * normL L (u (k + 1)) ^ 2) :=
    (summable_and_tsum_salm_normL_sq_le_of_A_zero hL hφ hparam hA hA_mono hA_le
      hc_ge hsalm hsaddle (by norm_num [A, a, b])).1
  have htsum_ge : (1 / 2 : ℝ) ≤ ∑' k, (a k * c k - a k ^ 2 / 2) * normL L (u (k + 1)) ^ 2 := by
    have hnn : ∀ k, 0 ≤ (a k * c k - a k ^ 2 / 2) * normL L (u (k + 1)) ^ 2 := fun k ↦
      mul_nonneg (by linarith [mul_le_mul_of_nonneg_left (hc_ge k) (hparam.a_nonneg k)])
        (sq_nonneg _)
    have hterm0 : (a 0 * c 0 - a 0 ^ 2 / 2) * normL L (u 1) ^ 2 = 1 / 2 := by
      have hu1 : u 1 = 1 := hx1
      rw [hu1, normL_id]; norm_num [a, c]
    exact hterm0.symm.le.trans (hsum_u.le_tsum 0 fun k _ ↦ hnn k)
  exact ⟨x, u, lam, z, hL, hφ, hparam, hA, hA_mono, hA_le, hc_ge, hsalm, hsaddle, h0_min,
    by linarith [hlhs0, hgap1], by linarith [hlhs_sum0, htsum_ge]⟩

end CounterexampleSALM

section LinearEqualityConstraints

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H']

/-- Perturbation function `φ(x, u) = f(x) + I(A x - b = u)` for linearly constrained convex
minimization `min { f(x) | A x = b }`. -/
def linearConstraintPerturb (f : H → EReal) (A : H →L[ℝ] H') (b : H') (p : H × H') : EReal := by
  classical exact if A p.1 - b = p.2 then f p.1 else ⊤

/-- Definitional formula for `Papers.arxiv_2412_09077.linearConstraintPerturb`. -/
theorem linearConstraintPerturb_def (f : H → EReal) (A : H →L[ℝ] H') (b : H') (p : H × H') :
    linearConstraintPerturb f A b p =
      @ite EReal (A p.1 - b = p.2) (Classical.propDecidable _) (f p.1) ⊤ := (rfl)

/-- For any `f ∈ Γ₀(H)` and bounded linear map `A : H →L[ℝ] H'`, `linearConstraintPerturb f A b`
belongs to $\Gamma_0(\mathcal{H} \times \mathcal{H}')$. -/
theorem isClosedProperConvexProd_linearConstraintPerturb {f : H → EReal}
    (hf : IsClosedProperConvex f) (A : H →L[ℝ] H') (b : H') :
    IsClosedProperConvexProd (linearConstraintPerturb f A b) := by
  classical
  rw [isClosedProperConvexProd_iff]
  refine ⟨TauCeti.isProper_iff.2 ⟨fun p ↦ ?_, ?_⟩, ?_, ?_⟩
  · by_cases h : A p.1 - b = p.2
    · simp [linearConstraintPerturb_def, h, hf.isProper.ne_bot]
    · simp [linearConstraintPerturb_def, h]
  · obtain ⟨x₀, hx₀⟩ := hf.isProper.exists_ne_top
    exact ⟨(x₀, A x₀ - b), by simp [linearConstraintPerturb_def, hx₀]⟩
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    by_cases hy : y = ⊤
    · subst hy; simp
    · have heq : linearConstraintPerturb f A b ⁻¹' Set.Iic y =
          {p : H × H' | A p.1 - b = p.2} ∩ {p : H × H' | f p.1 ≤ y} := by
        ext p
        by_cases h : A p.1 - b = p.2 <;> simp [linearConstraintPerturb_def, h, hy]
      rw [heq]
      refine (isClosed_eq ((A.continuous.comp continuous_fst).sub continuous_const)
        continuous_snd).inter ?_
      exact (hf.lowerSemicontinuous.isClosed_preimage y).preimage continuous_fst
  · intro p hp q hq s t hs ht hst
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    have hp_eq : A p.1.1 - b = p.1.2 := by
      by_contra hne; simp [linearConstraintPerturb_def, hne] at hp
    have hq_eq : A q.1.1 - b = q.1.2 := by
      by_contra hne; simp [linearConstraintPerturb_def, hne] at hq
    simp only [linearConstraintPerturb_def, hp_eq, ↓reduceIte] at hp
    simp only [linearConstraintPerturb_def, hq_eq, ↓reduceIte] at hq
    have hcomb : A (s • p + t • q).1.1 - b = (s • p + t • q).1.2 := by
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, map_add, map_smul]
      rw [← hp_eq, ← hq_eq]
      calc s • A p.1.1 + t • A q.1.1 - b
          = s • A p.1.1 + t • A q.1.1 - (s + t) • b := by rw [hst, one_smul]
        _ = s • (A p.1.1 - b) + t • (A q.1.1 - b) := by simp only [smul_sub, add_smul]; abel
    dsimp only [linearConstraintPerturb]
    simp only [hcomb, ↓reduceIte]
    simpa only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] using
      hf.convex_epigraph (x := (p.1.1, p.2)) (y := (q.1.1, q.2)) hp hq hs ht hst

/-- Lagrangian simplification for linear equality constraints (`Manuscript.tex` lines 742–744):
`L(x, λ) = f(x) - ⟨λ, A x - b⟩`. -/
theorem salmLagrangian_linearConstraintPerturb (f : H → EReal) (A : H →L[ℝ] H') (b : H')
    (x : H) (lam : H') :
    salmLagrangian (linearConstraintPerturb f A b) x lam =
      f x - (⟪lam, A x - b⟫_ℝ : EReal) := by
  classical
  rw [salmLagrangian_def]
  refine le_antisymm ((iInf_le _ (A x - b)).trans_eq (by simp [linearConstraintPerturb_def]))
    (le_iInf fun u ↦ ?_)
  by_cases h : A x - b = u
  · subst h; simp [linearConstraintPerturb_def]
  · simp [linearConstraintPerturb_def, h]

/-- Reduction of the SALM subproblem for linear equality constraints (`Manuscript.tex` lines
746–750) to an `x`-only minimization over `H` together with `uNext = A xNext - b`. -/
theorem isMinOn_salmSubproblemObj_linearConstraintPerturb_iff (L : H' →L[ℝ] H') {f : H → EReal}
    (hf : ∃ x₀ : H, f x₀ ≠ ⊤) (A : H →L[ℝ] H') (b : H') (τ : ℝ) (lamTilde : H')
    (xNext : H) (uNext : H') :
    IsMinOn (salmSubproblemObj L (linearConstraintPerturb f A b) τ lamTilde) Set.univ
        (xNext, uNext) ↔
      uNext = A xNext - b ∧
        IsMinOn (fun x : H ↦ f x +
            (((τ / 2 : ℝ) * normL L (A x - b) ^ 2 - ⟪lamTilde, A x - b⟫_ℝ : ℝ) : EReal))
          Set.univ xNext := by
  classical
  constructor
  · intro hmin
    have hu : A xNext - b = uNext := by
      by_contra hne
      obtain ⟨x₀, hx₀⟩ := hf
      have h0 := hmin (Set.mem_univ (x₀, A x₀ - b))
      simp only [Set.mem_ofPred_eq, salmSubproblemObj_def, linearConstraintPerturb_def, hne,
        ↓reduceIte, EReal.top_add_coe, top_le_iff] at h0
      exact EReal.add_ne_top hx₀ (EReal.coe_ne_top _) h0
    refine ⟨hu.symm, fun x _ ↦ ?_⟩
    simpa [salmSubproblemObj_def, linearConstraintPerturb_def, hu] using
      hmin (Set.mem_univ (x, A x - b))
  · rintro ⟨rfl, hmin⟩ ⟨x, u⟩ _
    by_cases h : A x - b = u
    · subst h
      simpa [salmSubproblemObj_def, linearConstraintPerturb_def] using hmin (Set.mem_univ x)
    · simp only [Set.mem_ofPred_eq, salmSubproblemObj_def, linearConstraintPerturb_def, h,
        ↓reduceIte, EReal.top_add_coe, le_top]

end LinearEqualityConstraints

section Witness2D

private def witness2DSeq (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (a b c : ℕ → ℝ) (lam₀ : EuclideanSpace ℝ (Fin 2)) :
    ℕ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)
  | 0 => (lam₀, lam₀)
  | k + 1 =>
    let st := witness2DSeq L a b c lam₀ k
    let lamT := (b k / (b k + 1)) • st.1 + (1 / (b k + 1)) • st.2
    let tau := c k / (b k + 1)
    let s := (lamT 0 + 10 * tau) / (1 + 10 * tau)
    let uN := (2 * s - 2) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))
    (lamT - tau • L uN, st.2 - a k • L uN)

/-- **Concrete 2D non-scalar SALM witness:** on
`H = H' = EuclideanSpace ℝ (Fin 2)` with anisotropic positive definite `L = diag(5, 2)`,
`f(x) = (1 / 2) ‖x‖²`, `A(x₀, x₁) = (x₀ + x₁, 0)`, `b = (2, 0)`, `a_k = 1`, `b_k = k`,
`c_k = 1`, `A_k = k`, `λ₀ = (3, 0)`, and saddle point `((1, 1), (1, 0))`, the generated SALM
iterates satisfy `IsSALMSeq` and both repaired Section 4 Corollary bounds (`O(1 / k)` Lagrangian
gap and `L`-weighted perturbation-norm summability). -/
theorem salm_linearConstraint_witness_2d :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let e0 : E2 := EuclideanSpace.single 0 1
    let L : E2 →L[ℝ] E2 :=
      (2 : ℝ) • ContinuousLinearMap.id ℝ E2 + (3 : ℝ) • (innerSL ℝ e0).smulRight e0
    let A : E2 →L[ℝ] E2 := (innerSL ℝ (WithLp.toLp 2 ![1, 1])).smulRight e0
    let bVec : E2 := (2 : ℝ) • e0
    let f : E2 → EReal := fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
    let φ : E2 × E2 → EReal := linearConstraintPerturb f A bVec
    let a : ℕ → ℝ := fun _ ↦ 1
    let b : ℕ → ℝ := fun k ↦ (k : ℝ)
    let c : ℕ → ℝ := fun _ ↦ 1
    let bigA : ℕ → ℝ := fun k ↦ a k * b k
    let lam₀ : E2 := (3 : ℝ) • e0
    let xStar : E2 := WithLp.toLp 2 ![1, 1]
    let lamStar : E2 := e0
    ∃ (hL : IsPosDefOp L) (x u lam z : ℕ → E2),
      (∀ α : ℝ, L ≠ α • ContinuousLinearMap.id ℝ E2) ∧
        IsClosedProperConvexProd φ ∧ IsSPPAParamSeq a b c ∧
        IsSALMSeq L φ a b c lam₀ x u lam z ∧ IsLagrangianSaddlePoint φ xStar lamStar ∧
        (∀ k ≥ 1,
          (salmLagrangian φ xStar lamStar).toReal - (salmLagrangian φ (x k) (lam k)).toReal ≤
            (bigA 0 / bigA k) * ((salmLagrangian φ xStar lamStar).toReal -
                (⨅ x' : E2, salmLagrangian φ x' lam₀).toReal) +
              distL (posDefInv L hL) lam₀ (minimizerSet (salmDualObj φ)) ^ 2 / (2 * bigA k)) ∧
        Summable (fun k ↦ (a k * c k - a k ^ 2 / 2) * normL L (u (k + 1)) ^ 2) ∧
        (∑' k, (a k * c k - a k ^ 2 / 2) * normL L (u (k + 1)) ^ 2) ≤
          bigA 0 * ((salmLagrangian φ xStar lamStar).toReal -
              (⨅ x' : E2, salmLagrangian φ x' lam₀).toReal) +
            (1 / 2 : ℝ) * distL (posDefInv L hL) lam₀ (minimizerSet (salmDualObj φ)) ^ 2 := by
  intro E2 e0 L A bVec f φ a b c bigA lam₀ xStar lamStar
  have he0_self : ⟪e0, e0⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e0]
  let e1 : E2 := EuclideanSpace.single 1 1
  have he01 : ⟪e0, e1⟫_ℝ = 0 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e0, e1]
  have he1_self : ⟪e1, e1⟫_ℝ = 1 := by rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e1]
  have hproj_symm : ((innerSL ℝ e0).smulRight e0).IsSymmetric := fun x y ↦ by
    change ⟪⟪e0, x⟫_ℝ • e0, y⟫_ℝ = ⟪x, ⟪e0, y⟫_ℝ • e0⟫_ℝ
    simp only [real_inner_smul_left, real_inner_smul_right, real_inner_comm x e0]; ring
  have hL : IsPosDefOp L := by
    rw [isPosDefOp_iff]
    refine ⟨(LinearMap.IsSymmetric.id.smul (c := (2 : ℝ)) (by simp)).add
      (hproj_symm.smul (c := (3 : ℝ)) (by simp)), 2, by positivity, fun x ↦ ?_⟩
    change 2 * ‖x‖ ^ 2 ≤ ⟪(2 : ℝ) • x + (3 : ℝ) • (⟪e0, x⟫_ℝ • e0), x⟫_ℝ
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    nlinarith [mul_self_nonneg ⟪e0, x⟫_ℝ]
  have hL_e0 : L e0 = (5 : ℝ) • e0 := by
    change (2 : ℝ) • e0 + (3 : ℝ) • (⟪e0, e0⟫_ℝ • e0) = (5 : ℝ) • e0
    rw [he0_self, one_smul]; module
  have hL_e1 : L e1 = (2 : ℝ) • e1 := by
    change (2 : ℝ) • e1 + (3 : ℝ) • (⟪e0, e1⟫_ℝ • e0) = (2 : ℝ) • e1
    rw [he01, zero_smul, smul_zero, add_zero]
  have hL_ns : ∀ α : ℝ, L ≠ α • ContinuousLinearMap.id ℝ E2 := fun α hc ↦ by
    have h0 : ⟪L e0, e0⟫_ℝ = ⟪α • e0, e0⟫_ℝ := congrArg (fun v : E2 ↦ ⟪v, e0⟫_ℝ)
      (DFunLike.congr_fun hc e0)
    have h1 : ⟪L e1, e1⟫_ℝ = ⟪α • e1, e1⟫_ℝ := congrArg (fun v : E2 ↦ ⟪v, e1⟫_ℝ)
      (DFunLike.congr_fun hc e1)
    rw [hL_e0, real_inner_smul_left, real_inner_smul_left, he0_self] at h0
    rw [hL_e1, real_inner_smul_left, real_inner_smul_left, he1_self] at h1
    linarith
  have hf : IsClosedProperConvex f := by
    refine isClosedProperConvex_coe (continuous_const.mul (continuous_norm.pow 2))
      ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
    simp only [smul_eq_mul]
    have hnorm : ‖s • x + t • y‖ ≤ s * ‖x‖ + t * ‖y‖ := (norm_add_le _ _).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht])
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hdiff : s * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - (s * ‖x‖ + t * ‖y‖) ^ 2 =
        s * t * (‖x‖ - ‖y‖) ^ 2 := by
      calc s * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - (s * ‖x‖ + t * ‖y‖) ^ 2
          = (s + t) * (s * ‖x‖ ^ 2 + t * ‖y‖ ^ 2) - (s * ‖x‖ + t * ‖y‖) ^ 2 := by
              rw [hst, one_mul]
        _ = s * t * (‖x‖ - ‖y‖) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (‖x‖ - ‖y‖))]
  have hφ : IsClosedProperConvexProd φ := isClosedProperConvexProd_linearConstraintPerturb hf A bVec
  have hparam : IsSPPAParamSeq a b c := by
    rw [isSPPAParamSeq_iff]
    refine ⟨by norm_num [a], by norm_num [b], fun k hk ↦ ⟨by norm_num [a],
      Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)⟩, fun _ ↦ by norm_num [c]⟩
  have hA : ∀ k, bigA k = a k * b k := fun _ ↦ rfl
  have hA_mono : ∀ k, 0 ≤ bigA (k + 1) - bigA k := fun k ↦ by simp [bigA, a, b]
  have hA_le : ∀ k, bigA (k + 1) - bigA k ≤ a k := fun k ↦ by simp [bigA, a, b]
  have hc_ge : ∀ k, a k / 2 ≤ c k := fun _ ↦ by norm_num [a, c]
  have hnormL_smul_e0 (r : ℝ) : normL L (r • e0) ^ 2 = 5 * r ^ 2 := by
    rw [normL_sq hL.isPositive, ContinuousLinearMap.map_smul, hL_e0, smul_smul,
      real_inner_smul_left, real_inner_smul_right, he0_self]; ring
  have hA_apply (v : E2) : A v = (v 0 + v 1) • e0 := by
    have hinner : ⟪WithLp.toLp 2 ![1, 1], v⟫_ℝ = v 0 + v 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_one]
    simp only [A, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hinner]
  have hA_sub (v : E2) : A v - bVec = (v 0 + v 1 - 2) • e0 := by
    rw [hA_apply]; dsimp only [bVec]; module
  have hnorm_sq (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]
  have hinner_lam (w : E2) (r : ℝ) : ⟪w, r • e0⟫_ℝ = w 0 * r := by
    rw [real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_two]; simp [e0]; ring
  have hsaddle : IsLagrangianSaddlePoint φ xStar lamStar :=
    isLagrangianSaddlePoint_iff.2 fun v w ↦ by
      rw [salmLagrangian_linearConstraintPerturb, salmLagrangian_linearConstraintPerturb,
        salmLagrangian_linearConstraintPerturb]
      have hxStar_Ax : A xStar - bVec = 0 := by
        rw [hA_sub, show xStar 0 + xStar 1 - 2 = 0 by simp [xStar]; norm_num, zero_smul]
      have hxStar_norm : ‖xStar‖ ^ 2 = 2 := by rw [hnorm_sq]; simp [xStar]; norm_num
      have hL_xx : f xStar - (⟪w, A xStar - bVec⟫_ℝ : EReal) = ((1 : ℝ) : EReal) := by
        dsimp only [f]; rw [hxStar_norm, hxStar_Ax, inner_zero_right, EReal.coe_zero, sub_zero]
        rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num]
      have hL_star : f xStar - (⟪lamStar, A xStar - bVec⟫_ℝ : EReal) = ((1 : ℝ) : EReal) := by
        dsimp only [f]; rw [hxStar_norm, hxStar_Ax, inner_zero_right, EReal.coe_zero, sub_zero]
        rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num]
      have hlamStar_eq : ⟪lamStar, A v - bVec⟫_ℝ = v 0 + v 1 - 2 := by
        rw [hA_sub, real_inner_smul_right, show ⟪lamStar, e0⟫_ℝ = 1 from he0_self]; ring
      have hL_vx : f v - (⟪lamStar, A v - bVec⟫_ℝ : EReal) =
          (((1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) - (v 0 + v 1 - 2) : ℝ) : EReal) := by
        dsimp only [f]; rw [hlamStar_eq, hnorm_sq, ← EReal.coe_sub]
      rw [hL_xx, hL_star, hL_vx, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      exact ⟨le_rfl, by nlinarith [sq_nonneg (v 0 - 1), sq_nonneg (v 1 - 1)]⟩
  have hmin_sub (tau : ℝ) (htau : 0 ≤ tau) (lt : E2) :
      let s := (lt 0 + 10 * tau) / (1 + 10 * tau)
      let xN : E2 := WithLp.toLp 2 ![s, s]
      IsMinOn (salmSubproblemObj L φ tau lt) Set.univ (xN, A xN - bVec) := by
    intro s xN
    rw [isMinOn_salmSubproblemObj_linearConstraintPerturb_iff L ⟨0, by simp [f]⟩ A bVec]
    refine ⟨rfl, fun v _ ↦ ?_⟩
    simp only [f, hA_sub, hnormL_smul_e0, hinner_lam, hnorm_sq, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    have hxN0 : xN 0 = s := by simp [xN]
    have hxN1 : xN 1 = s := by simp [xN]
    have hs_eq : (1 + 10 * tau) * s = lt 0 + 10 * tau := by
      dsimp only [s]; field_simp [show (1 + 10 * tau : ℝ) ≠ 0 by linarith]
    rw [hxN0, hxN1]
    have hdiff : ((1 / 2 : ℝ) * (v 0 ^ 2 + v 1 ^ 2) +
          (tau / 2 * (5 * (v 0 + v 1 - 2) ^ 2) - lt 0 * (v 0 + v 1 - 2))) -
        ((1 / 2 : ℝ) * (s ^ 2 + s ^ 2) +
          (tau / 2 * (5 * (s + s - 2) ^ 2) - lt 0 * (s + s - 2))) =
        (1 / 2 : ℝ) * ((v 0 - s) ^ 2 + (v 1 - s) ^ 2) +
          (5 * tau / 2 : ℝ) * ((v 0 - s) + (v 1 - s)) ^ 2 +
          ((1 + 10 * tau) * s - (lt 0 + 10 * tau)) * ((v 0 - s) + (v 1 - s)) := by ring
    have hge : 0 ≤ (1 / 2 : ℝ) * ((v 0 - s) ^ 2 + (v 1 - s) ^ 2) +
        (5 * tau / 2 : ℝ) * ((v 0 - s) + (v 1 - s)) ^ 2 +
        ((1 + 10 * tau) * s - (lt 0 + 10 * tau)) * ((v 0 - s) + (v 1 - s)) := by
      rw [hs_eq, sub_self, zero_mul, add_zero]; positivity
    exact sub_nonneg.1 (hdiff ▸ hge)
  let lam : ℕ → E2 := fun k ↦ (witness2DSeq L a b c lam₀ k).1
  let z : ℕ → E2 := fun k ↦ (witness2DSeq L a b c lam₀ k).2
  let x : ℕ → E2 := fun k ↦ match k with
    | 0 => xStar
    | k + 1 =>
      let lamT := salmLamTilde b lam z k
      let tau := c k / (b k + 1)
      let s := (lamT 0 + 10 * tau) / (1 + 10 * tau)
      WithLp.toLp 2 ![s, s]
  let u : ℕ → E2 := fun k ↦ A (x k) - bVec
  have hu_succ (k : ℕ) :
      u (k + 1) = (2 * ((salmLamTilde b lam z k 0 + 10 * (c k / (b k + 1))) /
        (1 + 10 * (c k / (b k + 1)))) - 2) • e0 := by
    simp only [u, hA_sub, x, Matrix.cons_val_zero, Matrix.cons_val_one]; congr 1; ring
  have hsalm : IsSALMSeq L φ a b c lam₀ x u lam z := by
    rw [isSALMSeq_iff]
    refine ⟨rfl, rfl, fun k ↦ ?_⟩
    have hτ : 0 ≤ c k / (b k + 1) :=
      div_nonneg (hparam.c_pos k).le (by linarith [hparam.b_nonneg k])
    have hmin_k := hmin_sub (c k / (b k + 1)) hτ (salmLamTilde b lam z k)
    have hlt : salmLamTilde b lam z k = (b k / (b k + 1)) • (witness2DSeq L a b c lam₀ k).1 +
        (1 / (b k + 1)) • (witness2DSeq L a b c lam₀ k).2 := salmLamTilde_def b lam z k
    refine ⟨hmin_k, ?_, ?_⟩
    · change (witness2DSeq L a b c lam₀ (k + 1)).1 =
        salmLamTilde b lam z k - (c k / (b k + 1)) • L (u (k + 1))
      rw [hu_succ k]; simp [witness2DSeq, hlt, e0]
    · change (witness2DSeq L a b c lam₀ (k + 1)).2 =
        (witness2DSeq L a b c lam₀ k).2 - a k • L (u (k + 1))
      rw [hu_succ k]; simp [witness2DSeq, hlt, e0]
  have hlam₀_fin : (⨅ x' : E2, salmLagrangian φ x' lam₀) ≠ ⊥ := by
    have hle_all : ∀ x' : E2, ((-3 : ℝ) : EReal) ≤ salmLagrangian φ x' lam₀ := fun x' ↦ by
      rw [salmLagrangian_linearConstraintPerturb, hA_sub, hinner_lam]
      have hlam₀_0 : lam₀ 0 = 3 := by
        dsimp only [lam₀]; rw [PiLp.smul_apply, smul_eq_mul]; simp [e0]
      rw [hlam₀_0]; dsimp only [f]; rw [hnorm_sq, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg (x' 0 - 3), sq_nonneg (x' 1 - 3)]
    intro hbot
    have h := le_iInf hle_all
    rw [hbot, le_bot_iff] at h; exact EReal.coe_ne_bot _ h
  have hrate : ∀ k ≥ 1,
      (salmLagrangian φ xStar lamStar).toReal - (salmLagrangian φ (x k) (lam k)).toReal ≤
        (bigA 0 / bigA k) * ((salmLagrangian φ xStar lamStar).toReal -
            (⨅ x' : E2, salmLagrangian φ x' lam₀).toReal) +
          distL (posDefInv L hL) lam₀ (minimizerSet (salmDualObj φ)) ^ 2 / (2 * bigA k) :=
    fun k hk ↦ salm_rate_bound hL hφ hparam hA hA_mono hA_le hc_ge hsalm hsaddle hlam₀_fin hk
  have hsum := summable_and_tsum_salm_normL_sq_le hL hφ hparam hA hA_mono hA_le hc_ge hsalm
    hsaddle hlam₀_fin
  exact ⟨hL, x, u, lam, z, hL_ns, hφ, hparam, hsalm, hsaddle, hrate, hsum.1, hsum.2⟩

end Witness2D

end Papers.arxiv_2412_09077
