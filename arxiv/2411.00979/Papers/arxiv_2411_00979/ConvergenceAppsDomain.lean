module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, "A Block Coordinate
   and Variance-Reduced Method for Generalized Variational Inequalities of Minty Type",
   arXiv:2411.00979v2, https://arxiv.org/abs/2411.00979. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00979.StochasticSchedule

/-!
# Domain-Membership Helpers for REM Applications (`arXiv:2411.00979`)

Cumulative step-size positivity (`remA_pos_of_Icc'`) and convex domain preservation for ergodic
averages (`remAvgX_mem_domG`) separated from `ConvergenceAppsHelpers` to keep transitive imports
minimal across Section 4 application modules.

## Source correspondence

Read against `main.tex` (`sec:apps`, lines 679–921,
`arXiv:2411.00979v2`).
-/

public section

open Filter Set
open scoped BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2411_00979

section AppDomainHelpers

lemma remA_pos_of_Icc' {a : ℕ → ℝ} (ha_nn : ∀ r, 0 ≤ a r) {k : ℕ} (hk : 1 ≤ k)
    (ha_pos : ∀ i ∈ Finset.Icc 1 k, 0 < a i) : 0 < remA a k := by
  have ha1 := ha_pos 1 (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)
  calc (0 : ℝ) < a 1 := ha1
    _ = remA a 1 := by rw [remA_succ, remA_zero, zero_add]
    _ ≤ remA a k := remA_mono ha_nn hk

private lemma sum_Icc_eq_remA (a : ℕ → ℝ) (k : ℕ) : ∑ i ∈ Finset.Icc 1 k, a i = remA a k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsub : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsub, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), remA_succ, ih]; ring

lemma remAvgX_mem_domG {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} {domG : Set E} (hconv : Convex ℝ domG) (Fcomp : Fin m → E → E) {g ψ : E → ℝ}
    {x₀ : E} (hx₀ : x₀ ∈ domG) (p : Fin m → ℝ) {a : ℕ → ℝ} (ha_nn : ∀ r, 0 ≤ a r)
    {k : ℕ} (hk : 1 ≤ k) (ha_pos : ∀ i ∈ Finset.Icc 1 k, 0 < a i)
    (hex : ∀ zPt A, 0 ≤ A → ∃ u ∈ domG, IsMinOn (remProxObj g ψ x₀ zPt A) domG u)
    (J J' : ℕ → Ω → Fin m) (ω : Ω) :
    remAvgX domG Fcomp g ψ x₀ p a J J' k ω ∈ domG := by
  have hAk := remA_pos_of_Icc' ha_nn hk ha_pos
  rw [remAvgX_apply, remAvgXDet_apply, Finset.smul_sum]
  have hrew : (∑ i ∈ Finset.Icc 1 k, (remA a k)⁻¹ •
      (a i • remXDet domG Fcomp g ψ x₀ p a (fun r ↦ J r ω) (fun r ↦ J' r ω) i)) =
      ∑ i ∈ Finset.Icc 1 k, (a i / remA a k) •
        remXDet domG Fcomp g ψ x₀ p a (fun r ↦ J r ω) (fun r ↦ J' r ω) i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, div_eq_inv_mul]
  rw [hrew]
  exact hconv.sum_mem (fun i _ ↦ div_nonneg (ha_nn i) hAk.le)
    (by simp only [← Finset.sum_div, sum_Icc_eq_remA, div_self hAk.ne']) fun i _ ↦
      (remXDet_mem_and_isMinOn (Fcomp := Fcomp) (p := p) hx₀
        (fun r ↦ J r ω) (fun r ↦ J' r ω) hex ha_nn i).1

end AppDomainHelpers

end Papers.arxiv_2411_00979
