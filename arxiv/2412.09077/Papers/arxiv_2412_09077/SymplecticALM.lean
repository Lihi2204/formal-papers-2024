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

public import Papers.arxiv_2412_09077.DiscreteSPPA
public import Papers.arxiv_2412_09077.SALMDual

import Papers.arxiv_2412_09077.Auxiliary

/-!
# Symplectic Augmented Lagrangian Method (SALM) via Dual SPPA

This module formalizes Algorithm 2, the Section 4 Lemma, the dual SPPA
equivalence, and the repaired Section 4 Corollary from Section 4 of Yuan–Zhang
(`arXiv:2412.09077v1`) on arbitrary real Hilbert spaces `H` and `H'`.

The perturbation Lagrangian and dual objective setup live in `Papers.arxiv_2412_09077.SALMDual`;
the counterexample and linear equality constraint examples live in
`Papers.arxiv_2412_09077.SALMExamples`.

## Main declarations

* `Papers.arxiv_2412_09077.salmLamTilde`, `Papers.arxiv_2412_09077.IsSALMSeq`,
  `Papers.arxiv_2412_09077.salm_mem_subdifferential_succ`,
  `Papers.arxiv_2412_09077.salm_lagrangian_eq_of_isSALMSeq`,
  `Papers.arxiv_2412_09077.salm_eq_sppa`: Algorithm 2, Section 4 Lemma, and exact identification
  of `(λ_k, z_k)` and `u_{k+1}` with SPPA on `(salmDualObj φ, L⁻¹)`.
* `Papers.arxiv_2412_09077.IsLagrangianSaddlePoint`,
  `Papers.arxiv_2412_09077.mem_minimizerSet_salmDualObj_of_isLagrangianSaddlePoint`,
  `Papers.arxiv_2412_09077.salm_rate_bound`,
  `Papers.arxiv_2412_09077.summable_and_tsum_salm_normL_sq_le`,
  `Papers.arxiv_2412_09077.salm_rate_bound_of_A_zero`,
  `Papers.arxiv_2412_09077.summable_and_tsum_salm_normL_sq_le_of_A_zero`: repaired Section 4
  Corollary for the Lagrangian gap and `L`-weighted perturbation-norm summability.

## Source correspondence

Read against `Manuscript.tex` (`arXiv:2412.09077v1`):

* Section 4, lines 713–729: `Papers.arxiv_2412_09077.salmLamTilde`,
  `Papers.arxiv_2412_09077.IsSALMSeq`.
* Section 4, lines 755–768 (Section 4 Lemma):
  `Papers.arxiv_2412_09077.salm_mem_subdifferential_succ`,
  `Papers.arxiv_2412_09077.salm_lagrangian_eq_of_isSALMSeq`,
  `Papers.arxiv_2412_09077.salm_eq_sppa`.
* Section 4, lines 770–780 (Section 4 Corollary):
  `Papers.arxiv_2412_09077.IsLagrangianSaddlePoint`,
  `Papers.arxiv_2412_09077.salm_rate_bound`,
  `Papers.arxiv_2412_09077.salm_rate_bound_of_A_zero`,
  `Papers.arxiv_2412_09077.summable_and_tsum_salm_normL_sq_le`,
  `Papers.arxiv_2412_09077.summable_and_tsum_salm_normL_sq_le_of_A_zero`.

## Formalization Notes

* Section 4 Corollary (lines 770–780, `arXiv:2412.09077v1`): displays `dist_{L⁻¹}(x₀, Ω)²` in both
  bounds and writes the first bound for `L(x_k, λ_k)` without restricting to `k ≥ 1`, even though
  `x₀` is not initialized in Algorithm 2, `x` lives in `H` while `Ω ⊆ H'`, and
  `A₀ = 0` when `b₀ = 0`. Even when `H = H' = ℝ`, `A₀ = 0`, and `x₀ ∈ Ω`, both literal inequalities
  fail (`Papers.arxiv_2412_09077.counterexample_salm_dist_x0_vs_lam0`). Replacing `x₀` by `λ₀`
  (and `k ≥ 1`, together with `inf_x L(x, λ₀) ≠ ⊥` when `A₀ ≠ 0`) repairs both bounds.
-/

public section

noncomputable section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2412_09077

section SALMDefs

variable {H H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℝ H']

/-- Extrapolated dual iterate `λ̃_{k+1} = (b_k / (b_k + 1)) • λ_k + (1 / (b_k + 1)) • z_k` in
Algorithm 2. -/
def salmLamTilde (b : ℕ → ℝ) (lam z : ℕ → H') (k : ℕ) : H' :=
  (b k / (b k + 1)) • lam k + (1 / (b k + 1)) • z k

/-- Definitional formula for `Papers.arxiv_2412_09077.salmLamTilde`. -/
theorem salmLamTilde_def (b : ℕ → ℝ) (lam z : ℕ → H') (k : ℕ) :
    salmLamTilde b lam z k = (b k / (b k + 1)) • lam k + (1 / (b k + 1)) • z k := (rfl)

/-- Sequence predicate for Algorithm 2 (Symplectic Augmented Lagrangian Method):
`λ_0 = z_0 = lam₀`, and for every `k : ℕ`, `(x_{k+1}, u_{k+1})` minimizes
`φ(x, u) - ⟨λ̃_{k+1}, u⟩ + (c_k / (2 (b_k + 1))) ‖u‖_L²`,
`λ_{k+1} = λ̃_{k+1} - (c_k / (b_k + 1)) L u_{k+1}`, and `z_{k+1} = z_k - a_k L u_{k+1}`. -/
def IsSALMSeq (L : H' →L[ℝ] H') (φ : H × H' → EReal) (a b c : ℕ → ℝ) (lam₀ : H')
    (x : ℕ → H) (u lam z : ℕ → H') : Prop :=
  lam 0 = lam₀ ∧ z 0 = lam₀ ∧
    ∀ k : ℕ,
      let lamTilde := salmLamTilde b lam z k
      IsMinOn (salmSubproblemObj L φ (c k / (b k + 1)) lamTilde) Set.univ
          (x (k + 1), u (k + 1)) ∧
        lam (k + 1) = lamTilde - (c k / (b k + 1)) • L (u (k + 1)) ∧
        z (k + 1) = z k - a k • L (u (k + 1))

/-- Definitional formula for `Papers.arxiv_2412_09077.IsSALMSeq`. -/
theorem isSALMSeq_def (L : H' →L[ℝ] H') (φ : H × H' → EReal) (a b c : ℕ → ℝ) (lam₀ : H')
    (x : ℕ → H) (u lam z : ℕ → H') :
    IsSALMSeq L φ a b c lam₀ x u lam z ↔
      lam 0 = lam₀ ∧ z 0 = lam₀ ∧
        ∀ k : ℕ,
          let lamTilde := salmLamTilde b lam z k
          IsMinOn (salmSubproblemObj L φ (c k / (b k + 1)) lamTilde) Set.univ
              (x (k + 1), u (k + 1)) ∧
            lam (k + 1) = lamTilde - (c k / (b k + 1)) • L (u (k + 1)) ∧
            z (k + 1) = z k - a k • L (u (k + 1)) := (Iff.rfl)

@[simp, grind =]
theorem isSALMSeq_iff {L : H' →L[ℝ] H'} {φ : H × H' → EReal} {a b c : ℕ → ℝ} {lam₀ : H'}
    {x : ℕ → H} {u lam z : ℕ → H'} :
    IsSALMSeq L φ a b c lam₀ x u lam z ↔
      lam 0 = lam₀ ∧ z 0 = lam₀ ∧
        ∀ k : ℕ,
          let lamTilde := salmLamTilde b lam z k
          IsMinOn (salmSubproblemObj L φ (c k / (b k + 1)) lamTilde) Set.univ
              (x (k + 1), u (k + 1)) ∧
            lam (k + 1) = lamTilde - (c k / (b k + 1)) • L (u (k + 1)) ∧
            z (k + 1) = z k - a k • L (u (k + 1)) := (Iff.rfl)

/-- Saddle-point predicate for the perturbation Lagrangian:
`L(x*, λ) ≤ L(x*, λ*) ≤ L(x, λ*)` for all `x : H` and `λ : H'`. -/
def IsLagrangianSaddlePoint (φ : H × H' → EReal) (xStar : H) (lamStar : H') : Prop :=
  ∀ (x : H) (lam : H'),
    salmLagrangian φ xStar lam ≤ salmLagrangian φ xStar lamStar ∧
      salmLagrangian φ xStar lamStar ≤ salmLagrangian φ x lamStar

/-- Definitional formula for `Papers.arxiv_2412_09077.IsLagrangianSaddlePoint`. -/
theorem isLagrangianSaddlePoint_def (φ : H × H' → EReal) (xStar : H) (lamStar : H') :
    IsLagrangianSaddlePoint φ xStar lamStar ↔
      ∀ (x : H) (lam : H'),
        salmLagrangian φ xStar lam ≤ salmLagrangian φ xStar lamStar ∧
          salmLagrangian φ xStar lamStar ≤ salmLagrangian φ x lamStar := (Iff.rfl)

@[simp, grind =]
theorem isLagrangianSaddlePoint_iff {φ : H × H' → EReal} {xStar : H} {lamStar : H'} :
    IsLagrangianSaddlePoint φ xStar lamStar ↔
      ∀ (x : H) (lam : H'),
        salmLagrangian φ xStar lam ≤ salmLagrangian φ xStar lamStar ∧
          salmLagrangian φ xStar lamStar ≤ salmLagrangian φ x lamStar := (Iff.rfl)

end SALMDefs

section SALMAlgorithm

variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H']

/-- Subdifferential inclusion `(0, λ_{k+1}) ∈ ∂φ(x_{k+1}, u_{k+1})` at every step `k` of
Algorithm 2. -/
theorem salm_mem_subdifferential_succ {L : H' →L[ℝ] H'} {φ : H × H' → EReal} {a b c : ℕ → ℝ}
    {lam₀ : H'} {x : ℕ → H} {u lam z : ℕ → H'}
    (hL : L.IsPositive) (hφ : IsClosedProperConvexProd φ)
    (hsalm : IsSALMSeq L φ a b c lam₀ x u lam z) (k : ℕ) :
    ((0 : H), lam (k + 1)) ∈
      TauCeti.subdifferential (prodInnerₗ H H') φ (x (k + 1), u (k + 1)) := by
  obtain ⟨hmin, hlam, _⟩ := hsalm.2.2 k
  rw [hlam]
  exact mem_subdifferential_of_isMinOn_salmSubproblemObj hL hφ.isProper hφ.convex_epigraph hmin

/-- **Section 4 Lemma (`Manuscript.tex` lines 755–768):** at every iterate `k + 1` of Algorithm 2
for `φ ∈ Γ₀(H × H')`,
`inf_x L(x, λ_{k+1}) = L(x_{k+1}, λ_{k+1}) = φ(x_{k+1}, u_{k+1}) - ⟨λ_{k+1}, u_{k+1}⟩`,
and the common value is finite. -/
theorem salm_lagrangian_eq_of_isSALMSeq {L : H' →L[ℝ] H'} {φ : H × H' → EReal} {a b c : ℕ → ℝ}
    {lam₀ : H'} {x : ℕ → H} {u lam z : ℕ → H'}
    (hL : L.IsPositive) (hφ : IsClosedProperConvexProd φ)
    (hsalm : IsSALMSeq L φ a b c lam₀ x u lam z) (k : ℕ) :
    (⨅ x' : H, salmLagrangian φ x' (lam (k + 1))) =
        salmLagrangian φ (x (k + 1)) (lam (k + 1)) ∧
      salmLagrangian φ (x (k + 1)) (lam (k + 1)) =
        φ (x (k + 1), u (k + 1)) - (⟪lam (k + 1), u (k + 1)⟫_ℝ : EReal) ∧
      salmLagrangian φ (x (k + 1)) (lam (k + 1)) ≠ ⊥ ∧
      salmLagrangian φ (x (k + 1)) (lam (k + 1)) ≠ ⊤ := by
  have hsub := salm_mem_subdifferential_succ hL hφ hsalm k
  have hne_bot : φ (x (k + 1), u (k + 1)) ≠ ⊥ := TauCeti.ne_bot_of_mem_subdifferential _ hsub
  have hne_top : φ (x (k + 1), u (k + 1)) ≠ ⊤ := TauCeti.ne_top_of_mem_subdifferential _ hsub
  have hineq (x' : H) (u' : H') :
      φ (x (k + 1), u (k + 1)) - (⟪lam (k + 1), u (k + 1)⟫_ℝ : EReal) ≤
        φ (x', u') - (⟪lam (k + 1), u'⟫_ℝ : EReal) := by
    have h1 := TauCeti.add_le_of_mem_subdifferential (prodInnerₗ H H') hsub (x', u')
    simp only [prodInnerₗ_apply_apply, Prod.fst_sub, Prod.snd_sub, inner_zero_right, zero_add,
      inner_sub_left, EReal.coe_sub] at h1
    rw [real_inner_comm (lam (k + 1)) u', real_inner_comm (lam (k + 1)) (u (k + 1))] at h1
    rw [EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _)),
      EReal.sub_coe_add_eq_add_sub,
      EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))]
    have h1' := add_le_add h1 (le_refl (⟪lam (k + 1), u (k + 1)⟫_ℝ : EReal))
    rwa [add_assoc, ← EReal.coe_sub, ← EReal.coe_add, sub_add_cancel] at h1'
  have hL_eq : salmLagrangian φ (x (k + 1)) (lam (k + 1)) =
      φ (x (k + 1), u (k + 1)) - (⟪lam (k + 1), u (k + 1)⟫_ℝ : EReal) :=
    le_antisymm (salmLagrangian_le φ (x (k + 1)) (lam (k + 1)) (u (k + 1)))
      ((le_iInf (hineq (x (k + 1)))).trans_eq (salmLagrangian_def _ _ _).symm)
  have hinf_eq : (⨅ x' : H, salmLagrangian φ x' (lam (k + 1))) =
      salmLagrangian φ (x (k + 1)) (lam (k + 1)) := by
    refine le_antisymm (iInf_le (fun x' ↦ salmLagrangian φ x' (lam (k + 1))) (x (k + 1))) ?_
    rw [hL_eq]
    exact le_iInf fun x' ↦ (le_iInf (hineq x')).trans_eq (salmLagrangian_def _ _ _).symm
  have hfin_bot :
      φ (x (k + 1), u (k + 1)) - (⟪lam (k + 1), u (k + 1)⟫_ℝ : EReal) ≠ ⊥ := by
    rw [← EReal.coe_toReal hne_top hne_bot, ← EReal.coe_sub]
    exact EReal.coe_ne_bot _
  have hfin_top :
      φ (x (k + 1), u (k + 1)) - (⟪lam (k + 1), u (k + 1)⟫_ℝ : EReal) ≠ ⊤ := by
    rw [← EReal.coe_toReal hne_top hne_bot, ← EReal.coe_sub]
    exact EReal.coe_ne_top _
  exact ⟨hinf_eq, hL_eq, hL_eq ▸ hfin_bot, hL_eq ▸ hfin_top⟩

/-- Executing step 0 of Algorithm 2 automatically places `salmDualObj φ` in
$\Gamma_0(\mathcal{H}')$. -/
theorem isClosedProperConvex_salmDualObj_of_isSALMSeq {L : H' →L[ℝ] H'} {φ : H × H' → EReal}
    {a b c : ℕ → ℝ} {lam₀ : H'} {x : ℕ → H} {u lam z : ℕ → H'}
    (hL : L.IsPositive) (hφ : IsClosedProperConvexProd φ)
    (hsalm : IsSALMSeq L φ a b c lam₀ x u lam z) :
    IsClosedProperConvex (salmDualObj φ) :=
  isClosedProperConvex_salmDualObj_of_exists_ne_top hφ.isProper
    ⟨lam 1, (mem_subdifferential_salmDualObj_of_mem_subdifferential_prod
      (salm_mem_subdifferential_succ hL hφ hsalm 0)).2⟩

section CompleteDual

variable [CompleteSpace H']

/-- **Dual SPPA equivalence of Algorithm 2:** when `L` is positive definite, `φ ∈ Γ₀(H × H')`,
`0 ≤ b k`, and `0 < c k`, the dual iterates `(λ_k, z_k)` and perturbations `u_{k+1}` of Algorithm 2
coincide at every step with SPPA applied to `salmDualObj φ` with inverse operator `L⁻¹`. -/
theorem salm_eq_sppa {L : H' →L[ℝ] H'} {φ : H × H' → EReal} {a b c : ℕ → ℝ} {lam₀ : H'}
    {x : ℕ → H} {u lam z : ℕ → H'}
    (hL : IsPosDefOp L) (hφ : IsClosedProperConvexProd φ)
    (hb : ∀ k, 0 ≤ b k) (hc : ∀ k, 0 < c k)
    (hsalm : IsSALMSeq L φ a b c lam₀ x u lam z) (k : ℕ) :
    lam k = sppaX (posDefInv L hL) (salmDualObj φ) a b c lam₀ k ∧
      z k = sppaZ (posDefInv L hL) (salmDualObj φ) a b c lam₀ k ∧
      u (k + 1) = sppaSubgrad (posDefInv L hL) (salmDualObj φ) a b c lam₀ k := by
  have hstep : ∀ n : ℕ,
      lam n = sppaX (posDefInv L hL) (salmDualObj φ) a b c lam₀ n ∧
        z n = sppaZ (posDefInv L hL) (salmDualObj φ) a b c lam₀ n := by
    intro n
    induction n with
    | zero =>
      rw [sppaX_zero, sppaZ_zero]
      exact ⟨hsalm.1, hsalm.2.1⟩
    | succ n ih =>
      obtain ⟨ih_lam, ih_z⟩ := ih
      obtain ⟨hmin, hlam_eq, hz_eq⟩ := hsalm.2.2 n
      have hτ : 0 < c n / (b n + 1) := div_pos (hc n) (by linarith [hb n])
      have hlamTilde : salmLamTilde b lam z n =
          sppaXtilde (posDefInv L hL) (salmDualObj φ) a b c lam₀ n := by
        rw [salmLamTilde_def, sppaXtilde_def, ih_lam, ih_z, add_comm]
      have hprox := (eq_precondProx_salmDualObj_of_isMinOn_salmSubproblemObj hL hφ.isProper
        hφ.convex_epigraph hτ hmin).2.1
      have hlam_next : lam (n + 1) =
          sppaX (posDefInv L hL) (salmDualObj φ) a b c lam₀ (n + 1) := by
        rw [hlam_eq, hprox, hlamTilde, sppaX_succ]
      have hu_eq : u (n + 1) =
          sppaSubgrad (posDefInv L hL) (salmDualObj φ) a b c lam₀ n := by
        have hb1 : b n + 1 ≠ 0 := by linarith [hb n]
        have hc0 : c n ≠ 0 := (hc n).ne'
        rw [sppaSubgrad_def, ← hlamTilde, ← hlam_next, hlam_eq, sub_sub_cancel,
          ContinuousLinearMap.map_smul, posDefInv_apply, smul_smul]
        rw [show ((b n + 1) / c n) * (c n / (b n + 1)) = 1 by field_simp [hb1, hc0], one_smul]
      have hz_next : z (n + 1) =
          sppaZ (posDefInv L hL) (salmDualObj φ) a b c lam₀ (n + 1) := by
        have hsppa_z := sppaZ_succ_sub_eq (isPosDefOp_posDefInv hL) (salmDualObj φ) a b c lam₀ n
        rw [posDefInv_posDefInv, ← hu_eq] at hsppa_z
        rw [hz_eq, ih_z, sub_eq_add_neg, ← neg_smul, ← hsppa_z, add_sub_cancel]
      exact ⟨hlam_next, hz_next⟩
  obtain ⟨h_lam, h_z⟩ := hstep k
  obtain ⟨h_lam_succ, _⟩ := hstep (k + 1)
  obtain ⟨_, hlam_eq, _⟩ := hsalm.2.2 k
  have hlamTilde : salmLamTilde b lam z k =
      sppaXtilde (posDefInv L hL) (salmDualObj φ) a b c lam₀ k := by
    rw [salmLamTilde_def, sppaXtilde_def, h_lam, h_z, add_comm]
  have hu_eq : u (k + 1) = sppaSubgrad (posDefInv L hL) (salmDualObj φ) a b c lam₀ k := by
    have hb1 : b k + 1 ≠ 0 := by linarith [hb k]
    have hc0 : c k ≠ 0 := (hc k).ne'
    rw [sppaSubgrad_def, ← hlamTilde, ← h_lam_succ, hlam_eq, sub_sub_cancel,
      ContinuousLinearMap.map_smul, posDefInv_apply, smul_smul]
    rw [show ((b k + 1) / c k) * (c k / (b k + 1)) = 1 by field_simp [hb1, hc0], one_smul]
  exact ⟨h_lam, h_z, hu_eq⟩

end CompleteDual

/-! ### Saddle Points and Repaired Section 4 Corollary -/

/-- A Lagrangian saddle point `(x*, λ*)` minimizes `salmDualObj φ`, attains a finite saddle value
whenever `φ` is proper and `salmDualObj φ` is not identically `⊤`, and satisfies
`minValue (salmDualObj φ) = -(salmLagrangian φ xStar lamStar).toReal`. -/
theorem mem_minimizerSet_salmDualObj_of_isLagrangianSaddlePoint {φ : H × H' → EReal}
    (hφ : TauCeti.IsProper φ) (hne : ∃ lam : H', salmDualObj φ lam ≠ ⊤)
    {xStar : H} {lamStar : H'} (hsaddle : IsLagrangianSaddlePoint φ xStar lamStar) :
    lamStar ∈ minimizerSet (salmDualObj φ) ∧
      salmLagrangian φ xStar lamStar ≠ ⊥ ∧
      salmLagrangian φ xStar lamStar ≠ ⊤ ∧
      minValue (salmDualObj φ) = -(salmLagrangian φ xStar lamStar).toReal := by
  have hinf_eq : (⨅ x : H, salmLagrangian φ x lamStar) = salmLagrangian φ xStar lamStar :=
    le_antisymm (iInf_le (fun x ↦ salmLagrangian φ x lamStar) xStar)
      (le_iInf fun x ↦ (hsaddle x lamStar).2)
  have hmin : lamStar ∈ minimizerSet (salmDualObj φ) := by
    rw [mem_minimizerSet_iff]
    intro lam
    rw [salmDualObj_eq_neg_iInf_salmLagrangian, salmDualObj_eq_neg_iInf_salmLagrangian,
      EReal.neg_le_neg_iff, hinf_eq]
    exact (iInf_le (fun x ↦ salmLagrangian φ x lam) xStar).trans (hsaddle xStar lam).1
  obtain ⟨lam₁, hlam₁⟩ := hne
  have hdual_fin : salmLagrangian φ xStar lam₁ ≠ ⊥ := by
    rw [salmDualObj_eq_neg_iInf_salmLagrangian, ne_eq, EReal.neg_eq_top_iff] at hlam₁
    intro hbot
    apply hlam₁
    exact le_bot_iff.1 (hbot ▸ iInf_le (fun x ↦ salmLagrangian φ x lam₁) xStar)
  have hne_bot : salmLagrangian φ xStar lamStar ≠ ⊥ := by
    intro hbot
    have hle := (hsaddle xStar lam₁).1
    rw [hbot, le_bot_iff] at hle
    exact hdual_fin hle
  obtain ⟨⟨x₀, u₀⟩, hx₀⟩ := hφ.exists_ne_top
  have hne_top : salmLagrangian φ xStar lamStar ≠ ⊤ := by
    have hle1 := (hsaddle x₀ lamStar).2
    have hle2 := salmLagrangian_le φ x₀ lamStar u₀
    have hfin : φ (x₀, u₀) - (⟪lamStar, u₀⟫_ℝ : EReal) ≠ ⊤ := by
      rw [← EReal.coe_toReal hx₀ (hφ.ne_bot _), ← EReal.coe_sub]
      exact EReal.coe_ne_top _
    exact ne_top_of_le_ne_top hfin (hle1.trans hle2)
  have hmin_val : minValue (salmDualObj φ) = -(salmLagrangian φ xStar lamStar).toReal := by
    rw [← minimizer_toReal_eq_minValue hmin, salmDualObj_eq_neg_iInf_salmLagrangian, hinf_eq,
      EReal.toReal_neg_eq]
  exact ⟨hmin, hne_bot, hne_top, hmin_val⟩

section RepairedCorollary

variable [CompleteSpace H']

private lemma salm_gap_eq_dual_gap {L : H' →L[ℝ] H'} {φ : H × H' → EReal} {a b c : ℕ → ℝ}
    {lam₀ : H'} {x : ℕ → H} {u lam z : ℕ → H'}
    (hL : IsPosDefOp L) (hφ : IsClosedProperConvexProd φ)
    (hparam : IsSPPAParamSeq a b c)
    (hsalm : IsSALMSeq L φ a b c lam₀ x u lam z)
    {xStar : H} {lamStar : H'} (hsaddle : IsLagrangianSaddlePoint φ xStar lamStar)
    {k : ℕ} (hk : 1 ≤ k) :
    (salmLagrangian φ xStar lamStar).toReal - (salmLagrangian φ (x k) (lam k)).toReal =
      (salmDualObj φ (sppaX (posDefInv L hL) (salmDualObj φ) a b c lam₀ k)).toReal -
        minValue (salmDualObj φ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hdual := isClosedProperConvex_salmDualObj_of_isSALMSeq hL.isPositive hφ hsalm
  obtain ⟨_, _, _, hmin_val⟩ :=
    mem_minimizerSet_salmDualObj_of_isLagrangianSaddlePoint hφ.isProper
      hdual.isProper.exists_ne_top hsaddle
  have hsppa_lam := (salm_eq_sppa hL hφ hparam.b_nonneg hparam.c_pos hsalm (n + 1)).1
  have hlag := salm_lagrangian_eq_of_isSALMSeq hL.isPositive hφ hsalm n
  rw [← hsppa_lam, salmDualObj_eq_neg_iInf_salmLagrangian, hlag.1, EReal.toReal_neg_eq, hmin_val]
  ring

omit [CompleteSpace H'] in
private lemma salm_init_gap_eq_dual_gap {φ : H × H' → EReal}
    (hφ : TauCeti.IsProper φ) (hne : ∃ lam : H', salmDualObj φ lam ≠ ⊤)
    {xStar : H} {lamStar lam₀ : H'} (hsaddle : IsLagrangianSaddlePoint φ xStar lamStar) :
    (salmLagrangian φ xStar lamStar).toReal - (⨅ x' : H, salmLagrangian φ x' lam₀).toReal =
      (salmDualObj φ lam₀).toReal - minValue (salmDualObj φ) := by
  obtain ⟨_, _, _, hmin_val⟩ :=
    mem_minimizerSet_salmDualObj_of_isLagrangianSaddlePoint hφ hne hsaddle
  rw [salmDualObj_eq_neg_iInf_salmLagrangian, EReal.toReal_neg_eq, hmin_val]
  ring

/-- **Repaired Section 4 Corollary — Last-Iterate Rate (`Manuscript.tex` lines 770–776):**
under `IsSPPAParamSeq a b c`, `A k = a k * b k`, `0 ≤ A (k + 1) - A k ≤ a k`, `a k / 2 ≤ c k`,
`inf_x L(x, λ₀) ≠ ⊥`, and any saddle point `(x*, λ*)`, for all `k ≥ 1`,
`L(x*, λ*) - L(x_k, λ_k) ≤ (A₀ / A_k) (L(x*, λ*) - inf_x L(x, λ₀)) +`
`dist_{L⁻¹}(λ₀, Ω)² / (2 A_k)`, where `Ω = minimizerSet (salmDualObj φ)` is the solution set of
`(LD)`. -/
theorem salm_rate_bound {L : H' →L[ℝ] H'} {φ : H × H' → EReal} {a b c A : ℕ → ℝ}
    {lam₀ : H'} {x : ℕ → H} {u lam z : ℕ → H'} {xStar : H} {lamStar : H'}
    (hL : IsPosDefOp L) (hφ : IsClosedProperConvexProd φ)
    (hparam : IsSPPAParamSeq a b c) (hA : ∀ k, A k = a k * b k)
    (hA_mono : ∀ k, 0 ≤ A (k + 1) - A k) (hA_le : ∀ k, A (k + 1) - A k ≤ a k)
    (hc_ge : ∀ k, a k / 2 ≤ c k) (hsalm : IsSALMSeq L φ a b c lam₀ x u lam z)
    (hsaddle : IsLagrangianSaddlePoint φ xStar lamStar)
    (hlam₀ : (⨅ x' : H, salmLagrangian φ x' lam₀) ≠ ⊥) {k : ℕ} (hk : 1 ≤ k) :
    (salmLagrangian φ xStar lamStar).toReal - (salmLagrangian φ (x k) (lam k)).toReal ≤
      (A 0 / A k) *
          ((salmLagrangian φ xStar lamStar).toReal -
            (⨅ x' : H, salmLagrangian φ x' lam₀).toReal) +
        distL (posDefInv L hL) lam₀ (minimizerSet (salmDualObj φ)) ^ 2 / (2 * A k) := by
  have hdual := isClosedProperConvex_salmDualObj_of_isSALMSeq hL.isPositive hφ hsalm
  obtain ⟨hmin, _, _, _⟩ := mem_minimizerSet_salmDualObj_of_isLagrangianSaddlePoint
    hφ.isProper hdual.isProper.exists_ne_top hsaddle
  have hlam₀_top : salmDualObj φ lam₀ ≠ ⊤ := by
    rw [salmDualObj_eq_neg_iInf_salmLagrangian, ne_eq, EReal.neg_eq_top_iff]
    exact hlam₀
  have hrate := sppa_rate_bound (isPosDefOp_posDefInv hL) hdual ⟨lamStar, hmin⟩
    hparam hA hA_mono hA_le hc_ge hlam₀_top hk
  rw [← salm_gap_eq_dual_gap hL hφ hparam hsalm hsaddle hk,
    ← salm_init_gap_eq_dual_gap hφ.isProper hdual.isProper.exists_ne_top hsaddle] at hrate
  exact hrate

/-- **Repaired Section 4 Corollary — Norm-Squared Summability (`Manuscript.tex` lines 777–779):**
under the hypotheses of `Papers.arxiv_2412_09077.salm_rate_bound`,
`∑' k, (a_k c_k - a_k² / 2) ‖u_{k+1}‖_L² ≤ A₀ (L(x*, λ*) - inf_x L(x, λ₀)) +`
`(1 / 2) dist_{L⁻¹}(λ₀, Ω)²`. -/
theorem summable_and_tsum_salm_normL_sq_le {L : H' →L[ℝ] H'} {φ : H × H' → EReal}
    {a b c A : ℕ → ℝ} {lam₀ : H'} {x : ℕ → H} {u lam z : ℕ → H'} {xStar : H} {lamStar : H'}
    (hL : IsPosDefOp L) (hφ : IsClosedProperConvexProd φ)
    (hparam : IsSPPAParamSeq a b c) (hA : ∀ k, A k = a k * b k)
    (hA_mono : ∀ k, 0 ≤ A (k + 1) - A k) (hA_le : ∀ k, A (k + 1) - A k ≤ a k)
    (hc_ge : ∀ k, a k / 2 ≤ c k) (hsalm : IsSALMSeq L φ a b c lam₀ x u lam z)
    (hsaddle : IsLagrangianSaddlePoint φ xStar lamStar)
    (hlam₀ : (⨅ x' : H, salmLagrangian φ x' lam₀) ≠ ⊥) :
    Summable (fun k ↦ (a k * c k - a k ^ 2 / 2) * normL L (u (k + 1)) ^ 2) ∧
      (∑' k, (a k * c k - a k ^ 2 / 2) * normL L (u (k + 1)) ^ 2) ≤
        A 0 *
            ((salmLagrangian φ xStar lamStar).toReal -
              (⨅ x' : H, salmLagrangian φ x' lam₀).toReal) +
          (1 / 2 : ℝ) * distL (posDefInv L hL) lam₀ (minimizerSet (salmDualObj φ)) ^ 2 := by
  have hdual := isClosedProperConvex_salmDualObj_of_isSALMSeq hL.isPositive hφ hsalm
  obtain ⟨hmin, _, _, _⟩ := mem_minimizerSet_salmDualObj_of_isLagrangianSaddlePoint
    hφ.isProper hdual.isProper.exists_ne_top hsaddle
  have hlam₀_top : salmDualObj φ lam₀ ≠ ⊤ := by
    rw [salmDualObj_eq_neg_iInf_salmLagrangian, ne_eq, EReal.neg_eq_top_iff]
    exact hlam₀
  have hsum := summable_and_tsum_sppa_subgrad_normL_sq_le (isPosDefOp_posDefInv hL) hdual
    ⟨lamStar, hmin⟩ hparam hA hA_mono hA_le hc_ge hlam₀_top
  have hu_congr : (fun k ↦ (a k * c k - a k ^ 2 / 2) *
      normL (posDefInv (posDefInv L hL) (isPosDefOp_posDefInv hL))
        (sppaSubgrad (posDefInv L hL) (salmDualObj φ) a b c lam₀ k) ^ 2) =
      fun k ↦ (a k * c k - a k ^ 2 / 2) * normL L (u (k + 1)) ^ 2 := by
    ext k
    rw [posDefInv_posDefInv, ← (salm_eq_sppa hL hφ hparam.b_nonneg hparam.c_pos hsalm k).2.2]
  rw [hu_congr, ← salm_init_gap_eq_dual_gap hφ.isProper hdual.isProper.exists_ne_top hsaddle]
    at hsum
  exact hsum

private lemma salm_lyapunov_step_zero_and_terms {L : H' →L[ℝ] H'} {φ : H × H' → EReal}
    {a b c A : ℕ → ℝ} {lam₀ : H'} {x : ℕ → H} {u lam z : ℕ → H'}
    (hL : IsPosDefOp L) (hφ : IsClosedProperConvexProd φ)
    (hparam : IsSPPAParamSeq a b c) (hA : ∀ k, A k = a k * b k)
    (hA_mono : ∀ k, 0 ≤ A (k + 1) - A k) (hA_le : ∀ k, A (k + 1) - A k ≤ a k)
    (hsalm : IsSALMSeq L φ a b c lam₀ x u lam z)
    {lamStar : H'} (hlamStar : lamStar ∈ minimizerSet (salmDualObj φ)) (hA0 : A 0 = 0) :
    (a 0 * c 0 - a 0 ^ 2 / 2) * normL L (u 1) ^ 2 +
        discreteLyapunov (posDefInv L hL) (salmDualObj φ) A
          (sppaX (posDefInv L hL) (salmDualObj φ) a b c lam₀)
          (sppaZ (posDefInv L hL) (salmDualObj φ) a b c lam₀) lamStar 1 ≤
      (1 / 2 : ℝ) * normL (posDefInv L hL) (lam₀ - lamStar) ^ 2 := by
  set M := posDefInv L hL
  have hM : IsPosDefOp M := isPosDefOp_posDefInv hL
  set g := salmDualObj φ
  have hdual := isClosedProperConvex_salmDualObj_of_isSALMSeq hL.isPositive hφ hsalm
  set lx := sppaX M g a b c lam₀
  set lz := sppaZ M g a b c lam₀
  set subg0 := sppaSubgrad M g a b c lam₀ 0
  have hsub0 : subg0 ∈ TauCeti.subdifferential (innerₗ H') g (lx 1) :=
    sppaSubgrad_mem_subdifferential hM hdual lam₀ (hparam.b_nonneg 0) (hparam.c_pos 0)
  have hgap1 : (g (lx 1)).toReal - (g lamStar).toReal ≤ ⟪subg0, lx 1 - lamStar⟫_ℝ :=
    toReal_sub_toReal_le_inner_of_mem_subdifferential hsub0
      (minimizer_apply_ne_top hdual.isProper hlamStar)
  have hA1_nn : 0 ≤ A 1 := by linarith [hA_mono 0]
  have hA1_le : A 1 ≤ a 0 := by linarith [hA_le 0]
  have hgap_nn : 0 ≤ (g (lx 1)).toReal - (g lamStar).toReal := by
    rw [minimizer_toReal_eq_minValue hlamStar]
    exact sub_minValue_nonneg hdual.isProper ⟨lamStar, hlamStar⟩
      (apply_sppaX_succ_ne_top hM hdual lam₀ (hparam.b_nonneg 0) (hparam.c_pos 0))
  have h1 : A 1 * ((g (lx 1)).toReal - (g lamStar).toReal) ≤
      a 0 * ⟪subg0, lx 1 - lamStar⟫_ℝ := by
    have ha0 : 0 ≤ ⟪subg0, lx 1 - lamStar⟫_ℝ := hgap_nn.trans hgap1
    calc A 1 * ((g (lx 1)).toReal - (g lamStar).toReal)
        ≤ A 1 * ⟪subg0, lx 1 - lamStar⟫_ℝ := mul_le_mul_of_nonneg_left hgap1 hA1_nn
      _ ≤ a 0 * ⟪subg0, lx 1 - lamStar⟫_ℝ := mul_le_mul_of_nonneg_right hA1_le ha0
  have hquad := half_normL_sub_sq_sub_eq_add hM.isPositive (lz 1) (lz 0) lamStar
  have hz_step : lz 1 - lz 0 = -(a 0) • posDefInv M hM subg0 :=
    sppaZ_succ_sub_eq hM g a b c lam₀ 0
  have hnorm_step : (1 / 2 : ℝ) * normL M (lz 1 - lz 0) ^ 2 =
      (a 0 ^ 2 / 2) * normL (posDefInv M hM) subg0 ^ 2 := by
    rw [hz_step, normL_smul, abs_neg, abs_of_nonneg (hparam.a_nonneg 0), mul_pow,
      normL_posDefInv_apply hM]
    ring
  have hinner_step : innerL M (lz 1 - lz 0) (lz 0 - lamStar) =
      -a 0 * ⟪subg0, lz 0 - lamStar⟫_ℝ := by
    rw [hz_step, innerL_smul_left, innerL_posDefInv_left]
  have hlz0 : lz 0 = b 0 • (lx 1 - lx 0) + c 0 • posDefInv M hM subg0 + lx 1 :=
    sppaZ_eq hM g a b c lam₀ (hparam.b_nonneg 0) (hparam.c_pos 0)
  have hb0_z : a 0 * b 0 = 0 := by rw [← hA 0, hA0]
  have hinner_lz0 : ⟪subg0, lz 0 - lamStar⟫_ℝ =
      b 0 * ⟪subg0, lx 1 - lx 0⟫_ℝ + c 0 * normL (posDefInv M hM) subg0 ^ 2 +
        ⟪subg0, lx 1 - lamStar⟫_ℝ := by
    have hsub_eq : lz 0 - lamStar =
        b 0 • (lx 1 - lx 0) + c 0 • posDefInv M hM subg0 + (lx 1 - lamStar) := by
      rw [hlz0]; abel
    have hgg : ⟪subg0, posDefInv M hM subg0⟫_ℝ = normL (posDefInv M hM) subg0 ^ 2 := by
      rw [real_inner_comm, normL_sq (isPosDefOp_posDefInv hM).isPositive subg0]
    rw [hsub_eq, inner_add_right, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, hgg]
  have h_ab : -a 0 * ⟪subg0, lz 0 - lamStar⟫_ℝ =
      -(a 0 * c 0) * normL (posDefInv M hM) subg0 ^ 2 - a 0 * ⟪subg0, lx 1 - lamStar⟫_ℝ := by
    rw [hinner_lz0]; linear_combination -⟪subg0, lx 1 - lx 0⟫_ℝ * hb0_z
  have hu1 : subg0 = u 1 := (salm_eq_sppa hL hφ hparam.b_nonneg hparam.c_pos hsalm 0).2.2.symm
  have hM_inv : posDefInv M hM = L := posDefInv_posDefInv L hL
  have hlz0_eq : lz 0 = lam₀ := sppaZ_zero M g a b c lam₀
  rw [discreteLyapunov_def]; rw [hlz0_eq] at hquad hinner_step h_ab hnorm_step
  rw [← hM_inv, ← hu1]; linarith [h1, hquad, hnorm_step, hinner_step, h_ab]

/-- **Repaired Section 4 Corollary when `A₀ = 0` (`b₀ = 0`):** no finiteness condition on
`inf_x L(x, λ₀)` is required, and for all `k ≥ 1`,
`L(x*, λ*) - L(x_k, λ_k) ≤ dist_{L⁻¹}(λ₀, Ω)² / (2 A_k)`. -/
theorem salm_rate_bound_of_A_zero {L : H' →L[ℝ] H'} {φ : H × H' → EReal} {a b c A : ℕ → ℝ}
    {lam₀ : H'} {x : ℕ → H} {u lam z : ℕ → H'} {xStar : H} {lamStar : H'}
    (hL : IsPosDefOp L) (hφ : IsClosedProperConvexProd φ)
    (hparam : IsSPPAParamSeq a b c) (hA : ∀ k, A k = a k * b k)
    (hA_mono : ∀ k, 0 ≤ A (k + 1) - A k) (hA_le : ∀ k, A (k + 1) - A k ≤ a k)
    (hc_ge : ∀ k, a k / 2 ≤ c k) (hsalm : IsSALMSeq L φ a b c lam₀ x u lam z)
    (hsaddle : IsLagrangianSaddlePoint φ xStar lamStar) (hA0 : A 0 = 0)
    {k : ℕ} (hk : 1 ≤ k) :
    (salmLagrangian φ xStar lamStar).toReal - (salmLagrangian φ (x k) (lam k)).toReal ≤
      distL (posDefInv L hL) lam₀ (minimizerSet (salmDualObj φ)) ^ 2 / (2 * A k) := by
  set M := posDefInv L hL
  have hM : IsPosDefOp M := isPosDefOp_posDefInv hL
  have hdual := isClosedProperConvex_salmDualObj_of_isSALMSeq hL.isPositive hφ hsalm
  obtain ⟨hmin, _, _, _⟩ := mem_minimizerSet_salmDualObj_of_isLagrangianSaddlePoint
    hφ.isProper hdual.isProper.exists_ne_top hsaddle
  have hAk_pos : 0 < A k := by rw [hA k]; exact hparam.mul_ab_pos_of_pos hk
  have hfor : ∀ lamS ∈ minimizerSet (salmDualObj φ),
      (salmLagrangian φ xStar lamStar).toReal - (salmLagrangian φ (x k) (lam k)).toReal ≤
        (2 * A k)⁻¹ * normL M (lam₀ - lamS) ^ 2 := fun lamS hlamS ↦ by
    have hE_step : ∀ m : ℕ, 1 ≤ m →
        discreteLyapunov M (salmDualObj φ) A
            (sppaX M (salmDualObj φ) a b c lam₀) (sppaZ M (salmDualObj φ) a b c lam₀)
            lamS (m + 1) ≤
          discreteLyapunov M (salmDualObj φ) A
            (sppaX M (salmDualObj φ) a b c lam₀) (sppaZ M (salmDualObj φ) a b c lam₀)
            lamS m := fun m hm ↦ by
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
      have hfin : salmDualObj φ (sppaX M (salmDualObj φ) a b c lam₀ (n + 1)) ≠ ⊤ :=
        apply_sppaX_succ_ne_top hM hdual lam₀ (hparam.b_nonneg n) (hparam.c_pos n)
      have hstep := discreteLyapunov_succ_sub_le hM hdual lam₀ hlamS (hparam.a_nonneg (n + 1))
        (hparam.b_nonneg (n + 1)) (hparam.c_pos (n + 1)) (hA (n + 1)) (hA_mono (n + 1)) hfin
      have hmem := sppaSubgrad_mem_subdifferential (a := a) hM hdual lam₀
        (hparam.b_nonneg (n + 1)) (hparam.c_pos (n + 1))
      have hsub := toReal_sub_toReal_le_inner_of_mem_subdifferential hmem
        (minimizer_apply_ne_top hdual.isProper hlamS)
      have hgap := sub_minValue_nonneg hdual.isProper ⟨lamS, hlamS⟩
        (apply_sppaX_succ_ne_top (a := a) hM hdual lam₀
          (hparam.b_nonneg (n + 1)) (hparam.c_pos (n + 1)))
      rw [minimizer_toReal_eq_minValue hlamS] at hsub
      have hc1 : (-a (n + 1) * c (n + 1) + a (n + 1) ^ 2 / 2) *
          normL (posDefInv M hM)
            (sppaSubgrad M (salmDualObj φ) a b c lam₀ (n + 1)) ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (by linarith [mul_le_mul_of_nonneg_left (hc_ge (n + 1)) (hparam.a_nonneg (n + 1))])
          (sq_nonneg _)
      have hc2 : (A (n + 2) - A (n + 1) - a (n + 1)) *
          ⟪sppaSubgrad M (salmDualObj φ) a b c lam₀ (n + 1),
            sppaX M (salmDualObj φ) a b c lam₀ (n + 2) - lamS⟫_ℝ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hA_le (n + 1))) (hgap.trans hsub)
      linarith
    have hEk_le_E1 :
        discreteLyapunov M (salmDualObj φ) A
            (sppaX M (salmDualObj φ) a b c lam₀) (sppaZ M (salmDualObj φ) a b c lam₀) lamS k ≤
          discreteLyapunov M (salmDualObj φ) A
            (sppaX M (salmDualObj φ) a b c lam₀) (sppaZ M (salmDualObj φ) a b c lam₀) lamS 1 := by
      clear hAk_pos
      induction k with
      | zero => omega
      | succ m ih =>
        rcases eq_or_lt_of_le hk with heq | hgt
        · cases heq; exact le_rfl
        · have hm : 1 ≤ m := by omega
          exact (hE_step m hm).trans (ih hm)
    have h0 := salm_lyapunov_step_zero_and_terms hL hφ hparam hA hA_mono hA_le hsalm
      hlamS hA0
    have hterm0_nn : 0 ≤ (a 0 * c 0 - a 0 ^ 2 / 2) * normL L (u 1) ^ 2 := by
      have hc0 := mul_le_mul_of_nonneg_left (hc_ge 0) (hparam.a_nonneg 0)
      exact mul_nonneg (by linarith) (sq_nonneg _)
    have hEk_le :
        discreteLyapunov M (salmDualObj φ) A
            (sppaX M (salmDualObj φ) a b c lam₀) (sppaZ M (salmDualObj φ) a b c lam₀) lamS k ≤
          (1 / 2 : ℝ) * normL M (lam₀ - lamS) ^ 2 := by
      linarith [hEk_le_E1, h0, hterm0_nn]
    rw [discreteLyapunov_def, minimizer_toReal_eq_minValue hlamS] at hEk_le
    have hz_nn : 0 ≤ (1 / 2 : ℝ) *
        normL M (sppaZ M (salmDualObj φ) a b c lam₀ k - lamS) ^ 2 := by positivity
    have hAk_gap : A k * ((salmDualObj φ (sppaX M (salmDualObj φ) a b c lam₀ k)).toReal -
          minValue (salmDualObj φ)) ≤ (1 / 2 : ℝ) * normL M (lam₀ - lamS) ^ 2 := by
      linarith
    rw [salm_gap_eq_dual_gap hL hφ hparam hsalm hsaddle hk]
    calc (salmDualObj φ (sppaX M (salmDualObj φ) a b c lam₀ k)).toReal - minValue (salmDualObj φ)
        = (A k * ((salmDualObj φ (sppaX M (salmDualObj φ) a b c lam₀ k)).toReal -
            minValue (salmDualObj φ))) / A k := by field_simp [hAk_pos.ne']
      _ ≤ ((1 / 2 : ℝ) * normL M (lam₀ - lamS) ^ 2) / A k :=
          div_le_div_of_nonneg_right hAk_gap hAk_pos.le
      _ = (2 * A k)⁻¹ * normL M (lam₀ - lamS) ^ 2 := by field_simp [hAk_pos.ne']
  exact (le_add_mul_distL_sq_of_forall ⟨lamStar, hmin⟩ (inv_nonneg.2 (by linarith [hAk_pos]))
    (fun lamS hlamS ↦ (hfor lamS hlamS).trans_eq (zero_add _).symm)).trans_eq
      (by rw [zero_add, inv_mul_eq_div])

/-- **Repaired Section 4 Corollary — Norm-Squared Summability when `A₀ = 0` (`b₀ = 0`):**
no finiteness condition on `inf_x L(x, λ₀)` is required, and
`∑' k, (a_k c_k - a_k² / 2) ‖u_{k+1}‖_L² ≤ (1 / 2) dist_{L⁻¹}(λ₀, Ω)²`. -/
theorem summable_and_tsum_salm_normL_sq_le_of_A_zero {L : H' →L[ℝ] H'} {φ : H × H' → EReal}
    {a b c A : ℕ → ℝ} {lam₀ : H'} {x : ℕ → H} {u lam z : ℕ → H'} {xStar : H} {lamStar : H'}
    (hL : IsPosDefOp L) (hφ : IsClosedProperConvexProd φ)
    (hparam : IsSPPAParamSeq a b c) (hA : ∀ k, A k = a k * b k)
    (hA_mono : ∀ k, 0 ≤ A (k + 1) - A k) (hA_le : ∀ k, A (k + 1) - A k ≤ a k)
    (hc_ge : ∀ k, a k / 2 ≤ c k) (hsalm : IsSALMSeq L φ a b c lam₀ x u lam z)
    (hsaddle : IsLagrangianSaddlePoint φ xStar lamStar) (hA0 : A 0 = 0) :
    Summable (fun k ↦ (a k * c k - a k ^ 2 / 2) * normL L (u (k + 1)) ^ 2) ∧
      (∑' k, (a k * c k - a k ^ 2 / 2) * normL L (u (k + 1)) ^ 2) ≤
        (1 / 2 : ℝ) * distL (posDefInv L hL) lam₀ (minimizerSet (salmDualObj φ)) ^ 2 := by
  set M := posDefInv L hL
  have hM : IsPosDefOp M := isPosDefOp_posDefInv hL
  have hdual := isClosedProperConvex_salmDualObj_of_isSALMSeq hL.isPositive hφ hsalm
  obtain ⟨hmin, _, _, _⟩ := mem_minimizerSet_salmDualObj_of_isLagrangianSaddlePoint
    hφ.isProper hdual.isProper.exists_ne_top hsaddle
  have hfor : ∀ lamS ∈ minimizerSet (salmDualObj φ),
      Summable (fun k ↦ (a k * c k - a k ^ 2 / 2) * normL L (u (k + 1)) ^ 2) ∧
        (∑' k, (a k * c k - a k ^ 2 / 2) * normL L (u (k + 1)) ^ 2) ≤
          (1 / 2 : ℝ) * normL M (lam₀ - lamS) ^ 2 := fun lamS hlamS ↦ by
    set E := discreteLyapunov M (salmDualObj φ) A
      (sppaX M (salmDualObj φ) a b c lam₀) (sppaZ M (salmDualObj φ) a b c lam₀) lamS
    set E0 : ℝ := (1 / 2 : ℝ) * normL M (lam₀ - lamS) ^ 2
    set E' : ℕ → ℝ := fun k ↦ if k = 0 then E0 else E k
    set term : ℕ → ℝ := fun k ↦ (a k * c k - a k ^ 2 / 2) * normL L (u (k + 1)) ^ 2
    have hterm_nn : ∀ k, 0 ≤ term k := fun k ↦ by
      have hc := mul_le_mul_of_nonneg_left (hc_ge k) (hparam.a_nonneg k)
      exact mul_nonneg (by linarith) (sq_nonneg _)
    have hE'_nn : ∀ k, 0 ≤ E' k := fun k ↦ by
      cases k with
      | zero => simp only [E', E0, ↓reduceIte]; positivity
      | succ n =>
        simp only [E', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        exact discreteLyapunov_nonneg M hdual hlamS
          (by rw [hA (n + 1)]; exact mul_nonneg (hparam.a_nonneg _) (hparam.b_nonneg _))
          (apply_sppaX_succ_ne_top (a := a) hM hdual lam₀ (hparam.b_nonneg n) (hparam.c_pos n))
    have hE'_step : ∀ k, term k ≤ E' k - E' (k + 1) := fun k ↦ by
      cases k with
      | zero =>
        change term 0 ≤ E0 - E 1
        have h0 := salm_lyapunov_step_zero_and_terms hL hφ hparam hA hA_mono hA_le hsalm
          hlamS hA0
        dsimp only [term, E0, E, M]
        linarith
      | succ n =>
        change term (n + 1) ≤ E (n + 1) - E (n + 2)
        have hfin := apply_sppaX_succ_ne_top (a := a) hM hdual lam₀
          (hparam.b_nonneg n) (hparam.c_pos n)
        have hstep := discreteLyapunov_succ_sub_le hM hdual lam₀ hlamS (hparam.a_nonneg (n + 1))
          (hparam.b_nonneg (n + 1)) (hparam.c_pos (n + 1)) (hA (n + 1)) (hA_mono (n + 1)) hfin
        have hmem := sppaSubgrad_mem_subdifferential (a := a) hM hdual lam₀
          (hparam.b_nonneg (n + 1)) (hparam.c_pos (n + 1))
        have hsub := toReal_sub_toReal_le_inner_of_mem_subdifferential hmem
          (minimizer_apply_ne_top hdual.isProper hlamS)
        have hgap := sub_minValue_nonneg hdual.isProper ⟨lamS, hlamS⟩
          (apply_sppaX_succ_ne_top (a := a) hM hdual lam₀
            (hparam.b_nonneg (n + 1)) (hparam.c_pos (n + 1)))
        rw [minimizer_toReal_eq_minValue hlamS] at hsub
        have hc2 : (A (n + 2) - A (n + 1) - a (n + 1)) *
            ⟪sppaSubgrad M (salmDualObj φ) a b c lam₀ (n + 1),
              sppaX M (salmDualObj φ) a b c lam₀ (n + 2) - lamS⟫_ℝ ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hA_le (n + 1))) (hgap.trans hsub)
        have hterm_eq : (a (n + 1) * c (n + 1) - a (n + 1) ^ 2 / 2) *
            normL (posDefInv M hM) (sppaSubgrad M (salmDualObj φ) a b c lam₀ (n + 1)) ^ 2 =
            term (n + 1) := by
          rw [posDefInv_posDefInv,
            ← (salm_eq_sppa hL hφ hparam.b_nonneg hparam.c_pos hsalm (n + 1)).2.2]
        dsimp only [E, M]
        linarith
    have hres := antitone_and_summable_of_le_sub_succ hE'_nn hterm_nn hE'_step
    refine ⟨hres.2.2.1, ?_⟩
    simpa [E', E0] using hres.2.2.2.1
  exact ⟨(hfor lamStar hmin).1,
    (le_add_mul_distL_sq_of_forall ⟨lamStar, hmin⟩ (by positivity)
      (fun lamS hlamS ↦ (hfor lamS hlamS).2.trans_eq (zero_add _).symm)).trans_eq (zero_add _)⟩

end RepairedCorollary

end SALMAlgorithm

end Papers.arxiv_2412_09077
