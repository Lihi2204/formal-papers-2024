module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco N. F. Q. Simoes, Mehdi Dastani,
   Thijs van Ommen, "Fundamental Properties of Causal Entropy and Information Gain",
   arXiv:2402.01341 (v1), https://arxiv.org/abs/2402.01341. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01341.Examples

/-!
# Domain Applications, Causal-Graph Interpretations, and Independence-Bound Erratum Witness

Formalizes the remaining worked examples, causal-graph interpretations, and independence-bound
counterexample from `arXiv:2402.01341v1`:
- `ex:contrast-agent` and `fig:causal-graphs-examples` ((a) MRI contrast agent collider
  `X → Z ← Y` and (b) blood pressure / age / stroke DAG `Z → X → Y, Z → Y`), computing
  `condCausalInfoGain` and `postIntMutualInfo` and verifying `¬ HasTotalCausalEffect X Z` on `(b)`.
- `prop:ind-bound` erratum counterexample (`README.md#formalization-notes`): `X → Y₁, X → Y₂` with
  `X = N_X ~ Bern(1/2)`
  and `Y₁ = Y₂ = X`, attaining equality
  `H_c(Y₁, Y₂ | do(X ~ X')) = H_c(Y₁ | do(X ~ X')) + H_c(Y₂ | do(X ~ X'))` while `Y₁` and `Y₂` are
  marginally dependent under both the observational distribution `p` and `p^{do(X = X')}`.

## Main declarations
- `Papers.arxiv_2402_01341.contrastAgentSCM`
- `Papers.arxiv_2402_01341.contrastAgent_postIntMutualInfo_eq_one`
- `Papers.arxiv_2402_01341.contrastAgent_condCausalInfoGain_eq_one`
- `Papers.arxiv_2402_01341.bloodPressureSCM`
- `Papers.arxiv_2402_01341.bloodPressure_no_effect_on_age`
- `Papers.arxiv_2402_01341.bloodPressure_causalInfoGain_age_eq_zero`
- `Papers.arxiv_2402_01341.bloodPressure_postIntMutualInfo_eq_one`
- `Papers.arxiv_2402_01341.indBoundErratumSCM`
- `Papers.arxiv_2402_01341.indBoundErratum_equality_and_not_indep`

## Source correspondence
`clear24_article.tex` (`arXiv:2402.01341v1`):
- `ex:contrast-agent` & `fig:causal-graphs-examples` (L641, L653, L702): `contrastAgentSCM`,
  `contrastAgent_postIntMutualInfo_eq_one`, `contrastAgent_condCausalInfoGain_eq_one`,
  `bloodPressureSCM`, `bloodPressure_no_effect_on_age`, `bloodPressure_causalInfoGain_age_eq_zero`,
  `bloodPressure_postIntMutualInfo_eq_one`.
- `prop:ind-bound` counterexample (L453): `indBoundErratumSCM`,
  `indBoundErratum_equality_and_not_indep`.

## Formalization Notes
- `prop:ind-bound` (L453): `indBoundErratumSCM` refutes unconditional independence as the equality
  condition in the independence bound on causal entropy; see `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2402_01341

open Function Relation
open scoped BigOperators ENNReal NNReal

section Counterexamples

private lemma acyclic_of_measure {V : Type*} (D : Digraph V) (rk : V → ℕ)
    (hrk : ∀ u v : V, D.Adj u v → rk u < rk v) : D.IsAcyclic := by
  intro u h
  have hlt : ∀ a b : V, TransGen D.Adj a b → rk a < rk b := by
    intro a b hab
    induction hab with
    | single h1 => exact hrk _ _ h1
    | tail _ h2 ih => exact lt_trans ih (hrk _ _ h2)
  exact Nat.lt_irrefl (rk u) (hlt u u h)

private lemma negMulLog_half' : Real.negMulLog (2⁻¹ : ℝ) = Real.log 2 / 2 := by
  rw [Real.negMulLog, Real.log_inv]
  ring

private lemma ofReal_sub_half_ennreal' : ENNReal.ofReal (1 - 1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
  rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos (by norm_num),
    ENNReal.ofReal_ofNat]

private lemma ofReal_half_ennreal' : ENNReal.ofReal (1 / 2 : ℝ) = (2⁻¹ : ℝ≥0∞) := by
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private lemma half_ennreal_add_self : (2⁻¹ : ℝ≥0∞) + 2⁻¹ = 1 := by
  rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]

private lemma half_ennreal_mul_inv : (2⁻¹ : ℝ≥0∞) * (2⁻¹ : ℝ≥0∞)⁻¹ = 1 :=
  ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private lemma bitPMFEntropy_fair_fin2' :
    bitPMFEntropy (boolPMF (1 / 2) (by norm_num) (by norm_num)) = 1 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [bitPMFEntropy_eq_sum, Fin.sum_univ_two, boolPMF_zero, boolPMF_one,
    ofReal_sub_half_ennreal', ofReal_half_ennreal']
  simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, negMulLog_half']
  field_simp [hlog2]
  ring

private lemma half_ennreal_cube_sum' :
    (2⁻¹ : ℝ≥0∞) * 2⁻¹ * 2⁻¹ + 2⁻¹ * 2⁻¹ * 2⁻¹ = 4⁻¹ := by
  rw [← two_mul, show (2 : ℝ≥0∞) * (2⁻¹ * 2⁻¹ * 2⁻¹) = (2 * 2⁻¹) * (2⁻¹ * 2⁻¹) by ring,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul,
    ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

private lemma quarter_ennreal_add' : (4⁻¹ : ℝ≥0∞) + 4⁻¹ = 2⁻¹ := by
  rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private lemma sum_fin3_pmf_bin (μ : ∀ _ : Fin 3, PMF (Fin 2))
    (g : (∀ _ : Fin 3, Fin 2) → ℝ≥0∞) :
    (∑ b : ∀ _ : Fin 3, Fin 2, PMF.pi μ b * g b) =
      ∑ b₀ : Fin 2, ∑ b₁ : Fin 2, ∑ b₂ : Fin 2,
        μ 0 b₀ * μ 1 b₁ * μ 2 b₂ *
          g (Fin.cons (α := fun _ ↦ Fin 2) b₀
            (Fin.cons (α := fun _ ↦ Fin 2) b₁
              (Fin.cons (α := fun _ ↦ Fin 2) b₂ finZeroElim))) := by
  let e : (∀ _ : Fin 3, Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 :=
    { toFun := fun b ↦ (b 0, b 1, b 2)
      invFun := fun p ↦ Fin.cons p.1 (Fin.cons p.2.1 (Fin.cons p.2.2 finZeroElim))
      left_inv := fun b ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun b₂ _ ↦ ?_
  rw [PMF.pi_apply, Fin.prod_univ_three]
  simp only [e, mul_assoc]
  rfl

private lemma map_pi_fin3_bin {γ : Type*} [DecidableEq γ]
    (μ : ∀ _ : Fin 3, PMF (Fin 2)) (f : (∀ _ : Fin 3, Fin 2) → γ) (y : γ) :
    ((PMF.pi μ).map f) y =
      ∑ b₀ : Fin 2, ∑ b₁ : Fin 2, ∑ b₂ : Fin 2,
        if y = f (Fin.cons (α := fun _ ↦ Fin 2) b₀
          (Fin.cons (α := fun _ ↦ Fin 2) b₁
            (Fin.cons (α := fun _ ↦ Fin 2) b₂ finZeroElim))) then
          μ 0 b₀ * μ 1 b₁ * μ 2 b₂ else 0 := by
  rw [PMF.map_apply, tsum_fintype]
  have h : (∑ b : ∀ _ : Fin 3, Fin 2,
      @ite ℝ≥0∞ (y = f b) (Classical.propDecidable _) (PMF.pi μ b) 0) =
      ∑ b : ∀ _ : Fin 3, Fin 2, PMF.pi μ b * (if y = f b then (1 : ℝ≥0∞) else 0) :=
    Finset.sum_congr rfl fun b _ ↦ by by_cases hy : y = f b <;> simp [hy]
  rw [h, sum_fin3_pmf_bin]
  refine Finset.sum_congr rfl fun b₀ _ ↦ Finset.sum_congr rfl fun b₁ _ ↦
    Finset.sum_congr rfl fun b₂ _ ↦ ?_
  by_cases hy : y = f (Fin.cons (α := fun _ ↦ Fin 2) b₀
    (Fin.cons (α := fun _ ↦ Fin 2) b₁
      (Fin.cons (α := fun _ ↦ Fin 2) b₂ finZeroElim))) <;> simp [hy]

/-! ### Example 4 (`ex:contrast-agent` and `fig:causal-graphs-examples`) -/

section ContrastAgent

public section

/-- Concrete binary SCM realizing `fig:causal-graphs-examples`(a) (`0 → 2 ← 1`, where
`0 = X` is contrast agent, `1 = Y` is disease, and `2 = Z` is MRI image): observationally
`X = 0` (`N_X ~ δ(0)`), `Y = N_Y ~ Bern(1/2)`, and `Z = Y` when `X = 1` else `0` (so the image
reveals the disease iff the contrast agent `X = 1` is injected). -/
noncomputable def contrastAgentSCM :
    DiscreteSCM (Fin 3) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  graph := ⟨fun u v ↦ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)⟩
  acyclic := acyclic_of_measure _ Fin.val fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  structuralAssign v pa n :=
    match v with
    | 0 => n
    | 1 => n
    | 2 =>
      let x : Fin 2 := pa ⟨0, by rw [Digraph.mem_inNeighborSet_iff]; exact .inl ⟨rfl, rfl⟩⟩
      let y : Fin 2 := pa ⟨1, by rw [Digraph.mem_inNeighborSet_iff]; exact .inr ⟨rfl, rfl⟩⟩
      if x = 1 then y else 0
  noise v :=
    match v with
    | 0 => PMF.pure 0
    | 1 => boolPMF (1 / 2) (by norm_num) (by norm_num)
    | 2 => PMF.pure 0

end

private def bin3Vec (a b c : Fin 2) : Fin 3 → Fin 2 :=
  Fin.cons (α := fun _ ↦ Fin 2) a
    (Fin.cons (α := fun _ ↦ Fin 2) b (Fin.cons (α := fun _ ↦ Fin 2) c finZeroElim))

private lemma contrastAgent_eval_eq (n : ∀ _ : Fin 3, Fin 2) :
    contrastAgentSCM.eval n = bin3Vec (n 0) (n 1) (if n 0 = 1 then n 1 else 0) := by
  refine (contrastAgentSCM.eq_eval_of_forall_eq n _ fun v ↦ ?_).symm
  fin_cases v <;> rfl

private lemma contrastAgent_obs_Z_eq_pure :
    contrastAgentSCM.entailedJointPMF.map (fun ω ↦ ω 2) = PMF.pure 0 := by
  ext z
  rw [DiscreteSCM.entailedJointPMF_def, PMF.map_comp, map_pi_fin3_bin]
  simp_rw [Function.comp_apply, contrastAgent_eval_eq]
  simp only [bin3Vec, Fin.sum_univ_two, Fin.isValue, Fin.cons_zero, Fin.cons_one, contrastAgentSCM,
    PMF.pure_apply, boolPMF_zero, boolPMF_one, ofReal_sub_half_ennreal', ofReal_half_ennreal']
  fin_cases z <;> simp [half_ennreal_add_self]

private lemma contrastAgent_obs_YZ_zero (y : Fin 2) :
    contrastAgentSCM.entailedJointPMF.map (fun ω ↦ (ω 1, ω 2)) (y, 0) = 2⁻¹ := by
  rw [DiscreteSCM.entailedJointPMF_def, PMF.map_comp, map_pi_fin3_bin]
  simp_rw [Function.comp_apply, contrastAgent_eval_eq]
  simp only [bin3Vec, Fin.sum_univ_two, Fin.isValue, Fin.cons_zero, Fin.cons_one, contrastAgentSCM,
    PMF.pure_apply, boolPMF_zero, boolPMF_one, ofReal_sub_half_ennreal', ofReal_half_ennreal']
  fin_cases y <;> simp [Prod.ext_iff]

private lemma contrastAgent_atomic_one_compat (n : ∀ _ : Fin 3, Fin 2) (v : Fin 3) (hv : v ≠ 0) :
    bin3Vec 1 (n 1) (n 1) v =
      contrastAgentSCM.structuralAssign v (fun u ↦ bin3Vec 1 (n 1) (n 1) u.1) (n v) := by
  fin_cases v
  · exact absurd rfl hv
  · rfl
  · rfl

private lemma contrastAgent_atomic_one_map {γ : Type*} [DecidableEq γ]
    (g : (∀ _ : Fin 3, Fin 2) → γ) (w : γ) :
    (contrastAgentSCM.atomicIntervene 0 1).entailedMapPMF g w =
      (if w = g (bin3Vec 1 0 0) then 2⁻¹ else 0) +
        (if w = g (bin3Vec 1 1 1) then 2⁻¹ else 0) := by
  rw [contrastAgentSCM.atomicIntervene_entailedMapPMF_eq 0 1 g
    (fun n ↦ bin3Vec 1 (n 1) (n 1)) (fun _ ↦ rfl) contrastAgent_atomic_one_compat,
    map_pi_fin3_bin]
  simp only [Function.comp_apply, Fin.sum_univ_two, Fin.isValue, Fin.cons_zero, Fin.cons_one,
    contrastAgentSCM, PMF.pure_apply, boolPMF_zero, boolPMF_one, ofReal_sub_half_ennreal',
    ofReal_half_ennreal']
  simp

private lemma contrastAgent_atomic_one_Y :
    (contrastAgentSCM.atomicIntervene 0 1).entailedVarPMF 1 =
      boolPMF (1 / 2) (by norm_num) (by norm_num) := by
  ext y
  rw [DiscreteSCM.entailedVarPMF_def, contrastAgent_atomic_one_map]
  fin_cases y
  · change _ = boolPMF (1 / 2) _ _ 0
    rw [boolPMF_zero, ofReal_sub_half_ennreal']
    simp [bin3Vec]
  · change _ = boolPMF (1 / 2) _ _ 1
    rw [boolPMF_one, ofReal_half_ennreal']
    simp [bin3Vec]

private lemma contrastAgent_atomic_one_Z (z : Fin 2) :
    (contrastAgentSCM.atomicIntervene 0 1).entailedJointPMF.map (fun ω ↦ ω 2) z = 2⁻¹ := by
  change (contrastAgentSCM.atomicIntervene 0 1).entailedMapPMF (fun ω ↦ ω 2) z = 2⁻¹
  rw [contrastAgent_atomic_one_map]
  fin_cases z <;> simp [bin3Vec]

private lemma contrastAgent_atomic_one_YZ (y z : Fin 2) :
    (contrastAgentSCM.atomicIntervene 0 1).entailedJointPMF.map (fun ω ↦ (ω 1, ω 2)) (y, z) =
      if y = z then 2⁻¹ else 0 := by
  change (contrastAgentSCM.atomicIntervene 0 1).entailedMapPMF (fun ω ↦ (ω 1, ω 2)) (y, z) = _
  rw [contrastAgent_atomic_one_map]
  fin_cases y <;> fin_cases z <;> simp [bin3Vec, Prod.ext_iff]

private lemma contrastAgent_condCausalEntropy_one :
    condCausalEntropy contrastAgentSCM 0 (PMF.pure 1) (fun ω ↦ ω 1) (fun ω ↦ ω 2) = 0 := by
  classical
  rw [condCausalEntropy_def, Fin.sum_univ_two, PMF.pure_apply, PMF.pure_apply,
    ite_eq_right (by decide : (0 : Fin 2) ≠ 1), ite_eq_left rfl, ENNReal.toReal_zero, zero_mul,
    zero_add, ENNReal.toReal_one, one_mul, atomicCondCausalEntropy_def, bitCondEntropy_eq_sum]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  have hz := contrastAgent_atomic_one_Z z
  have hz_ne : (contrastAgentSCM.atomicIntervene 0 1).entailedJointPMF.map (fun ω ↦ ω 2) z ≠ 0 :=
    by rw [hz]; norm_num
  rw [dite_eq_left hz_ne]
  have hpure : pmfCond (contrastAgentSCM.atomicIntervene 0 1).entailedJointPMF
      (fun ω ↦ ω 1) (fun ω ↦ ω 2) z hz_ne = PMF.pure z := by
    ext y
    rw [pmfCond_apply, contrastAgent_atomic_one_YZ, hz, PMF.pure_apply]
    by_cases hyz : y = z
    · rw [ite_eq_left hyz, ite_eq_left hyz, half_ennreal_mul_inv]
    · rw [ite_eq_right hyz, ite_eq_right hyz, zero_mul]
  rw [hpure, bitPMFEntropy_pure, mul_zero]

public section

/-- In `contrastAgentSCM` (`ex:contrast-agent` / `fig:causal-graphs-examples`(a)) with protocol
`X' ~ δ(1)`, the post-intervention mutual information `MI_c(Y | Z, do(X ~ X'))` equals `1` bit. -/
theorem contrastAgent_postIntMutualInfo_eq_one :
    postIntMutualInfo contrastAgentSCM 0 (PMF.pure 1) (fun ω ↦ ω 1) (fun ω ↦ ω 2) = 1 := by
  rw [postIntMutualInfo_def, contrastAgent_condCausalEntropy_one, sub_zero, causalEntropy_def]
  change (∑ x : Fin 2, (PMF.pure (1 : Fin 2) x).toReal *
    bitPMFEntropy ((contrastAgentSCM.atomicIntervene 0 x).entailedVarPMF 1)) = 1
  rw [Fin.sum_univ_two, PMF.pure_apply, PMF.pure_apply,
    ite_eq_right (by decide : (0 : Fin 2) ≠ 1), ite_eq_left rfl,
    contrastAgent_atomic_one_Y, bitPMFEntropy_fair_fin2']
  norm_num

/-- In `contrastAgentSCM` with protocol `X' ~ δ(1)`, the conditional causal information gain
`I_c(Y | Z, do(X ~ X')) = H(Y | Z) - H_c(Y | Z, do(X ~ X'))` equals `1` bit (quantifying the
diagnostic gain of injecting the contrast agent before viewing the MRI image). -/
theorem contrastAgent_condCausalInfoGain_eq_one :
    condCausalInfoGain contrastAgentSCM 0 (PMF.pure 1) (fun ω ↦ ω 1) (fun ω ↦ ω 2) = 1 := by
  classical
  rw [condCausalInfoGain_def, contrastAgent_condCausalEntropy_one, sub_zero,
    bitCondEntropy_eq_sum, Fin.sum_univ_two]
  have hz0 : contrastAgentSCM.entailedJointPMF.map (fun ω ↦ ω 2) 0 = 1 := by
    rw [contrastAgent_obs_Z_eq_pure, PMF.pure_apply, ite_eq_left rfl]
  have hz1 : contrastAgentSCM.entailedJointPMF.map (fun ω ↦ ω 2) 1 = 0 := by
    rw [contrastAgent_obs_Z_eq_pure, PMF.pure_apply, ite_eq_right (by decide)]
  have hz0_ne : contrastAgentSCM.entailedJointPMF.map (fun ω ↦ ω 2) 0 ≠ 0 := by
    rw [hz0]; exact one_ne_zero
  have hz1_not : ¬ contrastAgentSCM.entailedJointPMF.map (fun ω ↦ ω 2) 1 ≠ 0 :=
    not_not.mpr hz1
  rw [dite_eq_left hz0_ne, dite_eq_right hz1_not, add_zero, hz0, ENNReal.toReal_one, one_mul]
  have hcond : pmfCond contrastAgentSCM.entailedJointPMF (fun ω ↦ ω 1) (fun ω ↦ ω 2) 0 hz0_ne =
      boolPMF (1 / 2) (by norm_num) (by norm_num) := by
    ext y
    rw [pmfCond_apply, contrastAgent_obs_YZ_zero, hz0, inv_one, mul_one]
    fin_cases y
    · change 2⁻¹ = boolPMF (1 / 2) _ _ 0
      rw [boolPMF_zero, ofReal_sub_half_ennreal']
    · change 2⁻¹ = boolPMF (1 / 2) _ _ 1
      rw [boolPMF_one, ofReal_half_ennreal']
  rw [hcond, bitPMFEntropy_fair_fin2']

/-- Concrete binary SCM realizing `fig:causal-graphs-examples`(b) (`2 → 0 → 1, 2 → 1`, where
`0 = X` is blood pressure, `1 = Y` is stroke, and `2 = Z` is age): `Z = N_Z ~ Bern(1/2)`,
`X = Z` (`N_X` unused), and `Y = Z` (`N_Y` unused), so age confounds blood pressure and stroke
while blood pressure has no total causal effect on age (`¬ HasTotalCausalEffect 0 2`). -/
noncomputable def bloodPressureSCM :
    DiscreteSCM (Fin 3) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  graph := ⟨fun u v ↦ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 0 ∧ v = 1)⟩
  acyclic := acyclic_of_measure _ (fun v ↦ match v with | 2 => 0 | 0 => 1 | 1 => 2) fun u v h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  structuralAssign v pa n :=
    match v with
    | 2 => n
    | 0 => pa ⟨2, by rw [Digraph.mem_inNeighborSet_iff]; exact .inl ⟨rfl, rfl⟩⟩
    | 1 => pa ⟨2, by rw [Digraph.mem_inNeighborSet_iff]; exact .inr (.inl ⟨rfl, rfl⟩)⟩
  noise _ := boolPMF (1 / 2) (by norm_num) (by norm_num)

end

private lemma bloodPressure_atomic_compat (x : Fin 2) (n : ∀ _ : Fin 3, Fin 2)
    (v : Fin 3) (hv : v ≠ 0) :
    bin3Vec x (n 2) (n 2) v =
      bloodPressureSCM.structuralAssign v
        (fun u ↦ bin3Vec x (n 2) (n 2) u.1) (n v) := by
  fin_cases v
  · exact absurd rfl hv
  · rfl
  · rfl

public section

/-- In `bloodPressureSCM` (`fig:causal-graphs-examples`(b)), blood pressure (`X = 0`) has no total
causal effect on age (`Z = 2`). -/
theorem bloodPressure_no_effect_on_age :
    ¬ bloodPressureSCM.HasTotalCausalEffect 0 2 := by
  refine bloodPressureSCM.not_hasTotalCausalEffect_of_not_reachable ?_
  intro hreach
  have hrk : ∀ a b : Fin 3, ReflTransGen bloodPressureSCM.graph.Adj a b →
      (match a with | 2 => 0 | 0 => 1 | 1 => (2 : ℕ)) ≤
        (match b with | 2 => 0 | 0 => 1 | 1 => 2) := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | tail _ hbc ih =>
      refine le_trans ih ?_
      rcases hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  exact absurd (hrk 0 2 hreach) (by decide)

/-- Consequently, `I_c(Z | do(X ~ q)) = 0` for every intervention protocol `q` on blood pressure
(`fig:causal-graphs-examples`(b) & Section 4.1). -/
theorem bloodPressure_causalInfoGain_age_eq_zero (q : PMF (Fin 2)) :
    causalInfoGain bloodPressureSCM 0 q (fun ω ↦ ω 2) = 0 :=
  causalInfoGain_eq_zero_of_not_hasTotalCausalEffect bloodPressureSCM q
    bloodPressure_no_effect_on_age

/-- In `bloodPressureSCM`, knowing age `Z` completely determines `Y` after any atomic intervention
`do(X = x)`, so `MI_c(Y | Z, do(X ~ q)) = 1` bit for every protocol `q`
(`fig:causal-graphs-examples`(b)). -/
theorem bloodPressure_postIntMutualInfo_eq_one (q : PMF (Fin 2)) :
    postIntMutualInfo bloodPressureSCM 0 q (fun ω ↦ ω 1) (fun ω ↦ ω 2) = 1 := by
  classical
  have hatom_Y : ∀ x : Fin 2,
      (bloodPressureSCM.atomicIntervene 0 x).entailedVarPMF 1 =
        boolPMF (1 / 2) (by norm_num) (by norm_num) := by
    intro x
    ext y
    rw [DiscreteSCM.entailedVarPMF_def,
      bloodPressureSCM.atomicIntervene_entailedMapPMF_eq 0 x (fun ω ↦ ω 1)
        (fun n ↦ bin3Vec x (n 2) (n 2)) (fun _ ↦ rfl)
        (bloodPressure_atomic_compat x),
      map_pi_fin3_bin]
    simp only [Function.comp_apply, bin3Vec, Fin.sum_univ_two, Fin.isValue, Fin.cons_one,
      bloodPressureSCM, boolPMF_zero, boolPMF_one, ofReal_sub_half_ennreal', ofReal_half_ennreal']
    fin_cases y
    · change _ = boolPMF (1 / 2) _ _ 0
      rw [boolPMF_zero, ofReal_sub_half_ennreal']
      simp [half_ennreal_cube_sum', quarter_ennreal_add']
    · change _ = boolPMF (1 / 2) _ _ 1
      rw [boolPMF_one, ofReal_half_ennreal']
      simp [half_ennreal_cube_sum', quarter_ennreal_add']
  have hatom_Z : ∀ x z : Fin 2,
      (bloodPressureSCM.atomicIntervene 0 x).entailedJointPMF.map (fun ω ↦ ω 2) z = 2⁻¹ := by
    intro x z
    change (bloodPressureSCM.atomicIntervene 0 x).entailedVarPMF 2 z = 2⁻¹
    rw [DiscreteSCM.entailedVarPMF_def,
      bloodPressureSCM.atomicIntervene_entailedMapPMF_eq 0 x (fun ω ↦ ω 2)
        (fun n ↦ bin3Vec x (n 2) (n 2)) (fun _ ↦ rfl)
        (bloodPressure_atomic_compat x),
      map_pi_fin3_bin]
    simp only [Function.comp_apply, bin3Vec, Fin.sum_univ_two, Fin.isValue,
      bloodPressureSCM, boolPMF_zero, boolPMF_one, ofReal_sub_half_ennreal', ofReal_half_ennreal']
    fin_cases z <;> simp [half_ennreal_cube_sum', quarter_ennreal_add']
  have hatom_YZ : ∀ x y z : Fin 2,
      (bloodPressureSCM.atomicIntervene 0 x).entailedJointPMF.map
        (fun ω ↦ (ω 1, ω 2)) (y, z) = if y = z then 2⁻¹ else 0 := by
    intro x y z
    change (bloodPressureSCM.atomicIntervene 0 x).entailedMapPMF (fun ω ↦ (ω 1, ω 2)) (y, z) = _
    rw [bloodPressureSCM.atomicIntervene_entailedMapPMF_eq 0 x (fun ω ↦ (ω 1, ω 2))
      (fun n ↦ bin3Vec x (n 2) (n 2)) (fun _ ↦ rfl)
      (bloodPressure_atomic_compat x),
      map_pi_fin3_bin]
    simp only [Function.comp_apply, bin3Vec, Fin.sum_univ_two, Fin.isValue, Fin.cons_one,
      bloodPressureSCM, boolPMF_zero, boolPMF_one, ofReal_sub_half_ennreal', ofReal_half_ennreal']
    fin_cases y <;> fin_cases z <;>
      simp [Prod.ext_iff, half_ennreal_cube_sum', quarter_ennreal_add']
  have hqsum : (∑ x : Fin 2, (q x).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun x _ ↦ q.apply_ne_top x)]
    simpa [tsum_fintype] using congrArg ENNReal.toReal q.tsum_coe
  have hHc : causalEntropy bloodPressureSCM 0 q (fun ω ↦ ω 1) = 1 := by
    rw [causalEntropy_def]
    change (∑ x : Fin 2, (q x).toReal *
      bitPMFEntropy ((bloodPressureSCM.atomicIntervene 0 x).entailedVarPMF 1)) = 1
    simp_rw [hatom_Y, bitPMFEntropy_fair_fin2', mul_one, hqsum]
  have hHcond : condCausalEntropy bloodPressureSCM 0 q (fun ω ↦ ω 1) (fun ω ↦ ω 2) = 0 := by
    rw [condCausalEntropy_def]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    suffices atomicCondCausalEntropy bloodPressureSCM 0 x (fun ω ↦ ω 1) (fun ω ↦ ω 2) = 0 by
      rw [this, mul_zero]
    rw [atomicCondCausalEntropy_def, bitCondEntropy_eq_sum]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    have hz_ne : (bloodPressureSCM.atomicIntervene 0 x).entailedJointPMF.map
        (fun ω ↦ ω 2) z ≠ 0 := by rw [hatom_Z x z]; norm_num
    rw [dite_eq_left hz_ne]
    have hpure : pmfCond (bloodPressureSCM.atomicIntervene 0 x).entailedJointPMF
        (fun ω ↦ ω 1) (fun ω ↦ ω 2) z hz_ne = PMF.pure z := by
      ext y
      rw [pmfCond_apply, hatom_YZ, hatom_Z, PMF.pure_apply]
      by_cases hyz : y = z
      · rw [ite_eq_left hyz, ite_eq_left hyz, half_ennreal_mul_inv]
      · rw [ite_eq_right hyz, ite_eq_right hyz, zero_mul]
    rw [hpure, bitPMFEntropy_pure, mul_zero]
  rw [postIntMutualInfo_def, hHc, hHcond, sub_zero]

end

end ContrastAgent

/-! ### Independence-Bound Erratum Witness (`prop:ind-bound` counterexample,
`README.md#formalization-notes`) -/

section IndBoundErratum

public section

/-- Fork SCM `0 → 1, 0 → 2` (`X → Y₁, X → Y₂`) refuting the literal unconditional-independence
equality condition in `prop:ind-bound` (`clear24_article.tex`, L453): `X = N_X ~ Bern(1/2)`,
`Y₁ = X`, and `Y₂ = X` (with `N_{Y₁}, N_{Y₂}` unused). Under any protocol `q`, each atomic
intervention `do(X = x)` fixes `(Y₁, Y₂) = (x, x)` deterministically, so
`H_c(Y₁, Y₂ | do(X ~ X')) = 0 = H_c(Y₁ | do(X ~ X')) + H_c(Y₂ | do(X ~ X'))`, even though `Y₁`
and `Y₂` are maximally dependent (`Y₁ = Y₂`) under both the observational distribution `p` and
the post-stochastic-intervention distribution `p^{do(X = X')}` for `X' ~ Bern(1/2)`. -/
noncomputable def indBoundErratumSCM :
    DiscreteSCM (Fin 3) (fun _ ↦ Fin 2) (fun _ ↦ Fin 2) where
  graph := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2)⟩
  acyclic := acyclic_of_measure _ Fin.val fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  structuralAssign v pa n :=
    match v with
    | 0 => n
    | 1 => pa ⟨0, by rw [Digraph.mem_inNeighborSet_iff]; exact .inl ⟨rfl, rfl⟩⟩
    | 2 => pa ⟨0, by rw [Digraph.mem_inNeighborSet_iff]; exact .inr ⟨rfl, rfl⟩⟩
  noise _ := boolPMF (1 / 2) (by norm_num) (by norm_num)

end

private lemma indBoundErratum_eval_eq (n : ∀ _ : Fin 3, Fin 2) :
    indBoundErratumSCM.eval n = bin3Vec (n 0) (n 0) (n 0) := by
  refine (indBoundErratumSCM.eq_eval_of_forall_eq n _ fun v ↦ ?_).symm
  fin_cases v <;> rfl

private lemma indBoundErratum_atomic_compat (x : Fin 2) (n : ∀ _ : Fin 3, Fin 2)
    (v : Fin 3) (hv : v ≠ 0) :
    bin3Vec x x x v =
      indBoundErratumSCM.structuralAssign v
        (fun u ↦ bin3Vec x x x u.1) (n v) := by
  fin_cases v
  · exact absurd rfl hv
  · rfl
  · rfl

private lemma indBoundErratum_atomic_eq_pure (x : Fin 2) {γ : Type*}
    (g : (∀ _ : Fin 3, Fin 2) → γ) :
    (indBoundErratumSCM.atomicIntervene 0 x).entailedMapPMF g =
      PMF.pure (g (bin3Vec x x x)) := by
  rw [indBoundErratumSCM.atomicIntervene_entailedMapPMF_eq 0 x g
    (fun _ ↦ bin3Vec x x x) (fun _ ↦ rfl)
    (indBoundErratum_atomic_compat x)]
  exact PMF.map_const _ _

public section

/-- Counterexample to the literal equality clause of `prop:ind-bound`
(`README.md#formalization-notes`):
for `indBoundErratumSCM` with `Y = (Y₁, Y₂)` (`Y₁ ω = ω 1`, `Y₂ ω = ω 2`) and fair protocol
`q = Bern(1/2)`, equality holds in the independence bound
(`H_c(Y₁, Y₂ | do(X ~ X')) = H_c(Y₁ | do(X ~ X')) + H_c(Y₂ | do(X ~ X'))`), yet `(Y₁, Y₂)` fails
marginal independence under both the observational distribution `p` and the post-stochastic
intervention distribution `p^{do(X = X')}`. -/
theorem indBoundErratum_equality_and_not_indep :
    let q := boolPMF (1 / 2) (by norm_num) (by norm_num)
    let Y : Fin 2 → (∀ _ : Fin 3, Fin 2) → Fin 2 := fun k ω ↦ if k = 0 then ω 1 else ω 2
    causalEntropy indBoundErratumSCM 0 q (fun ω k ↦ Y k ω) =
        (∑ k : Fin 2, causalEntropy indBoundErratumSCM 0 q (Y k)) ∧
      (∃ y : Fin 2 → Fin 2,
        indBoundErratumSCM.entailedMapPMF (fun ω k ↦ Y k ω) y ≠
          ∏ k : Fin 2, indBoundErratumSCM.entailedMapPMF (Y k) (y k)) ∧
      (∃ y : Fin 2 → Fin 2,
        (indBoundErratumSCM.stochasticIntervene 0 q).entailedMapPMF (fun ω k ↦ Y k ω) y ≠
          ∏ k : Fin 2, (indBoundErratumSCM.stochasticIntervene 0 q).entailedMapPMF
            (Y k) (y k)) := by
  intro q Y
  let yBad : Fin 2 → Fin 2 := Fin.cons (α := fun _ ↦ Fin 2) 0
    (Fin.cons (α := fun _ ↦ Fin 2) 1 finZeroElim)
  refine ⟨?_, ?_, ?_⟩
  · have hvec0 : causalEntropy indBoundErratumSCM 0 q (fun ω k ↦ Y k ω) = 0 := by
      rw [causalEntropy_def]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [indBoundErratum_atomic_eq_pure, bitPMFEntropy_pure, mul_zero]
    have hcomp0 : ∀ k : Fin 2, causalEntropy indBoundErratumSCM 0 q (Y k) = 0 := fun k ↦ by
      rw [causalEntropy_def]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [indBoundErratum_atomic_eq_pure, bitPMFEntropy_pure, mul_zero]
    rw [hvec0, Finset.sum_eq_zero fun k _ ↦ hcomp0 k]
  · refine ⟨yBad, ?_⟩
    have hjoint0 : indBoundErratumSCM.entailedMapPMF (fun ω k ↦ Y k ω) yBad = 0 := by
      rw [DiscreteSCM.entailedMapPMF_def, DiscreteSCM.entailedJointPMF_def, PMF.map_comp,
        map_pi_fin3_bin]
      refine Finset.sum_eq_zero fun b₀ _ ↦ Finset.sum_eq_zero fun b₁ _ ↦
        Finset.sum_eq_zero fun b₂ _ ↦ ?_
      simp only [Function.comp_apply, indBoundErratum_eval_eq]
      rw [ite_eq_right]
      intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [yBad, Y, bin3Vec, Fin.isValue, ↓reduceIte, Fin.cons_zero, Fin.cons_one,
        show ¬ ((1 : Fin 2) = 0) by decide] at h0 h1
      exact absurd (h0.trans h1.symm) (by decide)
    have hmarg1 : indBoundErratumSCM.entailedMapPMF (Y 0) 0 = 2⁻¹ := by
      rw [DiscreteSCM.entailedMapPMF_def, DiscreteSCM.entailedJointPMF_def, PMF.map_comp,
        map_pi_fin3_bin]
      simp_rw [Function.comp_apply, indBoundErratum_eval_eq]
      simp only [Y, bin3Vec, ↓reduceIte, Fin.sum_univ_two, Fin.isValue, Fin.cons_zero, Fin.cons_one,
        indBoundErratumSCM, boolPMF_zero, boolPMF_one, ofReal_sub_half_ennreal',
        ofReal_half_ennreal']
      simp [half_ennreal_cube_sum', quarter_ennreal_add']
    have hmarg2 : indBoundErratumSCM.entailedMapPMF (Y 1) 1 = 2⁻¹ := by
      rw [DiscreteSCM.entailedMapPMF_def, DiscreteSCM.entailedJointPMF_def, PMF.map_comp,
        map_pi_fin3_bin]
      simp_rw [Function.comp_apply, indBoundErratum_eval_eq]
      simp only [Y, bin3Vec, show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte, Fin.sum_univ_two,
        Fin.isValue, Fin.cons_zero, indBoundErratumSCM, boolPMF_zero, boolPMF_one,
        ofReal_sub_half_ennreal', ofReal_half_ennreal']
      simp [half_ennreal_cube_sum', quarter_ennreal_add']
    rw [hjoint0, Fin.prod_univ_two]
    change 0 ≠ indBoundErratumSCM.entailedMapPMF (Y 0) 0 *
      indBoundErratumSCM.entailedMapPMF (Y 1) 1
    rw [hmarg1, hmarg2]
    norm_num
  · refine ⟨yBad, ?_⟩
    have hjoint0 : (indBoundErratumSCM.stochasticIntervene 0 q).entailedMapPMF (fun ω k ↦ Y k ω)
        yBad = 0 := by
      rw [indBoundErratumSCM.stochasticIntervene_map_eq_sum]
      refine Finset.sum_eq_zero fun x₀ _ ↦ ?_
      rw [indBoundErratum_atomic_eq_pure, PMF.pure_apply, ite_eq_right, mul_zero]
      intro h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [yBad, Y, bin3Vec, Fin.isValue, ↓reduceIte, Fin.cons_zero, Fin.cons_one,
        show ¬ ((1 : Fin 2) = 0) by decide] at h0 h1
      exact absurd (h0.trans h1.symm) (by decide)
    have hq0 : q 0 = 2⁻¹ := by dsimp only [q]; rw [boolPMF_zero, ofReal_sub_half_ennreal']
    have hq1 : q 1 = 2⁻¹ := by dsimp only [q]; rw [boolPMF_one, ofReal_half_ennreal']
    have hmarg1 : (indBoundErratumSCM.stochasticIntervene 0 q).entailedMapPMF (Y 0) 0 = 2⁻¹ := by
      rw [indBoundErratumSCM.stochasticIntervene_map_eq_sum, Fin.sum_univ_two,
        indBoundErratum_atomic_eq_pure, indBoundErratum_atomic_eq_pure, hq0, hq1]
      simp [Y, bin3Vec]
    have hmarg2 : (indBoundErratumSCM.stochasticIntervene 0 q).entailedMapPMF (Y 1) 1 = 2⁻¹ := by
      rw [indBoundErratumSCM.stochasticIntervene_map_eq_sum, Fin.sum_univ_two,
        indBoundErratum_atomic_eq_pure, indBoundErratum_atomic_eq_pure, hq0, hq1]
      simp [Y, bin3Vec]
    rw [hjoint0, Fin.prod_univ_two]
    change 0 ≠ (indBoundErratumSCM.stochasticIntervene 0 q).entailedMapPMF (Y 0) 0 *
      (indBoundErratumSCM.stochasticIntervene 0 q).entailedMapPMF (Y 1) 1
    rw [hmarg1, hmarg2]
    norm_num

end

end IndBoundErratum

end Counterexamples

end Papers.arxiv_2402_01341
