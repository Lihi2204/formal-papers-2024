module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor W. Magoon, Fengyu Yang, Noam
   Aigerman, Shahar Z. Kovalsky, "Differentiation Through Black-Box Quadratic Programming
   Solvers", arXiv:2410.06324 (v1), https://arxiv.org/abs/2410.06324. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_06324.Sensitivity
public import TauCeti.Analysis.Matrix.Frobenius
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Algorithm 1 (dQP) and Adjoint Backpropagation

Algorithm 1 (`alg:qp_diff`, `sections/method.tex:79-162`), active-set refinement monotonicity
(`sections/appendix.tex:204-224`), and Appendix C backpropagation (`app:backprop`,
`eqn:backpropv`–`eqn:backprop_eqs`, `sections/appendix.tex:159-178`) for `arXiv:2410.06324v1`.
-/

public section

open Filter Matrix Set
open scoped Topology BigOperators InnerProductSpace

namespace Papers.arxiv_2410_06324

/-! ### 1. Algorithm 1 (`alg:qp_diff`): Active-Set Thresholding and Recovery -/

section Algorithm1
section Thresholding
variable {ι ιEq ιIneq : Type*} [Fintype ι] [Fintype ιIneq]

/-- Thresholded active set `{j | -epsJ ≤ (C *ᵥ z) j - d j}` (`alg:qp_diff` Step 2). -/
noncomputable def thresholdActiveSet (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) (z : ι → ℝ)
    (epsJ : ℝ) : Finset ιIneq :=
  @Finset.filter ιIneq (fun j ↦ -epsJ ≤ (C *ᵥ z) j - d j) (Classical.decPred _) Finset.univ
lemma thresholdActiveSet_def (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ) (z : ι → ℝ) (epsJ : ℝ) :
    thresholdActiveSet C d z epsJ = @Finset.filter ιIneq
      (fun j ↦ -epsJ ≤ (C *ᵥ z) j - d j) (Classical.decPred _) Finset.univ := by rfl
@[simp, grind =] lemma mem_thresholdActiveSet_iff {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    {z : ι → ℝ} {epsJ : ℝ} {j : ιIneq} :
    j ∈ thresholdActiveSet C d z epsJ ↔ -epsJ ≤ (C *ᵥ z) j - d j := by
  classical
  simp [thresholdActiveSet_def]

/-- Exact active-set inclusion in `thresholdActiveSet` whenever `0 ≤ epsJ`. -/
theorem mixedQPActiveFinset_subset_thresholdActiveSet (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ)
    (z : ι → ℝ) {epsJ : ℝ} (heps : 0 ≤ epsJ) :
    mixedQPActiveFinset C d z ⊆ thresholdActiveSet C d z epsJ := fun _ hj ↦
  mem_thresholdActiveSet_iff.mpr (by have := mem_mixedQPActiveFinset_iff.mp hj; linarith)

/-- At any feasible point `z`, thresholding with `epsJ = 0` recovers `mixedQPActiveFinset`. -/
theorem thresholdActiveSet_zero_eq {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ}
    {d : ιIneq → ℝ} {z : ι → ℝ} (hz : IsMixedQPFeasible A b C d z) :
    thresholdActiveSet C d z 0 = mixedQPActiveFinset C d z := by
  ext j; simp only [mem_thresholdActiveSet_iff, mem_mixedQPActiveFinset_iff, neg_zero]
  exact ⟨fun h ↦ le_antisymm (hz.ineq_feasible j) (by linarith), fun h ↦ by linarith⟩

/-- Margin-based exact active-set recovery from an approximate primal iterate `zHat`. -/
theorem thresholdActiveSet_eq_mixedQPActiveFinset_of_margin {C : Matrix ιIneq ι ℝ}
    {d : ιIneq → ℝ} {zStar zHat : ι → ℝ} {epsJ eta : ℝ}
    (hbound : ∀ j, |(C *ᵥ zHat) j - (C *ᵥ zStar) j| ≤ eta) (heta : eta ≤ epsJ)
    (hsep : ∀ j, j ∉ mixedQPActiveSet C d zStar → (C *ᵥ zStar) j - d j < -(epsJ + eta)) :
    thresholdActiveSet C d zHat epsJ = mixedQPActiveFinset C d zStar := by
  ext j; simp only [mem_thresholdActiveSet_iff, mem_mixedQPActiveFinset_iff]
  refine ⟨fun hj ↦ by_contra fun hne ↦ ?_, fun hj ↦ by linarith [(abs_le.mp (hbound j)).1]⟩
  have hs := hsep j fun h ↦ hne (mem_mixedQPActiveFinset_iff.mp
    (by rw [← coe_mixedQPActiveFinset, Finset.mem_coe] at h; exact h))
  linarith [(abs_le.mp (hbound j)).2]

/-- Norm corollary of `thresholdActiveSet_eq_mixedQPActiveFinset_of_margin`. -/
theorem thresholdActiveSet_eq_mixedQPActiveFinset_of_norm {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ}
    {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ} {zStar zHat : ι → ℝ} {epsJ eta : ℝ}
    (hfeas : IsMixedQPFeasible A b C d zStar) (hnorm : ‖C *ᵥ (zHat - zStar)‖ ≤ eta)
    (heta : eta ≤ epsJ)
    (hsep : ∀ j, j ∉ mixedQPActiveSet C d zStar → epsJ + eta < |(C *ᵥ zStar) j - d j|) :
    thresholdActiveSet C d zHat epsJ = mixedQPActiveFinset C d zStar := by
  refine thresholdActiveSet_eq_mixedQPActiveFinset_of_margin (fun j ↦ ?_) heta fun j hj ↦ ?_
  · simpa [Real.norm_eq_abs, mulVec_sub] using (norm_le_pi_norm (C *ᵥ (zHat - zStar)) j).trans
      hnorm
  · have hs := hsep j hj
    rw [abs_of_neg (sub_neg.mpr (lt_of_isMixedQPFeasible_of_notMem_active hfeas hj))] at hs
    linarith

end Thresholding

section Alg1Recovery

private lemma isSymm_of_posDef {ι : Type*} {P : Matrix ι ι ℝ} (hP : P.PosDef) : P.IsSymm := by
  ext i j; simpa [Matrix.conjTranspose] using congr_fun (congr_fun hP.isHermitian.eq i) j

private lemma extendActiveDual_restrict_eq {ι ιEq ιIneq : Type*} [Fintype ι] [Fintype ιEq]
    [Fintype ιIneq] {P : Matrix ι ι ℝ} {q : ι → ℝ} {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ}
    {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ} {z : ι → ℝ} {lam : ιEq → ℝ} {mu : ιIneq → ℝ}
    (hkkt : IsMixedQPKKT P q A b C d z lam mu) :
    extendActiveDual (mixedQPActiveFinset C d z)
      (restrictActiveDual (mixedQPActiveFinset C d z) mu) = mu := by
  ext j; by_cases hj : j ∈ mixedQPActiveFinset C d z
  · simp [hj]
  · rw [extendActiveDual_of_notMem _ hj, (hkkt.mu_eq_zero_of_notMem_active (by
      rwa [← coe_mixedQPActiveFinset, Finset.mem_coe])).symm]

variable {Θ ι ιEq ιIneq : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype ι]
  [Fintype ιEq] [Fintype ιIneq] [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq]

/-- **Single-factorization recovery of Algorithm 1 (`alg:qp_diff`)** from an exact primal
nondegenerate KKT point `z₀`. -/
theorem alg1_recovery_of_exact_primal {P₀ : Matrix ι ι ℝ} {q₀ : ι → ℝ} {A₀ : Matrix ιEq ι ℝ}
    {b₀ : ιEq → ℝ} {C₀ : Matrix ιIneq ι ℝ} {d₀ : ιIneq → ℝ} {z₀ : ι → ℝ} {lam₀ : ιEq → ℝ}
    {mu₀ : ιIneq → ℝ} {epsJ : ℝ}
    (hnd : IsNondegenerateMixedQPKKT P₀ q₀ A₀ b₀ C₀ d₀ z₀ lam₀ mu₀) (heps : 0 ≤ epsJ)
    (hsep : ∀ j, j ∉ mixedQPActiveSet C₀ d₀ z₀ → (C₀ *ᵥ z₀) j - d₀ j < -epsJ)
    (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
    (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ)) :
    let J := thresholdActiveSet C₀ d₀ z₀ epsJ; let J₀ := mixedQPActiveFinset C₀ d₀ z₀
    let K := reducedKKTMatrix P₀ A₀ C₀ J; let ζHat := K⁻¹ *ᵥ reducedKKTRhs q₀ b₀ d₀ J
    let dζHat := fun v : Θ ↦ K⁻¹ *ᵥ (reducedKKTRhs (dq v) (db v) (dd v) J -
      reducedKKTMatrix (dP v) (dA v) (dC v) J *ᵥ ζHat)
    J = J₀ ∧ K.IsSymm ∧ IsUnit K ∧ (ζHat ∘ Sum.inl) = z₀ ∧
    (fun i ↦ ζHat (Sum.inr (Sum.inl i))) = lam₀ ∧
    (fun j ↦ ζHat (Sum.inr (Sum.inr j))) = restrictActiveDual J mu₀ ∧
    extendActiveDual J (fun j ↦ ζHat (Sum.inr (Sum.inr j))) = mu₀ ∧
    (∀ v : Θ, dζHat v = mixedQPReducedFDeriv P₀ A₀ C₀ J z₀ lam₀ (restrictActiveDual J mu₀)
        dP dq dA db dC dd v ∧
      (dζHat v ∘ Sum.inl) = mixedQPPrimalFDeriv P₀ A₀ C₀ J₀ z₀ lam₀
        (restrictActiveDual J₀ mu₀) dP dq dA db dC dd v ∧
      (fun i ↦ dζHat v (Sum.inr (Sum.inl i))) = mixedQPLamFDeriv P₀ A₀ C₀ J₀ z₀ lam₀
        (restrictActiveDual J₀ mu₀) dP dq dA db dC dd v ∧
      extendActiveDual J (fun j ↦ dζHat v (Sum.inr (Sum.inr j))) = mixedQPMuFDeriv P₀ A₀ C₀ J₀
        z₀ lam₀ (restrictActiveDual J₀ mu₀) dP dq dA db dC dd v) := by
  intro J J₀ K ζHat dζHat
  have hJ : J = J₀ := thresholdActiveSet_eq_mixedQPActiveFinset_of_margin
    (fun _ ↦ by simp) heps (by simpa using hsep)
  have hunit : IsUnit K := isUnit_reducedKKTMatrix hnd.posDef A₀ C₀ J
    (by simpa [hJ, J₀, coe_mixedQPActiveFinset] using hnd.hasLICQ)
  have hred : IsReducedEqQPKKT P₀ q₀ A₀ b₀ C₀ d₀ J z₀ lam₀ (restrictActiveDual J mu₀) := by
    have hr0 := hnd.isMixedQPKKT.to_reducedEqQPKKT
    change IsReducedEqQPKKT P₀ q₀ A₀ b₀ C₀ d₀ J₀ z₀ lam₀ (restrictActiveDual J₀ mu₀) at hr0
    rwa [← hJ] at hr0
  have hsol : Sum.elim z₀ (Sum.elim lam₀ (restrictActiveDual J mu₀)) = ζHat :=
    (reducedEqQPKKT_iff_inv_mulVec hunit z₀ lam₀ (restrictActiveDual J mu₀)).mp hred
  have hmuJ : (fun j ↦ ζHat (Sum.inr (Sum.inr j))) = restrictActiveDual J mu₀ :=
    funext fun j ↦ congr_fun hsol.symm (Sum.inr (Sum.inr j))
  have hext : extendActiveDual J (fun j ↦ ζHat (Sum.inr (Sum.inr j))) = mu₀ := by
    rw [hmuJ]; have h0 := extendActiveDual_restrict_eq hnd.isMixedQPKKT
    change extendActiveDual J₀ (restrictActiveDual J₀ mu₀) = mu₀ at h0; rwa [← hJ] at h0
  refine ⟨hJ, isSymm_reducedKKTMatrix (isSymm_of_posDef hnd.posDef) A₀ C₀ J, hunit,
    funext fun i ↦ congr_fun hsol.symm (Sum.inl i),
    funext fun i ↦ congr_fun hsol.symm (Sum.inr (Sum.inl i)), hmuJ, hext, fun v ↦ ?_⟩
  have hd : dζHat v = mixedQPReducedFDeriv P₀ A₀ C₀ J z₀ lam₀ (restrictActiveDual J mu₀)
      dP dq dA db dC dd v := by simp only [dζHat, K, mixedQPReducedFDeriv_apply, hsol]
  have hblk : ∀ J', J = J' →
      (dζHat v ∘ Sum.inl) = mixedQPPrimalFDeriv P₀ A₀ C₀ J' z₀ lam₀
        (restrictActiveDual J' mu₀) dP dq dA db dC dd v ∧
      (fun i ↦ dζHat v (Sum.inr (Sum.inl i))) = mixedQPLamFDeriv P₀ A₀ C₀ J' z₀ lam₀
        (restrictActiveDual J' mu₀) dP dq dA db dC dd v ∧
      extendActiveDual J (fun j ↦ dζHat v (Sum.inr (Sum.inr j))) = mixedQPMuFDeriv P₀ A₀ C₀ J'
        z₀ lam₀ (restrictActiveDual J' mu₀) dP dq dA db dC dd v := by
    rintro J' rfl; refine ⟨funext fun _ ↦ by rw [Function.comp_apply, hd,
      mixedQPPrimalFDeriv_apply], funext fun _ ↦ by rw [hd, mixedQPLamFDeriv_apply], ?_⟩
    rw [mixedQPMuFDeriv_apply]; congr 1; ext j; rw [hd, mixedQPMuJFDeriv_apply]
  exact ⟨hd, hblk J₀ hJ⟩

/-- **Parametric strict Fréchet differentiability via Algorithm 1** (`alg:qp_diff` Step 5). -/
theorem alg1_hasStrictFDerivAt_of_exact_primal [CompleteSpace Θ] {P : Θ → Matrix ι ι ℝ}
    {q : Θ → (ι → ℝ)} {A : Θ → Matrix ιEq ι ℝ} {b : Θ → (ιEq → ℝ)}
    {C : Θ → Matrix ιIneq ι ℝ} {d : Θ → (ιIneq → ℝ)} {θ₀ : Θ} {z₀ : ι → ℝ} {lam₀ : ιEq → ℝ}
    {mu₀ : ιIneq → ℝ} {epsJ : ℝ} {dP : Θ →L[ℝ] Matrix ι ι ℝ} {dq : Θ →L[ℝ] (ι → ℝ)}
    {dA : Θ →L[ℝ] Matrix ιEq ι ℝ} {db : Θ →L[ℝ] (ιEq → ℝ)} {dC : Θ →L[ℝ] Matrix ιIneq ι ℝ}
    {dd : Θ →L[ℝ] (ιIneq → ℝ)}
    (hnd : IsNondegenerateMixedQPKKT (P θ₀) (q θ₀) (A θ₀) (b θ₀) (C θ₀) (d θ₀) z₀ lam₀ mu₀)
    (hsym : ∀ᶠ θ in 𝓝 θ₀, (P θ).IsSymm) (hP : HasStrictFDerivAt P dP θ₀)
    (hq : HasStrictFDerivAt q dq θ₀) (hA : HasStrictFDerivAt A dA θ₀)
    (hb : HasStrictFDerivAt b db θ₀) (hC : HasStrictFDerivAt C dC θ₀)
    (hd : HasStrictFDerivAt d dd θ₀) (heps : 0 ≤ epsJ)
    (hsep : ∀ j, j ∉ mixedQPActiveSet (C θ₀) (d θ₀) z₀ → (C θ₀ *ᵥ z₀) j - d θ₀ j < -epsJ) :
    let J := thresholdActiveSet (C θ₀) (d θ₀) z₀ epsJ; let muJ₀ := restrictActiveDual J mu₀
    ∃ (zStar : Θ → (ι → ℝ)) (lamStar : Θ → (ιEq → ℝ)) (muStar : Θ → (ιIneq → ℝ)),
      zStar θ₀ = z₀ ∧ lamStar θ₀ = lam₀ ∧ muStar θ₀ = mu₀ ∧
      (∀ᶠ θ in 𝓝 θ₀, zStar θ = mixedQPMinimizer (P θ) (q θ) (A θ) (b θ) (C θ) (d θ)) ∧
      HasStrictFDerivAt zStar
        (mixedQPPrimalFDeriv (P θ₀) (A θ₀) (C θ₀) J z₀ lam₀ muJ₀ dP dq dA db dC dd) θ₀ ∧
      HasStrictFDerivAt lamStar
        (mixedQPLamFDeriv (P θ₀) (A θ₀) (C θ₀) J z₀ lam₀ muJ₀ dP dq dA db dC dd) θ₀ ∧
      HasStrictFDerivAt muStar
        (mixedQPMuFDeriv (P θ₀) (A θ₀) (C θ₀) J z₀ lam₀ muJ₀ dP dq dA db dC dd) θ₀ ∧
      HasStrictFDerivAt (fun θ ↦ mixedQPMinimizer (P θ) (q θ) (A θ) (b θ) (C θ) (d θ))
        (mixedQPPrimalFDeriv (P θ₀) (A θ₀) (C θ₀) J z₀ lam₀ muJ₀ dP dq dA db dC dd) θ₀ := by
  intro J muJ₀
  have hJ : J = mixedQPActiveFinset (C θ₀) (d θ₀) z₀ :=
    (alg1_recovery_of_exact_primal hnd heps hsep dP dq dA db dC dd).1
  obtain ⟨zStar, lamStar, muStar, hz₀, hlam₀, hmu₀, hloc, _, hz_s, hlam_s, hmu_s⟩ :=
    exists_eventually_reducedEq_equiv_and_explicit_soln hnd hsym hP hq hA hb hC hd
  refine ⟨zStar, lamStar, muStar, hz₀, hlam₀, hmu₀, hloc.mono fun _ hθ ↦ hθ.2.2.1, ?_⟩
  dsimp only [muJ₀]; rw [hJ]
  exact ⟨hz_s, hlam_s, hmu_s, hasStrictFDerivAt_mixedQPMinimizer hnd hsym hP hq hA hb hC hd⟩

/-- **Algorithm 1 recovery from an approximate black-box primal iterate `zHat`**
(`alg:qp_diff`, `sections/method.tex:97,102-162`): if `‖C₀ *ᵥ (zHat - z₀)‖ ≤ eta ≤ epsJ` and
every inactive constraint has slack `> epsJ + eta`, thresholding at `zHat` recovers the exact
active set `J₀`, exact dual multipliers `(lam₀, mu₀)`, and exact derivative
`mixedQPReducedFDeriv`. -/
theorem alg1_recovery_of_approx_primal {P₀ : Matrix ι ι ℝ} {q₀ : ι → ℝ} {A₀ : Matrix ιEq ι ℝ}
    {b₀ : ιEq → ℝ} {C₀ : Matrix ιIneq ι ℝ} {d₀ : ιIneq → ℝ} {z₀ zHat : ι → ℝ} {lam₀ : ιEq → ℝ}
    {mu₀ : ιIneq → ℝ} {epsJ eta : ℝ}
    (hnd : IsNondegenerateMixedQPKKT P₀ q₀ A₀ b₀ C₀ d₀ z₀ lam₀ mu₀)
    (hnorm : ‖C₀ *ᵥ (zHat - z₀)‖ ≤ eta) (heta : eta ≤ epsJ)
    (hsep : ∀ j, j ∉ mixedQPActiveSet C₀ d₀ z₀ → epsJ + eta < |(C₀ *ᵥ z₀) j - d₀ j|)
    (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
    (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ)) :
    let J := thresholdActiveSet C₀ d₀ zHat epsJ; let J₀ := mixedQPActiveFinset C₀ d₀ z₀
    let K := reducedKKTMatrix P₀ A₀ C₀ J; let ζHat := K⁻¹ *ᵥ reducedKKTRhs q₀ b₀ d₀ J
    let dζHat := fun v : Θ ↦ K⁻¹ *ᵥ (reducedKKTRhs (dq v) (db v) (dd v) J -
      reducedKKTMatrix (dP v) (dA v) (dC v) J *ᵥ ζHat)
    J = J₀ ∧ K.IsSymm ∧ IsUnit K ∧ (ζHat ∘ Sum.inl) = z₀ ∧
    (fun i ↦ ζHat (Sum.inr (Sum.inl i))) = lam₀ ∧
    (fun j ↦ ζHat (Sum.inr (Sum.inr j))) = restrictActiveDual J mu₀ ∧
    extendActiveDual J (fun j ↦ ζHat (Sum.inr (Sum.inr j))) = mu₀ ∧
    (∀ v : Θ, dζHat v = mixedQPReducedFDeriv P₀ A₀ C₀ J z₀ lam₀ (restrictActiveDual J mu₀)
        dP dq dA db dC dd v ∧
      (dζHat v ∘ Sum.inl) = mixedQPPrimalFDeriv P₀ A₀ C₀ J₀ z₀ lam₀
        (restrictActiveDual J₀ mu₀) dP dq dA db dC dd v ∧
      (fun i ↦ dζHat v (Sum.inr (Sum.inl i))) = mixedQPLamFDeriv P₀ A₀ C₀ J₀ z₀ lam₀
        (restrictActiveDual J₀ mu₀) dP dq dA db dC dd v ∧
      extendActiveDual J (fun j ↦ dζHat v (Sum.inr (Sum.inr j))) = mixedQPMuFDeriv P₀ A₀ C₀ J₀
        z₀ lam₀ (restrictActiveDual J₀ mu₀) dP dq dA db dC dd v) := by
  intro J J₀ K ζHat dζHat
  have heta0 : 0 ≤ eta := (norm_nonneg (C₀ *ᵥ (zHat - z₀))).trans hnorm
  have heps0 : 0 ≤ epsJ := heta0.trans heta
  have hJ : J = J₀ := thresholdActiveSet_eq_mixedQPActiveFinset_of_norm
    hnd.isMixedQPKKT.feasible hnorm heta hsep
  have hsep_ex : ∀ j, j ∉ mixedQPActiveSet C₀ d₀ z₀ → (C₀ *ᵥ z₀) j - d₀ j < -epsJ := fun j hj ↦ by
    have hs := hsep j hj
    rw [abs_of_neg (sub_neg.mpr (lt_of_isMixedQPFeasible_of_notMem_active
      hnd.isMixedQPKKT.feasible hj))] at hs
    linarith
  have h0 := alg1_recovery_of_exact_primal hnd heps0 hsep_ex dP dq dA db dC dd
  have hJ_eq : J = thresholdActiveSet C₀ d₀ z₀ epsJ :=
    hJ.trans (thresholdActiveSet_eq_mixedQPActiveFinset_of_margin
      (fun _ ↦ by simp) heps0 (by simpa using hsep_ex)).symm
  have hmain : ∀ J' : Finset ιIneq, J' = thresholdActiveSet C₀ d₀ z₀ epsJ →
      let K' := reducedKKTMatrix P₀ A₀ C₀ J'; let ζ' := K'⁻¹ *ᵥ reducedKKTRhs q₀ b₀ d₀ J'
      let dζ' := fun v : Θ ↦ K'⁻¹ *ᵥ (reducedKKTRhs (dq v) (db v) (dd v) J' -
        reducedKKTMatrix (dP v) (dA v) (dC v) J' *ᵥ ζ')
      J' = J₀ ∧ K'.IsSymm ∧ IsUnit K' ∧ (ζ' ∘ Sum.inl) = z₀ ∧
      (fun i ↦ ζ' (Sum.inr (Sum.inl i))) = lam₀ ∧
      (fun j ↦ ζ' (Sum.inr (Sum.inr j))) = restrictActiveDual J' mu₀ ∧
      extendActiveDual J' (fun j ↦ ζ' (Sum.inr (Sum.inr j))) = mu₀ ∧
      (∀ v : Θ, dζ' v = mixedQPReducedFDeriv P₀ A₀ C₀ J' z₀ lam₀ (restrictActiveDual J' mu₀)
          dP dq dA db dC dd v ∧
        (dζ' v ∘ Sum.inl) = mixedQPPrimalFDeriv P₀ A₀ C₀ J₀ z₀ lam₀
          (restrictActiveDual J₀ mu₀) dP dq dA db dC dd v ∧
        (fun i ↦ dζ' v (Sum.inr (Sum.inl i))) = mixedQPLamFDeriv P₀ A₀ C₀ J₀ z₀ lam₀
          (restrictActiveDual J₀ mu₀) dP dq dA db dC dd v ∧
        extendActiveDual J' (fun j ↦ dζ' v (Sum.inr (Sum.inr j))) = mixedQPMuFDeriv P₀ A₀ C₀ J₀
          z₀ lam₀ (restrictActiveDual J₀ mu₀) dP dq dA db dC dd v) := by
    rintro J' rfl; exact h0
  exact hmain J hJ_eq

end Alg1Recovery

section ActiveSetRefinement

/-- Monotonicity of subset LICQ under inclusion `J ⊆ J'` (`sections/appendix.tex:223`). -/
theorem hasMixedQPSubsetLICQ_of_subset {ι ιEq ιIneq : Type*} {A : Matrix ιEq ι ℝ}
    {C : Matrix ιIneq ι ℝ} {J J' : Finset ιIneq} (hsub : J ⊆ J')
    (hlicq : HasMixedQPSubsetLICQ A C (J' : Set ιIneq)) :
    HasMixedQPSubsetLICQ A C (J : Set ιIneq) := by
  rw [hasMixedQPSubsetLICQ_iff] at hlicq ⊢
  convert hlicq.comp (Sum.map id fun j : ↥(J : Set ιIneq) ↦ (⟨j.1, hsub j.2⟩ : ↥(J' : Set ιIneq)))
    (fun a b hab ↦ by rcases a with i | j <;> rcases b with i' | j' <;> simp_all)
  ext (i | j) <;> rfl

/-- Enlarging `J` to `J'` along active constraints preserves reduced-KKT optimality and
invertibility of `K_{J'}` (`sections/appendix.tex:223`). -/
theorem isReducedEqQPKKT_of_subset_active {ι ιEq ιIneq : Type*} [Fintype ι] [Fintype ιEq]
    [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq] {P : Matrix ι ι ℝ} (hP : P.PosDef)
    {q : ι → ℝ} {A : Matrix ιEq ι ℝ} {b : ιEq → ℝ} {C : Matrix ιIneq ι ℝ} {d : ιIneq → ℝ}
    {J J' : Finset ιIneq} (hsub : J ⊆ J') (hlicq' : HasMixedQPSubsetLICQ A C (J' : Set ιIneq))
    {z : ι → ℝ} {lam : ιEq → ℝ} {muJ : ↥J → ℝ}
    (hkkt : IsReducedEqQPKKT P q A b C d J z lam muJ) (hact : ∀ j ∈ J', (C *ᵥ z) j = d j) :
    let muJ' : ↥J' → ℝ := fun j ↦ if hj : j.1 ∈ J then muJ ⟨j.1, hj⟩ else 0
    IsUnit (reducedKKTMatrix P A C J') ∧ IsReducedEqQPKKT P q A b C d J' z lam muJ' ∧
      Sum.elim z (Sum.elim lam muJ') =
        (reducedKKTMatrix P A C J')⁻¹ *ᵥ reducedKKTRhs q b d J' := by
  intro muJ'
  have hunit' := isUnit_reducedKKTMatrix hP A C J' hlicq'
  have hsum : (activeSubmatrix C J')ᵀ *ᵥ muJ' = (activeSubmatrix C J)ᵀ *ᵥ muJ := by
    ext k; simp only [mulVec, dotProduct, transpose_apply, activeSubmatrix_apply]
    have hz : ∑ j ∈ J'.filter (· ∉ J), C j k * (if hj : j ∈ J then muJ ⟨j, hj⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
    rw [Finset.sum_coe_sort J' fun j ↦ C j k * (if hj : j ∈ J then muJ ⟨j, hj⟩ else 0),
      ← Finset.sum_filter_add_sum_filter_not J' (· ∈ J), hz, add_zero, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.mpr hsub,
      ← Finset.sum_coe_sort J fun j ↦ C j k * (if hj : j ∈ J then muJ ⟨j, hj⟩ else 0)]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
  have hkkt' : IsReducedEqQPKKT P q A b C d J' z lam muJ' := isReducedEqQPKKT_iff.mpr
    ⟨isReducedEqQPFeasible_iff.mpr
      ⟨(isReducedEqQPFeasible_iff.mp (isReducedEqQPKKT_iff.mp hkkt).1).1, fun j ↦ hact j.1 j.2⟩,
      by rw [hsum]; exact (isReducedEqQPKKT_iff.mp hkkt).2⟩
  exact ⟨hunit', hkkt', (reducedEqQPKKT_iff_inv_mulVec hunit' z lam muJ').mp hkkt'⟩

end ActiveSetRefinement

section RowNormalization

/-- Row-scaled matrix `(rowScaleMatrix w M) i k = w i * M i k` (`sections/appendix.tex:206`). -/
def rowScaleMatrix {ι κ : Type*} (w : κ → ℝ) (M : Matrix κ ι ℝ) : Matrix κ ι ℝ :=
  Matrix.of fun i k ↦ w i * M i k

lemma rowScaleMatrix_def {ι κ : Type*} (w : κ → ℝ) (M : Matrix κ ι ℝ) :
    rowScaleMatrix w M = Matrix.of fun i k ↦ w i * M i k := by rfl

@[simp, grind =] lemma rowScaleMatrix_apply {ι κ : Type*} (w : κ → ℝ) (M : Matrix κ ι ℝ)
    (i : κ) (k : ι) : rowScaleMatrix w M i k = w i * M i k := by rfl

/-- Row-scaled vector `rowScaleVec w v i = w i * v i` (`sections/appendix.tex:206`). -/
def rowScaleVec {κ : Type*} (w v : κ → ℝ) : κ → ℝ := fun i ↦ w i * v i

lemma rowScaleVec_def {κ : Type*} (w v : κ → ℝ) : rowScaleVec w v = fun i ↦ w i * v i := by rfl

@[simp, grind =] lemma rowScaleVec_apply {κ : Type*} (w v : κ → ℝ) (i : κ) :
    rowScaleVec w v i = w i * v i := by rfl

private lemma rowScaleMatrix_mulVec_apply {ι κ : Type*} [Fintype ι] (w : κ → ℝ)
    (M : Matrix κ ι ℝ) (z : ι → ℝ) (i : κ) :
    (rowScaleMatrix w M *ᵥ z) i = w i * (M *ᵥ z) i := by
  simp [mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- Positive row scaling of constraints preserves `IsMixedQPFeasible`, `IsMixedQPPrimalOpt`,
`mixedQPActiveSet`, and `mixedQPMinimizer` (`sections/appendix.tex:206`). -/
theorem rowScale_qp_invariance {ι ιEq ιIneq : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (q : ι → ℝ)
    (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ) (d : ιIneq → ℝ)
    (wEq : ιEq → ℝ) (wIneq : ιIneq → ℝ) (hwEq : ∀ i, 0 < wEq i) (hwIneq : ∀ j, 0 < wIneq j) :
    (∀ z, IsMixedQPFeasible (rowScaleMatrix wEq A) (rowScaleVec wEq b)
        (rowScaleMatrix wIneq C) (rowScaleVec wIneq d) z ↔ IsMixedQPFeasible A b C d z) ∧
    (∀ z, IsMixedQPPrimalOpt P q (rowScaleMatrix wEq A) (rowScaleVec wEq b)
        (rowScaleMatrix wIneq C) (rowScaleVec wIneq d) z ↔ IsMixedQPPrimalOpt P q A b C d z) ∧
    (∀ z, mixedQPActiveSet (rowScaleMatrix wIneq C) (rowScaleVec wIneq d) z =
        mixedQPActiveSet C d z) ∧
    mixedQPMinimizer P q (rowScaleMatrix wEq A) (rowScaleVec wEq b)
        (rowScaleMatrix wIneq C) (rowScaleVec wIneq d) = mixedQPMinimizer P q A b C d := by
  have hfeas : ∀ z, IsMixedQPFeasible (rowScaleMatrix wEq A) (rowScaleVec wEq b)
      (rowScaleMatrix wIneq C) (rowScaleVec wIneq d) z ↔ IsMixedQPFeasible A b C d z := by
    intro z; simp only [isMixedQPFeasible_iff, Optimization.isQPFeasible_iff, funext_iff,
      rowScaleMatrix_mulVec_apply, rowScaleVec_apply]
    exact and_congr (forall_congr' fun i ↦ mul_right_inj' (hwEq i).ne')
      (forall_congr' fun j ↦ mul_le_mul_iff_right₀ (hwIneq j))
  have hopt : ∀ z, IsMixedQPPrimalOpt P q (rowScaleMatrix wEq A) (rowScaleVec wEq b)
      (rowScaleMatrix wIneq C) (rowScaleVec wIneq d) z ↔ IsMixedQPPrimalOpt P q A b C d z := by
    intro z; simp only [isMixedQPPrimalOpt_iff, hfeas]
  have hact : ∀ z, mixedQPActiveSet (rowScaleMatrix wIneq C) (rowScaleVec wIneq d) z =
      mixedQPActiveSet C d z := by
    intro z; ext j
    simp only [mem_mixedQPActiveSet_iff, rowScaleMatrix_mulVec_apply, rowScaleVec_apply]
    exact mul_right_inj' (hwIneq j).ne'
  refine ⟨hfeas, hopt, hact, ?_⟩
  by_cases hP : P.PosDef
  · by_cases hf : ∃ z₀, IsMixedQPFeasible A b C d z₀
    · have hf' : ∃ z₀, IsMixedQPFeasible (rowScaleMatrix wEq A) (rowScaleVec wEq b)
          (rowScaleMatrix wIneq C) (rowScaleVec wIneq d) z₀ :=
        hf.imp fun z₀ hz₀ ↦ (hfeas z₀).mpr hz₀
      exact eq_mixedQPMinimizer_of_isMixedQPPrimalOpt hP
        ((hopt _).mp (isMixedQPPrimalOpt_mixedQPMinimizer hP q hf'))
    · have hinf' : ¬ ∃ z₀, IsMixedQPFeasible (rowScaleMatrix wEq A) (rowScaleVec wEq b)
          (rowScaleMatrix wIneq C) (rowScaleVec wIneq d) z₀ :=
        fun ⟨z₀, hz₀⟩ ↦ hf ⟨z₀, (hfeas z₀).mp hz₀⟩
      rw [mixedQPMinimizer_of_infeasible _ _ hinf', mixedQPMinimizer_of_infeasible _ _ hf]
  · rw [mixedQPMinimizer_of_not_posDef hP, mixedQPMinimizer_of_not_posDef hP]

/-- Positive row scaling preserves `IsMixedQPKKT` (with multipliers `lam i / wEq i`,
`mu j / wIneq j`), `HasMixedQPActiveLICQ`, and `IsNondegenerateMixedQPKKT`. -/
theorem rowScale_kkt_invariance {ι ιEq ιIneq : Type*} [Fintype ι] [Fintype ιEq] [Fintype ιIneq]
    (P : Matrix ι ι ℝ) (q : ι → ℝ) (A : Matrix ιEq ι ℝ) (b : ιEq → ℝ) (C : Matrix ιIneq ι ℝ)
    (d : ιIneq → ℝ) (wEq : ιEq → ℝ) (wIneq : ιIneq → ℝ)
    (hwEq : ∀ i, 0 < wEq i) (hwIneq : ∀ j, 0 < wIneq j) (z : ι → ℝ)
    (lam : ιEq → ℝ) (mu : ιIneq → ℝ) :
    (IsMixedQPKKT P q (rowScaleMatrix wEq A) (rowScaleVec wEq b) (rowScaleMatrix wIneq C)
        (rowScaleVec wIneq d) z (fun i ↦ lam i / wEq i) (fun j ↦ mu j / wIneq j) ↔
      IsMixedQPKKT P q A b C d z lam mu) ∧
    (HasMixedQPActiveLICQ (rowScaleMatrix wEq A) (rowScaleMatrix wIneq C) (rowScaleVec wIneq d) z ↔
      HasMixedQPActiveLICQ A C d z) ∧
    (IsNondegenerateMixedQPKKT P q (rowScaleMatrix wEq A) (rowScaleVec wEq b)
        (rowScaleMatrix wIneq C) (rowScaleVec wIneq d) z (fun i ↦ lam i / wEq i)
        (fun j ↦ mu j / wIneq j) ↔ IsNondegenerateMixedQPKKT P q A b C d z lam mu) := by
  obtain ⟨hfeas, _, hact, _⟩ := rowScale_qp_invariance P q A b C d wEq wIneq hwEq hwIneq
  have htrA : (rowScaleMatrix wEq A)ᵀ *ᵥ (fun i ↦ lam i / wEq i) = Aᵀ *ᵥ lam := by
    ext k; simp only [mulVec, dotProduct, transpose_apply, rowScaleMatrix_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp [(hwEq i).ne']
  have htrC : (rowScaleMatrix wIneq C)ᵀ *ᵥ (fun j ↦ mu j / wIneq j) = Cᵀ *ᵥ mu := by
    ext k; simp only [mulVec, dotProduct, transpose_apply, rowScaleMatrix_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by field_simp [(hwIneq j).ne']
  have hkkt : IsMixedQPKKT P q (rowScaleMatrix wEq A) (rowScaleVec wEq b)
      (rowScaleMatrix wIneq C) (rowScaleVec wIneq d) z (fun i ↦ lam i / wEq i)
      (fun j ↦ mu j / wIneq j) ↔ IsMixedQPKKT P q A b C d z lam mu := by
    simp only [isMixedQPKKT_iff, hfeas z, htrA, htrC, rowScaleMatrix_mulVec_apply,
      rowScaleVec_apply]
    refine and_congr_right fun _ ↦ and_congr
      (forall_congr' fun j ↦ div_nonneg_iff.trans
        ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ absurd h2.2 (not_le_of_gt (hwIneq j))),
         fun h ↦ Or.inl ⟨h, (hwIneq j).le⟩⟩)
      (and_congr_left fun _ ↦ forall_congr' fun j ↦ by
        rw [← mul_sub, show (mu j / wIneq j) * (wIneq j * ((C *ᵥ z) j - d j)) =
          mu j * ((C *ᵥ z) j - d j) by rw [← mul_assoc, div_mul_cancel₀ _ (hwIneq j).ne']])
  have hlicq : HasMixedQPActiveLICQ (rowScaleMatrix wEq A) (rowScaleMatrix wIneq C)
      (rowScaleVec wIneq d) z ↔ HasMixedQPActiveLICQ A C d z := by
    rw [hasMixedQPActiveLICQ_iff_forall_transpose_mulVec,
      hasMixedQPActiveLICQ_iff_forall_transpose_mulVec]
    have hactz := hact z
    constructor
    · intro h lam' mu' hzero hstat
      have hstat' : (rowScaleMatrix wEq A)ᵀ *ᵥ (fun i ↦ lam' i / wEq i) +
          (rowScaleMatrix wIneq C)ᵀ *ᵥ (fun j ↦ mu' j / wIneq j) = 0 := by
        convert hstat using 1
        congr 1 <;> ext k <;> simp only [mulVec, dotProduct, transpose_apply,
          rowScaleMatrix_apply] <;> exact Finset.sum_congr rfl fun r _ ↦ by
            field_simp [by first | exact (hwEq r).ne' | exact (hwIneq r).ne']
      have hzero' : ∀ j, j ∉ mixedQPActiveSet (rowScaleMatrix wIneq C) (rowScaleVec wIneq d) z →
          mu' j / wIneq j = 0 := fun j hj ↦ by rw [hzero j (hactz ▸ hj), zero_div]
      obtain ⟨hL, hM⟩ := h _ _ hzero' hstat'
      exact ⟨funext fun i ↦ (div_eq_zero_iff.mp (congr_fun hL i)).resolve_right (hwEq i).ne',
        funext fun j ↦ (div_eq_zero_iff.mp (congr_fun hM j)).resolve_right (hwIneq j).ne'⟩
    · intro h lam' mu' hzero hstat
      have hstat' : Aᵀ *ᵥ (fun i ↦ wEq i * lam' i) + Cᵀ *ᵥ (fun j ↦ wIneq j * mu' j) = 0 := by
        convert hstat using 1
        congr 1 <;> ext k <;> simp only [mulVec, dotProduct, transpose_apply,
          rowScaleMatrix_apply] <;> exact Finset.sum_congr rfl fun r _ ↦ by ring
      have hzero' : ∀ j, j ∉ mixedQPActiveSet C d z → wIneq j * mu' j = 0 := fun j hj ↦ by
        rw [hzero j (hactz.symm ▸ hj), mul_zero]
      obtain ⟨hL, hM⟩ := h _ _ hzero' hstat'
      exact ⟨funext fun i ↦ (mul_eq_zero.mp (congr_fun hL i)).resolve_left (hwEq i).ne',
        funext fun j ↦ (mul_eq_zero.mp (congr_fun hM j)).resolve_left (hwIneq j).ne'⟩
  have hsc : HasMixedQPStrictComplementarity (rowScaleMatrix wIneq C) (rowScaleVec wIneq d) z
        (fun j ↦ mu j / wIneq j) ↔ HasMixedQPStrictComplementarity C d z mu := by
    simp only [hasMixedQPStrictComplementarity_iff, hact z]
    exact forall₂_congr fun j _ ↦ div_pos_iff.trans
      ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ absurd h2.2 (not_lt_of_gt (hwIneq j))),
       fun h ↦ Or.inl ⟨h, hwIneq j⟩⟩
  refine ⟨hkkt, hlicq, ?_⟩
  simp only [isNondegenerateMixedQPKKT_iff, hkkt, hlicq, hsc]

/-- Row normalization by Euclidean row norm makes the scaled residual equal to the scale-invariant
Euclidean distance `|(C *ᵥ z) j - d j| / ‖C j‖₂` to the hyperplane (`sections/appendix.tex:206`). -/
theorem rowNormalized_residual_eq_distance {ι κ : Type*} [Fintype ι] (C : Matrix κ ι ℝ)
    (d : κ → ℝ) (z : ι → ℝ) (j : κ) :
    let w : κ → ℝ := fun r ↦ ‖(EuclideanSpace.equiv ι ℝ).symm (C r)‖⁻¹
    |(rowScaleMatrix w C *ᵥ z) j - rowScaleVec w d j| =
      |(C *ᵥ z) j - d j| / ‖(EuclideanSpace.equiv ι ℝ).symm (C j)‖ := by
  intro w
  rw [rowScaleMatrix_mulVec_apply, rowScaleVec_apply, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_eq_div]

end RowNormalization

end Algorithm1

/-! ### 2. Appendix C Backpropagation (`eqn:backpropv`–`eqn:backprop_eqs`) -/

section Backpropagation

section AdjointVecs
variable {ι ιEq ιIneq : Type*} [Fintype ι] [Fintype ιEq]
  [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq]

/-- Symmetry of `(reducedKKTMatrix P A C J)⁻¹` when `P` is symmetric (`appendix.tex:171`). -/
theorem transpose_inv_reducedKKTMatrix {P : Matrix ι ι ℝ} (hP : P.IsSymm)
    (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ) (J : Finset ιIneq) :
    ((reducedKKTMatrix P A C J)⁻¹)ᵀ = (reducedKKTMatrix P A C J)⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, (isSymm_reducedKKTMatrix hP A C J).eq]

/-- Adjoint right-hand side vector `∇_{v_J} ℓ = K_J⁻¹ *ᵥ gζ` (`eqn:backpropv`). -/
noncomputable def adjointRhs (P : Matrix ι ι ℝ) (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ)
    (J : Finset ιIneq) (gζ : ι ⊕ (ιEq ⊕ ↥J) → ℝ) : ι ⊕ (ιEq ⊕ ↥J) → ℝ :=
  (reducedKKTMatrix P A C J)⁻¹ *ᵥ gζ
lemma adjointRhs_def (P : Matrix ι ι ℝ) (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ)
    (J : Finset ιIneq) (gζ : ι ⊕ (ιEq ⊕ ↥J) → ℝ) :
    adjointRhs P A C J gζ = (reducedKKTMatrix P A C J)⁻¹ *ᵥ gζ := by rfl
@[simp, grind =] lemma adjointRhs_apply (P : Matrix ι ι ℝ) (A : Matrix ιEq ι ℝ)
    (C : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (gζ : ι ⊕ (ιEq ⊕ ↥J) → ℝ)
    (s : ι ⊕ (ιEq ⊕ ↥J)) : adjointRhs P A C J gζ s = ((reducedKKTMatrix P A C J)⁻¹ *ᵥ gζ) s := by
  rfl

/-- Simplification of `eqn:backpropv` under symmetry of `P`: `(K_J⁻¹)ᵀ *ᵥ gζ = K_J⁻¹ *ᵥ gζ`. -/
theorem transpose_inv_reducedKKTMatrix_mulVec {P : Matrix ι ι ℝ} (hP : P.IsSymm)
    (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (gζ : ι ⊕ (ιEq ⊕ ↥J) → ℝ) :
    ((reducedKKTMatrix P A C J)⁻¹)ᵀ *ᵥ gζ = adjointRhs P A C J gζ := by
  rw [transpose_inv_reducedKKTMatrix hP A C J, adjointRhs_def]

/-- Adjoint Jacobian-vector product identity (`eqn:backpropv`). -/
theorem dotProduct_inv_mulVec_eq_dotProduct_adjointRhs {P : Matrix ι ι ℝ} (hP : P.IsSymm)
    (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (gζ w : ι ⊕ (ιEq ⊕ ↥J) → ℝ) :
    gζ ⬝ᵥ ((reducedKKTMatrix P A C J)⁻¹ *ᵥ w) = adjointRhs P A C J gζ ⬝ᵥ w := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    transpose_inv_reducedKKTMatrix_mulVec hP A C J gζ]

/-- Reduced KKT matrix gradient `∇_{K_J} ℓ = -∇_{v_J} ℓ * ζ₀ᵀ` (`sections/appendix.tex:169`). -/
noncomputable def backpropGradK (P : Matrix ι ι ℝ) (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ)
    (J : Finset ιIneq) (gζ : ι ⊕ (ιEq ⊕ ↥J) → ℝ) (z : ι → ℝ) (lam : ιEq → ℝ) (muJ : ↥J → ℝ) :
    Matrix (ι ⊕ (ιEq ⊕ ↥J)) (ι ⊕ (ιEq ⊕ ↥J)) ℝ :=
  Matrix.vecMulVec (-adjointRhs P A C J gζ) (Sum.elim z (Sum.elim lam muJ))
lemma backpropGradK_def (P : Matrix ι ι ℝ) (A : Matrix ιEq ι ℝ) (C : Matrix ιIneq ι ℝ)
    (J : Finset ιIneq) (gζ : ι ⊕ (ιEq ⊕ ↥J) → ℝ) (z : ι → ℝ) (lam : ιEq → ℝ) (muJ : ↥J → ℝ) :
    backpropGradK P A C J gζ z lam muJ =
      Matrix.vecMulVec (-adjointRhs P A C J gζ) (Sum.elim z (Sum.elim lam muJ)) := by rfl
@[simp, grind =] lemma backpropGradK_apply (P : Matrix ι ι ℝ) (A : Matrix ιEq ι ℝ)
    (C : Matrix ιIneq ι ℝ) (J : Finset ιIneq) (gζ : ι ⊕ (ιEq ⊕ ↥J) → ℝ) (z : ι → ℝ)
    (lam : ιEq → ℝ) (muJ : ↥J → ℝ) (r c : ι ⊕ (ιEq ⊕ ↥J)) :
    backpropGradK P A C J gζ z lam muJ r c =
      -adjointRhs P A C J gζ r * Sum.elim z (Sum.elim lam muJ) c := by rfl

end AdjointVecs

section ParameterGradients
variable {ι ιEq ιIneq : Type*} {J : Finset ιIneq}

section AdjointBlocks
variable (w : ι ⊕ (ιEq ⊕ ↥J) → ℝ)
/-- Negated primal adjoint block `d_z = -(∇_{v_J} ℓ)_z` (`sections/appendix.tex:171`). -/
def adjointDz : ι → ℝ := -(w ∘ Sum.inl)
lemma adjointDz_def : adjointDz w = -(w ∘ Sum.inl) := by rfl
@[simp, grind =] lemma adjointDz_apply (i : ι) : adjointDz w i = -w (Sum.inl i) := by rfl
/-- Negated equality-multiplier adjoint block `d_λ = -(∇_{v_J} ℓ)_λ`. -/
def adjointDlam : ιEq → ℝ := fun i ↦ -w (Sum.inr (Sum.inl i))
lemma adjointDlam_def : adjointDlam w = fun i ↦ -w (Sum.inr (Sum.inl i)) := by rfl
@[simp, grind =] lemma adjointDlam_apply (i : ιEq) :
    adjointDlam w i = -w (Sum.inr (Sum.inl i)) := by rfl
/-- Negated active-inequality adjoint block `d_{μ_J} = -(∇_{v_J} ℓ)_{μ_J}`. -/
def adjointDmuJ : ↥J → ℝ := fun j ↦ -w (Sum.inr (Sum.inr j))
lemma adjointDmuJ_def : adjointDmuJ w = fun j ↦ -w (Sum.inr (Sum.inr j)) := by rfl
@[simp, grind =] lemma adjointDmuJ_apply (j : ↥J) :
    adjointDmuJ w j = -w (Sum.inr (Sum.inr j)) := by rfl
end AdjointBlocks

section
variable (dz z : ι → ℝ)
/-- Symmetrized loss gradient `∇_P ℓ = (1/2) (d_z z*ᵀ + z* d_zᵀ)` (`eqn:backprop_eqs`). -/
noncomputable def backpropGradP : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • (Matrix.vecMulVec dz z + Matrix.vecMulVec z dz)
lemma backpropGradP_def :
    backpropGradP dz z = (1 / 2 : ℝ) • (Matrix.vecMulVec dz z + Matrix.vecMulVec z dz) := by rfl
@[simp, grind =] lemma backpropGradP_apply (i k : ι) :
    backpropGradP dz z i k = (1 / 2 : ℝ) * (dz i * z k + z i * dz k) := by rfl
/-- Symmetry of `backpropGradP dz z` (`sections/appendix.tex:177`). -/
theorem isSymm_backpropGradP : (backpropGradP dz z).IsSymm := by
  ext i k; simp only [Matrix.transpose_apply, backpropGradP_apply]; ring
end

/-- Loss gradient `∇_q ℓ = d_z` (`eqn:backprop_eqs`). -/
def backpropGradq (dz : ι → ℝ) : ι → ℝ := dz
lemma backpropGradq_def (dz : ι → ℝ) : backpropGradq dz = dz := by rfl
@[simp, grind =] lemma backpropGradq_apply (dz : ι → ℝ) (i : ι) : backpropGradq dz i = dz i := by
  rfl

section
variable (dlam : ιEq → ℝ)
/-- Loss gradient `∇_A ℓ = d_λ z*ᵀ + λ* d_zᵀ` (`eqn:backprop_eqs`). -/
def backpropGradA (z : ι → ℝ) (lam : ιEq → ℝ) (dz : ι → ℝ) : Matrix ιEq ι ℝ :=
  Matrix.vecMulVec dlam z + Matrix.vecMulVec lam dz
lemma backpropGradA_def (z : ι → ℝ) (lam : ιEq → ℝ) (dz : ι → ℝ) :
    backpropGradA dlam z lam dz = Matrix.vecMulVec dlam z + Matrix.vecMulVec lam dz := by rfl
@[simp, grind =] lemma backpropGradA_apply (z : ι → ℝ) (lam : ιEq → ℝ) (dz : ι → ℝ) (i : ιEq)
    (k : ι) : backpropGradA dlam z lam dz i k = dlam i * z k + lam i * dz k := by rfl
/-- Loss gradient `∇_b ℓ = -d_λ` (`eqn:backprop_eqs`). -/
def backpropGradb : ιEq → ℝ := -dlam
lemma backpropGradb_def : backpropGradb dlam = -dlam := by rfl
@[simp, grind =] lemma backpropGradb_apply (i : ιEq) : backpropGradb dlam i = -dlam i := by rfl
end

/-- Active-block loss gradient `∇_{C_J} ℓ = d_{μ_J} z*ᵀ + μ_J* d_zᵀ` (`eqn:backprop_eqs`). -/
def backpropGradCJ (dmuJ : ↥J → ℝ) (z : ι → ℝ) (muJ : ↥J → ℝ) (dz : ι → ℝ) : Matrix ↥J ι ℝ :=
  Matrix.vecMulVec dmuJ z + Matrix.vecMulVec muJ dz
lemma backpropGradCJ_def (dmuJ : ↥J → ℝ) (z : ι → ℝ) (muJ : ↥J → ℝ) (dz : ι → ℝ) :
    backpropGradCJ dmuJ z muJ dz = Matrix.vecMulVec dmuJ z + Matrix.vecMulVec muJ dz := by rfl
@[simp, grind =] lemma backpropGradCJ_apply (dmuJ : ↥J → ℝ) (z : ι → ℝ) (muJ : ↥J → ℝ)
    (dz : ι → ℝ) (j : ↥J) (k : ι) :
    backpropGradCJ dmuJ z muJ dz j k = dmuJ j * z k + muJ j * dz k := by rfl
/-- Active-block loss gradient `∇_{d_J} ℓ = -d_{μ_J}` (`eqn:backprop_eqs`). -/
def backpropGraddJ (dmuJ : ↥J → ℝ) : ↥J → ℝ := -dmuJ
lemma backpropGraddJ_def (dmuJ : ↥J → ℝ) : backpropGraddJ dmuJ = -dmuJ := by rfl
@[simp, grind =] lemma backpropGraddJ_apply (dmuJ : ↥J → ℝ) (j : ↥J) :
    backpropGraddJ dmuJ j = -dmuJ j := by rfl

/-- Full inequality-matrix gradient `∇_C ℓ` zero-extended outside `J`. -/
noncomputable def backpropGradC (J : Finset ιIneq) (dmuJ : ↥J → ℝ) (z : ι → ℝ) (muJ : ↥J → ℝ)
    (dz : ι → ℝ) : Matrix ιIneq ι ℝ :=
  Matrix.vecMulVec (extendActiveDual J dmuJ) z + Matrix.vecMulVec (extendActiveDual J muJ) dz
lemma backpropGradC_def (J : Finset ιIneq) (dmuJ : ↥J → ℝ) (z : ι → ℝ) (muJ : ↥J → ℝ)
    (dz : ι → ℝ) : backpropGradC J dmuJ z muJ dz = Matrix.vecMulVec (extendActiveDual J dmuJ) z +
      Matrix.vecMulVec (extendActiveDual J muJ) dz := by rfl
@[simp, grind =] lemma backpropGradC_of_mem (dmuJ : ↥J → ℝ) (z : ι → ℝ) (muJ : ↥J → ℝ)
    (dz : ι → ℝ) {j : ιIneq} (hj : j ∈ J) (k : ι) :
    backpropGradC J dmuJ z muJ dz j k = dmuJ ⟨j, hj⟩ * z k + muJ ⟨j, hj⟩ * dz k := by
  simp [backpropGradC_def, Matrix.vecMulVec_apply, hj]
@[simp, grind =] lemma backpropGradC_of_notMem (dmuJ : ↥J → ℝ) (z : ι → ℝ) (muJ : ↥J → ℝ)
    (dz : ι → ℝ) {j : ιIneq} (hj : j ∉ J) (k : ι) :
    backpropGradC J dmuJ z muJ dz j k = 0 := by
  simp [backpropGradC_def, Matrix.vecMulVec_apply, hj]

/-- Full inequality-RHS gradient `∇_d ℓ` zero-extended outside `J`. -/
noncomputable def backpropGrad_d (J : Finset ιIneq) (dmuJ : ↥J → ℝ) : ιIneq → ℝ :=
  extendActiveDual J (backpropGraddJ dmuJ)
lemma backpropGrad_d_def (J : Finset ιIneq) (dmuJ : ↥J → ℝ) :
    backpropGrad_d J dmuJ = extendActiveDual J (backpropGraddJ dmuJ) := by rfl
@[simp, grind =] lemma backpropGrad_d_of_mem (dmuJ : ↥J → ℝ) {j : ιIneq} (hj : j ∈ J) :
    backpropGrad_d J dmuJ j = -dmuJ ⟨j, hj⟩ := by simp [backpropGrad_d_def, hj]
@[simp, grind =] lemma backpropGrad_d_of_notMem (dmuJ : ↥J → ℝ) {j : ιIneq} (hj : j ∉ J) :
    backpropGrad_d J dmuJ j = 0 := by simp [backpropGrad_d_def, hj]

end ParameterGradients

section TraceAndFrobeniusPairing
open scoped Matrix.Norms.Frobenius

/-- Trace-transpose pairing equals the real Frobenius inner product:
`((dM)ᵀ * G).trace = ⟪G, dM⟫_ℝ`. -/
theorem trace_transpose_mul_eq_frobenius_inner {m n : Type*} [Fintype m] [Fintype n]
    (G dM : Matrix m n ℝ) : ((dM)ᵀ * G).trace = ⟪G, dM⟫_ℝ := by
  have h : Gᴴ = Gᵀ := rfl
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, h, ← Matrix.trace_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose]

private lemma trace_transpose_mul_vecMulVec {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) (u : m → ℝ) (v : n → ℝ) :
    (Mᵀ * Matrix.vecMulVec u v).trace = u ⬝ᵥ (M *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma extendActiveDual_dotProduct {ιIneq : Type*} [Fintype ιIneq] (J : Finset ιIneq)
    (u : ↥J → ℝ) (w : ιIneq → ℝ) : extendActiveDual J u ⬝ᵥ w = u ⬝ᵥ activeRhs w J := by
  classical
  simp only [dotProduct, activeRhs_apply]
  have hz : ∑ j ∈ Finset.univ.filter (· ∉ J), extendActiveDual J u j * w j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [extendActiveDual_of_notMem _ (Finset.mem_filter.mp hj).2, zero_mul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ J), hz, add_zero,
    Finset.filter_mem_eq_inter, Finset.univ_inter,
    ← Finset.sum_coe_sort J fun j ↦ extendActiveDual J u j * w j]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [extendActiveDual_of_mem _ j.2]

private lemma trace_transpose_mul_backpropGradP {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (dz z : ι → ℝ) :
    (Mᵀ * backpropGradP dz z).trace = dz ⬝ᵥ (((1 / 2 : ℝ) • (M + Mᵀ)) *ᵥ z) := by
  rw [backpropGradP_def, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add,
    trace_transpose_mul_vecMulVec, trace_transpose_mul_vecMulVec,
    show z ⬝ᵥ (M *ᵥ dz) = dz ⬝ᵥ (Mᵀ *ᵥ z) by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]]
  simp only [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, smul_eq_mul]

private lemma trace_transpose_mul_backpropGradA {ι ιEq : Type*} [Fintype ι] [Fintype ιEq]
    (M : Matrix ιEq ι ℝ) (dlam : ιEq → ℝ) (z : ι → ℝ) (lam : ιEq → ℝ) (dz : ι → ℝ) :
    (Mᵀ * backpropGradA dlam z lam dz).trace = dlam ⬝ᵥ (M *ᵥ z) + dz ⬝ᵥ (Mᵀ *ᵥ lam) := by
  rw [backpropGradA_def, Matrix.mul_add, Matrix.trace_add, trace_transpose_mul_vecMulVec,
    trace_transpose_mul_vecMulVec]; congr 1
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]

private lemma trace_transpose_mul_backpropGradC {ι ιIneq : Type*} [Fintype ι] [Fintype ιIneq]
    (J : Finset ιIneq) (M : Matrix ιIneq ι ℝ) (dmuJ : ↥J → ℝ) (z : ι → ℝ) (muJ : ↥J → ℝ)
    (dz : ι → ℝ) : (Mᵀ * backpropGradC J dmuJ z muJ dz).trace =
      dmuJ ⬝ᵥ (activeSubmatrix M J *ᵥ z) + dz ⬝ᵥ ((activeSubmatrix M J)ᵀ *ᵥ muJ) := by
  rw [backpropGradC_def, Matrix.mul_add, Matrix.trace_add, trace_transpose_mul_vecMulVec,
    trace_transpose_mul_vecMulVec, extendActiveDual_dotProduct, extendActiveDual_dotProduct,
    show activeRhs (M *ᵥ z) J = activeSubmatrix M J *ᵥ z by ext j; simp [mulVec, dotProduct],
    show activeRhs (M *ᵥ dz) J = activeSubmatrix M J *ᵥ dz by ext j; simp [mulVec, dotProduct]]
  congr 1; rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]

private lemma adjointRhs_dotProduct_diff_eq {ι ιEq ιIneq : Type*} [Fintype ι] [Fintype ιEq]
    [Fintype ιIneq] [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq]
    (P₀ : Matrix ι ι ℝ) (A₀ : Matrix ιEq ι ℝ) (C₀ : Matrix ιIneq ι ℝ) (J : Finset ιIneq)
    (gζ : ι ⊕ (ιEq ⊕ ↥J) → ℝ) (z₀ : ι → ℝ) (lam₀ : ιEq → ℝ) (muJ₀ : ↥J → ℝ)
    (dP : Matrix ι ι ℝ) (dq : ι → ℝ) (dA : Matrix ιEq ι ℝ) (db : ιEq → ℝ)
    (dC : Matrix ιIneq ι ℝ) (dd : ιIneq → ℝ) :
    let w := adjointRhs P₀ A₀ C₀ J gζ
    let dz := adjointDz w; let dlam := adjointDlam w; let dmuJ := adjointDmuJ w
    w ⬝ᵥ (reducedKKTRhs dq db dd J -
        reducedKKTMatrix ((1 / 2 : ℝ) • (dP + dPᵀ)) dA dC J *ᵥ
          Sum.elim z₀ (Sum.elim lam₀ muJ₀)) =
      (dPᵀ * backpropGradP dz z₀).trace + backpropGradq dz ⬝ᵥ dq +
        (dAᵀ * backpropGradA dlam z₀ lam₀ dz).trace + backpropGradb dlam ⬝ᵥ db +
        (dCᵀ * backpropGradC J dmuJ z₀ muJ₀ dz).trace + backpropGrad_d J dmuJ ⬝ᵥ dd := by
  intro w dz dlam dmuJ
  let rhs := reducedKKTRhs dq db dd J -
    reducedKKTMatrix ((1 / 2 : ℝ) • (dP + dPᵀ)) dA dC J *ᵥ Sum.elim z₀ (Sum.elim lam₀ muJ₀)
  let wz : ι → ℝ := fun i ↦ w (Sum.inl i); let wl : ιEq → ℝ := fun i ↦ w (Sum.inr (Sum.inl i))
  let wm : ↥J → ℝ := fun j ↦ w (Sum.inr (Sum.inr j))
  have hL : w ⬝ᵥ rhs = dz ⬝ᵥ dq + (-dlam) ⬝ᵥ db + (-dmuJ) ⬝ᵥ activeRhs dd J +
      (dz ⬝ᵥ (((1 / 2 : ℝ) • (dP + dPᵀ)) *ᵥ z₀) + (dlam ⬝ᵥ (dA *ᵥ z₀) + dz ⬝ᵥ (dAᵀ *ᵥ lam₀)) +
        (dmuJ ⬝ᵥ (activeSubmatrix dC J *ᵥ z₀) + dz ⬝ᵥ ((activeSubmatrix dC J)ᵀ *ᵥ muJ₀))) := by
    rw [show w ⬝ᵥ rhs = wz ⬝ᵥ (fun i ↦ rhs (Sum.inl i)) +
        wl ⬝ᵥ (fun i ↦ rhs (Sum.inr (Sum.inl i))) + wm ⬝ᵥ (fun j ↦ rhs (Sum.inr (Sum.inr j))) by
          simp only [dotProduct, Fintype.sum_sum_type, wz, wl, wm]; ring,
      show (fun i ↦ rhs (Sum.inl i)) = -dq - (((1 / 2 : ℝ) • (dP + dPᵀ)) *ᵥ z₀ +
        dAᵀ *ᵥ lam₀ + (activeSubmatrix dC J)ᵀ *ᵥ muJ₀) from
          funext fun _ ↦ by simp [rhs, mulVec_reducedKKTMatrix_inl],
      show (fun i ↦ rhs (Sum.inr (Sum.inl i))) = db - dA *ᵥ z₀ from
        funext fun _ ↦ by simp [rhs, mulVec_reducedKKTMatrix_inr_inl],
      show (fun j ↦ rhs (Sum.inr (Sum.inr j))) = activeRhs dd J - activeSubmatrix dC J *ᵥ z₀ from
        funext fun _ ↦ by simp [rhs, mulVec_reducedKKTMatrix_inr_inr],
      show dz = -wz from funext fun _ ↦ rfl, show dlam = -wl from funext fun _ ↦ rfl,
      show dmuJ = -wm from funext fun _ ↦ rfl]
    simp only [dotProduct_sub, dotProduct_add, dotProduct_neg, neg_dotProduct, neg_neg]; ring
  rw [hL, trace_transpose_mul_backpropGradP, trace_transpose_mul_backpropGradA,
    trace_transpose_mul_backpropGradC, backpropGrad_d_def, extendActiveDual_dotProduct,
    backpropGradq_def, backpropGradb_def, backpropGraddJ_def]; ring

section PairingTheorems
variable {Θ ι ιEq ιIneq : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
  [Fintype ι] [Fintype ιEq] [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq]
  {P₀ : Matrix ι ι ℝ} (hP : P₀.IsSymm) (A₀ : Matrix ιEq ι ℝ) (C₀ : Matrix ιIneq ι ℝ)
  (J : Finset ιIneq) (gζ : ι ⊕ (ιEq ⊕ ↥J) → ℝ) (z₀ : ι → ℝ) (lam₀ : ιEq → ℝ) (muJ₀ : ↥J → ℝ)
  (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
  (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ)) (v : Θ)
include hP

/-- Matrix-level backpropagation identity for `backpropGradK` (`sections/appendix.tex:169`). -/
theorem backpropGradK_trace_pairing :
    gζ ⬝ᵥ mixedQPReducedFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd v =
      adjointRhs P₀ A₀ C₀ J gζ ⬝ᵥ reducedKKTRhs (dq v) (db v) (dd v) J +
        ((reducedKKTMatrix (dP v) (dA v) (dC v) J)ᵀ *
          backpropGradK P₀ A₀ C₀ J gζ z₀ lam₀ muJ₀).trace := by
  rw [mixedQPReducedFDeriv_apply, dotProduct_inv_mulVec_eq_dotProduct_adjointRhs hP,
    dotProduct_sub, backpropGradK_def, trace_transpose_mul_vecMulVec, neg_dotProduct,
    sub_eq_add_neg]

section
variable [Fintype ιIneq]

/-- **Exact trace pairing identity (`eqn:backprop_eqs`)** for symmetric `(dP v).IsSymm`. -/
theorem backprop_trace_pairing (hdP : (dP v).IsSymm) :
    let w := adjointRhs P₀ A₀ C₀ J gζ
    let dz := adjointDz w; let dlam := adjointDlam w; let dmuJ := adjointDmuJ w
    gζ ⬝ᵥ mixedQPReducedFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd v =
      ((dP v)ᵀ * backpropGradP dz z₀).trace + backpropGradq dz ⬝ᵥ (dq v) +
        ((dA v)ᵀ * backpropGradA dlam z₀ lam₀ dz).trace + backpropGradb dlam ⬝ᵥ (db v) +
        ((dC v)ᵀ * backpropGradC J dmuJ z₀ muJ₀ dz).trace + backpropGrad_d J dmuJ ⬝ᵥ (dd v) := by
  have hsymm : (1 / 2 : ℝ) • (dP v + (dP v)ᵀ) = dP v := by
    rw [hdP.eq, ← two_smul ℝ (dP v), smul_smul]; norm_num
  have h := adjointRhs_dotProduct_diff_eq P₀ A₀ C₀ J gζ z₀ lam₀ muJ₀ (dP v) (dq v) (dA v) (db v)
    (dC v) (dd v)
  rw [mixedQPReducedFDeriv_apply, dotProduct_inv_mulVec_eq_dotProduct_adjointRhs hP]
  rwa [hsymm] at h

/-- **Frobenius inner-product pairing identity (`eqn:backprop_eqs`)**. -/
theorem backprop_frobenius_pairing (hdP : (dP v).IsSymm) :
    let w := adjointRhs P₀ A₀ C₀ J gζ
    let dz := adjointDz w; let dlam := adjointDlam w; let dmuJ := adjointDmuJ w
    gζ ⬝ᵥ mixedQPReducedFDeriv P₀ A₀ C₀ J z₀ lam₀ muJ₀ dP dq dA db dC dd v =
      ⟪backpropGradP dz z₀, dP v⟫_ℝ + backpropGradq dz ⬝ᵥ (dq v) +
        ⟪backpropGradA dlam z₀ lam₀ dz, dA v⟫_ℝ + backpropGradb dlam ⬝ᵥ (db v) +
        ⟪backpropGradC J dmuJ z₀ muJ₀ dz, dC v⟫_ℝ + backpropGrad_d J dmuJ ⬝ᵥ (dd v) := by
  rw [backprop_trace_pairing hP A₀ C₀ J gζ z₀ lam₀ muJ₀ dP dq dA db dC dd v hdP]
  simp only [trace_transpose_mul_eq_frobenius_inner]

end
end PairingTheorems

/-- Sparsity-pattern projection `maskMatrix S G` zeroing entries outside predicate `S`
(`sections/appendix.tex:177`). -/
def maskMatrix {m n : Type*} (S : m → n → Prop) [DecidableRel S] (G : Matrix m n ℝ) :
    Matrix m n ℝ :=
  Matrix.of fun i j ↦ if S i j then G i j else 0

lemma maskMatrix_def {m n : Type*} (S : m → n → Prop) [DecidableRel S] (G : Matrix m n ℝ) :
    maskMatrix S G = Matrix.of fun i j ↦ if S i j then G i j else 0 := by rfl

@[simp, grind =] lemma maskMatrix_apply {m n : Type*} (S : m → n → Prop) [DecidableRel S]
    (G : Matrix m n ℝ) (i : m) (j : n) :
    maskMatrix S G i j = if S i j then G i j else 0 := by rfl

/-- When parameter perturbations `dM` are supported on sparsity pattern `S`, the Frobenius inner
product with any gradient `G` equals that with the masked gradient `maskMatrix S G`
(`sections/appendix.tex:177`). -/
theorem frobenius_inner_mask_eq {m n : Type*} [Fintype m] [Fintype n] (S : m → n → Prop)
    [DecidableRel S] (G dM : Matrix m n ℝ) (hsupp : ∀ i j, ¬ S i j → dM i j = 0) :
    ⟪G, dM⟫_ℝ = ⟪maskMatrix S G, dM⟫_ℝ := by
  simp only [← trace_transpose_mul_eq_frobenius_inner, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hij : S i j
  · simp [hij]
  · simp [hsupp i j hij]

end TraceAndFrobeniusPairing

section ChainRuleBackprop

/-- Continuous linear dot-product functional `v ↦ g ⬝ᵥ v` on `α → ℝ`. -/
noncomputable def dotProductCLM {α : Type*} [Fintype α] (g : α → ℝ) : (α → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ g ⬝ᵥ v, map_add' := dotProduct_add g,
      map_smul' := fun c u ↦ dotProduct_smul c g u }
lemma dotProductCLM_def {α : Type*} [Fintype α] (g : α → ℝ) : dotProductCLM g =
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ g ⬝ᵥ v, map_add' := dotProduct_add g,
        map_smul' := fun c u ↦ dotProduct_smul c g u } := by rfl
@[simp, grind =] lemma dotProductCLM_apply {α : Type*} [Fintype α] (g v : α → ℝ) :
    dotProductCLM g v = g ⬝ᵥ v := by rfl

/-- Continuous linear trace-transpose functional `M ↦ (Mᵀ * G).trace` (`= ⟪G, M⟫_ℝ`). -/
noncomputable def traceTransposeCLM {m n : Type*} [Fintype m] [Fintype n] (G : Matrix m n ℝ) :
    Matrix m n ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
  { toFun := fun M ↦ (Mᵀ * G).trace,
    map_add' := fun _ _ ↦ by rw [transpose_add, Matrix.add_mul, trace_add],
    map_smul' := fun _ _ ↦ by rw [transpose_smul, Matrix.smul_mul, trace_smul]; rfl }
lemma traceTransposeCLM_def {m n : Type*} [Fintype m] [Fintype n] (G : Matrix m n ℝ) :
    traceTransposeCLM G = LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ (Mᵀ * G).trace,
        map_add' := fun _ _ ↦ by rw [transpose_add, Matrix.add_mul, trace_add],
        map_smul' := fun _ _ ↦ by rw [transpose_smul, Matrix.smul_mul, trace_smul]; rfl } := by rfl
@[simp, grind =] lemma traceTransposeCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (G M : Matrix m n ℝ) : traceTransposeCLM G M = (Mᵀ * G).trace := by rfl

section ElemSymm
open scoped Matrix.Norms.Elementwise
private noncomputable def transposeCLM {m : Type*} : Matrix m m ℝ →L[ℝ] Matrix m m ℝ where
  toFun M := Mᵀ; map_add' := Matrix.transpose_add; map_smul' := Matrix.transpose_smul
  cont := continuous_pi_iff.mpr fun i ↦ continuous_pi_iff.mpr fun j ↦
    (continuous_apply i).comp (continuous_apply j)
private lemma isSymm_fderiv_of_eventually_isSymm {Θ ι : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [Finite ι] {P : Θ → Matrix ι ι ℝ} {θ₀ : Θ} {dP : Θ →L[ℝ] Matrix ι ι ℝ}
    (hsym : ∀ᶠ θ in 𝓝 θ₀, (P θ).IsSymm) (hP : HasFDerivAt P dP θ₀) (v : Θ) : (dP v).IsSymm := by
  have : Fintype ι := Fintype.ofFinite ι
  have htr : HasFDerivAt (fun θ ↦ transposeCLM (P θ)) ((transposeCLM (m := ι)).comp dP) θ₀ :=
    (transposeCLM (m := ι)).hasFDerivAt.comp θ₀ hP
  exact congrArg (fun L : Θ →L[ℝ] Matrix ι ι ℝ ↦ L v)
    ((htr.congr_of_eventuallyEq (hsym.mono fun _ h ↦ h.eq.symm)).unique hP)
end ElemSymm

section PullbackDef
open scoped Matrix.Norms.Frobenius
variable {Θ ι ιEq ιIneq : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] [Fintype ι]
  [Fintype ιEq] [Fintype ιIneq] [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq]
  (P₀ : Matrix ι ι ℝ) (A₀ : Matrix ιEq ι ℝ) (C₀ : Matrix ιIneq ι ℝ) (J : Finset ιIneq)
  (gζ : ι ⊕ (ιEq ⊕ ↥J) → ℝ) (z₀ : ι → ℝ) (lam₀ : ιEq → ℝ) (muJ₀ : ↥J → ℝ)
  (dP : Θ →L[ℝ] Matrix ι ι ℝ) (dq : Θ →L[ℝ] (ι → ℝ)) (dA : Θ →L[ℝ] Matrix ιEq ι ℝ)
  (db : Θ →L[ℝ] (ιEq → ℝ)) (dC : Θ →L[ℝ] Matrix ιIneq ι ℝ) (dd : Θ →L[ℝ] (ιIneq → ℝ))

/-- Pullback continuous linear functional summing the Frobenius/trace and dot-product pairings. -/
noncomputable def backpropPullbackCLM : Θ →L[ℝ] ℝ :=
  let w := adjointRhs P₀ A₀ C₀ J gζ
  let dz := adjointDz w; let dlam := adjointDlam w; let dmuJ := adjointDmuJ w
  (traceTransposeCLM (backpropGradP dz z₀)).comp dP + (dotProductCLM (backpropGradq dz)).comp dq +
    (traceTransposeCLM (backpropGradA dlam z₀ lam₀ dz)).comp dA +
    (dotProductCLM (backpropGradb dlam)).comp db +
    (traceTransposeCLM (backpropGradC J dmuJ z₀ muJ₀ dz)).comp dC +
    (dotProductCLM (backpropGrad_d J dmuJ)).comp dd
lemma backpropPullbackCLM_def : backpropPullbackCLM P₀ A₀ C₀ J gζ z₀ lam₀ muJ₀ dP dq dA db dC dd =
    let w := adjointRhs P₀ A₀ C₀ J gζ
    let dz := adjointDz w; let dlam := adjointDlam w; let dmuJ := adjointDmuJ w
    (traceTransposeCLM (backpropGradP dz z₀)).comp dP + (dotProductCLM (backpropGradq dz)).comp dq +
      (traceTransposeCLM (backpropGradA dlam z₀ lam₀ dz)).comp dA +
      (dotProductCLM (backpropGradb dlam)).comp db +
      (traceTransposeCLM (backpropGradC J dmuJ z₀ muJ₀ dz)).comp dC +
      (dotProductCLM (backpropGrad_d J dmuJ)).comp dd := by rfl
@[simp] lemma backpropPullbackCLM_apply (v : Θ) :
    backpropPullbackCLM P₀ A₀ C₀ J gζ z₀ lam₀ muJ₀ dP dq dA db dC dd v =
      ⟪backpropGradP (adjointDz (adjointRhs P₀ A₀ C₀ J gζ)) z₀, dP v⟫_ℝ +
        backpropGradq (adjointDz (adjointRhs P₀ A₀ C₀ J gζ)) ⬝ᵥ (dq v) +
        ⟪backpropGradA (adjointDlam (adjointRhs P₀ A₀ C₀ J gζ)) z₀ lam₀
          (adjointDz (adjointRhs P₀ A₀ C₀ J gζ)), dA v⟫_ℝ +
        backpropGradb (adjointDlam (adjointRhs P₀ A₀ C₀ J gζ)) ⬝ᵥ (db v) +
        ⟪backpropGradC J (adjointDmuJ (adjointRhs P₀ A₀ C₀ J gζ)) z₀ muJ₀
          (adjointDz (adjointRhs P₀ A₀ C₀ J gζ)), dC v⟫_ℝ +
        backpropGrad_d J (adjointDmuJ (adjointRhs P₀ A₀ C₀ J gζ)) ⬝ᵥ (dd v) := by
  simp only [backpropPullbackCLM_def, add_apply, ContinuousLinearMap.comp_apply,
    traceTransposeCLM_apply, dotProductCLM_apply, trace_transpose_mul_eq_frobenius_inner]
end PullbackDef

/-- **Chain-Rule Backpropagation Theorem (`app:backprop`, `eqn:backprop_eqs`)**. -/
theorem hasFDerivAt_loss_comp_reducedSolution {Θ ι ιEq ιIneq : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [CompleteSpace Θ] [Fintype ι] [Fintype ιEq] [Fintype ιIneq]
    [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq] {P : Θ → Matrix ι ι ℝ}
    {q : Θ → (ι → ℝ)} {A : Θ → Matrix ιEq ι ℝ} {b : Θ → (ιEq → ℝ)} {C : Θ → Matrix ιIneq ι ℝ}
    {d : Θ → (ιIneq → ℝ)} {θ₀ : Θ} {z₀ : ι → ℝ} {lam₀ : ιEq → ℝ} {mu₀ : ιIneq → ℝ}
    {dP : Θ →L[ℝ] Matrix ι ι ℝ} {dq : Θ →L[ℝ] (ι → ℝ)} {dA : Θ →L[ℝ] Matrix ιEq ι ℝ}
    {db : Θ →L[ℝ] (ιEq → ℝ)} {dC : Θ →L[ℝ] Matrix ιIneq ι ℝ} {dd : Θ →L[ℝ] (ιIneq → ℝ)}
    (hnd : IsNondegenerateMixedQPKKT (P θ₀) (q θ₀) (A θ₀) (b θ₀) (C θ₀) (d θ₀) z₀ lam₀ mu₀)
    (hsym : ∀ᶠ θ in 𝓝 θ₀, (P θ).IsSymm) (hP : HasStrictFDerivAt P dP θ₀)
    (hq : HasStrictFDerivAt q dq θ₀) (hA : HasStrictFDerivAt A dA θ₀)
    (hb : HasStrictFDerivAt b db θ₀) (hC : HasStrictFDerivAt C dC θ₀)
    (hd : HasStrictFDerivAt d dd θ₀)
    {ℓ : (ι ⊕ (ιEq ⊕ ↥(mixedQPActiveFinset (C θ₀) (d θ₀) z₀)) → ℝ) → ℝ}
    {gζ : ι ⊕ (ιEq ⊕ ↥(mixedQPActiveFinset (C θ₀) (d θ₀) z₀)) → ℝ}
    (hℓ : HasFDerivAt ℓ (dotProductCLM gζ) (Sum.elim z₀ (Sum.elim lam₀
        (restrictActiveDual (mixedQPActiveFinset (C θ₀) (d θ₀) z₀) mu₀)))) :
    let J₀ := mixedQPActiveFinset (C θ₀) (d θ₀) z₀; let muJ₀ := restrictActiveDual J₀ mu₀
    ∃ (zStar : Θ → (ι → ℝ)) (lamStar : Θ → (ιEq → ℝ)) (muStar : Θ → (ιIneq → ℝ)),
      zStar θ₀ = z₀ ∧ lamStar θ₀ = lam₀ ∧ muStar θ₀ = mu₀ ∧
      (∀ᶠ θ in 𝓝 θ₀, IsNondegenerateMixedQPKKT (P θ) (q θ) (A θ) (b θ) (C θ) (d θ)
          (zStar θ) (lamStar θ) (muStar θ) ∧
        zStar θ = mixedQPMinimizer (P θ) (q θ) (A θ) (b θ) (C θ) (d θ)) ∧
      HasFDerivAt
        (fun θ ↦ ℓ (Sum.elim (zStar θ) (Sum.elim (lamStar θ) (restrictActiveDual J₀ (muStar θ)))))
        (backpropPullbackCLM (P θ₀) (A θ₀) (C θ₀) J₀ gζ z₀ lam₀ muJ₀ dP dq dA db dC dd) θ₀ := by
  intro J₀ muJ₀
  obtain ⟨zStar, lamStar, muStar, hz₀, hlam₀, hmu₀, hloc, hred_s, _, _, _⟩ :=
    exists_eventually_reducedEq_equiv_and_explicit_soln hnd hsym hP hq hA hb hC hd
  have hℓ' : HasFDerivAt ℓ (dotProductCLM gζ) (Sum.elim (zStar θ₀) (Sum.elim (lamStar θ₀)
      (restrictActiveDual J₀ (muStar θ₀)))) := by rwa [hz₀, hlam₀, hmu₀]
  refine ⟨zStar, lamStar, muStar, hz₀, hlam₀, hmu₀, hloc.mono fun _ hθ ↦ ⟨hθ.2.1, hθ.2.2.1⟩,
    (hℓ'.comp θ₀ hred_s.hasFDerivAt).congr_fderiv ?_⟩
  ext v; have hdP := isSymm_fderiv_of_eventually_isSymm hsym hP.hasFDerivAt v
  rw [ContinuousLinearMap.comp_apply, dotProductCLM_apply, backpropPullbackCLM_apply]
  exact backprop_frobenius_pairing hsym.self_of_nhds (A θ₀) (C θ₀) J₀ gζ z₀ lam₀ muJ₀
    dP dq dA db dC dd v hdP

section BlockFDeriv
open scoped Matrix.Norms.Elementwise

private lemma hasFDerivAt_solve_block {Θ ι ιEq ιIneq : Type*} [NormedAddCommGroup Θ]
    [NormedSpace ℝ Θ] [Fintype ι] [Fintype ιEq] [Fintype ιIneq] [DecidableEq ι]
    [DecidableEq ιEq] [DecidableEq ιIneq] {P : Θ → Matrix ι ι ℝ} {q : Θ → (ι → ℝ)}
    {A : Θ → Matrix ιEq ι ℝ} {b : Θ → (ιEq → ℝ)} {C : Θ → Matrix ιIneq ι ℝ}
    {d : Θ → (ιIneq → ℝ)} {J : Finset ιIneq} {θ₀ : Θ} {z₀ : ι → ℝ} {lam₀ : ιEq → ℝ}
    {muJ₀ : ↥J → ℝ} {dP : Θ →L[ℝ] Matrix ι ι ℝ} {dq : Θ →L[ℝ] (ι → ℝ)}
    {dA : Θ →L[ℝ] Matrix ιEq ι ℝ} {db : Θ →L[ℝ] (ιEq → ℝ)} {dC : Θ →L[ℝ] Matrix ιIneq ι ℝ}
    {dd : Θ →L[ℝ] (ιIneq → ℝ)} (hP₀ : (P θ₀).IsSymm)
    (hu₀ : IsUnit (reducedKKTMatrix (P θ₀) (A θ₀) (C θ₀) J))
    (hkkt₀ : IsReducedEqQPKKT (P θ₀) (q θ₀) (A θ₀) (b θ₀) (C θ₀) (d θ₀) J z₀ lam₀ muJ₀)
    (hP : HasFDerivAt P dP θ₀) (hq : HasFDerivAt q dq θ₀) (hA : HasFDerivAt A dA θ₀)
    (hb : HasFDerivAt b db θ₀) (hC : HasFDerivAt C dC θ₀) (hd : HasFDerivAt d dd θ₀)
    {ℓ : (ι ⊕ (ιEq ⊕ ↥J) → ℝ) → ℝ} {gζ : ι ⊕ (ιEq ⊕ ↥J) → ℝ}
    (hℓ : HasFDerivAt ℓ (dotProductCLM gζ) (Sum.elim z₀ (Sum.elim lam₀ muJ₀)))
    (hdP : ∀ v, (dP v).IsSymm) (L : Θ →L[ℝ] ℝ)
    (hL : ∀ v, let w := adjointRhs (P θ₀) (A θ₀) (C θ₀) J gζ
      let dz := adjointDz w; let dlam := adjointDlam w; let dmuJ := adjointDmuJ w
      ((dP v)ᵀ * backpropGradP dz z₀).trace + backpropGradq dz ⬝ᵥ (dq v) +
        ((dA v)ᵀ * backpropGradA dlam z₀ lam₀ dz).trace + backpropGradb dlam ⬝ᵥ (db v) +
        ((dC v)ᵀ * backpropGradC J dmuJ z₀ muJ₀ dz).trace + backpropGrad_d J dmuJ ⬝ᵥ (dd v) =
      L v) :
    HasFDerivAt (fun θ ↦ ℓ ((reducedKKTMatrix (P θ) (A θ) (C θ) J)⁻¹ *ᵥ
      reducedKKTRhs (q θ) (b θ) (d θ) J)) L θ₀ := by
  have hsol₀ : Sum.elim z₀ (Sum.elim lam₀ muJ₀) =
      (reducedKKTMatrix (P θ₀) (A θ₀) (C θ₀) J)⁻¹ *ᵥ reducedKKTRhs (q θ₀) (b θ₀) (d θ₀) J :=
    (reducedEqQPKKT_iff_inv_mulVec hu₀ z₀ lam₀ muJ₀).mp hkkt₀
  have hK : HasFDerivAt (fun θ ↦ reducedKKTMatrix (P θ) (A θ) (C θ) J)
      ((reducedKKTFromTupleCLM J).comp (dP.prod (dA.prod dC))) θ₀ := by
    rw [show (fun θ ↦ reducedKKTMatrix (P θ) (A θ) (C θ) J) =
        fun θ ↦ reducedKKTFromTupleCLM J (P θ, (A θ, C θ)) from
      funext fun θ ↦ (reducedKKTFromTupleCLM_apply J (P θ) (A θ) (C θ)).symm]
    exact (reducedKKTFromTupleCLM J).hasFDerivAt.comp θ₀ (hP.prodMk (hA.prodMk hC))
  have hv : HasFDerivAt (fun θ ↦ reducedKKTRhs (q θ) (b θ) (d θ) J)
      ((reducedKKTRhsFromTupleCLM J).comp (dq.prod (db.prod dd))) θ₀ := by
    rw [show (fun θ ↦ reducedKKTRhs (q θ) (b θ) (d θ) J) =
        fun θ ↦ reducedKKTRhsFromTupleCLM J (q θ, (b θ, d θ)) from
      funext fun θ ↦ (reducedKKTRhsFromTupleCLM_apply J (q θ) (b θ) (d θ)).symm]
    exact (reducedKKTRhsFromTupleCLM J).hasFDerivAt.comp θ₀ (hq.prodMk (hb.prodMk hd))
  have hinv := hasFDerivAt_matrix_inv_mulVec hu₀ hK hv
  rw [← hsol₀, ← mixedQPReducedFDeriv_def] at hinv
  refine ((by rwa [← hsol₀] : HasFDerivAt ℓ (dotProductCLM gζ) _).comp θ₀ hinv).congr_fderiv ?_
  ext v; simp only [ContinuousLinearMap.comp_apply, dotProductCLM_apply]
  rw [backprop_trace_pairing hP₀ (A θ₀) (C θ₀) J gζ z₀ lam₀ muJ₀ _ _ _ _ _ _ v (hdP v)]
  exact hL v

private noncomputable def elemCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (f : E →ₗ[ℝ] F) (hf : Continuous f) :
    E →L[ℝ] F := { toLinearMap := f, cont := hf }
private lemma hasFDerivAt_elemCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {tF : TopologicalSpace F}
    (ht : tF = PseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (f : E →ₗ[ℝ] F) (hf : @Continuous E F _ tF f) (x : E) :
    HasFDerivAt (fun y ↦ f y) (@elemCLM E F _ _ _ _ tF f hf) x := by
  subst ht; exact ({ toLinearMap := f, cont := hf } : E →L[ℝ] F).hasFDerivAt

private lemma hasFDerivAt_all_blocks {ι ιEq ιIneq : Type*} [Fintype ι] [Fintype ιEq]
    [Fintype ιIneq] [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq] {P₀ : Matrix ι ι ℝ}
    {q₀ : ι → ℝ} {A₀ : Matrix ιEq ι ℝ} {b₀ : ιEq → ℝ} {C₀ : Matrix ιIneq ι ℝ} {d₀ : ιIneq → ℝ}
    {J : Finset ιIneq} {z₀ : ι → ℝ} {lam₀ : ιEq → ℝ} {muJ₀ : ↥J → ℝ} (hP₀ : P₀.IsSymm)
    (hu₀ : IsUnit (reducedKKTMatrix P₀ A₀ C₀ J))
    (hkkt₀ : IsReducedEqQPKKT P₀ q₀ A₀ b₀ C₀ d₀ J z₀ lam₀ muJ₀)
    {ℓ : (ι ⊕ (ιEq ⊕ ↥J) → ℝ) → ℝ} {gζ : ι ⊕ (ιEq ⊕ ↥J) → ℝ}
    (hℓ : HasFDerivAt ℓ (dotProductCLM gζ) (Sum.elim z₀ (Sum.elim lam₀ muJ₀))) :
    let w := adjointRhs P₀ A₀ C₀ J gζ; let dz := adjointDz w
    let dlam := adjointDlam w; let dmuJ := adjointDmuJ w
    let solve := fun P q A b C d ↦ (reducedKKTMatrix P A C J)⁻¹ *ᵥ reducedKKTRhs q b d J
    HasFDerivAt (fun q' : EuclideanSpace ℝ ι ↦ ℓ (solve P₀ q'.ofLp A₀ b₀ C₀ d₀))
      ((dotProductCLM (backpropGradq dz)).comp (EuclideanSpace.equiv ι ℝ).toContinuousLinearMap)
      ((EuclideanSpace.equiv ι ℝ).symm q₀) ∧
    HasFDerivAt (fun b' : EuclideanSpace ℝ ιEq ↦ ℓ (solve P₀ q₀ A₀ b'.ofLp C₀ d₀))
      ((dotProductCLM (backpropGradb dlam)).comp
        (EuclideanSpace.equiv ιEq ℝ).toContinuousLinearMap)
      ((EuclideanSpace.equiv ιEq ℝ).symm b₀) ∧
    HasFDerivAt (fun d' : EuclideanSpace ℝ ιIneq ↦ ℓ (solve P₀ q₀ A₀ b₀ C₀ d'.ofLp))
      ((dotProductCLM (backpropGrad_d J dmuJ)).comp
        (EuclideanSpace.equiv ιIneq ℝ).toContinuousLinearMap)
      ((EuclideanSpace.equiv ιIneq ℝ).symm d₀) ∧
    HasFDerivAt (fun A' ↦ ℓ (solve P₀ q₀ A' b₀ C₀ d₀))
      (traceTransposeCLM (backpropGradA dlam z₀ lam₀ dz)) A₀ ∧
    HasFDerivAt (fun C' ↦ ℓ (solve P₀ q₀ A₀ b₀ C' d₀))
      (traceTransposeCLM (backpropGradC J dmuJ z₀ muJ₀ dz)) C₀ ∧
    HasFDerivAt (fun M ↦ ℓ (solve ((1 / 2 : ℝ) • (M + Mᵀ)) q₀ A₀ b₀ C₀ d₀))
      (traceTransposeCLM (backpropGradP dz z₀)) P₀ := by
  intro w dz dlam dmuJ solve
  have hq : ((EuclideanSpace.equiv ι ℝ).symm q₀).ofLp = q₀ :=
    (EuclideanSpace.equiv ι ℝ).apply_symm_apply q₀
  have hb : ((EuclideanSpace.equiv ιEq ℝ).symm b₀).ofLp = b₀ :=
    (EuclideanSpace.equiv ιEq ℝ).apply_symm_apply b₀
  have hd : ((EuclideanSpace.equiv ιIneq ℝ).symm d₀).ofLp = d₀ :=
    (EuclideanSpace.equiv ιIneq ℝ).apply_symm_apply d₀
  let symLM : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun M ↦ (1 / 2 : ℝ) • (M + Mᵀ), map_add' := fun _ _ ↦ by ext _ _; simp; ring,
      map_smul' := fun _ _ ↦ by ext _ _; simp; ring }
  let symC : Continuous symLM :=
    (continuous_id.add continuous_id.matrix_transpose).const_smul (1 / 2 : ℝ)
  have hP₀_sym : symLM P₀ = P₀ := by
    change (1 / 2 : ℝ) • (P₀ + P₀ᵀ) = P₀; rw [hP₀.eq, ← two_smul ℝ P₀, smul_smul]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hasFDerivAt_solve_block (P := fun _ ↦ P₀) (q := fun x : EuclideanSpace ℝ ι ↦ x.ofLp)
      (A := fun _ ↦ A₀) (b := fun _ ↦ b₀) (C := fun _ ↦ C₀) (d := fun _ ↦ d₀) hP₀ hu₀
      (by rwa [hq]) (hasFDerivAt_const _ _)
      (EuclideanSpace.equiv ι ℝ).toContinuousLinearMap.hasFDerivAt (hasFDerivAt_const _ _)
      (hasFDerivAt_const _ _) (hasFDerivAt_const _ _) (hasFDerivAt_const _ _) hℓ
      (fun _ ↦ Matrix.isSymm_zero) _ fun _ ↦ by simp [w, dz]
  · exact hasFDerivAt_solve_block (P := fun _ ↦ P₀) (q := fun _ ↦ q₀) (A := fun _ ↦ A₀)
      (b := fun x : EuclideanSpace ℝ ιEq ↦ x.ofLp) (C := fun _ ↦ C₀) (d := fun _ ↦ d₀) hP₀ hu₀
      (by rwa [hb]) (hasFDerivAt_const _ _) (hasFDerivAt_const _ _) (hasFDerivAt_const _ _)
      (EuclideanSpace.equiv ιEq ℝ).toContinuousLinearMap.hasFDerivAt (hasFDerivAt_const _ _)
      (hasFDerivAt_const _ _) hℓ (fun _ ↦ Matrix.isSymm_zero) _ fun _ ↦ by simp [w, dlam]
  · exact hasFDerivAt_solve_block (P := fun _ ↦ P₀) (q := fun _ ↦ q₀) (A := fun _ ↦ A₀)
      (b := fun _ ↦ b₀) (C := fun _ ↦ C₀) (d := fun x : EuclideanSpace ℝ ιIneq ↦ x.ofLp) hP₀ hu₀
      (by rwa [hd]) (hasFDerivAt_const _ _) (hasFDerivAt_const _ _) (hasFDerivAt_const _ _)
      (hasFDerivAt_const _ _) (hasFDerivAt_const _ _)
      (EuclideanSpace.equiv ιIneq ℝ).toContinuousLinearMap.hasFDerivAt hℓ
      (fun _ ↦ Matrix.isSymm_zero) _ fun _ ↦ by simp [w, dmuJ]
  · exact hasFDerivAt_solve_block hP₀ hu₀ hkkt₀ (hasFDerivAt_const _ _) (hasFDerivAt_const _ _)
      (hasFDerivAt_elemCLM rfl LinearMap.id continuous_id A₀) (hasFDerivAt_const _ _)
      (hasFDerivAt_const _ _) (hasFDerivAt_const _ _) hℓ (fun _ ↦ Matrix.isSymm_zero) _ fun _ ↦ by
        simp only [zero_apply, transpose_zero, Matrix.zero_mul, trace_zero, dotProduct_zero,
          zero_add, add_zero, w, dz, dlam]; rfl
  · exact hasFDerivAt_solve_block hP₀ hu₀ hkkt₀ (hasFDerivAt_const _ _) (hasFDerivAt_const _ _)
      (hasFDerivAt_const _ _) (hasFDerivAt_const _ _)
      (hasFDerivAt_elemCLM rfl LinearMap.id continuous_id C₀) (hasFDerivAt_const _ _) hℓ
      (fun _ ↦ Matrix.isSymm_zero) _ fun _ ↦ by
        simp only [zero_apply, transpose_zero, Matrix.zero_mul, trace_zero, dotProduct_zero,
          zero_add, add_zero, w, dz, dmuJ]; rfl
  · refine hasFDerivAt_solve_block (P := fun M ↦ symLM M) (by rwa [hP₀_sym]) (by rwa [hP₀_sym])
      (by rwa [hP₀_sym]) (hasFDerivAt_elemCLM rfl symLM symC P₀) (hasFDerivAt_const _ _)
      (hasFDerivAt_const _ _) (hasFDerivAt_const _ _) (hasFDerivAt_const _ _)
      (hasFDerivAt_const _ _) hℓ (fun v ↦ ?_) _ fun v ↦ ?_
    · ext i k; change (1 / 2 : ℝ) * (v k i + v i k) = (1 / 2 : ℝ) * (v i k + v k i); ring
    · simp only [zero_apply, transpose_zero, Matrix.zero_mul, trace_zero, dotProduct_zero,
        add_zero, hP₀_sym]
      have h1 : (vᵀᵀ * backpropGradP dz z₀).trace = (vᵀ * backpropGradP dz z₀).trace := by
        rw [transpose_transpose, ← Matrix.trace_transpose, Matrix.transpose_mul,
          (isSymm_backpropGradP dz z₀).eq, Matrix.trace_mul_comm]
      change (((1 / 2 : ℝ) • (v + vᵀ))ᵀ * backpropGradP dz z₀).trace =
        (vᵀ * backpropGradP dz z₀).trace
      rw [transpose_smul, transpose_add, Matrix.smul_mul, Matrix.add_mul, trace_smul, trace_add]
      dsimp only [w, dz] at h1 ⊢
      rw [h1, ← two_smul ℝ (vᵀ * backpropGradP _ z₀).trace, smul_smul]; norm_num
end BlockFDeriv

section BlockGradientTheorem
open scoped Matrix.Norms.Frobenius

private lemma hasGradientAt_matrix_of_hasFDerivAt {m n : Type*} [Fintype m] [Fintype n]
    {F : Matrix m n ℝ → ℝ} {G X : Matrix m n ℝ} (hF : HasFDerivAt F (traceTransposeCLM G) X) :
    HasGradientAt F G X := by
  rw [hasGradientAt_iff_isLittleO]
  have hF' := (@hasFDerivAt_iff_isLittleO ℝ _ (Matrix m n ℝ) _ Matrix.frobeniusNormedSpace
    ℝ _ _ F (traceTransposeCLM G) X).mp hF
  change (fun x' ↦ F x' - F X - ((x' - X)ᵀ * G).trace) =o[𝓝 X] _ at hF'
  simp_rw [trace_transpose_mul_eq_frobenius_inner] at hF'; exact hF'

private lemma hasGradientAt_euclid_of_hasFDerivAt {α : Type*} [Fintype α]
    {F : EuclideanSpace ℝ α → ℝ} {g : α → ℝ} {x₀ : EuclideanSpace ℝ α}
    (hF : HasFDerivAt F ((dotProductCLM g).comp (EuclideanSpace.equiv α ℝ).toContinuousLinearMap)
      x₀) : HasGradientAt F ((EuclideanSpace.equiv α ℝ).symm g) x₀ := by
  refine hasGradientAt_iff_hasFDerivAt.mpr (hF.congr_fderiv ?_)
  ext v; simp only [ContinuousLinearMap.comp_apply, dotProductCLM_apply,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
  rw [dotProduct_comm]; simp; rfl

/-- **Block-gradient corollary (`eqn:backprop_eqs`)**: varying `q, b, d` individually on
`EuclideanSpace ℝ _` and `P, A, C` individually on `Matrix` with Frobenius inner product. -/
theorem hasGradientAt_loss_comp_mixedQP_blocks {ι ιEq ιIneq : Type*} [Fintype ι] [Fintype ιEq]
    [Fintype ιIneq] [DecidableEq ι] [DecidableEq ιEq] [DecidableEq ιIneq] {P₀ : Matrix ι ι ℝ}
    {q₀ : ι → ℝ} {A₀ : Matrix ιEq ι ℝ} {b₀ : ιEq → ℝ} {C₀ : Matrix ιIneq ι ℝ} {d₀ : ιIneq → ℝ}
    {z₀ : ι → ℝ} {lam₀ : ιEq → ℝ} {mu₀ : ιIneq → ℝ}
    (hnd : IsNondegenerateMixedQPKKT P₀ q₀ A₀ b₀ C₀ d₀ z₀ lam₀ mu₀)
    {ℓ : (ι ⊕ (ιEq ⊕ ↥(mixedQPActiveFinset C₀ d₀ z₀)) → ℝ) → ℝ}
    {gζ : ι ⊕ (ιEq ⊕ ↥(mixedQPActiveFinset C₀ d₀ z₀)) → ℝ}
    (hℓ : HasFDerivAt ℓ (dotProductCLM gζ) (Sum.elim z₀ (Sum.elim lam₀
        (restrictActiveDual (mixedQPActiveFinset C₀ d₀ z₀) mu₀)))) :
    let J₀ := mixedQPActiveFinset C₀ d₀ z₀; let w := adjointRhs P₀ A₀ C₀ J₀ gζ
    let dz := adjointDz w; let dlam := adjointDlam w; let dmuJ := adjointDmuJ w
    let muJ₀ := restrictActiveDual J₀ mu₀
    let solve := fun P q A b C d ↦ (reducedKKTMatrix P A C J₀)⁻¹ *ᵥ reducedKKTRhs q b d J₀
    HasGradientAt (fun q' : EuclideanSpace ℝ ι ↦ ℓ (solve P₀ q'.ofLp A₀ b₀ C₀ d₀))
      ((EuclideanSpace.equiv ι ℝ).symm (backpropGradq dz)) ((EuclideanSpace.equiv ι ℝ).symm q₀) ∧
    HasGradientAt (fun b' : EuclideanSpace ℝ ιEq ↦ ℓ (solve P₀ q₀ A₀ b'.ofLp C₀ d₀))
      ((EuclideanSpace.equiv ιEq ℝ).symm (backpropGradb dlam))
      ((EuclideanSpace.equiv ιEq ℝ).symm b₀) ∧
    HasGradientAt (fun d' : EuclideanSpace ℝ ιIneq ↦ ℓ (solve P₀ q₀ A₀ b₀ C₀ d'.ofLp))
      ((EuclideanSpace.equiv ιIneq ℝ).symm (backpropGrad_d J₀ dmuJ))
      ((EuclideanSpace.equiv ιIneq ℝ).symm d₀) ∧
    HasGradientAt (fun A' : Matrix ιEq ι ℝ ↦ ℓ (solve P₀ q₀ A' b₀ C₀ d₀))
      (backpropGradA dlam z₀ lam₀ dz) A₀ ∧
    HasGradientAt (fun C' : Matrix ιIneq ι ℝ ↦ ℓ (solve P₀ q₀ A₀ b₀ C' d₀))
      (backpropGradC J₀ dmuJ z₀ muJ₀ dz) C₀ ∧
    HasGradientAt (fun M : Matrix ι ι ℝ ↦ ℓ (solve ((1 / 2 : ℝ) • (M + Mᵀ)) q₀ A₀ b₀ C₀ d₀))
      (backpropGradP dz z₀) P₀ := by
  intro J₀ w dz dlam dmuJ muJ₀ solve
  obtain ⟨hfq, hfb, hfd, hfA, hfC, hfP⟩ := hasFDerivAt_all_blocks (isSymm_of_posDef hnd.posDef)
    (isUnit_reducedKKTMatrix hnd.posDef A₀ C₀ J₀
      (by simpa [J₀, coe_mixedQPActiveFinset] using hnd.hasLICQ))
    hnd.isMixedQPKKT.to_reducedEqQPKKT hℓ
  exact ⟨hasGradientAt_euclid_of_hasFDerivAt hfq, hasGradientAt_euclid_of_hasFDerivAt hfb,
    hasGradientAt_euclid_of_hasFDerivAt hfd, hasGradientAt_matrix_of_hasFDerivAt hfA,
    hasGradientAt_matrix_of_hasFDerivAt hfC, hasGradientAt_matrix_of_hasFDerivAt hfP⟩

end BlockGradientTheorem
end ChainRuleBackprop
end Backpropagation
end Papers.arxiv_2410_06324
