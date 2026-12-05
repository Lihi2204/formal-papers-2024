module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyogi Choi, Woocheol Choi, Gwangil Kim,
   "Convergence result for the gradient-push algorithm and its application to boost up the
   Push-DIging algorithm", arXiv:2407.13564 (v1), https://arxiv.org/abs/2407.13564. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2407_13564.Algorithms
public import Papers.arxiv_2407_13564.PerronVec

import Mathlib.Topology.Compactness.Compact

/-!
# Spectral Mixing Contraction, Push-Sum Weight Convergence, and Prior Stepsize Remark

Establishes operator-norm bounds, spectral mixing contraction, push-sum weight convergence, and
the algebraic comparison remark from Sections 2 and 5 of
`Gradient_push_v33.tex` (`arXiv:2407.13564v1`):

- Weighted operator norm bounds (`piOpNorm_nonneg`, `piNorm_mulVec_le_piOpNorm`,
  `piOpNorm_le_of_forall`, `piNorm_pow_mulVec_le`, `piVecNorm_mixOp_le_piOpNorm`).
- **Lemma 5.2**: Kronecker operator-norm invariance
  $|||A \otimes I_d|||_{\pi \otimes \mathbf{1}_d} = |||A|||_\pi$ (`piVecOpNorm_eq_piOpNorm`).
- Strict spectral contraction $0 \le \rho := |||W - W^\infty|||_\pi < 1$
  (`piOpNorm_sub_wInfty_lt_one`) for every mixing matrix `W`.
- Positivity, total-weight conservation, uniform positive lower bound $\delta^{-1}$ and supremum
  `gpYInvSup`, and exponential reciprocal convergence
  $\bigl|1/y_j(t) - 1/(n\pi_j)\bigr| \le a \rho^t$ (Eq. `(1.6)`) for push-sum weights
  (`gpY_pos`, `sum_gpY`, `piNorm_gpY_sub_le`, `exists_pos_le_gpY`, `gpYInvSup`,
  `exists_inv_gpY_sub_le_mul_pow`).
- Prior-work stepsize threshold (`priorCKY2StepBound`, Eq. `(2.1)` / `\label{eq-4-20}`), the formal
  statement of Theorem 2.1 (`\label{thm-2-1}`, cited from `[CKY2]`, `arXiv:2302.08779`, unused by
  the proofs in this formalization), the repaired $O(1/L^2)$ bound Remark `\label{eq-2-10}`
  (`remark_eq_2_10`), and the uniform 2-agent $\rho = 0$ counterexample
  (`unifTwo_mixing_rho_eq_zero`).

## Main declarations

- `Papers.arxiv_2407_13564.piVecOpNorm_eq_piOpNorm` (Lemma `\label{lem-5-2}`)
- `Papers.arxiv_2407_13564.piOpNorm_sub_wInfty_lt_one`
- `Papers.arxiv_2407_13564.gpY_pos`, `Papers.arxiv_2407_13564.sum_gpY`,
  `Papers.arxiv_2407_13564.exists_pos_le_gpY`, `Papers.arxiv_2407_13564.gpYInvSup`,
  `Papers.arxiv_2407_13564.exists_inv_gpY_sub_le_mul_pow`
- `Papers.arxiv_2407_13564.priorCKY2StepBound`, `Papers.arxiv_2407_13564.PriorCKY2Statement`,
  `Papers.arxiv_2407_13564.remark_eq_2_10`,
  `Papers.arxiv_2407_13564.unifTwo_mixing_rho_eq_zero`

## Source correspondence

Corresponds to `Gradient_push_v33.tex` (`arXiv:2407.13564v1`):
- Section 2 (`\label{thm-2-1}`, $\rho < 1$).
- Section 5.

## Formalization Notes

Section 2 (line 359) asserts $\rho \in (0, 1)$ under Assumption `\label{ass-1}`, and Remark
`\label{eq-2-10}` (lines 367–370) divides by $\rho$. For the uniform 2-agent mixing matrix
`W = 1/2` (`unifTwo_mixing_rho_eq_zero`), all standing assumptions hold while $W = W^\infty$ and
$\rho = 0$. Thus `piOpNorm_sub_wInfty_lt_one` establishes $0 \le \rho < 1$, and `remark_eq_2_10`
and `PriorCKY2Statement` include the explicit nondegeneracy guard `0 < ρ`. Moreover, Equation
`\label{eq-4-20}` writes $\|1_n - n \pi\|_{\pi \otimes \mathbf{1}_d}$ for the $n$-vector
$1_n - n \pi \in \mathbb{R}^n$, which is formalised using the scalar weighted norm `piNorm`.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace InnerProductSpace BigOperators

namespace Papers.arxiv_2407_13564

section OperatorNorms

variable {n d : ℕ}

/-- The weighted-norm ratio set for a matrix `A` is bounded above. -/
private lemma bddAbove_piOpNorm_set {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    BddAbove {r : ℝ | ∃ v : Fin n → ℝ, v ≠ 0 ∧ r = piNorm π (A *ᵥ v) / piNorm π v} := by
  let M : ℝ := Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (π j / π i) * (A i j) ^ 2)
  refine ⟨M, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  have hv_pos : 0 < piNorm π v :=
    lt_of_le_of_ne (piNorm_nonneg π v) (Ne.symm (mt (piNorm_eq_zero_iff hπ).mp hv))
  rw [div_le_iff₀ hv_pos, ← sq_le_sq₀ (piNorm_nonneg _ _)
    (mul_nonneg (Real.sqrt_nonneg _) hv_pos.le)]
  rw [piNorm_sq hπ, mul_pow, piNorm_sq hπ]
  have hMsq : M ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (π j / π i) * (A i j) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (div_nonneg (hπ j).le (hπ i).le) (sq_nonneg _))
  rw [hMsq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun j : Fin n ↦ Real.sqrt (π j) * A i j)
    (g := fun j : Fin n ↦ (1 / Real.sqrt (π j)) * v j)
  have hfg : ∑ j : Fin n, (Real.sqrt (π j) * A i j) * ((1 / Real.sqrt (π j)) * v j) =
      (A *ᵥ v) i := by
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hs : Real.sqrt (π j) ≠ 0 := (Real.sqrt_pos.mpr (hπ j)).ne'
    field_simp
  have hf2 : ∑ j : Fin n, (Real.sqrt (π j) * A i j) ^ 2 = ∑ j : Fin n, π j * (A i j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt (hπ j).le]
  have hg2 : ∑ j : Fin n, ((1 / Real.sqrt (π j)) * v j) ^ 2 =
      ∑ j : Fin n, (1 / π j) * (v j) ^ 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (hπ j).le]
  rw [hfg, hf2, hg2] at hcs
  have hmul := mul_le_mul_of_nonneg_left hcs (div_nonneg zero_le_one (hπ i).le)
  refine hmul.trans_eq ?_
  rw [← mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Nonnegativity of `piOpNorm`. -/
theorem piOpNorm_nonneg {π : Fin n → ℝ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ piOpNorm π A := by
  rw [piOpNorm_def]
  apply Real.sSup_nonneg
  rintro r ⟨v, _, rfl⟩
  exact div_nonneg (piNorm_nonneg _ _) (piNorm_nonneg _ _)

/-- Operator-norm bound `piNorm π (A *ᵥ v) ≤ piOpNorm π A * piNorm π v`. -/
theorem piNorm_mulVec_le_piOpNorm {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    piNorm π (A *ᵥ v) ≤ piOpNorm π A * piNorm π v := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < piNorm π v :=
      lt_of_le_of_ne (piNorm_nonneg π v) (Ne.symm (mt (piNorm_eq_zero_iff hπ).mp hv))
    rw [← div_le_iff₀ hv_pos, piOpNorm_def]
    exact le_csSup (bddAbove_piOpNorm_set hπ A) ⟨v, hv, rfl⟩

/-- Upper bound characterization of `piOpNorm`: if `‖A v‖_π ≤ c ‖v‖_π` for all `v` and `0 ≤ c`,
then `|||A|||_π ≤ c`. -/
theorem piOpNorm_le_of_forall {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i)
    {A : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : Fin n → ℝ, piNorm π (A *ᵥ v) ≤ c * piNorm π v) :
    piOpNorm π A ≤ c := by
  rw [piOpNorm_def]
  apply Real.sSup_le _ hc
  rintro r ⟨v, hv, rfl⟩
  have hv_pos : 0 < piNorm π v :=
    lt_of_le_of_ne (piNorm_nonneg π v) (Ne.symm (mt (piNorm_eq_zero_iff hπ).mp hv))
  exact (div_le_iff₀ hv_pos).mpr (h v)

/-- Submultiplicativity of `piOpNorm` on powers: `‖A ^ t *ᵥ v‖_π ≤ (|||A|||_π) ^ t * ‖v‖_π`. -/
theorem piNorm_pow_mulVec_le {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix (Fin n) (Fin n) ℝ) (t : ℕ) (v : Fin n → ℝ) :
    piNorm π ((A ^ t) *ᵥ v) ≤ (piOpNorm π A) ^ t * piNorm π v := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc piNorm π (A *ᵥ ((A ^ t) *ᵥ v))
        ≤ piOpNorm π A * piNorm π ((A ^ t) *ᵥ v) := piNorm_mulVec_le_piOpNorm hπ A _
      _ ≤ piOpNorm π A * ((piOpNorm π A) ^ t * piNorm π v) :=
          mul_le_mul_of_nonneg_left ih (piOpNorm_nonneg A)
      _ = (piOpNorm π A) ^ (t + 1) * piNorm π v := by rw [pow_succ', mul_assoc]

/-- Direct Kronecker norm bound: `‖(A ⊗ I_d) w‖_{π⊗1_d} ≤ |||A|||_π * ‖w‖_{π⊗1_d}` for all
`w : Fin n → EuclideanSpace ℝ (Fin d)`. -/
theorem piVecNorm_mixOp_le_piOpNorm {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    piVecNorm π (mixOp A w) ≤ piOpNorm π A * piVecNorm π w := by
  rw [← sq_le_sq₀ (piVecNorm_nonneg _ _) (mul_nonneg (piOpNorm_nonneg A) (piVecNorm_nonneg _ _)),
    mul_pow, piVecNorm_sq hπ, piVecNorm_sq hπ]
  have hdecomp_lhs : ∑ i : Fin n, (1 / π i) * ‖mixOp A w i‖ ^ 2 =
      ∑ k : Fin d, (piNorm π (A *ᵥ fun j ↦ w j k)) ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, piNorm_sq hπ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mixOp_apply, Matrix.mulVec, dotProduct]
  have hdecomp_rhs : ∑ j : Fin n, (1 / π j) * ‖w j‖ ^ 2 =
      ∑ k : Fin d, (piNorm π (fun j ↦ w j k)) ^ 2 := by
    simp_rw [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, piNorm_sq hπ, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hdecomp_lhs, hdecomp_rhs, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hk := piNorm_mulVec_le_piOpNorm hπ A (fun j ↦ w j k)
  simpa [mul_pow] using pow_le_pow_left₀ (piNorm_nonneg _ _) hk 2

/-- Kronecker operator-norm invariance: for any $n \times n$ real matrix $A$ and positive weights
$\pi$, the Kronecker operator norm equals the scalar $\pi$-operator norm
$|||A \otimes I_d|||_{\pi \otimes \mathbf{1}_d} = |||A|||_\pi$ (when $d \ge 1$). -/
theorem piVecOpNorm_eq_piOpNorm [NeZero d] {π : Fin n → ℝ} (hπ : ∀ i, 0 < π i)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    piVecOpNorm (d := d) π A = piOpNorm π A := by
  have hbdd_vec : BddAbove {r : ℝ | ∃ w : Fin n → EuclideanSpace ℝ (Fin d),
      w ≠ 0 ∧ r = piVecNorm π (mixOp A w) / piVecNorm π w} := by
    refine ⟨piOpNorm π A, ?_⟩
    rintro r ⟨w, hw, rfl⟩
    have hw_pos : 0 < piVecNorm π w :=
      lt_of_le_of_ne (piVecNorm_nonneg π w) (Ne.symm (mt (piVecNorm_eq_zero_iff hπ).mp hw))
    exact (div_le_iff₀ hw_pos).mpr (piVecNorm_mixOp_le_piOpNorm hπ A w)
  apply le_antisymm
  · rw [piVecOpNorm_def]
    refine Real.sSup_le ?_ (piOpNorm_nonneg A)
    rintro r ⟨w, hw, rfl⟩
    have hw_pos : 0 < piVecNorm π w :=
      lt_of_le_of_ne (piVecNorm_nonneg π w) (Ne.symm (mt (piVecNorm_eq_zero_iff hπ).mp hw))
    exact (div_le_iff₀ hw_pos).mpr (piVecNorm_mixOp_le_piOpNorm hπ A w)
  · rw [piOpNorm_def]
    refine Real.sSup_le ?_ (by
      rw [piVecOpNorm_def]
      apply Real.sSup_nonneg
      rintro r ⟨w, _, rfl⟩
      exact div_nonneg (piVecNorm_nonneg _ _) (piVecNorm_nonneg _ _))
    rintro r ⟨v, hv, rfl⟩
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single (0 : Fin d) (1 : ℝ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let w : Fin n → EuclideanSpace ℝ (Fin d) := kronVec v e₀
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hv
      ext j
      have hj := congrFun (congrArg (fun u ↦ u.ofLp) (congrFun hw0 j)) 0
      simpa [w, kronVec_apply, e₀, PiLp.single_apply] using hj
    have hw_norm : piVecNorm π w = piNorm π v := by
      rw [piVecNorm_def, piNorm_def]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [w, kronVec_apply, norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs]
    have hAw_norm : piVecNorm π (mixOp A w) = piNorm π (A *ᵥ v) := by
      have hAw : mixOp A w = kronVec (A *ᵥ v) e₀ := by
        refine funext fun i ↦ ?_
        simp only [mixOp_apply, w, kronVec_apply, Matrix.mulVec, dotProduct, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul]
      rw [hAw, piVecNorm_def, piNorm_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [kronVec_apply, norm_smul, he₀, mul_one, Real.norm_eq_abs, sq_abs]
    rw [← hw_norm, ← hAw_norm, piVecOpNorm_def]
    exact le_csSup hbdd_vec ⟨w, hw_ne, rfl⟩

/-- Strict spectral contraction of the mixing operator: for any mixing matrix `W` on `Fin n`
(`0 < n`) and its Perron vector `π`, the spectral contraction constant
$\rho = |||W - W^\infty|||_\pi$ satisfies $0 \le \rho < 1$. -/
theorem piOpNorm_sub_wInfty_lt_one [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsMixingMatrix W) :
    piOpNorm hW.perronVec (W - wInfty hW.perronVec) < 1 := by
  set π := hW.perronVec
  have hπ : ∀ i, 0 < π i := hW.perronVec_pos
  have hsum : ∑ i : Fin n, π i = 1 := hW.sum_perronVec
  have hWπ : W *ᵥ π = π := hW.mulVec_perronVec
  set A : Matrix (Fin n) (Fin n) ℝ := W - wInfty π
  let S : Set (Fin n → ℝ) := {v | piNorm π v = 1}
  have hS_closed : IsClosed S := isClosed_eq (continuous_piNorm π) continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    let R : ℝ := Real.sqrt (Finset.univ.sup' Finset.univ_nonempty π)
    refine ⟨R, fun v hv ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    have hvi : (1 / π i) * (v i) ^ 2 ≤ (piNorm π v) ^ 2 := by
      rw [piNorm_sq hπ]
      exact Finset.single_le_sum (f := fun j ↦ (1 / π j) * (v j) ^ 2)
        (fun j _ ↦ mul_nonneg (div_nonneg zero_le_one (hπ j).le) (sq_nonneg _)) (Finset.mem_univ i)
    have h1 : (piNorm π v) ^ 2 = 1 := by rw [hv, one_pow]
    rw [h1] at hvi
    have hsq : (v i) ^ 2 ≤ π i := by
      have hmul := mul_le_mul_of_nonneg_left hvi (hπ i).le
      have hcancel : π i * ((1 / π i) * (v i) ^ 2) = (v i) ^ 2 := by
        have hπ0 : π i ≠ 0 := (hπ i).ne'
        field_simp
      linarith
    have hle_sup : π i ≤ Finset.univ.sup' Finset.univ_nonempty π :=
      Finset.le_sup' π (Finset.mem_univ i)
    rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (hsq.trans hle_sup)
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hS_ne : S.Nonempty := by
    let e0 : Fin n → ℝ := fun i ↦ if i = 0 then Real.sqrt (π 0) else 0
    refine ⟨e0, ?_⟩
    rw [Set.mem_ofPred_eq, piNorm_def]
    have hsum_e0 : ∑ j : Fin n, (1 / π j) * (e0 j) ^ 2 = 1 := by
      rw [Finset.sum_eq_single (0 : Fin n)]
      · simp only [e0, ↓reduceIte, Real.sq_sqrt (hπ 0).le]
        exact one_div_mul_cancel (hπ 0).ne'
      · intro j _ hj; simp [e0, hj]
      · intro h; exact absurd (Finset.mem_univ 0) h
    rw [hsum_e0, Real.sqrt_one]
  have hcont_Av : Continuous (fun v : Fin n → ℝ ↦ piNorm π (A *ᵥ v)) :=
    (continuous_piNorm π).comp (Matrix.mulVecLin A).continuous_of_finiteDimensional
  obtain ⟨v₀, hv₀S, hv₀_max⟩ := hS_compact.exists_isMaxOn hS_ne hcont_Av.continuousOn
  have hle_max : piOpNorm π A ≤ piNorm π (A *ᵥ v₀) := by
    refine piOpNorm_le_of_forall hπ (piNorm_nonneg _ _) fun v ↦ ?_
    by_cases hv : v = 0
    · subst hv; simp
    · have hv_pos : 0 < piNorm π v :=
        lt_of_le_of_ne (piNorm_nonneg π v) (Ne.symm (mt (piNorm_eq_zero_iff hπ).mp hv))
      let u : Fin n → ℝ := (piNorm π v)⁻¹ • v
      have huS : u ∈ S := by
        change piNorm π u = 1
        rw [piNorm_smul π, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
      have hu_le : piNorm π (A *ᵥ u) ≤ piNorm π (A *ᵥ v₀) := hv₀_max huS
      rw [Matrix.mulVec_smul, piNorm_smul π, abs_of_pos (inv_pos.mpr hv_pos),
        inv_mul_le_iff₀ hv_pos] at hu_le
      linarith
  have hlt_one : piNorm π (A *ᵥ v₀) < 1 := by
    let c : ℝ := ∑ j : Fin n, v₀ j
    let z : Fin n → ℝ := v₀ - c • π
    have hAz : A *ᵥ v₀ = W *ᵥ z := by
      have h1 : wInfty π *ᵥ v₀ = c • π := by
        ext i
        simp only [Matrix.mulVec, dotProduct, wInfty_apply, Pi.smul_apply, smul_eq_mul, c]
        rw [← Finset.mul_sum, mul_comm]
      rw [Matrix.sub_mulVec, h1, Matrix.mulVec_sub, Matrix.mulVec_smul, hWπ]
    have hpyth : (piNorm π z) ^ 2 + c ^ 2 = (piNorm π v₀) ^ 2 := by
      rw [piNorm_sq hπ, piNorm_sq hπ]
      have hsum_z : ∑ j : Fin n, (1 / π j) * (v₀ j - c * π j) ^ 2 =
          (∑ j : Fin n, (1 / π j) * (v₀ j) ^ 2) - 2 * c * (∑ j : Fin n, v₀ j) +
            c ^ 2 * (∑ j : Fin n, π j) := by
        have hterm : ∀ j : Fin n, (1 / π j) * (v₀ j - c * π j) ^ 2 =
            (1 / π j) * (v₀ j) ^ 2 - 2 * c * v₀ j + c ^ 2 * π j := fun j ↦ by
          have hπj : π j ≠ 0 := (hπ j).ne'
          field_simp; ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [hsum_z, hsum]
      dsimp only [c]
      ring
    let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
    have he0 : ‖e0‖ = 1 := by simp [e0]
    let x : Fin n → EuclideanSpace ℝ (Fin 1) := kronVec z e0
    have hx_norm : piVecNorm π x = piNorm π z := by
      rw [piVecNorm_def, piNorm_def]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [x, kronVec_apply, norm_smul, he0, mul_one, Real.norm_eq_abs, sq_abs]
    have hJx_norm : piVecNorm π (mixOp W x) = piNorm π (W *ᵥ z) := by
      have hJx : mixOp W x = kronVec (W *ᵥ z) e0 := by
        refine funext fun i ↦ ?_
        simp only [mixOp_apply, x, kronVec_apply, Matrix.mulVec, dotProduct, Finset.sum_smul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_smul]
      rw [hJx, piVecNorm_def, piNorm_def]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [kronVec_apply, norm_smul, he0, mul_one, Real.norm_eq_abs, sq_abs]
    have hWz_le : piNorm π (W *ᵥ z) ≤ piNorm π z := by
      rw [← hJx_norm, ← hx_norm]
      exact piVecNorm_mixOp_le hW.mem_colStochastic hπ hWπ x
    have hv₀_norm : piNorm π v₀ = 1 := hv₀S
    have hz_le_one : piNorm π z ≤ 1 := by
      have hsq : (piNorm π z) ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg c]
      exact (sq_le_sq₀ (piNorm_nonneg _ _) zero_le_one).mp hsq
    rw [hAz]
    refine (hWz_le.trans hz_le_one).lt_of_ne ?_
    intro hWz1
    have hz1 : piNorm π z = 1 := le_antisymm hz_le_one (hWz1 ▸ hWz_le)
    have hc0 : c = 0 := by nlinarith
    have hJx_eq : piVecNorm π (mixOp W x) = piVecNorm π x := by
      rw [hJx_norm, hx_norm, hWz1, hz1]
    obtain ⟨ζ, hζ⟩ := (piVecNorm_mixOp_eq_iff hW hπ hWπ x).mp hJx_eq
    have hz_prop : ∀ j : Fin n, z j = π j * ζ 0 := fun j ↦ by
      have h := congrFun (congrArg (fun u ↦ u.ofLp) (hζ j)) 0
      simpa [x, kronVec_apply, e0, PiLp.single_apply] using h
    have hsum_z0 : ∑ j : Fin n, z j = 0 := by
      simp only [z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hsum, mul_one, c, sub_self]
    have hζ0 : ζ 0 = 0 := by
      have h : ∑ j : Fin n, π j * ζ 0 = 0 := by
        simpa [hz_prop] using hsum_z0
      rw [← Finset.sum_mul, hsum, one_mul] at h
      exact h
    have hz0 : z = 0 := by
      ext j
      change z j = 0
      rw [hz_prop j, hζ0, mul_zero]
    rw [hz0, piNorm_zero] at hz1
    norm_num at hz1
  exact hle_max.trans_lt hlt_one

end OperatorNorms

section PushSumWeights

variable {n : ℕ}

/-- Every push-sum scalar weight `gpY W t i` is strictly positive for all `t : ℕ` and `i : Fin n`
when `W` is a mixing matrix. -/
theorem gpY_pos {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W) (t : ℕ) (i : Fin n) :
    0 < gpY W t i := by
  induction t generalizing i with
  | zero => simp [gpY_zero]
  | succ t ih =>
    rw [gpY_succ]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (hW.nonneg i j) (ih j).le)
      ⟨i, Finset.mem_univ i, mul_pos (hW.diag_pos i) (ih i)⟩

/-- Conservation of total push-sum weight: `∑ i, gpY W t i = n` for all `t : ℕ`. -/
theorem sum_gpY {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W ∈ Matrix.colStochastic ℝ (Fin n)) (t : ℕ) :
    ∑ i : Fin n, gpY W t i = (n : ℝ) := by
  induction t with
  | zero => simp [gpY_zero]
  | succ t ih =>
    rw [gpY_succ, Matrix.sum_mulVec_of_mem_colStochastic hW, ih]

/-- Exponential convergence of `y(t) - n π` in `piNorm`:
`‖y(t) - n π‖_π ≤ ρ^t ‖1_n - n π‖_π` for every `t : ℕ`, where `ρ = |||W - W^∞|||_π`. -/
theorem piNorm_gpY_sub_le [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    (t : ℕ) :
    piNorm hW.perronVec (gpY W t - (n : ℝ) • hW.perronVec) ≤
      (piOpNorm hW.perronVec (W - wInfty hW.perronVec)) ^ t *
        piNorm hW.perronVec ((fun _ ↦ (1 : ℝ)) - (n : ℝ) • hW.perronVec) := by
  set π := hW.perronVec
  set A := W - wInfty π
  have hstep : ∀ s : ℕ, gpY W (s + 1) - (n : ℝ) • π = A *ᵥ (gpY W s - (n : ℝ) • π) := by
    intro s
    have hWinf_y : wInfty π *ᵥ gpY W s = (n : ℝ) • π := by
      ext i
      simp only [Matrix.mulVec, dotProduct, wInfty_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, sum_gpY hW.mem_colStochastic s, mul_comm]
    have hWinf_pi : wInfty π *ᵥ ((n : ℝ) • π) = (n : ℝ) • π := by
      ext i
      simp only [Matrix.mulVec, dotProduct, wInfty_apply, Pi.smul_apply, smul_eq_mul]
      rw [← Finset.mul_sum, ← Finset.mul_sum, hW.sum_perronVec, mul_one, mul_comm]
    rw [gpY_succ, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul,
      hW.mulVec_perronVec, hWinf_y, hWinf_pi]
    ext i
    simp [π]
  have hrec : gpY W t - (n : ℝ) • π = (A ^ t) *ᵥ ((fun _ ↦ (1 : ℝ)) - (n : ℝ) • π) := by
    induction t with
    | zero => simp [gpY_zero]
    | succ t ih =>
      rw [hstep t, ih, Matrix.mulVec_mulVec, ← pow_succ']
  rw [hrec]
  exact piNorm_pow_mulVec_le hW.perronVec_pos A t _

/-- Uniform positive lower bound on `gpY W t i` over all `t : ℕ` and `i : Fin n`: there exists
`c > 0` such that `c ≤ gpY W t i` for all `t, i` (finiteness of $\delta = \sup_{t,i} 1 / y_i(t)$).
-/
theorem exists_pos_le_gpY [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, ∀ i : Fin n, c ≤ gpY W t i := by
  set π := hW.perronVec
  set ρ := piOpNorm π (W - wInfty π)
  have hρ_nn : 0 ≤ ρ := piOpNorm_nonneg _
  have hρ_lt : ρ < 1 := piOpNorm_sub_wInfty_lt_one hW
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let πmin : ℝ := Finset.univ.inf' Finset.univ_nonempty π
  have hπmin_pos : 0 < πmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hW.perronVec_pos i
  have hπ_ge : ∀ i : Fin n, πmin ≤ π i := fun i ↦ Finset.inf'_le π (Finset.mem_univ i)
  have hπ_le_one : ∀ i : Fin n, π i ≤ 1 := fun i ↦ by
    have h := Finset.single_le_sum (f := π) (fun j _ ↦ (hW.perronVec_pos j).le) (Finset.mem_univ i)
    linarith [hW.sum_perronVec]
  let C₀ : ℝ := piNorm π ((fun _ ↦ (1 : ℝ)) - (n : ℝ) • π)
  have hcoord_err : ∀ t : ℕ, ∀ i : Fin n, |gpY W t i - (n : ℝ) * π i| ≤ ρ ^ t * C₀ := by
    intro t i
    have h1 : |gpY W t i - (n : ℝ) * π i| ≤ piNorm π (gpY W t - (n : ℝ) • π) := by
      have hsq : (gpY W t i - (n : ℝ) * π i) ^ 2 ≤ (piNorm π (gpY W t - (n : ℝ) • π)) ^ 2 := by
        rw [piNorm_sq hW.perronVec_pos]
        have hsingle := Finset.single_le_sum
          (f := fun j ↦ (1 / π j) * ((gpY W t - (n : ℝ) • π) j) ^ 2)
          (fun j _ ↦ mul_nonneg (div_nonneg zero_le_one (hW.perronVec_pos j).le) (sq_nonneg _))
          (Finset.mem_univ i)
        have h1le : 1 ≤ 1 / π i := (one_le_div (hW.perronVec_pos i)).mpr (hπ_le_one i)
        have hmul : (gpY W t i - (n : ℝ) * π i) ^ 2 ≤
            (1 / π i) * (gpY W t i - (n : ℝ) * π i) ^ 2 := by
          nlinarith [sq_nonneg (gpY W t i - (n : ℝ) * π i)]
        simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hmul.trans hsingle
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (piNorm_nonneg _ _))
    exact h1.trans (piNorm_gpY_sub_le hW t)
  have hlim : Filter.Tendsto (fun t : ℕ ↦ ρ ^ t * C₀) Filter.atTop (nhds 0) := by
    simpa [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nn hρ_lt).mul_const C₀
  have hhalf_pos : 0 < (n : ℝ) * πmin / 2 := by positivity
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hhalf_pos))
  let cTail : ℝ := (n : ℝ) * πmin / 2
  by_cases hT0 : T = 0
  · refine ⟨cTail, hhalf_pos, fun t i ↦ ?_⟩
    have hlt : ρ ^ t * C₀ < cTail := hT t (by omega)
    have herr := (abs_sub_le_iff.mp (hcoord_err t i)).2
    have hge : (n : ℝ) * πmin ≤ (n : ℝ) * π i :=
      mul_le_mul_of_nonneg_left (hπ_ge i) hn_pos.le
    dsimp only [cTail] at hlt ⊢
    linarith
  · have hrange_ne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr hT0
    let cInit : ℝ := (Finset.range T ×ˢ (Finset.univ : Finset (Fin n))).inf'
      (hrange_ne.product Finset.univ_nonempty) (fun p ↦ gpY W p.1 p.2)
    have hcInit_pos : 0 < cInit :=
      (Finset.lt_inf'_iff (hrange_ne.product Finset.univ_nonempty)).mpr
        fun p _ ↦ gpY_pos hW p.1 p.2
    refine ⟨min cTail cInit, lt_min hhalf_pos hcInit_pos, fun t i ↦ ?_⟩
    by_cases ht : t < T
    · refine (min_le_right _ _).trans ?_
      exact Finset.inf'_le (fun p : ℕ × Fin n ↦ gpY W p.1 p.2)
        (Finset.mem_product.mpr ⟨Finset.mem_range.mpr ht, Finset.mem_univ i⟩ : (t, i) ∈ _)
    · have hlt : ρ ^ t * C₀ < cTail := hT t (Nat.le_of_not_lt ht)
      have herr := (abs_sub_le_iff.mp (hcoord_err t i)).2
      have hge : (n : ℝ) * πmin ≤ (n : ℝ) * π i :=
        mul_le_mul_of_nonneg_left (hπ_ge i) hn_pos.le
      dsimp only [cTail] at hlt ⊢
      exact (min_le_left _ _).trans (by linarith)

/-- Exponential convergence of push-sum weight reciprocals: for any mixing matrix `W` on `Fin n`
(`0 < n`), there exists `a > 0` such that
$\bigl|\frac{1}{y_j(t)} - \frac{1}{n \pi_j}\bigr| \le a \rho^t$ for all $t \in \mathbb{N}$ and
$j \in \{1, \dots, n\}$, where $\rho = |||W - W^\infty|||_\pi \in [0, 1)$. -/
theorem exists_inv_gpY_sub_le_mul_pow [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsMixingMatrix W) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℕ, ∀ j : Fin n,
      |(gpY W t j)⁻¹ - ((n : ℝ) * hW.perronVec j)⁻¹| ≤
        a * (piOpNorm hW.perronVec (W - wInfty hW.perronVec)) ^ t := by
  set π := hW.perronVec
  set ρ := piOpNorm π (W - wInfty π)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_le_gpY hW
  let πmin : ℝ := Finset.univ.inf' Finset.univ_nonempty π
  have hπmin_pos : 0 < πmin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hW.perronVec_pos i
  have hπ_ge : ∀ i : Fin n, πmin ≤ π i := fun i ↦ Finset.inf'_le π (Finset.mem_univ i)
  have hπ_le_one : ∀ i : Fin n, π i ≤ 1 := fun i ↦ by
    have h := Finset.single_le_sum (f := π) (fun j _ ↦ (hW.perronVec_pos j).le) (Finset.mem_univ i)
    linarith [hW.sum_perronVec]
  let C₀ : ℝ := piNorm π ((fun _ ↦ (1 : ℝ)) - (n : ℝ) • π)
  let a : ℝ := (C₀ + 1) / (c * ((n : ℝ) * πmin))
  have ha_pos : 0 < a := div_pos (by linarith [piNorm_nonneg π ((fun _ ↦ (1 : ℝ)) - (n : ℝ) • π)])
    (mul_pos hc_pos (mul_pos hn_pos hπmin_pos))
  refine ⟨a, ha_pos, fun t j ↦ ?_⟩
  have hy_pos : 0 < gpY W t j := gpY_pos hW t j
  have hnπ_pos : 0 < (n : ℝ) * π j := mul_pos hn_pos (hW.perronVec_pos j)
  have hdiff_eq : (gpY W t j)⁻¹ - ((n : ℝ) * π j)⁻¹ =
      ((n : ℝ) * π j - gpY W t j) / (gpY W t j * ((n : ℝ) * π j)) := by
    have h1 : gpY W t j ≠ 0 := hy_pos.ne'
    have h2 : (n : ℝ) * π j ≠ 0 := hnπ_pos.ne'
    have h3 : π j ≠ 0 := (hW.perronVec_pos j).ne'
    field_simp
  rw [hdiff_eq, abs_div, abs_of_pos (mul_pos hy_pos hnπ_pos), abs_sub_comm]
  have hnum : |gpY W t j - (n : ℝ) * π j| ≤ ρ ^ t * C₀ := by
    have h1 : |gpY W t j - (n : ℝ) * π j| ≤ piNorm π (gpY W t - (n : ℝ) • π) := by
      have hsq : (gpY W t j - (n : ℝ) * π j) ^ 2 ≤ (piNorm π (gpY W t - (n : ℝ) • π)) ^ 2 := by
        rw [piNorm_sq hW.perronVec_pos]
        have hsingle := Finset.single_le_sum
          (f := fun k ↦ (1 / π k) * ((gpY W t - (n : ℝ) • π) k) ^ 2)
          (fun k _ ↦ mul_nonneg (div_nonneg zero_le_one (hW.perronVec_pos k).le) (sq_nonneg _))
          (Finset.mem_univ j)
        have h1le : 1 ≤ 1 / π j := (one_le_div (hW.perronVec_pos j)).mpr (hπ_le_one j)
        have hmul : (gpY W t j - (n : ℝ) * π j) ^ 2 ≤
            (1 / π j) * (gpY W t j - (n : ℝ) * π j) ^ 2 := by
          nlinarith [sq_nonneg (gpY W t j - (n : ℝ) * π j)]
        simpa [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hmul.trans hsingle
      rw [← Real.sqrt_sq_eq_abs]
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (piNorm_nonneg _ _))
    exact h1.trans (piNorm_gpY_sub_le hW t)
  have hden : c * ((n : ℝ) * πmin) ≤ gpY W t j * ((n : ℝ) * π j) :=
    mul_le_mul (hc_le t j) (mul_le_mul_of_nonneg_left (hπ_ge j) hn_pos.le)
      (mul_pos hn_pos hπmin_pos).le hy_pos.le
  have hnum' : |gpY W t j - (n : ℝ) * π j| ≤ (C₀ + 1) * ρ ^ t := by
    have hρt : 0 ≤ ρ ^ t := pow_nonneg (piOpNorm_nonneg _) t
    nlinarith
  have hC0_nn : 0 ≤ C₀ := piNorm_nonneg _ _
  have hρt_nn : 0 ≤ ρ ^ t := pow_nonneg (piOpNorm_nonneg _) t
  calc |gpY W t j - (n : ℝ) * π j| / (gpY W t j * ((n : ℝ) * π j))
      ≤ ((C₀ + 1) * ρ ^ t) / (c * ((n : ℝ) * πmin)) :=
        div_le_div₀ (mul_nonneg (by linarith) hρt_nn) hnum'
          (mul_pos hc_pos (mul_pos hn_pos hπmin_pos)) hden
    _ = a * ρ ^ t := by
        dsimp only [a]
        ring

/-- Supremum $\delta = \sup_{t \in \mathbb{N}} \max_{i} y_i(t)^{-1}$ of reciprocal push-sum
weights. -/
noncomputable def gpYInvSup [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⨆ t : ℕ, Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ (gpY W t i)⁻¹)

/-- Definitional unfolding of `gpYInvSup`. -/
theorem gpYInvSup_def [NeZero n] (W : Matrix (Fin n) (Fin n) ℝ) :
    gpYInvSup W =
      ⨆ t : ℕ, Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ (gpY W t i)⁻¹) := rfl

private lemma bddAbove_gpYInvSup [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsMixingMatrix W) :
    BddAbove (Set.range fun t : ℕ ↦
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ (gpY W t i)⁻¹)) := by
  obtain ⟨c, hc_pos, hc_le⟩ := exists_pos_le_gpY hW
  refine ⟨c⁻¹, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact Finset.sup'_le _ _ fun i _ ↦ inv_anti₀ hc_pos (hc_le t i)

/-- Every reciprocal push-sum weight `(gpY W t i)⁻¹` is bounded above by `gpYInvSup W`. -/
theorem inv_gpY_le_gpYInvSup [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsMixingMatrix W) (t : ℕ) (i : Fin n) :
    (gpY W t i)⁻¹ ≤ gpYInvSup W := by
  rw [gpYInvSup_def]
  refine (Finset.le_sup' (fun j : Fin n ↦ (gpY W t j)⁻¹) (Finset.mem_univ i)).trans ?_
  exact le_ciSup (bddAbove_gpYInvSup hW) t

/-- Strict positivity of `gpYInvSup W` for any mixing matrix `W`. -/
theorem gpYInvSup_pos [NeZero n] {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W) :
    0 < gpYInvSup W :=
  lt_of_lt_of_le (inv_pos.mpr (gpY_pos hW 0 0)) (inv_gpY_le_gpYInvSup hW 0 0)

end PushSumWeights

section Section2ErrataAndRemark

/-- Prior-work stepsize threshold $Q$ for $L$-smooth local costs and $\beta$-strongly convex
aggregate objective. -/
noncomputable def priorCKY2StepBound {n : ℕ} (π : Fin n → ℝ) (β L δ ρ : ℝ) : ℝ :=
  let γ := β * L / (β + L)
  let q := (n : ℝ) * γ / (4 * L * δ)
  let e := piNorm π ((fun _ ↦ (1 : ℝ)) - (n : ℝ) • π)
  let s := Real.sqrt (∑ j : Fin n, 1 / π j)
  q * (1 - ρ) / (L * ρ * (δ * q + δ * e + s))

/-- Definitional unfolding of `priorCKY2StepBound`. -/
theorem priorCKY2StepBound_def {n : ℕ} (π : Fin n → ℝ) (β L δ ρ : ℝ) :
    priorCKY2StepBound π β L δ ρ =
      let γ := β * L / (β + L)
      let q := (n : ℝ) * γ / (4 * L * δ)
      let e := piNorm π ((fun _ ↦ (1 : ℝ)) - (n : ℝ) • π)
      let s := Real.sqrt (∑ j : Fin n, 1 / π j)
      q * (1 - ρ) / (L * ρ * (δ * q + δ * e + s)) := rfl

/-- Formal comparison statement for the cited `[CKY2]` (`arXiv:2302.08779`) $O(1/L^2)$ stepsize
convergence bound on `gpZ12`, including the nondegeneracy guard `0 < ρ` and uniform neighborhood
constant `K₂` independent of `α` and `x₀`. This unrefereed prior result is formalized only as a
comparison statement and is not assumed by any theorem proved in this formalization. -/
def PriorCKY2Statement : Prop :=
  ∀ {n d : ℕ} [NeZero n] [NeZero d] {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {β L : ℝ}, 0 < β → 0 < L →
    0 < piOpNorm hW.perronVec (W - wInfty hW.perronVec) →
    ∀ {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
      {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
    (∀ j, TauCeti.HasLipschitzGrad L (f j) (g j)) →
    StrongConvexOn Set.univ β (fun x ↦ ∑ j : Fin n, f j x) →
    ∀ {xStar : EuclideanSpace ℝ (Fin d)},
    IsMinOn (fun x ↦ ∑ j : Fin n, f j x) Set.univ xStar →
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧
      ∀ {α : ℝ}, 0 < α → α ≤ 2 / (L + β) →
      α < priorCKY2StepBound hW.perronVec β L (gpYInvSup W)
        (piOpNorm hW.perronVec (W - wInfty hW.perronVec)) →
      ∀ x₀ : Fin n → EuclideanSpace ℝ (Fin d),
        ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ K₁ : ℝ, 0 ≤ K₁ ∧
          ∀ t : ℕ, ∀ i : Fin n, ‖gpZ12 W g α x₀ t i - xStar‖ ≤ K₁ * q ^ t + K₂ * α

/-- Definitional unfolding of `PriorCKY2Statement`. -/
theorem priorCKY2Statement_def :
    PriorCKY2Statement =
      (∀ {n d : ℕ} [NeZero n] [NeZero d] {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
        {β L : ℝ}, 0 < β → 0 < L →
        0 < piOpNorm hW.perronVec (W - wInfty hW.perronVec) →
        ∀ {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
          {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
        (∀ j, TauCeti.HasLipschitzGrad L (f j) (g j)) →
        StrongConvexOn Set.univ β (fun x ↦ ∑ j : Fin n, f j x) →
        ∀ {xStar : EuclideanSpace ℝ (Fin d)},
        IsMinOn (fun x ↦ ∑ j : Fin n, f j x) Set.univ xStar →
        ∃ K₂ : ℝ, 0 ≤ K₂ ∧
          ∀ {α : ℝ}, 0 < α → α ≤ 2 / (L + β) →
          α < priorCKY2StepBound hW.perronVec β L (gpYInvSup W)
            (piOpNorm hW.perronVec (W - wInfty hW.perronVec)) →
          ∀ x₀ : Fin n → EuclideanSpace ℝ (Fin d),
            ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ K₁ : ℝ, 0 ≤ K₁ ∧
              ∀ t : ℕ, ∀ i : Fin n, ‖gpZ12 W g α x₀ t i - xStar‖ ≤ K₁ * q ^ t + K₂ * α) := rfl

/-- Characterization of `PriorCKY2Statement`. -/
@[simp]
theorem priorCKY2Statement_iff :
    PriorCKY2Statement ↔
      (∀ {n d : ℕ} [NeZero n] [NeZero d] {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
        {β L : ℝ}, 0 < β → 0 < L →
        0 < piOpNorm hW.perronVec (W - wInfty hW.perronVec) →
        ∀ {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
          {g : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)},
        (∀ j, TauCeti.HasLipschitzGrad L (f j) (g j)) →
        StrongConvexOn Set.univ β (fun x ↦ ∑ j : Fin n, f j x) →
        ∀ {xStar : EuclideanSpace ℝ (Fin d)},
        IsMinOn (fun x ↦ ∑ j : Fin n, f j x) Set.univ xStar →
        ∃ K₂ : ℝ, 0 ≤ K₂ ∧
          ∀ {α : ℝ}, 0 < α → α ≤ 2 / (L + β) →
          α < priorCKY2StepBound hW.perronVec β L (gpYInvSup W)
            (piOpNorm hW.perronVec (W - wInfty hW.perronVec)) →
          ∀ x₀ : Fin n → EuclideanSpace ℝ (Fin d),
            ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ K₁ : ℝ, 0 ≤ K₁ ∧
              ∀ t : ℕ, ∀ i : Fin n, ‖gpZ12 W g α x₀ t i - xStar‖ ≤ K₁ * q ^ t + K₂ * α) :=
  Iff.rfl

/-- Counterexample showing $\rho = 0$ under all standing mixing-matrix assumptions: for the
2-agent uniform complete digraph matrix $W_{ij} = 1 / 2$ (matching the uniform out-degree weight
rule $1 / (|N_j| + 1)$ on a complete 2-node network), `IsMixingMatrix W` holds with stationary
vector $\pi = (1/2, 1/2)$, while $W = W^\infty$ and $\rho = |||W - W^\infty|||_\pi = 0$. -/
theorem unifTwo_mixing_rho_eq_zero :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun _ _ ↦ (1 / 2 : ℝ))
    ∃ hW : IsMixingMatrix W,
      hW.perronVec = (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) ∧
      W = wInfty hW.perronVec ∧
      piOpNorm hW.perronVec (W - wInfty hW.perronVec) = 0 := by
  intro W
  have hcol : W ∈ Matrix.colStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_colStochastic]
    refine ⟨fun _ _ ↦ by norm_num [W], ?_⟩
    ext j
    simp [Matrix.vecMul, dotProduct, W]
  have hirr : W.IsIrreducible := by
    have hnn : ∀ i j, 0 ≤ W i j := fun _ _ ↦ by norm_num [W]
    rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
    intro i j
    refine ⟨1, one_pos, ?_⟩
    norm_num [W, pow_one]
  have hdiag : ∀ i : Fin 2, 0 < W i i := fun _ ↦ by norm_num [W]
  let hW : IsMixingMatrix W := ⟨hcol, hirr, hdiag⟩
  have hπ_eq : hW.perronVec = (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
    refine (hW.eq_perronVec (π := fun _ ↦ (1 / 2 : ℝ)) ?_ ?_ ?_).symm
    · intro _; norm_num
    · norm_num [Fin.sum_univ_two]
    · ext i; norm_num [W, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hW_eq : W = wInfty hW.perronVec := by
    ext i j
    simp [W, wInfty_apply, hπ_eq]
  have hρ_eq : piOpNorm hW.perronVec (W - wInfty hW.perronVec) = 0 := by
    have hzero : W - wInfty hW.perronVec = 0 := sub_eq_zero.mpr hW_eq
    rw [hzero, piOpNorm_def]
    have hset : {r : ℝ | ∃ v : Fin 2 → ℝ,
        v ≠ 0 ∧ r = piNorm hW.perronVec ((0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) /
          piNorm hW.perronVec v} = {0} := by
      ext r
      simp only [Matrix.zero_mulVec, piNorm_zero, zero_div, Set.mem_ofPred_eq,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, _, rfl⟩; rfl
      · rintro rfl; exact ⟨fun _ ↦ 1, fun h ↦ one_ne_zero (congrFun h 0), rfl⟩
    rw [hset, csSup_singleton]
  exact ⟨hW, hπ_eq, hW_eq, hρ_eq⟩

/-- Repaired algebraic $O(1/L^2)$ upper bound for `priorCKY2StepBound`, with explicit
nondegeneracy hypothesis `0 < ρ` alongside `ρ < 1`, `0 < β`, `0 < L`, `0 < δ`, and `∀ j, 0 < π j`:
$\gamma < \beta$, $q < \frac{n \beta}{4 L \delta}$, and
$Q < \frac{q (1 - \rho)}{L \rho S} < \frac{n \beta (1 - \rho)}{4 L^2 \rho \delta S}$
where $S = \sqrt{\sum_j 1 / \pi_j}$. -/
theorem remark_eq_2_10 {n : ℕ} [NeZero n] {π : Fin n → ℝ} (hπ : ∀ j, 0 < π j)
    {β L δ ρ : ℝ} (hβ : 0 < β) (hL : 0 < L) (hδ : 0 < δ)
    (hρ_pos : 0 < ρ) (hρ_lt : ρ < 1) :
    let γ := β * L / (β + L)
    let q := (n : ℝ) * γ / (4 * L * δ)
    let S := Real.sqrt (∑ j : Fin n, 1 / π j)
    let Q := priorCKY2StepBound π β L δ ρ
    γ < β ∧ q < (n : ℝ) * β / (4 * L * δ) ∧
      Q < q * (1 - ρ) / (L * ρ * S) ∧
      q * (1 - ρ) / (L * ρ * S) < (n : ℝ) * β * (1 - ρ) / (4 * L ^ 2 * ρ * δ * S) := by
  intro γ q S Q
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_lt
  have hγ_lt : γ < β := by
    rw [show γ = β * L / (β + L) from rfl, div_lt_iff₀ (add_pos hβ hL)]
    nlinarith
  have hγ_pos : 0 < γ := div_pos (mul_pos hβ hL) (add_pos hβ hL)
  have hq_pos : 0 < q := div_pos (mul_pos hn_pos hγ_pos) (mul_pos (mul_pos (by norm_num) hL) hδ)
  have hq_lt : q < (n : ℝ) * β / (4 * L * δ) := by
    refine div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hγ_lt hn_pos) ?_
    positivity
  have hS_pos : 0 < S :=
    Real.sqrt_pos.mpr (Finset.sum_pos (fun j _ ↦ div_pos zero_lt_one (hπ j)) Finset.univ_nonempty)
  have hnum_pos : 0 < q * (1 - ρ) := mul_pos hq_pos h1ρ
  let E := piNorm π ((fun _ ↦ (1 : ℝ)) - (n : ℝ) • π)
  have hE_nn : 0 ≤ E := piNorm_nonneg _ _
  have hden_lt : L * ρ * S < L * ρ * (δ * q + δ * E + S) := by
    have hadd : S < δ * q + δ * E + S := by nlinarith [mul_pos hδ hq_pos, mul_nonneg hδ.le hE_nn]
    exact mul_lt_mul_of_pos_left hadd (mul_pos hL hρ_pos)
  have hQ_lt : Q < q * (1 - ρ) / (L * ρ * S) := by
    dsimp only [Q]
    rw [priorCKY2StepBound_def]
    exact div_lt_div_of_pos_left hnum_pos (mul_pos (mul_pos hL hρ_pos) hS_pos) hden_lt
  have hQ_lt2 : q * (1 - ρ) / (L * ρ * S) <
      (n : ℝ) * β * (1 - ρ) / (4 * L ^ 2 * ρ * δ * S) := by
    have hmul : q * (1 - ρ) < ((n : ℝ) * β / (4 * L * δ)) * (1 - ρ) :=
      mul_lt_mul_of_pos_right hq_lt h1ρ
    have hdiv := div_lt_div_of_pos_right hmul (mul_pos (mul_pos hL hρ_pos) hS_pos)
    refine hdiv.trans_eq ?_
    field_simp [hL.ne', hδ.ne', hρ_pos.ne', hS_pos.ne']
  exact ⟨hγ_lt, hq_lt, hQ_lt, hQ_lt2⟩

end Section2ErrataAndRemark

end Papers.arxiv_2407_13564
