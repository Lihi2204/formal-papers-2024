module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yukuan Hu, Junlei Yin, Xingyu Gao, Xin Liu,
   Haifeng Song, "Projected gradient descent algorithm for $\textit{ab initio}$ crystal
   structure relaxation under a fixed unit cell volume", arXiv:2405.02934 (v1),
   https://arxiv.org/abs/2405.02934v1, DOI: https://doi.org/10.1103/PhysRevB.109.224108. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02934.ConvergenceBounds
public import Papers.arxiv_2405_02934.Algorithm

import PaperLib.Optimization.FirstOrder.Zoutendijk
import Mathlib.Topology.Sequences

/-!
# Global Convergence Analysis of the PANBB Algorithm

Finite termination of nonmonotone backtracking and global convergence of the projected alternating
Barzilai–Borwein (`PANBB`) algorithm for fixed-volume crystal structure relaxation:

1. **Finite termination of nonmonotone backtracking**: `panbbNonsingTrialAccepts`,
   `panbbTrialAccepts_of_uniform_bound`, `backtracking_terminates`, and `exists_backtrackIndex_le`.
2. **Nonsingular safeguarded trajectories & global convergence**: `IsNonsingSafeguardedPanbbSeq`,
   `panbbNonsingBacktrackIndex`, `panbbNonsingStep`, `panbbNonsingIterateSeq`,
   `isNonsingSafeguardedPanbbSeq_panbbNonsingIterateSeq`, `panbb_convergence`,
   `panbbSeq_convergence`, and `panbb_convergence_of_nonsing`.

## Source correspondence

Corresponds to `PANBB_maintext_v1.tex` (`arXiv:2405.02934v1`),
Sections II.B–II.C and Appendix A:
* Lemma 2: `panbbTrialAccepts_of_uniform_bound`, `backtracking_terminates`,
  `exists_backtrackIndex_le`.
* Theorem 1: `panbb_convergence`, `panbbSeq_convergence`, `panbb_convergence_of_nonsing`.

## Formalization Notes

* In Appendix A, Eq. (A5) (`eqn:optimality`), the atomic inner-product identity has a sign typo;
  the subsequent Taylor estimate Eq. (A8) (`eqn:estimate one`) is unaffected because
  $F_{\mathrm{atom}} = -\nabla_R E$ cancels the sign.
* In Section II.B–II.C and Theorem 1, the line-search acceptance rule Eq. (7) omits a
  nonsingularity check $\det(A_{\mathrm{inter}}^{(k,\ell)}) \neq 0$ for early trials
  $\ell < \bar\ell$; `panbbNonsingTrialAccepts` (and `panbb_convergence_of_nonsing`) supplies
  this guard, which Lemma 2 shows is always satisfied for $\ell \ge \bar\ell$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_02934

open Filter Set
open scoped Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal
  Papers.arxiv_2405_02934 Topology

/-! ### 1. Finite Termination of Nonsingular Backtracking Line Search -/

section BacktrackingTermination

/-- Nonsingular nonmonotone line-minimization acceptance predicate: requires both the
nonmonotone energy reduction `panbbTrialAccepts` and nonsingularity
`(interLatticeMat A (tildeFlatt R A) (backtrackStep αlatt₀ δlatt ℓ)).det ≠ 0`. -/
def panbbNonsingTrialAccepts {N : ℕ}
    (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (Fatom : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin N) ℝ)
    (tildeFlatt : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (scaleLatt : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (Ebar η αatom₀ αlatt₀ δatom δlatt : ℝ)
    (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (ℓ : ℕ) : Prop :=
  panbbTrialAccepts E Fatom tildeFlatt scaleLatt Ebar η αatom₀ αlatt₀ δatom δlatt R A ℓ ∧
    (interLatticeMat A (tildeFlatt R A) (backtrackStep αlatt₀ δlatt ℓ)).det ≠ 0

theorem panbbNonsingTrialAccepts_def {N : ℕ}
    (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (Fatom : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin N) ℝ)
    (tildeFlatt : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (scaleLatt : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (Ebar η αatom₀ αlatt₀ δatom δlatt : ℝ)
    (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (ℓ : ℕ) :
    panbbNonsingTrialAccepts E Fatom tildeFlatt scaleLatt Ebar η αatom₀ αlatt₀ δatom δlatt R A ℓ =
      (panbbTrialAccepts E Fatom tildeFlatt scaleLatt Ebar η αatom₀ αlatt₀ δatom δlatt R A ℓ ∧
        (interLatticeMat A (tildeFlatt R A) (backtrackStep αlatt₀ δlatt ℓ)).det ≠ 0) := rfl

@[simp, grind =]
theorem panbbNonsingTrialAccepts_iff {N : ℕ}
    (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (Fatom : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin N) ℝ)
    (tildeFlatt : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (scaleLatt : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (Ebar η αatom₀ αlatt₀ δatom δlatt : ℝ)
    (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (ℓ : ℕ) :
    panbbNonsingTrialAccepts E Fatom tildeFlatt scaleLatt Ebar η αatom₀ αlatt₀ δatom δlatt R A ℓ ↔
      panbbTrialAccepts E Fatom tildeFlatt scaleLatt Ebar η αatom₀ αlatt₀ δatom δlatt R A ℓ ∧
        (interLatticeMat A (tildeFlatt R A) (backtrackStep αlatt₀ δlatt ℓ)).det ≠ 0 := Iff.rfl

private lemma opNorm_toEuclideanLin_le_frob {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) : ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ ‖M‖ := by
  have h1 := l2_opNorm_le_frobenius M; rw [Matrix.l2_opNorm_def] at h1; exact h1

private lemma descent_quad_le {L α η : ℝ} (hα : 0 ≤ α) (hL : L * α ≤ 2 * (1 - η)) :
    L / 2 * α ^ 2 - α ≤ -η * α := by
  have h1 : L / 2 * α ≤ 1 - η := by linarith
  calc L / 2 * α ^ 2 - α = (L / 2 * α - 1) * α := by ring
    _ ≤ (-η) * α := mul_le_mul_of_nonneg_right (by linarith) hα
    _ = -η * α := by ring

private lemma frobenius_inner_neg_left_real {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : ⟪-A, B⟫_ℝ = -⟪A, B⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.neg_apply, neg_mul,
    Finset.sum_neg_distrib]

private lemma frobenius_inner_smul_right_real {m n : Type*} [Fintype m] [Fintype n]
    (r : ℝ) (A B : Matrix m n ℝ) : ⟪A, r • B⟫_ℝ = r * ⟪A, B⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Joint backtracking acceptance bundle at outer trial index `ℓ`: nonmonotone energy reduction,
intermediate determinant range `[(1/8)V, (27/8)V]`, nonsingularity of `interLatticeMat`, and
preservation of the sublevel feasible set. -/
abbrev PanbbBacktrackAccepts {N : ℕ}
    (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (V E₀ Ebar η αatom₀ αlatt₀ δatom δlatt : ℝ)
    (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (ℓ : ℕ) : Prop :=
  let tildeFlatt : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ →
      Matrix (Fin 3) (Fin 3) ℝ := fun R A ↦ projectLatticeForce A (latticeForce E R A)
  let Rtrial := trialAtomPos R (atomicForce E R A) (backtrackStep αatom₀ δatom ℓ)
  let Ainter := interLatticeMat A (tildeFlatt R A) (backtrackStep αlatt₀ δlatt ℓ)
  panbbTrialAccepts E (atomicForce E) tildeFlatt (scaleLattice V) Ebar η αatom₀ αlatt₀
      δatom δlatt R A ℓ ∧
    Ainter.det ∈ Set.Icc ((1 / 8 : ℝ) * V) ((27 / 8 : ℝ) * V) ∧
    panbbNonsingTrialAccepts E (atomicForce E) tildeFlatt (scaleLattice V) Ebar η
      αatom₀ αlatt₀ δatom δlatt R A ℓ ∧
    (Rtrial, scaleLattice V Ainter) ∈ sublevelFeasibleSet E V E₀

/-- Explicit-bound backtracking acceptance: given any uniform sublevel bound `M > 0`, every
backtracking index `ℓ ≥ backtrackingBound ...` satisfies `PanbbBacktrackAccepts`. -/
theorem panbbTrialAccepts_of_uniform_bound {N : ℕ}
    {E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {V αatomMin αatomMax αlattMin αlattMax δatom δlatt η : ℝ}
    (hV : 0 < V) (hE : IsLocallyLipschitzGrad E)
    (hη : η ∈ Set.Ioo 0 1) (hδatom : δatom ∈ Set.Ioo 0 1) (hδlatt : δlatt ∈ Set.Ioo 0 1)
    (hαatomMin : 0 < αatomMin) (hαatomBox : αatomMin ≤ αatomMax)
    (hαlattMin : 0 < αlattMin) (hαlattBox : αlattMin ≤ αlattMax) {E₀ M : ℝ} (hM : 0 < M)
    (hbound : ∀ (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ),
      (R, A) ∈ sublevelFeasibleSet E V E₀ →
      ‖R‖ ≤ M ∧ ‖A‖ ≤ M ∧ ‖reciprocalLattice A‖ ≤ M ∧
        ‖atomicForce E R A‖ ≤ M ∧ ‖transformedLatticeDir A (latticeForce E R A)‖ ≤ M)
    {R : Matrix (Fin 3) (Fin N) ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hRA : (R, A) ∈ sublevelFeasibleSet E V E₀)
    {Ebar : ℝ} (hE_le : E R A ≤ Ebar) (hEbar_le : Ebar ≤ E₀)
    {αatom₀ αlatt₀ : ℝ} (hαatom₀ : αatom₀ ∈ Set.Icc αatomMin αatomMax)
    (hαlatt₀ : αlatt₀ ∈ Set.Icc αlattMin αlattMax) {ℓ : ℕ}
    (hℓ : backtrackingBound (gradLipschitzOnBall E M αatomMax) M
      (latticeEnergyLipschitzOnBall E M αatomMax) αatomMax αlattMax δatom δlatt η ≤ ℓ) :
    PanbbBacktrackAccepts E V E₀ Ebar η αatom₀ αlatt₀ δatom δlatt R A ℓ := by
  dsimp only [PanbbBacktrackAccepts]
  set tildeFlatt : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ →
    Matrix (Fin 3) (Fin 3) ℝ := fun R A ↦ projectLatticeForce A (latticeForce E R A)
  set Rtrial := trialAtomPos R (atomicForce E R A) (backtrackStep αatom₀ δatom ℓ)
  set Ainter := interLatticeMat A (tildeFlatt R A) (backtrackStep αlatt₀ δlatt ℓ)
  set αatom := backtrackStep αatom₀ δatom ℓ; set αlatt := backtrackStep αlatt₀ δlatt ℓ
  set Atrial := scaleLattice V Ainter; set Lgrad := gradLipschitzOnBall E M αatomMax
  set Llatt := latticeEnergyLipschitzOnBall E M αatomMax; set Mbar := scalingErrorConst M Llatt
  have hLgrad_nn : 0 ≤ Lgrad := gradLipschitzOnBall_nonneg E M αatomMax
  have hLlatt_nn : 0 ≤ Llatt := latticeEnergyLipschitzOnBall_nonneg E M αatomMax
  have hαatomMax_pos : 0 < αatomMax := lt_of_lt_of_le hαatomMin hαatomBox
  have hαlattMax_pos : 0 < αlattMax := lt_of_lt_of_le hαlattMin hαlattBox
  obtain ⟨hstep_latt_bound, hgrad_atom_bound, hgrad_latt_bound⟩ :=
    backtrackingBound_le_spec hM hδatom hδlatt hη hℓ
  obtain ⟨hR_M, hA_M, hB_M, hFatom_M, hD_M⟩ := hbound R A hRA
  have hdet : A.det = V := ((mem_sublevelFeasibleSet_iff E V E₀ (R, A)).mp hRA).2
  have hAdet : A.det ≠ 0 := hdet.symm ▸ hV.ne'
  have hαatom_pos : 0 < αatom := backtrackStep_pos (lt_of_lt_of_le hαatomMin hαatom₀.1) hδatom.1 ℓ
  have hαlatt_pos : 0 < αlatt := backtrackStep_pos (lt_of_lt_of_le hαlattMin hαlatt₀.1) hδlatt.1 ℓ
  have hαatom_pow : αatom ≤ αatomMax * δatom ^ ℓ :=
    mul_le_mul_of_nonneg_right hαatom₀.2 (pow_nonneg hδatom.1.le ℓ)
  have hαatom_le : αatom ≤ αatomMax := hαatom_pow.trans
    ((mul_le_mul_of_nonneg_left (pow_le_one₀ hδatom.1.le hδatom.2.le)
      hαatomMax_pos.le).trans_eq (mul_one _))
  have hαlatt_le : αlatt ≤ αlattMax * δlatt ^ ℓ :=
    mul_le_mul_of_nonneg_right hαlatt₀.2 (pow_nonneg hδlatt.1.le ℓ)
  have hstep_op : αlatt *
      ‖(transformedLatticeDir A (latticeForce E R A)).toEuclideanLin.toContinuousLinearMap‖ ≤
      1 / 2 := by
    calc αlatt *
          ‖(transformedLatticeDir A (latticeForce E R A)).toEuclideanLin.toContinuousLinearMap‖
        ≤ αlatt * ‖transformedLatticeDir A (latticeForce E R A)‖ :=
          mul_le_mul_of_nonneg_left (opNorm_toEuclideanLin_le_frob _) hαlatt_pos.le
      _ ≤ (1 / (2 * M)) * M :=
          mul_le_mul (hαlatt_le.trans hstep_latt_bound) hD_M (norm_nonneg _) (by positivity)
      _ = 1 / 2 := by field_simp [hM.ne']
  have hAinter_eq : Ainter = A + αlatt • projectLatticeForce A (latticeForce E R A) :=
    interLatticeMat_def A (tildeFlatt R A) αlatt
  obtain ⟨hdet_mem, hAtrial_norm, hscale_diff⟩ :=
    norm_scaleLattice_sub_le hV hdet hA_M hB_M hαlatt_pos.le hstep_op
  rw [← hAinter_eq] at hdet_mem hAtrial_norm hscale_diff
  have hAinter_det_pos : 0 < Ainter.det := lt_of_lt_of_le (by positivity) hdet_mem.1
  have hAtrial_det : Atrial.det = V := det_scaleLattice V hAinter_det_pos.ne'
  have hRtrial_norm : ‖Rtrial‖ ≤ (1 + αatomMax) * M := by
    change ‖R + αatom • atomicForce E R A‖ ≤ _
    calc ‖R + αatom • atomicForce E R A‖ ≤ ‖R‖ + ‖αatom • atomicForce E R A‖ := norm_add_le _ _
      _ = ‖R‖ + αatom * ‖atomicForce E R A‖ := by rw [norm_smul, Real.norm_of_nonneg hαatom_pos.le]
      _ ≤ M + αatomMax * M :=
        add_le_add hR_M (mul_le_mul hαatom_le hFatom_M (norm_nonneg _) hαatomMax_pos.le)
      _ = (1 + αatomMax) * M := by ring
  have hAinter_norm : ‖Ainter‖ ≤ (3 / 2 : ℝ) * M := by
    rw [hAinter_eq, add_smul_projectLatticeForce_eq hAdet αlatt (latticeForce E R A)]
    let Dlin := (transformedLatticeDir A (latticeForce E R A)).toEuclideanLin.toContinuousLinearMap
    let Nlin := (1 + αlatt • transformedLatticeDir A
      (latticeForce E R A)).toEuclideanLin.toContinuousLinearMap
    have h1N_op : ‖Nlin‖ ≤ 3 / 2 := by
      have hlin : Nlin = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) + αlatt • Dlin := by
        ext x i; simp [Nlin, Dlin, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
      rw [hlin]
      have hid := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
      have hsm : ‖αlatt • Dlin‖ ≤ 1 / 2 := by
        rw [norm_smul, Real.norm_of_nonneg hαlatt_pos.le]; exact hstep_op
      exact (norm_add_le _ _).trans (by linarith)
    exact (Matrix.frobenius_norm_mul_le_mul_opNorm A _).trans
      (mul_le_mul h1N_op hA_M (norm_nonneg _) (by norm_num))
  have hz_mem : prodConfig R A ∈ gradBall M αatomMax := by
    rw [mem_gradBall_iff, prodConfig_fst, prodConfig_snd]
    exact ⟨hR_M.trans (le_mul_of_one_le_left hM.le (by linarith)),
      hA_M.trans (le_mul_of_one_le_left hM.le (by norm_num))⟩
  have hztrial_mem : prodConfig Rtrial Ainter ∈ gradBall M αatomMax := by
    rw [mem_gradBall_iff, prodConfig_fst, prodConfig_snd]; exact ⟨hRtrial_norm, hAinter_norm⟩
  have htaylor : E Rtrial Ainter - E R A ≤
      (Lgrad / 2 * αatom ^ 2 - αatom) * ‖atomicForce E R A‖ ^ 2 +
        (Lgrad / 2 * αlatt ^ 2 - αlatt) * ‖tildeFlatt R A‖ ^ 2 := by
    have hdesc_lem := Optimization.sub_le_inner_add_half_mul_norm_sq_of_lipschitzOn
      (convex_gradBall M αatomMax) (fun z _ ↦ hE.1 z)
      (fun u hu v hv ↦ norm_gradient_sub_le_of_mem_gradBall hE hu hv) hz_mem hztrial_mem
    rw [prodEnergy_apply, prodEnergy_apply] at hdesc_lem
    have hdiff_cfg : prodConfig Rtrial Ainter - prodConfig R A =
        prodConfig (Rtrial - R) (Ainter - A) := WithLp.ofLp_injective 2 rfl
    have hinner : ⟪gradient (prodEnergy E) (prodConfig R A),
        prodConfig Rtrial Ainter - prodConfig R A⟫_ℝ =
        -αatom * ‖atomicForce E R A‖ ^ 2 - αlatt * ‖tildeFlatt R A‖ ^ 2 := by
      rw [gradient_prodEnergy_eq (hE.1 (prodConfig R A)), hdiff_cfg, WithLp.prod_inner_apply]
      change ⟪-atomicForce E R A, Rtrial - R⟫_ℝ + ⟪-latticeForce E R A, Ainter - A⟫_ℝ = _
      rw [frobenius_inner_neg_left_real, frobenius_inner_neg_left_real, trialAtomPos_sub,
        interLatticeMat_sub, frobenius_inner_smul_right_real, frobenius_inner_smul_right_real,
        real_inner_self_eq_norm_sq, inner_self_projectLatticeForce]
      dsimp only [αatom, αlatt]; ring
    have hnorm_sq : ‖prodConfig Rtrial Ainter - prodConfig R A‖ ^ 2 =
        αatom ^ 2 * ‖atomicForce E R A‖ ^ 2 + αlatt ^ 2 * ‖tildeFlatt R A‖ ^ 2 := by
      rw [hdiff_cfg, WithLp.prod_norm_sq_eq_of_L2]
      change ‖Rtrial - R‖ ^ 2 + ‖Ainter - A‖ ^ 2 = _
      rw [trialAtomPos_sub, interLatticeMat_sub, norm_smul, norm_smul,
        Real.norm_of_nonneg hαatom_pos.le, Real.norm_of_nonneg hαlatt_pos.le, mul_pow, mul_pow]
    rw [hinner, hnorm_sq] at hdesc_lem; linarith
  have hscale_energy : E Rtrial Atrial - E Rtrial Ainter ≤
      Mbar * αlatt ^ 2 * ‖tildeFlatt R A‖ ^ 2 := by
    have h2 : |E Rtrial Atrial - E Rtrial Ainter| ≤ Llatt * ‖Atrial - Ainter‖ :=
      abs_energy_sub_le_of_norm_le hE hRtrial_norm hAtrial_norm
        (hAinter_norm.trans (mul_le_mul_of_nonneg_right (by norm_num) hM.le))
    have h3 : Llatt * ‖Atrial - Ainter‖ ≤ Llatt * ((48 / 7) * M ^ 3 * ‖Ainter - A‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hscale_diff hLlatt_nn
    have h4 : Llatt * ((48 / 7) * M ^ 3 * ‖Ainter - A‖ ^ 2) =
        Mbar * αlatt ^ 2 * ‖tildeFlatt R A‖ ^ 2 := by
      rw [interLatticeMat_sub, norm_smul, Real.norm_of_nonneg hαlatt_pos.le, mul_pow]
      dsimp [Mbar]; rw [scalingErrorConst_def]; ring
    exact (le_abs_self _).trans (h2.trans (h3.trans_eq h4))
  have hMbar_nn : 0 ≤ Mbar := scalingErrorConst_nonneg hM.le hLlatt_nn
  have hterm_atom : (Lgrad / 2 * αatom ^ 2 - αatom) * ‖atomicForce E R A‖ ^ 2 ≤
      -η * (αatom * ‖atomicForce E R A‖ ^ 2) :=
    (mul_le_mul_of_nonneg_right (descent_quad_le hαatom_pos.le
      ((mul_le_mul_of_nonneg_left hαatom_pow hLgrad_nn).trans hgrad_atom_bound))
      (sq_nonneg _)).trans_eq (by ring)
  have hterm_latt : ((Lgrad + 2 * Mbar) / 2 * αlatt ^ 2 - αlatt) * ‖tildeFlatt R A‖ ^ 2 ≤
      -η * (αlatt * ‖tildeFlatt R A‖ ^ 2) :=
    (mul_le_mul_of_nonneg_right (descent_quad_le hαlatt_pos.le
      ((mul_le_mul_of_nonneg_left hαlatt_le (by positivity)).trans hgrad_latt_bound))
      (sq_nonneg _)).trans_eq (by ring)
  have hE_descent : E Rtrial Atrial ≤
      Ebar - η * (αatom * ‖atomicForce E R A‖ ^ 2 + αlatt * ‖tildeFlatt R A‖ ^ 2) := by
    have hsplit : (Lgrad / 2 * αlatt ^ 2 - αlatt) * ‖tildeFlatt R A‖ ^ 2 +
        Mbar * αlatt ^ 2 * ‖tildeFlatt R A‖ ^ 2 =
        ((Lgrad + 2 * Mbar) / 2 * αlatt ^ 2 - αlatt) * ‖tildeFlatt R A‖ ^ 2 := by ring
    linarith
  have hacc : panbbTrialAccepts E (atomicForce E) tildeFlatt (scaleLattice V)
      Ebar η αatom₀ αlatt₀ δatom δlatt R A ℓ :=
    (panbbTrialAccepts_iff E (atomicForce E) tildeFlatt (scaleLattice V)
      Ebar η αatom₀ αlatt₀ δatom δlatt R A ℓ).mpr hE_descent
  have hsub : (Rtrial, Atrial) ∈ sublevelFeasibleSet E V E₀ := by
    rw [mem_sublevelFeasibleSet_iff]
    exact ⟨(nonmonotoneAccepts_le_surrogate hE_descent hη.1.le hαatom_pos.le hαlatt_pos.le
      (sq_nonneg _) (sq_nonneg _)).trans hEbar_le, hAtrial_det⟩
  exact ⟨hacc, hdet_mem, ⟨hacc, hAinter_det_pos.ne'⟩, hsub⟩

/-- Uniform finite termination of nonmonotone backtracking on `sublevelFeasibleSet E V E₀`. -/
theorem backtracking_terminates {N : ℕ}
    {E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {V αatomMin αatomMax αlattMin αlattMax δatom δlatt η : ℝ}
    (hV : 0 < V) (hE : IsLocallyLipschitzGrad E) (hcoerc : IsCoerciveOnFeasible E V)
    (hη : η ∈ Set.Ioo 0 1) (hδatom : δatom ∈ Set.Ioo 0 1) (hδlatt : δlatt ∈ Set.Ioo 0 1)
    (hαatomMin : 0 < αatomMin) (hαatomBox : αatomMin ≤ αatomMax)
    (hαlattMin : 0 < αlattMin) (hαlattBox : αlattMin ≤ αlattMax) (E₀ : ℝ) :
    ∃ ℓbar : ℕ, ∀ (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
      (Ebar αatom₀ αlatt₀ : ℝ) (ℓ : ℕ),
      (R, A) ∈ sublevelFeasibleSet E V E₀ → E R A ≤ Ebar → Ebar ≤ E₀ →
      αatom₀ ∈ Set.Icc αatomMin αatomMax → αlatt₀ ∈ Set.Icc αlattMin αlattMax → ℓbar ≤ ℓ →
      PanbbBacktrackAccepts E V E₀ Ebar η αatom₀ αlatt₀ δatom δlatt R A ℓ := by
  obtain ⟨M, hM, hbound⟩ := sublevel_uniform_bound hV hE hcoerc E₀
  exact ⟨backtrackingBound (gradLipschitzOnBall E M αatomMax) M
    (latticeEnergyLipschitzOnBall E M αatomMax) αatomMax αlattMax δatom δlatt η,
    fun R A Ebar αatom₀ αlatt₀ ℓ hRA hE_le hEbar_le hαatom₀ hαlatt₀ hℓ ↦
      panbbTrialAccepts_of_uniform_bound hV hE hη hδatom hδlatt hαatomMin hαatomBox
        hαlattMin hαlattBox hM (fun R' A' h ↦ ⟨(hbound R' A' h).1, (hbound R' A' h).2.1,
          (hbound R' A' h).2.2.1, (hbound R' A' h).2.2.2.1, (hbound R' A' h).2.2.2.2.1⟩)
        hRA hE_le hEbar_le hαatom₀ hαlatt₀ hℓ⟩

/-- Existential finite-backtracking bound corollary: there exists `ℓ ≤ ℓbar` accepting the trial
with nonsingular intermediate lattice matrix and sublevel feasibility. -/
theorem exists_backtrackIndex_le {N : ℕ}
    {E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {V αatomMin αatomMax αlattMin αlattMax δatom δlatt η : ℝ}
    (hV : 0 < V) (hE : IsLocallyLipschitzGrad E) (hcoerc : IsCoerciveOnFeasible E V)
    (hη : η ∈ Set.Ioo 0 1) (hδatom : δatom ∈ Set.Ioo 0 1) (hδlatt : δlatt ∈ Set.Ioo 0 1)
    (hαatomMin : 0 < αatomMin) (hαatomBox : αatomMin ≤ αatomMax)
    (hαlattMin : 0 < αlattMin) (hαlattBox : αlattMin ≤ αlattMax) (E₀ : ℝ) :
    ∃ ℓbar : ℕ, ∀ (R : Matrix (Fin 3) (Fin N) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ)
      (Ebar αatom₀ αlatt₀ : ℝ),
      (R, A) ∈ sublevelFeasibleSet E V E₀ → E R A ≤ Ebar → Ebar ≤ E₀ →
      αatom₀ ∈ Set.Icc αatomMin αatomMax → αlatt₀ ∈ Set.Icc αlattMin αlattMax →
      ∃ ℓ ≤ ℓbar, PanbbBacktrackAccepts E V E₀ Ebar η αatom₀ αlatt₀ δatom δlatt R A ℓ := by
  obtain ⟨ℓbar, hterm⟩ := backtracking_terminates hV hE hcoerc hη hδatom hδlatt hαatomMin hαatomBox
    hαlattMin hαlattBox E₀
  exact ⟨ℓbar, fun R A Ebar αatom₀ αlatt₀ hRA hE_le hEbar_le hαatom₀ hαlatt₀ ↦
    ⟨ℓbar, le_rfl, hterm R A Ebar αatom₀ αlatt₀ ℓbar hRA hE_le hEbar_le hαatom₀ hαlatt₀ le_rfl⟩⟩

end BacktrackingTermination

/-! ### 2. Nonsingular Safeguarded Trajectories and Global Convergence -/

section NonsingularTrajectoriesAndConvergence

section NonsingSeqDefinitions

variable {N : ℕ}
  (E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ)
  (Fatom : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin N) ℝ)
  (tildeFlatt : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)
  (scaleLatt : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ)

/-- Safeguarded PANBB trajectory predicate with intermediate lattice-matrix nonsingularity
at every accepted backtracking step. -/
def IsNonsingSafeguardedPanbbSeq (αatomMin αatomMax αlattMin αlattMax δatom δlatt η : ℝ)
    (μ : ℕ → ℝ) (R : ℕ → Matrix (Fin 3) (Fin N) ℝ) (A : ℕ → Matrix (Fin 3) (Fin 3) ℝ) :
    Prop :=
  δatom ∈ Set.Ioo 0 1 ∧ δlatt ∈ Set.Ioo 0 1 ∧
  ∀ k : ℕ, ∃ αatom₀ ∈ Set.Icc αatomMin αatomMax, ∃ αlatt₀ ∈ Set.Icc αlattMin αlattMax, ∃ ℓ : ℕ,
    panbbNonsingTrialAccepts E Fatom tildeFlatt scaleLatt
      (surrogateEnergy (fun j ↦ E (R j) (A j)) μ k) η αatom₀ αlatt₀ δatom δlatt (R k) (A k) ℓ ∧
    (∀ m < ℓ, ¬ panbbNonsingTrialAccepts E Fatom tildeFlatt scaleLatt
      (surrogateEnergy (fun j ↦ E (R j) (A j)) μ k) η αatom₀ αlatt₀ δatom δlatt (R k) (A k) m) ∧
    R (k + 1) = trialAtomPos (R k) (Fatom (R k) (A k)) (backtrackStep αatom₀ δatom ℓ) ∧
    A (k + 1) =
      scaleLatt (interLatticeMat (A k) (tildeFlatt (R k) (A k)) (backtrackStep αlatt₀ δlatt ℓ))

theorem isNonsingSafeguardedPanbbSeq_def (αatomMin αatomMax αlattMin αlattMax δatom δlatt η : ℝ)
    (μ : ℕ → ℝ) (R : ℕ → Matrix (Fin 3) (Fin N) ℝ) (A : ℕ → Matrix (Fin 3) (Fin 3) ℝ) :
    IsNonsingSafeguardedPanbbSeq E Fatom tildeFlatt scaleLatt
      αatomMin αatomMax αlattMin αlattMax δatom δlatt η μ R A =
      (δatom ∈ Set.Ioo 0 1 ∧ δlatt ∈ Set.Ioo 0 1 ∧
      ∀ k : ℕ, ∃ αatom₀ ∈ Set.Icc αatomMin αatomMax, ∃ αlatt₀ ∈ Set.Icc αlattMin αlattMax, ∃ ℓ : ℕ,
        panbbNonsingTrialAccepts E Fatom tildeFlatt scaleLatt
          (surrogateEnergy (fun j ↦ E (R j) (A j)) μ k) η αatom₀ αlatt₀ δatom δlatt
          (R k) (A k) ℓ ∧
        (∀ m < ℓ, ¬ panbbNonsingTrialAccepts E Fatom tildeFlatt scaleLatt
          (surrogateEnergy (fun j ↦ E (R j) (A j)) μ k) η αatom₀ αlatt₀ δatom δlatt
          (R k) (A k) m) ∧
        R (k + 1) = trialAtomPos (R k) (Fatom (R k) (A k)) (backtrackStep αatom₀ δatom ℓ) ∧
        A (k + 1) = scaleLatt
          (interLatticeMat (A k) (tildeFlatt (R k) (A k)) (backtrackStep αlatt₀ δlatt ℓ))) := rfl

/-- Minimal backtracking index `ℓ : ℕ` satisfying `panbbNonsingTrialAccepts` at outer step `k`. -/
def panbbNonsingBacktrackIndex (δatom δlatt η : ℝ) (k : ℕ) (st : PanbbIterate N) : ℕ := by
  classical
  exact if h : ∃ ℓ : ℕ, panbbNonsingTrialAccepts E Fatom tildeFlatt scaleLatt st.surrogateE η
      (panbbStepInitAtom Fatom k st) (panbbStepInitLatt tildeFlatt k st)
      δatom δlatt st.R st.A ℓ then Nat.find h else 0

theorem panbbNonsingBacktrackIndex_def (δatom δlatt η : ℝ) (k : ℕ) (st : PanbbIterate N) :
    panbbNonsingBacktrackIndex E Fatom tildeFlatt scaleLatt δatom δlatt η k st = by
      classical
      exact if h : ∃ ℓ : ℕ, panbbNonsingTrialAccepts E Fatom tildeFlatt scaleLatt
          st.surrogateE η (panbbStepInitAtom Fatom k st) (panbbStepInitLatt tildeFlatt k st)
          δatom δlatt st.R st.A ℓ then Nat.find h else 0 := rfl

/-- Single outer step of the deterministic nonsingular PANBB algorithm from `PanbbIterate N`. -/
def panbbNonsingStep (δatom δlatt η : ℝ) (μ : ℕ → ℝ) (k : ℕ) (st : PanbbIterate N) :
    PanbbIterate N := by
  classical
  let gAtom := if k = 0 then st.gammaAtom
    else updateAdaptiveGamma st.gammaAtom k st.truncAtomHist st.directAcceptHist
  let gLatt := if k = 0 then st.gammaLatt
    else updateAdaptiveGamma st.gammaLatt k st.truncLattHist st.directAcceptHist
  let fAtom := Fatom st.R st.A; let fLatt := tildeFlatt st.R st.A
  let ℓ := panbbNonsingBacktrackIndex E Fatom tildeFlatt scaleLatt δatom δlatt η k st
  let Rnext := trialAtomPos st.R fAtom (backtrackStep (panbbStepInitAtom Fatom k st) δatom ℓ)
  let Anext := scaleLatt
    (interLatticeMat st.A fLatt (backtrackStep (panbbStepInitLatt tildeFlatt k st) δlatt ℓ))
  exact
    { R := Rnext, A := Anext, Rprev := st.R, Aprev := st.A,
      gammaAtom := gAtom, gammaLatt := gLatt,
      truncAtomHist := fun j ↦ if j = k then decide (k ≠ 0 ∧
        truncationUpper gAtom.γ ‖fAtom‖ N <
          |abbStepsize k (st.R - st.Rprev) (Fatom st.Rprev st.Aprev - fAtom)|)
        else st.truncAtomHist j,
      truncLattHist := fun j ↦ if j = k then decide (k ≠ 0 ∧
        truncationUpper gLatt.γ ‖fLatt‖ N <
          |abbStepsize k (st.A - st.Aprev) (tildeFlatt st.Rprev st.Aprev - fLatt)|)
        else st.truncLattHist j,
      directAcceptHist := fun j ↦ if j = k then decide (ℓ = 0) else st.directAcceptHist j,
      surrogateE := (st.surrogateE + μ k * st.surrogateQ * E Rnext Anext) /
        (1 + μ k * st.surrogateQ),
      surrogateQ := μ k * st.surrogateQ + 1 }

@[simp, grind =]
theorem panbbNonsingStep_surrogateQ (δatom δlatt η : ℝ) (μ : ℕ → ℝ) (k : ℕ)
    (st : PanbbIterate N) :
    (panbbNonsingStep E Fatom tildeFlatt scaleLatt δatom δlatt η μ k st).surrogateQ =
      μ k * st.surrogateQ + 1 := rfl

@[simp, grind =]
theorem panbbNonsingStep_surrogateE (δatom δlatt η : ℝ) (μ : ℕ → ℝ) (k : ℕ)
    (st : PanbbIterate N) :
    (panbbNonsingStep E Fatom tildeFlatt scaleLatt δatom δlatt η μ k st).surrogateE =
      (st.surrogateE + μ k * st.surrogateQ *
        E (panbbNonsingStep E Fatom tildeFlatt scaleLatt δatom δlatt η μ k st).R
          (panbbNonsingStep E Fatom tildeFlatt scaleLatt δatom δlatt η μ k st).A) /
        (1 + μ k * st.surrogateQ) := rfl

/-- Deterministic nonsingular PANBB state sequence `k ↦ PanbbIterate N` starting from `(R₀, A₀)`. -/
def panbbNonsingIterateSeq (δatom δlatt η : ℝ) (μ : ℕ → ℝ)
    (R₀ : Matrix (Fin 3) (Fin N) ℝ) (A₀ : Matrix (Fin 3) (Fin 3) ℝ) : ℕ → PanbbIterate N
  | 0 => panbbInitIterate E R₀ A₀
  | k + 1 => panbbNonsingStep E Fatom tildeFlatt scaleLatt δatom δlatt η μ k
      (panbbNonsingIterateSeq δatom δlatt η μ R₀ A₀ k)

@[simp, grind =]
theorem panbbNonsingIterateSeq_zero (δatom δlatt η : ℝ) (μ : ℕ → ℝ)
    (R₀ : Matrix (Fin 3) (Fin N) ℝ) (A₀ : Matrix (Fin 3) (Fin 3) ℝ) :
    panbbNonsingIterateSeq E Fatom tildeFlatt scaleLatt δatom δlatt η μ R₀ A₀ 0 =
      panbbInitIterate E R₀ A₀ := rfl

theorem panbbNonsingIterateSeq_succ (δatom δlatt η : ℝ) (μ : ℕ → ℝ)
    (R₀ : Matrix (Fin 3) (Fin N) ℝ) (A₀ : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) :
    panbbNonsingIterateSeq E Fatom tildeFlatt scaleLatt δatom δlatt η μ R₀ A₀ (k + 1) =
      panbbNonsingStep E Fatom tildeFlatt scaleLatt δatom δlatt η μ k
        (panbbNonsingIterateSeq E Fatom tildeFlatt scaleLatt δatom δlatt η μ R₀ A₀ k) := rfl

theorem panbbNonsingIterateSeq_surrogateQ (δatom δlatt η : ℝ) (μ : ℕ → ℝ)
    (R₀ : Matrix (Fin 3) (Fin N) ℝ) (A₀ : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) :
    (panbbNonsingIterateSeq E Fatom tildeFlatt scaleLatt δatom δlatt η μ R₀ A₀ k).surrogateQ =
      surrogateWeight μ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [panbbNonsingIterateSeq_succ, panbbNonsingStep_surrogateQ, surrogateWeight_succ, ih]

theorem panbbNonsingIterateSeq_surrogateE (δatom δlatt η : ℝ) (μ : ℕ → ℝ)
    (R₀ : Matrix (Fin 3) (Fin N) ℝ) (A₀ : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) :
    (panbbNonsingIterateSeq E Fatom tildeFlatt scaleLatt δatom δlatt η μ R₀ A₀ k).surrogateE =
      surrogateEnergy (fun j ↦
        E (panbbNonsingIterateSeq E Fatom tildeFlatt scaleLatt δatom δlatt η μ R₀ A₀ j).R
          (panbbNonsingIterateSeq E Fatom tildeFlatt scaleLatt δatom δlatt η μ R₀ A₀ j).A) μ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [panbbNonsingIterateSeq_succ, panbbNonsingStep_surrogateE, surrogateEnergy_succ, ih,
      panbbNonsingIterateSeq_surrogateQ, ← panbbNonsingIterateSeq_succ]

/-- Whenever nonsingular backtracking terminates at every outer iteration,
`panbbNonsingIterateSeq` satisfies `IsNonsingSafeguardedPanbbSeq` with default box bounds. -/
theorem isNonsingSafeguardedPanbbSeq_panbbNonsingIterateSeq
    {δatom δlatt η : ℝ} {μ : ℕ → ℝ} {R₀ : Matrix (Fin 3) (Fin N) ℝ} {A₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hδatom : δatom ∈ Set.Ioo 0 1) (hδlatt : δlatt ∈ Set.Ioo 0 1)
    (hterm : ∀ k : ℕ, ∃ ℓ : ℕ,
      let seq := panbbNonsingIterateSeq E Fatom tildeFlatt scaleLatt δatom δlatt η μ R₀ A₀
      panbbNonsingTrialAccepts E Fatom tildeFlatt scaleLatt (seq k).surrogateE η
        (panbbStepInitAtom Fatom k (seq k)) (panbbStepInitLatt tildeFlatt k (seq k))
        δatom δlatt (seq k).R (seq k).A ℓ) :
    IsNonsingSafeguardedPanbbSeq E Fatom tildeFlatt scaleLatt panbbAtomStepMin panbbAtomStepMax
      panbbLattStepMin panbbLattStepMax δatom δlatt η μ
      (fun k ↦ (panbbNonsingIterateSeq E Fatom tildeFlatt scaleLatt δatom δlatt η μ R₀ A₀ k).R)
      (fun k ↦
        (panbbNonsingIterateSeq E Fatom tildeFlatt scaleLatt δatom δlatt η μ R₀ A₀ k).A) := by
  classical
  set seq := panbbNonsingIterateSeq E Fatom tildeFlatt scaleLatt δatom δlatt η μ R₀ A₀
  rw [isNonsingSafeguardedPanbbSeq_def]; refine ⟨hδatom, hδlatt, fun k ↦ ?_⟩
  have hk := hterm k
  have hEbar :=
    panbbNonsingIterateSeq_surrogateE E Fatom tildeFlatt scaleLatt δatom δlatt η μ R₀ A₀ k
  refine ⟨panbbStepInitAtom Fatom k (seq k), panbbStepInitAtom_mem_Icc Fatom k (seq k),
    panbbStepInitLatt tildeFlatt k (seq k), panbbStepInitLatt_mem_Icc tildeFlatt k (seq k),
    panbbNonsingBacktrackIndex E Fatom tildeFlatt scaleLatt δatom δlatt η k (seq k),
    ?_, ?_, rfl, rfl⟩
  · rw [← hEbar, panbbNonsingBacktrackIndex_def, dite_eq_left hk]; exact Nat.find_spec hk
  · intro m hm; rw [panbbNonsingBacktrackIndex_def, dite_eq_left hk] at hm
    rw [← hEbar]; exact Nat.find_min hk hm

end NonsingSeqDefinitions

private lemma energy_le_surrogateEnergy_of_nonsing {N : ℕ}
    {E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {Fatom : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin N) ℝ}
    {tildeFlatt : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {scaleLatt : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {αatomMin αatomMax αlattMin αlattMax δatom δlatt η : ℝ}
    {μ : ℕ → ℝ} {R : ℕ → Matrix (Fin 3) (Fin N) ℝ} {A : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (hseq : IsNonsingSafeguardedPanbbSeq E Fatom tildeFlatt scaleLatt
      αatomMin αatomMax αlattMin αlattMax δatom δlatt η μ R A)
    (hαatom : 0 ≤ αatomMin) (hαlatt : 0 ≤ αlattMin) (hη : 0 ≤ η) (hμ : ∀ j, 0 ≤ μ j) :
    ∀ k : ℕ, E (R k) (A k) ≤ surrogateEnergy (fun j ↦ E (R j) (A j)) μ k ∧
      surrogateEnergy (fun j ↦ E (R j) (A j)) μ (k + 1) ≤
        surrogateEnergy (fun j ↦ E (R j) (A j)) μ k ∧
      E (R k) (A k) ≤ E (R 0) (A 0) := by
  rw [isNonsingSafeguardedPanbbSeq_def] at hseq
  rcases hseq with ⟨hδatom, hδlatt, hsteps⟩
  refine le_surrogateEnergy_and_antitone (fun j ↦ E (R j) (A j)) hμ fun k ↦ ?_
  rcases hsteps k with ⟨αatom₀, hαatom₀, αlatt₀, hαlatt₀, ℓ, hacc, _, hR, hA⟩
  rw [panbbNonsingTrialAccepts_iff, panbbTrialAccepts_def] at hacc; rw [hR, hA]
  exact nonmonotoneAccepts_le_surrogate hacc.1 hη
    (backtrackStep_nonneg (hαatom.trans hαatom₀.1) hδatom.1.le ℓ)
    (backtrackStep_nonneg (hαlatt.trans hαlatt₀.1) hδlatt.1.le ℓ) (sq_nonneg _) (sq_nonneg _)

private lemma surrogateEnergy_descent_of_nonsing {N : ℕ}
    {E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {Fatom : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin N) ℝ}
    {tildeFlatt : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {scaleLatt : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {αatomMin αatomMax αlattMin αlattMax δatom δlatt η : ℝ}
    {μ : ℕ → ℝ} {R : ℕ → Matrix (Fin 3) (Fin N) ℝ} {A : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (hseq : IsNonsingSafeguardedPanbbSeq E Fatom tildeFlatt scaleLatt
      αatomMin αatomMax αlattMin αlattMax δatom δlatt η μ R A)
    (hαatom : 0 ≤ αatomMin) (hαlatt : 0 ≤ αlattMin) (hη : 0 ≤ η) (hμ : ∀ j, 0 ≤ μ j)
    (k ℓbar : ℕ)
    (hbar : ∀ αatom₀ ∈ Set.Icc αatomMin αatomMax, ∀ αlatt₀ ∈ Set.Icc αlattMin αlattMax,
      panbbNonsingTrialAccepts E Fatom tildeFlatt scaleLatt
        (surrogateEnergy (fun j ↦ E (R j) (A j)) μ k) η αatom₀ αlatt₀ δatom δlatt
        (R k) (A k) ℓbar) :
    surrogateEnergy (fun j ↦ E (R j) (A j)) μ (k + 1) ≤
      surrogateEnergy (fun j ↦ E (R j) (A j)) μ k -
        η * (μ k * surrogateWeight μ k / surrogateWeight μ (k + 1)) *
          (αatomMin * δatom ^ ℓbar * ‖Fatom (R k) (A k)‖ ^ 2 +
           αlattMin * δlatt ^ ℓbar * ‖tildeFlatt (R k) (A k)‖ ^ 2) := by
  rw [isNonsingSafeguardedPanbbSeq_def] at hseq
  rcases hseq with ⟨hδatom, hδlatt, hsteps⟩
  rcases hsteps k with ⟨αatom₀, hαatom₀, αlatt₀, hαlatt₀, ℓ, hacc, hmin, hR, hA⟩
  have hℓ : ℓ ≤ ℓbar := not_lt.mp fun hlt ↦ hmin ℓbar hlt (hbar αatom₀ hαatom₀ αlatt₀ hαlatt₀)
  have hstepAtom := (mul_le_mul_of_nonneg_right hαatom₀.1 (pow_nonneg hδatom.1.le _)).trans
    (backtrackStep_ge_of_le (hαatom.trans hαatom₀.1) hδatom.1 hδatom.2.le hℓ)
  have hstepLatt := (mul_le_mul_of_nonneg_right hαlatt₀.1 (pow_nonneg hδlatt.1.le _)).trans
    (backtrackStep_ge_of_le (hαlatt.trans hαlatt₀.1) hδlatt.1 hδlatt.2.le hℓ)
  have hdec := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right hstepAtom (sq_nonneg ‖Fatom (R k) (A k)‖))
    (mul_le_mul_of_nonneg_right hstepLatt (sq_nonneg ‖tildeFlatt (R k) (A k)‖))) hη
  rw [panbbNonsingTrialAccepts_iff, panbbTrialAccepts_iff] at hacc
  have hEk1 : E (R (k + 1)) (A (k + 1)) ≤
      surrogateEnergy (fun j ↦ E (R j) (A j)) μ k -
        η * (αatomMin * δatom ^ ℓbar * ‖Fatom (R k) (A k)‖ ^ 2 +
          αlattMin * δlatt ^ ℓbar * ‖tildeFlatt (R k) (A k)‖ ^ 2) := by
    rw [hR, hA]; linarith [hacc.1]
  exact surrogateEnergy_succ_le_of_descent (fun j ↦ E (R j) (A j)) hμ k hEk1

private lemma tendsto_zero_matrix_of_norm {m n : Type*} [Fintype m] [Fintype n]
    {f : ℕ → Matrix m n ℝ} (hnorm : Tendsto (fun k ↦ ‖f k‖) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ Matrix.norm_apply_le_frobenius_norm (f k) i j) hnorm)

private lemma continuousAt_sum_univ {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (x : α) (hf : ∀ j ∈ s, ContinuousAt (f j) x) :
    ContinuousAt (fun y ↦ ∑ j ∈ s, f j y) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousAt_const
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuousAt_matrix_mul {α m n p : Type*} [TopologicalSpace α]
    [Fintype n] {A : α → Matrix m n ℝ} {B : α → Matrix n p ℝ} {x : α}
    (hA : ContinuousAt A x) (hB : ContinuousAt B x) :
    ContinuousAt (fun y ↦ A y * B y) x :=
  continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun k ↦
    continuousAt_sum_univ Finset.univ (fun j y ↦ A y i j * B y j k) x fun j _ ↦
      ((continuousAt_apply j _).comp ((continuousAt_apply i _).comp hA)).mul
        ((continuousAt_apply k _).comp ((continuousAt_apply j _).comp hB))

private lemma continuousAt_matrix_smul {α m n : Type*} [TopologicalSpace α]
    (c : ℝ) {A : α → Matrix m n ℝ} {x : α} (hA : ContinuousAt A x) :
    ContinuousAt (fun y ↦ c • A y) x :=
  continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    continuousAt_const.mul ((continuousAt_apply j _).comp ((continuousAt_apply i _).comp hA))

private lemma continuousAt_stressProj {N : ℕ}
    {σ : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {Fatom : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin N) ℝ}
    (V : ℝ) (hV : V ≠ 0)
    {Rstar : Matrix (Fin 3) (Fin N) ℝ} {Astar : Matrix (Fin 3) (Fin 3) ℝ}
    (hdetStar : Astar.det = V)
    (hσ : Continuous (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      σ p.1 p.2))
    (hF : Continuous (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      Fatom p.1 p.2)) :
    ContinuousAt
      (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
        projectLatticeForce p.2 (latticeForceFromStress V (σ p.1 p.2) (Fatom p.1 p.2) p.1 p.2))
      (Rstar, Astar) := by
  have hAdet : Astar.det ≠ 0 := hdetStar.symm ▸ hV
  have hB : ContinuousAt
      (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ reciprocalLattice p.2)
      (Rstar, Astar) := by
    have heq : (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
        reciprocalLattice p.2) = fun p ↦ ((p.2.det)⁻¹ • p.2.adjugate)ᵀ := by
      funext p; rw [reciprocalLattice_def, Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]
    have hdetAt : ContinuousAt
        (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ p.2.det)
        (Rstar, Astar) :=
      continuous_id.matrix_det.continuousAt.comp continuousAt_snd
    have hadjAt : ContinuousAt
        (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ p.2.adjugate)
        (Rstar, Astar) :=
      continuous_id.matrix_adjugate.continuousAt.comp continuousAt_snd
    have hsmul : ContinuousAt
        (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
          (p.2.det)⁻¹ • p.2.adjugate) (Rstar, Astar) :=
      continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
        (hdetAt.inv₀ hAdet).mul
          ((continuousAt_apply j _).comp ((continuousAt_apply i _).comp hadjAt))
    exact continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
      (continuousAt_apply i _).comp ((continuousAt_apply j _).comp hsmul)
  have hT : ContinuousAt
      (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ p.1ᵀ) (Rstar, Astar) :=
    continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
      (continuousAt_apply i _).comp ((continuousAt_apply j _).comp continuousAt_fst)
  have h1 := continuousAt_matrix_smul V (continuousAt_matrix_mul hσ.continuousAt hB)
  have h2 := continuousAt_matrix_mul (continuousAt_matrix_mul hF.continuousAt hT) hB
  have hLFS : ContinuousAt
      (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
        latticeForceFromStress V (σ p.1 p.2) (Fatom p.1 p.2) p.1 p.2) (Rstar, Astar) := by
    have heq : (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
        latticeForceFromStress V (σ p.1 p.2) (Fatom p.1 p.2) p.1 p.2) =
        fun p ↦ V • (σ p.1 p.2 * reciprocalLattice p.2) -
          Fatom p.1 p.2 * p.1ᵀ * reciprocalLattice p.2 := by
      funext p; exact latticeForceFromStress_def V (σ p.1 p.2) (Fatom p.1 p.2) p.1 p.2
    rw [heq]
    exact continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
      ((continuousAt_apply j _).comp ((continuousAt_apply i _).comp h1)).sub
        ((continuousAt_apply j _).comp ((continuousAt_apply i _).comp h2))
  have hGeq : (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      projectLatticeForce p.2 (latticeForceFromStress V (σ p.1 p.2) (Fatom p.1 p.2) p.1 p.2)) =
      fun p ↦ latticeForceFromStress V (σ p.1 p.2) (Fatom p.1 p.2) p.1 p.2 -
        (⟪reciprocalLattice p.2,
          latticeForceFromStress V (σ p.1 p.2) (Fatom p.1 p.2) p.1 p.2⟫_ℝ /
          ‖reciprocalLattice p.2‖ ^ 2) • reciprocalLattice p.2 := by
    funext p; exact projectLatticeForce_def p.2 _
  rw [hGeq]
  have hBnorm_pos : ‖reciprocalLattice Astar‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (reciprocalLattice_ne_zero hAdet))
  have hquot : ContinuousAt
      (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
        ⟪reciprocalLattice p.2,
          latticeForceFromStress V (σ p.1 p.2) (Fatom p.1 p.2) p.1 p.2⟫_ℝ /
          ‖reciprocalLattice p.2‖ ^ 2) (Rstar, Astar) :=
    (hB.inner hLFS).div (hB.norm.pow 2) hBnorm_pos
  exact continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
    ((continuousAt_apply j _).comp ((continuousAt_apply i _).comp hLFS)).sub
      (hquot.mul ((continuousAt_apply j _).comp ((continuousAt_apply i _).comp hB)))

private lemma eq_of_mapClusterPt_of_tendsto {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [T2Space β] {u : ℕ → α} {x : α} {g : α → β} {y : β}
    (hcl : MapClusterPt x atTop u) (hg : ContinuousAt g x) (hlim : Tendsto (g ∘ u) atTop (𝓝 y)) :
    g x = y :=
  eq_of_nhds_neBot (hcl.map hg hlim)

private lemma nonsing_seq_forces_tendsto_zero {N : ℕ}
    {E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {V αatomMin αatomMax αlattMin αlattMax δatom δlatt η μmin μmax : ℝ}
    {μ : ℕ → ℝ} {R : ℕ → Matrix (Fin 3) (Fin N) ℝ} {A : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (hseq : IsNonsingSafeguardedPanbbSeq E (atomicForce E)
      (fun R A ↦ projectLatticeForce A (latticeForce E R A)) (scaleLattice V)
      αatomMin αatomMax αlattMin αlattMax δatom δlatt η μ R A)
    (hA0 : (A 0).det = V) (hV : 0 < V)
    (hαatomMin : 0 < αatomMin) (hαatomBox : αatomMin ≤ αatomMax)
    (hαlattMin : 0 < αlattMin) (hαlattBox : αlattMin ≤ αlattMax)
    (hη : η ∈ Set.Ioo 0 1) (hμmin : 0 < μmin) (hμ : ∀ k, μ k ∈ Set.Icc μmin μmax)
    (hE : IsLocallyLipschitzGrad E) (hcoerc : IsCoerciveOnFeasible E V) :
    (∀ k, (A k).det = V) ∧
      (∀ k, (R k, A k) ∈ sublevelFeasibleSet E V (E (R 0) (A 0))) ∧
      Tendsto (fun k ↦ atomicForce E (R k) (A k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ projectLatticeForce (A k) (latticeForce E (R k) (A k))) atTop (𝓝 0) := by
  have hμ_nn : ∀ j, 0 ≤ μ j := fun j ↦ hμmin.le.trans (hμ j).1
  have hEbar := energy_le_surrogateEnergy_of_nonsing hseq hαatomMin.le hαlattMin.le hη.1.le hμ_nn
  rw [isNonsingSafeguardedPanbbSeq_def] at hseq; rcases hseq with ⟨hδatom, hδlatt, hsteps⟩
  have hseq' : IsNonsingSafeguardedPanbbSeq E (atomicForce E)
      (fun R A ↦ projectLatticeForce A (latticeForce E R A)) (scaleLattice V)
      αatomMin αatomMax αlattMin αlattMax δatom δlatt η μ R A := ⟨hδatom, hδlatt, hsteps⟩
  have hdet_all : ∀ k, (A k).det = V := fun k ↦ by
    induction k with
    | zero => exact hA0
    | succ k _ =>
      obtain ⟨αatom₀, _, αlatt₀, _, ℓ, hacc, _, _, hA⟩ := hsteps k
      rw [hA]
      exact det_scaleLattice V ((panbbNonsingTrialAccepts_iff E (atomicForce E)
        (fun R A ↦ projectLatticeForce A (latticeForce E R A)) (scaleLattice V)
        (surrogateEnergy (fun j ↦ E (R j) (A j)) μ k) η αatom₀ αlatt₀ δatom δlatt
        (R k) (A k) ℓ).mp hacc).2
  have hsub_all : ∀ k, (R k, A k) ∈ sublevelFeasibleSet E V (E (R 0) (A 0)) := fun k ↦
    (mem_sublevelFeasibleSet_iff E V (E (R 0) (A 0)) (R k, A k)).mpr ⟨(hEbar k).2.2, hdet_all k⟩
  obtain ⟨ℓbar, hterm⟩ := backtracking_terminates hV hE hcoerc hη hδatom hδlatt hαatomMin hαatomBox
    hαlattMin hαlattBox (E (R 0) (A 0))
  obtain ⟨⟨Rmin, Amin⟩, _, hmin_is⟩ := exists_isMinOn_sublevelFeasibleSet hE hcoerc
    ⟨(R 0, A 0), hsub_all 0⟩
  let EbarFn := surrogateEnergy (fun j ↦ E (R j) (A j)) μ
  have hEbar_lb : ∀ k, E Rmin Amin ≤ EbarFn k := fun k ↦ (hmin_is (hsub_all k)).trans (hEbar k).1
  let c : ℝ := η * (μmin / (μmax + 1))
  have hc_pos : 0 < c := mul_pos hη.1 (div_pos hμmin (by linarith [(hμ 0).1, (hμ 0).2]))
  let βatom : ℝ := αatomMin * δatom ^ ℓbar; let βlatt : ℝ := αlattMin * δlatt ^ ℓbar
  have hβatom_pos : 0 < βatom := mul_pos hαatomMin (pow_pos hδatom.1 ℓbar)
  have hβlatt_pos : 0 < βlatt := mul_pos hαlattMin (pow_pos hδlatt.1 ℓbar)
  let Δ : ℕ → ℝ := fun k ↦
    βatom * ‖atomicForce E (R k) (A k)‖ ^ 2 +
      βlatt * ‖projectLatticeForce (A k) (latticeForce E (R k) (A k))‖ ^ 2
  have hΔ_nn : ∀ k, 0 ≤ Δ k := fun k ↦ by positivity
  have hdescent : ∀ k, c * Δ k ≤ EbarFn k - EbarFn (k + 1) := fun k ↦ by
    have hbar_k : ∀ αatom₀ ∈ Set.Icc αatomMin αatomMax, ∀ αlatt₀ ∈ Set.Icc αlattMin αlattMax,
        panbbNonsingTrialAccepts E (atomicForce E)
          (fun R A ↦ projectLatticeForce A (latticeForce E R A)) (scaleLattice V)
          (EbarFn k) η αatom₀ αlatt₀ δatom δlatt (R k) (A k) ℓbar := by
      intro αatom₀ hαatom₀ αlatt₀ hαlatt₀
      have hbar_E0 : EbarFn k ≤ E (R 0) (A 0) := by
        induction k with | zero => simp [EbarFn] | succ m ih => exact (hEbar m).2.1.trans ih
      exact (hterm (R k) (A k) (EbarFn k) αatom₀ αlatt₀ ℓbar (hsub_all k) (hEbar k).1 hbar_E0
        hαatom₀ hαlatt₀ le_rfl).2.2.1
    have hdec := surrogateEnergy_descent_of_nonsing hseq' hαatomMin.le hαlattMin.le hη.1.le hμ_nn
      k ℓbar hbar_k
    have hμ_lb := mu_mul_surrogateWeight_div_le hμmin (fun j ↦ (hμ j).1) (fun j ↦ (hμ j).2) k
    have hmul_lb : c * Δ k ≤
        η * (μ k * surrogateWeight μ k / surrogateWeight μ (k + 1)) * Δ k := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμ_lb (hΔ_nn k)) hη.1.le
    linarith
  have hsum : Summable (fun k ↦ c * Δ k) := by
    refine summable_of_sum_range_le (c := E (R 0) (A 0) - E Rmin Amin)
      (fun k ↦ mul_nonneg hc_pos.le (hΔ_nn k)) fun K ↦ ?_
    calc ∑ k ∈ Finset.range K, c * Δ k
        ≤ ∑ k ∈ Finset.range K, (EbarFn k - EbarFn (k + 1)) :=
          Finset.sum_le_sum fun k _ ↦ hdescent k
      _ = EbarFn 0 - EbarFn K := Finset.sum_range_sub' EbarFn K
      _ ≤ E (R 0) (A 0) - E Rmin Amin := by
          simp only [EbarFn, surrogateEnergy_zero]; linarith [hEbar_lb K]
  have hΔ_tendsto : Tendsto Δ atTop (𝓝 0) := by
    simpa only [inv_mul_cancel_left₀ hc_pos.ne', mul_zero] using
      hsum.tendsto_atTop_zero.const_mul c⁻¹
  have hFatom_sq : Tendsto (fun k ↦ ‖atomicForce E (R k) (A k)‖ ^ 2) atTop (𝓝 0) := by
    have h1 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hΔ_tendsto
      (fun k ↦ by positivity) (fun k ↦ le_add_of_nonneg_right (by positivity))
    simpa only [inv_mul_cancel_left₀ hβatom_pos.ne', mul_zero] using h1.const_mul βatom⁻¹
  have hFlatt_sq :
      Tendsto (fun k ↦ ‖projectLatticeForce (A k) (latticeForce E (R k) (A k))‖ ^ 2)
        atTop (𝓝 0) := by
    have h1 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hΔ_tendsto
      (fun k ↦ by positivity) (fun k ↦ le_add_of_nonneg_left (by positivity))
    simpa only [inv_mul_cancel_left₀ hβlatt_pos.ne', mul_zero] using h1.const_mul βlatt⁻¹
  refine ⟨hdet_all, hsub_all, ?_, ?_⟩
  · exact tendsto_zero_matrix_of_norm
      (by simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hFatom_sq.sqrt)
  · exact tendsto_zero_matrix_of_norm
      (by simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hFlatt_sq.sqrt)

private lemma nonsing_cluster_eq_zero {N : ℕ}
    {E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {Fatom : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin N) ℝ}
    {Flatt : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {σ : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {V : ℝ} {R : ℕ → Matrix (Fin 3) (Fin N) ℝ} {A : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (hV : 0 < V)
    (hE_cont : Continuous (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ E p.1 p.2))
    (hFatom_cont :
      Continuous (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ Fatom p.1 p.2))
    (hσ_cont :
      Continuous (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ σ p.1 p.2))
    (hσ_eq : ∀ R A, A.det = V →
      Flatt R A = latticeForceFromStress V (σ R A) (Fatom R A) R A)
    (hdet_all : ∀ k, (A k).det = V)
    (hsub_all : ∀ k, (R k, A k) ∈ sublevelFeasibleSet E V (E (R 0) (A 0)))
    (hFatom_tendsto : Tendsto (fun k ↦ Fatom (R k) (A k)) atTop (𝓝 0))
    (hFlatt_tendsto : Tendsto (fun k ↦ projectLatticeForce (A k) (Flatt (R k) (A k))) atTop (𝓝 0))
    {Rstar : Matrix (Fin 3) (Fin N) ℝ} {Astar : Matrix (Fin 3) (Fin 3) ℝ}
    (hcl : MapClusterPt (Rstar, Astar) atTop (fun k ↦ (R k, A k))) :
    (Rstar, Astar) ∈ sublevelFeasibleSet E V (E (R 0) (A 0)) ∧
      Fatom Rstar Astar = 0 ∧ Elasticity.deviatoric (σ Rstar Astar) = 0 := by
  have hmem : (Rstar, Astar) ∈ sublevelFeasibleSet E V (E (R 0) (A 0)) :=
    (isClosed_sublevelFeasibleSet hE_cont V (E (R 0) (A 0))).mem_of_mapClusterPt hcl
      (Filter.Eventually.of_forall hsub_all)
  have hdetStar : Astar.det = V :=
    ((mem_sublevelFeasibleSet_iff E V (E (R 0) (A 0)) (Rstar, Astar)).mp hmem).2
  have hFatomStar : Fatom Rstar Astar = 0 :=
    eq_of_mapClusterPt_of_tendsto
      (g := fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ Fatom p.1 p.2)
      hcl hFatom_cont.continuousAt hFatom_tendsto
  have hG_at := continuousAt_stressProj V hV.ne' (Rstar := Rstar) hdetStar hσ_cont hFatom_cont
  have hG_lim : Tendsto
      ((fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
        projectLatticeForce p.2 (latticeForceFromStress V (σ p.1 p.2)
          (Fatom p.1 p.2) p.1 p.2)) ∘ fun k ↦ (R k, A k))
      atTop (𝓝 0) :=
    hFlatt_tendsto.congr fun k ↦ by dsimp; rw [← hσ_eq (R k) (A k) (hdet_all k)]
  have hG_zero : projectLatticeForce Astar (latticeForceFromStress V (σ Rstar Astar)
      (Fatom Rstar Astar) Rstar Astar) = 0 :=
    eq_of_mapClusterPt_of_tendsto
      (g := fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
        projectLatticeForce p.2 (latticeForceFromStress V (σ p.1 p.2)
          (Fatom p.1 p.2) p.1 p.2))
      hcl hG_at hG_lim
  exact ⟨hmem, hFatomStar,
    (projectLatticeForce_eq_zero_iff_deviatoric_eq_zero hdetStar hV.ne' hFatomStar rfl).mp
      hG_zero⟩

/-- Global convergence of safeguarded PANBB trajectories with nonsingular intermediate lattice
updates. -/
theorem panbb_convergence {N : ℕ}
    {E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {σ : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {V αatomMin αatomMax αlattMin αlattMax δatom δlatt η μmin μmax : ℝ}
    {μ : ℕ → ℝ} {R : ℕ → Matrix (Fin 3) (Fin N) ℝ} {A : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (hseq : IsNonsingSafeguardedPanbbSeq E (atomicForce E)
      (fun R A ↦ projectLatticeForce A (latticeForce E R A)) (scaleLattice V)
      αatomMin αatomMax αlattMin αlattMax δatom δlatt η μ R A)
    (hA0 : (A 0).det = V) (hV : 0 < V)
    (hαatomMin : 0 < αatomMin) (hαatomBox : αatomMin ≤ αatomMax)
    (hαlattMin : 0 < αlattMin) (hαlattBox : αlattMin ≤ αlattMax)
    (hη : η ∈ Set.Ioo 0 1) (hμmin : 0 < μmin) (hμ : ∀ k, μ k ∈ Set.Icc μmin μmax)
    (hE : IsLocallyLipschitzGrad E)
    (hσ_cont : Continuous (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      σ p.1 p.2))
    (hσ_eq : ∀ R A, A.det = V →
      latticeForce E R A = latticeForceFromStress V (σ R A) (atomicForce E R A) R A)
    (hcoerc : IsCoerciveOnFeasible E V) :
    (∀ k, (R k, A k) ∈ sublevelFeasibleSet E V (E (R 0) (A 0))) ∧
      Tendsto (fun k ↦ atomicForce E (R k) (A k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ projectLatticeForce (A k) (latticeForce E (R k) (A k))) atTop (𝓝 0) ∧
      (∃ Rstar Astar, MapClusterPt (Rstar, Astar) atTop (fun k ↦ (R k, A k))) ∧
      (∀ Rstar Astar, MapClusterPt (Rstar, Astar) atTop (fun k ↦ (R k, A k)) →
        (Rstar, Astar) ∈ sublevelFeasibleSet E V (E (R 0) (A 0)) ∧
          atomicForce E Rstar Astar = 0 ∧ Elasticity.deviatoric (σ Rstar Astar) = 0) := by
  obtain ⟨hdet_all, hsub_all, hFatom_tendsto, hFlatt_tendsto⟩ :=
    nonsing_seq_forces_tendsto_zero hseq hA0 hV hαatomMin hαatomBox hαlattMin hαlattBox
      hη hμmin hμ hE hcoerc
  have hcomp := isCompact_sublevelFeasibleSet hE hcoerc (E (R 0) (A 0))
  have hcluster_ex : ∃ Rstar Astar, MapClusterPt (Rstar, Astar) atTop (fun k ↦ (R k, A k)) := by
    let : FirstCountableTopology (Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ) :=
      inferInstanceAs (FirstCountableTopology ((Fin 3 → Fin N → ℝ) × (Fin 3 → Fin 3 → ℝ)))
    obtain ⟨⟨Rstar, Astar⟩, _, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hsub_all
    have hmap : map (fun n ↦ (R (φ n), A (φ n))) atTop ≤ map (fun k ↦ (R k, A k)) atTop := by
      rw [show (fun n ↦ (R (φ n), A (φ n))) = (fun k ↦ (R k, A k)) ∘ φ from rfl, ← Filter.map_map]
      exact Filter.map_mono hφ_mono.tendsto_atTop
    exact ⟨Rstar, Astar, ClusterPt.mono hφ_lim.mapClusterPt hmap⟩
  exact ⟨hsub_all, hFatom_tendsto, hFlatt_tendsto, hcluster_ex, fun Rstar Astar hcl ↦
    nonsing_cluster_eq_zero hV (hE.1.continuous.comp continuous_prodConfig)
      (continuous_atomicForce hE.1 hE.2.continuous) hσ_cont hσ_eq hdet_all hsub_all
      hFatom_tendsto hFlatt_tendsto hcl⟩

/-- Global convergence of the deterministic nonsingular PANBB iteration sequence
`panbbNonsingIterateSeq`. -/
theorem panbbSeq_convergence {N : ℕ}
    {E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {σ : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {V δatom δlatt η μmin μmax : ℝ} {μ : ℕ → ℝ}
    {R₀ : Matrix (Fin 3) (Fin N) ℝ} {A₀ : Matrix (Fin 3) (Fin 3) ℝ}
    (hA₀ : A₀.det = V) (hV : 0 < V)
    (hδatom : δatom ∈ Set.Ioo 0 1) (hδlatt : δlatt ∈ Set.Ioo 0 1)
    (hη : η ∈ Set.Ioo 0 1) (hμmin : 0 < μmin) (hμ : ∀ k, μ k ∈ Set.Icc μmin μmax)
    (hE : IsLocallyLipschitzGrad E)
    (hσ_cont : Continuous (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      σ p.1 p.2))
    (hσ_eq : ∀ R A, A.det = V →
      latticeForce E R A = latticeForceFromStress V (σ R A) (atomicForce E R A) R A)
    (hcoerc : IsCoerciveOnFeasible E V) :
    let tildeFlatt : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ →
        Matrix (Fin 3) (Fin 3) ℝ := fun R A ↦ projectLatticeForce A (latticeForce E R A)
    let seq := panbbNonsingIterateSeq E (atomicForce E) tildeFlatt (scaleLattice V)
      δatom δlatt η μ R₀ A₀
    (∀ k, ((seq k).R, (seq k).A) ∈ sublevelFeasibleSet E V (E R₀ A₀)) ∧
      Tendsto (fun k ↦ atomicForce E (seq k).R (seq k).A) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ projectLatticeForce (seq k).A (latticeForce E (seq k).R (seq k).A))
        atTop (𝓝 0) ∧
      (∃ Rstar Astar, MapClusterPt (Rstar, Astar) atTop (fun k ↦ ((seq k).R, (seq k).A))) ∧
      (∀ Rstar Astar, MapClusterPt (Rstar, Astar) atTop (fun k ↦ ((seq k).R, (seq k).A)) →
        (Rstar, Astar) ∈ sublevelFeasibleSet E V (E R₀ A₀) ∧
          atomicForce E Rstar Astar = 0 ∧ Elasticity.deviatoric (σ Rstar Astar) = 0) := by
  classical
  intro tildeFlatt seq
  have hAtomMin_pos : 0 < panbbAtomStepMin := by rw [panbbAtomStepMin_def]; norm_num
  have hAtomBox : panbbAtomStepMin ≤ panbbAtomStepMax := by
    rw [panbbAtomStepMin_def, panbbAtomStepMax_def]; norm_num
  have hLattMin_pos : 0 < panbbLattStepMin := by rw [panbbLattStepMin_def]; norm_num
  have hLattBox : panbbLattStepMin ≤ panbbLattStepMax := by
    rw [panbbLattStepMin_def, panbbLattStepMax_def]; norm_num
  obtain ⟨ℓbar, hback⟩ := backtracking_terminates hV hE hcoerc hη hδatom hδlatt
    hAtomMin_pos hAtomBox hLattMin_pos hLattBox (E R₀ A₀)
  have hinv : ∀ k : ℕ,
      ((seq k).R, (seq k).A) ∈ sublevelFeasibleSet E V (E R₀ A₀) ∧
        E (seq k).R (seq k).A ≤ (seq k).surrogateE ∧ (seq k).surrogateE ≤ E R₀ A₀ := by
    intro k
    induction k with
    | zero => rw [mem_sublevelFeasibleSet_iff]; exact ⟨⟨le_rfl, hA₀⟩, le_rfl, le_rfl⟩
    | succ k ih =>
      have hex : ∃ ℓ : ℕ, panbbNonsingTrialAccepts E (atomicForce E) tildeFlatt (scaleLattice V)
          (seq k).surrogateE η (panbbStepInitAtom (atomicForce E) k (seq k))
          (panbbStepInitLatt tildeFlatt k (seq k)) δatom δlatt (seq k).R (seq k).A ℓ :=
        ⟨ℓbar, (hback (seq k).R (seq k).A (seq k).surrogateE
          (panbbStepInitAtom (atomicForce E) k (seq k))
          (panbbStepInitLatt tildeFlatt k (seq k)) ℓbar ih.1 ih.2.1 ih.2.2
          (panbbStepInitAtom_mem_Icc _ _ _) (panbbStepInitLatt_mem_Icc _ _ _) le_rfl).2.2.1⟩
      set ℓ := panbbNonsingBacktrackIndex E (atomicForce E) tildeFlatt (scaleLattice V)
        δatom δlatt η k (seq k)
      have hspec : panbbNonsingTrialAccepts E (atomicForce E) tildeFlatt (scaleLattice V)
          (seq k).surrogateE η (panbbStepInitAtom (atomicForce E) k (seq k))
          (panbbStepInitLatt tildeFlatt k (seq k)) δatom δlatt (seq k).R (seq k).A ℓ := by
        dsimp [ℓ]; rw [panbbNonsingBacktrackIndex_def, dite_eq_left hex]; exact Nat.find_spec hex
      rw [panbbNonsingTrialAccepts_iff, panbbTrialAccepts_def] at hspec
      have hR_eq : (seq (k + 1)).R = trialAtomPos (seq k).R (atomicForce E (seq k).R (seq k).A)
          (backtrackStep (panbbStepInitAtom (atomicForce E) k (seq k)) δatom ℓ) := rfl
      have hA_eq : (seq (k + 1)).A = scaleLattice V (interLatticeMat (seq k).A
          (tildeFlatt (seq k).R (seq k).A)
          (backtrackStep (panbbStepInitLatt tildeFlatt k (seq k)) δlatt ℓ)) := rfl
      have hE_le_bar : E (seq (k + 1)).R (seq (k + 1)).A ≤ (seq k).surrogateE := by
        rw [hR_eq, hA_eq]
        exact nonmonotoneAccepts_le_surrogate hspec.1 hη.1.le
          (backtrackStep_nonneg
            (hAtomMin_pos.le.trans (panbbStepInitAtom_mem_Icc (atomicForce E) k (seq k)).1)
            hδatom.1.le ℓ)
          (backtrackStep_nonneg
            (hLattMin_pos.le.trans (panbbStepInitLatt_mem_Icc tildeFlatt k (seq k)).1)
            hδlatt.1.le ℓ)
          (sq_nonneg _) (sq_nonneg _)
      have hdet_next : (seq (k + 1)).A.det = V := by
        rw [hA_eq]; exact det_scaleLattice V hspec.2
      have hw_nn : 0 ≤ μ k * (seq k).surrogateQ := by
        rw [panbbNonsingIterateSeq_surrogateQ]
        exact mul_nonneg (hμmin.le.trans (hμ k).1)
          (surrogateWeight_pos (fun j ↦ hμmin.le.trans (hμ j).1) k).le
      have hden_pos : 0 < 1 + μ k * (seq k).surrogateQ := by linarith
      have hsurr_eq : (seq (k + 1)).surrogateE =
          ((seq k).surrogateE + μ k * (seq k).surrogateQ * E (seq (k + 1)).R (seq (k + 1)).A) /
            (1 + μ k * (seq k).surrogateQ) :=
        panbbNonsingStep_surrogateE E (atomicForce E) tildeFlatt (scaleLattice V)
          δatom δlatt η μ k (seq k)
      have hle1 : E (seq (k + 1)).R (seq (k + 1)).A ≤ (seq (k + 1)).surrogateE := by
        rw [hsurr_eq, le_div_iff₀ hden_pos]; nlinarith
      have hle2 : (seq (k + 1)).surrogateE ≤ (seq k).surrogateE := by
        rw [hsurr_eq, div_le_iff₀ hden_pos]; nlinarith
      exact ⟨(mem_sublevelFeasibleSet_iff E V (E R₀ A₀) _).mpr
        ⟨hE_le_bar.trans ih.2.2, hdet_next⟩, hle1, hle2.trans ih.2.2⟩
  have hterm : ∀ k : ℕ, ∃ ℓ : ℕ,
      panbbNonsingTrialAccepts E (atomicForce E) tildeFlatt (scaleLattice V) (seq k).surrogateE η
        (panbbStepInitAtom (atomicForce E) k (seq k)) (panbbStepInitLatt tildeFlatt k (seq k))
        δatom δlatt (seq k).R (seq k).A ℓ := fun k ↦
    ⟨ℓbar, (hback (seq k).R (seq k).A (seq k).surrogateE
      (panbbStepInitAtom (atomicForce E) k (seq k))
      (panbbStepInitLatt tildeFlatt k (seq k)) ℓbar (hinv k).1 (hinv k).2.1 (hinv k).2.2
      (panbbStepInitAtom_mem_Icc _ _ _) (panbbStepInitLatt_mem_Icc _ _ _) le_rfl).2.2.1⟩
  exact panbb_convergence (isNonsingSafeguardedPanbbSeq_panbbNonsingIterateSeq
    E (atomicForce E) tildeFlatt (scaleLattice V) hδatom hδlatt hterm)
    hA₀ hV hAtomMin_pos hAtomBox hLattMin_pos hLattBox hη hμmin hμ hE hσ_cont hσ_eq hcoerc

/-- Global convergence for `Algorithm.lean`'s `IsSafeguardedPanbbSeq` under the explicit
nonsingularity condition that no accepted backtracking step produces a singular intermediate
lattice matrix. -/
theorem panbb_convergence_of_nonsing {N : ℕ}
    {E : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {σ : Matrix (Fin 3) (Fin N) ℝ → Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {V αatomMin αatomMax αlattMin αlattMax δatom δlatt η μmin μmax : ℝ}
    {μ : ℕ → ℝ} {R : ℕ → Matrix (Fin 3) (Fin N) ℝ} {A : ℕ → Matrix (Fin 3) (Fin 3) ℝ}
    (hseq : IsSafeguardedPanbbSeq E (atomicForce E)
      (fun R A ↦ projectLatticeForce A (latticeForce E R A)) (scaleLattice V)
      αatomMin αatomMax αlattMin αlattMax δatom δlatt η μ R A)
    (hnonsing : ∀ (k : ℕ) (αatom₀ αlatt₀ : ℝ) (ℓ : ℕ),
      panbbTrialAccepts E (atomicForce E)
        (fun R A ↦ projectLatticeForce A (latticeForce E R A)) (scaleLattice V)
        (surrogateEnergy (fun j ↦ E (R j) (A j)) μ k) η αatom₀ αlatt₀ δatom δlatt
        (R k) (A k) ℓ →
      (∀ m < ℓ, ¬ panbbTrialAccepts E (atomicForce E)
        (fun R A ↦ projectLatticeForce A (latticeForce E R A)) (scaleLattice V)
        (surrogateEnergy (fun j ↦ E (R j) (A j)) μ k) η αatom₀ αlatt₀ δatom δlatt
        (R k) (A k) m) →
      (interLatticeMat (A k) (projectLatticeForce (A k) (latticeForce E (R k) (A k)))
        (backtrackStep αlatt₀ δlatt ℓ)).det ≠ 0)
    (hA0 : (A 0).det = V) (hV : 0 < V)
    (hαatomMin : 0 < αatomMin) (hαatomBox : αatomMin ≤ αatomMax)
    (hαlattMin : 0 < αlattMin) (hαlattBox : αlattMin ≤ αlattMax)
    (hη : η ∈ Set.Ioo 0 1) (hμmin : 0 < μmin) (hμ : ∀ k, μ k ∈ Set.Icc μmin μmax)
    (hE : IsLocallyLipschitzGrad E)
    (hσ_cont : Continuous (fun p : Matrix (Fin 3) (Fin N) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      σ p.1 p.2))
    (hσ_eq : ∀ R A, A.det = V →
      latticeForce E R A = latticeForceFromStress V (σ R A) (atomicForce E R A) R A)
    (hcoerc : IsCoerciveOnFeasible E V) :
    (∀ k, (R k, A k) ∈ sublevelFeasibleSet E V (E (R 0) (A 0))) ∧
      Tendsto (fun k ↦ atomicForce E (R k) (A k)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ projectLatticeForce (A k) (latticeForce E (R k) (A k))) atTop (𝓝 0) ∧
      (∃ Rstar Astar, MapClusterPt (Rstar, Astar) atTop (fun k ↦ (R k, A k))) ∧
      (∀ Rstar Astar, MapClusterPt (Rstar, Astar) atTop (fun k ↦ (R k, A k)) →
        (Rstar, Astar) ∈ sublevelFeasibleSet E V (E (R 0) (A 0)) ∧
          atomicForce E Rstar Astar = 0 ∧ Elasticity.deviatoric (σ Rstar Astar) = 0) := by
  rw [isSafeguardedPanbbSeq_def] at hseq
  rcases hseq with ⟨hδatom, hδlatt, hsteps⟩
  have hseq_nonsing : IsNonsingSafeguardedPanbbSeq E (atomicForce E)
      (fun R A ↦ projectLatticeForce A (latticeForce E R A)) (scaleLattice V)
      αatomMin αatomMax αlattMin αlattMax δatom δlatt η μ R A := by
    refine ⟨hδatom, hδlatt, fun k ↦ ?_⟩
    obtain ⟨αatom₀, hαatom₀, αlatt₀, hαlatt₀, ℓ, hacc, hmin, hR, hA⟩ := hsteps k
    exact ⟨αatom₀, hαatom₀, αlatt₀, hαlatt₀, ℓ,
      ⟨hacc, hnonsing k αatom₀ αlatt₀ ℓ hacc hmin⟩,
      fun m hm hacc_m ↦ hmin m hm hacc_m.1, hR, hA⟩
  exact panbb_convergence hseq_nonsing hA0 hV hαatomMin hαatomBox hαlattMin hαlattBox
    hη hμmin hμ hE hσ_cont hσ_eq hcoerc

end NonsingularTrajectoriesAndConvergence

end Papers.arxiv_2405_02934
