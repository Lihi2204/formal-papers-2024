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

public import Papers.arxiv_2405_02934.Convergence
public import Mathlib.Data.Fin.VecNotation

/-!
# Intended-Domain Witnesses and Compiled-Source Discrepancy Counterexamples

Non-degenerate benchmark crystal relaxation witness and formal Lean counterexamples for the three
compiled-source discrepancies in `PANBB_maintext_v1.tex`
(`arXiv:2405.02934v1`):

1. **Joint hypothesis satisfiability & benchmark trajectory (`panbbSeq_convergence_witness`)**:
   Constructs a non-degenerate $N = 2$ harmonic crystal potential energy `harmonicCrystalEnergy`
   with unit cell volume $V = 2 > 0$, exact virial stress tensor `harmonicCrystalStress`,
   nonzero initial atomic and projected lattice forces, and invokes `panbbSeq_convergence` to
   establish global convergence to an equilibrium crystal state.
2. **Negative unclipped backtracking ceiling (`erratum_rawBacktrackingBound_neg`)**:
   Counterexample to Eq. (A4) (`eqn:constants`) and Theorem 1 using the smooth, coercive quadratic
   potential `flatCrystalEnergy` ($N = 1$, $V = 1$), uniform sublevel bound $M = 2$, local
   Lipschitz bounds $L_{\nabla E} = 1 / 5000$ and $L_{\mathrm{latt}} \le 12 / 10000$, and the exact
   Section II.D default parameters, showing `rawBacktrackingBound < 0` (`≤ -1`) and
   `panbbAtomStepMin < panbbAtomStepMin * panbbDefaultDeltaAtom ^ rawBacktrackingBound ...`, while
   `backtrackingBound = 0`.
3. **Singular intermediate lattice trial at early backtracking
   (`erratum_earlyTrial_singular_interLatticeMat`)**:
   Counterexample to the unguarded line-search criterion Eq. (7) and Theorem 1 using the smooth,
   coercive quadratic potential `quadCrystalEnergy` ($N = 1$, $V = 1$), globally continuous
   polynomial virial stress `quadCrystalStress`, and initial feasible configuration
   `(quadInitAtoms, quadInitLattice)` with exact Section II.D defaults: at $k = 0, \ell = 0$,
   $\det(A_{\mathrm{inter}}^{(0,0)}) = 0$, `panbbTrialAccepts` accepts $\ell = 0$ under totalized
   division to produce `(seq 1).A = 0` and nonzero deviatoric stress, whereas
   `panbbNonsingTrialAccepts` rejects $\ell = 0$ and `panbbNonsingIterateSeq` converges globally via
   `panbbSeq_convergence`.
4. **Sign discrepancy in inner-product optimality identity
   (`erratum_optimality_sign_counterexample`)**:
   Counterexample to Eq. (A5) (`eqn:optimality`) showing
   $\langle F_{\mathrm{atom}}, \tilde R - R \rangle = +\frac{1}{\alpha}\|\tilde R - R\|_F^2 > 0$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2405_02934

open Filter Set
open scoped Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal
  Papers.arxiv_2405_02934 Topology

/-! ### 1. Non-Degenerate Harmonic Crystal Relaxation Witness -/

section CrystalBenchmarkWitness

/-- Smooth, coercive harmonic crystal potential energy functional
$E(R, A) = \frac{1}{2} (\|R\|_F^2 + \|A - I\|_F^2)$ for $N = 2$ atoms. -/
def harmonicCrystalEnergy (R : Matrix (Fin 3) (Fin 2) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (‖R‖ ^ 2 + ‖A - 1‖ ^ 2)

theorem harmonicCrystalEnergy_def (R : Matrix (Fin 3) (Fin 2) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    harmonicCrystalEnergy R A = (1 / 2 : ℝ) * (‖R‖ ^ 2 + ‖A - 1‖ ^ 2) := rfl

/-- Exact polynomial virial stress tensor
$\Sigma(R, A) = \frac{1}{V} (-(A - I) A^\top + (-R) R^\top)$ matching
`latticeForce harmonicCrystalEnergy R A = latticeForceFromStress V Σ Fatom R A`
on `{A | A.det = V}`. -/
def harmonicCrystalStress (V : ℝ) (R : Matrix (Fin 3) (Fin 2) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / V) • (-(A - 1) * Aᵀ + (-R) * Rᵀ)

theorem harmonicCrystalStress_def (V : ℝ) (R : Matrix (Fin 3) (Fin 2) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    harmonicCrystalStress V R A = (1 / V) • (-(A - 1) * Aᵀ + (-R) * Rᵀ) := rfl

private lemma hasGradientAt_harmonicCrystalEnergy (R : Matrix (Fin 3) (Fin 2) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    HasGradientAt (prodEnergy harmonicCrystalEnergy) (prodConfig R (A - 1)) (prodConfig R A) := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto]
  set z := prodConfig R A
  set g := prodConfig R (A - 1)
  have hrem : ∀ z' : ConfigProd 2,
      prodEnergy harmonicCrystalEnergy z' - prodEnergy harmonicCrystalEnergy z -
        (InnerProductSpace.toDual ℝ (ConfigProd 2) g) (z' - z) =
      (1 / 2 : ℝ) * ‖z' - z‖ ^ 2 := by
    intro z'
    set R' := (WithLp.ofLp z').1
    set A' := (WithLp.ofLp z').2
    have hz' : prodEnergy harmonicCrystalEnergy z' = (1 / 2 : ℝ) * (‖R'‖ ^ 2 + ‖A' - 1‖ ^ 2) :=
      rfl
    have hz : prodEnergy harmonicCrystalEnergy z = (1 / 2 : ℝ) * (‖R‖ ^ 2 + ‖A - 1‖ ^ 2) := rfl
    have hdiff : z' - z = prodConfig (R' - R) (A' - A) := WithLp.ofLp_injective 2 rfl
    have hnorm : ‖z' - z‖ ^ 2 = ‖R' - R‖ ^ 2 + ‖A' - A‖ ^ 2 := by
      rw [hdiff, WithLp.prod_norm_sq_eq_of_L2]; rfl
    have hinn : (InnerProductSpace.toDual ℝ (ConfigProd 2) g) (z' - z) =
        ⟪R, R' - R⟫_ℝ + ⟪A - 1, A' - A⟫_ℝ := by
      rw [InnerProductSpace.toDual_apply_apply, hdiff, WithLp.prod_inner_apply]; rfl
    have hRsq : ‖R'‖ ^ 2 = ‖R‖ ^ 2 + 2 * ⟪R, R' - R⟫_ℝ + ‖R' - R‖ ^ 2 := by
      conv_lhs => rw [← add_sub_cancel R R']
      exact norm_add_sq_real R (R' - R)
    have hAsq : ‖A' - 1‖ ^ 2 = ‖A - 1‖ ^ 2 + 2 * ⟪A - 1, A' - A⟫_ℝ + ‖A' - A‖ ^ 2 := by
      conv_lhs => rw [show A' - 1 = (A - 1) + (A' - A) by abel]
      exact norm_add_sq_real (A - 1) (A' - A)
    rw [hz', hz, hinn, hnorm, hRsq, hAsq]; ring
  have hcont : Continuous (fun z' : ConfigProd 2 ↦ (1 / 2 : ℝ) * ‖z' - z‖) :=
    continuous_const.mul (continuous_id.sub continuous_const).norm
  have htend : Tendsto (fun z' : ConfigProd 2 ↦ (1 / 2 : ℝ) * ‖z' - z‖) (𝓝 z) (𝓝 0) := by
    have h := hcont.continuousAt (x := z)
    rwa [ContinuousAt, sub_self, norm_zero, mul_zero] at h
  refine htend.congr' (Eventually.of_forall fun z' ↦ ?_)
  dsimp only
  rw [hrem z', Real.norm_of_nonneg (by positivity)]
  by_cases h0 : ‖z' - z‖ = 0
  · rw [h0]; norm_num
  · field_simp [h0]

/-- `prodEnergy harmonicCrystalEnergy` is differentiable everywhere. -/
theorem differentiable_harmonicCrystalEnergy :
    Differentiable ℝ (prodEnergy harmonicCrystalEnergy) := fun z ↦
  let p := WithLp.ofLp z
  have hz : prodConfig p.1 p.2 = z := WithLp.ofLp_injective 2 rfl
  hz ▸ (hasGradientAt_harmonicCrystalEnergy p.1 p.2).differentiableAt

/-- Explicit product gradient formula for `harmonicCrystalEnergy`. -/
theorem gradient_harmonicCrystalEnergy (R : Matrix (Fin 3) (Fin 2) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    gradient (prodEnergy harmonicCrystalEnergy) (prodConfig R A) = prodConfig R (A - 1) :=
  (hasGradientAt_harmonicCrystalEnergy R A).gradient

/-- Explicit atomic force $F_{\mathrm{atom}}(R, A) = -R$ for `harmonicCrystalEnergy`. -/
theorem atomicForce_harmonicCrystalEnergy (R : Matrix (Fin 3) (Fin 2) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    atomicForce harmonicCrystalEnergy R A = -R := by
  have hgrad := gradient_harmonicCrystalEnergy R A
  rw [gradient_prodEnergy_eq (differentiable_harmonicCrystalEnergy (prodConfig R A))] at hgrad
  have h1 := congrArg (fun z : ConfigProd 2 ↦ (WithLp.ofLp z).1) hgrad
  simp only [prodConfig_fst] at h1
  calc atomicForce harmonicCrystalEnergy R A
      = -(-atomicForce harmonicCrystalEnergy R A) := (neg_neg _).symm
    _ = -R := congrArg Neg.neg h1

/-- Explicit lattice force $F_{\mathrm{latt}}(R, A) = -(A - I)$ for `harmonicCrystalEnergy`. -/
theorem latticeForce_harmonicCrystalEnergy (R : Matrix (Fin 3) (Fin 2) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    latticeForce harmonicCrystalEnergy R A = -(A - 1) := by
  have hgrad := gradient_harmonicCrystalEnergy R A
  rw [gradient_prodEnergy_eq (differentiable_harmonicCrystalEnergy (prodConfig R A))] at hgrad
  have h2 := congrArg (fun z : ConfigProd 2 ↦ (WithLp.ofLp z).2) hgrad
  simp only [prodConfig_snd] at h2
  calc latticeForce harmonicCrystalEnergy R A
      = -(-latticeForce harmonicCrystalEnergy R A) := (neg_neg _).symm
    _ = -(A - 1) := congrArg Neg.neg h2

/-- `harmonicCrystalEnergy` has $1$-Lipschitz continuous gradient (`IsLocallyLipschitzGrad`). -/
theorem isLocallyLipschitzGrad_harmonicCrystalEnergy :
    IsLocallyLipschitzGrad harmonicCrystalEnergy := by
  refine ⟨differentiable_harmonicCrystalEnergy, ?_⟩
  have hlip : LipschitzWith 1 (gradient (prodEnergy harmonicCrystalEnergy)) := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    have hz₁ : prodConfig (WithLp.ofLp z₁).1 (WithLp.ofLp z₁).2 = z₁ :=
      WithLp.ofLp_injective 2 rfl
    have hz₂ : prodConfig (WithLp.ofLp z₂).1 (WithLp.ofLp z₂).2 = z₂ :=
      WithLp.ofLp_injective 2 rfl
    have hgrad1 : gradient (prodEnergy harmonicCrystalEnergy) z₁ =
        z₁ - prodConfig 0 1 := by
      rw [← hz₁, gradient_harmonicCrystalEnergy]
      exact WithLp.ofLp_injective 2 (Prod.ext (sub_zero _).symm rfl)
    have hgrad2 : gradient (prodEnergy harmonicCrystalEnergy) z₂ =
        z₂ - prodConfig 0 1 := by
      rw [← hz₂, gradient_harmonicCrystalEnergy]
      exact WithLp.ofLp_injective 2 (Prod.ext (sub_zero _).symm rfl)
    rw [hgrad1, hgrad2, dist_sub_right, NNReal.coe_one, one_mul]
  exact hlip.locallyLipschitz

/-- `harmonicCrystalEnergy` is coercive over `{A | A.det = V}` for any `V : ℝ`. -/
theorem isCoerciveOnFeasible_harmonicCrystalEnergy (V : ℝ) :
    IsCoerciveOnFeasible harmonicCrystalEnergy V := by
  intro C
  refine ⟨Real.sqrt (2 * max C 0) + 3, fun R A _ hRA ↦ ?_⟩
  have hsq_ge : 2 * max C 0 ≤ ‖R‖ ^ 2 + ‖A - 1‖ ^ 2 := by
    rcases hRA with hR | hA
    · have h1 : Real.sqrt (2 * max C 0) ≤ ‖R‖ := by linarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt (by positivity)] at h2
      linarith [sq_nonneg ‖A - 1‖]
    · have htri : ‖A‖ - ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ≤ ‖A - 1‖ := by
        simpa [sub_add_cancel] using norm_sub_norm_le A (1 : Matrix (Fin 3) (Fin 3) ℝ)
      have hone : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ≤ 3 := by
        refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
        simp [Fin.sum_univ_three]; norm_num
      have h1 : Real.sqrt (2 * max C 0) ≤ ‖A - 1‖ := by linarith
      have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rw [Real.sq_sqrt (by positivity)] at h2
      linarith [sq_nonneg ‖R‖]
  rw [harmonicCrystalEnergy_def]
  linarith [le_max_left C 0]

/-- Continuity of `(R, A) ↦ harmonicCrystalStress V R A` on the entire configuration space. -/
theorem continuous_harmonicCrystalStress (V : ℝ) :
    Continuous (fun p : Matrix (Fin 3) (Fin 2) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      harmonicCrystalStress V p.1 p.2) := by
  have heq : (fun p : Matrix (Fin 3) (Fin 2) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      harmonicCrystalStress V p.1 p.2) =
      fun p ↦ (1 / V) • (-(p.2 - 1) * p.2ᵀ + (-p.1) * p.1ᵀ) := by
    funext p; exact harmonicCrystalStress_def V p.1 p.2
  rw [heq]
  have hAsub : Continuous (fun p : Matrix (Fin 3) (Fin 2) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      -(p.2 - (1 : Matrix (Fin 3) (Fin 3) ℝ))) :=
    (continuous_snd.sub continuous_const).neg
  have hRneg : Continuous (fun p : Matrix (Fin 3) (Fin 2) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ -p.1) :=
    continuous_fst.neg
  have hprod : Continuous (fun p : Matrix (Fin 3) (Fin 2) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      -(p.2 - (1 : Matrix (Fin 3) (Fin 3) ℝ)) * p.2ᵀ + (-p.1) * p.1ᵀ) :=
    (hAsub.matrix_mul continuous_snd.matrix_transpose).add
      (hRneg.matrix_mul continuous_fst.matrix_transpose)
  exact (continuous_const :
    Continuous (fun _ : Matrix (Fin 3) (Fin 2) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦ (1 / V : ℝ))).smul
    hprod

/-- Exact virial stress identity `latticeForce = latticeForceFromStress` on `{A | A.det = V}`. -/
theorem latticeForce_eq_stress_harmonicCrystalEnergy {V : ℝ} (hV : V ≠ 0)
    (R : Matrix (Fin 3) (Fin 2) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (hdet : A.det = V) :
    latticeForce harmonicCrystalEnergy R A =
      latticeForceFromStress V (harmonicCrystalStress V R A)
        (atomicForce harmonicCrystalEnergy R A) R A := by
  have hAdet : A.det ≠ 0 := hdet.symm ▸ hV
  have hAtB : Aᵀ * reciprocalLattice A = 1 := by
    rw [reciprocalLattice_def, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hAdet), Matrix.transpose_one]
  rw [latticeForce_harmonicCrystalEnergy, atomicForce_harmonicCrystalEnergy,
    latticeForceFromStress_def, harmonicCrystalStress_def, Matrix.smul_mul, smul_smul,
    mul_one_div_cancel hV, one_smul, Matrix.add_mul, Matrix.mul_assoc, hAtB,
    Matrix.mul_one, add_sub_cancel_right]

/-- Non-degenerate benchmark atomic positions $R_0 \in \mathbb{R}^{3 \times 2}$ ($N = 2$). -/
def benchAtomPos : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, -1], ![0, 1], ![2, 0]]

/-- Non-degenerate benchmark lattice matrix $A_0 = \mathrm{diag}(2, 1, 1)$ with $\det(A_0) = 2$. -/
def benchLatticeMat : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 1]

theorem benchLatticeMat_det : benchLatticeMat.det = 2 := by
  rw [benchLatticeMat, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num

theorem benchAtomPos_ne_zero : benchAtomPos ≠ 0 := by
  intro h; have h00 := congrFun (congrFun h 0) 0
  simp [benchAtomPos] at h00

private lemma reciprocalLattice_benchLatticeMat :
    reciprocalLattice benchLatticeMat = Matrix.diagonal ![1 / 2, 1, 1] := by
  have hmul : benchLatticeMat * Matrix.diagonal ![1 / 2, 1, 1] = 1 := by
    rw [benchLatticeMat, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hinv : benchLatticeMat⁻¹ = Matrix.diagonal ![1 / 2, 1, 1] :=
    Matrix.inv_eq_right_inv hmul
  rw [reciprocalLattice_def, hinv, Matrix.diagonal_transpose]

theorem benchProjectLatticeForce_ne_zero :
    projectLatticeForce benchLatticeMat
      (latticeForce harmonicCrystalEnergy benchAtomPos benchLatticeMat) ≠ 0 := by
  intro hzero
  have heq : latticeForce harmonicCrystalEnergy benchAtomPos benchLatticeMat =
      latticeForceFromStress 2 (harmonicCrystalStress 2 benchAtomPos benchLatticeMat)
        (atomicForce harmonicCrystalEnergy benchAtomPos benchLatticeMat)
        benchAtomPos benchLatticeMat :=
    latticeForce_eq_stress_harmonicCrystalEnergy (by norm_num)
      benchAtomPos benchLatticeMat benchLatticeMat_det
  have hBnorm : ‖reciprocalLattice benchLatticeMat‖ ^ 2 = 9 / 4 := by
    rw [reciprocalLattice_benchLatticeMat, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp [Fin.sum_univ_three]; norm_num
  rw [heq, projectLatticeForce_def, hBnorm] at hzero
  have h00 := congrFun (congrFun hzero 0) 0
  rw [← heq, latticeForce_harmonicCrystalEnergy, reciprocalLattice_benchLatticeMat,
    Matrix.frobenius_real_inner_eq_sum_mul] at h00
  simp [benchLatticeMat, Fin.sum_univ_three] at h00
  norm_num at h00

/-- Complete non-degenerate benchmark witness applying `panbbSeq_convergence` to
`harmonicCrystalEnergy` ($N = 2$, $V = 2$, constant $\mu_k \equiv 0.05$,
$\delta_{\mathrm{atom}} = 0.1$, $\delta_{\mathrm{latt}} = 0.5$, $\eta = 10^{-4}$). -/
theorem panbbSeq_convergence_witness :
    let μ : ℕ → ℝ := fun _ ↦ (1 / 20 : ℝ)
    let tildeFlatt : Matrix (Fin 3) (Fin 2) ℝ → Matrix (Fin 3) (Fin 3) ℝ →
        Matrix (Fin 3) (Fin 3) ℝ :=
      fun R A ↦ projectLatticeForce A (latticeForce harmonicCrystalEnergy R A)
    let seq := panbbNonsingIterateSeq harmonicCrystalEnergy (atomicForce harmonicCrystalEnergy)
      tildeFlatt (scaleLattice 2) (1 / 10 : ℝ) (1 / 2 : ℝ) (1 / 10000 : ℝ) μ
      benchAtomPos benchLatticeMat
    (∀ k, ((seq k).R, (seq k).A) ∈
        sublevelFeasibleSet harmonicCrystalEnergy 2
          (harmonicCrystalEnergy benchAtomPos benchLatticeMat)) ∧
      Tendsto (fun k ↦ atomicForce harmonicCrystalEnergy (seq k).R (seq k).A) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ projectLatticeForce (seq k).A
          (latticeForce harmonicCrystalEnergy (seq k).R (seq k).A)) atTop (𝓝 0) ∧
      (∃ Rstar Astar, MapClusterPt (Rstar, Astar) atTop (fun k ↦ ((seq k).R, (seq k).A))) ∧
      (∀ Rstar Astar, MapClusterPt (Rstar, Astar) atTop (fun k ↦ ((seq k).R, (seq k).A)) →
        (Rstar, Astar) ∈ sublevelFeasibleSet harmonicCrystalEnergy 2
            (harmonicCrystalEnergy benchAtomPos benchLatticeMat) ∧
          atomicForce harmonicCrystalEnergy Rstar Astar = 0 ∧
          Elasticity.deviatoric (harmonicCrystalStress 2 Rstar Astar) = 0 ∧
          Astar ≠ 0) := by
  have hconv := panbbSeq_convergence
    (E := harmonicCrystalEnergy) (σ := harmonicCrystalStress 2)
    (V := 2) (δatom := 1 / 10) (δlatt := 1 / 2) (η := 1 / 10000)
    (μmin := 1 / 20) (μmax := 1 / 20) (μ := fun _ ↦ 1 / 20)
    (R₀ := benchAtomPos) (A₀ := benchLatticeMat)
    benchLatticeMat_det (by norm_num) (by constructor <;> norm_num)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by norm_num)
    (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    isLocallyLipschitzGrad_harmonicCrystalEnergy
    (continuous_harmonicCrystalStress 2)
    (fun R A hdet ↦ latticeForce_eq_stress_harmonicCrystalEnergy (by norm_num) R A hdet)
    (isCoerciveOnFeasible_harmonicCrystalEnergy 2)
  rcases hconv with ⟨hsub, hFatom, hFlatt, hcl, hlimit⟩
  refine ⟨hsub, hFatom, hFlatt, hcl, fun Rstar Astar hpt ↦ ?_⟩
  rcases hlimit Rstar Astar hpt with ⟨hmem, hFa, hdev⟩
  have hAne : Astar ≠ 0 := by
    intro h0
    have hdet : Astar.det = 2 :=
      ((mem_sublevelFeasibleSet_iff harmonicCrystalEnergy 2
        (harmonicCrystalEnergy benchAtomPos benchLatticeMat) (Rstar, Astar)).mp hmem).2
    have hdet0 : (0 : Matrix (Fin 3) (Fin 3) ℝ).det = 0 := Matrix.det_zero
    rw [h0, hdet0] at hdet
    norm_num at hdet
  exact ⟨hmem, hFa, hdev, hAne⟩

end CrystalBenchmarkWitness

/-! ### 2. Compiled-Source Discrepancy Counterexamples -/

section ErrataCounterexamples

private lemma frobenius_norm_sq_eq_sum {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖M‖ ^ 2 = ∑ i, ∑ j, M i j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma frobenius_norm_transpose_witness {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℝ) : ‖Mᵀ‖ = ‖M‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, Finset.sum_comm]; rfl

private lemma frobenius_norm_mul_le_witness {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum, frobenius_norm_sq_eq_sum,
    show (∑ i : n, ∑ j : p, B i j ^ 2) = ∑ k : p, ∑ j : n, B j k ^ 2 from Finset.sum_comm]
  calc ∑ i : m, ∑ k : p, (A * B) i k ^ 2
      ≤ ∑ i : m, ∑ k : p, (∑ j : n, A i j ^ 2) * (∑ j : n, B j k ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ by
          simpa [Matrix.mul_apply] using
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ B j k)
    _ = (∑ i : m, ∑ j : n, A i j ^ 2) * (∑ k : p, ∑ j : n, B j k ^ 2) := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

private lemma three_mul_norm_adjugate_sq_le (A : Matrix (Fin 3) (Fin 3) ℝ) :
    3 * ‖A.adjugate‖ ^ 2 ≤ (‖A‖ ^ 2) ^ 2 := by
  set r0 := A 0 0 ^ 2 + A 0 1 ^ 2 + A 0 2 ^ 2
  set r1 := A 1 0 ^ 2 + A 1 1 ^ 2 + A 1 2 ^ 2
  set r2 := A 2 0 ^ 2 + A 2 1 ^ 2 + A 2 2 ^ 2
  have hAsum : ‖A‖ ^ 2 = r0 + r1 + r2 := by
    rw [frobenius_norm_sq_eq_sum]; simp only [Fin.sum_univ_three, r0, r1, r2, add_assoc]
  have hadj : ‖A.adjugate‖ ^ 2 =
      ((A 1 1 * A 2 2 - A 1 2 * A 2 1) ^ 2 + (-(A 0 1 * A 2 2) + A 0 2 * A 2 1) ^ 2 +
        (A 0 1 * A 1 2 - A 0 2 * A 1 1) ^ 2) +
      ((-(A 1 0 * A 2 2) + A 1 2 * A 2 0) ^ 2 + (A 0 0 * A 2 2 - A 0 2 * A 2 0) ^ 2 +
        (-(A 0 0 * A 1 2) + A 0 2 * A 1 0) ^ 2) +
      ((A 1 0 * A 2 1 - A 1 1 * A 2 0) ^ 2 + (-(A 0 0 * A 2 1) + A 0 1 * A 2 0) ^ 2 +
        (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2) := by
    rw [frobenius_norm_sq_eq_sum]; simp only [Fin.sum_univ_three]
    rw [Matrix.adjugate_fin_three]; rfl
  have hlag : 2 * ((‖A‖ ^ 2) ^ 2 - 3 * ‖A.adjugate‖ ^ 2) =
      (r0 - r1) ^ 2 + (r0 - r2) ^ 2 + (r1 - r2) ^ 2 +
      6 * ((A 0 0 * A 1 0 + A 0 1 * A 1 1 + A 0 2 * A 1 2) ^ 2 +
        (A 0 0 * A 2 0 + A 0 1 * A 2 1 + A 0 2 * A 2 2) ^ 2 +
        (A 1 0 * A 2 0 + A 1 1 * A 2 1 + A 1 2 * A 2 2) ^ 2) := by
    rw [hAsum, hadj]; dsimp [r0, r1, r2]; ring
  have hnonneg : 0 ≤ 2 * ((‖A‖ ^ 2) ^ 2 - 3 * ‖A.adjugate‖ ^ 2) := by rw [hlag]; positivity
  linarith

/-- Smooth, coercive quadratic crystal potential energy functional ($N = 1$ atom)
$E(R, A) = \frac{1}{10000} (\|R\|_F^2 + \|A\|_F^2)$ with flat curvature. -/
def flatCrystalEnergy (R : Matrix (Fin 3) (Fin 1) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 10000 : ℝ) * (‖R‖ ^ 2 + ‖A‖ ^ 2)

/-- Definitional equation for `flatCrystalEnergy`. -/
theorem flatCrystalEnergy_def (R : Matrix (Fin 3) (Fin 1) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    flatCrystalEnergy R A = (1 / 10000 : ℝ) * (‖R‖ ^ 2 + ‖A‖ ^ 2) := rfl

private lemma hasGradientAt_flatCrystalEnergy (R : Matrix (Fin 3) (Fin 1) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    HasGradientAt (prodEnergy flatCrystalEnergy)
      ((1 / 5000 : ℝ) • prodConfig R A) (prodConfig R A) := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto]
  set z := prodConfig R A
  set g : ConfigProd 1 := (1 / 5000 : ℝ) • z
  have hrem : ∀ z' : ConfigProd 1,
      prodEnergy flatCrystalEnergy z' - prodEnergy flatCrystalEnergy z -
        (InnerProductSpace.toDual ℝ (ConfigProd 1) g) (z' - z) =
      (1 / 10000 : ℝ) * ‖z' - z‖ ^ 2 := by
    intro z'
    have hz' : prodEnergy flatCrystalEnergy z' = (1 / 10000 : ℝ) * ‖z'‖ ^ 2 := by
      rw [prodEnergy_def, flatCrystalEnergy_def, WithLp.prod_norm_sq_eq_of_L2]; rfl
    have hz : prodEnergy flatCrystalEnergy z = (1 / 10000 : ℝ) * ‖z‖ ^ 2 := by
      rw [prodEnergy_def, flatCrystalEnergy_def, WithLp.prod_norm_sq_eq_of_L2]; rfl
    have hinn : (InnerProductSpace.toDual ℝ (ConfigProd 1) g) (z' - z) =
        (1 / 5000 : ℝ) * ⟪z, z' - z⟫_ℝ := by
      rw [InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    have hnsq : ‖z'‖ ^ 2 = ‖z‖ ^ 2 + 2 * ⟪z, z' - z⟫_ℝ + ‖z' - z‖ ^ 2 := by
      conv_lhs => rw [← add_sub_cancel z z']
      exact norm_add_sq_real z (z' - z)
    rw [hz', hz, hinn, hnsq]; ring
  have hcont : Continuous (fun z' : ConfigProd 1 ↦ (1 / 10000 : ℝ) * ‖z' - z‖) :=
    continuous_const.mul (continuous_id.sub continuous_const).norm
  have htend : Tendsto (fun z' : ConfigProd 1 ↦ (1 / 10000 : ℝ) * ‖z' - z‖) (𝓝 z) (𝓝 0) := by
    have h := hcont.continuousAt (x := z)
    rwa [ContinuousAt, sub_self, norm_zero, mul_zero] at h
  refine htend.congr' (Eventually.of_forall fun z' ↦ ?_)
  dsimp only
  rw [hrem z', Real.norm_of_nonneg (by positivity)]
  by_cases h0 : ‖z' - z‖ = 0
  · rw [h0]; norm_num
  · field_simp [h0]

/-- `prodEnergy flatCrystalEnergy` is differentiable everywhere. -/
theorem differentiable_flatCrystalEnergy :
    Differentiable ℝ (prodEnergy flatCrystalEnergy) := fun z ↦
  let p := WithLp.ofLp z
  have hz : prodConfig p.1 p.2 = z := WithLp.ofLp_injective 2 rfl
  hz ▸ (hasGradientAt_flatCrystalEnergy p.1 p.2).differentiableAt

/-- Explicit product gradient formula for `flatCrystalEnergy`. -/
theorem gradient_flatCrystalEnergy (z : ConfigProd 1) :
    gradient (prodEnergy flatCrystalEnergy) z = (1 / 5000 : ℝ) • z := by
  have hz : prodConfig (WithLp.ofLp z).1 (WithLp.ofLp z).2 = z := WithLp.ofLp_injective 2 rfl
  conv_lhs => rw [← hz]
  rw [(hasGradientAt_flatCrystalEnergy _ _).gradient, hz]

/-- Explicit atomic force $F_{\mathrm{atom}}(R, A) = -\frac{1}{5000} R$ for `flatCrystalEnergy`. -/
theorem atomicForce_flatCrystalEnergy (R : Matrix (Fin 3) (Fin 1) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    atomicForce flatCrystalEnergy R A = -((1 / 5000 : ℝ) • R) := by
  have hgrad := gradient_flatCrystalEnergy (prodConfig R A)
  rw [gradient_prodEnergy_eq (differentiable_flatCrystalEnergy (prodConfig R A))] at hgrad
  have h1 := congrArg (fun z : ConfigProd 1 ↦ (WithLp.ofLp z).1) hgrad
  simp only [prodConfig_fst] at h1
  calc atomicForce flatCrystalEnergy R A
      = -(-atomicForce flatCrystalEnergy R A) := (neg_neg _).symm
    _ = -((1 / 5000 : ℝ) • R) := congrArg Neg.neg h1

/-- Explicit lattice force $F_{\mathrm{latt}}(R, A) = -\frac{1}{5000} A$ for `flatCrystalEnergy`. -/
theorem latticeForce_flatCrystalEnergy (R : Matrix (Fin 3) (Fin 1) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    latticeForce flatCrystalEnergy R A = -((1 / 5000 : ℝ) • A) := by
  have hgrad := gradient_flatCrystalEnergy (prodConfig R A)
  rw [gradient_prodEnergy_eq (differentiable_flatCrystalEnergy (prodConfig R A))] at hgrad
  have h2 := congrArg (fun z : ConfigProd 1 ↦ (WithLp.ofLp z).2) hgrad
  simp only [prodConfig_snd] at h2
  calc latticeForce flatCrystalEnergy R A
      = -(-latticeForce flatCrystalEnergy R A) := (neg_neg _).symm
    _ = -((1 / 5000 : ℝ) • A) := congrArg Neg.neg h2

/-- `flatCrystalEnergy` has globally Lipschitz continuous gradient (`IsLocallyLipschitzGrad`). -/
theorem isLocallyLipschitzGrad_flatCrystalEnergy :
    IsLocallyLipschitzGrad flatCrystalEnergy := by
  refine ⟨differentiable_flatCrystalEnergy, ?_⟩
  have hlip : LipschitzWith (1 / 5000 : ℝ≥0) (gradient (prodEnergy flatCrystalEnergy)) := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [gradient_flatCrystalEnergy, gradient_flatCrystalEnergy, dist_eq_norm, ← smul_sub,
      norm_smul, Real.norm_of_nonneg (by norm_num), dist_eq_norm]
    rfl
  exact hlip.locallyLipschitz

/-- `flatCrystalEnergy` is coercive over `{A | A.det = 1}`. -/
theorem isCoerciveOnFeasible_flatCrystalEnergy :
    IsCoerciveOnFeasible flatCrystalEnergy 1 := by
  intro C
  refine ⟨Real.sqrt (10000 * max C 0), fun R A _ hRA ↦ ?_⟩
  have hsq : 10000 * max C 0 ≤ ‖R‖ ^ 2 + ‖A‖ ^ 2 := by
    rcases hRA with hR | hA
    · have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hR 2
      rw [Real.sq_sqrt (by positivity)] at h2
      linarith [sq_nonneg ‖A‖]
    · have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hA 2
      rw [Real.sq_sqrt (by positivity)] at h2
      linarith [sq_nonneg ‖R‖]
  rw [flatCrystalEnergy_def]
  linarith [le_max_left C 0]

/-- Uniform sublevel bounds with `M = 2` on `sublevelFeasibleSet flatCrystalEnergy 1
(flatCrystalEnergy 0 1)`. -/
theorem flatCrystalEnergy_sublevel_uniform_bound :
    ∀ (R : Matrix (Fin 3) (Fin 1) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ),
      (R, A) ∈ sublevelFeasibleSet flatCrystalEnergy 1 (flatCrystalEnergy 0 1) →
      ‖R‖ ≤ 2 ∧ ‖A‖ ≤ 2 ∧ ‖reciprocalLattice A‖ ≤ 2 ∧
        ‖atomicForce flatCrystalEnergy R A‖ ≤ 2 ∧
        ‖transformedLatticeDir A (latticeForce flatCrystalEnergy R A)‖ ≤ 2 ∧
        (1 : ℝ) / 2 ^ 2 ≤ A.minSingularValue := by
  intro R A hRA
  rw [mem_sublevelFeasibleSet_iff] at hRA
  have hE0 : flatCrystalEnergy (0 : Matrix (Fin 3) (Fin 1) ℝ) 1 = 3 / 10000 := by
    rw [flatCrystalEnergy_def, norm_zero, sq, zero_mul, zero_add]
    have hone : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ^ 2 = 3 := by
      rw [frobenius_norm_sq_eq_sum]; simp [Fin.sum_univ_three]; norm_num
    rw [hone]; norm_num
  have hsum_sq : ‖R‖ ^ 2 + ‖A‖ ^ 2 ≤ 3 := by
    have h1 := hRA.1
    change flatCrystalEnergy R A ≤ flatCrystalEnergy (0 : Matrix (Fin 3) (Fin 1) ℝ) 1 at h1
    rw [flatCrystalEnergy_def, hE0] at h1
    linarith
  have hR_le : ‖R‖ ≤ 2 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    linarith [sq_nonneg ‖A‖]
  have hA_le : ‖A‖ ≤ 2 := by
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    linarith [sq_nonneg ‖R‖]
  have hB_le : ‖reciprocalLattice A‖ ≤ 2 := by
    have hinv : A⁻¹ = A.adjugate := by
      rw [Matrix.inv_def, hRA.2, Ring.inverse_one, one_smul]
    rw [reciprocalLattice_def, frobenius_norm_transpose_witness, hinv]
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
    have hadj := three_mul_norm_adjugate_sq_le A
    have hA_sq : ‖A‖ ^ 2 ≤ 3 := by linarith [sq_nonneg ‖R‖]
    have hA4 : (‖A‖ ^ 2) ^ 2 ≤ 9 := by nlinarith [sq_nonneg ‖A‖]
    linarith
  have hFatom_le : ‖atomicForce flatCrystalEnergy R A‖ ≤ 2 := by
    rw [atomicForce_flatCrystalEnergy, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hD_le : ‖transformedLatticeDir A (latticeForce flatCrystalEnergy R A)‖ ≤ 2 := by
    rw [transformedLatticeDir_def]
    have hmul := frobenius_norm_mul_le_witness (reciprocalLattice A)ᵀ
      (projectLatticeForce A (latticeForce flatCrystalEnergy R A))
    rw [frobenius_norm_transpose_witness] at hmul
    have hproj : ‖projectLatticeForce A (latticeForce flatCrystalEnergy R A)‖ ≤ 1 := by
      refine (norm_projectLatticeForce_le A _).trans ?_
      rw [latticeForce_flatCrystalEnergy, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    calc ‖(reciprocalLattice A)ᵀ * projectLatticeForce A (latticeForce flatCrystalEnergy R A)‖
        ≤ ‖reciprocalLattice A‖ * ‖projectLatticeForce A (latticeForce flatCrystalEnergy R A)‖ :=
          hmul
      _ ≤ 2 * 1 := mul_le_mul hB_le hproj (norm_nonneg _) (by norm_num)
      _ = 2 := mul_one 2
  exact ⟨hR_le, hA_le, hB_le, hFatom_le, hD_le,
    min_singularValue_ge_of_det_eq zero_lt_one hRA.2 (by norm_num) hA_le⟩

/-- Upper bound `gradLipschitzOnBall flatCrystalEnergy 2 panbbAtomStepMax ≤ 1 / 5000`. -/
theorem gradLipschitzOnBall_flatCrystalEnergy_le :
    gradLipschitzOnBall flatCrystalEnergy 2 panbbAtomStepMax ≤ 1 / 5000 := by
  rw [gradLipschitzOnBall_def]
  refine Real.sSup_le ?_ (by norm_num)
  rintro _ ⟨⟨z₁, z₂⟩, _, rfl⟩
  dsimp only
  rw [gradient_flatCrystalEnergy, gradient_flatCrystalEnergy, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by norm_num)]
  by_cases h0 : ‖z₁ - z₂‖ = 0
  · rw [h0, mul_zero, div_zero]; norm_num
  · rw [mul_div_cancel_right₀ _ h0]

private lemma gradLipschitzOnBall_flatCrystalEnergy_ge :
    1 / 5000 ≤ gradLipschitzOnBall flatCrystalEnergy 2 panbbAtomStepMax := by
  have hmem : (prodConfig (0 : Matrix (Fin 3) (Fin 1) ℝ) 1,
      prodConfig (0 : Matrix (Fin 3) (Fin 1) ℝ) 0) ∈
      gradBall (N := 1) 2 panbbAtomStepMax ×ˢ gradBall (N := 1) 2 panbbAtomStepMax := by
    have hone : ‖(1 : Matrix (Fin 3) (Fin 3) ℝ)‖ ≤ (3 / 2 : ℝ) * 2 := by
      refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
      rw [frobenius_norm_sq_eq_sum]; simp [Fin.sum_univ_three]; norm_num
    refine ⟨⟨?_, hone⟩, ⟨?_, ?_⟩⟩
    · rw [prodConfig_fst, norm_zero, panbbAtomStepMax_def]; norm_num
    · rw [prodConfig_fst, norm_zero, panbbAtomStepMax_def]; norm_num
    · rw [prodConfig_snd, norm_zero]; norm_num
  have hle := norm_gradient_sub_le_of_mem_gradBall isLocallyLipschitzGrad_flatCrystalEnergy
    hmem.1 hmem.2
  have hne : ‖prodConfig (0 : Matrix (Fin 3) (Fin 1) ℝ) (1 : Matrix (Fin 3) (Fin 3) ℝ) -
      prodConfig 0 0‖ ≠ 0 := by
    intro h0
    have hsub := sub_eq_zero.mp (norm_eq_zero.mp h0)
    have h2 := congrArg (fun z : ConfigProd 1 ↦ (WithLp.ofLp z).2) hsub
    simp only [prodConfig_snd] at h2
    exact one_ne_zero h2
  rw [gradient_flatCrystalEnergy, gradient_flatCrystalEnergy, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by norm_num)] at hle
  exact le_of_mul_le_mul_right hle (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne))

/-- Upper bound `latticeEnergyLipschitzOnBall flatCrystalEnergy 2 panbbAtomStepMax ≤ 12 / 10000`.
-/
theorem latticeEnergyLipschitzOnBall_flatCrystalEnergy_le :
    latticeEnergyLipschitzOnBall flatCrystalEnergy 2 panbbAtomStepMax ≤ 12 / 10000 := by
  rw [latticeEnergyLipschitzOnBall_def]
  refine Real.sSup_le ?_ (by norm_num)
  rintro _ ⟨⟨R, A₁, A₂⟩, ⟨_, hA₁, hA₂⟩, rfl⟩
  dsimp only
  have hA₁_le : ‖A₁‖ ≤ 6 := (show ‖A₁‖ ≤ 3 * 2 from hA₁).trans_eq (by norm_num)
  have hA₂_le : ‖A₂‖ ≤ 6 := (show ‖A₂‖ ≤ 3 * 2 from hA₂).trans_eq (by norm_num)
  have hdiff : |flatCrystalEnergy R A₁ - flatCrystalEnergy R A₂| ≤
      (12 / 10000 : ℝ) * ‖A₁ - A₂‖ := by
    have heq : flatCrystalEnergy R A₁ - flatCrystalEnergy R A₂ =
        (1 / 10000 : ℝ) * (‖A₁‖ - ‖A₂‖) * (‖A₁‖ + ‖A₂‖) := by
      rw [flatCrystalEnergy_def, flatCrystalEnergy_def]; ring
    rw [heq, abs_mul, abs_mul, abs_of_nonneg (by norm_num),
      abs_of_nonneg (add_nonneg (norm_nonneg A₁) (norm_nonneg A₂))]
    have h1 : |‖A₁‖ - ‖A₂‖| ≤ ‖A₁ - A₂‖ := abs_norm_sub_norm_le A₁ A₂
    have h2 : ‖A₁‖ + ‖A₂‖ ≤ 12 := by linarith
    calc (1 / 10000 : ℝ) * |‖A₁‖ - ‖A₂‖| * (‖A₁‖ + ‖A₂‖)
        ≤ (1 / 10000 : ℝ) * ‖A₁ - A₂‖ * 12 := by gcongr
      _ = (12 / 10000 : ℝ) * ‖A₁ - A₂‖ := by ring
  by_cases h0 : ‖A₁ - A₂‖ = 0
  · rw [h0, div_zero]; norm_num
  · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))).mpr hdiff

/-- Counterexample to the unclipped backtracking ceiling formula on `flatCrystalEnergy` ($N = 1$,
$V = 1$) with uniform sublevel bound $M = 2$ and the exact default algorithmic parameters:
`rawBacktrackingBound` is negative (`≤ -1`), falsifying the step-size lower bound
`panbbAtomStepMin ≤ panbbAtomStepMin * panbbDefaultDeltaAtom ^ rawBacktrackingBound ...` when
`ℓ = 0` is accepted from `panbbAtomStepMin`, whereas `backtrackingBound` evaluates to `0`. -/
theorem erratum_rawBacktrackingBound_neg :
    let Lgrad := gradLipschitzOnBall flatCrystalEnergy 2 panbbAtomStepMax
    let Llatt := latticeEnergyLipschitzOnBall flatCrystalEnergy 2 panbbAtomStepMax
    rawBacktrackingBound Lgrad 2 Llatt panbbAtomStepMax panbbLattStepMax
        panbbDefaultDeltaAtom panbbDefaultDeltaLatt panbbDefaultEta < 0 ∧
      panbbAtomStepMin <
        panbbAtomStepMin * panbbDefaultDeltaAtom ^
          rawBacktrackingBound Lgrad 2 Llatt panbbAtomStepMax panbbLattStepMax
            panbbDefaultDeltaAtom panbbDefaultDeltaLatt panbbDefaultEta ∧
      backtrackingBound Lgrad 2 Llatt panbbAtomStepMax panbbLattStepMax
        panbbDefaultDeltaAtom panbbDefaultDeltaLatt panbbDefaultEta = 0 := by
  intro Lgrad Llatt
  have hLgrad : Lgrad = 1 / 5000 :=
    le_antisymm gradLipschitzOnBall_flatCrystalEnergy_le gradLipschitzOnBall_flatCrystalEnergy_ge
  have hLlatt_nn : 0 ≤ Llatt := latticeEnergyLipschitzOnBall_nonneg _ _ _
  have hLlatt_le : Llatt ≤ 12 / 10000 := latticeEnergyLipschitzOnBall_flatCrystalEnergy_le
  set arg1 := Lgrad * panbbAtomStepMax / (2 * (1 - panbbDefaultEta))
  set arg2 := (Lgrad + 2 * scalingErrorConst 2 Llatt) * panbbLattStepMax /
    (2 * (1 - panbbDefaultEta))
  set arg3 := 2 * (2 : ℝ) * panbbLattStepMax
  have harg1_eq : arg1 = 10 / 9999 := by
    dsimp [arg1]; rw [hLgrad, panbbAtomStepMax_def, panbbDefaultEta_def]; norm_num
  have harg2_pos : 0 < arg2 := by
    dsimp [arg2]
    rw [hLgrad, scalingErrorConst_def, panbbLattStepMax_def, panbbDefaultEta_def]
    positivity
  have harg2_le : arg2 ≤ 1 / 2 := by
    dsimp [arg2]
    rw [hLgrad, scalingErrorConst_def, panbbLattStepMax_def, panbbDefaultEta_def]
    have hmul : (1 / 5000 + 2 * ((48 / 7 : ℝ) * 2 ^ 3 * Llatt)) * (1 / 10) /
        (2 * (1 - 1 / 10000)) ≤
        (1 / 5000 + 2 * ((48 / 7 : ℝ) * 2 ^ 3 * (12 / 10000))) * (1 / 10) /
          (2 * (1 - 1 / 10000)) := by
      gcongr
    exact hmul.trans (by norm_num)
  have harg3_eq : arg3 = 2 / 5 := by
    dsimp [arg3]; rw [panbbLattStepMax_def]; norm_num
  have hlog10_pos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hden_atom : 1 / panbbDefaultDeltaAtom = 10 := by
    rw [panbbDefaultDeltaAtom_def]; norm_num
  have hden_latt : 1 / panbbDefaultDeltaLatt = 2 := by
    rw [panbbDefaultDeltaLatt_def]; norm_num
  have ht1 : Real.log arg1 / Real.log (1 / panbbDefaultDeltaAtom) ≤ -1 := by
    rw [hden_atom, div_le_iff₀ hlog10_pos, neg_one_mul, ← Real.log_inv (10 : ℝ)]
    exact Real.log_le_log (by rw [harg1_eq]; norm_num) (by rw [harg1_eq]; norm_num)
  have ht2 : Real.log arg2 / Real.log (1 / panbbDefaultDeltaLatt) ≤ -1 := by
    rw [hden_latt, div_le_iff₀ hlog2_pos, neg_one_mul, ← Real.log_inv (2 : ℝ)]
    exact Real.log_le_log harg2_pos (by linarith)
  have ht3 : Real.log arg3 / Real.log (1 / panbbDefaultDeltaLatt) ≤ -1 := by
    rw [hden_latt, div_le_iff₀ hlog2_pos, neg_one_mul, ← Real.log_inv (2 : ℝ)]
    exact Real.log_le_log (by rw [harg3_eq]; norm_num) (by rw [harg3_eq]; norm_num)
  have hmax_le : max (Real.log arg1 / Real.log (1 / panbbDefaultDeltaAtom))
      (max (Real.log arg2 / Real.log (1 / panbbDefaultDeltaLatt))
        (Real.log arg3 / Real.log (1 / panbbDefaultDeltaLatt))) ≤ ((-1 : ℤ) : ℝ) := by
    simpa using max_le ht1 (max_le ht2 ht3)
  have hraw_le : rawBacktrackingBound Lgrad 2 Llatt panbbAtomStepMax panbbLattStepMax
      panbbDefaultDeltaAtom panbbDefaultDeltaLatt panbbDefaultEta ≤ -1 := by
    rw [rawBacktrackingBound_def]
    exact Int.ceil_le.mpr hmax_le
  have hraw_lt : rawBacktrackingBound Lgrad 2 Llatt panbbAtomStepMax panbbLattStepMax
      panbbDefaultDeltaAtom panbbDefaultDeltaLatt panbbDefaultEta < 0 :=
    lt_of_le_of_lt hraw_le (by decide)
  have hzpow : panbbAtomStepMin <
      panbbAtomStepMin * panbbDefaultDeltaAtom ^
        rawBacktrackingBound Lgrad 2 Llatt panbbAtomStepMax panbbLattStepMax
          panbbDefaultDeltaAtom panbbDefaultDeltaLatt panbbDefaultEta := by
    set ℓraw := rawBacktrackingBound Lgrad 2 Llatt panbbAtomStepMax panbbLattStepMax
      panbbDefaultDeltaAtom panbbDefaultDeltaLatt panbbDefaultEta
    set k : ℕ := Int.toNat (-ℓraw)
    have hk_ge : 1 ≤ k := by omega
    have hℓ_eq : ℓraw = -(k : ℤ) := by omega
    have hpow_ge : (10 : ℝ) ≤ panbbDefaultDeltaAtom ^ ℓraw := by
      rw [hℓ_eq, panbbDefaultDeltaAtom_def, zpow_neg, zpow_natCast, one_div, inv_pow, inv_inv]
      calc (10 : ℝ) = (10 : ℝ) ^ 1 := (pow_one 10).symm
        _ ≤ (10 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk_ge
    have hmin_pos : 0 < panbbAtomStepMin := by rw [panbbAtomStepMin_def]; norm_num
    have hmul : panbbAtomStepMin * 10 ≤ panbbAtomStepMin * panbbDefaultDeltaAtom ^ ℓraw :=
      mul_le_mul_of_nonneg_left hpow_ge hmin_pos.le
    have hlt10 : panbbAtomStepMin < panbbAtomStepMin * 10 := by
      rw [panbbAtomStepMin_def]; norm_num
    exact lt_of_lt_of_le hlt10 hmul
  have hmax1_a : max 1 arg1 = 1 := max_eq_left (by rw [harg1_eq]; norm_num)
  have hmax1_b : max 1 arg2 = 1 := max_eq_left (by linarith)
  have hmax1_c : max 1 arg3 = 1 := max_eq_left (by rw [harg3_eq]; norm_num)
  refine ⟨hraw_lt, hzpow, ?_⟩
  rw [backtrackingBound_def]
  change Nat.ceil (max (Real.log (max 1 arg1) / Real.log (1 / panbbDefaultDeltaAtom))
    (max (Real.log (max 1 arg2) / Real.log (1 / panbbDefaultDeltaLatt))
      (Real.log (max 1 arg3) / Real.log (1 / panbbDefaultDeltaLatt)))) = 0
  simp only [hmax1_a, hmax1_b, hmax1_c, Real.log_one, zero_div, max_self, Nat.ceil_zero]

/-- Smooth, coercive quadratic crystal potential energy functional ($N = 1$ atom) with
anisotropic lattice stiffness along the first lattice vector. -/
def quadCrystalEnergy (R : Matrix (Fin 3) (Fin 1) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (‖R‖ ^ 2 +
      ((10500001 / 10 : ℝ) * (∑ j : Fin 3, A 0 j ^ 2) +
        ∑ j : Fin 3, A 1 j ^ 2 + ∑ j : Fin 3, A 2 j ^ 2))

/-- Definitional equation for `quadCrystalEnergy`. -/
theorem quadCrystalEnergy_def (R : Matrix (Fin 3) (Fin 1) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    quadCrystalEnergy R A =
      (1 / 2 : ℝ) *
        (‖R‖ ^ 2 +
          ((10500001 / 10 : ℝ) * (∑ j : Fin 3, A 0 j ^ 2) +
            ∑ j : Fin 3, A 1 j ^ 2 + ∑ j : Fin 3, A 2 j ^ 2)) := rfl

/-- Globally continuous polynomial virial stress tensor matching
`latticeForce quadCrystalEnergy R A = latticeForceFromStress 1 Σ Fatom R A` on `{A | A.det = 1}`.
-/
def quadCrystalStress (R : Matrix (Fin 3) (Fin 1) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  -(Matrix.diagonal ![10500001 / 10, 1, 1] * A * Aᵀ) - R * Rᵀ +
    (1 - A.det) • Matrix.diagonal ![1, 0, 0]

/-- Definitional equation for `quadCrystalStress`. -/
theorem quadCrystalStress_def (R : Matrix (Fin 3) (Fin 1) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    quadCrystalStress R A =
      -(Matrix.diagonal ![10500001 / 10, 1, 1] * A * Aᵀ) - R * Rᵀ +
        (1 - A.det) • Matrix.diagonal ![1, 0, 0] := rfl

/-- Initial feasible atomic position matrix $R_0 = 0 \in \mathbb{R}^{3 \times 1}$. -/
def quadInitAtoms : Matrix (Fin 3) (Fin 1) ℝ := 0

/-- Definitional equation for `quadInitAtoms`. -/
theorem quadInitAtoms_def : quadInitAtoms = 0 := rfl

/-- Initial feasible unit-volume lattice matrix $A_0 = \mathrm{diag}(2, 1, 1/2)$ with
$\det(A_0) = 1$. -/
def quadInitLattice : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![2, 1, 1 / 2]

/-- Definitional equation for `quadInitLattice`. -/
theorem quadInitLattice_def : quadInitLattice = Matrix.diagonal ![2, 1, 1 / 2] := rfl

/-- Unit-determinant feasibility `quadInitLattice.det = 1`. -/
theorem quadInitLattice_det : quadInitLattice.det = 1 := by
  rw [quadInitLattice_def, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num

private lemma hasGradientAt_quadCrystalEnergy (R : Matrix (Fin 3) (Fin 1) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    HasGradientAt (prodEnergy quadCrystalEnergy)
      (prodConfig R (Matrix.diagonal ![10500001 / 10, 1, 1] * A)) (prodConfig R A) := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_tendsto]
  set D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![10500001 / 10, 1, 1]
  set z := prodConfig R A
  set g := prodConfig R (D * A)
  have hrem : ∀ z' : ConfigProd 1,
      prodEnergy quadCrystalEnergy z' - prodEnergy quadCrystalEnergy z -
        (InnerProductSpace.toDual ℝ (ConfigProd 1) g) (z' - z) =
      quadCrystalEnergy ((WithLp.ofLp z').1 - R) ((WithLp.ofLp z').2 - A) := by
    intro z'
    set R' := (WithLp.ofLp z').1
    set A' := (WithLp.ofLp z').2
    have hz' : prodEnergy quadCrystalEnergy z' = quadCrystalEnergy R' A' := rfl
    have hz : prodEnergy quadCrystalEnergy z = quadCrystalEnergy R A := rfl
    have hdiff : z' - z = prodConfig (R' - R) (A' - A) := WithLp.ofLp_injective 2 rfl
    have hinn : (InnerProductSpace.toDual ℝ (ConfigProd 1) g) (z' - z) =
        ⟪R, R' - R⟫_ℝ + ⟪D * A, A' - A⟫_ℝ := by
      rw [InnerProductSpace.toDual_apply_apply, hdiff, WithLp.prod_inner_apply]; rfl
    have hRsq : ‖R'‖ ^ 2 = ‖R‖ ^ 2 + 2 * ⟪R, R' - R⟫_ℝ + ‖R' - R‖ ^ 2 := by
      conv_lhs => rw [← add_sub_cancel R R']
      exact norm_add_sq_real R (R' - R)
    have hDA : ⟪D * A, A' - A⟫_ℝ =
        (10500001 / 10 : ℝ) * (∑ j : Fin 3, A 0 j * (A' 0 j - A 0 j)) +
          (∑ j : Fin 3, A 1 j * (A' 1 j - A 1 j)) +
          (∑ j : Fin 3, A 2 j * (A' 2 j - A 2 j)) := by
      rw [Matrix.frobenius_real_inner_eq_sum_mul]
      simp [D, Fin.sum_univ_three, Matrix.mul_apply]; ring
    rw [hz', hz, hinn, hDA, quadCrystalEnergy_def, quadCrystalEnergy_def, quadCrystalEnergy_def,
      hRsq]
    simp only [Fin.sum_univ_three, Matrix.sub_apply]
    ring
  have hbound : ∀ z' : ConfigProd 1,
      ‖z' - z‖⁻¹ * ‖prodEnergy quadCrystalEnergy z' - prodEnergy quadCrystalEnergy z -
        (InnerProductSpace.toDual ℝ (ConfigProd 1) g) (z' - z)‖ ≤
      (10500001 / 20 : ℝ) * ‖z' - z‖ := by
    intro z'
    set R' := (WithLp.ofLp z').1
    set A' := (WithLp.ofLp z').2
    have hq_nn : 0 ≤ quadCrystalEnergy (R' - R) (A' - A) := by
      rw [quadCrystalEnergy_def]; positivity
    have hq_le : quadCrystalEnergy (R' - R) (A' - A) ≤ (10500001 / 20 : ℝ) * ‖z' - z‖ ^ 2 := by
      have hAnorm : ‖A' - A‖ ^ 2 =
          (∑ j : Fin 3, (A' 0 j - A 0 j) ^ 2) + (∑ j : Fin 3, (A' 1 j - A 1 j) ^ 2) +
            (∑ j : Fin 3, (A' 2 j - A 2 j) ^ 2) := by
        rw [frobenius_norm_sq_eq_sum, Fin.sum_univ_three]
        simp only [Matrix.sub_apply, add_assoc]
      have hznorm : ‖z' - z‖ ^ 2 = ‖R' - R‖ ^ 2 + ‖A' - A‖ ^ 2 := by
        have hdiff : z' - z = prodConfig (R' - R) (A' - A) := WithLp.ofLp_injective 2 rfl
        rw [hdiff, WithLp.prod_norm_sq_eq_of_L2]; rfl
      have hs0 : 0 ≤ ∑ j : Fin 3, (A' 0 j - A 0 j) ^ 2 :=
        Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      have hs1 : 0 ≤ ∑ j : Fin 3, (A' 1 j - A 1 j) ^ 2 :=
        Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      have hs2 : 0 ≤ ∑ j : Fin 3, (A' 2 j - A 2 j) ^ 2 :=
        Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      rw [quadCrystalEnergy_def, hznorm, hAnorm]
      simp only [Matrix.sub_apply]
      linarith [sq_nonneg ‖R' - R‖]
    rw [hrem z', Real.norm_of_nonneg hq_nn]
    by_cases h0 : ‖z' - z‖ = 0
    · rw [h0, inv_zero, zero_mul, mul_zero]
    · have hpos : 0 < ‖z' - z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      calc ‖z' - z‖⁻¹ * quadCrystalEnergy (R' - R) (A' - A)
          ≤ ‖z' - z‖⁻¹ * ((10500001 / 20 : ℝ) * ‖z' - z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hq_le (inv_nonneg.mpr hpos.le)
        _ = (10500001 / 20 : ℝ) * ‖z' - z‖ := by field_simp [h0]
  have hcont : Continuous (fun z' : ConfigProd 1 ↦ (10500001 / 20 : ℝ) * ‖z' - z‖) :=
    continuous_const.mul (continuous_id.sub continuous_const).norm
  have htend : Tendsto (fun z' : ConfigProd 1 ↦ (10500001 / 20 : ℝ) * ‖z' - z‖) (𝓝 z) (𝓝 0) := by
    have h := hcont.continuousAt (x := z)
    rwa [ContinuousAt, sub_self, norm_zero, mul_zero] at h
  exact squeeze_zero (fun _ ↦ by positivity) hbound htend

/-- `prodEnergy quadCrystalEnergy` is differentiable everywhere. -/
theorem differentiable_quadCrystalEnergy :
    Differentiable ℝ (prodEnergy quadCrystalEnergy) := fun z ↦
  let p := WithLp.ofLp z
  have hz : prodConfig p.1 p.2 = z := WithLp.ofLp_injective 2 rfl
  hz ▸ (hasGradientAt_quadCrystalEnergy p.1 p.2).differentiableAt

/-- Explicit product gradient formula for `quadCrystalEnergy`. -/
theorem gradient_quadCrystalEnergy (R : Matrix (Fin 3) (Fin 1) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    gradient (prodEnergy quadCrystalEnergy) (prodConfig R A) =
      prodConfig R (Matrix.diagonal ![10500001 / 10, 1, 1] * A) :=
  (hasGradientAt_quadCrystalEnergy R A).gradient

/-- Explicit atomic force $F_{\mathrm{atom}}(R, A) = -R$ for `quadCrystalEnergy`. -/
theorem atomicForce_quadCrystalEnergy (R : Matrix (Fin 3) (Fin 1) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    atomicForce quadCrystalEnergy R A = -R := by
  have hgrad := gradient_quadCrystalEnergy R A
  rw [gradient_prodEnergy_eq (differentiable_quadCrystalEnergy (prodConfig R A))] at hgrad
  have h1 := congrArg (fun z : ConfigProd 1 ↦ (WithLp.ofLp z).1) hgrad
  simp only [prodConfig_fst] at h1
  calc atomicForce quadCrystalEnergy R A
      = -(-atomicForce quadCrystalEnergy R A) := (neg_neg _).symm
    _ = -R := congrArg Neg.neg h1

/-- Explicit lattice force for `quadCrystalEnergy`. -/
theorem latticeForce_quadCrystalEnergy (R : Matrix (Fin 3) (Fin 1) ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) :
    latticeForce quadCrystalEnergy R A = -(Matrix.diagonal ![10500001 / 10, 1, 1] * A) := by
  have hgrad := gradient_quadCrystalEnergy R A
  rw [gradient_prodEnergy_eq (differentiable_quadCrystalEnergy (prodConfig R A))] at hgrad
  have h2 := congrArg (fun z : ConfigProd 1 ↦ (WithLp.ofLp z).2) hgrad
  simp only [prodConfig_snd] at h2
  calc latticeForce quadCrystalEnergy R A
      = -(-latticeForce quadCrystalEnergy R A) := (neg_neg _).symm
    _ = -(Matrix.diagonal ![10500001 / 10, 1, 1] * A) := congrArg Neg.neg h2

/-- `quadCrystalEnergy` has globally Lipschitz continuous gradient (`IsLocallyLipschitzGrad`). -/
theorem isLocallyLipschitzGrad_quadCrystalEnergy :
    IsLocallyLipschitzGrad quadCrystalEnergy := by
  refine ⟨differentiable_quadCrystalEnergy, ?_⟩
  have hlip : LipschitzWith (10500001 / 10 : ℝ≥0) (gradient (prodEnergy quadCrystalEnergy)) := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    set R₁ := (WithLp.ofLp z₁).1
    set A₁ := (WithLp.ofLp z₁).2
    set R₂ := (WithLp.ofLp z₂).1
    set A₂ := (WithLp.ofLp z₂).2
    have hz₁ : prodConfig R₁ A₁ = z₁ := WithLp.ofLp_injective 2 rfl
    have hz₂ : prodConfig R₂ A₂ = z₂ := WithLp.ofLp_injective 2 rfl
    rw [← hz₁, ← hz₂, gradient_quadCrystalEnergy, gradient_quadCrystalEnergy, dist_eq_norm,
      dist_eq_norm]
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _))).mp ?_
    have hdiff_g : prodConfig R₁ (Matrix.diagonal ![10500001 / 10, 1, 1] * A₁) -
        prodConfig R₂ (Matrix.diagonal ![10500001 / 10, 1, 1] * A₂) =
        prodConfig (R₁ - R₂) (Matrix.diagonal ![10500001 / 10, 1, 1] * (A₁ - A₂)) := by
      apply WithLp.ofLp_injective 2
      ext i j <;> simp [Matrix.mul_sub]
    have hdiff_z : prodConfig R₁ A₁ - prodConfig R₂ A₂ = prodConfig (R₁ - R₂) (A₁ - A₂) :=
      WithLp.ofLp_injective 2 rfl
    rw [hdiff_g, hdiff_z, WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    change ‖R₁ - R₂‖ ^ 2 + ‖Matrix.diagonal ![10500001 / 10, 1, 1] * (A₁ - A₂)‖ ^ 2 ≤
      (10500001 / 10 : ℝ) ^ 2 * (‖R₁ - R₂‖ ^ 2 + ‖A₁ - A₂‖ ^ 2)
    have hDA_sq : ‖Matrix.diagonal ![10500001 / 10, 1, 1] * (A₁ - A₂)‖ ^ 2 =
        (10500001 / 10 : ℝ) ^ 2 * (∑ j : Fin 3, (A₁ 0 j - A₂ 0 j) ^ 2) +
          (∑ j : Fin 3, (A₁ 1 j - A₂ 1 j) ^ 2) +
          (∑ j : Fin 3, (A₁ 2 j - A₂ 2 j) ^ 2) := by
      rw [frobenius_norm_sq_eq_sum]
      simp [Fin.sum_univ_three, Matrix.mul_apply]; ring
    have hA_sq : ‖A₁ - A₂‖ ^ 2 =
        (∑ j : Fin 3, (A₁ 0 j - A₂ 0 j) ^ 2) + (∑ j : Fin 3, (A₁ 1 j - A₂ 1 j) ^ 2) +
          (∑ j : Fin 3, (A₁ 2 j - A₂ 2 j) ^ 2) := by
      rw [frobenius_norm_sq_eq_sum, Fin.sum_univ_three]
      simp only [Matrix.sub_apply, add_assoc]
    have hs1 : 0 ≤ ∑ j : Fin 3, (A₁ 1 j - A₂ 1 j) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hs2 : 0 ≤ ∑ j : Fin 3, (A₁ 2 j - A₂ 2 j) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    rw [hDA_sq, hA_sq]
    nlinarith [sq_nonneg ‖R₁ - R₂‖]
  exact hlip.locallyLipschitz

/-- Continuity of `(R, A) ↦ quadCrystalStress R A` on the entire configuration space. -/
theorem continuous_quadCrystalStress :
    Continuous (fun p : Matrix (Fin 3) (Fin 1) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      quadCrystalStress p.1 p.2) := by
  have heq : (fun p : Matrix (Fin 3) (Fin 1) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      quadCrystalStress p.1 p.2) =
      fun p ↦ -(Matrix.diagonal ![10500001 / 10, 1, 1] * p.2 * p.2ᵀ) - p.1 * p.1ᵀ +
        (1 - p.2.det) • Matrix.diagonal ![1, 0, 0] := by
    funext p; exact quadCrystalStress_def p.1 p.2
  rw [heq]
  have h1 : Continuous (fun p : Matrix (Fin 3) (Fin 1) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      -(Matrix.diagonal ![10500001 / 10, 1, 1] * p.2 * p.2ᵀ)) :=
    ((continuous_const.matrix_mul continuous_snd).matrix_mul continuous_snd.matrix_transpose).neg
  have h2 : Continuous (fun p : Matrix (Fin 3) (Fin 1) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      p.1 * p.1ᵀ) :=
    continuous_fst.matrix_mul continuous_fst.matrix_transpose
  have h3 : Continuous (fun p : Matrix (Fin 3) (Fin 1) ℝ × Matrix (Fin 3) (Fin 3) ℝ ↦
      (1 - p.2.det) • (Matrix.diagonal ![1, 0, 0] : Matrix (Fin 3) (Fin 3) ℝ)) :=
    (continuous_const.sub continuous_snd.matrix_det).smul continuous_const
  exact (h1.sub h2).add h3

/-- Exact virial stress identity `latticeForce = latticeForceFromStress 1` on `{A | A.det = 1}`. -/
theorem latticeForce_eq_stress_quadCrystalEnergy
    (R : Matrix (Fin 3) (Fin 1) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (hdet : A.det = 1) :
    latticeForce quadCrystalEnergy R A =
      latticeForceFromStress 1 (quadCrystalStress R A)
        (atomicForce quadCrystalEnergy R A) R A := by
  have hAdet : A.det ≠ 0 := hdet.symm ▸ one_ne_zero
  have hAtB : Aᵀ * reciprocalLattice A = 1 := by
    rw [reciprocalLattice_def, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hAdet), Matrix.transpose_one]
  rw [latticeForce_quadCrystalEnergy, atomicForce_quadCrystalEnergy,
    latticeForceFromStress_def, quadCrystalStress_def, hdet, sub_self, zero_smul, add_zero,
    one_smul, Matrix.sub_mul, Matrix.neg_mul,
    Matrix.mul_assoc (Matrix.diagonal ![10500001 / 10, 1, 1]) A Aᵀ,
    Matrix.mul_assoc (Matrix.diagonal ![10500001 / 10, 1, 1]) (A * Aᵀ) (reciprocalLattice A),
    Matrix.mul_assoc A Aᵀ (reciprocalLattice A), hAtB, Matrix.mul_one,
    Matrix.neg_mul R Rᵀ, Matrix.neg_mul (R * Rᵀ) (reciprocalLattice A),
    sub_neg_eq_add, sub_add_cancel]

/-- `quadCrystalEnergy` is coercive over `{A | A.det = 1}`. -/
theorem isCoerciveOnFeasible_quadCrystalEnergy :
    IsCoerciveOnFeasible quadCrystalEnergy 1 := by
  intro C
  refine ⟨Real.sqrt (2 * max C 0), fun R A _ hRA ↦ ?_⟩
  have hsq : 2 * max C 0 ≤ ‖R‖ ^ 2 + ‖A‖ ^ 2 := by
    rcases hRA with hR | hA
    · have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hR 2
      rw [Real.sq_sqrt (by positivity)] at h2
      linarith [sq_nonneg ‖A‖]
    · have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hA 2
      rw [Real.sq_sqrt (by positivity)] at h2
      linarith [sq_nonneg ‖R‖]
  have hAnorm : ‖A‖ ^ 2 =
      (∑ j : Fin 3, A 0 j ^ 2) + (∑ j : Fin 3, A 1 j ^ 2) + (∑ j : Fin 3, A 2 j ^ 2) := by
    rw [frobenius_norm_sq_eq_sum, Fin.sum_univ_three, add_assoc]
  have hs0 : 0 ≤ ∑ j : Fin 3, A 0 j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rw [quadCrystalEnergy_def]
  have hE_ge : (1 / 2 : ℝ) * (‖R‖ ^ 2 + ‖A‖ ^ 2) ≤
      (1 / 2 : ℝ) *
        (‖R‖ ^ 2 +
          ((10500001 / 10 : ℝ) * (∑ j : Fin 3, A 0 j ^ 2) +
            ∑ j : Fin 3, A 1 j ^ 2 + ∑ j : Fin 3, A 2 j ^ 2)) := by
    rw [hAnorm]; linarith
  linarith [le_max_left C 0]

private lemma reciprocalLattice_quadInitLattice :
    reciprocalLattice quadInitLattice = Matrix.diagonal ![1 / 2, 1, 2] := by
  have hmul : quadInitLattice * Matrix.diagonal ![1 / 2, 1, 2] = 1 := by
    rw [quadInitLattice_def, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hinv : quadInitLattice⁻¹ = Matrix.diagonal ![1 / 2, 1, 2] :=
    Matrix.inv_eq_right_inv hmul
  rw [reciprocalLattice_def, hinv, Matrix.diagonal_transpose]

/-- Counterexample showing that omitting a nonsingularity guard on intermediate lattice matrices
in the deterministic PANBB iteration (`panbbIterateSeq`) allows an early `ℓ = 0` backtracking
trial with the default parameters on the smooth coercive unit-volume system
`(quadCrystalEnergy, quadCrystalStress, quadInitAtoms, quadInitLattice)` to hit
`Ainter.det = 0`, accept `ℓ = 0` under totalized division `scaleLattice 1`, leave `{A | A.det = 1}`
with `(seq 1).A = 0` and nonzero deviatoric stress, whereas `panbbNonsingTrialAccepts` rejects
`ℓ = 0` and `panbbNonsingIterateSeq` converges globally via `panbbSeq_convergence`. -/
theorem erratum_earlyTrial_singular_interLatticeMat :
    let tildeFlatt : Matrix (Fin 3) (Fin 1) ℝ → Matrix (Fin 3) (Fin 3) ℝ →
        Matrix (Fin 3) (Fin 3) ℝ :=
      fun R A ↦ projectLatticeForce A (latticeForce quadCrystalEnergy R A)
    let μ : ℕ → ℝ := fun _ ↦ panbbDefaultMu
    let seq := panbbIterateSeq quadCrystalEnergy (atomicForce quadCrystalEnergy)
      tildeFlatt (scaleLattice 1) panbbDefaultDeltaAtom panbbDefaultDeltaLatt
      panbbDefaultEta μ quadInitAtoms quadInitLattice
    let nonsingSeq := panbbNonsingIterateSeq quadCrystalEnergy (atomicForce quadCrystalEnergy)
      tildeFlatt (scaleLattice 1) panbbDefaultDeltaAtom panbbDefaultDeltaLatt
      panbbDefaultEta μ quadInitAtoms quadInitLattice
    let αatom₀ := panbbStepInitAtom (atomicForce quadCrystalEnergy) 0 (seq 0)
    let αlatt₀ := panbbStepInitLatt tildeFlatt 0 (seq 0)
    let Ainter := interLatticeMat (seq 0).A (tildeFlatt (seq 0).R (seq 0).A)
      (backtrackStep αlatt₀ panbbDefaultDeltaLatt 0)
    quadInitLattice.det = 1 ∧
      αatom₀ = panbbAtomStepInit ∧
      αatom₀ ∈ Set.Icc panbbAtomStepMin panbbAtomStepMax ∧
      αlatt₀ = panbbLattStepInit ∧
      αlatt₀ ∈ Set.Icc panbbLattStepMin panbbLattStepMax ∧
      Ainter.det = 0 ∧
      panbbTrialAccepts quadCrystalEnergy (atomicForce quadCrystalEnergy)
        tildeFlatt (scaleLattice 1) (seq 0).surrogateE panbbDefaultEta
        αatom₀ αlatt₀ panbbDefaultDeltaAtom panbbDefaultDeltaLatt (seq 0).R (seq 0).A 0 ∧
      (seq 1).A = 0 ∧
      (seq 1).A.det = 0 ∧
      (seq 1).A.det ≠ 1 ∧
      ((seq 1).R, (seq 1).A) ∉
        sublevelFeasibleSet quadCrystalEnergy 1
          (quadCrystalEnergy quadInitAtoms quadInitLattice) ∧
      Elasticity.deviatoric (quadCrystalStress (seq 1).R (seq 1).A) ≠ 0 ∧
      ¬ panbbNonsingTrialAccepts quadCrystalEnergy (atomicForce quadCrystalEnergy)
        tildeFlatt (scaleLattice 1) (nonsingSeq 0).surrogateE panbbDefaultEta
        αatom₀ αlatt₀ panbbDefaultDeltaAtom panbbDefaultDeltaLatt
        (nonsingSeq 0).R (nonsingSeq 0).A 0 ∧
      (∀ k, ((nonsingSeq k).R, (nonsingSeq k).A) ∈
          sublevelFeasibleSet quadCrystalEnergy 1
            (quadCrystalEnergy quadInitAtoms quadInitLattice)) ∧
      Tendsto (fun k ↦ atomicForce quadCrystalEnergy (nonsingSeq k).R (nonsingSeq k).A)
        atTop (𝓝 0) ∧
      Tendsto (fun k ↦ projectLatticeForce (nonsingSeq k).A
          (latticeForce quadCrystalEnergy (nonsingSeq k).R (nonsingSeq k).A))
        atTop (𝓝 0) ∧
      (∃ Rstar Astar, MapClusterPt (Rstar, Astar) atTop
          (fun k ↦ ((nonsingSeq k).R, (nonsingSeq k).A))) ∧
      (∀ Rstar Astar, MapClusterPt (Rstar, Astar) atTop
          (fun k ↦ ((nonsingSeq k).R, (nonsingSeq k).A)) →
        (Rstar, Astar) ∈ sublevelFeasibleSet quadCrystalEnergy 1
            (quadCrystalEnergy quadInitAtoms quadInitLattice) ∧
          atomicForce quadCrystalEnergy Rstar Astar = 0 ∧
          Elasticity.deviatoric (quadCrystalStress Rstar Astar) = 0) := by
  classical
  intro tildeFlatt μ seq nonsingSeq αatom₀ αlatt₀ Ainter
  have hαatom_eq : αatom₀ = panbbAtomStepInit := by
    dsimp [αatom₀]; rw [panbbStepInitAtom_def]; simp
  have hαlatt_eq : αlatt₀ = panbbLattStepInit := by
    dsimp [αlatt₀]; rw [panbbStepInitLatt_def]; simp
  have hαatom_box : αatom₀ ∈ Set.Icc panbbAtomStepMin panbbAtomStepMax :=
    panbbStepInitAtom_mem_Icc (atomicForce quadCrystalEnergy) 0 (seq 0)
  have hαlatt_box : αlatt₀ ∈ Set.Icc panbbLattStepMin panbbLattStepMax :=
    panbbStepInitLatt_mem_Icc tildeFlatt 0 (seq 0)
  have hB : reciprocalLattice quadInitLattice = Matrix.diagonal ![1 / 2, 1, 2] :=
    reciprocalLattice_quadInitLattice
  have hBnorm : ‖reciprocalLattice quadInitLattice‖ ^ 2 = 21 / 4 := by
    rw [hB, frobenius_norm_sq_eq_sum]; simp [Fin.sum_univ_three]; norm_num
  have hFlatt : latticeForce quadCrystalEnergy quadInitAtoms quadInitLattice =
      Matrix.diagonal ![-10500001 / 5, -1, -1 / 2] := by
    rw [latticeForce_quadCrystalEnergy, quadInitLattice_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hinner :
      ⟪reciprocalLattice quadInitLattice,
        latticeForce quadCrystalEnergy quadInitAtoms quadInitLattice⟫_ℝ = -10500021 / 10 := by
    rw [hB, hFlatt, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [Fin.sum_univ_three]; norm_num
  have htilde : tildeFlatt quadInitAtoms quadInitLattice =
      Matrix.diagonal ![-2000000, 999997 / 5, 4000003 / 10] := by
    change projectLatticeForce quadInitLattice
      (latticeForce quadCrystalEnergy quadInitAtoms quadInitLattice) = _
    rw [projectLatticeForce_def, hinner, hBnorm, hB, hFlatt]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hAinter_eq : Ainter = Matrix.diagonal ![0, 5999997 / 5000000, 9000003 / 10000000] := by
    have hR0 : (seq 0).R = quadInitAtoms := rfl
    have hA0 : (seq 0).A = quadInitLattice := rfl
    have hstepL : backtrackStep αlatt₀ panbbDefaultDeltaLatt 0 = 1 / 1000000 := by
      rw [backtrackStep_zero, hαlatt_eq, panbbLattStepInit_def]
    dsimp [Ainter]
    rw [hR0, hA0, interLatticeMat_def, hstepL, htilde, quadInitLattice_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hdet_zero : Ainter.det = 0 := by
    rw [hAinter_eq, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
  have hscale_zero : scaleLattice 1 Ainter = 0 := by
    rw [scaleLattice_def, hdet_zero, div_zero, Real.signedCbrt_zero, zero_smul]
  have hE0 : quadCrystalEnergy quadInitAtoms quadInitLattice = 84000033 / 40 := by
    rw [quadCrystalEnergy_def, quadInitAtoms_def, norm_zero, sq, zero_mul, zero_add,
      quadInitLattice_def]
    simp [Fin.sum_univ_three]; norm_num
  have hE_zero : quadCrystalEnergy (0 : Matrix (Fin 3) (Fin 1) ℝ) 0 = 0 := by
    rw [quadCrystalEnergy_def, norm_zero]; simp
  have hFatom_zero : atomicForce quadCrystalEnergy quadInitAtoms quadInitLattice = 0 := by
    rw [atomicForce_quadCrystalEnergy, quadInitAtoms_def, neg_zero]
  have htilde_sq : ‖tildeFlatt quadInitAtoms quadInitLattice‖ ^ 2 =
      (-2000000 : ℝ) ^ 2 + (999997 / 5 : ℝ) ^ 2 + (4000003 / 10 : ℝ) ^ 2 := by
    rw [htilde, frobenius_norm_sq_eq_sum]; simp [Fin.sum_univ_three]
  have hacc : panbbTrialAccepts quadCrystalEnergy (atomicForce quadCrystalEnergy)
      tildeFlatt (scaleLattice 1) (seq 0).surrogateE panbbDefaultEta
      αatom₀ αlatt₀ panbbDefaultDeltaAtom panbbDefaultDeltaLatt (seq 0).R (seq 0).A 0 := by
    have hsurr : (seq 0).surrogateE = quadCrystalEnergy quadInitAtoms quadInitLattice := rfl
    have hR0 : (seq 0).R = quadInitAtoms := rfl
    have hA0 : (seq 0).A = quadInitLattice := rfl
    rw [panbbTrialAccepts_iff, hsurr, hR0, hA0, backtrackStep_zero, backtrackStep_zero,
      hαatom_eq, hαlatt_eq, panbbAtomStepInit_def, panbbLattStepInit_def, panbbDefaultEta_def]
    have hAinter0 : interLatticeMat quadInitLattice (tildeFlatt quadInitAtoms quadInitLattice)
        (1 / 1000000 : ℝ) = Ainter := by
      dsimp [Ainter]; rw [hR0, hA0, backtrackStep_zero, hαlatt_eq, panbbLattStepInit_def]
    have hRtrial : trialAtomPos quadInitAtoms
        (atomicForce quadCrystalEnergy quadInitAtoms quadInitLattice) (48 / 1000 : ℝ) = 0 := by
      rw [trialAtomPos_def, hFatom_zero, smul_zero, add_zero, quadInitAtoms_def]
    rw [hAinter0, hscale_zero, hRtrial, hE_zero, hE0, hFatom_zero, norm_zero, htilde_sq]
    norm_num
  have hidx_zero : panbbBacktrackIndex quadCrystalEnergy (atomicForce quadCrystalEnergy)
      tildeFlatt (scaleLattice 1) panbbDefaultDeltaAtom panbbDefaultDeltaLatt panbbDefaultEta
      0 (seq 0) = 0 := by
    have hex : ∃ ℓ : ℕ, panbbTrialAccepts quadCrystalEnergy (atomicForce quadCrystalEnergy)
        tildeFlatt (scaleLattice 1) (seq 0).surrogateE panbbDefaultEta
        (panbbStepInitAtom (atomicForce quadCrystalEnergy) 0 (seq 0))
        (panbbStepInitLatt tildeFlatt 0 (seq 0))
        panbbDefaultDeltaAtom panbbDefaultDeltaLatt (seq 0).R (seq 0).A ℓ :=
      ⟨0, hacc⟩
    rw [panbbBacktrackIndex_def, dite_eq_left hex]
    exact Nat.le_zero.mp (Nat.find_min' hex hacc)
  have hseq1_A : (seq 1).A = 0 := by
    have hdef : (seq 1).A = scaleLattice 1
        (interLatticeMat (seq 0).A (tildeFlatt (seq 0).R (seq 0).A)
          (backtrackStep αlatt₀ panbbDefaultDeltaLatt
            (panbbBacktrackIndex quadCrystalEnergy (atomicForce quadCrystalEnergy)
              tildeFlatt (scaleLattice 1) panbbDefaultDeltaAtom panbbDefaultDeltaLatt
              panbbDefaultEta 0 (seq 0)))) := rfl
    rw [hdef, hidx_zero]
    exact hscale_zero
  have hseq1_det : (seq 1).A.det = 0 := by rw [hseq1_A, Matrix.det_zero]
  have hseq1_det_ne : (seq 1).A.det ≠ 1 := by rw [hseq1_det]; norm_num
  have hseq1_not_mem : ((seq 1).R, (seq 1).A) ∉
      sublevelFeasibleSet quadCrystalEnergy 1
        (quadCrystalEnergy quadInitAtoms quadInitLattice) := by
    rw [mem_sublevelFeasibleSet_iff]; exact fun h ↦ hseq1_det_ne h.2
  have hseq1_stress_ne : Elasticity.deviatoric (quadCrystalStress (seq 1).R (seq 1).A) ≠ 0 := by
    have hseq1_R : (seq 1).R = 0 := by
      have hdef : (seq 1).R = trialAtomPos (seq 0).R
          (atomicForce quadCrystalEnergy (seq 0).R (seq 0).A)
          (backtrackStep αatom₀ panbbDefaultDeltaAtom
            (panbbBacktrackIndex quadCrystalEnergy (atomicForce quadCrystalEnergy)
              tildeFlatt (scaleLattice 1) panbbDefaultDeltaAtom panbbDefaultDeltaLatt
              panbbDefaultEta 0 (seq 0))) := rfl
      have hR0 : (seq 0).R = quadInitAtoms := rfl
      have hA0 : (seq 0).A = quadInitLattice := rfl
      rw [hdef, hidx_zero, hR0, hA0, backtrackStep_zero, trialAtomPos_def, hFatom_zero,
        smul_zero, add_zero, quadInitAtoms_def]
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    rw [hseq1_R, hseq1_A, Elasticity.deviatoric_apply, quadCrystalStress_def] at h00
    simp [Matrix.trace, Fin.sum_univ_three] at h00
    norm_num at h00
  have hnonsing_rej : ¬ panbbNonsingTrialAccepts quadCrystalEnergy (atomicForce quadCrystalEnergy)
      tildeFlatt (scaleLattice 1) (nonsingSeq 0).surrogateE panbbDefaultEta
      αatom₀ αlatt₀ panbbDefaultDeltaAtom panbbDefaultDeltaLatt
      (nonsingSeq 0).R (nonsingSeq 0).A 0 := by
    intro hns
    rw [panbbNonsingTrialAccepts_iff] at hns
    have hA0_eq : (nonsingSeq 0).A = (seq 0).A := rfl
    have hR0_eq : (nonsingSeq 0).R = (seq 0).R := rfl
    rw [hA0_eq, hR0_eq] at hns
    exact hns.2 hdet_zero
  have hconv := panbbSeq_convergence
    (E := quadCrystalEnergy) (σ := quadCrystalStress)
    (V := 1) (δatom := panbbDefaultDeltaAtom) (δlatt := panbbDefaultDeltaLatt)
    (η := panbbDefaultEta) (μmin := panbbDefaultMu) (μmax := panbbDefaultMu)
    (μ := μ) (R₀ := quadInitAtoms) (A₀ := quadInitLattice)
    quadInitLattice_det zero_lt_one
    ⟨by rw [panbbDefaultDeltaAtom_def]; norm_num, by rw [panbbDefaultDeltaAtom_def]; norm_num⟩
    ⟨by rw [panbbDefaultDeltaLatt_def]; norm_num, by rw [panbbDefaultDeltaLatt_def]; norm_num⟩
    ⟨by rw [panbbDefaultEta_def]; norm_num, by rw [panbbDefaultEta_def]; norm_num⟩
    (by rw [panbbDefaultMu_def]; norm_num)
    (fun _ ↦ ⟨le_rfl, le_rfl⟩)
    isLocallyLipschitzGrad_quadCrystalEnergy
    continuous_quadCrystalStress
    latticeForce_eq_stress_quadCrystalEnergy
    isCoerciveOnFeasible_quadCrystalEnergy
  rcases hconv with ⟨hsub, hFa, hFl, hcl, hlim⟩
  exact ⟨quadInitLattice_det, hαatom_eq, hαatom_box, hαlatt_eq, hαlatt_box, hdet_zero,
    hacc, hseq1_A, hseq1_det, hseq1_det_ne, hseq1_not_mem, hseq1_stress_ne, hnonsing_rej,
    hsub, hFa, hFl, hcl, hlim⟩

/-- Counterexample showing that for nonzero atomic forces `Fatom` and positive step size `α > 0`
with `Rtrial = trialAtomPos R Fatom α`, the atomic inner product `⟪Fatom, Rtrial - R⟫_ℝ` equals
`+(1 / α) * ‖Rtrial - R‖ ^ 2 > 0` rather than `-(1 / α) * ‖Rtrial - R‖ ^ 2`: on
`(benchAtomPos, benchLatticeMat)` with `α = 1`, `⟪Fatom, Rtrial - R⟫_ℝ = 7` whereas
`-(1 / 1) * ‖Rtrial - R‖ ^ 2 = -7`. -/
theorem erratum_optimality_sign_counterexample :
    let Fatom := atomicForce harmonicCrystalEnergy benchAtomPos benchLatticeMat
    let Rtrial := trialAtomPos benchAtomPos Fatom 1
    ⟪Fatom, Rtrial - benchAtomPos⟫_ℝ = 7 ∧
      -(1 / (1 : ℝ)) * ‖Rtrial - benchAtomPos‖ ^ 2 = -7 ∧
      ⟪Fatom, Rtrial - benchAtomPos⟫_ℝ ≠
        -(1 / (1 : ℝ)) * ‖Rtrial - benchAtomPos‖ ^ 2 := by
  intro Fatom Rtrial
  have hFatom : Fatom = -benchAtomPos :=
    atomicForce_harmonicCrystalEnergy benchAtomPos benchLatticeMat
  have hdiff : Rtrial - benchAtomPos = -benchAtomPos := by
    rw [show Rtrial = trialAtomPos benchAtomPos Fatom 1 from rfl,
      trialAtomPos_sub, one_smul, hFatom]
  have hnorm_sq : ‖benchAtomPos‖ ^ 2 = 7 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [benchAtomPos, Fin.sum_univ_three]; norm_num
  have hinner : ⟪Fatom, Rtrial - benchAtomPos⟫_ℝ = 7 := by
    rw [hFatom, hdiff, real_inner_self_eq_norm_sq, norm_neg, hnorm_sq]
  have hrhs : -(1 / (1 : ℝ)) * ‖Rtrial - benchAtomPos‖ ^ 2 = -7 := by
    rw [hdiff, norm_neg, hnorm_sq]; norm_num
  exact ⟨hinner, hrhs, by linarith⟩

end ErrataCounterexamples

end Papers.arxiv_2405_02934
