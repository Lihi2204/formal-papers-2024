module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Prasad Chakri Dhanakoti, "Stability of
   Cantilever-like Structures with Applications to Soft Robot Arms", arXiv:2407.07601 (v1),
   https://arxiv.org/abs/2407.07601, DOI: https://doi.org/10.1098/rspa.2024.0561. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07601.Defs
import Papers.arxiv_2407_07601.KirchhoffRod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Symmetries, Dimensionless Rescaling, and Exact Cantilever Equilibria

Structural symmetries, dimensionless rescaling, symmetry-breaking obstructions, and closed-form
equilibrium witnesses for the tip-loaded Kirchhoff cantilever system in S. P. C. Dhanakoti,
*Stability of Cantilever-like Structures with Applications to Soft Robot Arms*, `arXiv:2407.07601v1`
(*Proc. R. Soc. A* **481**, 20240561, 2025).

## Main declarations

* `2π`-periodicity and antipodal invariance (`director_neg` is in `KirchhoffRod`):
  `clampQuat_add_two_pi`, `clampQuat_add_four_pi`, `directorPoly_neg`, `leverArm_neg`,
  `hamiltonianMoment_neg_neg`, `director3JacobianMatrix_neg`, `rodHamiltonian_neg_neg`,
  `isRodHamiltonianEquilibriumOn_neg_iff`, `satisfiesRodNaturalBC_neg_iff`,
  `satisfiesRodClampedBC_add_two_pi_neg_iff`, `stabilityMatrix_neg_left`,
  `stabilityMatrix_neg_neg`.
* Dimensionless rescaling: `hamiltonianMoment_rescaled`,
  `isRodHamiltonianEquilibriumOn_rescaled_iff`, `satisfiesRodClampedBC_rescaled_iff`,
  `satisfiesRodNaturalBC_rescaled_iff`, `dimensionless_cantilever_odes_and_bcs`.
* `ℤ₂` mirror symmetry and symmetry breaking (`û₃`, `Δ₁`): `mirrorVec3`, `mirrorQuat`,
  `clampQuat_neg_eq_mirrorQuat`, `quatGen_zero_mulVec_mirrorQuat`,
  `quatGen_one_mulVec_mirrorQuat`, `quatGen_two_mulVec_mirrorQuat`,
  `hamiltonianMoment_zero_mirrorQuat`, `hamiltonianMoment_one_mirrorQuat`,
  `hamiltonianMoment_two_mirrorQuat`, `directorPoly_zero_mirrorQuat`,
  `directorPoly_one_mirrorQuat`, `directorPoly_two_mirrorQuat`, `director_zero_mirrorQuat`,
  `director_one_mirrorQuat`, `director_two_mirrorQuat`,
  `director3JacobianMatrix_transpose_mulVec_mirrorQuat`, `leverArm_mirrorVec3_mirrorQuat`,
  `leverArm_mirrorQuat_of_zero`, `isRodHamiltonianEquilibriumOn_mirror_iff`,
  `satisfiesRodClampedBC_mirror_iff`, `satisfiesRodNaturalBC_mirror_iff`,
  `cantilever_mirror_symmetry_iff`, `torsion_breaks_mirror_symmetry`,
  `not_mirror_equilibrium_of_torsion_ne_zero`, `leverArm_zero_breaks_mirror_naturalBC`,
  `not_mirror_naturalBC_of_leverArm_zero_ne_zero`,
  `not_mirror_naturalBC_of_planar_tip_and_leverArm_zero_ne_zero`.
* `SO(2)` rotational gauge invariance: `quatGaugeRot`, `quatGaugeRot_mem_orthogonalGroup`,
  `quatGaugeRot_mulVec_clampQuat`, `directorPoly_two_quatGaugeRot`, `director_two_quatGaugeRot`,
  `isRodHamiltonianEquilibriumOn_quatGaugeRot_iff`, `satisfiesRodClampedBC_quatGaugeRot_iff`,
  `satisfiesRodNaturalBC_quatGaugeRot_iff`, `isotropic_straight_rod_gauge_invariance`.
* Unstressed equilibrium witnesses: `straightRod_isEquilibrium`, `circularArcQuat`,
  `circularArcCenterline`, `circularArc_isEquilibrium`, `helixMat`, `helixFreq`, `helixQuat`,
  `helixDarbouxVec`, `helixCenterline`, `helixRod_isEquilibrium`, `helixRod_clamped_isEquilibrium`.

## Source correspondence & notes

Read against `Arxiv.tex` (`arXiv:2407.07601v1`), lines 299 and
557–702. In lines 607–608, the rescaled ODEs print `m_j` rather than
`\tilde{m}_j` from `m_i = E I \hat{u}_1 \tilde{m}_i`, and line 615 prints `\tilde{m}_i(l)` at
the free end `s̄ = φ = l \hat{u}_1`; `dimensionless_cantilever_odes_and_bcs` uses the exact
rescaled moment `hamiltonianMoment j (qTil sBar) (μTil sBar) = (EI * u1)⁻¹ * m_j` at `φ`.
-/

public section

noncomputable section

open Matrix Set

namespace Papers.arxiv_2407_07601

/-! ### 1. Clamp Rotation Periodicity and Antipodal `SU(2) → SO(3)` Invariance -/

section PeriodicityAndAntipodal

private lemma hasDerivWithinAt_neg_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {S : Set ℝ} {s : ℝ} :
    HasDerivWithinAt (fun τ ↦ -f τ) (-f') S s ↔ HasDerivWithinAt f f' S s :=
  ⟨fun h ↦ by
    convert h.neg using 1
    · ext τ; simp
    · simp,
  fun h ↦ h.neg⟩

private lemma hasDerivWithinAt_linear_equiv_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (R : F →L[ℝ] E) (hRL : ∀ x, R (L x) = x)
    {f : ℝ → E} {f' : E} {S : Set ℝ} {s : ℝ} :
    HasDerivWithinAt (fun τ ↦ L (f τ)) (L f') S s ↔ HasDerivWithinAt f f' S s :=
  ⟨fun h ↦ by
    convert R.hasFDerivAt.comp_hasDerivWithinAt s h using 1
    · ext τ; exact (hRL (f τ)).symm
    · exact (hRL f').symm,
    fun h ↦ L.hasFDerivAt.comp_hasDerivWithinAt s h⟩

private lemma dot_self_pos {n : ℕ} {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have hnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 ↦ hv ?_)
  ext i; by_contra hne
  have hlt : 0 < v i * v i := mul_self_pos.mpr hne
  have hle : v i * v i ≤ v ⬝ᵥ v :=
    Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)
  linarith

private lemma eq_of_hasDerivAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ∀ x : ℝ, HasDerivAt f 0 x) (x y : ℝ) : f x = f y :=
  is_const_of_deriv_eq_zero (fun t ↦ (hf t).differentiableAt) (fun t ↦ (hf t).deriv) x y

/-- Rotating the clamped end by `2π` negates `clampQuat θ`. -/
theorem clampQuat_add_two_pi (θ : ℝ) : clampQuat (θ + 2 * Real.pi) = -clampQuat θ := by
  have hdiv : (θ + 2 * Real.pi) / 2 = θ / 2 + Real.pi := by ring
  ext i; fin_cases i <;> simp [clampQuat_def, hdiv, Real.sin_add_pi, Real.cos_add_pi]

/-- Rotating the clamped end by `4π` returns the identical Euler parameter `clampQuat θ`. -/
theorem clampQuat_add_four_pi (θ : ℝ) : clampQuat (θ + 4 * Real.pi) = clampQuat θ := by
  have h4 : θ + 4 * Real.pi = (θ + 2 * Real.pi) + 2 * Real.pi := by ring
  rw [h4, clampQuat_add_two_pi, clampQuat_add_two_pi, neg_neg]

/-- The quadratic director numerator `directorPoly i` is invariant under `q ↦ -q`. -/
@[simp]
theorem directorPoly_neg (i : Fin 3) (q : Fin 4 → ℝ) : directorPoly i (-q) = directorPoly i q := by
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [directorPoly_zero_def, directorPoly_one_def, directorPoly_two_def]

/-- The tip lever arm `leverArm Δ` is invariant under `q ↦ -q`. -/
@[simp]
theorem leverArm_neg (Δ : Fin 3 → ℝ) (q : Fin 4 → ℝ) : leverArm Δ (-q) = leverArm Δ q := by
  simp [leverArm_def, director_neg]

/-- Simultaneous antipodal negation `(q, μ) ↦ (-q, -μ)` preserves `hamiltonianMoment`. -/
theorem hamiltonianMoment_neg_neg (i : Fin 3) (q μ : Fin 4 → ℝ) :
    hamiltonianMoment i (-q) (-μ) = hamiltonianMoment i q μ := by
  simp [hamiltonianMoment_apply, mulVec_neg]

/-- The Jacobian `director3JacobianMatrix` is linear and therefore odd under `q ↦ -q`. -/
@[simp]
theorem director3JacobianMatrix_neg (q : Fin 4 → ℝ) :
    director3JacobianMatrix (-q) = -director3JacobianMatrix q := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [director3JacobianMatrix_def]

/-- Simultaneous antipodal negation `(q, μ) ↦ (-q, -μ)` preserves `rodHamiltonian`. -/
theorem rodHamiltonian_neg_neg (K uHat : ℝ → Fin 3 → ℝ) (r n : Fin 3 → ℝ)
    (q μ : Fin 4 → ℝ) (s : ℝ) :
    rodHamiltonian K uHat r n (-q) (-μ) s = rodHamiltonian K uHat r n q μ s := by
  simp only [rodHamiltonian_apply, directorPoly_neg, hamiltonianMoment_neg_neg]

/-- Antipodal invariance of the canonical Kirchhoff rod Hamiltonian ODEs under
`(q, μ) ↦ (-q, -μ)`. -/
theorem isRodHamiltonianEquilibriumOn_neg_iff (K uHat : ℝ → Fin 3 → ℝ) (l : ℝ)
    (r n : ℝ → Fin 3 → ℝ) (q μ : ℝ → Fin 4 → ℝ) :
    IsRodHamiltonianEquilibriumOn K uHat l r n (fun s ↦ -q s) (fun s ↦ -μ s) ↔
      IsRodHamiltonianEquilibriumOn K uHat l r n q μ := by
  simp only [isRodHamiltonianEquilibriumOn_def, directorPoly_neg, hamiltonianMoment_neg_neg,
    director3JacobianMatrix_neg, mulVec_neg, transpose_neg, neg_mulVec]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
  · refine forall₂_congr fun s _ ↦ ?_
    simp only [smul_neg, Finset.sum_neg_distrib, hasDerivWithinAt_neg_iff]
  · refine forall₂_congr fun s _ ↦ ?_
    have hvec :
        (∑ j : Fin 3, (((K s j)⁻¹ * hamiltonianMoment j (q s) (μ s) + uHat s j) * (1 / 2 : ℝ)) •
            (-(quatGen j *ᵥ μ s))) - -((director3JacobianMatrix (q s))ᵀ *ᵥ n s) =
          -((∑ j : Fin 3, (((K s j)⁻¹ * hamiltonianMoment j (q s) (μ s) + uHat s j) *
            (1 / 2 : ℝ)) • (quatGen j *ᵥ μ s)) - (director3JacobianMatrix (q s))ᵀ *ᵥ n s) := by
      ext k; simp [smul_neg, Finset.sum_neg_distrib]; ring
    rw [hvec, hasDerivWithinAt_neg_iff]

/-- Antipodal invariance of the natural free-end boundary conditions under `(q, μ) ↦ (-q, -μ)`. -/
theorem satisfiesRodNaturalBC_neg_iff (F Δ : Fin 3 → ℝ) (l : ℝ) (r n : ℝ → Fin 3 → ℝ)
    (q μ : ℝ → Fin 4 → ℝ) :
    SatisfiesRodNaturalBC F Δ l r n (fun s ↦ -q s) (fun s ↦ -μ s) ↔
      SatisfiesRodNaturalBC F Δ l r n q μ := by
  simp only [satisfiesRodNaturalBC_def, director_neg, leverArm_neg, hamiltonianMoment_neg_neg,
    neg_dotProduct, dotProduct_neg, neg_neg]

/-- Adding `2π` to the clamp angle corresponds to antipodal negation `q ↦ -q` in the clamped
boundary condition. -/
theorem satisfiesRodClampedBC_add_two_pi_neg_iff (θ : ℝ) (r : ℝ → Fin 3 → ℝ)
    (q : ℝ → Fin 4 → ℝ) :
    SatisfiesRodClampedBC (clampQuat (θ + 2 * Real.pi)) r (fun s ↦ -q s) ↔
      SatisfiesRodClampedBC (clampQuat θ) r q := by
  simp [clampQuat_add_two_pi]

/-- Negating `q` alone negates the shooting `stabilityMatrix`. -/
theorem stabilityMatrix_neg_left (q : ℝ → Fin 4 → ℝ) (dq : Fin 3 → ℝ → Fin 4 → ℝ) (s : ℝ) :
    stabilityMatrix (fun τ ↦ -q τ) dq s = -stabilityMatrix q dq s := by
  ext i j; simp [mulVec_neg]

/-- Simultaneously negating `(q, dq)` preserves the shooting `stabilityMatrix`. -/
theorem stabilityMatrix_neg_neg (q : ℝ → Fin 4 → ℝ) (dq : Fin 3 → ℝ → Fin 4 → ℝ) (s : ℝ) :
    stabilityMatrix (fun τ ↦ -q τ) (fun j τ ↦ -dq j τ) s = stabilityMatrix q dq s := by
  ext i j; simp [mulVec_neg]

end PeriodicityAndAntipodal

/-! ### 2. Dimensionless Rescaling (`s̄ = u₁ s`) -/

section DimensionlessRescaling

private lemma hasDerivWithinAt_rescaled_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u1 : ℝ} (hu1 : 0 < u1) {c : ℝ} (hc : c ≠ 0) {l sBar : ℝ} (f : ℝ → E) (f' : E) :
    HasDerivWithinAt (fun τ ↦ c • f (τ / u1)) (c • u1⁻¹ • f') (Icc 0 (l * u1)) sBar ↔
      HasDerivWithinAt f f' (Icc 0 l) (sBar / u1) := by
  have hu1ne : u1 ≠ 0 := hu1.ne'
  have hmaps1 : MapsTo (fun τ : ℝ ↦ τ / u1) (Icc 0 (l * u1)) (Icc 0 l) := fun _ hτ ↦
    ⟨div_nonneg hτ.1 hu1.le, (div_le_iff₀ hu1).mpr hτ.2⟩
  have hmaps2 : MapsTo (fun τ : ℝ ↦ u1 * τ) (Icc 0 l) (Icc 0 (l * u1)) := fun _ hτ ↦
    ⟨mul_nonneg hu1.le hτ.1, (mul_le_mul_of_nonneg_left hτ.2 hu1.le).trans_eq (mul_comm _ _)⟩
  constructor
  · intro hg
    have hd : HasDerivWithinAt (fun τ : ℝ ↦ u1 * τ) u1 (Icc 0 l) (sBar / u1) := by
      simpa using ((hasDerivAt_id (sBar / u1)).const_mul u1).hasDerivWithinAt
    have hcomp := hg.scomp_of_eq (sBar / u1) hd hmaps2 (by field_simp [hu1ne])
    convert hcomp.const_smul c⁻¹ using 1
    · ext τ; simp [Function.comp, mul_div_cancel_left₀ _ hu1ne, inv_smul_smul₀ hc]
    · simp only [smul_smul]
      rw [show c⁻¹ * (u1 * (c * u1⁻¹)) = 1 by field_simp [hc, hu1ne], one_smul]
  · intro hf
    have hd : HasDerivWithinAt (fun τ : ℝ ↦ τ / u1) u1⁻¹ (Icc 0 (l * u1)) sBar := by
      simpa [one_div] using ((hasDerivAt_id sBar).div_const u1).hasDerivWithinAt
    exact (hf.scomp sBar hd hmaps1).const_smul c

/-- Rescaling the impetus `μ` by `(EI * u1)⁻¹` scales `hamiltonianMoment` by `(EI * u1)⁻¹`. -/
theorem hamiltonianMoment_rescaled (EI u1 : ℝ) (q μ : Fin 4 → ℝ) (i : Fin 3) :
    hamiltonianMoment i q ((EI * u1)⁻¹ • μ) = (EI * u1)⁻¹ * hamiltonianMoment i q μ := by
  simp [hamiltonianMoment_apply, smul_dotProduct]; ring

/-- Equivalence between the dimensional Kirchhoff Hamiltonian equilibrium equations on `[0, l]`
and the non-dimensionalized system on `[0, l * u1]`. -/
theorem isRodHamiltonianEquilibriumOn_rescaled_iff {EI u1 l : ℝ} (hEI : EI ≠ 0) (hu1 : 0 < u1)
    (K uHat : ℝ → Fin 3 → ℝ) (r n : ℝ → Fin 3 → ℝ) (q μ : ℝ → Fin 4 → ℝ) :
    let φ := l * u1
    let KBar : ℝ → Fin 3 → ℝ := fun sBar i ↦ K (sBar / u1) i / EI
    let uBar : ℝ → Fin 3 → ℝ := fun sBar i ↦ uHat (sBar / u1) i / u1
    let rTil : ℝ → Fin 3 → ℝ := fun sBar ↦ u1 • r (sBar / u1)
    let nTil : ℝ → Fin 3 → ℝ := fun sBar ↦ (EI * u1 ^ 2)⁻¹ • n (sBar / u1)
    let qTil : ℝ → Fin 4 → ℝ := fun sBar ↦ q (sBar / u1)
    let μTil : ℝ → Fin 4 → ℝ := fun sBar ↦ (EI * u1)⁻¹ • μ (sBar / u1)
    IsRodHamiltonianEquilibriumOn KBar uBar φ rTil nTil qTil μTil ↔
      IsRodHamiltonianEquilibriumOn K uHat l r n q μ := by
  intro φ KBar uBar rTil nTil qTil μTil
  have hu1ne : u1 ≠ 0 := hu1.ne'
  have hEIu1 : (EI * u1)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hEI hu1ne)
  have hEIu2 : (EI * u1 ^ 2)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hEI (pow_ne_zero 2 hu1ne))
  have hi_iff : ∀ P : ℝ → Prop,
      (∀ sBar ∈ Icc (0 : ℝ) φ, P (sBar / u1)) ↔ (∀ s ∈ Icc (0 : ℝ) l, P s) := fun P ↦
    ⟨fun h s hs ↦ by
      have hsBar : u1 * s ∈ Icc 0 φ := ⟨mul_nonneg hu1.le hs.1,
        (mul_le_mul_of_nonneg_left hs.2 hu1.le).trans_eq (mul_comm _ _)⟩
      simpa [mul_div_cancel_left₀ _ hu1ne] using h (u1 * s) hsBar,
    fun h sBar hsBar ↦ h (sBar / u1) ⟨div_nonneg hsBar.1 hu1.le, (div_le_iff₀ hu1).mpr hsBar.2⟩⟩
  have hcoeff : ∀ sBar j,
      ((KBar sBar j)⁻¹ * hamiltonianMoment j (qTil sBar) (μTil sBar) + uBar sBar j) *
          (1 / 2 : ℝ) =
        u1⁻¹ * (((K (sBar / u1) j)⁻¹ * hamiltonianMoment j (q (sBar / u1)) (μ (sBar / u1)) +
          uHat (sBar / u1) j) * (1 / 2 : ℝ)) := by
    intro sBar j; dsimp [KBar, uBar, qTil, μTil]; rw [hamiltonianMoment_rescaled]
    by_cases hK : K (sBar / u1) j = 0
    · simp [hK]; ring
    · field_simp [hEI, hu1ne, hK]
  rw [isRodHamiltonianEquilibriumOn_def, isRodHamiltonianEquilibriumOn_def]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · rw [← hi_iff _]; refine forall₂_congr fun sBar _ ↦ ?_
    have hsc : directorPoly 2 (qTil sBar) = u1 • u1⁻¹ • directorPoly 2 (q (sBar / u1)) := by
      simp [qTil, hu1ne]
    conv_lhs => rw [hsc]
    exact hasDerivWithinAt_rescaled_iff hu1 hu1ne r (directorPoly 2 (q (sBar / u1)))
  · rw [← hi_iff _]; refine forall₂_congr fun sBar _ ↦ ?_
    simpa [nTil] using
      (hasDerivWithinAt_rescaled_iff hu1 hEIu2 n (0 : Fin 3 → ℝ) (l := l) (sBar := sBar))
  · rw [← hi_iff _]; refine forall₂_congr fun sBar _ ↦ ?_
    have hrhs :
        (∑ j : Fin 3, (((KBar sBar j)⁻¹ * hamiltonianMoment j (qTil sBar) (μTil sBar) +
          uBar sBar j) * (1 / 2 : ℝ)) • (quatGen j *ᵥ qTil sBar)) =
        (1 : ℝ) • u1⁻¹ • (∑ j : Fin 3, (((K (sBar / u1) j)⁻¹ *
          hamiltonianMoment j (q (sBar / u1)) (μ (sBar / u1)) + uHat (sBar / u1) j) *
          (1 / 2 : ℝ)) • (quatGen j *ᵥ q (sBar / u1))) := by
      rw [one_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff sBar j, smul_smul]
    conv_lhs => rw [hrhs]
    simpa [qTil] using (hasDerivWithinAt_rescaled_iff hu1 one_ne_zero q _ (l := l) (sBar := sBar))
  · rw [← hi_iff _]; refine forall₂_congr fun sBar _ ↦ ?_
    have hrhs :
        (∑ j : Fin 3, (((KBar sBar j)⁻¹ * hamiltonianMoment j (qTil sBar) (μTil sBar) +
          uBar sBar j) * (1 / 2 : ℝ)) • (quatGen j *ᵥ μTil sBar)) -
          (director3JacobianMatrix (qTil sBar))ᵀ *ᵥ nTil sBar =
        (EI * u1)⁻¹ • u1⁻¹ • ((∑ j : Fin 3, (((K (sBar / u1) j)⁻¹ *
          hamiltonianMoment j (q (sBar / u1)) (μ (sBar / u1)) + uHat (sBar / u1) j) *
          (1 / 2 : ℝ)) • (quatGen j *ᵥ μ (sBar / u1))) -
          (director3JacobianMatrix (q (sBar / u1)))ᵀ *ᵥ n (sBar / u1)) := by
      rw [smul_sub, smul_sub, Finset.smul_sum, Finset.smul_sum]; congr 1
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [μTil]; rw [hcoeff sBar j, mulVec_smul, smul_smul, smul_smul, smul_smul]
        congr 1; ring
      · dsimp only [qTil, nTil]; rw [mulVec_smul, smul_smul]; congr 1; field_simp [hEI, hu1ne]
    conv_lhs => rw [hrhs]
    simpa [μTil] using (hasDerivWithinAt_rescaled_iff hu1 hEIu1 μ _ (l := l) (sBar := sBar))

/-- Equivalence of the clamped boundary condition under dimensionless rescaling. -/
theorem satisfiesRodClampedBC_rescaled_iff {u1 : ℝ} (hu1 : 0 < u1) (q₀ : Fin 4 → ℝ)
    (r : ℝ → Fin 3 → ℝ) (q : ℝ → Fin 4 → ℝ) :
    SatisfiesRodClampedBC q₀ (fun sBar ↦ u1 • r (sBar / u1)) (fun sBar ↦ q (sBar / u1)) ↔
      SatisfiesRodClampedBC q₀ r q := by
  simp [satisfiesRodClampedBC_iff, hu1.ne']

/-- Equivalence of the natural free-end boundary conditions under dimensionless rescaling. -/
theorem satisfiesRodNaturalBC_rescaled_iff {EI u1 l : ℝ} (hEI : EI ≠ 0) (hu1 : 0 < u1)
    (F Δ : Fin 3 → ℝ) (r n : ℝ → Fin 3 → ℝ) (q μ : ℝ → Fin 4 → ℝ) :
    let φ := l * u1
    let rTil : ℝ → Fin 3 → ℝ := fun sBar ↦ u1 • r (sBar / u1)
    let nTil : ℝ → Fin 3 → ℝ := fun sBar ↦ (EI * u1 ^ 2)⁻¹ • n (sBar / u1)
    let qTil : ℝ → Fin 4 → ℝ := fun sBar ↦ q (sBar / u1)
    let μTil : ℝ → Fin 4 → ℝ := fun sBar ↦ (EI * u1)⁻¹ • μ (sBar / u1)
    SatisfiesRodNaturalBC ((EI * u1 ^ 2)⁻¹ • F) (u1 • Δ) φ rTil nTil qTil μTil ↔
      SatisfiesRodNaturalBC F Δ l r n q μ := by
  intro φ rTil nTil qTil μTil
  have hu1ne : u1 ≠ 0 := hu1.ne'
  have hφ : φ / u1 = l := by dsimp [φ]; field_simp [hu1ne]
  have hEIu1 : (EI * u1)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hEI hu1ne)
  have hEIu2 : (EI * u1 ^ 2)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero hEI (pow_ne_zero 2 hu1ne))
  have hlever : leverArm (u1 • Δ) (q l) = u1 • leverArm Δ (q l) := by
    simp [leverArm_def, smul_smul, Finset.smul_sum]
  have hcross : crossProduct (u1 • leverArm Δ (q l)) ((EI * u1 ^ 2)⁻¹ • F) =
      (EI * u1)⁻¹ • crossProduct (leverArm Δ (q l)) F := by
    simp only [map_smul, LinearMap.smul_apply, smul_smul]; congr 1; field_simp [hEI, hu1ne]
  rw [satisfiesRodNaturalBC_def, satisfiesRodNaturalBC_def]
  simp only [rTil, nTil, qTil, μTil, hφ, hlever, hcross, hamiltonianMoment_rescaled,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  refine and_congr ?_ (and_congr ?_ ?_)
  · rw [← smul_sub, smul_eq_zero, or_iff_right hEIu2]
  · refine forall_congr' fun _ ↦ ?_; rw [← mul_sub, mul_eq_zero, or_iff_right hEIu1]
  · have hfac : (EI * u1)⁻¹ * (μ l ⬝ᵥ q l) + 2 * ((EI * u1 ^ 2)⁻¹ * (u1 * (r l ⬝ᵥ n l))) =
        (EI * u1)⁻¹ * ((μ l ⬝ᵥ q l) + 2 * (r l ⬝ᵥ n l)) := by field_simp [hEI, hu1ne]
    rw [hfac, mul_eq_zero, or_iff_right hEIu1]

/-- Dimensionless cantilever ODEs and moment boundary conditions (`Arxiv.tex`, Eqs. 38a–38b,
lines 604–617) for concentrated vertical tip load `F = ![0, -F2, 0]` and `Δ = 0`. -/
theorem dimensionless_cantilever_odes_and_bcs {EI u1 l F2 θ : ℝ}
    (hEI : 0 < EI) (hu1 : 0 < u1) (hl : 0 < l)
    {K uHat : ℝ → Fin 3 → ℝ} {r n : ℝ → Fin 3 → ℝ} {q μ : ℝ → Fin 4 → ℝ}
    (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ)
    (hclamp : SatisfiesRodClampedBC (clampQuat θ) r q)
    (hnat : SatisfiesRodNaturalBC ![0, -F2, 0] 0 l r n q μ) :
    let φ := l * u1
    let Γ := F2 * l ^ 2 / EI
    let KBar : ℝ → Fin 3 → ℝ := fun sBar i ↦ K (sBar / u1) i / EI
    let uBar : ℝ → Fin 3 → ℝ := fun sBar i ↦ uHat (sBar / u1) i / u1
    let qTil : ℝ → Fin 4 → ℝ := fun sBar ↦ q (sBar / u1)
    let μTil : ℝ → Fin 4 → ℝ := fun sBar ↦ (EI * u1)⁻¹ • μ (sBar / u1)
    (∀ sBar ∈ Icc (0 : ℝ) φ, HasDerivWithinAt qTil
      (∑ j : Fin 3,
        (((KBar sBar j)⁻¹ * hamiltonianMoment j (qTil sBar) (μTil sBar) + uBar sBar j) *
          (1 / 2 : ℝ)) • (quatGen j *ᵥ qTil sBar)) (Icc 0 φ) sBar) ∧
    (∀ sBar ∈ Icc (0 : ℝ) φ, HasDerivWithinAt μTil
      ((∑ j : Fin 3,
        (((KBar sBar j)⁻¹ * hamiltonianMoment j (qTil sBar) (μTil sBar) + uBar sBar j) *
          (1 / 2 : ℝ)) • (quatGen j *ᵥ μTil sBar)) -
        (director3JacobianMatrix (qTil sBar))ᵀ *ᵥ ((φ ^ 2)⁻¹ • ![0, -Γ, 0])) (Icc 0 φ) sBar) ∧
    qTil 0 = clampQuat θ ∧
    (∀ i : Fin 3, hamiltonianMoment i (qTil φ) (μTil φ) = 0) ∧
    (∀ sBar : ℝ, ∀ i : Fin 3,
      (EI * u1)⁻¹ * hamiltonianMoment i (q (sBar / u1)) (μ (sBar / u1)) =
        hamiltonianMoment i (qTil sBar) (μTil sBar)) := by
  intro φ Γ KBar uBar qTil μTil
  have heqTil := (isRodHamiltonianEquilibriumOn_rescaled_iff hEI.ne' hu1 K uHat r n q μ).mpr heq
  rw [isRodHamiltonianEquilibriumOn_def] at heqTil
  obtain ⟨_, _, hqt, hμt⟩ := heqTil
  have hFbar : ∀ sBar ∈ Icc (0 : ℝ) φ,
      (EI * u1 ^ 2)⁻¹ • n (sBar / u1) = (φ ^ 2)⁻¹ • ![0, -Γ, 0] := fun sBar hsBar ↦ by
    rw [internalForce_eq_tipLoad_of_equilibrium hl heq hnat
      ⟨div_nonneg hsBar.1 hu1.le, (div_le_iff₀ hu1).mpr hsBar.2⟩]
    ext i; fin_cases i <;> simp [φ, Γ]; field_simp [hEI.ne', hu1.ne', hl.ne']
  have hμt' : ∀ sBar ∈ Icc (0 : ℝ) φ, HasDerivWithinAt μTil
      ((∑ j : Fin 3, (((KBar sBar j)⁻¹ * hamiltonianMoment j (qTil sBar) (μTil sBar) +
        uBar sBar j) * (1 / 2 : ℝ)) • (quatGen j *ᵥ μTil sBar)) -
        (director3JacobianMatrix (qTil sBar))ᵀ *ᵥ ((φ ^ 2)⁻¹ • ![0, -Γ, 0]))
      (Icc 0 φ) sBar := fun sBar hsBar ↦ by
    have ht := hμt sBar hsBar
    dsimp [KBar, uBar, qTil, μTil]; convert ht using 2; rw [hFbar sBar hsBar]
  have hclamp0 : qTil 0 = clampQuat θ := by
    rw [satisfiesRodClampedBC_iff] at hclamp; simp [qTil, hclamp.2]
  have hmomφ : ∀ i : Fin 3, hamiltonianMoment i (qTil φ) (μTil φ) = 0 := fun i ↦ by
    rw [satisfiesRodNaturalBC_def] at hnat
    have hnat_i : μ l ⬝ᵥ (quatGen i *ᵥ q l) = 0 := by
      simpa [leverArm_def, hamiltonianMoment_apply] using hnat.2.1 i
    have hφ : φ / u1 = l := by dsimp [φ]; field_simp [hu1.ne']
    dsimp only [qTil, μTil]
    rw [hφ, hamiltonianMoment_rescaled, hamiltonianMoment_apply, hnat_i, mul_zero, mul_zero]
  exact ⟨hqt, hμt', hclamp0, hmomφ,
    fun sBar i ↦ (hamiltonianMoment_rescaled EI u1 (q (sBar / u1)) (μ (sBar / u1)) i).symm⟩

end DimensionlessRescaling

/-! ### 3. `ℤ₂` Mirror Symmetry About `θ = 0` and Symmetry Breaking -/

section MirrorSymmetry

/-- Reflection across the `e₂–e₃` plane in `ℝ³`: `[x₀, x₁, x₂] ↦ [-x₀, x₁, x₂]`. -/
def mirrorVec3 (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![-v 0, v 1, v 2]
theorem mirrorVec3_def (v : Fin 3 → ℝ) : mirrorVec3 v = ![-v 0, v 1, v 2] := by rfl
@[simp] theorem mirrorVec3_zero (v : Fin 3 → ℝ) : mirrorVec3 v 0 = -v 0 := by rfl
@[simp] theorem mirrorVec3_one (v : Fin 3 → ℝ) : mirrorVec3 v 1 = v 1 := by rfl
@[simp] theorem mirrorVec3_two (v : Fin 3 → ℝ) : mirrorVec3 v 2 = v 2 := by rfl

/-- `mirrorVec3` is an involution. -/
@[simp] theorem mirrorVec3_mirrorVec3 (v : Fin 3 → ℝ) : mirrorVec3 (mirrorVec3 v) = v := by
  ext i; fin_cases i <;> simp

/-- `mirrorVec3` preserves the Euclidean dot product. -/
@[simp] theorem mirrorVec3_dot_mirrorVec3 (v w : Fin 3 → ℝ) :
    mirrorVec3 v ⬝ᵥ mirrorVec3 w = v ⬝ᵥ w := by simp [dotProduct, Fin.sum_univ_three]

/-- `mirrorVec3` reverses cross products:
`(mirrorVec3 a) × (mirrorVec3 b) = -mirrorVec3 (a × b)`. -/
theorem crossProduct_mirrorVec3 (a b : Fin 3 → ℝ) :
    crossProduct (mirrorVec3 a) (mirrorVec3 b) = -mirrorVec3 (crossProduct a b) := by
  ext i; fin_cases i <;> simp [crossProduct] <;> ring

private def mirrorVec3CLM : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) :=
  { toFun := mirrorVec3
    map_add' := fun v w ↦ by
      ext i; fin_cases i
      · simp; ring
      · simp
      · simp
    map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp
    cont := continuous_pi fun i ↦ by
      fin_cases i
      · exact (continuous_apply 0).neg
      · exact continuous_apply 1
      · exact continuous_apply 2 }

/-- Mirror reflection involution on Euler parameters `[q₀, q₁, q₂, q₃] ↦ [q₀, -q₁, -q₂, q₃]`. -/
def mirrorQuat (q : Fin 4 → ℝ) : Fin 4 → ℝ := ![q 0, -q 1, -q 2, q 3]
theorem mirrorQuat_def (q : Fin 4 → ℝ) : mirrorQuat q = ![q 0, -q 1, -q 2, q 3] := by rfl
@[simp] theorem mirrorQuat_zero (q : Fin 4 → ℝ) : mirrorQuat q 0 = q 0 := by rfl
@[simp] theorem mirrorQuat_one (q : Fin 4 → ℝ) : mirrorQuat q 1 = -q 1 := by rfl
@[simp] theorem mirrorQuat_two (q : Fin 4 → ℝ) : mirrorQuat q 2 = -q 2 := by rfl
@[simp] theorem mirrorQuat_three (q : Fin 4 → ℝ) : mirrorQuat q 3 = q 3 := by rfl

/-- `mirrorQuat` is an involution. -/
@[simp] theorem mirrorQuat_mirrorQuat (q : Fin 4 → ℝ) : mirrorQuat (mirrorQuat q) = q := by
  ext i; fin_cases i <;> simp

/-- `mirrorQuat` preserves the Euclidean inner product in `ℝ⁴`. -/
@[simp] theorem mirrorQuat_dot_mirrorQuat (v w : Fin 4 → ℝ) :
    mirrorQuat v ⬝ᵥ mirrorQuat w = v ⬝ᵥ w := by simp [dotProduct, Fin.sum_univ_four]

private def mirrorQuatCLM : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  { toFun := mirrorQuat
    map_add' := fun v w ↦ by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c v ↦ by ext i; fin_cases i <;> simp
    cont := continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_apply 0
      · exact (continuous_apply 1).neg
      · exact (continuous_apply 2).neg
      · exact continuous_apply 3 }

/-- Clamp rotation inversion `θ ↦ -θ` equals `mirrorQuat (clampQuat θ)`. -/
theorem clampQuat_neg_eq_mirrorQuat (θ : ℝ) : clampQuat (-θ) = mirrorQuat (clampQuat θ) := by
  ext i; fin_cases i <;> simp [clampQuat_def, neg_div, Real.sin_neg, Real.cos_neg]

/-- `B₁ (mirrorQuat v) = mirrorQuat (B₁ v)`. -/
theorem quatGen_zero_mulVec_mirrorQuat (v : Fin 4 → ℝ) :
    quatGen 0 *ᵥ mirrorQuat v = mirrorQuat (quatGen 0 *ᵥ v) := by
  ext i; fin_cases i <;> simp [quatGen_zero_def, mulVec, dotProduct, Fin.sum_univ_four]

/-- `B₂ (mirrorQuat v) = -mirrorQuat (B₂ v)`. -/
theorem quatGen_one_mulVec_mirrorQuat (v : Fin 4 → ℝ) :
    quatGen 1 *ᵥ mirrorQuat v = -mirrorQuat (quatGen 1 *ᵥ v) := by
  ext i; fin_cases i <;> simp [quatGen_one_def, mulVec, dotProduct, Fin.sum_univ_four]

/-- `B₃ (mirrorQuat v) = -mirrorQuat (B₃ v)`. -/
theorem quatGen_two_mulVec_mirrorQuat (v : Fin 4 → ℝ) :
    quatGen 2 *ᵥ mirrorQuat v = -mirrorQuat (quatGen 2 *ᵥ v) := by
  ext i; fin_cases i <;> simp [quatGen_two_def, mulVec, dotProduct, Fin.sum_univ_four]

/-- Mirror reflection preserves `m₁`. -/
theorem hamiltonianMoment_zero_mirrorQuat (q μ : Fin 4 → ℝ) :
    hamiltonianMoment 0 (mirrorQuat q) (mirrorQuat μ) = hamiltonianMoment 0 q μ := by
  simp [hamiltonianMoment_apply, quatGen_zero_mulVec_mirrorQuat]

/-- Mirror reflection negates `m₂`. -/
theorem hamiltonianMoment_one_mirrorQuat (q μ : Fin 4 → ℝ) :
    hamiltonianMoment 1 (mirrorQuat q) (mirrorQuat μ) = -hamiltonianMoment 1 q μ := by
  simp [hamiltonianMoment_apply, quatGen_one_mulVec_mirrorQuat]

/-- Mirror reflection negates the twisting moment `m₃`. -/
theorem hamiltonianMoment_two_mirrorQuat (q μ : Fin 4 → ℝ) :
    hamiltonianMoment 2 (mirrorQuat q) (mirrorQuat μ) = -hamiltonianMoment 2 q μ := by
  simp [hamiltonianMoment_apply, quatGen_two_mulVec_mirrorQuat]

/-- Mirror reflection maps `directorPoly 0` to `-mirrorVec3 (directorPoly 0 q)`. -/
theorem directorPoly_zero_mirrorQuat (q : Fin 4 → ℝ) :
    directorPoly 0 (mirrorQuat q) = -mirrorVec3 (directorPoly 0 q) := by
  ext i; fin_cases i <;> simp [directorPoly_zero_def] <;> ring

/-- Mirror reflection maps `directorPoly 1` to `mirrorVec3 (directorPoly 1 q)`. -/
theorem directorPoly_one_mirrorQuat (q : Fin 4 → ℝ) :
    directorPoly 1 (mirrorQuat q) = mirrorVec3 (directorPoly 1 q) := by
  ext i; fin_cases i <;> simp [directorPoly_one_def]; ring

/-- Mirror reflection maps `directorPoly 2` to `mirrorVec3 (directorPoly 2 q)`. -/
theorem directorPoly_two_mirrorQuat (q : Fin 4 → ℝ) :
    directorPoly 2 (mirrorQuat q) = mirrorVec3 (directorPoly 2 q) := by
  ext i; fin_cases i <;> simp [directorPoly_two_def]; ring

/-- Mirror reflection maps `director 0` to `-mirrorVec3 (director 0 q)`. -/
theorem director_zero_mirrorQuat (q : Fin 4 → ℝ) :
    director 0 (mirrorQuat q) = -mirrorVec3 (director 0 q) := by
  ext i; fin_cases i <;>
    simp [director_def, directorPoly_zero_mirrorQuat, mirrorQuat_dot_mirrorQuat]

/-- Mirror reflection maps `director 1` to `mirrorVec3 (director 1 q)`. -/
theorem director_one_mirrorQuat (q : Fin 4 → ℝ) :
    director 1 (mirrorQuat q) = mirrorVec3 (director 1 q) := by
  ext i; fin_cases i <;>
    simp [director_def, directorPoly_one_mirrorQuat, mirrorQuat_dot_mirrorQuat]

/-- Mirror reflection maps `director 2` to `mirrorVec3 (director 2 q)`. -/
theorem director_two_mirrorQuat (q : Fin 4 → ℝ) :
    director 2 (mirrorQuat q) = mirrorVec3 (director 2 q) := by
  ext i; fin_cases i <;>
    simp [director_def, directorPoly_two_mirrorQuat, mirrorQuat_dot_mirrorQuat]

/-- Equivariance of `(∂d₃/∂q)ᵀ` under `mirrorQuat` and `mirrorVec3`. -/
theorem director3JacobianMatrix_transpose_mulVec_mirrorQuat (q : Fin 4 → ℝ) (v : Fin 3 → ℝ) :
    (director3JacobianMatrix (mirrorQuat q))ᵀ *ᵥ mirrorVec3 v =
      mirrorQuat ((director3JacobianMatrix q)ᵀ *ᵥ v) := by
  ext i; fin_cases i <;>
    simp [director3JacobianMatrix_def, mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- Reflecting both `Δ` and `q` reflects the tip lever arm across the `e₂–e₃` plane. -/
theorem leverArm_mirrorVec3_mirrorQuat (Δ : Fin 3 → ℝ) (q : Fin 4 → ℝ) :
    leverArm (mirrorVec3 Δ) (mirrorQuat q) = mirrorVec3 (leverArm Δ q) := by
  ext i; rw [leverArm_def, leverArm_def, Fin.sum_univ_three, Fin.sum_univ_three]
  fin_cases i <;>
    simp [director_zero_mirrorQuat, director_one_mirrorQuat, director_two_mirrorQuat]; ring

/-- When `Δ 0 = 0`, `leverArm Δ (mirrorQuat q) = mirrorVec3 (leverArm Δ q)`. -/
theorem leverArm_mirrorQuat_of_zero {Δ : Fin 3 → ℝ} (hΔ : Δ 0 = 0) (q : Fin 4 → ℝ) :
    leverArm Δ (mirrorQuat q) = mirrorVec3 (leverArm Δ q) := by
  have hm : mirrorVec3 Δ = Δ := by ext i; fin_cases i <;> simp [hΔ]
  rw [← leverArm_mirrorVec3_mirrorQuat, hm]

private lemma mirror_sum_equivariant {K uHat : Fin 3 → ℝ} (hu1 : uHat 1 = 0) (hu2 : uHat 2 = 0)
    (q μ v : Fin 4 → ℝ) :
    (∑ j : Fin 3, (((K j)⁻¹ * hamiltonianMoment j (mirrorQuat q) (mirrorQuat μ) + uHat j) *
      (1 / 2 : ℝ)) • (quatGen j *ᵥ mirrorQuat v)) =
    mirrorQuat (∑ j : Fin 3, (((K j)⁻¹ * hamiltonianMoment j q μ + uHat j) * (1 / 2 : ℝ)) •
      (quatGen j *ᵥ v)) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hamiltonianMoment_zero_mirrorQuat,
    hamiltonianMoment_one_mirrorQuat, hamiltonianMoment_two_mirrorQuat, hu1, hu2,
    quatGen_zero_mulVec_mirrorQuat, quatGen_one_mulVec_mirrorQuat, quatGen_two_mulVec_mirrorQuat]
  ext i; fin_cases i <;> simp <;> ring

/-- `ℤ₂` mirror symmetry of the Hamiltonian equilibrium ODEs when `û₂(s) = û₃(s) = 0`. -/
theorem isRodHamiltonianEquilibriumOn_mirror_iff {K uHat : ℝ → Fin 3 → ℝ} {l : ℝ}
    (hu : ∀ s ∈ Icc (0 : ℝ) l, uHat s 1 = 0 ∧ uHat s 2 = 0)
    (r n : ℝ → Fin 3 → ℝ) (q μ : ℝ → Fin 4 → ℝ) :
    IsRodHamiltonianEquilibriumOn K uHat l
        (fun s ↦ mirrorVec3 (r s)) (fun s ↦ mirrorVec3 (n s))
        (fun s ↦ mirrorQuat (q s)) (fun s ↦ mirrorQuat (μ s)) ↔
      IsRodHamiltonianEquilibriumOn K uHat l r n q μ := by
  rw [isRodHamiltonianEquilibriumOn_def, isRodHamiltonianEquilibriumOn_def]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · refine forall₂_congr fun s _ ↦ ?_
    rw [directorPoly_two_mirrorQuat]
    exact hasDerivWithinAt_linear_equiv_iff mirrorVec3CLM mirrorVec3CLM mirrorVec3_mirrorVec3
  · refine forall₂_congr fun s _ ↦ ?_
    have h0 : (0 : Fin 3 → ℝ) = mirrorVec3CLM 0 := by ext i; fin_cases i <;> simp [mirrorVec3CLM]
    conv_lhs => rw [h0]
    exact hasDerivWithinAt_linear_equiv_iff mirrorVec3CLM mirrorVec3CLM mirrorVec3_mirrorVec3
  · refine forall₂_congr fun s hs ↦ ?_
    rw [mirror_sum_equivariant (hu s hs).1 (hu s hs).2 (q s) (μ s) (q s)]
    exact hasDerivWithinAt_linear_equiv_iff mirrorQuatCLM mirrorQuatCLM mirrorQuat_mirrorQuat
  · refine forall₂_congr fun s hs ↦ ?_
    rw [mirror_sum_equivariant (hu s hs).1 (hu s hs).2 (q s) (μ s) (μ s),
      director3JacobianMatrix_transpose_mulVec_mirrorQuat]
    let rhs_m : Fin 4 → ℝ :=
      ∑ j : Fin 3, (((K s j)⁻¹ * hamiltonianMoment j (q s) (μ s) + uHat s j) * (1 / 2 : ℝ)) •
        (quatGen j *ᵥ μ s)
    have hsub : mirrorQuat rhs_m - mirrorQuat ((director3JacobianMatrix (q s))ᵀ *ᵥ n s) =
        mirrorQuat (rhs_m - (director3JacobianMatrix (q s))ᵀ *ᵥ n s) := by
      ext i; fin_cases i <;> simp <;> ring
    rw [hsub]
    exact hasDerivWithinAt_linear_equiv_iff mirrorQuatCLM mirrorQuatCLM mirrorQuat_mirrorQuat

/-- Mirror symmetry of the clamped boundary condition under `θ ↦ -θ`. -/
theorem satisfiesRodClampedBC_mirror_iff (θ : ℝ) (r : ℝ → Fin 3 → ℝ) (q : ℝ → Fin 4 → ℝ) :
    SatisfiesRodClampedBC (clampQuat (-θ))
        (fun s ↦ mirrorVec3 (r s)) (fun s ↦ mirrorQuat (q s)) ↔
      SatisfiesRodClampedBC (clampQuat θ) r q := by
  have hm0 : mirrorVec3 (0 : Fin 3 → ℝ) = 0 := by ext i; fin_cases i <;> simp
  rw [satisfiesRodClampedBC_iff, satisfiesRodClampedBC_iff, clampQuat_neg_eq_mirrorQuat]
  exact and_congr
    ⟨fun h ↦ by simpa [hm0] using congrArg mirrorVec3 h, fun h ↦ by simp [h, hm0]⟩
    ⟨fun h ↦ by simpa using congrArg mirrorQuat h, fun h ↦ by simp [h]⟩

/-- Mirror symmetry of the natural free-end boundary conditions when `F 0 = 0` and `Δ 0 = 0`. -/
theorem satisfiesRodNaturalBC_mirror_iff {F Δ : Fin 3 → ℝ} (hF : F 0 = 0) (hΔ : Δ 0 = 0) (l : ℝ)
    (r n : ℝ → Fin 3 → ℝ) (q μ : ℝ → Fin 4 → ℝ) :
    SatisfiesRodNaturalBC F Δ l (fun s ↦ mirrorVec3 (r s)) (fun s ↦ mirrorVec3 (n s))
        (fun s ↦ mirrorQuat (q s)) (fun s ↦ mirrorQuat (μ s)) ↔
      SatisfiesRodNaturalBC F Δ l r n q μ := by
  have hmF : mirrorVec3 F = F := by ext i; fin_cases i <;> simp [hF]
  rw [satisfiesRodNaturalBC_def, satisfiesRodNaturalBC_def]
  simp only [mirrorQuat_dot_mirrorQuat, mirrorVec3_dot_mirrorVec3]
  refine and_congr ?_ (and_congr (forall_congr' fun i ↦ ?_) Iff.rfl)
  · constructor
    · intro h; exact sub_eq_zero.mpr (by simpa [hmF] using congrArg mirrorVec3 (sub_eq_zero.mp h))
    · intro h; rw [sub_eq_zero.mp h, hmF, sub_self]
  · rw [leverArm_mirrorQuat_of_zero hΔ]
    conv_lhs => rw [← hmF, crossProduct_mirrorVec3]
    fin_cases i
    · change hamiltonianMoment 0 (mirrorQuat (q l)) (mirrorQuat (μ l)) -
          -mirrorVec3 (crossProduct (leverArm Δ (q l)) F) ⬝ᵥ
            director 0 (mirrorQuat (q l)) = 0 ↔
        hamiltonianMoment 0 (q l) (μ l) -
          crossProduct (leverArm Δ (q l)) F ⬝ᵥ director 0 (q l) = 0
      rw [hamiltonianMoment_zero_mirrorQuat, director_zero_mirrorQuat, neg_dotProduct_neg,
        mirrorVec3_dot_mirrorVec3]
    · change hamiltonianMoment 1 (mirrorQuat (q l)) (mirrorQuat (μ l)) -
          -mirrorVec3 (crossProduct (leverArm Δ (q l)) F) ⬝ᵥ
            director 1 (mirrorQuat (q l)) = 0 ↔
        hamiltonianMoment 1 (q l) (μ l) -
          crossProduct (leverArm Δ (q l)) F ⬝ᵥ director 1 (q l) = 0
      rw [hamiltonianMoment_one_mirrorQuat, director_one_mirrorQuat, neg_dotProduct,
        mirrorVec3_dot_mirrorVec3, ← neg_add', ← sub_eq_add_neg, neg_eq_zero]
    · change hamiltonianMoment 2 (mirrorQuat (q l)) (mirrorQuat (μ l)) -
          -mirrorVec3 (crossProduct (leverArm Δ (q l)) F) ⬝ᵥ
            director 2 (mirrorQuat (q l)) = 0 ↔
        hamiltonianMoment 2 (q l) (μ l) -
          crossProduct (leverArm Δ (q l)) F ⬝ᵥ director 2 (q l) = 0
      rw [hamiltonianMoment_two_mirrorQuat, director_two_mirrorQuat, neg_dotProduct,
        mirrorVec3_dot_mirrorVec3, ← neg_add', ← sub_eq_add_neg, neg_eq_zero]

/-- Full `ℤ₂` mirror symmetry of the planar-curvature cantilever BVP (`û = ![u1, 0, 0]`,
`F = ![0, -F2, 0]`, `Δ = ![0, Δ2, Δ3]`) under `θ ↦ -θ`, negating `m₃(0)`. -/
theorem cantilever_mirror_symmetry_iff (K : ℝ → Fin 3 → ℝ) (u1 F2 Δ2 Δ3 l θ : ℝ)
    (r n : ℝ → Fin 3 → ℝ) (q μ : ℝ → Fin 4 → ℝ) :
    let uHat : ℝ → Fin 3 → ℝ := fun _ ↦ ![u1, 0, 0]
    let F : Fin 3 → ℝ := ![0, -F2, 0]
    let Δ : Fin 3 → ℝ := ![0, Δ2, Δ3]
    (IsRodHamiltonianEquilibriumOn K uHat l
        (fun s ↦ mirrorVec3 (r s)) (fun s ↦ mirrorVec3 (n s))
        (fun s ↦ mirrorQuat (q s)) (fun s ↦ mirrorQuat (μ s)) ∧
      SatisfiesRodClampedBC (clampQuat (-θ))
        (fun s ↦ mirrorVec3 (r s)) (fun s ↦ mirrorQuat (q s)) ∧
      SatisfiesRodNaturalBC F Δ l
        (fun s ↦ mirrorVec3 (r s)) (fun s ↦ mirrorVec3 (n s))
        (fun s ↦ mirrorQuat (q s)) (fun s ↦ mirrorQuat (μ s))) ↔
    (IsRodHamiltonianEquilibriumOn K uHat l r n q μ ∧
      SatisfiesRodClampedBC (clampQuat θ) r q ∧
      SatisfiesRodNaturalBC F Δ l r n q μ) ∧
      hamiltonianMoment 2 (mirrorQuat (q 0)) (mirrorQuat (μ 0)) =
        -hamiltonianMoment 2 (q 0) (μ 0) := by
  intro uHat F Δ
  rw [isRodHamiltonianEquilibriumOn_mirror_iff (fun _ _ ↦ ⟨rfl, rfl⟩),
    satisfiesRodClampedBC_mirror_iff, satisfiesRodNaturalBC_mirror_iff rfl rfl]
  simp only [hamiltonianMoment_two_mirrorQuat]
  tauto

/-- Symmetry-breaking obstruction for `û`: if both `(r, n, q, μ)` and its mirror reflection
solve the Hamiltonian equilibrium ODEs on `[0, l]` (`0 < l`) at `s ∈ [0, l]` with `q s ≠ 0`,
then `uHat s 1 = 0 ∧ uHat s 2 = 0`. -/
theorem torsion_breaks_mirror_symmetry {l s : ℝ} (hl : 0 < l) (hs : s ∈ Icc (0 : ℝ) l)
    {K uHat : ℝ → Fin 3 → ℝ} {r n : ℝ → Fin 3 → ℝ} {q μ : ℝ → Fin 4 → ℝ} (hq_ne : q s ≠ 0)
    (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ)
    (hmir : IsRodHamiltonianEquilibriumOn K uHat l
      (fun τ ↦ mirrorVec3 (r τ)) (fun τ ↦ mirrorVec3 (n τ))
      (fun τ ↦ mirrorQuat (q τ)) (fun τ ↦ mirrorQuat (μ τ))) :
    uHat s 1 = 0 ∧ uHat s 2 = 0 := by
  rw [isRodHamiltonianEquilibriumOn_def] at heq hmir
  have hq1 := (hasDerivWithinAt_linear_equiv_iff mirrorQuatCLM mirrorQuatCLM
    mirrorQuat_mirrorQuat).mpr (heq.2.2.1 s hs)
  have hud := uniqueDiffOn_Icc hl s hs
  have hmir_eq := congrArg mirrorQuat
    (((hmir.2.2.1 s hs).derivWithin hud).symm.trans (hq1.derivWithin hud))
  change mirrorQuat _ = mirrorQuat (mirrorQuat _) at hmir_eq
  rw [mirrorQuat_mirrorQuat, Fin.sum_univ_three, Fin.sum_univ_three,
    hamiltonianMoment_zero_mirrorQuat, hamiltonianMoment_one_mirrorQuat,
    hamiltonianMoment_two_mirrorQuat, quatGen_zero_mulVec_mirrorQuat,
    quatGen_one_mulVec_mirrorQuat, quatGen_two_mulVec_mirrorQuat] at hmir_eq
  have hdiff : uHat s 1 • (quatGen 1 *ᵥ q s) + uHat s 2 • (quatGen 2 *ᵥ q s) = 0 := by
    ext i; have hi := congrFun hmir_eq i; fin_cases i <;> simp at hi ⊢ <;> linarith
  have hdot_pos : 0 < q s ⬝ᵥ q s := dot_self_pos hq_ne
  have hd1 := congrArg (quatGen 1 *ᵥ q s ⬝ᵥ ·) hdiff
  have hd2 := congrArg (quatGen 2 *ᵥ q s ⬝ᵥ ·) hdiff
  simp only [dotProduct_zero, dotProduct_add, dotProduct_smul, quatGen_mulVec_dot_quatGen_mulVec,
    ↓reduceIte, Fin.reduceEq, smul_eq_mul, mul_zero, add_zero, zero_add] at hd1 hd2
  exact ⟨(mul_eq_zero.mp hd1).resolve_right hdot_pos.ne',
    (mul_eq_zero.mp hd2).resolve_right hdot_pos.ne'⟩

/-- Nonzero intrinsic torsion `uHat s 2 ≠ 0` (`û₃ ≠ 0`) breaks mirror symmetry of the
equilibrium ODEs. -/
theorem not_mirror_equilibrium_of_torsion_ne_zero {l s : ℝ} (hl : 0 < l) (hs : s ∈ Icc (0 : ℝ) l)
    {K uHat : ℝ → Fin 3 → ℝ} (hu3 : uHat s 2 ≠ 0) {r n : ℝ → Fin 3 → ℝ} {q μ : ℝ → Fin 4 → ℝ}
    (hq0 : q 0 ⬝ᵥ q 0 = 1) (heq : IsRodHamiltonianEquilibriumOn K uHat l r n q μ) :
    ¬ IsRodHamiltonianEquilibriumOn K uHat l
      (fun τ ↦ mirrorVec3 (r τ)) (fun τ ↦ mirrorVec3 (n τ))
      (fun τ ↦ mirrorQuat (q τ)) (fun τ ↦ mirrorQuat (μ τ)) := fun hmir ↦
  hu3 (torsion_breaks_mirror_symmetry hl hs (fun h0 ↦ by
    have hunit := (quat_norm_sq_eq_of_isRodHamiltonianEquilibriumOn hl heq hs).trans hq0
    simp [h0] at hunit) heq hmir).2

/-- Symmetry-breaking obstruction for `Δ₁ = Δ 0`: if `F 0 = 0` and both `(r, n, q, μ)` and its
mirror reflection satisfy `SatisfiesRodNaturalBC F Δ l`, then `Δ 0 * (F · d₂(q(l))) = 0` and
`Δ 0 * (F · d₃(q(l))) = 0`. -/
theorem leverArm_zero_breaks_mirror_naturalBC {F Δ : Fin 3 → ℝ} (hF : F 0 = 0) {l : ℝ}
    {r n : ℝ → Fin 3 → ℝ} {q μ : ℝ → Fin 4 → ℝ} (hq_ne : q l ≠ 0)
    (hnat : SatisfiesRodNaturalBC F Δ l r n q μ)
    (hmir : SatisfiesRodNaturalBC F Δ l
      (fun τ ↦ mirrorVec3 (r τ)) (fun τ ↦ mirrorVec3 (n τ))
      (fun τ ↦ mirrorQuat (q τ)) (fun τ ↦ mirrorQuat (μ τ))) :
    Δ 0 * (F ⬝ᵥ director 1 (q l)) = 0 ∧ Δ 0 * (F ⬝ᵥ director 2 (q l)) = 0 := by
  have hmF : mirrorVec3 F = F := by ext i; fin_cases i <;> simp [hF]
  have hlev : leverArm Δ (mirrorQuat (q l)) =
      mirrorVec3 (leverArm Δ (q l)) - (2 * Δ 0) • mirrorVec3 (director 0 (q l)) := by
    rw [leverArm_def, leverArm_def, Fin.sum_univ_three, Fin.sum_univ_three,
      director_zero_mirrorQuat, director_one_mirrorQuat, director_two_mirrorQuat]
    ext i; fin_cases i <;> simp <;> ring
  have hcross : crossProduct (leverArm Δ (mirrorQuat (q l))) F =
      -mirrorVec3 (crossProduct (leverArm Δ (q l)) F) +
        (2 * Δ 0) • mirrorVec3 (crossProduct (director 0 (q l)) F) := by
    rw [hlev, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply]
    conv_lhs => rw [← hmF, crossProduct_mirrorVec3, crossProduct_mirrorVec3]
    simp [smul_neg, sub_neg_eq_add]
  have hcyc1 :
      crossProduct (director 0 (q l)) F ⬝ᵥ director 1 (q l) = -(F ⬝ᵥ director 2 (q l)) := by
    rw [← director_zero_cross_one hq_ne]; simp [crossProduct, dotProduct, Fin.sum_univ_three]; ring
  have hcyc2 : crossProduct (director 0 (q l)) F ⬝ᵥ director 2 (q l) = F ⬝ᵥ director 1 (q l) := by
    rw [← director_two_cross_zero hq_ne]; simp [crossProduct, dotProduct, Fin.sum_univ_three]; ring
  rw [satisfiesRodNaturalBC_def] at hnat hmir
  have h1 := hnat.2.1 1; have h1m := hmir.2.1 1
  have h2 := hnat.2.1 2; have h2m := hmir.2.1 2
  rw [hcross, director_one_mirrorQuat, add_dotProduct, neg_dotProduct, smul_dotProduct,
    mirrorVec3_dot_mirrorVec3, mirrorVec3_dot_mirrorVec3, hamiltonianMoment_one_mirrorQuat,
    hcyc1, smul_eq_mul] at h1m
  rw [hcross, director_two_mirrorQuat, add_dotProduct, neg_dotProduct, smul_dotProduct,
    mirrorVec3_dot_mirrorVec3, mirrorVec3_dot_mirrorVec3, hamiltonianMoment_two_mirrorQuat,
    hcyc2, smul_eq_mul] at h2m
  exact ⟨by linarith, by linarith⟩

/-- If `F 0 = 0`, `Δ 0 ≠ 0`, and `F` has nonzero projection onto `d₂(q(l))` or `d₃(q(l))`, then
mirror reflection fails `SatisfiesRodNaturalBC`. -/
theorem not_mirror_naturalBC_of_leverArm_zero_ne_zero {F Δ : Fin 3 → ℝ} (hF : F 0 = 0)
    (hΔ : Δ 0 ≠ 0) {l : ℝ} {r n : ℝ → Fin 3 → ℝ} {q μ : ℝ → Fin 4 → ℝ} (hq_ne : q l ≠ 0)
    (hproj : F ⬝ᵥ director 1 (q l) ≠ 0 ∨ F ⬝ᵥ director 2 (q l) ≠ 0)
    (hnat : SatisfiesRodNaturalBC F Δ l r n q μ) :
    ¬ SatisfiesRodNaturalBC F Δ l
      (fun τ ↦ mirrorVec3 (r τ)) (fun τ ↦ mirrorVec3 (n τ))
      (fun τ ↦ mirrorQuat (q τ)) (fun τ ↦ mirrorQuat (μ τ)) := fun hmir ↦ by
  obtain ⟨h1, h2⟩ := leverArm_zero_breaks_mirror_naturalBC hF hq_ne hnat hmir
  rcases hproj with hp | hp
  · exact hp ((mul_eq_zero.mp h1).resolve_left hΔ)
  · exact hp ((mul_eq_zero.mp h2).resolve_left hΔ)

/-- For `F = ![0, -F2, 0]` (`F2 ≠ 0`) and planar tip orientation (`q l 1 = 0 ∧ q l 2 = 0`), any
nonzero `Δ 0 ≠ 0` breaks mirror invariance of `SatisfiesRodNaturalBC`. -/
theorem not_mirror_naturalBC_of_planar_tip_and_leverArm_zero_ne_zero {F2 : ℝ} (hF2 : F2 ≠ 0)
    {Δ : Fin 3 → ℝ} (hΔ : Δ 0 ≠ 0) {l : ℝ} {r n : ℝ → Fin 3 → ℝ} {q μ : ℝ → Fin 4 → ℝ}
    (hq_ne : q l ≠ 0) (hq1 : q l 1 = 0) (hq2 : q l 2 = 0)
    (hnat : SatisfiesRodNaturalBC ![0, -F2, 0] Δ l r n q μ) :
    ¬ SatisfiesRodNaturalBC ![0, -F2, 0] Δ l
      (fun τ ↦ mirrorVec3 (r τ)) (fun τ ↦ mirrorVec3 (n τ))
      (fun τ ↦ mirrorQuat (q τ)) (fun τ ↦ mirrorQuat (μ τ)) := by
  have hd0 : ![0, -F2, 0] ⬝ᵥ director 0 (q l) = 0 := by
    simp [director_def, directorPoly_zero_def, hq1, hq2, dotProduct, Fin.sum_univ_three]
  have hmem := (Matrix.mem_specialOrthogonalGroup_iff.mp
    (directorFrameMatrix_mem_specialOrthogonalGroup hq_ne)).1
  rw [Matrix.mem_orthogonalGroup_iff] at hmem
  have hmul : ((directorFrameMatrix (q l))ᵀ *ᵥ ![0, -F2, 0]) ⬝ᵥ
      ((directorFrameMatrix (q l))ᵀ *ᵥ ![0, -F2, 0]) =
      (![0, -F2, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, -F2, 0] := by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, mulVec_mulVec, hmem, one_mulVec]
  have hlhs : ((directorFrameMatrix (q l))ᵀ *ᵥ ![0, -F2, 0]) ⬝ᵥ
      ((directorFrameMatrix (q l))ᵀ *ᵥ ![0, -F2, 0]) =
      (![0, -F2, 0] ⬝ᵥ director 0 (q l)) ^ 2 + (![0, -F2, 0] ⬝ᵥ director 1 (q l)) ^ 2 +
        (![0, -F2, 0] ⬝ᵥ director 2 (q l)) ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_three, sq, mul_comm]
  have hrhs : (![0, -F2, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, -F2, 0] = F2 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three, sq]
  have hsum : (![0, -F2, 0] ⬝ᵥ director 1 (q l)) ^ 2 +
      (![0, -F2, 0] ⬝ᵥ director 2 (q l)) ^ 2 = F2 ^ 2 := by
    rw [hd0, zero_pow two_ne_zero, zero_add] at hlhs
    linarith [hmul, hlhs, hrhs]
  have hproj : ![0, -F2, 0] ⬝ᵥ director 1 (q l) ≠ 0 ∨
      ![0, -F2, 0] ⬝ᵥ director 2 (q l) ≠ 0 := by
    by_contra hnone; push Not at hnone
    rw [hnone.1, hnone.2] at hsum; exact hF2 (sq_eq_zero_iff.mp (by linarith))
  exact not_mirror_naturalBC_of_leverArm_zero_ne_zero rfl hΔ hq_ne hproj hnat

end MirrorSymmetry

/-! ### 4. `SO(2)` Rotational Gauge Invariance for Isotropic Rods -/

section RotationalGauge

/-- Orthogonal `4 × 4` quaternion gauge rotation `exp((α/2) B₃) = cos(α/2) I₄ + sin(α/2) B₃`
rotating the body frame `(d₁, d₂)` by angle `α` about `d₃`. -/
def quatGaugeRot (α : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Real.cos (α / 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + Real.sin (α / 2) • quatGen 2

theorem quatGaugeRot_def (α : ℝ) :
    quatGaugeRot α =
      Real.cos (α / 2) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + Real.sin (α / 2) • quatGen 2 := by rfl

@[simp] theorem quatGaugeRot_zero : quatGaugeRot 0 = 1 := by simp [quatGaugeRot_def]

theorem quatGaugeRot_transpose (α : ℝ) : (quatGaugeRot α)ᵀ = quatGaugeRot (-α) := by
  rw [quatGaugeRot_def, quatGaugeRot_def, transpose_add, transpose_smul, transpose_smul,
    transpose_one, quatGen_transpose, neg_div, Real.cos_neg, Real.sin_neg, smul_neg, neg_smul]

theorem quatGaugeRot_mul (α β : ℝ) : quatGaugeRot α * quatGaugeRot β = quatGaugeRot (α + β) := by
  have hdiv : (α + β) / 2 = α / 2 + β / 2 := by ring
  rw [quatGaugeRot_def, quatGaugeRot_def, quatGaugeRot_def, hdiv, Real.cos_add, Real.sin_add]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, quatGen_sq,
    smul_neg]
  module

/-- For every `α : ℝ`, `quatGaugeRot α` lies in the orthogonal group `O(4)`. -/
theorem quatGaugeRot_mem_orthogonalGroup (α : ℝ) :
    quatGaugeRot α ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, quatGaugeRot_transpose, quatGaugeRot_mul, add_neg_cancel,
    quatGaugeRot_zero]

/-- `quatGaugeRot α` preserves the Euclidean inner product on `ℝ⁴`. -/
@[simp] theorem quatGaugeRot_mulVec_dot (α : ℝ) (v w : Fin 4 → ℝ) :
    (quatGaugeRot α *ᵥ v) ⬝ᵥ (quatGaugeRot α *ᵥ w) = v ⬝ᵥ w := by
  have hmem : (quatGaugeRot α)ᵀ * quatGaugeRot α = 1 := by
    rw [quatGaugeRot_transpose, quatGaugeRot_mul, neg_add_cancel, quatGaugeRot_zero]
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hmem, one_mulVec]

private lemma quatGaugeRot_mulVec_coord (α : ℝ) (q : Fin 4 → ℝ) :
    quatGaugeRot α *ᵥ q =
      ![Real.cos (α / 2) * q 0 + Real.sin (α / 2) * q 1,
        Real.cos (α / 2) * q 1 - Real.sin (α / 2) * q 0,
        Real.cos (α / 2) * q 2 + Real.sin (α / 2) * q 3,
        Real.cos (α / 2) * q 3 - Real.sin (α / 2) * q 2] := by
  ext i; fin_cases i <;>
    simp [quatGaugeRot_def, quatGen_two_def, mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Acting by `quatGaugeRot α` shifts the clamp angle by `α`. -/
theorem quatGaugeRot_mulVec_clampQuat (α θ : ℝ) :
    quatGaugeRot α *ᵥ clampQuat θ = clampQuat (θ + α) := by
  have hdiv : (θ + α) / 2 = θ / 2 + α / 2 := by ring
  ext i; fin_cases i <;>
    simp [quatGaugeRot_mulVec_coord, clampQuat_def, hdiv, Real.sin_add, Real.cos_add] <;> ring

/-- `quatGaugeRot α` leaves `directorPoly 2` invariant. -/
@[simp] theorem directorPoly_two_quatGaugeRot (α : ℝ) (q : Fin 4 → ℝ) :
    directorPoly 2 (quatGaugeRot α *ᵥ q) = directorPoly 2 q := by
  have hcs : Real.cos (α / 2) ^ 2 + Real.sin (α / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (α / 2)
  ext i; fin_cases i <;> simp [directorPoly_two_def, quatGaugeRot_mulVec_coord]
  · linear_combination (q 0 * q 2 + q 1 * q 3) * hcs
  · linear_combination (q 1 * q 2 - q 0 * q 3) * hcs
  · linear_combination (-q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) * hcs

/-- `quatGaugeRot α` leaves the centerline tangent director `director 2` invariant. -/
@[simp] theorem director_two_quatGaugeRot (α : ℝ) (q : Fin 4 → ℝ) :
    director 2 (quatGaugeRot α *ᵥ q) = director 2 q := by simp [director_def]

theorem quatGen_zero_mul_quatGaugeRot (α : ℝ) :
    quatGen 0 * quatGaugeRot α =
      quatGaugeRot α * (Real.cos α • quatGen 0 + Real.sin α • quatGen 1) := by
  have h2 : 2 * (α / 2) = α := by ring
  have hcs := Real.cos_sq_add_sin_sq (α / 2)
  have hcos : Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by
    conv_lhs => rw [← h2, Real.cos_two_mul]
    linarith [hcs]
  have hsin : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    conv_lhs => rw [← h2, Real.sin_two_mul]
  rw [quatGaugeRot_def]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    quatGen_zero_mul_two, quatGen_two_mul_zero, quatGen_two_mul_one, hcos, hsin]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  linear_combination -(Real.cos (α / 2) * quatGen 0 i j + Real.sin (α / 2) * quatGen 1 i j) * hcs

theorem quatGen_one_mul_quatGaugeRot (α : ℝ) :
    quatGen 1 * quatGaugeRot α =
      quatGaugeRot α * (-Real.sin α • quatGen 0 + Real.cos α • quatGen 1) := by
  have h2 : 2 * (α / 2) = α := by ring
  have hcs := Real.cos_sq_add_sin_sq (α / 2)
  have hcos : Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by
    conv_lhs => rw [← h2, Real.cos_two_mul]
    linarith [hcs]
  have hsin : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    conv_lhs => rw [← h2, Real.sin_two_mul]
  rw [quatGaugeRot_def]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    quatGen_one_mul_two, quatGen_two_mul_zero, quatGen_two_mul_one, neg_smul, smul_neg,
    mul_neg, hcos, hsin]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
  linear_combination -(-Real.sin (α / 2) * quatGen 0 i j + Real.cos (α / 2) * quatGen 1 i j) * hcs

theorem quatGen_two_mul_quatGaugeRot (α : ℝ) :
    quatGen 2 * quatGaugeRot α = quatGaugeRot α * quatGen 2 := by
  simp [quatGaugeRot_def, mul_add, add_mul]

/-- Rotating `(q, μ)` by `quatGaugeRot α` rotates the bending moment pair `(m₁, m₂)` by `α`. -/
theorem hamiltonianMoment_zero_quatGaugeRot (α : ℝ) (q μ : Fin 4 → ℝ) :
    hamiltonianMoment 0 (quatGaugeRot α *ᵥ q) (quatGaugeRot α *ᵥ μ) =
      Real.cos α * hamiltonianMoment 0 q μ + Real.sin α * hamiltonianMoment 1 q μ := by
  rw [hamiltonianMoment_apply, mulVec_mulVec, quatGen_zero_mul_quatGaugeRot, ← mulVec_mulVec,
    quatGaugeRot_mulVec_dot, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, hamiltonianMoment_apply, hamiltonianMoment_apply]
  ring

/-- Rotating `(q, μ)` by `quatGaugeRot α` rotates the second bending moment `m₂`. -/
theorem hamiltonianMoment_one_quatGaugeRot (α : ℝ) (q μ : Fin 4 → ℝ) :
    hamiltonianMoment 1 (quatGaugeRot α *ᵥ q) (quatGaugeRot α *ᵥ μ) =
      -Real.sin α * hamiltonianMoment 0 q μ + Real.cos α * hamiltonianMoment 1 q μ := by
  rw [hamiltonianMoment_apply, mulVec_mulVec, quatGen_one_mul_quatGaugeRot, ← mulVec_mulVec,
    quatGaugeRot_mulVec_dot, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, hamiltonianMoment_apply, hamiltonianMoment_apply]
  ring

/-- Rotating `(q, μ)` by `quatGaugeRot α` leaves the twisting moment `m₃` invariant. -/
theorem hamiltonianMoment_two_quatGaugeRot (α : ℝ) (q μ : Fin 4 → ℝ) :
    hamiltonianMoment 2 (quatGaugeRot α *ᵥ q) (quatGaugeRot α *ᵥ μ) =
      hamiltonianMoment 2 q μ := by
  rw [hamiltonianMoment_apply, mulVec_mulVec, quatGen_two_mul_quatGaugeRot, ← mulVec_mulVec,
    quatGaugeRot_mulVec_dot, hamiltonianMoment_apply]

/-- Equivariance of `(∂d₃/∂q)ᵀ` under `quatGaugeRot α`. -/
theorem director3JacobianMatrix_transpose_mulVec_quatGaugeRot (α : ℝ) (q : Fin 4 → ℝ)
    (v : Fin 3 → ℝ) :
    (director3JacobianMatrix (quatGaugeRot α *ᵥ q))ᵀ *ᵥ v =
      quatGaugeRot α *ᵥ ((director3JacobianMatrix q)ᵀ *ᵥ v) := by
  have hcomp : HasFDerivAt (fun x : Fin 4 → ℝ ↦ directorPoly 2 (quatGaugeRot α *ᵥ x))
      ((Matrix.toLin' (director3JacobianMatrix (quatGaugeRot α *ᵥ q))).toContinuousLinearMap.comp
        (Matrix.toLin' (quatGaugeRot α)).toContinuousLinearMap) q :=
    (hasFDerivAt_directorPoly_two (quatGaugeRot α *ᵥ q)).comp q
      (Matrix.toLin' (quatGaugeRot α)).toContinuousLinearMap.hasFDerivAt
  have hfun : (fun x : Fin 4 → ℝ ↦ directorPoly 2 (quatGaugeRot α *ᵥ x)) = directorPoly 2 := by
    ext x i; exact congrFun (directorPoly_two_quatGaugeRot α x) i
  rw [hfun] at hcomp
  have hmul : ∀ dq : Fin 4 → ℝ,
      director3JacobianMatrix (quatGaugeRot α *ᵥ q) *ᵥ (quatGaugeRot α *ᵥ dq) =
        director3JacobianMatrix q *ᵥ dq := fun dq ↦ by
    simpa [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply] using
      congrArg (· dq) (hcomp.unique (hasFDerivAt_directorPoly_two q))
  have htrans : (quatGaugeRot α)ᵀ *ᵥ ((director3JacobianMatrix (quatGaugeRot α *ᵥ q))ᵀ *ᵥ v) =
      (director3JacobianMatrix q)ᵀ *ᵥ v := by
    ext i
    calc ((quatGaugeRot α)ᵀ *ᵥ ((director3JacobianMatrix (quatGaugeRot α *ᵥ q))ᵀ *ᵥ v)) i
        = Pi.single i (1 : ℝ) ⬝ᵥ
            ((quatGaugeRot α)ᵀ *ᵥ ((director3JacobianMatrix (quatGaugeRot α *ᵥ q))ᵀ *ᵥ v)) := by
          simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      _ = (quatGaugeRot α *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ
            ((director3JacobianMatrix (quatGaugeRot α *ᵥ q))ᵀ *ᵥ v) := by
          rw [dotProduct_mulVec, vecMul_transpose]
      _ = (director3JacobianMatrix (quatGaugeRot α *ᵥ q) *ᵥ
            (quatGaugeRot α *ᵥ Pi.single i (1 : ℝ))) ⬝ᵥ v := by
          rw [dotProduct_mulVec, vecMul_transpose]
      _ = (director3JacobianMatrix q *ᵥ Pi.single i (1 : ℝ)) ⬝ᵥ v := by
          rw [hmul (Pi.single i 1)]
      _ = ((director3JacobianMatrix q)ᵀ *ᵥ v) i := by
          rw [← vecMul_transpose, ← dotProduct_mulVec]
          simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have horth : quatGaugeRot α * (quatGaugeRot α)ᵀ = 1 := by
    rw [quatGaugeRot_transpose, quatGaugeRot_mul, add_neg_cancel, quatGaugeRot_zero]
  have hres := congrArg (quatGaugeRot α *ᵥ ·) htrans
  rwa [mulVec_mulVec, horth, one_mulVec] at hres

private lemma gauge_sum_equivariant {K uHat : Fin 3 → ℝ} (hK : K 0 = K 1)
    (hu0 : uHat 0 = 0) (hu1 : uHat 1 = 0) (α : ℝ) (q μ v : Fin 4 → ℝ) :
    (∑ j : Fin 3,
      (((K j)⁻¹ * hamiltonianMoment j (quatGaugeRot α *ᵥ q) (quatGaugeRot α *ᵥ μ) + uHat j) *
        (1 / 2 : ℝ)) • (quatGen j *ᵥ (quatGaugeRot α *ᵥ v))) =
    quatGaugeRot α *ᵥ (∑ j : Fin 3,
      (((K j)⁻¹ * hamiltonianMoment j q μ + uHat j) * (1 / 2 : ℝ)) • (quatGen j *ᵥ v)) := by
  have hcs := Real.cos_sq_add_sin_sq α
  let w0 := quatGaugeRot α *ᵥ (quatGen 0 *ᵥ v)
  let w1 := quatGaugeRot α *ᵥ (quatGen 1 *ᵥ v)
  let w2 := quatGaugeRot α *ᵥ (quatGen 2 *ᵥ v)
  have hb0 : quatGen 0 *ᵥ (quatGaugeRot α *ᵥ v) = Real.cos α • w0 + Real.sin α • w1 := by
    rw [mulVec_mulVec, quatGen_zero_mul_quatGaugeRot, ← mulVec_mulVec, add_mulVec, smul_mulVec,
      smul_mulVec, mulVec_add, mulVec_smul, mulVec_smul]
  have hb1 : quatGen 1 *ᵥ (quatGaugeRot α *ᵥ v) = (-Real.sin α) • w0 + Real.cos α • w1 := by
    rw [mulVec_mulVec, quatGen_one_mul_quatGaugeRot, ← mulVec_mulVec, add_mulVec, smul_mulVec,
      smul_mulVec, mulVec_add, mulVec_smul, mulVec_smul]
  have hb2 : quatGen 2 *ᵥ (quatGaugeRot α *ᵥ v) = w2 := by
    rw [mulVec_mulVec, quatGen_two_mul_quatGaugeRot, ← mulVec_mulVec]
  rw [Fin.sum_univ_three, Fin.sum_univ_three, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul,
    mulVec_smul, hb0, hb1, hb2, hamiltonianMoment_zero_quatGaugeRot,
    hamiltonianMoment_one_quatGaugeRot, hamiltonianMoment_two_quatGaugeRot, hu0, hu1, hK]
  simp only [add_zero]
  set a := (K 1)⁻¹ * hamiltonianMoment 0 q μ * (1 / 2 : ℝ)
  set b := (K 1)⁻¹ * hamiltonianMoment 1 q μ * (1 / 2 : ℝ)
  set c := ((K 2)⁻¹ * hamiltonianMoment 2 q μ + uHat 2) * (1 / 2 : ℝ)
  have hLHS : ((K 1)⁻¹ * (Real.cos α * hamiltonianMoment 0 q μ +
      Real.sin α * hamiltonianMoment 1 q μ) * (1 / 2 : ℝ)) = Real.cos α * a + Real.sin α * b := by
    dsimp [a, b]; ring
  have hRHS : ((K 1)⁻¹ * (-Real.sin α * hamiltonianMoment 0 q μ +
      Real.cos α * hamiltonianMoment 1 q μ) * (1 / 2 : ℝ)) = -Real.sin α * a + Real.cos α * b := by
    dsimp [a, b]; ring
  rw [hLHS, hRHS]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (w0 i * a + w1 i * b) * hcs

/-- `SO(2)` gauge invariance of the Kirchhoff Hamiltonian equilibrium ODEs for transversely
isotropic rods (`K₁ = K₂`) with vanishing bending intrinsic curvature (`û₁ = û₂ = 0`). -/
theorem isRodHamiltonianEquilibriumOn_quatGaugeRot_iff {K uHat : ℝ → Fin 3 → ℝ} {l : ℝ}
    (hK : ∀ s ∈ Icc (0 : ℝ) l, K s 0 = K s 1)
    (hu : ∀ s ∈ Icc (0 : ℝ) l, uHat s 0 = 0 ∧ uHat s 1 = 0)
    (α : ℝ) (r n : ℝ → Fin 3 → ℝ) (q μ : ℝ → Fin 4 → ℝ) :
    IsRodHamiltonianEquilibriumOn K uHat l r n
        (fun s ↦ quatGaugeRot α *ᵥ q s) (fun s ↦ quatGaugeRot α *ᵥ μ s) ↔
      IsRodHamiltonianEquilibriumOn K uHat l r n q μ := by
  let L : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := (Matrix.toLin' (quatGaugeRot α)).toContinuousLinearMap
  let R : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) := (Matrix.toLin' (quatGaugeRot (-α))).toContinuousLinearMap
  have hRL : ∀ v : Fin 4 → ℝ, R (L v) = v := fun v ↦ by
    change quatGaugeRot (-α) *ᵥ (quatGaugeRot α *ᵥ v) = v
    rw [mulVec_mulVec, quatGaugeRot_mul, neg_add_cancel, quatGaugeRot_zero, one_mulVec]
  rw [isRodHamiltonianEquilibriumOn_def, isRodHamiltonianEquilibriumOn_def]
  simp only [directorPoly_two_quatGaugeRot]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
  · refine forall₂_congr fun s hs ↦ ?_
    rw [gauge_sum_equivariant (hK s hs) (hu s hs).1 (hu s hs).2 α (q s) (μ s) (q s)]
    exact hasDerivWithinAt_linear_equiv_iff L R hRL
  · refine forall₂_congr fun s hs ↦ ?_
    rw [gauge_sum_equivariant (hK s hs) (hu s hs).1 (hu s hs).2 α (q s) (μ s) (μ s),
      director3JacobianMatrix_transpose_mulVec_quatGaugeRot, ← mulVec_sub]
    exact hasDerivWithinAt_linear_equiv_iff L R hRL

/-- `SO(2)` gauge transformation of the clamped boundary condition under `θ ↦ θ + α`. -/
theorem satisfiesRodClampedBC_quatGaugeRot_iff (α θ : ℝ) (r : ℝ → Fin 3 → ℝ)
    (q : ℝ → Fin 4 → ℝ) :
    SatisfiesRodClampedBC (clampQuat (θ + α)) r (fun s ↦ quatGaugeRot α *ᵥ q s) ↔
      SatisfiesRodClampedBC (clampQuat θ) r q := by
  rw [satisfiesRodClampedBC_iff, satisfiesRodClampedBC_iff, ← quatGaugeRot_mulVec_clampQuat]
  refine and_congr Iff.rfl ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  simpa [mulVec_mulVec, quatGaugeRot_mul] using congrArg (quatGaugeRot (-α) *ᵥ ·) h

/-- `SO(2)` gauge invariance of the natural free-end boundary conditions for concentrated tip
loads (`Δ = 0`). -/
theorem satisfiesRodNaturalBC_quatGaugeRot_iff (α : ℝ) (F : Fin 3 → ℝ) (l : ℝ)
    (r n : ℝ → Fin 3 → ℝ) (q μ : ℝ → Fin 4 → ℝ) :
    SatisfiesRodNaturalBC F 0 l r n
        (fun s ↦ quatGaugeRot α *ᵥ q s) (fun s ↦ quatGaugeRot α *ᵥ μ s) ↔
      SatisfiesRodNaturalBC F 0 l r n q μ := by
  have hlev : ∀ x : Fin 4 → ℝ, leverArm (0 : Fin 3 → ℝ) x = 0 := fun x ↦ by simp [leverArm_def]
  simp only [satisfiesRodNaturalBC_def, hlev, map_zero, LinearMap.zero_apply, zero_dotProduct,
    sub_zero, quatGaugeRot_mulVec_dot]
  refine and_congr Iff.rfl (and_congr ?_ Iff.rfl)
  have h3 : ∀ P : Fin 3 → Prop, (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 := fun P ↦
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩
  rw [h3, h3, hamiltonianMoment_zero_quatGaugeRot, hamiltonianMoment_one_quatGaugeRot,
    hamiltonianMoment_two_quatGaugeRot]
  have hcs := Real.cos_sq_add_sin_sq α
  exact ⟨fun ⟨h0, h1, h2⟩ ↦
    ⟨by linear_combination
          Real.cos α * h0 - Real.sin α * h1 - hamiltonianMoment 0 (q l) (μ l) * hcs,
     by linear_combination
          Real.sin α * h0 + Real.cos α * h1 - hamiltonianMoment 1 (q l) (μ l) * hcs,
     h2⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨by rw [h0, h1]; simp, by rw [h0, h1]; simp, h2⟩⟩

/-- Combined `SO(2)` rotational gauge invariance for an isotropic straight rod (`K = ![EI, EI, K3]`,
`û = 0`, `Δ = 0`) under arbitrary tip load `F`: rotating `clampQuat θ ↦ clampQuat (θ + α)`
preserves equilibrium, natural BCs, centerline `r`, tangent `director 2`, `q · q`, and `m₃`. -/
theorem isotropic_straight_rod_gauge_invariance (EI K3 l θ α : ℝ) (F : Fin 3 → ℝ)
    (r n : ℝ → Fin 3 → ℝ) (q μ : ℝ → Fin 4 → ℝ) :
    let K : ℝ → Fin 3 → ℝ := fun _ ↦ ![EI, EI, K3]
    let qRot : ℝ → Fin 4 → ℝ := fun s ↦ quatGaugeRot α *ᵥ q s
    let μRot : ℝ → Fin 4 → ℝ := fun s ↦ quatGaugeRot α *ᵥ μ s
    (IsRodHamiltonianEquilibriumOn K 0 l r n qRot μRot ∧
      SatisfiesRodClampedBC (clampQuat (θ + α)) r qRot ∧
      SatisfiesRodNaturalBC F 0 l r n qRot μRot) ↔
    (IsRodHamiltonianEquilibriumOn K 0 l r n q μ ∧
      SatisfiesRodClampedBC (clampQuat θ) r q ∧
      SatisfiesRodNaturalBC F 0 l r n q μ) ∧
      (∀ s, qRot s ⬝ᵥ qRot s = q s ⬝ᵥ q s ∧ director 2 (qRot s) = director 2 (q s) ∧
        hamiltonianMoment 2 (qRot s) (μRot s) = hamiltonianMoment 2 (q s) (μ s)) := by
  intro K qRot μRot
  have hinv : ∀ s, qRot s ⬝ᵥ qRot s = q s ⬝ᵥ q s ∧ director 2 (qRot s) = director 2 (q s) ∧
      hamiltonianMoment 2 (qRot s) (μRot s) = hamiltonianMoment 2 (q s) (μ s) := fun s ↦
    ⟨by simp [qRot], by simp [qRot], hamiltonianMoment_two_quatGaugeRot α (q s) (μ s)⟩
  rw [isRodHamiltonianEquilibriumOn_quatGaugeRot_iff (fun _ _ ↦ rfl) (fun _ _ ↦ ⟨rfl, rfl⟩),
    satisfiesRodClampedBC_quatGaugeRot_iff, satisfiesRodNaturalBC_quatGaugeRot_iff]
  exact ⟨fun h ↦ ⟨h, hinv⟩, fun ⟨h, _⟩ ↦ h⟩

end RotationalGauge

/-! ### 5. Explicit Closed-Form Unstressed Cantilever Equilibrium Witnesses -/

section EquilibriumWitnesses

/-- Unloaded straight rod equilibrium (`û = 0`, `F = 0`, `n = 0`, `μ = 0`) at any clamp angle `θ`,
stiffness `K`, length `l`, and lever arm `Δ`. -/
theorem straightRod_isEquilibrium (K : ℝ → Fin 3 → ℝ) (Δ : Fin 3 → ℝ) (l θ : ℝ) :
    let r : ℝ → Fin 3 → ℝ := fun s ↦ s • ![0, 0, 1]
    let q : ℝ → Fin 4 → ℝ := fun _ ↦ clampQuat θ
    IsRodHamiltonianEquilibriumOn K 0 l r 0 q 0 ∧
      SatisfiesRodClampedBC (clampQuat θ) r q ∧
      SatisfiesRodNaturalBC 0 Δ l r 0 q 0 ∧
      (∀ s, q s ⬝ᵥ q s = 1) := by
  intro r q
  have hd3 : directorPoly 2 (clampQuat θ) = ![0, 0, 1] := by
    ext i; fin_cases i <;> simp [directorPoly_two_def, clampQuat_def]
  rw [isRodHamiltonianEquilibriumOn_def, satisfiesRodClampedBC_iff, satisfiesRodNaturalBC_def]
  refine ⟨⟨fun s _ ↦ ?_, fun s _ ↦ (hasDerivAt_const s (0 : Fin 3 → ℝ)).hasDerivWithinAt,
    fun s _ ↦ (hasDerivWithinAt_const s (Icc 0 l) (clampQuat θ)).congr_deriv (by simp [q]),
    fun s _ ↦ (hasDerivWithinAt_const s (Icc 0 l) (0 : Fin 4 → ℝ)).congr_deriv (by simp)⟩,
    ⟨by simp [r], rfl⟩, ⟨by simp, fun _ ↦ by simp, by simp⟩, fun _ ↦ clampQuat_dot_self θ⟩
  rw [hd3]
  exact ((hasDerivAt_id s).smul_const (![0, 0, 1] : Fin 3 → ℝ)).hasDerivWithinAt.congr_deriv
    (one_smul _ _)

/-- Closed-form quaternion curve for a planar unstressed circular arc with `û = ![u1, 0, 0]`. -/
def circularArcQuat (u1 θ s : ℝ) : Fin 4 → ℝ :=
  Real.cos (u1 * s / 2) • clampQuat θ + Real.sin (u1 * s / 2) • (quatGen 0 *ᵥ clampQuat θ)

theorem circularArcQuat_def (u1 θ s : ℝ) :
    circularArcQuat u1 θ s =
      Real.cos (u1 * s / 2) • clampQuat θ + Real.sin (u1 * s / 2) • (quatGen 0 *ᵥ clampQuat θ) :=
  by rfl

@[simp] theorem circularArcQuat_zero (u1 θ : ℝ) : circularArcQuat u1 θ 0 = clampQuat θ := by
  simp [circularArcQuat_def]

/-- Closed-form spatial centerline `r(s)` for the planar circular arc with curvature `u1`. -/
def circularArcCenterline (u1 θ s : ℝ) : Fin 3 → ℝ :=
  ![(Real.sin θ * (1 - Real.cos (u1 * s))) / u1,
    -(Real.cos θ * (1 - Real.cos (u1 * s))) / u1, Real.sin (u1 * s) / u1]

theorem circularArcCenterline_def (u1 θ s : ℝ) :
    circularArcCenterline u1 θ s =
      ![(Real.sin θ * (1 - Real.cos (u1 * s))) / u1,
        -(Real.cos θ * (1 - Real.cos (u1 * s))) / u1, Real.sin (u1 * s) / u1] := by rfl

@[simp] theorem circularArcCenterline_zero (u1 θ : ℝ) : circularArcCenterline u1 θ 0 = 0 := by
  ext i; fin_cases i <;> simp [circularArcCenterline_def]

private lemma quatGen_zero_mulVec_clampQuat (θ : ℝ) :
    quatGen 0 *ᵥ clampQuat θ = ![Real.cos (θ / 2), Real.sin (θ / 2), 0, 0] := by
  ext i; fin_cases i <;>
    simp [clampQuat_def, quatGen_zero_def, mulVec, dotProduct, Fin.sum_univ_four]

/-- The circular-arc quaternion curve has unit Euclidean norm squared everywhere. -/
@[simp] theorem circularArcQuat_dot_self (u1 θ s : ℝ) :
    circularArcQuat u1 θ s ⬝ᵥ circularArcQuat u1 θ s = 1 := by
  simp only [circularArcQuat_def, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    clampQuat_dot_self, dot_quatGen_self, quatGen_mulVec_dot_quatGen_mulVec, ↓reduceIte,
    dotProduct_comm (quatGen 0 *ᵥ clampQuat θ), smul_eq_mul, mul_zero, add_zero, zero_add, mul_one]
  simp_rw [← sq]
  exact Real.cos_sq_add_sin_sq (u1 * s / 2)

/-- Exact tangent director `directorPoly 2` along the circular-arc quaternion curve. -/
theorem directorPoly_two_circularArcQuat (u1 θ s : ℝ) :
    directorPoly 2 (circularArcQuat u1 θ s) =
      ![Real.sin θ * Real.sin (u1 * s), -Real.cos θ * Real.sin (u1 * s), Real.cos (u1 * s)] := by
  have h2u : 2 * (u1 * s / 2) = u1 * s := by ring
  have h2t : 2 * (θ / 2) = θ := by ring
  have h1u := Real.cos_sq_add_sin_sq (u1 * s / 2)
  have h1t := Real.cos_sq_add_sin_sq (θ / 2)
  have hsu : Real.sin (u1 * s) = 2 * Real.sin (u1 * s / 2) * Real.cos (u1 * s / 2) := by
    conv_lhs => rw [← h2u, Real.sin_two_mul]
  have hcu : Real.cos (u1 * s) = Real.cos (u1 * s / 2) ^ 2 - Real.sin (u1 * s / 2) ^ 2 := by
    conv_lhs => rw [← h2u, Real.cos_two_mul]
    linarith [h1u]
  have hst : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    conv_lhs => rw [← h2t, Real.sin_two_mul]
  have hct : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
    conv_lhs => rw [← h2t, Real.cos_two_mul]
    linarith [h1t]
  rw [circularArcQuat_def, quatGen_zero_mulVec_clampQuat]
  ext i; fin_cases i <;>
    simp [directorPoly_two_def, clampQuat_def, hsu, hcu, hst, hct]
  · ring
  · ring
  · linear_combination
      (Real.cos (u1 * s / 2) ^ 2 - Real.sin (u1 * s / 2) ^ 2) * h1t

/-- Exact closed-form planar circular arc equilibrium witness (`û = ![u1, 0, 0]`, `u1 ≠ 0`,
`F = 0`, `μ = 0`, `n = 0`) at any clamp angle `θ`, stiffness `K`, length `l`, and lever arm `Δ`. -/
theorem circularArc_isEquilibrium (K : ℝ → Fin 3 → ℝ) {u1 : ℝ} (hu1 : u1 ≠ 0) (Δ : Fin 3 → ℝ)
    (l θ : ℝ) :
    IsRodHamiltonianEquilibriumOn K (fun _ ↦ ![u1, 0, 0]) l
        (circularArcCenterline u1 θ) 0 (circularArcQuat u1 θ) 0 ∧
      SatisfiesRodClampedBC (clampQuat θ) (circularArcCenterline u1 θ) (circularArcQuat u1 θ) ∧
      SatisfiesRodNaturalBC 0 Δ l (circularArcCenterline u1 θ) 0 (circularArcQuat u1 θ) 0 ∧
      (∀ s, circularArcQuat u1 θ s ⬝ᵥ circularArcQuat u1 θ s = 1) := by
  have hqderiv : ∀ s : ℝ, HasDerivAt (circularArcQuat u1 θ)
      ((u1 * (1 / 2 : ℝ)) • (quatGen 0 *ᵥ circularArcQuat u1 θ s)) s := fun s ↦ by
    have hang : HasDerivAt (fun τ ↦ u1 * τ / 2) (u1 / 2) s := by
      simpa using ((hasDerivAt_id s).const_mul u1).div_const 2
    have hcomb := (((Real.hasDerivAt_cos (u1 * s / 2)).comp s hang).smul_const (clampQuat θ)).add
      (((Real.hasDerivAt_sin (u1 * s / 2)).comp s hang).smul_const (quatGen 0 *ᵥ clampQuat θ))
    have hsq : quatGen 0 *ᵥ (quatGen 0 *ᵥ clampQuat θ) = -clampQuat θ := by
      rw [mulVec_mulVec, quatGen_sq, neg_mulVec, one_mulVec]
    convert hcomb using 1
    · ext τ; simp [circularArcQuat_def]
    · rw [circularArcQuat_def, mulVec_add, mulVec_smul, mulVec_smul, hsq]
      ext i; simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hrderiv : ∀ s : ℝ, HasDerivAt (circularArcCenterline u1 θ)
      (directorPoly 2 (circularArcQuat u1 θ s)) s := fun s ↦ by
    rw [directorPoly_two_circularArcQuat, hasDerivAt_pi]; intro i
    have hang : HasDerivAt (fun τ ↦ u1 * τ) u1 s := by simpa using (hasDerivAt_id s).const_mul u1
    have hcos := (Real.hasDerivAt_cos (u1 * s)).comp s hang
    have hsin := (Real.hasDerivAt_sin (u1 * s)).comp s hang
    fin_cases i
    · convert (((hcos.neg.const_add 1).const_mul (Real.sin θ)).div_const u1) using 1
      · ext τ; simp [circularArcCenterline_def, sub_eq_add_neg]
      · simp; field_simp [hu1]
    · convert ((((hcos.neg.const_add 1).const_mul (Real.cos θ)).neg).div_const u1) using 1
      · ext τ; simp [circularArcCenterline_def, sub_eq_add_neg]
      · simp; field_simp [hu1]
    · convert (hsin.div_const u1) using 1
      · ext τ; simp [circularArcCenterline_def]
      · simp; field_simp [hu1]
  rw [isRodHamiltonianEquilibriumOn_def, satisfiesRodClampedBC_iff, satisfiesRodNaturalBC_def]
  refine ⟨⟨fun s _ ↦ (hrderiv s).hasDerivWithinAt,
    fun s _ ↦ (hasDerivAt_const s (0 : Fin 3 → ℝ)).hasDerivWithinAt,
    fun s _ ↦ by simpa [Fin.sum_univ_three] using (hqderiv s).hasDerivWithinAt,
    fun s _ ↦ (hasDerivWithinAt_const s (Icc 0 l) (0 : Fin 4 → ℝ)).congr_deriv (by simp)⟩,
    ⟨circularArcCenterline_zero u1 θ, circularArcQuat_zero u1 θ⟩,
    ⟨by simp, fun _ ↦ by simp, by simp⟩, circularArcQuat_dot_self u1 θ⟩

/-- Skew-symmetric generator matrix `∑ j, uConst j • Bⱼ` for constant `uConst`. -/
def helixMat (uConst : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ∑ j : Fin 3, uConst j • quatGen j

theorem helixMat_def (uConst : Fin 3 → ℝ) :
    helixMat uConst = ∑ j : Fin 3, uConst j • quatGen j := by rfl

/-- Spatial angular frequency `ω = √(uConst · uConst)` of a constant-curvature helix. -/
def helixFreq (uConst : Fin 3 → ℝ) : ℝ := Real.sqrt (uConst ⬝ᵥ uConst)

theorem helixFreq_def (uConst : Fin 3 → ℝ) : helixFreq uConst = Real.sqrt (uConst ⬝ᵥ uConst) :=
  by rfl

/-- Closed-form quaternion curve for an unstressed helical rod with `û = const uConst`. -/
def helixQuat (uConst : Fin 3 → ℝ) (q₀ : Fin 4 → ℝ) (s : ℝ) : Fin 4 → ℝ :=
  Real.cos (helixFreq uConst * s / 2) • q₀ +
    (Real.sin (helixFreq uConst * s / 2) / helixFreq uConst) • (helixMat uConst *ᵥ q₀)

theorem helixQuat_def (uConst : Fin 3 → ℝ) (q₀ : Fin 4 → ℝ) (s : ℝ) :
    helixQuat uConst q₀ s = Real.cos (helixFreq uConst * s / 2) • q₀ +
      (Real.sin (helixFreq uConst * s / 2) / helixFreq uConst) • (helixMat uConst *ᵥ q₀) := by rfl

@[simp] theorem helixQuat_zero (uConst : Fin 3 → ℝ) (q₀ : Fin 4 → ℝ) :
    helixQuat uConst q₀ 0 = q₀ := by
  simp [helixQuat_def]

/-- Initial spatial Darboux vector `u₀ = ∑ j, uConst j • dⱼ(q₀)` of the helical equilibrium. -/
def helixDarbouxVec (uConst : Fin 3 → ℝ) (q₀ : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ∑ j : Fin 3, uConst j • director j q₀

theorem helixDarbouxVec_def (uConst : Fin 3 → ℝ) (q₀ : Fin 4 → ℝ) :
    helixDarbouxVec uConst q₀ = ∑ j : Fin 3, uConst j • director j q₀ := by rfl

/-- Closed-form Rodrigues centerline `r(s)` for an unstressed helical rod. -/
def helixCenterline (uConst : Fin 3 → ℝ) (q₀ : Fin 4 → ℝ) (s : ℝ) : Fin 3 → ℝ :=
  let ω := helixFreq uConst
  let u₀ := helixDarbouxVec uConst q₀
  let d₃₀ := director 2 q₀
  let v₀ := ((u₀ ⬝ᵥ d₃₀) / ω ^ 2) • u₀
  let v₁ := d₃₀ - v₀
  let v₂ := ω⁻¹ • crossProduct u₀ d₃₀
  s • v₀ + (Real.sin (ω * s) / ω) • v₁ + ((1 - Real.cos (ω * s)) / ω) • v₂

theorem helixCenterline_def (uConst : Fin 3 → ℝ) (q₀ : Fin 4 → ℝ) (s : ℝ) :
    helixCenterline uConst q₀ s =
      let ω := helixFreq uConst; let u₀ := helixDarbouxVec uConst q₀; let d₃₀ := director 2 q₀
      let v₀ := ((u₀ ⬝ᵥ d₃₀) / ω ^ 2) • u₀; let v₁ := d₃₀ - v₀; let v₂ := ω⁻¹ • crossProduct u₀ d₃₀
      s • v₀ + (Real.sin (ω * s) / ω) • v₁ + ((1 - Real.cos (ω * s)) / ω) • v₂ := by rfl

@[simp] theorem helixCenterline_zero (uConst : Fin 3 → ℝ) (q₀ : Fin 4 → ℝ) :
    helixCenterline uConst q₀ 0 = 0 := by simp [helixCenterline_def]

private lemma helixMat_transpose (uConst : Fin 3 → ℝ) : (helixMat uConst)ᵀ = -helixMat uConst := by
  simp [helixMat_def, transpose_sum, transpose_smul, quatGen_transpose, smul_neg,
    Finset.sum_neg_distrib]

private lemma helixMat_sq (uConst : Fin 3 → ℝ) :
    helixMat uConst * helixMat uConst = -(uConst ⬝ᵥ uConst) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [helixMat_def, Fin.sum_univ_three]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, quatGen_sq, quatGen_zero_mul_one,
    quatGen_one_mul_zero, quatGen_one_mul_two, quatGen_two_mul_one, quatGen_two_mul_zero,
    quatGen_zero_mul_two, smul_neg, dotProduct, Fin.sum_univ_three]
  module

/-- Along the helical quaternion curve starting from a unit quaternion `q₀`, `q(s) · q(s) = 1`. -/
theorem helixQuat_dot_self {uConst : Fin 3 → ℝ} (hu : uConst ≠ 0) {q₀ : Fin 4 → ℝ}
    (hq₀ : q₀ ⬝ᵥ q₀ = 1) (s : ℝ) :
    helixQuat uConst q₀ s ⬝ᵥ helixQuat uConst q₀ s = 1 := by
  have hωpos : 0 < helixFreq uConst := Real.sqrt_pos.mpr (dot_self_pos hu)
  have hωsq : helixFreq uConst ^ 2 = uConst ⬝ᵥ uConst := Real.sq_sqrt (dot_self_pos hu).le
  have horth : q₀ ⬝ᵥ (helixMat uConst *ᵥ q₀) = 0 := by
    have hsk : q₀ ⬝ᵥ (helixMat uConst *ᵥ q₀) = -(q₀ ⬝ᵥ (helixMat uConst *ᵥ q₀)) := by
      conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, helixMat_transpose, neg_mulVec,
        neg_dotProduct, dotProduct_comm]
    linarith
  have hnorm : (helixMat uConst *ᵥ q₀) ⬝ᵥ (helixMat uConst *ᵥ q₀) = uConst ⬝ᵥ uConst := by
    rw [dotProduct_mulVec, ← mulVec_transpose, helixMat_transpose, neg_mulVec, neg_dotProduct,
      mulVec_mulVec, helixMat_sq, neg_smul, neg_mulVec, smul_mulVec, one_mulVec,
      neg_dotProduct, smul_dotProduct, neg_neg, hq₀, smul_eq_mul, mul_one]
  rw [helixQuat_def]
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [hq₀, dotProduct_comm (helixMat uConst *ᵥ q₀) q₀, horth, hnorm]
  have hωne : helixFreq uConst ≠ 0 := hωpos.ne'
  have hcs := Real.cos_sq_add_sin_sq (helixFreq uConst * s / 2)
  simp only [mul_one, mul_zero, add_zero, zero_add, ← hωsq]
  field_simp [hωne]
  nlinarith [hcs]

/-- Closed-form 3D unstressed helical cantilever equilibrium witness for any `uConst ≠ 0` and
unit orientation `q₀` (`F = 0`, `μ = 0`, `n = 0`). -/
theorem helixRod_isEquilibrium (K : ℝ → Fin 3 → ℝ) {uConst : Fin 3 → ℝ} (hu : uConst ≠ 0)
    (Δ : Fin 3 → ℝ) (l : ℝ) {q₀ : Fin 4 → ℝ} (hq₀ : q₀ ⬝ᵥ q₀ = 1) :
    IsRodHamiltonianEquilibriumOn K (fun _ ↦ uConst) l
        (helixCenterline uConst q₀) 0 (helixQuat uConst q₀) 0 ∧
      SatisfiesRodClampedBC q₀ (helixCenterline uConst q₀) (helixQuat uConst q₀) ∧
      SatisfiesRodNaturalBC 0 Δ l (helixCenterline uConst q₀) 0 (helixQuat uConst q₀) 0 ∧
      (∀ s, helixQuat uConst q₀ s ⬝ᵥ helixQuat uConst q₀ s = 1) := by
  have hωpos : 0 < helixFreq uConst := Real.sqrt_pos.mpr (dot_self_pos hu)
  have hωne : helixFreq uConst ≠ 0 := hωpos.ne'
  have hωsq : helixFreq uConst ^ 2 = uConst ⬝ᵥ uConst := Real.sq_sqrt (dot_self_pos hu).le
  have hunit := helixQuat_dot_self hu hq₀
  have hq_ne : ∀ s : ℝ, helixQuat uConst q₀ s ≠ 0 := fun s h0 ↦ by
    have hs := hunit s; simp [h0] at hs
  have hq₀_ne : q₀ ≠ 0 := fun h0 ↦ by simp [h0] at hq₀
  have hqderiv : ∀ s : ℝ, HasDerivAt (helixQuat uConst q₀)
      ((1 / 2 : ℝ) • (helixMat uConst *ᵥ helixQuat uConst q₀ s)) s := fun s ↦ by
    have hang : HasDerivAt (fun τ ↦ helixFreq uConst * τ / 2) (helixFreq uConst / 2) s := by
      simpa using ((hasDerivAt_id s).const_mul (helixFreq uConst)).div_const 2
    have hcomb := (((Real.hasDerivAt_cos (helixFreq uConst * s / 2)).comp s hang).smul_const q₀).add
      ((((Real.hasDerivAt_sin (helixFreq uConst * s / 2)).comp s hang).div_const
        (helixFreq uConst)).smul_const (helixMat uConst *ᵥ q₀))
    have hsq : helixMat uConst *ᵥ (helixMat uConst *ᵥ q₀) = -(helixFreq uConst ^ 2) • q₀ := by
      rw [mulVec_mulVec, helixMat_sq, ← hωsq, neg_smul, neg_mulVec, smul_mulVec, one_mulVec,
        ← neg_smul]
    convert hcomb using 1
    · ext τ; simp [helixQuat_def]
    · rw [helixQuat_def, mulVec_add, mulVec_smul, mulVec_smul, hsq]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; field_simp [hωne]; ring
  have hdarb : ∀ s : ℝ,
      darbouxVector (helixQuat uConst q₀ s)
          ((1 / 2 : ℝ) • (helixMat uConst *ᵥ helixQuat uConst q₀ s)) =
        ∑ j : Fin 3, uConst j • director j (helixQuat uConst q₀ s) := fun s ↦ by
    rw [darbouxVector_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    rw [quatStrain_apply, hunit s, div_one, helixMat_def, sum_mulVec, dotProduct_smul,
      dotProduct_sum, smul_eq_mul, Finset.sum_eq_single j]
    · rw [smul_mulVec, dotProduct_smul, quatGen_mulVec_dot_quatGen_mulVec, hunit s]
      simp only [↓reduceIte, smul_eq_mul, mul_one]; ring
    · intro k _ hkj
      simp [smul_mulVec, quatGen_mulVec_dot_quatGen_mulVec, hkj.symm]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have hu_const : ∀ s : ℝ,
      (∑ j : Fin 3, uConst j • director j (helixQuat uConst q₀ s)) = helixDarbouxVec uConst q₀ := by
    intro s
    let uFn : ℝ → Fin 3 → ℝ := fun τ ↦ ∑ j : Fin 3, uConst j • director j (helixQuat uConst q₀ τ)
    have hud : ∀ τ : ℝ, HasDerivAt uFn 0 τ := fun τ ↦ by
      have hcomp : ∀ j : Fin 3, HasDerivAt (fun t ↦ director j (helixQuat uConst q₀ t))
          (crossProduct (uFn τ) (director j (helixQuat uConst q₀ τ))) τ := fun j ↦ by
        have hd : HasDerivAt (fun t ↦ director j (helixQuat uConst q₀ t))
            (crossProduct (darbouxVector (helixQuat uConst q₀ τ)
              ((1 / 2 : ℝ) • (helixMat uConst *ᵥ helixQuat uConst q₀ τ)))
              (director j (helixQuat uConst q₀ τ))) τ :=
          hasDerivWithinAt_univ.mp
            (hasDerivWithinAt_director_eq_darboux_cross j (hqderiv τ).hasDerivWithinAt (hq_ne τ))
        rwa [hdarb τ] at hd
      convert ((hcomp 0).const_smul (uConst 0)).add
        (((hcomp 1).const_smul (uConst 1)).add ((hcomp 2).const_smul (uConst 2))) using 1
      · ext t; simp [uFn, Fin.sum_univ_three, add_assoc]
      · have hzero : crossProduct (uFn τ) (uFn τ) = 0 := cross_self (uFn τ)
        rw [← hzero, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
        dsimp only [uFn]; rw [Fin.sum_univ_three, add_assoc]
    simpa [uFn, helixDarbouxVec_def] using eq_of_hasDerivAt_zero hud s 0
  let ω := helixFreq uConst; let u₀ := helixDarbouxVec uConst q₀; let d₃₀ := director 2 q₀
  let v₀ := ((u₀ ⬝ᵥ d₃₀) / ω ^ 2) • u₀; let v₁ := d₃₀ - v₀; let v₂ := ω⁻¹ • crossProduct u₀ d₃₀
  let X : ℝ → Fin 3 → ℝ := fun s ↦ v₀ + Real.cos (ω * s) • v₁ + Real.sin (ω * s) • v₂
  have hωne' : ω ≠ 0 := hωne
  have hu₀_sq : u₀ ⬝ᵥ u₀ = ω ^ 2 := by
    rw [hωsq]
    dsimp [u₀, ω]; rw [helixDarbouxVec_def, sum_dotProduct]
    have hdiag : ∀ i : Fin 3, (uConst i • director i q₀) ⬝ᵥ
        (∑ j : Fin 3, uConst j • director j q₀) = uConst i * uConst i := fun i ↦ by
      rw [dotProduct_sum, Finset.sum_eq_single i]
      · simp [smul_dotProduct, dotProduct_smul, director_dot_director hq₀_ne]
      · intro j _ hji
        simp [smul_dotProduct, dotProduct_smul, director_dot_director hq₀_ne, hji.symm]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    simp_rw [hdiag]; simp [dotProduct, Fin.sum_univ_three]
  have hXv0 : crossProduct u₀ v₀ = 0 := by simp [v₀, cross_self]
  have hXv1 : crossProduct u₀ v₁ = ω • v₂ := by
    dsimp [v₁, v₂]; rw [map_sub, hXv0, sub_zero, smul_smul, mul_inv_cancel₀ hωne', one_smul]
  have hXv2 : crossProduct u₀ v₂ = -(ω • v₁) := by
    dsimp [v₂]; rw [map_smul, cross_cross_eq_smul_sub_smul', hu₀_sq]
    ext i; simp only [v₁, v₀, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hωne']; ring
  have hXderiv : ∀ s : ℝ, HasDerivAt X (crossProduct u₀ (X s)) s := fun s ↦ by
    have hang : HasDerivAt (fun τ ↦ ω * τ) ω s := by simpa using (hasDerivAt_id s).const_mul ω
    have hd := ((hasDerivAt_const s v₀).add
      (((Real.hasDerivAt_cos (ω * s)).comp s hang).smul_const v₁)).add
      (((Real.hasDerivAt_sin (ω * s)).comp s hang).smul_const v₂)
    convert hd using 1
    · ext τ; simp [X]
    · simp only [X, map_add, map_smul, hXv0, hXv1, hXv2, smul_smul, smul_neg, zero_add]
      ext i; simp; ring
  have hdir_eq_X : ∀ s : ℝ, director 2 (helixQuat uConst q₀ s) = X s := fun s ↦ by
    let Y : ℝ → Fin 3 → ℝ := fun τ ↦ director 2 (helixQuat uConst q₀ τ) - X τ
    have hY0 : Y 0 = 0 := by simp [Y, X, v₁, d₃₀]
    have hYderiv : ∀ τ : ℝ, HasDerivAt Y (crossProduct u₀ (Y τ)) τ := fun τ ↦ by
      have hd : HasDerivAt (fun t ↦ director 2 (helixQuat uConst q₀ t))
          (crossProduct (darbouxVector (helixQuat uConst q₀ τ)
            ((1 / 2 : ℝ) • (helixMat uConst *ᵥ helixQuat uConst q₀ τ)))
            (director 2 (helixQuat uConst q₀ τ))) τ :=
        hasDerivWithinAt_univ.mp
          (hasDerivWithinAt_director_eq_darboux_cross 2 (hqderiv τ).hasDerivWithinAt (hq_ne τ))
      rw [hdarb τ, hu_const τ] at hd
      exact (hd.sub (hXderiv τ)).congr_deriv (by dsimp only [Y]; rw [map_sub])
    have hYnorm : ∀ τ : ℝ, HasDerivAt (fun t ↦ Y t ⬝ᵥ Y t) 0 τ := fun τ ↦ by
      have h1 : ∀ j : Fin 3, HasDerivAt (fun t ↦ Y t j * Y t j)
          ((crossProduct u₀ (Y τ)) j * Y τ j + Y τ j * (crossProduct u₀ (Y τ)) j) τ := fun j ↦
        let hj :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt
            τ (hYderiv τ)
        hj.mul hj
      have hd : HasDerivAt (fun t ↦ Y t ⬝ᵥ Y t)
          ((crossProduct u₀ (Y τ)) ⬝ᵥ Y τ + Y τ ⬝ᵥ (crossProduct u₀ (Y τ))) τ := by
        convert ((h1 0).add ((h1 1).add (h1 2))) using 1
        · ext t; simp [dotProduct, Fin.sum_univ_three, add_assoc]
        · simp [dotProduct, Fin.sum_univ_three]; ring
      have horth : crossProduct u₀ (Y τ) ⬝ᵥ Y τ = 0 := by
        simp [crossProduct, dotProduct, Fin.sum_univ_three]; ring
      simpa [dotProduct_comm (Y τ) (crossProduct u₀ (Y τ)), horth] using hd
    have hYY : Y s ⬝ᵥ Y s = 0 := by rw [eq_of_hasDerivAt_zero hYnorm s 0, hY0, dotProduct_zero]
    exact sub_eq_zero.mp (by_contra fun hne ↦ (dot_self_pos hne).ne' hYY)
  have hrderiv : ∀ s : ℝ, HasDerivAt (helixCenterline uConst q₀)
      (directorPoly 2 (helixQuat uConst q₀ s)) s := fun s ↦ by
    have hang : HasDerivAt (fun τ ↦ ω * τ) ω s := by simpa using (hasDerivAt_id s).const_mul ω
    have hd := (((hasDerivAt_id s).smul_const v₀).add
      ((((Real.hasDerivAt_sin (ω * s)).comp s hang).div_const ω).smul_const v₁)).add
      (((((Real.hasDerivAt_cos (ω * s)).comp s hang).neg.const_add 1).div_const
        ω).smul_const v₂)
    rw [← director_eq_directorPoly_of_unit 2 (hunit s), hdir_eq_X s]
    convert hd using 1
    · ext τ i; simp only [helixCenterline_def, Pi.add_apply, Pi.smul_apply, Function.comp_apply]
      rfl
    · ext i; dsimp [X]; simp only [one_mul]; field_simp [hωne']
  rw [isRodHamiltonianEquilibriumOn_def, satisfiesRodClampedBC_iff, satisfiesRodNaturalBC_def]
  refine ⟨⟨fun s _ ↦ (hrderiv s).hasDerivWithinAt,
    fun s _ ↦ (hasDerivAt_const s (0 : Fin 3 → ℝ)).hasDerivWithinAt,
    fun s _ ↦ ?_,
    fun s _ ↦ (hasDerivWithinAt_const s (Icc 0 l) (0 : Fin 4 → ℝ)).congr_deriv (by simp)⟩,
    ⟨helixCenterline_zero uConst q₀, helixQuat_zero uConst q₀⟩,
    ⟨by simp, fun _ ↦ by simp, by simp⟩, hunit⟩
  have hsum : (∑ j : Fin 3, (((K s j)⁻¹ * hamiltonianMoment j (helixQuat uConst q₀ s) 0 +
      uConst j) * (1 / 2 : ℝ)) • (quatGen j *ᵥ helixQuat uConst q₀ s)) =
      (1 / 2 : ℝ) • (helixMat uConst *ᵥ helixQuat uConst q₀ s) := by
    simp only [hamiltonianMoment_apply, zero_dotProduct, mul_zero, zero_add]
    rw [helixMat_def, sum_mulVec, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_mulVec, smul_smul]; congr 1; ring
  simp only [Pi.zero_apply]; rw [hsum]; exact (hqderiv s).hasDerivWithinAt

/-- Specialization of `helixRod_isEquilibrium` to the clamped orientation `q₀ = clampQuat θ`. -/
theorem helixRod_clamped_isEquilibrium (K : ℝ → Fin 3 → ℝ) {uConst : Fin 3 → ℝ} (hu : uConst ≠ 0)
    (Δ : Fin 3 → ℝ) (l θ : ℝ) :
    IsRodHamiltonianEquilibriumOn K (fun _ ↦ uConst) l
        (helixCenterline uConst (clampQuat θ)) 0 (helixQuat uConst (clampQuat θ)) 0 ∧
      SatisfiesRodClampedBC (clampQuat θ)
        (helixCenterline uConst (clampQuat θ)) (helixQuat uConst (clampQuat θ)) ∧
      SatisfiesRodNaturalBC 0 Δ l
        (helixCenterline uConst (clampQuat θ)) 0 (helixQuat uConst (clampQuat θ)) 0 ∧
      (∀ s, helixQuat uConst (clampQuat θ) s ⬝ᵥ helixQuat uConst (clampQuat θ) s = 1) :=
  helixRod_isEquilibrium K hu Δ l (clampQuat_dot_self θ)

end EquilibriumWitnesses

end Papers.arxiv_2407_07601
