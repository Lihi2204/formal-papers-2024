module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrus Giraldo, Deok-Sun Lee, "Bifurcations
   and multistability in empirical mutualistic networks", arXiv:2406.06897 (v1),
   https://arxiv.org/abs/2406.06897v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06897.Model

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Local Stability, Transcritical Stability Exchange, and Permutation Equivariance

Formalization of the local stability splitting, transcritical stability exchange, and species
permutation equivariance / simultaneous extinction mechanisms of Giraldo and Lee
(`arXiv:2406.06897v1`, Sections III and IV.A) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Characteristic polynomial splitting and face local stability**: exact block splitting of
   `charpoly` at `faceEquilibrium B J`, zero-determinant bifurcation dichotomy, and Hurwitz,
   Lyapunov, local asymptotic, and local exponential stability when `-survivingMatrix B J` is
   positive definite.
2. **Schur-complement quadratic identity and generic transcritical exchange**: algebraic
   quadratic form identity `(1 + (B *ᵥ xJ') j) * xJ j = u ⬝ᵥ (-survivingMatrix B J) *ᵥ u`,
   sign correspondence, positive-eigenvalue and nonlinear Lyapunov instability for negative
   surviving abundances via symmetric square-root (`CFC.sqrt`) conjugation, and pre-collision,
   collision, and post-collision stability exchange.
3. **Permutation equivariance and simultaneous extinction**: swap invariance of
   `bipartiteInteractionMatrix` and `lvNetField` under identical mutualistic rows/columns,
   equality of coordinates and simultaneous collapse of `faceEquilibrium B (J ∪ L)` across
   subsets `L ⊆ K`, and zero/extinct-root multiplicity in `charpoly`.

## Main declarations

* `charpoly_lvNetJacobian_faceEquilibrium`, `isHurwitzStable_lvNetJacobian_faceEquilibrium_iff`,
  `det_lvNetJacobian_faceEquilibrium_eq_zero_iff`, `localStability_faceEquilibrium_of_neg_posDef`.
* `faceEquilibrium_diff_mulVec`, `dotProduct_neg_survivingMatrix_faceEquilibrium_diff`,
  `transcritical_sign_relation_of_neg_posDef`, `exists_pos_eigenvalue_faceEquilibrium_of_neg_coord`,
  `not_isHurwitzStable_and_not_lyapunovStable_faceEquilibrium_of_neg_coord`,
  `generic_transcritical_exchange_of_neg_posDef`.
* `bipartiteInteractionMatrix_comp_swap_inl`, `bipartiteInteractionMatrix_comp_swap_inr`,
  `lvNetField_comp_swap_inl`, `lvNetField_comp_swap_inr`, `faceEquilibrium_eq_on_equivariant_set`,
  `faceEquilibrium_eq_on_equivariant_set_of_neg_posDef`,
  `extinct_charpoly_multiplicity_of_equivariant`,
  `extinct_charpoly_multiplicity_of_swap_equivariant`.

## Source correspondence

- Source: `arXiv:2406.06897v1` (`GL_LVNetworks.tex`), Sections III and IV.A:
  - `\label{eq:stabFullDet}`, Sec. III item 1 (line 224):
    `charpoly_lvNetJacobian_faceEquilibrium`,
    `isHurwitzStable_lvNetJacobian_faceEquilibrium_iff`,
    `det_lvNetJacobian_faceEquilibrium_eq_zero_iff`,
    `localStability_faceEquilibrium_of_neg_posDef`.
  - Sec. III item 1, Footnote 1 (line 225), and Sec. IV.A `\label{sec:Transcritical}`:
    `faceEquilibrium_diff_mulVec`, `dotProduct_neg_survivingMatrix_faceEquilibrium_diff`,
    `transcritical_sign_relation_of_neg_posDef`,
    `exists_pos_eigenvalue_faceEquilibrium_of_neg_coord`,
    `not_isHurwitzStable_and_not_lyapunovStable_faceEquilibrium_of_neg_coord`,
    `generic_transcritical_exchange_of_neg_posDef`, `bipartiteInteractionMatrix_comp_swap_inl`,
    `bipartiteInteractionMatrix_comp_swap_inr`, `lvNetField_comp_swap_inl`,
    `lvNetField_comp_swap_inr`, `faceEquilibrium_eq_on_equivariant_set`,
    `faceEquilibrium_eq_on_equivariant_set_of_neg_posDef`,
    `extinct_charpoly_multiplicity_of_equivariant`,
    `extinct_charpoly_multiplicity_of_swap_equivariant`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix PaperLib Polynomial Set
open scoped Topology MatrixOrder

namespace Papers.arxiv_2406_06897

/-! ### 1. Characteristic Polynomial Splitting and Face Local Stability -/

section FaceStability

private lemma isUnit_of_neg_posDef {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : (-M).PosDef) : IsUnit M := by
  have hdet_pos : 0 < (-M).det := hM.det_pos
  have hdet_ne : M.det ≠ 0 := fun h0 ↦ by
    rw [Matrix.det_neg, h0, mul_zero] at hdet_pos
    exact lt_irrefl 0 hdet_pos
  exact (Matrix.isUnit_iff_isUnit_det M).mpr (Ne.isUnit hdet_ne)

/-- Block factorization of the characteristic polynomial of the Lotka–Volterra Jacobian at
`faceEquilibrium B J` when `survivingMatrix B J` is invertible. -/
theorem charpoly_lvNetJacobian_faceEquilibrium {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J : Finset (Fin np ⊕ Fin na)}
    (hunit : IsUnit (survivingMatrix B J)) :
    (Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1) B
        (faceEquilibrium B J)).charpoly =
      (∏ i : {i : Fin np ⊕ Fin na // i ∈ J},
        (Polynomial.X - Polynomial.C (1 + (B *ᵥ faceEquilibrium B J) i.1))) *
        (Matrix.diagonal (fun i : {i : Fin np ⊕ Fin na // i ∉ J} ↦
            faceEquilibrium B J i.1) *
          survivingMatrix B J).charpoly := by
  simpa only [uniformGrowth_apply, survivingMatrix_def] using
    Dynamics.charpoly_lotkaVolterraJacobian_eq (uniformGrowth np na 1) B J
      (fun i hi ↦ faceEquilibrium_apply_mem B J hi)
      (fun i hi ↦ one_add_mulVec_faceEquilibrium_eq_zero_of_notMem hunit hi)

/-- Hurwitz stability of the Lotka–Volterra Jacobian at `faceEquilibrium B J` splits into
strictly negative extinct invasion rates on `J` and Hurwitz stability of the surviving block. -/
theorem isHurwitzStable_lvNetJacobian_faceEquilibrium_iff {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J : Finset (Fin np ⊕ Fin na)}
    (hunit : IsUnit (survivingMatrix B J)) :
    (Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1) B
        (faceEquilibrium B J)).IsHurwitzStable ↔
      (∀ i ∈ J, 1 + (B *ᵥ faceEquilibrium B J) i < 0) ∧
        (Matrix.diagonal (fun i : {i : Fin np ⊕ Fin na // i ∉ J} ↦
            faceEquilibrium B J i.1) *
          survivingMatrix B J).IsHurwitzStable := by
  simpa only [uniformGrowth_apply, survivingMatrix_def] using
    Dynamics.isHurwitzStable_lotkaVolterraJacobian_iff (uniformGrowth np na 1) B J
      (fun i hi ↦ faceEquilibrium_apply_mem B J hi)
      (fun i hi ↦ one_add_mulVec_faceEquilibrium_eq_zero_of_notMem hunit hi)

/-- When `survivingMatrix B J` is invertible, the Jacobian at `faceEquilibrium B J` is singular
iff either an extinct invasion rate vanishes on `J` or a surviving abundance vanishes off `J`. -/
theorem det_lvNetJacobian_faceEquilibrium_eq_zero_iff {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J : Finset (Fin np ⊕ Fin na)}
    (hunit : IsUnit (survivingMatrix B J)) :
    (Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1) B
        (faceEquilibrium B J)).det = 0 ↔
      (∃ i ∈ J, 1 + (B *ᵥ faceEquilibrium B J) i = 0) ∨
        (∃ i ∉ J, faceEquilibrium B J i = 0) := by
  have hdet_ne : (survivingMatrix B J).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  rw [det_lvNetJacobian_faceEquilibrium hunit, mul_eq_zero, mul_eq_zero,
    or_iff_left hdet_ne, Finset.prod_eq_zero_iff, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Subtype.exists, exists_prop]

/-- **Local stability of a feasible MacArthur face equilibrium**: if `-survivingMatrix B J` is
positive definite, surviving coordinates off `J` are strictly positive, and extinct invasion rates
on `J` are strictly negative, then `survivingMatrix B J` is invertible and `faceEquilibrium B J` is
a Hurwitz-stable, nonlinearly Lyapunov-stable, locally asymptotically stable, and locally
exponentially attracting Lotka–Volterra equilibrium. -/
theorem localStability_faceEquilibrium_of_neg_posDef {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J : Finset (Fin np ⊕ Fin na)}
    (hneg : (-survivingMatrix B J).PosDef)
    (hxS : ∀ i ∉ J, 0 < faceEquilibrium B J i)
    (hgJ : ∀ i ∈ J, 1 + (B *ᵥ faceEquilibrium B J) i < 0) :
    let r := uniformGrowth np na 1
    let xJ := faceEquilibrium B J
    IsUnit (survivingMatrix B J) ∧
    Dynamics.IsLotkaVolterraEquilibrium r B xJ ∧
    (Dynamics.lotkaVolterraJacobian r B xJ).IsHurwitzStable ∧
    ODE.IsLyapunovStable (Dynamics.lotkaVolterraField r B) xJ ∧
    ODE.IsLocallyAsymptoticallyStable (Dynamics.lotkaVolterraField r B) xJ ∧
    ∀ ρ > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) ρ, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ y : ℝ → Fin np ⊕ Fin na → ℝ, ContinuousOn y (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt y (Dynamics.lotkaVolterraField r B (y t)) (Set.Ici 0) t) →
        ‖y 0 - xJ‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖y t - xJ‖ < ρ ∧
          ‖y t - xJ‖ ≤ K * Real.exp (-α * t) * ‖y 0 - xJ‖ := by
  intro r xJ
  have hunit : IsUnit (survivingMatrix B J) := isUnit_of_neg_posDef hneg
  have heq : Dynamics.IsLotkaVolterraEquilibrium r B xJ :=
    isLotkaVolterraEquilibrium_faceEquilibrium_of_isUnit hunit
  have hx0 : Dynamics.lotkaVolterraField r B xJ = 0 :=
    (Dynamics.isLotkaVolterraEquilibrium_iff).mp heq
  have hJ : (Dynamics.lotkaVolterraJacobian r B xJ).IsHurwitzStable := by
    refine Dynamics.isHurwitzStable_lotkaVolterraJacobian_of_neg_posDef J
      (fun i hi ↦ faceEquilibrium_apply_mem B J hi) hxS
      (fun i hi ↦ by simpa only [r, uniformGrowth_apply] using
        one_add_mulVec_faceEquilibrium_eq_zero_of_notMem hunit hi)
      (fun i hi ↦ by simpa only [r, uniformGrowth_apply] using hgJ i hi)
      (by simpa only [survivingMatrix_def] using hneg)
  have hLoc := Dynamics.isLocallyAsymptoticallyStable_lotkaVolterraField_of_isHurwitzStable hx0 hJ
  exact ⟨hunit, heq, hJ, hLoc.isLyapunovStable, hLoc,
    fun _ hρ ↦ Dynamics.exists_ball_localExpDecay_lotkaVolterra_of_isHurwitzStable hρ hx0 hJ⟩

end FaceStability

/-! ### 2. Schur-Complement Quadratic Identity and Generic Transcritical Exchange -/

section Transcritical

private lemma submatrix_mulVec_eq_of_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (J : Finset ι) {x : ι → ℝ} (hxJ : ∀ i ∈ J, x i = 0)
    (i : {k : ι // k ∉ J}) :
    ((B.submatrix (Subtype.val : {k : ι // k ∉ J} → ι) Subtype.val) *ᵥ
      (fun j : {k : ι // k ∉ J} ↦ x j.1)) i = (B *ᵥ x) i.1 := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
  simp only [Matrix.submatrix_apply]
  have h0 : ∑ j ∈ J, B i.1 j * x j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hxJ j hj, mul_zero]
  rw [← Finset.sum_sdiff (Finset.subset_univ J), h0, add_zero]
  symm
  exact Finset.sum_subtype (Finset.univ \ J) (by simp) (fun j ↦ B i.1 j * x j)

private lemma neg_survivingMatrix_posDef_of_subset {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J K : Finset (Fin np ⊕ Fin na)}
    (hJK : J ⊆ K) (hneg : (-survivingMatrix B J).PosDef) :
    (-survivingMatrix B K).PosDef := by
  let e : {i : Fin np ⊕ Fin na // i ∉ K} → {i : Fin np ⊕ Fin na // i ∉ J} :=
    fun i ↦ ⟨i.1, fun hi ↦ i.2 (hJK hi)⟩
  have he_inj : Function.Injective e := fun a b h ↦ Subtype.ext (Subtype.mk.inj h)
  have hsub : -survivingMatrix B K = (-survivingMatrix B J).submatrix e e := by
    ext i j; simp [survivingMatrix_apply, e]
  rw [hsub]
  exact hneg.submatrix he_inj

/-- **Schur-complement linear system for a transcritical pair**: for `j ∉ J` and
`J' = insert j J`, when both `survivingMatrix B J` and `survivingMatrix B J'` are invertible,
multiplying `survivingMatrix B J` against the surviving-block difference `faceEquilibrium B J -
faceEquilibrium B J'` yields `-(1 + (B *ᵥ faceEquilibrium B J') j) • Pi.single ⟨j, hj⟩ 1`. -/
theorem faceEquilibrium_diff_mulVec {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J : Finset (Fin np ⊕ Fin na)}
    {j : Fin np ⊕ Fin na} (hj : j ∉ J)
    (hunit_J : IsUnit (survivingMatrix B J))
    (hunit_J' : IsUnit (survivingMatrix B (insert j J))) :
    let J' := insert j J
    let u : {i : Fin np ⊕ Fin na // i ∉ J} → ℝ :=
      fun i ↦ faceEquilibrium B J i.1 - faceEquilibrium B J' i.1
    survivingMatrix B J *ᵥ u =
      -(1 + (B *ᵥ faceEquilibrium B J') j) • Pi.single ⟨j, hj⟩ (1 : ℝ) := by
  intro J' u
  have hdiffJ : ∀ i ∈ J, (faceEquilibrium B J - faceEquilibrium B J') i = 0 := fun i hi ↦ by
    simp [faceEquilibrium_apply_mem B J hi,
      faceEquilibrium_apply_mem B J' (Finset.mem_insert_of_mem hi)]
  ext i
  have hsub : (survivingMatrix B J *ᵥ u) i =
      (B *ᵥ (faceEquilibrium B J - faceEquilibrium B J')) i.1 := by
    simpa only [survivingMatrix_def, u, Pi.sub_apply] using
      submatrix_mulVec_eq_of_eq_zero B J hdiffJ i
  rw [hsub, Matrix.mulVec_sub, Pi.sub_apply]
  have h1 := one_add_mulVec_faceEquilibrium_eq_zero_of_notMem hunit_J i.2
  by_cases hij : i = ⟨j, hj⟩
  · subst hij
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one]
    linarith
  · have hiJ' : i.1 ∉ J' := by
      intro hm
      rcases Finset.mem_insert.mp hm with rfl | hmem
      · exact hij rfl
      · exact i.2 hmem
    have h2 := one_add_mulVec_faceEquilibrium_eq_zero_of_notMem hunit_J' hiJ'
    simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hij, mul_zero]
    linarith

/-- **Schur-complement quadratic form identity and collision equivalences**: for `j ∉ J`,
`J' = insert j J`, and invertible `survivingMatrix B J`, `survivingMatrix B J'`, the difference
`u = (xJ - xJ')|_{Jᶜ}` satisfies
`u ⬝ᵥ (-survivingMatrix B J) *ᵥ u = (1 + (B *ᵥ xJ') j) * xJ j`, and collision `xJ = xJ'` is
equivalent to `xJ j = 0` and to `1 + (B *ᵥ xJ') j = 0`. -/
theorem dotProduct_neg_survivingMatrix_faceEquilibrium_diff {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J : Finset (Fin np ⊕ Fin na)}
    {j : Fin np ⊕ Fin na} (hj : j ∉ J)
    (hunit_J : IsUnit (survivingMatrix B J))
    (hunit_J' : IsUnit (survivingMatrix B (insert j J))) :
    let J' := insert j J
    let u : {i : Fin np ⊕ Fin na // i ∉ J} → ℝ :=
      fun i ↦ faceEquilibrium B J i.1 - faceEquilibrium B J' i.1
    u ⬝ᵥ (-(survivingMatrix B J)) *ᵥ u =
        (1 + (B *ᵥ faceEquilibrium B J') j) * faceEquilibrium B J j ∧
      (faceEquilibrium B J = faceEquilibrium B J' ↔ faceEquilibrium B J j = 0) ∧
      (faceEquilibrium B J j = 0 ↔ 1 + (B *ᵥ faceEquilibrium B J') j = 0) := by
  intro J' u
  have hmul := faceEquilibrium_diff_mulVec hj hunit_J hunit_J'
  have hxJ'j : faceEquilibrium B J' j = 0 :=
    faceEquilibrium_apply_mem B J' (Finset.mem_insert_self j J)
  have huj : u ⟨j, hj⟩ = faceEquilibrium B J j := by
    simp [u, hxJ'j]
  have hquad : u ⬝ᵥ (-(survivingMatrix B J)) *ᵥ u =
      (1 + (B *ᵥ faceEquilibrium B J') j) * faceEquilibrium B J j := by
    rw [Matrix.neg_mulVec, dotProduct_neg, hmul, dotProduct_smul, smul_eq_mul,
      dotProduct_single, mul_one, huj]
    ring
  have hcoll : faceEquilibrium B J = faceEquilibrium B J' ↔ faceEquilibrium B J j = 0 := by
    refine ⟨fun h ↦ by rw [h, hxJ'j], fun hj0 ↦ ?_⟩
    refine eq_faceEquilibrium_of_isUnit_of_one_add_mulVec_eq_zero hunit_J' ?_ ?_
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hmem
      · exact hj0
      · exact faceEquilibrium_apply_mem B J hmem
    · intro i hi
      exact one_add_mulVec_faceEquilibrium_eq_zero_of_notMem hunit_J
        fun hm ↦ hi (Finset.mem_insert_of_mem hm)
  have hzero : faceEquilibrium B J j = 0 ↔ 1 + (B *ᵥ faceEquilibrium B J') j = 0 := by
    refine ⟨fun hj0 ↦ ?_, fun hg0 ↦ ?_⟩
    · rw [← hcoll.mpr hj0]
      exact one_add_mulVec_faceEquilibrium_eq_zero_of_notMem hunit_J hj
    · have hker : survivingMatrix B J *ᵥ u = 0 := by rw [hmul, hg0, neg_zero, zero_smul]
      let _ : Invertible (survivingMatrix B J) := hunit_J.invertible
      have hu0 : u = 0 := by
        calc u = ((survivingMatrix B J)⁻¹ * survivingMatrix B J) *ᵥ u := by
              rw [Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
          _ = (survivingMatrix B J)⁻¹ *ᵥ (survivingMatrix B J *ᵥ u) :=
              (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [hker, Matrix.mulVec_zero]
      have h0 := congrFun hu0 ⟨j, hj⟩
      rwa [Pi.zero_apply, huj] at h0
  exact ⟨hquad, hcoll, hzero⟩

/-- **Transcritical sign relation under `-B⁺ > 0`**: assuming only `(-survivingMatrix B J).PosDef`
for `j ∉ J`, both `survivingMatrix B J` and `survivingMatrix B (insert j J)` are invertible, and
`faceEquilibrium B J j` and `1 + (B *ᵥ faceEquilibrium B (insert j J)) j` strictly agree in sign
(both `> 0`, both `< 0`, or both `= 0`). -/
theorem transcritical_sign_relation_of_neg_posDef {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J : Finset (Fin np ⊕ Fin na)}
    {j : Fin np ⊕ Fin na} (hj : j ∉ J) (hneg : (-survivingMatrix B J).PosDef) :
    let J' := insert j J
    IsUnit (survivingMatrix B J) ∧
    IsUnit (survivingMatrix B J') ∧
    (0 < faceEquilibrium B J j ↔ 0 < 1 + (B *ᵥ faceEquilibrium B J') j) ∧
    (faceEquilibrium B J j < 0 ↔ 1 + (B *ᵥ faceEquilibrium B J') j < 0) ∧
    (faceEquilibrium B J j = 0 ↔ 1 + (B *ᵥ faceEquilibrium B J') j = 0) := by
  intro J'
  have hunit_J : IsUnit (survivingMatrix B J) := isUnit_of_neg_posDef hneg
  have hneg' : (-survivingMatrix B J').PosDef :=
    neg_survivingMatrix_posDef_of_subset (Finset.subset_insert j J) hneg
  have hunit_J' : IsUnit (survivingMatrix B J') := isUnit_of_neg_posDef hneg'
  obtain ⟨hquad, _, hzero⟩ :=
    dotProduct_neg_survivingMatrix_faceEquilibrium_diff hj hunit_J hunit_J'
  let u : {i : Fin np ⊕ Fin na // i ∉ J} → ℝ :=
    fun i ↦ faceEquilibrium B J i.1 - faceEquilibrium B J' i.1
  have hu_pos_of_ne {hne : faceEquilibrium B J j ≠ 0} :
      0 < (1 + (B *ᵥ faceEquilibrium B J') j) * faceEquilibrium B J j := by
    have hu_ne : u ≠ 0 := fun h0 ↦ hne <| by
      have h := congrFun h0 ⟨j, hj⟩
      simpa [u, faceEquilibrium_apply_mem B J' (Finset.mem_insert_self j J)] using h
    have hp := hneg.dotProduct_mulVec_pos hu_ne
    rw [star_trivial, hquad] at hp
    exact hp
  have hpos_iff : 0 < faceEquilibrium B J j ↔ 0 < 1 + (B *ᵥ faceEquilibrium B J') j := by
    refine ⟨fun hx ↦ ?_, fun hg ↦ ?_⟩
    · have hp : 0 < (1 + (B *ᵥ faceEquilibrium B J') j) * faceEquilibrium B J j :=
        hu_pos_of_ne (hne := hx.ne')
      exact pos_of_mul_pos_left hp hx.le
    · have hne : faceEquilibrium B J j ≠ 0 := fun h0 ↦ hg.ne' (hzero.mp h0)
      have hp : 0 < (1 + (B *ᵥ faceEquilibrium B J') j) * faceEquilibrium B J j :=
        hu_pos_of_ne (hne := hne)
      exact pos_of_mul_pos_right hp hg.le
  have hneg_iff : faceEquilibrium B J j < 0 ↔ 1 + (B *ᵥ faceEquilibrium B J') j < 0 := by
    refine ⟨fun hx ↦ ?_, fun hg ↦ ?_⟩
    · have hp : 0 < (1 + (B *ᵥ faceEquilibrium B J') j) * faceEquilibrium B J j :=
        hu_pos_of_ne (hne := hx.ne)
      nlinarith
    · have hne : faceEquilibrium B J j ≠ 0 := fun h0 ↦ hg.ne (hzero.mp h0)
      have hp : 0 < (1 + (B *ᵥ faceEquilibrium B J') j) * faceEquilibrium B J j :=
        hu_pos_of_ne (hne := hne)
      nlinarith
  exact ⟨hunit_J, hunit_J', hpos_iff, hneg_iff, hzero⟩

private lemma cfcSqrt_posDef_props {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} (hK : K.PosDef) :
    let R := CFC.sqrt K
    R * R = K ∧ Rᵀ = R ∧ R.det ≠ 0 ∧ R * R⁻¹ = 1 ∧ R⁻¹ * R = 1 := by
  intro R
  have hRR : R * R = K := CFC.sqrt_mul_sqrt_self K hK.posSemidef.nonneg
  have hRt : Rᵀ = R := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg K)).isHermitian.eq]
  have hR_det : R.det ≠ 0 := fun h0 ↦ by
    have hp := hK.det_pos
    rw [← hRR, Matrix.det_mul, h0, mul_zero] at hp
    exact lt_irrefl 0 hp
  exact ⟨hRR, hRt, hR_det, Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hR_det),
    Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr hR_det)⟩

private lemma exists_pos_eigenvalue_cfc_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {K : Matrix ι ι ℝ} {d : ι → ℝ} (hK : K.PosDef) (hj : ∃ j : ι, d j < 0) :
    let R := CFC.sqrt K
    let H : Matrix ι ι ℝ := -(R * Matrix.diagonal d * R)
    ∃ hH : H.IsHermitian, ∃ k₀ : ι, 0 < hH.eigenvalues k₀ := by
  intro R H
  obtain ⟨_, hRt, _, hR_inv, _⟩ := cfcSqrt_posDef_props hK
  have hH_symm : H.IsSymm := by
    rw [Matrix.IsSymm]
    dsimp only [H]
    rw [Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.diagonal_transpose, hRt, Matrix.mul_assoc]
  have hH_herm : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH_symm
  obtain ⟨j, hdj⟩ := hj
  let w : ι → ℝ := R⁻¹ *ᵥ Pi.single j (1 : ℝ)
  have hRw : R *ᵥ w = Pi.single j (1 : ℝ) := by
    dsimp only [w]
    rw [Matrix.mulVec_mulVec, hR_inv, Matrix.one_mulVec]
  have hw_pos : 0 < w ⬝ᵥ H *ᵥ w := by
    have hquad : w ⬝ᵥ H *ᵥ w = -((R *ᵥ w) ⬝ᵥ (Matrix.diagonal d *ᵥ (R *ᵥ w))) := by
      calc w ⬝ᵥ (-(R * Matrix.diagonal d * R)) *ᵥ w
          = -(w ⬝ᵥ (R *ᵥ (Matrix.diagonal d *ᵥ (R *ᵥ w)))) := by
            rw [Matrix.neg_mulVec, dotProduct_neg, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        _ = -((w ᵥ* R) ⬝ᵥ (Matrix.diagonal d *ᵥ (R *ᵥ w))) := by rw [Matrix.dotProduct_mulVec]
        _ = -((Rᵀ *ᵥ w) ⬝ᵥ (Matrix.diagonal d *ᵥ (R *ᵥ w))) := by rw [Matrix.mulVec_transpose]
        _ = -((R *ᵥ w) ⬝ᵥ (Matrix.diagonal d *ᵥ (R *ᵥ w))) := by rw [hRt]
    have hdiag : Matrix.diagonal d *ᵥ Pi.single j (1 : ℝ) = d j • Pi.single j (1 : ℝ) := by
      ext k; by_cases hkj : k = j <;> simp [Matrix.mulVec_diagonal, hkj]
    rw [hquad, hRw, hdiag, dotProduct_smul, dotProduct_single]
    simp [hdj]
  refine ⟨hH_herm, ?_⟩
  by_contra hle
  push Not at hle
  have hspec : -H = Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hH_herm.eigenvectorUnitary
      (Matrix.diagonal fun k ↦ -hH_herm.eigenvalues k) := by
    conv_lhs => rw [hH_herm.spectral_theorem]
    rw [← map_neg, Matrix.diagonal_neg]
    simp [RCLike.ofReal_real_eq_id]
  have hneg_psd : (-H).PosSemidef := by
    rw [hspec]
    exact (Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff).mpr
      (Matrix.posSemidef_diagonal_iff.mpr fun k ↦ neg_nonneg.mpr (hle k))
  have hnonneg : 0 ≤ w ⬝ᵥ (-H) *ᵥ w := by simpa using hneg_psd.dotProduct_mulVec_nonneg w
  rw [Matrix.neg_mulVec, dotProduct_neg] at hnonneg
  linarith

/-- **Positive eigenvalue at a negative surviving coordinate**: if `(-survivingMatrix B J).PosDef`
and `∃ j ∉ J, faceEquilibrium B J j < 0`, then the Jacobian at `faceEquilibrium B J` has a strictly
positive real eigenvalue with an eigenvector supported on `{i // i ∉ J}`. -/
theorem exists_pos_eigenvalue_faceEquilibrium_of_neg_coord {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J : Finset (Fin np ⊕ Fin na)}
    (hneg : (-survivingMatrix B J).PosDef)
    (hneg_coord : ∃ j ∉ J, faceEquilibrium B J j < 0) :
    ∃ (lam : ℝ) (v : Fin np ⊕ Fin na → ℝ),
      0 < lam ∧ v ≠ 0 ∧ (∀ i ∈ J, v i = 0) ∧
      Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1) B (faceEquilibrium B J) *ᵥ v =
        lam • v := by
  let S := {i : Fin np ⊕ Fin na // i ∉ J}
  let K : Matrix S S ℝ := -survivingMatrix B J
  let R : Matrix S S ℝ := CFC.sqrt K
  obtain ⟨hRR, _, _, hR_inv, hinv_R⟩ := cfcSqrt_posDef_props hneg
  let xS : S → ℝ := fun i ↦ faceEquilibrium B J i.1
  let H : Matrix S S ℝ := -(R * Matrix.diagonal xS * R)
  obtain ⟨j, hj, hxj⟩ := hneg_coord
  obtain ⟨hH, k₀, hk₀⟩ := exists_pos_eigenvalue_cfc_conj (d := xS) hneg ⟨⟨j, hj⟩, hxj⟩
  let e₀ : S → ℝ := ⇑(hH.eigenvectorBasis k₀)
  have he₀_ne : e₀ ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hH.eigenvectorBasis.orthonormal.ne_zero k₀)
  let vS : S → ℝ := R⁻¹ *ᵥ e₀
  have hvS_ne : vS ≠ 0 := fun h0 ↦ he₀_ne <| by
    have h := congrArg (R *ᵥ ·) h0
    rwa [Matrix.mulVec_mulVec, hR_inv, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  let M : Matrix S S ℝ := Matrix.diagonal xS * survivingMatrix B J
  have hRM : R * M = H * R := by
    have hRR' : R * R = K := hRR
    have hM : M = -(Matrix.diagonal xS * (R * R)) := by
      dsimp only [M]
      rw [show survivingMatrix B J = -K from (neg_neg _).symm, ← hRR', Matrix.mul_neg]
    calc R * M = -(R * (Matrix.diagonal xS * (R * R))) := by rw [hM, Matrix.mul_neg]
      _ = H * R := by simp only [H, Matrix.neg_mul, Matrix.mul_assoc]
  have hMvS : M *ᵥ vS = (hH.eigenvalues k₀) • vS := by
    have hMRinv : M * R⁻¹ = R⁻¹ * H := calc
      M * R⁻¹ = R⁻¹ * (R * M) * R⁻¹ := by rw [← Matrix.mul_assoc, hinv_R, Matrix.one_mul]
      _ = R⁻¹ * (H * R) * R⁻¹ := by rw [hRM]
      _ = R⁻¹ * H := by rw [Matrix.mul_assoc, Matrix.mul_assoc, hR_inv, Matrix.mul_one]
    calc M *ᵥ vS = (M * R⁻¹) *ᵥ e₀ := by rw [Matrix.mulVec_mulVec]
      _ = R⁻¹ *ᵥ (H *ᵥ e₀) := by rw [hMRinv, ← Matrix.mulVec_mulVec]
      _ = R⁻¹ *ᵥ ((hH.eigenvalues k₀) • e₀) := by rw [hH.mulVec_eigenvectorBasis k₀]
      _ = (hH.eigenvalues k₀) • vS := by rw [Matrix.mulVec_smul]
  let v : Fin np ⊕ Fin na → ℝ := fun i ↦ if hi : i ∈ J then 0 else vS ⟨i, hi⟩
  have hvJ : ∀ i ∈ J, v i = 0 := fun i hi ↦ by simp [v, hi]
  have hvS_eq : (fun i : S ↦ v i.1) = vS := by ext i; simp [v, i.2]
  have hv_ne : v ≠ 0 := fun hv0 ↦ hvS_ne <| by rw [← hvS_eq]; ext i; simp [hv0]
  have hunit := isUnit_of_neg_posDef hneg
  refine ⟨hH.eigenvalues k₀, v, hk₀, hv_ne, hvJ, ?_⟩
  ext i
  by_cases hi : i ∈ J
  · rw [Pi.smul_apply, smul_eq_mul, hvJ i hi, mul_zero, Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [Dynamics.lotkaVolterraJacobian_apply, uniformGrowth_apply,
      faceEquilibrium_apply_mem B J hi, zero_mul, zero_add]
    split_ifs with hil
    · rw [← hil, hvJ i hi, mul_zero]
    · exact zero_mul _
  · have hrow : (Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1) B
        (faceEquilibrium B J) *ᵥ v) i = (M *ᵥ vS) ⟨i, hi⟩ := by
      have hg := one_add_mulVec_faceEquilibrium_eq_zero_of_notMem hunit hi
      have hJac : ∀ j, Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1) B
          (faceEquilibrium B J) i j = faceEquilibrium B J i * B i j := fun j ↦ by
        rw [Dynamics.lotkaVolterraJacobian_apply, uniformGrowth_apply]
        split_ifs <;> linarith
      rw [Matrix.mulVec, dotProduct]
      simp_rw [hJac]
      have hsum0 : ∑ l ∈ J, faceEquilibrium B J i * B i l * v l = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by rw [hvJ l hl, mul_zero]
      rw [← Finset.sum_sdiff (Finset.subset_univ J), hsum0, add_zero, Matrix.mulVec, dotProduct]
      symm
      calc (∑ l : S, M ⟨i, hi⟩ l * vS l)
          = ∑ l : S, faceEquilibrium B J i * B i l.1 * v l.1 := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            have hvl : vS l = v l.1 := by rw [← hvS_eq]
            rw [hvl]
            simp [M, Matrix.diagonal_mul, survivingMatrix_apply, xS, mul_assoc]
        _ = ∑ l ∈ Finset.univ \ J, faceEquilibrium B J i * B i l * v l :=
            (Finset.sum_subtype (Finset.univ \ J) (by simp)
              (fun l ↦ faceEquilibrium B J i * B i l * v l)).symm
    rw [hrow, hMvS, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, smul_eq_mul, ← hvS_eq]

/-- **Spectral and nonlinear Lyapunov instability at a negative surviving coordinate**: if
`(-survivingMatrix B J).PosDef` and `∃ j ∉ J, faceEquilibrium B J j < 0`, then the Jacobian at
`faceEquilibrium B J` is not Hurwitz stable and `faceEquilibrium B J` is not nonlinearly
Lyapunov stable (`ODE.IsLyapunovStable`) for the Lotka–Volterra ODE. -/
theorem not_isHurwitzStable_and_not_lyapunovStable_faceEquilibrium_of_neg_coord {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J : Finset (Fin np ⊕ Fin na)}
    (hneg : (-survivingMatrix B J).PosDef)
    (hneg_coord : ∃ j ∉ J, faceEquilibrium B J j < 0) :
    ¬ (Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1) B
        (faceEquilibrium B J)).IsHurwitzStable ∧
      ¬ ODE.IsLyapunovStable (Dynamics.lotkaVolterraField (uniformGrowth np na 1) B)
        (faceEquilibrium B J) := by
  obtain ⟨lam, v, hlam, hv, _, hmv⟩ :=
    exists_pos_eigenvalue_faceEquilibrium_of_neg_coord hneg hneg_coord
  exact Dynamics.not_isHurwitzStable_and_not_isLyapunovStable_of_exists_pos_eigenvalue hlam hv hmv

/-- **Generic transcritical stability exchange**: for `j ∉ J`, `J' = insert j J`, and
`(-survivingMatrix B J).PosDef`:
1. (**Pre-collision**: all surviving coordinates off `J` are positive, and invasion rates on `J`
   are negative) `xJ` is feasible, Hurwitz stable, nonlinearly Lyapunov stable, locally
   asymptotically stable, and locally exponentially attracting, while `xJ'` has positive invasion
   eigenvalue `1 + (B *ᵥ xJ') j > 0` and is neither Hurwitz stable nor Lyapunov stable.
2. (**Collision**: `xJ j = 0`) `xJ = xJ'`, `1 + (B *ᵥ xJ') j = 0`, both Jacobians are singular,
   and neither equilibrium is Hurwitz stable.
3. (**Post-collision**: `xJ j < 0`, surviving coordinates off `J'` are positive, and non-`j`
   invasion rates on `J` are negative) `xJ` is unfeasible with a positive real eigenvalue and is
   neither Hurwitz stable nor Lyapunov stable, while `1 + (B *ᵥ xJ') j < 0` and `xJ'` is feasible,
   Hurwitz stable, nonlinearly Lyapunov stable, locally asymptotically stable, and locally
   exponentially attracting. -/
theorem generic_transcritical_exchange_of_neg_posDef {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J : Finset (Fin np ⊕ Fin na)}
    {j : Fin np ⊕ Fin na} (hj : j ∉ J) (hneg : (-survivingMatrix B J).PosDef) :
    let J' := insert j J
    let r := uniformGrowth np na 1
    let xJ := faceEquilibrium B J
    let xJ' := faceEquilibrium B J'
    (IsUnit (survivingMatrix B J) ∧ IsUnit (survivingMatrix B J')) ∧
    ((((∀ i ∉ J, 0 < xJ i) ∧ (∀ i ∈ J, 1 + (B *ᵥ xJ) i < 0)) →
      Dynamics.IsLotkaVolterraEquilibrium r B xJ ∧
      (Dynamics.lotkaVolterraJacobian r B xJ).IsHurwitzStable ∧
      ODE.IsLyapunovStable (Dynamics.lotkaVolterraField r B) xJ ∧
      ODE.IsLocallyAsymptoticallyStable (Dynamics.lotkaVolterraField r B) xJ ∧
      (∀ ρ > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) ρ, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ y : ℝ → Fin np ⊕ Fin na → ℝ, ContinuousOn y (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt y (Dynamics.lotkaVolterraField r B (y t)) (Set.Ici 0) t) →
          ‖y 0 - xJ‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖y t - xJ‖ < ρ ∧
            ‖y t - xJ‖ ≤ K * Real.exp (-α * t) * ‖y 0 - xJ‖) ∧
      0 < 1 + (B *ᵥ xJ') j ∧
      (∃ v ≠ (0 : Fin np ⊕ Fin na → ℝ),
        Dynamics.lotkaVolterraJacobian r B xJ' *ᵥ v = (1 + (B *ᵥ xJ') j) • v) ∧
      ¬ (Dynamics.lotkaVolterraJacobian r B xJ').IsHurwitzStable ∧
      ¬ ODE.IsLyapunovStable (Dynamics.lotkaVolterraField r B) xJ') ∧
    (xJ j = 0 →
      xJ = xJ' ∧ 1 + (B *ᵥ xJ') j = 0 ∧
      (Dynamics.lotkaVolterraJacobian r B xJ).det = 0 ∧
      (Dynamics.lotkaVolterraJacobian r B xJ').det = 0 ∧
      ¬ (Dynamics.lotkaVolterraJacobian r B xJ).IsHurwitzStable ∧
      ¬ (Dynamics.lotkaVolterraJacobian r B xJ').IsHurwitzStable) ∧
    ((xJ j < 0 ∧ (∀ i ∉ J', 0 < xJ' i) ∧ (∀ i ∈ J, 1 + (B *ᵥ xJ') i < 0)) →
      (∃ lam > (0 : ℝ), ∃ v ≠ (0 : Fin np ⊕ Fin na → ℝ),
        Dynamics.lotkaVolterraJacobian r B xJ *ᵥ v = lam • v) ∧
      ¬ (Dynamics.lotkaVolterraJacobian r B xJ).IsHurwitzStable ∧
      ¬ ODE.IsLyapunovStable (Dynamics.lotkaVolterraField r B) xJ ∧
      1 + (B *ᵥ xJ') j < 0 ∧
      Dynamics.IsLotkaVolterraEquilibrium r B xJ' ∧
      (Dynamics.lotkaVolterraJacobian r B xJ').IsHurwitzStable ∧
      ODE.IsLyapunovStable (Dynamics.lotkaVolterraField r B) xJ' ∧
      ODE.IsLocallyAsymptoticallyStable (Dynamics.lotkaVolterraField r B) xJ' ∧
      ∀ ρ > (0 : ℝ), ∃ δ ∈ Set.Ioo (0 : ℝ) ρ, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ y : ℝ → Fin np ⊕ Fin na → ℝ, ContinuousOn y (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt y (Dynamics.lotkaVolterraField r B (y t)) (Set.Ici 0) t) →
          ‖y 0 - xJ'‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖y t - xJ'‖ < ρ ∧
            ‖y t - xJ'‖ ≤ K * Real.exp (-α * t) * ‖y 0 - xJ'‖)) := by
  intro J' r xJ xJ'
  obtain ⟨hunit_J, hunit_J', hpos_iff, hneg_iff, hzero_iff⟩ :=
    transcritical_sign_relation_of_neg_posDef hj hneg
  obtain ⟨_, hcoll, _⟩ :=
    dotProduct_neg_survivingMatrix_faceEquilibrium_diff hj hunit_J hunit_J'
  have hneg' : (-survivingMatrix B J').PosDef :=
    neg_survivingMatrix_posDef_of_subset (Finset.subset_insert j J) hneg
  refine ⟨⟨hunit_J, hunit_J'⟩, ?_, ?_, ?_⟩
  · rintro ⟨hxS, hgJ⟩
    have hxj_pos : 0 < xJ j := hxS j hj
    obtain ⟨_, heq, hJac, hLya, hLoc, hexp⟩ :=
      localStability_faceEquilibrium_of_neg_posDef hneg hxS hgJ
    have hg'_pos : 0 < 1 + (B *ᵥ xJ') j := hpos_iff.mp hxj_pos
    have hxJ'_j : xJ' j = 0 := faceEquilibrium_apply_mem B J' (Finset.mem_insert_self j J)
    obtain ⟨v, hv, hmv⟩ :=
      Dynamics.exists_rightEigenvector_lotkaVolterraJacobian_of_extinct r B hxJ'_j
    have hmv' : Dynamics.lotkaVolterraJacobian r B xJ' *ᵥ v = (1 + (B *ᵥ xJ') j) • v := by
      simpa only [r, uniformGrowth_apply] using hmv
    obtain ⟨hnHurw, hnLya⟩ :=
      Dynamics.not_isHurwitzStable_and_not_lyapunovStable_of_extinct_pos_growth (r := r) (C := B)
        hxJ'_j (by simpa only [r, uniformGrowth_apply] using hg'_pos)
    exact ⟨heq, hJac, hLya, hLoc, hexp, hg'_pos, ⟨v, hv, hmv'⟩, hnHurw, hnLya⟩
  · intro hxj0
    have hxy : xJ = xJ' := hcoll.mpr hxj0
    have hg0 : 1 + (B *ᵥ xJ') j = 0 := hzero_iff.mp hxj0
    have hdetJ : (Dynamics.lotkaVolterraJacobian r B xJ).det = 0 :=
      (det_lvNetJacobian_faceEquilibrium_eq_zero_iff hunit_J).mpr (Or.inr ⟨j, hj, hxj0⟩)
    have hdetJ' : (Dynamics.lotkaVolterraJacobian r B xJ').det = 0 := by rw [← hxy]; exact hdetJ
    have hnHJ : ¬ (Dynamics.lotkaVolterraJacobian r B xJ).IsHurwitzStable := fun h ↦ by
      obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetJ
      rw [Matrix.isHurwitzStable_iff_forall_eigenvector] at h
      let vc : Fin np ⊕ Fin na → ℂ := fun i ↦ (v i : ℂ)
      have hvc : vc ≠ 0 := fun h0 ↦ hv (funext fun i ↦ Complex.ofReal_injective (congrFun h0 i))
      have hmvc : ((Dynamics.lotkaVolterraJacobian r B xJ).map (algebraMap ℝ ℂ)) *ᵥ vc =
          (0 : ℂ) • vc := by
        ext i
        simpa [vc, Matrix.mulVec, dotProduct, Complex.coe_algebraMap] using
          congrArg (fun t : ℝ ↦ (t : ℂ)) (congrFun hmv i)
      have hre := h (0 : ℂ) vc hvc hmvc
      simp at hre
    have hnHJ' : ¬ (Dynamics.lotkaVolterraJacobian r B xJ').IsHurwitzStable := by
      rw [← hxy]; exact hnHJ
    exact ⟨hxy, hg0, hdetJ, hdetJ', hnHJ, hnHJ'⟩
  · rintro ⟨hxj_neg, hxS', hgJ⟩
    have hg'_neg : 1 + (B *ᵥ xJ') j < 0 := hneg_iff.mp hxj_neg
    have hgJ' : ∀ i ∈ J', 1 + (B *ᵥ xJ') i < 0 := fun i hi ↦ by
      rcases Finset.mem_insert.mp hi with rfl | hm
      · exact hg'_neg
      · exact hgJ i hm
    obtain ⟨lam, v, hlam, hv, _, hmv⟩ :=
      exists_pos_eigenvalue_faceEquilibrium_of_neg_coord hneg ⟨j, hj, hxj_neg⟩
    obtain ⟨hnHJ, hnLJ⟩ :=
      not_isHurwitzStable_and_not_lyapunovStable_faceEquilibrium_of_neg_coord
        hneg ⟨j, hj, hxj_neg⟩
    obtain ⟨_, heq', hJac', hLya', hLoc', hexp'⟩ :=
      localStability_faceEquilibrium_of_neg_posDef hneg' hxS' hgJ'
    exact ⟨⟨lam, hlam, v, hv, hmv⟩, hnHJ, hnLJ, hg'_neg, heq', hJac', hLya', hLoc', hexp'⟩

end Transcritical

/-! ### 3. Permutation Equivariance and Simultaneous Extinction -/

section Equivariance

private lemma swap_inl_apply_inl {np na : ℕ} (p₁ p₂ p : Fin np) :
    Equiv.swap (Sum.inl p₁ : Fin np ⊕ Fin na) (Sum.inl p₂) (Sum.inl p) =
      Sum.inl (Equiv.swap p₁ p₂ p) := by
  by_cases hp1 : p = p₁ <;> by_cases hp2 : p = p₂ <;> simp [Equiv.swap_apply_def, hp1, hp2]

private lemma swap_inl_apply_inr {np na : ℕ} (p₁ p₂ : Fin np) (a : Fin na) :
    Equiv.swap (Sum.inl p₁ : Fin np ⊕ Fin na) (Sum.inl p₂) (Sum.inr a) = Sum.inr a :=
  Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

private lemma swap_inr_apply_inr {np na : ℕ} (a₁ a₂ a : Fin na) :
    Equiv.swap (Sum.inr a₁ : Fin np ⊕ Fin na) (Sum.inr a₂) (Sum.inr a) =
      Sum.inr (Equiv.swap a₁ a₂ a) := by
  by_cases ha1 : a = a₁ <;> by_cases ha2 : a = a₂ <;> simp [Equiv.swap_apply_def, ha1, ha2]

private lemma swap_inr_apply_inl {np na : ℕ} (a₁ a₂ : Fin na) (p : Fin np) :
    Equiv.swap (Sum.inr a₁ : Fin np ⊕ Fin na) (Sum.inr a₂) (Sum.inl p) = Sum.inl p :=
  Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)

private lemma matrix_swap_row_eq {np na : ℕ} {A : Matrix (Fin np) (Fin na) ℝ} {p₁ p₂ : Fin np}
    (hp : ∀ j : Fin na, A p₁ j = A p₂ j) (p : Fin np) (j : Fin na) :
    A (Equiv.swap p₁ p₂ p) j = A p j := by
  by_cases hp1 : p = p₁ <;> by_cases hp2 : p = p₂ <;> simp [Equiv.swap_apply_def, hp1, hp2, hp j]

private lemma matrix_swap_col_eq {np na : ℕ} {A : Matrix (Fin np) (Fin na) ℝ} {a₁ a₂ : Fin na}
    (ha : ∀ i : Fin np, A i a₁ = A i a₂) (i : Fin np) (a : Fin na) :
    A i (Equiv.swap a₁ a₂ a) = A i a := by
  by_cases ha1 : a = a₁ <;> by_cases ha2 : a = a₂ <;> simp [Equiv.swap_apply_def, ha1, ha2, ha i]

/-- **Plant-swap equivariance of `bipartiteInteractionMatrix`**: if plants `p₁` and `p₂` share
identical mutualistic partner couplings (`∀ j, A p₁ j = A p₂ j`), then swapping `Sum.inl p₁`
and `Sum.inl p₂` preserves `bipartiteInteractionMatrix A c m` entrywise. -/
theorem bipartiteInteractionMatrix_comp_swap_inl {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ)
    (c m : ℝ) {p₁ p₂ : Fin np} (hp : ∀ j : Fin na, A p₁ j = A p₂ j)
    (i j : Fin np ⊕ Fin na) :
    bipartiteInteractionMatrix A c m
        (Equiv.swap (Sum.inl p₁) (Sum.inl p₂) i)
        (Equiv.swap (Sum.inl p₁) (Sum.inl p₂) j) =
      bipartiteInteractionMatrix A c m i j := by
  rcases i with p | a <;> rcases j with q | b
  · rw [swap_inl_apply_inl, swap_inl_apply_inl]
    by_cases hpq : p = q
    · subst hpq; simp
    · rw [bipartiteInteractionMatrix_inl_inl_of_ne _ _ _ ((Equiv.swap p₁ p₂).injective.ne hpq),
        bipartiteInteractionMatrix_inl_inl_of_ne _ _ _ hpq]
  · rw [swap_inl_apply_inl, swap_inl_apply_inr, bipartiteInteractionMatrix_inl_inr,
      bipartiteInteractionMatrix_inl_inr, matrix_swap_row_eq hp]
  · rw [swap_inl_apply_inr, swap_inl_apply_inl, bipartiteInteractionMatrix_inr_inl,
      bipartiteInteractionMatrix_inr_inl, matrix_swap_row_eq hp]
  · rw [swap_inl_apply_inr, swap_inl_apply_inr]

/-- **Animal-swap equivariance of `bipartiteInteractionMatrix`**: if animals `a₁` and `a₂` share
identical mutualistic partner couplings (`∀ i, A i a₁ = A i a₂`), then swapping `Sum.inr a₁`
and `Sum.inr a₂` preserves `bipartiteInteractionMatrix A c m` entrywise. -/
theorem bipartiteInteractionMatrix_comp_swap_inr {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ)
    (c m : ℝ) {a₁ a₂ : Fin na} (ha : ∀ i : Fin np, A i a₁ = A i a₂)
    (i j : Fin np ⊕ Fin na) :
    bipartiteInteractionMatrix A c m
        (Equiv.swap (Sum.inr a₁) (Sum.inr a₂) i)
        (Equiv.swap (Sum.inr a₁) (Sum.inr a₂) j) =
      bipartiteInteractionMatrix A c m i j := by
  rcases i with p | a <;> rcases j with q | b
  · rw [swap_inr_apply_inl, swap_inr_apply_inl]
  · rw [swap_inr_apply_inl, swap_inr_apply_inr, bipartiteInteractionMatrix_inl_inr,
      bipartiteInteractionMatrix_inl_inr, matrix_swap_col_eq ha]
  · rw [swap_inr_apply_inr, swap_inr_apply_inl, bipartiteInteractionMatrix_inr_inl,
      bipartiteInteractionMatrix_inr_inl, matrix_swap_col_eq ha]
  · rw [swap_inr_apply_inr, swap_inr_apply_inr]
    by_cases hab : a = b
    · subst hab; simp
    · rw [bipartiteInteractionMatrix_inr_inr_of_ne _ _ _ ((Equiv.swap a₁ a₂).injective.ne hab),
        bipartiteInteractionMatrix_inr_inr_of_ne _ _ _ hab]

/-- **Plant-swap equivariance of the network Lotka–Volterra vector field `lvNetField`**. -/
theorem lvNetField_comp_swap_inl {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ) (c m α : ℝ)
    {p₁ p₂ : Fin np} (hp : ∀ j : Fin na, A p₁ j = A p₂ j)
    (x : Fin np ⊕ Fin na → ℝ) (i : Fin np ⊕ Fin na) :
    lvNetField A c m α (fun k ↦ x (Equiv.swap (Sum.inl p₁) (Sum.inl p₂) k)) i =
      lvNetField A c m α x (Equiv.swap (Sum.inl p₁) (Sum.inl p₂) i) := by
  simpa only [lvNetField_def] using
    Dynamics.lotkaVolterraField_comp_perm (Equiv.swap (Sum.inl p₁) (Sum.inl p₂))
      (fun _ ↦ rfl) (bipartiteInteractionMatrix_comp_swap_inl A c m hp) x i

/-- **Animal-swap equivariance of the network Lotka–Volterra vector field `lvNetField`**. -/
theorem lvNetField_comp_swap_inr {np na : ℕ} (A : Matrix (Fin np) (Fin na) ℝ) (c m α : ℝ)
    {a₁ a₂ : Fin na} (ha : ∀ i : Fin np, A i a₁ = A i a₂)
    (x : Fin np ⊕ Fin na → ℝ) (i : Fin np ⊕ Fin na) :
    lvNetField A c m α (fun k ↦ x (Equiv.swap (Sum.inr a₁) (Sum.inr a₂) k)) i =
      lvNetField A c m α x (Equiv.swap (Sum.inr a₁) (Sum.inr a₂) i) := by
  simpa only [lvNetField_def] using
    Dynamics.lotkaVolterraField_comp_perm (Equiv.swap (Sum.inr a₁) (Sum.inr a₂))
      (fun _ ↦ rfl) (bipartiteInteractionMatrix_comp_swap_inr A c m ha) x i

/-- **Symmetry-induced coordinate equality and simultaneous extinction**: if `Disjoint J K`,
`survivingMatrix B J` is invertible, and swaps on `K` preserve `B` on `{i | i ∉ J}`, then:
1. all coordinates of `faceEquilibrium B J` on `K` are equal;
2. if one species `k₀ ∈ K` vanishes (`faceEquilibrium B J k₀ = 0`), then every `k ∈ K` vanishes
   simultaneously, `faceEquilibrium B (J ∪ L) = faceEquilibrium B J` for every `L ⊆ K` with
   invertible `survivingMatrix B (J ∪ L)`, and `X ^ K.card` divides the Jacobian `charpoly`. -/
theorem faceEquilibrium_eq_on_equivariant_set {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J K : Finset (Fin np ⊕ Fin na)}
    (hJK : Disjoint J K) (hunit_J : IsUnit (survivingMatrix B J))
    (hB_swap : ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ i ∉ J, ∀ i' ∉ J,
      B (Equiv.swap k₁ k₂ i) (Equiv.swap k₁ k₂ i') = B i i') :
    (∀ k₁ ∈ K, ∀ k₂ ∈ K, faceEquilibrium B J k₁ = faceEquilibrium B J k₂) ∧
    ((∃ k₀ ∈ K, faceEquilibrium B J k₀ = 0) →
      (∀ k ∈ K, faceEquilibrium B J k = 0) ∧
      (∀ L ∈ K.powerset, IsUnit (survivingMatrix B (J ∪ L)) →
        faceEquilibrium B (J ∪ L) = faceEquilibrium B J) ∧
      Polynomial.X ^ K.card ∣
        (Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1) B
          (faceEquilibrium B J)).charpoly) := by
  have heq_K : ∀ k₁ ∈ K, ∀ k₂ ∈ K, faceEquilibrium B J k₁ = faceEquilibrium B J k₂ := by
    intro k₁ hk₁ k₂ hk₂
    let σ := Equiv.swap k₁ k₂
    have hk₁J : k₁ ∉ J := Finset.disjoint_right.mp hJK hk₁
    have hk₂J : k₂ ∉ J := Finset.disjoint_right.mp hJK hk₂
    have hmem_J : ∀ i, σ i ∈ J ↔ i ∈ J := fun i ↦ by
      by_cases h1 : i = k₁
      · subst h1; simp [σ, hk₁J, hk₂J]
      · by_cases h2 : i = k₂
        · subst h2; simp [σ, hk₁J, hk₂J]
        · simp [σ, Equiv.swap_apply_of_ne_of_ne h1 h2]
    let y : Fin np ⊕ Fin na → ℝ := fun i ↦ faceEquilibrium B J (σ i)
    have hyJ : ∀ i ∈ J, y i = 0 := fun i hi ↦
      faceEquilibrium_apply_mem B J ((hmem_J i).mpr hi)
    have hy_eq : y = faceEquilibrium B J := by
      refine eq_faceEquilibrium_of_isUnit_of_one_add_mulVec_eq_zero hunit_J hyJ fun i hi ↦ ?_
      have hσi : σ i ∉ J := fun hm ↦ hi ((hmem_J i).mp hm)
      have hsum : (B *ᵥ y) i = (B *ᵥ faceEquilibrium B J) (σ i) := by
        rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
        have h0_l : ∑ j ∈ J, B i j * y j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by rw [hyJ j hj, mul_zero]
        have h0_r : ∑ j ∈ J, B (σ i) j * faceEquilibrium B J j = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by rw [faceEquilibrium_apply_mem B J hj, mul_zero]
        rw [← Finset.sum_sdiff (Finset.subset_univ J), h0_l, add_zero]
        rw [← Finset.sum_sdiff (Finset.subset_univ J), h0_r, add_zero]
        have hswap_sum : ∑ j ∈ Finset.univ \ J, B i j * y j =
            ∑ j ∈ Finset.univ \ J, B (σ i) (σ j) * faceEquilibrium B J (σ j) :=
          Finset.sum_congr rfl fun j hj ↦ by
            have hjJ : j ∉ J := (Finset.mem_sdiff.mp hj).2
            rw [hB_swap k₁ hk₁ k₂ hk₂ i hi j hjJ]
        rw [hswap_sum]
        refine Finset.sum_bij (fun j _ ↦ σ j) ?_ ?_ ?_ fun _ _ ↦ rfl
        · intro j hj
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦
            (Finset.mem_sdiff.mp hj).2 ((hmem_J j).mp hm)⟩
        · intro a _ b _ h; exact σ.injective h
        · intro b hb
          refine ⟨σ b, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ ?_⟩, ?_⟩
          · exact (Finset.mem_sdiff.mp hb).2 ((hmem_J b).mp hm)
          · simp [σ]
      rw [hsum]
      exact one_add_mulVec_faceEquilibrium_eq_zero_of_notMem hunit_J hσi
    calc faceEquilibrium B J k₁ = faceEquilibrium B J (σ k₂) := by simp [σ]
      _ = y k₂ := rfl
      _ = faceEquilibrium B J k₂ := by rw [hy_eq]
  refine ⟨heq_K, ?_⟩
  rintro ⟨k₀, hk₀, hxk₀⟩
  have hzero_K : ∀ k ∈ K, faceEquilibrium B J k = 0 := fun k hk ↦
    (heq_K k hk k₀ hk₀).trans hxk₀
  have hcollapse : ∀ L ∈ K.powerset, IsUnit (survivingMatrix B (J ∪ L)) →
      faceEquilibrium B (J ∪ L) = faceEquilibrium B J := by
    intro L hL hunit_JL
    have hLK : L ⊆ K := Finset.mem_powerset.mp hL
    refine (eq_faceEquilibrium_of_isUnit_of_one_add_mulVec_eq_zero hunit_JL ?_ ?_).symm
    · intro i hi
      rcases Finset.mem_union.mp hi with hiJ | hiL
      · exact faceEquilibrium_apply_mem B J hiJ
      · exact hzero_K i (hLK hiL)
    · intro i hi
      exact one_add_mulVec_faceEquilibrium_eq_zero_of_notMem hunit_J
        fun hm ↦ hi (Finset.mem_union_left L hm)
  let S := {i : Fin np ⊕ Fin na // i ∉ J}
  let M : Matrix S S ℝ :=
    Matrix.diagonal (fun i : S ↦ faceEquilibrium B J i.1) * survivingMatrix B J
  have hM_dvd : M.charpoly ∣
      (Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1) B
        (faceEquilibrium B J)).charpoly := by
    rw [charpoly_lvNetJacobian_faceEquilibrium hunit_J]
    exact dvd_mul_left _ _
  let e : {i : S // i.1 ∈ K} ⊕ {i : S // i.1 ∉ K} ≃ S :=
    Equiv.sumCompl (fun i : S ↦ i.1 ∈ K)
  let B₂₁ : Matrix {i : S // i.1 ∉ K} {i : S // i.1 ∈ K} ℝ := fun i j ↦ M i.1 j.1
  let B₂₂ : Matrix {i : S // i.1 ∉ K} {i : S // i.1 ∉ K} ℝ := fun i j ↦ M i.1 j.1
  have hM_block : Matrix.reindex e.symm e.symm M = Matrix.fromBlocks 0 0 B₂₁ B₂₂ := by
    ext (i | i) (j | j)
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₁, Matrix.zero_apply, e, Equiv.sumCompl_apply_inl]
      simp [M, Matrix.diagonal_mul, hzero_K i.1.1 i.2]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, e, Equiv.sumCompl_apply_inl,
        Equiv.sumCompl_apply_inr]
      simp [M, Matrix.diagonal_mul, hzero_K i.1.1 i.2]
    · rfl
    · rfl
  have hM_char : M.charpoly =
      Polynomial.X ^ Fintype.card {i : S // i.1 ∈ K} * B₂₂.charpoly := by
    rw [← Matrix.charpoly_reindex e.symm M, hM_block, Matrix.charpoly_fromBlocks_zero₁₂,
      Matrix.charpoly_zero]
  let eK : K ≃ {i : S // i.1 ∈ K} :=
    { toFun := fun k ↦ ⟨⟨k.1, Finset.disjoint_right.mp hJK k.2⟩, k.2⟩
      invFun := fun i ↦ ⟨i.1.1, i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : Fintype.card {i : S // i.1 ∈ K} = K.card :=
    (Fintype.card_congr eK).symm.trans (Fintype.card_coe K)
  have hX_dvd : Polynomial.X ^ K.card ∣ M.charpoly := by
    rw [hM_char, hcard]
    exact dvd_mul_right _ _
  exact ⟨hzero_K, hcollapse, hX_dvd.trans hM_dvd⟩

/-- **Simultaneous collapse under `-survivingMatrix B J > 0`**: drops the `IsUnit` hypotheses on
`J` and all `J ∪ L` (`L ⊆ K`) in `faceEquilibrium_eq_on_equivariant_set` by inheriting positive
definiteness on principal submatrices. -/
theorem faceEquilibrium_eq_on_equivariant_set_of_neg_posDef {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J K : Finset (Fin np ⊕ Fin na)}
    (hJK : Disjoint J K) (hneg : (-survivingMatrix B J).PosDef)
    (hB_swap : ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ i ∉ J, ∀ i' ∉ J,
      B (Equiv.swap k₁ k₂ i) (Equiv.swap k₁ k₂ i') = B i i') :
    (∀ k₁ ∈ K, ∀ k₂ ∈ K, faceEquilibrium B J k₁ = faceEquilibrium B J k₂) ∧
    ((∃ k₀ ∈ K, faceEquilibrium B J k₀ = 0) →
      (∀ k ∈ K, faceEquilibrium B J k = 0) ∧
      (∀ L ∈ K.powerset, IsUnit (survivingMatrix B (J ∪ L)) ∧
        faceEquilibrium B (J ∪ L) = faceEquilibrium B J) ∧
      Polynomial.X ^ K.card ∣
        (Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1) B
          (faceEquilibrium B J)).charpoly) := by
  have hunit_J : IsUnit (survivingMatrix B J) := isUnit_of_neg_posDef hneg
  obtain ⟨heq, hcoll⟩ := faceEquilibrium_eq_on_equivariant_set hJK hunit_J hB_swap
  refine ⟨heq, fun hex ↦ ?_⟩
  obtain ⟨hzero_K, hsub, hXdvd⟩ := hcoll hex
  refine ⟨hzero_K, fun L hL ↦ ?_, hXdvd⟩
  have hunit_JL : IsUnit (survivingMatrix B (J ∪ L)) :=
    isUnit_of_neg_posDef (neg_survivingMatrix_posDef_of_subset Finset.subset_union_left hneg)
  exact ⟨hunit_JL, hsub L hL hunit_JL⟩

/-- **Degenerate extinct-eigenvalue multiplicity**: at `J ∪ K`, if `survivingMatrix B (J ∪ K)`
is invertible and every `k ∈ K` has identical couplings `B k i` to all `i ∉ J ∪ K`, then all
extinct invasion rates `1 + (B *ᵥ faceEquilibrium B (J ∪ K)) k` agree across `k ∈ K` (`= γ`)
and `(X - C γ) ^ K.card` divides the Jacobian characteristic polynomial. -/
theorem extinct_charpoly_multiplicity_of_equivariant {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J K : Finset (Fin np ⊕ Fin na)}
    (hunit : IsUnit (survivingMatrix B (J ∪ K)))
    (hcoup : ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ i ∉ J ∪ K, B k₁ i = B k₂ i) :
    ∃ γ : ℝ,
      (∀ k ∈ K, 1 + (B *ᵥ faceEquilibrium B (J ∪ K)) k = γ) ∧
      (Polynomial.X - Polynomial.C γ) ^ K.card ∣
        (Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1) B
          (faceEquilibrium B (J ∪ K))).charpoly := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨k₀, hk₀⟩
  · exact ⟨0, fun _ hk ↦ (Finset.notMem_empty _ hk).elim, by simp⟩
  let J' := J ∪ K
  let γ : ℝ := 1 + (B *ᵥ faceEquilibrium B J') k₀
  have hagree : ∀ k ∈ K, 1 + (B *ᵥ faceEquilibrium B J') k = γ := fun k hk ↦ by
    have hmul : (B *ᵥ faceEquilibrium B J') k = (B *ᵥ faceEquilibrium B J') k₀ := by
      rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
      have h0₁ : ∑ i ∈ J', B k i * faceEquilibrium B J' i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [faceEquilibrium_apply_mem B J' hi, mul_zero]
      have h0₂ : ∑ i ∈ J', B k₀ i * faceEquilibrium B J' i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by rw [faceEquilibrium_apply_mem B J' hi, mul_zero]
      rw [← Finset.sum_sdiff (Finset.subset_univ J'), h0₁, add_zero]
      rw [← Finset.sum_sdiff (Finset.subset_univ J'), h0₂, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [hcoup k hk k₀ hk₀ i (Finset.mem_sdiff.mp hi).2]
    dsimp only [γ]
    rw [hmul]
  refine ⟨γ, hagree, ?_⟩
  have hsplit := charpoly_lvNetJacobian_faceEquilibrium hunit
  let SK : Finset {i : Fin np ⊕ Fin na // i ∈ J'} := Finset.univ.filter fun i ↦ i.1 ∈ K
  have hprod_dvd : (∏ i ∈ SK,
      (Polynomial.X - Polynomial.C (1 + (B *ᵥ faceEquilibrium B J') i.1))) ∣
      (∏ i : {i : Fin np ⊕ Fin na // i ∈ J'},
        (Polynomial.X - Polynomial.C (1 + (B *ᵥ faceEquilibrium B J') i.1))) :=
    Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ SK)
  have hprod_eq : (∏ i ∈ SK,
      (Polynomial.X - Polynomial.C (1 + (B *ᵥ faceEquilibrium B J') i.1))) =
      (Polynomial.X - Polynomial.C γ) ^ K.card := by
    have hcongr : (∏ i ∈ SK,
        (Polynomial.X - Polynomial.C (1 + (B *ᵥ faceEquilibrium B J') i.1))) =
        ∏ _i ∈ SK, (Polynomial.X - Polynomial.C γ) :=
      Finset.prod_congr rfl fun i hi ↦ by
        rw [hagree i.1 (Finset.mem_filter.mp hi).2]
    rw [hcongr, Finset.prod_const]
    congr 1
    let eK : K ≃ SK :=
      { toFun := fun k ↦
          ⟨⟨k.1, Finset.mem_union_right J k.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩⟩
        invFun := fun i ↦ ⟨i.1.1, (Finset.mem_filter.mp i.2).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (Fintype.card_coe SK).symm.trans ((Fintype.card_congr eK).symm.trans (Fintype.card_coe K))
  rw [hsplit]
  exact hprod_eq ▸ hprod_dvd.trans (dvd_mul_right _ _)

/-- Swap-equivariance specialization of `extinct_charpoly_multiplicity_of_equivariant`. -/
theorem extinct_charpoly_multiplicity_of_swap_equivariant {np na : ℕ}
    {B : Matrix (Fin np ⊕ Fin na) (Fin np ⊕ Fin na) ℝ} {J K : Finset (Fin np ⊕ Fin na)}
    (hJK : Disjoint J K) (hunit : IsUnit (survivingMatrix B (J ∪ K)))
    (hB_swap : ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ i ∉ J, ∀ i' ∉ J,
      B (Equiv.swap k₁ k₂ i) (Equiv.swap k₁ k₂ i') = B i i') :
    ∃ γ : ℝ,
      (∀ k ∈ K, 1 + (B *ᵥ faceEquilibrium B (J ∪ K)) k = γ) ∧
      (Polynomial.X - Polynomial.C γ) ^ K.card ∣
        (Dynamics.lotkaVolterraJacobian (uniformGrowth np na 1) B
          (faceEquilibrium B (J ∪ K))).charpoly := by
  refine extinct_charpoly_multiplicity_of_equivariant hunit fun k₁ hk₁ k₂ hk₂ i hi ↦ ?_
  have hk₁J : k₁ ∉ J := Finset.disjoint_right.mp hJK hk₁
  have hiJ : i ∉ J := fun hm ↦ hi (Finset.mem_union_left K hm)
  have hiK : i ∉ K := fun hm ↦ hi (Finset.mem_union_right J hm)
  have h1 : Equiv.swap k₁ k₂ k₁ = k₂ := Equiv.swap_apply_left k₁ k₂
  have h2 : Equiv.swap k₁ k₂ i = i :=
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hiK (h ▸ hk₁)) (fun h ↦ hiK (h ▸ hk₂))
  simpa only [h1, h2] using (hB_swap k₁ hk₁ k₂ hk₂ k₁ hk₁J i hiJ).symm

end Equivariance

end Papers.arxiv_2406_06897
