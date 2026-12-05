module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustav Eriksson, "Efficient discretization
   of the Laplacian on complex geometries", arXiv:2404.09050, https://arxiv.org/abs/2404.09050.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.ContinuousSBP.WaveStability
public import Papers.arxiv_2404_09050.MultiBlock

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Semi-Discrete Acoustic Wave Equation Stability (Section 4)

Formalization of Section 4 of Gustav Eriksson, *Efficient discretization of the Laplacian on
complex geometries* (`arXiv:2404.09050`, 2024):

- Penalty operators `satNeumann`, `satOutflowA`, `satOutflowB` (eq. `41`),
  semi-discrete system matrices `paperWaveA`, `paperWaveB` (eq. `40`), discrete point-source
  vector `diracSource` (eq. `44`) and forcing `paperWaveF` (`(u, d_s)_{H_Ω} = u i_s`).
- Repaired Lemma 2 (`paperWave_hasDerivAt_energy`, `paperWave_energy_antitone`,
  `paperWave_eq_zero_of_zero_init`, `paperWave_constraint_invariance`): for any conforming
  two-block domain `D`, any full-row-rank boundary constraint matrix `L` enforcing
  `e_{∂Ω₁} w = 0` on `ker L`, and wave speed `c ≥ 0`, the semi-discrete energy
  `‖v'(t)‖_{H_Ω}² + c² ‖D_x⁺ E P v(t)‖_{H_Ω⁺}² + c² ‖D_y⁺ E P v(t)‖_{H_Ω⁺}²` satisfies
  `d/dt E(t) = -2 c ‖e_{∂Ω₃} P v'(t)‖_{H_{∂Ω₃}}² ≤ 0`.

## Main declarations

- `Papers.arxiv_2404_09050`: `satNeumann`, `satOutflowA`, `satOutflowB`, `paperWaveA`,
  `paperWaveB`, `diracSource`, `sbpInner_diracSource`, `paperWaveF`, `paperWaveEnergy`,
  `paperWave_constraint_invariance`, `paperWave_hasDerivAt_energy`,
  `paperWave_energy_antitone`, `paperWave_eq_zero_of_zero_init`.

## Source correspondence

- `report.tex` (Section 4, `arXiv:2404.09050v1`):
  eqs. `(39)–(47)`, Lemma `2`.

## Formalization Notes

- In `arXiv:2404.09050v1` eqs. `(42)–(43)`, setting `L = e_{∂Ω₁}` repeats the north interface
  node row and makes `L H_Ω⁻¹ Lᵀ` singular; repaired here by taking any full-row-rank `L`
  satisfying `∀ w, L *ᵥ w = 0 → e_{∂Ω₁} *ᵥ w = 0` (witnessed explicitly in
  `ErrataWitnesses.lean`).
- In `arXiv:2404.09050v1` Lemma 2 (eq. `47`), factors `c²` on the spatial gradient norms and
  `c` (`0 ≤ c`) on the boundary dissipation term were omitted; both are restored in
  `paperWaveEnergy` and `paperWave_hasDerivAt_energy` (with explicit counterexamples in
  `ErrataWitnesses.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2404_09050

open scoped Matrix
open NumericalAnalysis.SummationByParts
open PaperLib.NumericalAnalysis.SummationByParts

/-! ### 1. Boundary SATs, Wave Operators, and Point Source (eqs. 39–44) -/

/-- Neumann boundary SAT `SAT_{∂Ω₂} = -H_Ω⁻¹ e_{∂Ω₂}ᵀ H_{∂Ω₂} d_{∂Ω₂}` (eq. `41`). -/
noncomputable def satNeumann {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    Matrix (Fin Nhat) (Fin Nhat) ℝ :=
  -(D.toMultiBlockGrid.reducedVolumeNorm⁻¹ *
    (D.bdry2Extractᵀ * D.bdry2Norm * D.bdry2NormalDeriv))

theorem satNeumann_def {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    satNeumann D = -(D.toMultiBlockGrid.reducedVolumeNorm⁻¹ *
      (D.bdry2Extractᵀ * D.bdry2Norm * D.bdry2NormalDeriv)) := rfl

/-- Outflow displacement SAT `SAT^{(A)}_{∂Ω₃} = -H_Ω⁻¹ e_{∂Ω₃}ᵀ H_{∂Ω₃} d_{∂Ω₃}` (eq. `41`). -/
noncomputable def satOutflowA {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    Matrix (Fin Nhat) (Fin Nhat) ℝ :=
  -(D.toMultiBlockGrid.reducedVolumeNorm⁻¹ *
    (D.bdry3Extractᵀ * D.bdry3Norm * D.bdry3NormalDeriv))

theorem satOutflowA_def {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    satOutflowA D = -(D.toMultiBlockGrid.reducedVolumeNorm⁻¹ *
      (D.bdry3Extractᵀ * D.bdry3Norm * D.bdry3NormalDeriv)) := rfl

/-- Outflow velocity SAT `SAT^{(B)}_{∂Ω₃} = -H_Ω⁻¹ e_{∂Ω₃}ᵀ H_{∂Ω₃} e_{∂Ω₃}` (eq. `41`). -/
noncomputable def satOutflowB {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    Matrix (Fin Nhat) (Fin Nhat) ℝ :=
  -(D.toMultiBlockGrid.reducedVolumeNorm⁻¹ *
    (D.bdry3Extractᵀ * D.bdry3Norm * D.bdry3Extract))

theorem satOutflowB_def {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) :
    satOutflowB D = -(D.toMultiBlockGrid.reducedVolumeNorm⁻¹ *
      (D.bdry3Extractᵀ * D.bdry3Norm * D.bdry3Extract)) := rfl

/-- Semi-discrete acoustic wave displacement matrix
`A = c² P (D_L + SAT_{∂Ω₂} + SAT^{(A)}_{∂Ω₃}) P` (eq. `40`). -/
noncomputable def paperWaveA {m Nhat r : ℕ} (D : TwoBlockDomain m Nhat) (c : ℝ)
    (L : Matrix (Fin r) (Fin Nhat) ℝ) : Matrix (Fin Nhat) (Fin Nhat) ℝ :=
  let P := sbpProjection D.toMultiBlockGrid.reducedVolumeNorm L
  (c ^ 2) • (P * (D.oneSidedReducedLaplacian + satNeumann D + satOutflowA D) * P)

theorem paperWaveA_def {m Nhat r : ℕ} (D : TwoBlockDomain m Nhat) (c : ℝ)
    (L : Matrix (Fin r) (Fin Nhat) ℝ) :
    paperWaveA D c L =
      let P := sbpProjection D.toMultiBlockGrid.reducedVolumeNorm L
      (c ^ 2) • (P * (D.oneSidedReducedLaplacian + satNeumann D + satOutflowA D) * P) := rfl

/-- Semi-discrete acoustic wave velocity damping matrix
`B = c P SAT^{(B)}_{∂Ω₃} P` (eq. `40`). -/
noncomputable def paperWaveB {m Nhat r : ℕ} (D : TwoBlockDomain m Nhat) (c : ℝ)
    (L : Matrix (Fin r) (Fin Nhat) ℝ) : Matrix (Fin Nhat) (Fin Nhat) ℝ :=
  let P := sbpProjection D.toMultiBlockGrid.reducedVolumeNorm L
  c • (P * satOutflowB D * P)

theorem paperWaveB_def {m Nhat r : ℕ} (D : TwoBlockDomain m Nhat) (c : ℝ)
    (L : Matrix (Fin r) (Fin Nhat) ℝ) :
    paperWaveB D c L =
      let P := sbpProjection D.toMultiBlockGrid.reducedVolumeNorm L
      c • (P * satOutflowB D * P) := rfl

/-- Exact equality between `paperWaveB D c L` and `semiDiscreteWaveB`. -/
theorem paperWaveB_eq_semiDiscreteWaveB {m Nhat r : ℕ} (D : TwoBlockDomain m Nhat) (c : ℝ)
    (L : Matrix (Fin r) (Fin Nhat) ℝ) :
    paperWaveB D c L = semiDiscreteWaveB c D.toMultiBlockGrid.reducedVolumeNorm
      (sbpProjection D.toMultiBlockGrid.reducedVolumeNorm L) D.bdry3Extract D.bdry3Norm := by
  rw [paperWaveB_def, semiDiscreteWaveB_def, satOutflowB_def]
  simp only [Matrix.mul_neg, Matrix.neg_mul, smul_neg, Matrix.mul_assoc]

/-- Discrete Dirac point-source vector `(d_s)_i = (H_Ω⁻¹)_{i,i}` at `i = i_s`, `0` otherwise
(eq. `44`). -/
noncomputable def diracSource {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) (i_s : Fin Nhat) :
    Fin Nhat → ℝ :=
  fun i ↦ if i = i_s then (D.toMultiBlockGrid.reducedVolumeNorm⁻¹) i i else 0

theorem diracSource_def {m Nhat : ℕ} (D : TwoBlockDomain m Nhat) (i_s : Fin Nhat) :
    diracSource D i_s =
      fun i ↦ if i = i_s then (D.toMultiBlockGrid.reducedVolumeNorm⁻¹) i i else 0 := rfl

/-- Discrete sampling property `(u, d_s)_{H_Ω} = u i_s` for any conforming two-block domain. -/
theorem sbpInner_diracSource {m Nhat : ℕ} {D : TwoBlockDomain m Nhat}
    (hD : IsTwoBlockConforming D) (i_s : Fin Nhat) (u : Fin Nhat → ℝ) :
    sbpInner D.toMultiBlockGrid.reducedVolumeNorm u (diracSource D i_s) = u i_s := by
  set G := D.toMultiBlockGrid
  have hG := D.toMultiBlockGrid_conforming hD
  let diagW : Fin Nhat → ℝ := fun j ↦ ∑ i, if G.φ i = j then G.volumeWeightsPlus i else 0
  have hdiag : G.reducedVolumeNorm = Matrix.diagonal diagW := by
    rw [MultiBlockGrid.reducedVolumeNorm_def, MultiBlockGrid.E_def, G.volumeNormPlus_eq_diagonal,
      reducedNorm_embeddingMatrix_eq_diagonal]
  have hpos : ∀ i, 0 < diagW i := fun i ↦ by
    have hp := G.reducedVolumeNorm_posDef hG
    rw [hdiag, Matrix.posDef_diagonal_iff] at hp
    exact hp i
  have hinv : G.reducedVolumeNorm⁻¹ = Matrix.diagonal (fun i ↦ (diagW i)⁻¹) := by
    rw [MultiBlockGrid.reducedVolumeNorm_def, MultiBlockGrid.E_def, G.volumeNormPlus_eq_diagonal]
    exact reducedNorm_embeddingMatrix_inv_eq_diagonal (G.volumeWeightsPlus_pos hG) hG.hφ
  rw [sbpInner_def, diracSource_def, hinv, hdiag]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  rw [Finset.sum_eq_single i_s]
  · simp only [↓reduceIte, Matrix.diagonal_apply_eq]
    rw [mul_inv_cancel₀ (hpos i_s).ne', mul_one]
  · intro i _ hi; simp [hi]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Projected point-source forcing vector `F(t) = P d_s f(t)` (eq. `40`). -/
noncomputable def paperWaveF {m Nhat r : ℕ} (D : TwoBlockDomain m Nhat)
    (L : Matrix (Fin r) (Fin Nhat) ℝ) (i_s : Fin Nhat) (f : ℝ → ℝ) (t : ℝ) : Fin Nhat → ℝ :=
  sbpProjection D.toMultiBlockGrid.reducedVolumeNorm L *ᵥ (f t • diracSource D i_s)

theorem paperWaveF_def {m Nhat r : ℕ} (D : TwoBlockDomain m Nhat)
    (L : Matrix (Fin r) (Fin Nhat) ℝ) (i_s : Fin Nhat) (f : ℝ → ℝ) (t : ℝ) :
    paperWaveF D L i_s f t =
      sbpProjection D.toMultiBlockGrid.reducedVolumeNorm L *ᵥ (f t • diracSource D i_s) := rfl

/-! ### 2. Repaired Acoustic Wave Energy Estimate (Lemma 2, eqs. 46–47) -/

/-- Repaired semi-discrete acoustic wave energy for `TwoBlockDomain` (restoring `c²`):
`E(u, u') = ‖u'‖_{H_Ω}² + c² ‖D_x⁺ E P u‖_{H_Ω⁺}² + c² ‖D_y⁺ E P u‖_{H_Ω⁺}²`. -/
noncomputable def paperWaveEnergy {m Nhat r : ℕ} (D : TwoBlockDomain m Nhat) (c : ℝ)
    (L : Matrix (Fin r) (Fin Nhat) ℝ) (u u' : Fin Nhat → ℝ) : ℝ :=
  let G := D.toMultiBlockGrid
  let P := sbpProjection G.reducedVolumeNorm L
  semiDiscreteWaveEnergy c G.reducedVolumeNorm P G.E G.volumeNormPlus
    G.physDxPlus G.physDyPlus u u'

theorem paperWaveEnergy_def {m Nhat r : ℕ} (D : TwoBlockDomain m Nhat) (c : ℝ)
    (L : Matrix (Fin r) (Fin Nhat) ℝ) (u u' : Fin Nhat → ℝ) :
    paperWaveEnergy D c L u u' =
      sbpNormSq D.toMultiBlockGrid.reducedVolumeNorm u' +
        c ^ 2 * sbpNormSq D.toMultiBlockGrid.volumeNormPlus
          (D.toMultiBlockGrid.physDxPlus *ᵥ (D.toMultiBlockGrid.E *ᵥ
            (sbpProjection D.toMultiBlockGrid.reducedVolumeNorm L *ᵥ u))) +
        c ^ 2 * sbpNormSq D.toMultiBlockGrid.volumeNormPlus
          (D.toMultiBlockGrid.physDyPlus *ᵥ (D.toMultiBlockGrid.E *ᵥ
            (sbpProjection D.toMultiBlockGrid.reducedVolumeNorm L *ᵥ u))) := by
  rw [paperWaveEnergy, semiDiscreteWaveEnergy_def, sbpNormSq_def, sbpNormSq_def, sbpNormSq_def,
    sbpInner_def, sbpInner_def, sbpInner_def]

/-- Exact constraint invariance `L *ᵥ (A v + B v' + F(t)) = 0` for any full-row-rank `L`. -/
theorem paperWave_constraint_invariance {m Nhat r : ℕ} {D : TwoBlockDomain m Nhat}
    (hD : IsTwoBlockConforming D) (c : ℝ) {L : Matrix (Fin r) (Fin Nhat) ℝ}
    (hL : Function.Injective Lᵀ.mulVec) (i_s : Fin Nhat) (f : ℝ → ℝ) (t : ℝ)
    (v v' : Fin Nhat → ℝ) :
    L *ᵥ (paperWaveA D c L *ᵥ v + paperWaveB D c L *ᵥ v' + paperWaveF D L i_s f t) = 0 := by
  have hHΩ := D.toMultiBlockGrid.reducedVolumeNorm_posDef (D.toMultiBlockGrid_conforming hD)
  rw [Matrix.mulVec_add, Matrix.mulVec_add, paperWaveA_def, paperWaveB_def, paperWaveF_def,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul]
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec _ (sbpProjection _ L),
    mulVec_sbpProjection_ker hHΩ hL, smul_zero, add_zero]

private lemma isSymm_of_posDef_local {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hM : M.PosDef) :
    M.IsSymm := by simpa [Matrix.IsSymm] using hM.isHermitian.eq

private lemma hasDerivAt_mulVec_const_local {k l : ℕ} (M : Matrix (Fin k) (Fin l) ℝ)
    {f : ℝ → (Fin l → ℝ)} {f' : Fin l → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ M *ᵥ f s) (M *ᵥ f') t := by
  rw [hasDerivAt_pi] at hf ⊢; intro i; simp only [Matrix.mulVec, dotProduct]
  exact HasDerivAt.fun_sum fun j _ ↦ (hf j).const_mul (M i j)

private lemma hasDerivAt_quadForm_symm_local {k : ℕ} {S : Matrix (Fin k) (Fin k) ℝ}
    (hS : S.IsSymm) {u : ℝ → (Fin k → ℝ)} {u' : Fin k → ℝ} {t : ℝ}
    (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ u s ⬝ᵥ (S *ᵥ u s)) (2 * (u' ⬝ᵥ (S *ᵥ u t))) t := by
  have hu' := hasDerivAt_mulVec_const_local S hu
  have hdot : HasDerivAt (fun s ↦ u s ⬝ᵥ (S *ᵥ u s))
      (∑ i : Fin k, (u' i * (S *ᵥ u t) i + u t i * (S *ᵥ u') i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ ((hasDerivAt_pi.mp hu) i).mul ((hasDerivAt_pi.mp hu') i)
  have hsym : u t ⬝ᵥ (S *ᵥ u') = u' ⬝ᵥ (S *ᵥ u t) := by
    conv_lhs => rw [Matrix.dotProduct_mulVec, ← hS.eq, Matrix.vecMul_transpose, dotProduct_comm]
  have hsum : ∑ i : Fin k, (u' i * (S *ᵥ u t) i + u t i * (S *ᵥ u') i) =
      2 * (u' ⬝ᵥ (S *ᵥ u t)) := by
    rw [Finset.sum_add_distrib]; change u' ⬝ᵥ (S *ᵥ u t) + u t ⬝ᵥ (S *ᵥ u') = _; rw [hsym]; ring
  rwa [hsum] at hdot

/-- **Repaired Lemma 2** (energy balance identity, eqs. `46–47`): for any conforming two-block
domain `D`, full-row-rank `L` satisfying `ker L ⊆ ker e_{∂Ω₁}`, and homogeneous wave solution
`v'' = paperWaveA D c L *ᵥ v + paperWaveB D c L *ᵥ v'`, the derivative of `paperWaveEnergy`
equals `-2 * c * ‖e_{∂Ω₃} P v'(t)‖_{H_{∂Ω₃}}²`. -/
theorem paperWave_hasDerivAt_energy {m Nhat r : ℕ} {D : TwoBlockDomain m Nhat}
    (hD : IsTwoBlockConforming D) {c : ℝ} {L : Matrix (Fin r) (Fin Nhat) ℝ}
    (hL : Function.Injective Lᵀ.mulVec)
    (hker₁ : ∀ w, L *ᵥ w = 0 → D.bdry1Extract *ᵥ w = 0)
    {v v' : ℝ → (Fin Nhat → ℝ)} {t : ℝ} (hv : HasDerivAt v (v' t) t)
    (hv' : HasDerivAt v' (paperWaveA D c L *ᵥ v t + paperWaveB D c L *ᵥ v' t) t) :
    HasDerivAt (fun s ↦ paperWaveEnergy D c L (v s) (v' s))
      (-2 * c * sbpNormSq D.bdry3Norm
        (D.bdry3Extract *ᵥ (sbpProjection D.toMultiBlockGrid.reducedVolumeNorm L *ᵥ v' t))) t := by
  set G := D.toMultiBlockGrid
  have hG := D.toMultiBlockGrid_conforming hD
  have hHΩ := G.reducedVolumeNorm_posDef hG
  have hHΩ_symm : G.reducedVolumeNorm.IsSymm := isSymm_of_posDef_local hHΩ
  have hHP_symm : G.volumeNormPlus.IsSymm := isSymm_of_posDef_local (G.volumeNormPlus_posDef hG)
  set P := sbpProjection G.reducedVolumeNorm L
  have htot := ((hasDerivAt_quadForm_symm_local hHΩ_symm hv').add
    ((hasDerivAt_quadForm_symm_local hHP_symm
        (hasDerivAt_mulVec_const_local (G.physDxPlus * G.E * P) hv)).const_mul
      (c ^ 2))).add ((hasDerivAt_quadForm_symm_local hHP_symm
        (hasDerivAt_mulVec_const_local (G.physDyPlus * G.E * P) hv)).const_mul (c ^ 2))
  have heq : (fun s ↦ paperWaveEnergy D c L (v s) (v' s)) =
      fun s ↦ v' s ⬝ᵥ (G.reducedVolumeNorm *ᵥ v' s) +
        c ^ 2 * (((G.physDxPlus * G.E * P) *ᵥ v s) ⬝ᵥ
          (G.volumeNormPlus *ᵥ ((G.physDxPlus * G.E * P) *ᵥ v s))) +
        c ^ 2 * (((G.physDyPlus * G.E * P) *ᵥ v s) ⬝ᵥ
          (G.volumeNormPlus *ᵥ ((G.physDyPlus * G.E * P) *ᵥ v s))) := by
    ext s
    rw [paperWaveEnergy_def, sbpNormSq_def, sbpNormSq_def, sbpNormSq_def, sbpInner_def,
      sbpInner_def, sbpInner_def]
    dsimp only [G, P]
    simp only [Matrix.mulVec_mulVec]
    rw [← Matrix.mul_assoc D.toMultiBlockGrid.physDxPlus,
      ← Matrix.mul_assoc D.toMultiBlockGrid.physDyPlus]
  rw [heq]
  have hsat : ∀ (M : ℕ) (e d : Matrix (Fin M) (Fin Nhat) ℝ)
      (H : Matrix (Fin M) (Fin M) ℝ) (w : Fin Nhat → ℝ),
      v' t ⬝ᵥ (G.reducedVolumeNorm *ᵥ
        ((P * (-(G.reducedVolumeNorm⁻¹ * (eᵀ * H * d))) * P) *ᵥ w)) =
        -((e *ᵥ (P *ᵥ v' t)) ⬝ᵥ (H *ᵥ (d *ᵥ (P *ᵥ w)))) := fun M e d H w ↦ by
    have hmul : P * (-(G.reducedVolumeNorm⁻¹ * (eᵀ * H * d))) * P =
        -(P * G.reducedVolumeNorm⁻¹ * eᵀ * H * d * P) := by
      rw [Matrix.mul_neg, Matrix.neg_mul]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.neg_mulVec, Matrix.mulVec_neg, dotProduct_neg]
    congr 1
    rw [show (P * G.reducedVolumeNorm⁻¹ * eᵀ * H * d * P) *ᵥ w =
        (P * G.reducedVolumeNorm⁻¹ * eᵀ * H) *ᵥ (d *ᵥ (P *ᵥ w)) by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc G.reducedVolumeNorm,
      ← Matrix.mul_assoc G.reducedVolumeNorm, ← Matrix.mul_assoc G.reducedVolumeNorm,
      mul_sbpProjection_mul_inv hHΩ hL, Matrix.mul_assoc Pᵀ, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have hgreen := D.twoBlock_lemma1 hD (P *ᵥ v' t) (P *ᵥ v t)
  simp only [sbpInner_def] at hgreen
  have he₁ : D.bdry1Extract *ᵥ (P *ᵥ v' t) = 0 := hker₁ _ (mulVec_sbpProjection_ker hHΩ hL _)
  simp only [he₁, zero_dotProduct, zero_add] at hgreen
  have hadj : (P *ᵥ v' t) ⬝ᵥ (G.reducedVolumeNorm *ᵥ (D.oneSidedReducedLaplacian *ᵥ (P *ᵥ v t))) =
      v' t ⬝ᵥ (G.reducedVolumeNorm *ᵥ ((P * D.oneSidedReducedLaplacian * P) *ᵥ v t)) := by
    rw [sbpProjection_adjoint_dotProduct hHΩ hL (v' t) (D.oneSidedReducedLaplacian *ᵥ (P *ᵥ v t)),
      Matrix.mulVec_mulVec (v t) D.oneSidedReducedLaplacian P,
      Matrix.mulVec_mulVec (v t) P (D.oneSidedReducedLaplacian * P),
      ← Matrix.mul_assoc P D.oneSidedReducedLaplacian P]
  rw [hadj] at hgreen
  have hA : v' t ⬝ᵥ (G.reducedVolumeNorm *ᵥ (paperWaveA D c L *ᵥ v t)) =
      c ^ 2 * (-(D.bdry2Extract *ᵥ (P *ᵥ v' t) ⬝ᵥ
          (D.bdry2Norm *ᵥ (D.bdry2NormalDeriv *ᵥ (P *ᵥ v t)))) -
        D.bdry3Extract *ᵥ (P *ᵥ v' t) ⬝ᵥ
          (D.bdry3Norm *ᵥ (D.bdry3NormalDeriv *ᵥ (P *ᵥ v t))) +
        v' t ⬝ᵥ (G.reducedVolumeNorm *ᵥ ((P * D.oneSidedReducedLaplacian * P) *ᵥ v t))) := by
    rw [paperWaveA_def, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    refine congrArg (c ^ 2 * ·) ?_
    change v' t ⬝ᵥ (G.reducedVolumeNorm *ᵥ
        ((P * (D.oneSidedReducedLaplacian + satNeumann D + satOutflowA D) * P) *ᵥ v t)) = _
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_mulVec,
      Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, dotProduct_add, dotProduct_add,
      satNeumann_def, satOutflowA_def]
    rw [hsat _ D.bdry2Extract D.bdry2NormalDeriv D.bdry2Norm (v t),
      hsat _ D.bdry3Extract D.bdry3NormalDeriv D.bdry3Norm (v t)]
    ring
  have hB : v' t ⬝ᵥ (G.reducedVolumeNorm *ᵥ (paperWaveB D c L *ᵥ v' t)) =
      -c * ((D.bdry3Extract *ᵥ (P *ᵥ v' t)) ⬝ᵥ
        (D.bdry3Norm *ᵥ (D.bdry3Extract *ᵥ (P *ᵥ v' t)))) := by
    rw [paperWaveB_def, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      satOutflowB_def]
    change c * (v' t ⬝ᵥ (G.reducedVolumeNorm *ᵥ ((P *
        (-(G.reducedVolumeNorm⁻¹ * (D.bdry3Extractᵀ * D.bdry3Norm * D.bdry3Extract))) * P) *ᵥ
        v' t))) = _
    rw [hsat _ D.bdry3Extract D.bdry3Extract D.bdry3Norm (v' t)]
    ring
  set rhs := paperWaveA D c L *ᵥ v t + paperWaveB D c L *ᵥ v' t
  have hkin : rhs ⬝ᵥ (G.reducedVolumeNorm *ᵥ v' t) = v' t ⬝ᵥ (G.reducedVolumeNorm *ᵥ rhs) := by
    conv_lhs =>
      rw [Matrix.dotProduct_mulVec, ← hHΩ_symm.eq, Matrix.vecMul_transpose, dotProduct_comm]
  have hcomb : 2 * (rhs ⬝ᵥ (G.reducedVolumeNorm *ᵥ v' t)) +
        c ^ 2 * (2 * (((G.physDxPlus * G.E * P) *ᵥ v' t) ⬝ᵥ
          (G.volumeNormPlus *ᵥ ((G.physDxPlus * G.E * P) *ᵥ v t)))) +
        c ^ 2 * (2 * (((G.physDyPlus * G.E * P) *ᵥ v' t) ⬝ᵥ
          (G.volumeNormPlus *ᵥ ((G.physDyPlus * G.E * P) *ᵥ v t)))) =
      -2 * c * sbpNormSq D.bdry3Norm (D.bdry3Extract *ᵥ (P *ᵥ v' t)) := by
    rw [hkin]; dsimp only [rhs]; rw [Matrix.mulVec_add, dotProduct_add, hA, hB, sbpNormSq_def,
      sbpInner_def]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc] at hgreen ⊢
    rw [hgreen]; ring
  rwa [hcomb] at htot

/-- Energy monotonicity (non-increasing energy) for repaired Lemma 2 when `0 ≤ c`. -/
theorem paperWave_energy_antitone {m Nhat r : ℕ} {D : TwoBlockDomain m Nhat}
    (hD : IsTwoBlockConforming D) {c : ℝ} (hc : 0 ≤ c) {L : Matrix (Fin r) (Fin Nhat) ℝ}
    (hL : Function.Injective Lᵀ.mulVec)
    (hker₁ : ∀ w, L *ᵥ w = 0 → D.bdry1Extract *ᵥ w = 0)
    {v v' : ℝ → (Fin Nhat → ℝ)} {s : Set ℝ} (hs : Convex ℝ s)
    (hv : ∀ t ∈ s, HasDerivAt v (v' t) t)
    (hv' : ∀ t ∈ s, HasDerivAt v' (paperWaveA D c L *ᵥ v t + paperWaveB D c L *ᵥ v' t) t) :
    AntitoneOn (fun t ↦ paperWaveEnergy D c L (v t) (v' t)) s := by
  have hH₃ := (D.bdryNorm_posDef hD).2.2
  have hderiv : ∀ t ∈ s, HasDerivAt (fun r ↦ paperWaveEnergy D c L (v r) (v' r))
      (-2 * c * sbpNormSq D.bdry3Norm
        (D.bdry3Extract *ᵥ (sbpProjection D.toMultiBlockGrid.reducedVolumeNorm L *ᵥ v' t))) t :=
    fun t ht ↦ paperWave_hasDerivAt_energy hD hL hker₁ (hv t ht) (hv' t ht)
  refine antitoneOn_of_hasDerivWithinAt_nonpos hs (fun t ht ↦
    (hderiv t ht).continuousAt.continuousWithinAt) (fun t ht ↦
      (hderiv t (interior_subset ht)).hasDerivWithinAt) fun t _ ↦ ?_
  have hnonneg : 0 ≤ sbpNormSq D.bdry3Norm
      (D.bdry3Extract *ᵥ (sbpProjection D.toMultiBlockGrid.reducedVolumeNorm L *ᵥ v' t)) := by
    rw [sbpNormSq_def, sbpInner_def]
    simpa only [star_trivial] using hH₃.posSemidef.dotProduct_mulVec_nonneg _
  nlinarith

/-- Uniqueness from zero initial data for the homogeneous semi-discrete acoustic wave system
when `0 ≤ c`. -/
theorem paperWave_eq_zero_of_zero_init {m Nhat r : ℕ} {D : TwoBlockDomain m Nhat}
    (hD : IsTwoBlockConforming D) {c : ℝ} (hc : 0 ≤ c) {L : Matrix (Fin r) (Fin Nhat) ℝ}
    (hL : Function.Injective Lᵀ.mulVec)
    (hker₁ : ∀ w, L *ᵥ w = 0 → D.bdry1Extract *ᵥ w = 0)
    {v v' : ℝ → (Fin Nhat → ℝ)} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hv : ∀ s ∈ Set.Icc t₀ t, HasDerivAt v (v' s) s)
    (hv' : ∀ s ∈ Set.Icc t₀ t, HasDerivAt v'
      (paperWaveA D c L *ᵥ v s + paperWaveB D c L *ᵥ v' s) s)
    (hv0 : v t₀ = 0) (hv'0 : v' t₀ = 0) :
    v' t = 0 ∧ sbpProjection D.toMultiBlockGrid.reducedVolumeNorm L *ᵥ v t = 0 ∧ v t = 0 := by
  set G := D.toMultiBlockGrid
  have hG := D.toMultiBlockGrid_conforming hD
  have hHΩ := G.reducedVolumeNorm_posDef hG
  have hHP := G.volumeNormPlus_posDef hG
  have hant := paperWave_energy_antitone hD hc hL hker₁ (convex_Icc t₀ t) hv hv'
  have hv'_zero : ∀ s ∈ Set.Icc t₀ t, v' s = 0 := fun s hs ↦ by
    have hle := hant (Set.left_mem_Icc.mpr ht) hs hs.1
    have he0 : paperWaveEnergy D c L (v t₀) (v' t₀) = 0 := by
      simp [paperWaveEnergy_def, sbpNormSq_def, sbpInner_def, hv0, hv'0]
    dsimp only at hle; rw [he0, paperWaveEnergy_def, sbpNormSq_def, sbpNormSq_def, sbpNormSq_def,
      sbpInner_def, sbpInner_def, sbpInner_def] at hle
    have h1 : 0 ≤ v' s ⬝ᵥ (G.reducedVolumeNorm *ᵥ v' s) := by
      simpa only [star_trivial] using hHΩ.posSemidef.dotProduct_mulVec_nonneg (v' s)
    have h2 : 0 ≤ c ^ 2 * ((G.physDxPlus *ᵥ (G.E *ᵥ
        (sbpProjection G.reducedVolumeNorm L *ᵥ v s))) ⬝ᵥ
        (G.volumeNormPlus *ᵥ (G.physDxPlus *ᵥ (G.E *ᵥ
          (sbpProjection G.reducedVolumeNorm L *ᵥ v s))))) := mul_nonneg (sq_nonneg c)
      (by simpa only [star_trivial] using hHP.posSemidef.dotProduct_mulVec_nonneg _)
    have h3 : 0 ≤ c ^ 2 * ((G.physDyPlus *ᵥ (G.E *ᵥ
        (sbpProjection G.reducedVolumeNorm L *ᵥ v s))) ⬝ᵥ
        (G.volumeNormPlus *ᵥ (G.physDyPlus *ᵥ (G.E *ᵥ
          (sbpProjection G.reducedVolumeNorm L *ᵥ v s))))) := mul_nonneg (sq_nonneg c)
      (by simpa only [star_trivial] using hHP.posSemidef.dotProduct_mulVec_nonneg _)
    have hzero : v' s ⬝ᵥ (G.reducedVolumeNorm *ᵥ v' s) = 0 := by linarith
    by_contra hne; exact (by simpa only [star_trivial] using
      hHΩ.dotProduct_mulVec_pos hne : 0 < v' s ⬝ᵥ (G.reducedVolumeNorm *ᵥ v' s)).ne' hzero
  have hvt : v t = 0 := (constant_of_has_deriv_right_zero
    (fun s hs ↦ (hv s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hv'_zero s (Set.Ico_subset_Icc_self hs) ▸
      (hv s (Set.Ico_subset_Icc_self hs))).hasDerivWithinAt) t (Set.right_mem_Icc.mpr ht)).trans hv0
  exact ⟨hv'_zero t (Set.right_mem_Icc.mpr ht), by rw [hvt, Matrix.mulVec_zero], hvt⟩

end Papers.arxiv_2404_09050
