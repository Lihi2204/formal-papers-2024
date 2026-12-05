module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christiane Quesne,
"Dynamical and invariance algebras of the d-dimensional Dunkl-Coulomb problem",
arXiv:2410.07862 (v2; Rep. Math. Phys. 96 (2025) 147-158), https://arxiv.org/abs/2410.07862v2.
Original paper copyright (c) 2024-2025 Christiane Quesne, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2410_07862/README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.DunklCalculus.SelfAdjoint
public import Papers.arxiv_2410_07862.DynamicalAlgebra

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Formal Self-Adjointness and Dynamical Inner-Product Repair

Formal self-adjointness on `LinearMap.range (testFunctionToSmoothMap d)` (`C_c^∞(Ω_d, ℂ)`),
shared-carrier counterexample refuting unweighted `L_{ab}^† = L_{ab}` with respect to
`\label{eq:sp}` (`dunklInner μ`), and its sharp Sturm-weighted repair (`sturmDunklInner μ`) for
`arXiv:2410.07862v2`, proved under standard Lean axioms:

1. **Test-space invariance**: stability of `LinearMap.range (testFunctionToSmoothMap d)` under
   `H`, `K`, `T`, `Γ_0`, `Γ_{d+1}`, `Q²`, `A_i`, `M_i`, `Γ_i`, `g_{aa}`, `g_{ab}`, `L_{ab}`,
   `B_i`, `B²`, `Ã_i`, `ò`.
2. **Schrödinger self-adjointness**: formal self-adjointness wrt `dunklInner μ`
   of `coulombHamiltonian`, `lrlVector`, `lrlVectorSq` (with `0 ≤ Re ⟨ò f | f⟩_μ`),
   `deformedMetric`, and `radialCasimir`.
3. **Section 3 adjoint discrepancy and Sturm-weighted repair**: exact adjoint identity
   `⟨T g | f⟩_μ = ⟨g | T f⟩_μ - i ⟨g | f⟩_μ` (`dunklInner_radialDilation_left`), refuting
   `L_{ab}^† = L_{ab}` wrt unweighted `dunklInner μ` on
   `LinearMap.range (testFunctionToSmoothMap d)` (`counterexample_dynGen_dunklInner_symm`,
   `dunklInner_dynGen_natAdd_zero_one_self_ne`), and sharp repair via
   `sturmDunklInner μ g f = dunklInner μ g (radialInvOp d f)` (`⟨g | r⁻¹ f⟩_μ`), wrt which every
   `dynGen μ a b`, `radialCasimir`, `sturmOperator`, `sturmB`, and `sturmBSq` is formally
   self-adjoint.

## Formalization notes

- Section 3 (lines 266 & 286): prose states that `L_{ab}^† = L_{ab}` is
  calculated wrt `\label{eq:sp}` (`dunklInner μ`), refuted by
  `counterexample_dynGen_dunklInner_symm` and repaired wrt `sturmDunklInner μ` by
  `sturmDunklInner_dynGen_left` (see `## Formalization Notes` in
  `Papers/arxiv_2410_07862/README.md`).
-/

public section
noncomputable section

namespace Papers.arxiv_2410_07862

open DunklCalculus QuantumInformation

/-! ### Part 1: Invariance of `LinearMap.range (testFunctionToSmoothMap d)` Under Paper Operators -/

private def PreservesCompact (d : ℕ)
    (L : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)) : Prop :=
  ∀ {f : SmoothMap (regularLocusOpens d) ℂ},
    f ∈ LinearMap.range (testFunctionToSmoothMap d) →
      L f ∈ LinearMap.range (testFunctionToSmoothMap d)

private theorem pc_zero {d : ℕ} : PreservesCompact d 0 := fun _ ↦ Submodule.zero_mem _
private theorem pc_one {d : ℕ} : PreservesCompact d 1 := fun hf ↦ by simpa using hf
private theorem pc_add {d : ℕ} {A B : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)}
    (hA : PreservesCompact d A) (hB : PreservesCompact d B) : PreservesCompact d (A + B) :=
  fun hf ↦ Submodule.add_mem _ (hA hf) (hB hf)
private theorem pc_sub {d : ℕ} {A B : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)}
    (hA : PreservesCompact d A) (hB : PreservesCompact d B) : PreservesCompact d (A - B) :=
  fun hf ↦ Submodule.sub_mem _ (hA hf) (hB hf)
private theorem pc_neg {d : ℕ} {A : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)}
    (hA : PreservesCompact d A) : PreservesCompact d (-A) :=
  fun hf ↦ Submodule.neg_mem _ (hA hf)
private theorem pc_smul {d : ℕ} (c : ℂ)
    {A : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)} (hA : PreservesCompact d A) :
    PreservesCompact d (c • A) :=
  fun hf ↦ Submodule.smul_mem _ c (hA hf)
private theorem pc_mul {d : ℕ} {A B : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)}
    (hA : PreservesCompact d A) (hB : PreservesCompact d B) : PreservesCompact d (A * B) :=
  fun hf ↦ hA (hB hf)
private theorem pc_sq {d : ℕ} {A : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)}
    (hA : PreservesCompact d A) : PreservesCompact d (A ^ 2) := by rw [sq]; exact pc_mul hA hA
private theorem pc_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    {A : ι → Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)}
    (hA : ∀ i ∈ s, PreservesCompact d (A i)) : PreservesCompact d (∑ i ∈ s, A i) :=
  fun hf ↦ by rw [LinearMap.sum_apply]; exact Submodule.sum_mem _ fun i hi ↦ hA i hi hf

section OperatorInvariance

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `coulombHamiltonian μ α`
(`d ≥ 1`). -/
theorem coulombHamiltonian_mem_range_testFunction {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (α : ℝ)
    {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    coulombHamiltonian μ α f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rw [coulombHamiltonian_def]
  exact pc_sub (pc_smul _ (dunklLaplacian_mem_range_testFunction μ))
    (pc_smul _ radialInvOp_mem_range_testFunction) hf

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `sturmOperator μ E`
(`d ≥ 1`). -/
theorem sturmOperator_mem_range_testFunction {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (E : ℝ)
    {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmOperator μ E f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rw [sturmOperator_def]
  exact pc_sub
    (pc_smul _ (pc_mul radialOp_mem_range_testFunction
      (dunklLaplacian_mem_range_testFunction μ)))
    (pc_smul _ radialOp_mem_range_testFunction) hf

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `radialDilation μ`. -/
theorem radialDilation_mem_range_testFunction {d : ℕ} (μ : Fin d → ℝ)
    {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    radialDilation μ f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rw [radialDilation_def]
  exact pc_smul _ (pc_add (pc_add (dunklEuler_mem_range_testFunction μ) (pc_smul _ pc_one))
    (reflSum_mem_range_testFunction μ)) hf

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `radialGammaZero μ`
(`d ≥ 1`). -/
theorem radialGammaZero_mem_range_testFunction {d : ℕ} [NeZero d] (μ : Fin d → ℝ)
    {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    radialGammaZero μ f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rw [radialGammaZero_def]
  exact pc_smul _ (pc_mul radialOp_mem_range_testFunction
    (pc_add (pc_neg (dunklLaplacian_mem_range_testFunction μ)) pc_one)) hf

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `radialGammaLast μ`
(`d ≥ 1`). -/
theorem radialGammaLast_mem_range_testFunction {d : ℕ} [NeZero d] (μ : Fin d → ℝ)
    {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    radialGammaLast μ f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rw [radialGammaLast_def]
  exact pc_smul _ (pc_mul radialOp_mem_range_testFunction
    (pc_sub (pc_neg (dunklLaplacian_mem_range_testFunction μ)) pc_one)) hf

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `radialCasimir μ` (`d ≥ 1`).
-/
theorem radialCasimir_mem_range_testFunction {d : ℕ} [NeZero d] (μ : Fin d → ℝ)
    {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    radialCasimir μ f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rw [radialCasimir_def]
  exact pc_sub (pc_sub (pc_sq (radialGammaZero_mem_range_testFunction μ))
    (pc_sq (radialGammaLast_mem_range_testFunction μ)))
    (pc_sq (radialDilation_mem_range_testFunction μ)) hf

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `dynA μ i`. -/
theorem dynA_mem_range_testFunction {d : ℕ} (μ : Fin d → ℝ) (i : Fin d)
    {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dynA μ i f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rw [dynA_def]
  exact pc_sub
    (pc_add (pc_smul _ (pc_mul (coordOp_mem_range_testFunction i)
        (dunklLaplacian_mem_range_testFunction μ)))
      (pc_mul (dunklOp_mem_range_testFunction μ i)
        (pc_add (pc_add (dunklEuler_mem_range_testFunction μ) (pc_smul _ pc_one))
          (reflSum_mem_range_testFunction μ))))
    (pc_smul _ (coordOp_mem_range_testFunction i)) hf

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `dynM μ i`. -/
theorem dynM_mem_range_testFunction {d : ℕ} (μ : Fin d → ℝ) (i : Fin d)
    {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dynM μ i f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  have hm : dynM μ i = dynA μ i + coordOp d i := by rw [← dynM_sub_dynA μ i]; abel
  rw [hm]; exact pc_add (dynA_mem_range_testFunction μ i) (coordOp_mem_range_testFunction i) hf

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `dynGamma μ i` (`d ≥ 1`). -/
theorem dynGamma_mem_range_testFunction {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (i : Fin d)
    {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dynGamma μ i f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rw [dynGamma_def]
  exact pc_smul _ (pc_mul radialOp_mem_range_testFunction
    (dunklOp_mem_range_testFunction μ i)) hf

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `deformedMetricDiag μ a`. -/
theorem deformedMetricDiag_mem_range_testFunction {d : ℕ} (μ : Fin d → ℝ) (a : Fin (d + 3))
    {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    deformedMetricDiag μ a f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rw [deformedMetricDiag_def]
  split_ifs with ha
  · exact pc_add pc_one (pc_smul _ (reflOp_mem_range_testFunction ⟨a.1, ha⟩)) hf
  · exact pc_one hf
  · exact pc_neg pc_one hf

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `deformedMetric μ a b`. -/
theorem deformedMetric_mem_range_testFunction {d : ℕ} (μ : Fin d → ℝ) (a b : Fin (d + 3))
    {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    deformedMetric μ a b f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rw [deformedMetric_def]
  split_ifs
  · exact deformedMetricDiag_mem_range_testFunction μ a hf
  · exact pc_zero hf

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under every dynamical generator
`dynGen μ a b` (`d ≥ 1`). -/
theorem dynGen_mem_range_testFunction {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (a b : Fin (d + 3))
    {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dynGen μ a b f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  refine fin_add_three_cases
    (P := fun x ↦ dynGen μ x b f ∈ LinearMap.range (testFunctionToSmoothMap d))
    (fun i ↦ ?_) ?_ ?_ ?_ a
  · refine fin_add_three_cases
      (P := fun y ↦ dynGen μ (Fin.castAdd 3 i) y f ∈ LinearMap.range (testFunctionToSmoothMap d))
      (fun j ↦ by simpa using dunklAngular_mem_range_testFunction μ i j hf)
      (by simpa using dynA_mem_range_testFunction μ i hf)
      (by simpa using dynM_mem_range_testFunction μ i hf)
      (by simpa using dynGamma_mem_range_testFunction μ i hf) b
  · refine fin_add_three_cases
      (P := fun y ↦ dynGen μ (Fin.natAdd d 0) y f ∈ LinearMap.range (testFunctionToSmoothMap d))
      (fun j ↦ by simpa using pc_neg (dynA_mem_range_testFunction μ j) hf)
      (by simp)
      (by simpa using radialDilation_mem_range_testFunction μ hf)
      (by simpa using radialGammaLast_mem_range_testFunction μ hf) b
  · refine fin_add_three_cases
      (P := fun y ↦ dynGen μ (Fin.natAdd d 1) y f ∈ LinearMap.range (testFunctionToSmoothMap d))
      (fun j ↦ by simpa using pc_neg (dynM_mem_range_testFunction μ j) hf)
      (by simpa using pc_neg (radialDilation_mem_range_testFunction μ) hf)
      (by simp)
      (by simpa using radialGammaZero_mem_range_testFunction μ hf) b
  · refine fin_add_three_cases
      (P := fun y ↦ dynGen μ (Fin.natAdd d 2) y f ∈ LinearMap.range (testFunctionToSmoothMap d))
      (fun j ↦ by simpa using pc_neg (dynGamma_mem_range_testFunction μ j) hf)
      (by simpa using pc_neg (radialGammaLast_mem_range_testFunction μ) hf)
      (by simpa using pc_neg (radialGammaZero_mem_range_testFunction μ) hf)
      (by simp) b

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `sturmB μ E i`. -/
theorem sturmB_mem_range_testFunction {d : ℕ} (μ : Fin d → ℝ) (E : ℝ) (i : Fin d)
    {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmB μ E i f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rw [sturmB_def]
  exact pc_smul _ (pc_add (pc_smul _ (dynA_mem_range_testFunction μ i))
    (pc_smul _ (dynM_mem_range_testFunction μ i))) hf

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `sturmBSq μ E`. -/
theorem sturmBSq_mem_range_testFunction {d : ℕ} (μ : Fin d → ℝ) (E : ℝ)
    {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmBSq μ E f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rw [sturmBSq_def]
  exact pc_sum Finset.univ (fun i _ ↦ pc_sq (sturmB_mem_range_testFunction μ E i)) hf

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `lrlVector μ α i` (`d ≥ 1`).
-/
theorem lrlVector_mem_range_testFunction {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (α : ℝ) (i : Fin d)
    {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    lrlVector μ α i f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rw [← lrlVector_eq_sturmB_add μ α 0 i]
  exact pc_add (sturmB_mem_range_testFunction μ 0 i)
    (pc_mul (coordOp_mem_range_testFunction i)
      (pc_sub (coulombHamiltonian_mem_range_testFunction μ α) (pc_smul _ pc_one))) hf

/-- `LinearMap.range (testFunctionToSmoothMap d)` is invariant under `lrlVectorSq μ α` (`d ≥ 1`).
-/
theorem lrlVectorSq_mem_range_testFunction {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (α : ℝ)
    {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    lrlVectorSq μ α f ∈ LinearMap.range (testFunctionToSmoothMap d) := by
  rw [lrlVectorSq_def]
  exact pc_sum Finset.univ (fun i _ ↦ pc_sq (lrlVector_mem_range_testFunction μ α i)) hf

end OperatorInvariance

/-! ### Part 2: Formal Self-Adjointness with Respect to `dunklInner μ` -/

private theorem dunklInner_shiftedEuler_custom {d : ℕ} (μ : Fin d → ℝ) (c : ℝ)
    {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ ((dunklEuler μ + (((d : ℂ) + (c : ℂ)) / 2) • 1 + reflSum μ) g) f =
      -dunklInner μ g ((dunklEuler μ + (((d : ℂ) - (c : ℂ)) / 2) • 1 + reflSum μ) f) := by
  set E0 : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    dunklEuler μ + ((d : ℂ) / 2) • 1 + reflSum μ
  have hplus : dunklEuler μ + (((d : ℂ) + (c : ℂ)) / 2) • 1 + reflSum μ =
      E0 + (((c / 2 : ℝ) : ℂ)) • 1 := by
    dsimp only [E0]
    have hc : (((d : ℂ) + (c : ℂ)) / 2) = (d : ℂ) / 2 + ((c / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, add_smul]; abel
  have hminus : dunklEuler μ + (((d : ℂ) - (c : ℂ)) / 2) • 1 + reflSum μ =
      E0 - (((c / 2 : ℝ) : ℂ)) • 1 := by
    dsimp only [E0]
    have hc : (((d : ℂ) - (c : ℂ)) / 2) = (d : ℂ) / 2 - ((c / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hc, sub_smul]; abel
  rw [hplus, hminus]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    dunklInner_add_left μ hf, dunklInner_sub_right μ hg, dunklInner_smul_left,
    dunklInner_smul_right, Complex.conj_ofReal]
  dsimp only [E0]
  rw [dunklInner_dunklEuler_shifted_left μ hg hf]
  ring

section SchrodingerSelfAdjoint

/-- Formal self-adjointness of `coulombHamiltonian μ α` with respect to `dunklInner μ` on
`LinearMap.range (testFunctionToSmoothMap d)` (`d ≥ 1`). -/
theorem dunklInner_coulombHamiltonian_left {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (α : ℝ)
    {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ (coulombHamiltonian μ α g) f = dunklInner μ g (coulombHamiltonian μ α f) := by
  have h2 : starRingEnd ℂ (-((2 : ℂ)⁻¹)) = -((2 : ℂ)⁻¹) := by simp [map_ofNat]
  rw [coulombHamiltonian_def]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, dunklInner_sub_left μ hf,
    dunklInner_sub_right μ hg, dunklInner_smul_left, dunklInner_smul_right, h2,
    Complex.conj_ofReal, dunklInner_dunklLaplacian_left μ hg hf, dunklInner_radialInvOp_left]

/-- Formal self-adjointness of each deformed Laplace-Runge-Lenz vector component `lrlVector μ α i`
with respect to `dunklInner μ` on `LinearMap.range (testFunctionToSmoothMap d)` (`d ≥ 1`). -/
theorem dunklInner_lrlVector_left {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (α : ℝ) (i : Fin d)
    {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ (lrlVector μ α i g) f = dunklInner μ g (lrlVector μ α i f) := by
  set H3 : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) :=
    dunklEuler μ + (((d : ℂ) - 3) / 2) • 1 + reflSum μ
  have hH3_mem : H3 g ∈ LinearMap.range (testFunctionToSmoothMap d) :=
    pc_add (pc_add (dunklEuler_mem_range_testFunction μ) (pc_smul _ pc_one))
      (reflSum_mem_range_testFunction μ) hg
  have hLapX : dunklLaplacian μ * coordOp d i =
      coordOp d i * dunklLaplacian μ + (2 : ℂ) • dunklOp μ i := by
    have h := commutatorOp_dunklLaplacian_coordOp μ i
    rw [commutatorOp_def] at h; exact eq_add_of_sub_eq' h
  have ht1 : dunklInner μ ((-(coordOp d i * dunklLaplacian μ)) g) f =
      dunklInner μ g ((-(coordOp d i * dunklLaplacian μ) - (2 : ℂ) • dunklOp μ i) f) := by
    rw [LinearMap.neg_apply, dunklInner_neg_left, mul_apply_eq_comp, dunklInner_coordOp_left,
      dunklInner_dunklLaplacian_left μ hg (coordOp_mem_range_testFunction i hf),
      ← mul_apply_eq_comp, hLapX, LinearMap.add_apply, dunklInner_add_right μ hg,
      LinearMap.sub_apply, LinearMap.neg_apply, dunklInner_sub_right μ hg, dunklInner_neg_right]
    ring
  have ht2 : dunklInner μ ((dunklOp μ i * H3) g) f = dunklInner μ g
      (((dunklEuler μ + (((d : ℂ) + 3) / 2) • 1 + reflSum μ) * dunklOp μ i) f) := by
    have h3 : H3 = dunklEuler μ + (((d : ℂ) + ((-3 : ℝ) : ℂ)) / 2) • 1 + reflSum μ := by
      dsimp only [H3]; push_cast; ring_nf
    have h3' : dunklEuler μ + (((d : ℂ) - ((-3 : ℝ) : ℂ)) / 2) • 1 + reflSum μ =
        dunklEuler μ + (((d : ℂ) + 3) / 2) • 1 + reflSum μ := by push_cast; ring_nf
    rw [mul_apply_eq_comp, dunklInner_dunklOp_left μ i hH3_mem hf, h3,
      dunklInner_shiftedEuler_custom μ (-3) hg (dunklOp_mem_range_testFunction μ i hf), h3',
      neg_neg, mul_apply_eq_comp]
  have ht3 : dunklInner μ (((α : ℂ) • (coordOp d i * radialInvOp d)) g) f =
      dunklInner μ g (((α : ℂ) • (coordOp d i * radialInvOp d)) f) := by
    have hcomm : radialInvOp d * coordOp d i = coordOp d i * radialInvOp d :=
      ((commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_coordOp_radialInvOp d i)).symm
    rw [LinearMap.smul_apply, LinearMap.smul_apply, dunklInner_smul_left, dunklInner_smul_right,
      Complex.conj_ofReal, mul_apply_eq_comp, dunklInner_coordOp_left, dunklInner_radialInvOp_left,
      ← mul_apply_eq_comp, hcomm]
  have hcombine : (-(coordOp d i * dunklLaplacian μ) - (2 : ℂ) • dunklOp μ i) +
      (dunklEuler μ + (((d : ℂ) + 3) / 2) • 1 + reflSum μ) * dunklOp μ i -
      (α : ℂ) • (coordOp d i * radialInvOp d) = lrlVector μ α i := by
    rw [lrlVector_eq_right_dunklOp]
    have hd : (((d : ℂ) + 3) / 2) - 2 = (((d : ℂ) - 1) / 2) := by ring
    have hsub1 : (dunklEuler μ + (((d : ℂ) + 3) / 2) • 1 + reflSum μ) - (2 : ℂ) • 1 =
        dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ := by
      calc (dunklEuler μ + (((d : ℂ) + 3) / 2) • 1 + reflSum μ) - (2 : ℂ) • 1
          = dunklEuler μ +
              ((((d : ℂ) + 3) / 2) •
                  (1 : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)) -
                (2 : ℂ) • 1) +
              reflSum μ := by abel
        _ = dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ := by rw [← sub_smul, hd]
    rw [← hsub1, sub_mul, Algebra.smul_mul_assoc, one_mul]; abel
  nth_rw 1 [lrlVector_def]
  rw [LinearMap.sub_apply, LinearMap.add_apply, dunklInner_sub_left μ hf, dunklInner_add_left μ hf,
    ht1, ht2, ht3, ← dunklInner_add_right μ hg, ← LinearMap.add_apply, ← dunklInner_sub_right μ hg,
    ← LinearMap.sub_apply, hcombine]

/-- Polarized sum-of-squares identity `⟨ò g | f⟩_μ = ∑ i, ⟨Ã_i g | Ã_i f⟩_μ` on
`LinearMap.range (testFunctionToSmoothMap d)` (`d ≥ 1`). -/
theorem dunklInner_lrlVectorSq_eq_sum {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (α : ℝ)
    {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ (lrlVectorSq μ α g) f =
      ∑ i : Fin d, dunklInner μ (lrlVector μ α i g) (lrlVector μ α i f) := by
  rw [lrlVectorSq_def, LinearMap.sum_apply, dunklInner_sum_left μ _ _ hf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq, mul_apply_eq_comp]
  exact dunklInner_lrlVector_left μ α i (lrlVector_mem_range_testFunction μ α i hg) hf

/-- Formal self-adjointness of `lrlVectorSq μ α` with respect to `dunklInner μ` on
`LinearMap.range (testFunctionToSmoothMap d)` (`d ≥ 1`). -/
theorem dunklInner_lrlVectorSq_left {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (α : ℝ)
    {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ (lrlVectorSq μ α g) f = dunklInner μ g (lrlVectorSq μ α f) := by
  rw [dunklInner_lrlVectorSq_eq_sum μ α hg hf, lrlVectorSq_def, LinearMap.sum_apply,
    dunklInner_sum_right μ _ _ hg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq, mul_apply_eq_comp,
    dunklInner_lrlVector_left μ α i hg (lrlVector_mem_range_testFunction μ α i hf)]

/-- Nonnegativity `0 ≤ Re ⟨ò f | f⟩_μ` of `lrlVectorSq μ α` on
`LinearMap.range (testFunctionToSmoothMap d)` (`d ≥ 1`). -/
theorem dunklInner_lrlVectorSq_self_re_nonneg {d : ℕ} [NeZero d] (μ : Fin d → ℝ) (α : ℝ)
    {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    0 ≤ (dunklInner μ (lrlVectorSq μ α f) f).re := by
  rw [dunklInner_lrlVectorSq_eq_sum μ α hf hf, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ ↦ dunklInner_self_re_nonneg μ (lrlVector μ α i f)

/-- Formal self-adjointness of `deformedMetricDiag μ a` with respect to `dunklInner μ` on
`LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_deformedMetricDiag_left {d : ℕ} (μ : Fin d → ℝ) (a : Fin (d + 3))
    {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ (deformedMetricDiag μ a g) f = dunklInner μ g (deformedMetricDiag μ a f) := by
  rw [deformedMetricDiag_def]
  split_ifs with ha
  · have hc : starRingEnd ℂ (2 * (μ ⟨a.1, ha⟩ : ℂ)) = 2 * (μ ⟨a.1, ha⟩ : ℂ) := by
      simp [map_ofNat]
    simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply,
      dunklInner_add_left μ hf, dunklInner_add_right μ hg, dunklInner_smul_left,
      dunklInner_smul_right, hc, dunklInner_reflOp_left]
  · simp
  · simp [dunklInner_neg_left, dunklInner_neg_right]

/-- Formal self-adjointness of `deformedMetric μ a b` with respect to `dunklInner μ` on
`LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_deformedMetric_left {d : ℕ} (μ : Fin d → ℝ) (a b : Fin (d + 3))
    {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ (deformedMetric μ a b g) f = dunklInner μ g (deformedMetric μ a b f) := by
  rw [deformedMetric_def]
  split_ifs
  · exact dunklInner_deformedMetricDiag_left μ a hg hf
  · simp [dunklInner_zero_left, dunklInner_zero_right]

/-- Formal self-adjointness of `radialCasimir μ` with respect to `dunklInner μ` on
`LinearMap.range (testFunctionToSmoothMap d)` (`d ≥ 1`). -/
theorem dunklInner_radialCasimir_left {d : ℕ} [NeZero d] (μ : Fin d → ℝ)
    {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ (radialCasimir μ g) f = dunklInner μ g (radialCasimir μ f) := by
  have hshift : ∀ (c : ℝ) {u v : SmoothMap (regularLocusOpens d) ℂ},
      u ∈ LinearMap.range (testFunctionToSmoothMap d) →
      v ∈ LinearMap.range (testFunctionToSmoothMap d) →
      dunklInner μ (((c : ℂ) • 1 + reflSum μ) u) v =
        dunklInner μ u (((c : ℂ) • 1 + reflSum μ) v) := fun c u v hu hv ↦ by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
      dunklInner_add_left μ hv, dunklInner_add_right μ hu, dunklInner_smul_left,
      dunklInner_smul_right, Complex.conj_ofReal, dunklInner_reflSum_left μ hu hv]
  let c3 : ℝ := ((d : ℝ) - 3) / 2
  let c1 : ℝ := ((d : ℝ) - 1) / 2
  set P : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) := (c3 : ℂ) • 1 + reflSum μ
  set Q : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) := (c1 : ℂ) • 1 + reflSum μ
  have hcas : radialCasimir μ = dunklAngularSq μ + P * Q := by
    rw [radialCasimir_eq]; dsimp only [P, Q, c3, c1]; push_cast; rfl
  have hPQ : Q * P = P * Q := by
    dsimp only [P, Q]
    simp only [add_mul, mul_add, Algebra.smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_add, smul_smul]
    rw [mul_comm (c1 : ℂ) (c3 : ℂ)]; abel
  have hQ_mem : Q g ∈ LinearMap.range (testFunctionToSmoothMap d) :=
    pc_add (pc_smul _ pc_one) (reflSum_mem_range_testFunction μ) hg
  have hP_mem : P f ∈ LinearMap.range (testFunctionToSmoothMap d) :=
    pc_add (pc_smul _ pc_one) (reflSum_mem_range_testFunction μ) hf
  rw [hcas, LinearMap.add_apply, LinearMap.add_apply, dunklInner_add_left μ hf,
    dunklInner_add_right μ hg, dunklInner_dunklAngularSq_left μ hg hf, mul_apply_eq_comp,
    hshift c3 hQ_mem hf, hshift c1 hg hP_mem, ← mul_apply_eq_comp, hPQ]

end SchrodingerSelfAdjoint

/-! ### Part 3: Discrepancy 1 (Failure of Unweighted `L_{ab}^† = L_{ab}`) & Sturm Repair -/

section DiscrepancyOneAndSturmInner

/-- Exact formal adjoint identity `⟨T g | f⟩_μ = ⟨g | T f⟩_μ - i ⟨g | f⟩_μ` for `radialDilation`
with respect to the unweighted Dunkl inner product `dunklInner μ` on
`LinearMap.range (testFunctionToSmoothMap d)`. -/
theorem dunklInner_radialDilation_left {d : ℕ} (μ : Fin d → ℝ)
    {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    dunklInner μ (radialDilation μ g) f =
      dunklInner μ g (radialDilation μ f) - Complex.I * dunklInner μ g f := by
  have hm1 : radialDilation μ = (-Complex.I) •
      (dunklEuler μ + (((d : ℂ) + ((-1 : ℝ) : ℂ)) / 2) • 1 + reflSum μ) := by
    rw [radialDilation_def]; push_cast; ring_nf
  have hp1 : dunklEuler μ + (((d : ℂ) - ((-1 : ℝ) : ℂ)) / 2) • 1 + reflSum μ =
      (dunklEuler μ + (((d : ℂ) - 1) / 2) • 1 + reflSum μ) + 1 := by
    have hc : (((d : ℂ) - ((-1 : ℝ) : ℂ)) / 2) = (((d : ℂ) - 1) / 2) + 1 := by push_cast; ring
    rw [hc, add_smul, one_smul]; abel
  have hI : starRingEnd ℂ (-Complex.I) = Complex.I := by simp
  nth_rw 1 [hm1]
  rw [LinearMap.smul_apply, dunklInner_smul_left, hI,
    dunklInner_shiftedEuler_custom μ (-1) hg hf, hp1, LinearMap.add_apply, one_apply_eq_self,
    dunklInner_add_right μ hg, radialDilation_def, LinearMap.smul_apply, dunklInner_smul_right]
  ring

/-- For every nonzero `f ∈ LinearMap.range (testFunctionToSmoothMap d)`, `radialDilation μ` is
not symmetric at `f` with respect to `dunklInner μ`. -/
theorem dunklInner_radialDilation_self_ne {d : ℕ} (μ : Fin d → ℝ)
    {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) (hne : f ≠ 0) :
    dunklInner μ (radialDilation μ f) f ≠ dunklInner μ f (radialDilation μ f) := by
  intro heq
  have h := dunklInner_radialDilation_left μ hf hf
  rw [heq] at h
  have h0 : Complex.I * dunklInner μ f f = 0 := by linear_combination h
  rcases mul_eq_zero.mp h0 with hI | hff
  · exact Complex.I_ne_zero hI
  · exact hne ((dunklInner_self_eq_zero_iff μ hf).mp hff)

/-- Counterexample to `L_{ab}^† = L_{ab}` wrt `dunklInner μ`: for every `d ≥ 1`, `μ : Fin d → ℝ`,
and nonzero `f ∈ LinearMap.range (testFunctionToSmoothMap d)`, `L_{d+1, d+2}`
(`dynGen μ (Fin.natAdd d 0) (Fin.natAdd d 1)`) fails `⟨L_{ab} f | f⟩_μ = ⟨f | L_{ab} f⟩_μ`. -/
theorem dunklInner_dynGen_natAdd_zero_one_self_ne {d : ℕ} [NeZero d] (μ : Fin d → ℝ)
    {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) (hne : f ≠ 0) :
    dunklInner μ (dynGen μ (Fin.natAdd d 0) (Fin.natAdd d 1) f) f ≠
      dunklInner μ f (dynGen μ (Fin.natAdd d 0) (Fin.natAdd d 1) f) := by
  rw [dynGen_natAdd_zero_one]; exact dunklInner_radialDilation_self_ne μ hf hne

/-- Shared-carrier counterexample to unweighted symmetry `L_{ab}^† = L_{ab}` wrt `\label{eq:sp}`
(`dunklInner μ`, Section 3, lines 266 & 286): for every `d ≥ 1` and every multiplicity tuple
`μ : Fin d → ℝ`, there exists a nonzero `f ∈ LinearMap.range (testFunctionToSmoothMap d)` at which
`L_{d+1, d+2} = dynGen μ (Fin.natAdd d 0) (Fin.natAdd d 1)` is not symmetric wrt `dunklInner μ`. -/
theorem counterexample_dynGen_dunklInner_symm {d : ℕ} [NeZero d] (μ : Fin d → ℝ) :
    ∃ f : SmoothMap (regularLocusOpens d) ℂ,
      f ∈ LinearMap.range (testFunctionToSmoothMap d) ∧ f ≠ 0 ∧
        dunklInner μ (dynGen μ (Fin.natAdd d 0) (Fin.natAdd d 1) f) f ≠
          dunklInner μ f (dynGen μ (Fin.natAdd d 0) (Fin.natAdd d 1) f) := by
  obtain ⟨f, hf, hf_ne⟩ := exists_ne_zero_mem_range_testFunction d
  exact ⟨f, hf, hf_ne, dunklInner_dynGen_natAdd_zero_one_self_ne μ hf hf_ne⟩

/-- In every dimension `d ≥ 1` and for every multiplicity tuple `μ : Fin d → ℝ`, there exist
indices `a, b : Fin (d + 3)` and a nonzero `f ∈ LinearMap.range (testFunctionToSmoothMap d)`
refuting symmetry of `dynGen μ a b` with respect to `dunklInner μ`. -/
theorem exists_mem_range_testFunction_dynGen_not_dunklInner_symm {d : ℕ} [NeZero d]
    (μ : Fin d → ℝ) :
    ∃ (a b : Fin (d + 3)) (f : SmoothMap (regularLocusOpens d) ℂ),
      f ∈ LinearMap.range (testFunctionToSmoothMap d) ∧ f ≠ 0 ∧
        dunklInner μ (dynGen μ a b f) f ≠ dunklInner μ f (dynGen μ a b f) := by
  obtain ⟨f, hf, hf_ne, hnsym⟩ := counterexample_dynGen_dunklInner_symm μ
  exact ⟨Fin.natAdd d 0, Fin.natAdd d 1, f, hf, hf_ne, hnsym⟩

/-- Explicit positive-multiplicity witness (`∀ i, 0 < μ i`) refuting `L_{ab}^† = L_{ab}` with
respect to `dunklInner μ` on `LinearMap.range (testFunctionToSmoothMap d)` (`d ≥ 1`). -/
theorem exists_pos_multiplicity_dynGen_not_dunklInner_symm {d : ℕ} [NeZero d] :
    ∃ (μ : Fin d → ℝ) (a b : Fin (d + 3)) (f : SmoothMap (regularLocusOpens d) ℂ),
      (∀ i, 0 < μ i) ∧ f ∈ LinearMap.range (testFunctionToSmoothMap d) ∧ f ≠ 0 ∧
        dunklInner μ (dynGen μ a b f) f ≠ dunklInner μ f (dynGen μ a b f) := by
  obtain ⟨a, b, f, hf, hne, hnsym⟩ :=
    exists_mem_range_testFunction_dynGen_not_dunklInner_symm (fun _ : Fin d ↦ (1 : ℝ))
  exact ⟨fun _ ↦ 1, a, b, f, fun _ ↦ zero_lt_one, hf, hne, hnsym⟩

/-- Sturm-weighted Dunkl sesquilinear inner product `⟨g | r⁻¹ f⟩_μ` on
`SmoothMap (regularLocusOpens d) ℂ` (`d ≥ 1`), repairing formal self-adjointness of `L_{ab}`,
`Q²`, `K`, `B_i`, and `B²`. -/
def sturmDunklInner {d : ℕ} [NeZero d] (μ : Fin d → ℝ)
    (g f : SmoothMap (regularLocusOpens d) ℂ) : ℂ :=
  dunklInner μ g (radialInvOp d f)

/-- Definitional formula `sturmDunklInner μ g f = dunklInner μ g (radialInvOp d f)`. -/
theorem sturmDunklInner_def {d : ℕ} [NeZero d] (μ : Fin d → ℝ)
    (g f : SmoothMap (regularLocusOpens d) ℂ) :
    sturmDunklInner μ g f = dunklInner μ g (radialInvOp d f) := by rfl

section SturmInnerAPI
variable {d : ℕ} [NeZero d] (μ : Fin d → ℝ)

private theorem sdi_zero_left (f : SmoothMap (regularLocusOpens d) ℂ) :
    sturmDunklInner μ 0 f = 0 :=
  dunklInner_zero_left μ _
private theorem sdi_zero_right (g : SmoothMap (regularLocusOpens d) ℂ) :
    sturmDunklInner μ g 0 = 0 := by
  rw [sturmDunklInner_def, map_zero, dunklInner_zero_right]
private theorem sdi_add_left {g₁ g₂ f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmDunklInner μ (g₁ + g₂) f = sturmDunklInner μ g₁ f + sturmDunklInner μ g₂ f :=
  dunklInner_add_left μ (radialInvOp_mem_range_testFunction hf)
private theorem sdi_add_right {g f₁ f₂ : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmDunklInner μ g (f₁ + f₂) = sturmDunklInner μ g f₁ + sturmDunklInner μ g f₂ := by
  rw [sturmDunklInner_def, map_add, dunklInner_add_right μ hg]; rfl
private theorem sdi_neg_left (g f : SmoothMap (regularLocusOpens d) ℂ) :
    sturmDunklInner μ (-g) f = -sturmDunklInner μ g f := dunklInner_neg_left μ g _
private theorem sdi_neg_right (g f : SmoothMap (regularLocusOpens d) ℂ) :
    sturmDunklInner μ g (-f) = -sturmDunklInner μ g f := by
  rw [sturmDunklInner_def, map_neg, dunklInner_neg_right]; rfl
private theorem sdi_sub_left {g₁ g₂ f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmDunklInner μ (g₁ - g₂) f = sturmDunklInner μ g₁ f - sturmDunklInner μ g₂ f :=
  dunklInner_sub_left μ (radialInvOp_mem_range_testFunction hf)
private theorem sdi_sub_right {g f₁ f₂ : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmDunklInner μ g (f₁ - f₂) = sturmDunklInner μ g f₁ - sturmDunklInner μ g f₂ := by
  rw [sturmDunklInner_def, map_sub, dunklInner_sub_right μ hg]; rfl
private theorem sdi_smul_left (c : ℂ) (g f : SmoothMap (regularLocusOpens d) ℂ) :
    sturmDunklInner μ (c • g) f = starRingEnd ℂ c * sturmDunklInner μ g f :=
  dunklInner_smul_left μ c g _
private theorem sdi_smul_right (c : ℂ) (g f : SmoothMap (regularLocusOpens d) ℂ) :
    sturmDunklInner μ g (c • f) = c * sturmDunklInner μ g f := by
  rw [sturmDunklInner_def, map_smul, dunklInner_smul_right]; rfl

/-- Conjugate symmetry `star ⟨g | f⟩_{μ,S} = ⟨f | g⟩_{μ,S}` of `sturmDunklInner μ`. -/
@[simp] theorem star_sturmDunklInner (g f : SmoothMap (regularLocusOpens d) ℂ) :
    star (sturmDunklInner μ g f) = sturmDunklInner μ f g := by
  rw [sturmDunklInner_def, star_dunklInner, dunklInner_radialInvOp_left, sturmDunklInner_def]

private theorem sturmDunklInner_self_eq_integral (f : SmoothMap (regularLocusOpens d) ℂ) :
    sturmDunklInner μ f f =
      ((∫ x : EuclideanSpace ℝ (Fin d),
        ‖x‖⁻¹ * Complex.normSq (f.extend x) * dunklWeight μ x : ℝ) : ℂ) := by
  rw [sturmDunklInner_def, dunklInner_def, ← integral_complex_ofReal]
  congr 1; ext x
  rw [extend_radialInvOp,
    show starRingEnd ℂ (f.extend x) * ((‖x‖ : ℂ)⁻¹ * f.extend x) * (dunklWeight μ x : ℂ) =
      (‖x‖ : ℂ)⁻¹ * (f.extend x * starRingEnd ℂ (f.extend x)) *
        (dunklWeight μ x : ℂ) by ring,
    Complex.mul_conj]
  push_cast; ring

/-- Reality `Im ⟨f | f⟩_{μ,S} = 0` of `sturmDunklInner μ`. -/
@[simp] theorem sturmDunklInner_self_im (f : SmoothMap (regularLocusOpens d) ℂ) :
    (sturmDunklInner μ f f).im = 0 := by
  rw [sturmDunklInner_self_eq_integral, Complex.ofReal_im]

/-- Every Sturm self-inner-product equals the complex coercion of its real part. -/
theorem sturmDunklInner_self_eq_ofReal_re (f : SmoothMap (regularLocusOpens d) ℂ) :
    sturmDunklInner μ f f = ((sturmDunklInner μ f f).re : ℂ) :=
  Complex.ext rfl (by simp)

/-- Nonnegativity `0 ≤ Re ⟨f | f⟩_{μ,S}` of `sturmDunklInner μ` on
`SmoothMap (regularLocusOpens d) ℂ`. -/
theorem sturmDunklInner_self_re_nonneg (f : SmoothMap (regularLocusOpens d) ℂ) :
    0 ≤ (sturmDunklInner μ f f).re := by
  rw [sturmDunklInner_self_eq_integral, Complex.ofReal_re]
  exact MeasureTheory.integral_nonneg fun x ↦
    mul_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg x)) (Complex.normSq_nonneg (f.extend x)))
      (dunklWeight_nonneg μ x)

/-- Positive-definiteness `sturmDunklInner μ f f = 0 ↔ f = 0` on
`LinearMap.range (testFunctionToSmoothMap d)` (`d ≥ 1`). -/
theorem sturmDunklInner_self_eq_zero_iff {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmDunklInner μ f f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ ‖x‖⁻¹ * Complex.normSq (f.extend x) * dunklWeight μ x
    have hψ_eq : ψ = fun x ↦ Complex.reCLM
        (starRingEnd ℂ (f.extend x) * (radialInvOp d f).extend x * (dunklWeight μ x : ℂ)) := by
      ext x
      have hc : starRingEnd ℂ (f.extend x) * (radialInvOp d f).extend x *
          (dunklWeight μ x : ℂ) = ((ψ x : ℝ) : ℂ) := by
        dsimp only [ψ]
        rw [extend_radialInvOp,
          show starRingEnd ℂ (f.extend x) * ((‖x‖ : ℂ)⁻¹ * f.extend x) *
              (dunklWeight μ x : ℂ) =
            (‖x‖ : ℂ)⁻¹ * (f.extend x * starRingEnd ℂ (f.extend x)) *
              (dunklWeight μ x : ℂ) by ring,
          Complex.mul_conj]
        push_cast; ring
      rw [Complex.reCLM_apply, hc, Complex.ofReal_re]
    have hψ_cont : Continuous ψ := by
      rw [hψ_eq]
      exact Complex.reCLM.continuous.comp (contDiff_integrand_dunklInner μ (.inl hf)).continuous
    have hψ_int : MeasureTheory.Integrable ψ := by
      rw [hψ_eq]
      exact Complex.reCLM.integrable_comp (integrable_integrand_dunklInner μ (.inl hf))
    have hψ_nonneg : ∀ x, 0 ≤ ψ x := fun x ↦
      mul_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg x)) (Complex.normSq_nonneg (f.extend x)))
        (dunklWeight_nonneg μ x)
    have hint0 : ∫ x, ψ x = 0 := by
      have hre := congrArg Complex.re h0
      rwa [sturmDunklInner_self_eq_integral, Complex.ofReal_re] at hre
    have hae : ψ =ᵐ[MeasureTheory.volume] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall hψ_nonneg) hψ_int).mp hint0
    have hall : ψ = 0 := MeasureTheory.Measure.eq_of_ae_eq hae hψ_cont continuous_zero
    refine SmoothMap.ext fun x ↦ ?_
    have hψx : ψ x.1 = 0 := congrFun hall x.1
    dsimp only [ψ] at hψx
    rw [SmoothMap.extend_coe] at hψx
    rw [IsZeroApply.zero_apply]
    have hx : x.1 ∈ regularLocus d := mem_regularLocusOpens_iff_mem_regularLocus.mp x.2
    rcases mul_eq_zero.mp hψx with h1 | hwx
    · rcases mul_eq_zero.mp h1 with hnx | hfx
      · exact absurd hnx (inv_ne_zero (norm_ne_zero_of_mem_regularLocus hx))
      · exact Complex.normSq_eq_zero.mp hfx
    · exact absurd hwx (dunklWeight_pos_of_mem μ hx).ne'
  · rintro rfl; exact sdi_zero_left μ 0

/-- Strict positivity `0 < (sturmDunklInner μ f f).re` for nonzero
`f ∈ LinearMap.range (testFunctionToSmoothMap d)` (`d ≥ 1`). -/
theorem sturmDunklInner_self_re_pos_of_ne_zero {f : SmoothMap (regularLocusOpens d) ℂ}
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) (hne : f ≠ 0) :
    0 < (sturmDunklInner μ f f).re := by
  refine lt_of_le_of_ne (sturmDunklInner_self_re_nonneg μ f) fun hre ↦ hne ?_
  apply (sturmDunklInner_self_eq_zero_iff μ hf).mp
  rw [sturmDunklInner_self_eq_ofReal_re, ← hre, Complex.ofReal_zero]

private theorem sdi_radialOp_mul_of_dunklInner_symm
    {S : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)}
    (hS : ∀ {u v : SmoothMap (regularLocusOpens d) ℂ},
      u ∈ LinearMap.range (testFunctionToSmoothMap d) →
      v ∈ LinearMap.range (testFunctionToSmoothMap d) →
      dunklInner μ (S u) v = dunklInner μ u (S v))
    {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmDunklInner μ ((radialOp d * S) g) f = sturmDunklInner μ g ((radialOp d * S) f) := by
  have h1 : radialOp d (radialInvOp d f) = f := by
    rw [← mul_apply_eq_comp, radialOp_mul_radialInvOp, one_apply_eq_self]
  have h2 : radialInvOp d (radialOp d (S f)) = S f := by
    rw [← mul_apply_eq_comp, radialInvOp_mul_radialOp, one_apply_eq_self]
  rw [sturmDunklInner_def, sturmDunklInner_def, mul_apply_eq_comp, mul_apply_eq_comp,
    dunklInner_radialOp_left, h1, hS hg hf, h2]

private theorem sdi_commutatorOp_of_symm
    {X Y : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)}
    (hX_mem : PreservesCompact d X) (hY_mem : PreservesCompact d Y)
    (hX : ∀ {u v}, u ∈ LinearMap.range (testFunctionToSmoothMap d) →
      v ∈ LinearMap.range (testFunctionToSmoothMap d) →
      sturmDunklInner μ (X u) v = sturmDunklInner μ u (X v))
    (hY : ∀ {u v}, u ∈ LinearMap.range (testFunctionToSmoothMap d) →
      v ∈ LinearMap.range (testFunctionToSmoothMap d) →
      sturmDunklInner μ (Y u) v = sturmDunklInner μ u (Y v))
    {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmDunklInner μ (((-Complex.I) • commutatorOp X Y) g) f =
      sturmDunklInner μ g (((-Complex.I) • commutatorOp X Y) f) := by
  have hI : starRingEnd ℂ (-Complex.I) = Complex.I := by simp
  rw [LinearMap.smul_apply, LinearMap.smul_apply, sdi_smul_left, sdi_smul_right, hI,
    commutatorOp_apply, commutatorOp_apply, sdi_sub_left μ hf, sdi_sub_right μ hg,
    hX (hY_mem hg) hf, hY hg (hX_mem hf), hY (hX_mem hg) hf, hX hg (hY_mem hf)]
  ring

private theorem sdi_sq_of_symm
    {X : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)}
    (hX_mem : PreservesCompact d X)
    (hX : ∀ {u v}, u ∈ LinearMap.range (testFunctionToSmoothMap d) →
      v ∈ LinearMap.range (testFunctionToSmoothMap d) →
      sturmDunklInner μ (X u) v = sturmDunklInner μ u (X v))
    {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmDunklInner μ ((X ^ 2) g) f = sturmDunklInner μ g ((X ^ 2) f) := by
  rw [sq, mul_apply_eq_comp, mul_apply_eq_comp, hX (hX_mem hg) hf, hX hg (hX_mem hf)]

/-- Formal self-adjointness of `radialGammaZero μ` wrt `sturmDunklInner μ` on
`LinearMap.range (testFunctionToSmoothMap d)` (`d ≥ 1`). -/
theorem sturmDunklInner_radialGammaZero_left {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmDunklInner μ (radialGammaZero μ g) f = sturmDunklInner μ g (radialGammaZero μ f) := by
  have h2 : starRingEnd ℂ ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp [map_ofNat]
  rw [radialGammaZero_def, LinearMap.smul_apply, LinearMap.smul_apply, sdi_smul_left,
    sdi_smul_right, h2]
  congr 1
  refine sdi_radialOp_mul_of_dunklInner_symm μ (fun hu hv ↦ ?_) hg hf
  simp only [LinearMap.add_apply, LinearMap.neg_apply, one_apply_eq_self, dunklInner_add_left μ hv,
    dunklInner_add_right μ hu, dunklInner_neg_left, dunklInner_neg_right,
    dunklInner_dunklLaplacian_left μ hu hv]

/-- Formal self-adjointness of `radialGammaLast μ` wrt `sturmDunklInner μ` on
`LinearMap.range (testFunctionToSmoothMap d)` (`d ≥ 1`). -/
theorem sturmDunklInner_radialGammaLast_left {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmDunklInner μ (radialGammaLast μ g) f = sturmDunklInner μ g (radialGammaLast μ f) := by
  have h2 : starRingEnd ℂ ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp [map_ofNat]
  rw [radialGammaLast_def, LinearMap.smul_apply, LinearMap.smul_apply, sdi_smul_left,
    sdi_smul_right, h2]
  congr 1
  refine sdi_radialOp_mul_of_dunklInner_symm μ (fun hu hv ↦ ?_) hg hf
  simp only [LinearMap.sub_apply, LinearMap.neg_apply, one_apply_eq_self, dunklInner_sub_left μ hv,
    dunklInner_sub_right μ hu, dunklInner_neg_left, dunklInner_neg_right,
    dunklInner_dunklLaplacian_left μ hu hv]

/-- Formal self-adjointness of `radialDilation μ` wrt `sturmDunklInner μ` on
`LinearMap.range (testFunctionToSmoothMap d)` (`d ≥ 1`). -/
theorem sturmDunklInner_radialDilation_left {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmDunklInner μ (radialDilation μ g) f = sturmDunklInner μ g (radialDilation μ f) := by
  have hcomm : commutatorOp (radialDilation μ) (radialInvOp d) = Complex.I • radialInvOp d := by
    rw [radialDilation_def, add_right_comm (dunklEuler μ), commutatorOp_smul_left,
      commutatorOp_add_left, commutatorOp_dunklEuler_add_reflSum_radialInvOp,
      commutatorOp_smul_left, commutatorOp_one_left, smul_zero, add_zero, smul_neg, neg_smul,
      neg_neg]
  have hTr : radialDilation μ (radialInvOp d f) =
      radialInvOp d (radialDilation μ f) + Complex.I • radialInvOp d f := by
    have h := congrArg (fun L : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ) ↦ L f) hcomm
    rw [commutatorOp_apply, LinearMap.smul_apply] at h; exact eq_add_of_sub_eq' h
  have hrf : radialInvOp d f ∈ LinearMap.range (testFunctionToSmoothMap d) :=
    radialInvOp_mem_range_testFunction hf
  rw [sturmDunklInner_def, dunklInner_radialDilation_left μ hg hrf, hTr, dunklInner_add_right μ hg,
    dunklInner_smul_right, sturmDunklInner_def]
  ring

/-- Formal self-adjointness of `radialCasimir μ` wrt `sturmDunklInner μ` on
`LinearMap.range (testFunctionToSmoothMap d)` (`d ≥ 1`). -/
theorem sturmDunklInner_radialCasimir_left {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmDunklInner μ (radialCasimir μ g) f = sturmDunklInner μ g (radialCasimir μ f) := by
  rw [radialCasimir_def, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.sub_apply,
    LinearMap.sub_apply, sdi_sub_left μ hf, sdi_sub_left μ hf, sdi_sub_right μ hg,
    sdi_sub_right μ hg,
    sdi_sq_of_symm μ (radialGammaZero_mem_range_testFunction μ)
      (sturmDunklInner_radialGammaZero_left μ) hg hf,
    sdi_sq_of_symm μ (radialGammaLast_mem_range_testFunction μ)
      (sturmDunklInner_radialGammaLast_left μ) hg hf,
    sdi_sq_of_symm μ (radialDilation_mem_range_testFunction μ)
      (sturmDunklInner_radialDilation_left μ) hg hf]

/-- Formal self-adjointness of `dynGamma μ i` wrt `sturmDunklInner μ` on
`LinearMap.range (testFunctionToSmoothMap d)` (`d ≥ 1`). -/
theorem sturmDunklInner_dynGamma_left (i : Fin d) {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmDunklInner μ (dynGamma μ i g) f = sturmDunklInner μ g (dynGamma μ i f) := by
  have heq : dynGamma μ i = radialOp d * ((-Complex.I) • dunklOp μ i) := by
    rw [dynGamma_def, mul_smul_comm]
  have hI : starRingEnd ℂ (-Complex.I) = Complex.I := by simp
  rw [heq]
  refine sdi_radialOp_mul_of_dunklInner_symm μ (fun hu hv ↦ ?_) hg hf
  rw [LinearMap.smul_apply, LinearMap.smul_apply, dunklInner_smul_left, dunklInner_smul_right, hI,
    dunklInner_dunklOp_left μ i hu hv]; ring

/-- Formal self-adjointness of `dunklAngular μ i j` wrt `sturmDunklInner μ` on
`LinearMap.range (testFunctionToSmoothMap d)` (`d ≥ 1`). -/
theorem sturmDunklInner_dunklAngular_left (i j : Fin d) {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmDunklInner μ (dunklAngular μ i j g) f = sturmDunklInner μ g (dunklAngular μ i j f) := by
  have hcomm : dunklAngular μ i j * radialInvOp d = radialInvOp d * dunklAngular μ i j :=
    ((commutatorOp_eq_zero_iff_mul _ _).mp (commutatorOp_radialInvOp_dunklAngular μ i j)).symm
  rw [sturmDunklInner_def, dunklInner_dunklAngular_left μ i j hg
    (radialInvOp_mem_range_testFunction hf), ← mul_apply_eq_comp, hcomm, mul_apply_eq_comp,
    sturmDunklInner_def]

/-- Formal self-adjointness of `dynA μ i` wrt `sturmDunklInner μ` on
`LinearMap.range (testFunctionToSmoothMap d)` (`d ≥ 1`). -/
theorem sturmDunklInner_dynA_left (i : Fin d) {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmDunklInner μ (dynA μ i g) f = sturmDunklInner μ g (dynA μ i f) := by
  have hA : dynA μ i = (-Complex.I) • commutatorOp (radialGammaLast μ) (dynGamma μ i) := by
    rw [commutatorOp_radialGammaLast_dynGamma, smul_smul,
      show (-Complex.I) * Complex.I = 1 by simp, one_smul]
  rw [hA]
  exact sdi_commutatorOp_of_symm μ (radialGammaLast_mem_range_testFunction μ)
    (dynGamma_mem_range_testFunction μ i) (sturmDunklInner_radialGammaLast_left μ)
    (sturmDunklInner_dynGamma_left μ i) hg hf

/-- Formal self-adjointness of `dynM μ i` wrt `sturmDunklInner μ` on
`LinearMap.range (testFunctionToSmoothMap d)` (`d ≥ 1`). -/
theorem sturmDunklInner_dynM_left (i : Fin d) {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmDunklInner μ (dynM μ i g) f = sturmDunklInner μ g (dynM μ i f) := by
  have hM : dynM μ i = (-Complex.I) • commutatorOp (radialGammaZero μ) (dynGamma μ i) := by
    rw [commutatorOp_radialGammaZero_dynGamma, smul_smul,
      show (-Complex.I) * Complex.I = 1 by simp, one_smul]
  rw [hM]
  exact sdi_commutatorOp_of_symm μ (radialGammaZero_mem_range_testFunction μ)
    (dynGamma_mem_range_testFunction μ i) (sturmDunklInner_radialGammaZero_left μ)
    (sturmDunklInner_dynGamma_left μ i) hg hf

private theorem sdi_neg_op {L : Module.End ℂ (SmoothMap (regularLocusOpens d) ℂ)}
    {g f : SmoothMap (regularLocusOpens d) ℂ}
    (h : sturmDunklInner μ (L g) f = sturmDunklInner μ g (L f)) :
    sturmDunklInner μ ((-L) g) f = sturmDunklInner μ g ((-L) f) := by
  rw [LinearMap.neg_apply, LinearMap.neg_apply, sdi_neg_left, sdi_neg_right, h]

/-- Sharp repair of dynamical-algebra Hermiticity: every generator `dynGen μ a b`
(`a, b : Fin (d + 3)`) is formally self-adjoint with respect to `sturmDunklInner μ` on
`LinearMap.range (testFunctionToSmoothMap d)` (`d ≥ 1`). -/
theorem sturmDunklInner_dynGen_left (a b : Fin (d + 3))
    {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmDunklInner μ (dynGen μ a b g) f = sturmDunklInner μ g (dynGen μ a b f) := by
  refine fin_add_three_cases
    (P := fun x ↦ sturmDunklInner μ (dynGen μ x b g) f = sturmDunklInner μ g (dynGen μ x b f))
    (fun i ↦ ?_) ?_ ?_ ?_ a
  · refine fin_add_three_cases
      (P := fun y ↦ sturmDunklInner μ (dynGen μ (Fin.castAdd 3 i) y g) f =
        sturmDunklInner μ g (dynGen μ (Fin.castAdd 3 i) y f))
      (fun j ↦ by simpa using sturmDunklInner_dunklAngular_left μ i j hg hf)
      (by simpa using sturmDunklInner_dynA_left μ i hg hf)
      (by simpa using sturmDunklInner_dynM_left μ i hg hf)
      (by simpa using sturmDunklInner_dynGamma_left μ i hg hf) b
  · refine fin_add_three_cases
      (P := fun y ↦ sturmDunklInner μ (dynGen μ (Fin.natAdd d 0) y g) f =
        sturmDunklInner μ g (dynGen μ (Fin.natAdd d 0) y f))
      (fun j ↦ by simpa using sdi_neg_op μ (sturmDunklInner_dynA_left μ j hg hf))
      (by simp [sdi_zero_left, sdi_zero_right])
      (by simpa using sturmDunklInner_radialDilation_left μ hg hf)
      (by simpa using sturmDunklInner_radialGammaLast_left μ hg hf) b
  · refine fin_add_three_cases
      (P := fun y ↦ sturmDunklInner μ (dynGen μ (Fin.natAdd d 1) y g) f =
        sturmDunklInner μ g (dynGen μ (Fin.natAdd d 1) y f))
      (fun j ↦ by simpa using sdi_neg_op μ (sturmDunklInner_dynM_left μ j hg hf))
      (by simpa using sdi_neg_op μ (sturmDunklInner_radialDilation_left μ hg hf))
      (by simp [sdi_zero_left, sdi_zero_right])
      (by simpa using sturmDunklInner_radialGammaZero_left μ hg hf) b
  · refine fin_add_three_cases
      (P := fun y ↦ sturmDunklInner μ (dynGen μ (Fin.natAdd d 2) y g) f =
        sturmDunklInner μ g (dynGen μ (Fin.natAdd d 2) y f))
      (fun j ↦ by simpa using sdi_neg_op μ (sturmDunklInner_dynGamma_left μ j hg hf))
      (by simpa using sdi_neg_op μ (sturmDunklInner_radialGammaLast_left μ hg hf))
      (by simpa using sdi_neg_op μ (sturmDunklInner_radialGammaZero_left μ hg hf))
      (by simp [sdi_zero_left, sdi_zero_right]) b

/-- Formal self-adjointness of `sturmOperator μ E` wrt `sturmDunklInner μ` on
`LinearMap.range (testFunctionToSmoothMap d)` (`d ≥ 1`). -/
theorem sturmDunklInner_sturmOperator_left (E : ℝ) {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmDunklInner μ (sturmOperator μ E g) f = sturmDunklInner μ g (sturmOperator μ E f) := by
  have hc1 : starRingEnd ℂ ((2 : ℂ)⁻¹ * ((1 - 2 * E : ℝ) : ℂ)) =
      (2 : ℂ)⁻¹ * ((1 - 2 * E : ℝ) : ℂ) := by simp [map_ofNat]
  have hc2 : starRingEnd ℂ ((2 : ℂ)⁻¹ * ((1 + 2 * E : ℝ) : ℂ)) =
      (2 : ℂ)⁻¹ * ((1 + 2 * E : ℝ) : ℂ) := by simp [map_ofNat]
  rw [sturmOperator_eq_linear_comb μ E]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, sdi_add_left μ hf, sdi_add_right μ hg,
    sdi_smul_left, sdi_smul_right, hc1, hc2, sturmDunklInner_radialGammaZero_left μ hg hf,
    sturmDunklInner_radialGammaLast_left μ hg hf]

/-- Formal self-adjointness of `sturmB μ E i` wrt `sturmDunklInner μ` on
`LinearMap.range (testFunctionToSmoothMap d)` (`d ≥ 1`). -/
theorem sturmDunklInner_sturmB_left (E : ℝ) (i : Fin d)
    {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmDunklInner μ (sturmB μ E i g) f = sturmDunklInner μ g (sturmB μ E i f) := by
  have h2 : starRingEnd ℂ ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp [map_ofNat]
  rw [sturmB_def]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, sdi_smul_left, sdi_smul_right, h2,
    sdi_add_left μ hf, sdi_add_right μ hg, Complex.conj_ofReal,
    sturmDunklInner_dynA_left μ i hg hf, sturmDunklInner_dynM_left μ i hg hf]

/-- Formal self-adjointness of `sturmBSq μ E` wrt `sturmDunklInner μ` on
`LinearMap.range (testFunctionToSmoothMap d)` (`d ≥ 1`). -/
theorem sturmDunklInner_sturmBSq_left (E : ℝ) {g f : SmoothMap (regularLocusOpens d) ℂ}
    (hg : g ∈ LinearMap.range (testFunctionToSmoothMap d))
    (hf : f ∈ LinearMap.range (testFunctionToSmoothMap d)) :
    sturmDunklInner μ (sturmBSq μ E g) f = sturmDunklInner μ g (sturmBSq μ E f) := by
  rw [sturmBSq_def, sturmDunklInner_def, sturmDunklInner_def, LinearMap.sum_apply,
    LinearMap.sum_apply, map_sum,
    dunklInner_sum_left μ _ _ (radialInvOp_mem_range_testFunction hf),
    dunklInner_sum_right μ _ _ hg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← sturmDunklInner_def, ← sturmDunklInner_def, sq, mul_apply_eq_comp, mul_apply_eq_comp,
    sturmDunklInner_sturmB_left μ E i (sturmB_mem_range_testFunction μ E i hg) hf,
    sturmDunklInner_sturmB_left μ E i hg (sturmB_mem_range_testFunction μ E i hf)]

end SturmInnerAPI
end DiscrepancyOneAndSturmInner

end Papers.arxiv_2410_07862
