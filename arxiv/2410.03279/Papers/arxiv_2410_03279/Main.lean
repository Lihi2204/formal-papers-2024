module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maryam Mohammadi, Alvise Sommariva, Marco
   Vianello, "Unisolvence of Kansa collocation for elliptic equations by polyharmonic splines
   with random fictitious centers", arXiv:2410.03279, https://arxiv.org/abs/2410.03279. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03279.InductiveStep

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Almost-Sure Nonsingularity and Unisolvence of Kansa Collocation (`arXiv:2410.03279`)

This module formalizes Theorem 1, its $L^1_+(\mathbb{R}^d)$ and infinite-sequence specializations,
the sharp necessary and sufficient condition on Neumann boundary normals, and almost-sure unique
$C^2(\mathbb{R}^d)$ collocation solvability from Section 2 (`elliptic4.tex`, lines 165–287) of
Mohammadi, Sommariva, and Vianello, *"Unisolvence of Kansa collocation for elliptic equations by
polyharmonic splines with random fictitious centers"* (`arXiv:2410.03279`), under standard Lean
axioms:

1. **Theorem 1: almost-sure nonsingularity of $K_N$**:
   * `kansaMatrix_ae_isUnit`, `kansaMatrix_prob_det_eq_zero`, and `kansaMatrix_prob_det_ne_zero`.
   * `kansaMatrix_ae_isUnit_hasPDF`, `kansaMatrix_prob_det_ne_zero_hasPDF`,
     `kansaMatrix_prob_det_ne_zero_succ_hasPDF`, `kansaMatrix_prob_det_ne_zero_withDensity`,
     `kansaMatrix_hasPDF_and_prob_det_ne_zero_of_density`, and
     `kansaMatrix_prob_det_ne_zero_of_l1_sequence`.
2. **Sharp Neumann-normal necessity and biconditional characterization**:
   * `det_kansaMatrix_eq_zero_of_neumann_normal_eq_zero` and
     `kansaMatrix_prob_det_ne_zero_iff_neumann_normal_ne_zero`.
3. **Global $C^2(\mathbb{R}^d)$ collocation interpolant and almost-sure unique solvability**:
   * `kansaInterpolant`, `contDiff_kansaInterpolant`, `kansaInterpolant_solves_bvp`, and
     `kansaMatrix_ae_existsUnique_sol`.

## Source correspondence

`elliptic4.tex` (Section 2, lines 165–287):
* Main theorem statement and probability-1 specializations (lines 166–171, 279–287):
  `kansaMatrix_ae_isUnit`, `kansaMatrix_prob_det_eq_zero`, `kansaMatrix_prob_det_ne_zero`,
  `kansaMatrix_ae_isUnit_hasPDF`, `kansaMatrix_prob_det_ne_zero_hasPDF`,
  `kansaMatrix_prob_det_ne_zero_succ_hasPDF`, `kansaMatrix_prob_det_ne_zero_withDensity`,
  `kansaMatrix_hasPDF_and_prob_det_ne_zero_of_density`,
  `kansaMatrix_prob_det_ne_zero_of_l1_sequence`,
  `det_kansaMatrix_eq_zero_of_neumann_normal_eq_zero`,
  `kansaMatrix_prob_det_ne_zero_iff_neumann_normal_ne_zero`.
* Collocation interpolant and almost-sure unisolvence (lines 90–98, 166–171): `kansaInterpolant`,
  `contDiff_kansaInterpolant`, `kansaInterpolant_solves_bvp`, `kansaMatrix_ae_existsUnique_sol`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2410_03279

/-- **Almost-sure invertibility of random polyharmonic Kansa collocation matrices**: for $d \ge 2$,
valid TPS or RP order $k$, open $\Omega \subseteq \mathbb{R}^d$ with boundary partition
$\partial \Omega = \Gamma_1 \cup \Gamma_2$, pointwise elliptic principal matrix `c` on $\Omega$,
nonzero Neumann normals `ν` on $\Gamma_2$, pairwise distinct interior nodes $P \subset \Omega$ and
boundary nodes $Q \subset \partial \Omega$, and independent random centers $A$ whose laws are
absolutely continuous with respect to Lebesgue measure `volume`, `kansaMatrix` is almost surely a
unit. -/
theorem kansaMatrix_ae_isUnit {d N_I N_B k : ℕ}
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Fin N_I → EuclideanSpace ℝ (Fin d)}
    {Q : Fin N_B → EuclideanSpace ℝ (Fin d)}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : Measure Ω₀}
    {A : Fin (N_I + N_B) → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hd : 2 ≤ d) (hk : IsTPSOrder k ∨ IsRPOrder k) (hΩ : IsOpen Ω)
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂) (hc : IsEllipticOn c Ω)
    (hν : ∀ q ∈ Γ₂, ν q ≠ 0)
    (hP_mem : ∀ h, P h ∈ Ω) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    (hA : ∀ j, AEMeasurable (A j) ℙ) (hIndep : ProbabilityTheory.iIndepFun A ℙ)
    (hac : ∀ j, ℙ.map (A j) ≪ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ ω ∂ℙ, IsUnit (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω)) := by
  classical
  have hae := RadialBasis.ae_isUnit_polyharmonicKansaMatrix
    (pI := P) (pD := fun m : {m : Fin N_B // Q m ∈ Γ₁} ↦ Q m.1)
    (pN := fun m : {m : Fin N_B // Q m ∉ Γ₁} ↦ Q m.1)
    (ν := fun m : {m : Fin N_B // Q m ∉ Γ₁} ↦ ν (Q m.1))
    hd ((isTPSOrder_or_isRPOrder_iff k).mp hk)
    (injective_splitBoundaryNodes hΩ hP_mem hQ_mem hP_inj hQ_inj)
    c (fun h ξ hξ ↦ hc.apply (hP_mem h) hξ) b ρ
    (fun m ↦ hν (Q m.1) ((mem_or_mem_of_mem_frontier hpart (hQ_mem m.1)).resolve_left m.2))
    (fun s ↦ hA (splitBoundaryEquiv Γ₁ Q s))
    (hIndep.precomp (splitBoundaryEquiv Γ₁ Q).injective)
    (fun s ↦ hac (splitBoundaryEquiv Γ₁ Q s))
  filter_upwards [hae] with ω hω
  exact (isUnit_kansaMatrix_iff_polyharmonicKansaMatrix hpart hQ_mem).mpr hω

/-- Under the hypotheses of `kansaMatrix_ae_isUnit`, the singular event
`{ω | det (kansaMatrix ... (fun j ↦ A j ω)) = 0}` has probability `0`. -/
theorem kansaMatrix_prob_det_eq_zero {d N_I N_B k : ℕ}
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Fin N_I → EuclideanSpace ℝ (Fin d)}
    {Q : Fin N_B → EuclideanSpace ℝ (Fin d)}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : Measure Ω₀}
    {A : Fin (N_I + N_B) → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hd : 2 ≤ d) (hk : IsTPSOrder k ∨ IsRPOrder k) (hΩ : IsOpen Ω)
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂) (hc : IsEllipticOn c Ω)
    (hν : ∀ q ∈ Γ₂, ν q ≠ 0)
    (hP_mem : ∀ h, P h ∈ Ω) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    (hA : ∀ j, AEMeasurable (A j) ℙ) (hIndep : ProbabilityTheory.iIndepFun A ℙ)
    (hac : ∀ j, ℙ.map (A j) ≪ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ℙ {ω : Ω₀ | (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω)).det = 0} = 0 := by
  have hae : ∀ᵐ ω ∂ℙ, ¬((kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω)).det = 0) := by
    filter_upwards [kansaMatrix_ae_isUnit hd hk hΩ hpart hc hν hP_mem hP_inj hQ_mem hQ_inj
      hA hIndep hac] with ω hω
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hω).ne_zero
  simpa only [not_not] using ae_iff.mp hae

/-- Under the hypotheses of `kansaMatrix_ae_isUnit`, the nonsingular event
`{ω | det (kansaMatrix ... (fun j ↦ A j ω)) ≠ 0}` has probability `1`. -/
theorem kansaMatrix_prob_det_ne_zero {d N_I N_B k : ℕ}
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Fin N_I → EuclideanSpace ℝ (Fin d)}
    {Q : Fin N_B → EuclideanSpace ℝ (Fin d)}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : Measure Ω₀}
    {A : Fin (N_I + N_B) → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hd : 2 ≤ d) (hk : IsTPSOrder k ∨ IsRPOrder k) (hΩ : IsOpen Ω)
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂) (hc : IsEllipticOn c Ω)
    (hν : ∀ q ∈ Γ₂, ν q ≠ 0)
    (hP_mem : ∀ h, P h ∈ Ω) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    (hA : ∀ j, AEMeasurable (A j) ℙ) (hIndep : ProbabilityTheory.iIndepFun A ℙ)
    (hac : ∀ j, ℙ.map (A j) ≪ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ℙ {ω : Ω₀ | (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω)).det ≠ 0} = 1 := by
  have : IsProbabilityMeasure ℙ := hIndep.isProbabilityMeasure
  have hzero : ℙ {ω : Ω₀ | (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω)).det = 0} = 0 :=
    kansaMatrix_prob_det_eq_zero hd hk hΩ hpart hc hν hP_mem hP_inj hQ_mem hQ_inj
      hA hIndep hac
  refine le_antisymm ((measure_mono (subset_univ _)).trans measure_univ.le) ?_
  have huniv : (Set.univ : Set Ω₀) ⊆
      {ω : Ω₀ | (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω)).det ≠ 0} ∪
        {ω : Ω₀ | (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω)).det = 0} :=
    fun ω _ ↦ by
      simpa [ne_eq] using em' ((kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω)).det = 0)
  calc
    (1 : ℝ≥0∞) = ℙ Set.univ := measure_univ.symm
    _ ≤ ℙ ({ω : Ω₀ | (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω)).det ≠ 0} ∪
          {ω : Ω₀ | (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω)).det = 0}) :=
        measure_mono huniv
    _ ≤ ℙ {ω : Ω₀ | (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω)).det ≠ 0} +
          ℙ {ω : Ω₀ | (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω)).det = 0} :=
        measure_union_le _ _
    _ = ℙ {ω : Ω₀ | (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω)).det ≠ 0} := by
        rw [hzero, add_zero]

/-- Specialization of `kansaMatrix_ae_isUnit` when each independent center `A j` has a Lebesgue
probability density function (`HasPDF (A j) ℙ volume`). -/
theorem kansaMatrix_ae_isUnit_hasPDF {d N_I N_B k : ℕ}
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Fin N_I → EuclideanSpace ℝ (Fin d)}
    {Q : Fin N_B → EuclideanSpace ℝ (Fin d)}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : Measure Ω₀}
    {A : Fin (N_I + N_B) → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hd : 2 ≤ d) (hk : IsTPSOrder k ∨ IsRPOrder k) (hΩ : IsOpen Ω)
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂) (hc : IsEllipticOn c Ω)
    (hν : ∀ q ∈ Γ₂, ν q ≠ 0)
    (hP_mem : ∀ h, P h ∈ Ω) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    (hIndep : ProbabilityTheory.iIndepFun A ℙ)
    [∀ j, HasPDF (A j) ℙ (volume : Measure (EuclideanSpace ℝ (Fin d)))] :
    ∀ᵐ ω ∂ℙ, IsUnit (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω)) :=
  kansaMatrix_ae_isUnit hd hk hΩ hpart hc hν hP_mem hP_inj hQ_mem hQ_inj
    (fun j ↦ HasPDF.aemeasurable (A j) ℙ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    hIndep
    (fun j ↦ HasPDF.absolutelyContinuous (X := A j) (ℙ := ℙ)
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))))

/-- Probability-1 nonsingularity of `kansaMatrix` when each independent center `A j` satisfies
`HasPDF (A j) ℙ volume`. -/
theorem kansaMatrix_prob_det_ne_zero_hasPDF {d N_I N_B k : ℕ}
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Fin N_I → EuclideanSpace ℝ (Fin d)}
    {Q : Fin N_B → EuclideanSpace ℝ (Fin d)}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : Measure Ω₀}
    {A : Fin (N_I + N_B) → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hd : 2 ≤ d) (hk : IsTPSOrder k ∨ IsRPOrder k) (hΩ : IsOpen Ω)
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂) (hc : IsEllipticOn c Ω)
    (hν : ∀ q ∈ Γ₂, ν q ≠ 0)
    (hP_mem : ∀ h, P h ∈ Ω) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    (hIndep : ProbabilityTheory.iIndepFun A ℙ)
    [∀ j, HasPDF (A j) ℙ (volume : Measure (EuclideanSpace ℝ (Fin d)))] :
    ℙ {ω : Ω₀ | (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω)).det ≠ 0} = 1 :=
  kansaMatrix_prob_det_ne_zero hd hk hΩ hpart hc hν hP_mem hP_inj hQ_mem hQ_inj
    (fun j ↦ HasPDF.aemeasurable (A j) ℙ (volume : Measure (EuclideanSpace ℝ (Fin d))))
    hIndep
    (fun j ↦ HasPDF.absolutelyContinuous (X := A j) (ℙ := ℙ)
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))))

/-- Specialization of `kansaMatrix_prob_det_ne_zero_hasPDF` to `N_B + 1 ≥ 1` boundary collocation
points `Q : Fin (N_B + 1) → EuclideanSpace ℝ (Fin d)`. -/
theorem kansaMatrix_prob_det_ne_zero_succ_hasPDF {d N_I N_B k : ℕ}
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Fin N_I → EuclideanSpace ℝ (Fin d)}
    {Q : Fin (N_B + 1) → EuclideanSpace ℝ (Fin d)}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : Measure Ω₀}
    {A : Fin (N_I + (N_B + 1)) → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hd : 2 ≤ d) (hk : IsTPSOrder k ∨ IsRPOrder k) (hΩ : IsOpen Ω)
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂) (hc : IsEllipticOn c Ω)
    (hν : ∀ q ∈ Γ₂, ν q ≠ 0)
    (hP_mem : ∀ h, P h ∈ Ω) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    (hIndep : ProbabilityTheory.iIndepFun A ℙ)
    [∀ j, HasPDF (A j) ℙ (volume : Measure (EuclideanSpace ℝ (Fin d)))] :
    ℙ {ω : Ω₀ | (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω)).det ≠ 0} = 1 :=
  kansaMatrix_prob_det_ne_zero_hasPDF hd hk hΩ hpart hc hν hP_mem hP_inj hQ_mem hQ_inj hIndep

/-- Probability-1 nonsingularity when each independent center `A j` has law
`volume.withDensity (fun x ↦ ENNReal.ofReal (σ j x))`. -/
theorem kansaMatrix_prob_det_ne_zero_withDensity {d N_I N_B k : ℕ}
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Fin N_I → EuclideanSpace ℝ (Fin d)}
    {Q : Fin N_B → EuclideanSpace ℝ (Fin d)}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : Measure Ω₀}
    {A : Fin (N_I + N_B) → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hd : 2 ≤ d) (hk : IsTPSOrder k ∨ IsRPOrder k) (hΩ : IsOpen Ω)
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂) (hc : IsEllipticOn c Ω)
    (hν : ∀ q ∈ Γ₂, ν q ≠ 0)
    (hP_mem : ∀ h, P h ∈ Ω) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    (hA : ∀ j, AEMeasurable (A j) ℙ) (hIndep : ProbabilityTheory.iIndepFun A ℙ)
    (σ : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hmap : ∀ j, ℙ.map (A j) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity fun x ↦ ENNReal.ofReal (σ j x)) :
    ℙ {ω : Ω₀ | (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω)).det ≠ 0} = 1 :=
  kansaMatrix_prob_det_ne_zero hd hk hΩ hpart hc hν hP_mem hP_inj hQ_mem hQ_inj
    hA hIndep (fun j ↦ (hmap j).symm ▸ withDensity_absolutelyContinuous volume _)

/-- When each independent center `A j` has law given by a measurable nonnegative density `σ j`
with respect to Lebesgue measure `volume`, each `A j` satisfies `HasPDF (A j) ℙ volume`, recovers
`σ j` almost everywhere as `(pdf (A j) ℙ volume ·).toReal`, and `kansaMatrix` is nonsingular with
probability `1`. -/
theorem kansaMatrix_hasPDF_and_prob_det_ne_zero_of_density {d N_I N_B k : ℕ}
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Fin N_I → EuclideanSpace ℝ (Fin d)}
    {Q : Fin N_B → EuclideanSpace ℝ (Fin d)}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : Measure Ω₀}
    {A : Fin (N_I + N_B) → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hd : 2 ≤ d) (hk : IsTPSOrder k ∨ IsRPOrder k) (hΩ : IsOpen Ω)
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂) (hc : IsEllipticOn c Ω)
    (hν : ∀ q ∈ Γ₂, ν q ≠ 0)
    (hP_mem : ∀ h, P h ∈ Ω) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    (hA : ∀ j, AEMeasurable (A j) ℙ) (hIndep : ProbabilityTheory.iIndepFun A ℙ)
    (σ : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hσ_meas : ∀ j, Measurable (σ j)) (hσ_nonneg : ∀ j x, 0 ≤ σ j x)
    (hmap : ∀ j, ℙ.map (A j) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity fun x ↦ ENNReal.ofReal (σ j x)) :
    (∀ j, HasPDF (A j) ℙ (volume : Measure (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ j, (fun x ↦ (pdf (A j) ℙ (volume : Measure (EuclideanSpace ℝ (Fin d))) x).toReal)
        =ᵐ[volume] σ j) ∧
      ℙ {ω : Ω₀ | (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω)).det ≠ 0} = 1 := by
  have : IsProbabilityMeasure ℙ := hIndep.isProbabilityMeasure
  have hpdf : ∀ j, HasPDF (A j) ℙ (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun j ↦
    hasPDF_of_map_eq_withDensity (hA j) (fun x ↦ ENNReal.ofReal (σ j x))
      (ENNReal.measurable_ofReal.comp (hσ_meas j)).aemeasurable (hmap j)
  refine ⟨hpdf, fun j ↦ ?_, ?_⟩
  · have h_ae : pdf (A j) ℙ (volume : Measure (EuclideanSpace ℝ (Fin d))) =ᵐ[volume]
        fun x ↦ ENNReal.ofReal (σ j x) := by
      have := hpdf j
      exact (pdf.eq_of_map_eq_withDensity (fun x ↦ ENNReal.ofReal (σ j x))
        (ENNReal.measurable_ofReal.comp (hσ_meas j)).aemeasurable).mp (hmap j)
    filter_upwards [h_ae] with x hx
    rw [hx, ENNReal.toReal_ofReal (hσ_nonneg j x)]
  · exact kansaMatrix_prob_det_ne_zero_withDensity hd hk hΩ hpart hc hν hP_mem hP_inj
      hQ_mem hQ_inj hA hIndep σ hmap

/-- Deterministic singularity when a Neumann collocation node $Q_m \in \Gamma_2$ has vanishing
normal vector $\vec{\nu}(Q_m) = 0$: row $N_I + m$ of `kansaMatrix` vanishes identically, so
$\det(K_N) = 0$ for all center configurations $A$. -/
theorem det_kansaMatrix_eq_zero_of_neumann_normal_eq_zero {d N_I N_B : ℕ} (k : ℕ)
    {Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))} (hdisj : Disjoint Γ₁ Γ₂)
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Fin N_I → EuclideanSpace ℝ (Fin d))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    (A : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d))
    {m : Fin N_B} (hm : Q m ∈ Γ₂) (hν0 : ν (Q m) = 0) :
    (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A).det = 0 := by
  refine Matrix.det_eq_zero_of_row_eq_zero (Fin.natAdd N_I m) fun col ↦ ?_
  rw [kansaMatrix_apply_natAdd, boundaryOp_of_mem_neumann hdisj ν _ hm,
    normalDeriv_def, hν0, inner_zero_right]

/-- Sharp necessary and sufficient condition for probability-1 nonsingularity of `kansaMatrix`:
under the standing geometric and probabilistic hypotheses of Theorem 1, `kansaMatrix` is
nonsingular with probability `1` if and only if $\vec{\nu}(Q_m) \neq 0$ at every Neumann
collocation node $Q_m \in \Gamma_2$. -/
theorem kansaMatrix_prob_det_ne_zero_iff_neumann_normal_ne_zero {d N_I N_B k : ℕ}
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Fin N_I → EuclideanSpace ℝ (Fin d)}
    {Q : Fin N_B → EuclideanSpace ℝ (Fin d)}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : Measure Ω₀}
    {A : Fin (N_I + N_B) → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hd : 2 ≤ d) (hk : IsTPSOrder k ∨ IsRPOrder k) (hΩ : IsOpen Ω)
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂) (hc : IsEllipticOn c Ω)
    (hP_mem : ∀ h, P h ∈ Ω) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    (hA : ∀ j, AEMeasurable (A j) ℙ) (hIndep : ProbabilityTheory.iIndepFun A ℙ)
    (hac : ∀ j, ℙ.map (A j) ≪ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ℙ {ω : Ω₀ | (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω)).det ≠ 0} = 1 ↔
      ∀ m, Q m ∈ Γ₂ → ν (Q m) ≠ 0 := by
  constructor
  · intro hprob m hm hν0
    have hemp : {ω : Ω₀ | (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω)).det ≠ 0} = ∅ := by
      ext ω
      simp [det_kansaMatrix_eq_zero_of_neumann_normal_eq_zero k hpart.2 c b ρ ν P Q _ hm hν0]
    rw [hemp, measure_empty] at hprob
    exact zero_ne_one hprob
  · intro hν
    let ν' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun q ↦
      if ∃ m, Q m = q then ν q else EuclideanSpace.single ⟨0, by omega⟩ 1
    have hν'_on : ∀ q ∈ Γ₂, ν' q ≠ 0 := by
      intro q hq
      by_cases hex : ∃ m, Q m = q
      · rcases hex with ⟨m, rfl⟩
        simpa [ν', show ∃ m', Q m' = Q m from ⟨m, rfl⟩] using hν m hq
      · simp only [ν', hex, ↓reduceIte]
        intro h0
        have hval := congrFun (congrArg WithLp.ofLp h0) ⟨0, by omega⟩
        simp at hval
    have hmat_eq : ∀ ω, kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω) =
        kansaMatrix k Γ₁ Γ₂ c b ρ ν' P Q (fun j ↦ A j ω) := by
      intro ω
      ext row col
      refine Fin.addCases (fun h ↦ ?_) (fun m ↦ ?_) row
      · simp
      · simp only [kansaMatrix_apply_natAdd, boundaryOp_def, normalDeriv_def]
        have hex : ∃ m', Q m' = Q m := ⟨m, rfl⟩
        simp [ν', hex]
    simpa only [hmat_eq] using
      kansaMatrix_prob_det_ne_zero hd hk hΩ hpart hc hν'_on hP_mem hP_inj hQ_mem hQ_inj
        hA hIndep hac

/-- Sequence-indexed $L^1_+(\mathbb{R}^d)$ formulation of Theorem 1 (`elliptic4.tex` lines 166–171):
for an infinite sequence $\{A_i\}_{i \in \mathbb{N}}$ of independent random points in $\mathbb{R}^d$
($d \ge 2$) with possibly distinct integrable a.e.-nonnegative Lebesgue densities
$\sigma_i \in L^1_+(\mathbb{R}^d)$, every finite truncation $N = N_I + N_B$ yields a probability-1
nonsingular Kansa collocation matrix $K_N$. -/
theorem kansaMatrix_prob_det_ne_zero_of_l1_sequence {d N_I N_B k : ℕ}
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Fin N_I → EuclideanSpace ℝ (Fin d)}
    {Q : Fin N_B → EuclideanSpace ℝ (Fin d)}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : Measure Ω₀}
    {A : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hd : 2 ≤ d) (hk : IsTPSOrder k ∨ IsRPOrder k) (hΩ : IsOpen Ω)
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂) (hc : IsEllipticOn c Ω)
    (hν : ∀ q ∈ Γ₂, ν q ≠ 0)
    (hP_mem : ∀ h, P h ∈ Ω) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    (hA : ∀ i, AEMeasurable (A i) ℙ) (hIndep : ProbabilityTheory.iIndepFun A ℙ)
    (σ : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hσ_int : ∀ i, Integrable (σ i) (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (hσ_nonneg : ∀ i, 0 ≤ᵐ[volume] σ i)
    (hmap : ∀ i, ℙ.map (A i) =
      (volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity fun x ↦ ENNReal.ofReal (σ i x)) :
    (∀ i, HasPDF (A i) ℙ (volume : Measure (EuclideanSpace ℝ (Fin d)))) ∧
      (∀ i, (fun x ↦ (pdf (A i) ℙ (volume : Measure (EuclideanSpace ℝ (Fin d))) x).toReal)
        =ᵐ[volume] σ i) ∧
      ℙ {ω : Ω₀ | (kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω)).det ≠ 0} = 1 := by
  have : IsProbabilityMeasure ℙ := hIndep.isProbabilityMeasure
  have hpdf : ∀ i, HasPDF (A i) ℙ (volume : Measure (EuclideanSpace ℝ (Fin d))) := fun i ↦
    hasPDF_of_map_eq_withDensity (hA i) (fun x ↦ ENNReal.ofReal (σ i x))
      (ENNReal.measurable_ofReal.comp_aemeasurable (hσ_int i).aemeasurable) (hmap i)
  refine ⟨hpdf, fun i ↦ ?_, ?_⟩
  · have h_ae : pdf (A i) ℙ (volume : Measure (EuclideanSpace ℝ (Fin d))) =ᵐ[volume]
        fun x ↦ ENNReal.ofReal (σ i x) := by
      have := hpdf i
      exact (pdf.eq_of_map_eq_withDensity (fun x ↦ ENNReal.ofReal (σ i x))
        (ENNReal.measurable_ofReal.comp_aemeasurable (hσ_int i).aemeasurable)).mp (hmap i)
    filter_upwards [h_ae, hσ_nonneg i] with x hx hnn
    rw [hx, ENNReal.toReal_ofReal hnn]
  · exact kansaMatrix_prob_det_ne_zero_withDensity hd hk hΩ hpart hc hν hP_mem hP_inj
      hQ_mem hQ_inj (fun j ↦ hA j) (hIndep.precomp Fin.val_injective)
      (fun j ↦ σ j) (fun j ↦ hmap j)

/-- Polyharmonic Kansa collocation interpolant
$\tilde{u}(z) = \sum_{j=0}^{N-1} \lambda_j \phi_{A_j}(z)$. -/
noncomputable def kansaInterpolant {d N : ℕ} (k : ℕ)
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (lam : Fin N → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ j : Fin N, lam j * phsKernel k z (A j)

/-- Function-level definitional formula for `kansaInterpolant`. -/
theorem kansaInterpolant_def {d N : ℕ} (k : ℕ)
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (lam : Fin N → ℝ) :
    kansaInterpolant k A lam = fun z ↦ ∑ j : Fin N, lam j * phsKernel k z (A j) :=
  rfl

/-- Pointwise evaluation formula for `kansaInterpolant`. -/
@[simp, grind =]
theorem kansaInterpolant_apply {d N : ℕ} (k : ℕ)
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (lam : Fin N → ℝ)
    (z : EuclideanSpace ℝ (Fin d)) :
    kansaInterpolant k A lam z = ∑ j : Fin N, lam j * phsKernel k z (A j) :=
  rfl

/-- Global $C^2(\mathbb{R}^d)$ regularity of `kansaInterpolant k A lam` for every $k \ge 3$. -/
theorem contDiff_kansaInterpolant {d N k : ℕ} (hk : 3 ≤ k)
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (lam : Fin N → ℝ) :
    ContDiff ℝ 2 (kansaInterpolant k A lam) := by
  rw [kansaInterpolant_def]
  have hfun : (fun z ↦ ∑ j : Fin N, lam j * phsKernel k z (A j)) =
      fun z ↦ ∑ j : Fin N, lam j * RadialBasis.polyharmonicKernel k z (A j) :=
    funext fun z ↦ by simp only [phsKernel_def]
  rw [hfun]
  exact RadialBasis.contDiff_sum_polyharmonicKernel hk A lam

private lemma ellipticOp_finset_sum_mul {d : ℕ} {κ : Type*} (s : Finset κ)
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : κ → ℝ) (g : κ → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hg : ∀ i ∈ s, ContDiffAt ℝ 2 (g i) x) :
    ellipticOp c b ρ (fun z ↦ ∑ i ∈ s, lam i * g i z) x =
      ∑ i ∈ s, lam i * ellipticOp c b ρ (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hga : ContDiffAt ℝ 2 (g a) x := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ i ∈ s, ContDiffAt ℝ 2 (g i) x := fun i hi ↦
      hg i (Finset.mem_insert_of_mem hi)
    have h1 : ContDiffAt ℝ 2 (lam a • g a) x := contDiffAt_const.smul hga
    have h2 : ContDiffAt ℝ 2 (fun z ↦ ∑ i ∈ s, lam i * g i z) x :=
      ContDiffAt.sum fun i hi ↦ contDiffAt_const.mul (hgs i hi)
    have hfun : (fun z ↦ ∑ i ∈ insert a s, lam i * g i z) =
        (lam a • g a) + fun z ↦ ∑ i ∈ s, lam i * g i z := by
      ext z
      simp [Finset.sum_insert ha, smul_eq_mul]
    rw [hfun, ellipticOp_def, TauCeti.PDE.nonDivergenceOp_add c b ρ h1 h2,
      TauCeti.PDE.nonDivergenceOp_smul]
    simp only [← ellipticOp_def, ih hgs, Finset.sum_insert ha]

/-- Exact satisfaction of the interior PDE and mixed boundary collocation equations by
`kansaInterpolant k A lam` whenever `kansaMatrix ... A *ᵥ lam = Fin.addCases f g` and $k \ge 3$. -/
theorem kansaInterpolant_solves_bvp {d N_I N_B k : ℕ} (hk : 3 ≤ k)
    (Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ)
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (P : Fin N_I → EuclideanSpace ℝ (Fin d))
    (Q : Fin N_B → EuclideanSpace ℝ (Fin d))
    (A : Fin (N_I + N_B) → EuclideanSpace ℝ (Fin d))
    (lam : Fin (N_I + N_B) → ℝ)
    (f : Fin N_I → ℝ) (g : Fin N_B → ℝ)
    (hsol : kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q A *ᵥ lam = Fin.addCases f g) :
    (∀ h : Fin N_I, ellipticOp c b ρ (kansaInterpolant k A lam) (P h) = f h) ∧
      (∀ m : Fin N_B, boundaryOp Γ₁ Γ₂ ν (kansaInterpolant k A lam) (Q m) = g m) := by
  refine ⟨fun h ↦ ?_, fun m ↦ ?_⟩
  · have hlin := ellipticOp_finset_sum_mul Finset.univ c b ρ lam
      (fun j z ↦ phsKernel k z (A j)) (P h)
      fun j _ ↦ (contDiff_phsKernel hk (A j)).contDiffAt
    have hrow := congrFun hsol (Fin.castAdd N_B h)
    simp only [Matrix.mulVec, dotProduct, kansaMatrix_apply_castAdd, Fin.addCases_left] at hrow
    calc
      ellipticOp c b ρ (kansaInterpolant k A lam) (P h)
          = ∑ j, lam j * ellipticOp c b ρ (fun z ↦ phsKernel k z (A j)) (P h) := by
              simpa only [kansaInterpolant_def] using hlin
      _ = ∑ j, ellipticOp c b ρ (fun z ↦ phsKernel k z (A j)) (P h) * lam j :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = f h := hrow
  · have hfd : HasFDerivAt (kansaInterpolant k A lam)
        (∑ j, lam j • fderiv ℝ (fun z ↦ phsKernel k z (A j)) (Q m)) (Q m) := by
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (N_I + N_B))),
          HasFDerivAt (fun z ↦ lam j * phsKernel k z (A j))
            (lam j • fderiv ℝ (fun z ↦ phsKernel k z (A j)) (Q m)) (Q m) :=
        fun j _ ↦ ((contDiff_phsKernel hk (A j)).differentiable
          (by norm_num)).differentiableAt.hasFDerivAt.const_mul (lam j)
      convert HasFDerivAt.sum hterm
      ext z
      simp [kansaInterpolant_apply]
    have hnd : normalDeriv ν (kansaInterpolant k A lam) (Q m) =
        ∑ j, lam j * normalDeriv ν (fun z ↦ phsKernel k z (A j)) (Q m) := by
      rw [normalDeriv_def, inner_gradient_left, hfd.fderiv]
      simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        inner_gradient_left, normalDeriv_def]
    have hrow := congrFun hsol (Fin.natAdd N_I m)
    simp only [Matrix.mulVec, dotProduct, kansaMatrix_apply_natAdd, Fin.addCases_right] at hrow
    have hind1 : Γ₁.indicator (fun _ ↦ kansaInterpolant k A lam (Q m)) (Q m) =
        ∑ j, lam j * Γ₁.indicator (fun _ ↦ phsKernel k (Q m) (A j)) (Q m) := by
      by_cases hm1 : Q m ∈ Γ₁
      · simp [Set.indicator_of_mem hm1, kansaInterpolant_apply]
      · simp [Set.indicator_of_notMem hm1]
    have hind2 : Γ₂.indicator (fun _ ↦ normalDeriv ν (kansaInterpolant k A lam) (Q m)) (Q m) =
        ∑ j, lam j * Γ₂.indicator
          (fun _ ↦ normalDeriv ν (fun z ↦ phsKernel k z (A j)) (Q m)) (Q m) := by
      by_cases hm2 : Q m ∈ Γ₂
      · rw [Set.indicator_of_mem hm2, hnd]
        simp [Set.indicator_of_mem hm2]
      · simp [Set.indicator_of_notMem hm2]
    calc
      boundaryOp Γ₁ Γ₂ ν (kansaInterpolant k A lam) (Q m)
          = Γ₁.indicator (fun _ ↦ kansaInterpolant k A lam (Q m)) (Q m) +
              Γ₂.indicator (fun _ ↦ normalDeriv ν (kansaInterpolant k A lam) (Q m)) (Q m) :=
            boundaryOp_def _ _ _ _ _
      _ = ∑ j, lam j * boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z (A j)) (Q m) := by
            rw [hind1, hind2, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [boundaryOp_def, mul_add]
      _ = ∑ j, boundaryOp Γ₁ Γ₂ ν (fun z ↦ phsKernel k z (A j)) (Q m) * lam j :=
            Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      _ = g m := hrow

/-- Almost-sure unique solvability of the polyharmonic Kansa collocation linear system
`kansaMatrix ... *ᵥ lam = rhs` for every right-hand side `rhs`. -/
theorem kansaMatrix_ae_existsUnique_sol {d N_I N_B k : ℕ}
    {Ω Γ₁ Γ₂ : Set (EuclideanSpace ℝ (Fin d))}
    {c : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    {ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {P : Fin N_I → EuclideanSpace ℝ (Fin d)}
    {Q : Fin N_B → EuclideanSpace ℝ (Fin d)}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {ℙ : Measure Ω₀}
    {A : Fin (N_I + N_B) → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hd : 2 ≤ d) (hk : IsTPSOrder k ∨ IsRPOrder k) (hΩ : IsOpen Ω)
    (hpart : IsBoundaryPartition Ω Γ₁ Γ₂) (hc : IsEllipticOn c Ω)
    (hν : ∀ q ∈ Γ₂, ν q ≠ 0)
    (hP_mem : ∀ h, P h ∈ Ω) (hP_inj : Function.Injective P)
    (hQ_mem : ∀ m, Q m ∈ frontier Ω) (hQ_inj : Function.Injective Q)
    (hA : ∀ j, AEMeasurable (A j) ℙ) (hIndep : ProbabilityTheory.iIndepFun A ℙ)
    (hac : ∀ j, ℙ.map (A j) ≪ (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    ∀ᵐ ω ∂ℙ, ∀ rhs : Fin (N_I + N_B) → ℝ,
      ∃! lam : Fin (N_I + N_B) → ℝ,
        kansaMatrix k Γ₁ Γ₂ c b ρ ν P Q (fun j ↦ A j ω) *ᵥ lam = rhs := by
  classical
  filter_upwards [kansaMatrix_ae_isUnit hd hk hΩ hpart hc hν hP_mem hP_inj hQ_mem hQ_inj
    hA hIndep hac] with ω hω rhs
  obtain ⟨lam, hlam⟩ := (Matrix.mulVec_surjective_iff_isUnit).mpr hω rhs
  refine ⟨lam, hlam, fun lam' hlam' ↦ ?_⟩
  exact (Matrix.mulVec_injective_iff_isUnit).mpr hω (hlam'.trans hlam.symm)

end Papers.arxiv_2410_03279
