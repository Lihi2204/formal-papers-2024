module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Lonigro, Fattah Sakuldee, Łukasz
   Cywiński, Dariusz Chruściński, Piotr Szańkowski, "Double or nothing: a Kolmogorov extension
   theorem for multitime (bi)probabilities in quantum mechanics", arXiv:2402.01218 (v1),
   https://arxiv.org/abs/2402.01218, DOI: https://doi.org/10.22331/q-2024-08-27-1447. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ParametricLinear
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2402_01218.QuantumBiProbabilities

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform `ℓ¹` Bound for Multitime Quantum Bi-Probabilities

This module formalizes the rank-1 projective measurement reduction, the rank-1 product formula,
the off-diagonal transition-amplitude integral estimates, and the uniform `ℓ¹` bound for multitime
quantum bi-probabilities on compact intervals from Section 3 of Lonigro, Sakuldee, Cywiński,
Chruściński, and Szańkowski (`arXiv:2402.01218v1`).

## Main declarations

- **Rank-1 PVM and coarse-graining reduction**: `rankOnePVM`,
  `isProjectiveMeasurement_rankOnePVM`, `exists_rankOne_refinement`, `quantumBiProb_mapDomain`,
  and `biProbL1Norm_mapDomain_le`.
- **Rank-1 product formulas**: `quantumBiProb_rankOnePVM_eq` and
  `quantumBiProb_rankOnePVM_eq_sum_zero`.
- **Transition amplitude and density-operator bounds**: `norm_inner_unitaryPropagator_le_one`,
  `norm_inner_unitaryPropagator_le_integral_of_orthogonal`,
  `sum_norm_inner_unitaryPropagator_le_exp`, `isDensityOperator_conj_unitary`, and
  `sum_norm_inner_densityOperator_le_sq`.
- **Uniform `ℓ¹` bounds**: `biProbL1Norm_quantumBiProb_le_endpoints`,
  `biProbL1Norm_quantumBiProb_le_Icc`, `biProbL1Norm_quantumBiProb_le_zero_last`,
  `biProbL1Norm_quantumBiProb_le_Icc_zero`, `sSup_biProbL1Norm_quantumBiProb_le`, and
  `biProbL1Norm_quantumBiProb_extendIcc_le`.

## Source correspondence

- Source paper: `arXiv:2402.01218v1` (`manuscript.tex`).
- `\label{prop:quantum_uniform}` and `\label{eq:uniform_bound}` (`manuscript.tex:506-621`),
  including the rank-1 projective-measurement reduction (`manuscript.tex:516-530`), rank-1
  product formula (`\label{eq:quantum_bi-prob_simple}`, `manuscript.tex:532-538`), off-diagonal
  transition estimates (`manuscript.tex:566-606`), and final-time / compact-interval uniform
  bounds (`manuscript.tex:608-621`) ↔ `rankOnePVM`, `exists_rankOne_refinement`,
  `quantumBiProb_mapDomain`, `biProbL1Norm_mapDomain_le`, `quantumBiProb_rankOnePVM_eq`,
  `quantumBiProb_rankOnePVM_eq_sum_zero`, `norm_inner_unitaryPropagator_le_one`,
  `norm_inner_unitaryPropagator_le_integral_of_orthogonal`,
  `sum_norm_inner_unitaryPropagator_le_exp`, `sum_norm_inner_densityOperator_le_sq`,
  `biProbL1Norm_quantumBiProb_le_endpoints`, `biProbL1Norm_quantumBiProb_le_Icc`,
  `biProbL1Norm_quantumBiProb_le_zero_last`, `biProbL1Norm_quantumBiProb_le_Icc_zero`,
  `sSup_biProbL1Norm_quantumBiProb_le`, and `biProbL1Norm_quantumBiProb_extendIcc_le`.

## Formalization Notes

None.

## Axioms

All results in this module are proved under standard Lean axioms.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2402_01218

open scoped InnerProductSpace ComplexOrder

/-! ### Rank-1 orthonormal basis PVM and coarse-graining reduction -/

section RankOnePVMDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Projective measurement consisting of the rank-1 orthogonal projectors onto the vectors of a
finite orthonormal basis `b`. -/
def rankOnePVM {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H) : ι →₀ (H →ₗ[ℂ] H) :=
  Finsupp.equivFunOnFinite.symm fun i ↦ (InnerProductSpace.rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H)

/-- Definitional unfolding of `rankOnePVM`. -/
theorem rankOnePVM_def {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H) :
    rankOnePVM b =
      Finsupp.equivFunOnFinite.symm
        (fun i ↦ (InnerProductSpace.rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H)) :=
  rfl

/-- Evaluation of `rankOnePVM` at an index `i`. -/
@[simp] theorem rankOnePVM_apply {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ H) (i : ι) :
    rankOnePVM b i = (InnerProductSpace.rankOne ℂ (b i) (b i) : H →ₗ[ℂ] H) :=
  rfl

private lemma mapDomain_apply_eq_sum_filter {ι Ω M : Type*} [Fintype ι] [DecidableEq Ω]
    [AddCommMonoid M] (π : ι → Ω) (P : ι →₀ M) (g : Ω) :
    Finsupp.mapDomain π P g = ∑ i ∈ Finset.univ.filter (fun i : ι ↦ π i = g), P i := by
  rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
    ← Finsupp.applyAddHom_apply, map_sum]
  simp only [Finsupp.applyAddHom_apply, Finsupp.single_apply, Finset.sum_filter]

private lemma sum_piFinset_snoc {ι M : Type*} [AddCommMonoid M] {n : ℕ}
    (S : Fin (n + 1) → Finset ι) (F : (Fin (n + 1) → ι) → M) :
    ∑ f ∈ Fintype.piFinset S, F f =
      ∑ a ∈ S (Fin.last n), ∑ g ∈ Fintype.piFinset (S ∘ Fin.castSucc), F (Fin.snoc g a) := by
  let e := Fin.snocEquiv (fun _ : Fin (n + 1) ↦ ι)
  rw [← Finset.sum_product']
  refine Finset.sum_nbij e.symm ?_ ?_ ?_ ?_
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    rw [Finset.mem_product, Fintype.mem_piFinset]
    exact ⟨hf (Fin.last n), fun j ↦ hf j.castSucc⟩
  · intro _ _ _ _ h
    exact e.symm.injective h
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_product, Fintype.mem_piFinset] at hp
    refine ⟨e p, ?_, e.symm_apply_apply p⟩
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simpa [e] using hp.1
    · intro i; simpa [e] using hp.2 i
  · intro f _
    change F f = F (e (e.symm f))
    rw [e.apply_symm_apply]

private lemma sum_leftOrderedFinProd_piFinset {M ι : Type*} [Semiring M] :
    ∀ {n : ℕ} (S : Fin n → Finset ι) (A : Fin n → ι → M),
      ∑ f ∈ Fintype.piFinset S, leftOrderedFinProd (fun j ↦ A j (f j)) =
        leftOrderedFinProd (fun j ↦ ∑ i ∈ S j, A j i)
  | 0, S, _ => by
    have hpi : Fintype.piFinset S = Finset.univ := by ext f; simp
    rw [hpi, Finset.univ_unique, Finset.sum_singleton, leftOrderedFinProd_zero,
      leftOrderedFinProd_zero]
  | n + 1, S, A => by
    rw [sum_piFinset_snoc]
    simp only [leftOrderedFinProd_succ, Fin.snoc_last, Function.comp_def, Fin.snoc_castSucc]
    rw [← Finset.sum_mul_sum, sum_leftOrderedFinProd_piFinset]

private lemma sum_rightOrderedFinProd_piFinset {M ι : Type*} [Semiring M] :
    ∀ {n : ℕ} (S : Fin n → Finset ι) (A : Fin n → ι → M),
      ∑ f ∈ Fintype.piFinset S, rightOrderedFinProd (fun j ↦ A j (f j)) =
        rightOrderedFinProd (fun j ↦ ∑ i ∈ S j, A j i)
  | 0, S, _ => by
    have hpi : Fintype.piFinset S = Finset.univ := by ext f; simp
    rw [hpi, Finset.univ_unique, Finset.sum_singleton, rightOrderedFinProd_zero,
      rightOrderedFinProd_zero]
  | n + 1, S, A => by
    rw [sum_piFinset_snoc]
    simp only [rightOrderedFinProd_succ, Fin.snoc_last, Function.comp_def, Fin.snoc_castSucc]
    rw [Finset.sum_comm, ← Finset.sum_mul_sum, sum_rightOrderedFinProd_piFinset]

/-- Quantum bi-probabilities of a coarse-grained operator family `Finsupp.mapDomain π P` equal the
fiberwise sum of the bi-probabilities of `P`. -/
theorem quantumBiProb_mapDomain {ι Ω : Type*} [Fintype ι] [DecidableEq Ω]
    (ham : ℝ → (H →L[ℂ] H)) (ρ : H →ₗ[ℂ] H) (P : ι →₀ (H →ₗ[ℂ] H)) (π : ι → Ω)
    {n : ℕ} (t : Fin n → ℝ) (gPlus gMinus : Fin n → Ω) :
    quantumBiProb ham ρ (Finsupp.mapDomain π P) t gPlus gMinus =
      ∑ fPlus ∈ Finset.univ.filter (fun f : Fin n → ι ↦ π ∘ f = gPlus),
        ∑ fMinus ∈ Finset.univ.filter (fun f : Fin n → ι ↦ π ∘ f = gMinus),
          quantumBiProb ham ρ P t fPlus fMinus := by
  have hev : ∀ (s : ℝ) (g : Ω),
      evolvedProj ham (Finsupp.mapDomain π P) s g =
        ∑ i ∈ Finset.univ.filter (fun i : ι ↦ π i = g), evolvedProj ham P s i := fun s g ↦ by
    rw [evolvedProj_apply, mapDomain_apply_eq_sum_filter, Finset.mul_sum, Finset.sum_mul]
    rfl
  have hpi : ∀ (g : Fin n → Ω),
      Finset.univ.filter (fun f : Fin n → ι ↦ π ∘ f = g) =
        Fintype.piFinset (fun j : Fin n ↦ Finset.univ.filter (fun i : ι ↦ π i = g j)) := by
    intro g; ext f; simp [Fintype.mem_piFinset, funext_iff, Function.comp_def]
  rw [hpi gPlus, hpi gMinus]
  simp_rw [quantumBiProb_def, ← map_sum, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_leftOrderedFinProd_piFinset, sum_rightOrderedFinProd_piFinset, hev]

/-- Coarse-graining a measurement by `Finsupp.mapDomain` does not increase the `ℓ¹` norm of its
quantum bi-probabilities. -/
theorem biProbL1Norm_mapDomain_le {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (ham : ℝ → (H →L[ℂ] H)) (ρ : H →ₗ[ℂ] H) (P : ι →₀ (H →ₗ[ℂ] H)) (π : ι → Ω)
    {n : ℕ} (t : Fin n → ℝ) :
    biProbL1Norm (quantumBiProb ham ρ (Finsupp.mapDomain π P) t) ≤
      biProbL1Norm (quantumBiProb ham ρ P t) := by
  classical
  have hfiber : ∀ F : (Fin n → ι) → ℝ,
      ∑ g : Fin n → Ω, ∑ f ∈ Finset.univ.filter (fun f : Fin n → ι ↦ π ∘ f = g), F f =
        ∑ f : Fin n → ι, F f := fun F ↦
    Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) F
  calc
    biProbL1Norm (quantumBiProb ham ρ (Finsupp.mapDomain π P) t)
      = ∑ gPlus : Fin n → Ω, ∑ gMinus : Fin n → Ω,
          ‖∑ fPlus ∈ Finset.univ.filter (fun f : Fin n → ι ↦ π ∘ f = gPlus),
            ∑ fMinus ∈ Finset.univ.filter (fun f : Fin n → ι ↦ π ∘ f = gMinus),
              quantumBiProb ham ρ P t fPlus fMinus‖ := by
        simp_rw [biProbL1Norm_def, quantumBiProb_mapDomain]
    _ ≤ ∑ gPlus : Fin n → Ω, ∑ gMinus : Fin n → Ω,
          ∑ fPlus ∈ Finset.univ.filter (fun f : Fin n → ι ↦ π ∘ f = gPlus),
            ∑ fMinus ∈ Finset.univ.filter (fun f : Fin n → ι ↦ π ∘ f = gMinus),
              ‖quantumBiProb ham ρ P t fPlus fMinus‖ :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ = ∑ gPlus : Fin n → Ω,
          ∑ fPlus ∈ Finset.univ.filter (fun f : Fin n → ι ↦ π ∘ f = gPlus),
            ∑ gMinus : Fin n → Ω,
              ∑ fMinus ∈ Finset.univ.filter (fun f : Fin n → ι ↦ π ∘ f = gMinus),
                ‖quantumBiProb ham ρ P t fPlus fMinus‖ :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ gPlus : Fin n → Ω,
          ∑ fPlus ∈ Finset.univ.filter (fun f : Fin n → ι ↦ π ∘ f = gPlus),
            ∑ fMinus : Fin n → ι, ‖quantumBiProb ham ρ P t fPlus fMinus‖ :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun fPlus _ ↦
          hfiber (fun fMinus ↦ ‖quantumBiProb ham ρ P t fPlus fMinus‖)
    _ = biProbL1Norm (quantumBiProb ham ρ P t) :=
        hfiber (fun fPlus ↦ ∑ fMinus : Fin n → ι, ‖quantumBiProb ham ρ P t fPlus fMinus‖)

end RankOnePVMDefs

section RankOnePVM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- The rank-1 projectors associated with an orthonormal basis form a projective measurement. -/
theorem isProjectiveMeasurement_rankOnePVM {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ H) :
    QuantumInformation.IsProjectiveMeasurement (rankOnePVM b) := by
  rw [QuantumInformation.isProjectiveMeasurement_iff]
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i j hij ↦ ?_, ?_⟩
  · apply LinearMap.ext; intro x
    simp [rankOnePVM_apply, InnerProductSpace.rankOne_apply, b.orthonormal.1 i]
  · rw [isSelfAdjoint_iff, rankOnePVM_apply, ← toLinearMap_star,
      ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
  · apply LinearMap.ext; intro x
    simp [rankOnePVM_apply, InnerProductSpace.rankOne_apply, b.orthonormal.2 hij]
  · rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    apply LinearMap.ext; intro x
    have hsum := congr_arg ContinuousLinearMap.toLinearMap b.sum_rankOne_eq_id
    simpa [rankOnePVM_apply, LinearMap.sum_apply] using LinearMap.congr_fun hsum x

/-- Every projective measurement on a finite-dimensional complex Hilbert space is a
coarse-graining (`Finsupp.mapDomain`) of a rank-1 orthonormal basis projective measurement indexed
by `Fin (Module.finrank ℂ H)`. -/
theorem exists_rankOne_refinement {Ω : Type*} {P : Ω →₀ (H →ₗ[ℂ] H)}
    (hP : QuantumInformation.IsProjectiveMeasurement P) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H)
      (π : Fin (Module.finrank ℂ H) → Ω),
      P = Finsupp.mapDomain π (rankOnePVM b) := by
  classical
  let bg : ∀ g : P.support,
      OrthonormalBasis (Fin (Module.finrank ℂ (LinearMap.range (P g.1)))) ℂ
        (LinearMap.range (P g.1)) :=
    fun g ↦ stdOrthonormalBasis ℂ (LinearMap.range (P g.1))
  let Idx := Σ g : P.support, Fin (Module.finrank ℂ (LinearMap.range (P g.1)))
  let v : Idx → H := fun p ↦ (bg p.1 p.2 : H)
  have hon : Orthonormal ℂ v := by
    refine ⟨fun p ↦ (bg p.1).orthonormal.1 p.2, fun p q hpq ↦ ?_⟩
    by_cases hfst : p.1 = q.1
    · cases p with
      | mk g₁ i₁ =>
        cases q with
        | mk g₂ i₂ =>
          dsimp only at hfst
          subst hfst
          exact (bg g₁).orthonormal.2 (fun h ↦ hpq (by dsimp only at h; rw [h]))
    · obtain ⟨x, hx⟩ := (bg p.1 p.2).property
      obtain ⟨y, hy⟩ := (bg q.1 q.2).property
      change ⟪(bg p.1 p.2 : H), (bg q.1 q.2 : H)⟫_ℂ = 0
      rw [← hx, ← hy, hP.isSymmetric p.1.1 x (P q.1.1 y)]
      have hzero : P p.1.1 (P q.1.1 y) = 0 := by
        change (P p.1.1 * P q.1.1) y = 0
        rw [hP.mul_eq_zero_of_ne (Subtype.coe_ne_coe.mpr hfst)]
        rfl
      rw [hzero, inner_zero_right]
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro x _
    have hx : x = ∑ g ∈ P.support, P g x := by
      have h1 : (∑ g ∈ P.support, P g) x = x := by
        rw [hP.sum_finset_eq_one Finset.Subset.rfl]; rfl
      simpa [LinearMap.sum_apply] using h1.symm
    rw [hx]
    refine Submodule.sum_mem _ fun g hg ↦ ?_
    let g' : P.support := ⟨g, hg⟩
    let y : LinearMap.range (P g'.1) := ⟨P g x, ⟨x, rfl⟩⟩
    have hy : (y : H) = ∑ i, ⟪bg g' i, y⟫_ℂ • (bg g' i : H) := by
      have hrepr := congr_arg Subtype.val ((bg g').sum_repr' y)
      simpa [Submodule.coe_sum, SetLike.val_smul] using hrepr.symm
    change (y : H) ∈ Submodule.span ℂ (Set.range v)
    rw [hy]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨g', i⟩, rfl⟩)
  let b₀ : OrthonormalBasis Idx ℂ H := OrthonormalBasis.mk hon hsp
  let e : Idx ≃ Fin (Module.finrank ℂ H) :=
    Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b₀.toBasis).symm
  let b : OrthonormalBasis (Fin (Module.finrank ℂ H)) ℂ H := b₀.reindex e
  let π : Fin (Module.finrank ℂ H) → Ω := fun k ↦ (e.symm k).1.1
  refine ⟨b, π, Finsupp.ext fun g ↦ ?_⟩
  rw [mapDomain_apply_eq_sum_filter]
  refine b.toBasis.ext fun m ↦ ?_
  have hbm_mem : b m ∈ LinearMap.range (P (π m)) := by
    have hbm : b m = v (e.symm m) := by
      simp [b, b₀, OrthonormalBasis.reindex_apply, OrthonormalBasis.coe_mk]
    rw [hbm]
    exact (bg (e.symm m).1 (e.symm m).2).property
  obtain ⟨y, hy⟩ := hbm_mem
  have hlhs : P g (b m) = if π m = g then b m else 0 := by
    rw [← hy]
    split_ifs with hmg
    · subst hmg
      change (P (π m) * P (π m)) y = P (π m) y
      rw [(hP.isStarProjection (π m)).isIdempotentElem.eq]
    · change (P g * P (π m)) y = 0
      rw [hP.mul_eq_zero_of_ne (Ne.symm hmg)]
      rfl
  have hrhs :
      (∑ k ∈ Finset.univ.filter (fun k : Fin (Module.finrank ℂ H) ↦ π k = g),
          rankOnePVM b k) (b m) =
        if π m = g then b m else 0 := by
    rw [LinearMap.sum_apply, Finset.sum_filter, Finset.sum_eq_single m]
    · simp [rankOnePVM_apply, InnerProductSpace.rankOne_apply, b.orthonormal.1 m]
    · intro k _ hkm
      split_ifs
      · simp [rankOnePVM_apply, InnerProductSpace.rankOne_apply, b.orthonormal.2 hkm]
      · rfl
    · intro hm; exact absurd (Finset.mem_univ m) hm
  exact hlhs.trans hrhs.symm

end RankOnePVM

/-! ### Rank-1 product formula for quantum bi-probabilities -/

section RankOneProductFormula

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma unitaryPropagator_inner_left {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    (t t' : ℝ) (x y : H) :
    ⟪unitaryPropagator ham t t' x, y⟫_ℂ = ⟪x, unitaryPropagator ham t' t y⟫_ℂ := by
  calc
    ⟪unitaryPropagator ham t t' x, y⟫_ℂ
      = ⟪x, (ContinuousLinearMap.adjoint (unitaryPropagator ham t t')) y⟫_ℂ :=
        (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
    _ = ⟪x, unitaryPropagator ham t' t y⟫_ℂ := by
        rw [← ContinuousLinearMap.star_eq_adjoint, star_unitaryPropagator hcont hsa]

private lemma unitaryPropagator_inner_self {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    (t t' : ℝ) (x y : H) :
    ⟪unitaryPropagator ham t t' x, unitaryPropagator ham t t' y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [unitaryPropagator_inner_left hcont hsa]
  have hmul : unitaryPropagator ham t' t (unitaryPropagator ham t t' y) = y := by
    change (unitaryPropagator ham t' t * unitaryPropagator ham t t') y = y
    rw [unitaryPropagator_mul hcont, unitaryPropagator_self hcont]
    rfl
  rw [hmul]

private lemma leftOrderedFinProd_evolvedProj_rankOnePVM {ι : Type*} [Fintype ι]
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    (b : OrthonormalBasis ι ℂ H) :
    ∀ {n : ℕ} (t : Fin (n + 1) → ℝ) (f : Fin (n + 1) → ι),
      leftOrderedFinProd (fun j ↦ evolvedProj ham (rankOnePVM b) (t j) (f j)) =
        (∏ j : Fin n,
            ⟪b (f j.succ),
              unitaryPropagator ham (t j.succ) (t j.castSucc) (b (f j.castSucc))⟫_ℂ) •
          (InnerProductSpace.rankOne ℂ
            (unitaryPropagator ham 0 (t (Fin.last n)) (b (f (Fin.last n))))
            (unitaryPropagator ham 0 (t 0) (b (f 0))) : H →ₗ[ℂ] H)
  | 0, t, f => by
    apply LinearMap.ext; intro x
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_smul, leftOrderedFinProd_succ,
      leftOrderedFinProd_zero, mul_one, evolvedProj_apply, rankOnePVM_apply,
      mul_apply_eq_comp, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      map_smul, Fin.last_zero]
    rw [unitaryPropagator_inner_left hcont hsa]
  | n + 1, t, f => by
    have ih := leftOrderedFinProd_evolvedProj_rankOnePVM hcont hsa b (t ∘ Fin.castSucc)
      (f ∘ Fin.castSucc)
    apply LinearMap.ext; intro x
    rw [leftOrderedFinProd_succ, mul_apply_eq_comp]
    change evolvedProj ham (rankOnePVM b) (t (Fin.last (n + 1))) (f (Fin.last (n + 1)))
      ((leftOrderedFinProd
          (fun j ↦ evolvedProj ham (rankOnePVM b) ((t ∘ Fin.castSucc) j) ((f ∘ Fin.castSucc) j)))
        x) = _
    rw [ih]
    simp only [evolvedProj_apply, rankOnePVM_apply, LinearMap.smul_apply, mul_apply_eq_comp,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, map_smul,
      Function.comp_apply, Fin.castSucc_zero]
    have hmul :
        unitaryPropagator ham (t (Fin.last (n + 1))) 0
            (unitaryPropagator ham 0 (t (Fin.last n).castSucc) (b (f (Fin.last n).castSucc))) =
          unitaryPropagator ham (t (Fin.last n).succ) (t (Fin.last n).castSucc)
            (b (f (Fin.last n).castSucc)) := by
      change (unitaryPropagator ham (t (Fin.last (n + 1))) 0 *
          unitaryPropagator ham 0 (t (Fin.last n).castSucc)) (b (f (Fin.last n).castSucc)) = _
      rw [unitaryPropagator_mul hcont, Fin.succ_last]
    rw [hmul, Fin.prod_univ_castSucc]
    simp only [smul_smul]
    congr 1
    simp only [Fin.succ_castSucc, Fin.succ_last]
    ring

private lemma trace_rankOne_mul_mul_rankOne (ρ : H →ₗ[ℂ] H) (u₁ v₁ v₂ u₂ : H) :
    LinearMap.trace ℂ H
        ((InnerProductSpace.rankOne ℂ u₁ v₁ : H →ₗ[ℂ] H) * ρ *
          (InnerProductSpace.rankOne ℂ v₂ u₂ : H →ₗ[ℂ] H)) =
      ⟪u₂, u₁⟫_ℂ * ⟪v₁, ρ v₂⟫_ℂ := by
  have hcomp :
      (InnerProductSpace.rankOne ℂ u₁ v₁ : H →ₗ[ℂ] H) * ρ *
          (InnerProductSpace.rankOne ℂ v₂ u₂ : H →ₗ[ℂ] H) =
        ⟪v₁, ρ v₂⟫_ℂ • (InnerProductSpace.rankOne ℂ u₁ u₂ : H →ₗ[ℂ] H) := by
    apply LinearMap.ext; intro x
    simp only [mul_apply_eq_comp, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply, map_smul, smul_smul]
    rw [mul_comm]
  rw [hcomp, map_smul, smul_eq_mul, mul_comm]
  congr 1
  let b := stdOrthonormalBasis ℂ H
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
  have hdiag : ∀ i,
      LinearMap.toMatrix b.toBasis b.toBasis
          (InnerProductSpace.rankOne ℂ u₁ u₂ : H →ₗ[ℂ] H) i i =
        ⟪u₂, b i⟫_ℂ * ⟪b i, u₁⟫_ℂ := fun i ↦ by
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
    simp [InnerProductSpace.rankOne_apply, inner_smul_right]
  simp_rw [Matrix.diag_apply, hdiag]
  conv_rhs => rw [← b.sum_repr' u₁]
  rw [inner_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right, mul_comm]

/-- Explicit product formula for multitime quantum bi-probabilities of a rank-1 orthonormal basis
projective measurement. -/
theorem quantumBiProb_rankOnePVM_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    (ρ : H →ₗ[ℂ] H) (b : OrthonormalBasis ι ℂ H) {n : ℕ} (t : Fin (n + 1) → ℝ)
    (fPlus fMinus : Fin (n + 1) → ι) :
    quantumBiProb ham ρ (rankOnePVM b) t fPlus fMinus =
      (if fPlus (Fin.last n) = fMinus (Fin.last n) then 1 else 0) *
        ⟪b (fPlus 0),
          (unitaryPropagator ham (t 0) 0).toLinearMap
            (ρ ((unitaryPropagator ham 0 (t 0)).toLinearMap (b (fMinus 0))))⟫_ℂ *
        ∏ j : Fin n,
          (⟪b (fPlus j.succ),
              unitaryPropagator ham (t j.succ) (t j.castSucc) (b (fPlus j.castSucc))⟫_ℂ *
            star ⟪b (fMinus j.succ),
              unitaryPropagator ham (t j.succ) (t j.castSucc) (b (fMinus j.castSucc))⟫_ℂ) := by
  have hP := isProjectiveMeasurement_rankOnePVM b
  have hL := leftOrderedFinProd_evolvedProj_rankOnePVM hcont hsa b t fPlus
  have hLminus := leftOrderedFinProd_evolvedProj_rankOnePVM hcont hsa b t fMinus
  have hR :
      rightOrderedFinProd (fun j ↦ evolvedProj ham (rankOnePVM b) (t j) (fMinus j)) =
        star (leftOrderedFinProd (fun j ↦ evolvedProj ham (rankOnePVM b) (t j) (fMinus j))) := by
    rw [star_leftOrderedFinProd_of_isSelfAdjoint]
    intro j
    exact ((isProjectiveMeasurement_evolvedProj hcont hsa hP (t j)).isStarProjection
      (fMinus j)).isSelfAdjoint
  rw [quantumBiProb_def, hR, hL, hLminus, star_smul, ← toLinearMap_star,
    ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, map_smul, map_smul,
    trace_rankOne_mul_mul_rankOne, unitaryPropagator_inner_self hcont hsa,
    unitaryPropagator_inner_left hcont hsa]
  have hlast :
      ⟪b (fMinus (Fin.last n)), b (fPlus (Fin.last n))⟫_ℂ =
        if fPlus (Fin.last n) = fMinus (Fin.last n) then 1 else 0 := by
    split_ifs with h
    · rw [h, inner_self_eq_norm_sq_to_K, b.orthonormal.1]; norm_num
    · exact b.orthonormal.2 (Ne.symm h)
  rw [hlast, star_prod, Finset.prod_mul_distrib]
  simp only [ContinuousLinearMap.coe_coe, smul_eq_mul]
  ring

/-- Expanded rank-1 product formula expressing the initial density-operator matrix element at
time `t 0` as a double sum over basis states evolved from time `0`. -/
theorem quantumBiProb_rankOnePVM_eq_sum_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    (ρ : H →ₗ[ℂ] H) (b : OrthonormalBasis ι ℂ H) {n : ℕ} (t : Fin (n + 1) → ℝ)
    (fPlus fMinus : Fin (n + 1) → ι) :
    quantumBiProb ham ρ (rankOnePVM b) t fPlus fMinus =
      (if fPlus (Fin.last n) = fMinus (Fin.last n) then 1 else 0) *
        (∑ f0Plus : ι, ∑ f0Minus : ι,
          ⟪b f0Plus, ρ (b f0Minus)⟫_ℂ *
            (⟪b (fPlus 0), unitaryPropagator ham (t 0) 0 (b f0Plus)⟫_ℂ *
              star ⟪b (fMinus 0), unitaryPropagator ham (t 0) 0 (b f0Minus)⟫_ℂ)) *
        ∏ j : Fin n,
          (⟪b (fPlus j.succ),
              unitaryPropagator ham (t j.succ) (t j.castSucc) (b (fPlus j.castSucc))⟫_ℂ *
            star ⟪b (fMinus j.succ),
              unitaryPropagator ham (t j.succ) (t j.castSucc) (b (fMinus j.castSucc))⟫_ℂ) := by
  rw [quantumBiProb_rankOnePVM_eq hcont hsa ρ b t fPlus fMinus]
  congr 2
  have hexp :
      ⟪b (fPlus 0),
          (unitaryPropagator ham (t 0) 0).toLinearMap
            (ρ ((unitaryPropagator ham 0 (t 0)).toLinearMap (b (fMinus 0))))⟫_ℂ =
        ⟪unitaryPropagator ham 0 (t 0) (b (fPlus 0)),
          ρ (unitaryPropagator ham 0 (t 0) (b (fMinus 0)))⟫_ℂ :=
    (unitaryPropagator_inner_left hcont hsa 0 (t 0) _ _).symm
  rw [hexp]
  conv_lhs =>
    rw [← b.sum_repr' (unitaryPropagator ham 0 (t 0) (b (fPlus 0))),
      ← b.sum_repr' (unitaryPropagator ham 0 (t 0) (b (fMinus 0)))]
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun f0Plus _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun f0Minus _ ↦ ?_
  rw [map_smul, inner_smul_left, inner_smul_right]
  have h1 :
      (starRingEnd ℂ) ⟪b f0Plus, unitaryPropagator ham 0 (t 0) (b (fPlus 0))⟫_ℂ =
        ⟪b (fPlus 0), unitaryPropagator ham (t 0) 0 (b f0Plus)⟫_ℂ := by
    rw [inner_conj_symm, unitaryPropagator_inner_left hcont hsa]
  have h2 :
      ⟪b f0Minus, unitaryPropagator ham 0 (t 0) (b (fMinus 0))⟫_ℂ =
        star ⟪b (fMinus 0), unitaryPropagator ham (t 0) 0 (b f0Minus)⟫_ℂ := by
    rw [Complex.star_def, inner_conj_symm, unitaryPropagator_inner_left hcont hsa]
  rw [h1, h2]
  ring

end RankOneProductFormula

/-! ### Transition amplitude estimates and density-operator matrix bound -/

section TransitionAndDensityBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Any transition amplitude between unit vectors under a unitary propagator has modulus at most
`1`. -/
theorem norm_inner_unitaryPropagator_le_one {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    (t t' : ℝ) {v w : H} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    ‖⟪v, unitaryPropagator ham t t' w⟫_ℂ‖ ≤ 1 := by
  calc
    ‖⟪v, unitaryPropagator ham t t' w⟫_ℂ‖
      ≤ ‖v‖ * ‖unitaryPropagator ham t t' w‖ := norm_inner_le_norm _ _
    _ = 1 := by rw [norm_unitaryPropagator_apply hcont hsa, hv, hw, mul_one]

/-- Direct fundamental-theorem-of-calculus estimate for off-diagonal transition amplitudes:
for orthogonal unit vectors `v` and `w` and `t' ≤ t`, the modulus `‖⟪v, U_{t, t'} w⟫‖` is bounded
by the integral of `‖ham s‖` over `[t', t]`. -/
theorem norm_inner_unitaryPropagator_le_integral_of_orthogonal {ham : ℝ → (H →L[ℂ] H)}
    (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {t' t : ℝ} (hle : t' ≤ t) {v w : H} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (horth : ⟪v, w⟫_ℂ = 0) :
    ‖⟪v, unitaryPropagator ham t t' w⟫_ℂ‖ ≤ ∫ s in t'..t, ‖ham s‖ := by
  let L : (H →L[ℂ] H) →L[ℝ] ℂ :=
    ((innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ H w)).restrictScalars ℝ
  let g : ℝ → ℂ := fun τ ↦ ⟪v, unitaryPropagator ham τ t' w⟫_ℂ
  let g' : ℝ → ℂ := fun τ ↦ (-Complex.I) * ⟪v, ham τ (unitaryPropagator ham τ t' w)⟫_ℂ
  have hderiv : ∀ τ : ℝ, HasDerivAt g (g' τ) τ := fun τ ↦ by
    have hL := L.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_unitaryPropagator_left hcont τ t')
    have hval : L ((-Complex.I) • ham τ * unitaryPropagator ham τ t') = g' τ := by
      change ⟪v, ((-Complex.I) • ham τ * unitaryPropagator ham τ t') w⟫_ℂ = _
      simp [g', inner_smul_right]
    rw [hval] at hL
    exact hL
  have hU_cont : Continuous (fun τ ↦ unitaryPropagator ham τ t') :=
    continuous_iff_continuousAt.mpr fun τ ↦
      (hasDerivAt_unitaryPropagator_left hcont τ t').continuousAt
  have hg'_cont : Continuous g' :=
    continuous_const.mul
      (continuous_const.inner (hcont.clm_apply (hU_cont.clm_apply continuous_const)))
  have hftc : ∫ τ in t'..t, g' τ = g t := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hderiv τ) (hg'_cont.intervalIntegrable t' t)
    have hinit : g t' = 0 := by simp [g, unitaryPropagator_self hcont, horth]
    simpa [hinit] using hsub
  have hpt : ∀ τ : ℝ, ‖g' τ‖ ≤ ‖ham τ‖ := fun τ ↦ by
    calc
      ‖g' τ‖ = ‖-Complex.I‖ * ‖⟪v, ham τ (unitaryPropagator ham τ t' w)⟫_ℂ‖ := norm_mul _ _
      _ = ‖⟪v, ham τ (unitaryPropagator ham τ t' w)⟫_ℂ‖ := by simp
      _ ≤ ‖v‖ * ‖ham τ (unitaryPropagator ham τ t' w)‖ := norm_inner_le_norm _ _
      _ ≤ 1 * (‖ham τ‖ * ‖unitaryPropagator ham τ t' w‖) := by
          rw [hv]
          exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) zero_le_one
      _ = ‖ham τ‖ := by rw [one_mul, norm_unitaryPropagator_apply hcont hsa, hw, mul_one]
  calc
    ‖⟪v, unitaryPropagator ham t t' w⟫_ℂ‖ = ‖∫ τ in t'..t, g' τ‖ := by rw [hftc]
    _ ≤ ∫ τ in t'..t, ‖g' τ‖ := intervalIntegral.norm_integral_le_integral_norm hle
    _ ≤ ∫ τ in t'..t, ‖ham τ‖ :=
        intervalIntegral.integral_mono_on hle (hg'_cont.norm.intervalIntegrable t' t)
          (hcont.norm.intervalIntegrable t' t) (fun τ _ ↦ hpt τ)

/-- Exponential bound on the `ℓ¹` column sum of transition amplitudes in a finite orthonormal
basis. -/
theorem sum_norm_inner_unitaryPropagator_le_exp {ι : Type*} [Fintype ι]
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    (b : OrthonormalBasis ι ℂ H) {t' t : ℝ} (hle : t' ≤ t) (k : ι) :
    ∑ k' : ι, ‖⟪b k', unitaryPropagator ham t t' (b k)⟫_ℂ‖ ≤
      Real.exp (((Fintype.card ι - 1 : ℕ) : ℝ) * ∫ s in t'..t, ‖ham s‖) := by
  classical
  have hsplit := (Finset.add_sum_erase Finset.univ
    (fun k' : ι ↦ ‖⟪b k', unitaryPropagator ham t t' (b k)⟫_ℂ‖) (Finset.mem_univ k)).symm
  have hdiag : ‖⟪b k, unitaryPropagator ham t t' (b k)⟫_ℂ‖ ≤ 1 :=
    norm_inner_unitaryPropagator_le_one hcont hsa t t' (b.orthonormal.1 k) (b.orthonormal.1 k)
  have hoff :
      ∑ k' ∈ Finset.univ.erase k, ‖⟪b k', unitaryPropagator ham t t' (b k)⟫_ℂ‖ ≤
        ((Fintype.card ι - 1 : ℕ) : ℝ) * (∫ s in t'..t, ‖ham s‖) := by
    calc
      ∑ k' ∈ Finset.univ.erase k, ‖⟪b k', unitaryPropagator ham t t' (b k)⟫_ℂ‖
        ≤ ∑ _k' ∈ Finset.univ.erase k, ∫ s in t'..t, ‖ham s‖ := by
          refine Finset.sum_le_sum fun k' hk' ↦ ?_
          exact norm_inner_unitaryPropagator_le_integral_of_orthogonal hcont hsa hle
            (b.orthonormal.1 k') (b.orthonormal.1 k)
            (b.orthonormal.2 (Finset.ne_of_mem_erase hk'))
      _ = ((Fintype.card ι - 1 : ℕ) : ℝ) * (∫ s in t'..t, ‖ham s‖) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ k),
            Finset.card_univ]
  calc
    ∑ k' : ι, ‖⟪b k', unitaryPropagator ham t t' (b k)⟫_ℂ‖
      = ‖⟪b k, unitaryPropagator ham t t' (b k)⟫_ℂ‖ +
          ∑ k' ∈ Finset.univ.erase k, ‖⟪b k', unitaryPropagator ham t t' (b k)⟫_ℂ‖ := hsplit
    _ ≤ 1 + ((Fintype.card ι - 1 : ℕ) : ℝ) * (∫ s in t'..t, ‖ham s‖) := add_le_add hdiag hoff
    _ = ((Fintype.card ι - 1 : ℕ) : ℝ) * (∫ s in t'..t, ‖ham s‖) + 1 := add_comm _ _
    _ ≤ Real.exp (((Fintype.card ι - 1 : ℕ) : ℝ) * (∫ s in t'..t, ‖ham s‖)) :=
        Real.add_one_le_exp _

/-- Unitary conjugation preserves density operators. -/
theorem isDensityOperator_conj_unitary {ρ : H →ₗ[ℂ] H}
    (hρ : QuantumInformation.IsDensityOperator ρ)
    {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    QuantumInformation.IsDensityOperator (U.toLinearMap * ρ * (star U).toLinearMap) := by
  rw [QuantumInformation.isDensityOperator_iff]
  have hu := Unitary.mem_iff.mp hU
  refine ⟨?_, ?_⟩
  · have hposCLM : (U ∘L ρ.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint U).IsPositive :=
      (ρ.isPositive_toContinuousLinearMap_iff.mpr hρ.isPositive).conj_adjoint U
    have heq :
        (U.toLinearMap * ρ * (star U).toLinearMap).toContinuousLinearMap =
          U ∘L ρ.toContinuousLinearMap ∘L ContinuousLinearMap.adjoint U := by
      ext x
      simp [ContinuousLinearMap.star_eq_adjoint]
    exact (LinearMap.isPositive_toContinuousLinearMap_iff _).mp (heq ▸ hposCLM)
  · calc
      LinearMap.trace ℂ H (U.toLinearMap * ρ * (star U).toLinearMap)
        = LinearMap.trace ℂ H ((star U).toLinearMap * (U.toLinearMap * ρ)) := by
          rw [LinearMap.trace_mul_comm]
      _ = LinearMap.trace ℂ H (((star U * U).toLinearMap) * ρ) := by simp [mul_assoc]
      _ = LinearMap.trace ℂ H ρ := by rw [hu.1]; simp
      _ = 1 := hρ.trace_eq_one

/-- Sum of moduli of all matrix elements of a density operator in a finite orthonormal basis is
bounded by the square of the basis cardinality. -/
theorem sum_norm_inner_densityOperator_le_sq {ι : Type*} [Fintype ι]
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    (b : OrthonormalBasis ι ℂ H) :
    ∑ i : ι, ∑ j : ι, ‖⟪b i, ρ (b j)⟫_ℂ‖ ≤ (Fintype.card ι : ℝ) ^ 2 := by
  obtain ⟨m, u, hu⟩ := ContinuousLinearMap.isPositive_iff_eq_sum_rankOne.mp
    (ρ.isPositive_toContinuousLinearMap_iff.mpr hρ.isPositive)
  have hρ_eq : ρ = ∑ k : Fin m, (InnerProductSpace.rankOne ℂ (u k) (u k) : H →ₗ[ℂ] H) := by
    simpa using congr_arg ContinuousLinearMap.toLinearMap hu
  have htrace_sq : ∑ k : Fin m, ‖u k‖ ^ 2 = 1 := by
    have htr : LinearMap.trace ℂ H ρ = ∑ k : Fin m, ((‖u k‖ : ℂ) ^ 2) := by
      rw [hρ_eq, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ QuantumInformation.trace_rankOne_self_eq_norm_sq (u k)
    have hre := congr_arg Complex.re (hρ.trace_eq_one.symm.trans htr)
    simpa [Complex.re_sum, sq] using hre.symm
  have hentry : ∀ i j : ι, ‖⟪b i, ρ (b j)⟫_ℂ‖ ≤ 1 := fun i j ↦ by
    have hval : ⟪b i, ρ (b j)⟫_ℂ = ∑ k : Fin m, ⟪u k, b j⟫_ℂ * ⟪b i, u k⟫_ℂ := by
      rw [hρ_eq, LinearMap.sum_apply, inner_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp [InnerProductSpace.rankOne_apply, inner_smul_right]
    rw [hval]
    calc
      ‖∑ k : Fin m, ⟪u k, b j⟫_ℂ * ⟪b i, u k⟫_ℂ‖
        ≤ ∑ k : Fin m, ‖⟪u k, b j⟫_ℂ‖ * ‖⟪b i, u k⟫_ℂ‖ :=
          (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _))
      _ ≤ ∑ k : Fin m, (‖u k‖ * ‖b j‖) * (‖b i‖ * ‖u k‖) :=
          Finset.sum_le_sum fun k _ ↦
            mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
              (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ∑ k : Fin m, ‖u k‖ ^ 2 :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [b.orthonormal.1 i, b.orthonormal.1 j, mul_one, one_mul, sq]
      _ = 1 := htrace_sq
  calc
    ∑ i : ι, ∑ j : ι, ‖⟪b i, ρ (b j)⟫_ℂ‖
      ≤ ∑ _i : ι, ∑ _j : ι, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
    _ = (Fintype.card ι : ℝ) ^ 2 := by simp [sq]

end TransitionAndDensityBounds

/-! ### Uniform `ℓ¹` bound for multitime quantum bi-probabilities -/

section UniformBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

private lemma sum_path_prod_le {ι : Type*} [Fintype ι] :
    ∀ {m : ℕ} (w : ι → ℝ) (K : Fin m → ι → ι → ℝ) (M : Fin m → ℝ),
      (∀ i, 0 ≤ w i) →
      (∀ j k' k, 0 ≤ K j k' k) →
      (∀ j, 0 ≤ M j) →
      (∀ j k, ∑ k' : ι, K j k' k ≤ M j) →
      ∑ f : Fin (m + 1) → ι, w (f 0) * ∏ j : Fin m, K j (f j.succ) (f j.castSucc) ≤
        (∑ i : ι, w i) * ∏ j : Fin m, M j
  | 0, w, _, _, _, _, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact le_of_eq (Fintype.sum_equiv (Equiv.funUnique (Fin 1) ι) _ _ (fun _ ↦ rfl))
  | m + 1, w, K, M, hw, hK, hM, hstep => by
    let e := Fin.snocEquiv (fun _ : Fin (m + 2) ↦ ι)
    have hrewrite :
        ∑ f : Fin (m + 2) → ι, w (f 0) * ∏ j : Fin (m + 1), K j (f j.succ) (f j.castSucc) =
          ∑ g : Fin (m + 1) → ι,
            (w (g 0) * ∏ j : Fin m, K j.castSucc (g j.succ) (g j.castSucc)) *
              ∑ a : ι, K (Fin.last m) a (g (Fin.last m)) := by
      rw [← Fintype.sum_equiv e
        (fun p ↦ w (e p 0) * ∏ j : Fin (m + 1), K j (e p j.succ) (e p j.castSucc))
        (fun f ↦ w (f 0) * ∏ j : Fin (m + 1), K j (f j.succ) (f j.castSucc))
        (fun _ ↦ rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Fin.prod_univ_castSucc, ← mul_assoc]
      simp only [e, Fin.snocEquiv_apply, Fin.succ_castSucc, Fin.succ_last, Fin.snoc_castSucc,
        Fin.snoc_last]
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
    rw [hrewrite, Fin.prod_univ_castSucc, ← mul_assoc]
    calc
      ∑ g : Fin (m + 1) → ι,
          (w (g 0) * ∏ j : Fin m, K j.castSucc (g j.succ) (g j.castSucc)) *
            ∑ a : ι, K (Fin.last m) a (g (Fin.last m))
        ≤ ∑ g : Fin (m + 1) → ι,
            (w (g 0) * ∏ j : Fin m, K j.castSucc (g j.succ) (g j.castSucc)) * M (Fin.last m) :=
          Finset.sum_le_sum fun g _ ↦ mul_le_mul_of_nonneg_left (hstep _ _)
            (mul_nonneg (hw _) (Finset.prod_nonneg fun j _ ↦ hK _ _ _))
      _ = (∑ g : Fin (m + 1) → ι,
            w (g 0) * ∏ j : Fin m, K j.castSucc (g j.succ) (g j.castSucc)) * M (Fin.last m) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ ((∑ i : ι, w i) * ∏ j : Fin m, M j.castSucc) * M (Fin.last m) :=
          mul_le_mul_of_nonneg_right
            (sum_path_prod_le w (fun j ↦ K j.castSucc) (fun j ↦ M j.castSucc)
              hw (fun j ↦ hK j.castSucc) (fun j ↦ hM j.castSucc) (fun j ↦ hstep j.castSucc))
            (hM _)

private lemma sum_intervalIntegral_fin {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ {m : ℕ} (t : Fin (m + 1) → ℝ),
      ∑ j : Fin m, ∫ s in (t j.castSucc)..(t j.succ), f s =
        ∫ s in (t 0)..(t (Fin.last m)), f s
  | 0, _ => by simp
  | m + 1, t => by
    rw [Fin.sum_univ_castSucc]
    have ih := sum_intervalIntegral_fin hf (t ∘ Fin.castSucc)
    simp only [Function.comp_apply, Fin.castSucc_zero] at ih
    simp_rw [Fin.succ_castSucc]
    rw [ih, Fin.succ_last]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

private lemma intervalIntegral_mono_Icc {f : ℝ → ℝ} (hf : Continuous f)
    (hf0 : ∀ s, 0 ≤ f s) {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    ∫ s in c..d, f s ≤ ∫ s in a..b, f s := by
  have h1 : 0 ≤ ∫ s in a..c, f s := intervalIntegral.integral_nonneg hac fun s _ ↦ hf0 s
  have h2 : 0 ≤ ∫ s in d..b, f s := intervalIntegral.integral_nonneg hdb fun s _ ↦ hf0 s
  have hsplit :
      (∫ s in a..c, f s) + (∫ s in c..d, f s) + (∫ s in d..b, f s) = ∫ s in a..b, f s := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
          (hf.intervalIntegrable _ _),
      intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
        (hf.intervalIntegrable _ _)]
  linarith

/-- Sharp endpoint `ℓ¹` bound for multitime quantum bi-probabilities over any monotone tuple of
`m + 1` times, depending only on the operator-norm integral over `[t 0, t (Fin.last m)]`. -/
theorem biProbL1Norm_quantumBiProb_le_endpoints {Ω : Type*} [Fintype Ω]
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P)
    {m : ℕ} {t : Fin (m + 1) → ℝ} (ht : Monotone t) :
    biProbL1Norm (quantumBiProb ham ρ P t) ≤
      (Module.finrank ℂ H : ℝ) ^ 2 *
        Real.exp (2 * ((Module.finrank ℂ H - 1 : ℕ) : ℝ) *
          ∫ s in (t 0)..(t (Fin.last m)), ‖ham s‖) := by
  let d := Module.finrank ℂ H
  obtain ⟨b, π, rfl⟩ := exists_rankOne_refinement hP
  refine (biProbL1Norm_mapDomain_le ham ρ (rankOnePVM b) π t).trans ?_
  let U0 : H →L[ℂ] H := unitaryPropagator ham (t 0) 0
  have hstarU0 : star U0 = unitaryPropagator ham 0 (t 0) :=
    star_unitaryPropagator hcont hsa (t 0) 0
  let ρ' : H →ₗ[ℂ] H := U0.toLinearMap * ρ * (star U0).toLinearMap
  have hρ' : QuantumInformation.IsDensityOperator ρ' :=
    isDensityOperator_conj_unitary hρ (unitaryPropagator_mem_unitary hcont hsa (t 0) 0)
  let W : Fin d → Fin d → ℝ := fun i j ↦ ‖⟪b i, ρ' (b j)⟫_ℂ‖
  let K : Fin m → Fin d → Fin d → ℝ :=
    fun j k' k ↦ ‖⟪b k', unitaryPropagator ham (t j.succ) (t j.castSucc) (b k)⟫_ℂ‖
  let M : Fin m → ℝ :=
    fun j ↦ Real.exp (((d - 1 : ℕ) : ℝ) * ∫ s in (t j.castSucc)..(t j.succ), ‖ham s‖)
  have hK_sum : ∀ (j : Fin m) (k : Fin d), ∑ k' : Fin d, K j k' k ≤ M j := fun j k ↦ by
    simpa [K, M, Fintype.card_fin] using
      sum_norm_inner_unitaryPropagator_le_exp hcont hsa b (ht (Fin.castSucc_le_succ j)) k
  have hpt : ∀ fPlus fMinus : Fin (m + 1) → Fin d,
      ‖quantumBiProb ham ρ (rankOnePVM b) t fPlus fMinus‖ ≤
        W (fPlus 0) (fMinus 0) *
          (∏ j : Fin m, K j (fPlus j.succ) (fPlus j.castSucc)) *
          (∏ j : Fin m, K j (fMinus j.succ) (fMinus j.castSucc)) := by
    intro fPlus fMinus
    rw [quantumBiProb_rankOnePVM_eq hcont hsa ρ b t fPlus fMinus, norm_mul, norm_mul, norm_prod]
    have hite : ‖(if fPlus (Fin.last m) = fMinus (Fin.last m) then (1 : ℂ) else 0)‖ ≤ 1 := by
      split_ifs <;> simp
    have hρ'_apply :
        (unitaryPropagator ham (t 0) 0).toLinearMap
            (ρ ((unitaryPropagator ham 0 (t 0)).toLinearMap (b (fMinus 0)))) =
          ρ' (b (fMinus 0)) := by
      simp [ρ', U0, hstarU0]
    have hprod :
        ∏ j : Fin m,
            ‖⟪b (fPlus j.succ),
                unitaryPropagator ham (t j.succ) (t j.castSucc) (b (fPlus j.castSucc))⟫_ℂ *
              star ⟪b (fMinus j.succ),
                unitaryPropagator ham (t j.succ) (t j.castSucc) (b (fMinus j.castSucc))⟫_ℂ‖ =
          (∏ j : Fin m, K j (fPlus j.succ) (fPlus j.castSucc)) *
            (∏ j : Fin m, K j (fMinus j.succ) (fMinus j.castSucc)) := by
      simp_rw [norm_mul, norm_star, Finset.prod_mul_distrib]
      rfl
    rw [hρ'_apply, hprod, mul_assoc]
    have hnonneg :
        0 ≤ W (fPlus 0) (fMinus 0) *
          ((∏ j : Fin m, K j (fPlus j.succ) (fPlus j.castSucc)) *
            (∏ j : Fin m, K j (fMinus j.succ) (fMinus j.castSucc))) :=
      mul_nonneg (norm_nonneg _)
        (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
    simpa [mul_assoc] using (mul_le_mul_of_nonneg_right hite hnonneg).trans_eq (one_mul _)
  have hprod_M :
      (∏ j : Fin m, M j) * (∏ j : Fin m, M j) =
        Real.exp (2 * ((d - 1 : ℕ) : ℝ) * ∫ s in (t 0)..(t (Fin.last m)), ‖ham s‖) := by
    have hsingle :
        ∏ j : Fin m, M j =
          Real.exp (((d - 1 : ℕ) : ℝ) * ∫ s in (t 0)..(t (Fin.last m)), ‖ham s‖) := by
      simp only [M, ← Real.exp_sum, ← Finset.mul_sum, sum_intervalIntegral_fin hcont.norm t]
    rw [hsingle, ← Real.exp_add]
    congr 1; ring
  have hW_sum : ∑ i : Fin d, ∑ j : Fin d, W i j ≤ (d : ℝ) ^ 2 := by
    simpa [W, Fintype.card_fin] using sum_norm_inner_densityOperator_le_sq hρ' b
  calc
    biProbL1Norm (quantumBiProb ham ρ (rankOnePVM b) t)
      ≤ ∑ fPlus : Fin (m + 1) → Fin d, ∑ fMinus : Fin (m + 1) → Fin d,
          W (fPlus 0) (fMinus 0) *
            (∏ j : Fin m, K j (fPlus j.succ) (fPlus j.castSucc)) *
            (∏ j : Fin m, K j (fMinus j.succ) (fMinus j.castSucc)) :=
        Finset.sum_le_sum fun fPlus _ ↦ Finset.sum_le_sum fun fMinus _ ↦ hpt fPlus fMinus
    _ = ∑ fPlus : Fin (m + 1) → Fin d,
          (∏ j : Fin m, K j (fPlus j.succ) (fPlus j.castSucc)) *
            ∑ fMinus : Fin (m + 1) → Fin d,
              W (fPlus 0) (fMinus 0) *
                ∏ j : Fin m, K j (fMinus j.succ) (fMinus j.castSucc) :=
        Finset.sum_congr rfl fun fPlus _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ fPlus : Fin (m + 1) → Fin d,
          (∏ j : Fin m, K j (fPlus j.succ) (fPlus j.castSucc)) *
            ((∑ j0 : Fin d, W (fPlus 0) j0) * ∏ j : Fin m, M j) :=
        Finset.sum_le_sum fun fPlus _ ↦
          mul_le_mul_of_nonneg_left
            (sum_path_prod_le (fun j0 ↦ W (fPlus 0) j0) K M
              (fun _ ↦ norm_nonneg _) (fun _ _ _ ↦ norm_nonneg _)
              (fun _ ↦ Real.exp_nonneg _) hK_sum)
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    _ = (∑ fPlus : Fin (m + 1) → Fin d,
          (∑ j0 : Fin d, W (fPlus 0) j0) *
            ∏ j : Fin m, K j (fPlus j.succ) (fPlus j.castSucc)) * ∏ j : Fin m, M j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ((∑ i0 : Fin d, ∑ j0 : Fin d, W i0 j0) * ∏ j : Fin m, M j) * ∏ j : Fin m, M j :=
        mul_le_mul_of_nonneg_right
          (sum_path_prod_le (fun i0 ↦ ∑ j0 : Fin d, W i0 j0) K M
            (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
            (fun _ _ _ ↦ norm_nonneg _) (fun _ ↦ Real.exp_nonneg _) hK_sum)
          (Finset.prod_nonneg fun _ _ ↦ Real.exp_nonneg _)
    _ = (∑ i0 : Fin d, ∑ j0 : Fin d, W i0 j0) * ((∏ j : Fin m, M j) * ∏ j : Fin m, M j) :=
        mul_assoc _ _ _
    _ ≤ (d : ℝ) ^ 2 *
          Real.exp (2 * ((d - 1 : ℕ) : ℝ) * ∫ s in (t 0)..(t (Fin.last m)), ‖ham s‖) := by
        rw [hprod_M]
        exact mul_le_mul_of_nonneg_right hW_sum (Real.exp_nonneg _)

/-- Uniform `ℓ¹` bound for multitime quantum bi-probabilities over any monotone time tuple in a
compact interval `[a, b]`. -/
theorem biProbL1Norm_quantumBiProb_le_Icc {Ω : Type*} [Fintype Ω]
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P)
    {a b : ℝ} (hab : a ≤ b) {n : ℕ} {t : Fin n → ℝ} (ht : Monotone t)
    (htIcc : ∀ j, t j ∈ Set.Icc a b) :
    biProbL1Norm (quantumBiProb ham ρ P t) ≤
      (Module.finrank ℂ H : ℝ) ^ 2 *
        Real.exp (2 * ((Module.finrank ℂ H - 1 : ℕ) : ℝ) * ∫ s in a..b, ‖ham s‖) := by
  cases n with
  | zero =>
    have hnorm : biProbL1Norm (quantumBiProb ham ρ P t) = 1 := by
      simp [biProbL1Norm_def, quantumBiProb_def, hρ.trace_eq_one]
    rw [hnorm]
    have hnt : Nontrivial H := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hρ.ne_zero (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)
    have hd : (1 : ℝ) ≤ (Module.finrank ℂ H : ℝ) := by
      exact_mod_cast (Module.finrank_pos (R := ℂ) (M := H)).nat_succ_le
    have hd2 : (1 : ℝ) ≤ (Module.finrank ℂ H : ℝ) ^ 2 := by nlinarith
    have hint : 0 ≤ ∫ s in a..b, ‖ham s‖ :=
      intervalIntegral.integral_nonneg hab fun s _ ↦ norm_nonneg _
    have hexp : 1 ≤ Real.exp (2 * ((Module.finrank ℂ H - 1 : ℕ) : ℝ) * ∫ s in a..b, ‖ham s‖) :=
      Real.one_le_exp (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) hint)
    nlinarith
  | succ m =>
    refine (biProbL1Norm_quantumBiProb_le_endpoints hcont hsa hρ hP ht).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) (Nat.cast_nonneg _))
    exact intervalIntegral_mono_Icc hcont.norm (fun _ ↦ norm_nonneg _)
      (htIcc 0).1 (htIcc (Fin.last m)).2

/-- Final-time `ℓ¹` bound for multitime quantum bi-probabilities with nonnegative monotone times,
depending only on the operator-norm integral over `[0, t (Fin.last n)]`. -/
theorem biProbL1Norm_quantumBiProb_le_zero_last {Ω : Type*} [Fintype Ω]
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P)
    {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : Monotone t) (ht0 : 0 ≤ t 0) :
    biProbL1Norm (quantumBiProb ham ρ P t) ≤
      (Module.finrank ℂ H : ℝ) ^ 2 *
        Real.exp (2 * ((Module.finrank ℂ H - 1 : ℕ) : ℝ) *
          ∫ s in (0 : ℝ)..(t (Fin.last n)), ‖ham s‖) :=
  biProbL1Norm_quantumBiProb_le_Icc hcont hsa hρ hP (ht0.trans (ht (Fin.zero_le _))) ht
    fun j ↦ ⟨ht0.trans (ht (Fin.zero_le j)), ht (Fin.le_last j)⟩

/-- Uniform `ℓ¹` bound for multitime quantum bi-probabilities over any monotone time tuple in
`[0, T]`. -/
theorem biProbL1Norm_quantumBiProb_le_Icc_zero {Ω : Type*} [Fintype Ω]
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P)
    {T : ℝ} (hT : 0 ≤ T) {n : ℕ} {t : Fin n → ℝ} (ht : Monotone t)
    (htIcc : ∀ j, t j ∈ Set.Icc 0 T) :
    biProbL1Norm (quantumBiProb ham ρ P t) ≤
      (Module.finrank ℂ H : ℝ) ^ 2 *
        Real.exp (2 * ((Module.finrank ℂ H - 1 : ℕ) : ℝ) * ∫ s in (0 : ℝ)..T, ‖ham s‖) :=
  biProbL1Norm_quantumBiProb_le_Icc hcont hsa hρ hP hT ht htIcc

/-- Uniform boundedness of the entire family of multitime quantum bi-probabilities over strictly
ordered time tuples in `[0, T]`, with explicit upper bound on the supremum of their `ℓ¹` norms. -/
theorem sSup_biProbL1Norm_quantumBiProb_le {Ω : Type*} [Fintype Ω]
    {ham : ℝ → (H →L[ℂ] H)} (hcont : Continuous ham) (hsa : ∀ s, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P)
    {T : ℝ} (hT : 0 ≤ T) :
    let S : Set ℝ :=
      { r : ℝ | ∃ (n : ℕ) (t : Fin (n + 1) ↪o ℝ),
          (∀ j, t j ∈ Set.Icc 0 T) ∧ r = biProbL1Norm (quantumBiProb ham ρ P t) }
    BddAbove S ∧
      sSup S ≤ (Module.finrank ℂ H : ℝ) ^ 2 *
        Real.exp (2 * ((Module.finrank ℂ H - 1 : ℕ) : ℝ) * ∫ s in (0 : ℝ)..T, ‖ham s‖) := by
  intro S
  set B : ℝ :=
    (Module.finrank ℂ H : ℝ) ^ 2 *
      Real.exp (2 * ((Module.finrank ℂ H - 1 : ℕ) : ℝ) * ∫ s in (0 : ℝ)..T, ‖ham s‖)
  have hmem : ∀ r ∈ S, r ≤ B := by
    rintro r ⟨n, t, htIcc, rfl⟩
    exact biProbL1Norm_quantumBiProb_le_Icc_zero hcont hsa hρ hP hT t.monotone htIcc
  have hne : S.Nonempty := by
    let t₀ : Fin 1 ↪o ℝ :=
      OrderEmbedding.ofStrictMono (fun _ : Fin 1 ↦ (0 : ℝ))
        (fun a b h ↦ absurd h (by simp [Subsingleton.elim a b]))
    exact ⟨biProbL1Norm (quantumBiProb ham ρ P t₀), 0, t₀, fun _ ↦ ⟨le_rfl, hT⟩, rfl⟩
  exact ⟨⟨B, hmem⟩, csSup_le hne hmem⟩

/-- Uniform `ℓ¹` bound for a Hamiltonian that is continuous and self-adjoint only on the compact
interval `[a, b]`, extended outside `[a, b]` by `TauCeti.extendIcc`. -/
theorem biProbL1Norm_quantumBiProb_extendIcc_le {Ω : Type*} [Fintype Ω]
    {ham : ℝ → (H →L[ℂ] H)} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn ham (Set.Icc a b))
    (hsa : ∀ s ∈ Set.Icc a b, IsSelfAdjoint (ham s))
    {ρ : H →ₗ[ℂ] H} (hρ : QuantumInformation.IsDensityOperator ρ)
    {P : Ω →₀ (H →ₗ[ℂ] H)} (hP : QuantumInformation.IsProjectiveMeasurement P)
    {n : ℕ} {t : Fin n → ℝ} (ht : Monotone t) (htIcc : ∀ j, t j ∈ Set.Icc a b) :
    biProbL1Norm (quantumBiProb (TauCeti.extendIcc a b hab ham) ρ P t) ≤
      (Module.finrank ℂ H : ℝ) ^ 2 *
        Real.exp (2 * ((Module.finrank ℂ H - 1 : ℕ) : ℝ) * ∫ s in a..b, ‖ham s‖) := by
  have hcont' : Continuous (TauCeti.extendIcc a b hab ham) :=
    TauCeti.continuous_extendIcc_of_continuousOn hab hcont
  have hsa' : ∀ s, IsSelfAdjoint (TauCeti.extendIcc a b hab ham s) := fun s ↦ by
    rw [TauCeti.extendIcc_apply]
    exact hsa _ (Set.projIcc a b hab s).property
  have hint :
      ∫ s in a..b, ‖TauCeti.extendIcc a b hab ham s‖ = ∫ s in a..b, ‖ham s‖ := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hab] at hs
    rw [TauCeti.extendIcc_of_mem hab ham hs]
  have h := biProbL1Norm_quantumBiProb_le_Icc hcont' hsa' hρ hP hab ht htIcc
  rwa [hint] at h

end UniformBound

end Papers.arxiv_2402_01218
