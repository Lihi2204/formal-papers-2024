module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuming Chen, Vitali Vougalter, "Existence
   of solutions for a class of integro-differential equations with the logarithmic Laplacian and
   transport", arXiv:2404.09019, https://arxiv.org/abs/2404.09019, DOI:
   https://doi.org/10.1007/s44007-024-00129-7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_09019/README.md.
-/

public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2404_09019.LinearSolvability
public import Papers.arxiv_2404_09019.NemytskiiNonlinearity

/-!
# Perturbed Contraction and Nonlinear Solvability (`arXiv:2404.09019`)

This module formalizes the main, perturbed, and auxiliary integro-differential equations from
Section 1 and the fixed-point contraction existence, uniqueness, nontriviality, and small-parameter
vanishing proofs from Section 2 (including Theorem 3) of Chen and Vougalter (`arXiv:2404.09019`):

1. **Main, perturbed, and auxiliary equations**: operator-domain and term-by-term almost-everywhere
   characterizations of `SolvesMainIntegroDiffEq`, `SolvesPerturbedEq`, and `SolvesAuxiliaryEq`,
   nontriviality of main-equation solutions when $f \ne 0$, equivalence under the decomposition
   $u = u_0 + u_p$, and the auxiliary solution operator `auxSolutionOp` ($t_g$) together with its
   self-map restriction `auxBallMap` ($t_g : B_\rho \to B_\rho$).
2. **Strict contraction, fixed-point solvability, and $\varepsilon \to 0^+$ vanishing**: deduction
   of $\rho > 0$ from the positive upper bound on $\varepsilon$, strict sub-unity $\sigma < 1$ of
   `driftLogContractionFactor` using $\|u_0\|_{L^2} > 0$, Banach contraction on $B_\rho$
   (`contractingWith_auxBallMap`), unique perturbed solution `perturbedSolution`,
   `contractingWith_and_existsUnique_perturbedSolution`, cumulative solution `cumulativeSolution`
   with `cumulativeSolution_ne_zero`, and vanishing $\|u_p(\varepsilon)\|_{L^2} \to 0$ as
   $\varepsilon \to 0^+$.

## Main declarations

* `Papers.arxiv_2404_09019.SolvesMainIntegroDiffEq`,
  `Papers.arxiv_2404_09019.solvesMainIntegroDiffEq_iff_ae`,
  `Papers.arxiv_2404_09019.ne_zero_of_solvesMainIntegroDiffEq`,
  `Papers.arxiv_2404_09019.SolvesPerturbedEq`,
  `Papers.arxiv_2404_09019.solvesPerturbedEq_iff_ae`,
  `Papers.arxiv_2404_09019.solvesPerturbedEq_iff_solvesMainIntegroDiffEq`,
  `Papers.arxiv_2404_09019.SolvesAuxiliaryEq`,
  `Papers.arxiv_2404_09019.solvesAuxiliaryEq_iff_ae`.
* `Papers.arxiv_2404_09019.auxSolutionOp`,
  `Papers.arxiv_2404_09019.bochnerPlancherelEquivReal_auxSolutionOp_ae`,
  `Papers.arxiv_2404_09019.ae_norm_bochnerPlancherelEquivReal_auxSolutionOp_le`,
  `Papers.arxiv_2404_09019.solvesAuxiliaryEq_iff_eq_auxSolutionOp`,
  `Papers.arxiv_2404_09019.auxBallMap`,
  `Papers.arxiv_2404_09019.isFixedPt_auxBallMap_iff_solvesPerturbedEq`.
* `Papers.arxiv_2404_09019.driftLogContractionFactor`,
  `Papers.arxiv_2404_09019.driftLogContractionFactor_lt_one`,
  `Papers.arxiv_2404_09019.contractingWith_auxBallMap`,
  `Papers.arxiv_2404_09019.perturbedSolution`,
  `Papers.arxiv_2404_09019.contractingWith_and_existsUnique_perturbedSolution`,
  `Papers.arxiv_2404_09019.cumulativeSolution`,
  `Papers.arxiv_2404_09019.solvesMainIntegroDiffEq_cumulativeSolution`,
  `Papers.arxiv_2404_09019.cumulativeSolution_ne_zero`,
  `Papers.arxiv_2404_09019.tendsto_norm_solvesPerturbedEq_zero`,
  `Papers.arxiv_2404_09019.tendsto_norm_perturbedSolution_zero`.

## Source correspondence

* `main.tex`:
  * `\label{h}`, Assumption 1, and post-Theorem-3
    remark (Eqs. 1.1, 1.8–1.9, 1.11, lines 134–140, 269–315, 353–355): `SolvesMainIntegroDiffEq`,
    `solvesMainIntegroDiffEq_iff_ae`, `ne_zero_of_solvesMainIntegroDiffEq`, `SolvesPerturbedEq`,
    `solvesPerturbedEq_iff_ae`, `solvesPerturbedEq_iff_solvesMainIntegroDiffEq`,
    `SolvesAuxiliaryEq`, `solvesAuxiliaryEq_iff_ae`.
  * `\label{eps}`, Theorem 3, and Section 2 (`\label{uhpKG}`, and small-$\varepsilon$
    remark at lines 551–552): `auxSolutionOp`, `bochnerPlancherelEquivReal_auxSolutionOp_ae`,
    `ae_norm_bochnerPlancherelEquivReal_auxSolutionOp_le`, `norm_auxSolutionOp_le`,
    `norm_auxSolutionOp_le_of_mem_l2ClosedBall`, `pos_radius_of_eps_bound`,
    `auxSolutionOp_mem_l2ClosedBall`, `auxBallMap`, `driftLogContractionFactor`,
    `driftLogContractionFactor_lt_one`, `norm_auxSolutionOp_sub_le_norm_nemytskiiL2_sub`,
    `norm_auxSolutionOp_sub_le`, `contractingWith_auxBallMap`, `perturbedSolution`,
    `contractingWith_and_existsUnique_perturbedSolution`, `cumulativeSolution`,
    `solvesMainIntegroDiffEq_cumulativeSolution`, `cumulativeSolution_ne_zero`,
    `tendsto_norm_solvesPerturbedEq_zero`, `tendsto_norm_perturbedSolution_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_09019

open MeasureTheory Filter Set TopologicalSpace PDE
open scoped ENNReal Topology

/-! ### 1. Main, Perturbed, and Auxiliary Integro-Differential Equations -/

private lemma exists_mem_driftLogLaplacian_domain_iff {a b : ℝ} {u : Lp ℝ 2 (volume : Measure ℝ)}
    {P : u ∈ (driftLogLaplacian a b).domain → Prop} :
    (∃ hu : u ∈ (driftLogLaplacian a b).domain, P hu) ↔
      ∃ (hu₁ : u ∈ (realLogLaplacian ℝ).domain) (hu₂ : u ∈ realLineDerivPMap.domain),
        P ((mem_driftLogLaplacian_domain_iff a b u).mpr ⟨hu₁, hu₂⟩) :=
  ⟨fun ⟨hu, hP⟩ ↦ let ⟨hu₁, hu₂⟩ := (mem_driftLogLaplacian_domain_iff a b u).mp hu
    ⟨hu₁, hu₂, hP⟩,
    fun ⟨hu₁, hu₂, hP⟩ ↦ ⟨(mem_driftLogLaplacian_domain_iff a b u).mpr ⟨hu₁, hu₂⟩, hP⟩⟩

section MainEq
variable (a b ε : ℝ) (f : Lp ℝ 2 (volume : Measure ℝ)) (K : Lp ℝ 1 (volume : Measure ℝ))
  {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g) (u : Lp ℝ 2 (volume : Measure ℝ))

/-- Operator-domain $L^2(\mathbb{R})$ formulation of the main nonlocal drift-logarithmic equation:
$-L_{a,b} u + f + \varepsilon (\mathcal{K} * g(u)) = 0$ for $u \in \mathcal{D}(L_{a,b})$. -/
def SolvesMainIntegroDiffEq : Prop :=
  ∃ hu : u ∈ (driftLogLaplacian a b).domain, -driftLogLaplacian a b ⟨u, hu⟩ + f +
    ε • TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume
      (nemytskiiL2 hg u) = 0

/-- Definitional unfolding of `SolvesMainIntegroDiffEq`. -/
theorem solvesMainIntegroDiffEq_def :
    SolvesMainIntegroDiffEq a b ε f K hg u =
      (∃ hu : u ∈ (driftLogLaplacian a b).domain, -driftLogLaplacian a b ⟨u, hu⟩ + f +
        ε • TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume
          (nemytskiiL2 hg u) = 0) := by rfl

/-- Characterization of `SolvesMainIntegroDiffEq` by domain membership and operator balance. -/
@[simp, grind =]
theorem solvesMainIntegroDiffEq_iff :
    SolvesMainIntegroDiffEq a b ε f K hg u ↔
      ∃ hu : u ∈ (driftLogLaplacian a b).domain, -driftLogLaplacian a b ⟨u, hu⟩ + f +
        ε • TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume
          (nemytskiiL2 hg u) = 0 := by rfl

/-- Term-by-term almost-everywhere pointwise characterization of `SolvesMainIntegroDiffEq`. -/
theorem solvesMainIntegroDiffEq_iff_ae :
    SolvesMainIntegroDiffEq a b ε f K hg u ↔
      ∃ (hu₁ : u ∈ (realLogLaplacian ℝ).domain) (hu₂ : u ∈ realLineDerivPMap.domain),
        ∀ᵐ x ∂(volume : Measure ℝ),
          -(1 / 2 : ℝ) * (realLogLaplacian ℝ ⟨u, hu₁⟩ : ℝ → ℝ) x +
            b * (realLineDerivPMap ⟨u, hu₂⟩ : ℝ → ℝ) x + a * (u : ℝ → ℝ) x + (f : ℝ → ℝ) x +
            ∫ y : ℝ, (ε * (K : ℝ → ℝ) (x - y)) * g ((u : ℝ → ℝ) y) = 0 := by
  rw [solvesMainIntegroDiffEq_iff, exists_mem_driftLogLaplacian_domain_iff]
  refine exists_congr fun hu₁ ↦ exists_congr fun hu₂ ↦ ?_
  set conv := TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume
    (nemytskiiL2 hg u)
  set L₁ := realLogLaplacian ℝ ⟨u, hu₁⟩; set L₂ := realLineDerivPMap ⟨u, hu₂⟩
  have hlin : -((1 / 2 : ℝ) • L₁ - b • L₂ - a • u) = -(1 / 2 : ℝ) • L₁ + b • L₂ + a • u := by
    abel_nf; module
  rw [driftLogLaplacian_apply_of_mem a b _ hu₁ hu₂, hlin, Lp.ext_iff]
  have hae := (Lp.coeFn_add (-(1 / 2 : ℝ) • L₁ + b • L₂ + a • u + f) (ε • conv)).and <|
    (Lp.coeFn_add (-(1 / 2 : ℝ) • L₁ + b • L₂ + a • u) f).and <|
    (Lp.coeFn_add (-(1 / 2 : ℝ) • L₁ + b • L₂) (a • u)).and <|
    (Lp.coeFn_add (-(1 / 2 : ℝ) • L₁) (b • L₂)).and <|
    (Lp.coeFn_smul (-(1 / 2 : ℝ)) L₁).and <| (Lp.coeFn_smul b L₂).and <|
    (Lp.coeFn_smul a u).and <| (Lp.coeFn_smul ε conv).and <|
    (coeFn_convolutionLp_nemytskiiL2 hg K u).and (Lp.coeFn_zero ℝ 2 (volume : Measure ℝ))
  refine Filter.eventually_congr (hae.mono fun x
    ⟨ha1, ha2, ha3, ha4, hs1, hs2, hs3, hs4, hconv, hz⟩ ↦ ?_)
  dsimp only at hconv
  have hint : ∫ y : ℝ, (ε * (K : ℝ → ℝ) (x - y)) * g ((u : ℝ → ℝ) y) =
      ε * ∫ y : ℝ, (K : ℝ → ℝ) (x - y) * g ((u : ℝ → ℝ) y) := by
    simp_rw [mul_assoc]; exact integral_const_mul ε _
  rw [ha1, Pi.add_apply, ha2, Pi.add_apply, ha3, Pi.add_apply, ha4, Pi.add_apply,
    hs1, hs2, hs3, hs4, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hconv, hz, Pi.zero_apply, hint]
end MainEq

/-- Nontriviality of solutions: if $f \ne 0$ and $g(0) = 0$, every $L^2(\mathbb{R})$ solution $u$
of `SolvesMainIntegroDiffEq` satisfies $u \ne 0$. -/
theorem ne_zero_of_solvesMainIntegroDiffEq {a b ε : ℝ} {f : Lp ℝ 2 (volume : Measure ℝ)}
    (hf : f ≠ 0) {K : Lp ℝ 1 (volume : Measure ℝ)} {M : ℝ} {g : ℝ → ℝ}
    {hg : IsAdmissibleNonlinearity M g} {u : Lp ℝ 2 (volume : Measure ℝ)}
    (hu : SolvesMainIntegroDiffEq a b ε f K hg u) : u ≠ 0 := by
  rintro rfl
  obtain ⟨hdom, heq⟩ := (solvesMainIntegroDiffEq_iff a b ε f K hg 0).mp hu
  have h0 : (⟨0, hdom⟩ : (driftLogLaplacian a b).domain) = 0 := Subtype.ext rfl
  rw [h0, LinearPMap.map_zero, neg_zero, zero_add, nemytskiiL2_zero hg, map_zero, smul_zero,
    add_zero] at heq
  exact hf heq

section PerturbedEq
variable (a b ε : ℝ) (u₀ : Lp ℝ 2 (volume : Measure ℝ)) (K : Lp ℝ 1 (volume : Measure ℝ))
  {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g) (uₚ : Lp ℝ 2 (volume : Measure ℝ))

/-- Operator-domain $L^2(\mathbb{R})$ formulation of the perturbed nonlinear equation:
$L_{a,b} u_p = \varepsilon (\mathcal{K} * g(u_0 + u_p))$ for $u_p \in \mathcal{D}(L_{a,b})$. -/
def SolvesPerturbedEq : Prop :=
  ∃ huₚ : uₚ ∈ (driftLogLaplacian a b).domain, driftLogLaplacian a b ⟨uₚ, huₚ⟩ =
    ε • TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume
      (nemytskiiL2 hg (u₀ + uₚ))

/-- Definitional unfolding of `SolvesPerturbedEq`. -/
theorem solvesPerturbedEq_def :
    SolvesPerturbedEq a b ε u₀ K hg uₚ =
      (∃ huₚ : uₚ ∈ (driftLogLaplacian a b).domain, driftLogLaplacian a b ⟨uₚ, huₚ⟩ =
        ε • TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume
          (nemytskiiL2 hg (u₀ + uₚ))) := by rfl

/-- Characterization of `SolvesPerturbedEq` by domain membership and operator equality. -/
@[simp, grind =]
theorem solvesPerturbedEq_iff :
    SolvesPerturbedEq a b ε u₀ K hg uₚ ↔
      ∃ huₚ : uₚ ∈ (driftLogLaplacian a b).domain, driftLogLaplacian a b ⟨uₚ, huₚ⟩ =
        ε • TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume
          (nemytskiiL2 hg (u₀ + uₚ)) := by rfl

/-- Term-by-term almost-everywhere pointwise characterization of `SolvesPerturbedEq`. -/
theorem solvesPerturbedEq_iff_ae :
    SolvesPerturbedEq a b ε u₀ K hg uₚ ↔
      ∃ (hu₁ : uₚ ∈ (realLogLaplacian ℝ).domain) (hu₂ : uₚ ∈ realLineDerivPMap.domain),
        ∀ᵐ x ∂(volume : Measure ℝ),
          (1 / 2 : ℝ) * (realLogLaplacian ℝ ⟨uₚ, hu₁⟩ : ℝ → ℝ) x -
            b * (realLineDerivPMap ⟨uₚ, hu₂⟩ : ℝ → ℝ) x - a * (uₚ : ℝ → ℝ) x =
            ε * ∫ y : ℝ, (K : ℝ → ℝ) (x - y) * g ((u₀ : ℝ → ℝ) y + (uₚ : ℝ → ℝ) y) := by
  rw [solvesPerturbedEq_iff, exists_mem_driftLogLaplacian_domain_iff]
  refine exists_congr fun hu₁ ↦ exists_congr fun hu₂ ↦ ?_
  set conv := TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume
    (nemytskiiL2 hg (u₀ + uₚ))
  set L₁ := realLogLaplacian ℝ ⟨uₚ, hu₁⟩; set L₂ := realLineDerivPMap ⟨uₚ, hu₂⟩
  rw [driftLogLaplacian_apply_of_mem a b _ hu₁ hu₂, Lp.ext_iff]
  have hae := (Lp.coeFn_sub ((1 / 2 : ℝ) • L₁ - b • L₂) (a • uₚ)).and <|
    (Lp.coeFn_sub ((1 / 2 : ℝ) • L₁) (b • L₂)).and <|
    (Lp.coeFn_smul (1 / 2 : ℝ) L₁).and <| (Lp.coeFn_smul b L₂).and <|
    (Lp.coeFn_smul a uₚ).and <| (Lp.coeFn_smul ε conv).and
    (coeFn_convolutionLp_nemytskiiL2 hg K (u₀ + uₚ))
  refine Filter.eventually_congr (hae.mono fun x ⟨hs1, hs2, hsm1, hsm2, hsm3, hsm4, hconv⟩ ↦ ?_)
  dsimp only at hconv
  have hint : ∫ y : ℝ,
      (K : ℝ → ℝ) (x - y) * g (((u₀ + uₚ : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) y) =
      ∫ y : ℝ, (K : ℝ → ℝ) (x - y) * g ((u₀ : ℝ → ℝ) y + (uₚ : ℝ → ℝ) y) :=
    integral_congr_ae ((Lp.coeFn_add u₀ uₚ).mono fun y hy ↦ by dsimp only; rw [hy, Pi.add_apply])
  rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hsm1, hsm2, hsm3, hsm4,
    Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hconv, hint]
end PerturbedEq

/-- Cumulative ansatz equivalence: for $u_0 = L_{a,b}^{-1} f$ ($b \ne 0$), $u_p$ solves
`SolvesPerturbedEq` iff $u = u_0 + u_p$ solves `SolvesMainIntegroDiffEq`. -/
theorem solvesPerturbedEq_iff_solvesMainIntegroDiffEq {a b : ℝ} (hb : b ≠ 0) (ε : ℝ)
    (f : Lp ℝ 2 (volume : Measure ℝ)) (K : Lp ℝ 1 (volume : Measure ℝ))
    {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g) (uₚ : Lp ℝ 2 (volume : Measure ℝ)) :
    SolvesPerturbedEq a b ε (driftLogLinearSolution a b hb f) K hg uₚ ↔
      SolvesMainIntegroDiffEq a b ε f K hg (driftLogLinearSolution a b hb f + uₚ) := by
  rw [solvesPerturbedEq_iff, solvesMainIntegroDiffEq_iff]
  have hu₀ := driftLogLinearSolution_mem_domain a b hb f
  set u₀ := driftLogLinearSolution a b hb f
  have hLu₀ : driftLogLaplacian a b ⟨u₀, hu₀⟩ = f :=
    driftLogLaplacian_driftLogLinearSolution a b hb f
  set rhs := ε • TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume
    (nemytskiiL2 hg (u₀ + uₚ))
  refine ⟨fun ⟨huₚ, heq⟩ ↦ ?_, fun ⟨hsum, heq⟩ ↦ ?_⟩
  · have hsum := (driftLogLaplacian a b).domain.add_mem hu₀ huₚ
    have hsplit : (⟨u₀ + uₚ, hsum⟩ : (driftLogLaplacian a b).domain) = ⟨u₀, hu₀⟩ + ⟨uₚ, huₚ⟩ :=
      Subtype.ext rfl
    refine ⟨hsum, ?_⟩; rw [hsplit, LinearPMap.map_add, hLu₀, heq]; abel
  · have huₚ := ((driftLogLaplacian a b).domain.add_mem_iff_right hu₀).mp hsum
    have hsplit : (⟨u₀ + uₚ, hsum⟩ : (driftLogLaplacian a b).domain) = ⟨u₀, hu₀⟩ + ⟨uₚ, huₚ⟩ :=
      Subtype.ext rfl
    rw [hsplit, LinearPMap.map_add, hLu₀] at heq
    exact ⟨huₚ, eq_of_sub_eq_zero (by
      calc driftLogLaplacian a b ⟨uₚ, huₚ⟩ - rhs
          = -(-(f + driftLogLaplacian a b ⟨uₚ, huₚ⟩) + f + rhs) := by abel
        _ = 0 := by rw [heq, neg_zero])⟩

section AuxiliaryEq
variable (a b ε : ℝ) (u₀ : Lp ℝ 2 (volume : Measure ℝ)) (K : Lp ℝ 1 (volume : Measure ℝ))
  {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g) (v u : Lp ℝ 2 (volume : Measure ℝ))

/-- Operator-domain $L^2(\mathbb{R})$ formulation of the linearized auxiliary equation:
$L_{a,b} u = \varepsilon (\mathcal{K} * g(u_0 + v))$ for $u \in \mathcal{D}(L_{a,b})$. -/
def SolvesAuxiliaryEq : Prop :=
  ∃ hu : u ∈ (driftLogLaplacian a b).domain, driftLogLaplacian a b ⟨u, hu⟩ =
    ε • TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume
      (nemytskiiL2 hg (u₀ + v))

/-- Definitional unfolding of `SolvesAuxiliaryEq`. -/
theorem solvesAuxiliaryEq_def :
    SolvesAuxiliaryEq a b ε u₀ K hg v u =
      (∃ hu : u ∈ (driftLogLaplacian a b).domain, driftLogLaplacian a b ⟨u, hu⟩ =
        ε • TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume
          (nemytskiiL2 hg (u₀ + v))) := by rfl

/-- Characterization of `SolvesAuxiliaryEq` by domain membership and operator equality. -/
@[simp, grind =]
theorem solvesAuxiliaryEq_iff :
    SolvesAuxiliaryEq a b ε u₀ K hg v u ↔
      ∃ hu : u ∈ (driftLogLaplacian a b).domain, driftLogLaplacian a b ⟨u, hu⟩ =
        ε • TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume
          (nemytskiiL2 hg (u₀ + v)) := by rfl

/-- Term-by-term almost-everywhere pointwise characterization of `SolvesAuxiliaryEq`. -/
theorem solvesAuxiliaryEq_iff_ae :
    SolvesAuxiliaryEq a b ε u₀ K hg v u ↔
      ∃ (hu₁ : u ∈ (realLogLaplacian ℝ).domain) (hu₂ : u ∈ realLineDerivPMap.domain),
        ∀ᵐ x ∂(volume : Measure ℝ),
          (1 / 2 : ℝ) * (realLogLaplacian ℝ ⟨u, hu₁⟩ : ℝ → ℝ) x -
            b * (realLineDerivPMap ⟨u, hu₂⟩ : ℝ → ℝ) x - a * (u : ℝ → ℝ) x =
            ε * ∫ y : ℝ, (K : ℝ → ℝ) (x - y) * g ((u₀ : ℝ → ℝ) y + (v : ℝ → ℝ) y) := by
  rw [solvesAuxiliaryEq_iff, exists_mem_driftLogLaplacian_domain_iff]
  refine exists_congr fun hu₁ ↦ exists_congr fun hu₂ ↦ ?_
  set conv := TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume
    (nemytskiiL2 hg (u₀ + v))
  set L₁ := realLogLaplacian ℝ ⟨u, hu₁⟩; set L₂ := realLineDerivPMap ⟨u, hu₂⟩
  rw [driftLogLaplacian_apply_of_mem a b _ hu₁ hu₂, Lp.ext_iff]
  have hae := (Lp.coeFn_sub ((1 / 2 : ℝ) • L₁ - b • L₂) (a • u)).and <|
    (Lp.coeFn_sub ((1 / 2 : ℝ) • L₁) (b • L₂)).and <|
    (Lp.coeFn_smul (1 / 2 : ℝ) L₁).and <| (Lp.coeFn_smul b L₂).and <|
    (Lp.coeFn_smul a u).and <| (Lp.coeFn_smul ε conv).and
    (coeFn_convolutionLp_nemytskiiL2 hg K (u₀ + v))
  refine Filter.eventually_congr (hae.mono fun x ⟨hs1, hs2, hsm1, hsm2, hsm3, hsm4, hconv⟩ ↦ ?_)
  dsimp only at hconv
  have hint : ∫ y : ℝ,
      (K : ℝ → ℝ) (x - y) * g (((u₀ + v : Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) y) =
      ∫ y : ℝ, (K : ℝ → ℝ) (x - y) * g ((u₀ : ℝ → ℝ) y + (v : ℝ → ℝ) y) :=
    integral_congr_ae ((Lp.coeFn_add u₀ v).mono fun y hy ↦ by dsimp only; rw [hy, Pi.add_apply])
  rw [hs1, Pi.sub_apply, hs2, Pi.sub_apply, hsm1, hsm2, hsm3, hsm4,
    Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hconv, hint]
end AuxiliaryEq

section AuxSolutionOp
variable (a b : ℝ) (hb : b ≠ 0) (ε : ℝ) (u₀ : Lp ℝ 2 (volume : Measure ℝ))
  (K : Lp ℝ 1 (volume : Measure ℝ)) {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g)
  (v : Lp ℝ 2 (volume : Measure ℝ))

/-- Nonlinear auxiliary solution operator $t_g : L^2(\mathbb{R}) \to L^2(\mathbb{R})$ mapping $v$
to $\varepsilon L_{a,b}^{-1}(\mathcal{K} * g(u_0 + v))$. -/
def auxSolutionOp : Lp ℝ 2 (volume : Measure ℝ) :=
  ε • driftLogInverseCLM a b hb
    (TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume
      (nemytskiiL2 hg (u₀ + v)))

/-- Definitional unfolding of `auxSolutionOp`. -/
theorem auxSolutionOp_def :
    auxSolutionOp a b hb ε u₀ K hg v = ε • driftLogInverseCLM a b hb
      (TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume
        (nemytskiiL2 hg (u₀ + v))) := by rfl

/-- Angular Fourier representation for $u = t_g v$ under `Lp.bochnerPlancherelEquivReal ℂ` and
`bochnerFourier`:
$\widehat{u}(p) = \varepsilon \sqrt{2\pi}\,\widehat{\mathcal{K}}(p)\,\widehat{g(u_0 + v)}(p) /
\lambda_{a,b}(p)$ almost everywhere on $\mathbb{R}$. -/
theorem bochnerPlancherelEquivReal_auxSolutionOp_ae :
    (Lp.bochnerPlancherelEquivReal ℂ
        (Lp.ofRealL2CLM volume (auxSolutionOp a b hb ε u₀ K hg v)) : ℝ → ℂ)
      =ᵐ[volume] fun p : ℝ ↦ (ε : ℂ) * (Real.sqrt (2 * Real.pi) : ℂ) *
        (bochnerFourier (fun x ↦ ((K : ℝ → ℝ) x : ℂ)) p *
          (Lp.bochnerPlancherelEquivReal ℂ
            (Lp.ofRealL2CLM volume (nemytskiiL2 hg (u₀ + v))) : ℝ → ℂ) p /
          driftLogSymbol a b p) := by
  set U := Lp.bochnerPlancherelEquivReal ℂ
  set conv := TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume
    (nemytskiiL2 hg (u₀ + v))
  have hsmul : U (Lp.ofRealL2CLM volume (auxSolutionOp a b hb ε u₀ K hg v)) =
      (ε : ℂ) • U (Lp.ofRealL2CLM volume (driftLogInverseCLM a b hb conv)) := by
    rw [auxSolutionOp_def, (Lp.ofRealL2CLM volume).map_smul,
      show ε • Lp.ofRealL2CLM volume (driftLogInverseCLM a b hb conv) =
        (ε : ℂ) • Lp.ofRealL2CLM volume (driftLogInverseCLM a b hb conv) from rfl,
      U.map_smul]
  rw [hsmul]
  filter_upwards [Lp.coeFn_smul (ε : ℂ)
      (U (Lp.ofRealL2CLM volume (driftLogInverseCLM a b hb conv))),
    bochnerPlancherelEquivReal_driftLogInverseCLM_ae a b hb conv,
    bochnerPlancherelEquivReal_convolutionLp_real K (nemytskiiL2 hg (u₀ + v))]
    with p hsm hinv hconv
  rw [hsm, Pi.smul_apply, smul_eq_mul, hinv, hconv]; ring
end AuxSolutionOp

/-- Pointwise almost-everywhere angular Fourier bound for `auxSolutionOp`: for $\varepsilon \ge 0$
and $b \ne 0$, $|\widehat{t_g v}(p)| \le \varepsilon (\|\mathcal{K}\|_{L^1} / C_{a,b})
|\widehat{g(u_0 + v)}(p)|$ almost everywhere on $\mathbb{R}$. -/
theorem ae_norm_bochnerPlancherelEquivReal_auxSolutionOp_le (a b : ℝ) (hb : b ≠ 0) {ε : ℝ}
    (hε0 : 0 ≤ ε) (u₀ : Lp ℝ 2 (volume : Measure ℝ)) (K : Lp ℝ 1 (volume : Measure ℝ))
    {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    ∀ᵐ p ∂(volume : Measure ℝ),
      ‖(Lp.bochnerPlancherelEquivReal ℂ
          (Lp.ofRealL2CLM volume (auxSolutionOp a b hb ε u₀ K hg v)) : ℝ → ℂ) p‖ ≤
        ε * (‖K‖ / driftLogLowerBound a b) *
          ‖(Lp.bochnerPlancherelEquivReal ℂ
              (Lp.ofRealL2CLM volume (nemytskiiL2 hg (u₀ + v))) : ℝ → ℂ) p‖ := by
  set U := Lp.bochnerPlancherelEquivReal ℂ
  set conv := TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume
    (nemytskiiL2 hg (u₀ + v))
  have hsmul : U (Lp.ofRealL2CLM volume (auxSolutionOp a b hb ε u₀ K hg v)) =
      (ε : ℂ) • U (Lp.ofRealL2CLM volume (driftLogInverseCLM a b hb conv)) := by
    rw [auxSolutionOp_def, (Lp.ofRealL2CLM volume).map_smul,
      show ε • Lp.ofRealL2CLM volume (driftLogInverseCLM a b hb conv) =
        (ε : ℂ) • Lp.ofRealL2CLM volume (driftLogInverseCLM a b hb conv) from rfl,
      U.map_smul]
  rw [hsmul]
  filter_upwards [Lp.coeFn_smul (ε : ℂ)
      (U (Lp.ofRealL2CLM volume (driftLogInverseCLM a b hb conv))),
    ae_norm_bochnerPlancherelEquivReal_driftLogInverseCLM_convolutionLp_le hb K
      (nemytskiiL2 hg (u₀ + v))] with p hsm hbd
  rw [hsm, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left hbd hε0

/-- Difference identity $t_{g_1} v_1 - t_{g_2} v_2 = \varepsilon L_{a,b}^{-1}(\mathcal{K} *
(g_1(u_0 + v_1) - g_2(u_0 + v_2)))$. -/
theorem auxSolutionOp_sub_eq (a b : ℝ) (hb : b ≠ 0) (ε : ℝ)
    (K : Lp ℝ 1 (volume : Measure ℝ)) {M₁ M₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IsAdmissibleNonlinearity M₁ g₁) (hg₂ : IsAdmissibleNonlinearity M₂ g₂)
    (u₀ v₁ v₂ : Lp ℝ 2 (volume : Measure ℝ)) :
    auxSolutionOp a b hb ε u₀ K hg₁ v₁ - auxSolutionOp a b hb ε u₀ K hg₂ v₂ =
      ε • driftLogInverseCLM a b hb
        (TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume
          (nemytskiiL2 hg₁ (u₀ + v₁) - nemytskiiL2 hg₂ (u₀ + v₂))) := by
  rw [auxSolutionOp_def, auxSolutionOp_def, ContinuousLinearMap.map_sub,
    ContinuousLinearMap.map_sub, smul_sub]

/-- Unique $L^2(\mathbb{R})$ solvability of `SolvesAuxiliaryEq`: for $b \ne 0$, $u$ solves the
auxiliary problem for $v$ iff $u = t_g v$. -/
theorem solvesAuxiliaryEq_iff_eq_auxSolutionOp {a b : ℝ} (hb : b ≠ 0) (ε : ℝ)
    (u₀ : Lp ℝ 2 (volume : Measure ℝ)) (K : Lp ℝ 1 (volume : Measure ℝ))
    {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g) (v u : Lp ℝ 2 (volume : Measure ℝ)) :
    SolvesAuxiliaryEq a b ε u₀ K hg v u ↔ u = auxSolutionOp a b hb ε u₀ K hg v := by
  rw [solvesAuxiliaryEq_iff, auxSolutionOp_def]
  set conv := TauCeti.convolutionLp (p := 2) ENNReal.ofNat_ne_top (K : ℝ → ℝ) volume
    (nemytskiiL2 hg (u₀ + v))
  refine ⟨fun ⟨_, heq⟩ ↦ ?_, ?_⟩
  · have hu_eq : u = driftLogInverseCLM a b hb (ε • conv) :=
      eq_driftLogInverseCLM_of_driftLogLaplacian_eq hb heq
    rw [hu_eq, (driftLogInverseCLM a b hb).map_smul ε conv]
  · rintro rfl; rw [← (driftLogInverseCLM a b hb).map_smul ε conv]
    exact ⟨driftLogInverseCLM_mem_domain a b hb (ε • conv),
      driftLogLaplacian_driftLogInverseCLM a b hb (ε • conv)⟩

/-- $L^2(\mathbb{R})$ norm bound for `auxSolutionOp`: for $\varepsilon \ge 0$ and $b \ne 0$,
$\|t_g v\|_{L^2} \le \varepsilon (\|\mathcal{K}\|_{L^1} / C_{a,b}) \|g(u_0 + v)\|_{L^2}$. -/
theorem norm_auxSolutionOp_le (a b : ℝ) (hb : b ≠ 0) {ε : ℝ} (hε0 : 0 ≤ ε)
    (u₀ : Lp ℝ 2 (volume : Measure ℝ)) (K : Lp ℝ 1 (volume : Measure ℝ))
    {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g) (v : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖auxSolutionOp a b hb ε u₀ K hg v‖ ≤
      ε * (‖K‖ / driftLogLowerBound a b) * ‖nemytskiiL2 hg (u₀ + v)‖ := by
  rw [auxSolutionOp_def, norm_smul, Real.norm_of_nonneg hε0, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_driftLogInverseCLM_convolutionLp_le hb K _) hε0

/-- Uniform closed-ball norm estimate: for $\varepsilon \ge 0$, $\rho \le 1$, and $v \in B_\rho$,
$\|t_g v\|_{L^2} \le \varepsilon (\|\mathcal{K}\|_{L^1} / C_{a,b}) M (\|u_0\|_{L^2} + 1)$. -/
theorem norm_auxSolutionOp_le_of_mem_l2ClosedBall (a b : ℝ) (hb : b ≠ 0) {ε : ℝ} (hε0 : 0 ≤ ε)
    {ρ : ℝ} (hρ1 : ρ ≤ 1) (u₀ : Lp ℝ 2 (volume : Measure ℝ)) (K : Lp ℝ 1 (volume : Measure ℝ))
    {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g)
    {v : Lp ℝ 2 (volume : Measure ℝ)} (hv : v ∈ l2ClosedBall ρ) :
    ‖auxSolutionOp a b hb ε u₀ K hg v‖ ≤
      ε * (‖K‖ / driftLogLowerBound a b) * (M * (‖u₀‖ + 1)) :=
  (norm_auxSolutionOp_le a b hb hε0 u₀ K hg v).trans <|
    mul_le_mul_of_nonneg_left (norm_nemytskiiL2_add_le_of_mem_l2ClosedBall hg hρ1 u₀ v hv)
      (mul_nonneg hε0 (div_nonneg (norm_nonneg K) (driftLogLowerBound_pos hb).le))

/-- Strict positivity $\rho > 0$ deduced from $0 < \varepsilon \le \frac{\rho C_{a,b}}{M
\|\mathcal{K}\|_{L^1} (\|u_0\|_{L^2} + 1)}$ when $b \ne 0$, $\mathcal{K} \ne 0$, and $g$ is
admissible. -/
theorem pos_radius_of_eps_bound {a b : ℝ} (hb : b ≠ 0) (u₀ : Lp ℝ 2 (volume : Measure ℝ))
    {K : Lp ℝ 1 (volume : Measure ℝ)} (hK : K ≠ 0) {ρ M : ℝ} {g : ℝ → ℝ}
    (hg : IsAdmissibleNonlinearity M g) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε ≤ ρ * driftLogLowerBound a b / (M * ‖K‖ * (‖u₀‖ + 1))) : 0 < ρ := by
  have hC : 0 < driftLogLowerBound a b := driftLogLowerBound_pos hb
  have hD : 0 < M * ‖K‖ * (‖u₀‖ + 1) := mul_pos (mul_pos hg.pos_bound (norm_pos_iff.mpr hK))
    (add_pos_of_nonneg_of_pos (norm_nonneg u₀) zero_lt_one)
  exact pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos hε0 hD) ((le_div_iff₀ hD).mp hε)) hC.le

/-- Closed-ball invariance: when $b \ne 0$, $\mathcal{K} \ne 0$, $\rho \le 1$, and
$0 \le \varepsilon \le \frac{\rho C_{a,b}}{M \|\mathcal{K}\|_{L^1} (\|u_0\|_{L^2} + 1)}$,
`auxSolutionOp` maps $B_\rho$ into $B_\rho$. -/
theorem auxSolutionOp_mem_l2ClosedBall (a b : ℝ) (hb : b ≠ 0) (u₀ : Lp ℝ 2 (volume : Measure ℝ))
    {K : Lp ℝ 1 (volume : Measure ℝ)} (hK : K ≠ 0) {ρ : ℝ} (hρ1 : ρ ≤ 1) {M : ℝ} {g : ℝ → ℝ}
    (hg : IsAdmissibleNonlinearity M g) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ ρ * driftLogLowerBound a b / (M * ‖K‖ * (‖u₀‖ + 1)))
    {v : Lp ℝ 2 (volume : Measure ℝ)} (hv : v ∈ l2ClosedBall ρ) :
    auxSolutionOp a b hb ε u₀ K hg v ∈ l2ClosedBall ρ := by
  rw [mem_l2ClosedBall_iff]
  refine (norm_auxSolutionOp_le_of_mem_l2ClosedBall a b hb hε0 hρ1 u₀ K hg hv).trans ?_
  have hC : 0 < driftLogLowerBound a b := driftLogLowerBound_pos hb
  have hD : 0 < M * ‖K‖ * (‖u₀‖ + 1) := mul_pos (mul_pos hg.pos_bound (norm_pos_iff.mpr hK))
    (add_pos_of_nonneg_of_pos (norm_nonneg u₀) zero_lt_one)
  rw [show ε * (‖K‖ / driftLogLowerBound a b) * (M * (‖u₀‖ + 1)) =
      (ε * (M * ‖K‖ * (‖u₀‖ + 1))) / driftLogLowerBound a b by ring]
  exact (div_le_iff₀ hC).mpr ((le_div_iff₀ hD).mp hε)

section AuxBallMap
variable (a b : ℝ) (hb : b ≠ 0) (f : Lp ℝ 2 (volume : Measure ℝ))
  {K : Lp ℝ 1 (volume : Measure ℝ)} (hK : K ≠ 0) {ρ : ℝ} (hρ1 : ρ ≤ 1)
  {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g) {ε : ℝ} (hε0 : 0 ≤ ε)
  (hε : ε ≤ ρ * driftLogLowerBound a b / (M * ‖K‖ * (‖driftLogLinearSolution a b hb f‖ + 1)))

/-- Bundled nonlinear auxiliary self-map $t_g : B_\rho \to B_\rho$ on the closed $L^2(\mathbb{R})$
ball $B_\rho$. -/
def auxBallMap : l2ClosedBall ρ → l2ClosedBall ρ :=
  fun v ↦ ⟨auxSolutionOp a b hb ε (driftLogLinearSolution a b hb f) K hg v.1,
    auxSolutionOp_mem_l2ClosedBall a b hb (driftLogLinearSolution a b hb f) hK hρ1 hg hε0 hε v.2⟩

/-- Definitional unfolding of `auxBallMap`. -/
theorem auxBallMap_def (v : l2ClosedBall ρ) : auxBallMap a b hb f hK hρ1 hg hε0 hε v =
    ⟨auxSolutionOp a b hb ε (driftLogLinearSolution a b hb f) K hg v.1,
      auxSolutionOp_mem_l2ClosedBall a b hb (driftLogLinearSolution a b hb f)
        hK hρ1 hg hε0 hε v.2⟩ := by rfl

/-- Coercion of `auxBallMap` back to $L^2(\mathbb{R})$ agrees with `auxSolutionOp`. -/
@[simp, grind =] theorem coe_auxBallMap (v : l2ClosedBall ρ) :
    (auxBallMap a b hb f hK hρ1 hg hε0 hε v : Lp ℝ 2 (volume : Measure ℝ)) =
      auxSolutionOp a b hb ε (driftLogLinearSolution a b hb f) K hg v.1 := by rfl

/-- On $B_\rho$, $v$ is a fixed point of `auxBallMap` iff $v$ satisfies `SolvesPerturbedEq`. -/
theorem isFixedPt_auxBallMap_iff_solvesPerturbedEq (v : l2ClosedBall ρ) :
    Function.IsFixedPt (auxBallMap a b hb f hK hρ1 hg hε0 hε) v ↔
      SolvesPerturbedEq a b ε (driftLogLinearSolution a b hb f) K hg v.1 := by
  rw [Function.IsFixedPt, Subtype.ext_iff, coe_auxBallMap, eq_comm,
    ← solvesAuxiliaryEq_iff_eq_auxSolutionOp hb, solvesAuxiliaryEq_iff, solvesPerturbedEq_iff]
end AuxBallMap

/-! ### 2. Contraction Factor $\sigma$, Fixed-Point Existence, and Small-$\varepsilon$ Limit -/

/-- Contraction constant $\sigma := \varepsilon M \|\mathcal{K}\|_{L^1} / C_{a,b}$. -/
def driftLogContractionFactor (a b ε M : ℝ) (K : Lp ℝ 1 (volume : Measure ℝ)) : ℝ :=
  ε * M * ‖K‖ / driftLogLowerBound a b

/-- Definitional unfolding of `driftLogContractionFactor`. -/
theorem driftLogContractionFactor_def (a b ε M : ℝ) (K : Lp ℝ 1 (volume : Measure ℝ)) :
    driftLogContractionFactor a b ε M K = ε * M * ‖K‖ / driftLogLowerBound a b := by rfl

/-- Nonnegativity $\sigma \ge 0$ for $b \ne 0$, $\varepsilon \ge 0$, and admissible $g$. -/
theorem driftLogContractionFactor_nonneg {a b : ℝ} (hb : b ≠ 0) {ε : ℝ} (hε0 : 0 ≤ ε)
    {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g) (K : Lp ℝ 1 (volume : Measure ℝ)) :
    0 ≤ driftLogContractionFactor a b ε M K :=
  driftLogContractionFactor_def a b ε M K ▸ div_nonneg
    (mul_nonneg (mul_nonneg hε0 hg.nonneg_bound) (norm_nonneg K)) (driftLogLowerBound_pos hb).le

/-- Strict positivity $\sigma > 0$ for $b \ne 0$, $\varepsilon > 0$, $\mathcal{K} \ne 0$, and
admissible $g$. -/
theorem driftLogContractionFactor_pos {a b : ℝ} (hb : b ≠ 0) {ε : ℝ} (hε0 : 0 < ε)
    {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g)
    {K : Lp ℝ 1 (volume : Measure ℝ)} (hK : K ≠ 0) : 0 < driftLogContractionFactor a b ε M K :=
  driftLogContractionFactor_def a b ε M K ▸ div_pos
    (mul_pos (mul_pos hε0 hg.pos_bound) (norm_pos_iff.mpr hK)) (driftLogLowerBound_pos hb)

/-- Strict sub-unity $\sigma < 1$: since $f \ne 0$ gives $\|u_0\|_{L^2} > 0$ and $\rho \le 1$,
$\rho < \|u_0\|_{L^2} + 1$ yields $\sigma < 1$. -/
theorem driftLogContractionFactor_lt_one {a b : ℝ} (hb : b ≠ 0)
    {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : f ≠ 0) {K : Lp ℝ 1 (volume : Measure ℝ)} (hK : K ≠ 0)
    {ρ : ℝ} (hρ1 : ρ ≤ 1) {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g) {ε : ℝ}
    (hε : ε ≤ ρ * driftLogLowerBound a b / (M * ‖K‖ * (‖driftLogLinearSolution a b hb f‖ + 1))) :
    driftLogContractionFactor a b ε M K < 1 := by
  rw [driftLogContractionFactor_def]; set u₀ := driftLogLinearSolution a b hb f
  have hC : 0 < driftLogLowerBound a b := driftLogLowerBound_pos hb
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr (driftLogLinearSolution_ne_zero hb hf)
  have hu₀1_pos : 0 < ‖u₀‖ + 1 := by linarith
  have hD : 0 < M * ‖K‖ * (‖u₀‖ + 1) :=
    mul_pos (mul_pos hg.pos_bound (norm_pos_iff.mpr hK)) hu₀1_pos
  have hmul : (ε * M * ‖K‖) * (‖u₀‖ + 1) < driftLogLowerBound a b * (‖u₀‖ + 1) := calc
    (ε * M * ‖K‖) * (‖u₀‖ + 1) = ε * (M * ‖K‖ * (‖u₀‖ + 1)) := by ring
    _ ≤ ρ * driftLogLowerBound a b := (le_div_iff₀ hD).mp hε
    _ < (‖u₀‖ + 1) * driftLogLowerBound a b := mul_lt_mul_of_pos_right (by linarith) hC
    _ = driftLogLowerBound a b * (‖u₀‖ + 1) := mul_comm _ _
  exact (div_lt_one hC).mpr (lt_of_mul_lt_mul_right hmul hu₀1_pos.le)

/-- Resolvent difference estimate $\|t_g v_1 - t_g v_2\|_{L^2} \le
\varepsilon (\|\mathcal{K}\|_{L^1} / C_{a,b}) \|g(u_0 + v_1) - g(u_0 + v_2)\|_{L^2}$. -/
theorem norm_auxSolutionOp_sub_le_norm_nemytskiiL2_sub (a b : ℝ) (hb : b ≠ 0) {ε : ℝ}
    (hε0 : 0 ≤ ε) (u₀ : Lp ℝ 2 (volume : Measure ℝ)) (K : Lp ℝ 1 (volume : Measure ℝ))
    {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g)
    (v₁ v₂ : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖auxSolutionOp a b hb ε u₀ K hg v₁ - auxSolutionOp a b hb ε u₀ K hg v₂‖ ≤
      ε * (‖K‖ / driftLogLowerBound a b) *
        ‖nemytskiiL2 hg (u₀ + v₁) - nemytskiiL2 hg (u₀ + v₂)‖ := by
  rw [auxSolutionOp_sub_eq a b hb ε K hg hg u₀ v₁ v₂, norm_smul, Real.norm_of_nonneg hε0, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_driftLogInverseCLM_convolutionLp_le hb K _) hε0

/-- Global $L^2(\mathbb{R})$ Lipschitz estimate for `auxSolutionOp`:
$\|t_g v_1 - t_g v_2\|_{L^2(\mathbb{R})} \le \sigma \|v_1 - v_2\|_{L^2(\mathbb{R})}$. -/
theorem norm_auxSolutionOp_sub_le (a b : ℝ) (hb : b ≠ 0) {ε : ℝ} (hε0 : 0 ≤ ε)
    (u₀ : Lp ℝ 2 (volume : Measure ℝ)) (K : Lp ℝ 1 (volume : Measure ℝ))
    {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g)
    (v₁ v₂ : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖auxSolutionOp a b hb ε u₀ K hg v₁ - auxSolutionOp a b hb ε u₀ K hg v₂‖ ≤
      driftLogContractionFactor a b ε M K * ‖v₁ - v₂‖ := by
  rw [driftLogContractionFactor_def]
  refine (norm_auxSolutionOp_sub_le_norm_nemytskiiL2_sub a b hb hε0 u₀ K hg v₁ v₂).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_nemytskiiL2_add_sub_le hg u₀ v₁ v₂)
    (mul_nonneg hε0 (div_nonneg (norm_nonneg K) (driftLogLowerBound_pos hb).le))).trans_eq ?_
  ring

/-- Metric Lipschitz bound on $B_\rho$ with factor `driftLogContractionFactor`. -/
theorem dist_auxBallMap_le (a b : ℝ) (hb : b ≠ 0) (f : Lp ℝ 2 (volume : Measure ℝ))
    {K : Lp ℝ 1 (volume : Measure ℝ)} (hK : K ≠ 0) {ρ : ℝ} (hρ1 : ρ ≤ 1) {M : ℝ} {g : ℝ → ℝ}
    (hg : IsAdmissibleNonlinearity M g) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ ρ * driftLogLowerBound a b / (M * ‖K‖ * (‖driftLogLinearSolution a b hb f‖ + 1)))
    (v₁ v₂ : l2ClosedBall ρ) : dist (auxBallMap a b hb f hK hρ1 hg hε0 hε v₁)
      (auxBallMap a b hb f hK hρ1 hg hε0 hε v₂) ≤
      driftLogContractionFactor a b ε M K * dist v₁ v₂ := by
  rw [Subtype.dist_eq, Subtype.dist_eq, coe_auxBallMap, coe_auxBallMap, dist_eq_norm, dist_eq_norm]
  exact norm_auxSolutionOp_sub_le a b hb hε0 (driftLogLinearSolution a b hb f) K hg v₁.1 v₂.1

/-- Strict contraction of the auxiliary self-map $t_g : B_\rho \to B_\rho$ with factor $\sigma < 1$
when $b \ne 0$, $f \ne 0$, $\mathcal{K} \ne 0$, $\rho \le 1$, $g$ is admissible, and
$0 < \varepsilon \le \frac{\rho C_{a,b}}{M \|\mathcal{K}\|_{L^1} (\|u_0\|_{L^2} + 1)}$. -/
theorem contractingWith_auxBallMap (a b : ℝ) (hb : b ≠ 0)
    {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : f ≠ 0) {K : Lp ℝ 1 (volume : Measure ℝ)} (hK : K ≠ 0)
    {ρ : ℝ} (hρ1 : ρ ≤ 1) {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g) {ε : ℝ}
    (hε0 : 0 < ε)
    (hε : ε ≤ ρ * driftLogLowerBound a b / (M * ‖K‖ * (‖driftLogLinearSolution a b hb f‖ + 1))) :
    ContractingWith
      ⟨driftLogContractionFactor a b ε M K, driftLogContractionFactor_nonneg hb hε0.le hg K⟩
      (auxBallMap a b hb f hK hρ1 hg hε0.le hε) :=
  ⟨Subtype.mk_lt_mk.mpr (driftLogContractionFactor_lt_one hb hf hK hρ1 hg hε),
    LipschitzWith.of_dist_le_mul (dist_auxBallMap_le a b hb f hK hρ1 hg hε0.le hε)⟩

section FixedPointSolutions
variable (a b : ℝ) (hb : b ≠ 0) {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : f ≠ 0)
  {K : Lp ℝ 1 (volume : Measure ℝ)} (hK : K ≠ 0) {ρ : ℝ} (hρ1 : ρ ≤ 1)
  {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g) {ε : ℝ} (hε0 : 0 < ε)
  (hε : ε ≤ ρ * driftLogLowerBound a b / (M * ‖K‖ * (‖driftLogLinearSolution a b hb f‖ + 1)))

/-- Canonical unique fixed point $u_p \in B_\rho$ of the strict contraction `auxBallMap`. -/
def perturbedSolution : l2ClosedBall ρ :=
  have : Nonempty ↥(l2ClosedBall ρ) := nonempty_l2ClosedBall
    (pos_radius_of_eps_bound hb (driftLogLinearSolution a b hb f) hK hg hε0 hε).le
  (contractingWith_auxBallMap a b hb hf hK hρ1 hg hε0 hε).fixedPoint
    (auxBallMap a b hb f hK hρ1 hg hε0.le hε)

/-- Definitional unfolding of `perturbedSolution`. -/
theorem perturbedSolution_def :
    perturbedSolution a b hb hf hK hρ1 hg hε0 hε =
      (have : Nonempty ↥(l2ClosedBall ρ) := nonempty_l2ClosedBall
        (pos_radius_of_eps_bound hb (driftLogLinearSolution a b hb f) hK hg hε0 hε).le
      (contractingWith_auxBallMap a b hb hf hK hρ1 hg hε0 hε).fixedPoint
        (auxBallMap a b hb f hK hρ1 hg hε0.le hε)) := by rfl

/-- `perturbedSolution` is a fixed point of `auxBallMap`. -/
theorem isFixedPt_perturbedSolution :
    Function.IsFixedPt (auxBallMap a b hb f hK hρ1 hg hε0.le hε)
      (perturbedSolution a b hb hf hK hρ1 hg hε0 hε) := by
  have : Nonempty ↥(l2ClosedBall ρ) := nonempty_l2ClosedBall
    (pos_radius_of_eps_bound hb (driftLogLinearSolution a b hb f) hK hg hε0 hε).le
  rw [perturbedSolution_def]
  exact (contractingWith_auxBallMap a b hb hf hK hρ1 hg hε0 hε).fixedPoint_isFixedPt

/-- `perturbedSolution` satisfies `SolvesPerturbedEq`. -/
theorem solvesPerturbedEq_perturbedSolution :
    SolvesPerturbedEq a b ε (driftLogLinearSolution a b hb f) K hg
      (perturbedSolution a b hb hf hK hρ1 hg hε0 hε : Lp ℝ 2 (volume : Measure ℝ)) :=
  (isFixedPt_auxBallMap_iff_solvesPerturbedEq a b hb f hK hρ1 hg hε0.le hε _).mp
    (isFixedPt_perturbedSolution a b hb hf hK hρ1 hg hε0 hε)

/-- Strict contraction of $t_g : B_\rho \to B_\rho$, unique fixed point $u_p \in B_\rho$, and
unique solvability of the perturbed nonlinear equation in $B_\rho$. -/
theorem contractingWith_and_existsUnique_perturbedSolution :
    ContractingWith
        ⟨driftLogContractionFactor a b ε M K, driftLogContractionFactor_nonneg hb hε0.le hg K⟩
        (auxBallMap a b hb f hK hρ1 hg hε0.le hε) ∧
      (∃! uₚ : l2ClosedBall ρ,
        Function.IsFixedPt (auxBallMap a b hb f hK hρ1 hg hε0.le hε) uₚ) ∧
      (∀ w ∈ l2ClosedBall ρ,
        SolvesPerturbedEq a b ε (driftLogLinearSolution a b hb f) K hg w ↔
          w = (perturbedSolution a b hb hf hK hρ1 hg hε0 hε : Lp ℝ 2 (volume : Measure ℝ))) := by
  have hcontr := contractingWith_auxBallMap a b hb hf hK hρ1 hg hε0 hε
  have hfp := isFixedPt_perturbedSolution a b hb hf hK hρ1 hg hε0 hε
  refine ⟨hcontr, ⟨perturbedSolution a b hb hf hK hρ1 hg hε0 hε, hfp,
    fun v hv ↦ hcontr.fixedPoint_unique' hv hfp⟩, fun w hw ↦ ⟨fun hsol ↦ ?_, ?_⟩⟩
  · have hv :=
      (isFixedPt_auxBallMap_iff_solvesPerturbedEq a b hb f hK hρ1 hg hε0.le hε ⟨w, hw⟩).mpr hsol
    exact congrArg Subtype.val (hcontr.fixedPoint_unique' hv hfp)
  · rintro rfl; exact solvesPerturbedEq_perturbedSolution a b hb hf hK hρ1 hg hε0 hε

/-- Quantitative $L^2(\mathbb{R})$ norm bound on `perturbedSolution`:
$\|u_p\|_{L^2} \le \varepsilon (\|\mathcal{K}\|_{L^1} / C_{a,b}) M (\|u_0\|_{L^2} + 1)$. -/
theorem norm_perturbedSolution_le :
    ‖(perturbedSolution a b hb hf hK hρ1 hg hε0 hε : Lp ℝ 2 (volume : Measure ℝ))‖ ≤
      ε * (‖K‖ / driftLogLowerBound a b) * (M * (‖driftLogLinearSolution a b hb f‖ + 1)) := by
  set uₚ := perturbedSolution a b hb hf hK hρ1 hg hε0 hε
  have heq : (uₚ : Lp ℝ 2 (volume : Measure ℝ)) =
      auxSolutionOp a b hb ε (driftLogLinearSolution a b hb f) K hg uₚ.1 := by
    simpa only [coe_auxBallMap] using
      (congrArg Subtype.val (isFixedPt_perturbedSolution a b hb hf hK hρ1 hg hε0 hε)).symm
  rw [heq]; exact norm_auxSolutionOp_le_of_mem_l2ClosedBall a b hb hε0.le hρ1
    (driftLogLinearSolution a b hb f) K hg uₚ.2

/-- Cumulative solution $u := u_0 + u_p \in L^2(\mathbb{R})$. -/
def cumulativeSolution : Lp ℝ 2 (volume : Measure ℝ) :=
  driftLogLinearSolution a b hb f + (perturbedSolution a b hb hf hK hρ1 hg hε0 hε).1

/-- Definitional unfolding of `cumulativeSolution`. -/
theorem cumulativeSolution_def : cumulativeSolution a b hb hf hK hρ1 hg hε0 hε =
    driftLogLinearSolution a b hb f + (perturbedSolution a b hb hf hK hρ1 hg hε0 hε).1 := by rfl

/-- `cumulativeSolution` satisfies `SolvesMainIntegroDiffEq`. -/
theorem solvesMainIntegroDiffEq_cumulativeSolution :
    SolvesMainIntegroDiffEq a b ε f K hg (cumulativeSolution a b hb hf hK hρ1 hg hε0 hε) :=
  cumulativeSolution_def a b hb hf hK hρ1 hg hε0 hε ▸
    (solvesPerturbedEq_iff_solvesMainIntegroDiffEq hb ε f K hg _).mp
      (solvesPerturbedEq_perturbedSolution a b hb hf hK hρ1 hg hε0 hε)

/-- The cumulative solution $u = u_0 + u_p$ is nonzero in $L^2(\mathbb{R})$. -/
theorem cumulativeSolution_ne_zero : cumulativeSolution a b hb hf hK hρ1 hg hε0 hε ≠ 0 :=
  ne_zero_of_solvesMainIntegroDiffEq hf
    (solvesMainIntegroDiffEq_cumulativeSolution a b hb hf hK hρ1 hg hε0 hε)
end FixedPointSolutions

/-- Small-parameter vanishing: for any family $u_p(\varepsilon) \in B_\rho$ ($\rho \le 1$)
satisfying `SolvesPerturbedEq` eventually as $\varepsilon \to 0^+$,
$\|u_p(\varepsilon)\|_{L^2(\mathbb{R})} \to 0$. -/
theorem tendsto_norm_solvesPerturbedEq_zero (a b : ℝ) (hb : b ≠ 0) {ρ : ℝ} (hρ1 : ρ ≤ 1)
    (u₀ : Lp ℝ 2 (volume : Measure ℝ)) (K : Lp ℝ 1 (volume : Measure ℝ))
    {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g)
    {uₚ : ℝ → Lp ℝ 2 (volume : Measure ℝ)} (huₚ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      uₚ ε ∈ l2ClosedBall ρ ∧ SolvesPerturbedEq a b ε u₀ K hg (uₚ ε)) :
    Tendsto (fun ε ↦ ‖uₚ ε‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  set B : ℝ := (‖K‖ / driftLogLowerBound a b) * (M * (‖u₀‖ + 1))
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hupper : Tendsto (fun ε : ℝ ↦ ε * B) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_mul] using hid.mul_const B
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun ε ↦ norm_nonneg (uₚ ε)) ?_
  filter_upwards [self_mem_nhdsWithin, huₚ] with ε hε_pos ⟨hmem, hsol⟩
  have haux : SolvesAuxiliaryEq a b ε u₀ K hg (uₚ ε) (uₚ ε) := by
    rwa [solvesAuxiliaryEq_iff, ← solvesPerturbedEq_iff]
  rw [(solvesAuxiliaryEq_iff_eq_auxSolutionOp hb ε u₀ K hg (uₚ ε) (uₚ ε)).mp haux, ← mul_assoc]
  exact norm_auxSolutionOp_le_of_mem_l2ClosedBall a b hb (mem_Ioi.mp hε_pos).le hρ1 u₀ K hg hmem

/-- Small-parameter vanishing for `perturbedSolution`: when $0 < \rho \le 1$, the admissible
interval $(0, \varepsilon_{\max}]$ belongs to $\mathcal{N}_{>0}(0)$ and
$\|u_p(\varepsilon)\|_{L^2(\mathbb{R})} \to 0$ as $\varepsilon \to 0^+$. -/
theorem tendsto_norm_perturbedSolution_zero (a b : ℝ) (hb : b ≠ 0)
    {f : Lp ℝ 2 (volume : Measure ℝ)} (hf : f ≠ 0) {K : Lp ℝ 1 (volume : Measure ℝ)} (hK : K ≠ 0)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {M : ℝ} {g : ℝ → ℝ} (hg : IsAdmissibleNonlinearity M g) :
    let εMax := ρ * driftLogLowerBound a b / (M * ‖K‖ * (‖driftLogLinearSolution a b hb f‖ + 1))
    Set.Ioc 0 εMax ∈ 𝓝[>] (0 : ℝ) ∧ Tendsto (fun ε : ℝ ↦ if h : 0 < ε ∧ ε ≤ εMax then
      ‖(perturbedSolution a b hb hf hK hρ1 hg h.1 h.2 : Lp ℝ 2 (volume : Measure ℝ))‖ else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro εMax
  have hεMax_pos : 0 < εMax := div_pos (mul_pos hρ0 (driftLogLowerBound_pos hb))
    (mul_pos (mul_pos hg.pos_bound (norm_pos_iff.mpr hK))
      (add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one))
  have hmem : Set.Ioc 0 εMax ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT hεMax_pos
  let uFam : ℝ → Lp ℝ 2 (volume : Measure ℝ) := fun ε ↦ if h : 0 < ε ∧ ε ≤ εMax then
    (perturbedSolution a b hb hf hK hρ1 hg h.1 h.2 : Lp ℝ 2 (volume : Measure ℝ)) else 0
  refine ⟨hmem, (tendsto_norm_solvesPerturbedEq_zero a b hb hρ1
    (driftLogLinearSolution a b hb f) K hg (uₚ := uFam) ?_).congr' ?_⟩
  · filter_upwards [hmem] with ε hε_ioc
    have hcond : 0 < ε ∧ ε ≤ εMax := hε_ioc
    dsimp only [uFam]; rw [dite_eq_left_of_eq_true (eq_true hcond)]
    exact ⟨(perturbedSolution a b hb hf hK hρ1 hg hcond.1 hcond.2).2,
      solvesPerturbedEq_perturbedSolution a b hb hf hK hρ1 hg hcond.1 hcond.2⟩
  · filter_upwards [hmem] with ε hε_ioc
    have hcond : 0 < ε ∧ ε ≤ εMax := hε_ioc; dsimp only [uFam]
    rw [dite_eq_left_of_eq_true (eq_true hcond), dite_eq_left_of_eq_true (eq_true hcond)]

end Papers.arxiv_2404_09019

end
