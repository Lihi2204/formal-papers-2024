module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Bressan, Massimiliano Martinelli,
   Giancarlo Sangalli, "Overlapping subspaces and singular systems with application to
   Isogeometric Analysis", arXiv:2408.17273, https://arxiv.org/abs/2408.17273v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Papers.arxiv_2408_17273.Defs

import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Krylov Solvability, Quadrature Perturbations, and Preconditioned Spectrum

Formalizes the singular-system Krylov convergence theory, perturbed right-hand side and quadrature
error analysis, and GMRES spectral correspondence of Andrea Bressan, Massimiliano Martinelli, and
Giancarlo Sangalli, *Overlapping subspaces and singular systems with application to Isogeometric
Analysis* (`arXiv:2408.17273v1`, `DD28_arXiv.tex`, Section 3).

## Main declarations

* `Papers.arxiv_2408_17273.exists_mem_krylovSubspace_eq_of_ker_sq_eq_ker`: index-1 Krylov
  solvability ($\ker L^2 = \ker L \implies \forall z \in \mathrm{range}(L),\; \exists x \in
  \mathcal{K}_s(L, z)$ with $L x = z$ and $s \le \dim \mathrm{range}(L)$).
* `Papers.arxiv_2408_17273.ker_extendedPrecondOp_eq_ker_sumOp`,
  `Papers.arxiv_2408_17273.ker_sq_extendedPrecondOp_eq_ker`,
  `Papers.arxiv_2408_17273.bijective_of_bijective_precondOp`,
  `Papers.arxiv_2408_17273.wB_extendedRhs_mem_range_extendedPrecondOp`,
  `Papers.arxiv_2408_17273.prop_krylov_convergence`: kernel identities
  $\ker \underline{T} = \ker S$ and $\ker \underline{T}^2 = \ker \underline{T}$, range membership,
  and exact Krylov convergence in at most $\dim V$ steps.
* `Papers.arxiv_2408_17273.range_extendedOp_eq_range_dualMap_sumOp`,
  `Papers.arxiv_2408_17273.exists_extendedOp_eq_add_iff`,
  `Papers.arxiv_2408_17273.rieszDualEquiv`, `Papers.arxiv_2408_17273.rieszRangePart`,
  `Papers.arxiv_2408_17273.rieszOrthPart`,
  `Papers.arxiv_2408_17273.quadrature_error_stopping_threshold`: range identity
  $\mathrm{range}(\underline{A}) = \mathrm{range}(S^*)$, Riesz orthogonal decomposition
  $\underline{e} = \underline{e}_{\mathscr{R}} + \underline{e}_{\mathscr{K}}$, and sharp stopping
  threshold lower bound.
* `Papers.arxiv_2408_17273.thm_preconditioner_spectrum`,
  `Papers.arxiv_2408_17273.zero_notMem_spectrum_precondOp`,
  `Papers.arxiv_2408_17273.zero_mem_spectrum_extendedPrecondOp_iff`,
  `Papers.arxiv_2408_17273.charpoly_extendedPrecondOp`,
  `Papers.arxiv_2408_17273.gmres_first_iterate_image_ne_witness`: spectral identity
  $\sigma(\underline{T}) \setminus \{0\} = \sigma(T)$, characteristic polynomial factorization, and
  concrete `EuclideanSpace ℝ (Fin 2)` GMRES iterate non-correspondence witness.

## Source correspondence

* `DD28_arXiv.tex` (`arXiv:2408.17273v1`):
  * Section 3, Proposition 1 (`\label{prop:krylov-convergence}`, lines 308–356):
    `ker_extendedPrecondOp_eq_ker_sumOp`,
    `ker_sq_extendedPrecondOp_eq_ker`, `exists_mem_krylovSubspace_eq_of_ker_sq_eq_ker`,
    `bijective_of_bijective_precondOp`, `finrank_range_extendedPrecondOp`,
    `wB_extendedRhs_mem_range_extendedPrecondOp`, `prop_krylov_convergence`.
  * Section 3, perturbed right-hand side and quadrature error decomposition (lines 378–395):
    `range_extendedOp_eq_range_dualMap_sumOp`, `exists_extendedOp_eq_add_iff`, `rieszDualEquiv`,
    `rieszRangePart`, `rieszOrthPart`, `rieszOrthPart_eq_zero_iff`,
    `norm_rieszOrthPart_le_norm_residual`, `quadrature_error_stopping_threshold`.
  * Subsection 3.2, GMRES and Theorem 4 (`\label{thm:preconditioner-spectrum}`, lines 513–567):
    `zero_notMem_spectrum_precondOp`, `zero_mem_spectrum_extendedPrecondOp_iff`,
    `thm_preconditioner_spectrum`, `finrank_ker_sumOp`, `charpoly_extendedPrecondOp`,
    `gmres_first_iterate_image_ne_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_17273

open scoped InnerProductSpace

/-! ### 1. Index-One Krylov Solvability Criterion -/

section IndexOneKrylov
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- Index-1 Krylov solvability criterion (Ipsen–Meyer): if $L \in \mathrm{End}_K(W)$ on
finite-dimensional $W$ satisfies $\ker(L^2) = \ker(L)$, then every $z \in \mathrm{range}(L)$ admits
$s \le \dim_K \mathrm{range}(L)$ and $x \in \mathcal{K}_s(L, z)$ with $L x = z$. -/
theorem exists_mem_krylovSubspace_eq_of_ker_sq_eq_ker {L : Module.End K W}
    (hker : LinearMap.ker (L ^ 2) = LinearMap.ker L) {z : W} (hz : z ∈ LinearMap.range L) :
    ∃ s ≤ Module.finrank K ↥(LinearMap.range L), ∃ x ∈ L.krylovSubspace z s, L x = z := by
  set R : Submodule K W := LinearMap.range L
  let LR : Module.End K ↥R := L.restrict fun y _ ↦ LinearMap.mem_range_self L y
  have hker_LR : LinearMap.ker LR = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu; rcases u.2 with ⟨w, hw⟩
    have hw2 : w ∈ LinearMap.ker (L ^ 2) := by
      rw [LinearMap.mem_ker, sq, mul_apply_eq_comp, hw]
      exact congr_arg Subtype.val (LinearMap.mem_ker.mp hu)
    exact Subtype.ext (hw.symm.trans (LinearMap.mem_ker.mp (hker ▸ hw2)))
  let zR : ↥R := ⟨z, hz⟩
  obtain ⟨xR, hxR_mem, hxR_eq⟩ := Module.End.exists_apply_eq_self_mem_krylovSubspace_finrank
    ((LinearMap.isUnit_iff_ker_eq_bot LR).mpr hker_LR) zR
  refine ⟨Module.finrank K ↥(LR.krylovSubmodule zR), Submodule.finrank_le _, (xR : W), ?_,
    congr_arg Subtype.val hxR_eq⟩
  have hpow : ∀ j : ℕ, ((LR ^ j) zR : W) = (L ^ j) z := fun j ↦ by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp]; exact congr_arg L ih
  have hsub := Submodule.mem_map_of_mem (f := R.subtype) hxR_mem
  rw [Module.End.krylovSubspace_def, Submodule.map_span, ← Set.image_comp] at hsub
  rw [Module.End.krylovSubspace_def]
  refine Submodule.span_mono ?_ hsub; rintro _ ⟨j, hj, rfl⟩; exact ⟨j, hj, (hpow j).symm⟩
end IndexOneKrylov

/-! ### 2. Preconditioned Kernel Identities and Krylov Convergence -/

section ExtendedFiniteDimensional
private lemma finiteDimensional_extendedSpace {ι V : Type*} [Finite ι]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (V_i : ι → Submodule ℝ V) :
    FiniteDimensional ℝ (ExtendedSpace V_i) :=
  let _ : Fintype ι := Fintype.ofFinite ι
  (WithLp.linearEquiv 2 ℝ (∀ i : ι, ↥(V_i i))).symm.finiteDimensional
end ExtendedFiniteDimensional

section KrylovConvergence
variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]

/-- When $T = B A$ is injective, $\ker(\underline{T}) = \ker(S)$. -/
theorem ker_extendedPrecondOp_eq_ker_sumOp {V_i : ι → Submodule ℝ V} {A : V →ₗ[ℝ] Module.Dual ℝ V}
    {wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i}
    (hT : Function.Injective (precondOp V_i A wB)) :
    LinearMap.ker (extendedPrecondOp V_i A wB) = LinearMap.ker (sumOp V_i) := by
  refine le_antisymm ?_ ?_
  · calc
      LinearMap.ker (extendedPrecondOp V_i A wB)
        ≤ LinearMap.ker (sumOp V_i ∘ₗ extendedPrecondOp V_i A wB) :=
          LinearMap.ker_le_ker_comp (extendedPrecondOp V_i A wB) (sumOp V_i)
      _ = LinearMap.ker (precondOp V_i A wB ∘ₗ sumOp V_i) := by rw [precondOp_comp_sumOp]
      _ = LinearMap.ker (sumOp V_i) := by
          rw [LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr hT, Submodule.comap_bot]
  · rw [extendedPrecondOp_def, extendedOp_def, ← LinearMap.comp_assoc]
    exact LinearMap.ker_le_ker_comp (sumOp V_i) (wB ∘ₗ (sumOp V_i).dualMap ∘ₗ A)

/-- When $T = B A$ is injective, $\ker(\underline{T}^2) = \ker(\underline{T})$. -/
theorem ker_sq_extendedPrecondOp_eq_ker {V_i : ι → Submodule ℝ V} {A : V →ₗ[ℝ] Module.Dual ℝ V}
    {wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i}
    (hT : Function.Injective (precondOp V_i A wB)) :
    LinearMap.ker (extendedPrecondOp V_i A wB ^ 2) =
      LinearMap.ker (extendedPrecondOp V_i A wB) := by
  calc
    LinearMap.ker (extendedPrecondOp V_i A wB ^ 2)
      = (LinearMap.ker (extendedPrecondOp V_i A wB)).comap (extendedPrecondOp V_i A wB) := by
        rw [sq, Module.End.mul_eq_comp, LinearMap.ker_comp]
    _ = (LinearMap.ker (sumOp V_i)).comap (extendedPrecondOp V_i A wB) := by
        rw [ker_extendedPrecondOp_eq_ker_sumOp hT]
    _ = LinearMap.ker (sumOp V_i ∘ₗ extendedPrecondOp V_i A wB) :=
        (LinearMap.ker_comp (extendedPrecondOp V_i A wB) (sumOp V_i)).symm
    _ = LinearMap.ker (precondOp V_i A wB ∘ₗ sumOp V_i) := by rw [precondOp_comp_sumOp]
    _ = LinearMap.ker (sumOp V_i) := by
        rw [LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr hT, Submodule.comap_bot]
    _ = LinearMap.ker (extendedPrecondOp V_i A wB) := (ker_extendedPrecondOp_eq_ker_sumOp hT).symm

/-- Surjectivity of $T = B A$ forces $S$ to be surjective, i.e. $V = \sum_{i \in \iota} V_i$. -/
theorem iSup_eq_top_of_surjective_precondOp {V_i : ι → Submodule ℝ V} {A : V →ₗ[ℝ] Module.Dual ℝ V}
    {wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i}
    (hT : Function.Surjective (precondOp V_i A wB)) : (⨆ i : ι, V_i i) = ⊤ := by
  refine (surjective_sumOp_iff V_i).mp fun v ↦ ?_
  obtain ⟨u, hu⟩ := hT v
  exact ⟨wB ((sumOp V_i).dualMap (A u)), by simpa [precondOp_def, inducedPrecond_def] using hu⟩

/-- On finite-dimensional $V$, bijectivity of $T = B A$ implies bijectivity of $A$ and $B$. -/
theorem bijective_of_bijective_precondOp [FiniteDimensional ℝ V] {V_i : ι → Submodule ℝ V}
    {A : V →ₗ[ℝ] Module.Dual ℝ V} {wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i}
    (hT : Function.Bijective (precondOp V_i A wB)) :
    Function.Bijective A ∧ Function.Bijective (inducedPrecond V_i wB) := by
  have hcomp : ⇑(precondOp V_i A wB) = ⇑(inducedPrecond V_i wB) ∘ ⇑A := by rw [precondOp_def]; rfl
  have hA_inj : Function.Injective A := Function.Injective.of_comp (hcomp ▸ hT.1)
  have hB_surj : Function.Surjective (inducedPrecond V_i wB) :=
    Function.Surjective.of_comp (hcomp ▸ hT.2)
  have hfin := (Module.finBasis ℝ V).toDualEquiv.finrank_eq
  exact ⟨⟨hA_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hA_inj⟩,
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin.symm).mpr hB_surj, hB_surj⟩⟩

/-- When $V = \sum_{i \in \iota} V_i$ is finite-dimensional and $T = B A$ is injective,
$\dim_{\mathbb{R}} \mathrm{range}(\underline{T}) = \dim_{\mathbb{R}} V$. -/
theorem finrank_range_extendedPrecondOp [FiniteDimensional ℝ V]
    {V_i : ι → Submodule ℝ V} (hV : (⨆ i : ι, V_i i) = ⊤) {A : V →ₗ[ℝ] Module.Dual ℝ V}
    {wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i}
    (hT : Function.Injective (precondOp V_i A wB)) :
    Module.finrank ℝ ↥(LinearMap.range (extendedPrecondOp V_i A wB)) = Module.finrank ℝ V := by
  have _ : FiniteDimensional ℝ (ExtendedSpace V_i) := finiteDimensional_extendedSpace V_i
  have h1 := LinearMap.finrank_range_add_finrank_ker (extendedPrecondOp V_i A wB)
  have h2 := LinearMap.finrank_range_add_finrank_ker (sumOp V_i)
  rw [ker_extendedPrecondOp_eq_ker_sumOp hT] at h1; rw [range_sumOp, hV, finrank_top] at h2
  exact Nat.add_right_cancel (h1.trans h2.symm)

/-- When $V = \sum_{i \in \iota} V_i$ is finite-dimensional and $T = B A$ is bijective, every
$\underline{B}\underline{f}$ lies in $\mathrm{range}(\underline{T})$. -/
theorem wB_extendedRhs_mem_range_extendedPrecondOp [FiniteDimensional ℝ V]
    {V_i : ι → Submodule ℝ V} (hV : (⨆ i : ι, V_i i) = ⊤) {A : V →ₗ[ℝ] Module.Dual ℝ V}
    {wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i}
    (hT : Function.Bijective (precondOp V_i A wB)) (f : Module.Dual ℝ V) :
    wB (extendedRhs V_i f) ∈ LinearMap.range (extendedPrecondOp V_i A wB) := by
  obtain ⟨u, hu⟩ := (bijective_of_bijective_precondOp hT).1.2 f
  obtain ⟨wu, hwu⟩ := (surjective_sumOp_iff V_i).mpr hV u
  exact ⟨wu, by rw [extendedPrecondOp_def, LinearMap.comp_apply,
    (extendedOp_eq_extendedRhs_iff hV A f wu).mpr (hwu.symm ▸ hu)]⟩

/-- Exact Krylov convergence for the preconditioned extended singular system: when
$V = \sum_{i \in \iota} V_i$ is finite-dimensional and $T = B A$ is an isomorphism, every
$f \in V^*$ admits $s \le \dim_{\mathbb{R}} V$ and
$\underline{u} \in \mathcal{K}_s(\underline{T}, \underline{B}\underline{f})$ solving
$\underline{T}\underline{u} = \underline{B}\underline{f}$ and $A (S \underline{u}) = f$. -/
theorem prop_krylov_convergence [FiniteDimensional ℝ V]
    {V_i : ι → Submodule ℝ V} (hV : (⨆ i : ι, V_i i) = ⊤) {A : V →ₗ[ℝ] Module.Dual ℝ V}
    {wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i}
    (hT : Function.Bijective (precondOp V_i A wB)) (f : Module.Dual ℝ V) :
    ∃ s ≤ Module.finrank ℝ V,
      ∃ wu ∈ (extendedPrecondOp V_i A wB).krylovSubspace (wB (extendedRhs V_i f)) s,
        extendedPrecondOp V_i A wB wu = wB (extendedRhs V_i f) ∧ A (sumOp V_i wu) = f := by
  have _ : FiniteDimensional ℝ (ExtendedSpace V_i) := finiteDimensional_extendedSpace V_i
  obtain ⟨s, hs, wu, hwu_mem, hwu_eq⟩ :=
    exists_mem_krylovSubspace_eq_of_ker_sq_eq_ker (ker_sq_extendedPrecondOp_eq_ker hT.1)
      (wB_extendedRhs_mem_range_extendedPrecondOp hV hT f)
  rw [finrank_range_extendedPrecondOp hV hT.1] at hs
  refine ⟨s, hs, wu, hwu_mem, hwu_eq, (bijective_of_bijective_precondOp hT).2.1 ?_⟩
  have hsum := congr_arg (sumOp V_i) hwu_eq
  rwa [sumOp_extendedPrecondOp_apply, precondOp_def, LinearMap.comp_apply,
    ← inducedPrecond_apply] at hsum

/-! ### 3. Perturbed Right-Hand Side and Quadrature Error Decomposition -/

/-- When $V = \sum_{i \in \iota} V_i$ and $A : V \to V^*$ is bijective,
$\mathrm{range}(\underline{A}) = \mathrm{range}(S^*)$. -/
theorem range_extendedOp_eq_range_dualMap_sumOp {V_i : ι → Submodule ℝ V}
    (hV : (⨆ i : ι, V_i i) = ⊤) {A : V →ₗ[ℝ] Module.Dual ℝ V} (hA : Function.Bijective A) :
    LinearMap.range (extendedOp V_i A) = LinearMap.range (sumOp V_i).dualMap := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨wu, rfl⟩; rw [extendedOp_def, LinearMap.comp_apply, LinearMap.comp_apply]
    exact LinearMap.mem_range_self (sumOp V_i).dualMap (A (sumOp V_i wu))
  · rintro _ ⟨g, rfl⟩; obtain ⟨u, rfl⟩ := hA.2 g
    obtain ⟨wu, rfl⟩ := (surjective_sumOp_iff V_i).mpr hV u; exact ⟨wu, rfl⟩

/-- When $V = \sum_{i \in \iota} V_i$ and $A : V \to V^*$ is bijective, the perturbed extended
system $\underline{A}\underline{u} = \underline{f} + \underline{e}$ is solvable if and only if
$\underline{e} \in \mathrm{range}(S^*)$. -/
theorem exists_extendedOp_eq_add_iff {V_i : ι → Submodule ℝ V} (hV : (⨆ i : ι, V_i i) = ⊤)
    {A : V →ₗ[ℝ] Module.Dual ℝ V} (hA : Function.Bijective A)
    (f : Module.Dual ℝ V) (we : Module.Dual ℝ (ExtendedSpace V_i)) :
    (∃ wu : ExtendedSpace V_i, extendedOp V_i A wu = extendedRhs V_i f + we) ↔
      we ∈ LinearMap.range (sumOp V_i).dualMap := by
  have hf_mem : extendedRhs V_i f ∈ LinearMap.range (sumOp V_i).dualMap := by
    rw [extendedRhs_def]; exact LinearMap.mem_range_self (sumOp V_i).dualMap f
  calc
    (∃ wu : ExtendedSpace V_i, extendedOp V_i A wu = extendedRhs V_i f + we)
      ↔ extendedRhs V_i f + we ∈ LinearMap.range (extendedOp V_i A) := by
        simp [LinearMap.mem_range, eq_comm]
    _ ↔ extendedRhs V_i f + we ∈ LinearMap.range (sumOp V_i).dualMap := by
        rw [range_extendedOp_eq_range_dualMap_sumOp hV hA]
    _ ↔ we ∈ LinearMap.range (sumOp V_i).dualMap :=
        ⟨fun h ↦ by simpa using (LinearMap.range (sumOp V_i).dualMap).sub_mem h hf_mem,
          fun h ↦ (LinearMap.range (sumOp V_i).dualMap).add_mem hf_mem h⟩
end KrylovConvergence

section QuadratureErrorRiesz
variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- Riesz linear isomorphism $\underline{V}^* \simeq \underline{V}$ identifying
`Module.Dual ℝ (ExtendedSpace V_i)` with `ExtendedSpace V_i` via the $\ell^2$-product inner
product. -/
noncomputable def rieszDualEquiv (V_i : ι → Submodule ℝ V) :
    Module.Dual ℝ (ExtendedSpace V_i) ≃ₗ[ℝ] ExtendedSpace V_i :=
  have _ : FiniteDimensional ℝ (ExtendedSpace V_i) :=
    (WithLp.linearEquiv 2 ℝ (∀ i : ι, ↥(V_i i))).symm.finiteDimensional
  have _ : CompleteSpace (ExtendedSpace V_i) := FiniteDimensional.completeSpace ℝ (ExtendedSpace
    V_i)
  LinearMap.toContinuousLinearMap.trans
    (InnerProductSpace.toDual ℝ (ExtendedSpace V_i)).symm.toLinearEquiv

@[simp, grind =]
theorem inner_rieszDualEquiv_apply (V_i : ι → Submodule ℝ V)
    (wg : Module.Dual ℝ (ExtendedSpace V_i)) (wv : ExtendedSpace V_i) :
    ⟪rieszDualEquiv V_i wg, wv⟫_ℝ = wg wv := by simp [rieszDualEquiv]

@[simp, grind =]
theorem rieszDualEquiv_symm_apply (V_i : ι → Submodule ℝ V) (wu wv : ExtendedSpace V_i) :
    (rieszDualEquiv V_i).symm wu wv = ⟪wu, wv⟫_ℝ := by
  simpa using (inner_rieszDualEquiv_apply V_i ((rieszDualEquiv V_i).symm wu) wv).symm

/-- Orthogonal projection $\underline{e} \mapsto \underline{e}_{\mathscr{R}}$ onto
$\mathrm{range}(S^*)$ with respect to the Riesz inner product on $\underline{V}^*$. -/
noncomputable def rieszRangePart (V_i : ι → Submodule ℝ V) :
    Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] Module.Dual ℝ (ExtendedSpace V_i) :=
  let U := (LinearMap.range (sumOp V_i).dualMap).map (rieszDualEquiv V_i).toLinearMap
  have _ : FiniteDimensional ℝ (ExtendedSpace V_i) :=
    (WithLp.linearEquiv 2 ℝ (∀ i : ι, ↥(V_i i))).symm.finiteDimensional
  have _ : CompleteSpace ↥U := FiniteDimensional.completeSpace ℝ ↥U
  (rieszDualEquiv V_i).symm.toLinearMap ∘ₗ
    U.starProjection.toLinearMap ∘ₗ (rieszDualEquiv V_i).toLinearMap

/-- Orthogonal complement projection $\underline{e} \mapsto \underline{e}_{\mathscr{K}} =
\underline{e} - \underline{e}_{\mathscr{R}}$ onto the Riesz orthogonal complement of
$\mathrm{range}(S^*)$. -/
noncomputable def rieszOrthPart (V_i : ι → Submodule ℝ V) :
    Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] Module.Dual ℝ (ExtendedSpace V_i) :=
  LinearMap.id - rieszRangePart V_i

@[simp, grind =]
theorem rieszRangePart_add_rieszOrthPart (V_i : ι → Submodule ℝ V)
    (we : Module.Dual ℝ (ExtendedSpace V_i)) :
    rieszRangePart V_i we + rieszOrthPart V_i we = we := by simp [rieszOrthPart]

theorem rieszRangePart_mem_range_dualMap_sumOp (V_i : ι → Submodule ℝ V)
    (we : Module.Dual ℝ (ExtendedSpace V_i)) :
    rieszRangePart V_i we ∈ LinearMap.range (sumOp V_i).dualMap := by
  set U := (LinearMap.range (sumOp V_i).dualMap).map (rieszDualEquiv V_i).toLinearMap
  have _ : FiniteDimensional ℝ (ExtendedSpace V_i) := finiteDimensional_extendedSpace V_i
  have _ : CompleteSpace ↥U := FiniteDimensional.completeSpace ℝ ↥U
  rcases Submodule.starProjection_apply_mem U (rieszDualEquiv V_i we) with ⟨wg, hwg_mem, hwg_eq⟩
  have heq : rieszRangePart V_i we = wg := by simp [rieszRangePart, U, ← hwg_eq]
  exact heq ▸ hwg_mem

theorem inner_rieszOrthPart_eq_zero (V_i : ι → Submodule ℝ V)
    (we : Module.Dual ℝ (ExtendedSpace V_i))
    {wg : Module.Dual ℝ (ExtendedSpace V_i)} (hwg : wg ∈ LinearMap.range (sumOp V_i).dualMap) :
    ⟪rieszDualEquiv V_i (rieszOrthPart V_i we), rieszDualEquiv V_i wg⟫_ℝ = 0 := by
  set U := (LinearMap.range (sumOp V_i).dualMap).map (rieszDualEquiv V_i).toLinearMap
  have _ : FiniteDimensional ℝ (ExtendedSpace V_i) := finiteDimensional_extendedSpace V_i
  have _ : CompleteSpace ↥U := FiniteDimensional.completeSpace ℝ ↥U
  have horth : rieszDualEquiv V_i (rieszOrthPart V_i we) =
      rieszDualEquiv V_i we - U.starProjection (rieszDualEquiv V_i we) := by
    simp [rieszOrthPart, rieszRangePart, U]
  rw [horth]; exact Submodule.starProjection_inner_eq_zero _ _ ⟨wg, hwg, rfl⟩

/-- The orthogonal component $\underline{e}_{\mathscr{K}}$ vanishes iff
$\underline{e} \in \mathrm{range}(S^*)$. -/
theorem rieszOrthPart_eq_zero_iff (V_i : ι → Submodule ℝ V)
    (we : Module.Dual ℝ (ExtendedSpace V_i)) :
    rieszOrthPart V_i we = 0 ↔ we ∈ LinearMap.range (sumOp V_i).dualMap :=
  ⟨fun h0 ↦ by
    rw [← rieszRangePart_add_rieszOrthPart V_i we, h0, add_zero]
    exact rieszRangePart_mem_range_dualMap_sumOp V_i we,
   fun hmem ↦ (rieszDualEquiv V_i).map_eq_zero_iff.mp <| inner_self_eq_zero.mp <|
    inner_rieszOrthPart_eq_zero V_i we
      (Submodule.sub_mem _ hmem (rieszRangePart_mem_range_dualMap_sumOp V_i we))⟩

/-- Residual norm lower bound under right-hand side perturbation: for every
$\underline{u} \in \underline{V}$, $\|\underline{e}_{\mathscr{K}}\|_{\underline{V}^*} \le
\|\underline{A}\underline{u} - (\underline{f} + \underline{e})\|_{\underline{V}^*}$. -/
theorem norm_rieszOrthPart_le_norm_residual (V_i : ι → Submodule ℝ V)
    (A : V →ₗ[ℝ] Module.Dual ℝ V) (f : Module.Dual ℝ V)
    (we : Module.Dual ℝ (ExtendedSpace V_i)) (wu : ExtendedSpace V_i) :
    ‖rieszDualEquiv V_i (rieszOrthPart V_i we)‖ ≤
      ‖rieszDualEquiv V_i (extendedOp V_i A wu - (extendedRhs V_i f + we))‖ := by
  set wg := extendedOp V_i A wu - extendedRhs V_i f - rieszRangePart V_i we
  have hwg_mem : wg ∈ LinearMap.range (sumOp V_i).dualMap := by
    refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_)
      (rieszRangePart_mem_range_dualMap_sumOp V_i we)
    · rw [extendedOp_def, LinearMap.comp_apply, LinearMap.comp_apply]
      exact LinearMap.mem_range_self (sumOp V_i).dualMap (A (sumOp V_i wu))
    · rw [extendedRhs_def]; exact LinearMap.mem_range_self (sumOp V_i).dualMap f
  have hsplit : extendedOp V_i A wu - (extendedRhs V_i f + we) = wg - rieszOrthPart V_i we := by
    calc
      extendedOp V_i A wu - (extendedRhs V_i f + we)
        = extendedOp V_i A wu - extendedRhs V_i f -
            (rieszRangePart V_i we + rieszOrthPart V_i we) := by
          rw [rieszRangePart_add_rieszOrthPart V_i we, sub_add_eq_sub_sub]
      _ = wg - rieszOrthPart V_i we := by rw [sub_add_eq_sub_sub]
  have horth : ⟪rieszDualEquiv V_i wg, -rieszDualEquiv V_i (rieszOrthPart V_i we)⟫_ℝ = 0 := by
    rw [inner_neg_right, real_inner_comm, inner_rieszOrthPart_eq_zero V_i we hwg_mem, neg_zero]
  have hpyth : ‖rieszDualEquiv V_i (wg - rieszOrthPart V_i we)‖ ^ 2 =
      ‖rieszDualEquiv V_i wg‖ ^ 2 + ‖rieszDualEquiv V_i (rieszOrthPart V_i we)‖ ^ 2 := by
    rw [map_sub, sub_eq_add_neg, norm_add_sq_real, horth, norm_neg]; ring
  have hsq : ‖rieszDualEquiv V_i (rieszOrthPart V_i we)‖ ^ 2 ≤
      ‖rieszDualEquiv V_i (extendedOp V_i A wu - (extendedRhs V_i f + we))‖ ^ 2 := by
    rw [hsplit, hpyth]; linarith [sq_nonneg ‖rieszDualEquiv V_i wg‖]
  nlinarith [norm_nonneg (rieszDualEquiv V_i (rieszOrthPart V_i we)),
    norm_nonneg (rieszDualEquiv V_i (extendedOp V_i A wu - (extendedRhs V_i f + we)))]

/-- Orthogonal quadrature-error decomposition $\underline{e} = \underline{e}_{\mathscr{R}} +
\underline{e}_{\mathscr{K}}$ and sharp stopping-threshold lower bound: when
$V = \sum_{i \in \iota} V_i$ and $A : V \to V^*$ is bijective,
$\|\underline{e}_{\mathscr{K}}\|_{\underline{V}^*} \le
\|\underline{A}\underline{u} - (\underline{f} + \underline{e})\|_{\underline{V}^*}$ for all
$\underline{u} \in \underline{V}$, with equality attained on $\underline{V}$. -/
theorem quadrature_error_stopping_threshold {V_i : ι → Submodule ℝ V}
    (hV : (⨆ i : ι, V_i i) = ⊤) {A : V →ₗ[ℝ] Module.Dual ℝ V} (hA : Function.Bijective A)
    (f : Module.Dual ℝ V) (we : Module.Dual ℝ (ExtendedSpace V_i)) :
    we = rieszRangePart V_i we + rieszOrthPart V_i we ∧
      rieszRangePart V_i we ∈ LinearMap.range (sumOp V_i).dualMap ∧
      (∀ wg ∈ LinearMap.range (sumOp V_i).dualMap,
        ⟪rieszDualEquiv V_i (rieszOrthPart V_i we), rieszDualEquiv V_i wg⟫_ℝ = 0) ∧
      (∀ wu : ExtendedSpace V_i,
        ‖rieszDualEquiv V_i (rieszOrthPart V_i we)‖ ≤
          ‖rieszDualEquiv V_i (extendedOp V_i A wu - (extendedRhs V_i f + we))‖) ∧
      ∃ wu : ExtendedSpace V_i,
        ‖rieszDualEquiv V_i (extendedOp V_i A wu - (extendedRhs V_i f + we))‖ =
          ‖rieszDualEquiv V_i (rieszOrthPart V_i we)‖ := by
  refine ⟨(rieszRangePart_add_rieszOrthPart V_i we).symm,
    rieszRangePart_mem_range_dualMap_sumOp V_i we,
    fun _ hwg ↦ inner_rieszOrthPart_eq_zero V_i we hwg,
    norm_rieszOrthPart_le_norm_residual V_i A f we, ?_⟩
  obtain ⟨wu, hwu⟩ := (exists_extendedOp_eq_add_iff hV hA f (rieszRangePart V_i we)).mpr
    (rieszRangePart_mem_range_dualMap_sumOp V_i we)
  refine ⟨wu, ?_⟩
  have hres : extendedOp V_i A wu - (extendedRhs V_i f + we) = -rieszOrthPart V_i we := by
    calc
      extendedOp V_i A wu - (extendedRhs V_i f + we)
        = (extendedRhs V_i f + rieszRangePart V_i we) -
            (extendedRhs V_i f + (rieszRangePart V_i we + rieszOrthPart V_i we)) := by
          rw [hwu, rieszRangePart_add_rieszOrthPart V_i we]
      _ = -rieszOrthPart V_i we := by abel
  rw [hres, map_neg, norm_neg]
end QuadratureErrorRiesz

/-! ### 4. Preconditioned Spectrum, Characteristic Polynomial, and GMRES Iterate Witness -/

section SpectrumBridge
variable {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

private lemma mem_spectrum_iff_exists_ne_zero_smul {L : Module.End K W} {μ : K} :
    μ ∈ spectrum K L ↔ ∃ v : W, v ≠ 0 ∧ L v = μ • v := by
  rw [← Module.End.hasUnifEigenvalue_iff_mem_spectrum, Module.End.HasUnifEigenvalue,
    Submodule.ne_bot_iff]
  exact ⟨fun ⟨v, hv, hv0⟩ ↦ ⟨v, hv0, Module.End.mem_genEigenspace_one.mp hv⟩,
    fun ⟨v, hv0, hv⟩ ↦ ⟨v, Module.End.mem_genEigenspace_one.mpr hv, hv0⟩⟩
end SpectrumBridge

section PreconditionerSpectrum
variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- When $T = B A$ is bijective on finite-dimensional $V$, $0 \notin \sigma(T)$. -/
theorem zero_notMem_spectrum_precondOp {V_i : ι → Submodule ℝ V} {A : V →ₗ[ℝ] Module.Dual ℝ V}
    {wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i}
    (hT : Function.Bijective (precondOp V_i A wB)) :
    (0 : ℝ) ∉ spectrum ℝ (precondOp V_i A wB) := by
  rw [mem_spectrum_iff_exists_ne_zero_smul]; rintro ⟨v, hv0, hv⟩; rw [zero_smul] at hv
  exact hv0 (hT.1 (hv.trans (map_zero (precondOp V_i A wB)).symm))

/-- When $T = B A$ is injective on finite-dimensional $V$, $0 \in \sigma(\underline{T})$ holds if
and only if $\ker S \ne \bot$. -/
theorem zero_mem_spectrum_extendedPrecondOp_iff {V_i : ι → Submodule ℝ V}
    {A : V →ₗ[ℝ] Module.Dual ℝ V} {wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i}
    (hT : Function.Injective (precondOp V_i A wB)) :
    (0 : ℝ) ∈ spectrum ℝ (extendedPrecondOp V_i A wB) ↔ LinearMap.ker (sumOp V_i) ≠ ⊥ := by
  have _ : FiniteDimensional ℝ (ExtendedSpace V_i) := finiteDimensional_extendedSpace V_i
  rw [mem_spectrum_iff_exists_ne_zero_smul, ← ker_extendedPrecondOp_eq_ker_sumOp hT,
    Submodule.ne_bot_iff]
  exact ⟨fun ⟨wv, hwv0, hwv⟩ ↦ ⟨wv, by rwa [zero_smul] at hwv, hwv0⟩,
    fun ⟨wv, hwv, hwv0⟩ ↦ ⟨wv, hwv0, by rw [zero_smul]; exact hwv⟩⟩

/-- Spectral correspondence between the extended and original left-preconditioned operators: when
$T = B A$ is an isomorphism on finite-dimensional $V$,
$\sigma(\underline{T}) \setminus \{0\} = \sigma(T)$. -/
theorem thm_preconditioner_spectrum {V_i : ι → Submodule ℝ V} {A : V →ₗ[ℝ] Module.Dual ℝ V}
    {wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i}
    (hT : Function.Bijective (precondOp V_i A wB)) :
    spectrum ℝ (extendedPrecondOp V_i A wB) \ {0} = spectrum ℝ (precondOp V_i A wB) := by
  have _ : FiniteDimensional ℝ (ExtendedSpace V_i) := finiteDimensional_extendedSpace V_i
  ext μ; simp only [Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hμ_ext, hμ0⟩ ↦ ?_, fun hμ ↦ ?_⟩
  · obtain ⟨wv, hwv0, hwv_eig⟩ := mem_spectrum_iff_exists_ne_zero_smul.mp hμ_ext
    have hSwv : sumOp V_i wv ≠ 0 := fun hS0 ↦ by
      have hwT0 : extendedPrecondOp V_i A wB wv = 0 :=
        LinearMap.mem_ker.mp ((ker_extendedPrecondOp_eq_ker_sumOp hT.1).symm ▸
          LinearMap.mem_ker.mpr hS0)
      rw [hwT0] at hwv_eig; exact (smul_eq_zero.mp hwv_eig.symm).elim hμ0 hwv0
    refine mem_spectrum_iff_exists_ne_zero_smul.mpr ⟨sumOp V_i wv, hSwv, ?_⟩
    rw [← sumOp_extendedPrecondOp_apply, hwv_eig, map_smul]
  · have hμ0 : μ ≠ 0 := fun h0 ↦ zero_notMem_spectrum_precondOp hT (h0 ▸ hμ)
    obtain ⟨w, hw0, hw_eig⟩ := mem_spectrum_iff_exists_ne_zero_smul.mp hμ
    set ww : ExtendedSpace V_i := μ⁻¹ • wB ((sumOp V_i).dualMap (A w))
    have hSww : sumOp V_i ww = w := by
      calc
        sumOp V_i ww = μ⁻¹ • sumOp V_i (wB ((sumOp V_i).dualMap (A w))) := map_smul _ _ _
        _ = μ⁻¹ • precondOp V_i A wB w := by rw [precondOp_def, inducedPrecond_def]; rfl
        _ = μ⁻¹ • (μ • w) := by rw [hw_eig]
        _ = w := inv_smul_smul₀ hμ0 w
    have hww0 : ww ≠ 0 := fun h0 ↦ hw0 (by rw [← hSww, h0, map_zero])
    refine ⟨mem_spectrum_iff_exists_ne_zero_smul.mpr ⟨ww, hww0, ?_⟩, hμ0⟩
    calc
      extendedPrecondOp V_i A wB ww
        = wB ((sumOp V_i).dualMap (A (sumOp V_i ww))) := by
            rw [extendedPrecondOp_def, extendedOp_def]; rfl
      _ = wB ((sumOp V_i).dualMap (A w)) := by rw [hSww]
      _ = μ • ww := (smul_inv_smul₀ hμ0 _).symm

/-- Nullity formula for the sum operator $S$: when $V = \sum_{i \in \iota} V_i$,
$\dim_{\mathbb{R}} \ker S = \dim_{\mathbb{R}} \underline{V} - \dim_{\mathbb{R}} V$. -/
theorem finrank_ker_sumOp {V_i : ι → Submodule ℝ V} (hV : (⨆ i : ι, V_i i) = ⊤) :
    Module.finrank ℝ ↥(LinearMap.ker (sumOp V_i)) =
      Module.finrank ℝ (ExtendedSpace V_i) - Module.finrank ℝ V := by
  have _ : FiniteDimensional ℝ (ExtendedSpace V_i) := finiteDimensional_extendedSpace V_i
  have hrk := LinearMap.finrank_range_add_finrank_ker (sumOp V_i)
  rw [range_sumOp, hV, finrank_top] at hrk; omega

/-- Characteristic polynomial factorization between the extended and original preconditioned
operators: when $V = \sum_{i \in \iota} V_i$ is finite-dimensional,
$\chi_{\underline{T}}(X) = X^{\dim_{\mathbb{R}} \underline{V} - \dim_{\mathbb{R}} V} \chi_T(X)$. -/
theorem charpoly_extendedPrecondOp {V_i : ι → Submodule ℝ V} (hV : (⨆ i : ι, V_i i) = ⊤)
    (A : V →ₗ[ℝ] Module.Dual ℝ V)
    (wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i) :
    (extendedPrecondOp V_i A wB).charpoly =
      Polynomial.X ^ (Module.finrank ℝ (ExtendedSpace V_i) - Module.finrank ℝ V) *
        (precondOp V_i A wB).charpoly := by
  have _ : FiniteDimensional ℝ (ExtendedSpace V_i) := finiteDimensional_extendedSpace V_i
  let bW := Module.finBasis ℝ (ExtendedSpace V_i)
  let bV := Module.finBasis ℝ V
  let M : V →ₗ[ℝ] ExtendedSpace V_i := wB ∘ₗ (sumOp V_i).dualMap ∘ₗ A
  have hwT : extendedPrecondOp V_i A wB = M ∘ₗ sumOp V_i := by
    rw [extendedPrecondOp_def, extendedOp_def]; rfl
  have hT : precondOp V_i A wB = sumOp V_i ∘ₗ M := by rw [precondOp_def, inducedPrecond_def]; rfl
  have hle : Fintype.card (Fin (Module.finrank ℝ V)) ≤
      Fintype.card (Fin (Module.finrank ℝ (ExtendedSpace V_i))) := by
    simp only [Fintype.card_fin]
    have hrk := LinearMap.finrank_range_add_finrank_ker (sumOp V_i)
    rw [range_sumOp, hV, finrank_top] at hrk; omega
  rw [hwT, hT, ← LinearMap.charpoly_toMatrix (M ∘ₗ sumOp V_i) bW,
    ← LinearMap.charpoly_toMatrix (sumOp V_i ∘ₗ M) bV,
    LinearMap.toMatrix_comp bW bV bW M (sumOp V_i),
    LinearMap.toMatrix_comp bV bW bV (sumOp V_i) M, Matrix.charpoly_mul_comm_of_le _ _ hle]
  simp
end PreconditionerSpectrum

section GMRESWitness
private lemma krylovSubspace_one_residual_minimizer
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Module.End ℝ E) (y : E) (hLy : L y ≠ 0) :
    let u₁ := (⟪L y, y⟫_ℝ / ‖L y‖ ^ 2) • y
    u₁ ∈ L.krylovSubspace y 1 ∧ (∀ v ∈ L.krylovSubspace y 1, ‖L u₁ - y‖ ≤ ‖L v - y‖) ∧
      (∀ v ∈ L.krylovSubspace y 1, ‖L v - y‖ ≤ ‖L u₁ - y‖ → v = u₁) := by
  set α : ℝ := ⟪L y, y⟫_ℝ / ‖L y‖ ^ 2; set u₁ : E := α • y
  have hsq_ne : ‖L y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hLy)
  have hu₁_mem : u₁ ∈ L.krylovSubspace y 1 := by
    rw [Module.End.krylovSubspace_one]
    exact Submodule.smul_mem _ α (Submodule.mem_span_singleton_self y)
  have horth_base : ⟪L u₁ - y, L y⟫_ℝ = 0 := by
    rw [inner_sub_left, map_smul, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, real_inner_comm (L y) y]
    dsimp only [α]; rw [div_mul_cancel₀ _ hsq_ne, sub_self]
  have hpyth : ∀ c : ℝ, ‖L (c • y) - y‖ ^ 2 = ‖L u₁ - y‖ ^ 2 + ‖(c - α) • L y‖ ^ 2 := fun c ↦ by
    have hdecomp : L (c • y) - y = (L u₁ - y) + (c - α) • L y := by
      simp only [u₁, map_smul, sub_smul]; abel
    have horth : ⟪L u₁ - y, (c - α) • L y⟫_ℝ = 0 := by rw [inner_smul_right, horth_base, mul_zero]
    rw [hdecomp, norm_add_sq_real, horth]; ring
  refine ⟨hu₁_mem, fun v hv ↦ ?_, fun v hv hle ↦ ?_⟩
  · rw [Module.End.krylovSubspace_one, Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    have hsq : ‖L u₁ - y‖ ^ 2 ≤ ‖L (c • y) - y‖ ^ 2 := by
      rw [hpyth c]; linarith [sq_nonneg ‖(c - α) • L y‖]
    nlinarith [norm_nonneg (L u₁ - y), norm_nonneg (L (c • y) - y)]
  · rw [Module.End.krylovSubspace_one, Submodule.mem_span_singleton] at hv; rcases hv with ⟨c, rfl⟩
    have hsq_le : ‖L (c • y) - y‖ ^ 2 ≤ ‖L u₁ - y‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hn : ‖(c - α) • L y‖ = 0 :=
      le_antisymm (by nlinarith [hpyth c, norm_nonneg ((c - α) • L y)]) (norm_nonneg _)
    rw [sub_eq_zero.mp ((smul_eq_zero.mp (norm_eq_zero.mp hn)).resolve_right hLy)]

private noncomputable def gmresE₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
private noncomputable def gmresE₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
private noncomputable def gmresSubspaces : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
  fun i ↦ if i = 0 then ⊤ else ℝ ∙ gmresE₀
private noncomputable def gmresB₀₀ : ExtendedSpace gmresSubspaces :=
  subspaceEmbed gmresSubspaces 0 ⟨gmresE₀, by simp [gmresSubspaces]⟩
private noncomputable def gmresB₀₁ : ExtendedSpace gmresSubspaces :=
  subspaceEmbed gmresSubspaces 0 ⟨gmresE₁, by simp [gmresSubspaces]⟩
private noncomputable def gmresB₁₀ : ExtendedSpace gmresSubspaces :=
  subspaceEmbed gmresSubspaces 1 ⟨gmresE₀, by
    simp [gmresSubspaces, Submodule.mem_span_singleton_self]⟩

private noncomputable def gmresOp :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Module.Dual ℝ (EuclideanSpace ℝ (Fin 2)) where
  toFun u :=
    { toFun v := ⟪u, v⟫_ℝ, map_add' v w := inner_add_right u v w,
      map_smul' c v := by simp [inner_smul_right] }
  map_add' u₁ u₂ := by ext v; exact inner_add_left u₁ u₂ v
  map_smul' c u := by ext v; simp [inner_smul_left]

private noncomputable def gmresPrecond :
    Module.Dual ℝ (ExtendedSpace gmresSubspaces) →ₗ[ℝ] ExtendedSpace gmresSubspaces :=
  (LinearMap.applyₗ gmresB₀₀).smulRight gmresB₀₀ + (LinearMap.applyₗ gmresB₀₁).smulRight gmresB₀₁ +
    (LinearMap.applyₗ gmresB₁₀).smulRight gmresB₁₀

private lemma gmres_inner_basis :
    ‖gmresE₀‖ = 1 ∧ ‖gmresE₁‖ = 1 ∧ ⟪gmresE₀, gmresE₁⟫_ℝ = 0 ∧ ⟪gmresE₁, gmresE₀⟫_ℝ = 0 :=
  ⟨by simp [gmresE₀], by simp [gmresE₁],
    by simp [gmresE₀, gmresE₁, EuclideanSpace.inner_single_left],
    by simp [gmresE₀, gmresE₁, EuclideanSpace.inner_single_left]⟩

private lemma gmresPrecond_isDualCoercive : IsDualCoercive gmresPrecond := by
  rw [isDualCoercive_def]; intro wg hwg
  have hval : wg (gmresPrecond wg) = wg gmresB₀₀ ^ 2 + wg gmresB₀₁ ^ 2 + wg gmresB₁₀ ^ 2 := by
    simp [gmresPrecond, sq]
  rw [hval]; by_contra hle
  have h00 : wg gmresB₀₀ = 0 := by
    nlinarith [sq_nonneg (wg gmresB₀₀), sq_nonneg (wg gmresB₀₁), sq_nonneg (wg gmresB₁₀)]
  have h01 : wg gmresB₀₁ = 0 := by
    nlinarith [sq_nonneg (wg gmresB₀₀), sq_nonneg (wg gmresB₀₁), sq_nonneg (wg gmresB₁₀)]
  have h10 : wg gmresB₁₀ = 0 := by
    nlinarith [sq_nonneg (wg gmresB₀₀), sq_nonneg (wg gmresB₀₁), sq_nonneg (wg gmresB₁₀)]
  apply hwg; ext wv
  set a : ℝ := (wv 0 : EuclideanSpace ℝ (Fin 2)) 0
  set b : ℝ := (wv 0 : EuclideanSpace ℝ (Fin 2)) 1
  have hw0 : wv 0 = ⟨a • gmresE₀ + b • gmresE₁, by simp [gmresSubspaces]⟩ :=
    Subtype.ext <| PiLp.ext fun j ↦ by fin_cases j <;> simp [a, b, gmresE₀, gmresE₁]
  have hw1_mem : (wv 1 : EuclideanSpace ℝ (Fin 2)) ∈ ℝ ∙ gmresE₀ := by simp [gmresSubspaces]
  rcases Submodule.mem_span_singleton.mp hw1_mem with ⟨c, hc⟩
  have hw1 : wv 1 = ⟨c • gmresE₀, by
      simp [gmresSubspaces, Submodule.smul_mem, Submodule.mem_span_singleton_self]⟩ :=
    Subtype.ext hc.symm
  have hdecomp : wv = a • gmresB₀₀ + b • gmresB₀₁ + c • gmresB₁₀ := by
    calc
      wv = ∑ i : Fin 2, subspaceEmbed gmresSubspaces i (wv i) :=
        (sum_subspaceEmbed_apply gmresSubspaces wv).symm
      _ = subspaceEmbed gmresSubspaces 0 (wv 0) + subspaceEmbed gmresSubspaces 1 (wv 1) :=
        Fin.sum_univ_two _
      _ = a • gmresB₀₀ + b • gmresB₀₁ + c • gmresB₁₀ := by
        rw [hw0, hw1]
        have hsplit0 : (⟨a • gmresE₀ + b • gmresE₁, by simp [gmresSubspaces]⟩ :
            ↥(gmresSubspaces 0)) =
            a • ⟨gmresE₀, by simp [gmresSubspaces]⟩ +
              b • ⟨gmresE₁, by simp [gmresSubspaces]⟩ := by ext; simp
        have hsplit1 : (⟨c • gmresE₀, by
            simp [gmresSubspaces, Submodule.smul_mem, Submodule.mem_span_singleton_self]⟩ :
            ↥(gmresSubspaces 1)) =
            c • ⟨gmresE₀, by simp [gmresSubspaces, Submodule.mem_span_singleton_self]⟩ := by
          ext; simp
        rw [hsplit0, hsplit1, map_add, map_smul, map_smul, map_smul]; rfl
  rw [hdecomp, map_add, map_add, map_smul, map_smul, map_smul, h00, h01, h10]; simp

/-- Concrete overlapping-subspace witness on `EuclideanSpace ℝ (Fin 2)` demonstrating that the
unique 1-step Euclidean-residual (GMRES) minimizer $\underline{u}_1 \in
\mathcal{K}_1(\underline{T}, \underline{B}\underline{f})$ maps under $S$ to a vector strictly
different from the unique 1-step Euclidean-residual minimizer $u_1 \in \mathcal{K}_1(T, B f)$. -/
theorem gmres_first_iterate_image_ne_witness :
    ∃ (V_i : Fin 2 → Submodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (A : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] Module.Dual ℝ (EuclideanSpace ℝ (Fin 2)))
      (wB : Module.Dual ℝ (ExtendedSpace V_i) →ₗ[ℝ] ExtendedSpace V_i)
      (f : Module.Dual ℝ (EuclideanSpace ℝ (Fin 2)))
      (u₁ : EuclideanSpace ℝ (Fin 2)) (wu₁ : ExtendedSpace V_i),
      (⨆ i : Fin 2, V_i i) = ⊤ ∧ LinearMap.ker (sumOp V_i) ≠ ⊥ ∧
      Function.Bijective A ∧ Function.Bijective (precondOp V_i A wB) ∧
      u₁ ∈ (precondOp V_i A wB).krylovSubspace (inducedPrecond V_i wB f) 1 ∧
      (∀ v ∈ (precondOp V_i A wB).krylovSubspace (inducedPrecond V_i wB f) 1,
        ‖precondOp V_i A wB u₁ - inducedPrecond V_i wB f‖ ≤
          ‖precondOp V_i A wB v - inducedPrecond V_i wB f‖) ∧
      (∀ v ∈ (precondOp V_i A wB).krylovSubspace (inducedPrecond V_i wB f) 1,
        ‖precondOp V_i A wB v - inducedPrecond V_i wB f‖ ≤
          ‖precondOp V_i A wB u₁ - inducedPrecond V_i wB f‖ → v = u₁) ∧
      wu₁ ∈ (extendedPrecondOp V_i A wB).krylovSubspace (wB (extendedRhs V_i f)) 1 ∧
      (∀ wv ∈ (extendedPrecondOp V_i A wB).krylovSubspace (wB (extendedRhs V_i f)) 1,
        ‖extendedPrecondOp V_i A wB wu₁ - wB (extendedRhs V_i f)‖ ≤
          ‖extendedPrecondOp V_i A wB wv - wB (extendedRhs V_i f)‖) ∧
      (∀ wv ∈ (extendedPrecondOp V_i A wB).krylovSubspace (wB (extendedRhs V_i f)) 1,
        ‖extendedPrecondOp V_i A wB wv - wB (extendedRhs V_i f)‖ ≤
          ‖extendedPrecondOp V_i A wB wu₁ - wB (extendedRhs V_i f)‖ → wv = wu₁) ∧
      sumOp V_i wu₁ ≠ u₁ := by
  obtain ⟨he₀, he₁, he₀₁, he₁₀⟩ := gmres_inner_basis
  have hlin : ∀ a₁ b₁ a₂ b₂ : ℝ,
      ⟪a₁ • gmresE₀ + b₁ • gmresE₁, a₂ • gmresE₀ + b₂ • gmresE₁⟫_ℝ = a₁ * a₂ + b₁ * b₂ :=
    fun a₁ b₁ a₂ b₂ ↦ by
      rw [inner_add_left, inner_add_right, inner_add_right]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, he₀, he₁, he₀₁, he₁₀]; ring
  have hV : (⨆ i : Fin 2, gmresSubspaces i) = ⊤ :=
    top_unique (le_iSup_of_le 0 (by simp [gmresSubspaces]))
  have hker_ne : LinearMap.ker (sumOp gmresSubspaces) ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]; refine ⟨gmresB₀₀ - gmresB₁₀, ?_, fun h0 ↦ ?_⟩
    · rw [LinearMap.mem_ker, map_sub]; simp [gmresB₀₀, gmresB₁₀]
    · have hc0 := congr_arg ((gmresSubspaces 0).subtype ∘ₗ subspaceProj gmresSubspaces 0) h0
      rw [map_zero] at hc0
      simp only [LinearMap.comp_apply, map_sub, gmresB₀₀, gmresB₁₀, subspaceProj_apply,
        subspaceEmbed_apply_same,
        subspaceEmbed_apply_ne gmresSubspaces (by decide : (0 : Fin 2) ≠ 1),
        Submodule.coe_subtype, ZeroMemClass.coe_zero, sub_zero] at hc0
      have hn0 : ‖gmresE₀‖ = 0 := by rw [hc0, norm_zero]
      linarith
  have hA_bij : Function.Bijective gmresOp :=
    bijective_of_isPrimalCoercive (fun v hv ↦ real_inner_self_pos.mpr hv)
  have hT_bij : Function.Bijective (precondOp gmresSubspaces gmresOp gmresPrecond) :=
    bijective_precondOp_of_bijective_and_isDualCoercive hV hA_bij gmresPrecond_isDualCoercive
  have hwB_apply : ∀ a b : ℝ,
      gmresPrecond (extendedRhs gmresSubspaces (gmresOp (a • gmresE₀ + b • gmresE₁))) =
        a • gmresB₀₀ + b • gmresB₀₁ + a • gmresB₁₀ := fun a b ↦ by
    have h00 : ⟪a • gmresE₀ + b • gmresE₁, gmresE₀⟫_ℝ = a := by simpa using hlin a b 1 0
    have h01 : ⟪a • gmresE₀ + b • gmresE₁, gmresE₁⟫_ℝ = b := by simpa using hlin a b 0 1
    simp [gmresPrecond, gmresB₀₀, gmresB₀₁, gmresB₁₀, gmresOp, h00, h01]
  let f := gmresOp ((1 : ℝ) • gmresE₀ + (1 : ℝ) • gmresE₁)
  let wy := gmresPrecond (extendedRhs gmresSubspaces f)
  let y := inducedPrecond gmresSubspaces gmresPrecond f
  have hwy : wy = (1 : ℝ) • gmresB₀₀ + (1 : ℝ) • gmresB₀₁ + (1 : ℝ) • gmresB₁₀ := hwB_apply 1 1
  have hy : y = (2 : ℝ) • gmresE₀ + (1 : ℝ) • gmresE₁ := by
    change sumOp gmresSubspaces wy = _; rw [hwy]; simp [gmresB₀₀, gmresB₀₁, gmresB₁₀]; module
  have hwTwy : extendedPrecondOp gmresSubspaces gmresOp gmresPrecond wy =
      (2 : ℝ) • gmresB₀₀ + (1 : ℝ) • gmresB₀₁ + (2 : ℝ) • gmresB₁₀ := by
    have heq : extendedPrecondOp gmresSubspaces gmresOp gmresPrecond wy =
        gmresPrecond (extendedRhs gmresSubspaces (gmresOp y)) := by
      rw [extendedPrecondOp_def, extendedOp_def, extendedRhs_def]; rfl
    rw [heq, hy]; exact hwB_apply 2 1
  have hTy : precondOp gmresSubspaces gmresOp gmresPrecond y =
      (4 : ℝ) • gmresE₀ + (1 : ℝ) • gmresE₁ := by
    have heq : precondOp gmresSubspaces gmresOp gmresPrecond y =
        sumOp gmresSubspaces (extendedPrecondOp gmresSubspaces gmresOp gmresPrecond wy) := by
      rw [sumOp_extendedPrecondOp_apply]; rfl
    rw [heq, hwTwy]; simp [gmresB₀₀, gmresB₀₁, gmresB₁₀]; module
  have hw_inner : ∀ a₁ b₁ c₁ a₂ b₂ c₂ : ℝ,
      ⟪a₁ • gmresB₀₀ + b₁ • gmresB₀₁ + c₁ • gmresB₁₀,
        a₂ • gmresB₀₀ + b₂ • gmresB₀₁ + c₂ • gmresB₁₀⟫_ℝ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ :=
    fun a₁ b₁ c₁ a₂ b₂ c₂ ↦ by
      rw [inner_extendedSpace, Fin.sum_univ_two]
      simp only [PiLp.add_apply, PiLp.smul_apply, Submodule.coe_add, SetLike.val_smul,
        gmresB₀₀, gmresB₀₁, gmresB₁₀, subspaceEmbed_apply_same,
        subspaceEmbed_apply_ne gmresSubspaces (by decide : (0 : Fin 2) ≠ 1),
        subspaceEmbed_apply_ne gmresSubspaces (by decide : (1 : Fin 2) ≠ 0),
        smul_zero, add_zero, zero_add]
      rw [hlin]
      simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, he₀]; ring
  have hTy_inner : ⟪precondOp gmresSubspaces gmresOp gmresPrecond y, y⟫_ℝ = 9 := by
    rw [hTy, hy, hlin]; norm_num
  have hTy_sq : ‖precondOp gmresSubspaces gmresOp gmresPrecond y‖ ^ 2 = 17 := by
    rw [← real_inner_self_eq_norm_sq, hTy, hlin]; norm_num
  have hTy_ne : precondOp gmresSubspaces gmresOp gmresPrecond y ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hTy_sq; norm_num at hTy_sq
  have hwTwy_inner : ⟪extendedPrecondOp gmresSubspaces gmresOp gmresPrecond wy, wy⟫_ℝ = 5 := by
    rw [hwTwy, hwy, hw_inner]; norm_num
  have hwTwy_sq : ‖extendedPrecondOp gmresSubspaces gmresOp gmresPrecond wy‖ ^ 2 = 9 := by
    rw [← real_inner_self_eq_norm_sq, hwTwy, hw_inner]; norm_num
  have hwTwy_ne : extendedPrecondOp gmresSubspaces gmresOp gmresPrecond wy ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hwTwy_sq; norm_num at hwTwy_sq
  obtain ⟨hu₁_mem, hu₁_min, hu₁_uniq⟩ :=
    krylovSubspace_one_residual_minimizer (precondOp gmresSubspaces gmresOp gmresPrecond) y hTy_ne
  obtain ⟨hwu₁_mem, hwu₁_min, hwu₁_uniq⟩ := krylovSubspace_one_residual_minimizer
    (extendedPrecondOp gmresSubspaces gmresOp gmresPrecond) wy hwTwy_ne
  refine ⟨gmresSubspaces, gmresOp, gmresPrecond, f,
    (⟪precondOp gmresSubspaces gmresOp gmresPrecond y, y⟫_ℝ /
      ‖precondOp gmresSubspaces gmresOp gmresPrecond y‖ ^ 2) • y,
    (⟪extendedPrecondOp gmresSubspaces gmresOp gmresPrecond wy, wy⟫_ℝ /
      ‖extendedPrecondOp gmresSubspaces gmresOp gmresPrecond wy‖ ^ 2) • wy,
    hV, hker_ne, hA_bij, hT_bij,
    hu₁_mem, hu₁_min, hu₁_uniq, hwu₁_mem, hwu₁_min, hwu₁_uniq, ?_⟩
  rw [hTy_inner, hTy_sq, hwTwy_inner, hwTwy_sq, map_smul]; intro heq
  have h1 := congr_arg (fun z ↦ ⟪z, (0 : ℝ) • gmresE₀ + (1 : ℝ) • gmresE₁⟫_ℝ) heq
  simp only [inner_smul_left, RCLike.conj_to_real] at h1
  rw [show sumOp gmresSubspaces wy = y from rfl, hy, hlin] at h1; norm_num at h1
end GMRESWitness

end Papers.arxiv_2408_17273
