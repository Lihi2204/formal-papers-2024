/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "A generalization of
   the Choi isomorphism with application to open quantum systems", arXiv:2408.03086,
   https://arxiv.org/abs/2408.03086v3, DOI: https://doi.org/10.1515/zna-2026-0002. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2408_03086.ChoiIsomorphism
public import Papers.arxiv_2408_03086.GKSIsomorphism
public import Papers.arxiv_2408_03086.TimeDependentGKS

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.PosDef

/-!
# Second-Order Time Expansion of the Open-System GKS Matrix

Formalization of the foundational setup of Subsection 6.3 of
`GCI_8.tex` (arXiv:2408.03086): the environment matrix-unit basis
(including disproof and universal pair-index repair of the integer-reordering claim in
), partial-trace identities for pure environment states, the tripartite total
Hamiltonian expansion in a Hermitian adapted basis, and Schrödinger time derivatives and
second-order Peano Taylor expansions of the reduced open-system state $\rho(t)$ and its GKS matrix
$g(t)$.

## Main declarations

- **Environment basis**: `erratum_4_even_dim_no_neg_invariant_int_finset`,
  `erratum_4_even_dim_intervals_not_neg_invariant`,
  `erratum_4_matrixUnits_no_int_conj_reordering`, `envBasis`,
  `isDensityOp_matrixUnitOp_diag`, `isHSOrthonormalBasis_envBasis`, `envBasis_swap`,
  `trace_envBasis_comp_rhoE`, `trace_envBasis_comp_rhoE_comp_star`,
  `trace_star_envBasis_comp_rhoE_comp`.
- **Total Hamiltonian expansion**: `systemHamiltonian`, `envHamiltonian`,
  `interactionHamiltonian`, `totalHamiltonian`, `im_interaction_diag_eq_zero`,
  `systemHamiltonian_mem_tracelessHermitianSubspace`,
  `isSelfAdjoint_interactionHamiltonian_iff`,
  `totalHamiltonian_mem_tracelessHermitianSubspace`, `exists_totalHamiltonian_eq`.
- **Schrödinger time derivatives and second-order Peano Taylor expansions**: `opCommutator`,
  `reducedFirstDerivOp`, `reducedSecondDerivOp`, `gksZeroOrder`, `gksFirstOrder`,
  `gksSecondOrder`, `hasOpDerivAt_openSystemEvolutionOp`,
  `hasOpDerivAt_openSystemEvolutionOp_zero`, `hasOpDerivAt_reducedSecondDeriv_zero`,
  `openSystemEvolutionOp_taylor_secondOrder`,
  `gksMatrix_openSystemEvolutionOp_taylor_secondOrder`.

## Source correspondence

Cites `GCI_8.tex`: Subsection 6.3,
 (`isDensityOp_matrixUnitOp_diag`),
(`erratum_4_even_dim_no_neg_invariant_int_finset`,
`erratum_4_even_dim_intervals_not_neg_invariant`,
`erratum_4_matrixUnits_no_int_conj_reordering`, `envBasis`, `isHSOrthonormalBasis_envBasis`,
`envBasis_swap`),  (`trace_envBasis_comp_rhoE`),
(`trace_envBasis_comp_rhoE_comp_star`),
(`trace_star_envBasis_comp_rhoE_comp`),  (`hasOpDerivAt_openSystemEvolutionOp`),
– (`totalHamiltonian`, `systemHamiltonian`, `envHamiltonian`,
`interactionHamiltonian`, `systemHamiltonian_mem_tracelessHermitianSubspace`,
`totalHamiltonian_mem_tracelessHermitianSubspace`, `exists_totalHamiltonian_eq`),
(`isSelfAdjoint_interactionHamiltonian_iff`),  (`im_interaction_diag_eq_zero`),
 (`openSystemEvolutionOp_taylor_secondOrder`),
(`opCommutator`, `hasOpDerivAt_openSystemEvolutionOp`),
(`reducedFirstDerivOp`, `hasOpDerivAt_openSystemEvolutionOp_zero`),
(`reducedSecondDerivOp`, `hasOpDerivAt_reducedSecondDeriv_zero`), and
(`gksZeroOrder`, `gksFirstOrder`, `gksSecondOrder`,
`gksMatrix_openSystemEvolutionOp_taylor_secondOrder`).

## Formalization notes

- Equation  indexes the $M^2$ environment matrix units by a negation-symmetric
  integer set containing $0$ with $E_{-\gamma} = E_\gamma^*$; for even $M$ no negation-invariant
  finite subset of $\mathbb{Z}$ containing $0$ has even cardinality $M^2$, and for every $M \ge 2$
  the diagonal matrix units $|0\rangle\langle 0|$ and $|1\rangle\langle 1|$ are distinct fixed
  points of $(\cdot)^*$ whereas $0$ is the unique fixed point of $\gamma \mapsto -\gamma$ in
  $\mathbb{Z}$. Indexing by pairs `p : ιE × ιE` with involution `Prod.swap` (`envBasis`) works for
  all $M \ge 1$.
-/

public section

noncomputable section

open scoped Asymptotics ComplexConjugate ComplexOrder InnerProductSpace Matrix Topology
  TensorProduct

namespace Papers.arxiv_2408_03086

/-! ### 1. Environment basis and pure-state trace identities -/

section EnvironmentBasis

/-- Parity obstruction for : for any even environment dimension $M$, there is
no finite subset $I \subseteq \mathbb{Z}$ of cardinality $M^2$ containing $0$ and invariant under
$\gamma \mapsto -\gamma$. -/
theorem erratum_4_even_dim_no_neg_invariant_int_finset {M : ℕ} (hEven : Even M) :
    ¬ ∃ I : Finset ℤ, I.card = M ^ 2 ∧ (0 : ℤ) ∈ I ∧ ∀ γ ∈ I, -γ ∈ I := by
  rintro ⟨I, hcard, h0, hneg⟩
  let Ipos := I.filter (0 < ·)
  let Ineg := I.filter (· < 0)
  have hdisj : Disjoint Ipos Ineg :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ (lt_asymm h1 h2).elim
  have hunion : I.erase 0 = Ipos ∪ Ineg := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Ipos, Ineg]
    by_cases hx : x ∈ I
    · simp [hx]; omega
    · simp [hx]
  have hbij : Ipos.card = Ineg.card := by
    refine Finset.card_bij (fun x _ ↦ -x) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
      fun y hy ↦ ?_
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨hneg x hx.1, neg_lt_zero.mpr hx.2⟩
    · rw [Finset.mem_filter] at hy
      exact ⟨-y, Finset.mem_filter.mpr ⟨hneg y hy.1, neg_pos.mpr hy.2⟩, neg_neg y⟩
  have hcard_erase : (I.erase 0).card = 2 * Ipos.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, hbij, two_mul]
  have hcard_odd : I.card = 2 * Ipos.card + 1 := by
    have h1 := Finset.card_erase_add_one h0
    omega
  rcases hEven with ⟨k, rfl⟩
  have hsq : (k + k) ^ 2 = 2 * (2 * k ^ 2) := by ring
  omega

/-- Half-open interval asymmetry for : for any positive even integer $M$,
replacing one $\le$ by $<$ in $[-\lfloor M^2/2 \rfloor, \lfloor M^2/2 \rfloor] \cap \mathbb{Z}$
gives
a set of cardinality $M^2$ that is not invariant under $\gamma \mapsto -\gamma$. -/
theorem erratum_4_even_dim_intervals_not_neg_invariant {M : ℕ} (hEven : Even M) (hM : 0 < M) :
    let L : ℤ := ((M ^ 2 / 2 : ℕ) : ℤ)
    (¬ ∀ γ ∈ Finset.Ioc (-L) L, -γ ∈ Finset.Ioc (-L) L) ∧
      (¬ ∀ γ ∈ Finset.Ico (-L) L, -γ ∈ Finset.Ico (-L) L) := by
  intro L
  rcases hEven with ⟨k, rfl⟩
  have hk : 0 < k := by omega
  have hLpos : 0 < L := by
    have hnat : 0 < (k + k) ^ 2 / 2 := by
      have hsq : (k + k) ^ 2 = 2 * (2 * k ^ 2) := by ring
      have hk2 : 0 < k ^ 2 := pow_pos hk 2
      omega
    exact Int.natCast_pos.mpr hnat
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmem : L ∈ Finset.Ioc (-L) L := Finset.mem_Ioc.mpr ⟨by omega, le_rfl⟩
    have hneg := Finset.mem_Ioc.mp (h L hmem)
    omega
  · have hmem : -L ∈ Finset.Ico (-L) L := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hneg := Finset.mem_Ico.mp (h (-L) hmem)
    omega

/-- Self-adjoint fixed-point obstruction for : for every $M \ge 2$ (including
all odd $M \ge 3$), no negation-invariant finite subset $I \subseteq \mathbb{Z}$ of cardinality
$M^2$ containing $0$ admits a re-indexing $E : I \to L(\mathcal{H}_E)$ onto the matrix-unit set
$\{|i\rangle\langle j|\}$ satisfying $E_0 = |0\rangle\langle 0|$ and $E_{-\gamma} = E_\gamma^*$. -/
theorem erratum_4_matrixUnits_no_int_conj_reordering {H_E : Type*} [NormedAddCommGroup H_E]
    [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] {M : ℕ} (hM : 2 ≤ M)
    (e : OrthonormalBasis (Fin M) ℂ H_E) (I : Finset ℤ) (hcard : I.card = M ^ 2)
    (h0 : (0 : ℤ) ∈ I) (hneg : ∀ γ ∈ I, -γ ∈ I) (E : I → H_E →ₗ[ℂ] H_E)
    (hrange : Set.range E = Set.range fun p : Fin M × Fin M ↦ matrixUnitOp e p.1 p.2)
    (hE0 : E ⟨0, h0⟩ = matrixUnitOp e ⟨0, by omega⟩ ⟨0, by omega⟩) :
    ¬ ∀ (γ : ℤ) (hγ : γ ∈ I), E ⟨-γ, hneg γ hγ⟩ = star (E ⟨γ, hγ⟩) := by
  classical
  intro hconj
  let S := Finset.univ.image fun p : Fin M × Fin M ↦ matrixUnitOp e p.1 p.2
  have hinj_mu : Function.Injective (fun p : Fin M × Fin M ↦ matrixUnitOp e p.1 p.2) := by
    intro p q hpq
    dsimp only at hpq
    have h1 : hsInner (matrixUnitOp e p.1 p.2) (matrixUnitOp e q.1 q.2) = 1 := by
      rw [hpq, hsInner_matrixUnitOp]; simp
    rw [hsInner_matrixUnitOp] at h1
    by_cases h : p.1 = q.1 ∧ p.2 = q.2
    · exact Prod.ext h.1 h.2
    · simp [h] at h1
  have hScard : S.card = I.card := by
    rw [Finset.card_image_of_injective _ hinj_mu, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, ← sq, hcard]
  have himg : Finset.univ.image E = S := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hrange]
    simp [S, Set.image_univ]
  have hinj : Function.Injective E := by
    have hcard_eq : (Finset.univ.image E).card = (Finset.univ : Finset I).card := by
      rw [himg, hScard, Finset.card_univ, Fintype.card_coe]
    have hinjOn := Finset.card_image_iff.mp hcard_eq
    exact fun x y hxy ↦ hinjOn (Finset.mem_univ x) (Finset.mem_univ y) hxy
  let i₀ : Fin M := ⟨0, by omega⟩
  let i₁ : Fin M := ⟨1, by omega⟩
  have hmem1 : matrixUnitOp e i₁ i₁ ∈ Set.range E := by
    rw [hrange]; exact ⟨(i₁, i₁), rfl⟩
  rcases hmem1 with ⟨⟨γ, hγ⟩, hEγ⟩
  have hfix : E ⟨-γ, hneg γ hγ⟩ = E ⟨γ, hγ⟩ := by
    rw [hconj γ hγ, hEγ, star_matrixUnitOp]
  have hγ0 : γ = 0 := by
    have heq := congrArg Subtype.val (hinj hfix)
    dsimp at heq
    omega
  subst hγ0
  have heq01 : matrixUnitOp e i₀ i₀ = matrixUnitOp e i₁ i₁ := by
    rw [← hE0, hEγ]
  have hv := congrArg (fun T : H_E →ₗ[ℂ] H_E ↦ T (e i₁)) heq01
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  simp [matrixUnitOp_apply, e.inner_eq_ite, hne] at hv
  exact e.orthonormal.ne_zero i₁ hv.symm

section EnvBasisDefs
variable {H_E ιE : Type*} [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [Fintype ιE]

/-- The environment matrix-unit operator basis $E_{(i, j)} = |i\rangle\langle j|$ indexed by pairs
$(i, j) \in \iota_E \times \iota_E$ with adjoint involution `Prod.swap`. -/
def envBasis (eE : OrthonormalBasis ιE ℂ H_E) (p : ιE × ιE) : H_E →ₗ[ℂ] H_E :=
  matrixUnitOp eE p.1 p.2

theorem envBasis_def (eE : OrthonormalBasis ιE ℂ H_E) (p : ιE × ιE) :
    envBasis eE p = matrixUnitOp eE p.1 p.2 := by rfl

@[simp, grind =] theorem envBasis_apply (eE : OrthonormalBasis ιE ℂ H_E) (p : ιE × ιE) (v : H_E) :
    envBasis eE p v = ⟪eE p.2, v⟫_ℂ • eE p.1 := by rfl

/-- At the diagonal pair $(i_0, i_0)$, `envBasis` equals $|i_0\rangle\langle i_0|$. -/
@[simp] theorem envBasis_diag (eE : OrthonormalBasis ιE ℂ H_E) (i₀ : ιE) :
    envBasis eE (i₀, i₀) = matrixUnitOp eE i₀ i₀ := by rfl

/-- Column specialization $E_{(i, i_0)} = |i\rangle\langle i_0|$ of `envBasis`. -/
theorem envBasis_col (eE : OrthonormalBasis ιE ℂ H_E) (i i₀ : ιE) :
    envBasis eE (i, i₀) = matrixUnitOp eE i i₀ := by rfl

end EnvBasisDefs

section EnvOps
variable {H_E ιE : Type*} [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E]
  [FiniteDimensional ℂ H_E] [Fintype ιE]

private lemma trace_matrixUnitOp_ite [DecidableEq ιE] (eE : OrthonormalBasis ιE ℂ H_E)
    (i j : ιE) : (matrixUnitOp eE i j).trace ℂ H_E = if i = j then 1 else 0 := by
  rw [← hsInner_one_left, ← hsInner_conj_symm, hsInner_matrixUnitOp_left,
    Module.End.one_eq_id, LinearMap.id_apply, eE.inner_eq_ite]
  by_cases hij : i = j <;> simp [hij]

/-- Every rank-one basis projection $|i_0\rangle\langle i_0|$ is a density operator
($\rho_E \in \mathsf{B}_1^+(\mathcal{H}_E)$). -/
theorem isDensityOp_matrixUnitOp_diag (eE : OrthonormalBasis ιE ℂ H_E) (i₀ : ιE) :
    IsDensityOp (matrixUnitOp eE i₀ i₀) := by
  classical
  rw [isDensityOp_iff]
  refine ⟨?_, by simpa using trace_matrixUnitOp_ite eE i₀ i₀⟩
  rw [← posSemidef_opToMatrix_iff eE, opToMatrix_matrixUnitOp]
  have hsq : (Matrix.single i₀ i₀ (1 : ℂ))ᴴ * Matrix.single i₀ i₀ 1 = Matrix.single i₀ i₀ 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single i₀]
    · by_cases ha : i₀ = a <;> by_cases hb : i₀ = b <;> simp [ha, hb]
    · intro k _ hk; simp [hk.symm]
    · intro hi₀; exact False.elim (hi₀ (Finset.mem_univ i₀))
  exact hsq ▸ Matrix.posSemidef_conjTranspose_mul_self (Matrix.single i₀ i₀ (1 : ℂ))

/-- The environment family `envBasis eE` is a Hilbert–Schmidt orthonormal basis of
$L(\mathcal{H}_E)$. -/
theorem isHSOrthonormalBasis_envBasis (eE : OrthonormalBasis ιE ℂ H_E) :
    IsHSOrthonormalBasis (envBasis eE) :=
  isHSOrthonormalBasis_matrixUnitOp eE

/-- Adjoint involution $E_{p^{\mathrm{swap}}} = E_p^*$ replacing $E_{-\gamma} = E_\gamma^*$ for
arbitrary finite environment dimension. -/
@[simp] theorem envBasis_swap (eE : OrthonormalBasis ιE ℂ H_E) (p : ιE × ιE) :
    envBasis eE p.swap = star (envBasis eE p) := by
  rw [envBasis_def, envBasis_def, star_matrixUnitOp]; rfl

/-- Environment trace identity
$\mathrm{Tr}_E(E_p |i_0\rangle\langle i_0|) = \delta_{p,(i_0,i_0)}$. -/
theorem trace_envBasis_comp_rhoE [DecidableEq ιE] (eE : OrthonormalBasis ιE ℂ H_E)
    (i₀ : ιE) (p : ιE × ιE) :
    (envBasis eE p ∘ₗ matrixUnitOp eE i₀ i₀).trace ℂ H_E = if p = (i₀, i₀) then 1 else 0 := by
  rcases p with ⟨i, j⟩
  rw [envBasis_def, matrixUnitOp_comp_matrixUnitOp_ite]
  rcases eq_or_ne j i₀ with rfl | hj
  · simp [trace_matrixUnitOp_ite, Prod.ext_iff]
  · simp [hj, Prod.ext_iff]

/-- Environment trace identity $\mathrm{Tr}_E(E_p |i_0\rangle\langle i_0| E_q^*)$ selecting the
$i_0$-column sector $p_2 = q_2 = i_0$ with $p_1 = q_1$. -/
theorem trace_envBasis_comp_rhoE_comp_star [DecidableEq ιE] (eE : OrthonormalBasis ιE ℂ H_E)
    (i₀ : ιE) (p q : ιE × ιE) :
    (envBasis eE p ∘ₗ matrixUnitOp eE i₀ i₀ ∘ₗ star (envBasis eE q)).trace ℂ H_E =
      if p.2 = i₀ ∧ q.2 = i₀ ∧ p.1 = q.1 then 1 else 0 := by
  rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
  rw [envBasis_def, envBasis_def, star_matrixUnitOp, ← LinearMap.comp_assoc,
    matrixUnitOp_comp_matrixUnitOp_ite]
  rcases eq_or_ne p₂ i₀ with rfl | hp₂
  · simp only [↓reduceIte, matrixUnitOp_comp_matrixUnitOp_ite, true_and]
    rcases eq_or_ne q₂ p₂ with rfl | hq₂
    · simp [trace_matrixUnitOp_ite]
    · simp [hq₂, Ne.symm hq₂]
  · simp [hp₂]

/-- Environment trace identity $\mathrm{Tr}_E(E_q^* |i_0\rangle\langle i_0| E_p)$ selecting the
$i_0$-row sector $p_1 = q_1 = i_0$ with $p_2 = q_2$. -/
theorem trace_star_envBasis_comp_rhoE_comp [DecidableEq ιE] (eE : OrthonormalBasis ιE ℂ H_E)
    (i₀ : ιE) (p q : ιE × ιE) :
    (star (envBasis eE q) ∘ₗ matrixUnitOp eE i₀ i₀ ∘ₗ envBasis eE p).trace ℂ H_E =
      if p.1 = i₀ ∧ q.1 = i₀ ∧ p.2 = q.2 then 1 else 0 := by
  rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
  rw [envBasis_def, envBasis_def, star_matrixUnitOp, ← LinearMap.comp_assoc,
    matrixUnitOp_comp_matrixUnitOp_ite]
  rcases eq_or_ne q₁ i₀ with rfl | hq₁
  · simp only [↓reduceIte, matrixUnitOp_comp_matrixUnitOp_ite]
    rcases eq_or_ne p₁ q₁ with rfl | hp₁
    · simp [trace_matrixUnitOp_ite, eq_comm]
    · simp [hp₁, Ne.symm hp₁]
  · simp [hq₁]

end EnvOps

end EnvironmentBasis

/-! ### 2. Total Hamiltonian expansion in a Hermitian adapted basis -/

section HamiltonianDefs
variable {H H_E ι₀ ιE : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E]
  [Fintype ι₀] [Fintype ιE]

/-- System Hamiltonian $H_S = \sum_\alpha h^\alpha F_\alpha$ expanded over the traceless Hermitian
elements `F (some α)` with real coefficients `h α`. -/
def systemHamiltonian (F : Option ι₀ → H →ₗ[ℂ] H) (h : ι₀ → ℝ) : H →ₗ[ℂ] H :=
  ∑ α : ι₀, (h α : ℂ) • F (some α)

theorem systemHamiltonian_def (F : Option ι₀ → H →ₗ[ℂ] H) (h : ι₀ → ℝ) :
    systemHamiltonian F h = ∑ α : ι₀, (h α : ℂ) • F (some α) := by rfl

/-- Environment Hamiltonian $H_E = \sum_p h_E^p E_p$ expanded in `envBasis eE`. -/
def envHamiltonian (eE : OrthonormalBasis ιE ℂ H_E) (hE : ιE × ιE → ℂ) : H_E →ₗ[ℂ] H_E :=
  ∑ p : ιE × ιE, hE p • envBasis eE p

theorem envHamiltonian_def (eE : OrthonormalBasis ιE ℂ H_E) (hE : ιE × ιE → ℂ) :
    envHamiltonian eE hE = ∑ p : ιE × ιE, hE p • envBasis eE p := by rfl

/-- System–environment interaction Hamiltonian
$H_{SE} = \sum_{\alpha, p} v^{\alpha p} F_\alpha \otimes E_p$. -/
def interactionHamiltonian (F : Option ι₀ → H →ₗ[ℂ] H) (eE : OrthonormalBasis ιE ℂ H_E)
    (v : ι₀ → ιE × ιE → ℂ) : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E) :=
  ∑ α : ι₀, ∑ p : ιE × ιE, v α p • TensorProduct.map (F (some α)) (envBasis eE p)

theorem interactionHamiltonian_def (F : Option ι₀ → H →ₗ[ℂ] H) (eE : OrthonormalBasis ιE ℂ H_E)
    (v : ι₀ → ιE × ιE → ℂ) :
    interactionHamiltonian F eE v =
      ∑ α : ι₀, ∑ p : ιE × ιE, v α p • TensorProduct.map (F (some α)) (envBasis eE p) := by rfl

/-- Total bipartite Hamiltonian $K = H_S \otimes \mathbbm{1}_E + \mathbbm{1} \otimes H_E + H_{SE}$
on $\mathcal{H} \otimes \mathcal{H}_E$. -/
def totalHamiltonian (F : Option ι₀ → H →ₗ[ℂ] H) (eE : OrthonormalBasis ιE ℂ H_E)
    (h : ι₀ → ℝ) (hE : ιE × ιE → ℂ) (v : ι₀ → ιE × ιE → ℂ) :
    (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E) :=
  TensorProduct.map (systemHamiltonian F h) 1 + TensorProduct.map 1 (envHamiltonian eE hE) +
    interactionHamiltonian F eE v

theorem totalHamiltonian_def (F : Option ι₀ → H →ₗ[ℂ] H) (eE : OrthonormalBasis ιE ℂ H_E)
    (h : ι₀ → ℝ) (hE : ιE × ιE → ℂ) (v : ι₀ → ιE × ιE → ℂ) :
    totalHamiltonian F eE h hE v =
      TensorProduct.map (systemHamiltonian F h) 1 + TensorProduct.map 1 (envHamiltonian eE hE) +
        interactionHamiltonian F eE v := by rfl

end HamiltonianDefs

/-- Under the self-adjointness symmetry $v^{\alpha, p} = \overline{v^{\alpha, p^{\mathrm{swap}}}}$,
every diagonal coupling $v^{\alpha, (i, i)}$ (in particular $v^{\alpha, (i_0, i_0)}$) is real. -/
theorem im_interaction_diag_eq_zero {ι₀ ιE : Type*} {v : ι₀ → ιE × ιE → ℂ}
    (hv : ∀ (α : ι₀) (p : ιE × ιE), v α p = star (v α p.swap)) (α : ι₀) (i : ιE) :
    (v α (i, i)).im = 0 := by
  have him : (v α (i, i)).im = -(v α (i, i)).im := by
    simpa [Complex.star_def] using congrArg Complex.im (hv α (i, i))
  linarith

section HamiltonianProps
variable {H H_E ι₀ ιE : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]

private lemma finrank_pos_of_option_basis {F : Option ι₀ → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) : 0 < Module.finrank ℂ H := by
  have _ : Fintype (Option ι₀) := FiniteDimensional.fintypeBasisIndex hF.toBasis
  have hcard := ((isHSOrthonormalBasis_iff_card F).mp hF).2
  have hpos : 0 < Fintype.card (Option ι₀) := Fintype.card_pos
  rw [hcard] at hpos
  exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos

private lemma trace_some_eq_zero {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsHSOrthonormalBasis F)
    (hF0 : F none = ((Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹) • (1 : H →ₗ[ℂ] H)) (α : ι₀) :
    (F (some α)).trace ℂ H = 0 := by
  have hN : 0 < Module.finrank ℂ H := finrank_pos_of_option_basis hF
  have horth : hsInner (F none) (F (some α)) = 0 := hF.1.2 (by simp)
  rw [hF0, hsInner_smul_left, hsInner_one_left] at horth
  have hinv : star ((Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹) ≠ 0 := by
    have hsqrt : (Real.sqrt (Module.finrank ℂ H) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
    exact star_ne_zero.mpr (inv_ne_zero hsqrt)
  exact (mul_eq_zero.mp horth).resolve_left hinv

private lemma star_tensorMap (A : H →ₗ[ℂ] H) (B : H_E →ₗ[ℂ] H_E) :
    star (TensorProduct.map A B) = TensorProduct.map (star A) (star B) := by
  rw [← tensorOpEquiv_tmul, ← map_star, TensorProduct.star_tmul, tensorOpEquiv_tmul]

private lemma hsInner_tensorMap (A₁ A₂ : H →ₗ[ℂ] H) (B₁ B₂ : H_E →ₗ[ℂ] H_E) :
    hsInner (TensorProduct.map A₁ B₁) (TensorProduct.map A₂ B₂) =
      hsInner A₁ A₂ * hsInner B₁ B₂ := by
  rw [hsInner_def, star_tensorMap, ← TensorProduct.map_comp, trace_tensorOpEquiv_tmul]
  rfl

/-- Every `systemHamiltonian F h` in a Hermitian adapted basis is self-adjoint and trace-free
($H_S \in \mathsf{B}_0(\mathcal{H})$). -/
theorem systemHamiltonian_mem_tracelessHermitianSubspace [Fintype ι₀]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsHSOrthonormalBasis F)
    (hF0 : F none = ((Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹) • (1 : H →ₗ[ℂ] H))
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (h : ι₀ → ℝ) :
    systemHamiltonian F h ∈ tracelessHermitianSubspace H := by
  rw [mem_tracelessHermitianSubspace_iff, systemHamiltonian_def]
  refine ⟨?_, ?_⟩
  · rw [IsSelfAdjoint, star_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [star_smul, Complex.star_def, Complex.conj_ofReal, (hFsa α).star_eq]
  · simp [map_sum, trace_some_eq_zero hF hF0]

/-- The interaction Hamiltonian `interactionHamiltonian F eE v` is self-adjoint if and only if
$v^{\alpha, p} = \overline{v^{\alpha, p^{\mathrm{swap}}}}$ for all $\alpha$ and $p$. -/
theorem isSelfAdjoint_interactionHamiltonian_iff [Fintype ι₀] [Fintype ιE]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsHSOrthonormalBasis F)
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α)))
    (eE : OrthonormalBasis ιE ℂ H_E) (v : ι₀ → ιE × ιE → ℂ) :
    IsSelfAdjoint (interactionHamiltonian F eE v) ↔
      ∀ (α : ι₀) (p : ιE × ιE), v α p = star (v α p.swap) := by
  classical
  have hstar : star (interactionHamiltonian F eE v) =
      ∑ α : ι₀, ∑ p : ιE × ιE,
        star (v α p.swap) • TensorProduct.map (F (some α)) (envBasis eE p) := by
    rw [interactionHamiltonian_def, star_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [star_sum]
    simp_rw [star_smul, star_tensorMap, (hFsa α).star_eq, ← envBasis_swap]
    exact Fintype.sum_equiv (Equiv.prodComm ιE ιE) _ _ fun p ↦ by simp
  have hcoeff (w : ι₀ → ιE × ιE → ℂ) (α : ι₀) (p : ιE × ιE) :
      hsInner (TensorProduct.map (F (some α)) (envBasis eE p))
        (∑ β : ι₀, ∑ q : ιE × ιE, w β q • TensorProduct.map (F (some β)) (envBasis eE q)) =
        w α p := by
    rw [hsInner_sum_right]
    simp_rw [hsInner_sum_right, hsInner_smul_right, hsInner_tensorMap,
      (isHSOrthonormal_iff_ite F).mp hF.1,
      (isHSOrthonormal_iff_ite (envBasis eE)).mp (isHSOrthonormalBasis_envBasis eE).1]
    rw [Finset.sum_eq_single α]
    · rw [Finset.sum_eq_single p]
      · simp
      · intro q _ hqp; simp [hqp.symm]
      · intro hp; exact False.elim (hp (Finset.mem_univ p))
    · intro β _ hβα
      exact Finset.sum_eq_zero fun q _ ↦ by simp [hβα.symm]
    · intro hα; exact False.elim (hα (Finset.mem_univ α))
  constructor
  · intro hsa α p
    have heq : star (interactionHamiltonian F eE v) = interactionHamiltonian F eE v := hsa.star_eq
    have hpair := congrArg (hsInner (TensorProduct.map (F (some α)) (envBasis eE p))) heq
    rw [hstar, hcoeff, interactionHamiltonian_def, hcoeff] at hpair
    exact hpair.symm
  · intro hv
    rw [IsSelfAdjoint, hstar, interactionHamiltonian_def]
    refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    rw [← hv α p]

/-- When $H_E \in \mathsf{B}_0(\mathcal{H}_E)$ and
$v^{\alpha,p} = \overline{v^{\alpha,p^{\mathrm{swap}}}}$, the total Hamiltonian
`totalHamiltonian F eE h hE v` lies in $\mathsf{B}_0(\mathcal{H} \otimes \mathcal{H}_E)$. -/
theorem totalHamiltonian_mem_tracelessHermitianSubspace [Fintype ι₀] [Fintype ιE]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsHSOrthonormalBasis F)
    (hF0 : F none = ((Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹) • (1 : H →ₗ[ℂ] H))
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (eE : OrthonormalBasis ιE ℂ H_E)
    (h : ι₀ → ℝ) {hE : ιE × ιE → ℂ} (hhE : envHamiltonian eE hE ∈ tracelessHermitianSubspace H_E)
    {v : ι₀ → ιE × ιE → ℂ} (hv : ∀ α p, v α p = star (v α p.swap)) :
    totalHamiltonian F eE h hE v ∈ tracelessHermitianSubspace (H ⊗[ℂ] H_E) := by
  have hS := (mem_tracelessHermitianSubspace_iff _).mp
    (systemHamiltonian_mem_tracelessHermitianSubspace hF hF0 hFsa h)
  have hEnv := (mem_tracelessHermitianSubspace_iff _).mp hhE
  have hInt : IsSelfAdjoint (interactionHamiltonian F eE v) :=
    (isSelfAdjoint_interactionHamiltonian_iff hF hFsa eE v).mpr hv
  have h1 : IsSelfAdjoint (TensorProduct.map (systemHamiltonian F h) (1 : H_E →ₗ[ℂ] H_E)) := by
    rw [IsSelfAdjoint, star_tensorMap, hS.1.star_eq, star_one]
  have h2 : IsSelfAdjoint (TensorProduct.map (1 : H →ₗ[ℂ] H) (envHamiltonian eE hE)) := by
    rw [IsSelfAdjoint, star_tensorMap, star_one, hEnv.1.star_eq]
  rw [mem_tracelessHermitianSubspace_iff, totalHamiltonian_def]
  refine ⟨(h1.add h2).add hInt, ?_⟩
  simp [map_add, interactionHamiltonian_def, map_sum, trace_tensorOpEquiv_tmul,
    hS.2, hEnv.2, trace_some_eq_zero hF hF0]

/-- Product Hilbert–Schmidt basis theorem and total Hamiltonian decomposition: every trace-zero
self-adjoint bipartite Hamiltonian $K \in \mathsf{B}_0(\mathcal{H} \otimes \mathcal{H}_E)$ on
nontrivial spaces decomposes as `totalHamiltonian F eE h hE v` with
$H_E \in \mathsf{B}_0(\mathcal{H}_E)$, $v^{\alpha,p} = \overline{v^{\alpha,p^{\mathrm{swap}}}}$,
and $\mathrm{Tr}_E(H_{SE}) = 0$. -/
theorem exists_totalHamiltonian_eq [Fintype ι₀] [Fintype ιE] [Nontrivial H] [Nontrivial H_E]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsHSOrthonormalBasis F)
    (hF0 : F none = ((Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹) • (1 : H →ₗ[ℂ] H))
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (eE : OrthonormalBasis ιE ℂ H_E)
    {K : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} (hK : K ∈ tracelessHermitianSubspace (H ⊗[ℂ] H_E)) :
    ∃ (h : ι₀ → ℝ) (hE : ιE × ιE → ℂ) (v : ι₀ → ιE × ιE → ℂ),
      envHamiltonian eE hE ∈ tracelessHermitianSubspace H_E ∧
      (∀ α p, v α p = star (v α p.swap)) ∧
      partialTraceTwo (interactionHamiltonian F eE v) = 0 ∧
      K = totalHamiltonian F eE h hE v := by
  classical
  have hK' := (mem_tracelessHermitianSubspace_iff K).mp hK
  let P : Option ι₀ × (ιE × ιE) → (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E) :=
    fun q ↦ TensorProduct.map (F q.1) (envBasis eE q.2)
  have hP : IsHSOrthonormalBasis P := by
    have hcard : Fintype.card (Option ι₀ × (ιE × ιE)) =
        Module.finrank ℂ (H ⊗[ℂ] H_E) ^ 2 := by
      rw [Fintype.card_prod, ((isHSOrthonormalBasis_iff_card F).mp hF).2,
        ((isHSOrthonormalBasis_iff_card (envBasis eE)).mp (isHSOrthonormalBasis_envBasis eE)).2,
        Module.finrank_tensorProduct]
      ring
    refine (isHSOrthonormalBasis_iff_card P).mpr ⟨(isHSOrthonormal_iff_ite P).mpr fun q₁ q₂ ↦ ?_,
      hcard⟩
    rw [hsInner_tensorMap, (isHSOrthonormal_iff_ite F).mp hF.1,
      (isHSOrthonormal_iff_ite (envBasis eE)).mp (isHSOrthonormalBasis_envBasis eE).1]
    by_cases h1 : q₁.1 = q₂.1 <;> by_cases h2 : q₁.2 = q₂.2 <;> simp [Prod.ext_iff, h1, h2]
  have hKsum : K = ∑ a : Option ι₀, ∑ p : ιE × ιE, hsInner (P (a, p)) K • P (a, p) := by
    simpa [Fintype.sum_prod_type] using (hs_sum_repr hP K).symm
  have hNpos : 0 < Module.finrank ℂ H := Module.finrank_pos
  have hMpos : 0 < Module.finrank ℂ H_E := Module.finrank_pos
  have hF0sa : IsSelfAdjoint (F none) := by
    rw [hF0, IsSelfAdjoint, star_smul, star_one, Complex.star_def, Complex.conj_inv,
      Complex.conj_ofReal]
  have hPswap (a : Option ι₀) (hsa : IsSelfAdjoint (F a)) (p : ιE × ιE) :
      star (P (a, p)) = P (a, p.swap) := by
    dsimp [P]; rw [star_tensorMap, hsa.star_eq, envBasis_swap]
  have hcsa (a : Option ι₀) (hsa : IsSelfAdjoint (F a)) (p : ιE × ιE) :
      hsInner (P (a, p)) K = star (hsInner (P (a, p.swap)) K) := by
    calc hsInner (P (a, p)) K
        = (star (P (a, p)) * star K).trace ℂ (H ⊗[ℂ] H_E) := by
          rw [hK'.1.star_eq, hsInner_def]; rfl
      _ = (star K * star (P (a, p))).trace ℂ (H ⊗[ℂ] H_E) := by rw [LinearMap.trace_mul_comm]
      _ = hsInner K (P (a, p.swap)) := by rw [hPswap a hsa p, hsInner_def]; rfl
      _ = star (hsInner (P (a, p.swap)) K) := (hsInner_conj_symm _ _).symm
  let sN : ℂ := (Real.sqrt (Module.finrank ℂ H) : ℂ)
  let hE : ιE × ιE → ℂ := fun p ↦ sN⁻¹ * hsInner (P (none, p)) K
  let h : ι₀ → ℝ := fun α ↦
    (∑ i : ιE, (hsInner (P (some α, (i, i))) K).re) / (Module.finrank ℂ H_E : ℝ)
  let v : ι₀ → ιE × ιE → ℂ := fun α p ↦
    hsInner (P (some α, p)) K - if p.1 = p.2 then (h α : ℂ) else 0
  have hMcard : Fintype.card ιE = Module.finrank ℂ H_E :=
    (Module.finrank_eq_card_basis eE.toBasis).symm
  have hK_eq : K = totalHamiltonian F eE h hE v := by
    rw [hKsum, Fintype.sum_option, totalHamiltonian_def, systemHamiltonian_def,
      envHamiltonian_def, interactionHamiltonian_def]
    have hnone : ∑ p : ιE × ιE, hsInner (P (none, p)) K • P (none, p) =
        TensorProduct.map 1 (∑ p : ιE × ιE, hE p • envBasis eE p) := by
      have h1 : ∀ p, hsInner (P (none, p)) K • P (none, p) =
          TensorProduct.map 1 (hE p • envBasis eE p) := fun p ↦ by
        dsimp [P, hE, sN]
        rw [hF0, TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul, mul_comm]
      simp_rw [h1]
      refine TensorProduct.ext' fun x y ↦ ?_
      simp [LinearMap.sum_apply, TensorProduct.tmul_sum]
    have hsome : ∑ α : ι₀, ∑ p : ιE × ιE, hsInner (P (some α, p)) K • P (some α, p) =
        TensorProduct.map (∑ α : ι₀, (h α : ℂ) • F (some α)) 1 +
          ∑ α : ι₀, ∑ p : ιE × ιE, v α p • P (some α, p) := by
      have h1E : (1 : H_E →ₗ[ℂ] H_E) = ∑ p : ιE × ιE,
          (if p.1 = p.2 then (1 : ℂ) else 0) • envBasis eE p := by
        rw [← sum_matrixUnitOp_diag eE, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · simp [envBasis_def]
        · intro j _ hji; simp [hji.symm]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      have hmapS : TensorProduct.map (∑ α : ι₀, (h α : ℂ) • F (some α)) (1 : H_E →ₗ[ℂ] H_E) =
          ∑ α : ι₀, ∑ p : ιE × ιE, (if p.1 = p.2 then (h α : ℂ) else 0) • P (some α, p) := by
        rw [h1E]
        refine TensorProduct.ext' fun x y ↦ ?_
        simp only [P, LinearMap.sum_apply, LinearMap.smul_apply, TensorProduct.map_tmul,
          TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul,
          TensorProduct.tmul_smul, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hp : p.1 = p.2 <;> simp [hp, smul_smul]
      rw [hmapS, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp [v]
      rw [← add_smul]
      congr 1; ring
    rw [hnone, hsome]; abel
  have hv : ∀ α p, v α p = star (v α p.swap) := fun α p ↦ by
    dsimp [v]
    rw [hcsa (some α) (hFsa α) p, Complex.star_def, map_sub, ← Complex.star_def]
    by_cases hp : p.1 = p.2
    · simp only [hp, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
    · have hp' : ¬ p.2 = p.1 := fun heq ↦ hp heq.symm
      simp only [hp, hp', ↓reduceIte, star_zero]
  have hpt : partialTraceTwo (interactionHamiltonian F eE v) = 0 := by
    rw [interactionHamiltonian_def, map_sum]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [map_sum]
    simp_rw [map_smul, partialTraceTwo_tensorMap, envBasis_def, trace_matrixUnitOp_ite,
      smul_smul, ← Finset.sum_smul]
    have hsum0 : ∑ p : ιE × ιE, v α p * (if p.1 = p.2 then (1 : ℂ) else 0) = 0 := by
      rw [Fintype.sum_prod_type]
      have hrow (i : ιE) :
          ∑ j : ιE, v α (i, j) * (if i = j then (1 : ℂ) else 0) = v α (i, i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji.symm]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      simp_rw [hrow]
      have hdiag_v (i : ιE) : v α (i, i) = hsInner (P (some α, (i, i))) K - (h α : ℂ) := by
        simp [v]
      simp_rw [hdiag_v]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hMcard, nsmul_eq_mul]
      have him0 (i : ιE) : (hsInner (P (some α, (i, i))) K).im = 0 := by
        have hdiag := hcsa (some α) (hFsa α) (i, i)
        have him' : (hsInner (P (some α, (i, i))) K).im =
            -(hsInner (P (some α, (i, i))) K).im := by
          simpa [Complex.star_def] using congrArg Complex.im hdiag
        linarith
      have hreal : ∑ i : ιE, hsInner (P (some α, (i, i))) K =
          ((∑ i : ιE, (hsInner (P (some α, (i, i))) K).re : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hre_im := Complex.re_add_im (hsInner (P (some α, (i, i))) K)
        rw [him0 i, Complex.ofReal_zero, zero_mul, add_zero] at hre_im
        exact hre_im.symm
      rw [hreal]
      dsimp [h]
      have hMne : (Module.finrank ℂ H_E : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
      push_cast
      field_simp
      ring
    rw [hsum0, zero_smul]
  have hhE : envHamiltonian eE hE ∈ tracelessHermitianSubspace H_E := by
    rw [mem_tracelessHermitianSubspace_iff]
    refine ⟨?_, ?_⟩
    · rw [IsSelfAdjoint, envHamiltonian_def, star_sum]
      simp_rw [star_smul, ← envBasis_swap]
      calc ∑ p : ιE × ιE, (starRingEnd ℂ) (hE p) • envBasis eE p.swap
          = ∑ p : ιE × ιE, (starRingEnd ℂ) (hE p.swap) • envBasis eE p :=
            Fintype.sum_equiv (Equiv.prodComm ιE ιE) _ _ fun p ↦ by simp
        _ = envHamiltonian eE hE := by
            rw [envHamiltonian_def]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            have hconj : (starRingEnd ℂ) (hE p.swap) = hE p := by
              dsimp [hE, sN]
              rw [map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.star_def,
                ← hcsa none hF0sa p]
            rw [hconj]
    · have htrK : K.trace ℂ (H ⊗[ℂ] H_E) = 0 := hK'.2
      rw [hK_eq, totalHamiltonian_def, map_add, map_add, trace_tensorOpEquiv_tmul,
        trace_tensorOpEquiv_tmul] at htrK
      have hS := (mem_tracelessHermitianSubspace_iff _).mp
        (systemHamiltonian_mem_tracelessHermitianSubspace hF hF0 hFsa h)
      have htrInt : (interactionHamiltonian F eE v).trace ℂ (H ⊗[ℂ] H_E) = 0 := by
        rw [← trace_partialTraceTwo, hpt, map_zero]
      have htr1 : (1 : H →ₗ[ℂ] H).trace ℂ H = (Module.finrank ℂ H : ℂ) := by
        simp [Module.End.one_eq_id]
      rw [hS.2, zero_mul, zero_add, htrInt, add_zero, htr1] at htrK
      exact (mul_eq_zero.mp htrK).resolve_left (Nat.cast_ne_zero.mpr hNpos.ne')
  exact ⟨h, hE, v, hhE, hv, hpt, hK_eq⟩

end HamiltonianProps

/-! ### 3. Schrödinger time derivatives and second-order Peano Taylor expansion -/

section CommutatorDefs
variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- Operator commutator $[A, B] = A B - B A$ on `M →ₗ[ℂ] M`. -/
def opCommutator (A B : M →ₗ[ℂ] M) : M →ₗ[ℂ] M := A ∘ₗ B - B ∘ₗ A

theorem opCommutator_def (A B : M →ₗ[ℂ] M) : opCommutator A B = A ∘ₗ B - B ∘ₗ A := by rfl

@[simp, grind =] theorem opCommutator_apply (A B : M →ₗ[ℂ] M) (v : M) :
    opCommutator A B v = A (B v) - B (A v) := by rfl

end CommutatorDefs

section SchrodingerTaylor

private lemma peano_taylor_secondOrder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f f' : ℝ → E} {f''₀ : E} (hf : ∀ᶠ s in 𝓝 (0 : ℝ), HasDerivAt f (f' s) s)
    (hf'' : HasDerivAt f' f''₀ 0) :
    (fun t : ℝ ↦ f t - (f 0 + t • f' 0 + (t ^ 2 / 2) • f''₀)) =o[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
  rcases Metric.eventually_nhds_iff.mp hf with ⟨δ, hδ, hball⟩
  let s := Set.Ioo (-δ) δ
  have hs_nhds : s ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) (by linarith)
  have hnhds : 𝓝[s] (0 : ℝ) = 𝓝 0 := nhdsWithin_eq_nhds.mpr hs_nhds
  let R : ℝ → E := fun t ↦ f t - (f 0 + t • f' 0 + (t ^ 2 / 2) • f''₀)
  let R' : ℝ → E := fun t ↦ f' t - (f' 0 + t • f''₀)
  have hR_deriv : ∀ t ∈ s, HasDerivWithinAt R (R' t) s t := by
    intro t ht
    have hdist : dist t 0 < δ := by
      rw [Real.dist_0_eq_abs, abs_lt]; exact ht
    have hd1 : HasDerivAt (fun u : ℝ ↦ f 0 + u • f' 0) (f' 0) t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const (f' 0)).const_add (f 0)
    have hd2 : HasDerivAt (fun u : ℝ ↦ (u ^ 2 / 2) • f''₀) (t • f''₀) t := by
      have hp : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      exact hp.smul_const f''₀
    exact ((hball hdist).sub (hd1.add hd2)).hasDerivWithinAt
  have hR'_o : R' =o[𝓝[s] 0] (fun t : ℝ ↦ (t - 0) ^ 1) := by
    rw [hnhds]
    have ho := hasDerivAt_iff_isLittleO.mp hf''
    simpa only [R', sub_zero, pow_one, sub_sub] using ho
  have hpeano := (convex_Ioo (-δ) δ).isLittleO_pow_succ_real
    (show (0 : ℝ) ∈ s from ⟨by linarith, hδ⟩) hR_deriv hR'_o
  rw [hnhds] at hpeano
  have hR0 : R 0 = 0 := by simp [R]
  simpa only [R, hR0, sub_zero] using hpeano

section OpenSystemDerivs
variable {H H_E : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]

/-- First-order reduced evolution superoperator at $t = 0$:
$\mathcal{V}'_0(\rho_0) = -\mathsf{i}\,\mathrm{Tr}_E [K_0, \rho_0 \otimes \rho_E]$. -/
def reducedFirstDerivOp (K₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) (ρE : H_E →ₗ[ℂ] H_E) :
    (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) where
  toFun ρ₀ := -(Complex.I • partialTraceTwo (opCommutator K₀ (TensorProduct.map ρ₀ ρE)))
  map_add' _ _ := by
    simp only [opCommutator_def, TensorProduct.map_add_left, LinearMap.comp_add,
      LinearMap.add_comp, map_add, map_sub]
    module
  map_smul' c _ := by
    simp only [opCommutator_def, TensorProduct.map_smul_left, LinearMap.comp_smul,
      LinearMap.smul_comp, map_sub, map_smul, RingHom.id_apply]
    module

theorem reducedFirstDerivOp_def (K₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E))
    (ρE : H_E →ₗ[ℂ] H_E) (ρ₀ : H →ₗ[ℂ] H) :
    reducedFirstDerivOp K₀ ρE ρ₀ =
      -(Complex.I • partialTraceTwo (opCommutator K₀ (TensorProduct.map ρ₀ ρE))) := by rfl

@[simp, grind =] theorem reducedFirstDerivOp_apply (K₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E))
    (ρE : H_E →ₗ[ℂ] H_E) (ρ₀ : H →ₗ[ℂ] H) :
    reducedFirstDerivOp K₀ ρE ρ₀ =
      -(Complex.I • partialTraceTwo (opCommutator K₀ (TensorProduct.map ρ₀ ρE))) := by rfl

/-- Second-order reduced evolution superoperator at $t = 0$:
$\mathcal{V}''_0(\rho_0) = -\mathsf{i}\,\mathrm{Tr}_E [K'_0, \rho_0 \otimes \rho_E] -
\mathrm{Tr}_E [K_0, [K_0, \rho_0 \otimes \rho_E]]$. -/
def reducedSecondDerivOp (K₀ K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) (ρE : H_E →ₗ[ℂ] H_E) :
    (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) where
  toFun ρ₀ :=
    -(Complex.I • partialTraceTwo (opCommutator K'₀ (TensorProduct.map ρ₀ ρE))) -
      partialTraceTwo (opCommutator K₀ (opCommutator K₀ (TensorProduct.map ρ₀ ρE)))
  map_add' _ _ := by
    simp only [opCommutator_def, TensorProduct.map_add_left, LinearMap.comp_add,
      LinearMap.add_comp, LinearMap.comp_sub, LinearMap.sub_comp, map_add, map_sub]
    module
  map_smul' c _ := by
    simp only [opCommutator_def, TensorProduct.map_smul_left, LinearMap.comp_smul,
      LinearMap.smul_comp, LinearMap.comp_sub, LinearMap.sub_comp, map_sub, map_smul,
      RingHom.id_apply]
    module

theorem reducedSecondDerivOp_def (K₀ K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E))
    (ρE : H_E →ₗ[ℂ] H_E) (ρ₀ : H →ₗ[ℂ] H) :
    reducedSecondDerivOp K₀ K'₀ ρE ρ₀ =
      -(Complex.I • partialTraceTwo (opCommutator K'₀ (TensorProduct.map ρ₀ ρE))) -
        partialTraceTwo (opCommutator K₀ (opCommutator K₀ (TensorProduct.map ρ₀ ρE))) := by rfl

@[simp, grind =] theorem reducedSecondDerivOp_apply (K₀ K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E))
    (ρE : H_E →ₗ[ℂ] H_E) (ρ₀ : H →ₗ[ℂ] H) :
    reducedSecondDerivOp K₀ K'₀ ρE ρ₀ =
      -(Complex.I • partialTraceTwo (opCommutator K'₀ (TensorProduct.map ρ₀ ρE))) -
        partialTraceTwo (opCommutator K₀ (opCommutator K₀ (TensorProduct.map ρ₀ ρE))) := by rfl

/-- Zeroth-order GKS matrix $g_0 = G(\mathrm{id})$ of the open-system evolution at $t = 0$. -/
def gksZeroOrder {α : Type*} (F : α → H →ₗ[ℂ] H) : Matrix α α ℂ :=
  gksMatrix F LinearMap.id

theorem gksZeroOrder_def {α : Type*} (F : α → H →ₗ[ℂ] H) :
    gksZeroOrder F = gksMatrix F LinearMap.id := by rfl

/-- First-order GKS matrix coefficient $g_1 = G(\mathcal{V}'_0)$. -/
def gksFirstOrder {α : Type*} (F : α → H →ₗ[ℂ] H)
    (K₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) (ρE : H_E →ₗ[ℂ] H_E) : Matrix α α ℂ :=
  gksMatrix F (reducedFirstDerivOp K₀ ρE)

theorem gksFirstOrder_def {α : Type*} (F : α → H →ₗ[ℂ] H)
    (K₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) (ρE : H_E →ₗ[ℂ] H_E) :
    gksFirstOrder F K₀ ρE = gksMatrix F (reducedFirstDerivOp K₀ ρE) := by rfl

/-- Second-order GKS matrix coefficient $g_2 = \frac{1}{2} G(\mathcal{V}''_0)$. -/
def gksSecondOrder {α : Type*} (F : α → H →ₗ[ℂ] H)
    (K₀ K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) (ρE : H_E →ₗ[ℂ] H_E) : Matrix α α ℂ :=
  (2⁻¹ : ℂ) • gksMatrix F (reducedSecondDerivOp K₀ K'₀ ρE)

theorem gksSecondOrder_def {α : Type*} (F : α → H →ₗ[ℂ] H)
    (K₀ K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) (ρE : H_E →ₗ[ℂ] H_E) :
    gksSecondOrder F K₀ K'₀ ρE = (2⁻¹ : ℂ) • gksMatrix F (reducedSecondDerivOp K₀ K'₀ ρE) := by
  rfl

private lemma hsInner_partialTraceTwo_right (X : H →ₗ[ℂ] H)
    (Z : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) :
    hsInner X (partialTraceTwo Z) = hsInner (TensorProduct.map X 1) Z := by
  induction Z using forall_bipartite_of_tensorMap with
  | htmul A B =>
    rw [partialTraceTwo_tensorMap, hsInner_smul_right, hsInner_tensorMap, hsInner_one_left,
      mul_comm]
  | hadd Z₁ Z₂ h₁ h₂ =>
    rw [map_add, hsInner_add_right, hsInner_add_right, h₁, h₂]

private lemma HasOpDerivAt.partialTraceTwo
    {W : ℝ → (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} {W' : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} {t : ℝ}
    (hW : HasOpDerivAt W W' t) :
    HasOpDerivAt (fun s ↦ Papers.arxiv_2408_03086.partialTraceTwo (W s))
      (Papers.arxiv_2408_03086.partialTraceTwo W') t := by
  rw [hasOpDerivAt_iff] at hW ⊢
  intro X
  simpa only [hsInner_partialTraceTwo_right] using hW (TensorProduct.map X 1)

private lemma hasOpDerivAt_conj_schrodinger
    {U K : ℝ → (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} {t : ℝ}
    (hKsa : IsSelfAdjoint (K t))
    (hU : HasOpDerivAt U (-(Complex.I • (K t ∘ₗ U t))) t)
    (A : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) :
    HasOpDerivAt (fun s ↦ U s ∘ₗ A ∘ₗ star (U s))
      (-(Complex.I • opCommutator (K t) (U t ∘ₗ A ∘ₗ star (U t)))) t := by
  have hleft : HasOpDerivAt (fun s ↦ U s ∘ₗ A) (-(Complex.I • (K t ∘ₗ U t)) ∘ₗ A) t := by
    simpa using hU.comp (HasOpDerivAt.const A t)
  have hstar_val : star (-(Complex.I • (K t ∘ₗ U t))) = Complex.I • (star (U t) ∘ₗ K t) := by
    change star (-(Complex.I • (K t * U t))) = Complex.I • (star (U t) * K t)
    rw [star_neg, star_smul, star_mul, hKsa.star_eq, Complex.star_def, Complex.conj_I,
      neg_smul, neg_neg]
  have hright : HasOpDerivAt (fun s ↦ star (U s)) (Complex.I • (star (U t) ∘ₗ K t)) t :=
    hstar_val ▸ hU.starOp
  have hprod := hleft.comp hright
  have heq : (-(Complex.I • (K t ∘ₗ U t)) ∘ₗ A) ∘ₗ star (U t) +
      (U t ∘ₗ A) ∘ₗ (Complex.I • (star (U t) ∘ₗ K t)) =
      -(Complex.I • opCommutator (K t) (U t ∘ₗ A ∘ₗ star (U t))) := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [opCommutator_def, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
    module
  exact heq ▸ hprod

/-- Time derivative of the reduced open-system state under Schrödinger evolution
$\frac{d}{dt} U(t) = -\mathsf{i} K(t) U(t)$:
$\frac{d}{dt} \rho(t) = -\mathsf{i}\,\mathrm{Tr}_E [K(t), U(t)(\rho_0 \otimes \rho_E) U(t)^*]$. -/
theorem hasOpDerivAt_openSystemEvolutionOp
    {U K : ℝ → (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} {t : ℝ}
    (hKsa : IsSelfAdjoint (K t))
    (hU : HasOpDerivAt U (-(Complex.I • (K t ∘ₗ U t))) t)
    (ρE : H_E →ₗ[ℂ] H_E) (ρ₀ : H →ₗ[ℂ] H) :
    HasOpDerivAt (fun s ↦ openSystemEvolutionOp (U s) ρE ρ₀)
      (-(Complex.I • partialTraceTwo
        (opCommutator (K t) (U t ∘ₗ TensorProduct.map ρ₀ ρE ∘ₗ star (U t))))) t := by
  have hd := (hasOpDerivAt_conj_schrodinger hKsa hU
    (TensorProduct.map ρ₀ ρE)).partialTraceTwo
  have hval : partialTraceTwo (-(Complex.I • opCommutator (K t)
      (U t ∘ₗ TensorProduct.map ρ₀ ρE ∘ₗ star (U t)))) =
      -(Complex.I • partialTraceTwo
        (opCommutator (K t) (U t ∘ₗ TensorProduct.map ρ₀ ρE ∘ₗ star (U t)))) := by
    rw [map_neg, map_smul]
  exact hval ▸ hd

/-- Initial first derivative of the reduced state at $t = 0$ when $U(0) = 1$:
$\rho'(0) = \mathcal{V}'_0(\rho_0) = -\mathsf{i}\,\mathrm{Tr}_E [K(0), \rho_0 \otimes \rho_E]$. -/
theorem hasOpDerivAt_openSystemEvolutionOp_zero
    {U K : ℝ → (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)}
    (hU0 : U 0 = 1) (hKsa : IsSelfAdjoint (K 0))
    (hU : HasOpDerivAt U (-(Complex.I • (K 0 ∘ₗ U 0))) 0)
    (ρE : H_E →ₗ[ℂ] H_E) (ρ₀ : H →ₗ[ℂ] H) :
    HasOpDerivAt (fun s ↦ openSystemEvolutionOp (U s) ρE ρ₀)
      (reducedFirstDerivOp (K 0) ρE ρ₀) 0 := by
  have hd := hasOpDerivAt_openSystemEvolutionOp hKsa hU ρE ρ₀
  have h0 : U 0 ∘ₗ TensorProduct.map ρ₀ ρE ∘ₗ star (U 0) = TensorProduct.map ρ₀ ρE := by
    rw [hU0, star_one, Module.End.one_eq_id, LinearMap.id_comp, LinearMap.comp_id]
  simpa only [h0, reducedFirstDerivOp_apply] using hd

/-- Second derivative of the reduced state at $t = 0$: differentiating
$-\mathsf{i}\,\mathrm{Tr}_E [K(t), U(t)(\rho_0 \otimes \rho_E) U(t)^*]$ at $t = 0$ yields
`reducedSecondDerivOp (K 0) K'₀ ρE ρ₀`. -/
theorem hasOpDerivAt_reducedSecondDeriv_zero
    {U K : ℝ → (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} {K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)}
    (hU0 : U 0 = 1) (hKsa : IsSelfAdjoint (K 0))
    (hU : HasOpDerivAt U (-(Complex.I • (K 0 ∘ₗ U 0))) 0)
    (hK' : HasOpDerivAt K K'₀ 0)
    (ρE : H_E →ₗ[ℂ] H_E) (ρ₀ : H →ₗ[ℂ] H) :
    HasOpDerivAt
      (fun t ↦ -(Complex.I • partialTraceTwo
        (opCommutator (K t) (U t ∘ₗ TensorProduct.map ρ₀ ρE ∘ₗ star (U t)))))
      (reducedSecondDerivOp (K 0) K'₀ ρE ρ₀) 0 := by
  let W : ℝ → (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E) :=
    fun t ↦ U t ∘ₗ TensorProduct.map ρ₀ ρE ∘ₗ star (U t)
  have hW0 : W 0 = TensorProduct.map ρ₀ ρE := by
    dsimp [W]; rw [hU0, star_one, Module.End.one_eq_id, LinearMap.id_comp, LinearMap.comp_id]
  have hW' : HasOpDerivAt W (-(Complex.I • opCommutator (K 0) (W 0))) 0 :=
    hasOpDerivAt_conj_schrodinger hKsa hU (TensorProduct.map ρ₀ ρE)
  have hcomm : HasOpDerivAt (fun t ↦ opCommutator (K t) (W t))
      (opCommutator K'₀ (W 0) +
        opCommutator (K 0) (-(Complex.I • opCommutator (K 0) (W 0)))) 0 := by
    have h1 := hK'.comp hW'
    have h2 := hW'.comp hK'
    have hsub := h1.sub h2
    have heq : (K'₀ ∘ₗ W 0 + K 0 ∘ₗ (-(Complex.I • opCommutator (K 0) (W 0)))) -
        (-(Complex.I • opCommutator (K 0) (W 0)) ∘ₗ K 0 + W 0 ∘ₗ K'₀) =
        opCommutator K'₀ (W 0) +
          opCommutator (K 0) (-(Complex.I • opCommutator (K 0) (W 0))) := by
      refine LinearMap.ext fun v ↦ ?_
      simp only [opCommutator_def, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.smul_apply, LinearMap.comp_apply, map_neg, map_smul]
      module
    exact heq ▸ hsub
  have hd := (hcomm.partialTraceTwo.const_smul Complex.I).neg
  have hfn : (fun t ↦ -(Complex.I • partialTraceTwo (opCommutator (K t) (W t)))) =
      fun t ↦ -(Complex.I • partialTraceTwo
        (opCommutator (K t) (U t ∘ₗ TensorProduct.map ρ₀ ρE ∘ₗ star (U t)))) := rfl
  have hval : -(Complex.I • partialTraceTwo
      (opCommutator K'₀ (W 0) +
        opCommutator (K 0) (-(Complex.I • opCommutator (K 0) (W 0))))) =
      reducedSecondDerivOp (K 0) K'₀ ρE ρ₀ := by
    rw [hW0, reducedSecondDerivOp_apply, map_add, smul_add, neg_add_rev, add_comm]
    have hcomm_smul (A B : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) :
        opCommutator A (-(Complex.I • B)) = -(Complex.I • opCommutator A B) := by
      refine LinearMap.ext fun v ↦ ?_
      simp only [opCommutator_def, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, map_neg, map_smul, smul_sub]
      module
    rw [hcomm_smul, map_neg, map_smul, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul,
      neg_neg, sub_eq_add_neg, add_comm]
  exact hval ▸ hfn ▸ hd

/-- Second-order Peano Taylor expansion of the reduced state $\rho(t)$ in operator norm on
`H →L[ℂ] H`:
$\rho(t) - (\rho_0 + t\,\mathcal{V}'_0(\rho_0) + \frac{t^2}{2}\,\mathcal{V}''_0(\rho_0)) =
o(t^2)$ as $t \to 0$. -/
theorem openSystemEvolutionOp_taylor_secondOrder
    {U K : ℝ → (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} {K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)}
    (hU0 : U 0 = 1) (hKsa : ∀ᶠ t in 𝓝 (0 : ℝ), IsSelfAdjoint (K t))
    (hU : ∀ᶠ t in 𝓝 (0 : ℝ), HasOpDerivAt U (-(Complex.I • (K t ∘ₗ U t))) t)
    (hK' : HasOpDerivAt K K'₀ 0)
    {ρE : H_E →ₗ[ℂ] H_E} (htr : ρE.trace ℂ H_E = 1) (ρ₀ : H →ₗ[ℂ] H) :
    (fun t : ℝ ↦ LinearMap.toContinuousLinearMap
      (openSystemEvolutionOp (U t) ρE ρ₀ -
        (ρ₀ + (t : ℂ) • reducedFirstDerivOp (K 0) ρE ρ₀ +
          ((t ^ 2 / 2 : ℝ) : ℂ) • reducedSecondDerivOp (K 0) K'₀ ρE ρ₀))) =o[𝓝 0]
      (fun t : ℝ ↦ t ^ 2) := by
  have h0 : openSystemEvolutionOp (U 0) ρE ρ₀ = ρ₀ := by
    rw [openSystemEvolutionOp_apply, hU0, star_one, Module.End.one_eq_id, LinearMap.id_comp,
      LinearMap.comp_id, partialTraceTwo_tensorMap, htr, one_smul]
  have hK0 : IsSelfAdjoint (K 0) := hKsa.self_of_nhds
  have hU_at_0 : HasOpDerivAt U (-(Complex.I • (K 0 ∘ₗ U 0))) 0 := hU.self_of_nhds
  let ρ' : ℝ → H →ₗ[ℂ] H := fun t ↦
    -(Complex.I • partialTraceTwo
      (opCommutator (K t) (U t ∘ₗ TensorProduct.map ρ₀ ρE ∘ₗ star (U t))))
  have hρ'0 : ρ' 0 = reducedFirstDerivOp (K 0) ρE ρ₀ := by
    dsimp [ρ']
    rw [hU0, star_one, Module.End.one_eq_id, LinearMap.id_comp, LinearMap.comp_id,
      reducedFirstDerivOp_apply]
  have hf : ∀ᶠ s in 𝓝 (0 : ℝ),
      HasDerivAt (fun u ↦ LinearMap.toContinuousLinearMap (openSystemEvolutionOp (U u) ρE ρ₀))
        (LinearMap.toContinuousLinearMap (ρ' s)) s := by
    filter_upwards [hKsa, hU] with s hsK hsU
    exact (hasOpDerivAt_iff_toContinuousLinearMap _ _ s).mp
      (hasOpDerivAt_openSystemEvolutionOp hsK hsU ρE ρ₀)
  have hf'' : HasDerivAt (fun s ↦ LinearMap.toContinuousLinearMap (ρ' s))
      (LinearMap.toContinuousLinearMap (reducedSecondDerivOp (K 0) K'₀ ρE ρ₀)) 0 :=
    (hasOpDerivAt_iff_toContinuousLinearMap _ _ 0).mp
      (hasOpDerivAt_reducedSecondDeriv_zero hU0 hK0 hU_at_0 hK' ρE ρ₀)
  have hp := peano_taylor_secondOrder hf hf''
  rw [h0, hρ'0] at hp
  simp only [map_sub, map_add, map_smul]
  simp only [Complex.coe_smul]
  exact hp

/-- Entrywise second-order Peano Taylor expansion of the GKS matrix $g(t)$:
$g^{\alpha\beta}(t) - (g_0^{\alpha\beta} + t\,g_1^{\alpha\beta} + t^2\,g_2^{\alpha\beta}) =
o(t^2)$ as $t \to 0$. -/
theorem gksMatrix_openSystemEvolutionOp_taylor_secondOrder {α : Type*} (F : α → H →ₗ[ℂ] H)
    {U K : ℝ → (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} {K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)}
    (hU0 : U 0 = 1) (hKsa : ∀ᶠ t in 𝓝 (0 : ℝ), IsSelfAdjoint (K t))
    (hU : ∀ᶠ t in 𝓝 (0 : ℝ), HasOpDerivAt U (-(Complex.I • (K t ∘ₗ U t))) t)
    (hK' : HasOpDerivAt K K'₀ 0)
    {ρE : H_E →ₗ[ℂ] H_E} (htr : ρE.trace ℂ H_E = 1) (a b : α) :
    (fun t : ℝ ↦ gksMatrix F (openSystemEvolutionOp (U t) ρE) a b -
      (gksZeroOrder F a b + (t : ℂ) * gksFirstOrder F (K 0) ρE a b +
        ((t ^ 2 : ℝ) : ℂ) * gksSecondOrder F (K 0) K'₀ ρE a b)) =o[𝓝 0]
      (fun t : ℝ ↦ t ^ 2) := by
  let e := stdOrthonormalBasis ℂ H
  let B := fun p : Fin (Module.finrank ℂ H) × Fin (Module.finrank ℂ H) ↦
    matrixUnitOp e p.1 p.2
  have hB : IsHSOrthonormalBasis B := isHSOrthonormalBasis_matrixUnitOp e
  have hK0 : IsSelfAdjoint (K 0) := hKsa.self_of_nhds
  have hU_at_0 : HasOpDerivAt U (-(Complex.I • (K 0 ∘ₗ U 0))) 0 := hU.self_of_nhds
  have h0 (X : H →ₗ[ℂ] H) : openSystemEvolutionOp (U 0) ρE X = X := by
    rw [openSystemEvolutionOp_apply, hU0, star_one, Module.End.one_eq_id, LinearMap.id_comp,
      LinearMap.comp_id, partialTraceTwo_tensorMap, htr, one_smul]
  have hdiff (t : ℝ) :
      gksMatrix F (openSystemEvolutionOp (U t) ρE) a b -
        (gksZeroOrder F a b + (t : ℂ) * gksFirstOrder F (K 0) ρE a b +
          ((t ^ 2 : ℝ) : ℂ) * gksSecondOrder F (K 0) K'₀ ρE a b) =
      ∑ p, hsInner (gksFamily F a b (B p))
        (openSystemEvolutionOp (U t) ρE (B p) -
          (B p + (t : ℂ) • reducedFirstDerivOp (K 0) ρE (B p) +
            ((t ^ 2 / 2 : ℝ) : ℂ) • reducedSecondDerivOp (K 0) K'₀ ρE (B p))) := by
    simp only [gksMatrix_apply, gksZeroOrder_def, gksFirstOrder_def, gksSecondOrder_def,
      Matrix.smul_apply, smul_eq_mul, superHSInner_eq_sum_hsInner hB, LinearMap.id_apply,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [hsInner_sub_right, hsInner_add_right, hsInner_smul_right]
    push_cast
    ring
  simp_rw [hdiff]
  simpa only [Finset.sum_fn] using Asymptotics.IsLittleO.sum fun p _ ↦ by
    let ρ' : ℝ → H →ₗ[ℂ] H := fun s ↦
      -(Complex.I • partialTraceTwo
        (opCommutator (K s) (U s ∘ₗ TensorProduct.map (B p) ρE ∘ₗ star (U s))))
    have hρ'0 : ρ' 0 = reducedFirstDerivOp (K 0) ρE (B p) := by
      dsimp [ρ']
      rw [hU0, star_one, Module.End.one_eq_id, LinearMap.id_comp, LinearMap.comp_id,
        reducedFirstDerivOp_apply]
    have hf : ∀ᶠ s in 𝓝 (0 : ℝ),
        HasDerivAt (fun u ↦ hsInner (gksFamily F a b (B p)) (openSystemEvolutionOp (U u) ρE (B p)))
          (hsInner (gksFamily F a b (B p)) (ρ' s)) s := by
      filter_upwards [hKsa, hU] with s hsK hsU
      exact (hasOpDerivAt_iff _ _ s).mp (hasOpDerivAt_openSystemEvolutionOp hsK hsU ρE (B p)) _
    have hf'' : HasDerivAt (fun s ↦ hsInner (gksFamily F a b (B p)) (ρ' s))
        (hsInner (gksFamily F a b (B p)) (reducedSecondDerivOp (K 0) K'₀ ρE (B p))) 0 :=
      (hasOpDerivAt_iff _ _ 0).mp
        (hasOpDerivAt_reducedSecondDeriv_zero hU0 hK0 hU_at_0 hK' ρE (B p)) _
    have hp := peano_taylor_secondOrder hf hf''
    simpa only [h0 (B p), hρ'0, hsInner_sub_right, hsInner_add_right, hsInner_smul_right,
      Complex.real_smul] using hp

end OpenSystemDerivs

end SchrodingerTaylor

end Papers.arxiv_2408_03086
