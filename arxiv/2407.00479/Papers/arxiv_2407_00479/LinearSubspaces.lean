module

/- Source paper attribution (adapted work):
Adapted from Stephen Simons, "Faces of quasidensity", arXiv:2407.00479
(staged source `FacesArx07.tex`, 2025-10-06), https://arxiv.org/abs/2407.00479.
Copyright © 2024–2025 Stephen Simons, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
(legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
warranties (Section 5, Disclaimer of Warranties and Limitation of Liability).
Modifications: AI-generated Lean 4 formalization adapted from the LaTeX preprint;
nothing in this adaptation implies endorsement by the original author or licensor. -/

public import Papers.arxiv_2407_00479.Potentials

import PaperLib.Analysis.Convex.BrondstedRockafellar

/-!
# Monotone Linear Subspaces, Adjoint Subspaces, and Type (NI)

Theory of closed monotone linear subspaces $V \subseteq B = E \times E^*$, their adjoint
subspaces $V^{\mathbb{A}} \subseteq B^* = E^* \times E^{**}$, automatic maximal monotonicity, and
nonreflexive generalizations of the Brezis–Browder theorem for Stephen Simons,
*Faces of quasidensity* (`arXiv:2407.00479`, Section 10).

For a closed monotone linear subspace $V \subseteq B$, we define its adjoint subspace
$V^{\mathbb{A}} = \{a^* \in B^* \mid \forall v \in V,\; \lfloor v, a^* \rfloor = 0\}$ with respect
to the skew pairing $\lfloor (x, x^*), (y^*, y^{**}) \rfloor = y^*(x) - y^{**}(x^*)$ and study
the shifted quadratic indicator functional $g_d = q + \mathbb{I}_{V - d} \in \mathcal{PCLSC}(B)$.
Using the Brøndsted–Rockafellar theorem and the Moreau–Rockafellar sum rule, we establish automatic
maximal monotonicity of $V$ and $V^{\mathbb{A}}$ when $V^{\mathbb{A}}$ is monotone, the five-way
equivalence characterizing when $V^{\mathbb{A}}$ is monotone and $V$ is of type `(NI)`, and the
reflexive Brezis–Browder theorem as a consequence.

## Main declarations

* `IsClosedMonotoneSubspace`,
  `IsMaximalMonotoneSubspace`,
  `isMonotoneSubset_submodule_iff`: closed and maximally monotone linear
  subspaces
  $\mathcal{CML}(B)$, $\mathcal{MML}(B)$, and the quadratic form test $q(W) \subseteq [0, \infty)$
  for linear subspaces.
* `skewPairing`, `adjointSubspace`,
  `simonsRho`:
  the skew pairing $\lfloor \cdot, \cdot \rfloor$, the adjoint subspace $V^{\mathbb{A}}$, closedness
  and antitonicity of $V^{\mathbb{A}}$, and the reflection linear isometry
  $\rho(y^*, y^{**}) = (y^*, -y^{**})$.
* `simonsSubdiff`, `subspaceQuadPotential`,
  `IsClosedMonotoneSubspace.isPCLSC_subspaceQuadPotential`,
  `IsClosedMonotoneSubspace.mem_simonsSubdiff_subspaceQuadPotential_iff`,
  `IsClosedMonotoneSubspace.simonsQ_add_simonsQ_le_pairing`: primal–dual
  subdifferential $\partial f$, the quadratic indicator $g_d = q + \mathbb{I}_{V - d}$, and its
  convex-analytic and subdifferential properties.
* `exists_mem_simonsSubdiff_norm_le`,
  `norm_le_and_pairing_eq_of_mem_simonsSubdiff_two_mul_norm`,
  `exists_mem_simonsSubdiff_norm_le_three_and_pairing_le`: low-slope
  subgradients
  via Brøndsted–Rockafellar, norm subgradient identity, and sign-controlled subgradients.
* `IsClosedMonotoneSubspace.isMaximalMonotoneSubspace_of_adjoint`,
  `IsClosedMonotoneSubspace.iInf_simonsQ_simonsL_sub_nonpos`,
  `IsClosedMonotoneSubspace.iInf_simonsQ_adjointSubspace_sub_lt_zero`,
  `IsClosedMonotoneSubspace.isMaximalMonotoneSubspace_adjointSubspace`:
  automatic
  maximal monotonicity of $V$ and $V^{\mathbb{A}}$ and infimal quadratic bounds.
* `IsClosedMonotoneSubspace.tfae_adjoint_typeNI`,
  `brezis_browder_of_reflexive`: the five-way equivalence between
  monotonicity of
  $V^{\mathbb{A}}$, maximal monotonicity of $V^{\mathbb{A}}$, and type `(NI)` for $V$, together
  with the Brezis–Browder theorem in reflexive Banach spaces.

## Source correspondence

Read against `FacesArx07.tex`:

* `\label{LINsec}`, `\eqref{OLDADJdef}`, `\eqref{XADJdef}`, `\eqref{rhoprops}`, `\eqref{Wmon}`:
  `IsClosedMonotoneSubspace`,
  `IsMaximalMonotoneSubspace`,
  `isMonotoneSubset_submodule_iff`,
  `skewPairing`,
  `adjointSubspace`,
  `mem_adjointSubspace_iff_skewPairing`,
  `isClosed_adjointSubspace`,
  `adjointSubspace_antitone`,
  `simonsRho`, `simonsQ_simonsRho`,
  `skewPairing_eq_primalDualPairing_simonsRho`,
  `skewPairing_simonsRho_eq_primalDualPairing`.
* `\label{SUBdef}`, `\eqref{subg1}`: `simonsSubdiff`,
  `subspaceQuadPotential`,
  `IsClosedMonotoneSubspace.isPCLSC_subspaceQuadPotential`,
  `IsClosedMonotoneSubspace.mem_simonsSubdiff_subspaceQuadPotential_iff`,
  `IsClosedMonotoneSubspace.simonsQ_add_simonsQ_le_pairing`.
* `\label{ALHORlem}`: `exists_mem_simonsSubdiff_norm_le`.
* `\label{NORMlem}`:
  `norm_le_and_pairing_eq_of_mem_simonsSubdiff_two_mul_norm`.
* `\label{hlem}`: `exists_mem_simonsSubdiff_norm_le_three_and_pairing_le`.
* `\label{FNLlem}`:
  `IsClosedMonotoneSubspace.isMaximalMonotoneSubspace_of_adjoint`,
  `IsClosedMonotoneSubspace.iInf_simonsQ_simonsL_sub_nonpos`,
  `IsClosedMonotoneSubspace.iInf_simonsQ_adjointSubspace_sub_lt_zero`,
  `IsClosedMonotoneSubspace.isMaximalMonotoneSubspace_adjointSubspace`.
* `\label{qqthm}`: `IsClosedMonotoneSubspace.tfae_adjoint_typeNI`.
* `\label{BBrem}`: `brezis_browder_of_reflexive`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Set Topology
open scoped Pointwise
namespace Papers.arxiv_2407_00479

/-! ### Monotone linear subspaces, adjoint subspaces, skew pairing, and reflection -/

section SubspacesAndAdjoint

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- A linear subspace `V` of `PrimalDualProd E` belongs to $\mathcal{CML}(B)$ if it is norm-closed
and monotone as a subset of `PrimalDualProd E`. -/
def IsClosedMonotoneSubspace (V : Submodule ℝ (PrimalDualProd E)) : Prop :=
  IsClosed (V : Set (PrimalDualProd E)) ∧ IsMonotoneSubset (V : Set (PrimalDualProd E))

theorem isClosedMonotoneSubspace_def (V : Submodule ℝ (PrimalDualProd E)) :
    IsClosedMonotoneSubspace V ↔
      IsClosed (V : Set (PrimalDualProd E)) ∧ IsMonotoneSubset (V : Set (PrimalDualProd E)) :=
  (Iff.rfl)

@[simp, grind =]
theorem isClosedMonotoneSubspace_iff {V : Submodule ℝ (PrimalDualProd E)} :
    IsClosedMonotoneSubspace V ↔
      IsClosed (V : Set (PrimalDualProd E)) ∧ IsMonotoneSubset (V : Set (PrimalDualProd E)) :=
  (Iff.rfl)

/-- Every closed monotone linear subspace is norm-closed. -/
theorem IsClosedMonotoneSubspace.isClosed {V : Submodule ℝ (PrimalDualProd E)}
    (hV : IsClosedMonotoneSubspace V) : IsClosed (V : Set (PrimalDualProd E)) := hV.1

/-- Every closed monotone linear subspace is a monotone subset. -/
theorem IsClosedMonotoneSubspace.isMonotoneSubset {V : Submodule ℝ (PrimalDualProd E)}
    (hV : IsClosedMonotoneSubspace V) : IsMonotoneSubset (V : Set (PrimalDualProd E)) := hV.2

/-- A linear subspace `V` of `PrimalDualProd E` belongs to $\mathcal{MML}(B)$ if it is maximally
monotone as a subset of `PrimalDualProd E`. -/
def IsMaximalMonotoneSubspace (V : Submodule ℝ (PrimalDualProd E)) : Prop :=
  IsMaximalMonotoneSubset (V : Set (PrimalDualProd E))

theorem isMaximalMonotoneSubspace_def (V : Submodule ℝ (PrimalDualProd E)) :
    IsMaximalMonotoneSubspace V ↔ IsMaximalMonotoneSubset (V : Set (PrimalDualProd E)) :=
  (Iff.rfl)

@[simp, grind =]
theorem isMaximalMonotoneSubspace_iff {V : Submodule ℝ (PrimalDualProd E)} :
    IsMaximalMonotoneSubspace V ↔ IsMaximalMonotoneSubset (V : Set (PrimalDualProd E)) :=
  (Iff.rfl)

/-- Every maximally monotone linear subspace is a closed monotone linear subspace. -/
theorem IsMaximalMonotoneSubspace.isClosedMonotoneSubspace {V : Submodule ℝ (PrimalDualProd E)}
    (hV : IsMaximalMonotoneSubspace V) : IsClosedMonotoneSubspace V :=
  ⟨(isMaximalMonotoneSubspace_iff.mp hV).isClosed,
    (isMaximalMonotoneSubspace_iff.mp hV).isMonotoneSubset⟩

/-- A linear subspace `W` of `PrimalDualProd E` is monotone if and only if `0 ≤ q(w)` for every
`w ∈ W`. -/
theorem isMonotoneSubset_submodule_iff (W : Submodule ℝ (PrimalDualProd E)) :
    IsMonotoneSubset (W : Set (PrimalDualProd E)) ↔ ∀ w ∈ W, 0 ≤ simonsQ w := by
  rw [isMonotoneSubset_iff]
  refine ⟨fun h w hw ↦ ?_, fun h d hd e he ↦ h (d - e) (W.sub_mem hd he)⟩
  simpa only [sub_zero] using h hw W.zero_mem

variable (E) in
/-- The bilinear skew pairing `(E × E*) × (E* × E**) → ℝ` sending `(x, x*)` and `(y*, y**)` to
`y*(x) - y**(x*)`. -/
def skewPairing : PrimalDualProd E →ₗ[ℝ] PrimalDualProd (StrongDual ℝ E) →ₗ[ℝ] ℝ where
  toFun b :=
    { toFun := fun bStar ↦ bStar.fst b.fst - bStar.snd b.snd
      map_add' := fun bStar₁ bStar₂ ↦ by simp; ring
      map_smul' := fun c bStar ↦ by simp; ring }
  map_add' b₁ b₂ := by ext bStar; simp; ring
  map_smul' c b := by ext bStar; simp; ring

theorem skewPairing_def (b : PrimalDualProd E) (bStar : PrimalDualProd (StrongDual ℝ E)) :
    skewPairing E b bStar = bStar.fst b.fst - bStar.snd b.snd := (rfl)

@[simp, grind =]
theorem skewPairing_apply (b : PrimalDualProd E) (bStar : PrimalDualProd (StrongDual ℝ E)) :
    skewPairing E b bStar = bStar.fst b.fst - bStar.snd b.snd := (rfl)

private lemma continuous_skewPairing_right (b : PrimalDualProd E) :
    Continuous (skewPairing E b) := by
  have h1 : Continuous fun bStar : PrimalDualProd (StrongDual ℝ E) ↦ bStar.fst b.fst :=
    (ContinuousLinearMap.apply ℝ ℝ b.fst).continuous.comp
      (WithLp.fstL 2 ℝ (StrongDual ℝ E) (StrongDual ℝ (StrongDual ℝ E))).continuous
  have h2 : Continuous fun bStar : PrimalDualProd (StrongDual ℝ E) ↦ bStar.snd b.snd :=
    (ContinuousLinearMap.apply ℝ ℝ b.snd).continuous.comp
      (WithLp.sndL 2 ℝ (StrongDual ℝ E) (StrongDual ℝ (StrongDual ℝ E))).continuous
  exact h1.sub h2

private lemma continuous_skewPairing_left (bStar : PrimalDualProd (StrongDual ℝ E)) :
    Continuous fun b : PrimalDualProd E ↦ skewPairing E b bStar := by
  have h1 : Continuous fun b : PrimalDualProd E ↦ bStar.fst b.fst :=
    bStar.fst.continuous.comp (WithLp.fstL 2 ℝ E (StrongDual ℝ E)).continuous
  have h2 : Continuous fun b : PrimalDualProd E ↦ bStar.snd b.snd :=
    bStar.snd.continuous.comp (WithLp.sndL 2 ℝ E (StrongDual ℝ E)).continuous
  exact h1.sub h2

/-- The *adjoint subspace* $V^{\mathbb{A}}$ of a linear subspace `V` of `PrimalDualProd E`,
defined in `PrimalDualProd (StrongDual ℝ E)` by `(y*, y**) ∈ V^𝔸 ↔ ∀ (x, x*) ∈ V, y*(x) = y**(x*)`.
-/
def adjointSubspace (V : Submodule ℝ (PrimalDualProd E)) :
    Submodule ℝ (PrimalDualProd (StrongDual ℝ E)) where
  carrier := {bStar | ∀ v ∈ V, bStar.fst v.fst = bStar.snd v.snd}
  zero_mem' v _ := by simp
  add_mem' ha hb v hv := by simp [ha v hv, hb v hv]
  smul_mem' c a ha v hv := by simp [ha v hv]

theorem adjointSubspace_def (V : Submodule ℝ (PrimalDualProd E)) :
    (adjointSubspace V : Set (PrimalDualProd (StrongDual ℝ E))) =
      {bStar | ∀ v ∈ V, bStar.fst v.fst = bStar.snd v.snd} := (rfl)

@[simp, grind =]
theorem mem_adjointSubspace_iff {V : Submodule ℝ (PrimalDualProd E)}
    {bStar : PrimalDualProd (StrongDual ℝ E)} :
    bStar ∈ adjointSubspace V ↔ ∀ v ∈ V, bStar.fst v.fst = bStar.snd v.snd := (Iff.rfl)

/-- Skew-pairing characterization of the adjoint subspace: `a* ∈ V^𝔸` if and only if
`⌊v, a*⌋ = 0` for all `v ∈ V`. -/
theorem mem_adjointSubspace_iff_skewPairing {V : Submodule ℝ (PrimalDualProd E)}
    {aStar : PrimalDualProd (StrongDual ℝ E)} :
    aStar ∈ adjointSubspace V ↔ ∀ v ∈ V, skewPairing E v aStar = 0 := by
  simp [skewPairing_apply, sub_eq_zero]

/-- For every linear subspace `V` of `PrimalDualProd E`, `adjointSubspace V` is norm-closed. -/
theorem isClosed_adjointSubspace (V : Submodule ℝ (PrimalDualProd E)) :
    IsClosed (adjointSubspace V : Set (PrimalDualProd (StrongDual ℝ E))) := by
  have hset : (adjointSubspace V : Set (PrimalDualProd (StrongDual ℝ E))) =
      ⋂ v ∈ V, {aStar : PrimalDualProd (StrongDual ℝ E) | skewPairing E v aStar = 0} := by
    ext aStar
    simp only [SetLike.mem_coe, mem_adjointSubspace_iff_skewPairing, mem_iInter, mem_ofPred_eq]
  rw [hset]
  exact isClosed_biInter fun v _ ↦ isClosed_eq (continuous_skewPairing_right v) continuous_const

/-- The adjoint subspace operation reverses inclusion. -/
theorem adjointSubspace_antitone : Antitone (adjointSubspace (E := E)) :=
  fun _ _ h _ hb v hv ↦ hb v (h hv)

/-- The involutive linear isometric reflection map `ρ : B* →ₗᵢ[ℝ] B*` sending `(y*, y**)` to
`(y*, -y**)`. -/
def simonsRho : PrimalDualProd (StrongDual ℝ E) ≃ₗᵢ[ℝ] PrimalDualProd (StrongDual ℝ E) where
  toFun bStar := WithLp.toLp 2 (bStar.fst, -bStar.snd)
  map_add' _ _ := (WithLp.ext_iff 2).mpr (Prod.ext (by simp) (by simp [add_comm]))
  map_smul' _ _ := (WithLp.ext_iff 2).mpr (Prod.ext (by simp) (by simp [smul_neg]))
  invFun bStar := WithLp.toLp 2 (bStar.fst, -bStar.snd)
  left_inv _ := (WithLp.ext_iff 2).mpr (Prod.ext (by simp) (by simp))
  right_inv _ := (WithLp.ext_iff 2).mpr (Prod.ext (by simp) (by simp))
  norm_map' bStar := by rw [norm_primalDualProd, norm_primalDualProd]; simp

theorem simonsRho_def (bStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsRho bStar = WithLp.toLp 2 (bStar.fst, -bStar.snd) := (rfl)

@[simp, grind =]
theorem simonsRho_fst (bStar : PrimalDualProd (StrongDual ℝ E)) :
    (simonsRho bStar).fst = bStar.fst := (rfl)

@[simp, grind =]
theorem simonsRho_snd (bStar : PrimalDualProd (StrongDual ℝ E)) :
    (simonsRho bStar).snd = -bStar.snd := (rfl)

@[simp]
theorem simonsRho_symm : (simonsRho (E := E)).symm = simonsRho := (rfl)

@[simp]
theorem simonsRho_simonsRho (bStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsRho (simonsRho bStar) = bStar :=
  (WithLp.ext_iff 2).mpr (Prod.ext (by simp) (by simp))

@[simp, grind =]
theorem simonsQ_simonsRho (aStar : PrimalDualProd (StrongDual ℝ E)) :
    simonsQ (simonsRho aStar) = -simonsQ aStar := by
  simp [simonsQ_def]

/-- Relation between the skew pairing and the primal–dual pairing under `simonsRho`:
`⌊a, a*⌋ = ⟨a, ρ a*⟩`. -/
theorem skewPairing_eq_primalDualPairing_simonsRho (a : PrimalDualProd E)
    (aStar : PrimalDualProd (StrongDual ℝ E)) :
    skewPairing E a aStar = primalDualPairing E a (simonsRho aStar) := by
  simp [skewPairing_apply, primalDualPairing_apply, sub_eq_add_neg]

/-- Relation between the skew pairing at `simonsRho aStar` and the primal–dual pairing:
`⌊a, ρ a*⌋ = ⟨a, a*⟩`. -/
theorem skewPairing_simonsRho_eq_primalDualPairing (a : PrimalDualProd E)
    (aStar : PrimalDualProd (StrongDual ℝ E)) :
    skewPairing E a (simonsRho aStar) = primalDualPairing E a aStar := by
  simp [skewPairing_apply, primalDualPairing_apply]

end SubspacesAndAdjoint

/-! ### Subdifferential `∂f` and the quadratic subspace potential $g_d = q + \mathbb{I}_{V - d}$ -/

section SubdiffAndSubg

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The primal–dual subdifferential $\partial f(b) \subseteq B^*$ of `f : PrimalDualProd E → EReal`
at `b : PrimalDualProd E`, defined with respect to `primalDualPairing E`. -/
def simonsSubdiff (f : PrimalDualProd E → EReal) (b : PrimalDualProd E) :
    Set (PrimalDualProd (StrongDual ℝ E)) :=
  TauCeti.subdifferential (primalDualPairing E) f b

theorem simonsSubdiff_def (f : PrimalDualProd E → EReal) (b : PrimalDualProd E) :
    simonsSubdiff f b = TauCeti.subdifferential (primalDualPairing E) f b := (rfl)

/-- Membership characterization for `simonsSubdiff`. -/
theorem mem_simonsSubdiff_iff {f : PrimalDualProd E → EReal} {b : PrimalDualProd E}
    {bStar : PrimalDualProd (StrongDual ℝ E)} :
    bStar ∈ simonsSubdiff f b ↔
      f b ≠ ⊥ ∧ f b ≠ ⊤ ∧
        ∀ c : PrimalDualProd E, f b + (primalDualPairing E (c - b) bStar : EReal) ≤ f c :=
  TauCeti.mem_subdifferential_iff (primalDualPairing E)

/-- Bridge between `simonsSubdiff` and `TauCeti.subdifferential TauCeti.strongDualPairing` along
`primalDualDualEquiv E`. -/
theorem mem_simonsSubdiff_iff_strongDualPairing {f : PrimalDualProd E → EReal}
    {b : PrimalDualProd E} {bStar : PrimalDualProd (StrongDual ℝ E)} :
    bStar ∈ simonsSubdiff f b ↔
      primalDualDualEquiv E bStar ∈
        TauCeti.subdifferential TauCeti.strongDualPairing f b :=
  mem_subdifferential_primalDualPairing_iff

/-- The shifted quadratic subspace potential $g_d = q + \mathbb{I}_{V - d}$ on `PrimalDualProd E`.
-/
def subspaceQuadPotential (V : Submodule ℝ (PrimalDualProd E)) (d b : PrimalDualProd E) : EReal :=
  (simonsQ b : EReal) + TauCeti.erealIndicator ((V : Set (PrimalDualProd E)) - {d}) b

theorem subspaceQuadPotential_def (V : Submodule ℝ (PrimalDualProd E)) (d b : PrimalDualProd E) :
    subspaceQuadPotential V d b =
      (simonsQ b : EReal) + TauCeti.erealIndicator ((V : Set (PrimalDualProd E)) - {d}) b :=
  (rfl)

private lemma mem_coe_sub_singleton_iff {V : Submodule ℝ (PrimalDualProd E)}
    {d b : PrimalDualProd E} :
    b ∈ (V : Set (PrimalDualProd E)) - {d} ↔ b + d ∈ V := by
  constructor
  · rintro ⟨v, hv, _, rfl, rfl⟩
    simpa [sub_add_cancel] using hv
  · intro hbd
    exact ⟨b + d, hbd, d, rfl, by simp⟩

private lemma isClosed_coe_sub_singleton {V : Submodule ℝ (PrimalDualProd E)}
    (hV : IsClosed (V : Set (PrimalDualProd E))) (d : PrimalDualProd E) :
    IsClosed ((V : Set (PrimalDualProd E)) - {d}) := by
  have heq : (V : Set (PrimalDualProd E)) - {d} =
      (fun b : PrimalDualProd E ↦ b + d) ⁻¹' (V : Set (PrimalDualProd E)) := by
    ext b
    simp only [mem_coe_sub_singleton_iff, mem_preimage, SetLike.mem_coe]
  rw [heq]
  exact hV.preimage (continuous_id.add continuous_const)

private lemma subspaceQuadPotential_eq_of_mem {V : Submodule ℝ (PrimalDualProd E)}
    {d b : PrimalDualProd E} (hb : b ∈ (V : Set (PrimalDualProd E)) - {d}) :
    subspaceQuadPotential V d b = (simonsQ b : EReal) := by
  rw [subspaceQuadPotential_def, TauCeti.erealIndicator_of_mem hb, add_zero]

private lemma subspaceQuadPotential_eq_top_of_notMem {V : Submodule ℝ (PrimalDualProd E)}
    {d b : PrimalDualProd E} (hb : b ∉ (V : Set (PrimalDualProd E)) - {d}) :
    subspaceQuadPotential V d b = ⊤ := by
  rw [subspaceQuadPotential_def, TauCeti.erealIndicator_of_notMem hb,
    EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

private lemma subspaceQuadPotential_ne_bot (V : Submodule ℝ (PrimalDualProd E))
    (d b : PrimalDualProd E) :
    subspaceQuadPotential V d b ≠ ⊥ := by
  rw [subspaceQuadPotential_def, ne_eq, EReal.add_eq_bot_iff]
  push Not
  exact ⟨EReal.coe_ne_bot _, TauCeti.erealIndicator_ne_bot _ _⟩

/-- Effective-domain characterization of `subspaceQuadPotential`:
`g_d(b) ≠ ⊤` if and only if `b + d ∈ V`. -/
theorem subspaceQuadPotential_ne_top_iff {V : Submodule ℝ (PrimalDualProd E)}
    {d b : PrimalDualProd E} :
    subspaceQuadPotential V d b ≠ ⊤ ↔ b + d ∈ V := by
  by_cases hb : b ∈ (V : Set (PrimalDualProd E)) - {d}
  · rw [subspaceQuadPotential_eq_of_mem hb]
    exact iff_of_true (EReal.coe_ne_top _) (mem_coe_sub_singleton_iff.mp hb)
  · rw [subspaceQuadPotential_eq_top_of_notMem hb]
    exact iff_of_false (not_not.mpr rfl) (fun h ↦ hb (mem_coe_sub_singleton_iff.mpr h))

/-- If `V` is a closed monotone linear subspace and `d : PrimalDualProd E`, then
`subspaceQuadPotential V d` belongs to $\mathcal{PCLSC}(B)$. -/
theorem IsClosedMonotoneSubspace.isPCLSC_subspaceQuadPotential
    {V : Submodule ℝ (PrimalDualProd E)} (hV : IsClosedMonotoneSubspace V)
    (d : PrimalDualProd E) :
    IsPCLSC (subspaceQuadPotential V d) := by
  rw [isPCLSC_iff]
  refine ⟨?_, ?_, ?_⟩
  · refine TauCeti.isProper_iff.mpr ⟨subspaceQuadPotential_ne_bot V d, -d, ?_⟩
    rw [subspaceQuadPotential_ne_top_iff, neg_add_cancel]
    exact V.zero_mem
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul] at hp₁ hp₂ ⊢
    have hp₁_mem : p₁.1 ∈ (V : Set (PrimalDualProd E)) - {d} :=
      mem_coe_sub_singleton_iff.mpr
        (subspaceQuadPotential_ne_top_iff.mp (ne_top_of_le_ne_top (EReal.coe_ne_top _) hp₁))
    have hp₂_mem : p₂.1 ∈ (V : Set (PrimalDualProd E)) - {d} :=
      mem_coe_sub_singleton_iff.mpr
        (subspaceQuadPotential_ne_top_iff.mp (ne_top_of_le_ne_top (EReal.coe_ne_top _) hp₂))
    rw [subspaceQuadPotential_eq_of_mem hp₁_mem, EReal.coe_le_coe_iff] at hp₁
    rw [subspaceQuadPotential_eq_of_mem hp₂_mem, EReal.coe_le_coe_iff] at hp₂
    have hp₁_V : p₁.1 + d ∈ V := mem_coe_sub_singleton_iff.mp hp₁_mem
    have hp₂_V : p₂.1 + d ∈ V := mem_coe_sub_singleton_iff.mp hp₂_mem
    have hcomb_V : a • p₁.1 + b • p₂.1 + d ∈ V := by
      have hlin : a • p₁.1 + b • p₂.1 + d = a • (p₁.1 + d) + b • (p₂.1 + d) := by
        calc a • p₁.1 + b • p₂.1 + d
            = a • p₁.1 + b • p₂.1 + (a + b) • d := by rw [hab, one_smul]
          _ = a • (p₁.1 + d) + b • (p₂.1 + d) := by
              rw [add_smul, smul_add, smul_add]; abel
      rw [hlin]
      exact V.add_mem (V.smul_mem a hp₁_V) (V.smul_mem b hp₂_V)
    have hcomb_mem : a • p₁.1 + b • p₂.1 ∈ (V : Set (PrimalDualProd E)) - {d} :=
      mem_coe_sub_singleton_iff.mpr hcomb_V
    rw [subspaceQuadPotential_eq_of_mem hcomb_mem, EReal.coe_le_coe_iff]
    have hdiff_V : p₁.1 - p₂.1 ∈ V := by
      have hsub : p₁.1 - p₂.1 = (p₁.1 + d) - (p₂.1 + d) := by abel
      rw [hsub]
      exact V.sub_mem hp₁_V hp₂_V
    have hq_diff : 0 ≤ simonsQ (p₁.1 - p₂.1) :=
      (isMonotoneSubset_submodule_iff V).mp hV.isMonotoneSubset _ hdiff_V
    have hpar := simonsQ_weighted_parallelogram hab p₁.1 p₂.1
    have hmul_nonneg : 0 ≤ a * b * simonsQ (p₁.1 - p₂.1) :=
      mul_nonneg (mul_nonneg ha hb) hq_diff
    nlinarith [mul_le_mul_of_nonneg_left hp₁ ha, mul_le_mul_of_nonneg_left hp₂ hb]
  · have hclosed_sub : IsClosed ((V : Set (PrimalDualProd E)) - {d}) :=
      isClosed_coe_sub_singleton hV.isClosed d
    have hlsc_q : LowerSemicontinuous (fun b : PrimalDualProd E ↦ (simonsQ b : EReal)) :=
      (continuous_coe_real_ereal.comp continuous_simonsQ).lowerSemicontinuous
    have hlsc_ind :
        LowerSemicontinuous (TauCeti.erealIndicator ((V : Set (PrimalDualProd E)) - {d})) :=
      TauCeti.lowerSemicontinuous_erealIndicator_iff.mpr hclosed_sub
    have hfun : subspaceQuadPotential V d =
        fun b ↦ (simonsQ b : EReal) +
          TauCeti.erealIndicator ((V : Set (PrimalDualProd E)) - {d}) b :=
      funext (subspaceQuadPotential_def V d)
    rw [hfun]
    exact hlsc_q.add' hlsc_ind fun b ↦
      EReal.continuousAt_add (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))

/-- Exact subdifferential formula for `subspaceQuadPotential V d` at any point `b ∈ V - {d}`:
`b* ∈ ∂g_d(b)` if and only if `⟨v, L b - b*⟩ = 0` for all `v ∈ V`. -/
theorem IsClosedMonotoneSubspace.mem_simonsSubdiff_subspaceQuadPotential_iff
    {V : Submodule ℝ (PrimalDualProd E)} (hV : IsClosedMonotoneSubspace V)
    {d b : PrimalDualProd E} (hb : b ∈ (V : Set (PrimalDualProd E)) - {d})
    {bStar : PrimalDualProd (StrongDual ℝ E)} :
    bStar ∈ simonsSubdiff (subspaceQuadPotential V d) b ↔
      ∀ v ∈ V, primalDualPairing E v (simonsL b - bStar) = 0 := by
  have hbV : b + d ∈ V := mem_coe_sub_singleton_iff.mp hb
  rw [mem_simonsSubdiff_iff, subspaceQuadPotential_eq_of_mem hb]
  simp only [ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top, not_false_eq_true, true_and]
  constructor
  · intro h v hv
    set r : ℝ := primalDualPairing E v (simonsL b - bStar)
    have hquad (lam : ℝ) : 0 ≤ lam ^ 2 * simonsQ v + lam * r := by
      set c : PrimalDualProd E := b + lam • v
      have hc_mem : c ∈ (V : Set (PrimalDualProd E)) - {d} := by
        refine mem_coe_sub_singleton_iff.mpr ?_
        have hsum : c + d = (b + d) + lam • v := by simp only [c]; abel
        rw [hsum]
        exact V.add_mem hbV (V.smul_mem lam hv)
      have hc := h c
      rw [subspaceQuadPotential_eq_of_mem hc_mem, ← EReal.coe_add, EReal.coe_le_coe_iff] at hc
      have hcb : c - b = lam • v := by simp [c]
      have hq_exp : simonsQ c =
          simonsQ b + lam * primalDualPairing E v (simonsL b) + lam ^ 2 * simonsQ v := by
        have h1 := simonsQ_smul_add_smul 1 lam b v
        have hcb_eq : (1 : ℝ) • b + lam • v = c := by simp [c]
        rw [hcb_eq, one_pow, one_mul, one_mul, primalDualPairing_simonsL_comm b v] at h1
        exact h1
      rw [hcb, map_smul, LinearMap.smul_apply, smul_eq_mul, hq_exp] at hc
      have hr : r = primalDualPairing E v (simonsL b) - primalDualPairing E v bStar := by
        simp only [r, map_sub]
      rw [hr, mul_sub]
      linarith
    by_contra hr0
    set t : ℝ := |r| / (2 * (|simonsQ v| + 1))
    have ht_pos : 0 < t := by positivity
    have hpos := hquad t
    have hneg := hquad (-t)
    have h1 : -r ≤ t * simonsQ v := by
      have : 0 ≤ t * (t * simonsQ v + r) := by nlinarith
      nlinarith
    have h2 : r ≤ t * simonsQ v := by
      have : 0 ≤ t * (t * simonsQ v - r) := by nlinarith
      nlinarith
    have habs : |r| ≤ t * |simonsQ v| :=
      (abs_le.mpr ⟨by linarith, h2⟩).trans (mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le)
    have hlt : t * |simonsQ v| < |r| / 2 := by
      have hden : 0 < |simonsQ v| + 1 := by positivity
      have hm : t * |simonsQ v| < t * (|simonsQ v| + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one _) ht_pos
      have heq : t * (|simonsQ v| + 1) = |r| / 2 := by
        dsimp only [t]
        field_simp [hden.ne']
      linarith
    have hr_pos : 0 < |r| := abs_pos.mpr hr0
    linarith
  · intro h c
    by_cases hc : c ∈ (V : Set (PrimalDualProd E)) - {d}
    · rw [subspaceQuadPotential_eq_of_mem hc, ← EReal.coe_add, EReal.coe_le_coe_iff]
      set v : PrimalDualProd E := c - b
      have hv : v ∈ V := by
        have hsub : v = (c + d) - (b + d) := by simp only [v]; abel
        rw [hsub]
        exact V.sub_mem (mem_coe_sub_singleton_iff.mp hc) hbV
      have hq_nn : 0 ≤ simonsQ v := (isMonotoneSubset_submodule_iff V).mp hV.isMonotoneSubset v hv
      have hpair : primalDualPairing E v (simonsL b) = primalDualPairing E v bStar :=
        sub_eq_zero.mp (by simpa [map_sub, LinearMap.sub_apply] using h v hv)
      have hc_eq : c = v + b := by simp [v]
      have hq_add : simonsQ c = simonsQ v + primalDualPairing E v (simonsL b) + simonsQ b := by
        conv_lhs => rw [hc_eq]
        exact simonsQ_add v b
      linarith
    · rw [subspaceQuadPotential_eq_top_of_notMem hc]
      exact le_top

/-- When both `V` and `V^𝔸` are closed monotone linear subspaces and `b* ∈ ∂g_d(b)` at
`b ∈ V - {d}`, we have `q(b) + q̃(b*) ≤ ⟨b, b*⟩`. -/
theorem IsClosedMonotoneSubspace.simonsQ_add_simonsQ_le_pairing
    {V : Submodule ℝ (PrimalDualProd E)} (hV : IsClosedMonotoneSubspace V)
    (hVA : IsClosedMonotoneSubspace (adjointSubspace V)) {d b : PrimalDualProd E}
    {bStar : PrimalDualProd (StrongDual ℝ E)} (hb : b ∈ (V : Set (PrimalDualProd E)) - {d})
    (hbStar : bStar ∈ simonsSubdiff (subspaceQuadPotential V d) b) :
    simonsQ b + simonsQ bStar ≤ primalDualPairing E b bStar := by
  have hL := (hV.mem_simonsSubdiff_subspaceQuadPotential_iff hb).mp hbStar
  have hmem_adj : simonsRho (simonsL b - bStar) ∈ adjointSubspace V := by
    rw [mem_adjointSubspace_iff_skewPairing]
    intro v hv
    rw [skewPairing_simonsRho_eq_primalDualPairing]
    exact hL v hv
  have hq_nonneg : 0 ≤ simonsQ (simonsRho (simonsL b - bStar)) :=
    (isMonotoneSubset_submodule_iff (adjointSubspace V)).mp hVA.isMonotoneSubset _ hmem_adj
  rw [simonsQ_simonsRho] at hq_nonneg
  have hq_sub := simonsQ_simonsL_sub b bStar
  linarith

end SubdiffAndSubg

/-! ### Brøndsted–Rockafellar low-slope subtangents and Moreau–Rockafellar sign estimates -/

section ConvexAnalysisLemmas

section BrondstedRockafellarSubdiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Existence of subtangents with arbitrarily small norm.** On a real Banach space `E`, if
`f ∈ 𝒫𝒞ℒ𝒮𝒞(B)` is bounded below (`⊥ < ⨅ b, f b`) and `η > 0`, then there exist `b : B` with
`f b ≠ ⊤` and `e* ∈ ∂f(b)` satisfying `‖e*‖ ≤ η`. -/
theorem exists_mem_simonsSubdiff_norm_le {f : PrimalDualProd E → EReal} (hf : IsPCLSC f)
    (hinf : ⊥ < ⨅ b : PrimalDualProd E, f b) {η : ℝ} (hη : 0 < η) :
    ∃ (b : PrimalDualProd E) (eStar : PrimalDualProd (StrongDual ℝ E)),
      f b ≠ ⊤ ∧ eStar ∈ simonsSubdiff f b ∧ ‖eStar‖ ≤ η := by
  obtain ⟨x₀, hx₀_top⟩ := hf.exists_ne_top
  have hx₀_bot : f x₀ ≠ ⊥ := hf.ne_bot x₀
  have hinf_le : (⨅ b : PrimalDualProd E, f b) ≤ f x₀ := iInf_le f x₀
  have hinf_top : (⨅ b : PrimalDualProd E, f b) ≠ ⊤ := ne_top_of_le_ne_top hx₀_top hinf_le
  have hinf_bot : (⨅ b : PrimalDualProd E, f b) ≠ ⊥ := hinf.ne'
  set m : ℝ := (⨅ b : PrimalDualProd E, f b).toReal
  set fx₀ : ℝ := (f x₀).toReal
  have hm_eq : (⨅ b : PrimalDualProd E, f b) = (m : EReal) :=
    (EReal.coe_toReal hinf_top hinf_bot).symm
  have hfx₀_eq : f x₀ = (fx₀ : EReal) := (EReal.coe_toReal hx₀_top hx₀_bot).symm
  have hm_le_fx₀ : m ≤ fx₀ := by
    rw [hm_eq, hfx₀_eq, EReal.coe_le_coe_iff] at hinf_le
    exact hinf_le
  set ε : ℝ := fx₀ - m + 1
  have hε : 0 < ε := by dsimp only [ε]; linarith
  set lam : ℝ := ε / η
  have hlam : 0 < lam := div_pos hε hη
  have hzero_eps : (0 : StrongDual ℝ (PrimalDualProd E)) ∈
      TauCeti.epsSubdifferential (topDualPairing ℝ (PrimalDualProd E)).flip f ε x₀ := by
    rw [TauCeti.zero_mem_epsSubdifferential_iff_isProper _ hf.isProper]
    refine ⟨hx₀_top, ?_⟩
    rw [hfx₀_eq, hm_eq, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    dsimp only [ε]
    linarith
  obtain ⟨b, ℓ_star, hb_top, hℓ_sub, -, hℓ_norm, -⟩ :=
    TauCeti.brondsted_rockafellar hf.isProper hf.lowerSemicontinuous hf.convex_epigraph
      hε hlam hzero_eps
  set eStar : PrimalDualProd (StrongDual ℝ E) := (primalDualDualEquiv E).symm ℓ_star
  have heStar_sub : eStar ∈ simonsSubdiff f b := by
    rw [mem_simonsSubdiff_iff_strongDualPairing, TauCeti.strongDualPairing_def]
    simpa only [eStar, LinearIsometryEquiv.apply_symm_apply] using hℓ_sub
  have heStar_norm : ‖eStar‖ ≤ η := by
    have heq : ε / lam = η := by dsimp only [lam]; field_simp [hη.ne']
    simpa only [eStar, sub_zero, heq, LinearIsometryEquiv.norm_map] using hℓ_norm
  exact ⟨b, eStar, hb_top, heStar_sub, heStar_norm⟩

end BrondstedRockafellarSubdiff

section NormSubdiff

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subdifferential characterization of `2 η ‖·‖`: every `c* ∈ ∂(2 η ‖·‖)(b)` satisfies
`‖c*‖ ≤ 2 η` and `⟨b, c*⟩ = 2 η ‖b‖`. -/
theorem norm_le_and_pairing_eq_of_mem_simonsSubdiff_two_mul_norm {η : ℝ} (hη : 0 < η)
    {b : PrimalDualProd E} {cStar : PrimalDualProd (StrongDual ℝ E)}
    (hc : cStar ∈ simonsSubdiff (fun x ↦ ((2 * η * ‖x‖ : ℝ) : EReal)) b) :
    ‖cStar‖ ≤ 2 * η ∧ primalDualPairing E b cStar = 2 * η * ‖b‖ := by
  rw [mem_simonsSubdiff_iff] at hc
  have hsub (c : PrimalDualProd E) :
      2 * η * ‖b‖ + primalDualPairing E (c - b) cStar ≤ 2 * η * ‖c‖ := by
    have h := hc.2.2 c
    rwa [← EReal.coe_add, EReal.coe_le_coe_iff] at h
  have hnorm : ‖cStar‖ ≤ 2 * η := by
    rw [← (primalDualDualEquiv E).norm_map cStar]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a ↦ ?_
    rw [primalDualDualEquiv_apply, Real.norm_eq_abs, abs_le]
    have h1 := hsub (a + b)
    have h2 := hsub (b - a)
    simp only [add_sub_cancel_right] at h1
    have hba : (b - a) - b = -a := by abel
    rw [hba, map_neg, LinearMap.neg_apply] at h2
    have htri1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    have htri2 : ‖b - a‖ ≤ ‖b‖ + ‖a‖ := norm_sub_le b a
    exact ⟨by nlinarith, by nlinarith⟩
  refine ⟨hnorm, le_antisymm ?_ ?_⟩
  · have hcs := (le_abs_self _).trans (abs_primalDualPairing_le b cStar)
    nlinarith [norm_nonneg b]
  · have h0 := hsub 0
    simp only [norm_zero, mul_zero, zero_sub, map_neg, LinearMap.neg_apply] at h0
    linarith

end NormSubdiff

section SignControlledSubdiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Sign-controlled low-slope subgradients.** On a real Banach space `E`, if `h ∈ 𝒫𝒞ℒ𝒮𝒞(B)` is
bounded below and `η > 0`, then there exist `b : B` with `h b ≠ ⊤` and `b* ∈ ∂h(b)` satisfying
`‖b*‖ ≤ 3 η` and `⟨b, b*⟩ ≤ -η ‖b‖`. -/
theorem exists_mem_simonsSubdiff_norm_le_three_and_pairing_le {h : PrimalDualProd E → EReal}
    (hh : IsPCLSC h) (hinf : ⊥ < ⨅ b : PrimalDualProd E, h b) {η : ℝ} (hη : 0 < η) :
    ∃ (b : PrimalDualProd E) (bStar : PrimalDualProd (StrongDual ℝ E)),
      h b ≠ ⊤ ∧ bStar ∈ simonsSubdiff h b ∧ ‖bStar‖ ≤ 3 * η ∧
        primalDualPairing E b bStar ≤ -η * ‖b‖ := by
  let u : PrimalDualProd E → ℝ := fun x ↦ 2 * η * ‖x‖
  let f : PrimalDualProd E → EReal := fun x ↦ h x + (u x : EReal)
  have hu_conv : ConvexOn ℝ univ u :=
    (convexOn_univ_norm : ConvexOn ℝ univ (norm : PrimalDualProd E → ℝ)).smul (by positivity)
  have hu_cont : Continuous u := continuous_const.mul continuous_norm
  have hf : IsPCLSC f := by
    rw [isPCLSC_iff]
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨x₀, hx₀⟩ := hh.exists_ne_top
      refine TauCeti.isProper_iff.mpr ⟨fun x ↦ ?_, x₀, EReal.add_ne_top hx₀ (EReal.coe_ne_top _)⟩
      rw [show f x = h x + (u x : EReal) from rfl, ne_eq, EReal.add_eq_bot_iff]
      push Not
      exact ⟨hh.ne_bot x, EReal.coe_ne_bot _⟩
    · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      simp only [f, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
        smul_eq_mul] at hp₁ hp₂ ⊢
      have hp₁_top : h p₁.1 ≠ ⊤ := fun ht ↦ by
        rw [ht, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hp₁
        exact EReal.coe_ne_top _ hp₁
      have hp₂_top : h p₂.1 ≠ ⊤ := fun ht ↦ by
        rw [ht, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hp₂
        exact EReal.coe_ne_top _ hp₂
      have hp₁_r : (h p₁.1).toReal + u p₁.1 ≤ p₁.2 := by
        rw [← EReal.coe_toReal hp₁_top (hh.ne_bot p₁.1), ← EReal.coe_add, EReal.coe_le_coe_iff]
          at hp₁
        exact hp₁
      have hp₂_r : (h p₂.1).toReal + u p₂.1 ≤ p₂.2 := by
        rw [← EReal.coe_toReal hp₂_top (hh.ne_bot p₂.1), ← EReal.coe_add, EReal.coe_le_coe_iff]
          at hp₂
        exact hp₂
      have hh_comb : h (a • p₁.1 + b • p₂.1) ≤
          ((a * (h p₁.1).toReal + b * (h p₂.1).toReal : ℝ) : EReal) := by
        simpa using hh.convex_epigraph (x := (p₁.1, (h p₁.1).toReal))
          (y := (p₂.1, (h p₂.1).toReal)) (EReal.le_coe_toReal hp₁_top)
          (EReal.le_coe_toReal hp₂_top) ha hb hab
      have hu_comb : u (a • p₁.1 + b • p₂.1) ≤ a * u p₁.1 + b * u p₂.1 :=
        hu_conv.2 trivial trivial ha hb hab
      refine (add_le_add hh_comb (EReal.coe_le_coe_iff.mpr hu_comb)).trans ?_
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith [mul_le_mul_of_nonneg_left hp₁_r ha, mul_le_mul_of_nonneg_left hp₂_r hb]
    · exact hh.lowerSemicontinuous.add' (continuous_coe_real_ereal.comp hu_cont).lowerSemicontinuous
        fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  have hinf_f : ⊥ < ⨅ b : PrimalDualProd E, f b := by
    refine hinf.trans_le (le_iInf fun b ↦ ?_)
    exact (iInf_le h b).trans (le_add_of_nonneg_right (EReal.coe_nonneg.mpr (by positivity)))
  obtain ⟨b, eStar, hb_top, heStar_sub, heStar_norm⟩ :=
    exists_mem_simonsSubdiff_norm_le hf hinf_f hη
  have hb_h_top : h b ≠ ⊤ := fun ht ↦
    hb_top (ht ▸ EReal.top_add_of_ne_bot (EReal.coe_ne_bot (u b)))
  have hsum_eq := TauCeti.subdifferential_add_coe_of_continuous hh.isProper hh.convex_epigraph
    hu_conv hu_cont b
  have he_dual : primalDualDualEquiv E eStar ∈
      TauCeti.subdifferential (topDualPairing ℝ (PrimalDualProd E)).flip
        (fun z ↦ h z + (u z : EReal)) b := by
    rwa [mem_simonsSubdiff_iff_strongDualPairing, TauCeti.strongDualPairing_def] at heStar_sub
  rw [hsum_eq] at he_dual
  obtain ⟨φ₁, hφ₁, φ₂, hφ₂, hφ_sum⟩ := Set.mem_add.mp he_dual
  set bStar : PrimalDualProd (StrongDual ℝ E) := (primalDualDualEquiv E).symm φ₁
  set cStar : PrimalDualProd (StrongDual ℝ E) := (primalDualDualEquiv E).symm φ₂
  have hbStar_sub : bStar ∈ simonsSubdiff h b := by
    rw [mem_simonsSubdiff_iff_strongDualPairing, TauCeti.strongDualPairing_def]
    simpa only [bStar, LinearIsometryEquiv.apply_symm_apply] using hφ₁
  have hcStar_sub : cStar ∈ simonsSubdiff (fun x ↦ ((2 * η * ‖x‖ : ℝ) : EReal)) b := by
    rw [mem_simonsSubdiff_iff_strongDualPairing, TauCeti.strongDualPairing_def]
    simpa only [cStar, LinearIsometryEquiv.apply_symm_apply] using hφ₂
  obtain ⟨hc_norm, hc_pair⟩ :=
    norm_le_and_pairing_eq_of_mem_simonsSubdiff_two_mul_norm hη hcStar_sub
  have hsum_star : bStar + cStar = eStar := by
    rw [← (primalDualDualEquiv E).symm.map_add, hφ_sum, LinearIsometryEquiv.symm_apply_apply]
  have hbStar_eq : bStar = eStar - cStar := eq_sub_of_add_eq hsum_star
  have hb_norm : ‖bStar‖ ≤ 3 * η := by
    rw [hbStar_eq]
    exact (norm_sub_le eStar cStar).trans (by linarith)
  have hb_pair : primalDualPairing E b bStar ≤ -η * ‖b‖ := by
    have he_pair : primalDualPairing E b eStar ≤ η * ‖b‖ := by
      have h1 := (le_abs_self _).trans (abs_primalDualPairing_le b eStar)
      nlinarith [norm_nonneg b]
    rw [hbStar_eq, map_sub, hc_pair]
    linarith
  exact ⟨b, bStar, hb_h_top, hbStar_sub, hb_norm, hb_pair⟩

end SignControlledSubdiff

end ConvexAnalysisLemmas

/-! ### Automatic maximal monotonicity, infimal bounds, and the Brezis–Browder theorem -/

section AutomaticMaximalityAndBrezisBrowder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Automatic maximal monotonicity of `V`.** On a real Banach space `E`, if both `V` and its
adjoint subspace `V^𝔸` are closed monotone linear subspaces, then `V` is maximally monotone. -/
theorem IsClosedMonotoneSubspace.isMaximalMonotoneSubspace_of_adjoint
    {V : Submodule ℝ (PrimalDualProd E)} (hV : IsClosedMonotoneSubspace V)
    (hVA : IsClosedMonotoneSubspace (adjointSubspace V)) :
    IsMaximalMonotoneSubspace V := by
  rw [isMaximalMonotoneSubspace_iff, isMaximalMonotoneSubset_iff]
  refine ⟨hV.isMonotoneSubset, fun d hd ↦ ?_⟩
  have hgd_nonneg (b : PrimalDualProd E) : (0 : EReal) ≤ subspaceQuadPotential V d b := by
    by_cases hb : b ∈ (V : Set (PrimalDualProd E)) - {d}
    · rw [subspaceQuadPotential_eq_of_mem hb, EReal.coe_nonneg]
      rcases hb with ⟨v, hv, _, rfl, rfl⟩
      exact hd hv
    · rw [subspaceQuadPotential_eq_top_of_notMem hb]
      exact le_top
  have hinf : ⊥ < ⨅ b : PrimalDualProd E, subspaceQuadPotential V d b :=
    EReal.bot_lt_zero.trans_le (le_iInf hgd_nonneg)
  have hg_pclsc := hV.isPCLSC_subspaceQuadPotential d
  have hclosed_sub : IsClosed ((V : Set (PrimalDualProd E)) - {d}) :=
    isClosed_coe_sub_singleton hV.isClosed d
  have hzero_mem : (0 : PrimalDualProd E) ∈ (V : Set (PrimalDualProd E)) - {d} := by
    rw [← hclosed_sub.closure_eq, Metric.mem_closure_iff]
    intro δ hδ
    set η : ℝ := δ / 6
    have hη : 0 < η := by positivity
    obtain ⟨b, bStar, hb_top, hbStar_sub, hbStar_norm, hbStar_pair⟩ :=
      exists_mem_simonsSubdiff_norm_le_three_and_pairing_le hg_pclsc hinf hη
    have hb_mem : b ∈ (V : Set (PrimalDualProd E)) - {d} :=
      mem_coe_sub_singleton_iff.mpr (subspaceQuadPotential_ne_top_iff.mp hb_top)
    have hq_b_nonneg : 0 ≤ simonsQ b := by
      rcases hb_mem with ⟨v, hv, _, rfl, rfl⟩
      exact hd hv
    have hq_bStar : -5 * η ^ 2 ≤ simonsQ bStar := by
      have h1 := neg_abs_le (simonsQ bStar)
      have h2 := abs_simonsQ_le_half_norm_sq bStar
      have h3 : ‖bStar‖ ^ 2 ≤ (3 * η) ^ 2 := by nlinarith [norm_nonneg bStar]
      linarith [sq_nonneg η]
    have hq_pair := hV.simonsQ_add_simonsQ_le_pairing hVA hb_mem hbStar_sub
    have hb_norm_le : ‖b‖ ≤ 5 * η := by
      have hmul : η * ‖b‖ ≤ 5 * η ^ 2 := by linarith
      nlinarith
    refine ⟨b, hb_mem, ?_⟩
    rw [dist_zero_left]
    dsimp only [η] at hb_norm_le
    linarith
  simpa using mem_coe_sub_singleton_iff.mp hzero_mem

/-- On a real Banach space `E`, if both `V` and `V^𝔸` are closed monotone linear subspaces, then
for every `d* ∈ B*`, `⨅ v ∈ V, q̃(L v - d*) ≤ 0`. -/
theorem IsClosedMonotoneSubspace.iInf_simonsQ_simonsL_sub_nonpos
    {V : Submodule ℝ (PrimalDualProd E)} (hV : IsClosedMonotoneSubspace V)
    (hVA : IsClosedMonotoneSubspace (adjointSubspace V))
    (dStar : PrimalDualProd (StrongDual ℝ E)) :
    (⨅ v ∈ V, ((simonsQ (simonsL v - dStar) : ℝ) : EReal)) ≤ 0 := by
  set I : EReal := ⨅ v ∈ V, ((simonsQ (simonsL v - dStar) : ℝ) : EReal)
  rcases eq_or_ne I ⊥ with hI_bot | hI_ne_bot
  · rw [hI_bot]; exact bot_le
  set φ : StrongDual ℝ (PrimalDualProd E) := primalDualDualEquiv E dStar
  let g₀ : PrimalDualProd E → EReal := subspaceQuadPotential V 0
  let h : PrimalDualProd E → EReal := fun b ↦ g₀ b - (φ b : EReal)
  have hg₀_pclsc : IsPCLSC g₀ := hV.isPCLSC_subspaceQuadPotential 0
  have hh_pclsc : IsPCLSC h := by
    rw [isPCLSC_iff]
    refine ⟨?_, ?_, ?_⟩
    · refine TauCeti.isProper_iff.mpr ⟨fun b ↦ ?_, 0, ?_⟩
      · rw [show h b = g₀ b + ((-φ b : ℝ) : EReal) from by
            simp only [h, EReal.coe_neg, sub_eq_add_neg],
          ne_eq, EReal.add_eq_bot_iff]
        push Not
        exact ⟨hg₀_pclsc.ne_bot b, EReal.coe_ne_bot _⟩
      · have h0_mem : (0 : PrimalDualProd E) ∈ (V : Set (PrimalDualProd E)) - {0} :=
          mem_coe_sub_singleton_iff.mpr (by simp)
        simp only [h, g₀, subspaceQuadPotential_eq_of_mem h0_mem, map_zero, EReal.coe_zero,
          sub_zero, simonsQ_zero, ne_eq, EReal.zero_ne_top, not_false_eq_true]
    · exact (TauCeti.convex_epigraph_sub_dual_iff g₀ φ).mpr hg₀_pclsc.convex_epigraph
    · have heq : h = fun b ↦ g₀ b + ((-φ b : ℝ) : EReal) := funext fun b ↦ by
        simp only [h, EReal.coe_neg, sub_eq_add_neg]
      rw [heq]
      exact hg₀_pclsc.lowerSemicontinuous.add'
        (continuous_coe_real_ereal.comp φ.continuous.neg).lowerSemicontinuous
        fun _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  have hI_le_h (b : PrimalDualProd E) : I - (simonsQ dStar : EReal) ≤ h b := by
    by_cases hb : b ∈ V
    · have hb_mem : b ∈ (V : Set (PrimalDualProd E)) - {0} :=
        mem_coe_sub_singleton_iff.mpr (by simpa using hb)
      have hterm : h b = ((simonsQ (simonsL b - dStar) - simonsQ dStar : ℝ) : EReal) := by
        simp only [h, g₀, subspaceQuadPotential_eq_of_mem hb_mem, φ, primalDualDualEquiv_apply,
          ← EReal.coe_sub]
        congr 1
        rw [simonsQ_simonsL_sub]
        ring
      rw [hterm, EReal.coe_sub]
      exact EReal.sub_le_sub (iInf₂_le b hb) le_rfl
    · have hb_not : b ∉ (V : Set (PrimalDualProd E)) - {0} := fun hm ↦
        hb (by simpa using mem_coe_sub_singleton_iff.mp hm)
      have htop : h b = ⊤ := by
        simp only [h, g₀, subspaceQuadPotential_eq_top_of_notMem hb_not, EReal.top_sub_coe]
      rw [htop]
      exact le_top
  have hinf_h : ⊥ < ⨅ b : PrimalDualProd E, h b := by
    have hbot_sub : ⊥ < I - (simonsQ dStar : EReal) := by
      rw [bot_lt_iff_ne_bot, ne_eq, sub_eq_add_neg, ← EReal.coe_neg, EReal.add_eq_bot_iff]
      push Not
      exact ⟨hI_ne_bot, EReal.coe_ne_bot _⟩
    exact hbot_sub.trans_le (le_iInf hI_le_h)
  refine EReal.le_of_forall_lt_iff_le.mp fun z hz ↦ ?_
  obtain ⟨ε, hε_pos_e, hε_z⟩ := EReal.exists_between_coe_real hz
  have hε_pos : 0 < ε := EReal.coe_pos.mp hε_pos_e
  set η : ℝ := min 1 (ε / (5 + 3 * ‖dStar‖))
  have hden_pos : 0 < 5 + 3 * ‖dStar‖ := by positivity
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε_pos hden_pos)
  have hη_le_one : η ≤ 1 := min_le_left _ _
  have hη_eps : (9 / 2 : ℝ) * η ^ 2 + 3 * ‖dStar‖ * η ≤ ε := by
    have h1 : η ^ 2 ≤ η := by nlinarith
    have h2 : η * (5 + 3 * ‖dStar‖) ≤ ε := (le_div_iff₀ hden_pos).mp (min_le_right _ _)
    nlinarith
  obtain ⟨b, aStar, hb_top, haStar_sub, haStar_norm, haStar_pair⟩ :=
    exists_mem_simonsSubdiff_norm_le_three_and_pairing_le hh_pclsc hinf_h hη_pos
  have hb_V : b ∈ V := by
    by_contra hb_not
    have hb_not' : b ∉ (V : Set (PrimalDualProd E)) - {0} := fun hm ↦
      hb_not (by simpa using mem_coe_sub_singleton_iff.mp hm)
    exact hb_top (by simp [h, g₀, subspaceQuadPotential_eq_top_of_notMem hb_not'])
  have hb_mem : b ∈ (V : Set (PrimalDualProd E)) - {0} :=
    mem_coe_sub_singleton_iff.mpr (by simpa using hb_V)
  set bStar : PrimalDualProd (StrongDual ℝ E) := aStar + dStar
  have hbStar_sub : bStar ∈ simonsSubdiff g₀ b := by
    rw [mem_simonsSubdiff_iff_strongDualPairing, TauCeti.strongDualPairing_def]
    have ha_dual : primalDualDualEquiv E aStar ∈
        TauCeti.subdifferential (topDualPairing ℝ (PrimalDualProd E)).flip
          (fun z ↦ g₀ z - (φ z : EReal)) b := by
      rwa [mem_simonsSubdiff_iff_strongDualPairing, TauCeti.strongDualPairing_def] at haStar_sub
    rw [show primalDualDualEquiv E bStar = primalDualDualEquiv E aStar + φ from by
      simp only [bStar, φ, map_add]]
    exact TauCeti.mem_subdifferential_sub_dual_iff.mp ha_dual
  have hq_pair := hV.simonsQ_add_simonsQ_le_pairing hVA hb_mem hbStar_sub
  have ha_pair_nonpos : primalDualPairing E b aStar ≤ 0 :=
    haStar_pair.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg b))
  have hpair_le : -primalDualPairing E b dStar ≤ -primalDualPairing E b bStar := by
    have hlin : primalDualPairing E b bStar =
        primalDualPairing E b aStar + primalDualPairing E b dStar := by
      simp only [bStar, map_add]
    linarith
  have hnorm_sum : ‖dStar + bStar‖ ≤ 3 * η + 2 * ‖dStar‖ := by
    have hsum : dStar + bStar = aStar + (2 : ℝ) • dStar := by
      simp only [bStar]; rw [two_smul]; abel
    have htri : ‖aStar + (2 : ℝ) • dStar‖ ≤ ‖aStar‖ + ‖(2 : ℝ) • dStar‖ := norm_add_le _ _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)] at htri
    rw [hsum]
    linarith
  have hnorm_diff : ‖dStar - bStar‖ ≤ 3 * η := by
    have hdiff : dStar - bStar = -aStar := by simp only [bStar]; abel
    rwa [hdiff, norm_neg]
  have hq_diff : simonsQ dStar - simonsQ bStar ≤ (9 / 2 : ℝ) * η ^ 2 + 3 * ‖dStar‖ * η := by
    have h1 := (le_abs_self _).trans (abs_simonsQ_sub_le dStar bStar)
    nlinarith [norm_nonneg (dStar + bStar), norm_nonneg (dStar - bStar)]
  have hq_simonsL : simonsQ (simonsL b - dStar) ≤ ε := by
    rw [simonsQ_simonsL_sub]
    linarith
  exact ((iInf₂_le b hb_V).trans (EReal.coe_le_coe_iff.mpr hq_simonsL)).trans hε_z.le

/-- On a real Banach space `E`, if both `V` and `V^𝔸` are closed monotone linear subspaces,
`w ∈ V`, and `b* ∈ B*` satisfies `⌊w, b*⌋ ≠ 0`, then `⨅ a* ∈ V^𝔸, q̃(a* - b*) < 0`. -/
theorem IsClosedMonotoneSubspace.iInf_simonsQ_adjointSubspace_sub_lt_zero
    {V : Submodule ℝ (PrimalDualProd E)} (hV : IsClosedMonotoneSubspace V)
    (hVA : IsClosedMonotoneSubspace (adjointSubspace V)) {w : PrimalDualProd E} (hw : w ∈ V)
    {bStar : PrimalDualProd (StrongDual ℝ E)} (hskew : skewPairing E w bStar ≠ 0) :
    (⨅ aStar ∈ adjointSubspace V, ((simonsQ (aStar - bStar) : ℝ) : EReal)) < 0 := by
  let U : Submodule ℝ (PrimalDualProd E) :=
    { carrier := {u | u ∈ V ∧ skewPairing E u bStar = 0}
      zero_mem' := ⟨V.zero_mem, by simp⟩
      add_mem' := fun ha hb ↦ ⟨V.add_mem ha.1 hb.1, by simp [ha.2, hb.2]⟩
      smul_mem' := fun c _ ha ↦ ⟨V.smul_mem c ha.1, by simp [ha.2]⟩ }
  have hUV : U ≤ V := fun _ hu ↦ hu.1
  have hU : IsClosedMonotoneSubspace U := by
    refine ⟨?_, hV.isMonotoneSubset.anti (SetLike.coe_subset_coe.mpr hUV)⟩
    have hset : (U : Set (PrimalDualProd E)) =
        (V : Set (PrimalDualProd E)) ∩ {u | skewPairing E u bStar = 0} := rfl
    rw [hset]
    exact hV.isClosed.inter (isClosed_eq (continuous_skewPairing_left bStar) continuous_const)
  have hU_not_max : ¬ IsMaximalMonotoneSubspace U := by
    intro hU_max
    have hVU : (V : Set (PrimalDualProd E)) = (U : Set (PrimalDualProd E)) :=
      (isMaximalMonotoneSubset_iff_maximal.mp (isMaximalMonotoneSubspace_iff.mp hU_max)).2
        hV.isMonotoneSubset (SetLike.coe_subset_coe.mpr hUV)
    have hwU : w ∈ U := by
      change w ∈ (U : Set (PrimalDualProd E))
      rw [← hVU]
      exact hw
    exact hskew hwU.2
  have hUA_not_cml : ¬ IsClosedMonotoneSubspace (adjointSubspace U) :=
    fun hUA ↦ hU_not_max (hU.isMaximalMonotoneSubspace_of_adjoint hUA)
  have hUA_not_mono :
      ¬ IsMonotoneSubset (adjointSubspace U : Set (PrimalDualProd (StrongDual ℝ E))) :=
    fun hmono ↦ hUA_not_cml ⟨isClosed_adjointSubspace U, hmono⟩
  rw [isMonotoneSubset_submodule_iff (adjointSubspace U)] at hUA_not_mono
  push Not at hUA_not_mono
  obtain ⟨cStar, hcStar_mem, hcStar_neg⟩ := hUA_not_mono
  have hcomb_mem : skewPairing E w cStar • bStar - skewPairing E w bStar • cStar ∈
      adjointSubspace V := by
    rw [mem_adjointSubspace_iff_skewPairing]
    intro v hv
    let u : PrimalDualProd E := skewPairing E v bStar • w - skewPairing E w bStar • v
    have hu_U : u ∈ U :=
      ⟨V.sub_mem (V.smul_mem _ hw) (V.smul_mem _ hv), by
        simp only [u, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        ring⟩
    have huc : skewPairing E u cStar = 0 :=
      (mem_adjointSubspace_iff_skewPairing.mp hcStar_mem) u hu_U
    simp only [u, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      at huc ⊢
    linarith
  have hwc_ne : skewPairing E w cStar ≠ 0 := by
    intro h0
    have hneg_mem : (-skewPairing E w bStar) • cStar ∈ adjointSubspace V := by
      simpa only [h0, zero_smul, zero_sub, neg_smul] using hcomb_mem
    have hq_nn : 0 ≤ simonsQ ((-skewPairing E w bStar) • cStar) :=
      (isMonotoneSubset_submodule_iff (adjointSubspace V)).mp hVA.isMonotoneSubset _ hneg_mem
    rw [simonsQ_smul] at hq_nn
    have hsq_pos : 0 < (-skewPairing E w bStar) ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr hskew)
    nlinarith
  set lam : ℝ := skewPairing E w cStar
  set mu : ℝ := skewPairing E w bStar
  set aStar : PrimalDualProd (StrongDual ℝ E) := bStar - (mu / lam) • cStar
  have haStar_mem : aStar ∈ adjointSubspace V := by
    have hsmul := (adjointSubspace V).smul_mem lam⁻¹ hcomb_mem
    have heq : lam⁻¹ • (lam • bStar - mu • cStar) = aStar := by
      simp only [aStar, smul_sub, smul_smul, inv_mul_cancel₀ hwc_ne, one_smul, div_eq_inv_mul]
    rwa [heq] at hsmul
  have hq_lt : simonsQ (aStar - bStar) < 0 := by
    have hsub : aStar - bStar = (-(mu / lam)) • cStar := by
      simp only [aStar, sub_sub_cancel_left, neg_smul]
    rw [hsub, simonsQ_smul]
    have hpos : 0 < (-(mu / lam)) ^ 2 :=
      sq_pos_of_ne_zero (neg_ne_zero.mpr (div_ne_zero hskew hwc_ne))
    nlinarith
  exact (iInf₂_le aStar haStar_mem).trans_lt (EReal.coe_lt_coe_iff.mpr hq_lt)

/-- **Automatic maximal monotonicity of `V^𝔸`.** On a real Banach space `E`, if both `V` and
`V^𝔸` are closed monotone linear subspaces, then `V^𝔸` is maximally monotone. -/
theorem IsClosedMonotoneSubspace.isMaximalMonotoneSubspace_adjointSubspace
    {V : Submodule ℝ (PrimalDualProd E)} (hV : IsClosedMonotoneSubspace V)
    (hVA : IsClosedMonotoneSubspace (adjointSubspace V)) :
    IsMaximalMonotoneSubspace (adjointSubspace V) := by
  rw [isMaximalMonotoneSubspace_iff, isMaximalMonotoneSubset_iff]
  refine ⟨hVA.isMonotoneSubset, fun bStar hbStar ↦ ?_⟩
  by_contra hb_not
  rw [SetLike.mem_coe, mem_adjointSubspace_iff_skewPairing] at hb_not
  push Not at hb_not
  obtain ⟨w, hw, hskew⟩ := hb_not
  have hlt := hV.iInf_simonsQ_adjointSubspace_sub_lt_zero hVA hw hskew
  have hge : (0 : EReal) ≤ ⨅ aStar ∈ adjointSubspace V, ((simonsQ (aStar - bStar) : ℝ) : EReal) :=
    le_iInf₂ fun aStar haStar ↦ EReal.coe_nonneg.mpr (hbStar haStar)
  exact not_lt_of_ge hge hlt

/-- **Five-way equivalence for closed monotone linear subspaces and type `(NI)`.** On a real
Banach space `E`, for any `V ∈ 𝒞ℳℒ(B)` the following five conditions are equivalent:
(a) `∀ b* ∈ B*, ⨅ v ∈ V, q̃(L v - b*) ≤ 0`;
(b) `⨅ v ∈ V, q(v) ≤ ⨅ a* ∈ V^𝔸, q̃(a*)`;
(c) `V^𝔸 ∈ 𝒞ℳℒ(B*)`;
(d) `V ∈ ℳℳℒ(B)` and `V` is of type `(NI)`;
(e) `V^𝔸 ∈ ℳℳℒ(B*)`. -/
theorem IsClosedMonotoneSubspace.tfae_adjoint_typeNI {V : Submodule ℝ (PrimalDualProd E)}
    (hV : IsClosedMonotoneSubspace V) :
    List.TFAE
      [∀ bStar : PrimalDualProd (StrongDual ℝ E),
          (⨅ v ∈ V, ((simonsQ (simonsL v - bStar) : ℝ) : EReal)) ≤ 0,
       (⨅ v ∈ V, ((simonsQ v : ℝ) : EReal)) ≤
          (⨅ aStar ∈ adjointSubspace V, ((simonsQ aStar : ℝ) : EReal)),
       IsClosedMonotoneSubspace (adjointSubspace V),
       IsMaximalMonotoneSubspace V ∧ IsTypeNI (V : Set (PrimalDualProd E)),
       IsMaximalMonotoneSubspace (adjointSubspace V)] := by
  tfae_have 1 → 2 := fun ha ↦ by
    refine le_iInf₂ fun aStar haStar ↦ ?_
    by_contra! hlt
    obtain ⟨r, hr_gt, hr_lt⟩ := EReal.exists_between_coe_real hlt
    rw [EReal.coe_lt_coe_iff] at hr_gt
    have hr_le (v : PrimalDualProd E) (hv : v ∈ V) : r ≤ simonsQ v := by
      have h1 : (r : EReal) ≤ (simonsQ v : EReal) := hr_lt.le.trans (iInf₂_le v hv)
      exact EReal.coe_le_coe_iff.mp h1
    have hskew (v : PrimalDualProd E) (hv : v ∈ V) :
        primalDualPairing E v (simonsRho aStar) = 0 := by
      rw [← skewPairing_eq_primalDualPairing_simonsRho]
      exact mem_adjointSubspace_iff_skewPairing.mp haStar v hv
    have hterm (v : PrimalDualProd E) (hv : v ∈ V) :
        r - simonsQ aStar ≤ simonsQ (simonsL v - simonsRho aStar) := by
      rw [simonsQ_simonsL_sub, hskew v hv, simonsQ_simonsRho]
      linarith [hr_le v hv]
    have hle0 : ((r - simonsQ aStar : ℝ) : EReal) ≤ 0 :=
      (le_iInf₂ fun v hv ↦ EReal.coe_le_coe_iff.mpr (hterm v hv)).trans (ha (simonsRho aStar))
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hle0
    linarith
  tfae_have 2 → 3 := fun hb ↦ by
    refine ⟨isClosed_adjointSubspace V, (isMonotoneSubset_submodule_iff (adjointSubspace V)).mpr ?_⟩
    have hV_nonneg : (0 : EReal) ≤ ⨅ v ∈ V, ((simonsQ v : ℝ) : EReal) :=
      le_iInf₂ fun v hv ↦
        EReal.coe_nonneg.mpr ((isMonotoneSubset_submodule_iff V).mp hV.isMonotoneSubset v hv)
    intro aStar haStar
    exact EReal.coe_nonneg.mp ((hV_nonneg.trans hb).trans (iInf₂_le aStar haStar))
  tfae_have 3 → 4 := fun hc ↦ by
    refine ⟨hV.isMaximalMonotoneSubspace_of_adjoint hc, ?_⟩
    rw [isTypeNI_iff]
    intro bStar
    rw [simonsG_apply, EReal.neg_nonneg]
    have hinf_eq :
        (⨅ m ∈ (V : Set (PrimalDualProd E)), ((simonsQ (simonsL m - bStar) : ℝ) : EReal)) =
          ⨅ v ∈ V, ((simonsQ (simonsL v - bStar) : ℝ) : EReal) := rfl
    rw [hinf_eq]
    exact hV.iInf_simonsQ_simonsL_sub_nonpos hc bStar
  tfae_have 4 → 1 := fun hd bStar ↦ by
    have hb := isTypeNI_iff.mp hd.2 bStar
    rw [simonsG_apply, EReal.neg_nonneg] at hb
    exact hb
  tfae_have 3 → 5 := fun hc ↦ hV.isMaximalMonotoneSubspace_adjointSubspace hc
  tfae_have 5 → 3 := fun he ↦ he.isClosedMonotoneSubspace
  tfae_finish

/-- **Brezis–Browder theorem for reflexive Banach spaces.** If `E` is reflexive and `V ∈ 𝒞ℳℒ(B)`,
then `V` is maximally monotone if and only if its adjoint subspace `V^𝔸` is closed and monotone. -/
theorem brezis_browder_of_reflexive
    (hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {V : Submodule ℝ (PrimalDualProd E)} (hV : IsClosedMonotoneSubspace V) :
    IsMaximalMonotoneSubspace V ↔ IsClosedMonotoneSubspace (adjointSubspace V) := by
  constructor
  · intro hmax
    refine (hV.tfae_adjoint_typeNI.out 1 3).mp fun bStar ↦ ?_
    obtain ⟨b, rfl⟩ := surjective_simonsL_of_surjective_inclusionInDoubleDual hRefl bStar
    have hp : (0 : EReal) ≤ simonsP (V : Set (PrimalDualProd E)) b :=
      (isMaximalMonotoneSubspace_iff.mp hmax).simonsP_nonneg b
    rw [simonsP_apply, EReal.neg_nonneg] at hp
    refine (iInf_mono fun v ↦ iInf_mono fun _ ↦ ?_).trans hp
    rw [← map_sub, simonsQ_simonsL]
  · intro hc
    have hd : IsMaximalMonotoneSubspace V ∧ IsTypeNI (V : Set (PrimalDualProd E)) :=
      (hV.tfae_adjoint_typeNI.out 3 4).mp hc
    exact hd.1

end AutomaticMaximalityAndBrezisBrowder

end Papers.arxiv_2407_00479
end
end
