module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. García-Delgado, "Invariant Metrics on
   Nilpotent Lie algebras", arXiv:2409.09017, https://arxiv.org/abs/2409.09017. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.InvariantForm
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Papers.arxiv_2409_09017.AbelianExtension
public import TauCeti.Algebra.Lie.Dual
public import TauCeti.Algebra.Lie.InvariantForm.Basic

/-!
# Quadratic Abelian Extensions `H(λ, μ, φ, ad_H^*)` and Invariant Metric Criteria

This module formalizes Section 2 (`\label{proposicion X}` part 1, and `\label{nilp cuad 2}`) of
R. García-Delgado,
*Invariant Metrics on Nilpotent Lie algebras* (`arXiv:2409.09017`).

On the split abelian extension `H ⊕ A ⊕ H*` with coadjoint action `ad_H^*` on `I = H*`, we define
the canonical symmetric bilinear form `extBilinForm B_A` given by
`B((x, u, α), (y, v, β)) = α(y) + β(x) + B_A(u, v)` (fixing the typographical `α(x) + β(x)` in
`\eqref{metrica X}` to match `\eqref{B1}` and `\eqref{B2}`), prove its symmetry and
non-degeneracy, and characterize its Lie invariance (`lieInvariant_extLieBilinForm_iff`). We then
construct the bilinear map `λ_φ` of Proposition 2.2 (`lambdaPhi`) and prove the two cohomological
sufficient criteria of Propositions 2.3 and 2.4 (`admits_invariantMetric_of_coboundary_ker` and
`admits_invariantMetric_of_coboundary_cyclic`).

## Main declarations

* `Papers.arxiv_2409_09017.extBilinForm`, `Papers.arxiv_2409_09017.extLieBilinForm`:
  the canonical symmetric bilinear form on `H ⊕ A ⊕ H*`.
* `Papers.arxiv_2409_09017.isSymm_extBilinForm`,
  `Papers.arxiv_2409_09017.nondegenerate_extBilinForm`: symmetry and non-degeneracy.
* `Papers.arxiv_2409_09017.lieInvariant_extLieBilinForm_iff`: Proposition 2.1 (invariance
  characterization).
* `Papers.arxiv_2409_09017.lambdaPhi`, `Papers.arxiv_2409_09017.lambdaPhi_spec`:
  Proposition 2.2.
* `Papers.arxiv_2409_09017.admits_invariantMetric_of_coboundary_ker`:
  Proposition 2.3.
* `Papers.arxiv_2409_09017.admits_invariantMetric_of_coboundary_cyclic`:
  Proposition 2.4.

## Source correspondence

* Section 2, `\eqref{B1}`, `\eqref{B2}`, Proposition 2.1:
  `extBilinForm`, `extLieBilinForm`, `isSymm_extBilinForm`, `nondegenerate_extBilinForm`,
  `lieInvariant_extLieBilinForm_iff`.
* Section 2, Proposition 2.2: `lambdaPhi`, `lambdaPhi_spec`, `lambdaPhi_unique`.
* Section 2, Proposition 2.3: `admits_invariantMetric_of_coboundary_ker`.
* Section 2, Proposition 2.4: `admits_invariantMetric_of_coboundary_cyclic`.

## Formalization Notes

* Equation `\eqref{metrica X}` in Proposition 2.1 prints `α(x) + β(x) + B_𝔞(u, v)`; we use the
  symmetric pairing `α(y) + β(x) + B_𝔞(u, v)` from `\eqref{B2}`. See `Errata.lean` and
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2409_09017

open Module (Dual)

section ExtForm

variable {𝔽 H A : Type*} [Field 𝔽]
  [AddCommGroup H] [Module 𝔽 H]
  [AddCommGroup A] [Module 𝔽 A]

/-- The canonical bilinear form on `H ⊕ A ⊕ H*` associated to a bilinear form `B_A` on `A`:
`B((x, u, α), (y, v, β)) = α(y) + β(x) + B_A(u, v)`. -/
def extBilinForm (B_A : LinearMap.BilinForm 𝔽 A) :
    LinearMap.BilinForm 𝔽 (AbelianExt H A (Dual 𝔽 H)) :=
  LinearMap.mk₂ 𝔽
    (fun p q ↦ (p.i q.h + q.i p.h + B_A p.a q.a : 𝔽))
    (fun p₁ p₂ q ↦ by simp only [AbelianExt.add_h, AbelianExt.add_a, AbelianExt.add_i,
      LinearMap.add_apply, map_add]; abel)
    (fun r p q ↦ by simp only [AbelianExt.smul_h, AbelianExt.smul_a, AbelianExt.smul_i,
      LinearMap.smul_apply, smul_eq_mul, map_smul]; ring)
    (fun p q₁ q₂ ↦ by simp only [AbelianExt.add_h, AbelianExt.add_a, AbelianExt.add_i,
      LinearMap.add_apply, map_add]; abel)
    (fun r p q ↦ by simp only [AbelianExt.smul_h, AbelianExt.smul_a, AbelianExt.smul_i,
      LinearMap.smul_apply, smul_eq_mul, map_smul]; ring)

@[simp]
theorem extBilinForm_apply (B_A : LinearMap.BilinForm 𝔽 A)
    (p q : AbelianExt H A (Dual 𝔽 H)) :
    extBilinForm B_A p q = p.i q.h + q.i p.h + B_A p.a q.a := rfl

/-- `extBilinForm B_A` is symmetric whenever `B_A` is symmetric. -/
theorem isSymm_extBilinForm {B_A : LinearMap.BilinForm 𝔽 A} (hBA : B_A.IsSymm) :
    (extBilinForm (H := H) B_A).IsSymm := by
  refine ⟨fun p q ↦ ?_⟩
  simp only [extBilinForm_apply, hBA.eq p.a q.a]
  ring

/-- `extBilinForm B_A` is non-degenerate whenever `B_A` is non-degenerate and `H` is
finite-dimensional. -/
theorem nondegenerate_extBilinForm [FiniteDimensional 𝔽 H]
    {B_A : LinearMap.BilinForm 𝔽 A} (hBA : B_A.Nondegenerate) :
    (extBilinForm (H := H) B_A).Nondegenerate := by
  have hleft : (extBilinForm (H := H) B_A).SeparatingLeft := by
    intro p hp
    have hph : p.h = 0 := by
      apply (Module.forall_dual_apply_eq_zero_iff 𝔽 p.h).mp
      intro β
      have h0 := hp ⟨0, 0, β⟩
      simpa using h0
    have hpa : p.a = 0 := by
      apply hBA.1 p.a
      intro v
      have h0 := hp ⟨0, v, 0⟩
      simpa using h0
    have hpi : p.i = 0 := by
      ext y
      have h0 := hp ⟨y, 0, 0⟩
      simpa using h0
    ext x
    · exact hph
    · exact hpa
    · exact congrFun (congrArg DFunLike.coe hpi) x
  refine ⟨hleft, fun q hq ↦ hleft q fun p ↦ ?_⟩
  have h0 := hq p
  simp only [extBilinForm_apply] at h0 ⊢
  have ha : B_A p.a q.a = 0 := by
    have h1 := hq ⟨0, p.a, 0⟩
    simpa using h1
  have hqa0 : q.a = 0 := by
    apply hBA.2 q.a
    intro u
    have h1 := hq ⟨0, u, 0⟩
    simpa using h1
  rw [hqa0, map_zero, LinearMap.zero_apply, add_zero]
  rw [ha, add_zero] at h0
  exact (add_comm _ _).trans h0

end ExtForm

section InvariancePropX

variable {𝔽 H A : Type*} [Field 𝔽]
  [LieRing H] [LieAlgebra 𝔽 H]
  [AddCommGroup A] [Module 𝔽 A]

/-- Transport `extBilinForm B_A` onto the Lie algebra `AbelianExtLieAlgebra hcoc`. -/
def extLieBilinForm {φ : H →ₗ[𝔽] (A →ₗ[𝔽] Dual 𝔽 H)}
    {lam : H →ₗ[𝔽] H →ₗ[𝔽] A} {mu : H →ₗ[𝔽] H →ₗ[𝔽] Dual 𝔽 H}
    (hcoc : IsExtCocycle φ lam mu) (B_A : LinearMap.BilinForm 𝔽 A) :
    LinearMap.BilinForm 𝔽 (AbelianExtLieAlgebra hcoc) :=
  (extBilinForm B_A).compl₁₂
    (AbelianExtLieAlgebra.toExtLinearEquiv hcoc).toLinearMap
    (AbelianExtLieAlgebra.toExtLinearEquiv hcoc).toLinearMap

@[simp]
theorem extLieBilinForm_apply {φ : H →ₗ[𝔽] (A →ₗ[𝔽] Dual 𝔽 H)}
    {lam : H →ₗ[𝔽] H →ₗ[𝔽] A} {mu : H →ₗ[𝔽] H →ₗ[𝔽] Dual 𝔽 H}
    (hcoc : IsExtCocycle φ lam mu) (B_A : LinearMap.BilinForm 𝔽 A)
    (p q : AbelianExtLieAlgebra hcoc) :
    extLieBilinForm hcoc B_A p q =
      p.toExt.i q.toExt.h + q.toExt.i p.toExt.h + B_A p.toExt.a q.toExt.a := rfl

theorem isSymm_extLieBilinForm {φ : H →ₗ[𝔽] (A →ₗ[𝔽] Dual 𝔽 H)}
    {lam : H →ₗ[𝔽] H →ₗ[𝔽] A} {mu : H →ₗ[𝔽] H →ₗ[𝔽] Dual 𝔽 H}
    (hcoc : IsExtCocycle φ lam mu) {B_A : LinearMap.BilinForm 𝔽 A} (hBA : B_A.IsSymm) :
    (extLieBilinForm hcoc B_A).IsSymm :=
  ⟨fun p q ↦ (isSymm_extBilinForm (H := H) hBA).eq p.toExt q.toExt⟩

theorem nondegenerate_extLieBilinForm [FiniteDimensional 𝔽 H]
    {φ : H →ₗ[𝔽] (A →ₗ[𝔽] Dual 𝔽 H)}
    {lam : H →ₗ[𝔽] H →ₗ[𝔽] A} {mu : H →ₗ[𝔽] H →ₗ[𝔽] Dual 𝔽 H}
    (hcoc : IsExtCocycle φ lam mu) {B_A : LinearMap.BilinForm 𝔽 A} (hBA : B_A.Nondegenerate) :
    (extLieBilinForm hcoc B_A).Nondegenerate := by
  have hnd := nondegenerate_extBilinForm (H := H) hBA
  refine ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩
  · apply AbelianExtLieAlgebra.ext
    exact hnd.1 p.toExt fun q ↦ hp ⟨q⟩
  · apply AbelianExtLieAlgebra.ext
    exact hnd.2 q.toExt fun p ↦ hq ⟨p⟩

/-- **Proposition 2.1 (`\label{proposicion X}`, invariance characterization)**:
On `H(λ, μ, φ, ad_H^*)`, the symmetric non-degenerate bilinear form
`B(x + u + α, y + v + β) = α(y) + β(x) + B_A(u, v)` is invariant under the adjoint representation
if and only if:
1. `φ(x)(u)(y) = -B_A(λ(x, y), u)` for all `x, y ∈ H` and `u ∈ A`, and
2. `μ(x, y)(z) = μ(y, z)(x)` for all `x, y, z ∈ H`. -/
theorem lieInvariant_extLieBilinForm_iff {φ : H →ₗ[𝔽] (A →ₗ[𝔽] Dual 𝔽 H)}
    {lam : H →ₗ[𝔽] H →ₗ[𝔽] A} {mu : H →ₗ[𝔽] H →ₗ[𝔽] Dual 𝔽 H}
    (hcoc : IsExtCocycle φ lam mu) {B_A : LinearMap.BilinForm 𝔽 A} (hBA : B_A.IsSymm) :
    (extLieBilinForm hcoc B_A).lieInvariant (AbelianExtLieAlgebra hcoc) ↔
      (∀ (x y : H) (u : A), φ x u y = -B_A (lam x y) u) ∧
        (∀ (x y z : H), mu x y z = mu y z x) := by
  have hlam_skew : ∀ x y : H, lam y x = -lam x y := by
    intro x y
    have h0 := hcoc.alt_lam (x + y)
    simp only [map_add, LinearMap.add_apply, hcoc.alt_lam] at h0
    exact eq_neg_of_add_eq_zero_right (by simpa [add_comm] using h0)
  have hmu_skew : ∀ x y : H, mu y x = -mu x y := by
    intro x y
    have h0 := hcoc.alt_mu (x + y)
    simp only [map_add, LinearMap.add_apply, hcoc.alt_mu] at h0
    exact eq_neg_of_add_eq_zero_right (by simpa [add_comm] using h0)
  constructor
  · intro hinv
    refine ⟨fun x y u ↦ ?_, fun x y z ↦ ?_⟩
    · have h0 := hinv ⟨⟨x, 0, 0⟩⟩ ⟨⟨0, u, 0⟩⟩ ⟨⟨y, 0, 0⟩⟩
      simp only [extLieBilinForm_apply, AbelianExtLieAlgebra.bracket_toExt, extBracket_h,
        extBracket_a, extBracket_i, map_zero, LinearMap.zero_apply, zero_add, add_zero,
        sub_zero, lie_zero] at h0
      rw [hBA.eq u (lam x y)] at h0
      exact h0
    · have h0 := hinv ⟨⟨x, 0, 0⟩⟩ ⟨⟨y, 0, 0⟩⟩ ⟨⟨z, 0, 0⟩⟩
      simp only [extLieBilinForm_apply, AbelianExtLieAlgebra.bracket_toExt, extBracket_h,
        extBracket_a, extBracket_i, map_zero, LinearMap.zero_apply, zero_add, add_zero,
        sub_zero, lie_zero] at h0
      have h1 : mu x z y = -mu z x y := by
        simp only [hmu_skew z x, LinearMap.neg_apply]
      have h' := hinv ⟨⟨z, 0, 0⟩⟩ ⟨⟨x, 0, 0⟩⟩ ⟨⟨y, 0, 0⟩⟩
      simp only [extLieBilinForm_apply, AbelianExtLieAlgebra.bracket_toExt, extBracket_h,
        extBracket_a, extBracket_i, map_zero, LinearMap.zero_apply, zero_add, add_zero,
        sub_zero, lie_zero] at h'
      have h3 : mu y z x = -mu z y x := by
        simp only [hmu_skew z y, LinearMap.neg_apply]
      rw [h1, h', ← h3, neg_neg] at h0
      exact h0
  · rintro ⟨hφ_lam, hmu_cyc⟩
    intro p q r
    simp only [extLieBilinForm_apply, AbelianExtLieAlgebra.bracket_toExt, extBracket_h,
      extBracket_a, extBracket_i, LinearMap.add_apply, LinearMap.sub_apply, Module.Dual.lie_apply]
    have h1 : φ p.toExt.h q.toExt.a r.toExt.h = -B_A (lam p.toExt.h r.toExt.h) q.toExt.a :=
      hφ_lam p.toExt.h r.toExt.h q.toExt.a
    have h2 : φ q.toExt.h p.toExt.a r.toExt.h = -B_A (lam q.toExt.h r.toExt.h) p.toExt.a :=
      hφ_lam q.toExt.h r.toExt.h p.toExt.a
    have h3 : φ p.toExt.h r.toExt.a q.toExt.h = -B_A (lam p.toExt.h q.toExt.h) r.toExt.a :=
      hφ_lam p.toExt.h q.toExt.h r.toExt.a
    have h4 : φ r.toExt.h p.toExt.a q.toExt.h = -B_A (lam r.toExt.h q.toExt.h) p.toExt.a :=
      hφ_lam r.toExt.h q.toExt.h p.toExt.a
    have h5 : B_A q.toExt.a (lam p.toExt.h r.toExt.h) = B_A (lam p.toExt.h r.toExt.h) q.toExt.a :=
      hBA.eq _ _
    have h6 : lam r.toExt.h q.toExt.h = -lam q.toExt.h r.toExt.h := hlam_skew _ _
    have h7 : mu p.toExt.h r.toExt.h q.toExt.h = -mu p.toExt.h q.toExt.h r.toExt.h := by
      have hc1 : mu p.toExt.h r.toExt.h q.toExt.h = mu r.toExt.h q.toExt.h p.toExt.h :=
        hmu_cyc _ _ _
      have hc2 : mu r.toExt.h q.toExt.h p.toExt.h = -mu q.toExt.h r.toExt.h p.toExt.h := by
        rw [hmu_skew r.toExt.h q.toExt.h, LinearMap.neg_apply, neg_neg]
      have hc3 : mu q.toExt.h r.toExt.h p.toExt.h = mu p.toExt.h q.toExt.h r.toExt.h :=
        (hmu_cyc _ _ _).symm
      exact hc1.trans (hc2.trans (by rw [hc3]))
    have h8 : ⁅q.toExt.h, r.toExt.h⁆ = -⁅r.toExt.h, q.toExt.h⁆ := (lie_skew _ _).symm
    rw [h1, h2, h3, h4, h5, h6, map_neg, LinearMap.neg_apply, h7, h8, map_neg]
    ring

end InvariancePropX

section LambdaPhiAndSufficient

variable {𝔽 H A : Type*} [Field 𝔽]
  [LieRing H] [LieAlgebra 𝔽 H]
  [AddCommGroup A] [Module 𝔽 A] [FiniteDimensional 𝔽 A]

/-- Auxiliary linear functional `u ↦ -φ(x)(u)(y)` on `A` used to define `lambdaPhi`. -/
def dualTarget (φ : H →ₗ[𝔽] (A →ₗ[𝔽] Dual 𝔽 H)) (x y : H) : Dual 𝔽 A where
  toFun u := -φ x u y
  map_add' u v := by simp only [map_add, LinearMap.add_apply]; ring
  map_smul' r u := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- **Proposition 2.2**: Given `φ : H →ₗ[𝔽] (A →ₗ[𝔽] H*)` and a non-degenerate
symmetric bilinear form `B_A` on `A`, the unique bilinear map `λ_φ : H →ₗ[𝔽] H →ₗ[𝔽] A`
characterized by `φ(x)(u)(y) = -B_A(λ_φ(x, y), u)`. -/
noncomputable def lambdaPhi (B_A : LinearMap.BilinForm 𝔽 A) (hBA_nd : B_A.Nondegenerate)
    (φ : H →ₗ[𝔽] (A →ₗ[𝔽] Dual 𝔽 H)) : H →ₗ[𝔽] H →ₗ[𝔽] A where
  toFun x :=
    { toFun := fun y ↦ (B_A.toDual hBA_nd).symm (dualTarget φ x y)
      map_add' := fun y₁ y₂ ↦ by
        apply (B_A.toDual hBA_nd).injective
        ext u
        simp only [map_add, LinearMap.add_apply, LinearEquiv.apply_symm_apply,
          dualTarget, LinearMap.coe_mk, AddHom.coe_mk]
        ring
      map_smul' := fun r y ↦ by
        apply (B_A.toDual hBA_nd).injective
        ext u
        simp [dualTarget, map_smul] }
  map_add' x₁ x₂ := by
    ext y
    apply (B_A.toDual hBA_nd).injective
    ext u
    simp only [map_add, LinearMap.add_apply, LinearEquiv.apply_symm_apply,
      dualTarget, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  map_smul' r x := by
    ext y
    apply (B_A.toDual hBA_nd).injective
    ext u
    simp [dualTarget, map_smul]

/-- Defining property of `lambdaPhi` (Proposition 2.2): `φ(x)(u)(y) = -B_A(λ_φ(x, y), u)`. -/
theorem lambdaPhi_spec (B_A : LinearMap.BilinForm 𝔽 A) (hBA_nd : B_A.Nondegenerate)
    (φ : H →ₗ[𝔽] (A →ₗ[𝔽] Dual 𝔽 H)) (x y : H) (u : A) :
    φ x u y = -B_A (lambdaPhi B_A hBA_nd φ x y) u := by
  have h := congrArg (fun f : Dual 𝔽 A ↦ f u)
    ((B_A.toDual hBA_nd).apply_symm_apply (dualTarget φ x y))
  change B_A (lambdaPhi B_A hBA_nd φ x y) u = -φ x u y at h
  exact neg_eq_iff_eq_neg.mp h.symm

/-- Uniqueness of `lambdaPhi` (Proposition 2.2). -/
theorem lambdaPhi_unique (B_A : LinearMap.BilinForm 𝔽 A) (hBA_nd : B_A.Nondegenerate)
    (φ : H →ₗ[𝔽] (A →ₗ[𝔽] Dual 𝔽 H)) (lam' : H →ₗ[𝔽] H →ₗ[𝔽] A)
    (hlam' : ∀ (x y : H) (u : A), φ x u y = -B_A (lam' x y) u) :
    lam' = lambdaPhi B_A hBA_nd φ := by
  ext x y
  apply sub_eq_zero.mp
  apply hBA_nd.1
  intro u
  simp only [map_sub, LinearMap.sub_apply]
  have h1 := hlam' x y u
  have h2 := lambdaPhi_spec B_A hBA_nd φ x y u
  exact sub_eq_zero.mpr (neg_inj.mp (h1.symm.trans h2))

private lemma bilinForm_compl₁₂_apply {R M₁ M₂ : Type*} [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    (B : LinearMap.BilinForm R M₂) (f : M₁ →ₗ[R] M₂) (x y : M₁) :
    B.compl₁₂ f f x y = B (f x) (f y) := rfl

private lemma pullback_invariantMetric {L₁ L₂ : Type*}
    [LieRing L₁] [LieAlgebra 𝔽 L₁] [LieRing L₂] [LieAlgebra 𝔽 L₂]
    (Ψ : L₁ ≃ₗ⁅𝔽⁆ L₂) (B' : LinearMap.BilinForm 𝔽 L₂)
    (hB'_symm : B'.IsSymm) (hB'_nd : B'.Nondegenerate) (hB'_inv : B'.lieInvariant L₂) :
    ∃ B : LinearMap.BilinForm 𝔽 L₁,
      B.IsSymm ∧ B.Nondegenerate ∧ B.lieInvariant L₁ := by
  let e : L₁ ≃ L₂ := Ψ.toLinearEquiv.toEquiv
  let f : L₁ →ₗ[𝔽] L₂ := Ψ.toLinearEquiv.toLinearMap
  have hf_apply : ∀ q : L₁, f q = e q := fun _ ↦ rfl
  refine ⟨B'.compl₁₂ f f, ?_, ?_, ?_⟩
  · refine ⟨fun p q ↦ ?_⟩
    simp only [bilinForm_compl₁₂_apply, hf_apply]
    exact hB'_symm.eq (e p) (e q)
  · refine ⟨fun p hp ↦ e.injective ((hB'_nd.1 (e p) fun q' ↦ ?_).trans (map_zero Ψ).symm),
      fun q hq ↦ e.injective ((hB'_nd.2 (e q) fun p' ↦ ?_).trans (map_zero Ψ).symm)⟩
    · obtain ⟨q, rfl⟩ := e.surjective q'
      have h0 := hp q
      simpa only [bilinForm_compl₁₂_apply, hf_apply] using h0
    · obtain ⟨p, rfl⟩ := e.surjective p'
      have h0 := hq p
      simpa only [bilinForm_compl₁₂_apply, hf_apply] using h0
  · intro p q r
    simp only [bilinForm_compl₁₂_apply, hf_apply]
    change B' (Ψ ⁅p, q⁆) (Ψ r) = -B' (Ψ q) (Ψ ⁅p, r⁆)
    rw [LieEquiv.map_lie, LieEquiv.map_lie]
    exact hB'_inv (Ψ p) (Ψ q) (Ψ r)

/-- **Proposition 2.3**: Suppose `H(λ, μ, φ, ad_H^*)` satisfies the cyclic
condition `μ(x, y)(z) = μ(y, z)(x)`. If there exists `L : H →ₗ[𝔽] A` with `e_φ(L) = 0` and
`λ_φ = λ + d_a(L)`, then `H(λ, μ, φ, ad_H^*)` admits an invariant metric. -/
theorem admits_invariantMetric_of_coboundary_ker [FiniteDimensional 𝔽 H]
    {φ : H →ₗ[𝔽] (A →ₗ[𝔽] Dual 𝔽 H)}
    {lam : H →ₗ[𝔽] H →ₗ[𝔽] A} {mu : H →ₗ[𝔽] H →ₗ[𝔽] Dual 𝔽 H}
    (hcoc : IsExtCocycle φ lam mu)
    (hmu_cyc : ∀ x y z : H, mu x y z = mu y z x)
    (B_A : LinearMap.BilinForm 𝔽 A) (hBA_nd : B_A.Nondegenerate) (hBA_symm : B_A.IsSymm)
    (L : H →ₗ[𝔽] A)
    (heL : ePhiOne φ L = 0)
    (hlam_eq : lambdaPhi B_A hBA_nd φ = lam + dTrivialOne L) :
    ∃ B : LinearMap.BilinForm 𝔽 (AbelianExtLieAlgebra hcoc),
      B.IsSymm ∧ B.Nondegenerate ∧ B.lieInvariant (AbelianExtLieAlgebra hcoc) := by
  have hmu_eq : mu = mu + ePhiOne φ L + dModOne (0 : H →ₗ[𝔽] Dual 𝔽 H) := by
    rw [heL, add_zero]
    ext x y z
    simp
  have hcoc' : IsExtCocycle φ (lambdaPhi B_A hBA_nd φ) mu := by
    rw [hlam_eq, hmu_eq]
    exact hcoc.add_coboundary L 0
  let Ψ : AbelianExtLieAlgebra hcoc ≃ₗ⁅𝔽⁆ AbelianExtLieAlgebra hcoc' :=
    cohomologous_lieEquiv hcoc hcoc' L 0 hlam_eq hmu_eq
  exact pullback_invariantMetric Ψ (extLieBilinForm hcoc' B_A)
    (isSymm_extLieBilinForm hcoc' hBA_symm)
    (nondegenerate_extLieBilinForm hcoc' hBA_nd)
    ((lieInvariant_extLieBilinForm_iff hcoc' hBA_symm).mpr
      ⟨fun x y u ↦ lambdaPhi_spec B_A hBA_nd φ x y u, hmu_cyc⟩)

/-- **Proposition 2.4**: Suppose `H(λ, μ, φ, ad_H^*)` satisfies the cyclic
condition `μ(x, y)(z) = μ(y, z)(x)`. If there exists `L : H →ₗ[𝔽] A` with `λ_φ = λ + d_a(L)` and
`B_A(λ_φ(y, z), L(x)) = B_A(λ_φ(x, y), L(z))` for all `x, y, z ∈ H`, then `H(λ, μ, φ, ad_H^*)`
admits an invariant metric. -/
theorem admits_invariantMetric_of_coboundary_cyclic [FiniteDimensional 𝔽 H]
    {φ : H →ₗ[𝔽] (A →ₗ[𝔽] Dual 𝔽 H)}
    {lam : H →ₗ[𝔽] H →ₗ[𝔽] A} {mu : H →ₗ[𝔽] H →ₗ[𝔽] Dual 𝔽 H}
    (hcoc : IsExtCocycle φ lam mu)
    (hmu_cyc : ∀ x y z : H, mu x y z = mu y z x)
    (B_A : LinearMap.BilinForm 𝔽 A) (hBA_nd : B_A.Nondegenerate) (hBA_symm : B_A.IsSymm)
    (L : H →ₗ[𝔽] A)
    (hlam_eq : lambdaPhi B_A hBA_nd φ = lam + dTrivialOne L)
    (hcyclic : ∀ x y z : H,
      B_A (lambdaPhi B_A hBA_nd φ y z) (L x) = B_A (lambdaPhi B_A hBA_nd φ x y) (L z)) :
    ∃ B : LinearMap.BilinForm 𝔽 (AbelianExtLieAlgebra hcoc),
      B.IsSymm ∧ B.Nondegenerate ∧ B.lieInvariant (AbelianExtLieAlgebra hcoc) := by
  let mu' : H →ₗ[𝔽] H →ₗ[𝔽] Dual 𝔽 H := mu + ePhiOne φ L
  have hmu_eq : mu' = mu + ePhiOne φ L + dModOne (0 : H →ₗ[𝔽] Dual 𝔽 H) := by
    ext x y z
    simp [mu']
  have hcoc' : IsExtCocycle φ (lambdaPhi B_A hBA_nd φ) mu' := by
    rw [hlam_eq, hmu_eq]
    exact hcoc.add_coboundary L 0
  have hlamPhi_skew : ∀ x y : H, lambdaPhi B_A hBA_nd φ y x = -lambdaPhi B_A hBA_nd φ x y := by
    intro x y
    have halt : ∀ w : H, lambdaPhi B_A hBA_nd φ w w = 0 := by
      intro w
      simp [hlam_eq, hcoc.alt_lam]
    have h0 := halt (x + y)
    simp only [map_add, LinearMap.add_apply, halt] at h0
    exact eq_neg_of_add_eq_zero_right (by simpa [add_comm] using h0)
  have hmu'_cyc : ∀ x y z : H, mu' x y z = mu' y z x := by
    intro x y z
    simp only [mu', LinearMap.add_apply, ePhiOne_apply, LinearMap.sub_apply]
    rw [hmu_cyc x y z,
      lambdaPhi_spec B_A hBA_nd φ x z (L y), lambdaPhi_spec B_A hBA_nd φ y z (L x),
      lambdaPhi_spec B_A hBA_nd φ y x (L z), lambdaPhi_spec B_A hBA_nd φ z x (L y),
      hlamPhi_skew x y, hlamPhi_skew x z, map_neg, LinearMap.neg_apply,
      hcyclic x y z, hcyclic z x y, map_neg, LinearMap.neg_apply]
    ring
  let Ψ : AbelianExtLieAlgebra hcoc ≃ₗ⁅𝔽⁆ AbelianExtLieAlgebra hcoc' :=
    cohomologous_lieEquiv hcoc hcoc' L 0 hlam_eq hmu_eq
  exact pullback_invariantMetric Ψ (extLieBilinForm hcoc' B_A)
    (isSymm_extLieBilinForm hcoc' hBA_symm)
    (nondegenerate_extLieBilinForm hcoc' hBA_nd)
    ((lieInvariant_extLieBilinForm_iff hcoc' hBA_symm).mpr
      ⟨fun x y u ↦ lambdaPhi_spec B_A hBA_nd φ x y u, hmu'_cyc⟩)

end LambdaPhiAndSufficient

end Papers.arxiv_2409_09017
