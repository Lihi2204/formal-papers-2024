module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Schenzel, "A note on Deligne's
   formula", arXiv:2406.18185, https://arxiv.org/abs/2406.18185, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107754. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.LocalCohomology.IdealTransform
public import PaperLib.RingTheory.LocalCohomology.Principal
public import Mathlib.Algebra.TrivSqZeroExt.Ideal
public import Papers.arxiv_2406_18185.NagataHull

/-!
# Nagata Idealization of Formal Power Series by the Residue-Field Injective Hull

Let `K` be a field, `R = K⟦X⟧` (`PowerSeries K`) the univariate formal power series ring over `K`,
and `E = E_R(K)` (`Papers.arxiv_2406_18185.residueFieldHull K`, constructed in `NagataHull`) the
injective hull of the residue field `K` over `R`. Following M. Nagata's principle of idealization,
we form `S = R ⋉ E = TrivSqZeroExt (PowerSeries K) (residueFieldHull K)`
(`Papers.arxiv_2406_18185.nagataIdealization K`) with principal ideal `J = (X, 0)S`
(`Papers.arxiv_2406_18185.nagataPrincipalIdeal K`).

This module establishes the algebraic and local-cohomological assertions of Example
in Peter Schenzel, *A note on Deligne's formula* (`arXiv:2406.18185`,
`arx-del.tex`, lines 526–544) under standard Lean axioms:

1. **Faith's self-injectivity theorem for `S = R ⋉ E`**:
   - Equipping `Hom_R(S, E)` (`NagataDual K`) with `(s • ψ)(t) = ψ(s * t)`, the map
     `(r, e) ↦ ((r', e') ↦ r • e' + r' • e)` gives explicit `S`-linear isomorphisms
     `nagataSelfDualEquiv : S ≃ₗ[S] Hom_R(S, E)` and `homLinearEquivNagata : Hom_R(S, E) ≃ₗ[S] S`,
     establishing `Module.Injective S S` (`instModuleInjectiveNagataIdealization`).

2. **Torsion, non-injectivity of `Γ_J(S)`, ideal transform `D_J(S) ⊊ S_{(X,0)}`, and unbounded
   `(X, 0)`-torsion**:
   - `Γ_J(S) = 0 ⋉ E` (`powerTorsion_nagataPrincipalIdeal`) is *not* injective as an `S`-module
     (`not_injective_powerTorsion_nagataPrincipalIdeal`).
   - `D_J(S) ≃ₗ[PowerSeries K] PowerSeries K` (`idealTransformNagataEquiv`), whereas
     `S_{(X,0)} ≃ₗ[PowerSeries K] LocalizedModule (.powers X) (PowerSeries K)`
     (`localizedNagataEquivLocalizedPowerSeries`), and the canonical comparison `D_J(S) → S_{(X,0)}`
     is injective (`injective_idealTransformToLocalizedNagata`) but not surjective
     (`not_surjective_idealTransformToLocalizedNagata`,
     `range_idealTransformToLocalizedNagata_lt_top`), and `H^1_J(S) = 0`
     (`isZero_localCohomology_one_nagataIdealization`).
   - For every `t ≥ 1`, `(0 :_S (X, 0)^t) = 0 ⋉ (0 :_E X^t)` (`torsionBy_nagataGen_pow_succ`),
     this chain is strictly increasing (`torsionBy_nagataGen_pow_strictMono`), and `S` does not
     have bounded `(X, 0)`-power torsion (`not_hasBoundedPowTorsion_nagataIdealization`).

## Main declarations

- `Papers.arxiv_2406_18185.nagataIdealization`, `Papers.arxiv_2406_18185.nagataGen`,
  `Papers.arxiv_2406_18185.nagataPrincipalIdeal`
- `Papers.arxiv_2406_18185.NagataDual`, `Papers.arxiv_2406_18185.nagataSelfDualEquiv`,
  `Papers.arxiv_2406_18185.homLinearEquivNagata`,
  `Papers.arxiv_2406_18185.instModuleInjectiveNagataIdealization`
- `Papers.arxiv_2406_18185.powerTorsion_nagataPrincipalIdeal`,
  `Papers.arxiv_2406_18185.not_injective_powerTorsion_nagataPrincipalIdeal`
- `Papers.arxiv_2406_18185.idealTransformNagataEquiv`,
  `Papers.arxiv_2406_18185.localizedNagataEquivLocalizedPowerSeries`,
  `Papers.arxiv_2406_18185.idealTransformToLocalizedNagata`,
  `Papers.arxiv_2406_18185.injective_idealTransformToLocalizedNagata`,
  `Papers.arxiv_2406_18185.not_surjective_idealTransformToLocalizedNagata`,
  `Papers.arxiv_2406_18185.range_idealTransformToLocalizedNagata_lt_top`,
  `Papers.arxiv_2406_18185.isZero_localCohomology_one_nagataIdealization`
- `Papers.arxiv_2406_18185.torsionBy_nagataGen_pow_succ`,
  `Papers.arxiv_2406_18185.torsionBy_nagataGen_pow_strictMono`,
  `Papers.arxiv_2406_18185.not_hasBoundedPowTorsion_nagataIdealization`

## Source correspondence

In `arx-del.tex` (`arXiv:2406.18185`), Example
(lines 526–544):
- Nagata idealization `S = R ⋉ E`: `Papers.arxiv_2406_18185.nagataIdealization`.
- Faith's `S`-module isomorphism `Hom_R(S, E) ≅ S` and self-injectivity of `S`:
  `Papers.arxiv_2406_18185.nagataSelfDualEquiv`,
  `Papers.arxiv_2406_18185.homLinearEquivNagata`,
  `Papers.arxiv_2406_18185.instModuleInjectiveNagataIdealization`.
- Principal ideal `J = (X, 0)S`, torsion identification `Γ_J(S) = 0 ⋉ E`, and non-injectivity of
  `Γ_J(S)` over `S`: `Papers.arxiv_2406_18185.nagataPrincipalIdeal`,
  `Papers.arxiv_2406_18185.powerTorsion_nagataPrincipalIdeal`,
  `Papers.arxiv_2406_18185.not_injective_powerTorsion_nagataPrincipalIdeal`.
- Ideal transform `D_J(S) ≅ R`, localization `S_{(X,0)} ≅ R_X`, and strict inclusion
  `D_J(S) ⊊ S_{(X,0)}`: `Papers.arxiv_2406_18185.idealTransformNagataEquiv`,
  `Papers.arxiv_2406_18185.localizedNagataEquivLocalizedPowerSeries`,
  `Papers.arxiv_2406_18185.idealTransformToLocalizedNagata`,
  `Papers.arxiv_2406_18185.injective_idealTransformToLocalizedNagata`,
  `Papers.arxiv_2406_18185.not_surjective_idealTransformToLocalizedNagata`,
  `Papers.arxiv_2406_18185.range_idealTransformToLocalizedNagata_lt_top`,
  `Papers.arxiv_2406_18185.isZero_localCohomology_one_nagataIdealization`.
- Annihilator formula `0 :_S (X, 0)^t = 0 ⋉ (0 :_E X^t)` (`t > 0`), non-stabilization, and
  unbounded `(X, 0)`-torsion: `Papers.arxiv_2406_18185.torsionBy_nagataGen_pow_succ`,
  `Papers.arxiv_2406_18185.torsionBy_nagataGen_pow_strictMono`,
  `Papers.arxiv_2406_18185.not_hasBoundedPowTorsion_nagataIdealization`.

## Formalization Notes

None. (Line 531 of `arx-del.tex` prints `(r, r) \cdot (r', e') =
(rr', re' + r'e)` for the idealization product `(r, e) \cdot (r', e')`; `TrivSqZeroExt` implements
the standard Nagata idealization multiplication `(r, e) * (r', e') = (r * r', r • e' + r' • e)`.)
-/

public section

universe u

namespace TrivSqZeroExt

/-- The ideal `I ⋉ N = {(r, m) | r ∈ I ∧ m ∈ N}` of `TrivSqZeroExt R M` for an ideal `I` of `R`
and an `R`-submodule `N` of `M` satisfying `I • M ⊆ N`. -/
def prodIdeal {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Module Rᵐᵒᵖ M]
    [IsCentralScalar R M] (I : Ideal R) (N : Submodule R M)
    (h : ∀ r ∈ I, ∀ m : M, r • m ∈ N) : Ideal (TrivSqZeroExt R M) where
  carrier := {s | s.fst ∈ I ∧ s.snd ∈ N}
  add_mem' := fun ha hb ↦ ⟨I.add_mem ha.1 hb.1, N.add_mem ha.2 hb.2⟩
  zero_mem' := ⟨I.zero_mem, N.zero_mem⟩
  smul_mem' := fun c x hx ↦ ⟨I.mul_mem_left c.fst hx.1, by
    change c.fst • x.snd + MulOpposite.op x.fst • c.snd ∈ N
    rw [op_smul_eq_smul]
    exact N.add_mem (N.smul_mem c.fst hx.2) (h x.fst hx.1 c.snd)⟩

private theorem mem_prodIdeal_iff {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] {I : Ideal R} {N : Submodule R M}
    {h : ∀ r ∈ I, ∀ m : M, r • m ∈ N} {s : TrivSqZeroExt R M} :
    s ∈ prodIdeal I N h ↔ s.fst ∈ I ∧ s.snd ∈ N :=
  Iff.rfl

private theorem mem_kerIdeal_iff {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] {s : TrivSqZeroExt R M} :
    s ∈ kerIdeal R M ↔ s.fst = 0 :=
  Iff.rfl

private theorem inr_mem_kerIdeal {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] (m : M) :
    (inr m : TrivSqZeroExt R M) ∈ kerIdeal R M :=
  fst_inr R m

private theorem inl_mem_kerIdeal_iff {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module Rᵐᵒᵖ M] [IsCentralScalar R M] {r : R} :
    (inl r : TrivSqZeroExt R M) ∈ kerIdeal R M ↔ r = 0 := by
  simp [mem_kerIdeal_iff]

end TrivSqZeroExt

namespace Papers.arxiv_2406_18185

open PowerSeries

section NagataIdealization

open TrivSqZeroExt

variable (K : Type u) [Field K]

/-- Nagata's idealization `S = R ⋉ E = K⟦X⟧ ⋉ E_{K⟦X⟧}(K)` of `PowerSeries K` by the injective hull
`residueFieldHull K` of its residue field `K` (Example ). -/
noncomputable abbrev nagataIdealization : Type u :=
  TrivSqZeroExt (PowerSeries K) (residueFieldHull K)

/-- Principal generator `(X, 0) = TrivSqZeroExt.inl PowerSeries.X` in `nagataIdealization K`. -/
noncomputable def nagataGen : nagataIdealization K :=
  TrivSqZeroExt.inl (PowerSeries.X : PowerSeries K)

/-- Definitional unfolding of `nagataGen`. -/
theorem nagataGen_def :
    nagataGen K = TrivSqZeroExt.inl (PowerSeries.X : PowerSeries K) := by rfl

@[simp] theorem fst_nagataGen : (nagataGen K).fst = (PowerSeries.X : PowerSeries K) := by rfl
@[simp] theorem snd_nagataGen : (nagataGen K).snd = 0 := by rfl

@[simp] theorem nagataGen_pow (n : ℕ) :
    nagataGen K ^ n = TrivSqZeroExt.inl ((PowerSeries.X : PowerSeries K) ^ n) :=
  TrivSqZeroExt.inl_pow (M := residueFieldHull K) (PowerSeries.X : PowerSeries K) n

/-- The principal ideal `J = (X, 0)S` of `nagataIdealization K` studied in
Example . -/
noncomputable def nagataPrincipalIdeal : Ideal (nagataIdealization K) :=
  Ideal.span {nagataGen K}

/-- Definitional unfolding of `nagataPrincipalIdeal`. -/
theorem nagataPrincipalIdeal_def : nagataPrincipalIdeal K = Ideal.span {nagataGen K} := by rfl

/-- The generator `nagataGen K = (X, 0)` lies in `nagataPrincipalIdeal K = (X, 0)S`. -/
theorem nagataGen_mem_nagataPrincipalIdeal : nagataGen K ∈ nagataPrincipalIdeal K := by
  rw [nagataPrincipalIdeal_def]; exact Ideal.mem_span_singleton_self (nagataGen K)

/-- Bundled carrier for the `R`-linear dual `Hom_R(S, E)` equipped with its canonical `S`-module
structure `(s • ψ)(t) = ψ(s * t)` for Faith's self-injectivity theorem in
Example . -/
@[ext] structure NagataDual : Type u where
  /-- Underlying `PowerSeries K`-linear map `S →ₗ[PowerSeries K] E`. -/
  hom : nagataIdealization K →ₗ[PowerSeries K] residueFieldHull K

/-- Additive group structure on `NagataDual K`. -/
noncomputable instance instAddCommGroupNagataDual : AddCommGroup (NagataDual K) where
  zero := ⟨0⟩
  add ψ₁ ψ₂ := ⟨ψ₁.hom + ψ₂.hom⟩
  neg ψ := ⟨-ψ.hom⟩
  sub ψ₁ ψ₂ := ⟨ψ₁.hom - ψ₂.hom⟩
  nsmul n ψ := ⟨n • ψ.hom⟩
  zsmul z ψ := ⟨z • ψ.hom⟩
  add_assoc _ _ _ := NagataDual.ext (add_assoc _ _ _)
  zero_add _ := NagataDual.ext (zero_add _)
  add_zero _ := NagataDual.ext (add_zero _)
  nsmul_zero _ := NagataDual.ext (zero_smul _ _)
  nsmul_succ n ψ := NagataDual.ext (succ_nsmul ψ.hom n)
  sub_eq_add_neg _ _ := NagataDual.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := NagataDual.ext (zero_smul _ _)
  zsmul_succ' n ψ := NagataDual.ext (SubNegMonoid.zsmul_succ' n ψ.hom)
  zsmul_neg' n ψ := NagataDual.ext (SubNegMonoid.zsmul_neg' n ψ.hom)
  neg_add_cancel _ := NagataDual.ext (neg_add_cancel _)
  add_comm _ _ := NagataDual.ext (add_comm _ _)

@[simp] theorem NagataDual.hom_zero : (0 : NagataDual K).hom = 0 := by rfl

@[simp] theorem NagataDual.hom_add (ψ₁ ψ₂ : NagataDual K) :
    (ψ₁ + ψ₂).hom = ψ₁.hom + ψ₂.hom := by rfl

@[simp] theorem NagataDual.hom_neg (ψ : NagataDual K) : (-ψ).hom = -ψ.hom := by rfl

@[simp] theorem NagataDual.hom_sub (ψ₁ ψ₂ : NagataDual K) :
    (ψ₁ - ψ₂).hom = ψ₁.hom - ψ₂.hom := by rfl

/-- Base `PowerSeries K`-module structure on `NagataDual K`. -/
noncomputable instance instModulePowerSeriesNagataDual : Module (PowerSeries K) (NagataDual K) where
  smul r ψ := ⟨r • ψ.hom⟩
  one_smul _ := NagataDual.ext (one_smul _ _)
  mul_smul _ _ _ := NagataDual.ext (mul_smul _ _ _)
  smul_zero _ := NagataDual.ext (smul_zero _)
  smul_add _ _ _ := NagataDual.ext (smul_add _ _ _)
  add_smul _ _ _ := NagataDual.ext (add_smul _ _ _)
  zero_smul _ := NagataDual.ext (zero_smul _ _)

@[simp] theorem NagataDual.hom_smul_powerSeries (r : PowerSeries K) (ψ : NagataDual K) :
    (r • ψ).hom = r • ψ.hom := by rfl

/-- Canonical `PowerSeries K`-linear equivalence between `NagataDual K` and
`nagataIdealization K →ₗ[PowerSeries K] residueFieldHull K`. -/
def NagataDual.equivLinearMap :
    NagataDual K ≃ₗ[PowerSeries K]
      (nagataIdealization K →ₗ[PowerSeries K] residueFieldHull K) where
  toFun ψ := ψ.hom
  invFun φ := ⟨φ⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Canonical `S`-scalar multiplication on `NagataDual K = Hom_R(S, E)` via
`(s • ψ)(t) = ψ(s * t)`. -/
noncomputable instance instSMulNagataDual : SMul (nagataIdealization K) (NagataDual K) where
  smul s ψ := ⟨ψ.hom.comp (LinearMap.mulLeft (PowerSeries K) s)⟩

@[simp] theorem NagataDual.smul_apply (s : nagataIdealization K) (ψ : NagataDual K)
    (x : nagataIdealization K) : (s • ψ).hom x = ψ.hom (s * x) := by rfl

/-- Canonical `S`-module structure on `NagataDual K = Hom_R(S, E)`. -/
noncomputable instance instModuleNagataDual : Module (nagataIdealization K) (NagataDual K) where
  one_smul ψ := by ext x; change ψ.hom (1 * x) = ψ.hom x; rw [one_mul]
  mul_smul s₁ s₂ ψ := by
    ext x; change ψ.hom ((s₁ * s₂) * x) = ψ.hom (s₂ * (s₁ * x)); rw [mul_comm s₁ s₂, mul_assoc]
  smul_zero _ := by ext _; rfl
  smul_add _ _ _ := by ext _; rfl
  add_smul s₁ s₂ ψ := by
    ext x; change ψ.hom ((s₁ + s₂) * x) = ψ.hom (s₁ * x) + ψ.hom (s₂ * x); rw [add_mul, map_add]
  zero_smul ψ := by ext x; change ψ.hom (0 * x) = 0; rw [zero_mul, map_zero]

/-- Compatibility of the `PowerSeries K`-action and `nagataIdealization K`-action on
`NagataDual K`. -/
instance instIsScalarTowerNagataDual :
    IsScalarTower (PowerSeries K) (nagataIdealization K) (NagataDual K) where
  smul_assoc r s ψ := by
    ext x
    rw [NagataDual.smul_apply, NagataDual.hom_smul_powerSeries, LinearMap.smul_apply,
      NagataDual.smul_apply, Algebra.smul_mul_assoc, ψ.hom.map_smul]

/-- Forward `S`-linear map `S →ₗ[S] Hom_R(S, E)` sending `s = (r, e)` to `t ↦ (s * t).snd`. -/
noncomputable def toNagataDual :
    nagataIdealization K →ₗ[nagataIdealization K] NagataDual K where
  toFun s := ⟨(TrivSqZeroExt.sndHom (PowerSeries K) (residueFieldHull K)).comp
    (LinearMap.mulLeft (PowerSeries K) s)⟩
  map_add' s₁ s₂ := by
    ext x; change ((s₁ + s₂) * x).snd = (s₁ * x).snd + (s₂ * x).snd; rw [add_mul, snd_add]
  map_smul' s₁ s₂ := by
    ext x; change ((s₁ * s₂) * x).snd = (s₂ * (s₁ * x)).snd; rw [mul_comm s₁ s₂, mul_assoc]

@[simp] theorem toNagataDual_apply (s x : nagataIdealization K) :
    (toNagataDual K s).hom x = (s * x).snd := by rfl

/-- Bijectivity of `toNagataDual K : S →ₗ[S] Hom_R(S, E)`. -/
theorem bijective_toNagataDual : Function.Bijective (toNagataDual K) := by
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro s hs
    have he : s.snd = 0 := by simpa using congrArg (fun ψ : NagataDual K ↦ ψ.hom 1) hs
    have hr : s.fst = 0 := eq_of_smul_eq_smul (α := residueFieldHull K) fun e ↦ by
      simpa [he] using congrArg
        (fun ψ : NagataDual K ↦ ψ.hom (inr e : nagataIdealization K)) hs
    exact TrivSqZeroExt.ext hr he
  · intro ψ
    let φ : Module.End (PowerSeries K) (residueFieldHull K) :=
      ψ.hom.comp (TrivSqZeroExt.inrHom (PowerSeries K) (residueFieldHull K))
    obtain ⟨r, hr⟩ := residueFieldHull.exists_smul_eq_of_end φ
    refine ⟨inl r + inr (ψ.hom 1), ?_⟩; ext x
    have hx : x = x.fst • (1 : nagataIdealization K) + inr x.snd := by ext <;> simp
    have hψx : ψ.hom x = x.fst • ψ.hom 1 + r • x.snd := by
      calc
        ψ.hom x = ψ.hom (x.fst • (1 : nagataIdealization K) + inr x.snd) := congrArg ψ.hom hx
        _ = ψ.hom (x.fst • (1 : nagataIdealization K)) + ψ.hom (inr x.snd) := ψ.hom.map_add _ _
        _ = x.fst • ψ.hom 1 + r • x.snd := by rw [ψ.hom.map_smul]; congr 1; exact hr x.snd
    rw [hψx, toNagataDual_apply]; simp [op_smul_eq_smul, add_comm]

/-- **Faith's self-duality isomorphism.** Canonical `S`-linear isomorphism
`S ≃ₗ[S] Hom_R(S, E)` sending `(r, e)` to `(r', e') ↦ r • e' + r' • e`. -/
noncomputable def nagataSelfDualEquiv :
    nagataIdealization K ≃ₗ[nagataIdealization K] NagataDual K :=
  LinearEquiv.ofBijective (toNagataDual K) (bijective_toNagataDual K)

/-- Definitional unfolding of `nagataSelfDualEquiv`. -/
theorem nagataSelfDualEquiv_def :
    (nagataSelfDualEquiv K).toLinearMap = toNagataDual K := by rfl

@[simp] theorem nagataSelfDualEquiv_apply (s x : nagataIdealization K) :
    (nagataSelfDualEquiv K s).hom x = (s * x).snd := by rfl

/-- Symmetric form `Hom_R(S, E) ≃ₗ[S] S` matching the statement `Hom_R(S, E) ≅ S` in
Example . -/
noncomputable def homLinearEquivNagata :
    NagataDual K ≃ₗ[nagataIdealization K] nagataIdealization K :=
  (nagataSelfDualEquiv K).symm

/-- Definitional unfolding of `homLinearEquivNagata`. -/
theorem homLinearEquivNagata_def :
    homLinearEquivNagata K = (nagataSelfDualEquiv K).symm := by rfl

@[simp] theorem homLinearEquivNagata_symm :
    (homLinearEquivNagata K).symm = nagataSelfDualEquiv K := by rfl

/-- `Hom_R(S, E)` (`NagataDual K`) is an injective `S`-module by Hom-restriction adjunction from
`Module.Injective (PowerSeries K) (residueFieldHull K)`. -/
noncomputable instance instModuleInjectiveNagataDual :
    Module.Injective (nagataIdealization K) (NagataDual K) := by
  apply Module.Baer.injective; intro I g
  let gR : I.restrictScalars (PowerSeries K) →ₗ[PowerSeries K] residueFieldHull K :=
    { toFun := fun x ↦ (g ⟨x.1, x.2⟩).hom 1
      map_add' := fun x y ↦ by
        have hxy : (⟨(x + y).1, (x + y).2⟩ : I) = ⟨x.1, x.2⟩ + ⟨y.1, y.2⟩ := rfl
        rw [hxy, g.map_add, NagataDual.hom_add, LinearMap.add_apply]
      map_smul' := fun r x ↦ by
        have hrx : (⟨(r • x).1, (r • x).2⟩ : I) =
            (algebraMap (PowerSeries K) (nagataIdealization K) r) • (⟨x.1, x.2⟩ : I) :=
          Subtype.ext (algebraMap_smul (nagataIdealization K) r x.1).symm
        rw [RingHom.id_apply, hrx, g.map_smul, algebraMap_smul, NagataDual.hom_smul_powerSeries,
          LinearMap.smul_apply] }
  obtain ⟨h, hh⟩ := Module.Injective.extension_property (PowerSeries K) (residueFieldHull K) _ _
    (I.restrictScalars (PowerSeries K)).subtype (Submodule.injective_subtype _) gR
  let G : nagataIdealization K →ₗ[nagataIdealization K] NagataDual K :=
    { toFun := fun s ↦ ⟨h.comp (LinearMap.mulLeft (PowerSeries K) s)⟩
      map_add' := fun s₁ s₂ ↦ by
        ext x; change h ((s₁ + s₂) * x) = h (s₁ * x) + h (s₂ * x); rw [add_mul, map_add]
      map_smul' := fun c s ↦ by
        ext x; change h ((c * s) * x) = h (s * (c * x)); rw [mul_comm c s, mul_assoc] }
  refine ⟨G, fun a ha ↦ ?_⟩; ext x
  have hxa : x * a ∈ I := I.mul_mem_left x ha
  have h1 : h (x * a) = (g ⟨x * a, hxa⟩).hom 1 := LinearMap.congr_fun hh ⟨x * a, hxa⟩
  have h2 : g ⟨x * a, hxa⟩ = x • g ⟨a, ha⟩ := g.map_smul x ⟨a, ha⟩
  change h (a * x) = (g ⟨a, ha⟩).hom x
  rw [mul_comm a x, h1, h2, NagataDual.smul_apply, mul_one]

/-- **Faith's self-injectivity theorem for `S = K⟦X⟧ ⋉ E_{K⟦X⟧}(K)`.**
The commutative ring `nagataIdealization K` is self-injective (`Module.Injective S S`). -/
noncomputable instance instModuleInjectiveNagataIdealization :
    Module.Injective (nagataIdealization K) (nagataIdealization K) := by
  apply Module.Baer.injective; intro I g
  obtain ⟨G, hG⟩ := Module.Baer.of_injective (instModuleInjectiveNagataDual K) I
    ((nagataSelfDualEquiv K).toLinearMap.comp g)
  refine ⟨(homLinearEquivNagata K).toLinearMap.comp G, fun x hx ↦ ?_⟩
  rw [LinearMap.comp_apply, hG x hx, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap, homLinearEquivNagata_def, LinearEquiv.symm_apply_apply]

end NagataIdealization

section LocalCohomologyCounterexample

open CategoryTheory TrivSqZeroExt

variable (K : Type u) [Field K]

/-- Action of `(X, 0)^t` on an element `s = (r, e) ∈ S`:
`nagataGen K ^ t * s = (X^t * r, X^t • e)`. -/
theorem nagataGen_pow_mul (t : ℕ) (s : nagataIdealization K) :
    nagataGen K ^ t * s = (X ^ t * s.fst, (X : PowerSeries K) ^ t • s.snd) := by
  rw [nagataGen_pow]; ext <;> simp

/-- Exact annihilator formula `(0 :_S (X, 0)^t) = 0 ⋉ (0 :_E X^t)` for every `t : ℕ`
(Example , line 541). -/
theorem mem_torsionBy_nagataGen_pow_iff (t : ℕ) {s : nagataIdealization K} :
    s ∈ Submodule.torsionBy (nagataIdealization K) (nagataIdealization K) (nagataGen K ^ t) ↔
      s.fst = 0 ∧
        s.snd ∈ Submodule.torsionBy (PowerSeries K) (residueFieldHull K) (X ^ t) := by
  rw [Submodule.mem_torsionBy_iff, Submodule.mem_torsionBy_iff, smul_eq_mul, nagataGen_pow_mul]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · exact ⟨(mul_eq_zero.mp (congrArg fst h)).resolve_left (pow_ne_zero t PowerSeries.X_ne_zero),
      congrArg snd h⟩
  · ext
    · simp [h1]
    · exact h2

/-- Ideal equality `0 :_S (X, 0)^t = 0 ⋉ (0 :_E X^t)` for `t + 1 > 0` via `TrivSqZeroExt.prodIdeal`
(Example , line 541). -/
theorem torsionBy_nagataGen_pow_succ (t : ℕ) :
    Submodule.torsionBy (nagataIdealization K) (nagataIdealization K) (nagataGen K ^ (t + 1)) =
      TrivSqZeroExt.prodIdeal (⊥ : Ideal (PowerSeries K))
        (Submodule.torsionBy (PowerSeries K) (residueFieldHull K) (X ^ (t + 1)))
        (fun r hr m ↦ by
          rw [Ideal.mem_bot.mp hr, zero_smul]; exact Submodule.zero_mem _) := by
  ext s; rw [mem_torsionBy_nagataGen_pow_iff K (t + 1), TrivSqZeroExt.mem_prodIdeal_iff,
    Ideal.mem_bot]

/-- The ascending sequence of annihilator ideals `(0 :_S (X, 0)^{t+1})` (`t : ℕ`) is strictly
increasing (never stabilizes). -/
theorem torsionBy_nagataGen_pow_strictMono :
    StrictMono (fun t : ℕ ↦
      Submodule.torsionBy (nagataIdealization K) (nagataIdealization K)
        (nagataGen K ^ (t + 1))) := by
  refine strictMono_nat_of_lt_succ fun t ↦ lt_of_le_of_ne
    (Submodule.torsionBy_le_torsionBy_of_dvd _ _ (pow_dvd_pow (nagataGen K) (Nat.le_succ _))) ?_
  intro heq
  let s : nagataIdealization K := inr (residueFieldHull.invXPow K (t + 2))
  have hs_mem : s ∈ Submodule.torsionBy (nagataIdealization K) (nagataIdealization K)
      (nagataGen K ^ (t + 2)) :=
    (mem_torsionBy_nagataGen_pow_iff K (t + 2)).mpr
      ⟨rfl, residueFieldHull.X_pow_smul_invXPow_self (t + 2)⟩
  rw [← heq, mem_torsionBy_nagataGen_pow_iff K (t + 1)] at hs_mem
  exact residueFieldHull.invXPow_succ_not_mem_torsionBy (t + 1) hs_mem.2

/-- **Unbounded `(X, 0)`-power torsion (, lines 541–542).**
`S = K⟦X⟧ ⋉ E_{K⟦X⟧}(K)` does not have bounded `(X, 0)`-power torsion. -/
theorem not_hasBoundedPowTorsion_nagataIdealization :
    ¬ Module.HasBoundedPowTorsion (nagataIdealization K) (nagataGen K) (nagataIdealization K) := by
  rw [Module.hasBoundedPowTorsion_iff]; rintro ⟨k₀, hk₀⟩
  let s : nagataIdealization K := inr (residueFieldHull.invXPow K (k₀ + 1))
  have hs : s ∈ Submodule.torsionBy (nagataIdealization K) (nagataIdealization K)
      (nagataGen K ^ (k₀ + 1)) :=
    (mem_torsionBy_nagataGen_pow_iff K (k₀ + 1)).mpr
      ⟨rfl, residueFieldHull.X_pow_smul_invXPow_self (k₀ + 1)⟩
  have hs0 : nagataGen K ^ k₀ • s = 0 :=
    (Submodule.mem_torsionBy_iff _ _).mp (hk₀ (k₀ + 1) hs)
  rw [smul_eq_mul, nagataGen_pow_mul] at hs0
  exact residueFieldHull.invXPow_succ_not_mem_torsionBy k₀ (congrArg snd hs0)

/-- **Identification of `Γ_J(S) = 0 ⋉ E` (, line 535).**
For `J = (X, 0)S`, the `J`-power torsion ideal `J.powerTorsion S` equals the square-zero
augmentation ideal `TrivSqZeroExt.kerIdeal (PowerSeries K) (residueFieldHull K)`. -/
theorem powerTorsion_nagataPrincipalIdeal :
    (nagataPrincipalIdeal K).powerTorsion (nagataIdealization K) =
      TrivSqZeroExt.kerIdeal (PowerSeries K) (residueFieldHull K) := by
  ext s
  rw [nagataPrincipalIdeal_def, Ideal.powerTorsion_span_singleton_eq_ker_away,
    LinearMap.mem_ker, LocalizedModule.mkLinearMap_apply,
    ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq, TrivSqZeroExt.mem_kerIdeal_iff]
  constructor
  · rintro ⟨⟨_, n, rfl⟩, hn⟩
    simp only [Submonoid.smul_def, one_smul, smul_zero, smul_eq_mul, nagataGen_pow_mul] at hn
    exact (mul_eq_zero.mp (congrArg fst hn)).resolve_left (pow_ne_zero n PowerSeries.X_ne_zero)
  · intro hfst
    obtain ⟨n, hn⟩ := residueFieldHull.exists_X_pow_smul_eq_zero s.snd
    refine ⟨⟨nagataGen K ^ n, ⟨n, rfl⟩⟩, ?_⟩
    simp only [Submonoid.smul_def, one_smul, smul_zero, smul_eq_mul, nagataGen_pow_mul, hfst,
      mul_zero, hn]
    rfl

/-- **Non-injectivity of `Γ_J(S)` (, line 536).**
Although `S = K⟦X⟧ ⋉ E` is a self-injective commutative ring, its `J`-power torsion submodule
`Γ_J(S) = 0 ⋉ E` is *not* injective as an `S`-module. -/
theorem not_injective_powerTorsion_nagataPrincipalIdeal :
    ¬ Module.Injective (nagataIdealization K)
        ((nagataPrincipalIdeal K).powerTorsion (nagataIdealization K)) := by
  intro hInj
  let Γ : Ideal (nagataIdealization K) :=
    (nagataPrincipalIdeal K).powerTorsion (nagataIdealization K)
  obtain ⟨π, hπ⟩ := Module.Injective.extension_property (nagataIdealization K) Γ Γ
    (nagataIdealization K) Γ.subtype (Submodule.injective_subtype Γ) LinearMap.id
  have hker : (π 1).1 ∈ TrivSqZeroExt.kerIdeal (PowerSeries K) (residueFieldHull K) := by
    rw [← powerTorsion_nagataPrincipalIdeal K]; exact (π 1).2
  let s : nagataIdealization K := inr (residueFieldHull.invXPow K 1)
  have hs_mem : s ∈ Γ := by
    change s ∈ (nagataPrincipalIdeal K).powerTorsion (nagataIdealization K)
    rw [powerTorsion_nagataPrincipalIdeal K]; exact TrivSqZeroExt.inr_mem_kerIdeal _
  have hsplit : (π s).1 = s := congrArg Subtype.val (LinearMap.congr_fun hπ ⟨s, hs_mem⟩)
  have hmul : (π s).1 = s * (π 1).1 := by
    simpa [smul_eq_mul] using congrArg Subtype.val (π.map_smul s (1 : nagataIdealization K))
  have hzero : s * (π 1).1 = 0 := by
    rw [(TrivSqZeroExt.mem_kerIdeal_iff_inr _ _ _).mp hker]; exact inr_mul_inr (PowerSeries K) _ _
  exact residueFieldHull.invXPow_ne_zero (K := K) Nat.zero_lt_one
    (TrivSqZeroExt.inr_injective (hsplit.symm.trans (hmul.trans hzero)))

/-- Vanishing of `H^1_J(S) = 0` for the self-injective ring `S = K⟦X⟧ ⋉ E`
(despite `S_{(X,0)} / im S` being nonzero). -/
theorem isZero_localCohomology_one_nagataIdealization :
    Limits.IsZero ((localCohomology (nagataPrincipalIdeal K) 1).obj
      (ModuleCat.of (nagataIdealization K) (nagataIdealization K))) :=
  have : CategoryTheory.Injective
      (ModuleCat.of (nagataIdealization K) (nagataIdealization K)) :=
    (Module.injective_iff_injective_object (nagataIdealization K) (nagataIdealization K)).mp
      inferInstance
  localCohomology.isZero_succ_of_injective (nagataPrincipalIdeal K) 0
    (ModuleCat.of (nagataIdealization K) (nagataIdealization K))

/-- Base `PowerSeries K`-module structure on the ideal transform
`(nagataPrincipalIdeal K).idealTransform (nagataIdealization K)` restricted along
`algebraMap (PowerSeries K) (nagataIdealization K)`. -/
noncomputable instance instModulePowerSeriesIdealTransformNagata :
    Module (PowerSeries K)
      ((nagataPrincipalIdeal K).idealTransform (nagataIdealization K)) :=
  Module.compHom ((nagataPrincipalIdeal K).idealTransform (nagataIdealization K))
    (algebraMap (PowerSeries K) (nagataIdealization K))

/-- Scalar-tower compatibility on `D_J(S)` over `PowerSeries K` and `nagataIdealization K`. -/
instance instIsScalarTowerPowerSeriesIdealTransformNagata :
    IsScalarTower (PowerSeries K) (nagataIdealization K)
      ((nagataPrincipalIdeal K).idealTransform (nagataIdealization K)) :=
  IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl

/-- Forward `PowerSeries K`-linear map `PowerSeries K →ₗ[R] D_J(S)` sending `r` to `τ_S (inl r)`. -/
noncomputable def powerSeriesToIdealTransformNagata :
    PowerSeries K →ₗ[PowerSeries K]
      (nagataPrincipalIdeal K).idealTransform (nagataIdealization K) :=
  ((Ideal.idealTransform.toIdealTransform (nagataPrincipalIdeal K)
    (nagataIdealization K)).restrictScalars (PowerSeries K)).comp
    (TrivSqZeroExt.inlAlgHom (PowerSeries K) (PowerSeries K) (residueFieldHull K)).toLinearMap

@[simp] theorem powerSeriesToIdealTransformNagata_apply (r : PowerSeries K) :
    powerSeriesToIdealTransformNagata K r =
      Ideal.idealTransform.toIdealTransform (nagataPrincipalIdeal K)
        (nagataIdealization K) (inl r) := by rfl

/-- Bijectivity of `powerSeriesToIdealTransformNagata K : PowerSeries K →ₗ[R] D_J(S)`. -/
theorem bijective_powerSeriesToIdealTransformNagata :
    Function.Bijective (powerSeriesToIdealTransformNagata K) := by
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]; intro r hr
    rwa [powerSeriesToIdealTransformNagata_apply,
      Ideal.idealTransform.toIdealTransform_eq_zero_iff,
      powerTorsion_nagataPrincipalIdeal K, TrivSqZeroExt.inl_mem_kerIdeal_iff] at hr
  · intro z
    obtain ⟨s, rfl⟩ := Ideal.idealTransform.surjective_toIdealTransform_of_injective
      (nagataPrincipalIdeal K) (nagataIdealization K) z
    refine ⟨s.fst, ?_⟩
    rw [powerSeriesToIdealTransformNagata_apply, ← sub_eq_zero, ← map_sub,
      Ideal.idealTransform.toIdealTransform_eq_zero_iff,
      powerTorsion_nagataPrincipalIdeal K, TrivSqZeroExt.mem_kerIdeal_iff,
      fst_sub, fst_inl, sub_self]

/-- **Ideal transform identification `D_J(S) ≅ R` (, line 538).**
Because `S` is self-injective and `ker(τ_S : S → D_J(S)) = Γ_J(S) = 0 ⋉ E`, the ideal transform
`(nagataPrincipalIdeal K).idealTransform (nagataIdealization K)` is `PowerSeries K`-linearly
isomorphic to `PowerSeries K`. -/
noncomputable def idealTransformNagataEquiv :
    (nagataPrincipalIdeal K).idealTransform (nagataIdealization K) ≃ₗ[PowerSeries K]
      PowerSeries K :=
  (LinearEquiv.ofBijective (powerSeriesToIdealTransformNagata K)
    (bijective_powerSeriesToIdealTransformNagata K)).symm

@[simp] theorem idealTransformNagataEquiv_symm_apply (r : PowerSeries K) :
    (idealTransformNagataEquiv K).symm r =
      Ideal.idealTransform.toIdealTransform (nagataPrincipalIdeal K)
        (nagataIdealization K) (inl r) := by rfl

@[simp] theorem idealTransformNagataEquiv_toIdealTransform (s : nagataIdealization K) :
    idealTransformNagataEquiv K
        (Ideal.idealTransform.toIdealTransform (nagataPrincipalIdeal K)
          (nagataIdealization K) s) = s.fst := by
  apply (idealTransformNagataEquiv K).symm.injective
  rw [LinearEquiv.symm_apply_apply, idealTransformNagataEquiv_symm_apply,
    ← sub_eq_zero, ← map_sub, Ideal.idealTransform.toIdealTransform_eq_zero_iff,
    powerTorsion_nagataPrincipalIdeal K, TrivSqZeroExt.mem_kerIdeal_iff,
    fst_sub, fst_inl, sub_self]

/-- Every element of `Submonoid.powers (nagataGen K)` has first coordinate in
`Submonoid.powers (PowerSeries.X : PowerSeries K)`. -/
theorem fst_mem_powers_X (t : Submonoid.powers (nagataGen K)) :
    t.1.fst ∈ Submonoid.powers (PowerSeries.X : PowerSeries K) := by
  obtain ⟨n, hn⟩ := t.2
  have hn' : nagataGen K ^ n = t.1 := hn
  exact ⟨n, by rw [← hn', nagataGen_pow, fst_inl]⟩

/-- Embedding `Submonoid.powers X` into `Submonoid.powers (nagataGen K)` via `inl`. -/
theorem inl_mem_powers_nagataGen
    (t : Submonoid.powers (PowerSeries.X : PowerSeries K)) :
    (inl t.1 : nagataIdealization K) ∈ Submonoid.powers (nagataGen K) := by
  obtain ⟨n, hn⟩ := t.2
  have hn' : (PowerSeries.X : PowerSeries K) ^ n = t.1 := hn
  refine ⟨n, ?_⟩; change nagataGen K ^ n = inl t.1; rw [← hn', nagataGen_pow]

/-- Forward `PowerSeries K`-linear map `S_{(X,0)} →ₗ[R] R_X` induced by projecting the first
coordinate `(r, e) / (X, 0)^n ↦ r / X^n`. -/
noncomputable def localizedNagataToLocalizedPowerSeries :
    LocalizedModule (.powers (nagataGen K)) (nagataIdealization K) →ₗ[PowerSeries K]
      LocalizedModule (.powers (PowerSeries.X : PowerSeries K)) (PowerSeries K) where
  toFun q := LocalizedModule.liftOn q
    (fun p ↦ LocalizedModule.mk p.1.fst ⟨p.2.1.fst, fst_mem_powers_X K p.2⟩)
    (by
      rintro ⟨s₁, t₁⟩ ⟨s₂, t₂⟩ ⟨u, hu⟩
      rw [LocalizedModule.mk_eq]
      refine ⟨⟨u.1.fst, fst_mem_powers_X K u⟩, ?_⟩
      simpa only [Submonoid.smul_def, smul_eq_mul, fst_mul] using congrArg fst hu)
  map_add' q₁ q₂ := by
    induction q₁, q₂ using LocalizedModule.induction_on₂ with | h s₁ s₂ t₁ t₂ =>
    rw [LocalizedModule.mk_add_mk]
    simp only [LocalizedModule.liftOn_mk, LocalizedModule.mk_add_mk]; rfl
  map_smul' r q := by
    induction q using LocalizedModule.induction_on with | h s t =>
    have hsmul : r • LocalizedModule.mk s t = LocalizedModule.mk (r • s) t :=
      LocalizedModule.smul'_mk r s t
    rw [hsmul, RingHom.id_apply, LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk,
      LocalizedModule.smul'_mk]
    rfl

/-- Action of `localizedNagataToLocalizedPowerSeries` on a fraction with denominator `(X, 0)^n`. -/
theorem localizedNagataToLocalizedPowerSeries_mk (s : nagataIdealization K) (n : ℕ) :
    localizedNagataToLocalizedPowerSeries K
        (LocalizedModule.mk s ⟨nagataGen K ^ n, pow_mem (Submonoid.mem_powers _) n⟩) =
      LocalizedModule.mk s.fst
        ⟨(PowerSeries.X : PowerSeries K) ^ n, pow_mem (Submonoid.mem_powers _) n⟩ := by
  change LocalizedModule.mk s.fst _ = _
  congr 1

/-- Inverse `PowerSeries K`-linear map `R_X →ₗ[R] S_{(X,0)}` sending
`r / X^n ↦ (r, 0) / (X, 0)^n`. -/
noncomputable def localizedPowerSeriesToLocalizedNagata :
    LocalizedModule (.powers (PowerSeries.X : PowerSeries K)) (PowerSeries K) →ₗ[PowerSeries K]
      LocalizedModule (.powers (nagataGen K)) (nagataIdealization K) where
  toFun q := LocalizedModule.liftOn q
    (fun p ↦ LocalizedModule.mk (inl p.1) ⟨inl p.2.1, inl_mem_powers_nagataGen K p.2⟩)
    (by
      rintro ⟨r₁, t₁⟩ ⟨r₂, t₂⟩ ⟨u, hu⟩
      rw [LocalizedModule.mk_eq]
      refine ⟨⟨inl u.1, inl_mem_powers_nagataGen K u⟩, ?_⟩
      simp only [Submonoid.smul_def, smul_eq_mul] at hu ⊢
      rw [inl_mul_inl, inl_mul_inl, inl_mul_inl, inl_mul_inl, hu])
  map_add' q₁ q₂ := by
    induction q₁, q₂ using LocalizedModule.induction_on₂ with | h r₁ r₂ t₁ t₂ =>
    rw [LocalizedModule.mk_add_mk]
    simp only [LocalizedModule.liftOn_mk, LocalizedModule.mk_add_mk, Submonoid.smul_def,
      smul_eq_mul, inl_add, inl_mul]
    congr 1; exact Subtype.ext (inl_mul (residueFieldHull K) t₁.1 t₂.1)
  map_smul' r q := by
    induction q using LocalizedModule.induction_on with | h a t =>
    have hsmul : r • LocalizedModule.mk (inl a : nagataIdealization K)
        ⟨inl t.1, inl_mem_powers_nagataGen K t⟩ =
        LocalizedModule.mk (inl (r • a)) ⟨inl t.1, inl_mem_powers_nagataGen K t⟩ := by
      rw [LocalizedModule.smul'_mk, inl_smul]
    rw [LocalizedModule.smul'_mk, RingHom.id_apply, LocalizedModule.liftOn_mk,
      LocalizedModule.liftOn_mk, hsmul]

@[simp] theorem localizedPowerSeriesToLocalizedNagata_mk (r : PowerSeries K) (n : ℕ) :
    localizedPowerSeriesToLocalizedNagata K
        (LocalizedModule.mk r
          ⟨(PowerSeries.X : PowerSeries K) ^ n, pow_mem (Submonoid.mem_powers _) n⟩) =
      LocalizedModule.mk (inl r)
        ⟨nagataGen K ^ n, pow_mem (Submonoid.mem_powers _) n⟩ := by
  change LocalizedModule.mk (inl r) _ = _
  congr 1; exact Subtype.ext (nagataGen_pow K n).symm

/-- **Localization identification `S_{(X,0)} ≅ R_X` (, line 539).**
Because `0 ⋉ E` is `(X, 0)`-power torsion, localizing `S = K⟦X⟧ ⋉ E` away from `(X, 0)` yields a
canonical `PowerSeries K`-linear isomorphism with `LocalizedModule (.powers X) (PowerSeries K)`. -/
noncomputable def localizedNagataEquivLocalizedPowerSeries :
    LocalizedModule (.powers (nagataGen K)) (nagataIdealization K) ≃ₗ[PowerSeries K]
      LocalizedModule (.powers (PowerSeries.X : PowerSeries K)) (PowerSeries K) :=
  LinearEquiv.ofLinearMap (localizedNagataToLocalizedPowerSeries K)
    (localizedPowerSeriesToLocalizedNagata K)
    (LinearMap.ext fun q ↦ by
      induction q using LocalizedModule.induction_on with | h r s =>
      obtain ⟨n, hn⟩ := s.2
      have hs : s = ⟨(PowerSeries.X : PowerSeries K) ^ n, pow_mem (Submonoid.mem_powers _) n⟩ :=
        Subtype.ext hn.symm
      rw [hs, LinearMap.comp_apply, localizedPowerSeriesToLocalizedNagata_mk,
        localizedNagataToLocalizedPowerSeries_mk, fst_inl, LinearMap.id_apply])
    (LinearMap.ext fun q ↦ by
      induction q using LocalizedModule.induction_on with | h s t =>
      obtain ⟨n, hn⟩ := t.2
      have ht : t = ⟨nagataGen K ^ n, pow_mem (Submonoid.mem_powers _) n⟩ :=
        Subtype.ext hn.symm
      rw [ht, LinearMap.comp_apply, localizedNagataToLocalizedPowerSeries_mk,
        localizedPowerSeriesToLocalizedNagata_mk, LinearMap.id_apply, LocalizedModule.mk_eq]
      obtain ⟨m, hm⟩ := residueFieldHull.exists_X_pow_smul_eq_zero s.snd
      refine ⟨⟨nagataGen K ^ m, pow_mem (Submonoid.mem_powers _) m⟩, ?_⟩
      change nagataGen K ^ m * (nagataGen K ^ n * inl s.fst) =
        nagataGen K ^ m * (nagataGen K ^ n * s)
      rw [nagataGen_pow_mul, nagataGen_pow_mul, nagataGen_pow_mul, nagataGen_pow_mul]
      ext
      · simp
      · simp only [snd_mk, snd_inl, smul_zero]; rw [smul_comm, hm, smul_zero])

/-- Definitional unfolding of `localizedNagataEquivLocalizedPowerSeries`. -/
theorem localizedNagataEquivLocalizedPowerSeries_def :
    (localizedNagataEquivLocalizedPowerSeries K).toLinearMap =
      localizedNagataToLocalizedPowerSeries K := by rfl

/-- Canonical comparison map `D_J(S) →ₗ[S] S_{(X,0)}` (`\check{D}^0_{(X,0)}(S)` in ),
defined by composing `mkLinearMap : D_J(S) → (D_J(S))_{(X,0)}` with the inverse of
`S_{(X,0)} ≃ₗ[S] (D_J(S))_{(X,0)}` (`localizedEquivLocalizedIdealTransform`). -/
noncomputable def idealTransformToLocalizedNagata :
    (nagataPrincipalIdeal K).idealTransform (nagataIdealization K) →ₗ[nagataIdealization K]
      LocalizedModule (.powers (nagataGen K)) (nagataIdealization K) :=
  (Ideal.idealTransform.localizedEquivLocalizedIdealTransform (nagataPrincipalIdeal K)
    (nagataGen_mem_nagataPrincipalIdeal K)).symm.toLinearMap.comp
      (LocalizedModule.mkLinearMap (.powers (nagataGen K))
        ((nagataPrincipalIdeal K).idealTransform (nagataIdealization K)))

/-- Definitional unfolding of `idealTransformToLocalizedNagata`. -/
theorem idealTransformToLocalizedNagata_def :
    idealTransformToLocalizedNagata K =
      (Ideal.idealTransform.localizedEquivLocalizedIdealTransform (nagataPrincipalIdeal K)
        (nagataGen_mem_nagataPrincipalIdeal K)).symm.toLinearMap.comp
          (LocalizedModule.mkLinearMap (.powers (nagataGen K))
            ((nagataPrincipalIdeal K).idealTransform (nagataIdealization K))) := by rfl

@[simp] theorem idealTransformToLocalizedNagata_toIdealTransform (s : nagataIdealization K) :
    idealTransformToLocalizedNagata K
        (Ideal.idealTransform.toIdealTransform (nagataPrincipalIdeal K)
          (nagataIdealization K) s) =
      LocalizedModule.mkLinearMap (.powers (nagataGen K)) (nagataIdealization K) s := by
  have hx : nagataGen K ∈ nagataPrincipalIdeal K := nagataGen_mem_nagataPrincipalIdeal K
  apply (Ideal.idealTransform.localizedEquivLocalizedIdealTransform (nagataPrincipalIdeal K)
    (M := nagataIdealization K) hx).injective
  rw [idealTransformToLocalizedNagata_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, LocalizedModule.mkLinearMap_apply,
    LocalizedModule.mkLinearMap_apply,
    Ideal.idealTransform.localizedEquivLocalizedIdealTransform_apply_mk]

/-- Under the identifications `D_J(S) ≃ R` and `S_{(X,0)} ≃ R_X`,
`idealTransformToLocalizedNagata` coincides with the canonical localization inclusion `R → R_X`. -/
theorem localizedNagataEquiv_idealTransformToLocalizedNagata
    (z : (nagataPrincipalIdeal K).idealTransform (nagataIdealization K)) :
    localizedNagataEquivLocalizedPowerSeries K (idealTransformToLocalizedNagata K z) =
      LocalizedModule.mkLinearMap (.powers (PowerSeries.X : PowerSeries K)) (PowerSeries K)
        (idealTransformNagataEquiv K z) := by
  obtain ⟨s, rfl⟩ := Ideal.idealTransform.surjective_toIdealTransform_of_injective
    (nagataPrincipalIdeal K) (nagataIdealization K) z
  rw [idealTransformToLocalizedNagata_toIdealTransform,
    idealTransformNagataEquiv_toIdealTransform, LocalizedModule.mkLinearMap_apply,
    LocalizedModule.mkLinearMap_apply]
  have h1 : (1 : Submonoid.powers (nagataGen K)) =
      ⟨nagataGen K ^ 0, pow_mem (Submonoid.mem_powers _) 0⟩ := Subtype.ext (pow_zero _).symm
  have h2 : (1 : Submonoid.powers (PowerSeries.X : PowerSeries K)) =
      ⟨(PowerSeries.X : PowerSeries K) ^ 0, pow_mem (Submonoid.mem_powers _) 0⟩ :=
    Subtype.ext (pow_zero _).symm
  rw [h1, h2]; exact localizedNagataToLocalizedPowerSeries_mk K s 0

/-- The comparison map `idealTransformToLocalizedNagata K : D_J(S) →ₗ[S] S_{(X,0)}` is injective
(realizing `D_J(S) = R` as a submodule of `S_{(X,0)} = R_X`). -/
theorem injective_idealTransformToLocalizedNagata :
    Function.Injective (idealTransformToLocalizedNagata K) := by
  rw [injective_iff_map_eq_zero]; intro z hz
  have h0 := congrArg (localizedNagataEquivLocalizedPowerSeries K) hz
  rw [map_zero, localizedNagataEquiv_idealTransformToLocalizedNagata,
    LocalizedModule.mkLinearMap_apply, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at h0
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := h0
  simp only [Submonoid.smul_def, one_smul, smul_zero, smul_eq_mul] at hn
  have hr0 : idealTransformNagataEquiv K z = 0 :=
    (mul_eq_zero.mp hn).resolve_left (pow_ne_zero n PowerSeries.X_ne_zero)
  exact (idealTransformNagataEquiv K).injective (hr0.trans (map_zero _).symm)

/-- **Failure of surjectivity `D_J(S) ⊊ S_{(X,0)}` (, lines 523–524 and 538–539).**
For the injective `S`-module `S`, the canonical comparison map `D_J(S) → S_{(X,0)}` is *not*
surjective (specifically, `1 / (X, 0) ∈ S_{(X,0)}` does not lie in its image). -/
theorem not_surjective_idealTransformToLocalizedNagata :
    ¬ Function.Surjective (idealTransformToLocalizedNagata K) := by
  intro hsurj
  obtain ⟨z, hz⟩ := hsurj
    (LocalizedModule.mk 1 ⟨nagataGen K ^ 1, pow_mem (Submonoid.mem_powers _) 1⟩)
  have h := localizedNagataEquiv_idealTransformToLocalizedNagata K z
  rw [hz] at h
  have h1 : localizedNagataEquivLocalizedPowerSeries K
      (LocalizedModule.mk 1 ⟨nagataGen K ^ 1, pow_mem (Submonoid.mem_powers _) 1⟩) =
      LocalizedModule.mk 1
        ⟨(PowerSeries.X : PowerSeries K) ^ 1, pow_mem (Submonoid.mem_powers _) 1⟩ :=
    localizedNagataToLocalizedPowerSeries_mk K 1 1
  rw [h1, LocalizedModule.mkLinearMap_apply, LocalizedModule.mk_eq] at h
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := h
  simp only [Submonoid.smul_def, one_smul, pow_one, mul_one, smul_eq_mul] at hk
  have hunit : (PowerSeries.X : PowerSeries K) * idealTransformNagataEquiv K z = 1 := by
    apply (mul_right_injective₀ (pow_ne_zero k (PowerSeries.X_ne_zero (R := K))))
    change (X : PowerSeries K) ^ k * (X * idealTransformNagataEquiv K z) = X ^ k * 1
    rw [mul_one]; exact hk.symm
  have hc := congrArg PowerSeries.constantCoeff hunit
  simp at hc

/-- Strict inclusion `range(D_J(S) → S_{(X,0)}) < ⊤` corresponding to
`D_J(S) = R ⊊ S_{(X,0)} = R_X` in Example  (lines 538–539). -/
theorem range_idealTransformToLocalizedNagata_lt_top :
    LinearMap.range (idealTransformToLocalizedNagata K) < ⊤ := by
  rw [lt_top_iff_ne_top, ne_eq, LinearMap.range_eq_top]
  exact not_surjective_idealTransformToLocalizedNagata K

end LocalCohomologyCounterexample

end Papers.arxiv_2406_18185
