module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdolnaser Bahlekeh, Fahimeh Sadat Fotouhi,
   Mohammad Amin Hamlehdari, Shokrollah Salarian, "The stable category of monomorphisms between
   (Gorenstein) projective modules with applications", arXiv:2405.16514,
   https://arxiv.org/abs/2405.16514, DOI: https://doi.org/10.1515/forum-2023-0317. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2405_16514.Frobenius
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import TauCeti.Algebra.Homology.GorensteinProjective.Frobenius
public import TauCeti.CategoryTheory.Exact.Stable.Functor.Equivalence
import PaperLib.RingTheory.Depth.Gorenstein
import PaperLib.RingTheory.Gorenstein.SingularityRegularity
import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.Map
import TauCeti.RingTheory.Noetherian.MulOpposite
/-!
# Stable Cokernel Equivalence between `Mon(ω, G)` and `Gproj(S/(ω))` (`arXiv:2405.16514`)
Formalization of Proposition 3.4 (`\label{dd}`) from Section 3 of Bahlekeh, Fotouhi, Hamlehdari,
and Salarian, *The stable category of monomorphisms between (Gorenstein) projective modules with
applications* (`arXiv:2405.16514`).
Let $S$ be a commutative Noetherian ring, $\omega \in S$ a non-zerodivisor, and
$R = S / (\omega)$. For every object $(G \xrightarrow{f} P) \in \mathrm{Mon}(\omega, \mathcal{G})$,
its cokernel $\mathrm{Coker}(f)$ is annihilated by $\omega$ and therefore carries a canonical
finitely generated $R$-module structure. We show:
1. **Cokernel functor into $\mathcal{G}(R)$**: `cokernelToGorensteinProjective hω` maps
   $(G \xrightarrow{f} P)$ to $\mathrm{Coker}(f)$ as an object of
   `GorensteinProjectiveModuleCat R`. Gorenstein-projectivity of $M = \mathrm{Coker}(f)$ over $R$
   is established via the Auslander–Bridger totally-reflexive characterization:
   - $\mathrm{Ext}_R^i(M, R) = 0$ for all $i \ge 1$ by Rees's change-of-rings shift from
     $0 \to G \to P \to M \to 0$;
   - reducing modulo $\omega$ yields $0 \to M \to \bar{G} \to K \to 0$ and
     $0 \to K \to \bar{P} \to M \to 0$ with $\bar{G} \in \mathcal{G}(R)$ and
     $\bar{P} \in \mathcal{P}(R)$, whose duals yield reflexivity of $M$ and
     $\mathrm{Ext}_R^i(M^*, R) = 0$ for all $i \ge 1$.
2. **Exactness and descent**: by the snake lemma, `cokernelToGorensteinProjective hω` preserves
   conflations and sends projective-injective objects to projective $R$-modules. It is therefore
   `StableConflationExact` and descends to a triangulated functor
   `stableCokernelToGorensteinProjective hω : Mon_underline(ω, G) ⥤ Gproj_underline(R)`.
3. **Triangle equivalence**: `stableCokernelToGorensteinProjective hω` is full, faithful, and
   essentially surjective (taking a finite free presentation $0 \to G \to P \to M \to 0$ of
   $M \in \mathcal{G}(R)$ produces a totally reflexive, hence Gorenstein-projective, $S$-module $G$
   using the explicit dual short exact sequence $0 \to P^* \to G^* \to M^*_R \to 0$ and Rees
   shift). Bundling this yields the triangle equivalence
   `stableMonGorensteinProjectiveEquivGorensteinProjective hω`.

## Main declarations

- `Papers.arxiv_2405_16514.cokernelMod`: the `(S ⧸ Ideal.span {ω})`-module carrier of
  $\mathrm{Coker}(f)$ for $(G \xrightarrow{f} P) \in \mathrm{Mon}(\omega, \mathcal{G})$.
- `Papers.arxiv_2405_16514.isGorensteinProjective_cokernelMod`: $\mathrm{Coker}(f)$ is finitely
  generated Gorenstein-projective over `S ⧸ Ideal.span {ω}`.
- `Papers.arxiv_2405_16514.cokernelToGorensteinProjective`: the additive functor
  $T_1 : \mathrm{Mon}(\omega, \mathcal{G}) \to \mathcal{G}(S/(\omega))$.
- `Papers.arxiv_2405_16514.stableConflationExact_cokernelToGorensteinProjective`: $T_1$ preserves
  conflations and projective-injective objects.
- `Papers.arxiv_2405_16514.stableCokernelToGorensteinProjective`: the induced triangulated functor
  $\underline{T}_1 : \underline{\mathrm{Mon}}(\omega, \mathcal{G}) \to
  \underline{\mathcal{G}}(S/(\omega))$, with `Full`, `Faithful`, `EssSurj`, `IsEquivalence`,
  `CommShift ℤ`, and `IsTriangulated`.
- `Papers.arxiv_2405_16514.stableMonGorensteinProjectiveEquivGorensteinProjective`,
  `Papers.arxiv_2405_16514.stableMonGorensteinProjectiveEquivGorensteinProjective_isTriangulated`:
  the triangle equivalence
  $\underline{\mathrm{Mon}}(\omega, \mathcal{G}) \simeq \underline{\mathcal{G}}(S/(\omega))$.

## Source correspondence

`main.tex` (Section 3, lines 448–456):
- Proposition 3.4 (`\label{dd}`, lines 449–456):
  `isGorensteinProjective_cokernelMod`, `cokernelToGorensteinProjective`,
  `stableConflationExact_cokernelToGorensteinProjective`,
  `stableCokernelToGorensteinProjective`, `stableCokernelToGorensteinProjective_full`,
  `stableCokernelToGorensteinProjective_faithful`, `stableCokernelToGorensteinProjective_essSurj`,
  `stableCokernelToGorensteinProjective_isEquivalence`,
  `stableCokernelToGorensteinProjectiveCommShift`,
  `stableCokernelToGorensteinProjective_isTriangulated`,
  `stableMonGorensteinProjectiveEquivGorensteinProjective`,
  `stableMonGorensteinProjectiveEquivGorensteinProjective_isTriangulated`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti
open scoped Pointwise ChangeOfRings

namespace Papers.arxiv_2405_16514

open scoped ArrowAbelian

universe u

/-! ### 1. The `(S ⧸ Ideal.span {ω})`-Module Structure on `Coker(f)` -/

section CokernelModule

variable {S : Type u} [CommRing S] {ω : S}

/-- The carrier type of the cokernel of `X.obj.hom` for an object `X = (G ⟶ P)` in
`Mon(ω, G)`, defined as the quotient `P ⧸ range(X.obj.hom)`. -/
abbrev CokernelCarrier (X : MonGorensteinProjectiveCat S ω) : Type u :=
  X.obj.right ⧸ LinearMap.range X.obj.hom.hom.hom

/-- The canonical quotient ring `S ⧸ Ideal.span {ω}` acts on `CokernelCarrier X` because
`ω • P ⊆ range(X.obj.hom)`. -/
noncomputable instance instModuleQuotientCokernelCarrier (X : MonGorensteinProjectiveCat S ω) :
    Module (S ⧸ Ideal.span {ω}) (CokernelCarrier X) :=
  Module.compHom (CokernelCarrier X)
    (Ideal.Quotient.lift (Ideal.span {ω}) (Module.toAddMonoidEnd S (CokernelCarrier X)) (by
      intro s hs
      rw [Ideal.mem_span_singleton] at hs
      obtain ⟨a, rfl⟩ := hs
      ext x
      obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      change Submodule.Quotient.mk ((ω * a) • p) = 0
      rw [mul_comm, mul_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr
        ((LinearMap.range X.obj.hom.hom.hom).smul_mem a (X.property.2.2.2 p))))

/-- The scalar actions of `S` and `S ⧸ Ideal.span {ω}` on `CokernelCarrier X` are compatible. -/
instance instIsScalarTowerCokernelCarrier (X : MonGorensteinProjectiveCat S ω) :
    IsScalarTower S (S ⧸ Ideal.span {ω}) (CokernelCarrier X) :=
  ⟨fun s r x ↦ by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk ((s * t) • p) = Submodule.Quotient.mk (s • (t • p))
    rw [mul_smul]⟩

/-- The cokernel of `X.obj.hom` as an object of `ModuleCat.{u} (S ⧸ Ideal.span {ω})`. -/
noncomputable def cokernelMod (X : MonGorensteinProjectiveCat S ω) :
    ModuleCat.{u} (S ⧸ Ideal.span {ω}) :=
  ModuleCat.of (S ⧸ Ideal.span {ω}) (CokernelCarrier X)

/-- The canonical `S`-linear projection `X.obj.right →ₗ[S] CokernelCarrier X`. -/
noncomputable def cokernelModπ (X : MonGorensteinProjectiveCat S ω) :
    X.obj.right →ₗ[S] CokernelCarrier X :=
  (LinearMap.range X.obj.hom.hom.hom).mkQ

/-- The projection `cokernelModπ X` is surjective. -/
theorem cokernelModπ_surjective (X : MonGorensteinProjectiveCat S ω) :
    Function.Surjective (cokernelModπ X) :=
  Submodule.mkQ_surjective _

/-- The sequence `0 ⟶ X.obj.left ⟶ X.obj.right ⟶ CokernelCarrier X ⟶ 0` is short exact in
`ModuleCat.{u} S`. -/
theorem cokernelMod_shortExact_S (X : MonGorensteinProjectiveCat S ω) :
    (ModuleCat.shortComplexOfCompEqZero X.obj.hom.hom.hom (cokernelModπ X)
      (by ext g; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨g, rfl⟩)).ShortExact :=
  ModuleCat.shortComplex_shortExact _
    (LinearMap.exact_map_mkQ_range X.obj.hom.hom.hom)
    (injective_of_mono_fgModule X.obj.hom)
    (cokernelModπ_surjective X)

/-- `CokernelCarrier X` is canonically `S`-linearly isomorphic to the categorical cokernel
`cokernel X.obj.hom.hom` in `ModuleCat.{u} S`. -/
noncomputable def cokernelModIsoCokernel (X : MonGorensteinProjectiveCat S ω) :
    (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {ω}))).obj (cokernelMod X) ≅
      cokernel X.obj.hom.hom := by
  let hS := cokernelMod_shortExact_S X
  let e1 : (ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {ω}))).obj
      (cokernelMod X) ≅ ModuleCat.of S (CokernelCarrier X) :=
    ModuleCat.restrictScalarsAlgebraMapIso (R := S) (S := S ⧸ Ideal.span {ω}) (CokernelCarrier X)
  let e2 : ModuleCat.of S (CokernelCarrier X) ≅ cokernel X.obj.hom.hom :=
    IsColimit.coconePointUniqueUpToIso hS.gIsCokernel (colimit.isColimit _)
  exact e1 ≪≫ e2

/-- The cokernel of `X.obj.hom` is finitely generated over `S ⧸ Ideal.span {ω}`. -/
instance finite_cokernelMod (X : MonGorensteinProjectiveCat S ω) :
    Module.Finite (S ⧸ Ideal.span {ω}) (cokernelMod X) := by
  have : Module.Finite S (CokernelCarrier X) :=
    Module.Finite.of_surjective (cokernelModπ X) (cokernelModπ_surjective X)
  exact Module.Finite.of_restrictScalars_finite S (S ⧸ Ideal.span {ω}) (CokernelCarrier X)

/-- Functorial action on cokernels for a morphism `ψ : X ⟶ Y` in `Mon(ω, G)`. -/
noncomputable def cokernelModMap {X Y : MonGorensteinProjectiveCat S ω} (ψ : X ⟶ Y) :
    cokernelMod X ⟶ cokernelMod Y := by
  let fS : CokernelCarrier X →ₗ[S] CokernelCarrier Y :=
    Submodule.liftQ (LinearMap.range X.obj.hom.hom.hom)
      ((cokernelModπ Y).comp ψ.hom.right.hom.hom) (by
        rintro _ ⟨g, rfl⟩
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, cokernelModπ]
        have hw : ψ.hom.right.hom.hom (X.obj.hom.hom.hom g) =
            Y.obj.hom.hom.hom (ψ.hom.left.hom.hom g) :=
          (congrArg (fun k : X.obj.left ⟶ Y.obj.right ↦ k.hom.hom g) ψ.hom.w).symm
        rw [hw]
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨ψ.hom.left.hom.hom g, rfl⟩)
  exact ModuleCat.ofHom (LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective fS)

/-- Pointwise formula for `cokernelModMap ψ` on a coset `cokernelModπ X p`. -/
@[simp, grind =]
theorem cokernelModMap_apply_mk {X Y : MonGorensteinProjectiveCat S ω} (ψ : X ⟶ Y)
    (p : X.obj.right) :
    (cokernelModMap ψ).hom (cokernelModπ X p) = cokernelModπ Y (ψ.hom.right.hom.hom p) := rfl

/-- `cokernelModMap` preserves identities. -/
@[simp]
theorem cokernelModMap_id (X : MonGorensteinProjectiveCat S ω) :
    cokernelModMap (𝟙 X) = 𝟙 (cokernelMod X) := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  obtain ⟨p, rfl⟩ := cokernelModπ_surjective X x; rfl

/-- `cokernelModMap` preserves composition. -/
@[simp]
theorem cokernelModMap_comp {X Y Z : MonGorensteinProjectiveCat S ω} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    cokernelModMap (φ ≫ ψ) = cokernelModMap φ ≫ cokernelModMap ψ := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  obtain ⟨p, rfl⟩ := cokernelModπ_surjective X x; rfl

/-- `cokernelModMap` is additive. -/
@[simp]
theorem cokernelModMap_add {X Y : MonGorensteinProjectiveCat S ω} (φ ψ : X ⟶ Y) :
    cokernelModMap (φ + ψ) = cokernelModMap φ + cokernelModMap ψ := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  obtain ⟨p, rfl⟩ := cokernelModπ_surjective X x
  change cokernelModπ Y ((φ + ψ).hom.right.hom.hom p) =
    cokernelModπ Y (φ.hom.right.hom.hom p) + cokernelModπ Y (ψ.hom.right.hom.hom p)
  rw [← map_add]; rfl

/-- For `idObj ω Q = (Q --𝟙 Q--> Q)`, `cokernelMod` is zero. -/
theorem isZero_cokernelMod_idObj (Q : FGModuleCat.{u} S) [Module.Projective S Q] :
    IsZero (cokernelMod (idObj ω Q)) := by
  rw [ModuleCat.isZero_iff_subsingleton]
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨p, rfl⟩ := cokernelModπ_surjective (idObj ω Q) x
  obtain ⟨q, rfl⟩ := cokernelModπ_surjective (idObj ω Q) y
  have hp : cokernelModπ (idObj ω Q) p = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨p, rfl⟩
  have hq : cokernelModπ (idObj ω Q) q = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨q, rfl⟩
  exact hp.trans hq.symm

/-- For `smulObj hω Q = (Q --ω--> Q)`, `cokernelMod` is isomorphic to `QuotSMulTop ω Q`. -/
noncomputable def cokernelModSmulObjIso (hω : ω ∈ nonZeroDivisors S)
    (Q : FGModuleCat.{u} S) [Module.Projective S Q] :
    cokernelMod (smulObj hω Q) ≅
      ModuleCat.of (S ⧸ Ideal.span {ω}) (QuotSMulTop ω Q) := by
  have heq : LinearMap.range (smulObj hω Q).obj.hom.hom.hom = ω • (⊤ : Submodule S Q) := by
    ext q
    constructor
    · rintro ⟨y, rfl⟩; exact ⟨y, trivial, rfl⟩
    · rintro ⟨y, _, rfl⟩; exact ⟨y, rfl⟩
  let eS : CokernelCarrier (smulObj hω Q) ≃ₗ[S] QuotSMulTop ω Q :=
    Submodule.quotEquivOfEq _ _ heq
  exact (LinearEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective eS).toModuleIso

/-- Canonical `(S ⧸ Ideal.span {ω})`-linear isomorphism
`QuotSMulTop ω (Fin n → S) ≅ (Fin n → S ⧸ Ideal.span {ω})`. -/
private noncomputable def quotSMulTopFinIso (n : ℕ) :
    ModuleCat.of (S ⧸ Ideal.span {ω}) (QuotSMulTop ω (Fin n → S)) ≅
      ModuleCat.of (S ⧸ Ideal.span {ω}) (Fin n → (S ⧸ Ideal.span {ω})) := by
  let R := S ⧸ Ideal.span {ω}
  let qPiS : (Fin n → S) →ₗ[S] (Fin n → R) :=
    { toFun := fun v i ↦ Ideal.Quotient.mk (Ideal.span {ω}) (v i)
      map_add' := fun u v ↦ by ext i; exact map_add _ _ _
      map_smul' := fun s v ↦ by
        ext i
        change Ideal.Quotient.mk (Ideal.span {ω}) (s * v i) =
          Ideal.Quotient.mk (Ideal.span {ω}) s * Ideal.Quotient.mk (Ideal.span {ω}) (v i)
        exact map_mul _ _ _ }
  have hqPi_surj : Function.Surjective qPiS := fun w ↦
    ⟨fun i ↦ (Ideal.Quotient.mk_surjective (w i)).choose,
      funext fun i ↦ (Ideal.Quotient.mk_surjective (w i)).choose_spec⟩
  have hqPi_ker : ω • (⊤ : Submodule S (Fin n → S)) = LinearMap.ker qPiS := by
    ext v; constructor
    · rintro ⟨u, _, rfl⟩; ext i
      change Ideal.Quotient.mk (Ideal.span {ω}) (ω * u i) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact dvd_mul_right ω _
    · intro hv
      have hdiv : ∀ i : Fin n, ∃ s : S, ω * s = v i := fun i ↦ by
        have hi : Ideal.Quotient.mk (Ideal.span {ω}) (v i) = 0 := congrFun hv i
        obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp hi)
        exact ⟨s, hs.symm⟩
      exact ⟨fun i ↦ (hdiv i).choose, trivial, funext fun i ↦ (hdiv i).choose_spec⟩
  let eFnS : QuotSMulTop ω (Fin n → S) ≃ₗ[S] (Fin n → R) :=
    (Submodule.quotEquivOfEq _ _ hqPi_ker).trans (LinearMap.quotKerEquivOfSurjective qPiS hqPi_surj)
  exact (LinearEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective eFnS).toModuleIso

/-- For a projective `S`-module `Q`, `QuotSMulTop ω Q` is projective over `S ⧸ Ideal.span {ω}`. -/
private theorem projective_quotSMulTop_of_fgProjective (Q : FGModuleCat.{u} S)
    [Module.Projective S Q] :
    Projective (ModuleCat.of (S ⧸ Ideal.span {ω}) (QuotSMulTop ω Q)) := by
  let R := S ⧸ Ideal.span {ω}
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective S Q
  let fBar : ModuleCat.of R (QuotSMulTop ω (Fin n → S)) ⟶ ModuleCat.of R (QuotSMulTop ω Q) :=
    ModuleCat.ofHom
      (LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective (QuotSMulTop.map ω f))
  let gBar : ModuleCat.of R (QuotSMulTop ω Q) ⟶ ModuleCat.of R (QuotSMulTop ω (Fin n → S)) :=
    ModuleCat.ofHom
      (LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective (QuotSMulTop.map ω g))
  have hret : gBar ≫ fBar = 𝟙 (ModuleCat.of R (QuotSMulTop ω Q)) := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk ((f.comp g) q) = Submodule.Quotient.mk q
    rw [hfg]; rfl
  let eFn := quotSMulTopFinIso (ω := ω) n
  have hFree : Projective (ModuleCat.of R (Fin n → R)) := inferInstance
  exact (Retract.mk (gBar ≫ eFn.hom) (eFn.inv ≫ fBar) (by simp [hret])).projective

/-- For `smulObj hω Q`, `cokernelMod (smulObj hω Q)` is a projective
`(S ⧸ Ideal.span {ω})`-module. -/
theorem projective_cokernelMod_smulObj (hω : ω ∈ nonZeroDivisors S)
    (Q : FGModuleCat.{u} S) [Module.Projective S Q] :
    Projective (cokernelMod (smulObj hω Q)) :=
  Projective.of_iso (cokernelModSmulObjIso hω Q).symm (projective_quotSMulTop_of_fgProjective Q)

end CokernelModule

/-! ### 2. `Coker(f)` is Gorenstein-Projective over `S ⧸ Ideal.span {ω}` -/

section CokernelGorensteinProjective

variable {S : Type u} [CommRing S] {ω : S}

/-- Helper: `Ext^{i+1}_{R}(M, R) = 0` for `M = cokernelMod X` when `ω` is a nonzerodivisor. -/
private theorem ext_cokernelMod_eq_zero (hω : ω ∈ nonZeroDivisors S)
    (X : MonGorensteinProjectiveCat S ω) (n : ℕ)
    (e : Ext.{u} (cokernelMod X) (ModuleCat.of (S ⧸ Ideal.span {ω}) (S ⧸ Ideal.span {ω}))
      (n + 1)) : e = 0 := by
  have hregS : IsSMulRegular S ω := Module.Flat.isSMulRegular_of_nonZeroDivisors hω
  have hsub : Subsingleton (Ext.{u} (ModuleCat.of (S ⧸ Ideal.span {ω}) (CokernelCarrier X))
      (ModuleCat.of (S ⧸ Ideal.span {ω}) (S ⧸ Ideal.span {ω})) (n + 1)) := by
    rw [ModuleCat.subsingleton_ext_quotient_span_singleton_iff hregS (CokernelCarrier X) (n + 1)]
    refine ⟨fun a b ↦ ?_⟩
    have h0 : ∀ x : Ext.{u} (ModuleCat.of S (CokernelCarrier X)) (ModuleCat.of S S) (n + 2),
        x = 0 := by
      intro x
      let sc := ModuleCat.shortComplexOfCompEqZero X.obj.hom.hom.hom (cokernelModπ X)
        (by ext g; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨g, rfl⟩)
      have hSE : sc.ShortExact := cokernelMod_shortExact_S X
      have : Projective X.obj.right.obj :=
        @ModuleCat.projective_of_categoryTheory_projective S _ X.obj.right.obj
          (inferInstanceAs (Module.Projective S X.obj.right))
      have hgx : (Ext.mk₀ sc.g).comp x (zero_add (n + 2)) = 0 := Ext.eq_zero_of_projective _
      obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hSE (ModuleCat.of S S) x hgx
        (n₀ := n + 1) (by omega)
      rw [← hy, X.property.2.1.ext_eq_zero (ModuleCat.of S S) y, Ext.comp_zero]
    rw [h0 a, h0 b]
  exact hsub.elim e 0

/-- Helper: reduction modulo `ω` produces two short exact sequences of `R = S ⧸ (ω)`-modules:
`0 ⟶ M --i₁--> Ḡ --q₁--> K ⟶ 0` and `0 ⟶ K --i₂--> P̄ --q₂--> M ⟶ 0`. -/
private theorem exists_mod_omega_shortExact_pair (hω : ω ∈ nonZeroDivisors S)
    (X : MonGorensteinProjectiveCat S ω) :
    let R := S ⧸ Ideal.span {ω}
    let Gbar := ModuleCat.of R (QuotSMulTop ω X.obj.left)
    let Pbar := ModuleCat.of R (QuotSMulTop ω X.obj.right)
    let M := cokernelMod X
    ∃ (K : ModuleCat.{u} R) (i₁ : M ⟶ Gbar) (q₁ : Gbar ⟶ K) (hq₁ : i₁ ≫ q₁ = 0)
      (i₂ : K ⟶ Pbar) (q₂ : Pbar ⟶ M) (hq₂ : i₂ ≫ q₂ = 0),
      (ShortComplex.mk i₁ q₁ hq₁).ShortExact ∧
      (ShortComplex.mk i₂ q₂ hq₂).ShortExact := by
  intro R Gbar Pbar M
  let f : X.obj.left →ₗ[S] X.obj.right := X.obj.hom.hom.hom
  let gSigma : X.obj.right →ₗ[S] X.obj.left := (sigmaHom X).hom.hom
  have hf_inj : Function.Injective f := injective_of_mono_fgModule X.obj.hom
  have hgs_inj : Function.Injective gSigma :=
    @injective_of_mono_fgModule S _ _ _ (sigmaHom X) (mono_sigmaHom hω X)
  have hfgs (p : X.obj.right) : f (gSigma p) = ω • p :=
    congrArg (fun k : X.obj.right ⟶ X.obj.right ↦ k.hom.hom p) (sigmaHom_comp_hom X)
  have hgsf (g : X.obj.left) : gSigma (f g) = ω • g :=
    congrArg (fun k : X.obj.left ⟶ X.obj.left ↦ k.hom.hom g) (hom_comp_sigmaHom X)
  let q₂S : QuotSMulTop ω X.obj.right →ₗ[S] CokernelCarrier X :=
    Submodule.liftQ (ω • (⊤ : Submodule S X.obj.right)) (cokernelModπ X) (by
      rintro _ ⟨p, _, rfl⟩
      simp only [LinearMap.mem_ker, cokernelModπ]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (X.property.2.2.2 p))
  let q₂Lin : QuotSMulTop ω X.obj.right →ₗ[R] CokernelCarrier X :=
    LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective q₂S
  let q₂ : Pbar ⟶ M := ModuleCat.ofHom q₂Lin
  have hq₂_surj : Function.Surjective q₂Lin := fun m ↦ by
    obtain ⟨p, rfl⟩ := cokernelModπ_surjective X m
    exact ⟨Submodule.Quotient.mk p, rfl⟩
  let Ksub : Submodule R (QuotSMulTop ω X.obj.right) := LinearMap.ker q₂Lin
  let K : ModuleCat.{u} R := ModuleCat.of R Ksub
  let i₂ : K ⟶ Pbar := ModuleCat.ofHom Ksub.subtype
  have hq₂_comp : i₂ ≫ q₂ = 0 := by apply ModuleCat.hom_ext; ext ⟨x, hx⟩; exact hx
  have hSE₂ : (ShortComplex.mk i₂ q₂ hq₂_comp).ShortExact :=
    ModuleCat.shortComplex_shortExact _
      (LinearMap.exact_subtype_ker_map q₂Lin) Subtype.val_injective hq₂_surj
  let fbarLin : QuotSMulTop ω X.obj.left →ₗ[R] QuotSMulTop ω X.obj.right :=
    LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective (QuotSMulTop.map ω f)
  have hfbar_mem : ∀ x : QuotSMulTop ω X.obj.left, fbarLin x ∈ Ksub := fun x ↦ by
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨g, rfl⟩
  let q₁Lin : QuotSMulTop ω X.obj.left →ₗ[R] Ksub := fbarLin.codRestrict Ksub hfbar_mem
  let q₁ : Gbar ⟶ K := ModuleCat.ofHom q₁Lin
  have hq₁_surj : Function.Surjective q₁Lin := fun ⟨y, hy⟩ ↦ by
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨g, hg⟩ := (Submodule.Quotient.mk_eq_zero _).mp hy
    refine ⟨Submodule.Quotient.mk g, Subtype.ext ?_⟩
    change Submodule.Quotient.mk (f g) = Submodule.Quotient.mk p; rw [hg]
  let i₁S : CokernelCarrier X →ₗ[S] QuotSMulTop ω X.obj.left :=
    Submodule.liftQ (LinearMap.range f)
      ((Submodule.mkQ (ω • (⊤ : Submodule S X.obj.left))).comp gSigma) (by
        rintro _ ⟨g, rfl⟩
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact ⟨g, trivial, (hgsf g).symm⟩)
  let i₁Lin : CokernelCarrier X →ₗ[R] QuotSMulTop ω X.obj.left :=
    LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective i₁S
  let i₁ : M ⟶ Gbar := ModuleCat.ofHom i₁Lin
  have hi₁_inj : Function.Injective i₁Lin :=
    (injective_iff_map_eq_zero i₁Lin).mpr fun m hm ↦ by
      obtain ⟨p, rfl⟩ := cokernelModπ_surjective X m
      obtain ⟨g, _, hg⟩ := (Submodule.Quotient.mk_eq_zero _).mp hm
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨g, hgs_inj ((hgsf g).trans hg)⟩
  have hq₁_comp : i₁ ≫ q₁ = 0 := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro m
    obtain ⟨p, rfl⟩ := cokernelModπ_surjective X m; apply Subtype.ext
    change Submodule.Quotient.mk (f (gSigma p)) = 0
    rw [hfgs p, Submodule.Quotient.mk_eq_zero]; exact ⟨p, trivial, rfl⟩
  have hex₁ : Function.Exact i₁Lin q₁Lin := fun x ↦ by
    obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    refine ⟨fun hx ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
    · obtain ⟨p, _, hp⟩ := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val hx)
      refine ⟨cokernelModπ X p, ?_⟩
      change Submodule.Quotient.mk (gSigma p) = Submodule.Quotient.mk g
      rw [hf_inj ((hfgs p).trans hp)]
    · rw [← hm]; exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hq₁_comp) m
  have hSE₁ : (ShortComplex.mk i₁ q₁ hq₁_comp).ShortExact :=
    ModuleCat.shortComplex_shortExact _ hex₁ hi₁_inj hq₁_surj
  exact ⟨K, i₁, q₁, hq₁_comp, i₂, q₂, hq₂_comp, hSE₁, hSE₂⟩

/-- Helper: `Ext^{n+1}_{Rᵐᵒᵖ}(N*, R) = 0` from two alternating dual short exact sequences. -/
private theorem ext_dual_eq_zero_of_alternating_shortExact
    {R : Type u} [CommRing R]
    {M K Gbar Pbar : ModuleCat.{u} R}
    {S₁ : ShortComplex (ModuleCat.{u} R)} {S₂ : ShortComplex (ModuleCat.{u} R)}
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact)
    (h1X₁ : S₁.X₁ = M) (h1X₂ : S₁.X₂ = Gbar) (h1X₃ : S₁.X₃ = K)
    (h2X₁ : S₂.X₁ = K) (h2X₂ : S₂.X₂ = Pbar) (h2X₃ : S₂.X₃ = M)
    (hTRG : IsTotallyReflexive R Gbar) (hTRP : IsTotallyReflexive R Pbar)
    (hext₁ : Function.Surjective (S₁.f.hom.lcomp Rᵐᵒᵖ R))
    (hext₂ : Function.Surjective (S₂.f.hom.lcomp Rᵐᵒᵖ R))
    (hbijM : Function.Bijective (opDualEval R M))
    (hbijK : Function.Bijective (opDualEval R K)) :
    ∀ n : ℕ,
      (∀ e : Ext.{u} (ModuleCat.of Rᵐᵒᵖ (Module.Dual R M)) (ModuleCat.of Rᵐᵒᵖ R) (n + 1), e = 0) ∧
      (∀ e : Ext.{u} (ModuleCat.of Rᵐᵒᵖ (Module.Dual R K)) (ModuleCat.of Rᵐᵒᵖ R) (n + 1),
        e = 0) := by
  subst h1X₁ h1X₂ h1X₃
  have hStep : ∀ {A B C : ModuleCat.{u} R} (T : ShortComplex (ModuleCat.{u} R))
      (hT : T.ShortExact) (hA : T.X₁ = A) (hB : T.X₂ = B) (hC : T.X₃ = C)
      (hTRB : IsTotallyReflexive R B)
      (hextT : Function.Surjective (T.f.hom.lcomp Rᵐᵒᵖ R))
      (hbijC : Function.Bijective (opDualEval R C)),
      (∀ e : Ext.{u} (ModuleCat.of Rᵐᵒᵖ (Module.Dual R A)) (ModuleCat.of Rᵐᵒᵖ R) 1, e = 0) ∧
      (∀ n : ℕ,
        (∀ e : Ext.{u} (ModuleCat.of Rᵐᵒᵖ (Module.Dual R C)) (ModuleCat.of Rᵐᵒᵖ R) (n + 1), e = 0) →
        ∀ e : Ext.{u} (ModuleCat.of Rᵐᵒᵖ (Module.Dual R A)) (ModuleCat.of Rᵐᵒᵖ R) (n + 2),
          e = 0) := by
    intro A B C T hT hA hB hC hTRB hextT hbijC
    subst hA hB hC
    have hDT : T.moduleCatOpDual.ShortExact := hT.moduleCatOpDual hextT
    constructor
    · intro e
      have hcomp_zero : (Ext.mk₀ T.moduleCatOpDual.g).comp e (zero_add 1) = 0 :=
        hTRB.ext_dual_eq_zero 0 _
      obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hDT (ModuleCat.of Rᵐᵒᵖ R) e
        hcomp_zero (n₀ := 0) rfl
      let φ : T.moduleCatOpDual.X₁ ⟶ ModuleCat.of Rᵐᵒᵖ R := Ext.addEquiv₀ y
      have hyφ : Ext.mk₀ φ = y := Ext.mk₀_addEquiv₀_apply y
      obtain ⟨c, hc⟩ := hbijC.surjective φ.hom
      obtain ⟨b, hb⟩ := hT.moduleCat_surjective_g c
      let ψ : T.moduleCatOpDual.X₂ ⟶ ModuleCat.of Rᵐᵒᵖ R :=
        ModuleCat.ofHom (opDualEval R T.X₂ b)
      have hψ : T.moduleCatOpDual.f ≫ ψ = φ := by
        apply ModuleCat.hom_ext; ext (α : Module.Dual R T.X₃)
        change opDualEval R T.X₂ b (T.g.hom.lcomp Rᵐᵒᵖ R α) = φ.hom α
        rw [opDualEval_apply, LinearMap.lcomp_apply', LinearMap.comp_apply, hb,
          ← opDualEval_apply R T.X₃ c α]
        exact LinearMap.congr_fun hc α
      rw [← hy, ← hyφ, ← hψ, ← Ext.mk₀_comp_mk₀]
      exact hDT.extClass_comp_assoc (Ext.mk₀ ψ)
    · intro n hC_zero e
      have hcomp_zero : (Ext.mk₀ T.moduleCatOpDual.g).comp e (zero_add (n + 2)) = 0 :=
        hTRB.ext_dual_eq_zero (n + 1) _
      obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₃ hDT (ModuleCat.of Rᵐᵒᵖ R) e
        hcomp_zero (n₀ := n + 1) (by omega)
      have hy0 : y = 0 := hC_zero y
      rw [← hy, hy0, Ext.comp_zero]; rfl
  have h1 := hStep S₁ hS₁ rfl rfl rfl hTRG hext₁ hbijK
  have h2 := hStep S₂ hS₂ h2X₁ h2X₂ h2X₃ hTRP hext₂ hbijM
  intro n
  induction n with
  | zero => exact ⟨h1.1, h2.1⟩
  | succ k ih => exact ⟨h1.2 k ih.2, h2.2 k ih.1⟩

/-- For every object `X = (G ⟶ P)` in `Mon(ω, G)` and nonzerodivisor `ω`, its cokernel
`cokernelMod X` is a finitely generated Gorenstein-projective `(S ⧸ Ideal.span {ω})`-module. -/
theorem isGorensteinProjective_cokernelMod [IsNoetherianRing S] (hω : ω ∈ nonZeroDivisors S)
    (X : MonGorensteinProjectiveCat S ω) :
    IsGorensteinProjective (S ⧸ Ideal.span {ω}) (cokernelMod X) := by
  let R := S ⧸ Ideal.span {ω}
  have : IsNoetherianRing R := isNoetherianRing_of_surjective S R _ Ideal.Quotient.mk_surjective
  have : IsNoetherianRing Rᵐᵒᵖ := isNoetherianRing_op_iff.mpr inferInstance
  have hextM : ∀ (n : ℕ) (e : Ext.{u} (cokernelMod X) (ModuleCat.of R R) (n + 1)), e = 0 :=
    ext_cokernelMod_eq_zero hω X
  obtain ⟨K, i₁, q₁, hq₁, i₂, q₂, hq₂, hSE₁, hSE₂⟩ := exists_mod_omega_shortExact_pair hω X
  have hTRG : IsTotallyReflexive R (ModuleCat.of R (QuotSMulTop ω X.obj.left)) :=
    (X.property.2.1.quotSMulTop hω).isTotallyReflexive
  have hPbarProj : Projective (ModuleCat.of R (QuotSMulTop ω X.obj.right)) :=
    projective_quotSMulTop_of_fgProjective X.obj.right
  have hPbarFin : Module.Finite R (QuotSMulTop ω X.obj.right) := by
    have : Module.Finite S (QuotSMulTop ω X.obj.right) :=
      Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
    exact Module.Finite.of_restrictScalars_finite S R _
  have hTRP : IsTotallyReflexive R (ModuleCat.of R (QuotSMulTop ω X.obj.right)) :=
    (TauCeti.isGorensteinProjective_of_projective
      (ModuleCat.of R (QuotSMulTop ω X.obj.right))).isTotallyReflexive
  have hextK : ∀ (n : ℕ) (e : Ext.{u} K (ModuleCat.of R R) (n + 1)), e = 0 := by
    intro n e
    have hcomp : hSE₂.extClass.comp e (by omega : 1 + (n + 1) = n + 2) = 0 := hextM (n + 1) _
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hSE₂ (ModuleCat.of R R) e
      (by omega : 1 + (n + 1) = n + 2) hcomp
    rw [← hy, hTRP.ext_eq_zero n y, Ext.comp_zero]
  have hext₁ : Function.Surjective (i₁.hom.lcomp Rᵐᵒᵖ R) :=
    fun φ ↦ hSE₁.moduleCat_exists_comp_eq_of_ext_eq_zero (hextK 0) φ
  have hext₂ : Function.Surjective (i₂.hom.lcomp Rᵐᵒᵖ R) :=
    fun φ ↦ hSE₂.moduleCat_exists_comp_eq_of_ext_eq_zero (hextM 0) φ
  have hinj_of_embed : ∀ {A B : ModuleCat.{u} R} (j : A ⟶ B),
      Function.Injective j.hom → Function.Bijective (opDualEval R B) →
      Function.Injective (opDualEval R A) := by
    intro A B j hj hB
    refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ hj (hB.injective ?_)
    rw [map_zero, map_zero, opDualEval_naturality R j.hom a, ha, map_zero]
  have hinjM : Function.Injective (opDualEval R (cokernelMod X)) :=
    hinj_of_embed i₁ hSE₁.moduleCat_injective_f hTRG.bijective_opDualEval
  have hinjK : Function.Injective (opDualEval R K) :=
    hinj_of_embed i₂ hSE₂.moduleCat_injective_f hTRP.bijective_opDualEval
  have hbijM : Function.Bijective (opDualEval R (cokernelMod X)) :=
    opDualEval_bijective_of_exact R hSE₁.moduleCat_injective_f
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSE₁.exact)
      hext₁ hTRG.bijective_opDualEval hinjK
  have hbijK : Function.Bijective (opDualEval R K) :=
    opDualEval_bijective_of_exact R hSE₂.moduleCat_injective_f
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hSE₂.exact)
      hext₂ hTRP.bijective_opDualEval hinjM
  have hextDualM : ∀ (n : ℕ)
      (e : Ext.{u} (ModuleCat.of Rᵐᵒᵖ (Module.Dual R (cokernelMod X)))
        (ModuleCat.of Rᵐᵒᵖ R) (n + 1)), e = 0 :=
    fun n ↦ (ext_dual_eq_zero_of_alternating_shortExact hSE₁ hSE₂ rfl rfl rfl rfl rfl rfl
      hTRG hTRP hext₁ hext₂ hbijM hbijK n).1
  exact (isTotallyReflexive_iff_isGorensteinProjective (cokernelMod X)).mp
    ⟨inferInstance, hbijM, hextM, hextDualM⟩

end CokernelGorensteinProjective

/-! ### 3. The Cokernel Functor `T₁` and Its Descent to Stable Categories -/

section StableCokernelFunctor

variable {S : Type u} [CommRing S] [IsNoetherianRing S] {ω : S}

/-- The cokernel functor `T₁ : Mon(ω, G) ⥤ GorensteinProjectiveModuleCat (S ⧸ Ideal.span {ω})`,
sending each object `(G ⟶ P)` to `Coker(f)` viewed as an `(S ⧸ Ideal.span {ω})`-module. -/
noncomputable def cokernelToGorensteinProjective (hω : ω ∈ nonZeroDivisors S) :
    MonGorensteinProjectiveCat S ω ⥤ GorensteinProjectiveModuleCat.{u} (S ⧸ Ideal.span {ω}) where
  obj X := ⟨cokernelMod X, isGorensteinProjective_cokernelMod hω X⟩
  map ψ := ObjectProperty.homMk (cokernelModMap ψ)
  map_id X := ObjectProperty.hom_ext _ (cokernelModMap_id X)
  map_comp φ ψ := ObjectProperty.hom_ext _ (cokernelModMap_comp φ ψ)

/-- The underlying `(S ⧸ Ideal.span {ω})`-module of `(cokernelToGorensteinProjective hω).obj X`
is `cokernelMod X`. -/
@[simp, grind =]
theorem cokernelToGorensteinProjective_obj_obj (hω : ω ∈ nonZeroDivisors S)
    (X : MonGorensteinProjectiveCat S ω) :
    ((cokernelToGorensteinProjective hω).obj X).obj = cokernelMod X := rfl

/-- The underlying map of `(cokernelToGorensteinProjective hω).map ψ` is `cokernelModMap ψ`. -/
@[simp, grind =]
theorem cokernelToGorensteinProjective_map_hom (hω : ω ∈ nonZeroDivisors S)
    {X Y : MonGorensteinProjectiveCat S ω} (ψ : X ⟶ Y) :
    ((cokernelToGorensteinProjective hω).map ψ).hom = cokernelModMap ψ := rfl

/-- `cokernelToGorensteinProjective hω` is an additive functor. -/
instance instAdditiveCokernelToGorensteinProjective (hω : ω ∈ nonZeroDivisors S) :
    (cokernelToGorensteinProjective hω).Additive where
  map_add := ObjectProperty.hom_ext _ (cokernelModMap_add _ _)

/-- `cokernelToGorensteinProjective hω` is conflation-exact (by the snake lemma on conflations of
monomorphisms). -/
theorem isConflationExact_cokernelToGorensteinProjective (hω : ω ∈ nonZeroDivisors S) :
    (exactStructure S ω).IsConflationExact
      (GorensteinProjectiveModuleCat.exactStructure.{u} (S ⧸ Ideal.span {ω}))
      (cokernelToGorensteinProjective hω) where
  map_conflation {T} hT := by
    rw [GorensteinProjectiveModuleCat.exactStructure_conflation_iff]
    let F := forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)
    have hL : ((T.map ((isMonGorensteinProjective S ω).ι ⋙ Arrow.leftFunc)).map F).ShortExact :=
      ((exactStructure_conflation_iff_left_right T).mp hT).1.map_of_exact F
    have hR : ((T.map ((isMonGorensteinProjective S ω).ι ⋙ Arrow.rightFunc)).map F).ShortExact :=
      ((exactStructure_conflation_iff_left_right T).mp hT).2.map_of_exact F
    have hexL : Function.Exact T.f.hom.left.hom.hom T.g.hom.left.hom.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hL.exact
    have hexR : Function.Exact T.f.hom.right.hom.hom T.g.hom.right.hom.hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp hR.exact
    have hsurjR : Function.Surjective T.g.hom.right.hom.hom := hR.moduleCat_surjective_g
    have hinjR : Function.Injective T.f.hom.right.hom.hom := hR.moduleCat_injective_f
    have hsurjL : Function.Surjective T.g.hom.left.hom.hom := hL.moduleCat_surjective_g
    have hinj₃ : Function.Injective T.X₃.obj.hom.hom.hom :=
      injective_of_mono_fgModule T.X₃.obj.hom
    let fC := (cokernelModMap T.f).hom
    let gC := (cokernelModMap T.g).hom
    have hfg0 : ∀ m, gC (fC m) = 0 := fun m ↦ by
      have hcomp : cokernelModMap T.f ≫ cokernelModMap T.g = 0 := by
        rw [← cokernelModMap_comp, T.zero]
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        obtain ⟨p, rfl⟩ := cokernelModπ_surjective T.X₁ x
        change cokernelModπ T.X₃ 0 = 0
        exact map_zero _
      exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomp) m
    have hfC_inj : Function.Injective fC :=
      (injective_iff_map_eq_zero fC).mpr fun m hm ↦ by
        obtain ⟨p₁, rfl⟩ := cokernelModπ_surjective T.X₁ m
        obtain ⟨g₂, hg₂⟩ := (Submodule.Quotient.mk_eq_zero _).mp hm
        have hg₂_ker : T.g.hom.left.hom.hom g₂ = 0 := by
          apply hinj₃; rw [map_zero]
          change (T.g.hom.left ≫ T.X₃.obj.hom).hom.hom g₂ = 0; rw [T.g.hom.w]
          change T.g.hom.right.hom.hom (T.X₂.obj.hom.hom.hom g₂) = 0
          rw [hg₂]; exact hexR.apply_apply_eq_zero p₁
        obtain ⟨g₁, hg₁⟩ := (hexL g₂).mp hg₂_ker
        have hp₁ : T.X₁.obj.hom.hom.hom g₁ = p₁ := by
          apply hinjR
          change (T.X₁.obj.hom ≫ T.f.hom.right).hom.hom g₁ = T.f.hom.right.hom.hom p₁
          rw [← T.f.hom.w]
          change T.X₂.obj.hom.hom.hom (T.f.hom.left.hom.hom g₁) = T.f.hom.right.hom.hom p₁
          rw [hg₁, hg₂]
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨g₁, hp₁⟩
    have hgC_surj : Function.Surjective gC := fun m₃ ↦ by
      obtain ⟨p₃, rfl⟩ := cokernelModπ_surjective T.X₃ m₃
      obtain ⟨p₂, rfl⟩ := hsurjR p₃
      exact ⟨cokernelModπ T.X₂ p₂, rfl⟩
    have hexC : Function.Exact fC gC := fun m₂ ↦ ⟨fun hm₂ ↦ by
      obtain ⟨p₂, rfl⟩ := cokernelModπ_surjective T.X₂ m₂
      obtain ⟨g₃, hg₃⟩ := (Submodule.Quotient.mk_eq_zero _).mp hm₂
      obtain ⟨g₂, rfl⟩ := hsurjL g₃
      have hdiff : T.g.hom.right.hom.hom (p₂ - T.X₂.obj.hom.hom.hom g₂) = 0 := by
        rw [map_sub]
        have h1 : T.g.hom.right.hom.hom (T.X₂.obj.hom.hom.hom g₂) =
            T.X₃.obj.hom.hom.hom (T.g.hom.left.hom.hom g₂) :=
          (congrArg (fun k : T.X₂.obj.left ⟶ T.X₃.obj.right ↦ k.hom.hom g₂) T.g.hom.w).symm
        rw [h1, hg₃, sub_self]
      obtain ⟨p₁, hp₁⟩ := (hexR (p₂ - T.X₂.obj.hom.hom.hom g₂)).mp hdiff
      refine ⟨cokernelModπ T.X₁ p₁, ?_⟩
      change cokernelModπ T.X₂ (T.f.hom.right.hom.hom p₁) = cokernelModπ T.X₂ p₂
      have hg₂_zero : cokernelModπ T.X₂ (T.X₂.obj.hom.hom.hom g₂) = 0 :=
        (Submodule.Quotient.mk_eq_zero (LinearMap.range T.X₂.obj.hom.hom.hom)).mpr ⟨g₂, rfl⟩
      rw [hp₁, map_sub, hg₂_zero, sub_zero], fun ⟨m₁, hm₁⟩ ↦ hm₁ ▸ hfg0 m₁⟩
    exact ModuleCat.shortComplex_shortExact _ hexC hfC_inj hgC_surj

/-- `cokernelToGorensteinProjective hω` is stable conflation-exact: it preserves conflations and
sends projective-injective objects of `Mon(ω, G)` to projective-injective objects of
`GorensteinProjectiveModuleCat (S ⧸ Ideal.span {ω})`. -/
theorem stableConflationExact_cokernelToGorensteinProjective (hω : ω ∈ nonZeroDivisors S) :
    StableConflationExact (exactStructure S ω)
      (GorensteinProjectiveModuleCat.exactStructure.{u} (S ⧸ Ideal.span {ω}))
      (cokernelToGorensteinProjective hω) where
  isConflationExact := isConflationExact_cokernelToGorensteinProjective hω
  map_projectiveInjective {X} hX := by
    rw [ExactStructure.projectiveInjective_iff] at hX ⊢
    obtain ⟨Q, P, hPQ, hPP, ⟨r⟩⟩ :=
      (isProjective_iff_exists_retract_idObj_biprod_smulObj hω X).mp hX.1
    let F := cokernelToGorensteinProjective hω ⋙ (IsGorensteinProjective (S ⧸ Ideal.span {ω})).ι
    have : F.Additive := inferInstance
    let r' : Retract (F.obj X) (F.obj (idObj ω Q ⊞ smulObj hω P)) :=
      { i := F.map r.i
        r := F.map r.r
        retract := by rw [← F.map_comp, r.retract, F.map_id] }
    have hBiprod : Projective (F.obj (idObj ω Q ⊞ smulObj hω P)) := by
      let e : F.obj (idObj ω Q ⊞ smulObj hω P) ≅
          F.obj (idObj ω Q) ⊞ F.obj (smulObj hω P) :=
        { hom := biprod.lift (F.map biprod.fst) (F.map biprod.snd)
          inv := biprod.desc (F.map biprod.inl) (F.map biprod.inr)
          hom_inv_id := by
            rw [biprod.lift_desc, ← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
          inv_hom_id := by
            apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
              simp [← F.map_comp] }
      have hP1 : Projective (F.obj (idObj ω Q)) := (isZero_cokernelMod_idObj Q).projective
      have hP2 : Projective (F.obj (smulObj hω P)) := projective_cokernelMod_smulObj hω P
      exact Projective.of_iso e.symm inferInstance
    have hProj : Projective (F.obj X) := r'.projective
    exact ⟨(GorensteinProjectiveModuleCat.exactStructure_isProjective_iff _).mpr hProj,
      (GorensteinProjectiveModuleCat.exactStructure_isInjective_iff _).mpr hProj⟩

/-- The induced stable cokernel functor
`T₁_underline : Mon_underline(ω, G) ⥤ Gproj_underline(S ⧸ Ideal.span {ω})`. -/
noncomputable def stableCokernelToGorensteinProjective (hω : ω ∈ nonZeroDivisors S) :
    (exactStructure S ω).ProjectiveStableCategory ⥤
      (GorensteinProjectiveModuleCat.exactStructure.{u}
        (S ⧸ Ideal.span {ω})).ProjectiveStableCategory :=
  (stableConflationExact_cokernelToGorensteinProjective hω).stableFunctor
    (exactStructure_isFrobenius hω)

/-- Additivity of `stableCokernelToGorensteinProjective hω`. -/
instance instAdditiveStableCokernelToGorensteinProjective (hω : ω ∈ nonZeroDivisors S) :
    (stableCokernelToGorensteinProjective hω).Additive := by
  rw [stableCokernelToGorensteinProjective, StableConflationExact.stableFunctor_eq_map]
  infer_instance

/-- On an object represented by `X : MonGorensteinProjectiveCat S ω`,
`stableCokernelToGorensteinProjective hω` sends `X` to the stable class of `cokernelMod X`. -/
@[simp]
theorem stableCokernelToGorensteinProjective_obj_projectiveStableFunctor_obj
    (hω : ω ∈ nonZeroDivisors S) (X : MonGorensteinProjectiveCat S ω) :
    (stableCokernelToGorensteinProjective hω).obj
        ((exactStructure S ω).projectiveStableFunctor.obj X) =
      (GorensteinProjectiveModuleCat.exactStructure.{u}
        (S ⧸ Ideal.span {ω})).projectiveStableFunctor.obj
          ((cokernelToGorensteinProjective hω).obj X) :=
  StableConflationExact.stableFunctor_obj_projectiveStableFunctor_obj
    (stableConflationExact_cokernelToGorensteinProjective hω)
    (exactStructure_isFrobenius hω) X

/-- Shift compatibility of `stableCokernelToGorensteinProjective hω` with Happel's `ℤ`-shifts. -/
@[instance_reducible]
noncomputable def stableCokernelToGorensteinProjectiveCommShift (hω : ω ∈ nonZeroDivisors S) :
    let := (exactStructure_isFrobenius hω).stableHasShift
    let := (GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u, u}
      (A := S ⧸ Ideal.span {ω})).stableHasShift
    (stableCokernelToGorensteinProjective hω).CommShift ℤ :=
  (stableConflationExact_cokernelToGorensteinProjective hω).stableFunctorCommShift
    (exactStructure_isFrobenius hω)
    (GorensteinProjectiveModuleCat.exactStructure_isFrobenius (A := S ⧸ Ideal.span {ω}))

/-- `stableCokernelToGorensteinProjective hω` is a triangle functor. -/
theorem stableCokernelToGorensteinProjective_isTriangulated (hω : ω ∈ nonZeroDivisors S) :
    let := (exactStructure_isFrobenius hω).stableHasShift
    let := (GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u, u}
      (A := S ⧸ Ideal.span {ω})).stableHasShift
    let : ∀ n : ℤ, (shiftFunctor (exactStructure S ω).ProjectiveStableCategory n).Additive :=
      (exactStructure_isFrobenius hω).stableShiftFunctor_additive
    let : ∀ n : ℤ, (shiftFunctor (GorensteinProjectiveModuleCat.exactStructure.{u}
        (S ⧸ Ideal.span {ω})).ProjectiveStableCategory n).Additive :=
      (GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u, u}
        (A := S ⧸ Ideal.span {ω})).stableShiftFunctor_additive
    let := (exactStructure_isFrobenius hω).stablePretriangulated
    let := (GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u, u}
      (A := S ⧸ Ideal.span {ω})).stablePretriangulated
    let := stableCokernelToGorensteinProjectiveCommShift hω
    (stableCokernelToGorensteinProjective hω).IsTriangulated :=
  (stableConflationExact_cokernelToGorensteinProjective hω).stableFunctorIsTriangulated
    (exactStructure_isFrobenius hω)
    (GorensteinProjectiveModuleCat.exactStructure_isFrobenius (A := S ⧸ Ideal.span {ω}))

end StableCokernelFunctor

/-! ### 4. Fullness and Faithfulness of `stableCokernelToGorensteinProjective` -/

section FullAndFaithful

variable {S : Type u} [CommRing S] [IsNoetherianRing S] {ω : S}

omit [IsNoetherianRing S] in
/-- Already before passing to the stable category, every `(S ⧸ Ideal.span {ω})`-linear map
`φ : cokernelMod X ⟶ cokernelMod Y` lifts to a morphism `ψ : X ⟶ Y` in `Mon(ω, G)`. -/
theorem exists_cokernelModMap_eq {X Y : MonGorensteinProjectiveCat S ω}
    (φ : cokernelMod X ⟶ cokernelMod Y) :
    ∃ ψ : X ⟶ Y, cokernelModMap ψ = φ := by
  have : Module.Projective S X.obj.right := inferInstance
  let φS : CokernelCarrier X →ₗ[S] CokernelCarrier Y :=
    { toFun := fun x ↦ φ.hom x
      map_add' := fun a b ↦ φ.hom.map_add a b
      map_smul' := fun s a ↦ by
        change φ.hom (Ideal.Quotient.mk (Ideal.span {ω}) s • a) =
          Ideal.Quotient.mk (Ideal.span {ω}) s • φ.hom a
        exact φ.hom.map_smul (Ideal.Quotient.mk (Ideal.span {ω}) s) a }
  obtain ⟨ψ₀, hψ₀⟩ := Module.projective_lifting_property (cokernelModπ Y)
    (φS.comp (cokernelModπ X)) (cokernelModπ_surjective Y)
  have hrange : ∀ g : X.obj.left, ψ₀ (X.obj.hom.hom.hom g) ∈ LinearMap.range Y.obj.hom.hom.hom := by
    intro g
    have h0 : cokernelModπ Y (ψ₀ (X.obj.hom.hom.hom g)) = 0 := by
      have h1 := LinearMap.congr_fun hψ₀ (X.obj.hom.hom.hom g)
      simp only [LinearMap.comp_apply] at h1
      have hg0 : cokernelModπ X (X.obj.hom.hom.hom g) = 0 :=
        (Submodule.Quotient.mk_eq_zero (LinearMap.range X.obj.hom.hom.hom)).mpr ⟨g, rfl⟩
      rw [h1, hg0, map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mp h0
  have hinjY : Function.Injective Y.obj.hom.hom.hom := injective_of_mono_fgModule Y.obj.hom
  let ψ₁Fun : X.obj.left → Y.obj.left := fun g ↦ (hrange g).choose
  have hψ₁Fun : ∀ g : X.obj.left, Y.obj.hom.hom.hom (ψ₁Fun g) = ψ₀ (X.obj.hom.hom.hom g) :=
    fun g ↦ (hrange g).choose_spec
  let ψ₁ : X.obj.left →ₗ[S] Y.obj.left :=
    { toFun := ψ₁Fun
      map_add' := fun a b ↦ hinjY (by rw [map_add, hψ₁Fun, hψ₁Fun, hψ₁Fun, map_add, map_add])
      map_smul' := fun r a ↦ hinjY (by
        rw [map_smul, hψ₁Fun, RingHom.id_apply, hψ₁Fun, map_smul, map_smul]) }
  let ψ : X ⟶ Y :=
    ObjectProperty.homMk (Arrow.homMk (FGModuleCat.ofHom ψ₁) (FGModuleCat.ofHom ψ₀) (by
      apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro g
      exact hψ₁Fun g))
  refine ⟨ψ, ?_⟩
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  obtain ⟨p, rfl⟩ := cokernelModπ_surjective X x
  exact LinearMap.congr_fun hψ₀ p

/-- The unquotiented cokernel functor `cokernelToGorensteinProjective hω` is full. -/
theorem cokernelToGorensteinProjective_full (hω : ω ∈ nonZeroDivisors S) :
    (cokernelToGorensteinProjective hω).Full where
  map_surjective {X Y} φ := by
    obtain ⟨ψ, hψ⟩ := exists_cokernelModMap_eq φ.hom
    exact ⟨ψ, ObjectProperty.hom_ext _ hψ⟩

/-- The stable cokernel functor `stableCokernelToGorensteinProjective hω` is full. -/
theorem stableCokernelToGorensteinProjective_full (hω : ω ∈ nonZeroDivisors S) :
    (stableCokernelToGorensteinProjective hω).Full := by
  have : (cokernelToGorensteinProjective hω).Full := cokernelToGorensteinProjective_full hω
  exact StableConflationExact.stableFunctor_full
    (stableConflationExact_cokernelToGorensteinProjective hω)
    (exactStructure_isFrobenius hω)

/-- Helper: if `θ : X ⟶ Y` in `Mon(ω, G)` induces the zero map on cokernels, then `θ` factors
through `idObj ω X.obj.right` and hence lies in `(exactStructure S ω).projectiveStableIdeal`. -/
private theorem mem_projectiveStableIdeal_of_cokernelModMap_eq_zero
    {X Y : MonGorensteinProjectiveCat S ω} (θ : X ⟶ Y) (hθ : cokernelModMap θ = 0) :
    θ ∈ (exactStructure S ω).projectiveStableIdeal.hom X Y := by
  have hrange : ∀ p : X.obj.right, θ.hom.right.hom.hom p ∈ LinearMap.range Y.obj.hom.hom.hom := by
    intro p
    have h0 : cokernelModπ Y (θ.hom.right.hom.hom p) = 0 :=
      LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hθ) (cokernelModπ X p)
    exact (Submodule.Quotient.mk_eq_zero _).mp h0
  have hinjY : Function.Injective Y.obj.hom.hom.hom := injective_of_mono_fgModule Y.obj.hom
  let sFun : X.obj.right → Y.obj.left := fun p ↦ (hrange p).choose
  have hsFun : ∀ p : X.obj.right, Y.obj.hom.hom.hom (sFun p) = θ.hom.right.hom.hom p :=
    fun p ↦ (hrange p).choose_spec
  let sLin : X.obj.right →ₗ[S] Y.obj.left :=
    { toFun := sFun
      map_add' := fun a b ↦ hinjY (by rw [map_add, hsFun, hsFun, hsFun, map_add])
      map_smul' := fun r a ↦ hinjY (by rw [map_smul, hsFun, RingHom.id_apply, hsFun, map_smul]) }
  let s : X.obj.right ⟶ Y.obj.left := FGModuleCat.ofHom sLin
  have hsR : s ≫ Y.obj.hom = θ.hom.right := by
    apply ObjectProperty.hom_ext; apply ModuleCat.hom_ext; apply LinearMap.ext; intro p
    exact hsFun p
  have hsL : X.obj.hom ≫ s = θ.hom.left := by
    rw [← cancel_mono Y.obj.hom, Category.assoc, hsR, θ.hom.w]
  let a : X ⟶ idObj ω X.obj.right :=
    ObjectProperty.homMk (Arrow.homMk X.obj.hom (𝟙 X.obj.right) (by simp))
  let b : idObj ω X.obj.right ⟶ Y :=
    ObjectProperty.homMk (Arrow.homMk s θ.hom.right (by
      change s ≫ Y.obj.hom = 𝟙 X.obj.right ≫ θ.hom.right
      rw [Category.id_comp, hsR]))
  rw [ExactStructure.mem_projectiveStableIdeal_iff, ObjectProperty.factorsThrough_iff]
  refine ⟨idObj ω X.obj.right, isProjective_idObj X.obj.right, a, b, ?_⟩
  apply ObjectProperty.hom_ext; apply Arrow.hom_ext
  · exact hsL.symm
  · exact (Category.id_comp _).symm

/-- The stable cokernel functor `stableCokernelToGorensteinProjective hω` is faithful. -/
theorem stableCokernelToGorensteinProjective_faithful (hω : ω ∈ nonZeroDivisors S) :
    (stableCokernelToGorensteinProjective hω).Faithful := by
  let R := S ⧸ Ideal.span {ω}
  rw [stableCokernelToGorensteinProjective, StableConflationExact.stableFunctor_eq_map,
    MorphismIdeal.faithful_map_iff]
  intro X Y ψ hψ
  rw [MorphismIdeal.mem_comap_hom, ExactStructure.mem_projectiveStableIdeal_iff,
    ObjectProperty.factorsThrough_iff] at hψ
  obtain ⟨L, hL, α, β, hαβ⟩ := hψ
  have hLproj : Projective L.obj :=
    (GorensteinProjectiveModuleCat.exactStructure_isProjective_iff L).mp hL
  have hLfin : Module.Finite R L.obj := L.property.finite
  have hLmodProj : Module.Projective R L.obj := ModuleCat.projective_of_module_projective L.obj
  obtain ⟨n, f, g, -, -, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective R L.obj
  let Fn : FGModuleCat.{u} S := FGModuleCat.of S (Fin n → S)
  have hFnProj : Module.Projective S Fn := inferInstanceAs (Module.Projective S (Fin n → S))
  let eFn : cokernelMod (smulObj hω Fn) ≅ ModuleCat.of R (Fin n → R) :=
    cokernelModSmulObjIso hω Fn ≪≫ quotSMulTopFinIso (ω := ω) n
  let α₀ : cokernelMod X ⟶ L.obj := α.hom
  let β₀ : L.obj ⟶ cokernelMod Y := β.hom
  let α' : cokernelMod X ⟶ cokernelMod (smulObj hω Fn) := α₀ ≫ ModuleCat.ofHom g ≫ eFn.inv
  let β' : cokernelMod (smulObj hω Fn) ⟶ cokernelMod Y := eFn.hom ≫ ModuleCat.ofHom f ≫ β₀
  have hfac : cokernelModMap ψ = α' ≫ β' := by
    have h1 : cokernelModMap ψ = α₀ ≫ β₀ := congrArg (fun k ↦ k.hom) hαβ
    have hfg' : ModuleCat.ofHom g ≫ ModuleCat.ofHom f = 𝟙 L.obj := ModuleCat.hom_ext hfg
    rw [h1]; dsimp only [α', β']
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% hfg', Category.id_comp]
  obtain ⟨a, ha⟩ := exists_cokernelModMap_eq α'
  obtain ⟨b, hb⟩ := exists_cokernelModMap_eq β'
  have hab_mem : a ≫ b ∈ (exactStructure S ω).projectiveStableIdeal.hom X Y := by
    rw [ExactStructure.mem_projectiveStableIdeal_iff, ObjectProperty.factorsThrough_iff]
    exact ⟨smulObj hω Fn, isProjective_smulObj hω Fn, a, b, rfl⟩
  have hdiff_zero : cokernelModMap (ψ - a ≫ b) = 0 := by
    have hlin : cokernelModMap (ψ - a ≫ b) = cokernelModMap ψ - cokernelModMap (a ≫ b) :=
      congrArg (fun k ↦ k.hom) ((cokernelToGorensteinProjective hω).map_sub (f := ψ) (g := a ≫ b))
    rw [hlin, cokernelModMap_comp, ha, hb, hfac, sub_self]
  have hdiff_mem : ψ - a ≫ b ∈ (exactStructure S ω).projectiveStableIdeal.hom X Y :=
    mem_projectiveStableIdeal_of_cokernelModMap_eq_zero (ψ - a ≫ b) hdiff_zero
  rw [← sub_add_cancel ψ (a ≫ b)]
  exact ((exactStructure S ω).projectiveStableIdeal.hom X Y).add_mem hdiff_mem hab_mem

end FullAndFaithful

/-! ### 5. Essential Surjectivity of `stableCokernelToGorensteinProjective` -/

section EssentialSurjectivity

variable {S : Type u} [CommRing S] {ω : S}

/-- Canonical ring isomorphism
`(Sᵐᵒᵖ ⧸ Ideal.span {MulOpposite.op ω}) ≃+* (S ⧸ Ideal.span {ω})ᵐᵒᵖ`. -/
private noncomputable def opQuotientRingEquiv (ω : S) :
    (Sᵐᵒᵖ ⧸ Ideal.span {MulOpposite.op ω}) ≃+* (S ⧸ Ideal.span {ω})ᵐᵒᵖ := by
  let qRop : Sᵐᵒᵖ →+* (S ⧸ Ideal.span {ω})ᵐᵒᵖ := RingHom.op (Ideal.Quotient.mk (Ideal.span {ω}))
  have hsurj : Function.Surjective qRop := fun y ↦
    let ⟨r, hr⟩ := MulOpposite.op_surjective y
    let ⟨s, hs⟩ := Ideal.Quotient.mk_surjective r
    ⟨MulOpposite.op s, by rw [← hr, ← hs]; rfl⟩
  have hker : RingHom.ker qRop = Ideal.span {MulOpposite.op ω} := by
    ext z; obtain ⟨s, rfl⟩ := MulOpposite.op_surjective z
    simp only [RingHom.mem_ker, Ideal.mem_span_singleton]
    change MulOpposite.op (Ideal.Quotient.mk (Ideal.span {ω}) s) = MulOpposite.op 0 ↔ _
    rw [MulOpposite.op_inj, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨fun ⟨a, ha⟩ ↦ ⟨MulOpposite.op a, by rw [ha, ← MulOpposite.op_mul, mul_comm]⟩,
      fun ⟨a, ha⟩ ↦ ?_⟩
    obtain ⟨b, rfl⟩ := MulOpposite.op_surjective a
    rw [← MulOpposite.op_mul, MulOpposite.op_inj] at ha; exact ⟨b, by rw [ha, mul_comm]⟩
  exact (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)

private lemma isSMulRegular_op {ω : S} (hω : ω ∈ nonZeroDivisors S) :
    IsSMulRegular Sᵐᵒᵖ (MulOpposite.op ω) := by
  have hregS : IsSMulRegular S ω := Module.Flat.isSMulRegular_of_nonZeroDivisors hω
  intro a b hab; obtain ⟨x, rfl⟩ := MulOpposite.op_surjective a
  obtain ⟨y, rfl⟩ := MulOpposite.op_surjective b
  exact congrArg MulOpposite.op (hregS (show ω • x = ω • y by
    rw [smul_eq_mul, mul_comm ω x, smul_eq_mul, mul_comm ω y]; exact MulOpposite.op_injective hab))

private lemma isScalarTower_opQuotient {ω : S} {MDual : Type u} [AddCommGroup MDual]
    [Module (S ⧸ Ideal.span {ω})ᵐᵒᵖ MDual] [Module Sᵐᵒᵖ MDual]
    [IsScalarTower Sᵐᵒᵖ (S ⧸ Ideal.span {ω})ᵐᵒᵖ MDual] :
    let _ : Module (Sᵐᵒᵖ ⧸ Ideal.span {MulOpposite.op ω}) MDual :=
      Module.compHom MDual (opQuotientRingEquiv ω).toRingHom
    IsScalarTower Sᵐᵒᵖ (Sᵐᵒᵖ ⧸ Ideal.span {MulOpposite.op ω}) MDual := by
  let _ : Module (Sᵐᵒᵖ ⧸ Ideal.span {MulOpposite.op ω}) MDual :=
    Module.compHom MDual (opQuotientRingEquiv ω).toRingHom
  refine ⟨fun a b φ ↦ ?_⟩
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b; obtain ⟨t, rfl⟩ := MulOpposite.op_surjective a
  change opQuotientRingEquiv ω (Ideal.Quotient.mk _ (MulOpposite.op t * c)) • φ =
    MulOpposite.op t • (opQuotientRingEquiv ω (Ideal.Quotient.mk _ c) • φ)
  have h1 : opQuotientRingEquiv ω (Ideal.Quotient.mk _ (MulOpposite.op t)) =
      MulOpposite.op (Ideal.Quotient.mk (Ideal.span {ω}) t) := rfl
  have ht : MulOpposite.op (Ideal.Quotient.mk (Ideal.span {ω}) t) =
      MulOpposite.op t • (1 : (S ⧸ Ideal.span {ω})ᵐᵒᵖ) :=
    congrArg MulOpposite.op (one_mul _).symm
  rw [map_mul, map_mul, h1, mul_smul, ht, smul_assoc, one_smul]

private def opSelfModuleIso :
    ModuleCat.of Sᵐᵒᵖ Sᵐᵒᵖ ≅ ModuleCat.of Sᵐᵒᵖ S where
  hom := ModuleCat.ofHom
    { toFun := MulOpposite.unop, map_add' := fun _ _ ↦ rfl
      map_smul' := fun a b ↦ by
        obtain ⟨x, rfl⟩ := MulOpposite.op_surjective a
        obtain ⟨y, rfl⟩ := MulOpposite.op_surjective b; rfl }
  inv := ModuleCat.ofHom
    { toFun := MulOpposite.op, map_add' := fun _ _ ↦ rfl
      map_smul' := fun a b ↦ by
        obtain ⟨x, rfl⟩ := MulOpposite.op_surjective a
        change MulOpposite.op (b * x) = MulOpposite.op x * MulOpposite.op b
        rw [MulOpposite.op_mul] }
  hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun x ↦ MulOpposite.op_unop x)
  inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- Helper: vanishing of `Ext^{m+2}_{Sᵐᵒᵖ}(MDual, S)` when `M` is totally reflexive over
`S ⧸ Ideal.span {ω}`. -/
private theorem subsingleton_ext_op_of_isTotallyReflexive (hω : ω ∈ nonZeroDivisors S)
    {M : Type u} [AddCommGroup M] [Module (S ⧸ Ideal.span {ω}) M]
    (hTRM : IsTotallyReflexive (S ⧸ Ideal.span {ω}) (ModuleCat.of (S ⧸ Ideal.span {ω}) M))
    {MDual : Type u} [AddCommGroup MDual] [Module (S ⧸ Ideal.span {ω})ᵐᵒᵖ MDual]
    [Module Sᵐᵒᵖ MDual] [IsScalarTower Sᵐᵒᵖ (S ⧸ Ideal.span {ω})ᵐᵒᵖ MDual]
    (eDual : MDual ≃ₗ[(S ⧸ Ideal.span {ω})ᵐᵒᵖ] Module.Dual (S ⧸ Ideal.span {ω}) M)
    (m : ℕ) :
    Subsingleton (Ext.{u} (ModuleCat.of Sᵐᵒᵖ MDual) (ModuleCat.of Sᵐᵒᵖ S) (m + 2)) := by
  let R := S ⧸ Ideal.span {ω}
  let eRingOp := opQuotientRingEquiv ω
  let _ : Module (Sᵐᵒᵖ ⧸ Ideal.span {MulOpposite.op ω}) MDual :=
    Module.compHom MDual eRingOp.toRingHom
  have _ : IsScalarTower Sᵐᵒᵖ (Sᵐᵒᵖ ⧸ Ideal.span {MulOpposite.op ω}) MDual :=
    isScalarTower_opQuotient
  let isoMstar : (ModuleCat.restrictScalars.{u} eRingOp.toRingHom).obj
      (ModuleCat.of Rᵐᵒᵖ (Module.Dual R M)) ≅
      ModuleCat.of (Sᵐᵒᵖ ⧸ Ideal.span {MulOpposite.op ω}) MDual :=
    { hom := ConcreteCategory.ofHom
        { toFun := fun φ ↦ eDual.symm (show Module.Dual R M from φ)
          map_add' := fun _ _ ↦ eDual.symm.map_add _ _
          map_smul' := fun x φ ↦ by
            rw [ModuleCat.restrictScalars.smul_def]
            exact eDual.symm.map_smul (eRingOp x) (show Module.Dual R M from φ) }
      inv := ConcreteCategory.ofHom
        { toFun := fun φ ↦ (show (ModuleCat.restrictScalars.{u} eRingOp.toRingHom).obj
            (ModuleCat.of Rᵐᵒᵖ (Module.Dual R M)) from eDual φ)
          map_add' := fun a b ↦ eDual.map_add a b
          map_smul' := fun x φ ↦ by
            rw [ModuleCat.restrictScalars.smul_def]; exact eDual.map_smul (eRingOp x) φ }
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun φ ↦
        eDual.apply_symm_apply (show Module.Dual R M from φ))
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun φ ↦ eDual.symm_apply_apply φ) }
  let RopMod := (ModuleCat.restrictScalars.{u} eRingOp.toRingHom).obj (ModuleCat.of Rᵐᵒᵖ R)
  let isoRop : RopMod ≅ ModuleCat.of (Sᵐᵒᵖ ⧸ Ideal.span {MulOpposite.op ω})
        (Sᵐᵒᵖ ⧸ Ideal.span {MulOpposite.op ω}) :=
    { hom := ConcreteCategory.ofHom
        { toFun := fun (r : RopMod) ↦ eRingOp.symm (MulOpposite.op (show R from r))
          map_add' := fun (a b : RopMod) ↦ by
            change eRingOp.symm (MulOpposite.op ((show R from a) + (show R from b))) = _
            rw [MulOpposite.op_add, map_add]
          map_smul' := fun x (r : RopMod) ↦ by
            rw [ModuleCat.restrictScalars.smul_def]
            change eRingOp.symm (MulOpposite.op ((show R from r) * (eRingOp x).unop)) =
              x * eRingOp.symm (MulOpposite.op (show R from r))
            rw [MulOpposite.op_mul, MulOpposite.op_unop, map_mul, eRingOp.symm_apply_apply] }
      inv := ConcreteCategory.ofHom
        { toFun := fun x ↦ (show RopMod from (eRingOp x).unop)
          map_add' := fun a b ↦ by
            change ((eRingOp (a + b)).unop : R) = (eRingOp a).unop + (eRingOp b).unop
            rw [map_add, MulOpposite.unop_add]
          map_smul' := fun x y ↦ by
            rw [ModuleCat.restrictScalars.smul_def]
            change ((eRingOp (x * y)).unop : R) = (eRingOp y).unop * (eRingOp x).unop
            rw [map_mul, MulOpposite.unop_mul] }
      hom_inv_id := ModuleCat.hom_ext (LinearMap.ext fun (r : RopMod) ↦
        (congrArg MulOpposite.unop (eRingOp.apply_symm_apply _)).trans (MulOpposite.unop_op _))
      inv_hom_id := ModuleCat.hom_ext (LinearMap.ext fun x ↦
        (congrArg eRingOp.symm (MulOpposite.op_unop _)).trans (eRingOp.symm_apply_apply _)) }
  have h1 : Subsingleton (Ext.{u} (ModuleCat.of Rᵐᵒᵖ (Module.Dual R M))
      (ModuleCat.of Rᵐᵒᵖ R) (m + 1)) :=
    ⟨fun a b ↦ by rw [hTRM.ext_dual_eq_zero m a, hTRM.ext_dual_eq_zero m b]⟩
  have h2 : Subsingleton (Ext.{u}
      (ModuleCat.of (Sᵐᵒᵖ ⧸ Ideal.span {MulOpposite.op ω}) MDual)
      (ModuleCat.of (Sᵐᵒᵖ ⧸ Ideal.span {MulOpposite.op ω})
        (Sᵐᵒᵖ ⧸ Ideal.span {MulOpposite.op ω})) (m + 1)) :=
    (((ModuleCat.restrictScalarsEquivalenceOfRingEquiv eRingOp).extAddEquiv.{u, u}
      (ModuleCat.of Rᵐᵒᵖ (Module.Dual R M)) (ModuleCat.of Rᵐᵒᵖ R) (m + 1)).trans
        (TauCeti.extAddEquivOfIso isoMstar isoRop (m + 1))).toEquiv.subsingleton_congr.mp h1
  have h3 : Subsingleton (Ext.{u} (ModuleCat.of Sᵐᵒᵖ MDual) (ModuleCat.of Sᵐᵒᵖ Sᵐᵒᵖ) (m + 2)) :=
    (ModuleCat.subsingleton_ext_quotient_span_singleton_iff (isSMulRegular_op hω) MDual
      (m + 1)).mp h2
  exact (TauCeti.extAddEquivOfIso (Iso.refl _) (opSelfModuleIso (S := S))
    (m + 2)).toEquiv.subsingleton_congr.mp h3

private lemma dualPresentation_comp_eq_zero {M : Type u} [AddCommGroup M]
    [Module (S ⧸ Ideal.span {ω}) M] [Module S M]
    {k : ℕ} (π : (Fin k → S) →ₗ[S] M) (hπ : Function.Surjective π)
    (g : (Fin k → S) →ₗ[S] LinearMap.ker π)
    (hfg : ∀ p, (LinearMap.ker π).subtype (g p) = ω • p)
    {MDual : Type u} [AddCommGroup MDual] [Module (S ⧸ Ideal.span {ω})ᵐᵒᵖ MDual]
    [Module Sᵐᵒᵖ MDual]
    (eDual : MDual ≃ₗ[(S ⧸ Ideal.span {ω})ᵐᵒᵖ] Module.Dual (S ⧸ Ideal.span {ω}) M)
    (δ : Module.Dual S (LinearMap.ker π) →ₗ[Sᵐᵒᵖ] MDual)
    (hδ_apply : ∀ α p, eDual (δ α) (π p) = Ideal.Quotient.mk (Ideal.span {ω}) (α (g p))) :
    δ.comp ((LinearMap.ker π).subtype.lcomp Sᵐᵒᵖ S) = 0 := by
  ext β; apply eDual.injective; ext m; obtain ⟨p, rfl⟩ := hπ m
  rw [LinearMap.comp_apply, hδ_apply, LinearMap.lcomp_apply', LinearMap.comp_apply, hfg p,
    map_smul, smul_eq_mul, map_mul,
    (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl), zero_mul]
  simp

/-- Helper: given a finite free presentation `0 → G --f--> P --π--> M → 0` over `S` of a
finitely generated Gorenstein-projective `R = S ⧸ (ω)`-module `M`, the `Sᵐᵒᵖ`-module
`Module.Dual S G` has vanishing `Ext^{n+1}_{Sᵐᵒᵖ}(G*, S)` for all `n`. -/
private theorem ext_dual_presentation_kernel_eq_zero (hω : ω ∈ nonZeroDivisors S)
    {M : Type u} [AddCommGroup M] [Module (S ⧸ Ideal.span {ω}) M] [Module S M]
    (hTRM : IsTotallyReflexive (S ⧸ Ideal.span {ω}) (ModuleCat.of (S ⧸ Ideal.span {ω}) M))
    {k : ℕ} (π : (Fin k → S) →ₗ[S] M) (hπ : Function.Surjective π)
    (g : (Fin k → S) →ₗ[S] LinearMap.ker π)
    (hfg : ∀ p, (LinearMap.ker π).subtype (g p) = ω • p)
    {MDual : Type u} [AddCommGroup MDual] [Module (S ⧸ Ideal.span {ω})ᵐᵒᵖ MDual]
    [Module Sᵐᵒᵖ MDual] [IsScalarTower Sᵐᵒᵖ (S ⧸ Ideal.span {ω})ᵐᵒᵖ MDual]
    (eDual : MDual ≃ₗ[(S ⧸ Ideal.span {ω})ᵐᵒᵖ] Module.Dual (S ⧸ Ideal.span {ω}) M)
    (δ : Module.Dual S (LinearMap.ker π) →ₗ[Sᵐᵒᵖ] MDual)
    (hδ_apply : ∀ α p, eDual (δ α) (π p) = Ideal.Quotient.mk (Ideal.span {ω}) (α (g p)))
    (hDseq : (ModuleCat.shortComplexOfCompEqZero ((LinearMap.ker π).subtype.lcomp Sᵐᵒᵖ S) δ
      (dualPresentation_comp_eq_zero π hπ g hfg eDual δ hδ_apply)).ShortExact)
    (n : ℕ)
    (e : Ext.{u} (ModuleCat.of Sᵐᵒᵖ (Module.Dual S (LinearMap.ker π))) (ModuleCat.of Sᵐᵒᵖ S)
      (n + 1)) : e = 0 := by
  let Dseq := ModuleCat.shortComplexOfCompEqZero ((LinearMap.ker π).subtype.lcomp Sᵐᵒᵖ S) δ
    (dualPresentation_comp_eq_zero π hπ g hfg eDual δ hδ_apply)
  have : Projective Dseq.X₁ :=
    inferInstanceAs (Projective (ModuleCat.of Sᵐᵒᵖ (Module.Dual S (Fin k → S))))
  have hge0 : (Ext.mk₀ Dseq.f).comp e (zero_add (n + 1)) = 0 := Ext.eq_zero_of_projective _
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₂ hDseq (ModuleCat.of Sᵐᵒᵖ S) e hge0
  cases n with
  | succ m =>
    have hMstar_zero := subsingleton_ext_op_of_isTotallyReflexive hω hTRM eDual m
    rw [← hy, hMstar_zero.elim y 0, Ext.comp_zero]
  | zero =>
    let R := S ⧸ Ideal.span {ω}
    let eRingOp := opQuotientRingEquiv ω
    let _ : Module (Sᵐᵒᵖ ⧸ Ideal.span {MulOpposite.op ω}) MDual :=
      Module.compHom MDual eRingOp.toRingHom
    have _ : IsScalarTower Sᵐᵒᵖ (Sᵐᵒᵖ ⧸ Ideal.span {MulOpposite.op ω}) MDual :=
      isScalarTower_opQuotient
    let isoSop := opSelfModuleIso (S := S)
    let yOp : Ext.{u} (ModuleCat.of Sᵐᵒᵖ MDual) (ModuleCat.of Sᵐᵒᵖ Sᵐᵒᵖ) 1 :=
      y.comp (Ext.mk₀ isoSop.inv) (add_zero 1)
    have hregSop : IsSMulRegular Sᵐᵒᵖ (MulOpposite.op ω) := isSMulRegular_op hω
    obtain ⟨u0, hu0⟩ := (ModuleCat.reesExtQuotientRingLinearEquiv hregSop MDual 0).surjective yOp
    obtain ⟨u, rfl⟩ := (Ext.mk₀_bijective _ _).surjective u0
    let uR : Module.Dual R M →ₗ[Rᵐᵒᵖ] R :=
      { toFun := fun φ ↦ (eRingOp (u.hom (eDual.symm φ))).unop
        map_add' := fun _ _ ↦ by rw [map_add, map_add, map_add, MulOpposite.unop_add]
        map_smul' := fun r φ ↦ by
          obtain ⟨c, rfl⟩ := eRingOp.surjective r
          have h1 : u.hom (eRingOp c • eDual.symm φ) = c * u.hom (eDual.symm φ) :=
            u.hom.map_smul c (eDual.symm φ)
          change (eRingOp (u.hom (eDual.symm (eRingOp c • φ)))).unop =
            (eRingOp (u.hom (eDual.symm φ))).unop * (eRingOp c).unop
          rw [map_smul, h1, map_mul, MulOpposite.unop_mul] }
    obtain ⟨m, hm⟩ := hTRM.bijective_opDualEval.surjective uR
    obtain ⟨p, rfl⟩ := hπ m
    let Tω := (ModuleCat.of Sᵐᵒᵖ Sᵐᵒᵖ).smulShortComplex (MulOpposite.op ω)
    have hTω : Tω.ShortExact := hregSop.smulShortComplex_shortExact (M := ModuleCat.of Sᵐᵒᵖ Sᵐᵒᵖ)
    let opEv {A : Type u} [AddCommGroup A] [Module S A] (a : A) :
        ModuleCat.of Sᵐᵒᵖ (Module.Dual S A) ⟶ ModuleCat.of Sᵐᵒᵖ Sᵐᵒᵖ := ModuleCat.ofHom
      { toFun := fun β ↦ MulOpposite.op (β a), map_add' := fun _ _ ↦ MulOpposite.op_add _ _
        map_smul' := fun s β ↦ by
          obtain ⟨t, rfl⟩ := MulOpposite.op_surjective s
          change MulOpposite.op (β a * t) = MulOpposite.op t * MulOpposite.op (β a)
          rw [MulOpposite.op_mul] }
    let τ₁ : Dseq.X₁ ⟶ Tω.X₁ := opEv p
    let τ₂ : Dseq.X₂ ⟶ Tω.X₂ := opEv (g p)
    let τ₃ : Dseq.X₃ ⟶ Tω.X₃ :=
      (ModuleCat.restrictScalarsAlgebraMapIso (R := Sᵐᵒᵖ)
          (S := Sᵐᵒᵖ ⧸ Ideal.span {MulOpposite.op ω}) MDual).inv ≫
        (ModuleCat.restrictScalars.{u, u, u}
          (Ideal.Quotient.mk (Ideal.span {MulOpposite.op ω}))).map
            (u ≫ (QuotSMulTop.selfQuotientLinearEquiv (MulOpposite.op ω)).symm.toModuleIso.hom) ≫
        (ModuleCat.restrictScalarsAlgebraMapIso (R := Sᵐᵒᵖ)
          (S := Sᵐᵒᵖ ⧸ Ideal.span {MulOpposite.op ω}) (QuotSMulTop (MulOpposite.op ω) Sᵐᵒᵖ)).hom
    let morSeq : Dseq ⟶ Tω :=
      { τ₁ := τ₁, τ₂ := τ₂, τ₃ := τ₃
        comm₁₂ := ModuleCat.hom_ext (LinearMap.ext fun β ↦ by
          change MulOpposite.op ω * MulOpposite.op (β p) =
            MulOpposite.op (β ((LinearMap.ker π).subtype (g p)))
          rw [hfg p, map_smul, smul_eq_mul, mul_comm, MulOpposite.op_mul])
        comm₂₃ := ModuleCat.hom_ext (LinearMap.ext fun α ↦ by
          have hL : (τ₂ ≫ Tω.g).hom α = Submodule.Quotient.mk (MulOpposite.op (α (g p))) := rfl
          have hR : (Dseq.g ≫ τ₃).hom α =
              (QuotSMulTop.selfQuotientLinearEquiv (MulOpposite.op ω)).symm (u.hom (δ α)) := by
            change (ModuleCat.restrictScalarsAlgebraMapIso (R := Sᵐᵒᵖ)
                (S := Sᵐᵒᵖ ⧸ Ideal.span {MulOpposite.op ω})
                (QuotSMulTop (MulOpposite.op ω) Sᵐᵒᵖ)).hom
              (((ModuleCat.restrictScalars (Ideal.Quotient.mk
                  (Ideal.span {MulOpposite.op ω}))).map
                (u ≫ (QuotSMulTop.selfQuotientLinearEquiv
                  (MulOpposite.op ω)).symm.toModuleIso.hom))
                ((ModuleCat.restrictScalarsAlgebraMapIso (R := Sᵐᵒᵖ)
                  (S := Sᵐᵒᵖ ⧸ Ideal.span {MulOpposite.op ω}) MDual).inv (δ α))) = _
            rw [ModuleCat.restrictScalarsAlgebraMapIso_inv_apply]
            exact ModuleCat.restrictScalarsAlgebraMapIso_hom_apply _ _
          have hu_eq : u.hom (δ α) =
              Ideal.Quotient.mk (Ideal.span {MulOpposite.op ω}) (MulOpposite.op (α (g p))) := by
            apply eRingOp.injective; apply MulOpposite.unop_injective
            have hhm := LinearMap.congr_fun hm (eDual (δ α))
            rw [opDualEval_apply] at hhm
            change (eDual (δ α)) (π p) = (eRingOp (u.hom (eDual.symm (eDual (δ α))))).unop at hhm
            rw [eDual.symm_apply_apply] at hhm; rw [← hhm, hδ_apply α p]; rfl
          rw [hL, hR, hu_eq, QuotSMulTop.selfQuotientLinearEquiv_symm_apply_mk]; rfl) }
    have hyOp_eq : yOp = hDseq.extClass.comp (Ext.mk₀ τ₁) (add_zero 1) := by
      have h1 : yOp = (Ext.mk₀ τ₃).comp hTω.extClass (zero_add 1) := by
        rw [← hu0]; exact ModuleCat.reesExtQuotientRingLinearEquiv_zero_mk₀ hregSop MDual u
      rw [h1]; exact (ShortComplex.ShortExact.extClass_naturality hDseq hTω morSeq).symm
    have heOp : e.comp (Ext.mk₀ isoSop.inv) (add_zero 1) = 0 := by
      rw [← hy, Ext.comp_assoc (Ext.mk₀ Dseq.g) y (Ext.mk₀ isoSop.inv)
        (zero_add 1) (add_zero 1) (zero_add 1)]
      change (Ext.mk₀ Dseq.g).comp yOp (zero_add 1) = 0
      rw [hyOp_eq]; exact hDseq.comp_extClass_assoc (Ext.mk₀ τ₁) (add_zero 1)
    have hcancel := congrArg (fun z ↦ z.comp (Ext.mk₀ isoSop.hom) (add_zero 1)) heOp
    rw [Ext.zero_comp, Ext.comp_assoc e (Ext.mk₀ isoSop.inv) (Ext.mk₀ isoSop.hom)
        (add_zero 1) (add_zero 0) (add_zero 1),
      Ext.mk₀_comp_mk₀, isoSop.inv_hom_id, Ext.comp_mk₀_id] at hcancel
    exact hcancel

private noncomputable def exists_linearMap_mul_eq {ω : S} (hregS : IsSMulRegular S ω)
    {A : Type u} [AddCommGroup A] [Module S A] (φ : A →ₗ[S] S)
    (hdiv : ∀ a, ∃ s : S, ω * s = φ a) :
    { χ : Module.Dual S A // ∀ a, ω * χ a = φ a } :=
  ⟨{ toFun := fun a ↦ (hdiv a).choose
     map_add' := fun a b ↦ hregS (by
       change ω * (hdiv (a + b)).choose = ω * ((hdiv a).choose + (hdiv b).choose)
       rw [mul_add, (hdiv _).choose_spec, (hdiv _).choose_spec, (hdiv _).choose_spec, map_add])
     map_smul' := fun r a ↦ hregS (by
       change ω * (hdiv (r • a)).choose = ω * (r * (hdiv a).choose)
       rw [← mul_assoc, mul_comm ω r, mul_assoc, (hdiv _).choose_spec, (hdiv _).choose_spec,
         map_smul, smul_eq_mul]) }, fun a ↦ (hdiv a).choose_spec⟩

/-- Existence and exactness of the connecting `Sᵐᵒᵖ`-linear map `δ : G* →ₗ[Sᵐᵒᵖ] M*_R` for a
finite free presentation `0 → G → P --π--> M → 0` over `S`. -/
private theorem exists_presentationDual_exact {ω : S} (hregS : IsSMulRegular S ω)
    {M : Type u} [AddCommGroup M] [Module (S ⧸ Ideal.span {ω}) M] [Module S M]
    [IsScalarTower S (S ⧸ Ideal.span {ω}) M]
    {k : ℕ} (π : (Fin k → S) →ₗ[S] M) (hπ : Function.Surjective π)
    (g : (Fin k → S) →ₗ[S] LinearMap.ker π)
    (hfg : ∀ p, (LinearMap.ker π).subtype (g p) = ω • p) :
    let _ : Module Sᵐᵒᵖ (Module.Dual (S ⧸ Ideal.span {ω}) M) :=
      Module.compHom _ (RingHom.op (Ideal.Quotient.mk (Ideal.span {ω})))
    ∃ δ : Module.Dual S (LinearMap.ker π) →ₗ[Sᵐᵒᵖ] Module.Dual (S ⧸ Ideal.span {ω}) M,
      (∀ α p, δ α (π p) = Ideal.Quotient.mk (Ideal.span {ω}) (α (g p))) ∧
      Function.Injective ((LinearMap.ker π).subtype.lcomp Sᵐᵒᵖ S) ∧
      Function.Surjective δ ∧
      Function.Exact ((LinearMap.ker π).subtype.lcomp Sᵐᵒᵖ S) δ := by
  let qR : S →+* S ⧸ Ideal.span {ω} := Ideal.Quotient.mk (Ideal.span {ω})
  let _ : Module Sᵐᵒᵖ (Module.Dual (S ⧸ Ideal.span {ω}) M) :=
    Module.compHom _ (RingHom.op qR)
  have hgf : ∀ x : LinearMap.ker π, g ((LinearMap.ker π).subtype x) = ω • x :=
    fun x ↦ Subtype.ext (hfg x.1)
  let δAux : Module.Dual S (LinearMap.ker π) → (M →ₗ[S] (S ⧸ Ideal.span {ω})) := fun α ↦
    (Submodule.liftQ (LinearMap.ker π)
      (((Ideal.Quotient.mkₐ S (Ideal.span {ω})).toLinearMap.comp α).comp g) fun p hp ↦ by
        change qR (α (g p)) = 0
        rw [show g p = ω • (⟨p, hp⟩ : LinearMap.ker π) from Subtype.ext (hfg p), map_smul,
          smul_eq_mul, map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl),
          zero_mul]).comp (LinearMap.quotKerEquivOfSurjective π hπ).symm.toLinearMap
  have hδAux : ∀ α p, δAux α (π p) = qR (α (g p)) := fun α p ↦ by
    have hq : (LinearMap.quotKerEquivOfSurjective π hπ).symm (π p) = Submodule.Quotient.mk p :=
      (LinearMap.quotKerEquivOfSurjective π hπ).injective
        ((LinearEquiv.apply_symm_apply _ _).trans rfl)
    dsimp only [δAux, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]; rw [hq]; rfl
  let δ : Module.Dual S (LinearMap.ker π) →ₗ[Sᵐᵒᵖ] Module.Dual (S ⧸ Ideal.span {ω}) M :=
    { toFun := fun α ↦ LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective (δAux α)
      map_add' := fun α β ↦ by
        ext m; obtain ⟨p, rfl⟩ := hπ m
        change δAux (α + β) (π p) = δAux α (π p) + δAux β (π p)
        rw [hδAux, hδAux, hδAux, LinearMap.add_apply, map_add]
      map_smul' := fun s α ↦ by
        obtain ⟨t, rfl⟩ := MulOpposite.op_surjective s; ext m; obtain ⟨p, rfl⟩ := hπ m
        change δAux (MulOpposite.op t • α) (π p) =
          (RingHom.op qR (MulOpposite.op t) •
            LinearMap.extendScalarsOfSurjective Ideal.Quotient.mk_surjective (δAux α)) (π p)
        rw [hδAux]; change qR (α (g p) * t) = δAux α (π p) * qR t; rw [hδAux, map_mul] }
  have hδ_apply : ∀ α p, δ α (π p) = qR (α (g p)) := hδAux
  let fDual : Module.Dual S (Fin k → S) →ₗ[Sᵐᵒᵖ] Module.Dual S (LinearMap.ker π) :=
    (LinearMap.ker π).subtype.lcomp Sᵐᵒᵖ S
  have hfDual_inj : Function.Injective fDual :=
    (injective_iff_map_eq_zero fDual).mpr fun β hβ ↦ LinearMap.ext fun p ↦ hregS (by
      change ω * β p = ω * 0; rw [mul_zero, ← smul_eq_mul, ← map_smul, ← hfg p]
      exact LinearMap.congr_fun hβ (g p))
  have hδ_surj : Function.Surjective δ := fun φ ↦ by
    obtain ⟨ψ, hψ⟩ := Module.projective_lifting_property
      (Ideal.Quotient.mkₐ S (Ideal.span {ω})).toLinearMap ((φ.restrictScalars S).comp π)
      Ideal.Quotient.mk_surjective
    have hdiv : ∀ x : LinearMap.ker π, ∃ s : S, ω * s = (ψ.comp (LinearMap.ker π).subtype) x :=
      fun x ↦ by
        have h0 : qR (ψ ((LinearMap.ker π).subtype x)) = 0 := by
          have h1 := LinearMap.congr_fun hψ ((LinearMap.ker π).subtype x)
          change qR (ψ ((LinearMap.ker π).subtype x)) = φ (π x.1) at h1
          rw [h1, x.2, map_zero]
        obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
        exact ⟨s, hs.symm⟩
    obtain ⟨α, hα⟩ := exists_linearMap_mul_eq hregS (ψ.comp (LinearMap.ker π).subtype) hdiv
    refine ⟨α, ?_⟩
    ext m; obtain ⟨p, rfl⟩ := hπ m; rw [hδ_apply α p]
    have hαgp : α (g p) = ψ p := hregS (by
      change ω * α (g p) = ω * ψ p; rw [hα, LinearMap.comp_apply, hfg p, map_smul, smul_eq_mul])
    rw [hαgp]; exact LinearMap.congr_fun hψ p
  have hex_dual : Function.Exact fDual δ := fun α ↦ ⟨fun hα ↦ by
    have hdiv : ∀ p : Fin k → S, ∃ s : S, ω * s = (α.comp g) p := fun p ↦ by
      have h0 : qR (α (g p)) = 0 := by rw [← hδ_apply α p, hα]; rfl
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
      exact ⟨s, hs.symm⟩
    obtain ⟨β, hβ⟩ := exists_linearMap_mul_eq hregS (α.comp g) hdiv
    refine ⟨β, ?_⟩
    ext x; apply hregS; change ω * β ((LinearMap.ker π).subtype x) = ω * α x
    rw [hβ, LinearMap.comp_apply, hgf x, map_smul, smul_eq_mul], by
    rintro ⟨β, rfl⟩; ext m; obtain ⟨p, rfl⟩ := hπ m; rw [hδ_apply (fDual β) p]
    change qR (β ((LinearMap.ker π).subtype (g p))) = 0
    rw [hfg p, map_smul, smul_eq_mul, map_mul,
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl), zero_mul]⟩
  exact ⟨δ, hδ_apply, hfDual_inj, hδ_surj, hex_dual⟩

/-- Reflexivity of `LinearMap.ker π` for a finite free presentation `0 → G → P --π--> M → 0`
of a totally reflexive `(S ⧸ Ideal.span {ω})`-module `M`. -/
private theorem opDualEval_bijective_of_presentation {ω : S} (hregS : IsSMulRegular S ω)
    {M : Type u} [AddCommGroup M] [Module (S ⧸ Ideal.span {ω}) M] [Module S M]
    (hTRM : IsTotallyReflexive (S ⧸ Ideal.span {ω}) (ModuleCat.of (S ⧸ Ideal.span {ω}) M))
    {k : ℕ} (π : (Fin k → S) →ₗ[S] M) (g : (Fin k → S) →ₗ[S] LinearMap.ker π)
    (hfg : ∀ p, (LinearMap.ker π).subtype (g p) = ω • p)
    [Module Sᵐᵒᵖ (Module.Dual (S ⧸ Ideal.span {ω}) M)]
    (δ : Module.Dual S (LinearMap.ker π) →ₗ[Sᵐᵒᵖ] Module.Dual (S ⧸ Ideal.span {ω}) M)
    (hδ_apply : ∀ α p, δ α (π p) = Ideal.Quotient.mk (Ideal.span {ω}) (α (g p)))
    (hδ_surj : Function.Surjective δ) :
    Function.Bijective (opDualEval S (LinearMap.ker π)) := by
  have hbijP := opDualEval_bijective S (Fin k → S)
  have hgf : ∀ x : LinearMap.ker π, g ((LinearMap.ker π).subtype x) = ω • x :=
    fun x ↦ Subtype.ext (hfg x.1)
  let fDual : Module.Dual S (Fin k → S) →ₗ[Sᵐᵒᵖ] Module.Dual S (LinearMap.ker π) :=
    (LinearMap.ker π).subtype.lcomp Sᵐᵒᵖ S
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦
      Subtype.val_injective (hbijP.injective ?_), fun Φ ↦ ?_⟩
  · change opDualEval S (Fin k → S) ((LinearMap.ker π).subtype x) =
      opDualEval S (Fin k → S) ((LinearMap.ker π).subtype 0)
    rw [map_zero, map_zero, opDualEval_naturality S (LinearMap.ker π).subtype x, hx, map_zero]
  · let Ψ : Module.Dual S (Fin k → S) →ₗ[Sᵐᵒᵖ] S := fDual.lcomp S S Φ
    obtain ⟨p, hp⟩ := hbijP.surjective Ψ
    have heval : ∀ α : Module.Dual S (LinearMap.ker π), α (g p) = Φ α * ω := fun α ↦ by
      let β : Module.Dual S (Fin k → S) := α.comp g
      have hfβ : fDual β = MulOpposite.op ω • α := by
        ext y; change α (g ((LinearMap.ker π).subtype y)) = α y * ω
        rw [hgf y, map_smul, smul_eq_mul, mul_comm]
      have h1 : β p = Φ (fDual β) := by simpa [opDualEval_apply, Ψ] using LinearMap.congr_fun hp β
      rw [hfβ, map_smul] at h1; exact h1
    have hπp : π p = 0 := hTRM.bijective_opDualEval.injective (by
      rw [map_zero]; ext φ; obtain ⟨α, rfl⟩ := hδ_surj φ
      have hqω : Ideal.Quotient.mk (Ideal.span {ω}) ω = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl)
      rw [opDualEval_apply, LinearMap.zero_apply, hδ_apply α p, heval α, map_mul, hqω, mul_zero])
    obtain ⟨x, hx⟩ := (LinearMap.exact_subtype_ker_map π p).mp hπp
    refine ⟨x, ?_⟩
    ext α; apply hregS; rw [opDualEval_apply]; change ω * α x = ω * Φ α
    have h1 := heval α
    rw [← hx, hgf x, map_smul, smul_eq_mul] at h1; rw [h1, mul_comm]

variable [IsNoetherianRing S]

/-- Helper: given a finitely generated Gorenstein-projective `(S ⧸ Ideal.span {ω})`-module `M`,
choose a finite free presentation `0 ⟶ G --f--> P --π--> M ⟶ 0` over `S`; then `G` is totally
reflexive (hence Gorenstein-projective) over `S`, giving `X ∈ Mon(ω, G)` with `cokernelMod X ≅ M`.
-/
private theorem isGorensteinProjective_kernel_presentation_of_quotient (hω : ω ∈ nonZeroDivisors S)
    (M : GorensteinProjectiveModuleCat.{u} (S ⧸ Ideal.span {ω})) :
    ∃ X : MonGorensteinProjectiveCat S ω,
      Nonempty ((cokernelToGorensteinProjective hω).obj X ≅ M) := by
  let R := S ⧸ Ideal.span {ω}
  let qR : S →+* R := Ideal.Quotient.mk (Ideal.span {ω})
  have hregS : IsSMulRegular S ω := Module.Flat.isSMulRegular_of_nonZeroDivisors hω
  have : IsNoetherianRing R := isNoetherianRing_of_surjective S R qR Ideal.Quotient.mk_surjective
  have : IsNoetherianRing Sᵐᵒᵖ := isNoetherianRing_op_iff.mpr inferInstance
  have : IsNoetherianRing Rᵐᵒᵖ := isNoetherianRing_op_iff.mpr inferInstance
  have hTRM : IsTotallyReflexive R M.obj := M.property.isTotallyReflexive
  let _ : Module S M.obj := Module.compHom M.obj qR
  have _ : IsScalarTower S R M.obj := ⟨fun s r m ↦ by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective r
    change qR (s * t) • m = qR s • (qR t • m); rw [map_mul, mul_smul]⟩
  have hωM : ∀ m : M.obj, ω • m = 0 := fun m ↦ by
    change qR ω • m = 0
    rw [(Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl), zero_smul]
  have hMfinS : Module.Finite S M.obj := by
    obtain ⟨s, hs⟩ := M.property.finite.fg_top
    refine ⟨⟨s, le_antisymm le_top fun x _ ↦ ?_⟩⟩
    have hx : x ∈ Submodule.span R (s : Set M.obj) := hs.symm ▸ trivial
    refine Submodule.span_induction (p := fun y _ ↦ y ∈ Submodule.span S (s : Set M.obj))
      (fun y hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun y z _ _ hy hz ↦ Submodule.add_mem _ hy hz) (fun r y _ hy ↦ ?_) hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r; exact Submodule.smul_mem _ a hy
  obtain ⟨k, π, hπ⟩ := Module.Finite.exists_fin' S M.obj
  let f : LinearMap.ker π →ₗ[S] (Fin k → S) := (LinearMap.ker π).subtype
  have hSseq : (ModuleCat.shortComplexOfCompEqZero f π (by ext g; exact g.2)).ShortExact :=
    ModuleCat.shortComplex_shortExact _ (LinearMap.exact_subtype_ker_map π) Subtype.val_injective hπ
  have : Projective (ModuleCat.of S (Fin k → S)) := inferInstance
  let g : (Fin k → S) →ₗ[S] LinearMap.ker π :=
    { toFun := fun p ↦ ⟨ω • p, by rw [LinearMap.mem_ker, map_smul, hωM]⟩
      map_add' := fun a b ↦ Subtype.ext (smul_add ω a b)
      map_smul' := fun r a ↦ Subtype.ext (smul_comm ω r a) }
  have hextG : ∀ (n : ℕ)
      (e : Ext.{u} (ModuleCat.of S (LinearMap.ker π)) (ModuleCat.of S S) (n + 1)), e = 0 := by
    intro n e
    have hMsub : Subsingleton (Ext.{u} (ModuleCat.of S M.obj) (ModuleCat.of S S) (n + 2)) := by
      rw [← ModuleCat.subsingleton_ext_quotient_span_singleton_iff hregS M.obj (n + 1)]
      exact ⟨fun a b ↦ by rw [hTRM.ext_eq_zero n a, hTRM.ext_eq_zero n b]⟩
    obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hSseq (ModuleCat.of S S) e
      (by omega : 1 + (n + 1) = n + 2) (hMsub.elim _ _)
    rw [← hy, Ext.eq_zero_of_projective y, Ext.comp_zero]
  let _ : Module Sᵐᵒᵖ (Module.Dual R M.obj) := Module.compHom (Module.Dual R M.obj) (RingHom.op qR)
  have hTowerDual : IsScalarTower Sᵐᵒᵖ (S ⧸ Ideal.span {ω})ᵐᵒᵖ
      (Module.Dual (S ⧸ Ideal.span {ω}) M.obj) := ⟨fun s r φ ↦ by
    obtain ⟨t, rfl⟩ := MulOpposite.op_surjective s; obtain ⟨u, rfl⟩ := MulOpposite.op_surjective r
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective u
    ext m; change φ m * qR (v * t) = (φ m * qR v) * qR t; rw [map_mul, mul_assoc]⟩
  obtain ⟨δ, hδ_apply, hfDual_inj, hδ_surj, hex_dual⟩ :=
    exists_presentationDual_exact hregS π hπ g (fun _ ↦ rfl)
  have hDseq : (ModuleCat.shortComplexOfCompEqZero ((LinearMap.ker π).subtype.lcomp Sᵐᵒᵖ S) δ
      (dualPresentation_comp_eq_zero π hπ g (fun _ ↦ rfl) (LinearEquiv.refl _ _) δ
        hδ_apply)).ShortExact :=
    ModuleCat.shortComplex_shortExact _ hex_dual hfDual_inj hδ_surj
  have hbijG := opDualEval_bijective_of_presentation hregS hTRM π g (fun _ ↦ rfl) δ hδ_apply hδ_surj
  have hextDualG : ∀ (n : ℕ)
      (e : Ext.{u} (ModuleCat.of Sᵐᵒᵖ (Module.Dual S (LinearMap.ker π))) (ModuleCat.of Sᵐᵒᵖ S)
        (n + 1)), e = 0 :=
    @ext_dual_presentation_kernel_eq_zero S _ ω hω M.obj _ _ _ hTRM k π hπ g (fun _ ↦ rfl)
      (Module.Dual R M.obj) _ _ _ hTowerDual (LinearEquiv.refl _ _) δ hδ_apply hDseq
  have hG_GP : IsGorensteinProjective S (ModuleCat.of S (LinearMap.ker π)) :=
    (isTotallyReflexive_iff_isGorensteinProjective (ModuleCat.of S (LinearMap.ker π))).mp
      ⟨inferInstance, hbijG, hextG, hextDualG⟩
  let fFG : FGModuleCat.of S (LinearMap.ker π) ⟶ FGModuleCat.of S (Fin k → S) := FGModuleCat.ofHom f
  have hfFG_mono : Mono fFG := (forget₂ (FGModuleCat.{u} S) (ModuleCat.{u} S)).mono_of_mono_map
    ((ModuleCat.mono_iff_injective (ModuleCat.ofHom f)).mpr Subtype.val_injective)
  let X : MonGorensteinProjectiveCat S ω := @mkMonGorensteinProjective S _ ω
    (FGModuleCat.of S (LinearMap.ker π)) (FGModuleCat.of S (Fin k → S)) fFG hfFG_mono hG_GP
    inferInstance (fun p ↦ ⟨g p, rfl⟩)
  have hrange_eq : LinearMap.range fFG.hom.hom = LinearMap.ker π := by
    ext p; simp only [LinearMap.mem_range, LinearMap.mem_ker]
    exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun hp ↦ ⟨⟨p, hp⟩, rfl⟩⟩
  let eModS : CokernelCarrier X ≃ₗ[S] M.obj :=
    (Submodule.quotEquivOfEq _ _ hrange_eq).trans (LinearMap.quotKerEquivOfSurjective π hπ)
  exact ⟨X, ⟨ObjectProperty.isoMk (IsGorensteinProjective R)
    (LinearEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective eModS).toModuleIso⟩⟩

/-- The stable cokernel functor `stableCokernelToGorensteinProjective hω` is essentially
surjective. -/
theorem stableCokernelToGorensteinProjective_essSurj (hω : ω ∈ nonZeroDivisors S) :
    (stableCokernelToGorensteinProjective hω).EssSurj where
  mem_essImage Y := by
    obtain ⟨M, rfl⟩ : ∃ M : GorensteinProjectiveModuleCat.{u} (S ⧸ Ideal.span {ω}),
        (GorensteinProjectiveModuleCat.exactStructure.{u}
          (S ⧸ Ideal.span {ω})).projectiveStableFunctor.obj M = Y :=
      ⟨Y.as, rfl⟩
    obtain ⟨X, ⟨e⟩⟩ := isGorensteinProjective_kernel_presentation_of_quotient hω M
    refine ⟨(exactStructure S ω).projectiveStableFunctor.obj X, ⟨?_⟩⟩
    exact eqToIso (stableCokernelToGorensteinProjective_obj_projectiveStableFunctor_obj hω X) ≪≫
      (GorensteinProjectiveModuleCat.exactStructure.{u}
        (S ⧸ Ideal.span {ω})).projectiveStableFunctor.mapIso e

/-- The stable cokernel functor `stableCokernelToGorensteinProjective hω` is an equivalence of
categories. -/
theorem stableCokernelToGorensteinProjective_isEquivalence (hω : ω ∈ nonZeroDivisors S) :
    (stableCokernelToGorensteinProjective hω).IsEquivalence :=
  have := stableCokernelToGorensteinProjective_full hω
  have := stableCokernelToGorensteinProjective_faithful hω
  have := stableCokernelToGorensteinProjective_essSurj hω
  {}

/-- The bundled equivalence of stable categories
`Mon_underline(ω, G) ≌ Gproj_underline(S ⧸ Ideal.span {ω})` induced by the cokernel functor. -/
noncomputable def stableMonGorensteinProjectiveEquivGorensteinProjective
    (hω : ω ∈ nonZeroDivisors S) :
    (exactStructure S ω).ProjectiveStableCategory ≌
      (GorensteinProjectiveModuleCat.exactStructure.{u}
        (S ⧸ Ideal.span {ω})).ProjectiveStableCategory :=
  have := stableCokernelToGorensteinProjective_isEquivalence hω
  (stableCokernelToGorensteinProjective hω).asEquivalence

/-- The forward functor of `stableMonGorensteinProjectiveEquivGorensteinProjective hω` is
definitionally `stableCokernelToGorensteinProjective hω`. -/
@[simp]
theorem stableMonGorensteinProjectiveEquivGorensteinProjective_functor
    (hω : ω ∈ nonZeroDivisors S) :
    (stableMonGorensteinProjectiveEquivGorensteinProjective hω).functor =
      stableCokernelToGorensteinProjective hω := rfl

/-- Shift compatibility for the inverse of
`stableMonGorensteinProjectiveEquivGorensteinProjective hω`. -/
@[instance_reducible]
noncomputable def stableMonGorensteinProjectiveEquivGorensteinProjectiveInverseCommShift
    (hω : ω ∈ nonZeroDivisors S) :
    let := (exactStructure_isFrobenius hω).stableHasShift
    let := (GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u, u}
      (A := S ⧸ Ideal.span {ω})).stableHasShift
    (stableMonGorensteinProjectiveEquivGorensteinProjective hω).inverse.CommShift ℤ :=
  let := (exactStructure_isFrobenius hω).stableHasShift
  let := (GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u, u}
    (A := S ⧸ Ideal.span {ω})).stableHasShift
  let : (stableMonGorensteinProjectiveEquivGorensteinProjective hω).functor.CommShift ℤ :=
    stableCokernelToGorensteinProjectiveCommShift hω
  (stableMonGorensteinProjectiveEquivGorensteinProjective hω).commShiftInverse ℤ

/-- **Triangle equivalence between `Mon_underline(ω, G)` and `Gproj_underline(S/(ω))`**:
`stableMonGorensteinProjectiveEquivGorensteinProjective hω` is a triangle equivalence sending
`(G --f--> P)` to `Coker(f)`. -/
theorem stableMonGorensteinProjectiveEquivGorensteinProjective_isTriangulated
    (hω : ω ∈ nonZeroDivisors S) :
    let := (exactStructure_isFrobenius hω).stableHasShift
    let := (GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u, u}
      (A := S ⧸ Ideal.span {ω})).stableHasShift
    let : ∀ n : ℤ, (shiftFunctor (exactStructure S ω).ProjectiveStableCategory n).Additive :=
      (exactStructure_isFrobenius hω).stableShiftFunctor_additive
    let : ∀ n : ℤ, (shiftFunctor (GorensteinProjectiveModuleCat.exactStructure.{u}
        (S ⧸ Ideal.span {ω})).ProjectiveStableCategory n).Additive :=
      (GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u, u}
        (A := S ⧸ Ideal.span {ω})).stableShiftFunctor_additive
    let := (exactStructure_isFrobenius hω).stablePretriangulated
    let := (GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u, u}
      (A := S ⧸ Ideal.span {ω})).stablePretriangulated
    let : (stableMonGorensteinProjectiveEquivGorensteinProjective hω).functor.CommShift ℤ :=
      stableCokernelToGorensteinProjectiveCommShift hω
    let := stableMonGorensteinProjectiveEquivGorensteinProjectiveInverseCommShift hω
    let := (stableMonGorensteinProjectiveEquivGorensteinProjective hω).commShift_of_functor ℤ
    (stableMonGorensteinProjectiveEquivGorensteinProjective hω).IsTriangulated := by
  let := (exactStructure_isFrobenius hω).stableHasShift
  let := (GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u, u}
    (A := S ⧸ Ideal.span {ω})).stableHasShift
  let : ∀ n : ℤ, (shiftFunctor (exactStructure S ω).ProjectiveStableCategory n).Additive :=
    (exactStructure_isFrobenius hω).stableShiftFunctor_additive
  let : ∀ n : ℤ, (shiftFunctor (GorensteinProjectiveModuleCat.exactStructure.{u}
      (S ⧸ Ideal.span {ω})).ProjectiveStableCategory n).Additive :=
    (GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u, u}
      (A := S ⧸ Ideal.span {ω})).stableShiftFunctor_additive
  let := (exactStructure_isFrobenius hω).stablePretriangulated
  let := (GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u, u}
    (A := S ⧸ Ideal.span {ω})).stablePretriangulated
  let : (stableMonGorensteinProjectiveEquivGorensteinProjective hω).functor.CommShift ℤ :=
    stableCokernelToGorensteinProjectiveCommShift hω
  let := stableMonGorensteinProjectiveEquivGorensteinProjectiveInverseCommShift hω
  let := (stableMonGorensteinProjectiveEquivGorensteinProjective hω).commShift_of_functor ℤ
  exact Equivalence.IsTriangulated.mk' _ (stableCokernelToGorensteinProjective_isTriangulated hω)

end EssentialSurjectivity

end Papers.arxiv_2405_16514
