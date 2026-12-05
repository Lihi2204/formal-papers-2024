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

public import PaperLib.RingTheory.Gorenstein.SingularityTriangulated
public import Papers.arxiv_2405_16514.CokernelEquivalence
public import Papers.arxiv_2405_16514.MatrixFactorization

import PaperLib.RingTheory.Gorenstein.SingularityRegularity
import TauCeti.RingTheory.Localization.PrincipalIdealRing

/-!
# Singularity Category Comparison for `Mon(ω, G)` and `Mon(ω, P)` (`arXiv:2405.16514`)

Formalization of Theorems 3.5 (`\label{gor}`), 3.6 (`\label{reg1}`), Theorem 1.2(1)–(2), and the
commutative triangle-functor comparison diagram from Section 1 of Bahlekeh, Fotouhi, Hamlehdari,
and Salarian, *The stable category of monomorphisms between (Gorenstein) projective modules with
applications* (`arXiv:2405.16514`).

Let $S$ be a commutative Noetherian ring, $\omega \in S$ a non-zerodivisor, and
$R = S / (\omega)$. Composing the stable cokernel equivalence
$\underline{T}_1 : \underline{\mathrm{Mon}}(\omega, \mathcal{G}) \xrightarrow{\sim}
\underline{\mathcal{G}}(R)$ (`stableCokernelToGorensteinProjective hω`) with Chen's fully faithful
triangle functor $T_2 : \underline{\mathcal{G}}(R) \hookrightarrow \mathsf{D}_{\mathrm{sg}}(R)$
(`GorensteinProjectiveModuleCat.toSingularityCategory R`), we obtain:

1. **The singularity functor $T : \underline{\mathrm{Mon}}(\omega, \mathcal{G}) \to
   \mathsf{D}_{\mathrm{sg}}(R)$**:
   `monGorensteinProjectiveToSingularity hω` sends $(G \xrightarrow{f} P)$ to $\mathrm{Coker}(f)$
   placed in degree $0$ of the singularity category. It is additive, full, faithful,
   shift-compatible (`CommShift ℤ`), and triangulated (`IsTriangulated`). When $S$ is local and
   $\omega \in \mathfrak{m}$, $T$ is essentially surjective if and only if $R$ is
   Iwanaga–Gorenstein, if and only if $S$ is Iwanaga–Gorenstein (and hence if and only if both
   $R$ and $S$ are Iwanaga–Gorenstein).
2. **The restricted singularity functor $T \circ \underline{i} :
   \underline{\mathrm{Mon}}(\omega, \mathcal{P}) \to \mathsf{D}_{\mathrm{sg}}(R)$**:
   `monProjectiveToSingularity hω` is additive, full, faithful, shift-compatible (`CommShift ℤ`),
   and triangulated (`IsTriangulated`). When $S$ is local and $\omega \in \mathfrak{m}$,
   $T \circ \underline{i}$ is essentially surjective if and only if $S$ is a regular local ring.
3. **Compatibility with Orlov's singularity functor on $\mathsf{DB}(\omega)$**:
   The natural isomorphism `monProjectiveToMatrixFactorizationCompCokernelIso hω` identifies the
   reduced matrix-factorization cokernel of $(P \xrightarrow{f} Q \xrightarrow{f_\Sigma} P)$ with
   `cokernelMod (i.obj (P --f--> Q))`, inducing the commutative diagram
   `stableMonProjectiveEquivDBCompToSingularityIso hω` comparing
   `stableMonProjectiveEquivDB hω .functor ⋙ toSingularityCategory hω` with
   `monProjectiveToSingularity hω`.
4. **Non-vacuity witness**:
   Over the regular local ring $S = \mathbb{Z}_{(2)}$ with non-zerodivisor
   $\omega = 4 \in \mathfrak{m}$ (whose hypersurface quotient $\mathbb{Z}_{(2)}/(4) \cong
   \mathbb{Z}/4\mathbb{Z}$ is a singular Gorenstein hypersurface), both
   `monGorensteinProjectiveToSingularity` and `monProjectiveToSingularity` are equivalences, and
   the object $(S \xrightarrow{\cdot 2} S)$ has nonzero image in $\underline{\mathrm{Mon}}(4,
   \mathcal{P})$, $\underline{\mathrm{Mon}}(4, \mathcal{G})$, and $\mathsf{D}_{\mathrm{sg}}(R)$.

## Main declarations

- `Papers.arxiv_2405_16514.monGorensteinProjectiveToSingularity`,
  `Papers.arxiv_2405_16514.monGorensteinProjectiveToSingularity_def`,
  `Papers.arxiv_2405_16514.monGorensteinProjectiveToSingularity_obj_projectiveStableFunctor_obj`,
  `Papers.arxiv_2405_16514.monGorensteinProjectiveToSingularity_additive`,
  `Papers.arxiv_2405_16514.monGorensteinProjectiveToSingularity_full`,
  `Papers.arxiv_2405_16514.monGorensteinProjectiveToSingularity_faithful`,
  `Papers.arxiv_2405_16514.monGorensteinProjectiveToSingularityCommShift`,
  `Papers.arxiv_2405_16514.monGorensteinProjectiveToSingularity_isTriangulated`: the fully faithful
  triangle functor $T : \underline{\mathrm{Mon}}(\omega, \mathcal{G}) \to
  \mathsf{D}_{\mathrm{sg}}(S/(\omega))$.
- `Papers.arxiv_2405_16514.essSurj_monGorensteinProjectiveToSingularity_iff_isIwanagaGorenstein`,
  `Papers.arxiv_2405_16514.essSurj_monGorensteinProjectiveToSingularity_iff` (and the quotient
  variant): essential surjectivity of $T$ characterizes Iwanaga–Gorensteinness of $S/(\omega)$ and
  $S$.
- `Papers.arxiv_2405_16514.monProjectiveToSingularity`,
  `Papers.arxiv_2405_16514.monProjectiveToSingularity_def`,
  `Papers.arxiv_2405_16514.monProjectiveToSingularity_obj_projectiveStableFunctor_obj`,
  `Papers.arxiv_2405_16514.monProjectiveToSingularity_additive`,
  `Papers.arxiv_2405_16514.monProjectiveToSingularity_full`,
  `Papers.arxiv_2405_16514.monProjectiveToSingularity_faithful`,
  `Papers.arxiv_2405_16514.monProjectiveToSingularityCommShift`,
  `Papers.arxiv_2405_16514.monProjectiveToSingularity_isTriangulated`,
  `Papers.arxiv_2405_16514.essSurj_monProjectiveToSingularity_iff_isRegularLocalRing`: the fully
  faithful triangle functor $T \circ \underline{i} : \underline{\mathrm{Mon}}(\omega, \mathcal{P})
  \to \mathsf{D}_{\mathrm{sg}}(S/(\omega))$ and its regularity characterization.
- `Papers.arxiv_2405_16514.extendScalarsRightToCokernelMod`,
  `Papers.arxiv_2405_16514.reducedMFToCokernelModIso`,
  `Papers.arxiv_2405_16514.monProjectiveToMatrixFactorizationCompCokernelIso`,
  `Papers.arxiv_2405_16514.stableMonProjectiveEquivDBCompToSingularityIso`: natural isomorphism
  making the comparison square between $\underline{\mathrm{Mon}}(\omega, \mathcal{P})$,
  $\mathsf{DB}(\omega)$, $\underline{\mathrm{Mon}}(\omega, \mathcal{G})$, and
  $\mathsf{D}_{\mathrm{sg}}(S/(\omega))$ commute.
- `Papers.arxiv_2405_16514.exists_nonzero_singularityFunctors_intLocTwo`: concrete intended-domain
  non-vacuity witness on $(\mathbb{Z}_{(2)}, 4)$.

## Source correspondence

`main.tex`:
- Theorem 1.2(1) (line 247) and Theorem 3.5 (`\label{gor}`, lines 459–464):
  `monGorensteinProjectiveToSingularity`, `monGorensteinProjectiveToSingularity_def`,
  `monGorensteinProjectiveToSingularity_obj_projectiveStableFunctor_obj`,
  `monGorensteinProjectiveToSingularity_additive`, `monGorensteinProjectiveToSingularity_full`,
  `monGorensteinProjectiveToSingularity_faithful`,
  `monGorensteinProjectiveToSingularityCommShift`,
  `monGorensteinProjectiveToSingularity_isTriangulated`,
  `essSurj_monGorensteinProjectiveToSingularity_iff_isIwanagaGorenstein_quotient`,
  `essSurj_monGorensteinProjectiveToSingularity_iff_isIwanagaGorenstein`,
  `essSurj_monGorensteinProjectiveToSingularity_iff`.
- Theorem 1.2(2) (line 247) and Theorem 3.6 (`\label{reg1}`, lines 466–469):
  `monProjectiveToSingularity`, `monProjectiveToSingularity_def`,
  `monProjectiveToSingularity_obj_projectiveStableFunctor_obj`,
  `monProjectiveToSingularity_additive`, `monProjectiveToSingularity_full`,
  `monProjectiveToSingularity_faithful`, `monProjectiveToSingularityCommShift`,
  `monProjectiveToSingularity_isTriangulated`,
  `essSurj_monProjectiveToSingularity_iff_isRegularLocalRing`.
- Section 1 comparison diagram (line 256):
  `monProjectiveToMatrixFactorizationCompCokernelIso`,
  `stableMonProjectiveEquivDBCompToSingularityIso`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TauCeti
open scoped ChangeOfRings

namespace Papers.arxiv_2405_16514

open scoped ArrowAbelian

universe w u

/-! ### 1. The Singularity Functor `T : Mon_underline(ω, G) ⥤ D_sg(S/(ω))` -/

section MonGorensteinSingularity

variable {S : Type u} [CommRing S] [IsNoetherianRing S] {ω : S}
variable [HasDerivedCategory.{w} (FGModuleCat.{u} (S ⧸ Ideal.span {ω}))]

/-- The singularity functor `T : Mon_underline(ω, G) ⥤ D_sg(S ⧸ Ideal.span {ω})`, sending each
object `(G --f--> P)` to `Coker(f)` viewed as a stalk complex in degree `0`. -/
noncomputable def monGorensteinProjectiveToSingularity (hω : ω ∈ nonZeroDivisors S) :
    (exactStructure S ω).ProjectiveStableCategory ⥤
      ModuleCat.SingularityCategory.{w} (S ⧸ Ideal.span {ω}) :=
  have : IsNoetherianRing (S ⧸ Ideal.span {ω}) :=
    isNoetherianRing_of_surjective S _ (Ideal.Quotient.mk (Ideal.span {ω}))
      Ideal.Quotient.mk_surjective
  stableCokernelToGorensteinProjective hω ⋙
    GorensteinProjectiveModuleCat.toSingularityCategory.{w} (S ⧸ Ideal.span {ω})

/-- Definitional unfolding of `monGorensteinProjectiveToSingularity`. -/
theorem monGorensteinProjectiveToSingularity_def (hω : ω ∈ nonZeroDivisors S) :
    have : IsNoetherianRing (S ⧸ Ideal.span {ω}) :=
      isNoetherianRing_of_surjective S _ (Ideal.Quotient.mk (Ideal.span {ω}))
        Ideal.Quotient.mk_surjective
    monGorensteinProjectiveToSingularity.{w} hω =
      stableCokernelToGorensteinProjective hω ⋙
        GorensteinProjectiveModuleCat.toSingularityCategory.{w} (S ⧸ Ideal.span {ω}) := rfl

/-- On an object represented by `X = (G --f--> P)` in `Mon(ω, G)`, the singularity functor
`monGorensteinProjectiveToSingularity hω` sends `X` to `cokernelMod X` placed as a stalk complex
in degree `0` of `ModuleCat.SingularityCategory (S ⧸ Ideal.span {ω})`. -/
@[simp]
theorem monGorensteinProjectiveToSingularity_obj_projectiveStableFunctor_obj
    (hω : ω ∈ nonZeroDivisors S) (X : MonGorensteinProjectiveCat S ω) :
    (monGorensteinProjectiveToSingularity.{w} hω).obj
        ((exactStructure S ω).projectiveStableFunctor.obj X) =
      (TauCeti.SingularityCategory.Q (FGModuleCat.{u} (S ⧸ Ideal.span {ω}))).obj
        ((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} (S ⧸ Ideal.span {ω})) 0).obj
          ⟨cokernelMod X, (ModuleCat.isFG_iff _).mpr (finite_cokernelMod X)⟩) := by
  have : IsNoetherianRing (S ⧸ Ideal.span {ω}) :=
    isNoetherianRing_of_surjective S _ (Ideal.Quotient.mk (Ideal.span {ω}))
      Ideal.Quotient.mk_surjective
  rw [monGorensteinProjectiveToSingularity_def, Functor.comp_obj,
    stableCokernelToGorensteinProjective_obj_projectiveStableFunctor_obj,
    GorensteinProjectiveModuleCat.toSingularityCategory_obj_projectiveStableFunctor_obj]
  rfl

/-- `monGorensteinProjectiveToSingularity hω` is an additive functor. -/
instance monGorensteinProjectiveToSingularity_additive (hω : ω ∈ nonZeroDivisors S) :
    (monGorensteinProjectiveToSingularity.{w} hω).Additive := by
  have : IsNoetherianRing (S ⧸ Ideal.span {ω}) :=
    isNoetherianRing_of_surjective S _ (Ideal.Quotient.mk (Ideal.span {ω}))
      Ideal.Quotient.mk_surjective
  rw [monGorensteinProjectiveToSingularity_def]
  infer_instance

/-- `monGorensteinProjectiveToSingularity hω` is full. -/
theorem monGorensteinProjectiveToSingularity_full (hω : ω ∈ nonZeroDivisors S) :
    (monGorensteinProjectiveToSingularity.{w} hω).Full := by
  have : IsNoetherianRing (S ⧸ Ideal.span {ω}) :=
    isNoetherianRing_of_surjective S _ (Ideal.Quotient.mk (Ideal.span {ω}))
      Ideal.Quotient.mk_surjective
  have := stableCokernelToGorensteinProjective_full hω
  rw [monGorensteinProjectiveToSingularity_def]
  infer_instance

/-- `monGorensteinProjectiveToSingularity hω` is faithful. -/
theorem monGorensteinProjectiveToSingularity_faithful (hω : ω ∈ nonZeroDivisors S) :
    (monGorensteinProjectiveToSingularity.{w} hω).Faithful := by
  have : IsNoetherianRing (S ⧸ Ideal.span {ω}) :=
    isNoetherianRing_of_surjective S _ (Ideal.Quotient.mk (Ideal.span {ω}))
      Ideal.Quotient.mk_surjective
  have := stableCokernelToGorensteinProjective_faithful hω
  rw [monGorensteinProjectiveToSingularity_def]
  infer_instance

/-- Shift compatibility of `monGorensteinProjectiveToSingularity hω` with Happel's `ℤ`-shift on
`Mon_underline(ω, G)` and the triangulated shift on `ModuleCat.SingularityCategory (S/(ω))`. -/
@[instance_reducible]
noncomputable def monGorensteinProjectiveToSingularityCommShift (hω : ω ∈ nonZeroDivisors S) :
    let := (exactStructure_isFrobenius hω).stableHasShift
    (monGorensteinProjectiveToSingularity.{w} hω).CommShift ℤ :=
  have : IsNoetherianRing (S ⧸ Ideal.span {ω}) :=
    isNoetherianRing_of_surjective S _ (Ideal.Quotient.mk (Ideal.span {ω}))
      Ideal.Quotient.mk_surjective
  let := (exactStructure_isFrobenius hω).stableHasShift
  let := (GorensteinProjectiveModuleCat.exactStructure_isFrobenius.{u, u}
    (A := S ⧸ Ideal.span {ω})).stableHasShift
  let := stableCokernelToGorensteinProjectiveCommShift hω
  let := GorensteinProjectiveModuleCat.toSingularityCategoryCommShift.{w} (S ⧸ Ideal.span {ω})
  Functor.CommShift.comp (stableCokernelToGorensteinProjective hω)
    (GorensteinProjectiveModuleCat.toSingularityCategory.{w} (S ⧸ Ideal.span {ω}))

/-- `monGorensteinProjectiveToSingularity hω` is a triangle functor. -/
theorem monGorensteinProjectiveToSingularity_isTriangulated (hω : ω ∈ nonZeroDivisors S) :
    let := (exactStructure_isFrobenius hω).stableHasShift
    let : ∀ n : ℤ, (shiftFunctor (exactStructure S ω).ProjectiveStableCategory n).Additive :=
      (exactStructure_isFrobenius hω).stableShiftFunctor_additive
    let := (exactStructure_isFrobenius hω).stablePretriangulated
    let := monGorensteinProjectiveToSingularityCommShift.{w} hω
    (monGorensteinProjectiveToSingularity.{w} hω).IsTriangulated := by
  have : IsNoetherianRing (S ⧸ Ideal.span {ω}) :=
    isNoetherianRing_of_surjective S _ (Ideal.Quotient.mk (Ideal.span {ω}))
      Ideal.Quotient.mk_surjective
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
  let := GorensteinProjectiveModuleCat.toSingularityCategoryCommShift.{w} (S ⧸ Ideal.span {ω})
  have := stableCokernelToGorensteinProjective_isTriangulated hω
  have := GorensteinProjectiveModuleCat.toSingularityCategory_isTriangulated.{w}
    (S ⧸ Ideal.span {ω})
  exact inferInstanceAs
    ((stableCokernelToGorensteinProjective hω ⋙
      GorensteinProjectiveModuleCat.toSingularityCategory.{w} (S ⧸ Ideal.span {ω})).IsTriangulated)

section LocalGorensteinCriterion

variable [IsLocalRing S]

/-- Over a commutative Noetherian local ring `S` with nonzerodivisor `ω ∈ maximalIdeal S`,
`monGorensteinProjectiveToSingularity hω` is essentially surjective if and only if the quotient
ring `S ⧸ Ideal.span {ω}` is Iwanaga–Gorenstein. -/
theorem essSurj_monGorensteinProjectiveToSingularity_iff_isIwanagaGorenstein_quotient
    (hω : ω ∈ nonZeroDivisors S) (hωm : ω ∈ IsLocalRing.maximalIdeal S) :
    (monGorensteinProjectiveToSingularity.{w} hω).EssSurj ↔
      IsIwanagaGorenstein (S ⧸ Ideal.span {ω}) := by
  have : IsNoetherianRing (S ⧸ Ideal.span {ω}) :=
    isNoetherianRing_of_surjective S _ (Ideal.Quotient.mk (Ideal.span {ω}))
      Ideal.Quotient.mk_surjective
  have hω_not_unit : ¬ IsUnit ω := (IsLocalRing.mem_maximalIdeal ω).mp hωm
  have : IsLocalRing (S ⧸ Ideal.span {ω}) :=
    MatrixFactorization.isLocalRing_quotient_span_singleton_of_not_isUnit hω_not_unit
  have hIff :=
    IsLocalRing.isIwanagaGorenstein_iff_essSurj_gorensteinProjectiveModuleCat_toSingularityCategory
      (R := S ⧸ Ideal.span {ω})
  rw [hIff]
  constructor
  · intro hEss
    refine ⟨fun Y ↦ ?_⟩
    obtain ⟨X, ⟨e⟩⟩ := hEss.mem_essImage Y
    exact ⟨(stableCokernelToGorensteinProjective hω).obj X, ⟨e⟩⟩
  · intro hEss
    have := stableCokernelToGorensteinProjective_essSurj hω
    rw [monGorensteinProjectiveToSingularity_def]
    infer_instance

/-- Over a commutative Noetherian local ring `S` with nonzerodivisor `ω ∈ maximalIdeal S`,
`monGorensteinProjectiveToSingularity hω` is essentially surjective if and only if `S` is
Iwanaga–Gorenstein. -/
theorem essSurj_monGorensteinProjectiveToSingularity_iff_isIwanagaGorenstein
    (hω : ω ∈ nonZeroDivisors S) (hωm : ω ∈ IsLocalRing.maximalIdeal S) :
    (monGorensteinProjectiveToSingularity.{w} hω).EssSurj ↔ IsIwanagaGorenstein S := by
  rw [essSurj_monGorensteinProjectiveToSingularity_iff_isIwanagaGorenstein_quotient.{w} hω hωm]
  exact (TauCeti.isIwanagaGorenstein_iff_quotient_span_singleton hωm
    (Module.Flat.isSMulRegular_of_nonZeroDivisors hω)).symm

/-- Over a commutative Noetherian local ring `S` with nonzerodivisor `ω ∈ maximalIdeal S`,
`monGorensteinProjectiveToSingularity hω` is essentially surjective if and only if both
`S ⧸ Ideal.span {ω}` and `S` are Iwanaga–Gorenstein. -/
theorem essSurj_monGorensteinProjectiveToSingularity_iff
    (hω : ω ∈ nonZeroDivisors S) (hωm : ω ∈ IsLocalRing.maximalIdeal S) :
    (monGorensteinProjectiveToSingularity.{w} hω).EssSurj ↔
      IsIwanagaGorenstein (S ⧸ Ideal.span {ω}) ∧ IsIwanagaGorenstein S := by
  constructor
  · intro h
    exact ⟨(essSurj_monGorensteinProjectiveToSingularity_iff_isIwanagaGorenstein_quotient.{w}
      hω hωm).mp h,
      (essSurj_monGorensteinProjectiveToSingularity_iff_isIwanagaGorenstein.{w} hω hωm).mp h⟩
  · intro h
    exact (essSurj_monGorensteinProjectiveToSingularity_iff_isIwanagaGorenstein_quotient.{w}
      hω hωm).mpr h.1

end LocalGorensteinCriterion

end MonGorensteinSingularity

/-! ### 2. The Restricted Singularity Functor `T ∘ i_underline` -/

section MonProjectiveSingularity

variable {S : Type u} [CommRing S] [IsNoetherianRing S] {ω : S}
variable [HasDerivedCategory.{w} (FGModuleCat.{u} (S ⧸ Ideal.span {ω}))]

omit [HasDerivedCategory.{w} (FGModuleCat.{u} (S ⧸ Ideal.span {ω}))] in
/-- Helper: object action of `stableMonProjectiveInclusion hω` on the stable image of
`X : MonProjectiveCat S ω`. -/
private theorem stableMonProjectiveInclusion_obj_projectiveStableFunctor_obj
    (hω : ω ∈ nonZeroDivisors S) (X : MonProjectiveCat S ω) :
    (stableMonProjectiveInclusion hω).obj
        ((projectiveExactStructure S ω).projectiveStableFunctor.obj X) =
      (exactStructure S ω).projectiveStableFunctor.obj
        ((monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).obj X) :=
  StableConflationExact.stableFunctor_obj_projectiveStableFunctor_obj
    (stableConflationExact_monProjectiveToMonGorensteinProjective hω)
    (projectiveExactStructure_isFrobenius hω) X

/-- The restricted singularity functor
`T ∘ i_underline : Mon_underline(ω, P) ⥤ D_sg(S ⧸ Ideal.span {ω})`. -/
noncomputable def monProjectiveToSingularity (hω : ω ∈ nonZeroDivisors S) :
    (projectiveExactStructure S ω).ProjectiveStableCategory ⥤
      ModuleCat.SingularityCategory.{w} (S ⧸ Ideal.span {ω}) :=
  stableMonProjectiveInclusion hω ⋙ monGorensteinProjectiveToSingularity.{w} hω

/-- Definitional unfolding of `monProjectiveToSingularity`. -/
theorem monProjectiveToSingularity_def (hω : ω ∈ nonZeroDivisors S) :
    monProjectiveToSingularity.{w} hω =
      stableMonProjectiveInclusion hω ⋙ monGorensteinProjectiveToSingularity.{w} hω := rfl

/-- On an object represented by `X` in `Mon(ω, P)`, `monProjectiveToSingularity hω` sends `X` to
`cokernelMod (i.obj X)` placed in degree `0` of `ModuleCat.SingularityCategory (S/(ω))`. -/
@[simp]
theorem monProjectiveToSingularity_obj_projectiveStableFunctor_obj
    (hω : ω ∈ nonZeroDivisors S) (X : MonProjectiveCat S ω) :
    (monProjectiveToSingularity.{w} hω).obj
        ((projectiveExactStructure S ω).projectiveStableFunctor.obj X) =
      (TauCeti.SingularityCategory.Q (FGModuleCat.{u} (S ⧸ Ideal.span {ω}))).obj
        ((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} (S ⧸ Ideal.span {ω})) 0).obj
          ⟨cokernelMod ((monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).obj X),
            (ModuleCat.isFG_iff _).mpr (finite_cokernelMod _)⟩) := by
  rw [monProjectiveToSingularity_def, Functor.comp_obj,
    stableMonProjectiveInclusion_obj_projectiveStableFunctor_obj,
    monGorensteinProjectiveToSingularity_obj_projectiveStableFunctor_obj]

/-- `monProjectiveToSingularity hω` is an additive functor. -/
instance monProjectiveToSingularity_additive (hω : ω ∈ nonZeroDivisors S) :
    (monProjectiveToSingularity.{w} hω).Additive := by
  have : (stableMonProjectiveInclusion hω).Additive := by
    let := (projectiveExactStructure_isFrobenius hω).stableHasShift
    let := (exactStructure_isFrobenius hω).stableHasShift
    let : ∀ n : ℤ,
        (shiftFunctor (projectiveExactStructure S ω).ProjectiveStableCategory n).Additive :=
      (projectiveExactStructure_isFrobenius hω).stableShiftFunctor_additive
    let : ∀ n : ℤ, (shiftFunctor (exactStructure S ω).ProjectiveStableCategory n).Additive :=
      (exactStructure_isFrobenius hω).stableShiftFunctor_additive
    let := (projectiveExactStructure_isFrobenius hω).stablePretriangulated
    let := (exactStructure_isFrobenius hω).stablePretriangulated
    let := stableMonProjectiveInclusionCommShift hω
    have := stableMonProjectiveInclusion_isTriangulated hω
    infer_instance
  rw [monProjectiveToSingularity_def]
  infer_instance

/-- `monProjectiveToSingularity hω` is full. -/
theorem monProjectiveToSingularity_full (hω : ω ∈ nonZeroDivisors S) :
    (monProjectiveToSingularity.{w} hω).Full := by
  have := stableMonProjectiveInclusion_full hω
  have := monGorensteinProjectiveToSingularity_full.{w} hω
  rw [monProjectiveToSingularity_def]
  infer_instance

/-- `monProjectiveToSingularity hω` is faithful. -/
theorem monProjectiveToSingularity_faithful (hω : ω ∈ nonZeroDivisors S) :
    (monProjectiveToSingularity.{w} hω).Faithful := by
  have := stableMonProjectiveInclusion_faithful hω
  have := monGorensteinProjectiveToSingularity_faithful.{w} hω
  rw [monProjectiveToSingularity_def]
  infer_instance

/-- Shift compatibility of `monProjectiveToSingularity hω` with Happel's `ℤ`-shift on
`Mon_underline(ω, P)` and the triangulated shift on `ModuleCat.SingularityCategory (S/(ω))`. -/
@[instance_reducible]
noncomputable def monProjectiveToSingularityCommShift (hω : ω ∈ nonZeroDivisors S) :
    let := (projectiveExactStructure_isFrobenius hω).stableHasShift
    (monProjectiveToSingularity.{w} hω).CommShift ℤ :=
  let := (projectiveExactStructure_isFrobenius hω).stableHasShift
  let := (exactStructure_isFrobenius hω).stableHasShift
  let := stableMonProjectiveInclusionCommShift hω
  let := monGorensteinProjectiveToSingularityCommShift.{w} hω
  Functor.CommShift.comp (stableMonProjectiveInclusion hω)
    (monGorensteinProjectiveToSingularity.{w} hω)

/-- `monProjectiveToSingularity hω` is a triangle functor. -/
theorem monProjectiveToSingularity_isTriangulated (hω : ω ∈ nonZeroDivisors S) :
    let := (projectiveExactStructure_isFrobenius hω).stableHasShift
    let : ∀ n : ℤ,
        (shiftFunctor (projectiveExactStructure S ω).ProjectiveStableCategory n).Additive :=
      (projectiveExactStructure_isFrobenius hω).stableShiftFunctor_additive
    let := (projectiveExactStructure_isFrobenius hω).stablePretriangulated
    let := monProjectiveToSingularityCommShift.{w} hω
    (monProjectiveToSingularity.{w} hω).IsTriangulated := by
  let := (projectiveExactStructure_isFrobenius hω).stableHasShift
  let := (exactStructure_isFrobenius hω).stableHasShift
  let : ∀ n : ℤ,
      (shiftFunctor (projectiveExactStructure S ω).ProjectiveStableCategory n).Additive :=
    (projectiveExactStructure_isFrobenius hω).stableShiftFunctor_additive
  let : ∀ n : ℤ, (shiftFunctor (exactStructure S ω).ProjectiveStableCategory n).Additive :=
    (exactStructure_isFrobenius hω).stableShiftFunctor_additive
  let := (projectiveExactStructure_isFrobenius hω).stablePretriangulated
  let := (exactStructure_isFrobenius hω).stablePretriangulated
  let := stableMonProjectiveInclusionCommShift hω
  let := monGorensteinProjectiveToSingularityCommShift.{w} hω
  have := stableMonProjectiveInclusion_isTriangulated hω
  have := monGorensteinProjectiveToSingularity_isTriangulated.{w} hω
  exact inferInstanceAs
    ((stableMonProjectiveInclusion hω ⋙
      monGorensteinProjectiveToSingularity.{w} hω).IsTriangulated)

section LocalRegularityCriterion

variable [IsLocalRing S]

/-- Over a commutative Noetherian local ring `S` with nonzerodivisor `ω ∈ maximalIdeal S`,
`monProjectiveToSingularity hω` is essentially surjective if and only if `S` is a regular local
ring. -/
theorem essSurj_monProjectiveToSingularity_iff_isRegularLocalRing
    (hω : ω ∈ nonZeroDivisors S) (hωm : ω ∈ IsLocalRing.maximalIdeal S) :
    (monProjectiveToSingularity.{w} hω).EssSurj ↔ IsRegularLocalRing S := by
  have hω_not_unit : ¬ IsUnit ω := (IsLocalRing.mem_maximalIdeal ω).mp hωm
  have : IsLocalRing (S ⧸ Ideal.span {ω}) :=
    MatrixFactorization.isLocalRing_quotient_span_singleton_of_not_isUnit hω_not_unit
  constructor
  · intro hEss
    let R := S ⧸ Ideal.span {ω}
    let kR : FGModuleCat.{u} R := FGModuleCat.of R (R ⧸ IsLocalRing.maximalIdeal R)
    let QkR := (TauCeti.SingularityCategory.Q (FGModuleCat.{u} R)).obj
      ((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} R) 0).obj kR)
    obtain ⟨Y, ⟨e⟩⟩ := hEss.mem_essImage QkR
    let X : MonProjectiveCat S ω := Y.as
    have hYX : (projectiveExactStructure S ω).projectiveStableFunctor.obj X = Y := rfl
    let X' : MonGorensteinProjectiveCat S ω :=
      (monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).obj X
    let M : FGModuleCat.{u} R :=
      ⟨cokernelMod X', (ModuleCat.isFG_iff _).mpr (finite_cokernelMod X')⟩
    have hM_iso :
        (TauCeti.SingularityCategory.Q (FGModuleCat.{u} R)).obj
            ((DerivedCategory.Bounded.singleFunctor (FGModuleCat.{u} R) 0).obj M) ≅ QkR :=
      (eqToIso (monProjectiveToSingularity_obj_projectiveStableFunctor_obj.{w} hω X)).symm ≪≫
        (monProjectiveToSingularity.{w} hω).mapIso (eqToIso hYX) ≪≫ e
    have hpdM : HasProjectiveDimensionLE
        ((ModuleCat.restrictScalars (Ideal.Quotient.mk (Ideal.span {ω}))).obj M.obj) 1 := by
      have hSE := cokernelMod_shortExact_S X'
      have hP₁ : Projective (ModuleCat.of S X'.obj.left) :=
        @ModuleCat.projective_of_categoryTheory_projective S _ X'.obj.left.obj X.property.2.1
      have hP₂ : Projective (ModuleCat.of S X'.obj.right) :=
        @ModuleCat.projective_of_categoryTheory_projective S _ X'.obj.right.obj X.property.2.2.1
      have hpdC : HasProjectiveDimensionLE (ModuleCat.of S (CokernelCarrier X')) 1 :=
        hSE.hasProjectiveDimensionLT_X₃ 1
          (hasProjectiveDimensionLT_of_ge _ 1 1 le_rfl)
          (hasProjectiveDimensionLT_of_ge _ 1 2 (by omega))
      exact hasProjectiveDimensionLT_of_iso
        (ModuleCat.restrictScalarsAlgebraMapIso (R := S) (S := R) (CokernelCarrier X')).symm 2
    exact TauCeti.IsLocalRing.isRegularLocalRing_of_exists_pdLE_iso_residue_in_singularityCategory
      hω hωm ⟨M, 1, hpdM, ⟨hM_iso⟩⟩
  · intro hReg
    have hGor : IsIwanagaGorenstein S :=
      MatrixFactorization.isIwanagaGorenstein_self_of_isRegularLocalRing (S := S)
    have hEssG : (monGorensteinProjectiveToSingularity.{w} hω).EssSurj :=
      (essSurj_monGorensteinProjectiveToSingularity_iff_isIwanagaGorenstein.{w} hω hωm).mpr hGor
    have hEssI : (stableMonProjectiveInclusion hω).EssSurj := by
      refine ⟨fun Z ↦ ?_⟩
      let Y : MonGorensteinProjectiveCat S ω := Z.as
      have hProjY : Projective Y.obj.left.obj :=
        Y.property.2.1.projective_of_isRegularLocalRing
      have hModProjY : Module.Projective S Y.obj.left :=
        ModuleCat.projective_of_module_projective Y.obj.left.obj
      let X : MonProjectiveCat S ω :=
        ⟨Y.obj, Y.property.1, hModProjY, Y.property.2.2.1, Y.property.2.2.2⟩
      refine ⟨(projectiveExactStructure S ω).projectiveStableFunctor.obj X, ⟨?_⟩⟩
      exact eqToIso (stableMonProjectiveInclusion_obj_projectiveStableFunctor_obj hω X)
    rw [monProjectiveToSingularity_def]
    infer_instance

end LocalRegularityCriterion

end MonProjectiveSingularity

/-! ### 3. Comparison with Orlov's Singularity Functor on `DB(ω)` -/

section OrlovDiagramComparison

variable {S : Type u} [CommRing S] [IsNoetherianRing S] {ω : S}

/-- Helper: explicit `(S/(ω))`-linear map `(S/(ω)) ⊗_S P₀ ⟶ cokernelMod (i.obj X)` sending
`1 ⊗ p` to `cokernelModπ (i.obj X) p`. -/
noncomputable def extendScalarsRightToCokernelMod (X : MonProjectiveCat S ω) :
    (ModuleCat.extendScalars (Ideal.Quotient.mk (Ideal.span {ω}))).obj X.obj.right.obj ⟶
      cokernelMod ((monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).obj X) :=
  let q : S →+* (S ⧸ Ideal.span {ω}) := Ideal.Quotient.mk (Ideal.span {ω})
  let X' := (monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).obj X
  let πX : X.obj.right.obj ⟶ (ModuleCat.restrictScalars q).obj (cokernelMod X') :=
    ModuleCat.ofHom (X := X.obj.right.obj)
      (Y := (ModuleCat.restrictScalars q).obj (cokernelMod X'))
      { toFun := fun p ↦ cokernelModπ X' p
        map_add' := fun a b ↦ (cokernelModπ X').map_add a b
        map_smul' := fun s a ↦ (cokernelModπ X').map_smul s a }
  ((ModuleCat.extendRestrictScalarsAdj q).homEquiv X.obj.right.obj (cokernelMod X')).symm πX

omit [IsNoetherianRing S] in
/-- On a pure tensor `1 ⊗ p`, `extendScalarsRightToCokernelMod X` evaluates to
`cokernelModπ (i.obj X) p`. -/
@[simp, grind =]
theorem extendScalarsRightToCokernelMod_tmul (X : MonProjectiveCat S ω)
    (p : X.obj.right.obj) :
    extendScalarsRightToCokernelMod X
        ((1 : S ⧸ Ideal.span {ω}) ⊗ₜ[S, Ideal.Quotient.mk (Ideal.span {ω})] p) =
      cokernelModπ ((monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).obj X) p := by
  let q : S →+* (S ⧸ Ideal.span {ω}) := Ideal.Quotient.mk (Ideal.span {ω})
  have h := ModuleCat.extendRestrictScalarsAdj_homEquiv_apply (f := q)
    (M := X.obj.right.obj) (extendScalarsRightToCokernelMod X) p
  have h2 : ((ModuleCat.extendRestrictScalarsAdj q).homEquiv X.obj.right.obj _)
      (extendScalarsRightToCokernelMod X) = _ :=
    Equiv.apply_symm_apply _ _
  rw [h2] at h
  exact h.symm

/-- Componentwise `(S/(ω))`-module isomorphism between the reduced matrix-factorization cokernel of
`monProjectiveToMatrixFactorization.obj X` and `cokernelMod (i.obj X)`. -/
noncomputable def reducedMFToCokernelModIso (X : MonProjectiveCat S ω) :
    (MatrixFactorization.cokernelFunctor.obj
        ((MatrixFactorization.baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {ω}))).obj
          (monProjectiveToMatrixFactorization.obj X))).obj ≅
      cokernelMod ((monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).obj X) := by
  let R := S ⧸ Ideal.span {ω}
  let q : S →+* R := Ideal.Quotient.mk (Ideal.span {ω})
  let Y := monProjectiveToMatrixFactorization.obj X
  let Y' := (MatrixFactorization.baseChangeFunctor q).obj Y
  let X' := (monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).obj X
  let toCok : Y'.obj.X₁.obj ⟶ cokernelMod X' := extendScalarsRightToCokernelMod X
  have hd₀_toCok : Y'.obj.d₀.hom ≫ toCok = 0 := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro g
    let g' : X.obj.left.obj := g
    have h1 : (ModuleCat.extendScalars q).map X.obj.hom.hom ((1 : R) ⊗ₜ[S, q] g') =
        (1 : R) ⊗ₜ[S, q] (X.obj.hom.hom g') :=
      ModuleCat.ExtendScalars.map_tmul q X.obj.hom.hom 1 g'
    have h2 : toCok ((1 : R) ⊗ₜ[S, q] (X.obj.hom.hom g')) =
        cokernelModπ X' (X.obj.hom.hom g') :=
      extendScalarsRightToCokernelMod_tmul X (X.obj.hom.hom g')
    have h3 : cokernelModπ X' (X.obj.hom.hom g') = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨g', rfl⟩
    exact (congrArg toCok h1).trans (h2.trans h3)
  let φ : (MatrixFactorization.cokernelFunctor.obj Y').obj ⟶ cokernelMod X' :=
    (MatrixFactorization.isColimitCokernelπ Y').desc (CokernelCofork.ofπ toCok hd₀_toCok)
  have hφ_π : MatrixFactorization.cokernelπ Y' ≫ φ = toCok :=
    Cofork.IsColimit.π_desc (MatrixFactorization.isColimitCokernelπ Y')
  let u₁ : X.obj.right.obj ⟶ (ModuleCat.restrictScalars q).obj Y'.obj.X₁.obj :=
    (ModuleCat.extendRestrictScalarsAdj q).unit.app X.obj.right.obj
  let ψS : CokernelCarrier X' →ₗ[S]
      (ModuleCat.restrictScalars q).obj (MatrixFactorization.cokernelFunctor.obj Y').obj :=
    Submodule.liftQ (LinearMap.range X.obj.hom.hom.hom)
      (((ModuleCat.restrictScalars q).map (MatrixFactorization.cokernelπ Y')).hom.comp u₁.hom)
      (by
        rintro _ ⟨g, rfl⟩
        simp only [LinearMap.mem_ker, LinearMap.comp_apply]
        change (MatrixFactorization.cokernelπ Y') (u₁ (X.obj.hom.hom.hom g)) = 0
        have hu : u₁ (X.obj.hom.hom.hom g) = (1 : R) ⊗ₜ[S, q] (X.obj.hom.hom.hom g) :=
          ModuleCat.extendRestrictScalarsAdj_unit_app_apply q X.obj.right.obj _
        rw [hu, ← ModuleCat.ExtendScalars.map_tmul q X.obj.hom.hom 1 g]
        exact congrArg (fun k ↦ k.hom ((1 : R) ⊗ₜ[S, q] g))
          (MatrixFactorization.d₀_cokernelπ Y'))
  let ψ : cokernelMod X' ⟶ (MatrixFactorization.cokernelFunctor.obj Y').obj :=
    ModuleCat.ofHom (X := cokernelMod X')
      (Y := (MatrixFactorization.cokernelFunctor.obj Y').obj)
      { toFun := fun x ↦ ψS x
        map_add' := fun a b ↦ ψS.map_add a b
        map_smul' := fun r a ↦ by
          obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
          exact ψS.map_smul s a }
  have hψ_apply (p : X.obj.right.obj) :
      ψ (cokernelModπ X' p) = MatrixFactorization.cokernelπ Y' ((1 : R) ⊗ₜ[S, q] p) := by
    change (MatrixFactorization.cokernelπ Y') (u₁ p) = _
    exact congrArg (MatrixFactorization.cokernelπ Y')
      (ModuleCat.extendRestrictScalarsAdj_unit_app_apply q X.obj.right.obj p)
  refine
    { hom := φ
      inv := ψ
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (cancel_epi (MatrixFactorization.cokernelπ Y')).mp
    rw [Category.comp_id, ← Category.assoc, hφ_π]
    apply ModuleCat.ExtendScalars.hom_ext
    intro p
    let p' : X.obj.right.obj := p
    exact (congrArg ψ (extendScalarsRightToCokernelMod_tmul X p')).trans (hψ_apply p')
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    obtain ⟨p, rfl⟩ := cokernelModπ_surjective X' x
    have h1 : ψ (cokernelModπ X' p) = MatrixFactorization.cokernelπ Y' ((1 : R) ⊗ₜ[S, q] p) :=
      hψ_apply p
    have h2 : φ (MatrixFactorization.cokernelπ Y' ((1 : R) ⊗ₜ[S, q] p)) =
        toCok ((1 : R) ⊗ₜ[S, q] p) :=
      congrArg (fun k ↦ k.hom ((1 : R) ⊗ₜ[S, q] p)) hφ_π
    exact (congrArg φ h1).trans (h2.trans (extendScalarsRightToCokernelMod_tmul X p))

omit [IsNoetherianRing S] in
/-- The forward direction of `reducedMFToCokernelModIso X` intertwines `cokernelπ` with
`extendScalarsRightToCokernelMod X`. -/
@[reassoc (attr := simp)]
theorem cokernelπ_comp_reducedMFToCokernelModIso_hom (X : MonProjectiveCat S ω) :
    MatrixFactorization.cokernelπ
        ((MatrixFactorization.baseChangeFunctor (Ideal.Quotient.mk (Ideal.span {ω}))).obj
          (monProjectiveToMatrixFactorization.obj X)) ≫
      (reducedMFToCokernelModIso X).hom =
      extendScalarsRightToCokernelMod X :=
  Cofork.IsColimit.π_desc (MatrixFactorization.isColimitCokernelπ _)

/-- For every `X = (P₁ --f--> P₀)` in `Mon(ω, P)`, the reduced matrix-factorization cokernel
`coker(f ⊗_S (S/(ω)))` is naturally isomorphic as an `(S/(ω))`-module to `cokernelMod (i.obj X)`. -/
noncomputable def monProjectiveToMatrixFactorizationCompCokernelIso (hω : ω ∈ nonZeroDivisors S) :
    monProjectiveToMatrixFactorization ⋙
        MatrixFactorization.quotientGorensteinProjectiveCokernel hω ≅
      monProjectiveToMonGorensteinProjective (S := S) (ω := ω) ⋙
        cokernelToGorensteinProjective hω := by
  let R := S ⧸ Ideal.span {ω}
  let q : S →+* R := Ideal.Quotient.mk (Ideal.span {ω})
  have hobj_eq (X : MonProjectiveCat S ω) :
      ((monProjectiveToMatrixFactorization ⋙
          MatrixFactorization.quotientGorensteinProjectiveCokernel hω).obj X).obj =
        (MatrixFactorization.cokernelFunctor.obj
          ((MatrixFactorization.baseChangeFunctor q).obj
            (monProjectiveToMatrixFactorization.obj X))).obj :=
    MatrixFactorization.quotientGorensteinProjectiveCokernel_obj_obj hω
      (monProjectiveToMatrixFactorization.obj X)
  let compIso (X : MonProjectiveCat S ω) :
      (monProjectiveToMatrixFactorization ⋙
          MatrixFactorization.quotientGorensteinProjectiveCokernel hω).obj X ≅
        (monProjectiveToMonGorensteinProjective (S := S) (ω := ω) ⋙
          cokernelToGorensteinProjective hω).obj X :=
    ObjectProperty.isoMk (IsGorensteinProjective R)
      (eqToIso (hobj_eq X) ≪≫ reducedMFToCokernelModIso X)
  refine NatIso.ofComponents compIso (fun {X Y} f ↦ ?_)
  apply ObjectProperty.hom_ext
  let Xm := monProjectiveToMatrixFactorization.obj X
  let Ym := monProjectiveToMatrixFactorization.obj Y
  let X' := (MatrixFactorization.baseChangeFunctor q).obj Xm
  let Y' := (MatrixFactorization.baseChangeFunctor q).obj Ym
  have hmap : ((MatrixFactorization.quotientGorensteinProjectiveCokernel hω).map
        (monProjectiveToMatrixFactorization.map f)).hom =
      eqToHom (hobj_eq X) ≫
        (MatrixFactorization.cokernelFunctor.map
          ((MatrixFactorization.baseChangeFunctor q).map
            (monProjectiveToMatrixFactorization.map f))).hom ≫
        eqToHom (hobj_eq Y).symm := by
    have hcomp := MatrixFactorization.quotientGorensteinProjectiveCokernel_comp_ι hω
    exact Functor.congr_hom hcomp (monProjectiveToMatrixFactorization.map f)
  change ((MatrixFactorization.quotientGorensteinProjectiveCokernel hω).map
        (monProjectiveToMatrixFactorization.map f)).hom ≫
      (eqToHom (hobj_eq Y) ≫ (reducedMFToCokernelModIso Y).hom) =
    (eqToHom (hobj_eq X) ≫ (reducedMFToCokernelModIso X).hom) ≫
      cokernelModMap ((monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).map f)
  rw [hmap, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Category.assoc]
  congr 1
  apply (cancel_epi (MatrixFactorization.cokernelπ X')).mp
  rw [MatrixFactorization.cokernelπ_naturality_assoc,
    cokernelπ_comp_reducedMFToCokernelModIso_hom Y,
    ← Category.assoc, cokernelπ_comp_reducedMFToCokernelModIso_hom X]
  apply ModuleCat.ExtendScalars.hom_ext
  intro p
  let p' : X.obj.right.obj := p
  have hL1 : (ModuleCat.extendScalars q).map f.hom.right.hom ((1 : R) ⊗ₜ[S, q] p') =
      (1 : R) ⊗ₜ[S, q] (f.hom.right.hom p') :=
    ModuleCat.ExtendScalars.map_tmul q f.hom.right.hom 1 p'
  have hL : extendScalarsRightToCokernelMod Y
      ((ModuleCat.extendScalars q).map f.hom.right.hom ((1 : R) ⊗ₜ[S, q] p')) =
      cokernelModπ ((monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).obj Y)
        (f.hom.right.hom.hom p') :=
    (congrArg (extendScalarsRightToCokernelMod Y) hL1).trans
      (extendScalarsRightToCokernelMod_tmul Y (f.hom.right.hom.hom p'))
  have hR : cokernelModMap ((monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).map f)
      (extendScalarsRightToCokernelMod X ((1 : R) ⊗ₜ[S, q] p')) =
      cokernelModπ ((monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).obj Y)
        (f.hom.right.hom.hom p') :=
    (congrArg (cokernelModMap ((monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).map f))
      (extendScalarsRightToCokernelMod_tmul X p')).trans
      (cokernelModMap_apply_mk
        ((monProjectiveToMonGorensteinProjective (S := S) (ω := ω)).map f) p')
  exact hL.trans hR.symm

/-- **Commutative comparison square**: the equivalence
`stableMonProjectiveEquivDB hω : Mon_underline(ω, P) ≌ DB(ω)` composed with Orlov's singularity
functor `MatrixFactorization.HomotopyCategory.toSingularityCategory hω` is naturally isomorphic to
`monProjectiveToSingularity hω = T ∘ i_underline`. -/
noncomputable def stableMonProjectiveEquivDBCompToSingularityIso
    [HasDerivedCategory.{w} (FGModuleCat.{u} (S ⧸ Ideal.span {ω}))]
    (hω : ω ∈ nonZeroDivisors S) :
    have : IsNoetherianRing (S ⧸ Ideal.span {ω}) :=
      isNoetherianRing_of_surjective S _ (Ideal.Quotient.mk (Ideal.span {ω}))
        Ideal.Quotient.mk_surjective
    (stableMonProjectiveEquivDB hω).functor ⋙
        MatrixFactorization.HomotopyCategory.toSingularityCategory.{w} hω ≅
      monProjectiveToSingularity.{w} hω := by
  have : IsNoetherianRing (S ⧸ Ideal.span {ω}) :=
    isNoetherianRing_of_surjective S _ (Ideal.Quotient.mk (Ideal.span {ω}))
      Ideal.Quotient.mk_surjective
  let hF₁ := stableConflationExact_monProjectiveToMatrixFactorization hω
  let hF₂ := MatrixFactorization.stableConflationExact_quotientGorensteinProjectiveCokernel hω
  let hG₁ := stableConflationExact_monProjectiveToMonGorensteinProjective hω
  let hG₂ := stableConflationExact_cokernelToGorensteinProjective hω
  let hP := projectiveExactStructure_isFrobenius hω
  let hMF := MatrixFactorization.splitExact_isFrobenius S ω
  let hG := exactStructure_isFrobenius hω
  have h1 : (stableMonProjectiveEquivDB hω).functor ⋙
      MatrixFactorization.HomotopyCategory.quotientGorensteinProjectiveStableCokernel hω =
      (hF₁.comp hF₂).stableFunctor hP := by
    change ((stableMonProjectiveEquivPair hω).functor ⋙
        (MatrixFactorization.stableHomotopyEquivalence S ω).functor) ⋙
      MatrixFactorization.HomotopyCategory.quotientGorensteinProjectiveStableCokernel hω = _
    open MatrixFactorization.HomotopyCategory in
    have hst := stableToHomotopy_comp_quotientGorensteinProjectiveStableCokernel hω
    rw [Functor.assoc, MatrixFactorization.stableHomotopyEquivalence_functor, hst,
      StableConflationExact.stableFunctor_comp hF₁ hF₂ hP hMF]
    congr 1
    exact StableConflationExact.stableEquivalence_functor _ _ _ _ _
  have h2 : stableMonProjectiveInclusion hω ⋙ stableCokernelToGorensteinProjective hω =
      (hG₁.comp hG₂).stableFunctor hP :=
    (StableConflationExact.stableFunctor_comp hG₁ hG₂ hP hG).symm
  let eStable : (stableMonProjectiveEquivDB hω).functor ⋙
        MatrixFactorization.HomotopyCategory.quotientGorensteinProjectiveStableCokernel hω ≅
      stableMonProjectiveInclusion hω ⋙ stableCokernelToGorensteinProjective hω :=
    eqToIso h1 ≪≫
      StableConflationExact.stableNatIso (hF₁.comp hF₂) (hG₁.comp hG₂) hP
        (monProjectiveToMatrixFactorizationCompCokernelIso hω) ≪≫
      (eqToIso h2).symm
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight eStable
      (GorensteinProjectiveModuleCat.toSingularityCategory.{w} (S ⧸ Ideal.span {ω})) ≪≫
    Functor.associator _ _ _

end OrlovDiagramComparison

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witness on `(ℤ_{(2)}, 4)` -/

section NonVacuityWitness

/-- Concrete non-vacuity witness: over the regular local ring $S = \mathbb{Z}_{(2)}$ with
non-zerodivisor $\omega = 4 \in \mathfrak{m}$ (whose factor ring $\mathbb{Z}_{(2)}/(4) \cong
\mathbb{Z}/4\mathbb{Z}$ is a singular Gorenstein hypersurface ring), both
`monGorensteinProjectiveToSingularity` and `monProjectiveToSingularity` are equivalences, and there
exists an object $X \in \mathrm{Mon}(4, \mathcal{P})$ whose images in
$\underline{\mathrm{Mon}}(4, \mathcal{P})$, $\underline{\mathrm{Mon}}(4, \mathcal{G})$, and
$\mathsf{D}_{\mathrm{sg}}(\mathbb{Z}_{(2)}/(4))$ are all nonzero. -/
theorem exists_nonzero_singularityFunctors_intLocTwo :
    let S := Localization.AtPrime (Ideal.span {(2 : ℤ)})
    let ω : S := algebraMap ℤ S 4
    let _ : HasDerivedCategory (FGModuleCat.{0} (S ⧸ Ideal.span {ω})) :=
      HasDerivedCategory.standard (FGModuleCat.{0} (S ⧸ Ideal.span {ω}))
    ∃ (hω : ω ∈ nonZeroDivisors S),
      ω ∈ IsLocalRing.maximalIdeal S ∧
      (monGorensteinProjectiveToSingularity hω).IsEquivalence ∧
      (monProjectiveToSingularity hω).IsEquivalence ∧
      ∃ X : MonProjectiveCat S ω,
        ¬ IsZero ((projectiveExactStructure S ω).projectiveStableFunctor.obj X) ∧
        ¬ IsZero ((monProjectiveToSingularity hω).obj
          ((projectiveExactStructure S ω).projectiveStableFunctor.obj X)) := by
  intro S ω _
  have : IsDomain S :=
    IsLocalization.isDomain_localization (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors
  have : IsRegularLocalRing S := inferInstance
  obtain ⟨hω, hωm, X, hX_ne, _⟩ := exists_nonzero_stableMonProjectiveEquivDB_intLocTwo
  have hEssP : (monProjectiveToSingularity hω).EssSurj :=
    (essSurj_monProjectiveToSingularity_iff_isRegularLocalRing hω hωm).mpr inferInstance
  have hGor : IsIwanagaGorenstein S :=
    MatrixFactorization.isIwanagaGorenstein_self_of_isRegularLocalRing (S := S)
  have hEssG : (monGorensteinProjectiveToSingularity hω).EssSurj :=
    (essSurj_monGorensteinProjectiveToSingularity_iff_isIwanagaGorenstein hω hωm).mpr hGor
  have hFullG : (monGorensteinProjectiveToSingularity hω).Full :=
    monGorensteinProjectiveToSingularity_full hω
  have hFaithG : (monGorensteinProjectiveToSingularity hω).Faithful :=
    monGorensteinProjectiveToSingularity_faithful hω
  have hFullP : (monProjectiveToSingularity hω).Full :=
    monProjectiveToSingularity_full hω
  have hFaithP : (monProjectiveToSingularity hω).Faithful :=
    monProjectiveToSingularity_faithful hω
  have hEquivG : (monGorensteinProjectiveToSingularity hω).IsEquivalence := {}
  have hEquivP : (monProjectiveToSingularity hω).IsEquivalence := {}
  have hSing_ne : ¬ IsZero ((monProjectiveToSingularity hω).obj
      ((projectiveExactStructure S ω).projectiveStableFunctor.obj X)) := by
    intro hz
    apply hX_ne
    rw [IsZero.iff_id_eq_zero] at hz ⊢
    apply (monProjectiveToSingularity hω).map_injective
    rw [(monProjectiveToSingularity hω).map_id, (monProjectiveToSingularity hω).map_zero]
    exact hz
  exact ⟨hω, hωm, hEquivG, hEquivP, X, hX_ne, hSing_ne⟩

end NonVacuityWitness

end Papers.arxiv_2405_16514
