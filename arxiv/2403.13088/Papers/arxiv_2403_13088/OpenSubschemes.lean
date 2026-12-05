module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Zeuner, Matthias Hutzler, "The Functor
   of Points Approach to Schemes in Cubical Agda", arXiv:2403.13088 (v1),
   https://arxiv.org/abs/2403.13088v1, DOI: https://doi.org/10.4230/LIPIcs.ITP.2024.38. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13088.CompactOpens
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Open Subschemes: Compact Opens of Affine Schemes are qcqs-Schemes

This module formalizes Section 6 of Max Zeuner and Matthias Hutzler,
*The Functor of Points Approach to Schemes in Cubical Agda* (`arXiv:2403.13088v1`),
proved under standard Lean axioms:

1. **Separatedness of $\mathcal{L}$ and locality of compact opens**:
   Point-free proof that the internal Zariski lattice $\mathcal{L}$ is Zariski-separated
   (`zariskiLattice_separated`, `isZariskiSeparated_zarLatFunctor`) via the localization downset
   morphism `Ring.ZariskiLattice.awayToIic`, and that the realization
   $\llbracket U \rrbracket^{\mathrm{co}}$ of any compact open of a local $\mathbb{Z}$-functor is
   local (`isLocalZFunctor_realization`).
2. **Yoneda lattice isomorphism and standard opens**:
   Order isomorphism `compactOpenSpOrderIso : Ring.ZariskiLattice R ≃o CompactOpen (spObj R)`,
   standard opens `standardOpen R f`, and the natural isomorphism
   `realizationStandardOpenIso : (standardOpen R f).realization ≅ spObj (locAwayCat R f)` proving
   `isAffine_standardOpen`.
3. **Main theorem (compact opens of affine schemes are qcqs-schemes)**:
   Restriction of compact opens along inclusions `realizationPrecompInclIsoOfLe`, the main theorem
   `isQcqsScheme_realization_spObj`, and its corollary `isQcqsScheme_realization_of_isAffine` for
   arbitrary affine $\mathbb{Z}$-functors.
4. **Non-vacuity witness (the punctured affine plane)**:
   $\mathbb{A}^2_{\mathbb{Z}} \setminus \{0\} = \llbracket D(X) \vee D(Y) \rrbracket^{\mathrm{co}}$
   is a qcqs-scheme (`isQcqsScheme_puncturedAffinePlane`) whose global sections ring is
   $\mathbb{Z}[X, Y]$ (`globalSectionsPuncturedPlaneEquiv`) and which is strictly non-affine
   (`not_isAffineZFunctor_puncturedAffinePlane`).

## Main declarations

* `zariskiLattice_separated`, `isZariskiSeparated_zarLatFunctor`, `isLocalZFunctor_realization`.
* `compactOpenSpOrderIso`, `standardOpen`, `realizationStandardOpenIso`, `isAffine_standardOpen`.
* `realizationPrecompInclIsoOfLe`, `isQcqsScheme_realization_spObj`,
  `isQcqsScheme_realization_of_isAffine`.
* `puncturedPlaneOpen`, `puncturedAffinePlane`, `isQcqsScheme_puncturedAffinePlane`,
  `globalSectionsPuncturedPlaneEquiv`, `not_isAffineZFunctor_puncturedAffinePlane`.

## Source correspondence

* `\label{lem: ZarLatSep}`: `zariskiLattice_separated`, `isZariskiSeparated_zarLatFunctor`.
* `\label{lem: isLocalCompOpenOfLocal}`: `isLocalZFunctor_realization`.
* `\label{def: standardOpen}`: `compactOpenSpOrderIso`, `standardOpen`.
* `\label{prop: isAffineStandardOpen}`: `realizationStandardOpenIso`, `isAffine_standardOpen`.
* Main Theorem (unlabelled Theorem in `opensubschemes.tex:163-182`):
  `isQcqsScheme_realization_spObj`, `isQcqsScheme_realization_of_isAffine`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_13088

open CategoryTheory Opposite

universe u

/-! ## 1. Zariski-Separatedness of $\mathcal{L}$ and Locality of Compact Opens -/

/-- Point-free Zariski-separatedness of the Zariski lattice: for any unimodular vector
`f : Fin n → R`, elements `u, v : Ring.ZariskiLattice R` agreeing after restriction to every
localization `Localization.Away (f i)` are equal. -/
theorem zariskiLattice_separated {R : CommRingCat.{u}} {n : ℕ} (f : Fin n → R)
    (hf : IsUnimodular f) {u v : Ring.ZariskiLattice R}
    (h : ∀ i : Fin n,
      Ring.ZariskiLattice.map (locAwayHom R (f i)).hom u =
        Ring.ZariskiLattice.map (locAwayHom R (f i)).hom v) : u = v := by
  have hinf : ∀ i : Fin n,
      u ⊓ Ring.ZariskiLattice.basic (f i) = v ⊓ Ring.ZariskiLattice.basic (f i) := fun i ↦ by
    have hi : Ring.ZariskiLattice.map (algebraMap R (Localization.Away (f i))) u =
        Ring.ZariskiLattice.map (algebraMap R (Localization.Away (f i))) v := by
      simpa [locAwayHom_hom] using h i
    calc u ⊓ Ring.ZariskiLattice.basic (f i)
      _ = (Ring.ZariskiLattice.awayToIic (f i)
            (Ring.ZariskiLattice.map (algebraMap R (Localization.Away (f i))) u) :
            Ring.ZariskiLattice R) :=
          (Ring.ZariskiLattice.coe_awayToIic_map_algebraMap (f i) u).symm
      _ = (Ring.ZariskiLattice.awayToIic (f i)
            (Ring.ZariskiLattice.map (algebraMap R (Localization.Away (f i))) v) :
            Ring.ZariskiLattice R) :=
          congrArg (fun w ↦ (Ring.ZariskiLattice.awayToIic (f i) w : Ring.ZariskiLattice R)) hi
      _ = v ⊓ Ring.ZariskiLattice.basic (f i) :=
          Ring.ZariskiLattice.coe_awayToIic_map_algebraMap (f i) v
  rw [isUnimodular_iff] at hf
  have htop : Finset.univ.sup (fun i : Fin n ↦ Ring.ZariskiLattice.basic (f i)) = ⊤ :=
    (Ring.ZariskiLattice.univ_sup_basic_eq_top_iff f).mpr hf
  calc u = u ⊓ ⊤ := (inf_top_eq u).symm
    _ = u ⊓ Finset.univ.sup (fun i : Fin n ↦ Ring.ZariskiLattice.basic (f i)) := by rw [htop]
    _ = Finset.univ.sup (fun i : Fin n ↦ u ⊓ Ring.ZariskiLattice.basic (f i)) :=
        Finset.sup_inf_distrib_left Finset.univ (fun i ↦ Ring.ZariskiLattice.basic (f i)) u
    _ = Finset.univ.sup (fun i : Fin n ↦ v ⊓ Ring.ZariskiLattice.basic (f i)) :=
        Finset.sup_congr rfl fun i _ ↦ hinf i
    _ = v ⊓ Finset.univ.sup (fun i : Fin n ↦ Ring.ZariskiLattice.basic (f i)) :=
        (Finset.sup_inf_distrib_left Finset.univ (fun i ↦ Ring.ZariskiLattice.basic (f i)) v).symm
    _ = v ⊓ ⊤ := by rw [htop]
    _ = v := inf_top_eq v

/-- The internal Zariski lattice $\mathcal{L}$ is Zariski-separated. -/
theorem isZariskiSeparated_zarLatFunctor : IsZariskiSeparated zarLatFunctor.{u} := by
  rw [isZariskiSeparated_def]
  intro R n f hf u v huv
  exact zariskiLattice_separated f hf huv

/-- If $X : \mathbb{Z}\mathsf{Functor}_u$ is local, then the realization
$\llbracket U \rrbracket^{\mathrm{co}}$ of any compact open $U : X \Rightarrow \mathcal{L}$ is
again local. -/
theorem isLocalZFunctor_realization {X : ZFunctor.{u}} (hX : IsLocalZFunctor X)
    (U : CompactOpen X) : IsLocalZFunctor U.realization := by
  rw [isLocalZFunctor_iff_bijective_restrict] at hX ⊢
  intro R n f hf
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply (hX R n f hf).1
    apply Subtype.ext
    funext i
    have hi := congrArg Subtype.val (congrFun (congrArg Subtype.val hxy) i)
    rw [zariskiRestrictMap_coe, zariskiRestrictMap_coe] at hi ⊢
    exact hi
  · rintro ⟨x, hx⟩
    rw [isZariskiCompatible_def] at hx
    have hxBase : IsZariskiCompatible X R f (fun i ↦ (x i).1) := by
      rw [isZariskiCompatible_def]
      intro i j A gi gj hComm
      exact congrArg Subtype.val (hx i j A gi gj hComm)
    obtain ⟨s, hs⟩ := (hX R n f hf).2 ⟨fun i ↦ (x i).1, hxBase⟩
    have hsRes : ∀ i : Fin n, X.map (locAwayHom R (f i)) s = (x i).1 := fun i ↦ by
      simpa [zariskiRestrictMap_coe] using congrFun (congrArg Subtype.val hs) i
    have hUs : U.app R s = ⊤ := by
      refine zariskiLattice_separated f hf fun i ↦ ?_
      calc Ring.ZariskiLattice.map (locAwayHom R (f i)).hom (U.app R s)
        _ = U.app (locAwayCat R (f i)) (X.map (locAwayHom R (f i)) s) :=
            (U.app_naturality (locAwayHom R (f i)) s).symm
        _ = U.app (locAwayCat R (f i)) (x i).1 := by rw [hsRes i]
        _ = ⊤ := (x i).2
        _ = Ring.ZariskiLattice.map (locAwayHom R (f i)).hom ⊤ := (map_top _).symm
    let s' : U.realization.obj R := ⟨s, hUs⟩
    refine ⟨s', Subtype.ext (funext fun i ↦ Subtype.ext ?_)⟩
    exact (congrArg Subtype.val (zariskiRestrictMap_coe U.realization R f s' i)).trans (hsRes i)

/-! ## 2. Yoneda Lattice Isomorphism and Standard Opens -/

/-- The Yoneda order isomorphism $\mathcal{L}_R \simeq_o \mathsf{CompOpen}(\mathsf{Sp}(R))$
identifying elements of the Zariski lattice of `R` with compact opens of $\mathsf{Sp}(R)$. -/
def compactOpenSpOrderIso (R : CommRingCat.{u}) :
    Ring.ZariskiLattice R ≃o CompactOpen (spObj R) where
  toFun u := ⟨(spYonedaEquiv R zarLatFunctor).symm u⟩
  invFun U := spYonedaEquiv R zarLatFunctor U.toNatTrans
  left_inv u := (spYonedaEquiv R zarLatFunctor).apply_symm_apply u
  right_inv U := by
    apply CompactOpen.ext
    intro A φ
    change ((spYonedaEquiv R zarLatFunctor).symm
      (spYonedaEquiv R zarLatFunctor U.toNatTrans)).app A φ = U.app A φ
    rw [(spYonedaEquiv R zarLatFunctor).symm_apply_apply]
    rfl
  map_rel_iff' {u v} := by
    have hApp : ∀ (w : Ring.ZariskiLattice R) (A : CommRingCat.{u}) (φ : R ⟶ A),
        (CompactOpen.mk ((spYonedaEquiv R zarLatFunctor).symm w)).app A φ =
          Ring.ZariskiLattice.map φ.hom w := fun w A φ ↦
      (spYonedaEquiv_symm_apply_app R zarLatFunctor w A φ).trans (zarLatFunctor_map_apply φ w)
    constructor
    · intro h
      have h1 : (CompactOpen.mk ((spYonedaEquiv R zarLatFunctor).symm u)).app R (𝟙 R) ≤
          (CompactOpen.mk ((spYonedaEquiv R zarLatFunctor).symm v)).app R (𝟙 R) :=
        CompactOpen.le_iff.mp h R (𝟙 R)
      rw [hApp u R (𝟙 R), hApp v R (𝟙 R)] at h1
      simpa using h1
    · intro huv
      rw [CompactOpen.le_iff]
      intro A φ
      change (CompactOpen.mk ((spYonedaEquiv R zarLatFunctor).symm u)).app A φ ≤
        (CompactOpen.mk ((spYonedaEquiv R zarLatFunctor).symm v)).app A φ
      rw [hApp u A φ, hApp v A φ]
      exact OrderHomClass.mono (Ring.ZariskiLattice.map φ.hom) huv

@[simp]
theorem compactOpenSpOrderIso_apply_app (R A : CommRingCat.{u}) (u : Ring.ZariskiLattice R)
    (φ : R ⟶ A) :
    (compactOpenSpOrderIso R u).app A φ = Ring.ZariskiLattice.map φ.hom u :=
  (spYonedaEquiv_symm_apply_app R zarLatFunctor u A φ).trans (zarLatFunctor_map_apply φ u)

@[simp]
theorem compactOpenSpOrderIso_symm_apply (R : CommRingCat.{u}) (U : CompactOpen (spObj R)) :
    (compactOpenSpOrderIso R).symm U = U.app R (𝟙 R) := by
  change spYonedaEquiv R zarLatFunctor U.toNatTrans = _
  rw [spYonedaEquiv_apply]
  rfl

/-- The *standard open* (or basic open) $D(f) : \mathsf{CompOpen}(\mathsf{Sp}(R))$ associated to
an element $f \in R$, obtained by applying the Yoneda isomorphism `compactOpenSpOrderIso R` to
the basic generator `Ring.ZariskiLattice.basic f`. -/
def standardOpen (R : CommRingCat.{u}) (f : R) : CompactOpen (spObj R) :=
  compactOpenSpOrderIso R (Ring.ZariskiLattice.basic f)

@[simp]
theorem standardOpen_app (R A : CommRingCat.{u}) (f : R) (φ : R ⟶ A) :
    (standardOpen R f).app A φ = Ring.ZariskiLattice.basic (φ.hom f) := by
  rw [standardOpen, compactOpenSpOrderIso_apply_app, Ring.ZariskiLattice.map_basic]

/-- Natural isomorphism $\llbracket D(f) \rrbracket^{\mathrm{co}} \cong \mathsf{Sp}(R[1/f])$
showing that every standard open $D(f)$ of $\mathsf{Sp}(R)$ is canonically affine. -/
noncomputable def realizationStandardOpenIso (R : CommRingCat.{u}) (f : R) :
    (standardOpen R f).realization ≅ spObj (locAwayCat R f) where
  hom :=
    { app A := ↾fun φ ↦
        CommRingCat.ofHom
          (IsLocalization.Away.lift f ((Ring.ZariskiLattice.basic_eq_top_iff (φ.1.hom f)).mp
            (by simpa [standardOpen_app] using φ.2)))
      naturality A B ψ := by
        apply TypeCat.Hom.ext; ext φ; apply CommRingCat.hom_ext
        refine IsLocalization.ringHom_ext (Submonoid.powers f) (RingHom.ext fun r ↦ ?_)
        let φ' := (standardOpen R f).realization.map ψ φ
        have hL : IsLocalization.Away.lift f ((Ring.ZariskiLattice.basic_eq_top_iff
            (φ'.1.hom f)).mp (by simpa [standardOpen_app] using φ'.2))
            (algebraMap R (Localization.Away f) r) = φ'.1.hom r :=
          IsLocalization.Away.lift_eq f _ r
        have hR : ψ.hom (IsLocalization.Away.lift f ((Ring.ZariskiLattice.basic_eq_top_iff
            (φ.1.hom f)).mp (by simpa [standardOpen_app] using φ.2))
            (algebraMap R (Localization.Away f) r)) = ψ.hom (φ.1.hom r) :=
          congrArg ψ.hom (IsLocalization.Away.lift_eq f _ r)
        exact hL.trans hR.symm }
  inv :=
    { app A := ↾fun ψ ↦
        ⟨locAwayHom R f ≫ ψ, by
          rw [standardOpen_app, Ring.ZariskiLattice.basic_eq_top_iff, CommRingCat.hom_comp,
            RingHom.comp_apply, locAwayHom_hom]
          exact (IsLocalization.Away.algebraMap_isUnit f).map ψ.hom⟩
      naturality A B g := by
        apply TypeCat.Hom.ext; ext ψ; apply Subtype.ext
        exact (Category.assoc (locAwayHom R f) ψ g).symm }
  hom_inv_id := by
    apply NatTrans.ext; funext A; apply TypeCat.Hom.ext; ext φ
    apply Subtype.ext; apply CommRingCat.hom_ext; refine RingHom.ext fun r ↦ ?_
    have hL : (locAwayHom R f ≫ CommRingCat.ofHom (IsLocalization.Away.lift f
        ((Ring.ZariskiLattice.basic_eq_top_iff (φ.1.hom f)).mp
          (by simpa [standardOpen_app] using φ.2)))).hom r =
        IsLocalization.Away.lift f ((Ring.ZariskiLattice.basic_eq_top_iff (φ.1.hom f)).mp
          (by simpa [standardOpen_app] using φ.2)) (algebraMap R (Localization.Away f) r) := by
      rw [CommRingCat.hom_comp, RingHom.comp_apply, locAwayHom_hom]; rfl
    exact hL.trans (IsLocalization.Away.lift_eq f _ r)
  inv_hom_id := by
    apply NatTrans.ext; funext A; apply TypeCat.Hom.ext; ext (ψ : locAwayCat R f ⟶ A)
    apply CommRingCat.hom_ext
    refine IsLocalization.ringHom_ext (Submonoid.powers f) (RingHom.ext fun r ↦ ?_)
    have hEq : (IsLocalization.Away.lift f ((Ring.ZariskiLattice.basic_eq_top_iff
        ((locAwayHom R f ≫ ψ).hom f)).mp (by
          rw [Ring.ZariskiLattice.basic_eq_top_iff, CommRingCat.hom_comp,
            RingHom.comp_apply, locAwayHom_hom]
          exact (IsLocalization.Away.algebraMap_isUnit f).map ψ.hom)))
        (algebraMap R (Localization.Away f) r) = (locAwayHom R f ≫ ψ).hom r :=
      IsLocalization.Away.lift_eq f _ r
    exact hEq.trans (by rw [CommRingCat.hom_comp, RingHom.comp_apply, locAwayHom_hom]; rfl)

theorem realizationStandardOpenIso_inv_app_coe (R A : CommRingCat.{u}) (f : R)
    (ψ : locAwayCat R f ⟶ A) :
    ((realizationStandardOpenIso R f).inv.app A ψ).1 = locAwayHom R f ≫ ψ := by rfl

/-- Every standard open $D(f)$ of $\mathsf{Sp}(R)$ is affine. -/
theorem isAffine_standardOpen (R : CommRingCat.{u}) (f : R) : (standardOpen R f).IsAffine := by
  rw [CompactOpen.isAffine_def, isAffineZFunctor_def]
  exact ⟨locAwayCat R f, ⟨realizationStandardOpenIso R f⟩⟩

/-! ## 3. Main Theorem: Compact Opens of Affine Schemes are qcqs-Schemes -/

/-- If $V \le U$ in $\mathsf{CompOpen}(X)$, then restricting $V$ along the inclusion
$U.\mathrm{incl} : \llbracket U \rrbracket^{\mathrm{co}} \hookrightarrow X$ yields a compact open
of $\llbracket U \rrbracket^{\mathrm{co}}$ whose realization is naturally isomorphic to
$\llbracket V \rrbracket^{\mathrm{co}}$. -/
def realizationPrecompInclIsoOfLe {X : ZFunctor.{u}} {U V : CompactOpen X} (hVU : V ≤ U) :
    (CompactOpen.precomp U.incl V).realization ≅ V.realization where
  hom :=
    { app R := ↾fun x ↦
        ⟨x.1.1, by
          have hx := x.2
          rw [CompactOpen.precomp_app, CompactOpen.incl_app] at hx
          exact hx⟩ }
  inv :=
    { app R := ↾fun y ↦
        let yU : U.realization.obj R :=
          ⟨y.1, top_le_iff.mp (y.2.symm.le.trans (CompactOpen.le_iff.mp hVU R y.1))⟩
        ⟨yU, (CompactOpen.precomp_app U.incl V R yU).trans
          ((congrArg (V.app R) (CompactOpen.incl_app U R yU)).trans y.2)⟩ }
  hom_inv_id := by ext _ _; rfl
  inv_hom_id := by ext _ _; rfl

/-- **Main Theorem**: For any commutative ring $R : \mathsf{CommRing}_u$ and any compact open
$U : \mathsf{CompOpen}(\mathsf{Sp}(R))$, its realization
$\llbracket U \rrbracket^{\mathrm{co}}$ is a qcqs-scheme. -/
theorem isQcqsScheme_realization_spObj (R : CommRingCat.{u}) (U : CompactOpen (spObj R)) :
    IsQcqsScheme U.realization := by
  rw [isQcqsScheme_def]
  refine ⟨isLocalZFunctor_realization (isLocalZFunctor_spObj R) U, ?_⟩
  obtain ⟨n, f, hf⟩ := Ring.ZariskiLattice.exists_fin_sup_basic ((compactOpenSpOrderIso R).symm U)
  have hU : U = Finset.univ.sup (fun i : Fin n ↦ standardOpen R (f i)) := by
    calc U = compactOpenSpOrderIso R ((compactOpenSpOrderIso R).symm U) :=
          ((compactOpenSpOrderIso R).apply_symm_apply U).symm
      _ = compactOpenSpOrderIso R (Finset.univ.sup fun i ↦ Ring.ZariskiLattice.basic (f i)) :=
          congrArg (compactOpenSpOrderIso R) hf
      _ = Finset.univ.sup (fun i ↦ standardOpen R (f i)) := by
          rw [map_finset_sup]; rfl
  rw [hasAffineCover_iff]
  refine ⟨n, fun i ↦ CompactOpen.precomp U.incl (standardOpen R (f i)), fun i ↦ ?_, ?_⟩
  · have hle : standardOpen R (f i) ≤ U := by
      rw [hU]
      exact Finset.le_sup (f := fun j ↦ standardOpen R (f j)) (Finset.mem_univ i)
    rw [CompactOpen.isAffine_def]
    have hStd : IsAffineZFunctor (standardOpen R (f i)).realization :=
      (CompactOpen.isAffine_def _).mp (isAffine_standardOpen R (f i))
    exact hStd.of_iso (realizationPrecompInclIsoOfLe hle).symm
  · apply CompactOpen.ext
    intro A x
    rw [CompactOpen.finset_sup_app]
    calc Finset.univ.sup (fun i ↦ (CompactOpen.precomp U.incl (standardOpen R (f i))).app A x)
      _ = (Finset.univ.sup (fun i ↦ standardOpen R (f i))).app A x.1 := by
          rw [CompactOpen.finset_sup_app]
          refine Finset.sup_congr rfl fun i _ ↦ ?_
          rw [CompactOpen.precomp_app, CompactOpen.incl_app]
      _ = U.app A x.1 := by rw [← hU]
      _ = ⊤ := x.2
      _ = (⊤ : CompactOpen U.realization).app A x := rfl

/-- Corollary: the realization of any compact open of an affine $\mathbb{Z}$-functor is a
qcqs-scheme. -/
theorem isQcqsScheme_realization_of_isAffine {X : ZFunctor.{u}} (hX : IsAffineZFunctor X)
    (U : CompactOpen X) : IsQcqsScheme U.realization := by
  rw [isAffineZFunctor_def] at hX
  rcases hX with ⟨R, ⟨e⟩⟩
  exact (isQcqsScheme_realization_spObj R (CompactOpen.precomp e.inv U)).of_iso
    (CompactOpen.realizationPrecompIso e.symm U)

/-! ## 4. Non-Vacuity Benchmark: The Punctured Affine Plane -/

/-- The coordinate ring $\mathbb{Z}[X_0, X_1]$ of the affine plane $\mathbb{A}^2_{\mathbb{Z}}$. -/
noncomputable abbrev affinePlaneRing : CommRingCat.{0} :=
  CommRingCat.of (MvPolynomial (Fin 2) ℤ)

/-- The compact open $D(X_0) \vee D(X_1)$ of $\mathbb{A}^2_{\mathbb{Z}}$. -/
noncomputable def puncturedPlaneOpen : CompactOpen (spObj affinePlaneRing) :=
  standardOpen affinePlaneRing (MvPolynomial.X 0) ⊔
    standardOpen affinePlaneRing (MvPolynomial.X 1)

/-- The punctured affine plane $\mathbb{A}^2_{\mathbb{Z}} \setminus \{0\}$ as the realization of
the compact open $D(X_0) \vee D(X_1)$. -/
noncomputable abbrev puncturedAffinePlane : ZFunctor.{0} :=
  puncturedPlaneOpen.realization

/-- The punctured affine plane $\mathbb{A}^2_{\mathbb{Z}} \setminus \{0\}$ is a qcqs-scheme. -/
theorem isQcqsScheme_puncturedAffinePlane : IsQcqsScheme puncturedAffinePlane :=
  isQcqsScheme_realization_spObj affinePlaneRing puncturedPlaneOpen

private lemma mvPoly_div_X0_pow {f g : MvPolynomial (Fin 2) ℤ} {m n : ℕ}
    (h : f * (MvPolynomial.X 1) ^ n = g * (MvPolynomial.X 0) ^ m) :
    ∃ p : MvPolynomial (Fin 2) ℤ, p * (MvPolynomial.X 0) ^ m = f := by
  classical
  have hX0pow : (MvPolynomial.X (R := ℤ) (0 : Fin 2)) ^ m =
      MvPolynomial.monomial (Finsupp.single 0 m) (1 : ℤ) :=
    MvPolynomial.X_pow_eq_monomial
  have hX1pow : (MvPolynomial.X (R := ℤ) (1 : Fin 2)) ^ n =
      MvPolynomial.monomial (Finsupp.single 1 n) (1 : ℤ) :=
    MvPolynomial.X_pow_eq_monomial
  have hDeg : ∀ e ∈ f.support, m ≤ e 0 := by
    intro e he
    have hcoeff1 : (f * (MvPolynomial.X 1) ^ n).coeff (e + Finsupp.single 1 n) = f.coeff e := by
      rw [hX1pow, MvPolynomial.coeff_mul_monomial, mul_one]
    have hcoeff2 : (g * (MvPolynomial.X 0) ^ m).coeff (e + Finsupp.single 1 n) ≠ 0 := by
      rw [← h, hcoeff1]
      exact MvPolynomial.mem_support_iff.mp he
    rw [hX0pow, MvPolynomial.coeff_mul] at hcoeff2
    obtain ⟨⟨d₁, d₂⟩, hdMem, hdNe⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff2
    have hdSum : d₁ + d₂ = e + Finsupp.single 1 n := Finset.mem_antidiagonal.mp hdMem
    have hd₂ : d₂ = Finsupp.single 0 m := by
      by_contra hne
      have h0 : (MvPolynomial.monomial (Finsupp.single 0 m) (1 : ℤ)).coeff d₂ = 0 := by
        rw [MvPolynomial.coeff_monomial]
        simp [Ne.symm hne]
      exact hdNe (by rw [h0, mul_zero])
    have h0eval := congrArg (fun u : Fin 2 →₀ ℕ ↦ u 0) hdSum
    simp [hd₂] at h0eval
    omega
  refine ⟨∑ e ∈ f.support, MvPolynomial.monomial (e - Finsupp.single 0 m) (f.coeff e), ?_⟩
  rw [Finset.sum_mul, hX0pow]
  have hTerm : ∀ e ∈ f.support,
      MvPolynomial.monomial (e - Finsupp.single 0 m) (f.coeff e) *
        MvPolynomial.monomial (Finsupp.single 0 m) (1 : ℤ) =
        MvPolynomial.monomial e (f.coeff e) := by
    intro e he
    rw [MvPolynomial.monomial_mul_monomial, mul_one]
    refine congrArg (fun d ↦ MvPolynomial.monomial d (f.coeff e)) ?_
    ext i
    fin_cases i
    · have hle := hDeg e he
      change e 0 - (Finsupp.single 0 m) 0 + (Finsupp.single 0 m) 0 = e 0
      simp only [Finsupp.single_eq_same]
      omega
    · change e 1 - (Finsupp.single 0 m) 1 + (Finsupp.single 0 m) 1 = e 1
      simp
  rw [Finset.sum_congr rfl hTerm, ← MvPolynomial.as_sum f]

private lemma mvPoly_away_injective (x : MvPolynomial (Fin 2) ℤ) (hx : x ≠ 0) :
    Function.Injective (algebraMap (MvPolynomial (Fin 2) ℤ) (Localization.Away x)) :=
  IsLocalization.injective (Localization.Away x)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hx))

private lemma mvPoly_gluing_punctured
    (a : Localization.Away (MvPolynomial.X (R := ℤ) (0 : Fin 2)))
    (b : Localization.Away (MvPolynomial.X (R := ℤ) (1 : Fin 2)))
    (hab : (locAwayToMulLeft affinePlaneRing (MvPolynomial.X 0) (MvPolynomial.X 1)).hom a =
      (locAwayToMulRight affinePlaneRing (MvPolynomial.X 0) (MvPolynomial.X 1)).hom b) :
    ∃ p : MvPolynomial (Fin 2) ℤ,
      algebraMap (MvPolynomial (Fin 2) ℤ) (Localization.Away (MvPolynomial.X 0)) p = a ∧
      algebraMap (MvPolynomial (Fin 2) ℤ) (Localization.Away (MvPolynomial.X 1)) p = b := by
  let X0 : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  obtain ⟨m, f, hf⟩ := IsLocalization.Away.surj X0 a
  obtain ⟨n, g, hg⟩ := IsLocalization.Away.surj X1 b
  have hX0ne : X0 ≠ 0 := MvPolynomial.X_ne_zero 0
  have hX1ne : X1 ≠ 0 := MvPolynomial.X_ne_zero 1
  have hL : (locAwayToMulLeft affinePlaneRing X0 X1).hom (a * algebraMap _ _ (X0 ^ m)) =
      algebraMap _ (Localization.Away (X0 * X1)) f := by
    rw [map_pow, hf, locAwayToMulLeft_hom]
    exact IsLocalization.Away.awayToAwayRight_eq (P := Localization.Away (X0 * X1)) X0 X1 f
  have hR : (locAwayToMulRight affinePlaneRing X0 X1).hom (b * algebraMap _ _ (X1 ^ n)) =
      algebraMap _ (Localization.Away (X0 * X1)) g := by
    rw [map_pow, hg, locAwayToMulRight_hom]
    exact IsLocalization.Away.awayToAwayLeft_eq (P := Localization.Away (X0 * X1)) X1 X0 g
  have hAlgEq : algebraMap _ (Localization.Away (X0 * X1)) (f * X1 ^ n) =
      algebraMap _ (Localization.Away (X0 * X1)) (g * X0 ^ m) := by
    rw [map_mul, map_mul, ← hL, ← hR, map_mul, map_mul, hab]
    have hX0m : (locAwayToMulLeft affinePlaneRing X0 X1).hom (algebraMap _ _ (X0 ^ m)) =
        algebraMap _ (Localization.Away (X0 * X1)) (X0 ^ m) := by
      rw [locAwayToMulLeft_hom]
      exact IsLocalization.Away.awayToAwayRight_eq (P := Localization.Away (X0 * X1)) X0 X1 (X0 ^ m)
    have hX1n : (locAwayToMulRight affinePlaneRing X0 X1).hom (algebraMap _ _ (X1 ^ n)) =
        algebraMap _ (Localization.Away (X0 * X1)) (X1 ^ n) := by
      rw [locAwayToMulRight_hom]
      exact IsLocalization.Away.awayToAwayLeft_eq (P := Localization.Away (X0 * X1)) X1 X0 (X1 ^ n)
    rw [hX0m, hX1n]
    ring
  have hPolyEq : f * X1 ^ n = g * X0 ^ m :=
    mvPoly_away_injective (X0 * X1) (mul_ne_zero hX0ne hX1ne) hAlgEq
  obtain ⟨p, hp⟩ := mvPoly_div_X0_pow hPolyEq
  have hp1 : p * X1 ^ n = g := by
    apply mul_right_cancel₀ (pow_ne_zero m hX0ne)
    calc p * X1 ^ n * X0 ^ m = p * X0 ^ m * X1 ^ n := by ring
      _ = f * X1 ^ n := by rw [hp]
      _ = g * X0 ^ m := hPolyEq
  have hUnit0 : IsUnit (algebraMap _ (Localization.Away X0) (X0 ^ m)) := by
    rw [map_pow]; exact IsLocalization.Away.algebraMap_pow_isUnit X0 m
  have hUnit1 : IsUnit (algebraMap _ (Localization.Away X1) (X1 ^ n)) := by
    rw [map_pow]; exact IsLocalization.Away.algebraMap_pow_isUnit X1 n
  refine ⟨p, ?_, ?_⟩
  · apply hUnit0.mul_right_cancel
    rw [← map_mul, hp, map_pow, ← hf]
  · apply hUnit1.mul_right_cancel
    rw [← map_mul, hp1, map_pow, ← hg]

/-- The inclusion $\mathbb{A}^2_{\mathbb{Z}} \setminus \{0\} \hookrightarrow
\mathbb{A}^2_{\mathbb{Z}}$ induces an isomorphism on rings of global functions
$\mathcal{O}(\mathbb{A}^2_{\mathbb{Z}}) \simeq+*
\mathcal{O}(\mathbb{A}^2_{\mathbb{Z}} \setminus \{0\})$. -/
noncomputable def globalSectionsPuncturedPlaneEquiv :
    GlobalSections (spObj affinePlaneRing) ≃+* GlobalSections puncturedAffinePlane := by
  let X0 : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
  let X1 : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
  have hMem0 : puncturedPlaneOpen.app (locAwayCat affinePlaneRing X0)
      (locAwayHom affinePlaneRing X0) = ⊤ := by
    simp only [puncturedPlaneOpen, CompactOpen.sup_app, standardOpen_app, locAwayHom_hom]
    rw [(Ring.ZariskiLattice.basic_eq_top_iff _).mpr (IsLocalization.Away.algebraMap_isUnit X0),
      top_sup_eq]
  have hMem1 : puncturedPlaneOpen.app (locAwayCat affinePlaneRing X1)
      (locAwayHom affinePlaneRing X1) = ⊤ := by
    simp only [puncturedPlaneOpen, CompactOpen.sup_app, standardOpen_app, locAwayHom_hom]
    rw [(Ring.ZariskiLattice.basic_eq_top_iff _).mpr (IsLocalization.Away.algebraMap_isUnit X1),
      sup_top_eq]
  have hBij : Function.Bijective (GlobalSections.precomp puncturedPlaneOpen.incl) := by
    constructor
    · intro α β hαβ
      let p := (ospCounitRingEquiv affinePlaneRing).symm α
      let q := (ospCounitRingEquiv affinePlaneRing).symm β
      have hp : α = ospCounit affinePlaneRing p := by
        rw [← ospCounitRingEquiv_apply]
        exact ((ospCounitRingEquiv affinePlaneRing).apply_symm_apply α).symm
      have hq : β = ospCounit affinePlaneRing q := by
        rw [← ospCounitRingEquiv_apply]
        exact ((ospCounitRingEquiv affinePlaneRing).apply_symm_apply β).symm
      rw [hp, hq] at hαβ ⊢
      let pt0 : puncturedAffinePlane.obj (locAwayCat affinePlaneRing X0) :=
        ⟨locAwayHom affinePlaneRing X0, hMem0⟩
      have hEval := congrArg (fun γ : GlobalSections puncturedAffinePlane ↦
        γ.app (locAwayCat affinePlaneRing X0) pt0) hαβ
      rw [GlobalSections.precomp_app, GlobalSections.precomp_app, CompactOpen.incl_app,
        ospCounit_app, ospCounit_app, locAwayHom_hom] at hEval
      rw [mvPoly_away_injective X0 (MvPolynomial.X_ne_zero 0) hEval]
    · intro γ
      let a : Localization.Away X0 :=
        γ.app (locAwayCat affinePlaneRing X0) ⟨locAwayHom affinePlaneRing X0, hMem0⟩
      let b : Localization.Away X1 :=
        γ.app (locAwayCat affinePlaneRing X1) ⟨locAwayHom affinePlaneRing X1, hMem1⟩
      have hab : (locAwayToMulLeft affinePlaneRing X0 X1).hom a =
          (locAwayToMulRight affinePlaneRing X0 X1).hom b := by
        have h1 := (γ.app_naturality (locAwayToMulLeft affinePlaneRing X0 X1)
          ⟨locAwayHom affinePlaneRing X0, hMem0⟩).symm
        have h2 := (γ.app_naturality (locAwayToMulRight affinePlaneRing X0 X1)
          ⟨locAwayHom affinePlaneRing X1, hMem1⟩).symm
        refine h1.trans (Eq.trans ?_ h2.symm)
        congr 1
        apply Subtype.ext
        exact (locAwayHom_comp_locAwayToMulLeft affinePlaneRing X0 X1).trans
          (locAwayHom_comp_locAwayToMulRight affinePlaneRing X0 X1).symm
      obtain ⟨p, hp0, hp1⟩ := mvPoly_gluing_punctured a b hab
      refine ⟨ospCounit affinePlaneRing p, ?_⟩
      apply GlobalSections.ext
      intro A φ
      have hTop : Finset.univ.sup (fun i : Fin 2 ↦
          Ring.ZariskiLattice.basic (φ.1.hom (MvPolynomial.X i))) = ⊤ := by
        have hPair : Finset.univ.sup (fun i : Fin 2 ↦
            Ring.ZariskiLattice.basic (φ.1.hom (MvPolynomial.X i))) =
            Ring.ZariskiLattice.basic (φ.1.hom X0) ⊔ Ring.ZariskiLattice.basic (φ.1.hom X1) := by
          simp [Fin.univ_succ, X0, X1]
        rw [hPair]
        simpa [puncturedPlaneOpen, CompactOpen.sup_app, standardOpen_app] using φ.2
      have hUnim : IsUnimodular (fun i : Fin 2 ↦ φ.1.hom (MvPolynomial.X i)) := by
        rw [isUnimodular_iff]
        exact (Ring.ZariskiLattice.univ_sup_basic_eq_top_iff _).mp hTop
      have hSep : IsZariskiSeparated affineLine.{0} :=
        (isLocalZFunctor_of_isAffine isAffineZFunctor_affineLine).isZariskiSeparated
      rw [isZariskiSeparated_def] at hSep
      have hLHS : (GlobalSections.precomp puncturedPlaneOpen.incl
          (ospCounit affinePlaneRing p)).app A φ = φ.1.hom p :=
        (GlobalSections.precomp_app puncturedPlaneOpen.incl (ospCounit affinePlaneRing p) A φ).trans
          ((congrArg ((ospCounit affinePlaneRing p).app A)
            (CompactOpen.incl_app puncturedPlaneOpen A φ)).trans
            (ospCounit_app affinePlaneRing A p φ.1))
      refine hSep A 2 (fun i : Fin 2 ↦ φ.1.hom (MvPolynomial.X i)) hUnim _ _ fun i ↦ ?_
      fin_cases i
      · change (locAwayHom A (φ.1.hom X0)).hom
            ((GlobalSections.precomp puncturedPlaneOpen.incl
              (ospCounit affinePlaneRing p)).app A φ) =
          (locAwayHom A (φ.1.hom X0)).hom (γ.app A φ)
        rw [locAwayHom_hom, hLHS]
        have hUnit : IsUnit ((φ.1 ≫ locAwayHom A (φ.1.hom X0)).hom X0) := by
          rw [CommRingCat.hom_comp, RingHom.comp_apply, locAwayHom_hom]
          exact IsLocalization.Away.algebraMap_isUnit (φ.1.hom X0)
        let ψ : locAwayCat affinePlaneRing X0 ⟶ locAwayCat A (φ.1.hom X0) :=
          CommRingCat.ofHom (IsLocalization.Away.lift X0 hUnit)
        have hFac : locAwayHom affinePlaneRing X0 ≫ ψ = φ.1 ≫ locAwayHom A (φ.1.hom X0) := by
          apply CommRingCat.hom_ext
          refine RingHom.ext fun r ↦ ?_
          calc (locAwayHom affinePlaneRing X0 ≫ ψ).hom r
            _ = IsLocalization.Away.lift X0 hUnit (algebraMap _ (Localization.Away X0) r) := by
                rw [CommRingCat.hom_comp, RingHom.comp_apply, locAwayHom_hom]; rfl
            _ = (φ.1 ≫ locAwayHom A (φ.1.hom X0)).hom r := IsLocalization.Away.lift_eq X0 hUnit r
        have hNatA := γ.app_naturality (locAwayHom A (φ.1.hom X0)) φ
        rw [locAwayHom_hom] at hNatA
        have hNatR := γ.app_naturality ψ ⟨locAwayHom affinePlaneRing X0, hMem0⟩
        have hPtEq : puncturedAffinePlane.map (locAwayHom A (φ.1.hom X0)) φ =
            puncturedAffinePlane.map ψ ⟨locAwayHom affinePlaneRing X0, hMem0⟩ :=
          Subtype.ext hFac.symm
        calc algebraMap A (Localization.Away (φ.1.hom X0)) (φ.1.hom p)
          _ = (φ.1 ≫ locAwayHom A (φ.1.hom X0)).hom p := by
              rw [CommRingCat.hom_comp, RingHom.comp_apply, locAwayHom_hom]
          _ = ψ.hom (algebraMap _ (Localization.Away X0) p) :=
              (IsLocalization.Away.lift_eq (S := Localization.Away X0) X0 hUnit p).symm
          _ = ψ.hom a := by rw [hp0]
          _ = γ.app (locAwayCat A (φ.1.hom X0))
                (puncturedAffinePlane.map ψ ⟨locAwayHom affinePlaneRing X0, hMem0⟩) := hNatR.symm
          _ = γ.app (locAwayCat A (φ.1.hom X0))
                (puncturedAffinePlane.map (locAwayHom A (φ.1.hom X0)) φ) := by rw [hPtEq]
          _ = algebraMap A (Localization.Away (φ.1.hom X0)) (γ.app A φ) := hNatA
      · change (locAwayHom A (φ.1.hom X1)).hom
            ((GlobalSections.precomp puncturedPlaneOpen.incl
              (ospCounit affinePlaneRing p)).app A φ) =
          (locAwayHom A (φ.1.hom X1)).hom (γ.app A φ)
        rw [locAwayHom_hom, hLHS]
        have hUnit : IsUnit ((φ.1 ≫ locAwayHom A (φ.1.hom X1)).hom X1) := by
          rw [CommRingCat.hom_comp, RingHom.comp_apply, locAwayHom_hom]
          exact IsLocalization.Away.algebraMap_isUnit (φ.1.hom X1)
        let ψ : locAwayCat affinePlaneRing X1 ⟶ locAwayCat A (φ.1.hom X1) :=
          CommRingCat.ofHom (IsLocalization.Away.lift X1 hUnit)
        have hFac : locAwayHom affinePlaneRing X1 ≫ ψ = φ.1 ≫ locAwayHom A (φ.1.hom X1) := by
          apply CommRingCat.hom_ext
          refine RingHom.ext fun r ↦ ?_
          calc (locAwayHom affinePlaneRing X1 ≫ ψ).hom r
            _ = IsLocalization.Away.lift X1 hUnit (algebraMap _ (Localization.Away X1) r) := by
                rw [CommRingCat.hom_comp, RingHom.comp_apply, locAwayHom_hom]; rfl
            _ = (φ.1 ≫ locAwayHom A (φ.1.hom X1)).hom r := IsLocalization.Away.lift_eq X1 hUnit r
        have hNatA := γ.app_naturality (locAwayHom A (φ.1.hom X1)) φ
        rw [locAwayHom_hom] at hNatA
        have hNatR := γ.app_naturality ψ ⟨locAwayHom affinePlaneRing X1, hMem1⟩
        have hPtEq : puncturedAffinePlane.map (locAwayHom A (φ.1.hom X1)) φ =
            puncturedAffinePlane.map ψ ⟨locAwayHom affinePlaneRing X1, hMem1⟩ :=
          Subtype.ext hFac.symm
        calc algebraMap A (Localization.Away (φ.1.hom X1)) (φ.1.hom p)
          _ = (φ.1 ≫ locAwayHom A (φ.1.hom X1)).hom p := by
              rw [CommRingCat.hom_comp, RingHom.comp_apply, locAwayHom_hom]
          _ = ψ.hom (algebraMap _ (Localization.Away X1) p) :=
              (IsLocalization.Away.lift_eq (S := Localization.Away X1) X1 hUnit p).symm
          _ = ψ.hom b := by rw [hp1]
          _ = γ.app (locAwayCat A (φ.1.hom X1))
                (puncturedAffinePlane.map ψ ⟨locAwayHom affinePlaneRing X1, hMem1⟩) := hNatR.symm
          _ = γ.app (locAwayCat A (φ.1.hom X1))
                (puncturedAffinePlane.map (locAwayHom A (φ.1.hom X1)) φ) := by rw [hPtEq]
          _ = algebraMap A (Localization.Away (φ.1.hom X1)) (γ.app A φ) := hNatA
  exact RingEquiv.ofBijective (GlobalSections.precomp puncturedPlaneOpen.incl) hBij

/-- The punctured affine plane $\mathbb{A}^2_{\mathbb{Z}} \setminus \{0\}$ is not an affine
scheme, witnessing that `IsQcqsScheme` strictly extends `IsAffineZFunctor`. -/
theorem not_isAffineZFunctor_puncturedAffinePlane : ¬ IsAffineZFunctor puncturedAffinePlane := by
  rw [isAffineZFunctor_def]
  rintro ⟨S, ⟨e⟩⟩
  let eO : GlobalSections (spObj S) ≃+* GlobalSections puncturedAffinePlane :=
    RingEquiv.ofRingHom (GlobalSections.precomp e.hom) (GlobalSections.precomp e.inv)
      (by rw [← GlobalSections.precomp_comp, e.hom_inv_id, GlobalSections.precomp_id])
      (by rw [← GlobalSections.precomp_comp, e.inv_hom_id, GlobalSections.precomp_id])
  let σ : affinePlaneRing ≃+* S :=
    (ospCounitRingEquiv affinePlaneRing).trans
      (globalSectionsPuncturedPlaneEquiv.trans (eO.symm.trans (ospCounitRingEquiv S).symm))
  have hInclEq : puncturedPlaneOpen.incl =
      e.hom ≫ spFunctor.map σ.toCommRingCatIso.hom.op := by
    apply (homGlobalSectionsEquiv affinePlaneRing puncturedAffinePlane).symm.injective
    rw [homGlobalSectionsEquiv_symm_naturality_ring,
      homGlobalSectionsEquiv_symm_eq_precomp_ospCounit,
      homGlobalSectionsEquiv_symm_eq_precomp_ospCounit]
    refine RingHom.ext fun p ↦ GlobalSections.ext fun A x ↦ ?_
    have hσ : (GlobalSections.precomp e.hom) (ospCounit S (σ p)) =
        GlobalSections.precomp puncturedPlaneOpen.incl (ospCounit affinePlaneRing p) := by
      rw [← ospCounitRingEquiv_apply, ← ospCounitRingEquiv_apply]
      change eO (ospCounitRingEquiv S (σ p)) =
        globalSectionsPuncturedPlaneEquiv (ospCounitRingEquiv affinePlaneRing p)
      simp only [σ, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
    simpa [RingHom.comp_apply, RingEquiv.toCommRingCatIso] using
      (congrArg (fun γ : GlobalSections puncturedAffinePlane ↦ γ.app A x) hσ).symm
  let isoIncl : puncturedAffinePlane ≅ spObj affinePlaneRing :=
    e.trans (spFunctor.mapIso σ.toCommRingCatIso.op)
  have hIsoHom : isoIncl.hom = puncturedPlaneOpen.incl := hInclEq.symm
  let ev0 : affinePlaneRing ⟶ CommRingCat.of ℤ :=
    CommRingCat.ofHom (MvPolynomial.eval₂Hom (RingHom.id ℤ) (fun _ ↦ 0))
  let pt : puncturedAffinePlane.obj (CommRingCat.of ℤ) := isoIncl.inv.app (CommRingCat.of ℤ) ev0
  have hPtVal : pt.1 = ev0 := by
    have h := congrFun (congrArg (fun η : spObj affinePlaneRing ⟶ spObj affinePlaneRing ↦
      ⇑(η.app (CommRingCat.of ℤ))) isoIncl.inv_hom_id) ev0
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app,
      ConcreteCategory.id_apply, hIsoHom] at h
    exact (CompactOpen.incl_app puncturedPlaneOpen (CommRingCat.of ℤ) pt).symm.trans h
  have hTop : puncturedPlaneOpen.app (CommRingCat.of ℤ) ev0 = ⊤ := hPtVal ▸ pt.2
  have hBotTop : (⊥ : Ring.ZariskiLattice ℤ) = ⊤ := by
    have h0 : ev0.hom (MvPolynomial.X 0) = 0 := by simp [ev0]
    have h1 : ev0.hom (MvPolynomial.X 1) = 0 := by simp [ev0]
    simp [puncturedPlaneOpen, standardOpen_app, h0, h1] at hTop
  exact bot_ne_top hBotTop

end Papers.arxiv_2403_13088
