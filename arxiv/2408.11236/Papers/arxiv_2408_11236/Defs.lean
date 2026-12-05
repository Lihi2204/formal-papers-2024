module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. C. Rodríguez-Vallarte, G. Salgado, O. A.
   Sánchez-Valenzuela, "On extensions of Frobenius-K\"ahler and Sasakian Lie algebras",
   arXiv:2408.11236, https://arxiv.org/abs/2408.11236, DOI:
   https://doi.org/10.1142/s0219498827500939. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.CentralExtension.Extension
public import PaperLib.Algebra.Lie.Frobenius.Basic
public import PaperLib.Geometry.Complex.NondegenerateTorsion
public import PaperLib.Geometry.Contact.CompatibleMetric
public import PaperLib.Geometry.Lie.SymplecticLieAlgebra
public import TauCeti.Algebra.Lie.Extension.Basic
public import TauCeti.Algebra.Lie.SemiDirect.Basic
public import TauCeti.Geometry.Symplectic.CompatibleMetric
public import TauCeti.Geometry.Symplectic.ExistsCompatible

/-!
# Extensions of Frobenius-Kähler and Sasakian Lie Algebras: Basic Definitions

Shared canonical definitions and APIs for `arXiv:2408.11236` (§2.1, `main.tex:246-518`), built
directly on upstream `Mathlib`, `TauCeti`, and `PaperLib` carriers:
- one-dimensional central extensions `CentralExt` (`LieAlgebra.ofTwoCocycle`), derivation
  extensions `DerivExt` (`LieAlgebra.SemiDirectSum` via `LieDerivation.lineHom`), and Kač double
  extensions `DoubleExt`;
- Frobenius and contact Lie algebra constructions (`main.tex:300-377`), including contact central
  extensions and contact derivation extensions of Frobenius Lie algebras;
- metric and adapted-pair/triple formulations of almost Kähler, Kähler, Frobenius-Kähler, and
  Sasakian structures on real Lie algebras (`main.tex:379-518`, including Remark 2.1).

## Main declarations

- `Papers.arxiv_2408_11236.scalarTwoCocycle`, `CentralExt`, `centralInl`, `centralGen`,
  `centralDual`, `DerivExt`, `derivInl`, `derivGen`, `derivDual`, `DoubleExt`.
- `Papers.arxiv_2408_11236.dOneForm`, `IsContactLieForm`, `reebVec`,
  `isContactLieForm_centralExt_of_isFrobeniusFunctional`, `contactDerivForm`,
  `isContactLieForm_contactDerivForm`.
- `Papers.arxiv_2408_11236.AlmostKahlerMetricStructure`, `KahlerMetricStructure`,
  `AlmostKahlerStructure`, `KahlerStructure`, `FrobeniusKahlerStructure`.
- `Papers.arxiv_2408_11236.SasakianMetricStructure`, `SasakianStructure`,
  `SasakianStructure.lie_ξ_φ`, `exists_adapted_metric_almostContact`.

## Source correspondence

- `main.tex:248-297`: central extensions, derivation extensions, and double extensions.
- `main.tex:300-377`: Kirillov form, Frobenius and contact Lie algebras, and constructions (1)–(2).
- `main.tex:379-431`: Kähler, Hermitian, complex, and almost Kähler structures.
- `main.tex:433-518`: Sasakian structures and Remark 2.1 adapted-metric bridges.
- `main.tex:1167-1172`: Frobenius-Kähler Lie algebras.

## Formalization Notes

In Remark 2.1 (`main.tex:485-518`), removing the positive-definite metric $g$ from $(g, J, \omega)$
and $(g, \xi, \alpha, \Phi)$ yields symplectic-complex (`KahlerStructure`) and contact-normal
(`SasakianStructure`) structures whose induced symmetric bilinear forms are nondegenerate in general
and positive-definite (`KahlerMetricStructure` / `SasakianMetricStructure`) precisely under taming.
Both levels and their exact equivalence under taming are formalized here.
-/

public section

namespace Papers.arxiv_2408_11236

open LieAlgebra LieModule.Cohomology LinearMap TauCeti
open LinearMap (BilinForm)
open Module (Dual finrank)

-- Scalars act as a 1D abelian Lie algebra in `DerivExt D = L ⋊⁅D.lineHom⁆ R`.
attribute [scoped instance 100] LieRing.ofAssociativeRing

/-! ### 1. Central, Derivation, and Double Extensions (`main.tex:248-297`) -/

section Extensions

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Bundle an alternating scalar Lie $2$-cocycle `θ : BilinForm R L` into a Chevalley-Eilenberg
`twoCocycle R L (TrivialLieModule R L R)` (`main.tex:249-258`). -/
def scalarTwoCocycle (θ : BilinForm R L) (hAlt : θ.IsAlt) (hCoc : θ.IsLieTwoCocycle) :
    twoCocycle R L (TrivialLieModule R L R) :=
  ⟨⟨θ.compr₂ (TrivialLieModule.equiv R L R).symm.toLinearMap, fun x ↦ by
      change (TrivialLieModule.equiv R L R).symm (θ x x) = 0
      rw [hAlt x, map_zero]⟩, by
    rw [mem_twoCocycle_iff_of_trivial]
    intro x y z
    apply (TrivialLieModule.equiv R L R).injective
    rw [map_add]
    change (TrivialLieModule.equiv R L R) ((TrivialLieModule.equiv R L R).symm (θ x ⁅y, z⁆)) =
      (TrivialLieModule.equiv R L R) ((TrivialLieModule.equiv R L R).symm (θ ⁅x, y⁆ z)) +
        (TrivialLieModule.equiv R L R) ((TrivialLieModule.equiv R L R).symm (θ y ⁅x, z⁆))
    simp only [LinearEquiv.apply_symm_apply]
    have h := BilinForm.isLieTwoCocycle_iff.mp hCoc x y z
    have hxy : θ x ⁅y, z⁆ = -θ ⁅y, z⁆ x := (hAlt.neg_eq ⁅y, z⁆ x).symm
    have hyx : θ y ⁅x, z⁆ = θ ⁅z, x⁆ y := by
      rw [← lie_skew x z, map_neg, ← hAlt.neg_eq ⁅z, x⁆ y, neg_neg]
    rw [hxy, hyx]
    exact neg_eq_iff_add_eq_zero.mpr (by rw [← h]; abel)⟩

/-- Evaluating `scalarTwoCocycle θ hAlt hCoc` in `R` via `TrivialLieModule.equiv` recovers `θ`. -/
@[simp]
theorem equiv_scalarTwoCocycle_apply (θ : BilinForm R L) (hAlt : θ.IsAlt)
    (hCoc : θ.IsLieTwoCocycle) (x y : L) :
    TrivialLieModule.equiv R L R
        ((scalarTwoCocycle θ hAlt hCoc : twoCochain R L (TrivialLieModule R L R)) x y) =
      θ x y := by
  exact (TrivialLieModule.equiv R L R).apply_symm_apply (θ x y)

/-- One-dimensional central extension $\mathfrak{g}_c = \mathfrak{g} \oplus \langle z \rangle$ of
`L` by `c : twoCocycle R L (TrivialLieModule R L R)` (`main.tex:251-256`), as a type abbreviation
for the canonical carrier `LieAlgebra.ofTwoCocycle c`. -/
abbrev CentralExt (c : twoCocycle R L (TrivialLieModule R L R)) : Type _ :=
  ofTwoCocycle c

/-- Canonical linear section `x ↦ (x, 0)` embedding `L` into `CentralExt c`. -/
def centralInl (c : twoCocycle R L (TrivialLieModule R L R)) : L →ₗ[R] CentralExt c :=
  (ofProdLinearEquiv c).comp (LinearMap.inl R L (TrivialLieModule R L R))

/-- Unfolding lemma for `centralInl`. -/
theorem centralInl_def (c : twoCocycle R L (TrivialLieModule R L R)) (x : L) :
    centralInl c x = ofProd c (x, 0) := by
  simp [centralInl]

/-- Canonical central generator $z = (0, 1) \in \mathfrak{g}_c$ (`main.tex:251-256`). -/
def centralGen (c : twoCocycle R L (TrivialLieModule R L R)) : CentralExt c :=
  ofTwoCocycle.centralElement c

/-- Unfolding lemma for `centralGen`. -/
theorem centralGen_def (c : twoCocycle R L (TrivialLieModule R L R)) :
    centralGen c = ofTwoCocycle.centralElement c := by
  rfl

/-- Coordinate functional $z^* \in \mathfrak{g}_c^*$ vanishing on `centralInl c` and sending
`centralGen c` to `1` (`main.tex:359-364`). -/
def centralDual (c : twoCocycle R L (TrivialLieModule R L R)) : Dual R (CentralExt c) :=
  (TrivialLieModule.equiv R L R).toLinearMap.comp
    ((LinearMap.snd R L (TrivialLieModule R L R)).comp (ofProdLinearEquiv c).symm.toLinearMap)

/-- Unfolding lemma for `centralDual`. -/
theorem centralDual_def (c : twoCocycle R L (TrivialLieModule R L R)) (v : CentralExt c) :
    centralDual c v = TrivialLieModule.equiv R L R ((ofProd c).symm v).2 := by
  simp [centralDual]

@[simp]
theorem symm_ofProd_centralInl_fst (c : twoCocycle R L (TrivialLieModule R L R)) (x : L) :
    ((ofProd c).symm (centralInl c x)).1 = x := by
  simp [centralInl_def]

/-- `ofTwoCocycle.proj c` is a left inverse to `centralInl c`. -/
theorem proj_centralInl (c : twoCocycle R L (TrivialLieModule R L R)) (x : L) :
    ofTwoCocycle.proj c (centralInl c x) = x := by
  simp [ofTwoCocycle.proj_apply]

@[simp]
theorem symm_ofProd_centralGen_fst (c : twoCocycle R L (TrivialLieModule R L R)) :
    ((ofProd c).symm (centralGen c)).1 = 0 := by
  simp [centralGen_def]

/-- `centralGen c` lies in the kernel of `ofTwoCocycle.proj c`. -/
theorem proj_centralGen (c : twoCocycle R L (TrivialLieModule R L R)) :
    ofTwoCocycle.proj c (centralGen c) = 0 := by
  simp [ofTwoCocycle.proj_apply]

@[simp]
theorem centralDual_centralInl (c : twoCocycle R L (TrivialLieModule R L R)) (x : L) :
    centralDual c (centralInl c x) = 0 := by
  simp [centralDual_def, centralInl_def]

@[simp]
theorem centralDual_centralGen (c : twoCocycle R L (TrivialLieModule R L R)) :
    centralDual c (centralGen c) = 1 := by
  simp [centralDual_def, centralGen_def]

/-- Every element of `CentralExt c` decomposes uniquely as `centralInl c x + s • centralGen c`. -/
theorem centralExt_decomp (c : twoCocycle R L (TrivialLieModule R L R)) (v : CentralExt c) :
    v = centralInl c (ofTwoCocycle.proj c v) + centralDual c v • centralGen c := by
  simpa [centralInl_def, centralGen_def, centralDual_def, ofTwoCocycle.proj_apply] using
    ((ofProd c).apply_symm_apply v).symm.trans
      (ofTwoCocycle.ofProd_eq_add_smul_centralElement c ((ofProd c).symm v).1
        ((ofProd c).symm v).2)

/-- Two elements of `CentralExt c` agree iff their `proj` and `centralDual` coordinates agree. -/
theorem centralExt_ext {c : twoCocycle R L (TrivialLieModule R L R)} {u v : CentralExt c}
    (hp : ofTwoCocycle.proj c u = ofTwoCocycle.proj c v)
    (hd : centralDual c u = centralDual c v) : u = v := by
  rw [centralExt_decomp c u, centralExt_decomp c v, hp, hd]

/-- Linear maps out of `CentralExt c` are equal if they agree on `centralInl` and `centralGen`. -/
theorem centralExt_hom_ext {N : Type*} [AddCommGroup N] [Module R N]
    {c : twoCocycle R L (TrivialLieModule R L R)} {f g : CentralExt c →ₗ[R] N}
    (hinl : ∀ x : L, f (centralInl c x) = g (centralInl c x))
    (hgen : f (centralGen c) = g (centralGen c)) : f = g := by
  ext v
  rw [centralExt_decomp c v, map_add, map_add, map_smul, map_smul, hinl, hgen]

/-- Lie bracket of two embedded elements in `CentralExt c` (`main.tex:255`):
`[x, y]_c = [x, y]_L + c(x, y) z`. -/
@[simp]
theorem lie_centralInl (c : twoCocycle R L (TrivialLieModule R L R)) (x y : L) :
    ⁅centralInl c x, centralInl c y⁆ =
      centralInl c ⁅x, y⁆ +
        TrivialLieModule.equiv R L R ((c : twoCochain R L (TrivialLieModule R L R)) x y) •
          centralGen c := by
  rw [centralInl_def, centralInl_def, centralInl_def, centralGen_def, bracket_ofTwoCocycle]
  simp only [Equiv.symm_apply_apply, trivial_lie_zero, sub_zero, add_zero]
  exact ofTwoCocycle.ofProd_eq_add_smul_centralElement c ⁅x, y⁆
    ((c : twoCochain R L (TrivialLieModule R L R)) x y)

/-- Lie bracket on `CentralExt (scalarTwoCocycle θ hAlt hCoc)` (`main.tex:255`). -/
theorem lie_centralInl_scalar (θ : BilinForm R L) (hAlt : θ.IsAlt) (hCoc : θ.IsLieTwoCocycle)
    (x y : L) :
    ⁅centralInl (scalarTwoCocycle θ hAlt hCoc) x, centralInl (scalarTwoCocycle θ hAlt hCoc) y⁆ =
      centralInl (scalarTwoCocycle θ hAlt hCoc) ⁅x, y⁆ +
        θ x y • centralGen (scalarTwoCocycle θ hAlt hCoc) := by
  rw [lie_centralInl, equiv_scalarTwoCocycle_apply]

/-- `centralGen c` commutes with every element on the right (`main.tex:256`). -/
@[simp]
theorem lie_centralGen_right (c : twoCocycle R L (TrivialLieModule R L R)) (v : CentralExt c) :
    ⁅v, centralGen c⁆ = 0 :=
  (LieModule.mem_maxTrivSubmodule R _ _ _).mp (ofTwoCocycle.centralElement_mem_center c) v

/-- `centralGen c` commutes with every element on the left (`main.tex:256`). -/
@[simp]
theorem lie_centralGen_left (c : twoCocycle R L (TrivialLieModule R L R)) (v : CentralExt c) :
    ⁅centralGen c, v⁆ = 0 := by
  rw [← lie_skew, lie_centralGen_right, neg_zero]

/-- `centralGen c` lies in the Lie center of `CentralExt c`. -/
theorem centralGen_mem_center (c : twoCocycle R L (TrivialLieModule R L R)) :
    centralGen c ∈ center R (CentralExt c) :=
  ofTwoCocycle.centralElement_mem_center c

/-- Injectivity of `centralInl c`. -/
theorem centralInl_injective (c : twoCocycle R L (TrivialLieModule R L R)) :
    Function.Injective (centralInl c) :=
  Function.LeftInverse.injective (proj_centralInl c)

/-- Chevalley-Eilenberg second-cohomology classification of section-equivalent central extensions
(`main.tex:260-262`, citing Chevalley-Eilenberg [8]). -/
theorem centralExt_equiv_iff_secondCohomology_eq
    (c₁ c₂ : twoCocycle R L (TrivialLieModule R L R)) :
    (∃ (f : oneCochain R L (TrivialLieModule R L R)) (Φ : CentralExt c₂ ≃ₗ⁅R⁆ CentralExt c₁),
        ∀ (x : L) (m : TrivialLieModule R L R), Φ (ofProd c₂ (x, m)) = ofProd c₁ (x, m + f x)) ↔
      secondCohomologyMk R L (TrivialLieModule R L R) c₁ =
        secondCohomologyMk R L (TrivialLieModule R L R) c₂ :=
  (secondCohomologyMk_eq_iff_exists_sectionChange c₁ c₂).symm

/-- Extension $\mathfrak{g}(D) = \langle D \rangle \ltimes \mathfrak{g}$ of a Lie algebra `L` by a
single derivation `D : LieDerivation R L L` (`main.tex:265-275`), realized on the canonical
semidirect sum `L ⋊⁅D.lineHom⁆ R`. -/
abbrev DerivExt (D : LieDerivation R L L) : Type _ :=
  L ⋊⁅D.lineHom⁆ R

/-- Canonical Lie-ideal inclusion $\mathfrak{g} \hookrightarrow \mathfrak{g}(D)$. -/
def derivInl (D : LieDerivation R L L) : L →ₗ⁅R⁆ DerivExt D :=
  SemiDirectSum.inl D.lineHom

/-- Unfolding lemma for `derivInl`. -/
theorem derivInl_def (D : LieDerivation R L L) (x : L) :
    derivInl D x = SemiDirectSum.inl D.lineHom x := by
  rfl

/-- Canonical generator $D \in \mathfrak{g}(D)$ acting on `L` by `D` (`main.tex:268-278`). -/
def derivGen (D : LieDerivation R L L) : DerivExt D :=
  SemiDirectSum.inr D.lineHom (1 : R)

/-- Unfolding lemma for `derivGen`. -/
theorem derivGen_def (D : LieDerivation R L L) :
    derivGen D = SemiDirectSum.inr D.lineHom (1 : R) := by
  rfl

/-- Coordinate functional $D^* \in \mathfrak{g}(D)^*$ vanishing on `L` and sending `derivGen D`
to `1` (`main.tex:362-364, 371`). -/
def derivDual (D : LieDerivation R L L) : Dual R (DerivExt D) :=
  (SemiDirectSum.projr D.lineHom).toLinearMap

/-- Unfolding lemma for `derivDual`. -/
theorem derivDual_def (D : LieDerivation R L L) :
    derivDual D = (SemiDirectSum.projr D.lineHom).toLinearMap := by
  rfl

/-- Linear projection $\mathfrak{g}(D) \to \mathfrak{g}$ onto the base Lie algebra `L`. -/
def derivProj (D : LieDerivation R L L) : DerivExt D →ₗ[R] L :=
  SemiDirectSum.projl D.lineHom

/-- Unfolding lemma for `derivProj`. -/
theorem derivProj_def (D : LieDerivation R L L) :
    derivProj D = SemiDirectSum.projl D.lineHom := by
  rfl

@[simp]
theorem derivProj_derivInl (D : LieDerivation R L L) (x : L) :
    derivProj D (derivInl D x) = x := by
  simp [derivProj_def, derivInl_def]

@[simp]
theorem derivProj_derivGen (D : LieDerivation R L L) :
    derivProj D (derivGen D) = 0 := by
  simp [derivProj_def, derivGen_def]

@[simp]
theorem derivDual_derivInl (D : LieDerivation R L L) (x : L) :
    derivDual D (derivInl D x) = 0 := by
  simp [derivDual_def, derivInl_def]

@[simp]
theorem derivDual_derivGen (D : LieDerivation R L L) :
    derivDual D (derivGen D) = 1 := by
  simp [derivDual_def, derivGen_def]

/-- Every element of `DerivExt D` decomposes as `derivInl D x + s • derivGen D`. -/
theorem derivExt_decomp (D : LieDerivation R L L) (v : DerivExt D) :
    v = derivInl D (derivProj D v) + derivDual D v • derivGen D := by
  rcases v with ⟨x, s⟩
  ext <;> simp [derivInl_def, derivGen_def, derivProj_def, derivDual_def,
    SemiDirectSum.inl_eq_mk, SemiDirectSum.inr_eq_mk, SemiDirectSum.smul_eq_mk,
    SemiDirectSum.add_eq_mk, SemiDirectSum.projl_mk, SemiDirectSum.projr_mk]

/-- Two elements of `DerivExt D` are equal iff their `derivProj` and `derivDual` parts agree. -/
theorem derivExt_ext {D : LieDerivation R L L} {u v : DerivExt D}
    (hp : derivProj D u = derivProj D v) (hd : derivDual D u = derivDual D v) : u = v := by
  rw [derivExt_decomp D u, derivExt_decomp D v, hp, hd]

/-- Linear maps out of `DerivExt D` are equal if they agree on `derivInl D` and `derivGen D`. -/
theorem derivExt_hom_ext {N : Type*} [AddCommGroup N] [Module R N] {D : LieDerivation R L L}
    {f g : DerivExt D →ₗ[R] N} (hinl : ∀ x : L, f (derivInl D x) = g (derivInl D x))
    (hgen : f (derivGen D) = g (derivGen D)) : f = g := by
  ext v
  rw [derivExt_decomp D v, map_add, map_add, map_smul, map_smul, hinl, hgen]

/-- Defining bracket `[D, x]_{g(D)} = D(x)` (`main.tex:269, 276-278`). -/
theorem lie_derivGen_derivInl (D : LieDerivation R L L) (x : L) :
    ⁅derivGen D, derivInl D x⁆ = derivInl D (D x) :=
  D.lie_inr_lineHom_one_inl x

/-- Skew-symmetric bracket `[x, D]_{g(D)} = -D(x)` (`main.tex:269`). -/
theorem lie_derivInl_derivGen (D : LieDerivation R L L) (x : L) :
    ⁅derivInl D x, derivGen D⁆ = -derivInl D (D x) := by
  rw [← lie_skew, lie_derivGen_derivInl]

/-- Restricting the bracket of `DerivExt D` to `L` coincides with the bracket on `L`
(`main.tex:270-271`). -/
theorem lie_derivInl_derivInl (D : LieDerivation R L L) (x y : L) :
    ⁅derivInl D x, derivInl D y⁆ = derivInl D ⁅x, y⁆ :=
  ((derivInl D).map_lie x y).symm

/-- Self-bracket of `derivGen D` vanishes. -/
theorem lie_derivGen_self (D : LieDerivation R L L) :
    ⁅derivGen D, derivGen D⁆ = 0 :=
  lie_self _

/-- Every commutator in `DerivExt D` lies in the kernel of `derivDual D` (since `DerivExt D / L`
is one-dimensional abelian). -/
theorem derivDual_lie (D : LieDerivation R L L) (u v : DerivExt D) :
    derivDual D ⁅u, v⁆ = 0 := by
  change SemiDirectSum.projr D.lineHom ⁅u, v⁆ = 0
  rw [(SemiDirectSum.projr D.lineHom).map_lie]
  simp [Ring.lie_def, mul_comm]

/-- Injectivity of `derivInl D`. -/
theorem derivInl_injective (D : LieDerivation R L L) :
    Function.Injective (derivInl D) :=
  fun _ _ h ↦ SemiDirectSum.inl_injective D.lineHom h

/-- Unique element in the adjoined derivation line $\langle D \rangle \subset \mathfrak{g}(D)$
inducing `D` via `ad` (`main.tex:275-278`), provided `D ≠ 0` on a torsion-free module. -/
theorem existsUnique_mem_inr_ad_eq [IsCancelMulZero R] [Module.IsTorsionFree R L]
    {D : LieDerivation R L L} (hD : D ≠ 0) :
    ∃! z : DerivExt D, derivProj D z = 0 ∧ ∀ x : L, ⁅z, derivInl D x⁆ = derivInl D (D x) := by
  refine ⟨derivGen D, ⟨derivProj_derivGen D, lie_derivGen_derivInl D⟩, ?_⟩
  rintro z ⟨hz0, hz⟩
  have hzd : z = derivDual D z • derivGen D := by
    have h := derivExt_decomp D z
    rwa [hz0, map_zero, zero_add] at h
  obtain ⟨x, hx⟩ : ∃ x : L, D x ≠ 0 := by
    by_contra h
    push Not at h
    exact hD (LieDerivation.ext h)
  have h1 := hz x
  rw [hzd, smul_lie, lie_derivGen_derivInl, ← map_smul (derivInl D)] at h1
  have h2 : derivDual D z • D x = (1 : R) • D x := by
    rw [one_smul]
    exact derivInl_injective D h1
  have h3 : (derivDual D z - 1) • D x = 0 := by
    rw [sub_smul, h2, sub_self]
  rcases smul_eq_zero.mp h3 with hs | hdx
  · rw [hzd, sub_eq_zero.mp hs, one_smul]
  · exact absurd hdx hx

/-- Kač double extension $\mathfrak{g}(D, c) = \langle D \rangle \ltimes \mathfrak{g}_c$ of `L` by
a central $2$-cocycle `c` and a derivation `D` of `CentralExt c` (`main.tex:281-297`). -/
abbrev DoubleExt (c : twoCocycle R L (TrivialLieModule R L R))
    (D : LieDerivation R (CentralExt c) (CentralExt c)) : Type _ :=
  DerivExt D

/-- Extend a linear functional `α : Dual R L` to `CentralExt c` by vanishing on `centralGen c`
(`main.tex:362-364`). -/
def liftDualCentral (c : twoCocycle R L (TrivialLieModule R L R)) (α : Dual R L) :
    Dual R (CentralExt c) :=
  α.comp (ofTwoCocycle.proj c).toLinearMap

@[simp]
theorem liftDualCentral_centralInl (c : twoCocycle R L (TrivialLieModule R L R))
    (α : Dual R L) (x : L) :
    liftDualCentral c α (centralInl c x) = α x := by
  change α (ofTwoCocycle.proj c (centralInl c x)) = α x
  rw [proj_centralInl]

@[simp]
theorem liftDualCentral_centralGen (c : twoCocycle R L (TrivialLieModule R L R)) (α : Dual R L) :
    liftDualCentral c α (centralGen c) = 0 := by
  change α (ofTwoCocycle.proj c (centralGen c)) = 0
  rw [proj_centralGen, map_zero]

/-- Extend a linear functional `α : Dual R L` to `DerivExt D` by vanishing on `derivGen D`
(`main.tex:371, 701, 1198, 1263`). -/
def liftDualDeriv (D : LieDerivation R L L) (α : Dual R L) : Dual R (DerivExt D) :=
  α.comp (derivProj D)

@[simp]
theorem liftDualDeriv_derivInl (D : LieDerivation R L L) (α : Dual R L) (x : L) :
    liftDualDeriv D α (derivInl D x) = α x := by
  simp [liftDualDeriv]

@[simp]
theorem liftDualDeriv_derivGen (D : LieDerivation R L L) (α : Dual R L) :
    liftDualDeriv D α (derivGen D) = 0 := by
  simp [liftDualDeriv]

end Extensions

section ExtensionFinrank

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

/-- Linear equivalence `(L × K) ≃ₗ[K] CentralExt c` for dimension computations. -/
def centralExtLinearEquiv (c : twoCocycle K L (TrivialLieModule K L K)) :
    (L × K) ≃ₗ[K] CentralExt c :=
  (LinearEquiv.refl K L).prodCongr (TrivialLieModule.equiv K L K).symm ≪≫ₗ ofProdLinearEquiv c

/-- `finrank K (CentralExt c) = finrank K L + 1`. -/
theorem finrank_centralExt (c : twoCocycle K L (TrivialLieModule K L K)) :
    finrank K (CentralExt c) = finrank K L + 1 := by
  rw [← (centralExtLinearEquiv c).finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- `finrank K (DerivExt D) = finrank K L + 1`. -/
theorem finrank_derivExt (D : LieDerivation K L L) :
    finrank K (DerivExt D) = finrank K L + 1 := by
  rw [(SemiDirectSum.toProdl D.lineHom).finrank_eq, Module.finrank_prod, Module.finrank_self]

end ExtensionFinrank

/-! ### 2. Exterior Derivative, Frobenius & Contact Constructions (`main.tex:300-377`) -/

section FrobeniusAndContact

/-- Chevalley-Eilenberg exterior derivative $d\alpha(x, y) = -\alpha([x, y])$ of a $1$-form
`α : Dual R L` (`main.tex:322, 1417`), alias for `LinearMap.BilinForm.lieTwoCoboundary α`. -/
def dOneForm {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (α : Dual R L) :
    BilinForm R L :=
  BilinForm.lieTwoCoboundary α

/-- Unfolding lemma for `dOneForm`. -/
theorem dOneForm_def {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (α : Dual R L) :
    dOneForm α = BilinForm.lieTwoCoboundary α := by
  rfl

@[simp]
theorem dOneForm_apply {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (α : Dual R L)
    (x y : L) : dOneForm α x y = -α ⁅x, y⁆ := by
  rfl

/-- Identity $-d\varphi = B_\varphi$ relating `dOneForm` and `kirillovForm` (`main.tex:322`). -/
theorem neg_dOneForm_eq_kirillovForm {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (α : Dual R L) : -dOneForm α = α.kirillovForm := by
  ext x y
  simp [dOneForm_apply, Dual.kirillovForm_apply]

/-- `dOneForm α` is alternating. -/
theorem isAlt_dOneForm {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (α : Dual R L) :
    (dOneForm α).IsAlt :=
  BilinForm.isAlt_lieTwoCoboundary α

/-- `dOneForm α` is closed ($d(d\alpha) = 0$). -/
theorem isLieTwoCocycle_dOneForm {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (α : Dual R L) : (dOneForm α).IsLieTwoCocycle :=
  BilinForm.isLieTwoCocycle_lieTwoCoboundary α

/-- Negating a Lie $2$-cocycle preserves `IsLieTwoCocycle`. -/
theorem isLieTwoCocycle_neg {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {ω : BilinForm R L} (hω : ω.IsLieTwoCocycle) : (-ω).IsLieTwoCocycle := by
  rw [BilinForm.isLieTwoCocycle_iff] at hω ⊢
  intro x y z
  simp only [LinearMap.neg_apply]
  have h := hω x y z
  rw [← neg_add, ← neg_add, h, neg_zero]

/-- Every Kirillov form `α.kirillovForm` is a scalar Lie $2$-cocycle (`B_α = -dα`). -/
theorem isLieTwoCocycle_kirillovForm {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (α : Dual R L) : α.kirillovForm.IsLieTwoCocycle := by
  rw [← neg_dOneForm_eq_kirillovForm]
  exact isLieTwoCocycle_neg (isLieTwoCocycle_dOneForm α)

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- A linear form `α : Dual K L` is a **contact structure** on a Lie algebra `L`
(`main.tex:332-346`) if `α` is a contact covector with respect to its Kirillov form
`α.kirillovForm` (equivalently `dOneForm α`). -/
def IsContactLieForm (α : Dual K L) : Prop :=
  α.IsContact α.kirillovForm

/-- Unfolding lemma for `IsContactLieForm`. -/
theorem isContactLieForm_def (α : Dual K L) :
    IsContactLieForm α ↔ α.IsContact α.kirillovForm := by
  rfl

/-- Characterization of `IsContactLieForm` in terms of `dOneForm α`. -/
theorem isContactLieForm_iff_dOneForm (α : Dual K L) :
    IsContactLieForm α ↔ α.IsContact (dOneForm α) := by
  rw [isContactLieForm_def, ← neg_dOneForm_eq_kirillovForm,
    show -dOneForm α = (-1 : K) • dOneForm α by simp]
  exact Dual.isContact_smul_bilinForm_iff (neg_ne_zero.mpr one_ne_zero)

/-- Pointwise kernel characterization of `IsContactLieForm` (`main.tex:337-342`). -/
theorem isContactLieForm_iff (α : Dual K L) :
    IsContactLieForm α ↔
      α ≠ 0 ∧ ∀ v, α v = 0 → (∀ w, α w = 0 → α ⁅v, w⁆ = 0) → v = 0 := by
  rw [isContactLieForm_def, Dual.isContact_iff_of_isRefl α.isAlt_kirillovForm.isRefl]
  simp [Dual.kirillovForm_apply]

/-- The **Reeb vector** $\xi \in \mathfrak{g}$ associated to a contact $1$-form `α`
(`main.tex:338-342`), defined via `Module.Dual.reebVector α α.kirillovForm`. -/
noncomputable def reebVec (α : Dual K L) : L :=
  α.reebVector α.kirillovForm

/-- Unfolding lemma for `reebVec`. -/
theorem reebVec_def (α : Dual K L) : reebVec α = α.reebVector α.kirillovForm := by
  rfl

/-- On a finite-dimensional contact Lie algebra, `α (reebVec α) = 1` (`main.tex:339`). -/
@[simp]
theorem IsContactLieForm.apply_reebVec [FiniteDimensional K L] {α : Dual K L}
    (hα : IsContactLieForm α) : α (reebVec α) = 1 :=
  Dual.IsContact.apply_reebVector hα

/-- On a finite-dimensional contact Lie algebra, `reebVec α ∈ Rad(B_α)` (`main.tex:340`). -/
@[simp]
theorem IsContactLieForm.lie_reebVec_left [FiniteDimensional K L] {α : Dual K L}
    (hα : IsContactLieForm α) (w : L) : α ⁅reebVec α, w⁆ = 0 := by
  simpa [reebVec_def, Dual.kirillovForm_apply] using
    Dual.IsContact.apply_reebVector_left α.isAlt_kirillovForm hα w

/-- Right bracket vanishing `α ⁅w, reebVec α⁆ = 0`. -/
@[simp]
theorem IsContactLieForm.lie_reebVec_right [FiniteDimensional K L] {α : Dual K L}
    (hα : IsContactLieForm α) (w : L) : α ⁅w, reebVec α⁆ = 0 := by
  simpa [reebVec_def, Dual.kirillovForm_apply] using
    Dual.IsContact.apply_reebVector_right α.isAlt_kirillovForm hα w

/-- Uniqueness characterization of `reebVec α` (`main.tex:339-342`). -/
theorem IsContactLieForm.eq_reebVec_iff [FiniteDimensional K L] {α : Dual K L}
    (hα : IsContactLieForm α) {r : L} :
    r = reebVec α ↔ α r = 1 ∧ ∀ w : L, α ⁅r, w⁆ = 0 := by
  rw [reebVec_def, Dual.IsContact.eq_reebVector_iff_of_isAlt α.isAlt_kirillovForm hα]
  simp [LinearMap.ext_iff, Dual.kirillovForm_apply]

/-- Radical identity $\mathrm{Rad}(B_\alpha) = \langle \xi \rangle$ (`main.tex:340-342`). -/
theorem IsContactLieForm.ker_kirillovForm_eq_span [FiniteDimensional K L] {α : Dual K L}
    (hα : IsContactLieForm α) :
    LinearMap.ker α.kirillovForm = K ∙ reebVec α :=
  Dual.IsContact.ker_eq_span_reebVector α.isAlt_kirillovForm hα

/-- Every finite-dimensional contact Lie algebra has odd dimension (`main.tex:333`). -/
theorem IsContactLieForm.odd_finrank [FiniteDimensional K L] {α : Dual K L}
    (hα : IsContactLieForm α) : Odd (finrank K L) :=
  Dual.IsContact.odd_finrank α.isAlt_kirillovForm hα

/-- **Frobenius-to-contact construction (1)** (`main.tex:354-360`): the central extension of a
Frobenius Lie algebra `(L, φ)` by the exact symplectic $2$-cocycle $\omega = -d\varphi$ is a
contact Lie algebra with contact $1$-form `centralDual` and Reeb vector `centralGen`. -/
theorem isContactLieForm_centralExt_of_isFrobeniusFunctional {φ : Dual K L}
    (hφ : IsFrobeniusFunctional φ) :
    let c := scalarTwoCocycle φ.kirillovForm φ.isAlt_kirillovForm (isLieTwoCocycle_kirillovForm φ)
    IsContactLieForm (centralDual c) ∧
      ∀ v : CentralExt c, centralDual c ⁅centralGen c, v⁆ = 0 := by
  intro c
  refine ⟨(isContactLieForm_iff (centralDual c)).mpr ⟨?_, ?_⟩, fun v ↦ by simp⟩
  · intro h0
    have h1 : centralDual c (centralGen c) = 0 := by rw [h0]; rfl
    exact one_ne_zero ((centralDual_centralGen c).symm.trans h1)
  · intro v hv hvw
    have hv_eq : v = centralInl c (ofTwoCocycle.proj c v) := by
      have h := centralExt_decomp c v
      rwa [hv, zero_smul, add_zero] at h
    have hker : ofTwoCocycle.proj c v ∈ LinearMap.ker φ.kirillovForm := by
      rw [LinearMap.mem_ker]
      ext w
      simp only [LinearMap.zero_apply]
      have hw0 : centralDual c (centralInl c w) = 0 := centralDual_centralInl c w
      have hbr := hvw (centralInl c w) hw0
      rw [hv_eq, lie_centralInl, map_add, centralDual_centralInl,
        map_smul, centralDual_centralGen, smul_eq_mul, mul_one, zero_add] at hbr
      exact (equiv_scalarTwoCocycle_apply φ.kirillovForm φ.isAlt_kirillovForm
        (isLieTwoCocycle_kirillovForm φ) (ofTwoCocycle.proj c v) w).symm.trans hbr
    rw [hφ.ker_eq_bot, Submodule.mem_bot] at hker
    rw [hv_eq, hker, map_zero]

/-- Contact $1$-form $\alpha = \varphi + \lambda D^* \in \mathfrak{g}(D)^*$ on the derivation
extension of `(L, φ)` (`main.tex:370-372`). -/
def contactDerivForm (D : LieDerivation K L L) (φ : Dual K L) (lam : K) : Dual K (DerivExt D) :=
  liftDualDeriv D φ + lam • derivDual D

@[simp]
theorem contactDerivForm_derivInl (D : LieDerivation K L L) (φ : Dual K L) (lam : K) (x : L) :
    contactDerivForm D φ lam (derivInl D x) = φ x := by
  simp [contactDerivForm]

@[simp]
theorem contactDerivForm_derivGen (D : LieDerivation K L L) (φ : Dual K L) (lam : K) :
    contactDerivForm D φ lam (derivGen D) = lam := by
  simp [contactDerivForm]

/-- **Frobenius-to-contact construction (2)** (`main.tex:367-376`, citing [3]): if `(L, φ)` is a
Frobenius Lie algebra and `D : LieDerivation K L L` satisfies `φ ∘ D = φ`, then for every nonzero
scalar `lam ≠ 0`, `(DerivExt D, contactDerivForm D φ lam)` is a contact Lie algebra with Reeb
vector `lam⁻¹ • (-derivInl D (principalElement hφ) + derivGen D)`. -/
theorem isContactLieForm_contactDerivForm {φ : Dual K L} (hφ : IsFrobeniusFunctional φ)
    {D : LieDerivation K L L} (hD : φ.comp D.toLinearMap = φ) {lam : K} (hlam : lam ≠ 0) :
    IsContactLieForm (contactDerivForm D φ lam) ∧
      contactDerivForm D φ lam (lam⁻¹ • (-derivInl D (principalElement hφ) + derivGen D)) = 1 ∧
      ∀ w : DerivExt D,
        contactDerivForm D φ lam
          ⁅lam⁻¹ • (-derivInl D (principalElement hφ) + derivGen D), w⁆ = 0 := by
  set α := contactDerivForm D φ lam
  have hD_apply : ∀ x : L, φ (D x) = φ x := fun x ↦ LinearMap.congr_fun hD x
  have hbr : ∀ x y : L, ∀ s t : K,
      α ⁅derivInl D x + s • derivGen D, derivInl D y + t • derivGen D⁆ =
        φ ⁅x, y⁆ + s * φ y - t * φ x := by
    intro x y s t
    dsimp only [α]
    rw [contactDerivForm, LinearMap.add_apply, LinearMap.smul_apply, derivDual_lie, smul_zero,
      add_zero]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_derivInl_derivInl, lie_derivGen_derivInl,
      lie_derivInl_derivGen, lie_derivGen_self, smul_zero, add_zero, map_add, map_neg, map_smul,
      liftDualDeriv_derivInl, smul_eq_mul, hD_apply]
    ring
  refine ⟨(isContactLieForm_iff α).mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h0
    have h1 : α (derivGen D) = 0 := by rw [h0]; rfl
    rw [contactDerivForm_derivGen] at h1
    exact hlam h1
  · intro v hv hvw
    set x := derivProj D v
    set s := derivDual D v
    have hv_eq : v = derivInl D x + s • derivGen D := derivExt_decomp D v
    have hv0 : φ x + s * lam = 0 := by
      have h := hv
      rw [hv_eq, map_add, map_smul, contactDerivForm_derivInl, contactDerivForm_derivGen,
        smul_eq_mul] at h
      exact h
    have hs0 : s = 0 := by
      have hp := hvw (derivInl D (principalElement hφ)) (by
        simp [α, apply_principalElement hφ])
      rw [hv_eq, show derivInl D (principalElement hφ) =
          derivInl D (principalElement hφ) + (0 : K) • derivGen D by simp,
        hbr, zero_mul, sub_zero, apply_principalElement hφ, mul_zero, add_zero,
        ← lie_skew, map_neg, apply_lie_principalElement hφ, neg_eq_zero] at hp
      rw [hp, zero_add] at hv0
      exact (mul_eq_zero.mp hv0).resolve_right hlam
    have hker : x ∈ LinearMap.ker φ.kirillovForm := by
      rw [LinearMap.mem_ker]
      ext y
      have hy : α (derivInl D y - (φ y * lam⁻¹) • derivGen D) = 0 := by
        rw [map_sub, map_smul, contactDerivForm_derivInl, contactDerivForm_derivGen, smul_eq_mul,
          mul_assoc, inv_mul_cancel₀ hlam, mul_one, sub_self]
      have h := hvw _ hy
      rw [hv_eq, hs0, show derivInl D y - (φ y * lam⁻¹) • derivGen D =
          derivInl D y + (-(φ y * lam⁻¹)) • derivGen D by rw [sub_eq_add_neg, neg_smul],
        hbr] at h
      have hφx : φ x = 0 := by simpa [hs0] using hv0
      simpa [Dual.kirillovForm_apply, hφx] using h
    rw [hφ.ker_eq_bot, Submodule.mem_bot] at hker
    rw [hv_eq, hker, hs0, map_zero, zero_smul, add_zero]
  · rw [map_smul, map_add, map_neg, contactDerivForm_derivInl, contactDerivForm_derivGen,
      apply_principalElement hφ, neg_zero, zero_add, smul_eq_mul, inv_mul_cancel₀ hlam]
  · intro w
    rw [derivExt_decomp D w, smul_lie, map_smul,
      show -derivInl D (principalElement hφ) + derivGen D =
        derivInl D (-principalElement hφ) + (1 : K) • derivGen D by simp,
      hbr]
    simp only [neg_lie, map_neg, apply_lie_principalElement hφ, apply_principalElement hφ,
      one_mul, smul_eq_mul]
    ring

end FrobeniusAndContact

/-! ### 3. Almost Kähler, Kähler, and Frobenius-Kähler Lie Algebras (`main.tex:379-431, 1167`) -/

section KahlerStructures

variable (L : Type*) [LieRing L] [LieAlgebra ℝ L]

/-- Full metric **almost Kähler structure** $(g, J)$ on a real Lie algebra `L` (`main.tex:381-430`),
with positive-definite symmetric bilinear form `g`, almost complex structure `J`, Hermitian
compatibility `g (J x) y + g x (J y) = 0`, and closedness $d\omega = 0$ of
$\omega(x, y) = g(x, J y)$. -/
structure AlmostKahlerMetricStructure where
  /-- Positive-definite Hermitian metric `g`. -/
  g : BilinForm ℝ L
  /-- Symmetry of `g`. -/
  symm : g.IsSymm
  /-- Positive-definiteness of `g`. -/
  posDef : g.toQuadraticMap.PosDef
  /-- Almost complex structure `J` (`J ∘ J = -Id`). -/
  J : AlmostComplexStructure L
  /-- Skew-symmetry `g (J x) y + g x (J y) = 0` (`main.tex:397`). -/
  skew_J : ∀ x y : L, g (J x) y + g x (J y) = 0
  /-- Closedness $d\omega = 0$ of $\omega(x, y) = g(x, J y)$ (`main.tex:408-410`). -/
  closed_ω : (g.compRight J.toLinearMap).IsLieTwoCocycle

/-- Full metric **Kähler structure** $(g, J, \omega)$ on a real Lie algebra `L`
(`main.tex:381-411`), extending `AlmostKahlerMetricStructure` by integrability `nijenhuis J = 0`. -/
structure KahlerMetricStructure extends AlmostKahlerMetricStructure L where
  /-- Vanishing of the Nijenhuis tensor $N_J = 0$ (`main.tex:400-403`). -/
  integrable : nijenhuis J = 0

/-- Symplectic-complex **almost Kähler structure** $(J, \omega)$ on a real Lie algebra `L`
(`main.tex:415-430, 513-516`), consisting of an almost complex structure `J` and a closed
`J`-invariant symplectic form `ω`. -/
structure AlmostKahlerStructure where
  /-- Almost complex structure `J` (`J ∘ J = -Id`). -/
  J : AlmostComplexStructure L
  /-- Symplectic $2$-form `ω`. -/
  ω : SymplecticForm L
  /-- Closedness $d\omega = 0$ (`main.tex:410`). -/
  closed : ω.toBilinForm.IsLieTwoCocycle
  /-- `J`-invariance `ω (J x) (J y) = ω x y` (`main.tex:419-421`). -/
  invariant : ω.Invariant J

/-- Symplectic-complex **Kähler structure** $(J, \omega)$ on a real Lie algebra `L`
(`main.tex:415-418, 513-516`), extending `AlmostKahlerStructure` by `nijenhuis J = 0`.
Positive-definiteness of the adapted metric is captured by `ω.Compatible (-J)` (for
$\omega(x, y) = g(x, J y)$) or `ω.Compatible J` (for $\omega(x, y) = g(J x, y)$). -/
structure KahlerStructure extends AlmostKahlerStructure L where
  /-- Vanishing of the Nijenhuis tensor $N_J = 0$ (`main.tex:400-403`). -/
  integrable : nijenhuis J = 0

/-- **Frobenius-Kähler structure** $(\alpha, J)$ on a real Lie algebra `L` (`main.tex:1167-1172`),
where `α` is a Frobenius functional defining the exact symplectic form
$\omega = -d\alpha = B_\alpha$ and `(J, -dα)` is a Kähler structure. -/
structure FrobeniusKahlerStructure where
  /-- Defining $1$-form $\alpha \in \mathfrak{g}^*$ with $\omega = -d\alpha$. -/
  α : Dual ℝ L
  /-- Nondegeneracy (bijectivity) of the Kirillov form $B_\alpha = -d\alpha$. -/
  frobenius : IsFrobeniusFunctional α
  /-- Complex structure `J` (`J ∘ J = -Id`). -/
  J : AlmostComplexStructure L
  /-- `J`-invariance of $\omega = -d\alpha$: $\alpha([J x, J y]) = \alpha([x, y])$. -/
  invariant : ∀ x y : L, α ⁅J x, J y⁆ = α ⁅x, y⁆
  /-- Integrability $N_J = 0$. -/
  integrable : nijenhuis J = 0

end KahlerStructures

section KahlerAPI

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Hermitian invariance `g (J x) (J y) = g x y` from `skew_J` (`main.tex:419-421`). -/
theorem AlmostKahlerMetricStructure.g_J_J (K : AlmostKahlerMetricStructure L) (x y : L) :
    K.g (K.J x) (K.J y) = K.g x y := by
  have h := K.skew_J x (K.J y)
  rw [AlmostComplexStructure.apply_apply, map_neg] at h
  linarith

/-- Symplectic $2$-form $\omega(x, y) = g(x, J y)$ of an `AlmostKahlerMetricStructure`
(`main.tex:408-409`). -/
def AlmostKahlerMetricStructure.symplecticForm (K : AlmostKahlerMetricStructure L) :
    SymplecticForm L where
  toBilinForm := K.g.compRight K.J.toLinearMap
  isAlt x := by
    change K.g x (K.J x) = 0
    have h1 := K.skew_J x x
    have h2 : K.g (K.J x) x = K.g x (K.J x) := K.symm.eq (K.J x) x
    linarith
  nondegenerate := by
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft ?_).mpr ?_
    · intro x y hxy
      change K.g y (K.J x) = 0
      have h1 : K.g x (K.J y) = 0 := hxy
      have h2 := K.skew_J x y
      have h3 : K.g (K.J x) y = K.g y (K.J x) := K.symm.eq (K.J x) y
      linarith
    · intro x hx
      by_contra hx0
      have hpos : 0 < K.g x x := K.posDef x hx0
      have hzero : K.g x (K.J (-K.J x)) = 0 := hx (-K.J x)
      rw [map_neg, AlmostComplexStructure.apply_apply, neg_neg] at hzero
      exact hpos.ne' hzero

@[simp]
theorem AlmostKahlerMetricStructure.symplecticForm_apply (K : AlmostKahlerMetricStructure L)
    (x y : L) : K.symplecticForm x y = K.g x (K.J y) := by
  rfl

/-- Every `AlmostKahlerMetricStructure` induces an `AlmostKahlerStructure` with
`K.symplecticForm.Compatible (-K.J)`. -/
def AlmostKahlerMetricStructure.toAlmostKahlerStructure (K : AlmostKahlerMetricStructure L) :
    AlmostKahlerStructure L where
  J := K.J
  ω := K.symplecticForm
  closed := K.closed_ω
  invariant := (K.symplecticForm.invariant_iff K.J).mpr fun x y ↦ by
    change K.g (K.J x) (K.J (K.J y)) = K.g x (K.J y)
    rw [AlmostComplexStructure.apply_apply, map_neg]
    have h := K.skew_J x y
    linarith

/-- Compatibility `K.symplecticForm.Compatible (-K.J)` recovering `K.g` as
`K.symplecticForm.associatedBilinForm (-K.J)`. -/
theorem AlmostKahlerMetricStructure.compatible_neg_J (K : AlmostKahlerMetricStructure L) :
    K.symplecticForm.Compatible (-K.J) := by
  refine ⟨(K.symplecticForm.invariant_iff (-K.J)).mpr fun x y ↦ ?_, fun x hx ↦ ?_⟩
  · have hnx : (-K.J) x = -K.J x := rfl
    have hny : (-K.J) y = -K.J y := rfl
    rw [hnx, hny]
    change K.symplecticForm.toBilinForm (-K.J x) (-K.J y) = K.symplecticForm x y
    rw [map_neg, map_neg, LinearMap.neg_apply, neg_neg]
    exact K.toAlmostKahlerStructure.invariant.apply x y
  · change 0 < K.g x (K.J ((-K.J) x))
    have hneg : (-K.J) x = -K.J x := rfl
    rw [hneg, map_neg, AlmostComplexStructure.apply_apply, neg_neg]
    exact K.posDef x hx

/-- Every `KahlerMetricStructure` induces a `KahlerStructure`. -/
def KahlerMetricStructure.toKahlerStructure (K : KahlerMetricStructure L) : KahlerStructure L where
  toAlmostKahlerStructure := K.toAlmostKahlerMetricStructure.toAlmostKahlerStructure
  integrable := K.integrable

/-- Conversely, a `KahlerStructure` with `K.ω.Compatible (-K.J)` produces a
`KahlerMetricStructure` satisfying $\omega(x, y) = g(x, J y)$ (`main.tex:409`). -/
def KahlerStructure.toMetricOfCompatibleNeg (K : KahlerStructure L)
    (hcomp : K.ω.Compatible (-K.J)) : KahlerMetricStructure L where
  g := K.ω.associatedBilinForm (-K.J)
  symm := hcomp.associatedBilinForm_isSymm
  posDef := hcomp.positive
  J := K.J
  skew_J x y := by
    have h := hcomp.invariant.associatedBilinForm_skewAdjoint x y
    have h1 : (-K.J) x = -K.J x := rfl
    have h2 : (-K.J) y = -K.J y := rfl
    rw [h1, h2, map_neg, LinearMap.neg_apply, map_neg] at h
    linarith
  closed_ω := by
    have heq : (K.ω.associatedBilinForm (-K.J)).compRight K.J.toLinearMap = K.ω.toBilinForm := by
      ext x y
      change K.ω x ((-K.J) (K.J y)) = K.ω x y
      have h1 : (-K.J) (K.J y) = -K.J (K.J y) := rfl
      rw [h1, AlmostComplexStructure.apply_apply, neg_neg]
    rw [heq]
    exact K.closed
  integrable := K.integrable

/-- Symplectic $2$-form $\omega = -d\alpha = B_\alpha$ of a `FrobeniusKahlerStructure`
(`main.tex:322, 1170`). -/
def FrobeniusKahlerStructure.symplecticForm (F : FrobeniusKahlerStructure L) :
    SymplecticForm L where
  toBilinForm := F.α.kirillovForm
  isAlt := F.α.isAlt_kirillovForm
  nondegenerate := F.frobenius.nondegenerate

@[simp]
theorem FrobeniusKahlerStructure.symplecticForm_apply (F : FrobeniusKahlerStructure L) (x y : L) :
    F.symplecticForm x y = F.α ⁅x, y⁆ := by
  simp [FrobeniusKahlerStructure.symplecticForm, Dual.kirillovForm_apply]

/-- `F.symplecticForm` equals `-dOneForm F.α` (`main.tex:1170`). -/
theorem FrobeniusKahlerStructure.symplecticForm_eq_neg_dOneForm (F : FrobeniusKahlerStructure L) :
    F.symplecticForm.toBilinForm = -dOneForm F.α :=
  (neg_dOneForm_eq_kirillovForm F.α).symm

/-- Every `FrobeniusKahlerStructure` is a `KahlerStructure` (`main.tex:1167-1172`). -/
def FrobeniusKahlerStructure.toKahlerStructure (F : FrobeniusKahlerStructure L) :
    KahlerStructure L where
  J := F.J
  ω := F.symplecticForm
  closed := by
    rw [F.symplecticForm_eq_neg_dOneForm]
    exact isLieTwoCocycle_neg (isLieTwoCocycle_dOneForm F.α)
  invariant := (F.symplecticForm.invariant_iff F.J).mpr fun x y ↦ by
    simp [F.invariant x y]
  integrable := F.integrable

/-- **Remark 2.1 (1)** (`main.tex:492-495`): every finite-dimensional symplectic Lie algebra
`(L, ω)` (`dω = 0`) admits an adapted almost complex structure `J` and positive-definite metric `g`
turning `(g, J)` into an `AlmostKahlerMetricStructure` with symplectic form `ω`. -/
theorem exists_almostKahlerMetric_of_symplectic [FiniteDimensional ℝ L] (ω : SymplecticForm L)
    (hclosed : ω.toBilinForm.IsLieTwoCocycle) :
    ∃ K : AlmostKahlerMetricStructure L, K.symplecticForm = ω := by
  obtain ⟨J₀, hJ₀⟩ := ω.exists_compatible
  refine ⟨{
    g := ω.associatedBilinForm J₀
    symm := hJ₀.associatedBilinForm_isSymm
    posDef := hJ₀.positive
    J := -J₀
    skew_J := fun x y ↦ by
      have h := hJ₀.invariant.associatedBilinForm_skewAdjoint x y
      change ω.associatedBilinForm J₀ (-J₀ x) y + ω.associatedBilinForm J₀ x (-J₀ y) = 0
      rw [map_neg, LinearMap.neg_apply, map_neg]
      linarith
    closed_ω := by
      have heq : (ω.associatedBilinForm J₀).compRight (-J₀).toLinearMap = ω.toBilinForm := by
        ext x y
        change ω x (J₀ (-J₀ y)) = ω x y
        rw [map_neg, AlmostComplexStructure.apply_apply, neg_neg]
      rwa [heq]
  }, ?_⟩
  apply SymplecticForm.toBilinForm_injective
  ext x y
  change ω x (J₀ (-J₀ y)) = ω x y
  rw [map_neg, AlmostComplexStructure.apply_apply, neg_neg]

end KahlerAPI

/-! ### 4. Sasakian Structures and Adapted-Metric Bridges (`main.tex:433-518`) -/

section SasakianStructures

variable (L : Type*) [LieRing L] [LieAlgebra ℝ L]

/-- Full metric **Sasakian structure** $(g, \xi, \alpha, \Phi)$ on a real Lie algebra `L`
(`main.tex:434-466`), extending `TauCeti.AlmostContactStructure L` (`φ, ξ, η`) with a
positive-definite symmetric bilinear form `g` satisfying `g(φ x, φ y) = g(x, y) - η(x)η(y)`,
`g(x, φ y) = dη(x, y)`, and `N_φ(x, y) = -dη(x, y) ξ`. -/
structure SasakianMetricStructure extends AlmostContactStructure L where
  /-- Positive-definite symmetric bilinear form `g` (`main.tex:439-440`). -/
  g : BilinForm ℝ L
  /-- Symmetry of `g`. -/
  symm : g.IsSymm
  /-- Positive-definiteness of `g`. -/
  posDef : g.toQuadraticMap.PosDef
  /-- Metric compatibility `g(φ x, φ y) = g(x, y) - η(x)η(y)` (`main.tex:453`). -/
  metric_φ : ∀ x y : L, g (φ x) (φ y) = g x y - η x * η y
  /-- Fundamental $2$-form identity `g(x, φ y) = dη(x, y)` (`main.tex:456`). -/
  fundamental_eq : ∀ x y : L, g x (φ y) = dOneForm η x y
  /-- Sasakian normality `N_φ(x, y) = -dη(x, y) ξ` (`main.tex:459-463`). -/
  normal : ∀ x y : L, nijenhuisTorsion (lieBracket ℝ L) φ x y = (-dOneForm η x y) • ξ

/-- Contact-normal **Sasakian structure** $(\xi, \alpha, \Phi)$ on a real Lie algebra `L`
(`main.tex:434-466, 513-516`), extending `TauCeti.AlmostContactStructure L` (`φ, ξ, η`) by
requiring `η` to be a contact $1$-form with Reeb vector `ξ`, `φ`-invariance of `dη`, and normality
`N_φ = -dη ⊗ ξ`. Under taming (`S.Compatible S.η.kirillovForm`), this is equivalent to
`SasakianMetricStructure L`. -/
structure SasakianStructure extends AlmostContactStructure L where
  /-- `η` is a contact $1$-form on `L`. -/
  isContact : IsContactLieForm η
  /-- `ξ` lies in the Kirillov radical `Rad(B_η)` (so `ξ` is the Reeb vector of `η`). -/
  lie_ξ : ∀ x : L, η ⁅ξ, x⁆ = 0
  /-- `φ`-invariance `dη(φ x, φ y) = dη(x, y)`, equivalently `η([φ x, φ y]) = η([x, y])`. -/
  kirillov_φ : ∀ x y : L, η ⁅φ x, φ y⁆ = η ⁅x, y⁆
  /-- Sasakian normality `N_φ(x, y) = -dη(x, y) ξ = η([x, y]) ξ` (`main.tex:459-463`). -/
  normal : ∀ x y : L, nijenhuisTorsion (lieBracket ℝ L) φ x y = (-dOneForm η x y) • ξ

end SasakianStructures

section SasakianAPI

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

/-- Simplified normality formula `N_φ(x, y) = η([x, y]) • ξ` (`main.tex:459-463`). -/
theorem SasakianStructure.nijenhuis_eq (S : SasakianStructure L) (x y : L) :
    nijenhuisTorsion (lieBracket ℝ L) S.φ x y = S.η ⁅x, y⁆ • S.ξ := by
  rw [S.normal x y, dOneForm_apply, neg_neg]

/-- Left bracket vanishing `S.η ⁅S.ξ, x⁆ = 0`. -/
@[simp]
theorem SasakianStructure.lie_ξ_left (S : SasakianStructure L) (x : L) :
    S.η ⁅S.ξ, x⁆ = 0 :=
  S.lie_ξ x

/-- Right bracket vanishing `S.η ⁅x, S.ξ⁆ = 0`. -/
@[simp]
theorem SasakianStructure.lie_ξ_right (S : SasakianStructure L) (x : L) :
    S.η ⁅x, S.ξ⁆ = 0 := by
  rw [← lie_skew, map_neg, S.lie_ξ, neg_zero]

/-- `S.ξ` lies in the left kernel of `dOneForm S.η`. -/
theorem SasakianStructure.dOneForm_ξ_left (S : SasakianStructure L) (x : L) :
    dOneForm S.η S.ξ x = 0 := by
  simp

/-- `S.ξ` lies in the right kernel of `dOneForm S.η`. -/
theorem SasakianStructure.dOneForm_ξ_right (S : SasakianStructure L) (x : L) :
    dOneForm S.η x S.ξ = 0 := by
  simp

/-- On a finite-dimensional Lie algebra, `S.ξ` equals `reebVec S.η`. -/
theorem SasakianStructure.reebVec_eq [FiniteDimensional ℝ L] (S : SasakianStructure L) :
    reebVec S.η = S.ξ :=
  ((S.isContact.eq_reebVec_iff).mpr ⟨S.η_ξ, S.lie_ξ⟩).symm

/-- Skew-invariance `η([φ x, y]) + η([x, φ y]) = 0` for all `x, y : L`. -/
theorem SasakianStructure.kirillov_φ_add (S : SasakianStructure L) (x y : L) :
    S.η ⁅S.φ x, y⁆ + S.η ⁅x, S.φ y⁆ = 0 := by
  have h1 := S.kirillov_φ x (S.φ y)
  rw [S.φ_apply_φ y, lie_add, lie_neg, lie_smul, map_add, map_neg, map_smul,
    S.lie_ξ_right, smul_zero, add_zero] at h1
  linarith

/-- Skew-invariance `dOneForm S.η (S.φ x) y + dOneForm S.η x (S.φ y) = 0`. -/
theorem SasakianStructure.dOneForm_φ_add (S : SasakianStructure L) (x y : L) :
    dOneForm S.η (S.φ x) y + dOneForm S.η x (S.φ y) = 0 := by
  simp only [dOneForm_apply]
  linarith [S.kirillov_φ_add x y]

/-- Bracket variant `S.φ ⁅x, S.ξ⁆ = ⁅S.φ x, S.ξ⁆` (`main.tex:981`). -/
theorem SasakianStructure.φ_lie_ξ_right (S : SasakianStructure L) (x : L) :
    S.φ ⁅x, S.ξ⁆ = ⁅S.φ x, S.ξ⁆ := by
  have hN := S.nijenhuis_eq x S.ξ
  rw [S.lie_ξ_right, zero_smul, nijenhuisTorsion_apply] at hN
  simp only [lieBracket_apply, S.φ_ξ, map_zero, sub_zero, zero_sub,
    S.φ_apply_φ, S.lie_ξ_right, zero_smul, add_zero] at hN
  have h1 : S.φ ⁅S.φ x, S.ξ⁆ = -⁅x, S.ξ⁆ :=
    neg_inj.mp (by rw [← neg_eq_iff_add_eq_zero.mpr hN]; abel)
  have h2 := congrArg S.φ h1
  rw [S.φ_apply_φ, S.lie_ξ_right, zero_smul, add_zero, map_neg] at h2
  exact neg_inj.mp h2.symm

/-- Fundamental Sasakian derivation-like property: `ad(ξ)` commutes with `φ`
(`⁅S.ξ, S.φ x⁆ = S.φ ⁅S.ξ, x⁆`, used in `main.tex:924, 981, 1043, 1308`). -/
theorem SasakianStructure.lie_ξ_φ (S : SasakianStructure L) (x : L) :
    ⁅S.ξ, S.φ x⁆ = S.φ ⁅S.ξ, x⁆ :=
  calc ⁅S.ξ, S.φ x⁆ = -⁅S.φ x, S.ξ⁆ := (lie_skew S.ξ (S.φ x)).symm
    _ = -S.φ ⁅x, S.ξ⁆ := by rw [S.φ_lie_ξ_right]
    _ = S.φ (-⁅x, S.ξ⁆) := (map_neg S.φ _).symm
    _ = S.φ ⁅S.ξ, x⁆ := by rw [lie_skew S.ξ x]

/-- Double-`φ` bracket identity `S.φ ⁅S.φ x, S.ξ⁆ = -⁅x, S.ξ⁆` (`main.tex:924, 1043`). -/
theorem SasakianStructure.φ_lie_φ_ξ (S : SasakianStructure L) (x : L) :
    S.φ ⁅S.φ x, S.ξ⁆ = -⁅x, S.ξ⁆ := by
  rw [← S.φ_lie_ξ_right, S.φ_apply_φ, S.lie_ξ_right, zero_smul, add_zero]

/-- Every `SasakianMetricStructure` satisfies `S.Compatible S.η.kirillovForm`. -/
theorem SasakianMetricStructure.compatible_kirillovForm (S : SasakianMetricStructure L) :
    S.toAlmostContactStructure.Compatible S.η.kirillovForm := by
  rw [AlmostContactStructure.compatible_iff]
  have hξB : ∀ v : L, S.η.kirillovForm S.ξ v = 0 := fun v ↦ by
    have h1 := S.fundamental_eq v S.ξ
    rw [S.φ_ξ, map_zero, dOneForm_apply] at h1
    have h2 : S.η ⁅S.ξ, v⁆ = -S.η ⁅v, S.ξ⁆ := by rw [← lie_skew S.ξ v, map_neg]
    rw [Dual.kirillovForm_apply, h2]
    linarith
  refine ⟨hξB, fun v w ↦ ?_, fun v hv hne ↦ ?_⟩
  · calc S.η.kirillovForm (S.φ v) (S.φ w)
        = -dOneForm S.η (S.φ v) (S.φ w) := by simp [dOneForm_apply, Dual.kirillovForm_apply]
      _ = -S.g (S.φ v) (S.φ (S.φ w)) := by rw [S.fundamental_eq]
      _ = -(S.g v (S.φ w) - S.η v * S.η (S.φ w)) := by rw [S.metric_φ]
      _ = -dOneForm S.η v w := by rw [S.η_φ, mul_zero, sub_zero, S.fundamental_eq]
      _ = S.η.kirillovForm v w := by simp [dOneForm_apply, Dual.kirillovForm_apply]
  · have h1 := S.fundamental_eq v (S.φ v)
    rw [S.φ_apply_φ v, LinearMap.mem_ker.mp hv, zero_smul, add_zero, map_neg,
      dOneForm_apply] at h1
    have hpos : 0 < S.g v v := S.posDef v hne
    rw [Dual.kirillovForm_apply]
    linarith

/-- Every `SasakianMetricStructure` induces a `SasakianStructure`. -/
def SasakianMetricStructure.toSasakianStructure (S : SasakianMetricStructure L) :
    SasakianStructure L where
  toAlmostContactStructure := S.toAlmostContactStructure
  isContact := S.compatible_kirillovForm.isContact S.η.isAlt_kirillovForm
  lie_ξ x := by simpa [Dual.kirillovForm_apply] using S.compatible_kirillovForm.1 x
  kirillov_φ x y := by simpa [Dual.kirillovForm_apply] using S.compatible_kirillovForm.2.1 x y
  normal := S.normal

/-- Conversely, any `SasakianStructure` compatible with `S.η.kirillovForm` equips `L` with its
unique adapted positive-definite `SasakianMetricStructure` (`main.tex:453-456`). -/
def SasakianStructure.toMetricOfCompatible (S : SasakianStructure L)
    (hcomp : S.toAlmostContactStructure.Compatible S.η.kirillovForm) :
    SasakianMetricStructure L where
  toAlmostContactStructure := S.toAlmostContactStructure
  g := S.toAlmostContactStructure.associatedMetric S.η.kirillovForm
  symm := hcomp.isSymm_associatedMetric S.η.isAlt_kirillovForm
  posDef _ hv := hcomp.associatedMetric_self_pos hv
  metric_φ := hcomp.associatedMetric_φ_φ
  fundamental_eq x y := by
    rw [hcomp.associatedMetric_φ_right S.η.isAlt_kirillovForm x y]
    simp [dOneForm_apply, Dual.kirillovForm_apply]
  normal := S.normal

/-- **Remark 2.1 (2)** (`main.tex:496-500`): every finite-dimensional contact Lie algebra `(L, α)`
admits an almost contact structure `S` with `S.η = α`, `S.ξ = reebVec α`, and a positive-definite
symmetric bilinear form `g` satisfying `g(x, S.φ y) = dOneForm α x y`. -/
theorem exists_compatible_almostContact_of_contact [FiniteDimensional ℝ L] {α : Dual ℝ L}
    (hα : IsContactLieForm α) :
    ∃ (S : AlmostContactStructure L) (g : BilinForm ℝ L),
      S.η = α ∧ S.ξ = reebVec α ∧ g.IsSymm ∧ g.toQuadraticMap.PosDef ∧
        (∀ x y : L, g (S.φ x) (S.φ y) = g x y - α x * α y) ∧
        (∀ x y : L, g x (S.φ y) = dOneForm α x y) := by
  obtain ⟨S, hη, hξ, hcomp⟩ :=
    Dual.IsContact.exists_compatible_almostContactStructure α.isAlt_kirillovForm hα
  refine ⟨S, S.associatedMetric α.kirillovForm, hη, hξ,
    hcomp.isSymm_associatedMetric α.isAlt_kirillovForm,
    fun _ hv ↦ hcomp.associatedMetric_self_pos hv,
    fun x y ↦ by simpa [hη] using hcomp.associatedMetric_φ_φ x y,
    fun x y ↦ ?_⟩
  rw [hcomp.associatedMetric_φ_right α.isAlt_kirillovForm x y]
  simp [dOneForm_apply, Dual.kirillovForm_apply]

/-- **Remark 2.1 (3)** (`main.tex:501-508`, Blair [7], Chapter 4): every almost contact structure
`S = (φ, ξ, η)` on a finite-dimensional real vector space `V` admits a positive-definite symmetric
bilinear form `g` satisfying `g(φ x, φ y) = g(x, y) - η(x)η(y)`. -/
theorem exists_adapted_metric_almostContact {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (S : AlmostContactStructure V) :
    ∃ g : BilinForm ℝ V, g.IsSymm ∧ g.toQuadraticMap.PosDef ∧
      ∀ x y : V, g (S.φ x) (S.φ y) = g x y - S.η x * S.η y := by
  let b := Module.finBasis ℝ V
  let g₀ : BilinForm ℝ V :=
    LinearMap.mk₂ ℝ (fun x y ↦ ∑ i, b.repr x i * b.repr y i)
      (fun x₁ x₂ y ↦ by simp [add_mul, Finset.sum_add_distrib])
      (fun c x y ↦ by simp [mul_assoc, ← Finset.mul_sum])
      (fun x y₁ y₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
      (fun c x y ↦ by
        simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring)
  have hg₀_apply : ∀ x y : V, g₀ x y = ∑ i, b.repr x i * b.repr y i := fun _ _ ↦ rfl
  have hg₀_symm : ∀ x y : V, g₀ x y = g₀ y x := fun x y ↦ by
    rw [hg₀_apply, hg₀_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hg₀_nonneg : ∀ x : V, 0 ≤ g₀ x x := fun x ↦ by
    rw [hg₀_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (b.repr x i)
  have hg₀_pos : ∀ {x : V}, x ≠ 0 → 0 < g₀ x x := fun {x} hx ↦ by
    have hrepr : ∃ i, b.repr x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (b.repr.injective (by ext i; simp [h i]))
    obtain ⟨i₀, hi₀⟩ := hrepr
    rw [hg₀_apply]
    exact Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (b.repr x i))
      ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩
  let p : V →ₗ[ℝ] V := LinearMap.id - S.η.smulRight S.ξ
  let g : BilinForm ℝ V :=
    g₀.compl₁₂ p p + g₀.compl₁₂ S.φ S.φ + S.η.smulRight S.η
  have hg_apply : ∀ x y : V, g x y = g₀ (p x) (p y) + g₀ (S.φ x) (S.φ y) + S.η x * S.η y :=
    fun x y ↦ by
      simp [g, LinearMap.compl₁₂_apply, smulRight_apply]
  refine ⟨g, ⟨fun x y ↦ ?_⟩, fun x hx ↦ ?_, fun x y ↦ ?_⟩
  · rw [hg_apply, hg_apply, hg₀_symm (p x), hg₀_symm (S.φ x), mul_comm (S.η x)]
  · change 0 < g x x
    rw [hg_apply]
    by_cases hpx : p x = 0
    · have hη0 : S.η x ≠ 0 := by
        intro h0
        apply hx
        have : x - S.η x • S.ξ = 0 := hpx
        rw [h0, zero_smul, sub_zero] at this
        exact this
      exact add_pos_of_nonneg_of_pos (add_nonneg (hg₀_nonneg _) (hg₀_nonneg _))
        (mul_self_pos.mpr hη0)
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg (hg₀_pos hpx) (hg₀_nonneg _)) (mul_self_nonneg _)
  · have hpx : p (S.φ x) = S.φ x := by simp [p, S.η_φ]
    have hpy : p (S.φ y) = S.φ y := by simp [p, S.η_φ]
    have hφx : S.φ (S.φ x) = -p x := by
      change S.φ (S.φ x) = -(x - S.η x • S.ξ)
      rw [S.φ_apply_φ]; abel
    have hφy : S.φ (S.φ y) = -p y := by
      change S.φ (S.φ y) = -(y - S.η y • S.ξ)
      rw [S.φ_apply_φ]; abel
    rw [hg_apply, hg_apply, hpx, hpy, hφx, hφy, S.η_φ, zero_mul, add_zero,
      map_neg, map_neg, LinearMap.neg_apply, neg_neg]
    ring

end SasakianAPI

end Papers.arxiv_2408_11236
