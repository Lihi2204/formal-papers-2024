module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamín García, Alberto G.
   Raggi-Cárdenas, "On fibered Burnside rings, fiber change maps and cyclic fiber groups",
   arXiv:2406.14513, https://arxiv.org/abs/2406.14513v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14513.Section3Species
public import PaperLib.GroupTheory.Abelianization.ExponentResidual

/-!
# Section 4 (Part 1): Fiber Change Maps, Injectivity, Isomorphism, and Species Compatibility

This module formalizes the fiber change maps $f_* : B_R^A(G) \to B_R^C(G)$ and their core
ring-theoretic and species-compatibility properties from Section 4 of Benjamín García and
Alberto G. Raggi-Cárdenas, *On fibered Burnside rings, fiber change maps and cyclic fiber groups*
(`arXiv:2406.14513`, lines 328–368 and 401–422):

1. **Definition 4.1 (`pushoutSubcharacter`, `pushoutSubcharacterOrbit`, `fiberChangeLinearMap`,
   `fiberChangeAlgHom`, `fiberChangeRingHom`)**: for any homomorphism $f : A \to^* C$ of
   commutative groups, pushout $(H, \varphi) \mapsto (H, f \circ \varphi)$ commutes with
   $G$-conjugation and induces $f_* : B_R^A(G) \to B_R^C(G)$ sending $[H, \varphi]_G \mapsto
   [H, f \circ \varphi]_G$.
2. **Proposition 4.2 (`fiberChangeAlgHom_basis`, `fiberChangeAlgHom_id`, `fiberChangeAlgHom_comp`,
   `fiberChangeRingHom_id`, `fiberChangeRingHom_comp`)**: $f_*$ is a unital $R$-algebra (and ring)
   homomorphism functorial in $f$.
3. **Proposition 4.3 (`fiberChangeRingHom_injective_iff`, `fiberChangeAlgHom_injective_iff`)**:
   $f_*$ is injective if and only if the restriction
   $f|_{A_{\mathrm{exp}(G)}} : A_{\mathrm{exp}(G)} \to C_{\mathrm{exp}(G)}$ is injective.
4. **Proposition 4.4 (`fiberChangeRingHom_bijective_iff_of_injective`,
   `fiberChangeAlgHom_bijective_iff_of_injective`)**: when $f$ is injective on
   $A_{\mathrm{exp}(G)}$, $f_*$ is an isomorphism if and only if
   $f|_{A_{\mathrm{exp}(G)}} : A_{\mathrm{exp}(G)} \to^* C_{\mathrm{exp}(G)}$ is an isomorphism.
5. **Proposition 4.7 (`speciesAlgHom_comp_fiberChangeAlgHom`,
   `fiberChangeAlgHom_primitiveIdempotent`)**: compatibility $s^{G,C}_{H,\Psi} \circ f_* =
   s^{G,A}_{H,\Psi \circ f_*}$ and decomposition of $f_*(e^{G,A}_{H,\Phi})$ into primitive
   idempotents of $B_{\mathbb{K}}^C(G)$.

## Main declarations

- `pushoutSubcharacter`, `pushoutSubcharacterOrbit`: pushout of subcharacters and $G$-orbits.
- `fiberChangeLinearMap`, `fiberChangeAlgHom`, `fiberChangeRingHom`: fiber change maps
  $f_* : B_R^A(G) \to_{R\text{-alg}} B_R^C(G)$ and $f_* : B^A(G) \to+* B^C(G)$.
- `fiberChangeAlgHom_id`, `fiberChangeAlgHom_comp`, `fiberChangeRingHom_id`,
  `fiberChangeRingHom_comp`: functoriality of $f_*$ (Proposition 4.2).
- `nTorsionMap`, `fiberChangeRingHom_injective_iff`, `fiberChangeAlgHom_injective_iff`:
  injectivity criterion via $A_{\mathrm{exp}(G)}$ (Proposition 4.3).
- `fiberChangeRingHom_bijective_iff_of_injective`,
  `fiberChangeAlgHom_bijective_iff_of_injective`: isomorphism criterion via
  $A_{\mathrm{exp}(G)} \xrightarrow{\sim} C_{\mathrm{exp}(G)}$ (Proposition 4.4).
- `pushoutHom`, `precompPushoutHom`, `pullbackDualSubcharacter`, `pullbackDualSubcharacterOrbit`,
  `speciesAlgHom_comp_fiberChangeAlgHom`, `fiberChangeAlgHom_primitiveIdempotent`: species and
  primitive-idempotent compatibility (Proposition 4.7).

## Source correspondence

- `main.tex` (`\S 4`, lines 328–368 and 401–422):
  - `fiberChangeAlgHom`, `fiberChangeRingHom`: Definition 4.1 (lines 334–336).
  - `fiberChangeAlgHom_id`, `fiberChangeAlgHom_comp`, `fiberChangeRingHom_id`,
    `fiberChangeRingHom_comp`: Proposition 4.2 (lines 340–351).
  - `fiberChangeRingHom_injective_iff`, `fiberChangeAlgHom_injective_iff`:
    Proposition 4.3 (`\thlabel{InjectiveFiberChange}`, lines 353–358).
  - `fiberChangeRingHom_bijective_iff_of_injective`,
    `fiberChangeAlgHom_bijective_iff_of_injective`:
    Proposition 4.4 (`\thlabel{IsoFiberChange}`, lines 362–367).
  - `speciesAlgHom_comp_fiberChangeAlgHom`, `fiberChangeAlgHom_primitiveIdempotent`:
    Proposition 4.7 (lines 403–422).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise BigOperators

universe u v w w'

namespace Papers.arxiv_2406_14513

open RepresentationTheory

/-! ### 1. Definition 4.1 and Proposition 4.2: Fiber Change Maps and Functoriality -/

section FiberChangeDef

variable {G : Type u} {A : Type v} {C : Type w} [Group G] [CommGroup A] [CommGroup C]

/-- Pushout of an $A$-subcharacter $(H, \varphi)$ along $f : A \to^* C$, giving
$(H, f \circ \varphi) \in \mathcal{M}_G^C$. -/
def pushoutSubcharacter (f : A →* C) (p : Subcharacter G A) : Subcharacter G C :=
  ⟨p.subgroup, f.comp p.hom⟩

/-- Unfolding lemma for `pushoutSubcharacter`. -/
lemma pushoutSubcharacter_def (f : A →* C) (p : Subcharacter G A) :
    pushoutSubcharacter f p = ⟨p.subgroup, f.comp p.hom⟩ := rfl

/-- The underlying subgroup of `pushoutSubcharacter f p` is `p.subgroup`. -/
@[simp] lemma pushoutSubcharacter_subgroup (f : A →* C) (p : Subcharacter G A) :
    (pushoutSubcharacter f p).subgroup = p.subgroup := rfl

/-- The underlying homomorphism of `pushoutSubcharacter f p` is `f.comp p.hom`. -/
@[simp] lemma pushoutSubcharacter_hom (f : A →* C) (p : Subcharacter G A) :
    (pushoutSubcharacter f p).hom = f.comp p.hom := rfl

/-- Pushout of subcharacters commutes with the left $G$-conjugation action:
$f \circ ({}^g\varphi) = {}^g(f \circ \varphi)$. -/
lemma pushoutSubcharacter_smul (f : A →* C) (g : G) (p : Subcharacter G A) :
    pushoutSubcharacter f (g • p) = g • pushoutSubcharacter f p := rfl

/-- Pushout of $G$-orbits of subcharacters $G \backslash \mathcal{M}_G^A \to
G \backslash \mathcal{M}_G^C$ sending $[H, \varphi]_G \mapsto [H, f \circ \varphi]_G$. -/
def pushoutSubcharacterOrbit (f : A →* C) : SubcharacterOrbit G A → SubcharacterOrbit G C :=
  Quotient.map (pushoutSubcharacter f) fun p q ⟨g, hg⟩ ↦
    ⟨g, by rw [← hg, pushoutSubcharacter_smul]⟩

/-- Evaluating `pushoutSubcharacterOrbit f` on `[p]_G` gives `[pushoutSubcharacter f p]_G`. -/
@[simp] lemma pushoutSubcharacterOrbit_mk (f : A →* C) (p : Subcharacter G A) :
    pushoutSubcharacterOrbit f (SubcharacterOrbit.mk p) =
      SubcharacterOrbit.mk (pushoutSubcharacter f p) := rfl

/-- Functoriality of `pushoutSubcharacterOrbit` on identity morphisms. -/
lemma pushoutSubcharacterOrbit_id :
    pushoutSubcharacterOrbit (G := G) (MonoidHom.id A) = id := by
  ext o; induction o using SubcharacterOrbit.ind with | h p =>
  rcases p with ⟨H, φ⟩; rfl

/-- Functoriality of `pushoutSubcharacterOrbit` on compositions. -/
lemma pushoutSubcharacterOrbit_comp {D : Type w'} [CommGroup D] (g : C →* D) (f : A →* C) :
    pushoutSubcharacterOrbit (G := G) (g.comp f) =
      (pushoutSubcharacterOrbit g).comp (pushoutSubcharacterOrbit f) := by
  ext o; induction o using SubcharacterOrbit.ind with | h p => rfl

end FiberChangeDef

section FiberChangeMaps

variable (R : Type*) (G : Type u) {A : Type v} {C : Type w}
  [CommRing R] [Group G] [CommGroup A] [CommGroup C]

/-- The $R$-linear fiber change map $f_* : B_R^A(G) \to_R B_R^C(G)$ induced by $f : A \to^* C$,
sending $[H, \varphi]_G \mapsto [H, f \circ \varphi]_G$. -/
noncomputable def fiberChangeLinearMap (f : A →* C) :
    FiberedBurnsideAlgebra R G A →ₗ[R] FiberedBurnsideAlgebra R G C where
  toFun a := ⟨Finsupp.mapDomain (pushoutSubcharacterOrbit (G := G) f) a.toFinsupp⟩
  map_add' _ _ := FiberedBurnsideAlgebra.ext Finsupp.mapDomain_add
  map_smul' r a := FiberedBurnsideAlgebra.ext (Finsupp.mapDomain_smul r a.toFinsupp)

variable {R G}

/-- Evaluating `fiberChangeLinearMap` on a standard basis element `basis o`. -/
@[simp] theorem fiberChangeLinearMap_basis (f : A →* C) (o : SubcharacterOrbit G A) :
    fiberChangeLinearMap R G f (FiberedBurnsideAlgebra.basis o) =
      FiberedBurnsideAlgebra.basis (pushoutSubcharacterOrbit f o) :=
  FiberedBurnsideAlgebra.ext Finsupp.mapDomain_single

/-- `fiberChangeLinearMap` sends $1 = [G, 1]_G$ to $1 = [G, 1]_G$. -/
theorem fiberChangeLinearMap_one (f : A →* C) :
    fiberChangeLinearMap R G f 1 = 1 := by
  rw [FiberedBurnsideAlgebra.one_def, fiberChangeLinearMap_basis, pushoutSubcharacterOrbit_mk,
    FiberedBurnsideAlgebra.one_def]
  congr 2
  exact Subcharacter.ext rfl fun _ _ _ ↦ map_one f

/-- `fiberChangeLinearMap` preserves double-coset multiplication on $B_R^A(G)$. -/
theorem fiberChangeLinearMap_mul [Finite G] (f : A →* C) (a b : FiberedBurnsideAlgebra R G A) :
    fiberChangeLinearMap R G f (a * b) =
      fiberChangeLinearMap R G f a * fiberChangeLinearMap R G f b := by
  classical
  have hbasis : ∀ o₁ o₂ : SubcharacterOrbit G A,
      fiberChangeLinearMap R G f
          (FiberedBurnsideAlgebra.basis o₁ * FiberedBurnsideAlgebra.basis o₂) =
        fiberChangeLinearMap R G f (FiberedBurnsideAlgebra.basis o₁) *
          fiberChangeLinearMap R G f (FiberedBurnsideAlgebra.basis o₂) := by
    intro o₁ o₂
    induction o₁ using SubcharacterOrbit.ind with | h p₁ =>
    induction o₂ using SubcharacterOrbit.ind with | h p₂ =>
    let _ := Fintype.ofFinite (DoubleCoset.Quotient (p₁.subgroup : Set G) p₂.subgroup)
    simp only [FiberedBurnsideAlgebra.basis_mul_basis, FiberedBurnsideAlgebra.basisMul_mk,
      map_sum, fiberChangeLinearMap_basis, pushoutSubcharacterOrbit_mk]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    congr 2
    exact Subcharacter.ext rfl fun _ _ _ ↦ map_mul f _ _
  conv_lhs =>
    rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a,
      ← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis b, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, ← mul_smul, map_sum, map_smul, hbasis]
  conv_rhs =>
    rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a,
      ← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis b, map_sum, map_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_smul, smul_mul_assoc, mul_smul_comm, ← mul_smul]

variable (R G)

/-- **Definition 4.1 & Proposition 4.2**: The fiber change $R$-algebra homomorphism
$f_* : B_R^A(G) \to_{R\text{-alg}} B_R^C(G)$ induced by a homomorphism $f : A \to^* C$ of
commutative groups, sending $[H, \varphi]_G \mapsto [H, f \circ \varphi]_G$. -/
noncomputable def fiberChangeAlgHom [Finite G] (f : A →* C) :
    FiberedBurnsideAlgebra R G A →ₐ[R] FiberedBurnsideAlgebra R G C :=
  AlgHom.ofLinearMap (fiberChangeLinearMap R G f)
    (fiberChangeLinearMap_one f) (fiberChangeLinearMap_mul f)

/-- **Definition 4.1 & Proposition 4.2**: The fiber change ring homomorphism
$f_* : B^A(G) \to+* B^C(G)$ on the integral fibered Burnside ring. -/
noncomputable def fiberChangeRingHom [Finite G] (f : A →* C) :
    FiberedBurnsideRing G A →+* FiberedBurnsideRing G C :=
  (fiberChangeAlgHom ℤ G f).toRingHom

variable {R G}

/-- Evaluating `fiberChangeAlgHom` on a standard basis element `basis o`. -/
@[simp] theorem fiberChangeAlgHom_basis [Finite G] (f : A →* C) (o : SubcharacterOrbit G A) :
    fiberChangeAlgHom R G f (FiberedBurnsideAlgebra.basis o) =
      FiberedBurnsideAlgebra.basis (pushoutSubcharacterOrbit f o) :=
  fiberChangeLinearMap_basis f o

/-- Evaluating `fiberChangeRingHom` on a standard basis element `basis o`. -/
@[simp] theorem fiberChangeRingHom_basis [Finite G] (f : A →* C) (o : SubcharacterOrbit G A) :
    fiberChangeRingHom G f (FiberedBurnsideAlgebra.basis o) =
      FiberedBurnsideAlgebra.basis (pushoutSubcharacterOrbit f o) :=
  fiberChangeLinearMap_basis f o

/-- Compatibility of `fiberChangeAlgHom` and `fiberChangeRingHom` with scalar extension
`fiberedBurnsideRingCastHom`. -/
theorem fiberChangeAlgHom_fiberedBurnsideRingCastHom [Finite G] (K : Type*) [CommRing K]
    (f : A →* C) (a : FiberedBurnsideRing G A) :
    fiberChangeAlgHom K G f (fiberedBurnsideRingCastHom K G A a) =
      fiberedBurnsideRingCastHom K G C (fiberChangeRingHom G f a) := by
  classical
  have hcast_zsmul : ∀ (z : ℤ) (x : FiberedBurnsideRing G A),
      fiberedBurnsideRingCastHom K G A (z • x) =
        (z : K) • fiberedBurnsideRingCastHom K G A x := fun z x ↦
    FiberedBurnsideAlgebra.ext_coeff fun o ↦ by
      change ((z * x.coeff o : ℤ) : K) = (z : K) * (x.coeff o : K)
      rw [Int.cast_mul]
  have hcast_basis : ∀ o : SubcharacterOrbit G A,
      fiberedBurnsideRingCastHom K G A (FiberedBurnsideAlgebra.basis o) =
        FiberedBurnsideAlgebra.basis o := fun o ↦
    FiberedBurnsideAlgebra.ext_coeff fun o' ↦ by
      change ((FiberedBurnsideAlgebra.basis (R := ℤ) o).coeff o' : K) =
        (FiberedBurnsideAlgebra.basis (R := K) o).coeff o'
      simp only [FiberedBurnsideAlgebra.coeff_basis]; split_ifs <;> simp
  have hfc_zsmul : ∀ (z : ℤ) (x : FiberedBurnsideRing G A),
      fiberChangeRingHom G f (z • x) = z • fiberChangeRingHom G f x := fun z x ↦
    (fiberChangeAlgHom ℤ G f).toLinearMap.map_smul z x
  rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [hcast_zsmul, map_smul, hcast_basis, fiberChangeAlgHom_basis, hfc_zsmul]
  refine FiberedBurnsideAlgebra.ext_coeff fun o' ↦ ?_
  change (a.coeff o : K) *
      (FiberedBurnsideAlgebra.basis (R := K) (pushoutSubcharacterOrbit f o)).coeff o' =
    ((a.coeff o * (fiberChangeRingHom G f (FiberedBurnsideAlgebra.basis o)).coeff o' : ℤ) : K)
  rw [fiberChangeRingHom_basis, Int.cast_mul]; congr 1
  simp only [FiberedBurnsideAlgebra.coeff_basis]; split_ifs <;> simp

/-- **Proposition 4.2 (functoriality, identity)**: $(\mathrm{id}_A)_* = \mathrm{id}_{B_R^A(G)}$. -/
theorem fiberChangeAlgHom_id [Finite G] :
    fiberChangeAlgHom R G (MonoidHom.id A) = AlgHom.id R (FiberedBurnsideAlgebra R G A) := by
  refine AlgHom.ext fun a ↦ ?_
  rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a, map_sum, map_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [map_smul, map_smul, fiberChangeAlgHom_basis, pushoutSubcharacterOrbit_id]; rfl

/-- **Proposition 4.2 (functoriality, composition)**: $(g \circ f)_* = g_* \circ f_*$ on
$B_R^A(G)$. -/
theorem fiberChangeAlgHom_comp [Finite G] {D : Type w'} [CommGroup D] (g : C →* D) (f : A →* C) :
    fiberChangeAlgHom R G (g.comp f) =
      (fiberChangeAlgHom R G g).comp (fiberChangeAlgHom R G f) := by
  refine AlgHom.ext fun a ↦ ?_
  rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a, map_sum, map_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [map_smul, map_smul, AlgHom.comp_apply, fiberChangeAlgHom_basis, fiberChangeAlgHom_basis,
    fiberChangeAlgHom_basis, pushoutSubcharacterOrbit_comp]; rfl

/-- **Proposition 4.2 (functoriality on $B^A(G)$, identity)**:
$(\mathrm{id}_A)_* = \mathrm{id}_{B^A(G)}$. -/
theorem fiberChangeRingHom_id [Finite G] :
    fiberChangeRingHom G (MonoidHom.id A) = RingHom.id (FiberedBurnsideRing G A) :=
  RingHom.ext fun a ↦ DFunLike.congr_fun (fiberChangeAlgHom_id (R := ℤ) (G := G) (A := A)) a

/-- **Proposition 4.2 (functoriality on $B^A(G)$, composition)**:
$(g \circ f)_* = g_* \circ f_*$ on $B^A(G)$. -/
theorem fiberChangeRingHom_comp [Finite G] {D : Type w'} [CommGroup D] (g : C →* D) (f : A →* C) :
    fiberChangeRingHom G (g.comp f) =
      (fiberChangeRingHom G g).comp (fiberChangeRingHom G f) :=
  RingHom.ext fun a ↦ DFunLike.congr_fun (fiberChangeAlgHom_comp (R := ℤ) (G := G) g f) a

end FiberChangeMaps

/-! ### 2. Propositions 4.3 and 4.4: Injectivity and Isomorphism Criteria -/

section InjectiveAndIso

variable {G : Type u} {A : Type v} {C : Type w} [Group G] [CommGroup A] [CommGroup C]

/-- The induced group homomorphism $A_n \to^* C_n$ between $n$-torsion subgroups obtained by
restricting $f : A \to^* C$. -/
def nTorsionMap (f : A →* C) (n : ℕ) :
    ↥(Subgroup.nTorsion A n) →* ↥(Subgroup.nTorsion C n) :=
  (f.comp (Subgroup.nTorsion A n).subtype).codRestrict (Subgroup.nTorsion C n) fun a ↦
    Subgroup.map_nTorsion_le f n ⟨a.1, a.2, rfl⟩

/-- Unfolding lemma for `nTorsionMap`. -/
lemma nTorsionMap_def (f : A →* C) (n : ℕ) (a : ↥(Subgroup.nTorsion A n)) :
    ((nTorsionMap f n a : Subgroup.nTorsion C n) : C) = f a := rfl

/-- Evaluating `nTorsionMap f n` inside $C$. -/
@[simp] lemma coe_nTorsionMap_apply (f : A →* C) (n : ℕ) (a : ↥(Subgroup.nTorsion A n)) :
    ((nTorsionMap f n a : Subgroup.nTorsion C n) : C) = f a := rfl

/-- Injectivity of `nTorsionMap f n` is equivalent to injectivity of
`f.domRestrict (nTorsion A n)`. -/
lemma injective_nTorsionMap_iff_domRestrict (f : A →* C) (n : ℕ) :
    Function.Injective (nTorsionMap f n) ↔
      Function.Injective (f.domRestrict (Subgroup.nTorsion A n)) :=
  ⟨fun h _ _ ha ↦ h (Subtype.ext ha), fun h _ _ ha ↦ h (congrArg Subtype.val ha)⟩

/-- Injectivity of `f.domRestrict (nTorsion A n)` is equivalent to trivial intersection
$\ker(f) \cap A_n = \{1\}$. -/
lemma injective_domRestrict_nTorsion_iff (f : A →* C) (n : ℕ) :
    Function.Injective (f.domRestrict (Subgroup.nTorsion A n)) ↔
      ∀ a ∈ Subgroup.nTorsion A n, f a = 1 → a = 1 :=
  (injective_iff_map_eq_one (f.domRestrict (Subgroup.nTorsion A n))).trans
    ⟨fun h a ha hfa ↦ congrArg Subtype.val (h ⟨a, ha⟩ hfa),
     fun h ⟨a, ha⟩ hfa ↦ Subtype.ext (h a ha hfa)⟩

/-- Surjectivity of `nTorsionMap f n` is equivalent to $C_n \le f(A_n)$. -/
lemma surjective_nTorsionMap_iff (f : A →* C) (n : ℕ) :
    Function.Surjective (nTorsionMap f n) ↔
      ∀ c ∈ Subgroup.nTorsion C n, ∃ a ∈ Subgroup.nTorsion A n, f a = c :=
  ⟨fun h c hc ↦ let ⟨a, ha⟩ := h ⟨c, hc⟩; ⟨a.1, a.2, congrArg Subtype.val ha⟩,
   fun h ⟨c, hc⟩ ↦ let ⟨a, ha, hfa⟩ := h c hc; ⟨⟨a, ha⟩, Subtype.ext hfa⟩⟩

/-- When $f$ is injective on $A_{\mathrm{exp}(G)}$, pushout of subcharacter orbits
$G \backslash \mathcal{M}_G^A \to G \backslash \mathcal{M}_G^C$ is injective. -/
lemma pushoutSubcharacterOrbit_injective_of_injective_nTorsion {f : A →* C}
    (hinj : Function.Injective (f.domRestrict (Subgroup.nTorsion A (Monoid.exponent G)))) :
    Function.Injective (pushoutSubcharacterOrbit (G := G) f) := by
  intro o₁ o₂ h
  induction o₁ using SubcharacterOrbit.ind with | h p₁ =>
  induction o₂ using SubcharacterOrbit.ind with | h p₂ =>
  rw [pushoutSubcharacterOrbit_mk, pushoutSubcharacterOrbit_mk,
    SubcharacterOrbit.mk_eq_mk_iff] at h
  obtain ⟨g, hg⟩ := h
  rw [← pushoutSubcharacter_smul] at hg
  have hsub : (g • p₁).subgroup = p₂.subgroup :=
    congrArg (Subcharacter.subgroup (G := G) (A := C)) hg
  rw [SubcharacterOrbit.mk_eq_mk_iff]
  refine ⟨g, Subcharacter.ext hsub fun x hx1 hx2 ↦ ?_⟩
  have h1 : (g • p₁).hom ⟨x, hx1⟩ ∈ Subgroup.nTorsion A (Monoid.exponent G) :=
    (monoidHomSubgroupEquivNTorsion (g • p₁).subgroup (g • p₁).hom ⟨x, hx1⟩).2
  have h2 : p₂.hom ⟨x, hx2⟩ ∈ Subgroup.nTorsion A (Monoid.exponent G) :=
    (monoidHomSubgroupEquivNTorsion p₂.subgroup p₂.hom ⟨x, hx2⟩).2
  have hf_eq : f ((g • p₁).hom ⟨x, hx1⟩) = f (p₂.hom ⟨x, hx2⟩) :=
    (Subcharacter.eq_iff.mp hg).2 x hx1 hx2
  exact congrArg Subtype.val (hinj (a₁ := ⟨_, h1⟩) (a₂ := ⟨_, h2⟩) hf_eq)

/-- When $f$ is injective on $A_{\mathrm{exp}(G)}$, `fiberChangeLinearMap R G f` is injective over
any commutative ring $R$. -/
theorem fiberChangeLinearMap_injective_of_injective_nTorsion (R : Type*) [CommRing R]
    {f : A →* C}
    (hinj : Function.Injective (f.domRestrict (Subgroup.nTorsion A (Monoid.exponent G)))) :
    Function.Injective (fiberChangeLinearMap R G f) := by
  intro a b h
  exact FiberedBurnsideAlgebra.ext
    (Finsupp.mapDomain_injective (pushoutSubcharacterOrbit_injective_of_injective_nTorsion hinj)
      (congrArg FiberedBurnsideAlgebra.toFinsupp h))

/-- When $f$ is injective on $A_{\mathrm{exp}(G)}$, `fiberChangeAlgHom R G f` is injective over
any commutative ring $R$. -/
theorem fiberChangeAlgHom_injective_of_injective_nTorsion (R : Type*) [CommRing R] [Finite G]
    {f : A →* C}
    (hinj : Function.Injective (f.domRestrict (Subgroup.nTorsion A (Monoid.exponent G)))) :
    Function.Injective (fiberChangeAlgHom R G f) :=
  fiberChangeLinearMap_injective_of_injective_nTorsion R hinj

/-- Auxiliary cyclic homomorphism $\langle g \rangle \to^* M$ sending $g \mapsto a$ when
$\mathrm{ord}(a) \mid \mathrm{ord}(g)$. -/
private noncomputable def zpowersHomOfDvd {M : Type*} [Group M] (g : G) (a : M)
    (hdvd : orderOf a ∣ orderOf g) : Subgroup.zpowers g →* M where
  toFun x := a ^ Classical.choose x.2
  map_one' := by
    have hk : g ^ Classical.choose (1 : Subgroup.zpowers g).2 = 1 :=
      Classical.choose_spec (1 : Subgroup.zpowers g).2
    have hord_g : (orderOf g : ℤ) ∣ Classical.choose (1 : Subgroup.zpowers g).2 :=
      orderOf_dvd_iff_zpow_eq_one.mpr hk
    exact orderOf_dvd_iff_zpow_eq_one.mp ((Int.natCast_dvd_natCast.mpr hdvd).trans hord_g)
  map_mul' x y := by
    set kx := Classical.choose x.2
    set ky := Classical.choose y.2
    set kxy := Classical.choose (x * y).2
    have hkx : g ^ kx = x.1 := Classical.choose_spec x.2
    have hky : g ^ ky = y.1 := Classical.choose_spec y.2
    have hkxy : g ^ kxy = (x * y).1 := Classical.choose_spec (x * y).2
    have hsub1 : g ^ (kxy - (kx + ky)) = 1 := by
      rw [zpow_sub, zpow_add, hkxy, hkx, hky]; exact mul_inv_cancel (x.1 * y.1)
    have hord_g : (orderOf g : ℤ) ∣ kxy - (kx + ky) :=
      orderOf_dvd_iff_zpow_eq_one.mpr hsub1
    have ha1 : a ^ (kxy - (kx + ky)) = 1 :=
      orderOf_dvd_iff_zpow_eq_one.mp ((Int.natCast_dvd_natCast.mpr hdvd).trans hord_g)
    rw [zpow_sub, mul_inv_eq_one, zpow_add] at ha1
    exact ha1

private lemma zpowersHomOfDvd_apply_self {M : Type*} [Group M] (g : G) (a : M)
    (hdvd : orderOf a ∣ orderOf g) :
    zpowersHomOfDvd g a hdvd ⟨g, Subgroup.mem_zpowers g⟩ = a := by
  change a ^ Classical.choose (Subgroup.mem_zpowers g) = a
  set k := Classical.choose (Subgroup.mem_zpowers g)
  have hk : g ^ k = g := Classical.choose_spec (Subgroup.mem_zpowers g)
  have hsub1 : g ^ (k - 1) = 1 := by
    rw [zpow_sub_one, hk]; exact mul_inv_cancel g
  have hord_g : (orderOf g : ℤ) ∣ k - 1 := orderOf_dvd_iff_zpow_eq_one.mpr hsub1
  have ha1 : a ^ (k - 1) = 1 :=
    orderOf_dvd_iff_zpow_eq_one.mp ((Int.natCast_dvd_natCast.mpr hdvd).trans hord_g)
  rw [zpow_sub_one, mul_inv_eq_one] at ha1
  exact ha1

/-- **Proposition 4.3 (`\thlabel{InjectiveFiberChange}`) on $B_R^A(G)$**: over any nontrivial
commutative ring $R$, $f_* : B_R^A(G) \to B_R^C(G)$ is injective if and only if
$f|_{A_{\mathrm{exp}(G)}} : A_{\mathrm{exp}(G)} \to C_{\mathrm{exp}(G)}$ is injective. -/
theorem fiberChangeAlgHom_injective_iff (R : Type*) [CommRing R]
    [Nontrivial R] [Finite G] (f : A →* C) :
    Function.Injective (fiberChangeAlgHom R G f) ↔
      Function.Injective (f.domRestrict (Subgroup.nTorsion A (Monoid.exponent G))) := by
  refine ⟨fun hinj_alg ↦ (injective_domRestrict_nTorsion_iff f (Monoid.exponent G)).mpr ?_,
    fiberChangeAlgHom_injective_of_injective_nTorsion R⟩
  intro a ha hfa
  by_contra ha1
  have hexp : Monoid.exponent G ≠ 0 := Monoid.ExponentExists.of_finite.exponent_pos.ne'
  have ha_pow : a ^ Monoid.exponent G = 1 := Subgroup.mem_nTorsion_iff.mp ha
  have hord_dvd_exp : orderOf a ∣ Monoid.exponent G := orderOf_dvd_of_pow_eq_one ha_pow
  have hord_pos : 0 < orderOf a := Nat.pos_of_dvd_of_pos hord_dvd_exp (Nat.pos_of_ne_zero hexp)
  have hord_ne1 : orderOf a ≠ 1 := fun h1 ↦ ha1 (orderOf_eq_one_iff.mp h1)
  set p := (orderOf a).minFac
  have hp : p.Prime := Nat.minFac_prime hord_ne1
  have hp_dvd_ord : p ∣ orderOf a := Nat.minFac_dvd _
  have hp_dvd_exp : p ∣ Monoid.exponent G := hp_dvd_ord.trans hord_dvd_exp
  set k := orderOf a / p
  have hk_dvd : k ∣ orderOf a := Nat.div_dvd_of_dvd hp_dvd_ord
  have hk_ne : k ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hord_pos hp_dvd_ord) hp.pos)
  set a' := a ^ k
  have ha'_ord : orderOf a' = p := by
    rw [orderOf_pow' a hk_ne, Nat.gcd_eq_right hk_dvd]
    exact Nat.div_div_self hp_dvd_ord hord_pos.ne'
  have hfa' : f a' = 1 := by simp [a', map_pow, hfa]
  obtain ⟨g, hg_ord⟩ := hp.exists_orderOf_eq_pow_of_dvd_exponent hexp (pow_one p ▸ hp_dvd_exp)
  rw [pow_one] at hg_ord
  let φ : Subgroup.zpowers g →* A := zpowersHomOfDvd g a' (by rw [hg_ord, ha'_ord])
  have hφ_g : φ ⟨g, Subgroup.mem_zpowers g⟩ = a' :=
    zpowersHomOfDvd_apply_self g a' (by rw [hg_ord, ha'_ord])
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨m, hm⟩ := x.2
    have hxm : x = ⟨g, Subgroup.mem_zpowers g⟩ ^ m := Subtype.ext hm.symm
    rw [hxm, map_zpow, hφ_g] at hx
    have hord_a' : (orderOf a' : ℤ) ∣ m := orderOf_dvd_iff_zpow_eq_one.mpr hx
    rw [ha'_ord, ← hg_ord] at hord_a'
    exact Subtype.ext (hm.symm.trans (orderOf_dvd_iff_zpow_eq_one.mp hord_a'))
  let q₁ : Subcharacter G A := ⟨Subgroup.zpowers g, φ⟩
  let q₂ : Subcharacter G A := ⟨Subgroup.zpowers g, 1⟩
  have hpush_eq : pushoutSubcharacter f q₁ = pushoutSubcharacter f q₂ := by
    refine Subcharacter.ext rfl fun z hz _ ↦ ?_
    have hz' : z ∈ Subgroup.zpowers g := hz
    obtain ⟨m, hm⟩ := hz'
    have hzm : (⟨z, hz⟩ : Subgroup.zpowers g) = ⟨g, Subgroup.mem_zpowers g⟩ ^ m :=
      Subtype.ext hm.symm
    change f (φ ⟨z, hz⟩) = f ((1 : Subgroup.zpowers g →* A) ⟨z, hz⟩)
    rw [hzm, map_zpow, hφ_g, map_zpow, hfa', one_zpow, MonoidHom.one_apply, map_one]
  have hbasis_eq :
      FiberedBurnsideAlgebra.basis (R := R) (SubcharacterOrbit.mk q₁) =
        FiberedBurnsideAlgebra.basis (R := R) (SubcharacterOrbit.mk q₂) := by
    apply hinj_alg
    simp only [fiberChangeAlgHom_basis, pushoutSubcharacterOrbit_mk, hpush_eq]
  obtain ⟨x, hx⟩ := SubcharacterOrbit.mk_eq_mk_iff.mp
    (FiberedBurnsideAlgebra.basis_injective hbasis_eq)
  have hsub_conj : MulAut.conj x • Subgroup.zpowers g = Subgroup.zpowers g :=
    congrArg Subcharacter.subgroup hx
  have hg_in : g ∈ (x • q₁).subgroup := by
    change g ∈ MulAut.conj x • Subgroup.zpowers g
    rw [hsub_conj]
    exact Subgroup.mem_zpowers g
  have hg_conj_mem : x⁻¹ * g * x ∈ Subgroup.zpowers g := by
    have hg_in' : g ∈ MulAut.conj x • Subgroup.zpowers g := hg_in
    simpa [mul_assoc] using Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mp hg_in'
  have happ := (Subcharacter.eq_iff.mp hx).2 g hg_in (Subgroup.mem_zpowers g)
  change φ ⟨x⁻¹ * g * x, hg_conj_mem⟩ = (1 : A) at happ
  have hconj_one : (⟨x⁻¹ * g * x, hg_conj_mem⟩ : Subgroup.zpowers g) = 1 :=
    hφ_inj (happ.trans (map_one φ).symm)
  have hg1 : g = 1 := by
    have h1 : x⁻¹ * g * x = 1 := congrArg Subtype.val hconj_one
    calc g = x * (x⁻¹ * g * x) * x⁻¹ := by group
      _ = x * 1 * x⁻¹ := by rw [h1]
      _ = 1 := by group
  rw [hg1, orderOf_one] at hg_ord
  exact hp.ne_one hg_ord.symm

/-- **Proposition 4.3 (`\thlabel{InjectiveFiberChange}`)**: the fiber change map
$f_* : B^A(G) \to B^C(G)$ is injective if and only if the restricted map
$f|_{A_{\mathrm{exp}(G)}} : A_{\mathrm{exp}(G)} \to C_{\mathrm{exp}(G)}$ is injective. -/
theorem fiberChangeRingHom_injective_iff [Finite G] (f : A →* C) :
    Function.Injective (fiberChangeRingHom G f) ↔
      Function.Injective (f.domRestrict (Subgroup.nTorsion A (Monoid.exponent G))) :=
  fiberChangeAlgHom_injective_iff ℤ f

/-- Pullback of a $C$-subcharacter $(H, \psi)$ along an isomorphism
$e : A_{\mathrm{exp}(G)} \xrightarrow{\sim} C_{\mathrm{exp}(G)}$. -/
private noncomputable def pullbackSubcharacter
    (e : ↥(Subgroup.nTorsion A (Monoid.exponent G)) ≃*
      ↥(Subgroup.nTorsion C (Monoid.exponent G)))
    (q : Subcharacter G C) : Subcharacter G A :=
  ⟨q.subgroup, (Subgroup.nTorsion A (Monoid.exponent G)).subtype.comp
    (e.symm.toMonoidHom.comp (monoidHomSubgroupEquivNTorsion q.subgroup q.hom))⟩

private lemma pullbackSubcharacter_smul
    (e : ↥(Subgroup.nTorsion A (Monoid.exponent G)) ≃*
      ↥(Subgroup.nTorsion C (Monoid.exponent G)))
    (g : G) (q : Subcharacter G C) :
    pullbackSubcharacter e (g • q) = g • pullbackSubcharacter e q :=
  Subcharacter.ext rfl fun _ _ _ ↦ rfl

private noncomputable def pullbackSubcharacterOrbit
    (e : ↥(Subgroup.nTorsion A (Monoid.exponent G)) ≃*
      ↥(Subgroup.nTorsion C (Monoid.exponent G))) :
    SubcharacterOrbit G C → SubcharacterOrbit G A :=
  Quotient.map (pullbackSubcharacter e) fun p q ⟨g, hg⟩ ↦
    ⟨g, by rw [← hg, pullbackSubcharacter_smul]⟩

/-- When $f : A_{\mathrm{exp}(G)} \to^* C_{\mathrm{exp}(G)}$ is bijective,
`fiberChangeAlgHom R G f` is bijective over any commutative ring $R$. -/
theorem fiberChangeAlgHom_bijective_of_bijective_nTorsion (R : Type*) [CommRing R] [Finite G]
    {f : A →* C} (hbij : Function.Bijective (nTorsionMap f (Monoid.exponent G))) :
    Function.Bijective (fiberChangeAlgHom R G f) := by
  let e := MulEquiv.ofBijective (nTorsionMap f (Monoid.exponent G)) hbij
  let invMap : FiberedBurnsideAlgebra R G C → FiberedBurnsideAlgebra R G A :=
    fun b ↦ ⟨Finsupp.mapDomain (pullbackSubcharacterOrbit e) b.toFinsupp⟩
  have hleft : ∀ p : Subcharacter G A,
      pullbackSubcharacter e (pushoutSubcharacter f p) = p := fun p ↦ by
    refine Subcharacter.ext rfl fun x hx _ ↦ ?_
    have heq : monoidHomSubgroupEquivNTorsion p.subgroup (f.comp p.hom) ⟨x, hx⟩ =
        e (monoidHomSubgroupEquivNTorsion p.subgroup p.hom ⟨x, hx⟩) := rfl
    change ((e.symm (monoidHomSubgroupEquivNTorsion p.subgroup (f.comp p.hom) ⟨x, hx⟩) :
      Subgroup.nTorsion A (Monoid.exponent G)) : A) = p.hom ⟨x, hx⟩
    rw [heq, e.symm_apply_apply]; rfl
  have hright : ∀ q : Subcharacter G C,
      pushoutSubcharacter f (pullbackSubcharacter e q) = q := fun q ↦ by
    refine Subcharacter.ext rfl fun x hx _ ↦ ?_
    have heq : f (((e.symm (monoidHomSubgroupEquivNTorsion q.subgroup q.hom ⟨x, hx⟩) :
        Subgroup.nTorsion A (Monoid.exponent G)) : A)) =
        ((e (e.symm (monoidHomSubgroupEquivNTorsion q.subgroup q.hom ⟨x, hx⟩)) :
          Subgroup.nTorsion C (Monoid.exponent G)) : C) := rfl
    change f (((e.symm (monoidHomSubgroupEquivNTorsion q.subgroup q.hom ⟨x, hx⟩) :
      Subgroup.nTorsion A (Monoid.exponent G)) : A)) = q.hom ⟨x, hx⟩
    rw [heq, e.apply_symm_apply]; rfl
  refine Function.bijective_iff_has_inverse.mpr ⟨invMap, fun a ↦ ?_, fun b ↦ ?_⟩
  · refine FiberedBurnsideAlgebra.ext ?_
    change Finsupp.mapDomain (pullbackSubcharacterOrbit e)
      (Finsupp.mapDomain (pushoutSubcharacterOrbit f) a.toFinsupp) = a.toFinsupp
    rw [← Finsupp.mapDomain_comp]
    have hcomp : pullbackSubcharacterOrbit e ∘ pushoutSubcharacterOrbit f = id := by
      ext o; induction o using SubcharacterOrbit.ind with | h p => exact congrArg _ (hleft p)
    rw [hcomp, Finsupp.mapDomain_id]
  · refine FiberedBurnsideAlgebra.ext ?_
    change Finsupp.mapDomain (pushoutSubcharacterOrbit f)
      (Finsupp.mapDomain (pullbackSubcharacterOrbit e) b.toFinsupp) = b.toFinsupp
    rw [← Finsupp.mapDomain_comp]
    have hcomp : pushoutSubcharacterOrbit f ∘ pullbackSubcharacterOrbit e = id := by
      ext o; induction o using SubcharacterOrbit.ind with | h q => exact congrArg _ (hright q)
    rw [hcomp, Finsupp.mapDomain_id]

/-- Primary splitting helper: any $y \in C_{\mathrm{exp}(G)} \setminus f(A_{\mathrm{exp}(G)})$
yields a prime-power-order element $c \in C_{\mathrm{exp}(G)} \setminus f(A_{\mathrm{exp}(G)})$
of order $p^b \mid \mathrm{exp}(G)$ with $p$ prime and $1 \le b$. -/
private lemma exists_prime_pow_not_mem_map_nTorsion {n : ℕ} (hn : n ≠ 0) (f : A →* C)
    {y : C} (hy_tor : y ∈ Subgroup.nTorsion C n)
    (hy_not : y ∉ (Subgroup.nTorsion A n).map f) :
    ∃ (p b : ℕ) (c : C), p.Prime ∧ 1 ≤ b ∧ orderOf c = p ^ b ∧
      p ^ b ∣ n ∧ c ∈ Subgroup.nTorsion C n ∧ c ∉ (Subgroup.nTorsion A n).map f := by
  set N := (Subgroup.nTorsion A n).map f
  have hrec : ∀ (m : ℕ) (z : C), orderOf z = m → z ∈ Subgroup.nTorsion C n → z ∉ N →
      ∃ (p b : ℕ) (c : C), p.Prime ∧ 1 ≤ b ∧ orderOf c = p ^ b ∧
        p ^ b ∣ n ∧ c ∈ Subgroup.nTorsion C n ∧ c ∉ N := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro z hz_ord hz_tor hz_not
      have hm_dvd : m ∣ n :=
        hz_ord ▸ orderOf_dvd_of_pow_eq_one (Subgroup.mem_nTorsion_iff.mp hz_tor)
      have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hm_dvd (Nat.pos_of_ne_zero hn)
      have hm_ne1 : m ≠ 1 := fun h1 ↦ hz_not (by
        have hz1 : z = 1 := orderOf_eq_one_iff.mp (hz_ord.trans h1)
        rw [hz1]; exact N.one_mem)
      set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm_ne1
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      set b := m.factorization p
      have hb_pos : 1 ≤ b := hp.factorization_pos_of_dvd hm_pos.ne' hp_dvd
      set u := p ^ b
      set r := m / u
      have hu_dvd : u ∣ m := Nat.ordProj_dvd m p
      have hmur : m = u * r := (Nat.mul_div_cancel' hu_dvd).symm
      have hcop : u.Coprime r := (Nat.coprime_ordCompl hp hm_pos.ne').pow_left b
      have hu_gt1 : 1 < u := Nat.one_lt_pow (by omega) hp.one_lt
      have hr_pos : 0 < r := Nat.div_pos (Nat.le_of_dvd hm_pos hu_dvd) (by omega)
      have hr_dvd : r ∣ m := Nat.div_dvd_of_dvd hu_dvd
      have hbez : (1 : ℤ) = u * Nat.gcdA u r + r * Nat.gcdB u r := by
        have hg := Nat.gcd_eq_gcd_ab u r
        rw [Nat.coprime_iff_gcd_eq_one.mp hcop, Nat.cast_one] at hg
        exact hg
      have hnot_or : z ^ r ∉ N ∨ z ^ u ∉ N := by
        by_contra hboth
        push Not at hboth
        apply hz_not
        have hz_eq : z = (z ^ u) ^ Nat.gcdA u r * (z ^ r) ^ Nat.gcdB u r := by
          calc z = z ^ (1 : ℤ) := (zpow_one z).symm
            _ = z ^ ((u : ℤ) * Nat.gcdA u r + (r : ℤ) * Nat.gcdB u r) := by rw [← hbez]
            _ = (z ^ u) ^ Nat.gcdA u r * (z ^ r) ^ Nat.gcdB u r := by
                rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
        rw [hz_eq]
        exact N.mul_mem (N.zpow_mem hboth.2 _) (N.zpow_mem hboth.1 _)
      rcases hnot_or with hzr | hzu
      · refine ⟨p, b, z ^ r, hp, hb_pos, ?_, hu_dvd.trans hm_dvd,
          Subgroup.pow_mem _ hz_tor r, hzr⟩
        rw [orderOf_pow' z hr_pos.ne', hz_ord, Nat.gcd_eq_right hr_dvd]
        exact Nat.div_eq_of_eq_mul_left hr_pos hmur
      · refine ih r (Nat.div_lt_self hm_pos hu_gt1) (z ^ u) ?_
          (Subgroup.pow_mem _ hz_tor u) hzu
        rw [orderOf_pow' z (by omega), hz_ord, Nat.gcd_eq_right hu_dvd]
  exact hrec (orderOf y) y rfl hy_tor hy_not

/-- **Proposition 4.4 (`\thlabel{IsoFiberChange}`) on $B_R^A(G)$**: over any nontrivial
commutative ring $R$, if $f : A \to^* C$ is injective on $A_{\mathrm{exp}(G)}$, then
$f_* : B_R^A(G) \to B_R^C(G)$ is bijective if and only if
$f|_{A_{\mathrm{exp}(G)}} : A_{\mathrm{exp}(G)} \to^* C_{\mathrm{exp}(G)}$ is bijective. -/
theorem fiberChangeAlgHom_bijective_iff_of_injective (R : Type*) [CommRing R] [Nontrivial R]
    [Finite G] {f : A →* C}
    (hinj : Function.Injective (nTorsionMap f (Monoid.exponent G))) :
    Function.Bijective (fiberChangeAlgHom R G f) ↔
      Function.Bijective (nTorsionMap f (Monoid.exponent G)) := by
  refine ⟨fun hbij_alg ↦ ⟨hinj, ?_⟩, fiberChangeAlgHom_bijective_of_bijective_nTorsion R⟩
  rw [surjective_nTorsionMap_iff]
  intro y hy
  by_contra hnot
  have hy_not : y ∉ (Subgroup.nTorsion A (Monoid.exponent G)).map f := by
    rintro ⟨a, ha, rfl⟩; exact hnot ⟨a, ha, rfl⟩
  have hexp : Monoid.exponent G ≠ 0 := Monoid.ExponentExists.of_finite.exponent_pos.ne'
  obtain ⟨p, b, c, hp, _, hc_ord, hpb_dvd, _, hc_not⟩ :=
    exists_prime_pow_not_mem_map_nTorsion hexp f hy hy_not
  obtain ⟨g, hg_ord⟩ := hp.exists_orderOf_eq_pow_of_dvd_exponent hexp hpb_dvd
  let φ : Subgroup.zpowers g →* C := zpowersHomOfDvd g c (by rw [hg_ord, hc_ord])
  have hφ_g : φ ⟨g, Subgroup.mem_zpowers g⟩ = c :=
    zpowersHomOfDvd_apply_self g c (by rw [hg_ord, hc_ord])
  let q : Subcharacter G C := ⟨Subgroup.zpowers g, φ⟩
  obtain ⟨a, ha⟩ := hbij_alg.2 (FiberedBurnsideAlgebra.basis (SubcharacterOrbit.mk q))
  have hcoeff1 : (fiberChangeAlgHom R G f a).coeff (SubcharacterOrbit.mk q) = 1 := by
    rw [ha, FiberedBurnsideAlgebra.coeff_basis_self]
  have hex_o : ∃ o ∈ a.support, pushoutSubcharacterOrbit f o = SubcharacterOrbit.mk q := by
    by_contra hnone
    push Not at hnone
    rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis a, map_sum,
      FiberedBurnsideAlgebra.coeff_sum] at hcoeff1
    have hsum0 : (∑ o ∈ a.support,
        (fiberChangeAlgHom R G f (a.coeff o • FiberedBurnsideAlgebra.basis o)).coeff
          (SubcharacterOrbit.mk q)) = 0 := by
      refine Finset.sum_eq_zero fun o ho ↦ ?_
      rw [map_smul, fiberChangeAlgHom_basis, FiberedBurnsideAlgebra.coeff_smul,
        FiberedBurnsideAlgebra.coeff_basis_of_ne (hnone o ho), mul_zero]
    rw [hsum0] at hcoeff1
    exact zero_ne_one hcoeff1
  obtain ⟨o, _, ho_eq⟩ := hex_o
  induction o using SubcharacterOrbit.ind with | h p₀ =>
  rw [pushoutSubcharacterOrbit_mk, SubcharacterOrbit.mk_eq_mk_iff] at ho_eq
  obtain ⟨x, hx⟩ := ho_eq
  rw [← pushoutSubcharacter_smul] at hx
  have hsub : (x • p₀).subgroup = Subgroup.zpowers g := congrArg Subcharacter.subgroup hx
  have hg_mem : g ∈ (x • p₀).subgroup := hsub.symm ▸ Subgroup.mem_zpowers g
  have htor : (x • p₀).hom ⟨g, hg_mem⟩ ∈ Subgroup.nTorsion A (Monoid.exponent G) :=
    (monoidHomSubgroupEquivNTorsion (x • p₀).subgroup (x • p₀).hom ⟨g, hg_mem⟩).2
  have hfc : f ((x • p₀).hom ⟨g, hg_mem⟩) = c :=
    ((Subcharacter.eq_iff.mp hx).2 g hg_mem (Subgroup.mem_zpowers g)).trans hφ_g
  exact hc_not ⟨(x • p₀).hom ⟨g, hg_mem⟩, htor, hfc⟩

/-- **Proposition 4.4 (`\thlabel{IsoFiberChange}`)**: if $f : A \to^* C$ is injective on
$A_{\mathrm{exp}(G)}$, then $f_* : B^A(G) \to B^C(G)$ is an isomorphism if and only if
$f|_{A_{\mathrm{exp}(G)}} : A_{\mathrm{exp}(G)} \to^* C_{\mathrm{exp}(G)}$ is an isomorphism. -/
theorem fiberChangeRingHom_bijective_iff_of_injective [Finite G] {f : A →* C}
    (hinj : Function.Injective (nTorsionMap f (Monoid.exponent G))) :
    Function.Bijective (fiberChangeRingHom G f) ↔
      Function.Bijective (nTorsionMap f (Monoid.exponent G)) :=
  fiberChangeAlgHom_bijective_iff_of_injective ℤ hinj

end InjectiveAndIso

/-! ### 3. Proposition 4.7: Species and Primitive-Idempotent Compatibility -/

section SpeciesAndIdempotents

variable {G : Type u} {A : Type v} {C : Type w} [Group G] [CommGroup A] [CommGroup C]

/-- Pushout group homomorphism $f_* : \mathrm{Hom}(H, A) \to^* \mathrm{Hom}(H, C)$ sending
$\varphi \mapsto f \circ \varphi$. -/
def pushoutHom (f : A →* C) (H : Subgroup G) : (H →* A) →* (H →* C) where
  toFun φ := f.comp φ
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [map_mul]

/-- Evaluating `pushoutHom f H` on $\varphi : H \to^* A$. -/
@[simp] lemma pushoutHom_apply (f : A →* C) (H : Subgroup G) (φ : H →* A) :
    pushoutHom f H φ = f.comp φ := rfl

/-- Precomposition group homomorphism
$\mathrm{Hom}(\mathrm{Hom}(H, C), K^\times) \to^* \mathrm{Hom}(\mathrm{Hom}(H, A), K^\times)$
sending $\Psi \mapsto \Psi \circ f_*$. -/
def precompPushoutHom {K : Type*} [CommMonoid K] (f : A →* C) (H : Subgroup G) :
    ((H →* C) →* Kˣ) →* ((H →* A) →* Kˣ) where
  toFun Ψ := Ψ.comp (pushoutHom f H)
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

/-- Evaluating `precompPushoutHom f H` on $\Psi : \mathrm{Hom}(H, C) \to^* K^\times$. -/
@[simp] lemma precompPushoutHom_apply {K : Type*} [CommMonoid K] (f : A →* C) (H : Subgroup G)
    (Ψ : (H →* C) →* Kˣ) :
    precompPushoutHom f H Ψ = Ψ.comp (pushoutHom f H) := rfl

/-- Pullback of a dual subcharacter $(H, \Psi) \in \mathcal{D}_G^C$ along $f : A \to^* C$,
giving $(H, \Psi \circ f_*) \in \mathcal{D}_G^A$. -/
def pullbackDualSubcharacter {K : Type*} [CommMonoid K] (f : A →* C)
    (q : DualSubcharacter G C K) : DualSubcharacter G A K :=
  ⟨q.subgroup, precompPushoutHom f q.subgroup q.hom⟩

/-- Unfolding lemma for `pullbackDualSubcharacter`. -/
lemma pullbackDualSubcharacter_def {K : Type*} [CommMonoid K] (f : A →* C)
    (q : DualSubcharacter G C K) :
    pullbackDualSubcharacter f q = ⟨q.subgroup, precompPushoutHom f q.subgroup q.hom⟩ := rfl

/-- The underlying subgroup of `pullbackDualSubcharacter f q` is `q.subgroup`. -/
@[simp] lemma pullbackDualSubcharacter_subgroup {K : Type*} [CommMonoid K] (f : A →* C)
    (q : DualSubcharacter G C K) :
    (pullbackDualSubcharacter f q).subgroup = q.subgroup := rfl

/-- The underlying dual character of `pullbackDualSubcharacter f q` is
`precompPushoutHom f q.subgroup q.hom`. -/
@[simp] lemma pullbackDualSubcharacter_hom {K : Type*} [CommMonoid K] (f : A →* C)
    (q : DualSubcharacter G C K) :
    (pullbackDualSubcharacter f q).hom = precompPushoutHom f q.subgroup q.hom := rfl

/-- Pullback of dual subcharacters commutes with the left $G$-conjugation action:
$g \cdot (H, \Psi \circ f_*) = (g H g^{-1}, ({}^g\Psi) \circ f_*)$. -/
lemma pullbackDualSubcharacter_smul {K : Type*} [CommMonoid K] (f : A →* C) (g : G)
    (q : DualSubcharacter G C K) :
    pullbackDualSubcharacter f (g • q) = g • pullbackDualSubcharacter f q := by
  refine DualSubcharacter.ext rfl fun ψ ψ' hψ ↦ ?_
  have hψ_eq : ψ' = ψ.comp (Subgroup.inclusion le_rfl) :=
    MonoidHom.ext fun ⟨x, hx⟩ ↦ (hψ x hx hx).symm
  subst hψ_eq
  set φ : q.subgroup →* A := (conjHomMulEquiv g q.subgroup).symm ψ
  have hψ_conj : ψ = Subcharacter.conjHom g φ :=
    ((conjHomMulEquiv g q.subgroup).apply_symm_apply ψ).symm
  rw [hψ_conj]
  change (g • q).hom (Subcharacter.conjHom g (f.comp φ)) =
    (g • pullbackDualSubcharacter f q).hom (Subcharacter.conjHom g φ)
  exact (DualSubcharacter.smul_hom_conjHom g q (f.comp φ)).trans
    (DualSubcharacter.smul_hom_conjHom g (pullbackDualSubcharacter f q) φ).symm

/-- Pullback of $G$-orbits of dual subcharacters
$G \backslash \mathcal{D}_G^C \to G \backslash \mathcal{D}_G^A$ sending
$[H, \Psi]_G \mapsto [H, \Psi \circ f_*]_G$. -/
def pullbackDualSubcharacterOrbit {K : Type*} [CommMonoid K] (f : A →* C) :
    DualSubcharacterOrbit G C K → DualSubcharacterOrbit G A K :=
  Quotient.map (pullbackDualSubcharacter f) fun p q ⟨g, hg⟩ ↦
    ⟨g, by rw [← hg, pullbackDualSubcharacter_smul]⟩

/-- Evaluating `pullbackDualSubcharacterOrbit f` on `[q]_G` gives
`[pullbackDualSubcharacter f q]_G`. -/
@[simp] lemma pullbackDualSubcharacterOrbit_mk {K : Type*} [CommMonoid K] (f : A →* C)
    (q : DualSubcharacter G C K) :
    pullbackDualSubcharacterOrbit f (DualSubcharacterOrbit.mk q) =
      DualSubcharacterOrbit.mk (pullbackDualSubcharacter f q) := rfl

private def dualHomCongr {K : Type*} [CommMonoid K] {H₁ H₂ : Subgroup G} (h : H₁ = H₂)
    (Φ : (H₁ →* C) →* Kˣ) : (H₂ →* C) →* Kˣ :=
  { toFun := fun ψ ↦ Φ (ψ.comp (Subgroup.inclusion h.le))
    map_one' := map_one Φ
    map_mul' := fun _ _ ↦ by
      rw [← map_mul Φ]
      congr 1 }

/-- Any orbit $o \in G \backslash \mathcal{D}_G^C$ whose pullback equals $[H, \Phi]_G$ has a
representative $(H, \Psi)$ with the same subgroup $H$ and $\Psi \circ f_* = \Phi$. -/
lemma exists_rep_subgroup_eq_of_pullbackDualSubcharacterOrbit_eq {K : Type*} [CommMonoid K]
    (f : A →* C) {p : DualSubcharacter G A K} {o : DualSubcharacterOrbit G C K}
    (ho : pullbackDualSubcharacterOrbit f o = DualSubcharacterOrbit.mk p) :
    ∃ Ψ : (p.subgroup →* C) →* Kˣ,
      DualSubcharacterOrbit.mk ⟨p.subgroup, Ψ⟩ = o ∧
        precompPushoutHom f p.subgroup Ψ = p.hom := by
  induction o using DualSubcharacterOrbit.ind with | h q =>
  rw [pullbackDualSubcharacterOrbit_mk, DualSubcharacterOrbit.mk_eq_mk_iff] at ho
  obtain ⟨g, hg⟩ := ho
  rw [← pullbackDualSubcharacter_smul] at hg
  have hsub : (g • q).subgroup = p.subgroup :=
    congrArg (DualSubcharacter.subgroup (G := G) (A := A) (K := K)) hg
  refine ⟨dualHomCongr hsub (g • q).hom, ?_, ?_⟩
  · have hrep : (⟨p.subgroup, dualHomCongr hsub (g • q).hom⟩ : DualSubcharacter G C K) =
        g • q :=
      DualSubcharacter.ext hsub.symm fun ψ ψ' hψ ↦ by
        dsimp only [dualHomCongr, MonoidHom.coe_mk, OneHom.coe_mk]
        congr 1; ext ⟨x, hx⟩; exact hψ x (hsub ▸ hx) hx
    rw [hrep, DualSubcharacterOrbit.conj_smul_mk]
  · ext ψ
    dsimp only [precompPushoutHom_apply, dualHomCongr, MonoidHom.coe_mk, OneHom.coe_mk,
      MonoidHom.comp_apply, pushoutHom_apply]
    have hpull := (DualSubcharacter.eq_iff.mp hg).2
      (ψ.comp (Subgroup.inclusion hsub.le)) ψ fun _ _ _ ↦ rfl
    exact Units.ext_iff.mp hpull

/-- **Proposition 4.7 (species compatibility, algebra form)**: for any $(H, \Psi) \in
\mathcal{D}_G^C$ and $f : A \to^* C$,
$s^{G,C}_{H,\Psi} \circ f_* = s^{G,A}_{H,\Psi \circ f_*}$. -/
theorem speciesAlgHom_comp_fiberChangeAlgHom (R : Type*) [CommRing R] [Finite G] (f : A →* C)
    (q : DualSubcharacter G C R) :
    (speciesAlgHom R G C q).comp (fiberChangeAlgHom R G f) =
      speciesAlgHom R G A (pullbackDualSubcharacter f q) := by
  classical
  let _ := Fintype.ofFinite G
  refine AlgHom.ext fun x ↦ ?_
  rw [← FiberedBurnsideAlgebra.sum_support_coeff_smul_basis x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  rw [map_smul, map_smul, AlgHom.comp_apply, fiberChangeAlgHom_basis]
  induction o using SubcharacterOrbit.ind with | h r =>
  rw [pushoutSubcharacterOrbit_mk, speciesAlgHom_basis q (pushoutSubcharacter f r),
    speciesAlgHom_basis (pullbackDualSubcharacter f q) r]
  congr 1
  let _ := Fintype.ofFinite (G ⧸ r.subgroup)
  change (∑ c : G ⧸ r.subgroup, cosetSpeciesTerm q (pushoutSubcharacter f r) c) =
    ∑ c : G ⧸ r.subgroup, cosetSpeciesTerm (pullbackDualSubcharacter f q) r c
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  induction c using QuotientGroup.induction_on with | H g =>
  exact (cosetSpeciesTerm_mk q (pushoutSubcharacter f r) g).trans
    (cosetSpeciesTerm_mk (pullbackDualSubcharacter f q) r g).symm

/-- **Proposition 4.7 (species compatibility, applied form)**:
$s^{G,C}_{H,\Psi}(f_*(x)) = s^{G,A}_{H,\Psi \circ f_*}(x)$ for all $x \in B_R^A(G)$. -/
theorem speciesAlgHom_fiberChangeAlgHom (R : Type*) [CommRing R] [Finite G] (f : A →* C)
    (q : DualSubcharacter G C R) (x : FiberedBurnsideAlgebra R G A) :
    speciesAlgHom R G C q (fiberChangeAlgHom R G f x) =
      speciesAlgHom R G A (pullbackDualSubcharacter f q) x :=
  DFunLike.congr_fun (speciesAlgHom_comp_fiberChangeAlgHom R f q) x

/-- **Proposition 4.7 (species compatibility on $B^A(G)$)**:
$s^{G,C}_{H,\Psi} \circ f_* = s^{G,A}_{H,\Psi \circ f_*}$ as ring homomorphisms $B^A(G) \to+* K$. -/
theorem speciesRingHom_comp_fiberChangeRingHom (K : Type*) [CommRing K] [Finite G] (f : A →* C)
    (q : DualSubcharacter G C K) :
    (speciesRingHom K G C q).comp (fiberChangeRingHom G f) =
      speciesRingHom K G A (pullbackDualSubcharacter f q) := by
  refine RingHom.ext fun a ↦ ?_
  change speciesAlgHom K G C q
      (fiberedBurnsideRingCastHom K G C (fiberChangeRingHom G f a)) =
    speciesAlgHom K G A (pullbackDualSubcharacter f q) (fiberedBurnsideRingCastHom K G A a)
  rw [← fiberChangeAlgHom_fiberedBurnsideRingCastHom, speciesAlgHom_fiberChangeAlgHom]

/-- **Proposition 4.7 (primitive-idempotent image under $f_*$)**: for $(H, \Phi) \in
\mathcal{D}_G^A$,
$$f_*(e^{G,A}_{H,\Phi}) = \sum_{\substack{o \in G \backslash \mathcal{D}_G^C,\\
\mathrm{pullback}(f, o) = [H, \Phi]_G}} e^{G,C}_o.$$ -/
theorem fiberChangeAlgHom_primitiveIdempotent (K : Type*) [Field K] [CharZero K] [Finite G]
    [Finite ↥(Subgroup.nTorsion A (Monoid.exponent G))]
    [Finite ↥(Subgroup.nTorsion C (Monoid.exponent G))]
    [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion A (Monoid.exponent G)))]
    [HasEnoughRootsOfUnity K (Monoid.exponent ↥(Subgroup.nTorsion C (Monoid.exponent G)))]
    (f : A →* C) (p : DualSubcharacter G A K) :
    let _ : Finite (DualSubcharacterOrbit G C K) := finite_dualSubcharacterOrbit K
    let _ := Fintype.ofFinite (DualSubcharacterOrbit G C K)
    let _ := Classical.decEq (DualSubcharacterOrbit G A K)
    fiberChangeAlgHom K G f (primitiveIdempotent K G A p) =
      ∑ o ∈ Finset.univ.filter (fun o : DualSubcharacterOrbit G C K ↦
        pullbackDualSubcharacterOrbit f o = DualSubcharacterOrbit.mk p),
        primitiveIdempotent K G C o.out := by
  classical
  let _ : Finite (DualSubcharacterOrbit G C K) := finite_dualSubcharacterOrbit K
  let _ := Fintype.ofFinite (DualSubcharacterOrbit G C K)
  apply (boltjeYilmaz_speciesAlgEquiv K G C).injective
  ext o'
  induction o' using DualSubcharacterOrbit.ind with | h q =>
  rw [boltjeYilmaz_speciesAlgEquiv_apply_mk, speciesAlgHom_fiberChangeAlgHom,
    speciesAlgHom_primitiveIdempotent, ← pullbackDualSubcharacterOrbit_mk, map_sum,
    Finset.sum_apply]
  have hsum : (∑ o ∈ Finset.univ.filter (fun o : DualSubcharacterOrbit G C K ↦
      pullbackDualSubcharacterOrbit f o = DualSubcharacterOrbit.mk p),
      boltjeYilmaz_speciesAlgEquiv K G C (primitiveIdempotent K G C o.out)
        (DualSubcharacterOrbit.mk q)) =
      ∑ o ∈ Finset.univ.filter (fun o : DualSubcharacterOrbit G C K ↦
        pullbackDualSubcharacterOrbit f o = DualSubcharacterOrbit.mk p),
        if DualSubcharacterOrbit.mk q = o then (1 : K) else 0 := by
    refine Finset.sum_congr rfl fun o _ ↦ ?_
    rw [boltjeYilmaz_speciesAlgEquiv_apply_mk, speciesAlgHom_primitiveIdempotent,
      DualSubcharacterOrbit.mk_out]
  rw [hsum, Finset.sum_ite_eq]
  simp

end SpeciesAndIdempotents

end Papers.arxiv_2406_14513
