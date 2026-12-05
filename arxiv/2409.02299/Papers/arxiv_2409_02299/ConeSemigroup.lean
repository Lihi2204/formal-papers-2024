module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Marín-Aragón, R. Tapia-Ramos,
   "C-semigroups with its induced order", arXiv:2409.02299 (v1),
   https://arxiv.org/abs/2409.02299.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.AffineMonoid.Face
public import PaperLib.Algebra.AffineMonoid.Gordan
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.Geometry.Convex.Cone.Face.Generation
public import TauCeti.NumberTheory.NumericalSemigroup.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Lemmas

/-!
# Integer Polyhedral Cones, Extremal Rays, and $\mathcal{C}$-Semigroups with Induced Order

This module formalizes integer polyhedral cones in $\mathbb{N}^p$, their extremal rays and
supporting halfspace presentations, $\mathcal{C}$-semigroups, the partial order $\leq_S$ induced by
an additive submonoid $S \subseteq \mathbb{N}^p$, the multiplicity set $\mathfrak{m}(S)$, the
Frobenius set $\mathfrak{F}(S)$, the minimal system of generators $\mathrm{msg}(S)$, and the
restriction of a $\mathcal{C}$-semigroup to an extremal ray as a numerical semigroup, in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2409_02299.natToInt`, `Papers.arxiv_2409_02299.natToRat`,
  `Papers.arxiv_2409_02299.coordWeight`: coordinate embeddings $\mathbb{N}^p \to \mathbb{Z}^p$,
  $\mathbb{N}^p \to \mathbb{Q}^p$, total coordinate weight, and finiteness of bounded-weight sets.
- `Papers.arxiv_2409_02299.rationalCone`, `Papers.arxiv_2409_02299.IsIntegerPolyhedralCone`,
  `Papers.arxiv_2409_02299.diagCone`: rational cone hull, integer polyhedral cones in
  $\mathbb{N}^p$, finite integral halfspace presentations, and concrete cones $\mathbb{N}^p$ and
  $\{(x_0, x_1) \in \mathbb{N}^2 \mid x_1 \leq x_0\}$.
- `Papers.arxiv_2409_02299.IsExtremalRay`, `Papers.arxiv_2409_02299.rayGenerator`,
  `Papers.arxiv_2409_02299.rayAddEquiv`: extremal rays of integer polyhedral cones, their unique
  primitive generators, finiteness, spanning, and Grothendieck dimension characterization.
- `Papers.arxiv_2409_02299.gapSet`, `Papers.arxiv_2409_02299.IsCSemigroup`,
  `Papers.arxiv_2409_02299.SemigroupLE`, `Papers.arxiv_2409_02299.multiplicitySet`,
  `Papers.arxiv_2409_02299.frobeniusSet`, `Papers.arxiv_2409_02299.minimalGenerators`,
  `Papers.arxiv_2409_02299.cEmbeddingDimension`: $\mathcal{C}$-semigroups, induced semigroup
  order, finiteness of $\mathfrak{m}(S)$, and equality $\mathrm{msg}(S) = \mathfrak{m}(S)$.
- `Papers.arxiv_2409_02299.rayNumericalSemigroup`, `Papers.arxiv_2409_02299.rayInterAddEquiv`:
  ray numerical semigroups associated to extremal rays of a $\mathcal{C}$-semigroup.

## Source correspondence

Corresponds to `template.tex` (`arXiv:2409.02299v1`):
- Section 2 (`S:preliminares`, lines 55--116): integer polyhedral cones, $\mathcal{C}$-semigroups,
  gap set $\mathcal{H}(S)$, induced order $\leq_S$, multiplicity set $\mathfrak{m}(S)$, Frobenius
  set $\mathfrak{F}(S)$, finiteness of $\mathfrak{m}(S)$ (`IsCSemigroup.finite_multiplicitySet`),
  minimal system of generators $\mathrm{msg}(S)$, and equality $\mathrm{msg}(S) = \mathfrak{m}(S)$
  (`minimalGenerators_eq_multiplicitySet`, `IsCSemigroup.minimalGenerators_eq_multiplicitySet`).
- Sections 3--4 (`s:pesos`, `s:idemaxial`, lines 178, 242): coordinate weight `coordWeight` and
  isomorphism $S \cap \tau \simeq S_\tau$ onto a numerical semigroup along each extremal ray
  (`IsCSemigroup.isNumericalSemigroup_rayNumericalSemigroup`, `rayInterAddEquiv`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_02299

/-! ### Coordinate Embeddings and Weight on `Fin p → ℕ` -/

section Coordinates

/-- Coordinatewise additive embedding `(Fin p → ℕ) →+ (Fin p → ℤ)`. -/
def natToInt (p : ℕ) : (Fin p → ℕ) →+ (Fin p → ℤ) where
  toFun x i := (x i : ℤ)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

lemma natToInt_def (p : ℕ) :
    natToInt p =
      { toFun := fun x i ↦ (x i : ℤ)
        map_zero' := by ext i; simp
        map_add' := fun x y ↦ by ext i; simp } := rfl

@[simp, grind =]
lemma natToInt_apply {p : ℕ} (x : Fin p → ℕ) (i : Fin p) : natToInt p x i = (x i : ℤ) := rfl

/-- The coordinatewise embedding `natToInt p` is injective. -/
theorem natToInt_injective (p : ℕ) : Function.Injective (natToInt p) := fun _ _ hxy ↦
  funext fun i ↦ Nat.cast_injective (congrFun hxy i)

/-- Coordinatewise additive embedding `(Fin p → ℕ) →+ (Fin p → ℚ)`. -/
def natToRat (p : ℕ) : (Fin p → ℕ) →+ (Fin p → ℚ) where
  toFun x i := (x i : ℚ)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

lemma natToRat_def (p : ℕ) :
    natToRat p =
      { toFun := fun x i ↦ (x i : ℚ)
        map_zero' := by ext i; simp
        map_add' := fun x y ↦ by ext i; simp } := rfl

@[simp, grind =]
lemma natToRat_apply {p : ℕ} (x : Fin p → ℕ) (i : Fin p) : natToRat p x i = (x i : ℚ) := rfl

/-- The coordinatewise embedding `natToRat p` is injective. -/
theorem natToRat_injective (p : ℕ) : Function.Injective (natToRat p) := fun _ _ hxy ↦
  funext fun i ↦ Nat.cast_injective (congrFun hxy i)

/-- Total coordinate weight $w(x) = \sum_{i=1}^p x_i$ on `Fin p → ℕ`. -/
def coordWeight {p : ℕ} : (Fin p → ℕ) →+ ℕ where
  toFun x := ∑ i : Fin p, x i
  map_zero' := by simp
  map_add' x y := by simp [Finset.sum_add_distrib]

lemma coordWeight_def {p : ℕ} :
    coordWeight (p := p) =
      { toFun := fun x ↦ ∑ i : Fin p, x i
        map_zero' := by simp
        map_add' := fun x y ↦ by simp [Finset.sum_add_distrib] } := rfl

@[simp, grind =]
lemma coordWeight_apply {p : ℕ} (x : Fin p → ℕ) : coordWeight x = ∑ i : Fin p, x i := rfl

/-- An element of `Fin p → ℕ` has coordinate weight zero if and only if it is zero. -/
theorem coordWeight_eq_zero_iff {p : ℕ} {x : Fin p → ℕ} : coordWeight x = 0 ↔ x = 0 := by
  rw [coordWeight_apply, Finset.sum_eq_zero_iff]
  exact ⟨fun h ↦ funext fun i ↦ h i (Finset.mem_univ i), fun h i _ ↦ by simp [h]⟩

/-- An element of `Fin p → ℕ` has strictly positive coordinate weight if and only if it is
nonzero. -/
theorem coordWeight_pos_iff {p : ℕ} {x : Fin p → ℕ} : 0 < coordWeight x ↔ x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, not_iff_not, coordWeight_eq_zero_iff]

/-- For every dimension `p` and bound `B`, the set of vectors in `Fin p → ℕ` of coordinate weight
at most `B` is finite. -/
theorem finite_coordWeight_le (p B : ℕ) : {x : Fin p → ℕ | coordWeight x ≤ B}.Finite := by
  let f : {x : Fin p → ℕ | coordWeight x ≤ B} → (Fin p → Fin (B + 1)) := fun x i ↦
    ⟨x.1 i, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans x.2)⟩
  exact Set.finite_coe_iff.mp
    (Finite.of_injective f fun x y hxy ↦ Subtype.ext (funext fun i ↦
      congrArg Fin.val (congrFun hxy i)))

private lemma exists_pos_nat_smul_eq_natToRat {p : ℕ} {v : Fin p → ℚ} (hv : ∀ i, 0 ≤ v i) :
    ∃ (D : ℕ) (x : Fin p → ℕ), 0 < D ∧ (D : ℚ) • v = natToRat p x := by
  let D : ℕ := ∏ i : Fin p, (v i).den
  have hD : 0 < D := Finset.prod_pos fun i _ ↦ (v i).den_pos
  choose m hm using fun i : Fin p ↦
    Finset.dvd_prod_of_mem (fun j ↦ (v j).den) (Finset.mem_univ i)
  refine ⟨D, fun i ↦ (v i).num.toNat * m i, hD, funext fun i ↦ ?_⟩
  have hnum : ((v i).num.toNat : ℚ) = (v i).num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hv i))
  have hD_eq : (D : ℚ) = ((v i).den : ℚ) * (m i : ℚ) := by exact_mod_cast hm i
  change (D : ℚ) * v i = (((v i).num.toNat * m i : ℕ) : ℚ)
  calc
    (D : ℚ) * v i = (v i * (v i).den) * (m i : ℚ) := by rw [hD_eq]; ring
    _ = (v i).num * (m i : ℚ) := by rw [Rat.mul_den_eq_num]
    _ = (((v i).num.toNat * m i : ℕ) : ℚ) := by rw [← hnum]; push_cast; rfl

end Coordinates

/-! ### Integer Polyhedral Cones in `Fin p → ℕ` -/

section IntegerPolyhedralCone

/-- The pointed `ℚ`-cone in `Fin p → ℚ` spanned by the coordinate image of an additive submonoid
`C` of `Fin p → ℕ`. -/
def rationalCone {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) : PointedCone ℚ (Fin p → ℚ) :=
  PointedCone.hull ℚ (natToRat p '' (C : Set (Fin p → ℕ)))

lemma rationalCone_def {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) :
    rationalCone C = PointedCone.hull ℚ (natToRat p '' (C : Set (Fin p → ℕ))) := rfl

/-- The coordinate image of `C` is contained in `rationalCone C`. -/
theorem subset_rationalCone {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) :
    natToRat p '' (C : Set (Fin p → ℕ)) ⊆ (rationalCone C : Set (Fin p → ℚ)) :=
  PointedCone.subset_hull

/-- Every element of `C` maps into `rationalCone C` under `natToRat p`. -/
theorem mem_rationalCone_of_mem {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)} {x : Fin p → ℕ}
    (hx : x ∈ C) : natToRat p x ∈ rationalCone C :=
  subset_rationalCone C ⟨x, hx, rfl⟩

private lemma nonneg_rationalCone_aux {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) :
    ∀ v ∈ rationalCone C, ∀ i, 0 ≤ v i := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨x, -, rfl⟩ := hu
    exact fun i ↦ Nat.cast_nonneg (x i)
  | zero => exact fun _ ↦ le_rfl
  | add _ _ _ _ ihx ihy => exact fun i ↦ add_nonneg (ihx i) (ihy i)
  | smul c _ _ ihx => exact fun i ↦ mul_nonneg c.2 (ihx i)

private lemma fg_rationalCone_of_fg {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)} (hC : C.FG) :
    (rationalCone C).FG := by
  classical
  obtain ⟨G, hG⟩ := AddSubmonoid.isAddFG_iff.mp hC
  refine ⟨G.image (natToRat p), le_antisymm ?_ (Submodule.span_le.mpr ?_)⟩
  · rw [Finset.coe_image]
    exact Submodule.span_mono (Set.image_mono (hG ▸ AddSubmonoid.subset_closure))
  · rintro _ ⟨x, hx, rfl⟩
    have hle : C ≤
        (PointedCone.hull ℚ (↑(G.image (natToRat p)) : Set (Fin p → ℚ))).toAddSubmonoid.comap
          (natToRat p) := by
      rw [← hG, AddSubmonoid.closure_le]
      exact fun g hg ↦
        PointedCone.subset_hull (Finset.mem_coe.mpr (Finset.mem_image_of_mem (natToRat p) hg))
    exact hle hx

/-- An additive submonoid `C` of `Fin p → ℕ` is an integer polyhedral cone if it is the
lattice-point monoid along `natToRat p` of a finitely generated pointed `ℚ`-cone contained in the
nonnegative orthant of `Fin p → ℚ`. -/
def IsIntegerPolyhedralCone {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) : Prop :=
  ∃ σ : PointedCone ℚ (Fin p → ℚ),
    σ.FG ∧ (∀ v ∈ σ, ∀ i, 0 ≤ v i) ∧ C = σ.latticePoints (natToRat p)

lemma isIntegerPolyhedralCone_def {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) :
    IsIntegerPolyhedralCone C ↔
      ∃ σ : PointedCone ℚ (Fin p → ℚ),
        σ.FG ∧ (∀ v ∈ σ, ∀ i, 0 ≤ v i) ∧ C = σ.latticePoints (natToRat p) := Iff.rfl

/-- If `σ` is a finitely generated pointed `ℚ`-cone in the nonnegative orthant of `Fin p → ℚ`
cutting out `C` on `Fin p → ℕ`, then `rationalCone C = σ`. -/
theorem rationalCone_eq_of_latticePoints {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    {σ : PointedCone ℚ (Fin p → ℚ)} (hfg : σ.FG) (hnonneg : ∀ v ∈ σ, ∀ i, 0 ≤ v i)
    (hC : C = σ.latticePoints (natToRat p)) : rationalCone C = σ := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : x ∈ C := hx
    rw [hC, PointedCone.mem_latticePoints] at hx'
    exact hx'
  · obtain ⟨T, rfl⟩ := hfg
    refine Submodule.span_le.mpr fun v hv ↦ ?_
    have hv_cone : v ∈ PointedCone.hull ℚ (T : Set (Fin p → ℚ)) := PointedCone.subset_hull hv
    obtain ⟨D, x, hD, hDx⟩ := exists_pos_nat_smul_eq_natToRat (hnonneg v hv_cone)
    have hxC : x ∈ C := by
      rw [hC, PointedCone.mem_latticePoints, ← hDx]
      exact PointedCone.smul_mem _ (Nat.cast_nonneg D) hv_cone
    exact ((rationalCone C).smul_mem_iff (by exact_mod_cast hD)).mp
      (hDx ▸ mem_rationalCone_of_mem hxC)

/-- An additive submonoid `C` of `Fin p → ℕ` is an integer polyhedral cone if and only if `C` is
finitely generated and saturated inside its rational cone hull. -/
theorem isIntegerPolyhedralCone_iff_fg_and_latticePoints {p : ℕ}
    {C : AddSubmonoid (Fin p → ℕ)} :
    IsIntegerPolyhedralCone C ↔ C.FG ∧ (rationalCone C).latticePoints (natToRat p) = C := by
  constructor
  · rintro ⟨σ, hfg, hnonneg, hC⟩
    have hσ := rationalCone_eq_of_latticePoints hfg hnonneg hC
    exact ⟨hC ▸ Submodule.FG.fg_latticePoints hfg (natToRat p), by rw [hσ, hC]⟩
  · rintro ⟨hCFG, hlat⟩
    exact ⟨rationalCone C, fg_rationalCone_of_fg hCFG, nonneg_rationalCone_aux C, hlat.symm⟩

/-- Every integer polyhedral cone in `Fin p → ℕ` is finitely generated as an additive submonoid. -/
theorem IsIntegerPolyhedralCone.fg {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) : C.FG :=
  (isIntegerPolyhedralCone_iff_fg_and_latticePoints.mp hC).1

/-- Every integer polyhedral cone in `Fin p → ℕ` is an affine additive monoid. -/
theorem IsIntegerPolyhedralCone.isAffineAddMonoid {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) : IsAffineAddMonoid C :=
  hC.fg.isAffineAddMonoid

/-- The rational cone hull of an integer polyhedral cone is finitely generated. -/
theorem IsIntegerPolyhedralCone.fg_rationalCone {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) : (rationalCone C).FG :=
  fg_rationalCone_of_fg hC.fg

/-- Every vector in the rational cone hull of an integer polyhedral cone has nonnegative
coordinates. -/
theorem IsIntegerPolyhedralCone.nonneg_rationalCone {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) : ∀ v ∈ rationalCone C, ∀ i, 0 ≤ v i := by
  obtain ⟨σ, hfg, hnonneg, hCeq⟩ := hC
  rwa [rationalCone_eq_of_latticePoints hfg hnonneg hCeq]

/-- The rational cone hull of an integer polyhedral cone is salient. -/
theorem IsIntegerPolyhedralCone.salient_rationalCone {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) :
    ((rationalCone C : PointedCone ℚ (Fin p → ℚ)) : ConvexCone ℚ (Fin p → ℚ)).Salient := by
  intro v hv hv0 hnv
  apply hv0
  ext i
  have h1 : 0 ≤ v i := hC.nonneg_rationalCone v hv i
  have h2 : 0 ≤ (-v) i := hC.nonneg_rationalCone (-v) hnv i
  simp only [Pi.neg_apply, Pi.zero_apply] at h2 ⊢
  linarith

/-- Every integer polyhedral cone in `Fin p → ℕ` admits a finite supporting halfspace presentation
by homogeneous integral linear forms on `Fin p → ℤ`. -/
theorem IsIntegerPolyhedralCone.exists_halfspace_presentation {p : ℕ}
    {C : AddSubmonoid (Fin p → ℕ)} (hC : IsIntegerPolyhedralCone C) :
    ∃ (r : ℕ) (ℓ : Fin r → ((Fin p → ℤ) →+ ℤ)),
      ∀ x : Fin p → ℕ, x ∈ C ↔ ∀ j, 0 ≤ ℓ j (natToInt p x) := by
  let intToRat : (Fin p → ℤ) →+ (Fin p → ℚ) :=
    { toFun := fun z i ↦ (z i : ℚ)
      map_zero' := by ext i; simp
      map_add' := fun u v ↦ by ext i; simp }
  obtain ⟨r, ℓ, hℓ⟩ :=
    Submodule.FG.exists_eq_nonnegSubmonoid_latticePoints hC.fg_rationalCone intToRat
  have hlat := (isIntegerPolyhedralCone_iff_fg_and_latticePoints.mp hC).2
  refine ⟨r, ℓ, fun x ↦ ?_⟩
  have hcomp : intToRat (natToInt p x) = natToRat p x := by ext i; simp [intToRat]
  rw [← hlat, PointedCone.mem_latticePoints, ← hcomp, ← PointedCone.mem_latticePoints, hℓ,
    AddMonoidHom.mem_nonnegSubmonoid_iff]

/-- The lattice points in `Fin p → ℕ` of the `ℚ`-cone spanned by any finite subset of `Fin p → ℕ`
form an integer polyhedral cone. -/
theorem isIntegerPolyhedralCone_of_hull_nat {p : ℕ} (G : Finset (Fin p → ℕ)) :
    IsIntegerPolyhedralCone
      ((PointedCone.hull ℚ (↑(G.image (natToRat p)) : Set (Fin p → ℚ))).latticePoints
        (natToRat p)) := by
  refine ⟨PointedCone.hull ℚ (↑(G.image (natToRat p)) : Set (Fin p → ℚ)),
    ⟨G.image (natToRat p), rfl⟩, ?_, rfl⟩
  intro v hv
  induction hv using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu)
    exact fun i ↦ Nat.cast_nonneg (g i)
  | zero => exact fun _ ↦ le_rfl
  | add _ _ _ _ ihx ihy => exact fun i ↦ add_nonneg (ihx i) (ihy i)
  | smul c _ _ ihx => exact fun i ↦ mul_nonneg c.2 (ihx i)

/-- The full orthant `(⊤ : AddSubmonoid (Fin p → ℕ))` is an integer polyhedral cone. -/
theorem isIntegerPolyhedralCone_top (p : ℕ) :
    IsIntegerPolyhedralCone (⊤ : AddSubmonoid (Fin p → ℕ)) := by
  classical
  let G : Finset (Fin p → ℕ) := Finset.univ.image fun i : Fin p ↦ Pi.single i 1
  have htop :
      ((PointedCone.hull ℚ (↑(G.image (natToRat p)) : Set (Fin p → ℚ))).latticePoints
        (natToRat p)) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [PointedCone.mem_latticePoints]
    have hx : natToRat p x = ∑ i : Fin p, (x i : ℚ) • natToRat p (Pi.single i 1) := by
      ext j; simp [Pi.single_apply]
    rw [hx]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    refine PointedCone.smul_mem _ (Nat.cast_nonneg (x i)) (PointedCone.subset_hull ?_)
    exact Finset.mem_coe.mpr
      (Finset.mem_image_of_mem (natToRat p) (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  exact htop ▸ isIntegerPolyhedralCone_of_hull_nat G

/-- The Grothendieck dimension of `(⊤ : AddSubmonoid (Fin p → ℕ))` is `p`. -/
theorem dim_top_pi_nat (p : ℕ) :
    AffineAddMonoid.dim (⊤ : AddSubmonoid (Fin p → ℕ)) = p :=
  (AffineAddMonoid.dim_congr (AddSubmonoid.topEquiv (M := Fin p → ℕ))).trans
    (AffineAddMonoid.dim_pi_nat p)

/-- The two-dimensional integer polyhedral cone in `ℕ²` spanned by `(1, 0)` and `(1, 1)`. -/
def diagCone : AddSubmonoid (Fin 2 → ℕ) :=
  (PointedCone.hull ℚ ({natToRat 2 ![1, 0], natToRat 2 ![1, 1]} : Set (Fin 2 → ℚ))).latticePoints
    (natToRat 2)

lemma diagCone_def :
    diagCone =
      (PointedCone.hull ℚ
        ({natToRat 2 ![1, 0], natToRat 2 ![1, 1]} : Set (Fin 2 → ℚ))).latticePoints
          (natToRat 2) := rfl

/-- `diagCone` is an integer polyhedral cone in `Fin 2 → ℕ`. -/
theorem isIntegerPolyhedralCone_diagCone : IsIntegerPolyhedralCone diagCone := by
  classical
  let G : Finset (Fin 2 → ℕ) := {![1, 0], ![1, 1]}
  have hset :
      (↑(G.image (natToRat 2)) : Set (Fin 2 → ℚ)) = {natToRat 2 ![1, 0], natToRat 2 ![1, 1]} := by
    simp [G]
  rw [diagCone_def, ← hset]
  exact isIntegerPolyhedralCone_of_hull_nat G

/-- A vector `x : Fin 2 → ℕ` belongs to `diagCone` if and only if `x 1 ≤ x 0`. -/
@[simp, grind =]
theorem mem_diagCone_iff {x : Fin 2 → ℕ} : x ∈ diagCone ↔ x 1 ≤ x 0 := by
  constructor
  · intro hx
    rw [diagCone_def, PointedCone.mem_latticePoints] at hx
    have hrat : ∀ v ∈ PointedCone.hull ℚ
        ({natToRat 2 ![1, 0], natToRat 2 ![1, 1]} : Set (Fin 2 → ℚ)), v 1 ≤ v 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem u hu => rcases hu with rfl | rfl <;> norm_num
      | zero => exact le_rfl
      | add _ _ _ _ iha ihb => exact add_le_add iha ihb
      | smul c _ _ iha => exact mul_le_mul_of_nonneg_left iha c.2
    exact Nat.cast_le.mp (hrat (natToRat 2 x) hx)
  · intro hx
    have h10 : (![1, 0] : Fin 2 → ℕ) ∈ diagCone := by
      rw [diagCone_def, PointedCone.mem_latticePoints]
      exact PointedCone.subset_hull (Or.inl rfl)
    have h11 : (![1, 1] : Fin 2 → ℕ) ∈ diagCone := by
      rw [diagCone_def, PointedCone.mem_latticePoints]
      exact PointedCone.subset_hull (Or.inr rfl)
    have hx_eq : x = (x 0 - x 1) • ![1, 0] + x 1 • ![1, 1] := by
      ext i
      fin_cases i
      · simp; omega
      · simp
    rw [hx_eq]
    exact diagCone.add_mem (diagCone.nsmul_mem h10 _) (diagCone.nsmul_mem h11 _)

/-- `diagCone` has Grothendieck dimension `2`. -/
theorem dim_diagCone : AffineAddMonoid.dim diagCone = 2 := by
  let e : (Fin 2 → ℕ) ≃+ diagCone :=
    { toFun := fun y ↦ ⟨![y 0 + y 1, y 1], by simp⟩
      invFun := fun x ↦ ![x.1 0 - x.1 1, x.1 1]
      left_inv := fun y ↦ by ext i; fin_cases i <;> simp
      right_inv := fun ⟨x, hx⟩ ↦ by
        have hx' : x 1 ≤ x 0 := mem_diagCone_iff.mp hx
        ext i
        fin_cases i
        · simp; omega
        · simp
      map_add' := fun y z ↦ by
        ext i
        fin_cases i
        · simp; omega
        · simp }
  exact (AffineAddMonoid.dim_congr e.symm).trans (AffineAddMonoid.dim_pi_nat 2)

end IntegerPolyhedralCone

/-! ### Extremal Rays of Integer Polyhedral Cones -/

section ExtremalRays

/-- An additive submonoid `τ` of `Fin p → ℕ` is an extremal ray of `C` if it is the lattice-point
monoid of a one-dimensional face `ℚ ∙₊ u` (`u ≠ 0`) of `rationalCone C`. -/
def IsExtremalRay {p : ℕ} (C τ : AddSubmonoid (Fin p → ℕ)) : Prop :=
  ∃ u : Fin p → ℚ,
    u ≠ 0 ∧ (ℚ ∙₊ u).IsFaceOf (rationalCone C) ∧ τ = (ℚ ∙₊ u).latticePoints (natToRat p)

lemma isExtremalRay_def {p : ℕ} (C τ : AddSubmonoid (Fin p → ℕ)) :
    IsExtremalRay C τ ↔
      ∃ u : Fin p → ℚ,
        u ≠ 0 ∧ (ℚ ∙₊ u).IsFaceOf (rationalCone C) ∧ τ = (ℚ ∙₊ u).latticePoints (natToRat p) :=
  Iff.rfl

private lemma hull_singleton_smul_eq {E : Type*} [AddCommGroup E] [Module ℚ E]
    {u : E} {r : ℚ} (hr : 0 < r) : (ℚ ∙₊ (r • u)) = (ℚ ∙₊ u) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ rfl
    exact PointedCone.mem_hull_singleton.mpr ⟨r, hr.le, rfl⟩
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact PointedCone.mem_hull_singleton.mpr ⟨r⁻¹, inv_nonneg.mpr hr.le, inv_smul_smul₀ hr.ne' u⟩

/-- Every extremal ray of an integer polyhedral cone `C` is contained in `C`. -/
theorem IsExtremalRay.le {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) : τ ≤ C := by
  obtain ⟨u, -, hface, rfl⟩ := hτ
  rw [← (isIntegerPolyhedralCone_iff_fg_and_latticePoints.mp hC).2]
  exact PointedCone.latticePoints_mono hface.le (natToRat p)

/-- Every extremal ray of an integer polyhedral cone contains a nonzero lattice vector. -/
theorem IsExtremalRay.exists_mem_ne_zero {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) : ∃ v ∈ τ, v ≠ 0 := by
  obtain ⟨u, hu0, hface, rfl⟩ := hτ
  have huC : u ∈ rationalCone C := hface.le (PointedCone.subset_hull rfl)
  obtain ⟨D, v, hD, hDu⟩ := exists_pos_nat_smul_eq_natToRat (hC.nonneg_rationalCone u huC)
  refine ⟨v, ?_, fun hv0 ↦ ?_⟩
  · rw [PointedCone.mem_latticePoints, ← hDu]
    exact PointedCone.mem_hull_singleton.mpr ⟨D, Nat.cast_nonneg D, rfl⟩
  · rw [hv0, map_zero] at hDu
    exact hu0 ((smul_eq_zero.mp hDu).resolve_left (Nat.cast_ne_zero.mpr hD.ne'))

/-- Every extremal ray of an integer polyhedral cone admits a unique nonzero generator over `ℕ`. -/
theorem IsExtremalRay.existsUnique_generator {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) :
    ∃! v : Fin p → ℕ, v ∈ τ ∧ v ≠ 0 ∧ ∀ x ∈ τ, ∃ n : ℕ, x = n • v := by
  classical
  obtain ⟨v₀, hv₀τ, hv₀0⟩ := hτ.exists_mem_ne_zero hC
  have hex_wt : ∃ k : ℕ, ∃ v ∈ τ, v ≠ 0 ∧ coordWeight v = k := ⟨coordWeight v₀, v₀, hv₀τ, hv₀0, rfl⟩
  obtain ⟨v, hvτ, hv0, hvk⟩ := Nat.find_spec hex_wt
  have hv_min : ∀ y ∈ τ, y ≠ 0 → coordWeight v ≤ coordWeight y := fun y hyτ hy0 ↦
    hvk ▸ Nat.find_min' hex_wt ⟨y, hyτ, hy0, rfl⟩
  obtain ⟨u, -, -, hτ_eq⟩ := hτ
  have hv_hull : natToRat p v ∈ ℚ ∙₊ u :=
    PointedCone.mem_latticePoints.mp (hτ_eq ▸ hvτ)
  obtain ⟨rv, hrv0, hrv⟩ := PointedCone.mem_hull_singleton.mp hv_hull
  have hrv_pos : 0 < rv := lt_of_le_of_ne hrv0 fun h ↦
    hv0 (natToRat_injective p (by rw [← hrv, ← h, zero_smul, map_zero]))
  have hτ_v : τ = (ℚ ∙₊ natToRat p v).latticePoints (natToRat p) := by
    rw [← hrv, hull_singleton_smul_eq hrv_pos, hτ_eq]
  have hgen : ∀ n : ℕ, ∀ x ∈ τ, coordWeight x = n → ∃ m : ℕ, x = m • v := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hxτ hxn
      by_cases hx0 : x = 0
      · exact ⟨0, by simp [hx0]⟩
      · have hx_hull : natToRat p x ∈ ℚ ∙₊ natToRat p v :=
          PointedCone.mem_latticePoints.mp (hτ_v ▸ hxτ)
        obtain ⟨q, -, hqx⟩ := PointedCone.mem_hull_singleton.mp hx_hull
        have hwt_v_pos : 0 < coordWeight v := coordWeight_pos_iff.mpr hv0
        have hwt_le : coordWeight v ≤ coordWeight x := hv_min x hxτ hx0
        have hwt_rat : (coordWeight x : ℚ) = q * (coordWeight v : ℚ) := by
          simp only [coordWeight_apply, Nat.cast_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (congrFun hqx i).symm
        have hq1 : 1 ≤ q := by
          by_contra hlt
          push Not at hlt
          have hlt_wt : (coordWeight x : ℚ) < 1 * (coordWeight v : ℚ) := by
            rw [hwt_rat]
            exact mul_lt_mul_of_pos_right hlt (Nat.cast_pos.mpr hwt_v_pos)
          have hle_wt : (coordWeight v : ℚ) ≤ (coordWeight x : ℚ) := Nat.cast_le.mpr hwt_le
          linarith
        have hv_le_x : ∀ i : Fin p, v i ≤ x i := fun i ↦ by
          have hi : (x i : ℚ) = q * (v i : ℚ) := (congrFun hqx i).symm
          have hvi0 : (0 : ℚ) ≤ (v i : ℚ) := Nat.cast_nonneg (v i)
          have hle_rat : (v i : ℚ) ≤ (x i : ℚ) := by
            rw [hi]
            exact le_mul_of_one_le_left hvi0 hq1
          exact Nat.cast_le.mp hle_rat
        let y : Fin p → ℕ := fun i ↦ x i - v i
        have hy_add : y + v = x := funext fun i ↦ Nat.sub_add_cancel (hv_le_x i)
        have hyτ : y ∈ τ := by
          rw [hτ_v, PointedCone.mem_latticePoints]
          refine PointedCone.mem_hull_singleton.mpr ⟨q - 1, by linarith, funext fun i ↦ ?_⟩
          have hi : (x i : ℚ) = q * (v i : ℚ) := (congrFun hqx i).symm
          change (q - 1) * (v i : ℚ) = ((x i - v i : ℕ) : ℚ)
          rw [Nat.cast_sub (hv_le_x i), hi]
          ring
        have hy_lt : coordWeight y < n := by
          have hsum : coordWeight y + coordWeight v = n := by rw [← map_add, hy_add, hxn]
          omega
        obtain ⟨m, hy_eq⟩ := ih (coordWeight y) hy_lt y hyτ rfl
        exact ⟨m + 1, by rw [← hy_add, hy_eq, succ_nsmul]⟩
  refine ⟨v, ⟨hvτ, hv0, fun x hxτ ↦ hgen (coordWeight x) x hxτ rfl⟩, ?_⟩
  rintro w ⟨hwτ, _, hw_gen⟩
  obtain ⟨a, rfl⟩ := hgen (coordWeight w) w hwτ rfl
  obtain ⟨b, hvb⟩ := hw_gen v hvτ
  have hwt_v_pos : 0 < coordWeight v := coordWeight_pos_iff.mpr hv0
  have hwt_eq : coordWeight v = b * (a * coordWeight v) := by
    have h1 : coordWeight v = coordWeight (b • (a • v)) := congrArg coordWeight hvb
    rw [map_nsmul, map_nsmul, smul_eq_mul, smul_eq_mul] at h1
    exact h1
  have hba : b * a = 1 := by nlinarith
  rw [Nat.eq_one_of_mul_eq_one_left hba, one_nsmul]

/-- The unique primitive lattice generator of an extremal ray `τ` of an integer polyhedral cone
`C`. -/
noncomputable def rayGenerator {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) : Fin p → ℕ :=
  (hτ.existsUnique_generator hC).choose

/-- `rayGenerator hC hτ` belongs to the extremal ray `τ`. -/
theorem rayGenerator_mem {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) : rayGenerator hC hτ ∈ τ :=
  (hτ.existsUnique_generator hC).choose_spec.1.1

/-- `rayGenerator hC hτ` belongs to the ambient cone `C`. -/
theorem rayGenerator_mem_cone {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) : rayGenerator hC hτ ∈ C :=
  hτ.le hC (rayGenerator_mem hC hτ)

/-- `rayGenerator hC hτ` is nonzero. -/
theorem rayGenerator_ne_zero {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) : rayGenerator hC hτ ≠ 0 :=
  (hτ.existsUnique_generator hC).choose_spec.1.2.1

/-- An element of `Fin p → ℕ` belongs to the extremal ray `τ` if and only if it is a natural
multiple of `rayGenerator hC hτ`. -/
theorem mem_extremalRay_iff {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) {x : Fin p → ℕ} :
    x ∈ τ ↔ ∃ n : ℕ, x = n • rayGenerator hC hτ :=
  ⟨(hτ.existsUnique_generator hC).choose_spec.1.2.2 x,
    fun ⟨n, hx⟩ ↦ hx ▸ τ.nsmul_mem (rayGenerator_mem hC hτ) n⟩

/-- The additive submonoid generated by `{rayGenerator hC hτ}` equals `τ`. -/
theorem closure_singleton_rayGenerator {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) :
    AddSubmonoid.closure {rayGenerator hC hτ} = τ := by
  ext x
  rw [AddSubmonoid.mem_closure_singleton, mem_extremalRay_iff hC hτ]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩, fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩⟩

private lemma hull_rayGenerator_eq_of_witness {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) {u : Fin p → ℚ}
    (hτ_eq : τ = (ℚ ∙₊ u).latticePoints (natToRat p)) :
    (ℚ ∙₊ natToRat p (rayGenerator hC hτ)) = (ℚ ∙₊ u) := by
  have hv_mem : natToRat p (rayGenerator hC hτ) ∈ ℚ ∙₊ u :=
    PointedCone.mem_latticePoints.mp (hτ_eq ▸ rayGenerator_mem hC hτ)
  obtain ⟨r, hr0, hru⟩ := PointedCone.mem_hull_singleton.mp hv_mem
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 fun h ↦ rayGenerator_ne_zero hC hτ
    (natToRat_injective p (by rw [← hru, ← h, zero_smul, map_zero]))
  rw [← hru]
  exact hull_singleton_smul_eq hr_pos

/-- The rational ray spanned by `rayGenerator hC hτ` is a face of `rationalCone C`. -/
theorem isFaceOf_rayGenerator {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) :
    (ℚ ∙₊ natToRat p (rayGenerator hC hτ)).IsFaceOf (rationalCone C) := by
  obtain ⟨u, -, hface, hτ_eq⟩ := isExtremalRay_def C τ |>.mp hτ
  rwa [hull_rayGenerator_eq_of_witness hC hτ hτ_eq]

/-- The rational cone hull of an extremal ray `τ` is `ℚ ∙₊ natToRat p (rayGenerator hC hτ)`. -/
theorem rationalCone_extremalRay {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) :
    rationalCone τ = (ℚ ∙₊ natToRat p (rayGenerator hC hτ)) := by
  obtain ⟨u, -, hface, hτ_eq⟩ := isExtremalRay_def C τ |>.mp hτ
  have hhull := hull_rayGenerator_eq_of_witness hC hτ hτ_eq
  refine rationalCone_eq_of_latticePoints ⟨{natToRat p (rayGenerator hC hτ)}, by simp⟩ ?_ ?_
  · intro w hw
    exact hC.nonneg_rationalCone w (hface.le (hhull ▸ hw))
  · rw [hhull, hτ_eq]

/-- Uniqueness of `rayGenerator`: any nonzero vector generating `τ` as an additive submonoid equals
`rayGenerator hC hτ`. -/
theorem rayGenerator_eq_of_closure_eq {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) {v : Fin p → ℕ}
    (hv : v ≠ 0) (hclosure : AddSubmonoid.closure {v} = τ) :
    v = rayGenerator hC hτ := by
  refine (hτ.existsUnique_generator hC).unique ⟨hclosure ▸ AddSubmonoid.subset_closure rfl, hv, ?_⟩
    (hτ.existsUnique_generator hC).choose_spec.1
  intro x hx
  obtain ⟨n, hn⟩ := AddSubmonoid.mem_closure_singleton.mp (hclosure ▸ hx)
  exact ⟨n, hn.symm⟩

/-- Canonical additive isomorphism `ℕ ≃+ τ` sending `n` to `n • rayGenerator hC hτ`. -/
noncomputable def rayAddEquiv {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) : ℕ ≃+ τ := by
  let f : ℕ →+ τ :=
    { toFun := fun n ↦ ⟨n • rayGenerator hC hτ, (mem_extremalRay_iff hC hτ).mpr ⟨n, rfl⟩⟩
      map_zero' := Subtype.ext (zero_nsmul (rayGenerator hC hτ))
      map_add' := fun a b ↦ Subtype.ext (add_nsmul (rayGenerator hC hτ) a b) }
  refine AddEquiv.ofBijective f ⟨fun a b hab ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · have hwt : a * coordWeight (rayGenerator hC hτ) = b * coordWeight (rayGenerator hC hτ) := by
      have h1 := congrArg (fun z : τ ↦ coordWeight (z : Fin p → ℕ)) hab
      change coordWeight (a • rayGenerator hC hτ) = coordWeight (b • rayGenerator hC hτ) at h1
      simpa only [map_nsmul, smul_eq_mul] using h1
    exact Nat.eq_of_mul_eq_mul_right (coordWeight_pos_iff.mpr (rayGenerator_ne_zero hC hτ)) hwt
  · obtain ⟨n, rfl⟩ := (mem_extremalRay_iff hC hτ).mp hx
    exact ⟨n, rfl⟩

@[simp]
theorem rayAddEquiv_apply {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) (n : ℕ) :
    (rayAddEquiv hC hτ n : Fin p → ℕ) = n • rayGenerator hC hτ := rfl

/-- Inverse evaluation of `rayAddEquiv` on a natural multiple of `rayGenerator hC hτ`. -/
theorem rayAddEquiv_symm_nsmul {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) (n : ℕ)
    (hn : n • rayGenerator hC hτ ∈ τ) :
    (rayAddEquiv hC hτ).symm ⟨n • rayGenerator hC hτ, hn⟩ = n := by
  apply (rayAddEquiv hC hτ).injective
  ext; simp

/-- Face property of an extremal ray on `C`: for `x, y ∈ C`, `x + y ∈ τ` holds if and only if
`x ∈ τ` and `y ∈ τ`. -/
theorem add_mem_extremalRay_iff {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) {x y : Fin p → ℕ}
    (hx : x ∈ C) (hy : y ∈ C) : x + y ∈ τ ↔ x ∈ τ ∧ y ∈ τ := by
  obtain ⟨u, -, -, hτ_eq⟩ := isExtremalRay_def C τ |>.mp hτ
  have hhull := hull_rayGenerator_eq_of_witness hC hτ hτ_eq
  have hτ_gen : τ = (ℚ ∙₊ natToRat p (rayGenerator hC hτ)).latticePoints (natToRat p) := by
    rw [hhull, hτ_eq]
  rw [hτ_gen]
  simp only [PointedCone.mem_latticePoints, map_add]
  exact (isFaceOf_rayGenerator hC hτ).add_mem_iff_mem
    (mem_rationalCone_of_mem hx) (mem_rationalCone_of_mem hy)

/-- Distinct extremal rays of an integer polyhedral cone intersect only at `0`. -/
theorem inf_extremalRay_eq_bot_of_ne {p : ℕ} {C τ₁ τ₂ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ₁ : IsExtremalRay C τ₁) (hτ₂ : IsExtremalRay C τ₂)
    (hne : τ₁ ≠ τ₂) : τ₁ ⊓ τ₂ = ⊥ := by
  rw [eq_bot_iff]
  intro x ⟨hx₁, hx₂⟩
  rw [AddSubmonoid.mem_bot]
  by_contra hx0
  obtain ⟨n₁, hx_n₁⟩ := (mem_extremalRay_iff hC hτ₁).mp hx₁
  obtain ⟨n₂, hx_n₂⟩ := (mem_extremalRay_iff hC hτ₂).mp hx₂
  have hn₁ : 0 < n₁ := Nat.pos_of_ne_zero fun h ↦ hx0 (by simp [hx_n₁, h])
  have hn₂ : 0 < n₂ := Nat.pos_of_ne_zero fun h ↦ hx0 (by simp [hx_n₂, h])
  have heq_rat :
      (n₁ : ℚ) • natToRat p (rayGenerator hC hτ₁) =
        (n₂ : ℚ) • natToRat p (rayGenerator hC hτ₂) := by
    rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_nsmul, ← hx_n₁, ← hx_n₂]
  have hhull :
      (ℚ ∙₊ natToRat p (rayGenerator hC hτ₁)) = (ℚ ∙₊ natToRat p (rayGenerator hC hτ₂)) := by
    rw [← hull_singleton_smul_eq (u := natToRat p (rayGenerator hC hτ₁)) (Nat.cast_pos.mpr hn₁),
      heq_rat, hull_singleton_smul_eq (Nat.cast_pos.mpr hn₂)]
  obtain ⟨u₁, -, -, h₁⟩ := isExtremalRay_def C τ₁ |>.mp hτ₁
  obtain ⟨u₂, -, -, h₂⟩ := isExtremalRay_def C τ₂ |>.mp hτ₂
  apply hne
  rw [h₁, ← hull_rayGenerator_eq_of_witness hC hτ₁ h₁, hhull,
    hull_rayGenerator_eq_of_witness hC hτ₂ h₂, ← h₂]

private lemma exists_mem_finset_extremalRay_of_hull {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) {s : Finset (Fin p → ℚ)}
    (hs : PointedCone.hull ℚ (s : Set (Fin p → ℚ)) = rationalCone C)
    (hface_s : ∀ v ∈ s, v ≠ 0 ∧ (ℚ ∙₊ v).IsFaceOf (rationalCone C)) :
    ∃ v ∈ s, τ = (ℚ ∙₊ v).latticePoints (natToRat p) := by
  let u : Fin p → ℚ := natToRat p (rayGenerator hC hτ)
  have hu0 : u ≠ 0 := fun h ↦
    rayGenerator_ne_zero hC hτ (natToRat_injective p (h.trans (map_zero _).symm))
  have hface_u : (ℚ ∙₊ u).IsFaceOf (rationalCone C) := isFaceOf_rayGenerator hC hτ
  have hu_hull : u ∈ PointedCone.hull ℚ (s : Set (Fin p → ℚ)) :=
    hs ▸ mem_rationalCone_of_mem (rayGenerator_mem_cone hC hτ)
  obtain ⟨c, hcsupp, hc0, hcsum⟩ := PointedCone.mem_hull_set.mp hu_hull
  have hex_pos : ∃ v ∈ c.support, 0 < c v := by
    by_contra! hall
    refine hu0 ?_
    rw [← hcsum, Finsupp.sum]
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    rw [le_antisymm (hall v hv) (hc0 v), zero_smul]
  obtain ⟨v, hvc, hcv_pos⟩ := hex_pos
  have hvs : v ∈ s := Finset.mem_coe.mp (hcsupp hvc)
  have hsum_mem : ∑ x : ↥c.support, c x.1 • x.1 ∈ ℚ ∙₊ u := by
    have heq : (∑ x : ↥c.support, c x.1 • x.1) = c.sum (fun m r ↦ r • m) := by
      rw [Finsupp.sum, Finset.univ_eq_attach]
      exact Finset.sum_attach c.support (fun m ↦ c m • m)
    rw [heq, hcsum]
    exact PointedCone.subset_hull rfl
  have hv_in_u : v ∈ ℚ ∙₊ u :=
    hface_u.mem_of_sum_smul_mem (ι := ↥c.support)
      (f := fun x : ↥c.support ↦ x.1) (c := fun x : ↥c.support ↦ c x.1)
      (fun x ↦ hs ▸ PointedCone.subset_hull (hcsupp x.2))
      (fun x ↦ hc0 x.1) hsum_mem ⟨v, hvc⟩ hcv_pos
  obtain ⟨r, hr0, hrv⟩ := PointedCone.mem_hull_singleton.mp hv_in_u
  have hr_pos : 0 < r := lt_of_le_of_ne hr0 fun h ↦ (hface_s v hvs).1
    (by subst h; simpa using hrv.symm)
  have hhull_vu : (ℚ ∙₊ v) = (ℚ ∙₊ u) := by
    rw [← hrv]; exact hull_singleton_smul_eq hr_pos
  obtain ⟨w, -, -, hτ_eq⟩ := isExtremalRay_def C τ |>.mp hτ
  have hhull_uw : (ℚ ∙₊ u) = (ℚ ∙₊ w) := hull_rayGenerator_eq_of_witness hC hτ hτ_eq
  exact ⟨v, hvs, by rw [hhull_vu, hhull_uw, hτ_eq]⟩

/-- Every integer polyhedral cone has only finitely many extremal rays. -/
theorem finite_setOf_isExtremalRay {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) : {τ | IsExtremalRay C τ}.Finite := by
  obtain ⟨s, hs, hface_s⟩ :=
    PointedCone.FG.exists_finset_hull_eq_isFaceOf hC.fg_rationalCone hC.salient_rationalCone
  refine (s.finite_toSet.image fun v ↦ (ℚ ∙₊ v).latticePoints (natToRat p)).subset fun τ hτ ↦ ?_
  obtain ⟨v, hvs, hτ_eq⟩ := exists_mem_finset_extremalRay_of_hull hC hτ hs hface_s
  exact ⟨v, hvs, hτ_eq.symm⟩

/-- The rational cone hull of an integer polyhedral cone is the cone hull of its primitive extremal
ray generators. -/
theorem rationalCone_eq_hull_extremalRays {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) :
    rationalCone C =
      PointedCone.hull ℚ
        {u : Fin p → ℚ |
          ∃ (τ : AddSubmonoid (Fin p → ℕ)) (hτ : IsExtremalRay C τ),
            u = natToRat p (rayGenerator hC hτ)} := by
  obtain ⟨s, hs, hface_s⟩ :=
    PointedCone.FG.exists_finset_hull_eq_isFaceOf hC.fg_rationalCone hC.salient_rationalCone
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [← hs]
    refine Submodule.span_le.mpr fun v hvs ↦ ?_
    let τ : AddSubmonoid (Fin p → ℕ) := (ℚ ∙₊ v).latticePoints (natToRat p)
    have hτ : IsExtremalRay C τ := ⟨v, (hface_s v hvs).1, (hface_s v hvs).2, rfl⟩
    have hv_mem : v ∈ ℚ ∙₊ natToRat p (rayGenerator hC hτ) := by
      rw [hull_rayGenerator_eq_of_witness hC hτ rfl]
      exact PointedCone.subset_hull rfl
    refine Submodule.span_mono ?_ hv_mem
    rintro _ rfl
    exact ⟨τ, hτ, rfl⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    exact mem_rationalCone_of_mem (rayGenerator_mem_cone hC hτ)

/-- An integer polyhedral cone `C` has Grothendieck dimension at least `2` if and only if it
possesses at least two distinct extremal rays. -/
theorem two_le_dim_iff_exists_ne_extremalRay {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) :
    2 ≤ AffineAddMonoid.dim C ↔
      ∃ τ₁ τ₂, IsExtremalRay C τ₁ ∧ IsExtremalRay C τ₂ ∧ τ₁ ≠ τ₂ := by
  let _ : IsAffineAddMonoid C := hC.isAffineAddMonoid
  constructor
  · intro hdim
    by_contra! hall
    by_cases hex : ∃ τ, IsExtremalRay C τ
    · obtain ⟨τ₀, hτ₀⟩ := hex
      have hset :
          {u : Fin p → ℚ |
            ∃ (τ : AddSubmonoid (Fin p → ℕ)) (hτ : IsExtremalRay C τ),
              u = natToRat p (rayGenerator hC hτ)} =
            {natToRat p (rayGenerator hC hτ₀)} := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        refine ⟨?_, fun hu ↦ ⟨τ₀, hτ₀, hu⟩⟩
        rintro ⟨τ, hτ, rfl⟩
        have h_eq : τ = τ₀ := hall τ τ₀ hτ hτ₀
        subst h_eq
        rfl
      have hcone : rationalCone C = (ℚ ∙₊ natToRat p (rayGenerator hC hτ₀)) := by
        rw [rationalCone_eq_hull_extremalRays hC, hset]
      have hC_eq : C = τ₀ := by
        obtain ⟨u, -, -, hτ₀_eq⟩ := isExtremalRay_def C τ₀ |>.mp hτ₀
        rw [← (isIntegerPolyhedralCone_iff_fg_and_latticePoints.mp hC).2, hcone,
          hull_rayGenerator_eq_of_witness hC hτ₀ hτ₀_eq, hτ₀_eq]
      have hdim1 : AffineAddMonoid.dim C = 1 := by
        subst hC_eq
        exact (AffineAddMonoid.dim_congr (rayAddEquiv hC hτ₀).symm).trans AffineAddMonoid.dim_nat
      omega
    · push Not at hex
      have hset :
          {u : Fin p → ℚ |
            ∃ (τ : AddSubmonoid (Fin p → ℕ)) (hτ : IsExtremalRay C τ),
              u = natToRat p (rayGenerator hC hτ)} = ∅ := by
        ext u; simp [hex]
      have hcone : rationalCone C = ⊥ := by
        rw [rationalCone_eq_hull_extremalRays hC, hset]
        exact Submodule.span_empty
      have hsub : Subsingleton C := by
        refine ⟨fun a b ↦ Subtype.ext ?_⟩
        have ha : natToRat p a.1 = 0 :=
          (Submodule.mem_bot (R := Nonneg ℚ)).mp (hcone ▸ mem_rationalCone_of_mem a.2)
        have hb : natToRat p b.1 = 0 :=
          (Submodule.mem_bot (R := Nonneg ℚ)).mp (hcone ▸ mem_rationalCone_of_mem b.2)
        exact natToRat_injective p (ha.trans hb.symm)
      have hdim0 : AffineAddMonoid.dim C = 0 :=
        AffineAddMonoid.dim_eq_zero_iff_subsingleton.mpr hsub
      omega
  · rintro ⟨τ₁, τ₂, hτ₁, hτ₂, hne⟩
    let F₁ : AddSubmonoid C := τ₁.comap C.subtype
    have hF₁_sat : F₁.AddSaturated := fun a b hab ↦
      (add_mem_extremalRay_iff hC hτ₁ a.2 b.2).mp hab
    have hF₁_ne : F₁ ≠ ⊤ := fun htop ↦ by
      have hv₂C : rayGenerator hC hτ₂ ∈ C := rayGenerator_mem_cone hC hτ₂
      have hv₂F : (⟨rayGenerator hC hτ₂, hv₂C⟩ : C) ∈ F₁ := htop ▸ AddSubmonoid.mem_top _
      have hv₂_inf : rayGenerator hC hτ₂ ∈ τ₁ ⊓ τ₂ := ⟨hv₂F, rayGenerator_mem hC hτ₂⟩
      rw [inf_extremalRay_eq_bot_of_ne hC hτ₁ hτ₂ hne, AddSubmonoid.mem_bot] at hv₂_inf
      exact rayGenerator_ne_zero hC hτ₂ hv₂_inf
    let eF₁ : F₁ ≃+ τ₁ :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hτ₁.le hC y.2⟩, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl }
    have hdim_F₁ : AffineAddMonoid.dim F₁ = 1 :=
      (AffineAddMonoid.dim_congr (eF₁.trans (rayAddEquiv hC hτ₁).symm)).trans
        AffineAddMonoid.dim_nat
    have hlt := hF₁_sat.dim_lt_dim_of_ne_top hF₁_ne
    omega

end ExtremalRays

/-! ### `C`-Semigroups, Induced Order, Multiplicities, Frobenius Set, and Generators -/

section CSemigroups

/-- The gap set $\mathcal{H}(S) = \mathcal{C} \setminus S$ of an additive submonoid `S` inside a
cone `C`. -/
def gapSet {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  (C : Set (Fin p → ℕ)) \ S

lemma gapSet_def {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) :
    gapSet C S = (C : Set (Fin p → ℕ)) \ S := rfl

@[simp, grind =]
lemma mem_gapSet_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ gapSet C S ↔ x ∈ C ∧ x ∉ S := Iff.rfl

@[simp]
lemma gapSet_self {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) : gapSet C C = ∅ := Set.sdiff_self

/-- An additive submonoid `S` of `Fin p → ℕ` is a `C`-semigroup if `C` is an integer polyhedral
cone, `S` is an affine additive monoid contained in `C`, and the complement `C \ S` is finite. -/
def IsCSemigroup {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) : Prop :=
  IsIntegerPolyhedralCone C ∧ IsAffineAddMonoid S ∧ S ≤ C ∧ (gapSet C S).Finite

lemma isCSemigroup_def {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) :
    IsCSemigroup C S ↔
      IsIntegerPolyhedralCone C ∧ IsAffineAddMonoid S ∧ S ≤ C ∧ (gapSet C S).Finite := Iff.rfl

/-- Ambient integer polyhedral cone projection from `IsCSemigroup C S`. -/
theorem IsCSemigroup.isIntegerPolyhedralCone {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) : IsIntegerPolyhedralCone C := hS.1

/-- Affine additive monoid projection from `IsCSemigroup C S`. -/
theorem IsCSemigroup.isAffineAddMonoid {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) : IsAffineAddMonoid S := hS.2.1

/-- Inclusion `S ≤ C` from `IsCSemigroup C S`. -/
theorem IsCSemigroup.le {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup C S) :
    S ≤ C := hS.2.2.1

/-- Finiteness of the gap set `gapSet C S` from `IsCSemigroup C S`. -/
theorem IsCSemigroup.finite_gapSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) : (gapSet C S).Finite := hS.2.2.2

/-- Every integer polyhedral cone `C` is a `C`-semigroup inside itself. -/
theorem IsIntegerPolyhedralCone.isCSemigroup_self {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) : IsCSemigroup C C :=
  ⟨hC, hC.isAffineAddMonoid, le_rfl, by simp⟩

/-- The partial order $x \leq_S y$ induced by an additive submonoid `S` of `Fin p → ℕ`, defined by
existence of `s ∈ S` with `x + s = y`. -/
def SemigroupLE {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (x y : Fin p → ℕ) : Prop :=
  ∃ s ∈ S, x + s = y

@[simp, grind =]
lemma semigroupLE_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {x y : Fin p → ℕ} :
    SemigroupLE S x y ↔ ∃ s ∈ S, x + s = y := Iff.rfl

/-- Difference characterization of `SemigroupLE S x y` inside `Fin p → ℤ`: `x ≤_S y` holds if and
only if `y - x` is the image of an element of `S` under `natToInt p`. -/
theorem semigroupLE_iff_sub_mem {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {x y : Fin p → ℕ} :
    SemigroupLE S x y ↔ ∃ s ∈ S, natToInt p y - natToInt p x = natToInt p s := by
  refine ⟨fun ⟨s, hs, h⟩ ↦ ⟨s, hs, by subst h; simp⟩, fun ⟨s, hs, hsub⟩ ↦ ⟨s, hs, ?_⟩⟩
  refine natToInt_injective p ?_
  rw [map_add, ← hsub, add_sub_cancel]

/-- Reflexivity of the induced semigroup order `SemigroupLE S`. -/
theorem SemigroupLE.refl {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (x : Fin p → ℕ) :
    SemigroupLE S x x := ⟨0, S.zero_mem, add_zero x⟩

/-- Transitivity of the induced semigroup order `SemigroupLE S`. -/
theorem SemigroupLE.trans {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {x y z : Fin p → ℕ}
    (hxy : SemigroupLE S x y) (hyz : SemigroupLE S y z) : SemigroupLE S x z := by
  obtain ⟨s, hs, rfl⟩ := hxy
  obtain ⟨t, ht, rfl⟩ := hyz
  exact ⟨s + t, S.add_mem hs ht, (add_assoc x s t).symm⟩

/-- Antisymmetry of the induced semigroup order `SemigroupLE S` on `Fin p → ℕ`. -/
theorem SemigroupLE.antisymm {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {x y : Fin p → ℕ}
    (hxy : SemigroupLE S x y) (hyx : SemigroupLE S y x) : x = y := by
  obtain ⟨s, -, h1⟩ := hxy
  obtain ⟨t, -, h2⟩ := hyx
  ext i
  have hi1 : x i + s i = y i := congrFun h1 i
  have hi2 : y i + t i = x i := congrFun h2 i
  omega

/-- Monotonicity of coordinatewise order under `SemigroupLE S`: if `SemigroupLE S x y`, then
`x ≤ y` in `Fin p → ℕ`. -/
theorem SemigroupLE.le {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {x y : Fin p → ℕ}
    (h : SemigroupLE S x y) : x ≤ y := by
  obtain ⟨s, -, rfl⟩ := h
  exact fun i ↦ Nat.le_add_right (x i) (s i)

/-- Coordinatewise inequality `x ≤ y` in `Fin p → ℕ` does not in general imply `SemigroupLE S x y`,
even when `S` is a full-dimensional integer polyhedral cone such as `diagCone`. -/
theorem exists_le_and_not_semigroupLE :
    ∃ x y : Fin 2 → ℕ, x ≤ y ∧ ¬ SemigroupLE diagCone x y := by
  refine ⟨![0, 0], ![0, 1], fun i ↦ by fin_cases i <;> decide, ?_⟩
  rintro ⟨s, hs, hsum⟩
  have hs_eq : s = ![0, 1] := by
    ext i
    have hi := congrFun hsum i
    fin_cases i <;> simpa using hi
  rw [hs_eq, mem_diagCone_iff] at hs
  norm_num at hs

/-- Minimal elements of a subset `A ⊆ (Fin p → ℕ)` with respect to `SemigroupLE S`. -/
def semigroupMinimals {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (A : Set (Fin p → ℕ)) :
    Set (Fin p → ℕ) :=
  {x ∈ A | ∀ y ∈ A, SemigroupLE S y x → y = x}

lemma semigroupMinimals_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (A : Set (Fin p → ℕ)) :
    semigroupMinimals S A = {x ∈ A | ∀ y ∈ A, SemigroupLE S y x → y = x} := rfl

@[simp, grind =]
lemma mem_semigroupMinimals_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    {A : Set (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ semigroupMinimals S A ↔ x ∈ A ∧ ∀ y ∈ A, SemigroupLE S y x → y = x := Iff.rfl

/-- Maximal elements of a subset `A ⊆ (Fin p → ℕ)` with respect to `SemigroupLE S`. -/
def semigroupMaximals {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (A : Set (Fin p → ℕ)) :
    Set (Fin p → ℕ) :=
  {x ∈ A | ∀ y ∈ A, SemigroupLE S x y → y = x}

lemma semigroupMaximals_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (A : Set (Fin p → ℕ)) :
    semigroupMaximals S A = {x ∈ A | ∀ y ∈ A, SemigroupLE S x y → y = x} := rfl

@[simp, grind =]
lemma mem_semigroupMaximals_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    {A : Set (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ semigroupMaximals S A ↔ x ∈ A ∧ ∀ y ∈ A, SemigroupLE S x y → y = x := Iff.rfl

/-- The multiplicity set $\mathfrak{m}(S)$ of an additive submonoid `S` of `Fin p → ℕ`, defined as
the minimal nonzero elements of `S` under `SemigroupLE S`. -/
def multiplicitySet {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  semigroupMinimals S ((S : Set (Fin p → ℕ)) \ {0})

lemma multiplicitySet_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    multiplicitySet S = semigroupMinimals S ((S : Set (Fin p → ℕ)) \ {0}) := rfl

/-- Explicit membership criterion for `multiplicitySet S`. -/
@[grind =]
theorem mem_multiplicitySet_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ multiplicitySet S ↔
      x ∈ S ∧ x ≠ 0 ∧ ∀ y ∈ S, y ≠ 0 → SemigroupLE S y x → y = x := by
  simp only [multiplicitySet_def, mem_semigroupMinimals_iff, Set.mem_sdiff, SetLike.mem_coe,
    Set.mem_singleton_iff, and_imp]
  tauto

/-- The Frobenius set $\mathfrak{F}(S)$ of `S` relative to `C`, defined as the maximal elements of
`gapSet C S` under `SemigroupLE C`. -/
def frobeniusSet {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  semigroupMaximals C (gapSet C S)

lemma frobeniusSet_def {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) :
    frobeniusSet C S = semigroupMaximals C (gapSet C S) := rfl

/-- Explicit membership criterion for `frobeniusSet C S`. -/
@[grind =]
theorem mem_frobeniusSet_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ frobeniusSet C S ↔ x ∈ gapSet C S ∧ ∀ y ∈ gapSet C S, SemigroupLE C x y → y = x :=
  Iff.rfl

/-- Every Frobenius element of `S` in `C` is a gap of `S` in `C`. -/
theorem frobeniusSet_subset_gapSet {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ)) :
    frobeniusSet C S ⊆ gapSet C S := fun _ hx ↦ hx.1

/-- For any `C`-semigroup `S`, the Frobenius set `frobeniusSet C S` is finite. -/
theorem IsCSemigroup.finite_frobeniusSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) : (frobeniusSet C S).Finite :=
  hS.finite_gapSet.subset (frobeniusSet_subset_gapSet C S)

@[simp]
theorem frobeniusSet_self {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) : frobeniusSet C C = ∅ :=
  Set.eq_empty_of_subset (frobeniusSet_subset_gapSet C C) (gapSet_self C)

/-- For a `C`-semigroup `S`, the Frobenius set `frobeniusSet C S` is nonempty if and only if
`S ≠ C`. -/
theorem IsCSemigroup.frobeniusSet_nonempty_iff {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) : (frobeniusSet C S).Nonempty ↔ S ≠ C := by
  constructor
  · rintro ⟨f, hf⟩ rfl
    exact hf.1.2 hf.1.1
  · intro hne
    have hgap_ne : (gapSet C S).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      refine hne (le_antisymm hS.le fun x hxC ↦ ?_)
      by_contra hxS
      have hx_gap : x ∈ gapSet C S := ⟨hxC, hxS⟩
      rwa [hemp] at hx_gap
    let H : Finset (Fin p → ℕ) := hS.finite_gapSet.toFinset
    obtain ⟨f, hfH, hf_max⟩ :=
      Finset.exists_max_image H coordWeight (hS.finite_gapSet.toFinset_nonempty.mpr hgap_ne)
    refine ⟨f, hS.finite_gapSet.mem_toFinset.mp hfH, fun y hy ⟨c, _, hfc⟩ ↦ ?_⟩
    have hle : coordWeight y ≤ coordWeight f := hf_max y (hS.finite_gapSet.mem_toFinset.mpr hy)
    have hsum : coordWeight f + coordWeight c = coordWeight y := by rw [← map_add, hfc]
    have hc0 : c = 0 := coordWeight_eq_zero_iff.mp (by omega)
    rw [← hfc, hc0, add_zero]

/-- For every additive submonoid `S` of `Fin p → ℕ`, the multiplicity set `multiplicitySet S`
generates `S` as an additive submonoid. -/
theorem closure_multiplicitySet {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    AddSubmonoid.closure (multiplicitySet S) = S := by
  refine le_antisymm (AddSubmonoid.closure_le.mpr fun x hx ↦ hx.1.1) ?_
  have hgen : ∀ n : ℕ, ∀ x ∈ S, coordWeight x = n →
      x ∈ AddSubmonoid.closure (multiplicitySet S) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro x hxS hxn
      by_cases hx0 : x = 0
      · exact hx0 ▸ AddSubmonoid.zero_mem _
      · by_cases hxm : x ∈ multiplicitySet S
        · exact AddSubmonoid.subset_closure hxm
        · rw [mem_multiplicitySet_iff] at hxm
          push Not at hxm
          obtain ⟨y, hyS, hy0, ⟨z, hzS, hyz⟩, hyx⟩ := hxm hxS hx0
          have hz0 : z ≠ 0 := fun h ↦ hyx (by rwa [h, add_zero] at hyz)
          have hy_pos : 0 < coordWeight y := coordWeight_pos_iff.mpr hy0
          have hz_pos : 0 < coordWeight z := coordWeight_pos_iff.mpr hz0
          have hsum : coordWeight y + coordWeight z = n := by rw [← map_add, hyz, hxn]
          exact hyz ▸ AddSubmonoid.add_mem _
            (ih (coordWeight y) (by omega) y hyS rfl)
            (ih (coordWeight z) (by omega) z hzS rfl)
  exact fun x hxS ↦ hgen (coordWeight x) x hxS rfl

private lemma list_sum_mem_and_weight_bounds {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    {G : Finset (Fin p → ℕ)} {B : ℕ} (hGC : ∀ g ∈ G, g ∈ C ∧ g ≠ 0)
    (hGB : ∀ g ∈ G, coordWeight g ≤ B) {l : List (Fin p → ℕ)} (hl : ∀ g ∈ l, g ∈ G) :
    l.sum ∈ C ∧ l.length ≤ coordWeight l.sum ∧ coordWeight l.sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons g tl ih =>
    have hgG : g ∈ G := hl g List.mem_cons_self
    obtain ⟨hsumC, hlen_le, hwt_le⟩ := ih fun a ha ↦ hl a (List.mem_cons_of_mem g ha)
    have hg_pos : 1 ≤ coordWeight g := coordWeight_pos_iff.mpr (hGC g hgG).2
    have hg_le : coordWeight g ≤ B := hGB g hgG
    refine ⟨C.add_mem (hGC g hgG).1 hsumC, ?_, ?_⟩
    · simp only [List.length_cons, List.sum_cons, map_add]; omega
    · simp only [List.length_cons, List.sum_cons, map_add, Nat.succ_mul]; omega

/-- Any additive submonoid `S` contained in an integer polyhedral cone `C` with finite gap set
`gapSet C S` has finite multiplicity set `multiplicitySet S`. -/
theorem finite_multiplicitySet_of_le_of_finite_gapSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hSC : S ≤ C) (hfin : (gapSet C S).Finite) :
    (multiplicitySet S).Finite := by
  classical
  obtain ⟨G₀, hG₀⟩ := AddSubmonoid.isAddFG_iff.mp hC.fg
  let G : Finset (Fin p → ℕ) := G₀.erase 0
  have hG_cl : AddSubmonoid.closure (G : Set (Fin p → ℕ)) = C := by
    rw [Finset.coe_erase, AddSubmonoid.closure_sdiff_singleton_zero, hG₀]
  have hGC : ∀ g ∈ G, g ∈ C ∧ g ≠ 0 := fun g hg ↦
    ⟨hG_cl ▸ AddSubmonoid.subset_closure hg, (Finset.mem_erase.mp hg).1⟩
  let B : ℕ := G.sup coordWeight + 1
  have hGB : ∀ g ∈ G, coordWeight g ≤ B := fun g hg ↦
    (Finset.le_sup (f := coordWeight) hg).trans (Nat.le_succ _)
  let H : Finset (Fin p → ℕ) := hfin.toFinset
  let M : ℕ := H.sup coordWeight
  have hM_mem : ∀ w ∈ C, M < coordWeight w → w ∈ S := fun w hwC hwM ↦ by
    by_contra hwS
    have hle : coordWeight w ≤ M :=
      Finset.le_sup (f := coordWeight) (hfin.mem_toFinset.mpr ⟨hwC, hwS⟩)
    omega
  have hex_list : ∀ x ∈ C, ∃ l : List (Fin p → ℕ), (∀ g ∈ l, g ∈ G) ∧ l.sum = x := by
    intro x hxC
    rw [← hG_cl] at hxC
    induction hxC using AddSubmonoid.closure_induction with
    | mem g hg => exact ⟨[g], by simp [Finset.mem_coe.mp hg], by simp⟩
    | zero => exact ⟨[], by simp, by simp⟩
    | add _ _ _ _ iha ihb =>
      obtain ⟨la, hla, rfl⟩ := iha
      obtain ⟨lb, hlb, rfl⟩ := ihb
      exact ⟨la ++ lb, fun g hg ↦ (List.mem_append.mp hg).elim (hla g) (hlb g), List.sum_append⟩
  refine (finite_coordWeight_le p ((2 * M + 2) * B)).subset fun x hxm ↦ ?_
  change coordWeight x ≤ (2 * M + 2) * B
  by_contra hgt
  push Not at hgt
  obtain ⟨hxS, -, hxmin⟩ := mem_multiplicitySet_iff.mp hxm
  obtain ⟨l, hl, rfl⟩ := hex_list x (hSC hxS)
  obtain ⟨-, -, hwt_upper⟩ := list_sum_mem_and_weight_bounds hGC hGB hl
  have hlen : 2 * M + 3 ≤ l.length := by
    by_contra hlen_lt
    have hle_mul : l.length * B ≤ (2 * M + 2) * B := Nat.mul_le_mul_right B (by omega)
    omega
  let l₁ : List (Fin p → ℕ) := l.take (M + 1)
  let l₂ : List (Fin p → ℕ) := l.drop (M + 1)
  have hl₁_sub : ∀ g ∈ l₁, g ∈ G := fun g hg ↦ hl g (List.mem_of_mem_take hg)
  have hl₂_sub : ∀ g ∈ l₂, g ∈ G := fun g hg ↦ hl g (List.mem_of_mem_drop hg)
  obtain ⟨hyC, hy_len, -⟩ := list_sum_mem_and_weight_bounds hGC hGB hl₁_sub
  obtain ⟨hzC, hz_len, -⟩ := list_sum_mem_and_weight_bounds hGC hGB hl₂_sub
  have hl₁_len : l₁.length = M + 1 := List.length_take_of_le (by omega)
  have hl₂_len : M + 2 ≤ l₂.length := by
    dsimp only [l₂]; rw [List.length_drop]; omega
  have hy_wt : M < coordWeight l₁.sum := by
    have h1 : M + 1 ≤ coordWeight l₁.sum := hl₁_len ▸ hy_len
    omega
  have hz_wt : M < coordWeight l₂.sum :=
    lt_of_lt_of_le (by omega : M < M + 2) (hl₂_len.trans hz_len)
  have hyS : l₁.sum ∈ S := hM_mem l₁.sum hyC hy_wt
  have hzS : l₂.sum ∈ S := hM_mem l₂.sum hzC hz_wt
  have hy0 : l₁.sum ≠ 0 := coordWeight_pos_iff.mp (Nat.zero_lt_of_lt hy_wt)
  have hz0 : l₂.sum ≠ 0 := coordWeight_pos_iff.mp (Nat.zero_lt_of_lt hz_wt)
  have hyz : l₁.sum + l₂.sum = l.sum := by rw [← List.sum_append, List.take_append_drop]
  have hy_eq : l₁.sum = l.sum := hxmin l₁.sum hyS hy0 ⟨l₂.sum, hzS, hyz⟩
  have hz_eq0 : l₂.sum = 0 := by
    ext i
    have hi : l₁.sum i + l₂.sum i = l.sum i := congrFun hyz i
    have hyeq : l₁.sum i = l.sum i := congrFun hy_eq i
    change l₂.sum i = 0
    omega
  exact hz0 hz_eq0

/-- Every `C`-semigroup `S` has a finite multiplicity set $\mathfrak{m}(S)$. -/
theorem IsCSemigroup.finite_multiplicitySet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) : (multiplicitySet S).Finite :=
  finite_multiplicitySet_of_le_of_finite_gapSet hS.isIntegerPolyhedralCone hS.le hS.finite_gapSet

/-- Any additive submonoid `S` of an integer polyhedral cone `C` with finite complement `gapSet C S`
is automatically finitely generated (hence affine) and therefore a `C`-semigroup. -/
theorem isCSemigroup_of_finite_gapSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) (hSC : S ≤ C) (hfin : (gapSet C S).Finite) :
    IsCSemigroup C S := by
  have hfin_m : (multiplicitySet S).Finite :=
    finite_multiplicitySet_of_le_of_finite_gapSet hC hSC hfin
  have hfg : S.FG := by
    refine AddSubmonoid.isAddFG_iff.mpr ⟨hfin_m.toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset, closure_multiplicitySet]
  exact ⟨hC, hfg.isAffineAddMonoid, hSC, hfin⟩

/-- Inside an integer polyhedral cone `C`, an additive submonoid `S` is a `C`-semigroup if and only
if `S ≤ C` and `gapSet C S` is finite. -/
theorem isCSemigroup_iff_of_isIntegerPolyhedralCone {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerPolyhedralCone C) :
    IsCSemigroup C S ↔ S ≤ C ∧ (gapSet C S).Finite :=
  ⟨fun h ↦ ⟨h.le, h.finite_gapSet⟩, fun ⟨hSC, hfin⟩ ↦ isCSemigroup_of_finite_gapSet hC hSC hfin⟩

/-- A subset `G` of `Fin p → ℕ` is an inclusion-minimal generating set of `S` if its additive
submonoid closure equals `S` and no proper subset of `G` has closure `S`. -/
def IsMinimalGeneratingSet {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (G : Set (Fin p → ℕ)) : Prop :=
  AddSubmonoid.closure G = S ∧ ∀ T ⊆ G, AddSubmonoid.closure T = S → T = G

lemma isMinimalGeneratingSet_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) (G : Set (Fin p → ℕ)) :
    IsMinimalGeneratingSet S G ↔
      AddSubmonoid.closure G = S ∧ ∀ T ⊆ G, AddSubmonoid.closure T = S → T = G := Iff.rfl

/-- The minimal system of generators $\mathrm{msg}(S)$ of an additive submonoid `S` of `Fin p → ℕ`,
consisting of the nonzero additively indecomposable elements of `S`. -/
def minimalGenerators {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) : Set (Fin p → ℕ) :=
  {x ∈ (S : Set (Fin p → ℕ)) | x ≠ 0 ∧ ∀ y ∈ S, ∀ z ∈ S, y + z = x → y = 0 ∨ z = 0}

lemma minimalGenerators_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    minimalGenerators S =
      {x ∈ (S : Set (Fin p → ℕ)) | x ≠ 0 ∧ ∀ y ∈ S, ∀ z ∈ S, y + z = x → y = 0 ∨ z = 0} := rfl

@[simp, grind =]
lemma mem_minimalGenerators_iff {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)} {x : Fin p → ℕ} :
    x ∈ minimalGenerators S ↔
      x ∈ S ∧ x ≠ 0 ∧ ∀ y ∈ S, ∀ z ∈ S, y + z = x → y = 0 ∨ z = 0 := Iff.rfl

/-- For every additive submonoid `S` of `Fin p → ℕ`, the minimal system of generators
`minimalGenerators S` coincides with the multiplicity set `multiplicitySet S`. -/
theorem minimalGenerators_eq_multiplicitySet {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    minimalGenerators S = multiplicitySet S := by
  ext x
  rw [mem_minimalGenerators_iff, mem_multiplicitySet_iff]
  constructor
  · rintro ⟨hxS, hx0, hirr⟩
    refine ⟨hxS, hx0, fun y hyS hy0 ⟨z, hzS, hyz⟩ ↦ ?_⟩
    rcases hirr y hyS z hzS hyz with rfl | rfl
    · exact (hy0 rfl).elim
    · simpa using hyz
  · rintro ⟨hxS, hx0, hmin⟩
    refine ⟨hxS, hx0, fun y hyS z hzS hyz ↦ ?_⟩
    by_cases hy0 : y = 0
    · exact Or.inl hy0
    · have hyx : y = x := hmin y hyS hy0 ⟨z, hzS, hyz⟩
      refine Or.inr (funext fun i ↦ ?_)
      have hi : y i + z i = x i := congrFun hyz i
      have hyeq : y i = x i := congrFun hyx i
      change z i = 0
      omega

/-- For a `C`-semigroup `S`, the image of `AffineAddMonoid.hilbertBasis S` in `Fin p → ℕ` equals
`minimalGenerators S`. -/
theorem IsCSemigroup.image_hilbertBasis_eq_minimalGenerators {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup C S) :
    (let _ := hS.isAffineAddMonoid
     Subtype.val '' (AffineAddMonoid.hilbertBasis S : Set S)) = minimalGenerators S := by
  let _ : IsAffineAddMonoid S := hS.isAffineAddMonoid
  ext x
  simp only [Set.mem_image, Finset.mem_coe, AffineAddMonoid.mem_hilbertBasis_iff,
    addIrreducible_iff, isAddUnit_iff_eq_zero, Subtype.forall, Subtype.ext_iff,
    AddSubmonoid.coe_zero, AddSubmonoid.coe_add, mem_minimalGenerators_iff]
  exact ⟨fun ⟨⟨_, hyS⟩, ⟨hy0, hyirr⟩, h⟩ ↦
      h ▸ ⟨hyS, hy0, fun a ha b hb hab ↦ hyirr a ha b hb hab.symm⟩,
    fun ⟨hxS, hx0, hxirr⟩ ↦
      ⟨⟨x, hxS⟩, ⟨hx0, fun a ha b hb hab ↦ hxirr a ha b hb hab.symm⟩, rfl⟩⟩

/-- For a `C`-semigroup `S`, the image of `AffineAddMonoid.hilbertBasis S` in `Fin p → ℕ` equals
`multiplicitySet S`. -/
theorem IsCSemigroup.image_hilbertBasis_eq_multiplicitySet {p : ℕ}
    {C S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup C S) :
    (let _ := hS.isAffineAddMonoid
     Subtype.val '' (AffineAddMonoid.hilbertBasis S : Set S)) = multiplicitySet S := by
  let _ : IsAffineAddMonoid S := hS.isAffineAddMonoid
  ext x
  rw [← minimalGenerators_eq_multiplicitySet, ← hS.image_hilbertBasis_eq_minimalGenerators]

/-- For every `C`-semigroup `S`, the minimal system of generators $\mathrm{msg}(S)$ equals the
multiplicity set $\mathfrak{m}(S)$. -/
theorem IsCSemigroup.minimalGenerators_eq_multiplicitySet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) : minimalGenerators S = multiplicitySet S :=
  hS.image_hilbertBasis_eq_minimalGenerators.symm.trans hS.image_hilbertBasis_eq_multiplicitySet

private lemma minimalGenerators_subset_of_closure_eq {p : ℕ} {S : AddSubmonoid (Fin p → ℕ)}
    {T : Set (Fin p → ℕ)} (hT : AddSubmonoid.closure T = S) : minimalGenerators S ⊆ T := by
  intro x hx
  obtain ⟨hxS, hx0, hxirr⟩ := mem_minimalGenerators_iff.mp hx
  refine (AddSubmonoid.closure_induction
    (motive := fun w _ ↦ w ≠ 0 → (∀ y ∈ S, ∀ z ∈ S, y + z = w → y = 0 ∨ z = 0) → w ∈ T)
    (fun t ht _ _ ↦ ht) (fun h ↦ (h rfl).elim)
    (fun a b ha hb iha ihb hab0 hab_irr ↦ ?_) (hT ▸ hxS)) hx0 hxirr
  rcases hab_irr a (hT ▸ ha) b (hT ▸ hb) rfl with rfl | rfl
  · rw [zero_add] at hab0 hab_irr ⊢; exact ihb hab0 hab_irr
  · rw [add_zero] at hab0 hab_irr ⊢; exact iha hab0 hab_irr

/-- A subset `G` of `Fin p → ℕ` is an inclusion-minimal generating set of `S` if and only if
`G = minimalGenerators S`. -/
theorem isMinimalGeneratingSet_iff_eq_minimalGenerators {p : ℕ} (S : AddSubmonoid (Fin p → ℕ))
    {G : Set (Fin p → ℕ)} :
    IsMinimalGeneratingSet S G ↔ G = minimalGenerators S := by
  have hcl_min : AddSubmonoid.closure (minimalGenerators S) = S := by
    rw [minimalGenerators_eq_multiplicitySet, closure_multiplicitySet]
  exact ⟨fun ⟨hG, hmin⟩ ↦
      (hmin (minimalGenerators S) (minimalGenerators_subset_of_closure_eq hG) hcl_min).symm,
    fun h ↦ h ▸ ⟨hcl_min, fun T hT hT_cl ↦
      Set.Subset.antisymm hT (minimalGenerators_subset_of_closure_eq hT_cl)⟩⟩

/-- Every additive submonoid `S` of `Fin p → ℕ` admits a unique inclusion-minimal generating set,
namely `minimalGenerators S`. -/
theorem existsUnique_isMinimalGeneratingSet {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    ∃! G : Set (Fin p → ℕ), IsMinimalGeneratingSet S G :=
  ⟨minimalGenerators S, (isMinimalGeneratingSet_iff_eq_minimalGenerators S).mpr rfl,
    fun _ hG ↦ (isMinimalGeneratingSet_iff_eq_minimalGenerators S).mp hG⟩

/-- The embedding dimension $e(S) = |\mathrm{msg}(S)|$ of an additive submonoid `S` of
`Fin p → ℕ`. -/
noncomputable def cEmbeddingDimension {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) : ℕ :=
  (minimalGenerators S).ncard

lemma cEmbeddingDimension_def {p : ℕ} (S : AddSubmonoid (Fin p → ℕ)) :
    cEmbeddingDimension S = (minimalGenerators S).ncard := rfl

/-! ### Ray Numerical Semigroups Along Extremal Rays -/

/-- The additive submonoid of `ℕ` consisting of natural multiples of `rayGenerator hC hτ` belonging
to `S`. -/
noncomputable def rayNumericalSemigroup {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (S : AddSubmonoid (Fin p → ℕ)) (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) :
    AddSubmonoid ℕ where
  carrier := {n : ℕ | n • rayGenerator hC hτ ∈ S}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change (a + b) • rayGenerator hC hτ ∈ S
    rw [add_nsmul]
    exact S.add_mem ha hb

lemma rayNumericalSemigroup_def {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (S : AddSubmonoid (Fin p → ℕ)) (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) :
    rayNumericalSemigroup S hC hτ =
      { carrier := {n : ℕ | n • rayGenerator hC hτ ∈ S}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb ↦ by
          change (a + b) • rayGenerator hC hτ ∈ S
          rw [add_nsmul]
          exact S.add_mem ha hb } := rfl

@[simp, grind =]
lemma mem_rayNumericalSemigroup_iff {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    {S : AddSubmonoid (Fin p → ℕ)} {hC : IsIntegerPolyhedralCone C} {hτ : IsExtremalRay C τ}
    {n : ℕ} :
    n ∈ rayNumericalSemigroup S hC hτ ↔ n • rayGenerator hC hτ ∈ S := Iff.rfl

/-- For every `C`-semigroup `S` and extremal ray `τ` of `C`, `rayNumericalSemigroup S _ hτ` is a
numerical semigroup in `ℕ`. -/
theorem IsCSemigroup.isNumericalSemigroup_rayNumericalSemigroup {p : ℕ}
    {C τ S : AddSubmonoid (Fin p → ℕ)} (hS : IsCSemigroup C S) (hτ : IsExtremalRay C τ) :
    (rayNumericalSemigroup S hS.isIntegerPolyhedralCone hτ).IsNumericalSemigroup := by
  rw [AddSubmonoid.isNumericalSemigroup_def]
  let v : Fin p → ℕ := rayGenerator hS.isIntegerPolyhedralCone hτ
  have hvC : v ∈ C := rayGenerator_mem_cone hS.isIntegerPolyhedralCone hτ
  have hv_wt : 0 < coordWeight v :=
    coordWeight_pos_iff.mpr (rayGenerator_ne_zero hS.isIntegerPolyhedralCone hτ)
  have hinj : Function.Injective (fun n : ℕ ↦ n • v) := fun a b hab ↦ by
    have hwt : a * coordWeight v = b * coordWeight v := by
      have h1 := congrArg coordWeight hab
      rwa [map_nsmul, map_nsmul, smul_eq_mul, smul_eq_mul] at h1
    exact Nat.eq_of_mul_eq_mul_right hv_wt hwt
  refine (hS.finite_gapSet.preimage hinj.injOn).subset fun n hn ↦ ?_
  simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_rayNumericalSemigroup_iff] at hn
  exact ⟨C.nsmul_mem hvC n, hn⟩

/-- Canonical additive isomorphism `↥(S ⊓ τ) ≃+ ↥(rayNumericalSemigroup S hC hτ)` identifying the
intersection of `S` with an extremal ray `τ` with `rayNumericalSemigroup S hC hτ`. -/
noncomputable def rayInterAddEquiv {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (S : AddSubmonoid (Fin p → ℕ)) (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ) :
    ↥(S ⊓ τ) ≃+ ↥(rayNumericalSemigroup S hC hτ) where
  toFun x :=
    ⟨(rayAddEquiv hC hτ).symm ⟨(x : Fin p → ℕ), x.2.2⟩, by
      rw [mem_rayNumericalSemigroup_iff]
      have h : (rayAddEquiv hC hτ).symm ⟨(x : Fin p → ℕ), x.2.2⟩ • rayGenerator hC hτ =
          (x : Fin p → ℕ) := by
        simpa only [rayAddEquiv_apply] using
          congrArg Subtype.val ((rayAddEquiv hC hτ).apply_symm_apply ⟨(x : Fin p → ℕ), x.2.2⟩)
      rw [h]
      exact x.2.1⟩
  invFun n :=
    ⟨(n : ℕ) • rayGenerator hC hτ,
      ⟨mem_rayNumericalSemigroup_iff.mp n.2, (mem_extremalRay_iff hC hτ).mpr ⟨(n : ℕ), rfl⟩⟩⟩
  left_inv x := Subtype.ext <| by
    simpa only [rayAddEquiv_apply] using
      congrArg Subtype.val ((rayAddEquiv hC hτ).apply_symm_apply ⟨(x : Fin p → ℕ), x.2.2⟩)
  right_inv n := Subtype.ext <| by
    exact rayAddEquiv_symm_nsmul hC hτ (n : ℕ) ((mem_extremalRay_iff hC hτ).mpr ⟨(n : ℕ), rfl⟩)
  map_add' x y := Subtype.ext <| by
    exact map_add (rayAddEquiv hC hτ).symm ⟨(x : Fin p → ℕ), x.2.2⟩ ⟨(y : Fin p → ℕ), y.2.2⟩

@[simp, grind =]
theorem rayInterAddEquiv_apply {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (S : AddSubmonoid (Fin p → ℕ)) (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ)
    (x : ↥(S ⊓ τ)) :
    (rayInterAddEquiv S hC hτ x : ℕ) = (rayAddEquiv hC hτ).symm ⟨(x : Fin p → ℕ), x.2.2⟩ := rfl

@[simp, grind =]
theorem rayInterAddEquiv_symm_apply {p : ℕ} {C τ : AddSubmonoid (Fin p → ℕ)}
    (S : AddSubmonoid (Fin p → ℕ)) (hC : IsIntegerPolyhedralCone C) (hτ : IsExtremalRay C τ)
    (n : rayNumericalSemigroup S hC hτ) :
    ((rayInterAddEquiv S hC hτ).symm n : Fin p → ℕ) = (n : ℕ) • rayGenerator hC hτ := rfl

end CSemigroups

end Papers.arxiv_2409_02299
