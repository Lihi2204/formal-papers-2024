module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jouni Järvinen, Sándor Radeleczki, "The
   structure of rough sets defined by reflexive relations", arXiv:2412.10863,
   https://arxiv.org/abs/2412.10863, DOI: https://doi.org/10.1016/j.ijar.2025.109471. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.CompleteLattice.CompleteIrreducible
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Completion
public import Mathlib.Order.Hom.CompleteLattice
public import Papers.arxiv_2412_10863.RoughApprox

/-!
# Rough Sets, Singletons, and Umadevi's Dedekind--MacNeille Completion

This module formalizes the second half of Section 2 of Jouni Järvinen and Sándor Radeleczki,
*The structure of rough sets defined by reflexive relations* (`arXiv:2412.10863`), defining the
poset of rough sets `RoughSet`, the singleton locus `RoughSet.singletonSet`, Umadevi's complete
lattice `RoughSet.RoughDM`, its order isomorphism with `DedekindCut (RoughSet R)` for arbitrary
binary relations, lattice-theoretic rough-set operations, the subdirect-product representation,
and the join decomposition lemmas.

## Main declarations

- `RoughSet`: the poset `RS = {(X^\DOWN, X^\UP) | X ⊆ U}` ordered coordinatewise, with
  `RoughSet.ofSet`, `RoughSet.toLowerApproxSet`, `RoughSet.toUpperApproxSet`, and
  `RoughSet.lower_subset_upper_of_refl`.
- `RoughSet.singletonSet`: the set `\mathcal{S} = {x | ∃ z, R(x) = {z}}` of singleton-neighborhood
  elements, characterized for reflexive relations (`RoughSet.mem_singletonSet_iff_refl`), by
  singleton lower approximations (`RoughSet.lowerApprox_singleton_of_mem_singletonSet`,
  `RoughSet.lowerApprox_singleton_of_not_mem_singletonSet`), and by `Set.encard`
  (`RoughSet.mem_singletonSet_iff_encard`).
- `RoughSet.RoughDM`: Umadevi's representation of the Dedekind--MacNeille completion `DM(RS)` as a
  complete lattice for an arbitrary binary relation `R`, with embedding `RoughSet.rsToDM`,
  `RoughSet.RoughDM.ofSet`, coordinate formulas `RoughSet.prop_uma_operations_sInf` and
  `RoughSet.prop_uma_operations_sSup`, De Morgan involution `RoughSet.RoughDM.dmInv`, join- and
  meet-density `RoughSet.isSupDense_range_rsToDM` and `RoughSet.isInfDense_range_rsToDM`, and the
  order isomorphism `RoughSet.RoughDM.orderIsoDedekindCut : RoughDM R ≃o DedekindCut (RoughSet R)`.
- `RoughSet.roughSet_sup_eq_lowerApprox_flip`, `RoughSet.roughSet_sup_eq_upperApprox`,
  `RoughSet.roughSet_inf_eq_repaired`, `RoughSet.roughSet_dmInv_eq`, and
  `RoughSet.errata_exa_set_operations_meet_counterexample`: the rough-set join, repaired meet, and
  complement identities together with a counterexample to the union typo in the source meet
  formula.
- `RoughSet.RoughDM.fstHom`, `RoughSet.RoughDM.sndHom`, `RoughSet.RoughDM.toProdHom`: the subdirect
  product homomorphisms from `RoughDM R` into `LowerApproxSet R × UpperApproxSet R`.
- `RoughSet.RoughDM.iSup_sup_iSup_fst_eq`, `RoughSet.RoughDM.iSup_sup_iSup_snd_eq`,
  `RoughSet.RoughDM.eq_sup_biSup`, `RoughSet.RoughDM.eq_biSup_of_refl`: join-combining and
  canonical join-decomposition formulas in `RoughDM R`.

## Source correspondence

- `main.tex`, Section 2 (`\label{Sec:BasicDefinitions}`,
  lines 338–572):
  - Rough sets `RS` (lines 342–360): `RoughSet`, `RoughSet.le_def`, `RoughSet.mk_le_mk`,
    `RoughSet.ofSet`, `RoughSet.lower_ofSet`, `RoughSet.upper_ofSet`,
    `RoughSet.toLowerApproxSet`, `RoughSet.toUpperApproxSet`,
    `RoughSet.lower_subset_upper_of_refl`.
  - Singletons `\mathcal{S}` (lines 366–371): `RoughSet.singletonSet`,
    `RoughSet.singletonSet_def`, `RoughSet.mem_singletonSet_iff`,
    `RoughSet.mem_singletonSet_iff_refl`, `RoughSet.lowerApprox_singleton_of_mem_singletonSet`,
    `RoughSet.lowerApprox_singleton_of_not_mem_singletonSet`,
    `RoughSet.mem_singletonSet_iff_encard`.
  - Umadevi's completion `DM(RS)` and `prop:uma_operations` (lines 361–377): `RoughSet.RoughDM`,
    `RoughSet.rsToDM`, `RoughSet.RoughDM.ofSet`, `RoughSet.prop_uma_operations_sInf`,
    `RoughSet.prop_uma_operations_sSup`, `RoughSet.RoughDM.dmInv`,
    `RoughSet.isSupDense_range_rsToDM`, `RoughSet.isInfDense_range_rsToDM`,
    `RoughSet.RoughDM.orderIsoDedekindCut`, `RoughSet.RoughDM.orderIsoDedekindCut_rsToDM`.
  - `Exa:set_operations` (lines 394–420): `RoughSet.roughSet_sup_eq_lowerApprox_flip`,
    `RoughSet.roughSet_sup_eq_upperApprox`, `RoughSet.roughSet_inf_eq_repaired`,
    `RoughSet.roughSet_dmInv_eq`, `RoughSet.errata_exa_set_operations_meet_counterexample`.
  - `Prop:Completion` (lines 432–449): `RoughSet.RoughDM.fstHom`,
    `RoughSet.RoughDM.fstHom_surjective`, `RoughSet.RoughDM.sndHom`,
    `RoughSet.RoughDM.sndHom_surjective`, `RoughSet.RoughDM.toProdHom`,
    `RoughSet.RoughDM.toProdHom_injective`.
  - `lem:helper` (lines 455–498): `RoughSet.RoughDM.iSup_sup_iSup_fst_eq`,
    `RoughSet.RoughDM.iSup_sup_iSup_snd_eq`.
  - `lem:rule` (lines 501–571): `RoughSet.RoughDM.eq_sup_biSup`,
    `RoughSet.RoughDM.eq_biSup_of_refl`.
-/

@[expose] public section

open Function OrderDual Set

namespace Papers.arxiv_2412_10863

section RoughSetStructure

open RoughSet

variable {U : Type*}

/-- A rough set determined by a binary relation `R` on `U`, represented as a pair
`(X^\DOWN, X^\UP)` for some subset `X ⊆ U`. -/
@[ext]
structure RoughSet (R : U → U → Prop) where
  /-- The lower-approximation coordinate `X^\DOWN`. -/
  lower : Set U
  /-- The upper-approximation coordinate `X^\UP`. -/
  upper : Set U
  /-- Witness that `(lower, upper) = (X^\DOWN, X^\UP)` for some subset `X ⊆ U`. -/
  exists_subset : ∃ X : Set U, lowerApprox R X = lower ∧ upperApprox R X = upper

end RoughSetStructure

namespace RoughSet

section RoughSetsAndSingletons

variable {U : Type*} {R : U → U → Prop}

/-- Coordinatewise partial order on `RoughSet R`. -/
instance : PartialOrder (RoughSet R) where
  le x y := x.lower ⊆ y.lower ∧ x.upper ⊆ y.upper
  le_refl _ := ⟨Subset.rfl, Subset.rfl⟩
  le_trans _ _ _ hxy hyz := ⟨hxy.1.trans hyz.1, hxy.2.trans hyz.2⟩
  le_antisymm _ _ hxy hyx := RoughSet.ext (hxy.1.antisymm hyx.1) (hxy.2.antisymm hyx.2)

/-- Coordinatewise characterization of `≤` on `RoughSet R`. -/
theorem le_def (x y : RoughSet R) : x ≤ y ↔ x.lower ⊆ y.lower ∧ x.upper ⊆ y.upper :=
  Iff.rfl

@[simp, grind =]
theorem mk_le_mk {l₁ u₁ l₂ u₂ : Set U}
    (h₁ : ∃ X : Set U, lowerApprox R X = l₁ ∧ upperApprox R X = u₁)
    (h₂ : ∃ X : Set U, lowerApprox R X = l₂ ∧ upperApprox R X = u₂) :
    (⟨l₁, u₁, h₁⟩ : RoughSet R) ≤ ⟨l₂, u₂, h₂⟩ ↔ l₁ ⊆ l₂ ∧ u₁ ⊆ u₂ :=
  Iff.rfl

/-- Construct the rough set `(X^\DOWN, X^\UP)` associated to a subset `X : Set U`. -/
def ofSet (R : U → U → Prop) (X : Set U) : RoughSet R :=
  ⟨lowerApprox R X, upperApprox R X, X, rfl, rfl⟩

@[simp, grind =]
theorem lower_ofSet (R : U → U → Prop) (X : Set U) :
    (ofSet R X).lower = lowerApprox R X :=
  rfl

@[simp, grind =]
theorem upper_ofSet (R : U → U → Prop) (X : Set U) :
    (ofSet R X).upper = upperApprox R X :=
  rfl

/-- `RoughSet.ofSet R` is monotone with respect to subset inclusion. -/
theorem ofSet_mono (R : U → U → Prop) : Monotone (ofSet R) :=
  fun _ _ hXY ↦ ⟨lowerApprox_mono R hXY, upperApprox_mono R hXY⟩

/-- Default inhabited element `ofSet R ∅` of `RoughSet R`. -/
instance : Inhabited (RoughSet R) :=
  ⟨ofSet R ∅⟩

/-- Forget the upper coordinate of a rough set to view its lower coordinate in `LowerApproxSet R`.
-/
def toLowerApproxSet (x : RoughSet R) : LowerApproxSet R :=
  ⟨x.lower, by
    rcases x with ⟨_, _, X, rfl, _⟩
    exact ⟨X, rfl⟩⟩

@[simp, grind =]
theorem coe_toLowerApproxSet (x : RoughSet R) :
    (x.toLowerApproxSet : Set U) = x.lower :=
  rfl

@[simp]
theorem toLowerApproxSet_ofSet (R : U → U → Prop) (X : Set U) :
    (ofSet R X).toLowerApproxSet = LowerApproxSet.ofSet R X :=
  rfl

/-- Forget the lower coordinate of a rough set to view its upper coordinate in `UpperApproxSet R`.
-/
def toUpperApproxSet (x : RoughSet R) : UpperApproxSet R :=
  ⟨x.upper, by
    rcases x with ⟨_, _, X, _, rfl⟩
    exact ⟨X, rfl⟩⟩

@[simp, grind =]
theorem coe_toUpperApproxSet (x : RoughSet R) :
    (x.toUpperApproxSet : Set U) = x.upper :=
  rfl

@[simp]
theorem toUpperApproxSet_ofSet (R : U → U → Prop) (X : Set U) :
    (ofSet R X).toUpperApproxSet = UpperApproxSet.ofSet R X :=
  rfl

/-- For a reflexive relation `R`, every rough set satisfies `x.lower ⊆ x.upper`. -/
theorem lower_subset_upper_of_refl [Std.Refl R] (x : RoughSet R) : x.lower ⊆ x.upper := by
  rcases x with ⟨_, _, X, rfl, rfl⟩
  exact (lowerApprox_subset_of_refl R X).trans (subset_upperApprox_of_refl R X)

/-- The singleton locus `\mathcal{S} = {x ∈ U | ∃ z ∈ U, R(x) = {z}}` of elements with a
singleton `R`-neighborhood. -/
def singletonSet (R : U → U → Prop) : Set U :=
  {x : U | ∃ z : U, relNbh R x = {z}}

/-- Definitional unfolding of `RoughSet.singletonSet`. -/
theorem singletonSet_def (R : U → U → Prop) :
    singletonSet R = {x : U | ∃ z : U, relNbh R x = {z}} :=
  rfl

@[simp, grind =]
theorem mem_singletonSet_iff {R : U → U → Prop} {x : U} :
    x ∈ singletonSet R ↔ ∃ z : U, relNbh R x = {z} :=
  Iff.rfl

/-- For a reflexive relation `R`, `x ∈ singletonSet R` if and only if `R(x) = {x}`. -/
theorem mem_singletonSet_iff_refl {R : U → U → Prop} [Std.Refl R] {x : U} :
    x ∈ singletonSet R ↔ relNbh R x = {x} := by
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ ⟨x, h⟩⟩
  have hx : x ∈ ({z} : Set U) := hz ▸ mem_relNbh_self R x
  rw [mem_singleton_iff] at hx
  rw [← hx] at hz
  exact hz

/-- For a reflexive relation `R`, if `x ∈ singletonSet R`, then `{x}^\DOWN = {x}`. -/
theorem lowerApprox_singleton_of_mem_singletonSet {R : U → U → Prop} [Std.Refl R] {x : U}
    (hx : x ∈ singletonSet R) : lowerApprox R {x} = {x} := by
  rw [mem_singletonSet_iff_refl] at hx
  ext y
  refine ⟨fun hy ↦ lowerApprox_subset_of_refl R {x} hy, fun hy ↦ ?_⟩
  rw [mem_singleton_iff] at hy
  rw [hy, mem_lowerApprox, hx]

/-- For a reflexive relation `R`, if `x ∉ singletonSet R`, then `{x}^\DOWN = ∅`. -/
theorem lowerApprox_singleton_of_not_mem_singletonSet {R : U → U → Prop} [Std.Refl R] {x : U}
    (hx : x ∉ singletonSet R) : lowerApprox R {x} = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro y hy
  have hyx : y = x := lowerApprox_subset_of_refl R {x} hy
  subst hyx
  apply hx
  rw [mem_singletonSet_iff_refl]
  exact subset_antisymm hy (singleton_subset_iff.mpr (mem_relNbh_self R y))

/-- Membership in `singletonSet R` is equivalent to `R(x)` having extended cardinality `1`. -/
theorem mem_singletonSet_iff_encard {R : U → U → Prop} {x : U} :
    x ∈ singletonSet R ↔ (relNbh R x).encard = 1 := by
  rw [mem_singletonSet_iff, encard_eq_one]

end RoughSetsAndSingletons

section UmadeviCompletion

variable {U : Type*}

/-- Umadevi's representation `DM(RS)` of the Dedekind--MacNeille completion of `RoughSet R`,
consisting of pairs `(A, B) ∈ LowerApproxSet R × UpperApproxSet R` such that
`A^{\Up\UP} ⊆ B` and `A ∩ \mathcal{S} = B ∩ \mathcal{S}`. -/
@[ext]
structure RoughDM (R : U → U → Prop) where
  /-- The lower-approximation coordinate in `\wp(U)^\DOWN`. -/
  fst : LowerApproxSet R
  /-- The upper-approximation coordinate in `\wp(U)^\UP`. -/
  snd : UpperApproxSet R
  /-- Compatibility condition `A^{\Up\UP} ⊆ B`. -/
  upper_flip_upper_subset : upperApprox R (upperApprox (flip R) (fst : Set U)) ⊆ snd
  /-- Singleton agreement condition `A ∩ \mathcal{S} = B ∩ \mathcal{S}`. -/
  inter_singletonSet_eq : (fst : Set U) ∩ singletonSet R = (snd : Set U) ∩ singletonSet R

namespace RoughDM

variable {R : U → U → Prop}

/-- Coordinatewise partial order on `RoughDM R`. -/
instance : PartialOrder (RoughDM R) where
  le p q := p.fst ≤ q.fst ∧ p.snd ≤ q.snd
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ hpq hqr := ⟨hpq.1.trans hqr.1, hpq.2.trans hqr.2⟩
  le_antisymm _ _ hpq hqp := RoughDM.ext (hpq.1.antisymm hqp.1) (hpq.2.antisymm hqp.2)

/-- Coordinatewise characterization of `≤` on `RoughDM R`. -/
theorem le_iff (p q : RoughDM R) : p ≤ q ↔ p.fst ≤ q.fst ∧ p.snd ≤ q.snd :=
  Iff.rfl

/-- Set-inclusion characterization of `≤` on `RoughDM R`. -/
theorem le_iff_coe (p q : RoughDM R) :
    p ≤ q ↔ (p.fst : Set U) ⊆ q.fst ∧ (p.snd : Set U) ⊆ q.snd :=
  Iff.rfl

@[simp, grind =]
theorem mk_le_mk {a₁ a₂ : LowerApproxSet R} {b₁ b₂ : UpperApproxSet R}
    (h₁ : upperApprox R (upperApprox (flip R) (a₁ : Set U)) ⊆ b₁)
    (hs₁ : (a₁ : Set U) ∩ singletonSet R = (b₁ : Set U) ∩ singletonSet R)
    (h₂ : upperApprox R (upperApprox (flip R) (a₂ : Set U)) ⊆ b₂)
    (hs₂ : (a₂ : Set U) ∩ singletonSet R = (b₂ : Set U) ∩ singletonSet R) :
    (⟨a₁, b₁, h₁, hs₁⟩ : RoughDM R) ≤ ⟨a₂, b₂, h₂, hs₂⟩ ↔ a₁ ≤ a₂ ∧ b₁ ≤ b₂ :=
  Iff.rfl

/-- Closure of `upper_flip_upper_subset` under arbitrary infima in `LowerApproxSet R` and
`UpperApproxSet R`. -/
theorem sInf_upper_flip_upper_subset (S : Set (RoughDM R)) :
    upperApprox R (upperApprox (flip R) ((sInf (fst '' S) : LowerApproxSet R) : Set U)) ⊆
      ((sInf (snd '' S) : UpperApproxSet R) : Set U) := by
  rw [LowerApproxSet.coe_sInf, UpperApproxSet.coe_sInf]
  refine upperApprox_mono R ?_
  calc
    upperApprox (flip R) (⋂ A ∈ fst '' S, (A : Set U))
        ⊆ ⋂ B ∈ snd '' S, lowerApprox (flip R) (B : Set U) := by
      refine subset_iInter₂ fun B hB ↦ ?_
      rcases hB with ⟨p, hpS, rfl⟩
      have hpf : (⋂ A ∈ fst '' S, (A : Set U)) ⊆ (p.fst : Set U) :=
        biInter_subset_of_mem (mem_image_of_mem fst hpS)
      have hsub := upperApprox_mono (flip R) hpf
      exact hsub.trans ((galoisConnection_upperApprox_lowerApprox_flip R).le_iff_le.mp
        p.upper_flip_upper_subset)
    _ = lowerApprox (flip R) (⋂ B ∈ snd '' S, (B : Set U)) := by
      have hImg :
          (⋂ B ∈ snd '' S, (B : Set U)) =
            ⋂₀ ((fun B : UpperApproxSet R ↦ (B : Set U)) '' (snd '' S)) := by
        rw [sInter_image]
      rw [hImg, lowerApprox_sInter]
      ext y
      simp

/-- Closure of `inter_singletonSet_eq` under arbitrary infima in `LowerApproxSet R` and
`UpperApproxSet R`. -/
theorem sInf_inter_singletonSet_eq (S : Set (RoughDM R)) :
    ((sInf (fst '' S) : LowerApproxSet R) : Set U) ∩ singletonSet R =
      ((sInf (snd '' S) : UpperApproxSet R) : Set U) ∩ singletonSet R := by
  rw [LowerApproxSet.coe_sInf, UpperApproxSet.coe_sInf]
  ext x
  simp only [mem_inter_iff, mem_iInter, mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, mem_singletonSet_iff]
  constructor
  · rintro ⟨hx, z, hzx⟩
    refine ⟨?_, z, hzx⟩
    have hzmem : z ∈ relNbh R x := hzx ▸ mem_singleton z
    refine mem_upperApprox.mpr ⟨z, hzmem, mem_lowerApprox.mpr ?_⟩
    intro w hwx
    rw [mem_iInter₂]
    intro B hBS
    rcases hBS with ⟨p, hpS, rfl⟩
    have hxp : x ∈ (p.fst : Set U) := hx p hpS
    have hxs : x ∈ (p.fst : Set U) ∩ singletonSet R := ⟨hxp, z, hzx⟩
    rw [p.inter_singletonSet_eq] at hxs
    have hxB : x ∈ upperApprox R (lowerApprox (flip R) (p.snd : Set U)) := by
      rw [UpperApproxSet.upperApprox_lowerApprox_flip_coe]
      exact hxs.1
    rcases mem_upperApprox.mp hxB with ⟨u, hux, huB⟩
    have huz : u = z := by
      have : u ∈ ({z} : Set U) := hzx ▸ hux
      exact mem_singleton_iff.mp this
    exact (huz ▸ huB) hwx
  · rintro ⟨hx, z, hzx⟩
    refine ⟨fun p hpS ↦ ?_, z, hzx⟩
    rcases mem_upperApprox.mp hx with ⟨u, hux, huB⟩
    have huz : u = z := by
      have : u ∈ ({z} : Set U) := hzx ▸ hux
      exact mem_singleton_iff.mp this
    have hzB : z ∈ lowerApprox (flip R) (⋂ B ∈ snd '' S, (B : Set U)) := huz ▸ huB
    have hxz : x ∈ relNbh (flip R) z := by
      have : z ∈ relNbh R x := hzx ▸ mem_singleton z
      exact this
    have hxS : x ∈ ⋂ B ∈ snd '' S, (B : Set U) := hzB hxz
    have hxp : x ∈ (p.snd : Set U) :=
      mem_iInter₂.mp hxS p.snd (mem_image_of_mem snd hpS)
    have hxs : x ∈ (p.snd : Set U) ∩ singletonSet R := ⟨hxp, z, hzx⟩
    rw [← p.inter_singletonSet_eq] at hxs
    exact hxs.1

/-- Closure of `upper_flip_upper_subset` under arbitrary suprema in `LowerApproxSet R` and
`UpperApproxSet R`. -/
theorem sSup_upper_flip_upper_subset (S : Set (RoughDM R)) :
    upperApprox R (upperApprox (flip R) ((sSup (fst '' S) : LowerApproxSet R) : Set U)) ⊆
      ((sSup (snd '' S) : UpperApproxSet R) : Set U) := by
  rw [LowerApproxSet.coe_sSup, UpperApproxSet.coe_sSup]
  have h1 :
      upperApprox (flip R)
        (lowerApprox R (upperApprox (flip R) (⋃ A ∈ fst '' S, (A : Set U)))) =
        upperApprox (flip R) (⋃ A ∈ fst '' S, (A : Set U)) :=
    upperApprox_flip_lowerApprox_upperApprox_flip R _
  rw [h1]
  simp_rw [upperApprox_iUnion]
  refine iUnion₂_subset fun A hA ↦ ?_
  rcases hA with ⟨p, hpS, rfl⟩
  exact p.upper_flip_upper_subset.trans (subset_biUnion_of_mem (mem_image_of_mem snd hpS))

/-- Closure of `inter_singletonSet_eq` under arbitrary suprema in `LowerApproxSet R` and
`UpperApproxSet R`. -/
theorem sSup_inter_singletonSet_eq (S : Set (RoughDM R)) :
    ((sSup (fst '' S) : LowerApproxSet R) : Set U) ∩ singletonSet R =
      ((sSup (snd '' S) : UpperApproxSet R) : Set U) ∩ singletonSet R := by
  rw [LowerApproxSet.coe_sSup, UpperApproxSet.coe_sSup]
  ext x
  simp only [mem_inter_iff, mem_iUnion, mem_image, exists_prop, exists_exists_and_eq_and,
    mem_singletonSet_iff]
  constructor
  · rintro ⟨hx, z, hzx⟩
    refine ⟨?_, z, hzx⟩
    have hzmem : z ∈ relNbh R x := hzx ▸ mem_singleton z
    have hzUp : z ∈ upperApprox (flip R) (⋃ A ∈ fst '' S, (A : Set U)) := hx hzmem
    rcases mem_upperApprox.mp hzUp with ⟨w, hwz, hwU⟩
    rcases mem_iUnion₂.mp hwU with ⟨A, ⟨p, hpS, rfl⟩, hwp⟩
    have hzA : z ∈ upperApprox (flip R) (p.fst : Set U) :=
      mem_upperApprox.mpr ⟨w, hwz, hwp⟩
    have hxA : x ∈ upperApprox R (upperApprox (flip R) (p.fst : Set U)) :=
      mem_upperApprox.mpr ⟨z, hzmem, hzA⟩
    exact ⟨p, hpS, p.upper_flip_upper_subset hxA⟩
  · rintro ⟨⟨p, hpS, hxp⟩, z, hzx⟩
    refine ⟨?_, z, hzx⟩
    have hxs : x ∈ (p.snd : Set U) ∩ singletonSet R := ⟨hxp, z, hzx⟩
    rw [← p.inter_singletonSet_eq] at hxs
    exact subset_lowerApprox_upperApprox_flip R _
      (mem_biUnion (mem_image_of_mem fst hpS) hxs.1)

private lemma inf_fst_eq (p q : RoughDM R) : p.fst ⊓ q.fst = sInf (fst '' {p, q}) := by
  rw [image_pair, sInf_pair]

private lemma inf_snd_eq (p q : RoughDM R) : p.snd ⊓ q.snd = sInf (snd '' {p, q}) := by
  rw [image_pair, sInf_pair]

private lemma sup_fst_eq (p q : RoughDM R) : p.fst ⊔ q.fst = sSup (fst '' {p, q}) := by
  rw [image_pair, sSup_pair]

private lemma sup_snd_eq (p q : RoughDM R) : p.snd ⊔ q.snd = sSup (snd '' {p, q}) := by
  rw [image_pair, sSup_pair]

/-- `RoughDM R` is a complete lattice with coordinatewise meets and closed joins for any binary
relation `R`. -/
instance : CompleteLattice (RoughDM R) where
  inf p q := ⟨p.fst ⊓ q.fst, p.snd ⊓ q.snd,
    by simpa only [inf_fst_eq, inf_snd_eq] using sInf_upper_flip_upper_subset {p, q},
    by simpa only [inf_fst_eq, inf_snd_eq] using sInf_inter_singletonSet_eq {p, q}⟩
  inf_le_left _ _ := ⟨inf_le_left, inf_le_left⟩
  inf_le_right _ _ := ⟨inf_le_right, inf_le_right⟩
  le_inf _ _ _ hp hq := ⟨le_inf hp.1 hq.1, le_inf hp.2 hq.2⟩
  sup p q := ⟨p.fst ⊔ q.fst, p.snd ⊔ q.snd,
    by simpa only [sup_fst_eq, sup_snd_eq] using sSup_upper_flip_upper_subset {p, q},
    by simpa only [sup_fst_eq, sup_snd_eq] using sSup_inter_singletonSet_eq {p, q}⟩
  le_sup_left _ _ := ⟨le_sup_left, le_sup_left⟩
  le_sup_right _ _ := ⟨le_sup_right, le_sup_right⟩
  sup_le _ _ _ hp hq := ⟨sup_le hp.1 hq.1, sup_le hp.2 hq.2⟩
  top := ⟨⊤, ⊤,
    by simpa only [image_empty, sInf_empty] using sInf_upper_flip_upper_subset (R := R) ∅,
    by simpa only [image_empty, sInf_empty] using sInf_inter_singletonSet_eq (R := R) ∅⟩
  le_top _ := ⟨le_top, le_top⟩
  bot := ⟨⊥, ⊥,
    by simpa only [image_empty, sSup_empty] using sSup_upper_flip_upper_subset (R := R) ∅,
    by simpa only [image_empty, sSup_empty] using sSup_inter_singletonSet_eq (R := R) ∅⟩
  bot_le _ := ⟨bot_le, bot_le⟩
  sInf S := ⟨sInf (fst '' S), sInf (snd '' S),
    sInf_upper_flip_upper_subset S, sInf_inter_singletonSet_eq S⟩
  isGLB_sInf S :=
    ⟨fun _ hp ↦ ⟨sInf_le (mem_image_of_mem fst hp), sInf_le (mem_image_of_mem snd hp)⟩,
      fun _ hq ↦ ⟨le_sInf fun _ ⟨_, hp, h⟩ ↦ h ▸ (hq hp).1,
        le_sInf fun _ ⟨_, hp, h⟩ ↦ h ▸ (hq hp).2⟩⟩
  sSup S := ⟨sSup (fst '' S), sSup (snd '' S),
    sSup_upper_flip_upper_subset S, sSup_inter_singletonSet_eq S⟩
  isLUB_sSup S :=
    ⟨fun _ hp ↦ ⟨le_sSup (mem_image_of_mem fst hp), le_sSup (mem_image_of_mem snd hp)⟩,
      fun _ hq ↦ ⟨sSup_le fun _ ⟨_, hp, h⟩ ↦ h ▸ (hq hp).1,
        sSup_le fun _ ⟨_, hp, h⟩ ↦ h ▸ (hq hp).2⟩⟩

/-- Default inhabited element `⊥` of `RoughDM R`. -/
instance : Inhabited (RoughDM R) :=
  ⟨⊥⟩

@[simp, grind =]
theorem fst_sInf (S : Set (RoughDM R)) : (sInf S).fst = sInf (fst '' S) :=
  rfl

@[simp, grind =]
theorem snd_sInf (S : Set (RoughDM R)) : (sInf S).snd = sInf (snd '' S) :=
  rfl

@[simp, grind =]
theorem fst_iInf {ι : Sort*} (f : ι → RoughDM R) : (⨅ i, f i).fst = ⨅ i, (f i).fst := by
  rw [iInf, iInf, fst_sInf, ← Set.range_comp]
  rfl

@[simp, grind =]
theorem snd_iInf {ι : Sort*} (f : ι → RoughDM R) : (⨅ i, f i).snd = ⨅ i, (f i).snd := by
  rw [iInf, iInf, snd_sInf, ← Set.range_comp]
  rfl

@[simp, grind =]
theorem fst_sSup (S : Set (RoughDM R)) : (sSup S).fst = sSup (fst '' S) :=
  rfl

@[simp, grind =]
theorem snd_sSup (S : Set (RoughDM R)) : (sSup S).snd = sSup (snd '' S) :=
  rfl

@[simp, grind =]
theorem fst_iSup {ι : Sort*} (f : ι → RoughDM R) : (⨆ i, f i).fst = ⨆ i, (f i).fst := by
  rw [iSup, iSup, fst_sSup, ← Set.range_comp]
  rfl

@[simp, grind =]
theorem snd_iSup {ι : Sort*} (f : ι → RoughDM R) : (⨆ i, f i).snd = ⨆ i, (f i).snd := by
  rw [iSup, iSup, snd_sSup, ← Set.range_comp]
  rfl

@[simp, grind =]
theorem fst_inf (p q : RoughDM R) : (p ⊓ q).fst = p.fst ⊓ q.fst :=
  rfl

@[simp, grind =]
theorem snd_inf (p q : RoughDM R) : (p ⊓ q).snd = p.snd ⊓ q.snd :=
  rfl

@[simp, grind =]
theorem fst_sup (p q : RoughDM R) : (p ⊔ q).fst = p.fst ⊔ q.fst :=
  rfl

@[simp, grind =]
theorem snd_sup (p q : RoughDM R) : (p ⊔ q).snd = p.snd ⊔ q.snd :=
  rfl

@[simp, grind =]
theorem fst_bot : (⊥ : RoughDM R).fst = ⊥ :=
  rfl

@[simp, grind =]
theorem snd_bot : (⊥ : RoughDM R).snd = ⊥ :=
  rfl

@[simp, grind =]
theorem fst_top : (⊤ : RoughDM R).fst = ⊤ :=
  rfl

@[simp, grind =]
theorem snd_top : (⊤ : RoughDM R).snd = ⊤ :=
  rfl

/-- For a reflexive relation `R`, the first coordinate of `⊥ : RoughDM R` is empty. -/
theorem coe_fst_bot_of_refl [Std.Refl R] : ((⊥ : RoughDM R).fst : Set U) = ∅ := by
  rw [fst_bot, LowerApproxSet.coe_bot_of_refl]

/-- For a reflexive relation `R`, the second coordinate of `⊤ : RoughDM R` is `Set.univ`. -/
theorem coe_snd_top_of_refl [Std.Refl R] : ((⊤ : RoughDM R).snd : Set U) = univ := by
  rw [snd_top, UpperApproxSet.coe_top_of_refl]

end RoughDM

/-- Canonical order embedding `RoughSet R ↪o RoughDM R`. -/
def rsToDM (R : U → U → Prop) : RoughSet R ↪o RoughDM R :=
  OrderEmbedding.ofMapLEIff
    (fun x ↦ ⟨x.toLowerApproxSet, x.toUpperApproxSet, by
      rcases x with ⟨_, _, X, rfl, rfl⟩
      exact upperApprox_mono R (upperApprox_flip_lowerApprox_subset R X), by
      rcases x with ⟨_, _, X, rfl, rfl⟩
      ext y
      simp only [RoughSet.coe_toLowerApproxSet, RoughSet.coe_toUpperApproxSet, mem_inter_iff,
        mem_singletonSet_iff, mem_lowerApprox, mem_upperApprox]
      constructor
      · rintro ⟨hy, z, hz⟩
        refine ⟨⟨z, hz ▸ mem_singleton z, hy (hz ▸ mem_singleton z)⟩, z, hz⟩
      · rintro ⟨⟨w, hwy, hwX⟩, z, hz⟩
        refine ⟨fun u hu ↦ ?_, z, hz⟩
        have huw : u = w := by
          have huz : u ∈ ({z} : Set U) := hz ▸ hu
          have hwz : w ∈ ({z} : Set U) := hz ▸ hwy
          exact (mem_singleton_iff.mp huz).trans (mem_singleton_iff.mp hwz).symm
        exact huw ▸ hwX⟩)
    fun _ _ ↦ Iff.rfl

@[simp, grind =]
theorem fst_rsToDM (R : U → U → Prop) (x : RoughSet R) :
    (rsToDM R x).fst = x.toLowerApproxSet :=
  rfl

@[simp, grind =]
theorem snd_rsToDM (R : U → U → Prop) (x : RoughSet R) :
    (rsToDM R x).snd = x.toUpperApproxSet :=
  rfl

/-- Construct the rough-set element `(X^\DOWN, X^\UP)` inside `RoughDM R` from `X : Set U`. -/
def RoughDM.ofSet (R : U → U → Prop) (X : Set U) : RoughDM R :=
  rsToDM R (RoughSet.ofSet R X)

@[simp, grind =]
theorem RoughDM.fst_ofSet (R : U → U → Prop) (X : Set U) :
    (RoughDM.ofSet R X).fst = LowerApproxSet.ofSet R X :=
  rfl

@[simp, grind =]
theorem RoughDM.snd_ofSet (R : U → U → Prop) (X : Set U) :
    (RoughDM.ofSet R X).snd = UpperApproxSet.ofSet R X :=
  rfl

/-- `RoughDM.ofSet R` is monotone with respect to subset inclusion. -/
theorem RoughDM.ofSet_mono (R : U → U → Prop) : Monotone (RoughDM.ofSet R) :=
  fun _ _ hXY ↦ (rsToDM R).monotone (RoughSet.ofSet_mono R hXY)

/-- Explicit coordinate set formula for arbitrary meets in `RoughDM R`. -/
theorem prop_uma_operations_sInf {R : U → U → Prop} (S : Set (RoughDM R)) :
    ((sInf S).fst : Set U) = ⋂ p ∈ S, (p.fst : Set U) ∧
      ((sInf S).snd : Set U) =
        upperApprox R (lowerApprox (flip R) (⋂ p ∈ S, (p.snd : Set U))) := by
  simp [RoughDM.fst_sInf, RoughDM.snd_sInf]

/-- Explicit coordinate set formula for arbitrary joins in `RoughDM R`. -/
theorem prop_uma_operations_sSup {R : U → U → Prop} (S : Set (RoughDM R)) :
    ((sSup S).fst : Set U) =
        lowerApprox R (upperApprox (flip R) (⋃ p ∈ S, (p.fst : Set U))) ∧
      ((sSup S).snd : Set U) = ⋃ p ∈ S, (p.snd : Set U) := by
  simp [RoughDM.fst_sSup, RoughDM.snd_sSup]

end UmadeviCompletion

section DedekindMacNeilleEquivalence

variable {U : Type*}

namespace RoughDM

variable {R : U → U → Prop}

/-- The De Morgan involution `(A, B) ↦ (Bᶜ, Aᶜ)` on `RoughDM R`. -/
def dmInv (p : RoughDM R) : RoughDM R where
  fst := ⟨(p.snd : Set U)ᶜ, by
    rcases p.snd with ⟨_, X, rfl⟩
    exact ⟨Xᶜ, lowerApprox_compl R X⟩⟩
  snd := ⟨(p.fst : Set U)ᶜ, by
    rcases p.fst with ⟨_, X, rfl⟩
    exact ⟨Xᶜ, upperApprox_compl R X⟩⟩
  upper_flip_upper_subset := by
    change upperApprox R (upperApprox (flip R) (p.snd : Set U)ᶜ) ⊆ (p.fst : Set U)ᶜ
    rw [upperApprox_compl, upperApprox_compl, compl_subset_compl]
    exact (galoisConnection_upperApprox_flip_lowerApprox R).le_iff_le.mp
      ((galoisConnection_upperApprox_lowerApprox_flip R).le_iff_le.mp p.upper_flip_upper_subset)
  inter_singletonSet_eq := by
    change (p.snd : Set U)ᶜ ∩ singletonSet R = (p.fst : Set U)ᶜ ∩ singletonSet R
    ext x
    simp only [mem_inter_iff, mem_compl_iff, and_congr_left_iff]
    intro hxs
    have hmem : x ∈ (p.fst : Set U) ∩ singletonSet R ↔ x ∈ (p.snd : Set U) ∩ singletonSet R := by
      rw [p.inter_singletonSet_eq]
    simp only [mem_inter_iff, hxs, and_true] at hmem
    exact hmem.symm.not

@[simp, grind =]
theorem fst_dmInv (p : RoughDM R) : (p.dmInv.fst : Set U) = (p.snd : Set U)ᶜ :=
  rfl

@[simp, grind =]
theorem snd_dmInv (p : RoughDM R) : (p.dmInv.snd : Set U) = (p.fst : Set U)ᶜ :=
  rfl

@[simp, grind =]
theorem dmInv_dmInv (p : RoughDM R) : p.dmInv.dmInv = p := by
  ext x <;> simp

/-- `RoughDM.dmInv` is antitone. -/
theorem dmInv_antitone : Antitone (dmInv : RoughDM R → RoughDM R) := by
  intro p q hpq
  rw [le_iff_coe] at hpq ⊢
  exact ⟨compl_subset_compl.mpr hpq.2, compl_subset_compl.mpr hpq.1⟩

@[simp, grind =]
theorem dmInv_le_dmInv_iff {p q : RoughDM R} : p.dmInv ≤ q.dmInv ↔ q ≤ p :=
  ⟨fun h ↦ by simpa using dmInv_antitone h, fun h ↦ dmInv_antitone h⟩

/-- `RoughDM.dmInv` turns arbitrary suprema into infima. -/
theorem dmInv_sSup (S : Set (RoughDM R)) : (sSup S).dmInv = sInf (dmInv '' S) := by
  refine le_antisymm (le_sInf fun _ ⟨p, hp, h⟩ ↦ h ▸ dmInv_antitone (le_sSup hp)) ?_
  rw [← dmInv_le_dmInv_iff, dmInv_dmInv]
  refine sSup_le fun p hp ↦ ?_
  rw [← dmInv_le_dmInv_iff, dmInv_dmInv]
  exact sInf_le (mem_image_of_mem dmInv hp)

/-- `RoughDM.dmInv` turns arbitrary infima into suprema. -/
theorem dmInv_sInf (S : Set (RoughDM R)) : (sInf S).dmInv = sSup (dmInv '' S) := by
  refine le_antisymm ?_ (sSup_le fun _ ⟨p, hp, h⟩ ↦ h ▸ dmInv_antitone (sInf_le hp))
  rw [← dmInv_le_dmInv_iff, dmInv_dmInv]
  refine le_sInf fun p hp ↦ ?_
  rw [← dmInv_le_dmInv_iff, dmInv_dmInv]
  exact le_sSup (mem_image_of_mem dmInv hp)

@[simp, grind =]
theorem dmInv_ofSet (R : U → U → Prop) (X : Set U) :
    (ofSet R X).dmInv = ofSet R Xᶜ := by
  ext x <;> simp

/-- Arbitrary-`R` decomposition of an element `p : RoughDM R` as a join of `rsToDM` images. -/
theorem eq_sup_biSup (p : RoughDM R) :
    p = ofSet R (upperApprox (flip R) (p.fst : Set U)) ⊔
      ⨆ b ∈ lowerApprox (flip R) (p.snd : Set U), ofSet R {b} := by
  refine le_antisymm ?_ (sup_le ?_ (iSup₂_le fun b hb ↦ ?_))
  · rw [le_iff]
    refine ⟨?_, ?_⟩
    · refine le_sup_of_le_left ?_
      rw [LowerApproxSet.le_iff_subset, fst_ofSet, LowerApproxSet.coe_ofSet,
        LowerApproxSet.lowerApprox_upperApprox_flip_coe]
    · refine le_sup_of_le_right ?_
      rw [snd_iSup]
      simp_rw [snd_iSup, snd_ofSet]
      exact (UpperApproxSet.eq_biSup_ofSet_singleton p.snd).le
  · rw [le_iff_coe, fst_ofSet, LowerApproxSet.coe_ofSet,
      LowerApproxSet.lowerApprox_upperApprox_flip_coe, snd_ofSet, UpperApproxSet.coe_ofSet]
    exact ⟨Subset.rfl, p.upper_flip_upper_subset⟩
  · rw [le_iff_coe, fst_ofSet, LowerApproxSet.coe_ofSet, snd_ofSet, UpperApproxSet.coe_ofSet]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · by_cases hne : (relNbh R x).Nonempty
      · rcases hne with ⟨z, hzx⟩
        have hzb : z = b := hx hzx
        subst hzb
        have hnbh : relNbh R x = {z} := subset_antisymm hx (singleton_subset_iff.mpr hzx)
        have hxs : x ∈ singletonSet R := ⟨z, hnbh⟩
        have hxz : x ∈ relNbh (flip R) z := hzx
        have hxsnd : x ∈ (p.snd : Set U) ∩ singletonSet R := ⟨hb hxz, hxs⟩
        rw [← p.inter_singletonSet_eq] at hxsnd
        exact hxsnd.1
      · rw [not_nonempty_iff_eq_empty] at hne
        have hxbot : x ∈ ((⊥ : LowerApproxSet R) : Set U) := by
          rw [LowerApproxSet.coe_bot, mem_lowerApprox, hne]
        exact (LowerApproxSet.le_iff_subset.mp bot_le) hxbot
    · calc
        upperApprox R {b} ⊆ upperApprox R (lowerApprox (flip R) (p.snd : Set U)) :=
          upperApprox_mono R (singleton_subset_iff.mpr hb)
        _ = (p.snd : Set U) := p.snd.upperApprox_lowerApprox_flip_coe

end RoughDM

/-- For any binary relation `R`, `Set.range (rsToDM R)` is join-dense in `RoughDM R`. -/
theorem isSupDense_range_rsToDM (R : U → U → Prop) :
    IsSupDense (Set.range (rsToDM R)) := by
  intro p
  let S : Set (RoughDM R) :=
    {RoughDM.ofSet R (upperApprox (flip R) (p.fst : Set U))} ∪
      (fun b ↦ RoughDM.ofSet R {b}) '' lowerApprox (flip R) (p.snd : Set U)
  refine ⟨S, ?_, ?_⟩
  · rintro q (rfl | ⟨b, _, rfl⟩)
    · exact ⟨RoughSet.ofSet R _, rfl⟩
    · exact ⟨RoughSet.ofSet R _, rfl⟩
  · have hsup :
        sSup S = RoughDM.ofSet R (upperApprox (flip R) (p.fst : Set U)) ⊔
          ⨆ b ∈ lowerApprox (flip R) (p.snd : Set U), RoughDM.ofSet R {b} := by
      rw [sSup_union, sSup_singleton, sSup_image]
    rw [hsup, ← p.eq_sup_biSup]

/-- For any binary relation `R`, `Set.range (rsToDM R)` is meet-dense in `RoughDM R`. -/
theorem isInfDense_range_rsToDM (R : U → U → Prop) :
    IsInfDense (Set.range (rsToDM R)) := by
  intro p
  obtain ⟨S, hS, hp⟩ := isSupDense_range_rsToDM R p.dmInv
  refine ⟨RoughDM.dmInv '' S, ?_, ?_⟩
  · rintro _ ⟨q, hqS, rfl⟩
    rcases hS hqS with ⟨⟨_, _, X, rfl, rfl⟩, rfl⟩
    exact ⟨RoughSet.ofSet R Xᶜ, (RoughDM.dmInv_ofSet R X).symm⟩
  · rw [← RoughDM.dmInv_sSup, ← hp, RoughDM.dmInv_dmInv]

namespace RoughDM

/-- Canonical order isomorphism `RoughDM R ≃o DedekindCut (RoughSet R)` for an arbitrary binary
relation `R`, showing `RoughDM R` is the Dedekind--MacNeille completion of `RoughSet R`. -/
def orderIsoDedekindCut (R : U → U → Prop) : RoughDM R ≃o DedekindCut (RoughSet R) where
  toFun p := Concept.ofIsExtent (· ≤ ·) {x : RoughSet R | rsToDM R x ≤ p} (by
    rw [Order.isExtent_iff]
    refine subset_antisymm (fun x hx ↦ ?_) (subset_lowerPolar_upperPolar _ _)
    change rsToDM R x ≤ p
    rw [(isInfDense_range_rsToDM R).le_iff]
    rintro _ ⟨y, rfl⟩ hpy
    exact (rsToDM R).le_iff_le.mp (hx fun _ hz ↦ (rsToDM R).le_iff_le.mp (hz.trans hpy)))
  invFun := DedekindCut.factorEmbedding (rsToDM R)
  left_inv p := by
    have hsup :
        rsToDM R '' {x : RoughSet R | rsToDM R x ≤ p} =
          {q ∈ Set.range (rsToDM R) | q ≤ p} := by
      ext q
      simp only [mem_image, mem_ofPred_eq, mem_range]
      exact ⟨fun ⟨x, hxp, hxq⟩ ↦ ⟨⟨x, hxq⟩, hxq ▸ hxp⟩,
        fun ⟨⟨x, hxq⟩, hqp⟩ ↦ ⟨x, hxq.symm ▸ hqp, hxq⟩⟩
    change DedekindCut.factorEmbedding (rsToDM R)
      (Concept.ofIsExtent (· ≤ ·) {x : RoughSet R | rsToDM R x ≤ p} _) = p
    rw [DedekindCut.factorEmbedding_apply]
    change sSup (rsToDM R '' {x : RoughSet R | rsToDM R x ≤ p}) = p
    rw [hsup]
    exact ((isSupDense_range_rsToDM R).eq_sSup p).symm
  right_inv A := by
    apply DedekindCut.ext
    ext x
    change x ∈ {x : RoughSet R | rsToDM R x ≤ DedekindCut.factorEmbedding (rsToDM R) A} ↔
      x ∈ A.left
    simp only [mem_ofPred_eq, DedekindCut.factorEmbedding_apply]
    refine ⟨fun hx ↦ ?_, fun hx ↦ le_sSup (mem_image_of_mem _ hx)⟩
    rw [← A.lowerBounds_right]
    intro y hy
    have hle : sSup (rsToDM R '' A.left) ≤ rsToDM R y :=
      sSup_le fun _ ⟨z, hz, hzq⟩ ↦ hzq ▸ (rsToDM R).monotone (Concept.rel_extent_intent hz hy)
    exact (rsToDM R).le_iff_le.mp (hx.trans hle)
  map_rel_iff' {p q} := by
    rw [← DedekindCut.left_subset_left_iff]
    change ({x : RoughSet R | rsToDM R x ≤ p} : Set (RoughSet R)) ⊆
        {x : RoughSet R | rsToDM R x ≤ q} ↔ p ≤ q
    refine ⟨fun h ↦ ?_, fun hpq _ hx ↦ hx.trans hpq⟩
    rw [(isSupDense_range_rsToDM R).le_iff]
    rintro _ ⟨x, rfl⟩ hxp
    exact h hxp

/-- Membership characterization for the lower cut of `RoughDM.orderIsoDedekindCut`. -/
@[simp, grind =]
theorem mem_left_orderIsoDedekindCut_iff (R : U → U → Prop) (p : RoughDM R) (x : RoughSet R) :
    x ∈ (orderIsoDedekindCut R p).left ↔ rsToDM R x ≤ p :=
  Iff.rfl

@[simp]
theorem orderIsoDedekindCut_symm_apply (R : U → U → Prop) (A : DedekindCut (RoughSet R)) :
    (orderIsoDedekindCut R).symm A = DedekindCut.factorEmbedding (rsToDM R) A :=
  rfl

@[simp, grind =]
theorem orderIsoDedekindCut_rsToDM (R : U → U → Prop) (x : RoughSet R) :
    orderIsoDedekindCut R (rsToDM R x) = DedekindCut.principal x :=
  (orderIsoDedekindCut R).eq_symm_apply.mp
    (DedekindCut.factorEmbedding_principal (rsToDM R) x).symm

end RoughDM

end DedekindMacNeilleEquivalence

section Section2OperationsAndLemmas

variable {U : Type*}

/-- First-coordinate join identity in `RoughDM R`:
`(X^\DOWN ∪ Y^\DOWN)^{\Up\DOWN} = (X^{\DOWN\Up} ∪ Y^{\DOWN\Up})^\DOWN`. -/
theorem roughSet_sup_eq_lowerApprox_flip (R : U → U → Prop) (X Y : Set U) :
    ((RoughDM.ofSet R X ⊔ RoughDM.ofSet R Y).fst : Set U) =
        lowerApprox R (upperApprox (flip R) (lowerApprox R X ∪ lowerApprox R Y)) ∧
      ((RoughDM.ofSet R X ⊔ RoughDM.ofSet R Y).fst : Set U) =
        lowerApprox R
          (upperApprox (flip R) (lowerApprox R X) ∪ upperApprox (flip R) (lowerApprox R Y)) := by
  simp only [RoughDM.fst_sup, RoughDM.fst_ofSet, LowerApproxSet.coe_sup, LowerApproxSet.coe_ofSet]
  exact ⟨trivial, by rw [upperApprox_union]⟩

/-- Second-coordinate join identity in `RoughDM R`: `X^\UP ∪ Y^\UP = (X ∪ Y)^\UP`. -/
theorem roughSet_sup_eq_upperApprox (R : U → U → Prop) (X Y : Set U) :
    ((RoughDM.ofSet R X ⊔ RoughDM.ofSet R Y).snd : Set U) = upperApprox R X ∪ upperApprox R Y ∧
      ((RoughDM.ofSet R X ⊔ RoughDM.ofSet R Y).snd : Set U) = upperApprox R (X ∪ Y) := by
  simp only [RoughDM.snd_sup, RoughDM.snd_ofSet, UpperApproxSet.coe_sup, UpperApproxSet.coe_ofSet]
  exact ⟨trivial, (upperApprox_union R X Y).symm⟩

/-- Meet identity in `RoughDM R`:
`(X^\DOWN ∩ Y^\DOWN, (X^\UP ∩ Y^\UP)^{\Down\UP}) =
((X ∩ Y)^\DOWN, (X^{\UP\Down} ∩ Y^{\UP\Down})^\UP)`. -/
theorem roughSet_inf_eq_repaired (R : U → U → Prop) (X Y : Set U) :
    (((RoughDM.ofSet R X ⊓ RoughDM.ofSet R Y).fst : Set U),
        ((RoughDM.ofSet R X ⊓ RoughDM.ofSet R Y).snd : Set U)) =
        (lowerApprox R X ∩ lowerApprox R Y,
          upperApprox R (lowerApprox (flip R) (upperApprox R X ∩ upperApprox R Y))) ∧
      (((RoughDM.ofSet R X ⊓ RoughDM.ofSet R Y).fst : Set U),
        ((RoughDM.ofSet R X ⊓ RoughDM.ofSet R Y).snd : Set U)) =
        (lowerApprox R (X ∩ Y),
          upperApprox R
            (lowerApprox (flip R) (upperApprox R X) ∩ lowerApprox (flip R) (upperApprox R Y))) := by
  simp only [RoughDM.fst_inf, RoughDM.snd_inf, RoughDM.fst_ofSet, RoughDM.snd_ofSet,
    LowerApproxSet.coe_inf, LowerApproxSet.coe_ofSet, UpperApproxSet.coe_inf,
    UpperApproxSet.coe_ofSet]
  refine ⟨trivial, Prod.ext (lowerApprox_inter R X Y).symm ?_⟩
  rw [lowerApprox_inter]

/-- Complement identity in `RoughDM R`: `dmInv (ofSet R X) = (X^{\UP c}, X^{\DOWN c}) = ofSet R Xᶜ`.
-/
theorem roughSet_dmInv_eq (R : U → U → Prop) (X : Set U) :
    (((RoughDM.ofSet R X).dmInv.fst : Set U), ((RoughDM.ofSet R X).dmInv.snd : Set U)) =
        ((upperApprox R X)ᶜ, (lowerApprox R X)ᶜ) ∧
      (RoughDM.ofSet R X).dmInv = RoughDM.ofSet R Xᶜ :=
  ⟨rfl, RoughDM.dmInv_ofSet R X⟩

/-- Counterexample on `Bool` with equality `R := (· = ·)`, `X := {true}`, and `Y := {false}`: the
union expression `((X ∩ Y)^\DOWN, (X^{\UP\Down} ∪ Y^{\UP\Down})^\UP)` evaluates to `(∅, univ)`,
whereas `ofSet R X ⊓ ofSet R Y` has coordinates `(∅, ∅)`. -/
theorem errata_exa_set_operations_meet_counterexample :
    (lowerApprox (· = ·) (({true} : Set Bool) ∩ {false}),
        upperApprox (· = ·)
          (lowerApprox (flip (· = ·)) (upperApprox (· = ·) {true}) ∪
            lowerApprox (flip (· = ·)) (upperApprox (· = ·) {false}))) ≠
      (((RoughDM.ofSet (· = ·) {true} ⊓ RoughDM.ofSet (· = ·) {false}).fst : Set Bool),
        ((RoughDM.ofSet (· = ·) {true} ⊓ RoughDM.ofSet (· = ·) {false}).snd : Set Bool)) := by
  have hIdUp : ∀ S : Set Bool, upperApprox (· = ·) S = S := by
    intro S
    ext b
    simp [mem_upperApprox, Set.Nonempty]
  have hIdLow : ∀ S : Set Bool, lowerApprox (flip (· = ·)) S = S := by
    intro S
    ext b
    simp [mem_lowerApprox, subset_def, flip]
  intro h
  have hsnd := congrArg Prod.snd h
  simp only [RoughDM.snd_inf, RoughDM.snd_ofSet, UpperApproxSet.coe_inf,
    UpperApproxSet.coe_ofSet, hIdUp, hIdLow] at hsnd
  have htrue : true ∈ ({true} : Set Bool) ∪ {false} := Or.inl rfl
  rw [hsnd] at htrue
  exact Bool.noConfusion htrue.2

namespace RoughDM

variable {R : U → U → Prop}

/-- First coordinate projection `RoughDM R → LowerApproxSet R` as a complete lattice homomorphism.
-/
def fstHom (R : U → U → Prop) : CompleteLatticeHom (RoughDM R) (LowerApproxSet R) where
  toFun := fst
  map_sInf' S := by simp
  map_sSup' S := by simp

@[simp]
theorem fstHom_apply (R : U → U → Prop) (p : RoughDM R) : fstHom R p = p.fst :=
  rfl

/-- The first coordinate projection `RoughDM.fstHom R` is surjective. -/
theorem fstHom_surjective (R : U → U → Prop) : Surjective (fstHom R) := by
  rintro ⟨_, X, rfl⟩
  exact ⟨ofSet R X, rfl⟩

/-- Second coordinate projection `RoughDM R → UpperApproxSet R` as a complete lattice homomorphism.
-/
def sndHom (R : U → U → Prop) : CompleteLatticeHom (RoughDM R) (UpperApproxSet R) where
  toFun := snd
  map_sInf' S := by simp
  map_sSup' S := by simp

@[simp]
theorem sndHom_apply (R : U → U → Prop) (p : RoughDM R) : sndHom R p = p.snd :=
  rfl

/-- The second coordinate projection `RoughDM.sndHom R` is surjective. -/
theorem sndHom_surjective (R : U → U → Prop) : Surjective (sndHom R) := by
  rintro ⟨_, X, rfl⟩
  exact ⟨ofSet R X, rfl⟩

/-- Product embedding `RoughDM R → LowerApproxSet R × UpperApproxSet R` as a complete lattice
homomorphism. -/
def toProdHom (R : U → U → Prop) :
    CompleteLatticeHom (RoughDM R) (LowerApproxSet R × UpperApproxSet R) where
  toFun p := (p.fst, p.snd)
  map_sInf' S := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sInf, fst_sInf, ← Set.image_comp]
      rfl
    · rw [Prod.snd_sInf, snd_sInf, ← Set.image_comp]
      rfl
  map_sSup' S := by
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_sSup, fst_sSup, ← Set.image_comp]
      rfl
    · rw [Prod.snd_sSup, snd_sSup, ← Set.image_comp]
      rfl

@[simp]
theorem toProdHom_apply (R : U → U → Prop) (p : RoughDM R) : toProdHom R p = (p.fst, p.snd) :=
  rfl

/-- `RoughDM.toProdHom R` is injective, witnessing `RoughDM R` as a subdirect product of
`LowerApproxSet R` and `UpperApproxSet R`. -/
theorem toProdHom_injective (R : U → U → Prop) : Injective (toProdHom R) := by
  intro p q hpq
  exact RoughDM.ext (congrArg Prod.fst hpq) (congrArg Prod.snd hpq)

/-- First coordinate formula for `(⨆ i, f i) ⊔ (⨆ j, g j)` in `RoughDM R`. -/
theorem iSup_sup_iSup_fst_eq {ι κ : Sort*} (f : ι → RoughDM R) (g : κ → RoughDM R) :
    (((⨆ i, f i) ⊔ (⨆ j, g j) : RoughDM R).fst : Set U) =
      lowerApprox R
        (upperApprox (flip R) ((⋃ i, ((f i).fst : Set U)) ∪ (⋃ j, ((g j).fst : Set U)))) := by
  rw [fst_sup, fst_iSup, fst_iSup, LowerApproxSet.coe_sup, LowerApproxSet.coe_iSup,
    LowerApproxSet.coe_iSup, upperApprox_union,
    upperApprox_flip_lowerApprox_upperApprox_flip,
    upperApprox_flip_lowerApprox_upperApprox_flip, ← upperApprox_union]

/-- Second coordinate formula for `(⨆ i, f i) ⊔ (⨆ j, g j)` in `RoughDM R`. -/
theorem iSup_sup_iSup_snd_eq {ι κ : Sort*} (f : ι → RoughDM R) (g : κ → RoughDM R) :
    (((⨆ i, f i) ⊔ (⨆ j, g j) : RoughDM R).snd : Set U) =
      (⋃ i, ((f i).snd : Set U)) ∪ (⋃ j, ((g j).snd : Set U)) := by
  simp [snd_sup, snd_iSup]

/-- For a reflexive relation `R`, every `p : RoughDM R` decomposes as
`(⨆ a ∈ p.fst, ofSet R {a}^\Up) ⊔ (⨆ b ∈ (p.snd)^\Down, ofSet R {b})`. -/
theorem eq_biSup_of_refl [Std.Refl R] (p : RoughDM R) :
    p = (⨆ a ∈ (p.fst : Set U), ofSet R (upperApprox (flip R) {a})) ⊔
      ⨆ b ∈ lowerApprox (flip R) (p.snd : Set U), ofSet R {b} := by
  let f : U → RoughDM R := fun a ↦ ⨆ (_ : a ∈ (p.fst : Set U)), ofSet R (upperApprox (flip R) {a})
  let g : U → RoughDM R := fun b ↦ ⨆ (_ : b ∈ lowerApprox (flip R) (p.snd : Set U)), ofSet R {b}
  change p = (⨆ a, f a) ⊔ (⨆ b, g b)
  apply RoughDM.ext
  · apply SetLike.coe_injective
    rw [iSup_sup_iSup_fst_eq]
    have hLeft :
        ⋃ a, ((f a).fst : Set U) =
          ⋃ a ∈ (p.fst : Set U), lowerApprox R (upperApprox (flip R) {a}) := by
      ext x
      simp only [mem_iUnion, f]
      refine exists_congr fun a ↦ ?_
      by_cases ha : a ∈ (p.fst : Set U)
      · simp [ha]
      · simp [ha]
    have hRight :
        ⋃ b, ((g b).fst : Set U) =
          ⋃ b ∈ lowerApprox (flip R) (p.snd : Set U), lowerApprox R {b} := by
      ext x
      simp only [mem_iUnion, g]
      refine exists_congr fun b ↦ ?_
      by_cases hb : b ∈ lowerApprox (flip R) (p.snd : Set U)
      · simp [hb]
      · simp [hb]
    have hRightSub :
        (⋃ b ∈ lowerApprox (flip R) (p.snd : Set U), lowerApprox R {b}) ⊆
          ⋃ a ∈ (p.fst : Set U), lowerApprox R (upperApprox (flip R) {a}) := by
      intro x hx
      rcases mem_iUnion₂.mp hx with ⟨b, hb, hxb⟩
      by_cases hbs : b ∈ singletonSet R
      · rw [lowerApprox_singleton_of_mem_singletonSet hbs, mem_singleton_iff] at hxb
        subst hxb
        have hxs : x ∈ (p.snd : Set U) ∩ singletonSet R :=
          ⟨lowerApprox_flip_subset_of_refl R _ hb, hbs⟩
        rw [← p.inter_singletonSet_eq] at hxs
        have hsing : upperApprox (flip R) {x} = {x} := by
          rw [upperApprox_flip_singleton]
          exact mem_singletonSet_iff_refl.mp hbs
        refine mem_iUnion₂.mpr ⟨x, hxs.1, ?_⟩
        rw [hsing, lowerApprox_singleton_of_mem_singletonSet hbs]
        exact mem_singleton x
      · rw [lowerApprox_singleton_of_not_mem_singletonSet hbs] at hxb
        exact False.elim hxb
    rw [hLeft, hRight, union_eq_self_of_subset_right hRightSub]
    refine subset_antisymm ?_ ?_
    · calc
        (p.fst : Set U) ⊆ ⋃ a ∈ (p.fst : Set U), lowerApprox R (upperApprox (flip R) {a}) := by
          intro a ha
          exact mem_iUnion₂.mpr ⟨a, ha, subset_lowerApprox_upperApprox_flip R {a} (mem_singleton a)⟩
        _ ⊆ lowerApprox R (upperApprox (flip R)
            (⋃ a ∈ (p.fst : Set U), lowerApprox R (upperApprox (flip R) {a}))) :=
          subset_lowerApprox_upperApprox_flip R _
    · calc
        lowerApprox R (upperApprox (flip R)
            (⋃ a ∈ (p.fst : Set U), lowerApprox R (upperApprox (flip R) {a})))
            ⊆ lowerApprox R (upperApprox (flip R) (p.fst : Set U)) := by
          refine lowerApprox_mono R (upperApprox_mono (flip R) (iUnion₂_subset fun a ha ↦ ?_))
          calc
            lowerApprox R (upperApprox (flip R) {a})
                ⊆ lowerApprox R (upperApprox (flip R) (p.fst : Set U)) :=
              lowerApprox_mono R (upperApprox_mono (flip R) (singleton_subset_iff.mpr ha))
            _ = (p.fst : Set U) := p.fst.lowerApprox_upperApprox_flip_coe
        _ = (p.fst : Set U) := p.fst.lowerApprox_upperApprox_flip_coe
  · apply SetLike.coe_injective
    rw [iSup_sup_iSup_snd_eq]
    have hLeft :
        ⋃ a, ((f a).snd : Set U) =
          ⋃ a ∈ (p.fst : Set U), upperApprox R (upperApprox (flip R) {a}) := by
      ext x
      simp [f]
    have hRight :
        ⋃ b, ((g b).snd : Set U) =
          ⋃ b ∈ lowerApprox (flip R) (p.snd : Set U), upperApprox R {b} := by
      ext x
      simp [g]
    rw [hLeft, hRight]
    refine subset_antisymm ?_ (union_subset ?_ ?_)
    · have hsnd :
          (p.snd : Set U) =
            ⋃ b ∈ lowerApprox (flip R) (p.snd : Set U), upperApprox R {b} := by
        simpa using congrArg SetLike.coe (UpperApproxSet.eq_biSup_ofSet_singleton p.snd)
      exact subset_union_of_subset_right hsnd.subset _
    · refine iUnion₂_subset fun a ha ↦ ?_
      calc
        upperApprox R (upperApprox (flip R) {a})
            ⊆ upperApprox R (upperApprox (flip R) (p.fst : Set U)) :=
          upperApprox_mono R (upperApprox_mono (flip R) (singleton_subset_iff.mpr ha))
        _ ⊆ (p.snd : Set U) := p.upper_flip_upper_subset
    · refine iUnion₂_subset fun b hb ↦ ?_
      calc
        upperApprox R {b} ⊆ upperApprox R (lowerApprox (flip R) (p.snd : Set U)) :=
          upperApprox_mono R (singleton_subset_iff.mpr hb)
        _ = (p.snd : Set U) := p.snd.upperApprox_lowerApprox_flip_coe

end RoughDM

end Section2OperationsAndLemmas

section Benchmark

private def cycle4Rel (x y : Fin 4) : Prop :=
  y = x ∨ y = x + 1

private lemma refl_cycle4Rel : Std.Refl cycle4Rel where
  refl _ := Or.inl rfl

private lemma fin4_cases_eq {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (x : Fin 4) : P x := by
  match x with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2
  | ⟨3, _⟩ => exact h3

private theorem bench_cycle4Rel_not_symm_not_trans :
    ¬Std.Symm cycle4Rel ∧ ¬IsTrans (Fin 4) cycle4Rel := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h10 : cycle4Rel 1 0 := symm_of cycle4Rel (Or.inr rfl)
    simp [cycle4Rel] at h10
  · have h02 : cycle4Rel 0 2 := h.trans 0 1 2 (Or.inr rfl) (Or.inr rfl)
    simp [cycle4Rel] at h02

private theorem bench_cycle4Rel_singletonSet_empty : singletonSet cycle4Rel = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x ⟨z, hz⟩
  have hx : x ∈ relNbh cycle4Rel x := refl_cycle4Rel.refl x
  have hsucc : x + 1 ∈ relNbh cycle4Rel x := Or.inr rfl
  have hcontra : x + 1 = x :=
    (mem_singleton_iff.mp (hz ▸ hsucc)).trans (mem_singleton_iff.mp (hz ▸ hx)).symm
  exact fin4_cases_eq (P := fun y : Fin 4 ↦ y + 1 ≠ y)
    (by decide) (by decide) (by decide) (by decide) x hcontra

private theorem bench_cycle4Rel_join_not_in_range_rsToDM :
    (RoughDM.ofSet cycle4Rel {0, 1} ⊔ RoughDM.ofSet cycle4Rel {2}) ∉
      Set.range (rsToDM cycle4Rel) := by
  rintro ⟨⟨_, _, X, rfl, rfl⟩, h⟩
  have h01 : lowerApprox cycle4Rel ({0, 1} : Set (Fin 4)) = {0} := by
    ext x
    simp only [mem_lowerApprox, subset_def, mem_relNbh, cycle4Rel, mem_insert_iff,
      mem_singleton_iff]
    revert x
    refine fin4_cases_eq ?_ ?_ ?_ ?_
    · exact iff_of_true (fun _ hy ↦ hy) rfl
    · exact iff_of_false (fun h1 ↦ by have h2 := h1 2 (Or.inr rfl); simp at h2) (by decide)
    · exact iff_of_false (fun h2 ↦ by have h3 := h2 2 (Or.inl rfl); simp at h3) (by decide)
    · exact iff_of_false (fun h3 ↦ by have h4 := h3 3 (Or.inl rfl); simp at h4) (by decide)
  have h2 : lowerApprox cycle4Rel ({2} : Set (Fin 4)) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    refine fin4_cases_eq ?_ ?_ ?_ ?_ <;>
      simp only [mem_lowerApprox, subset_def, mem_relNbh, cycle4Rel, mem_singleton_iff, not_forall]
    · exact ⟨0, Or.inl rfl, by decide⟩
    · exact ⟨1, Or.inl rfl, by decide⟩
    · exact ⟨3, Or.inr rfl, by decide⟩
    · exact ⟨3, Or.inl rfl, by decide⟩
  have h0up : upperApprox (flip cycle4Rel) ({0} : Set (Fin 4)) = {0, 1} := by
    rw [upperApprox_flip_singleton]
    ext x
    simp only [mem_relNbh, cycle4Rel, mem_insert_iff, mem_singleton_iff]
    exact Iff.rfl
  have hfst : lowerApprox cycle4Rel X = {0} := by
    have hf := congrArg (fun p : RoughDM cycle4Rel ↦ (p.fst : Set (Fin 4))) h
    simpa [RoughDM.fst_sup, RoughDM.fst_ofSet, LowerApproxSet.coe_sup, LowerApproxSet.coe_ofSet,
      h01, h2, h0up] using hf
  have hsnd : upperApprox cycle4Rel X = univ := by
    have hs := congrArg (fun p : RoughDM cycle4Rel ↦ (p.snd : Set (Fin 4))) h
    have hu01 : upperApprox cycle4Rel ({0, 1} : Set (Fin 4)) = {3, 0, 1} := by
      ext x
      simp only [mem_upperApprox, Set.Nonempty, mem_inter_iff, mem_relNbh, cycle4Rel,
        mem_insert_iff, mem_singleton_iff]
      revert x
      refine fin4_cases_eq ?_ ?_ ?_ ?_
      · exact iff_of_true ⟨0, Or.inl rfl, Or.inl rfl⟩ (by decide)
      · exact iff_of_true ⟨1, Or.inl rfl, Or.inr rfl⟩ (by decide)
      · exact iff_of_false (fun ⟨_, hy, hy01⟩ ↦ by rcases hy with rfl | rfl <;> simp at hy01)
          (by decide)
      · exact iff_of_true ⟨0, Or.inr rfl, Or.inl rfl⟩ (by decide)
    have hu2 : upperApprox cycle4Rel ({2} : Set (Fin 4)) = {1, 2} := by
      rw [upperApprox_singleton]
      ext x
      simp only [mem_relNbh, flip, cycle4Rel, mem_insert_iff, mem_singleton_iff]
      revert x
      refine fin4_cases_eq ?_ ?_ ?_ ?_ <;> decide
    rw [RoughDM.snd_sup, RoughDM.snd_ofSet, RoughDM.snd_ofSet, UpperApproxSet.coe_sup,
      UpperApproxSet.coe_ofSet, UpperApproxSet.coe_ofSet, hu01, hu2] at hs
    have hs' : upperApprox cycle4Rel X = ({3, 0, 1} : Set (Fin 4)) ∪ {1, 2} := hs
    rw [hs']
    refine eq_univ_of_forall (fin4_cases_eq (by simp) (by simp) (by simp) (by simp))
  have h0in : (0 : Fin 4) ∈ lowerApprox cycle4Rel X := hfst ▸ mem_singleton 0
  have h1X : (1 : Fin 4) ∈ X := h0in (Or.inr rfl)
  have h0X : (0 : Fin 4) ∈ X := h0in (Or.inl rfl)
  have h3not : (3 : Fin 4) ∉ lowerApprox cycle4Rel X := by
    rw [hfst]
    decide
  have h3X : (3 : Fin 4) ∉ X := fun h3 ↦
    h3not (fun y (hy : y = 3 ∨ y = 0) ↦ hy.elim (fun e ↦ e ▸ h3) (fun e ↦ e ▸ h0X))
  have h2in : (2 : Fin 4) ∈ upperApprox cycle4Rel X := hsnd ▸ mem_univ 2
  rcases h2in with ⟨y, hy2, hyX⟩
  rcases hy2 with rfl | h23
  · have h1not : (1 : Fin 4) ∉ lowerApprox cycle4Rel X := by
      rw [hfst]
      decide
    exact h1not (fun z (hz : z = 1 ∨ z = 2) ↦ hz.elim (fun e ↦ e ▸ h1X) (fun e ↦ e ▸ hyX))
  · exact h3X ((show (3 : Fin 4) = 2 + 1 from rfl) ▸ h23 ▸ hyX)

private theorem bench_cycle4Rel_eq_biSup_and_hom :
    let p : RoughDM cycle4Rel := RoughDM.ofSet cycle4Rel {0, 1} ⊔ RoughDM.ofSet cycle4Rel {2}
    p = (⨆ a ∈ (p.fst : Set (Fin 4)), RoughDM.ofSet cycle4Rel (upperApprox (flip cycle4Rel) {a})) ⊔
      (⨆ b ∈ lowerApprox (flip cycle4Rel) (p.snd : Set (Fin 4)), RoughDM.ofSet cycle4Rel {b}) ∧
      RoughDM.orderIsoDedekindCut cycle4Rel (rsToDM cycle4Rel (RoughSet.ofSet cycle4Rel {0, 1})) =
        DedekindCut.principal (RoughSet.ofSet cycle4Rel {0, 1}) :=
  ⟨@RoughDM.eq_biSup_of_refl _ _ refl_cycle4Rel _, RoughDM.orderIsoDedekindCut_rsToDM cycle4Rel _⟩

end Benchmark

end RoughSet

end Papers.arxiv_2412_10863
