module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serhii Bardyla, Pavol Zlatoš, "Schur
   ultrafilters and Bohr compactifications of topological groups", arXiv:2409.07280,
   https://arxiv.org/abs/2409.07280, DOI: https://doi.org/10.1007/s11856-026-2933-4. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Minimal.EllisSemigroup.Basic
public import PaperLib.Order.Filter.BoundedUltralimit
public import PaperLib.Topology.Algebra.CompactRightTopological
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Combinatorics.Hindman
public import Mathlib.GroupTheory.Congruence.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Algebra.Group.Shrink
import Mathlib.Logic.Small.Basic

/-!
# Preliminaries, Schur Ultrafilters, Closed Congruences, and Universal Compactifications

This module formalizes the foundational definitions and preliminary results of
`arXiv:2409.07280` (Serhii Bardyla and Pavol Zlatoš, *Schur ultrafilters and Bohr
compactifications of topological groups*) under standard Lean axioms.

## Main declarations

- `instSemigroupUltrafilter`, `instMonoidUltrafilter`, `instIsRightTopologicalSemigroupUltrafilter`:
  Stone–Čech ultrafilter semigroup and monoid structure on `Ultrafilter S` together with
  `pureMonoidHom`, `pure_mem_topologicalCentre`, `ultrafilterInv`, and `ultrafilterInvHomeomorph`.
- `exists_isIdempotentElem_of_compact_rightTopological`, `isIdempotentElem_ultrafilter_iff`,
  `exists_isFree_isIdempotentElem`: Ellis's idempotent theorem and free idempotent ultrafilters.
- `IsSchur`, `schurSet`, `IsInfinitarySchur`, `infinitarySchurSet`, `ultSet`, `ultSubmonoid`:
  Schur, infinitary Schur, and identity-convergent ultrafilters.
- `IsClosedCongruence`, `closedConGen`, `IsGroupSemigroup`, `IsGroupCongruence`, `thetaCon`,
  `xiCon`, `phiCon`, `psiCon`, `canonicalQuotientHom`: closed congruences and quotient maps.
- `IsBohrCompactification`, `IsAdmissibleRightTopologicalGroup`, `IsChartGroup`,
  `IsChartSemigroup`, `IsUniversalChartification`: Bohr compactifications and chartifications.

## Source correspondence

- Section 2: Stone–Čech semigroup preliminaries, Ellis's idempotent theorem, Schur and
  infinitary Schur definitions, `Ult(G)`, congruences
  $\Theta, \Xi, \Phi, \Psi$, quotient map $\mathfrak{h}_\rho$,
  Bohr compactifications, chart groups, and universal chartifications.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_07280

open Filter Topology
open scoped Pointwise

universe u v w

/-! ### Stone–Čech ultrafilter semigroup, monoid, and inversion -/

/-- Scoped multiplication on `Ultrafilter S` induced by a multiplication on `S`. -/
scoped instance instMulUltrafilter {S : Type u} [Mul S] : Mul (Ultrafilter S) := Ultrafilter.mul

/-- Scoped semigroup structure on `Ultrafilter S` induced by a semigroup structure on `S`. -/
scoped instance instSemigroupUltrafilter {S : Type u} [Semigroup S] :
    Semigroup (Ultrafilter S) := Ultrafilter.semigroup

/-- Scoped multiplicative identity `pure 1` on `Ultrafilter M`. -/
scoped instance instOneUltrafilter {M : Type u} [One M] : One (Ultrafilter M) := ⟨pure 1⟩

/-- Scoped monoid structure on `Ultrafilter M` with identity `pure 1`. -/
scoped instance instMonoidUltrafilter {M : Type u} [Monoid M] : Monoid (Ultrafilter M) :=
  { Ultrafilter.semigroup, instOneUltrafilter with
    one_mul := fun u => show (pure 1 : Ultrafilter M) * u = u from
      Ultrafilter.coe_inj.mp <| Filter.ext' fun p => by simp [Ultrafilter.eventually_mul]
    mul_one := fun u => show u * (pure 1 : Ultrafilter M) = u from
      Ultrafilter.coe_inj.mp <| Filter.ext' fun p => by simp [Ultrafilter.eventually_mul] }

@[scoped simp] theorem mem_ultrafilter_mul_iff {S : Type u} [Semigroup S]
    {u v : Ultrafilter S} {A : Set S} :
    A ∈ u * v ↔ {s : S | {t : S | s * t ∈ A} ∈ v} ∈ u := Ultrafilter.eventually_mul u v (· ∈ A)

@[scoped simp] theorem ultrafilter_one_eq_pure {M : Type u} [Monoid M] :
    (1 : Ultrafilter M) = pure 1 := by rfl

/-- Canonical monoid embedding `M →* Ultrafilter M` sending each element to `pure x`. -/
def pureMonoidHom (M : Type u) [Monoid M] : M →* Ultrafilter M where
  toFun := pure
  map_one' := rfl
  map_mul' _ _ := Ultrafilter.coe_inj.mp <| Filter.ext' fun _ => Iff.rfl
theorem pureMonoidHom_def (M : Type u) [Monoid M] :
    ⇑(pureMonoidHom M) = (pure : M → Ultrafilter M) := by rfl
@[simp, grind =] theorem pureMonoidHom_apply {M : Type u} [Monoid M] (x : M) :
    pureMonoidHom M x = pure x := by rfl
theorem pureMonoidHom_injective {M : Type u} [Monoid M] : Function.Injective (pureMonoidHom M) :=
  fun _ _ h => Filter.pure_injective (Ultrafilter.coe_inj.mpr h)

/-- An ultrafilter is free if and only if it is not in the range of `pure`. -/
theorem isFree_iff_notMem_range_pure {X : Type u} {u : Ultrafilter X} :
    u.IsFree ↔ u ∉ Set.range (pure : X → Ultrafilter X) := by
  refine ⟨fun hu ⟨x, hx⟩ => Ultrafilter.not_isFree_pure x (hx ▸ hu), fun h => ?_⟩
  rw [Ultrafilter.isFree_iff_notMem_of_finite]; intro s hs hsu
  obtain ⟨x, _, rfl⟩ := Ultrafilter.eq_pure_of_finite_mem hs hsu; exact h ⟨x, rfl⟩

/-- The set of free ultrafilters on `X` is closed in `Ultrafilter X`. -/
theorem isClosed_isFree_set {X : Type u} : IsClosed {u : Ultrafilter X | u.IsFree} := by
  have heq : {u : Ultrafilter X | u.IsFree} = (⋃ x : X, {u : Ultrafilter X | {x} ∈ u})ᶜ := by
    ext u; simp only [Set.mem_ofPred_eq, isFree_iff_notMem_range_pure, Set.mem_range, not_exists,
      Set.mem_compl_iff, Set.mem_iUnion]
    refine forall_congr' fun x => not_congr ⟨fun h => h ▸ Ultrafilter.mem_pure.mpr rfl, fun h => ?_⟩
    obtain ⟨y, hy, rfl⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_singleton x) h
    exact congrArg pure hy.symm
  rw [heq, isClosed_compl_iff]; exact isOpen_iUnion fun x => ultrafilter_isOpen_basic {x}

/-- Scoped right-topological semigroup instance on `Ultrafilter S`. -/
scoped instance instIsRightTopologicalSemigroupUltrafilter {S : Type u} [Semigroup S] :
    IsRightTopologicalSemigroup (Ultrafilter S) := ⟨Ultrafilter.continuous_mul_left⟩

/-- Every principal ultrafilter belongs to the topological centre of `Ultrafilter S`. -/
theorem pure_mem_topologicalCentre {S : Type u} [Semigroup S] (s : S) :
    (pure s : Ultrafilter S) ∈ topologicalCentre (Ultrafilter S) :=
  mem_topologicalCentre_iff.mpr <| ultrafilterBasis_is_basis.continuous_iff.2 <|
    Set.forall_mem_range.mpr fun A => ultrafilter_isOpen_basic ((s * ·) ⁻¹' A)

/-- Inversion of an ultrafilter on `G`, defined as pushforward under `Inv.inv`. -/
def ultrafilterInv {G : Type u} [Inv G] (u : Ultrafilter G) : Ultrafilter G := u.map Inv.inv
theorem ultrafilterInv_def {G : Type u} [Inv G] (u : Ultrafilter G) :
    ultrafilterInv u = u.map Inv.inv := by rfl
@[simp, grind =] theorem mem_ultrafilterInv_iff {G : Type u} [InvolutiveInv G]
    {u : Ultrafilter G} {U : Set G} : U ∈ ultrafilterInv u ↔ U⁻¹ ∈ u := Iff.rfl
theorem ultrafilterInv_involutive {G : Type u} [InvolutiveInv G] :
    Function.Involutive (ultrafilterInv (G := G)) := fun u => by ext U; simp [ultrafilterInv]
@[simp] theorem ultrafilterInv_ultrafilterInv {G : Type u} [InvolutiveInv G] (u : Ultrafilter G) :
    ultrafilterInv (ultrafilterInv u) = u := ultrafilterInv_involutive u
@[simp] theorem ultrafilterInv_pure {G : Type u} [Inv G] (g : G) :
    ultrafilterInv (pure g) = pure g⁻¹ := by rfl
@[simp] theorem ultrafilterInv_one {G : Type u} [DivInvOneMonoid G] :
    ultrafilterInv (1 : Ultrafilter G) = 1 := by change ultrafilterInv (pure 1) = pure 1; simp
theorem isFree_ultrafilterInv_iff {G : Type u} [InvolutiveInv G] {u : Ultrafilter G} :
    (ultrafilterInv u).IsFree ↔ u.IsFree := by
  simp only [isFree_iff_notMem_range_pure, Set.mem_range, not_exists]
  refine ⟨fun h g hpu => h g⁻¹ (by rw [← hpu, ultrafilterInv_pure]), fun h g hpu => h g⁻¹ ?_⟩
  simpa using congrArg ultrafilterInv hpu
theorem continuous_ultrafilterInv {G : Type u} [Inv G] : Continuous (ultrafilterInv (G := G)) :=
  ultrafilterBasis_is_basis.continuous_iff.2 <|
    Set.forall_mem_range.mpr fun A => ultrafilter_isOpen_basic (Inv.inv ⁻¹' A)

/-- Homeomorphism of `Ultrafilter G` given by `ultrafilterInv`. -/
def ultrafilterInvHomeomorph (G : Type u) [InvolutiveInv G] : Ultrafilter G ≃ₜ Ultrafilter G :=
  ⟨⟨ultrafilterInv, ultrafilterInv, ultrafilterInv_involutive, ultrafilterInv_involutive⟩,
    continuous_ultrafilterInv, continuous_ultrafilterInv⟩
@[simp, grind =] theorem ultrafilterInvHomeomorph_apply {G : Type u} [InvolutiveInv G]
    (u : Ultrafilter G) : ultrafilterInvHomeomorph G u = ultrafilterInv u := by rfl
@[simp, grind =] theorem ultrafilterInvHomeomorph_symm {G : Type u} [InvolutiveInv G] :
    (ultrafilterInvHomeomorph G).symm = ultrafilterInvHomeomorph G := by rfl

/-! ### Ellis's idempotent theorem and free idempotent ultrafilters -/

/-- Ellis's theorem: every nonempty compact Hausdorff right-topological semigroup contains an
idempotent element. -/
theorem exists_isIdempotentElem_of_compact_rightTopological (S : Type u) [Nonempty S]
    [Semigroup S] [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [IsRightTopologicalSemigroup S] : ∃ e : S, IsIdempotentElem e :=
  Semigroup.exists_isIdempotentElem_of_isRightTopologicalSemigroup

/-- Combinatorial characterization of idempotent ultrafilters on a semigroup. -/
theorem isIdempotentElem_ultrafilter_iff {G : Type u} [Semigroup G] {u : Ultrafilter G} :
    IsIdempotentElem u ↔ ∀ U ∈ u, ∃ x ∈ U, ∃ F ∈ u, Set.image (x * ·) F ⊆ U := by
  rw [IsIdempotentElem]
  refine ⟨fun hu U hU => ?_, fun h => ?_⟩
  · have hmul : {x : G | {y : G | x * y ∈ U} ∈ u} ∈ u := by
      rwa [← mem_ultrafilter_mul_iff, hu]
    obtain ⟨x, hxU, hxF⟩ := Filter.nonempty_of_mem (Filter.inter_mem hU hmul)
    exact ⟨x, hxU, {y : G | x * y ∈ U}, hxF, by rintro _ ⟨y, hy, rfl⟩; exact hy⟩
  · have hsub : ∀ U ∈ u, U ∈ u * u := fun U hU => by
      by_contra hnot; rw [mem_ultrafilter_mul_iff] at hnot
      have hcompl : {x : G | {y : G | x * y ∈ U} ∉ u} ∈ u := u.compl_mem_iff_notMem.mpr hnot
      obtain ⟨x, ⟨_, hxnot⟩, F, hFu, hsub⟩ := h _ (Filter.inter_mem hU hcompl)
      exact hxnot (Filter.mem_of_superset hFu fun y hy => (hsub ⟨y, hy, rfl⟩).1)
    exact Ultrafilter.ext fun U =>
      ⟨fun hUv => by_contra fun hUw =>
        (u * u).compl_mem_iff_notMem.mp (hsub Uᶜ (u.compl_mem_iff_notMem.mpr hUw)) hUv, hsub U⟩

/-- Right-multiplying any ultrafilter on a group by a free ultrafilter yields a free
ultrafilter. -/
theorem isFree_mul_of_right {G : Type u} [Group G] (u : Ultrafilter G) {v : Ultrafilter G}
    (hv : v.IsFree) : (u * v).IsFree := by
  rw [Ultrafilter.isFree_iff_notMem_of_finite] at hv ⊢
  intro s hs hmem; rw [mem_ultrafilter_mul_iff] at hmem
  obtain ⟨x, hx⟩ := Filter.nonempty_of_mem hmem
  exact hv _ ((hs.image (x⁻¹ * ·)).subset fun t ht => ⟨x * t, ht, inv_mul_cancel_left x t⟩) hx

/-- Every infinite group admits a free idempotent ultrafilter. -/
theorem exists_isFree_isIdempotentElem {G : Type u} [Group G] [Infinite G] :
    ∃ u : Ultrafilter G, u.IsFree ∧ IsIdempotentElem u := by
  let S : Subsemigroup (Ultrafilter G) :=
    { carrier := {u : Ultrafilter G | u.IsFree}, mul_mem' := fun _ hv => isFree_mul_of_right _ hv }
  have hne : Nonempty S := ⟨⟨Filter.hyperfilter G, Ultrafilter.isFree_hyperfilter G⟩⟩
  have hcpt : CompactSpace S := isCompact_iff_compactSpace.mp isClosed_isFree_set.isCompact
  obtain ⟨⟨u, hfree⟩, hidem⟩ :=
    Semigroup.exists_isIdempotentElem_of_isRightTopologicalSemigroup (S := S)
  exact ⟨u, hfree, congrArg Subtype.val hidem⟩

/-! ### Schur and infinitary Schur ultrafilters -/

section SchurDefs
variable {G : Type u} [Mul G]

/-- An ultrafilter `u` on `G` is *Schur* if every `U ∈ u` contains `x, y ∈ U` with `x * y ∈ U`. -/
def IsSchur (u : Ultrafilter G) : Prop := ∀ U ∈ u, ∃ x ∈ U, ∃ y ∈ U, x * y ∈ U
theorem isSchur_def (u : Ultrafilter G) :
    IsSchur u = (∀ U ∈ u, ∃ x ∈ U, ∃ y ∈ U, x * y ∈ U) := by rfl
@[simp, grind =] theorem isSchur_iff {u : Ultrafilter G} :
    IsSchur u ↔ ∀ U ∈ u, ∃ x ∈ U, ∃ y ∈ U, x * y ∈ U := Iff.rfl

variable (G) in
/-- The set `Sch(G)` of all Schur ultrafilters on `G`. -/
def schurSet : Set (Ultrafilter G) := {u | IsSchur u}
theorem schurSet_def : schurSet G = {u | IsSchur u} := by rfl
@[simp, grind =] theorem mem_schurSet_iff {u : Ultrafilter G} : u ∈ schurSet G ↔ IsSchur u :=
  Iff.rfl

/-- An ultrafilter `u` on `G` is *infinitary Schur* if every `U ∈ u` contains `x ∈ U` and an
infinite subset `V ⊆ U` with `x * y ∈ U` for all `y ∈ V`. -/
def IsInfinitarySchur (u : Ultrafilter G) : Prop :=
  ∀ U ∈ u, ∃ x ∈ U, ∃ V ⊆ U, V.Infinite ∧ ∀ y ∈ V, x * y ∈ U
theorem isInfinitarySchur_def (u : Ultrafilter G) :
    IsInfinitarySchur u = (∀ U ∈ u, ∃ x ∈ U, ∃ V ⊆ U, V.Infinite ∧ ∀ y ∈ V, x * y ∈ U) := by rfl
@[simp, grind =] theorem isInfinitarySchur_iff {u : Ultrafilter G} :
    IsInfinitarySchur u ↔ ∀ U ∈ u, ∃ x ∈ U, ∃ V ⊆ U, V.Infinite ∧ ∀ y ∈ V, x * y ∈ U := Iff.rfl

variable (G) in
/-- The set `Sch^∞(G)` of all infinitary Schur ultrafilters on `G`. -/
def infinitarySchurSet : Set (Ultrafilter G) := {u | IsInfinitarySchur u}
theorem infinitarySchurSet_def : infinitarySchurSet G = {u | IsInfinitarySchur u} := by rfl
@[simp, grind =] theorem mem_infinitarySchurSet_iff {u : Ultrafilter G} :
    u ∈ infinitarySchurSet G ↔ IsInfinitarySchur u := Iff.rfl

/-- Every infinitary Schur ultrafilter is Schur. -/
theorem IsInfinitarySchur.isSchur {u : Ultrafilter G} (hu : IsInfinitarySchur u) : IsSchur u :=
  fun U hU => by
    obtain ⟨x, hxU, V, hVU, hVinf, hxV⟩ := hu U hU
    obtain ⟨y, hyV⟩ := hVinf.nonempty; exact ⟨x, hxU, y, hVU hyV, hxV y hyV⟩

/-- Every infinitary Schur ultrafilter is free. -/
theorem IsInfinitarySchur.isFree {u : Ultrafilter G} (hu : IsInfinitarySchur u) : u.IsFree := by
  rw [Ultrafilter.isFree_iff_notMem_of_finite]; intro s hs hsu
  obtain ⟨_, _, V, hVs, hVinf, _⟩ := hu s hsu; exact hVinf (hs.subset hVs)

end SchurDefs

/-- On a group, a principal ultrafilter `pure g` is Schur if and only if `g = 1`. -/
theorem isSchur_pure_iff {G : Type u} [Group G] {g : G} : IsSchur (pure g) ↔ g = 1 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, y, hy, hxy⟩ := h {g} (Ultrafilter.mem_pure.mpr rfl)
    rw [Set.mem_singleton_iff] at hx hy hxy; rw [hx, hy] at hxy
    simpa using congrArg (g⁻¹ * ·) hxy
  · subst h; exact fun _ hU => ⟨1, Ultrafilter.mem_pure.mp hU, 1, Ultrafilter.mem_pure.mp hU,
      by simpa using Ultrafilter.mem_pure.mp hU⟩

/-- The identity ultrafilter `1 = pure 1` is Schur on any monoid. -/
theorem isSchur_one {M : Type u} [Monoid M] : IsSchur (1 : Ultrafilter M) := fun _ hU =>
  ⟨1, Ultrafilter.mem_pure.mp hU, 1, Ultrafilter.mem_pure.mp hU,
    by simpa using Ultrafilter.mem_pure.mp hU⟩

/-- Every idempotent ultrafilter on a semigroup is Schur. -/
theorem IsIdempotentElem.isSchur {G : Type u} [Semigroup G] {u : Ultrafilter G}
    (hu : IsIdempotentElem u) : IsSchur u := fun U hU => by
  obtain ⟨x, hxU, F, hFu, hsub⟩ := isIdempotentElem_ultrafilter_iff.mp hu U hU
  obtain ⟨y, hyU, hyF⟩ := Filter.nonempty_of_mem (Filter.inter_mem hU hFu)
  exact ⟨x, hxU, y, hyU, hsub ⟨y, hyF, rfl⟩⟩

/-- Every free idempotent ultrafilter on a semigroup is infinitary Schur. -/
theorem IsIdempotentElem.isInfinitarySchur_of_isFree {G : Type u} [Semigroup G]
    {u : Ultrafilter G} (hu : IsIdempotentElem u) (hfree : u.IsFree) :
    IsInfinitarySchur u := fun U hU => by
  obtain ⟨x, hxU, F, hFu, hsub⟩ := isIdempotentElem_ultrafilter_iff.mp hu U hU
  refine ⟨x, hxU, U ∩ F, Set.inter_subset_left, fun hfin => ?_, fun y hy => hsub ⟨y, hy.2, rfl⟩⟩
  exact (Ultrafilter.isFree_iff_notMem_of_finite u).mp hfree _ hfin (Filter.inter_mem hU hFu)

/-- Pushforward of a Schur ultrafilter along a multiplicative homomorphism is Schur. -/
theorem IsSchur.map {G : Type u} {H : Type v} [Mul G] [Mul H] {u : Ultrafilter G}
    (hu : IsSchur u) {F : Type*} [FunLike F G H] [MulHomClass F G H] (f : F) :
    IsSchur (u.map f) := fun U hU => by
  obtain ⟨x, hx, y, hy, hxy⟩ := hu (f ⁻¹' U) hU
  exact ⟨f x, hx, f y, hy, by simpa [map_mul] using hxy⟩

/-! ### Identity-convergent ultrafilter semigroup `Ult(G)` -/

/-- The set `Ult(G)` of ultrafilters on `G` converging to `1` in the topology of `G`. -/
def ultSet (G : Type u) [One G] [TopologicalSpace G] : Set (Ultrafilter G) :=
  {u : Ultrafilter G | (u : Filter G) ≤ 𝓝 1}
theorem ultSet_def (G : Type u) [One G] [TopologicalSpace G] :
    ultSet G = {u : Ultrafilter G | (u : Filter G) ≤ 𝓝 1} := by rfl
@[simp, grind =] theorem mem_ultSet_iff {G : Type u} [One G] [TopologicalSpace G]
    {u : Ultrafilter G} : u ∈ ultSet G ↔ (u : Filter G) ≤ 𝓝 1 := Iff.rfl

/-- The principal identity ultrafilter belongs to `Ult(G)`. -/
theorem one_mem_ultSet {G : Type u} [One G] [TopologicalSpace G] :
    (1 : Ultrafilter G) ∈ ultSet G := pure_le_nhds 1

/-- `Ult(G)` is closed in the Stone–Čech space `Ultrafilter G`. -/
theorem isClosed_ultSet {G : Type u} [One G] [TopologicalSpace G] : IsClosed (ultSet G) := by
  have heq : ultSet G = ⋂ V ∈ {V : Set G | V ∈ 𝓝 (1 : G)}, {u : Ultrafilter G | V ∈ u} := by
    ext u; simp [ultSet, Filter.le_def]
  rw [heq]; exact isClosed_biInter fun V _ => ultrafilter_isClosed_basic V

/-- Submonoid structure on `Ult(G)` whenever multiplication on `G` is jointly continuous. -/
def ultSubmonoid (G : Type u) [Monoid G] [TopologicalSpace G] [ContinuousMul G] :
    Submonoid (Ultrafilter G) where
  carrier := ultSet G
  one_mem' := one_mem_ultSet
  mul_mem' {u v} hu hv := by
    rw [mem_ultSet_iff, Filter.le_def]; intro W hW
    have hmul : (fun p : G × G => p.1 * p.2) ⁻¹' W ∈ 𝓝 ((1 : G), (1 : G)) :=
      continuous_mul.continuousAt (by simpa using hW)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hmul; obtain ⟨U, hU1, V, hV1, hUV⟩ := hmul
    change W ∈ u * v; rw [mem_ultrafilter_mul_iff]
    exact Filter.mem_of_superset (hu hU1) fun x hx =>
      Filter.mem_of_superset (hv hV1) fun y hy => hUV (Set.mk_mem_prod hx hy)
@[simp, grind =] theorem mem_ultSubmonoid_iff {G : Type u} [Monoid G] [TopologicalSpace G]
    [ContinuousMul G] {u : Ultrafilter G} : u ∈ ultSubmonoid G ↔ (u : Filter G) ≤ 𝓝 1 := Iff.rfl
@[simp] theorem coe_ultSubmonoid (G : Type u) [Monoid G] [TopologicalSpace G] [ContinuousMul G] :
    (ultSubmonoid G : Set (Ultrafilter G)) = ultSet G := by rfl

/-- When `G` carries the discrete topology, `Ult(G)` reduces to the singleton `{1}`. -/
theorem ultSet_eq_singleton_one_of_discreteTopology {G : Type u} [Monoid G]
    [TopologicalSpace G] [DiscreteTopology G] : ultSet G = {1} := by
  ext u; simp only [mem_ultSet_iff, nhds_discrete, Set.mem_singleton_iff]
  refine ⟨fun h => ?_, fun h => h ▸ le_rfl⟩
  obtain ⟨y, hy, rfl⟩ :=
    Ultrafilter.eq_pure_of_finite_mem (Set.finite_singleton 1) (h (Filter.mem_pure.mpr rfl))
  exact congrArg pure hy

/-! ### Closed congruences, group congruences, and canonical congruences on `Ultrafilter G` -/

/-- Scoped quotient topology on `ρ.Quotient` induced from `Quotient ρ.toSetoid`. -/
scoped instance instTopologicalSpaceConQuotient {S : Type u} [Mul S] [TopologicalSpace S]
    (ρ : Con S) : TopologicalSpace ρ.Quotient :=
  inferInstanceAs (TopologicalSpace (Quotient ρ.toSetoid))

/-- Scoped compactness of `ρ.Quotient` whenever `S` is compact. -/
scoped instance instCompactSpaceConQuotient {S : Type u} [Mul S] [TopologicalSpace S]
    [CompactSpace S] (ρ : Con S) : CompactSpace ρ.Quotient :=
  inferInstanceAs (CompactSpace (Quotient ρ.toSetoid))

/-- Continuity of the canonical quotient homomorphism `ρ.mk' : S →* ρ.Quotient`. -/
theorem continuous_con_mk' {S : Type u} [MulOneClass S] [TopologicalSpace S] (ρ : Con S) :
    Continuous ρ.mk' := continuous_quotient_mk'

/-- Quotient-map property of `ρ.mk' : S →* ρ.Quotient`. -/
theorem isQuotientMap_con_mk' {S : Type u} [MulOneClass S] [TopologicalSpace S] (ρ : Con S) :
    Topology.IsQuotientMap ρ.mk' := isQuotientMap_quotient_mk'

section ClosedCongruences
variable {S : Type u} [Mul S] [TopologicalSpace S]

/-- A congruence `ρ` on a topological magma `S` is *closed* if its graph in `S × S` is closed. -/
def IsClosedCongruence (ρ : Con S) : Prop := IsClosed {p : S × S | ρ p.1 p.2}
theorem isClosedCongruence_def (ρ : Con S) :
    IsClosedCongruence ρ = IsClosed {p : S × S | ρ p.1 p.2} := by rfl
@[simp, grind =] theorem isClosedCongruence_iff {ρ : Con S} :
    IsClosedCongruence ρ ↔ IsClosed {p : S × S | ρ p.1 p.2} := Iff.rfl

/-- The universal congruence `⊤` is closed. -/
theorem isClosedCongruence_top : IsClosedCongruence (⊤ : Con S) := by
  suffices {p : S × S | (⊤ : Con S) p.1 p.2} = Set.univ by
    rw [isClosedCongruence_iff, this]; exact isClosed_univ
  ext ⟨x, y⟩; exact ⟨fun _ => trivial, fun _ => trivial⟩

private lemma con_sInf_iff {T : Type u} [Mul T] {𝒜 : Set (Con T)} {x y : T} :
    sInf 𝒜 x y ↔ ∀ ρ ∈ 𝒜, ρ x y := by
  have h := congrFun (congrFun (Con.coe_sInf 𝒜) x) y; simp [Iff.of_eq h]

/-- Any infimum of closed congruences is a closed congruence. -/
theorem isClosedCongruence_sInf {𝒜 : Set (Con S)} (h𝒜 : ∀ ρ ∈ 𝒜, IsClosedCongruence ρ) :
    IsClosedCongruence (sInf 𝒜) := by
  rw [isClosedCongruence_iff]
  have heq : {p : S × S | sInf 𝒜 p.1 p.2} = ⋂ ρ ∈ 𝒜, {p : S × S | ρ p.1 p.2} := by
    ext ⟨x, y⟩; simp [con_sInf_iff]
  rw [heq]; exact isClosed_biInter h𝒜

/-- The kernel congruence of any continuous multiplicative homomorphism into a Hausdorff space is
closed. -/
theorem isClosedCongruence_ker {T : Type v} [Mul T] [TopologicalSpace T] [T2Space T]
    {F : Type*} [FunLike F S T] [MulHomClass F S T] {f : F} (hf : Continuous f) :
    IsClosedCongruence (Con.ker f) :=
  isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd)

/-- The least closed congruence on `S` containing a binary relation `R`. -/
def closedConGen (R : S → S → Prop) : Con S :=
  sInf {ρ : Con S | IsClosedCongruence ρ ∧ ∀ x y, R x y → ρ x y}
theorem closedConGen_def (R : S → S → Prop) :
    closedConGen R = sInf {ρ : Con S | IsClosedCongruence ρ ∧ ∀ x y, R x y → ρ x y} := by rfl

/-- `closedConGen R` is always a closed congruence. -/
theorem isClosedCongruence_closedConGen (R : S → S → Prop) :
    IsClosedCongruence (closedConGen R) := isClosedCongruence_sInf fun _ h => h.1

/-- `closedConGen R` contains every pair related by `R`. -/
theorem le_closedConGen {R : S → S → Prop} {x y : S} (h : R x y) : closedConGen R x y :=
  con_sInf_iff.mpr fun _ hρ => hρ.2 x y h

/-- Minimality characterization of `closedConGen R` among closed congruences. -/
theorem closedConGen_le_iff {R : S → S → Prop} {ρ : Con S} (hρ : IsClosedCongruence ρ) :
    closedConGen R ≤ ρ ↔ ∀ x y, R x y → ρ x y :=
  ⟨fun hle _ _ hR => hle (le_closedConGen hR), fun h => sInf_le ⟨hρ, h⟩⟩

/-- Monotonicity of `closedConGen` with respect to the generating relation. -/
theorem closedConGen_mono {R₁ R₂ : S → S → Prop} (h : ∀ x y, R₁ x y → R₂ x y) :
    closedConGen R₁ ≤ closedConGen R₂ :=
  (closedConGen_le_iff (isClosedCongruence_closedConGen R₂)).mpr fun x y h₁ =>
    le_closedConGen (h x y h₁)

end ClosedCongruences

/-- A semigroup `Q` is a *group semigroup* if it admits a two-sided identity and two-sided
inverses. -/
def IsGroupSemigroup (Q : Type u) [Semigroup Q] : Prop :=
  ∃ e : Q, (∀ x : Q, e * x = x ∧ x * e = x) ∧ ∀ x : Q, ∃ y : Q, x * y = e ∧ y * x = e
theorem isGroupSemigroup_def (Q : Type u) [Semigroup Q] : IsGroupSemigroup Q =
    (∃ e : Q, (∀ x : Q, e * x = x ∧ x * e = x) ∧ ∀ x : Q, ∃ y : Q, x * y = e ∧ y * x = e) := by rfl
@[simp, grind =] theorem isGroupSemigroup_iff {Q : Type u} [Semigroup Q] : IsGroupSemigroup Q ↔
    ∃ e : Q, (∀ x : Q, e * x = x ∧ x * e = x) ∧ ∀ x : Q, ∃ y : Q, x * y = e ∧ y * x = e := Iff.rfl

/-- On a monoid, `IsGroupSemigroup` holds if and only if every element is a unit. -/
theorem isGroupSemigroup_monoid_iff {Q : Type u} [Monoid Q] :
    IsGroupSemigroup Q ↔ ∀ x : Q, IsUnit x := by
  refine ⟨?_, fun h => ⟨1, fun x => ⟨one_mul x, mul_one x⟩, fun x => ?_⟩⟩
  · rintro ⟨e, hid, hinv⟩ x; have he : e = 1 := by simpa using (hid 1).1
    subst he; obtain ⟨y, hxy, hyx⟩ := hinv x; exact ⟨⟨x, y, hxy, hyx⟩, rfl⟩
  · obtain ⟨u, rfl⟩ := h x; exact ⟨↑u⁻¹, u.mul_inv, u.inv_mul⟩

/-- Every group satisfies `IsGroupSemigroup`. -/
theorem isGroupSemigroup_of_group {G : Type u} [Group G] : IsGroupSemigroup G :=
  isGroupSemigroup_monoid_iff.mpr Group.isUnit

/-- A congruence `ρ` on `S` is a *group congruence* if `ρ.Quotient` is a group semigroup. -/
def IsGroupCongruence {S : Type u} [Semigroup S] (ρ : Con S) : Prop := IsGroupSemigroup ρ.Quotient
theorem isGroupCongruence_def {S : Type u} [Semigroup S] (ρ : Con S) :
    IsGroupCongruence ρ = IsGroupSemigroup ρ.Quotient := by rfl
@[simp, grind =] theorem isGroupCongruence_iff {S : Type u} [Semigroup S] {ρ : Con S} :
    IsGroupCongruence ρ ↔ IsGroupSemigroup ρ.Quotient := Iff.rfl

/-- Canonical `Group` structure on `ρ.Quotient` induced by a group congruence `ρ` on a monoid `M`,
extending the standard `Monoid ρ.Quotient` instance definitionally. -/
@[instance_reducible]
noncomputable def IsGroupCongruence.toGroup {M : Type u} [Monoid M] {ρ : Con M}
    (h : IsGroupCongruence ρ) : Group ρ.Quotient :=
  let hinv : ∀ x : ρ.Quotient, ∃ y : ρ.Quotient, x * y = 1 ∧ y * x = 1 := fun x => by
    obtain ⟨u, rfl⟩ := isGroupSemigroup_monoid_iff.mp h x; exact ⟨↑u⁻¹, u.mul_inv, u.inv_mul⟩
  { (inferInstance : Monoid ρ.Quotient) with
    inv := fun x => Classical.choose (hinv x)
    inv_mul_cancel := fun x => (Classical.choose_spec (hinv x)).2 }

/-- On a compact Hausdorff space, the quotient by any closed congruence is Hausdorff. -/
theorem IsClosedCongruence.t2Space_quotient {S : Type u} [Mul S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] {ρ : Con S} (hρ : IsClosedCongruence ρ) :
    T2Space ρ.Quotient := by
  change T2Space (Quotient ρ.toSetoid); let _ : Setoid S := ρ.toSetoid
  have hclosedMap : IsClosedMap (Quotient.mk' : S → Quotient ρ.toSetoid) := fun F hF => by
    rw [isClosed_coinduced]
    have heq : (Quotient.mk' : S → Quotient ρ.toSetoid) ⁻¹' (Quotient.mk' '' F) =
        Prod.fst '' ({p : S × S | ρ p.1 p.2} ∩ (Set.univ ×ˢ F)) := by
      ext x; simp only [Set.mem_preimage, Set.mem_image, Quotient.eq', Prod.exists,
        Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, true_and]
      exact ⟨fun ⟨y, hyF, hyx⟩ => ⟨x, y, ⟨ρ.symm hyx, hyF⟩, rfl⟩,
        fun ⟨_, y, ⟨hxy, hyF⟩, rfl⟩ => ⟨y, hyF, ρ.symm hxy⟩⟩
    rw [heq]; exact ((hρ.inter (isClosed_univ.prod hF)).isCompact.image continuous_fst).isClosed
  refine ⟨fun q₁ q₂ hne => ?_⟩
  obtain ⟨x₁, rfl⟩ := Quotient.exists_rep q₁; obtain ⟨x₂, rfl⟩ := Quotient.exists_rep q₂
  have hfiber : ∀ x₀ : S, IsClosed ((Quotient.mk' : S → Quotient ρ.toSetoid) ⁻¹' {⟦x₀⟧}) :=
    fun x₀ => by
      have heq : (Quotient.mk' : S → Quotient ρ.toSetoid) ⁻¹' {⟦x₀⟧} =
          (fun x : S => (x, x₀)) ⁻¹' {p : S × S | ρ p.1 p.2} := by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        exact Quotient.eq'
      rw [heq]; exact hρ.preimage (continuous_id.prodMk continuous_const)
  obtain ⟨U₁, U₂, hU₁, hU₂, hsub₁, hsub₂, hdisjU⟩ := normal_separation (hfiber x₁) (hfiber x₂)
    (Set.disjoint_left.mpr fun _ hx₁ hx₂ => hne (hx₁.symm.trans hx₂))
  refine ⟨((Quotient.mk' : S → Quotient ρ.toSetoid) '' U₁ᶜ)ᶜ,
    ((Quotient.mk' : S → Quotient ρ.toSetoid) '' U₂ᶜ)ᶜ,
    (hclosedMap _ hU₁.isClosed_compl).isOpen_compl,
    (hclosedMap _ hU₂.isClosed_compl).isOpen_compl,
    fun ⟨z, hz, hzx⟩ => hz (hsub₁ hzx), fun ⟨z, hz, hzx⟩ => hz (hsub₂ hzx), ?_⟩
  rw [Set.disjoint_left]; intro q hq₁ hq₂; obtain ⟨z, rfl⟩ := Quotient.exists_rep q
  exact Set.disjoint_left.mp hdisjU
    (by_contra fun hz => hq₁ ⟨z, hz, rfl⟩) (by_contra fun hz => hq₂ ⟨z, hz, rfl⟩)

/-- On a compact Hausdorff magma, a congruence is closed if and only if its quotient is
Hausdorff. -/
theorem isClosedCongruence_iff_t2Space_quotient {S : Type u} [Mul S] [TopologicalSpace S]
    [CompactSpace S] [T2Space S] {ρ : Con S} :
    IsClosedCongruence ρ ↔ T2Space ρ.Quotient := by
  refine ⟨IsClosedCongruence.t2Space_quotient, fun hT2 => ?_⟩
  rw [← Con.ker_mkMulHom_eq ρ]
  exact @isClosedCongruence_ker S _ _ ρ.Quotient _ _ hT2 _ _ _ _ continuous_quotient_mk'

section GroupCongruences
variable (G : Type u) [Group G]

/-- The least closed congruence $\Theta$ on `Ultrafilter G` merging idempotents to `1`. -/
def thetaCon : Con (Ultrafilter G) := closedConGen fun u v => IsIdempotentElem u ∧ v = 1
theorem thetaCon_def : thetaCon G = closedConGen fun u v => IsIdempotentElem u ∧ v = 1 := by rfl

/-- The least closed congruence $\Xi$ on `Ultrafilter G` merging Schur ultrafilters to `1`. -/
def xiCon : Con (Ultrafilter G) := closedConGen fun u v => IsSchur u ∧ v = 1
theorem xiCon_def : xiCon G = closedConGen fun u v => IsSchur u ∧ v = 1 := by rfl

theorem isClosedCongruence_thetaCon : IsClosedCongruence (thetaCon G) :=
  isClosedCongruence_closedConGen _
theorem isClosedCongruence_xiCon : IsClosedCongruence (xiCon G) :=
  isClosedCongruence_closedConGen _

/-- Inclusion $\Theta \le \Xi$ on `Ultrafilter G`. -/
theorem thetaCon_le_xiCon : thetaCon G ≤ xiCon G :=
  closedConGen_mono fun _ _ ⟨hu, hv⟩ => ⟨IsIdempotentElem.isSchur hu, hv⟩

variable {G}

theorem thetaCon_rel_one_of_isIdempotentElem {u : Ultrafilter G} (hu : IsIdempotentElem u) :
    thetaCon G u 1 := le_closedConGen ⟨hu, rfl⟩
theorem xiCon_rel_one_of_isSchur {u : Ultrafilter G} (hu : IsSchur u) :
    xiCon G u 1 := le_closedConGen ⟨hu, rfl⟩

/-- Canonical homomorphism $\mathfrak{h}_\rho : G \to \beta G_d / \rho$ sending `x : G` to the
`ρ`-equivalence class of `pure x`. -/
def canonicalQuotientHom (ρ : Con (Ultrafilter G)) : G →* ρ.Quotient :=
  ρ.mk'.comp (pureMonoidHom G)
theorem canonicalQuotientHom_def (ρ : Con (Ultrafilter G)) :
    canonicalQuotientHom ρ = ρ.mk'.comp (pureMonoidHom G) := by rfl
@[simp, grind =] theorem canonicalQuotientHom_apply (ρ : Con (Ultrafilter G)) (x : G) :
    canonicalQuotientHom ρ x = ρ.mk' (pure x) := by rfl

/-- The image of `canonicalQuotientHom ρ` is dense in `ρ.Quotient`. -/
theorem denseRange_canonicalQuotientHom (ρ : Con (Ultrafilter G)) :
    DenseRange (canonicalQuotientHom ρ) :=
  isQuotientMap_quotient_mk'.surjective.denseRange.comp denseRange_pure continuous_quotient_mk'

end GroupCongruences

section TopGroupCongruences
variable (G : Type u) [Group G] [TopologicalSpace G]

/-- The least closed congruence $\Phi$ merging idempotents and `Ult(G)` to `1`. -/
def phiCon : Con (Ultrafilter G) :=
  closedConGen fun u v => (IsIdempotentElem u ∨ u ∈ ultSet G) ∧ v = 1
theorem phiCon_def :
    phiCon G = closedConGen fun u v => (IsIdempotentElem u ∨ u ∈ ultSet G) ∧ v = 1 := by rfl

/-- The least closed congruence $\Psi$ merging Schur ultrafilters and `Ult(G)` to `1`. -/
def psiCon : Con (Ultrafilter G) :=
  closedConGen fun u v => (IsSchur u ∨ u ∈ ultSet G) ∧ v = 1
theorem psiCon_def :
    psiCon G = closedConGen fun u v => (IsSchur u ∨ u ∈ ultSet G) ∧ v = 1 := by rfl

theorem isClosedCongruence_phiCon : IsClosedCongruence (phiCon G) :=
  isClosedCongruence_closedConGen _
theorem isClosedCongruence_psiCon : IsClosedCongruence (psiCon G) :=
  isClosedCongruence_closedConGen _
theorem thetaCon_le_phiCon : thetaCon G ≤ phiCon G :=
  closedConGen_mono fun _ _ ⟨hu, hv⟩ => ⟨Or.inl hu, hv⟩
theorem phiCon_le_psiCon : phiCon G ≤ psiCon G :=
  closedConGen_mono fun _ _ ⟨hu, hv⟩ => ⟨hu.imp IsIdempotentElem.isSchur id, hv⟩
theorem xiCon_le_psiCon : xiCon G ≤ psiCon G :=
  closedConGen_mono fun _ _ ⟨hu, hv⟩ => ⟨Or.inl hu, hv⟩

/-- When `G` is discrete, the congruences $\Phi$ and $\Theta$ coincide. -/
theorem phiCon_eq_thetaCon_of_discreteTopology [DiscreteTopology G] : phiCon G = thetaCon G := by
  refine le_antisymm ?_ (thetaCon_le_phiCon G)
  rw [phiCon_def, closedConGen_le_iff (isClosedCongruence_thetaCon G)]; rintro u _ ⟨hu | hu, rfl⟩
  · exact thetaCon_rel_one_of_isIdempotentElem hu
  · rw [ultSet_eq_singleton_one_of_discreteTopology, Set.mem_singleton_iff] at hu
    exact hu ▸ (thetaCon G).refl 1

/-- When `G` is discrete, the congruences $\Psi$ and $\Xi$ coincide. -/
theorem psiCon_eq_xiCon_of_discreteTopology [DiscreteTopology G] : psiCon G = xiCon G := by
  refine le_antisymm ?_ (xiCon_le_psiCon G)
  rw [psiCon_def, closedConGen_le_iff (isClosedCongruence_xiCon G)]; rintro u _ ⟨hu | hu, rfl⟩
  · exact xiCon_rel_one_of_isSchur hu
  · rw [ultSet_eq_singleton_one_of_discreteTopology, Set.mem_singleton_iff] at hu
    exact hu ▸ (xiCon G).refl 1

variable {G}
theorem phiCon_rel_one_of_isIdempotentElem {u : Ultrafilter G} (hu : IsIdempotentElem u) :
    phiCon G u 1 := le_closedConGen ⟨Or.inl hu, rfl⟩
theorem phiCon_rel_one_of_mem_ultSet {u : Ultrafilter G} (hu : u ∈ ultSet G) :
    phiCon G u 1 := le_closedConGen ⟨Or.inr hu, rfl⟩
theorem psiCon_rel_one_of_isSchur {u : Ultrafilter G} (hu : IsSchur u) :
    psiCon G u 1 := le_closedConGen ⟨Or.inl hu, rfl⟩
theorem psiCon_rel_one_of_mem_ultSet {u : Ultrafilter G} (hu : u ∈ ultSet G) :
    psiCon G u 1 := le_closedConGen ⟨Or.inr hu, rfl⟩

end TopGroupCongruences

/-! ### Bohr compactifications, chart groups, and universal chartifications -/

/-- Universal characterization of the Bohr compactification `(B, b)` of a topological group `G`. -/
structure IsBohrCompactification (G : Type u) [Group G] [TopologicalSpace G]
    (B : Type v) [Group B] [TopologicalSpace B] (b : G →* B) : Prop where
  /-- Compactness of `B`. -/
  compactSpace : CompactSpace B
  /-- Hausdorff separation of `B`. -/
  t2Space : T2Space B
  /-- Topological group structure on `B`. -/
  isTopologicalGroup : IsTopologicalGroup B
  /-- Continuity of `b : G →* B`. -/
  continuous_map : Continuous b
  /-- Density of `Set.range b` in `B`. -/
  denseRange_map : DenseRange b
  /-- Universal lifting property into compact Hausdorff topological groups. -/
  universal : ∀ {H : Type u} [Group H] [TopologicalSpace H] [CompactSpace H] [T2Space H]
    [IsTopologicalGroup H] (f : G →* H), Continuous f → ∃ g : B →* H, Continuous g ∧ g.comp b = f

/-- Universe-polymorphic lifting property of a Bohr compactification into `H : Type w`. -/
theorem IsBohrCompactification.lift_univ {G : Type u} [Group G] [TopologicalSpace G]
    {B : Type v} [Group B] [TopologicalSpace B] {b : G →* B} (hB : IsBohrCompactification G B b)
    {H : Type w} [Group H] [TopologicalSpace H] [CompactSpace H] [T2Space H]
    [IsTopologicalGroup H] (f : G →* H) (hf : Continuous f) :
    ∃ g : B →* H, Continuous g ∧ g.comp b = f := by
  let K : Subgroup H := f.range.topologicalClosure
  have hcptK : CompactSpace K :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure f.range).isCompact
  let φ : K → Set (Set G) := fun k => {S : Set G | (k : H) ∈ closure (f '' S)}
  have hφ : Function.Injective φ := fun k₁ k₂ heq => by
    ext; by_contra hne
    obtain ⟨U, V, hU, hV, hk₁U, hk₂V, hdisj⟩ := t2_separation hne
    have hmem₁ : f ⁻¹' U ∈ φ k₁ := by
      simp only [φ, Set.mem_ofPred_eq, mem_closure_iff]; intro W hW hk₁W
      have hk₁cl : (k₁ : H) ∈ closure (f.range : Set H) := by
        rw [← Subgroup.topologicalClosure_coe]; exact k₁.2
      obtain ⟨_, ⟨hWU, g, rfl⟩⟩ := mem_closure_iff.mp hk₁cl (W ∩ U) (hW.inter hU) ⟨hk₁W, hk₁U⟩
      exact ⟨f g, hWU.1, g, hWU.2, rfl⟩
    rw [heq] at hmem₁
    obtain ⟨_, hyV, g, hgU, rfl⟩ := mem_closure_iff.mp hmem₁ V hV hk₂V
    exact Set.disjoint_left.mp hdisj hgU hyV
  let _ : Small.{u} K := small_of_injective hφ
  let e : K ≃ Shrink.{u} K := equivShrink.{u} K
  let τS : TopologicalSpace (Shrink.{u} K) := TopologicalSpace.induced e.symm inferInstance
  have he_symm_cont : Continuous e.symm := continuous_induced_dom
  have he_cont : Continuous e := continuous_induced_rng.mpr <| by
    have heq : e.symm ∘ e = id := funext e.left_inv; rw [heq]; exact continuous_id
  let eh : K ≃ₜ Shrink.{u} K := ⟨e, he_cont, he_symm_cont⟩
  have hcptS : CompactSpace (Shrink.{u} K) := eh.compactSpace
  have ht2S : T2Space (Shrink.{u} K) := eh.t2Space
  let em : K ≃* Shrink.{u} K := { e with map_mul' := equivShrink_mul }
  have htopS : IsTopologicalGroup (Shrink.{u} K) :=
    { continuous_mul := continuous_induced_rng.mpr <| by
        have heq : (e.symm ∘ fun p : Shrink.{u} K × Shrink.{u} K => p.1 * p.2) =
            fun p => e.symm p.1 * e.symm p.2 := funext fun p => equivShrink_symm_mul p.1 p.2
        rw [heq]; exact (he_symm_cont.comp continuous_fst).mul (he_symm_cont.comp continuous_snd)
      continuous_inv := continuous_induced_rng.mpr <| by
        have heq : (e.symm ∘ Inv.inv : Shrink.{u} K → K) = Inv.inv ∘ e.symm :=
          funext fun p => equivShrink_symm_inv p
        rw [heq]; exact continuous_inv.comp he_symm_cont }
  let fK : G →* K := f.codRestrict K fun x => subset_closure ⟨x, rfl⟩
  let fS : G →* Shrink.{u} K := em.toMonoidHom.comp fK
  obtain ⟨gS, hgS, hgS_comp⟩ := hB.universal fS (he_cont.comp (hf.subtype_mk _))
  refine ⟨K.subtype.comp (em.symm.toMonoidHom.comp gS),
    continuous_subtype_val.comp (he_symm_cont.comp hgS), ?_⟩
  ext x; have h1 := congrArg (fun h : G →* Shrink.{u} K => em.symm (h x)) hgS_comp
  exact congrArg Subtype.val (by simpa [fS] using h1)

/-- Uniqueness of the lifted homomorphism out of a Bohr compactification into a Hausdorff group. -/
theorem IsBohrCompactification.hom_ext {G : Type u} [Group G] [TopologicalSpace G]
    {B : Type v} [Group B] [TopologicalSpace B] {b : G →* B} (hB : IsBohrCompactification G B b)
    {H : Type w} [Group H] [TopologicalSpace H] [T2Space H]
    {g₁ g₂ : B →* H} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (h : g₁.comp b = g₂.comp b) : g₁ = g₂ :=
  DFunLike.coe_injective (hB.denseRange_map.equalizer hg₁ hg₂ (congrArg DFunLike.coe h))

/-- Uniqueness of the Bohr compactification up to `ContinuousMulEquiv`. -/
noncomputable def IsBohrCompactification.continuousMulEquiv
    {G : Type u} [Group G] [TopologicalSpace G]
    {B₁ : Type v} [Group B₁] [TopologicalSpace B₁] {b₁ : G →* B₁}
    {B₂ : Type w} [Group B₂] [TopologicalSpace B₂] {b₂ : G →* B₂}
    (h₁ : IsBohrCompactification G B₁ b₁) (h₂ : IsBohrCompactification G B₂ b₂) : B₁ ≃ₜ* B₂ := by
  let _ := h₁.compactSpace; let _ := h₁.t2Space; let _ := h₁.isTopologicalGroup
  let _ := h₂.compactSpace; let _ := h₂.t2Space; let _ := h₂.isTopologicalGroup
  have hex₁₂ := h₁.lift_univ b₂ h₂.continuous_map; have hex₂₁ := h₂.lift_univ b₁ h₁.continuous_map
  let g₁₂ : B₁ →* B₂ := Classical.choose hex₁₂; have hg₁₂ := Classical.choose_spec hex₁₂
  let g₂₁ : B₂ →* B₁ := Classical.choose hex₂₁; have hg₂₁ := Classical.choose_spec hex₂₁
  have hleft : g₂₁.comp g₁₂ = MonoidHom.id B₁ := h₁.hom_ext (hg₂₁.1.comp hg₁₂.1) continuous_id
    (by rw [MonoidHom.comp_assoc, hg₁₂.2, hg₂₁.2, MonoidHom.id_comp])
  have hright : g₁₂.comp g₂₁ = MonoidHom.id B₂ := h₂.hom_ext (hg₁₂.1.comp hg₂₁.1) continuous_id
    (by rw [MonoidHom.comp_assoc, hg₂₁.2, hg₁₂.2, MonoidHom.id_comp])
  exact { toEquiv := ⟨g₁₂, g₂₁, DFunLike.congr_fun hleft, DFunLike.congr_fun hright⟩
          map_mul' := g₁₂.map_mul, continuous_toFun := hg₁₂.1, continuous_invFun := hg₂₁.1 }

/-- A right-topological group `G` is *admissible* if its topological centre `Λ(G)` is dense. -/
class IsAdmissibleRightTopologicalGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop
    extends IsRightTopologicalSemigroup G where
  /-- Density of the topological centre `Λ(G)` in `G`. -/
  dense_topologicalCentre : Dense (topologicalCentre G : Set G)

/-- A *chart group* is a compact Hausdorff admissible right-topological group. -/
class IsChartGroup (G : Type u) [Group G] [TopologicalSpace G] : Prop
    extends CompactSpace G, T2Space G, IsAdmissibleRightTopologicalGroup G

/-- Constructor building `IsChartGroup G` from `CompactSpace`, `T2Space`,
`IsRightTopologicalSemigroup`, and density of `topologicalCentre G`. -/
theorem IsChartGroup.mk' {G : Type u} [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
    [IsRightTopologicalSemigroup G] (hdense : Dense (topologicalCentre G : Set G)) :
    IsChartGroup G := { dense_topologicalCentre := hdense }

/-- Every compact Hausdorff topological group is a chart group. -/
theorem isChartGroup_of_isTopologicalGroup (G : Type u) [Group G] [TopologicalSpace G]
    [CompactSpace G] [T2Space G] [IsTopologicalGroup G] : IsChartGroup G := by
  refine IsChartGroup.mk' ?_
  rw [topologicalCentre_eq_top_of_separatelyContinuousMul]; exact dense_univ

/-- Semigroup-level predicate stating that `S` is a compact Hausdorff right-topological group
semigroup with dense topological centre. -/
def IsChartSemigroup (S : Type u) [Semigroup S] [TopologicalSpace S] : Prop :=
  IsGroupSemigroup S ∧ CompactSpace S ∧ T2Space S ∧ IsRightTopologicalSemigroup S ∧
    Dense (topologicalCentre S : Set S)
theorem isChartSemigroup_def (S : Type u) [Semigroup S] [TopologicalSpace S] :
    IsChartSemigroup S = (IsGroupSemigroup S ∧ CompactSpace S ∧ T2Space S ∧
      IsRightTopologicalSemigroup S ∧ Dense (topologicalCentre S : Set S)) := by rfl
@[simp, grind =] theorem isChartSemigroup_iff {S : Type u} [Semigroup S] [TopologicalSpace S] :
    IsChartSemigroup S ↔ IsGroupSemigroup S ∧ CompactSpace S ∧ T2Space S ∧
      IsRightTopologicalSemigroup S ∧ Dense (topologicalCentre S : Set S) := Iff.rfl

/-- On a group equipped with a topology, `IsChartSemigroup` is equivalent to `IsChartGroup`. -/
theorem isChartSemigroup_group_iff {G : Type u} [Group G] [TopologicalSpace G] :
    IsChartSemigroup G ↔ IsChartGroup G :=
  ⟨fun ⟨_, hcpt, ht2, hrt, hdense⟩ => @IsChartGroup.mk' G _ _ hcpt ht2 hrt hdense,
    fun h => ⟨isGroupSemigroup_of_group, h.toCompactSpace, h.toT2Space,
      h.toIsRightTopologicalSemigroup, IsAdmissibleRightTopologicalGroup.dense_topologicalCentre⟩⟩

/-- Projection from `IsChartSemigroup ρ.Quotient` to `IsGroupCongruence ρ`. -/
theorem IsChartSemigroup.isGroupCongruence {S : Type u} [Semigroup S] [TopologicalSpace S]
    {ρ : Con S} (h : IsChartSemigroup ρ.Quotient) : IsGroupCongruence ρ := h.1

/-- Equipping a monoid quotient `ρ.Quotient` satisfying `IsChartSemigroup` with its canonical
group structure yields an `IsChartGroup`. -/
theorem IsChartSemigroup.toIsChartGroup {M : Type u} [Monoid M] [TopologicalSpace M] {ρ : Con M}
    (h : IsChartSemigroup ρ.Quotient) :
    @IsChartGroup ρ.Quotient h.isGroupCongruence.toGroup inferInstance := by
  have h' := isChartSemigroup_iff.mp h
  exact @IsChartGroup.mk' ρ.Quotient h.isGroupCongruence.toGroup inferInstance
    h'.2.1 h'.2.2.1 h'.2.2.2.1 h'.2.2.2.2

/-- Universal characterization of the universal chartification `(C, c)` of `G`. -/
structure IsUniversalChartification (G : Type u) [Group G] [TopologicalSpace G]
    (C : Type v) [Group C] [TopologicalSpace C] (c : G →* C) : Prop where
  /-- Chart group structure on `C`. -/
  isChartGroup : IsChartGroup C
  /-- Continuity of `c : G →* C`. -/
  continuous_map : Continuous c
  /-- Density of `Set.range c` in `C`. -/
  denseRange_map : DenseRange c
  /-- Inclusion of `Set.range c` in the topological centre `Λ(C)`. -/
  range_subset_topologicalCentre : Set.range c ⊆ (topologicalCentre C : Set C)
  /-- Universal lifting property into chart groups for maps into `Λ(H)`. -/
  universal : ∀ {H : Type u} [Group H] [TopologicalSpace H] [IsChartGroup H] (f : G →* H),
    Continuous f → Set.range f ⊆ (topologicalCentre H : Set H) →
      ∃ g : C →* H, Continuous g ∧ g.comp c = f

/-- Uniqueness of the lifted homomorphism out of a universal chartification. -/
theorem IsUniversalChartification.hom_ext {G : Type u} [Group G] [TopologicalSpace G]
    {C : Type v} [Group C] [TopologicalSpace C] {c : G →* C}
    (hC : IsUniversalChartification G C c)
    {H : Type w} [Group H] [TopologicalSpace H] [T2Space H]
    {g₁ g₂ : C →* H} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (h : g₁.comp c = g₂.comp c) : g₁ = g₂ :=
  DFunLike.coe_injective (hC.denseRange_map.equalizer hg₁ hg₂ (congrArg DFunLike.coe h))

/-- Uniqueness of the universal chartification in `Type u` up to `ContinuousMulEquiv`. -/
noncomputable def IsUniversalChartification.continuousMulEquiv
    {G : Type u} [Group G] [TopologicalSpace G]
    {C₁ : Type u} [Group C₁] [TopologicalSpace C₁] {c₁ : G →* C₁}
    {C₂ : Type u} [Group C₂] [TopologicalSpace C₂] {c₂ : G →* C₂}
    (h₁ : IsUniversalChartification G C₁ c₁) (h₂ : IsUniversalChartification G C₂ c₂) :
    C₁ ≃ₜ* C₂ := by
  let _ := h₁.isChartGroup; let _ := h₂.isChartGroup
  have hex₁₂ := h₁.universal c₂ h₂.continuous_map h₂.range_subset_topologicalCentre
  have hex₂₁ := h₂.universal c₁ h₁.continuous_map h₁.range_subset_topologicalCentre
  let g₁₂ : C₁ →* C₂ := Classical.choose hex₁₂; have hg₁₂ := Classical.choose_spec hex₁₂
  let g₂₁ : C₂ →* C₁ := Classical.choose hex₂₁; have hg₂₁ := Classical.choose_spec hex₂₁
  have hleft : g₂₁.comp g₁₂ = MonoidHom.id C₁ := h₁.hom_ext (hg₂₁.1.comp hg₁₂.1) continuous_id
    (by rw [MonoidHom.comp_assoc, hg₁₂.2, hg₂₁.2, MonoidHom.id_comp])
  have hright : g₁₂.comp g₂₁ = MonoidHom.id C₂ := h₂.hom_ext (hg₁₂.1.comp hg₂₁.1) continuous_id
    (by rw [MonoidHom.comp_assoc, hg₂₁.2, hg₁₂.2, MonoidHom.id_comp])
  exact { toEquiv := ⟨g₁₂, g₂₁, DFunLike.congr_fun hleft, DFunLike.congr_fun hright⟩
          map_mul' := g₁₂.map_mul, continuous_toFun := hg₁₂.1, continuous_invFun := hg₂₁.1 }

end Papers.arxiv_2409_07280
