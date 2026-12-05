module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystyna Mruczek-Nasieniewska, Mateusz
   Klonowski, "Decomposition of P{\l}onka sums into direct systems", arXiv:2402.14681,
   https://arxiv.org/abs/2402.14681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.UniversalAlgebra.PlonkaSum
public import Mathlib.Order.Cover

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Card

/-!
# Isolated Algebras, Frames, and Complement Algebras

This module formalizes Section 1 (preliminaries) and Section 3.1 (isolated algebras, frames of
isolated algebras, and complement algebras) of Mruczek-Nasieniewska and Klonowski,
*Decomposition of Płonka sums into direct systems* (`arXiv:2402.14681`).

## Main declarations

- `HasArityGE2`: language condition requiring at least one operation symbol of arity `≥ 2`.
- `piecewiseFun`: extension `f_φ : M → M` of a homomorphism `φ : B →[L] C` by the identity.
- `IsIsolated`, `IsoSub`: subalgebras isolated with respect to `M` and their join-semilattice.
- `ds_to_alg_spl`, `ds_to_spl_1`..`ds_to_spl_6`: properties of downward-cone subalgebras `Aᵢ⁺`.
- `IsolatedFrame`: frames of isolated algebras (conditions F1–F3) and induced structures.
- `ds_to_saf_1`, `ds_to_saf_2`, `ds_to_saf_3_repaired`: embedding of a non-trivial direct system's
  downward cones as a frame of isolated algebras.
- `IsolatedFrame.compSub`: complement algebras `Aᵢ⁻ = Aᵢ \ ⋃_{j < i} Aⱼ` partitioning `M`.

## Source correspondence

- Definition 5 (`def:algebra-splitujaca`): `IsIsolated`, `IsoSub`, `IsIsolatedWrt`.
- Equation `def:Spl+` and Fact 6 (`fa:DS->AlgSpl`): `PlonkaSum.coneSubstructure`, `ds_to_alg_spl`.
- Fact 7 (`fa:DS->Spl`, parts 1–6): `ds_to_spl_1`, `ds_to_spl_2`, `ds_to_spl_3`, `ds_to_spl_4`,
  `ds_to_spl_5`, `ds_to_spl_6`.
- Fact 8 (`fa:Spl-subseteq`): `isIsolatedWrt_iff_subset`.
- Fact 9 (`fa:odejmowanie-SP`): `sdiff_closed_of_iso`, `sdiffSubstructure`,
  `sdiffSubstructure_nonempty`.
- Fact 10 (`fa:suma-SP`): `not_exists_substructure_iUnion`.
- Fact 11 (`fa:iloczyn-SP`): `iInf_isIsolated`, `iInfIsoSub`.
- Corollary 12 (`wn:odejmowanie+suma-SP`): `complement_nonempty_and_closed`.
- Fact 13 (`fa:spl.pol-krata`): `instSemilatticeSupIsoSub`.
- Definition 14 (`def:SAF`): `IsolatedFrame`.
- Fact 15 (`fa:SAF-wlasnosci`, parts 1–3): `IsolatedFrame.iUnion_eq_univ`, `disjoint_of_isMin`,
  `exists_least_mem`.
- Fact 16 (unlabelled, `main.tex:475`): `IsolatedFrame.inducedStructure_eq`.
- Fact 17 (`fa:DS=SAF`, parts 1–3): `ds_to_saf_1`, `ds_to_saf_2`, `ds_to_saf_3_repaired`.
- Equation `def:-A` (`main.tex:522`): `IsolatedFrame.compSub`, `compSub_nonempty`,
  `compSub_pairwise_disjoint`, `iUnion_compSub_eq_univ`.

## Formalization notes

Fact 17.3 (`fa:DS=SAF` part 3, `main.tex:493`) omits the non-triviality hypothesis `[Nontrivial ι]`
required by frame condition F1; `ds_to_saf_3_repaired` supplies `[Nontrivial ι]`, and
`ErrataCounterexamples.lean` refutes the unrepaired statement on the 1-element direct system of
`A₃`. See `README.md#formalization-notes`.
-/

public section

universe u v u₁ w

namespace Papers.arxiv_2402_14681

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

section Preliminaries

/-- A first-order language has at least one fundamental operation symbol of arity at least `2`. -/
@[expose] def HasArityGE2 (L : Language.{u, v}) : Prop :=
  ∃ n : ℕ, 2 ≤ n ∧ Nonempty (L.Functions n)

/-- Definitional equality for `HasArityGE2`. -/
theorem hasArityGE2_def (L : Language.{u, v}) :
    HasArityGE2 L = (∃ n : ℕ, 2 ≤ n ∧ Nonempty (L.Functions n)) := rfl

@[simp, grind =] theorem hasArityGE2_iff (L : Language.{u, v}) :
    HasArityGE2 L ↔ ∃ n : ℕ, 2 ≤ n ∧ Nonempty (L.Functions n) := Iff.rfl

/-- Extension `f_φ : M → M` of a homomorphism `φ : B →[L] C` between substructures of `M`,
acting as `φ` on `B` and as the identity outside `B`. -/
@[expose] noncomputable def piecewiseFun {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {B C : L.Substructure M} (φ : B →[L] C) (a : M) : M :=
  let _ := Classical.propDecidable
  if h : a ∈ B then (φ ⟨a, h⟩ : M) else a

/-- Definitional equality for `piecewiseFun`. -/
theorem piecewiseFun_def {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {B C : L.Substructure M} (φ : B →[L] C) (a : M) :
    piecewiseFun φ a =
      let _ := Classical.propDecidable
      if h : a ∈ B then (φ ⟨a, h⟩ : M) else a := rfl

@[simp] theorem piecewiseFun_of_mem {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {B C : L.Substructure M} (φ : B →[L] C) {a : M} (ha : a ∈ B) :
    piecewiseFun φ a = (φ ⟨a, ha⟩ : M) := by
  classical
  simp [piecewiseFun, ha]

@[simp] theorem piecewiseFun_of_not_mem {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {B C : L.Substructure M} (φ : B →[L] C) {a : M} (ha : a ∉ B) :
    piecewiseFun φ a = a := by
  classical
  simp [piecewiseFun, ha]

end Preliminaries

section IsolatedDef

/-- A subalgebra `B ≤ M` is isolated with respect to `M` if its universe is nonempty and
whenever any argument of a fundamental operation lies outside `B`, the result also lies outside
`B`. -/
structure IsIsolated (L : Language.{u, v}) {M : Type w} [L.Structure M]
    (B : L.Substructure M) : Prop where
  /-- The universe of an isolated algebra is nonempty. -/
  nonempty : (B : Set M).Nonempty
  /-- Fundamental operations cannot enter `B` when some argument lies outside `B`. -/
  not_mem_funMap : ∀ {n : ℕ} (fn : L.Functions n) (a : Fin n → M),
    (∃ i : Fin n, a i ∉ B) → funMap fn a ∉ B

/-- Type of nonempty isolated subalgebras of `M`. -/
@[ext]
structure IsoSub (L : Language.{u, v}) (M : Type w) [L.Structure M] where
  /-- Underlying substructure of `M`. -/
  toSubstructure : L.Substructure M
  /-- Proof that `toSubstructure` is isolated with respect to `M`. -/
  isIsolated : IsIsolated L toSubstructure

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Contrapositive characterization of isolatedness: if `funMap fn a ∈ B`, all arguments belong to
`B`. -/
theorem IsIsolated.mem_of_funMap_mem {B : L.Substructure M} (hB : IsIsolated L B)
    {n : ℕ} (fn : L.Functions n) (a : Fin n → M) (hfa : funMap fn a ∈ B) :
    ∀ i : Fin n, a i ∈ B := by
  intro i
  by_contra hai
  exact hB.not_mem_funMap fn a ⟨i, hai⟩ hfa

/-- Construct `IsIsolated L B` from nonemptiness and backward closure under operations. -/
theorem isIsolated_of_mem_of_funMap_mem {B : L.Substructure M} (hne : (B : Set M).Nonempty)
    (h : ∀ {n : ℕ} (fn : L.Functions n) (a : Fin n → M), funMap fn a ∈ B → ∀ i : Fin n, a i ∈ B) :
    IsIsolated L B where
  nonempty := hne
  not_mem_funMap := fun fn a ⟨i, hai⟩ hfa ↦ hai (h fn a hfa i)

/-- The top substructure `⊤` of a nonempty algebra is isolated. -/
theorem isIsolated_top [hM : Nonempty M] : IsIsolated L (⊤ : L.Substructure M) where
  nonempty :=
    let ⟨m⟩ := hM
    ⟨m, trivial⟩
  not_mem_funMap := fun _ _ ⟨_, hai⟩ ↦ (hai trivial).elim

/-- The relative notion "`B` is isolated with respect to `C`" for substructures `B, C ≤ M`. -/
@[expose] def IsIsolatedWrt (B C : L.Substructure M) : Prop :=
  B ≤ C ∧ IsIsolated L (B.comap C.subtype.toHom)

/-- Definitional equality for `IsIsolatedWrt`. -/
theorem isIsolatedWrt_def (B C : L.Substructure M) :
    IsIsolatedWrt B C = (B ≤ C ∧ IsIsolated L (B.comap C.subtype.toHom)) := rfl

@[simp, grind =] theorem isIsolatedWrt_iff (B C : L.Substructure M) :
    IsIsolatedWrt B C ↔ B ≤ C ∧ IsIsolated L (B.comap C.subtype.toHom) := Iff.rfl

instance : SetLike (IsoSub L M) M where
  coe B := (B.toSubstructure : Set M)
  coe_injective B C h := by
    ext x
    exact Set.ext_iff.mp h x

instance : PartialOrder (IsoSub L M) := .ofSetLike (IsoSub L M)

theorem mem_isoSub_iff (B : IsoSub L M) (x : M) :
    x ∈ B ↔ x ∈ B.toSubstructure := Iff.rfl

theorem coe_isoSub_eq (B : IsoSub L M) :
    (B : Set M) = (B.toSubstructure : Set M) := rfl

theorem isoSub_le_iff (B C : IsoSub L M) :
    B ≤ C ↔ B.toSubstructure ≤ C.toSubstructure := Iff.rfl

theorem toSubstructure_injective :
    Function.Injective (IsoSub.toSubstructure (L := L) (M := M)) :=
  fun _ _ h ↦ IsoSub.ext h

instance [Nonempty M] : Top (IsoSub L M) where
  top := ⟨⊤, isIsolated_top⟩

@[simp, grind =] theorem top_toSubstructure [Nonempty M] :
    (⊤ : IsoSub L M).toSubstructure = ⊤ := rfl

instance [Nonempty M] : OrderTop (IsoSub L M) where
  le_top _ _ _ := trivial

end IsolatedDef

section DirectSystemCones

variable {L : Language.{u, v}} [L.IsAlgebraic] [IsEmpty L.Constants]
  {ι : Type u₁} [SemilatticeSup ι]
  {G : ι → Type w} [∀ i, L.Structure (G i)]
  {f : ∀ i j, i ≤ j → G i →[L] G j}

/-- Each downward cone `Aᵢ⁺` is an isolated subalgebra of `PlonkaSum G f` when every component is
nonempty. -/
theorem ds_to_alg_spl [∀ i, Nonempty (G i)] (i : ι) :
    IsIsolated L (PlonkaSum.coneSubstructure G f i) where
  nonempty := PlonkaSum.coneSubstructure_nonempty i
  not_mem_funMap := fun {n} fn x ⟨l, hl⟩ hmem ↦ by
    cases n with
    | zero => exact isEmptyElim fn
    | succ k =>
      rw [PlonkaSum.mem_coneSubstructure_iff, PlonkaSum.funMap_fst] at hmem
      exact hl (le_trans (Finset.le_sup' (fun r ↦ (x r).fst) (Finset.mem_univ l)) hmem)

/-- Downward-cone isolated subalgebra `Aᵢ⁺` packaged as an `IsoSub`. -/
@[expose] def coneIsoSub [∀ i, Nonempty (G i)] (i : ι) : IsoSub L (PlonkaSum G f) :=
  ⟨PlonkaSum.coneSubstructure G f i, ds_to_alg_spl i⟩

@[simp, grind =] theorem coneIsoSub_toSubstructure [∀ i, Nonempty (G i)] (i : ι) :
    (coneIsoSub (G := G) (f := f) i).toSubstructure = PlonkaSum.coneSubstructure G f i := rfl

theorem coneIsoSub_injective [∀ i, Nonempty (G i)] :
    Function.Injective (coneIsoSub (G := G) (f := f)) :=
  fun _ _ h ↦ PlonkaSum.coneSubstructure_injective (congrArg IsoSub.toSubstructure h)

/-- For all `i ∈ ι`, the downward cone `Aᵢ⁺` is isolated with respect to `PlonkaSum G f`. -/
theorem ds_to_spl_1 [∀ i, Nonempty (G i)] (i : ι) :
    IsIsolated L (PlonkaSum.coneSubstructure G f i) :=
  ds_to_alg_spl i

/-- Downward cone inclusion characterizes the index order: `Aᵢ⁺ ⊆ Aⱼ⁺ ↔ i ≤ j`. -/
theorem ds_to_spl_2 [∀ i, Nonempty (G i)] (i j : ι) :
    (PlonkaSum.coneSubstructure G f i : Set (PlonkaSum G f)) ⊆
      (PlonkaSum.coneSubstructure G f j : Set (PlonkaSum G f)) ↔ i ≤ j :=
  PlonkaSum.coneSubstructure_le_iff

/-- When `PlonkaSum G f` has finitely many isolated subalgebras, some downward cone `Aᵢ⁺` equals
the whole algebra. -/
theorem ds_to_spl_3 [Nonempty ι] [∀ i, Nonempty (G i)]
    (hfin : Finite (IsoSub L (PlonkaSum G f))) :
    ∃ i : ι, PlonkaSum.coneSubstructure G f i = ⊤ := by
  let _ := hfin
  have : Finite ι := Finite.of_injective (coneIsoSub (G := G) (f := f)) coneIsoSub_injective
  exact PlonkaSum.exists_coneSubstructure_eq_top_of_finite

/-- A component `Aᵢ` meets a downward cone `Aⱼ⁺` if and only if `i ≤ j`. -/
theorem ds_to_spl_4 [∀ i, Nonempty (G i)] (i j : ι) :
    ((PlonkaSum.component G f i : Set (PlonkaSum G f)) ∩
      (PlonkaSum.coneSubstructure G f j : Set (PlonkaSum G f))).Nonempty ↔ i ≤ j := by
  constructor
  · rintro ⟨x, hxi, hxj⟩
    exact (PlonkaSum.not_disjoint_component_coneSubstructure_iff (G := G) (f := f)).mp
      (Set.not_disjoint_iff.mpr ⟨x, hxi, hxj⟩)
  · intro hij
    obtain ⟨x, hxi, hxj⟩ := Set.not_disjoint_iff.mp
      ((PlonkaSum.not_disjoint_component_coneSubstructure_iff (G := G) (f := f)).mpr hij)
    exact ⟨x, hxi, hxj⟩

/-- Two downward cones coincide if and only if their indices coincide: `Aᵢ⁺ = Aⱼ⁺ ↔ i = j`. -/
theorem ds_to_spl_5 [∀ i, Nonempty (G i)] (i j : ι) :
    (PlonkaSum.coneSubstructure G f i : Set (PlonkaSum G f)) =
      (PlonkaSum.coneSubstructure G f j : Set (PlonkaSum G f)) ↔ i = j := by
  constructor
  · intro h
    exact PlonkaSum.coneSubstructure_eq_iff.mp (SetLike.coe_injective h)
  · intro h; subst h; rfl

/-- Any nonempty finite intersection of downward cones `A_{idx r}⁺` equals a single downward cone
`Aᵢ⁺`. -/
theorem ds_to_spl_6 [∀ i, Nonempty (G i)]
    (hfin : Finite (IsoSub L (PlonkaSum G f)))
    {m : ℕ} (idx : Fin m → ι)
    (hne : (⋂ r : Fin m, (PlonkaSum.coneSubstructure G f (idx r) : Set (PlonkaSum G f))).Nonempty) :
    ∃ i : ι, (PlonkaSum.coneSubstructure G f i : Set (PlonkaSum G f)) =
      ⋂ r : Fin m, (PlonkaSum.coneSubstructure G f (idx r) : Set (PlonkaSum G f)) := by
  let _ := hfin
  have : Finite ι := Finite.of_injective (coneIsoSub (G := G) (f := f)) coneIsoSub_injective
  obtain ⟨i, hi⟩ := PlonkaSum.coneSubstructure_iInf_eq_of_finite idx hne
  refine ⟨i, ?_⟩
  rw [← hi]
  simp only [Substructure.coe_iInf]

end DirectSystemCones

section LatticeOfIsolated

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- For isolated subalgebras `B, C` of `M`, `B` is isolated with respect to `C` if and only if
`B ⊆ C`. -/
theorem isIsolatedWrt_iff_subset (B C : IsoSub L M) :
    IsIsolatedWrt B.toSubstructure C.toSubstructure ↔ (B : Set M) ⊆ (C : Set M) := by
  constructor
  · rintro ⟨hBC, _⟩
    exact hBC
  · intro hBC
    refine ⟨hBC, ?_⟩
    refine isIsolated_of_mem_of_funMap_mem ?_ ?_
    · obtain ⟨b, hb⟩ := B.isIsolated.nonempty
      exact ⟨⟨b, hBC hb⟩, hb⟩
    · intro n fn a hfa i
      change ((funMap fn a : C.toSubstructure) : M) ∈ B.toSubstructure at hfa
      have hsub : ((funMap fn a : C.toSubstructure) : M) = funMap fn (fun r ↦ (a r : M)) := rfl
      rw [hsub] at hfa
      exact B.isIsolated.mem_of_funMap_mem fn (fun r ↦ (a r : M)) hfa i

/-- If `B` is isolated with respect to `M` and `C` is a subalgebra, then `C \ B` is closed under
all operations of `M`. -/
theorem sdiff_closed_of_iso [IsEmpty L.Constants] (B : IsoSub L M) (C : L.Substructure M) :
    ∀ {n : ℕ} (fn : L.Functions n) (a : Fin n → M),
      (∀ i : Fin n, a i ∈ (C : Set M) \ (B : Set M)) →
      funMap fn a ∈ (C : Set M) \ (B : Set M) := by
  intro n fn a ha
  refine ⟨C.fun_mem fn a fun i ↦ (ha i).1, ?_⟩
  cases n with
  | zero => exact isEmptyElim fn
  | succ k => exact B.isIsolated.not_mem_funMap fn a ⟨0, (ha 0).2⟩

/-- Difference `C \ B` packaged as a substructure of `M` for isolated subalgebras `B, C`. -/
def sdiffSubstructure [IsEmpty L.Constants] (B C : IsoSub L M) :
    L.Substructure M where
  carrier := (C : Set M) \ (B : Set M)
  fun_mem {_} fn _ ha := sdiff_closed_of_iso B C.toSubstructure fn _ ha

theorem sdiffSubstructure_nonempty [IsEmpty L.Constants] {B C : IsoSub L M} (hBC : B < C) :
    (sdiffSubstructure B C : Set M).Nonempty := by
  have hnsub : ¬(C : Set M) ⊆ (B : Set M) := not_le_of_gt hBC
  obtain ⟨x, hxC, hxB⟩ := Set.not_subset.mp hnsub
  exact ⟨x, hxC, hxB⟩

@[simp, grind =] theorem mem_sdiffSubstructure [IsEmpty L.Constants] (B C : IsoSub L M)
    (x : M) :
    x ∈ sdiffSubstructure B C ↔ x ∈ C ∧ x ∉ B := Iff.rfl

private lemma not_exists_sub_iUnion_aux (hAr : HasArityGE2 L) :
    ∀ (m : ℕ) (S : Finset (IsoSub L M)), S.card = m → S.Nonempty →
      (∀ i ∈ S, ¬∀ j ∈ S, j ≤ i) →
      ∀ K : L.Substructure M, (K : Set M) ≠ ⋃ i ∈ S, (i : Set M) := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro S hcard hSne hnogt K hK
    obtain ⟨x, hx⟩ := hSne
    rcases S.eq_singleton_or_nontrivial hx with rfl | hnt
    · exact hnogt x (Finset.mem_singleton_self x) fun y hy ↦ by
        rw [Finset.mem_singleton.mp hy]
    · let J := S.erase x
      have hJne : J.Nonempty := by
        obtain ⟨y, hy, z, hz, hyz⟩ := hnt
        by_cases hxy : x = y
        · exact ⟨z, Finset.mem_erase.mpr ⟨fun hzx ↦ hyz (hxy ▸ hzx.symm), hz⟩⟩
        · exact ⟨y, Finset.mem_erase.mpr ⟨Ne.symm hxy, hy⟩⟩
      have hJlt : J.card < m := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hx
      obtain ⟨n, hn2, ⟨fn⟩⟩ := hAr
      by_cases hJmax : ∃ y ∈ J, ∀ z ∈ J, z ≤ y
      · obtain ⟨y, hyJ, hy_max⟩ := hJmax
        have hx_nle_y : ¬(x : Set M) ⊆ (y : Set M) := by
          intro hxy
          refine hnogt y (Finset.mem_erase.mp hyJ).2 fun z hz ↦ ?_
          by_cases hzx : z = x
          · subst hzx; exact hxy
          · exact hy_max z (Finset.mem_erase.mpr ⟨hzx, hz⟩)
        have hy_nle_x : ¬(y : Set M) ⊆ (x : Set M) := by
          intro hyx
          refine hnogt x hx fun z hz ↦ ?_
          by_cases hzx : z = x
          · subst hzx; exact le_rfl
          · exact le_trans (hy_max z (Finset.mem_erase.mpr ⟨hzx, hz⟩)) hyx
        obtain ⟨a, ha_x, ha_ny⟩ := Set.not_subset.mp hx_nle_y
        obtain ⟨b, hb_y, hb_nx⟩ := Set.not_subset.mp hy_nle_x
        let c : Fin n → M := fun r ↦ if r.1 = 0 then a else b
        have hc0_eq : c ⟨0, by omega⟩ = a := rfl
        have hc1_eq : c ⟨1, by omega⟩ = b := rfl
        have hc_mem : ∀ r : Fin n, c r ∈ (K : Set M) := by
          intro r
          rw [hK]
          simp only [Set.mem_iUnion, SetLike.mem_coe]
          dsimp only [c]
          split_ifs
          · exact ⟨x, hx, ha_x⟩
          · exact ⟨y, (Finset.mem_erase.mp hyJ).2, hb_y⟩
        have hres : funMap fn c ∈ (K : Set M) := K.fun_mem fn c hc_mem
        rw [hK] at hres
        simp only [Set.mem_iUnion, SetLike.mem_coe] at hres
        obtain ⟨z, hzS, hfz⟩ := hres
        by_cases hzx : z = x
        · have h1 : c ⟨1, by omega⟩ ∉ z := by
            rw [hc1_eq, hzx]
            exact hb_nx
          exact z.isIsolated.not_mem_funMap fn c ⟨⟨1, by omega⟩, h1⟩ hfz
        · have hzJ : z ∈ J := Finset.mem_erase.mpr ⟨hzx, hzS⟩
          have ha_nz : a ∉ z := fun haz ↦ ha_ny (hy_max z hzJ haz)
          have h0 : c ⟨0, by omega⟩ ∉ z := by
            rw [hc0_eq]
            exact ha_nz
          exact z.isIsolated.not_mem_funMap fn c ⟨⟨0, by omega⟩, h0⟩ hfz
      · push Not at hJmax
        have hJnogt : ∀ y ∈ J, ¬∀ z ∈ J, z ≤ y := fun y hy h ↦ by
          obtain ⟨z, hz, hnz⟩ := hJmax y hy
          exact hnz (h z hz)
        by_cases hJ_closed : ∀ {k : ℕ} (g : L.Functions k) (a : Fin k → M),
            (∀ r, a r ∈ ⋃ i ∈ J, (i : Set M)) → funMap g a ∈ ⋃ i ∈ J, (i : Set M)
        · let KJ : L.Substructure M :=
            { carrier := ⋃ i ∈ J, (i : Set M)
              fun_mem := fun {_} g _ ha ↦ hJ_closed g _ ha }
          exact ih J.card hJlt J rfl hJne hJnogt KJ rfl
        · push Not at hJ_closed
          obtain ⟨k, g, ag, hag_mem, hag_nmem⟩ := hJ_closed
          have hag_K : ∀ r, ag r ∈ (K : Set M) := by
            intro r
            rw [hK]
            have hr := hag_mem r
            simp only [Set.mem_iUnion, SetLike.mem_coe] at hr ⊢
            obtain ⟨z, hzJ, hrz⟩ := hr
            exact ⟨z, (Finset.mem_erase.mp hzJ).2, hrz⟩
          have hfa_K : funMap g ag ∈ (K : Set M) := K.fun_mem g ag hag_K
          rw [hK] at hfa_K
          simp only [Set.mem_iUnion, SetLike.mem_coe] at hfa_K
          obtain ⟨z, hzS, hz_mem⟩ := hfa_K
          have hzx : z = x := by
            by_contra hne
            exact hag_nmem (Set.mem_iUnion₂.mpr ⟨z, Finset.mem_erase.mpr ⟨hne, hzS⟩, hz_mem⟩)
          have hx_not_le : ∃ y ∈ J, ¬(y : Set M) ⊆ (x : Set M) := by
            by_contra hle
            push Not at hle
            exact hnogt x hx fun w hw ↦ if hwx : w = x then le_of_eq hwx
              else hle w (Finset.mem_erase.mpr ⟨hwx, hw⟩)
          obtain ⟨y, hyJ, hy_nx⟩ := hx_not_le
          obtain ⟨b, hb_y, hb_nx⟩ := Set.not_subset.mp hy_nx
          let a := funMap g ag
          let c : Fin n → M := fun r ↦ if r.1 = 0 then a else b
          have hc0_eq : c ⟨0, by omega⟩ = a := rfl
          have hc1_eq : c ⟨1, by omega⟩ = b := rfl
          have hc_K : ∀ r, c r ∈ (K : Set M) := by
            intro r
            rw [hK]
            dsimp only [c]
            split_ifs
            · exact Set.mem_iUnion₂.mpr ⟨z, hzS, hz_mem⟩
            · exact Set.mem_iUnion₂.mpr ⟨y, (Finset.mem_erase.mp hyJ).2, hb_y⟩
          have hfc_K : funMap fn c ∈ (K : Set M) := K.fun_mem fn c hc_K
          rw [hK] at hfc_K
          simp only [Set.mem_iUnion, SetLike.mem_coe] at hfc_K
          obtain ⟨w, hwS, hwc⟩ := hfc_K
          by_cases hwx : w = x
          · have h1 : c ⟨1, by omega⟩ ∉ w := by
              rw [hc1_eq, hwx]
              exact hb_nx
            exact w.isIsolated.not_mem_funMap fn c ⟨⟨1, by omega⟩, h1⟩ hwc
          · have hwJ : w ∈ J := Finset.mem_erase.mpr ⟨hwx, hwS⟩
            have ha_nw : a ∉ w := fun haw ↦
              hag_nmem (Set.mem_iUnion₂.mpr ⟨w, hwJ, haw⟩)
            have h0 : c ⟨0, by omega⟩ ∉ w := by
              rw [hc0_eq]
              exact ha_nw
            exact w.isIsolated.not_mem_funMap fn c ⟨⟨0, by omega⟩, h0⟩ hwc

/-- If a finite nonempty family of isolated subalgebras has no greatest element under inclusion,
its union cannot be the universe of any subalgebra of `M`. -/
theorem not_exists_substructure_iUnion (hAr : HasArityGE2 L)
    [Finite (IsoSub L M)] {ι : Type*} [Nonempty ι] (A : ι → IsoSub L M)
    (hno : ∀ i : ι, ¬(⋃ j ∈ ({j : ι | A j ≠ A i} : Set ι), (A j : Set M)) ⊆ (A i : Set M)) :
    ¬∃ K : L.Substructure M, (K : Set M) = ⋃ i : ι, (A i : Set M) := by
  classical
  let _ := Fintype.ofFinite (IsoSub L M)
  let S : Finset (IsoSub L M) := Finset.univ.filter fun B ↦ ∃ i : ι, A i = B
  have hSne : S.Nonempty := by
    let i₀ := Classical.arbitrary ι
    exact ⟨A i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i₀, rfl⟩⟩
  have hnogt : ∀ B ∈ S, ¬∀ C ∈ S, C ≤ B := by
    intro B hBS hle
    obtain ⟨i, rfl⟩ := (Finset.mem_filter.mp hBS).2
    refine hno i fun x hx ↦ ?_
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, SetLike.mem_coe, exists_prop] at hx
    obtain ⟨j, hne, hxj⟩ := hx
    exact hle (A j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, rfl⟩) hxj
  have hEq : (⋃ i : ι, (A i : Set M)) = ⋃ B ∈ S, (B : Set M) := by
    ext x
    simp only [Set.mem_iUnion, SetLike.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨A i, ⟨i, rfl⟩, hi⟩
    · rintro ⟨B, ⟨i, rfl⟩, hi⟩
      exact ⟨i, hi⟩
  rintro ⟨K, hK⟩
  rw [hEq] at hK
  exact not_exists_sub_iUnion_aux hAr S.card S rfl hSne hnogt K hK

/-- A nonempty intersection of isolated subalgebras is an isolated subalgebra. -/
theorem iInf_isIsolated {ι : Type*} (A : ι → IsoSub L M)
    (hne : (⋂ i : ι, (A i : Set M)).Nonempty) :
    IsIsolated L (⨅ i : ι, (A i).toSubstructure) where
  nonempty := by
    rw [Substructure.coe_iInf]
    exact hne
  not_mem_funMap := fun {n} fn a ⟨l, hl⟩ hmem ↦ by
    rw [Substructure.mem_iInf] at hl hmem
    push Not at hl
    obtain ⟨i, hi⟩ := hl
    exact (A i).isIsolated.not_mem_funMap fn a ⟨l, hi⟩ (hmem i)

/-- Intersection `⨅ i, A i` packaged as an `IsoSub` when nonempty. -/
def iInfIsoSub {ι : Type*} (A : ι → IsoSub L M)
    (hne : (⋂ i : ι, (A i : Set M)).Nonempty) : IsoSub L M :=
  ⟨⨅ i : ι, (A i).toSubstructure, iInf_isIsolated A hne⟩

@[simp, grind =] theorem coe_iInfIsoSub {ι : Type*} (A : ι → IsoSub L M)
    (hne : (⋂ i : ι, (A i : Set M)).Nonempty) :
    (iInfIsoSub A hne : Set M) = ⋂ i : ι, (A i : Set M) := by
  change ((⨅ i : ι, (A i).toSubstructure : L.Substructure M) : Set M) = _
  exact Substructure.coe_iInf

/-- For any family `{A_j}_{j∈ι}` of isolated subalgebras and any `i ∈ ι`, the complement
`A_i \ ⋃_{A_j ⊊ A_i} A_j` is nonempty and closed under the operations of `M`. -/
theorem complement_nonempty_and_closed [IsEmpty L.Constants] (hAr : HasArityGE2 L)
    [Finite (IsoSub L M)] {ι : Type*} (A : ι → IsoSub L M) (i : ι) :
    ((A i : Set M) \ ⋃ j ∈ {j : ι | A j < A i}, (A j : Set M)).Nonempty ∧
      ∀ {n : ℕ} (fn : L.Functions n) (a : Fin n → M),
        (∀ r : Fin n, a r ∈ (A i : Set M) \ ⋃ j ∈ {j : ι | A j < A i}, (A j : Set M)) →
        funMap fn a ∈ (A i : Set M) \ ⋃ j ∈ {j : ι | A j < A i}, (A j : Set M) := by
  classical
  have hclosed : ∀ {n : ℕ} (fn : L.Functions n) (a : Fin n → M),
      (∀ r : Fin n, a r ∈ (A i : Set M) \ ⋃ j ∈ {j : ι | A j < A i}, (A j : Set M)) →
      funMap fn a ∈ (A i : Set M) \ ⋃ j ∈ {j : ι | A j < A i}, (A j : Set M) := by
    intro n fn a ha
    refine ⟨(A i).toSubstructure.fun_mem fn a fun r ↦ (ha r).1, ?_⟩
    cases n with
    | zero => exact isEmptyElim fn
    | succ k =>
      intro hmem
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, SetLike.mem_coe, exists_prop] at hmem
      obtain ⟨j, hj, hmemj⟩ := hmem
      have h0 : a 0 ∉ A j := fun h ↦ (ha 0).2 (Set.mem_iUnion₂.mpr ⟨j, hj, h⟩)
      exact (A j).isIsolated.not_mem_funMap fn a ⟨0, h0⟩ hmemj
  refine ⟨?_, hclosed⟩
  by_cases hlt : ∃ j : ι, A j < A i
  · let _ := Fintype.ofFinite (IsoSub L M)
    let Pfin : Finset (IsoSub L M) := Finset.univ.filter fun B ↦ ∃ j : ι, A j < A i ∧ A j = B
    have hPne : Pfin.Nonempty := by
      obtain ⟨j, hj⟩ := hlt
      exact ⟨A j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj, rfl⟩⟩
    have hEqU : (⋃ j ∈ {j : ι | A j < A i}, (A j : Set M)) = ⋃ B ∈ Pfin, (B : Set M) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, SetLike.mem_coe, exists_prop, Pfin,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, hx⟩
        exact ⟨A j, ⟨j, hj, rfl⟩, hx⟩
      · rintro ⟨B, ⟨j, hj, rfl⟩, hx⟩
        exact ⟨j, hj, hx⟩
    by_cases hgt : ∃ B ∈ Pfin, ∀ C ∈ Pfin, C ≤ B
    · obtain ⟨B, hBP, hBmax⟩ := hgt
      obtain ⟨j, hj, rfl⟩ := (Finset.mem_filter.mp hBP).2
      have hUsub : (⋃ B' ∈ Pfin, (B' : Set M)) ⊆ (A j : Set M) := by
        intro x hx
        simp only [Set.mem_iUnion, SetLike.mem_coe] at hx
        obtain ⟨C, hCP, hxC⟩ := hx
        exact hBmax C hCP hxC
      have hj_nsub : ¬(A i : Set M) ⊆ (A j : Set M) := not_le_of_gt hj
      obtain ⟨x, hxi, hxj⟩ := Set.not_subset.mp hj_nsub
      refine ⟨x, hxi, fun hmem ↦ hxj (hUsub (hEqU ▸ hmem))⟩
    · push Not at hgt
      have hgt' : ∀ B ∈ Pfin, ¬∀ C ∈ Pfin, C ≤ B := fun B hB hC ↦ by
        obtain ⟨C, hCP, hnot⟩ := hgt B hB
        exact hnot (hC C hCP)
      have hne_sub : (⋃ B ∈ Pfin, (B : Set M)) ≠ (A i : Set M) := by
        intro hEq
        exact not_exists_sub_iUnion_aux hAr Pfin.card Pfin rfl hPne hgt' (A i).toSubstructure
          hEq.symm
      have hSub : (⋃ j ∈ {j : ι | A j < A i}, (A j : Set M)) ⊆ (A i : Set M) := by
        intro x hx
        simp only [Set.mem_iUnion, Set.mem_ofPred_eq, SetLike.mem_coe, exists_prop] at hx
        obtain ⟨j, hj, hxj⟩ := hx
        exact le_of_lt hj hxj
      rw [← hEqU] at hne_sub
      obtain ⟨x, hxi, hxu⟩ := Set.not_subset.mp fun h ↦ hne_sub (Set.Subset.antisymm hSub h)
      exact ⟨x, hxi, hxu⟩
  · push Not at hlt
    have hU : (⋃ j ∈ {j : ι | A j < A i}, (A j : Set M)) = ∅ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
      intro j hj
      exact (hlt j hj).elim
    rw [hU, Set.sdiff_empty]
    exact (A i).isIsolated.nonempty

/-- The set of all isolated subalgebras of an algebra forms a join-semilattice under inclusion. -/
noncomputable instance instSemilatticeSupIsoSub :
    SemilatticeSup (IsoSub L M) := by
  let supFn (B C : IsoSub L M) : IsoSub L M :=
    let S := {K : IsoSub L M // B ≤ K ∧ C ≤ K}
    iInfIsoSub (fun k : S ↦ k.1) (by
      obtain ⟨b, hb⟩ := B.isIsolated.nonempty
      refine ⟨b, Set.mem_iInter.mpr fun k ↦ k.2.1 hb⟩)
  refine
    { sup := supFn
      le_sup_left := fun B C x hx ↦ by
        change x ∈ (supFn B C : Set M)
        rw [coe_iInfIsoSub, Set.mem_iInter]
        intro k
        exact k.2.1 hx
      le_sup_right := fun B C x hx ↦ by
        change x ∈ (supFn B C : Set M)
        rw [coe_iInfIsoSub, Set.mem_iInter]
        intro k
        exact k.2.2 hx
      sup_le := fun B C K hBK hCK x hx ↦ by
        change x ∈ (supFn B C : Set M) at hx
        rw [coe_iInfIsoSub, Set.mem_iInter] at hx
        exact hx ⟨K, hBK, hCK⟩ }

end LatticeOfIsolated

section Frames

/-- A frame of algebras isolated with respect to `M` is a family of isolated subalgebras forming a
non-trivial join-semilattice under inclusion (F1), containing `M` itself (F2), and closed under
finite nonempty intersections that are isolated (F3). -/
structure IsolatedFrame (L : Language.{u, v}) (M : Type w) [L.Structure M] [Nonempty M] where
  /-- Set of isolated subalgebras forming the frame. -/
  carrier : Set (IsoSub L M)
  /-- F1 (non-triviality): the frame contains at least two distinct isolated algebras. -/
  nontrivial : carrier.Nontrivial
  /-- F1 (join-semilattice): every pair of members has a least upper bound within `carrier`. -/
  exists_sup : ∀ a ∈ carrier, ∀ b ∈ carrier,
    ∃ c ∈ carrier, a ≤ c ∧ b ≤ c ∧ ∀ d ∈ carrier, a ≤ d → b ≤ d → c ≤ d
  /-- F2: the top isolated algebra `⊤` (`M`) lies in the frame. -/
  top_mem : (⊤ : IsoSub L M) ∈ carrier
  /-- F3: every isolated subalgebra equal to a finite nonempty intersection of members belongs to
  the frame. -/
  iInf_mem : ∀ {m : ℕ} (f : Fin (m + 1) → carrier) (B : IsoSub L M),
    (B : Set M) = ⋂ r : Fin (m + 1), ((f r).1 : Set M) → B ∈ carrier

namespace IsolatedFrame

variable {L : Language.{u, v}} {M : Type w} [L.Structure M] [Nonempty M]

/-- Construct an `IsolatedFrame` when `IsoSub L M` is finite from F1 non-triviality, F2, and F3
(deriving `exists_sup` automatically via `⊤ ∈ carrier` and F3). -/
noncomputable def mkOfFinite [Finite (IsoSub L M)]
    (carrier : Set (IsoSub L M))
    (nontrivial : carrier.Nontrivial)
    (top_mem : (⊤ : IsoSub L M) ∈ carrier)
    (iInf_mem : ∀ {m : ℕ} (f : Fin (m + 1) → carrier) (B : IsoSub L M),
      (B : Set M) = ⋂ r : Fin (m + 1), ((f r).1 : Set M) → B ∈ carrier) :
    IsolatedFrame L M where
  carrier := carrier
  nontrivial := nontrivial
  top_mem := top_mem
  iInf_mem := iInf_mem
  exists_sup a ha b hb := by
    classical
    let _ := Fintype.ofFinite (IsoSub L M)
    let U : Finset (IsoSub L M) :=
      Finset.univ.filter fun d ↦ d ∈ carrier ∧ a ≤ d ∧ b ≤ d
    have hUne : U.Nonempty :=
      ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ _, top_mem, le_top, le_top⟩⟩
    obtain ⟨e⟩ := hUne.coe_sort
    have he_card : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨e⟩
    let k := Fintype.card U - 1
    have hk : k + 1 = Fintype.card U := Nat.sub_add_cancel he_card
    let equivFin : U ≃ Fin (k + 1) := (Fintype.equivFin U).trans (finCongr hk.symm)
    let g : Fin (k + 1) → carrier := fun r ↦
      let u := equivFin.symm r
      ⟨u.1, (Finset.mem_filter.mp u.2).2.1⟩
    let B : IsoSub L M := iInfIsoSub (fun r ↦ (g r).1) (by
      obtain ⟨x, hx⟩ := a.isIsolated.nonempty
      refine ⟨x, Set.mem_iInter.mpr fun r ↦ ?_⟩
      exact (Finset.mem_filter.mp (equivFin.symm r).2).2.2.1 hx)
    refine ⟨B, iInf_mem g B (coe_iInfIsoSub _ _), ?_, ?_, ?_⟩
    · intro x hx
      rw [← SetLike.mem_coe, coe_iInfIsoSub, Set.mem_iInter]
      intro r
      exact (Finset.mem_filter.mp (equivFin.symm r).2).2.2.1 hx
    · intro x hx
      rw [← SetLike.mem_coe, coe_iInfIsoSub, Set.mem_iInter]
      intro r
      exact (Finset.mem_filter.mp (equivFin.symm r).2).2.2.2 hx
    · intro d hd had hbd x hx
      rw [← SetLike.mem_coe] at hx
      change x ∈ (B : Set M) at hx
      rw [coe_iInfIsoSub, Set.mem_iInter] at hx
      let ud : U := ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, had, hbd⟩⟩
      simpa [g] using hx (equivFin ud)

/-- Underlying index type `↥F.carrier` of a frame `F`. -/
abbrev Elem (F : IsolatedFrame L M) : Type w := F.carrier

instance (F : IsolatedFrame L M) : Nontrivial F.Elem :=
  Set.nontrivial_coe_sort.mpr F.nontrivial

instance (F : IsolatedFrame L M) [Finite (IsoSub L M)] : Finite F.Elem :=
  Subtype.finite

noncomputable instance (F : IsolatedFrame L M) : SemilatticeSup F.Elem where
  sup a b := ⟨(F.exists_sup a.1 a.2 b.1 b.2).choose, (F.exists_sup a.1 a.2 b.1 b.2).choose_spec.1⟩
  le_sup_left a b := (F.exists_sup a.1 a.2 b.1 b.2).choose_spec.2.1
  le_sup_right a b := (F.exists_sup a.1 a.2 b.1 b.2).choose_spec.2.2.1
  sup_le a b c hac hbc := (F.exists_sup a.1 a.2 b.1 b.2).choose_spec.2.2.2 c.1 c.2 hac hbc

/-- Top element of a frame `F`. -/
@[expose] def top (F : IsolatedFrame L M) : F.Elem := ⟨⊤, F.top_mem⟩

instance (F : IsolatedFrame L M) : Top F.Elem where
  top := F.top

instance (F : IsolatedFrame L M) : OrderTop F.Elem where
  le_top _ _ _ := trivial

theorem top_val (F : IsolatedFrame L M) :
    ((⊤ : F.Elem).1 : IsoSub L M) = ⊤ := rfl

@[simp] theorem mem_top_elem (F : IsolatedFrame L M) (x : M) :
    x ∈ (⊤ : F.Elem).1 := trivial

theorem le_iff_coe_le (F : IsolatedFrame L M) (a b : F.Elem) :
    a ≤ b ↔ (a.1 : Set M) ⊆ (b.1 : Set M) := Iff.rfl

/-- Helper: any finite nonempty subfamily of `F.carrier` whose intersection is nonempty has its
intersection inside `F.carrier`. -/
theorem iInf_mem_of_finite (F : IsolatedFrame L M) [Finite (IsoSub L M)]
    {κ : Type*} [Nonempty κ] (f : κ → F.Elem)
    (hne : (⋂ r : κ, ((f r).1 : Set M)).Nonempty) :
    iInfIsoSub (fun r ↦ (f r).1) hne ∈ F.carrier := by
  classical
  let _ := Fintype.ofFinite F.Elem
  let S : Finset F.Elem := Finset.univ.filter fun e ↦ ∃ r : κ, f r = e
  have hSne : S.Nonempty :=
    let r₀ := Classical.arbitrary κ
    ⟨f r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r₀, rfl⟩⟩
  obtain ⟨e₀⟩ := hSne.coe_sort
  have hkpos : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨e₀⟩
  let k := Fintype.card S - 1
  have hk : k + 1 = Fintype.card S := Nat.sub_add_cancel hkpos
  let equivFin : S ≃ Fin (k + 1) := (Fintype.equivFin S).trans (finCongr hk.symm)
  let g : Fin (k + 1) → F.carrier := fun j ↦ (equivFin.symm j).1
  refine F.iInf_mem g (iInfIsoSub (fun r ↦ (f r).1) hne) ?_
  rw [coe_iInfIsoSub]
  ext x
  simp only [Set.mem_iInter, coe_isoSub_eq, g]
  constructor
  · intro hx j
    obtain ⟨r, hr⟩ := (Finset.mem_filter.mp (equivFin.symm j).2).2
    rw [← hr]
    exact hx r
  · intro hx r
    let s : S := ⟨f r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, rfl⟩⟩
    simpa [s] using hx (equivFin s)

/-- The union of the isolated algebras of a frame covers `M`. -/
theorem iUnion_eq_univ (F : IsolatedFrame L M) :
    (⋃ i : F.Elem, (i.1 : Set M)) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨⊤, show x ∈ (⊤ : F.Elem).1 from trivial⟩

/-- Distinct minimal elements of a frame have disjoint universes. -/
theorem disjoint_of_isMin (F : IsolatedFrame L M) {i j : F.Elem}
    (hi : IsMin i) (hj : IsMin j) (hij : i ≠ j) :
    Disjoint (i.1 : Set M) (j.1 : Set M) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  let f : Fin 2 → F.Elem := ![i, j]
  have hne : (⋂ r : Fin 2, ((f r).1 : Set M)).Nonempty := by
    refine ⟨x, Set.mem_iInter.mpr fun r ↦ ?_⟩
    match r with
    | 0 => exact hxi
    | 1 => exact hxj
  let B : IsoSub L M := iInfIsoSub (fun r ↦ (f r).1) hne
  have hBmem : B ∈ F.carrier := F.iInf_mem f B (coe_iInfIsoSub _ _)
  let k : F.Elem := ⟨B, hBmem⟩
  have hki : k ≤ i := fun y hy ↦ by
    have hy' : y ∈ (B : Set M) := hy
    rw [coe_iInfIsoSub, Set.mem_iInter] at hy'
    exact hy' 0
  have hkj : k ≤ j := fun y hy ↦ by
    have hy' : y ∈ (B : Set M) := hy
    rw [coe_iInfIsoSub, Set.mem_iInter] at hy'
    exact hy' 1
  have hik : i = k := le_antisymm (hi hki) hki
  have hjk : j = k := le_antisymm (hj hkj) hkj
  exact hij (hik.trans hjk.symm)

/-- When the frame is finite, for every `a : M` the set `{i ∈ F | a ∈ Aᵢ}` is nonempty and has a
least element. -/
theorem exists_least_mem (F : IsolatedFrame L M) [Finite (IsoSub L M)] (a : M) :
    ∃ i : F.Elem, a ∈ (i.1 : Set M) ∧ ∀ j : F.Elem, a ∈ (j.1 : Set M) → i ≤ j := by
  let _ := Fintype.ofFinite F.Elem
  let S : Type w := {j : F.Elem // a ∈ (j.1 : Set M)}
  have : Nonempty S := ⟨⟨⊤, show a ∈ (⊤ : F.Elem).1 from trivial⟩⟩
  have hne : (⋂ r : S, ((r.1).1 : Set M)).Nonempty :=
    ⟨a, Set.mem_iInter.mpr fun r ↦ r.2⟩
  let B := iInfIsoSub (fun r : S ↦ r.1.1) hne
  have hBmem : B ∈ F.carrier := F.iInf_mem_of_finite (fun r : S ↦ r.1) hne
  refine ⟨⟨B, hBmem⟩, ?_, ?_⟩
  · change a ∈ (B : Set M)
    rw [coe_iInfIsoSub, Set.mem_iInter]
    intro r
    exact r.2
  · intro j haj x hx
    change x ∈ (B : Set M) at hx
    rw [coe_iInfIsoSub, Set.mem_iInter] at hx
    exact hx ⟨j, haj⟩

/-- Least index `i ∈ F` containing `a : M`. -/
noncomputable def leastIdx (F : IsolatedFrame L M) [Finite (IsoSub L M)] (a : M) : F.Elem :=
  (F.exists_least_mem a).choose

theorem mem_leastIdx (F : IsolatedFrame L M) [Finite (IsoSub L M)] (a : M) :
    a ∈ ((F.leastIdx a).1 : Set M) :=
  (F.exists_least_mem a).choose_spec.1

theorem leastIdx_le_of_mem (F : IsolatedFrame L M) [Finite (IsoSub L M)] {a : M}
    {j : F.Elem} (hj : a ∈ (j.1 : Set M)) :
    F.leastIdx a ≤ j :=
  (F.exists_least_mem a).choose_spec.2 j hj

@[simp] theorem leastIdx_mem_iff (F : IsolatedFrame L M) [Finite (IsoSub L M)]
    (a : M) (j : F.Elem) :
    F.leastIdx a ≤ j ↔ a ∈ (j.1 : Set M) :=
  ⟨fun h ↦ h (F.mem_leastIdx a), fun h ↦ F.leastIdx_le_of_mem h⟩

/-- The `L`-structure on `M` defined via a frame `F` by evaluating each operation inside the join
`A_{i₁ ∨ ... ∨ i_k}` (where `i_l` is minimal with `a_l ∈ A_{i_l}`) coincides with the given
`L`-structure on `M`. -/
theorem inducedStructure_eq [IsEmpty L.Constants]
    (F : IsolatedFrame L M) [Finite (IsoSub L M)]
    {n : ℕ} (fn : L.Functions n) (a : Fin n → M) :
    match n with
    | 0 => funMap fn a = funMap fn a
    | k + 1 =>
      let idx : Fin (k + 1) → F.Elem := fun r ↦ F.leastIdx (a r)
      let j : F.Elem := Finset.sup' Finset.univ Finset.univ_nonempty idx
      ((funMap fn (fun r ↦ (⟨a r, (Finset.le_sup' idx (Finset.mem_univ r))
          (F.mem_leastIdx (a r))⟩ : j.1.toSubstructure)) : j.1.toSubstructure) : M) =
        funMap fn a := by
  cases n with
  | zero => exact isEmptyElim fn
  | succ k => rfl

/-- Complement algebra `Aᵢ⁻ = Aᵢ \ ⋃_{j < i} Aⱼ` as a substructure of `M`. -/
def compSub [IsEmpty L.Constants] (hAr : HasArityGE2 L) [Finite (IsoSub L M)]
    (F : IsolatedFrame L M) (i : F.Elem) : L.Substructure M where
  carrier := (i.1 : Set M) \ ⋃ j ∈ {j : F.Elem | j < i}, (j.1 : Set M)
  fun_mem {_} fn a ha :=
    (complement_nonempty_and_closed hAr (fun j : F.Elem ↦ j.1) i).2 fn a ha

@[simp, grind =] theorem mem_compSub_iff [IsEmpty L.Constants] (hAr : HasArityGE2 L)
    [Finite (IsoSub L M)] (F : IsolatedFrame L M) (i : F.Elem) (x : M) :
    x ∈ F.compSub hAr i ↔ x ∈ i.1 ∧ ∀ j : F.Elem, j < i → x ∉ j.1 := by
  change (x ∈ (i.1 : Set M) ∧ x ∉ ⋃ j ∈ {j : F.Elem | j < i}, (j.1 : Set M)) ↔ _
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, SetLike.mem_coe, exists_prop, not_exists, not_and]

theorem compSub_nonempty [IsEmpty L.Constants] (hAr : HasArityGE2 L) [Finite (IsoSub L M)]
    (F : IsolatedFrame L M) (i : F.Elem) :
    (F.compSub hAr i : Set M).Nonempty :=
  (complement_nonempty_and_closed hAr (fun j : F.Elem ↦ j.1) i).1

theorem compSub_le [IsEmpty L.Constants] (hAr : HasArityGE2 L) [Finite (IsoSub L M)]
    (F : IsolatedFrame L M) (i : F.Elem) :
    F.compSub hAr i ≤ i.1.toSubstructure :=
  fun _ hx ↦ ((F.mem_compSub_iff hAr i _).mp hx).1

theorem mem_compSub_iff_leastIdx [IsEmpty L.Constants] (hAr : HasArityGE2 L)
    [Finite (IsoSub L M)] (F : IsolatedFrame L M) (i : F.Elem) (x : M) :
    x ∈ F.compSub hAr i ↔ F.leastIdx x = i := by
  rw [F.mem_compSub_iff]
  constructor
  · rintro ⟨hxi, hmin⟩
    have hle : F.leastIdx x ≤ i := F.leastIdx_le_of_mem hxi
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact heq
    · exact (hmin (F.leastIdx x) hlt (F.mem_leastIdx x)).elim
  · rintro rfl
    refine ⟨F.mem_leastIdx x, fun j hji hxj ↦ ?_⟩
    exact absurd (F.leastIdx_le_of_mem hxj) (not_le_of_gt hji)

/-- Distinct complement algebras of a frame are pairwise disjoint. -/
theorem compSub_pairwise_disjoint [IsEmpty L.Constants] (hAr : HasArityGE2 L)
    [Finite (IsoSub L M)] (F : IsolatedFrame L M) :
    Pairwise fun i j : F.Elem ↦
      Disjoint (F.compSub hAr i : Set M) (F.compSub hAr j : Set M) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro x hxi hxj
  rw [SetLike.mem_coe, F.mem_compSub_iff_leastIdx] at hxi hxj
  exact hij (hxi.symm.trans hxj)

/-- Complement algebras of a frame cover `M`. -/
theorem iUnion_compSub_eq_univ [IsEmpty L.Constants] (hAr : HasArityGE2 L)
    [Finite (IsoSub L M)] (F : IsolatedFrame L M) :
    (⋃ i : F.Elem, (F.compSub hAr i : Set M)) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, SetLike.mem_coe, F.mem_compSub_iff_leastIdx, Set.mem_univ, iff_true]
  exact ⟨F.leastIdx x, rfl⟩

end IsolatedFrame

end Frames

section DirectSystemFrame

variable {L : Language.{u, v}} [L.IsAlgebraic] [IsEmpty L.Constants]
  {ι : Type u₁} [SemilatticeSup ι]
  {G : ι → Type w} [∀ i, L.Structure (G i)]
  {f : ∀ i j, i ≤ j → G i →[L] G j}

/-- Mapping `i ↦ Aᵢ⁺` embeds `ι` injectively into the isolated subalgebras of `PlonkaSum G f`. -/
theorem ds_to_saf_1 [∀ i, Nonempty (G i)] :
    Function.Injective (coneIsoSub (L := L) (G := G) (f := f)) :=
  coneIsoSub_injective

/-- The order isomorphism `ι ≃o Set.range coneIsoSub` induced by `i ↦ Aᵢ⁺` under inclusion. -/
noncomputable def ds_to_saf_2 [∀ i, Nonempty (G i)] :
    ι ≃o Set.range (coneIsoSub (L := L) (G := G) (f := f)) where
  toEquiv := Equiv.ofInjective (coneIsoSub (L := L) (G := G) (f := f)) coneIsoSub_injective
  map_rel_iff' {i j} := ds_to_spl_2 i j

/-- When `[Nontrivial ι]` and `PlonkaSum G f` has finitely many isolated subalgebras,
`{Aᵢ⁺ | i ∈ ι}` forms a frame of algebras isolated with respect to `PlonkaSum G f`
(repaired statement adding `[Nontrivial ι]`; see `README.md#formalization-notes`). -/
noncomputable def ds_to_saf_3_repaired [Nontrivial ι] [∀ i, Nonempty (G i)]
    (hfin : Finite (IsoSub L (PlonkaSum G f))) :
    IsolatedFrame L (PlonkaSum G f) where
  carrier := Set.range (coneIsoSub (L := L) (G := G) (f := f))
  nontrivial := by
    obtain ⟨i, j, hij⟩ := exists_pair_ne ι
    exact ⟨coneIsoSub i, ⟨i, rfl⟩, coneIsoSub j, ⟨j, rfl⟩, fun h ↦ hij (coneIsoSub_injective h)⟩
  exists_sup := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    refine ⟨coneIsoSub (i ⊔ j), ⟨i ⊔ j, rfl⟩, ?_, ?_, ?_⟩
    · exact (ds_to_spl_2 i (i ⊔ j)).mpr le_sup_left
    · exact (ds_to_spl_2 j (i ⊔ j)).mpr le_sup_right
    · rintro _ ⟨k, rfl⟩ hik hjk
      exact (ds_to_spl_2 (i ⊔ j) k).mpr
        (sup_le ((ds_to_spl_2 i k).mp hik) ((ds_to_spl_2 j k).mp hjk))
  top_mem := by
    obtain ⟨i, hi⟩ := ds_to_spl_3 (G := G) (f := f) hfin
    refine ⟨i, IsoSub.ext ?_⟩
    exact hi
  iInf_mem {m} g B hB := by
    let _ := hfin
    let idx : Fin (m + 1) → ι := fun r ↦ (g r).2.choose
    have hidx : ∀ r, (g r).1 = coneIsoSub (G := G) (f := f) (idx r) := fun r ↦
      (g r).2.choose_spec.symm
    have hne : (⋂ r : Fin (m + 1),
        (PlonkaSum.coneSubstructure G f (idx r) : Set (PlonkaSum G f))).Nonempty := by
      obtain ⟨x, hx⟩ := B.isIsolated.nonempty
      refine ⟨x, ?_⟩
      change x ∈ (B : Set (PlonkaSum G f)) at hx
      rw [hB] at hx
      rw [Set.mem_iInter] at hx ⊢
      intro r
      have hr := hx r
      rwa [hidx r] at hr
    have : Finite ι := Finite.of_injective (coneIsoSub (G := G) (f := f)) coneIsoSub_injective
    obtain ⟨i, hi⟩ := PlonkaSum.coneSubstructure_iInf_eq_of_finite idx hne
    refine ⟨i, IsoSub.ext (SetLike.coe_injective ?_)⟩
    change (PlonkaSum.coneSubstructure G f i : Set (PlonkaSum G f)) = (B : Set (PlonkaSum G f))
    rw [hB, ← hi, Substructure.coe_iInf]
    congr 1
    funext r
    rw [hidx r]
    rfl

theorem ds_to_saf_3_repaired_carrier [Nontrivial ι] [∀ i, Nonempty (G i)]
    (hfin : Finite (IsoSub L (PlonkaSum G f))) :
    (ds_to_saf_3_repaired (L := L) (G := G) (f := f) hfin).carrier =
      Set.range (coneIsoSub (G := G) (f := f)) := by
  unfold ds_to_saf_3_repaired
  rfl

/-- Order isomorphism between `ι` and `(ds_to_saf_3_repaired ...).Elem`. -/
noncomputable def ds_to_saf_3_repaired_orderIso [Nontrivial ι] [∀ i, Nonempty (G i)]
    (hfin : Finite (IsoSub L (PlonkaSum G f))) :
    ι ≃o (ds_to_saf_3_repaired (L := L) (G := G) (f := f) hfin).Elem where
  toFun i := ⟨coneIsoSub (G := G) (f := f) i,
    (Set.ext_iff.mp (ds_to_saf_3_repaired_carrier (L := L) (G := G) (f := f) hfin) _).mpr ⟨i, rfl⟩⟩
  invFun k :=
    ((Set.ext_iff.mp (ds_to_saf_3_repaired_carrier (L := L) (G := G) (f := f) hfin) k.1).mp
      k.2).choose
  left_inv i := coneIsoSub_injective
    (((Set.ext_iff.mp (ds_to_saf_3_repaired_carrier (L := L) (G := G) (f := f) hfin)
      (coneIsoSub (G := G) (f := f) i)).mp
      ((Set.ext_iff.mp (ds_to_saf_3_repaired_carrier (L := L) (G := G) (f := f) hfin) _).mpr
        ⟨i, rfl⟩)).choose_spec)
  right_inv k := Subtype.ext
    (((Set.ext_iff.mp (ds_to_saf_3_repaired_carrier (L := L) (G := G) (f := f) hfin) k.1).mp
      k.2).choose_spec)
  map_rel_iff' {i j} := ds_to_spl_2 (G := G) (f := f) i j

theorem ds_to_saf_3_repaired_orderIso_apply [Nontrivial ι] [∀ i, Nonempty (G i)]
    (hfin : Finite (IsoSub L (PlonkaSum G f))) (i : ι) :
    ((ds_to_saf_3_repaired_orderIso (L := L) (G := G) (f := f) hfin i).1 :
      IsoSub L (PlonkaSum G f)) = coneIsoSub (G := G) (f := f) i := by
  unfold ds_to_saf_3_repaired_orderIso
  rfl

end DirectSystemFrame

end Papers.arxiv_2402_14681
