module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio Chacón-Tirado, César Piceno,
   "Connectivity degrees of complements of closed sets in continua", arXiv:2403.15595,
   https://arxiv.org/abs/2403.15595v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15595.HyperspaceRelations
public import Papers.arxiv_2403_15595.ContinuousMaps

import PaperLib.Dynamics.Ergodic.DyadicSolenoid
import PaperLib.Topology.Connected.ArcCharacterization

/-!
# Solenoid Flap Counterexamples

Formalizes the shared topological flap construction (`FlapSpace`) and the two dyadic-solenoid
flap counterexamples from Sections 3 and 5 of `arXiv:2403.15595` under standard Lean axioms (see
`SpiralAndKnasterLiftExamples` for `\label{igualpenultimoejemplo}` and the Knaster buckethandle
inverse-limit lift):

- **Shared flap construction (`FlapSpace`)**: attaches a closed topological flap `S × [0, 1]`
  along `S × {0}` to a base continuum `X` via a monotone surjection `flapProj : FlapSpace S → X`.
- **Dyadic solenoid flap (`SolenoidFlap`)**:
  1. The monotone preimage of `{solenoidRealHom (1 / 2)} ∈ NB₁(dyadicSolenoid)` fails
     `NSC₁(SolenoidFlap)` (hence also `S₁`, `NB₁*`, and `NB₁`).
  2. For any `p` outside `composant dyadicSolenoid 0`, `A = {(p, 0)} ∪ (solenoidArcSet × [0, 1])`
     belongs to `NB₁(SolenoidFlap)`, while its connected component `C = {(p, 0)}` fails
     `NB₁(SolenoidFlap)`.

## Source correspondence

- `arXiv:2403.15595`: Examples `\label{penultimoejemplo}` and `\label{compactificcioonNBO}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_15595

open Set Function TopologicalSpace Topology

/-! ### Part 1: Shared Flap-Space Construction -/

section SharedFlapSpace

/-- Ambient subset `X × {0} ∪ S × [0, 1]` inside `X × unitInterval`. -/
def flapSpaceSet {X : Type*} (S : Set X) : Set (X × unitInterval) :=
  {q | q.2 = 0 ∨ q.1 ∈ S}

lemma flapSpaceSet_def {X : Type*} (S : Set X) :
    flapSpaceSet S = {q : X × unitInterval | q.2 = 0 ∨ q.1 ∈ S} := by rfl

@[simp, grind =] lemma mem_flapSpaceSet_iff {X : Type*} {S : Set X} {q : X × unitInterval} :
    q ∈ flapSpaceSet S ↔ q.2 = 0 ∨ q.1 ∈ S := by
  rw [flapSpaceSet_def]; rfl

/-- The continuum obtained by attaching a flap `S × [0, 1]` to `X` along `S × {0}`. -/
abbrev FlapSpace {X : Type*} (S : Set X) : Type _ := ↥(flapSpaceSet S)

/-- First-coordinate projection `FlapSpace S → X`, collapsing the flap `S × [0, 1]` onto `S`. -/
def flapProj {X : Type*} [TopologicalSpace X] (S : Set X) : C(FlapSpace S, X) :=
  ⟨fun q ↦ q.1.1, continuous_fst.comp continuous_subtype_val⟩

@[simp, grind =] lemma flapProj_apply {X : Type*} [TopologicalSpace X] (S : Set X)
    (q : FlapSpace S) : flapProj S q = q.1.1 := by rfl

lemma isClosed_flapSpaceSet {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsClosed S) :
    IsClosed (flapSpaceSet S) := by
  rw [show flapSpaceSet S = {q : X × unitInterval | q.2 = 0} ∪ {q | q.1 ∈ S} by
    ext q; simp [mem_flapSpaceSet_iff]]
  exact (isClosed_eq continuous_snd continuous_const).union (hS.preimage continuous_fst)

lemma isCompact_flapSpaceSet {X : Type*} [TopologicalSpace X] [CompactSpace X] {S : Set X}
    (hS : IsClosed S) : IsCompact (flapSpaceSet S) :=
  (isClosed_flapSpaceSet hS).isCompact

lemma compactSpace_flapSpace {X : Type*} [TopologicalSpace X] [CompactSpace X] {S : Set X}
    (hS : IsClosed S) : CompactSpace (FlapSpace S) :=
  isCompact_iff_compactSpace.mp (isCompact_flapSpaceSet hS)

lemma isConnected_flapSpaceSet {X : Type*} [TopologicalSpace X] [ConnectedSpace X] {S : Set X} :
    IsConnected (flapSpaceSet S) := by
  let base : Set (X × unitInterval) := range fun x : X ↦ (x, 0)
  have hbase_conn : IsConnected base := isConnected_range (continuous_id.prodMk continuous_const)
  have hcov : flapSpaceSet S =
      ⋃ s : Option S, Option.elim' base (fun s ↦ base ∪ range (fun t ↦ (s.1, t))) s := by
    ext ⟨x, t⟩
    simp only [mem_flapSpaceSet_iff, mem_iUnion, Option.exists, Option.elim', mem_union,
      mem_range, base]
    refine ⟨?_, ?_⟩
    · rintro (rfl | hx)
      · exact Or.inl ⟨x, rfl⟩
      · exact Or.inr ⟨⟨x, hx⟩, Or.inr ⟨t, rfl⟩⟩
    · rintro (⟨x', hx'⟩ | ⟨s, ⟨x', hx'⟩ | ⟨t', ht'⟩⟩)
      · exact Or.inl (congrArg Prod.snd hx').symm
      · exact Or.inl (congrArg Prod.snd hx').symm
      · have hsx : (s : X) = x := congrArg Prod.fst ht'; exact Or.inr (hsx ▸ s.2)
  rw [hcov]
  refine ⟨⟨(Classical.arbitrary X, 0), mem_iUnion.mpr ⟨none, _, rfl⟩⟩,
    isPreconnected_iUnion ⟨(Classical.arbitrary X, 0), mem_iInter.mpr fun s ↦ by
      cases s; exacts [⟨_, rfl⟩, Or.inl ⟨_, rfl⟩]⟩ fun s ↦ by
      cases s
      · exact hbase_conn.isPreconnected
      · exact hbase_conn.isPreconnected.union' ⟨(_, 0), ⟨_, rfl⟩, ⟨0, rfl⟩⟩
          (isConnected_range (continuous_const.prodMk continuous_id)).isPreconnected⟩

instance instConnectedSpaceFlapSpace {X : Type*} [TopologicalSpace X] [ConnectedSpace X]
    (S : Set X) : ConnectedSpace (FlapSpace S) :=
  isConnected_iff_connectedSpace.mp isConnected_flapSpaceSet

lemma nontrivial_flapSpace {X : Type*} [Nontrivial X] (S : Set X) :
    Nontrivial (FlapSpace S) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact ⟨⟨⟨(x, 0), mem_flapSpaceSet_iff.mpr (Or.inl rfl)⟩,
    ⟨(y, 0), mem_flapSpaceSet_iff.mpr (Or.inl rfl)⟩,
    fun h ↦ hxy (congrArg (fun q : FlapSpace S ↦ q.1.1) h)⟩⟩

/-- `flapProj S` is a monotone surjection for any subset `S ⊆ X`. -/
theorem isMonotoneSurjection_flapProj {X : Type*} [TopologicalSpace X] (S : Set X) :
    IsMonotoneSurjection (flapProj S) := by
  refine isMonotoneSurjection_iff.mpr ⟨(flapProj S).continuous, fun x ↦
    ⟨⟨(x, 0), mem_flapSpaceSet_iff.mpr (Or.inl rfl)⟩, rfl⟩, fun x ↦ ?_⟩
  by_cases hx : x ∈ S
  · have hfib : flapProj S ⁻¹' {x} = range fun t : unitInterval ↦
        (⟨(x, t), mem_flapSpaceSet_iff.mpr (Or.inr hx)⟩ : FlapSpace S) := by
      ext ⟨⟨x', t⟩, _⟩; simp only [mem_preimage, flapProj_apply, mem_singleton_iff, mem_range]
      exact ⟨fun h ↦ ⟨t, Subtype.ext (Prod.ext h.symm rfl)⟩,
        fun ⟨t', ht'⟩ ↦ (congrArg (fun q : FlapSpace S ↦ q.1.1) ht').symm⟩
    rw [hfib]
    exact isConnected_range (Continuous.subtype_mk (continuous_const.prodMk continuous_id) _)
  · have hfib : flapProj S ⁻¹' {x} =
        {⟨(x, 0), mem_flapSpaceSet_iff.mpr (Or.inl rfl)⟩} := by
      ext ⟨⟨x', t⟩, hq⟩; simp only [mem_preimage, flapProj_apply, mem_singleton_iff]
      refine ⟨fun h ↦ Subtype.ext (Prod.ext h ?_),
        fun h ↦ congrArg (fun q : FlapSpace S ↦ q.1.1) h⟩
      exact (mem_flapSpaceSet_iff.mp hq).resolve_right (fun hmem ↦ hx (h ▸ hmem))
    rw [hfib]; exact isConnected_singleton

/-- An open set `V × (0, 1]` restricted to `FlapSpace S` is open in `FlapSpace S`. -/
lemma isOpen_flapInterior {X : Type*} [TopologicalSpace X] {S : Set X} {V : Set X}
    (hVo : IsOpen V) : IsOpen {q : FlapSpace S | q.1.1 ∈ V ∧ (0 : ℝ) < q.1.2.1} :=
  (hVo.preimage (continuous_fst.comp continuous_subtype_val)).inter
    (isOpen_lt continuous_const (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val)))

/-- Lifting a compact subset `B ⊆ X` into `FlapSpace S` yields a compact subset. -/
lemma isCompact_flapLift {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {S : Set X} (hS : IsClosed S) {B : Set X} (hB : IsCompact B) [T2Space X] :
    IsCompact {q : FlapSpace S | q.1.1 ∈ B} :=
  have : CompactSpace (FlapSpace S) := compactSpace_flapSpace hS
  (hB.isClosed.preimage (flapProj S).continuous).isCompact

/-- Non-membership in `NSC₁` propagates to `S₁`, `NB₁*`, and `NB₁`. -/
lemma notMem_nsc_to_nb {X : Type*} [TopologicalSpace X] {A : NonemptyCompacts X}
    (h : A ∉ nscHyperspace X 1) :
    A ∉ nscHyperspace X 1 ∧ A ∉ shoreHyperspace X 1 ∧
      A ∉ nbStarHyperspace X 1 ∧ A ∉ nbHyperspace X 1 :=
  ⟨h, fun hs ↦ h (shoreHyperspace_subset_nscHyperspace hs),
    fun hnbs ↦ h (shoreHyperspace_subset_nscHyperspace
      (nbStarHyperspace_subset_shoreHyperspace hnbs)),
    fun hnb ↦ h (shoreHyperspace_subset_nscHyperspace
      (nbStarHyperspace_subset_shoreHyperspace (nbHyperspace_subset_nbStarHyperspace hnb)))⟩

/-- If `S ⊆ X` is closed and `p ∉ S`, then `{(p, 0)}` is a connected component of
`{(p, 0)} ∪ {q : FlapSpace S | q.1.1 ∈ S}`. -/
lemma isConnectedComponent_singleton_of_flap {X : Type*} [TopologicalSpace X] [T2Space X]
    {S : Set X} (hS : IsClosed S) (p : X) (hpS : p ∉ S) :
    let Aset : Set (FlapSpace S) :=
      {⟨(p, 0), mem_flapSpaceSet_iff.mpr (Or.inl rfl)⟩} ∪ {q : FlapSpace S | q.1.1 ∈ S}
    connectedComponentIn Aset ⟨(p, 0), mem_flapSpaceSet_iff.mpr (Or.inl rfl)⟩ =
      {⟨(p, 0), mem_flapSpaceSet_iff.mpr (Or.inl rfl)⟩} := by
  intro Aset
  let p₀ : FlapSpace S := ⟨(p, 0), mem_flapSpaceSet_iff.mpr (Or.inl rfl)⟩
  have hp₀A : p₀ ∈ Aset := Or.inl rfl
  refine Subset.antisymm (fun q hq ↦ by_contra fun hqp ↦ ?_)
    (singleton_subset_iff.mpr (mem_connectedComponentIn hp₀A))
  have hK : IsConnected (flapProj S '' connectedComponentIn Aset p₀) :=
    (isConnected_connectedComponentIn_iff.mpr hp₀A).image _ (flapProj S).continuous.continuousOn
  have himg_sub : flapProj S '' connectedComponentIn Aset p₀ ⊆ {p} ∪ S := by
    rintro _ ⟨w, hw, rfl⟩
    rcases connectedComponentIn_subset Aset p₀ hw with hwp | hwS
    · exact Or.inl (by rw [mem_singleton_iff.mp hwp]; rfl)
    · exact Or.inr hwS
  have hp_mem : p ∈ flapProj S '' connectedComponentIn Aset p₀ :=
    ⟨p₀, mem_connectedComponentIn hp₀A, rfl⟩
  have hqS : q.1.1 ∈ S := (connectedComponentIn_subset Aset p₀ hq).resolve_left hqp
  have hq_mem : q.1.1 ∈ flapProj S '' connectedComponentIn Aset p₀ := ⟨q, hq, rfl⟩
  have hdisj : (flapProj S '' connectedComponentIn Aset p₀) ∩ ({p} ∩ S) = ∅ := by
    ext x; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
    rintro ⟨-, rfl, hxS⟩; exact hpS hxS
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hK.isPreconnected {p} S
      isClosed_singleton hS himg_sub hdisj with hsub | hsub
  · exact hpS (mem_singleton_iff.mp (hsub hq_mem) ▸ hqS)
  · exact hpS (hsub hp_mem)

/-- From `A ∈ nbHyperspace X 1` and `p ∉ A`, any nonempty open `U ⊆ Aᶜ` is met by a continuum
in `Aᶜ` containing `p`. -/
lemma exists_continuum_of_nb_one_singleton {X : Type*} [TopologicalSpace X] [T2Space X]
    {A : NonemptyCompacts X} (hmem : A ∈ nbHyperspace X 1) {p : X} (hpA : p ∉ (A : Set X))
    {U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty) (hUA : U ⊆ (A : Set X)ᶜ) :
    ∃ D : Set X, IsContinuum D ∧ D ⊆ (A : Set X)ᶜ ∧ p ∈ D ∧ (D ∩ U).Nonempty := by
  have hQ3 := (isDegQ3_subtype_iff_of_isOpen A.isCompact.isClosed.isOpen_compl).mp
    ((mem_nbHyperspace_iff.mp hmem).resolve_left fun hu ↦ hpA (hu.symm ▸ mem_univ p))
  obtain ⟨B, -, hBfin, -, hBcard, hpB, hB⟩ := hQ3.2 p hpA
  have hBeq : B = {p} := (Set.eq_of_subset_of_ncard_le (singleton_subset_iff.mpr hpB)
    (hBcard.trans (ncard_singleton p).symm.le) hBfin).symm
  obtain ⟨D, hD, hDA, ⟨b, hbB, hbD⟩, hDU⟩ := hB U hUo hUne hUA
  exact ⟨D, hD, hDA, (mem_singleton_iff.mp (hBeq ▸ hbB)).symm ▸ hbD, hDU⟩

end SharedFlapSpace

/-! ### Part 2: Solenoid Flap Examples (`\label{penultimoejemplo}` & `\label{compactificcioonNBO}`)
-/

section SolenoidFlapExamples

open Dynamics

/-- The dyadic solenoid with a closed flap `solenoidArcSet × [0, 1]` attached along
`solenoidArcSet × {0}`. -/
abbrev SolenoidFlap : Type := FlapSpace solenoidArcSet

private lemma isContinuum_solenoidArcSet : IsContinuum solenoidArcSet := by
  have hEq : solenoidArcSet = range
      (fun t : unitInterval ↦ (solenoidArcHomeomorph t : dyadicSolenoid)) := by
    ext x; simp [solenoidArcSet_def]
  rw [hEq]
  have hf : Continuous fun t : unitInterval ↦ (solenoidArcHomeomorph t : dyadicSolenoid) :=
    continuous_subtype_val.comp solenoidArcHomeomorph.continuous
  exact ⟨⟨solenoidRealHom 0, 0, by simp⟩, isCompact_range hf, isConnected_range hf⟩

scoped instance instCompactSpaceSolenoidFlap : CompactSpace SolenoidFlap :=
  compactSpace_flapSpace isContinuum_solenoidArcSet.isClosed

private lemma isDegQ3_compl_singleton_dyadicSolenoid_m (x : dyadicSolenoid) :
    IsDegQ3 ↥({x}ᶜ : Set dyadicSolenoid) 1 := by
  rw [isDegQ3_subtype_iff_of_isOpen isClosed_singleton.isOpen_compl]
  obtain ⟨z₀, hz₀⟩ := exists_ne x
  refine ⟨⟨z₀, hz₀⟩, fun y hy ↦ ⟨{y}, singleton_nonempty y, finite_singleton y,
    singleton_subset_iff.mpr hy, (ncard_singleton y).le, rfl, fun U hUo hUne _ ↦ ?_⟩⟩
  have hnot : x ∉ (fun t : ℝ ↦ y + solenoidRealHom t) '' Ici (0 : ℝ) ∨
      x ∉ (fun t : ℝ ↦ y + solenoidRealHom t) '' Iic (0 : ℝ) := by
    by_contra! h; obtain ⟨⟨t₁, ht₁, hx₁⟩, ⟨t₂, ht₂, hx₂⟩⟩ := h
    obtain rfl : t₁ = t₂ := injective_solenoidRealHom (add_left_cancel (hx₁.trans hx₂.symm))
    rw [le_antisymm ht₂ ht₁] at hx₁; dsimp at hx₁; rw [map_zero, add_zero] at hx₁
    exact hy (mem_singleton_iff.mp hx₁)
  have hstep : ∀ {S : Set ℝ}, Dense (solenoidRealHom '' S) →
      x ∉ (fun t : ℝ ↦ y + solenoidRealHom t) '' S →
      (∀ t ∈ S, Icc (min 0 t) (max 0 t) ⊆ S) → ∃ D, IsContinuum D ∧
        D ⊆ ({x}ᶜ : Set dyadicSolenoid) ∧ ({y} ∩ D).Nonempty ∧ (D ∩ U).Nonempty := by
    intro S hS hxS hIcc
    obtain ⟨w, hw, t, ht, h⟩ := hS.inter_open_nonempty ((Homeomorph.addLeft y) ⁻¹' U)
      (hUo.preimage (Homeomorph.addLeft y).continuous)
      (let ⟨u, hu⟩ := hUne; ⟨-y + u, by simpa using hu⟩)
    let g : ℝ → dyadicSolenoid := fun r ↦ y + solenoidRealHom r
    have hg : Continuous g := continuous_const.add continuous_solenoidRealHom
    exact ⟨g '' Icc (min 0 t) (max 0 t), ⟨⟨g (min 0 t), min 0 t, left_mem_Icc.mpr
        ((min_le_left _ _).trans (le_max_left _ _)), rfl⟩,
        isCompact_Icc.image hg, (isConnected_Icc ((min_le_left _ _).trans
          (le_max_left _ _))).image g hg.continuousOn⟩,
      fun _ ⟨s, hs, h⟩ hxs ↦ hxS ⟨s, hIcc t ht hs, h.trans hxs⟩,
      ⟨y, rfl, 0, ⟨min_le_left _ _, le_max_left _ _⟩, by simp [g]⟩,
      ⟨_, ⟨t, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩,
        by change y + solenoidRealHom t ∈ U; rw [h]; exact hw⟩⟩
  exact hnot.elim
    (fun h ↦ hstep dense_solenoidRealHom_Ici h fun _ ht _ hs ↦ (le_min le_rfl ht).trans hs.1)
    (fun h ↦ hstep dense_solenoidRealHom_Iic h fun _ ht _ hs ↦ hs.2.trans (max_le le_rfl ht))

private lemma exists_neg_coord_sub_m {V : Set dyadicSolenoid} (hVo : IsOpen V)
    {z : dyadicSolenoid} (hz : z ∈ V) :
    ∃ N : ℕ, ∀ L ≥ N, {x : dyadicSolenoid | x.1 (-(L : ℤ)) = z.1 (-(L : ℤ))} ⊆ V := by
  have heq_le : ∀ {x y : dyadicSolenoid} {a b : ℤ}, a ≤ b → x.1 a = y.1 a → x.1 b = y.1 b := by
    intro x y a b hab h; obtain ⟨k, rfl⟩ : ∃ k : ℕ, b = a + k := ⟨(b - a).toNat, by omega⟩
    induction k with
    | zero => simpa using h
    | succ k ih => rw [show a + ↑(k + 1) = (a + ↑k) + 1 by omega,
        (mem_dyadicSolenoid_iff.mp x.2) _, (mem_dyadicSolenoid_iff.mp y.2) _, ih (by omega)]
  obtain ⟨O, hO_op, rfl⟩ := isOpen_induced_iff.mp hVo
  obtain ⟨I, u, hu, hpi⟩ := isOpen_pi_iff.mp hO_op z.1 hz
  refine ⟨I.sup fun i ↦ (-i).toNat, fun L hL x hx ↦ hpi fun i hi ↦ ?_⟩
  have hsup : (-i).toNat ≤ L := (Finset.le_sup (f := fun j : ℤ ↦ (-j).toNat) hi).trans hL
  exact heq_le (b := i) (by omega) hx ▸ (hu i hi).2

private lemma exists_closed_arc_open_solenoid {a b : ℝ} (ha0 : 0 < a) (hab : a < b)
    (hb1 : b < 1) : ∃ U : Set SolenoidFlap, IsOpen U ∧ U.Nonempty ∧
      U ⊆ {q : SolenoidFlap | q.1.1 ∈ (fun t : ℝ ↦ solenoidRealHom t) '' Ioo a b ∧
        (0 : ℝ) < q.1.2.1} := by
  let Kset : Set dyadicSolenoid := solenoidRealHom '' (Icc 0 a ∪ Icc b 1)
  have hK_cpt : IsCompact Kset :=
    (isCompact_Icc.union isCompact_Icc).image continuous_solenoidRealHom
  let V : Set dyadicSolenoid := Ksetᶜ
  have hVo : IsOpen V := hK_cpt.isClosed.isOpen_compl
  let U : Set SolenoidFlap := {q : SolenoidFlap | q.1.1 ∈ V ∧ (0 : ℝ) < q.1.2.1}
  have hU_sub : U ⊆ {q : SolenoidFlap |
      q.1.1 ∈ (fun t : ℝ ↦ solenoidRealHom t) '' Ioo a b ∧ (0 : ℝ) < q.1.2.1} := by
    rintro q ⟨hqV, hqpos⟩
    have hqS : q.1.1 ∈ solenoidArcSet :=
      (mem_flapSpaceSet_iff.mp q.2).resolve_left (Subtype.coe_ne_coe.mp hqpos.ne')
    have hqS' : q.1.1 ∈ solenoidRealHom '' Icc (0 : ℝ) 1 := solenoidArcSet_def ▸ hqS
    obtain ⟨t, ht, hqt⟩ := hqS'
    refine ⟨⟨t, ⟨?_, ?_⟩, hqt⟩, hqpos⟩
    · by_contra hle; push Not at hle; exact hqV ⟨t, Or.inl ⟨ht.1, hle⟩, hqt⟩
    · by_contra hle; push Not at hle; exact hqV ⟨t, Or.inr ⟨hle, ht.2⟩, hqt⟩
  let m : ℝ := (a + b) / 2
  have hm_mem : m ∈ Icc (0 : ℝ) 1 := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hmV : solenoidRealHom m ∈ V := fun ⟨t, ht, hmt⟩ ↦ by
    obtain rfl := injective_solenoidRealHom hmt
    rcases ht with ⟨-, hta⟩ | ⟨hbt, -⟩ <;> dsimp only [m] at * <;> linarith
  exact ⟨U, isOpen_flapInterior hVo,
    ⟨⟨(solenoidRealHom m, 1),
      mem_flapSpaceSet_iff.mpr (Or.inr (by rw [solenoidArcSet_def]; exact ⟨m, hm_mem, rfl⟩))⟩,
      hmV, zero_lt_one⟩, hU_sub⟩

private lemma shift_symm_iterate_solenoidRealHom (N : ℕ) (t : ℝ) :
    dyadicSolenoidShift.symm^[N] (solenoidRealHom t) = solenoidRealHom (t / (2 : ℝ) ^ N) := by
  apply dyadicSolenoidShift.injective.iterate N
  have hcancel : dyadicSolenoidShift^[N] (dyadicSolenoidShift.symm^[N] (solenoidRealHom t)) =
      solenoidRealHom t := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
        dyadicSolenoidShift.apply_symm_apply, ih]
  rw [hcancel]
  have hpow : ∀ k x, dyadicSolenoidShift^[k] x = ((2 ^ k : ℕ) • x) := fun k ↦ by
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x; rw [Function.iterate_succ_apply', ih, dyadicSolenoidShift_eq_two_nsmul,
        pow_succ', mul_smul]
  rw [hpow, ← map_nsmul, nsmul_eq_mul]; congr 1; push_cast; field_simp

private lemma notMem_flap_of_base_open_cut {D : Set SolenoidFlap} (hD : IsContinuum D)
    {q₁ q₂ : SolenoidFlap} (hq₁D : q₁ ∈ D) (hq₂D : q₂ ∈ D)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Ioo (1 / 8 : ℝ) (3 / 8)) (ht₂ : t₂ ∈ Ioo (5 / 8 : ℝ) (7 / 8))
    (hq₁ : q₁.1.1 = solenoidRealHom t₁) (hq₂ : q₂.1.1 = solenoidRealHom t₂)
    (hD_not : ∀ q ∈ D, q.1.1 ≠ solenoidRealHom (1 / 2)) : False := by
  let mid : dyadicSolenoid := solenoidRealHom (1 / 2)
  have hD_mid : mid ∉ flapProj solenoidArcSet '' D := by rintro ⟨q, hqD, hq⟩; exact hD_not q hqD hq
  let πD : Set dyadicSolenoid := flapProj solenoidArcSet '' D
  have hπD_cl : IsClosed πD := (hD.isCompact.image (flapProj solenoidArcSet).continuous).isClosed
  obtain ⟨N, hN⟩ := exists_neg_coord_sub_m hπD_cl.isOpen_compl hD_mid
  let T : dyadicSolenoid → dyadicSolenoid := dyadicSolenoidShift.symm^[N]
  have hT_cont : Continuous T := dyadicSolenoidShift.symm.continuous.iterate N
  let K : Set dyadicSolenoid := T '' πD
  have hK_conn : IsConnected K :=
    (hD.isConnected.image _ (flapProj solenoidArcSet).continuous.continuousOn).image T
      hT_cont.continuousOn
  let c : ℝ := (1 / 2 : ℝ) / (2 : ℝ) ^ N
  have hc_pos : 0 < c := by positivity
  have hc_le : c ≤ 1 / 2 := by
    dsimp [c]; exact div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  have hc_mid : (T mid).1 0 = (c : UnitAddCircle) := by
    dsimp [T, mid]; rw [shift_symm_iterate_solenoidRealHom]; simp [c]
  have hK_avoid : ∀ y ∈ K, y.1 0 ≠ (c : UnitAddCircle) := by
    rintro _ ⟨x, hxπD, rfl⟩ hy0
    have hxN : x.1 (-(N : ℤ)) = mid.1 (-(N : ℤ)) := by
      have h1 := dyadicSolenoidShift_symm_iterate_apply_coe N x 0
      have h2 := dyadicSolenoidShift_symm_iterate_apply_coe N mid 0
      rw [zero_sub] at h1 h2; rw [← h1, ← h2]
      exact hy0.trans (by dsimp [T] at hc_mid; exact hc_mid.symm)
    exact hN N le_rfl hxN hxπD
  let qMap : ℝ × ℤ_[2] → dyadicSolenoid :=
    dyadicSolenoidEquivAdelicInt.symm ∘ QuotientAddGroup.mk
  have hqMap_open : IsOpenMap qMap :=
    dyadicSolenoidEquivAdelicInt.symm.isOpenMap.comp QuotientAddGroup.isOpenMap_coe
  have hqMap_cont : Continuous qMap :=
    dyadicSolenoidEquivAdelicInt.symm.continuous.comp QuotientAddGroup.continuous_mk
  let W : Set (ℝ × ℤ_[2]) := {p | p.1 ∈ Ioo (c - 1) c}
  have hW_open : IsOpen W := isOpen_Ioo.preimage continuous_fst
  let U_sol : Set dyadicSolenoid := {y : dyadicSolenoid | y.1 0 ≠ (c : UnitAddCircle)}
  have hcov : qMap '' W = U_sol := by
    ext y; simp only [mem_image, W, mem_ofPred_eq, U_sol, Prod.exists, qMap, comp_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, z, hs, rfl⟩ hy0
      rw [dyadicSolenoidEquivAdelicInt_symm_mk_apply_zero, QuotientAddGroup.eq,
        AddSubgroup.mem_zmultiples_iff] at hy0
      obtain ⟨m, hm⟩ := hy0; rw [zsmul_eq_mul, mul_one] at hm
      have hlt : |(m : ℝ)| < 1 := by
        have : (m : ℝ) = c - s := by linarith
        rw [this, abs_lt]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have hm0 : m = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
      subst hm0; simp at hm; linarith [hs.2]
    · intro hy0
      obtain ⟨⟨s, z⟩, hsz⟩ := QuotientAddGroup.mk_surjective (dyadicSolenoidEquivAdelicInt y)
      have hy_eq : dyadicSolenoidEquivAdelicInt.symm (QuotientAddGroup.mk (s, z)) = y := by
        rw [hsz, dyadicSolenoidEquivAdelicInt.symm_apply_apply]
      have hsc_ne : ∀ m : ℤ, s - c ≠ m := fun m hm ↦ by
        apply hy0; rw [← hy_eq, dyadicSolenoidEquivAdelicInt_symm_mk_apply_zero,
          QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
        exact ⟨-m, by rw [zsmul_eq_mul, mul_one]; push_cast; linarith⟩
      let m : ℤ := Int.floor (s - c) + 1
      have hm_lt : (m : ℝ) - 1 < s - c := by
        have hle := Int.floor_le (s - c)
        exact lt_of_le_of_ne (by dsimp [m]; push_cast; linarith) fun h ↦
          hsc_ne (m - 1) (by push_cast; linarith)
      have hm_gt : s - c < (m : ℝ) := by dsimp [m]; push_cast; exact Int.lt_floor_add_one _
      refine ⟨s - m, z - m, ⟨by linarith, by linarith⟩, ?_⟩
      rw [← hy_eq]; apply congrArg dyadicSolenoidEquivAdelicInt.symm
      rw [QuotientAddGroup.eq]; refine ⟨m, ?_⟩
      ext <;> simp [intDyadicDiagHom_apply]
  have hqMap_inj : InjOn qMap W := fun ⟨s₁, z₁⟩ hs₁ ⟨s₂, z₂⟩ hs₂ hEq ↦ by
    have hmk : (QuotientAddGroup.mk (s₁, z₁) : (ℝ × ℤ_[2]) ⧸ intDyadicDiagHom.range) =
        QuotientAddGroup.mk (s₂, z₂) := dyadicSolenoidEquivAdelicInt.symm.injective hEq
    rw [QuotientAddGroup.eq] at hmk
    obtain ⟨m, hm⟩ := hmk
    have hm1 := congrArg Prod.fst hm; have hm2 := congrArg Prod.snd hm
    simp only [intDyadicDiagHom_apply, Prod.fst_add, Prod.fst_neg,
      Prod.snd_add, Prod.snd_neg] at hm1 hm2
    have hlt : |(m : ℝ)| < 1 := abs_lt.mpr
      ⟨by linarith [hs₁.2, hs₂.1], by linarith [hs₁.1, hs₂.2]⟩
    have hm0 : m = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
    subst hm0; simp at hm1 hm2
    exact Prod.ext (by linarith) (neg_add_eq_zero.mp hm2.symm)
  let B₀ : Set ℤ_[2] := Metric.ball (0 : ℤ_[2]) 1
  let B₁ : Set ℤ_[2] := {z : ℤ_[2] | (1 / 2 : ℝ) < ‖z‖}
  have hB_eq : ∀ z : ℤ_[2], ‖z‖ < 1 ↔ ‖z‖ ≤ (1 / 2 : ℝ) := fun z ↦ by
    simpa using PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one z 0
  have hB_union : B₀ ∪ B₁ = univ := eq_univ_of_forall fun z ↦
    (le_or_gt ‖z‖ (1 / 2 : ℝ)).elim (fun h ↦ Or.inl (by simpa [B₀] using (hB_eq z).mpr h))
      Or.inr
  have hB_disj : Disjoint B₀ B₁ := disjoint_left.mpr fun z hz₀ hz₁ ↦ by
    have h0 : ‖z‖ < 1 := by simpa [B₀] using hz₀
    exact (hz₁ : (1 / 2 : ℝ) < ‖z‖).not_ge ((hB_eq z).mp h0)
  let U₀ : Set dyadicSolenoid := qMap '' (Ioo (c - 1) c ×ˢ B₀)
  let U₁ : Set dyadicSolenoid := qMap '' (Ioo (c - 1) c ×ˢ B₁)
  have hU₀_open : IsOpen U₀ := hqMap_open _ (isOpen_Ioo.prod Metric.isOpen_ball)
  have hU₁_open : IsOpen U₁ :=
    hqMap_open _ (isOpen_Ioo.prod (isOpen_lt continuous_const continuous_norm))
  have hU_disj : Disjoint U₀ U₁ := disjoint_left.mpr fun y ⟨p₀, hp₀, h₀⟩ ⟨p₁, hp₁, h₁⟩ ↦ by
    have hpEq := hqMap_inj hp₀.1 hp₁.1 (h₀.trans h₁.symm)
    exact disjoint_left.mp hB_disj hp₀.2 (hpEq ▸ hp₁.2)
  have hK_cov : K ⊆ U₀ ∪ U₁ := fun y hyK ↦ by
    obtain ⟨⟨s, z⟩, hsW, rfl⟩ := hcov.symm ▸ (show y ∈ U_sol from hK_avoid y hyK)
    exact (show z ∈ B₀ ∪ B₁ from hB_union ▸ mem_univ z).elim
      (fun hz ↦ Or.inl ⟨(s, z), ⟨hsW, hz⟩, rfl⟩)
      (fun hz ↦ Or.inr ⟨(s, z), ⟨hsW, hz⟩, rfl⟩)
  have h2N_ge : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ (by norm_num)
  have h2N_pos : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have h1 : T (flapProj solenoidArcSet q₁) ∈ K ∩ U₀ := by
    refine ⟨⟨_, ⟨q₁, hq₁D, rfl⟩, rfl⟩, ⟨t₁ / (2 : ℝ) ^ N, 0⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · have : 0 < t₁ / (2 : ℝ) ^ N := div_pos (by linarith [ht₁.1]) h2N_pos; linarith
    · exact div_lt_div_of_pos_right (by linarith [ht₁.2]) h2N_pos
    · simp [B₀]
    · dsimp [T, qMap]
      rw [flapProj_apply, hq₁, shift_symm_iterate_solenoidRealHom, solenoidRealHom_apply]
  have h2 : T (flapProj solenoidArcSet q₂) ∈ K ∩ U₁ := by
    refine ⟨⟨_, ⟨q₂, hq₂D, rfl⟩, rfl⟩, ⟨t₂ / (2 : ℝ) ^ N - 1, -1⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · exact sub_lt_sub_right (div_lt_div_of_pos_right (by linarith [ht₂.1]) h2N_pos) 1
    · have : t₂ / (2 : ℝ) ^ N < 1 :=
        (div_lt_one h2N_pos).mpr ((by linarith [ht₂.2] : t₂ < 1).trans_le h2N_ge)
      linarith
    · simp only [B₁, mem_ofPred_eq, norm_neg, norm_one]; norm_num
    · dsimp [T, qMap]
      rw [flapProj_apply, hq₂, shift_symm_iterate_solenoidRealHom, solenoidRealHom_apply]
      apply congrArg dyadicSolenoidEquivAdelicInt.symm
      rw [QuotientAddGroup.eq]; refine ⟨1, ?_⟩
      ext <;> simp [intDyadicDiagHom_apply]
  obtain ⟨y, -, hy₀, hy₁⟩ :=
    hK_conn.isPreconnected U₀ U₁ hU₀_open hU₁_open hK_cov ⟨_, h1⟩ ⟨_, h2⟩
  exact disjoint_left.mp hU_disj hy₀ hy₁

/-- In `SolenoidFlap`, the monotone preimage of `{solenoidRealHom (1 / 2)}` fails `NSC₁` (and
hence `S₁`, `NB₁*`, and `NB₁`), witnessing `\label{penultimoejemplo}`. -/
theorem solenoidFlap_monotone_preimage_notMem_nsc :
    let mid : dyadicSolenoid := solenoidRealHom (1 / 2)
    ({mid} : NonemptyCompacts dyadicSolenoid) ∈ nbHyperspace dyadicSolenoid 1 ∧
      let P := preimageNonemptyCompacts (isMonotoneSurjection_flapProj solenoidArcSet).continuous
        (isMonotoneSurjection_flapProj solenoidArcSet).surjective {mid}
      P ∉ nscHyperspace SolenoidFlap 1 ∧ P ∉ shoreHyperspace SolenoidFlap 1 ∧
        P ∉ nbStarHyperspace SolenoidFlap 1 ∧ P ∉ nbHyperspace SolenoidFlap 1 := by
  intro mid
  refine ⟨mem_nbHyperspace_iff.mpr (Or.inr (isDegQ3_compl_singleton_dyadicSolenoid_m mid)),
    notMem_nsc_to_nb fun hmem ↦ ?_⟩
  let P := preimageNonemptyCompacts (isMonotoneSurjection_flapProj solenoidArcSet).continuous
    (isMonotoneSurjection_flapProj solenoidArcSet).surjective {mid}
  have hPu : (P : Set SolenoidFlap) ≠ univ := fun h ↦ by
    rw [coe_preimageNonemptyCompacts, NonemptyCompacts.coe_singleton, eq_univ_iff_forall] at h
    obtain ⟨y, hy⟩ := exists_ne mid; exact hy (h ⟨(y, 0), mem_flapSpaceSet_iff.mpr (Or.inl rfl)⟩)
  have hQ6 := (isDegQ6_subtype_iff_of_isOpen P.isCompact.isClosed.isOpen_compl).mp
    ((mem_nscHyperspace_iff.mp hmem).resolve_left hPu)
  obtain ⟨U₁, hU₁o, hU₁ne, hU₁sub⟩ := exists_closed_arc_open_solenoid
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num : (1 / 8 : ℝ) < 3 / 8) (by norm_num)
  obtain ⟨U₂, hU₂o, hU₂ne, hU₂sub⟩ := exists_closed_arc_open_solenoid
    (by norm_num : (0 : ℝ) < 5 / 8) (by norm_num : (5 / 8 : ℝ) < 7 / 8) (by norm_num)
  have hU₁P : U₁ ⊆ (P : Set SolenoidFlap)ᶜ := fun q hq hqP ↦ by
    obtain ⟨⟨t, ht, hqt⟩, -⟩ := hU₁sub hq
    rw [coe_preimageNonemptyCompacts, NonemptyCompacts.coe_singleton, mem_preimage,
      flapProj_apply, mem_singleton_iff, ← hqt] at hqP
    linarith [injective_solenoidRealHom hqP, ht.2]
  have hU₂P : U₂ ⊆ (P : Set SolenoidFlap)ᶜ := fun q hq hqP ↦ by
    obtain ⟨⟨t, ht, hqt⟩, -⟩ := hU₂sub hq
    rw [coe_preimageNonemptyCompacts, NonemptyCompacts.coe_singleton, mem_preimage,
      flapProj_apply, mem_singleton_iff, ← hqt] at hqP
    linarith [injective_solenoidRealHom hqP, ht.1]
  obtain ⟨D, hDne, hDcpt, hDP, hDcard, hDhit⟩ := hQ6.2 ![U₁, U₂]
    (Fin.forall_fin_two.mpr ⟨⟨hU₁o, hU₁ne, hU₁P⟩, ⟨hU₂o, hU₂ne, hU₂P⟩⟩)
  have hDc : IsContinuum D := ⟨hDne, hDcpt, hDne,
    enatCard_connectedComponents_le_one_iff_isPreconnected.mp (by simpa using hDcard)⟩
  obtain ⟨q₁, hq₁D, hq₁U⟩ := hDhit 0
  obtain ⟨q₂, hq₂D, hq₂U⟩ := hDhit 1
  obtain ⟨⟨t₁, ht₁, hq₁t⟩, -⟩ := hU₁sub hq₁U
  obtain ⟨⟨t₂, ht₂, hq₂t⟩, -⟩ := hU₂sub hq₂U
  exact notMem_flap_of_base_open_cut hDc hq₁D hq₂D ht₁ ht₂ hq₁t.symm hq₂t.symm
    fun q hqD hq ↦ hDP hqD (by simp [P, hq, mid])

private lemma range_solenoidRealHom_subset_composant_zero :
    range solenoidRealHom ⊆ composant dyadicSolenoid 0 := by
  rintro _ ⟨t, rfl⟩
  let g : ℝ → dyadicSolenoid := solenoidRealHom
  let K : Set dyadicSolenoid := g '' Icc (min 0 t) (max 0 t)
  have hK : IsContinuum K := ⟨⟨0, 0, ⟨min_le_left _ _, le_max_left _ _⟩, map_zero _⟩,
    isCompact_Icc.image continuous_solenoidRealHom,
    (isConnected_Icc ((min_le_left _ _).trans (le_max_left _ _))).image g
      continuous_solenoidRealHom.continuousOn⟩
  have hK_ne : K ≠ univ := fun h ↦ by
    obtain ⟨s, hs, hsEq⟩ := h.symm ▸ mem_univ (g (max 0 t + 1))
    linarith [hs.2, injective_solenoidRealHom hsEq]
  exact mem_composant_iff.mpr ⟨K, hK, hK_ne,
    ⟨0, ⟨min_le_left _ _, le_max_left _ _⟩, map_zero _⟩,
    ⟨t, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩⟩

private lemma solenoidArcSet_subset_composant_zero :
    solenoidArcSet ⊆ composant dyadicSolenoid 0 := fun _ h ↦ by
  rw [solenoidArcSet_def] at h
  obtain ⟨t, _, rfl⟩ := h
  exact range_solenoidRealHom_subset_composant_zero ⟨t, rfl⟩

private lemma isDegQ3_compl_singleton_union_solenoidArcSet {p : dyadicSolenoid}
    (hp : p ∉ composant dyadicSolenoid 0) :
    IsDegQ3 ↥(({p} ∪ solenoidArcSet)ᶜ : Set dyadicSolenoid) 1 := by
  let B : Set dyadicSolenoid := {p} ∪ solenoidArcSet
  have hBo : IsOpen (Bᶜ : Set dyadicSolenoid) :=
    (isClosed_singleton.union isContinuum_solenoidArcSet.isClosed).isOpen_compl
  rw [isDegQ3_subtype_iff_of_isOpen hBo]
  have hz₀ : solenoidRealHom 2 ∈ Bᶜ := by
    rintro (h | h)
    · exact hp (h ▸ range_solenoidRealHom_subset_composant_zero ⟨2, rfl⟩)
    · rw [solenoidArcSet_def] at h
      obtain ⟨t, ht, hEq⟩ := h
      linarith [injective_solenoidRealHom hEq, ht.2]
  refine ⟨⟨solenoidRealHom 2, hz₀⟩, fun y hy ↦ ⟨{y}, singleton_nonempty y, finite_singleton y,
    singleton_subset_iff.mpr hy, (ncard_singleton y).le, rfl, fun U hUo hUne _ ↦ ?_⟩⟩
  let g : ℝ → dyadicSolenoid := fun r ↦ y + solenoidRealHom r
  have hg_not : (∀ t ∈ Ici (0 : ℝ), g t ∉ B) ∨ (∀ t ∈ Iic (0 : ℝ), g t ∉ B) := by
    by_contra! h; obtain ⟨⟨t₁, ht₁, hg₁⟩, ⟨t₂, ht₂, hg₂⟩⟩ := h
    rcases hg₁ with hg₁p | hg₁S <;> rcases hg₂ with hg₂p | hg₂S
    · have h12 := injective_solenoidRealHom (add_left_cancel (hg₁p.trans hg₂p.symm))
      have ht0 : t₁ = 0 := le_antisymm (h12 ▸ ht₂) ht₁
      exact hy (Or.inl (by rw [← hg₁p]; dsimp [g]; rw [ht0, map_zero, add_zero]; rfl))
    · rw [solenoidArcSet_def] at hg₂S
      obtain ⟨s₂, hs₂, hgs₂⟩ := hg₂S
      have hp_eq : solenoidRealHom (s₂ - t₂ + t₁) = p := by
        calc solenoidRealHom (s₂ - t₂ + t₁)
            = solenoidRealHom t₁ + (solenoidRealHom s₂ - solenoidRealHom t₂) := by
              rw [add_comm, map_add, map_sub]
          _ = solenoidRealHom t₁ + (g t₂ - solenoidRealHom t₂) := by rw [hgs₂]
          _ = solenoidRealHom t₁ + y := by dsimp [g]; abel
          _ = p := by rw [add_comm]; exact hg₁p
      exact hp (hp_eq ▸ range_solenoidRealHom_subset_composant_zero ⟨s₂ - t₂ + t₁, rfl⟩)
    · rw [solenoidArcSet_def] at hg₁S
      obtain ⟨s₁, hs₁, hgs₁⟩ := hg₁S
      have hp_eq : solenoidRealHom (s₁ - t₁ + t₂) = p := by
        calc solenoidRealHom (s₁ - t₁ + t₂)
            = solenoidRealHom t₂ + (solenoidRealHom s₁ - solenoidRealHom t₁) := by
              rw [add_comm, map_add, map_sub]
          _ = solenoidRealHom t₂ + (g t₁ - solenoidRealHom t₁) := by rw [hgs₁]
          _ = solenoidRealHom t₂ + y := by dsimp [g]; abel
          _ = p := by rw [add_comm]; exact hg₂p
      exact hp (hp_eq ▸ range_solenoidRealHom_subset_composant_zero ⟨s₁ - t₁ + t₂, rfl⟩)
    · rw [solenoidArcSet_def] at hg₁S hg₂S
      obtain ⟨s₁, hs₁, hgs₁⟩ := hg₁S
      obtain ⟨s₂, hs₂, hgs₂⟩ := hg₂S
      have hy₁ : solenoidRealHom (s₁ - t₁) = y := by
        rw [map_sub, ← eq_sub_iff_add_eq.mpr hgs₁.symm]
      have hy₂ : solenoidRealHom (s₂ - t₂) = y := by
        rw [map_sub, ← eq_sub_iff_add_eq.mpr hgs₂.symm]
      have hs_eq : s₁ - t₁ = s₂ - t₂ := injective_solenoidRealHom (hy₁.trans hy₂.symm)
      exact hy (Or.inr (solenoidArcSet_def ▸ ⟨s₁ - t₁, ⟨by linarith [hs₂.1, show t₂ ≤ 0 from ht₂],
        by linarith [hs₁.2, show (0 : ℝ) ≤ t₁ from ht₁]⟩, hy₁⟩))
  have hstep : ∀ {S : Set ℝ}, Dense (solenoidRealHom '' S) →
      (∀ t ∈ S, g t ∉ B) → (∀ t ∈ S, Icc (min 0 t) (max 0 t) ⊆ S) →
      ∃ D, IsContinuum D ∧ D ⊆ Bᶜ ∧ ({y} ∩ D).Nonempty ∧ (D ∩ U).Nonempty := by
    intro S hS hSB hIcc
    obtain ⟨w, hwU, t, htS, hwEq⟩ := hS.inter_open_nonempty ((Homeomorph.addLeft y) ⁻¹' U)
      (hUo.preimage (Homeomorph.addLeft y).continuous)
      (let ⟨u, hu⟩ := hUne; ⟨-y + u, by simpa using hu⟩)
    have hg_c : Continuous g := continuous_const.add continuous_solenoidRealHom
    exact ⟨g '' Icc (min 0 t) (max 0 t),
      ⟨⟨g (min 0 t), min 0 t, ⟨le_rfl, (min_le_left _ _).trans (le_max_left _ _)⟩, rfl⟩,
        isCompact_Icc.image hg_c,
        (isConnected_Icc ((min_le_left _ _).trans (le_max_left _ _))).image g hg_c.continuousOn⟩,
      fun _ ⟨s, hs, hEq⟩ ↦ hEq ▸ hSB s (hIcc t htS hs),
      ⟨y, rfl, 0, ⟨min_le_left _ _, le_max_left _ _⟩, by simp [g]⟩,
      ⟨g t, ⟨t, ⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩,
        by change y + solenoidRealHom t ∈ U; rw [hwEq]; exact hwU⟩⟩
  exact hg_not.elim
    (fun h ↦ hstep dense_solenoidRealHom_Ici h fun _ ht _ hs ↦ (le_min le_rfl ht).trans hs.1)
    (fun h ↦ hstep dense_solenoidRealHom_Iic h fun _ ht _ hs ↦ hs.2.trans (max_le le_rfl ht))

/-- The closed subset `{(p, 0)} ∪ (solenoidArcSet × [0, 1])` inside `SolenoidFlap` for
`\label{compactificcioonNBO}`. -/
def solenoidFlapCompactWithBase (p : dyadicSolenoid) : NonemptyCompacts SolenoidFlap where
  carrier := {⟨(p, 0), mem_flapSpaceSet_iff.mpr (Or.inl rfl)⟩} ∪
    {q : SolenoidFlap | q.1.1 ∈ solenoidArcSet}
  isCompact' :=
    (isClosed_singleton.union (isContinuum_solenoidArcSet.isClosed.preimage
      (flapProj solenoidArcSet).continuous)).isCompact
  nonempty' := ⟨⟨(p, 0), mem_flapSpaceSet_iff.mpr (Or.inl rfl)⟩, Or.inl rfl⟩

@[simp] lemma coe_solenoidFlapCompactWithBase (p : dyadicSolenoid) :
    (solenoidFlapCompactWithBase p : Set SolenoidFlap) =
      {⟨(p, 0), mem_flapSpaceSet_iff.mpr (Or.inl rfl)⟩} ∪
        {q : SolenoidFlap | q.1.1 ∈ solenoidArcSet} := by
  rfl

/-- For any `p` outside `composant dyadicSolenoid 0`, `{(p, 0)}` is a connected component of
`solenoidFlapCompactWithBase p ∈ NB₁(SolenoidFlap)`, yet `{(p, 0)} ∉ NB₁(SolenoidFlap)`. -/
theorem solenoidFlapCompactWithBase_component_notMem_nb {p : dyadicSolenoid}
    (hp : p ∉ composant dyadicSolenoid 0) :
    let p₀ : SolenoidFlap := ⟨(p, 0), mem_flapSpaceSet_iff.mpr (Or.inl rfl)⟩
    connectedComponentIn (solenoidFlapCompactWithBase p : Set SolenoidFlap) p₀ = {p₀} ∧
      solenoidFlapCompactWithBase p ∈ nbHyperspace SolenoidFlap 1 ∧
      ({p₀} : NonemptyCompacts SolenoidFlap) ∉ nbHyperspace SolenoidFlap 1 := by
  intro p₀
  have hpS : p ∉ solenoidArcSet := fun h ↦ hp (solenoidArcSet_subset_composant_zero h)
  have hcomp : connectedComponentIn (solenoidFlapCompactWithBase p : Set SolenoidFlap) p₀ = {p₀} :=
    isConnectedComponent_singleton_of_flap isContinuum_solenoidArcSet.isClosed p hpS
  have he_hom : ↥((solenoidFlapCompactWithBase p : Set SolenoidFlap)ᶜ) ≃ₜ
      ↥(({p} ∪ solenoidArcSet)ᶜ : Set dyadicSolenoid) := {
    toFun q := ⟨q.1.1.1, fun hB ↦ q.2 <| by
      change q.1 ∈ ({⟨(p, 0), mem_flapSpaceSet_iff.mpr (Or.inl rfl)⟩} ∪
        {z : SolenoidFlap | z.1.1 ∈ solenoidArcSet} : Set SolenoidFlap)
      rcases hB with hB | hS
      · have hqp : q.1.1.1 = p := mem_singleton_iff.mp hB
        exact Or.inl (Subtype.ext (Prod.ext hqp <|
          (mem_flapSpaceSet_iff.mp q.1.2).resolve_right (hqp.symm ▸ hpS)))
      · exact Or.inr hS⟩
    invFun y := ⟨⟨(y.1, 0), mem_flapSpaceSet_iff.mpr (Or.inl rfl)⟩, fun hA ↦ y.2 <| by
      rw [coe_solenoidFlapCompactWithBase] at hA
      rcases hA with hp0 | hS
      · exact Or.inl (congrArg (fun q : SolenoidFlap ↦ q.1.1) (mem_singleton_iff.mp hp0))
      · exact Or.inr hS⟩
    left_inv q := Subtype.ext (Subtype.ext (Prod.ext rfl <| by
      refine ((mem_flapSpaceSet_iff.mp q.1.2).resolve_right fun hS ↦ ?_).symm
      exact q.2 (show q.1 ∈ (solenoidFlapCompactWithBase p : Set SolenoidFlap) from Or.inr hS)))
    right_inv y := Subtype.ext rfl
    continuous_toFun :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    continuous_invFun :=
      ((continuous_subtype_val.prodMk continuous_const).subtype_mk _).subtype_mk _ }
  have hA_nb : solenoidFlapCompactWithBase p ∈ nbHyperspace SolenoidFlap 1 :=
    mem_nbHyperspace_iff.mpr (Or.inr ((isDegQ3_congr he_hom.symm).mp
      (isDegQ3_compl_singleton_union_solenoidArcSet hp)))
  refine ⟨hcomp, hA_nb, fun hC_nb ↦ ?_⟩
  let x : SolenoidFlap := ⟨(p + solenoidRealHom 1, 0), mem_flapSpaceSet_iff.mpr (Or.inl rfl)⟩
  have hx_ne : x ∉ ({p₀} : Set SolenoidFlap) := fun hx ↦ by
    have h1 := add_left_cancel
      (show p + solenoidRealHom 1 = p + 0 by
        simpa [x, p₀] using congrArg (fun q : SolenoidFlap ↦ q.1.1) hx)
    exact one_ne_zero (injective_solenoidRealHom (h1.trans (map_zero _).symm))
  let U : Set SolenoidFlap := {q : SolenoidFlap | q.1.1 ∈ (univ : Set dyadicSolenoid) ∧
    (0 : ℝ) < q.1.2.1}
  have hU_open : IsOpen U := isOpen_flapInterior isOpen_univ
  have hU_ne : U.Nonempty := ⟨⟨(solenoidRealHom 0, 1),
    mem_flapSpaceSet_iff.mpr (Or.inr (solenoidArcSet_def ▸ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩))⟩,
    trivial, zero_lt_one⟩
  have hU_sub : U ⊆ ({p₀} : Set SolenoidFlap)ᶜ := fun q ⟨_, hq⟩ hEq ↦ by
    have h0 := congrArg (fun z : SolenoidFlap ↦ z.1.2.1) (mem_singleton_iff.mp hEq)
    exact hq.ne' (by simpa [p₀] using h0)
  obtain ⟨D, hD, hDp₀, hxD, u, huD, huU⟩ :=
    exists_continuum_of_nb_one_singleton hC_nb hx_ne hU_open hU_ne hU_sub
  let πD : Set dyadicSolenoid := flapProj solenoidArcSet '' D
  have hπD_cont : IsContinuum πD := hD.image (flapProj solenoidArcSet).continuous.continuousOn
  have hπD_ne : πD ≠ univ := fun h ↦ by
    obtain ⟨q, hqD, hqp⟩ := h.symm ▸ mem_univ p
    have hq_eq : q = p₀ := Subtype.ext (Prod.ext hqp
      ((mem_flapSpaceSet_iff.mp q.2).resolve_right (fun hS ↦ hpS (hqp ▸ hS))))
    exact hDp₀ hqD hq_eq
  have huS : u.1.1 ∈ solenoidArcSet :=
    (mem_flapSpaceSet_iff.mp u.2).resolve_left (Subtype.coe_ne_coe.mp huU.2.ne')
  have hp_mem_comp : p + solenoidRealHom 1 ∈ composant dyadicSolenoid p := by
    let g : ℝ → dyadicSolenoid := fun t ↦ p + solenoidRealHom t
    have hg_c : Continuous g := continuous_const.add continuous_solenoidRealHom
    refine mem_composant_iff.mpr ⟨g '' Icc 0 1,
      ⟨⟨p, 0, ⟨le_rfl, zero_le_one⟩, by simp [g]⟩, isCompact_Icc.image hg_c,
        (isConnected_Icc zero_le_one).image g hg_c.continuousOn⟩,
      fun h ↦ by
        obtain ⟨t, ht, hEq⟩ := h.symm ▸ mem_univ (p + solenoidRealHom 2)
        linarith [injective_solenoidRealHom (add_left_cancel hEq), ht.2],
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [g]⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩⟩
  have hsing_ne_univ : ∀ z : dyadicSolenoid, ({z} : Set dyadicSolenoid) ≠ univ := fun z h ↦ by
    obtain ⟨w, hw⟩ := exists_ne z
    exact hw (mem_singleton_iff.mp (h ▸ mem_univ w))
  have hcomp_self : ∀ z : dyadicSolenoid, z ∈ composant dyadicSolenoid z := fun z ↦
    mem_composant_iff.mpr ⟨{z}, ⟨singleton_nonempty z, isCompact_singleton, isConnected_singleton⟩,
      hsing_ne_univ z, rfl, rfl⟩
  have hcomp_eq₁ : composant dyadicSolenoid p = composant dyadicSolenoid (p + solenoidRealHom 1) :=
    composant_eq_of_inter_nonempty isIndecomposableSpace_dyadicSolenoid
      ⟨p + solenoidRealHom 1, hp_mem_comp, hcomp_self (p + solenoidRealHom 1)⟩
  have hcomp_eq₂ : composant dyadicSolenoid (p + solenoidRealHom 1) = composant dyadicSolenoid 0 :=
    composant_eq_of_inter_nonempty isIndecomposableSpace_dyadicSolenoid
      ⟨u.1.1, mem_composant_iff.mpr ⟨πD, hπD_cont, hπD_ne, ⟨x, hxD, rfl⟩, ⟨u, huD, rfl⟩⟩,
        solenoidArcSet_subset_composant_zero huS⟩
  have hp_comp : p ∈ composant dyadicSolenoid 0 := hcomp_eq₂ ▸ hcomp_eq₁ ▸ hcomp_self p
  exact hp hp_comp

/-- Existential witness for `\label{compactificcioonNBO}` in `SolenoidFlap`. -/
theorem exists_solenoidFlap_component_notMem_nb :
    ∃ (A C : NonemptyCompacts SolenoidFlap), (∃ x, (C : Set SolenoidFlap) =
      connectedComponentIn (A : Set SolenoidFlap) x) ∧
      A ∈ nbHyperspace SolenoidFlap 1 ∧ C ∉ nbHyperspace SolenoidFlap 1 := by
  obtain ⟨p, hp⟩ := exists_notMem_composant_of_isIndecomposableSpace
    isIndecomposableSpace_dyadicSolenoid 0
  let p₀ : SolenoidFlap := ⟨(p, 0), mem_flapSpaceSet_iff.mpr (Or.inl rfl)⟩
  obtain ⟨hcomp, hAnb, hCnb⟩ := solenoidFlapCompactWithBase_component_notMem_nb hp
  exact ⟨solenoidFlapCompactWithBase p, {p₀}, ⟨p₀, by simpa using hcomp.symm⟩, hAnb, hCnb⟩

end SolenoidFlapExamples

end Papers.arxiv_2403_15595
