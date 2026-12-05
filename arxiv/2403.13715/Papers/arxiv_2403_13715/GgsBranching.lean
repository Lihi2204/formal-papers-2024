module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Maini, "Multi-EGS-groups: exponent of
   congruence quotients", arXiv:2403.13715, https://arxiv.org/abs/2403.13715, DOI:
   https://doi.org/10.1007/s00605-024-02045-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_13715.GgsStructure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Branching of GGS-Groups Over $\gamma_3(G)$ and $\gamma_2(G)$

This module formalizes the two regular-branching inclusions for GGS-groups cited in Section 3
(lines 574 and 619) of Elena Maini, *Multi-EGS-groups: exponent of congruence quotients*
(`arXiv:2403.13715`, `main.tex`), under standard Lean axioms on
`TreeAut (Fin p)`:

1. **Branching over $\gamma_3(G)$ (`branchingProduct_lowerCentralSeries_two_le_ggsGroup`)**:
   Whenever $e \in (\mathbb{F}_p)^{p-1}$ is not constant (`¬ IsConstantVec e`),
   `(ggsGroup e).lowerCentralSeries 2` branches into `levelStabilizer (ggsGroup e) 1`
   (Fernández-Alcober and Zugadi-Reizabal, Lemma 3.2).
2. **Branching over $\gamma_2(G)$ (`branchingProduct_lowerCentralSeries_one_le_ggsGroup`)**:
   Whenever $e \in (\mathbb{F}_p)^{p-1}$ is not symmetric (`¬ IsSymmetricVec e`),
   `(ggsGroup e).lowerCentralSeries 1` branches into `levelStabilizer (ggsGroup e) 1`
   (Fernández-Alcober and Zugadi-Reizabal, Lemma 3.4).

## Main declarations

- `branchingProduct_lowerCentralSeries_two_le_ggsGroup`
- `branchingProduct_lowerCentralSeries_one_le_ggsGroup`

## Source correspondence

Anchored to `main.tex`:

- Section 3, Lemma `\label{L5}` non-symmetric case (l. 574):
  `branchingProduct_lowerCentralSeries_one_le_ggsGroup`.
- Section 3, Lemma `\label{L5}` symmetric case (l. 619):
  `branchingProduct_lowerCentralSeries_two_le_ggsGroup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_13715

open TreeAut

open scoped Fin.CommRing commutatorElement

/-! ### 1. First-Level Rigid Lifts and Branching Product Helpers -/

private lemma firstLevelPerm_rigidLift_singleton {p : ℕ} (x : Fin p) (u : TreeAut (Fin p)) :
    (rigidLift [x] u).firstLevelPerm = 1 := by
  ext y
  have hsing : rigidLift [x] u [y] = [y] := by
    by_cases hyx : y = x
    · subst hyx
      simpa using rigidLift_apply_append [y] u []
    · apply rigidLift_apply_of_not_prefix
      intro hpref
      obtain ⟨t, ht⟩ := hpref
      exact hyx (List.cons.inj ht).1.symm
  have h1 := apply_singleton (rigidLift [x] u) y
  rw [hsing] at h1
  exact congrArg Fin.val (List.cons.inj h1).1.symm

private lemma restrictLetter_rigidLift_singleton_self {p : ℕ} (x : Fin p) (u : TreeAut (Fin p)) :
    (rigidLift [x] u).restrictLetter x = u := by
  rw [← restrict_singleton, restrict_rigidLift_self]

private lemma restrictLetter_rigidLift_singleton_of_ne {p : ℕ} {x y : Fin p} (hyx : y ≠ x)
    (u : TreeAut (Fin p)) :
    (rigidLift [x] u).restrictLetter y = 1 := by
  ext1 w
  have hnot : ¬ [x] <+: y :: w := by
    intro hpref
    obtain ⟨t, ht⟩ := hpref
    exact hyx (List.cons.inj ht).1.symm
  have h1 := rigidLift_apply_of_not_prefix hnot u
  rw [apply_cons, firstLevelPerm_rigidLift_singleton, Equiv.Perm.one_apply] at h1
  exact (List.cons.inj h1).2

private lemma eq_rigidLift_singleton_iff {p : ℕ} {g : TreeAut (Fin p)} {x : Fin p}
    {u : TreeAut (Fin p)} :
    g = rigidLift [x] u ↔
      g.firstLevelPerm = 1 ∧ g.restrictLetter x = u ∧
        ∀ y : Fin p, y ≠ x → g.restrictLetter y = 1 := by
  refine ⟨?_, fun ⟨h1, hx, hne⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨firstLevelPerm_rigidLift_singleton x u,
      restrictLetter_rigidLift_singleton_self x u,
      fun y hy ↦ restrictLetter_rigidLift_singleton_of_ne hy u⟩
  · rw [← wreathMk_firstLevelPerm_restrictLetter g,
      ← wreathMk_firstLevelPerm_restrictLetter (rigidLift [x] u),
      h1, firstLevelPerm_rigidLift_singleton]
    congr 1
    funext y
    by_cases hyx : y = x
    · subst hyx; rw [hx, restrictLetter_rigidLift_singleton_self]
    · rw [hne y hyx, restrictLetter_rigidLift_singleton_of_ne hyx]

private lemma restrictLetter_commutator_of_mem_levelStabilizer_one {p : ℕ}
    {G : Subgroup (TreeAut (Fin p))} {g h : TreeAut (Fin p)}
    (hg : g ∈ levelStabilizer G 1) (hh : h ∈ levelStabilizer G 1) (x : Fin p) :
    ⁅g, h⁆.restrictLetter x = ⁅g.restrictLetter x, h.restrictLetter x⁆ := by
  have hg1 : g⁻¹ ∈ levelStabilizer G 1 := (levelStabilizer G 1).inv_mem hg
  have hh1 : h⁻¹ ∈ levelStabilizer G 1 := (levelStabilizer G 1).inv_mem hh
  simp only [commutatorElement_def]
  rw [restrictLetter_mul_of_mem_levelStabilizer_one hh1,
    restrictLetter_mul_of_mem_levelStabilizer_one hg1,
    restrictLetter_mul_of_mem_levelStabilizer_one hh,
    restrictLetter_inv_of_mem_levelStabilizer_one hg,
    restrictLetter_inv_of_mem_levelStabilizer_one hh]

private lemma restrictLetter_list_prod_of_mem_levelStabilizer_one {p : ℕ}
    {G : Subgroup (TreeAut (Fin p))} (x : Fin p) :
    ∀ L : List (TreeAut (Fin p)), (∀ t ∈ L, t ∈ levelStabilizer G 1) →
      L.prod.restrictLetter x = (L.map fun t ↦ t.restrictLetter x).prod
  | [], _ => by simp
  | t :: L, hL => by
    have hLmem : L.prod ∈ levelStabilizer G 1 :=
      Subgroup.list_prod_mem _ fun s hs ↦ hL s (List.mem_cons_of_mem t hs)
    rw [List.prod_cons, List.map_cons, List.prod_cons,
      restrictLetter_mul_of_mem_levelStabilizer_one hLmem,
      restrictLetter_list_prod_of_mem_levelStabilizer_one x L
        fun s hs ↦ hL s (List.mem_cons_of_mem t hs)]

private lemma map_conj_mapList_branchingProduct {p : ℕ} (τ : Equiv.Perm (Fin p))
    (K : Subgroup (TreeAut (Fin p))) :
    (branchingProduct K).map (MulAut.conj (mapList τ)).toMonoidHom =
      branchingProduct (K.map (MulAut.conj (mapList τ)).toMonoidHom) := by
  ext g
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    mem_branchingProduct_iff_firstLevelPerm]
  constructor
  · rintro ⟨h, ⟨h1, hsec⟩, rfl⟩
    have hconj : mapList τ * h * (mapList τ)⁻¹ =
        wreathMk 1 (fun x ↦ mapList τ * h.restrictLetter (τ⁻¹ x) * (mapList τ)⁻¹) := by
      conv_lhs => rw [← wreathMk_firstLevelPerm_restrictLetter h, h1]
      rw [mapList_wreathMk_conj, mul_one, mul_inv_cancel]
    rw [hconj, firstLevelPerm_wreathMk]
    refine ⟨rfl, fun x ↦ ?_⟩
    rw [restrictLetter_wreathMk]
    exact ⟨h.restrictLetter (τ⁻¹ x), hsec (τ⁻¹ x), rfl⟩
  · rintro ⟨hg1, hgsec⟩
    refine ⟨(mapList τ)⁻¹ * g * mapList τ, ?_, by group⟩
    have h1 : (mapList τ)⁻¹ = mapList τ⁻¹ := (mapList_inv τ).symm
    have h2 : mapList τ = (mapList τ⁻¹)⁻¹ := by rw [← h1, inv_inv]
    have hconj : (mapList τ)⁻¹ * g * mapList τ =
        wreathMk 1 (fun x ↦ (mapList τ)⁻¹ * g.restrictLetter (τ x) * mapList τ) := by
      calc
        (mapList τ)⁻¹ * g * mapList τ
            = mapList τ⁻¹ * wreathMk 1 g.restrictLetter * (mapList τ⁻¹)⁻¹ := by
              rw [h1, h2]
              conv_lhs => rw [← wreathMk_firstLevelPerm_restrictLetter g, hg1]
        _ = wreathMk (τ⁻¹ * 1 * (τ⁻¹)⁻¹)
              (fun x ↦ mapList τ⁻¹ * g.restrictLetter ((τ⁻¹)⁻¹ x) * (mapList τ⁻¹)⁻¹) :=
              mapList_wreathMk_conj _ _ _
        _ = wreathMk 1 (fun x ↦ (mapList τ)⁻¹ * g.restrictLetter (τ x) * mapList τ) := by
              simp [← mapList_inv]
    rw [hconj, firstLevelPerm_wreathMk]
    refine ⟨rfl, fun x ↦ ?_⟩
    rw [restrictLetter_wreathMk]
    obtain ⟨u, hu, hu_eq⟩ := hgsec (τ x)
    have : (mapList τ)⁻¹ * g.restrictLetter (τ x) * mapList τ = u := by
      rw [← hu_eq]; group
    rwa [this]

private lemma list_prod_rigidLift_properties {p : ℕ} (f : Fin p → TreeAut (Fin p)) :
    ∀ L : List (Fin p), L.Nodup →
      (L.map fun x ↦ rigidLift [x] (f x)).prod.firstLevelPerm = 1 ∧
        ∀ y : Fin p,
          (L.map fun x ↦ rigidLift [x] (f x)).prod.restrictLetter y = if y ∈ L then f y else 1
  | [], _ => ⟨firstLevelPerm_one, fun _ ↦ by simp⟩
  | a :: L, hnd => by
    obtain ⟨haL, hL⟩ := List.nodup_cons.mp hnd
    obtain ⟨ih1, ihs⟩ := list_prod_rigidLift_properties f L hL
    have hLmem : (L.map fun x ↦ rigidLift [x] (f x)).prod ∈
        levelStabilizer (⊤ : Subgroup (TreeAut (Fin p))) 1 :=
      mem_levelStabilizer_one_iff.mpr ⟨Subgroup.mem_top _, ih1⟩
    refine ⟨by simp [firstLevelPerm_mul, firstLevelPerm_rigidLift_singleton, ih1], fun y ↦ ?_⟩
    rw [List.map_cons, List.prod_cons, restrictLetter_mul_of_mem_levelStabilizer_one hLmem, ihs y]
    by_cases hya : y = a
    · subst hya
      rw [restrictLetter_rigidLift_singleton_self]
      simp [haL]
    · rw [restrictLetter_rigidLift_singleton_of_ne hya, one_mul]
      simp [hya]

section GgsBranchingProofs

variable {p : ℕ} [Fact p.Prime]

private lemma rigidSectionSubgroup_ggsGroup_conj_mem {e : Fin (p - 1) → ZMod p} (he : e ≠ 0)
    (x : Fin p) :
    ∀ g ∈ ggsGroup e, ∀ u ∈ rigidSectionSubgroup (ggsGroup e) [x],
      g * u * g⁻¹ ∈ rigidSectionSubgroup (ggsGroup e) [x] := by
  intro g hg u hu
  rw [rigidSectionSubgroup_eq_comap, Subgroup.mem_comap] at hu ⊢
  obtain ⟨h, hh, hres⟩ := restrictLetter_surjective_levelStabilizer_ggsGroup he x g hg
  have hrl : rigidLift [x] u ∈ levelStabilizer (ggsGroup e) 1 :=
    mem_levelStabilizer_one_iff.mpr ⟨hu, firstLevelPerm_rigidLift_singleton x u⟩
  have hhhinv : h⁻¹ ∈ levelStabilizer (ggsGroup e) 1 := (levelStabilizer (ggsGroup e) 1).inv_mem hh
  have heq : h * rigidLift [x] u * h⁻¹ = rigidLift [x] (g * u * g⁻¹) := by
    rw [eq_rigidLift_singleton_iff]
    refine ⟨?_, ?_, fun y hy ↦ ?_⟩
    · simp [firstLevelPerm_mul, firstLevelPerm_inv, (mem_levelStabilizer_one_iff.mp hh).2,
        firstLevelPerm_rigidLift_singleton]
    · rw [restrictLetter_mul_of_mem_levelStabilizer_one hhhinv,
        restrictLetter_mul_of_mem_levelStabilizer_one hrl,
        restrictLetter_inv_of_mem_levelStabilizer_one hh,
        restrictLetter_rigidLift_singleton_self, hres]
    · rw [restrictLetter_mul_of_mem_levelStabilizer_one hhhinv,
        restrictLetter_mul_of_mem_levelStabilizer_one hrl,
        restrictLetter_inv_of_mem_levelStabilizer_one hh,
        restrictLetter_rigidLift_singleton_of_ne hy, mul_one, mul_inv_cancel]
  rw [← heq]
  exact (ggsGroup e).mul_mem ((ggsGroup e).mul_mem hh.1 hu) ((ggsGroup e).inv_mem hh.1)

private lemma conj_rootedCycle_zpow_rigidLift_singleton (k : ℤ) (x : Fin p)
    (u : TreeAut (Fin p)) :
    rootedCycle p ^ k * rigidLift [x] u * (rootedCycle p ^ k)⁻¹ =
      rigidLift [x + (k : Fin p)] u := by
  rw [eq_rigidLift_singleton_iff]
  refine ⟨?_, ?_, fun y hy ↦ ?_⟩
  · simp [firstLevelPerm_mul, firstLevelPerm_inv, firstLevelPerm_rigidLift_singleton]
  · rw [restrictLetter_conj_rootedCycle_zpow, add_sub_cancel_right,
      restrictLetter_rigidLift_singleton_self]
  · rw [restrictLetter_conj_rootedCycle_zpow]
    have hy' : y - (k : Fin p) ≠ x := fun h ↦ hy (eq_add_of_sub_eq h)
    exact restrictLetter_rigidLift_singleton_of_ne hy' u

private lemma branchingProduct_le_levelStabilizer_of_le_rigidSectionSubgroup
    {K : Subgroup (TreeAut (Fin p))} {e : Fin (p - 1) → ZMod p} {x₀ : Fin p}
    (hK : K ≤ rigidSectionSubgroup (ggsGroup e) [x₀]) :
    branchingProduct K ≤ levelStabilizer (ggsGroup e) 1 := by
  have hlift_all : ∀ x : Fin p, ∀ u ∈ K, rigidLift [x] u ∈ levelStabilizer (ggsGroup e) 1 := by
    intro x u hu
    have hu0 : rigidLift [x₀] u ∈ ggsGroup e := by
      have := hK hu
      rwa [rigidSectionSubgroup_eq_comap, Subgroup.mem_comap] at this
    have hx : x₀ + (((x - x₀).val : ℤ) : Fin p) = x := by simp [add_sub_cancel]
    have hmem : rigidLift [x] u ∈ ggsGroup e := by
      have hconj := conj_rootedCycle_zpow_rigidLift_singleton ((x - x₀).val : ℤ) x₀ u
      rw [hx] at hconj
      rw [← hconj]
      exact (ggsGroup e).mul_mem
        ((ggsGroup e).mul_mem ((ggsGroup e).zpow_mem (rootedCycle_mem_ggsGroup e) _) hu0)
        ((ggsGroup e).inv_mem ((ggsGroup e).zpow_mem (rootedCycle_mem_ggsGroup e) _))
    exact mem_levelStabilizer_one_iff.mpr ⟨hmem, firstLevelPerm_rigidLift_singleton x u⟩
  intro g hg
  rw [mem_branchingProduct_iff_firstLevelPerm] at hg
  let P : TreeAut (Fin p) :=
    ((List.finRange p).map fun x : Fin p ↦ rigidLift [x] (g.restrictLetter x)).prod
  have hP_mem : P ∈ levelStabilizer (ggsGroup e) 1 := by
    refine Subgroup.list_prod_mem _ ?_
    intro t ht
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht
    exact hlift_all x (g.restrictLetter x) (hg.2 x)
  obtain ⟨hP1, hPsec⟩ := list_prod_rigidLift_properties g.restrictLetter (List.finRange p)
    (List.nodup_finRange p)
  have hgP : g = P := by
    rw [← wreathMk_firstLevelPerm_restrictLetter g, ← wreathMk_firstLevelPerm_restrictLetter P,
      hg.1, hP1]
    congr 1
    funext y
    rw [hPsec y]
    simp
  rwa [hgP]

private lemma restrictLetter_commutator_ggsConj_left (e : Fin (p - 1) → ZMod p)
    {i j : Fin p} (hij : i ≠ j) :
    ⁅ggsConj e (i.val : ℤ), ggsConj e (j.val : ℤ)⁆.restrictLetter (lastRay p + i) =
      ⁅directedAutomorphism (lastRay p) e,
        rootedCycleZMod (e (cyclicShiftIdx (show lastRay p + i ≠ lastRay p + j from
          fun h ↦ hij (add_left_cancel (a := lastRay p) h))))⁆ := by
  have hne : lastRay p + i ≠ lastRay p + ((j.val : ℤ) : Fin p) := by
    simpa using fun h ↦ hij (add_left_cancel (a := lastRay p) h)
  rw [restrictLetter_commutator_of_mem_levelStabilizer_one (ggsConj_mem_levelStabilizer_one e _)
    (ggsConj_mem_levelStabilizer_one e _)]
  have hi : (ggsConj e (i.val : ℤ)).restrictLetter (lastRay p + i) =
      directedAutomorphism (lastRay p) e := by
    simpa using restrictLetter_ggsConj_self e (i.val : ℤ)
  rw [hi, restrictLetter_ggsConj_of_ne e (j.val : ℤ) hne]
  congr 3
  ext
  simp

private lemma restrictLetter_commutator_ggsConj_right (e : Fin (p - 1) → ZMod p)
    {i j : Fin p} (hij : i ≠ j) :
    ⁅ggsConj e (i.val : ℤ), ggsConj e (j.val : ℤ)⁆.restrictLetter (lastRay p + j) =
      ⁅rootedCycleZMod (e (cyclicShiftIdx (show lastRay p + j ≠ lastRay p + i from
        fun h ↦ hij (add_left_cancel (a := lastRay p) h).symm))),
        directedAutomorphism (lastRay p) e⁆ := by
  have hne : lastRay p + j ≠ lastRay p + ((i.val : ℤ) : Fin p) := by
    simpa using fun h ↦ hij (add_left_cancel (a := lastRay p) h).symm
  rw [restrictLetter_commutator_of_mem_levelStabilizer_one (ggsConj_mem_levelStabilizer_one e _)
    (ggsConj_mem_levelStabilizer_one e _)]
  have hj : (ggsConj e (j.val : ℤ)).restrictLetter (lastRay p + j) =
      directedAutomorphism (lastRay p) e := by
    simpa using restrictLetter_ggsConj_self e (j.val : ℤ)
  rw [hj, restrictLetter_ggsConj_of_ne e (i.val : ℤ) hne]
  congr 3
  ext
  simp

private lemma restrictLetter_commutator_ggsConj_other (e : Fin (p - 1) → ZMod p)
    {i j y : Fin p} (hyi : y ≠ lastRay p + i) (hyj : y ≠ lastRay p + j) :
    ⁅ggsConj e (i.val : ℤ), ggsConj e (j.val : ℤ)⁆.restrictLetter y = 1 := by
  have hni : y ≠ lastRay p + ((i.val : ℤ) : Fin p) := by simpa using hyi
  have hnj : y ≠ lastRay p + ((j.val : ℤ) : Fin p) := by simpa using hyj
  rw [restrictLetter_commutator_of_mem_levelStabilizer_one (ggsConj_mem_levelStabilizer_one e _)
    (ggsConj_mem_levelStabilizer_one e _),
    restrictLetter_ggsConj_of_ne e (i.val : ℤ) hni,
    restrictLetter_ggsConj_of_ne e (j.val : ℤ) hnj]
  simp only [commutatorElement_def]
  rw [← rootedCycleZMod_neg, ← rootedCycleZMod_neg,
    ← rootedCycleZMod_add, ← rootedCycleZMod_add, ← rootedCycleZMod_add]
  have h0 : e (cyclicShiftIdx hni) + e (cyclicShiftIdx hnj) +
      -e (cyclicShiftIdx hni) + -e (cyclicShiftIdx hnj) = 0 := by ring
  rw [h0, rootedCycleZMod_zero]

/-! ### 2. Branching Over $\gamma_3(G)$ ([AG] Lemma 3.2) -/

private lemma lcs_two_le_rigidSectionSubgroup_of_det_ne_zero {e : Fin (p - 1) → ZMod p}
    (he : e ≠ 0) {i j k₁ k₂ : Fin p} (hij : i ≠ j)
    (hk₁i : k₁ ≠ i) (hk₁j : k₁ ≠ j) (hk₂i : k₂ ≠ i) (hk₂j : k₂ ≠ j)
    (hα : e (cyclicShiftIdx (show lastRay p + i ≠ lastRay p + j from
      fun h ↦ hij (add_left_cancel (a := lastRay p) h))) ≠ 0)
    (hdet :
      e (cyclicShiftIdx (show lastRay p + i ≠ lastRay p + k₁ from
        fun h ↦ hk₁i (add_left_cancel (a := lastRay p) h).symm)) *
      e (cyclicShiftIdx (show lastRay p + j ≠ lastRay p + k₂ from
        fun h ↦ hk₂j (add_left_cancel (a := lastRay p) h).symm)) -
      e (cyclicShiftIdx (show lastRay p + j ≠ lastRay p + k₁ from
        fun h ↦ hk₁j (add_left_cancel (a := lastRay p) h).symm)) *
      e (cyclicShiftIdx (show lastRay p + i ≠ lastRay p + k₂ from
        fun h ↦ hk₂i (add_left_cancel (a := lastRay p) h).symm)) ≠ 0) :
    (ggsGroup e).lowerCentralSeries 2 ≤ rigidSectionSubgroup (ggsGroup e) [lastRay p + i] := by
  set xi : Fin p := lastRay p + i
  set xj : Fin p := lastRay p + j
  have hxij : xi ≠ xj := fun h ↦ hij (add_left_cancel (a := lastRay p) h)
  have hxi1 : xi ≠ lastRay p + ((k₁.val : ℤ) : Fin p) := by
    simpa [xi] using fun h ↦ hk₁i (add_left_cancel (a := lastRay p) h).symm
  have hxj1 : xj ≠ lastRay p + ((k₁.val : ℤ) : Fin p) := by
    simpa [xj] using fun h ↦ hk₁j (add_left_cancel (a := lastRay p) h).symm
  have hxi2 : xi ≠ lastRay p + ((k₂.val : ℤ) : Fin p) := by
    simpa [xi] using fun h ↦ hk₂i (add_left_cancel (a := lastRay p) h).symm
  have hxj2 : xj ≠ lastRay p + ((k₂.val : ℤ) : Fin p) := by
    simpa [xj] using fun h ↦ hk₂j (add_left_cancel (a := lastRay p) h).symm
  set a₁ : ZMod p := e (cyclicShiftIdx hxi1)
  set b₁ : ZMod p := e (cyclicShiftIdx hxj1)
  set a₂ : ZMod p := e (cyclicShiftIdx hxi2)
  set b₂ : ZMod p := e (cyclicShiftIdx hxj2)
  have hdet' : a₁ * b₂ - b₁ * a₂ ≠ 0 := by
    have ha₁ : a₁ = e (cyclicShiftIdx (show lastRay p + i ≠ lastRay p + k₁ from
        fun h ↦ hk₁i (add_left_cancel (a := lastRay p) h).symm)) := by
      dsimp [a₁]; congr 2; ext; simp
    have hb₁ : b₁ = e (cyclicShiftIdx (show lastRay p + j ≠ lastRay p + k₁ from
        fun h ↦ hk₁j (add_left_cancel (a := lastRay p) h).symm)) := by
      dsimp [b₁]; congr 2; ext; simp
    have ha₂ : a₂ = e (cyclicShiftIdx (show lastRay p + i ≠ lastRay p + k₂ from
        fun h ↦ hk₂i (add_left_cancel (a := lastRay p) h).symm)) := by
      dsimp [a₂]; congr 2; ext; simp
    have hb₂ : b₂ = e (cyclicShiftIdx (show lastRay p + j ≠ lastRay p + k₂ from
        fun h ↦ hk₂j (add_left_cancel (a := lastRay p) h).symm)) := by
      dsimp [b₂]; congr 2; ext; simp
    rwa [ha₁, hb₁, ha₂, hb₂]
  set D : ZMod p := a₁ * b₂ - b₁ * a₂
  have hw : ∀ u v : ZMod p, ∃ w ∈ levelStabilizer (ggsGroup e) 1,
      w.restrictLetter xi = rootedCycleZMod u ∧ w.restrictLetter xj = rootedCycleZMod v := by
    intro u v
    let l₁ : ZMod p := D⁻¹ * (b₂ * u - a₂ * v)
    let l₂ : ZMod p := D⁻¹ * (-(b₁ * u) + a₁ * v)
    let h₁ := ggsConj e (k₁.val : ℤ)
    let h₂ := ggsConj e (k₂.val : ℤ)
    have hh₁ : h₁ ∈ levelStabilizer (ggsGroup e) 1 := ggsConj_mem_levelStabilizer_one e _
    have hh₂ : h₂ ∈ levelStabilizer (ggsGroup e) 1 := ggsConj_mem_levelStabilizer_one e _
    refine ⟨h₁ ^ l₁.val * h₂ ^ l₂.val,
      (levelStabilizer (ggsGroup e) 1).mul_mem ((levelStabilizer (ggsGroup e) 1).pow_mem hh₁ _)
        ((levelStabilizer (ggsGroup e) 1).pow_mem hh₂ _), ?_, ?_⟩
    · rw [restrictLetter_mul_of_mem_levelStabilizer_one
        ((levelStabilizer (ggsGroup e) 1).pow_mem hh₂ _),
        restrictLetter_pow_of_mem_levelStabilizer_one hh₁,
        restrictLetter_pow_of_mem_levelStabilizer_one hh₂,
        restrictLetter_ggsConj_of_ne e _ hxi1, restrictLetter_ggsConj_of_ne e _ hxi2,
        rootedCycleZMod_pow, rootedCycleZMod_pow, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ← rootedCycleZMod_add]
      congr 1
      have hlin : l₁ * a₁ + l₂ * a₂ = D⁻¹ * (D * u) := by
        simp only [l₁, l₂, D]; ring
      rw [hlin, inv_mul_cancel_left₀ hdet']
    · rw [restrictLetter_mul_of_mem_levelStabilizer_one
        ((levelStabilizer (ggsGroup e) 1).pow_mem hh₂ _),
        restrictLetter_pow_of_mem_levelStabilizer_one hh₁,
        restrictLetter_pow_of_mem_levelStabilizer_one hh₂,
        restrictLetter_ggsConj_of_ne e _ hxj1, restrictLetter_ggsConj_of_ne e _ hxj2,
        rootedCycleZMod_pow, rootedCycleZMod_pow, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
        ← rootedCycleZMod_add]
      congr 1
      have hlin : l₁ * b₁ + l₂ * b₂ = D⁻¹ * (D * v) := by
        simp only [l₁, l₂, D]; ring
      rw [hlin, inv_mul_cancel_left₀ hdet']
  obtain ⟨z₁, hz₁, hz₁i, hz₁j⟩ := hw 1 0
  rw [rootedCycleZMod_one] at hz₁i
  rw [rootedCycleZMod_zero] at hz₁j
  have hxji : xj ≠ lastRay p + ((i.val : ℤ) : Fin p) := by
    simpa [xj] using show j ≠ i from hij.symm
  let β : ZMod p := e (cyclicShiftIdx hxji)
  obtain ⟨w₂, hw₂, hw₂i, hw₂j⟩ := hw 0 (-β)
  let z₂ : TreeAut (Fin p) := ggsConj e (i.val : ℤ) * w₂
  have hz₂ : z₂ ∈ levelStabilizer (ggsGroup e) 1 :=
    (levelStabilizer (ggsGroup e) 1).mul_mem (ggsConj_mem_levelStabilizer_one e _) hw₂
  have hz₂i : z₂.restrictLetter xi = directedAutomorphism (lastRay p) e := by
    rw [restrictLetter_mul_of_mem_levelStabilizer_one hw₂, hw₂i, rootedCycleZMod_zero, mul_one]
    simpa [xi] using restrictLetter_ggsConj_self e (i.val : ℤ)
  have hz₂j : z₂.restrictLetter xj = 1 := by
    rw [restrictLetter_mul_of_mem_levelStabilizer_one hw₂,
      restrictLetter_ggsConj_of_ne e _ hxji, hw₂j, ← rootedCycleZMod_add,
      add_neg_cancel, rootedCycleZMod_zero]
  let U : TreeAut (Fin p) := ⁅ggsConj e (i.val : ℤ), ggsConj e (j.val : ℤ)⁆
  have hU : U ∈ levelStabilizer (ggsGroup e) 1 := by
    have h1 := ggsConj_mem_levelStabilizer_one e (i.val : ℤ)
    have h2 := ggsConj_mem_levelStabilizer_one e (j.val : ℤ)
    dsimp only [U]
    rw [commutatorElement_def]
    exact (levelStabilizer (ggsGroup e) 1).mul_mem
      ((levelStabilizer (ggsGroup e) 1).mul_mem
        ((levelStabilizer (ggsGroup e) 1).mul_mem h1 h2)
        ((levelStabilizer (ggsGroup e) 1).inv_mem h1))
      ((levelStabilizer (ggsGroup e) 1).inv_mem h2)
  set α : ZMod p := e (cyclicShiftIdx (show lastRay p + i ≠ lastRay p + j from
    fun h ↦ hij (add_left_cancel (a := lastRay p) h)))
  have hlift : ∀ z ∈ levelStabilizer (ggsGroup e) 1, z.restrictLetter xj = 1 →
      ⁅⁅directedAutomorphism (lastRay p) e, rootedCycleZMod α⁆, z.restrictLetter xi⁆ ∈
        rigidSectionSubgroup (ggsGroup e) [xi] := by
    intro z hz hzj
    rw [rigidSectionSubgroup_eq_comap, Subgroup.mem_comap]
    have hcomm_mem : ⁅U, z⁆ ∈ ggsGroup e := by
      rw [commutatorElement_def]
      exact (ggsGroup e).mul_mem
        ((ggsGroup e).mul_mem ((ggsGroup e).mul_mem hU.1 hz.1) ((ggsGroup e).inv_mem hU.1))
        ((ggsGroup e).inv_mem hz.1)
    have heq : ⁅U, z⁆ =
        rigidLift [xi] ⁅⁅directedAutomorphism (lastRay p) e, rootedCycleZMod α⁆,
          z.restrictLetter xi⁆ := by
      rw [eq_rigidLift_singleton_iff]
      refine ⟨?_, ?_, fun y hy ↦ ?_⟩
      · simp [commutatorElement_def, firstLevelPerm_mul, firstLevelPerm_inv,
          (mem_levelStabilizer_one_iff.mp hU).2, (mem_levelStabilizer_one_iff.mp hz).2]
      · rw [restrictLetter_commutator_of_mem_levelStabilizer_one hU hz,
          restrictLetter_commutator_ggsConj_left e hij]
      · rw [restrictLetter_commutator_of_mem_levelStabilizer_one hU hz]
        by_cases hyj : y = xj
        · subst hyj; rw [hzj, commutatorElement_one_right]
        · rw [restrictLetter_commutator_ggsConj_other e hy hyj, commutatorElement_one_left]
    rwa [← heq]
  exact lowerCentralSeries_two_ggsGroup_le_of_normal
    (rigidSectionSubgroup_ggsGroup_conj_mem he xi) hα
    (hz₁i ▸ hlift z₁ hz₁ hz₁j) (hz₂i ▸ hlift z₂ hz₂ hz₂j)

private lemma lcs_two_le_rigidSectionSubgroup_of_last_eq_zero {e : Fin (p - 1) → ZMod p}
    (he0 : e ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩ = 1)
    (helast : e ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩ = 0) :
    (ggsGroup e).lowerCentralSeries 2 ≤ rigidSectionSubgroup (ggsGroup e) [0] := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have he : e ≠ 0 := fun h ↦ by
    have := congrFun h ⟨0, by omega⟩
    rw [he0, Pi.zero_apply] at this
    exact one_ne_zero this
  have h10 : (1 : Fin p) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hv
    omega
  have hx1 : lastRay p + (1 : Fin p) = 0 := lastRay_add_one p
  let U : TreeAut (Fin p) := ⁅ggsConj e ((1 : Fin p).val : ℤ), ggsConj e ((0 : Fin p).val : ℤ)⁆
  have hU_mem : U⁻¹ ∈ ggsGroup e := by
    apply (ggsGroup e).inv_mem
    dsimp only [U]
    rw [commutatorElement_def]
    exact (ggsGroup e).mul_mem
      ((ggsGroup e).mul_mem
        ((ggsGroup e).mul_mem (ggsConj_mem_ggsGroup e _) (ggsConj_mem_ggsGroup e _))
        ((ggsGroup e).inv_mem (ggsConj_mem_ggsGroup e _)))
      ((ggsGroup e).inv_mem (ggsConj_mem_ggsGroup e _))
  have hU_st : U ∈ levelStabilizer (ggsGroup e) 1 := by
    have h1 := ggsConj_mem_levelStabilizer_one e ((1 : Fin p).val : ℤ)
    have h0 := ggsConj_mem_levelStabilizer_one e ((0 : Fin p).val : ℤ)
    dsimp only [U]
    rw [commutatorElement_def]
    exact (levelStabilizer (ggsGroup e) 1).mul_mem
      ((levelStabilizer (ggsGroup e) 1).mul_mem
        ((levelStabilizer (ggsGroup e) 1).mul_mem h1 h0)
        ((levelStabilizer (ggsGroup e) 1).inv_mem h1))
      ((levelStabilizer (ggsGroup e) 1).inv_mem h0)
  have hidx0 : cyclicShiftIdx (show lastRay p + (1 : Fin p) ≠ lastRay p + 0 from
      fun h ↦ h10 (add_left_cancel (a := lastRay p) h)) = ⟨0, by omega⟩ := by
    ext
    rw [val_cyclicShiftIdx, add_sub_add_left_eq_sub, sub_zero, Fin.val_one',
      Nat.mod_eq_of_lt (by omega)]
  have hidx_last : cyclicShiftIdx (show lastRay p + 0 ≠ lastRay p + (1 : Fin p) from
      fun h ↦ h10 (add_left_cancel (a := lastRay p) h).symm) = ⟨p - 2, by omega⟩ := by
    ext
    rw [val_cyclicShiftIdx, add_sub_add_left_eq_sub, zero_sub, ← lastRay_eq_neg_one, val_lastRay]
    dsimp
    omega
  have hU_eq : U⁻¹ = rigidLift [0] ⁅rootedCycleZMod (1 : ZMod p),
      directedAutomorphism (lastRay p) e⁆ := by
    rw [eq_rigidLift_singleton_iff]
    refine ⟨?_, ?_, fun y hy ↦ ?_⟩
    · simp [firstLevelPerm_inv, (mem_levelStabilizer_one_iff.mp hU_st).2]
    · rw [restrictLetter_inv_of_mem_levelStabilizer_one hU_st, ← hx1,
        restrictLetter_commutator_ggsConj_left e h10, hidx0, he0]
      simp only [commutatorElement_def]
      group
    · rw [restrictLetter_inv_of_mem_levelStabilizer_one hU_st]
      by_cases hyl : y = lastRay p + 0
      · rw [hyl, restrictLetter_commutator_ggsConj_right e h10, hidx_last, helast,
          rootedCycleZMod_zero, commutatorElement_one_left, inv_one]
      · have hy1 : y ≠ lastRay p + (1 : Fin p) := by rwa [hx1]
        rw [restrictLetter_commutator_ggsConj_other e hy1 hyl, inv_one]
  have hlcs1 : (ggsGroup e).lowerCentralSeries 1 ≤ rigidSectionSubgroup (ggsGroup e) [0] :=
    lowerCentralSeries_one_ggsGroup_le_of_normal
      (rigidSectionSubgroup_ggsGroup_conj_mem he 0) one_ne_zero
      (by rw [rigidSectionSubgroup_eq_comap, Subgroup.mem_comap, ← hU_eq]; exact hU_mem)
  exact (Subgroup.lowerCentralSeries_antitone (ggsGroup e) (show (1 : ℕ) ≤ 2 by omega)).trans hlcs1

private lemma branchingProduct_lcs_two_le_of_eq_three {e : Fin (3 - 1) → ZMod 3}
    (he0 : e ⟨0, by omega⟩ = 1) (hnc : ¬ IsConstantVec e) :
    branchingProduct ((ggsGroup e).lowerCentralSeries 2) ≤ levelStabilizer (ggsGroup e) 1 := by
  have he : e ≠ 0 := ne_zero_of_not_isConstantVec hnc
  have hne1 : e ⟨1, by omega⟩ ≠ 1 := by
    intro h1
    apply hnc
    intro i j
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    have hi2 : i = 0 ∨ i = 1 := by omega
    have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl
    · rfl
    · exact he0.trans h1.symm
    · exact h1.trans he0.symm
    · rfl
  have hcases : e ⟨1, by omega⟩ = 0 ∨ e ⟨1, by omega⟩ = 1 ∨ e ⟨1, by omega⟩ = 2 := by
    generalize e ⟨1, by omega⟩ = v
    fin_cases v
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  rcases hcases with hval | hval | hval
  · exact branchingProduct_le_levelStabilizer_of_le_rigidSectionSubgroup
      (lcs_two_le_rigidSectionSubgroup_of_last_eq_zero he0 hval)
  · exact absurd hval hne1
  · let c₀ := ggsConj e 0
    let c₁ := ggsConj e 1
    let c₂ := ggsConj e 2
    have hc₀ : c₀ ∈ levelStabilizer (ggsGroup e) 1 := ggsConj_mem_levelStabilizer_one e 0
    have hc₁ : c₁ ∈ levelStabilizer (ggsGroup e) 1 := ggsConj_mem_levelStabilizer_one e 1
    have hc₂ : c₂ ∈ levelStabilizer (ggsGroup e) 1 := ggsConj_mem_levelStabilizer_one e 2
    let u : TreeAut (Fin 3) := c₀⁻¹ * c₂ * c₁ * c₀ * c₂⁻¹ * c₁⁻¹
    have hu_mem : u ∈ ggsGroup e :=
      (ggsGroup e).mul_mem ((ggsGroup e).mul_mem ((ggsGroup e).mul_mem
        ((ggsGroup e).mul_mem ((ggsGroup e).mul_mem ((ggsGroup e).inv_mem hc₀.1) hc₂.1) hc₁.1)
        hc₀.1) ((ggsGroup e).inv_mem hc₂.1)) ((ggsGroup e).inv_mem hc₁.1)
    have hc0_0 : c₀.restrictLetter 0 = rootedCycle 3 := by
      have hne : (0 : Fin 3) ≠ lastRay 3 + ((0 : ℤ) : Fin 3) := by decide
      rw [restrictLetter_ggsConj_of_ne e 0 hne]
      have hidx : cyclicShiftIdx hne = ⟨0, by omega⟩ := by ext; rw [val_cyclicShiftIdx]; decide
      rw [hidx, he0, rootedCycleZMod_one]
    have hc0_1 : c₀.restrictLetter 1 = (rootedCycle 3)⁻¹ := by
      have hne : (1 : Fin 3) ≠ lastRay 3 + ((0 : ℤ) : Fin 3) := by decide
      rw [restrictLetter_ggsConj_of_ne e 0 hne]
      have hidx : cyclicShiftIdx hne = ⟨1, by omega⟩ := by ext; rw [val_cyclicShiftIdx]; decide
      rw [hidx, hval, show (2 : ZMod 3) = -1 by decide, rootedCycleZMod_neg, rootedCycleZMod_one]
    have hc0_2 : c₀.restrictLetter 2 = directedAutomorphism (lastRay 3) e := by
      have h := restrictLetter_ggsConj_self e 0
      rwa [show lastRay 3 + ((0 : ℤ) : Fin 3) = 2 from rfl] at h
    have hc1_0 : c₁.restrictLetter 0 = directedAutomorphism (lastRay 3) e := by
      simpa using restrictLetter_ggsConj_self e 1
    have hc1_1 : c₁.restrictLetter 1 = rootedCycle 3 := by
      have hne : (1 : Fin 3) ≠ lastRay 3 + ((1 : ℤ) : Fin 3) := by decide
      rw [restrictLetter_ggsConj_of_ne e 1 hne]
      have hidx : cyclicShiftIdx hne = ⟨0, by omega⟩ := by ext; rw [val_cyclicShiftIdx]; decide
      rw [hidx, he0, rootedCycleZMod_one]
    have hc1_2 : c₁.restrictLetter 2 = (rootedCycle 3)⁻¹ := by
      have hne : (2 : Fin 3) ≠ lastRay 3 + ((1 : ℤ) : Fin 3) := by decide
      rw [restrictLetter_ggsConj_of_ne e 1 hne]
      have hidx : cyclicShiftIdx hne = ⟨1, by omega⟩ := by ext; rw [val_cyclicShiftIdx]; decide
      rw [hidx, hval, show (2 : ZMod 3) = -1 by decide, rootedCycleZMod_neg, rootedCycleZMod_one]
    have hc2_0 : c₂.restrictLetter 0 = (rootedCycle 3)⁻¹ := by
      have hne : (0 : Fin 3) ≠ lastRay 3 + ((2 : ℤ) : Fin 3) := by decide
      rw [restrictLetter_ggsConj_of_ne e 2 hne]
      have hidx : cyclicShiftIdx hne = ⟨1, by omega⟩ := by ext; rw [val_cyclicShiftIdx]; decide
      rw [hidx, hval, show (2 : ZMod 3) = -1 by decide, rootedCycleZMod_neg, rootedCycleZMod_one]
    have hc2_1 : c₂.restrictLetter 1 = directedAutomorphism (lastRay 3) e := by
      have h := restrictLetter_ggsConj_self e 2
      rwa [show lastRay 3 + ((2 : ℤ) : Fin 3) = 1 from rfl] at h
    have hc2_2 : c₂.restrictLetter 2 = rootedCycle 3 := by
      have hne : (2 : Fin 3) ≠ lastRay 3 + ((2 : ℤ) : Fin 3) := by decide
      rw [restrictLetter_ggsConj_of_ne e 2 hne]
      have hidx : cyclicShiftIdx hne = ⟨0, by omega⟩ := by ext; rw [val_cyclicShiftIdx]; decide
      rw [hidx, he0, rootedCycleZMod_one]
    have hmul_res : ∀ x : Fin 3, u.restrictLetter x =
        (c₀.restrictLetter x)⁻¹ * c₂.restrictLetter x * c₁.restrictLetter x *
          c₀.restrictLetter x * (c₂.restrictLetter x)⁻¹ * (c₁.restrictLetter x)⁻¹ := fun x ↦ by
      have h0i := (levelStabilizer (ggsGroup e) 1).inv_mem hc₀
      have h1i := (levelStabilizer (ggsGroup e) 1).inv_mem hc₁
      have h2i := (levelStabilizer (ggsGroup e) 1).inv_mem hc₂
      simp only [u]
      rw [restrictLetter_mul_of_mem_levelStabilizer_one h1i,
        restrictLetter_mul_of_mem_levelStabilizer_one h2i,
        restrictLetter_mul_of_mem_levelStabilizer_one hc₀,
        restrictLetter_mul_of_mem_levelStabilizer_one hc₁,
        restrictLetter_mul_of_mem_levelStabilizer_one hc₂,
        restrictLetter_inv_of_mem_levelStabilizer_one hc₀,
        restrictLetter_inv_of_mem_levelStabilizer_one hc₁,
        restrictLetter_inv_of_mem_levelStabilizer_one hc₂]
    have ha3 : rootedCycle 3 * rootedCycle 3 = (rootedCycle 3)⁻¹ := by
      have h := rootedCycle_pow_self (p := 3)
      rw [pow_succ, pow_two] at h
      exact eq_inv_of_mul_eq_one_left h
    have ha3' : (rootedCycle 3)⁻¹ * (rootedCycle 3)⁻¹ = rootedCycle 3 := by
      rw [← mul_inv_rev, ha3, inv_inv]
    have hu_eq : u = rigidLift [0] ⁅rootedCycleZMod (1 : ZMod 3),
        directedAutomorphism (lastRay 3) e⁆ := by
      rw [eq_rigidLift_singleton_iff]
      refine ⟨?_, ?_, fun y hy ↦ ?_⟩
      · simp [u, firstLevelPerm_mul, firstLevelPerm_inv, (mem_levelStabilizer_one_iff.mp hc₀).2,
          (mem_levelStabilizer_one_iff.mp hc₁).2, (mem_levelStabilizer_one_iff.mp hc₂).2]
      · rw [hmul_res 0, hc0_0, hc1_0, hc2_0, ha3', rootedCycleZMod_one, commutatorElement_def]
        simp only [inv_inv]
        rw [mul_assoc (rootedCycle 3 * directedAutomorphism (lastRay 3) e) (rootedCycle 3)
          (rootedCycle 3), ha3]
      · rcases y with ⟨y, hy_lt⟩
        interval_cases y
        · exact absurd rfl hy
        · change u.restrictLetter 1 = 1
          rw [hmul_res 1, hc0_1, hc1_1, hc2_1]; group
        · change u.restrictLetter 2 = 1
          rw [hmul_res 2, hc0_2, hc1_2, hc2_2]; group
    have hlcs1 : (ggsGroup e).lowerCentralSeries 1 ≤ rigidSectionSubgroup (ggsGroup e) [0] :=
      lowerCentralSeries_one_ggsGroup_le_of_normal
        (rigidSectionSubgroup_ggsGroup_conj_mem he 0) one_ne_zero
        (by rw [rigidSectionSubgroup_eq_comap, Subgroup.mem_comap, ← hu_eq]; exact hu_mem)
    exact branchingProduct_le_levelStabilizer_of_le_rigidSectionSubgroup
      ((Subgroup.lowerCentralSeries_antitone (ggsGroup e) (show (1 : ℕ) ≤ 2 by omega)).trans hlcs1)

private lemma branchingProduct_lcs_two_le_of_first_eq_one {e : Fin (p - 1) → ZMod p}
    (he0 : e ⟨0, Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt⟩ = 1)
    (hnc : ¬ IsConstantVec e) :
    branchingProduct ((ggsGroup e).lowerCentralSeries 2) ≤ levelStabilizer (ggsGroup e) 1 := by
  have he : e ≠ 0 := ne_zero_of_not_isConstantVec hnc
  have hp3 : 3 ≤ p := three_le_of_not_isConstantVec hnc
  by_cases hp_eq3 : p = 3
  · subst hp_eq3
    exact branchingProduct_lcs_two_le_of_eq_three he0 hnc
  have hp5 : 5 ≤ p := by
    have hprime : p.Prime := Fact.out
    by_contra hlt
    have hp4 : p = 4 := by omega
    rw [hp4] at hprime
    exact absurd hprime (by decide)
  by_cases hlast : e ⟨p - 2, by omega⟩ = 0
  · exact branchingProduct_le_levelStabilizer_of_le_rigidSectionSubgroup
      (lcs_two_le_rigidSectionSubgroup_of_last_eq_zero he0 hlast)
  by_cases hdet : ∃ (t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁ ∧ t₁ ≤ p - 2) (ht₂ : 1 ≤ t₂ ∧ t₂ ≤ p - 2),
      e ⟨t₁, by omega⟩ * e ⟨t₂ - 1, by omega⟩ - e ⟨t₁ - 1, by omega⟩ * e ⟨t₂, by omega⟩ ≠ 0
  · obtain ⟨t₁, t₂, ht₁, ht₂, hdet_ne⟩ := hdet
    let i : Fin p := 1
    let j : Fin p := 0
    let k₁ : Fin p := ⟨p - t₁, by omega⟩
    let k₂ : Fin p := ⟨p - t₂, by omega⟩
    have hij : i ≠ j := by
      intro h; have hv := congrArg Fin.val h
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega), Fin.val_zero] at hv; omega
    have hk₁i : k₁ ≠ i := by
      intro h; have hv := congrArg Fin.val h
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at hv; dsimp [k₁] at hv; omega
    have hk₁j : k₁ ≠ j := by
      intro h; have hv := congrArg Fin.val h; dsimp [k₁, j] at hv; omega
    have hk₂i : k₂ ≠ i := by
      intro h; have hv := congrArg Fin.val h
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)] at hv; dsimp [k₂] at hv; omega
    have hk₂j : k₂ ≠ j := by
      intro h; have hv := congrArg Fin.val h; dsimp [k₂, j] at hv; omega
    have hα_idx : cyclicShiftIdx (show lastRay p + i ≠ lastRay p + j from
        fun h ↦ hij (add_left_cancel (a := lastRay p) h)) = ⟨0, by omega⟩ := by
      ext; rw [val_cyclicShiftIdx, add_sub_add_left_eq_sub, sub_zero, Fin.val_one',
        Nat.mod_eq_of_lt (by omega)]
    have hidx_i : ∀ (t : ℕ) (ht : 1 ≤ t ∧ t ≤ p - 2) (hki : (⟨p - t, by omega⟩ : Fin p) ≠ i),
        cyclicShiftIdx (show lastRay p + i ≠ lastRay p + ⟨p - t, by omega⟩ from
          fun h ↦ hki (add_left_cancel (a := lastRay p) h).symm) = ⟨t, by omega⟩ := by
      intro t ht hki
      have hsub : i - (⟨p - t, by omega⟩ : Fin p) = ⟨t + 1, by omega⟩ := by
        refine (eq_sub_of_add_eq ?_).symm
        ext
        rw [Fin.val_add, Fin.val_one']
        dsimp
        rw [show t + 1 + (p - t) = 1 + p by omega, Nat.add_mod_right]
      ext
      rw [val_cyclicShiftIdx, add_sub_add_left_eq_sub, hsub]
      dsimp
    have hidx_j : ∀ (t : ℕ) (ht : 1 ≤ t ∧ t ≤ p - 2) (hkj : (⟨p - t, by omega⟩ : Fin p) ≠ j),
        cyclicShiftIdx (show lastRay p + j ≠ lastRay p + ⟨p - t, by omega⟩ from
          fun h ↦ hkj (add_left_cancel (a := lastRay p) h).symm) = ⟨t - 1, by omega⟩ := by
      intro t ht hkj
      have hsub : j - (⟨p - t, by omega⟩ : Fin p) = ⟨t, by omega⟩ := by
        refine (eq_sub_of_add_eq ?_).symm
        ext
        rw [Fin.val_add, Fin.val_zero]
        dsimp
        rw [show t + (p - t) = p by omega, Nat.mod_self]
      ext
      rw [val_cyclicShiftIdx, add_sub_add_left_eq_sub, hsub]
    refine branchingProduct_le_levelStabilizer_of_le_rigidSectionSubgroup
      (lcs_two_le_rigidSectionSubgroup_of_det_ne_zero he hij hk₁i hk₁j hk₂i hk₂j ?_ ?_)
    · rw [hα_idx, he0]; exact one_ne_zero
    · rw [hidx_i t₁ ht₁ hk₁i, hidx_j t₂ ht₂ hk₂j, hidx_j t₁ ht₁ hk₁j, hidx_i t₂ ht₂ hk₂i]
      exact hdet_ne
  · push Not at hdet
    let r : ZMod p := e ⟨1, by omega⟩
    have hgeom : ∀ (t : ℕ) (ht : t < p - 1), e ⟨t, ht⟩ = r ^ t := by
      intro t
      induction t with
      | zero => intro _; rw [pow_zero]; exact he0
      | succ t ih =>
        intro ht
        have hrel := hdet (t + 1) 1 ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        have heq : e ⟨t + 1, ht⟩ * e ⟨0, by omega⟩ = e ⟨t, by omega⟩ * e ⟨1, by omega⟩ :=
          sub_eq_zero.mp hrel
        rw [he0, mul_one, ih (by omega)] at heq
        change e ⟨t + 1, ht⟩ = r ^ t * r at heq
        rwa [← pow_succ] at heq
    have hr0 : r ≠ 0 := by
      intro h0
      have := hgeom (p - 2) (by omega)
      rw [h0, zero_pow (by omega)] at this
      exact hlast this
    have hr1 : r ≠ 1 := by
      intro h1
      apply hnc
      intro a b
      rw [hgeom a.val a.isLt, hgeom b.val b.isLt, h1, one_pow, one_pow]
    let i : Fin p := ⟨2, by omega⟩
    let j : Fin p := 0
    let k₁ : Fin p := ⟨1, by omega⟩
    let k₂ : Fin p := ⟨3, by omega⟩
    have hij : i ≠ j := by intro h; have := congrArg Fin.val h; dsimp [i, j] at this; omega
    have hk₁i : k₁ ≠ i := by intro h; have := congrArg Fin.val h; dsimp [k₁, i] at this; omega
    have hk₁j : k₁ ≠ j := by intro h; have := congrArg Fin.val h; dsimp [k₁, j] at this; omega
    have hk₂i : k₂ ≠ i := by intro h; have := congrArg Fin.val h; dsimp [k₂, i] at this; omega
    have hk₂j : k₂ ≠ j := by intro h; have := congrArg Fin.val h; dsimp [k₂, j] at this; omega
    have hsub_val : ∀ a b : Fin p,
        (a - b).val = if b.val ≤ a.val then a.val - b.val else p + a.val - b.val := by
      intro a b
      rw [Fin.val_sub]
      have ha : a.val < p := a.isLt
      have hb : b.val < p := b.isLt
      split_ifs with hle
      · rw [show p - b.val + a.val = (a.val - b.val) + p by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · rw [show p - b.val + a.val = p + a.val - b.val by omega, Nat.mod_eq_of_lt (by omega)]
    have hα_idx : cyclicShiftIdx (show lastRay p + i ≠ lastRay p + j from
        fun h ↦ hij (add_left_cancel (a := lastRay p) h)) = ⟨1, by omega⟩ := by
      ext; rw [val_cyclicShiftIdx, add_sub_add_left_eq_sub, hsub_val i j]
      dsimp [i, j]
    have ha₁_idx : cyclicShiftIdx (show lastRay p + i ≠ lastRay p + k₁ from
        fun h ↦ hk₁i (add_left_cancel (a := lastRay p) h).symm) = ⟨0, by omega⟩ := by
      ext; rw [val_cyclicShiftIdx, add_sub_add_left_eq_sub, hsub_val i k₁]
      dsimp [i, k₁]
    have hb₁_idx : cyclicShiftIdx (show lastRay p + j ≠ lastRay p + k₁ from
        fun h ↦ hk₁j (add_left_cancel (a := lastRay p) h).symm) = ⟨p - 2, by omega⟩ := by
      ext; rw [val_cyclicShiftIdx, add_sub_add_left_eq_sub, hsub_val j k₁]
      dsimp [j, k₁]; omega
    have ha₂_idx : cyclicShiftIdx (show lastRay p + i ≠ lastRay p + k₂ from
        fun h ↦ hk₂i (add_left_cancel (a := lastRay p) h).symm) = ⟨p - 2, by omega⟩ := by
      ext; rw [val_cyclicShiftIdx, add_sub_add_left_eq_sub, hsub_val i k₂]
      dsimp [i, k₂]; omega
    have hb₂_idx : cyclicShiftIdx (show lastRay p + j ≠ lastRay p + k₂ from
        fun h ↦ hk₂j (add_left_cancel (a := lastRay p) h).symm) = ⟨p - 4, by omega⟩ := by
      ext; rw [val_cyclicShiftIdx, add_sub_add_left_eq_sub, hsub_val j k₂]
      dsimp [j, k₂]; omega
    refine branchingProduct_le_levelStabilizer_of_le_rigidSectionSubgroup
      (lcs_two_le_rigidSectionSubgroup_of_det_ne_zero he hij hk₁i hk₁j hk₂i hk₂j ?_ ?_)
    · rw [hα_idx]; exact hr0
    · rw [ha₁_idx, hb₂_idx, hb₁_idx, ha₂_idx, hgeom 0 (by omega), hgeom (p - 4) (by omega),
        hgeom (p - 2) (by omega)]
      have hfermat : r ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr0
      have hexp : r ^ (p - 2) * r ^ (p - 2) = r ^ (p - 4) * r := by
        rw [← pow_add, show (p - 2) + (p - 2) = (p - 1) + ((p - 4) + 1) by omega,
          pow_add, hfermat, one_mul, pow_succ]
      rw [pow_zero, one_mul, hexp, show r ^ (p - 4) - r ^ (p - 4) * r =
        r ^ (p - 4) * (1 - r) by ring]
      exact mul_ne_zero (pow_ne_zero _ hr0) (sub_ne_zero.mpr hr1.symm)

/-- Branching over $\gamma_3(G)$ for non-constant GGS-groups: whenever $e \in (\mathbb{F}_p)^{p-1}$
is not constant, $\gamma_3(G) \times \dots \times \gamma_3(G) \le \psi(\mathrm{St}_G(1))$. -/
theorem branchingProduct_lowerCentralSeries_two_le_ggsGroup {e : Fin (p - 1) → ZMod p}
    (hnc : ¬ IsConstantVec e) :
    branchingProduct ((ggsGroup e).lowerCentralSeries 2) ≤ levelStabilizer (ggsGroup e) 1 := by
  have he : e ≠ 0 := ne_zero_of_not_isConstantVec hnc
  obtain ⟨τ, e', he'0, hconj, -, hconst_iff, -⟩ := exists_mapList_conj_ggsGroup_first_eq_one he
  have hnc' : ¬ IsConstantVec e' := fun hc ↦ hnc (hconst_iff.mpr hc)
  have hbp' : branchingProduct ((ggsGroup e').lowerCentralSeries 2) ≤
      levelStabilizer (ggsGroup e') 1 :=
    branchingProduct_lcs_two_le_of_first_eq_one he'0 hnc'
  let φ : TreeAut (Fin p) →* TreeAut (Fin p) := (MulAut.conj (mapList τ)).toMonoidHom
  have hmap_le : (branchingProduct ((ggsGroup e).lowerCentralSeries 2)).map φ ≤
      (levelStabilizer (ggsGroup e) 1).map φ := by
    rw [map_conj_mapList_branchingProduct, Subgroup.map_lowerCentralSeries, hconj,
      ← levelStabilizer_map_conj, hconj]
    exact hbp'
  intro g hg
  have hmem : φ g ∈ (levelStabilizer (ggsGroup e) 1).map φ :=
    hmap_le (Subgroup.mem_map_of_mem φ hg)
  obtain ⟨h, hh, hEq⟩ := hmem
  have hgh : h = g := (MulAut.conj (mapList τ)).injective hEq
  rwa [← hgh]

/-! ### 3. Branching Over $\gamma_2(G)$ ([AG] Lemma 3.4) -/

private lemma ggsLcsTwoMk_commutator_rootedCycleZMod_directedAutomorphism
    (e : Fin (p - 1) → ZMod p) (γ : ZMod p) :
    ggsLcsTwoMk e
        ⁅(⟨rootedCycleZMod γ, rootedCycleZMod_mem_ggsGroup e γ⟩ : ggsGroup e),
          ⟨directedAutomorphism (lastRay p) e,
            directedAutomorphism_lastRay_mem_ggsGroup e⟩⁆ =
      (ggsLcsTwoMk e
        ⁅(⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩ : ggsGroup e),
          ⟨directedAutomorphism (lastRay p) e,
            directedAutomorphism_lastRay_mem_ggsGroup e⟩⁆) ^ (γ.val : ℤ) := by
  let aG : ggsGroup e := ⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩
  let cG : ggsGroup e :=
    ⟨directedAutomorphism (lastRay p) e, directedAutomorphism_lastRay_mem_ggsGroup e⟩
  let aγG : ggsGroup e := ⟨rootedCycleZMod γ, rootedCycleZMod_mem_ggsGroup e γ⟩
  have haγ : aγG = aG ^ γ.val := Subtype.ext (rootedCycleZMod_def γ)
  change ggsLcsTwoMk e ⁅aγG, cG⁆ = _
  rw [haγ, map_commutatorElement, map_pow, ← zpow_natCast]
  apply commutatorElement_zpow_left_of_mem_center
  · rw [← map_commutatorElement]
    exact ggsLcsTwoMk_commutator_mem_center aG cG
  · rw [← map_inv, ← map_commutatorElement]
    exact ggsLcsTwoMk_commutator_mem_center aG⁻¹ cG

private lemma ggsLcsTwoMk_commutator_zpow_eq_of_zmod_eq (e : Fin (p - 1) → ZMod p)
    {k : ℤ} {c : ZMod p} (hkc : (k : ZMod p) = c) :
    (ggsLcsTwoMk e
        ⁅(⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩ : ggsGroup e),
          ⟨directedAutomorphism (lastRay p) e,
            directedAutomorphism_lastRay_mem_ggsGroup e⟩⁆) ^ k =
      (ggsLcsTwoMk e
        ⁅(⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩ : ggsGroup e),
          ⟨directedAutomorphism (lastRay p) e,
            directedAutomorphism_lastRay_mem_ggsGroup e⟩⁆) ^ (c.val : ℤ) := by
  rw [ggsLcsTwoMk_commutator_rootedCycle_directedAutomorphism_zpow_zmod e k, hkc, zpow_natCast]

private lemma list_map_zpow_prod {Q : Type*} [Group Q] {α : Type*} (x : Q) (f : α → ℤ) :
    ∀ M : List α, (M.map fun k ↦ x ^ f k).prod = x ^ (M.map f).sum
  | [] => by simp
  | a :: M => by
    rw [List.map_cons, List.prod_cons, List.map_cons, List.sum_cons, zpow_add,
      list_map_zpow_prod x f M]

private lemma zmod_cast_list_map_val_sum {p : ℕ} [NeZero p] {α : Type*} (f : α → ZMod p) :
    ∀ M : List α, (((M.map fun k ↦ ((f k).val : ℤ)).sum : ℤ) : ZMod p) = (M.map f).sum
  | [] => by simp
  | a :: M => by
    rw [List.map_cons, List.sum_cons, Int.cast_add, Int.cast_natCast,
      ZMod.natCast_zmod_val, zmod_cast_list_map_val_sum f M, List.map_cons, List.sum_cons]

private lemma ggsLcsTwoMk_finRange_zpow_sum (e : Fin (p - 1) → ZMod p) (f : Fin p → ZMod p)
    (L : List (ggsGroup e))
    (hL : L.length = p ∧ ∀ k : Fin p, ∃ (hk : k.val < L.length),
      ggsLcsTwoMk e (L[k.val]'hk) =
        (ggsLcsTwoMk e
          ⁅(⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩ : ggsGroup e),
            ⟨directedAutomorphism (lastRay p) e,
              directedAutomorphism_lastRay_mem_ggsGroup e⟩⁆) ^ ((f k).val : ℤ)) :
    ggsLcsTwoMk e L.prod =
      (ggsLcsTwoMk e
        ⁅(⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩ : ggsGroup e),
          ⟨directedAutomorphism (lastRay p) e,
            directedAutomorphism_lastRay_mem_ggsGroup e⟩⁆) ^ ((∑ k : Fin p, f k).val : ℤ) := by
  set xQ := ggsLcsTwoMk e
    ⁅(⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩ : ggsGroup e),
      ⟨directedAutomorphism (lastRay p) e, directedAutomorphism_lastRay_mem_ggsGroup e⟩⁆
  have hprod_eq : (L.map (ggsLcsTwoMk e)).prod =
      ((List.finRange p).map fun k : Fin p ↦ xQ ^ ((f k).val : ℤ)).prod := by
    congr 1
    refine List.ext_getElem (by simp [hL.1]) fun i hi1 hi2 ↦ ?_
    simp only [List.length_map, hL.1] at hi1
    let k : Fin p := ⟨i, hi1⟩
    obtain ⟨hk, hk_eq⟩ := hL.2 k
    simp only [List.getElem_map, List.getElem_finRange]
    exact hk_eq
  rw [map_list_prod, hprod_eq, list_map_zpow_prod]
  apply ggsLcsTwoMk_commutator_zpow_eq_of_zmod_eq e
  rw [zmod_cast_list_map_val_sum, ← Fin.sum_univ_def]

private lemma exists_lcs_one_le_rigidSectionSubgroup_of_not_isSymmetricVec
    {e : Fin (p - 1) → ZMod p} (hns : ¬ IsSymmetricVec e) :
    ∃ x₀ : Fin p, (ggsGroup e).lowerCentralSeries 1 ≤ rigidSectionSubgroup (ggsGroup e) [x₀] := by
  have hnc : ¬ IsConstantVec e := fun hc ↦ hns hc.isSymmetricVec
  have he : e ≠ 0 := ne_zero_of_not_isConstantVec hnc
  have hp3 : 3 ≤ p := three_le_of_not_isConstantVec hnc
  have hp2 : 2 ≤ p := by omega
  have hex : ∃ i : Fin (p - 1), e i ≠ e ⟨p - 2 - i.val, by omega⟩ := by
    by_contra hall
    push Not at hall
    exact hns hall
  obtain ⟨i, hi⟩ := hex
  let j : Fin p := ⟨i.val + 1, by omega⟩
  have hj0 : j ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    change i.val + 1 = 0 at hv
    omega
  have hidx_pos : cyclicShiftIdx (show lastRay p + j ≠ lastRay p + 0 from
      fun h ↦ hj0 (add_left_cancel (a := lastRay p) h)) = i := by
    ext
    rw [val_cyclicShiftIdx, add_sub_add_left_eq_sub, sub_zero]
    change (i.val + 1) - 1 = i.val
    omega
  have hidx_neg : cyclicShiftIdx (show lastRay p + 0 ≠ lastRay p + j from
      fun h ↦ hj0 (add_left_cancel (a := lastRay p) h).symm) = ⟨p - 2 - i.val, by omega⟩ := by
    have hsub : (0 : Fin p) - j = ⟨p - j.val, by dsimp [j]; omega⟩ := by
      refine (eq_sub_of_add_eq ?_).symm
      ext
      rw [Fin.val_add, Fin.val_zero]
      dsimp [j]
      rw [show p - (i.val + 1) + (i.val + 1) = p by omega, Nat.mod_self]
    ext
    rw [val_cyclicShiftIdx, add_sub_add_left_eq_sub, hsub]
    dsimp [j]
    omega
  set α : ZMod p := e i
  set β : ZMod p := e ⟨p - 2 - i.val, by omega⟩
  have hαβ : α ≠ β := hi
  let U : TreeAut (Fin p) := ⁅ggsConj e (j.val : ℤ), ggsConj e 0⁆
  have hU_mem : U ∈ ggsGroup e := by
    dsimp only [U]
    rw [commutatorElement_def]
    exact (ggsGroup e).mul_mem ((ggsGroup e).mul_mem ((ggsGroup e).mul_mem
      (ggsConj_mem_ggsGroup e _) (ggsConj_mem_ggsGroup e _))
      ((ggsGroup e).inv_mem (ggsConj_mem_ggsGroup e _)))
      ((ggsGroup e).inv_mem (ggsConj_mem_ggsGroup e _))
  have hU_st : U ∈ levelStabilizer (ggsGroup e) 1 := by
    have h1 := ggsConj_mem_levelStabilizer_one e (j.val : ℤ)
    have h0 := ggsConj_mem_levelStabilizer_one e 0
    dsimp only [U]
    rw [commutatorElement_def]
    exact (levelStabilizer (ggsGroup e) 1).mul_mem ((levelStabilizer (ggsGroup e) 1).mul_mem
      ((levelStabilizer (ggsGroup e) 1).mul_mem h1 h0)
      ((levelStabilizer (ggsGroup e) 1).inv_mem h1))
      ((levelStabilizer (ggsGroup e) 1).inv_mem h0)
  have hUj : U.restrictLetter (lastRay p + j) =
      ⁅directedAutomorphism (lastRay p) e, rootedCycleZMod α⁆ := by
    have h := restrictLetter_commutator_ggsConj_left e hj0
    dsimp only [U, α]
    rw [Fin.val_zero, Nat.cast_zero] at h
    rw [h]
    congr 2
    exact congrArg e hidx_pos
  have hU0 : U.restrictLetter (lastRay p) =
      ⁅rootedCycleZMod β, directedAutomorphism (lastRay p) e⁆ := by
    have h := restrictLetter_commutator_ggsConj_right e hj0
    dsimp only [U, β]
    rw [Fin.val_zero, Nat.cast_zero] at h
    conv_lhs => rw [← add_zero (lastRay p), h]
    congr 2
    exact congrArg e hidx_neg
  have hU_other : ∀ y : Fin p, y ≠ lastRay p + j → y ≠ lastRay p → U.restrictLetter y = 1 := by
    intro y hyj hy0
    have hy0' : y ≠ lastRay p + 0 := by simpa using hy0
    simpa [U] using restrictLetter_commutator_ggsConj_other e hyj hy0'
  by_cases hβ0 : β = 0
  · have hα0 : α ≠ 0 := hβ0 ▸ hαβ
    have hUinv_eq : U⁻¹ = rigidLift [lastRay p + j]
        ⁅rootedCycleZMod α, directedAutomorphism (lastRay p) e⁆ := by
      rw [eq_rigidLift_singleton_iff]
      refine ⟨?_, ?_, fun y hy ↦ ?_⟩
      · simp [firstLevelPerm_inv, (mem_levelStabilizer_one_iff.mp hU_st).2]
      · rw [restrictLetter_inv_of_mem_levelStabilizer_one hU_st, hUj]
        simp only [commutatorElement_def]
        group
      · rw [restrictLetter_inv_of_mem_levelStabilizer_one hU_st]
        by_cases hy0 : y = lastRay p
        · rw [hy0, hU0, hβ0, rootedCycleZMod_zero, commutatorElement_one_left, inv_one]
        · rw [hU_other y hy hy0, inv_one]
    refine ⟨lastRay p + j, lowerCentralSeries_one_ggsGroup_le_of_normal
      (rigidSectionSubgroup_ggsGroup_conj_mem he (lastRay p + j)) hα0 ?_⟩
    rw [rigidSectionSubgroup_eq_comap, Subgroup.mem_comap, ← hUinv_eq]
    exact (ggsGroup e).inv_mem hU_mem
  · by_cases hα0 : α = 0
    · have hU_eq : U = rigidLift [lastRay p]
          ⁅rootedCycleZMod β, directedAutomorphism (lastRay p) e⁆ := by
        rw [eq_rigidLift_singleton_iff]
        refine ⟨(mem_levelStabilizer_one_iff.mp hU_st).2, ?_, fun y hy ↦ ?_⟩
        · simpa using hU0
        · by_cases hyj : y = lastRay p + j
          · rw [hyj, hUj, hα0, rootedCycleZMod_zero, commutatorElement_one_right]
          · exact hU_other y hyj hy
      refine ⟨lastRay p, lowerCentralSeries_one_ggsGroup_le_of_normal
        (rigidSectionSubgroup_ggsGroup_conj_mem he (lastRay p)) hβ0 ?_⟩
      rw [rigidSectionSubgroup_eq_comap, Subgroup.mem_comap, ← hU_eq]
      exact hU_mem
    · let r : ZMod p := α * β⁻¹
      have hr0 : r ≠ 0 := mul_ne_zero hα0 (inv_ne_zero hβ0)
      let Uconj : Fin p → TreeAut (Fin p) := fun k ↦
        rootedCycle p ^ ((k.val * j.val : ℕ) : ℤ) * U *
          (rootedCycle p ^ ((k.val * j.val : ℕ) : ℤ))⁻¹
      let term : Fin p → TreeAut (Fin p) := fun k ↦ Uconj k ^ (r ^ k.val).val
      have hUconj_st : ∀ k : Fin p, Uconj k ∈ levelStabilizer (ggsGroup e) 1 := fun k ↦ by
        refine mem_levelStabilizer_one_iff.mpr ⟨?_, ?_⟩
        · exact (ggsGroup e).mul_mem ((ggsGroup e).mul_mem
            ((ggsGroup e).zpow_mem (rootedCycle_mem_ggsGroup e) _) hU_mem)
            ((ggsGroup e).inv_mem ((ggsGroup e).zpow_mem (rootedCycle_mem_ggsGroup e) _))
        · simp [Uconj, firstLevelPerm_mul, firstLevelPerm_inv,
            (mem_levelStabilizer_one_iff.mp hU_st).2]
      have hterm_st : ∀ k : Fin p, term k ∈ levelStabilizer (ggsGroup e) 1 := fun k ↦
        (levelStabilizer (ggsGroup e) 1).pow_mem (hUconj_st k) _
      let P : TreeAut (Fin p) := ((List.finRange p).map term).prod
      have hP_st : P ∈ levelStabilizer (ggsGroup e) 1 := by
        refine Subgroup.list_prod_mem _ ?_
        intro t ht
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht
        exact hterm_st k
      let jInv : Fin p := ⟨((j.val : ZMod p)⁻¹).val, ZMod.val_lt _⟩
      have hj_zmod_ne : (j.val : ZMod p) ≠ 0 := by
        intro h0
        have hdvd := (ZMod.natCast_eq_zero_iff j.val p).mp h0
        have hj_pos : 0 < j.val := by dsimp [j]; omega
        exact Nat.not_dvd_of_pos_of_lt hj_pos j.isLt hdvd
      have hjInv_mul : jInv * j = 1 := by
        ext
        rw [Fin.val_mul, Fin.val_one', Nat.mod_eq_of_lt hp2]
        dsimp only [jInv]
        rw [← ZMod.val_natCast (n := p) (((j.val : ZMod p)⁻¹).val * j.val),
          Nat.cast_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ hj_zmod_ne, ZMod.val_one]
      let m : Fin p → Fin p := fun y ↦ (y - lastRay p) * jInv
      have hy_decomp : ∀ y : Fin p, y = lastRay p + m y * j := fun y ↦ by
        simp only [m, mul_assoc, hjInv_mul, mul_one, add_sub_cancel]
      have hsub_eq_0 : ∀ y k : Fin p, y - (((k.val * j.val : ℕ) : ℤ) : Fin p) = lastRay p ↔
          k = m y := fun y k ↦ by
        have hcast : (((k.val * j.val : ℕ) : ℤ) : Fin p) = k * j := by
          rw [Int.cast_natCast, Nat.cast_mul, Fin.cast_val_eq_self, Fin.cast_val_eq_self]
        rw [hcast]
        conv_lhs => rw [hy_decomp y]
        rw [add_sub_assoc]
        constructor
        · intro h
          have h0 : m y * j - k * j = 0 := by
            have := congrArg (· - lastRay p) h
            simpa [add_sub_cancel_left] using this
          have h1 : (m y - k) * j = 0 := by rw [sub_mul]; exact h0
          have h2 : (m y - k) * (j * jInv) = 0 := by
            rw [← mul_assoc, h1, zero_mul]
          rw [mul_comm j jInv, hjInv_mul, mul_one, sub_eq_zero] at h2
          exact h2.symm
        · intro h
          rw [h, sub_self, add_zero]
      have hsub_eq_j : ∀ y k : Fin p, y - (((k.val * j.val : ℕ) : ℤ) : Fin p) = lastRay p + j ↔
          k = m y - 1 := fun y k ↦ by
        have hcast : (((k.val * j.val : ℕ) : ℤ) : Fin p) = k * j := by
          rw [Int.cast_natCast, Nat.cast_mul, Fin.cast_val_eq_self, Fin.cast_val_eq_self]
        rw [hcast]
        conv_lhs => rw [hy_decomp y]
        rw [add_sub_assoc]
        constructor
        · intro h
          have h0 : m y * j - k * j = j := by
            have := congrArg (· - lastRay p) h
            simpa [add_sub_cancel_left] using this
          have h1 : (m y - k) * j = 1 * j := by rw [sub_mul, one_mul]; exact h0
          have h2 : (m y - k) * (j * jInv) = 1 * (j * jInv) := by
            rw [← mul_assoc, h1, mul_assoc]
          rw [mul_comm j jInv, hjInv_mul, mul_one, mul_one] at h2
          exact eq_sub_of_add_eq (by rw [← h2, add_comm, sub_add_cancel])
        · intro h
          rw [h, sub_mul, one_mul]
          simp
      have h1_ne_0 : (1 : Fin p) ≠ 0 := by
        intro h
        have hv := congrArg Fin.val h
        rw [Fin.val_one', Nat.mod_eq_of_lt hp2, Fin.val_zero] at hv
        omega
      have hm_sub_ne : ∀ y : Fin p, m y - 1 ≠ m y := fun y h ↦ by
        apply h1_ne_0
        calc
          (1 : Fin p) = m y - (m y - 1) := by ring
          _ = m y - m y := by rw [h]
          _ = 0 := sub_self _
      let aG : ggsGroup e := ⟨rootedCycle p, rootedCycle_mem_ggsGroup e⟩
      let cG : ggsGroup e :=
        ⟨directedAutomorphism (lastRay p) e, directedAutomorphism_lastRay_mem_ggsGroup e⟩
      let xQ := ggsLcsTwoMk e ⁅aG, cG⁆
      let coeff : Fin p → Fin p → ZMod p := fun y k ↦
        if k = m y - 1 then -(α * r ^ k.val) else if k = m y then β * r ^ k.val else 0
      have hP_mod : ∀ y : Fin p,
          ggsLcsTwoMk e ⟨P.restrictLetter y, isSelfSimilar_ggsGroup e P hP_st.1 [y]⟩ =
            xQ ^ ((∑ k : Fin p, coeff y k).val : ℤ) := by
        intro y
        have hPy : P.restrictLetter y =
            ((List.finRange p).map fun k : Fin p ↦ (term k).restrictLetter y).prod := by
          rw [restrictLetter_list_prod_of_mem_levelStabilizer_one y _ (fun t ht ↦ by
            obtain ⟨k, _, rfl⟩ := List.mem_map.mp ht
            exact hterm_st k), List.map_map]
          rfl
        let L : List (ggsGroup e) := (List.finRange p).map fun k : Fin p ↦
          ⟨(term k).restrictLetter y, isSelfSimilar_ggsGroup e (term k) (hterm_st k).1 [y]⟩
        have hPL : (⟨P.restrictLetter y, isSelfSimilar_ggsGroup e P hP_st.1 [y]⟩ : ggsGroup e) =
            L.prod := by
          apply Subtype.ext
          change P.restrictLetter y = (L : List (ggsGroup e)).prod.1
          rw [hPy, SubmonoidClass.coe_list_prod, List.map_map]
          rfl
        rw [hPL]
        apply ggsLcsTwoMk_finRange_zpow_sum
        refine ⟨by simp [L], fun k ↦ ⟨by simp [L], ?_⟩⟩
        let elem : ggsGroup e := L[k.val]'(by simp [L])
        have helem : elem =
            (⟨(Uconj k).restrictLetter y,
              isSelfSimilar_ggsGroup e (Uconj k) (hUconj_st k).1 [y]⟩ : ggsGroup e) ^
              (r ^ k.val).val := by
          apply Subtype.ext
          change (L[k.val]'(by simp [L])).1 = (Uconj k).restrictLetter y ^ (r ^ k.val).val
          simp only [L, List.getElem_map, List.getElem_finRange]
          have hidx : (Fin.cast List.length_finRange ⟨k.val, by simp⟩ : Fin p) = k := by
            ext; rfl
          rw [hidx]
          exact restrictLetter_pow_of_mem_levelStabilizer_one (hUconj_st k) _ y
        change ggsLcsTwoMk e elem = _
        rw [helem, map_pow, ← zpow_natCast]
        have hUconj_sec : (Uconj k).restrictLetter y =
            U.restrictLetter (y - (((k.val * j.val : ℕ) : ℤ) : Fin p)) :=
          restrictLetter_conj_rootedCycle_zpow U ((k.val * j.val : ℕ) : ℤ) y
        by_cases hk1 : k = m y - 1
        · have hy1 : y - (((k.val * j.val : ℕ) : ℤ) : Fin p) = lastRay p + j :=
            (hsub_eq_j y k).mpr hk1
          have hsec : (⟨(Uconj k).restrictLetter y,
              isSelfSimilar_ggsGroup e (Uconj k) (hUconj_st k).1 [y]⟩ : ggsGroup e) =
              ⁅cG, ⟨rootedCycleZMod α, rootedCycleZMod_mem_ggsGroup e α⟩⁆ := by
            apply Subtype.ext
            change (Uconj k).restrictLetter y =
              ⁅directedAutomorphism (lastRay p) e, rootedCycleZMod α⁆
            rw [hUconj_sec, hy1, hUj]
          have hcoeff : coeff y k = -(α * r ^ k.val) := by simp [coeff, hk1]
          rw [hsec]
          have hinv_comm :
              ggsLcsTwoMk e ⁅cG, ⟨rootedCycleZMod α, rootedCycleZMod_mem_ggsGroup e α⟩⁆ =
                xQ ^ (-(α.val : ℤ)) := by
            have h1 := ggsLcsTwoMk_commutator_rootedCycleZMod_directedAutomorphism e α
            have hinv := congrArg Inv.inv h1
            rw [← map_inv, commutatorElement_inv, ← zpow_neg] at hinv
            exact hinv
          rw [hinv_comm, ← zpow_mul, hcoeff]
          apply ggsLcsTwoMk_commutator_zpow_eq_of_zmod_eq e
          simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, neg_mul]
        · by_cases hk2 : k = m y
          · have hy2 : y - (((k.val * j.val : ℕ) : ℤ) : Fin p) = lastRay p :=
              (hsub_eq_0 y k).mpr hk2
            have hsec : (⟨(Uconj k).restrictLetter y,
                isSelfSimilar_ggsGroup e (Uconj k) (hUconj_st k).1 [y]⟩ : ggsGroup e) =
                ⁅(⟨rootedCycleZMod β, rootedCycleZMod_mem_ggsGroup e β⟩ : ggsGroup e), cG⁆ := by
              apply Subtype.ext
              change (Uconj k).restrictLetter y =
                ⁅rootedCycleZMod β, directedAutomorphism (lastRay p) e⁆
              rw [hUconj_sec, hy2, hU0]
            have hcoeff : coeff y k = β * r ^ k.val := by
              simp [coeff, hk2, (hm_sub_ne y).symm]
            rw [hsec, ggsLcsTwoMk_commutator_rootedCycleZMod_directedAutomorphism, ← zpow_mul,
              hcoeff]
            apply ggsLcsTwoMk_commutator_zpow_eq_of_zmod_eq e
            simp only [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
          · have hne1 : y - (((k.val * j.val : ℕ) : ℤ) : Fin p) ≠ lastRay p + j :=
              mt (hsub_eq_j y k).mp hk1
            have hne2 : y - (((k.val * j.val : ℕ) : ℤ) : Fin p) ≠ lastRay p :=
              mt (hsub_eq_0 y k).mp hk2
            have hsec : (⟨(Uconj k).restrictLetter y,
                isSelfSimilar_ggsGroup e (Uconj k) (hUconj_st k).1 [y]⟩ : ggsGroup e) = 1 := by
              apply Subtype.ext
              change (Uconj k).restrictLetter y = 1
              rw [hUconj_sec, hU_other _ hne1 hne2]
            have hcoeff : coeff y k = 0 := by simp [coeff, hk1, hk2]
            rw [hsec, map_one, one_zpow, hcoeff, ZMod.val_zero, Nat.cast_zero, zpow_zero]
      have hsum_coeff : ∀ y : Fin p,
          ∑ k : Fin p, coeff y k = -(α * r ^ (m y - 1).val) + β * r ^ (m y).val := fun y ↦ by
        rw [Finset.sum_eq_add (m y - 1) (m y) (hm_sub_ne y)
          (fun k _ hk ↦ by simp [coeff, hk.1, hk.2])
          (fun h ↦ absurd (Finset.mem_univ _) h)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp [coeff, (hm_sub_ne y).symm]
      have hP_other_mem : ∀ y : Fin p, y ≠ lastRay p →
          P.restrictLetter y ∈ (ggsGroup e).lowerCentralSeries 2 := by
        intro y hy
        have hmy : m y ≠ 0 := by
          intro h0
          apply hy
          have h := hy_decomp y
          rwa [h0, zero_mul, add_zero] at h
        have hmpos : 0 < (m y).val := Nat.pos_of_ne_zero fun hv ↦ hmy (Fin.ext hv)
        have hpred : (m y - 1).val + 1 = (m y).val := by
          have hlt : (m y).val < p := (m y).isLt
          rw [Fin.val_sub, Fin.val_one', Nat.mod_eq_of_lt hp2,
            show p - 1 + (m y).val = ((m y).val - 1) + p by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
          omega
        have hsum0 : ∑ k : Fin p, coeff y k = 0 := by
          rw [hsum_coeff y, ← hpred, pow_succ]
          have hβr : β * r = α := by
            dsimp only [r]
            rw [mul_comm α β⁻¹, ← mul_assoc, mul_inv_cancel₀ hβ0, one_mul]
          calc
            -(α * r ^ (m y - 1).val) + β * (r ^ (m y - 1).val * r)
                = -(α * r ^ (m y - 1).val) + (β * r) * r ^ (m y - 1).val := by ring
            _ = 0 := by rw [hβr, neg_add_cancel]
        have hq := hP_mod y
        rw [hsum0, ZMod.val_zero, Nat.cast_zero, zpow_zero] at hq
        exact (ggsLcsTwoMk_eq_one_iff.mp hq)
      have hm_last : m (lastRay p) = 0 := by simp [m]
      have hsum_last : ∑ k : Fin p, coeff (lastRay p) k = β - α := by
        rw [hsum_coeff (lastRay p), hm_last, zero_sub, ← lastRay_eq_neg_one, val_lastRay,
          Fin.val_zero, pow_zero, mul_one, ZMod.pow_card_sub_one_eq_one hr0, mul_one]
        ring
      have hlast_mem :
          (P.restrictLetter (lastRay p))⁻¹ *
              ⁅rootedCycleZMod (β - α), directedAutomorphism (lastRay p) e⁆ ∈
            (ggsGroup e).lowerCentralSeries 2 := by
        have h1 : ggsLcsTwoMk e ⟨P.restrictLetter (lastRay p),
            isSelfSimilar_ggsGroup e P hP_st.1 [lastRay p]⟩ =
            ggsLcsTwoMk e
              ⁅(⟨rootedCycleZMod (β - α), rootedCycleZMod_mem_ggsGroup e (β - α)⟩ :
                ggsGroup e), cG⁆ := by
          rw [hP_mod (lastRay p), hsum_last,
            ggsLcsTwoMk_commutator_rootedCycleZMod_directedAutomorphism]
        have h2 : ggsLcsTwoMk e
            (⟨P.restrictLetter (lastRay p),
                isSelfSimilar_ggsGroup e P hP_st.1 [lastRay p]⟩⁻¹ *
              ⁅(⟨rootedCycleZMod (β - α), rootedCycleZMod_mem_ggsGroup e (β - α)⟩ :
                ggsGroup e), cG⁆) = 1 := by
          rw [map_mul, map_inv, h1, inv_mul_cancel]
        exact ggsLcsTwoMk_eq_one_iff.mp h2
      have hbp := branchingProduct_lowerCentralSeries_two_le_ggsGroup hnc
      let Q : TreeAut (Fin p) := wreathMk 1 fun y ↦
        if y = lastRay p then
          (P.restrictLetter (lastRay p))⁻¹ *
            ⁅rootedCycleZMod (β - α), directedAutomorphism (lastRay p) e⁆
        else (P.restrictLetter y)⁻¹
      have hQ_bp : Q ∈ branchingProduct ((ggsGroup e).lowerCentralSeries 2) := by
        rw [mem_branchingProduct_iff_firstLevelPerm]
        refine ⟨firstLevelPerm_wreathMk _ _, fun y ↦ ?_⟩
        rw [restrictLetter_wreathMk]
        split_ifs with hy
        · exact hlast_mem
        · exact ((ggsGroup e).lowerCentralSeries 2).inv_mem (hP_other_mem y hy)
      have hQ_st : Q ∈ levelStabilizer (ggsGroup e) 1 := hbp hQ_bp
      have hPQ_mem : P * Q ∈ ggsGroup e := (ggsGroup e).mul_mem hP_st.1 hQ_st.1
      have hPQ_eq : P * Q = rigidLift [lastRay p]
          ⁅rootedCycleZMod (β - α), directedAutomorphism (lastRay p) e⁆ := by
        rw [eq_rigidLift_singleton_iff]
        refine ⟨?_, ?_, fun y hy ↦ ?_⟩
        · simp [firstLevelPerm_mul, (mem_levelStabilizer_one_iff.mp hP_st).2,
            (mem_levelStabilizer_one_iff.mp hQ_st).2]
        · rw [restrictLetter_mul_of_mem_levelStabilizer_one hQ_st]
          simp [Q, restrictLetter_wreathMk, mul_inv_cancel_left]
        · rw [restrictLetter_mul_of_mem_levelStabilizer_one hQ_st]
          simp [Q, restrictLetter_wreathMk, hy, mul_inv_cancel]
      refine ⟨lastRay p, lowerCentralSeries_one_ggsGroup_le_of_normal
        (rigidSectionSubgroup_ggsGroup_conj_mem he (lastRay p)) (sub_ne_zero.mpr hαβ.symm) ?_⟩
      rw [rigidSectionSubgroup_eq_comap, Subgroup.mem_comap, ← hPQ_eq]
      exact hPQ_mem

/-- Branching over $\gamma_2(G)$ for non-symmetric GGS-groups: whenever
$e \in (\mathbb{F}_p)^{p-1}$ is not symmetric,
$\gamma_2(G) \times \dots \times \gamma_2(G) \le \psi(\mathrm{St}_G(1))$. -/
theorem branchingProduct_lowerCentralSeries_one_le_ggsGroup {e : Fin (p - 1) → ZMod p}
    (hns : ¬ IsSymmetricVec e) :
    branchingProduct ((ggsGroup e).lowerCentralSeries 1) ≤ levelStabilizer (ggsGroup e) 1 := by
  obtain ⟨x₀, hx₀⟩ := exists_lcs_one_le_rigidSectionSubgroup_of_not_isSymmetricVec hns
  exact branchingProduct_le_levelStabilizer_of_le_rigidSectionSubgroup hx₀

end GgsBranchingProofs

end Papers.arxiv_2403_13715
