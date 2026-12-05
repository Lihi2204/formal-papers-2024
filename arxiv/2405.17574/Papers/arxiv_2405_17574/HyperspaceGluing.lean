module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayara Antunes, Bernardo Carvalho,
   Welington Cordeiro, José Cueto, "Gluing-orbit property, local stable/unstable sets, and
   induced dynamics on hyperspace", arXiv:2405.17574, https://arxiv.org/abs/2405.17574. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Topological.GluingOrbit
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# Hyperspace Gluing-Orbit Property and Topological Mixing

This module formalizes the induced hyperspace dynamics results on the Bomfim–Varandas gluing-orbit
property for a self-homeomorphism $f : X \simeq_t X$ of a metric (or compact metric) space $X$
and its induced Vietoris/Hausdorff hyperspace homeomorphism $2^f = \mathrm{nonemptyCompactsMap}(f)$
on `TopologicalSpace.NonemptyCompacts X` (together with the positive-thickening infimum formula
`Dynamics.nonemptyCompacts_dist_eq_sInf_thickening` for the Hausdorff metric):

1. **Descent of gluing-orbit and topological mixing from $2^f$ to $f$**:
   If $2^f$ has the gluing-orbit property (`Dynamics.HasGluingOrbit`), then $f$ has the
   gluing-orbit property (`Dynamics.hasGluingOrbit_of_nonemptyCompactsMap`, assuming compact $X$)
   and is topologically mixing
   (`Dynamics.isTopologicallyMixing_of_hasGluingOrbit_nonemptyCompactsMap`), bundled in
   `Dynamics.hasGluingOrbit_and_isTopologicallyMixing_of_nonemptyCompactsMap`.
2. **Obstruction to hyperspace gluing-orbit without topological mixing**:
   Any homeomorphism $f$ of a metric space that is not topologically mixing has an induced
   hyperspace map $2^f$ failing the gluing-orbit property
   (`Dynamics.not_hasGluingOrbit_nonemptyCompactsMap_of_not_isTopologicallyMixing`), witnessed
   concretely by the cyclic shift `Dynamics.zmodAddOneHomeomorph 3` on `ZMod 3`, which is
   topologically transitive and has the gluing-orbit property while failing both topological mixing
   and hyperspace gluing-orbit (`Dynamics.hasGluingOrbit_and_not_nonemptyCompactsMap_zmod_three`).
3. **Intended-domain joint non-vacuity on the infinite bilateral full shift**:
   Over any compact discrete alphabet $A$, the induced hyperspace map of the bilateral full shift
   `Dynamics.twoSidedShift A` on `ℤ → A` satisfies `Dynamics.HasGluingOrbit`
   (`Dynamics.hasGluingOrbit_nonemptyCompactsMap_twoSidedShift`), specializing to `ℤ → Bool`
   (`Dynamics.hasGluingOrbit_nonemptyCompactsMap_twoSidedShift_bool` and
   `Dynamics.hasGluingOrbit_and_isTopologicallyMixing_twoSidedShift_bool`).

## Main declarations

- `Dynamics.nonemptyCompacts_dist_eq_sInf_thickening`: formula for the Hausdorff distance on
  `TopologicalSpace.NonemptyCompacts X` as the infimum of positive thickening radii `ε > 0` with
  `A ⊆ Metric.thickening ε C` and `C ⊆ Metric.thickening ε A`.
- `Dynamics.hasGluingOrbit_of_nonemptyCompactsMap`: descent of `Dynamics.HasGluingOrbit` from
  `f.nonemptyCompactsMap` to `f` on compact metric spaces.
- `Dynamics.isTopologicallyMixing_of_hasGluingOrbit_nonemptyCompactsMap`: deduction of
  `Dynamics.IsTopologicallyMixing` for `f` from `Dynamics.HasGluingOrbit` for
  `f.nonemptyCompactsMap` on metric spaces.
- `Dynamics.hasGluingOrbit_and_isTopologicallyMixing_of_nonemptyCompactsMap`: combined deduction of
  gluing-orbit and topological mixing for `f` from `Dynamics.HasGluingOrbit` for
  `f.nonemptyCompactsMap` on compact metric spaces.
- `Dynamics.not_hasGluingOrbit_nonemptyCompactsMap_of_not_isTopologicallyMixing`: contrapositive
  obstruction ruling out hyperspace gluing-orbit whenever `f` is not topologically mixing on metric
  spaces.
- `Dynamics.zmodAddOneHomeomorph`,
  `Dynamics.not_isTopologicallyMixing_zmodAddOneHomeomorph_three`,
  `Dynamics.hasGluingOrbit_and_not_nonemptyCompactsMap_zmod_three`: concrete transitive
  gluing-orbit homeomorphism on `ZMod 3` whose induced hyperspace map fails `HasGluingOrbit`.
- `Dynamics.hasGluingOrbit_nonemptyCompactsMap_twoSidedShift`,
  `Dynamics.hasGluingOrbit_nonemptyCompactsMap_twoSidedShift_bool`,
  `Dynamics.hasGluingOrbit_and_isTopologicallyMixing_twoSidedShift_bool`: hyperspace gluing-orbit
  for the bilateral full shift and joint non-vacuity witness on the infinite compact metric space
  `ℤ → Bool`.

## Source correspondence

Corresponds to `subm_arxiv.tex`:
- Definition 3.1 (lines 576–585, hyperspace $2^X$, Hausdorff distance $d_H$, and induced map
  $2^f$): `TopologicalSpace.NonemptyCompacts`, `TopologicalSpace.NonemptyCompacts.dist_eq`,
  `Dynamics.nonemptyCompacts_dist_eq_sInf_thickening`, `Metric.thickening`, and
  `Homeomorph.nonemptyCompactsMap` (`Homeomorph.coe_nonemptyCompactsMap_apply`, re-exported from
  `PaperLib.Dynamics.Topological.GluingOrbit`).
- Definition 3.2 (lines 588–590, topological transitivity and mixing):
  `Dynamics.IsTopologicallyTransitive` (`Dynamics.isTopologicallyTransitive_iff`) and
  `Dynamics.IsTopologicallyMixing` (`Dynamics.isTopologicallyMixing_iff`), re-exported from
  `PaperLib.Dynamics.LinearDynamics.Defs` via `PaperLib.Dynamics.Topological.GluingOrbit`.
- `\label{gluinghiper}` (Main Theorem B, lines 288–290 and 592–615):
  `Dynamics.hasGluingOrbit_of_nonemptyCompactsMap`,
  `Dynamics.isTopologicallyMixing_of_hasGluingOrbit_nonemptyCompactsMap`,
  `Dynamics.hasGluingOrbit_and_isTopologicallyMixing_of_nonemptyCompactsMap`, with infinite
  compact metric intended-domain witness
  `Dynamics.hasGluingOrbit_nonemptyCompactsMap_twoSidedShift_bool` and
  `Dynamics.hasGluingOrbit_and_isTopologicallyMixing_twoSidedShift_bool`.
- Corollary 3.3 (lines 634–636, generalizing by dropping the redundant transitivity and base
  gluing-orbit hypotheses):
  `Papers.arxiv_2405_17574.not_hasGluingOrbit_nonemptyCompactsMap_of_not_isTopologicallyMixing`,
  together with the sharp finite witness
  `Papers.arxiv_2405_17574.hasGluingOrbit_and_not_nonemptyCompactsMap_zmod_three`
  simultaneously satisfying transitivity, base gluing-orbit, non-mixing, and failure of hyperspace
  gluing-orbit.
-/

@[expose] public section

namespace Papers.arxiv_2405_17574

open Dynamics Function Set TopologicalSpace

/-! ### 1. Hyperspace gluing-orbit implies base gluing-orbit and topological mixing -/

section HyperspaceToBase

private lemma nonemptyCompacts_hausdorffEDist_ne_top {X : Type*} [MetricSpace X]
    (K L : NonemptyCompacts X) :
    Metric.hausdorffEDist (K : Set X) (L : Set X) ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded K.nonempty L.nonempty
    K.isCompact.isBounded L.isCompact.isBounded

/-- On any metric space `X`, the Hausdorff distance `dist A C` on
`TopologicalSpace.NonemptyCompacts X` equals the infimum of all positive thickening radii
`ε > 0` such that `A ⊆ Metric.thickening ε C` and `C ⊆ Metric.thickening ε A`. -/
theorem nonemptyCompacts_dist_eq_sInf_thickening {X : Type*} [MetricSpace X]
    (A C : NonemptyCompacts X) :
    dist A C = sInf {ε : ℝ | 0 < ε ∧ (A : Set X) ⊆ Metric.thickening ε (C : Set X) ∧
      (C : Set X) ⊆ Metric.thickening ε (A : Set X)} := by
  set S : Set ℝ := {ε : ℝ | 0 < ε ∧ (A : Set X) ⊆ Metric.thickening ε (C : Set X) ∧
    (C : Set X) ⊆ Metric.thickening ε (A : Set X)}
  have hmem_add : ∀ δ : ℝ, 0 < δ → dist A C + δ ∈ S := by
    intro δ hδ
    have hfinAC : Metric.hausdorffEDist (A : Set X) (C : Set X) ≠ ⊤ :=
      nonemptyCompacts_hausdorffEDist_ne_top A C
    have hfinCA : Metric.hausdorffEDist (C : Set X) (A : Set X) ≠ ⊤ :=
      nonemptyCompacts_hausdorffEDist_ne_top C A
    refine ⟨add_pos_of_nonneg_of_pos dist_nonneg hδ, fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · rw [Metric.mem_thickening_iff_infDist_lt C.nonempty]
      exact (Metric.infDist_le_hausdorffDist_of_mem hx hfinAC).trans_lt
        (by rw [← NonemptyCompacts.dist_eq]; linarith)
    · rw [Metric.mem_thickening_iff_infDist_lt A.nonempty]
      exact (Metric.infDist_le_hausdorffDist_of_mem hy hfinCA).trans_lt
        (by rw [← NonemptyCompacts.dist_eq, dist_comm C A]; linarith)
  have hS_bdd : BddBelow S := ⟨0, fun _ hε ↦ hε.1.le⟩
  have hS_ne : S.Nonempty := ⟨dist A C + 1, hmem_add 1 zero_lt_one⟩
  refine le_antisymm (le_csInf hS_ne fun ε hε ↦ ?_) ?_
  · rw [NonemptyCompacts.dist_eq]
    exact Metric.hausdorffDist_le_of_infDist hε.1.le
      (fun x hx ↦ ((Metric.mem_thickening_iff_infDist_lt C.nonempty).mp (hε.2.1 hx)).le)
      (fun y hy ↦ ((Metric.mem_thickening_iff_infDist_lt A.nonempty).mp (hε.2.2 hy)).le)
  · by_contra! hlt
    have hδ : 0 < (sInf S - dist A C) / 2 := by linarith
    have hle : sInf S ≤ dist A C + (sInf S - dist A C) / 2 := csInf_le hS_bdd (hmem_add _ hδ)
    linarith

private lemma dist_le_of_mem_of_dist_singleton_le {X : Type*} [MetricSpace X]
    {K : NonemptyCompacts X} {p z : X} {r : ℝ} (hz : z ∈ K) (hd : dist K {p} ≤ r) :
    dist z p ≤ r := by
  have hfin : Metric.hausdorffEDist (K : Set X) ({p} : Set X) ≠ ⊤ := by
    simpa only [NonemptyCompacts.coe_singleton] using
      nonemptyCompacts_hausdorffEDist_ne_top K {p}
  have hinf := Metric.infDist_le_hausdorffDist_of_mem hz hfin
  rw [Metric.infDist_singleton] at hinf
  exact hinf.trans
    (by simpa only [NonemptyCompacts.dist_eq, NonemptyCompacts.coe_singleton] using hd)

private lemma iterate_apply_symm_iterate {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X)
    (n : ℕ) (y : X) : (⇑f)^[n] ((⇑f.symm)^[n] y) = y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', f.apply_symm_apply, ih]

/-- On a compact metric space `X`, if the induced hyperspace homeomorphism `f.nonemptyCompactsMap`
on `TopologicalSpace.NonemptyCompacts X` has the gluing-orbit property, then `f` has the
gluing-orbit property. -/
theorem hasGluingOrbit_of_nonemptyCompactsMap {X : Type*} [MetricSpace X] [CompactSpace X]
    (f : X ≃ₜ X) (h2f : HasGluingOrbit ⇑f.nonemptyCompactsMap) :
    HasGluingOrbit ⇑f := by
  rw [hasGluingOrbit_iff_finite f.continuous]
  intro ε hε
  obtain ⟨M, hM_pos, hfin⟩ := h2f.trace_fin hε
  refine ⟨M, hM_pos, fun k hk C ↦ ?_⟩
  let C' : Fin k → NonemptyCompacts X × ℕ := fun j ↦ ({(C j).1}, (C j).2)
  obtain ⟨t, ht, A, hA⟩ := hfin k hk C'
  obtain ⟨z, hzA⟩ := A.nonempty
  refine ⟨t, ht, z, fun j l hl ↦ ?_⟩
  let n : ℕ := finGluingStartTime (fun i ↦ (C i).2) t j + l
  have hstep : dist ((f.nonemptyCompactsMap)^[n] A) {(⇑f)^[l] (C j).1} ≤ ε := by
    have htr := hA j l hl
    dsimp only [C'] at htr
    rwa [f.nonemptyCompactsMap_iterate_singleton l (C j).1] at htr
  have hmem : (⇑f)^[n] z ∈ (f.nonemptyCompactsMap)^[n] A := by
    change (⇑f)^[n] z ∈ (((f.nonemptyCompactsMap)^[n] A : NonemptyCompacts X) : Set X)
    rw [f.coe_nonemptyCompactsMap_iterate]
    exact mem_image_of_mem _ hzA
  exact dist_le_of_mem_of_dist_singleton_le hmem hstep

/-- On a metric space `X`, if the induced hyperspace homeomorphism `f.nonemptyCompactsMap` on
`TopologicalSpace.NonemptyCompacts X` has the gluing-orbit property, then `f` is topologically
mixing. -/
theorem isTopologicallyMixing_of_hasGluingOrbit_nonemptyCompactsMap {X : Type*}
    [MetricSpace X] (f : X ≃ₜ X)
    (h2f : HasGluingOrbit ⇑f.nonemptyCompactsMap) :
    IsTopologicallyMixing ⇑f := by
  rw [isTopologicallyMixing_iff]
  intro U V hU ⟨x, hxU⟩ hV ⟨y, hyV⟩
  obtain ⟨ε₁, hε₁_pos, hballU⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨ε₂, hε₂_pos, hballV⟩ := Metric.isOpen_iff.mp hV y hyV
  let ε : ℝ := min ε₁ ε₂
  have hε_pos : 0 < ε := lt_min hε₁_pos hε₂_pos
  obtain ⟨M, _, hpair⟩ := h2f.trace_pair (half_pos hε_pos)
  refine ⟨M, fun n hn ↦ ?_⟩
  let E_set : Set X := (fun j : ℕ ↦ (⇑f.symm)^[j] y) '' {j : ℕ | j < n + 1}
  let E : NonemptyCompacts X :=
    ⟨⟨E_set, ((Set.finite_lt_nat (n + 1)).image _).isCompact⟩, ⟨y, 0, Nat.succ_pos n, rfl⟩⟩
  obtain ⟨t, _, htM, A, hA0, hAt⟩ := hpair {x} 0 E n
  have hAx : dist A {x} ≤ ε / 2 := by
    simpa only [Function.iterate_zero, id_eq] using hA0 0 le_rfl
  let i : ℕ := n - t
  have hi_le : i ≤ n := Nat.sub_le n t
  have hti_eq : 0 + t + i = n := by omega
  have hAn_le : dist ((f.nonemptyCompactsMap)^[n] A) ((f.nonemptyCompactsMap)^[i] E) ≤ ε / 2 := by
    simpa only [hti_eq] using hAt i hi_le
  have hy_mem : y ∈ (((f.nonemptyCompactsMap)^[i] E : NonemptyCompacts X) : Set X) := by
    rw [f.coe_nonemptyCompactsMap_iterate]
    exact ⟨(⇑f.symm)^[i] y, ⟨i, Nat.lt_succ_of_le hi_le, rfl⟩, iterate_apply_symm_iterate f i y⟩
  have hhd_lt : Metric.hausdorffDist
      (((f.nonemptyCompactsMap)^[i] E : NonemptyCompacts X) : Set X)
      (((f.nonemptyCompactsMap)^[n] A : NonemptyCompacts X) : Set X) < ε := by
    rw [← NonemptyCompacts.dist_eq, dist_comm]
    exact hAn_le.trans_lt (half_lt_self hε_pos)
  have hfin : Metric.hausdorffEDist
      (((f.nonemptyCompactsMap)^[i] E : NonemptyCompacts X) : Set X)
      (((f.nonemptyCompactsMap)^[n] A : NonemptyCompacts X) : Set X) ≠ ⊤ :=
    nonemptyCompacts_hausdorffEDist_ne_top ((f.nonemptyCompactsMap)^[i] E)
      ((f.nonemptyCompactsMap)^[n] A)
  obtain ⟨v, hv_mem, hyv_lt⟩ := Metric.exists_dist_lt_of_hausdorffDist_lt hy_mem hhd_lt hfin
  rw [f.coe_nonemptyCompactsMap_iterate] at hv_mem
  obtain ⟨u, huA, rfl⟩ := hv_mem
  have huU : u ∈ U := hballU <| Metric.mem_ball.mpr <|
    (dist_le_of_mem_of_dist_singleton_le huA hAx).trans_lt
      ((half_lt_self hε_pos).trans_le (min_le_left _ _))
  have hvV : (⇑f)^[n] u ∈ V := hballV <| Metric.mem_ball.mpr <| by
    rw [dist_comm]
    exact hyv_lt.trans_le (min_le_right _ _)
  exact ⟨(⇑f)^[n] u, mem_image_of_mem _ huU, hvV⟩

/-- On a compact metric space `X`, if the induced hyperspace homeomorphism `f.nonemptyCompactsMap`
on `TopologicalSpace.NonemptyCompacts X` has the gluing-orbit property, then `f` both has the
gluing-orbit property and is topologically mixing. -/
theorem hasGluingOrbit_and_isTopologicallyMixing_of_nonemptyCompactsMap {X : Type*}
    [MetricSpace X] [CompactSpace X] (f : X ≃ₜ X)
    (h2f : HasGluingOrbit ⇑f.nonemptyCompactsMap) :
    HasGluingOrbit ⇑f ∧ IsTopologicallyMixing ⇑f :=
  ⟨hasGluingOrbit_of_nonemptyCompactsMap f h2f,
    isTopologicallyMixing_of_hasGluingOrbit_nonemptyCompactsMap f h2f⟩

/-! ### 2. Failure of hyperspace gluing-orbit without topological mixing and `ZMod 3` witness -/

/-- If a self-homeomorphism `f` of a metric space `X` is not topologically mixing, then its induced
hyperspace map `f.nonemptyCompactsMap` does not have the gluing-orbit property. This sharpens the
obstruction for transitive maps with the gluing-orbit property by dropping compactness,
transitivity, and base gluing-orbit from the hypotheses. -/
theorem not_hasGluingOrbit_nonemptyCompactsMap_of_not_isTopologicallyMixing {X : Type*}
    [MetricSpace X] {f : X ≃ₜ X}
    (hnotmix : ¬ IsTopologicallyMixing ⇑f) :
    ¬ HasGluingOrbit ⇑f.nonemptyCompactsMap :=
  fun h2f ↦ hnotmix (isTopologicallyMixing_of_hasGluingOrbit_nonemptyCompactsMap f h2f)

end HyperspaceToBase

section ZModCounterexample

/-- The cyclic shift homeomorphism `x ↦ x + 1` on `ZMod N` with inverse `x ↦ x - 1`. -/
def zmodAddOneHomeomorph (N : ℕ) : ZMod N ≃ₜ ZMod N where
  toFun x := x + 1
  invFun x := x - 1
  left_inv x := add_sub_cancel_right x 1
  right_inv x := sub_add_cancel x 1
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- Coercion of `Dynamics.zmodAddOneHomeomorph N` to a function is `fun x ↦ x + 1`. -/
lemma coe_zmodAddOneHomeomorph (N : ℕ) :
    ⇑(zmodAddOneHomeomorph N) = fun x : ZMod N ↦ x + 1 := rfl

/-- Pointwise evaluation of `Dynamics.zmodAddOneHomeomorph`. -/
@[simp, grind =]
lemma zmodAddOneHomeomorph_apply (N : ℕ) (x : ZMod N) :
    zmodAddOneHomeomorph N x = x + 1 := rfl

/-- Pointwise evaluation of `(Dynamics.zmodAddOneHomeomorph N).symm`. -/
@[simp, grind =]
lemma zmodAddOneHomeomorph_symm_apply (N : ℕ) (x : ZMod N) :
    (zmodAddOneHomeomorph N).symm x = x - 1 := rfl

private lemma zmodAddOneHomeomorph_iterate_apply (N k : ℕ) (x : ZMod N) :
    (⇑(zmodAddOneHomeomorph N))^[k] x = x + (k : ZMod N) := by
  induction k with
  | zero => simp only [Function.iterate_zero_apply, Nat.cast_zero, add_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', zmodAddOneHomeomorph_apply, ih, Nat.cast_add, Nat.cast_one,
      add_assoc]

/-- The cyclic shift homeomorphism `Dynamics.zmodAddOneHomeomorph 3` on `ZMod 3` is not
topologically mixing. -/
theorem not_isTopologicallyMixing_zmodAddOneHomeomorph_three :
    ¬ IsTopologicallyMixing ⇑(zmodAddOneHomeomorph 3) := by
  intro hmix
  obtain ⟨N, hN⟩ := hmix {0} {0} (isOpen_discrete _) (singleton_nonempty 0)
    (isOpen_discrete _) (singleton_nonempty 0)
  obtain ⟨y, hy_im, hy0⟩ := hN (3 * N + 1) (by omega)
  rw [mem_singleton_iff] at hy0
  obtain ⟨x, hx0, hfx⟩ := hy_im
  rw [mem_singleton_iff] at hx0
  subst hx0 hy0
  rw [zmodAddOneHomeomorph_iterate_apply, zero_add, Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hfx
  have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
  rw [h3, zero_mul, zero_add] at hfx
  exact one_ne_zero hfx

/-- On `ZMod 3` equipped with `Dynamics.zmodDiscreteMetricSpace 3`, the cyclic shift homeomorphism
`Dynamics.zmodAddOneHomeomorph 3` is topologically transitive and has the gluing-orbit property,
yet is not topologically mixing and its induced hyperspace map fails the gluing-orbit property. -/
theorem hasGluingOrbit_and_not_nonemptyCompactsMap_zmod_three :
    let _ : MetricSpace (ZMod 3) := zmodDiscreteMetricSpace 3
    IsTopologicallyTransitive ⇑(zmodAddOneHomeomorph 3) ∧
      HasGluingOrbit ⇑(zmodAddOneHomeomorph 3) ∧
      ¬ IsTopologicallyMixing ⇑(zmodAddOneHomeomorph 3) ∧
      ¬ HasGluingOrbit ⇑(zmodAddOneHomeomorph 3).nonemptyCompactsMap := by
  let _ : MetricSpace (ZMod 3) := zmodDiscreteMetricSpace 3
  have hglue : HasGluingOrbit ⇑(zmodAddOneHomeomorph 3) := by
    rw [coe_zmodAddOneHomeomorph]
    exact hasGluingOrbit_add_one_zmod_three
  exact ⟨hglue.isTopologicallyTransitive, hglue,
    not_isTopologicallyMixing_zmodAddOneHomeomorph_three,
    not_hasGluingOrbit_nonemptyCompactsMap_of_not_isTopologicallyMixing
      not_isTopologicallyMixing_zmodAddOneHomeomorph_three⟩

end ZModCounterexample

/-! ### 3. Hyperspace gluing-orbit for the bilateral full shift and `ℤ → Bool` witness -/

section TwoSidedShiftHyperspace

attribute [local instance] twoSidedShiftMetricSpace

private lemma dist_twoSidedShift_le_pow {A : Type*} [TopologicalSpace A] [DiscreteTopology A]
    {x y : ℤ → A} {N : ℕ}
    (heq : ∀ m : ℕ, m < N → x (intNatEquiv.symm m) = y (intNatEquiv.symm m)) :
    dist x y ≤ (1 / 2 : ℝ) ^ N := by
  let _ : MetricSpace (ℕ → A) := oneSidedShiftMetricSpace A
  let φ : (ℤ → A) → (ℕ → A) := fun z m ↦ z (intNatEquiv.symm m)
  change dist (φ x) (φ y) ≤ (1 / 2 : ℝ) ^ N
  exact PiNat.mem_cylinder_iff_dist_le.mp (PiNat.mem_cylinder_iff.mpr heq)

private lemma finGluingStartTime_mono {r : ℕ} (m t : Fin r → ℕ) {a b : ℕ} (hab : a ≤ b)
    (hb : b < r) :
    finGluingStartTime m t ⟨a, hab.trans_lt hb⟩ ≤ finGluingStartTime m t ⟨b, hb⟩ := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    rfl
  | succ b ih =>
    rcases Nat.of_le_succ hab with hle | rfl
    · have hstep := finGluingStartTime_succ m t hb
      exact (ih hle (Nat.lt_of_succ_lt hb)).trans (by omega)
    · rfl

private lemma finGluingStartTime_gap_lt {r : ℕ} (m t : Fin r → ℕ) {K : ℕ}
    (ht : ∀ j : Fin r, 2 * K + 1 ≤ t j) {i j : Fin r} (hij : i.1 < j.1) :
    (finGluingStartTime m t i : ℤ) + (m i : ℤ) + (K : ℤ) <
      (finGluingStartTime m t j : ℤ) - (K : ℤ) := by
  have hi1 : i.1 + 1 < r := (Nat.add_one_le_iff.mpr hij).trans_lt j.2
  have hsucc := finGluingStartTime_succ m t hi1
  have hmono := finGluingStartTime_mono m t (Nat.add_one_le_iff.mpr hij) j.2
  rw [hsucc] at hmono
  simp only [Fin.eta] at hmono
  have hti := ht i
  omega

/-- Over any compact discrete alphabet `A`, the induced hyperspace homeomorphism
`(Dynamics.twoSidedShift A).nonemptyCompactsMap` on `TopologicalSpace.NonemptyCompacts (ℤ → A)`
equipped with the Hausdorff metric of `Dynamics.twoSidedShiftMetricSpace A` satisfies
`Dynamics.HasGluingOrbit`. -/
theorem hasGluingOrbit_nonemptyCompactsMap_twoSidedShift (A : Type*) [TopologicalSpace A]
    [DiscreteTopology A] [CompactSpace A] :
    HasGluingOrbit ⇑(twoSidedShift A).nonemptyCompactsMap := by
  rw [hasGluingOrbit_iff_finite (twoSidedShift A).nonemptyCompactsMap.continuous]
  intro ε hε
  classical
  obtain ⟨N, hN_lt⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < ε := exists_pow_lt_of_lt_one hε (by norm_num)
  let K : ℕ := (Finset.range N).sup fun m ↦ (intNatEquiv.symm m).natAbs
  let M : ℕ := 2 * K + 1
  refine ⟨M, by omega, fun r hr C ↦ ?_⟩
  let t : Fin r → ℕ := fun _ ↦ M
  let m : Fin r → ℕ := fun i ↦ (C i).2
  let s : Fin r → ℕ := finGluingStartTime m t
  let I : Fin r → Set ℤ := fun j ↦
    Set.Icc ((s j : ℤ) - (K : ℤ)) ((s j : ℤ) + (m j : ℤ) + (K : ℤ))
  have hI_uniq : ∀ {i j : Fin r} {n : ℤ}, n ∈ I i → n ∈ I j → i = j := by
    intro i j n hi hj
    rcases lt_trichotomy i.1 j.1 with hij | heq | hji
    · have hsep := finGluingStartTime_gap_lt m t (K := K) (fun _ ↦ le_rfl) hij
      simp only [I, s, Set.mem_Icc] at hi hj
      omega
    · exact Fin.ext heq
    · have hsep := finGluingStartTime_gap_lt m t (K := K) (fun _ ↦ le_rfl) hji
      simp only [I, s, Set.mem_Icc] at hi hj
      omega
  let P : Type _ := ∀ j : Fin r, ((C j).1 : Set (ℤ → A))
  have hP_compact_coord : ∀ j : Fin r, CompactSpace ((C j).1 : Set (ℤ → A)) :=
    fun j ↦ isCompact_iff_compactSpace.mp (C j).1.isCompact
  have hP_compact : CompactSpace P := Pi.compactSpace
  have hP_nonempty_coord : ∀ j : Fin r, Nonempty ((C j).1 : Set (ℤ → A)) :=
    fun j ↦ (C j).1.nonempty.to_subtype
  obtain ⟨x₀⟩ : Nonempty P := Pi.instNonempty
  let a₀ : A := (x₀ ⟨0, hr⟩).1 0
  let Φ : P → (ℤ → A) := fun x n ↦
    if h : ∃ j : Fin r, n ∈ I j then (x h.choose).1 (n - (s h.choose : ℤ)) else a₀
  have hΦ_mem : ∀ (x : P) (j : Fin r) (n : ℤ), n ∈ I j → Φ x n = (x j).1 (n - (s j : ℤ)) := by
    intro x j n hn
    have hex : ∃ i : Fin r, n ∈ I i := ⟨j, hn⟩
    have heq : hex.choose = j := hI_uniq hex.choose_spec hn
    dsimp only [Φ]
    rw [dite_eq_left hex, heq]
  have hΦ_cont : Continuous Φ := by
    refine continuous_pi fun n ↦ ?_
    by_cases h : ∃ j : Fin r, n ∈ I j
    · obtain ⟨j, hj⟩ := h
      have hfun : (fun x : P ↦ Φ x n) = fun x : P ↦ (x j).1 (n - (s j : ℤ)) :=
        funext fun x ↦ hΦ_mem x j n hj
      rw [hfun]
      exact (continuous_apply (n - (s j : ℤ))).comp
        (continuous_subtype_val.comp (continuous_apply j))
    · have hfun : (fun x : P ↦ Φ x n) = fun _ : P ↦ a₀ := funext fun x ↦ dite_eq_right h
      rw [hfun]
      exact continuous_const
  let K_trace : NonemptyCompacts (ℤ → A) :=
    ⟨⟨Set.range Φ, isCompact_range hΦ_cont⟩, Set.range_nonempty Φ⟩
  have hcoord_dist : ∀ (j : Fin r) (l : ℕ), l ≤ m j → ∀ x : P,
      dist ((⇑(twoSidedShift A))^[s j + l] (Φ x)) ((⇑(twoSidedShift A))^[l] (x j).1) ≤ ε := by
    intro j l hl x
    refine (dist_twoSidedShift_le_pow fun idx hidx ↦ ?_).trans hN_lt.le
    set q : ℤ := intNatEquiv.symm idx
    have hq_abs : q.natAbs ≤ K :=
      Finset.le_sup (f := fun u ↦ (intNatEquiv.symm u).natAbs) (Finset.mem_range.mpr hidx)
    have hq_mem : q + ((s j + l : ℕ) : ℤ) ∈ I j := by
      simp only [I, Set.mem_Icc]
      omega
    rw [twoSidedShift_iterate_apply, twoSidedShift_iterate_apply, hΦ_mem x j _ hq_mem]
    exact congrArg (x j).1 (by omega)
  refine ⟨t, fun _ ↦ ⟨Nat.succ_pos (2 * K), le_rfl⟩, K_trace, fun j l hl ↦ ?_⟩
  rw [NonemptyCompacts.dist_eq, (twoSidedShift A).coe_nonemptyCompactsMap_iterate,
    (twoSidedShift A).coe_nonemptyCompactsMap_iterate]
  refine Metric.hausdorffDist_le_of_mem_dist hε.le ?_ ?_
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨(⇑(twoSidedShift A))^[l] (x j).1, mem_image_of_mem _ (x j).2, hcoord_dist j l hl x⟩
  · rintro _ ⟨u, hu, rfl⟩
    let x : P := Function.update x₀ j ⟨u, hu⟩
    have hxj : (x j).1 = u := congrArg Subtype.val (Function.update_self j ⟨u, hu⟩ x₀)
    refine ⟨(⇑(twoSidedShift A))^[s j + l] (Φ x), mem_image_of_mem _ (mem_range_self x), ?_⟩
    rw [dist_comm, ← hxj]
    exact hcoord_dist j l hl x

/-- On `ℤ → Bool` equipped with `Dynamics.twoSidedShiftMetricSpace Bool`, the induced hyperspace
homeomorphism `(Dynamics.twoSidedShift Bool).nonemptyCompactsMap` has the gluing-orbit property. -/
theorem hasGluingOrbit_nonemptyCompactsMap_twoSidedShift_bool :
    HasGluingOrbit ⇑(twoSidedShift Bool).nonemptyCompactsMap :=
  hasGluingOrbit_nonemptyCompactsMap_twoSidedShift Bool

/-- Intended-domain joint non-vacuity witness on the infinite compact metric space `ℤ → Bool`
equipped with `Dynamics.twoSidedShiftMetricSpace Bool`: `(twoSidedShift Bool).nonemptyCompactsMap`
satisfies `HasGluingOrbit`, and consequently `twoSidedShift Bool` satisfies both `HasGluingOrbit`
and `IsTopologicallyMixing`. -/
theorem hasGluingOrbit_and_isTopologicallyMixing_twoSidedShift_bool :
    Infinite (ℤ → Bool) ∧
      HasGluingOrbit ⇑(twoSidedShift Bool).nonemptyCompactsMap ∧
      HasGluingOrbit ⇑(twoSidedShift Bool) ∧
      IsTopologicallyMixing ⇑(twoSidedShift Bool) := by
  have h2f := hasGluingOrbit_nonemptyCompactsMap_twoSidedShift_bool
  have hbase := hasGluingOrbit_and_isTopologicallyMixing_of_nonemptyCompactsMap
    (twoSidedShift Bool) h2f
  exact ⟨inferInstance, h2f, hbase.1, hbase.2⟩

end TwoSidedShiftHyperspace

end Papers.arxiv_2405_17574
