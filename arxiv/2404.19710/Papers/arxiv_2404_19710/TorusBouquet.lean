module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kosio Beshkov, Gaute T. Einevoll, "A rank
   decomposition for the topological classification of neural representations", arXiv:2404.19710
   (v3), https://arxiv.org/abs/2404.19710. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2404_19710.IntegralHomology
public import Papers.arxiv_2404_19710.TorusGrid
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-!
# General Circle-Wedge Homology and All-`(n, m)` Torus Bouquet Family (Table 3)

This module proves a general singular-homology theorem for any finite one-point wedge of circles in
a Hausdorff space over any principal ideal domain `R` (`wedgeCircles_homology_pid`), constructs an
explicit parameterized family `torus2Bouquet n m ⊆ torus2` of `n` meridian-like loops and `m`
longitude-like loops intersecting pairwise only at a single common basepoint for all `n, m : ℕ`, and
computes its exact integral (`ℤ`), PID (`R`), and field (`K`) relative homology groups in
`(torus2, torus2Bouquet n m)` for all `1 ≤ n, 1 ≤ m` (Appendix Section 7.4, Table 3 of
`arXiv:2404.19710v3`).

## Main declarations

* `Papers.arxiv_2404_19710.wedgeUnion`, `Papers.arxiv_2404_19710.wedgeCircles_homology_pid`:
  a finite one-point wedge of `K` circles in a Hausdorff space has `H₀ ≅ R`, `H₁ ≅ R^K`, and
  `H_{≥2} = 0` over any PID `R`.
* `Papers.arxiv_2404_19710.torus2Bouquet`: concrete family of `n + m` loops in `T²` glued at a
  single common basepoint `torus2BasePt`, with `n` loops in the `(1, 0)` homology class and `m`
  loops in the `(0, 1)` homology class.
* `Papers.arxiv_2404_19710.torus2Bouquet_homology_pid`: `H₀ ≅ R`, `H₁ ≅ R^{n+m}`, `H_{≥2} = 0`.
* `Papers.arxiv_2404_19710.torus2Bouquet_relativeHomology_pid`,
  `Papers.arxiv_2404_19710.torus2Bouquet_relativeHomology_int`,
  `Papers.arxiv_2404_19710.torus2Bouquet_relativeHomologyRankProfile`: exact relative homology
  `H₁(T², torus2Bouquet n m; ℤ) = 0` and `H₂(T², torus2Bouquet n m; ℤ) ≅ ℤ^{n + m - 1}` for
  all `1 ≤ n, 1 ≤ m`.
-/

public section

namespace Papers.arxiv_2404_19710

open CategoryTheory Limits AlgebraicTopology Metric NormedSpace
open scoped unitInterval EuclideanSpace

/-! ### 1. Antipodal Punctured-Circle Retraction and General Wedge-of-Circles Homology -/

section WedgeCircles

private noncomputable def antipodalPoint (p : TopCat.sphere.{0} 1) : TopCat.sphere.{0} 1 :=
  ⟨⟨-p.down.1, by simp [norm_neg]⟩⟩

private theorem sphere_down_norm_eq_one (z : TopCat.sphere.{0} 1) :
    ‖z.down.1‖ = 1 :=
  mem_sphere_zero_iff_norm.mp z.down.2

private theorem antipodalPoint_ne (p : TopCat.sphere.{0} 1) : antipodalPoint p ≠ p := by
  intro h
  have hv : -p.down.1 = p.down.1 := congrArg (fun q : TopCat.sphere.{0} 1 ↦ q.down.1) h
  have hz : p.down.1 = 0 := by
    have h2 : (2 : ℝ) • p.down.1 = 0 := by
      calc
        (2 : ℝ) • p.down.1 = p.down.1 + p.down.1 := two_smul ℝ _
        _ = p.down.1 + (-p.down.1) := by rw [hv]
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hn := sphere_down_norm_eq_one p
  rw [hz, norm_zero] at hn
  norm_num at hn

private noncomputable def antipodalVec (p₀ : TopCat.sphere.{0} 1) (t : unitInterval)
    (z : TopCat.sphere.{0} 1) : EuclideanSpace ℝ (Fin 2) :=
  (1 - (t : ℝ)) • z.down.1 + (t : ℝ) • p₀.down.1

private theorem continuous_sphereDownVec' :
    Continuous (fun z : ↥(TopCat.sphere.{0} 1) ↦ z.down.1) :=
  continuous_subtype_val.comp continuous_uliftDown

private theorem continuous_antipodalVec (p₀ : TopCat.sphere.{0} 1) :
    Continuous (fun q : unitInterval × {z : ↥(TopCat.sphere.{0} 1) // z ≠ antipodalPoint p₀} ↦
      antipodalVec p₀ q.1 q.2.1) := by
  have ht : Continuous (fun q : unitInterval ×
      {z : ↥(TopCat.sphere.{0} 1) // z ≠ antipodalPoint p₀} ↦ (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hsnd : Continuous (fun q : unitInterval ×
      {z : ↥(TopCat.sphere.{0} 1) // z ≠ antipodalPoint p₀} ↦ q.2) := continuous_snd
  have hz : Continuous (fun q : unitInterval ×
      {z : ↥(TopCat.sphere.{0} 1) // z ≠ antipodalPoint p₀} ↦ q.2.1.down.1) :=
    continuous_sphereDownVec'.comp (continuous_subtype_val.comp hsnd)
  exact ((continuous_const.sub ht).smul hz).add (ht.smul continuous_const)

private theorem antipodalVec_ne_zero (p₀ : TopCat.sphere.{0} 1) (t : unitInterval)
    (z : TopCat.sphere.{0} 1) (hz : z ≠ antipodalPoint p₀) :
    antipodalVec p₀ t z ≠ 0 := by
  intro h0
  have heq : (1 - (t : ℝ)) • z.down.1 = -((t : ℝ) • p₀.down.1) := eq_neg_of_add_eq_zero_left h0
  have hnorm := congrArg norm heq
  rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
    Real.norm_of_nonneg t.2.1, sphere_down_norm_eq_one z, sphere_down_norm_eq_one p₀,
    mul_one, mul_one] at hnorm
  have ht : (t : ℝ) = 1 / 2 := by linarith
  have heq' : (1 / 2 : ℝ) • z.down.1 = -((1 / 2 : ℝ) • p₀.down.1) := by
    rwa [ht, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at heq
  have hz_eq : z.down.1 = -p₀.down.1 := by
    have h2 : (1 / 2 : ℝ) • z.down.1 = (1 / 2 : ℝ) • (-p₀.down.1) := by
      simpa [smul_neg] using heq'
    exact smul_right_injective (EuclideanSpace ℝ (Fin 2)) (by norm_num : (1 / 2 : ℝ) ≠ 0) h2
  exact hz (ULift.ext (Subtype.ext hz_eq))

private noncomputable def antipodalMap (p₀ : TopCat.sphere.{0} 1) :
    C(unitInterval × {z : ↥(TopCat.sphere.{0} 1) // z ≠ antipodalPoint p₀},
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  TauCeti.normalizeToSphere
    (fun q : unitInterval × {z : ↥(TopCat.sphere.{0} 1) // z ≠ antipodalPoint p₀} ↦
      antipodalVec p₀ q.1 q.2.1)
    (continuous_antipodalVec p₀)
    (fun q ↦ antipodalVec_ne_zero p₀ q.1 q.2.1 q.2.2)

private noncomputable def antipodalRetract (p₀ : TopCat.sphere.{0} 1) (t : unitInterval)
    (z : TopCat.sphere.{0} 1) (hz : z ≠ antipodalPoint p₀) : TopCat.sphere.{0} 1 :=
  ⟨antipodalMap p₀ (t, ⟨z, hz⟩)⟩

private theorem antipodalRetract_down_val (p₀ : TopCat.sphere.{0} 1) (t : unitInterval)
    (z : TopCat.sphere.{0} 1) (hz : z ≠ antipodalPoint p₀) :
    (antipodalRetract p₀ t z hz).down.1 = NormedSpace.normalize (antipodalVec p₀ t z) := by
  change ((antipodalMap p₀ (t, ⟨z, hz⟩) : EuclideanSpace ℝ (Fin 2))) = _
  rw [antipodalMap, TauCeti.coe_normalizeToSphere_apply]

private theorem antipodalRetract_ne_antipodal (p₀ : TopCat.sphere.{0} 1) (t : unitInterval)
    (z : TopCat.sphere.{0} 1) (hz : z ≠ antipodalPoint p₀) :
    antipodalRetract p₀ t z hz ≠ antipodalPoint p₀ := by
  intro h
  have hv : NormedSpace.normalize (antipodalVec p₀ t z) = -p₀.down.1 := by
    rw [← antipodalRetract_down_val p₀ t z hz]
    exact congrArg (fun q : TopCat.sphere.{0} 1 ↦ q.down.1) h
  have hne : antipodalVec p₀ t z ≠ 0 := antipodalVec_ne_zero p₀ t z hz
  have hnorm_pos : 0 < ‖antipodalVec p₀ t z‖ := norm_pos_iff.mpr hne
  have hv_eq : antipodalVec p₀ t z = -(‖antipodalVec p₀ t z‖ • p₀.down.1) := by
    calc
      antipodalVec p₀ t z = ‖antipodalVec p₀ t z‖ • NormedSpace.normalize (antipodalVec p₀ t z) :=
        (norm_smul_normalize _).symm
      _ = ‖antipodalVec p₀ t z‖ • (-p₀.down.1) := by rw [hv]
      _ = -(‖antipodalVec p₀ t z‖ • p₀.down.1) := smul_neg _ _
  have heq : (1 - (t : ℝ)) • z.down.1 = -(((t : ℝ) + ‖antipodalVec p₀ t z‖) • p₀.down.1) := by
    have h1 : (1 - (t : ℝ)) • z.down.1 + (t : ℝ) • p₀.down.1 =
        -(‖antipodalVec p₀ t z‖ • p₀.down.1) := hv_eq
    calc
      (1 - (t : ℝ)) • z.down.1 = -(‖antipodalVec p₀ t z‖ • p₀.down.1) - (t : ℝ) • p₀.down.1 :=
        eq_sub_of_add_eq h1
      _ = -(((t : ℝ) + ‖antipodalVec p₀ t z‖) • p₀.down.1) := by
        rw [add_smul]; abel
  have hnorm := congrArg norm heq
  rw [norm_neg, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2),
    Real.norm_of_nonneg (add_nonneg t.2.1 hnorm_pos.le), sphere_down_norm_eq_one z,
    sphere_down_norm_eq_one p₀, mul_one, mul_one] at hnorm
  have h1mt_pos : 0 < 1 - (t : ℝ) := by linarith [t.2.1]
  rw [← hnorm] at heq
  have hz_eq : z.down.1 = -p₀.down.1 :=
    smul_right_injective (EuclideanSpace ℝ (Fin 2)) h1mt_pos.ne'
      (by simpa [smul_neg] using heq)
  exact hz (ULift.ext (Subtype.ext hz_eq))

private theorem antipodalRetract_zero (p₀ : TopCat.sphere.{0} 1)
    (z : TopCat.sphere.{0} 1) (hz : z ≠ antipodalPoint p₀) :
    antipodalRetract p₀ 0 z hz = z := by
  refine ULift.ext (Subtype.ext ?_)
  rw [antipodalRetract_down_val]
  have hv : antipodalVec p₀ 0 z = z.down.1 := by
    simp [antipodalVec]
  rw [hv, NormedSpace.normalize, sphere_down_norm_eq_one, inv_one, one_smul]

private theorem antipodalRetract_one (p₀ : TopCat.sphere.{0} 1)
    (z : TopCat.sphere.{0} 1) (hz : z ≠ antipodalPoint p₀) :
    antipodalRetract p₀ 1 z hz = p₀ := by
  refine ULift.ext (Subtype.ext ?_)
  rw [antipodalRetract_down_val]
  have hv : antipodalVec p₀ 1 z = p₀.down.1 := by
    simp [antipodalVec]
  rw [hv, NormedSpace.normalize, sphere_down_norm_eq_one, inv_one, one_smul]

private theorem antipodalRetract_fixed (p₀ : TopCat.sphere.{0} 1) (t : unitInterval) :
    antipodalRetract p₀ t p₀ (antipodalPoint_ne p₀).symm = p₀ := by
  refine ULift.ext (Subtype.ext ?_)
  rw [antipodalRetract_down_val]
  have hv : antipodalVec p₀ t p₀ = p₀.down.1 := by
    simp only [antipodalVec]
    rw [← add_smul, sub_add_cancel, one_smul]
  rw [hv, NormedSpace.normalize, sphere_down_norm_eq_one, inv_one, one_smul]

/-- Finite one-point wedge union `{basePt} ∪ ⋃ i, Set.range (φ i)` inside `X`. -/
def wedgeUnion {X : TopCat.{0}} (basePt : X) {K : ℕ}
    (φ : Fin K → TopCat.sphere.{0} 1 → X) : Set X :=
  {basePt} ∪ ⋃ i : Fin K, Set.range (φ i)

private def wedgePartial {X : TopCat.{0}} (basePt : X) {K : ℕ}
    (φ : Fin K → TopCat.sphere.{0} 1 → X) (k : ℕ) : Set X :=
  {basePt} ∪ ⋃ (i : Fin K) (_ : i.1 < k), Set.range (φ i)

private theorem wedgePartial_zero {X : TopCat.{0}} (basePt : X) {K : ℕ}
    (φ : Fin K → TopCat.sphere.{0} 1 → X) :
    wedgePartial basePt φ 0 = {basePt} := by
  ext x; simp [wedgePartial]

private theorem wedgePartial_eq_union {X : TopCat.{0}} (basePt : X) {K : ℕ}
    (φ : Fin K → TopCat.sphere.{0} 1 → X) :
    wedgePartial basePt φ K = wedgeUnion basePt φ := by
  ext x
  simp only [wedgePartial, wedgeUnion, Set.mem_union, Set.mem_iUnion, Fin.isLt, Set.iUnion_true]

private theorem wedgePartial_succ {X : TopCat.{0}} (basePt : X) {K : ℕ}
    (φ : Fin K → TopCat.sphere.{0} 1 → X) {k : ℕ} (hk : k < K) :
    wedgePartial basePt φ (k + 1) = wedgePartial basePt φ k ∪ Set.range (φ ⟨k, hk⟩) := by
  ext x
  simp only [wedgePartial, Set.mem_union, Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro (h | ⟨i, hi, y, rfl⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
      · exact Or.inl (Or.inr ⟨i, hik, y, rfl⟩)
      · exact Or.inr ⟨y, rfl⟩
  · rintro ((h | ⟨i, hik, y, rfl⟩) | ⟨y, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨i, Nat.lt_succ_of_lt hik, y, rfl⟩
    · exact Or.inr ⟨⟨k, hk⟩, Nat.lt_succ_self k, y, rfl⟩

private theorem contractibleSpace_singleton' {X : Type*} [TopologicalSpace X] (p : X) :
    ContractibleSpace ({p} : Set X) := by
  let e : ({p} : Set X) ≃ₜ Unit :=
    { toFun := fun _ ↦ ()
      invFun := fun _ ↦ ⟨p, rfl⟩
      left_inv := fun x ↦ Subtype.ext x.2.symm
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_const
      continuous_invFun := continuous_const }
  exact e.contractibleSpace

private theorem isClosed_wedgePartial {X : TopCat.{0}} [T2Space X] (basePt : X) {K : ℕ}
    (φ : Fin K → TopCat.sphere.{0} 1 → X) (hcont : ∀ i, Continuous (φ i)) (k : ℕ) :
    IsClosed (wedgePartial basePt φ k) := by
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have : CompactSpace (TopCat.sphere.{0} 1) := Homeomorph.ulift.symm.compactSpace
  refine isClosed_singleton.union ?_
  refine isClosed_iUnion_of_finite fun i ↦ ?_
  by_cases hik : i.1 < k
  · simp only [hik, Set.iUnion_true]
    exact (isCompact_range (hcont i)).isClosed
  · simp only [hik, Set.iUnion_of_empty, isClosed_empty]

private theorem pathConnectedSpace_wedgePartial {X : TopCat.{0}} (basePt : X)
    (p₀ : TopCat.sphere.{0} 1) {K : ℕ} (φ : Fin K → TopCat.sphere.{0} 1 → X)
    (hcont : ∀ i, Continuous (φ i)) (hbase : ∀ i, φ i p₀ = basePt) :
    ∀ k ≤ K, PathConnectedSpace (TopCat.of ↥(wedgePartial basePt φ k)) := by
  intro k hk
  induction k with
  | zero =>
    rw [wedgePartial_zero]
    have : ContractibleSpace ↥({basePt} : Set X) := contractibleSpace_singleton' basePt
    exact inferInstance
  | succ k ih =>
    rw [wedgePartial_succ basePt φ hk]
    have := ih (Nat.le_of_lt hk)
    have : PathConnectedSpace ↥(Set.range (φ ⟨k, hk⟩)) :=
      isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_range (hcont ⟨k, hk⟩))
    have hinter : (wedgePartial basePt φ k ∩ Set.range (φ ⟨k, hk⟩)).Nonempty :=
      ⟨basePt, Or.inl rfl, ⟨p₀, hbase ⟨k, hk⟩⟩⟩
    exact pathConnectedSpace_union_of_nonempty_inter hinter

private theorem wedgePartial_inter_eq_base {X : TopCat.{0}} (basePt : X)
    (p₀ : TopCat.sphere.{0} 1) {K : ℕ} (φ : Fin K → TopCat.sphere.{0} 1 → X)
    (hbase : ∀ i, φ i p₀ = basePt)
    (hdisj : ∀ i j x y, i ≠ j → φ i x = φ j y → x = p₀ ∧ y = p₀)
    {k : ℕ} (hk : k < K) {x : X} (hxA : x ∈ wedgePartial basePt φ k)
    (hxL : x ∈ Set.range (φ ⟨k, hk⟩)) : x = basePt := by
  rcases hxL with ⟨y, rfl⟩
  rcases hxA with hbase_x | hx_uni
  · exact hbase_x
  · rcases Set.mem_iUnion.mp hx_uni with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hi with ⟨hik, hz⟩
    rcases hz with ⟨z, hz⟩
    have hne : i ≠ ⟨k, hk⟩ := fun heq ↦ by
      have hv := congrArg Fin.val heq
      dsimp at hv
      omega
    have hxy := hdisj i ⟨k, hk⟩ z y hne hz
    rw [← hz, hxy.1, hbase i]

private theorem wedgePartial_inter_param {X : TopCat.{0}} (basePt : X)
    (p₀ : TopCat.sphere.{0} 1) {K : ℕ} (φ : Fin K → TopCat.sphere.{0} 1 → X)
    (hinj : ∀ i, Function.Injective (φ i)) (hbase : ∀ i, φ i p₀ = basePt)
    (hdisj : ∀ i j x y, i ≠ j → φ i x = φ j y → x = p₀ ∧ y = p₀)
    {k : ℕ} (hk : k < K) {z : TopCat.sphere.{0} 1}
    (hzA : φ ⟨k, hk⟩ z ∈ wedgePartial basePt φ k) : z = p₀ := by
  have hb := wedgePartial_inter_eq_base basePt p₀ φ hbase hdisj hk hzA ⟨z, rfl⟩
  exact hinj ⟨k, hk⟩ (hb.trans (hbase ⟨k, hk⟩).symm)

private theorem wedgePartial_succ_homology_pid
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {X : TopCat.{0}} [T2Space X] (basePt : X) (p₀ : TopCat.sphere.{0} 1) {K : ℕ}
    (φ : Fin K → TopCat.sphere.{0} 1 → X) (hcont : ∀ i, Continuous (φ i))
    (hinj : ∀ i, Function.Injective (φ i)) (hbase : ∀ i, φ i p₀ = basePt)
    (hdisj : ∀ i j x y, i ≠ j → φ i x = φ j y → x = p₀ ∧ y = p₀)
    {k : ℕ} (hk : k < K)
    (hA0fr : Module.Free R (subspaceHomology R (wedgePartial basePt φ k) 0))
    (hA0f : Module.Finite R (subspaceHomology R (wedgePartial basePt φ k) 0))
    (hA0 : Module.finrank R (subspaceHomology R (wedgePartial basePt φ k) 0) = 1)
    (hA1fr : Module.Free R (subspaceHomology R (wedgePartial basePt φ k) 1))
    (hA1f : Module.Finite R (subspaceHomology R (wedgePartial basePt φ k) 1))
    (hA1 : Module.finrank R (subspaceHomology R (wedgePartial basePt φ k) 1) = k)
    (hAge2 : ∀ d ≥ 2, IsZero (subspaceHomology R (wedgePartial basePt φ k) d)) :
    Module.Free R (subspaceHomology R (wedgePartial basePt φ (k + 1)) 0) ∧
      Module.Finite R (subspaceHomology R (wedgePartial basePt φ (k + 1)) 0) ∧
      Module.finrank R (subspaceHomology R (wedgePartial basePt φ (k + 1)) 0) = 1 ∧
      Module.Free R (subspaceHomology R (wedgePartial basePt φ (k + 1)) 1) ∧
      Module.Finite R (subspaceHomology R (wedgePartial basePt φ (k + 1)) 1) ∧
      Module.finrank R (subspaceHomology R (wedgePartial basePt φ (k + 1)) 1) = k + 1 ∧
      (∀ d ≥ 2, IsZero (subspaceHomology R (wedgePartial basePt φ (k + 1)) d)) := by
  let A := wedgePartial basePt φ k
  let Lk := Set.range (φ ⟨k, hk⟩)
  let Y := TopCat.of ↥(wedgePartial basePt φ (k + 1))
  have hYeq : wedgePartial basePt φ (k + 1) = A ∪ Lk := wedgePartial_succ basePt φ hk
  have : PathConnectedSpace Y :=
    pathConnectedSpace_wedgePartial basePt p₀ φ hcont hbase (k + 1) hk
  have : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have : CompactSpace (TopCat.sphere.{0} 1) := Homeomorph.ulift.symm.compactSpace
  have : T2Space (TopCat.sphere.{0} 1) := Homeomorph.ulift.symm.t2Space
  let eL : TopCat.sphere.{0} 1 ≃ₜ ↥Lk :=
    ((hcont ⟨k, hk⟩).isClosedEmbedding (hinj ⟨k, hk⟩)).isEmbedding.toHomeomorph
  have heL_apply : ∀ z : TopCat.sphere.{0} 1, (eL z).1 = φ ⟨k, hk⟩ z := fun _ ↦ rfl
  let p₁ := antipodalPoint p₀
  let anti : X := φ ⟨k, hk⟩ p₁
  have hanti_not_A : anti ∉ A := fun h ↦
    antipodalPoint_ne p₀ (wedgePartial_inter_param basePt p₀ φ hinj hbase hdisj hk h)
  let U : Set Y := {y | y.1 ∉ A}
  let V : Set Y := {y | y.1 ≠ anti}
  have hU_open : IsOpen U :=
    (isClosed_wedgePartial basePt φ hcont k).preimage continuous_subtype_val |>.isOpen_compl
  have hV_open : IsOpen V :=
    isClosed_singleton.preimage continuous_subtype_val |>.isOpen_compl
  have hUV : U ∪ V = Set.univ := by
    ext y
    refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    by_cases hyA : y.1 ∈ A
    · exact Or.inr fun h ↦ hanti_not_A (h ▸ hyA)
    · exact Or.inl hyA
  have hU_in_L : ∀ y : ↥U, y.1.1 ∈ Lk := fun y ↦
    ((Set.ext_iff.mp hYeq _).mp y.1.2).resolve_left y.2
  have hU_ne_p₀ : ∀ y : ↥U, eL.symm ⟨y.1.1, hU_in_L y⟩ ≠ p₀ := fun y h ↦
    y.2 (by
      have heq := congrArg (fun z : ↥Lk ↦ z.1) (eL.apply_symm_apply ⟨y.1.1, hU_in_L y⟩)
      rw [h, heL_apply p₀, hbase ⟨k, hk⟩] at heq
      rw [← heq]
      exact Or.inl rfl)
  let q1 : Fin 1 → TopCat.sphere.{0} 1 := ![p₀]
  have hq1_inj : Function.Injective q1 := Function.injective_of_subsingleton q1
  have hU_mem_q1 : ∀ y : ↥U, eL.symm ⟨y.1.1, hU_in_L y⟩ ∈ (Set.range q1)ᶜ := by
    rintro y ⟨i, hi⟩
    have hqi : q1 i = p₀ := by fin_cases i; rfl
    exact hU_ne_p₀ y (hi.symm.trans hqi)
  have hU_inv_Y : ∀ z : ↥((Set.range q1)ᶜ),
      φ ⟨k, hk⟩ z.1 ∈ wedgePartial basePt φ (k + 1) := fun z ↦
    (Set.ext_iff.mp hYeq _).mpr (Or.inr ⟨z.1, rfl⟩)
  have hU_inv_U : ∀ z : ↥((Set.range q1)ᶜ),
      (⟨φ ⟨k, hk⟩ z.1, hU_inv_Y z⟩ : ↥Y) ∈ U := fun z hA ↦
    z.2 ⟨0, (wedgePartial_inter_param basePt p₀ φ hinj hbase hdisj hk hA).symm⟩
  let eU_circle : ↥U ≃ₜ ↥((Set.range q1)ᶜ) :=
    { toFun := fun y ↦ ⟨eL.symm ⟨y.1.1, hU_in_L y⟩, hU_mem_q1 y⟩
      invFun := fun z ↦ ⟨⟨φ ⟨k, hk⟩ z.1, hU_inv_Y z⟩, hU_inv_U z⟩
      left_inv := fun y ↦ by
        apply Subtype.ext; apply Subtype.ext
        change φ ⟨k, hk⟩ (eL.symm ⟨y.1.1, hU_in_L y⟩) = y.1.1
        rw [← heL_apply]
        exact congrArg Subtype.val (eL.apply_symm_apply ⟨y.1.1, hU_in_L y⟩)
      right_inv := fun z ↦ by
        apply Subtype.ext
        exact eL.symm_apply_apply z.1
      continuous_toFun :=
        (eL.symm.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk hU_in_L)).subtype_mk
          hU_mem_q1
      continuous_invFun :=
        (((hcont ⟨k, hk⟩).comp continuous_subtype_val).subtype_mk hU_inv_Y).subtype_mk
          hU_inv_U }
  let eU_fin := eU_circle.trans (sphereComplHomeomorph (by omega : 1 ≤ 1) q1 hq1_inj)
  rcases subspaceHomology_of_homeomorph_fin_prod_Ioo (R := R) eU_fin with
    ⟨h0Ufr, h0Uf, h0U, hUZ⟩
  have : Subsingleton (subspaceHomology R U 1) :=
    ModuleCat.isZero_iff_subsingleton.mp (hUZ 1 le_rfl)
  have h1Ufr : Module.Free R (subspaceHomology R U 1) := inferInstance
  have h1Uf : Module.Finite R (subspaceHomology R U 1) := inferInstance
  have h1U : Module.finrank R (subspaceHomology R U 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  let q2 : Fin 2 → TopCat.sphere.{0} 1 := ![p₀, p₁]
  have hq2_inj : Function.Injective q2 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij.symm (antipodalPoint_ne p₀)
    · exact absurd hij (antipodalPoint_ne p₀)
    · rfl
  have hUV_in_L : ∀ y : ↥(U ∩ V), y.1.1 ∈ Lk := fun y ↦ hU_in_L ⟨y.1, y.2.1⟩
  have hUV_mem_q2 : ∀ y : ↥(U ∩ V), eL.symm ⟨y.1.1, hUV_in_L y⟩ ∈ (Set.range q2)ᶜ := by
    rintro y ⟨i, hi⟩
    fin_cases i
    · have hqi : q2 0 = p₀ := rfl
      exact hU_ne_p₀ ⟨y.1, y.2.1⟩ (hi.symm.trans hqi)
    · have heq := congrArg (fun z : ↥Lk ↦ z.1) (eL.apply_symm_apply ⟨y.1.1, hUV_in_L y⟩)
      have hqi : q2 1 = p₁ := rfl
      change q2 1 = eL.symm ⟨y.1.1, hUV_in_L y⟩ at hi
      rw [← hi, hqi, heL_apply p₁] at heq
      exact y.2.2 heq.symm
  have hUV_inv_Y : ∀ z : ↥((Set.range q2)ᶜ),
      φ ⟨k, hk⟩ z.1 ∈ wedgePartial basePt φ (k + 1) := fun z ↦
    (Set.ext_iff.mp hYeq _).mpr (Or.inr ⟨z.1, rfl⟩)
  have hUV_inv_UV : ∀ z : ↥((Set.range q2)ᶜ),
      (⟨φ ⟨k, hk⟩ z.1, hUV_inv_Y z⟩ : ↥Y) ∈ U ∩ V := fun z ↦
    ⟨fun hA ↦ z.2 ⟨0, (wedgePartial_inter_param basePt p₀ φ hinj hbase hdisj hk hA).symm⟩,
     fun hanti ↦ z.2 ⟨1, (hinj ⟨k, hk⟩ hanti).symm⟩⟩
  let eUV_circle : ↥(U ∩ V) ≃ₜ ↥((Set.range q2)ᶜ) :=
    { toFun := fun y ↦ ⟨eL.symm ⟨y.1.1, hUV_in_L y⟩, hUV_mem_q2 y⟩
      invFun := fun z ↦ ⟨⟨φ ⟨k, hk⟩ z.1, hUV_inv_Y z⟩, hUV_inv_UV z⟩
      left_inv := fun y ↦ by
        apply Subtype.ext; apply Subtype.ext
        change φ ⟨k, hk⟩ (eL.symm ⟨y.1.1, hUV_in_L y⟩) = y.1.1
        rw [← heL_apply]
        exact congrArg Subtype.val (eL.apply_symm_apply ⟨y.1.1, hUV_in_L y⟩)
      right_inv := fun z ↦ by
        apply Subtype.ext
        exact eL.symm_apply_apply z.1
      continuous_toFun :=
        (eL.symm.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk hUV_in_L)).subtype_mk
          hUV_mem_q2
      continuous_invFun :=
        (((hcont ⟨k, hk⟩).comp continuous_subtype_val).subtype_mk hUV_inv_Y).subtype_mk
          hUV_inv_UV }
  let eUV_fin := eUV_circle.trans (sphereComplHomeomorph (by omega : 1 ≤ 2) q2 hq2_inj)
  rcases subspaceHomology_of_homeomorph_fin_prod_Ioo (R := R) eUV_fin with
    ⟨h0UVfr, h0UVf, h0UV, hUVZ⟩
  classical
  have hz_ne_p₁ : ∀ (y : ↥V) (hyL : y.1.1 ∈ Lk), eL.symm ⟨y.1.1, hyL⟩ ≠ p₁ := fun y hyL h ↦ by
    have heq := congrArg (fun w : ↥Lk ↦ w.1) (eL.apply_symm_apply ⟨y.1.1, hyL⟩)
    rw [h, heL_apply p₁] at heq
    exact y.2 heq.symm
  let vRetractFun : unitInterval × ↥V → ↥V := fun q_pt ↦
    if hyL : q_pt.2.1.1 ∈ Lk then
      let z := eL.symm ⟨q_pt.2.1.1, hyL⟩
      let hz := hz_ne_p₁ q_pt.2 hyL
      let z' := antipodalRetract p₀ q_pt.1 z hz
      ⟨⟨φ ⟨k, hk⟩ z', (Set.ext_iff.mp hYeq _).mpr (Or.inr ⟨z', rfl⟩)⟩,
        fun hanti ↦ antipodalRetract_ne_antipodal p₀ q_pt.1 z hz (hinj ⟨k, hk⟩ hanti)⟩
    else q_pt.2
  have hvRetract_cont : Continuous vRetractFun := by
    let K₁ : Set (unitInterval × ↥V) := {q_pt | q_pt.2.1.1 ∈ Lk}
    let K₂ : Set (unitInterval × ↥V) := {q_pt | q_pt.2.1.1 ∈ A}
    have hK₁_cl : IsClosed K₁ :=
      (isCompact_range (hcont ⟨k, hk⟩)).isClosed.preimage
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    have hK₂_cl : IsClosed K₂ :=
      (isClosed_wedgePartial basePt φ hcont k).preimage
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
    have hK_univ : K₁ ∪ K₂ = Set.univ := by
      ext q_pt
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      have hm : q_pt.2.1.1 ∈ A ∪ Lk := (Set.ext_iff.mp hYeq _).mp q_pt.2.1.2
      rcases hm with hA | hL <;> [exact Or.inr hA; exact Or.inl hL]
    let f₁ : K₁ → ↥V := fun u ↦
      let z := eL.symm ⟨u.1.2.1.1, u.2⟩
      let hz := hz_ne_p₁ u.1.2 u.2
      let z' := antipodalRetract p₀ u.1.1 z hz
      ⟨⟨φ ⟨k, hk⟩ z', (Set.ext_iff.mp hYeq _).mpr (Or.inr ⟨z', rfl⟩)⟩,
        fun hanti ↦ antipodalRetract_ne_antipodal p₀ u.1.1 z hz (hinj ⟨k, hk⟩ hanti)⟩
    have hf₁_cont : Continuous f₁ := by
      refine (Continuous.subtype_mk ?_ _).subtype_mk _
      refine (hcont ⟨k, hk⟩).comp ?_
      refine continuous_uliftUp.comp ((antipodalMap p₀).continuous.comp ?_)
      refine Continuous.prodMk (continuous_fst.comp continuous_subtype_val) ?_
      refine Continuous.subtype_mk ?_ _
      exact eL.symm.continuous.comp
        ((continuous_subtype_val.comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val))).subtype_mk _)
    have hcon₁ : ContinuousOn vRetractFun K₁ := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine hf₁_cont.congr fun u ↦ ?_
      have huL : u.1.2.1.1 ∈ Lk := u.2
      change f₁ u = vRetractFun u.1
      dsimp only [vRetractFun]
      split_ifs
      rfl
    have hcon₂ : ContinuousOn vRetractFun K₂ := by
      refine continuous_snd.continuousOn.congr fun q_pt hq_pt ↦ ?_
      have hqA : q_pt.2.1.1 ∈ A := hq_pt
      dsimp only [vRetractFun]
      split_ifs with hL
      · have hb := wedgePartial_inter_eq_base basePt p₀ φ hbase hdisj hk hqA hL
        have hz_eq : eL.symm ⟨q_pt.2.1.1, hL⟩ = p₀ := by
          apply eL.injective
          apply Subtype.ext
          rw [congrArg Subtype.val (eL.apply_symm_apply ⟨q_pt.2.1.1, hL⟩), heL_apply, hbase, hb]
        apply Subtype.ext; apply Subtype.ext
        have hfix : antipodalRetract p₀ q_pt.1 (eL.symm ⟨q_pt.2.1.1, hL⟩)
            (hz_ne_p₁ q_pt.2 hL) = p₀ := by
          have hs : (⟨eL.symm ⟨q_pt.2.1.1, hL⟩, hz_ne_p₁ q_pt.2 hL⟩ :
              {z // z ≠ antipodalPoint p₀}) = ⟨p₀, (antipodalPoint_ne p₀).symm⟩ :=
            Subtype.ext hz_eq
          change (⟨antipodalMap p₀ (q_pt.1, ⟨eL.symm ⟨q_pt.2.1.1, hL⟩, hz_ne_p₁ q_pt.2 hL⟩)⟩ :
            TopCat.sphere.{0} 1) = p₀
          rw [hs]
          exact antipodalRetract_fixed p₀ q_pt.1
        change φ ⟨k, hk⟩ (antipodalRetract p₀ q_pt.1 (eL.symm ⟨q_pt.2.1.1, hL⟩)
          (hz_ne_p₁ q_pt.2 hL)) = q_pt.2.1.1
        rw [hfix, hbase ⟨k, hk⟩]
        exact hb.symm
      · rfl
    rw [← continuousOn_univ, ← hK_univ]
    exact hcon₁.union_of_isClosed hcon₂ hK₁_cl hK₂_cl
  have hv_one_mem : ∀ y : ↥V, (vRetractFun (1, y)).1.1 ∈ A := fun y ↦ by
    dsimp only [vRetractFun]
    split_ifs with hL
    · have h1 := antipodalRetract_one p₀ (eL.symm ⟨y.1.1, hL⟩) (hz_ne_p₁ y hL)
      change φ ⟨k, hk⟩ (antipodalRetract p₀ 1 (eL.symm ⟨y.1.1, hL⟩) (hz_ne_p₁ y hL)) ∈ A
      rw [h1, hbase ⟨k, hk⟩]
      exact Or.inl rfl
    · exact ((Set.ext_iff.mp hYeq _).mp y.1.2).resolve_right hL
  have hv_zero : ∀ y : ↥V, vRetractFun (0, y) = y := fun y ↦ by
    dsimp only [vRetractFun]
    split_ifs with hL
    · apply Subtype.ext; apply Subtype.ext
      have h0 := antipodalRetract_zero p₀ (eL.symm ⟨y.1.1, hL⟩) (hz_ne_p₁ y hL)
      change φ ⟨k, hk⟩ (antipodalRetract p₀ 0 (eL.symm ⟨y.1.1, hL⟩) (hz_ne_p₁ y hL)) = y.1.1
      rw [h0]
      exact congrArg Subtype.val (eL.apply_symm_apply ⟨y.1.1, hL⟩)
    · rfl
  let eVA : ContinuousMap.HomotopyEquiv ↥V ↥A :=
    { toFun :=
        ⟨fun y ↦ ⟨(vRetractFun (1, y)).1.1, hv_one_mem y⟩,
          (continuous_subtype_val.comp (continuous_subtype_val.comp
            (hvRetract_cont.comp (Continuous.prodMk continuous_const continuous_id)))).subtype_mk _⟩
      invFun :=
        ⟨fun a ↦ ⟨⟨a.1, (Set.ext_iff.mp hYeq _).mpr (Or.inl a.2)⟩,
            fun hanti ↦ hanti_not_A (hanti ▸ a.2)⟩,
          (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
      left_inv := ⟨(ContinuousMap.Homotopy.mk ⟨vRetractFun, hvRetract_cont⟩
        hv_zero (fun _ ↦ rfl)).symm⟩
      right_inv := ⟨ContinuousMap.Homotopy.mk ⟨fun p ↦ p.2, continuous_snd⟩
        (fun a ↦ Subtype.ext (by
          dsimp only [ContinuousMap.comp, ContinuousMap.coe_mk, ContinuousMap.id_apply,
            Function.comp_apply, vRetractFun]
          split_ifs with hL
          · have hb := wedgePartial_inter_eq_base basePt p₀ φ hbase hdisj hk a.2 hL
            have hz_eq : eL.symm ⟨a.1, hL⟩ = p₀ := by
              apply eL.injective; apply Subtype.ext
              rw [congrArg Subtype.val (eL.apply_symm_apply ⟨a.1, hL⟩), heL_apply, hbase, hb]
            let y' : ↥V := ⟨⟨a.1, (Set.ext_iff.mp hYeq _).mpr (Or.inl a.2)⟩,
              fun hanti ↦ hanti_not_A (hanti ▸ a.2)⟩
            have hfix : antipodalRetract p₀ 1 (eL.symm ⟨a.1, hL⟩) (hz_ne_p₁ y' hL) = p₀ := by
              have hs : (⟨eL.symm ⟨a.1, hL⟩, hz_ne_p₁ y' hL⟩ :
                  {z // z ≠ antipodalPoint p₀}) = ⟨p₀, (antipodalPoint_ne p₀).symm⟩ :=
                Subtype.ext hz_eq
              change (⟨antipodalMap p₀ (1, ⟨eL.symm ⟨a.1, hL⟩, hz_ne_p₁ y' hL⟩)⟩ :
                TopCat.sphere.{0} 1) = p₀
              rw [hs]
              exact antipodalRetract_fixed p₀ 1
            change a.1 = φ ⟨k, hk⟩ (antipodalRetract p₀ 1 (eL.symm ⟨a.1, hL⟩) (hz_ne_p₁ y' hL))
            rw [hfix, hbase ⟨k, hk⟩]
            exact hb
          · rfl))
        (fun _ ↦ rfl)⟩ }
  rcases subspaceHomology_of_homotopyEquiv_pid eVA hA0fr hA0f hA0 hA1fr hA1f hA1 hAge2 with
    ⟨h0Vfr, h0Vf, h0V, h1Vfr, h1Vf, h1V, hVZ⟩
  rcases singularHomology_mayerVietoris_rank_step_pid R hU_open hV_open hUV
    (by omega : 1 + 1 ≤ 0 + k + 2 + 1)
    h0UVfr h0UVf h0UV hUVZ
    h0Ufr h0Uf h0U h1Ufr h1Uf h1U (fun d hd ↦ hUZ d (by omega))
    h0Vfr h0Vf h0V h1Vfr h1Vf h1V hVZ with
    ⟨hY0fr, hY0f, hY0, hY1fr, hY1f, hY1, hYZ⟩
  refine ⟨hY0fr, hY0f, hY0, hY1fr, hY1f, ?_, hYZ⟩
  rw [hY1]; omega

/-- **General finite wedge-of-circles homology over any PID `R`**: if `φ : Fin K → S¹ → X` is a
family of `K` continuous injective circle maps into a Hausdorff space `X`, all sending a common
parameter basepoint `p₀` to `basePt : X` and having pairwise intersection strictly equal to
`{basePt}`, then `wedgeUnion basePt φ` is closed and satisfies `H₀ ≅ R`, `H₁ ≅ R^K`, and `H_d = 0`
for all `d ≥ 2`. -/
theorem wedgeCircles_homology_pid
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {X : TopCat.{0}} [T2Space X] (basePt : X) (p₀ : TopCat.sphere.{0} 1) {K : ℕ}
    (φ : Fin K → TopCat.sphere.{0} 1 → X) (hcont : ∀ i, Continuous (φ i))
    (hinj : ∀ i, Function.Injective (φ i)) (hbase : ∀ i, φ i p₀ = basePt)
    (hdisj : ∀ i j x y, i ≠ j → φ i x = φ j y → x = p₀ ∧ y = p₀) :
    IsClosed (wedgeUnion basePt φ) ∧
      Module.Free R (subspaceHomology R (wedgeUnion basePt φ) 0) ∧
      Module.Finite R (subspaceHomology R (wedgeUnion basePt φ) 0) ∧
      Module.finrank R (subspaceHomology R (wedgeUnion basePt φ) 0) = 1 ∧
      Module.Free R (subspaceHomology R (wedgeUnion basePt φ) 1) ∧
      Module.Finite R (subspaceHomology R (wedgeUnion basePt φ) 1) ∧
      Module.finrank R (subspaceHomology R (wedgeUnion basePt φ) 1) = K ∧
      (∀ d ≥ 2, IsZero (subspaceHomology R (wedgeUnion basePt φ) d)) := by
  have hpart : ∀ k ≤ K,
      Module.Free R (subspaceHomology R (wedgePartial basePt φ k) 0) ∧
        Module.Finite R (subspaceHomology R (wedgePartial basePt φ k) 0) ∧
        Module.finrank R (subspaceHomology R (wedgePartial basePt φ k) 0) = 1 ∧
        Module.Free R (subspaceHomology R (wedgePartial basePt φ k) 1) ∧
        Module.Finite R (subspaceHomology R (wedgePartial basePt φ k) 1) ∧
        Module.finrank R (subspaceHomology R (wedgePartial basePt φ k) 1) = k ∧
        (∀ d ≥ 2, IsZero (subspaceHomology R (wedgePartial basePt φ k) d)) := by
    intro k hk
    induction k with
    | zero =>
      rw [wedgePartial_zero]
      have : ContractibleSpace ↥({basePt} : Set X) := contractibleSpace_singleton' basePt
      rcases subspaceHomology_of_contractible_pid R ({basePt} : Set X) with
        ⟨h0fr, h0f, h0, hZ, _⟩
      have h1fr : Module.Free R (subspaceHomology R ({basePt} : Set X) 1) := inferInstance
      have h1f : Module.Finite R (subspaceHomology R ({basePt} : Set X) 1) := inferInstance
      have h1 : Module.finrank R (subspaceHomology R ({basePt} : Set X) 1) = 0 := by
        have : Subsingleton (subspaceHomology R ({basePt} : Set X) 1) :=
          ModuleCat.isZero_iff_subsingleton.mp (hZ 1 le_rfl)
        exact Module.finrank_zero_of_subsingleton
      exact ⟨h0fr, h0f, h0, h1fr, h1f, h1, fun d hd ↦ hZ d (by omega)⟩
    | succ k ih =>
      rcases ih (Nat.le_of_lt hk) with ⟨h0fr, h0f, h0, h1fr, h1f, h1, hZ⟩
      exact wedgePartial_succ_homology_pid R basePt p₀ φ hcont hinj hbase hdisj hk
        h0fr h0f h0 h1fr h1f h1 hZ
  rw [← wedgePartial_eq_union basePt φ]
  exact ⟨isClosed_wedgePartial basePt φ hcont K, hpart K le_rfl⟩

end WedgeCircles

/-! ### 2. Concrete Parameterized Torus Bouquet Family `torus2Bouquet n m` -/

section TorusBouquetFamily

/-- Canonical coordinates on `T²` from `UnitAddCircle × UnitAddCircle`. -/
noncomputable def torus2FromAddCircle (x : UnitAddCircle × UnitAddCircle) : torus2 :=
  ![sphereOneHomeomorphUnitAddCircle.symm x.1, sphereOneHomeomorphUnitAddCircle.symm x.2]

private theorem torus2FromAddCircle_zero (x y : UnitAddCircle) :
    torus2FromAddCircle (x, y) 0 = sphereOneHomeomorphUnitAddCircle.symm x := rfl

private theorem torus2FromAddCircle_one (x y : UnitAddCircle) :
    torus2FromAddCircle (x, y) 1 = sphereOneHomeomorphUnitAddCircle.symm y := rfl

private theorem continuous_torus2FromAddCircle : Continuous torus2FromAddCircle :=
  continuous_pi fun i ↦ by
    fin_cases i
    · exact sphereOneHomeomorphUnitAddCircle.symm.continuous.comp continuous_fst
    · exact sphereOneHomeomorphUnitAddCircle.symm.continuous.comp continuous_snd

private theorem injective_torus2FromAddCircle : Function.Injective torus2FromAddCircle := by
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
  have h0 := sphereOneHomeomorphUnitAddCircle.symm.injective
    (congrArg (fun f : torus2 ↦ f 0) h)
  have h1 := sphereOneHomeomorphUnitAddCircle.symm.injective
    (congrArg (fun f : torus2 ↦ f 1) h)
  exact Prod.ext h0 h1

/-- Common basepoint `0 ∈ UnitAddCircle` mapped to `S¹`. -/
noncomputable def baseS1 : TopCat.sphere.{0} 1 :=
  sphereOneHomeomorphUnitAddCircle.symm (0 : UnitAddCircle)

/-- Common basepoint `(baseS1, baseS1) ∈ T²` shared by all loops in `torus2Bouquet n m`. -/
noncomputable def torus2BasePt : torus2 := torus2FromAddCircle (0, 0)

private noncomputable def bouquetBumpFun (t : ℝ) : ℝ := Real.sin (Real.pi * t) ^ 2

private theorem bouquetBumpFun_periodic (a b : ℝ)
    (hab : (a : UnitAddCircle) = (b : UnitAddCircle)) :
    bouquetBumpFun a = bouquetBumpFun b := by
  have hsub : b - a ∈ AddSubgroup.zmultiples (1 : ℝ) := by
    rw [← QuotientAddGroup.eq_iff_sub_mem]
    exact hab.symm
  rcases AddSubgroup.mem_zmultiples_iff.mp hsub with ⟨m, hm⟩
  have hb : b = a + (m : ℝ) := by
    have : (m : ℝ) = b - a := by simpa [zsmul_eq_mul, mul_one] using hm
    linarith
  have harg : Real.pi * b = Real.pi * a + (m : ℝ) * Real.pi := by
    rw [hb]; ring
  have hneg : ((-1 : ℝ) ^ m) ^ (2 : ℕ) = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm m ((2 : ℕ) : ℤ), zpow_mul]
    simp
  simp only [bouquetBumpFun, harg, Real.sin_add_int_mul_pi]
  rw [mul_pow, hneg, one_mul]

/-- Continuous `1`-periodic bump function `sin(π t)^2` on `UnitAddCircle`, vanishing iff `x = 0`. -/
noncomputable def bouquetBump : UnitAddCircle → ℝ :=
  Quotient.lift bouquetBumpFun fun a b hab ↦
    bouquetBumpFun_periodic a b (Quotient.sound hab)

private theorem continuous_bouquetBump : Continuous bouquetBump :=
  continuous_coinduced_dom.mpr
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2)

private theorem bouquetBump_coe (t : ℝ) :
    bouquetBump (t : UnitAddCircle) = Real.sin (Real.pi * t) ^ 2 := rfl

private theorem bouquetBump_nonneg (x : UnitAddCircle) : 0 ≤ bouquetBump x :=
  Quotient.inductionOn x fun _ ↦ sq_nonneg _

private theorem bouquetBump_le_one (x : UnitAddCircle) : bouquetBump x ≤ 1 :=
  Quotient.inductionOn x fun _ ↦ Real.sin_sq_le_one _

private theorem bouquetBump_eq_zero_iff (x : UnitAddCircle) : bouquetBump x = 0 ↔ x = 0 := by
  refine Quotient.inductionOn x fun t ↦ ?_
  change Real.sin (Real.pi * t) ^ 2 = 0 ↔ (t : UnitAddCircle) = 0
  rw [sq_eq_zero_iff, Real.sin_eq_zero_iff, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hkt : (k : ℝ) = t := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    simpa [zsmul_eq_mul, mul_one] using hkt
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hkt : (k : ℝ) = t := by simpa [zsmul_eq_mul, mul_one] using hk
    nlinarith [Real.pi_pos]

private theorem bouquetBump_coe_le_four_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 16) :
    bouquetBump (u : UnitAddCircle) ≤ 4 * u := by
  rw [bouquetBump_coe]
  have hpi_pos : 0 ≤ Real.pi * u := mul_nonneg Real.pi_pos.le hu0
  have hpi_le : Real.pi * u ≤ Real.pi := by nlinarith [Real.pi_pos]
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi * u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hpi_pos hpi_le
  have hsin_le_one : Real.sin (Real.pi * u) ≤ 1 := Real.sin_le_one _
  have hsq_le : Real.sin (Real.pi * u) ^ 2 ≤ Real.sin (Real.pi * u) := by nlinarith
  have hsin_le_arg : Real.sin (Real.pi * u) ≤ Real.pi * u := Real.sin_le hpi_pos
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  nlinarith

private theorem unitAddCircle_coe_eq_coe_of_Ico {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1)
    (hv0 : 0 ≤ v) (hv1 : v < 1) (h : (u : UnitAddCircle) = (v : UnitAddCircle)) : u = v := by
  have hsub : u - v ∈ AddSubgroup.zmultiples (1 : ℝ) :=
    QuotientAddGroup.eq_iff_sub_mem.mp h
  rcases AddSubgroup.mem_zmultiples_iff.mp hsub with ⟨k, hk⟩
  have hk_eq : (k : ℝ) = u - v := by simpa [zsmul_eq_mul, mul_one] using hk
  have hk0 : k = 0 := by
    by_contra hne
    rcases Int.lt_or_lt_of_ne hne with hk_neg | hk_pos
    · have : k ≤ -1 := by omega
      have : (k : ℝ) ≤ -1 := by exact_mod_cast this
      linarith
    · have : 1 ≤ k := by omega
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast this
      linarith
  rw [hk0, Int.cast_zero] at hk_eq
  linarith

private noncomputable def bouquetEps (k : ℕ) : ℝ := 1 / (16 * ((k : ℝ) + 2))

private theorem bouquetEps_pos (k : ℕ) : 0 < bouquetEps k := by
  unfold bouquetEps; positivity

private theorem bouquetEps_le (k : ℕ) : bouquetEps k ≤ 1 / 32 := by
  unfold bouquetEps
  have hden : (32 : ℝ) ≤ 16 * ((k : ℝ) + 2) := by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  exact one_div_le_one_div_of_le (by norm_num) hden

private theorem bouquetEps_injective : Function.Injective bouquetEps := by
  intro k₁ k₂ h
  unfold bouquetEps at h
  simp only [one_div, inv_inj] at h
  have h2 : (k₁ : ℝ) = (k₂ : ℝ) := by linarith
  exact Nat.cast_injective h2

/-- `k`-th meridian-like loop in `T²`, homotopic to `S¹ × {baseS1}`, touching other bouquet loops
only at `torus2BasePt`. -/
noncomputable def bouquetInnerMap (k : ℕ) (z : TopCat.sphere.{0} 1) : torus2 :=
  let x := sphereOneHomeomorphUnitAddCircle z
  torus2FromAddCircle (x, ((bouquetEps k * bouquetBump x : ℝ) : UnitAddCircle))

/-- `k`-th longitude-like loop in `T²`, homotopic to `{baseS1} × S¹`, touching other bouquet
loops only at `torus2BasePt`. -/
noncomputable def bouquetOuterMap (k : ℕ) (z : TopCat.sphere.{0} 1) : torus2 :=
  let y := sphereOneHomeomorphUnitAddCircle z
  torus2FromAddCircle (((bouquetEps k * bouquetBump y : ℝ) : UnitAddCircle), y)

private theorem continuous_bouquetInnerMap (k : ℕ) : Continuous (bouquetInnerMap k) := by
  refine continuous_torus2FromAddCircle.comp (Continuous.prodMk ?_ ?_)
  · exact sphereOneHomeomorphUnitAddCircle.continuous
  · refine (AddCircle.continuous_mk' 1).comp ?_
    exact continuous_const.mul
      (continuous_bouquetBump.comp sphereOneHomeomorphUnitAddCircle.continuous)

private theorem continuous_bouquetOuterMap (k : ℕ) : Continuous (bouquetOuterMap k) := by
  refine continuous_torus2FromAddCircle.comp (Continuous.prodMk ?_ ?_)
  · refine (AddCircle.continuous_mk' 1).comp ?_
    exact continuous_const.mul
      (continuous_bouquetBump.comp sphereOneHomeomorphUnitAddCircle.continuous)
  · exact sphereOneHomeomorphUnitAddCircle.continuous

private theorem injective_bouquetInnerMap (k : ℕ) : Function.Injective (bouquetInnerMap k) := by
  intro z₁ z₂ h
  have hprod := injective_torus2FromAddCircle h
  exact sphereOneHomeomorphUnitAddCircle.injective (congrArg Prod.fst hprod)

private theorem injective_bouquetOuterMap (k : ℕ) : Function.Injective (bouquetOuterMap k) := by
  intro z₁ z₂ h
  have hprod := injective_torus2FromAddCircle h
  exact sphereOneHomeomorphUnitAddCircle.injective (congrArg Prod.snd hprod)

private theorem bouquetInnerMap_base (k : ℕ) : bouquetInnerMap k baseS1 = torus2BasePt := by
  have hx : sphereOneHomeomorphUnitAddCircle baseS1 = 0 :=
    sphereOneHomeomorphUnitAddCircle.apply_symm_apply 0
  have hb : bouquetBump (0 : UnitAddCircle) = 0 := (bouquetBump_eq_zero_iff 0).mpr rfl
  simp [bouquetInnerMap, hx, hb, torus2BasePt]

private theorem bouquetOuterMap_base (k : ℕ) : bouquetOuterMap k baseS1 = torus2BasePt := by
  have hy : sphereOneHomeomorphUnitAddCircle baseS1 = 0 :=
    sphereOneHomeomorphUnitAddCircle.apply_symm_apply 0
  have hb : bouquetBump (0 : UnitAddCircle) = 0 := (bouquetBump_eq_zero_iff 0).mpr rfl
  simp [bouquetOuterMap, hy, hb, torus2BasePt]

private theorem bouquetInnerMap_inter_inner {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂)
    {z₁ z₂ : TopCat.sphere.{0} 1} (h : bouquetInnerMap k₁ z₁ = bouquetInnerMap k₂ z₂) :
    z₁ = baseS1 ∧ z₂ = baseS1 := by
  have hprod := injective_torus2FromAddCircle h
  have hx : sphereOneHomeomorphUnitAddCircle z₁ = sphereOneHomeomorphUnitAddCircle z₂ :=
    congrArg Prod.fst hprod
  have hcoe : ((bouquetEps k₁ * bouquetBump (sphereOneHomeomorphUnitAddCircle z₁) : ℝ) :
        UnitAddCircle) =
      ((bouquetEps k₂ * bouquetBump (sphereOneHomeomorphUnitAddCircle z₁) : ℝ) :
        UnitAddCircle) := by
    simpa [hx] using congrArg Prod.snd hprod
  have hb0 := bouquetBump_nonneg (sphereOneHomeomorphUnitAddCircle z₁)
  have hb1 := bouquetBump_le_one (sphereOneHomeomorphUnitAddCircle z₁)
  have hu₁ : 0 ≤ bouquetEps k₁ * bouquetBump (sphereOneHomeomorphUnitAddCircle z₁) :=
    mul_nonneg (bouquetEps_pos k₁).le hb0
  have hu₁' : bouquetEps k₁ * bouquetBump (sphereOneHomeomorphUnitAddCircle z₁) < 1 := by
    nlinarith [bouquetEps_le k₁, bouquetEps_pos k₁]
  have hu₂ : 0 ≤ bouquetEps k₂ * bouquetBump (sphereOneHomeomorphUnitAddCircle z₁) :=
    mul_nonneg (bouquetEps_pos k₂).le hb0
  have hu₂' : bouquetEps k₂ * bouquetBump (sphereOneHomeomorphUnitAddCircle z₁) < 1 := by
    nlinarith [bouquetEps_le k₂, bouquetEps_pos k₂]
  have hreal := unitAddCircle_coe_eq_coe_of_Ico hu₁ hu₁' hu₂ hu₂' hcoe
  have hsub : (bouquetEps k₁ - bouquetEps k₂) *
      bouquetBump (sphereOneHomeomorphUnitAddCircle z₁) = 0 := by linarith
  have hne : bouquetEps k₁ - bouquetEps k₂ ≠ 0 :=
    sub_ne_zero.mpr (fun heq ↦ hk (bouquetEps_injective heq))
  have hbump0 : bouquetBump (sphereOneHomeomorphUnitAddCircle z₁) = 0 :=
    (mul_eq_zero.mp hsub).resolve_left hne
  have hx0 : sphereOneHomeomorphUnitAddCircle z₁ = 0 := (bouquetBump_eq_zero_iff _).mp hbump0
  have hz₁ : z₁ = baseS1 := sphereOneHomeomorphUnitAddCircle.injective
    (hx0.trans (sphereOneHomeomorphUnitAddCircle.apply_symm_apply 0).symm)
  have hz₂ : z₂ = baseS1 := sphereOneHomeomorphUnitAddCircle.injective
    (hx.symm.trans (hx0.trans (sphereOneHomeomorphUnitAddCircle.apply_symm_apply 0).symm))
  exact ⟨hz₁, hz₂⟩

private theorem bouquetOuterMap_inter_outer {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂)
    {z₁ z₂ : TopCat.sphere.{0} 1} (h : bouquetOuterMap k₁ z₁ = bouquetOuterMap k₂ z₂) :
    z₁ = baseS1 ∧ z₂ = baseS1 := by
  have hprod := injective_torus2FromAddCircle h
  have hy : sphereOneHomeomorphUnitAddCircle z₁ = sphereOneHomeomorphUnitAddCircle z₂ :=
    congrArg Prod.snd hprod
  have hcoe : ((bouquetEps k₁ * bouquetBump (sphereOneHomeomorphUnitAddCircle z₁) : ℝ) :
        UnitAddCircle) =
      ((bouquetEps k₂ * bouquetBump (sphereOneHomeomorphUnitAddCircle z₁) : ℝ) :
        UnitAddCircle) := by
    simpa [hy] using congrArg Prod.fst hprod
  have hb0 := bouquetBump_nonneg (sphereOneHomeomorphUnitAddCircle z₁)
  have hb1 := bouquetBump_le_one (sphereOneHomeomorphUnitAddCircle z₁)
  have hu₁ : 0 ≤ bouquetEps k₁ * bouquetBump (sphereOneHomeomorphUnitAddCircle z₁) :=
    mul_nonneg (bouquetEps_pos k₁).le hb0
  have hu₁' : bouquetEps k₁ * bouquetBump (sphereOneHomeomorphUnitAddCircle z₁) < 1 := by
    nlinarith [bouquetEps_le k₁, bouquetEps_pos k₁]
  have hu₂ : 0 ≤ bouquetEps k₂ * bouquetBump (sphereOneHomeomorphUnitAddCircle z₁) :=
    mul_nonneg (bouquetEps_pos k₂).le hb0
  have hu₂' : bouquetEps k₂ * bouquetBump (sphereOneHomeomorphUnitAddCircle z₁) < 1 := by
    nlinarith [bouquetEps_le k₂, bouquetEps_pos k₂]
  have hreal := unitAddCircle_coe_eq_coe_of_Ico hu₁ hu₁' hu₂ hu₂' hcoe
  have hsub : (bouquetEps k₁ - bouquetEps k₂) *
      bouquetBump (sphereOneHomeomorphUnitAddCircle z₁) = 0 := by linarith
  have hne : bouquetEps k₁ - bouquetEps k₂ ≠ 0 :=
    sub_ne_zero.mpr (fun heq ↦ hk (bouquetEps_injective heq))
  have hbump0 : bouquetBump (sphereOneHomeomorphUnitAddCircle z₁) = 0 :=
    (mul_eq_zero.mp hsub).resolve_left hne
  have hy0 : sphereOneHomeomorphUnitAddCircle z₁ = 0 := (bouquetBump_eq_zero_iff _).mp hbump0
  have hz₁ : z₁ = baseS1 := sphereOneHomeomorphUnitAddCircle.injective
    (hy0.trans (sphereOneHomeomorphUnitAddCircle.apply_symm_apply 0).symm)
  have hz₂ : z₂ = baseS1 := sphereOneHomeomorphUnitAddCircle.injective
    (hy.symm.trans (hy0.trans (sphereOneHomeomorphUnitAddCircle.apply_symm_apply 0).symm))
  exact ⟨hz₁, hz₂⟩

private theorem bouquetInnerMap_inter_outer {k₁ k₂ : ℕ}
    {z₁ z₂ : TopCat.sphere.{0} 1} (h : bouquetInnerMap k₁ z₁ = bouquetOuterMap k₂ z₂) :
    z₁ = baseS1 ∧ z₂ = baseS1 := by
  have hprod := injective_torus2FromAddCircle h
  let x := sphereOneHomeomorphUnitAddCircle z₁
  let y := sphereOneHomeomorphUnitAddCircle z₂
  let u := bouquetEps k₂ * bouquetBump y
  let v := bouquetEps k₁ * bouquetBump x
  have hx : x = (u : UnitAddCircle) := congrArg Prod.fst hprod
  have hy : (v : UnitAddCircle) = y := congrArg Prod.snd hprod
  have hu0 : 0 ≤ u := mul_nonneg (bouquetEps_pos k₂).le (bouquetBump_nonneg y)
  have hu1 : u ≤ 1 / 16 := by
    have := bouquetEps_le k₂
    have := bouquetEps_pos k₂
    have := bouquetBump_nonneg y
    have := bouquetBump_le_one y
    nlinarith
  have hv0 : 0 ≤ v := mul_nonneg (bouquetEps_pos k₁).le (bouquetBump_nonneg x)
  have hv1 : v ≤ 1 / 16 := by
    have := bouquetEps_le k₁
    have := bouquetEps_pos k₁
    have := bouquetBump_nonneg x
    have := bouquetBump_le_one x
    nlinarith
  have hbx : bouquetBump x ≤ 4 * u := by
    rw [hx]
    exact bouquetBump_coe_le_four_mul hu0 hu1
  have hby : bouquetBump y ≤ 4 * v := by
    rw [← hy]
    exact bouquetBump_coe_le_four_mul hv0 hv1
  have hv_le : v ≤ u / 8 := by
    have := bouquetEps_le k₁
    have := bouquetEps_pos k₁
    dsimp only [v]
    nlinarith
  have hu_le : u ≤ v / 8 := by
    have := bouquetEps_le k₂
    have := bouquetEps_pos k₂
    dsimp only [u]
    nlinarith
  have hu_zero : u = 0 := by linarith
  have hv_zero : v = 0 := by linarith
  have hx0 : x = 0 := by
    rw [hx, hu_zero]; rfl
  have hy0 : y = 0 := by
    rw [← hy, hv_zero]; rfl
  exact ⟨sphereOneHomeomorphUnitAddCircle.injective
      (hx0.trans (sphereOneHomeomorphUnitAddCircle.apply_symm_apply 0).symm),
    sphereOneHomeomorphUnitAddCircle.injective
      (hy0.trans (sphereOneHomeomorphUnitAddCircle.apply_symm_apply 0).symm)⟩

/-- Combined loop family `Fin (n + m) → S¹ → torus2` realizing `n` meridian-like loops and `m`
longitude-like loops meeting pairwise only at `torus2BasePt`. -/
noncomputable def bouquetLoop (n m : ℕ) (i : Fin (n + m)) (z : TopCat.sphere.{0} 1) : torus2 :=
  if i.1 < n then bouquetInnerMap i.1 z else bouquetOuterMap (i.1 - n) z

/-- Concrete all-`(n, m)` one-point bouquet `torus2Bouquet n m ⊆ T²` of `n` meridian-like loops
and `m` longitude-like loops glued at `torus2BasePt` (realizing Table 3 for all `n, m ≥ 1`). -/
noncomputable def torus2Bouquet (n m : ℕ) : Set torus2 :=
  wedgeUnion torus2BasePt (bouquetLoop n m)

private theorem continuous_bouquetLoop (n m : ℕ) (i : Fin (n + m)) :
    Continuous (bouquetLoop n m i) := by
  by_cases hi : i.1 < n
  · have hfn : bouquetLoop n m i = bouquetInnerMap i.1 := by
      funext z; simp [bouquetLoop, hi]
    rw [hfn]; exact continuous_bouquetInnerMap i.1
  · have hfn : bouquetLoop n m i = bouquetOuterMap (i.1 - n) := by
      funext z; simp [bouquetLoop, hi]
    rw [hfn]; exact continuous_bouquetOuterMap (i.1 - n)

private theorem injective_bouquetLoop (n m : ℕ) (i : Fin (n + m)) :
    Function.Injective (bouquetLoop n m i) := by
  intro z₁ z₂ h
  dsimp only [bouquetLoop] at h
  split_ifs at h
  · exact injective_bouquetInnerMap i.1 h
  · exact injective_bouquetOuterMap (i.1 - n) h

private theorem bouquetLoop_base (n m : ℕ) (i : Fin (n + m)) :
    bouquetLoop n m i baseS1 = torus2BasePt := by
  dsimp only [bouquetLoop]
  split_ifs
  · exact bouquetInnerMap_base i.1
  · exact bouquetOuterMap_base (i.1 - n)

private theorem bouquetLoop_disj (n m : ℕ) (i j : Fin (n + m)) (x y : TopCat.sphere.{0} 1)
    (hij : i ≠ j) (h : bouquetLoop n m i x = bouquetLoop n m j y) :
    x = baseS1 ∧ y = baseS1 := by
  dsimp only [bouquetLoop] at h
  split_ifs at h with hi hj hj
  · exact bouquetInnerMap_inter_inner (fun heq ↦ hij (Fin.ext heq)) h
  · exact bouquetInnerMap_inter_outer h
  · exact (bouquetInnerMap_inter_outer h.symm).symm
  · have hsub : i.1 - n ≠ j.1 - n := fun heq ↦ hij (Fin.ext (by omega))
    exact bouquetOuterMap_inter_outer hsub h

/-- Exact singular homology of `torus2Bouquet n m` over any PID `R`: `H₀ ≅ R`, `H₁ ≅ R^{n + m}`,
and `H_d = 0` for `d ≥ 2`. -/
theorem torus2Bouquet_homology_pid
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] (n m : ℕ) :
    IsClosed (torus2Bouquet n m) ∧
      Module.Free R (subspaceHomology R (torus2Bouquet n m) 0) ∧
      Module.Finite R (subspaceHomology R (torus2Bouquet n m) 0) ∧
      Module.finrank R (subspaceHomology R (torus2Bouquet n m) 0) = 1 ∧
      Module.Free R (subspaceHomology R (torus2Bouquet n m) 1) ∧
      Module.Finite R (subspaceHomology R (torus2Bouquet n m) 1) ∧
      Module.finrank R (subspaceHomology R (torus2Bouquet n m) 1) = n + m ∧
      (∀ d ≥ 2, IsZero (subspaceHomology R (torus2Bouquet n m) d)) := by
  have : T2Space (TopCat.sphere.{0} 1) := Homeomorph.ulift.symm.t2Space
  have : T2Space torus2 := Pi.t2Space
  exact wedgeCircles_homology_pid R torus2BasePt baseS1 (bouquetLoop n m)
    (continuous_bouquetLoop n m) (injective_bouquetLoop n m)
    (bouquetLoop_base n m) (bouquetLoop_disj n m)

private theorem range_bouquetInner_subset_torus2Bouquet {n m : ℕ} (hn : 1 ≤ n) :
    Set.range (bouquetInnerMap 0) ⊆ torus2Bouquet n m := by
  rintro x ⟨z, rfl⟩
  refine Or.inr (Set.mem_iUnion.mpr ⟨⟨0, by omega⟩, z, ?_⟩)
  have hlt : (⟨0, by omega⟩ : Fin (n + m)).1 < n := hn
  simp [bouquetLoop, hlt]

private theorem range_bouquetOuter_subset_torus2Bouquet {n m : ℕ} (hm : 1 ≤ m) :
    Set.range (bouquetOuterMap 0) ⊆ torus2Bouquet n m := by
  rintro x ⟨z, rfl⟩
  refine Or.inr (Set.mem_iUnion.mpr ⟨⟨n, by omega⟩, z, ?_⟩)
  simp [bouquetLoop]

/-! ### 3. Surjectivity on `H₁` and Exact Relative Homology of `(T², torus2Bouquet n m)` -/

private theorem bouquetInnerMap_pr1_homotopic_const :
    ContinuousMap.Homotopic
      ⟨fun z ↦ (bouquetInnerMap 0 z) 1,
        (continuous_apply 1).comp (continuous_bouquetInnerMap 0)⟩
      ⟨fun _ ↦ baseS1, continuous_const⟩ := by
  refine ⟨ContinuousMap.Homotopy.mk
    ⟨fun p : unitInterval × TopCat.sphere.{0} 1 ↦
      sphereOneHomeomorphUnitAddCircle.symm
        (((1 - (p.1 : ℝ)) * (bouquetEps 0 *
          bouquetBump (sphereOneHomeomorphUnitAddCircle p.2)) : ℝ) : UnitAddCircle),
      by
        refine sphereOneHomeomorphUnitAddCircle.symm.continuous.comp
          ((AddCircle.continuous_mk' 1).comp ?_)
        have ht : Continuous (fun p : unitInterval × TopCat.sphere.{0} 1 ↦ (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hb : Continuous (fun p : unitInterval × TopCat.sphere.{0} 1 ↦
            bouquetBump (sphereOneHomeomorphUnitAddCircle p.2)) :=
          continuous_bouquetBump.comp
            (sphereOneHomeomorphUnitAddCircle.continuous.comp continuous_snd)
        exact (continuous_const.sub ht).mul (continuous_const.mul hb)⟩
    (fun z ↦ by
      simp [bouquetInnerMap, torus2FromAddCircle_one])
    (fun z ↦ by
      simp [baseS1])⟩

private theorem bouquetOuterMap_pr0_homotopic_const :
    ContinuousMap.Homotopic
      ⟨fun z ↦ (bouquetOuterMap 0 z) 0,
        (continuous_apply 0).comp (continuous_bouquetOuterMap 0)⟩
      ⟨fun _ ↦ baseS1, continuous_const⟩ := by
  refine ⟨ContinuousMap.Homotopy.mk
    ⟨fun p : unitInterval × TopCat.sphere.{0} 1 ↦
      sphereOneHomeomorphUnitAddCircle.symm
        (((1 - (p.1 : ℝ)) * (bouquetEps 0 *
          bouquetBump (sphereOneHomeomorphUnitAddCircle p.2)) : ℝ) : UnitAddCircle),
      by
        refine sphereOneHomeomorphUnitAddCircle.symm.continuous.comp
          ((AddCircle.continuous_mk' 1).comp ?_)
        have ht : Continuous (fun p : unitInterval × TopCat.sphere.{0} 1 ↦ (p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        have hb : Continuous (fun p : unitInterval × TopCat.sphere.{0} 1 ↦
            bouquetBump (sphereOneHomeomorphUnitAddCircle p.2)) :=
          continuous_bouquetBump.comp
            (sphereOneHomeomorphUnitAddCircle.continuous.comp continuous_snd)
        exact (continuous_const.sub ht).mul (continuous_const.mul hb)⟩
    (fun z ↦ by
      simp [bouquetOuterMap, torus2FromAddCircle_zero])
    (fun z ↦ by
      simp [baseS1])⟩

/-- Over any PID `R`, for `1 ≤ n` and `1 ≤ m`, the inclusion `torus2Bouquet n m ↪ T²` induces a
surjection `H₁(torus2Bouquet n m; R) ↠ H₁(T²; R)`. -/
theorem subspaceInclusionHomologyMap_torus2Bouquet_surjective
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    Function.Surjective (subspaceInclusionHomologyMap R (torus2Bouquet n m) 1).hom := by
  let M := ModuleCat.of R R
  let F := (singularHomologyFunctor (ModuleCat.{0} R) 1).obj M
  let H1S1 := F.obj (TopCat.sphere.{0} 1)
  let H1T2 := F.obj torus2
  let B := torus2Bouquet n m
  let i₁ : subspaceHomology R B 1 ⟶ H1T2 := subspaceInclusionHomologyMap R B 1
  let pr0 : torus2 ⟶ TopCat.sphere.{0} 1 := TopCat.ofHom ⟨fun f ↦ f 0, continuous_apply 0⟩
  let pr1 : torus2 ⟶ TopCat.sphere.{0} 1 := TopCat.ofHom ⟨fun f ↦ f 1, continuous_apply 1⟩
  let jin : TopCat.sphere.{0} 1 ⟶ TopCat.of ↥B :=
    TopCat.ofHom
      ⟨fun z ↦ ⟨bouquetInnerMap 0 z, range_bouquetInner_subset_torus2Bouquet hn ⟨z, rfl⟩⟩,
        (continuous_bouquetInnerMap 0).subtype_mk _⟩
  let jout : TopCat.sphere.{0} 1 ⟶ TopCat.of ↥B :=
    TopCat.ofHom
      ⟨fun z ↦ ⟨bouquetOuterMap 0 z, range_bouquetOuter_subset_torus2Bouquet hm ⟨z, rfl⟩⟩,
        (continuous_bouquetOuterMap 0).subtype_mk _⟩
  let inclB : TopCat.of ↥B ⟶ torus2 := TopCat.ofHom (ContinuousMap.subtypeVal B)
  have hpr0_in : jin ≫ inclB ≫ pr0 = 𝟙 (TopCat.sphere.{0} 1) := by
    ext z
    change (bouquetInnerMap 0 z) 0 = z
    simp [bouquetInnerMap, torus2FromAddCircle_zero]
  have hpr1_out : jout ≫ inclB ≫ pr1 = 𝟙 (TopCat.sphere.{0} 1) := by
    ext z
    change (bouquetOuterMap 0 z) 1 = z
    simp [bouquetOuterMap, torus2FromAddCircle_one]
  have hpr1_in : F.map (jin ≫ inclB ≫ pr1) = 0 := by
    have hcomp : (jin ≫ inclB ≫ pr1).hom =
        ⟨fun z ↦ (bouquetInnerMap 0 z) 1,
          (continuous_apply 1).comp (continuous_bouquetInnerMap 0)⟩ := by
      ext z; rfl
    have hht : ContinuousMap.Homotopic (jin ≫ inclB ≫ pr1).hom
        (⟨fun _ ↦ baseS1, continuous_const⟩ :
          C(TopCat.sphere.{0} 1, TopCat.sphere.{0} 1)) := by
      rw [hcomp]; exact bouquetInnerMap_pr1_homotopic_const
    have hmap : F.map (jin ≫ inclB ≫ pr1) =
        F.map (TopCat.ofHom ⟨fun _ ↦ baseS1, continuous_const⟩) :=
      TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor hht.some M 1
    have hc : F.map (TopCat.ofHom ⟨fun _ ↦ baseS1, continuous_const⟩ :
        TopCat.sphere.{0} 1 ⟶ TopCat.sphere.{0} 1) = 0 :=
      singularHomologyFunctor_map_const_eq_zero (X := TopCat.sphere.{0} 1) R baseS1 le_rfl
    exact hmap.trans hc
  have hpr0_out : F.map (jout ≫ inclB ≫ pr0) = 0 := by
    have hcomp : (jout ≫ inclB ≫ pr0).hom =
        ⟨fun z ↦ (bouquetOuterMap 0 z) 0,
          (continuous_apply 0).comp (continuous_bouquetOuterMap 0)⟩ := by
      ext z; rfl
    have hht : ContinuousMap.Homotopic (jout ≫ inclB ≫ pr0).hom
        (⟨fun _ ↦ baseS1, continuous_const⟩ :
          C(TopCat.sphere.{0} 1, TopCat.sphere.{0} 1)) := by
      rw [hcomp]; exact bouquetOuterMap_pr0_homotopic_const
    have hmap : F.map (jout ≫ inclB ≫ pr0) =
        F.map (TopCat.ofHom ⟨fun _ ↦ baseS1, continuous_const⟩) :=
      TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor hht.some M 1
    have hc : F.map (TopCat.ofHom ⟨fun _ ↦ baseS1, continuous_const⟩ :
        TopCat.sphere.{0} 1 ⟶ TopCat.sphere.{0} 1) = 0 :=
      singularHomologyFunctor_map_const_eq_zero (X := TopCat.sphere.{0} 1) R baseS1 le_rfl
    exact hmap.trans hc
  have hiB : i₁ = F.map inclB := rfl
  have h0in : F.map jin ≫ i₁ ≫ F.map pr0 = 𝟙 H1S1 := by
    rw [hiB, ← F.map_comp, ← F.map_comp, hpr0_in, F.map_id]
  have h1in : F.map jin ≫ i₁ ≫ F.map pr1 = 0 := by
    rw [hiB, ← F.map_comp, ← F.map_comp, hpr1_in]
  have h0out : F.map jout ≫ i₁ ≫ F.map pr0 = 0 := by
    rw [hiB, ← F.map_comp, ← F.map_comp, hpr0_out]
  have h1out : F.map jout ≫ i₁ ≫ F.map pr1 = 𝟙 H1S1 := by
    rw [hiB, ← F.map_comp, ← F.map_comp, hpr1_out, F.map_id]
  intro w
  let u := (torus2H1ProjIsoPid R w).1
  let v := (torus2H1ProjIsoPid R w).2
  let α : subspaceHomology R B 1 := (F.map jin).hom u
  let β : subspaceHomology R B 1 := (F.map jout).hom v
  refine ⟨α + β, ?_⟩
  apply (torus2H1ProjIsoPid R).injective
  have hp0a : (F.map pr0).hom (i₁.hom α) = u := by
    simpa [α, ModuleCat.hom_comp] using congrArg (fun φ : H1S1 ⟶ H1S1 ↦ φ.hom u) h0in
  have hp1a : (F.map pr1).hom (i₁.hom α) = 0 := by
    simpa [α, ModuleCat.hom_comp] using congrArg (fun φ : H1S1 ⟶ H1S1 ↦ φ.hom u) h1in
  have hp0b : (F.map pr0).hom (i₁.hom β) = 0 := by
    simpa [β, ModuleCat.hom_comp] using congrArg (fun φ : H1S1 ⟶ H1S1 ↦ φ.hom v) h0out
  have hp1b : (F.map pr1).hom (i₁.hom β) = v := by
    simpa [β, ModuleCat.hom_comp] using congrArg (fun φ : H1S1 ⟶ H1S1 ↦ φ.hom v) h1out
  rw [torus2H1ProjIsoPid_apply]
  change ((F.map pr0).hom (i₁.hom (α + β)), (F.map pr1).hom (i₁.hom (α + β))) =
    torus2H1ProjIsoPid R w
  ext
  · change (F.map pr0).hom (i₁.hom (α + β)) = u
    rw [map_add, map_add, hp0a, hp0b, add_zero]
  · change (F.map pr1).hom (i₁.hom (α + β)) = v
    rw [map_add, map_add, hp1a, hp1b, zero_add]

/-- **Exact PID relative homology of `(T², torus2Bouquet n m)`** for all `n, m ≥ 1`:
`H₀ = 0`, `H₁ = 0`, `H₂ ≅ R^{n + m - 1}`, and `H_i = 0` for `i ≥ 3`. -/
theorem torus2Bouquet_relativeHomology_pid
    (R : Type) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    subspaceH₁ImageRank R (torus2Bouquet n m) = 2 ∧
      IsZero ((TopPair.ofSubset (torus2Bouquet n m)).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) 0) ∧
      IsZero ((TopPair.ofSubset (torus2Bouquet n m)).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) 1) ∧
      Module.Free R ((TopPair.ofSubset (torus2Bouquet n m)).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) 2) ∧
      Module.Finite R
        ((TopPair.ofSubset (torus2Bouquet n m)).singularHomology (C := ModuleCat.{0} R)
          (ModuleCat.of R R) 2) ∧
      Nonempty (((TopPair.ofSubset (torus2Bouquet n m)).singularHomology (C := ModuleCat.{0} R)
        (ModuleCat.of R R) 2) ≃ₗ[R] (Fin (n + m - 1) → R)) ∧
      (∀ i ≥ 3, IsZero ((TopPair.ofSubset (torus2Bouquet n m)).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) i)) := by
  have hne : (torus2Bouquet n m).Nonempty := ⟨torus2BasePt, Or.inl rfl⟩
  rcases torus2Bouquet_homology_pid R n m with
    ⟨_, h0fr, h0f, h0, h1fr, h1f, h1, hge2⟩
  rcases isTorsionFree_coker_of_inclusion_surjective R (torus2Bouquet n m)
      (subspaceInclusionHomologyMap_torus2Bouquet_surjective R hn hm) with
    ⟨hr₁, htf⟩
  rcases torus_relativeHomology_pid_of_homological R (torus2Bouquet n m) hne
      h0fr h0f h0 h1fr h1f h1 hge2 htf with
    ⟨_, _, _, hRel1fr, hRel1f, hRel1iso, hRel2fr, hRel2f, hRel2iso, hRel0, hRelge3⟩
  have hrk1 : Module.finrank R ((TopPair.ofSubset (torus2Bouquet n m)).singularHomology
      (C := ModuleCat.{0} R) (ModuleCat.of R R) 1) = 0 := by
    have h1' : Module.finrank R ((TopPair.ofSubset (torus2Bouquet n m)).singularHomology
        (C := ModuleCat.{0} R) (ModuleCat.of R R) 1) = 1 + 1 - 2 := by
      rcases hRel1iso with ⟨e1⟩
      simpa [hr₁] using e1.finrank_eq
    simpa using h1'
  have hRel1z : IsZero ((TopPair.ofSubset (torus2Bouquet n m)).singularHomology
      (C := ModuleCat.{0} R) (ModuleCat.of R R) 1) :=
    isZero_of_free_finite_finrank_zero _ hrk1
  have h2simp : 1 + (n + m - 2) = n + m - 1 := by omega
  rw [hr₁, h2simp] at hRel2iso
  exact ⟨hr₁, hRel0, hRel1z, hRel2fr, hRel2f, hRel2iso, hRelge3⟩

/-- **Exact integral (`ℤ`) relative homology of `(T², torus2Bouquet n m)`** for all `n, m ≥ 1`:
`H₁(T², torus2Bouquet n m; ℤ) = 0`, `H₂(T², torus2Bouquet n m; ℤ) ≅ ℤ^{n + m - 1}`, and `H_i = 0`
for `i = 0` and `i ≥ 3`. -/
theorem torus2Bouquet_relativeHomology_int {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    IsZero ((TopPair.ofSubset (torus2Bouquet n m)).singularHomology (C := ModuleCat.{0} ℤ)
        (ModuleCat.of ℤ ℤ) 0) ∧
      IsZero ((TopPair.ofSubset (torus2Bouquet n m)).singularHomology (C := ModuleCat.{0} ℤ)
        (ModuleCat.of ℤ ℤ) 1) ∧
      Nonempty (((TopPair.ofSubset (torus2Bouquet n m)).singularHomology (C := ModuleCat.{0} ℤ)
        (ModuleCat.of ℤ ℤ) 2) ≃ₗ[ℤ] (Fin (n + m - 1) → ℤ)) ∧
      (∀ i ≥ 3, IsZero ((TopPair.ofSubset (torus2Bouquet n m)).singularHomology
        (C := ModuleCat.{0} ℤ) (ModuleCat.of ℤ ℤ) i)) := by
  rcases torus2Bouquet_relativeHomology_pid ℤ hn hm with
    ⟨_, h0, h1, _, _, h2iso, h3⟩
  exact ⟨h0, h1, h2iso, h3⟩

/-- **Field-coefficient Table 3 relative homology rank profile of `torus2Bouquet n m`** for all
`n, m ≥ 1`: realizes `torusRankProfile 1 (n + m) 2` with `(H₁, H₂) = (0, n + m - 1)`. -/
theorem torus2Bouquet_relativeHomologyRankProfile (K : Type) [Field K]
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    relativeHomologyRankProfile K torus2 (torus2Bouquet n m) = torusRankProfile 1 (n + m) 2 ∧
      (relativeHomologyRankProfile K torus2 (torus2Bouquet n m) 1,
        relativeHomologyRankProfile K torus2 (torus2Bouquet n m) 2) = (0, n + m - 1) := by
  rcases torus2Bouquet_homology_pid K n m with
    ⟨_, _, h0f, h0, _, h1f, h1, hge2⟩
  rcases torus2Bouquet_relativeHomology_pid K hn hm with ⟨hr₁, _⟩
  have hne : (torus2Bouquet n m).Nonempty := ⟨torus2BasePt, Or.inl rfl⟩
  rcases torus_relativeHomologyRankProfile_of_homological K (torus2Bouquet n m) hne
      h0f h0 h1f h1 hge2 with ⟨_, _, _, hprof⟩
  rw [hr₁] at hprof
  refine ⟨hprof, ?_⟩
  rw [hprof, torusRankProfile_one, torusRankProfile_two]
  ext <;> dsimp; omega

end TorusBouquetFamily

end Papers.arxiv_2404_19710
