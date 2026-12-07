module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Dydak, "Splitting of homotopy
   idempotents revisited", arXiv:2408.02785 (v2), https://arxiv.org/abs/2408.02785v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Homotopy.FiniteTestEquivalence
public import Papers.arxiv_2408_02785.TelescopeCover

import all PaperLib.AlgebraicTopology.Homotopy.MappingTelescope
import PaperLib.Topology.CWComplex.SubcomplexLattice
import TauCeti.AlgebraicTopology.Homotopy.Whitehead
import TauCeti.Topology.CWComplex.Classical.CellularApproximation
import TauCeti.Topology.Homotopy.HomotopyGroup.Basic
import TauCeti.Topology.Homotopy.HomotopyGroup.Homotopy
import TauCeti.Topology.Homotopy.HomotopyGroup.HomotopyEquiv

/-!
# Geometric Results on the Bi-Infinite Mapping Telescope

This module completes the formalization of Section 2 (`main.tex` lines 154–233) of Jerzy Dydak,
*Splitting of homotopy idempotents revisited*, `arXiv:2408.02785v2` (re-exporting Lemma 2.2 from
`Papers.arxiv_2408_02785.TelescopeCover`):

- **Exercise 2.4**: `telescope_homotopyEquiv_of_homotopic`,
  `telescope_comp_homotopyEquiv`, `telescope_id_homotopyEquiv`,
  `splitting_homotopyEquiv_telescope`, and CW-type permanence `cwType_telescope_of_cwComplex`.
- **Lemma 2.5**: `telescopeIdempotent_isHomotopyIdempotent`,
  `splits_of_splits_telescopeIdempotent`, `firstGeometricObstruction`.
- **Lemma 2.6**: `telescopeIdempotent_comp_homotopic_of_compact`,
  `finiteComplexesLemma`, `isFiniteCWTestIdentity_telescopeIdempotent`.
- **Corollary 2.7**: `telescopeIdempotent_homotopicRel_id_cellular`,
  `pointedIdempotents_cellular`, `splitsHomotopyIdempotent_of_isPointedHomotopyIdempotent`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

- Lemma 2.2 (`\label{UniversalCoverOfTel}`, `main.tex` lines 150–162): re-exported from
  `Papers.arxiv_2408_02785.TelescopeCover`.
- Exercise 2.4 (`\label{Exercise}`, `main.tex` lines 174–176): `splitting_homotopyEquiv_telescope`.
- Lemma 2.5 (`\label{FirstGeometricObstruction}`, `main.tex` lines 181–197):
  `telescopeIdempotent_isHomotopyIdempotent`, `splits_of_splits_telescopeIdempotent`,
  `firstGeometricObstruction`.
- Lemma 2.6 (`\label{FiniteComplexesLemma}`, `main.tex` lines 199–210):
  `finiteComplexesLemma`, `isFiniteCWTestIdentity_telescopeIdempotent`.
- Corollary 2.7 (`\label{PointedIdempotents}`, `main.tex` lines 213–228):
  `telescopeIdempotent_homotopicRel_id_cellular`, `pointedIdempotents_cellular`,
  `splitsHomotopyIdempotent_of_isPointedHomotopyIdempotent`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_02785

open AlgebraicTopology ContinuousMap Set Topology Topology.CWComplex Topology.RelCWComplex
  TauCeti
open scoped unitInterval

universe u v

/-! ### Part 3: Exercise 2.4 (Homotopy Invariance, Interleaving, and CW Type of Telescopes) -/

section Exercise24

variable {X : ℤ → Type u} [∀ n, TopologicalSpace (X n)]

private def homotopyBridgePiece {f₀ f₁ : ∀ n : ℤ, C(X n, X (n + 1))}
    (H : ∀ n, (f₀ n).Homotopy (f₁ n)) (n : ℤ) : C(X n × I, DoubleMappingTelescope f₁) :=
  ⟨fun q ↦
    if (q.2 : ℝ) ≤ 1 / 2 then
      DoubleMappingTelescope.mk f₁ ⟨n, (q.1, projIcc 0 1 zero_le_one (2 * (q.2 : ℝ)))⟩
    else
      DoubleMappingTelescope.mk f₁
        ⟨n + 1, (H n (projIcc 0 1 zero_le_one (2 - 2 * (q.2 : ℝ)), q.1), 0)⟩,
    Continuous.if_le
      ((DoubleMappingTelescope.mk f₁).continuous.comp
        (continuous_sigmaMk.comp (continuous_fst.prodMk (by fun_prop))))
      ((DoubleMappingTelescope.mk f₁).continuous.comp
        (continuous_sigmaMk.comp (((H n).continuous.comp (by fun_prop)).prodMk continuous_const)))
      (continuous_subtype_val.comp continuous_snd) continuous_const fun q hq ↦ by
        have h1 : projIcc 0 1 zero_le_one (2 * (q.2 : ℝ)) = (1 : I) := by
          rw [show 2 * (q.2 : ℝ) = 1 by linarith]; exact projIcc_of_right_le zero_le_one le_rfl
        have h2 : projIcc 0 1 zero_le_one (2 - 2 * (q.2 : ℝ)) = (1 : I) := by
          rw [show 2 - 2 * (q.2 : ℝ) = 1 by linarith]; exact projIcc_of_right_le zero_le_one le_rfl
        rw [h1, h2, (H n).apply_one]
        exact DoubleMappingTelescope.mk_glue f₁ n q.1⟩

private def homotopyBridgeMap {f₀ f₁ : ∀ n : ℤ, C(X n, X (n + 1))}
    (H : ∀ n, (f₀ n).Homotopy (f₁ n)) :
    C(DoubleMappingTelescope f₀, DoubleMappingTelescope f₁) :=
  telLift f₀ (homotopyBridgePiece H) fun n x ↦ by
    simp only [homotopyBridgePiece, ContinuousMap.coe_mk, Icc.coe_one, Icc.coe_zero]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
      ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (0 : ℝ) ≤ 1 / 2) h]
    have h0 : projIcc 0 1 zero_le_one (0 : ℝ) = (0 : I) := projIcc_of_le_left zero_le_one le_rfl
    rw [show (2 : ℝ) - 2 * 1 = 0 by ring, show (2 : ℝ) * 0 = 0 by ring, h0, (H n).apply_zero]

private theorem homotopyBridgeMap_mk {f₀ f₁ : ∀ n : ℤ, C(X n, X (n + 1))}
    (H : ∀ n, (f₀ n).Homotopy (f₁ n)) (n : ℤ) (x : X n) (t : I) :
    homotopyBridgeMap H (DoubleMappingTelescope.mk f₀ ⟨n, (x, t)⟩) =
      homotopyBridgePiece H n (x, t) :=
  telLift_mk f₀ (homotopyBridgePiece H) _ n x t

private theorem homotopyBridgeMap_symm_comp_homotopic_id {f₀ f₁ : ∀ n : ℤ, C(X n, X (n + 1))}
    (H : ∀ n, (f₀ n).Homotopy (f₁ n)) :
    ((homotopyBridgeMap fun n ↦ (H n).symm).comp (homotopyBridgeMap H)).Homotopic
      (ContinuousMap.id (DoubleMappingTelescope f₀)) := by
  have h1I : projIcc 0 1 zero_le_one (1 : ℝ) = (1 : I) := projIcc_of_right_le zero_le_one le_rfl
  have h0I : projIcc 0 1 zero_le_one (0 : ℝ) = (0 : I) := projIcc_of_le_left zero_le_one le_rfl
  let quarterCyl (n : ℤ) : C((X n × I) × I, DoubleMappingTelescope f₀) :=
    ⟨fun p ↦
      if (p.1.2 : ℝ) ≤ 1 / 4 then
        DoubleMappingTelescope.mk f₀ ⟨n, (p.1.1, projIcc 0 1 zero_le_one (4 * (p.1.2 : ℝ)))⟩
      else if (p.1.2 : ℝ) ≤ 1 / 2 then
        DoubleMappingTelescope.mk f₀
          ⟨n + 1,
            (H n (projIcc 0 1 zero_le_one ((1 - (p.2 : ℝ)) * (4 * (p.1.2 : ℝ) - 1)), p.1.1), 0)⟩
      else
        DoubleMappingTelescope.mk f₀
          ⟨n + 1,
            (H n (projIcc 0 1 zero_le_one ((1 - (p.2 : ℝ)) * (2 - 2 * (p.1.2 : ℝ))), p.1.1), 0)⟩,
      Continuous.if_le
        ((DoubleMappingTelescope.mk f₀).continuous.comp
          (continuous_sigmaMk.comp ((continuous_fst.comp continuous_fst).prodMk (by fun_prop))))
        (Continuous.if_le
          ((DoubleMappingTelescope.mk f₀).continuous.comp (continuous_sigmaMk.comp
            (((H n).continuous.comp (by fun_prop)).prodMk continuous_const)))
          ((DoubleMappingTelescope.mk f₀).continuous.comp (continuous_sigmaMk.comp
            (((H n).continuous.comp (by fun_prop)).prodMk continuous_const)))
          (by fun_prop) continuous_const fun p hp ↦ by
            rw [show 4 * (p.1.2 : ℝ) - 1 = 2 - 2 * (p.1.2 : ℝ) by linarith])
        (by fun_prop) continuous_const fun p hp ↦ by
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : (p.1.2 : ℝ) ≤ 1 / 2) h]
          have h4 : 4 * (p.1.2 : ℝ) = 1 := by linarith
          have h0 : (1 - (p.2 : ℝ)) * (4 * (p.1.2 : ℝ) - 1) = 0 := by rw [h4]; ring
          rw [h0, h4, h1I, h0I, (H n).apply_zero]
          exact DoubleMappingTelescope.mk_glue f₀ n p.1.1⟩
  let qHom := telHomotopy f₀ quarterCyl fun n x s ↦ by
    simp only [quarterCyl, ContinuousMap.coe_mk, Icc.coe_one, Icc.coe_zero]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num),
      ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (0 : ℝ) ≤ 1 / 4) h,
      show (1 - (s : ℝ)) * (2 - 2 * 1) = 0 by ring, show (4 : ℝ) * 0 = 0 by ring, h0I,
      (H n).apply_zero]
  let qMap : C(DoubleMappingTelescope f₀, DoubleMappingTelescope f₀) :=
    ⟨fun z ↦ qHom (1, z), qHom.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hStep1 :
      ((homotopyBridgeMap fun n ↦ (H n).symm).comp (homotopyBridgeMap H)).Homotopic qMap :=
    ⟨{ toFun := qHom
       continuous_toFun := qHom.continuous
       map_zero_left := fun z ↦ by
         obtain ⟨⟨n, x, t⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective f₀ z
         change qHom (0, _) = homotopyBridgeMap (fun k ↦ (H k).symm) (homotopyBridgeMap H _)
         rw [telHomotopy_mk, homotopyBridgeMap_mk]
         simp only [homotopyBridgePiece, quarterCyl, ContinuousMap.coe_mk, Icc.coe_zero,
           sub_zero, one_mul]
         by_cases ht1 : (t : ℝ) ≤ 1 / 4
         · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht1 h,
             ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : (t : ℝ) ≤ 1 / 2) h,
             homotopyBridgeMap_mk]
           simp only [homotopyBridgePiece, ContinuousMap.coe_mk]
           have h2t : (projIcc 0 1 zero_le_one (2 * (t : ℝ)) : ℝ) = 2 * (t : ℝ) :=
             congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith [t.2.1], by linarith⟩)
           rw [h2t, ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : 2 * (t : ℝ) ≤ 1 / 2) h,
             show (2 : ℝ) * (2 * (t : ℝ)) = 4 * (t : ℝ) by ring]
         · by_cases ht2 : (t : ℝ) ≤ 1 / 2
           · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht1,
               ite_eq_left_iff.mpr fun h ↦ absurd ht2 h,
               ite_eq_left_iff.mpr fun h ↦ absurd ht2 h, homotopyBridgeMap_mk]
             simp only [homotopyBridgePiece, ContinuousMap.coe_mk]
             have h2t : (projIcc 0 1 zero_le_one (2 * (t : ℝ)) : ℝ) = 2 * (t : ℝ) :=
               congrArg Subtype.val (projIcc_of_mem zero_le_one ⟨by linarith [t.2.1], by linarith⟩)
             rw [h2t, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith : ¬ 2 * (t : ℝ) ≤ 1 / 2)]
             simp only [ContinuousMap.Homotopy.symm_apply]
             have hmem1 : 4 * (t : ℝ) - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
             have hmem2 : 2 - 2 * (2 * (t : ℝ)) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
             have hI : projIcc 0 1 zero_le_one (4 * (t : ℝ) - 1) =
                 σ (projIcc 0 1 zero_le_one (2 - 2 * (2 * (t : ℝ)))) := Subtype.ext <| by
               simp [projIcc_of_mem zero_le_one hmem1, projIcc_of_mem zero_le_one hmem2]; ring
             rw [hI]
           · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht1,
               ite_eq_right_iff.mpr fun h ↦ absurd h ht2,
               ite_eq_right_iff.mpr fun h ↦ absurd h ht2, homotopyBridgeMap_mk]
             simp only [homotopyBridgePiece, ContinuousMap.coe_mk, Icc.coe_zero]
             rw [ite_eq_left_iff.mpr fun h ↦ absurd (by norm_num : (0 : ℝ) ≤ 1 / 2) h,
               show (2 : ℝ) * 0 = 0 by ring, h0I]
       map_one_left := fun _ ↦ rfl }⟩
  let linCyl (n : ℤ) : C((X n × I) × I, DoubleMappingTelescope f₀) :=
    ⟨fun p ↦ DoubleMappingTelescope.mk f₀ ⟨n, (p.1.1, projIcc 0 1 zero_le_one
      ((1 - (p.2 : ℝ)) * min 1 (4 * (p.1.2 : ℝ)) + (p.2 : ℝ) * (p.1.2 : ℝ)))⟩,
      (DoubleMappingTelescope.mk f₀).continuous.comp
        (continuous_sigmaMk.comp ((continuous_fst.comp continuous_fst).prodMk (by fun_prop)))⟩
  let lHom := telHomotopy f₀ linCyl fun n x s ↦ by
    simp only [linCyl, ContinuousMap.coe_mk, Icc.coe_one, Icc.coe_zero, mul_one, mul_zero]
    rw [show (1 - (s : ℝ)) * min 1 (4 : ℝ) + (s : ℝ) = 1 by rw [min_eq_left (by norm_num)]; ring,
      show (1 - (s : ℝ)) * min 1 (0 : ℝ) + 0 = 0 by rw [min_eq_right (by norm_num)]; ring,
      h1I, h0I]
    exact DoubleMappingTelescope.mk_glue f₀ n x
  have hStep2 : qMap.Homotopic (ContinuousMap.id (DoubleMappingTelescope f₀)) :=
    ⟨{ toFun := lHom
       continuous_toFun := lHom.continuous
       map_zero_left := fun z ↦ by
         obtain ⟨⟨n, x, t⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective f₀ z
         change lHom (0, _) = qHom (1, _)
         rw [telHomotopy_mk, telHomotopy_mk]
         simp only [linCyl, quarterCyl, ContinuousMap.coe_mk, Icc.coe_zero, Icc.coe_one,
           sub_zero, one_mul, zero_mul, add_zero, sub_self]
         by_cases ht1 : (t : ℝ) ≤ 1 / 4
         · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht1 h, min_eq_right (by linarith)]
         · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht1, min_eq_left (by linarith), h1I,
             DoubleMappingTelescope.mk_glue f₀ n x]
           split_ifs <;> rw [h0I, (H n).apply_zero]
       map_one_left := fun z ↦ by
         obtain ⟨⟨n, x, t⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective f₀ z
         rw [telHomotopy_mk]; simp [linCyl] }⟩
  exact hStep1.trans hStep2

/-- **Homotopy invariance of double mapping telescopes**: levelwise homotopic bonding maps yield
homotopy equivalent double mapping telescopes. -/
theorem doubleMappingTelescope_homotopyEquiv_of_homotopic
    {f₀ f₁ : ∀ n : ℤ, C(X n, X (n + 1))} (h : ∀ n, (f₀ n).Homotopic (f₁ n)) :
    Nonempty (DoubleMappingTelescope f₀ ≃ₕ DoubleMappingTelescope f₁) := by
  let H : ∀ n, (f₀ n).Homotopy (f₁ n) := fun n ↦ (h n).some
  refine ⟨{
    toFun := homotopyBridgeMap H
    invFun := homotopyBridgeMap fun n ↦ (H n).symm
    left_inv := homotopyBridgeMap_symm_comp_homotopic_id H
    right_inv := by
      have hsymm : (fun n ↦ ((H n).symm).symm) = H := by funext n; ext ⟨t, x⟩; simp
      simpa [hsymm] using homotopyBridgeMap_symm_comp_homotopic_id (fun n ↦ (H n).symm) }⟩

/-- **Homotopy invariance of `Telescope`**: homotopic self-maps have homotopy equivalent mapping
telescopes. -/
theorem telescope_homotopyEquiv_of_homotopic {K : Type u} [TopologicalSpace K]
    {f₀ f₁ : C(K, K)} (h : f₀.Homotopic f₁) :
    Nonempty (Telescope f₀ ≃ₕ Telescope f₁) :=
  doubleMappingTelescope_homotopyEquiv_of_homotopic (fun _ : ℤ ↦ h)

private def telescopeSlideMap {K : Type u} [TopologicalSpace K] (f : C(K, K)) :
    C(Telescope f, Telescope f) :=
  telLift (fun _ : ℤ ↦ f)
    (fun n ↦ ⟨fun q ↦ DoubleMappingTelescope.mk (fun _ : ℤ ↦ f) ⟨n + 1, (f q.1, q.2)⟩,
      (DoubleMappingTelescope.mk _).continuous.comp
        ((@continuous_sigmaMk ℤ (fun _ ↦ K × I) _ (n + 1)).comp
          ((f.continuous.comp continuous_fst).prodMk continuous_snd))⟩)
    fun n x ↦ DoubleMappingTelescope.mk_glue (fun _ : ℤ ↦ f) (n + 1) (f x)

private theorem telescopeSlideMap_homotopic_id {K : Type u} [TopologicalSpace K] (f : C(K, K)) :
    (telescopeSlideMap f).Homotopic (ContinuousMap.id (Telescope f)) := by
  have h1I : projIcc 0 1 zero_le_one (1 : ℝ) = (1 : I) := projIcc_of_right_le zero_le_one le_rfl
  have h0I : projIcc 0 1 zero_le_one (0 : ℝ) = (0 : I) := projIcc_of_le_left zero_le_one le_rfl
  let slideCyl (n : ℤ) : C((K × I) × I, Telescope f) :=
    ⟨fun p ↦
      if (p.1.2 : ℝ) + (p.2 : ℝ) ≤ 1 then
        DoubleMappingTelescope.mk (fun _ : ℤ ↦ f)
          ⟨n, (p.1.1, projIcc 0 1 zero_le_one ((p.1.2 : ℝ) + (p.2 : ℝ)))⟩
      else
        DoubleMappingTelescope.mk (fun _ : ℤ ↦ f)
          ⟨n + 1, (f p.1.1, projIcc 0 1 zero_le_one ((p.1.2 : ℝ) + (p.2 : ℝ) - 1))⟩,
      Continuous.if_le
        ((DoubleMappingTelescope.mk _).continuous.comp
          (continuous_sigmaMk.comp ((continuous_fst.comp continuous_fst).prodMk (by fun_prop))))
        ((DoubleMappingTelescope.mk _).continuous.comp (continuous_sigmaMk.comp
          ((f.continuous.comp (continuous_fst.comp continuous_fst)).prodMk (by fun_prop))))
        (by fun_prop) continuous_const fun p hp ↦ by
          rw [hp, sub_self, h1I, h0I]
          exact DoubleMappingTelescope.mk_glue (fun _ : ℤ ↦ f) n p.1.1⟩
  let sHom := telHomotopy (fun _ : ℤ ↦ f) slideCyl fun n x s ↦ by
    simp only [slideCyl, ContinuousMap.coe_mk, Icc.coe_one, Icc.coe_zero, zero_add]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd s.2.2 h]
    split_ifs with h1
    · obtain rfl : s = 0 := Subtype.ext (show (s : ℝ) = 0 by linarith [s.2.1])
      simp only [Icc.coe_zero, add_zero, h1I, h0I]
      exact DoubleMappingTelescope.mk_glue (fun _ : ℤ ↦ f) n x
    · simp
  exact ContinuousMap.Homotopic.symm ⟨{
    toFun := sHom
    continuous_toFun := sHom.continuous
    map_zero_left := fun z ↦ by
      obtain ⟨⟨n, x, t⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective (fun _ : ℤ ↦ f) z
      change sHom (0, _) = _; rw [telHomotopy_mk]; simp [slideCyl, t.2.2]
    map_one_left := fun z ↦ by
      obtain ⟨⟨n, x, t⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective (fun _ : ℤ ↦ f) z
      change sHom (1, _) = telescopeSlideMap f _
      rw [telHomotopy_mk, telescopeSlideMap, telLift_mk]
      simp only [slideCyl, ContinuousMap.coe_mk, Icc.coe_one]
      split_ifs with h1
      · obtain rfl : t = 0 := Subtype.ext (show (t : ℝ) = 0 by linarith [t.2.1])
        simp only [Icc.coe_zero, zero_add, h1I]
        exact DoubleMappingTelescope.mk_glue (fun _ : ℤ ↦ f) n x
      · simp }⟩

/-- **Interleaving homotopy equivalence**: `Telescope (u.comp d) ≃ₕ Telescope (d.comp u)`. -/
theorem telescope_comp_homotopyEquiv {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    (d : C(K, L)) (u : C(L, K)) :
    Nonempty (Telescope (u.comp d) ≃ₕ Telescope (d.comp u)) := by
  let φ : C(Telescope (u.comp d), Telescope (d.comp u)) :=
    telescopeSeqMap (fun _ ↦ d) (fun _ _ ↦ rfl)
  let ψ : C(Telescope (d.comp u), Telescope (u.comp d)) :=
    telLift (fun _ : ℤ ↦ d.comp u)
      (fun n ↦ ⟨fun q ↦ DoubleMappingTelescope.mk (fun _ : ℤ ↦ u.comp d) ⟨n + 1, (u q.1, q.2)⟩,
        (DoubleMappingTelescope.mk _).continuous.comp
          ((@continuous_sigmaMk ℤ (fun _ ↦ K × I) _ (n + 1)).comp
            ((u.continuous.comp continuous_fst).prodMk continuous_snd))⟩)
      fun n y ↦ DoubleMappingTelescope.mk_glue (fun _ : ℤ ↦ u.comp d) (n + 1) (u y)
  have hψφ : ψ.comp φ = telescopeSlideMap (u.comp d) := by
    ext z; obtain ⟨⟨n, x, t⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective _ z
    rw [ContinuousMap.comp_apply, telescopeSeqMap_mk, telescopeSlideMap, telLift_mk, telLift_mk]
    rfl
  have hφψ : φ.comp ψ = telescopeSlideMap (d.comp u) := by
    ext z; obtain ⟨⟨n, y, t⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective _ z
    dsimp only [φ, ψ, ContinuousMap.comp_apply]
    rw [telLift_mk]
    dsimp only [ContinuousMap.coe_mk]
    rw [telescopeSeqMap_mk, telescopeSlideMap, telLift_mk]
    rfl
  exact ⟨{
    toFun := φ
    invFun := ψ
    left_inv := hψφ ▸ telescopeSlideMap_homotopic_id (u.comp d)
    right_inv := hφψ ▸ telescopeSlideMap_homotopic_id (d.comp u) }⟩

/-- **Identity telescope equivalence**: `Telescope (.id L) ≃ₕ L`. -/
theorem telescope_id_homotopyEquiv (L : Type u) [TopologicalSpace L] :
    Nonempty (Telescope (ContinuousMap.id L) ≃ₕ L) := by
  let proj : C(Telescope (.id L), L) :=
    telLift (fun _ : ℤ ↦ ContinuousMap.id L) (fun _ ↦ ⟨Prod.fst, continuous_fst⟩) (fun _ _ ↦ rfl)
  have hproj_mk : ∀ (n : ℤ) (y : L) (t : I),
      proj (DoubleMappingTelescope.mk (fun _ : ℤ ↦ ContinuousMap.id L) ⟨n, (y, t)⟩) = y :=
    fun n y t ↦ telLift_mk (fun _ : ℤ ↦ ContinuousMap.id L)
      (fun _ ↦ ⟨Prod.fst, continuous_fst⟩) (fun _ _ ↦ rfl) n y t
  let rayProd : L × ℝ → Telescope (.id L) := fun p ↦
    DoubleMappingTelescope.mk (fun _ : ℤ ↦ ContinuousMap.id L)
      ⟨⌊p.2⌋, (p.1, ⟨p.2 - (⌊p.2⌋ : ℝ), sub_nonneg.mpr (Int.floor_le p.2),
        (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one p.2)).le⟩)⟩
  have hrayProd_cont : Continuous rayProd := by
    have hpiece : ∀ m : ℤ, Continuous (fun p : L × ℝ ↦
        DoubleMappingTelescope.mk (fun _ : ℤ ↦ ContinuousMap.id L)
          ⟨m, (p.1, projIcc 0 1 zero_le_one (p.2 - (m : ℝ)))⟩) := fun m ↦
      (DoubleMappingTelescope.mk _).continuous.comp
        (continuous_sigmaMk.comp (continuous_fst.prodMk (by fun_prop)))
    have hfloor_eq : ∀ (p : L × ℝ) (m : ℤ), ⌊p.2⌋ = m →
        DoubleMappingTelescope.mk (fun _ : ℤ ↦ ContinuousMap.id L)
          ⟨m, (p.1, projIcc 0 1 zero_le_one (p.2 - (m : ℝ)))⟩ = rayProd p := fun p m hm ↦ by
      dsimp only [rayProd]
      have h0 : 0 ≤ p.2 - (m : ℝ) := by rw [← hm]; exact sub_nonneg.mpr (Int.floor_le p.2)
      have h1 : p.2 - (m : ℝ) ≤ 1 := by
        rw [← hm]; exact (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one p.2)).le
      subst hm
      exact congrArg (DoubleMappingTelescope.mk _)
        (Sigma.ext rfl (heq_of_eq (Prod.ext rfl (projIcc_of_mem zero_le_one ⟨h0, h1⟩))))
    refine continuous_iff_continuousAt.mpr fun p₀ ↦ ?_
    let k := ⌊p₀.2⌋
    rcases lt_or_eq_of_le (Int.floor_le p₀.2 : (k : ℝ) ≤ p₀.2) with hlt | heq
    · refine (hpiece k).continuousAt.congr (Filter.eventually_of_mem
        ((isOpen_Ioo.preimage continuous_snd).mem_nhds ⟨hlt, Int.lt_floor_add_one p₀.2⟩)
        fun p hp ↦ hfloor_eq p k (Int.floor_eq_iff.mpr ⟨hp.1.le, hp.2⟩))
    · have h1I : projIcc 0 1 zero_le_one (1 : ℝ) = (1 : I) := projIcc_of_right_le zero_le_one le_rfl
      have h0I : projIcc 0 1 zero_le_one (0 : ℝ) = (0 : I) := projIcc_of_le_left zero_le_one le_rfl
      have hglue : ∀ y : L, DoubleMappingTelescope.mk (fun _ : ℤ ↦ ContinuousMap.id L)
          ⟨k - 1, (y, projIcc 0 1 zero_le_one ((k : ℝ) - ((k - 1 : ℤ) : ℝ)))⟩ =
        DoubleMappingTelescope.mk (fun _ : ℤ ↦ ContinuousMap.id L)
          ⟨k, (y, projIcc 0 1 zero_le_one ((k : ℝ) - (k : ℝ)))⟩ := fun y ↦ by
        rw [show (k : ℝ) - ((k - 1 : ℤ) : ℝ) = 1 by push_cast; ring, sub_self, h1I, h0I,
          DoubleMappingTelescope.mk_glue]
        have hk : k - 1 + 1 = k := by omega
        exact congrArg (DoubleMappingTelescope.mk _) (Sigma.ext hk (heq_of_eq rfl))
      have hψ : Continuous (fun p : L × ℝ ↦
          if p.2 ≤ (k : ℝ) then
            DoubleMappingTelescope.mk (fun _ : ℤ ↦ ContinuousMap.id L)
              ⟨k - 1, (p.1, projIcc 0 1 zero_le_one (p.2 - ((k - 1 : ℤ) : ℝ)))⟩
          else
            DoubleMappingTelescope.mk (fun _ : ℤ ↦ ContinuousMap.id L)
              ⟨k, (p.1, projIcc 0 1 zero_le_one (p.2 - (k : ℝ)))⟩) :=
        Continuous.if_le (hpiece (k - 1)) (hpiece k) continuous_snd continuous_const
          fun p hp ↦ by rw [hp]; exact hglue p.1
      refine hψ.continuousAt.congr (Filter.eventually_of_mem
        (((isOpen_Ioo (a := (k : ℝ) - 1) (b := (k : ℝ) + 1)).preimage continuous_snd).mem_nhds
          ⟨by linarith, by linarith⟩) fun p hp ↦ ?_)
      dsimp only
      rcases lt_or_ge p.2 (k : ℝ) with hlt' | hge'
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt'.le h]
        exact hfloor_eq p (k - 1)
          (Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hp.1], by push_cast; linarith⟩)
      · rcases eq_or_lt_of_le hge' with hpk | hgt'
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hpk.ge h, ← hpk, hglue p.1,
            show p = (p.1, (k : ℝ)) from Prod.ext rfl hpk.symm]
          exact hfloor_eq (p.1, (k : ℝ)) k (Int.floor_intCast k)
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt'.not_ge]
          exact hfloor_eq p k (Int.floor_eq_iff.mpr ⟨hgt'.le, hp.2⟩)
  refine ⟨{
    toFun := proj
    invFun := telescopeIncl (.id L) 0
    left_inv := ContinuousMap.Homotopic.symm ⟨{
      toFun := fun p ↦ rayProd (proj p.2, (1 - (p.1 : ℝ)) * doubleTelescopeHeight _ p.2)
      continuous_toFun := hrayProd_cont.comp ((proj.continuous.comp continuous_snd).prodMk
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          ((doubleTelescopeHeight _).continuous.comp continuous_snd)))
      map_zero_left := fun z ↦ by
        obtain ⟨⟨n, y, t⟩, rfl⟩ := DoubleMappingTelescope.mk_surjective _ z
        simp only [Icc.coe_zero, sub_zero, one_mul, doubleTelescopeHeight_mk, hproj_mk, rayProd]
        rcases lt_or_eq_of_le t.2.2 with ht | ht
        · have hfl : ⌊(n : ℝ) + (t : ℝ)⌋ = n :=
            Int.floor_eq_iff.mpr ⟨by linarith [t.2.1], by linarith⟩
          refine congrArg (DoubleMappingTelescope.mk _) (Sigma.ext hfl ?_)
          have h : ∀ (k : ℤ) (_ : k = n) (hk0 : 0 ≤ (n : ℝ) + (t : ℝ) - (k : ℝ))
              (hk1 : (n : ℝ) + (t : ℝ) - (k : ℝ) ≤ 1),
              (⟨k, (y, ⟨(n : ℝ) + (t : ℝ) - (k : ℝ), hk0, hk1⟩)⟩ :
                DoubleTelescopePre (fun _ : ℤ ↦ L)).2 ≍
                (⟨n, (y, t)⟩ : DoubleTelescopePre (fun _ : ℤ ↦ L)).2 := by
            rintro _ rfl hk0 hk1; exact heq_of_eq (Prod.ext rfl (Subtype.ext (by simp)))
          exact h ⌊(n : ℝ) + (t : ℝ)⌋ hfl (sub_nonneg.mpr (Int.floor_le _))
            (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le
        · obtain rfl : t = 1 := Subtype.ext ht
          have hr : (n : ℝ) + ((1 : I) : ℝ) = ((n + 1 : ℤ) : ℝ) := by simp
          rw [hr, DoubleMappingTelescope.mk_glue]; simp [Int.floor_intCast]
      map_one_left := fun z ↦ by simp [rayProd, telescopeIncl_apply] }⟩
    right_inv := by
      have heq : proj.comp (telescopeIncl (.id L) 0) = ContinuousMap.id L := by
        ext y; rw [ContinuousMap.comp_apply, telescopeIncl_apply, hproj_mk]; rfl
      rw [heq] }⟩

/-- **Exercise 2.4 (`\label{Exercise}`, `main.tex` lines 181–183)**: if a homotopy idempotent
`f : K → K` splits as `d : K → L` and `u : L → K`, then `L` is homotopy equivalent to `Tel(f)`. -/
theorem splitting_homotopyEquiv_telescope {K L : Type u} [TopologicalSpace K] [TopologicalSpace L]
    {f : C(K, K)} (d : C(K, L)) (u : C(L, K))
    (hdu : (d.comp u).Homotopic (.id L)) (hud : f.Homotopic (u.comp d)) :
    Nonempty (L ≃ₕ Telescope f) := by
  obtain ⟨e₁⟩ := telescope_id_homotopyEquiv L
  obtain ⟨e₂⟩ := telescope_homotopyEquiv_of_homotopic hdu.symm
  obtain ⟨e₃⟩ := telescope_comp_homotopyEquiv d u
  obtain ⟨e₄⟩ := telescope_homotopyEquiv_of_homotopic hud.symm
  exact ⟨((e₁.symm.trans e₂).trans e₃.symm).trans e₄⟩

/-- If `f` is homotopic to a cellular self-map of a Hausdorff CW complex `K`, then `Telescope f`
has CW type. -/
theorem cwType_telescope_of_homotopic_cellular {K : Type u} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ : Set K)] {f f' : C(K, K)} (h : f.Homotopic f')
    (hf' : IsCellular (univ : Set K) (univ : Set K) (TopCat.ofHom (f'.restrictPreimage univ))) :
    CWType (Telescope f) := by
  obtain ⟨e⟩ := telescope_homotopyEquiv_of_homotopic h
  have : CWType (Telescope f') := cwType_telescope f' hf'
  exact e.cwType

/-- For **every** continuous self-map `f : C(K, K)` of a Hausdorff CW complex `K` (cellular or
not), `Telescope f` has CW type. -/
theorem cwType_telescope_of_cwComplex {K : Type u} [TopologicalSpace K] [T2Space K]
    [CWComplex (univ : Set K)] (f : C(K, K)) : CWType (Telescope f) := by
  let fU : TopCat.of (univ : Set K) ⟶ TopCat.of (univ : Set K) :=
    TopCat.ofHom ⟨fun x ↦ ⟨f x.1, trivial⟩, (f.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨g, hg_cell, hg_hom⟩ := TauCeti.exists_isCellular_homotopic fU
  let eUniv := Homeomorph.Set.univ K
  let f' : C(K, K) := (eUniv : C((univ : Set K), K)).comp
    (g.hom.comp (eUniv.symm : C(K, (univ : Set K))))
  have hf'_eq : TopCat.ofHom (f'.restrictPreimage (univ : Set K)) = g := by ext ⟨x, _⟩; rfl
  have hf'_hom : f.Homotopic f' := by
    have h1 := ((ContinuousMap.Homotopic.refl (eUniv : C((univ : Set K), K))).comp hg_hom).comp
      (ContinuousMap.Homotopic.refl (eUniv.symm : C(K, (univ : Set K))))
    have hleft : ((eUniv : C((univ : Set K), K)).comp fU.hom).comp
        (eUniv.symm : C(K, (univ : Set K))) = f := by ext x; rfl
    have hright : ((eUniv : C((univ : Set K), K)).comp g.hom).comp
        (eUniv.symm : C(K, (univ : Set K))) = f' := by ext x; rfl
    rwa [hleft, hright] at h1
  exact cwType_telescope_of_homotopic_cellular hf'_hom (hf'_eq ▸ hg_cell)

end Exercise24

/-! ### Part 4: Lemma 2.5 (`firstGeometricObstruction`) and Lemma 2.6 (`finiteComplexesLemma`) -/

section GeometricObstruction

variable {K : Type u} [TopologicalSpace K]

/-- **Lemma 2.5 (part 1)**: `g = d ∘ u : Telescope f → Telescope f` is a homotopy idempotent. -/
theorem telescopeIdempotent_isHomotopyIdempotent (f : C(K, K))
    (H : ContinuousMap.Homotopy f (f.comp f)) :
    IsHomotopyIdempotent (telescopeIdempotent f H) := by
  have hdf := telescopeDown_comp_f_homotopic_self f H
  have hdf2 : ((telescopeDown f).comp (f.comp f)).Homotopic (telescopeDown f) := by
    have h1 : (telescopeDown f).comp (f.comp f) = ((telescopeDown f).comp f).comp f := by
      ext x; rfl
    rw [h1]; exact (hdf.comp (ContinuousMap.Homotopic.refl f)).trans hdf
  have hgg : (telescopeIdempotent f H).comp (telescopeIdempotent f H) =
      ((telescopeDown f).comp (f.comp f)).comp (telescopeUp f H) := by
    ext z; simp [telescopeIdempotent_apply]
  rw [isHomotopyIdempotent_def, hgg, telescopeIdempotent_def]
  exact hdf2.comp (ContinuousMap.Homotopic.refl (telescopeUp f H))

/-- **Lemma 2.5 (part 2)**: if `telescopeIdempotent f H` splits, then `f` splits. -/
theorem splits_of_splits_telescopeIdempotent (f : C(K, K))
    (H : ContinuousMap.Homotopy f (f.comp f))
    (hs : SplitsHomotopyIdempotent (telescopeIdempotent f H)) :
    SplitsHomotopyIdempotent f := by
  rw [splitsHomotopyIdempotent_def] at hs ⊢
  rcases hs with ⟨L, τL, hT2L, hCWL, d₁, u₁, hd₁u₁, hu₁d₁⟩
  let d := telescopeDown f
  let u := telescopeUp f H
  let g := telescopeIdempotent f H
  refine ⟨L, τL, hT2L, hCWL, d₁.comp d, u.comp u₁, ?_, ?_⟩
  · have h1 : (d₁.comp d).comp (u.comp u₁) = d₁.comp (g.comp u₁) := by
      ext y; simp [g, d, u, telescopeIdempotent_apply]
    have h2 : (d₁.comp (g.comp u₁)).Homotopic ((d₁.comp u₁).comp (d₁.comp u₁)) := by
      have ha : d₁.comp ((u₁.comp d₁).comp u₁) = (d₁.comp u₁).comp (d₁.comp u₁) := by ext y; rfl
      rw [← ha]
      exact (ContinuousMap.Homotopic.refl d₁).comp (hu₁d₁.comp (ContinuousMap.Homotopic.refl u₁))
    rw [h1]; exact h2.trans (by simpa using hd₁u₁.comp hd₁u₁)
  · have h1 : (u.comp u₁).comp (d₁.comp d) = u.comp ((u₁.comp d₁).comp d) := by ext x; rfl
    have h2 : (u.comp (g.comp d)).Homotopic ((u.comp u₁).comp (d₁.comp d)) := by
      rw [h1]
      exact (ContinuousMap.Homotopic.refl u).comp (hu₁d₁.comp (ContinuousMap.Homotopic.refl d))
    have h3 : u.comp (g.comp d) = (f.comp f).comp (f.comp f) := by
      ext x; simp [g, u, d, telescopeIdempotent_apply]
    have hf2 : f.Homotopic (f.comp f) := ⟨H⟩
    exact ((hf2.trans (hf2.comp hf2)).trans (h3 ▸ ContinuousMap.Homotopic.refl _)).trans h2

/-- **Lemma 2.5 (`\label{FirstGeometricObstruction}`, `main.tex` lines 187–204)**:
`g = d ∘ u : Tel(f) → Tel(f)` is a homotopy idempotent and, if it splits, then so does `f`. -/
theorem firstGeometricObstruction (f : C(K, K))
    (H : ContinuousMap.Homotopy f (f.comp f)) :
    IsHomotopyIdempotent (telescopeIdempotent f H) ∧
      (SplitsHomotopyIdempotent (telescopeIdempotent f H) → SplitsHomotopyIdempotent f) :=
  ⟨telescopeIdempotent_isHomotopyIdempotent f H, splits_of_splits_telescopeIdempotent f H⟩

/-- **Lemma 2.6 (compact-domain form)**: for any compact space `L` and continuous map
`h : C(L, Telescope f)`, `(telescopeIdempotent f H).comp h` is homotopic to `h`. -/
theorem telescopeIdempotent_comp_homotopic_of_compact
    {L : Type v} [TopologicalSpace L] [CompactSpace L]
    (f : C(K, K)) (H : ContinuousMap.Homotopy f (f.comp f)) (h : C(L, Telescope f)) :
    ((telescopeIdempotent f H).comp h).Homotopic h := by
  obtain ⟨n, _, k, hk⟩ := exists_homotopic_doubleTelescopeIncl_comp_of_le (fun _ : ℤ ↦ f) h 1
  rw [← telescopeIncl_eq_double f n] at hk
  have h1 := (ContinuousMap.Homotopic.refl (telescopeIdempotent f H)).comp hk
  have h2 : (telescopeIdempotent f H).comp ((telescopeIncl f n).comp k) =
      ((telescopeDown f).comp f).comp k := by ext l; simp [telescopeIdempotent_apply]
  have h3 : (((telescopeDown f).comp f).comp k).Homotopic ((telescopeDownAt f (n + 1)).comp k) := by
    have h0 : (telescopeDown f).Homotopic (telescopeDownAt f (n + 1)) := by
      rw [telescopeDown_def]; exact telescopeDownAt_homotopic f H 0 (n + 1)
    exact ((telescopeDown_comp_f_homotopic_self f H).trans h0).comp (ContinuousMap.Homotopic.refl k)
  have h4 : ((telescopeDownAt f (n + 1)).comp k).Homotopic ((telescopeIncl f n).comp k) := by
    rw [telescopeDownAt_def]
    exact (telescopeIncl_homotopic_succ_comp f n).symm.comp (ContinuousMap.Homotopic.refl k)
  exact ((h1.trans (h2 ▸ h3)).trans h4).trans hk.symm

/-- **Lemma 2.6 (`\label{FiniteComplexesLemma}`, `main.tex` lines 206–219)**: for every finite CW
complex `L` and continuous map `h : C(L, Telescope f)`,
`((telescopeIdempotent f H).comp h).Homotopic h`. -/
theorem finiteComplexesLemma
    {L : Type v} [TopologicalSpace L] [CWComplex (univ (α := L))]
    [RelCWComplex.Finite (univ (α := L))]
    (f : C(K, K)) (H : ContinuousMap.Homotopy f (f.comp f)) (h : C(L, Telescope f)) :
    ((telescopeIdempotent f H).comp h).Homotopic h := by
  have : CompactSpace L :=
    isCompact_univ_iff.mp (Topology.CWComplex.isCompact_of_finite (C := (univ : Set L)))
  exact telescopeIdempotent_comp_homotopic_of_compact f H h

/-- **Lemma 2.6 (`IsFiniteCWTestIdentity` form)**: `telescopeIdempotent f H` acts as the identity
on homotopy classes of maps from all finite CW complexes. -/
theorem isFiniteCWTestIdentity_telescopeIdempotent (f : C(K, K))
    (H : ContinuousMap.Homotopy f (f.comp f)) :
    IsFiniteCWTestIdentity (telescopeIdempotent f H) := by
  rw [isFiniteCWTestIdentity_iff]
  intro L _ _ _ _ h
  exact finiteComplexesLemma f H h

end GeometricObstruction

/-! ### Part 5: Corollary 2.8 (`pointedIdempotents`) -/

section PointedIdempotents

variable {K : Type u} [TopologicalSpace K]

private theorem iterate_homotopicRel_of_pointed {f : C(K, K)} {x₀ : K} (hx₀ : f x₀ = x₀)
    (H : f.HomotopyRel (f.comp f) {x₀}) :
    ∀ {n : ℕ}, 1 ≤ n → (⟨f^[n], f.continuous.iterate n⟩ : C(K, K)).HomotopicRel f {x₀}
  | 0, hn => by omega
  | 1, _ => by
    have heq : (⟨f^[1], f.continuous.iterate 1⟩ : C(K, K)) = f := by ext x; simp
    rw [heq]; exact ContinuousMap.HomotopicRel.refl f
  | n + 2, _ => by
    have ih := iterate_homotopicRel_of_pointed hx₀ H (n := n + 1) (by omega)
    have hcomp : (⟨f^[n + 2], f.continuous.iterate (n + 2)⟩ : C(K, K)) =
        f.comp ⟨f^[n + 1], f.continuous.iterate (n + 1)⟩ := by
      ext x; exact Function.iterate_succ_apply' (⇑f) (n + 1) x
    rw [hcomp]
    obtain ⟨Kih⟩ := ih
    have h1 : (f.comp ⟨f^[n + 1], f.continuous.iterate (n + 1)⟩).HomotopicRel (f.comp f) {x₀} :=
      ⟨{ toFun := fun p ↦ f (Kih p)
         continuous_toFun := f.continuous.comp Kih.continuous
         map_zero_left := fun x ↦ congrArg f (Kih.apply_zero x)
         map_one_left := fun x ↦ congrArg f (Kih.apply_one x)
         prop' := fun t x hx ↦ by obtain rfl : x = x₀ := hx; exact congrArg f (Kih.eq_fst t rfl) }⟩
    exact h1.trans ⟨H.symm⟩

/-- In the pointed case (`f x₀ = x₀`, `H : f.HomotopyRel (f.comp f) {x₀}`), the telescope
idempotent `g = telescopeIdempotent f H.toHomotopy` induces the identity on all higher homotopy
groups `π_{n+1}(Telescope f, telescopeIncl f 0 x₀)`. -/
theorem telescopeIdempotent_map_homotopyGroup_eq_id
    (f : C(K, K)) {x₀ : K} (hx₀ : f x₀ = x₀) (H : f.HomotopyRel (f.comp f) {x₀}) (n : ℕ)
    (a : π_ (n + 1) (Telescope f) (telescopeIncl f 0 x₀)) :
    HomotopyGroup.map (telescopeIdempotent f H.toHomotopy)
      (by simp [telescopeIdempotent_apply, telescopeUp_mk, hx₀]) a = a := by
  let g := telescopeIdempotent f H.toHomotopy
  have hg_ray : ∀ r : ℝ, g (telescopeRay f x₀ hx₀ r) = telescopeIncl f 0 x₀ := fun r ↦ by
    rw [telescopeRay_apply]
    simp only [g, telescopeIdempotent_apply, telescopeUp_mk, telescopeDown_apply]
    have hH : H.toHomotopy (⟨r - (⌊r⌋ : ℝ), sub_nonneg.mpr (Int.floor_le r),
        by linarith [Int.lt_floor_add_one r]⟩, x₀) = f x₀ := H.eq_fst _ rfl
    rw [hH, hx₀, hx₀, telescopeIncl_apply]
  suffices h : ∀ (b : π_ (n + 1) (Telescope f) (doubleTelescopeIncl (fun _ : ℤ ↦ f) 0 x₀)),
      HomotopyGroup.map g (by rw [← telescopeIncl_eq_double]; simp [g, telescopeIdempotent_apply,
        telescopeUp_mk, hx₀]) b = b by
    have htrans : ∀ {w : Telescope f} (hw : w = doubleTelescopeIncl (fun _ : ℤ ↦ f) 0 x₀)
        (hgw : g w = w) (c : π_ (n + 1) (Telescope f) w), HomotopyGroup.map g hgw c = c := by
      rintro _ rfl hgw c; exact h c
    exact htrans (by rw [telescopeIncl_eq_double]) _ a
  intro b
  let z₀ := doubleTelescopeIncl (fun _ : ℤ ↦ f) 0 x₀
  have hz₀_incl : telescopeIncl f 0 x₀ = z₀ := by rw [telescopeIncl_eq_double]
  have hg₀ : g z₀ = z₀ := by
    rw [← hz₀_incl]; simp [g, telescopeIdempotent_apply, telescopeUp_mk, hx₀]
  obtain ⟨p, hp⟩ := Quotient.exists_rep b
  obtain ⟨N, hN, _, q, hfac⟩ := exists_genLoop_stage_factorization (fun _ : ℤ ↦ f)
    (fun _ ↦ x₀) (fun _ ↦ hx₀) p 1
  let γN := stagePushRayPath (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) N hN
  let qC : π_ (n + 1) K x₀ := ⟦q⟧
  have hfac' : homotopyGroupTransport γN b =
      HomotopyGroup.map (doubleTelescopeIncl (fun _ : ℤ ↦ f) N) rfl qC := hp ▸ hfac
  have hp_eq : b =
      homotopyGroupTransport γN.symm
        (HomotopyGroup.map (doubleTelescopeIncl (fun _ : ℤ ↦ f) N) rfl qC) := by
    have hinv := congrArg (homotopyGroupTransport γN.symm) hfac'
    rwa [transport_symm_cancel] at hinv
  have hgN : g (doubleTelescopeIncl (fun _ : ℤ ↦ f) N x₀) = z₀ := by
    rw [← telescopeIncl_eq_double f N, ← hz₀_incl]
    simp [g, telescopeIdempotent_apply, telescopeUp_mk, hx₀]
  have hg_p : HomotopyGroup.map g hg₀ b =
      HomotopyGroup.map (g.comp (doubleTelescopeIncl (fun _ : ℤ ↦ f) N)) hgN qC := by
    rw [hp_eq, ← HomotopyGroup.map_comp_apply g hgN (doubleTelescopeIncl (fun _ : ℤ ↦ f) N) rfl]
    have htr_const : ∀ {y₁ y₂ : Telescope f}
        (hy₁ : g (doubleTelescopeIncl (fun _ : ℤ ↦ f) N x₀) = y₁)
        (hy₂ : g z₀ = y₂) (hα : ∀ t, g (γN.symm t) = y₁) (hy12 : y₁ = y₂)
        (v : π_ (n + 1) (Telescope f) (doubleTelescopeIncl (fun _ : ℤ ↦ f) N x₀)),
        HomotopyGroup.map g hy₂ (homotopyGroupTransport γN.symm v) =
          Equiv.cast (congrArg (π_ (n + 1) (Telescope f)) hy12) (HomotopyGroup.map g hy₁ v) := by
      rintro _ _ rfl rfl hα hy12 v
      have h1 := TauCeti.map_homotopyGroupEquivOfPath g γN.symm v
      have hpath : γN.symm.map g.continuous =
          (Path.refl (g (doubleTelescopeIncl (fun _ : ℤ ↦ f) N x₀))).cast rfl hy12.symm := by
        ext t; exact hα t
      simp only [TauCeti.homotopyGroupEquivOfPath_apply] at h1
      rw [hpath] at h1
      have hcast : ∀ {w : Telescope f} (hw : g (doubleTelescopeIncl (fun _ : ℤ ↦ f) N x₀) = w)
          (u : π_ (n + 1) (Telescope f) (g (doubleTelescopeIncl (fun _ : ℤ ↦ f) N x₀))),
          homotopyGroupTransport ((Path.refl _).cast rfl hw.symm) u =
            Equiv.cast (congrArg (π_ (n + 1) (Telescope f)) hw) u := by
        rintro _ rfl u; exact congrFun TauCeti.homotopyGroupTransport_refl u
      exact h1.trans (hcast hy12 _)
    have hray_val : ∀ t, g (γN.symm t) = z₀ := fun t ↦ by
      obtain ⟨r, hr⟩ := stagePushHomotopy_ray (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) N (σ t)
      have hγ : γN.symm t = doubleTelescopeRay (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) r := by
        change stagePushRayPath (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) N hN (σ t) = _
        rw [stagePushRayPath_apply]; exact hr.symm
      rw [hγ, ← telescopeRay_def, ← hz₀_incl]; exact hg_ray r
    simpa using htr_const hgN hg₀ hray_val rfl
      (HomotopyGroup.map (doubleTelescopeIncl (fun _ : ℤ ↦ f) N) rfl qC)
  have hgι : g.comp (doubleTelescopeIncl (fun _ : ℤ ↦ f) N) =
      (doubleTelescopeIncl (fun _ : ℤ ↦ f) 0).comp (f.comp f) := by
    ext x; rw [← telescopeIncl_eq_double f N, ← telescopeIncl_eq_double f 0]
    simp [g, telescopeIdempotent_apply, telescopeUp_mk]
  let K₂ : ((doubleTelescopeIncl (fun _ : ℤ ↦ f) 0).comp (f.comp f)).Homotopy
      ((doubleTelescopeIncl (fun _ : ℤ ↦ f) (N + 1)).comp
        ⟨f^[((N + 1).toNat + 2)], f.continuous.iterate _⟩) :=
    { toFun := fun p ↦ stagePushHomotopy (fun _ : ℤ ↦ f) (N + 1)
        (p.1, doubleTelescopeIncl (fun _ : ℤ ↦ f) 0 (f (f p.2)))
      continuous_toFun := (stagePushHomotopy (fun _ : ℤ ↦ f) (N + 1)).continuous.comp
        (continuous_fst.prodMk ((doubleTelescopeIncl _ 0).continuous.comp
          (f.continuous.comp (f.continuous.comp continuous_snd))))
      map_zero_left := fun x ↦ stagePushHomotopy_zero _ (N + 1) _
      map_one_left := fun x ↦ by
        rw [stagePushHomotopy_one_incl (fun _ : ℤ ↦ f) (N + 1) 0 (by omega) (f (f x))]
        have hiter : ∀ (m : ℕ) (i j : ℤ) (h : i + m = j) (y : K),
            iterSeq (fun _ : ℤ ↦ f) m i j h y = f^[m] y := by
          intro m; induction m with
          | zero => intro i j h y; obtain rfl : i = j := (by omega); exact iterSeq_zero _ _ _ _
          | succ m ih =>
            intro i j h y
            rw [iterSeq_succ]
            exact (ih (i + 1) j (by omega) (f y)).trans (Function.iterate_succ_apply f m y).symm
        simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hiter]
        have hnat : (N + 1 - 0).toNat = (N + 1).toNat := by omega
        rw [hnat, ← Function.iterate_succ_apply f, ← Function.iterate_succ_apply f] }
  obtain ⟨K₃rel⟩ := iterate_homotopicRel_of_pointed hx₀ H (n := (N + 1).toNat + 2) (by omega)
  let K₃ : ((doubleTelescopeIncl (fun _ : ℤ ↦ f) (N + 1)).comp
        ⟨f^[((N + 1).toNat + 2)], f.continuous.iterate _⟩).Homotopy
      ((doubleTelescopeIncl (fun _ : ℤ ↦ f) (N + 1)).comp f) :=
    { toFun := fun p ↦ doubleTelescopeIncl (fun _ : ℤ ↦ f) (N + 1) (K₃rel p)
      continuous_toFun := (doubleTelescopeIncl _ (N + 1)).continuous.comp K₃rel.continuous
      map_zero_left := fun x ↦ congrArg (doubleTelescopeIncl _ (N + 1)) (K₃rel.apply_zero x)
      map_one_left := fun x ↦ congrArg (doubleTelescopeIncl _ (N + 1)) (K₃rel.apply_one x) }
  let K₄ : ((doubleTelescopeIncl (fun _ : ℤ ↦ f) (N + 1)).comp f).Homotopy
      (doubleTelescopeIncl (fun _ : ℤ ↦ f) N) :=
    { toFun := fun p ↦ DoubleMappingTelescope.mk (fun _ : ℤ ↦ f) ⟨N, (p.2, σ p.1)⟩
      continuous_toFun := (DoubleMappingTelescope.mk _).continuous.comp
        (continuous_sigmaMk.comp (continuous_snd.prodMk
          (unitInterval.continuous_symm.comp continuous_fst)))
      map_zero_left := fun x ↦ by
        simp only [unitInterval.symm_zero, DoubleMappingTelescope.mk_glue, ContinuousMap.comp_apply,
          doubleTelescopeIncl_apply]
      map_one_left := fun x ↦ by simp [doubleTelescopeIncl_apply] }
  let Ktot := (K₂.trans K₃).trans K₄
  have hKtot_ray : ∀ t : I, Ktot (t, x₀) ∈ range (doubleTelescopeRay (fun _ : ℤ ↦ f)
      (fun _ ↦ x₀) (fun _ ↦ hx₀)) := fun t ↦ by
    change ((K₂.trans K₃).trans K₄) (t, x₀) ∈ _
    rw [ContinuousMap.Homotopy.trans_apply]; split_ifs
    · rw [ContinuousMap.Homotopy.trans_apply]; split_ifs
      · change stagePushHomotopy (fun _ : ℤ ↦ f) (N + 1)
          (_, doubleTelescopeIncl (fun _ : ℤ ↦ f) 0 (f (f x₀))) ∈ _
        rw [hx₀, hx₀]
        exact stagePushHomotopy_ray (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) (N + 1) _
      · refine ⟨((N + 1 : ℤ) : ℝ), ?_⟩
        rw [doubleTelescopeRay_intCast]
        change doubleTelescopeIncl (fun _ : ℤ ↦ f) (N + 1) x₀ =
          doubleTelescopeIncl (fun _ : ℤ ↦ f) (N + 1) (K₃rel (_, x₀))
        rw [K₃rel.eq_fst _ rfl]
        exact congrArg (doubleTelescopeIncl (fun _ : ℤ ↦ f) (N + 1))
          (Function.IsFixedPt.iterate hx₀ _).symm
    · exact mk_mem_ray_of_coherent (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) N _
  have hKtot0 : ((doubleTelescopeIncl (fun _ : ℤ ↦ f) 0).comp (f.comp f)) x₀ = z₀ := by
    simp [z₀, hx₀]
  let δ : Path z₀ (doubleTelescopeIncl (fun _ : ℤ ↦ f) N x₀) :=
    (Ktot.evalAt x₀).cast hKtot0.symm rfl
  have hδ_hom : δ.Homotopic γN :=
    path_homotopic_of_mem_ray (fun _ : ℤ ↦ f) (fun _ ↦ x₀) (fun _ ↦ hx₀) δ γN hKtot_ray
      (fun t ↦ by rw [stagePushRayPath_apply]; exact stagePushHomotopy_ray _ _ _ N t)
  have htr_K : homotopyGroupTransport δ
      (HomotopyGroup.map ((doubleTelescopeIncl (fun _ : ℤ ↦ f) 0).comp (f.comp f)) hKtot0 qC) =
      HomotopyGroup.map (doubleTelescopeIncl (fun _ : ℤ ↦ f) N) rfl qC :=
    TauCeti.homotopyGroupTransport_map Ktot (x := x₀) (y₀ := z₀) hKtot0 rfl qC
  rw [TauCeti.homotopyGroupTransport_congr hδ_hom] at htr_K
  have hinv_K := congrArg (homotopyGroupTransport γN.symm) htr_K
  rw [transport_symm_cancel] at hinv_K
  rw [hg_p, HomotopyGroup.map_congr hgι _ hKtot0, hinv_K, ← hp_eq]

/-- In the pointed case on a connected Hausdorff CW complex, `telescopeIdempotent f H.toHomotopy`
is a weak homotopy equivalence. -/
theorem telescopeIdempotent_isWeakHomotopyEquivalence
    [T2Space K] [CWComplex (univ : Set K)] [ConnectedSpace K]
    (f : C(K, K)) {x₀ : K} (hx₀ : f x₀ = x₀) (H : f.HomotopyRel (f.comp f) {x₀}) :
    (telescopeIdempotent f H.toHomotopy).IsWeakHomotopyEquivalence := by
  have : PathConnectedSpace K := pathConnectedSpace_of_connectedSpace_cwComplex
  let g := telescopeIdempotent f H.toHomotopy
  let z₀ := telescopeIncl f 0 x₀
  have hg₀ : g z₀ = z₀ := by simp [g, z₀, telescopeIdempotent_apply, telescopeUp_mk, hx₀]
  rw [ContinuousMap.isWeakHomotopyEquivalence_iff_forall_bijective z₀]
  intro k
  match k with
  | 0 =>
    have hsub1 : Subsingleton (π_ 0 (Telescope f) z₀) :=
      (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero z₀).mp inferInstance
    have hsub2 : Subsingleton (π_ 0 (Telescope f) (g z₀)) :=
      (TauCeti.pathConnectedSpace_iff_subsingleton_homotopyGroup_zero (g z₀)).mp inferInstance
    exact ⟨fun _ _ _ ↦ hsub1.elim _ _, fun y ↦ ⟨⟦GenLoop.const⟧, hsub2.elim _ _⟩⟩
  | m + 1 =>
    have hbij : Function.Bijective (HomotopyGroup.map (N := Fin (m + 1)) g hg₀) := by
      have hid : HomotopyGroup.map (N := Fin (m + 1)) g hg₀ = id := by
        ext a; exact telescopeIdempotent_map_homotopyGroup_eq_id f hx₀ H m a
      rw [hid]; exact Function.bijective_id
    have hcast : HomotopyGroup.map (N := Fin (m + 1)) g (rfl : g z₀ = g z₀) =
        fun a ↦ Equiv.cast (congrArg (HomotopyGroup (Fin (m + 1)) (Telescope f)) hg₀.symm)
          (HomotopyGroup.map (N := Fin (m + 1)) g hg₀ a) := by
      ext a
      have : ∀ (y : Telescope f) (hy : g z₀ = y),
          HomotopyGroup.map (N := Fin (m + 1)) g (rfl : g z₀ = g z₀) a =
            Equiv.cast (congrArg (HomotopyGroup (Fin (m + 1)) (Telescope f)) hy.symm)
              (HomotopyGroup.map (N := Fin (m + 1)) g hy a) := by rintro _ rfl; rfl
      exact this z₀ hg₀
    rw [hcast]
    exact (Equiv.cast _).bijective.comp hbij

/-- In the pointed case on a connected Hausdorff CW complex (without requiring `f` cellular),
`telescopeIdempotent f H.toHomotopy` is homotopic to `id` via a homotopy whose basepoint trace at
`z₀ = telescopeIncl f 0 x₀` is null-homotopic relative to its endpoints. -/
theorem exists_homotopy_telescopeIdempotent_id_nullhomotopic_evalAt
    [T2Space K] [CWComplex (univ : Set K)] [ConnectedSpace K]
    (f : C(K, K)) {x₀ : K} (hx₀ : f x₀ = x₀) (H : f.HomotopyRel (f.comp f) {x₀}) :
    let g := telescopeIdempotent f H.toHomotopy
    let z₀ := telescopeIncl f 0 x₀
    ∃ G : g.Homotopy (.id (Telescope f)),
      ((G.evalAt z₀).cast
        (by simp [g, z₀, telescopeIdempotent_apply, telescopeUp_mk, hx₀]) rfl).Homotopic
          (Path.refl z₀) := by
  let g := telescopeIdempotent f H.toHomotopy
  let z₀ := telescopeIncl f 0 x₀
  have hg₀ : g z₀ = z₀ := by simp [g, z₀, telescopeIdempotent_apply, telescopeUp_mk, hx₀]
  have hu₀ : telescopeUp f H.toHomotopy z₀ = x₀ := by simp [z₀, telescopeUp_mk, hx₀]
  have : CWType (Telescope f) := cwType_telescope_of_cwComplex f
  have hw := telescopeIdempotent_isWeakHomotopyEquivalence f hx₀ H
  let e : Telescope f ≃ₕ Telescope f := hw.homotopyEquiv
  let M : C(Telescope f, Telescope f) := e.invFun
  obtain ⟨L⟩ := e.left_inv
  rw [hw.homotopyEquiv_toFun] at L
  let Kpt₁ : (g.comp g).HomotopyRel ((telescopeDown f).comp (f.comp (telescopeUp f H.toHomotopy)))
      {z₀} :=
    { toFun := fun p ↦ telescopeDown f (H.symm (p.1, telescopeUp f H.toHomotopy p.2))
      continuous_toFun := (telescopeDown f).continuous.comp
        (H.symm.continuous.comp
          (continuous_fst.prodMk ((telescopeUp f H.toHomotopy).continuous.comp continuous_snd)))
      map_zero_left := fun z ↦ by simp [g, telescopeIdempotent_apply]
      map_one_left := fun z ↦ by simp
      prop' := fun t z hz ↦ by
        obtain rfl : z = z₀ := hz
        change telescopeDown f (H.symm (t, telescopeUp f H.toHomotopy z₀)) = (g.comp g) z₀
        rw [hu₀, H.symm.eq_fst t rfl]
        simp [g, z₀, telescopeIdempotent_apply, hx₀] }
  let Kpt₂ : ((telescopeDown f).comp (f.comp (telescopeUp f H.toHomotopy))).HomotopyRel g {z₀} :=
    { toFun := fun p ↦ telescopeIncl f 0 (H.symm (p.1, telescopeUp f H.toHomotopy p.2))
      continuous_toFun := (telescopeIncl f 0).continuous.comp
        (H.symm.continuous.comp
          (continuous_fst.prodMk ((telescopeUp f H.toHomotopy).continuous.comp continuous_snd)))
      map_zero_left := fun z ↦ by simp [telescopeDown_apply]
      map_one_left := fun z ↦ by simp [g, telescopeIdempotent_apply, telescopeDown_apply]
      prop' := fun t z hz ↦ by
        obtain rfl : z = z₀ := hz
        change telescopeIncl f 0 (H.symm (t, telescopeUp f H.toHomotopy z₀)) = _
        rw [hu₀, H.symm.eq_fst t rfl]
        simp [telescopeDown_apply, hu₀, hx₀] }
  let Kpt : (g.comp g).HomotopyRel g {z₀} := Kpt₁.trans Kpt₂
  let H₁ : ((M.comp g).comp g).Homotopy g :=
    { toFun := fun p ↦ L (p.1, g p.2)
      continuous_toFun :=
        L.continuous.comp (continuous_fst.prodMk (g.continuous.comp continuous_snd))
      map_zero_left := fun z ↦ L.apply_zero (g z)
      map_one_left := fun z ↦ L.apply_one (g z) }
  let H₂a : ((M.comp g).comp g).Homotopy (M.comp g) :=
    { toFun := fun p ↦ M (Kpt p)
      continuous_toFun := M.continuous.comp Kpt.continuous
      map_zero_left := fun z ↦ congrArg M (Kpt.apply_zero z)
      map_one_left := fun z ↦ congrArg M (Kpt.apply_one z) }
  let G : g.Homotopy (.id (Telescope f)) := H₁.symm.trans (H₂a.trans L)
  refine ⟨G, ?_⟩
  let μ : Path (M z₀) z₀ := (L.evalAt z₀).cast (show M z₀ = (M.comp g) z₀ by simp [hg₀]) rfl
  have hG_eq : (G.evalAt z₀).cast hg₀.symm rfl = μ.symm.trans ((Path.refl (M z₀)).trans μ) := by
    ext t
    change (H₁.symm.trans (H₂a.trans L)) (t, z₀) = (μ.symm.trans ((Path.refl (M z₀)).trans μ)) t
    rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
    split_ifs
    · change L (σ _, g z₀) = L (σ _, z₀); rw [hg₀]
    · rw [ContinuousMap.Homotopy.trans_apply, Path.trans_apply]
      split_ifs
      · change M (Kpt (_, z₀)) = M z₀; rw [Kpt.eq_fst _ rfl]; simp [hg₀]
      · rfl
  rw [hG_eq]
  exact ((Path.Homotopic.refl μ.symm).hcomp (Path.Homotopic.refl_trans μ)).trans
    (Path.Homotopic.symm_trans μ)

/-- For a pointed cellular homotopy idempotent `f` on a connected Hausdorff CW complex `K`,
`telescopeIdempotent f H.toHomotopy` is homotopic to `id` relative to `{telescopeIncl f 0 x₀}`. -/
theorem telescopeIdempotent_homotopicRel_id_cellular
    [T2Space K] [CWComplex (univ : Set K)] [ConnectedSpace K]
    (f : C(K, K)) {x₀ : K} (hx₀ : f x₀ = x₀)
    (hf : IsCellular (univ : Set K) (univ : Set K) (TopCat.ofHom (f.restrictPreimage univ)))
    (H : f.HomotopyRel (f.comp f) {x₀}) :
    (telescopeIdempotent f H.toHomotopy).HomotopicRel
      (.id (Telescope f)) {telescopeIncl f 0 x₀} := by
  let _ : CWComplex (univ : Set (Telescope f)) := cwComplexTelescope f hf
  have hHEP := hasHomotopyExtensionProperty_singleton_of_cwComplex_univ (telescopeIncl f 0 x₀)
  obtain ⟨G, hloop⟩ := exists_homotopy_telescopeIdempotent_id_nullhomotopic_evalAt f hx₀ H
  exact homotopicRel_singleton_of_evalAt_homotopic_refl hHEP
    (by simp [telescopeIdempotent_apply, telescopeUp_mk, hx₀]) rfl G hloop

/-- Given a cellular map `f : K → K` on a connected Hausdorff CW complex `K` fixing `x₀` and a
pointed homotopy `H : f.HomotopyRel (f.comp f) {x₀}`, `d ∘ u : Tel(f) → Tel(f)` is homotopic
rel `{z₀}` to `id`, and `f` splits in the pointed CW category as `f ~_{rel x₀} u ∘ d = f²`. -/
theorem pointedIdempotents_cellular
    [T2Space K] [CWComplex (univ : Set K)] [ConnectedSpace K]
    (f : C(K, K)) {x₀ : K} (hx₀ : f x₀ = x₀)
    (hf : IsCellular (univ : Set K) (univ : Set K) (TopCat.ofHom (f.restrictPreimage univ)))
    (H : f.HomotopyRel (f.comp f) {x₀}) :
    (telescopeIdempotent f H.toHomotopy).HomotopicRel
      (.id (Telescope f)) {telescopeIncl f 0 x₀} ∧
    SplitsPointedHomotopyIdempotent f x₀ := by
  have hrel := telescopeIdempotent_homotopicRel_id_cellular f hx₀ hf H
  refine ⟨hrel, ?_⟩
  rw [splitsPointedHomotopyIdempotent_def]
  let _ : CWComplex (univ : Set (Telescope f)) := cwComplexTelescope f hf
  refine ⟨Telescope f, inferInstance, telescopeIncl f 0 x₀, inferInstance, inferInstance,
    telescopeDown f, telescopeUp f H.toHomotopy, by simp [hx₀],
    by simp [telescopeUp_mk, hx₀], ?_, ?_⟩
  · rwa [← telescopeIdempotent_def]
  · rw [telescopeUp_comp_telescopeDown]; exact ⟨H⟩

/-- Every pointed homotopy idempotent `f : C(K, K)` on a connected Hausdorff CW complex `K`
(not assumed cellular) splits in the unpointed CW homotopy category. -/
theorem splitsHomotopyIdempotent_of_isPointedHomotopyIdempotent
    [T2Space K] [CWComplex (univ : Set K)] [ConnectedSpace K]
    {f : C(K, K)} {x₀ : K} (hf : IsPointedHomotopyIdempotent f x₀) :
    SplitsHomotopyIdempotent f := by
  rw [isPointedHomotopyIdempotent_def] at hf
  obtain ⟨hx₀, ⟨H⟩⟩ := hf
  obtain ⟨G, _⟩ := exists_homotopy_telescopeIdempotent_id_nullhomotopic_evalAt f hx₀ H.symm
  refine SplitsHomotopyIdempotent.of_cwTypeTarget (cwType_telescope_of_cwComplex f)
    (telescopeDown f) (telescopeUp f H.symm.toHomotopy) ?_ ?_
  · rw [← telescopeIdempotent_def]; exact ⟨G⟩
  · rw [telescopeUp_comp_telescopeDown]; exact ⟨H.symm.toHomotopy⟩

end PointedIdempotents

end Papers.arxiv_2408_02785
