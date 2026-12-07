module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shripad Garge, Uday Bhaskar Sharma, "A
   Frobenius-Type Formula for Compact Lie Groups", arXiv:2410.12282,
   https://arxiv.org/abs/2410.12282. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Geometric.WreathProduct.ICC
public import Papers.arxiv_2410_12282.CompactVanishing
public import Papers.arxiv_2410_12282.FCCompactGroups
public import Papers.arxiv_2410_12282.IrrepWeights

import PaperLib.Topology.LocallyCompactGroupLie.GleasonYamabe.LieQuotient
import PaperLib.Topology.Metrizable.HilbertCube
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.Geometry.Lie.Subgroup.LieAlgebra
import TauCeti.RepresentationTheory.CharacterTable.ClassFunction
import TauCeti.RepresentationTheory.CharacterTable.Dixon.ClassData.Quaternion
import TauCeti.RepresentationTheory.Compact.Character.Basis
import TauCeti.RepresentationTheory.Compact.Finite
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv

/-!
# Theorem 1.1, Open FC-Centre Reduction, and Commutator Probability

Completes the formalization of Garge and Sharma (`arXiv:2410.12282v1`):
1. **Theorem 1.1** (`frobenius_formula_connected_compact_lie`,
   `frobenius_formula_connected_compact_lie_l1`, `exists_frobenius_formula_connected_compact_lie`,
   `exists_frobenius_formula_connected_compact_lie_l1`): for any connected compact
   finite-dimensional real Lie group `G` of dimension `d` and rank `r`, the normalized Frobenius
   character sum over `irrepTorusBall hT e n` (`ℓ^∞`) and `irrepTorusL1Ball hT e n` (`ℓ¹`)
   converges to `commutatorProb G g`, verified in both abelian (`Circle`) and nonabelian (`SU(2)`)
   concrete witnesses (`exists_frobenius_formula_connected_compact_lie_circle`,
   `exists_frobenius_formula_connected_compact_lie_l1_circle`, `frobenius_formula_su2`).
2. **Section 5 off-FC vanishing and open subgroups** (`commutatorProb_eq_zero_of_not_mem_fcCenter`,
   `finiteIndex_of_isOpen`, `haarProb_subgroup_eq_inv_index_of_isOpen`).
3. **Section 5 Lemma 5.1 repaired + counterexamples** (`commutatorSlice_eq_smul_centralizer`,
   `haarProb_commutatorSlice_eq_of_nonempty`, `haarProb_commutatorSlice_le`,
   `exists_mem_fcCenter_commutatorSlice_measure_lt_centralizer_perm_three`,
   `exists_mem_fcCenter_commutatorSlice_measure_lt_centralizer_circle_prod_perm_three`).
4. **Section 5 Theorem 5.2 and Hofmann–Russo criterion** (`commutatorProb_eq_inter_fcCenter`,
   `commutatorProb_eq_commutatorProb_fcCenter_div_index_sq`,
   `isOpen_fcCenter_of_pos_commutingProb`, `pos_commutingProb_of_isOpen_fcCenter`,
   `pos_commutingProb_iff_isOpen_fcCenter`, `exists_open_fcCenter_frobenius_formula`).
5. **Section 6 Theorem 6.1** (`commutatorProb_connected_compact_lie_eq`,
   `commutingProb_connected_compact_lie_eq`, `commutatorProb_connected_compact_lie_eq_l1`,
   `commutingProb_connected_compact_lie_eq_l1`).
6. **Section 4 proof counterexample** (`exists_fc_structure_irrepBall_card_ne_mul`): explicit
   non-split central extension `(CompactTorus 1 × QuaternionGroup 2) ⧸ N₀` showing
   `|Irr(H)_0| ≠ |N| * |Irr(G)_0|`.

## Main declarations

* `Papers.arxiv_2410_12282.frobenius_formula_connected_compact_lie`,
  `Papers.arxiv_2410_12282.frobenius_formula_connected_compact_lie_l1`,
  `Papers.arxiv_2410_12282.exists_frobenius_formula_connected_compact_lie`,
  `Papers.arxiv_2410_12282.exists_frobenius_formula_connected_compact_lie_l1`,
  `Papers.arxiv_2410_12282.frobenius_formula_su2`.
* `Papers.arxiv_2410_12282.commutatorProb_eq_zero_of_not_mem_fcCenter`.
* `Papers.arxiv_2410_12282.commutatorSlice_eq_smul_centralizer`,
  `Papers.arxiv_2410_12282.haarProb_commutatorSlice_eq_of_nonempty`,
  `Papers.arxiv_2410_12282.haarProb_commutatorSlice_le`.
* `Papers.arxiv_2410_12282.commutatorProb_eq_inter_fcCenter`,
  `Papers.arxiv_2410_12282.commutatorProb_eq_commutatorProb_fcCenter_div_index_sq`,
  `Papers.arxiv_2410_12282.pos_commutingProb_iff_isOpen_fcCenter`.
* `Papers.arxiv_2410_12282.commutatorProb_connected_compact_lie_eq`,
  `Papers.arxiv_2410_12282.commutatorProb_connected_compact_lie_eq_l1`.
* `Papers.arxiv_2410_12282.exists_fc_structure_irrepBall_card_ne_mul`.

## Source correspondence

* `main.tex` (`arXiv:2410.12282v1`):
  * Section 1, Theorem 1.1 (`lines 108–114`) and Section 3 (`lines 339–361`):
    `frobenius_formula_connected_compact_lie`, `frobenius_formula_connected_compact_lie_l1`,
    `exists_frobenius_formula_connected_compact_lie`,
    `exists_frobenius_formula_connected_compact_lie_l1`, `frobenius_formula_su2`.
  * Section 4, Theorem 1.2 proof (`lines 463–464`): `exists_fc_structure_irrepBall_card_ne_mul`.
  * Section 5 (`lines 473–478`): `finiteIndex_of_isOpen`, `pos_commutingProb_iff_isOpen_fcCenter`,
    `pos_commutingProb_iff_isOpen_fcCenter_lie`, `commutatorProb_eq_zero_of_not_mem_fcCenter`.
  * Section 5, Lemma 5.1 (`lines 484–500`): `commutatorSlice_eq_smul_centralizer`,
    `haarProb_commutatorSlice_eq_of_nonempty`, `haarProb_commutatorSlice_le`.
  * Section 5, Theorem 5.2 (`lines 507–527`): `commutatorProb_eq_inter_fcCenter`,
    `commutatorProb_eq_commutatorProb_fcCenter_div_index_sq`,
    `exists_open_fcCenter_frobenius_formula`.
  * Section 6, Theorem 6.1 (`lines 568–574`): `commutatorProb_connected_compact_lie_eq`,
    `commutingProb_connected_compact_lie_eq`, `commutatorProb_connected_compact_lie_eq_l1`,
    `commutingProb_connected_compact_lie_eq_l1`.

-/

public section

namespace Papers.arxiv_2410_12282

open Filter Function MeasureTheory Set TauCeti TopologicalGroup Topology
open scoped ContDiff ENNReal Manifold Pointwise commutatorElement

section Theorem11

/-- **Theorem 1.1 (`arXiv:2410.12282`, Sections 1 and 3):** for a connected compact
finite-dimensional smooth real Lie group `G` of dimension `d`, maximal torus `T ≤ G`, and torus
coordinates `e : T ≃ₜ* CompactTorus r`, the normalized Frobenius character sum over
`irrepTorusBall hT e n` converges to `commutatorProb G g` for every `g : G`. -/
theorem frobenius_formula_connected_compact_lie {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G]
    [ConnectedSpace G] [LieGroup (𝓡 d) ∞ G] [MeasurableSpace G] [BorelSpace G]
    {T : Subgroup G} {r : ℕ} (hT : TauCeti.Lie.IsMaximalTorus T)
    (e : T ≃ₜ* CompactTorus r) (g : G) :
    Tendsto (fun n ↦
      (1 / ((irrepTorusBall (d := d) hT e n).card : ℂ) ^ (d - r + 1)) *
        frobeniusCharSum (irrepTorusBall (d := d) hT e n) g)
      atTop (𝓝 (commutatorProb G g : ℂ)) := by
  by_cases hnonab : Subgroup.center G ≠ ⊤
  · have hlie : IsFiniteDimRealLieGroup G :=
      ⟨(𝓡 d).t2Space_of_lieGroup ∞, d, ‹_›, show HasSmoothRealLieStructure d G ‹_› from ‹_›⟩
    rw [commutatorProb_eq_zero_of_nonabelian_lie hlie hnonab g, Complex.ofReal_zero]
    exact tendsto_frobeniusCharSum_connected_nonabelian_lie hnonab hT e g
  · rw [not_ne_iff] at hnonab
    have hcomm : ∀ x y : G, x * y = y * x := fun x y ↦
      Subgroup.mem_center_iff.mp (hnonab ▸ Subgroup.mem_top y) x
    have _ : IsMulCommutative G := ⟨⟨hcomm⟩⟩
    have hT_top : T = ⊤ := hT.eq_of_le TauCeti.Lie.isTorus_top le_top
    let eG : G ≃ₜ* CompactTorus r :=
      { toFun := fun x ↦ e ⟨x, hT_top ▸ Subgroup.mem_top x⟩
        invFun := fun s ↦ (e.symm s : G)
        left_inv := fun x ↦ congrArg Subtype.val (e.left_inv ⟨x, hT_top ▸ Subgroup.mem_top x⟩)
        right_inv := fun s ↦ (congrArg e (Subtype.ext rfl)).trans (e.apply_symm_apply s)
        map_mul' := fun x y ↦ map_mul e ⟨x, hT_top ▸ Subgroup.mem_top x⟩
          ⟨y, hT_top ▸ Subgroup.mem_top y⟩
        continuous_toFun := e.continuous.comp (continuous_id.subtype_mk _)
        continuous_invFun := continuous_subtype_val.comp e.symm.continuous }
    have he : ∀ t : T, e t = eG (t : G) := fun _ ↦ rfl
    have _ : T2Space G := (𝓡 d).t2Space_of_lieGroup ∞
    have hint := ContMDiffMul.isInteriorPoint (I := 𝓡 d) (n := ∞) (by simp) (1 : G)
    let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
      finiteDimensional_leftInvariantDerivation hint
    have hr_eq : r = d := by
      rw [eq_finrank_of_continuousMulEquiv_compactTorus (d := d) hT.isTorus e, hT_top,
        TauCeti.Lie.lieSubalgebraOfSubgroup_top]
      change Module.finrank ℝ (⊤ : Submodule ℝ (LeftInvariantDerivation (𝓡 d) G)) = d
      rw [finrank_top]
      simpa only [finrank_euclideanSpace_fin] using
        finrank_leftInvariantDerivation_eq_modelVectorSpace (I := 𝓡 d) (G := G) hint
    have hrew : (fun n : ℕ ↦
        (1 / ((irrepTorusBall (d := d) hT e n).card : ℂ) ^ (d - r + 1)) *
          frobeniusCharSum (irrepTorusBall (d := d) hT e n) g) =
        fun n ↦ (1 / ((torusIrrepBall r n).card : ℂ)) *
          frobeniusCharSum (torusIrrepBall r n) (eG g) := by
      ext n
      rw [irrepTorusBall_eq_torusIrrepBallOn_of_top (d := d) hT e he n, card_torusIrrepBallOn,
        ← card_torusIrrepBall, frobeniusCharSum_torusIrrepBallOn]
      have h1 : d - r + 1 = 1 := by omega
      rw [h1, pow_one]
    rw [hrew]
    by_cases hg1 : g = 1
    · subst hg1
      have huniv : commutatorFiber G 1 = Set.univ := by
        ext ⟨x, y⟩
        simp only [mem_commutatorFiber_iff, Set.mem_univ, iff_true,
          commutatorElement_eq_one_iff_mul_comm]
        exact hcomm x y
      rw [commutatorProb_def, huniv, probReal_univ, Complex.ofReal_one, map_one]
      exact tendsto_frobeniusCharSum_compactTorus_one r
    · have hempty : commutatorFiber G g = ∅ := by
        ext ⟨x, y⟩
        simp only [mem_commutatorFiber_iff, Set.mem_empty_iff_false, iff_false]
        rw [commutatorElement_eq_one_iff_mul_comm.mpr (hcomm x y)]
        exact Ne.symm hg1
      rw [commutatorProb_def, hempty, measureReal_empty, Complex.ofReal_zero]
      exact tendsto_frobeniusCharSum_compactTorus_ne_one r
        (fun h ↦ hg1 (eG.injective (h.trans (map_one eG).symm)))

/-- Existential formulation of **Theorem 1.1** for an intrinsic connected compact
`IsFiniteDimRealLieGroup`. -/
theorem exists_frobenius_formula_connected_compact_lie {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (hlie : IsFiniteDimRealLieGroup G) :
    ∃ (d : ℕ) (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G)
      (hL : HasSmoothRealLieStructure d G cs)
      (T : Subgroup G) (r : ℕ) (hT : TauCeti.Lie.IsMaximalTorus T)
      (e : T ≃ₜ* CompactTorus r),
      let _ := cs
      let _ : LieGroup (𝓡 d) ∞ G := hL
      ∀ g : G,
        Tendsto (fun n ↦
          (1 / ((irrepTorusBall (d := d) hT e n).card : ℂ) ^ (d - r + 1)) *
            frobeniusCharSum (irrepTorusBall (d := d) hT e n) g)
          atTop (𝓝 (commutatorProb G g : ℂ)) := by
  obtain ⟨ht2, d, cs, hL⟩ := hlie
  let _ := cs
  have _ := ht2
  have _ : LieGroup (𝓡 d) ∞ G := hL
  obtain ⟨T, hT⟩ := TauCeti.Lie.exists_isMaximalTorus (I := 𝓡 d) (G := G)
  obtain ⟨e₀⟩ := hT.isTorus.nonempty_continuousMulEquiv_pi_circle (I := 𝓡 d)
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := 𝓡 d) (n := ∞) (by simp) (1 : G))
  let r := Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T)
  let e : T ≃ₜ* CompactTorus r := e₀.trans (piCircleEquivCompactTorus r)
  exact ⟨d, cs, hL, T, r, hT, e, fun g ↦
    frobenius_formula_connected_compact_lie hT e g⟩

/-- Intended-domain abelian witness: `Circle` satisfies Theorem 1.1 (`1 = 1 - 1 + 1`). -/
theorem exists_frobenius_formula_connected_compact_lie_circle :
    ∃ (d : ℕ) (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) Circle)
      (hL : HasSmoothRealLieStructure d Circle cs)
      (T : Subgroup Circle) (r : ℕ) (hT : TauCeti.Lie.IsMaximalTorus T)
      (e : T ≃ₜ* CompactTorus r),
      let _ := cs
      let _ : LieGroup (𝓡 d) ∞ Circle := hL
      ∀ g : Circle,
        Tendsto (fun n ↦
          (1 / ((irrepTorusBall (d := d) hT e n).card : ℂ) ^ (d - r + 1)) *
            frobeniusCharSum (irrepTorusBall (d := d) hT e n) g)
          atTop (𝓝 (commutatorProb Circle g : ℂ)) :=
  exists_frobenius_formula_connected_compact_lie isFiniteDimRealLieGroup_circle

/-- **Theorem 1.1 (`arXiv:2410.12282`, Sections 1 and 3) for `ℓ¹` weight-sum balls:** for a
connected compact finite-dimensional smooth real Lie group `G` of dimension `d`, maximal torus
`T ≤ G`, and torus coordinates `e : T ≃ₜ* CompactTorus r`, the normalized Frobenius character sum
over `irrepTorusL1Ball hT e n` converges to `commutatorProb G g` for every `g : G`. -/
theorem frobenius_formula_connected_compact_lie_l1 {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [CompactSpace G] [ConnectedSpace G] [LieGroup (𝓡 d) ∞ G] [MeasurableSpace G] [BorelSpace G]
    {T : Subgroup G} {r : ℕ} (hT : TauCeti.Lie.IsMaximalTorus T)
    (e : T ≃ₜ* CompactTorus r) (g : G) :
    Tendsto (fun n ↦
      (1 / ((irrepTorusL1Ball (d := d) hT e n).card : ℂ) ^ (d - r + 1)) *
        frobeniusCharSum (irrepTorusL1Ball (d := d) hT e n) g)
      atTop (𝓝 (commutatorProb G g : ℂ)) := by
  by_cases hnonab : Subgroup.center G ≠ ⊤
  · have hlie : IsFiniteDimRealLieGroup G :=
      ⟨(𝓡 d).t2Space_of_lieGroup ∞, d, ‹_›, show HasSmoothRealLieStructure d G ‹_› from ‹_›⟩
    rw [commutatorProb_eq_zero_of_nonabelian_lie hlie hnonab g, Complex.ofReal_zero]
    exact tendsto_frobeniusCharSum_connected_nonabelian_lie_l1 hnonab hT e g
  · rw [not_ne_iff] at hnonab
    have hcomm : ∀ x y : G, x * y = y * x := fun x y ↦
      Subgroup.mem_center_iff.mp (hnonab ▸ Subgroup.mem_top y) x
    have _ : IsMulCommutative G := ⟨⟨hcomm⟩⟩
    have hT_top : T = ⊤ := hT.eq_of_le TauCeti.Lie.isTorus_top le_top
    let eG : G ≃ₜ* CompactTorus r :=
      { toFun := fun x ↦ e ⟨x, hT_top ▸ Subgroup.mem_top x⟩
        invFun := fun s ↦ (e.symm s : G)
        left_inv := fun x ↦ congrArg Subtype.val (e.left_inv ⟨x, hT_top ▸ Subgroup.mem_top x⟩)
        right_inv := fun s ↦ (congrArg e (Subtype.ext rfl)).trans (e.apply_symm_apply s)
        map_mul' := fun x y ↦ map_mul e ⟨x, hT_top ▸ Subgroup.mem_top x⟩
          ⟨y, hT_top ▸ Subgroup.mem_top y⟩
        continuous_toFun := e.continuous.comp (continuous_id.subtype_mk _)
        continuous_invFun := continuous_subtype_val.comp e.symm.continuous }
    have he : ∀ t : T, e t = eG (t : G) := fun _ ↦ rfl
    have _ : T2Space G := (𝓡 d).t2Space_of_lieGroup ∞
    have hint := ContMDiffMul.isInteriorPoint (I := 𝓡 d) (n := ∞) (by simp) (1 : G)
    let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
      finiteDimensional_leftInvariantDerivation hint
    have hr_eq : r = d := by
      rw [eq_finrank_of_continuousMulEquiv_compactTorus (d := d) hT.isTorus e, hT_top,
        TauCeti.Lie.lieSubalgebraOfSubgroup_top]
      change Module.finrank ℝ (⊤ : Submodule ℝ (LeftInvariantDerivation (𝓡 d) G)) = d
      rw [finrank_top]
      simpa only [finrank_euclideanSpace_fin] using
        finrank_leftInvariantDerivation_eq_modelVectorSpace (I := 𝓡 d) (G := G) hint
    have hrew : (fun n : ℕ ↦
        (1 / ((irrepTorusL1Ball (d := d) hT e n).card : ℂ) ^ (d - r + 1)) *
          frobeniusCharSum (irrepTorusL1Ball (d := d) hT e n) g) =
        fun n ↦ (1 / ((torusIrrepL1Ball r n).card : ℂ)) *
          frobeniusCharSum (torusIrrepL1Ball r n) (eG g) := by
      ext n
      rw [irrepTorusL1Ball_eq_torusIrrepL1BallOn_of_top (d := d) hT e he n,
        card_torusIrrepL1BallOn, frobeniusCharSum_torusIrrepL1BallOn]
      have h1 : d - r + 1 = 1 := by omega
      rw [h1, pow_one]
    rw [hrew]
    by_cases hg1 : g = 1
    · subst hg1
      have huniv : commutatorFiber G 1 = Set.univ := by
        ext ⟨x, y⟩
        simp only [mem_commutatorFiber_iff, Set.mem_univ, iff_true,
          commutatorElement_eq_one_iff_mul_comm]
        exact hcomm x y
      rw [commutatorProb_def, huniv, probReal_univ, Complex.ofReal_one, map_one]
      exact tendsto_frobeniusCharSum_compactTorus_one_l1 r
    · have hempty : commutatorFiber G g = ∅ := by
        ext ⟨x, y⟩
        simp only [mem_commutatorFiber_iff, Set.mem_empty_iff_false, iff_false]
        rw [commutatorElement_eq_one_iff_mul_comm.mpr (hcomm x y)]
        exact Ne.symm hg1
      rw [commutatorProb_def, hempty, measureReal_empty, Complex.ofReal_zero]
      exact tendsto_frobeniusCharSum_compactTorus_ne_one_l1 r
        (fun h ↦ hg1 (eG.injective (h.trans (map_one eG).symm)))

/-- Existential formulation of **Theorem 1.1** for `ℓ¹` weight-sum balls on an intrinsic connected
compact `IsFiniteDimRealLieGroup`. -/
theorem exists_frobenius_formula_connected_compact_lie_l1 {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ConnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (hlie : IsFiniteDimRealLieGroup G) :
    ∃ (d : ℕ) (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) G)
      (hL : HasSmoothRealLieStructure d G cs)
      (T : Subgroup G) (r : ℕ) (hT : TauCeti.Lie.IsMaximalTorus T)
      (e : T ≃ₜ* CompactTorus r),
      let _ := cs
      let _ : LieGroup (𝓡 d) ∞ G := hL
      ∀ g : G,
        Tendsto (fun n ↦
          (1 / ((irrepTorusL1Ball (d := d) hT e n).card : ℂ) ^ (d - r + 1)) *
            frobeniusCharSum (irrepTorusL1Ball (d := d) hT e n) g)
          atTop (𝓝 (commutatorProb G g : ℂ)) := by
  obtain ⟨ht2, d, cs, hL⟩ := hlie
  let _ := cs
  have _ := ht2
  have _ : LieGroup (𝓡 d) ∞ G := hL
  obtain ⟨T, hT⟩ := TauCeti.Lie.exists_isMaximalTorus (I := 𝓡 d) (G := G)
  obtain ⟨e₀⟩ := hT.isTorus.nonempty_continuousMulEquiv_pi_circle (I := 𝓡 d)
  let _ : FiniteDimensional ℝ (LeftInvariantDerivation (𝓡 d) G) :=
    finiteDimensional_leftInvariantDerivation
      (ContMDiffMul.isInteriorPoint (I := 𝓡 d) (n := ∞) (by simp) (1 : G))
  let r := Module.finrank ℝ (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓡 d) T)
  let e : T ≃ₜ* CompactTorus r := e₀.trans (piCircleEquivCompactTorus r)
  exact ⟨d, cs, hL, T, r, hT, e, fun g ↦
    frobenius_formula_connected_compact_lie_l1 hT e g⟩

/-- Intended-domain abelian witness: `Circle` satisfies the `ℓ¹` Theorem 1.1. -/
theorem exists_frobenius_formula_connected_compact_lie_l1_circle :
    ∃ (d : ℕ) (cs : ChartedSpace (EuclideanSpace ℝ (Fin d)) Circle)
      (hL : HasSmoothRealLieStructure d Circle cs)
      (T : Subgroup Circle) (r : ℕ) (hT : TauCeti.Lie.IsMaximalTorus T)
      (e : T ≃ₜ* CompactTorus r),
      let _ := cs
      let _ : LieGroup (𝓡 d) ∞ Circle := hL
      ∀ g : Circle,
        Tendsto (fun n ↦
          (1 / ((irrepTorusL1Ball (d := d) hT e n).card : ℂ) ^ (d - r + 1)) *
            frobeniusCharSum (irrepTorusL1Ball (d := d) hT e n) g)
          atTop (𝓝 (commutatorProb Circle g : ℂ)) :=
  exists_frobenius_formula_connected_compact_lie_l1 isFiniteDimRealLieGroup_circle

/-- Nonabelian concrete specialization of Theorem 1.1 (`arXiv:2410.12282`, Section 3, lines
283–285) on `SU(2)` (`d = 3`, `r = 1`, exponent `3`). -/
theorem frobenius_formula_su2 (g : SU2) :
    Tendsto (fun n ↦ (1 / ((su2IrrepBall n).card : ℂ) ^ 3) *
        frobeniusCharSum (su2IrrepBall n) g)
      atTop (𝓝 (commutatorProb SU2 g : ℂ)) := by
  have _ := connectedSpace_specialUnitaryGroup 2
  have _ : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  have _ : SecondCountableTopology SU2 := Topology.IsInducing.subtypeVal.secondCountableTopology
  have h0 : commutatorProb SU2 g = 0 :=
    commutatorProb_eq_zero_of_connected_nonabelian
      (center_specialUnitaryGroup_ne_top (by decide)) g
  rw [h0, Complex.ofReal_zero]
  exact tendsto_frobeniusCharSum_su2 g

end Theorem11

section OffFCVanishingAndOpenSubgroups

/-- Every open subgroup of a compact topological group has finite index. -/
theorem finiteIndex_of_isOpen {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] {H : Subgroup G} (hH : IsOpen (H : Set G)) : H.FiniteIndex :=
  have _ : Finite (G ⧸ H) := H.quotient_finite_of_isOpen hH
  H.finiteIndex_of_finite_quotient

/-- An open subgroup `H ≤ G` of a compact Borel topological group has normalized Haar measure
`haarProb G H = (H.index : ℝ≥0∞)⁻¹`. -/
theorem haarProb_subgroup_eq_inv_index_of_isOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} (hH : IsOpen (H : Set G)) :
    haarProb G (H : Set G) = (H.index : ℝ≥0∞)⁻¹ := by
  have _ : H.FiniteIndex := finiteIndex_of_isOpen hH
  have _ : Finite (G ⧸ H) := H.quotient_finite_of_isOpen hH
  have _ : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have _ : DiscreteTopology (G ⧸ H) := QuotientGroup.discreteTopology hH
  choose x hx using fun q : G ⧸ H ↦ QuotientGroup.mk_surjective q
  let S : (G ⧸ H) → Set G := fun q ↦ QuotientGroup.mk ⁻¹' {q}
  have hS_meas : ∀ q : G ⧸ H, MeasurableSet (S q) := fun q ↦
    ((isOpen_discrete {q}).preimage QuotientGroup.continuous_mk).measurableSet
  have hS_eq : ∀ q : G ⧸ H, haarProb G (S q) = haarProb G (H : Set G) := fun q ↦ by
    have hpre : (fun y : G ↦ x q * y) ⁻¹' S q = (H : Set G) := by
      ext y
      simp only [S, Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe]
      rw [eq_comm]
      nth_rw 1 [← hx q]
      rw [QuotientGroup.eq, inv_mul_cancel_left]
    rw [← hpre, measure_preimage_mul]
  have hS_disj : Pairwise (Disjoint on S) := fun q₁ q₂ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]
    intro g hg₁ hg₂
    exact hne (hg₁.symm.trans hg₂)
  have hS_univ : (⋃ q : G ⧸ H, S q) = Set.univ := by
    ext g
    simp [S]
  have hmul : (H.index : ℝ≥0∞) * haarProb G (H : Set G) = 1 := by
    calc (H.index : ℝ≥0∞) * haarProb G (H : Set G)
        = (Fintype.card (G ⧸ H) : ℝ≥0∞) * haarProb G (H : Set G) := by
            rw [H.index_eq_card, Nat.card_eq_fintype_card]
      _ = ∑ q : G ⧸ H, haarProb G (S q) := by
            simp_rw [hS_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = haarProb G (⋃ q : G ⧸ H, S q) := by
            rw [measure_iUnion hS_disj hS_meas, tsum_fintype]
      _ = 1 := by rw [hS_univ, measure_univ]
  exact ENNReal.eq_inv_of_mul_eq_one_left ((mul_comm _ _).trans hmul)

/-- **Section 5 (`arXiv:2410.12282`, lines 477–478):** for any element `g ∉ Group.fcCenter G` of
a compact `T1` second-countable topological group `G`, `commutatorProb G g = 0`. -/
theorem commutatorProb_eq_zero_of_not_mem_fcCenter {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T1Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {g : G} (hg : g ∉ Group.fcCenter G) :
    commutatorProb G g = 0 := by
  have hinf : (conjugatesOf g).Infinite := by
    rwa [Group.mem_fcCenter_iff] at hg
  have _ : Infinite ↥(conjugatesOf g) := hinf.to_subtype
  let f : ℕ → G := fun n ↦ (Infinite.natEmbedding (conjugatesOf g) n).1
  have hf_inj : Function.Injective f :=
    Subtype.val_injective.comp (Infinite.natEmbedding (conjugatesOf g)).injective
  have hf_conj : ∀ n : ℕ, IsConj g (f n) := fun n ↦ (Infinite.natEmbedding (conjugatesOf g) n).2
  have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ commutatorFiber G (f n)) := fun m n hmn ↦
    pairwiseDisjoint_commutatorFiber G (hf_inj.ne hmn)
  have hmeas_eq : ∀ n : ℕ,
      ((haarProb G).prod (haarProb G)) (commutatorFiber G (f n)) =
        ((haarProb G).prod (haarProb G)) (commutatorFiber G g) := fun n ↦ by
    have hp := commutatorProb_eq_of_isConj (hf_conj n)
    rw [commutatorProb_def, commutatorProb_def, measureReal_def, measureReal_def] at hp
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hp
  have hsum_le : (∑' _ : ℕ, ((haarProb G).prod (haarProb G)) (commutatorFiber G g)) ≤ 1 := by
    calc (∑' _ : ℕ, ((haarProb G).prod (haarProb G)) (commutatorFiber G g))
        = ∑' n : ℕ, ((haarProb G).prod (haarProb G)) (commutatorFiber G (f n)) :=
            tsum_congr fun n ↦ (hmeas_eq n).symm
      _ = ((haarProb G).prod (haarProb G)) (⋃ n : ℕ, commutatorFiber G (f n)) :=
            (measure_iUnion hdisj fun n ↦ measurableSet_commutatorFiber (f n)).symm
      _ ≤ ((haarProb G).prod (haarProb G)) Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hzero : ((haarProb G).prod (haarProb G)) (commutatorFiber G g) = 0 := by
    by_contra hne
    rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at hsum_le
    exact absurd hsum_le (by simp)
  rw [commutatorProb_def, measureReal_def, hzero, ENNReal.toReal_zero]

/-- Specialization of `commutatorProb_eq_zero_of_not_mem_fcCenter` to a compact
`IsFiniteDimRealLieGroup`. -/
theorem commutatorProb_eq_zero_of_not_mem_fcCenter_lie {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hlie : IsFiniteDimRealLieGroup G) {g : G} (hg : g ∉ Group.fcCenter G) :
    commutatorProb G g = 0 := by
  obtain ⟨ht2, d, cs, _⟩ := hlie
  have _ := ht2
  let _ := cs
  have _ : SecondCountableTopology G :=
    secondCountableTopology_of_compact_chartedSpace (E := EuclideanSpace ℝ (Fin d)) G
  exact commutatorProb_eq_zero_of_not_mem_fcCenter hg

end OffFCVanishingAndOpenSubgroups

section Lemma51Repaired

/-- **Section 5, Lemma 5.1 repaired (`arXiv:2410.12282`, lines 484–500):**
whenever the commutator slice `commutatorSlice G g x = {y | ⁅x, y⁆ = g}` is inhabited by `y₀`, it
equals the left coset `y₀ • Z_G(x)`. -/
theorem commutatorSlice_eq_smul_centralizer {G : Type*} [Group G] {g x y₀ : G}
    (hy₀ : y₀ ∈ commutatorSlice G g x) :
    commutatorSlice G g x = y₀ • (Subgroup.centralizer ({x} : Set G) : Set G) := by
  rw [mem_commutatorSlice_iff] at hy₀
  ext y
  simp only [mem_commutatorSlice_iff, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul,
    SetLike.mem_coe, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff]
  constructor
  · intro hy b hb
    rw [hb]
    have h1 : ⁅x, y⁆ = ⁅x, y₀⁆ := hy.trans hy₀.symm
    simp only [commutatorElement_def] at h1
    have h3 : (y₀⁻¹ * y) * x⁻¹ * (y⁻¹ * y₀) = x⁻¹ := by
      simpa [mul_assoc] using congrArg (fun z ↦ (x * y₀)⁻¹ * z * y₀) h1
    simpa [mul_assoc] using congrArg (fun z ↦ x * z * (y₀⁻¹ * y) * x) h3
  · intro h
    have hx' : x * (y₀⁻¹ * y) = (y₀⁻¹ * y) * x := h x rfl
    have hx'' : (y₀⁻¹ * y) * x⁻¹ = x⁻¹ * (y₀⁻¹ * y) := by
      simpa [mul_assoc] using congrArg (fun z ↦ x⁻¹ * z * x⁻¹) hx'
    calc ⁅x, y⁆ = x * y₀ * (y₀⁻¹ * y) * x⁻¹ * (y₀⁻¹ * y)⁻¹ * y₀⁻¹ := by group
      _ = x * y₀ * (x⁻¹ * (y₀⁻¹ * y)) * (y₀⁻¹ * y)⁻¹ * y₀⁻¹ := by
          rw [mul_assoc (x * y₀), hx'']
      _ = ⁅x, y₀⁆ := by simp only [commutatorElement_def]; group
      _ = g := hy₀

/-- Repaired **Lemma 5.1 (`arXiv:2410.12282`, Section 5)**: whenever `commutatorSlice G g x` is
nonempty, its normalized Haar measure equals that of the centralizer `Z_G(x)`. -/
theorem haarProb_commutatorSlice_eq_of_nonempty {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {g x : G}
    (hne : (commutatorSlice G g x).Nonempty) :
    haarProb G (commutatorSlice G g x) =
      haarProb G (Subgroup.centralizer ({x} : Set G) : Set G) := by
  obtain ⟨y₀, hy₀⟩ := hne
  have hcoset : y₀ • (Subgroup.centralizer ({x} : Set G) : Set G) =
      (fun y : G ↦ y₀⁻¹ * y) ⁻¹' (Subgroup.centralizer ({x} : Set G) : Set G) := by
    ext y
    simp [Set.mem_smul_set_iff_inv_smul_mem]
  rw [commutatorSlice_eq_smul_centralizer hy₀, hcoset, measure_preimage_mul]

/-- Unconditional upper bound from **Lemma 5.1**: for all `g, x : G`,
`haarProb G (commutatorSlice G g x) ≤ haarProb G (Subgroup.centralizer ({x} : Set G) : Set G)`. -/
theorem haarProb_commutatorSlice_le {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (g x : G) :
    haarProb G (commutatorSlice G g x) ≤
      haarProb G (Subgroup.centralizer ({x} : Set G) : Set G) := by
  by_cases hne : (commutatorSlice G g x).Nonempty
  · exact (haarProb_commutatorSlice_eq_of_nonempty hne).le
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty]
    exact bot_le

/-- Counterexample on `Equiv.Perm (Fin 3)` showing that the nonemptiness hypothesis in
`haarProb_commutatorSlice_eq_of_nonempty` cannot be omitted even for `g ∈ fcCenter G ∩ G'`. -/
theorem exists_mem_fcCenter_commutatorSlice_measure_lt_centralizer_perm_three :
    let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    let _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
    let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := borel (Equiv.Perm (Fin 3))
    let _ : BorelSpace (Equiv.Perm (Fin 3)) := ⟨rfl⟩
    ∃ g ∈ Group.fcCenter (Equiv.Perm (Fin 3)), ∃ x : Equiv.Perm (Fin 3),
      haarProb (Equiv.Perm (Fin 3)) (commutatorSlice (Equiv.Perm (Fin 3)) g x) <
        haarProb (Equiv.Perm (Fin 3))
          (Subgroup.centralizer ({x} : Set (Equiv.Perm (Fin 3))) : Set (Equiv.Perm (Fin 3))) := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  let _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  let _ : MeasurableSpace (Equiv.Perm (Fin 3)) := borel (Equiv.Perm (Fin 3))
  let _ : BorelSpace (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  let g : Equiv.Perm (Fin 3) := ⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2⁆
  have hg_ne : g ≠ 1 := by decide
  refine ⟨g, (Group.fcCenter_eq_top_of_finite (H := Equiv.Perm (Fin 3))) ▸ Subgroup.mem_top g, 1,
    ?_⟩
  have hempty : commutatorSlice (Equiv.Perm (Fin 3)) g 1 = ∅ := by
    ext y
    simp only [mem_commutatorSlice_iff, commutatorElement_one_left, Set.mem_empty_iff_false,
      iff_false]
    exact hg_ne.symm
  have hcent : (Subgroup.centralizer ({(1 : Equiv.Perm (Fin 3))} : Set (Equiv.Perm (Fin 3))) :
      Set (Equiv.Perm (Fin 3))) = Set.univ := by
    ext y
    simp [Subgroup.mem_centralizer_iff]
  rw [hempty, measure_empty, hcent, measure_univ]
  exact zero_lt_one

/-- Positive-dimensional compact Lie FC counterexample on `Circle × Equiv.Perm (Fin 3)` showing
that the nonemptiness hypothesis in `haarProb_commutatorSlice_eq_of_nonempty` cannot be omitted. -/
theorem exists_mem_fcCenter_commutatorSlice_measure_lt_centralizer_circle_prod_perm_three :
    let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
    let _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
    let _ : MeasurableSpace (Circle × Equiv.Perm (Fin 3)) :=
      borel (Circle × Equiv.Perm (Fin 3))
    let _ : BorelSpace (Circle × Equiv.Perm (Fin 3)) := ⟨rfl⟩
    ∃ g ∈ Group.fcCenter (Circle × Equiv.Perm (Fin 3)), ∃ x : Circle × Equiv.Perm (Fin 3),
      haarProb (Circle × Equiv.Perm (Fin 3))
          (commutatorSlice (Circle × Equiv.Perm (Fin 3)) g x) <
        haarProb (Circle × Equiv.Perm (Fin 3))
          (Subgroup.centralizer ({x} : Set (Circle × Equiv.Perm (Fin 3))) :
            Set (Circle × Equiv.Perm (Fin 3))) := by
  let _ : TopologicalSpace (Equiv.Perm (Fin 3)) := ⊥
  let _ : DiscreteTopology (Equiv.Perm (Fin 3)) := ⟨rfl⟩
  let _ : MeasurableSpace (Circle × Equiv.Perm (Fin 3)) := borel (Circle × Equiv.Perm (Fin 3))
  let _ : BorelSpace (Circle × Equiv.Perm (Fin 3)) := ⟨rfl⟩
  let g : Circle × Equiv.Perm (Fin 3) :=
    (1, ⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2⁆)
  have hg_fc : g ∈ Group.fcCenter (Circle × Equiv.Perm (Fin 3)) := by
    rw [Group.mem_fcCenter_iff]
    exact finite_conjugatesOf_circle_prod_perm3 g
  have hg_ne : g ≠ 1 := fun h ↦
    absurd (congrArg (fun p : Circle × Equiv.Perm (Fin 3) ↦ p.2 0) h) (by decide)
  refine ⟨g, hg_fc, 1, ?_⟩
  have hempty : commutatorSlice (Circle × Equiv.Perm (Fin 3)) g 1 = ∅ := by
    ext y
    simp only [mem_commutatorSlice_iff, commutatorElement_one_left, Set.mem_empty_iff_false,
      iff_false]
    exact hg_ne.symm
  have hcent : (Subgroup.centralizer ({(1 : Circle × Equiv.Perm (Fin 3))} :
      Set (Circle × Equiv.Perm (Fin 3))) : Set (Circle × Equiv.Perm (Fin 3))) = Set.univ := by
    ext y
    simp [Subgroup.mem_centralizer_iff]
  rw [hempty, measure_empty, hcent, measure_univ]
  exact zero_lt_one

end Lemma51Repaired

section Theorem52AndOpenFC

private lemma measure_commutatorFiber_inter_compl_univ {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T1Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (hopen : IsOpen (Group.fcCenter G : Set G)) (g : G) :
    ((haarProb G).prod (haarProb G))
      (commutatorFiber G g ∩ ((Group.fcCenter G : Set G)ᶜ ×ˢ Set.univ)) = 0 := by
  let F := Group.fcCenter G
  have hF_cl : IsClosed (F : Set G) := F.isClosed_of_isOpen hopen
  let S : Set (G × G) := commutatorFiber G g ∩ ((F : Set G)ᶜ ×ˢ Set.univ)
  have hS_meas : MeasurableSet S :=
    (measurableSet_commutatorFiber g).inter (hF_cl.measurableSet.compl.prod MeasurableSet.univ)
  rw [Measure.prod_apply hS_meas]
  have hslice_zero : ∀ x : G, haarProb G (Prod.mk x ⁻¹' S) = 0 := fun x ↦ by
    by_cases hx : x ∈ F
    · have hempty : Prod.mk x ⁻¹' S = ∅ := by
        ext y
        simp only [S, Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_compl_iff,
          SetLike.mem_coe, Set.mem_univ, and_true, Set.mem_empty_iff_false, iff_false, not_and]
        exact fun _ hnot ↦ hnot hx
      rw [hempty, measure_empty]
    · have hsub : Prod.mk x ⁻¹' S ⊆ commutatorSlice G g x := fun y hy ↦ by
        simpa [S] using hy.1
      have hnotfin : ¬ (Subgroup.centralizer ({x} : Set G)).FiniteIndex := by
        rwa [← Group.mem_fcCenter_iff_centralizer_finiteIndex]
      have hcent0 : haarProb G (Subgroup.centralizer ({x} : Set G) : Set G) = 0 :=
        measure_subgroup_eq_zero_of_not_finiteIndex
          (Set.isClosed_centralizer ({x} : Set G)).measurableSet hnotfin
      exact le_antisymm
        ((measure_mono hsub).trans ((haarProb_commutatorSlice_le g x).trans_eq hcent0))
        bot_le
  simp_rw [hslice_zero]
  simp

/-- **Section 5, Theorem 5.2 (`arXiv:2410.12282`, lines 507–527):** if `F = Group.fcCenter G` is
open in a compact `T1` second-countable group `G`, then for every `g : G`,
`commutatorProb G g = ((haarProb G).prod (haarProb G)).real (commutatorFiber G g ∩ (F ×ˢ F))`. -/
theorem commutatorProb_eq_inter_fcCenter {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T1Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (hopen : IsOpen (Group.fcCenter G : Set G)) (g : G) :
    commutatorProb G g =
      ((haarProb G).prod (haarProb G)).real
        (commutatorFiber G g ∩ ((Group.fcCenter G : Set G) ×ˢ (Group.fcCenter G : Set G))) := by
  let F := Group.fcCenter G
  let μ2 := (haarProb G).prod (haarProb G)
  have h1 : μ2 (commutatorFiber G g ∩ ((F : Set G)ᶜ ×ˢ Set.univ)) = 0 :=
    measure_commutatorFiber_inter_compl_univ hopen g
  have h2 : μ2 (commutatorFiber G g ∩ (Set.univ ×ˢ (F : Set G)ᶜ)) = 0 := by
    have hpre : Prod.swap ⁻¹' (commutatorFiber G g ∩ (Set.univ ×ˢ (F : Set G)ᶜ)) =
        commutatorFiber G g⁻¹ ∩ ((F : Set G)ᶜ ×ˢ Set.univ) := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Prod.swap, Set.mem_inter_iff, mem_commutatorFiber_iff,
        Set.mem_prod, Set.mem_univ, Set.mem_compl_iff, SetLike.mem_coe, true_and, and_true]
      refine and_congr ?_ Iff.rfl
      rw [← inv_inj (a := ⁅y, x⁆) (b := g),
        show ⁅y, x⁆⁻¹ = ⁅x, y⁆ by simp [commutatorElement_def, mul_assoc]]
    have hmp : MeasurePreserving Prod.swap μ2 μ2 := Measure.measurePreserving_swap
    rw [← hmp.measure_preimage
      (((measurableSet_commutatorFiber g).inter
        (MeasurableSet.univ.prod
          (F.isClosed_of_isOpen hopen).measurableSet.compl)).nullMeasurableSet),
      hpre]
    exact measure_commutatorFiber_inter_compl_univ hopen g⁻¹
  have hcov : commutatorFiber G g ⊆
      (commutatorFiber G g ∩ ((F : Set G) ×ˢ (F : Set G))) ∪
        ((commutatorFiber G g ∩ ((F : Set G)ᶜ ×ˢ Set.univ)) ∪
          (commutatorFiber G g ∩ (Set.univ ×ˢ (F : Set G)ᶜ))) := by
    rintro ⟨x, y⟩ hxy
    by_cases hx : x ∈ F <;> by_cases hy : y ∈ F
    · exact Or.inl ⟨hxy, ⟨hx, hy⟩⟩
    · exact Or.inr (Or.inr ⟨hxy, ⟨trivial, hy⟩⟩)
    · exact Or.inr (Or.inl ⟨hxy, ⟨hx, trivial⟩⟩)
    · exact Or.inr (Or.inl ⟨hxy, ⟨hx, trivial⟩⟩)
  have hle : μ2 (commutatorFiber G g) ≤
      μ2 (commutatorFiber G g ∩ ((F : Set G) ×ˢ (F : Set G))) := by
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
    rw [measure_union_null h1 h2, add_zero]
  have heq : μ2 (commutatorFiber G g) = μ2 (commutatorFiber G g ∩ ((F : Set G) ×ˢ (F : Set G))) :=
    le_antisymm hle (measure_mono Set.inter_subset_left)
  rw [commutatorProb_def, measureReal_def, measureReal_def, heq]

/-- Lie-group specialization of `commutatorProb_eq_inter_fcCenter`. -/
theorem commutatorProb_eq_inter_fcCenter_lie {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hlie : IsFiniteDimRealLieGroup G) (hopen : IsOpen (Group.fcCenter G : Set G)) (g : G) :
    commutatorProb G g =
      ((haarProb G).prod (haarProb G)).real
        (commutatorFiber G g ∩ ((Group.fcCenter G : Set G) ×ˢ (Group.fcCenter G : Set G))) := by
  obtain ⟨ht2, d, cs, _⟩ := hlie
  have _ := ht2
  let _ := cs
  have _ : SecondCountableTopology G :=
    secondCountableTopology_of_compact_chartedSpace (E := EuclideanSpace ℝ (Fin d)) G
  exact commutatorProb_eq_inter_fcCenter hopen g

/-- **Normalized FC-centre version of Theorem 5.2:** for an open FC-centre `F = Group.fcCenter G`
in a compact `T1` second-countable topological group `G` and `g ∈ F`,
`commutatorProb G g = commutatorProb F ⟨g, hg⟩ / (F.index : ℝ) ^ 2`. -/
theorem commutatorProb_eq_commutatorProb_fcCenter_div_index_sq {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T1Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hopen : IsOpen (Group.fcCenter G : Set G)) {g : G} (hg : g ∈ Group.fcCenter G) :
    let F := Group.fcCenter G
    let _ : CompactSpace F := isCompact_iff_compactSpace.mp (F.isClosed_of_isOpen hopen).isCompact
    commutatorProb G g = commutatorProb F ⟨g, hg⟩ / (F.index : ℝ) ^ 2 := by
  let F := Group.fcCenter G
  have hF_cl : IsClosed (F : Set G) := F.isClosed_of_isOpen hopen
  have _ : CompactSpace F := isCompact_iff_compactSpace.mp hF_cl.isCompact
  have _ : F.FiniteIndex := finiteIndex_of_isOpen hopen
  have _ : T1Space F := inferInstance
  have _ : SecondCountableTopology F := Topology.IsInducing.subtypeVal.secondCountableTopology
  have hidx_pos : 0 < F.index := Subgroup.index_pos
  have hemb : Topology.IsOpenEmbedding (Subtype.val : F → G) := hopen.isOpenEmbedding_subtypeVal
  let ν : Measure F := (haarProb G).comap Subtype.val
  have _ : ν.IsHaarMeasure :=
    Measure.IsHaarMeasure.comap (mH := ContinuousMul.measurableMul) (haarProb G)
      (f := F.subtype) hemb
  have hν_univ : ν Set.univ = (F.index : ℝ≥0∞)⁻¹ := by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ hemb.measurableEmbedding.measurableSet_image' hs) _ MeasurableSet.univ,
      Set.image_univ, Subtype.range_val, haarProb_subgroup_eq_inv_index_of_isOpen hopen]
  have hsmul_haar : ((F.index : ℝ≥0∞) • ν).IsHaarMeasure :=
    Measure.IsHaarMeasure.smul ν (Nat.cast_ne_zero.mpr hidx_pos.ne') (ENNReal.natCast_ne_top _)
  have hsmul_prob : IsProbabilityMeasure ((F.index : ℝ≥0∞) • ν) :=
    ⟨by rw [_root_.smul_apply, hν_univ, smul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hidx_pos.ne') (ENNReal.natCast_ne_top _)]⟩
  have hhaarF : (F.index : ℝ≥0∞) • ν = haarProb F :=
    Measure.isHaarMeasure_eq_of_isProbabilityMeasure ((F.index : ℝ≥0∞) • ν) (haarProb F)
  have hm : Measurable (Subtype.val : F → G) := measurable_subtype_coe
  have hmap_ν : ν.map (Subtype.val : F → G) = (haarProb G).restrict (F : Set G) := by
    ext s hs
    have him : (Subtype.val : F → G) '' ((Subtype.val : F → G) ⁻¹' s) = s ∩ (F : Set G) := by
      ext x
      simp [Set.mem_inter_iff]
    rw [Measure.map_apply hm hs,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ ht ↦ hemb.measurableEmbedding.measurableSet_image' ht) _ (hm hs),
      him, Measure.restrict_apply hs]
  have hmapF : (haarProb F).map (Subtype.val : F → G) =
      (F.index : ℝ≥0∞) • ((haarProb G).restrict (F : Set G)) := by
    rw [← hhaarF, Measure.map_smul _ hm.aemeasurable, hmap_ν]
  have hprod_map :
      ((haarProb F).prod (haarProb F)).map (Prod.map (Subtype.val : F → G) Subtype.val) =
        (F.index : ℝ≥0∞) ^ 2 •
          (((haarProb G).prod (haarProb G)).restrict ((F : Set G) ×ˢ (F : Set G))) := by
    rw [← Measure.map_prod_map (haarProb F) (haarProb F) hm hm, hmapF,
      Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_restrict, smul_smul, sq]
  have hpre : Prod.map (Subtype.val : F → G) Subtype.val ⁻¹' commutatorFiber G g =
      commutatorFiber F ⟨g, hg⟩ := by
    ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    simp only [Set.mem_preimage, Prod.map_apply, mem_commutatorFiber_iff, ← Subtype.coe_inj]
    rfl
  have heval := congrArg (fun m : Measure (G × G) ↦ m (commutatorFiber G g)) hprod_map
  rw [Measure.map_apply (hm.prodMap hm) (measurableSet_commutatorFiber g), hpre,
    _root_.smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_commutatorFiber g)]
    at heval
  have heval_real := congrArg ENNReal.toReal heval
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ← measureReal_def,
    ← measureReal_def, ← commutatorProb_def F ⟨g, hg⟩, ← commutatorProb_eq_inter_fcCenter hopen g]
    at heval_real
  have hidx_real_ne : ((F.index : ℝ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr hidx_pos.ne')
  exact (eq_div_iff hidx_real_ne).mpr (by rw [mul_comm]; exact heval_real.symm)

/-- Lie-group specialization of `commutatorProb_eq_commutatorProb_fcCenter_div_index_sq`. -/
theorem commutatorProb_eq_commutatorProb_fcCenter_div_index_sq_lie {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hlie : IsFiniteDimRealLieGroup G) (hopen : IsOpen (Group.fcCenter G : Set G))
    {g : G} (hg : g ∈ Group.fcCenter G) :
    let F := Group.fcCenter G
    let _ : CompactSpace F := isCompact_iff_compactSpace.mp (F.isClosed_of_isOpen hopen).isCompact
    commutatorProb G g = commutatorProb F ⟨g, hg⟩ / (F.index : ℝ) ^ 2 := by
  obtain ⟨ht2, d, cs, _⟩ := hlie
  have _ := ht2
  let _ := cs
  have _ : SecondCountableTopology G :=
    secondCountableTopology_of_compact_chartedSpace (E := EuclideanSpace ℝ (Fin d)) G
  exact commutatorProb_eq_commutatorProb_fcCenter_div_index_sq hopen hg

/-- Combining Sections 4 and 5: when `G` is a compact smooth real Lie group with open FC-centre
`F = Group.fcCenter G`, `F` admits the structure `F ≃ₜ* (F⁰ × Δ) ⧸ N` and Frobenius limit for
`commutatorProb G g` at every `g ∈ F`, while `commutatorProb G g = 0` outside `F`. -/
theorem exists_open_fcCenter_frobenius_formula {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hlie : IsFiniteDimRealLieGroup G) (hopen : IsOpen (Group.fcCenter G : Set G)) :
    let F := Group.fcCenter G
    let _ : CompactSpace F := isCompact_iff_compactSpace.mp (F.isClosed_of_isOpen hopen).isCompact
    let _ : T2Space G := hlie.t2Space
    ∃ (Δ : Subgroup F) (_ : Finite Δ)
      (N : Subgroup (Subgroup.connectedComponentOfOne F × Δ)) (_ : N.Normal) (_ : Finite N)
      (e : ((Subgroup.connectedComponentOfOne F × Δ) ⧸ N) ≃ₜ* F)
      (k : ℕ) (eT : Subgroup.connectedComponentOfOne F ≃ₜ* CompactTorus k),
      (∀ (g : G) (hg : g ∈ F),
        Tendsto (fun t ↦
            ((F.index : ℂ)⁻¹ ^ 2) *
              (((Nat.card N : ℂ) / (Nat.card Δ : ℂ)) *
                ((1 / ((torusIrrepBallOn eT t).card : ℂ)) *
                  frobeniusCharSum (fcQuotientIrrepBall e eT t) ⟨g, hg⟩)))
          atTop (𝓝 (commutatorProb G g : ℂ))) ∧
      (∀ g : G, g ∉ F → commutatorProb G g = 0) := by
  let F := Group.fcCenter G
  have hF_cl : IsClosed (F : Set G) := F.isClosed_of_isOpen hopen
  have _ : CompactSpace F := isCompact_iff_compactSpace.mp hF_cl.isCompact
  have _ : T2Space G := hlie.t2Space
  have hF_lie : IsFiniteDimRealLieGroup F := hlie.openSubgroup ⟨F, hopen⟩
  have _ : Group.IsFCGroup F := by
    rw [Group.isFCGroup_iff]
    intro x
    have hsub : (Subtype.val : F → G) '' conjugatesOf x ⊆ conjugatesOf (x : G) := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨c, rfl⟩ := isConj_iff.mp hy
      exact isConj_iff.mpr ⟨c.1, rfl⟩
    exact ((Group.mem_fcCenter_iff.mp x.2).subset hsub).of_finite_image
      Subtype.val_injective.injOn
  obtain ⟨Δ, hΔ, N, hNn, hNf, e, k, eT, -, -, -, hlim⟩ :=
    exists_fc_structure_frobenius_formula hF_lie
  refine ⟨Δ, hΔ, N, hNn, hNf, e, k, eT, fun g hg ↦ ?_,
    fun g hnot ↦ commutatorProb_eq_zero_of_not_mem_fcCenter_lie hlie hnot⟩
  have hprob := commutatorProb_eq_commutatorProb_fcCenter_div_index_sq_lie hlie hopen hg
  have hlim_g := (tendsto_const_nhds (x := ((F.index : ℂ)⁻¹ ^ 2))).mul (hlim ⟨g, hg⟩)
  have htarget : ((F.index : ℂ)⁻¹ ^ 2) * (commutatorProb F ⟨g, hg⟩ : ℂ) =
      (commutatorProb G g : ℂ) := by
    rw [hprob]
    push_cast
    ring
  rwa [htarget] at hlim_g

end Theorem52AndOpenFC

section HofmannRussoCriterion

/-- **Hofmann–Russo (`arXiv:2410.12282`, lines 474–475, forward direction):** if
`0 < commutingProb G` on a compact Hausdorff second-countable topological group `G`, then
`Group.fcCenter G` is open. -/
theorem isOpen_fcCenter_of_pos_commutingProb {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (hpos : 0 < commutingProb G) :
    IsOpen (Group.fcCenter G : Set G) := by
  let μ := haarProb G
  have hpos_m : 0 < (μ.prod μ) (commutatorFiber G 1) := by
    rw [commutingProb_def, commutatorProb_def, measureReal_def] at hpos
    exact ENNReal.toReal_pos_iff.mp hpos |>.1
  have hfib_meas : MeasurableSet (commutatorFiber G (1 : G)) := measurableSet_commutatorFiber 1
  have hf_meas : Measurable (fun x : G ↦ μ (Prod.mk x ⁻¹' commutatorFiber G 1)) :=
    measurable_measure_prodMk_left hfib_meas
  let A : Set G := {x : G | 0 < μ (Prod.mk x ⁻¹' commutatorFiber G 1)}
  have hA_meas : MeasurableSet A := measurableSet_Ioi.preimage hf_meas
  have hA_pos : 0 < μ A := by
    by_contra h0
    have hA0 : μ A = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt h0)
    have hae : (fun x : G ↦ μ (Prod.mk x ⁻¹' commutatorFiber G 1)) =ᵐ[μ] 0 := by
      rw [eventuallyEq_iff_exists_mem]
      refine ⟨Aᶜ, mem_ae_iff.mpr (by rwa [compl_compl]), fun x hx ↦ ?_⟩
      simpa [A, pos_iff_ne_zero] using hx
    have hzero : (μ.prod μ) (commutatorFiber G 1) = 0 := by
      rw [Measure.prod_apply hfib_meas, lintegral_congr_ae hae]
      simp
    exact hpos_m.ne' hzero
  have hA_sub : A ⊆ (Group.fcCenter G : Set G) := by
    intro x hx
    have hpre : Prod.mk x ⁻¹' commutatorFiber G 1 =
        (Subgroup.centralizer ({x} : Set G) : Set G) := by
      rw [← commutatorSlice_one_eq_centralizer G x]
      ext y
      simp
    have hcent_pos : 0 < μ (Subgroup.centralizer ({x} : Set G) : Set G) := by
      simpa [A, hpre] using hx
    have hfin : (Subgroup.centralizer ({x} : Set G)).FiniteIndex := by
      by_contra hinf
      exact hcent_pos.ne' (measure_subgroup_eq_zero_of_not_finiteIndex
        (Set.isClosed_centralizer ({x} : Set G)).measurableSet hinf)
    exact Group.mem_fcCenter_iff_centralizer_finiteIndex.mpr hfin
  have _ : PolishSpace G := TopologicalSpace.polishSpace_of_compact_t2_secondCountable G
  have hdiv_nhds : A / A ∈ 𝓝 (1 : G) := Measure.div_mem_nhds_one_of_haar_pos μ A hA_meas hA_pos
  have hsub_fc : A / A ⊆ (Group.fcCenter G : Set G) := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact (Group.fcCenter G).div_mem (hA_sub hx) (hA_sub hy)
  exact (Group.fcCenter G).isOpen_of_mem_nhds (mem_of_superset hdiv_nhds hsub_fc)

private lemma isClosed_setOf_conjugatesOf_ncard_le {F : Type*} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [T2Space F] (hfc : ∀ x : F, (conjugatesOf x).Finite) (n : ℕ) :
    IsClosed {x : F | (conjugatesOf x).ncard ≤ n} := by
  rw [← isOpen_compl_iff]
  have heq : {x : F | (conjugatesOf x).ncard ≤ n}ᶜ =
      ⋃ f : Fin (n + 1) → F, ⋂ (i : Fin (n + 1)) (j : Fin (n + 1)) (_ : i ≠ j),
        {x : F | f i * x * (f i)⁻¹ ≠ f j * x * (f j)⁻¹} := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · intro hlt
      let T : Finset F := (hfc x).toFinset
      have hcard : n + 1 ≤ T.card := by
        simpa [T, Set.ncard_eq_toFinset_card (conjugatesOf x) (hfc x)] using hlt
      obtain ⟨s, hsT, hsc⟩ := T.exists_subset_card_eq hcard
      let e := s.equivFinOfCardEq hsc
      choose f hf using fun i : Fin (n + 1) ↦ isConj_iff.mp
        ((Set.Finite.mem_toFinset (hfc x)).mp (hsT (e.symm i).2))
      refine ⟨f, fun i j hij hEq ↦ hij (e.symm.injective (Subtype.ext ?_))⟩
      exact (hf i).symm.trans (hEq.trans (hf j))
    · rintro ⟨f, hf⟩
      let φ : Fin (n + 1) → F := fun i ↦ f i * x * (f i)⁻¹
      have hφ_inj : Function.Injective φ := fun i j h ↦ by
        by_contra hij
        exact hf i j hij h
      have hsub : Set.range φ ⊆ conjugatesOf x := by
        rintro _ ⟨i, rfl⟩
        exact isConj_iff.mpr ⟨f i, rfl⟩
      have hnc : (Set.range φ).ncard = n + 1 := by
        rw [Set.ncard_range_of_injective hφ_inj, Nat.card_fin]
      calc n < n + 1 := Nat.lt_succ_self n
        _ = (Set.range φ).ncard := hnc.symm
        _ ≤ (conjugatesOf x).ncard := Set.ncard_le_ncard hsub (hfc x)
  rw [heq]
  refine isOpen_iUnion fun f ↦ isOpen_iInter_of_finite fun i ↦
    isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦ (isClosed_eq ?_ ?_).isOpen_compl
  · exact (continuous_const.mul continuous_id).mul continuous_const
  · exact (continuous_const.mul continuous_id).mul continuous_const

/-- **Hofmann–Russo (`arXiv:2410.12282`, lines 474–475, converse direction):** if
`Group.fcCenter G` is open in a compact Hausdorff second-countable group `G`, then
`0 < commutingProb G`. -/
theorem pos_commutingProb_of_isOpen_fcCenter {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (hopen : IsOpen (Group.fcCenter G : Set G)) :
    0 < commutingProb G := by
  let F := Group.fcCenter G
  have hF_cl : IsClosed (F : Set G) := F.isClosed_of_isOpen hopen
  have _ : CompactSpace F := isCompact_iff_compactSpace.mp hF_cl.isCompact
  have _ : F.FiniteIndex := finiteIndex_of_isOpen hopen
  have _ : SecondCountableTopology F := Topology.IsInducing.subtypeVal.secondCountableTopology
  have hfc : ∀ x : F, (conjugatesOf x).Finite := fun x ↦ by
    have hsub : (Subtype.val : F → G) '' conjugatesOf x ⊆ conjugatesOf (x : G) := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨c, rfl⟩ := isConj_iff.mp hy
      exact isConj_iff.mpr ⟨c.1, rfl⟩
    exact ((Group.mem_fcCenter_iff.mp x.2).subset hsub).of_finite_image Subtype.val_injective.injOn
  let S : ℕ → Set F := fun n ↦ {x : F | (conjugatesOf x).ncard ≤ n}
  have hS_cl : ∀ n : ℕ, IsClosed (S n) := fun n ↦ isClosed_setOf_conjugatesOf_ncard_le hfc n
  have hS_univ : (⋃ n : ℕ, S n) = Set.univ := by
    ext x
    simp only [S, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨(conjugatesOf x).ncard, le_rfl⟩
  obtain ⟨n₀, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hS_cl hS_univ
  let V : Set F := (fun v : F ↦ a * v) ⁻¹' interior (S n₀)
  have hV_open : IsOpen V := isOpen_interior.preimage (continuous_const_mul a)
  have hV_ne : V.Nonempty := ⟨1, by simpa [V] using ha⟩
  have hV_pos : 0 < haarProb F V := hV_open.measure_pos (haarProb F) hV_ne
  have ha_sub : a ∈ S n₀ := interior_subset ha
  have hn₀_pos : 0 < n₀ := by
    have h1 : 1 ≤ (conjugatesOf a).ncard :=
      Nat.succ_le_of_lt ((Set.ncard_pos (hfc a)).mpr ⟨a, mem_conjugatesOf_self⟩)
    exact h1.trans ha_sub
  have ha_fin : (Subgroup.centralizer ({a} : Set F)).FiniteIndex :=
    Group.centralizer_singleton_finiteIndex_iff.mpr (hfc a)
  have hlow : ∀ v ∈ V, ((n₀ * n₀ : ℕ) : ℝ≥0∞)⁻¹ ≤
      haarProb F (Prod.mk v ⁻¹' commutatorFiber F 1) := fun v hv ↦ by
    have hav_sub : a * v ∈ S n₀ := interior_subset (by simpa [V] using hv)
    have hav_fin : (Subgroup.centralizer ({a * v} : Set F)).FiniteIndex :=
      Group.centralizer_singleton_finiteIndex_iff.mpr (hfc (a * v))
    have hinf_le : Subgroup.centralizer ({a} : Set F) ⊓ Subgroup.centralizer ({a * v} : Set F) ≤
        Subgroup.centralizer ({v} : Set F) := fun g ⟨hga, hgav⟩ ↦ by
      rw [Subgroup.mem_centralizer_iff]
      rintro w hw
      rw [Set.mem_singleton_iff.mp hw]
      have ha_c : g * a = a * g := (Subgroup.mem_centralizer_iff.mp hga a rfl).symm
      have hav_c : g * (a * v) = (a * v) * g :=
        (Subgroup.mem_centralizer_iff.mp hgav (a * v) rfl).symm
      exact (calc g * v = a⁻¹ * (a * g * v) := by group
        _ = a⁻¹ * (g * (a * v)) := by rw [← ha_c, mul_assoc]
        _ = a⁻¹ * (a * v * g) := by rw [hav_c]
        _ = v * g := by group).symm
    have hinf_fin : (Subgroup.centralizer ({a} : Set F) ⊓
        Subgroup.centralizer ({a * v} : Set F)).FiniteIndex := inferInstance
    have hv_fin : (Subgroup.centralizer ({v} : Set F)).FiniteIndex :=
      Subgroup.finiteIndex_of_le hinf_le
    have hv_open : IsOpen (Subgroup.centralizer ({v} : Set F) : Set F) :=
      (Subgroup.centralizer ({v} : Set F)).isOpen_of_isClosed_of_finiteIndex
        (Set.isClosed_centralizer ({v} : Set F))
    have hidx_le : (Subgroup.centralizer ({v} : Set F)).index ≤ n₀ * n₀ :=
      calc (Subgroup.centralizer ({v} : Set F)).index
          ≤ (Subgroup.centralizer ({a} : Set F) ⊓
              Subgroup.centralizer ({a * v} : Set F)).index := Subgroup.index_antitone hinf_le
        _ ≤ (Subgroup.centralizer ({a} : Set F)).index *
              (Subgroup.centralizer ({a * v} : Set F)).index := Subgroup.index_inf_le
        _ = (conjugatesOf a).ncard * (conjugatesOf (a * v)).ncard := by
              rw [Subgroup.index_centralizer_eq_ncard, Subgroup.index_centralizer_eq_ncard]
        _ ≤ n₀ * n₀ := Nat.mul_le_mul ha_sub hav_sub
    have hpre : Prod.mk v ⁻¹' commutatorFiber F 1 =
        (Subgroup.centralizer ({v} : Set F) : Set F) := by
      rw [← commutatorSlice_one_eq_centralizer F v]
      ext w
      simp
    rw [hpre, haarProb_subgroup_eq_inv_index_of_isOpen hv_open]
    exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr hidx_le)
  have hF_pos : 0 < commutingProb F := by
    have hm : 0 < ((haarProb F).prod (haarProb F)) (commutatorFiber F 1) := by
      rw [Measure.prod_apply (measurableSet_commutatorFiber (1 : F))]
      calc 0 < ((n₀ * n₀ : ℕ) : ℝ≥0∞)⁻¹ * haarProb F V :=
              ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)) hV_pos.ne'
        _ = ∫⁻ _ in V, ((n₀ * n₀ : ℕ) : ℝ≥0∞)⁻¹ ∂haarProb F := by
              rw [setLIntegral_const, mul_comm]
        _ ≤ ∫⁻ v in V, haarProb F (Prod.mk v ⁻¹' commutatorFiber F 1) ∂haarProb F :=
              setLIntegral_mono' hV_open.measurableSet hlow
        _ ≤ ∫⁻ v, haarProb F (Prod.mk v ⁻¹' commutatorFiber F 1) ∂haarProb F :=
              (lintegral_mono_set (Set.subset_univ _)).trans_eq (setLIntegral_univ _)
    rw [commutingProb_def, commutatorProb_def, measureReal_def]
    exact ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)
  rw [commutingProb_def] at hF_pos
  have hF_pos' : 0 < commutatorProb F ⟨(1 : G), F.one_mem⟩ := hF_pos
  rw [commutingProb_def,
    commutatorProb_eq_commutatorProb_fcCenter_div_index_sq hopen (F.one_mem)]
  have hidx_pos : (0 : ℝ) < (F.index : ℝ) ^ 2 :=
    pow_pos (Nat.cast_pos.mpr Subgroup.index_pos) 2
  exact div_pos hF_pos' hidx_pos

/-- **Hofmann–Russo criterion (`arXiv:2410.12282`, line 474):** on a compact Hausdorff
second-countable topological group `G`, `0 < commutingProb G ↔ IsOpen (Group.fcCenter G : Set G)`.
-/
theorem pos_commutingProb_iff_isOpen_fcCenter {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] :
    0 < commutingProb G ↔ IsOpen (Group.fcCenter G : Set G) :=
  ⟨isOpen_fcCenter_of_pos_commutingProb, pos_commutingProb_of_isOpen_fcCenter⟩

/-- Lie-group specialization of the Hofmann–Russo criterion (`0 < commutingProb G ↔ IsOpen F`). -/
theorem pos_commutingProb_iff_isOpen_fcCenter_lie {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (hlie : IsFiniteDimRealLieGroup G) :
    0 < commutingProb G ↔ IsOpen (Group.fcCenter G : Set G) := by
  obtain ⟨ht2, d, cs, _⟩ := hlie
  have _ := ht2
  let _ := cs
  have _ : SecondCountableTopology G :=
    secondCountableTopology_of_compact_chartedSpace (E := EuclideanSpace ℝ (Fin d)) G
  exact pos_commutingProb_iff_isOpen_fcCenter

end HofmannRussoCriterion

section Theorem61

/-- **Theorem 6.1 (`arXiv:2410.12282`, Section 6, lines 568–574):** for a connected compact
finite-dimensional smooth real Lie group `G` of dimension `d`, maximal torus `T ≤ G`, and torus
coordinates `e : T ≃ₜ* CompactTorus r`, the commutator probability `Pr_G(g)` equals the product
Haar measure of `α⁻¹(g)` and the normalized Frobenius character limit over
`irrepTorusBall hT e n`. -/
theorem commutatorProb_connected_compact_lie_eq {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G]
    [ConnectedSpace G] [LieGroup (𝓡 d) ∞ G] [MeasurableSpace G] [BorelSpace G]
    {T : Subgroup G} {r : ℕ} (hT : TauCeti.Lie.IsMaximalTorus T)
    (e : T ≃ₜ* CompactTorus r) (g : G) :
    (commutatorProb G g : ℂ) =
        (((haarProb G).prod (haarProb G)).real (commutatorFiber G g) : ℂ) ∧
      Tendsto (fun n ↦
        (1 / ((irrepTorusBall (d := d) hT e n).card : ℂ) ^ (d - r + 1)) *
          frobeniusCharSum (irrepTorusBall (d := d) hT e n) g)
        atTop (𝓝 (commutatorProb G g : ℂ)) :=
  ⟨congrArg Complex.ofReal (commutatorProb_def G g),
    frobenius_formula_connected_compact_lie hT e g⟩

/-- Specialization of **Theorem 6.1** to commuting probability (`g = 1`). -/
theorem commutingProb_connected_compact_lie_eq {d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G] [CompactSpace G]
    [ConnectedSpace G] [LieGroup (𝓡 d) ∞ G] [MeasurableSpace G] [BorelSpace G]
    {T : Subgroup G} {r : ℕ} (hT : TauCeti.Lie.IsMaximalTorus T)
    (e : T ≃ₜ* CompactTorus r) :
    (commutingProb G : ℂ) =
        (((haarProb G).prod (haarProb G)).real (commutatorFiber G 1) : ℂ) ∧
      Tendsto (fun n ↦
        (1 / ((irrepTorusBall (d := d) hT e n).card : ℂ) ^ (d - r + 1)) *
          frobeniusCharSum (irrepTorusBall (d := d) hT e n) 1)
        atTop (𝓝 (commutingProb G : ℂ)) := by
  simpa only [commutingProb_def] using commutatorProb_connected_compact_lie_eq hT e 1

/-- **Theorem 6.1 (`arXiv:2410.12282`, Section 6, lines 568–574) for `ℓ¹` weight-sum balls:**
for a connected compact finite-dimensional smooth real Lie group `G` of dimension `d`, maximal
torus `T ≤ G`, and `e : T ≃ₜ* CompactTorus r`, the commutator probability `Pr_G(g)` equals the
product Haar measure of `α⁻¹(g)` and the normalized Frobenius character limit over
`irrepTorusL1Ball hT e n`. -/
theorem commutatorProb_connected_compact_lie_eq_l1 {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [CompactSpace G] [ConnectedSpace G] [LieGroup (𝓡 d) ∞ G] [MeasurableSpace G] [BorelSpace G]
    {T : Subgroup G} {r : ℕ} (hT : TauCeti.Lie.IsMaximalTorus T)
    (e : T ≃ₜ* CompactTorus r) (g : G) :
    (commutatorProb G g : ℂ) =
        (((haarProb G).prod (haarProb G)).real (commutatorFiber G g) : ℂ) ∧
      Tendsto (fun n ↦
        (1 / ((irrepTorusL1Ball (d := d) hT e n).card : ℂ) ^ (d - r + 1)) *
          frobeniusCharSum (irrepTorusL1Ball (d := d) hT e n) g)
        atTop (𝓝 (commutatorProb G g : ℂ)) :=
  ⟨congrArg Complex.ofReal (commutatorProb_def G g),
    frobenius_formula_connected_compact_lie_l1 hT e g⟩

/-- Specialization of the `ℓ¹` **Theorem 6.1** to commuting probability (`g = 1`). -/
theorem commutingProb_connected_compact_lie_eq_l1 {d : ℕ} {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [ChartedSpace (EuclideanSpace ℝ (Fin d)) G]
    [CompactSpace G] [ConnectedSpace G] [LieGroup (𝓡 d) ∞ G] [MeasurableSpace G] [BorelSpace G]
    {T : Subgroup G} {r : ℕ} (hT : TauCeti.Lie.IsMaximalTorus T)
    (e : T ≃ₜ* CompactTorus r) :
    (commutingProb G : ℂ) =
        (((haarProb G).prod (haarProb G)).real (commutatorFiber G 1) : ℂ) ∧
      Tendsto (fun n ↦
        (1 / ((irrepTorusL1Ball (d := d) hT e n).card : ℂ) ^ (d - r + 1)) *
          frobeniusCharSum (irrepTorusL1Ball (d := d) hT e n) 1)
        atTop (𝓝 (commutingProb G : ℂ)) := by
  simpa only [commutingProb_def] using commutatorProb_connected_compact_lie_eq_l1 hT e 1

end Theorem61

section Section4ProofErratumCounterexample

private lemma natCard_irrepClass_eq_natCard_conjClasses (A : Type*) [Group A] [Finite A]
    [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] :
    Nat.card (IrrepClass ℂ A) = Nat.card (ConjClasses A) := by
  have _ := TauCeti.finite_irrepClass ℂ A
  let _ : Fintype (IrrepClass ℂ A) := Fintype.ofFinite _
  let e_lp := lpHaarProbEquivFun A ℂ 2
  have hiff : ∀ f : Lp ℂ 2 (haarProb A),
      f ∈ classFunctionLp ℂ ℂ 2 (haarProb A) ↔ e_lp f ∈ TauCeti.ClassFunction ℂ A := by
    intro f
    rw [TauCeti.mem_classFunctionLp_iff_ae, TauCeti.ClassFunction.mem_iff]
    constructor
    · intro hf g h
      simpa [e_lp, lpHaarProbEquivFun_apply] using congrFun (eq_of_ae_eq_haarProb A (hf h)) g
    · intro hf h
      exact Eventually.of_forall fun g ↦ by
        have h1 : ⇑f (h * g * h⁻¹) = e_lp f (h * g * h⁻¹) :=
          (lpHaarProbEquivFun_apply A f (h * g * h⁻¹)).symm
        have h2 : e_lp f g = ⇑f g := lpHaarProbEquivFun_apply A f g
        exact h1.trans ((hf g h).trans h2)
  let e_sub : classFunctionLp ℂ ℂ 2 (haarProb A) ≃ₗ[ℂ] TauCeti.ClassFunction ℂ A :=
    { toFun := fun f ↦ ⟨e_lp f.1, (hiff f.1).mp f.2⟩
      invFun := fun φ ↦ ⟨e_lp.symm φ.1, (hiff (e_lp.symm φ.1)).mpr (by simp)⟩
      left_inv := fun f ↦ Subtype.ext (e_lp.left_inv f.1)
      right_inv := fun φ ↦ Subtype.ext (e_lp.right_inv φ.1)
      map_add' := fun f₁ f₂ ↦ Subtype.ext (e_lp.map_add f₁.1 f₂.1)
      map_smul' := fun c f ↦ Subtype.ext (e_lp.map_smul c f.1) }
  have hfr : Module.finrank ℂ (classFunctionLp ℂ ℂ 2 (haarProb A)) =
      Module.finrank ℂ (TauCeti.ClassFunction ℂ A) := e_sub.finrank_eq
  rw [Module.finrank_eq_card_basis (stdCharacterBasis ℂ A).toOrthonormalBasis.toBasis,
    TauCeti.ClassFunction.finrank_eq_card_conjClasses] at hfr
  exact Nat.card_eq_fintype_card.trans hfr

private lemma natCard_irrepClass_eq_of_continuousMulEquiv {A B : Type*}
    [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
    [Group B] [TopologicalSpace B] [T2Space B] (e : A ≃ₜ* B) :
    Nat.card (IrrepClass ℂ B) = Nat.card (IrrepClass ℂ A) := by
  let q : A →ₜ* B := ⟨e.toMonoidHom, e.continuous⟩
  have hbij : Function.Bijective (quotientPullbackIrrepClass q e.surjective) := by
    refine ⟨quotientPullbackIrrepClass_injective q e.surjective, fun j ↦ ?_⟩
    rw [← Set.mem_range, mem_range_quotientPullbackIrrepClass_iff q e.surjective]
    intro a ha
    have ha1 : a = 1 := e.injective (by simpa [q] using ha.trans (map_one e).symm)
    rw [ha1, map_one]
  exact Nat.card_eq_of_bijective _ hbij

/-- Non-split central extension counterexample to `|Irr(H)_t| = |N| * |Irr(G)_t|` (`main.tex`,
Section 4, lines 463–464): for the compact finite-dimensional real Lie FC group
`G = (CompactTorus 1 × QuaternionGroup 2) ⧸ N₀` (`N₀ = {1, (t₀, a 2)}`), `(G⁰ × Δ) ⧸ N ≃ₜ* G`
with `Nat.card N = 2`, `(connectedTorusProdIrrepBall eT 0).card = 5`, and
`(connectedTorusProdIrrepBall eT 0).card ≠ Nat.card N * (fcQuotientIrrepBall e eT 0).card`. -/
theorem exists_fc_structure_irrepBall_card_ne_mul :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : CompactSpace G) (_ : T2Space G) (_ : Group.IsFCGroup G)
      (Δ : Subgroup G) (_ : Finite Δ)
      (N : Subgroup (Subgroup.connectedComponentOfOne G × Δ)) (_ : N.Normal) (_ : Finite N)
      (e : ((Subgroup.connectedComponentOfOne G × Δ) ⧸ N) ≃ₜ* G)
      (k : ℕ) (eT : Subgroup.connectedComponentOfOne G ≃ₜ* CompactTorus k),
      IsFiniteDimRealLieGroup G ∧
      Nat.card N = 2 ∧
      (connectedTorusProdIrrepBall (Δ := Δ) eT 0).card = 5 ∧
      (connectedTorusProdIrrepBall (Δ := Δ) eT 0).card ≠
        Nat.card N * (fcQuotientIrrepBall e eT 0).card := by
  let _ : TopologicalSpace (QuaternionGroup 2) := ⊥
  have _ : DiscreteTopology (QuaternionGroup 2) := ⟨rfl⟩
  let _ : MeasurableSpace (QuaternionGroup 2) := borel (QuaternionGroup 2)
  have _ : BorelSpace (QuaternionGroup 2) := ⟨rfl⟩
  let T := CompactTorus 1
  let Q := QuaternionGroup 2
  let H := T × Q
  let t₀ : T := fun _ ↦ Multiplicative.ofAdd ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
  let q₀ : Q := QuaternionGroup.a 2
  have ht₀_ne : t₀ ≠ 1 := fun h ↦ by
    have hz : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 :=
      congrArg (fun f : T ↦ Multiplicative.toAdd (f 0)) h
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    rw [zsmul_eq_mul, mul_one] at hk
    have h2 : (2 : ℝ) * (k : ℝ) = 1 := by linarith
    have h2z : (2 : ℤ) * k = 1 := by exact_mod_cast h2
    omega
  have ht₀_sq : t₀ * t₀ = 1 := funext fun _ ↦ by
    have hs : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) + ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [← AddCircle.coe_add, (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1),
        AddCircle.coe_eq_zero_iff]
      exact ⟨1, by simp⟩
    dsimp only [t₀]
    rw [Pi.mul_apply, Pi.one_apply, ← ofAdd_add, hs, ofAdd_zero]
  have hq₀_ne : q₀ ≠ 1 := fun h ↦ by
    have h' : (2 : ZMod (2 * 2)) = 0 := QuaternionGroup.a.inj h
    exact absurd h' (by decide)
  have hq₀_sq : q₀ * q₀ = 1 := by
    dsimp only [q₀]
    rw [QuaternionGroup.a_mul_a, show (2 : ZMod (2 * 2)) + 2 = 0 from by decide,
      QuaternionGroup.a_zero]
  have hq₀_cent : q₀ ∈ Subgroup.center Q := Subgroup.mem_center_iff.mpr fun x ↦ by
    cases x with
    | a k => dsimp only [q₀]; rw [QuaternionGroup.a_mul_a, QuaternionGroup.a_mul_a, add_comm]
    | xa k =>
      dsimp only [q₀]
      rw [QuaternionGroup.xa_mul_a, QuaternionGroup.a_mul_xa]
      congr 1
      exact (by decide : ∀ z : ZMod (2 * 2), z + 2 = z - 2) k
  let p₀ : H := (t₀, q₀)
  have hp₀_sq : p₀ * p₀ = 1 := Prod.ext ht₀_sq hq₀_sq
  have hp₀_cent : p₀ ∈ Subgroup.center H := Subgroup.mem_center_iff.mpr fun x ↦
    Prod.ext (mul_comm x.1 t₀) (Subgroup.mem_center_iff.mp hq₀_cent x.2)
  let N₀ : Subgroup H := Subgroup.zpowers p₀
  have hN₀_cent : N₀ ≤ Subgroup.center H := Subgroup.zpowers_le.mpr hp₀_cent
  have hN₀_norm : N₀.Normal := Subgroup.normal_of_le_center hN₀_cent
  have hN₀_mem : ∀ x : H, x ∈ N₀ ↔ x = 1 ∨ x = p₀ := fun x ↦ by
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
      have hp2 : p₀ ^ (2 : ℤ) = 1 := by simpa [sq] using hp₀_sq
      rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · left
        rw [show m + m = 2 * m by ring, zpow_mul, hp2, one_zpow]
      · right
        rw [zpow_add, zpow_mul, hp2, one_zpow, one_mul, zpow_one]
    · rintro (rfl | rfl)
      · exact N₀.one_mem
      · exact Subgroup.mem_zpowers p₀
  have hN₀_fin : Finite N₀ :=
    Set.finite_coe_iff.mpr ((Set.finite_singleton (1 : H)).union (Set.finite_singleton p₀) |>.subset
      fun x hx ↦ (hN₀_mem x).mp hx)
  let G := H ⧸ N₀
  have _ : T2Space T := inferInstance
  have _ : T2Space H := inferInstance
  have hN₀_cl : IsClosed (N₀ : Set H) := Set.Finite.isClosed (Set.toFinite _)
  have _ : T2Space G := by
    rw [IsTopologicalGroup.t2Space_iff_one_closed]
    refine QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.isClosed_preimage.mp ?_
    have hpre1 : QuotientGroup.mk ⁻¹' ({(1 : G)} : Set G) = (N₀ : Set H) := by
      ext x
      simp [QuotientGroup.eq_one_iff]
    rwa [hpre1]
  have _ : CompactSpace G := Quotient.compactSpace
  let ιT : T →* G := (QuotientGroup.mk' N₀).comp (MonoidHom.inl T Q)
  have hιT_inj : Function.Injective ιT := fun t₁ t₂ h ↦ by
    have hmem : (t₁⁻¹ * t₂, (1 : Q)) ∈ N₀ := by
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' N₀ (t₁⁻¹ * t₂, (1 : Q)) = 1
      rw [show (t₁⁻¹ * t₂, (1 : Q)) = (t₁, 1)⁻¹ * (t₂, 1) by ext <;> simp, map_mul, map_inv]
      exact inv_mul_eq_one.mpr h
    rcases (hN₀_mem _).mp hmem with h1 | hp
    · exact eq_of_inv_mul_eq_one (congrArg Prod.fst h1)
    · exact absurd (congrArg Prod.snd hp).symm hq₀_ne
  let U : Subgroup G := ιT.range
  have hU_pre : QuotientGroup.mk ⁻¹' (U : Set G) = Set.univ ×ˢ ({1, q₀} : Set Q) := by
    ext ⟨t, q⟩
    change (QuotientGroup.mk (t, q) : G) ∈ (U : Set G) ↔ t ∈ Set.univ ∧ q ∈ ({1, q₀} : Set Q)
    simp only [U, SetLike.mem_coe, MonoidHom.mem_range, Set.mem_univ, true_and,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t', ht'⟩
      have hmem : (t'⁻¹ * t, q) ∈ N₀ := by
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' N₀ (t'⁻¹ * t, q) = 1
        rw [show (t'⁻¹ * t, q) = (t', (1 : Q))⁻¹ * (t, q) by ext <;> simp, map_mul, map_inv]
        exact inv_mul_eq_one.mpr ht'
      rcases (hN₀_mem _).mp hmem with h1 | hp
      · exact Or.inl (congrArg Prod.snd h1)
      · exact Or.inr (congrArg Prod.snd hp)
    · rintro (rfl | rfl)
      · exact ⟨t, rfl⟩
      · refine ⟨t * t₀⁻¹, ?_⟩
        change QuotientGroup.mk' N₀ (t * t₀⁻¹, (1 : Q)) = QuotientGroup.mk' N₀ (t, q₀)
        rw [← inv_mul_eq_one, ← map_inv, ← map_mul, QuotientGroup.coe_mk',
          QuotientGroup.eq_one_iff]
        have heq : (t * t₀⁻¹, (1 : Q))⁻¹ * (t, q₀) = p₀ := by
          refine Prod.ext ?_ ?_
          · change (t * t₀⁻¹)⁻¹ * t = t₀
            group
          · change (1 : Q)⁻¹ * q₀ = q₀
            simp [q₀]
        exact heq ▸ Subgroup.mem_zpowers p₀
  have hU_open : IsOpen (U : Set G) := by
    rw [← QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.isOpen_preimage, hU_pre]
    exact isOpen_univ.prod (isOpen_discrete _)
  have hιT_cont : Continuous ιT :=
    QuotientGroup.continuous_mk.comp (continuous_id.prodMk continuous_const)
  have _ : ConnectedSpace T :=
    (piCircleEquivCompactTorus 1).surjective.connectedSpace (piCircleEquivCompactTorus 1).continuous
  have hU_conn : IsConnected (U : Set G) := isConnected_range hιT_cont
  have hU_eq_cc : Subgroup.connectedComponentOfOne G = U := by
    refine le_antisymm (Subgroup.connectedComponentOfOne_le_of_isOpen hU_open) ?_
    rintro _ ⟨t, rfl⟩
    exact hU_conn.isPreconnected.subset_connectedComponent ⟨1, map_one ιT⟩ ⟨t, rfl⟩
  let φU : T →* U := ιT.codRestrict U fun t ↦ ⟨t, rfl⟩
  have hφU_cont : Continuous φU := hιT_cont.subtype_mk _
  have hφU_inj : Function.Injective φU := fun t₁ t₂ h ↦ hιT_inj (congrArg Subtype.val h)
  have hφU_surj : Function.Surjective φU := fun ⟨_, t, rfl⟩ ↦ ⟨t, rfl⟩
  let eφ : T ≃* U := MulEquiv.ofBijective φU ⟨hφU_inj, hφU_surj⟩
  have heφ_symm_cont : Continuous eφ.symm := continuous_iff_isClosed.mpr fun s hs ↦ by
    have him : eφ.symm ⁻¹' s = eφ '' s := by
      ext u
      constructor
      · intro hu
        exact ⟨eφ.symm u, hu, eφ.apply_symm_apply u⟩
      · rintro ⟨x, hx, rfl⟩
        simpa using hx
    rw [him]
    exact (hs.isCompact.image hφU_cont).isClosed
  let eU : U ≃ₜ* CompactTorus 1 :=
    { toMulEquiv := eφ.symm
      continuous_toFun := heφ_symm_cont
      continuous_invFun := hφU_cont }
  let eT : Subgroup.connectedComponentOfOne G ≃ₜ* CompactTorus 1 :=
    { toFun := fun x ↦ eU ⟨x.1, hU_eq_cc ▸ x.2⟩
      invFun := fun t ↦ ⟨(eU.symm t).1, hU_eq_cc.symm ▸ (eU.symm t).2⟩
      left_inv := fun ⟨x, hx⟩ ↦ by
        have h := eU.symm_apply_apply ⟨x, hU_eq_cc ▸ hx⟩
        exact Subtype.ext (congrArg (Subtype.val : U → G) h)
      right_inv := fun t ↦ eU.apply_symm_apply t
      map_mul' := fun x₁ x₂ ↦ eU.map_mul ⟨x₁.1, hU_eq_cc ▸ x₁.2⟩ ⟨x₂.1, hU_eq_cc ▸ x₂.2⟩
      continuous_toFun := eU.continuous.comp (continuous_subtype_val.subtype_mk _)
      continuous_invFun := (eU.symm.continuous.comp continuous_id).subtype_val.subtype_mk _ }
  have hU_nss : TopologicalGroup.HasNoSmallSubgroups U :=
    (isFiniteDimRealLieGroup_compactTorus 1).hasNoSmallSubgroups.of_continuousMulEquiv eU
  have hG_nss : TopologicalGroup.HasNoSmallSubgroups G := by
    rw [TopologicalGroup.hasNoSmallSubgroups_iff] at hU_nss ⊢
    obtain ⟨V, hV_nhds, hV_sub⟩ := hU_nss
    have hemb := hU_open.isOpenEmbedding_subtypeVal
    refine ⟨Subtype.val '' V, hemb.isOpenMap.image_mem_nhds (by simpa using hV_nhds), fun K hK ↦ ?_⟩
    have hK_le : K ≤ U := fun k hk ↦ by
      obtain ⟨u, -, rfl⟩ := hK hk
      exact u.2
    have hK_sub_eq : K.subgroupOf U = ⊥ := hV_sub (K.subgroupOf U) fun u hu ↦ by
      obtain ⟨v, hvV, hvu⟩ := hK hu
      exact (Subtype.val_injective hvu) ▸ hvV
    rw [eq_bot_iff]
    intro k hk
    have hu : (⟨k, hK_le hk⟩ : U) ∈ K.subgroupOf U := hk
    rw [hK_sub_eq, Subgroup.mem_bot] at hu
    exact congrArg Subtype.val hu
  have hG_lie : IsFiniteDimRealLieGroup G :=
    TopologicalGroup.isFiniteDimRealLieGroup_of_compactSpace_hasNoSmallSubgroups hG_nss
  have hH_fc : Group.IsFCGroup H := by
    rw [Group.isFCGroup_iff]
    rintro ⟨t, q⟩
    have hsub : conjugatesOf (t, q) ⊆ ({t} : Set T) ×ˢ (Set.univ : Set Q) := by
      rintro y hy
      obtain ⟨⟨ct, cq⟩, rfl⟩ := isConj_iff.mp hy
      simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true, Prod.fst_mul,
        Prod.fst_inv]
      rw [mul_comm ct t, mul_inv_cancel_right]
    exact ((Set.finite_singleton t).prod Set.finite_univ).subset hsub
  have _ : Group.IsFCGroup G := by
    rw [Group.isFCGroup_iff]
    intro x
    obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective x
    have hsub : conjugatesOf (QuotientGroup.mk p : G) ⊆ QuotientGroup.mk '' conjugatesOf p := by
      rintro y hy
      obtain ⟨c, rfl⟩ := isConj_iff.mp hy
      obtain ⟨c₀, rfl⟩ := QuotientGroup.mk_surjective c
      exact ⟨c₀ * p * c₀⁻¹, isConj_iff.mpr ⟨c₀, rfl⟩, rfl⟩
    exact ((Group.isFCGroup_iff.mp hH_fc p).image _).subset hsub
  let ιQ : Q →* G := (QuotientGroup.mk' N₀).comp (MonoidHom.inr T Q)
  have hιQ_inj : Function.Injective ιQ := fun q₁ q₂ h ↦ by
    have hmem : ((1 : T), q₁⁻¹ * q₂) ∈ N₀ := by
      rw [← QuotientGroup.eq_one_iff]
      change QuotientGroup.mk' N₀ ((1 : T), q₁⁻¹ * q₂) = 1
      rw [show ((1 : T), q₁⁻¹ * q₂) = (1, q₁)⁻¹ * (1, q₂) by ext <;> simp, map_mul, map_inv]
      exact inv_mul_eq_one.mpr h
    rcases (hN₀_mem _).mp hmem with h1 | hp
    · exact eq_of_inv_mul_eq_one (congrArg Prod.snd h1)
    · exact absurd (congrArg Prod.fst hp).symm ht₀_ne
  let Δ : Subgroup G := ιQ.range
  have _ : Finite Δ :=
    Finite.of_surjective ιQ.rangeRestrict (MonoidHom.rangeRestrict_surjective _)
  have _ : DiscreteTopology Δ := discreteTopology_iff_forall_isOpen.mpr fun s ↦
    compl_compl s ▸ (Set.toFinite sᶜ).isClosed.isOpen_compl
  let φQ : Q ≃ₜ* Δ :=
    { toMulEquiv := MulEquiv.ofBijective ιQ.rangeRestrict
        ⟨fun q₁ q₂ h ↦ hιQ_inj (congrArg Subtype.val h), MonoidHom.rangeRestrict_surjective _⟩
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_of_discreteTopology }
  let φProd := fcProductMulHom G Δ
  have hsurj : Function.Surjective φProd := (surjective_fcProductMulHom_iff Δ).mpr (by
    rw [eq_top_iff]
    intro x _
    obtain ⟨⟨t, q⟩, rfl⟩ := QuotientGroup.mk_surjective x
    have ht_cc : QuotientGroup.mk (t, (1 : Q)) ∈ Subgroup.connectedComponentOfOne G :=
      hU_eq_cc ▸ ⟨t, rfl⟩
    have hq_Δ : QuotientGroup.mk ((1 : T), q) ∈ Δ := ⟨q, rfl⟩
    have hmul_eq : (QuotientGroup.mk (t, (1 : Q)) : G) * QuotientGroup.mk ((1 : T), q) =
        QuotientGroup.mk (t, q) := by
      change QuotientGroup.mk' N₀ (t, 1) * QuotientGroup.mk' N₀ (1, q) = QuotientGroup.mk' N₀ (t, q)
      rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]
    rw [← hmul_eq]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ht_cc) (Subgroup.mem_sup_right hq_Δ))
  let N : Subgroup (Subgroup.connectedComponentOfOne G × Δ) := φProd.toMonoidHom.ker
  have hN_norm : N.Normal := inferInstance
  have _ : Finite N := finite_ker_fcProductMulHom Δ
  let e : ((Subgroup.connectedComponentOfOne G × Δ) ⧸ N) ≃ₜ* G :=
    φProd.quotientKerEquivOfSurjective hsurj
  let u₀ : Subgroup.connectedComponentOfOne G := ⟨ιT t₀, hU_eq_cc ▸ ⟨t₀, rfl⟩⟩
  let δ₀ : Δ := ⟨ιQ q₀, ⟨q₀, rfl⟩⟩
  have hn₀ : (u₀, δ₀) ∈ N := by
    rw [mem_ker_fcProductMulHom_iff]
    change (ιT t₀ : G) * ιQ q₀ = 1
    change QuotientGroup.mk' N₀ (t₀, 1) * QuotientGroup.mk' N₀ (1, q₀) = 1
    rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul, QuotientGroup.coe_mk',
      QuotientGroup.eq_one_iff]
    exact Subgroup.mem_zpowers p₀
  have hne₀ : (u₀, δ₀) ≠ 1 := fun h ↦ by
    have hδ : (δ₀ : G) = 1 := congrArg (fun p : _ × Δ ↦ (p.2 : G)) h
    exact hq₀_ne (hιQ_inj (hδ.trans (map_one ιQ).symm))
  let fN : Bool → N := fun b ↦ if b then ⟨(u₀, δ₀), hn₀⟩ else 1
  have hfN_bij : Function.Bijective fN := by
    refine ⟨?_, ?_⟩
    · rintro (_ | _) (_ | _) h
      · rfl
      · exact absurd (congrArg Subtype.val h).symm hne₀
      · exact absurd (congrArg Subtype.val h) hne₀
      · rfl
    · rintro ⟨⟨u, δ⟩, hmem⟩
      have huU : (u : G) ∈ U := hU_eq_cc ▸ u.2
      obtain ⟨t, ht⟩ := huU
      obtain ⟨q, hq⟩ := δ.2
      have hprod1 : (ιT t : G) * ιQ q = 1 := by
        rw [ht, hq]
        exact (mem_ker_fcProductMulHom_iff Δ (u, δ)).mp hmem
      have hN₀_tq : (t, q) ∈ N₀ := by
        rw [← QuotientGroup.eq_one_iff]
        change QuotientGroup.mk' N₀ (t, q) = 1
        rw [show (t, q) = (t, (1 : Q)) * ((1 : T), q) by ext <;> simp, map_mul]
        exact hprod1
      rcases (hN₀_mem _).mp hN₀_tq with h1 | hp
      · refine ⟨false, Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
        · have ht1 : t = 1 := congrArg Prod.fst h1
          rw [← ht, ht1, map_one]; rfl
        · have hq1 : q = 1 := congrArg Prod.snd h1
          rw [← hq, hq1, map_one]; rfl
      · refine ⟨true, Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))⟩
        · have htt₀ : t = t₀ := congrArg Prod.fst hp
          rw [← ht, htt₀]; rfl
        · have hqq₀ : q = q₀ := congrArg Prod.snd hp
          rw [← hq, hqq₀]; rfl
  have hN_card : Nat.card N = 2 := by
    rw [← Nat.card_eq_of_bijective fN hfN_bij, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hQ_card : Nat.card (IrrepClass ℂ Q) = 5 := by
    rw [natCard_irrepClass_eq_natCard_conjClasses Q,
      ← (TauCeti.quaternionClassData 2).numClasses_eq_card_conjClasses,
      TauCeti.numClasses_quaternionClassData_two]
  have hΔ_card : Nat.card (IrrepClass ℂ Δ) = 5 :=
    (natCard_irrepClass_eq_of_continuousMulEquiv φQ).trans hQ_card
  have hball_card : (connectedTorusProdIrrepBall (Δ := Δ) eT 0).card = 5 := by
    rw [card_connectedTorusProdIrrepBall, hΔ_card, mul_zero, zero_add, pow_one, mul_one]
  refine ⟨G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Δ, inferInstance, N, hN_norm, inferInstance, e, 1, eT, hG_lie, hN_card,
    hball_card, ?_⟩
  rw [hball_card, hN_card]
  omega

end Section4ProofErratumCounterexample

end Papers.arxiv_2410_12282
