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

public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.MeasureTheory.Group.Circle
public import Papers.arxiv_2410_12282.Defs

import PaperLib.RepresentationTheory.Compact.BurnsideBrauer.Embedding
import TauCeti.Analysis.Matrix.UnitaryGroup.Torus
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Block
import TauCeti.MeasureTheory.Group.Conjugation
import TauCeti.Topology.Instances.Matrix

/-!
# Commutator Fiber Vanishing on Connected Non-Abelian Compact Lie Groups

Formalization of the first half of Section 3 (Lemma 3.1, Proposition 3.2, Remark 3.3,
Proposition 3.4, and Proposition 3.5) of Garge and Sharma (`arXiv:2410.12282`):
1. Second-countability of compact Hausdorff finite-dimensional charted spaces and Haar-measure
   conjugation invariance of the commutator probability `commutatorProb`.
2. Infinite-index and Haar-null criteria for proper closed subgroups of connected compact groups.
3. Vanishing `commutatorProb G g = 0` for non-central elements `g` of arbitrary connected compact
   Hausdorff topological groups (without assuming second-countability), contrasted with the
   disconnected counterexample `Circle × H` for finite non-abelian discrete `H` (instantiated on
   `Equiv.Perm (Fin 3)`).
4. Path-connectedness of `Matrix.specialUnitaryGroup (Fin n) ℂ` for every `n : ℕ`.
5. General Tonelli vanishing `commutatorProb G g = 0` for all elements `g` of a second-countable
   connected compact Hausdorff non-abelian topological group, yielding vanishing on `SU(n)` for
   `2 ≤ n` (with sharpness at `n = 1`) and on every connected compact non-abelian
   finite-dimensional real Lie group.

## Main declarations

* `Papers.«arxiv-2410.12282».secondCountableTopology_of_compact_chartedSpace`: compact
  finite-dimensional real charted spaces are second-countable.
* `Papers.«arxiv-2410.12282».measurePreserving_conj_haarProb`,
  `Papers.«arxiv-2410.12282».commutatorProb_conj`,
  `Papers.«arxiv-2410.12282».commutatorProb_eq_of_isConj`: conjugation invariance of
  `commutatorProb`.
* `Papers.«arxiv-2410.12282».not_finiteIndex_of_isClosed_lt_top`,
  `Papers.«arxiv-2410.12282».measure_subgroup_eq_zero_of_not_finiteIndex`: proper closed
  subgroups of connected compact groups have infinite index and Haar measure zero.
* `Papers.«arxiv-2410.12282».commutatorProb_eq_zero_of_not_mem_center`: vanishing on non-central
  elements of connected compact Hausdorff groups.
* `Papers.«arxiv-2410.12282».finite_conjugatesOf_circle_prod_perm3`,
  `Papers.«arxiv-2410.12282».center_circle_prod_perm3_ne_top`,
  `Papers.«arxiv-2410.12282».exists_not_mem_center_commutatorProb_pos_circle_prod`,
  `Papers.«arxiv-2410.12282».comm_swap_not_mem_center_perm3`:
  disconnected counterexample `Circle × H` (`H = Equiv.Perm (Fin 3)`).
* `Papers.«arxiv-2410.12282».pathConnectedSpace_specialUnitaryGroup`,
  `Papers.«arxiv-2410.12282».connectedSpace_specialUnitaryGroup`: path-connectedness and
  connectedness of `SU(n)`.
* `Papers.«arxiv-2410.12282».commutatorProb_eq_zero_of_connected_nonabelian`: general Tonelli
  vanishing for second-countable connected compact Hausdorff non-abelian groups.
* `Papers.«arxiv-2410.12282».center_specialUnitaryGroup_ne_top`,
  `Papers.«arxiv-2410.12282».commutatorProb_specialUnitaryGroup_eq_zero`,
  `Papers.«arxiv-2410.12282».commutatorProb_specialUnitaryGroup_one`,
  `Papers.«arxiv-2410.12282».exists_commutator_eq_one_not_scalar_specialUnitaryGroup`,
  `Papers.«arxiv-2410.12282».exists_infinite_spectrum_commutator_eq_neg_one_su4`:
  non-abelianness, vanishing on `SU(n)` for `2 ≤ n`, sharpness at `n = 1`, and witnesses
  refuting both branches of the Proposition 3.4 proof.
* `Papers.«arxiv-2410.12282».commutatorProb_eq_zero_of_nonabelian_lie`: vanishing on connected
  compact non-abelian finite-dimensional real Lie groups.

## Source correspondence

* `main.tex` (`arXiv:2410.12282`):
  * Section 3, Lemma 3.1 (`lines 192–202`): `commutatorProb_conj`, `commutatorProb_eq_of_isConj`.
  * Section 3, Proposition 3.2 (`lines 207–221`, `\label{PropNonCent}`):
    `commutatorProb_eq_zero_of_not_mem_center`.
  * Section 3, Remark 3.3 (`lines 223–230`): `finite_conjugatesOf_circle_prod_perm3`,
    `center_circle_prod_perm3_ne_top`, `exists_not_mem_center_commutatorProb_pos_circle_prod`,
    `comm_swap_not_mem_center_perm3`.
  * Section 3, Proposition 3.4 (`lines 234–253`): `commutatorProb_specialUnitaryGroup_eq_zero`,
    `commutatorProb_specialUnitaryGroup_one`,
    `exists_commutator_eq_one_not_scalar_specialUnitaryGroup`,
    `exists_infinite_spectrum_commutator_eq_neg_one_su4`.
  * Section 3, Proposition 3.5 (`lines 255–273`): `commutatorProb_eq_zero_of_nonabelian_lie`.

-/

public section

namespace Papers.arxiv_2410_12282

open Function MeasureTheory TauCeti
open scoped Pointwise commutatorElement

section TopologicalPreliminaries

/-- A compact space modeled as a `ChartedSpace` over a finite-dimensional real normed space has a
second-countable topology. -/
theorem secondCountableTopology_of_compact_chartedSpace {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (G : Type*) [TopologicalSpace G] [CompactSpace G] [ChartedSpace E G] :
    SecondCountableTopology G := by
  have _ : ProperSpace E := FiniteDimensional.proper ℝ E
  exact ChartedSpace.secondCountable_of_sigmaCompact E G

/-- Any proper closed subgroup of a connected topological group has infinite index. -/
theorem not_finiteIndex_of_isClosed_lt_top {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [ConnectedSpace G] {H : Subgroup G}
    (hclosed : IsClosed (H : Set G)) (hlt : H < ⊤) : ¬ H.FiniteIndex := by
  intro hfin
  have huniv : (H : Set G) = Set.univ :=
    IsClopen.eq_univ ⟨hclosed, H.isOpen_of_isClosed_of_finiteIndex hclosed⟩ ⟨1, H.one_mem⟩
  exact hlt.ne (Subgroup.coe_eq_univ.mp huniv)

/-- A measurable subgroup of infinite index in a compact topological group has normalized Haar
measure zero. -/
theorem measure_subgroup_eq_zero_of_not_finiteIndex {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {H : Subgroup G} (hHm : MeasurableSet (H : Set G)) (hinf : ¬ H.FiniteIndex) :
    haarProb G (H : Set G) = 0 := by
  have _ : Infinite (G ⧸ H) :=
    not_finite_iff_infinite.mp fun _ ↦ hinf H.finiteIndex_of_finite_quotient
  let e := Infinite.natEmbedding (G ⧸ H)
  choose f hf using fun n : ℕ ↦ QuotientGroup.mk_surjective (e n)
  have hcoset : ∀ a : G, a • (H : Set G) = (fun y : G ↦ a⁻¹ * y) ⁻¹' (H : Set G) := fun a ↦ by
    ext y
    simp [Set.mem_smul_set_iff_inv_smul_mem]
  have hdisj : Pairwise (Disjoint on fun n : ℕ ↦ f n • (H : Set G)) := by
    intro m n hmn
    rw [Function.onFun, Set.disjoint_left]
    intro x hxm hxn
    rw [hcoset, Set.mem_preimage, SetLike.mem_coe] at hxm hxn
    have hq : (QuotientGroup.mk (f m) : G ⧸ H) = QuotientGroup.mk (f n) := by
      rw [QuotientGroup.eq]
      simpa [mul_assoc] using H.mul_mem hxm (H.inv_mem hxn)
    exact hmn (e.injective (hf m ▸ hf n ▸ hq))
  have hmeas : ∀ n : ℕ, MeasurableSet (f n • (H : Set G)) := fun n ↦ by
    rw [hcoset]
    exact hHm.preimage (measurable_const_mul (f n)⁻¹)
  have hmeas_eq : ∀ n : ℕ, haarProb G (f n • (H : Set G)) = haarProb G (H : Set G) := fun n ↦ by
    rw [hcoset]
    exact (measurePreserving_mul_left (haarProb G) (f n)⁻¹).measure_preimage
      hHm.nullMeasurableSet
  have hsum_le : (∑' _ : ℕ, haarProb G (H : Set G)) ≤ 1 := by
    calc (∑' _ : ℕ, haarProb G (H : Set G))
        = ∑' n : ℕ, haarProb G (f n • (H : Set G)) := tsum_congr fun n ↦ (hmeas_eq n).symm
      _ = haarProb G (⋃ n : ℕ, f n • (H : Set G)) := (measure_iUnion hdisj hmeas).symm
      _ ≤ haarProb G Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  by_contra hne
  rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at hsum_le
  exact absurd hsum_le (by simp)

private lemma measure_subgroup_eq_zero_of_isClosed_lt_top {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [ConnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}
    (hclosed : IsClosed (H : Set G)) (hlt : H < ⊤) :
    haarProb G (H : Set G) = 0 :=
  measure_subgroup_eq_zero_of_not_finiteIndex hclosed.measurableSet
    (not_finiteIndex_of_isClosed_lt_top hclosed hlt)

end TopologicalPreliminaries

section ConjugationAndNonCentralVanishing

/-- Simultaneous conjugation `(x, y) ↦ (a * x * a⁻¹, a * y * a⁻¹)` preserves the product
normalized Haar measure `(haarProb G).prod (haarProb G)` on any compact topological group `G`. -/
theorem measurePreserving_conj_haarProb {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (a : G) :
    MeasurePreserving (fun p : G × G ↦ (a * p.1 * a⁻¹, a * p.2 * a⁻¹))
      ((haarProb G).prod (haarProb G)) ((haarProb G).prod (haarProb G)) :=
  (measurePreserving_conj (haarProb G) a).prod (measurePreserving_conj (haarProb G) a)

private def conjProdMeasurableEquiv {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (a : G) : G × G ≃ᵐ G × G where
  toFun p := (a * p.1 * a⁻¹, a * p.2 * a⁻¹)
  invFun p := (a⁻¹ * p.1 * a, a⁻¹ * p.2 * a)
  left_inv _ := Prod.ext (by group) (by group)
  right_inv _ := Prod.ext (by group) (by group)
  measurable_toFun :=
    ((measurable_fst.const_mul a).mul_const a⁻¹).prodMk
      ((measurable_snd.const_mul a).mul_const a⁻¹)
  measurable_invFun :=
    ((measurable_fst.const_mul a⁻¹).mul_const a).prodMk
      ((measurable_snd.const_mul a⁻¹).mul_const a)

/-- On any compact topological group `G`, conjugation leaves the commutator probability
invariant: `commutatorProb G (a * g * a⁻¹) = commutatorProb G g`. -/
theorem commutatorProb_conj {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (a g : G) :
    commutatorProb G (a * g * a⁻¹) = commutatorProb G g := by
  have hpre :
      conjProdMeasurableEquiv a ⁻¹' commutatorFiber G (a * g * a⁻¹) = commutatorFiber G g := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, mem_commutatorFiber_iff, conjProdMeasurableEquiv,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    have hcomm : ⁅a * x * a⁻¹, a * y * a⁻¹⁆ = a * ⁅x, y⁆ * a⁻¹ := by
      simp only [commutatorElement_def]
      group
    rw [hcomm]
    exact ⟨fun h ↦ by simpa [mul_assoc] using congrArg (fun z ↦ a⁻¹ * z * a) h,
      fun h ↦ by rw [h]⟩
  have hmp :
      MeasurePreserving (conjProdMeasurableEquiv a)
        ((haarProb G).prod (haarProb G)) ((haarProb G).prod (haarProb G)) :=
    measurePreserving_conj_haarProb a
  rw [commutatorProb_def, commutatorProb_def, Measure.real, Measure.real, ← hpre,
    hmp.measure_preimage_equiv]

/-- Conjugate elements of a compact topological group have equal commutator probability. -/
theorem commutatorProb_eq_of_isConj {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {g h : G} (hgh : IsConj g h) :
    commutatorProb G h = commutatorProb G g := by
  obtain ⟨a, rfl⟩ := isConj_iff.mp hgh
  exact commutatorProb_conj a g

/-- If `G` is a connected compact Hausdorff topological group and `g ∉ Subgroup.center G`, then
`commutatorProb G g = 0` (without any second-countability hypothesis on `G`). -/
theorem commutatorProb_eq_zero_of_not_mem_center {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ConnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {g : G} (hg : g ∉ Subgroup.center G) :
    commutatorProb G g = 0 := by
  obtain ⟨y, hy⟩ : ∃ y : G, ⁅g, y⁆ ≠ 1 := by
    rw [Subgroup.mem_center_iff] at hg
    push Not at hg
    obtain ⟨y, hy⟩ := hg
    exact ⟨y, fun h1 ↦ hy (commutatorElement_eq_one_iff_mul_comm.mp h1).symm⟩
  have hinj := TauCeti.irrepDualEval_injective (G := G)
  have heval_ne : irrepDualEval G ⁅g, y⁆ ≠ 1 := fun h1 ↦
    hy (hinj (h1.trans (map_one (irrepDualEval G)).symm))
  obtain ⟨i, hi⟩ : ∃ i : IrrepClass ℂ G, irrepDualEval G ⁅g, y⁆ i ≠ 1 := by
    by_contra hall
    push Not at hall
    exact heval_ne (funext hall)
  let d : ℕ := (IrrepClass.model i).dim
  let ρ : G →* Matrix.unitaryGroup (Fin d) ℂ :=
    (ContRepresentation.toUnitaryMatrixHom (IrrepClass.model i).rep
      (IrrepClass.model i).continuous_rep (IrrepClass.model i).isUnitary).toMonoidHom
  have hρ_cont : Continuous ρ :=
    (ContRepresentation.toUnitaryMatrixHom (IrrepClass.model i).rep
      (IrrepClass.model i).continuous_rep (IrrepClass.model i).isUnitary).continuous
  have hρ_comm_ne : ⁅ρ g, ρ y⁆ ≠ 1 := by
    have hmap : ρ ⁅g, y⁆ = ⁅ρ g, ρ y⁆ := by simp only [commutatorElement_def, map_mul, map_inv]
    rw [irrepDualEval_apply] at hi
    change ρ ⁅g, y⁆ ≠ 1 at hi
    rwa [← hmap]
  let K : Subgroup (Matrix.unitaryGroup (Fin d) ℂ) := ρ.range
  have hK_conn : IsConnected (K : Set (Matrix.unitaryGroup (Fin d) ℂ)) :=
    isConnected_range hρ_cont
  have _ : ConnectedSpace K := isConnected_iff_connectedSpace.mp hK_conn
  let gK : K := ⟨ρ g, g, rfl⟩
  let yK : K := ⟨ρ y, y, rfl⟩
  let H : Subgroup K := Subgroup.centralizer ({gK} : Set K)
  have hH_closed : IsClosed (H : Set K) := Set.isClosed_centralizer ({gK} : Set K)
  have hH_lt : H < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hyK : yK ∈ H := htop ▸ Subgroup.mem_top yK
    have hcommU : ρ g * ρ y = ρ y * ρ g :=
      congrArg Subtype.val (Subgroup.mem_centralizer_iff.mp hyK gK rfl)
    exact hρ_comm_ne (commutatorElement_eq_one_iff_mul_comm.mpr hcommU)
  have hH_inf : ¬ H.FiniteIndex := not_finiteIndex_of_isClosed_lt_top hH_closed hH_lt
  have _ : Infinite (K ⧸ H) :=
    not_finite_iff_infinite.mp fun _ ↦ hH_inf H.finiteIndex_of_finite_quotient
  let emb := Infinite.natEmbedding (K ⧸ H)
  choose k hk using fun n : ℕ ↦ QuotientGroup.mk_surjective (emb n)
  choose a ha using fun n : ℕ ↦ (k n).2
  let u : ℕ → Matrix.unitaryGroup (Fin d) ℂ := fun n ↦ ρ (a n * g * (a n)⁻¹)
  have hu_inj : Function.Injective u := by
    intro m n hmn
    have hkmn : (k m : K) * gK * (k m)⁻¹ = (k n : K) * gK * (k n)⁻¹ := by
      apply Subtype.ext
      simpa only [u, map_mul, map_inv, Subgroup.coe_mul, InvMemClass.coe_inv, ha m, ha n,
        gK] using hmn
    have hmem : (k n)⁻¹ * k m ∈ H := by
      rw [Subgroup.mem_centralizer_iff]
      rintro z rfl
      have hk' := congrArg (fun x : K ↦ (k n)⁻¹ * x * k m) hkmn
      simpa only [mul_assoc, inv_mul_cancel, one_mul, mul_one, inv_mul_cancel_left] using hk'.symm
    exact (emb.injective (hk n ▸ hk m ▸ QuotientGroup.eq.mpr hmem)).symm
  have _ : SecondCountableTopology (Matrix.unitaryGroup (Fin d) ℂ) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  let S : Matrix.unitaryGroup (Fin d) ℂ → Set (G × G) :=
    fun v ↦ (Prod.map ρ ρ) ⁻¹' commutatorFiber (Matrix.unitaryGroup (Fin d) ℂ) v
  have hS_meas : ∀ v : Matrix.unitaryGroup (Fin d) ℂ, MeasurableSet (S v) := fun v ↦
    (measurableSet_commutatorFiber v).preimage (hρ_cont.measurable.prodMap hρ_cont.measurable)
  have hS_disj : Pairwise (Disjoint on fun n : ℕ ↦ S (u n)) := fun m n hmn ↦
    (pairwiseDisjoint_commutatorFiber (G := Matrix.unitaryGroup (Fin d) ℂ)
      (hu_inj.ne hmn)).preimage (Prod.map ρ ρ)
  have hS_eq : ∀ n : ℕ,
      ((haarProb G).prod (haarProb G)) (S (u n)) =
        ((haarProb G).prod (haarProb G)) (S (ρ g)) := fun n ↦ by
    have hpre : conjProdMeasurableEquiv (a n) ⁻¹' S (u n) = S (ρ g) := by
      ext ⟨x, y⟩
      simp only [S, u, Set.mem_preimage, Prod.map, mem_commutatorFiber_iff,
        conjProdMeasurableEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, map_mul, map_inv]
      have hcomm : ⁅ρ (a n) * ρ x * (ρ (a n))⁻¹, ρ (a n) * ρ y * (ρ (a n))⁻¹⁆ =
          ρ (a n) * ⁅ρ x, ρ y⁆ * (ρ (a n))⁻¹ := by
        simp only [commutatorElement_def]
        group
      rw [hcomm]
      exact ⟨fun h ↦ by simpa [mul_assoc] using congrArg (fun z ↦ (ρ (a n))⁻¹ * z * ρ (a n)) h,
        fun h ↦ by rw [h]⟩
    have hmp :
        MeasurePreserving (conjProdMeasurableEquiv (a n))
          ((haarProb G).prod (haarProb G)) ((haarProb G).prod (haarProb G)) :=
      measurePreserving_conj_haarProb (a n)
    rw [← hpre, hmp.measure_preimage_equiv]
  have hsum_le : (∑' _ : ℕ, ((haarProb G).prod (haarProb G)) (S (ρ g))) ≤ 1 := by
    calc (∑' _ : ℕ, ((haarProb G).prod (haarProb G)) (S (ρ g)))
        = ∑' n : ℕ, ((haarProb G).prod (haarProb G)) (S (u n)) :=
            tsum_congr fun n ↦ (hS_eq n).symm
      _ = ((haarProb G).prod (haarProb G)) (⋃ n : ℕ, S (u n)) :=
            (measure_iUnion hS_disj fun n ↦ hS_meas (u n)).symm
      _ ≤ ((haarProb G).prod (haarProb G)) Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hS_zero : ((haarProb G).prod (haarProb G)) (S (ρ g)) = 0 := by
    by_contra hne
    rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at hsum_le
    exact absurd hsum_le (by simp)
  have hsub : commutatorFiber G g ⊆ S (ρ g) := by
    rintro ⟨x, y⟩ hp
    simp only [S, Set.mem_preimage, Prod.map, mem_commutatorFiber_iff]
    rw [mem_commutatorFiber_iff] at hp
    have hmap : ⁅ρ x, ρ y⁆ = ρ ⁅x, y⁆ := by simp only [commutatorElement_def, map_mul, map_inv]
    rw [hmap, hp]
  rw [commutatorProb_def, Measure.real, measure_mono_null hsub hS_zero, ENNReal.toReal_zero]

/-- Every element of `Circle × Equiv.Perm (Fin 3)` has a finite conjugacy class. -/
theorem finite_conjugatesOf_circle_prod_perm3 (x : Circle × Equiv.Perm (Fin 3)) :
    (conjugatesOf x).Finite := by
  have hsub :
      conjugatesOf x ⊆ ({x.1} : Set Circle) ×ˢ (Set.univ : Set (Equiv.Perm (Fin 3))) := by
    rintro y hy
    obtain ⟨c, rfl⟩ := isConj_iff.mp hy
    simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true, Prod.fst_mul,
      Prod.fst_inv]
    rw [mul_comm c.1 x.1, mul_inv_cancel_right]
  exact ((Set.finite_singleton x.1).prod Set.finite_univ).subset hsub

/-- The group `Circle × Equiv.Perm (Fin 3)` is non-abelian. -/
theorem center_circle_prod_perm3_ne_top :
    Subgroup.center (Circle × Equiv.Perm (Fin 3)) ≠ ⊤ := by
  intro htop
  let a : Circle × Equiv.Perm (Fin 3) := (1, Equiv.swap 0 1)
  let b : Circle × Equiv.Perm (Fin 3) := (1, Equiv.swap 1 2)
  have ha : a ∈ Subgroup.center (Circle × Equiv.Perm (Fin 3)) := htop ▸ Subgroup.mem_top a
  have h0 := congrArg (fun p : Circle × Equiv.Perm (Fin 3) ↦ p.2 0)
    (Subgroup.mem_center_iff.mp ha b)
  exact absurd h0 (by decide)

/-- For any finite discrete group `H` containing an element `h ∉ Subgroup.center H` that is a
commutator in `H` (for example `H = Equiv.Perm (Fin 3)` with `h = ⁅swap 0 1, swap 1 2⁆`), the
compact Hausdorff group `Circle × H` is disconnected, every element has a finite conjugacy class,
and `(1, h)` is a non-central element with `0 < commutatorProb (Circle × H) (1, h)`. -/
theorem exists_not_mem_center_commutatorProb_pos_circle_prod {H : Type*} [Group H] [Finite H]
    [TopologicalSpace H] [DiscreteTopology H] [MeasurableSpace H] [BorelSpace H]
    {σ τ : H} (hnot : ⁅σ, τ⁆ ∉ Subgroup.center H) :
    ¬ ConnectedSpace (Circle × H) ∧
      (∀ x : Circle × H, (conjugatesOf x).Finite) ∧
      (1, ⁅σ, τ⁆) ∉ Subgroup.center (Circle × H) ∧
      0 < commutatorProb (Circle × H) (1, ⁅σ, τ⁆) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _
    have _ : ConnectedSpace H :=
      (Prod.snd_surjective (α := Circle) (β := H)).connectedSpace continuous_snd
    have huniv : ({(1 : H)} : Set H) = Set.univ :=
      IsClopen.eq_univ ⟨isClosed_discrete _, isOpen_discrete _⟩ ⟨1, rfl⟩
    have hmem : ⁅σ, τ⁆ ∈ ({(1 : H)} : Set H) := huniv ▸ Set.mem_univ _
    rw [Set.mem_singleton_iff] at hmem
    exact hnot (hmem ▸ Subgroup.one_mem _)
  · intro x
    have hsub : conjugatesOf x ⊆ ({x.1} : Set Circle) ×ˢ (Set.univ : Set H) := by
      rintro y hy
      obtain ⟨c, rfl⟩ := isConj_iff.mp hy
      simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true, Prod.fst_mul,
        Prod.fst_inv]
      rw [mul_comm c.1 x.1, mul_inv_cancel_right]
    exact ((Set.finite_singleton x.1).prod Set.finite_univ).subset hsub
  · intro hmem
    apply hnot
    rw [Subgroup.mem_center_iff]
    intro k
    exact congrArg Prod.snd (Subgroup.mem_center_iff.mp hmem (1, k))
  · let U : Set (Circle × H) := Set.univ ×ˢ {σ}
    let V : Set (Circle × H) := Set.univ ×ˢ {τ}
    have hU_pos : 0 < (haarProb (Circle × H)).real U :=
      ENNReal.toReal_pos ((isOpen_univ.prod (isOpen_discrete {σ})).measure_pos _
        ⟨(1, σ), Set.mem_univ _, rfl⟩).ne' (measure_ne_top _ _)
    have hV_pos : 0 < (haarProb (Circle × H)).real V :=
      ENNReal.toReal_pos ((isOpen_univ.prod (isOpen_discrete {τ})).measure_pos _
        ⟨(1, τ), Set.mem_univ _, rfl⟩).ne' (measure_ne_top _ _)
    have hsub : U ×ˢ V ⊆ commutatorFiber (Circle × H) (1, ⁅σ, τ⁆) := by
      rintro ⟨⟨z, σ'⟩, ⟨w, τ'⟩⟩ ⟨⟨_, hσ'⟩, ⟨_, hτ'⟩⟩
      simp only [Set.mem_singleton_iff] at hσ' hτ'
      subst hσ' hτ'
      simp only [mem_commutatorFiber_iff]
      ext <;> simp [commutatorElement_def]
    rw [commutatorProb_def]
    calc 0 < (haarProb (Circle × H)).real U * (haarProb (Circle × H)).real V :=
            mul_pos hU_pos hV_pos
      _ = ((haarProb (Circle × H)).prod (haarProb (Circle × H))).real (U ×ˢ V) :=
            (measureReal_prod_prod U V).symm
      _ ≤ ((haarProb (Circle × H)).prod (haarProb (Circle × H))).real
            (commutatorFiber (Circle × H) (1, ⁅σ, τ⁆)) := measureReal_mono hsub

/-- The commutator `⁅Equiv.swap 0 1, Equiv.swap 1 2⁆` is non-central in `Equiv.Perm (Fin 3)`,
providing a concrete witness for `exists_not_mem_center_commutatorProb_pos_circle_prod`. -/
theorem comm_swap_not_mem_center_perm3 :
    ⁅Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2⁆ ∉
      Subgroup.center (Equiv.Perm (Fin 3)) := by
  intro hg
  have hcomm := Subgroup.mem_center_iff.mp hg (Equiv.swap 0 1)
  have h0 := congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) hcomm
  exact absurd h0 (by decide)

end ConjugationAndNonCentralVanishing

section ConnectedNonabelianVanishing

/-- For any compact connected Hausdorff second-countable topological group `G` that is
non-abelian (`Subgroup.center G ≠ ⊤`), every element `g : G` has commutator probability zero:
`commutatorProb G g = 0`. -/
theorem commutatorProb_eq_zero_of_connected_nonabelian {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [ConnectedSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hne : Subgroup.center G ≠ ⊤) (g : G) :
    commutatorProb G g = 0 := by
  have hZ_closed : IsClosed (Subgroup.center G : Set G) := by
    have heq : (Subgroup.center G : Set G) = ⋂ y : G, {x : G | y * x = x * y} := by
      ext x
      simp [Subgroup.mem_center_iff]
    rw [heq]
    exact isClosed_iInter fun y ↦ isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const)
  have hZ_zero : haarProb G (Subgroup.center G : Set G) = 0 :=
    measure_subgroup_eq_zero_of_isClosed_lt_top hZ_closed (lt_top_iff_ne_top.mpr hne)
  have hae_not_mem : ∀ᵐ a ∂(haarProb G), a ∉ Subgroup.center G := by
    rw [ae_iff]
    simpa [SetLike.mem_coe] using hZ_zero
  have hae_slice : ∀ᵐ a ∂(haarProb G),
      haarProb G (Prod.mk a ⁻¹' commutatorFiber G g) = 0 := by
    filter_upwards [hae_not_mem] with a ha
    have hpre : Prod.mk a ⁻¹' commutatorFiber G g = commutatorSlice G g a := by
      ext y
      simp
    rw [hpre]
    by_cases hempty : (commutatorSlice G g a).Nonempty
    · obtain ⟨y₀, hy₀⟩ := hempty
      let H : Subgroup G := Subgroup.centralizer ({a} : Set G)
      have hH_closed : IsClosed (H : Set G) := Set.isClosed_centralizer ({a} : Set G)
      have hH_lt : H < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        exact ha (Subgroup.mem_center_iff.mpr fun z ↦
          (Subgroup.mem_centralizer_iff.mp (htop ▸ Subgroup.mem_top z) a rfl).symm)
      have hH_zero : haarProb G (H : Set G) = 0 :=
        measure_subgroup_eq_zero_of_isClosed_lt_top hH_closed hH_lt
      have hslice_eq : commutatorSlice G g a = y₀ • (H : Set G) := by
        ext y
        simp only [mem_commutatorSlice_iff, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul,
          SetLike.mem_coe, H, Subgroup.mem_centralizer_iff, Set.mem_singleton_iff]
        rw [mem_commutatorSlice_iff] at hy₀
        constructor
        · intro hy b hb
          rw [hb]
          have h1 : ⁅a, y⁆ = ⁅a, y₀⁆ := hy.trans hy₀.symm
          simp only [commutatorElement_def] at h1
          have h3 : (y₀⁻¹ * y) * a⁻¹ * (y⁻¹ * y₀) = a⁻¹ := by
            simpa [mul_assoc] using congrArg (fun x ↦ (a * y₀)⁻¹ * x * y₀) h1
          simpa [mul_assoc] using congrArg (fun x ↦ a * x * (y₀⁻¹ * y) * a) h3
        · intro h
          have ha' : a * (y₀⁻¹ * y) = (y₀⁻¹ * y) * a := h a rfl
          have ha'' : (y₀⁻¹ * y) * a⁻¹ = a⁻¹ * (y₀⁻¹ * y) := by
            simpa [mul_assoc] using congrArg (fun x ↦ a⁻¹ * x * a⁻¹) ha'
          calc ⁅a, y⁆ = a * y₀ * (y₀⁻¹ * y) * a⁻¹ * (y₀⁻¹ * y)⁻¹ * y₀⁻¹ := by group
            _ = a * y₀ * (a⁻¹ * (y₀⁻¹ * y)) * (y₀⁻¹ * y)⁻¹ * y₀⁻¹ := by
                rw [mul_assoc (a * y₀), ha'']
            _ = ⁅a, y₀⁆ := by simp only [commutatorElement_def]; group
            _ = g := hy₀
      have hcoset : y₀ • (H : Set G) = (fun y : G ↦ y₀⁻¹ * y) ⁻¹' (H : Set G) := by
        ext y
        simp [Set.mem_smul_set_iff_inv_smul_mem]
      rw [hslice_eq, hcoset, measure_preimage_mul, hH_zero]
    · rw [Set.not_nonempty_iff_eq_empty.mp hempty, measure_empty]
  have hmeas0 : ((haarProb G).prod (haarProb G)) (commutatorFiber G g) = 0 := by
    rw [Measure.prod_apply (measurableSet_commutatorFiber g)]
    exact lintegral_eq_zero_of_ae_eq_zero hae_slice
  rw [commutatorProb_def, Measure.real, hmeas0, ENNReal.toReal_zero]

private lemma coe_circle_exp_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (Circle.exp (∑ i ∈ s, f i) : ℂ) = ∏ i ∈ s, (Circle.exp (f i) : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.prod_insert has, Circle.exp_add, Circle.coe_mul, ih]

/-- For every `n : ℕ`, the special unitary group `Matrix.specialUnitaryGroup (Fin n) ℂ` is
path-connected. -/
theorem pathConnectedSpace_specialUnitaryGroup (n : ℕ) :
    PathConnectedSpace (Matrix.specialUnitaryGroup (Fin n) ℂ) := by
  cases n with
  | zero =>
    have hsub : Subsingleton (Matrix.specialUnitaryGroup (Fin 0) ℂ) :=
      ⟨fun A B ↦ Subtype.ext (Matrix.ext fun i _ ↦ Fin.elim0 i)⟩
    exact { nonempty := ⟨1⟩, joined := fun A B ↦ by rw [hsub.elim A B] }
  | succ m =>
    have hjoined1 : ∀ g : Matrix.specialUnitaryGroup (Fin (m + 1)) ℂ, Joined g 1 := fun g ↦ by
      let gU : Matrix.unitaryGroup (Fin (m + 1)) ℂ :=
        ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩
      obtain ⟨z, hz⟩ := TauCeti.exists_isConj_unitaryTorusHom gU
      obtain ⟨u, hu⟩ := isConj_iff.mp hz
      have hu_inv : ((u⁻¹ : Matrix.unitaryGroup (Fin (m + 1)) ℂ) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det *
          (u : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det = 1 := by
        rw [← Matrix.det_mul, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one,
          Matrix.det_one]
      have hdet_z : (∏ i : Fin (m + 1), (z i : ℂ)) = 1 := by
        have hdet_mul := congrArg Matrix.det (congrArg Subtype.val hu)
        have hg_det : (gU : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det = 1 :=
          (Matrix.mem_specialUnitaryGroup_iff.mp g.2).2
        simp only [Submonoid.coe_mul, Matrix.det_mul, hg_det, mul_one,
          TauCeti.coe_unitaryTorusHom, Matrix.det_diagonal] at hdet_mul
        rw [mul_comm (u : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det] at hdet_mul
        exact hdet_mul.symm.trans hu_inv
      choose θ₀ hθ₀ using fun i : Fin (m + 1) ↦ Circle.exp_surjective (z i)
      have hexp_sum : Circle.exp (∑ i : Fin (m + 1), θ₀ i) = 1 := by
        apply Circle.ext
        rw [Circle.coe_one, coe_circle_exp_sum]
        simpa [hθ₀] using hdet_z
      obtain ⟨k, hk⟩ := Circle.exp_eq_one.mp hexp_sum
      let θ : Fin (m + 1) → ℝ := Function.update θ₀ 0 (θ₀ 0 - (k : ℝ) * (2 * Real.pi))
      have hθ_exp : ∀ i : Fin (m + 1), Circle.exp (θ i) = z i := fun i ↦ by
        by_cases hi : i = 0
        · subst hi
          simp only [θ, Function.update_self, sub_eq_add_neg, Circle.exp_add, Circle.exp_neg,
            Circle.exp_int_mul_two_pi, inv_one, mul_one, hθ₀]
        · simp only [θ, Function.update_of_ne hi, hθ₀]
      have hθ_sum : ∑ i : Fin (m + 1), θ i = 0 := by
        rw [Fin.sum_univ_succ]
        have htail : ∑ i : Fin m, θ i.succ = ∑ i : Fin m, θ₀ i.succ :=
          Finset.sum_congr rfl fun i _ ↦ by simp [θ]
        rw [htail]
        simp only [θ, Function.update_self]
        have hsum0 : θ₀ 0 + ∑ i : Fin m, θ₀ i.succ = (k : ℝ) * (2 * Real.pi) := by
          rwa [← Fin.sum_univ_succ]
        linarith
      let D : ℝ → Matrix.unitaryGroup (Fin (m + 1)) ℂ := fun t ↦
        TauCeti.unitaryTorusHom (Fin (m + 1)) (fun i ↦ Circle.exp ((1 - t) * θ i))
      have hD_cont : Continuous D :=
        TauCeti.continuous_unitaryTorusHom.comp
          (continuous_pi fun _ ↦ Circle.exp.continuous.comp
            ((continuous_const.sub continuous_id).mul continuous_const))
      let γU : ℝ → Matrix.unitaryGroup (Fin (m + 1)) ℂ := fun t ↦ u⁻¹ * D t * u
      have hγU_cont : Continuous γU :=
        (continuous_const.mul hD_cont).mul continuous_const
      have hγU_det : ∀ t : ℝ, (γU t : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det = 1 := fun t ↦ by
        have hdetD : (D t : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ).det = 1 := by
          simp only [D, TauCeti.coe_unitaryTorusHom, Matrix.det_diagonal]
          rw [← coe_circle_exp_sum, ← Finset.mul_sum, hθ_sum, mul_zero, Circle.exp_zero,
            Circle.coe_one]
        simp only [γU, Submonoid.coe_mul, Matrix.det_mul, hdetD, mul_one]
        exact hu_inv
      let γ : C(unitInterval, Matrix.specialUnitaryGroup (Fin (m + 1)) ℂ) :=
        ⟨fun t ↦ ⟨(γU t : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ),
          Matrix.mem_specialUnitaryGroup_iff.mpr ⟨(γU t).2, hγU_det t⟩⟩,
          Continuous.subtype_mk
            (continuous_subtype_val.comp (hγU_cont.comp continuous_subtype_val)) _⟩
      refine ⟨⟨γ, Subtype.ext ?_, Subtype.ext ?_⟩⟩
      · have hD0 : D 0 = TauCeti.unitaryTorusHom (Fin (m + 1)) z := by
          apply Subtype.ext
          simp only [D, sub_zero, one_mul, TauCeti.coe_unitaryTorusHom, hθ_exp]
        have hgU : u⁻¹ * TauCeti.unitaryTorusHom (Fin (m + 1)) z * u = gU := by
          rw [← hu]
          group
        change ((u⁻¹ * D 0 * u : Matrix.unitaryGroup (Fin (m + 1)) ℂ) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) = g.1
        rw [hD0]
        exact congrArg Subtype.val hgU
      · have hD1 : D 1 = 1 := Subtype.ext (by simp [D])
        change ((u⁻¹ * D 1 * u : Matrix.unitaryGroup (Fin (m + 1)) ℂ) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) = 1
        rw [hD1, mul_one, inv_mul_cancel, Submonoid.coe_one]
    exact { nonempty := ⟨1⟩, joined := fun A B ↦ (hjoined1 A).trans (hjoined1 B).symm }

/-- For every `n : ℕ`, `Matrix.specialUnitaryGroup (Fin n) ℂ` is a connected topological space. -/
theorem connectedSpace_specialUnitaryGroup (n : ℕ) :
    ConnectedSpace (Matrix.specialUnitaryGroup (Fin n) ℂ) := by
  have _ := pathConnectedSpace_specialUnitaryGroup n
  infer_instance

/-- For `2 ≤ n`, the special unitary group `Matrix.specialUnitaryGroup (Fin n) ℂ` is
non-abelian. -/
theorem center_specialUnitaryGroup_ne_top {n : ℕ} (hn : 2 ≤ n) :
    Subgroup.center (Matrix.specialUnitaryGroup (Fin n) ℂ) ≠ ⊤ := by
  let e : Fin 2 ⊕ Fin (n - 2) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  let embed : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin n) (Fin n) ℂ :=
    fun M ↦ Matrix.reindex e e (Matrix.fromBlocks M 0 0 1)
  have hembed_mem : ∀ {M : Matrix (Fin 2) (Fin 2) ℂ},
      M ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
        embed M ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := fun {M} hM ↦ by
    rw [Matrix.mem_specialUnitaryGroup_iff] at hM ⊢
    exact ⟨(Matrix.reindex_fromBlocks_zero_zero_mem_unitaryGroup_iff e).mpr ⟨hM.1, one_mem _⟩,
      by simp [embed, hM.2]⟩
  let D₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![Complex.I, -Complex.I]
  let S₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else if i = 0 then 1 else -1
  have hD₂ : D₂ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨Matrix.diagonal_mem_unitary.mpr (Pi.mem_unitary_iff.mpr fun i ↦ ?_),
      by simp [D₂, Matrix.det_diagonal, Fin.prod_univ_two]⟩
    fin_cases i <;> simp [Unitary.mem_iff]
  have hS₂ : S₂ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, by rw [Matrix.det_fin_two]; simp [S₂]⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
  let A : Matrix.specialUnitaryGroup (Fin n) ℂ := ⟨embed D₂, hembed_mem hD₂⟩
  let B : Matrix.specialUnitaryGroup (Fin n) ℂ := ⟨embed S₂, hembed_mem hS₂⟩
  have he0 : e.symm ⟨0, by omega⟩ = Sum.inl 0 := by rw [Equiv.symm_apply_eq]; ext; simp [e]
  have he1 : e.symm ⟨1, by omega⟩ = Sum.inl 1 := by rw [Equiv.symm_apply_eq]; ext; simp [e]
  have hembed_mul : ∀ M N : Matrix (Fin 2) (Fin 2) ℂ, embed (M * N) = embed M * embed N :=
    fun M N ↦ by simp [embed, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  intro htop
  have hcomm : B * A = A * B :=
    Subgroup.mem_center_iff.mp (htop ▸ Subgroup.mem_top A) B
  have hcomm_mat : embed (S₂ * D₂) = embed (D₂ * S₂) := by
    rw [hembed_mul, hembed_mul]
    exact congrArg Subtype.val hcomm
  have hentry := congrFun (congrFun hcomm_mat ⟨0, by omega⟩) ⟨1, by omega⟩
  simp only [embed, Matrix.reindex_apply, Matrix.submatrix_apply, he0, he1,
    Matrix.fromBlocks_apply₁₁, Matrix.mul_apply, Fin.sum_univ_two, D₂, S₂] at hentry
  simp only [Matrix.of_apply, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, zero_ne_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero,
    zero_add, mul_one, mul_neg] at hentry
  have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination -hentry
  exact Complex.I_ne_zero ((mul_eq_zero.mp h2I).resolve_left two_ne_zero)

/-- For `2 ≤ n` and every `g : Matrix.specialUnitaryGroup (Fin n) ℂ` (in particular every central
element), `commutatorProb (Matrix.specialUnitaryGroup (Fin n) ℂ) g = 0`. -/
theorem commutatorProb_specialUnitaryGroup_eq_zero {n : ℕ} (hn : 2 ≤ n)
    (g : Matrix.specialUnitaryGroup (Fin n) ℂ) :
    commutatorProb (Matrix.specialUnitaryGroup (Fin n) ℂ) g = 0 := by
  have _ := connectedSpace_specialUnitaryGroup n
  have _ : SecondCountableTopology (Matrix.specialUnitaryGroup (Fin n) ℂ) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  exact commutatorProb_eq_zero_of_connected_nonabelian (center_specialUnitaryGroup_ne_top hn) g

/-- Since `Matrix.specialUnitaryGroup (Fin 1) ℂ` is a trivial group, the central element `1`
satisfies `commutatorProb (Matrix.specialUnitaryGroup (Fin 1) ℂ) 1 = 1`. -/
theorem commutatorProb_specialUnitaryGroup_one :
    commutatorProb (Matrix.specialUnitaryGroup (Fin 1) ℂ) 1 = 1 := by
  have hsub : Subsingleton (Matrix.specialUnitaryGroup (Fin 1) ℂ) := by
    refine ⟨fun A B ↦ Subtype.ext <| Matrix.ext fun i j ↦ ?_⟩
    fin_cases i
    fin_cases j
    simpa [Matrix.det_fin_one] using
      (Matrix.mem_specialUnitaryGroup_iff.mp A.2).2.trans
        (Matrix.mem_specialUnitaryGroup_iff.mp B.2).2.symm
  have huniv : commutatorFiber (Matrix.specialUnitaryGroup (Fin 1) ℂ) 1 = Set.univ := by
    ext p
    simp only [mem_commutatorFiber_iff, Set.mem_univ, iff_true]
    exact hsub.elim _ _
  rw [commutatorProb_def, huniv, probReal_univ]

/-- Counterexample to the proof step of Proposition 3.4 (`main.tex:252`): for every `2 ≤ n`,
there exist `a, b ∈ SU(n)` with `⁅a, b⁆ = 1` (`ζ = 1`) where `a` is not a scalar matrix. -/
theorem exists_commutator_eq_one_not_scalar_specialUnitaryGroup {n : ℕ} (hn : 2 ≤ n) :
    ∃ a b : Matrix.specialUnitaryGroup (Fin n) ℂ,
      ⁅a, b⁆ = 1 ∧ ¬ ∃ c : ℂ, (a : Matrix (Fin n) (Fin n) ℂ) = Matrix.scalar (Fin n) c := by
  let e : Fin 2 ⊕ Fin (n - 2) ≃ Fin n := finSumFinEquiv.trans (finCongr (by omega))
  let D₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![Complex.I, -Complex.I]
  have hD₂ : D₂ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨Matrix.diagonal_mem_unitary.mpr (Pi.mem_unitary_iff.mpr fun i ↦ ?_),
      by simp [D₂, Matrix.det_diagonal, Fin.prod_univ_two]⟩
    fin_cases i <;> simp [Unitary.mem_iff]
  let A_mat : Matrix (Fin n) (Fin n) ℂ := Matrix.reindex e e (Matrix.fromBlocks D₂ 0 0 1)
  have hA_mem : A_mat ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff] at hD₂ ⊢
    exact ⟨(Matrix.reindex_fromBlocks_zero_zero_mem_unitaryGroup_iff e).mpr ⟨hD₂.1, one_mem _⟩,
      by simp [A_mat, hD₂.2]⟩
  let a : Matrix.specialUnitaryGroup (Fin n) ℂ := ⟨A_mat, hA_mem⟩
  refine ⟨a, a, by simp, ?_⟩
  rintro ⟨c, hc⟩
  have he0 : e.symm ⟨0, by omega⟩ = Sum.inl 0 := by rw [Equiv.symm_apply_eq]; ext; simp [e]
  have he1 : e.symm ⟨1, by omega⟩ = Sum.inl 1 := by rw [Equiv.symm_apply_eq]; ext; simp [e]
  have h00 := congrFun (congrFun hc ⟨0, by omega⟩) ⟨0, by omega⟩
  have h11 := congrFun (congrFun hc ⟨1, by omega⟩) ⟨1, by omega⟩
  simp only [a, A_mat, Matrix.reindex_apply, Matrix.submatrix_apply, he0, he1,
    Matrix.fromBlocks_apply₁₁, D₂, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.scalar_apply] at h00 h11
  have h2I : (2 : ℂ) * Complex.I = 0 := by linear_combination h00 - h11
  exact Complex.I_ne_zero ((mul_eq_zero.mp h2I).resolve_left two_ne_zero)

/-- Counterexample to the proof step of Proposition 3.4 (`main.tex:247–250`, `ζ ≠ 1` branch):
for `g = -I ∈ Subgroup.center (SU(4))` (`ζ = -1 ≠ 1`), there exist a fixed `b ∈ SU(4)` and a
family `a : ℝ → SU(4)` satisfying `⁅a θ, b⁆ = g` whose squared traces `tr(a(θ)²)` are
injective on `(0, π / 2)`, giving infinitely many distinct eigenvalue multisets. -/
theorem exists_infinite_spectrum_commutator_eq_neg_one_su4 :
    ∃ (g : Matrix.specialUnitaryGroup (Fin 4) ℂ)
      (a : ℝ → Matrix.specialUnitaryGroup (Fin 4) ℂ)
      (b : Matrix.specialUnitaryGroup (Fin 4) ℂ),
      (g : Matrix (Fin 4) (Fin 4) ℂ) = -1 ∧
      g ≠ 1 ∧
      g ∈ Subgroup.center (Matrix.specialUnitaryGroup (Fin 4) ℂ) ∧
      (∀ θ : ℝ, ⁅a θ, b⁆ = g) ∧
      Set.InjOn (fun θ : ℝ ↦ Matrix.trace ((a θ : Matrix (Fin 4) (Fin 4) ℂ) ^ 2))
        (Set.Ioo (0 : ℝ) (Real.pi / 2)) := by
  let gMat : Matrix (Fin 4) (Fin 4) ℂ := -1
  have hg_mem : gMat ∈ Matrix.specialUnitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr (by simp [gMat]), ?_⟩
    simp [gMat, Matrix.det_neg, Fintype.card_fin]
    norm_num
  let g : Matrix.specialUnitaryGroup (Fin 4) ℂ := ⟨gMat, hg_mem⟩
  have hg_ne : g ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun (congrArg Subtype.val h) 0) 0
    simp only [g, gMat, OneMemClass.coe_one, Matrix.neg_apply, Matrix.one_apply_eq] at h00
    norm_num at h00
  have hg_cent : g ∈ Subgroup.center (Matrix.specialUnitaryGroup (Fin 4) ℂ) := by
    rw [Subgroup.mem_center_iff]
    intro x
    ext i j
    simp [g, gMat]
  let d : ℝ → Fin 4 → Circle := fun θ ↦ ![Circle.exp θ, -Circle.exp θ,
    Circle.exp (-θ), -Circle.exp (-θ)]
  let a : ℝ → Matrix.specialUnitaryGroup (Fin 4) ℂ := fun θ ↦
    ⟨(TauCeti.unitaryTorusHom (Fin 4) (d θ) : Matrix (Fin 4) (Fin 4) ℂ), by
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨(TauCeti.unitaryTorusHom (Fin 4) (d θ)).2, ?_⟩
      simp only [TauCeti.coe_unitaryTorusHom, Matrix.det_diagonal, Fin.prod_univ_four]
      simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Circle.coe_neg, Circle.coe_exp]
      have hmul : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((-θ : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]; simp
      calc Complex.exp ((θ : ℂ) * Complex.I) * -Complex.exp ((θ : ℂ) * Complex.I) *
          Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) *
          -Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)
          = (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((-θ : ℂ) * Complex.I)) ^ 2 := by
              push_cast; ring
        _ = 1 := by rw [hmul, one_pow]⟩
  have ha_coe : ∀ θ : ℝ, (a θ : Matrix (Fin 4) (Fin 4) ℂ) =
      Matrix.diagonal (fun i : Fin 4 ↦ (d θ i : ℂ)) := fun θ ↦
    TauCeti.coe_unitaryTorusHom (d θ)
  let S₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else if i = 0 then 1 else -1
  have hS₂_unit : S₂ ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S₂, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
  have hS₂_det : S₂.det = 1 := by rw [Matrix.det_fin_two]; simp [S₂]
  let B_blk : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ := Matrix.fromBlocks S₂ 0 0 S₂
  let e : Fin 2 ⊕ Fin 2 ≃ Fin 4 := finSumFinEquiv
  let bMat : Matrix (Fin 4) (Fin 4) ℂ := Matrix.reindex e e B_blk
  have hB_mul : B_blk * star B_blk = 1 := by
    rw [Matrix.star_eq_conjTranspose]
    simp only [B_blk, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
      Matrix.fromBlocks_multiply, mul_zero, zero_mul, add_zero, zero_add]
    have h1 : S₂ * S₂.conjTranspose = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hS₂_unit
    rw [h1, Matrix.fromBlocks_one]
  have hb_mem : bMat ∈ Matrix.specialUnitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    refine ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
    · rw [Matrix.star_eq_conjTranspose]
      change Matrix.reindex e e B_blk * (Matrix.reindex e e B_blk).conjTranspose = 1
      rw [Matrix.conjTranspose_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
        Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose, hB_mul]
      ext i j; simp [Matrix.one_apply]
    · simp only [bMat, B_blk, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, hS₂_det,
        mul_one]
  let b : Matrix.specialUnitaryGroup (Fin 4) ℂ := ⟨bMat, hb_mem⟩
  refine ⟨g, a, b, rfl, hg_ne, hg_cent, fun θ ↦ ?_, fun θ₁ h₁ θ₂ h₂ htr ↦ ?_⟩
  · have heq : a θ * b = g * (b * a θ) := by
      apply Subtype.ext
      change (a θ : Matrix (Fin 4) (Fin 4) ℂ) * bMat =
        gMat * (bMat * (a θ : Matrix (Fin 4) (Fin 4) ℂ))
      rw [show gMat * (bMat * (a θ : Matrix (Fin 4) (Fin 4) ℂ)) =
          -(bMat * (a θ : Matrix (Fin 4) (Fin 4) ℂ)) by simp [gMat], ha_coe]
      have he0 : e.symm 0 = Sum.inl 0 := by rw [Equiv.symm_apply_eq]; rfl
      have he1 : e.symm 1 = Sum.inl 1 := by rw [Equiv.symm_apply_eq]; rfl
      have he2 : e.symm 2 = Sum.inr 0 := by rw [Equiv.symm_apply_eq]; rfl
      have he3 : e.symm 3 = Sum.inr 1 := by rw [Equiv.symm_apply_eq]; rfl
      ext i j
      rw [Matrix.diagonal_mul, Matrix.neg_apply, Matrix.mul_diagonal]
      fin_cases i <;> fin_cases j <;>
        simp [bMat, B_blk, S₂, d, Matrix.reindex_apply, Matrix.submatrix_apply,
          he0, he1, he2, he3]
    calc ⁅a θ, b⁆ = (a θ * b) * (a θ)⁻¹ * b⁻¹ := rfl
      _ = (g * (b * a θ)) * (a θ)⁻¹ * b⁻¹ := by rw [heq]
      _ = g := by group
  · have htr_eq : ∀ θ : ℝ,
        Matrix.trace ((a θ : Matrix (Fin 4) (Fin 4) ℂ) ^ 2) = 4 * (Real.cos (2 * θ) : ℂ) :=
      fun θ ↦ by
        have hsq : (a θ : Matrix (Fin 4) (Fin 4) ℂ) ^ 2 =
            Matrix.diagonal (fun i : Fin 4 ↦ (d θ i : ℂ) ^ 2) := by
          rw [ha_coe, sq, Matrix.diagonal_mul_diagonal]
          congr 1; ext i; ring
        rw [hsq, Matrix.trace_diagonal, Fin.sum_univ_four]
        simp only [d, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Circle.coe_neg, Circle.coe_exp]
        have hcos : (Complex.exp (2 * (θ : ℂ) * Complex.I) +
            Complex.exp (-(2 * (θ : ℂ) * Complex.I))) = 2 * (Real.cos (2 * θ) : ℂ) := by
          rw [Complex.ofReal_cos, Complex.cos]
          push_cast
          ring_nf
        have h1 : Complex.exp ((θ : ℂ) * Complex.I) ^ 2 =
            Complex.exp (2 * (θ : ℂ) * Complex.I) := by
          rw [sq, ← Complex.exp_add]; congr 1; ring
        have h2 : Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) ^ 2 =
            Complex.exp (-(2 * (θ : ℂ) * Complex.I)) := by
          rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
        calc Complex.exp ((θ : ℂ) * Complex.I) ^ 2 + (-Complex.exp ((θ : ℂ) * Complex.I)) ^ 2 +
            Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) ^ 2 +
            (-Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) ^ 2
            = 2 * (Complex.exp (2 * (θ : ℂ) * Complex.I) +
                Complex.exp (-(2 * (θ : ℂ) * Complex.I))) := by rw [neg_sq, neg_sq, h1, h2]; ring
          _ = 4 * (Real.cos (2 * θ) : ℂ) := by rw [hcos]; ring
    dsimp only at htr
    rw [htr_eq θ₁, htr_eq θ₂] at htr
    have hcos_eq : Real.cos (2 * θ₁) = Real.cos (2 * θ₂) :=
      Complex.ofReal_injective (mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) htr)
    have h2 : 2 * θ₁ = 2 * θ₂ := Real.strictAntiOn_cos.injOn
      ⟨by linarith [h₁.1], by linarith [h₁.2]⟩ ⟨by linarith [h₂.1], by linarith [h₂.2]⟩ hcos_eq
    linarith

/-- For any connected compact non-abelian finite-dimensional real Lie group `G`
(`Subgroup.center G ≠ ⊤`) and any `g : G` (in particular any central element),
`commutatorProb G g = 0`. -/
theorem commutatorProb_eq_zero_of_nonabelian_lie {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (hlie : TopologicalGroup.IsFiniteDimRealLieGroup G)
    (hnonab : Subgroup.center G ≠ ⊤) (g : G) :
    commutatorProb G g = 0 := by
  obtain ⟨ht2, d, cs, _⟩ := hlie
  have _ := ht2
  let _ := cs
  have _ : SecondCountableTopology G :=
    secondCountableTopology_of_compact_chartedSpace (E := EuclideanSpace ℝ (Fin d)) G
  exact commutatorProb_eq_zero_of_connected_nonabelian hnonab g

end ConnectedNonabelianVanishing

end Papers.arxiv_2410_12282
