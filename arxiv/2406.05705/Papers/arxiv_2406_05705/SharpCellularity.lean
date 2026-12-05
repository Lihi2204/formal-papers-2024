module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Maslyuchenko, Vadym Myronyk,
   Roman Ivasiuk, "Compact subspaces of the space of separately continuous functions with the
   cross-uniform topology", arXiv:2406.05705 (v1), https://arxiv.org/abs/2406.05705v1, DOI:
   https://doi.org/10.1016/j.topol.2024.109047. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Cardinal.TychonoffEmbedding
public import PaperLib.Topology.Compactness.Eberlein.Basic
public import PaperLib.Topology.ContinuousMap.PointwiseConvergence
public import Papers.arxiv_2406_05705.DisjointSystem

import PaperLib.Topology.Cardinal.CompactSneider
import PaperLib.Topology.Cardinal.ProductWeightCellularity
import PaperLib.Topology.Cardinal.Tightness
import PaperLib.Topology.Compactness.CountableNetwork
import Mathlib.Topology.MetricSpace.Polish

/-!
# Sharp Cellularity of Eberlein Compacta and Weight of Compact Subspaces of $C_p(X, M)$

This module formalizes Proposition 5.2 (Section 5) and Proposition 6.1 (Section 6) of
Maslyuchenko–Myronyk–Ivasiuk (`arXiv:2406.05705v1`): every compact subset $X \subseteq c_0(T)$ in
the pointwise topology—and hence every Eberlein compact space—satisfies
$\hat{c}(X) = \mathrm{succ}(c(X))$ and $c(X) = d(X) = w(X)$, and every compact subset
$K \subseteq C_p(X, M)$ over nonempty $X$ and metrizable $M$ satisfies
$w(K) \le d(X) \cdot \aleph_0$ (yielding $w(K) \le d(X)$ whenever $\aleph_0 \le d(X)$). All
results hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2406_05705.cellularity_eq_and_cellularityHat_of_isCompact_zeroAtInfty_pointwise`
- `Papers.arxiv_2406_05705.eberleinCompactSpace_cellularity_eq_and_cellularityHat`,
  `Papers.arxiv_2406_05705.eberleinCompactSpace_cellularityHat_eq_succ`,
  `Papers.arxiv_2406_05705.eberleinCompactSpace_cellularity_eq_topologicalDensity`,
  `Papers.arxiv_2406_05705.eberleinCompactSpace_topologicalDensity_eq_topologicalWeight`
- `Papers.arxiv_2406_05705.topologicalWeight_isCompact_pointwiseContinuousMap_le_lift`,
  `Papers.arxiv_2406_05705.topologicalWeight_isCompact_pointwiseContinuousMap_le`,
  `Papers.arxiv_2406_05705.topologicalWeight_isCompact_pointwiseContinuousMap_le_of_aleph0_le`
- `Papers.arxiv_2406_05705.cellularity_eq_and_cellularityHat_c0_nat_witness`,
  `Papers.arxiv_2406_05705.topologicalWeight_compact_pointwiseContinuousMap_unitInterval_witness`

## Source correspondence

- Section 5, Proposition 5.2:
  `Papers.arxiv_2406_05705.cellularity_eq_and_cellularityHat_of_isCompact_zeroAtInfty_pointwise`,
  `Papers.arxiv_2406_05705.eberleinCompactSpace_cellularity_eq_and_cellularityHat`,
  `Papers.arxiv_2406_05705.eberleinCompactSpace_cellularityHat_eq_succ`,
  `Papers.arxiv_2406_05705.eberleinCompactSpace_cellularity_eq_topologicalDensity`,
  `Papers.arxiv_2406_05705.eberleinCompactSpace_topologicalDensity_eq_topologicalWeight`,
  `Papers.arxiv_2406_05705.cellularity_eq_and_cellularityHat_c0_nat_witness`.
- Section 6, Proposition 6.1:
  `Papers.arxiv_2406_05705.topologicalWeight_isCompact_pointwiseContinuousMap_le_lift`,
  `Papers.arxiv_2406_05705.topologicalWeight_isCompact_pointwiseContinuousMap_le`,
  `Papers.arxiv_2406_05705.topologicalWeight_isCompact_pointwiseContinuousMap_le_of_aleph0_le`,
  `Papers.arxiv_2406_05705.topologicalWeight_compact_pointwiseContinuousMap_unitInterval_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_05705

open Cardinal Filter Set TopologicalSpace Topology

/-! ### 1. Sharp cellularity and cardinal invariants of Eberlein compacta -/

section SharpCellularityEberlein

universe u

private lemma finite_le_abs_of_tendsto_cofinite {T : Type u} {x : T → ℝ}
    (hx : Tendsto x cofinite (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    {t : T | r ≤ |x t|}.Finite := by
  have hball : Metric.ball (0 : ℝ) r ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hr
  have hpre : (x ⁻¹' Metric.ball (0 : ℝ) r)ᶜ.Finite := mem_cofinite.mp (hx hball)
  refine hpre.subset fun t ht ↦ ?_
  simpa [Metric.mem_ball, Real.dist_eq, not_lt] using ht

private lemma exists_maximal_of_no_infinite_chain {α : Type u} (𝒮 : Set (Set α))
    (hnochain : ∀ B : ℕ → Set α, (∀ k, B k ∈ 𝒮) → (∀ k, B k ⊂ B (k + 1)) → False)
    {A : Set α} (hA : A ∈ 𝒮) :
    ∃ M ∈ 𝒮, A ⊆ M ∧ ∀ N ∈ 𝒮, M ⊆ N → M = N := by
  by_contra! hnomax
  have hstep : ∀ B : {S : Set α // S ∈ 𝒮 ∧ A ⊆ S},
      {S : Set α // S ∈ 𝒮 ∧ A ⊆ S ∧ B.1 ⊂ S} := fun B ↦ by
    classical
    have hex := hnomax B.1 B.2.1 B.2.2
    let N := hex.choose
    have hN := hex.choose_spec
    exact ⟨N, hN.1, B.2.2.trans hN.2.1, ssubset_iff_subset_ne.mpr ⟨hN.2.1, hN.2.2⟩⟩
  let seq : ℕ → {S : Set α // S ∈ 𝒮 ∧ A ⊆ S} := Nat.rec
    ⟨A, hA, Subset.rfl⟩
    fun _ B ↦ let nxt := hstep B; ⟨nxt.1, nxt.2.1, nxt.2.2.1⟩
  refine hnochain (fun k ↦ (seq k).1) (fun k ↦ (seq k).2.1) fun k ↦ ?_
  exact (hstep (seq k)).2.2.2

private lemma cellularity_and_hat_eq_of_isCellularFamily_of_weight_le {Y : Type u}
    [TopologicalSpace Y] {C : Set (Set Y)} (hC : IsCellularFamily C)
    (hw : topologicalWeight Y ≤ #C) :
    cellularityHat Y = Order.succ (cellularity Y) ∧
      cellularity Y = topologicalDensity Y ∧
      topologicalDensity Y = topologicalWeight Y := by
  have hm_le_c : #C ≤ cellularity Y := card_le_cellularity_of_isCellularFamily hC
  have hc_le_d : cellularity Y ≤ topologicalDensity Y := cellularity_le_topologicalDensity Y
  have hd_le_w : topologicalDensity Y ≤ topologicalWeight Y :=
    (topologicalDensity_le_piWeight Y).trans (piWeight_le_topologicalWeight Y)
  have hcd : cellularity Y = topologicalDensity Y :=
    le_antisymm hc_le_d (hd_le_w.trans (hw.trans hm_le_c))
  have hdw : topologicalDensity Y = topologicalWeight Y :=
    le_antisymm hd_le_w (hw.trans (hm_le_c.trans hc_le_d))
  have hc_eq : cellularity Y = #C :=
    le_antisymm (hc_le_d.trans (hd_le_w.trans hw)) hm_le_c
  exact ⟨cellularityHat_eq_succ_of_exists_isCellularFamily ⟨C, hC, hc_eq.symm⟩, hcd, hdw⟩

private def zeroAtInftyThr {T : Type u} (X : Set (T → ℝ)) (n : ℕ) (x : ↥X) : Set T :=
  {t : T | (1 : ℝ) / ((n : ℝ) + 1) < |x.1 t|}

private lemma finite_zeroAtInftyThr {T : Type u} {X : Set (T → ℝ)}
    (hX0 : ∀ x ∈ X, Tendsto x cofinite (𝓝 0)) (n : ℕ) (x : ↥X) :
    (zeroAtInftyThr X n x).Finite := by
  have hr : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
  exact (finite_le_abs_of_tendsto_cofinite (hX0 x.1 x.2) hr).subset fun t ht ↦ by
    have ht' : (1 : ℝ) / ((n : ℝ) + 1) < |x.1 t| := ht
    exact ht'.le

private lemma zeroAtInfty_no_infinite_chain {T : Type u} {X : Set (T → ℝ)}
    [CompactSpace ↥X] (hX0 : ∀ x ∈ X, Tendsto x cofinite (𝓝 0)) (n : ℕ) :
    ∀ B : ℕ → Set T, (∀ k, B k ∈ Set.range (zeroAtInftyThr X n)) →
      (∀ k, B k ⊂ B (k + 1)) → False := by
  intro B hB hB_sub
  choose x hx using fun k ↦ hB k
  have hB_mono : Monotone B := monotone_nat_of_le_succ fun k ↦ (hB_sub k).subset
  choose seq hseq using fun k ↦ exists_of_ssubset (hB_sub k)
  have hseq_inj : Function.Injective seq := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (hseq j).2 (hij ▸ hB_mono (Nat.succ_le_of_lt hlt) (hseq i).1)
    · exact (hseq i).2 (hij.symm ▸ hB_mono (Nat.succ_le_of_lt hgt) (hseq j).1)
  have hU_inf : (⋃ k : ℕ, B k).Infinite :=
    (infinite_range_of_injective hseq_inj).mono
      (range_subset_iff.mpr fun k ↦ mem_iUnion.mpr ⟨k + 1, (hseq k).1⟩)
  obtain ⟨x₀, hx₀⟩ := exists_clusterPt_of_compactSpace (Filter.map x Filter.atTop)
  have hU_sub : (⋃ k : ℕ, B k) ⊆ {t : T | (1 : ℝ) / ((n : ℝ) + 1) ≤ |x₀.1 t|} := by
    intro t ht
    obtain ⟨k, htk⟩ := mem_iUnion.mp ht
    change (1 : ℝ) / ((n : ℝ) + 1) ≤ |x₀.1 t|
    by_contra! hlt
    have hUopen : IsOpen {y : ↥X | |y.1 t| < (1 : ℝ) / ((n : ℝ) + 1)} :=
      isOpen_Iio.preimage ((continuous_apply t).comp continuous_subtype_val).abs
    have hfreq := clusterPt_iff_frequently.mp hx₀ _ (hUopen.mem_nhds hlt)
    obtain ⟨j, hj_ge, hjU⟩ := (Filter.frequently_atTop.mp hfreq) k
    have htj0 : t ∈ zeroAtInftyThr X n (x j) := (hx j).symm ▸ hB_mono hj_ge htk
    have htj : (1 : ℝ) / ((n : ℝ) + 1) < |(x j).1 t| := htj0
    exact hjU.not_ge htj.le
  have hfin0 := finite_le_abs_of_tendsto_cofinite (hX0 x₀.1 x₀.2)
    (by positivity : (0 : ℝ) < (1 : ℝ) / ((n : ℝ) + 1))
  exact hU_inf (hfin0.subset hU_sub)

private lemma zeroAtInfty_maximal_card_le {T : Type u} {X : Set (T → ℝ)}
    (hX0 : ∀ x ∈ X, Tendsto x cofinite (𝓝 0))
    (hm_le : Cardinal.aleph0 < #↥(⋃ x ∈ X, {t : T | x t ≠ 0}))
    (n : ℕ)
    (hSn_sUnion : (⋃ x : ↥X, zeroAtInftyThr X n x) =
      ⋃₀ {M ∈ Set.range (zeroAtInftyThr X n) |
        ∀ N ∈ Set.range (zeroAtInftyThr X n), M ⊆ N → M = N}) :
    #↥{M ∈ Set.range (zeroAtInftyThr X n) |
        ∀ N ∈ Set.range (zeroAtInftyThr X n), M ⊆ N → M = N} ≤
      #↥(⋃ x ∈ X, {t : T | x t ≠ 0}) := by
  let Sn_set := ⋃ x : ↥X, zeroAtInftyThr X n x
  let ℳ := {M ∈ Set.range (zeroAtInftyThr X n) |
    ∀ N ∈ Set.range (zeroAtInftyThr X n), M ⊆ N → M = N}
  by_cases hfin : Sn_set.Finite
  · have : Finite ↥ℳ := by
      have hsub : ℳ ⊆ {M : Set T | M ⊆ Sn_set} := fun M hM ↦ by
        change M ⊆ ⋃ x : ↥X, zeroAtInftyThr X n x
        rw [hSn_sUnion]
        exact subset_sUnion_of_mem hM
      have : Finite {M : Set T | M ⊆ Sn_set} := by
        have hinj : Function.Injective (fun M : {M : Set T // M ⊆ Sn_set} ↦
            (Subtype.val ⁻¹' M.1 : Set ↥Sn_set)) := fun M₁ M₂ heq ↦ by
          ext t
          by_cases ht : t ∈ Sn_set
          · exact Set.ext_iff.mp heq ⟨t, ht⟩
          · exact ⟨fun h ↦ False.elim (ht (M₁.2 h)), fun h ↦ False.elim (ht (M₂.2 h))⟩
        have : Finite ↥Sn_set := hfin.to_subtype
        have : Finite (Set ↥Sn_set) := inferInstance
        exact Finite.of_injective _ hinj
      exact Finite.Set.subset _ hsub
    exact (Cardinal.lt_aleph0_iff_finite.mpr inferInstance).le.trans hm_le.le
  · have : Infinite ↥Sn_set := Set.infinite_coe_iff.mpr hfin
    have hM_sub : ∀ M : ↥ℳ, M.1 ⊆ Sn_set := fun M ↦ by
      change M.1 ⊆ ⋃ x : ↥X, zeroAtInftyThr X n x
      rw [hSn_sUnion]
      exact subset_sUnion_of_mem M.2
    have hM_fin : ∀ M : ↥ℳ, M.1.Finite := fun M ↦ by
      obtain ⟨⟨x, hx⟩, -⟩ := M.2
      rw [← hx]
      exact finite_zeroAtInftyThr hX0 n x
    let toFin : ↥ℳ → Finset ↥Sn_set := fun M ↦
      ((hM_fin M).preimage Subtype.val_injective.injOn).toFinset
    have htoFin_inj : Function.Injective toFin := by
      intro M₁ M₂ heq
      ext t
      have heq' := Finset.ext_iff.mp heq
      by_cases ht : t ∈ Sn_set
      · simpa [toFin] using heq' ⟨t, ht⟩
      · exact ⟨fun h ↦ False.elim (ht (hM_sub M₁ h)), fun h ↦ False.elim (ht (hM_sub M₂ h))⟩
    have hSn_sub : Sn_set ⊆ ⋃ x ∈ X, {t : T | x t ≠ 0} := fun t ht ↦ by
      obtain ⟨x, hxt⟩ := mem_iUnion.mp ht
      have hpos : (0 : ℝ) < |x.1 t| := lt_trans (by positivity) hxt
      exact mem_biUnion x.2 (abs_pos.mp hpos)
    calc
      #↥ℳ ≤ #(Finset ↥Sn_set) := Cardinal.mk_le_of_injective htoFin_inj
      _ = #↥Sn_set := Cardinal.mk_finset_of_infinite _
      _ ≤ #↥(⋃ x ∈ X, {t : T | x t ≠ 0}) := Cardinal.mk_le_mk_of_subset hSn_sub

private lemma zeroAtInfty_exists_cellular_family_eq {T : Type u} {X : Set (T → ℝ)}
    [CompactSpace ↥X] (hX0 : ∀ x ∈ X, Tendsto x cofinite (𝓝 0))
    (hm_le : Cardinal.aleph0 < #↥(⋃ x ∈ X, {t : T | x t ≠ 0})) :
    ∃ C : Set (Set ↥X), IsCellularFamily C ∧ #C = #↥(⋃ x ∈ X, {t : T | x t ≠ 0}) := by
  let S : Set T := ⋃ x ∈ X, {t : T | x t ≠ 0}
  let m : Cardinal.{u} := #↥S
  let Sn_set : ℕ → Set T := fun n ↦ ⋃ x : ↥X, zeroAtInftyThr X n x
  have hS_eq : S = ⋃ n : ℕ, Sn_set n := by
    ext t
    refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · obtain ⟨x, hxX, hxt⟩ := mem_iUnion₂.mp ht
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hxt)
      exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨x, hxX⟩, hn⟩⟩
    · obtain ⟨n, htn⟩ := mem_iUnion.mp ht
      obtain ⟨x, hxt⟩ := mem_iUnion.mp htn
      have hpos : (0 : ℝ) < |x.1 t| := lt_trans (by positivity) hxt
      exact mem_biUnion x.2 (abs_pos.mp hpos)
  let 𝒮 : ℕ → Set (Set T) := fun n ↦ Set.range (zeroAtInftyThr X n)
  let ℳ : ℕ → Set (Set T) := fun n ↦ {M ∈ 𝒮 n | ∀ N ∈ 𝒮 n, M ⊆ N → M = N}
  have hSn_sUnion : ∀ n : ℕ, Sn_set n = ⋃₀ ℳ n := by
    intro n
    refine Subset.antisymm (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · obtain ⟨x, hxt⟩ := mem_iUnion.mp ht
      obtain ⟨M, hM, hxM, hMmax⟩ := exists_maximal_of_no_infinite_chain (𝒮 n)
        (zeroAtInfty_no_infinite_chain hX0 n) (mem_range_self x)
      exact mem_sUnion.mpr ⟨M, ⟨hM, hMmax⟩, hxM hxt⟩
    · obtain ⟨M, ⟨⟨x, rfl⟩, -⟩, htM⟩ := mem_sUnion.mp ht
      exact mem_iUnion.mpr ⟨x, htM⟩
  have hSn_le : ∀ n : ℕ, #↥(Sn_set n) ≤ max Cardinal.aleph0 #↥(ℳ n) := by
    intro n
    have hcov : Sn_set n = ⋃ M : ↥(ℳ n), M.1 := by rw [hSn_sUnion n, sUnion_eq_iUnion]
    rw [hcov]
    calc
      #(⋃ M : ↥(ℳ n), M.1) ≤ Cardinal.sum (fun M : ↥(ℳ n) ↦ #↥M.1) :=
        Cardinal.mk_iUnion_le_sum_mk
      _ ≤ Cardinal.sum (fun _ : ↥(ℳ n) ↦ Cardinal.aleph0.{u}) :=
        Cardinal.sum_le_sum _ _ fun M ↦ by
          obtain ⟨⟨x, hx⟩, -⟩ := M.2
          rw [← hx]
          exact Cardinal.le_aleph0_iff_set_countable.mpr (finite_zeroAtInftyThr hX0 n x).countable
      _ = #↥(ℳ n) * Cardinal.aleph0 := Cardinal.sum_const' _ _
      _ ≤ max Cardinal.aleph0 #↥(ℳ n) * Cardinal.aleph0 := mul_le_mul' (le_max_right _ _) le_rfl
      _ = max Cardinal.aleph0 #↥(ℳ n) :=
        Cardinal.mul_eq_left (le_max_left _ _) (le_max_left _ _) Cardinal.aleph0_pos.ne'
  let GM : ℕ → Set T → Set ↥X := fun n M ↦ {x : ↥X | M ⊆ zeroAtInftyThr X n x}
  let 𝒢 : ℕ → Set (Set ↥X) := fun n ↦ Set.range fun M : ↥(ℳ n) ↦ GM n M.1
  have h𝒢_cell : ∀ n : ℕ, IsCellularFamily (𝒢 n) := fun n ↦ by
    refine isCellularFamily_iff.mpr ⟨?_, ?_⟩
    · rintro _ ⟨M, rfl⟩
      obtain ⟨⟨x₀, hx₀⟩, -⟩ := M.2
      have hMfin : M.1.Finite := hx₀ ▸ finite_zeroAtInftyThr hX0 n x₀
      refine ⟨?_, ⟨x₀, hx₀.ge⟩⟩
      dsimp only
      have heq : GM n M.1 = ⋂ t ∈ M.1, {x : ↥X | (1 : ℝ) / ((n : ℝ) + 1) < |x.1 t|} := by
        ext x
        simp [GM, zeroAtInftyThr, Set.subset_def]
      rw [heq]
      exact hMfin.isOpen_biInter fun t _ ↦
        isOpen_Ioi.preimage ((continuous_apply t).comp continuous_subtype_val).abs
    · rintro _ ⟨M₁, rfl⟩ _ ⟨M₂, rfl⟩ hne
      rw [disjoint_iff_inter_eq_empty, eq_empty_iff_forall_notMem]
      rintro x ⟨hx₁, hx₂⟩
      have h1 : M₁.1 = zeroAtInftyThr X n x := M₁.2.2 _ (mem_range_self x) hx₁
      have h2 : M₂.1 = zeroAtInftyThr X n x := M₂.2.2 _ (mem_range_self x) hx₂
      exact hne (congrArg (GM n) (h1.trans h2.symm))
  have h𝒢_card : ∀ n : ℕ, #(𝒢 n) = #↥(ℳ n) := fun n ↦ by
    refine Cardinal.mk_range_eq _ fun M₁ M₂ heq ↦ Subtype.ext ?_
    obtain ⟨⟨x₀, hx₀⟩, -⟩ := M₁.2
    have hx₁ : x₀ ∈ GM n M₁.1 := hx₀.ge
    have hx₂ : x₀ ∈ GM n M₂.1 := heq ▸ hx₁
    have h1 : M₁.1 = zeroAtInftyThr X n x₀ := M₁.2.2 _ (mem_range_self x₀) hx₁
    have h2 : M₂.1 = zeroAtInftyThr X n x₀ := M₂.2.2 _ (mem_range_self x₀) hx₂
    exact h1.trans h2.symm
  have h𝒢_sup : (⨆ n : ℕ, #(𝒢 n)) = m := by
    refine le_antisymm
      (ciSup_le' fun n ↦ (h𝒢_card n).symm ▸ zeroAtInfty_maximal_card_le hX0 hm_le n (hSn_sUnion n))
      ?_
    set κ : Cardinal.{u} := ⨆ n : ℕ, #(𝒢 n)
    have hS_cov : S = ⋃ n : ULift.{u} ℕ, Sn_set n.down := by
      ext t
      simp [hS_eq, ULift.exists]
    have hm_le_max : m ≤ max Cardinal.aleph0 κ := by
      calc
        m = #↥(⋃ n : ULift.{u} ℕ, Sn_set n.down) := by rw [← hS_cov]
        _ ≤ Cardinal.sum (fun n : ULift.{u} ℕ ↦ #↥(Sn_set n.down)) := Cardinal.mk_iUnion_le_sum_mk
        _ ≤ Cardinal.sum (fun _ : ULift.{u} ℕ ↦ max Cardinal.aleph0 κ) :=
          Cardinal.sum_le_sum _ _ fun n ↦ by
            have hle_k : #(𝒢 n.down) ≤ κ :=
              le_ciSup (Cardinal.bddAbove_of_small (s := Set.range fun k : ℕ ↦ #(𝒢 k))) n.down
            exact (hSn_le n.down).trans
              (max_le (le_max_left _ _) (((h𝒢_card n.down).symm.trans_le hle_k).trans
                (le_max_right _ _)))
        _ = #(ULift.{u} ℕ) * max Cardinal.aleph0 κ := Cardinal.sum_const' _ _
        _ = Cardinal.aleph0 * max Cardinal.aleph0 κ := by
          rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
        _ = max Cardinal.aleph0 κ :=
          Cardinal.mul_eq_right (le_max_left _ _) (le_max_left _ _) Cardinal.aleph0_pos.ne'
    have hκ_unc : Cardinal.aleph0 < κ := by
      by_contra! hκ_le
      rw [max_eq_left hκ_le] at hm_le_max
      exact hm_le.not_ge hm_le_max
    exact hm_le_max.trans_eq (max_eq_right hκ_unc.le)
  exact exists_isCellularFamily_card_eq_of_iSup_nat hm_le h𝒢_cell h𝒢_sup

/-- Let $T$ be a type and $X \subseteq T \to \mathbb{R}$ be a compact subset in the pointwise
topology such that every $x \in X$ vanishes along the cofinite filter. Then
$\hat{c}(X) = \mathrm{succ}(c(X))$ and $c(X) = d(X) = w(X)$. -/
theorem cellularity_eq_and_cellularityHat_of_isCompact_zeroAtInfty_pointwise {T : Type u}
    {X : Set (T → ℝ)} (hXcomp : IsCompact X) (hX0 : ∀ x ∈ X, Tendsto x cofinite (𝓝 0)) :
    cellularityHat ↥X = Order.succ (cellularity ↥X) ∧
      cellularity ↥X = topologicalDensity ↥X ∧
      topologicalDensity ↥X = topologicalWeight ↥X := by
  have : CompactSpace ↥X := isCompact_iff_compactSpace.mp hXcomp
  let S : Set T := ⋃ x ∈ X, {t : T | x t ≠ 0}
  let res : ↥X → (↥S → ℝ) := fun x t ↦ x.1 t.1
  have hres_cont : Continuous res :=
    continuous_pi fun t ↦ (continuous_apply t.1).comp continuous_subtype_val
  have hres_inj : Function.Injective res := by
    intro x y hxy
    ext t
    by_cases ht : t ∈ S
    · exact congrFun hxy ⟨t, ht⟩
    · have hx0 : x.1 t = 0 := by_contra fun hne ↦ ht (mem_biUnion x.2 hne)
      have hy0 : y.1 t = 0 := by_contra fun hne ↦ ht (mem_biUnion y.2 hne)
      rw [hx0, hy0]
  have hres_emb : IsEmbedding res := (hres_cont.isClosedEmbedding hres_inj).isEmbedding
  have hw_le : topologicalWeight ↥X ≤ max Cardinal.aleph0 #↥S :=
    (topologicalWeight_le_of_isEmbedding hres_emb).trans
      (topologicalWeight_pi_real_le_max_aleph0 ↥S)
  by_cases hm_le : #↥S ≤ Cardinal.aleph0
  · have hw_cnt : topologicalWeight ↥X ≤ Cardinal.aleph0 := hw_le.trans (max_le le_rfl hm_le)
    by_cases hXfin : Finite ↥X
    · have : DiscreteTopology ↥X := Finite.instDiscreteTopology
      let C : Set (Set ↥X) := Set.range fun x : ↥X ↦ ({x} : Set ↥X)
      have hC_cell : IsCellularFamily C := by
        refine isCellularFamily_iff.mpr ⟨?_, ?_⟩
        · rintro _ ⟨x, rfl⟩
          exact ⟨isOpen_discrete _, singleton_nonempty x⟩
        · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne
          exact disjoint_singleton.mpr fun heq ↦ hne (congrArg singleton heq)
      have hC_card : #C = #↥X := Cardinal.mk_range_eq _ singleton_injective
      exact cellularity_and_hat_eq_of_isCellularFamily_of_weight_le hC_cell
        ((topologicalWeight_le_mk ↥X).trans_eq hC_card.symm)
    · have : Infinite ↥X := not_finite_iff_infinite.mp hXfin
      obtain ⟨C, hC_cell, hC_card⟩ := exists_isCellularFamily_infinite_of_t2Space ↥X
      exact cellularity_and_hat_eq_of_isCellularFamily_of_weight_le hC_cell
        (hw_cnt.trans_eq hC_card.symm)
  · push Not at hm_le
    obtain ⟨C, hC_cell, hC_card⟩ := zeroAtInfty_exists_cellular_family_eq hX0 hm_le
    exact cellularity_and_hat_eq_of_isCellularFamily_of_weight_le hC_cell
      ((hw_le.trans_eq (max_eq_right hm_le.le)).trans_eq hC_card.symm)

/-- Every Eberlein compact space $X$ satisfies $\hat{c}(X) = \mathrm{succ}(c(X))$ and
$c(X) = d(X) = w(X)$. -/
theorem eberleinCompactSpace_cellularity_eq_and_cellularityHat (X : Type u)
    [TopologicalSpace X] [EberleinCompactSpace X] :
    cellularityHat X = Order.succ (cellularity X) ∧
      cellularity X = topologicalDensity X ∧
      topologicalDensity X = topologicalWeight X := by
  obtain ⟨T, φ, hφ⟩ :=
    ((eberleinCompactSpace_tfae X).out 1 3).mp (inferInstance : EberleinCompactSpace X)
  let ψ : X → (T → ℝ) := fun x ↦ (φ x).1
  have hψ : IsEmbedding ψ := IsEmbedding.subtypeVal.comp hφ
  let Y : Set (T → ℝ) := Set.range ψ
  have hY_cpt : IsCompact Y := isCompact_range hψ.continuous
  have hY_0 : ∀ y ∈ Y, Tendsto y cofinite (𝓝 0) := by
    rintro _ ⟨x, rfl⟩
    exact (φ x).2
  have hY_eq := cellularity_eq_and_cellularityHat_of_isCompact_zeroAtInfty_pointwise hY_cpt hY_0
  let e : X ≃ₜ ↥Y := hψ.toHomeomorph
  rw [e.cellularityHat_eq, e.cellularity_eq, e.topologicalDensity_eq, e.topologicalWeight_eq]
  exact hY_eq

/-- Every Eberlein compact space $X$ satisfies $\hat{c}(X) = \mathrm{succ}(c(X))$. -/
theorem eberleinCompactSpace_cellularityHat_eq_succ (X : Type u)
    [TopologicalSpace X] [EberleinCompactSpace X] :
    cellularityHat X = Order.succ (cellularity X) :=
  (eberleinCompactSpace_cellularity_eq_and_cellularityHat X).1

/-- Every Eberlein compact space $X$ satisfies $c(X) = d(X)$. -/
theorem eberleinCompactSpace_cellularity_eq_topologicalDensity (X : Type u)
    [TopologicalSpace X] [EberleinCompactSpace X] :
    cellularity X = topologicalDensity X :=
  (eberleinCompactSpace_cellularity_eq_and_cellularityHat X).2.1

/-- Every Eberlein compact space $X$ satisfies $d(X) = w(X)$. -/
theorem eberleinCompactSpace_topologicalDensity_eq_topologicalWeight (X : Type u)
    [TopologicalSpace X] [EberleinCompactSpace X] :
    topologicalDensity X = topologicalWeight X :=
  (eberleinCompactSpace_cellularity_eq_and_cellularityHat X).2.2

end SharpCellularityEberlein

/-! ### 2. Topological weight of compact subsets of $C_p(X, M)$ -/

section WeightCompactCp

universe u v

/-- For a nonempty topological space $X : \mathrm{Type}\,u$, a metrizable space
$M : \mathrm{Type}\,v$, and a compact subset $K \subseteq C_p(X, M)$, the topological weight
satisfies $w(K) \le \mathrm{lift}(d(X)) \cdot \aleph_0$. -/
theorem topologicalWeight_isCompact_pointwiseContinuousMap_le_lift {X : Type u} {M : Type v}
    [TopologicalSpace X] [Nonempty X] [TopologicalSpace M] [MetrizableSpace M]
    {K : Set (PointwiseContinuousMap X M)} (hK : IsCompact K) :
    topologicalWeight ↥K ≤ Cardinal.lift.{v} (topologicalDensity X) * Cardinal.aleph0 := by
  obtain ⟨A, hAdense, hAcard⟩ := exists_dense_card_eq_topologicalDensity X
  obtain ⟨x₀, -, hx₀A⟩ := hAdense.inter_open_nonempty Set.univ isOpen_univ Set.univ_nonempty
  have : Nonempty ↥A := ⟨⟨x₀, hx₀A⟩⟩
  let Φ : PointwiseContinuousMap X M → (↥A → M) := fun f a ↦ f a.1
  have hΦ_cont : Continuous Φ :=
    continuous_pi fun a ↦ PointwiseContinuousMap.continuous_eval_const a.1
  have hΦ_inj : Function.Injective Φ := fun f g h ↦
    DFunLike.coe_injective (f.continuous.ext_on hAdense g.continuous fun a ha ↦ congrFun h ⟨a, ha⟩)
  let L : Set (↥A → M) := Φ '' K
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  let ΦK : ↥K → ↥L := fun f ↦ ⟨Φ f.1, mem_image_of_mem Φ f.2⟩
  have hΦK_cont : Continuous ΦK := (hΦ_cont.comp continuous_subtype_val).subtype_mk _
  have hΦK_inj : Function.Injective ΦK := fun f g h ↦
    Subtype.ext (hΦ_inj (congrArg Subtype.val h))
  have hΦK_emb : IsEmbedding ΦK := (hΦK_cont.isClosedEmbedding hΦK_inj).isEmbedding
  let La : ↥A → Set M := fun a ↦ (fun g : ↥A → M ↦ g a) '' L
  have hLa_comp : ∀ a : ↥A, IsCompact (La a) := fun a ↦
    (hK.image hΦ_cont).image (continuous_apply a)
  have hLa_weight : ∀ a : ↥A, topologicalWeight ↥(La a) ≤ Cardinal.aleph0.{v} := fun a ↦ by
    have : CompactSpace ↥(La a) := isCompact_iff_compactSpace.mp (hLa_comp a)
    let : MetricSpace ↥(La a) := TopologicalSpace.metrizableSpaceMetric ↥(La a)
    have : SecondCountableTopology ↥(La a) := EMetric.secondCountable_of_sigmaCompact ↥(La a)
    exact secondCountableTopology_iff_topologicalWeight_le_aleph0.mp inferInstance
  let ψ : ↥L → (∀ a : ↥A, ↥(La a)) := fun g a ↦ ⟨g.1 a, g.1, g.2, rfl⟩
  have hψ_cont : Continuous ψ :=
    continuous_pi fun a ↦ ((continuous_apply a).comp continuous_subtype_val).subtype_mk _
  let incl : (∀ a : ↥A, ↥(La a)) → (↥A → M) := fun h a ↦ (h a).1
  have hincl_cont : Continuous incl :=
    continuous_pi fun a ↦ continuous_subtype_val.comp (continuous_apply a)
  have hcomp : incl ∘ ψ = Subtype.val := rfl
  have hψ_emb : IsEmbedding ψ :=
    IsEmbedding.of_comp hψ_cont hincl_cont (hcomp ▸ IsEmbedding.subtypeVal)
  calc
    topologicalWeight ↥K ≤ topologicalWeight ↥L := topologicalWeight_le_of_isEmbedding hΦK_emb
    _ ≤ topologicalWeight (∀ a : ↥A, ↥(La a)) := topologicalWeight_le_of_isEmbedding hψ_emb
    _ ≤ Cardinal.lift.{v} #↥A * Cardinal.aleph0 :=
      topologicalWeight_pi_le_lift_mul_aleph0 (fun a ↦ ↥(La a)) hLa_weight
    _ = Cardinal.lift.{v} (topologicalDensity X) * Cardinal.aleph0 := by rw [hAcard]

/-- For a nonempty topological space $X$, a metrizable space $M$, and a compact subset
$K \subseteq C_p(X, M)$ in the same universe, $w(K) \le d(X) \cdot \aleph_0$. -/
theorem topologicalWeight_isCompact_pointwiseContinuousMap_le {X M : Type u}
    [TopologicalSpace X] [Nonempty X] [TopologicalSpace M] [MetrizableSpace M]
    {K : Set (PointwiseContinuousMap X M)} (hK : IsCompact K) :
    topologicalWeight ↥K ≤ topologicalDensity X * Cardinal.aleph0 := by
  simpa using topologicalWeight_isCompact_pointwiseContinuousMap_le_lift hK

/-- For a topological space $X$ satisfying $\aleph_0 \le d(X)$, a metrizable space $M$, and a
compact subset $K \subseteq C_p(X, M)$ in the same universe, $w(K) \le d(X)$. -/
theorem topologicalWeight_isCompact_pointwiseContinuousMap_le_of_aleph0_le {X M : Type u}
    [TopologicalSpace X] [TopologicalSpace M] [MetrizableSpace M]
    {K : Set (PointwiseContinuousMap X M)} (hK : IsCompact K)
    (hd : Cardinal.aleph0 ≤ topologicalDensity X) :
    topologicalWeight ↥K ≤ topologicalDensity X := by
  have : Nonempty X := by
    rw [← not_isEmpty_iff]
    intro hEmpty
    have hd0 : topologicalDensity X = 0 := topologicalDensity_of_isEmpty X
    exact Cardinal.aleph0_pos.not_ge (hd0 ▸ hd)
  exact (topologicalWeight_isCompact_pointwiseContinuousMap_le hK).trans_eq
    (Cardinal.mul_eq_left hd hd Cardinal.aleph0_ne_zero)

end WeightCompactCp

/-! ### 3. Concrete witnesses -/

section Witnesses

/-- Non-degenerate compact $c_0(\mathbb{N})$ witness for
`cellularity_eq_and_cellularityHat_of_isCompact_zeroAtInfty_pointwise`: the convergent sequence
$u_n(k) = \mathbf{1}_{k = n} / (n + 1)$ together with $0$ forms a compact infinite subset of
$c_0(\mathbb{N})$ satisfying $\hat{c}(X) = \mathrm{succ}(c(X))$ and $c(X) = d(X) = w(X)$. -/
theorem cellularity_eq_and_cellularityHat_c0_nat_witness :
    let u : ℕ → (ℕ → ℝ) := fun n k ↦ if k = n then (1 : ℝ) / ((n : ℝ) + 1) else 0
    let X : Set (ℕ → ℝ) := insert 0 (Set.range u)
    Infinite ↥X ∧
      cellularityHat ↥X = Order.succ (cellularity ↥X) ∧
      cellularity ↥X = topologicalDensity ↥X ∧
      topologicalDensity ↥X = topologicalWeight ↥X := by
  intro u X
  have hu_tend : Tendsto u atTop (𝓝 (0 : ℕ → ℝ)) := by
    rw [tendsto_pi_nhds]
    intro k
    refine tendsto_atTop_of_eventually_const (i₀ := k + 1) fun n hn ↦ ?_
    have hkn : k ≠ n := by omega
    simp [u, hkn]
  have hX_comp : IsCompact X := hu_tend.isCompact_insert_range
  have hX0 : ∀ x ∈ X, Tendsto x cofinite (𝓝 0) := by
    rintro x (rfl | ⟨n, rfl⟩)
    · exact tendsto_const_nhds
    · intro s hs
      rw [mem_map, mem_cofinite]
      have h0 : (0 : ℝ) ∈ s := mem_of_mem_nhds hs
      refine (finite_singleton n).subset fun k hk ↦ ?_
      by_contra hkn
      have hne : k ≠ n := fun h ↦ hkn (h ▸ mem_singleton n)
      apply hk
      simpa [u, hne] using h0
  have hu_inj : Function.Injective u := by
    intro i j hij
    by_contra hne
    have hval := congrFun hij i
    simp only [u, ↓reduceIte, hne, one_div, inv_eq_zero] at hval
    have hpos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    exact hpos.ne' hval
  have hX_inf : Infinite ↥X :=
    Infinite.of_injective (fun n : ℕ ↦ (⟨u n, Or.inr ⟨n, rfl⟩⟩ : ↥X)) fun i j h ↦
      hu_inj (congrArg Subtype.val h)
  exact ⟨hX_inf, cellularity_eq_and_cellularityHat_of_isCompact_zeroAtInfty_pointwise hX_comp hX0⟩

/-- Positive witness for `topologicalWeight_isCompact_pointwiseContinuousMap_le`: the singleton
compact set $\{\mathrm{const}\,[0, 1]\,0\} \subseteq C_p([0, 1], \mathbb{R})$ satisfies the
density bound $w(K) \le d([0, 1]) \cdot \aleph_0$. -/
theorem topologicalWeight_compact_pointwiseContinuousMap_unitInterval_witness :
    let K : Set (PointwiseContinuousMap unitInterval ℝ) :=
      {PointwiseContinuousMap.const unitInterval 0}
    topologicalWeight ↥K ≤ topologicalDensity unitInterval * Cardinal.aleph0 :=
  topologicalWeight_isCompact_pointwiseContinuousMap_le isCompact_singleton

end Witnesses

end Papers.arxiv_2406_05705
