module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Calderón, E. Villar-Sepúlveda,
   "Unifying topological entropy notions for piecewise continuous maps on the interval",
   arXiv:2404.10867, https://arxiv.org/abs/2404.10867. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_10867.EntropyDef
public import Papers.arxiv_2404_10867.PiecewiseRefinement

import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Coincidence with AKM Entropy and Entropy of Iterates

Formalization of `Theorem \ref{ENTROPY}(1)` (`main.tex:146, 574`), `Lemma \ref{PROP.ENTROPY.4}` /
`Theorem \ref{ENTROPY}(4)` (`main.tex:149, 614-668`), and the bundled `Theorem \ref{ENTROPY}`
(`main.tex:143-156`) of *Unifying topological entropy notions for piecewise continuous maps on the
interval* (`arXiv:2404.10867`).

## Main declarations

- `Papers.arxiv_2404_10867.pcEntropy_le_akmEntropy`: for every `PcMap` `f`,
  `pcEntropy f Set.univ ≤ Dynamics.akmEntropy f Set.univ`.
- `Papers.arxiv_2404_10867.akmEntropy_le_pcEntropy_of_continuous`,
  `Papers.arxiv_2404_10867.pcEntropy_eq_akmEntropy_of_continuous`:
  `Theorem \ref{ENTROPY}(1)` (`main.tex:146, 574`): if `Continuous f`, then
  `pcEntropy f Set.univ = Dynamics.akmEntropy f Set.univ` (even without assuming
  `f.boundarySet = ∅`).
- `Papers.arxiv_2404_10867.entropyOf_iterate_zero`,
  `Papers.arxiv_2404_10867.entropyOf_iterate_le_mul`,
  `Papers.arxiv_2404_10867.mul_le_entropyOf_iterate`,
  `Papers.arxiv_2404_10867.entropyOf_iterate_eq_mul`,
  `Papers.arxiv_2404_10867.pcEntropy_iteratePcMap_eq_mul`: `Lemma \ref{PROP.ENTROPY.4}` /
  `Theorem \ref{ENTROPY}(4)` (`main.tex:149, 614-657`).

## Source correspondence

- `main.tex:146, 574` (`\label{ENTROPY}` part 1): `pcEntropy_eq_akmEntropy_of_continuous`.
- `main.tex:149, 614-657`: `entropyOf_iterate_eq_mul`,
  `pcEntropy_iteratePcMap_eq_mul`.
- `main.tex:143-156`: full 6-part theorem via `EntropyDef.lean` + this module.

## Formalization Notes

In the proof of `Lemma \ref{PROP.ENTROPY.4}`, the `main.tex:642` step uses an unproved equality
`sup_{ε > 0} h_top(f^k, ℬ(ε)) = h_top(f^k, ℬ)`. We prove the lower bound rigorously via the
one-sided limits along `f.critRefinement` and a greedy `L`-block argument giving
`h_top(f^k, ℬ) ≤ h_top(f^k, ℬ(ε)) + log 2 / L` for every `L ≥ 1` (Section 6 erratum-free proof).
-/

public section

namespace Papers.arxiv_2404_10867

open Filter Function Set Topology
open scoped Topology

section Helpers

private lemma mem_pcDynCover_iff_of_pos {α : Type*} {g : α → α} {Δ : Set α}
    {𝒞 : Set (Set α)} {m : ℕ} (hm : 1 ≤ m) {E : Set α} :
    E ∈ pcDynCover g Δ 𝒞 m ↔
      E.Nonempty ∧
        ∃ C : Fin m → Set α, (∀ j, C j ∈ 𝒞) ∧
          E = ⋂ j : Fin m, (g^[j.1]) ⁻¹' (C j \ Δ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  rw [pcDynCover_succ_eq_pcBigJoin, mem_pcBigJoin_iff]
  constructor
  · rintro ⟨hne, B, hB, rfl⟩
    choose D hD hDeq using fun j ↦ (mem_pcPreimage_iff.mp (hB j)).2
    choose C hC hCeq using fun j ↦ (mem_pcSdiff_iff.mp (hD j)).2
    refine ⟨hne, C, hC, ?_⟩
    ext x
    simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_sdiff]
    refine forall_congr' fun j ↦ ?_
    rw [← hDeq j, ← hCeq j]
    rfl
  · rintro ⟨hne, C, hC, rfl⟩
    refine ⟨hne, fun j ↦ (g^[j.1]) ⁻¹' (C j \ Δ), fun j ↦ ?_, rfl⟩
    have hne_j : ((g^[j.1]) ⁻¹' (C j \ Δ)).Nonempty := hne.mono (Set.iInter_subset _ j)
    obtain ⟨x, hx⟩ := hne_j
    exact mem_pcPreimage_iff.mpr ⟨⟨x, hx⟩, C j \ Δ,
      mem_pcSdiff_iff.mpr ⟨⟨g^[j.1] x, hx⟩, C j, hC j, rfl⟩, rfl⟩

private lemma univ_regularPoints_nonempty {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    (Set.univ ∩ regularPointsOf f f.boundarySet).Nonempty := by
  simpa [f.regularPoints_eq] using f.nonempty_regularPoints

private lemma univ_regularPoints_mapsTo {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    MapsTo f (Set.univ ∩ regularPointsOf f f.boundarySet)
      (Set.univ ∩ regularPointsOf f f.boundarySet) := by
  simpa using mapsTo_regularPointsOf f f.boundarySet

private lemma relOpenCover_ball {α : Type*} [MetricSpace α] [Nonempty α] {δ : ℝ} (hδ : 0 < δ) :
    IsRelOpenCover (Set.univ : Set α) Set.univ
      (Set.range (fun z : α ↦ Metric.ball z δ)) := by
  rw [isRelOpenCover_univ_iff, isPcCover_iff, isCollection_iff]
  refine ⟨⟨?_, ?_, fun x _ ↦ ?_⟩, ?_⟩
  · rintro ⟨z, hz⟩
    exact Set.notMem_empty z (hz ▸ Metric.mem_ball_self hδ)
  · exact ⟨Metric.ball (Classical.arbitrary α) δ, Classical.arbitrary α, rfl⟩
  · exact Set.mem_sUnion.mpr ⟨Metric.ball x δ, ⟨x, rfl⟩, Metric.mem_ball_self hδ⟩
  · rintro _ ⟨z, rfl⟩
    exact Metric.isOpen_ball

end Helpers

section AKMCoincidence

/-- For every `PcMap` `f`, `pcEntropy f Set.univ ≤ Dynamics.akmEntropy f Set.univ`. -/
theorem pcEntropy_le_akmEntropy {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    pcEntropy f Set.univ ≤ Dynamics.akmEntropy f Set.univ := by
  rw [pcEntropy_def, entropyOf_def]
  refine iSup₂_le fun 𝒞 h𝒞 ↦ ?_
  have h𝒞' := isRelOpenCover_univ_iff.mp h𝒞
  have h𝒞open : Dynamics.IsOpenCover (Set.univ : Set (Set.Icc a b)) 𝒞 :=
    ⟨h𝒞'.2, (isPcCover_iff.mp h𝒞'.1).2.2⟩
  have hne := univ_regularPoints_nonempty f
  have hmap := univ_regularPoints_mapsTo f
  have h𝒞fin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet) 𝒞 < ⊤ :=
    (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left 𝒞).trans_lt
      (h𝒞.subcoverMincard_lt_top isCompact_univ)
  have hUfin : Dynamics.subcoverMincard (Set.univ : Set (Set.Icc a b)) 𝒞 < ⊤ :=
    Dynamics.subcoverMincard_lt_top_of_isCompact isCompact_univ h𝒞open
  have hUne : (Set.univ : Set (Set.Icc a b)).Nonempty :=
    ⟨PcMap.leftEnd (hab := hab), Set.mem_univ _⟩
  rw [coe_coverEntropyOf_eq_akmCoverEntropy hne hmap h𝒞fin,
    Dynamics.akmCoverEntropy_eq_sInf hne hmap h𝒞fin]
  have hle_sInf :
      sInf ((fun n : ℕ ↦
        Dynamics.akmLogSubcoverSeq f (Set.univ ∩ regularPointsOf f f.boundarySet) 𝒞 n /
          (n : ℝ)) '' Set.Ici 1) ≤
      sInf ((fun n : ℕ ↦
        Dynamics.akmLogSubcoverSeq f Set.univ 𝒞 n / (n : ℝ)) '' Set.Ici 1) := by
    refine le_of_tendsto_of_tendsto (Dynamics.tendsto_akmLogSubcoverSeq_div hne hmap h𝒞fin)
      (Dynamics.tendsto_akmLogSubcoverSeq_div hUne (mapsTo_univ f _) hUfin)
      (eventually_atTop.mpr ⟨1, fun n _ ↦ ?_⟩)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    simp only [Dynamics.akmLogSubcoverSeq_apply]
    have hlt_U : Dynamics.subcoverMincard (Set.univ : Set (Set.Icc a b))
        (Dynamics.dynSetCover f 𝒞 n) < ⊤ :=
      Dynamics.subcoverMincard_dynSetCover_lt_top (mapsTo_univ f _) hUfin n
    have hle_card :
        Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
            (Dynamics.dynSetCover f 𝒞 n) ≤
          Dynamics.subcoverMincard (Set.univ : Set (Set.Icc a b))
            (Dynamics.dynSetCover f 𝒞 n) :=
      Dynamics.subcoverMincard_mono_subset (Set.subset_univ _) _
    have hlt_reg : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
        (Dynamics.dynSetCover f 𝒞 n) < ⊤ := hle_card.trans_lt hlt_U
    have hpos : (0 : ℝ) <
        ((Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
          (Dynamics.dynSetCover f 𝒞 n)).toNat : ℝ) := by
      refine Nat.cast_pos.mpr (ENat.toNat_pos ?_ hlt_reg.ne)
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (Dynamics.one_le_subcoverMincard_iff.mpr hne))
    exact Real.log_le_log hpos (Nat.cast_le.mpr (ENat.toNat_le_toNat hle_card hlt_U.ne))
  have hcoe :
      ((sInf ((fun n : ℕ ↦
        Dynamics.akmLogSubcoverSeq f Set.univ 𝒞 n / (n : ℝ)) '' Set.Ici 1) : ℝ) : EReal) =
      Dynamics.akmCoverEntropy f Set.univ 𝒞 :=
    (Dynamics.akmCoverEntropy_eq_sInf hUne (mapsTo_univ f _) hUfin).symm
  exact (EReal.coe_le_coe_iff.mpr hle_sInf).trans
    (hcoe.le.trans (le_iSup₂ (f := fun (𝒰 : Set (Set (Set.Icc a b)))
      (_ : Dynamics.IsOpenCover Set.univ 𝒰) ↦ Dynamics.akmCoverEntropy f Set.univ 𝒰) 𝒞 h𝒞open))

/-- For every continuous `PcMap` `f`, `Dynamics.akmEntropy f Set.univ ≤ pcEntropy f Set.univ`
(even without assuming `f.boundarySet = ∅`). -/
theorem akmEntropy_le_pcEntropy_of_continuous {a b : ℝ} {hab : a < b} {f : PcMap hab}
    (hf : Continuous f) :
    Dynamics.akmEntropy f Set.univ ≤ pcEntropy f Set.univ := by
  classical
  rw [Dynamics.akmEntropy_def, pcEntropy_def]
  refine iSup₂_le fun 𝒰 h𝒰 ↦ ?_
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric_sUnion isCompact_univ h𝒰.1 h𝒰.2
  have : Nonempty (Set.Icc a b) := ⟨PcMap.leftEnd (hab := hab)⟩
  let ℬ : Set (Set (Set.Icc a b)) := Set.range (fun z : Set.Icc a b ↦ Metric.ball z (δ / 3))
  have hℬ : IsRelOpenCover (Set.univ : Set (Set.Icc a b)) Set.univ ℬ :=
    relOpenCover_ball (by positivity : 0 < δ / 3)
  have hne := univ_regularPoints_nonempty f
  have hmap := univ_regularPoints_mapsTo f
  have hℬfin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet) ℬ < ⊤ :=
    (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left ℬ).trans_lt
      (hℬ.subcoverMincard_lt_top isCompact_univ)
  have hUfin : Dynamics.subcoverMincard (Set.univ : Set (Set.Icc a b)) 𝒰 < ⊤ :=
    Dynamics.subcoverMincard_lt_top_of_isCompact isCompact_univ h𝒰
  have hUne : (Set.univ : Set (Set.Icc a b)).Nonempty :=
    ⟨PcMap.leftEnd (hab := hab), Set.mem_univ _⟩
  have hcard_le : ∀ n : ℕ, 1 ≤ n →
      Dynamics.subcoverMincard (Set.univ : Set (Set.Icc a b)) (Dynamics.dynSetCover f 𝒰 n) ≤
        Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
          (pcDynCover f f.boundarySet ℬ n) := by
    intro n hn
    have hlt : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
        (pcDynCover f f.boundarySet ℬ n) < ⊤ :=
      subcoverMincard_pcDynCover_lt_top_of_mapsTo (Δ := f.boundarySet)
        (mapsTo_univ f _) (hℬ.subcoverMincard_lt_top isCompact_univ) n
    obtain ⟨G, hGℬ, hGcov, hGcard⟩ := (Dynamics.subcoverMincard_finite_iff _ _).mp hlt
    let G' : Finset (Set (Set.Icc a b)) := G.filter fun E ↦ E.Nonempty
    have hG'cov : Set.univ ∩ regularPointsOf f f.boundarySet ⊆ ⋃ E ∈ G', E := by
      intro x hx
      obtain ⟨E, hEG, hxE⟩ := Set.mem_iUnion₂.mp (hGcov hx)
      exact Set.mem_iUnion₂.mpr ⟨E, Finset.mem_filter.mpr ⟨hEG, ⟨x, hxE⟩⟩, hxE⟩
    have hlift : ∀ E : G', ∃ F ∈ Dynamics.dynSetCover f 𝒰 n, closure E.1 ⊆ F := by
      rintro ⟨E, hEG'⟩
      have hEG : E ∈ G := (Finset.mem_filter.mp hEG').1
      rcases (mem_pcDynCover_iff_of_pos hn).mp (hGℬ hEG) with ⟨_, B, hBℬ, rfl⟩
      choose z hz_eq using fun j : Fin n ↦ hBℬ j
      choose U hU𝒰 hUsub using fun j : Fin n ↦ hleb (z j) (Set.mem_univ _)
      refine ⟨⋂ j : Fin n, (f^[j.1]) ⁻¹' U j,
        by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
          exact Dynamics.mem_dynSetCover_succ_iff.mpr ⟨U, hU𝒰, rfl⟩,
        fun x hx ↦ Set.mem_iInter.mpr fun j ↦ ?_⟩
      have hclosed : IsClosed ((f^[j.1]) ⁻¹' Metric.closedBall (z j) (δ / 3)) :=
        Metric.isClosed_closedBall.preimage (hf.iterate j.1)
      have hsub_clo : ⋂ k : Fin n, (f^[k.1]) ⁻¹' (B k \ f.boundarySet) ⊆
          (f^[j.1]) ⁻¹' Metric.closedBall (z j) (δ / 3) := fun y hy ↦ by
        have hyj := (Set.mem_iInter.mp hy j).1
        rw [← hz_eq j] at hyj
        exact Metric.ball_subset_closedBall hyj
      have hsub_ball : Metric.closedBall (z j) (δ / 3) ⊆ Metric.ball (z j) δ :=
        Metric.closedBall_subset_ball (by linarith)
      exact hUsub j (hsub_ball (hclosed.closure_subset_iff.mpr hsub_clo hx))
    choose φ hφ𝒰 hφclo using hlift
    let H : Finset (Set (Set.Icc a b)) := G'.attach.image φ
    have hHU : (H : Set (Set (Set.Icc a b))) ⊆ Dynamics.dynSetCover f 𝒰 n := by
      intro F hF
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hF) with ⟨E, _, rfl⟩
      exact hφ𝒰 E
    have hclosed_union : IsClosed (⋃ E ∈ G', closure E) :=
      G'.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closure
    have hreg_sub : f.regularPoints ⊆ ⋃ E ∈ G', closure E := fun x hx ↦ by
      have hx' : x ∈ Set.univ ∩ regularPointsOf f f.boundarySet :=
        ⟨Set.mem_univ x, f.regularPoints_eq ▸ hx⟩
      obtain ⟨E, hEG', hxE⟩ := Set.mem_iUnion₂.mp (hG'cov hx')
      exact Set.mem_iUnion₂.mpr ⟨E, hEG', subset_closure hxE⟩
    have huniv_sub : (Set.univ : Set (Set.Icc a b)) ⊆ ⋃ E ∈ G', closure E := by
      simpa only [f.dense_regularPoints.closure_eq] using
        hclosed_union.closure_subset_iff.mpr hreg_sub
    have hHcov : (Set.univ : Set (Set.Icc a b)) ⊆ ⋃ F ∈ H, F := fun x hx ↦ by
      obtain ⟨E, hEG', hxclo⟩ := Set.mem_iUnion₂.mp (huniv_sub hx)
      exact Set.mem_iUnion₂.mpr
        ⟨φ ⟨E, hEG'⟩, Finset.mem_image_of_mem φ (Finset.mem_attach G' ⟨E, hEG'⟩),
          hφclo ⟨E, hEG'⟩ hxclo⟩
    refine (Dynamics.subcoverMincard_le_card hHU hHcov).trans ?_
    calc
      (H.card : ℕ∞) ≤ (G'.attach.card : ℕ∞) := WithTop.coe_le_coe.mpr Finset.card_image_le
      _ = (G'.card : ℕ∞) := by simp
      _ ≤ (G.card : ℕ∞) := WithTop.coe_le_coe.mpr (Finset.card_filter_le G _)
      _ = Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
            (pcDynCover f f.boundarySet ℬ n) := hGcard
  have hle_sInf :
      sInf ((fun n : ℕ ↦ Dynamics.akmLogSubcoverSeq f Set.univ 𝒰 n / (n : ℝ)) '' Set.Ici 1) ≤
        coverEntropyOf f f.boundarySet Set.univ ℬ := by
    refine le_of_tendsto_of_tendsto
      (Dynamics.tendsto_akmLogSubcoverSeq_div hUne (mapsTo_univ f _) hUfin)
      (tendsto_coverEntropyOf hne hmap hℬfin) (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
    rw [Dynamics.akmLogSubcoverSeq_apply]
    have hℬn : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
        (pcDynCover f f.boundarySet ℬ n) < ⊤ :=
      subcoverMincard_pcDynCover_lt_top_of_mapsTo (Δ := f.boundarySet)
        (mapsTo_univ f _) (hℬ.subcoverMincard_lt_top isCompact_univ) n
    have hUn : Dynamics.subcoverMincard (Set.univ : Set (Set.Icc a b))
        (Dynamics.dynSetCover f 𝒰 n) < ⊤ := (hcard_le n hn).trans_lt hℬn
    have hpos : (0 : ℝ) <
        ((Dynamics.subcoverMincard (Set.univ : Set (Set.Icc a b))
          (Dynamics.dynSetCover f 𝒰 n)).toNat : ℝ) := by
      refine Nat.cast_pos.mpr (ENat.toNat_pos ?_ hUn.ne)
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (Dynamics.one_le_subcoverMincard_iff.mpr hUne))
    exact Real.log_le_log hpos (Nat.cast_le.mpr (ENat.toNat_le_toNat (hcard_le n hn) hℬn.ne))
  rw [Dynamics.akmCoverEntropy_eq_sInf hUne (mapsTo_univ f _) hUfin]
  exact (EReal.coe_le_coe_iff.mpr hle_sInf).trans
    (coe_coverEntropyOf_le_entropyOf f f.boundarySet Set.univ hℬ)

/-- `Theorem \ref{ENTROPY}(1)` (`main.tex:146, 574`): for any continuous `PcMap` `f`,
`pcEntropy f Set.univ` coincides with the Adler--Konheim--McAndrew entropy
`Dynamics.akmEntropy f Set.univ`. -/
theorem pcEntropy_eq_akmEntropy_of_continuous {a b : ℝ} {hab : a < b} {f : PcMap hab}
    (hf : Continuous f) :
    pcEntropy f Set.univ = Dynamics.akmEntropy f Set.univ :=
  le_antisymm (pcEntropy_le_akmEntropy f) (akmEntropy_le_pcEntropy_of_continuous hf)

end AKMCoincidence

section IterateEntropyZeroAndUpper

/-- `Lemma \ref{PROP.ENTROPY.4}` / `Theorem \ref{ENTROPY}(4)` (`main.tex:149, 614`), base case
`k = 0`: `entropyOf (f^[0]) (f.iterBoundarySet 0) Set.univ = 0`. -/
theorem entropyOf_iterate_zero {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    entropyOf (f^[0]) (f.iterBoundarySet 0) Set.univ = 0 := by
  have hle : ∀ (𝒞 : Set (Set (Set.Icc a b))), IsRelOpenCover Set.univ Set.univ 𝒞 →
      coverEntropyOf (f^[0]) (f.iterBoundarySet 0) Set.univ 𝒞 ≤ 0 := by
    intro 𝒞 h𝒞
    have hne : (Set.univ ∩ regularPointsOf (f^[0]) (f.iterBoundarySet 0)).Nonempty := by
      refine ⟨PcMap.leftEnd (hab := hab), Set.mem_univ _, ?_⟩
      simp [f.iterBoundarySet_zero]
    have hmap : MapsTo (f^[0]) (Set.univ ∩ regularPointsOf (f^[0]) (f.iterBoundarySet 0))
        (Set.univ ∩ regularPointsOf (f^[0]) (f.iterBoundarySet 0)) := by
      simp [mapsTo_id]
    have h𝒞fin : Dynamics.subcoverMincard
        (Set.univ ∩ regularPointsOf (f^[0]) (f.iterBoundarySet 0)) 𝒞 < ⊤ :=
      (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left 𝒞).trans_lt
        (h𝒞.subcoverMincard_lt_top isCompact_univ)
    have htend := tendsto_coverEntropyOf hne hmap h𝒞fin
    have hbound : ∀ n : ℕ, 1 ≤ n →
        Real.log ((Dynamics.subcoverMincard
          (Set.univ ∩ regularPointsOf (f^[0]) (f.iterBoundarySet 0))
          (pcDynCover (f^[0]) (f.iterBoundarySet 0) 𝒞 n)).toNat : ℝ) / (n : ℝ) ≤
          Real.log ((Dynamics.subcoverMincard Set.univ 𝒞).toNat : ℝ) / (n : ℝ) := by
      intro n hn
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      have h𝒞sub : 𝒞 ⊆ pcDynCover (f^[0]) (f.iterBoundarySet 0) 𝒞 n := by
        intro C hC
        have h𝒞pc := isPcCover_iff.mp (isRelOpenCover_iff.mp h𝒞).1
        have hCne : C.Nonempty :=
          Set.nonempty_iff_ne_empty.mpr fun h0 ↦ (isCollection_iff.mp h𝒞pc.1) (h0 ▸ hC)
        refine (mem_pcDynCover_iff_of_pos hn).mpr ⟨hCne, fun _ ↦ C, fun _ ↦ hC, ?_⟩
        have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        ext x
        simp [f.iterBoundarySet_zero]
      have hcard_le :
          Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf (f^[0]) (f.iterBoundarySet 0))
              (pcDynCover (f^[0]) (f.iterBoundarySet 0) 𝒞 n) ≤
            Dynamics.subcoverMincard Set.univ 𝒞 :=
        (subcoverMincard_antitone_right h𝒞sub).trans (Dynamics.subcoverMincard_mono_subset
          Set.inter_subset_left 𝒞)
      have hU_lt : Dynamics.subcoverMincard Set.univ 𝒞 < ⊤ :=
        h𝒞.subcoverMincard_lt_top isCompact_univ
      have hlt : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf (f^[0]) (f.iterBoundarySet 0))
          (pcDynCover (f^[0]) (f.iterBoundarySet 0) 𝒞 n) < ⊤ := hcard_le.trans_lt hU_lt
      have hpos : (0 : ℝ) <
          ((Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf (f^[0]) (f.iterBoundarySet 0))
            (pcDynCover (f^[0]) (f.iterBoundarySet 0) 𝒞 n)).toNat : ℝ) := by
        refine Nat.cast_pos.mpr (ENat.toNat_pos ?_ hlt.ne)
        exact ne_of_gt (lt_of_lt_of_le zero_lt_one (Dynamics.one_le_subcoverMincard_iff.mpr hne))
      exact Real.log_le_log hpos (Nat.cast_le.mpr (ENat.toNat_le_toNat hcard_le hU_lt.ne))
    have hconst : Tendsto (fun n : ℕ ↦
        Real.log ((Dynamics.subcoverMincard Set.univ 𝒞).toNat : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact le_of_tendsto_of_tendsto htend hconst (eventually_atTop.mpr ⟨1, hbound⟩)
  have hcov : IsRelOpenCover (Set.univ : Set (Set.Icc a b)) Set.univ {Set.univ} := by
    rw [isRelOpenCover_univ_iff, isPcCover_iff, isCollection_iff]
    refine ⟨⟨fun h ↦ ?_, ⟨Set.univ, rfl⟩,
        fun x _ ↦ Set.mem_sUnion.mpr ⟨Set.univ, rfl, trivial⟩⟩,
      fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ isOpen_univ⟩
    exact absurd (Set.mem_univ (PcMap.leftEnd (hab := hab))) (by simp [h.symm])
  refine le_antisymm ?_ ?_
  · rw [entropyOf_def]
    exact iSup₂_le fun 𝒞 h𝒞 ↦ EReal.coe_le_coe_iff.mpr (hle 𝒞 h𝒞)
  · exact le_trans (EReal.coe_nonneg.mpr (coverEntropyOf_nonneg _ _ _ _))
      (coe_coverEntropyOf_le_entropyOf (f^[0]) (f.iterBoundarySet 0) Set.univ hcov)

/-- `Lemma \ref{PROP.ENTROPY.4}` (`main.tex:618-631`), upper bound for `k ≥ 1`:
`entropyOf (f^[k]) (f.iterBoundarySet k) Set.univ ≤ (k : EReal) * pcEntropy f Set.univ`. -/
theorem entropyOf_iterate_le_mul {a b : ℝ} {hab : a < b} (f : PcMap hab) {k : ℕ} (hk : 1 ≤ k) :
    entropyOf (f^[k]) (f.iterBoundarySet k) Set.univ ≤ (k : EReal) * pcEntropy f Set.univ := by
  rw [entropyOf_def, pcEntropy_def]
  refine iSup₂_le fun 𝒞 h𝒞 ↦ ?_
  have href : ∀ n : ℕ, 1 ≤ n →
      Dynamics.IsCoverRefinement (pcDynCover f f.boundarySet 𝒞 (n * k))
        (pcDynCover (f^[k]) (f.iterBoundarySet k) 𝒞 n) := by
    intro n hn E hE
    rcases (mem_pcDynCover_iff_of_pos (Nat.mul_pos hn hk)).mp hE with ⟨⟨x₀, hx₀⟩, C, hC, rfl⟩
    let A : Fin n → Set (Set.Icc a b) := fun j ↦
      C ⟨j.1 * k, Nat.mul_lt_mul_of_pos_right j.isLt hk⟩
    have hA : ∀ j, A j ∈ 𝒞 := fun j ↦ hC _
    let F : Set (Set.Icc a b) := ⋂ j : Fin n, ((f^[k])^[j.1]) ⁻¹' (A j \ f.iterBoundarySet k)
    have hsub : ⋂ ℓ : Fin (n * k), (f^[ℓ.1]) ⁻¹' (C ℓ \ f.boundarySet) ⊆ F := fun x hx ↦ by
      refine Set.mem_iInter.mpr fun j ↦ ?_
      have hmul : (f^[k])^[j.1] x = f^[j.1 * k] x := by rw [← Function.iterate_mul, mul_comm]
      rw [Set.mem_preimage, hmul]
      have hjlt : j.1 * k < n * k := Nat.mul_lt_mul_of_pos_right j.isLt hk
      refine ⟨(Set.mem_iInter.mp hx ⟨j.1 * k, hjlt⟩).1, fun hbd ↦ ?_⟩
      rcases f.mem_iterBoundarySet_iff.mp hbd with ⟨r, hrk, hrbd⟩
      have hsum : j.1 * k + r < n * k :=
        (Nat.add_lt_add_left hrk (j.1 * k)).trans_le
          (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k j.isLt)
      have hxsum := Set.mem_iInter.mp hx ⟨j.1 * k + r, hsum⟩
      have hnot : f^[j.1 * k + r] x ∉ f.boundarySet := hxsum.2
      rw [add_comm, Function.iterate_add_apply] at hnot
      exact hnot hrbd
    refine ⟨F, (mem_pcDynCover_iff_of_pos hn).mpr ⟨⟨x₀, hsub hx₀⟩, A, hA, rfl⟩, hsub⟩
  have hne_f := univ_regularPoints_nonempty f
  have hmap_f := univ_regularPoints_mapsTo f
  have h𝒞fin_f : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet) 𝒞 < ⊤ :=
    (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left 𝒞).trans_lt
      (h𝒞.subcoverMincard_lt_top isCompact_univ)
  have hreg_eq :
      regularPointsOf (f^[k]) (f.iterBoundarySet k) = regularPointsOf f f.boundarySet := by
    rw [f.regularPoints_iterate hk, f.regularPoints_eq]
  have hne_k : (Set.univ ∩ regularPointsOf (f^[k]) (f.iterBoundarySet k)).Nonempty :=
    hreg_eq ▸ hne_f
  have hmap_k : MapsTo (f^[k]) (Set.univ ∩ regularPointsOf (f^[k]) (f.iterBoundarySet k))
      (Set.univ ∩ regularPointsOf (f^[k]) (f.iterBoundarySet k)) :=
    hreg_eq ▸ hmap_f.iterate k
  have h𝒞fin_k : Dynamics.subcoverMincard
      (Set.univ ∩ regularPointsOf (f^[k]) (f.iterBoundarySet k)) 𝒞 < ⊤ := hreg_eq ▸ h𝒞fin_f
  have htend_k := tendsto_coverEntropyOf hne_k hmap_k h𝒞fin_k
  have htend_f : Tendsto (fun n : ℕ ↦
      (k : ℝ) * (Real.log ((Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
        (pcDynCover f f.boundarySet 𝒞 (n * k))).toNat : ℝ) / ((n * k : ℕ) : ℝ))) atTop
      (𝓝 ((k : ℝ) * pcCoverEntropy f Set.univ 𝒞)) := by
    have hmul : Tendsto (fun n : ℕ ↦ n * k) atTop atTop :=
      tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun n hn ↦ by nlinarith⟩
    rw [pcCoverEntropy_def]
    exact tendsto_const_nhds.mul ((tendsto_coverEntropyOf hne_f hmap_f h𝒞fin_f).comp hmul)
  have hcov_le :
      coverEntropyOf (f^[k]) (f.iterBoundarySet k) Set.univ 𝒞 ≤
        (k : ℝ) * pcCoverEntropy f Set.univ 𝒞 := by
    refine le_of_tendsto_of_tendsto htend_k htend_f (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
    have hle_card :
        Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf (f^[k]) (f.iterBoundarySet k))
            (pcDynCover (f^[k]) (f.iterBoundarySet k) 𝒞 n) ≤
          Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
            (pcDynCover f f.boundarySet 𝒞 (n * k)) := by
      rw [hreg_eq]
      exact (href n hn).subcoverMincard_le _
    have hlt_f : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
        (pcDynCover f f.boundarySet 𝒞 (n * k)) < ⊤ :=
      subcoverMincard_pcDynCover_lt_top_of_mapsTo (Δ := f.boundarySet)
        (mapsTo_univ f _) (h𝒞.subcoverMincard_lt_top isCompact_univ) (n * k)
    have hlt_k : Dynamics.subcoverMincard
        (Set.univ ∩ regularPointsOf (f^[k]) (f.iterBoundarySet k))
        (pcDynCover (f^[k]) (f.iterBoundarySet k) 𝒞 n) < ⊤ := hle_card.trans_lt hlt_f
    have hpos : (0 : ℝ) < ((Dynamics.subcoverMincard
        (Set.univ ∩ regularPointsOf (f^[k]) (f.iterBoundarySet k))
        (pcDynCover (f^[k]) (f.iterBoundarySet k) 𝒞 n)).toNat : ℝ) := by
      refine Nat.cast_pos.mpr (ENat.toNat_pos ?_ hlt_k.ne)
      exact ne_of_gt (lt_of_lt_of_le zero_lt_one (Dynamics.one_le_subcoverMincard_iff.mpr hne_k))
    have hlog : Real.log ((Dynamics.subcoverMincard
          (Set.univ ∩ regularPointsOf (f^[k]) (f.iterBoundarySet k))
          (pcDynCover (f^[k]) (f.iterBoundarySet k) 𝒞 n)).toNat : ℝ) ≤
        Real.log ((Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f f.boundarySet)
          (pcDynCover f f.boundarySet 𝒞 (n * k))).toNat : ℝ) :=
      Real.log_le_log hpos (Nat.cast_le.mpr (ENat.toNat_le_toNat hle_card hlt_f.ne))
    have hdiv := div_le_div_of_nonneg_right hlog (Nat.cast_nonneg n)
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    refine hdiv.trans_eq ?_
    push_cast
    field_simp [hk_ne]
  have h1 :
      ((coverEntropyOf (f^[k]) (f.iterBoundarySet k) Set.univ 𝒞 : ℝ) : EReal) ≤
        ((k : ℝ) : EReal) * ((pcCoverEntropy f Set.univ 𝒞 : ℝ) : EReal) := by
    rw [← EReal.coe_mul]
    exact EReal.coe_le_coe_iff.mpr hcov_le
  rw [pcCoverEntropy_def] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left
    (coe_coverEntropyOf_le_entropyOf f f.boundarySet Set.univ h𝒞)
    (by simp : (0 : EReal) ≤ (k : EReal)))

end IterateEntropyZeroAndUpper

section OneSidedLimitsAndBlocks

private lemma isPreconnected_Ioo_Icc {a b : ℝ} (u v : Set.Icc a b) :
    IsPreconnected (Set.Ioo u v) := by
  by_cases huv : u < v
  · have hab : a ≤ b := u.2.1.trans u.2.2
    let φ : ℝ → Set.Icc a b := fun t ↦ ⟨min b (max a t),
      ⟨le_min hab (le_max_left _ _), min_le_left _ _⟩⟩
    have hφcont : Continuous φ :=
      (continuous_const.min (continuous_const.max continuous_id)).subtype_mk _
    have himg : φ '' Set.Ioo (u : ℝ) v = Set.Ioo u v := by
      ext z
      simp only [Set.mem_image, Set.mem_Ioo]
      constructor
      · rintro ⟨t, ⟨hut, htv⟩, rfl⟩
        have hmin : min b (max a t) = t := by
          rw [max_eq_right (u.2.1.trans hut.le), min_eq_right (htv.le.trans v.2.2)]
        exact ⟨Subtype.coe_lt_coe.mp (by dsimp [φ]; rw [hmin]; exact hut),
          Subtype.coe_lt_coe.mp (by dsimp [φ]; rw [hmin]; exact htv)⟩
      · rintro ⟨huz, hzv⟩
        refine ⟨(z : ℝ), ⟨Subtype.coe_lt_coe.mpr huz, Subtype.coe_lt_coe.mpr hzv⟩,
          Subtype.ext ?_⟩
        dsimp [φ]
        rw [max_eq_right z.2.1, min_eq_right z.2.2]
    rw [← himg]
    exact isPreconnected_Ioo.image φ hφcont.continuousOn
  · have hmt : Set.Ioo u v = ∅ := Set.Ioo_eq_empty huv
    rw [hmt]
    exact isPreconnected_empty

private lemma iterate_mono_and_cont_on_Ioo {a b : ℝ} {hab : a < b} (f : PcMap hab)
    {m : ℕ} {u v : Set.Icc a b} (huv : u < v)
    (hdisj : Disjoint (f.critRefinement.iterBoundarySet m) (Set.Ioo u v)) :
    ∀ r ≤ m, ContinuousOn (f^[r]) (Set.Ioo u v) ∧
      (StrictMonoOn (f^[r]) (Set.Ioo u v) ∨ StrictAntiOn (f^[r]) (Set.Ioo u v)) := by
  intro r hr
  induction r with
  | zero =>
    exact ⟨continuousOn_id, Or.inl (fun _ _ _ _ h ↦ h)⟩
  | succ r ih =>
    obtain ⟨hcont_r, hmono_r⟩ := ih (Nat.le_of_lt hr)
    let g := f.critRefinement
    have hnot_bd : ∀ z ∈ Set.Ioo u v, g^[r] z ∉ g.boundarySet := fun z hz hbd ↦
      Set.disjoint_left.mp hdisj
        (g.mem_iterBoundarySet_iff.mpr ⟨r, hr, hbd⟩) hz
    have heq_f : ∀ z : Set.Icc a b, g^[r] z = f^[r] z := fun z ↦ by
      rw [funext f.critRefinement_apply]
    have hcov : Set.Ioo u v ⊆ ⋃ i : Fin g.numPieces, (f^[r]) ⁻¹' g.pieces i := fun z hz ↦ by
      have hz' : f^[r] z ∉ g.boundarySet := by rw [← heq_f z]; exact hnot_bd z hz
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (g.mem_iUnion_pieces_iff.mpr hz')
      exact Set.mem_iUnion.mpr ⟨i, hi⟩
    let mid : Set.Icc a b := ⟨((u : ℝ) + v) / 2,
      ⟨by linarith [u.2.1, v.2.1], by linarith [u.2.2, v.2.2]⟩⟩
    have hmid : mid ∈ Set.Ioo u v :=
      ⟨Subtype.coe_lt_coe.mp (by dsimp [mid]; linarith [Subtype.coe_lt_coe.mpr huv]),
       Subtype.coe_lt_coe.mp (by dsimp [mid]; linarith [Subtype.coe_lt_coe.mpr huv])⟩
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hcov hmid)
    have hsub_i0 : Set.Ioo u v ⊆ (f^[r]) ⁻¹' g.pieces i₀ := by
      have hpre : IsPreconnected (f^[r] '' Set.Ioo u v) :=
        (isPreconnected_Ioo_Icc u v).image (f^[r]) hcont_r
      let V : Set (Set.Icc a b) := ⋃ j : {j : Fin g.numPieces // j ≠ i₀}, g.pieces j.1
      have hVo : IsOpen V := isOpen_iUnion fun j ↦ g.isOpen_piece j.1
      intro z hz
      by_contra hznot
      have hz_cov := hcov hz
      rw [Set.mem_iUnion] at hz_cov
      obtain ⟨j, hzj⟩ := hz_cov
      have hji : j ≠ i₀ := fun h ↦ hznot (h ▸ hzj)
      have hsubUV : f^[r] '' Set.Ioo u v ⊆ g.pieces i₀ ∪ V := by
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨k, hwk⟩ := Set.mem_iUnion.mp (hcov hw)
        by_cases hki : k = i₀
        · exact Or.inl (hki ▸ hwk)
        · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hki⟩, hwk⟩)
      obtain ⟨w, _, hwU, hwV⟩ := hpre (g.pieces i₀) V (g.isOpen_piece i₀) hVo hsubUV
        ⟨f^[r] mid, ⟨mid, hmid, rfl⟩, hi₀⟩
        ⟨f^[r] z, ⟨z, hz, rfl⟩, Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hzj⟩⟩
      obtain ⟨k, hwk⟩ := Set.mem_iUnion.mp hwV
      exact Set.disjoint_left.mp (g.pairwise_disjoint k.2.symm) hwU hwk
    have hcont_succ : ContinuousOn (f^[r + 1]) (Set.Ioo u v) := by
      rw [Function.iterate_succ']
      have hcg : ContinuousOn (g : Set.Icc a b → Set.Icc a b) (g.pieces i₀) :=
        g.continuousOn_piece i₀
      have hcf : ContinuousOn f (g.pieces i₀) :=
        hcg.congr fun x _ ↦ (f.critRefinement_apply x).symm
      exact hcf.comp hcont_r hsub_i0
    have hmono_succ : StrictMonoOn (f^[r + 1]) (Set.Ioo u v) ∨
        StrictAntiOn (f^[r + 1]) (Set.Ioo u v) := by
      have hg_mono : StrictMonoOn f (g.pieces i₀) ∨ StrictAntiOn f (g.pieces i₀) :=
        ((isPiecewiseStrictMono_iff.mp f.isPiecewiseStrictMono_critRefinement) i₀).elim
          (fun h ↦ Or.inl fun x hx y hy hxy ↦ by
            simpa only [g, f.critRefinement_apply] using h hx hy hxy)
          (fun h ↦ Or.inr fun x hx y hy hxy ↦ by
            simpa only [g, f.critRefinement_apply] using h hx hy hxy)
      rcases hmono_r with hr_m | hr_a <;> rcases hg_mono with hg_m | hg_a
      · exact Or.inl (fun x hx y hy hxy ↦ by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact hg_m (hsub_i0 hx) (hsub_i0 hy) (hr_m hx hy hxy))
      · exact Or.inr (fun x hx y hy hxy ↦ by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact hg_a (hsub_i0 hx) (hsub_i0 hy) (hr_m hx hy hxy))
      · exact Or.inr (fun x hx y hy hxy ↦ by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact hg_m (hsub_i0 hy) (hsub_i0 hx) (hr_a hx hy hxy))
      · exact Or.inl (fun x hx y hy hxy ↦ by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact hg_a (hsub_i0 hy) (hsub_i0 hx) (hr_a hx hy hxy))
    exact ⟨hcont_succ, hmono_succ⟩

private lemma exists_tendsto_nhdsLT_of_mono_or_anti {a b : ℝ}
    {F : Set.Icc a b → Set.Icc a b} {u y : Set.Icc a b} (huy : u < y)
    (hmono : StrictMonoOn F (Set.Ioo u y) ∨ StrictAntiOn F (Set.Ioo u y)) :
    ∃ L : Set.Icc a b, Tendsto F (𝓝[<] y) (𝓝 L) := by
  let S : Set ℝ := (fun z ↦ (F z : ℝ)) '' Set.Ioo u y
  let mid : Set.Icc a b := ⟨((u : ℝ) + y) / 2,
    ⟨by linarith [u.2.1, y.2.1], by linarith [u.2.2, y.2.2]⟩⟩
  have hmid : mid ∈ Set.Ioo u y :=
    ⟨Subtype.coe_lt_coe.mp (by dsimp [mid]; linarith [Subtype.coe_lt_coe.mpr huy]),
     Subtype.coe_lt_coe.mp (by dsimp [mid]; linarith [Subtype.coe_lt_coe.mpr huy])⟩
  have hSne : S.Nonempty := ⟨(F mid : ℝ), mid, hmid, rfl⟩
  have hSbelow : BddBelow S := ⟨a, by rintro _ ⟨z, _, rfl⟩; exact (F z).2.1⟩
  have hSabove : BddAbove S := ⟨b, by rintro _ ⟨z, _, rfl⟩; exact (F z).2.2⟩
  rcases hmono with hm | ha
  · let ℓ : ℝ := sSup S
    have hℓIcc : ℓ ∈ Set.Icc a b :=
      ⟨le_trans (F mid).2.1 (le_csSup hSabove ⟨mid, hmid, rfl⟩), csSup_le hSne (by
        rintro _ ⟨z, _, rfl⟩; exact (F z).2.2)⟩
    refine ⟨⟨ℓ, hℓIcc⟩, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨_, ⟨z₁, hz₁, rfl⟩, hz1gt⟩ := (lt_csSup_iff hSabove hSne).mp (by linarith : ℓ - ε < ℓ)
    have ho : IsOpen (Set.Ioi z₁) := isOpen_lt continuous_const continuous_id
    have hmem : (Set.Ioo z₁ y : Set (Set.Icc a b)) ∈ 𝓝[<] y :=
      Filter.inter_mem (nhdsWithin_le_nhds (ho.mem_nhds hz₁.2)) self_mem_nhdsWithin
    refine Filter.mem_of_superset hmem fun z hz ↦ ?_
    have hz_mem : z ∈ Set.Ioo u y := ⟨hz₁.1.trans hz.1, hz.2⟩
    have hlt : (F z₁ : ℝ) < (F z : ℝ) := Subtype.coe_lt_coe.mpr (hm hz₁ hz_mem hz.1)
    have hle : (F z : ℝ) ≤ ℓ := le_csSup hSabove ⟨z, hz_mem, rfl⟩
    change dist (F z) ⟨ℓ, hℓIcc⟩ < ε
    rw [Subtype.dist_eq, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · let ℓ : ℝ := sInf S
    have hℓIcc : ℓ ∈ Set.Icc a b :=
      ⟨le_csInf hSne (by rintro _ ⟨z, _, rfl⟩; exact (F z).2.1),
        (csInf_le hSbelow ⟨mid, hmid, rfl⟩).trans (F mid).2.2⟩
    refine ⟨⟨ℓ, hℓIcc⟩, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨_, ⟨z₁, hz₁, rfl⟩, hz1lt⟩ := (csInf_lt_iff hSbelow hSne).mp (by linarith : ℓ < ℓ + ε)
    have ho : IsOpen (Set.Ioi z₁) := isOpen_lt continuous_const continuous_id
    have hmem : (Set.Ioo z₁ y : Set (Set.Icc a b)) ∈ 𝓝[<] y :=
      Filter.inter_mem (nhdsWithin_le_nhds (ho.mem_nhds hz₁.2)) self_mem_nhdsWithin
    refine Filter.mem_of_superset hmem fun z hz ↦ ?_
    have hz_mem : z ∈ Set.Ioo u y := ⟨hz₁.1.trans hz.1, hz.2⟩
    have hlt : (F z : ℝ) < (F z₁ : ℝ) := Subtype.coe_lt_coe.mpr (ha hz₁ hz_mem hz.1)
    have hle : ℓ ≤ (F z : ℝ) := csInf_le hSbelow ⟨z, hz_mem, rfl⟩
    change dist (F z) ⟨ℓ, hℓIcc⟩ < ε
    rw [Subtype.dist_eq, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma exists_tendsto_nhdsGT_of_mono_or_anti {a b : ℝ}
    {F : Set.Icc a b → Set.Icc a b} {y v : Set.Icc a b} (hyv : y < v)
    (hmono : StrictMonoOn F (Set.Ioo y v) ∨ StrictAntiOn F (Set.Ioo y v)) :
    ∃ L : Set.Icc a b, Tendsto F (𝓝[>] y) (𝓝 L) := by
  let S : Set ℝ := (fun z ↦ (F z : ℝ)) '' Set.Ioo y v
  let mid : Set.Icc a b := ⟨((y : ℝ) + v) / 2,
    ⟨by linarith [y.2.1, v.2.1], by linarith [y.2.2, v.2.2]⟩⟩
  have hmid : mid ∈ Set.Ioo y v :=
    ⟨Subtype.coe_lt_coe.mp (by dsimp [mid]; linarith [Subtype.coe_lt_coe.mpr hyv]),
     Subtype.coe_lt_coe.mp (by dsimp [mid]; linarith [Subtype.coe_lt_coe.mpr hyv])⟩
  have hSne : S.Nonempty := ⟨(F mid : ℝ), mid, hmid, rfl⟩
  have hSbelow : BddBelow S := ⟨a, by rintro _ ⟨z, _, rfl⟩; exact (F z).2.1⟩
  have hSabove : BddAbove S := ⟨b, by rintro _ ⟨z, _, rfl⟩; exact (F z).2.2⟩
  rcases hmono with hm | ha
  · let ℓ : ℝ := sInf S
    have hℓIcc : ℓ ∈ Set.Icc a b :=
      ⟨le_csInf hSne (by rintro _ ⟨z, _, rfl⟩; exact (F z).2.1),
        (csInf_le hSbelow ⟨mid, hmid, rfl⟩).trans (F mid).2.2⟩
    refine ⟨⟨ℓ, hℓIcc⟩, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨_, ⟨z₁, hz₁, rfl⟩, hz1lt⟩ := (csInf_lt_iff hSbelow hSne).mp (by linarith : ℓ < ℓ + ε)
    have ho : IsOpen (Set.Iio z₁) := isOpen_lt continuous_id continuous_const
    have hmem : (Set.Ioo y z₁ : Set (Set.Icc a b)) ∈ 𝓝[>] y :=
      Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ho.mem_nhds hz₁.1))
    refine Filter.mem_of_superset hmem fun z hz ↦ ?_
    have hz_mem : z ∈ Set.Ioo y v := ⟨hz.1, hz.2.trans hz₁.2⟩
    have hlt : (F z : ℝ) < (F z₁ : ℝ) := Subtype.coe_lt_coe.mpr (hm hz_mem hz₁ hz.2)
    have hle : ℓ ≤ (F z : ℝ) := csInf_le hSbelow ⟨z, hz_mem, rfl⟩
    change dist (F z) ⟨ℓ, hℓIcc⟩ < ε
    rw [Subtype.dist_eq, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · let ℓ : ℝ := sSup S
    have hℓIcc : ℓ ∈ Set.Icc a b :=
      ⟨le_trans (F mid).2.1 (le_csSup hSabove ⟨mid, hmid, rfl⟩), csSup_le hSne (by
        rintro _ ⟨z, _, rfl⟩; exact (F z).2.2)⟩
    refine ⟨⟨ℓ, hℓIcc⟩, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨_, ⟨z₁, hz₁, rfl⟩, hz1gt⟩ := (lt_csSup_iff hSabove hSne).mp (by linarith : ℓ - ε < ℓ)
    have ho : IsOpen (Set.Iio z₁) := isOpen_lt continuous_id continuous_const
    have hmem : (Set.Ioo y z₁ : Set (Set.Icc a b)) ∈ 𝓝[>] y :=
      Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (ho.mem_nhds hz₁.1))
    refine Filter.mem_of_superset hmem fun z hz ↦ ?_
    have hz_mem : z ∈ Set.Ioo y v := ⟨hz.1, hz.2.trans hz₁.2⟩
    have hlt : (F z₁ : ℝ) < (F z : ℝ) := Subtype.coe_lt_coe.mpr (ha hz_mem hz₁ hz.2)
    have hle : (F z : ℝ) ≤ ℓ := le_csSup hSabove ⟨z, hz_mem, rfl⟩
    change dist (F z) ⟨ℓ, hℓIcc⟩ < ε
    rw [Subtype.dist_eq, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma exists_disjoint_Ioo_left {α : Type*} [LinearOrder α] {S : Set α}
    (hS : S.Finite) {a₀ y : α} (hay : a₀ < y) :
    ∃ u : α, u < y ∧ Disjoint S (Set.Ioo u y) := by
  classical
  let B : Finset α := hS.toFinset.filter (fun z ↦ z < y)
  by_cases hB : B.Nonempty
  · refine ⟨B.max' hB, (Finset.mem_filter.mp (B.max'_mem hB)).2, Set.disjoint_left.mpr ?_⟩
    intro z hzS ⟨huz, hzy⟩
    have hzB : z ∈ B := Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hzS, hzy⟩
    exact absurd (B.le_max' z hzB) huz.not_ge
  · refine ⟨a₀, hay, Set.disjoint_left.mpr fun z hzS ⟨_, hzy⟩ ↦ ?_⟩
    exact hB ⟨z, Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hzS, hzy⟩⟩

private lemma exists_disjoint_Ioo_right {α : Type*} [LinearOrder α] {S : Set α}
    (hS : S.Finite) {y b₀ : α} (hyb : y < b₀) :
    ∃ v : α, y < v ∧ Disjoint S (Set.Ioo y v) := by
  classical
  let B : Finset α := hS.toFinset.filter (fun z ↦ y < z)
  by_cases hB : B.Nonempty
  · refine ⟨B.min' hB, (Finset.mem_filter.mp (B.min'_mem hB)).2, Set.disjoint_left.mpr ?_⟩
    intro z hzS ⟨hyz, hzv⟩
    have hzB : z ∈ B := Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hzS, hyz⟩
    exact absurd (B.min'_le z hzB) hzv.not_ge
  · refine ⟨b₀, hyb, Set.disjoint_left.mpr fun z hzS ⟨hyz, _⟩ ↦ ?_⟩
    exact hB ⟨z, Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr hzS, hyz⟩⟩

private lemma exists_block_cover_data {a b : ℝ} {hab : a < b} (f : PcMap hab)
    {k L : ℕ} (hk : 1 ≤ k) (hL : 1 ≤ L) {𝒞 : Set (Set (Set.Icc a b))}
    (h𝒞 : IsRelOpenCover Set.univ Set.univ 𝒞) :
    ∃ (ε : ℝ) (C₀ : Set.Icc a b → Bool → Fin (L * k) → Set (Set.Icc a b)),
      0 < ε ∧ (∀ y σ m, C₀ y σ m ∈ 𝒞) ∧
      ∀ y ∈ f.iterBoundarySet k, ∀ t ∈ Metric.ball y ε ∩ f.regularPoints,
        ∀ m : Fin (L * k),
          (t < y → f^[m.1] t ∈ C₀ y false m) ∧ (y < t → f^[m.1] t ∈ C₀ y true m) := by
  classical
  have h𝒞' := isRelOpenCover_univ_iff.mp h𝒞
  have h𝒞pc := isPcCover_iff.mp h𝒞'.1
  obtain ⟨Cdef, hCdef⟩ := h𝒞pc.2.1
  have hside : ∀ (y : Set.Icc a b) (σ : Bool) (m : Fin (L * k)),
      ∃ (δ : ℝ) (C : Set (Set.Icc a b)), 0 < δ ∧ C ∈ 𝒞 ∧
        (σ = false → PcMap.leftEnd (hab := hab) < y →
          ∀ t ∈ Metric.ball y δ, t < y → f^[m.1] t ∈ C) ∧
        (σ = true → y < PcMap.rightEnd (hab := hab) →
          ∀ t ∈ Metric.ball y δ, y < t → f^[m.1] t ∈ C) := by
    intro y σ m
    cases σ
    · by_cases hay : PcMap.leftEnd (hab := hab) < y
      · obtain ⟨u, huy, hdisj⟩ :=
          exists_disjoint_Ioo_left (f.critRefinement.finite_iterBoundarySet (L * k)) hay
        have hm := (iterate_mono_and_cont_on_Ioo f huy hdisj m.1 (Nat.le_of_lt m.isLt)).2
        obtain ⟨limL, hlim⟩ := exists_tendsto_nhdsLT_of_mono_or_anti huy hm
        obtain ⟨C, hC𝒞, hlimC⟩ := Set.mem_sUnion.mp (h𝒞pc.2.2 (Set.mem_univ limL))
        have hnhds : (f^[m.1]) ⁻¹' C ∈ 𝓝[<] y := hlim ((h𝒞'.2 C hC𝒞).mem_nhds hlimC)
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
        exact ⟨δ, C, hδ, hC𝒞, fun _ _ t ht hty ↦ hsub ⟨ht, hty⟩, fun h ↦ Bool.noConfusion h⟩
      · exact ⟨1, Cdef, one_pos, hCdef, fun _ hlt ↦ absurd hlt hay, fun h ↦ Bool.noConfusion h⟩
    · by_cases hyb : y < PcMap.rightEnd (hab := hab)
      · obtain ⟨v, hyv, hdisj⟩ :=
          exists_disjoint_Ioo_right (f.critRefinement.finite_iterBoundarySet (L * k)) hyb
        have hm := (iterate_mono_and_cont_on_Ioo f hyv hdisj m.1 (Nat.le_of_lt m.isLt)).2
        obtain ⟨limR, hlim⟩ := exists_tendsto_nhdsGT_of_mono_or_anti hyv hm
        obtain ⟨C, hC𝒞, hlimC⟩ := Set.mem_sUnion.mp (h𝒞pc.2.2 (Set.mem_univ limR))
        have hnhds : (f^[m.1]) ⁻¹' C ∈ 𝓝[>] y := hlim ((h𝒞'.2 C hC𝒞).mem_nhds hlimC)
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
        exact ⟨δ, C, hδ, hC𝒞, fun h ↦ Bool.noConfusion h, fun _ _ t ht hyt ↦ hsub ⟨ht, hyt⟩⟩
      · exact ⟨1, Cdef, one_pos, hCdef, fun h ↦ Bool.noConfusion h, fun _ hlt ↦ absurd hlt hyb⟩
  choose δ₀ C₀ hδ₀ hC₀ hLside hRside using hside
  let Δfin : Finset (Set.Icc a b) := (f.finite_iterBoundarySet k).toFinset
  by_cases hΔ : Δfin.Nonempty
  · have hposMul : 0 < L * k := Nat.mul_pos hL hk
    let idx := Δfin ×ˢ (Finset.univ : Finset (Bool × Fin (L * k)))
    have hidx : idx.Nonempty := hΔ.product ⟨(false, ⟨0, hposMul⟩), Finset.mem_univ _⟩
    let ε : ℝ := idx.inf' hidx fun p ↦ δ₀ p.1 p.2.1 p.2.2
    have hε : 0 < ε := (Finset.lt_inf'_iff hidx).mpr fun p _ ↦ hδ₀ p.1 p.2.1 p.2.2
    refine ⟨ε, C₀, hε, hC₀, fun y hy t ht m ↦ ?_⟩
    have hyfin : y ∈ Δfin := (f.finite_iterBoundarySet k).mem_toFinset.mpr hy
    refine ⟨fun hty ↦ ?_, fun hyt ↦ ?_⟩
    · have hay : PcMap.leftEnd (hab := hab) < y := (PcMap.leftEnd_le t).trans_lt hty
      have hmem : (y, (false, m)) ∈ idx := Finset.mem_product.mpr ⟨hyfin, Finset.mem_univ _⟩
      have hle : ε ≤ δ₀ y false m := Finset.inf'_le (fun p ↦ δ₀ p.1 p.2.1 p.2.2) hmem
      exact hLside y false m rfl hay t (Metric.ball_subset_ball hle ht.1) hty
    · have hyb : y < PcMap.rightEnd (hab := hab) := hyt.trans_le (PcMap.le_rightEnd t)
      have hmem : (y, (true, m)) ∈ idx := Finset.mem_product.mpr ⟨hyfin, Finset.mem_univ _⟩
      have hle : ε ≤ δ₀ y true m := Finset.inf'_le (fun p ↦ δ₀ p.1 p.2.1 p.2.2) hmem
      exact hRside y true m rfl hyb t (Metric.ball_subset_ball hle ht.1) hyt
  · refine ⟨1, C₀, one_pos, hC₀, fun y hy ↦ ?_⟩
    exact absurd ⟨y, (f.finite_iterBoundarySet k).mem_toFinset.mpr hy⟩ hΔ

private def greedyAnchors (n L : ℕ) (hL : 1 ≤ L) (isBad : ℕ → Bool) (start : ℕ) : Finset ℕ :=
  if h : start < n then
    if isBad start then insert start (greedyAnchors n L hL isBad (start + L))
    else greedyAnchors n L hL isBad (start + 1)
  else ∅
termination_by n - start

private lemma greedyAnchors_mem {n L : ℕ} (hL : 1 ≤ L) (isBad : ℕ → Bool) (start r : ℕ)
    (hr : r ∈ greedyAnchors n L hL isBad start) : start ≤ r ∧ r < n ∧ isBad r = true := by
  fun_induction greedyAnchors n L hL isBad start with
  | case1 start h hbad ih =>
    rcases Finset.mem_insert.mp hr with rfl | hmem
    · exact ⟨le_rfl, h, hbad⟩
    · obtain ⟨h1, h2, h3⟩ := ih hmem
      exact ⟨(Nat.le_add_right start L).trans h1, h2, h3⟩
  | case2 start h hbad ih =>
    obtain ⟨h1, h2, h3⟩ := ih hr
    exact ⟨(Nat.le_succ start).trans h1, h2, h3⟩
  | case3 start h => simp at hr

private lemma greedyAnchors_cover {n L : ℕ} (hL : 1 ≤ L) (isBad : ℕ → Bool) (start r : ℕ)
    (hsr : start ≤ r) (hrn : r < n) (hr : isBad r = true) :
    ∃ a ∈ greedyAnchors n L hL isBad start, a ≤ r ∧ r < a + L := by
  fun_induction greedyAnchors n L hL isBad start with
  | case1 start h hbad ih =>
    by_cases hlt : r < start + L
    · exact ⟨start, Finset.mem_insert_self _ _, hsr, hlt⟩
    · obtain ⟨a, ha, har, hra⟩ := ih (Nat.le_of_not_lt hlt)
      exact ⟨a, Finset.mem_insert_of_mem ha, har, hra⟩
  | case2 start h hbad ih =>
    have hne : start ≠ r := fun heq ↦ hbad (heq ▸ hr)
    exact ih (Nat.succ_le_of_lt (lt_of_le_of_ne hsr hne))
  | case3 start h => exact absurd (hsr.trans_lt hrn) h

private lemma greedyAnchors_card_le {n L : ℕ} (hL : 1 ≤ L) (isBad : ℕ → Bool) (start : ℕ) :
    (greedyAnchors n L hL isBad start).card * L ≤ (n - start) + (L - 1) := by
  fun_induction greedyAnchors n L hL isBad start with
  | case1 start h hbad ih =>
    by_cases hle : n ≤ start + L
    · have hempty : greedyAnchors n L hL isBad (start + L) = ∅ := by
        rw [greedyAnchors]; simp [Nat.not_lt.mpr hle]
      rw [hempty]
      have hcard1 : (insert start (∅ : Finset ℕ)).card = 1 := Finset.card_singleton start
      rw [hcard1, one_mul]
      omega
    · calc
        (insert start (greedyAnchors n L hL isBad (start + L))).card * L
            ≤ ((greedyAnchors n L hL isBad (start + L)).card + 1) * L :=
              Nat.mul_le_mul_right L (Finset.card_insert_le _ _)
        _ = (greedyAnchors n L hL isBad (start + L)).card * L + L := Nat.succ_mul _ _
        _ ≤ ((n - (start + L)) + (L - 1)) + L := Nat.add_le_add_right ih L
        _ = (n - start) + (L - 1) := by omega
  | case2 start h hbad ih => exact ih.trans (by omega)
  | case3 start h => simp

private lemma greedyAnchors_card_le_div_succ {n L : ℕ} (hL : 1 ≤ L) (isBad : ℕ → Bool) :
    (greedyAnchors n L hL isBad 0).card ≤ n / L + 1 := by
  have h1 := @greedyAnchors_card_le n L hL isBad 0
  simp only [Nat.sub_zero] at h1
  have hlt_n : n + (L - 1) < L * (n / L) + 2 * L := by
    have hmod := Nat.div_add_mod n L
    have hlt_mod := Nat.mod_lt n hL
    omega
  have hmul : (greedyAnchors n L hL isBad 0).card * L < (n / L + 2) * L := by
    calc
      (greedyAnchors n L hL isBad 0).card * L ≤ n + (L - 1) := h1
      _ < L * (n / L) + 2 * L := hlt_n
      _ = (n / L + 2) * L := by ring
  exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right hmul)

private lemma relOpenCover_pcDynCover_union_balls {a b : ℝ} {hab : a < b} (f : PcMap hab)
    {k : ℕ} (hk : 1 ≤ k) {𝒞 : Set (Set (Set.Icc a b))}
    (h𝒞 : IsRelOpenCover Set.univ Set.univ 𝒞) {ε : ℝ} (hε : 0 < ε) :
    IsRelOpenCover Set.univ Set.univ
      (pcDynCover f f.boundarySet 𝒞 k ∪ {Metric.ball y ε | y ∈ f.iterBoundarySet k}) := by
  have hinv : IsInvariantOrPseudoInvariant f Set.univ :=
    isInvariantOrPseudoInvariant_iff.mpr (Or.inl (mapsTo_univ f _))
  have hne : (Set.univ ∩ f.regularPoints).Nonempty := by simpa using f.nonempty_regularPoints
  have hℬ := h𝒞.pcDynCover hinv hne hk
  have hℬ' := isRelOpenCover_univ_iff.mp hℬ
  have hℬpc := isPcCover_iff.mp hℬ'.1
  have h𝒞pc := isPcCover_iff.mp (isRelOpenCover_iff.mp h𝒞).1
  rw [isRelOpenCover_univ_iff, isPcCover_iff, isCollection_iff]
  refine ⟨⟨?_, ?_, fun x _ ↦ ?_⟩, ?_⟩
  · rintro (h0 | ⟨y, _, hy0⟩)
    · exact (isCollection_iff.mp hℬpc.1) h0
    · have hy : y ∈ Metric.ball y ε := Metric.mem_ball_self hε
      rw [hy0] at hy
      exact hy
  · obtain ⟨B, hB⟩ := hℬpc.2.1
    exact ⟨B, Or.inl hB⟩
  · by_cases hx : x ∈ f.iterBoundarySet k
    · exact Set.mem_sUnion.mpr ⟨Metric.ball x ε, Or.inr ⟨x, hx, rfl⟩, Metric.mem_ball_self hε⟩
    · have hfx : ∀ i : Fin k, f^[i.1] x ∉ f.boundarySet := fun i hbd ↦
        hx (f.mem_iterBoundarySet_iff.mpr ⟨i.1, i.isLt, hbd⟩)
      choose C hC hCx using fun i : Fin k ↦ Set.mem_sUnion.mp (h𝒞pc.2.2 (Set.mem_univ (f^[i.1] x)))
      let B : Set (Set.Icc a b) := ⋂ i : Fin k, (f^[i.1]) ⁻¹' (C i \ f.boundarySet)
      have hxB : x ∈ B := Set.mem_iInter.mpr fun i ↦ ⟨hCx i, hfx i⟩
      have hBmem : B ∈ pcDynCover f f.boundarySet 𝒞 k :=
        (mem_pcDynCover_iff_of_pos hk).mpr ⟨⟨x, hxB⟩, C, hC, rfl⟩
      exact Set.mem_sUnion.mpr ⟨B, Or.inl hBmem, hxB⟩
  · rintro E (hE | ⟨y, _, rfl⟩)
    · exact hℬ'.2 E hE
    · exact Metric.isOpen_ball

private lemma subcoverMincard_iterate_block_le {a b : ℝ} {hab : a < b} (f : PcMap hab)
    {k L n : ℕ} (hk : 1 ≤ k) (hL : 1 ≤ L) (hn : 1 ≤ n) {𝒞 : Set (Set (Set.Icc a b))}
    (h𝒞 : IsRelOpenCover Set.univ Set.univ 𝒞) {ε : ℝ}
    {C₀ : Set.Icc a b → Bool → Fin (L * k) → Set (Set.Icc a b)} (hε : 0 < ε)
    (hC₀ : ∀ y σ m, C₀ y σ m ∈ 𝒞)
    (hblk : ∀ y ∈ f.iterBoundarySet k, ∀ t ∈ Metric.ball y ε ∩ f.regularPoints,
      ∀ m : Fin (L * k),
        (t < y → f^[m.1] t ∈ C₀ y false m) ∧ (y < t → f^[m.1] t ∈ C₀ y true m)) :
    Dynamics.subcoverMincard (Set.univ ∩ f.regularPoints)
        (pcDynCover (f^[k]) (f.iterBoundarySet k) (pcDynCover f f.boundarySet 𝒞 k) n) ≤
      Dynamics.subcoverMincard (Set.univ ∩ f.regularPoints)
        (pcDynCover (f^[k]) (f.iterBoundarySet k)
          (pcDynCover f f.boundarySet 𝒞 k ∪
            {Metric.ball y ε | y ∈ f.iterBoundarySet k}) n) *
        ((2 ^ (n / L + 1) : ℕ) : ℕ∞) := by
  classical
  let Δ := f.boundarySet
  let Δk := f.iterBoundarySet k
  let ℬ := pcDynCover f Δ 𝒞 k
  let ℬε := ℬ ∪ {Metric.ball y ε | y ∈ Δk}
  have hℬε := relOpenCover_pcDynCover_union_balls f hk h𝒞 hε
  have hreg_eq : regularPointsOf (f^[k]) Δk = f.regularPoints := by
    rw [f.regularPoints_iterate hk, f.regularPoints_eq]
  have hmap_k : MapsTo (f^[k]) (Set.univ ∩ regularPointsOf (f^[k]) Δk)
      (Set.univ ∩ regularPointsOf (f^[k]) Δk) := by
    rw [hreg_eq]
    simpa [f.regularPoints_eq] using (univ_regularPoints_mapsTo f).iterate k
  have hlt : Dynamics.subcoverMincard (Set.univ ∩ f.regularPoints)
      (pcDynCover (f^[k]) Δk ℬε n) < ⊤ := by
    have hfin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf (f^[k]) Δk)
        (pcDynCover (f^[k]) Δk ℬε n) < ⊤ :=
      subcoverMincard_pcDynCover_lt_top_of_mapsTo (Δ := Δk)
        (mapsTo_univ (f^[k]) _) (hℬε.subcoverMincard_lt_top isCompact_univ) n
    rwa [hreg_eq] at hfin
  obtain ⟨G, hGℬε, hGcov, hGcard⟩ := (Dynamics.subcoverMincard_finite_iff _ _).mp hlt
  have hE : ∀ E : G, ∃ ℋ : Finset (Set (Set.Icc a b)),
      (ℋ : Set (Set (Set.Icc a b))) ⊆ pcDynCover (f^[k]) Δk ℬ n ∧
      E.1 ∩ f.regularPoints ⊆ ⋃ F ∈ ℋ, F ∧
      ℋ.card ≤ 2 ^ (n / L + 1) := by
    rintro ⟨E, hEG⟩
    obtain ⟨_, B, hB, rfl⟩ := (mem_pcDynCover_iff_of_pos hn).mp (hGℬε hEG)
    let isBad : ℕ → Bool := fun r ↦ if hr : r < n then decide (B ⟨r, hr⟩ ∉ ℬ) else false
    let anchorOf : ℕ → Set.Icc a b := fun r ↦
      if hr : r < n then
        if hbad : B ⟨r, hr⟩ ∉ ℬ then
          Classical.choose ((hB ⟨r, hr⟩).resolve_left hbad)
        else PcMap.leftEnd (hab := hab)
      else PcMap.leftEnd (hab := hab)
    have hanchor_spec : ∀ r (hr : r < n), isBad r = true →
        anchorOf r ∈ Δk ∧ B ⟨r, hr⟩ = Metric.ball (anchorOf r) ε := fun r hr hbad ↦ by
      have hnb : B ⟨r, hr⟩ ∉ ℬ := by
        simp only [isBad, hr, ↓reduceDIte] at hbad
        exact of_decide_eq_true hbad
      have hspec := Classical.choose_spec ((hB ⟨r, hr⟩).resolve_left hnb)
      have ha_eq : anchorOf r = Classical.choose ((hB ⟨r, hr⟩).resolve_left hnb) := by
        dsimp only [anchorOf]
        split_ifs
        rfl
      rw [ha_eq]
      exact ⟨hspec.1, hspec.2.symm⟩
    let J := greedyAnchors n L hL isBad 0
    have hanc : ∀ r : Fin n, isBad r.1 = true →
        ∃ a ∈ J, a ≤ r.1 ∧ r.1 < a + L := fun r hr ↦
      greedyAnchors_cover hL isBad 0 r.1 (Nat.zero_le _) r.isLt hr
    let blockAnchor : (r : Fin n) → isBad r.1 = true → ℕ :=
      fun r hr ↦ Classical.choose (hanc r hr)
    have hba_mem : ∀ r hr, blockAnchor r hr ∈ J :=
      fun r hr ↦ (Classical.choose_spec (hanc r hr)).1
    have hba_le : ∀ r hr, blockAnchor r hr ≤ r.1 :=
      fun r hr ↦ (Classical.choose_spec (hanc r hr)).2.1
    have hba_lt : ∀ r hr, r.1 < blockAnchor r hr + L :=
      fun r hr ↦ (Classical.choose_spec (hanc r hr)).2.2
    let pieceCover : (J → Bool) → Fin n → Set (Set.Icc a b) := fun σ r ↦
      if hr : isBad r.1 = true then
        let a := blockAnchor r hr
        have hm : ∀ i : Fin k, (r.1 - a) * k + i.1 < L * k := fun i ↦ by
          have h1 := hba_le r hr
          have h2 := hba_lt r hr
          have hdiff : r.1 - a + 1 ≤ L := by omega
          calc
            (r.1 - a) * k + i.1 < (r.1 - a) * k + k := Nat.add_lt_add_left i.isLt _
            _ = (r.1 - a + 1) * k := by rw [Nat.succ_mul]
            _ ≤ L * k := Nat.mul_le_mul_right k hdiff
        ⋂ i : Fin k, (f^[i.1]) ⁻¹'
          (C₀ (anchorOf a) (σ ⟨a, hba_mem r hr⟩) ⟨(r.1 - a) * k + i.1, hm i⟩ \ Δ)
      else B r
    let blockSet : (J → Bool) → Set (Set.Icc a b) := fun σ ↦
      ⋂ r : Fin n, ((f^[k])^[r.1]) ⁻¹' (pieceCover σ r \ Δk)
    let goodSigma : Finset (J → Bool) :=
      Finset.univ.filter fun σ ↦ (blockSet σ ∩ f.regularPoints).Nonempty
    refine ⟨goodSigma.image blockSet, ?_, ?_, ?_⟩
    · intro F hF
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hF) with ⟨σ, hσ, rfl⟩
      obtain ⟨z, hz_blk, _⟩ := (Finset.mem_filter.mp hσ).2
      refine (mem_pcDynCover_iff_of_pos hn).mpr ⟨⟨z, hz_blk⟩, pieceCover σ, fun r ↦ ?_, rfl⟩
      have hzr := (Set.mem_iInter.mp hz_blk r).1
      dsimp only [pieceCover]
      split_ifs with hr
      · let a := blockAnchor r hr
        have h1 := hba_le r hr
        have h2 := hba_lt r hr
        have hdiff : r.1 - a + 1 ≤ L := by omega
        have hm' : ∀ i : Fin k, (r.1 - a) * k + i.1 < L * k := fun i ↦ by
          calc
            (r.1 - a) * k + i.1 < (r.1 - a) * k + k := Nat.add_lt_add_left i.isLt _
            _ = (r.1 - a + 1) * k := by rw [Nat.succ_mul]
            _ ≤ L * k := Nat.mul_le_mul_right k hdiff
        simp only [pieceCover, hr, ↓reduceDIte] at hzr
        refine (mem_pcDynCover_iff_of_pos hk).mpr ⟨⟨(f^[k])^[r.1] z, hzr⟩,
          fun i ↦ C₀ (anchorOf a) (σ ⟨a, hba_mem r hr⟩) ⟨(r.1 - a) * k + i.1, hm' i⟩,
          fun i ↦ hC₀ _ _ _, rfl⟩
      · have hdec : decide (B r ∉ ℬ) = false := by
          simp only [isBad, r.isLt, ↓reduceDIte] at hr
          exact Bool.eq_false_iff.mpr hr
        exact not_not.mp (of_decide_eq_false hdec)
    · rintro x ⟨hxE, hxreg⟩
      let σx : J → Bool := fun a ↦ decide (anchorOf a.1 < f^[a.1 * k] x)
      have hx_blk : x ∈ blockSet σx := by
        refine Set.mem_iInter.mpr fun r ↦ ?_
        have hx_reg_m : ∀ m : ℕ, f^[m] x ∉ Δ := f.mem_regularPoints_iff.mp hxreg
        have hfx_not_Δk : (f^[k])^[r.1] x ∉ Δk := fun hmem ↦ by
          rcases f.mem_iterBoundarySet_iff.mp hmem with ⟨i, _, hi⟩
          rw [← Function.iterate_mul, mul_comm, ← Function.iterate_add_apply] at hi
          exact hx_reg_m _ hi
        refine ⟨?_, hfx_not_Δk⟩
        dsimp only [pieceCover]
        split_ifs with hr
        · refine Set.mem_iInter.mpr fun i ↦ ⟨?_, ?_⟩
          · let a := blockAnchor r hr
            have haJ := hba_mem r hr
            have ha_mem := greedyAnchors_mem hL isBad 0 a haJ
            obtain ⟨hyΔk, hBa⟩ := hanchor_spec a ha_mem.2.1 ha_mem.2.2
            have hxa := Set.mem_iInter.mp hxE ⟨a, ha_mem.2.1⟩
            rw [Set.mem_preimage, ← Function.iterate_mul, mul_comm, hBa] at hxa
            have ht_reg : f^[a * k] x ∈ f.regularPoints :=
              f.mem_regularPoints_iff.mpr fun m ↦ by
                rw [← Function.iterate_add_apply]
                exact hx_reg_m _
            have ht_not : f^[a * k] x ∉ Δk := hxa.2
            have hne_ty : f^[a * k] x ≠ anchorOf a := fun heq ↦ ht_not (heq ▸ hyΔk)
            have hm_lt : (r.1 - a) * k + i.1 < L * k := by
              have h1 := hba_le r hr
              have h2 := hba_lt r hr
              have hdiff : r.1 - a + 1 ≤ L := by omega
              calc
                (r.1 - a) * k + i.1 < (r.1 - a) * k + k := Nat.add_lt_add_left i.isLt _
                _ = (r.1 - a + 1) * k := by rw [Nat.succ_mul]
                _ ≤ L * k := Nat.mul_le_mul_right k hdiff
            have hblk_apply := hblk (anchorOf a) hyΔk (f^[a * k] x) ⟨hxa.1, ht_reg⟩
              ⟨(r.1 - a) * k + i.1, hm_lt⟩
            have hstep_eq : f^[((r.1 - a) * k + i.1)] (f^[a * k] x) =
                f^[i.1] ((f^[k])^[r.1] x) := by
              rw [← Function.iterate_add_apply, ← Function.iterate_mul, mul_comm k r.1,
                ← Function.iterate_add_apply]
              congr 1
              have h1 := hba_le r hr
              calc
                (r.1 - a) * k + i.1 + a * k = (r.1 - a + a) * k + i.1 := by ring
                _ = r.1 * k + i.1 := by rw [Nat.sub_add_cancel h1]
                _ = i.1 + r.1 * k := by ring
            rw [← hstep_eq]
            dsimp only [σx]
            cases hdec : decide (anchorOf a < f^[a * k] x)
            · have hlt_ty : f^[a * k] x < anchorOf a :=
                lt_of_le_of_ne (le_of_not_gt (of_decide_eq_false hdec)) hne_ty
              exact hblk_apply.1 hlt_ty
            · exact hblk_apply.2 (of_decide_eq_true hdec)
          · rw [← Function.iterate_mul, mul_comm, ← Function.iterate_add_apply]
            exact hx_reg_m _
        · exact (Set.mem_iInter.mp hxE r).1
      have hσx : σx ∈ goodSigma := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, hx_blk, hxreg⟩⟩
      exact Set.mem_iUnion₂.mpr ⟨blockSet σx, Finset.mem_image_of_mem _ hσx, hx_blk⟩
    · calc
        (goodSigma.image blockSet).card ≤ goodSigma.card := Finset.card_image_le
        _ ≤ (Finset.univ : Finset (J → Bool)).card := Finset.card_filter_le _ _
        _ = 2 ^ J.card := by simp
        _ ≤ 2 ^ (n / L + 1) :=
            Nat.pow_le_pow_right (by decide : 1 ≤ 2) (greedyAnchors_card_le_div_succ hL isBad)
  choose ℋ hℋsub hℋcov hℋcard using hE
  let H : Finset (Set (Set.Icc a b)) := G.attach.biUnion ℋ
  have hHsub : (H : Set (Set (Set.Icc a b))) ⊆ pcDynCover (f^[k]) Δk ℬ n := by
    intro F hF
    rcases Finset.mem_biUnion.mp (Finset.mem_coe.mp hF) with ⟨E, _, hFE⟩
    exact hℋsub E hFE
  have hHcov : Set.univ ∩ f.regularPoints ⊆ ⋃ F ∈ H, F := by
    intro x hx
    obtain ⟨E, hEG, hxE⟩ := Set.mem_iUnion₂.mp (hGcov hx)
    obtain ⟨F, hFℋ, hxF⟩ := Set.mem_iUnion₂.mp (hℋcov ⟨E, hEG⟩ ⟨hxE, hx.2⟩)
    exact Set.mem_iUnion₂.mpr
      ⟨F, Finset.mem_biUnion.mpr ⟨⟨E, hEG⟩, Finset.mem_attach G _, hFℋ⟩, hxF⟩
  refine (Dynamics.subcoverMincard_le_card hHsub hHcov).trans ?_
  calc
    (H.card : ℕ∞) ≤ ((∑ E ∈ G.attach, (ℋ E).card : ℕ) : ℕ∞) :=
      WithTop.coe_le_coe.mpr Finset.card_biUnion_le
    _ ≤ ((∑ _E ∈ G.attach, 2 ^ (n / L + 1) : ℕ) : ℕ∞) :=
      WithTop.coe_le_coe.mpr (Finset.sum_le_sum fun E _ ↦ hℋcard E)
    _ = ((G.card * 2 ^ (n / L + 1) : ℕ) : ℕ∞) := by simp
    _ = (G.card : ℕ∞) * ((2 ^ (n / L + 1) : ℕ) : ℕ∞) := by push_cast; rfl
    _ = Dynamics.subcoverMincard (Set.univ ∩ f.regularPoints)
          (pcDynCover (f^[k]) Δk ℬε n) * ((2 ^ (n / L + 1) : ℕ) : ℕ∞) := by rw [hGcard]

/-- Lower bound for `Lemma \ref{PROP.ENTROPY.4}` / `Theorem \ref{ENTROPY}(4)` (`main.tex:633-657`):
`(k : EReal) * pcEntropy f Set.univ ≤ entropyOf (f^[k]) (f.iterBoundarySet k) Set.univ`. -/
theorem mul_le_entropyOf_iterate {a b : ℝ} {hab : a < b} (f : PcMap hab) (k : ℕ) :
    (k : EReal) * pcEntropy f Set.univ ≤ entropyOf (f^[k]) (f.iterBoundarySet k) Set.univ := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [entropyOf_iterate_zero]
    simp
  have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
  rcases eq_top_or_lt_top (entropyOf (f^[k]) (f.iterBoundarySet k) Set.univ) with htop | hfin
  · exact htop ▸ le_top
  have hneU : (Set.univ : Set (Set.Icc a b)).Nonempty :=
    ⟨PcMap.leftEnd (hab := hab), Set.mem_univ _⟩
  have hbot : ⊥ < entropyOf (f^[k]) (f.iterBoundarySet k) Set.univ :=
    lt_of_lt_of_le (by simp) (entropyOf_nonneg (f^[k]) (f.iterBoundarySet k) hneU)
  let r : ℝ := (entropyOf (f^[k]) (f.iterBoundarySet k) Set.univ).toReal
  have hr_eq : (r : EReal) = entropyOf (f^[k]) (f.iterBoundarySet k) Set.univ :=
    EReal.coe_toReal hfin.ne hbot.ne'
  have hcov_bound : ∀ 𝒞 : Set (Set (Set.Icc a b)), IsRelOpenCover Set.univ Set.univ 𝒞 →
      (k : ℝ) * pcCoverEntropy f Set.univ 𝒞 ≤ r := by
    intro 𝒞 h𝒞
    let Δ := f.boundarySet
    let Δk := f.iterBoundarySet k
    let ℬ := pcDynCover f Δ 𝒞 k
    have hreg_eq : regularPointsOf (f^[k]) Δk = regularPointsOf f Δ := by
      rw [f.regularPoints_iterate hk, f.regularPoints_eq]
    have hne_f := univ_regularPoints_nonempty f
    have hmap_f := univ_regularPoints_mapsTo f
    have hne_k : (Set.univ ∩ regularPointsOf (f^[k]) Δk).Nonempty := hreg_eq ▸ hne_f
    have hmap_k : MapsTo (f^[k]) (Set.univ ∩ regularPointsOf (f^[k]) Δk)
        (Set.univ ∩ regularPointsOf (f^[k]) Δk) := hreg_eq ▸ hmap_f.iterate k
    have h𝒞fin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f Δ) 𝒞 < ⊤ :=
      (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left 𝒞).trans_lt
        (h𝒞.subcoverMincard_lt_top isCompact_univ)
    have hℬfin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf (f^[k]) Δk) ℬ < ⊤ := by
      have hinv : IsInvariantOrPseudoInvariant f Set.univ :=
        isInvariantOrPseudoInvariant_iff.mpr (Or.inl (mapsTo_univ f _))
      simpa only [hreg_eq, f.regularPoints_eq] using
        subcoverMincard_pcDynCover_lt_top isCompact_univ hinv h𝒞 k
    have hleft : (k : ℝ) * pcCoverEntropy f Set.univ 𝒞 ≤
        coverEntropyOf (f^[k]) Δk Set.univ ℬ := by
      have htend_f : Tendsto (fun n : ℕ ↦
          (k : ℝ) * (Real.log ((Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f Δ)
            (pcDynCover f Δ 𝒞 (n * k))).toNat : ℝ) / ((n * k : ℕ) : ℝ))) atTop
          (𝓝 ((k : ℝ) * pcCoverEntropy f Set.univ 𝒞)) := by
        have hmul : Tendsto (fun n : ℕ ↦ n * k) atTop atTop :=
          tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun n hn ↦ by nlinarith⟩
        rw [pcCoverEntropy_def]
        exact tendsto_const_nhds.mul ((tendsto_coverEntropyOf hne_f hmap_f h𝒞fin).comp hmul)
      have htend_ℬ := tendsto_coverEntropyOf hne_k hmap_k hℬfin
      refine le_of_tendsto_of_tendsto htend_f htend_ℬ (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      have hsub : pcDynCover (f^[k]) Δk ℬ n ⊆ pcDynCover f Δ 𝒞 (n * k) := by
        intro E hE
        rcases (mem_pcDynCover_iff_of_pos hn).mp hE with ⟨hneE, B, hB, rfl⟩
        choose hBne A hA hBeq using fun r : Fin n ↦ (mem_pcDynCover_iff_of_pos hk).mp (hB r)
        let D : Fin (n * k) → Set (Set.Icc a b) := fun ℓ ↦
          A ⟨ℓ.1 / k, Nat.div_lt_of_lt_mul (mul_comm n k ▸ ℓ.isLt)⟩
            ⟨ℓ.1 % k, Nat.mod_lt ℓ.1 hk⟩
        have hD : ∀ ℓ, D ℓ ∈ 𝒞 := fun ℓ ↦ hA _ _
        refine (mem_pcDynCover_iff_of_pos (Nat.mul_pos hn hk)).mpr ⟨hneE, D, hD, ?_⟩
        ext x
        simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_sdiff]
        constructor
        · intro hx ℓ
          have hxr := hx ⟨ℓ.1 / k, Nat.div_lt_of_lt_mul (mul_comm n k ▸ ℓ.isLt)⟩
          have hBspec := hBeq ⟨ℓ.1 / k, Nat.div_lt_of_lt_mul (mul_comm n k ▸ ℓ.isLt)⟩
          rw [hBspec] at hxr
          have hmem := Set.mem_iInter.mp hxr.1 ⟨ℓ.1 % k, Nat.mod_lt ℓ.1 hk⟩
          have hstep : (f^[ℓ.1 % k]) ((f^[k])^[ℓ.1 / k] x) = f^[ℓ.1] x := by
            rw [← Function.iterate_mul, mul_comm k (ℓ.1 / k), ← Function.iterate_add_apply,
              add_comm (ℓ.1 % k), mul_comm (ℓ.1 / k) k, Nat.div_add_mod]
          simpa only [D, Set.mem_preimage, Set.mem_sdiff, hstep] using hmem
        · intro hx r
          have hBspec := hBeq r
          rw [hBspec]
          refine ⟨Set.mem_iInter.mpr fun i ↦ ?_, fun hbd ↦ ?_⟩
          · have hlt_nk : r.1 * k + i.1 < n * k :=
              (Nat.add_lt_add_left i.isLt _).trans_le
                (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k r.isLt)
            have hmem := hx ⟨r.1 * k + i.1, hlt_nk⟩
            have hdiv : (r.1 * k + i.1) / k = r.1 := by
              rw [add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt i.isLt, zero_add]
            have hmod : (r.1 * k + i.1) % k = i.1 := by
              rw [Nat.mul_add_mod_of_lt i.isLt]
            have hAeq : D ⟨r.1 * k + i.1, hlt_nk⟩ = A r i := by
              dsimp only [D]
              congr 1 <;> exact Fin.ext (by first | exact hdiv | exact hmod)
            have hstep : (f^[i.1]) ((f^[k])^[r.1] x) = f^[r.1 * k + i.1] x := by
              rw [← Function.iterate_mul, mul_comm k r.1, ← Function.iterate_add_apply, add_comm]
            rw [Set.mem_preimage, hstep, ← hAeq]
            exact hmem
          · rcases f.mem_iterBoundarySet_iff.mp hbd with ⟨i, hi, hibd⟩
            have hlt_nk : r.1 * k + i < n * k :=
              (Nat.add_lt_add_left hi _).trans_le
                (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k r.isLt)
            have hmem := hx ⟨r.1 * k + i, hlt_nk⟩
            rw [← Function.iterate_mul, mul_comm k r.1, ← Function.iterate_add_apply,
              add_comm i] at hibd
            exact hmem.2 hibd
      have hcard_le :
          Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f Δ) (pcDynCover f Δ 𝒞 (n * k)) ≤
            Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf (f^[k]) Δk)
              (pcDynCover (f^[k]) Δk ℬ n) := by
        rw [hreg_eq]
        exact subcoverMincard_antitone_right hsub
      have hlt_ℬ : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf (f^[k]) Δk)
          (pcDynCover (f^[k]) Δk ℬ n) < ⊤ := by
        have h := subcoverMincard_pcDynCover_lt_top_of_mapsTo (Δ := Δk) hmap_k hℬfin n
        rwa [Set.inter_assoc, Set.inter_self] at h
      have hlt_f : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f Δ)
          (pcDynCover f Δ 𝒞 (n * k)) < ⊤ := hcard_le.trans_lt hlt_ℬ
      have hpos : (0 : ℝ) < ((Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf f Δ)
          (pcDynCover f Δ 𝒞 (n * k))).toNat : ℝ) := by
        refine Nat.cast_pos.mpr (ENat.toNat_pos ?_ hlt_f.ne)
        exact ne_of_gt (lt_of_lt_of_le zero_lt_one (Dynamics.one_le_subcoverMincard_iff.mpr hne_f))
      have hlog := Real.log_le_log hpos (Nat.cast_le.mpr (ENat.toNat_le_toNat hcard_le hlt_ℬ.ne))
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
      have hdiv := div_le_div_of_nonneg_right hlog (Nat.cast_nonneg n)
      refine le_trans ?_ hdiv
      push_cast
      field_simp [hk_ne]
      exact le_rfl
    have hL_bound : ∀ L : ℕ, 1 ≤ L →
        coverEntropyOf (f^[k]) Δk Set.univ ℬ ≤ r + Real.log 2 / (L : ℝ) := fun L hL ↦ by
      obtain ⟨ε, C₀, hε, hC₀, hblk⟩ := exists_block_cover_data f hk hL h𝒞
      let ℬε := ℬ ∪ {Metric.ball y ε | y ∈ Δk}
      have hℬε := relOpenCover_pcDynCover_union_balls f hk h𝒞 hε
      have hℬε_fin : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf (f^[k]) Δk) ℬε < ⊤ :=
        (Dynamics.subcoverMincard_mono_subset Set.inter_subset_left ℬε).trans_lt
          (hℬε.subcoverMincard_lt_top isCompact_univ)
      have hle_r : coverEntropyOf (f^[k]) Δk Set.univ ℬε ≤ r :=
        EReal.coe_le_coe_iff.mp
          ((coe_coverEntropyOf_le_entropyOf (f^[k]) Δk Set.univ hℬε).trans hr_eq.symm.le)
      have htend_ℬ := tendsto_coverEntropyOf hne_k hmap_k hℬfin
      have htend_rhs : Tendsto (fun n : ℕ ↦
          Real.log ((Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf (f^[k]) Δk)
            (pcDynCover (f^[k]) Δk ℬε n)).toNat : ℝ) / (n : ℝ) +
          (1 / (L : ℝ) + 1 / (n : ℝ)) * Real.log 2) atTop
          (𝓝 (coverEntropyOf (f^[k]) Δk Set.univ ℬε + Real.log 2 / (L : ℝ))) := by
        have h1 := tendsto_coverEntropyOf hne_k hmap_k hℬε_fin
        have h2 : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / (L : ℝ) + 1 / (n : ℝ)) * Real.log 2) atTop
            (𝓝 ((1 / (L : ℝ) + 0) * Real.log 2)) :=
          (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).mul
            tendsto_const_nhds
        simpa [add_zero, one_div, div_eq_mul_inv, mul_comm] using h1.add h2
      have hcov_step := le_of_tendsto_of_tendsto htend_ℬ htend_rhs
        (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
      · exact hcov_step.trans (by gcongr)
      have hblk_card := subcoverMincard_iterate_block_le f hk hL hn h𝒞 hε hC₀ hblk
      change Dynamics.subcoverMincard (Set.univ ∩ f.regularPoints)
            (pcDynCover (f^[k]) Δk ℬ n) ≤
          Dynamics.subcoverMincard (Set.univ ∩ f.regularPoints)
            (pcDynCover (f^[k]) Δk ℬε n) * ((2 ^ (n / L + 1) : ℕ) : ℕ∞) at hblk_card
      rw [f.regularPoints_eq, ← hreg_eq] at hblk_card
      have hlt_ℬε : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf (f^[k]) Δk)
          (pcDynCover (f^[k]) Δk ℬε n) < ⊤ :=
        subcoverMincard_pcDynCover_lt_top_of_mapsTo (Δ := Δk)
          (mapsTo_univ (f^[k]) _) (hℬε.subcoverMincard_lt_top isCompact_univ) n
      have hpow_lt : ((2 ^ (n / L + 1) : ℕ) : ℕ∞) < ⊤ := WithTop.coe_lt_top _
      have hmul_lt : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf (f^[k]) Δk)
          (pcDynCover (f^[k]) Δk ℬε n) * ((2 ^ (n / L + 1) : ℕ) : ℕ∞) < ⊤ :=
        WithTop.mul_lt_top hlt_ℬε hpow_lt
      have hlt_ℬn : Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf (f^[k]) Δk)
          (pcDynCover (f^[k]) Δk ℬ n) < ⊤ := hblk_card.trans_lt hmul_lt
      have hnat_le : (Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf (f^[k]) Δk)
          (pcDynCover (f^[k]) Δk ℬ n)).toNat ≤
          (Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf (f^[k]) Δk)
            (pcDynCover (f^[k]) Δk ℬε n)).toNat * 2 ^ (n / L + 1) := by
        have := ENat.toNat_le_toNat hblk_card hmul_lt.ne
        rw [ENat.toNat_mul, ENat.toNat_natCast] at this
        exact this
      have hpos_ℬ : (0 : ℝ) < ((Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf (f^[k]) Δk)
          (pcDynCover (f^[k]) Δk ℬ n)).toNat : ℝ) := by
        refine Nat.cast_pos.mpr (ENat.toNat_pos ?_ hlt_ℬn.ne)
        exact ne_of_gt (lt_of_lt_of_le zero_lt_one (Dynamics.one_le_subcoverMincard_iff.mpr hne_k))
      have hpos_ℬε : (0 : ℝ) < ((Dynamics.subcoverMincard (Set.univ ∩ regularPointsOf (f^[k]) Δk)
          (pcDynCover (f^[k]) Δk ℬε n)).toNat : ℝ) := by
        refine Nat.cast_pos.mpr (ENat.toNat_pos ?_ hlt_ℬε.ne)
        exact ne_of_gt (lt_of_lt_of_le zero_lt_one (Dynamics.one_le_subcoverMincard_iff.mpr hne_k))
      have hpos_pow : (0 : ℝ) < (2 : ℝ) ^ (n / L + 1) := by positivity
      have hlog_le : Real.log ((Dynamics.subcoverMincard
            (Set.univ ∩ regularPointsOf (f^[k]) Δk) (pcDynCover (f^[k]) Δk ℬ n)).toNat : ℝ) ≤
          Real.log ((Dynamics.subcoverMincard
            (Set.univ ∩ regularPointsOf (f^[k]) Δk) (pcDynCover (f^[k]) Δk ℬε n)).toNat : ℝ) +
          ((n / L + 1 : ℕ) : ℝ) * Real.log 2 := by
        have h1 := Real.log_le_log hpos_ℬ (Nat.cast_le.mpr hnat_le)
        push_cast at h1
        rw [Real.log_mul hpos_ℬε.ne' hpos_pow.ne', Real.log_pow] at h1
        exact h1
      have hdiv := div_le_div_of_nonneg_right hlog_le (Nat.cast_nonneg n)
      have hdivL : ((n / L : ℕ) : ℝ) ≤ (n : ℝ) / (L : ℝ) := by
        have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
        exact (le_div_iff₀ hLpos).mpr (by exact_mod_cast Nat.div_mul_le_self n L)
      have hratio : ((n / L + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 1 / (L : ℝ) + 1 / (n : ℝ) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
        push_cast
        rw [add_div]
        refine add_le_add ?_ le_rfl
        calc
          ((n / L : ℕ) : ℝ) / (n : ℝ) ≤ ((n : ℝ) / (L : ℝ)) / (n : ℝ) :=
            div_le_div_of_nonneg_right hdivL hn_pos.le
          _ = 1 / (L : ℝ) := by field_simp [hn_pos.ne']
      refine hdiv.trans ?_
      dsimp only
      rw [add_div]
      exact add_le_add le_rfl ((div_mul_eq_mul_div _ _ _).symm.le.trans
        (mul_le_mul_of_nonneg_right hratio (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))))
    have hL_lim : Tendsto (fun L : ℕ ↦ r + Real.log 2 / (L : ℝ)) atTop (𝓝 r) := by
      have h0 : Tendsto (fun L : ℕ ↦ r + Real.log 2 / (L : ℝ)) atTop (𝓝 (r + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      simpa only [add_zero] using h0
    exact hleft.trans (ge_of_tendsto hL_lim (eventually_atTop.mpr ⟨1, hL_bound⟩))
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpc_le : pcEntropy f Set.univ ≤ ((r / (k : ℝ) : ℝ) : EReal) := by
    rw [pcEntropy_def, entropyOf_def]
    refine iSup₂_le fun 𝒞 h𝒞 ↦ EReal.coe_le_coe_iff.mpr ?_
    have hcb := hcov_bound 𝒞 h𝒞
    rw [pcCoverEntropy_def] at hcb
    exact (le_div_iff₀ hk_pos).mpr (by simpa [mul_comm] using hcb)
  calc
    (k : EReal) * pcEntropy f Set.univ ≤ (k : EReal) * ((r / (k : ℝ) : ℝ) : EReal) :=
      mul_le_mul_of_nonneg_left hpc_le (by simp : (0 : EReal) ≤ (k : EReal))
    _ = ((r : ℝ) : EReal) := by
      rw [show (k : EReal) = ((k : ℝ) : EReal) from rfl, ← EReal.coe_mul,
        mul_div_cancel₀ _ hk_pos.ne']
    _ = entropyOf (f^[k]) (f.iterBoundarySet k) Set.univ := hr_eq

/-- `Lemma \ref{PROP.ENTROPY.4}` / `Theorem \ref{ENTROPY}(4)` (`main.tex:149, 614-657`):
for every `PcMap` `f` and `k : ℕ`,
`entropyOf (f^[k]) (f.iterBoundarySet k) Set.univ = (k : EReal) * pcEntropy f Set.univ`. -/
theorem entropyOf_iterate_eq_mul {a b : ℝ} {hab : a < b} (f : PcMap hab) (k : ℕ) :
    entropyOf (f^[k]) (f.iterBoundarySet k) Set.univ = (k : EReal) * pcEntropy f Set.univ := by
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [entropyOf_iterate_zero]
    simp
  exact le_antisymm (entropyOf_iterate_le_mul f (Nat.pos_of_ne_zero hk0))
    (mul_le_entropyOf_iterate f k)

/-- `Theorem \ref{ENTROPY}(4)` (`main.tex:149`) specialized to `PcMap.iteratePcMap` when neither
endpoint lies in `f.iterBoundarySet k`:
`pcEntropy (f.iteratePcMap k hbot htop) Set.univ = (k : EReal) * pcEntropy f Set.univ`. -/
theorem pcEntropy_iteratePcMap_eq_mul {a b : ℝ} {hab : a < b} (f : PcMap hab) (k : ℕ)
    (hbot : PcMap.leftEnd (hab := hab) ∉ f.iterBoundarySet k)
    (htop : PcMap.rightEnd (hab := hab) ∉ f.iterBoundarySet k) :
    pcEntropy (f.iteratePcMap k hbot htop) Set.univ = (k : EReal) * pcEntropy f Set.univ := by
  rw [pcEntropy_def, funext (f.iteratePcMap_apply k hbot htop), f.boundarySet_iteratePcMap]
  exact entropyOf_iterate_eq_mul f k

end OneSidedLimitsAndBlocks

section MainTheoremEntropy

/-- `Theorem \ref{ENTROPY}` (`main.tex:143-156`): all six foundational properties of `pcEntropy`
for piecewise continuous interval maps: (1) coincidence with AKM entropy when continuous,
(2) monotonicity on compact (pseudo-)invariant subsets, (3) semiconjugacy and conjugacy
invariance, (4) power rule `h_top(f^k) = k * h_top(f)`, (5) maximum over finite (pseudo-)invariant
covers, and (6) computation via covers of vanishing diameter. -/
theorem pcEntropy_theorem_entropy {a b : ℝ} {hab : a < b} (f : PcMap hab) :
    (Continuous f → pcEntropy f Set.univ = Dynamics.akmEntropy f Set.univ) ∧
    (∀ A : Set (Set.Icc a b), A.Nonempty → IsCompact A → IsInvariantOrPseudoInvariant f A →
      (A ∩ f.regularPoints).Nonempty → pcEntropy f A ≤ pcEntropy f Set.univ) ∧
    (∀ {c d : ℝ} {hcd : c < d} (g : PcMap hcd),
      (∀ φ : Set.Icc a b → Set.Icc c d, IsTopSemiConj f g φ →
        pcEntropy g Set.univ ≤ pcEntropy f Set.univ) ∧
      (∀ φ : Set.Icc a b ≃ₜ Set.Icc c d, IsTopConj f g φ →
        pcEntropy f Set.univ = pcEntropy g Set.univ)) ∧
    (∀ k : ℕ, entropyOf (f^[k]) (f.iterBoundarySet k) Set.univ =
      (k : EReal) * pcEntropy f Set.univ) ∧
    (∀ (p : ℕ), 1 ≤ p → ∀ A : Fin p → Set (Set.Icc a b),
      (⋃ i : Fin p, A i) = Set.univ → (∀ i, IsCompact (A i)) →
      (∀ i, IsInvariantOrPseudoInvariant f (A i)) →
      (∀ i, (A i ∩ f.regularPoints).Nonempty) →
      pcEntropy f Set.univ = ⨆ i : Fin p, pcEntropy f (A i)) ∧
    (∀ 𝒞 : ℕ → Set (Set (Set.Icc a b)),
      (∀ k, IsRelOpenCover Set.univ Set.univ (𝒞 k)) →
      Tendsto (fun k ↦ coverDiam (𝒞 k)) atTop (𝓝 0) →
      Tendsto (fun k ↦ ((pcCoverEntropy f Set.univ (𝒞 k) : ℝ) : EReal)) atTop
        (𝓝 (pcEntropy f Set.univ))) :=
  ⟨fun hf ↦ pcEntropy_eq_akmEntropy_of_continuous hf,
   fun _ _ hAc hA hne ↦ pcEntropy_le_univ hAc hA hne,
   fun _ ↦ ⟨fun _ hφ ↦ hφ.pcEntropy_le, fun _ hφ ↦ hφ.pcEntropy_eq⟩,
   fun k ↦ entropyOf_iterate_eq_mul f k,
   fun _ hp _ huniv hAc hA hne ↦ pcEntropy_eq_sup_of_iUnion hp huniv hAc hA hne,
   fun _ h𝒞 hdiam ↦ tendsto_pcCoverEntropy_of_tendsto_coverDiam f h𝒞 hdiam⟩

end MainTheoremEntropy

end Papers.arxiv_2404_10867


