module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nóra Frankl, Attila Jung, István Tomon,
   "The quantitative fractional Helly theorem", arXiv:2402.12268,
   https://arxiv.org/abs/2402.12268, DOI: https://doi.org/10.1007/s11856-025-2862-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12268.CoveringHalfspace

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Section 3: Quantitative Fractional Helly Theorem for `(2d)`-Tuples

This module formalizes Section 3 ("QFH for `(2d)`-tuples") and Theorem 1.1 of Nóra Frankl,
Attila Jung, and István Tomon, *The quantitative fractional Helly theorem* (`arXiv:2402.12268`),
inside `namespace Papers.arxiv_2402_12268`:

1. **Inner Claim on covering halfspaces** (`volume_inter_coveringHalfspace_ge`): if `J₀` is a
   `(2 * d - 1)`-tuple maximizing the covering halfspace parameter among the `(2 * d - 1)`-subsets
   of `J₀ ∪ {k}`, then `volume (H₀ ∩ F k ∩ ⋂ i ∈ J₀, F i) ≥ w(d)`.
2. **Stronger `(1 - ε) * w(d)` Quantitative Fractional Helly theorem**
   (`quantitative_fractional_helly_two_mul_of_hellyVolume`,
   `quantitative_fractional_helly_two_mul_eps`): double counting `(2d - 1)`-subtuples via
   covering halfspaces, applying the `(2d + 1)`-tuple Helly bound, normalizing via a
   volume-preserving John affine transformation, and pigeonholing over the Blaschke net establishes
   the `(1 - ε) * w` bound for all `1 ≤ d` and `ε > 0`.
3. **One-dimensional Minkowski erosion and full Theorem 1.1**
   (`quantitative_fractional_helly_finOne`, `quantitative_fractional_helly_two_mul`,
   `quantitative_fractional_helly_two_mul_finset`, `exists_quantitative_fractional_helly_two_mul`,
   `quantitative_fractional_helly_two_mul_witness_finTwo`): combining one-dimensional erosion with
   the `(1 - ε) * d ^ (-4 * d)` bound at `ε = 1 / 2` yields the headline `d ^ (-c₁ * d)` volume
   bound (`c₁ = 5`) for every `d ≥ 1`.

## Main declarations

- `Papers.arxiv_2402_12268.volume_inter_coveringHalfspace_ge`
- `Papers.arxiv_2402_12268.quantitative_fractional_helly_two_mul_of_hellyVolume`,
  `Papers.arxiv_2402_12268.quantitative_fractional_helly_two_mul_eps`,
  `Papers.arxiv_2402_12268.quantitative_fractional_helly_finOne`,
  `Papers.arxiv_2402_12268.quantitative_fractional_helly_two_mul`,
  `Papers.arxiv_2402_12268.quantitative_fractional_helly_two_mul_finset`,
  `Papers.arxiv_2402_12268.exists_quantitative_fractional_helly_two_mul`,
  `Papers.arxiv_2402_12268.quantitative_fractional_helly_two_mul_witness_finTwo`

## Source correspondence

Source file: `main.tex` (`arXiv:2402.12268`):
- Theorem 1.1 (`\label{thm:QFH_2d}`, lines 82–84): `quantitative_fractional_helly_two_mul`,
  `quantitative_fractional_helly_two_mul_finset`, `exists_quantitative_fractional_helly_two_mul`.
- Section 3 stronger `(1 - ε) * d ^ (-c * d)` statement (line 185):
  `quantitative_fractional_helly_two_mul_eps`.
- Section 3 inner `Claim` (lines 193–211): `volume_inter_coveringHalfspace_ge`.
- Section 3 concluding remark on optimal `(2d + 1)`-tuple volume `w(d)` (lines 216–217):
  `quantitative_fractional_helly_two_mul_of_hellyVolume`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_12268

open Convex Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ENNReal Finset InnerProductSpace Pointwise RealInnerProductSpace

private lemma volume_box_pi_Icc_sec3 {d : ℕ} (a b : Fin d → ℝ) :
    volume ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
      Set.univ.pi (fun k : Fin d ↦ Set.Icc (a k) (b k))) =
    ∏ k : Fin d, ENNReal.ofReal (b k - a k) := by
  rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi, Measure.pi_pi]
  simp only [Real.volume_Icc]

private lemma tendsto_volume_inter_closedBall_zero {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun m : ℕ ↦ volume (S ∩ closedBall 0 (m + 1 : ℝ))) atTop (𝓝 (volume S)) := by
  have hunion : (⋃ m : ℕ, S ∩ closedBall 0 (m + 1 : ℝ)) = S := by
    ext x; simp only [mem_iUnion, mem_inter_iff, mem_closedBall_zero_iff]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    exact ⟨m, hx, by linarith⟩
  have ht := tendsto_measure_iUnion_atTop (μ := volume)
    (s := fun m : ℕ ↦ S ∩ closedBall 0 (m + 1 : ℝ)) fun a b hab ↦
      inter_subset_inter_right S (closedBall_subset_closedBall (by gcongr))
  rwa [hunion] at ht

/-- **Inner Claim on covering halfspace intersections.** Let `F` be a family of bounded convex sets
in `EuclideanSpace ℝ (Fin d)` (`1 ≤ d`), `J₀` a `(2 * d - 1)`-element index subset, and `k ∉ J₀`
an index such that `1 ≤ volume (⋂ i ∈ insert k J₀, F i)` and `J₀` maximizes
`coveringHalfspaceParam hd (⋂ i ∈ J, F i)` among all `(2 * d - 1)`-element subsets
`J ⊆ insert k J₀`. Then for any `w` satisfying `IsHellyVolume2dPlus1Bound d w`,
`ENNReal.ofReal w ≤ volume (coveringHalfspace hd (⋂ i ∈ J₀, F i) ∩ F k ∩ ⋂ i ∈ J₀, F i)`. -/
theorem volume_inter_coveringHalfspace_ge {d n : ℕ} (hd : 1 ≤ d) {w : ℝ}
    (hw : IsHellyVolume2dPlus1Bound d w)
    {F : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hconv : ∀ i, Convex ℝ (F i)) (hbdd : ∀ i, Bornology.IsBounded (F i))
    {J₀ : Finset (Fin n)} (hJ₀_card : #J₀ = 2 * d - 1) {k : Fin n} (hk : k ∉ J₀)
    (hgood : 1 ≤ volume (⋂ i ∈ insert k J₀, F i))
    (hmax : ∀ J₁ ∈ (insert k J₀).powersetCard (2 * d - 1),
      coveringHalfspaceParam hd (⋂ i ∈ J₁, F i) ≤ coveringHalfspaceParam hd (⋂ i ∈ J₀, F i)) :
    ENNReal.ofReal w ≤
      volume (coveringHalfspace hd (⋂ i ∈ J₀, F i) ∩ F k ∩ ⋂ i ∈ J₀, F i) := by
  classical
  set H₀ : Set (EuclideanSpace ℝ (Fin d)) := coveringHalfspace hd (⋂ i ∈ J₀, F i)
  let eJ₀ : Fin (2 * d - 1) ≃ J₀ := (finCongr hJ₀_card.symm).trans J₀.equivFin.symm
  let G : Fin (2 * d + 1) → Set (EuclideanSpace ℝ (Fin d)) := fun j ↦
    if (j : ℕ) = 0 then H₀
    else if (j : ℕ) = 1 then F k
    else F (eJ₀ ⟨(j : ℕ) - 2, by omega⟩).1
  have hG_conv : ∀ j, Convex ℝ (G j) := fun j ↦ by
    dsimp only [G]
    split_ifs
    · exact convex_coordHalfspace hd _
    · exact hconv k
    · exact hconv _
  have hbdd_inter {J : Finset (Fin n)} (hJne : J.Nonempty) :
      Bornology.IsBounded (⋂ i ∈ J, F i) := by
    obtain ⟨i₀, hi₀⟩ := hJne
    exact (hbdd i₀).subset (biInter_subset_of_mem hi₀)
  have hG_sub : ∀ idx : Fin (2 * d + 1), 1 ≤ volume (⋂ j ≠ idx, G j) := fun idx ↦ by
    by_cases hidx0 : (idx : ℕ) = 0
    · refine hgood.trans (measure_mono fun x hx ↦ mem_iInter₂.mpr fun j hj ↦ ?_)
      have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext (h.trans hidx0.symm))
      dsimp only [G]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0]
      split_ifs with hj1
      · exact mem_iInter₂.mp hx k (Finset.mem_insert_self k J₀)
      · exact mem_iInter₂.mp hx _ (Finset.mem_insert_of_mem (eJ₀ _).2)
    · by_cases hidx1 : (idx : ℕ) = 1
      · have hJ₀_ne : J₀.Nonempty := Finset.card_pos.mp (by omega)
        have hJ₀_vol : 1 ≤ volume (⋂ i ∈ J₀, F i) :=
          hgood.trans (measure_mono (biInter_mono (Finset.subset_insert k J₀) fun _ _ ↦ Subset.rfl))
        have hcov := volume_inter_coveringHalfspace hd
          (convex_iInter₂ fun i _ ↦ hconv i) (hbdd_inter hJ₀_ne) hJ₀_vol
        rw [← hcov]
        refine measure_mono fun x ⟨hxJ₀, hxH₀⟩ ↦ mem_iInter₂.mpr fun j hj ↦ ?_
        have hj1 : (j : ℕ) ≠ 1 := fun h ↦ hj (Fin.ext (h.trans hidx1.symm))
        dsimp only [G]
        split_ifs with hj0
        · exact hxH₀
        · exact mem_iInter₂.mp hxJ₀ _ (eJ₀ _).2
      · let r : Fin (2 * d - 1) := ⟨(idx : ℕ) - 2, by omega⟩
        let d₀ : Fin n := (eJ₀ r).1
        have hd₀ : d₀ ∈ J₀ := (eJ₀ r).2
        let J₁ : Finset (Fin n) := insert k (J₀.erase d₀)
        have hk_not_erase : k ∉ J₀.erase d₀ := fun h ↦ hk (Finset.mem_of_mem_erase h)
        have hJ₁_sub : J₁ ⊆ insert k J₀ :=
          Finset.insert_subset_insert k (Finset.erase_subset d₀ J₀)
        have hJ₁_card : #J₁ = 2 * d - 1 := by
          rw [Finset.card_insert_of_notMem hk_not_erase, Finset.card_erase_of_mem hd₀, hJ₀_card]
          omega
        have hJ₁_mem : J₁ ∈ (insert k J₀).powersetCard (2 * d - 1) :=
          Finset.mem_powersetCard.mpr ⟨hJ₁_sub, hJ₁_card⟩
        have hJ₁_ne : J₁.Nonempty := ⟨k, Finset.mem_insert_self k _⟩
        have hJ₁_vol : 1 ≤ volume (⋂ i ∈ J₁, F i) :=
          hgood.trans (measure_mono (biInter_mono hJ₁_sub fun _ _ ↦ Subset.rfl))
        have hH₁_sub_H₀ : coveringHalfspace hd (⋂ i ∈ J₁, F i) ⊆ H₀ :=
          coveringHalfspace_mono_of_param_le hd (hmax J₁ hJ₁_mem)
        have hcov₁ := volume_inter_coveringHalfspace hd
          (convex_iInter₂ fun i _ ↦ hconv i) (hbdd_inter hJ₁_ne) hJ₁_vol
        rw [← hcov₁]
        refine measure_mono fun x ⟨hxJ₁, hxH₁⟩ ↦ mem_iInter₂.mpr fun j hj ↦ ?_
        dsimp only [G]
        split_ifs with hj0 hj1
        · exact hH₁_sub_H₀ hxH₁
        · exact mem_iInter₂.mp hxJ₁ k (Finset.mem_insert_self k _)
        · let m : Fin (2 * d - 1) := ⟨(j : ℕ) - 2, by omega⟩
          have hmr : m ≠ r := fun h ↦ by
            have hval : (j : ℕ) - 2 = (idx : ℕ) - 2 := congrArg Fin.val h
            exact hj (Fin.ext (by omega))
          have hne_d₀ : (eJ₀ m).1 ≠ d₀ := fun h ↦ hmr (eJ₀.injective (Subtype.ext h))
          exact mem_iInter₂.mp hxJ₁ (eJ₀ m).1
            (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_d₀, (eJ₀ m).2⟩))
  have hinter_eq : (⋂ j, G j) = H₀ ∩ F k ∩ ⋂ i ∈ J₀, F i := by
    ext x
    simp only [mem_iInter, mem_inter_iff]
    refine ⟨fun hx ↦ ⟨⟨?_, ?_⟩, fun i hi ↦ ?_⟩, fun ⟨⟨hxH₀, hxk⟩, hxJ₀⟩ j ↦ ?_⟩
    · have hx0 := hx ⟨0, by omega⟩; dsimp only [G] at hx0; exact hx0
    · have hx1 := hx ⟨1, by omega⟩; dsimp only [G] at hx1; exact hx1
    · let r := eJ₀.symm ⟨i, hi⟩
      have hxr := hx ⟨(r : ℕ) + 2, by omega⟩
      dsimp only [G] at hxr
      have hidx_eq : (⟨(r : ℕ) + 2 - 2, by omega⟩ : Fin (2 * d - 1)) = r :=
        Fin.ext (Nat.add_sub_cancel _ 2)
      rw [hidx_eq] at hxr
      have hr_eq : (eJ₀ r).1 = i := congrArg Subtype.val (eJ₀.apply_symm_apply ⟨i, hi⟩)
      rwa [hr_eq] at hxr
    · dsimp only [G]
      split_ifs
      · exact hxH₀
      · exact hxk
      · exact hxJ₀ _ (eJ₀ _).2
  rw [← hinter_eq]
  exact hw G hG_conv hG_sub

private lemma qfh_two_mul_bounded {d : ℕ} (hd : 1 ≤ d) {w θ : ℝ}
    (hw_pos : 0 < w) (hw : IsHellyVolume2dPlus1Bound d w) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ c₀ > 0, ∀ {n : ℕ}, 2 * d ≤ n → ∀ {α : ℝ}, 0 < α →
      ∀ {F : Fin n → Set (EuclideanSpace ℝ (Fin d))},
        (∀ i, Convex ℝ (F i)) → (∀ i, Bornology.IsBounded (F i)) →
        α * (n.choose (2 * d) : ℝ) ≤
          (#(((Finset.univ : Finset (Fin n)).powersetCard (2 * d)).filter
            (fun I ↦ 1 ≤ volume (⋂ i ∈ I, F i))) : ℝ) →
        ∃ S : Finset (Fin n), c₀ * α * (n : ℝ) ≤ (#S : ℝ) ∧
          ENNReal.ofReal (θ * w) ≤ volume (⋂ i ∈ S, F i) := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hw_le1 : w ≤ 1 := le_one_of_isHellyVolume2dPlus1Bound hw
  obtain ⟨m', Mnet, hm'1, hMnet⟩ :=
    exists_finite_interior_cover_closedBall hd (sq_pos_of_pos hd_pos) hw_pos hθ
  have hm'_pos : (0 : ℝ) < m' := Nat.cast_pos.mpr (by omega)
  set c₀ : ℝ := 1 / (4 * (d : ℝ) * (m' : ℝ))
  have hc₀_pos : 0 < c₀ := by positivity
  refine ⟨c₀, hc₀_pos, fun {n} hn {α} hα {F} hconv hbdd hgood ↦ ?_⟩
  set 𝒢 : Finset (Finset (Fin n)) :=
    ((Finset.univ : Finset (Fin n)).powersetCard (2 * d)).filter
      (fun I ↦ 1 ≤ volume (⋂ i ∈ I, F i))
  have hchoose_pos : (0 : ℝ) < (n.choose (2 * d) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hn)
  have h𝒢_le : (#𝒢 : ℝ) ≤ (n.choose (2 * d) : ℝ) := by
    have hnat : #𝒢 ≤ n.choose (2 * d) :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
    exact_mod_cast hnat
  have hα_le1 : α ≤ 1 :=
    le_of_mul_le_mul_right (hgood.trans (by simpa using h𝒢_le)) hchoose_pos
  by_cases hn4 : n < 4 * d
  · have h𝒢_ne : 𝒢.Nonempty :=
      Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (mul_pos hα hchoose_pos) hgood))
    obtain ⟨I₀, hI₀⟩ := h𝒢_ne
    have hI₀_card : #I₀ = 2 * d := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI₀).1).2
    have hI₀_vol : 1 ≤ volume (⋂ i ∈ I₀, F i) := (Finset.mem_filter.mp hI₀).2
    refine ⟨I₀, ?_, (ENNReal.ofReal_le_one.mpr (by nlinarith [hθ.2, hw_le1])).trans hI₀_vol⟩
    rw [hI₀_card]
    have hc₀_le : c₀ ≤ 1 / (4 * (d : ℝ)) := by
      dsimp only [c₀]
      have hm'r : (1 : ℝ) ≤ m' := by exact_mod_cast hm'1
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hn_lt : (n : ℝ) ≤ 4 * (d : ℝ) := by exact_mod_cast hn4.le
    have h1 : (1 / (4 * (d : ℝ))) * 1 * (4 * (d : ℝ)) = 1 := by field_simp [hd_pos.ne']
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    calc c₀ * α * (n : ℝ)
        ≤ (1 / (4 * (d : ℝ))) * 1 * (4 * (d : ℝ)) := by gcongr
      _ = 1 := h1
      _ ≤ (d : ℝ) := hd1
      _ ≤ ((2 * d : ℕ) : ℝ) := by push_cast; linarith
  · push Not at hn4
    have hex_J : ∀ I : 𝒢, ∃ J ∈ (Finset.univ : Finset (Fin n)).powersetCard (2 * d - 1),
        J ⊆ I.1 ∧ ∀ J₁ ∈ I.1.powersetCard (2 * d - 1),
          coveringHalfspaceParam hd (⋂ i ∈ J₁, F i) ≤
            coveringHalfspaceParam hd (⋂ i ∈ J, F i) := fun I ↦ by
      have hI_card : #I.1 = 2 * d := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp I.2).1).2
      have hsub_ne : (I.1.powersetCard (2 * d - 1)).Nonempty := by
        rw [← Finset.card_pos, Finset.card_powersetCard, hI_card]
        exact Nat.choose_pos (by omega)
      obtain ⟨J, hJ_mem, hJ_max⟩ := (I.1.powersetCard (2 * d - 1)).exists_max_image
        (fun J ↦ coveringHalfspaceParam hd (⋂ i ∈ J, F i)) hsub_ne
      obtain ⟨hJI, hJ_card⟩ := Finset.mem_powersetCard.mp hJ_mem
      exact ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, hJ_card⟩, hJI, hJ_max⟩
    choose ψ hψ_mem hψ_sub hψ_max using hex_J
    set 𝒟 : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard (2 * d - 1)
    have h𝒟_card : #𝒟 = n.choose (2 * d - 1) := by simp [𝒟]
    have hsum_fib : ∑ J ∈ 𝒟, #(𝒢.attach.filter (fun I ↦ ψ I = J)) = #𝒢 := by
      have h1 := Finset.sum_fiberwise_of_maps_to (s := 𝒢.attach) (t := 𝒟) (g := ψ)
        (fun I _ ↦ hψ_mem I) (fun _ ↦ (1 : ℕ))
      simpa [Finset.sum_const, smul_eq_mul] using h1
    obtain ⟨J₀, hJ₀_mem, hJ₀_max⟩ := 𝒟.exists_max_image
      (fun J ↦ #(𝒢.attach.filter (fun I ↦ ψ I = J)))
      (Finset.card_pos.mp (by rw [h𝒟_card]; exact Nat.choose_pos (by omega)))
    have hJ₀_card : #J₀ = 2 * d - 1 := (Finset.mem_powersetCard.mp hJ₀_mem).2
    set fib : Finset 𝒢 := 𝒢.attach.filter (fun I ↦ ψ I = J₀)
    have hcard_mul : #𝒢 ≤ #𝒟 * #fib := by
      calc #𝒢 = ∑ J ∈ 𝒟, #(𝒢.attach.filter (fun I ↦ ψ I = J)) := hsum_fib.symm
        _ ≤ ∑ _J ∈ 𝒟, #fib := Finset.sum_le_sum fun J hJ ↦ hJ₀_max J hJ
        _ = #𝒟 * #fib := by rw [Finset.sum_const, smul_eq_mul]
    have hfib_lb : (α / (4 * (d : ℝ))) * (n : ℝ) ≤ (#fib : ℝ) := by
      have hchoose_eq :
          (n.choose (2 * d) : ℝ) * (2 * (d : ℝ)) =
            (n.choose (2 * d - 1) : ℝ) * ((n : ℝ) - ((2 * d - 1 : ℕ) : ℝ)) := by
        have hnat := Nat.choose_succ_right_eq n (2 * d - 1)
        rw [show 2 * d - 1 + 1 = 2 * d from by omega] at hnat
        have hcast : ((n.choose (2 * d) * (2 * d) : ℕ) : ℝ) =
            ((n.choose (2 * d - 1) * (n - (2 * d - 1)) : ℕ) : ℝ) := congrArg Nat.cast hnat
        push_cast [Nat.cast_sub (by omega : 2 * d - 1 ≤ n)] at hcast
        exact hcast
      have hnd_pos : (0 : ℝ) < (n.choose (2 * d - 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have h1 : α * (n.choose (2 * d) : ℝ) ≤ (n.choose (2 * d - 1) : ℝ) * (#fib : ℝ) :=
        hgood.trans ((by exact_mod_cast hcard_mul : (#𝒢 : ℝ) ≤ (#𝒟 * #fib : ℕ)).trans_eq
          (by rw [Nat.cast_mul, h𝒟_card]))
      have hn_half : (n : ℝ) / 2 ≤ (n : ℝ) - ((2 * d - 1 : ℕ) : ℝ) := by
        have hsub_cast : ((2 * d - 1 : ℕ) : ℝ) = 2 * (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ 2 * d)]; push_cast; ring
        have hn4r : 4 * (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
        linarith
      have h2 : (n.choose (2 * d - 1) : ℝ) * ((α / (4 * (d : ℝ))) * (n : ℝ)) ≤
          (n.choose (2 * d - 1) : ℝ) * (#fib : ℝ) := by
        calc (n.choose (2 * d - 1) : ℝ) * ((α / (4 * (d : ℝ))) * (n : ℝ))
            = (α / (2 * (d : ℝ))) * ((n.choose (2 * d - 1) : ℝ) * ((n : ℝ) / 2)) := by ring
          _ ≤ (α / (2 * (d : ℝ))) *
                ((n.choose (2 * d - 1) : ℝ) * ((n : ℝ) - ((2 * d - 1 : ℕ) : ℝ))) := by
              gcongr
          _ = (α / (2 * (d : ℝ))) * ((n.choose (2 * d) : ℝ) * (2 * (d : ℝ))) := by
              rw [hchoose_eq]
          _ = α * (n.choose (2 * d) : ℝ) := by field_simp [hd_pos.ne']
          _ ≤ (n.choose (2 * d - 1) : ℝ) * (#fib : ℝ) := h1
      exact le_of_mul_le_mul_left h2 hnd_pos
    have hfib_ne : fib.Nonempty := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      exact Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hfib_lb))
    have hex_k : ∀ I : fib, ∃ k : Fin n, k ∉ J₀ ∧ I.1.1 = insert k J₀ := fun I ↦ by
      have hψ_I : ψ I.1 = J₀ := (Finset.mem_filter.mp I.2).2
      have hI_mem : (I.1 : Finset (Fin n)) ∈ 𝒢 := I.1.property
      have hI_card : #(I.1 : Finset (Fin n)) = 2 * d :=
        (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI_mem).1).2
      obtain ⟨k, hkI, hkJ₀⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card (by omega : #J₀ < #(I.1 : Finset (Fin n)))
      refine ⟨k, hkJ₀, (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset hkI (hψ_I ▸ hψ_sub I.1))
        (by rw [Finset.card_insert_of_notMem hkJ₀, hJ₀_card, hI_card]; omega)).symm⟩
    choose kOf hkOf_not hkOf_eq using hex_k
    have hkOf_inj : Function.Injective kOf := fun I₁ I₂ hkeq ↦ by
      apply Subtype.ext; apply Subtype.ext
      rw [hkOf_eq I₁, hkOf_eq I₂, hkeq]
    set F₀ : Finset (Fin n) := Finset.univ.image kOf
    have hF₀_card : #F₀ = #fib := by
      rw [Finset.card_image_of_injective _ hkOf_inj, Finset.card_univ, Fintype.card_coe]
    obtain ⟨I_rep, hI_rep⟩ := hfib_ne
    have hJ₀_ne : J₀.Nonempty := Finset.card_pos.mp (by omega)
    have hJ₀_bdd : Bornology.IsBounded (⋂ i ∈ J₀, F i) := by
      obtain ⟨i₀, hi₀⟩ := hJ₀_ne
      exact (hbdd i₀).subset (biInter_subset_of_mem hi₀)
    have hJ₀_vol : 1 ≤ volume (⋂ i ∈ J₀, F i) := by
      have hI_vol : 1 ≤ volume (⋂ i ∈ (I_rep : Finset (Fin n)), F i) :=
        (Finset.mem_filter.mp I_rep.2).2
      have hψ_rep : ψ I_rep = J₀ := (Finset.mem_filter.mp hI_rep).2
      exact hI_vol.trans (measure_mono (biInter_mono (hψ_rep ▸ hψ_sub I_rep) fun _ _ ↦ Subset.rfl))
    set H₀ : Set (EuclideanSpace ℝ (Fin d)) := coveringHalfspace hd (⋂ i ∈ J₀, F i)
    set L : Set (EuclideanSpace ℝ (Fin d)) := (⋂ i ∈ J₀, F i) ∩ H₀
    have hL_conv : Convex ℝ L :=
      (convex_iInter₂ fun i _ ↦ hconv i).inter (convex_coordHalfspace hd _)
    have hL_bdd : Bornology.IsBounded L := hJ₀_bdd.subset inter_subset_left
    have hL_vol : volume L = 1 :=
      volume_inter_coveringHalfspace hd (convex_iInter₂ fun i _ ↦ hconv i) hJ₀_bdd hJ₀_vol
    obtain ⟨f, hf_det, hf_sub⟩ := exists_volume_preserving_subset_closedBall_sq hd
      hL_conv hL_bdd hL_vol
    have hclaim_F₀ : ∀ k ∈ F₀, ENNReal.ofReal w ≤ volume (F k ∩ L) := by
      intro k hkF₀
      obtain ⟨I, -, rfl⟩ := Finset.mem_image.mp hkF₀
      have hψ_I : ψ I.1 = J₀ := (Finset.mem_filter.mp I.2).2
      have hI_mem : (I.1 : Finset (Fin n)) ∈ 𝒢 := I.1.property
      have hI_vol : 1 ≤ volume (⋂ i ∈ insert (kOf I) J₀, F i) := by
        rw [← hkOf_eq I]
        exact (Finset.mem_filter.mp hI_mem).2
      have hmax_I : ∀ J₁ ∈ (insert (kOf I) J₀).powersetCard (2 * d - 1),
          coveringHalfspaceParam hd (⋂ i ∈ J₁, F i) ≤
            coveringHalfspaceParam hd (⋂ i ∈ J₀, F i) := by
        rw [← hkOf_eq I, ← hψ_I]
        exact hψ_max I.1
      have hge := volume_inter_coveringHalfspace_ge hd hw hconv hbdd hJ₀_card
        (hkOf_not I) hI_vol hmax_I
      have heq_set : H₀ ∩ F (kOf I) ∩ (⋂ i ∈ J₀, F i) = F (kOf I) ∩ L := by
        ext x; simp only [L, mem_inter_iff]; tauto
      rwa [heq_set] at hge
    have hbin : ∀ k : F₀, ∃ j : Fin m',
        IsConvexBody (Mnet j) ∧ ENNReal.ofReal (θ * w) ≤ volume (Mnet j) ∧
        f.symm '' Mnet j ⊆ F k.1 := by
      intro k
      set Ck : Set (EuclideanSpace ℝ (Fin d)) := f '' (F k.1 ∩ L)
      have hCk_conv : Convex ℝ Ck := ((hconv k.1).inter hL_conv).affine_image f.toAffineMap
      have hCk_sub_cl : closure Ck ⊆ closedBall 0 ((d : ℝ) ^ 2) := by
        refine closure_minimal ?_ isClosed_closedBall
        exact (image_mono (inter_subset_right.trans subset_closure)).trans hf_sub
      have hCk_vol : ENNReal.ofReal w ≤ volume (closure Ck) := by
        rw [measure_congr (closure_ae_eq_of_null_frontier (hCk_conv.addHaar_frontier volume)),
          Measure.addHaar_image_affineEquiv volume f, hf_det, ENNReal.ofReal_one, one_mul]
        exact hclaim_F₀ k.1 k.2
      obtain ⟨j, hj_body, hj_vol, hj_int⟩ := hMnet (closure Ck) hCk_conv.closure
        ((isCompact_closedBall 0 ((d : ℝ) ^ 2)).of_isClosed_subset isClosed_closure hCk_sub_cl)
        hCk_sub_cl hCk_vol
      have hCk_int_ne : (interior Ck).Nonempty := by
        have hpos : 0 < volume Ck := by
          rw [Measure.addHaar_image_affineEquiv volume f, hf_det, ENNReal.ofReal_one, one_mul]
          exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hw_pos) (hclaim_F₀ k.1 k.2)
        exact (Convex.addHaar_pos_iff_interior_nonempty hCk_conv (μ := volume)).mp hpos
      have hj_sub_Ck : Mnet j ⊆ Ck := by
        refine hj_int.trans ?_
        rw [hCk_conv.interior_closure_eq_interior_of_nonempty_interior hCk_int_ne]
        exact interior_subset
      refine ⟨j, hj_body, hj_vol, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨x, hx, rfl⟩ := hj_sub_Ck hy
      simpa using hx.1
    choose idx hidx_body hidx_vol hidx_sub using hbin
    have hsum_net : ∑ j : Fin m', #(F₀.attach.filter (fun k ↦ idx k = j)) = #F₀ := by
      have h1 := Finset.sum_fiberwise_of_maps_to (s := F₀.attach) (t := Finset.univ) (g := idx)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ ↦ (1 : ℕ))
      simpa [Finset.sum_const, smul_eq_mul, Finset.card_attach] using h1
    obtain ⟨j₀, -, hj₀_max⟩ := (Finset.univ : Finset (Fin m')).exists_max_image
      (fun j ↦ #(F₀.attach.filter (fun k ↦ idx k = j)))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    set S : Finset (Fin n) := (F₀.attach.filter (fun k ↦ idx k = j₀)).image Subtype.val
    have hS_card_eq : #S = #(F₀.attach.filter (fun k ↦ idx k = j₀)) :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hS_mul : #F₀ ≤ m' * #S := by
      rw [hS_card_eq]
      calc #F₀ = ∑ j : Fin m', #(F₀.attach.filter (fun k ↦ idx k = j)) := hsum_net.symm
        _ ≤ ∑ _j : Fin m', #(F₀.attach.filter (fun k ↦ idx k = j₀)) :=
            Finset.sum_le_sum fun j hj ↦ hj₀_max j hj
        _ = m' * #(F₀.attach.filter (fun k ↦ idx k = j₀)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hS_lb : c₀ * α * (n : ℝ) ≤ (#S : ℝ) := by
      have hF₀_lb : (α / (4 * (d : ℝ))) * (n : ℝ) ≤ (#F₀ : ℝ) := by rwa [hF₀_card]
      have hmul_r : (#F₀ : ℝ) ≤ (m' : ℝ) * (#S : ℝ) := by exact_mod_cast hS_mul
      have h1 : (m' : ℝ) * (c₀ * α * (n : ℝ)) ≤ (m' : ℝ) * (#S : ℝ) := by
        calc (m' : ℝ) * (c₀ * α * (n : ℝ))
            = (α / (4 * (d : ℝ))) * (n : ℝ) := by
                dsimp only [c₀]; field_simp [hm'_pos.ne', hd_pos.ne']
          _ ≤ (#F₀ : ℝ) := hF₀_lb
          _ ≤ (m' : ℝ) * (#S : ℝ) := hmul_r
      exact le_of_mul_le_mul_left h1 hm'_pos
    have hS_ne : S.Nonempty := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      exact Finset.card_pos.mp (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hS_lb))
    obtain ⟨k₀_val, hk₀S⟩ := hS_ne
    obtain ⟨k₀, hk₀_filt, rfl⟩ := Finset.mem_image.mp hk₀S
    have hk₀_idx : idx k₀ = j₀ := (Finset.mem_filter.mp hk₀_filt).2
    have hdet_symm : |LinearMap.det f.symm.linear.toLinearMap| = 1 := by
      have hmul : LinearMap.det f.symm.linear.toLinearMap *
          LinearMap.det f.linear.toLinearMap = 1 := by
        rw [← LinearMap.det_comp,
          show f.symm.linear.toLinearMap.comp f.linear.toLinearMap = LinearMap.id by ext x; simp,
          LinearMap.det_id]
      have habs := congrArg abs hmul
      rw [abs_mul, abs_one, hf_det, mul_one] at habs
      exact habs
    have hM_sub_S : f.symm '' Mnet j₀ ⊆ ⋂ i ∈ S, F i := by
      intro x hx
      refine mem_iInter₂.mpr fun i hiS ↦ ?_
      obtain ⟨k_sub, hk_filt, rfl⟩ := Finset.mem_image.mp hiS
      have hk_idx : idx k_sub = j₀ := (Finset.mem_filter.mp hk_filt).2
      exact hidx_sub k_sub (hk_idx ▸ hx)
    refine ⟨S, hS_lb, ?_⟩
    have hvol_symm : volume (f.symm '' Mnet j₀) = volume (Mnet j₀) := by
      have himg : f.symm '' Mnet j₀ = f.symm 0 +ᵥ (f.symm.linear.toLinearMap '' Mnet j₀) := by
        ext y; simp only [mem_image, mem_vadd_set, vadd_eq_add]
        refine ⟨?_, ?_⟩
        · rintro ⟨x, hx, rfl⟩
          refine ⟨f.symm.linear x, ⟨x, hx, rfl⟩, ?_⟩
          have h := f.symm.map_vadd 0 x; simp only [vadd_eq_add] at h; rw [add_zero] at h
          rw [h, add_comm]
        · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
          refine ⟨x, hx, ?_⟩
          have h := f.symm.map_vadd 0 x; simp only [vadd_eq_add] at h; rw [add_zero] at h
          rw [h, add_comm]; rfl
      rw [himg, measure_vadd, Measure.addHaar_image_linearMap, hdet_symm, ENNReal.ofReal_one,
        one_mul]
    calc ENNReal.ofReal (θ * w)
        ≤ volume (Mnet j₀) := hk₀_idx ▸ hidx_vol k₀
      _ = volume (f.symm '' Mnet j₀) := hvol_symm.symm
      _ ≤ volume (⋂ i ∈ S, F i) := measure_mono hM_sub_S

private lemma ncard_good_eq_card_filter {d n k : ℕ}
    (F : Fin n → Set (EuclideanSpace ℝ (Fin d))) :
    (Set.ncard {I : Finset (Fin n) | I.card = k ∧ 1 ≤ volume (⋂ i ∈ I, F i)} : ℝ) =
      (#(((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun I ↦ 1 ≤ volume (⋂ i ∈ I, F i))) : ℝ) := by
  classical
  have hset : (((Finset.univ : Finset (Fin n)).powersetCard k).filter
      (fun I ↦ 1 ≤ volume (⋂ i ∈ I, F i)) : Set (Finset (Fin n))) =
      {I : Finset (Fin n) | I.card = k ∧ 1 ≤ volume (⋂ i ∈ I, F i)} := by
    ext I; simp [Finset.mem_powersetCard]
  rw [← hset, Set.ncard_coe_finset]

/-- **Quantitative Fractional Helly for `(2d)`-tuples with optimal `(2d + 1)`-Helly volume
threshold `hellyVolume2dPlus1 d`.** For every `1 ≤ d` and `ε > 0`, there exists `c₀ > 0` such that
for every `n ≥ 2 * d`, `α > 0`, and `n`-family `F` of convex sets in `EuclideanSpace ℝ (Fin d)`
with at least `α * n.choose (2 * d)` subfamilies of size `2 * d` intersecting in volume at least
`1`, there exists `S : Finset (Fin n)` with `c₀ * α * n ≤ #S` and
`ENNReal.ofReal ((1 - ε) * hellyVolume2dPlus1 d) ≤ volume (⋂ i ∈ S, F i)`. -/
theorem quantitative_fractional_helly_two_mul_of_hellyVolume {d : ℕ} (hd : 1 ≤ d)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ > 0, ∀ {n : ℕ}, 2 * d ≤ n → ∀ {α : ℝ}, 0 < α →
      ∀ {F : Fin n → Set (EuclideanSpace ℝ (Fin d))},
        (∀ i, Convex ℝ (F i)) →
        α * (n.choose (2 * d) : ℝ) ≤
          (Set.ncard {I : Finset (Fin n) |
            I.card = 2 * d ∧ 1 ≤ volume (⋂ i ∈ I, F i)} : ℝ) →
        ∃ S : Finset (Fin n), c₀ * α * (n : ℝ) ≤ (#S : ℝ) ∧
          ENNReal.ofReal ((1 - ε) * hellyVolume2dPlus1 d) ≤ volume (⋂ i ∈ S, F i) := by
  classical
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  set w := hellyVolume2dPlus1 d
  have hw_gt := isGreatest_hellyVolume2dPlus1 hd
  have hw_pos : 0 < w := lt_of_lt_of_le (Real.rpow_pos_of_pos hd_pos _)
    (rpow_neg_four_mul_le_hellyVolume2dPlus1 hd)
  by_cases hε1 : 1 ≤ ε
  · refine ⟨1, one_pos, fun {n} hn {α} hα {F} _ hgood ↦ ?_⟩
    rw [ncard_good_eq_card_filter] at hgood
    have hchoose_pos : (0 : ℝ) < (n.choose (2 * d) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
    have hle : (#(((Finset.univ : Finset (Fin n)).powersetCard (2 * d)).filter
        (fun I ↦ 1 ≤ volume (⋂ i ∈ I, F i))) : ℝ) ≤ (n.choose (2 * d) : ℝ) := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
    have hα_le1 : α ≤ 1 :=
      le_of_mul_le_mul_right (hgood.trans (by simpa using hle)) hchoose_pos
    refine ⟨Finset.univ, ?_, ?_⟩
    · simp only [one_mul, Finset.card_univ, Fintype.card_fin]
      exact mul_le_of_le_one_left (Nat.cast_nonneg n) hα_le1
    · rw [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hw_pos.le)]
      exact bot_le
  · push Not at hε1
    set θ₁ : ℝ := Real.sqrt (1 - ε)
    have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
    have hθ₁_pos : 0 < θ₁ := Real.sqrt_pos.mpr h1ε_pos
    have hθ₁_lt1 : θ₁ < 1 := (Real.sqrt_lt' one_pos).mpr (by linarith)
    have hθ₁_sq : θ₁ * θ₁ = 1 - ε := Real.mul_self_sqrt h1ε_pos.le
    obtain ⟨c₀, hc₀_pos, hbd_thm⟩ := qfh_two_mul_bounded hd hw_pos hw_gt.1 ⟨hθ₁_pos, hθ₁_lt1⟩
    refine ⟨c₀, hc₀_pos, fun {n} hn {α} hα {F} hconv hgood ↦ ?_⟩
    rw [ncard_good_eq_card_filter] at hgood
    set 𝒢 : Finset (Finset (Fin n)) :=
      ((Finset.univ : Finset (Fin n)).powersetCard (2 * d)).filter
        (fun I ↦ 1 ≤ volume (⋂ i ∈ I, F i))
    have hR_each : ∀ I : 𝒢,
        ∃ R : ℕ, ENNReal.ofReal θ₁ ≤ volume ((⋂ i ∈ I.1, F i) ∩ closedBall 0 (R + 1 : ℝ)) :=
      fun I ↦ by
        have hlt : ENNReal.ofReal θ₁ < volume (⋂ i ∈ I.1, F i) :=
          lt_of_lt_of_le (by simpa [ENNReal.ofReal_one] using
            (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr hθ₁_lt1) (Finset.mem_filter.mp I.2).2
        obtain ⟨m, hm⟩ :=
          ((tendsto_volume_inter_closedBall_zero (⋂ i ∈ I.1, F i)).eventually
            (Ioi_mem_nhds hlt)).exists
        exact ⟨m, hm.le⟩
    choose RI hRI using hR_each
    set R : ℕ := Finset.univ.sup RI
    set s : ℝ := θ₁ ^ (-(d : ℝ)⁻¹)
    have hs_pos : 0 < s := Real.rpow_pos_of_pos hθ₁_pos _
    have hs_pow : s ^ d = θ₁⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hθ₁_pos.le, neg_mul,
        inv_mul_cancel₀ hd_pos.ne', Real.rpow_neg_one]
    let F' : Fin n → Set (EuclideanSpace ℝ (Fin d)) :=
      fun i ↦ s • (F i ∩ closedBall 0 (R + 1 : ℝ))
    have hF'_conv : ∀ i, Convex ℝ (F' i) :=
      fun i ↦ ((hconv i).inter (convex_closedBall 0 _)).smul s
    have hF'_bdd : ∀ i, Bornology.IsBounded (F' i) := fun _ ↦
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) (R + 1 : ℝ)).image
        (continuous_const_smul s)).isBounded.subset (smul_set_mono inter_subset_right)
    have h𝒢_sub : 𝒢 ⊆ ((Finset.univ : Finset (Fin n)).powersetCard (2 * d)).filter
        (fun I ↦ 1 ≤ volume (⋂ i ∈ I, F' i)) := by
      intro I hI
      have hI_card : #I = 2 * d := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2
      obtain ⟨i₀, hi₀⟩ : I.Nonempty := Finset.card_pos.mp (by omega)
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hI).1, ?_⟩
      have hinter_eq : (⋂ i ∈ I, F' i) = s • ((⋂ i ∈ I, F i) ∩ closedBall 0 (R + 1 : ℝ)) := by
        ext y
        simp only [F', mem_iInter, mem_smul_set, mem_inter_iff]
        refine ⟨fun hy ↦ ⟨s⁻¹ • y, ⟨fun i hi ↦ ?_, ?_⟩,
            by rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]⟩,
          fun ⟨x, ⟨hxF, hxB⟩, hxy⟩ i hi ↦ ⟨x, ⟨hxF i hi, hxB⟩, hxy⟩⟩
        · obtain ⟨x, ⟨hxF, _⟩, hxy⟩ := hy i hi
          rwa [show s⁻¹ • y = x by rw [← hxy, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]]
        · obtain ⟨x, ⟨_, hxB⟩, hxy⟩ := hy i₀ hi₀
          rwa [show s⁻¹ • y = x by rw [← hxy, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]]
      rw [hinter_eq, Measure.addHaar_smul_of_nonneg volume hs_pos.le,
        finrank_euclideanSpace_fin, hs_pow]
      have hRI_le : RI ⟨I, hI⟩ ≤ R := Finset.le_sup (f := RI) (Finset.mem_univ (⟨I, hI⟩ : 𝒢))
      have hvol_ge : ENNReal.ofReal θ₁ ≤ volume ((⋂ i ∈ I, F i) ∩ closedBall 0 (R + 1 : ℝ)) :=
        (hRI ⟨I, hI⟩).trans (measure_mono (inter_subset_inter_right _
          (closedBall_subset_closedBall (by gcongr))))
      calc (1 : ℝ≥0∞) = ENNReal.ofReal θ₁⁻¹ * ENNReal.ofReal θ₁ := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hθ₁_pos.le), inv_mul_cancel₀ hθ₁_pos.ne',
              ENNReal.ofReal_one]
        _ ≤ ENNReal.ofReal θ₁⁻¹ * volume ((⋂ i ∈ I, F i) ∩ closedBall 0 (R + 1 : ℝ)) := by gcongr
    have hgood_F' : α * (n.choose (2 * d) : ℝ) ≤
        (#(((Finset.univ : Finset (Fin n)).powersetCard (2 * d)).filter
          (fun I ↦ 1 ≤ volume (⋂ i ∈ I, F' i))) : ℝ) :=
      hgood.trans (by exact_mod_cast Finset.card_le_card h𝒢_sub)
    obtain ⟨S, hS_card, hS_vol⟩ := hbd_thm hn hα hF'_conv hF'_bdd hgood_F'
    refine ⟨S, hS_card, ?_⟩
    have hF'_sub_sF : (⋂ i ∈ S, F' i) ⊆ s • (⋂ i ∈ S, F i) := by
      intro y hy
      refine ⟨s⁻¹ • y, mem_iInter₂.mpr fun i hi ↦ ?_,
        by change s • (s⁻¹ • y) = y; rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]⟩
      obtain ⟨x, ⟨hxF, _⟩, hxy⟩ := mem_iInter₂.mp hy i hi
      rwa [show s⁻¹ • y = x by rw [← hxy, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]]
    have hscaled : ENNReal.ofReal (θ₁ * w) ≤ ENNReal.ofReal θ₁⁻¹ * volume (⋂ i ∈ S, F i) := by
      calc ENNReal.ofReal (θ₁ * w) ≤ volume (⋂ i ∈ S, F' i) := hS_vol
        _ ≤ volume (s • (⋂ i ∈ S, F i)) := measure_mono hF'_sub_sF
        _ = ENNReal.ofReal θ₁⁻¹ * volume (⋂ i ∈ S, F i) := by
            rw [Measure.addHaar_smul_of_nonneg volume hs_pos.le, finrank_euclideanSpace_fin, hs_pow]
    calc ENNReal.ofReal ((1 - ε) * w)
        = ENNReal.ofReal (θ₁ * (θ₁ * w)) := by rw [← mul_assoc, hθ₁_sq]
      _ = ENNReal.ofReal θ₁ * ENNReal.ofReal (θ₁ * w) := ENNReal.ofReal_mul hθ₁_pos.le
      _ ≤ ENNReal.ofReal θ₁ * (ENNReal.ofReal θ₁⁻¹ * volume (⋂ i ∈ S, F i)) := by gcongr
      _ = volume (⋂ i ∈ S, F i) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hθ₁_pos.le, mul_inv_cancel₀ hθ₁_pos.ne',
            ENNReal.ofReal_one, one_mul]

/-- **Quantitative Fractional Helly for `(2d)`-tuples (`(1 - ε) * d ^ (-4 * d)` form).** For every
`1 ≤ d` and `ε > 0`, there exists `c₀ > 0` such that for every `n ≥ 2 * d`, `α > 0`, and `n`-family
`F` of convex sets in `EuclideanSpace ℝ (Fin d)` with at least `α * n.choose (2 * d)` subfamilies
of size `2 * d` intersecting in volume at least `1`, there exists `S : Finset (Fin n)` with
`c₀ * α * n ≤ #S` and `ENNReal.ofReal ((1 - ε) * d ^ (-4 * d)) ≤ volume (⋂ i ∈ S, F i)`. -/
theorem quantitative_fractional_helly_two_mul_eps {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₀ > 0, ∀ {n : ℕ}, 2 * d ≤ n → ∀ {α : ℝ}, 0 < α →
      ∀ {F : Fin n → Set (EuclideanSpace ℝ (Fin d))},
        (∀ i, Convex ℝ (F i)) →
        α * (n.choose (2 * d) : ℝ) ≤
          (Set.ncard {I : Finset (Fin n) |
            I.card = 2 * d ∧ 1 ≤ volume (⋂ i ∈ I, F i)} : ℝ) →
        ∃ S : Finset (Fin n), c₀ * α * (n : ℝ) ≤ (#S : ℝ) ∧
          ENNReal.ofReal ((1 - ε) * (d : ℝ) ^ (-(4 : ℝ) * d)) ≤ volume (⋂ i ∈ S, F i) := by
  obtain ⟨c₀, hc₀_pos, hthm⟩ := quantitative_fractional_helly_two_mul_of_hellyVolume hd hε
  refine ⟨c₀, hc₀_pos, fun {n} hn {α} hα {F} hconv hgood ↦ ?_⟩
  obtain ⟨S, hS_card, hS_vol⟩ := hthm hn hα hconv hgood
  refine ⟨S, hS_card, ?_⟩
  by_cases hε1 : 1 ≤ ε
  · have h1 : (1 - ε) * (d : ℝ) ^ (-(4 : ℝ) * d) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg d) _)
    rw [ENNReal.ofReal_eq_zero.mpr h1]
    exact bot_le
  · push Not at hε1
    exact (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (rpow_neg_four_mul_le_hellyVolume2dPlus1 hd) (by linarith))).trans
      hS_vol

/-- **One-dimensional Quantitative Fractional Helly theorem (`vol ≥ 1`).** For `n ≥ 2`, `α > 0`,
and any `n`-family `F` of convex subsets of `EuclideanSpace ℝ (Fin 1)` with at least
`α * n.choose 2` pairs intersecting in volume at least `1`, there exists `S : Finset (Fin n)` with
`(1 / 4) * α * n ≤ #S` and `1 ≤ volume (⋂ i ∈ S, F i)`. -/
theorem quantitative_fractional_helly_finOne {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α)
    {F : Fin n → Set (EuclideanSpace ℝ (Fin 1))} (hconv : ∀ i, Convex ℝ (F i))
    (hgood : α * (n.choose 2 : ℝ) ≤
      (Set.ncard {I : Finset (Fin n) |
        I.card = 2 ∧ 1 ≤ volume (⋂ i ∈ I, F i)} : ℝ)) :
    ∃ S : Finset (Fin n), (1 / 4 : ℝ) * α * (n : ℝ) ≤ (#S : ℝ) ∧
      1 ≤ volume (⋂ i ∈ S, F i) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let erode : Set (EuclideanSpace ℝ (Fin 1)) → Set (EuclideanSpace ℝ (Fin 1)) :=
    fun C ↦ {x | ∀ t ∈ Set.Ioo (0 : ℝ) 1, x + t • e₀ ∈ C}
  have heq_fin1 (x y : EuclideanSpace ℝ (Fin 1)) (h : x 0 = y 0) : x = y := by
    ext i; fin_cases i; exact h
  have herode_conv {C : Set (EuclideanSpace ℝ (Fin 1))} (hC : Convex ℝ C) :
      Convex ℝ (erode C) := by
    intro x hx y hy a b ha hb hab t ht
    have hcomb : (a • x + b • y) + t • e₀ = a • (x + t • e₀) + b • (y + t • e₀) := by
      calc (a • x + b • y) + t • e₀
          = (a • x + b • y) + (a + b) • (t • e₀) := by rw [hab, one_smul]
        _ = a • (x + t • e₀) + b • (y + t • e₀) := by rw [add_smul, smul_add, smul_add]; abel
    rw [hcomb]
    exact hC (hx t ht) (hy t ht) ha hb hab
  have hvol_of_erode {C : Set (EuclideanSpace ℝ (Fin 1))} (hne : (erode C).Nonempty) :
      1 ≤ volume C := by
    obtain ⟨x₀, hx₀⟩ := hne
    have hseq : ∀ m : ℕ, ENNReal.ofReal (1 - 2 * ((m : ℝ) + 3)⁻¹) ≤ volume C := fun m ↦ by
      set δ : ℝ := ((m : ℝ) + 3)⁻¹
      have hδ_pos : 0 < δ := inv_pos.mpr (by positivity)
      have hδ_le : δ ≤ 1 / 3 :=
        inv_le_of_inv_le₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) m])
      let a : Fin 1 → ℝ := fun _ ↦ x₀ 0 + δ
      let b : Fin 1 → ℝ := fun _ ↦ x₀ 0 + 1 - δ
      have hsub : (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm ⁻¹'
          Set.univ.pi (fun k : Fin 1 ↦ Set.Icc (a k) (b k)) ⊆ C := by
        intro y hy
        have hy0 : y 0 ∈ Set.Icc (x₀ 0 + δ) (x₀ 0 + 1 - δ) := hy 0 trivial
        set t : ℝ := y 0 - x₀ 0
        have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨by dsimp [t]; linarith [hy0.1],
          by dsimp [t]; linarith [hy0.2]⟩
        have hy_eq : y = x₀ + t • e₀ := heq_fin1 _ _ (by simp [e₀, t])
        rw [hy_eq]
        exact hx₀ t ht
      calc ENNReal.ofReal (1 - 2 * δ)
          = ∏ k : Fin 1, ENNReal.ofReal (b k - a k) := by
              simp [a, b]; congr 1; ring
        _ = volume ((MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm ⁻¹'
              Set.univ.pi (fun k : Fin 1 ↦ Set.Icc (a k) (b k))) :=
              (volume_box_pi_Icc_sec3 a b).symm
        _ ≤ volume C := measure_mono hsub
    have htend : Tendsto (fun m : ℕ ↦ ENNReal.ofReal (1 - 2 * ((m : ℝ) + 3)⁻¹))
        atTop (𝓝 (1 : ℝ≥0∞)) := by
      have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 3)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h2 : Tendsto (fun m : ℕ ↦ 1 - 2 * ((m : ℝ) + 3)⁻¹) atTop (𝓝 (1 - 2 * 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.mul h1)
      rw [mul_zero, sub_zero] at h2
      have h3 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp h2
      rw [ENNReal.ofReal_one] at h3
      exact h3
    exact le_of_tendsto htend (Eventually.of_forall hseq)
  have herode_of_vol {C : Set (EuclideanSpace ℝ (Fin 1))} (hC : Convex ℝ C)
      (hvol : 1 ≤ volume C) : (erode C).Nonempty := by
    let J : Set ℝ := (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) '' C
    have hC_ne : C.Nonempty := nonempty_of_measure_ne_zero (lt_of_lt_of_le zero_lt_one hvol).ne'
    have hJ_ne : J.Nonempty := hC_ne.image _
    have hJ_conv : Convex ℝ J := hC.linear_image (EuclideanSpace.proj (𝕜 := ℝ) 0).toLinearMap
    by_cases hbdd : BddBelow J
    · set a : ℝ := sInf J
      refine ⟨a • e₀, fun t ht ↦ ?_⟩
      obtain ⟨u, huJ, hu_lt⟩ := exists_lt_of_csInf_lt hJ_ne (by linarith [ht.1] : a < a + t / 2)
      have hex_v : ∃ v ∈ J, a + t < v := by
        by_contra hall; push Not at hall
        have hbox : C ⊆ (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm ⁻¹'
            Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc a (a + t)) := by
          rintro y hy i _
          fin_cases i
          have hyJ : y 0 ∈ J := ⟨y, hy, rfl⟩
          exact ⟨csInf_le hbdd hyJ, hall (y 0) hyJ⟩
        have hv_le : volume C ≤ ENNReal.ofReal t := by
          refine (measure_mono hbox).trans_eq ?_
          rw [volume_box_pi_Icc_sec3]
          simp
        have hlt1 : ENNReal.ofReal t < 1 := by
          simpa using (ENNReal.ofReal_lt_ofReal_iff one_pos).mpr ht.2
        exact not_lt_of_ge (hvol.trans hv_le) hlt1
      obtain ⟨v, hvJ, hv_gt⟩ := hex_v
      have hmemJ : a + t ∈ J :=
        hJ_conv.ordConnected.out huJ hvJ ⟨by linarith [hu_lt, ht.1], hv_gt.le⟩
      obtain ⟨y, hyC, hy0⟩ := hmemJ
      have hy_eq : a • e₀ + t • e₀ = y := heq_fin1 _ _ (by simp [e₀, hy0])
      rwa [hy_eq]
    · obtain ⟨b₀, hb₀⟩ := hJ_ne
      have hex_u : ∃ u ∈ J, u < b₀ - 2 := by
        by_contra hall; push Not at hall
        exact hbdd ⟨b₀ - 2, hall⟩
      obtain ⟨u, huJ, hu_lt⟩ := hex_u
      refine ⟨(b₀ - 1) • e₀, fun t ht ↦ ?_⟩
      have hmemJ : (b₀ - 1) + t ∈ J :=
        hJ_conv.ordConnected.out huJ hb₀ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨y, hyC, hy0⟩ := hmemJ
      have hy_eq : (b₀ - 1) • e₀ + t • e₀ = y := heq_fin1 _ _ (by simp [e₀, hy0])
      rwa [hy_eq]
  have hgood_erode : α * (n.choose (1 + 1) : ℝ) ≤
      (Set.ncard {I : Finset (Fin n) |
        I.card = 1 + 1 ∧ (⋂ i ∈ I, erode (F i)).Nonempty} : ℝ) := by
    refine hgood.trans ?_
    gcongr
    · exact Set.toFinite _
    · intro hvol
      obtain ⟨x₀, hx₀⟩ := herode_of_vol (convex_iInter₂ fun i _ ↦ hconv i) hvol
      exact ⟨x₀, mem_iInter₂.mpr fun i hi t ht ↦ mem_iInter₂.mp (hx₀ t ht) i hi⟩
  obtain ⟨S, hS_card, x₀, hx₀S⟩ := fractional_helly hn hα (fun i ↦ herode_conv (hconv i))
    hgood_erode
  have hS_lb : (1 / 4 : ℝ) * α * (n : ℝ) ≤ (#S : ℝ) := by
    have hn_r : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (1 / 4 : ℝ) * α * (n : ℝ) ≤ (α / ((1 : ℕ) + 1 : ℝ)) * ((n : ℝ) - (1 : ℕ)) := by
      push_cast; nlinarith
    exact h1.trans hS_card
  refine ⟨S, hS_lb, hvol_of_erode ⟨x₀, fun t ht ↦ mem_iInter₂.mpr fun i hi ↦ ?_⟩⟩
  exact mem_iInter₂.mp hx₀S i hi t ht

/-- **Quantitative Fractional Helly theorem for `(2d)`-tuples (explicit `c₁ = 5` form).**
For every positive integer `d`, there exists `c₀ > 0` such that for every `n ≥ 2 * d`, `α > 0`,
and every `n`-family `F` of convex subsets of `EuclideanSpace ℝ (Fin d)` with at least
`α * n.choose (2 * d)` subfamilies of size `2 * d` intersecting in volume at least `1`, there
exists `S : Finset (Fin n)` with `c₀ * α * n ≤ #S` and
`ENNReal.ofReal (d ^ (-5 * d)) ≤ volume (⋂ i ∈ S, F i)`. -/
theorem quantitative_fractional_helly_two_mul {d : ℕ} (hd : 1 ≤ d) :
    ∃ c₀ > 0, ∀ {n : ℕ}, 2 * d ≤ n → ∀ {α : ℝ}, 0 < α →
      ∀ {F : Fin n → Set (EuclideanSpace ℝ (Fin d))},
        (∀ i, Convex ℝ (F i)) →
        α * (n.choose (2 * d) : ℝ) ≤
          (Set.ncard {I : Finset (Fin n) |
            I.card = 2 * d ∧ 1 ≤ volume (⋂ i ∈ I, F i)} : ℝ) →
        ∃ S : Finset (Fin n), c₀ * α * (n : ℝ) ≤ (#S : ℝ) ∧
          ENNReal.ofReal ((d : ℝ) ^ (-(5 : ℝ) * d)) ≤ volume (⋂ i ∈ S, F i) := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · refine ⟨1 / 4, by norm_num, fun {n} hn {α} hα {F} hconv hgood ↦ ?_⟩
    obtain ⟨S, hS_card, hS_vol⟩ := quantitative_fractional_helly_finOne hn hα hconv hgood
    exact ⟨S, hS_card, by simpa using hS_vol⟩
  · obtain ⟨c₀, hc₀_pos, hthm⟩ :=
      quantitative_fractional_helly_two_mul_eps hd (ε := 1 / 2) (by norm_num)
    refine ⟨c₀, hc₀_pos, fun {n} hn {α} hα {F} hconv hgood ↦ ?_⟩
    obtain ⟨S, hS_card, hS_vol⟩ := hthm hn hα hconv hgood
    refine ⟨S, hS_card, (ENNReal.ofReal_le_ofReal ?_).trans hS_vol⟩
    have hd_r : (2 : ℝ) ≤ d := by exact_mod_cast (Nat.succ_le_of_lt hd2)
    have hd_pos : (0 : ℝ) < d := by linarith
    have hpow_half : (d : ℝ) ^ (-(d : ℝ)) ≤ 1 / 2 := by
      have h1 : (d : ℝ) ^ (-(d : ℝ)) ≤ (d : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 : (d : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.rpow_neg_one, one_div]
        exact inv_anti₀ (by norm_num) hd_r
      exact h1.trans h2
    calc (d : ℝ) ^ (-(5 : ℝ) * d)
        = (d : ℝ) ^ (-(d : ℝ) + -(4 : ℝ) * d) := by ring_nf
      _ = (d : ℝ) ^ (-(d : ℝ)) * (d : ℝ) ^ (-(4 : ℝ) * d) := Real.rpow_add hd_pos _ _
      _ ≤ (1 / 2) * (d : ℝ) ^ (-(4 : ℝ) * d) :=
          mul_le_mul_of_nonneg_right hpow_half (Real.rpow_nonneg hd_pos.le _)
      _ = (1 - 1 / 2 : ℝ) * (d : ℝ) ^ (-(4 : ℝ) * d) := by norm_num

/-- `Finset.powersetCard` variant of `quantitative_fractional_helly_two_mul`. -/
theorem quantitative_fractional_helly_two_mul_finset {d : ℕ} (hd : 1 ≤ d) :
    ∃ c₀ > 0, ∀ {n : ℕ}, 2 * d ≤ n → ∀ {α : ℝ}, 0 < α →
      ∀ {F : Fin n → Set (EuclideanSpace ℝ (Fin d))},
        (∀ i, Convex ℝ (F i)) →
        α * (n.choose (2 * d) : ℝ) ≤
          (#(((Finset.univ : Finset (Fin n)).powersetCard (2 * d)).filter
            (fun I ↦ 1 ≤ volume (⋂ i ∈ I, F i))) : ℝ) →
        ∃ S : Finset (Fin n), c₀ * α * (n : ℝ) ≤ (#S : ℝ) ∧
          ENNReal.ofReal ((d : ℝ) ^ (-(5 : ℝ) * d)) ≤ volume (⋂ i ∈ S, F i) := by
  obtain ⟨c₀, hc₀_pos, hthm⟩ := quantitative_fractional_helly_two_mul hd
  exact ⟨c₀, hc₀_pos, fun {n} hn {α} hα {F} hconv hgood ↦
    hthm hn hα hconv (by rwa [ncard_good_eq_card_filter])⟩

/-- **Existential-constant form of the Quantitative Fractional Helly theorem for `(2d)`-tuples.**
For every positive integer `d`, there exist `c₀ > 0` and `c₁ > 0` such that for every `n ≥ 2 * d`,
`α > 0`, and every `n`-family `F` of convex subsets of `EuclideanSpace ℝ (Fin d)` with at least
`α * n.choose (2 * d)` subfamilies of size `2 * d` intersecting in volume at least `1`, there
exists `S : Finset (Fin n)` with `c₀ * α * n ≤ #S` and
`ENNReal.ofReal (d ^ (-c₁ * d)) ≤ volume (⋂ i ∈ S, F i)`. -/
theorem exists_quantitative_fractional_helly_two_mul {d : ℕ} (hd : 1 ≤ d) :
    ∃ c₀ > 0, ∃ c₁ > 0, ∀ {n : ℕ}, 2 * d ≤ n → ∀ {α : ℝ}, 0 < α →
      ∀ {F : Fin n → Set (EuclideanSpace ℝ (Fin d))},
        (∀ i, Convex ℝ (F i)) →
        α * (n.choose (2 * d) : ℝ) ≤
          (Set.ncard {I : Finset (Fin n) |
            I.card = 2 * d ∧ 1 ≤ volume (⋂ i ∈ I, F i)} : ℝ) →
        ∃ S : Finset (Fin n), c₀ * α * (n : ℝ) ≤ (#S : ℝ) ∧
          ENNReal.ofReal ((d : ℝ) ^ (-c₁ * (d : ℝ))) ≤ volume (⋂ i ∈ S, F i) := by
  obtain ⟨c₀, hc₀_pos, hthm⟩ := quantitative_fractional_helly_two_mul hd
  exact ⟨c₀, hc₀_pos, 5, by norm_num, hthm⟩

/-- Concrete non-vacuity witness for `quantitative_fractional_helly_two_mul` in `ℝ²`
(`d = 2`, `n = 5 ≥ 4`, `α = 1`): five copies of `symmUnitCube 2` satisfy every hypothesis and
admit a subfamily of linear size intersecting in volume at least `2 ^ (-10)`. -/
theorem quantitative_fractional_helly_two_mul_witness_finTwo :
    let F : Fin 5 → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ symmUnitCube 2
    (∀ i, Convex ℝ (F i)) ∧
    1 * ((5 : ℕ).choose (2 * 2) : ℝ) ≤
      (Set.ncard {I : Finset (Fin 5) |
        I.card = 2 * 2 ∧ 1 ≤ volume (⋂ i ∈ I, F i)} : ℝ) ∧
    ∃ S : Finset (Fin 5), S.Nonempty ∧
      ENNReal.ofReal ((2 : ℝ) ^ (-(5 : ℝ) * 2)) ≤ volume (⋂ i ∈ S, F i) := by
  intro F
  have hconv : ∀ i : Fin 5, Convex ℝ (F i) := fun _ ↦ (isConvexBody_symmUnitCube 2).convex
  have hgood : 1 * ((5 : ℕ).choose (2 * 2) : ℝ) ≤
      (Set.ncard {I : Finset (Fin 5) | I.card = 2 * 2 ∧ 1 ≤ volume (⋂ i ∈ I, F i)} : ℝ) := by
    rw [ncard_good_eq_card_filter]
    have hall : ((Finset.univ : Finset (Fin 5)).powersetCard 4).filter
        (fun I ↦ 1 ≤ volume (⋂ i ∈ I, F i)) = (Finset.univ : Finset (Fin 5)).powersetCard 4 := by
      refine Finset.filter_eq_self.mpr fun I hI ↦ ?_
      have hne : I.Nonempty :=
        Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hI).2]; omega)
      obtain ⟨i₀, hi₀⟩ := hne
      have heq : (⋂ i ∈ I, F i) = symmUnitCube 2 :=
        subset_antisymm (fun x hx ↦ mem_iInter₂.mp hx i₀ hi₀) (fun x hx ↦ by simp [F, hx])
      rw [heq, volume_symmUnitCube]
      norm_num
    change 1 * ((5 : ℕ).choose 4 : ℝ) ≤ _
    rw [hall, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, one_mul]
  obtain ⟨c₀, hc₀_pos, hthm⟩ := quantitative_fractional_helly_two_mul (d := 2) (by omega)
  obtain ⟨S, hS_card, hS_vol⟩ := hthm (by omega : 2 * 2 ≤ 5) one_pos hconv hgood
  have hS_ne : S.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp
    (lt_of_lt_of_le (by positivity) hS_card))
  exact ⟨hconv, hgood, S, hS_ne, hS_vol⟩

end Papers.arxiv_2402_12268

end
