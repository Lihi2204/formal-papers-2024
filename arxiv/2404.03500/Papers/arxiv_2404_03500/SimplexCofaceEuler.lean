module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lili Mu, Volkmar Welker, "Total positivity
   and two inequalities by Athanasiadis and Tzanaki", arXiv:2404.03500 (arXiv:2404.03500v2),
   https://arxiv.org/abs/2404.03500. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.FiniteCWType
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates

import Mathlib.Analysis.Convex.Contractible
import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Star.HomotopyEquiv
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Homeomorph
import TauCeti.Topology.Homotopy.PuncturedStarConvex

/-!
# Topological Coface Alternating Sums on Triangulated Coordinate Simplices

Formalization under standard Lean axioms of the topological Euler-characteristic coface identity
on finite simplicial complexes homeomorphic to the standard `(u - 1)`-simplex `CoordSimplex u`,
underpinning the centrosymmetry `h_{i,j} = h_{d-i,d-j}` of Proposition 2.1 in Lili Mu and
Volkmar Welker, *Total positivity and two inequalities by Athanasiadis and Tzanaki*
(`arXiv:2404.03500v2`).

## Main declarations

* `Papers.«arxiv-2404.03500».CoordSimplex`
* `Papers.«arxiv-2404.03500».contractibleSpace_coordSimplex`,
  `Papers.«arxiv-2404.03500».eulerChar_coordSimplex`
* `Papers.«arxiv-2404.03500».faceBarycenterPoint`
* `Papers.«arxiv-2404.03500».coface_sum_of_simplicialComplex`

## Source correspondence

* `main.tex` (`arXiv:2404.03500v2`), lines 262–271 (topological
  local Euler characteristic step for Proposition 2.1 `[Atha22]`).

## Formalization notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2404_03500

section SimplexCofaceEuler

private def chainsBelow {α : Type*} [DecidableEq α] (ρ : Finset α) :
    Finset (Finset (Finset α)) :=
  (ρ.powerset.filter fun η ↦ η.Nonempty ∧ η ⊂ ρ).powerset.filter fun C ↦
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x ⊆ y ∨ y ⊆ x

private lemma mem_chainsBelow {α : Type*} [DecidableEq α] {ρ : Finset α}
    {C : Finset (Finset α)} :
    C ∈ chainsBelow ρ ↔
      (∀ η ∈ C, η.Nonempty ∧ η ⊂ ρ) ∧
        ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x ⊆ y ∨ y ⊆ x := by
  simp only [chainsBelow, Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun η hη ↦ (h1 hη).2, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun η hη ↦ ⟨(h1 η hη).2.subset, h1 η hη⟩, h2⟩⟩

private theorem sum_chainsBelow {α : Type*} [DecidableEq α] {ρ : Finset α} (hρ : ρ.Nonempty) :
    ∑ C ∈ chainsBelow ρ, (-1 : ℤ) ^ C.card = (-1 : ℤ) ^ (ρ.card - 1) := by
  suffices h : ∀ n : ℕ, ∀ s : Finset α, s.Nonempty → s.card = n →
      ∑ C ∈ chainsBelow s, (-1 : ℤ) ^ C.card = (-1 : ℤ) ^ (n - 1) from h ρ.card ρ hρ rfl
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hs hcard
    have hn1 : 1 ≤ n := hcard ▸ Finset.card_pos.mpr hs
    let P := s.powerset.filter fun η ↦ η.Nonempty ∧ η ⊂ s
    rcases eq_or_lt_of_le hn1 with rfl | hn2
    · have hP : P = ∅ := by
        ext η; simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false]
        rintro ⟨hηs, hη_ne, hη_ss⟩
        have := Finset.card_lt_card hη_ss; have := Finset.card_pos.mpr hη_ne; omega
      have hcb : chainsBelow s = {∅} := by
        ext C; simp only [chainsBelow, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
        rw [show (s.powerset.filter fun η ↦ η.Nonempty ∧ η ⊂ s) = P from rfl, hP]
        exact ⟨fun h ↦ Finset.subset_empty.mp h.1, fun h ↦ by subst h; simp⟩
      simp [hcb]
    · have hmax_mem : ∀ C ∈ chainsBelow s, C.Nonempty → C.biUnion id ∈ C := fun C hC hC_ne ↦ by
        have hch := (Finset.mem_filter.mp hC).2
        obtain ⟨η, hηC, hη_max⟩ := C.exists_max_image Finset.card hC_ne
        have hall : ∀ ξ ∈ C, ξ ⊆ η := fun ξ hξ ↦ by
          by_cases hξη : ξ = η
          · exact hξη ▸ Finset.Subset.rfl
          · rcases hch ξ hξ η hηC hξη with hsub | hsup
            · exact hsub
            · exact Finset.eq_of_subset_of_card_le hsup (hη_max ξ hξ) ▸ Finset.Subset.rfl
        have heq : C.biUnion id = η := Finset.Subset.antisymm (Finset.biUnion_subset.mpr hall)
          (Finset.subset_biUnion_of_mem id hηC)
        exact heq ▸ hηC
      have hsplit : chainsBelow s = insert ∅ (P.biUnion fun η ↦
          (chainsBelow s).filter fun C ↦ C.Nonempty ∧ C.biUnion id = η) := by
        ext C; simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter]
        refine ⟨fun hC ↦ ?_, fun h ↦ ?_⟩
        · rcases C.eq_empty_or_nonempty with rfl | hne
          · exact Or.inl rfl
          · have hm := hmax_mem C hC hne
            have hsubP : C ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hC).1
            exact Or.inr ⟨C.biUnion id, hsubP hm, hC, hne, rfl⟩
        · rcases h with rfl | ⟨_, _, hC, _, _⟩
          · simp [chainsBelow]
          · exact hC
      have hempty_not : (∅ : Finset (Finset α)) ∉ P.biUnion fun η ↦
          (chainsBelow s).filter fun C ↦ C.Nonempty ∧ C.biUnion id = η := by
        simp [Finset.not_nonempty_empty]
      rw [hsplit, Finset.sum_insert hempty_not, Finset.card_empty, pow_zero,
        Finset.sum_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
          hne (h1.2.symm.trans h2.2))]
      have hbij_η : ∀ η ∈ P,
          (∑ C ∈ (chainsBelow s).filter (fun C ↦ C.Nonempty ∧ C.biUnion id = η),
            (-1 : ℤ) ^ C.card) = - (-1 : ℤ) ^ (η.card - 1) := fun η hηP ↦ by
        obtain ⟨hηs, hη_ne, hη_ss⟩ := Finset.mem_filter.mp hηP
        have hstep : (∑ C ∈ (chainsBelow s).filter (fun C ↦ C.Nonempty ∧ C.biUnion id = η),
            (-1 : ℤ) ^ C.card) = - ∑ C' ∈ chainsBelow η, (-1 : ℤ) ^ C'.card := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_bij (fun C _ ↦ C.erase η)
            (fun C hC ↦ ?_) (fun C₁ hC₁ C₂ hC₂ heq ↦ ?_) (fun C' hC' ↦ ?_) (fun C hC ↦ ?_)
          · obtain ⟨hCs, hne, hbu⟩ := Finset.mem_filter.mp hC
            obtain ⟨hCP, hch⟩ := Finset.mem_filter.mp hCs
            refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun ξ hξ ↦ ?_,
              fun x hx y hy hne_xy ↦
                hch x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hne_xy⟩
            obtain ⟨hξη, hξC⟩ := Finset.mem_erase.mp hξ
            have hξP := Finset.mem_powerset.mp hCP hξC
            have hξ_sub : ξ ⊆ η := hbu ▸ Finset.subset_biUnion_of_mem id hξC
            exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hξ_sub,
              (Finset.mem_filter.mp hξP).2.1, ssubset_of_subset_of_ne hξ_sub hξη⟩
          · obtain ⟨hC₁s, hne₁, hbu₁⟩ := Finset.mem_filter.mp hC₁
            obtain ⟨hC₂s, hne₂, hbu₂⟩ := Finset.mem_filter.mp hC₂
            have h₁ := Finset.insert_erase (hbu₁ ▸ hmax_mem C₁ hC₁s hne₁)
            have h₂ := Finset.insert_erase (hbu₂ ▸ hmax_mem C₂ hC₂s hne₂)
            rw [← h₁, ← h₂, heq]
          · obtain ⟨hC'P, hch'⟩ := Finset.mem_filter.mp hC'
            have hη_not : η ∉ C' := fun hm ↦
              (Finset.mem_filter.mp (Finset.mem_powerset.mp hC'P hm)).2.2.ne rfl
            have hsub_η : ∀ ξ ∈ C', ξ ⊆ η := fun ξ hm ↦
              Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp hC'P hm)).1
            refine ⟨insert η C', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_powerset.mpr fun ξ hξ ↦ ?_, ?_⟩, Finset.insert_nonempty _ _, ?_⟩,
              Finset.erase_insert hη_not⟩
            · rcases Finset.mem_insert.mp hξ with rfl | hm
              · exact hηP
              · obtain ⟨_, hne_ξ, hss_ξ⟩ := Finset.mem_filter.mp (Finset.mem_powerset.mp hC'P hm)
                exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
                  (hss_ξ.subset.trans hη_ss.subset), hne_ξ, hss_ξ.trans hη_ss⟩
            · intro x hx y hy hne_xy
              rcases Finset.mem_insert.mp hx with rfl | hx' <;>
                rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact absurd rfl hne_xy
              · exact Or.inr (hsub_η y hy')
              · exact Or.inl (hsub_η x hx')
              · exact hch' x hx' y hy' hne_xy
            · rw [Finset.biUnion_insert, id_eq]
              exact Finset.union_eq_left.mpr (Finset.biUnion_subset.mpr hsub_η)
          · obtain ⟨hCs, hne, hbu⟩ := Finset.mem_filter.mp hC
            have hmem : η ∈ C := hbu ▸ hmax_mem C hCs hne
            rw [← Finset.card_erase_add_one hmem, pow_succ, mul_neg_one]
        rw [hstep, ih η.card (hcard ▸ Finset.card_lt_card hη_ss) η hη_ne rfl]
      rw [Finset.sum_congr rfl hbij_η]
      have hfib : P = (Finset.Icc 1 (n - 1)).biUnion fun k ↦ s.powersetCard k := by
        ext η; simp only [P, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
          Finset.mem_Icc, Finset.mem_powersetCard, Finset.ssubset_def]
        refine ⟨fun ⟨hηs, hne, _, hnot⟩ ↦ ?_, fun ⟨k, ⟨hk1, hkn⟩, hηs, hkc⟩ ↦ ?_⟩
        · have := hcard ▸ Finset.card_lt_card ⟨hηs, hnot⟩
          exact ⟨η.card, ⟨Finset.card_pos.mpr hne, by omega⟩, hηs, rfl⟩
        · refine ⟨hηs, Finset.card_pos.mp (by omega), hηs, fun hsη ↦ ?_⟩
          have := Finset.card_le_card hsη; omega
      rw [hfib, Finset.sum_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
        hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2))]
      have hk_sum : ∀ k ∈ Finset.Icc 1 (n - 1),
          (∑ η ∈ s.powersetCard k, - (-1 : ℤ) ^ (η.card - 1)) =
            (-1 : ℤ) ^ k * (n.choose k : ℤ) := fun k hk ↦ by
        obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk
        rw [Finset.sum_congr rfl fun η hη ↦ by rw [(Finset.mem_powersetCard.mp hη).2],
          Finset.sum_const, Finset.card_powersetCard, hcard, nsmul_eq_mul,
          show - (-1 : ℤ) ^ (k - 1) = (-1 : ℤ) ^ k by
            obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk1; simp [pow_succ], mul_comm]
      rw [Finset.sum_congr rfl hk_sum]
      have halt := Int.alternating_sum_range_choose (n := n)
      rw [ite_eq_right (by omega : n ≠ 0), Finset.sum_range_succ,
        Finset.sum_range_eq_add_Ico _ (by omega : 0 < n),
        show Finset.Ico 1 n = Finset.Icc 1 (n - 1) by
          ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega] at halt
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, Nat.choose_self, mul_one] at halt
      have hpow_n : - (-1 : ℤ) ^ n = (-1 : ℤ) ^ (n - 1) := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1; simp [pow_succ]
      linarith

/-- Standard coordinate simplex in `Fin u → ℝ` (`z k ≥ 0` and `∑ k, z k = 1`). -/
abbrev CoordSimplex (u : ℕ) : Set (Fin u → ℝ) :=
  {z | (∀ k, 0 ≤ z k) ∧ ∑ k, z k = 1}

private theorem convex_coordSimplex (u : ℕ) : Convex ℝ (CoordSimplex u) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (hx.1 k)) (mul_nonneg hb (hy.1 k)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hx.2, hy.2, mul_one, hab]

/-- For `1 ≤ u`, `CoordSimplex u` is contractible. -/
theorem contractibleSpace_coordSimplex {u : ℕ} (hu : 1 ≤ u) :
    ContractibleSpace ↥(CoordSimplex u) :=
  (convex_coordSimplex u).contractibleSpace
    ⟨fun k ↦ if k = ⟨0, hu⟩ then 1 else 0,
      ⟨fun k ↦ by dsimp only; split_ifs <;> norm_num, by simp⟩⟩

/-- For `1 ≤ u`, `CoordSimplex u` has Euler characteristic `1`. -/
theorem eulerChar_coordSimplex {u : ℕ} (hu : 1 ≤ u) :
    let _ := contractibleSpace_coordSimplex hu
    TauCeti.eulerChar ↥(CoordSimplex u) = 1 := by
  have := contractibleSpace_coordSimplex hu
  exact TauCeti.eulerChar_of_contractibleSpace

private theorem eulerChar_punctured_coordSimplex {u : ℕ} (hu : 1 ≤ u)
    (p : ↥(CoordSimplex u)) [TauCeti.FiniteCWType {q : ↥(CoordSimplex u) | q ≠ p}] :
    TauCeti.eulerChar {q : ↥(CoordSimplex u) | q ≠ p} =
      if ∀ k : Fin u, 0 < p.1 k then 1 + (-1 : ℤ) ^ u else 1 := by
  let PS : Set (Fin u → ℝ) := {z | z ∈ CoordSimplex u ∧ z ≠ p.1}
  let hSub : {q : ↥(CoordSimplex u) | q ≠ p} ≃ₜ ↥PS :=
    { toFun := fun q ↦ ⟨q.1.1, q.1.2, fun h ↦ q.2 (Subtype.ext h)⟩
      invFun := fun r ↦ ⟨⟨r.1, r.2.1⟩, fun h ↦ r.2.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have : TauCeti.FiniteCWType ↥PS := hSub.symm.finiteCWType
  rw [hSub.eulerChar_eq]
  by_cases hp_int : ∀ k : Fin u, 0 < p.1 k
  · rw [ite_eq_left hp_int]
    obtain ⟨m, rfl⟩ : ∃ m, m + 1 = u := ⟨u - 1, by omega⟩
    let V : Set (Fin m → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}
    let q : Fin m → ℝ := fun i ↦ p.1 i.castSucc
    have hV_conv : Convex ℝ V := fun x hx y hy a b ha hb hab ↦
      ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        nlinarith [hx.2, hy.2]⟩
    have hq_mem : q ∈ V := ⟨fun i ↦ p.2.1 i.castSucc, by
      have := p.2.2; rw [Fin.sum_univ_castSucc] at this; linarith [p.2.1 (Fin.last m)]⟩
    let hPV : ↥PS ≃ₜ ↥(V \ {q}) :=
      { toFun := fun z ↦ ⟨fun i ↦ z.1 i.castSucc,
          ⟨⟨fun i ↦ z.2.1.1 i.castSucc, by
            have := z.2.1.2; rw [Fin.sum_univ_castSucc] at this
            linarith [z.2.1.1 (Fin.last m)]⟩, fun hq ↦ z.2.2 <| by
              ext k; cases k using Fin.lastCases with
              | cast i => exact congrFun hq i
              | last =>
                have h1 := z.2.1.2; have h2 := p.2.2
                rw [Fin.sum_univ_castSucc, show (fun i : Fin m ↦ z.1 i.castSucc) = q from hq] at h1
                rw [Fin.sum_univ_castSucc] at h2; linarith⟩⟩
        invFun := fun x ↦ ⟨Fin.snoc x.1 (1 - ∑ i, x.1 i),
          ⟨⟨fun k ↦ by
              cases k using Fin.lastCases with
              | cast i => simpa using x.2.1.1 i
              | last => simp; linarith [x.2.1.2],
            by rw [Fin.sum_univ_castSucc]; simp⟩,
            fun hp ↦ x.2.2 (by ext i; have := congrFun hp i.castSucc; simpa using this)⟩⟩
        left_inv := fun z ↦ Subtype.ext <| by
          ext k; cases k using Fin.lastCases with
          | cast i => simp
          | last =>
            have := z.2.1.2; rw [Fin.sum_univ_castSucc] at this; simp; linarith
        right_inv := fun x ↦ Subtype.ext (by ext i; simp)
        continuous_toFun := (continuous_pi fun i ↦
          (continuous_apply i.castSucc).comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_pi fun k ↦ by
          cases k using Fin.lastCases with
          | cast i =>
            simp only [Fin.snoc_castSucc]
            exact (continuous_apply i).comp continuous_subtype_val
          | last =>
            simp only [Fin.snoc_last]
            exact continuous_const.sub (continuous_finsetSum _ fun i _ ↦
              (continuous_apply i).comp continuous_subtype_val)).subtype_mk _ }
    let μ := Finset.univ.inf' Finset.univ_nonempty p.1
    have hμ_pos : 0 < μ := (Finset.lt_inf'_iff _).mpr fun k _ ↦ hp_int k
    have hμ_le : ∀ k, μ ≤ p.1 k := fun k ↦ Finset.inf'_le _ (Finset.mem_univ k)
    let r : ℝ := μ / (m + 1 : ℝ)
    have hr : 0 < r := div_pos hμ_pos (by positivity)
    have hS : Metric.sphere q r ⊆ V := fun x hx ↦ by
      have hnorm : ‖x - q‖ = r := by simpa [dist_eq_norm] using hx
      have hcoord : ∀ i : Fin m, |x i - q i| ≤ r := fun i ↦ by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm (x - q) i).trans_eq hnorm
      refine ⟨fun i ↦ ?_, ?_⟩
      · have h1 := (abs_le.mp (hcoord i)).1
        have h2 : r ≤ q i := (div_le_self hμ_pos.le (by norm_cast)).trans (hμ_le i.castSucc)
        linarith
      · have hsum_le : ∑ i : Fin m, x i ≤ ∑ i : Fin m, (q i + r) :=
          Finset.sum_le_sum fun i _ ↦ by linarith [(abs_le.mp (hcoord i)).2]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum_le
        have hmr : (m : ℝ) * r ≤ p.1 (Fin.last m) := by
          have : (m : ℝ) * r ≤ (m + 1 : ℝ) * r := by nlinarith [hr]
          have heq : (m + 1 : ℝ) * r = μ := mul_div_cancel₀ μ (by positivity)
          linarith [hμ_le (Fin.last m)]
        have hp_sum := p.2.2; rw [Fin.sum_univ_castSucc] at hp_sum
        linarith
    let hSph : Metric.sphere (0 : Fin m → ℝ) 1 ≃ₜ Metric.sphere q r :=
      { toFun := fun w ↦ ⟨q + r • w.1, by
          rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
            abs_of_pos hr, show ‖w.1‖ = 1 by simp, mul_one]⟩
        invFun := fun x ↦ ⟨r⁻¹ • (x.1 - q), by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hr), show ‖x.1 - q‖ = r by simpa [dist_eq_norm] using x.2,
            inv_mul_cancel₀ hr.ne']⟩
        left_inv := fun w ↦ Subtype.ext (by simp [inv_smul_smul₀ hr.ne'])
        right_inv := fun x ↦ Subtype.ext (by simp [smul_inv_smul₀ hr.ne'])
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact continuous_const.add (continuous_subtype_val.const_smul r)
        continuous_invFun := by
          refine Continuous.subtype_mk ?_ _
          exact (continuous_subtype_val.sub continuous_const).const_smul r⁻¹ }
    have heq_ec := ((hSph.toHomotopyEquiv.trans
      ((hV_conv.starConvex hq_mem).sphereHomotopyEquiv hr hS)).trans
        hPV.symm.toHomotopyEquiv).eulerChar_eq
    rw [← heq_ec, TauCeti.eulerChar_sphere_eq_one_sub, Module.finrank_fin_fun, pow_succ]
    ring
  · rw [ite_eq_right hp_int]
    push Not at hp_int
    obtain ⟨k₀, hk₀⟩ := hp_int
    have hp0 : p.1 k₀ = 0 := le_antisymm hk₀ (p.2.1 k₀)
    let e₀ : Fin u → ℝ := fun k ↦ if k = k₀ then 1 else 0
    have he₀ : e₀ ∈ PS := ⟨⟨fun k ↦ by dsimp [e₀]; split_ifs <;> norm_num, by simp [e₀]⟩,
      fun h ↦ by have := congrFun h k₀; simp [e₀, hp0] at this⟩
    have hsc : StarConvex ℝ e₀ PS := fun z hz a b ha hb hab ↦
      ⟨convex_coordSimplex u he₀.1 hz.1 ha hb hab, fun hp_eq ↦ hz.2 <| by
        have hk := congrFun hp_eq k₀
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e₀, ite_true, mul_one, hp0] at hk
        have ha0 : a = 0 := le_antisymm (by nlinarith [mul_nonneg hb (hz.1.1 k₀)]) ha
        have hb1 : b = 1 := by linarith
        simpa [ha0, hb1] using hp_eq⟩
    have : ContractibleSpace ↥PS := hsc.contractibleSpace ⟨e₀, he₀⟩
    exact TauCeti.eulerChar_of_contractibleSpace

/-- Realization point of the barycenter vertex of `σ` inside `Realization Γ`. -/
noncomputable def faceBarycenterPoint {V : Type*} (Γ : AbstractSimplicialComplex V)
    (σ : TauCeti.SetLike.Face Γ) : AbstractSimplicialComplex.Realization Γ :=
  AbstractSimplicialComplex.barycentricSubdivisionRealizationMap Γ
    (AbstractSimplicialComplex.vertex
      (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
        Γ.toPreAbstractSimplicialComplex) σ)

@[simp, grind =]
theorem faceBarycenterPoint_coe {V : Type*} (Γ : AbstractSimplicialComplex V)
    (σ : TauCeti.SetLike.Face Γ) :
    (faceBarycenterPoint Γ σ : V →₀ ℝ) = AbstractSimplicialComplex.faceBarycenter Γ σ :=
  AbstractSimplicialComplex.barycentricSubdivisionRealizationMap_vertex Γ σ

/-- Topological local coface Euler characteristic formula on a triangulation of `CoordSimplex u`. -/
theorem coface_sum_of_simplicialComplex {V : Type} [Fintype V] [DecidableEq V]
    (Γ : AbstractSimplicialComplex V) [DecidablePred (· ∈ Γ)] {u r : ℕ} (hu1 : 1 ≤ u)
    (homeo : AbstractSimplicialComplex.Realization Γ ≃ₜ ↥(CoordSimplex u))
    (σ : TauCeti.SetLike.Face Γ) (hσ_card : σ.1.card = r) :
    (∑ τ ∈ Finset.univ.filter (fun τ : Finset V ↦ τ ∈ Γ ∧ σ.1 ⊆ τ), (-1 : ℤ) ^ (τ.card - 1)) =
      if ∀ k : Fin u, 0 < (homeo (faceBarycenterPoint Γ σ)).1 k
      then (-1 : ℤ) ^ (u - 1) else 0 := by
  classical
  let sdΓ := TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
    Γ.toPreAbstractSimplicialComplex
  let sdHomeo : AbstractSimplicialComplex.Realization sdΓ ≃ₜ ↥(CoordSimplex u) :=
    (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph Γ).trans homeo
  have hp_eq : sdHomeo (AbstractSimplicialComplex.vertex sdΓ σ) =
      homeo (faceBarycenterPoint Γ σ) := by
    change homeo (AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph Γ
      (AbstractSimplicialComplex.vertex sdΓ σ)) = _
    rw [AbstractSimplicialComplex.barycentricSubdivisionRealizationHomeomorph_apply]; rfl
  rw [← hp_eq]
  have hec_sd : ∑ C ∈ Finset.univ.filter (fun C : Finset (TauCeti.SetLike.Face Γ) ↦ C ∈ sdΓ),
      (-1 : ℤ) ^ (C.card + 1) = 1 := by
    have hfinSd : Finite (TauCeti.SetLike.Face sdΓ) := inferInstance
    let instFTSd : Fintype (TauCeti.SetLike.Face sdΓ) := @Fintype.ofFinite _ hfinSd
    have hec : TauCeti.eulerChar (AbstractSimplicialComplex.Realization sdΓ) = 1 := by
      have := contractibleSpace_coordSimplex hu1
      rw [sdHomeo.eulerChar_eq]; exact eulerChar_coordSimplex hu1
    rw [AbstractSimplicialComplex.eulerChar_realization sdΓ,
      @finsum_eq_sum_of_fintype _ _ _ instFTSd] at hec
    refine Eq.trans ?_ hec; symm
    exact Finset.sum_bij (s := @Finset.univ (TauCeti.SetLike.Face sdΓ) instFTSd) (fun C _ ↦ C.1)
      (fun C _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, C.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun C hC ↦ ⟨⟨C, (Finset.mem_filter.mp hC).2⟩, @Finset.mem_univ _ instFTSd _, rfl⟩)
      fun _ _ ↦ rfl
  let p_σ := sdHomeo (AbstractSimplicialComplex.vertex sdΓ σ)
  have hstar_eq : sdΓ.openStarRealizationSet ({σ} : Set (TauCeti.SetLike.Face Γ))ᶜ =
      {x : AbstractSimplicialComplex.Realization sdΓ |
        x ≠ AbstractSimplicialComplex.vertex sdΓ σ} := by
    rw [sdΓ.openStarRealizationSet_compl]
    ext x; simp only [Set.mem_ofPred_eq, Set.subset_singleton_iff]
    refine not_congr ⟨fun hsub ↦ ?_, fun hx_eq τ hτ ↦ ?_⟩
    · have hne := sdΓ.isRelLowerSet_faces.prop_of_mem
        (AbstractSimplicialComplex.support_mem sdΓ x)
      have hsupp_eq : x.1.support = {σ} := Finset.Subset.antisymm
        (fun τ hτ ↦ Finset.mem_singleton.mpr (hsub τ hτ))
        (Finset.singleton_subset_iff.mpr (by obtain ⟨τ, hτ⟩ := hne; exact hsub τ hτ ▸ hτ))
      exact AbstractSimplicialComplex.Realization.eq_vertex_of_support_eq sdΓ x hsupp_eq
    · subst hx_eq
      rw [AbstractSimplicialComplex.support_vertex] at hτ
      exact Finset.mem_singleton.mp hτ
  let hPunctHomeo : sdΓ.openStarRealizationSet ({σ} : Set _)ᶜ ≃ₜ
      {q : ↥(CoordSimplex u) | q ≠ p_σ} :=
    (Homeomorph.setCongr hstar_eq).trans
      (sdHomeo.sets (by ext x; simp [p_σ, sdHomeo.injective.eq_iff]))
  have : TauCeti.FiniteCWType (sdΓ.openStarRealizationSet ({σ} : Set _)ᶜ) :=
    (sdΓ.openStarHomotopyEquiv ({σ} : Set _)ᶜ).finiteCWType
  have : TauCeti.FiniteCWType {q : ↥(CoordSimplex u) | q ≠ p_σ} :=
    hPunctHomeo.symm.finiteCWType
  let F_in := Finset.univ.filter fun C : Finset (TauCeti.SetLike.Face Γ) ↦ C ∈ sdΓ ∧ σ ∈ C
  let F_out := Finset.univ.filter fun C : Finset (TauCeti.SetLike.Face Γ) ↦ C ∈ sdΓ ∧ σ ∉ C
  have hec_rest : ∑ C ∈ F_out, (-1 : ℤ) ^ (C.card + 1) =
      if ∀ k : Fin u, 0 < p_σ.1 k then 1 + (-1 : ℤ) ^ u else 1 := by
    let R := sdΓ.restrict ({σ} : Set (TauCeti.SetLike.Face Γ))ᶜ
    have hfinR : Finite (TauCeti.SetLike.Face R) := inferInstance
    let instFTR : Fintype (TauCeti.SetLike.Face R) := @Fintype.ofFinite _ hfinR
    have hec1 := (sdΓ.openStarHomotopyEquiv ({σ} : Set _)ᶜ).symm.eulerChar_eq
    rw [hPunctHomeo.eulerChar_eq, eulerChar_punctured_coordSimplex hu1 p_σ,
      AbstractSimplicialComplex.eulerChar_realization R,
      @finsum_eq_sum_of_fintype _ _ _ instFTR] at hec1
    refine Eq.trans ?_ hec1; symm
    refine Finset.sum_bij (s := @Finset.univ (TauCeti.SetLike.Face R) instFTR)
      (fun D _ ↦ D.1.image Subtype.val)
      (fun D _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by convert (AbstractSimplicialComplex.mem_restrict_iff sdΓ _ D.1).mp D.2, fun hm ↦ by
          obtain ⟨⟨τ, hτs⟩, _, hτσ⟩ := Finset.mem_image.mp hm
          exact hτs (Set.mem_singleton_iff.mpr hτσ)⟩)
      (fun D₁ _ D₂ _ h ↦ Subtype.ext (Finset.image_injective Subtype.val_injective h))
      (fun C hC ↦ by
        obtain ⟨_, hCsd, hσC⟩ := Finset.mem_filter.mp hC
        let D : Finset ({σ}ᶜ : Set (TauCeti.SetLike.Face Γ)) := C.subtype (· ∈ ({σ} : Set _)ᶜ)
        have himg : D.image Subtype.val = C := by
          ext τ; simp only [D, Finset.mem_image, Finset.mem_subtype]
          exact ⟨fun ⟨a, ha, haτ⟩ ↦ haτ ▸ ha,
            fun hτ ↦ ⟨⟨τ, Set.mem_compl_singleton_iff.mpr fun h ↦ hσC (h ▸ hτ)⟩, hτ, rfl⟩⟩
        have hDsd : D.image Subtype.val ∈ sdΓ := himg.symm ▸ hCsd
        exact ⟨⟨D, (AbstractSimplicialComplex.mem_restrict_iff sdΓ _ D).mpr (by convert hDsd)⟩,
          @Finset.mem_univ _ instFTR _, himg⟩)
      fun D _ ↦ by rw [Finset.card_image_of_injective _ Subtype.val_injective]
  have hchains_σ : ∑ C ∈ F_in, (-1 : ℤ) ^ (C.card + 1) =
      if ∀ k : Fin u, 0 < p_σ.1 k then (-1 : ℤ) ^ (u - 1) else 0 := by
    have hsplit_sd : (Finset.univ.filter fun C : Finset (TauCeti.SetLike.Face Γ) ↦ C ∈ sdΓ) =
        F_in ∪ F_out := by
      ext C; simp only [F_in, F_out, Finset.mem_filter, Finset.mem_union]; tauto
    have hdisj : Disjoint F_in F_out :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2.2 h1.2
    rw [hsplit_sd, Finset.sum_union hdisj, hec_rest] at hec_sd
    by_cases hp : ∀ k : Fin u, 0 < p_σ.1 k
    · rw [ite_eq_left hp] at hec_sd ⊢
      have hpow_u : (-1 : ℤ) ^ u = - (-1 : ℤ) ^ (u - 1) := by
        obtain ⟨u', rfl⟩ := Nat.exists_eq_add_of_le' hu1; simp [pow_succ]
      linarith
    · rw [ite_eq_right hp] at hec_sd ⊢; linarith
  rw [← hchains_σ]; symm
  let Up := (Finset.univ.filter fun τ : Finset V ↦ τ ∈ Γ ∧ σ.1 ⊂ τ).powerset.filter
    fun U ↦ ∀ x ∈ U, ∀ y ∈ U, x ≠ y → x ⊆ y ∨ y ⊆ x
  have hprod_eq : ∑ C ∈ Finset.univ.filter
      (fun C : Finset (TauCeti.SetLike.Face Γ) ↦ C ∈ sdΓ ∧ σ ∈ C), (-1 : ℤ) ^ (C.card + 1) =
      (∑ L ∈ chainsBelow σ.1, (-1 : ℤ) ^ L.card) * ∑ U ∈ Up, (-1 : ℤ) ^ U.card := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij
      (fun C _ ↦ ((C.filter fun ξ ↦ ξ.1 ⊂ σ.1).image Subtype.val,
        (C.filter fun ξ ↦ σ.1 ⊂ ξ.1).image Subtype.val))
      (fun C hC ↦ ?_) (fun C₁ hC₁ C₂ hC₂ heq ↦ ?_) (fun p hp ↦ ?_) (fun C hC ↦ ?_)
    · obtain ⟨_, hCsd, _⟩ := Finset.mem_filter.mp hC
      have hch := (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp hCsd).2
      refine Finset.mem_product.mpr ⟨mem_chainsBelow.mpr ⟨fun η hη ↦ ?_,
        fun x hx y hy _ ↦ ?_⟩, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun η hη ↦ ?_,
        fun x hx y hy _ ↦ ?_⟩⟩
      · obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.mp hη
        exact ⟨Γ.isRelLowerSet_faces.prop_of_mem ξ.2, (Finset.mem_filter.mp hξ).2⟩
      · obtain ⟨ξ₁, hξ₁, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨ξ₂, hξ₂, rfl⟩ := Finset.mem_image.mp hy
        exact hch ξ₁ (Finset.mem_filter.mp hξ₁).1 ξ₂ (Finset.mem_filter.mp hξ₂).1
      · obtain ⟨ξ, hξ, rfl⟩ := Finset.mem_image.mp hη
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ξ.2, (Finset.mem_filter.mp hξ).2⟩
      · obtain ⟨ξ₁, hξ₁, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨ξ₂, hξ₂, rfl⟩ := Finset.mem_image.mp hy
        exact hch ξ₁ (Finset.mem_filter.mp hξ₁).1 ξ₂ (Finset.mem_filter.mp hξ₂).1
    · obtain ⟨_, hC₁sd, hσ₁⟩ := Finset.mem_filter.mp hC₁
      obtain ⟨_, hC₂sd, hσ₂⟩ := Finset.mem_filter.mp hC₂
      have hch₁ :=
        (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp hC₁sd).2
      have hch₂ :=
        (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp hC₂sd).2
      have hdecomp : ∀ (C : Finset (TauCeti.SetLike.Face Γ)), σ ∈ C →
          (∀ ξ ∈ C, ∀ ζ ∈ C, (ξ : Finset V) ⊆ ζ ∨ (ζ : Finset V) ⊆ ξ) →
          C.image Subtype.val = insert σ.1 (((C.filter fun ξ ↦ ξ.1 ⊂ σ.1).image Subtype.val) ∪
            ((C.filter fun ξ ↦ σ.1 ⊂ ξ.1).image Subtype.val)) := fun C hσC hch ↦ by
        ext η; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_union,
          Finset.mem_filter]
        refine ⟨fun ⟨ξ, hξ, hξη⟩ ↦ ?_, fun h ↦ ?_⟩
        · subst hξη
          by_cases hξσ : ξ = σ
          · exact Or.inl (congrArg Subtype.val hξσ)
          · rcases hch ξ hξ σ hσC with hsub | hsup
            · exact Or.inr (Or.inl ⟨ξ, ⟨hξ, ssubset_of_subset_of_ne hsub
                (Subtype.val_injective.ne hξσ)⟩, rfl⟩)
            · exact Or.inr (Or.inr ⟨ξ, ⟨hξ, ssubset_of_subset_of_ne hsup
                (Subtype.val_injective.ne (Ne.symm hξσ))⟩, rfl⟩)
        · rcases h with rfl | ⟨ξ, ⟨hξ, _⟩, rfl⟩ | ⟨ξ, ⟨hξ, _⟩, rfl⟩
          · exact ⟨σ, hσC, rfl⟩
          · exact ⟨ξ, hξ, rfl⟩
          · exact ⟨ξ, hξ, rfl⟩
      exact Finset.image_injective Subtype.val_injective
        ((hdecomp C₁ hσ₁ hch₁).trans (by rw [(Prod.mk.inj heq).1, (Prod.mk.inj heq).2]; exact
          (hdecomp C₂ hσ₂ hch₂).symm))
    · obtain ⟨hL, hU⟩ := Finset.mem_product.mp hp
      have hL_mem : ∀ η ∈ p.1, η ∈ Γ ∧ η ⊂ σ.1 := fun η hη ↦ by
        obtain ⟨hne, hss⟩ := (mem_chainsBelow.mp hL).1 η hη
        exact ⟨Γ.isRelLowerSet_faces.mem_of_le σ.2 hss.subset hne, hss⟩
      have hU_mem : ∀ η ∈ p.2, η ∈ Γ ∧ σ.1 ⊂ η := fun η hη ↦
        (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1 hη)).2
      let C : Finset (TauCeti.SetLike.Face Γ) :=
        Finset.univ.filter fun ξ ↦ ξ = σ ∨ ξ.1 ∈ p.1 ∨ ξ.1 ∈ p.2
      have hCsd : C ∈ sdΓ :=
        TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mpr
          ⟨⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩, fun ξ hξ ζ hζ ↦ by
            rcases (Finset.mem_filter.mp hξ).2 with rfl | hξL | hξU <;>
              rcases (Finset.mem_filter.mp hζ).2 with rfl | hζL | hζU
            · exact Or.inl Finset.Subset.rfl
            · exact Or.inr (hL_mem ζ.1 hζL).2.subset
            · exact Or.inl (hU_mem ζ.1 hζU).2.subset
            · exact Or.inl (hL_mem ξ.1 hξL).2.subset
            · by_cases heq_ξζ : ξ.1 = ζ.1
              · exact Or.inl (heq_ξζ ▸ Finset.Subset.rfl)
              · exact (mem_chainsBelow.mp hL).2 ξ.1 hξL ζ.1 hζL heq_ξζ
            · exact Or.inl ((hL_mem ξ.1 hξL).2.subset.trans (hU_mem ζ.1 hζU).2.subset)
            · exact Or.inr (hU_mem ξ.1 hξU).2.subset
            · exact Or.inr ((hL_mem ζ.1 hζL).2.subset.trans (hU_mem ξ.1 hξU).2.subset)
            · by_cases heq_ξζ : ξ.1 = ζ.1
              · exact Or.inl (heq_ξζ ▸ Finset.Subset.rfl)
              · exact (Finset.mem_filter.mp hU).2 ξ.1 hξU ζ.1 hζU heq_ξζ⟩
      refine ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCsd,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩, Prod.ext ?_ ?_⟩
      · ext η; simp only [C, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨ξ, ⟨h_or, hss⟩, hξη⟩ ↦ ?_, fun hη ↦
          ⟨⟨η, (hL_mem η hη).1⟩, ⟨Or.inr (Or.inl hη), (hL_mem η hη).2⟩, rfl⟩⟩
        subst hξη
        rcases h_or with rfl | hL' | hU'
        · exact absurd hss (lt_irrefl _)
        · exact hL'
        · exact absurd (hss.trans (hU_mem ξ.1 hU').2) (lt_irrefl _)
      · ext η; simp only [C, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨ξ, ⟨h_or, hss⟩, hξη⟩ ↦ ?_, fun hη ↦
          ⟨⟨η, (hU_mem η hη).1⟩, ⟨Or.inr (Or.inr hη), (hU_mem η hη).2⟩, rfl⟩⟩
        subst hξη
        rcases h_or with rfl | hL' | hU'
        · exact absurd hss (lt_irrefl _)
        · exact absurd ((hL_mem ξ.1 hL').2.trans hss) (lt_irrefl _)
        · exact hU'
    · obtain ⟨_, hCsd, hσC⟩ := Finset.mem_filter.mp hC
      have hch :=
        (TauCeti.PreAbstractSimplicialComplex.mem_barycentricSubdivision_iff'.mp hCsd).2
      have hpart_C : C = insert σ
          ((C.filter fun ξ ↦ ξ.1 ⊂ σ.1) ∪ (C.filter fun ξ ↦ σ.1 ⊂ ξ.1)) := by
        ext ξ; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
        refine ⟨fun hξ ↦ ?_, fun h ↦ by rcases h with rfl | ⟨h, _⟩ | ⟨h, _⟩ <;> assumption⟩
        by_cases hξσ : ξ = σ
        · exact Or.inl hξσ
        · rcases hch ξ hξ σ hσC with hsub | hsup
          · exact Or.inr (Or.inl ⟨hξ, ssubset_of_subset_of_ne hsub
              (Subtype.val_injective.ne hξσ)⟩)
          · exact Or.inr (Or.inr ⟨hξ, ssubset_of_subset_of_ne hsup
              (Subtype.val_injective.ne (Ne.symm hξσ))⟩)
      have hcard_C : C.card = ((C.filter fun ξ ↦ ξ.1 ⊂ σ.1).image Subtype.val).card +
          ((C.filter fun ξ ↦ σ.1 ⊂ ξ.1).image Subtype.val).card + 1 := by
        rw [Finset.card_image_of_injective _ Subtype.val_injective,
            Finset.card_image_of_injective _ Subtype.val_injective]
        conv_lhs => rw [hpart_C]
        rw [Finset.card_insert_of_notMem (by
            simp only [Finset.mem_union, Finset.mem_filter, ssubset_irrefl, and_false, or_self,
              not_false_eq_true]),
          Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
            lt_irrefl _ (h1.trans h2))]
      rw [hcard_C, show ((C.filter fun ξ ↦ ξ.1 ⊂ σ.1).image Subtype.val).card +
          ((C.filter fun ξ ↦ σ.1 ⊂ ξ.1).image Subtype.val).card + 1 + 1 =
          ((C.filter fun ξ ↦ ξ.1 ⊂ σ.1).image Subtype.val).card +
            ((C.filter fun ξ ↦ σ.1 ⊂ ξ.1).image Subtype.val).card + 2 by omega,
        pow_add, pow_add]; simp
  have hUp_sum : ∑ U ∈ Up, (-1 : ℤ) ^ U.card =
      ∑ τ ∈ Finset.univ.filter (fun τ : Finset V ↦ τ ∈ Γ ∧ σ.1 ⊆ τ),
        (-1 : ℤ) ^ (τ.card - r) := by
    let strict_τ := Finset.univ.filter fun τ : Finset V ↦ τ ∈ Γ ∧ σ.1 ⊂ τ
    have hmax_U : ∀ U ∈ Up, U.Nonempty → U.biUnion id ∈ U := fun U hU hne ↦ by
      have hch := (Finset.mem_filter.mp hU).2
      obtain ⟨τ, hτU, hτ_max⟩ := U.exists_max_image Finset.card hne
      have hall : ∀ ξ ∈ U, ξ ⊆ τ := fun ξ hξ ↦ by
        by_cases hξτ : ξ = τ
        · exact hξτ ▸ Finset.Subset.rfl
        · rcases hch ξ hξ τ hτU hξτ with hsub | hsup
          · exact hsub
          · exact Finset.eq_of_subset_of_card_le hsup (hτ_max ξ hξ) ▸ Finset.Subset.rfl
      have heq : U.biUnion id = τ := Finset.Subset.antisymm (Finset.biUnion_subset.mpr hall)
        (Finset.subset_biUnion_of_mem id hτU)
      exact heq ▸ hτU
    have hsplit_Up : Up = insert ∅ (strict_τ.biUnion fun τ ↦
        Up.filter fun U ↦ U.Nonempty ∧ U.biUnion id = τ) := by
      ext U; simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_filter]
      refine ⟨fun hU ↦ ?_, fun h ↦ ?_⟩
      · rcases U.eq_empty_or_nonempty with rfl | hne
        · exact Or.inl rfl
        · have hm := hmax_U U hU hne
          exact Or.inr ⟨U.biUnion id, Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1 hm,
            hU, hne, rfl⟩
      · rcases h with rfl | ⟨_, _, hU, _, _⟩
        · simp [Up]
        · exact hU
    rw [hsplit_Up, Finset.sum_insert (by simp [Finset.not_nonempty_empty]), Finset.card_empty,
      pow_zero, Finset.sum_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
        hne (h1.2.symm.trans h2.2))]
    have hτ_bij : ∀ τ ∈ strict_τ,
        (∑ U ∈ Up.filter (fun U ↦ U.Nonempty ∧ U.biUnion id = τ), (-1 : ℤ) ^ U.card) =
          (-1 : ℤ) ^ (τ.card - r) := fun τ hτ_st ↦ by
      obtain ⟨_, hτΓ, hστ_ss⟩ := Finset.mem_filter.mp hτ_st
      have hdiff_ne : (τ \ σ.1).Nonempty := Finset.sdiff_nonempty.mpr
        fun hsub ↦ hστ_ss.not_ge hsub
      have hstep : (∑ U ∈ Up.filter (fun U ↦ U.Nonempty ∧ U.biUnion id = τ), (-1 : ℤ) ^ U.card) =
          - ∑ D ∈ chainsBelow (τ \ σ.1), (-1 : ℤ) ^ D.card := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun U _ ↦ (U.erase τ).image (· \ σ.1))
          (fun U hU ↦ ?_) (fun U₁ hU₁ U₂ hU₂ heq ↦ ?_) (fun D hD ↦ ?_) (fun U hU ↦ ?_)
        · obtain ⟨hUp, _, hbu⟩ := Finset.mem_filter.mp hU
          obtain ⟨hUsub, hch⟩ := Finset.mem_filter.mp hUp
          refine mem_chainsBelow.mpr ⟨fun δ hδ ↦ ?_, fun x hx y hy _ ↦ ?_⟩
          · obtain ⟨η, hη, rfl⟩ := Finset.mem_image.mp hδ
            obtain ⟨hητ_ne, hηU⟩ := Finset.mem_erase.mp hη
            have hη_ss : σ.1 ⊂ η := (Finset.mem_filter.mp (Finset.mem_powerset.mp hUsub hηU)).2.2
            have hη_sub : η ⊆ τ := hbu ▸ Finset.subset_biUnion_of_mem id hηU
            refine ⟨Finset.sdiff_nonempty.mpr hη_ss.not_ge,
              ssubset_of_subset_of_ne (Finset.sdiff_subset_sdiff hη_sub Finset.Subset.rfl)
                fun heq_sd ↦ hητ_ne ?_⟩
            rw [← Finset.union_sdiff_of_subset hη_ss.subset, heq_sd,
              Finset.union_sdiff_of_subset hστ_ss.subset]
          · obtain ⟨η₁, hη₁, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨η₂, hη₂, rfl⟩ := Finset.mem_image.mp hy
            by_cases h12 : η₁ = η₂
            · exact Or.inl (h12 ▸ Finset.Subset.rfl)
            · rcases hch η₁ (Finset.mem_of_mem_erase hη₁) η₂
                (Finset.mem_of_mem_erase hη₂) h12 with hsub | hsup
              · exact Or.inl (Finset.sdiff_subset_sdiff hsub Finset.Subset.rfl)
              · exact Or.inr (Finset.sdiff_subset_sdiff hsup Finset.Subset.rfl)
        · obtain ⟨hUp₁, hne₁, hbu₁⟩ := Finset.mem_filter.mp hU₁
          obtain ⟨hUp₂, hne₂, hbu₂⟩ := Finset.mem_filter.mp hU₂
          have hrec : ∀ U ∈ Up, U.Nonempty → U.biUnion id = τ →
              U = insert τ (((U.erase τ).image (· \ σ.1)).image (σ.1 ∪ ·)) :=
            fun U hUp hne hbu ↦ by
            refine (Finset.insert_erase (hbu ▸ hmax_U U hUp hne)).symm.trans ?_
            congr 1; ext η; simp only [Finset.mem_image]
            refine ⟨fun hη ↦ ⟨η \ σ.1, ⟨η, hη, rfl⟩, ?_⟩, ?_⟩
            · have hss := (Finset.mem_filter.mp (Finset.mem_powerset.mp
                (Finset.mem_filter.mp hUp).1 (Finset.mem_of_mem_erase hη))).2.2
              exact Finset.union_sdiff_of_subset hss.subset
            · rintro ⟨_, ⟨ξ, hξ, rfl⟩, rfl⟩
              have hss := (Finset.mem_filter.mp (Finset.mem_powerset.mp
                (Finset.mem_filter.mp hUp).1 (Finset.mem_of_mem_erase hξ))).2.2
              rwa [Finset.union_sdiff_of_subset hss.subset]
          rw [hrec U₁ hUp₁ hne₁ hbu₁, hrec U₂ hUp₂ hne₂ hbu₂, heq]
        · obtain ⟨hDsub, hchD⟩ := mem_chainsBelow.mp hD
          let U := insert τ (D.image (σ.1 ∪ ·))
          have hτ_not : τ ∉ D.image (σ.1 ∪ ·) := by
            rw [Finset.mem_image]; rintro ⟨δ, hδ, heq⟩
            have hδ_ss := (hDsub δ hδ).2
            apply hδ_ss.ne
            rw [← heq, Finset.union_sdiff_cancel_left
              ((disjoint_sdiff_self_right).mono_right hδ_ss.subset)]
          have hU_sub_τ : ∀ η ∈ D.image (σ.1 ∪ ·), η ⊆ τ := by
            intro η hη; obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hη
            have hδ_ss := (hDsub δ hδ).2
            exact Finset.union_subset hστ_ss.subset (hδ_ss.subset.trans Finset.sdiff_subset)
          refine ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr fun η hη ↦ ?_, fun x hx y hy hne_xy ↦ ?_⟩,
            Finset.insert_nonempty _ _, ?_⟩, ?_⟩
          · rcases Finset.mem_insert.mp hη with rfl | hη'
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτΓ, hστ_ss⟩
            · obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hη'
              obtain ⟨hδ_ne, hδ_ss⟩ := hDsub δ hδ
              obtain ⟨v, hv⟩ := hδ_ne
              have hv_not : v ∉ σ.1 := (Finset.mem_sdiff.mp (hδ_ss.subset hv)).2
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                Γ.isRelLowerSet_faces.mem_of_le hτΓ (hU_sub_τ _ hη')
                  (Finset.union_nonempty.mpr (Or.inr ⟨v, hv⟩)),
                ssubset_of_subset_of_ne Finset.subset_union_left
                  fun h ↦ hv_not (h ▸ Finset.mem_union_right _ hv)⟩
          · rcases Finset.mem_insert.mp hx with rfl | hx' <;>
              rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact absurd rfl hne_xy
            · exact Or.inr (hU_sub_τ y hy')
            · exact Or.inl (hU_sub_τ x hx')
            · obtain ⟨δ₁, hδ₁, rfl⟩ := Finset.mem_image.mp hx'
              obtain ⟨δ₂, hδ₂, rfl⟩ := Finset.mem_image.mp hy'
              by_cases h12 : δ₁ = δ₂
              · exact Or.inl (h12 ▸ Finset.Subset.rfl)
              · rcases hchD δ₁ hδ₁ δ₂ hδ₂ h12 with hsub | hsup
                · exact Or.inl (Finset.union_subset_union Finset.Subset.rfl hsub)
                · exact Or.inr (Finset.union_subset_union Finset.Subset.rfl hsup)
          · simp only [U, Finset.biUnion_insert, id_eq]
            exact Finset.union_eq_left.mpr (Finset.biUnion_subset.mpr hU_sub_τ)
          · simp only [U, Finset.erase_insert hτ_not, Finset.image_image]
            ext δ; simp only [Finset.mem_image, Function.comp_apply]
            refine ⟨fun ⟨δ', hδ', hδ_eq⟩ ↦ ?_, fun hδ ↦ ⟨δ, hδ, ?_⟩⟩
            · subst hδ_eq
              have hss := (hDsub δ' hδ').2
              rwa [Finset.union_sdiff_cancel_left
                ((disjoint_sdiff_self_right).mono_right hss.subset)]
            · have hss := (hDsub δ hδ).2
              exact Finset.union_sdiff_cancel_left
                ((disjoint_sdiff_self_right).mono_right hss.subset)
        · obtain ⟨hUp, hne, hbu⟩ := Finset.mem_filter.mp hU
          have hmem : τ ∈ U := hbu ▸ hmax_U U hUp hne
          have hinj_sd : Set.InjOn (· \ σ.1) (U.erase τ : Set (Finset V)) :=
            fun η₁ h₁ η₂ h₂ h ↦ by
            have hs₁ := (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hUp).1
              (Finset.mem_of_mem_erase h₁))).2.2.subset
            have hs₂ := (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hUp).1
              (Finset.mem_of_mem_erase h₂))).2.2.subset
            dsimp only at h
            rw [← Finset.union_sdiff_of_subset hs₁, h, Finset.union_sdiff_of_subset hs₂]
          rw [Finset.card_image_of_injOn hinj_sd, ← Finset.card_erase_add_one hmem,
            pow_succ, mul_neg_one]
      rw [hstep, sum_chainsBelow hdiff_ne, Finset.card_sdiff_of_subset hστ_ss.subset, hσ_card]
      have hlt : r < τ.card := hσ_card ▸ Finset.card_lt_card hστ_ss
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ τ.card - r)
      rw [hk]; simp [pow_succ]
    rw [Finset.sum_congr rfl hτ_bij]
    have hsplit_sup : (Finset.univ.filter fun τ : Finset V ↦ τ ∈ Γ ∧ σ.1 ⊆ τ) =
        insert σ.1 strict_τ := by
      ext τ; simp only [strict_τ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.ssubset_iff_subset_ne]
      refine ⟨fun ⟨hτΓ, hsub⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases heq : τ = σ.1
        · exact Or.inl heq
        · exact Or.inr ⟨hτΓ, hsub, Ne.symm heq⟩
      · rcases h with rfl | ⟨hτΓ, hsub, _⟩
        · exact ⟨σ.2, Finset.Subset.rfl⟩
        · exact ⟨hτΓ, hsub⟩
    rw [hsplit_sup, Finset.sum_insert (by simp [strict_τ]), hσ_card, Nat.sub_self, pow_zero]
  rw [hprod_eq, sum_chainsBelow (Γ.isRelLowerSet_faces.prop_of_mem σ.2), hσ_card, hUp_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ hτ ↦ ?_
  have hr1 : 1 ≤ r := hσ_card ▸ Finset.card_pos.mpr (Γ.isRelLowerSet_faces.prop_of_mem σ.2)
  have hle_r : r ≤ τ.card := hσ_card ▸ Finset.card_le_card (Finset.mem_filter.mp hτ).2.2
  rw [← pow_add, show (r - 1) + (τ.card - r) = τ.card - 1 by omega]


end SimplexCofaceEuler

end Papers.arxiv_2404_03500
