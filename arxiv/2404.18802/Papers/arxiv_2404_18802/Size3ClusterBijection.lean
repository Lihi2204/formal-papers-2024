module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Célia Biane, Greg Hampikian, Sergey
   Kirgizov, Khaydar Nurligareev, "Endhered patterns in matchings and RNA", arXiv:2404.18802,
   https://arxiv.org/abs/2404.18802, DOI: https://doi.org/10.1089/cmb.2024.0658. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_18802.Size3ClusterContract
import Mathlib.Tactic.Ring

/-!
# Cluster bijection and binomial moments for `pattern132`

This module combines arc thickening (`Size3ClusterThickening`) and cluster contraction
(`Size3ClusterContract`) to prove that thickening and contraction are mutual inverses, yielding the
binomial moment identity `pattern132_cluster_binomial_sum` in Section 2.5 of
Biane, Hampikian, Kirgizov, and Nurligareev (`arXiv:2404.18802`).

## Main declarations

* `Papers.arxiv_2404_18802.thicken_contractMatching132_eq`:
  thickening the contracted matching and its `r` marked arcs reconstructs `(μ, S)`.
* `Papers.arxiv_2404_18802.pattern132_cluster_binomial_sum`:
  `∑ k, C(k, r) * patternDist pattern132 n k = C(n - 2r, r) * (2 * (n - 2r) - 1)‼`.

## Source correspondence

* Section 2.5

## Formalization Notes

None.
-/

public section

open scoped Nat

namespace Papers.arxiv_2404_18802

section ClusterBijection132

/-- Thickening `(contractMatching132 μ hS_sub hKeep, contractMarked132 μ hS_sub hKeep)`
reconstructs `(μ, S)`. -/
theorem thicken_contractMatching132_eq {n r m : ℕ}
    (μ : TauCeti.PerfectMatching (Fin (2 * n)))
    {S : Finset (Fin (2 * n) × Fin (2 * n))}
    (hS_sub : S ⊆ occurrenceFinset μ pattern132) (hS_card : S.card = r)
    (hm : m = n - 2 * r) (hKeep : (keepSet132 S).card = 2 * m) :
    let ν := contractMatching132 μ hS_sub hKeep
    let A := contractMarked132 μ hS_sub hKeep
    have hA_sub : A ⊆ Finset.univ.filter (isStart ν) :=
      contractMarked132_subset μ hS_sub hKeep
    have hcast : 2 * (m + 2 * A.card) = 2 * n := by
      rw [card_contractMarked132 μ hS_sub hKeep, hS_card, hm]
      have : 2 * r ≤ n := by
        have := three_mul_card_le_of_subset_occurrenceFinset_pattern132 μ hS_sub; omega
      omega
    TauCeti.PerfectMatching.congr (finCongr hcast) (thickenMatching ν hA_sub) = μ ∧
    A.image (fun x ↦
      (finCongr hcast (thickenFinEquiv ν hA_sub ⟨x, ⟨0, thickenWeight_pos ν A x⟩⟩),
       finCongr hcast (thickenFinEquiv ν hA_sub
        ⟨ν.val x, ⟨0, thickenWeight_pos ν A (ν.val x)⟩⟩))) = S := by
  intro ν A hA_sub hcast
  let Keep := keepSet132 S
  let eKeep := Keep.orderIsoOfFin hKeep
  have heKeep_fin : ∀ y : Fin (2 * m),
      (eKeep y).1 =
        finCongr hcast (thickenFinEquiv ν hA_sub ⟨y, ⟨0, thickenWeight_pos ν A y⟩⟩) :=
    fun y ↦ Fin.ext (orderIsoOfFin_keepSet132_eq_thicken μ hS_sub hKeep y)
  constructor
  · refine Subtype.ext (Equiv.ext fun z ↦ ?_)
    by_cases hz : z ∈ Keep
    · obtain ⟨y, hy⟩ := eKeep.surjective ⟨z, hz⟩
      have hz_eq : z = (eKeep y).1 := (congrArg Subtype.val hy).symm
      conv_lhs =>
        rw [hz_eq, heKeep_fin y, TauCeti.PerfectMatching.congr_val_apply, Equiv.symm_apply_apply,
          thickenMatching_val_apply]
      have hsi : thickenSigmaInv ν A ⟨y, ⟨0, thickenWeight_pos ν A y⟩⟩ =
          ⟨ν.val y, ⟨0, thickenWeight_pos ν A (ν.val y)⟩⟩ :=
        thickenSigmaInv_eq ν A _ _ (by simp)
      rw [hsi, ← heKeep_fin (ν.val y), contractMatching132_val, ← hz_eq]
    · have hz_in : z ∈ S.biUnion occInner132 := by
        have hz' : z ∉ keepSet132 S := hz
        rwa [mem_keepSet132_iff, not_not] at hz'
      rw [Finset.mem_biUnion] at hz_in
      rcases hz_in with ⟨ij, hij, hz_mem⟩
      have hocc := (mem_occurrenceFinset μ pattern132 ij).mp (hS_sub hij)
      rcases (hasOccurrence_pattern132_iff μ ij.1.1 ij.2.1).mp hocc with
        ⟨_, _, _, hi1, hi2, _, h1, h2⟩
      let y := eKeep.symm ⟨ij.1, (endpoints_mem_keepSet132 μ hS_sub hij).1⟩
      have hyA : y ∈ A := by
        rw [mem_contractMarked132_iff]
        exact ⟨ij, hij, congrArg Subtype.val (eKeep.apply_symm_apply _)⟩
      have hwt_y : thickenWeight ν A y = 3 := thickenWeight_eq_three (Or.inl hyA)
      have hwt_ny : thickenWeight ν A (ν.val y) = 3 := by
        rw [thickenWeight_apply]; exact hwt_y
      have hy_eq : (finCongr hcast (thickenFinEquiv ν hA_sub
          ⟨y, ⟨0, thickenWeight_pos ν A y⟩⟩)).1 = ij.1.1 := by
        rw [← heKeep_fin y]
        exact congrArg (fun u ↦ u.1.1) (eKeep.apply_symm_apply _)
      have hny_eq : (finCongr hcast (thickenFinEquiv ν hA_sub
          ⟨ν.val y, ⟨0, thickenWeight_pos ν A (ν.val y)⟩⟩)).1 = ij.2.1 := by
        rw [← heKeep_fin (ν.val y), contractMatching132_val]
        have h1' : (eKeep y).1 = ij.1 := congrArg Subtype.val (eKeep.apply_symm_apply _)
        rw [h1']
        rcases (hasOccurrence_pattern132_iff μ ij.1.1 ij.2.1).mp hocc with
          ⟨_, _, hi0, _, _, h0, _, _⟩
        have hf : (⟨ij.1.1, hi0⟩ : Fin (2 * n)) = ij.1 := Fin.ext rfl
        rw [← hf]; exact h0
      rw [mem_occInner132_iff hocc] at hz_mem
      have hstep : ∀ (u : Fin (2 * m)) (hu : thickenWeight ν A u = 3) (k : ℕ) (hk : k < 3),
          (finCongr hcast (thickenFinEquiv ν hA_sub ⟨u, ⟨k, by rw [hu]; exact hk⟩⟩)).1 =
          (finCongr hcast (thickenFinEquiv ν hA_sub ⟨u, ⟨0, thickenWeight_pos ν A u⟩⟩)).1 +
            k := fun u hu k hk ↦ by
        simp only [finCongr_apply, Fin.val_cast, thickenFinEquiv_val]; omega
      rcases hz_mem with h | h | h | h
      · have hz_fin : z = finCongr hcast (thickenFinEquiv ν hA_sub
            ⟨y, ⟨1, by rw [hwt_y]; omega⟩⟩) :=
          Fin.ext (by rw [hstep y hwt_y 1 (by omega), hy_eq, h])
        rw [hz_fin, TauCeti.PerfectMatching.congr_val_apply, Equiv.symm_apply_apply,
          thickenMatching_val_apply]
        have hsi : thickenSigmaInv ν A ⟨y, ⟨1, by rw [hwt_y]; omega⟩⟩ =
            ⟨ν.val y, ⟨2, by rw [hwt_ny]; omega⟩⟩ :=
          thickenSigmaInv_eq ν A _ _ (by simp)
        rw [hsi]
        apply Fin.ext
        rw [hstep (ν.val y) hwt_ny 2 (by omega), hny_eq, ← hz_fin]
        have hf : (⟨ij.1.1 + 1, hi1⟩ : Fin (2 * n)) = z := Fin.ext h.symm
        rw [← hf]; exact h1.symm
      · have hz_fin : z = finCongr hcast (thickenFinEquiv ν hA_sub
            ⟨y, ⟨2, by rw [hwt_y]; omega⟩⟩) :=
          Fin.ext (by rw [hstep y hwt_y 2 (by omega), hy_eq, h])
        rw [hz_fin, TauCeti.PerfectMatching.congr_val_apply, Equiv.symm_apply_apply,
          thickenMatching_val_apply]
        have hsi : thickenSigmaInv ν A ⟨y, ⟨2, by rw [hwt_y]; omega⟩⟩ =
            ⟨ν.val y, ⟨1, by rw [hwt_ny]; omega⟩⟩ :=
          thickenSigmaInv_eq ν A _ _ (by simp)
        rw [hsi]
        apply Fin.ext
        rw [hstep (ν.val y) hwt_ny 1 (by omega), hny_eq, ← hz_fin]
        have hf : (⟨ij.1.1 + 2, hi2⟩ : Fin (2 * n)) = z := Fin.ext h.symm
        rw [← hf]; exact h2.symm
      · have hz_fin : z = finCongr hcast (thickenFinEquiv ν hA_sub
            ⟨ν.val y, ⟨1, by rw [hwt_ny]; omega⟩⟩) :=
          Fin.ext (by rw [hstep (ν.val y) hwt_ny 1 (by omega), hny_eq, h])
        rw [hz_fin, TauCeti.PerfectMatching.congr_val_apply, Equiv.symm_apply_apply,
          thickenMatching_val_apply]
        have hsi : thickenSigmaInv ν A ⟨ν.val y, ⟨1, by rw [hwt_ny]; omega⟩⟩ =
            ⟨ν.val (ν.val y), ⟨2, by rw [ν.apply_apply, hwt_y]; omega⟩⟩ :=
          thickenSigmaInv_eq ν A _ _ (by simp)
        rw [hsi]
        have heq_y2 : (finCongr hcast (thickenFinEquiv ν hA_sub
            ⟨ν.val (ν.val y), ⟨2, by rw [ν.apply_apply, hwt_y]; omega⟩⟩)).1 =
            (finCongr hcast (thickenFinEquiv ν hA_sub
            ⟨y, ⟨2, by rw [hwt_y]; omega⟩⟩)).1 :=
          congrArg (fun q ↦ (finCongr hcast q).1) (thickenFinEquiv_congr_fst ν hA_sub
            (ν.apply_apply y) 2 (by rw [ν.apply_apply, hwt_y]; omega) (by rw [hwt_y]; omega))
        apply Fin.ext
        rw [heq_y2, hstep y hwt_y 2 (by omega), hy_eq, ← hz_fin]
        have hf := μ.apply_eq_of_apply_eq (Fin.ext (h2.trans h.symm))
        exact (congrArg Fin.val hf).symm
      · have hz_fin : z = finCongr hcast (thickenFinEquiv ν hA_sub
            ⟨ν.val y, ⟨2, by rw [hwt_ny]; omega⟩⟩) :=
          Fin.ext (by rw [hstep (ν.val y) hwt_ny 2 (by omega), hny_eq, h])
        rw [hz_fin, TauCeti.PerfectMatching.congr_val_apply, Equiv.symm_apply_apply,
          thickenMatching_val_apply]
        have hsi : thickenSigmaInv ν A ⟨ν.val y, ⟨2, by rw [hwt_ny]; omega⟩⟩ =
            ⟨ν.val (ν.val y), ⟨1, by rw [ν.apply_apply, hwt_y]; omega⟩⟩ :=
          thickenSigmaInv_eq ν A _ _ (by simp)
        rw [hsi]
        have heq_y1 : (finCongr hcast (thickenFinEquiv ν hA_sub
            ⟨ν.val (ν.val y), ⟨1, by rw [ν.apply_apply, hwt_y]; omega⟩⟩)).1 =
            (finCongr hcast (thickenFinEquiv ν hA_sub
            ⟨y, ⟨1, by rw [hwt_y]; omega⟩⟩)).1 :=
          congrArg (fun q ↦ (finCongr hcast q).1) (thickenFinEquiv_congr_fst ν hA_sub
            (ν.apply_apply y) 1 (by rw [ν.apply_apply, hwt_y]; omega) (by rw [hwt_y]; omega))
        apply Fin.ext
        rw [heq_y1, hstep y hwt_y 1 (by omega), hy_eq, ← hz_fin]
        have hf := μ.apply_eq_of_apply_eq (Fin.ext (h1.trans h.symm))
        exact (congrArg Fin.val hf).symm
  · ext ij
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, hxA, rfl⟩
      rw [mem_contractMarked132_iff] at hxA
      rcases hxA with ⟨ab, hab, heq1⟩
      have hab_occ := (mem_occurrenceFinset μ pattern132 ab).mp (hS_sub hab)
      rcases (hasOccurrence_pattern132_iff μ ab.1.1 ab.2.1).mp hab_occ with
        ⟨_, _, hab0, _, _, hab_0, _, _⟩
      have hμ_ab : μ.val ab.1 = ab.2 := Fin.ext (by
        have hf : (⟨ab.1.1, hab0⟩ : Fin (2 * n)) = ab.1 := Fin.ext rfl
        rw [← hf]; exact hab_0)
      have heq2 : (eKeep (ν.val x)).1 = ab.2 := by rw [contractMatching132_val, heq1, hμ_ab]
      have h1 : finCongr hcast (thickenFinEquiv ν hA_sub
          ⟨x, ⟨0, thickenWeight_pos ν A x⟩⟩) = ab.1 := by rw [← heKeep_fin x, heq1]
      have h2 : finCongr hcast (thickenFinEquiv ν hA_sub
          ⟨ν.val x, ⟨0, thickenWeight_pos ν A (ν.val x)⟩⟩) = ab.2 := by
        rw [← heKeep_fin (ν.val x), heq2]
      rw [h1, h2]
      exact hab
    · intro hij
      refine ⟨eKeep.symm ⟨ij.1, (endpoints_mem_keepSet132 μ hS_sub hij).1⟩, ?_, ?_⟩
      · rw [mem_contractMarked132_iff]
        exact ⟨ij, hij, congrArg Subtype.val (eKeep.apply_symm_apply _)⟩
      · have hocc := (mem_occurrenceFinset μ pattern132 ij).mp (hS_sub hij)
        rcases (hasOccurrence_pattern132_iff μ ij.1.1 ij.2.1).mp hocc with
          ⟨_, _, hi0, _, _, h0, _, _⟩
        have hμ_ij : μ.val ij.1 = ij.2 := Fin.ext (by
          have hf : (⟨ij.1.1, hi0⟩ : Fin (2 * n)) = ij.1 := Fin.ext rfl
          rw [← hf]; exact h0)
        have h1 : finCongr hcast (thickenFinEquiv ν hA_sub
            ⟨eKeep.symm ⟨ij.1, (endpoints_mem_keepSet132 μ hS_sub hij).1⟩,
              ⟨0, thickenWeight_pos ν A _⟩⟩) = ij.1 := by
          rw [← heKeep_fin]
          exact congrArg Subtype.val (eKeep.apply_symm_apply _)
        have h2 : finCongr hcast (thickenFinEquiv ν hA_sub
            ⟨ν.val (eKeep.symm ⟨ij.1, (endpoints_mem_keepSet132 μ hS_sub hij).1⟩),
              ⟨0, thickenWeight_pos ν A _⟩⟩) = ij.2 := by
          rw [← heKeep_fin, contractMatching132_val,
            congrArg Subtype.val (eKeep.apply_symm_apply _), hμ_ij]
        exact Prod.ext h1 h2

/-- Binomial moment identity for `pattern132`:
`∑ k ∈ range (n + 1), C(k, r) * d_{n, k} = C(n - 2r, r) * (2(n - 2r) - 1)‼` when `3r ≤ n`,
and `0` otherwise. -/
theorem pattern132_cluster_binomial_sum (n r : ℕ) :
    ∑ k ∈ Finset.range (n + 1), Nat.choose k r * patternDist pattern132 n k =
      if 3 * r ≤ n then Nat.choose (n - 2 * r) r * (2 * (n - 2 * r) - 1)‼ else 0 := by
  let markedFinset : Finset ((μ : TauCeti.PerfectMatching (Fin (2 * n))) ×
      Finset (Fin (2 * n) × Fin (2 * n))) :=
    (Finset.univ : Finset (TauCeti.PerfectMatching (Fin (2 * n)))).sigma
      fun μ ↦ (occurrenceFinset μ pattern132).powersetCard r
  have hLHS : ∑ k ∈ Finset.range (n + 1), Nat.choose k r * patternDist pattern132 n k =
      markedFinset.card := by
    have hsplit : ∑ k ∈ Finset.range (n + 1), Nat.choose k r * patternDist pattern132 n k =
        ∑ μ : TauCeti.PerfectMatching (Fin (2 * n)),
          Nat.choose (occurrenceCount μ pattern132) r := by
      have hfib : (∑ μ : TauCeti.PerfectMatching (Fin (2 * n)),
            Nat.choose (occurrenceCount μ pattern132) r) =
          ∑ k ∈ Finset.range (n + 1),
            ∑ μ ∈ Finset.univ.filter (fun μ : TauCeti.PerfectMatching (Fin (2 * n)) ↦
              occurrenceCount μ pattern132 = k), Nat.choose (occurrenceCount μ pattern132) r := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
          (t := Finset.range (n + 1)) (g := fun μ ↦ occurrenceCount μ pattern132)
          (fun μ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (occurrenceCount_le (by omega) μ _)))]
      rw [hfib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_congr rfl fun μ hμ ↦ congrArg (·.choose r) (Finset.mem_filter.mp hμ).2,
        Finset.sum_const, smul_eq_mul, patternDist_def, mul_comm]
    rw [hsplit, Finset.card_sigma]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [Finset.card_powersetCard, occurrenceCount_def]
  rw [hLHS]
  by_cases h3rn : 3 * r ≤ n
  · simp only [h3rn, ↓reduceIte]
    let m := n - 2 * r
    let thickFinset : Finset ((ν : TauCeti.PerfectMatching (Fin (2 * m))) ×
        Finset (Fin (2 * m))) :=
      (Finset.univ : Finset (TauCeti.PerfectMatching (Fin (2 * m)))).sigma
        fun ν ↦ (Finset.univ.filter (isStart ν)).powersetCard r
    have hRHS : thickFinset.card = Nat.choose (n - 2 * r) r * (2 * (n - 2 * r) - 1)‼ := by
      rw [Finset.card_sigma]
      have hconst : ∀ ν : TauCeti.PerfectMatching (Fin (2 * m)),
          ((Finset.univ.filter (isStart ν)).powersetCard r).card = Nat.choose m r := fun ν ↦ by
        rw [Finset.card_powersetCard, card_filter_isStart]
      rw [Finset.sum_congr rfl fun ν _ ↦ hconst ν, Finset.sum_const, Finset.card_univ,
        card_perfectMatching_fin_two_mul, smul_eq_mul, mul_comm]
    rw [← hRHS]
    refine (Finset.card_bij (s := thickFinset) (t := markedFinset)
      (fun p hp ↦
        have hAmem := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hp).2
        have hcast : 2 * (m + 2 * p.2.card) = 2 * n := by
          dsimp [m]; rw [hAmem.2]; omega
        let μ := TauCeti.PerfectMatching.congr (finCongr hcast) (thickenMatching p.1 hAmem.1)
        let S := p.2.image fun x ↦
          (finCongr hcast (thickenFinEquiv p.1 hAmem.1 ⟨x, ⟨0, thickenWeight_pos p.1 p.2 x⟩⟩),
           finCongr hcast (thickenFinEquiv p.1 hAmem.1
            ⟨p.1.val x, ⟨0, thickenWeight_pos p.1 p.2 (p.1.val x)⟩⟩))
        ⟨μ, S⟩) ?_ ?_ ?_).symm
    · intro p hp
      rcases Finset.mem_sigma.mp hp with ⟨_, hAp⟩
      have hA_sub := (Finset.mem_powersetCard.mp hAp).1
      have hA_card := (Finset.mem_powersetCard.mp hAp).2
      have hcast : 2 * (m + 2 * p.2.card) = 2 * n := by
        dsimp [m]; rw [hA_card]; omega
      simp only [markedFinset, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_powersetCard]
      refine ⟨?_, ?_⟩
      · intro ij hij
        rw [Finset.mem_image] at hij
        rcases hij with ⟨x, hx, rfl⟩
        rw [mem_occurrenceFinset]
        exact hasOccurrence_congr_finCongr hcast (thickenMatching_hasOccurrence p.1 hA_sub hx)
      · rw [Finset.card_image_of_injective _ (fun x y heq ↦ by
          have hfx := congrArg (fun z : Fin (2 * n) × Fin (2 * n) ↦
            (thickenFinEquiv p.1 hA_sub).symm ((finCongr hcast).symm z.1)) heq
          simp only [Equiv.symm_apply_apply] at hfx
          exact congrArg Sigma.fst hfx)]
        exact hA_card
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases p₁ with ⟨ν₁, A₁⟩
      rcases p₂ with ⟨ν₂, A₂⟩
      dsimp only at heq
      rcases Finset.mem_sigma.mp hp₁ with ⟨_, hAp₁⟩
      rcases Finset.mem_sigma.mp hp₂ with ⟨_, hAp₂⟩
      have hA₁_sub := (Finset.mem_powersetCard.mp hAp₁).1
      have hA₂_sub := (Finset.mem_powersetCard.mp hAp₂).1
      have hA₁_card := (Finset.mem_powersetCard.mp hAp₁).2
      have hA₂_card := (Finset.mem_powersetCard.mp hAp₂).2
      dsimp only at hA₁_sub hA₂_sub hA₁_card hA₂_card
      have hcast₁ : 2 * (m + 2 * A₁.card) = 2 * n := by
        dsimp [m]; rw [hA₁_card]; omega
      have hcast₂ : 2 * (m + 2 * A₂.card) = 2 * n := by
        dsimp [m]; rw [hA₂_card]; omega
      have hμ_eq := congrArg Sigma.fst heq
      dsimp only at hμ_eq
      have hS_eq : A₁.image (fun x ↦
          (finCongr hcast₁ (thickenFinEquiv ν₁ hA₁_sub ⟨x, ⟨0, thickenWeight_pos ν₁ A₁ x⟩⟩),
           finCongr hcast₁ (thickenFinEquiv ν₁ hA₁_sub
            ⟨ν₁.val x, ⟨0, thickenWeight_pos ν₁ A₁ (ν₁.val x)⟩⟩))) =
          A₂.image (fun x ↦
          (finCongr hcast₂ (thickenFinEquiv ν₂ hA₂_sub ⟨x, ⟨0, thickenWeight_pos ν₂ A₂ x⟩⟩),
           finCongr hcast₂ (thickenFinEquiv ν₂ hA₂_sub
            ⟨ν₂.val x, ⟨0, thickenWeight_pos ν₂ A₂ (ν₂.val x)⟩⟩))) :=
        eq_of_heq (Sigma.ext_iff.mp heq).2
      obtain ⟨hK₁, hiso₁⟩ := thicken_occ_mem_iff ν₁ hA₁_sub hcast₁
      obtain ⟨hK₂, hiso₂⟩ := thicken_occ_mem_iff ν₂ hA₂_sub hcast₂
      have heqK : (Finset.univ \ (A₁.image (fun x ↦
          (finCongr hcast₁ (thickenFinEquiv ν₁ hA₁_sub ⟨x, ⟨0, thickenWeight_pos ν₁ A₁ x⟩⟩),
           finCongr hcast₁ (thickenFinEquiv ν₁ hA₁_sub
            ⟨ν₁.val x, ⟨0, thickenWeight_pos ν₁ A₁ (ν₁.val x)⟩⟩)))).biUnion occInner132) =
          (Finset.univ \ (A₂.image (fun x ↦
          (finCongr hcast₂ (thickenFinEquiv ν₂ hA₂_sub ⟨x, ⟨0, thickenWeight_pos ν₂ A₂ x⟩⟩),
           finCongr hcast₂ (thickenFinEquiv ν₂ hA₂_sub
            ⟨ν₂.val x, ⟨0, thickenWeight_pos ν₂ A₂ (ν₂.val x)⟩⟩)))).biUnion occInner132) := by
        rw [hS_eq]
      have he₁₂ : ∀ y : Fin (2 * m),
          finCongr hcast₁ (thickenFinEquiv ν₁ hA₁_sub ⟨y, ⟨0, thickenWeight_pos ν₁ A₁ y⟩⟩) =
          finCongr hcast₂
            (thickenFinEquiv ν₂ hA₂_sub ⟨y, ⟨0, thickenWeight_pos ν₂ A₂ y⟩⟩) := by
        intro y
        rw [← hiso₁ y, ← hiso₂ y]
        exact orderIsoOfFin_congr hK₁ hK₂ heqK y
      have hν_eq : ν₁ = ν₂ := by
        refine Subtype.ext (Equiv.ext fun y ↦ ?_)
        have h1 : finCongr hcast₁ (thickenFinEquiv ν₁ hA₁_sub
            ⟨ν₁.val y, ⟨0, thickenWeight_pos ν₁ A₁ (ν₁.val y)⟩⟩) =
            (TauCeti.PerfectMatching.congr (finCongr hcast₁)
              (thickenMatching ν₁ hA₁_sub)).val
              (finCongr hcast₁ (thickenFinEquiv ν₁ hA₁_sub
                ⟨y, ⟨0, thickenWeight_pos ν₁ A₁ y⟩⟩)) := by
          have hsi₁ : thickenSigmaInv ν₁ A₁ ⟨y, ⟨0, thickenWeight_pos ν₁ A₁ y⟩⟩ =
              ⟨ν₁.val y, ⟨0, thickenWeight_pos ν₁ A₁ (ν₁.val y)⟩⟩ :=
            thickenSigmaInv_eq ν₁ A₁ _ _ (by simp)
          rw [TauCeti.PerfectMatching.congr_val_apply, Equiv.symm_apply_apply,
            thickenMatching_val_apply, hsi₁]
        have h2 : finCongr hcast₂ (thickenFinEquiv ν₂ hA₂_sub
            ⟨ν₂.val y, ⟨0, thickenWeight_pos ν₂ A₂ (ν₂.val y)⟩⟩) =
            (TauCeti.PerfectMatching.congr (finCongr hcast₂)
              (thickenMatching ν₂ hA₂_sub)).val
              (finCongr hcast₂ (thickenFinEquiv ν₂ hA₂_sub
                ⟨y, ⟨0, thickenWeight_pos ν₂ A₂ y⟩⟩)) := by
          have hsi₂ : thickenSigmaInv ν₂ A₂ ⟨y, ⟨0, thickenWeight_pos ν₂ A₂ y⟩⟩ =
              ⟨ν₂.val y, ⟨0, thickenWeight_pos ν₂ A₂ (ν₂.val y)⟩⟩ :=
            thickenSigmaInv_eq ν₂ A₂ _ _ (by simp)
          rw [TauCeti.PerfectMatching.congr_val_apply, Equiv.symm_apply_apply,
            thickenMatching_val_apply, hsi₂]
        have hval : finCongr hcast₁ (thickenFinEquiv ν₁ hA₁_sub
            ⟨ν₁.val y, ⟨0, thickenWeight_pos ν₁ A₁ (ν₁.val y)⟩⟩) =
            finCongr hcast₁ (thickenFinEquiv ν₁ hA₁_sub
            ⟨ν₂.val y, ⟨0, thickenWeight_pos ν₁ A₁ (ν₂.val y)⟩⟩) := by
          rw [h1, hμ_eq, he₁₂ y, ← h2, ← he₁₂ (ν₂.val y)]
        have hsig := (thickenFinEquiv ν₁ hA₁_sub).injective ((finCongr hcast₁).injective hval)
        exact congrArg Sigma.fst hsig
      subst hν_eq
      have hA_eq : A₁ = A₂ := by
        ext x
        constructor <;> intro hx
        · have hmem := Finset.mem_image_of_mem (fun u ↦
              (finCongr hcast₁ (thickenFinEquiv ν₁ hA₁_sub ⟨u, ⟨0, thickenWeight_pos ν₁ A₁ u⟩⟩),
               finCongr hcast₁ (thickenFinEquiv ν₁ hA₁_sub
                ⟨ν₁.val u, ⟨0, thickenWeight_pos ν₁ A₁ (ν₁.val u)⟩⟩))) hx
          rw [hS_eq, Finset.mem_image] at hmem
          rcases hmem with ⟨y, hy, hyx⟩
          have hfx : finCongr hcast₂ (thickenFinEquiv ν₁ hA₂_sub
                ⟨y, ⟨0, thickenWeight_pos ν₁ A₂ y⟩⟩) =
              finCongr hcast₂ (thickenFinEquiv ν₁ hA₂_sub
                ⟨x, ⟨0, thickenWeight_pos ν₁ A₂ x⟩⟩) :=
            Eq.trans (congrArg Prod.fst hyx) (he₁₂ x)
          have hsig := (thickenFinEquiv ν₁ hA₂_sub).injective ((finCongr hcast₂).injective hfx)
          have hyx' : y = x := congrArg Sigma.fst hsig
          rwa [← hyx']
        · have hmem := Finset.mem_image_of_mem (fun u ↦
              (finCongr hcast₂ (thickenFinEquiv ν₁ hA₂_sub ⟨u, ⟨0, thickenWeight_pos ν₁ A₂ u⟩⟩),
               finCongr hcast₂ (thickenFinEquiv ν₁ hA₂_sub
                ⟨ν₁.val u, ⟨0, thickenWeight_pos ν₁ A₂ (ν₁.val u)⟩⟩))) hx
          rw [← hS_eq, Finset.mem_image] at hmem
          rcases hmem with ⟨y, hy, hyx⟩
          have hfx : finCongr hcast₁ (thickenFinEquiv ν₁ hA₁_sub
                ⟨y, ⟨0, thickenWeight_pos ν₁ A₁ y⟩⟩) =
              finCongr hcast₁ (thickenFinEquiv ν₁ hA₁_sub
                ⟨x, ⟨0, thickenWeight_pos ν₁ A₁ x⟩⟩) :=
            Eq.trans (congrArg Prod.fst hyx) (he₁₂ x).symm
          have hsig := (thickenFinEquiv ν₁ hA₁_sub).injective ((finCongr hcast₁).injective hfx)
          have hyx' : y = x := congrArg Sigma.fst hsig
          rwa [← hyx']
      exact Sigma.ext rfl (heq_of_eq hA_eq)
    · rintro ⟨μ, S⟩ hmem
      simp only [markedFinset, Finset.mem_sigma, Finset.mem_univ, true_and,
        Finset.mem_powersetCard] at hmem
      rcases hmem with ⟨hS_sub, hS_card⟩
      have hKeep : (keepSet132 S).card = 2 * m :=
        card_keepSet132 hS_sub hS_card h3rn
      let ν := contractMatching132 μ hS_sub hKeep
      let A := contractMarked132 μ hS_sub hKeep
      have hA_sub := contractMarked132_subset μ hS_sub hKeep
      have hA_card : A.card = r := (card_contractMarked132 μ hS_sub hKeep).trans hS_card
      have hA_mem : A ∈ (Finset.univ.filter (isStart ν)).powersetCard r :=
        Finset.mem_powersetCard.mpr ⟨hA_sub, hA_card⟩
      have hres := thicken_contractMatching132_eq μ hS_sub hS_card rfl hKeep
      exact ⟨⟨ν, A⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, hA_mem⟩,
        Sigma.ext hres.1 (heq_of_eq hres.2)⟩
  · simp only [h3rn, ↓reduceIte]
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    rintro ⟨μ, S⟩ hmem
    simp only [markedFinset, Finset.mem_sigma, Finset.mem_univ, true_and,
      Finset.mem_powersetCard] at hmem
    have hle := three_mul_card_le_of_subset_occurrenceFinset_pattern132 μ hmem.1
    omega

end ClusterBijection132

end Papers.arxiv_2404_18802
