module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Zbarsky, "Bounds on Growth and
   Impossibility of Collapse for Point Vortex Systems", arXiv:2402.07316,
   https://arxiv.org/abs/2402.07316. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2402_07316.Clusters
public import Papers.arxiv_2402_07316.MassConditions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Slow-Growth Definitions, Interaction Energy Estimates, and Claim 13

Section 6 setup and estimates from `arXiv:2402.07316` (*Bounds on Growth and Impossibility of
Collapse for Point Vortex Systems*) under standard Lean axioms:
* **Subset mass conditions**: `OrderMassCondition.neg`, `OrderMassCondition.mono_kappa`,
  `OrderMassCondition.restrict`, `SubsetOrderMassCondition`, mass ratio bounds, and
  `SubsetOrderMassCondition.clusterPair_domination`.
* **Section 6 quantities**: `clusterDist`, `shiftedLogDist` ($\overline{d}$), `subclusterEnergy`
  ($E(S_1, \dots, S_k)$), `subclusterMassWeightSum`, and `avgLogDist` ($\hat{d}$), with `m ↦ -m`
  symmetry.
* **Scale separation, energy approximations, and variation bounds**: `IsSubclusterPartition`,
  `IsScaleSeparatedAt`, `m ↦ -m`-symmetric constants (`clusterScaleConst`,
  `subclusterEnergyApproxConst`, `subclusterDerivConst`, `minSubclusterWeightBound`),
  `subclusterEnergy_approx` (`\eqref{eq:ES1Skapprox}`), `avgLogDist_approx`
  (`\eqref{eq:hatdisaverage}`), `subclusterEnergy_change_le`, and `avgLogDist_change_le`.
* **Hierarchy constants and Claim 13**: `slowGrowthAlpha`, `slowGrowthKappa`, `claim13Threshold`,
  and `claim13_distant_scales` (`\label{claim}`, `\eqref{eq:distantscales}`, L539–544 & L556–580).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_07316

open Filter Function Real Set
open scoped Topology

/-! ### Subset Restriction of `OrderMassCondition` -/

section SubsetMassCondition

private lemma orderMass_opp_sign_lt_aux {n : ℕ} {κ : ℝ} {m : Fin n → ℝ}
    (hne : ∀ i : Fin n, m i ≠ 0) (σ : Fin n ≃ Fin n) (hmono : Monotone (fun i ↦ |m (σ i)|))
    (hgap : ∀ (i : ℕ) (hi : i + 1 < n), m (σ ⟨i, by omega⟩) * m (σ ⟨i + 1, hi⟩) < 0 →
      κ * |m (σ ⟨i, by omega⟩)| < |m (σ ⟨i + 1, hi⟩)|)
    {i j : Fin n} (hij : i < j) (hsign : m (σ i) * m (σ j) < 0) : κ * |m (σ i)| < |m (σ j)| := by
  have hex : ∃ r : ℕ, ∃ hr : r + 1 < n,
      i.val ≤ r ∧ r + 1 ≤ j.val ∧ m (σ ⟨r, by omega⟩) * m (σ ⟨r + 1, hr⟩) < 0 := by
    by_contra hnone; push Not at hnone
    have hsame : ∀ t : ℕ, ∀ ht : t < n, i.val ≤ t → t ≤ j.val →
        0 < m (σ ⟨t, ht⟩) * m (σ i) := fun t ht hit htj ↦ by
      induction t with
      | zero =>
        rw [show (⟨0, ht⟩ : Fin n) = i from Fin.ext (Nat.eq_zero_of_le_zero hit).symm]
        exact mul_self_pos.mpr (hne _)
      | succ t ih =>
        rcases eq_or_lt_of_le hit with heq | hlt
        · rw [show (⟨t + 1, ht⟩ : Fin n) = i from Fin.ext heq.symm]
          exact mul_self_pos.mpr (hne _)
        · have h1 := lt_of_le_of_ne (hnone t ht (by omega) htj) (mul_ne_zero (hne _) (hne _)).symm
          have hsq : 0 < m (σ ⟨t, by omega⟩) ^ 2 := sq_pos_of_ne_zero (hne _)
          nlinarith [mul_pos (ih (by omega) (by omega) (by omega)) h1]
    have hpos := hsame j.val j.isLt hij.le le_rfl
    rw [Fin.eta j j.isLt, mul_comm] at hpos; linarith
  rcases hex with ⟨r, hr, hir, hrj, hflip⟩
  have h1 := hmono (show i ≤ ⟨r, by omega⟩ from Fin.le_def.mpr hir)
  have h2 := hmono (show ⟨r + 1, hr⟩ ≤ j from Fin.le_def.mpr hrj); have hg := hgap r hr hflip
  by_cases hκ : 0 ≤ κ
  · nlinarith
  · have := abs_nonneg (m (σ i)); have := abs_pos.mpr (hne (σ j)); nlinarith
/-- Negating all masses preserves `OrderMassCondition`. -/
theorem OrderMassCondition.neg {n : ℕ} {κ : ℝ} {m : Fin n → ℝ}
    (hm : OrderMassCondition κ m) : OrderMassCondition κ (-m) := by
  obtain ⟨hne, σ, hmono, hgap⟩ := orderMassCondition_iff.mp hm
  refine orderMassCondition_iff.mpr ⟨fun i ↦ neg_ne_zero.mpr (hne i), σ,
    fun a b hab ↦ by simpa only [Pi.neg_apply, abs_neg] using hmono hab, fun i hi hsign ↦ ?_⟩
  simp only [Pi.neg_apply, neg_mul_neg, abs_neg] at hsign ⊢; exact hgap i hi hsign
/-- Strengthening the gap threshold `κ₁ ≤ κ₂` preserves `OrderMassCondition`. -/
theorem OrderMassCondition.mono_kappa {n : ℕ} {κ₁ κ₂ : ℝ} {m : Fin n → ℝ}
    (hκ : κ₁ ≤ κ₂) (hm : OrderMassCondition κ₂ m) : OrderMassCondition κ₁ m := by
  obtain ⟨hne, σ, hmono, hgap⟩ := orderMassCondition_iff.mp hm
  exact orderMassCondition_iff.mpr ⟨hne, σ, hmono, fun i hi hsign ↦ by
    have := hgap i hi hsign; have := abs_nonneg (m (σ ⟨i, by omega⟩)); nlinarith⟩
/-- Restricting `OrderMassCondition κ m` to any `S : Finset (Fin n)` preserves it. -/
theorem OrderMassCondition.restrict {n : ℕ} {κ : ℝ} {m : Fin n → ℝ}
    (hm : OrderMassCondition κ m) (S : Finset (Fin n)) :
    OrderMassCondition κ (fun r : Fin S.card ↦ m (S.orderEmbOfFin rfl r)) := by
  classical
  obtain ⟨hne, σ, hmono, hgap⟩ := orderMassCondition_iff.mp hm; let T := S.image σ.symm
  have hT_card : T.card = S.card := Finset.card_image_of_injective S σ.symm.injective
  let eT := T.orderEmbOfFin hT_card; let eS := S.orderEmbOfFin rfl
  have heT : ∀ r : Fin S.card, σ (eT r) ∈ S := fun r ↦ by
    rcases Finset.mem_image.mp (Finset.orderEmbOfFin_mem T hT_card r) with ⟨x, _, hxe⟩
    rwa [← hxe, Equiv.apply_symm_apply]
  let f : Fin S.card → Fin S.card := fun r ↦ (S.orderIsoOfFin rfl).symm ⟨σ (eT r), heT r⟩
  have hf_eq : ∀ r : Fin S.card, eS (f r) = σ (eT r) := fun r ↦ by
    dsimp [f, eS]; rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  refine orderMassCondition_iff.mpr ⟨fun r ↦ hne (eS r), Equiv.ofBijective f
    (Finite.injective_iff_bijective.mp fun a b h ↦
      eT.injective (σ.injective (by rw [← hf_eq a, ← hf_eq b, h]))),
    fun a b hab ↦ by
      change |m (eS (f a))| ≤ |m (eS (f b))|; simp only [hf_eq]; exact hmono (eT.monotone hab),
    fun i hi hsign ↦ by
      change m (eS (f ⟨i, by omega⟩)) * m (eS (f ⟨i + 1, hi⟩)) < 0 at hsign
      change κ * |m (eS (f ⟨i, by omega⟩))| < |m (eS (f ⟨i + 1, hi⟩))|
      rw [hf_eq, hf_eq] at hsign ⊢; exact orderMass_opp_sign_lt_aux hne σ hmono hgap
        (eT.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))) hsign⟩
/-- Subset magnitude-ordered mass condition on `S : Finset (Fin n)`. -/
def SubsetOrderMassCondition {n : ℕ} (κ : ℝ) (m : Fin n → ℝ) (S : Finset (Fin n)) : Prop :=
  OrderMassCondition κ (fun r : Fin S.card ↦ m (S.orderEmbOfFin rfl r))
/-- Definitional equality for `SubsetOrderMassCondition`. -/
theorem subsetOrderMassCondition_def {n : ℕ} (κ : ℝ) (m : Fin n → ℝ) (S : Finset (Fin n)) :
    SubsetOrderMassCondition κ m S =
      OrderMassCondition κ (fun r : Fin S.card ↦ m (S.orderEmbOfFin rfl r)) := by rfl
/-- Characterization of `SubsetOrderMassCondition`. -/
@[simp, grind =] theorem subsetOrderMassCondition_iff {n : ℕ} {κ : ℝ} {m : Fin n → ℝ}
    {S : Finset (Fin n)} : SubsetOrderMassCondition κ m S ↔
      OrderMassCondition κ (fun r : Fin S.card ↦ m (S.orderEmbOfFin rfl r)) := by rfl

namespace SubsetOrderMassCondition

/-- Negating all masses preserves `SubsetOrderMassCondition`. -/
theorem neg {n : ℕ} {κ : ℝ} {m : Fin n → ℝ} {S : Finset (Fin n)}
    (hm : SubsetOrderMassCondition κ m S) :
    SubsetOrderMassCondition κ (-m) S := OrderMassCondition.neg hm
/-- Strengthening `κ₁ ≤ κ₂` preserves `SubsetOrderMassCondition`. -/
theorem mono_kappa {n : ℕ} {κ₁ κ₂ : ℝ} {m : Fin n → ℝ} {S : Finset (Fin n)}
    (hκ : κ₁ ≤ κ₂) (hm : SubsetOrderMassCondition κ₂ m S) :
    SubsetOrderMassCondition κ₁ m S := OrderMassCondition.mono_kappa hκ hm
/-- Global `OrderMassCondition` implies `SubsetOrderMassCondition` on every subset `S`. -/
theorem of_orderMassCondition {n : ℕ} {κ : ℝ} {m : Fin n → ℝ}
    (hm : OrderMassCondition κ m) (S : Finset (Fin n)) :
    SubsetOrderMassCondition κ m S := hm.restrict S
/-- Global `SimpleMassCondition` implies `SubsetOrderMassCondition` on every subset `S`. -/
theorem of_simpleMassCondition {n h : ℕ} {κ : ℝ} {m : Fin n → ℝ}
    (hm : SimpleMassCondition κ h m) (S : Finset (Fin n)) :
    SubsetOrderMassCondition κ m S := (simpleMassCondition_to_orderMassCondition hm).restrict S
private def pullbackFinset {n : ℕ} (S A : Finset (Fin n)) : Finset (Fin S.card) :=
  Finset.univ.filter fun r : Fin S.card ↦ S.orderEmbOfFin rfl r ∈ A
private lemma image_pullbackFinset {n : ℕ} {S A : Finset (Fin n)} (hAS : A ⊆ S) :
    (pullbackFinset S A).image (S.orderEmbOfFin rfl) = A := by
  ext x
  simp only [Finset.mem_image, pullbackFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨by rintro ⟨r, hr, rfl⟩; exact hr, fun hx ↦
    ⟨(S.orderIsoOfFin rfl).symm ⟨x, hAS hx⟩, by simp [← Finset.coe_orderIsoOfFin_apply, hx]⟩⟩
private lemma sum_pullbackFinset {n : ℕ} {S A : Finset (Fin n)} (hAS : A ⊆ S) (f : Fin n → ℝ) :
    ∑ r ∈ pullbackFinset S A, f (S.orderEmbOfFin rfl r) = ∑ j ∈ A, f j := by
  rw [← Finset.sum_image (S.orderEmbOfFin rfl).injective.injOn, image_pullbackFinset hAS]
private lemma pullbackFinset_nonempty {n : ℕ} {S A : Finset (Fin n)} (hAS : A ⊆ S)
    (hA : A.Nonempty) : (pullbackFinset S A).Nonempty :=
  Finset.image_nonempty.mp ((image_pullbackFinset hAS).symm ▸ hA)
/-- `SubsetOrderMassCondition` is hereditary under subsets `T ⊆ S`. -/
theorem mono_subset {n : ℕ} {κ : ℝ} {m : Fin n → ℝ} {S T : Finset (Fin n)}
    (hTS : T ⊆ S) (hm : SubsetOrderMassCondition κ m S) : SubsetOrderMassCondition κ m T := by
  classical
  let P := pullbackFinset S T; have hP_card : P.card = T.card := by
    rw [← Finset.card_image_of_injOn (S.orderEmbOfFin rfl).injective.injOn,
      image_pullbackFinset hTS]
  have hemb : (P.orderEmbOfFin hP_card).trans (S.orderEmbOfFin rfl) = T.orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique' (s := T) rfl fun r ↦ by
      change S.orderEmbOfFin rfl (P.orderEmbOfFin hP_card r) ∈ T
      simpa only [P, pullbackFinset, Finset.mem_filter, Finset.mem_univ, true_and] using
        Finset.orderEmbOfFin_mem P hP_card r
  have heq : (fun r : Fin T.card ↦ m (T.orderEmbOfFin rfl r)) =
      fun r : Fin T.card ↦ m (S.orderEmbOfFin rfl (P.orderEmbOfFin hP_card r)) :=
    funext fun r ↦ congrArg m (congrArg (fun (g : Fin T.card ↪o Fin n) ↦ g r) hemb).symm
  rw [subsetOrderMassCondition_iff, heq]; let c : Fin T.card ≃ Fin P.card := finCongr hP_card.symm
  obtain ⟨hne, σ, hmono, hgap⟩ := orderMassCondition_iff.mp (OrderMassCondition.restrict hm P)
  have hc : ∀ r, P.orderEmbOfFin hP_card r = P.orderEmbOfFin rfl (c r) := fun r ↦ by
    rw [Finset.orderEmbOfFin_eq_orderEmbOfFin_iff]; rfl
  let τ : Fin T.card ≃ Fin T.card := c.trans (σ.trans c.symm)
  have hτ : ∀ r, c (τ r) = σ (c r) := fun r ↦ by simp [τ]
  exact orderMassCondition_iff.mpr ⟨fun r ↦ by rw [hc]; exact hne (c r), τ,
    fun a b hab ↦ by dsimp; simp only [hc, hτ]; exact hmono (show c a ≤ c b from hab),
    fun i hi hsign ↦ by simp only [hc, hτ] at hsign ⊢; exact hgap i (by omega) hsign⟩
/-- Under `SubsetOrderMassCondition κ m S` (`S.card < κ`), every nonempty `A ⊆ S`
has `m_A ≠ 0`. -/
theorem subsetMass_ne_zero {n : ℕ} {κ : ℝ} {m : Fin n → ℝ} {S A : Finset (Fin n)}
    (hκ : (S.card : ℝ) < κ) (hm : SubsetOrderMassCondition κ m S)
    (hAS : A ⊆ S) (hA : A.Nonempty) : subsetMass m A ≠ 0 := by
  have hne := (noTranslationCondition_iff.mp (hm.noTranslation hκ))
    (pullbackFinset S A) (pullbackFinset_nonempty hAS hA)
  rw [subsetMass_apply]; rwa [sum_pullbackFinset hAS m] at hne
/-- Under `SubsetOrderMassCondition κ m S` (`S.card < κ`),
`(1 - |S| / κ) / |S| ≤ |m_A| / ∑ j ∈ A, |m j|`. -/
theorem abs_subsetMass_div_sum_abs_ge {n : ℕ} {κ : ℝ} {m : Fin n → ℝ} {S A : Finset (Fin n)}
    (hκ : (S.card : ℝ) < κ) (hm : SubsetOrderMassCondition κ m S)
    (hAS : A ⊆ S) (hA : A.Nonempty) :
    (1 - (S.card : ℝ) / κ) / (S.card : ℝ) ≤ |subsetMass m A| / ∑ j ∈ A, |m j| := by
  obtain ⟨σ, hmono, _, hsub⟩ := hm.subsetMass_bounds hκ
  let A' := pullbackFinset S A; have hA'_ne := pullbackFinset_nonempty hAS hA
  obtain ⟨_, hk_max, _, hlow, _⟩ := hsub hA'_ne
  let k_top := (A'.image σ.symm).max' (hA'_ne.image σ.symm); let e := S.orderEmbOfFin rfl
  rw [show subsetMass (fun r : Fin S.card ↦ m (e r)) A' = subsetMass m A by
    simp only [subsetMass_apply]; exact sum_pullbackFinset hAS m] at hlow
  have hS_pos : (0 : ℝ) < S.card := by
    exact_mod_cast (Finset.card_pos.mpr hA).trans_le (Finset.card_le_card hAS)
  have htop_pos : 0 < |m (e (σ k_top))| := abs_pos.mpr ((orderMassCondition_iff.mp hm).1 _)
  have hsum_le : ∑ j ∈ A, |m j| ≤ (S.card : ℝ) * |m (e (σ k_top))| := by
    rw [← sum_pullbackFinset hAS (fun j ↦ |m j|)]
    calc ∑ r ∈ A', |m (e r)| ≤ ∑ _r ∈ A', |m (e (σ k_top))| := Finset.sum_le_sum fun r hr ↦ by
          simpa only [Equiv.apply_symm_apply] using hmono (hk_max r hr)
      _ ≤ (S.card : ℝ) * |m (e (σ k_top))| := by
          simp only [Finset.sum_const, nsmul_eq_mul]; gcongr
          exact_mod_cast (Finset.card_le_univ A').trans_eq (Fintype.card_fin S.card)
  have hfac : 0 < 1 - (S.card : ℝ) / κ := by
    rw [sub_pos, div_lt_one ((Nat.cast_nonneg S.card).trans_lt hκ)]; exact hκ
  have hsum_pos : 0 < ∑ j ∈ A, |m j| := (mul_pos hfac htop_pos).trans_le
    (hlow.trans (by simpa only [subsetMass_apply] using Finset.abs_sum_le_sum_abs m A))
  rw [div_le_div_iff₀ hS_pos hsum_pos]
  calc (1 - (S.card : ℝ) / κ) * ∑ j ∈ A, |m j|
      ≤ (1 - (S.card : ℝ) / κ) * ((S.card : ℝ) * |m (e (σ k_top))|) :=
        mul_le_mul_of_nonneg_left hsum_le hfac.le
    _ ≤ |subsetMass m A| * (S.card : ℝ) := by
        rw [mul_comm |subsetMass m A|, mul_left_comm]
        exact mul_le_mul_of_nonneg_left hlow hS_pos.le
/-- Cluster-pair weight domination transported to `SubsetOrderMassCondition κ m S`. -/
theorem clusterPair_domination {n k : ℕ} {κ : ℝ} {m : Fin n → ℝ} {S : Finset (Fin n)}
    (hκ : (S.card : ℝ) < κ) (hm : SubsetOrderMassCondition κ m S) (hk : 2 ≤ k)
    {sub : Fin k → Finset (Fin n)} (hsub_ne : ∀ i, (sub i).Nonempty)
    (hsub_disj : Pairwise fun i j ↦ Disjoint (sub i) (sub j)) (hsub_sub : ∀ i, sub i ⊆ S) :
    ∃ (c₁ c₂ : Fin k) (P : ℝ), c₁ ≠ c₂ ∧ 0 < P ∧ let Ω := fun i ↦ subsetMass m (sub i)
      let D := ∑ i : Fin k, ∑ j : Fin k, if i < j then Ω i * Ω j else 0
      (∀ i j : Fin k, i ≠ j → |Ω i * Ω j| ≤ (S.card : ℝ) ^ 2 * P) ∧
      (∀ i j : Fin k, i ≠ j → (Ω i * Ω j) * (Ω c₁ * Ω c₂) < 0 →
        |Ω i * Ω j| ≤ ((S.card : ℝ) ^ 2 / κ) * P) ∧
      ((1 - (S.card : ℝ) / κ) ^ 2 - (k : ℝ) ^ 2 * (S.card : ℝ) ^ 2 / κ) * P ≤ |D| ∧
      (0 < Ω c₁ * Ω c₂ →
        ((1 - (S.card : ℝ) / κ) ^ 2 - (k : ℝ) ^ 2 * (S.card : ℝ) ^ 2 / κ) * P ≤ D) ∧
      (Ω c₁ * Ω c₂ < 0 →
        ((1 - (S.card : ℝ) / κ) ^ 2 - (k : ℝ) ^ 2 * (S.card : ℝ) ^ 2 / κ) * P ≤ -D) := by
  have hΩ_eq : ∀ i : Fin k,
      subsetMass (fun r : Fin S.card ↦ m (S.orderEmbOfFin rfl r)) (pullbackFinset S (sub i)) =
        subsetMass m (sub i) := fun i ↦ by
    simp only [subsetMass_apply]; exact sum_pullbackFinset (hsub_sub i) m
  simpa only [hΩ_eq] using OrderMassCondition.clusterPair_domination hκ hm hk
    (fun i ↦ pullbackFinset_nonempty (hsub_sub i) (hsub_ne i))
    (fun _ _ h ↦ Finset.disjoint_left.mpr fun _ hrA hrB ↦ Finset.disjoint_left.mp
      (hsub_disj h) (Finset.mem_filter.mp hrA).2 (Finset.mem_filter.mp hrB).2)

end SubsetOrderMassCondition

end SubsetMassCondition

/-! ### Mass-Negation Invariance and Section 6 Quantities -/

section SectionSixQuantities

/-- Negating masses negates `subsetMass`. -/
@[grind =] theorem subsetMass_neg {ι : Type*} (m : ι → ℝ) (S : Finset ι) :
    subsetMass (-m) S = -subsetMass m S := by simp [subsetMass_apply]
/-- Negating masses preserves `clusterCenter`. -/
@[grind =] theorem clusterCenter_neg {ι : Type*} (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) :
    clusterCenter (-m) x S = clusterCenter m x S := by
  simp [clusterCenter_apply, inv_neg, neg_smul, Finset.sum_neg_distrib]
/-- Negating masses preserves `vortexEnergy`. -/
@[grind =] theorem vortexEnergy_neg {ι : Type*} [Fintype ι] (m : ι → ℝ) (x : ι → ℂ) :
    vortexEnergy (-m) x = vortexEnergy m x := by simp [vortexEnergy_apply]
/-- Negating masses preserves `replacedEnergy`. -/
@[grind =] theorem replacedEnergy_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) :
    replacedEnergy (-m) x S = replacedEnergy m x S := by simp [replacedEnergy_apply]
/-- Negating masses preserves `clusterEnergy`. -/
@[grind =] theorem clusterEnergy_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) :
    clusterEnergy (-m) x S = clusterEnergy m x S := by simp [clusterEnergy_apply]
/-- Euclidean distance $d(S_1, S_2) = \|x_{S_1} - x_{S_2}\|$ between cluster centers of mass. -/
def clusterDist {ι : Type*} (m : ι → ℝ) (x : ι → ℂ) (S₁ S₂ : Finset ι) : ℝ :=
  ‖clusterCenter m x S₁ - clusterCenter m x S₂‖
/-- Definitional unfolding of `clusterDist`. -/
theorem clusterDist_def {ι : Type*} (m : ι → ℝ) (x : ι → ℂ) (S₁ S₂ : Finset ι) :
    clusterDist m x S₁ S₂ = ‖clusterCenter m x S₁ - clusterCenter m x S₂‖ := by rfl
/-- Evaluation formula for `clusterDist`. -/
@[simp, grind =] theorem clusterDist_apply {ι : Type*} (m : ι → ℝ) (x : ι → ℂ)
    (S₁ S₂ : Finset ι) :
    clusterDist m x S₁ S₂ = ‖clusterCenter m x S₁ - clusterCenter m x S₂‖ := by rfl
/-- Symmetry $d(S_1, S_2) = d(S_2, S_1)$ of `clusterDist`. -/
theorem clusterDist_comm {ι : Type*} (m : ι → ℝ) (x : ι → ℂ) (S₁ S₂ : Finset ι) :
    clusterDist m x S₁ S₂ = clusterDist m x S₂ S₁ := by simp [clusterDist_apply, norm_sub_rev]
/-- Nonnegativity of `clusterDist`. -/
theorem clusterDist_nonneg {ι : Type*} (m : ι → ℝ) (x : ι → ℂ) (S₁ S₂ : Finset ι) :
    0 ≤ clusterDist m x S₁ S₂ := norm_nonneg _
/-- Self-distance $d(S, S) = 0$. -/
@[grind =] theorem clusterDist_self {ι : Type*} (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) :
    clusterDist m x S S = 0 := by simp [clusterDist_apply]
/-- Triangle inequality $d(S_1, S_3) \le d(S_1, S_2) + d(S_2, S_3)$. -/
theorem clusterDist_triangle {ι : Type*} (m : ι → ℝ) (x : ι → ℂ) (S₁ S₂ S₃ : Finset ι) :
    clusterDist m x S₁ S₃ ≤ clusterDist m x S₁ S₂ + clusterDist m x S₂ S₃ := by
  simpa only [clusterDist_apply, sub_add_sub_cancel] using norm_add_le
    (clusterCenter m x S₁ - clusterCenter m x S₂) (clusterCenter m x S₂ - clusterCenter m x S₃)
/-- Mass-negation invariance of `clusterDist`. -/
@[grind =] theorem clusterDist_neg {ι : Type*} (m : ι → ℝ) (x : ι → ℂ) (S₁ S₂ : Finset ι) :
    clusterDist (-m) x S₁ S₂ = clusterDist m x S₁ S₂ := by simp [clusterDist_apply]
/-- Shifted log distance $\overline{d}(S_1, S_2) = \frac{1}{2} - \frac{\log d(S_1, S_2)}{\log T}$
(Section 6, L491). -/
def shiftedLogDist {ι : Type*} (T : ℝ) (m : ι → ℝ) (x : ι → ℂ) (S₁ S₂ : Finset ι) : ℝ :=
  1 / 2 - Real.log (clusterDist m x S₁ S₂) / Real.log T
/-- Definitional unfolding of `shiftedLogDist`. -/
theorem shiftedLogDist_def {ι : Type*} (T : ℝ) (m : ι → ℝ) (x : ι → ℂ) (S₁ S₂ : Finset ι) :
    shiftedLogDist T m x S₁ S₂ = 1 / 2 - Real.log (clusterDist m x S₁ S₂) / Real.log T := by rfl
/-- Evaluation formula for `shiftedLogDist`. -/
@[simp, grind =] theorem shiftedLogDist_apply {ι : Type*} (T : ℝ) (m : ι → ℝ) (x : ι → ℂ)
    (S₁ S₂ : Finset ι) :
    shiftedLogDist T m x S₁ S₂ = 1 / 2 - Real.log (clusterDist m x S₁ S₂) / Real.log T := by rfl
/-- Symmetry $\overline{d}(S_1, S_2) = \overline{d}(S_2, S_1)$. -/
theorem shiftedLogDist_comm {ι : Type*} (T : ℝ) (m : ι → ℝ) (x : ι → ℂ) (S₁ S₂ : Finset ι) :
    shiftedLogDist T m x S₁ S₂ = shiftedLogDist T m x S₂ S₁ := by
  rw [shiftedLogDist_apply, shiftedLogDist_apply, clusterDist_comm]
/-- Mass-negation invariance of `shiftedLogDist`. -/
@[grind =] theorem shiftedLogDist_neg {ι : Type*} (T : ℝ) (m : ι → ℝ) (x : ι → ℂ)
    (S₁ S₂ : Finset ι) :
    shiftedLogDist T (-m) x S₁ S₂ = shiftedLogDist T m x S₁ S₂ := by simp [shiftedLogDist_apply]
/-- Reconstruction identity $d(S_1, S_2) = T^{1/2 - \overline{d}(S_1, S_2)}$ for $T > 1$ and
$d(S_1, S_2) > 0$. -/
theorem clusterDist_eq_rpow_shiftedLogDist {ι : Type*} {T : ℝ} {m : ι → ℝ} {x : ι → ℂ}
    {S₁ S₂ : Finset ι} (hT : 1 < T) (hd : 0 < clusterDist m x S₁ S₂) :
    clusterDist m x S₁ S₂ = T ^ (1 / 2 - shiftedLogDist T m x S₁ S₂) := by
  rw [shiftedLogDist_apply, sub_sub_cancel, Real.rpow_def_of_pos (zero_lt_one.trans hT),
    mul_div_cancel₀ _ (Real.log_pos hT).ne', Real.exp_log hd]
/-- Converse identification: $d(S_1, S_2) = T^{1/2 - p}$ with $T > 1$ implies
$\overline{d} = p$. -/
theorem shiftedLogDist_eq_of_clusterDist_eq_rpow {ι : Type*} {T p : ℝ} {m : ι → ℝ} {x : ι → ℂ}
    {S₁ S₂ : Finset ι} (hT : 1 < T) (hd : clusterDist m x S₁ S₂ = T ^ (1 / 2 - p)) :
    shiftedLogDist T m x S₁ S₂ = p := by
  rw [shiftedLogDist_apply, hd, Real.log_rpow (zero_lt_one.trans hT),
    mul_div_cancel_right₀ _ (Real.log_pos hT).ne']; ring
/-- Subcluster interaction energy $E(S_1, \dots, S_k) = \mathcal{E}_S - \sum_i \mathcal{E}_{S_i}$
(Section 6, L499). -/
def subclusterEnergy {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) (sub : Fin k → Finset ι) : ℝ :=
  clusterEnergy m x S - ∑ i : Fin k, clusterEnergy m x (sub i)
/-- Definitional unfolding of `subclusterEnergy`. -/
theorem subclusterEnergy_def {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) (sub : Fin k → Finset ι) : subclusterEnergy m x S sub =
      clusterEnergy m x S - ∑ i : Fin k, clusterEnergy m x (sub i) := by rfl
/-- Evaluation formula for `subclusterEnergy`. -/
@[simp, grind =] theorem subclusterEnergy_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) (sub : Fin k → Finset ι) : subclusterEnergy m x S sub =
      clusterEnergy m x S - ∑ i : Fin k, clusterEnergy m x (sub i) := by rfl
/-- Mass-negation invariance of `subclusterEnergy`. -/
@[grind =] theorem subclusterEnergy_neg {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) (sub : Fin k → Finset ι) :
    subclusterEnergy (-m) x S sub = subclusterEnergy m x S sub := by simp [subclusterEnergy_apply]
/-- Denominator weight sum $\sum_{i < j} m_{S_i} m_{S_j}$ of a subcluster family. -/
def subclusterMassWeightSum {ι : Type*} {k : ℕ} (m : ι → ℝ) (sub : Fin k → Finset ι) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, if i < j then subsetMass m (sub i) * subsetMass m (sub j) else 0
/-- Definitional unfolding of `subclusterMassWeightSum`. -/
theorem subclusterMassWeightSum_def {ι : Type*} {k : ℕ} (m : ι → ℝ) (sub : Fin k → Finset ι) :
    subclusterMassWeightSum m sub = ∑ i : Fin k, ∑ j : Fin k,
      if i < j then subsetMass m (sub i) * subsetMass m (sub j) else 0 := by rfl
/-- Evaluation formula for `subclusterMassWeightSum`. -/
@[simp, grind =] theorem subclusterMassWeightSum_apply {ι : Type*} {k : ℕ}
    (m : ι → ℝ) (sub : Fin k → Finset ι) : subclusterMassWeightSum m sub =
      ∑ i : Fin k, ∑ j : Fin k,
        if i < j then subsetMass m (sub i) * subsetMass m (sub j) else 0 := by rfl
/-- Mass-negation invariance of `subclusterMassWeightSum`. -/
@[grind =] theorem subclusterMassWeightSum_neg {ι : Type*} {k : ℕ}
    (m : ι → ℝ) (sub : Fin k → Finset ι) :
    subclusterMassWeightSum (-m) sub = subclusterMassWeightSum m sub := by
  simp [subclusterMassWeightSum_apply]
/-- Average shifted log distance $\hat{d}(S_1, \dots, S_k)$ (Section 6, L514). -/
def avgLogDist {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (T : ℝ) (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) (sub : Fin k → Finset ι) : ℝ :=
  1 / 2 - subclusterEnergy m x S sub / (Real.log T * subclusterMassWeightSum m sub)
/-- Definitional unfolding of `avgLogDist`. -/
theorem avgLogDist_def {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (T : ℝ) (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) (sub : Fin k → Finset ι) :
    avgLogDist T m x S sub =
      1 / 2 - subclusterEnergy m x S sub / (Real.log T * subclusterMassWeightSum m sub) := by rfl
/-- Evaluation formula for `avgLogDist`. -/
@[simp, grind =] theorem avgLogDist_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (T : ℝ) (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) (sub : Fin k → Finset ι) :
    avgLogDist T m x S sub =
      1 / 2 - subclusterEnergy m x S sub / (Real.log T * subclusterMassWeightSum m sub) := by rfl
/-- Mass-negation invariance of `avgLogDist`. -/
@[grind =] theorem avgLogDist_neg {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (T : ℝ) (m : ι → ℝ) (x : ι → ℂ) (S : Finset ι) (sub : Fin k → Finset ι) :
    avgLogDist T (-m) x S sub = avgLogDist T m x S sub := by simp [avgLogDist_apply]

end SectionSixQuantities

/-! ### Subcluster Partitions, Scale Separation, and Energy Approximation -/

section ScaleSeparationAndApprox

/-- A subcluster partition `S = S_0 ⊔ ⋯ ⊔ S_{k-1}` into `k` nonempty pairwise disjoint subsets. -/
def IsSubclusterPartition {ι : Type*} [DecidableEq ι] {k : ℕ}
    (S : Finset ι) (sub : Fin k → Finset ι) : Prop :=
  (∀ i, (sub i).Nonempty) ∧
    Pairwise (fun i j ↦ Disjoint (sub i) (sub j)) ∧ Finset.biUnion Finset.univ sub = S
/-- Definitional equality for `IsSubclusterPartition`. -/
theorem isSubclusterPartition_def {ι : Type*} [DecidableEq ι] {k : ℕ}
    (S : Finset ι) (sub : Fin k → Finset ι) :
    IsSubclusterPartition S sub = ((∀ i, (sub i).Nonempty) ∧
      Pairwise (fun i j ↦ Disjoint (sub i) (sub j)) ∧
      Finset.biUnion Finset.univ sub = S) := by rfl
/-- Characterization of `IsSubclusterPartition`. -/
@[simp, grind =] theorem isSubclusterPartition_iff {ι : Type*} [DecidableEq ι] {k : ℕ}
    {S : Finset ι} {sub : Fin k → Finset ι} :
    IsSubclusterPartition S sub ↔ (∀ i, (sub i).Nonempty) ∧
      Pairwise (fun i j ↦ Disjoint (sub i) (sub j)) ∧ Finset.biUnion Finset.univ sub = S := by rfl
namespace IsSubclusterPartition
variable {ι : Type*} [DecidableEq ι] {k : ℕ} {S : Finset ι} {sub : Fin k → Finset ι}
/-- Every part `sub i` is nonempty. -/
theorem nonempty (h : IsSubclusterPartition S sub) (i : Fin k) : (sub i).Nonempty := h.1 i
/-- Distinct parts are disjoint. -/
theorem disjoint (h : IsSubclusterPartition S sub) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (sub i) (sub j) := h.2.1 hij
/-- Every part is a subset of `S`. -/
theorem subset (h : IsSubclusterPartition S sub) (i : Fin k) : sub i ⊆ S :=
  h.2.2 ▸ Finset.subset_biUnion_of_mem sub (Finset.mem_univ i)
/-- The union of all parts equals `S`. -/
theorem biUnion_eq (h : IsSubclusterPartition S sub) : Finset.biUnion Finset.univ sub = S := h.2.2
/-- Every element of `S` lies in some part `sub i`. -/
theorem exists_mem (h : IsSubclusterPartition S sub) {a : ι} (ha : a ∈ S) :
    ∃ i : Fin k, a ∈ sub i := by
  rw [← h.2.2, Finset.mem_biUnion] at ha; exact ⟨ha.choose, ha.choose_spec.2⟩
/-- The number of parts `k` is at most `S.card`. -/
theorem card_le (h : IsSubclusterPartition S sub) : k ≤ S.card := by
  rw [← h.biUnion_eq, Finset.card_biUnion fun i _ j _ hij ↦ h.disjoint hij]
  exact (show k = ∑ _i : Fin k, 1 by simp).trans_le
    (Finset.sum_le_sum fun i _ ↦ Finset.one_le_card.mpr (h.nonempty i))
/-- Summing a function over `S` equals summing over all parts `sub i`. -/
theorem sum_eq {M : Type*} [AddCommMonoid M] (h : IsSubclusterPartition S sub) (g : ι → M) :
    ∑ a ∈ S, g a = ∑ i : Fin k, ∑ a ∈ sub i, g a := by
  rw [← h.biUnion_eq]; exact Finset.sum_biUnion fun i _ j _ hij ↦ h.disjoint hij
/-- Summing a function over `S \ sub i` equals summing over all parts `sub j` with `j ≠ i`. -/
theorem sum_sdiff_eq {M : Type*} [AddCommMonoid M] (h : IsSubclusterPartition S sub)
    (i : Fin k) (g : ι → M) :
    ∑ a ∈ S \ sub i, g a = ∑ j ∈ Finset.univ.erase i, ∑ a ∈ sub j, g a := by
  have hbi : (Finset.univ.erase i).biUnion sub = S \ sub i := by
    ext a; simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, Finset.mem_sdiff]
    exact ⟨by rintro ⟨j, ⟨hji, _⟩, haj⟩; exact ⟨h.subset j haj,
        fun hai ↦ Finset.disjoint_left.mp (h.disjoint hji) haj hai⟩,
      fun ⟨haS, ha_not⟩ ↦ let ⟨j, haj⟩ := h.exists_mem haS
        ⟨j, ⟨fun hji ↦ ha_not (hji ▸ haj), trivial⟩, haj⟩⟩
  rw [← hbi]; exact Finset.sum_biUnion fun a _ b _ hab ↦ h.disjoint hab
end IsSubclusterPartition

/-- Bootstrap scale-separation predicate `\eqref{cond:scaleseparation}` (Section 6, L463–466). -/
def IsScaleSeparatedAt {n k : ℕ} (_m : Fin n → ℝ) (T C₀ : ℝ) (x : Fin n → ℂ)
    (S : Finset (Fin n)) (sub : Fin k → Finset (Fin n)) (b : Fin k → ℝ) (f : ℝ) : Prop :=
  (∀ i : Fin k, 0 < b i ∧ C₀ * (b i ^ 2 / Real.sqrt T) ≤ b i ∧
    IsIsolatedClusterAt x (sub i) (b i ^ 2 / Real.sqrt T) (b i)) ∧
  (S = Finset.univ ∨ (0 < f ∧ C₀ * (f ^ 2 / Real.sqrt T) ≤ f ∧
    IsIsolatedClusterAt x S (f ^ 2 / Real.sqrt T) f))
/-- Definitional equality for `IsScaleSeparatedAt`. -/
theorem isScaleSeparatedAt_def {n k : ℕ} (m : Fin n → ℝ) (T C₀ : ℝ) (x : Fin n → ℂ)
    (S : Finset (Fin n)) (sub : Fin k → Finset (Fin n)) (b : Fin k → ℝ) (f : ℝ) :
    IsScaleSeparatedAt m T C₀ x S sub b f =
      ((∀ i : Fin k, 0 < b i ∧ C₀ * (b i ^ 2 / Real.sqrt T) ≤ b i ∧
        IsIsolatedClusterAt x (sub i) (b i ^ 2 / Real.sqrt T) (b i)) ∧
        (S = Finset.univ ∨ (0 < f ∧ C₀ * (f ^ 2 / Real.sqrt T) ≤ f ∧
          IsIsolatedClusterAt x S (f ^ 2 / Real.sqrt T) f))) := by rfl
/-- Characterization of `IsScaleSeparatedAt`. -/
@[simp, grind =] theorem isScaleSeparatedAt_iff {n k : ℕ} {m : Fin n → ℝ} {T C₀ : ℝ}
    {x : Fin n → ℂ} {S : Finset (Fin n)} {sub : Fin k → Finset (Fin n)} {b : Fin k → ℝ} {f : ℝ} :
    IsScaleSeparatedAt m T C₀ x S sub b f ↔
      (∀ i : Fin k, 0 < b i ∧ C₀ * (b i ^ 2 / Real.sqrt T) ≤ b i ∧
        IsIsolatedClusterAt x (sub i) (b i ^ 2 / Real.sqrt T) (b i)) ∧
        (S = Finset.univ ∨ (0 < f ∧ C₀ * (f ^ 2 / Real.sqrt T) ≤ f ∧
          IsIsolatedClusterAt x S (f ^ 2 / Real.sqrt T) f)) := by rfl
/-- Mass-negation invariance of `IsScaleSeparatedAt`. -/
@[grind =] theorem isScaleSeparatedAt_neg {n k : ℕ} {m : Fin n → ℝ} {T C₀ : ℝ}
    {x : Fin n → ℂ} {S : Finset (Fin n)} {sub : Fin k → Finset (Fin n)} {b : Fin k → ℝ} {f : ℝ} :
    IsScaleSeparatedAt (-m) T C₀ x S sub b f ↔ IsScaleSeparatedAt m T C₀ x S sub b f := by rfl
/-- Weakening the threshold constant `C₀' ≤ C₀` preserves `IsScaleSeparatedAt`. -/
theorem IsScaleSeparatedAt.mono_const {n k : ℕ} {m : Fin n → ℝ} {T C₀ C₀' : ℝ} {x : Fin n → ℂ}
    {S : Finset (Fin n)} {sub : Fin k → Finset (Fin n)} {b : Fin k → ℝ} {f : ℝ}
    (_hT : 0 ≤ T) (hC : C₀' ≤ C₀) (h : IsScaleSeparatedAt m T C₀ x S sub b f) :
    IsScaleSeparatedAt m T C₀' x S sub b f :=
  ⟨fun i ↦ let ⟨hb, hs, hi⟩ := h.1 i
    ⟨hb, (mul_le_mul_of_nonneg_right hC (by positivity)).trans hs, hi⟩,
   h.2.imp id fun ⟨hf, hs, hi⟩ ↦
     ⟨hf, (mul_le_mul_of_nonneg_right hC (by positivity)).trans hs, hi⟩⟩

/-- For `Finset.univ`, `replacedEnergy` vanishes identically. -/
@[grind =] theorem replacedEnergy_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) : replacedEnergy m x Finset.univ = 0 := by simp [replacedEnergy_apply]
/-- For `Finset.univ`, `clusterEnergy` equals `vortexEnergy`. -/
@[grind =] theorem clusterEnergy_univ_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : ι → ℝ) (x : ι → ℂ) : clusterEnergy m x Finset.univ = vortexEnergy m x := by
  simp [clusterEnergy_apply]
/-- Along any point-vortex solution `x` on `J`, `clusterEnergy m (x s) Finset.univ` has zero
derivative within `J` at every `t ∈ J`. -/
theorem hasDerivWithinAt_clusterEnergy_univ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {J : Set ℝ} {x : ℝ → ι → ℂ} (hx : IsPointVortexSolOn m J x) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun s ↦ clusterEnergy m (x s) Finset.univ) 0 J t := by
  have hfun : (fun s ↦ clusterEnergy m (x s) Finset.univ) = fun s ↦ -(2 * Real.pi)⁻¹ *
      TauCeti.PDE.kirchhoffHamiltonian (fun j ↦ 2 * Real.pi * m j) (x s) := by
    ext s; rw [clusterEnergy_univ_eq, vortexEnergy_eq_kirchhoff]
  rw [hfun]; simpa only [mul_zero] using ((isPointVortexSolOn_iff_kirchhoff.mp
    hx).hasDerivWithinAt_kirchhoffHamiltonian ht).const_mul (-(2 * Real.pi)⁻¹)
private def rawSubsetScaleConst {n : ℕ} (m : Fin n → ℝ) (A : Finset (Fin n)) : ℝ :=
  if h : subsetMass m A ≠ 0 then (clusterEnergy_deriv_bound m h).choose else 0
private def rawSubsetDerivConst {n : ℕ} (m : Fin n → ℝ) (A : Finset (Fin n)) : ℝ :=
  if h : subsetMass m A ≠ 0 then (clusterEnergy_deriv_bound m h).choose_spec.choose else 0
private lemma rawSubsetScaleConst_nonneg {n : ℕ} (m : Fin n → ℝ) (A : Finset (Fin n)) :
    0 ≤ rawSubsetScaleConst m A := by
  by_cases h : subsetMass m A ≠ 0
  · rw [rawSubsetScaleConst, dite_eq_left_of_eq_true (eq_true h)]
    exact (clusterEnergy_deriv_bound m h).choose_spec.choose_spec.1.le
  · rw [rawSubsetScaleConst, dite_eq_right_of_eq_false (eq_false h)]
private lemma rawSubsetDerivConst_nonneg {n : ℕ} (m : Fin n → ℝ) (A : Finset (Fin n)) :
    0 ≤ rawSubsetDerivConst m A := by
  by_cases h : subsetMass m A ≠ 0
  · rw [rawSubsetDerivConst, dite_eq_left_of_eq_true (eq_true h)]
    exact (clusterEnergy_deriv_bound m h).choose_spec.choose_spec.2.1.le
  · rw [rawSubsetDerivConst, dite_eq_right_of_eq_false (eq_false h)]
private def rawSubsetMassRatio {n : ℕ} (m : Fin n → ℝ) (A : Finset (Fin n)) : ℝ :=
  if subsetMass m A = 0 then 0 else 4 * ((∑ j ∈ A, |m j|) / |subsetMass m A|)
private lemma rawSubsetMassRatio_nonneg {n : ℕ} (m : Fin n → ℝ) (A : Finset (Fin n)) :
    0 ≤ rawSubsetMassRatio m A := by
  dsimp [rawSubsetMassRatio]; split_ifs
  · exact le_rfl
  · have : 0 ≤ ∑ j ∈ A, |m j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _; positivity
private def rawClusterScaleSum {n : ℕ} (m : Fin n → ℝ) : ℝ :=
  4 + ∑ A : Finset (Fin n), (rawSubsetScaleConst m A + rawSubsetMassRatio m A)
private def rawClusterDerivSum {n : ℕ} (m : Fin n → ℝ) : ℝ :=
  ((n : ℝ) + 1) * (1 + ∑ A : Finset (Fin n), rawSubsetDerivConst m A)
/-- Uniform `m ↦ -m`-symmetric scale-separation threshold constant `C₀(m)`. -/
def clusterScaleConst {n : ℕ} (m : Fin n → ℝ) : ℝ :=
  max (rawClusterScaleSum m) (rawClusterScaleSum (-m))
/-- Mass-negation invariance `clusterScaleConst (-m) = clusterScaleConst m`. -/
@[simp, grind =] theorem clusterScaleConst_neg {n : ℕ} (m : Fin n → ℝ) :
    clusterScaleConst (-m) = clusterScaleConst m := by
  simp only [clusterScaleConst, neg_neg, max_comm]
/-- `4 ≤ clusterScaleConst m`. -/
theorem four_le_clusterScaleConst {n : ℕ} (m : Fin n → ℝ) : 4 ≤ clusterScaleConst m := by
  have hle : rawClusterScaleSum m ≤ clusterScaleConst m := le_max_left _ _
  have hnn : 0 ≤ ∑ A : Finset (Fin n), (rawSubsetScaleConst m A + rawSubsetMassRatio m A) :=
    Finset.sum_nonneg fun A _ ↦ add_nonneg (rawSubsetScaleConst_nonneg m A)
      (rawSubsetMassRatio_nonneg m A)
  rw [rawClusterScaleSum] at hle; linarith
/-- Positivity `0 < clusterScaleConst m`. -/
theorem clusterScaleConst_pos {n : ℕ} (m : Fin n → ℝ) : 0 < clusterScaleConst m :=
  lt_of_lt_of_le (by norm_num) (four_le_clusterScaleConst m)
/-- For every subset `A` with `subsetMass m A ≠ 0`, `clusterScaleConst m` dominates
`4 * (∑ j ∈ A, |m j|) / |subsetMass m A|`. -/
theorem four_mul_massRatio_le_clusterScaleConst {n : ℕ} (m : Fin n → ℝ) {A : Finset (Fin n)}
    (hmA : subsetMass m A ≠ 0) :
    4 * ((∑ j ∈ A, |m j|) / |subsetMass m A|) ≤ clusterScaleConst m := by
  have hle : rawClusterScaleSum m ≤ clusterScaleConst m := le_max_left _ _
  have hsingle := Finset.single_le_sum
    (fun B _ ↦ add_nonneg (rawSubsetScaleConst_nonneg m B) (rawSubsetMassRatio_nonneg m B))
    (Finset.mem_univ A)
  have hr : rawSubsetMassRatio m A = 4 * ((∑ j ∈ A, |m j|) / |subsetMass m A|) := by
    dsimp [rawSubsetMassRatio]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmA]
  have := rawSubsetScaleConst_nonneg m A; rw [rawClusterScaleSum] at hle; linarith
private lemma rawSubsetScaleConst_le_clusterScaleConst {n : ℕ} (m : Fin n → ℝ)
    (A : Finset (Fin n)) : rawSubsetScaleConst m A ≤ clusterScaleConst m := by
  have hle : rawClusterScaleSum m ≤ clusterScaleConst m := le_max_left _ _
  have hsingle := Finset.single_le_sum
    (fun B _ ↦ add_nonneg (rawSubsetScaleConst_nonneg m B) (rawSubsetMassRatio_nonneg m B))
    (Finset.mem_univ A)
  have := rawSubsetMassRatio_nonneg m A; rw [rawClusterScaleSum] at hle; linarith
/-- Under `clusterScaleConst m * a ≤ b` and `IsIsolatedClusterAt x A a b`, every `i ∈ A` lies
within `b / 4` of `clusterCenter m x A`. -/
theorem norm_sub_clusterCenter_le_quarter {n : ℕ} {m : Fin n → ℝ} {x : Fin n → ℂ}
    {A : Finset (Fin n)} {a b : ℝ} (hA : IsIsolatedClusterAt x A a b)
    (hmA : subsetMass m A ≠ 0) (hsep : clusterScaleConst m * a ≤ b) {i : Fin n} (hi : i ∈ A) :
    ‖x i - clusterCenter m x A‖ ≤ b / 4 := by
  have h1 := norm_sub_clusterCenter_le hA.isClusterAt hmA hi
  have h2 := (mul_le_mul_of_nonneg_right (four_mul_massRatio_le_clusterScaleConst m hmA)
    hA.isClusterAt.nonneg).trans hsep; linarith
/-- Under `clusterScaleConst m * a ≤ b` and `IsIsolatedClusterAt x A a b`, every outer index
`j ∉ A` lies at distance at least `(3 / 4) * b` from `clusterCenter m x A`. -/
theorem three_quarters_le_norm_sub_clusterCenter {n : ℕ} {m : Fin n → ℝ} {x : Fin n → ℂ}
    {A : Finset (Fin n)} {a b : ℝ} (hA : IsIsolatedClusterAt x A a b)
    (hmA : subsetMass m A ≠ 0) (hsep : clusterScaleConst m * a ≤ b) {j : Fin n} (hj : j ∉ A) :
    (3 / 4 : ℝ) * b ≤ ‖x j - clusterCenter m x A‖ := by
  obtain ⟨i, hi⟩ := hA.nonempty
  have h1 : b ≤ ‖x j - x i‖ := by rw [norm_sub_rev]; exact hA.norm_sub_ge hi hj
  have h2 := norm_sub_clusterCenter_le_quarter hA hmA hsep hi
  have htri := norm_add_le (x j - clusterCenter m x A) (clusterCenter m x A - x i)
  rw [sub_add_sub_cancel, norm_sub_rev (clusterCenter m x A)] at htri; linarith
private lemma abs_log_norm_sub_le_log_two {u v : ℂ} (hv : 0 < ‖v‖) (huv : ‖u - v‖ ≤ ‖v‖ / 2) :
    |Real.log ‖u‖ - Real.log ‖v‖| ≤ Real.log 2 := by
  have hlow : ‖v‖ / 2 ≤ ‖u‖ := by
    have := norm_add_le u (v - u); rw [add_sub_cancel, norm_sub_rev] at this; linarith
  have hhigh : ‖u‖ ≤ 2 * ‖v‖ := by
    have := norm_add_le v (u - v); rw [add_sub_cancel] at this; linarith
  have h1 : Real.log ‖v‖ - Real.log 2 ≤ Real.log ‖u‖ :=
    (Real.log_div hv.ne' two_ne_zero) ▸ Real.log_le_log (half_pos hv) hlow
  have h2 : Real.log ‖u‖ ≤ Real.log ‖v‖ + Real.log 2 := by
    rw [add_comm, ← Real.log_mul two_ne_zero hv.ne']
    exact Real.log_le_log ((half_pos hv).trans_le hlow) hhigh
  rw [abs_le]; constructor <;> linarith
/-- Uniform `m ↦ -m`-symmetric error constant for `\eqref{eq:ES1Skapprox}` (Section 6, L508). -/
def subclusterEnergyApproxConst {n : ℕ} (m : Fin n → ℝ) : ℝ :=
  (3 * Real.log 2) * (∑ i : Fin n, |m i|) ^ 2 + 1
/-- Definitional unfolding of `subclusterEnergyApproxConst`. -/
theorem subclusterEnergyApproxConst_def {n : ℕ} (m : Fin n → ℝ) :
    subclusterEnergyApproxConst m = (3 * Real.log 2) * (∑ i : Fin n, |m i|) ^ 2 + 1 := by rfl
/-- Evaluation formula for `subclusterEnergyApproxConst`. -/
@[simp, grind =] theorem subclusterEnergyApproxConst_apply {n : ℕ} (m : Fin n → ℝ) :
    subclusterEnergyApproxConst m = (3 * Real.log 2) * (∑ i : Fin n, |m i|) ^ 2 + 1 := by rfl
/-- Mass-negation invariance `subclusterEnergyApproxConst (-m) = subclusterEnergyApproxConst m`.
-/
@[grind =] theorem subclusterEnergyApproxConst_neg {n : ℕ} (m : Fin n → ℝ) :
    subclusterEnergyApproxConst (-m) = subclusterEnergyApproxConst m := by
  simp only [subclusterEnergyApproxConst_apply, Pi.neg_apply, abs_neg]
/-- Positivity `0 < subclusterEnergyApproxConst m`. -/
theorem subclusterEnergyApproxConst_pos {n : ℕ} (m : Fin n → ℝ) :
    0 < subclusterEnergyApproxConst m := by
  rw [subclusterEnergyApproxConst_apply]
  have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2); have := sq_nonneg (∑ i : Fin n, |m i|)
  nlinarith
/-- Under `SubsetOrderMassCondition`, `IsSubclusterPartition`, and `IsScaleSeparatedAt`, distinct
subclusters have `(1 / 2) * max (b i) (b j) ≤ clusterDist m x (sub i) (sub j)` and `0 < d`. -/
theorem clusterDist_pos_of_scaleSeparated {n k : ℕ} {κ T f : ℝ} {m : Fin n → ℝ} {x : Fin n → ℂ}
    {S : Finset (Fin n)} {sub : Fin k → Finset (Fin n)} {b : Fin k → ℝ}
    (hκ : (S.card : ℝ) < κ) (hm : SubsetOrderMassCondition κ m S)
    (hpart : IsSubclusterPartition S sub)
    (hsep : IsScaleSeparatedAt m T (clusterScaleConst m) x S sub b f)
    {i j : Fin k} (hij : i ≠ j) :
    (1 / 2 : ℝ) * max (b i) (b j) ≤ clusterDist m x (sub i) (sub j) ∧
      0 < clusterDist m x (sub i) (sub j) := by
  obtain ⟨hbi, hsepi, hisoi⟩ := hsep.1 i; obtain ⟨hbj, hsepj, hisoj⟩ := hsep.1 j
  have hmi := hm.subsetMass_ne_zero hκ (hpart.subset i) (hpart.nonempty i)
  have hmj := hm.subsetMass_ne_zero hκ (hpart.subset j) (hpart.nonempty j)
  obtain ⟨u, hu⟩ := hpart.nonempty i; obtain ⟨v, hv⟩ := hpart.nonempty j
  have hbi_uv := hisoi.norm_sub_ge hu (Finset.disjoint_left.mp (hpart.disjoint hij.symm) hv)
  have hbj_uv : b j ≤ ‖x u - x v‖ := by
    rw [norm_sub_rev]
    exact hisoj.norm_sub_ge hv (Finset.disjoint_left.mp (hpart.disjoint hij) hu)
  have h2 := norm_sub_clusterCenter_le_quarter hisoi hmi hsepi hu
  have h3 := norm_sub_clusterCenter_le_quarter hisoj hmj hsepj hv
  have ht1 := norm_add_le (x u - clusterCenter m x (sub j)) (clusterCenter m x (sub j) - x v)
  rw [sub_add_sub_cancel, norm_sub_rev (clusterCenter m x (sub j))] at ht1
  have ht2 := norm_add_le (x u - clusterCenter m x (sub i))
    (clusterCenter m x (sub i) - clusterCenter m x (sub j))
  rw [sub_add_sub_cancel, ← clusterDist_apply] at ht2
  have hmax : (1 / 2 : ℝ) * max (b i) (b j) ≤ clusterDist m x (sub i) (sub j) := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact max_le (by linarith) (by linarith)
  exact ⟨hmax, lt_of_lt_of_le (by positivity) (by linarith : b i / 2 ≤ _)⟩
private lemma clusterEnergy_sub_outer_bound {n k : ℕ} {κ T f : ℝ} {m : Fin n → ℝ} {x : Fin n → ℂ}
    {S : Finset (Fin n)} {sub : Fin k → Finset (Fin n)} {b : Fin k → ℝ}
    (hκ : (S.card : ℝ) < κ) (hm : SubsetOrderMassCondition κ m S)
    (hpart : IsSubclusterPartition S sub)
    (hsep : IsScaleSeparatedAt m T (clusterScaleConst m) x S sub b f) :
    |∑ i : Fin k, ∑ ℓ ∈ sub i, ∑ j ∈ Finset.univ \ S, m j * m ℓ *
        (Real.log ‖clusterCenter m x (sub i) - x j‖ - Real.log ‖clusterCenter m x S - x j‖)| ≤
      Real.log 2 * (∑ a : Fin n, |m a|) ^ 2 := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases hsep.2 with rfl | ⟨hf, hsepf, hisof⟩
  · simp [mul_nonneg hlog2 (sq_nonneg _)]
  · have hmS := hm.subsetMass_ne_zero hκ Subset.rfl hisof.nonempty
    have hterm : ∀ i : Fin k, ∀ ℓ ∈ sub i, ∀ j ∈ Finset.univ \ S,
        |Real.log ‖clusterCenter m x (sub i) - x j‖ - Real.log ‖clusterCenter m x S - x j‖| ≤
          Real.log 2 := fun i ℓ hℓ j hj ↦ by
      have hv_ge : (3 / 4 : ℝ) * f ≤ ‖clusterCenter m x S - x j‖ := by
        rw [norm_sub_rev]
        exact three_quarters_le_norm_sub_clusterCenter hisof hmS hsepf (Finset.mem_sdiff.mp hj).2
      by_cases hsubS : sub i = S
      · rw [hsubS, sub_self, abs_zero]; exact hlog2
      · obtain ⟨a, haS, ha_not⟩ : ∃ a ∈ S, a ∉ sub i := by
          by_contra hnone; push Not at hnone
          exact hsubS (Finset.Subset.antisymm (hpart.subset i) hnone)
        obtain ⟨hbi, hsepi, hisoi⟩ := hsep.1 i
        have hmi := hm.subsetMass_ne_zero hκ (hpart.subset i) (hpart.nonempty i)
        have hℓS := hpart.subset i hℓ
        have hbi_le_diam := (hisoi.norm_sub_ge hℓ ha_not).trans (hisof.norm_sub_le hℓS haS)
        have hbi_le_f4 : b i ≤ f / 4 := by
          have := four_le_clusterScaleConst m; have := hisof.isClusterAt.nonneg; nlinarith
        have hq : ‖clusterCenter m x (sub i) - x ℓ‖ ≤ b i / 4 := by
          rw [norm_sub_rev]; exact norm_sub_clusterCenter_le_quarter hisoi hmi hsepi hℓ
        have hℓ_S := norm_sub_clusterCenter_le_quarter hisof hmS hsepf hℓS
        refine abs_log_norm_sub_le_log_two (by linarith) ?_
        have ht := norm_add_le (clusterCenter m x (sub i) - x ℓ) (x ℓ - clusterCenter m x S)
        rw [show (clusterCenter m x (sub i) - x ℓ) + (x ℓ - clusterCenter m x S) =
          (clusterCenter m x (sub i) - x j) - (clusterCenter m x S - x j) by ring] at ht; linarith
    calc _ ≤ ∑ i : Fin k, ∑ ℓ ∈ sub i, ∑ j ∈ Finset.univ \ S, |m j| * |m ℓ| * Real.log 2 :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ ↦
            (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun ℓ hℓ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun j hj ↦ by
                rw [abs_mul, abs_mul]
                exact mul_le_mul_of_nonneg_left (hterm i ℓ hℓ j hj) (by positivity)
      _ = Real.log 2 * ((∑ ℓ ∈ S, |m ℓ|) * ∑ j ∈ Finset.univ \ S, |m j|) := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [hpart.sum_eq (fun ℓ ↦ |m ℓ|)]; ring
      _ ≤ Real.log 2 * (∑ a : Fin n, |m a|) ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_left (mul_le_mul
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)
            (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)) hlog2
private lemma clusterEnergy_sub_cross_bound {n k : ℕ} {κ T f : ℝ} {m : Fin n → ℝ} {x : Fin n → ℂ}
    {S : Finset (Fin n)} {sub : Fin k → Finset (Fin n)} {b : Fin k → ℝ}
    (hκ : (S.card : ℝ) < κ) (hm : SubsetOrderMassCondition κ m S)
    (hpart : IsSubclusterPartition S sub)
    (hsep : IsScaleSeparatedAt m T (clusterScaleConst m) x S sub b f) :
    |∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ ℓ₁ ∈ sub i, ∑ ℓ₂ ∈ sub j, m ℓ₁ * m ℓ₂ *
        ((Real.log ‖clusterCenter m x (sub i) - x ℓ₂‖ -
            Real.log (clusterDist m x (sub i) (sub j))) + (1 / 2 : ℝ) *
          (Real.log (clusterDist m x (sub i) (sub j)) - Real.log ‖x ℓ₁ - x ℓ₂‖))| ≤
      (2 * Real.log 2) * (∑ a : Fin n, |m a|) ^ 2 := by
  have hterm_c : ∀ i : Fin k, ∀ j ∈ Finset.univ.erase i, ∀ ℓ₁ ∈ sub i, ∀ ℓ₂ ∈ sub j,
      |(Real.log ‖clusterCenter m x (sub i) - x ℓ₂‖ - Real.log (clusterDist m x (sub i) (sub j)))
        + (1 / 2 : ℝ) * (Real.log (clusterDist m x (sub i) (sub j)) - Real.log ‖x ℓ₁ - x ℓ₂‖)| ≤
        2 * Real.log 2 := fun i j hj ℓ₁ hℓ₁ ℓ₂ hℓ₂ ↦ by
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    obtain ⟨hbi, hsepi, hisoi⟩ := hsep.1 i; obtain ⟨hbj, hsepj, hisoj⟩ := hsep.1 j
    have hmi := hm.subsetMass_ne_zero hκ (hpart.subset i) (hpart.nonempty i)
    have hmj := hm.subsetMass_ne_zero hκ (hpart.subset j) (hpart.nonempty j)
    obtain ⟨hd_max, hd_pos⟩ := clusterDist_pos_of_scaleSeparated hκ hm hpart hsep hij
    have h1 := norm_sub_clusterCenter_le_quarter hisoi hmi hsepi hℓ₁
    have h2 := norm_sub_clusterCenter_le_quarter hisoj hmj hsepj hℓ₂
    have hbj_le : b j / 2 ≤ clusterDist m x (sub i) (sub j) :=
      ((mul_le_mul_of_nonneg_left (le_max_right (b i) (b j))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans hd_max).trans_eq' (by ring)
    have hpart1 : |Real.log ‖clusterCenter m x (sub i) - x ℓ₂‖ -
        Real.log (clusterDist m x (sub i) (sub j))| ≤ Real.log 2 := by
      rw [clusterDist_apply] at hbj_le ⊢; refine abs_log_norm_sub_le_log_two hd_pos ?_
      rw [show (clusterCenter m x (sub i) - x ℓ₂) -
          (clusterCenter m x (sub i) - clusterCenter m x (sub j)) =
          clusterCenter m x (sub j) - x ℓ₂ by ring, norm_sub_rev]; linarith
    have hpart2 : |Real.log (clusterDist m x (sub i) (sub j)) - Real.log ‖x ℓ₁ - x ℓ₂‖| ≤
        Real.log 2 := by
      have hbi_uv := hisoi.norm_sub_ge hℓ₁ (Finset.disjoint_left.mp (hpart.disjoint hij.symm) hℓ₂)
      have hbj_uv : b j ≤ ‖x ℓ₁ - x ℓ₂‖ := by
        rw [norm_sub_rev]
        exact hisoj.norm_sub_ge hℓ₂ (Finset.disjoint_left.mp (hpart.disjoint hij) hℓ₁)
      rw [clusterDist_apply]; refine abs_log_norm_sub_le_log_two (hbi.trans_le hbi_uv) ?_
      have ht := norm_add_le (clusterCenter m x (sub i) - x ℓ₁) (x ℓ₂ - clusterCenter m x (sub j))
      rw [show (clusterCenter m x (sub i) - x ℓ₁) + (x ℓ₂ - clusterCenter m x (sub j)) =
        (clusterCenter m x (sub i) - clusterCenter m x (sub j)) - (x ℓ₁ - x ℓ₂) by ring,
        norm_sub_rev (clusterCenter m x (sub i))] at ht; linarith
    have habs := abs_add_le
      (Real.log ‖clusterCenter m x (sub i) - x ℓ₂‖ - Real.log (clusterDist m x (sub i) (sub j)))
      ((1 / 2 : ℝ) * (Real.log (clusterDist m x (sub i) (sub j)) - Real.log ‖x ℓ₁ - x ℓ₂‖))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at habs
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); linarith
  calc _ ≤ ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ ℓ₁ ∈ sub i, ∑ ℓ₂ ∈ sub j,
          |m ℓ₁| * |m ℓ₂| * (2 * Real.log 2) := (Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
          Finset.sum_le_sum fun j hj ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
            Finset.sum_le_sum fun ℓ₁ hℓ₁ ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
              Finset.sum_le_sum fun ℓ₂ hℓ₂ ↦ by
                rw [abs_mul, abs_mul]
                exact mul_le_mul_of_nonneg_left (hterm_c i j hj ℓ₁ hℓ₁ ℓ₂ hℓ₂) (by positivity)
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, ∑ ℓ₁ ∈ sub i, ∑ ℓ₂ ∈ sub j,
          |m ℓ₁| * |m ℓ₂| * (2 * Real.log 2) := Finset.sum_le_sum fun i _ ↦
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ) fun _ _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    _ = (2 * Real.log 2) * (∑ a ∈ S, |m a|) ^ 2 := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
          ← Finset.sum_mul]; rw [← hpart.sum_eq (fun a ↦ |m a|), sq]; ring
    _ ≤ (2 * Real.log 2) * (∑ a : Fin n, |m a|) ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _) 2) (by positivity)
/-- **Equation `\eqref{eq:ES1Skapprox}` (Section 6, L502–508)**: approximation of
`subclusterEnergy m x S sub` by $\sum_{i < j} m_{S_i} m_{S_j} \log d(S_i, S_j)$. -/
theorem subclusterEnergy_approx {n k : ℕ} {κ T f : ℝ} {m : Fin n → ℝ} {x : Fin n → ℂ}
    {S : Finset (Fin n)} {sub : Fin k → Finset (Fin n)} {b : Fin k → ℝ}
    (hκ : (S.card : ℝ) < κ) (hm : SubsetOrderMassCondition κ m S)
    (hpart : IsSubclusterPartition S sub)
    (hsep : IsScaleSeparatedAt m T (clusterScaleConst m) x S sub b f) :
    |subclusterEnergy m x S sub - ∑ i : Fin k, ∑ j : Fin k, if i < j then
        subsetMass m (sub i) * subsetMass m (sub j) * Real.log (clusterDist m x (sub i) (sub j))
      else 0| ≤ subclusterEnergyApproxConst m := by
  let g : Fin n → Fin n → ℝ := fun a c ↦ m a * m c * Real.log ‖x a - x c‖
  have hE_S : clusterEnergy m x S = (∑ i : Fin k, ∑ ℓ ∈ sub i, ∑ j ∈ Finset.univ \ S,
        m j * m ℓ * (Real.log ‖x j - x ℓ‖ - Real.log ‖clusterCenter m x S - x j‖)) +
      (1 / 2 : ℝ) * ∑ i : Fin k, ∑ ℓ₁ ∈ sub i, ∑ ℓ₂ ∈ sub i, g ℓ₁ ℓ₂ +
      (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        ∑ ℓ₁ ∈ sub i, ∑ ℓ₂ ∈ sub j, g ℓ₁ ℓ₂ := by
    rw [clusterEnergy_eq, hpart.sum_eq]; have hSS : (∑ ℓ₁ ∈ S, ∑ ℓ₂ ∈ S, g ℓ₁ ℓ₂) =
        (∑ i : Fin k, ∑ ℓ₁ ∈ sub i, ∑ ℓ₂ ∈ sub i, g ℓ₁ ℓ₂) +
        ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ ℓ₁ ∈ sub i, ∑ ℓ₂ ∈ sub j, g ℓ₁ ℓ₂ := by
      rw [hpart.sum_eq, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinner : (∑ ℓ₁ ∈ sub i, ∑ ℓ₂ ∈ S, g ℓ₁ ℓ₂) =
          (∑ ℓ₁ ∈ sub i, ∑ ℓ₂ ∈ sub i, g ℓ₁ ℓ₂) + ∑ ℓ₁ ∈ sub i, ∑ ℓ₂ ∈ S \ sub i, g ℓ₁ ℓ₂ := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦
          (Finset.sum_sdiff (hpart.subset i)).symm.trans (add_comm _ _)
      rw [hinner]; congr 1; simp_rw [hpart.sum_sdiff_eq i]; exact Finset.sum_comm
    rw [show (∑ a ∈ S, ∑ c ∈ S, m a * m c * Real.log ‖x a - x c‖) =
        ∑ a ∈ S, ∑ c ∈ S, g a c from rfl, hSS]; ring
  have hE_sub : ∀ i : Fin k, clusterEnergy m x (sub i) = (∑ ℓ ∈ sub i, ∑ j ∈ Finset.univ \ S,
        m j * m ℓ * (Real.log ‖x j - x ℓ‖ - Real.log ‖clusterCenter m x (sub i) - x j‖)) +
      (∑ j ∈ Finset.univ.erase i, ∑ ℓ₁ ∈ sub i, ∑ ℓ₂ ∈ sub j,
        m ℓ₂ * m ℓ₁ * (Real.log ‖x ℓ₂ - x ℓ₁‖ - Real.log ‖clusterCenter m x (sub i) - x ℓ₂‖)) +
      (1 / 2 : ℝ) * ∑ ℓ₁ ∈ sub i, ∑ ℓ₂ ∈ sub i, g ℓ₁ ℓ₂ := fun i ↦ by
    rw [clusterEnergy_eq]
    have hcompl : Finset.univ \ sub i = (Finset.univ \ S) ∪ (S \ sub i) := by
      ext a; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun h ↦ by by_cases ha : a ∈ S <;> simp [ha, h],
        fun h ha ↦ h.elim (fun haS ↦ haS (hpart.subset i ha)) (fun haS ↦ haS.2 ha)⟩
    have hdisj_c : Disjoint (Finset.univ \ S) (S \ sub i) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    simp_rw [hcompl, Finset.sum_union hdisj_c, Finset.sum_add_distrib, hpart.sum_sdiff_eq i]
    congr 1; congr 1; exact Finset.sum_comm
  have htarget_symm : (∑ i : Fin k, ∑ j : Fin k, if i < j then
        subsetMass m (sub i) * subsetMass m (sub j) * Real.log (clusterDist m x (sub i) (sub j))
        else 0) = (1 / 2 : ℝ) * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ ℓ₁ ∈ sub i,
        ∑ ℓ₂ ∈ sub j, m ℓ₁ * m ℓ₂ * Real.log (clusterDist m x (sub i) (sub j)) := by
    rw [← half_sum_offdiag_eq_ordered (fun i j ↦ subsetMass m (sub i) * subsetMass m (sub j) *
        Real.log (clusterDist m x (sub i) (sub j)))
      (fun i j ↦ by rw [mul_comm (subsetMass m (sub i)), clusterDist_comm]) (fun i ↦ by simp)]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), clusterDist_self, Real.log_zero,
      mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [subsetMass_apply, subsetMass_apply, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ₁ _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_mul]
  let OuterErr : ℝ := ∑ i : Fin k, ∑ ℓ ∈ sub i, ∑ j ∈ Finset.univ \ S, m j * m ℓ *
    (Real.log ‖clusterCenter m x (sub i) - x j‖ - Real.log ‖clusterCenter m x S - x j‖)
  let CrossErr : ℝ := ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ ℓ₁ ∈ sub i, ∑ ℓ₂ ∈ sub j,
    m ℓ₁ * m ℓ₂ * ((Real.log ‖clusterCenter m x (sub i) - x ℓ₂‖ -
        Real.log (clusterDist m x (sub i) (sub j))) +
      (1 / 2 : ℝ) * (Real.log (clusterDist m x (sub i) (sub j)) - Real.log ‖x ℓ₁ - x ℓ₂‖))
  have hdiff_eq : subclusterEnergy m x S sub - (∑ i : Fin k, ∑ j : Fin k, if i < j then
        subsetMass m (sub i) * subsetMass m (sub j) * Real.log (clusterDist m x (sub i) (sub j))
        else 0) = OuterErr + CrossErr := by
    rw [subclusterEnergy_apply, hE_S, htarget_symm]
    simp_rw [hE_sub, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hO : (∑ i : Fin k, ∑ ℓ ∈ sub i, ∑ j ∈ Finset.univ \ S,
        m j * m ℓ * (Real.log ‖x j - x ℓ‖ - Real.log ‖clusterCenter m x S - x j‖)) -
      (∑ i : Fin k, ∑ ℓ ∈ sub i, ∑ j ∈ Finset.univ \ S,
        m j * m ℓ * (Real.log ‖x j - x ℓ‖ - Real.log ‖clusterCenter m x (sub i) - x j‖)) =
        OuterErr := by
      simp_rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hC : ((1 / 2 : ℝ) * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
        ∑ ℓ₁ ∈ sub i, ∑ ℓ₂ ∈ sub j, g ℓ₁ ℓ₂) -
      (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ ℓ₁ ∈ sub i, ∑ ℓ₂ ∈ sub j,
        m ℓ₂ * m ℓ₁ * (Real.log ‖x ℓ₂ - x ℓ₁‖ - Real.log ‖clusterCenter m x (sub i) - x ℓ₂‖)) -
      ((1 / 2 : ℝ) * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ∑ ℓ₁ ∈ sub i, ∑ ℓ₂ ∈ sub j,
        m ℓ₁ * m ℓ₂ * Real.log (clusterDist m x (sub i) (sub j))) = CrossErr := by
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun ℓ₁ _ ↦ Finset.sum_congr rfl fun ℓ₂ _ ↦ by
          simp only [g, norm_sub_rev (x ℓ₂) (x ℓ₁)]; ring
    linarith
  have hO_bd := clusterEnergy_sub_outer_bound hκ hm hpart hsep
  have hC_bd := clusterEnergy_sub_cross_bound hκ hm hpart hsep
  rw [hdiff_eq, subclusterEnergyApproxConst_apply]; linarith [abs_add_le OuterErr CrossErr]
/-- **Equation `\eqref{eq:hatdisaverage}` (Section 6, L518)**: for `1 < T`, `avgLogDist` equals
the `m_{S_i} m_{S_j}`-weighted average of `shiftedLogDist` up to
`subclusterEnergyApproxConst m / (|subclusterMassWeightSum m sub| * log T)`. -/
theorem avgLogDist_approx {n k : ℕ} {κ T f : ℝ} {m : Fin n → ℝ} {x : Fin n → ℂ}
    {S : Finset (Fin n)} {sub : Fin k → Finset (Fin n)} {b : Fin k → ℝ}
    (hT : 1 < T) (hκ : (S.card : ℝ) < κ) (hm : SubsetOrderMassCondition κ m S)
    (hpart : IsSubclusterPartition S sub)
    (hsep : IsScaleSeparatedAt m T (clusterScaleConst m) x S sub b f)
    (hD : subclusterMassWeightSum m sub ≠ 0) :
    |avgLogDist T m x S sub - (∑ i : Fin k, ∑ j : Fin k, if i < j then
          subsetMass m (sub i) * subsetMass m (sub j) * shiftedLogDist T m x (sub i) (sub j)
        else 0) / subclusterMassWeightSum m sub| ≤
      subclusterEnergyApproxConst m / (|subclusterMassWeightSum m sub| * Real.log T) := by
  have hlogT : 0 < Real.log T := Real.log_pos hT; let D := subclusterMassWeightSum m sub
  let E_approx := ∑ i : Fin k, ∑ j : Fin k, if i < j then subsetMass m (sub i) *
    subsetMass m (sub j) * Real.log (clusterDist m x (sub i) (sub j)) else 0
  have hnum : (∑ i : Fin k, ∑ j : Fin k, if i < j then subsetMass m (sub i) *
      subsetMass m (sub j) * shiftedLogDist T m x (sub i) (sub j) else 0) =
      (1 / 2 : ℝ) * D - E_approx / Real.log T := by
    have hterm : ∀ i j : Fin k, (if i < j then subsetMass m (sub i) * subsetMass m (sub j) *
        shiftedLogDist T m x (sub i) (sub j) else 0) =
        (1 / 2 : ℝ) * (if i < j then subsetMass m (sub i) * subsetMass m (sub j) else 0) -
        (if i < j then subsetMass m (sub i) * subsetMass m (sub j) *
          Real.log (clusterDist m x (sub i) (sub j)) else 0) / Real.log T := fun i j ↦ by
      split_ifs <;> [ (rw [shiftedLogDist_apply]; ring); simp ]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]; rfl
  have havg_eq : (∑ i : Fin k, ∑ j : Fin k, if i < j then subsetMass m (sub i) *
      subsetMass m (sub j) * shiftedLogDist T m x (sub i) (sub j) else 0) / D =
      1 / 2 - E_approx / (Real.log T * D) := by
    rw [hnum, sub_div, mul_div_assoc, div_div, mul_comm (Real.log T) D, div_self hD, mul_one]
  have hdiff : avgLogDist T m x S sub - (∑ i : Fin k, ∑ j : Fin k, if i < j then subsetMass m
      (sub i) * subsetMass m (sub j) * shiftedLogDist T m x (sub i) (sub j) else 0) / D =
      -(subclusterEnergy m x S sub - E_approx) / (Real.log T * D) := by
    rw [avgLogDist_apply, havg_eq]
    change (1 / 2 - subclusterEnergy m x S sub / (Real.log T * D)) -
      (1 / 2 - E_approx / (Real.log T * D)) = _; ring
  rw [hdiff, abs_div, abs_neg, abs_mul, abs_of_pos hlogT, mul_comm (Real.log T) |D|]
  exact div_le_div_of_nonneg_right (subclusterEnergy_approx hκ hm hpart hsep)
    (mul_nonneg (abs_nonneg D) hlogT.le)
/-- Uniform `m ↦ -m`-symmetric Lemma 9 derivative prefactor constant `subclusterDerivConst m`
for `subclusterEnergy` over an interval of length `≤ T` (Section 6, L524 & L530). -/
def subclusterDerivConst {n : ℕ} (m : Fin n → ℝ) : ℝ :=
  max (rawClusterDerivSum m) (rawClusterDerivSum (-m))
/-- Mass-negation invariance `subclusterDerivConst (-m) = subclusterDerivConst m`. -/
@[simp, grind =] theorem subclusterDerivConst_neg {n : ℕ} (m : Fin n → ℝ) :
    subclusterDerivConst (-m) = subclusterDerivConst m := by
  simp only [subclusterDerivConst, neg_neg, max_comm]
/-- Positivity `0 < subclusterDerivConst m`. -/
theorem subclusterDerivConst_pos {n : ℕ} (m : Fin n → ℝ) : 0 < subclusterDerivConst m := by
  have hle : rawClusterDerivSum m ≤ subclusterDerivConst m := le_max_left _ _
  have hsum : 0 ≤ ∑ A : Finset (Fin n), rawSubsetDerivConst m A :=
    Finset.sum_nonneg fun A _ ↦ rawSubsetDerivConst_nonneg m A
  rw [rawClusterDerivSum] at hle; nlinarith [Nat.cast_nonneg (α := ℝ) n]
private lemma hasDerivWithinAt_clusterEnergy_scale {n : ℕ} {m : Fin n → ℝ} {A : Finset (Fin n)}
    (hmA : subsetMass m A ≠ 0) {J : Set ℝ} {x : ℝ → Fin n → ℂ} {t T b : ℝ}
    (ht : t ∈ J) (hx : IsPointVortexSolOn m J x) (hT : 0 < T) (hb : 0 < b)
    (hsep : clusterScaleConst m * (b ^ 2 / Real.sqrt T) ≤ b)
    (hIso : IsIsolatedClusterAt (x t) A (b ^ 2 / Real.sqrt T) b) :
    ∃ E' : ℝ, HasDerivWithinAt (fun s ↦ clusterEnergy m (x s) A) E' J t ∧
      |E'| ≤ (1 + ∑ B : Finset (Fin n), rawSubsetDerivConst m B) / T := by
  have ha : 0 ≤ b ^ 2 / Real.sqrt T := div_nonneg (sq_nonneg b) (Real.sqrt_nonneg T)
  have hC0_eq : rawSubsetScaleConst m A = (clusterEnergy_deriv_bound m hmA).choose :=
    dite_eq_left_of_eq_true (eq_true hmA)
  have hC_eq : rawSubsetDerivConst m A = (clusterEnergy_deriv_bound m hmA).choose_spec.choose :=
    dite_eq_left_of_eq_true (eq_true hmA)
  have hsepA : (clusterEnergy_deriv_bound m hmA).choose * (b ^ 2 / Real.sqrt T) ≤ b := hC0_eq ▸
    (mul_le_mul_of_nonneg_right (rawSubsetScaleConst_le_clusterScaleConst m A) ha).trans hsep
  obtain ⟨E', hd, hbd⟩ :=
    (clusterEnergy_deriv_bound m hmA).choose_spec.choose_spec.2.2 ht hx ha hb hsepA hIso
  refine ⟨E', hd, hbd.trans ?_⟩; have hsq : (b ^ 2 / Real.sqrt T) ^ 2 / b ^ 4 = 1 / T := by
    have := hT.ne'; have := hb.ne'; rw [div_pow, Real.sq_sqrt hT.le]; field_simp
  have hsum := Finset.single_le_sum (f := rawSubsetDerivConst m)
    (fun B _ ↦ rawSubsetDerivConst_nonneg m B) (Finset.mem_univ A)
  rw [mul_div_assoc, hsq]; have hle : (clusterEnergy_deriv_bound m hmA).choose_spec.choose ≤
      1 + ∑ B : Finset (Fin n), rawSubsetDerivConst m B := by rw [← hC_eq]; linarith
  exact (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq (by ring)
/-- Pointwise derivative bound `|d/dt E(S_1, ..., S_k)| ≤ subclusterDerivConst m / T`. -/
theorem hasDerivWithinAt_subclusterEnergy_bound {n k : ℕ} {κ T f : ℝ} {m : Fin n → ℝ}
    {J : Set ℝ} {x : ℝ → Fin n → ℂ} {t : ℝ} {S : Finset (Fin n)} {sub : Fin k → Finset (Fin n)}
    {b : Fin k → ℝ} (hT : 0 < T) (hκ : (S.card : ℝ) < κ) (hm : SubsetOrderMassCondition κ m S)
    (hpart : IsSubclusterPartition S sub) (ht : t ∈ J) (hx : IsPointVortexSolOn m J x)
    (hsep : IsScaleSeparatedAt m T (clusterScaleConst m) (x t) S sub b f) :
    ∃ E' : ℝ, HasDerivWithinAt (fun s ↦ subclusterEnergy m (x s) S sub) E' J t ∧
      |E'| ≤ subclusterDerivConst m / T := by
  let M : ℝ := 1 + ∑ B : Finset (Fin n), rawSubsetDerivConst m B; have hM_nn : 0 ≤ M := by
    have := Finset.sum_nonneg (s := (Finset.univ : Finset (Finset (Fin n))))
      fun B _ ↦ rawSubsetDerivConst_nonneg m B
    dsimp [M]; linarith
  have hS_deriv : ∃ ES' : ℝ, HasDerivWithinAt (fun s ↦ clusterEnergy m (x s) S) ES' J t ∧
      |ES'| ≤ M / T := by
    rcases hsep.2 with rfl | ⟨hf, hsepf, hisof⟩
    · exact ⟨0, hasDerivWithinAt_clusterEnergy_univ hx ht,
        by rw [abs_zero]; exact div_nonneg hM_nn hT.le⟩
    · exact hasDerivWithinAt_clusterEnergy_scale
        (hm.subsetMass_ne_zero hκ Subset.rfl hisof.nonempty) ht hx hT hf hsepf hisof
  have hsub_deriv : ∀ i : Fin k, ∃ Ei' : ℝ,
      HasDerivWithinAt (fun s ↦ clusterEnergy m (x s) (sub i)) Ei' J t ∧ |Ei'| ≤ M / T :=
    fun i ↦ let ⟨hbi, hsepi, hisoi⟩ := hsep.1 i; hasDerivWithinAt_clusterEnergy_scale
      (hm.subsetMass_ne_zero hκ (hpart.subset i) (hpart.nonempty i)) ht hx hT hbi hsepi hisoi
  obtain ⟨ES', hdS, hbdS⟩ := hS_deriv; choose Ei' hdi hbdi using hsub_deriv
  refine ⟨ES' - ∑ i : Fin k, Ei' i, hdS.fun_sub (HasDerivWithinAt.fun_sum fun i _ ↦ hdi i), ?_⟩
  have hk_le : (k : ℝ) ≤ n := by
    exact_mod_cast hpart.card_le.trans ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))
  have hsum_le : |∑ i : Fin k, Ei' i| ≤ (k : ℝ) * (M / T) :=
    (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun i _ ↦ hbdi i).trans_eq (by simp)
  have hraw : ((n : ℝ) + 1) * M ≤ subclusterDerivConst m :=
    le_max_left (rawClusterDerivSum m) (rawClusterDerivSum (-m))
  have hMT_nn : 0 ≤ M / T := div_nonneg hM_nn hT.le
  calc |ES' - ∑ i : Fin k, Ei' i| ≤ |ES'| + |∑ i : Fin k, Ei' i| := abs_sub _ _
    _ ≤ ((k : ℝ) + 1) * (M / T) := by linarith
    _ ≤ ((n : ℝ) + 1) * (M / T) := by gcongr
    _ ≤ subclusterDerivConst m / T := by rw [← mul_div_assoc]; gcongr
/-- **Time variation of `subclusterEnergy`**: over `[t₁, t₂]` of length `≤ T`, `subclusterEnergy`
changes by at most `subclusterDerivConst m` (Section 6, L526 & L532). -/
theorem subclusterEnergy_change_le {n k : ℕ} {κ T f t₁ t₂ : ℝ} {m : Fin n → ℝ}
    {J : Set ℝ} {x : ℝ → Fin n → ℂ} {S : Finset (Fin n)} {sub : Fin k → Finset (Fin n)}
    {b : Fin k → ℝ} (hT : 0 < T) (hκ : (S.card : ℝ) < κ) (hm : SubsetOrderMassCondition κ m S)
    (hpart : IsSubclusterPartition S sub) (hx : IsPointVortexSolOn m J x)
    (hIcc : Icc t₁ t₂ ⊆ J) (ht₁₂ : t₁ ≤ t₂) (hlen : t₂ - t₁ ≤ T)
    (hsep : ∀ s ∈ Icc t₁ t₂, IsScaleSeparatedAt m T (clusterScaleConst m) (x s) S sub b f) :
    |subclusterEnergy m (x t₂) S sub - subclusterEnergy m (x t₁) S sub| ≤
      subclusterDerivConst m := by
  let g : ℝ → ℝ := fun s ↦ subclusterEnergy m (x s) S sub
  have hderiv : ∀ s ∈ Icc t₁ t₂, ∃ E' : ℝ, HasDerivWithinAt g E' (Icc t₁ t₂) s ∧
      |E'| ≤ subclusterDerivConst m / T := fun s hs ↦
    hasDerivWithinAt_subclusterEnergy_bound hT hκ hm hpart hs (hx.mono hIcc) (hsep s hs)
  have hcont : ContinuousOn g (Icc t₁ t₂) :=
    fun s hs ↦ (hderiv s hs).choose_spec.1.continuousWithinAt
  rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
  · simp [(subclusterDerivConst_pos m).le]
  · let g' : ℝ → ℝ := fun s ↦ if hs : s ∈ Icc t₁ t₂ then (hderiv s hs).choose else 0
    have hg' : ∀ s ∈ Ioo t₁ t₂, HasDerivAt g (g' s) s := fun s hs ↦ by
      have hs' := Ioo_subset_Icc_self hs; dsimp only [g']
      rw [dite_eq_left_of_eq_true (eq_true hs')]
      exact (hderiv s hs').choose_spec.1.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont hg'
    have hbd_c : |g' c| ≤ subclusterDerivConst m / T := by
      have hc' := Ioo_subset_Icc_self hc; dsimp only [g']
      rw [dite_eq_left_of_eq_true (eq_true hc')]; exact (hderiv c hc').choose_spec.2
    have hsub_pos : 0 < t₂ - t₁ := sub_pos.mpr hlt
    have heq : g t₂ - g t₁ = g' c * (t₂ - t₁) := by
      have := hsub_pos.ne'; field_simp at hslope ⊢; linarith
    rw [show subclusterEnergy m (x t₂) S sub - subclusterEnergy m (x t₁) S sub = g t₂ - g t₁
        from rfl, heq, abs_mul, abs_of_pos hsub_pos]
    exact (mul_le_mul hbd_c hlen hsub_pos.le
      (div_nonneg (subclusterDerivConst_pos m).le hT.le)).trans_eq (div_mul_cancel₀ _ hT.ne')
/-- **Time variation of `avgLogDist`**: over `[t₁, t₂]` of length `≤ T` (`1 < T`), `avgLogDist`
changes by at most `subclusterDerivConst m / (|subclusterMassWeightSum m sub| * Real.log T)`. -/
theorem avgLogDist_change_le {n k : ℕ} {κ T f t₁ t₂ : ℝ} {m : Fin n → ℝ}
    {J : Set ℝ} {x : ℝ → Fin n → ℂ} {S : Finset (Fin n)} {sub : Fin k → Finset (Fin n)}
    {b : Fin k → ℝ} (hT : 1 < T) (hκ : (S.card : ℝ) < κ) (hm : SubsetOrderMassCondition κ m S)
    (hpart : IsSubclusterPartition S sub) (hx : IsPointVortexSolOn m J x)
    (hIcc : Icc t₁ t₂ ⊆ J) (ht₁₂ : t₁ ≤ t₂) (hlen : t₂ - t₁ ≤ T)
    (hsep : ∀ s ∈ Icc t₁ t₂, IsScaleSeparatedAt m T (clusterScaleConst m) (x s) S sub b f) :
    |avgLogDist T m (x t₂) S sub - avgLogDist T m (x t₁) S sub| ≤
      subclusterDerivConst m / (|subclusterMassWeightSum m sub| * Real.log T) := by
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hdiff : avgLogDist T m (x t₂) S sub - avgLogDist T m (x t₁) S sub =
      -(subclusterEnergy m (x t₂) S sub - subclusterEnergy m (x t₁) S sub) /
        (Real.log T * subclusterMassWeightSum m sub) := by simp only [avgLogDist_apply]; ring
  rw [hdiff, abs_div, abs_neg, abs_mul, abs_of_pos hlogT, mul_comm (Real.log T)]
  exact div_le_div_of_nonneg_right
    (subclusterEnergy_change_le (zero_lt_one.trans hT) hκ hm hpart hx hIcc ht₁₂ hlen hsep)
    (mul_nonneg (abs_nonneg _) hlogT.le)

end ScaleSeparationAndApprox

/-! ### Explicit Hierarchy Constants and Claim 13 -/

section ClaimThirteen

/-- Explicit growth-factor hierarchy $\alpha(k)$ (parameterized by ambient cardinality `s`). -/
def slowGrowthAlpha (s : ℕ) : ℕ → ℝ
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | m + 3 => (32 * ((s : ℝ) + 1) ^ 4 * (3 * (slowGrowthAlpha s (m + 2)) ^ 2) ^ ((m + 3) ^ 2)) ^ 2
/-- Base value of `slowGrowthAlpha` at `0`. -/
@[simp, grind =] theorem slowGrowthAlpha_zero (s : ℕ) : slowGrowthAlpha s 0 = 2 := by rfl
/-- Value of `slowGrowthAlpha` at `1`. -/
@[simp, grind =] theorem slowGrowthAlpha_one (s : ℕ) : slowGrowthAlpha s 1 = 2 := by rfl
/-- Value of `slowGrowthAlpha` at `2`. -/
@[simp, grind =] theorem slowGrowthAlpha_two (s : ℕ) : slowGrowthAlpha s 2 = 2 := by rfl
/-- Recursive formula for `slowGrowthAlpha` at `m + 3`. -/
theorem slowGrowthAlpha_succ_three (s m : ℕ) : slowGrowthAlpha s (m + 3) =
    (32 * ((s : ℝ) + 1) ^ 4 * (3 * (slowGrowthAlpha s (m + 2)) ^ 2) ^ ((m + 3) ^ 2)) ^ 2 := by
  rfl
/-- `2 ≤ slowGrowthAlpha s k` for all `s, k`. -/
theorem two_le_slowGrowthAlpha (s k : ℕ) : 2 ≤ slowGrowthAlpha s k := by
  match k with
  | 0 | 1 | 2 => simp
  | m + 3 =>
    rw [slowGrowthAlpha_succ_three]; have h1 : (1 : ℝ) ≤ ((s : ℝ) + 1) ^ 4 :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) s])
    have hp : (1 : ℝ) ≤ (3 * (slowGrowthAlpha s (m + 2)) ^ 2) ^ ((m + 3) ^ 2) :=
      one_le_pow₀ (by have := two_le_slowGrowthAlpha s (m + 2); nlinarith)
    nlinarith [show (32 : ℝ) ≤ 32 * ((s : ℝ) + 1) ^ 4 *
      (3 * (slowGrowthAlpha s (m + 2)) ^ 2) ^ ((m + 3) ^ 2) by nlinarith]
/-- Positivity `0 < slowGrowthAlpha s k`. -/
theorem slowGrowthAlpha_pos (s k : ℕ) : 0 < slowGrowthAlpha s k :=
  lt_of_lt_of_le (by norm_num) (two_le_slowGrowthAlpha s k)
/-- Step monotonicity `slowGrowthAlpha s k ≤ slowGrowthAlpha s (k + 1)`. -/
theorem slowGrowthAlpha_le_succ (s k : ℕ) : slowGrowthAlpha s k ≤ slowGrowthAlpha s (k + 1) := by
  match k with
  | 0 | 1 => simp
  | m + 2 =>
    rw [slowGrowthAlpha_succ_three]; have ha := two_le_slowGrowthAlpha s (m + 2)
    have h1 : (1 : ℝ) ≤ ((s : ℝ) + 1) ^ 4 :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) s])
    have hp := le_self_pow₀ (by nlinarith : 1 ≤ 3 * (slowGrowthAlpha s (m + 2)) ^ 2)
      (by positivity : (m + 3) ^ 2 ≠ 0)
    nlinarith [show slowGrowthAlpha s (m + 2) ≤ 32 * ((s : ℝ) + 1) ^ 4 *
      (3 * (slowGrowthAlpha s (m + 2)) ^ 2) ^ ((m + 3) ^ 2) by nlinarith]
/-- Monotonicity of `slowGrowthAlpha s` in `k`. -/
theorem slowGrowthAlpha_mono (s : ℕ) : Monotone (slowGrowthAlpha s) :=
  monotone_nat_of_le_succ (slowGrowthAlpha_le_succ s)
/-- Monotonicity of `slowGrowthAlpha s k` in `s`. -/
theorem slowGrowthAlpha_mono_left {s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) (k : ℕ) :
    slowGrowthAlpha s₁ k ≤ slowGrowthAlpha s₂ k := by
  match k with
  | 0 | 1 | 2 => simp
  | m + 3 =>
    rw [slowGrowthAlpha_succ_three, slowGrowthAlpha_succ_three]
    have ih := slowGrowthAlpha_mono_left hs (m + 2)
    have : (s₁ : ℝ) + 1 ≤ (s₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hs 1
    have : 0 ≤ (s₁ : ℝ) + 1 := by positivity
    have : 0 ≤ slowGrowthAlpha s₁ (m + 2) := (slowGrowthAlpha_pos s₁ (m + 2)).le; gcongr
/-- Explicit square-root formula for `slowGrowthAlpha s k` when `3 ≤ k`. -/
theorem sqrt_slowGrowthAlpha_eq {s k : ℕ} (hk : 3 ≤ k) : Real.sqrt (slowGrowthAlpha s k) =
    32 * ((s : ℝ) + 1) ^ 4 * (3 * (slowGrowthAlpha s (k - 1)) ^ 2) ^ (k ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [slowGrowthAlpha_succ_three, show m + 3 - 1 = m + 2 by omega]
  exact Real.sqrt_sq (by have := (slowGrowthAlpha_pos s (m + 2)).le; positivity)
/-- Explicit mass-separation threshold $\kappa(s) = 16 (s + 1)^4 (3 \alpha(s, s)^2)^{s^2}$. -/
def slowGrowthKappa (s : ℕ) : ℝ :=
  16 * ((s : ℝ) + 1) ^ 4 * (3 * (slowGrowthAlpha s s) ^ 2) ^ (s ^ 2)
/-- Definitional unfolding of `slowGrowthKappa`. -/
theorem slowGrowthKappa_def (s : ℕ) : slowGrowthKappa s =
    16 * ((s : ℝ) + 1) ^ 4 * (3 * (slowGrowthAlpha s s) ^ 2) ^ (s ^ 2) := by rfl
/-- Evaluation formula for `slowGrowthKappa`. -/
@[simp, grind =] theorem slowGrowthKappa_apply (s : ℕ) : slowGrowthKappa s =
    16 * ((s : ℝ) + 1) ^ 4 * (3 * (slowGrowthAlpha s s) ^ 2) ^ (s ^ 2) := by rfl
/-- `slowGrowthKappa` is monotone in `s`. -/
theorem slowGrowthKappa_mono : Monotone slowGrowthKappa := fun s₁ s₂ hs ↦ by
  rw [slowGrowthKappa_apply, slowGrowthKappa_apply]
  have hs' : (s₁ : ℝ) + 1 ≤ (s₂ : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hs 1
  have hα := (slowGrowthAlpha_mono_left hs s₁).trans (slowGrowthAlpha_mono s₂ hs)
  have hb1 : (1 : ℝ) ≤ 3 * (slowGrowthAlpha s₁ s₁) ^ 2 := by
    have := two_le_slowGrowthAlpha s₁ s₁; nlinarith
  have hbl : 3 * (slowGrowthAlpha s₁ s₁) ^ 2 ≤ 3 * (slowGrowthAlpha s₂ s₂) ^ 2 := by
    have := (slowGrowthAlpha_pos s₁ s₁).le; gcongr
  have hpow := (pow_le_pow_left₀ (by positivity) hbl (s₁ ^ 2)).trans
    (pow_le_pow_right₀ (hb1.trans hbl) (Nat.pow_le_pow_left hs 2))
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs' 4)
    (by norm_num)) hpow (by positivity) (by positivity)
/-- `4 * (s : ℝ) ^ 4 < slowGrowthKappa s` for all `s`. -/
theorem four_mul_pow_four_lt_slowGrowthKappa (s : ℕ) : 4 * (s : ℝ) ^ 4 < slowGrowthKappa s := by
  rw [slowGrowthKappa_apply]; have h1 : (1 : ℝ) ≤ (3 * (slowGrowthAlpha s s) ^ 2) ^ (s ^ 2) :=
    one_le_pow₀ (by have := two_le_slowGrowthAlpha s s; nlinarith)
  have hs4 : (s : ℝ) ^ 4 < ((s : ℝ) + 1) ^ 4 :=
    pow_lt_pow_left₀ (lt_add_one _) (Nat.cast_nonneg s) (by norm_num)
  have : 4 * (s : ℝ) ^ 4 < 16 * ((s : ℝ) + 1) ^ 4 := by
    have := pow_nonneg (Nat.cast_nonneg (α := ℝ) s) 4; linarith
  exact this.trans_le (le_mul_of_one_le_right (by positivity) h1)
/-- `(s : ℝ) < slowGrowthKappa s` for all `s`. -/
theorem cast_lt_slowGrowthKappa (s : ℕ) : (s : ℝ) < slowGrowthKappa s := by
  have h4 := four_mul_pow_four_lt_slowGrowthKappa s; rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [slowGrowthKappa_apply]; norm_num
  · have := le_self_pow₀ (by exact_mod_cast hs : (1 : ℝ) ≤ s) (by omega : 4 ≠ 0); nlinarith
/-- Explicit `m ↦ -m`-symmetric positive lower bound on `|subclusterMassWeightSum m sub|`. -/
def minSubclusterWeightBound {n : ℕ} (m : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  if h : ∃ i ∈ S, m i ≠ 0 then (Finset.inf' (S.filter (fun i ↦ m i ≠ 0))
    (by obtain ⟨i, hiS, hmi⟩ := h; exact ⟨i, Finset.mem_filter.mpr ⟨hiS, hmi⟩⟩)
    (fun i ↦ |m i|)) ^ 2 / (16 * ((S.card : ℝ) + 1) ^ 4) else 1
/-- Definitional unfolding of `minSubclusterWeightBound`. -/
theorem minSubclusterWeightBound_def {n : ℕ} (m : Fin n → ℝ) (S : Finset (Fin n)) :
    minSubclusterWeightBound m S = if h : ∃ i ∈ S, m i ≠ 0 then
      (Finset.inf' (S.filter (fun i ↦ m i ≠ 0))
        (by obtain ⟨i, hiS, hmi⟩ := h; exact ⟨i, Finset.mem_filter.mpr ⟨hiS, hmi⟩⟩)
        (fun i ↦ |m i|)) ^ 2 / (16 * ((S.card : ℝ) + 1) ^ 4) else 1 := by rfl
/-- Mass-negation invariance of `minSubclusterWeightBound`. -/
@[simp, grind =] theorem minSubclusterWeightBound_neg {n : ℕ} (m : Fin n → ℝ)
    (S : Finset (Fin n)) : minSubclusterWeightBound (-m) S = minSubclusterWeightBound m S := by
  have hex : (∃ i ∈ S, (-m) i ≠ 0) ↔ (∃ i ∈ S, m i ≠ 0) := by simp
  by_cases h : ∃ i ∈ S, m i ≠ 0
  · rw [minSubclusterWeightBound_def, minSubclusterWeightBound_def,
      dite_eq_left_of_eq_true (eq_true (hex.mpr h)), dite_eq_left_of_eq_true (eq_true h)]
    have hfilt : S.filter (fun i ↦ (-m) i ≠ 0) = S.filter (fun i ↦ m i ≠ 0) := by ext i; simp
    congr 2; refine le_antisymm (Finset.le_inf' _ _ fun i hi ↦
      (Finset.inf'_le (fun j ↦ |(-m) j|) (hfilt.symm ▸ hi)).trans_eq (abs_neg _))
      (Finset.le_inf' _ _ fun i hi ↦
        (Finset.inf'_le (fun j ↦ |m j|) (hfilt ▸ hi)).trans_eq (abs_neg _).symm)
  · rw [minSubclusterWeightBound_def, minSubclusterWeightBound_def,
      dite_eq_right_of_eq_false (eq_false fun h' ↦ h (hex.mp h')),
      dite_eq_right_of_eq_false (eq_false h)]
/-- Positivity `0 < minSubclusterWeightBound m S`. -/
theorem minSubclusterWeightBound_pos {n : ℕ} (m : Fin n → ℝ) (S : Finset (Fin n)) :
    0 < minSubclusterWeightBound m S := by
  dsimp [minSubclusterWeightBound]; split_ifs with h
  · have : 0 < Finset.inf' (S.filter (fun i ↦ m i ≠ 0))
        (by obtain ⟨i, hiS, hmi⟩ := h; exact ⟨i, Finset.mem_filter.mpr ⟨hiS, hmi⟩⟩)
        (fun i ↦ |m i|) := by
      rw [Finset.lt_inf'_iff]; exact fun _ hi ↦ abs_pos.mpr (Finset.mem_filter.mp hi).2
    positivity
  · exact zero_lt_one
/-- Lower bound `minSubclusterWeightBound m S ≤ |subclusterMassWeightSum m sub|` (`2 ≤ k`). -/
theorem minSubclusterWeightBound_le_abs_weightSum {n k : ℕ} {κ : ℝ} {m : Fin n → ℝ}
    {S : Finset (Fin n)} {sub : Fin k → Finset (Fin n)}
    (hκ : slowGrowthKappa S.card ≤ κ) (hm : SubsetOrderMassCondition κ m S) (hk : 2 ≤ k)
    (hpart : IsSubclusterPartition S sub) :
    minSubclusterWeightBound m S ≤ |subclusterMassWeightSum m sub| ∧
      subclusterMassWeightSum m sub ≠ 0 := by
  have hκ_s := (cast_lt_slowGrowthKappa S.card).trans_le hκ
  have hκ_4 := (four_mul_pow_four_lt_slowGrowthKappa S.card).trans_le hκ
  have hκ_pos : 0 < κ := (Nat.cast_nonneg S.card).trans_lt hκ_s; have hk_le := hpart.card_le
  have hS_pos : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  obtain ⟨c₁, c₂, P, hc₁₂, hP_pos, hpair_up, _, hD_abs, _, _⟩ :=
    hm.clusterPair_domination hκ_s hk hpart.nonempty (fun _ _ h ↦ hpart.disjoint h) hpart.subset
  have hS_div_κ : (S.card : ℝ) / κ ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hκ_pos zero_lt_four]
    have := le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ S.card) : (1 : ℝ) ≤ S.card)
      (by omega : 4 ≠ 0); linarith
  have hk2s2 : (k : ℝ) ^ 2 * (S.card : ℝ) ^ 2 / κ ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hκ_pos zero_lt_four]; have hk2 : (k : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast hk_le) 2
    have := mul_le_mul_of_nonneg_right hk2 (sq_nonneg (S.card : ℝ))
    linarith [show (S.card : ℝ) ^ 2 * (S.card : ℝ) ^ 2 = (S.card : ℝ) ^ 4 by ring]
  have hD_ge : (1 / 4 : ℝ) * P ≤ |subclusterMassWeightSum m sub| :=
    (mul_le_mul_of_nonneg_right (by nlinarith : (1 / 4 : ℝ) ≤
      (1 - (S.card : ℝ) / κ) ^ 2 - (k : ℝ) ^ 2 * (S.card : ℝ) ^ 2 / κ) hP_pos.le).trans hD_abs
  have hm_ne : ∀ a ∈ S, m a ≠ 0 := fun a ha ↦ by
    simpa [subsetMass_apply] using hm.subsetMass_ne_zero hκ_s
      (Finset.singleton_subset_iff.mpr ha) (Finset.singleton_nonempty a)
  have hex : ∃ i ∈ S, m i ≠ 0 := by
    obtain ⟨a, ha⟩ := hpart.nonempty c₁
    exact ⟨a, hpart.subset c₁ ha, hm_ne a (hpart.subset c₁ ha)⟩
  let mmin : ℝ := Finset.inf' (S.filter (fun i ↦ m i ≠ 0))
    (by obtain ⟨i, hiS, hmi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨hiS, hmi⟩⟩) (fun i ↦ |m i|)
  have hmmin_pos : 0 < mmin := by
    rw [Finset.lt_inf'_iff]; exact fun _ hi ↦ abs_pos.mpr (Finset.mem_filter.mp hi).2
  have hhalf : (1 / 2 : ℝ) ≤ 1 - (S.card : ℝ) / κ := by linarith
  have hΩ_ge : ∀ c : Fin k, (1 / 2 : ℝ) * mmin / (S.card : ℝ) ≤ |subsetMass m (sub c)| :=
    fun c ↦ by
      obtain ⟨a, ha⟩ := hpart.nonempty c; have hsum_ge : mmin ≤ ∑ j ∈ sub c, |m j| :=
        (Finset.inf'_le _ (Finset.mem_filter.mpr
          ⟨hpart.subset c ha, hm_ne a (hpart.subset c ha)⟩)).trans
          (Finset.single_le_sum (f := fun j ↦ |m j|) (fun _ _ ↦ abs_nonneg _) ha)
      have hlow := (le_div_iff₀ (hmmin_pos.trans_le hsum_ge)).mp
        (hm.abs_subsetMass_div_sum_abs_ge hκ_s (hpart.subset c) (hpart.nonempty c))
      have h1 : (1 / 2 : ℝ) / S.card * mmin ≤ |subsetMass m (sub c)| :=
        (mul_le_mul (div_le_div_of_nonneg_right hhalf hS_pos.le) hsum_ge hmmin_pos.le
          (div_nonneg (by linarith) hS_pos.le)).trans hlow
      linarith [show (1 / 2 : ℝ) * mmin / S.card = (1 / 2 : ℝ) / S.card * mmin by ring]
  have hP_ge : mmin ^ 2 / (4 * (S.card : ℝ) ^ 4) ≤ P := by
    have h1 := mul_le_mul (hΩ_ge c₁) (hΩ_ge c₂) (by positivity) (abs_nonneg _)
    rw [← abs_mul] at h1; have h2 : mmin ^ 2 / (4 * (S.card : ℝ) ^ 2) ≤ (S.card : ℝ) ^ 2 * P :=
      (show mmin ^ 2 / (4 * (S.card : ℝ) ^ 2) = ((1 / 2 : ℝ) * mmin / (S.card : ℝ)) *
        ((1 / 2 : ℝ) * mmin / (S.card : ℝ)) by ring).trans_le (h1.trans (hpair_up c₁ c₂ hc₁₂))
    rw [div_le_iff₀ (by positivity)]; have h3 := (div_le_iff₀ (by positivity)).mp h2
    linarith [show (S.card : ℝ) ^ 2 * P * (4 * (S.card : ℝ) ^ 2) =
      P * (4 * (S.card : ℝ) ^ 4) by ring]
  have hbound : minSubclusterWeightBound m S ≤ |subclusterMassWeightSum m sub| := by
    rw [minSubclusterWeightBound_def, dite_eq_left_of_eq_true (eq_true hex)]
    have hS4 : (S.card : ℝ) ^ 4 ≤ ((S.card : ℝ) + 1) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 4
    have hle := div_le_div_of_nonneg_left (sq_nonneg mmin)
      (by positivity : 0 < 16 * (S.card : ℝ) ^ 4)
      (by linarith : 16 * (S.card : ℝ) ^ 4 ≤ 16 * ((S.card : ℝ) + 1) ^ 4)
    exact hle.trans (((show mmin ^ 2 / (16 * (S.card : ℝ) ^ 4) =
      (1 / 4 : ℝ) * (mmin ^ 2 / (4 * (S.card : ℝ) ^ 4)) by ring).trans_le
      (mul_le_mul_of_nonneg_left hP_ge (by norm_num))).trans hD_ge)
  exact ⟨hbound, abs_pos.mp ((minSubclusterWeightBound_pos m S).trans_le hbound)⟩
/-- Explicit `m ↦ -m`-symmetric `T` threshold for Claim 13 (`claim13Threshold m S ε`). -/
def claim13Threshold {n : ℕ} (m : Fin n → ℝ) (S : Finset (Fin n)) (ε : ℝ) : ℝ :=
  Real.exp (4 * ((S.card : ℝ) + 1) ^ 4 *
    (3 * (slowGrowthAlpha S.card S.card) ^ 2) ^ (S.card ^ 2) *
    subclusterEnergyApproxConst m / (minSubclusterWeightBound m S * ε)) + 2
/-- Definitional unfolding of `claim13Threshold`. -/
theorem claim13Threshold_def {n : ℕ} (m : Fin n → ℝ) (S : Finset (Fin n)) (ε : ℝ) :
    claim13Threshold m S ε = Real.exp (4 * ((S.card : ℝ) + 1) ^ 4 *
      (3 * (slowGrowthAlpha S.card S.card) ^ 2) ^ (S.card ^ 2) *
      subclusterEnergyApproxConst m / (minSubclusterWeightBound m S * ε)) + 2 := by rfl
/-- Mass-negation invariance `claim13Threshold (-m) S ε = claim13Threshold m S ε`. -/
@[simp, grind =] theorem claim13Threshold_neg {n : ℕ} (m : Fin n → ℝ) (S : Finset (Fin n))
    (ε : ℝ) : claim13Threshold (-m) S ε = claim13Threshold m S ε := by
  simp only [claim13Threshold, subclusterEnergyApproxConst_neg, minSubclusterWeightBound_neg]
/-- `1 < claim13Threshold m S ε`. -/
theorem one_lt_claim13Threshold {n : ℕ} (m : Fin n → ℝ) (S : Finset (Fin n)) (ε : ℝ) :
    1 < claim13Threshold m S ε := by
  rw [claim13Threshold_def]; linarith [Real.exp_pos (4 * ((S.card : ℝ) + 1) ^ 4 *
    (3 * (slowGrowthAlpha S.card S.card) ^ 2) ^ (S.card ^ 2) *
    subclusterEnergyApproxConst m / (minSubclusterWeightBound m S * ε))]
private lemma claim13_err_le {n : ℕ} {m : Fin n → ℝ} {S : Finset (Fin n)} {ε T R D : ℝ}
    (hε : 0 < ε) (hT : claim13Threshold m S ε ≤ T) (hR_pos : 0 < R)
    (hR_le : R ≤ (3 * (slowGrowthAlpha S.card S.card) ^ 2) ^ (S.card ^ 2))
    (hD_min : minSubclusterWeightBound m S ≤ |D|) :
    subclusterEnergyApproxConst m / (|D| * Real.log T) ≤
      ε / (4 * ((S.card : ℝ) + 1) ^ 4 * R) := by
  have hlogT_pos := Real.log_pos ((one_lt_claim13Threshold m S ε).trans_le hT)
  have hexp_lt : Real.exp (4 * ((S.card : ℝ) + 1) ^ 4 *
      (3 * (slowGrowthAlpha S.card S.card) ^ 2) ^ (S.card ^ 2) *
      subclusterEnergyApproxConst m / (minSubclusterWeightBound m S * ε)) < T := by
    rw [claim13Threshold_def] at hT; linarith
  have hlogT_geR : 4 * ((S.card : ℝ) + 1) ^ 4 * R * subclusterEnergyApproxConst m /
      (minSubclusterWeightBound m S * ε) ≤ Real.log T := by
    refine le_trans ?_ ((Real.log_le_log (Real.exp_pos _) hexp_lt.le).trans_eq' (Real.log_exp _))
    have := subclusterEnergyApproxConst_pos m; have := minSubclusterWeightBound_pos m S; gcongr
  have hmul : 4 * ((S.card : ℝ) + 1) ^ 4 * R * subclusterEnergyApproxConst m ≤
      minSubclusterWeightBound m S * ε * Real.log T := by
    rwa [div_le_iff₀ (mul_pos (minSubclusterWeightBound_pos m S) hε),
      mul_comm (Real.log T)] at hlogT_geR
  have hmulD : 4 * ((S.card : ℝ) + 1) ^ 4 * R * subclusterEnergyApproxConst m ≤
      |D| * ε * Real.log T := hmul.trans
    (by have := mul_le_mul_of_nonneg_right hD_min (mul_nonneg hε.le hlogT_pos.le); linarith)
  have hD_pos := (minSubclusterWeightBound_pos m S).trans_le hD_min
  rw [div_le_div_iff₀ (mul_pos hD_pos hlogT_pos) (by positivity)]; linarith
private lemma claim13_core {k s : ℕ} {κ ε R αSqrt err : ℝ}
    {Ω : Fin k → ℝ} {p : Fin k → Fin k → ℝ} {avg : ℝ} {i₀ j₀ c₁ c₂ : Fin k} {P : ℝ}
    (hk_le : k ≤ s) (hε : 0 < ε) (hR_ge1 : 1 ≤ R) (hαSqrt : αSqrt = 32 * ((s : ℝ) + 1) ^ 4 * R)
    (hκ_ge_R : 16 * ((s : ℝ) + 1) ^ 4 * R ≤ κ) (herr_le : err ≤ ε / (4 * ((s : ℝ) + 1) ^ 4 * R))
    (hdist_ge : ∀ μ ν : Fin k, μ ≠ ν → ε ≤ p μ ν)
    (hp_ratio : ∀ μ ν a b : Fin k, μ ≠ ν → a ≠ b → p μ ν < R * p a b)
    (hij₀ : i₀ ≠ j₀) (hP_pos : 0 < P) (hΩ_ne : ∀ c : Fin k, Ω c ≠ 0)
    (hpair_up : ∀ i j : Fin k, i ≠ j → |Ω i * Ω j| ≤ (s : ℝ) ^ 2 * P)
    (hopp_pair : ∀ i j : Fin k, i ≠ j →
      (Ω i * Ω j) * (Ω c₁ * Ω c₂) < 0 → |Ω i * Ω j| ≤ ((s : ℝ) ^ 2 / κ) * P)
    (hD_pos_case : 0 < Ω c₁ * Ω c₂ → ((1 - (s : ℝ) / κ) ^ 2 - (k : ℝ) ^ 2 * (s : ℝ) ^ 2 / κ) * P ≤
      ∑ i : Fin k, ∑ j : Fin k, if i < j then Ω i * Ω j else 0)
    (hD_neg_case : Ω c₁ * Ω c₂ < 0 → ((1 - (s : ℝ) / κ) ^ 2 - (k : ℝ) ^ 2 * (s : ℝ) ^ 2 / κ) * P ≤
      -(∑ i : Fin k, ∑ j : Fin k, if i < j then Ω i * Ω j else 0))
    (havg : |avg - (∑ i : Fin k, ∑ j : Fin k, if i < j then Ω i * Ω j * p i j else 0) /
      (∑ i : Fin k, ∑ j : Fin k, if i < j then Ω i * Ω j else 0)| ≤ err)
    (hclaim : αSqrt / 2 ≤ avg / p i₀ j₀ ∨ avg / p i₀ j₀ ≤ 2 / αSqrt) : False := by
  let D : ℝ := ∑ i : Fin k, ∑ j : Fin k, if i < j then Ω i * Ω j else 0
  let W : ℝ := ∑ μ : Fin k, ∑ ν : Fin k, if μ < ν then Ω μ * Ω ν * p μ ν else 0
  have hR_pos := zero_lt_one.trans_le hR_ge1
  have hκ_pos : 0 < κ := (by positivity : 0 < 16 * ((s : ℝ) + 1) ^ 4 * R).trans_le hκ_ge_R
  have hs1 : (1 : ℝ) ≤ ((s : ℝ) + 1) ^ 4 :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) s])
  have h1R : (1 : ℝ) ≤ ((s : ℝ) + 1) ^ 4 * R := by
    simpa using mul_le_mul hs1 hR_ge1 zero_le_one (by positivity)
  have hks4 : (k : ℝ) ^ 2 * (s : ℝ) ^ 2 ≤ ((s : ℝ) + 1) ^ 4 := by
    have hk2 := pow_le_pow_left₀ (Nat.cast_nonneg k)
      (by exact_mod_cast hk_le.trans (Nat.le_succ s) : (k : ℝ) ≤ (s : ℝ) + 1) 2
    have hs2 := pow_le_pow_left₀ (Nat.cast_nonneg s) (by linarith : (s : ℝ) ≤ (s : ℝ) + 1) 2
    exact (mul_le_mul hk2 hs2 (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have hs_div_κ : (s : ℝ) / κ ≤ 1 / 16 := by
    rw [div_le_div_iff₀ hκ_pos (by norm_num : (0 : ℝ) < 16)]
    have hs_le4 := le_trans (by linarith : (s : ℝ) ≤ (s : ℝ) + 1)
      (le_self_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) s]) (by norm_num : 4 ≠ 0))
    have := mul_le_mul_of_nonneg_left hR_ge1 (by positivity : 0 ≤ 16 * ((s : ℝ) + 1) ^ 4)
    linarith
  have hk2s2_κ : (k : ℝ) ^ 2 * (s : ℝ) ^ 2 / κ ≤ 1 / 16 := by
    rw [div_le_div_iff₀ hκ_pos (by norm_num : (0 : ℝ) < 16)]
    have := mul_le_mul_of_nonneg_left hR_ge1 (by positivity : 0 ≤ 16 * ((s : ℝ) + 1) ^ 4)
    linarith
  have hcoeff_D : (1 / 2 : ℝ) ≤ (1 - (s : ℝ) / κ) ^ 2 - (k : ℝ) ^ 2 * (s : ℝ) ^ 2 / κ := by
    nlinarith
  let sgnP : ℝ := if 0 < Ω c₁ * Ω c₂ then 1 else -1
  have hsgnP_sq : sgnP ^ 2 = 1 := by dsimp [sgnP]; split_ifs <;> norm_num
  have hsgnP_abs : |sgnP| = 1 := by dsimp [sgnP]; split_ifs <;> norm_num
  have hΩc_ne := mul_ne_zero (hΩ_ne c₁) (hΩ_ne c₂)
  have hsgnP_pos : 0 < sgnP * (Ω c₁ * Ω c₂) := by
    dsimp [sgnP]; split_ifs with h
    · simpa using h
    · linarith [lt_of_le_of_ne (not_lt.mp h) hΩc_ne]
  have hD_ge_half : (1 / 2 : ℝ) * P ≤ sgnP * D := by
    refine (mul_le_mul_of_nonneg_right hcoeff_D hP_pos.le).trans ?_; dsimp [sgnP]
    split_ifs with h <;> [simpa using hD_pos_case h;
      simpa using hD_neg_case (lt_of_le_of_ne (not_lt.mp h) hΩc_ne)]
  have hsgnP_D : sgnP * D = |D| := by
    rw [← abs_of_pos ((by positivity : (0 : ℝ) < 1 / 2 * P).trans_le hD_ge_half), abs_mul,
      hsgnP_abs, one_mul]
  have hD_abs_ge : (1 / 2 : ℝ) * P ≤ |D| := hsgnP_D ▸ hD_ge_half
  have hD_ne : D ≠ 0 := abs_pos.mp ((by positivity : (0 : ℝ) < 1 / 2 * P).trans_le hD_abs_ge)
  have hp_pos : ∀ μ ν : Fin k, μ ≠ ν → 0 < p μ ν := fun μ ν h ↦ hε.trans_le (hdist_ge μ ν h)
  have hp0 := hp_pos i₀ j₀ hij₀; have hupper : avg < (αSqrt / 2) * p i₀ j₀ := by
    have hW_le : |W| ≤ (k : ℝ) ^ 2 * (s : ℝ) ^ 2 * P * (R * p i₀ j₀) := by
      have hterm : ∀ μ ν : Fin k,
          |if μ < ν then Ω μ * Ω ν * p μ ν else 0| ≤ (s : ℝ) ^ 2 * P * (R * p i₀ j₀) := by
        intro μ ν; split_ifs with h
        · rw [abs_mul, abs_of_pos (hp_pos μ ν h.ne)]; exact mul_le_mul (hpair_up μ ν h.ne)
            (hp_ratio μ ν i₀ j₀ h.ne hij₀).le (hp_pos μ ν h.ne).le (by positivity)
        · rw [abs_zero]; positivity
      exact ((Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun μ _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun ν _ ↦ hterm μ ν).trans_eq
        (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring)
    have hWD_le : W / D ≤ 2 * (k : ℝ) ^ 2 * (s : ℝ) ^ 2 * R * p i₀ j₀ := by
      have hPne := hP_pos.ne'; calc W / D ≤ |W / D| := le_abs_self _
        _ = |W| / |D| := abs_div W D
        _ ≤ ((k : ℝ) ^ 2 * (s : ℝ) ^ 2 * P * (R * p i₀ j₀)) / ((1 / 2 : ℝ) * P) :=
            div_le_div₀ (by positivity) hW_le (by positivity) hD_abs_ge
        _ = _ := by field_simp
    have herr_lt : err ≤ p i₀ j₀ := herr_le.trans (((div_le_iff₀ (by positivity)).mpr (by
      have h4 : (1 : ℝ) ≤ 4 * ((s : ℝ) + 1) ^ 4 * R := by linarith
      nlinarith [mul_le_mul_of_nonneg_left h4 hε.le])).trans (hdist_ge i₀ j₀ hij₀))
    have hhat_le : avg ≤ W / D + err := by have := (abs_sub_le_iff.mp havg).1; linarith
    have hcoeff_lt : 2 * (k : ℝ) ^ 2 * (s : ℝ) ^ 2 * R + 1 < 16 * ((s : ℝ) + 1) ^ 4 * R := by
      have := mul_le_mul_of_nonneg_right hks4 hR_pos.le; linarith
    rw [hαSqrt, show 32 * ((s : ℝ) + 1) ^ 4 * R / 2 = 16 * ((s : ℝ) + 1) ^ 4 * R by ring]
    exact (show avg ≤ (2 * (k : ℝ) ^ 2 * (s : ℝ) ^ 2 * R + 1) * p i₀ j₀ by linarith).trans_lt
      (mul_lt_mul_of_pos_right hcoeff_lt hp0)
  have hlower : (2 / αSqrt) * p i₀ j₀ < avg := by
    obtain ⟨q₀, hq₀_mem, hq₀_min⟩ := Finset.exists_min_image
      (Finset.univ.filter fun q : Fin k × Fin k ↦ q.1 ≠ q.2) (fun q ↦ p q.1 q.2)
      ⟨(i₀, j₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij₀⟩⟩
    have hq₀_ne : q₀.1 ≠ q₀.2 := (Finset.mem_filter.mp hq₀_mem).2
    let p_min := p q₀.1 q₀.2; have hpmin_pos := hp_pos q₀.1 q₀.2 hq₀_ne
    have hpmin_le : ∀ μ ν : Fin k, μ ≠ ν → p_min ≤ p μ ν := fun μ ν h ↦
      hq₀_min (μ, ν) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    let oppErr : ℝ := ((s : ℝ) ^ 2 / κ) * R * P * p_min
    have hoppErr_nn : 0 ≤ oppErr := by dsimp [oppErr]; positivity
    have hW_low : (sgnP * D - (k : ℝ) ^ 2 * ((s : ℝ) ^ 2 / κ) * R * P) * p_min ≤ sgnP * W := by
      have hterm : ∀ μ ν : Fin k, (if μ < ν then sgnP * (Ω μ * Ω ν) * p_min -
            (if sgnP * (Ω μ * Ω ν) < 0 then oppErr else 0) else 0) ≤
          sgnP * (if μ < ν then Ω μ * Ω ν * p μ ν else 0) := fun μ ν ↦ by
        split_ifs with hlt hneg
        · have hopp : (Ω μ * Ω ν) * (Ω c₁ * Ω c₂) < 0 := by
            have h1 := mul_neg_of_pos_of_neg hsgnP_pos hneg
            rwa [show (sgnP * (Ω c₁ * Ω c₂)) * (sgnP * (Ω μ * Ω ν)) =
              sgnP ^ 2 * ((Ω μ * Ω ν) * (Ω c₁ * Ω c₂)) by ring, hsgnP_sq, one_mul] at h1
          have habs : |Ω μ * Ω ν| = -(sgnP * (Ω μ * Ω ν)) := by
            rw [← one_mul |Ω μ * Ω ν|, ← hsgnP_abs, ← abs_mul, abs_of_neg hneg]
          have hmul1 : |Ω μ * Ω ν| * p μ ν ≤ oppErr :=
            (mul_le_mul (hopp_pair μ ν hlt.ne hopp) (hp_ratio μ ν q₀.1 q₀.2 hlt.ne hq₀_ne).le
              (hp_pos μ ν hlt.ne).le (by positivity)).trans_eq (by dsimp only [oppErr]; ring)
          have := mul_nonpos_of_nonpos_of_nonneg hneg.le hpmin_pos.le
          have hsgn_eq : sgnP * (Ω μ * Ω ν * p μ ν) = -(|Ω μ * Ω ν| * p μ ν) := by rw [habs]; ring
          linarith
        · rw [sub_zero, show sgnP * (Ω μ * Ω ν * p μ ν) = (sgnP * (Ω μ * Ω ν)) * p μ ν by ring]
          exact mul_le_mul_of_nonneg_left (hpmin_le μ ν hlt.ne) (not_lt.mp hneg)
        · rw [mul_zero]
      have hsum_le : ∑ μ : Fin k, ∑ ν : Fin k, (if μ < ν then sgnP * (Ω μ * Ω ν) * p_min -
            (if sgnP * (Ω μ * Ω ν) < 0 then oppErr else 0) else 0) ≤ sgnP * W := by
        rw [show sgnP * W = ∑ μ : Fin k, ∑ ν : Fin k,
          sgnP * (if μ < ν then Ω μ * Ω ν * p μ ν else 0) by simp only [W, Finset.mul_sum]]
        exact Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun ν _ ↦ hterm μ ν
      have hsplit : ∑ μ : Fin k, ∑ ν : Fin k, (if μ < ν then sgnP * (Ω μ * Ω ν) * p_min -
            (if sgnP * (Ω μ * Ω ν) < 0 then oppErr else 0) else 0) = sgnP * D * p_min -
          ∑ μ : Fin k, ∑ ν : Fin k,
            (if μ < ν then (if sgnP * (Ω μ * Ω ν) < 0 then oppErr else 0) else 0) := by
        have hpt : ∀ μ ν : Fin k, (if μ < ν then sgnP * (Ω μ * Ω ν) * p_min -
              (if sgnP * (Ω μ * Ω ν) < 0 then oppErr else 0) else 0) =
            sgnP * (if μ < ν then Ω μ * Ω ν else 0) * p_min -
            (if μ < ν then (if sgnP * (Ω μ * Ω ν) < 0 then oppErr else 0) else 0) :=
          fun μ ν ↦ by split_ifs <;> ring
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]; rfl
      have hneg_sum : ∑ μ : Fin k, ∑ ν : Fin k, (if μ < ν then
          (if sgnP * (Ω μ * Ω ν) < 0 then oppErr else 0) else 0) ≤ (k : ℝ) ^ 2 * oppErr := by
        calc _ ≤ ∑ _μ : Fin k, ∑ _ν : Fin k, oppErr :=
              Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ by
                split_ifs <;> first | exact le_rfl | exact hoppErr_nn
          _ = (k : ℝ) ^ 2 * oppErr := by
              simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      have : (k : ℝ) ^ 2 * oppErr = (k : ℝ) ^ 2 * ((s : ℝ) ^ 2 / κ) * R * P * p_min := by
        dsimp only [oppErr]; ring
      linarith
    have hneg_small : (k : ℝ) ^ 2 * ((s : ℝ) ^ 2 / κ) * R * P ≤ (1 / 4 : ℝ) * |D| := by
      have hfrac : (k : ℝ) ^ 2 * ((s : ℝ) ^ 2 / κ) * R ≤ 1 / 16 := by
        rw [show (k : ℝ) ^ 2 * ((s : ℝ) ^ 2 / κ) * R = ((k : ℝ) ^ 2 * (s : ℝ) ^ 2 * R) / κ by
            ring, div_le_div_iff₀ hκ_pos (by norm_num : (0 : ℝ) < 16)]
        have := mul_le_mul_of_nonneg_right hks4 hR_pos.le; linarith
      exact ((mul_le_mul_of_nonneg_right hfrac hP_pos.le).trans (by linarith)).trans
        (mul_le_mul_of_nonneg_left hD_abs_ge (by norm_num))
    have hWD_ge : (3 / 4 : ℝ) * p_min ≤ W / D := by
      have hsgnP_ne : sgnP ≠ 0 := by dsimp [sgnP]; split_ifs <;> norm_num
      rw [show W / D = (sgnP * W) / (sgnP * D) by field_simp, hsgnP_D,
        le_div_iff₀ (abs_pos.mpr hD_ne)]
      have h1 : (3 / 4 : ℝ) * |D| ≤ sgnP * D - (k : ℝ) ^ 2 * ((s : ℝ) ^ 2 / κ) * R * P := by
        rw [hsgnP_D]; linarith
      exact (show (3 / 4 : ℝ) * p_min * |D| = ((3 / 4 : ℝ) * |D|) * p_min by ring).trans_le
        ((mul_le_mul_of_nonneg_right h1 hpmin_pos.le).trans hW_low)
    have herr_small : err ≤ (1 / 4 : ℝ) * p_min := by
      have h1 : ε / (4 * ((s : ℝ) + 1) ^ 4 * R) ≤ (1 / 4 : ℝ) * ε := by
        rw [div_le_iff₀ (by positivity)]; linarith [mul_le_mul_of_nonneg_left h1R hε.le]
      exact herr_le.trans (h1.trans (by linarith [hdist_ge q₀.1 q₀.2 hq₀_ne]))
    have hhat_ge : W / D - err ≤ avg := by have := (abs_sub_le_iff.mp havg).2; linarith
    have hp0_lt : p i₀ j₀ < R * p_min := hp_ratio i₀ j₀ q₀.1 q₀.2 hij₀ hq₀_ne; rw [hαSqrt]
    have hcoeff : 2 / (32 * ((s : ℝ) + 1) ^ 4 * R) * (R * p_min) ≤ (1 / 2 : ℝ) * p_min := by
      have hRne := hR_pos.ne'; rw [show 2 / (32 * ((s : ℝ) + 1) ^ 4 * R) * (R * p_min) =
        p_min / (16 * ((s : ℝ) + 1) ^ 4) by field_simp; ring, div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_left (by linarith : 2 ≤ 16 * ((s : ℝ) + 1) ^ 4) hpmin_pos.le]
    exact (mul_lt_mul_of_pos_left hp0_lt (by positivity)).trans_le (hcoeff.trans (by linarith))
  rcases hclaim with hbig | hsmall
  · exact not_lt_of_ge ((le_div_iff₀ hp0).mp hbig) hupper
  · exact not_lt_of_ge ((div_le_iff₀ hp0).mp hsmall) hlower
/-- **Claim 13 (`\label{claim}`, `\eqref{eq:distantscales}`, Section 6, L539–544 & L556–580)**:
dichotomy yielding distant-scale pairs `(i₁, j₁)` and `(i₂, j₂)` with `i₁ < j₁`, `i₂ < j₂`. -/
theorem claim13_distant_scales {n k : ℕ} {κ T f ε : ℝ} {m : Fin n → ℝ} {x : Fin n → ℂ}
    {S : Finset (Fin n)} {sub : Fin k → Finset (Fin n)} {b : Fin k → ℝ}
    (hk : 3 ≤ k) (hκ : slowGrowthKappa S.card ≤ κ) (hm : SubsetOrderMassCondition κ m S)
    (hpart : IsSubclusterPartition S sub)
    (hsep : IsScaleSeparatedAt m T (clusterScaleConst m) x S sub b f)
    (hε : 0 < ε) (hdist_ge : ∀ μ ν : Fin k, μ ≠ ν → ε ≤ shiftedLogDist T m x (sub μ) (sub ν))
    (hT : claim13Threshold m S ε ≤ T) {i₀ j₀ : Fin k} (hij₀ : i₀ ≠ j₀)
    (hclaim : Real.sqrt (slowGrowthAlpha S.card k) / 2 ≤
        avgLogDist T m x S sub / shiftedLogDist T m x (sub i₀) (sub j₀) ∨
      avgLogDist T m x S sub / shiftedLogDist T m x (sub i₀) (sub j₀) ≤
        2 / Real.sqrt (slowGrowthAlpha S.card k)) :
    ∃ i₁ j₁ i₂ j₂ : Fin k, i₁ < j₁ ∧ i₂ < j₂ ∧
      (3 * (slowGrowthAlpha S.card (k - 1)) ^ 2) ^ (k ^ 2) ≤
        shiftedLogDist T m x (sub i₁) (sub j₁) / shiftedLogDist T m x (sub i₂) (sub j₂) := by
  by_contra hcon; push Not at hcon
  let R : ℝ := (3 * (slowGrowthAlpha S.card (k - 1)) ^ 2) ^ (k ^ 2); let s : ℕ := S.card
  have hk_le := hpart.card_le; have hT_gt1 := (one_lt_claim13Threshold m S ε).trans_le hT
  have hκ_s := (cast_lt_slowGrowthKappa s).trans_le hκ
  have hR_ge1 : 1 ≤ R := one_le_pow₀ (by have := two_le_slowGrowthAlpha s (k - 1); nlinarith)
  have hR_le_s : R ≤ (3 * (slowGrowthAlpha s s) ^ 2) ^ (s ^ 2) := by
    have hbase : 3 * (slowGrowthAlpha s (k - 1)) ^ 2 ≤ 3 * (slowGrowthAlpha s s) ^ 2 := by
      have := (slowGrowthAlpha_pos s (k - 1)).le
      have := slowGrowthAlpha_mono s (by omega : k - 1 ≤ s); gcongr
    have hbase1 : (1 : ℝ) ≤ 3 * (slowGrowthAlpha s s) ^ 2 := by
      have := two_le_slowGrowthAlpha s s; nlinarith
    exact (pow_le_pow_left₀ (by positivity) hbase (k ^ 2)).trans
      (pow_le_pow_right₀ hbase1 (Nat.pow_le_pow_left hk_le 2))
  let p : Fin k → Fin k → ℝ := fun μ ν ↦ shiftedLogDist T m x (sub μ) (sub ν)
  have hp_ratio : ∀ μ ν a b : Fin k, μ ≠ ν → a ≠ b → p μ ν < R * p a b := fun μ ν a b hμν hab ↦ by
    have hp_ord : ∀ u v : Fin k, u ≠ v →
        shiftedLogDist T m x (sub (min u v)) (sub (max u v)) = p u v := fun u v huv ↦ by
      rcases lt_or_gt_of_ne huv with h | h <;>
        simp only [p, min_eq_left, min_eq_right, max_eq_left, max_eq_right, h.le,
          shiftedLogDist_comm]
    have hlt :=
      hcon (min μ ν) (max μ ν) (min a b) (max a b) (min_lt_max.mpr hμν) (min_lt_max.mpr hab)
    rw [hp_ord μ ν hμν, hp_ord a b hab] at hlt
    exact (div_lt_iff₀ (hε.trans_le (hdist_ge a b hab))).mp hlt
  obtain ⟨hD_min, hD_ne⟩ := minSubclusterWeightBound_le_abs_weightSum hκ hm (by omega) hpart
  obtain ⟨c₁, c₂, P, _, hP_pos, hpair_up, hopp_pair, _, hD_pos_case, hD_neg_case⟩ :=
    hm.clusterPair_domination hκ_s (by omega) hpart.nonempty
      (fun _ _ h ↦ hpart.disjoint h) hpart.subset
  have hκ_ge_R : 16 * ((s : ℝ) + 1) ^ 4 * R ≤ κ :=
    (show 16 * ((s : ℝ) + 1) ^ 4 * R ≤ slowGrowthKappa s by
      rw [slowGrowthKappa_apply]; gcongr).trans hκ
  exact claim13_core hk_le hε hR_ge1 (sqrt_slowGrowthAlpha_eq hk) hκ_ge_R
    (claim13_err_le hε hT (zero_lt_one.trans_le hR_ge1) hR_le_s hD_min) hdist_ge
    hp_ratio hij₀ hP_pos (fun c ↦ hm.subsetMass_ne_zero hκ_s (hpart.subset c) (hpart.nonempty c))
    hpair_up hopp_pair hD_pos_case hD_neg_case
    (avgLogDist_approx hT_gt1 hκ_s hm hpart hsep hD_ne) hclaim

end ClaimThirteen

end Papers.arxiv_2402_07316

end
