module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa D. Nguyen, Anwesh Ray, "Counting
   rational maps on $\mathbb{P}^1$ with prescribed local conditions", arXiv:2408.15648 (v5,
   arXiv:2408.15648v5), https://arxiv.org/abs/2408.15648,
   DOI: https://doi.org/10.1007/s40993-026-00703-8. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15648.BoxSchanuel

/-!
# Local Admissibility Conditions and Euler-Product Global Densities

Formalizes projective and affine tail complement unions `𝒮'_{>Z}` and `S'_{>Z}`, local admissibility
conditions for height density, box density, and `i`-th weak box density, and the local-to-global
product formula `δ(𝒮) = ∏_p π(𝒮_p)` and `δ*(S) = ∏_p π(S_p)` for intersections of sets defined by
local conditions modulo prime powers under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_15648.projTailComplUnion`,
  `Papers.arxiv_2408_15648.affineTailComplUnion`: tail complement unions `𝒮'_{>Z}` and `S'_{>Z}`.
* `Papers.arxiv_2408_15648.IsHeightAdmissible`,
  `Papers.arxiv_2408_15648.IsAffineHeightAdmissible`,
  `Papers.arxiv_2408_15648.IsBoxAdmissible`, `Papers.arxiv_2408_15648.IsAffineBoxAdmissible`,
  `Papers.arxiv_2408_15648.IsWeakBoxAdmissible`,
  `Papers.arxiv_2408_15648.IsAffineWeakBoxAdmissible`: projective and affine admissibility
  conditions.
* `Papers.arxiv_2408_15648.hasHeightDensity_and_hasAffineHeightDensity_of_admissible`,
  `Papers.arxiv_2408_15648.hasBoxDensity_and_hasAffineBoxDensity_of_admissible`,
  `Papers.arxiv_2408_15648.hasWeakBoxDensity_and_hasAffineWeakBoxDensity_of_admissible`:
  Euler-product global density theorems under either projective or affine admissibility.

## Source correspondence

* `arXiv:2408.15648v5`, Section 3.2 (`v5_Submitted.tex:572-650`).

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2408_15648

open Filter
open scoped Topology

/-! ### 1. Tail complement unions and admissibility predicates -/

/-- Projective tail complement union `𝒮'_{>Z} = ⋃_{p > Z} 𝒮_pᶜ` (`v5_Submitted.tex:580-582`). -/
def projTailComplUnion (d : ℕ) (Sp : ℕ → Set (ProjCoeffSpace d)) (Z : ℝ) :
    Set (ProjCoeffSpace d) :=
  ⋃ p ∈ {p : ℕ | p.Prime ∧ Z < (p : ℝ)}, (Sp p)ᶜ

theorem projTailComplUnion_def (d : ℕ) (Sp : ℕ → Set (ProjCoeffSpace d)) (Z : ℝ) :
    projTailComplUnion d Sp Z = ⋃ p ∈ {p : ℕ | p.Prime ∧ Z < (p : ℝ)}, (Sp p)ᶜ :=
  rfl

@[simp]
theorem mem_projTailComplUnion_iff {d : ℕ} {Sp : ℕ → Set (ProjCoeffSpace d)} {Z : ℝ}
    {P : ProjCoeffSpace d} :
    P ∈ projTailComplUnion d Sp Z ↔ ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧ P ∉ Sp p := by
  simp [projTailComplUnion, and_assoc]

/-- Affine tail complement union `S'_{>Z} = ⋃_{p > Z} S_pᶜ` (`v5_Submitted.tex:580-582`). -/
def affineTailComplUnion (d : ℕ) (Sp : ℕ → Set (ProjCoeffSpace d)) (Z : ℝ) :
    Set (Fin (2 * d + 2) → ℤ) :=
  ⋃ p ∈ {p : ℕ | p.Prime ∧ Z < (p : ℝ)}, (affineLiftingAt d p (Sp p))ᶜ

theorem affineTailComplUnion_def (d : ℕ) (Sp : ℕ → Set (ProjCoeffSpace d)) (Z : ℝ) :
    affineTailComplUnion d Sp Z =
      ⋃ p ∈ {p : ℕ | p.Prime ∧ Z < (p : ℝ)}, (affineLiftingAt d p (Sp p))ᶜ :=
  rfl

@[simp]
theorem mem_affineTailComplUnion_iff {d : ℕ} {Sp : ℕ → Set (ProjCoeffSpace d)} {Z : ℝ}
    {Q : Fin (2 * d + 2) → ℤ} :
    Q ∈ affineTailComplUnion d Sp Z ↔
      ∃ p : ℕ, p.Prime ∧ Z < (p : ℝ) ∧ Q ∉ affineLiftingAt d p (Sp p) := by
  simp only [affineTailComplUnion, Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_compl_iff,
    exists_prop, and_assoc]

/-- Projective height-density admissibility `lim_{Z → ∞} d̄(𝒮'_{>Z}) = 0`
(`v5_Submitted.tex:584-590`). -/
def IsHeightAdmissible (d : ℕ) (Sp : ℕ → Set (ProjCoeffSpace d)) : Prop :=
  Tendsto (fun Z : ℝ ↦ upperHeightDensity d (projTailComplUnion d Sp Z)) Filter.atTop (𝓝 0)

theorem isHeightAdmissible_def (d : ℕ) (Sp : ℕ → Set (ProjCoeffSpace d)) :
    IsHeightAdmissible d Sp =
      Tendsto (fun Z : ℝ ↦ upperHeightDensity d (projTailComplUnion d Sp Z)) Filter.atTop (𝓝 0) :=
  rfl

/-- Affine height-density admissibility `lim_{Z → ∞} d̄*(S'_{>Z}) = 0`
(`v5_Submitted.tex:584-590`). -/
def IsAffineHeightAdmissible (d : ℕ) (Sp : ℕ → Set (ProjCoeffSpace d)) : Prop :=
  Tendsto (fun Z : ℝ ↦ upperAffineHeightDensity d (affineTailComplUnion d Sp Z))
    Filter.atTop (𝓝 0)

theorem isAffineHeightAdmissible_def (d : ℕ) (Sp : ℕ → Set (ProjCoeffSpace d)) :
    IsAffineHeightAdmissible d Sp =
      Tendsto (fun Z : ℝ ↦ upperAffineHeightDensity d (affineTailComplUnion d Sp Z))
        Filter.atTop (𝓝 0) :=
  rfl

/-- Projective box-density admissibility `lim_{Z → ∞} μ̄(𝒮'_{>Z}) = 0`
(`v5_Submitted.tex:584-590`). -/
def IsBoxAdmissible (d : ℕ) (Sp : ℕ → Set (ProjCoeffSpace d)) : Prop :=
  Tendsto (fun Z : ℝ ↦ upperBoxDensity d (projTailComplUnion d Sp Z)) Filter.atTop (𝓝 0)

theorem isBoxAdmissible_def (d : ℕ) (Sp : ℕ → Set (ProjCoeffSpace d)) :
    IsBoxAdmissible d Sp =
      Tendsto (fun Z : ℝ ↦ upperBoxDensity d (projTailComplUnion d Sp Z)) Filter.atTop (𝓝 0) :=
  rfl

/-- Affine box-density admissibility `lim_{Z → ∞} μ̄*(S'_{>Z}) = 0`
(`v5_Submitted.tex:584-590`). -/
def IsAffineBoxAdmissible (d : ℕ) (Sp : ℕ → Set (ProjCoeffSpace d)) : Prop :=
  Tendsto (fun Z : ℝ ↦ upperAffineBoxDensity d (affineTailComplUnion d Sp Z)) Filter.atTop (𝓝 0)

theorem isAffineBoxAdmissible_def (d : ℕ) (Sp : ℕ → Set (ProjCoeffSpace d)) :
    IsAffineBoxAdmissible d Sp =
      Tendsto (fun Z : ℝ ↦ upperAffineBoxDensity d (affineTailComplUnion d Sp Z))
        Filter.atTop (𝓝 0) :=
  rfl

/-- Projective `i`-th weak-box admissibility `lim_{Z → ∞} μ̄_i(𝒮'_{>Z}) = 0`
(`v5_Submitted.tex:584-590`). -/
def IsWeakBoxAdmissible (d : ℕ) (i : Fin (2 * d + 2)) (Sp : ℕ → Set (ProjCoeffSpace d)) : Prop :=
  Tendsto (fun Z : ℝ ↦ upperWeakBoxDensity d i (projTailComplUnion d Sp Z)) Filter.atTop (𝓝 0)

theorem isWeakBoxAdmissible_def (d : ℕ) (i : Fin (2 * d + 2)) (Sp : ℕ → Set (ProjCoeffSpace d)) :
    IsWeakBoxAdmissible d i Sp =
      Tendsto (fun Z : ℝ ↦ upperWeakBoxDensity d i (projTailComplUnion d Sp Z))
        Filter.atTop (𝓝 0) :=
  rfl

/-- Affine `i`-th weak-box admissibility `lim_{Z → ∞} μ̄_i*(S'_{>Z}) = 0`
(`v5_Submitted.tex:584-590`). -/
def IsAffineWeakBoxAdmissible (d : ℕ) (i : Fin (2 * d + 2)) (Sp : ℕ → Set (ProjCoeffSpace d)) :
    Prop :=
  Tendsto (fun Z : ℝ ↦ upperAffineWeakBoxDensity d i (affineTailComplUnion d Sp Z))
    Filter.atTop (𝓝 0)

theorem isAffineWeakBoxAdmissible_def (d : ℕ) (i : Fin (2 * d + 2))
    (Sp : ℕ → Set (ProjCoeffSpace d)) :
    IsAffineWeakBoxAdmissible d i Sp =
      Tendsto (fun Z : ℝ ↦ upperAffineWeakBoxDensity d i (affineTailComplUnion d Sp Z))
        Filter.atTop (𝓝 0) :=
  rfl

/-! ### 2. Decomposition of `S_{≤ Z} ∩ S'_{>Z}` and global Euler-product theorem -/

private lemma inter_affineTailComplUnion_subset {d k : ℕ} (hk : 2 ≤ k)
    (Sp : ℕ → Set (ProjCoeffSpace d)) :
    (⋂ p ∈ Nat.primesBelow (k + 1), affineLiftingAt d p (Sp p)) ∩
        affineTailComplUnion d Sp (k : ℝ) ⊆
      coprimeLift (projTailComplUnion d Sp (k : ℝ)) ∪ tailPrimeGcdSet d (k : ℝ) := by
  intro Q ⟨hSk, htail⟩
  let g : ℤ := Finset.univ.gcd Q
  have hg_nonneg : 0 ≤ g := by
    by_contra hneg; push Not at hneg
    have hnorm : normalize g = g := Finset.normalize_gcd
    rw [Int.normalize_of_nonpos hneg.le] at hnorm; omega
  have h2_mem : 2 ∈ Nat.primesBelow (k + 1) := Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
  obtain ⟨⟨i₂, hi₂⟩, _⟩ := Set.mem_iInter₂.mp hSk 2 h2_mem
  have hg_ne : g ≠ 0 := fun hg0 ↦
    hi₂ (by rw [Finset.gcd_eq_zero_iff.mp hg0 i₂ (Finset.mem_univ i₂)]; exact dvd_zero _)
  by_cases hg1 : g = 1
  · left
    rw [mem_coprimeLift_iff]
    rcases mem_affineTailComplUnion_iff.mp htail with ⟨p, hp, hkp, hnot⟩
    have hnd : ∃ i : Fin (2 * d + 2), ¬ ((p : ℤ) ∣ Q i) := by
      by_contra hall; push Not at hall
      have hp1 : (p : ℤ) ∣ 1 := by rw [← hg1]; exact Finset.dvd_gcd fun i _ ↦ hall i
      have := Int.le_of_dvd zero_lt_one hp1
      have := hp.one_lt; omega
    exact ⟨hg1, mem_projTailComplUnion_iff.mpr ⟨p, hp, hkp, fun hmem ↦ hnot ⟨hnd, hmem⟩⟩⟩
  · right
    have hnat_ne1 : g.natAbs ≠ 1 := fun h1 ↦ hg1 (by
      have := Int.natAbs_of_nonneg hg_nonneg; omega)
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hnat_ne1
    have hpg : (p : ℤ) ∣ g := by
      rw [← Int.natAbs_of_nonneg hg_nonneg]; exact Int.ofNat_dvd.mpr hpdvd
    have hkp : (k : ℝ) < (p : ℝ) := by
      by_contra hle
      have hpk_le : p ≤ k := by exact_mod_cast not_lt.mp hle
      have hp_mem : p ∈ Nat.primesBelow (k + 1) :=
        Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le hpk_le, hp⟩
      obtain ⟨⟨i, hi⟩, _⟩ := Set.mem_iInter₂.mp hSk p hp_mem
      exact hi (hpg.trans (Finset.gcd_dvd (Finset.mem_univ i)))
    exact ⟨p, hp, hkp, hpg⟩

private lemma affineBoxRatio_union_le (d : ℕ) (A B : Set (Fin (2 * d + 2) → ℤ))
    (r : Fin (2 * d + 2) → ℝ) :
    affineBoxRatio d (A ∪ B) r ≤ affineBoxRatio d A r + affineBoxRatio d B r := by
  rw [affineBoxRatio_def, affineBoxRatio_def, affineBoxRatio_def, ← add_div]; gcongr
  have hsub : intBoxSlice (A ∪ B) r ⊆ intBoxSlice A r ∪ intBoxSlice B r := fun Q ⟨h1, h2⟩ ↦
    h1.elim (fun h ↦ Or.inl ⟨h, h2⟩) (fun h ↦ Or.inr ⟨h, h2⟩)
  have hnat : intBoxCount (A ∪ B) r ≤ intBoxCount A r + intBoxCount B r := by
    rw [intBoxCount_def, intBoxCount_def, intBoxCount_def,
      Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact (Set.ncard_le_ncard hsub
      ((finite_intBoxSlice A r).union (finite_intBoxSlice B r))).trans (Set.ncard_union_le _ _)
  exact_mod_cast hnat

private lemma tendsto_partialProd_localAffineDensity (d : ℕ) (Sp : ℕ → Set (ProjCoeffSpace d)) :
    Tendsto (fun k : ℕ ↦ ∏ p ∈ Nat.primesBelow (k + 1), localAffineDensity d p (Sp p))
      Filter.atTop (𝓝 (eulerPrimeProd fun p ↦ localAffineDensity d p (Sp p))) :=
  (tendsto_prod_primesBelow_eulerPrimeProd
    (fun p _ ↦ localAffineDensity_mem_Icc d p (Sp p))).comp (Filter.tendsto_add_atTop_nat 1)

private lemma tendsto_tail_error_of_disj {d : ℕ} {eProj eAff : ℝ → ℝ}
    (hadm : Tendsto eProj Filter.atTop (𝓝 0) ∨ Tendsto eAff Filter.atTop (𝓝 0))
    (u : ℕ → ℝ) (hu_nonneg : ∀ k, 0 ≤ u k)
    (hu_proj : Tendsto eProj Filter.atTop (𝓝 0) → ∀ k, 2 ≤ k →
      u k ≤ (1 / (riemannZeta (2 * d + 2 : ℕ)).re) * eProj (k : ℝ) +
        upperAffineBoxDensity d (tailPrimeGcdSet d (k : ℝ)))
    (hu_aff : Tendsto eAff Filter.atTop (𝓝 0) → ∀ k, 2 ≤ k → u k ≤ eAff (k : ℝ)) :
    Tendsto u Filter.atTop (𝓝 0) := by
  rcases hadm with hp | ha
  · have hlim : Tendsto (fun k : ℕ ↦ (1 / (riemannZeta (2 * d + 2 : ℕ)).re) * eProj (k : ℝ) +
        upperAffineBoxDensity d (tailPrimeGcdSet d (k : ℝ))) Filter.atTop (𝓝 0) := by
      simpa using ((hp.comp tendsto_natCast_atTop_atTop).const_mul _).add
        ((tendsto_upperAffineBoxDensity_tailPrimeGcdSet d).comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall hu_nonneg) ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk using hu_proj hp k hk
  · refine squeeze_zero' (Eventually.of_forall hu_nonneg) ?_
      (ha.comp tendsto_natCast_atTop_atTop)
    filter_upwards [Filter.eventually_ge_atTop 2] with k hk using hu_aff ha k hk

private lemma cancel_inv_riemannZeta_eq (d : ℕ) (Sp : ℕ → Set (ProjCoeffSpace d))
    {pInf pSup aInf aSup : ℝ}
    (hprop : aInf = (1 / (riemannZeta (2 * d + 2 : ℕ)).re) * pInf ∧
      aSup = (1 / (riemannZeta (2 * d + 2 : ℕ)).re) * pSup)
    (haff : aInf = eulerPrimeProd (fun p ↦ localAffineDensity d p (Sp p)) ∧
      aSup = eulerPrimeProd (fun p ↦ localAffineDensity d p (Sp p))) :
    pInf = eulerPrimeProd (fun p ↦ localProjDensity d p (Sp p)) ∧
      pSup = eulerPrimeProd (fun p ↦ localProjDensity d p (Sp p)) := by
  have hvAff_eq := eulerPrimeProd_localAffineDensity_eq d Sp
  have h1lt : (1 : ℝ) < ((2 * d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < 2 * d + 2)
  have hc_ne : (1 / (riemannZeta (2 * d + 2 : ℕ)).re : ℝ) ≠ 0 := by
    have : 0 < (riemannZeta (2 * d + 2 : ℕ)).re := by simpa using riemannZeta_re_pos_of_one_lt h1lt
    positivity
  exact ⟨mul_left_cancel₀ hc_ne (hprop.1.symm.trans (haff.1.trans hvAff_eq)),
    mul_left_cancel₀ hc_ne (hprop.2.symm.trans (haff.2.trans hvAff_eq))⟩

@[reducible]
private def globalAffineLifting (d : ℕ) (Sp : ℕ → Set (ProjCoeffSpace d)) :
    Set (Fin (2 * d + 2) → ℤ) :=
  ⋂ p ∈ {p : ℕ | p.Prime}, affineLiftingAt d p (Sp p)

@[reducible]
private def truncTailInter (d : ℕ) (Sp : ℕ → Set (ProjCoeffSpace d)) (k : ℕ) :
    Set (Fin (2 * d + 2) → ℤ) :=
  (⋂ p ∈ Nat.primesBelow (k + 1), affineLiftingAt d p (Sp p)) ∩ affineTailComplUnion d Sp (k : ℝ)

/-- Under either projective or affine height-density admissibility, the global intersections
`𝒮 = ⋂_p 𝒮_p` and `S = ⋂_p S_p` have height densities `∏_p π(𝒮_p)` and `∏_p π(S_p)`
(`v5_Submitted.tex:592-597`). -/
theorem hasHeightDensity_and_hasAffineHeightDensity_of_admissible (d : ℕ)
    (Sp : ℕ → Set (ProjCoeffSpace d))
    (hloc : ∀ p, p.Prime → IsDefinedByLocalConditionAt d p (Sp p))
    (hadm : IsHeightAdmissible d Sp ∨ IsAffineHeightAdmissible d Sp) :
    HasHeightDensity d (⋂ p ∈ {p : ℕ | p.Prime}, Sp p)
      (eulerPrimeProd fun p ↦ localProjDensity d p (Sp p)) ∧
    HasAffineHeightDensity d (⋂ p ∈ {p : ℕ | p.Prime}, affineLiftingAt d p (Sp p))
      (eulerPrimeProd fun p ↦ localAffineDensity d p (Sp p)) := by
  have hprod_lim := tendsto_partialProd_localAffineDensity d Sp
  have hbd_diag : ∀ T : Set (Fin (2 * d + 2) → ℤ),
      ∀ᶠ x : ℝ in Filter.atTop, 0 ≤ affineBoxRatio d T (fun _ ↦ x) ∧
        affineBoxRatio d T (fun _ ↦ x) ≤ 1 :=
    fun T ↦ Eventually.of_forall fun x ↦ affineBoxRatio_mem_Icc d T (fun _ ↦ x)
  have hsup_le : upperAffineHeightDensity d (globalAffineLifting d Sp) ≤
      eulerPrimeProd (fun p ↦ localAffineDensity d p (Sp p)) := by
    rw [(affineHeightDensity_eq_diag_affineBoxRatio d _).2]
    refine ge_of_tendsto hprod_lim (Eventually.of_forall fun k ↦ ?_)
    obtain ⟨hSk, hle, _⟩ := affineDensity_local_sandwich d Sp hloc k
    have hSk_diag : Filter.limsup (fun x ↦ affineBoxRatio d
        (⋂ p ∈ Nat.primesBelow (k + 1), affineLiftingAt d p (Sp p)) (fun _ ↦ x)) Filter.atTop =
        ∏ p ∈ Nat.primesBelow (k + 1), localAffineDensity d p (Sp p) := by
      rw [← (affineHeightDensity_eq_diag_affineBoxRatio d _).2]
      exact hSk.hasAffineHeightDensity.limsup_eq
    rw [← hSk_diag]
    exact limsup_mono_of_bounded (hbd_diag _) (hbd_diag _) (Eventually.of_forall fun _ ↦ hle _)
  have hEk_zero : Tendsto (fun k : ℕ ↦ upperAffineHeightDensity d (truncTailInter d Sp k))
      Filter.atTop (𝓝 0) := by
    refine tendsto_tail_error_of_disj (d := d) hadm _ (fun k ↦ ?_) (fun _ k hk ↦ ?_)
      (fun _ k _ ↦ ?_)
    · rw [(affineHeightDensity_eq_diag_affineBoxRatio d (truncTailInter d Sp k)).2]
      obtain ⟨hube, huge, _, hcobge⟩ :=
        isBoundedUnder_of_eventually_Icc (hbd_diag (truncTailInter d Sp k))
      exact (le_liminf_of_le hcobge (Eventually.of_forall fun x ↦
        (affineBoxRatio_mem_Icc d _ (fun _ ↦ x)).1)).trans (liminf_le_limsup hube huge)
    · have hsub := inter_affineTailComplUnion_subset hk Sp
      rw [(affineHeightDensity_eq_diag_affineBoxRatio d (truncTailInter d Sp k)).2]
      have hle1 : Filter.limsup
          (fun x ↦ affineBoxRatio d (truncTailInter d Sp k) (fun _ ↦ x)) Filter.atTop ≤
          Filter.limsup (fun x ↦ affineBoxRatio d
            (coprimeLift (projTailComplUnion d Sp (k : ℝ))) (fun _ ↦ x) +
            affineBoxRatio d (tailPrimeGcdSet d (k : ℝ)) (fun _ ↦ x)) Filter.atTop := by
        refine limsup_mono_of_bounded
          (Eventually.of_forall fun _ ↦ ⟨(affineBoxRatio_mem_Icc d _ _).1,
            (affineBoxRatio_mem_Icc d _ _).2.trans (by norm_num)⟩)
          (Eventually.of_forall fun _ ↦
            ⟨add_nonneg (affineBoxRatio_mem_Icc d _ _).1 (affineBoxRatio_mem_Icc d _ _).1,
              add_le_add (affineBoxRatio_mem_Icc d _ _).2 (affineBoxRatio_mem_Icc d _ _).2⟩)
          (Eventually.of_forall fun x ↦ ?_)
        have hmono : affineBoxRatio d (truncTailInter d Sp k) (fun _ ↦ x) ≤
            affineBoxRatio d (coprimeLift (projTailComplUnion d Sp (k : ℝ)) ∪
              tailPrimeGcdSet d (k : ℝ)) (fun _ ↦ x) := by
          rw [affineBoxRatio_def, affineBoxRatio_def]; gcongr
          rw [intBoxCount_def, intBoxCount_def]
          exact Nat.card_mono (finite_intBoxSlice _ _) fun Q hQ ↦ ⟨hsub hQ.1, hQ.2⟩
        exact hmono.trans (affineBoxRatio_union_le d _ _ _)
      have hle2 := limsup_add_le_of_bounded
        (hbd_diag (coprimeLift (projTailComplUnion d Sp (k : ℝ))))
        (hbd_diag (tailPrimeGcdSet d (k : ℝ)))
      rw [← (affineHeightDensity_eq_diag_affineBoxRatio d _).2,
        ← (affineHeightDensity_eq_diag_affineBoxRatio d _).2,
        (coprimeLift_densities_eq d 0 (projTailComplUnion d Sp (k : ℝ))).1.2] at hle2
      linarith [(affineBoxDensity_le_affineHeightDensity_bounds d
        (tailPrimeGcdSet d (k : ℝ))).2.2]
    · rw [(affineHeightDensity_eq_diag_affineBoxRatio d (truncTailInter d Sp k)).2,
        (affineHeightDensity_eq_diag_affineBoxRatio d (affineTailComplUnion d Sp (k : ℝ))).2]
      refine limsup_mono_of_bounded (hbd_diag _) (hbd_diag _) (Eventually.of_forall fun _ ↦ ?_)
      rw [affineBoxRatio_def, affineBoxRatio_def]; gcongr
      rw [intBoxCount_def, intBoxCount_def]
      exact Nat.card_mono (finite_intBoxSlice _ _) fun _ hQ ↦ ⟨hQ.1.2, hQ.2⟩
  have hinf_ge : eulerPrimeProd (fun p ↦ localAffineDensity d p (Sp p)) ≤
      lowerAffineHeightDensity d (globalAffineLifting d Sp) := by
    refine le_of_tendsto (by simpa using hprod_lim.sub hEk_zero) (Eventually.of_forall fun k ↦ ?_)
    obtain ⟨hSk, _, hge⟩ := affineDensity_local_sandwich d Sp hloc k
    have hSk_inf : Filter.liminf (fun x ↦ affineBoxRatio d
        (⋂ p ∈ Nat.primesBelow (k + 1), affineLiftingAt d p (Sp p)) (fun _ ↦ x)) Filter.atTop =
        ∏ p ∈ Nat.primesBelow (k + 1), localAffineDensity d p (Sp p) := by
      rw [← (affineHeightDensity_eq_diag_affineBoxRatio d _).1]
      exact hSk.hasAffineHeightDensity.liminf_eq
    have hsub := liminf_sub_ge_of_bounded
      (hbd_diag (⋂ p ∈ Nat.primesBelow (k + 1), affineLiftingAt d p (Sp p)))
      (hbd_diag (truncTailInter d Sp k))
    rw [hSk_inf, ← (affineHeightDensity_eq_diag_affineBoxRatio d _).2] at hsub
    have hmono := liminf_mono_of_bounded (f := Filter.atTop) (a := -1) (b := 1)
      (u := fun x ↦ affineBoxRatio d
        (⋂ p ∈ Nat.primesBelow (k + 1), affineLiftingAt d p (Sp p)) (fun _ ↦ x) -
        affineBoxRatio d (truncTailInter d Sp k) (fun _ ↦ x))
      (v := fun x ↦ affineBoxRatio d (globalAffineLifting d Sp) (fun _ ↦ x))
      (Eventually.of_forall fun x ↦ by
        have h1 := affineBoxRatio_mem_Icc d
          (⋂ p ∈ Nat.primesBelow (k + 1), affineLiftingAt d p (Sp p)) (fun _ ↦ x)
        have h2 := affineBoxRatio_mem_Icc d (truncTailInter d Sp k) (fun _ ↦ x)
        exact ⟨by linarith, by linarith⟩)
      (Eventually.of_forall fun x ↦ by
        have h1 := affineBoxRatio_mem_Icc d (globalAffineLifting d Sp) (fun _ ↦ x)
        exact ⟨by linarith, by linarith⟩)
      (Eventually.of_forall fun x ↦ hge (fun _ ↦ x))
    rw [(affineHeightDensity_eq_diag_affineBoxRatio d _).1]; linarith
  have hle_lh := (affineBoxDensity_le_affineHeightDensity_bounds d (globalAffineLifting d Sp)).2.1
  have haff_eq : lowerAffineHeightDensity d (globalAffineLifting d Sp) =
      eulerPrimeProd (fun p ↦ localAffineDensity d p (Sp p)) ∧
      upperAffineHeightDensity d (globalAffineLifting d Sp) =
      eulerPrimeProd (fun p ↦ localAffineDensity d p (Sp p)) := ⟨by linarith, by linarith⟩
  have hbd_aff_h : ∀ᶠ x in Filter.atTop,
      0 ≤ affineHeightRatio d (globalAffineLifting d Sp) x ∧
        affineHeightRatio d (globalAffineLifting d Sp) x ≤ (3 / 2 : ℝ) ^ (2 * d + 2) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact affineHeightRatio_mem_Icc_of_one_le d _ hx
  refine ⟨?_, (tendsto_iff_liminf_eq_and_limsup_eq hbd_aff_h).mpr haff_eq⟩
  have hprop := (coprimeLift_densities_eq d 0 (⋂ p ∈ {p : ℕ | p.Prime}, Sp p)).1
  rw [← biInter_affineLiftingAt_eq_coprimeLift d Sp] at hprop
  exact (tendsto_iff_liminf_eq_and_limsup_eq (Eventually.of_forall fun x ↦ by
    rw [projHeightRatio_eq_projBoxRatio_const]; exact projBoxRatio_mem_Icc d _ _)).mpr
    (cancel_inv_riemannZeta_eq d Sp hprop haff_eq)

/-- Under either projective or affine box-density admissibility, the global intersections
`𝒮 = ⋂_p 𝒮_p` and `S = ⋂_p S_p` have box densities `∏_p π(𝒮_p)` and `∏_p π(S_p)`
(`v5_Submitted.tex:592-597`). -/
theorem hasBoxDensity_and_hasAffineBoxDensity_of_admissible (d : ℕ)
    (Sp : ℕ → Set (ProjCoeffSpace d))
    (hloc : ∀ p, p.Prime → IsDefinedByLocalConditionAt d p (Sp p))
    (hadm : IsBoxAdmissible d Sp ∨ IsAffineBoxAdmissible d Sp) :
    HasBoxDensity d (⋂ p ∈ {p : ℕ | p.Prime}, Sp p)
      (eulerPrimeProd fun p ↦ localProjDensity d p (Sp p)) ∧
    HasAffineBoxDensity d (⋂ p ∈ {p : ℕ | p.Prime}, affineLiftingAt d p (Sp p))
      (eulerPrimeProd fun p ↦ localAffineDensity d p (Sp p)) := by
  have hprod_lim := tendsto_partialProd_localAffineDensity d Sp
  have hbd : ∀ T : Set (Fin (2 * d + 2) → ℤ),
      ∀ᶠ r in boxFilter (2 * d + 2), 0 ≤ affineBoxRatio d T r ∧ affineBoxRatio d T r ≤ 1 :=
    fun T ↦ Eventually.of_forall (affineBoxRatio_mem_Icc d T)
  have hsup_le : upperAffineBoxDensity d (globalAffineLifting d Sp) ≤
      eulerPrimeProd (fun p ↦ localAffineDensity d p (Sp p)) := by
    refine ge_of_tendsto hprod_lim (Eventually.of_forall fun k ↦ ?_)
    obtain ⟨hSk, hle, _⟩ := affineDensity_local_sandwich d Sp hloc k
    rw [upperAffineBoxDensity_def, ← hSk.limsup_eq]
    exact limsup_mono_of_bounded (hbd _) (hbd _) (Eventually.of_forall hle)
  have hEk_zero : Tendsto (fun k : ℕ ↦ upperAffineBoxDensity d (truncTailInter d Sp k))
      Filter.atTop (𝓝 0) := by
    refine tendsto_tail_error_of_disj (d := d) hadm _ (fun k ↦ ?_) (fun _ k hk ↦ ?_)
      (fun _ k _ ↦ ?_)
    · obtain ⟨hube, huge, _, hcobge⟩ :=
        isBoundedUnder_of_eventually_Icc (hbd (truncTailInter d Sp k))
      exact (le_liminf_of_le hcobge (Eventually.of_forall fun r ↦
        (affineBoxRatio_mem_Icc d _ r).1)).trans (liminf_le_limsup hube huge)
    · have hsub := inter_affineTailComplUnion_subset hk Sp
      have hle1 : upperAffineBoxDensity d (truncTailInter d Sp k) ≤
          Filter.limsup (fun r ↦ affineBoxRatio d
            (coprimeLift (projTailComplUnion d Sp (k : ℝ))) r +
            affineBoxRatio d (tailPrimeGcdSet d (k : ℝ)) r) (boxFilter (2 * d + 2)) := by
        refine limsup_mono_of_bounded
          (Eventually.of_forall fun r ↦ ⟨(affineBoxRatio_mem_Icc d _ r).1,
            (affineBoxRatio_mem_Icc d _ r).2.trans (by norm_num)⟩)
          (Eventually.of_forall fun r ↦
            ⟨add_nonneg (affineBoxRatio_mem_Icc d _ r).1 (affineBoxRatio_mem_Icc d _ r).1,
              add_le_add (affineBoxRatio_mem_Icc d _ r).2 (affineBoxRatio_mem_Icc d _ r).2⟩)
          (Eventually.of_forall fun r ↦ ?_)
        have hmono : affineBoxRatio d (truncTailInter d Sp k) r ≤
            affineBoxRatio d (coprimeLift (projTailComplUnion d Sp (k : ℝ)) ∪
              tailPrimeGcdSet d (k : ℝ)) r := by
          rw [affineBoxRatio_def, affineBoxRatio_def]; gcongr
          rw [intBoxCount_def, intBoxCount_def]
          exact Nat.card_mono (finite_intBoxSlice _ r) fun Q hQ ↦ ⟨hsub hQ.1, hQ.2⟩
        exact hmono.trans (affineBoxRatio_union_le d _ _ r)
      have hle2 := limsup_add_le_of_bounded
        (hbd (coprimeLift (projTailComplUnion d Sp (k : ℝ))))
        (hbd (tailPrimeGcdSet d (k : ℝ)))
      rw [← upperAffineBoxDensity_def, ← upperAffineBoxDensity_def,
        (coprimeLift_densities_eq d 0 (projTailComplUnion d Sp (k : ℝ))).2.1.2] at hle2
      linarith
    · refine limsup_mono_of_bounded (hbd _) (hbd _) (Eventually.of_forall fun r ↦ ?_)
      rw [affineBoxRatio_def, affineBoxRatio_def]; gcongr
      rw [intBoxCount_def, intBoxCount_def]
      exact Nat.card_mono (finite_intBoxSlice _ r) fun _ hQ ↦ ⟨hQ.1.2, hQ.2⟩
  have hinf_ge : eulerPrimeProd (fun p ↦ localAffineDensity d p (Sp p)) ≤
      lowerAffineBoxDensity d (globalAffineLifting d Sp) := by
    refine le_of_tendsto (by simpa using hprod_lim.sub hEk_zero) (Eventually.of_forall fun k ↦ ?_)
    obtain ⟨hSk, _, hge⟩ := affineDensity_local_sandwich d Sp hloc k
    have hsub := liminf_sub_ge_of_bounded
      (hbd (⋂ p ∈ Nat.primesBelow (k + 1), affineLiftingAt d p (Sp p)))
      (hbd (truncTailInter d Sp k))
    rw [hSk.liminf_eq, ← upperAffineBoxDensity_def] at hsub
    have hmono := liminf_mono_of_bounded (f := boxFilter (2 * d + 2)) (a := -1) (b := 1)
      (u := fun r ↦ affineBoxRatio d
        (⋂ p ∈ Nat.primesBelow (k + 1), affineLiftingAt d p (Sp p)) r -
        affineBoxRatio d (truncTailInter d Sp k) r)
      (v := affineBoxRatio d (globalAffineLifting d Sp))
      (Eventually.of_forall fun r ↦ by
        have h1 := affineBoxRatio_mem_Icc d
          (⋂ p ∈ Nat.primesBelow (k + 1), affineLiftingAt d p (Sp p)) r
        have h2 := affineBoxRatio_mem_Icc d (truncTailInter d Sp k) r
        exact ⟨by linarith, by linarith⟩)
      (Eventually.of_forall fun r ↦ by
        have h1 := affineBoxRatio_mem_Icc d (globalAffineLifting d Sp) r
        exact ⟨by linarith, by linarith⟩)
      (Eventually.of_forall hge)
    rw [lowerAffineBoxDensity_def] at *; linarith
  obtain ⟨hube, huge, _, _⟩ := isBoundedUnder_of_eventually_Icc (hbd (globalAffineLifting d Sp))
  have hle_lh := liminf_le_limsup hube huge
  have haff_eq : lowerAffineBoxDensity d (globalAffineLifting d Sp) =
      eulerPrimeProd (fun p ↦ localAffineDensity d p (Sp p)) ∧
      upperAffineBoxDensity d (globalAffineLifting d Sp) =
      eulerPrimeProd (fun p ↦ localAffineDensity d p (Sp p)) := by
    rw [lowerAffineBoxDensity_def, upperAffineBoxDensity_def] at *
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, (tendsto_iff_liminf_eq_and_limsup_eq (hbd _)).mpr haff_eq⟩
  have hprop := (coprimeLift_densities_eq d 0 (⋂ p ∈ {p : ℕ | p.Prime}, Sp p)).2.1
  rw [← biInter_affineLiftingAt_eq_coprimeLift d Sp] at hprop
  exact (tendsto_iff_liminf_eq_and_limsup_eq
    (Eventually.of_forall (projBoxRatio_mem_Icc d _))).mpr
    (cancel_inv_riemannZeta_eq d Sp hprop haff_eq)

private lemma inner_liminf_limsup_mem_Icc (d : ℕ) (i : Fin (2 * d + 2))
    (T : Set (Fin (2 * d + 2) → ℤ)) (rHat : {j : Fin (2 * d + 2) // j ≠ i} → ℝ) :
    (0 ≤ Filter.liminf (fun rn ↦ affineBoxRatio d T (spliceVec i rHat rn)) Filter.atTop ∧
      Filter.liminf (fun rn ↦ affineBoxRatio d T (spliceVec i rHat rn)) Filter.atTop ≤ 1) ∧
    (0 ≤ Filter.limsup (fun rn ↦ affineBoxRatio d T (spliceVec i rHat rn)) Filter.atTop ∧
      Filter.limsup (fun rn ↦ affineBoxRatio d T (spliceVec i rHat rn)) Filter.atTop ≤ 1) := by
  have hi := isBoundedUnder_of_eventually_Icc (f := Filter.atTop)
    (Eventually.of_forall fun rn ↦ affineBoxRatio_mem_Icc d T (spliceVec i rHat rn))
  have hle := liminf_le_limsup hi.1 hi.2.1
  have h0 : 0 ≤ Filter.liminf (fun rn ↦ affineBoxRatio d T (spliceVec i rHat rn)) Filter.atTop :=
    le_liminf_of_le hi.2.2.2 (Eventually.of_forall fun _ ↦ (affineBoxRatio_mem_Icc d T _).1)
  have h1 : Filter.limsup (fun rn ↦ affineBoxRatio d T (spliceVec i rHat rn)) Filter.atTop ≤ 1 :=
    limsup_le_of_le hi.2.2.1 (Eventually.of_forall fun _ ↦ (affineBoxRatio_mem_Icc d T _).2)
  exact ⟨⟨h0, hle.trans h1⟩, ⟨h0.trans hle, h1⟩⟩

private lemma upperAffineWeakBoxDensity_mono (d : ℕ) (i : Fin (2 * d + 2))
    {A B : Set (Fin (2 * d + 2) → ℤ)} (hAB : A ⊆ B) :
    upperAffineWeakBoxDensity d i A ≤ upperAffineWeakBoxDensity d i B := by
  refine limsup_mono_of_bounded
    (Eventually.of_forall fun rHat ↦ (inner_liminf_limsup_mem_Icc d i A rHat).2)
    (Eventually.of_forall fun rHat ↦ (inner_liminf_limsup_mem_Icc d i B rHat).2)
    (Eventually.of_forall fun rHat ↦ ?_)
  refine limsup_mono_of_bounded
    (Eventually.of_forall fun rn ↦ affineBoxRatio_mem_Icc d A (spliceVec i rHat rn))
    (Eventually.of_forall fun rn ↦ affineBoxRatio_mem_Icc d B (spliceVec i rHat rn))
    (Eventually.of_forall fun _ ↦ ?_)
  rw [affineBoxRatio_def, affineBoxRatio_def]; gcongr
  rw [intBoxCount_def, intBoxCount_def]
  exact Nat.card_mono (finite_intBoxSlice _ _) fun _ hQ ↦ ⟨hAB hQ.1, hQ.2⟩

private lemma upperAffineWeakBoxDensity_union_le (d : ℕ) (i : Fin (2 * d + 2))
    (A B : Set (Fin (2 * d + 2) → ℤ)) :
    upperAffineWeakBoxDensity d i (A ∪ B) ≤
      upperAffineWeakBoxDensity d i A + upperAffineWeakBoxDensity d i B := by
  have hbd := fun T rHat ↦ (inner_liminf_limsup_mem_Icc d i T rHat).2
  have h1 : upperAffineWeakBoxDensity d i (A ∪ B) ≤ Filter.limsup
      (fun rHat ↦ Filter.limsup (fun rn ↦ affineBoxRatio d A (spliceVec i rHat rn)) Filter.atTop +
        Filter.limsup (fun rn ↦ affineBoxRatio d B (spliceVec i rHat rn)) Filter.atTop)
      (hatBoxFilter (2 * d + 2) i) := by
    refine limsup_mono_of_bounded
      (Eventually.of_forall fun rHat ↦ ⟨(hbd (A ∪ B) rHat).1,
        (hbd (A ∪ B) rHat).2.trans (by norm_num)⟩)
      (Eventually.of_forall fun rHat ↦ ⟨add_nonneg (hbd A rHat).1 (hbd B rHat).1,
        add_le_add (hbd A rHat).2 (hbd B rHat).2⟩)
      (Eventually.of_forall fun rHat ↦ ?_)
    have hpt : Filter.limsup (fun rn ↦ affineBoxRatio d (A ∪ B) (spliceVec i rHat rn))
        Filter.atTop ≤ Filter.limsup
        (fun rn ↦ affineBoxRatio d A (spliceVec i rHat rn) +
          affineBoxRatio d B (spliceVec i rHat rn)) Filter.atTop :=
      limsup_mono_of_bounded
        (Eventually.of_forall fun _ ↦ ⟨(affineBoxRatio_mem_Icc d _ _).1,
          (affineBoxRatio_mem_Icc d _ _).2.trans (by norm_num)⟩)
        (Eventually.of_forall fun _ ↦ ⟨add_nonneg (affineBoxRatio_mem_Icc d A _).1
          (affineBoxRatio_mem_Icc d B _).1,
          add_le_add (affineBoxRatio_mem_Icc d A _).2 (affineBoxRatio_mem_Icc d B _).2⟩)
        (Eventually.of_forall fun _ ↦ affineBoxRatio_union_le d A B _)
    exact hpt.trans (limsup_add_le_of_bounded
      (Eventually.of_forall fun rn ↦ affineBoxRatio_mem_Icc d A (spliceVec i rHat rn))
      (Eventually.of_forall fun rn ↦ affineBoxRatio_mem_Icc d B (spliceVec i rHat rn)))
  exact h1.trans (limsup_add_le_of_bounded
    (Eventually.of_forall (hbd A)) (Eventually.of_forall (hbd B)))

/-- Under either projective or affine `i`-th weak-box admissibility, the global intersections
`𝒮 = ⋂_p 𝒮_p` and `S = ⋂_p S_p` have `i`-th weak box densities `∏_p π(𝒮_p)` and `∏_p π(S_p)`
(`v5_Submitted.tex:592-597`). -/
theorem hasWeakBoxDensity_and_hasAffineWeakBoxDensity_of_admissible (d : ℕ)
    (i : Fin (2 * d + 2)) (Sp : ℕ → Set (ProjCoeffSpace d))
    (hloc : ∀ p, p.Prime → IsDefinedByLocalConditionAt d p (Sp p))
    (hadm : IsWeakBoxAdmissible d i Sp ∨ IsAffineWeakBoxAdmissible d i Sp) :
    HasWeakBoxDensity d i (⋂ p ∈ {p : ℕ | p.Prime}, Sp p)
      (eulerPrimeProd fun p ↦ localProjDensity d p (Sp p)) ∧
    HasAffineWeakBoxDensity d i (⋂ p ∈ {p : ℕ | p.Prime}, affineLiftingAt d p (Sp p))
      (eulerPrimeProd fun p ↦ localAffineDensity d p (Sp p)) := by
  have hprod_lim := tendsto_partialProd_localAffineDensity d Sp
  have hsup_le : upperAffineWeakBoxDensity d i (globalAffineLifting d Sp) ≤
      eulerPrimeProd (fun p ↦ localAffineDensity d p (Sp p)) := by
    refine ge_of_tendsto hprod_lim (Eventually.of_forall fun k ↦ ?_)
    obtain ⟨hSk, _, _⟩ := affineDensity_local_sandwich d Sp hloc k
    rw [← (hSk.hasAffineWeakBoxDensity i).2]
    exact upperAffineWeakBoxDensity_mono d i fun Q hQ ↦ by
      simp only [globalAffineLifting, Set.mem_iInter, Set.mem_ofPred] at hQ ⊢
      exact fun p hp ↦ hQ p (Nat.mem_primesBelow.mp hp).2
  have hEk_zero : Tendsto (fun k : ℕ ↦ upperAffineWeakBoxDensity d i (truncTailInter d Sp k))
      Filter.atTop (𝓝 0) := by
    refine tendsto_tail_error_of_disj (d := d) hadm _ (fun k ↦ ?_) (fun _ k hk ↦ ?_)
      (fun _ k _ ↦ ?_)
    · have hb1 := affineBoxDensity_le_affineWeakBoxDensity_bounds d i (truncTailInter d Sp k)
      obtain ⟨_, _, _, hcobge⟩ := isBoundedUnder_of_eventually_Icc (f := boxFilter (2 * d + 2))
        (Eventually.of_forall (affineBoxRatio_mem_Icc d (truncTailInter d Sp k)))
      have h0 : 0 ≤ lowerAffineBoxDensity d (truncTailInter d Sp k) :=
        le_liminf_of_le hcobge (Eventually.of_forall fun r ↦ (affineBoxRatio_mem_Icc d _ r).1)
      linarith
    · have h1 := upperAffineWeakBoxDensity_mono d i (inter_affineTailComplUnion_subset hk Sp)
      have h2 := upperAffineWeakBoxDensity_union_le d i
        (coprimeLift (projTailComplUnion d Sp (k : ℝ))) (tailPrimeGcdSet d (k : ℝ))
      rw [(coprimeLift_densities_eq d i (projTailComplUnion d Sp (k : ℝ))).2.2.2] at h2
      linarith [(affineBoxDensity_le_affineWeakBoxDensity_bounds d i
        (tailPrimeGcdSet d (k : ℝ))).2.2]
    · exact upperAffineWeakBoxDensity_mono d i fun _ hQ ↦ hQ.2
  have hinf_ge : eulerPrimeProd (fun p ↦ localAffineDensity d p (Sp p)) ≤
      lowerAffineWeakBoxDensity d i (globalAffineLifting d Sp) := by
    refine le_of_tendsto (by simpa using hprod_lim.sub hEk_zero) (Eventually.of_forall fun k ↦ ?_)
    obtain ⟨hSk, _, hge⟩ := affineDensity_local_sandwich d Sp hloc k
    have hinner_ineq : ∀ rHat,
        Filter.liminf (fun rn ↦ affineBoxRatio d
          (⋂ p ∈ Nat.primesBelow (k + 1), affineLiftingAt d p (Sp p))
          (spliceVec i rHat rn)) Filter.atTop -
          Filter.limsup (fun rn ↦ affineBoxRatio d (truncTailInter d Sp k)
            (spliceVec i rHat rn)) Filter.atTop ≤
        Filter.liminf (fun rn ↦ affineBoxRatio d (globalAffineLifting d Sp)
          (spliceVec i rHat rn)) Filter.atTop := by
      intro rHat
      have hs1 := liminf_sub_ge_of_bounded (f := Filter.atTop)
        (Eventually.of_forall fun rn ↦ affineBoxRatio_mem_Icc d
          (⋂ p ∈ Nat.primesBelow (k + 1), affineLiftingAt d p (Sp p)) (spliceVec i rHat rn))
        (Eventually.of_forall fun rn ↦
          affineBoxRatio_mem_Icc d (truncTailInter d Sp k) (spliceVec i rHat rn))
      have hs2 := liminf_mono_of_bounded (f := Filter.atTop) (a := -1) (b := 1)
        (u := fun rn ↦ affineBoxRatio d
          (⋂ p ∈ Nat.primesBelow (k + 1), affineLiftingAt d p (Sp p)) (spliceVec i rHat rn) -
          affineBoxRatio d (truncTailInter d Sp k) (spliceVec i rHat rn))
        (v := fun rn ↦ affineBoxRatio d (globalAffineLifting d Sp) (spliceVec i rHat rn))
        (Eventually.of_forall fun rn ↦ by
          have h1 := affineBoxRatio_mem_Icc d
            (⋂ p ∈ Nat.primesBelow (k + 1), affineLiftingAt d p (Sp p)) (spliceVec i rHat rn)
          have h2 := affineBoxRatio_mem_Icc d (truncTailInter d Sp k) (spliceVec i rHat rn)
          exact ⟨by linarith, by linarith⟩)
        (Eventually.of_forall fun rn ↦ by
          have h1 := affineBoxRatio_mem_Icc d (globalAffineLifting d Sp) (spliceVec i rHat rn)
          exact ⟨by linarith, by linarith⟩)
        (Eventually.of_forall fun rn ↦ hge (spliceVec i rHat rn))
      exact hs1.trans hs2
    have houter_sub := liminf_sub_ge_of_bounded (f := hatBoxFilter (2 * d + 2) i)
      (Eventually.of_forall fun rHat ↦ (inner_liminf_limsup_mem_Icc d i
        (⋂ p ∈ Nat.primesBelow (k + 1), affineLiftingAt d p (Sp p)) rHat).1)
      (Eventually.of_forall fun rHat ↦
        (inner_liminf_limsup_mem_Icc d i (truncTailInter d Sp k) rHat).2)
    have houter_mono := liminf_mono_of_bounded (f := hatBoxFilter (2 * d + 2) i) (a := -1) (b := 1)
      (Eventually.of_forall fun rHat ↦ by
        have h1 := (inner_liminf_limsup_mem_Icc d i
          (⋂ p ∈ Nat.primesBelow (k + 1), affineLiftingAt d p (Sp p)) rHat).1
        have h2 := (inner_liminf_limsup_mem_Icc d i (truncTailInter d Sp k) rHat).2
        exact ⟨by linarith, by linarith⟩)
      (Eventually.of_forall fun rHat ↦ by
        have h1 := (inner_liminf_limsup_mem_Icc d i (globalAffineLifting d Sp) rHat).1
        exact ⟨by linarith, by linarith⟩)
      (Eventually.of_forall hinner_ineq)
    have hSk_inf := (hSk.hasAffineWeakBoxDensity i).1
    rw [lowerAffineWeakBoxDensity_def] at hSk_inf
    rw [hSk_inf, ← upperAffineWeakBoxDensity_def] at houter_sub
    rw [lowerAffineWeakBoxDensity_def]; linarith
  have hle_lh :=
    (affineBoxDensity_le_affineWeakBoxDensity_bounds d i (globalAffineLifting d Sp)).2.1
  have haff_eq : HasAffineWeakBoxDensity d i (globalAffineLifting d Sp)
      (eulerPrimeProd fun p ↦ localAffineDensity d p (Sp p)) := ⟨by linarith, by linarith⟩
  refine ⟨?_, haff_eq⟩
  have hprop := (coprimeLift_densities_eq d i (⋂ p ∈ {p : ℕ | p.Prime}, Sp p)).2.2
  rw [← biInter_affineLiftingAt_eq_coprimeLift d Sp] at hprop
  exact cancel_inv_riemannZeta_eq d Sp hprop haff_eq

end Papers.arxiv_2408_15648
