module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khoa D. Nguyen, Anwesh Ray, "Counting
   rational maps on $\mathbb{P}^1$ with prescribed local conditions", arXiv:2408.15648 (v5,
   arXiv:2408.15648v3), https://arxiv.org/abs/2408.15648,
   DOI: https://doi.org/10.1007/s40993-026-00703-8. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15648.LocalAdmissibility
public import Papers.arxiv_2408_15648.ResultantLocalDensities
public import Papers.arxiv_2408_15648.ResultantTailSieve

/-!
# Global Densities of Minimal Rational Maps with Prescribed Good Reduction

Formalizes the local condition families for `𝒲_Σ` and `𝒱_Σ`, proves Propositions 4.14 and 4.15
establishing affine height-density and weak-box-density admissibility together with their Euler
product formulas, proves Theorems 4.17 and 4.18 giving explicit strictly positive lower bounds for
`𝔡(𝒲_Σ)` and `μ_n(𝒱_Σ)`, and deduces Headline Theorems A and B of `arXiv:2408.15648v3` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_15648.wLocalFamily`, `Papers.arxiv_2408_15648.vLocalFamily`,
  `Papers.arxiv_2408_15648.biInter_wLocalFamily_eq_WSigma`,
  `Papers.arxiv_2408_15648.biInter_vLocalFamily_eq_VSigma`,
  `Papers.arxiv_2408_15648.affineTailComplUnion_wLocalFamily_eq`,
  `Papers.arxiv_2408_15648.affineTailComplUnion_vLocalFamily_eq`: local condition families and
  tail complement identifications for `𝒲_Σ` and `𝒱_Σ`.
* `Papers.arxiv_2408_15648.isAffineHeightAdmissible_wLocalFamily`,
  `Papers.arxiv_2408_15648.hasHeightDensity_WSigma`,
  `Papers.arxiv_2408_15648.isAffineWeakBoxAdmissible_vLocalFamily`,
  `Papers.arxiv_2408_15648.hasWeakBoxDensity_VSigma`: Propositions 4.14 and 4.15.
* `Papers.arxiv_2408_15648.sigmaOne`, `Papers.arxiv_2408_15648.sigmaTwo`,
  `Papers.arxiv_2408_15648.omegaSet`, `Papers.arxiv_2408_15648.section4LowerBound`,
  `Papers.arxiv_2408_15648.section4LowerBound_pos`,
  `Papers.arxiv_2408_15648.heightDensity_WSigma_ge`,
  `Papers.arxiv_2408_15648.weakBoxDensity_VSigma_ge`: Notation 4.16 and Theorems 4.17 and 4.18.
* `Papers.arxiv_2408_15648.goodMinimalLocus`, `Papers.arxiv_2408_15648.theorem_A`,
  `Papers.arxiv_2408_15648.theorem_B`: Headline Theorems A and B.

## Source correspondence

* `arXiv:2408.15648v3`, Section 1 (`v5_Submitted.tex:262-279`).
* `arXiv:2408.15648v3`, Section 4.3 (`v5_Submitted.tex:901-1035`).

## Formalization Notes

* None.
-/

@[expose] public section

namespace Papers.arxiv_2408_15648

open Filter
open scoped Topology

/-! ### 1. Local condition families for `𝒲_Σ` and `𝒱_Σ` -/

/-- Local projective condition family defining `𝒲_Σ`: `𝒢_p` for `p ∈ S` and `𝒩_p^{(2d)}` for
`p ∉ S` (`v5_Submitted.tex:901`). -/
def wLocalFamily (d : ℕ) (S : Finset ℕ) (p : ℕ) : Set (ProjCoeffSpace d) :=
  if p ∈ S then goodReductionLocus d p else notDivResLocus d p (2 * d)

theorem wLocalFamily_def (d : ℕ) (S : Finset ℕ) (p : ℕ) :
    wLocalFamily d S p = if p ∈ S then goodReductionLocus d p else notDivResLocus d p (2 * d) :=
  rfl

/-- Local projective condition family defining `𝒱_Σ`: `𝒢_p` for `p ∈ S` and `𝒩_p^{(d)}` for
`p ∉ S` (`v5_Submitted.tex:946`). -/
def vLocalFamily (d : ℕ) (S : Finset ℕ) (p : ℕ) : Set (ProjCoeffSpace d) :=
  if p ∈ S then goodReductionLocus d p else notDivResLocus d p d

theorem vLocalFamily_def (d : ℕ) (S : Finset ℕ) (p : ℕ) :
    vLocalFamily d S p = if p ∈ S then goodReductionLocus d p else notDivResLocus d p d :=
  rfl

/-- When every element of `S` is prime, the intersection of `wLocalFamily d S p` over all primes `p`
equals `WSigma d S` (`v5_Submitted.tex:901`). -/
theorem biInter_wLocalFamily_eq_WSigma {d : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (⋂ p ∈ {p : ℕ | p.Prime}, wLocalFamily d S p) = WSigma d S := by
  ext P
  rw [WSigma_def, Set.mem_inter_iff]
  constructor
  · intro h
    refine ⟨Set.mem_iInter₂.mpr fun p hpS ↦ ?_, Set.mem_iInter₂.mpr fun p ⟨hp, hpS⟩ ↦ ?_⟩
    · have hpP := Set.mem_iInter₂.mp h p (hS p hpS)
      simpa only [wLocalFamily_def, hpS, ↓reduceIte] using hpP
    · have hpP := Set.mem_iInter₂.mp h p hp
      simpa only [wLocalFamily_def, hpS, ↓reduceIte] using hpP
  · rintro ⟨h1, h2⟩
    refine Set.mem_iInter₂.mpr fun p hp ↦ ?_
    rw [wLocalFamily_def]
    split_ifs with hpS
    · exact Set.mem_iInter₂.mp h1 p hpS
    · exact Set.mem_iInter₂.mp h2 p ⟨hp, hpS⟩

/-- When every element of `S` is prime, the intersection of `vLocalFamily d S p` over all primes `p`
equals `VSigma d S` (`v5_Submitted.tex:946`). -/
theorem biInter_vLocalFamily_eq_VSigma {d : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    (⋂ p ∈ {p : ℕ | p.Prime}, vLocalFamily d S p) = VSigma d S := by
  ext P
  rw [VSigma_def, Set.mem_inter_iff]
  constructor
  · intro h
    refine ⟨Set.mem_iInter₂.mpr fun p hpS ↦ ?_, Set.mem_iInter₂.mpr fun p ⟨hp, hpS⟩ ↦ ?_⟩
    · have hpP := Set.mem_iInter₂.mp h p (hS p hpS)
      simpa only [vLocalFamily_def, hpS, ↓reduceIte] using hpP
    · have hpP := Set.mem_iInter₂.mp h p hp
      simpa only [vLocalFamily_def, hpS, ↓reduceIte] using hpP
  · rintro ⟨h1, h2⟩
    refine Set.mem_iInter₂.mpr fun p hp ↦ ?_
    rw [vLocalFamily_def]
    split_ifs with hpS
    · exact Set.mem_iInter₂.mp h1 p hpS
    · exact Set.mem_iInter₂.mp h2 p ⟨hp, hpS⟩

/-- For `d ≥ 1` and prime `p`, `wLocalFamily d S p` is defined by a local condition at `p`
(`v5_Submitted.tex:901`). -/
theorem isDefinedByLocalConditionAt_wLocalFamily {d : ℕ} (hd : 1 ≤ d) (S : Finset ℕ) {p : ℕ}
    (hp : p.Prime) : IsDefinedByLocalConditionAt d p (wLocalFamily d S p) := by
  rw [wLocalFamily_def]
  split_ifs
  · exact isDefinedByLocalConditionAt_goodReductionLocus hp
  · exact isDefinedByLocalConditionAt_notDivResLocus (by omega) hp

/-- For `d ≥ 1` and prime `p`, `vLocalFamily d S p` is defined by a local condition at `p`
(`v5_Submitted.tex:946`). -/
theorem isDefinedByLocalConditionAt_vLocalFamily {d : ℕ} (hd : 1 ≤ d) (S : Finset ℕ) {p : ℕ}
    (hp : p.Prime) : IsDefinedByLocalConditionAt d p (vLocalFamily d S p) := by
  rw [vLocalFamily_def]
  split_ifs
  · exact isDefinedByLocalConditionAt_goodReductionLocus hp
  · exact isDefinedByLocalConditionAt_notDivResLocus hd hp

/-- For `d ≥ 1` and `Z ≥ max_{p ∈ S} p`, the affine tail complement union of `wLocalFamily d S`
coincides with `divResTailSet d (2 * d) Z` (`v5_Submitted.tex:904-906, 913-915`). -/
theorem affineTailComplUnion_wLocalFamily_eq {d : ℕ} (hd : 1 ≤ d) (S : Finset ℕ) {Z : ℝ}
    (hZ : ((S.sup id : ℕ) : ℝ) ≤ Z) :
    affineTailComplUnion d (wLocalFamily d S) Z = divResTailSet d (2 * d) Z := by
  ext C
  rw [mem_affineTailComplUnion_iff, mem_divResTailSet_iff]
  refine exists_congr fun p ↦ and_congr_right fun hp ↦ and_congr_right fun hpZ ↦ ?_
  have hpS : p ∉ S := fun hmem ↦ by
    have hle : ((p : ℕ) : ℝ) ≤ ((S.sup id : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Finset.le_sup (f := id) hmem)
    linarith
  simp only [wLocalFamily_def, hpS, ↓reduceIte]
  rw [affineLiftingAt_notDivResLocus (by omega) le_rfl hp]
  simp

/-- For `d ≥ 1` and `Z ≥ max_{p ∈ S} p`, the affine tail complement union of `vLocalFamily d S`
coincides with `divResTailSet d d Z` (`v5_Submitted.tex:946-947, 954-956`). -/
theorem affineTailComplUnion_vLocalFamily_eq {d : ℕ} (hd : 1 ≤ d) (S : Finset ℕ) {Z : ℝ}
    (hZ : ((S.sup id : ℕ) : ℝ) ≤ Z) :
    affineTailComplUnion d (vLocalFamily d S) Z = divResTailSet d d Z := by
  ext C
  rw [mem_affineTailComplUnion_iff, mem_divResTailSet_iff]
  refine exists_congr fun p ↦ and_congr_right fun hp ↦ and_congr_right fun hpZ ↦ ?_
  have hpS : p ∉ S := fun hmem ↦ by
    have hle : ((p : ℕ) : ℝ) ≤ ((S.sup id : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Finset.le_sup (f := id) hmem)
    linarith
  simp only [vLocalFamily_def, hpS, ↓reduceIte]
  rw [affineLiftingAt_notDivResLocus hd (by omega) hp]
  simp

/-! ### 2. Propositions 4.14 and 4.15: Admissibility and Euler-product densities -/

/-- Proposition 4.14 (admissibility): for `d ≥ 2` and any finite set `S`, `wLocalFamily d S` is
affine height-density (`𝔡*`) admissible (`v5_Submitted.tex:907-944`). -/
theorem isAffineHeightAdmissible_wLocalFamily {d : ℕ} (hd : 2 ≤ d) (S : Finset ℕ) :
    IsAffineHeightAdmissible d (wLocalFamily d S) := by
  rw [isAffineHeightAdmissible_def]
  refine (tendsto_upperAffineHeightDensity_divResTailSet hd).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop ((S.sup id : ℕ) : ℝ)] with Z hZ
  rw [affineTailComplUnion_wLocalFamily_eq (by omega) S hZ]

/-- Proposition 4.14 (global Euler product): for `d ≥ 2` and any finite set `S` of primes,
`WSigma d S` has height density `∏_p π(wLocalFamily d S p)` (`v5_Submitted.tex:907-910`). -/
theorem hasHeightDensity_WSigma {d : ℕ} (hd : 2 ≤ d) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    HasHeightDensity d (WSigma d S)
      (eulerPrimeProd fun p ↦ localProjDensity d p (wLocalFamily d S p)) := by
  rw [← biInter_wLocalFamily_eq_WSigma hS]
  exact (hasHeightDensity_and_hasAffineHeightDensity_of_admissible d (wLocalFamily d S)
    (fun p hp ↦ isDefinedByLocalConditionAt_wLocalFamily (by omega) S hp)
    (Or.inr (isAffineHeightAdmissible_wLocalFamily hd S))).1

/-- Proposition 4.15 (admissibility): for `d ≥ 2`, every coordinate `i : Fin (2 * d + 2)`, and any
finite set `S`, `vLocalFamily d S` is affine `i`-th weak-box (`μ_n*`) admissible
(`v5_Submitted.tex:948-1006`). -/
theorem isAffineWeakBoxAdmissible_vLocalFamily {d : ℕ} (hd : 2 ≤ d) (i : Fin (2 * d + 2))
    (S : Finset ℕ) : IsAffineWeakBoxAdmissible d i (vLocalFamily d S) := by
  rw [isAffineWeakBoxAdmissible_def]
  refine (tendsto_upperAffineWeakBoxDensity_divResTailSet hd i).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop ((S.sup id : ℕ) : ℝ)] with Z hZ
  rw [affineTailComplUnion_vLocalFamily_eq (by omega) S hZ]

/-- Proposition 4.15 (global Euler product): for `d ≥ 2`, every coordinate `i : Fin (2 * d + 2)`,
and any finite set `S` of primes, `VSigma d S` has `i`-th weak box density
`∏_p π(vLocalFamily d S p)` (`v5_Submitted.tex:948-951`). -/
theorem hasWeakBoxDensity_VSigma {d : ℕ} (hd : 2 ≤ d) (i : Fin (2 * d + 2)) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    HasWeakBoxDensity d i (VSigma d S)
      (eulerPrimeProd fun p ↦ localProjDensity d p (vLocalFamily d S p)) := by
  rw [← biInter_vLocalFamily_eq_VSigma hS]
  exact (hasWeakBoxDensity_and_hasAffineWeakBoxDensity_of_admissible d i (vLocalFamily d S)
    (fun p hp ↦ isDefinedByLocalConditionAt_vLocalFamily (by omega) S hp)
    (Or.inr (isAffineWeakBoxAdmissible_vLocalFamily hd i S))).1

private lemma eulerPrimeProd_eq_prod_mul_compl {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime)
    {f : ℕ → ℝ} (hf : ∀ p, p.Prime → 0 ≤ f p ∧ f p ≤ 1) :
    eulerPrimeProd f =
      (∏ p ∈ T, f p) * eulerPrimeProd (fun p ↦ if p ∉ T then f p else 1) := by
  let fCompl : ℕ → ℝ := fun p ↦ if p ∉ T then f p else 1
  have hfCompl : ∀ p, p.Prime → 0 ≤ fCompl p ∧ fCompl p ≤ 1 := fun p hp ↦ by
    by_cases hpT : p ∈ T <;> simp [fCompl, hpT, hf p hp]
  have h1 := tendsto_prod_primesBelow_eulerPrimeProd hf
  have h2 := (tendsto_prod_primesBelow_eulerPrimeProd hfCompl).const_mul (∏ p ∈ T, f p)
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [Filter.eventually_ge_atTop (T.sup id + 1)] with n hn
  have hsub : T ⊆ Nat.primesBelow n := fun p hpT ↦ by
    have hle : p ≤ T.sup id := Finset.le_sup (f := id) hpT
    exact Nat.mem_primesBelow.mpr ⟨by omega, hT p hpT⟩
  have hunion : (Nat.primesBelow n \ T) ∪ T = Nat.primesBelow n :=
    Finset.sdiff_union_of_subset hsub
  have hprod_f : ∏ p ∈ Nat.primesBelow n, f p =
      (∏ p ∈ T, f p) * (∏ p ∈ Nat.primesBelow n \ T, f p) := by
    conv_lhs => rw [← hunion, Finset.prod_union Finset.sdiff_disjoint]
    exact mul_comm _ _
  have hprod_compl : ∏ p ∈ Nat.primesBelow n, fCompl p =
      ∏ p ∈ Nat.primesBelow n \ T, f p := by
    conv_lhs => rw [← hunion, Finset.prod_union Finset.sdiff_disjoint]
    have hT1 : ∏ p ∈ T, fCompl p = 1 :=
      Finset.prod_eq_one fun p hp ↦ by simp [fCompl, hp]
    have hdiff : ∏ p ∈ Nat.primesBelow n \ T, fCompl p =
        ∏ p ∈ Nat.primesBelow n \ T, f p :=
      Finset.prod_congr rfl fun p hp ↦ by simp [fCompl, (Finset.mem_sdiff.mp hp).2]
    rw [hdiff, hT1, mul_one]
  rw [hprod_compl, hprod_f]

/-- Factored Euler-product formula of Proposition 4.14:
`𝔡(𝒲_Σ) = (∏_{p ∈ Σ} π(𝒢_p)) · ∏_{p ∉ Σ} π(𝒩_p^{(2d)})` (`v5_Submitted.tex:909`). -/
theorem heightDensity_WSigma_eq_prod_mul {d : ℕ} (hd : 2 ≤ d) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    heightDensity d (WSigma d S) =
      (∏ p ∈ S, localProjDensity d p (goodReductionLocus d p)) *
        eulerPrimeProd (fun p ↦
          if p ∉ S then localProjDensity d p (notDivResLocus d p (2 * d)) else 1) := by
  rw [(hasHeightDensity_WSigma hd hS).heightDensity_eq,
    eulerPrimeProd_eq_prod_mul_compl hS (fun p _ ↦ localProjDensity_mem_Icc d p _)]
  congr 1
  · exact Finset.prod_congr rfl fun p hp ↦ by simp [wLocalFamily_def, hp]
  · refine eulerPrimeProd_congr fun p _ ↦ ?_
    by_cases hp : p ∈ S <;> simp [wLocalFamily_def, hp]

/-- Factored Euler-product formula of Proposition 4.15:
`μ_n(𝒱_Σ) = (∏_{p ∈ Σ} π(𝒢_p)) · ∏_{p ∉ Σ} π(𝒩_p^{(d)})` (`v5_Submitted.tex:950`). -/
theorem weakBoxDensity_VSigma_eq_prod_mul {d : ℕ} (hd : 2 ≤ d) (i : Fin (2 * d + 2))
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    weakBoxDensity d i (VSigma d S) =
      (∏ p ∈ S, localProjDensity d p (goodReductionLocus d p)) *
        eulerPrimeProd (fun p ↦
          if p ∉ S then localProjDensity d p (notDivResLocus d p d) else 1) := by
  rw [(hasWeakBoxDensity_VSigma hd i hS).weakBoxDensity_eq,
    eulerPrimeProd_eq_prod_mul_compl hS (fun p _ ↦ localProjDensity_mem_Icc d p _)]
  congr 1
  · exact Finset.prod_congr rfl fun p hp ↦ by simp [vLocalFamily_def, hp]
  · refine eulerPrimeProd_congr fun p _ ↦ ?_
    by_cases hp : p ∈ S <;> simp [vLocalFamily_def, hp]

/-! ### 3. Notation 4.16 and Theorems 4.17–4.18: Positive lower bounds on `𝔡(𝒲_Σ)` and `μ_n(𝒱_Σ)` -/

/-- Subset `Σ₁ = {p ∈ Σ : p < 2d}` of small primes in `Σ` (`v5_Submitted.tex:1009`). -/
def sigmaOne (d : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (· < 2 * d)

theorem sigmaOne_def (d : ℕ) (S : Finset ℕ) : sigmaOne d S = S.filter (· < 2 * d) :=
  rfl

@[simp]
theorem mem_sigmaOne_iff {d : ℕ} {S : Finset ℕ} {p : ℕ} :
    p ∈ sigmaOne d S ↔ p ∈ S ∧ p < 2 * d :=
  Finset.mem_filter

/-- Subset `Σ₂ = Σ \ Σ₁ = {p ∈ Σ : 2d ≤ p}` of large primes in `Σ` (`v5_Submitted.tex:1009`). -/
def sigmaTwo (d : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S \ sigmaOne d S

theorem sigmaTwo_def (d : ℕ) (S : Finset ℕ) : sigmaTwo d S = S \ sigmaOne d S :=
  rfl

@[simp]
theorem mem_sigmaTwo_iff {d : ℕ} {S : Finset ℕ} {p : ℕ} :
    p ∈ sigmaTwo d S ↔ p ∈ S ∧ 2 * d ≤ p := by
  rw [sigmaTwo_def, Finset.mem_sdiff, mem_sigmaOne_iff]
  exact ⟨fun ⟨hp, hnot⟩ ↦ ⟨hp, not_lt.mp fun hlt ↦ hnot ⟨hp, hlt⟩⟩,
    fun ⟨hp, hle⟩ ↦ ⟨hp, fun ⟨_, hlt⟩ ↦ not_lt_of_ge hle hlt⟩⟩

/-- Finite set of primes `Ω = {p prime : p ∉ Σ ∧ p^2 ≤ γ₂}` (`v5_Submitted.tex:1009`). -/
noncomputable def omegaSet (S : Finset ℕ) (γ₂ : ℝ) : Finset ℕ :=
  (Nat.primesBelow (⌊γ₂⌋₊ + 1)).filter fun p ↦ p ∉ S ∧ (p : ℝ) ^ 2 ≤ γ₂

theorem omegaSet_def (S : Finset ℕ) (γ₂ : ℝ) :
    omegaSet S γ₂ = (Nat.primesBelow (⌊γ₂⌋₊ + 1)).filter fun p ↦ p ∉ S ∧ (p : ℝ) ^ 2 ≤ γ₂ :=
  rfl

@[simp]
theorem mem_omegaSet_iff {S : Finset ℕ} {γ₂ : ℝ} {p : ℕ} :
    p ∈ omegaSet S γ₂ ↔ p.Prime ∧ p ∉ S ∧ (p : ℝ) ^ 2 ≤ γ₂ := by
  rw [omegaSet_def, Finset.mem_filter, Nat.mem_primesBelow]
  refine ⟨fun ⟨⟨_, hp⟩, hnot, hle⟩ ↦ ⟨hp, hnot, hle⟩,
    fun ⟨hp, hnot, hle⟩ ↦ ⟨⟨?_, hp⟩, hnot, hle⟩⟩
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
  have hp_le : (p : ℝ) ≤ γ₂ := (by nlinarith : (p : ℝ) ≤ (p : ℝ) ^ 2).trans hle
  exact Nat.lt_succ_of_le (Nat.le_floor hp_le)

/-- Explicit positive Euler-product lower bound from Equations (4.6) and (4.7)
(`v5_Submitted.tex:1015, 1031`). -/
noncomputable def section4LowerBound (d : ℕ) (S : Finset ℕ) (γ₂ : ℝ) : ℝ :=
  eulerPrimeProd (fun p ↦ if p ∉ S ∧ ¬ ((p : ℝ) ^ 2 ≤ γ₂) then 1 - γ₂ / (p : ℝ) ^ 2 else 1) *
    (∏ p ∈ omegaSet S γ₂ ∪ sigmaOne d S, (1 / (p : ℝ) ^ (2 * d))) *
    (∏ p ∈ sigmaTwo d S,
      (((p : ℝ) ^ (2 * d + 2) - 2 * (d : ℝ) * (p : ℝ) ^ (2 * d + 1)) /
        ((p : ℝ) ^ (2 * d + 2) - 1)))

theorem section4LowerBound_def (d : ℕ) (S : Finset ℕ) (γ₂ : ℝ) :
    section4LowerBound d S γ₂ =
      eulerPrimeProd (fun p ↦ if p ∉ S ∧ ¬ ((p : ℝ) ^ 2 ≤ γ₂) then 1 - γ₂ / (p : ℝ) ^ 2 else 1) *
        (∏ p ∈ omegaSet S γ₂ ∪ sigmaOne d S, (1 / (p : ℝ) ^ (2 * d))) *
        (∏ p ∈ sigmaTwo d S,
          (((p : ℝ) ^ (2 * d + 2) - 2 * (d : ℝ) * (p : ℝ) ^ (2 * d + 1)) /
            ((p : ℝ) ^ (2 * d + 2) - 1))) :=
  rfl

private lemma finset_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i₀ s' hi₀ ih =>
    rw [Finset.prod_insert hi₀, Finset.prod_insert hi₀]
    have hf0 := h0 i₀ (Finset.mem_insert_self i₀ s')
    have hfg0 := hle i₀ (Finset.mem_insert_self i₀ s')
    exact mul_le_mul hfg0
      (ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hle i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (hf0.trans hfg0)

private lemma eulerPrimeProd_mono {f g : ℕ → ℝ} (hf : ∀ p, p.Prime → 0 ≤ f p ∧ f p ≤ 1)
    (hg : ∀ p, p.Prime → 0 ≤ g p ∧ g p ≤ 1) (hle : ∀ p, p.Prime → f p ≤ g p) :
    eulerPrimeProd f ≤ eulerPrimeProd g := by
  refine le_of_tendsto_of_tendsto (tendsto_prod_primesBelow_eulerPrimeProd hf)
    (tendsto_prod_primesBelow_eulerPrimeProd hg) (Eventually.of_forall fun n ↦ ?_)
  exact finset_prod_le_prod (Nat.primesBelow n) f g
    (fun p hp ↦ (hf p (Nat.mem_primesBelow.mp hp).2).1)
    (fun p hp ↦ hle p (Nat.mem_primesBelow.mp hp).2)

private lemma one_sub_sum_le_prod_one_sub {ι : Type*} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i ∧ u i ≤ 1) :
    1 - ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 - u i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ha01 := hu a (Finset.mem_insert_self a s)
    have hs_ih := ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)
    have hsum_nn : 0 ≤ ∑ i ∈ s, u i :=
      Finset.sum_nonneg fun i hi ↦ (hu i (Finset.mem_insert_of_mem hi)).1
    have hmul : (1 - u a) * (1 - ∑ i ∈ s, u i) ≤ (1 - u a) * ∏ i ∈ s, (1 - u i) :=
      mul_le_mul_of_nonneg_left hs_ih (sub_nonneg.mpr ha01.2)
    nlinarith

private lemma sum_range_inv_sq_tail_le {B : ℕ} (hB : 1 ≤ B) (K : ℕ) :
    ∑ k ∈ Finset.range K, 1 / ((k + B + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (B : ℝ) := by
  calc ∑ k ∈ Finset.range K, 1 / ((k + B + 1 : ℕ) : ℝ) ^ 2
      ≤ ∑ k ∈ Finset.range K, (1 / ((k + B : ℕ) : ℝ) - 1 / ((k + 1 + B : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hpos1 : (0 : ℝ) < ((k + B : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + B)
        have hpos2 : (0 : ℝ) < ((k + B + 1 : ℕ) : ℝ) := by positivity
        have hsub : 1 / ((k + B : ℕ) : ℝ) - 1 / ((k + 1 + B : ℕ) : ℝ) =
            1 / (((k + B : ℕ) : ℝ) * ((k + B + 1 : ℕ) : ℝ)) := by
          have heq1 : ((k + 1 + B : ℕ) : ℝ) = ((k + B : ℕ) : ℝ) + 1 := by push_cast; ring
          have heq2 : ((k + B + 1 : ℕ) : ℝ) = ((k + B : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [heq1, heq2]; field_simp; ring
        rw [hsub]
        refine one_div_le_one_div_of_le (mul_pos hpos1 hpos2) ?_
        have hle : ((k + B : ℕ) : ℝ) ≤ ((k + B + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
        nlinarith
    _ = 1 / (B : ℝ) - 1 / ((K + B : ℕ) : ℝ) := by
        simpa [zero_add] using Finset.sum_range_sub' (fun k : ℕ ↦ 1 / ((k + B : ℕ) : ℝ)) K
    _ ≤ 1 / (B : ℝ) := sub_le_self _ (by positivity)

private lemma sigmaTwoFactor_pos {d p : ℕ} (hd : 2 ≤ d) (hp : p.Prime) (hle : 2 * d ≤ p) :
    0 < (((p : ℝ) ^ (2 * d + 2) - 2 * (d : ℝ) * (p : ℝ) ^ (2 * d + 1)) /
      ((p : ℝ) ^ (2 * d + 2) - 1)) := by
  have hlt_nat : 2 * d < p := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hp2 : p = 2 := (Nat.Prime.even_iff hp).mp ⟨d, by omega⟩
    omega
  have hlt : 2 * (d : ℝ) < (p : ℝ) := by exact_mod_cast hlt_nat
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hden_pos : 0 < (p : ℝ) ^ (2 * d + 2) - 1 := sub_pos.mpr (one_lt_pow₀ hp1 (by omega))
  have hnum_pos : 0 < (p : ℝ) ^ (2 * d + 2) - 2 * (d : ℝ) * (p : ℝ) ^ (2 * d + 1) := by
    have : (p : ℝ) ^ (2 * d + 2) - 2 * (d : ℝ) * (p : ℝ) ^ (2 * d + 1) =
        (p : ℝ) ^ (2 * d + 1) * ((p : ℝ) - 2 * (d : ℝ)) := by ring
    rw [this]; exact mul_pos (by positivity) (by linarith)
  exact div_pos hnum_pos hden_pos

/-- Strict positivity of the explicit lower bound `section4LowerBound d S γ₂` for `d ≥ 2`, any
finite set `S` of primes, and any `γ₂ ≥ 0` (`v5_Submitted.tex:1014-1015, 1029-1031`). -/
theorem section4LowerBound_pos {d : ℕ} (hd : 2 ≤ d) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {γ₂ : ℝ} (hγ₂ : 0 ≤ γ₂) :
    0 < section4LowerBound d S γ₂ := by
  rw [section4LowerBound_def]
  let g : ℕ → ℝ := fun p ↦ if p ∉ S ∧ ¬ ((p : ℝ) ^ 2 ≤ γ₂) then 1 - γ₂ / (p : ℝ) ^ 2 else 1
  have hg_pos_le : ∀ p, p.Prime → 0 < g p ∧ g p ≤ 1 := fun p hp ↦ by
    dsimp [g]
    split_ifs with hcond
    · have hlt : γ₂ < (p : ℝ) ^ 2 := not_le.mp hcond.2
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
      have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := pow_pos hp_pos 2
      exact ⟨sub_pos.mpr ((div_lt_one hp2_pos).mpr hlt), sub_le_self 1 (by positivity)⟩
    · exact ⟨zero_lt_one, le_rfl⟩
  have hg_Icc : ∀ p, p.Prime → 0 ≤ g p ∧ g p ≤ 1 :=
    fun p hp ↦ ⟨(hg_pos_le p hp).1.le, (hg_pos_le p hp).2⟩
  have hprod1_pos : 0 < eulerPrimeProd g := by
    let B : ℕ := ⌊2 * γ₂⌋₊ + 1
    let T₀ : Finset ℕ := Nat.primesBelow (B + 1)
    have hT₀ : ∀ p ∈ T₀, p.Prime := fun _ hp ↦ (Nat.mem_primesBelow.mp hp).2
    rw [eulerPrimeProd_eq_prod_mul_compl hT₀ hg_Icc]
    have hpref_pos : 0 < ∏ p ∈ T₀, g p := Finset.prod_pos fun p hp ↦ (hg_pos_le p (hT₀ p hp)).1
    let gTail : ℕ → ℝ := fun p ↦ if p ∉ T₀ then g p else 1
    have hgTail_Icc : ∀ p, p.Prime → 0 ≤ gTail p ∧ gTail p ≤ 1 := fun p hp ↦ by
      by_cases hpT₀ : p ∈ T₀ <;> simp [gTail, hpT₀, hg_Icc p hp]
    have hB_gt : 2 * γ₂ < (B : ℝ) := by
      dsimp [B]; exact_mod_cast Nat.lt_floor_add_one (2 * γ₂)
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have htail_ge : (1 / 2 : ℝ) ≤ eulerPrimeProd gTail := by
      refine ge_of_tendsto (tendsto_prod_primesBelow_eulerPrimeProd hgTail_Icc)
        (Eventually.of_forall fun n ↦ ?_)
      let u : ℕ → ℝ := fun p ↦ if p ∉ T₀ then γ₂ / (p : ℝ) ^ 2 else 0
      have hu_Icc : ∀ p ∈ Nat.primesBelow n, 0 ≤ u p ∧ u p ≤ 1 := fun p hp ↦ by
        by_cases hpT₀ : p ∈ T₀
        · simp [u, hpT₀]
        · simp only [u, hpT₀, not_false_eq_true, ↓reduceIte]
          have hp_pr := (Nat.mem_primesBelow.mp hp).2
          have hpB : B + 1 ≤ p := not_lt.mp fun hlt ↦ hpT₀ (Nat.mem_primesBelow.mpr ⟨hlt, hp_pr⟩)
          have hp_r : (B : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hpB
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.pos
          have hγ_le : γ₂ ≤ (p : ℝ) ^ 2 := by nlinarith
          exact ⟨by positivity, div_le_one_of_le₀ hγ_le (by positivity)⟩
      have hu_le_g : ∀ p ∈ Nat.primesBelow n, 1 - u p ≤ gTail p := fun p _ ↦ by
        by_cases hpT₀ : p ∈ T₀
        · simp [u, gTail, hpT₀]
        · simp only [u, gTail, g, hpT₀, not_false_eq_true, ↓reduceIte]
          split_ifs
          · exact le_rfl
          · exact sub_le_self 1 (by positivity)
      have hprod_ge : 1 - ∑ p ∈ Nat.primesBelow n, u p ≤ ∏ p ∈ Nat.primesBelow n, gTail p :=
        (one_sub_sum_le_prod_one_sub _ u hu_Icc).trans
          (finset_prod_le_prod (Nat.primesBelow n) (fun p ↦ 1 - u p) gTail
            (fun p hp ↦ sub_nonneg.mpr (hu_Icc p hp).2) hu_le_g)
      let J : Finset ℕ := (Nat.primesBelow n).filter (· ∉ T₀)
      have hsum_eq : ∑ p ∈ Nat.primesBelow n, u p = γ₂ * ∑ p ∈ J, 1 / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        by_cases hpT₀ : p ∈ T₀
        · simp [u, hpT₀]
        · simp only [u, hpT₀, not_false_eq_true, ↓reduceIte]; ring
      have hJ_sub : J ⊆ (Finset.range n).image (fun k ↦ k + B + 1) := fun p hpJ ↦ by
        rcases Finset.mem_filter.mp hpJ with ⟨hpn, hpT₀⟩
        rcases Nat.mem_primesBelow.mp hpn with ⟨hp_lt, hp_pr⟩
        have hpB : B + 1 ≤ p := not_lt.mp fun hlt ↦ hpT₀ (Nat.mem_primesBelow.mpr ⟨hlt, hp_pr⟩)
        exact Finset.mem_image.mpr ⟨p - (B + 1), Finset.mem_range.mpr (by omega), by omega⟩
      have hsumJ_le : ∑ p ∈ J, 1 / (p : ℝ) ^ 2 ≤ 1 / (B : ℝ) := by
        calc ∑ p ∈ J, 1 / (p : ℝ) ^ 2
            ≤ ∑ p ∈ (Finset.range n).image (fun k ↦ k + B + 1), 1 / (p : ℝ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hJ_sub fun _ _ _ ↦ by positivity
          _ = ∑ k ∈ Finset.range n, 1 / ((k + B + 1 : ℕ) : ℝ) ^ 2 :=
              Finset.sum_image fun _ _ _ _ h ↦ by omega
          _ ≤ 1 / (B : ℝ) := sum_range_inv_sq_tail_le (Nat.succ_pos _) n
      have hsum_le_half : ∑ p ∈ Nat.primesBelow n, u p ≤ 1 / 2 := by
        rw [hsum_eq]
        calc γ₂ * ∑ p ∈ J, 1 / (p : ℝ) ^ 2
            ≤ γ₂ * (1 / (B : ℝ)) := mul_le_mul_of_nonneg_left hsumJ_le hγ₂
          _ = γ₂ / (B : ℝ) := mul_one_div _ _
          _ ≤ 1 / 2 := (div_le_iff₀ hB_pos).mpr (by linarith)
      linarith
    exact mul_pos hpref_pos (lt_of_lt_of_le (by norm_num) htail_ge)
  have hprod2_pos : 0 < ∏ p ∈ omegaSet S γ₂ ∪ sigmaOne d S, (1 / (p : ℝ) ^ (2 * d)) := by
    refine Finset.prod_pos fun p hp ↦ ?_
    have hp_pr : p.Prime := (Finset.mem_union.mp hp).elim
      (fun h ↦ (mem_omegaSet_iff.mp h).1) (fun h ↦ hS p (mem_sigmaOne_iff.mp h).1)
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
    positivity
  have hprod3_pos : 0 < ∏ p ∈ sigmaTwo d S,
      (((p : ℝ) ^ (2 * d + 2) - 2 * (d : ℝ) * (p : ℝ) ^ (2 * d + 1)) /
        ((p : ℝ) ^ (2 * d + 2) - 1)) :=
    Finset.prod_pos fun p hp ↦
      sigmaTwoFactor_pos hd (hS p (mem_sigmaTwo_iff.mp hp).1) (mem_sigmaTwo_iff.mp hp).2
  exact mul_pos (mul_pos hprod1_pos hprod2_pos) hprod3_pos

private lemma section4LowerBound_le_eulerPrimeProd {d m : ℕ} (hd : 2 ≤ d) (hm_ge : 2 ≤ m)
    (hm_le : m ≤ 2 * d) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {γ₂ : ℝ} (hγ₂ : 0 ≤ γ₂)
    (hbd : ∀ (k p : ℕ), 2 ≤ k → k ≤ 2 * d → p.Prime →
      localProjDensity d p (notDivResLocus d p k)ᶜ ≤ γ₂ / (p : ℝ) ^ 2) :
    section4LowerBound d S γ₂ ≤
      eulerPrimeProd (fun p ↦ localProjDensity d p
        (if p ∈ S then goodReductionLocus d p else notDivResLocus d p m)) := by
  let f : ℕ → ℝ := fun p ↦
    localProjDensity d p (if p ∈ S then goodReductionLocus d p else notDivResLocus d p m)
  have hf_Icc : ∀ p, p.Prime → 0 ≤ f p ∧ f p ≤ 1 :=
    fun p _ ↦ localProjDensity_mem_Icc d p _
  let T₁ : Finset ℕ := omegaSet S γ₂ ∪ sigmaOne d S
  let T₂ : Finset ℕ := sigmaTwo d S
  have hdisj : Disjoint T₁ T₂ := by
    refine Finset.disjoint_left.mpr fun p hp1 hp2 ↦ ?_
    rcases mem_sigmaTwo_iff.mp hp2 with ⟨hpS, hge⟩
    rcases Finset.mem_union.mp hp1 with hω | hσ₁
    · exact (mem_omegaSet_iff.mp hω).2.1 hpS
    · have hlt := (mem_sigmaOne_iff.mp hσ₁).2; omega
  have hT_prime : ∀ p ∈ T₁ ∪ T₂, p.Prime := fun p hp ↦ by
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · exact (Finset.mem_union.mp hp1).elim
        (fun h ↦ (mem_omegaSet_iff.mp h).1) (fun h ↦ hS p (mem_sigmaOne_iff.mp h).1)
    · exact hS p (mem_sigmaTwo_iff.mp hp2).1
  rw [eulerPrimeProd_eq_prod_mul_compl hT_prime hf_Icc, Finset.prod_union hdisj,
    section4LowerBound_def]
  have hrew : (∏ p ∈ T₁, f p) * (∏ p ∈ T₂, f p) *
      eulerPrimeProd (fun p ↦ if p ∉ T₁ ∪ T₂ then f p else 1) =
      eulerPrimeProd (fun p ↦ if p ∉ T₁ ∪ T₂ then f p else 1) *
        (∏ p ∈ T₁, f p) * (∏ p ∈ T₂, f p) := by ring
  rw [hrew]
  let g : ℕ → ℝ := fun p ↦ if p ∉ S ∧ ¬ ((p : ℝ) ^ 2 ≤ γ₂) then 1 - γ₂ / (p : ℝ) ^ 2 else 1
  have hg_Icc : ∀ p, p.Prime → 0 ≤ g p ∧ g p ≤ 1 := fun p _ ↦ by
    dsimp [g]
    split_ifs with hcond
    · have hlt : γ₂ < (p : ℝ) ^ 2 := not_le.mp hcond.2
      exact ⟨sub_nonneg.mpr (div_le_one_of_le₀ hlt.le (by positivity)),
        sub_le_self 1 (by positivity)⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hfCompl_Icc : ∀ p, p.Prime →
      0 ≤ (if p ∉ T₁ ∪ T₂ then f p else 1) ∧ (if p ∉ T₁ ∪ T₂ then f p else 1) ≤ 1 :=
    fun p hp ↦ by by_cases hpT : p ∈ T₁ ∪ T₂ <;> simp [hpT, hf_Icc p hp]
  have hle1 : eulerPrimeProd g ≤ eulerPrimeProd (fun p ↦ if p ∉ T₁ ∪ T₂ then f p else 1) := by
    refine eulerPrimeProd_mono hg_Icc hfCompl_Icc fun p hp ↦ ?_
    have hmem_iff : p ∈ T₁ ∪ T₂ ↔ p ∈ S ∨ (p : ℝ) ^ 2 ≤ γ₂ := by
      simp only [T₁, T₂, Finset.mem_union, mem_omegaSet_iff, mem_sigmaOne_iff, mem_sigmaTwo_iff]
      refine ⟨?_, ?_⟩
      · rintro ((⟨_, _, hle⟩ | ⟨hpS, _⟩) | ⟨hpS, _⟩)
        · exact Or.inr hle
        · exact Or.inl hpS
        · exact Or.inl hpS
      · rintro (hpS | hle)
        · by_cases hlt : p < 2 * d
          · exact Or.inl (Or.inr ⟨hpS, hlt⟩)
          · exact Or.inr ⟨hpS, not_lt.mp hlt⟩
        · by_cases hpS : p ∈ S
          · by_cases hlt : p < 2 * d
            · exact Or.inl (Or.inr ⟨hpS, hlt⟩)
            · exact Or.inr ⟨hpS, not_lt.mp hlt⟩
          · exact Or.inl (Or.inl ⟨hp, hpS, hle⟩)
    have hnot_iff : p ∉ T₁ ∪ T₂ ↔ p ∉ S ∧ ¬ ((p : ℝ) ^ 2 ≤ γ₂) := by
      rw [hmem_iff, not_or]
    dsimp [g]
    by_cases hcond : p ∉ S ∧ ¬ ((p : ℝ) ^ 2 ≤ γ₂)
    · have hnotT : p ∉ T₁ ∪ T₂ := hnot_iff.mpr hcond
      simp only [hcond, hnotT, not_false_eq_true, ↓reduceIte]
      dsimp [f]
      simp only [hcond.1, ↓reduceIte]
      have hcompl := localProjDensity_compl
        (isDefinedByLocalConditionAt_notDivResLocus (d := d) (k := m) (by omega) hp)
      have hle_c := hbd m p hm_ge hm_le hp
      linarith
    · have hmemT : p ∈ T₁ ∪ T₂ := not_not.mp fun hn ↦ hcond (hnot_iff.mp hn)
      simp only [hcond, hmemT, not_true_eq_false, ↓reduceIte, le_refl]
  have hle2 : (∏ p ∈ T₁, (1 / (p : ℝ) ^ (2 * d))) ≤ ∏ p ∈ T₁, f p := by
    refine finset_prod_le_prod T₁ _ f (fun _ _ ↦ by positivity) fun p hp ↦ ?_
    rcases Finset.mem_union.mp hp with hω | hσ₁
    · rcases mem_omegaSet_iff.mp hω with ⟨hp_pr, hpS, _⟩
      dsimp [f]; simp only [hpS, ↓reduceIte]
      refine (localProjDensity_goodReductionLocus_ge_inv_pow hd hp_pr).trans ?_
      rw [goodReductionLocus_def]
      exact localProjDensity_notDivResLocus_mono le_rfl (by omega) hm_le hp_pr
    · rcases mem_sigmaOne_iff.mp hσ₁ with ⟨hpS, _⟩
      dsimp [f]; simp only [hpS, ↓reduceIte]
      exact localProjDensity_goodReductionLocus_ge_inv_pow hd (hS p hpS)
  have hle3 : (∏ p ∈ T₂,
      (((p : ℝ) ^ (2 * d + 2) - 2 * (d : ℝ) * (p : ℝ) ^ (2 * d + 1)) /
        ((p : ℝ) ^ (2 * d + 2) - 1))) ≤ ∏ p ∈ T₂, f p := by
    refine finset_prod_le_prod T₂ _ f
      (fun p hp ↦ (sigmaTwoFactor_pos hd (hS p (mem_sigmaTwo_iff.mp hp).1)
        (mem_sigmaTwo_iff.mp hp).2).le)
      (fun p hp ↦ ?_)
    rcases mem_sigmaTwo_iff.mp hp with ⟨hpS, _⟩
    dsimp [f]; simp only [hpS, ↓reduceIte]
    exact (localProjDensity_goodReductionLocus_ge_sub hd (hS p hpS)).1
  have hnn1 : 0 ≤ eulerPrimeProd g := (eulerPrimeProd_mem_Icc hg_Icc).1
  have hnn2 : 0 ≤ ∏ p ∈ T₁, (1 / (p : ℝ) ^ (2 * d)) :=
    Finset.prod_nonneg fun _ _ ↦ by positivity
  have hnn3 : 0 ≤ ∏ p ∈ T₂,
      (((p : ℝ) ^ (2 * d + 2) - 2 * (d : ℝ) * (p : ℝ) ^ (2 * d + 1)) /
        ((p : ℝ) ^ (2 * d + 2) - 1)) :=
    Finset.prod_nonneg fun p hp ↦ (sigmaTwoFactor_pos hd (hS p (mem_sigmaTwo_iff.mp hp).1)
      (mem_sigmaTwo_iff.mp hp).2).le
  exact mul_le_mul (mul_le_mul hle1 hle2 hnn2 (hnn1.trans hle1)) hle3 hnn3
    (mul_nonneg (hnn1.trans hle1) (hnn2.trans hle2))

/-- Parametric form of Theorem 4.17: for any `γ₂ ≥ 0` bounding `π((𝒩_p^{(k)})ᶜ) ≤ γ₂ / p^2` across
`2 ≤ k ≤ 2d`, `section4LowerBound d S γ₂ ≤ heightDensity d (WSigma d S)`
(`v5_Submitted.tex:1013-1026`). -/
theorem section4LowerBound_le_heightDensity_WSigma {d : ℕ} (hd : 2 ≤ d) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) {γ₂ : ℝ} (hγ₂ : 0 ≤ γ₂)
    (hbd : ∀ (k p : ℕ), 2 ≤ k → k ≤ 2 * d → p.Prime →
      localProjDensity d p (notDivResLocus d p k)ᶜ ≤ γ₂ / (p : ℝ) ^ 2) :
    section4LowerBound d S γ₂ ≤ heightDensity d (WSigma d S) := by
  rw [(hasHeightDensity_WSigma hd hS).heightDensity_eq]
  exact section4LowerBound_le_eulerPrimeProd hd (by omega) le_rfl hS hγ₂ hbd

/-- Theorem 4.17: for `d ≥ 2` and any finite set `S` of primes, there exists `γ₂ > 0` such that
`0 < section4LowerBound d S γ₂ ≤ heightDensity d (WSigma d S)` (`v5_Submitted.tex:1013-1026`). -/
theorem heightDensity_WSigma_ge {d : ℕ} (hd : 2 ≤ d) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∃ γ₂ : ℝ, 0 < γ₂ ∧ 0 < section4LowerBound d S γ₂ ∧
      section4LowerBound d S γ₂ ≤ heightDensity d (WSigma d S) := by
  obtain ⟨γ₂, hγ₂_pos, hbd⟩ := exists_pos_localProjDensity_notDivResLocus_compl_le hd
  exact ⟨γ₂, hγ₂_pos, section4LowerBound_pos hd hS hγ₂_pos.le,
    section4LowerBound_le_heightDensity_WSigma hd hS hγ₂_pos.le hbd⟩

/-- Parametric form of Theorem 4.18: for any `γ₂ ≥ 0` bounding `π((𝒩_p^{(k)})ᶜ) ≤ γ₂ / p^2` across
`2 ≤ k ≤ 2d`, `section4LowerBound d S γ₂ ≤ weakBoxDensity d i (VSigma d S)`
(`v5_Submitted.tex:1028-1035`). -/
theorem section4LowerBound_le_weakBoxDensity_VSigma {d : ℕ} (hd : 2 ≤ d) (i : Fin (2 * d + 2))
    {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {γ₂ : ℝ} (hγ₂ : 0 ≤ γ₂)
    (hbd : ∀ (k p : ℕ), 2 ≤ k → k ≤ 2 * d → p.Prime →
      localProjDensity d p (notDivResLocus d p k)ᶜ ≤ γ₂ / (p : ℝ) ^ 2) :
    section4LowerBound d S γ₂ ≤ weakBoxDensity d i (VSigma d S) := by
  rw [(hasWeakBoxDensity_VSigma hd i hS).weakBoxDensity_eq]
  exact section4LowerBound_le_eulerPrimeProd hd hd (by omega) hS hγ₂ hbd

/-- Theorem 4.18: for `d ≥ 2`, every coordinate `i : Fin (2 * d + 2)`, and any finite set `S` of
primes, there exists `γ₂ > 0` such that
`0 < section4LowerBound d S γ₂ ≤ weakBoxDensity d i (VSigma d S)` (`v5_Submitted.tex:1028-1035`). -/
theorem weakBoxDensity_VSigma_ge {d : ℕ} (hd : 2 ≤ d) (i : Fin (2 * d + 2)) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    ∃ γ₂ : ℝ, 0 < γ₂ ∧ 0 < section4LowerBound d S γ₂ ∧
      section4LowerBound d S γ₂ ≤ weakBoxDensity d i (VSigma d S) := by
  obtain ⟨γ₂, hγ₂_pos, hbd⟩ := exists_pos_localProjDensity_notDivResLocus_compl_le hd
  exact ⟨γ₂, hγ₂_pos, section4LowerBound_pos hd hS hγ₂_pos.le,
    section4LowerBound_le_weakBoxDensity_VSigma hd i hS hγ₂_pos.le hbd⟩

/-! ### 4. Headline Theorem A and Theorem B -/

/-- Locus in `ℛ^{(d)} ⊆ ℙ^{2d+1}(ℚ)` of degree-`d` rational maps over `ℚ` having good reduction at
all `p ∈ S` and globally minimal resultant (`v5_Submitted.tex:268-269, 278-279`). -/
def goodMinimalLocus (d : ℕ) (S : Finset ℕ) : Set (ProjCoeffSpace d) :=
  {P | ∃ hP : P ∈ ratMapLocus d,
    (∀ p ∈ S, HasGoodReductionAt p (locusToRatMap ⟨P, hP⟩)) ∧
      IsGloballyMinimal (locusToRatMap ⟨P, hP⟩)}

theorem goodMinimalLocus_def (d : ℕ) (S : Finset ℕ) :
    goodMinimalLocus d S =
      {P | ∃ hP : P ∈ ratMapLocus d,
        (∀ p ∈ S, HasGoodReductionAt p (locusToRatMap ⟨P, hP⟩)) ∧
          IsGloballyMinimal (locusToRatMap ⟨P, hP⟩)} :=
  rfl

@[simp]
theorem mem_goodMinimalLocus_iff {d : ℕ} {S : Finset ℕ} {P : ProjCoeffSpace d} :
    P ∈ goodMinimalLocus d S ↔
      ∃ hP : P ∈ ratMapLocus d,
        (∀ p ∈ S, HasGoodReductionAt p (locusToRatMap ⟨P, hP⟩)) ∧
          IsGloballyMinimal (locusToRatMap ⟨P, hP⟩) :=
  Iff.rfl

/-- When `d ≥ 1` is odd, every point in `WSigma d S` belongs to `goodMinimalLocus d S`
(`v5_Submitted.tex:265, 738-741`). -/
theorem WSigma_subset_goodMinimalLocus {d : ℕ} (hd : 1 ≤ d) (hodd : Odd d) (S : Finset ℕ) :
    WSigma d S ⊆ goodMinimalLocus d S := fun P hP ↦ by
  obtain ⟨_, hmin, hgood⟩ := isGloballyMinimal_of_mem_WSigma hd hodd hP
  exact ⟨WSigma_subset_ratMapLocus d S hP, hgood, hmin⟩

/-- For `d ≥ 1`, every point in `VSigma d S` belongs to `goodMinimalLocus d S`
(`v5_Submitted.tex:276, 738-741`). -/
theorem VSigma_subset_goodMinimalLocus {d : ℕ} (hd : 1 ≤ d) (S : Finset ℕ) :
    VSigma d S ⊆ goodMinimalLocus d S := fun P hP ↦ by
  obtain ⟨_, hmin, hgood⟩ := isGloballyMinimal_of_mem_VSigma hd hP
  exact ⟨VSigma_subset_ratMapLocus d S hP, hgood, hmin⟩

private lemma projBoxRatio_mono (d : ℕ) {A B : Set (ProjCoeffSpace d)} (hAB : A ⊆ B)
    (r : Fin (2 * d + 2) → ℝ) :
    projBoxRatio d A r ≤ projBoxRatio d B r := by
  rw [projBoxRatio_def, projBoxRatio_def]
  gcongr
  rw [projBoxCount_def, projBoxCount_def]
  exact Nat.card_mono (finite_projBoxSlice B r) fun P hP ↦ ⟨hAB hP.1, hP.2⟩

/-- Monotonicity of `lowerHeightDensity` with respect to set inclusion. -/
theorem lowerHeightDensity_mono (d : ℕ) {A B : Set (ProjCoeffSpace d)} (hAB : A ⊆ B) :
    lowerHeightDensity d A ≤ lowerHeightDensity d B := by
  rw [lowerHeightDensity_def, lowerHeightDensity_def]
  refine liminf_mono_of_bounded
    (Eventually.of_forall fun x ↦ by
      rw [projHeightRatio_eq_projBoxRatio_const]; exact projBoxRatio_mem_Icc d A _)
    (Eventually.of_forall fun x ↦ by
      rw [projHeightRatio_eq_projBoxRatio_const]; exact projBoxRatio_mem_Icc d B _)
    (Eventually.of_forall fun x ↦ by
      rw [projHeightRatio_eq_projBoxRatio_const, projHeightRatio_eq_projBoxRatio_const]
      exact projBoxRatio_mono d hAB _)

private lemma inner_projBoxRatio_liminf_mem_Icc (d : ℕ) (i : Fin (2 * d + 2))
    (𝒯 : Set (ProjCoeffSpace d)) (rHat : {j : Fin (2 * d + 2) // j ≠ i} → ℝ) :
    0 ≤ Filter.liminf (fun rn ↦ projBoxRatio d 𝒯 (spliceVec i rHat rn)) Filter.atTop ∧
      Filter.liminf (fun rn ↦ projBoxRatio d 𝒯 (spliceVec i rHat rn)) Filter.atTop ≤ 1 := by
  have hi := isBoundedUnder_of_eventually_Icc (f := Filter.atTop)
    (Eventually.of_forall fun rn ↦ projBoxRatio_mem_Icc d 𝒯 (spliceVec i rHat rn))
  exact ⟨le_liminf_of_le hi.2.2.2
      (Eventually.of_forall fun _ ↦ (projBoxRatio_mem_Icc d 𝒯 _).1),
    (liminf_le_limsup hi.1 hi.2.1).trans
      (limsup_le_of_le hi.2.2.1 (Eventually.of_forall fun _ ↦ (projBoxRatio_mem_Icc d 𝒯 _).2))⟩

/-- Monotonicity of `lowerWeakBoxDensity` with respect to set inclusion. -/
theorem lowerWeakBoxDensity_mono (d : ℕ) (i : Fin (2 * d + 2)) {A B : Set (ProjCoeffSpace d)}
    (hAB : A ⊆ B) :
    lowerWeakBoxDensity d i A ≤ lowerWeakBoxDensity d i B := by
  rw [lowerWeakBoxDensity_def, lowerWeakBoxDensity_def]
  refine liminf_mono_of_bounded
    (Eventually.of_forall (inner_projBoxRatio_liminf_mem_Icc d i A))
    (Eventually.of_forall (inner_projBoxRatio_liminf_mem_Icc d i B))
    (Eventually.of_forall fun rHat ↦
      liminf_mono_of_bounded
        (Eventually.of_forall fun rn ↦ projBoxRatio_mem_Icc d A (spliceVec i rHat rn))
        (Eventually.of_forall fun rn ↦ projBoxRatio_mem_Icc d B (spliceVec i rHat rn))
        (Eventually.of_forall fun rn ↦ projBoxRatio_mono d hAB (spliceVec i rHat rn)))

/-- Theorem A: for every odd integer `d ≥ 3` and finite set `S` of primes,
(1) every map in `WSigma d S` has good reduction at all `p ∈ S` and globally minimal resultant,
(2) `WSigma d S` has strictly positive height density `v > 0` (both in `ℙ^{2d+1}(ℚ)` and relative
to `ℛ^{(d)}`), and (3) a strictly positive proportion (`lowerHeightDensity > 0`) of degree-`d`
rational maps have good reduction at all `p ∈ S` and globally minimal resultant
(`v5_Submitted.tex:262-269`). -/
theorem theorem_A {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    WSigma d S ⊆ goodMinimalLocus d S ∧
      (∃ v : ℝ, 0 < v ∧ HasHeightDensity d (WSigma d S) v ∧
        Filter.Tendsto (ratMapHeightRatio d (WSigma d S)) Filter.atTop (𝓝 v)) ∧
      0 < lowerHeightDensity d (goodMinimalLocus d S) ∧
      0 < Filter.liminf (ratMapHeightRatio d (goodMinimalLocus d S)) Filter.atTop := by
  have hd2 : 2 ≤ d := by omega
  have hsub : WSigma d S ⊆ goodMinimalLocus d S :=
    WSigma_subset_goodMinimalLocus (by omega) hodd S
  have hdens := hasHeightDensity_WSigma hd2 hS
  obtain ⟨γ₂, _, hlb_pos, hlb_le⟩ := heightDensity_WSigma_ge hd2 hS
  have hv_pos : 0 < eulerPrimeProd (fun p ↦ localProjDensity d p (wLocalFamily d S p)) := by
    rwa [hdens.heightDensity_eq] at hlb_le |> lt_of_lt_of_le hlb_pos
  have hrat_tendsto := (hasHeightDensity_iff_tendsto_ratMapHeightRatio hd2
    (WSigma_subset_ratMapLocus d S) _).mp hdens
  have hlow_W : lowerHeightDensity d (WSigma d S) =
      eulerPrimeProd (fun p ↦ localProjDensity d p (wLocalFamily d S p)) :=
    hdens.liminf_eq
  have hlow_pos : 0 < lowerHeightDensity d (goodMinimalLocus d S) :=
    lt_of_lt_of_le (hlow_W.symm ▸ hv_pos) (lowerHeightDensity_mono d hsub)
  refine ⟨hsub, ⟨_, hv_pos, hdens, hrat_tendsto⟩, hlow_pos, ?_⟩
  rwa [(ratMapHeightRatio_liminf_limsup_eq hd2 (goodMinimalLocus d S)).1]

/-- Theorem B: for every integer `d ≥ 2`, coordinate `i : Fin (2 * d + 2)`, and
finite set `S` of primes, (1) every map in `VSigma d S` has good reduction at all `p ∈ S` and
globally minimal resultant, (2) `VSigma d S` has strictly positive `i`-th weak box density `v > 0`
(both in `ℙ^{2d+1}(ℚ)` and relative to `ℛ^{(d)}`), and (3) a strictly positive proportion
(`lowerWeakBoxDensity > 0`) of degree-`d` rational maps have good reduction at all `p ∈ S` and
globally minimal resultant (`v5_Submitted.tex:273-279`). -/
theorem theorem_B {d : ℕ} (hd : 2 ≤ d) (i : Fin (2 * d + 2)) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    VSigma d S ⊆ goodMinimalLocus d S ∧
      (∃ v : ℝ, 0 < v ∧ HasWeakBoxDensity d i (VSigma d S) v ∧
        Filter.liminf
          (fun rHat ↦ Filter.liminf
            (fun rn ↦ ratMapBoxRatio d (VSigma d S) (spliceVec i rHat rn)) Filter.atTop)
          (hatBoxFilter (2 * d + 2) i) = v ∧
        Filter.limsup
          (fun rHat ↦ Filter.limsup
            (fun rn ↦ ratMapBoxRatio d (VSigma d S) (spliceVec i rHat rn)) Filter.atTop)
          (hatBoxFilter (2 * d + 2) i) = v) ∧
      0 < lowerWeakBoxDensity d i (goodMinimalLocus d S) ∧
      0 < Filter.liminf
        (fun rHat ↦ Filter.liminf
          (fun rn ↦ ratMapBoxRatio d (goodMinimalLocus d S) (spliceVec i rHat rn)) Filter.atTop)
        (hatBoxFilter (2 * d + 2) i) := by
  have hsub : VSigma d S ⊆ goodMinimalLocus d S := VSigma_subset_goodMinimalLocus (by omega) S
  have hdens := hasWeakBoxDensity_VSigma hd i hS
  obtain ⟨γ₂, _, hlb_pos, hlb_le⟩ := weakBoxDensity_VSigma_ge hd i hS
  have hv_pos : 0 < eulerPrimeProd (fun p ↦ localProjDensity d p (vLocalFamily d S p)) := by
    have hle := hlb_le
    rw [hdens.weakBoxDensity_eq] at hle
    exact lt_of_lt_of_le hlb_pos hle
  have hrat_V := ratMapBoxRatio_densities_eq d i (VSigma d S)
  have hlow_pos : 0 < lowerWeakBoxDensity d i (goodMinimalLocus d S) :=
    lt_of_lt_of_le (hdens.1.symm ▸ hv_pos) (lowerWeakBoxDensity_mono d i hsub)
  refine ⟨hsub, ⟨_, hv_pos, hdens, hrat_V.2.2.1.trans hdens.1, hrat_V.2.2.2.trans hdens.2⟩,
    hlow_pos, ?_⟩
  rwa [(ratMapBoxRatio_densities_eq d i (goodMinimalLocus d S)).2.2.1]

end Papers.arxiv_2408_15648
