module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuzana Masáková, Edita Pelantová,
   "Periodicity and pure periodicity in alternate base systems", arXiv:2402.01367v1,
   https://arxiv.org/abs/2402.01367v1, DOI: https://doi.org/10.1007/s40993-024-00542-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01367.AlternateBase
public import Papers.arxiv_2402_01367.QuadraticRewriting

import Papers.arxiv_2402_01367.FinitenessSufficiency
import Papers.arxiv_2402_01367.PisotPeriodicity
import Papers.arxiv_2402_01367.ShiftedQuadratic

/-!
# Rényi Pure-Periodicity Corollaries, Shifted Quadratic Bases, and Joint Domain Witnesses

This module formalizes Theorem 2 (`\cite{A98}`, Akiyama's `p = 1` Rényi pure-periodicity theorem),
the shifted quadratic corollaries (`HasPurePeriodicity (altShift (quadAltBase m) i)` and
`purePeriodicitySup (altShift (quadAltBase m) 1) ∈ (0, 1 / 2]`), and joint intended-domain witnesses
certifying simultaneous satisfiability of all main theorems on `quadAltBase m` (`1 ≤ m`) and at
`m = 2` for `main.tex` (`arXiv:2402.01367`).

## Main declarations

* `Papers.«arxiv-2402.01367».isPisotUnit_of_hasPurePeriodicity_singleton`
* `Papers.«arxiv-2402.01367».hasPurePeriodicity_singleton_of_isPisotUnit`
* `Papers.«arxiv-2402.01367».hasPurePeriodicity_altShift_quadAltBase`
* `Papers.«arxiv-2402.01367».purePeriodicitySup_altShift_quadAltBase_mem_Ioc`
* `Papers.«arxiv-2402.01367».purePeriodicitySup_altShift_quadAltBase_ne`
* `Papers.«arxiv-2402.01367».quadAltBase_joint_main_theorems_witness`
* `Papers.«arxiv-2402.01367».quadAltBase_two_joint_witness`

## Source correspondence

- `main.tex` (`arXiv:2402.01367`), Section 1, Theorem 2
  (`\cite{A98}`, lines 153–155):
  `Papers.«arxiv-2402.01367».isPisotUnit_of_hasPurePeriodicity_singleton`,
  `Papers.«arxiv-2402.01367».hasPurePeriodicity_singleton_of_isPisotUnit`.
- `main.tex` (`arXiv:2402.01367`), Section 1 (line 173) and Remark 16
  (`\label{rem:comments}`, lines 943 and 954):
  `Papers.«arxiv-2402.01367».hasPurePeriodicity_altShift_quadAltBase`,
  `Papers.«arxiv-2402.01367».purePeriodicitySup_altShift_quadAltBase_mem_Ioc`,
  `Papers.«arxiv-2402.01367».purePeriodicitySup_altShift_quadAltBase_ne`.
- `main.tex` (`arXiv:2402.01367`), Theorem 1
  (`\label{thm:PKreczman}`), Theorem A (`\label{thm:SchmidtLepsi}`), Theorem B
  (`\label{thm:necessary}`), Theorem C (`\label{thm:sufficient}`), Proposition 14
  (`\label{pro:gama1}`), and Section 6 (`m = 2`):
  `Papers.«arxiv-2402.01367».quadAltBase_joint_main_theorems_witness`,
  `Papers.«arxiv-2402.01367».quadAltBase_two_joint_witness`.
-/

public section

namespace Papers.arxiv_2402_01367

open Numeration Polynomial
open scoped ComplexOrder IntermediateField

/-! ### 1. Akiyama's `p = 1` Pure-Periodicity Theorem -/

private lemma isAlternateBase_singleton {β : ℝ} (hβ : 1 < β) : IsAlternateBase ![β] := by
  rw [isAlternateBase_iff]
  intro j
  rw [Subsingleton.elim j 0]
  exact hβ

private lemma altProd_singleton (β : ℝ) : altProd ![β] = β := by
  rw [altProd_def, Fin.prod_univ_one]
  rfl

/-- If `β > 1` and the single-base system `![β]` satisfies `HasPurePeriodicity`, then `β` is a
Pisot unit. -/
theorem isPisotUnit_of_hasPurePeriodicity_singleton {β : ℝ} (hβ : 1 < β)
    (hPP : HasPurePeriodicity ![β]) : β.IsPisotUnit := by
  have hnec := isPisotUnit_or_isSalemUnit_and_mem_adjoin_of_hasPurePeriodicity
    (isAlternateBase_singleton hβ) hPP
  rw [altProd_singleton] at hnec
  obtain ⟨hPisot | hSalem, hmem, hnot_pos⟩ := hnec
  · exact hPisot
  · have halg : IsAlgebraic ℚ β := hSalem.isIntegral.tower_top.isAlgebraic
    have hinv_mem : (β : ℂ)⁻¹ ∈ (minpoly ℚ β).rootSet ℂ :=
      hSalem.isSalem.inv_mem_rootSet_minpoly (ofReal_mem_rootSet_minpoly halg)
    obtain ⟨ψ, hψ_gen⟩ := exists_algHom_of_mem_rootSet halg hinv_mem
    have hβ_pos : 0 < β := zero_lt_one.trans hβ
    have hψ_ne : ψ ≠ canonicalComplexEmbedding β := fun h_eq ↦ by
      have hgen_eq := hψ_gen.symm.trans ((algHom_eq_canonicalComplexEmbedding_iff ψ).mp h_eq)
      rw [← Complex.ofReal_inv] at hgen_eq
      have hreal_eq : β⁻¹ = β := Complex.ofReal_injective hgen_eq
      linarith [inv_lt_one_of_one_lt₀ hβ]
    refine False.elim (hnot_pos ψ hψ_ne fun j ↦ ?_)
    have hsub : (⟨(![β] : Fin 1 → ℝ) j, hmem j⟩ : ℚ⟮β⟯) =
        ⟨β, IntermediateField.mem_adjoin_simple_self ℚ β⟩ := by
      ext
      rw [Subsingleton.elim j 0]
      rfl
    rw [hsub, hψ_gen, ← Complex.ofReal_inv, Complex.pos_iff]
    exact ⟨by simpa using inv_pos.mpr hβ_pos, by simp⟩

/-- If `β` is a Pisot unit and the single-base system `![β]` satisfies `HasFinitenessProperty`,
then `![β]` satisfies `HasPurePeriodicity`. -/
theorem hasPurePeriodicity_singleton_of_isPisotUnit {β : ℝ} (hβ : β.IsPisotUnit)
    (hF : HasFinitenessProperty ![β]) : HasPurePeriodicity ![β] :=
  hasPurePeriodicity_of_hasFinitenessProperty (isAlternateBase_singleton hβ.one_lt) hF
    ((altProd_singleton β).symm ▸ hβ)

/-! ### 2. Shifted Quadratic Alternate Bases and Shift-Dependence of `purePeriodicitySup` -/

/-- For `1 ≤ m` and every shift index `i : ℕ`, the cyclic shift `altShift (quadAltBase m) i` of
`quadAltBase m` satisfies `HasPurePeriodicity`. -/
theorem hasPurePeriodicity_altShift_quadAltBase {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    HasPurePeriodicity (altShift (quadAltBase m) i) :=
  hasPurePeriodicity_altShift_of_hasFinitenessProperty (isAlternateBase_quadAltBase hm)
    (hasFinitenessProperty_quadAltBase hm)
    ((altProd_quadAltBase m).symm ▸ isPisotUnit_quadPisotDelta m) i

/-- For `1 ≤ m`, the pure-periodicity supremum `purePeriodicitySup (altShift (quadAltBase m) 1)`
lies in the half-open interval `(0, 1 / 2]`. -/
theorem purePeriodicitySup_altShift_quadAltBase_mem_Ioc {m : ℕ} (hm : 1 ≤ m) :
    purePeriodicitySup (altShift (quadAltBase m) 1) ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
  ⟨(purePeriodicitySup_mem_Ioc (hasPurePeriodicity_altShift_quadAltBase hm 1)).1,
    purePeriodicitySup_altShift_quadAltBase_le_one_half hm⟩

/-- For `1 ≤ m`, the pure-periodicity supremum of the shifted alternate base
`altShift (quadAltBase m) 1` is strictly different from that of `quadAltBase m`. -/
theorem purePeriodicitySup_altShift_quadAltBase_ne {m : ℕ} (hm : 1 ≤ m) :
    purePeriodicitySup (altShift (quadAltBase m) 1) ≠ purePeriodicitySup (quadAltBase m) := by
  rw [purePeriodicitySup_quadAltBase hm]
  linarith [purePeriodicitySup_altShift_quadAltBase_le_one_half hm]

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses -/

private lemma quadBeta1_ne_quadBeta2 {m : ℕ} (hm : 1 ≤ m) :
    quadBeta1 m ≠ quadBeta2 m := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · intro heq
    have hmul : quadBeta2 1 * quadBeta2 1 = quadPisotDelta 1 := by
      simpa [heq] using quadBeta1_mul_quadBeta2 1
    rw [quadBeta2_def] at hmul
    have hsq := quadPisotDelta_sq_sub 1
    norm_num at hsq
    have h2 : quadPisotDelta 1 = 2 := by linear_combination hsq - hmul
    exact (two_lt_quadPisotDelta (le_rfl : 1 ≤ 1)).ne' h2
  · have hm2_r : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    linarith [(quadBeta1_bounds hm).2, (quadBeta2_bounds m).1]

private lemma irrational_quadPisotDelta (m : ℕ) : Irrational (quadPisotDelta m) := by
  by_contra hnot
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational hnot
  have hdeg : (minpoly ℚ (quadPisotDelta m)).natDegree = 2 := by
    rw [minpoly_rat_quadPisotDelta, (monic_quadPisotPoly m).natDegree_map,
      natDegree_quadPisotPoly]
  rw [hq, show (q : ℝ) = algebraMap ℚ ℝ q from rfl,
    minpoly.eq_X_sub_C_of_algebraMap_inj q (algebraMap ℚ ℝ).injective,
    natDegree_X_sub_C] at hdeg
  omega

private lemma quadAltBase_mem_adjoin (m : ℕ) (j : Fin 2) :
    quadAltBase m j ∈ ℚ⟮altProd (quadAltBase m)⟯ := by
  rw [altProd_quadAltBase]
  fin_cases j
  · simpa using quadBeta1_mem_adjoin m
  · simpa using quadBeta2_mem_adjoin m

private lemma altPerSet_altShift_quadAltBase_eq {m : ℕ} (hm : 1 ≤ m) (i : ℕ) :
    altPerSet (altShift (quadAltBase m) i) = (ℚ⟮quadPisotDelta m⟯ : Set ℝ) ∩ Set.Ico 0 1 := by
  have hper := altPerSet_eq_adjoin_inter_Ico_of_isPisot
    ((isAlternateBase_quadAltBase hm).altShift i)
    (by rw [altProd_altShift, altProd_quadAltBase]; exact isPisot_quadPisotDelta m)
    (fun j ↦ by
      rw [altProd_altShift, altShift_apply]
      exact quadAltBase_mem_adjoin m _)
  rwa [altProd_altShift, altProd_quadAltBase] at hper

/-- For every `1 ≤ m`, the two-periodic quadratic alternate base
`quadAltBase m = ![quadBeta1 m, quadBeta2 m]` has distinct components and irrational product, and
simultaneously satisfies the finiteness property, Pisot-unit product, pure periodicity across
cyclic shifts, rational periodicity in all shifts, the algebraic characterization
`altPerSet (quadAltBase m) = ℚ⟮altProd (quadAltBase m)⟯ ∩ [0, 1)`, non-positivity under every
non-identical complex embedding, `purePeriodicitySup (quadAltBase m) = 1`, and
`purePeriodicitySup (altShift (quadAltBase m) 1) ∈ (0, 1 / 2]`. -/
theorem quadAltBase_joint_main_theorems_witness {m : ℕ} (hm : 1 ≤ m) :
    IsAlternateBase (quadAltBase m) ∧
      quadBeta1 m ≠ quadBeta2 m ∧
      Irrational (altProd (quadAltBase m)) ∧
      HasFinitenessProperty (quadAltBase m) ∧
      (altProd (quadAltBase m)).IsPisotUnit ∧
      HasPurePeriodicity (quadAltBase m) ∧
      HasPurePeriodicity (altShift (quadAltBase m) 1) ∧
      (((↑) '' (Set.univ : Set ℚ)) ∩ Set.Ico (0 : ℝ) 1 ⊆
        ⋂ i : Fin 2, altPerSet (altShift (quadAltBase m) (i : ℕ))) ∧
      altPerSet (quadAltBase m) = (ℚ⟮altProd (quadAltBase m)⟯ : Set ℝ) ∩ Set.Ico 0 1 ∧
      (∃ hmem : ∀ j : Fin 2, quadAltBase m j ∈ ℚ⟮altProd (quadAltBase m)⟯,
        ∀ ψ : ℚ⟮altProd (quadAltBase m)⟯ →ₐ[ℚ] ℂ,
          ψ ≠ canonicalComplexEmbedding (altProd (quadAltBase m)) →
            ¬ ∀ j : Fin 2, (0 : ℂ) < ψ ⟨quadAltBase m j, hmem j⟩) ∧
      purePeriodicitySup (quadAltBase m) = 1 ∧
      purePeriodicitySup (altShift (quadAltBase m) 1) ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
  have hB := isAlternateBase_quadAltBase hm
  have hPP := hasPurePeriodicity_quadAltBase hm
  refine ⟨hB, quadBeta1_ne_quadBeta2 hm, (altProd_quadAltBase m).symm ▸ irrational_quadPisotDelta m,
    hasFinitenessProperty_quadAltBase hm,
    (altProd_quadAltBase m).symm ▸ isPisotUnit_quadPisotDelta m,
    hPP, hasPurePeriodicity_altShift_quadAltBase hm 1, ?_,
    altPerSet_eq_adjoin_inter_Ico_of_isPisot hB
      ((altProd_quadAltBase m).symm ▸ isPisot_quadPisotDelta m) (quadAltBase_mem_adjoin m),
    (isPisotUnit_or_isSalemUnit_and_mem_adjoin_of_hasPurePeriodicity hB hPP).2,
    purePeriodicitySup_quadAltBase hm, purePeriodicitySup_altShift_quadAltBase_mem_Ioc hm⟩
  rintro x ⟨⟨q, -, rfl⟩, hx_Ico⟩
  refine Set.mem_iInter.mpr fun i ↦ ?_
  rw [altPerSet_altShift_quadAltBase_eq hm (i : ℕ)]
  exact ⟨ℚ⟮quadPisotDelta m⟯.algebraMap_mem q, hx_Ico⟩

/-- Concrete specialization of `quadAltBase_joint_main_theorems_witness` at `m = 2`: the explicit
two-periodic alternate base `![(5 + √13) / 6, (1 + √13) / 2]` has fundamental product
`(3 + √13) / 2` and simultaneously satisfies all periodic and purely periodic main theorems with
`purePeriodicitySup B = 1` and `purePeriodicitySup (altShift B 1) ∈ (0, 1 / 2]`. -/
theorem quadAltBase_two_joint_witness :
    let B : Fin 2 → ℝ := ![(5 + Real.sqrt 13) / 6, (1 + Real.sqrt 13) / 2]
    quadAltBase 2 = B ∧
      altProd B = (3 + Real.sqrt 13) / 2 ∧
      IsAlternateBase B ∧
      B 0 ≠ B 1 ∧
      Irrational (altProd B) ∧
      HasFinitenessProperty B ∧
      (altProd B).IsPisotUnit ∧
      HasPurePeriodicity B ∧
      HasPurePeriodicity (altShift B 1) ∧
      (((↑) '' (Set.univ : Set ℚ)) ∩ Set.Ico (0 : ℝ) 1 ⊆
        ⋂ i : Fin 2, altPerSet (altShift B (i : ℕ))) ∧
      altPerSet B = (ℚ⟮altProd B⟯ : Set ℝ) ∩ Set.Ico 0 1 ∧
      (∃ hmem : ∀ j : Fin 2, B j ∈ ℚ⟮altProd B⟯,
        ∀ ψ : ℚ⟮altProd B⟯ →ₐ[ℚ] ℂ,
          ψ ≠ canonicalComplexEmbedding (altProd B) →
            ¬ ∀ j : Fin 2, (0 : ℂ) < ψ ⟨B j, hmem j⟩) ∧
      purePeriodicitySup B = 1 ∧
      purePeriodicitySup (altShift B 1) ∈ Set.Ioc (0 : ℝ) (1 / 2) := by
  intro B
  have hB_eq : quadAltBase 2 = B := by
    rw [quadAltBase_def, quadBeta1_two, quadBeta2_two]
  rw [← hB_eq]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    quadAltBase_joint_main_theorems_witness (by omega : 1 ≤ 2)
  refine ⟨rfl, ?_, h1, ?_, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  · rw [altProd_quadAltBase, quadPisotDelta_two]
  · rwa [quadAltBase_zero, quadAltBase_one]


end Papers.arxiv_2402_01367
