module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qingyang Zhang, "A note on distance
   variance for categorical variables", arXiv:2405.06813 (v1), https://arxiv.org/abs/2405.06813.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06813.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Strict Majorization, Schur-Concavity Criteria, and Classical Entropy Measures

This module formalizes the strict majorization theory, Schur-concavity criteria, axiomatic
remarks, and validity proofs for classical entropy measures in Section 3 of Qingyang Zhang,
*"A note on distance variance for categorical variables"* (`arXiv:2405.06813v1`), building on
`Papers.arxiv_2405_06813.Defs` and `PaperLib.Analysis.Convex.{Majorization,SchurConcave}`:

1. **Strict majorization and Section 3 examples**: characterizations via permutations and prefix
   sums, uniform support chains `uniformPrefixDist`, `uniformDist`, and Examples 1–2.
2. **Strict Schur-concavity criteria and Remarks 1–4**: separable strictly concave sums, first- and
   second-order Marshall–Olkin / Schur–Ostrowski criteria, Remark 1 counterexample to necessity,
   mutual independence of (A1)–(A3) (Remark 2), permutation invariance from continuity + (A3)
   and discontinuous counterexample (Remark 3), and uniform monotonicity, Shannon recursivity, and
   strictly concave D-dispersion (Remark 4).
3. **Classical entropy measures**: validity of Tsallis entropy (`m > 1`), Gini index, Shannon
   entropy, and discrete extropy on the simplex interior (plus failure of `ContDiffOn ℝ 1` for
   extropy on the unconstrained positive orthant).

## Main declarations

* `Papers.arxiv_2405_06813.strictMajorizedBy_iff_not_perm`,
  `Papers.arxiv_2405_06813.strictMajorizedBy_iff_exists_prefixSum_lt`,
  `Papers.arxiv_2405_06813.uniformPrefixDist`, `Papers.arxiv_2405_06813.uniformDist`,
  `Papers.arxiv_2405_06813.uniformPrefixDist_strictMajorizedBy_of_lt`,
  `Papers.arxiv_2405_06813.example1_majorization_repaired`,
  `Papers.arxiv_2405_06813.example2_majorization`
* `Papers.arxiv_2405_06813.strictSchurConcaveOn_sum_of_strictConcaveOn`,
  `Papers.arxiv_2405_06813.strictSchurConcaveOn_of_schurOstrowski`,
  `Papers.arxiv_2405_06813.strictSchurConcaveOn_of_marshallOlkin_secondOrder`,
  `Papers.arxiv_2405_06813.marshallOlkin_firstOrder_le_of_strictSchurConcaveOn`,
  `Papers.arxiv_2405_06813.erratum_remark1_secondOrder_not_necessary`
* `Papers.arxiv_2405_06813.axiomA1_axiomA2_not_axiomA3`,
  `Papers.arxiv_2405_06813.axiomA1_axiomA3_not_axiomA2`,
  `Papers.arxiv_2405_06813.axiomA2_axiomA3_not_axiomA1`,
  `Papers.arxiv_2405_06813.permInvariant_of_continuousOn_of_axiomA3`,
  `Papers.arxiv_2405_06813.exists_axiomA3_not_permInvariant`,
  `Papers.arxiv_2405_06813.uniform_strictMono_of_axiomA3`,
  `Papers.arxiv_2405_06813.shannon_recursivity_eq`,
  `Papers.arxiv_2405_06813.gini_not_recursive`,
  `Papers.arxiv_2405_06813.satisfiesAxiomA3_of_isDDispersion_of_strictConcaveOn`
* `Papers.arxiv_2405_06813.tsallisEntropyInt_isValidSpreadMeasure`,
  `Papers.arxiv_2405_06813.giniIndex_isValidSpreadMeasure`,
  `Papers.arxiv_2405_06813.shannonEntropy_isValidSpreadMeasure`,
  `Papers.arxiv_2405_06813.finiteExtropy_isValidSpreadMeasure`,
  `Papers.arxiv_2405_06813.not_contDiffOn_posOrthant_finiteExtropy`

## Source correspondence

Read against `manuscript.tex` (`arXiv:2405.06813v1`):

* Section 3 (`manuscript.tex:181-198`): `strictMajorizedBy_iff_not_perm`,
  `strictMajorizedBy_iff_exists_prefixSum_lt`, `uniformPrefixDist`, `isProbDist_uniformPrefixDist`,
  `uniformPrefixDist_strictMajorizedBy_of_lt`, `uniformDist`, `example1_majorization_repaired`,
  `example2_majorization`.
* Section 3, Remarks 1–4 (`manuscript.tex:207-225`): `strictSchurConcaveOn_sum_of_strictConcaveOn`,
  `strictSchurConcaveOn_of_schurOstrowski`, `strictSchurConcaveOn_of_marshallOlkin_secondOrder`,
  `marshallOlkin_firstOrder_le_of_strictSchurConcaveOn`,
  `erratum_remark1_secondOrder_not_necessary`, `axiomA1_axiomA2_not_axiomA3`,
  `axiomA1_axiomA3_not_axiomA2`, `axiomA2_axiomA3_not_axiomA1`,
  `permInvariant_of_continuousOn_of_axiomA3`, `exists_axiomA3_not_permInvariant`,
  `uniform_strictMono_of_axiomA3`, `shannon_recursivity_eq`, `gini_not_recursive`,
  `satisfiesAxiomA3_of_isDDispersion_of_strictConcaveOn`.
* Section 3 (`manuscript.tex:227`): `tsallisEntropyInt_isValidSpreadMeasure`,
  `giniIndex_isValidSpreadMeasure`, `shannonEntropy_isValidSpreadMeasure`,
  `finiteExtropy_satisfiesAxiomA1`, `finiteExtropy_contDiffOn_interior_simplex`,
  `finiteExtropy_satisfiesAxiomA3`, `finiteExtropy_isValidSpreadMeasure`,
  `not_contDiffOn_posOrthant_finiteExtropy`.
-/

public section

open Finset Function Filter Topology
open scoped BigOperators

namespace Papers.arxiv_2405_06813

/-! ### 1. Strict majorization and Section 3 examples -/

section StrictMajorization

/-- Strict majorization $\pi \prec_s \pi'$ holds if and only if $\pi \prec \pi'$ and $\pi$ is
not a coordinate permutation of $\pi'$. -/
theorem strictMajorizedBy_iff_not_perm {K : ℕ} (π π' : Fin K → ℝ) :
    StrictMajorizedBy π π' ↔
      TauCeti.MajorizedBy π π' ∧ ¬∃ σ : Equiv.Perm (Fin K), π = π' ∘ σ := by
  rw [strictMajorizedBy_iff, ← TauCeti.majorizedBy_antisymm_iff]; tauto

/-- Strict majorization $\pi \prec_s \pi'$ holds if and only if $\pi \prec \pi'$ and at least one
sorted prefix sum inequality is strict (equivalently, at least one sorted tail-sum inequality
$\sum_{k=i}^K \pi_{(k)} < \sum_{k=i}^K \pi'_{(k)}$ is strict). -/
theorem strictMajorizedBy_iff_exists_prefixSum_lt {K : ℕ} (π π' : Fin K → ℝ) :
    StrictMajorizedBy π π' ↔
      TauCeti.MajorizedBy π π' ∧
        ∃ k : ℕ,
          TauCeti.prefixSum k (TauCeti.incSort π') < TauCeti.prefixSum k (TauCeti.incSort π) := by
  rw [strictMajorizedBy_iff]
  refine ⟨fun ⟨h, hn⟩ ↦ ⟨h, ?_⟩, fun ⟨h, k, hk⟩ ↦ ⟨h, fun h' ↦ ?_⟩⟩
  · by_contra! hle
    exact hn (TauCeti.majorizedBy_iff.mpr ⟨hle, h.sum_eq.symm⟩)
  · exact not_lt_of_ge ((TauCeti.majorizedBy_iff.mp h').1 k) hk

/-- Partial uniform probability distribution on `Fin K` assigning mass `1 / m` to the first `m`
coordinates `0, ..., m - 1` and `0` to the remaining coordinates. -/
noncomputable def uniformPrefixDist (K m : ℕ) (i : Fin K) : ℝ :=
  if (i : ℕ) < m then (1 : ℝ) / m else 0

/-- Definitional unfolding of `uniformPrefixDist`. -/
theorem uniformPrefixDist_def (K m : ℕ) :
    uniformPrefixDist K m = fun i : Fin K ↦ if (i : ℕ) < m then (1 : ℝ) / m else 0 := by
  ext i; rw [uniformPrefixDist]

/-- Pointwise evaluation of `uniformPrefixDist`. -/
@[simp, grind =]
theorem uniformPrefixDist_apply (K m : ℕ) (i : Fin K) :
    uniformPrefixDist K m i = if (i : ℕ) < m then (1 : ℝ) / m else 0 := by rw [uniformPrefixDist]

private lemma card_filter_lt_of_le {K m : ℕ} (hmK : m ≤ K) :
    #(univ.filter fun i : Fin K ↦ (i : ℕ) < m) = m := by
  have hbij : (univ.filter fun i : Fin K ↦ (i : ℕ) < m) = univ.map (Fin.castLEEmb hmK) := by
    ext i; simp only [mem_filter, mem_univ, true_and, Finset.mem_map, Fin.castLEEmb_apply]
    exact ⟨fun hi ↦ ⟨⟨i, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [hbij, card_map, card_fin]

private lemma sum_uniformPrefixDist {K m : ℕ} (hmK : m ≤ K) :
    ∑ i : Fin K, uniformPrefixDist K m i = (m : ℝ) * ((1 : ℝ) / m) := by
  simp only [uniformPrefixDist_apply, ← sum_filter, sum_const, nsmul_eq_mul,
    card_filter_lt_of_le hmK]

/-- For `1 ≤ m` and `m ≤ K`, `uniformPrefixDist K m` is a probability distribution on `Fin K`. -/
theorem isProbDist_uniformPrefixDist {K m : ℕ} (hm1 : 1 ≤ m) (hmK : m ≤ K) :
    ProbabilityTheory.IsProbDist (uniformPrefixDist K m) := by
  rw [ProbabilityTheory.isProbDist_iff]
  refine ⟨fun i ↦ by rw [uniformPrefixDist_apply]; split_ifs <;> positivity, ?_⟩
  rw [sum_uniformPrefixDist hmK]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm_ne]

private lemma antitone_uniformPrefixDist (K m : ℕ) : Antitone (uniformPrefixDist K m) := by
  intro i j hij; have hij' : (i : ℕ) ≤ j := hij
  simp only [uniformPrefixDist_apply]
  split_ifs <;> first | exact le_rfl | positivity | omega

private lemma prefixSum_uniformPrefixDist {K m : ℕ} (hmK : m ≤ K) (k : ℕ) :
    TauCeti.prefixSum k (uniformPrefixDist K m) = ((min (min k K) m : ℕ) : ℝ) * ((1 : ℝ) / m) := by
  rw [TauCeti.prefixSum_def]
  have hfilter : (univ.filter fun i : Fin K ↦ (i : ℕ) < k).filter (fun i : Fin K ↦ (i : ℕ) < m) =
      univ.filter fun i : Fin K ↦ (i : ℕ) < min (min k K) m := by
    ext i; simp only [mem_filter, mem_univ, true_and]; have := i.isLt; omega
  simp only [uniformPrefixDist_apply, ← sum_filter, hfilter, sum_const, nsmul_eq_mul]
  rw [card_filter_lt_of_le (min_le_of_left_le (min_le_right k K))]

/-- Along the chain of uniform distributions supported on `m` categories (`1 ≤ m₁ < m₂ ≤ K`),
broader support strictly majorizes narrower support:
`(1/K, ..., 1/K) ≺_s (1/(K-1), ..., 1/(K-1), 0) ≺_s ... ≺_s (1, 0, ..., 0)`. -/
theorem uniformPrefixDist_strictMajorizedBy_of_lt {K m₁ m₂ : ℕ}
    (hm₁ : 1 ≤ m₁) (hlt : m₁ < m₂) (hm₂ : m₂ ≤ K) :
    StrictMajorizedBy (uniformPrefixDist K m₂) (uniformPrefixDist K m₁) := by
  have hm₁K : m₁ ≤ K := le_trans hlt.le hm₂
  have hm₁_pos : (0 : ℝ) < m₁ := Nat.cast_pos.mpr (by omega)
  have hm₂_pos : (0 : ℝ) < m₂ := Nat.cast_pos.mpr (by omega)
  have hdec₁ : TauCeti.decSort (uniformPrefixDist K m₁) = uniformPrefixDist K m₁ :=
    TauCeti.decSort_eq_self_of_antitone (antitone_uniformPrefixDist K m₁)
  have hdec₂ : TauCeti.decSort (uniformPrefixDist K m₂) = uniformPrefixDist K m₂ :=
    TauCeti.decSort_eq_self_of_antitone (antitone_uniformPrefixDist K m₂)
  have hmaj : TauCeti.MajorizedBy (uniformPrefixDist K m₂) (uniformPrefixDist K m₁) := by
    rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq, TauCeti.weaklySubmajorizedBy_def]
    refine ⟨fun k ↦ ?_, by rw [(isProbDist_uniformPrefixDist (by omega) hm₂).sum_eq_one,
      (isProbDist_uniformPrefixDist hm₁ hm₁K).sum_eq_one]⟩
    rw [hdec₂, hdec₁, prefixSum_uniformPrefixDist hm₂, prefixSum_uniformPrefixDist hm₁K]
    set r := min k K
    rcases le_or_gt r m₁ with hr₁ | hr₁
    · rw [min_eq_left hr₁, min_eq_left (hr₁.trans hlt.le)]
      exact mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le hm₁_pos (Nat.cast_le.mpr hlt.le)) (Nat.cast_nonneg r)
    · rw [min_eq_right hr₁.le, show (m₁ : ℝ) * ((1 : ℝ) / m₁) = 1 by field_simp [hm₁_pos.ne'],
        mul_one_div, div_le_one hm₂_pos]
      exact Nat.cast_le.mpr (min_le_right r m₂)
  rw [strictMajorizedBy_iff]
  refine ⟨hmaj, fun hrev ↦ ?_⟩
  have hstep := TauCeti.weaklySubmajorizedBy_def.mp hrev.weaklySubmajorizedBy m₁
  rw [hdec₁, hdec₂, prefixSum_uniformPrefixDist hm₁K, prefixSum_uniformPrefixDist hm₂,
    show min (min m₁ K) m₁ = m₁ by omega, show min (min m₁ K) m₂ = m₁ by omega,
    show (m₁ : ℝ) * ((1 : ℝ) / m₁) = 1 by field_simp [hm₁_pos.ne'],
    mul_one_div, one_le_div hm₂_pos] at hstep
  exact not_lt_of_ge (Nat.cast_le.mp hstep) hlt

/-- Full uniform probability distribution `(1/K, ..., 1/K)` on `Fin K`. -/
noncomputable def uniformDist (K : ℕ) (_i : Fin K) : ℝ :=
  (1 : ℝ) / K

/-- Definitional unfolding of `uniformDist`. -/
theorem uniformDist_def (K : ℕ) : uniformDist K = fun _ : Fin K ↦ (1 : ℝ) / K := by
  ext i; rw [uniformDist]

/-- Pointwise evaluation of `uniformDist`. -/
@[simp, grind =]
theorem uniformDist_apply (K : ℕ) (i : Fin K) : uniformDist K i = (1 : ℝ) / K := by rw [uniformDist]

/-- `uniformDist K` agrees with `uniformPrefixDist K K`. -/
theorem uniformDist_eq_uniformPrefixDist (K : ℕ) : uniformDist K = uniformPrefixDist K K := by
  ext i; simp [uniformDist_apply, uniformPrefixDist_apply, i.isLt]

/-- For `1 ≤ K`, `uniformDist K` is a probability distribution on `Fin K`. -/
theorem isProbDist_uniformDist {K : ℕ} (hK : 1 ≤ K) :
    ProbabilityTheory.IsProbDist (uniformDist K) := by
  rw [uniformDist_eq_uniformPrefixDist]; exact isProbDist_uniformPrefixDist hK le_rfl

/-- Strict majorization on three categories (with repaired simplex normalization):
$(1/3, 1/3, 1/3) \prec_s (1/2, 1/4, 1/4)$. -/
theorem example1_majorization_repaired :
    StrictMajorizedBy ![(1 / 3 : ℝ), 1 / 3, 1 / 3] ![(1 / 2 : ℝ), 1 / 4, 1 / 4] := by
  set u : Fin 3 → ℝ := ![(1 / 3 : ℝ), 1 / 3, 1 / 3]
  set v : Fin 3 → ℝ := ![(1 / 2 : ℝ), 1 / 4, 1 / 4]
  have hinc_u : TauCeti.incSort u = u := TauCeti.incSort_eq_self_of_monotone fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [u]
  have hinc_v : TauCeti.incSort v = v ∘ Fin.rev := by
    rw [TauCeti.incSort_eq_decSort_rev, TauCeti.decSort_eq_self_of_antitone fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [v] <;> norm_num]
  rw [strictMajorizedBy_iff, TauCeti.majorizedBy_iff, TauCeti.majorizedBy_iff]
  refine ⟨⟨fun k ↦ ?_, by simp [Fin.sum_univ_three, u, v]; norm_num⟩, fun ⟨hle, _⟩ ↦ ?_⟩
  · rcases lt_or_ge k 3 with hk | hk
    · rw [hinc_u, hinc_v, TauCeti.prefixSum_def, TauCeti.prefixSum_def, sum_filter, sum_filter,
        Fin.sum_univ_three, Fin.sum_univ_three]
      interval_cases k <;> simp [u, v, Fin.rev] <;> norm_num
    · rw [TauCeti.prefixSum_of_le hk, TauCeti.prefixSum_of_le hk,
        TauCeti.sum_incSort, TauCeti.sum_incSort]
      simp [Fin.sum_univ_three, u, v]; norm_num
  · have h1 := hle 1
    rw [hinc_u, hinc_v, TauCeti.prefixSum_def, TauCeti.prefixSum_def, sum_filter, sum_filter,
      Fin.sum_univ_three, Fin.sum_univ_three] at h1
    simp [u, v, Fin.rev] at h1; norm_num at h1

/-- Strict majorization on four categories:
$(1/6, 1/6, 2/6, 2/6) \prec_s (1/10, 2/10, 3/10, 4/10)$. -/
theorem example2_majorization :
    StrictMajorizedBy ![(1 / 6 : ℝ), 1 / 6, 2 / 6, 2 / 6]
      ![(1 / 10 : ℝ), 2 / 10, 3 / 10, 4 / 10] := by
  set u : Fin 4 → ℝ := ![(1 / 6 : ℝ), 1 / 6, 2 / 6, 2 / 6]
  set v : Fin 4 → ℝ := ![(1 / 10 : ℝ), 2 / 10, 3 / 10, 4 / 10]
  have hinc_u : TauCeti.incSort u = u := TauCeti.incSort_eq_self_of_monotone fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [u] <;> norm_num
  have hinc_v : TauCeti.incSort v = v := TauCeti.incSort_eq_self_of_monotone fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [v] <;> norm_num
  rw [strictMajorizedBy_iff, TauCeti.majorizedBy_iff, TauCeti.majorizedBy_iff]
  refine ⟨⟨fun k ↦ ?_, by simp [Fin.sum_univ_four, u, v]; norm_num⟩, fun ⟨hle, _⟩ ↦ ?_⟩
  · rcases lt_or_ge k 4 with hk | hk
    · rw [hinc_u, hinc_v, TauCeti.prefixSum_def, TauCeti.prefixSum_def, sum_filter, sum_filter,
        Fin.sum_univ_four, Fin.sum_univ_four]
      interval_cases k <;> simp [u, v] <;> norm_num
    · rw [TauCeti.prefixSum_of_le hk, TauCeti.prefixSum_of_le hk,
        TauCeti.sum_incSort, TauCeti.sum_incSort]
      simp [Fin.sum_univ_four, u, v]; norm_num
  · have h1 := hle 1
    rw [hinc_u, hinc_v, TauCeti.prefixSum_def, TauCeti.prefixSum_def, sum_filter, sum_filter,
      Fin.sum_univ_four, Fin.sum_univ_four] at h1
    simp [u, v] at h1; norm_num at h1

end StrictMajorization

/-! ### 2. Strict Schur-concavity criteria and Remarks 1–4 -/

section StrictSchurAndRemarks

private lemma contDiff_coord {K : ℕ} (k : Fin K) :
    ContDiff ℝ ⊤ (fun π : Fin K → ℝ ↦ π k) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) k).contDiff

private lemma probDist_add_le_one {K : ℕ} {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) {i j : Fin K} (hij : j ≠ i) :
    π i + π j ≤ 1 := by
  rw [← hπ.sum_eq_one, ← add_sum_erase univ π (mem_univ i),
    ← add_sum_erase (univ.erase i) π (mem_erase.mpr ⟨hij, mem_univ j⟩)]
  linarith [sum_nonneg (s := (univ.erase i).erase j) fun k _ ↦ hπ.nonneg k]

private lemma probDist_eq_pi_single_of_eq_one {K : ℕ} {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) {k₀ : Fin K} (hk₀ : π k₀ = 1) :
    π = Pi.single k₀ 1 := by
  ext k; by_cases hk : k = k₀
  · subst hk; simp [hk₀]
  · have hle1 := probDist_add_le_one hπ hk
    simp [hk, show π k = 0 by linarith [hπ.nonneg k]]

private lemma robinHood_eq_add_smul {K : ℕ} (u : Fin K → ℝ) {j i : Fin K} (hji : j ≠ i)
    (t : ℝ) :
    TauCeti.robinHood u j i t = u + t • (Pi.single i 1 - Pi.single j 1) := by
  ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne k j with rfl | hkj
  · rw [TauCeti.robinHood_apply_left u hji, Pi.single_eq_of_ne hji, Pi.single_eq_same]; ring
  · rcases eq_or_ne k i with rfl | hki
    · rw [TauCeti.robinHood_apply_right u hji, Pi.single_eq_same, Pi.single_eq_of_ne hji.symm]
      ring
    · rw [TauCeti.robinHood_apply_of_ne u hkj hki,
        Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj]; ring

private lemma robinHood_zero {K : ℕ} (u : Fin K → ℝ) (j i : Fin K) :
    TauCeti.robinHood u j i 0 = u := by
  rcases eq_or_ne j i with rfl | hji
  · rw [TauCeti.robinHood_self]
  · rw [robinHood_eq_add_smul u hji, zero_smul, add_zero]

private lemma hasDerivAt_robinHood_dir {K : ℕ} (u : Fin K → ℝ) {j i : Fin K} (hji : j ≠ i)
    (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ TauCeti.robinHood u j i s)
      (Pi.single i 1 - Pi.single j 1) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ u + s • (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ)))
      (0 + (1 : ℝ) • (Pi.single i (1 : ℝ) - Pi.single j (1 : ℝ))) t :=
    (hasDerivAt_const t u).add ((hasDerivAt_id t).smul_const _)
  rw [zero_add, one_smul] at h1
  exact h1.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ robinHood_eq_add_smul u hji s)

private lemma monotoneRobinHoodStep_ne_unpack {K : ℕ} {u v : Fin K → ℝ}
    (hstep : TauCeti.IsMonotoneRobinHoodStep u v) (hne : u ≠ v) :
    ∃ i j : Fin K, ∃ δ : ℝ, i < j ∧ 0 < δ ∧ δ ≤ u j - u i ∧ u i + δ ≤ u j - δ ∧
      v = TauCeti.robinHood u j i δ := by
  rcases TauCeti.isMonotoneRobinHoodStep_iff.mp hstep with
    ⟨_, hv, i, j, δ, hij, hδ0, hδ_le, rfl⟩
  have hδ_pos : 0 < δ := by
    by_contra hle
    exact hne (by rw [le_antisymm (not_lt.mp hle) hδ0, robinHood_zero])
  have hv_le : TauCeti.robinHood u j i δ i ≤ TauCeti.robinHood u j i δ j := hv hij.le
  rw [TauCeti.robinHood_apply_right u hij.ne', TauCeti.robinHood_apply_left u hij.ne'] at hv_le
  exact ⟨i, j, δ, hij, hδ_pos, hδ_le, hv_le, rfl⟩

private lemma strictSchurConcaveOn_of_monotoneRobinHoodStep {K : ℕ}
    {s : Set (Fin K → ℝ)} (hs_conv : Convex ℝ s) (hs_symm : TauCeti.IsSymmetricSet s)
    {Δ : (Fin K → ℝ) → ℝ} (hperm : TauCeti.IsPermInvariantOn s Δ)
    (hstep_le : ∀ ⦃u v : Fin K → ℝ⦄, u ∈ s → v ∈ s →
      TauCeti.IsMonotoneRobinHoodStep u v → Δ u ≤ Δ v)
    (hstep_lt : ∀ ⦃u v : Fin K → ℝ⦄, u ∈ s → v ∈ s →
      TauCeti.IsMonotoneRobinHoodStep u v → u ≠ v → Δ u < Δ v)
    {π π' : Fin K → ℝ} (hπ : π ∈ s) (hπ' : π' ∈ s) (hstrict : StrictMajorizedBy π π') :
    Δ π' < Δ π := by
  have hxy : TauCeti.MajorizedBy (TauCeti.incSort π) (TauCeti.incSort π') := by
    rw [TauCeti.incSort_def, TauCeti.incSort_def]
    exact (((strictMajorizedBy_iff π π').mp hstrict).1.comp_perm_left
      (Tuple.sort π)).comp_perm_right (Tuple.sort π')
  have hne : TauCeti.incSort π ≠ TauCeti.incSort π' := fun heq ↦
    ((strictMajorizedBy_iff_not_perm π π').mp hstrict).2
      (TauCeti.incSort_eq_iff_exists_perm.mp heq)
  obtain ⟨m, u, -, -, hu0, hulast, -, hustep⟩ :=
    TauCeti.exists_monotone_robinHood_chain_of_majorizedBy
      (TauCeti.incSort_monotone π) (TauCeti.incSort_monotone π') hxy
  have hmem : ∀ r : Fin (m + 1), u r ∈ s := fun r ↦ by
    induction r using Fin.induction with
    | zero => exact hu0 ▸ hs_symm.incSort_mem hπ'
    | succ r ih => exact (hustep r).majorizedBy.mem_of_convex_of_isSymmetricSet hs_conv hs_symm ih
  have hex : ∃ r₀ : Fin m, u r₀.castSucc ≠ u r₀.succ := by
    by_contra! hall
    have hconst : ∀ r : Fin (m + 1), u r = u 0 := fun r ↦ by
      induction r using Fin.induction with | zero => rfl | succ r ih => rw [← hall r, ih]
    exact hne (hulast.symm.trans ((hconst (Fin.last m)).trans hu0))
  obtain ⟨r₀, hr₀⟩ := hex
  have hchain : ∀ r : Fin (m + 1),
      Δ (u 0) ≤ Δ (u r) ∧ (r₀.succ ≤ r → Δ (u 0) < Δ (u r)) := fun r ↦ by
    induction r using Fin.induction with
    | zero =>
      refine ⟨le_rfl, fun h ↦ ?_⟩
      simp only [Fin.le_def, Fin.val_succ, Fin.val_zero] at h; omega
    | succ r ih =>
      have hle_step := hstep_le (hmem r.castSucc) (hmem r.succ) (hustep r)
      refine ⟨ih.1.trans hle_step, fun h ↦ ?_⟩
      simp only [Fin.le_def, Fin.val_succ] at h
      rcases lt_or_eq_of_le h with hlt | heq
      · exact (ih.2 (by simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]; omega)).trans_le
          hle_step
      · have hr_eq : r = r₀ := Fin.ext (by omega); subst hr_eq
        exact ih.1.trans_lt (hstep_lt (hmem r.castSucc) (hmem r.succ) (hustep r) hr₀)
  have hfinal := (hchain (Fin.last m)).2 (Fin.le_last r₀.succ)
  rwa [hu0, hulast, hperm.apply_incSort_eq hπ', hperm.apply_incSort_eq hπ] at hfinal

private lemma strictSchurConcaveOn_of_monotoneRobinHoodStep_lt {K : ℕ}
    {s : Set (Fin K → ℝ)} (hs_conv : Convex ℝ s) (hs_symm : TauCeti.IsSymmetricSet s)
    {Δ : (Fin K → ℝ) → ℝ} (hperm : TauCeti.IsPermInvariantOn s Δ)
    (hstep_lt : ∀ ⦃u v : Fin K → ℝ⦄, u ∈ s → v ∈ s →
      TauCeti.IsMonotoneRobinHoodStep u v → u ≠ v → Δ u < Δ v)
    {π π' : Fin K → ℝ} (hπ : π ∈ s) (hπ' : π' ∈ s) (hstrict : StrictMajorizedBy π π') :
    Δ π' < Δ π :=
  strictSchurConcaveOn_of_monotoneRobinHoodStep hs_conv hs_symm hperm
    (fun u v hu hv hstep ↦ (eq_or_ne u v).elim (fun h ↦ h ▸ le_rfl)
      (fun hne ↦ (hstep_lt hu hv hstep hne).le))
    hstep_lt hπ hπ' hstrict

/-- **Strict Schur-concavity of strictly concave separable sums**: if `g : ℝ → ℝ` is strictly
concave on `I ⊆ ℝ`, then $\pi \prec_s \pi'$ on `I^K` implies
$\sum_{k=1}^K g(\pi'_k) < \sum_{k=1}^K g(\pi_k)$. -/
theorem strictSchurConcaveOn_sum_of_strictConcaveOn {K : ℕ} {I : Set ℝ} {g : ℝ → ℝ}
    (hg : StrictConcaveOn ℝ I g) {π π' : Fin K → ℝ}
    (hπ : ∀ k, π k ∈ I) (hπ' : ∀ k, π' k ∈ I) (hstrict : StrictMajorizedBy π π') :
    ∑ k, g (π' k) < ∑ k, g (π k) := by
  set s : Set (Fin K → ℝ) := {x : Fin K → ℝ | ∀ k, x k ∈ I}
  have hs_conv : Convex ℝ s := fun x hx y hy a b ha hb hab k ↦ hg.1 (hx k) (hy k) ha hb hab
  have hperm : TauCeti.IsPermInvariantOn s (fun x : Fin K → ℝ ↦ ∑ k, g (x k)) :=
    TauCeti.isPermInvariantOn_iff.mpr fun x _ σ ↦ Equiv.sum_comp σ fun k ↦ g (x k)
  refine strictSchurConcaveOn_of_monotoneRobinHoodStep hs_conv (TauCeti.isSymmetricSet_pi I)
    hperm (fun {u _} hu _ hstep ↦ hstep.majorizedBy.sum_comp_ge_of_concaveOn hg.concaveOn hu)
    (fun {u _} hu _ hstep hne ↦ ?_) hπ hπ' hstrict
  obtain ⟨i, j, δ, hij, hδ_pos, _, hv_le, rfl⟩ := monotoneRobinHoodStep_ne_unpack hstep hne
  have hji : j ≠ i := hij.ne'
  have hgap : 0 < u j - u i := by linarith
  set t : ℝ := δ / (u j - u i)
  have ht0 : 0 < t := div_pos hδ_pos hgap
  have h1t : 0 < 1 - t := sub_pos.mpr ((div_lt_one hgap).mpr (by linarith))
  have hmul : t * (u j - u i) = δ := div_mul_cancel₀ δ hgap.ne'
  have hu_lt : u i ≠ u j := ne_of_lt (by linarith)
  have hg1 : (1 - t) * g (u i) + t * g (u j) < g (u i + δ) := by
    rw [show u i + δ = (1 - t) • u i + t • u j by simp only [smul_eq_mul]; linarith]
    exact hg.2 (hu i) (hu j) hu_lt h1t ht0 (sub_add_cancel 1 t)
  have hg2 : t * g (u i) + (1 - t) * g (u j) < g (u j - δ) := by
    rw [show u j - δ = t • u i + (1 - t) • u j by simp only [smul_eq_mul]; linarith]
    exact hg.2 (hu i) (hu j) hu_lt ht0 h1t (add_sub_cancel t 1)
  have hsum_u : ∑ k : Fin K, g (u k) =
      g (u i) + (g (u j) + ∑ k ∈ (univ.erase i).erase j, g (u k)) := by
    rw [← add_sum_erase univ (fun k ↦ g (u k)) (mem_univ i),
      ← add_sum_erase (univ.erase i) (fun k ↦ g (u k)) (mem_erase.mpr ⟨hji, mem_univ j⟩)]
  have hsum_v : ∑ k : Fin K, g (TauCeti.robinHood u j i δ k) =
      g (u i + δ) + (g (u j - δ) + ∑ k ∈ (univ.erase i).erase j, g (u k)) := by
    rw [← add_sum_erase univ (fun k ↦ g (TauCeti.robinHood u j i δ k)) (mem_univ i),
      ← add_sum_erase (univ.erase i) (fun k ↦ g (TauCeti.robinHood u j i δ k))
        (mem_erase.mpr ⟨hji, mem_univ j⟩),
      TauCeti.robinHood_apply_right u hji, TauCeti.robinHood_apply_left u hji]
    congr 2; exact sum_congr rfl fun k hk ↦ by
      rw [TauCeti.robinHood_apply_of_ne u (mem_erase.mp hk).1 (mem_erase.mp (mem_erase.mp hk).2).1]
  rw [hsum_u, hsum_v]; linarith

/-- First-order Schur–Ostrowski sufficient condition for strict Schur-concavity: if
`s ⊆ (Fin K → ℝ)` is convex and symmetric, `Δ` is permutation-invariant on `s` and differentiable
at every point of `s` with $\partial_j \Delta(w) < \partial_i \Delta(w)$ whenever $w \in s$ and
$w_i < w_j$, then $\pi \prec_s \pi'$ on `s` implies $\Delta(\pi') < \Delta(\pi)$. -/
theorem strictSchurConcaveOn_of_schurOstrowski {K : ℕ} {s : Set (Fin K → ℝ)}
    (hs_conv : Convex ℝ s) (hs_symm : TauCeti.IsSymmetricSet s) {Δ : (Fin K → ℝ) → ℝ}
    (hperm : TauCeti.IsPermInvariantOn s Δ) (hdiff : ∀ w ∈ s, DifferentiableAt ℝ Δ w)
    (hso : ∀ w ∈ s, ∀ i j : Fin K, w i < w j →
      fderiv ℝ Δ w (Pi.single j 1) < fderiv ℝ Δ w (Pi.single i 1))
    {π π' : Fin K → ℝ} (hπ : π ∈ s) (hπ' : π' ∈ s) (hstrict : StrictMajorizedBy π π') :
    Δ π' < Δ π := by
  refine strictSchurConcaveOn_of_monotoneRobinHoodStep_lt hs_conv hs_symm hperm
    (fun u _ hu_s _ hstep hne ↦ ?_) hπ hπ' hstrict
  obtain ⟨i, j, δ, hij, hδ_pos, hδ_le, hv_le, rfl⟩ := monotoneRobinHoodStep_ne_unpack hstep hne
  have hji : j ≠ i := hij.ne'
  set γ : ℝ → (Fin K → ℝ) := fun t ↦ TauCeti.robinHood u j i t
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) δ, γ t ∈ s := fun t ht ↦
    hs_conv.robinHood_mem hu_s (TauCeti.isSymmetricSet_iff.mp hs_symm hu_s (Equiv.swap j i))
      ht.1 (ht.2.trans hδ_le)
  have hcomp_deriv : ∀ t ∈ Set.Icc (0 : ℝ) δ, HasDerivAt (Δ ∘ γ)
      (fderiv ℝ Δ (γ t) (Pi.single i 1) - fderiv ℝ Δ (γ t) (Pi.single j 1)) t := fun t ht ↦ by
    have hd := (hdiff (γ t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_robinHood_dir u hji t)
    rwa [map_sub] at hd
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (Δ ∘ γ) _ hδ_pos
    (fun t ht ↦ (hcomp_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hcomp_deriv t (Set.Ioo_subset_Icc_self ht))
  have hc_lt : γ c i < γ c j := by
    dsimp only [γ]; rw [TauCeti.robinHood_apply_right u hji, TauCeti.robinHood_apply_left u hji]
    linarith [hc.2]
  have hpos_deriv := sub_pos.mpr (hso (γ c) (hγ_mem c (Set.Ioo_subset_Icc_self hc)) i j hc_lt)
  rw [hc_eq, sub_zero, div_pos_iff_of_pos_right hδ_pos] at hpos_deriv
  have hγ0 : γ 0 = u := robinHood_zero u j i
  simpa [Function.comp_apply, hγ0] using hpos_deriv

/-- Second-order Schur–Ostrowski sufficient condition for strict Schur-concavity: if
`s ⊆ (Fin K → ℝ)` is convex and symmetric, `U` is an open neighborhood of `s` on which `Δ` is
$C^2$, `Δ` is permutation-invariant on `s`, and for every $w \in s$ and $i, j$ with $w_i < w_j$,
(1) $\partial_j \Delta(w) \le \partial_i \Delta(w)$ and
(2) $\partial_i \Delta(w) = \partial_j \Delta(w)$ implies
$\partial_{i,i}\Delta(w) + \partial_{j,j}\Delta(w) - \partial_{i,j}\Delta(w) -
\partial_{j,i}\Delta(w) < 0$, then $\pi \prec_s \pi'$ on `s` implies
$\Delta(\pi') < \Delta(\pi)$. -/
theorem strictSchurConcaveOn_of_marshallOlkin_secondOrder {K : ℕ}
    {s U : Set (Fin K → ℝ)} (hs_conv : Convex ℝ s) (hs_symm : TauCeti.IsSymmetricSet s)
    (hU : IsOpen U) (hsU : s ⊆ U) {Δ : (Fin K → ℝ) → ℝ}
    (hC2 : ContDiffOn ℝ 2 Δ U) (hperm : TauCeti.IsPermInvariantOn s Δ)
    (hso : ∀ w ∈ s, ∀ i j : Fin K, w i < w j →
      fderiv ℝ Δ w (Pi.single j 1) ≤ fderiv ℝ Δ w (Pi.single i 1))
    (hsecond : ∀ w ∈ s, ∀ i j : Fin K, w i < w j →
      fderiv ℝ Δ w (Pi.single i 1) = fderiv ℝ Δ w (Pi.single j 1) →
      fderiv ℝ (fun z ↦ fderiv ℝ Δ z (Pi.single i 1)) w (Pi.single i 1) +
        fderiv ℝ (fun z ↦ fderiv ℝ Δ z (Pi.single j 1)) w (Pi.single j 1) -
        fderiv ℝ (fun z ↦ fderiv ℝ Δ z (Pi.single i 1)) w (Pi.single j 1) -
        fderiv ℝ (fun z ↦ fderiv ℝ Δ z (Pi.single j 1)) w (Pi.single i 1) < 0)
    {π π' : Fin K → ℝ} (hπ : π ∈ s) (hπ' : π' ∈ s) (hstrict : StrictMajorizedBy π π') :
    Δ π' < Δ π := by
  have hdiff1 : ∀ w ∈ s, DifferentiableAt ℝ Δ w := fun w hw ↦
    (hC2.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds (hsU hw))
  have hdiff2 : ∀ w ∈ s, ∀ k : Fin K,
      DifferentiableAt ℝ (fun z ↦ fderiv ℝ Δ z (Pi.single k 1)) w := fun w hw k ↦
    (((hC2.fderiv_of_isOpen hU (by norm_num)).clm_apply
      contDiffOn_const).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hsU hw))
  refine strictSchurConcaveOn_of_monotoneRobinHoodStep_lt hs_conv hs_symm hperm
    (fun u _ hu_s _ hstep hne ↦ ?_) hπ hπ' hstrict
  obtain ⟨i, j, δ, hij, hδ_pos, hδ_le, hv_le, rfl⟩ := monotoneRobinHoodStep_ne_unpack hstep hne
  have hji : j ≠ i := hij.ne'
  set γ : ℝ → (Fin K → ℝ) := fun t ↦ TauCeti.robinHood u j i t
  set g : ℝ → ℝ := Δ ∘ γ
  set g' : ℝ → ℝ := fun t ↦
    fderiv ℝ Δ (γ t) (Pi.single i 1) - fderiv ℝ Δ (γ t) (Pi.single j 1)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) δ, γ t ∈ s := fun t ht ↦
    hs_conv.robinHood_mem hu_s (TauCeti.isSymmetricSet_iff.mp hs_symm hu_s (Equiv.swap j i))
      ht.1 (ht.2.trans hδ_le)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) δ, HasDerivAt g (g' t) t := fun t ht ↦ by
    have hd := (hdiff1 (γ t) (hγ_mem t ht)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_robinHood_dir u hji t)
    rwa [map_sub] at hd
  have hlt_ij : ∀ t ∈ Set.Ioo (0 : ℝ) δ, γ t i < γ t j := fun t ht ↦ by
    dsimp only [γ]; rw [TauCeti.robinHood_apply_right u hji, TauCeti.robinHood_apply_left u hji]
    linarith [ht.2]
  have hg_mono : MonotoneOn g (Set.Icc 0 δ) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc 0 δ)
      (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦
        (hg_deriv t (Set.Ioo_subset_Icc_self (by rwa [interior_Icc] at ht))).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact sub_nonneg.mpr (hso (γ t) (hγ_mem t (Set.Ioo_subset_Icc_self ht)) i j (hlt_ij t ht)))
  have hle_val : g 0 ≤ g δ :=
    hg_mono (Set.left_mem_Icc.mpr hδ_pos.le) (Set.right_mem_Icc.mpr hδ_pos.le) hδ_pos.le
  by_contra hnot_lt
  have heq_end : g δ = g 0 :=
    le_antisymm (not_lt.mp (by simpa [g, γ, robinHood_zero] using hnot_lt)) hle_val
  have hg_const : ∀ t ∈ Set.Icc (0 : ℝ) δ, g t = g 0 := fun t ht ↦
    le_antisymm ((hg_mono ht (Set.right_mem_Icc.mpr hδ_pos.le) ht.2).trans_eq heq_end)
      (hg_mono (Set.left_mem_Icc.mpr hδ_pos.le) ht ht.1)
  have hg'_zero : ∀ t ∈ Set.Ioo (0 : ℝ) δ, g' t = 0 := fun t ht ↦
    (hg_deriv t (Set.Ioo_subset_Icc_self ht)).unique
      ((hasDerivAt_const t (g 0)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦
          hg_const s (Set.Ioo_subset_Icc_self hs)))
  set t₀ : ℝ := δ / 2
  have ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) δ := ⟨half_pos hδ_pos, half_lt_self hδ_pos⟩
  have ht₀_mem : γ t₀ ∈ s := hγ_mem t₀ (Set.Ioo_subset_Icc_self ht₀)
  have hdi := (hdiff2 (γ t₀) ht₀_mem i).hasFDerivAt.comp_hasDerivAt t₀
    (hasDerivAt_robinHood_dir u hji t₀)
  have hdj := (hdiff2 (γ t₀) ht₀_mem j).hasFDerivAt.comp_hasDerivAt t₀
    (hasDerivAt_robinHood_dir u hji t₀)
  rw [map_sub] at hdi hdj
  have h2_eq := (hdi.sub hdj).unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀) hg'_zero))
  have h2_lt := hsecond (γ t₀) ht₀_mem i j (hlt_ij t₀ ht₀) (sub_eq_zero.mp (hg'_zero t₀ ht₀))
  linarith

/-- Necessity of the weak first-order Schur–Ostrowski inequality: if `Δ` is strictly
Schur-concave on a convex symmetric set `s ⊆ (Fin K → ℝ)` and differentiable at `w ∈ s`, then
$w_i < w_j$ implies $\partial_j \Delta(w) \le \partial_i \Delta(w)$. -/
theorem marshallOlkin_firstOrder_le_of_strictSchurConcaveOn {K : ℕ}
    {s : Set (Fin K → ℝ)} (hs_conv : Convex ℝ s) (hs_symm : TauCeti.IsSymmetricSet s)
    {Δ : (Fin K → ℝ) → ℝ}
    (hschur : ∀ ⦃π π' : Fin K → ℝ⦄, π ∈ s → π' ∈ s → StrictMajorizedBy π π' → Δ π' < Δ π)
    {w : Fin K → ℝ} (hw : w ∈ s) (hdiff : DifferentiableAt ℝ Δ w)
    {i j : Fin K} (hij : w i < w j) :
    fderiv ℝ Δ w (Pi.single j 1) ≤ fderiv ℝ Δ w (Pi.single i 1) := by
  have hji : j ≠ i := fun h ↦ by subst h; exact lt_irrefl _ hij
  set γ : ℝ → (Fin K → ℝ) := fun t ↦ TauCeti.robinHood w j i t
  have hγ0 : γ 0 = w := robinHood_zero w j i
  have hderiv : HasDerivAt (Δ ∘ γ)
      (fderiv ℝ Δ w (Pi.single i 1) - fderiv ℝ Δ w (Pi.single j 1)) 0 := by
    have hd := (hγ0 ▸ hdiff).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_robinHood_dir w hji 0)
    rwa [map_sub, hγ0] at hd
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ • ((Δ ∘ γ) (0 + t) - (Δ ∘ γ) 0) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT (sub_pos.mpr hij)) fun t ht ↦ ?_
    have ht0 : 0 < t := ht.1
    have hγ_mem : γ t ∈ s := hs_conv.robinHood_mem hw
      (TauCeti.isSymmetricSet_iff.mp hs_symm hw (Equiv.swap j i)) ht0.le ht.2.le
    have hmaj : TauCeti.MajorizedBy (γ t) w :=
      (TauCeti.convex_setOf_majorizedBy w).robinHood_mem (TauCeti.MajorizedBy.refl w)
        (TauCeti.isSymmetricSet_iff.mp (TauCeti.isSymmetricSet_setOf_majorizedBy w)
          (TauCeti.MajorizedBy.refl w) (Equiv.swap j i)) ht0.le ht.2.le
    have hnot_perm : ¬∃ σ : Equiv.Perm (Fin K), γ t = w ∘ σ := by
      rintro ⟨σ, hσ⟩
      have hsq_eq : ∑ k : Fin K, (γ t k) ^ 2 = ∑ k : Fin K, (w k) ^ 2 := by
        rw [hσ]; exact Equiv.sum_comp σ fun k ↦ (w k) ^ 2
      have hsplit : ∀ f : Fin K → ℝ, ∑ k : Fin K, (f k) ^ 2 =
          (f i) ^ 2 + (f j) ^ 2 + ∑ k ∈ (univ.erase i).erase j, (f k) ^ 2 := fun f ↦ by
        rw [← add_sum_erase univ (fun k ↦ (f k) ^ 2) (mem_univ i),
          ← add_sum_erase (univ.erase i) (fun k ↦ (f k) ^ 2) (mem_erase.mpr ⟨hji, mem_univ j⟩)]
        ring
      have hrest : ∑ k ∈ (univ.erase i).erase j, (γ t k) ^ 2 =
          ∑ k ∈ (univ.erase i).erase j, (w k) ^ 2 := sum_congr rfl fun k hk ↦ by
        dsimp only [γ]
        rw [TauCeti.robinHood_apply_of_ne w
          (mem_erase.mp hk).1 (mem_erase.mp (mem_erase.mp hk).2).1]
      have hγ_sq := hsplit (γ t); dsimp only [γ] at hγ_sq
      rw [TauCeti.robinHood_apply_right w hji, TauCeti.robinHood_apply_left w hji, hrest] at hγ_sq
      have hneg := mul_neg_of_pos_of_neg (by positivity : 0 < 2 * t) (sub_neg.mpr ht.2)
      linarith [hsplit w, show (w i + t) ^ 2 + (w j - t) ^ 2 - (w i) ^ 2 - (w j) ^ 2 =
        2 * t * (t - (w j - w i)) by ring]
    have hlt := hschur hγ_mem hw ((strictMajorizedBy_iff_not_perm (γ t) w).mpr ⟨hmaj, hnot_perm⟩)
    rw [Function.comp_apply, Function.comp_apply, zero_add, hγ0, smul_eq_mul]
    exact mul_nonneg (inv_pos.mpr ht0).le (sub_nonneg.mpr hlt.le)
  linarith [ge_of_tendsto hderiv.tendsto_slope_zero_right hev]

private lemma fin2_mul_lt_of_strictMajorizedBy {π π' : Fin 2 → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) (hπ' : ProbabilityTheory.IsProbDist π')
    (hstrict : StrictMajorizedBy π π') :
    π' 0 * π' 1 < π 0 * π 1 := by
  have hconc : StrictConcaveOn ℝ Set.univ (fun x : ℝ ↦ -x ^ 2) :=
    (Even.strictConvexOn_pow (by decide : Even 2) two_ne_zero).neg
  have hlt := strictSchurConcaveOn_sum_of_strictConcaveOn hconc
    (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _) hstrict
  have hsum : π 0 + π 1 = 1 := by simpa [Fin.sum_univ_two] using hπ.sum_eq_one
  have hsum' : π' 0 + π' 1 = 1 := by simpa [Fin.sum_univ_two] using hπ'.sum_eq_one
  simp only [Fin.sum_univ_two] at hlt
  have h1 : (π 0 + π 1) ^ 2 = 1 := by rw [hsum, one_pow]
  have h2 : (π' 0 + π' 1) ^ 2 = 1 := by rw [hsum', one_pow]
  linarith

/-- Counterexample refuting the necessity of the strict first- and second-order Marshall–Olkin
derivative conditions on `Fin 2`: $\Delta(\pi) = (3/4)^3 - ((\pi_0 - \pi_1)^2 - 1/4)^3$ is
$C^\infty$, permutation-invariant, and satisfies all three spread axioms (A1)–(A3), yet at the
interior distribution $\pi_0 = (1/4, 3/4)$ with $\pi_{0,0} < \pi_{0,1}$, both first partial
derivatives and the second-order combination vanish. -/
theorem erratum_remark1_secondOrder_not_necessary :
    let Δ : (Fin 2 → ℝ) → ℝ := fun π ↦ (3 / 4 : ℝ) ^ 3 - ((π 0 - π 1) ^ 2 - 1 / 4) ^ 3
    let π₀ : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    IsValidSpreadMeasure Δ ∧
    ContDiff ℝ ⊤ Δ ∧
    TauCeti.IsPermInvariant Δ ∧
    ProbabilityTheory.IsProbDist π₀ ∧
    (∀ k : Fin 2, 0 < π₀ k) ∧
    π₀ 0 < π₀ 1 ∧
    fderiv ℝ Δ π₀ (Pi.single 0 1) = fderiv ℝ Δ π₀ (Pi.single 1 1) ∧
    fderiv ℝ (fun z ↦ fderiv ℝ Δ z (Pi.single 0 1)) π₀ (Pi.single 0 1) +
      fderiv ℝ (fun z ↦ fderiv ℝ Δ z (Pi.single 1 1)) π₀ (Pi.single 1 1) -
      fderiv ℝ (fun z ↦ fderiv ℝ Δ z (Pi.single 0 1)) π₀ (Pi.single 1 1) -
      fderiv ℝ (fun z ↦ fderiv ℝ Δ z (Pi.single 1 1)) π₀ (Pi.single 0 1) = 0 := by
  intro Δ π₀
  have hodd3 : StrictMono (fun t : ℝ ↦ t ^ 3) := Odd.strictMono_pow (by decide : Odd 3)
  have hA1 : SatisfiesAxiomA1 Δ := by
    rw [satisfiesAxiomA1_def]; intro π hπ
    have hsum : π 0 + π 1 = 1 := by simpa [Fin.sum_univ_two] using hπ.sum_eq_one
    have hsq_id : (π 0 - π 1) ^ 2 = 1 - 4 * π 0 * π 1 := by
      linear_combination (π 0 + π 1 + 1) * hsum
    have hsq_le : (π 0 - π 1) ^ 2 ≤ 1 := by nlinarith [hπ.nonneg 0, hπ.nonneg 1]
    refine ⟨sub_nonneg.mpr (hodd3.monotone (by linarith)), ⟨fun hzero ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩⟩
    · dsimp only [Δ] at hzero
      have hsub_eq : (π 0 - π 1) ^ 2 - 1 / 4 = 3 / 4 := hodd3.injective (by linarith)
      rcases mul_eq_zero.mp (by linarith : π 0 * π 1 = 0) with h0 | h1
      · exact ⟨1, by linarith⟩
      · exact ⟨0, by linarith⟩
    · fin_cases k
      · have hk0 : π 0 = 1 := hk; have h1 : π 1 = 0 := by linarith
        dsimp only [Δ]; rw [hk0, h1]; norm_num
      · have hk1 : π 1 = 1 := hk; have h0 : π 0 = 0 := by linarith
        dsimp only [Δ]; rw [h0, hk1]; norm_num
  have hsmooth : ContDiff ℝ ⊤ Δ :=
    contDiff_const.sub
      (((((contDiff_coord 0).sub (contDiff_coord 1)).pow 2).sub contDiff_const).pow 3)
  have hA2 : SatisfiesAxiomA2 Δ := by
    rw [satisfiesAxiomA2_def]; exact (hsmooth.of_le le_top).contDiffOn
  have hA3 : SatisfiesAxiomA3 Δ := by
    rw [satisfiesAxiomA3_def]; intro π π' hπ hπ' hstrict
    have hmul := fin2_mul_lt_of_strictMajorizedBy hπ hπ' hstrict
    have hsum : π 0 + π 1 = 1 := by simpa [Fin.sum_univ_two] using hπ.sum_eq_one
    have hsum' : π' 0 + π' 1 = 1 := by simpa [Fin.sum_univ_two] using hπ'.sum_eq_one
    have hpow_lt := hodd3 (by nlinarith : (π 0 - π 1) ^ 2 - 1 / 4 < (π' 0 - π' 1) ^ 2 - 1 / 4)
    dsimp only [Δ]; linarith
  have hperm : TauCeti.IsPermInvariant Δ := by
    rw [TauCeti.isPermInvariant_iff]; intro π σ
    have h0 : σ 0 = 0 ∨ σ 0 = 1 := by generalize hx : σ 0 = x; fin_cases x <;> simp
    have h1 : σ 1 = 0 ∨ σ 1 = 1 := by generalize hy : σ 1 = y; fin_cases y <;> simp
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
    · simp [Δ, h0, h1]
    · simp only [Δ, Function.comp_apply, h0, h1]
      rw [show (π 1 - π 0) ^ 2 = (π 0 - π 1) ^ 2 by ring]
    · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
  have hprob : ProbabilityTheory.IsProbDist π₀ := ProbabilityTheory.isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [π₀], by simp [Fin.sum_univ_two, π₀]; norm_num⟩
  set L : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  set φ : ℝ → ℝ := fun t ↦ (3 / 4 : ℝ) ^ 3 - (t ^ 2 - 1 / 4) ^ 3
  set φ' : ℝ → ℝ := fun t ↦ -6 * t * (t ^ 2 - 1 / 4) ^ 2
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1 / 4) (2 * t) t := by
      convert (hasDerivAt_pow 2 t).sub_const (1 / 4 : ℝ) using 1; ring
    convert (hasDerivAt_const t ((3 / 4 : ℝ) ^ 3)).sub (hsq.pow 3) using 1; dsimp [φ']; ring
  have hφ'_deriv : HasDerivAt φ' 0 (-1 / 2) := by
    have hb : HasDerivAt (fun x : ℝ ↦ x ^ 2 - 1 / 4) (-1) (-1 / 2) := by
      convert (hasDerivAt_pow 2 (-1 / 2 : ℝ)).sub_const (1 / 4 : ℝ) using 1; norm_num
    have hsq : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - 1 / 4) ^ 2) 0 (-1 / 2) := by
      convert hb.pow 2 using 1; norm_num
    convert (((hasDerivAt_id (-1 / 2 : ℝ)).const_mul (-6 : ℝ)).mul hsq) using 1
    · ext x; dsimp [φ']
    · norm_num
  have hfderiv_eq : ∀ z : Fin 2 → ℝ, fderiv ℝ Δ z = φ' (L z) • L := fun z ↦ by
    rw [show Δ = φ ∘ L by ext x; simp [Δ, φ, L]]
    exact ((hφ_deriv (L z)).comp_hasFDerivAt z L.hasFDerivAt).fderiv
  have hL_pi0 : L π₀ = -1 / 2 := by simp [L, π₀]; norm_num
  have hfderiv_pi0 : fderiv ℝ Δ π₀ = 0 := by
    rw [hfderiv_eq π₀, hL_pi0, show φ' (-1 / 2) = 0 by dsimp [φ']; norm_num, zero_smul]
  have hfderiv2_pi0 : ∀ k : Fin 2, fderiv ℝ (fun z ↦ fderiv ℝ Δ z (Pi.single k 1)) π₀ = 0 :=
    fun k ↦ by
    have heq_fn : (fun z ↦ fderiv ℝ Δ z (Pi.single k 1)) =
        (fun t : ℝ ↦ φ' t * L (Pi.single k 1)) ∘ L := by ext z; simp [hfderiv_eq z]
    have hd1 : HasDerivAt (fun t : ℝ ↦ φ' t * L (Pi.single k 1)) 0 (L π₀) := by
      convert (hL_pi0 ▸ hφ'_deriv).mul_const (L (Pi.single k 1)) using 1; ring
    rw [heq_fn, (hd1.comp_hasFDerivAt π₀ L.hasFDerivAt).fderiv, zero_smul]
  refine ⟨by rw [isValidSpreadMeasure_def]; exact ⟨hA1, hA2, hA3⟩, hsmooth, hperm, hprob,
    fun k ↦ by fin_cases k <;> norm_num [π₀], by norm_num [π₀], by simp [hfderiv_pi0],
    by simp [hfderiv2_pi0]⟩

private lemma distanceVarianceSq_eq_pair_sum {K : ℕ} {π : Fin K → ℝ}
    (hsum : ∑ k : Fin K, π k = 1) :
    distanceVarianceSq π =
      ∑ k : Fin K, ∑ k' ∈ univ.erase k,
        π k * π k' * ((π k + π k') - (π k - π k') ^ 2) := by
  set s₂ : ℝ := ∑ k : Fin K, (π k) ^ 2
  set s₃ : ℝ := ∑ k : Fin K, (π k) ^ 3
  have hpair1 : ∑ k : Fin K, ∑ k' ∈ univ.erase k, π k * π k' * (π k + π k') = 2 * (s₂ - s₃) := by
    have hsplit : ∀ k : Fin K, ∑ k' ∈ univ.erase k, π k * π k' * (π k + π k') =
        (∑ k' : Fin K, π k * π k' * (π k + π k')) - 2 * (π k) ^ 3 := fun k ↦ by
      rw [← add_sum_erase univ (fun k' ↦ π k * π k' * (π k + π k')) (mem_univ k)]; ring
    have hterm : ∀ k k' : Fin K, π k * π k' * (π k + π k') =
        (π k) ^ 2 * π k' + π k * (π k') ^ 2 := fun _ _ ↦ by ring
    simp_rw [hsplit, sum_sub_distrib, ← mul_sum, hterm, sum_add_distrib, ← mul_sum, ← sum_mul,
      hsum]; simp only [s₂, s₃]; ring
  have hpair2 : ∑ k : Fin K, ∑ k' ∈ univ.erase k, π k * π k' * (π k - π k') ^ 2 =
      2 * (s₃ - s₂ ^ 2) := by
    have hfull : ∀ k : Fin K, ∑ k' ∈ univ.erase k, π k * π k' * (π k - π k') ^ 2 =
        ∑ k' : Fin K, π k * π k' * (π k - π k') ^ 2 := fun k ↦ by
      rw [← add_sum_erase univ (fun k' ↦ π k * π k' * (π k - π k') ^ 2) (mem_univ k)]; ring
    have hterm : ∀ k k' : Fin K, π k * π k' * (π k - π k') ^ 2 =
        (π k) ^ 3 * π k' - 2 * ((π k) ^ 2 * (π k') ^ 2) + π k * (π k') ^ 3 := fun _ _ ↦ by ring
    simp_rw [hfull, hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, hsum]
    simp only [s₂, s₃]; ring
  have hdiff : ∑ k : Fin K, ∑ k' ∈ univ.erase k, π k * π k' * ((π k + π k') - (π k - π k') ^ 2) =
      (∑ k : Fin K, ∑ k' ∈ univ.erase k, π k * π k' * (π k + π k')) -
      (∑ k : Fin K, ∑ k' ∈ univ.erase k, π k * π k' * (π k - π k') ^ 2) := by
    simp_rw [mul_sub, sum_sub_distrib]
  rw [distanceVarianceSq_def, hdiff, hpair1, hpair2]; simp only [s₂, s₃]; ring

/-- Squared categorical distance variance $\mathcal{V}^2$ satisfies Axiom (A1) in every
dimension `K`. -/
theorem distanceVarianceSq_satisfiesAxiomA1 {K : ℕ} :
    SatisfiesAxiomA1 (distanceVarianceSq (K := K)) := by
  rw [satisfiesAxiomA1_def]; intro π hπ
  have hterm_nonneg : ∀ k : Fin K, ∀ k' ∈ univ.erase k,
      0 ≤ π k * π k' * ((π k + π k') - (π k - π k') ^ 2) := fun k k' hk' ↦ by
    have hle1 := probDist_add_le_one hπ (mem_erase.mp hk').1
    have hsq : (π k - π k') ^ 2 ≤ π k + π k' := by nlinarith [hπ.nonneg k, hπ.nonneg k']
    exact mul_nonneg (mul_nonneg (hπ.nonneg k) (hπ.nonneg k')) (sub_nonneg.mpr hsq)
  have hnonneg : 0 ≤ distanceVarianceSq π := by
    rw [distanceVarianceSq_eq_pair_sum hπ.sum_eq_one]
    exact sum_nonneg fun k _ ↦ sum_nonneg fun k' hk' ↦ hterm_nonneg k k' hk'
  refine ⟨hnonneg, ⟨fun hzero ↦ ?_, fun ⟨k₀, hk₀⟩ ↦ ?_⟩⟩
  · rw [distanceVarianceSq_eq_pair_sum hπ.sum_eq_one] at hzero
    have hall_zero := (sum_eq_zero_iff_of_nonneg fun k _ ↦
      sum_nonneg fun k' hk' ↦ hterm_nonneg k k' hk').mp hzero
    obtain ⟨k₀, hk₀_pos⟩ := hπ.exists_pos
    have hother : ∀ k : Fin K, k ≠ k₀ → π k = 0 := fun k hk ↦ by
      have hpair := (sum_eq_zero_iff_of_nonneg (hterm_nonneg k₀)).mp
        (hall_zero k₀ (mem_univ k₀)) k (mem_erase.mpr ⟨hk, mem_univ k⟩)
      by_contra hk_ne
      have hk_pos : 0 < π k := lt_of_le_of_ne (hπ.nonneg k) (Ne.symm hk_ne)
      have hle1 := probDist_add_le_one hπ hk
      have hstrict : (π k₀ - π k) ^ 2 < π k₀ + π k := by nlinarith
      linarith [mul_pos (mul_pos hk₀_pos hk_pos) (sub_pos.mpr hstrict)]
    refine ⟨k₀, ?_⟩
    have hsum := hπ.sum_eq_one
    rwa [← add_sum_erase univ π (mem_univ k₀),
      sum_eq_zero fun k hk ↦ hother k (mem_erase.mp hk).1, add_zero] at hsum
  · rw [distanceVarianceSq_def, probDist_eq_pi_single_of_eq_one hπ hk₀]
    simp [Pi.single_apply]; norm_num

/-- Squared categorical distance variance $\mathcal{V}^2$ satisfies Axiom (A2) in every
dimension `K`. -/
theorem distanceVarianceSq_satisfiesAxiomA2 {K : ℕ} :
    SatisfiesAxiomA2 (distanceVarianceSq (K := K)) := by
  rw [satisfiesAxiomA2_def]
  have hsmooth : ContDiff ℝ ⊤ (distanceVarianceSq (K := K)) := by
    rw [funext (distanceVarianceSq_def (K := K))]
    exact contDiff_const.mul ((((ContDiff.sum fun k _ ↦ (contDiff_coord k).pow 2).pow 2).add
      (ContDiff.sum fun k _ ↦ (contDiff_coord k).pow 2)).sub
      (contDiff_const.mul (ContDiff.sum fun k _ ↦ (contDiff_coord k).pow 3)))
  exact (hsmooth.of_le le_top).contDiffOn

/-- For $K = 3$, $\mathcal{V}^2$ fails Axiom (A3): $(1/3, 1/3, 1/3) \prec_s (1/2, 1/2, 0)$, yet
$\mathcal{V}^2(1/3, 1/3, 1/3) = 4/9 < 1/2 = \mathcal{V}^2(1/2, 1/2, 0)$. -/
theorem not_satisfiesAxiomA3_distanceVarianceSq_fin3 :
    ¬SatisfiesAxiomA3 (distanceVarianceSq (K := 3)) := by
  rw [satisfiesAxiomA3_def]; intro hA3
  have hlt := hA3 (uniformPrefixDist 3 3) (uniformPrefixDist 3 2)
    (isProbDist_uniformPrefixDist (by norm_num) le_rfl)
    (isProbDist_uniformPrefixDist (by norm_num) (by norm_num))
    (uniformPrefixDist_strictMajorizedBy_of_lt (by norm_num) (by norm_num) le_rfl)
  simp only [distanceVarianceSq_def, Fin.sum_univ_three, uniformPrefixDist_apply] at hlt
  norm_num at hlt

/-- Axioms (A1) and (A2) do not imply Axiom (A3), witnessed by $\mathcal{V}^2$ on `Fin 3`. -/
theorem axiomA1_axiomA2_not_axiomA3 :
    ∃ Δ : (Fin 3 → ℝ) → ℝ,
      SatisfiesAxiomA1 Δ ∧ SatisfiesAxiomA2 Δ ∧ ¬SatisfiesAxiomA3 Δ :=
  ⟨distanceVarianceSq (K := 3), distanceVarianceSq_satisfiesAxiomA1,
    distanceVarianceSq_satisfiesAxiomA2, not_satisfiesAxiomA3_distanceVarianceSq_fin3⟩

/-- Axioms (A1) and (A3) do not imply Axiom (A2), witnessed by
$\Delta(\pi) = 1 - \max(\pi_0, \pi_1)$ on `Fin 2`. -/
theorem axiomA1_axiomA3_not_axiomA2 :
    ∃ Δ : (Fin 2 → ℝ) → ℝ,
      SatisfiesAxiomA1 Δ ∧ SatisfiesAxiomA3 Δ ∧ ¬SatisfiesAxiomA2 Δ := by
  set Δ : (Fin 2 → ℝ) → ℝ := fun π ↦ 1 - max (π 0) (π 1)
  refine ⟨Δ, ?_, ?_, ?_⟩
  · rw [satisfiesAxiomA1_def]; intro π hπ
    refine ⟨sub_nonneg.mpr (max_le (hπ.le_one 0) (hπ.le_one 1)), ⟨fun hzero ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩⟩
    · dsimp only [Δ] at hzero
      have hmax : max (π 0) (π 1) = 1 := by linarith
      rcases max_choice (π 0) (π 1) with h0 | h1
      · exact ⟨0, h0 ▸ hmax⟩
      · exact ⟨1, h1 ▸ hmax⟩
    · rw [probDist_eq_pi_single_of_eq_one hπ hk]
      fin_cases k <;> simp [Δ]
  · rw [satisfiesAxiomA3_def]; intro π π' hπ hπ' hstrict
    have hmul := fin2_mul_lt_of_strictMajorizedBy hπ hπ' hstrict
    have hsum : π 0 + π 1 = 1 := by simpa [Fin.sum_univ_two] using hπ.sum_eq_one
    have hsum' : π' 0 + π' 1 = 1 := by simpa [Fin.sum_univ_two] using hπ'.sum_eq_one
    have habs : |π 0 - π 1| < |π' 0 - π' 1| := sq_lt_sq.mp (by nlinarith)
    have hmax_eq : ∀ a b : ℝ, a + b = 1 → 2 * max a b = 1 + |a - b| := fun a b hab ↦ by
      rcases le_total a b with h | h
      · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; linarith
      · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; linarith
    have h1 := hmax_eq (π 0) (π 1) hsum
    have h2 := hmax_eq (π' 0) (π' 1) hsum'
    dsimp only [Δ]; linarith
  · rw [satisfiesAxiomA2_def]; intro hA2
    set S : Set (Fin 2 → ℝ) :=
      {π : Fin 2 → ℝ | ProbabilityTheory.IsProbDist π ∧ ∀ k : Fin 2, 0 < π k}
    set γ : ℝ → (Fin 2 → ℝ) := fun t ↦ ![1 / 2 + t, 1 / 2 - t]
    have hγ_maps : Set.MapsTo γ (Set.Ioo (-1 / 4 : ℝ) (1 / 4)) S := fun t ht ↦
      ⟨ProbabilityTheory.isProbDist_iff.mpr
        ⟨fun k ↦ by fin_cases k <;> simp [γ] <;> linarith [ht.1, ht.2],
          by simp [Fin.sum_univ_two, γ]; norm_num⟩,
        fun k ↦ by fin_cases k <;> simp [γ] <;> linarith [ht.1, ht.2]⟩
    have hγ_smooth : ContDiff ℝ 1 γ := by
      rw [contDiff_pi]; intro i; fin_cases i
      · simpa [γ] using (contDiff_const (c := (1 / 2 : ℝ))).add contDiff_id
      · simpa [γ] using (contDiff_const (c := (1 / 2 : ℝ))).sub contDiff_id
    have hdiff : DifferentiableAt ℝ (Δ ∘ γ) 0 :=
      ((hA2.comp hγ_smooth.contDiffOn hγ_maps).differentiableOn one_ne_zero).differentiableAt
        (isOpen_Ioo.mem_nhds (by norm_num))
    have hright : HasDerivWithinAt (Δ ∘ γ) (-1) (Set.Ici 0) 0 := by
      have hlin :=
        ((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).sub (hasDerivAt_id 0)).hasDerivWithinAt
          (s := Set.Ici 0)
      rw [zero_sub] at hlin
      refine hlin.congr (fun t ht ↦ ?_) (by simp [Δ, γ]; norm_num)
      simp only [Δ, γ, Function.comp_apply, Pi.sub_apply, id_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [max_eq_left (by linarith [ht.out])]; ring
    have hleft : HasDerivWithinAt (Δ ∘ γ) 1 (Set.Iic 0) 0 := by
      have hlin :=
        ((hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).add (hasDerivAt_id 0)).hasDerivWithinAt
          (s := Set.Iic 0)
      rw [zero_add] at hlin
      refine hlin.congr (fun t ht ↦ ?_) (by simp [Δ, γ]; norm_num)
      simp only [Δ, γ, Function.comp_apply, Pi.add_apply, id_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [max_eq_right (by linarith [ht.out])]; ring
    have hd1 := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Set.Ici 0)
      hdiff.hasDerivAt.hasDerivWithinAt hright
    have hd2 := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv (Set.Iic 0)
      hdiff.hasDerivAt.hasDerivWithinAt hleft
    linarith

/-- Axioms (A2) and (A3) do not imply Axiom (A1), witnessed by
$\Delta(\pi) = 1 + G(\pi)$ on `Fin 2`. -/
theorem axiomA2_axiomA3_not_axiomA1 :
    ∃ Δ : (Fin 2 → ℝ) → ℝ,
      SatisfiesAxiomA2 Δ ∧ SatisfiesAxiomA3 Δ ∧ ¬SatisfiesAxiomA1 Δ := by
  set Δ : (Fin 2 → ℝ) → ℝ := fun π ↦ 1 + giniIndex π
  refine ⟨Δ, ?_, ?_, ?_⟩
  · rw [satisfiesAxiomA2_def]
    have hsmooth : ContDiff ℝ ⊤ Δ := by
      rw [show Δ = fun π : Fin 2 → ℝ ↦ 1 + (1 - ∑ k : Fin 2, (π k) ^ 2) by
        ext π; simp [Δ, giniIndex_def]]
      exact contDiff_const.add
        (contDiff_const.sub (ContDiff.sum fun k _ ↦ (contDiff_coord k).pow 2))
    exact (hsmooth.of_le le_top).contDiffOn
  · rw [satisfiesAxiomA3_def]; intro π π' hπ hπ' hstrict
    have hconc : StrictConcaveOn ℝ Set.univ (fun x : ℝ ↦ -x ^ 2) :=
      (Even.strictConvexOn_pow (by decide : Even 2) two_ne_zero).neg
    have hlt := strictSchurConcaveOn_sum_of_strictConcaveOn hconc
      (fun _ ↦ Set.mem_univ _) (fun _ ↦ Set.mem_univ _) hstrict
    simp only [Δ, giniIndex_def, sum_neg_distrib] at hlt ⊢; linarith
  · rw [satisfiesAxiomA1_def]; intro hA1
    have h0 := ((hA1 (Pi.single 0 1) (ProbabilityTheory.isProbDist_pi_single 0)).2).mpr ⟨0, rfl⟩
    simp [Δ, giniIndex_def, Fin.sum_univ_two] at h0

private lemma uniformDist_majorizedBy {K : ℕ} {π : Fin K → ℝ}
    (hπ : ProbabilityTheory.IsProbDist π) :
    TauCeti.MajorizedBy (uniformDist K) π := by
  have _ : Nonempty (Fin K) := hπ.nonempty
  have hKpos : 0 < K := Fintype.card_fin K ▸ Fintype.card_pos (α := Fin K)
  rw [TauCeti.majorizedBy_iff]
  refine ⟨fun k ↦ ?_, by rw [(isProbDist_uniformDist hKpos).sum_eq_one, hπ.sum_eq_one]⟩
  have hinc_u : TauCeti.incSort (uniformDist K) = uniformDist K :=
    TauCeti.incSort_eq_self_of_monotone fun _ _ _ ↦ le_rfl
  rw [hinc_u, uniformDist_eq_uniformPrefixDist, prefixSum_uniformPrefixDist le_rfl]
  set m := min k K
  have hmK : m ≤ K := min_le_right k K
  have hpre_min : TauCeti.prefixSum k (TauCeti.incSort π) =
      TauCeti.prefixSum m (TauCeti.incSort π) := by
    rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext i; simp only [mem_filter, mem_univ, true_and]; have := i.isLt; omega
  have hcross : (K : ℝ) * TauCeti.prefixSum m (TauCeti.incSort π) ≤ (m : ℝ) := by
    set A : Finset (Fin K) := univ.filter fun i : Fin K ↦ (i : ℕ) < m
    set B : Finset (Fin K) := univ.filter fun i : Fin K ↦ ¬(i : ℕ) < m
    have hAcard : A.card = m := card_filter_lt_of_le hmK
    have hBcard : B.card = K - m := by
      have hpart := Finset.card_filter_add_card_filter_not (s := univ)
        (p := fun i : Fin K ↦ (i : ℕ) < m)
      rw [card_fin, hAcard] at hpart; exact Nat.eq_sub_of_add_eq' hpart
    have hpart_sum :
        TauCeti.prefixSum m (TauCeti.incSort π) + ∑ j ∈ B, TauCeti.incSort π j = 1 := by
      rw [← hπ.sum_eq_one, ← TauCeti.sum_incSort π, TauCeti.prefixSum_def]
      exact sum_filter_add_sum_filter_not univ (fun i : Fin K ↦ (i : ℕ) < m) (TauCeti.incSort π)
    have hAB : (B.card : ℝ) * ∑ i ∈ A, TauCeti.incSort π i ≤
        (A.card : ℝ) * ∑ j ∈ B, TauCeti.incSort π j := by
      have hpair : ∑ i ∈ A, ∑ j ∈ B, TauCeti.incSort π i ≤
          ∑ i ∈ A, ∑ j ∈ B, TauCeti.incSort π j := sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦ by
        have := (mem_filter.mp hi).2; have := (mem_filter.mp hj).2
        exact TauCeti.incSort_monotone π (Fin.le_def.mpr (by omega))
      simpa [sum_const, nsmul_eq_mul, sum_mul, mul_sum, mul_comm] using hpair
    rw [hAcard, hBcard, Nat.cast_sub hmK, ← TauCeti.prefixSum_def,
      show ∑ j ∈ B, TauCeti.incSort π j = 1 - TauCeti.prefixSum m (TauCeti.incSort π) by
        linarith] at hAB
    linarith
  rw [hpre_min, min_eq_left hmK, mul_one_div, le_div_iff₀ (Nat.cast_pos.mpr hKpos), mul_comm]
  exact hcross

/-- If `Δ` is continuous on the probability simplex and satisfies Axiom (A3), then `Δ` is
permutation-invariant on every probability distribution. -/
theorem permInvariant_of_continuousOn_of_axiomA3 {K : ℕ} {Δ : (Fin K → ℝ) → ℝ}
    (hcont : ContinuousOn Δ {π : Fin K → ℝ | ProbabilityTheory.IsProbDist π})
    (hA3 : SatisfiesAxiomA3 Δ) {π : Fin K → ℝ} (hπ : ProbabilityTheory.IsProbDist π)
    (σ : Equiv.Perm (Fin K)) :
    Δ (π ∘ σ) = Δ π := by
  rw [satisfiesAxiomA3_def] at hA3
  have hle_of : ∀ (p : Fin K → ℝ) (τ : Equiv.Perm (Fin K)),
      ProbabilityTheory.IsProbDist p → Δ (p ∘ τ) ≤ Δ p := fun p τ hp ↦ by
    rcases eq_or_ne (p ∘ τ) p with heq | hne
    · rw [heq]
    · have _ : Nonempty (Fin K) := hp.nonempty
      have hKpos : 0 < K := Fintype.card_fin K ▸ Fintype.card_pos (α := Fin K)
      set u : Fin K → ℝ := uniformDist K
      have hu : ProbabilityTheory.IsProbDist u := isProbDist_uniformDist hKpos
      have hp_ne_u : p ≠ u := fun hpu ↦ hne (by ext i; simp [hpu, u])
      set t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
      set seq : ℕ → Fin K → ℝ := fun n ↦ t n • u + (1 - t n) • p
      have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ by dsimp only [t]; positivity
      have ht_lt_one : ∀ n : ℕ, t n < 1 := fun n ↦ by
        dsimp only [t]; rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hseq_prob : ∀ n : ℕ, ProbabilityTheory.IsProbDist (seq n) := fun n ↦ by
        rw [ProbabilityTheory.isProbDist_iff]
        refine ⟨fun i ↦ ?_, ?_⟩
        · simp only [seq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          exact add_nonneg (mul_nonneg (ht_pos n).le (hu.nonneg i))
            (mul_nonneg (sub_nonneg.mpr (ht_lt_one n).le) (hp.nonneg i))
        · simp only [seq, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib,
            ← mul_sum, hu.sum_eq_one, hp.sum_eq_one]; ring
      have hdec_gt : (1 : ℝ) / K < TauCeti.decSort p ⟨0, hKpos⟩ := by
        by_contra! hle; apply hp_ne_u
        have hcoord_le : ∀ i : Fin K, p i ≤ (1 : ℝ) / K := fun i ↦
          (TauCeti.le_decSort_zero p hKpos i).trans hle
        ext i; by_contra hne_i
        have hsum_lt := sum_lt_sum (fun j _ ↦ hcoord_le j)
          ⟨i, mem_univ i, lt_of_le_of_ne (hcoord_le i) hne_i⟩
        have hunif_sum : ∑ _ : Fin K, ((1 : ℝ) / K) = 1 := by
          simp [sum_const, nsmul_eq_mul, (Nat.cast_pos.mpr hKpos).ne']
        linarith [hp.sum_eq_one]
      have hseq_strict : ∀ n : ℕ, StrictMajorizedBy (seq n) (p ∘ τ) := fun n ↦ by
        have hmaj_τ : TauCeti.MajorizedBy (seq n) (p ∘ τ) :=
          ((TauCeti.convex_setOf_majorizedBy p) (uniformDist_majorizedBy hp)
            (TauCeti.MajorizedBy.refl p) (ht_pos n).le (sub_nonneg.mpr (ht_lt_one n).le)
            (add_sub_cancel (t n) 1)).comp_perm_right τ
        refine (strictMajorizedBy_iff_not_perm _ _).mpr ⟨hmaj_τ, fun ⟨ρ, hρ⟩ ↦ ?_⟩
        have hdec_seq : TauCeti.decSort (seq n) = t n • u + (1 - t n) • TauCeti.decSort p := by
          have hlin : seq n = (fun y ↦ t n * ((1 : ℝ) / K) + (1 - t n) * y) ∘ p := by
            ext i; simp [seq, u, uniformDist_apply]
          rw [hlin, TauCeti.decSort_comp_monotone (fun a b hab ↦ add_le_add_right
            (mul_le_mul_of_nonneg_left hab (sub_nonneg.mpr (ht_lt_one n).le)) _)]
          ext i; simp [u, uniformDist_apply]
        have h0 := congrFun (hdec_seq.symm.trans (by
          rw [hρ, TauCeti.decSort_comp_perm, TauCeti.decSort_comp_perm])) ⟨0, hKpos⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, uniformDist_apply] at h0
        have hpos_t := ht_pos n; nlinarith
      have ht_tendsto : Tendsto t atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
          tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop
        simpa [t, one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1
      have hseq_tendsto : Tendsto seq atTop (𝓝 p) := by
        rw [tendsto_pi_nhds]; intro i
        simpa [seq] using (ht_tendsto.mul_const (u i)).add
          (((tendsto_const_nhds (x := (1 : ℝ))).sub ht_tendsto).mul_const (p i))
      have hΔ_tendsto : Tendsto (fun n ↦ Δ (seq n)) atTop (𝓝 (Δ p)) :=
        (hcont p hp).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          hseq_tendsto (Eventually.of_forall hseq_prob))
      exact ge_of_tendsto hΔ_tendsto (Eventually.of_forall fun n ↦
        (hA3 (seq n) (p ∘ τ) (hseq_prob n) (hp.comp_equiv τ) (hseq_strict n)).le)
  have h2 := hle_of (π ∘ σ) σ⁻¹ (hπ.comp_equiv σ)
  have hinv : (π ∘ σ) ∘ ⇑(σ⁻¹) = π := by ext i; simp
  rw [hinv] at h2; exact le_antisymm (hle_of π σ hπ) h2

/-- On `Fin 2`, strict Schur-concavity (Axiom (A3)) alone without continuity does not imply
permutation invariance, as witnessed by $\Delta(\pi) = 2\pi_0\pi_1 - \mathbf{1}_{\pi = (1, 0)}$. -/
theorem exists_axiomA3_not_permInvariant :
    ∃ (Δ : (Fin 2 → ℝ) → ℝ) (π : Fin 2 → ℝ) (σ : Equiv.Perm (Fin 2)),
      ProbabilityTheory.IsProbDist π ∧ SatisfiesAxiomA3 Δ ∧ Δ (π ∘ σ) ≠ Δ π := by
  classical
  set p₀ : Fin 2 → ℝ := Pi.single 0 1
  set Δ : (Fin 2 → ℝ) → ℝ := fun π ↦ 2 * π 0 * π 1 - if π = p₀ then 1 else 0
  refine ⟨Δ, p₀, Equiv.swap 0 1, ProbabilityTheory.isProbDist_pi_single 0, ?_, ?_⟩
  · rw [satisfiesAxiomA3_def]; intro π π' hπ hπ' hstrict
    have hprod_lt : 2 * π' 0 * π' 1 < 2 * π 0 * π 1 := by
      linarith [fin2_mul_lt_of_strictMajorizedBy hπ hπ' hstrict]
    have hπ_ne : π ≠ p₀ := fun heq ↦ by
      rw [heq] at hprod_lt; simp only [p₀, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0),
        mul_zero] at hprod_lt; nlinarith [hπ'.nonneg 0, hπ'.nonneg 1]
    have hpen_nonneg : (0 : ℝ) ≤ if π' = p₀ then 1 else 0 := by split_ifs <;> norm_num
    dsimp only [Δ]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hπ_ne)]; linarith
  · have hswap : (p₀ ∘ Equiv.swap (0 : Fin 2) 1) ≠ p₀ := fun h ↦ by
      have h0 := congrFun h 0; simp [p₀] at h0
    dsimp only [Δ]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hswap)]; simp [p₀]

/-- Any family of functionals satisfying Axiom (A3) and zero-padding invariance
$\Delta(\pi_1, \dots, \pi_K, 0) = \Delta(\pi_1, \dots, \pi_K)$ strictly increases along the
uniform distributions $K \mapsto (1/K, \dots, 1/K)$ for $K \ge 1$. -/
theorem uniform_strictMono_of_axiomA3 (Δ : ∀ K : ℕ, (Fin K → ℝ) → ℝ)
    (hA3 : ∀ K : ℕ, SatisfiesAxiomA3 (Δ K))
    (hpad : ∀ (K : ℕ) (π : Fin K → ℝ), Δ (K + 1) (Fin.snoc π 0) = Δ K π) :
    StrictMonoOn (fun K : ℕ ↦ Δ K (uniformDist K)) {K : ℕ | 1 ≤ K} := by
  have hstep : ∀ K : ℕ, 1 ≤ K → Δ K (uniformDist K) < Δ (K + 1) (uniformDist (K + 1)) := by
    intro K hK
    have hsnoc_eq : Fin.snoc (uniformDist K) 0 = uniformPrefixDist (K + 1) K := by
      ext i; rw [uniformPrefixDist_apply]
      rcases lt_or_ge (i : ℕ) K with hi | hi
      · rw [show i = (⟨i, hi⟩ : Fin K).castSucc from Fin.ext rfl, Fin.snoc_castSucc,
          uniformDist_apply]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd hi h).symm
      · have hi_eq : i = Fin.last K := Fin.ext (by have := i.isLt; simp; omega)
        rw [hi_eq, Fin.snoc_last]
        exact (ite_eq_right_iff.mpr fun h ↦ by omega).symm
    have hstrict : StrictMajorizedBy (uniformDist (K + 1)) (Fin.snoc (uniformDist K) 0) := by
      rw [uniformDist_eq_uniformPrefixDist, hsnoc_eq]
      exact uniformPrefixDist_strictMajorizedBy_of_lt hK (Nat.lt_succ_self K) le_rfl
    have hA3K := hA3 (K + 1)
    rw [satisfiesAxiomA3_def] at hA3K
    have hlt := hA3K (uniformDist (K + 1)) (Fin.snoc (uniformDist K) 0)
      (isProbDist_uniformDist (by omega))
      (hsnoc_eq ▸ isProbDist_uniformPrefixDist hK (Nat.le_succ K)) hstrict
    rwa [hpad K (uniformDist K)] at hlt
  intro a ha b _ hab
  have haux : ∀ k : ℕ, a + 1 ≤ k → Δ a (uniformDist a) < Δ k (uniformDist k) := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base => exact hstep a ha
    | succ k hk ih => exact ih.trans (hstep k (by omega))
  exact haux b hab

/-- Discrete Shannon entropy satisfies Shannon's grouping / recursivity axiom:
$H_1(\pi_1, \dots, t\pi_k, \dots, \pi_K, (1-t)\pi_k) = H_1(\pi) + \pi_k H_1(t, 1-t)$
for $\pi_k \ge 0$ and $t \in [0, 1]$. -/
theorem shannon_recursivity_eq {K : ℕ} (π : Fin K → ℝ) (k : Fin K) {t : ℝ}
    (hp : 0 ≤ π k) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    shannonEntropy (Fin.snoc (Function.update π k (t * π k)) ((1 - t) * π k)) =
      shannonEntropy π + π k * shannonEntropy ![t, 1 - t] := by
  have hscalar : (t * π k) * Real.log (t * π k) + ((1 - t) * π k) * Real.log ((1 - t) * π k) =
      π k * Real.log (π k) + π k * (t * Real.log t + (1 - t) * Real.log (1 - t)) := by
    rcases eq_or_lt_of_le hp with hp0 | hp_pos
    · simp [← hp0]
    · rcases eq_or_lt_of_le ht.1 with ht0 | ht_pos
      · simp [← ht0]
      · rcases eq_or_lt_of_le ht.2 with ht1 | ht_lt1
        · simp [ht1]
        · have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_lt1
          rw [Real.log_mul ht_pos.ne' hp_pos.ne', Real.log_mul h1t_pos.ne' hp_pos.ne']; ring
  simp only [shannonEntropy_def, InformationTheory.finiteShannonEntropy_def]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  rw [Fin.sum_univ_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_zero]
  rw [← add_sum_erase univ (fun i : Fin K ↦
      Function.update π k (t * π k) i * Real.log (Function.update π k (t * π k) i)) (mem_univ k),
    ← add_sum_erase univ (fun i : Fin K ↦ π i * Real.log (π i)) (mem_univ k),
    Function.update_self]
  have herase : ∑ i ∈ univ.erase k,
      Function.update π k (t * π k) i * Real.log (Function.update π k (t * π k) i) =
      ∑ i ∈ univ.erase k, π i * Real.log (π i) :=
    sum_congr rfl fun i hi ↦ by simp [Function.update_of_ne (mem_erase.mp hi).1]
  rw [herase]; linarith

/-- The Gini index satisfies Axioms (A1)–(A3) yet fails Shannon's recursivity identity at
$\pi = (1/2, 1/2)$ and $t = 1/2$. -/
theorem gini_not_recursive :
    let π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    giniIndex (Fin.snoc (Function.update π 0 ((1 / 2 : ℝ) * π 0))
      ((1 - (1 / 2 : ℝ)) * π 0)) ≠
      giniIndex π + π 0 * giniIndex ![1 / 2, 1 - (1 / 2 : ℝ)] := by
  intro π
  rw [giniIndex_def, giniIndex_def, giniIndex_def, Fin.sum_univ_castSucc, Fin.sum_univ_two,
    Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Function.update_self, Function.update_of_ne (by decide)]
  simp [π]; norm_num

/-- A strictly concave D-dispersion functional satisfies Axiom (A3) (strict Schur-concavity)
on the probability simplex. -/
theorem satisfiesAxiomA3_of_isDDispersion_of_strictConcaveOn {K : ℕ}
    {Δ : (Fin K → ℝ) → ℝ} (hD : IsDDispersion Δ)
    (hconc : StrictConcaveOn ℝ {π : Fin K → ℝ | ProbabilityTheory.IsProbDist π} Δ) :
    SatisfiesAxiomA3 Δ := by
  rw [isDDispersion_def] at hD
  obtain ⟨_, hperm, hconc_weak, _, _⟩ := hD
  set S : Set (Fin K → ℝ) := {π : Fin K → ℝ | ProbabilityTheory.IsProbDist π}
  have hS_symm : TauCeti.IsSymmetricSet S :=
    TauCeti.isSymmetricSet_iff.mpr fun _ hx σ ↦ hx.comp_equiv σ
  have hschur : TauCeti.IsSchurConcaveOn S Δ :=
    hconc_weak.isSchurConcaveOn_of_isPermInvariantOn hS_symm hperm
  rw [satisfiesAxiomA3_def]; intro π π' hπ hπ' hstrict
  refine strictSchurConcaveOn_of_monotoneRobinHoodStep hconc.1 hS_symm hperm
    (fun u v hu hv hstep ↦ (TauCeti.isSchurConcaveOn_iff.mp hschur) hv hu hstep.majorizedBy)
    (fun u v hu _ hstep hne ↦ ?_) hπ hπ' hstrict
  obtain ⟨i, j, δ, hij, hδ_pos, _, hv_le, rfl⟩ := monotoneRobinHoodStep_ne_unpack hstep hne
  have hji : j ≠ i := hij.ne'
  have hgap : 0 < u j - u i := by linarith
  set t : ℝ := δ / (u j - u i)
  have ht0 : 0 < t := div_pos hδ_pos hgap
  have h1t : 0 < 1 - t := sub_pos.mpr ((div_lt_one hgap).mpr (by linarith))
  have hmul : t * (u j - u i) = δ := div_mul_cancel₀ δ hgap.ne'
  have hswap_ne : u ≠ u ∘ Equiv.swap i j := fun heq ↦ by
    have hi := congrFun heq i; simp [Equiv.swap_apply_left] at hi; linarith
  have hcomb : TauCeti.robinHood u j i δ = (1 - t) • u + t • (u ∘ Equiv.swap i j) := by
    ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply]
    rcases eq_or_ne k i with rfl | hki
    · rw [TauCeti.robinHood_apply_right u hji, Equiv.swap_apply_left]; linarith
    · rcases eq_or_ne k j with rfl | hkj
      · rw [TauCeti.robinHood_apply_left u hji, Equiv.swap_apply_right]; linarith
      · rw [TauCeti.robinHood_apply_of_ne u hkj hki, Equiv.swap_apply_of_ne_of_ne hki hkj]; ring
  have hstrict_mix := hconc.2 hu (TauCeti.isSymmetricSet_iff.mp hS_symm hu (Equiv.swap i j))
    hswap_ne h1t ht0 (sub_add_cancel 1 t)
  rw [← hcomb] at hstrict_mix
  have hperm_eq : Δ (u ∘ Equiv.swap i j) = Δ u :=
    TauCeti.isPermInvariantOn_iff.mp hperm hu (Equiv.swap i j)
  simp only [smul_eq_mul, hperm_eq] at hstrict_mix; linarith

end StrictSchurAndRemarks

/-! ### 3. Validity of classical entropy measures -/

section ClassicalEntropies

private lemma eq_zero_or_one_of_negMulLog_eq_zero {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hz : Real.negMulLog x = 0) : x = 0 ∨ x = 1 := by
  rw [Real.negMulLog, neg_mul, neg_eq_zero, mul_eq_zero] at hz
  rcases hz with h0 | hlog
  · exact Or.inl h0
  · rcases eq_or_lt_of_le hx0 with h0 | hx_pos
    · exact Or.inl h0.symm
    · rcases eq_or_lt_of_le hx1 with h1 | hx_lt1
      · exact Or.inr h1
      · exact absurd hlog (Real.log_neg hx_pos hx_lt1).ne

private lemma finiteExtropy_eq_sum_negMulLog {K : ℕ} (π : Fin K → ℝ) :
    finiteExtropy π = ∑ k : Fin K, Real.negMulLog (1 - π k) := by
  rw [finiteExtropy_def, ← sum_neg_distrib]
  exact sum_congr rfl fun k _ ↦ by rw [Real.negMulLog]; ring

private lemma contDiffOn_log_Ioi : ContDiffOn ℝ ⊤ Real.log (Set.Ioi (0 : ℝ)) :=
  Real.contDiffOn_log.mono fun _ hx ↦ ne_of_gt hx

/-- For integer order $m > 1$ and $K \ge 1$, Tsallis entropy
$H_m(\pi) = \frac{1}{m - 1}(1 - \sum_{k=1}^K \pi_k^m)$ satisfies Axioms (A1)–(A3) and is
therefore a valid spread measure. -/
theorem tsallisEntropyInt_isValidSpreadMeasure {K m : ℕ} (hm : 1 < m) (_hK : 1 ≤ K) :
    IsValidSpreadMeasure (tsallisEntropyInt m (K := K)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hm)
  rw [isValidSpreadMeasure_def, satisfiesAxiomA1_def, satisfiesAxiomA2_def, satisfiesAxiomA3_def]
  refine ⟨?_, ?_, ?_⟩
  · intro π hπ
    have hpow_le : ∀ k : Fin K, (π k) ^ m ≤ π k := fun k ↦ by
      simpa using pow_le_pow_of_le_one (hπ.nonneg k) (hπ.le_one k) (by omega : 1 ≤ m)
    have hsum_le : ∑ k : Fin K, (π k) ^ m ≤ 1 :=
      (sum_le_sum fun k _ ↦ hpow_le k).trans_eq hπ.sum_eq_one
    rw [tsallisEntropyInt_def]
    refine ⟨div_nonneg (sub_nonneg.mpr hsum_le) hm_pos.le, ⟨fun hzero ↦ ?_, fun ⟨k₀, hk₀⟩ ↦ ?_⟩⟩
    · have hsub : 1 - ∑ k : Fin K, (π k) ^ m = 0 :=
        (div_eq_zero_iff.mp hzero).resolve_right hm_pos.ne'
      have hall := (sum_eq_sum_iff_of_le fun k _ ↦ hpow_le k).mp (by linarith [hπ.sum_eq_one])
      obtain ⟨k₀, hk₀_pos⟩ := hπ.exists_pos
      refine ⟨k₀, ?_⟩; by_contra hk₀_ne1
      have hstrict : (π k₀) ^ m < π k₀ := by
        simpa using pow_lt_pow_right_of_lt_one₀ hk₀_pos (lt_of_le_of_ne (hπ.le_one k₀) hk₀_ne1) hm
      exact hstrict.ne (hall k₀ (mem_univ k₀))
    · rw [probDist_eq_pi_single_of_eq_one hπ hk₀]
      simp [Pi.single_apply, zero_pow (by omega : m ≠ 0)]
  · have hsmooth : ContDiff ℝ ⊤ (tsallisEntropyInt m (K := K)) := by
      rw [funext (tsallisEntropyInt_def m)]
      exact (contDiff_const.sub (ContDiff.sum fun k _ ↦ (contDiff_coord k).pow m)).div_const _
    exact (hsmooth.of_le le_top).contDiffOn
  · intro π π' hπ hπ' hstrict
    have hconv : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ m) := by
      simpa [Real.rpow_natCast] using strictConvexOn_rpow (Nat.one_lt_cast.mpr hm)
    have hlt := strictSchurConcaveOn_sum_of_strictConcaveOn hconv.neg
      (fun k ↦ hπ.nonneg k) (fun k ↦ hπ'.nonneg k) hstrict
    simp only [Pi.neg_apply, sum_neg_distrib] at hlt
    rw [tsallisEntropyInt_def, tsallisEntropyInt_def]
    exact div_lt_div_of_pos_right (by linarith) hm_pos

/-- The Gini index coincides with integer-order Tsallis entropy at $m = 2$. -/
theorem giniIndex_eq_tsallisEntropyInt_two {K : ℕ} :
    giniIndex (K := K) = tsallisEntropyInt 2 := by
  ext π; simp only [giniIndex_def, tsallisEntropyInt_def]; norm_num

/-- For $K \ge 1$, the Gini index $G(\pi) = 1 - \sum_{k=1}^K \pi_k^2$ satisfies Axioms (A1)–(A3)
and is therefore a valid spread measure. -/
theorem giniIndex_isValidSpreadMeasure {K : ℕ} (hK : 1 ≤ K) :
    IsValidSpreadMeasure (giniIndex (K := K)) := by
  rw [giniIndex_eq_tsallisEntropyInt_two]
  exact tsallisEntropyInt_isValidSpreadMeasure (by norm_num) hK

/-- For $K \ge 1$, discrete Shannon entropy $H_1(\pi) = -\sum_{k=1}^K \pi_k \log \pi_k$ satisfies
Axioms (A1)–(A3) and is therefore a valid spread measure. -/
theorem shannonEntropy_isValidSpreadMeasure {K : ℕ} (_hK : 1 ≤ K) :
    IsValidSpreadMeasure (shannonEntropy (K := K)) := by
  rw [isValidSpreadMeasure_def, satisfiesAxiomA1_def, satisfiesAxiomA2_def, satisfiesAxiomA3_def]
  refine ⟨?_, ?_, ?_⟩
  · intro π hπ
    rw [shannonEntropy_def]
    refine ⟨InformationTheory.finiteShannonEntropy_nonneg hπ, ⟨fun hzero ↦ ?_, fun ⟨k₀, hk₀⟩ ↦ ?_⟩⟩
    · rw [InformationTheory.finiteShannonEntropy_eq_sum_negMulLog] at hzero
      have hall := (sum_eq_zero_iff_of_nonneg fun k _ ↦
        Real.negMulLog_nonneg (hπ.nonneg k) (hπ.le_one k)).mp hzero
      obtain ⟨k₀, hk₀_pos⟩ := hπ.exists_pos
      rcases eq_zero_or_one_of_negMulLog_eq_zero (hπ.nonneg k₀) (hπ.le_one k₀)
          (hall k₀ (mem_univ k₀)) with h0 | h1
      · exact absurd h0 hk₀_pos.ne'
      · exact ⟨k₀, h1⟩
    · rw [probDist_eq_pi_single_of_eq_one hπ hk₀, InformationTheory.finiteShannonEntropy_pi_single]
  · set U : Set (Fin K → ℝ) := {π : Fin K → ℝ | ∀ k : Fin K, 0 < π k}
    have hsmooth : ContDiffOn ℝ ⊤ (shannonEntropy (K := K)) U := by
      rw [show shannonEntropy (K := K) = fun π : Fin K → ℝ ↦
          -∑ k : Fin K, π k * Real.log (π k) from
        funext fun π ↦ by simp [shannonEntropy_def, InformationTheory.finiteShannonEntropy_def]]
      exact (ContDiffOn.sum fun k _ ↦ ((contDiff_coord k).contDiffOn).mul
        (contDiffOn_log_Ioi.comp (contDiff_coord k).contDiffOn fun π (hπ : π ∈ U) ↦ hπ k)).neg
    exact (hsmooth.of_le le_top).mono fun _ h ↦ h.2
  · intro π π' hπ hπ' hstrict
    have hlt := strictSchurConcaveOn_sum_of_strictConcaveOn Real.strictConcaveOn_negMulLog
      (fun k ↦ hπ.nonneg k) (fun k ↦ hπ'.nonneg k) hstrict
    simpa only [shannonEntropy_def,
      InformationTheory.finiteShannonEntropy_eq_sum_negMulLog] using hlt

/-- Discrete extropy $J(\pi) = -\sum_{k=1}^K (1 - \pi_k) \log(1 - \pi_k)$ satisfies Axiom (A1)
for every $K \ge 1$. -/
theorem finiteExtropy_satisfiesAxiomA1 {K : ℕ} (_hK : 1 ≤ K) :
    SatisfiesAxiomA1 (finiteExtropy (K := K)) := by
  rw [satisfiesAxiomA1_def]; intro π hπ
  have hnonneg : 0 ≤ finiteExtropy π := by
    rw [finiteExtropy_eq_sum_negMulLog]
    exact sum_nonneg fun k _ ↦
      Real.negMulLog_nonneg (sub_nonneg.mpr (hπ.le_one k)) (by linarith [hπ.nonneg k])
  refine ⟨hnonneg, ⟨fun hzero ↦ ?_, fun ⟨k₀, hk₀⟩ ↦ ?_⟩⟩
  · rw [finiteExtropy_eq_sum_negMulLog] at hzero
    have hall := (sum_eq_zero_iff_of_nonneg fun k _ ↦
      Real.negMulLog_nonneg (sub_nonneg.mpr (hπ.le_one k)) (by linarith [hπ.nonneg k])).mp hzero
    obtain ⟨k₀, hk₀_pos⟩ := hπ.exists_pos
    rcases eq_zero_or_one_of_negMulLog_eq_zero (sub_nonneg.mpr (hπ.le_one k₀))
        (by linarith [hπ.nonneg k₀]) (hall k₀ (mem_univ k₀)) with h0 | h1
    · exact ⟨k₀, by linarith⟩
    · exact absurd (by linarith : π k₀ = 0) hk₀_pos.ne'
  · rw [finiteExtropy_eq_sum_negMulLog, probDist_eq_pi_single_of_eq_one hπ hk₀]
    exact sum_eq_zero fun k _ ↦ by
      by_cases hk : k = k₀ <;> simp [hk, Real.negMulLog_zero, Real.negMulLog_one]

/-- Discrete extropy $J(\pi)$ is $C^1$ on the relative interior of the probability simplex
$\{\pi \in \mathcal{S}^K \mid \forall k, 0 < \pi_k\}$ for every $K \ge 2$ (where $0 < \pi_k < 1$
ensures $1 - \pi_k > 0$). -/
theorem finiteExtropy_contDiffOn_interior_simplex {K : ℕ} (hK : 2 ≤ K) :
    ContDiffOn ℝ 1 (finiteExtropy (K := K))
      {π : Fin K → ℝ | ProbabilityTheory.IsProbDist π ∧ ∀ k : Fin K, 0 < π k} := by
  set U : Set (Fin K → ℝ) := {π : Fin K → ℝ | ∀ k : Fin K, π k < 1}
  have hsub : {π : Fin K → ℝ | ProbabilityTheory.IsProbDist π ∧ ∀ k : Fin K, 0 < π k} ⊆ U := by
    intro π ⟨hπ, hpos⟩ k
    obtain ⟨k', hk'⟩ := Fintype.exists_ne_of_one_lt_card
      (by rw [Fintype.card_fin]; omega : 1 < Fintype.card (Fin K)) k
    linarith [probDist_add_le_one hπ hk', hpos k']
  have hcoord : ∀ k : Fin K, ContDiff ℝ ⊤ (fun π : Fin K → ℝ ↦ 1 - π k) :=
    fun k ↦ contDiff_const.sub (contDiff_coord k)
  have hsmooth : ContDiffOn ℝ ⊤ (finiteExtropy (K := K)) U := by
    rw [funext finiteExtropy_def]
    exact (ContDiffOn.sum fun k _ ↦ ((hcoord k).contDiffOn).mul
      (contDiffOn_log_Ioi.comp (hcoord k).contDiffOn fun π (hπ : π ∈ U) ↦ sub_pos.mpr (hπ k))).neg
  exact (hsmooth.of_le le_top).mono hsub

/-- Discrete extropy $J(\pi)$ satisfies Axiom (A3) (strict Schur-concavity) in every
dimension `K`. -/
theorem finiteExtropy_satisfiesAxiomA3 {K : ℕ} :
    SatisfiesAxiomA3 (finiteExtropy (K := K)) := by
  have hconc : StrictConcaveOn ℝ (Set.Iic (1 : ℝ)) (fun x : ℝ ↦ Real.negMulLog (1 - x)) := by
    refine ⟨convex_Iic 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    have hlin : 1 - (a • x + b • y) = a • (1 - x) + b • (1 - y) := by
      simp only [smul_eq_mul]; linear_combination -hab
    dsimp only; rw [hlin]
    exact Real.strictConcaveOn_negMulLog.2 (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
      (fun h ↦ hxy (by linarith)) ha hb hab
  rw [satisfiesAxiomA3_def]; intro π π' hπ hπ' hstrict
  rw [finiteExtropy_eq_sum_negMulLog, finiteExtropy_eq_sum_negMulLog]
  exact strictSchurConcaveOn_sum_of_strictConcaveOn hconc
    (fun k ↦ hπ.le_one k) (fun k ↦ hπ'.le_one k) hstrict

/-- For every $K \ge 2$, discrete extropy $J(\pi)$ satisfies Axioms (A1)–(A3) and is therefore a
valid spread measure. -/
theorem finiteExtropy_isValidSpreadMeasure {K : ℕ} (hK : 2 ≤ K) :
    IsValidSpreadMeasure (finiteExtropy (K := K)) := by
  rw [isValidSpreadMeasure_def]
  refine ⟨finiteExtropy_satisfiesAxiomA1 (by omega), ?_, finiteExtropy_satisfiesAxiomA3⟩
  rw [satisfiesAxiomA2_def]
  exact finiteExtropy_contDiffOn_interior_simplex hK

/-- On the unconstrained positive orthant `{π : Fin K → ℝ | ∀ k, 0 < π k}` (without the simplex
normalization $\sum_k \pi_k = 1$), `ContDiffOn ℝ 1 (finiteExtropy (K := K))` fails for $K \ge 1$
because $(1 - x) \log(1 - x)$ is not differentiable at $x = 1$, showing why restricting Axiom
(A2) to the simplex interior is essential for extropy. -/
theorem not_contDiffOn_posOrthant_finiteExtropy {K : ℕ} (hK : 1 ≤ K) :
    ¬ContDiffOn ℝ 1 (finiteExtropy (K := K)) {π : Fin K → ℝ | ∀ k : Fin K, 0 < π k} := by
  intro hcont
  set U : Set (Fin K → ℝ) := {π : Fin K → ℝ | ∀ k : Fin K, 0 < π k}
  have hU_open : IsOpen U := by
    have hpi : U = Set.pi Set.univ fun _ : Fin K ↦ Set.Ioi (0 : ℝ) := by ext π; simp [U]
    rw [hpi]; exact isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
  set x₀ : Fin K → ℝ := fun _ ↦ 1
  have hdiff : DifferentiableAt ℝ (finiteExtropy (K := K)) x₀ :=
    (hcont.differentiableOn one_ne_zero).differentiableAt (hU_open.mem_nhds fun _ ↦ zero_lt_one)
  let k₀ : Fin K := ⟨0, by omega⟩
  set γ : ℝ → (Fin K → ℝ) := fun t ↦ x₀ + t • Pi.single k₀ 1
  have hγ_deriv : HasDerivAt γ (Pi.single k₀ 1) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ x₀ + t • Pi.single k₀ (1 : ℝ))
        (0 + (1 : ℝ) • Pi.single k₀ (1 : ℝ)) 0 :=
      (hasDerivAt_const (0 : ℝ) x₀).add ((hasDerivAt_id (0 : ℝ)).smul_const _)
    rwa [zero_add, one_smul] at h1
  have hγ0 : γ 0 = x₀ := by simp [γ]
  have hdiff0 : DifferentiableAt ℝ (finiteExtropy (K := K)) (γ 0) := hγ0.symm ▸ hdiff
  have hcomp : HasDerivAt (finiteExtropy (K := K) ∘ γ)
      (fderiv ℝ (finiteExtropy (K := K)) (γ 0) (Pi.single k₀ 1)) 0 :=
    hdiff0.hasFDerivAt.comp_hasDerivAt 0 hγ_deriv
  rw [hγ0] at hcomp
  have hval : ∀ t : ℝ, (finiteExtropy (K := K) ∘ γ) t = t * Real.log (-t) := fun t ↦ by
    simp only [Function.comp_apply, finiteExtropy_def,
      ← add_sum_erase univ (fun k : Fin K ↦ (1 - γ t k) * Real.log (1 - γ t k)) (mem_univ k₀)]
    rw [sum_eq_zero fun k hk ↦ by simp [γ, x₀, (mem_erase.mp hk).1], add_zero]
    simp only [γ, x₀, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    rw [show (1 : ℝ) - (1 + t) = -t by ring]; ring
  set δ := Real.exp (-|fderiv ℝ (finiteExtropy (K := K)) x₀ (Pi.single k₀ 1)| - 1)
  have ht_pos : 0 < δ := Real.exp_pos _
  have hslope := hcomp.tendsto_slope_zero
  simp only [hval, zero_add, zero_mul, sub_zero, smul_eq_mul] at hslope
  have hseq_tendsto : Tendsto (fun n : ℕ ↦ -(δ / ((n : ℝ) + 1))) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,
      Eventually.of_forall fun n ↦ neg_ne_zero.mpr (div_ne_zero ht_pos.ne' (by positivity))⟩
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    simpa using ((tendsto_const_nhds (x := δ)).div_atTop h1).neg
  have hlim : Tendsto (fun n : ℕ ↦ Real.log (δ / ((n : ℝ) + 1))) atTop
      (𝓝 (fderiv ℝ (finiteExtropy (K := K)) x₀ (Pi.single k₀ 1))) :=
    (hslope.comp hseq_tendsto).congr fun n ↦ by
      simp only [Function.comp_apply]
      rw [inv_mul_cancel_left₀ (neg_ne_zero.mpr (div_ne_zero ht_pos.ne' (by positivity))), neg_neg]
  have hle_const : ∀ n : ℕ, Real.log (δ / ((n : ℝ) + 1)) ≤
      -|fderiv ℝ (finiteExtropy (K := K)) x₀ (Pi.single k₀ 1)| - 1 := fun n ↦ by
    have hdiv_le : δ / ((n : ℝ) + 1) ≤ δ :=
      div_le_self ht_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact (Real.log_le_log (div_pos ht_pos (by positivity)) hdiv_le).trans_eq (Real.log_exp _)
  have hlim_le := le_of_tendsto hlim (Eventually.of_forall hle_const)
  linarith [neg_abs_le (fderiv ℝ (finiteExtropy (K := K)) x₀ (Pi.single k₀ 1))]

end ClassicalEntropies

end Papers.arxiv_2405_06813
