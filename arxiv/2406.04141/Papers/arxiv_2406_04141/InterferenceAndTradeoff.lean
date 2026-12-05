module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Sokolovskii, Parv Agarwal, Luis
   Alberto Croquevielle, Zijian Zhou, Thomas Heinis, "Coding Over Coupon Collector Channels for
   Combinatorial Motif-Based DNA Storage", arXiv:2406.04141 (v1),
   https://arxiv.org/abs/2406.04141v1, DOI: https://doi.org/10.1109/TCOMM.2024.3506938. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04141.CouponCollectorChannel
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

import PaperLib.InformationTheory.Entropy.Shannon
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Coupon Collector Channel with Interference and Read-Write Cost Trade-Off

Formalizes Section 3.3 and Section 3.4 of Sokolovskii et al.:
- Coupon Collector Channel with interference $\mathsf{CC}(n, k, R, \rho)$, element probabilities
  $\pi_{\mathsf{in}} = \rho / n + (1 - \rho) / k$ and $\pi_{\mathsf{out}} = \rho / n$, and
  likelihood
  $\mathbb{P}(\mathbf{y} \mid \mathbf{x}) = \pi_{\mathsf{in}}^s \pi_{\mathsf{out}}^{R - s}$.
- Symmetry of $\mathsf{CC}(n, k, R, \rho)$ under motif-library permutations (showing uniform
  input distribution achieves capacity) and Bayes posterior conditional-entropy representation
  $I(X; Y) = H(X) - \mathbb{E}[H(X \mid Y = \mathbf{y})]$, plus threshold-erasure capacity
  $\mathcal{C}_{\mathsf{NBEC}}(n, k, t) = \log_2 \binom{n}{k} (1 - \epsilon_t)$.
- Read-write cost trade-off per information bit
  $P(R) = p_{\mathsf{w}} / C(R) + p_{\mathsf{r}} R / C(R) = p_{\mathsf{r}} (\lambda + R) /
  C(R)$, derivative formula, first-order
  optimality condition $C(R^*) = (\lambda + R^*) C'(R^*)$, and
  tangent-line geometry.

## Main declarations

- `Papers.arxiv_2406_04141.piIn`, `Papers.arxiv_2406_04141.piOut`,
  `Papers.arxiv_2406_04141.matchCount`,
  `Papers.arxiv_2406_04141.ccInterferenceLikelihood`,
  `Papers.arxiv_2406_04141.ccInterferenceChannel`.
- `Papers.arxiv_2406_04141.isSymmetricChannel_ccInterferenceChannel`,
  `Papers.arxiv_2406_04141.infoCapacity_ccInterferenceChannel`,
  `Papers.arxiv_2406_04141.posteriorProb`,
  `Papers.arxiv_2406_04141.condEntropyGivenOutput`,
  `Papers.arxiv_2406_04141.channelMutualInfo_uniformFintype_ccInterferenceChannel`,
  `Papers.arxiv_2406_04141.nbecThresholdCapacity`.
- `Papers.arxiv_2406_04141.totalStorageCost`,
  `Papers.arxiv_2406_04141.hasDerivAt_totalStorageCost`,
  `Papers.arxiv_2406_04141.rwCost_firstOrder_iff`,
  `Papers.arxiv_2406_04141.rwCost_optimality_of_isLocalExtr`,
  `Papers.arxiv_2406_04141.rwCostTangentLine`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory

namespace Papers.arxiv_2406_04141

section InterferenceChannel

/-- Single-read probability `π_in = ρ * (1 / n) + (1 - ρ) * (1 / k)` of observing a specific
motif `m ∈ x` under interference rate `ρ`. -/
noncomputable def piIn (n k : ℕ) (ρ : ℝ) : ℝ :=
  ρ * (1 / (n : ℝ)) + (1 - ρ) * (1 / (k : ℝ))

/-- Definitional unfolding of `piIn`. -/
lemma piIn_def (n k : ℕ) (ρ : ℝ) :
    piIn n k ρ = ρ * (1 / (n : ℝ)) + (1 - ρ) * (1 / (k : ℝ)) :=
  rfl

/-- Single-read probability `π_out = ρ * (1 / n)` of observing a specific interfering motif
`m ∉ x` under interference rate `ρ`. -/
noncomputable def piOut (n : ℕ) (ρ : ℝ) : ℝ :=
  ρ * (1 / (n : ℝ))

/-- Definitional unfolding of `piOut`. -/
lemma piOut_def (n : ℕ) (ρ : ℝ) :
    piOut n ρ = ρ * (1 / (n : ℝ)) :=
  rfl

/-- `piOut n ρ ≥ 0` whenever `0 ≤ ρ`. -/
theorem piOut_nonneg (n : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) : 0 ≤ piOut n ρ := by
  rw [piOut_def]
  positivity

/-- `piIn n k ρ ≥ 0` whenever `0 ≤ ρ ≤ 1`. -/
theorem piIn_nonneg (n k : ℕ) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) : 0 ≤ piIn n k ρ := by
  rw [piIn_def]
  have h1 : 0 ≤ 1 - ρ := sub_nonneg.2 hρ1
  positivity

/-- Normalization of single-read probabilities across the `k` motifs in `x` and `n - k` motifs
outside `x`: `k * π_in + (n - k) * π_out = 1` for `0 < k ≤ n`. -/
theorem mul_piIn_add_mul_piOut {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (ρ : ℝ) :
    (k : ℝ) * piIn n k ρ + ((n - k : ℕ) : ℝ) * piOut n ρ = 1 := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (lt_of_lt_of_le hk hkn).ne'
  rw [piIn_def, piOut_def, Nat.cast_sub hkn]
  field_simp [hk_ne, hn_ne]
  ring

/-- Number `s = |{i : y_i ∈ x}|` of reads in `y : ReadSequence M R` matching a motif in `x`. -/
def matchCount {M : Type*} [DecidableEq M] {k R : ℕ}
    (x : CombinatorialSymbol M k) (y : ReadSequence M R) : ℕ :=
  #{i : Fin R | y i ∈ x.1}

/-- Definitional unfolding of `matchCount`. -/
lemma matchCount_def {M : Type*} [DecidableEq M] {k R : ℕ}
    (x : CombinatorialSymbol M k) (y : ReadSequence M R) :
    matchCount x y = #{i : Fin R | y i ∈ x.1} :=
  rfl

/-- `matchCount x y ≤ R`. -/
theorem matchCount_le {M : Type*} [DecidableEq M] {k R : ℕ}
    (x : CombinatorialSymbol M k) (y : ReadSequence M R) :
    matchCount x y ≤ R := by
  rw [matchCount_def]
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- Closed-form likelihood `P(y | x) = π_in ^ s * π_out ^ (R - s)`
for `s = matchCount x y`. -/
noncomputable def ccInterferenceLikelihood (n k R : ℕ) (ρ : ℝ) (s : ℕ) : ℝ :=
  (piIn n k ρ) ^ s * (piOut n ρ) ^ (R - s)

/-- Definitional unfolding of `ccInterferenceLikelihood`. -/
lemma ccInterferenceLikelihood_def (n k R : ℕ) (ρ : ℝ) (s : ℕ) :
    ccInterferenceLikelihood n k R ρ s = (piIn n k ρ) ^ s * (piOut n ρ) ^ (R - s) :=
  rfl

/-- Product-over-reads identity:
`∏ i : Fin R, (if y i ∈ x then π_in else π_out) =
π_in ^ matchCount x y * π_out ^ (R - matchCount x y)`. -/
theorem prod_elemProb_eq_ccInterferenceLikelihood {M : Type*} [DecidableEq M] {n k R : ℕ}
    (ρ : ℝ) (x : CombinatorialSymbol M k) (y : ReadSequence M R) :
    (∏ i : Fin R, if y i ∈ x.1 then piIn n k ρ else piOut n ρ) =
      ccInterferenceLikelihood n k R ρ (matchCount x y) := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, ccInterferenceLikelihood_def,
    matchCount_def]
  congr 2
  have hcompl : #{i : Fin R | y i ∉ x.1} + #{i : Fin R | y i ∈ x.1} = R := by
    rw [add_comm]
    simpa using
      Finset.card_filter_add_card_filter_not (fun i : Fin R ↦ y i ∈ x.1) (s := Finset.univ)
  omega

/-- Row normalization of `ccInterferenceLikelihood`: summing over all `y : ReadSequence M R`
yields `1` when `0 < k ≤ Fintype.card M` and `0 ≤ ρ ≤ 1`. -/
theorem sum_ccInterferenceLikelihood_eq_one {M : Type*} [Fintype M] [DecidableEq M] {k R : ℕ}
    (hk : 0 < k) (hkn : k ≤ Fintype.card M) (ρ : ℝ) (x : CombinatorialSymbol M k) :
    ∑ y : ReadSequence M R,
      ccInterferenceLikelihood (Fintype.card M) k R ρ (matchCount x y) = 1 := by
  simp_rw [← prod_elemProb_eq_ccInterferenceLikelihood]
  rw [← Fintype.prod_sum
    (fun (_ : Fin R) (m : M) ↦
      if m ∈ x.1 then piIn (Fintype.card M) k ρ else piOut (Fintype.card M) ρ)]
  have hsingle :
      (∑ m : M, if m ∈ x.1 then piIn (Fintype.card M) k ρ else piOut (Fintype.card M) ρ) = 1 := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have hin : #{m : M | m ∈ x.1} = k := by
      have hfilt : Finset.univ.filter (fun m : M ↦ m ∈ x.1) = x.1 := by
        ext m
        simp
      rw [hfilt, x.2]
    have hout : #{m : M | m ∉ x.1} = Fintype.card M - k := by
      have hfilt : Finset.univ.filter (fun m : M ↦ m ∉ x.1) = Finset.univ \ x.1 := by
        ext m
        simp
      rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, x.2]
    rw [hin, hout, mul_piIn_add_mul_piOut hk hkn ρ]
  simp [hsingle]

/-- The Coupon Collector Channel with interference `CC(n, k, R, ρ)` on `CombinatorialSymbol M k`
and `ReadSequence M R`. -/
noncomputable def ccInterferenceChannel (M : Type*) [Fintype M] [DecidableEq M] {k R : ℕ}
    (hk : 0 < k) (hkn : k ≤ Fintype.card M) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    DiscreteChannel (CombinatorialSymbol M k) (ReadSequence M R) := fun x ↦
  PMF.ofFintype
    (fun y : ReadSequence M R ↦
      ENNReal.ofReal (ccInterferenceLikelihood (Fintype.card M) k R ρ (matchCount x y)))
    (by
      have hnn : ∀ y : ReadSequence M R,
          0 ≤ ccInterferenceLikelihood (Fintype.card M) k R ρ (matchCount x y) := fun y ↦
        mul_nonneg (pow_nonneg (piIn_nonneg _ _ hρ0 hρ1) _) (pow_nonneg (piOut_nonneg _ hρ0) _)
      rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hnn y,
        sum_ccInterferenceLikelihood_eq_one hk hkn ρ x, ENNReal.ofReal_one])

/-- Definitional unfolding of `ccInterferenceChannel`. -/
lemma ccInterferenceChannel_def (M : Type*) [Fintype M] [DecidableEq M] {k R : ℕ}
    (hk : 0 < k) (hkn : k ≤ Fintype.card M) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ccInterferenceChannel M hk hkn ρ hρ0 hρ1 = fun x ↦
      PMF.ofFintype
        (fun y : ReadSequence M R ↦
          ENNReal.ofReal (ccInterferenceLikelihood (Fintype.card M) k R ρ (matchCount x y)))
        (by
          have hnn : ∀ y : ReadSequence M R,
              0 ≤ ccInterferenceLikelihood (Fintype.card M) k R ρ (matchCount x y) := fun y ↦
            mul_nonneg (pow_nonneg (piIn_nonneg _ _ hρ0 hρ1) _)
              (pow_nonneg (piOut_nonneg _ hρ0) _)
          rw [← ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hnn y,
            sum_ccInterferenceLikelihood_eq_one hk hkn ρ x, ENNReal.ofReal_one]) :=
  rfl

/-- Pointwise evaluation of `ccInterferenceChannel`. -/
@[simp, grind =]
theorem ccInterferenceChannel_apply (M : Type*) [Fintype M] [DecidableEq M] {k R : ℕ}
    (hk : 0 < k) (hkn : k ≤ Fintype.card M) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : CombinatorialSymbol M k) (y : ReadSequence M R) :
    ccInterferenceChannel M hk hkn ρ hρ0 hρ1 x y =
      ENNReal.ofReal (ccInterferenceLikelihood (Fintype.card M) k R ρ (matchCount x y)) :=
  rfl

/-- Real-valued pointwise transition probability of `ccInterferenceChannel`. -/
theorem toReal_ccInterferenceChannel_apply (M : Type*) [Fintype M] [DecidableEq M] {k R : ℕ}
    (hk : 0 < k) (hkn : k ≤ Fintype.card M) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (x : CombinatorialSymbol M k) (y : ReadSequence M R) :
    (ccInterferenceChannel M hk hkn ρ hρ0 hρ1 x y).toReal =
      ccInterferenceLikelihood (Fintype.card M) k R ρ (matchCount x y) := by
  rw [ccInterferenceChannel_apply, ENNReal.toReal_ofReal]
  exact mul_nonneg (pow_nonneg (piIn_nonneg _ _ hρ0 hρ1) _) (pow_nonneg (piOut_nonneg _ hρ0) _)

private def permActSymbol {M : Type*} {k : ℕ}
    (σ : Equiv.Perm M) (x : CombinatorialSymbol M k) : CombinatorialSymbol M k :=
  ⟨x.1.map σ.toEmbedding, by rw [Finset.card_map, x.2]⟩

private def permEquivSymbol {M : Type*} {k : ℕ}
    (σ : Equiv.Perm M) : Equiv.Perm (CombinatorialSymbol M k) where
  toFun := permActSymbol σ
  invFun := permActSymbol σ⁻¹
  left_inv x := Subtype.ext <| Finset.ext fun m ↦ by
    simp only [permActSymbol, Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨?_, fun hm ↦ ⟨σ m, ⟨m, hm, rfl⟩, σ.symm_apply_apply m⟩⟩
    rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
    simpa using ha
  right_inv x := Subtype.ext <| Finset.ext fun m ↦ by
    simp only [permActSymbol, Finset.mem_map, Equiv.coe_toEmbedding]
    refine ⟨?_, fun hm ↦ ⟨σ⁻¹ m, ⟨m, hm, rfl⟩, σ.apply_symm_apply m⟩⟩
    rintro ⟨b, ⟨a, ha, rfl⟩, rfl⟩
    simpa using ha

private def permActSeq {M : Type*} {R : ℕ} (σ : Equiv.Perm M) (y : ReadSequence M R) :
    ReadSequence M R :=
  fun i ↦ σ (y i)

private lemma matchCount_permAct {M : Type*} [DecidableEq M] {k R : ℕ}
    (σ : Equiv.Perm M) (x : CombinatorialSymbol M k) (y : ReadSequence M R) :
    matchCount (permActSymbol σ x) (permActSeq σ y) = matchCount x y := by
  simp only [matchCount_def, permActSymbol, permActSeq, Finset.mem_map, Equiv.coe_toEmbedding,
    Equiv.apply_eq_iff_eq, exists_eq_right]

private lemma exists_perm_map_symbol {M : Type*} {k : ℕ}
    (x₁ x₂ : CombinatorialSymbol M k) :
    ∃ τ : Equiv.Perm M, permActSymbol τ x₁ = x₂ := by
  classical
  let U : Finset M := x₁.1 ∪ x₂.1
  let S₁ : Finset U := (Finset.univ : Finset U).filter fun u : U ↦ u.1 ∈ x₁.1
  let S₂ : Finset U := (Finset.univ : Finset U).filter fun u : U ↦ u.1 ∈ x₂.1
  have hS₁ : #S₁ = k := by
    rw [← x₁.2]
    refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ (Finset.mem_filter.1 hu).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun m hm ↦ ?_)
    exact ⟨⟨m, Finset.mem_union_left _ hm⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ (⟨m, _⟩ : U), hm⟩, rfl⟩
  have hS₂ : #S₂ = k := by
    rw [← x₂.2]
    refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ (Finset.mem_filter.1 hu).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun m hm ↦ ?_)
    exact ⟨⟨m, Finset.mem_union_right _ hm⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ (⟨m, _⟩ : U), hm⟩, rfl⟩
  have hcard : #S₁ = #S₂ := hS₁.trans hS₂.symm
  have hcardc : #((Finset.univ : Finset U) \ S₁) = #((Finset.univ : Finset U) \ S₂) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₁),
      Finset.card_sdiff_of_subset (Finset.subset_univ S₂), hcard]
  let e₁ : S₁ ≃ S₂ := Finset.equivOfCardEq hcard
  let e₂ : {u : U // u ∉ S₁} ≃ {u : U // u ∉ S₂} :=
    (Equiv.subtypeEquivRight (fun u ↦ by simp)).symm.trans
      ((Finset.equivOfCardEq hcardc).trans (Equiv.subtypeEquivRight (fun u ↦ by simp)))
  let eU : Equiv.Perm U :=
    (Equiv.sumCompl (fun u : U ↦ u ∈ S₁)).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (fun u : U ↦ u ∈ S₂)))
  let τ : Equiv.Perm M := eU.extendDomain (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)
  refine ⟨τ, Subtype.ext <| Finset.ext fun m ↦ ?_⟩
  simp only [permActSymbol, Finset.mem_map, Equiv.coe_toEmbedding]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, rfl⟩
    have haU : a ∈ U := Finset.mem_union_left _ ha
    have haS : (⟨a, haU⟩ : U) ∈ S₁ :=
      Finset.mem_filter.2 ⟨Finset.mem_univ (⟨a, haU⟩ : U), ha⟩
    have hτa : τ a = (eU ⟨a, haU⟩).1 :=
      Equiv.Perm.extendDomain_apply_image eU _ ⟨a, haU⟩
    have heUa : eU ⟨a, haU⟩ = (e₁ ⟨⟨a, haU⟩, haS⟩).1 := by simp [eU, haS]
    rw [hτa, heUa]
    exact (Finset.mem_filter.1 (e₁ ⟨⟨a, haU⟩, haS⟩).2).2
  · intro hm
    have hmU : m ∈ U := Finset.mem_union_right _ hm
    have hmS : (⟨m, hmU⟩ : U) ∈ S₂ :=
      Finset.mem_filter.2 ⟨Finset.mem_univ (⟨m, hmU⟩ : U), hm⟩
    let b := e₁.symm ⟨⟨m, hmU⟩, hmS⟩
    have hb1 : b.1.1 ∈ x₁.1 := (Finset.mem_filter.1 b.2).2
    refine ⟨b.1.1, hb1, ?_⟩
    have hτb : τ b.1.1 = (eU b.1).1 :=
      Equiv.Perm.extendDomain_apply_image eU _ b.1
    have heUb : eU b.1 = (e₁ b).1 := by simp [eU, b.2]
    rw [hτb, heUb]
    simp [b]

/-- **Symmetry of `CC(n, k, R, ρ)` (`\label{sse:interference_capacity}`, line 563)**:
cross-block interference preserves the permutation symmetry of the Coupon Collector Channel
under the natural action of `Equiv.Perm M` on `ReadSequence M R`. -/
theorem isSymmetricChannel_ccInterferenceChannel (M : Type*) [Fintype M] [DecidableEq M] {k : ℕ}
    (R : ℕ) (hk : 0 < k) (hkn : k ≤ Fintype.card M) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    IsSymmetricChannel (ccInterferenceChannel M (R := R) hk hkn ρ hρ0 hρ1) := by
  classical
  let orb : ReadSequence M R → Finset (ReadSequence M R) := fun y ↦
    Finset.univ.image fun σ : Equiv.Perm M ↦ permActSeq σ y
  have horb_mem_self : ∀ y : ReadSequence M R, y ∈ orb y := fun y ↦
    Finset.mem_image.2 ⟨1, Finset.mem_univ 1, funext fun _ ↦ rfl⟩
  have horb_mem_iff : ∀ y₁ y₂ : ReadSequence M R,
      y₂ ∈ orb y₁ ↔ ∃ σ : Equiv.Perm M, permActSeq σ y₁ = y₂ := fun y₁ y₂ ↦ by
    simp [orb]
  have horb_eq_of_mem : ∀ {y₁ y₂ : ReadSequence M R}, y₂ ∈ orb y₁ → orb y₂ = orb y₁ := by
    intro y₁ y₂ hy₂
    obtain ⟨σ, rfl⟩ := (horb_mem_iff y₁ y₂).1 hy₂
    ext z
    simp only [horb_mem_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨τ, rfl⟩
      refine ⟨τ * σ, funext fun i ↦ ?_⟩
      simp [permActSeq]
    · rintro ⟨τ, rfl⟩
      refine ⟨τ * σ⁻¹, funext fun i ↦ ?_⟩
      simp [permActSeq]
  let P : Finset (Finset (ReadSequence M R)) := Finset.univ.image orb
  refine ⟨P, fun B hB ↦ ?_, ?_, fun y ↦ ?_, fun B hB ↦ ?_⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hB
    exact ⟨y, horb_mem_self y⟩
  · refine Finset.supIndep_iff_pairwiseDisjoint.1 ?_
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨y₁, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₁)
    obtain ⟨y₂, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₂)
    refine Finset.disjoint_left.2 fun z hz₁ hz₂ ↦ hne ?_
    rw [← horb_eq_of_mem hz₁, ← horb_eq_of_mem hz₂]
  · exact ⟨orb y, Finset.mem_image_of_mem _ (Finset.mem_univ y), horb_mem_self y⟩
  · obtain ⟨y₀, -, rfl⟩ := Finset.mem_image.1 hB
    refine ⟨fun x₁ x₂ ↦ ?_, fun y₁ y₂ ↦ ?_⟩
    · obtain ⟨τ, hτ⟩ := exists_perm_map_symbol x₂ x₁
      let fB : orb y₀ → orb y₀ := fun y ↦
        ⟨permActSeq τ⁻¹ y.1, by
          obtain ⟨σ, hσ⟩ := (horb_mem_iff y₀ y.1).1 y.2
          rw [horb_mem_iff]
          refine ⟨τ⁻¹ * σ, funext fun i ↦ ?_⟩
          simp [permActSeq, ← hσ]⟩
      let gB : orb y₀ → orb y₀ := fun y ↦
        ⟨permActSeq τ y.1, by
          obtain ⟨σ, hσ⟩ := (horb_mem_iff y₀ y.1).1 y.2
          rw [horb_mem_iff]
          refine ⟨τ * σ, funext fun i ↦ ?_⟩
          simp [permActSeq, ← hσ]⟩
      let σB : Equiv.Perm (orb y₀) :=
        { toFun := fB
          invFun := gB
          left_inv := fun y ↦ Subtype.ext (funext fun i ↦ by simp [fB, gB, permActSeq])
          right_inv := fun y ↦ Subtype.ext (funext fun i ↦ by simp [fB, gB, permActSeq]) }
      refine ⟨σB, fun y ↦ ?_⟩
      simp only [ccInterferenceChannel_apply]
      congr 2
      have hmc : matchCount x₂ (σB y).1 = matchCount x₁ y.1 := by
        calc matchCount x₂ (permActSeq τ⁻¹ y.1)
            = matchCount (permActSymbol τ x₂) (permActSeq τ (permActSeq τ⁻¹ y.1)) :=
              (matchCount_permAct τ x₂ (permActSeq τ⁻¹ y.1)).symm
          _ = matchCount x₁ y.1 := by
              have hy_id : permActSeq τ (permActSeq τ⁻¹ y.1) = y.1 :=
                funext fun i ↦ τ.apply_symm_apply (y.1 i)
              rw [hτ, hy_id]
      rw [hmc]
    · obtain ⟨σ₁, hσ₁⟩ := (horb_mem_iff y₀ y₁.1).1 y₁.2
      obtain ⟨σ₂, hσ₂⟩ := (horb_mem_iff y₀ y₂.1).1 y₂.2
      let σ : Equiv.Perm M := σ₂ * σ₁⁻¹
      refine ⟨permEquivSymbol σ, fun x ↦ ?_⟩
      simp only [ccInterferenceChannel_apply]
      congr 2
      have hy₂_eq : y₂.1 = permActSeq σ y₁.1 := by
        funext i
        have h1 : σ₁ (y₀ i) = y₁.1 i := congrFun hσ₁ i
        have h2 : σ₂ (y₀ i) = y₂.1 i := congrFun hσ₂ i
        change y₂.1 i = σ₂ (σ₁⁻¹ (y₁.1 i))
        rw [← h1]
        simp [h2]
      change matchCount x y₁.1 = matchCount (permActSymbol σ x) y₂.1
      rw [hy₂_eq, matchCount_permAct]

/-- Capacity of `CC(n, k, R, ρ)` is achieved by the uniform input distribution
`PMF.uniformFintype (CombinatorialSymbol M k)`. -/
theorem infoCapacity_ccInterferenceChannel (M : Type*) [Fintype M] [DecidableEq M] {k : ℕ} (R : ℕ)
    (hk : 0 < k) (hkn : k ≤ Fintype.card M) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    infoCapacity (ccInterferenceChannel M (R := R) hk hkn ρ hρ0 hρ1) =
      channelMutualInfo
        (@PMF.uniformFintype (CombinatorialSymbol M k) _ (nonempty_combinatorialSymbol M hkn))
        (ccInterferenceChannel M (R := R) hk hkn ρ hρ0 hρ1) := by
  have : Nonempty (CombinatorialSymbol M k) := nonempty_combinatorialSymbol M hkn
  exact (isSymmetricChannel_ccInterferenceChannel M R hk hkn ρ hρ0
    hρ1).infoCapacity_eq_channelMutualInfo_uniformFintype

/-- Posterior probability `P(x | y) = P(y | x) / ∑ x', P(y | x')` under uniform input
distribution. -/
noncomputable def posteriorProb {M : Type*} [Fintype M] [DecidableEq M] {k R : ℕ}
    (ρ : ℝ) (x : CombinatorialSymbol M k) (y : ReadSequence M R) : ℝ :=
  ccInterferenceLikelihood (Fintype.card M) k R ρ (matchCount x y) /
    ∑ x' : CombinatorialSymbol M k,
      ccInterferenceLikelihood (Fintype.card M) k R ρ (matchCount x' y)

/-- Definitional unfolding of `posteriorProb`. -/
lemma posteriorProb_def {M : Type*} [Fintype M] [DecidableEq M] {k R : ℕ}
    (ρ : ℝ) (x : CombinatorialSymbol M k) (y : ReadSequence M R) :
    posteriorProb ρ x y =
      ccInterferenceLikelihood (Fintype.card M) k R ρ (matchCount x y) /
        ∑ x' : CombinatorialSymbol M k,
          ccInterferenceLikelihood (Fintype.card M) k R ρ (matchCount x' y) :=
  rfl

/-- Conditional entropy `H(X | Y = y) = - ∑ x ∈ X, P(x | y) log₂ P(x | y)` given a received
sequence `y`. -/
noncomputable def condEntropyGivenOutput {M : Type*} [Fintype M] [DecidableEq M] (k : ℕ) {R : ℕ}
    (ρ : ℝ) (y : ReadSequence M R) : ℝ :=
  -∑ x : CombinatorialSymbol M k, posteriorProb ρ x y * Real.logb 2 (posteriorProb ρ x y)

/-- Definitional unfolding of `condEntropyGivenOutput`. -/
lemma condEntropyGivenOutput_def {M : Type*} [Fintype M] [DecidableEq M] (k : ℕ) {R : ℕ}
    (ρ : ℝ) (y : ReadSequence M R) :
    condEntropyGivenOutput k ρ y =
      -∑ x : CombinatorialSymbol M k,
        posteriorProb ρ x y * Real.logb 2 (posteriorProb ρ x y) :=
  rfl

/-- Expectation identity:
under uniform input distribution, `I(X; Y) = log₂ binom(n, k) - E_Y[H(X | Y = y)]`. -/
theorem channelMutualInfo_uniformFintype_ccInterferenceChannel (M : Type*) [Fintype M]
    [DecidableEq M] {k : ℕ} (R : ℕ) (hk : 0 < k) (hkn : k ≤ Fintype.card M)
    (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    channelMutualInfo
      (@PMF.uniformFintype (CombinatorialSymbol M k) _ (nonempty_combinatorialSymbol M hkn))
      (ccInterferenceChannel M (R := R) hk hkn ρ hρ0 hρ1) =
      Real.logb 2 ((Fintype.card M).choose k) -
        ∑ y : ReadSequence M R,
          (channelOutputPMF
            (@PMF.uniformFintype (CombinatorialSymbol M k) _ (nonempty_combinatorialSymbol M hkn))
            (ccInterferenceChannel M (R := R) hk hkn ρ hρ0 hρ1) y).toReal *
            condEntropyGivenOutput k ρ y := by
  have : Nonempty (CombinatorialSymbol M k) := nonempty_combinatorialSymbol M hkn
  set X := CombinatorialSymbol M k
  set W := ccInterferenceChannel M (R := R) hk hkn ρ hρ0 hρ1
  set u := PMF.uniformFintype X
  have hcardX : (Fintype.card X : ℝ) = ((Fintype.card M).choose k : ℝ) := by
    exact_mod_cast card_combinatorialSymbol M k
  have hcardX_pos : (0 : ℝ) < ((Fintype.card M).choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  have hu_apply : ∀ x : X, (u x).toReal = 1 / ((Fintype.card M).choose k : ℝ) := fun x ↦ by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcardX, one_div]
  have hq_apply : ∀ y : ReadSequence M R,
      (channelOutputPMF u W y).toReal =
        (1 / ((Fintype.card M).choose k : ℝ)) *
          ∑ x' : X, ccInterferenceLikelihood (Fintype.card M) k R ρ (matchCount x' y) := fun y ↦ by
    rw [toReal_channelOutputPMF_apply]
    simp_rw [W, hu_apply, toReal_ccInterferenceChannel_apply, ← Finset.mul_sum]
  rw [channelMutualInfo_eq_sum, Finset.sum_comm]
  have hy_term : ∀ y : ReadSequence M R,
      (∑ x : X, (u x).toReal * (W x y).toReal *
        Real.logb 2 ((W x y).toReal / (channelOutputPMF u W y).toReal)) =
        (channelOutputPMF u W y).toReal *
          (Real.logb 2 ((Fintype.card M).choose k) - condEntropyGivenOutput k ρ y) := fun y ↦ by
    set S : ℝ :=
      ∑ x' : X, ccInterferenceLikelihood (Fintype.card M) k R ρ (matchCount x' y)
    have hL_nn : ∀ x : X,
        0 ≤ ccInterferenceLikelihood (Fintype.card M) k R ρ (matchCount x y) := fun x ↦
      mul_nonneg (pow_nonneg (piIn_nonneg _ _ hρ0 hρ1) _) (pow_nonneg (piOut_nonneg _ hρ0) _)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun x' _ ↦ hL_nn x'
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · have hL0 : ∀ x : X,
          ccInterferenceLikelihood (Fintype.card M) k R ρ (matchCount x y) = 0 := fun x ↦
        le_antisymm (hS0 ▸ Finset.single_le_sum (fun x' _ ↦ hL_nn x') (Finset.mem_univ x))
          (hL_nn x)
      have hq0 : (channelOutputPMF u W y).toReal = 0 := by
        dsimp only [S] at hS0
        rw [hq_apply, ← hS0, mul_zero]
      simp [W, hL0, hq0]
    · have hterm_x : ∀ x : X,
          (u x).toReal * (W x y).toReal *
            Real.logb 2 ((W x y).toReal / (channelOutputPMF u W y).toReal) =
            (channelOutputPMF u W y).toReal *
              (posteriorProb ρ x y * Real.logb 2 ((Fintype.card M).choose k) +
                posteriorProb ρ x y * Real.logb 2 (posteriorProb ρ x y)) := fun x ↦ by
        dsimp only [W]
        rw [hu_apply, toReal_ccInterferenceChannel_apply, hq_apply, posteriorProb_def]
        set L : ℝ := ccInterferenceLikelihood (Fintype.card M) k R ρ (matchCount x y)
        rcases eq_or_lt_of_le (hL_nn x) with hL0 | hL_pos
        · dsimp only [L] at hL0 ⊢
          simp [← hL0]
        · have hdiv :
              L / ((1 / ((Fintype.card M).choose k : ℝ)) * S) =
                ((Fintype.card M).choose k : ℝ) * (L / S) := by
            field_simp [hcardX_pos.ne', hS_pos.ne']
          rw [hdiv, Real.logb_mul hcardX_pos.ne' (div_pos hL_pos hS_pos).ne']
          have hpref :
              (1 / ((Fintype.card M).choose k : ℝ)) * L =
                ((1 / ((Fintype.card M).choose k : ℝ)) * S) * (L / S) := by
            field_simp [hcardX_pos.ne', hS_pos.ne']
          rw [hpref]
          ring
      simp_rw [hterm_x, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hsum_post : ∑ x : X, posteriorProb ρ x y = 1 := by
        simp_rw [posteriorProb_def, ← Finset.sum_div]
        exact div_self hS_pos.ne'
      rw [hsum_post, one_mul, condEntropyGivenOutput_def]
      ring
  rw [Finset.sum_congr rfl fun y _ ↦ hy_term y]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hsum_q : ∑ y : ReadSequence M R, (channelOutputPMF u W y).toReal = 1 :=
    PMF.sum_toReal_eq_one (channelOutputPMF u W)
  rw [hsum_q, one_mul]

/-- Hard-decision threshold-erasure capacity bound:
`C_NBEC(n, k, t) = log₂ binom(n, k) * (1 - ε_t)`. -/
noncomputable def nbecThresholdCapacity (n k : ℕ) (ε_t : ℝ) : ℝ :=
  Real.logb 2 (n.choose k) * (1 - ε_t)

/-- Definitional unfolding of `nbecThresholdCapacity`. -/
lemma nbecThresholdCapacity_def (n k : ℕ) (ε_t : ℝ) :
    nbecThresholdCapacity n k ε_t = Real.logb 2 (n.choose k) * (1 - ε_t) :=
  rfl

end InterferenceChannel

section ReadWriteCostTradeoff

/-- Total DNA storage cost per information bit:
`P(R) = p_w * (1 / C(R)) + p_r * (R / C(R))`, where `p_w` is the writing cost per cycle,
`p_r` is the reading cost per read, and `C(R)` is the achievable information density in bits per
cycle. -/
noncomputable def totalStorageCost (p_w p_r : ℝ) (C : ℝ → ℝ) (R : ℝ) : ℝ :=
  p_w * (1 / C R) + p_r * (R / C R)

/-- Definitional unfolding of `totalStorageCost`. -/
lemma totalStorageCost_def (p_w p_r : ℝ) (C : ℝ → ℝ) (R : ℝ) :
    totalStorageCost p_w p_r C R = p_w * (1 / C R) + p_r * (R / C R) :=
  rfl

/-- Equivalence `P(R) = p_r * ((λ + R) / C(R))` in terms of the
read-write cost ratio `λ = p_w / p_r` when `p_r ≠ 0`. -/
theorem totalStorageCost_eq_ratio {p_w p_r : ℝ} (hp_r : p_r ≠ 0) (C : ℝ → ℝ) (R : ℝ) :
    totalStorageCost p_w p_r C R = p_r * ((p_w / p_r + R) / C R) := by
  rw [totalStorageCost_def]
  field_simp [hp_r]

/-- Derivative of `totalStorageCost p_w p_r C`:
when `C` has derivative `C'` at `R` with `C R ≠ 0` and `p_r ≠ 0`, `P` has derivative
`p_r * ((C R - (λ + R) * C') / (C R) ^ 2)` where `λ = p_w / p_r`. -/
theorem hasDerivAt_totalStorageCost {p_w p_r : ℝ} (hp_r : p_r ≠ 0) {C : ℝ → ℝ} {C' R : ℝ}
    (hC : HasDerivAt C C' R) (hCR : C R ≠ 0) :
    HasDerivAt (totalStorageCost p_w p_r C)
      (p_r * ((C R - (p_w / p_r + R) * C') / (C R) ^ 2)) R := by
  have hnum : HasDerivAt (fun r ↦ p_w + p_r * r) p_r R := by
    simpa using ((hasDerivAt_id R).const_mul p_r).const_add p_w
  have hquot : HasDerivAt (fun r ↦ (p_w + p_r * r) / C r)
      ((p_r * C R - (p_w + p_r * R) * C') / (C R) ^ 2) R :=
    hnum.div hC hCR
  have heq : totalStorageCost p_w p_r C = fun r ↦ (p_w + p_r * r) / C r := by
    funext r
    rw [totalStorageCost_def]
    ring
  have hval : (p_r * C R - (p_w + p_r * R) * C') / (C R) ^ 2 =
      p_r * ((C R - (p_w / p_r + R) * C') / (C R) ^ 2) := by
    field_simp [hp_r]
  rw [heq, ← hval]
  exact hquot

/-- First-order stationarity equivalence:
for `p_r ≠ 0` and `C R_opt ≠ 0`, the derivative of `P(R)` vanishes at `R_opt` if and only if
`C(R_opt) = (λ + R_opt) * C'(R_opt)` with `λ = p_w / p_r`. -/
theorem rwCost_firstOrder_iff {p_w p_r C_val C' R_opt : ℝ}
    (hp_r : p_r ≠ 0) (hC : C_val ≠ 0) :
    p_r * ((C_val - (p_w / p_r + R_opt) * C') / C_val ^ 2) = 0 ↔
      C_val = (p_w / p_r + R_opt) * C' := by
  have hsq : C_val ^ 2 ≠ 0 := pow_ne_zero 2 hC
  rw [mul_eq_zero, or_iff_right hp_r, div_eq_zero_iff, or_iff_left hsq, sub_eq_zero]

/-- **Read-Write Cost Trade-Off Optimality**:
at any interior local extremum `R_opt` of `totalStorageCost p_w p_r C` where `C` is differentiable
with `C R_opt ≠ 0` and `p_r ≠ 0`, the optimal coverage `R_opt` satisfies
`C(R_opt) = (λ + R_opt) * C'(R_opt)` with `λ = p_w / p_r`. -/
theorem rwCost_optimality_of_isLocalExtr {p_w p_r : ℝ} (hp_r : p_r ≠ 0) {C : ℝ → ℝ} {C' R_opt : ℝ}
    (hC : HasDerivAt C C' R_opt) (hCR : C R_opt ≠ 0)
    (hextr : IsLocalExtr (totalStorageCost p_w p_r C) R_opt) :
    C R_opt = (p_w / p_r + R_opt) * C' := by
  have hderiv0 := hextr.hasDerivAt_eq_zero (hasDerivAt_totalStorageCost hp_r hC hCR)
  exact (rwCost_firstOrder_iff hp_r hCR).1 hderiv0

/-- Graphical tangent ray `L(R) = (λ + R) * C'` crossing the horizontal
axis at `R = -λ` with slope `C'`. -/
def rwCostTangentLine (lam C' R : ℝ) : ℝ :=
  (lam + R) * C'

/-- Definitional unfolding of `rwCostTangentLine`. -/
lemma rwCostTangentLine_def (lam C' R : ℝ) :
    rwCostTangentLine lam C' R = (lam + R) * C' :=
  rfl

/-- `rwCostTangentLine lam C'` crosses the horizontal axis at `R = -lam`. -/
@[simp, grind =]
theorem rwCostTangentLine_neg_left (lam C' : ℝ) :
    rwCostTangentLine lam C' (-lam) = 0 := by
  simp [rwCostTangentLine_def]

/-- `rwCostTangentLine lam C'` meets `(R_opt, C_val)` if and only if
`C_val = (lam + R_opt) * C'`. -/
theorem rwCostTangentLine_eq_iff (lam C' R_opt C_val : ℝ) :
    rwCostTangentLine lam C' R_opt = C_val ↔ C_val = (lam + R_opt) * C' := by
  rw [rwCostTangentLine_def, eq_comm]

/-- `rwCostTangentLine lam C'` has constant derivative `C'` everywhere. -/
theorem hasDerivAt_rwCostTangentLine (lam C' R : ℝ) :
    HasDerivAt (rwCostTangentLine lam C') C' R := by
  change HasDerivAt (fun r ↦ (lam + r) * C') C' R
  simpa using ((hasDerivAt_id R).const_add lam).mul_const C'

end ReadWriteCostTradeoff

end Papers.arxiv_2406_04141

end
