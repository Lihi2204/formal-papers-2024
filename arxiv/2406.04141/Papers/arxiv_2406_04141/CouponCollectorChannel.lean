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

public import PaperLib.Combinatorics.Enumerative.Twelvefold
public import Papers.arxiv_2406_04141.SymmetricChannel

import PaperLib.InformationTheory.Entropy.Shannon
import Mathlib.Data.Nat.Choose.Basic
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Interference-Free Coupon Collector Channel, Capacity Formula, and Erasure Counterpart

Formalizes Section 3, Section 3.1, and
Section 3.2 of Sokolovskii et al.:
- Combinatorial symbols $\mathcal{X} = \{ \mathbf{x} \subset \mathcal{M} \mid |\mathbf{x}| = k \}$
  and compatible $R$-read sequences $\mathcal{Y}(\mathbf{x})$ partitioned by unique motif count
  $\ell \in \{1, \dots, \min(k, R)\}$.
- Lemma 1:
  $|\mathcal{Y}_\ell(\mathbf{x})| = \binom{k}{\ell} \genfrac{\{}{\}}{0pt}{}{R}{\ell} \ell!$.
- Theorem 1: exact capacity formula
  $\mathcal{C}_{\mathsf{CC}}(n, k, R) = \log_2 \binom{n}{k} - k^{-R} \sum_{\ell=1}^{\min(k, R)}
  \binom{k}{\ell} \genfrac{\{}{\}}{0pt}{}{R}{\ell} \ell! \log_2 \binom{n - \ell}{k - \ell}$,
  achieved by the uniform input distribution via symmetry of $\mathsf{CC}(n, k, R)$.
- Non-binary erasure counterpart $\mathsf{NBEC}(n, k, R)$ and strict dominance
  $\mathcal{C}_{\mathsf{NBEC}}(n, k, R) < \mathcal{C}_{\mathsf{CC}}(n, k, R)$ for $2 \le k < n$,
  $1 \le R$.

## Main declarations

- `Papers.arxiv_2406_04141.CombinatorialSymbol`, `Papers.arxiv_2406_04141.ReadSequence`,
  `Papers.arxiv_2406_04141.Compatible`, `Papers.arxiv_2406_04141.uniqueMotifs`,
  `Papers.arxiv_2406_04141.uniqueMotifCount`, `Papers.arxiv_2406_04141.ValidOutput`.
- `Papers.arxiv_2406_04141.ccChannel`,
  `Papers.arxiv_2406_04141.compatibleOutputsWithUniqueCount`,
  `Papers.arxiv_2406_04141.card_compatibleOutputsWithUniqueCount` (Lemma 1).
- `Papers.arxiv_2406_04141.ccCapacityFormula`,
  `Papers.arxiv_2406_04141.stirlingSecond_eq_alternating_sum_div_factorial`,
  `Papers.arxiv_2406_04141.isSymmetricChannel_ccChannel`,
  `Papers.arxiv_2406_04141.infoCapacity_ccChannel` (Theorem 1).
- `Papers.arxiv_2406_04141.couponCollectorCDF`, `Papers.arxiv_2406_04141.nbecErasureProb`,
  `Papers.arxiv_2406_04141.nbecChannel`, `Papers.arxiv_2406_04141.nbecCapacityFormula`,
  `Papers.arxiv_2406_04141.infoCapacity_nbecChannel`,
  `Papers.arxiv_2406_04141.nbecCapacityFormula_lt_ccCapacityFormula`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open Finset InformationTheory

namespace Papers.arxiv_2406_04141

section ChannelDefinitions

/-- A combinatorial symbol of size `k` over a motif library `M` is a `k`-element subset
`x ⊆ M`. -/
abbrev CombinatorialSymbol (M : Type*) (k : ℕ) : Type _ :=
  {x : Finset M // x.card = k}

/-- A received sequence of `R` reads from motif library `M`. -/
abbrev ReadSequence (M : Type*) (R : ℕ) : Type _ :=
  Fin R → M

/-- A combinatorial symbol `x` and a received sequence `y` are **compatible** if every read
`y i` belongs to `x`. -/
def Compatible {M : Type*} {k R : ℕ}
    (x : CombinatorialSymbol M k) (y : ReadSequence M R) : Prop :=
  ∀ i : Fin R, y i ∈ x.1

/-- Definitional unfolding of `Compatible`. -/
lemma compatible_def {M : Type*} {k R : ℕ}
    (x : CombinatorialSymbol M k) (y : ReadSequence M R) :
    Compatible x y = ∀ i : Fin R, y i ∈ x.1 :=
  rfl

instance instDecidableCompatible {M : Type*} [DecidableEq M] {k R : ℕ}
    (x : CombinatorialSymbol M k) (y : ReadSequence M R) :
    Decidable (Compatible x y) :=
  Fintype.decidableForallFintype

/-- The `Finset` of distinct motifs appearing in a received sequence `y : ReadSequence M R`. -/
def uniqueMotifs {M : Type*} [DecidableEq M] {R : ℕ} (y : ReadSequence M R) : Finset M :=
  Finset.univ.image y

/-- Definitional unfolding of `uniqueMotifs`. -/
lemma uniqueMotifs_def {M : Type*} [DecidableEq M] {R : ℕ} (y : ReadSequence M R) :
    uniqueMotifs y = Finset.univ.image y :=
  rfl

/-- The number `ℓ` of distinct motifs appearing in `y : ReadSequence M R`. -/
def uniqueMotifCount {M : Type*} [DecidableEq M] {R : ℕ} (y : ReadSequence M R) : ℕ :=
  (uniqueMotifs y).card

/-- Definitional unfolding of `uniqueMotifCount`. -/
lemma uniqueMotifCount_def {M : Type*} [DecidableEq M] {R : ℕ} (y : ReadSequence M R) :
    uniqueMotifCount y = (uniqueMotifs y).card :=
  rfl

/-- Equivalence `Compatible x y ↔ uniqueMotifs y ⊆ x.1`. -/
@[simp, grind =]
theorem compatible_iff_uniqueMotifs_subset {M : Type*} [DecidableEq M] {k R : ℕ}
    (x : CombinatorialSymbol M k) (y : ReadSequence M R) :
    Compatible x y ↔ uniqueMotifs y ⊆ x.1 := by
  simp [compatible_def, uniqueMotifs_def, Finset.image_subset_iff]

/-- The output alphabet `ValidOutput M k R` of the interference-free channel `CC(n, k, R)`:
all `R`-tuples containing between `1` and `L = min(k, R)` distinct motifs. -/
abbrev ValidOutput (M : Type*) [DecidableEq M] (k R : ℕ) : Type _ :=
  {y : ReadSequence M R // 1 ≤ uniqueMotifCount y ∧ uniqueMotifCount y ≤ min k R}

/-- Cardinality of the input symbol alphabet `CombinatorialSymbol M k` is `binom(n, k)`. -/
theorem card_combinatorialSymbol (M : Type*) [Fintype M] (k : ℕ) :
    Fintype.card (CombinatorialSymbol M k) = (Fintype.card M).choose k := by
  classical
  rw [Fintype.card_subtype]
  have hfilter : Finset.univ.filter (fun x : Finset M ↦ x.card = k) =
      (Finset.univ : Finset M).powersetCard k := by
    ext x
    simp [Finset.mem_powersetCard]
  rw [hfilter, Finset.card_powersetCard, Finset.card_univ]

/-- Nonemptiness of `CombinatorialSymbol M k` whenever `k ≤ Fintype.card M`. -/
theorem nonempty_combinatorialSymbol (M : Type*) [Fintype M] {k : ℕ}
    (hkn : k ≤ Fintype.card M) : Nonempty (CombinatorialSymbol M k) := by
  rw [← Fintype.card_pos_iff, card_combinatorialSymbol]
  exact Nat.choose_pos hkn

/-- Every sequence `y` compatible with `x : CombinatorialSymbol M k` for `0 < R` satisfies
`1 ≤ uniqueMotifCount y ≤ min k R`. -/
theorem compatible_mem_validOutput {M : Type*} [DecidableEq M] {k R : ℕ} (hR : 0 < R)
    {x : CombinatorialSymbol M k} {y : ReadSequence M R} (hxy : Compatible x y) :
    1 ≤ uniqueMotifCount y ∧ uniqueMotifCount y ≤ min k R := by
  refine ⟨?_, le_min ?_ ?_⟩
  · rw [uniqueMotifCount_def, uniqueMotifs_def]
    exact Finset.card_pos.2 ⟨y ⟨0, hR⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  · rw [uniqueMotifCount_def, ← x.2]
    exact Finset.card_le_card ((compatible_iff_uniqueMotifs_subset x y).1 hxy)
  · rw [uniqueMotifCount_def, uniqueMotifs_def]
    exact Finset.card_image_le.trans (by simp)

/-- Nonemptiness of `ValidOutput M k R` whenever `0 < k`, `k ≤ Fintype.card M`, and `0 < R`. -/
theorem nonempty_validOutput (M : Type*) [Fintype M] [DecidableEq M] {k R : ℕ}
    (hk : 0 < k) (hkn : k ≤ Fintype.card M) (hR : 0 < R) :
    Nonempty (ValidOutput M k R) := by
  obtain ⟨x⟩ := nonempty_combinatorialSymbol M hkn
  obtain ⟨m, hm⟩ := Finset.card_pos.1 (x.2.symm ▸ hk)
  let y : ReadSequence M R := fun _ ↦ m
  exact ⟨⟨y, compatible_mem_validOutput hR fun _ ↦ hm⟩⟩

end ChannelDefinitions

section PartitionSizeLemma

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- The subset `Y_ℓ(x) ⊆ ValidOutput M k R` of outputs compatible with `x` that contain exactly `ℓ`
unique motifs. -/
def compatibleOutputsWithUniqueCount {k : ℕ} (R : ℕ) (x : CombinatorialSymbol M k) (ℓ : ℕ) :
    Finset (ValidOutput M k R) :=
  Finset.univ.filter fun y ↦ Compatible x y.1 ∧ uniqueMotifCount y.1 = ℓ

/-- Definitional unfolding of `compatibleOutputsWithUniqueCount`. -/
lemma compatibleOutputsWithUniqueCount_def {k : ℕ} (R : ℕ) (x : CombinatorialSymbol M k) (ℓ : ℕ) :
    compatibleOutputsWithUniqueCount R x ℓ =
      Finset.univ.filter fun y ↦ Compatible x y.1 ∧ uniqueMotifCount y.1 = ℓ :=
  rfl

/-- **Lemma 1**:
For any combinatorial symbol `x` of size `k` and `0 < R`, the number of compatible received
sequences containing `ℓ` unique motifs equals `binom(k, ℓ) * stirlingSecond R ℓ * ℓ!`. -/
theorem card_compatibleOutputsWithUniqueCount {k R : ℕ} (hR : 0 < R)
    (x : CombinatorialSymbol M k) (ℓ : ℕ) :
    #(compatibleOutputsWithUniqueCount R x ℓ) =
      k.choose ℓ * R.stirlingSecond ℓ * ℓ.factorial := by
  let SType := {S : Finset x.1 // S.card = ℓ}
  let FType (S : SType) := {f : Fin R → S.1 // Function.Surjective f}
  let fwd : (Σ S : SType, FType S) → ValidOutput M k R := fun p ↦
    ⟨fun i ↦ ((p.2.1 i).1 : M), compatible_mem_validOutput (x := x) hR fun i ↦ ((p.2.1 i).1).2⟩
  have hcard_sigma :
      Fintype.card (Σ S : SType, FType S) = k.choose ℓ * R.stirlingSecond ℓ * ℓ.factorial := by
    rw [Fintype.card_sigma]
    have hfib : ∀ S : SType, Fintype.card (FType S) = ℓ.factorial * R.stirlingSecond ℓ := fun S ↦ by
      rw [Fintype.card_surjective, Fintype.card_coe, S.2, Fintype.card_fin]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hSType : Fintype.card SType = k.choose ℓ := by
      rw [Fintype.card_subtype]
      have hfilt : Finset.univ.filter (fun S : Finset x.1 ↦ S.card = ℓ) =
          (Finset.univ : Finset x.1).powersetCard ℓ := by
        ext S
        simp [Finset.mem_powersetCard]
      rw [hfilt, Finset.card_powersetCard, Finset.card_univ, Fintype.card_coe, x.2]
    rw [hSType]
    ring
  rw [← hcard_sigma, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun p _ ↦ fwd p) (fun p _ ↦ ?_) (fun p₁ _ p₂ _ hEq ↦ ?_) (fun y hy ↦ ?_)
  · simp only [compatibleOutputsWithUniqueCount_def, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun i ↦ ((p.2.1 i).1).2, ?_⟩
    rw [uniqueMotifCount_def, uniqueMotifs_def]
    have himg : (Finset.univ.image fun i : Fin R ↦ ((p.2.1 i).1 : M)) =
        p.1.1.map ⟨fun u : x.1 ↦ (u.1 : M), Subtype.val_injective⟩ := by
      ext m
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, rfl⟩
        exact ⟨p.2.1 i, (p.2.1 i).2, rfl⟩
      · rintro ⟨u, huS, rfl⟩
        obtain ⟨i, hi⟩ := p.2.2 ⟨u, huS⟩
        exact ⟨i, congrArg (fun v : p.1.1 ↦ (v.1 : M)) hi⟩
    rw [himg, Finset.card_map, p.1.2]
  · have hfun : ∀ i : Fin R, ((p₁.2.1 i).1 : M) = ((p₂.2.1 i).1 : M) := fun i ↦
      congrFun (congrArg Subtype.val hEq) i
    have hS : p₁.1 = p₂.1 := Subtype.ext <| Finset.ext fun u ↦ by
      refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
      · obtain ⟨i, hi⟩ := p₁.2.2 ⟨u, hu⟩
        have hval : ((p₂.2.1 i).1 : M) = u.1 :=
          (hfun i).symm.trans (congrArg (fun v : p₁.1.1 ↦ (v.1 : M)) hi)
        have : (p₂.2.1 i).1 = u := Subtype.ext hval
        rw [← this]
        exact (p₂.2.1 i).2
      · obtain ⟨i, hi⟩ := p₂.2.2 ⟨u, hu⟩
        have hval : ((p₁.2.1 i).1 : M) = u.1 :=
          (hfun i).trans (congrArg (fun v : p₂.1.1 ↦ (v.1 : M)) hi)
        have : (p₁.2.1 i).1 = u := Subtype.ext hval
        rw [← this]
        exact (p₁.2.1 i).2
    rcases p₁ with ⟨S₁, f₁⟩
    rcases p₂ with ⟨S₂, f₂⟩
    dsimp only at hS
    subst hS
    refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun i ↦ ?_)))
    exact Subtype.ext (Subtype.ext (hfun i))
  · simp only [compatibleOutputsWithUniqueCount_def, Finset.mem_filter, Finset.mem_univ,
      true_and] at hy
    obtain ⟨hxy, hcard_y⟩ := hy
    let S_sub : Finset x.1 := Finset.univ.image fun i : Fin R ↦ (⟨y.1 i, hxy i⟩ : x.1)
    have hS_card : S_sub.card = ℓ := by
      have himg : S_sub.map ⟨fun u : x.1 ↦ (u.1 : M), Subtype.val_injective⟩ =
          uniqueMotifs y.1 := by
        ext m
        simp [S_sub, uniqueMotifs_def]
      rw [← Finset.card_map ⟨fun u : x.1 ↦ (u.1 : M), Subtype.val_injective⟩, himg,
        ← uniqueMotifCount_def, hcard_y]
    let S : SType := ⟨S_sub, hS_card⟩
    let f : FType S :=
      ⟨fun i ↦ ⟨⟨y.1 i, hxy i⟩, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩, by
        rintro ⟨u, hu⟩
        obtain ⟨i, -, hi⟩ := Finset.mem_image.1 hu
        exact ⟨i, Subtype.ext hi⟩⟩
    refine ⟨⟨S, f⟩, Finset.mem_univ _, Subtype.ext rfl⟩

/-- The total number of output sequences `y : ValidOutput M k R` compatible with a given symbol
`x : CombinatorialSymbol M k` equals `k ^ R` for `0 < R`. -/
theorem card_compatibleOutputs {k R : ℕ} (hR : 0 < R) (x : CombinatorialSymbol M k) :
    #{y : ValidOutput M k R | Compatible x y.1} = k ^ R := by
  have hbij : #{y : ValidOutput M k R | Compatible x y.1} = Fintype.card (Fin R → x.1) := by
    refine Finset.card_bij (fun y hy i ↦ (⟨y.1 i, (Finset.mem_filter.1 hy).2 i⟩ : x.1))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun y₁ _ y₂ _ hEq ↦ Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun hEq i)))
      (fun g _ ↦ ?_)
    refine ⟨⟨fun i ↦ (g i).1, compatible_mem_validOutput hR fun i ↦ (g i).2⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      exact (g i).2
    · funext i
      rfl
  rw [hbij, Fintype.card_fun, Fintype.card_coe, x.2, Fintype.card_fin]

/-- Summation partition identity:
`∑ ℓ ∈ Icc 1 (min k R), binom(k, ℓ) * stirlingSecond R ℓ * ℓ! = k ^ R` for `0 < R`. -/
theorem sum_Icc_choose_mul_stirlingSecond_mul_factorial (k : ℕ) {R : ℕ} (hR : 0 < R) :
    ∑ ℓ ∈ Finset.Icc 1 (min k R), k.choose ℓ * R.stirlingSecond ℓ * ℓ.factorial = k ^ R := by
  let M₀ := Fin k
  have hk0 : k ≤ Fintype.card M₀ := by simp [M₀]
  obtain ⟨x⟩ := nonempty_combinatorialSymbol M₀ hk0
  have hpart :
      Finset.univ.filter (fun y : ValidOutput M₀ k R ↦ Compatible x y.1) =
        (Finset.Icc 1 (min k R)).biUnion fun ℓ ↦ compatibleOutputsWithUniqueCount R x ℓ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_Icc, compatibleOutputsWithUniqueCount_def]
    refine ⟨fun hxy ↦ ⟨uniqueMotifCount y.1, y.2, hxy, rfl⟩, ?_⟩
    rintro ⟨ℓ, _, hxy, _⟩
    exact hxy
  have hdisj :
      ((Finset.Icc 1 (min k R) : Set ℕ).PairwiseDisjoint
        fun ℓ ↦ compatibleOutputsWithUniqueCount R x ℓ) := by
    intro ℓ₁ _ ℓ₂ _ hne
    refine Finset.disjoint_left.2 fun y hy₁ hy₂ ↦ ?_
    simp only [compatibleOutputsWithUniqueCount_def, Finset.mem_filter, Finset.mem_univ,
      true_and] at hy₁ hy₂
    exact hne (hy₁.2.symm.trans hy₂.2)
  rw [← card_compatibleOutputs hR x, hpart, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun ℓ _ ↦ (card_compatibleOutputsWithUniqueCount hR x ℓ).symm

end PartitionSizeLemma

section NoInterferenceChannelAndCapacity

/-- Row-sum normalization for `ccChannel`. -/
lemma sum_ccChannel_row_eq_one (M : Type*) [Fintype M] [DecidableEq M] {k R : ℕ}
    (hk : 0 < k) (hR : 0 < R) (x : CombinatorialSymbol M k) :
    ∑ y : ValidOutput M k R, (if Compatible x y.1 then ((k : ℝ≥0∞)⁻¹) ^ R else 0) = 1 := by
  rw [← Finset.sum_filter, Finset.sum_const, card_compatibleOutputs hR x, nsmul_eq_mul,
    Nat.cast_pow, ← mul_pow, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 hk.ne')
      (ENNReal.natCast_ne_top k), one_pow]

/-- The interference-free Coupon Collector Channel `CC(n, k, R)` over a
finite motif library `M` of size `n = Fintype.card M`: given a combinatorial symbol
`x : CombinatorialSymbol M k`, each compatible `R`-read sequence `y : ValidOutput M k R` is
received with uniform probability `k⁻¹ ^ R` and incompatible sequences have probability `0`. -/
noncomputable def ccChannel (M : Type*) [Fintype M] [DecidableEq M] {k R : ℕ}
    (hk : 0 < k) (hR : 0 < R) :
    DiscreteChannel (CombinatorialSymbol M k) (ValidOutput M k R) := fun x ↦
  PMF.ofFintype
    (fun y : ValidOutput M k R ↦ if Compatible x y.1 then ((k : ℝ≥0∞)⁻¹) ^ R else 0)
    (sum_ccChannel_row_eq_one M hk hR x)

/-- Definitional unfolding of `ccChannel`. -/
lemma ccChannel_def (M : Type*) [Fintype M] [DecidableEq M] {k R : ℕ}
    (hk : 0 < k) (hR : 0 < R) :
    ccChannel M hk hR = fun x ↦
      PMF.ofFintype
        (fun y : ValidOutput M k R ↦ if Compatible x y.1 then ((k : ℝ≥0∞)⁻¹) ^ R else 0)
        (sum_ccChannel_row_eq_one M hk hR x) :=
  rfl

/-- Pointwise evaluation of `ccChannel`. -/
@[simp, grind =]
theorem ccChannel_apply (M : Type*) [Fintype M] [DecidableEq M] {k R : ℕ}
    (hk : 0 < k) (hR : 0 < R)
    (x : CombinatorialSymbol M k) (y : ValidOutput M k R) :
    ccChannel M hk hR x y = if Compatible x y.1 then ((k : ℝ≥0∞)⁻¹) ^ R else 0 :=
  rfl

/-- Real-valued pointwise transition probability of `ccChannel`. -/
theorem toReal_ccChannel_apply (M : Type*) [Fintype M] [DecidableEq M] {k R : ℕ}
    (hk : 0 < k) (hR : 0 < R)
    (x : CombinatorialSymbol M k) (y : ValidOutput M k R) :
    (ccChannel M hk hR x y).toReal = if Compatible x y.1 then (k : ℝ) ^ (-(R : ℤ)) else 0 := by
  rw [ccChannel_apply]
  split_ifs
  · rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, inv_pow,
      zpow_neg, zpow_natCast]
  · simp

/-- Alternating-sum expression for Stirling numbers of the second kind stated in Theorem 1:
`stirlingSecond R ℓ = (1 / ℓ!) * ∑ i ∈ range (ℓ + 1), (-1)^(ℓ - i) * binom(ℓ, i) * i^R`. -/
theorem stirlingSecond_eq_alternating_sum_div_factorial (R ℓ : ℕ) :
    (R.stirlingSecond ℓ : ℝ) =
      (1 / (ℓ.factorial : ℝ)) *
        ∑ i ∈ Finset.range (ℓ + 1), (-1 : ℝ) ^ (ℓ - i) * (ℓ.choose i : ℝ) * (i : ℝ) ^ R := by
  have hcast :=
    congrArg (Int.cast (R := ℝ)) (Nat.factorial_mul_stirlingSecond_eq_alternating_sum R ℓ)
  simp only [Int.cast_natCast, Nat.cast_mul, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one] at hcast
  have hfac_ne : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ℓ.factorial_ne_zero
  rw [one_div, inv_mul_eq_div, eq_div_iff hfac_ne, mul_comm, hcast]

/-- Closed-form capacity formula for the interference-free Coupon
Collector Channel `CC(n, k, R)`:
`C_CC(n, k, R) = log₂ binom(n, k) - k^(-R) * ∑ ℓ = 1..min(k, R), binom(k, ℓ) * S(R, ℓ) * ℓ! *
log₂ binom(n - ℓ, k - ℓ)`. -/
noncomputable def ccCapacityFormula (n k R : ℕ) : ℝ :=
  Real.logb 2 (n.choose k) -
    (k : ℝ) ^ (-(R : ℤ)) *
      ∑ ℓ ∈ Finset.Icc 1 (min k R),
        (k.choose ℓ : ℝ) * (R.stirlingSecond ℓ : ℝ) * (ℓ.factorial : ℝ) *
          Real.logb 2 ((n - ℓ).choose (k - ℓ))

/-- Definitional unfolding of `ccCapacityFormula`. -/
lemma ccCapacityFormula_def (n k R : ℕ) :
    ccCapacityFormula n k R =
      Real.logb 2 (n.choose k) -
        (k : ℝ) ^ (-(R : ℤ)) *
          ∑ ℓ ∈ Finset.Icc 1 (min k R),
            (k.choose ℓ : ℝ) * (R.stirlingSecond ℓ : ℝ) * (ℓ.factorial : ℝ) *
              Real.logb 2 ((n - ℓ).choose (k - ℓ)) :=
  rfl

/-- For any received sequence `y : ValidOutput M k R` containing `ℓ = uniqueMotifCount y.1` unique
motifs (`ℓ ≤ k ≤ n`), the number of compatible symbols `x : CombinatorialSymbol M k` is
`binom(n - ℓ, k - ℓ)`. -/
theorem card_compatibleSymbols {M : Type*} [Fintype M] [DecidableEq M] {k R : ℕ}
    (y : ValidOutput M k R) :
    #{x : CombinatorialSymbol M k | Compatible x y.1} =
      (Fintype.card M - uniqueMotifCount y.1).choose (k - uniqueMotifCount y.1) := by
  let U := uniqueMotifs y.1
  have hU_le : U.card ≤ k := (y.2.2).trans (min_le_left k R)
  have hbij :
      #{x : CombinatorialSymbol M k | Compatible x y.1} =
        ((Finset.univ \ U).powersetCard (k - U.card)).card := by
    refine Finset.card_bij (fun x _ ↦ x.1 \ U) (fun x hx ↦ ?_) (fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_)
      (fun T hT ↦ ?_)
    · have hsub : U ⊆ x.1 := (compatible_iff_uniqueMotifs_subset x y.1).1 (Finset.mem_filter.1 hx).2
      rw [Finset.mem_powersetCard, Finset.card_sdiff_of_subset hsub, x.2]
      exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl U), rfl⟩
    · have hsub₁ : U ⊆ x₁.1 :=
        (compatible_iff_uniqueMotifs_subset x₁ y.1).1 (Finset.mem_filter.1 hx₁).2
      have hsub₂ : U ⊆ x₂.1 :=
        (compatible_iff_uniqueMotifs_subset x₂ y.1).1 (Finset.mem_filter.1 hx₂).2
      apply Subtype.ext
      rw [← Finset.union_sdiff_of_subset hsub₁, ← Finset.union_sdiff_of_subset hsub₂, hEq]
    · obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.1 hT
      have hdisj : Disjoint U T :=
        Finset.disjoint_left.2 fun m hmU hmT ↦ (Finset.mem_sdiff.1 (hTsub hmT)).2 hmU
      have hcard_x : (U ∪ T).card = k := by
        rw [Finset.card_union_of_disjoint hdisj, hTcard, Nat.add_sub_of_le hU_le]
      refine ⟨⟨U ∪ T, hcard_x⟩, ?_, Finset.union_sdiff_cancel_left hdisj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, compatible_iff_uniqueMotifs_subset]
      exact Finset.subset_union_left
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ U),
    Finset.card_univ, uniqueMotifCount_def]

/-- Symmetry of the interference-free Coupon Collector Channel `ccChannel M hk hR` with respect to
the output partition `{Y_ℓ}_{ℓ = 1}^{min(k, R)}`. -/
theorem isSymmetricChannel_ccChannel (M : Type*) [Fintype M] [DecidableEq M] {k R : ℕ}
    (hk : 0 < k) (hkn : k ≤ Fintype.card M) (hR : 0 < R) :
    IsSymmetricChannel (ccChannel M hk hR) := by
  let L := min k R
  let fiber : ℕ → Finset (ValidOutput M k R) := fun ℓ ↦
    Finset.univ.filter fun y : ValidOutput M k R ↦ uniqueMotifCount y.1 = ℓ
  have hfiber_ne : ∀ ℓ ∈ Finset.Icc 1 L, (fiber ℓ).Nonempty := fun ℓ hℓ ↦ by
    obtain ⟨h1ℓ, hℓL⟩ := Finset.mem_Icc.1 hℓ
    obtain ⟨x⟩ := nonempty_combinatorialSymbol M hkn
    have hcard_pos : 0 < #(compatibleOutputsWithUniqueCount R x ℓ) := by
      rw [card_compatibleOutputsWithUniqueCount hR x ℓ]
      have hℓk : ℓ ≤ k := hℓL.trans (min_le_left k R)
      have hℓR : ℓ ≤ R := hℓL.trans (min_le_right k R)
      have hs : 0 < R.stirlingSecond ℓ := by
        have hsurj : Nonempty {f : Fin R → Fin ℓ // Function.Surjective f} := by
          let f : Fin R → Fin ℓ := fun i ↦
            ⟨min i.1 (ℓ - 1),
              Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt h1ℓ Nat.zero_lt_one)⟩
          refine ⟨f, fun j ↦ ⟨⟨j.1, Nat.lt_of_lt_of_le j.2 hℓR⟩, Fin.ext ?_⟩⟩
          dsimp [f]
          exact Nat.min_eq_left (Nat.le_sub_one_of_lt j.2)
        have hpos := Fintype.card_pos_iff.2 hsurj
        rw [Fintype.card_surjective, Fintype.card_fin, Fintype.card_fin] at hpos
        exact Nat.pos_of_mul_pos_left hpos
      exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos hℓk) hs) (Nat.factorial_pos ℓ)
    obtain ⟨y, hy⟩ := Finset.card_pos.1 hcard_pos
    simp only [compatibleOutputsWithUniqueCount_def, Finset.mem_filter, Finset.mem_univ,
      true_and] at hy
    exact ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ y, hy.2⟩⟩
  let P : Finset (Finset (ValidOutput M k R)) := (Finset.Icc 1 L).image fiber
  refine ⟨P, fun B hB ↦ ?_, ?_, fun y ↦ ?_, fun B hB ↦ ?_⟩
  · obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.1 hB
    exact hfiber_ne ℓ hℓ
  · intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨ℓ₁, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₁)
    obtain ⟨ℓ₂, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hB₂)
    refine Finset.disjoint_left.2 fun y hy₁ hy₂ ↦ hne ?_
    have hℓeq : ℓ₁ = ℓ₂ := (Finset.mem_filter.1 hy₁).2.symm.trans (Finset.mem_filter.1 hy₂).2
    rw [hℓeq]
  · exact ⟨fiber (uniqueMotifCount y.1),
      Finset.mem_image.2 ⟨uniqueMotifCount y.1, Finset.mem_Icc.2 y.2, rfl⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ y, rfl⟩⟩
  · obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.1 hB
    refine isSymmetricBlock_of_twoValued (ccChannel M hk hR) (fiber ℓ) (((k : ℝ≥0∞)⁻¹) ^ R)
      (fun x y _ ↦ ?_) (fun x₁ x₂ ↦ ?_) (fun y₁ hy₁ y₂ hy₂ ↦ ?_)
    · rw [ccChannel_apply]
      split_ifs <;> simp
    · have ha_ne : (((k : ℝ≥0∞)⁻¹) ^ R) ≠ 0 := by
        rw [ne_eq, pow_eq_zero_iff hR.ne', ENNReal.inv_eq_zero]
        exact ENNReal.natCast_ne_top k
      have hfilt : ∀ x : CombinatorialSymbol M k,
          (fiber ℓ).filter (fun y ↦ ccChannel M hk hR x y = ((k : ℝ≥0∞)⁻¹) ^ R) =
            compatibleOutputsWithUniqueCount R x ℓ := fun x ↦ by
        ext y
        simp only [fiber, compatibleOutputsWithUniqueCount_def, Finset.mem_filter, Finset.mem_univ,
          true_and, ccChannel_apply, ite_eq_left_iff, ha_ne.symm, imp_false, Classical.not_not]
        tauto
      rw [hfilt x₁, hfilt x₂, card_compatibleOutputsWithUniqueCount hR x₁ ℓ,
        card_compatibleOutputsWithUniqueCount hR x₂ ℓ]
    · have ha_ne : (((k : ℝ≥0∞)⁻¹) ^ R) ≠ 0 := by
        rw [ne_eq, pow_eq_zero_iff hR.ne', ENNReal.inv_eq_zero]
        exact ENNReal.natCast_ne_top k
      have hfilt : ∀ y : ValidOutput M k R,
          Finset.univ.filter (fun x : CombinatorialSymbol M k ↦
            ccChannel M hk hR x y = ((k : ℝ≥0∞)⁻¹) ^ R) =
            Finset.univ.filter (fun x : CombinatorialSymbol M k ↦ Compatible x y.1) := fun y ↦ by
        ext x
        simp [ccChannel_apply, ha_ne.symm]
      rw [hfilt y₁, hfilt y₂, card_compatibleSymbols y₁, card_compatibleSymbols y₂,
        (Finset.mem_filter.1 hy₁).2, (Finset.mem_filter.1 hy₂).2]

/-- Mutual information of `ccChannel M hk hR` under the uniform input distribution
`PMF.uniformFintype (CombinatorialSymbol M k)` equals `ccCapacityFormula (Fintype.card M) k R`
(Equations `\label{eq:cc-channel-entropy-X}`--`\label{eq:cc-channel-entropy-X-given-Y-v3}`). -/
theorem channelMutualInfo_uniformFintype_ccChannel (M : Type*) [Fintype M] [DecidableEq M]
    {k R : ℕ} (hk : 0 < k) (hkn : k ≤ Fintype.card M) (hR : 0 < R) :
    channelMutualInfo
      (@PMF.uniformFintype (CombinatorialSymbol M k) _ (nonempty_combinatorialSymbol M hkn))
      (ccChannel M hk hR) = ccCapacityFormula (Fintype.card M) k R := by
  have : Nonempty (CombinatorialSymbol M k) := nonempty_combinatorialSymbol M hkn
  set X := CombinatorialSymbol M k
  set Y := ValidOutput M k R
  set W := ccChannel M hk hR
  set u := PMF.uniformFintype X
  set n := Fintype.card M
  have hcardX : (Fintype.card X : ℝ) = (n.choose k : ℝ) := by
    exact_mod_cast card_combinatorialSymbol M k
  have hcardX_pos : (0 : ℝ) < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hu_apply : ∀ x : X, (u x).toReal = 1 / (n.choose k : ℝ) := fun x ↦ by
    rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcardX, one_div]
  have hq_apply : ∀ y : Y,
      (channelOutputPMF u W y).toReal =
        ((n - uniqueMotifCount y.1).choose (k - uniqueMotifCount y.1) : ℝ) *
          (k : ℝ) ^ (-(R : ℤ)) / (n.choose k : ℝ) := fun y ↦ by
    rw [toReal_channelOutputPMF_apply]
    dsimp only [W]
    simp_rw [hu_apply, toReal_ccChannel_apply]
    have hsum :
        (∑ x : X,
          (1 / (n.choose k : ℝ)) * if Compatible x y.1 then (k : ℝ) ^ (-(R : ℤ)) else 0) =
          (1 / (n.choose k : ℝ)) *
            (#{x : X | Compatible x y.1} : ℝ) * (k : ℝ) ^ (-(R : ℤ)) := by
      rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [hsum, card_compatibleSymbols y]
    ring
  rw [channelMutualInfo_eq_sum]
  have hterm : ∀ x : X, ∀ y : Y,
      (u x).toReal * (W x y).toReal *
        Real.logb 2 ((W x y).toReal / (channelOutputPMF u W y).toReal) =
        if Compatible x y.1 then
          (1 / (n.choose k : ℝ)) * (k : ℝ) ^ (-(R : ℤ)) *
            (Real.logb 2 (n.choose k) -
              Real.logb 2 ((n - uniqueMotifCount y.1).choose (k - uniqueMotifCount y.1)))
        else 0 := fun x y ↦ by
    dsimp only [W]
    rw [hu_apply, toReal_ccChannel_apply, hq_apply]
    split_ifs with hxy
    · set c : ℝ := ((n - uniqueMotifCount y.1).choose (k - uniqueMotifCount y.1) : ℝ)
      have hℓk : uniqueMotifCount y.1 ≤ k := (y.2.2).trans (min_le_left k R)
      have hc_pos : 0 < c := Nat.cast_pos.2 (Nat.choose_pos (Nat.sub_le_sub_right hkn _))
      have hkr_ne : (k : ℝ) ^ (-(R : ℤ)) ≠ 0 := by positivity
      have hdiv :
          (k : ℝ) ^ (-(R : ℤ)) / (c * (k : ℝ) ^ (-(R : ℤ)) / (n.choose k : ℝ)) =
            (n.choose k : ℝ) / c := by
        field_simp [hkr_ne, hc_pos.ne', hcardX_pos.ne']
      rw [hdiv, Real.logb_div hcardX_pos.ne' hc_pos.ne']
    · simp
  simp_rw [hterm]
  have houter : ∀ x : X,
      (∑ y : Y, if Compatible x y.1 then
        (1 / (n.choose k : ℝ)) * (k : ℝ) ^ (-(R : ℤ)) *
          (Real.logb 2 (n.choose k) -
            Real.logb 2 ((n - uniqueMotifCount y.1).choose (k - uniqueMotifCount y.1)))
      else 0) = ccCapacityFormula n k R * (1 / (n.choose k : ℝ)) := fun x ↦ by
    rw [← Finset.sum_filter]
    have hpart :
        Finset.univ.filter (fun y : Y ↦ Compatible x y.1) =
          (Finset.Icc 1 (min k R)).biUnion fun ℓ ↦ compatibleOutputsWithUniqueCount R x ℓ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_Icc, compatibleOutputsWithUniqueCount_def]
      refine ⟨fun hxy ↦ ⟨uniqueMotifCount y.1, y.2, hxy, rfl⟩, ?_⟩
      rintro ⟨ℓ, _, hxy, _⟩
      exact hxy
    have hdisj :
        ((Finset.Icc 1 (min k R) : Set ℕ).PairwiseDisjoint
          fun ℓ ↦ compatibleOutputsWithUniqueCount R x ℓ) := by
      intro ℓ₁ _ ℓ₂ _ hne
      refine Finset.disjoint_left.2 fun y hy₁ hy₂ ↦ ?_
      simp only [compatibleOutputsWithUniqueCount_def, Finset.mem_filter, Finset.mem_univ,
        true_and] at hy₁ hy₂
      exact hne (hy₁.2.symm.trans hy₂.2)
    rw [hpart, Finset.sum_biUnion hdisj]
    have hℓ_sum : ∀ ℓ ∈ Finset.Icc 1 (min k R),
        (∑ y ∈ compatibleOutputsWithUniqueCount R x ℓ,
          (1 / (n.choose k : ℝ)) * (k : ℝ) ^ (-(R : ℤ)) *
            (Real.logb 2 (n.choose k) -
              Real.logb 2 ((n - uniqueMotifCount y.1).choose (k - uniqueMotifCount y.1)))) =
          (1 / (n.choose k : ℝ)) * (k : ℝ) ^ (-(R : ℤ)) *
            ((k.choose ℓ : ℝ) * (R.stirlingSecond ℓ : ℝ) * (ℓ.factorial : ℝ)) *
            (Real.logb 2 (n.choose k) - Real.logb 2 ((n - ℓ).choose (k - ℓ))) := fun ℓ _ ↦ by
      have hcongr : ∀ y ∈ compatibleOutputsWithUniqueCount R x ℓ,
          (1 / (n.choose k : ℝ)) * (k : ℝ) ^ (-(R : ℤ)) *
            (Real.logb 2 (n.choose k) -
              Real.logb 2 ((n - uniqueMotifCount y.1).choose (k - uniqueMotifCount y.1))) =
            (1 / (n.choose k : ℝ)) * (k : ℝ) ^ (-(R : ℤ)) *
              (Real.logb 2 (n.choose k) - Real.logb 2 ((n - ℓ).choose (k - ℓ))) := fun y hy ↦ by
        have hℓy : uniqueMotifCount y.1 = ℓ :=
          (Finset.mem_filter.1 hy).2.2
        rw [hℓy]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul,
        card_compatibleOutputsWithUniqueCount hR x ℓ]
      push_cast
      ring
    rw [Finset.sum_congr rfl hℓ_sum]
    have hsplit :
        (∑ ℓ ∈ Finset.Icc 1 (min k R),
          (1 / (n.choose k : ℝ)) * (k : ℝ) ^ (-(R : ℤ)) *
            ((k.choose ℓ : ℝ) * (R.stirlingSecond ℓ : ℝ) * (ℓ.factorial : ℝ)) *
            (Real.logb 2 (n.choose k) - Real.logb 2 ((n - ℓ).choose (k - ℓ)))) =
          (1 / (n.choose k : ℝ)) *
            ((k : ℝ) ^ (-(R : ℤ)) *
              (∑ ℓ ∈ Finset.Icc 1 (min k R),
                (k.choose ℓ : ℝ) * (R.stirlingSecond ℓ : ℝ) * (ℓ.factorial : ℝ)) *
              Real.logb 2 (n.choose k) -
              (k : ℝ) ^ (-(R : ℤ)) *
                ∑ ℓ ∈ Finset.Icc 1 (min k R),
                  (k.choose ℓ : ℝ) * (R.stirlingSecond ℓ : ℝ) * (ℓ.factorial : ℝ) *
                    Real.logb 2 ((n - ℓ).choose (k - ℓ))) := by
      simp_rw [mul_assoc, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      ring
    have hsum_kr :
        (∑ ℓ ∈ Finset.Icc 1 (min k R),
          (k.choose ℓ : ℝ) * (R.stirlingSecond ℓ : ℝ) * (ℓ.factorial : ℝ)) = (k : ℝ) ^ R := by
      exact_mod_cast sum_Icc_choose_mul_stirlingSecond_mul_factorial k hR
    rw [hsplit, hsum_kr]
    have hcancel : (k : ℝ) ^ (-(R : ℤ)) * (k : ℝ) ^ R = 1 := by
      rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero R hk_pos.ne')]
    rw [hcancel, one_mul, ccCapacityFormula_def]
    ring
  rw [Finset.sum_congr rfl fun x _ ↦ houter x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hcardX]
  field_simp [hcardX_pos.ne']

/-- **Theorem 1**:
The information capacity of the interference-free Coupon Collector Channel `CC(n, k, R)` is
`ccCapacityFormula n k R`. -/
theorem infoCapacity_ccChannel (M : Type*) [Fintype M] [DecidableEq M] {k R : ℕ}
    (hk : 0 < k) (hkn : k ≤ Fintype.card M) (hR : 0 < R) :
    infoCapacity (ccChannel M hk hR) = ccCapacityFormula (Fintype.card M) k R := by
  have : Nonempty (CombinatorialSymbol M k) := nonempty_combinatorialSymbol M hkn
  rw [(isSymmetricChannel_ccChannel M hk hkn hR).infoCapacity_eq_channelMutualInfo_uniformFintype,
    channelMutualInfo_uniformFintype_ccChannel M hk hkn hR]

end NoInterferenceChannelAndCapacity

section ErasureChannel

/-- The Coupon Collector CDF `F(k, R) = stirlingSecond R k * k! * k^(-R)`, giving the probability
that `R` uniform draws with replacement from `k` coupons collect all `k` distinct coupons
(`[\text{Flajolet--Sedgewick, Example II.11}]`). -/
noncomputable def couponCollectorCDF (k R : ℕ) : ℝ :=
  (R.stirlingSecond k : ℝ) * (k.factorial : ℝ) * (k : ℝ) ^ (-(R : ℤ))

/-- Definitional unfolding of `couponCollectorCDF`. -/
lemma couponCollectorCDF_def (k R : ℕ) :
    couponCollectorCDF k R =
      (R.stirlingSecond k : ℝ) * (k.factorial : ℝ) * (k : ℝ) ^ (-(R : ℤ)) :=
  rfl

/-- Erasure probability `1 - F(k, R)` of the all-or-nothing Non-Binary Erasure Channel
`NBEC(n, k, R)`. -/
noncomputable def nbecErasureProb (k R : ℕ) : ℝ :=
  1 - couponCollectorCDF k R

/-- Definitional unfolding of `nbecErasureProb`. -/
lemma nbecErasureProb_def (k R : ℕ) :
    nbecErasureProb k R = 1 - couponCollectorCDF k R :=
  rfl

/-- `couponCollectorCDF k R` is nonnegative. -/
theorem couponCollectorCDF_nonneg (k R : ℕ) : 0 ≤ couponCollectorCDF k R := by
  rw [couponCollectorCDF_def]
  positivity

/-- `couponCollectorCDF k R ≤ 1` for `0 < k` and `0 < R`. -/
theorem couponCollectorCDF_le_one {k R : ℕ} (hk : 0 < k) (hR : 0 < R) :
    couponCollectorCDF k R ≤ 1 := by
  rw [couponCollectorCDF_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hsum := sum_Icc_choose_mul_stirlingSecond_mul_factorial k hR
  have hle_nat : R.stirlingSecond k * k.factorial ≤ k ^ R := by
    by_cases hkR : k ≤ R
    · have hmem : k ∈ Finset.Icc 1 (min k R) := Finset.mem_Icc.2 ⟨hk, le_min le_rfl hkR⟩
      have hsingle :=
        Finset.single_le_sum (f := fun ℓ ↦ k.choose ℓ * R.stirlingSecond ℓ * ℓ.factorial)
          (fun _ _ ↦ Nat.zero_le _) hmem
      simpa [Nat.choose_self] using hsingle.trans_eq hsum
    · rw [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_of_not_ge hkR)]
      simp
  have hle_real : (R.stirlingSecond k : ℝ) * (k.factorial : ℝ) ≤ (k : ℝ) ^ R := by
    exact_mod_cast hle_nat
  calc (R.stirlingSecond k : ℝ) * (k.factorial : ℝ) * (k : ℝ) ^ (-(R : ℤ))
      ≤ (k : ℝ) ^ R * (k : ℝ) ^ (-(R : ℤ)) :=
        mul_le_mul_of_nonneg_right hle_real (by positivity)
    _ = 1 := by
        rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero R hk_pos.ne')]

/-- Closed-form capacity formula for the all-or-nothing Non-Binary
Erasure Channel `NBEC(n, k, R)`:
`C_NBEC(n, k, R) = log₂ binom(n, k) * stirlingSecond R k * k! * k^(-R)`. -/
noncomputable def nbecCapacityFormula (n k R : ℕ) : ℝ :=
  Real.logb 2 (n.choose k) * couponCollectorCDF k R

/-- Definitional unfolding of `nbecCapacityFormula`. -/
lemma nbecCapacityFormula_def (n k R : ℕ) :
    nbecCapacityFormula n k R = Real.logb 2 (n.choose k) * couponCollectorCDF k R :=
  rfl

/-- Explicit Non-Binary Erasure Channel `NBEC(n, k, R)` over
`CombinatorialSymbol M k`: outputs `some x` with probability `F(k, R)` and erasure `none` with
probability `1 - F(k, R)`. -/
noncomputable def nbecChannel (M : Type*) [Fintype M] [DecidableEq M] {k R : ℕ}
    (hk : 0 < k) (hR : 0 < R) :
    DiscreteChannel (CombinatorialSymbol M k) (Option (CombinatorialSymbol M k)) := fun x ↦
  PMF.ofFintype
    (fun z : Option (CombinatorialSymbol M k) ↦
      match z with
      | some x' => if x' = x then ENNReal.ofReal (couponCollectorCDF k R) else 0
      | none => ENNReal.ofReal (1 - couponCollectorCDF k R))
    (by
      have h0 : 0 ≤ couponCollectorCDF k R := couponCollectorCDF_nonneg k R
      have h1 : 0 ≤ 1 - couponCollectorCDF k R := sub_nonneg.2 (couponCollectorCDF_le_one hk hR)
      simp [Fintype.sum_option, ← ENNReal.ofReal_add h0 h1, add_comm])

/-- Definitional unfolding of `nbecChannel`. -/
lemma nbecChannel_def (M : Type*) [Fintype M] [DecidableEq M] {k R : ℕ}
    (hk : 0 < k) (hR : 0 < R) :
    nbecChannel M hk hR = fun x ↦
      PMF.ofFintype
        (fun z : Option (CombinatorialSymbol M k) ↦
          match z with
          | some x' => if x' = x then ENNReal.ofReal (couponCollectorCDF k R) else 0
          | none => ENNReal.ofReal (1 - couponCollectorCDF k R))
        (by
          have h0 : 0 ≤ couponCollectorCDF k R := couponCollectorCDF_nonneg k R
          have h1 : 0 ≤ 1 - couponCollectorCDF k R := sub_nonneg.2 (couponCollectorCDF_le_one hk hR)
          simp [Fintype.sum_option, ← ENNReal.ofReal_add h0 h1, add_comm]) :=
  rfl

/-- Pointwise evaluation of `nbecChannel` at `some x'`. -/
@[simp, grind =]
theorem nbecChannel_apply_some (M : Type*) [Fintype M] [DecidableEq M] {k R : ℕ}
    (hk : 0 < k) (hR : 0 < R) (x x' : CombinatorialSymbol M k) :
    nbecChannel M hk hR x (some x') =
      if x' = x then ENNReal.ofReal (couponCollectorCDF k R) else 0 :=
  rfl

/-- Pointwise evaluation of `nbecChannel` at erasure symbol `none`. -/
@[simp, grind =]
theorem nbecChannel_apply_none (M : Type*) [Fintype M] [DecidableEq M] {k R : ℕ}
    (hk : 0 < k) (hR : 0 < R) (x : CombinatorialSymbol M k) :
    nbecChannel M hk hR x none = ENNReal.ofReal (1 - couponCollectorCDF k R) :=
  rfl

/-- Symmetry of `nbecChannel M hk hR` with respect to the two-block output partition
`{ {some x | x ∈ X}, {none} }`. -/
theorem isSymmetricChannel_nbecChannel (M : Type*) [Fintype M] [DecidableEq M] {k R : ℕ}
    (hk : 0 < k) (hkn : k ≤ Fintype.card M) (hR : 0 < R) :
    IsSymmetricChannel (nbecChannel M hk hR) := by
  have : Nonempty (CombinatorialSymbol M k) := nonempty_combinatorialSymbol M hkn
  let B_some : Finset (Option (CombinatorialSymbol M k)) := Finset.univ.image some
  let B_none : Finset (Option (CombinatorialSymbol M k)) := {none}
  have hdisj : Disjoint B_some B_none := by
    simp [B_some, B_none]
  let P : Finset (Finset (Option (CombinatorialSymbol M k))) := {B_some, B_none}
  refine ⟨P, fun B hB ↦ ?_, ?_, fun z ↦ ?_, fun B hB ↦ ?_⟩
  · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl
    · exact Finset.univ_nonempty.image some
    · exact Finset.singleton_nonempty none
  · intro A hA B hB hne
    simp only [P, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact False.elim (hne rfl)
    · exact hdisj
    · exact hdisj.symm
    · exact False.elim (hne rfl)
  · cases z with
    | none => exact ⟨B_none, by simp [P], by simp [B_none]⟩
    | some x => exact ⟨B_some, by simp [P], Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩
  · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl
    · refine isSymmetricBlock_of_twoValued (nbecChannel M hk hR) B_some
        (ENNReal.ofReal (couponCollectorCDF k R))
        (fun x z hz ↦ ?_) (fun x₁ x₂ ↦ ?_) (fun z₁ hz₁ z₂ hz₂ ↦ ?_)
      · obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 hz
        rw [nbecChannel_apply_some]
        split_ifs <;> simp
      · rcases eq_or_ne (ENNReal.ofReal (couponCollectorCDF k R)) 0 with ha0 | ha_ne
        · have hfilt0 : ∀ x : CombinatorialSymbol M k,
              B_some.filter (fun z ↦ nbecChannel M hk hR x z =
                ENNReal.ofReal (couponCollectorCDF k R)) = B_some := fun x ↦ by
            ext z
            simp only [Finset.mem_filter, and_iff_left_iff_imp]
            intro hz
            obtain ⟨x', -, rfl⟩ := Finset.mem_image.1 hz
            simp [nbecChannel_apply_some, ha0]
          rw [hfilt0 x₁, hfilt0 x₂]
        · have hfilt : ∀ x : CombinatorialSymbol M k,
              B_some.filter (fun z ↦ nbecChannel M hk hR x z =
                ENNReal.ofReal (couponCollectorCDF k R)) = {some x} := fun x ↦ by
            ext z
            cases z with
            | none => simp [B_some]
            | some x' => simp [B_some, nbecChannel_apply_some, ha_ne.symm]
          rw [hfilt x₁, hfilt x₂]
          simp
      · rcases eq_or_ne (ENNReal.ofReal (couponCollectorCDF k R)) 0 with ha0 | ha_ne
        · obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.1 hz₁
          obtain ⟨x₂, -, rfl⟩ := Finset.mem_image.1 hz₂
          have hfilt0 : ∀ x' : CombinatorialSymbol M k,
              Finset.univ.filter (fun x : CombinatorialSymbol M k ↦
                nbecChannel M hk hR x (some x') = ENNReal.ofReal (couponCollectorCDF k R)) =
                Finset.univ := fun x' ↦ by
            ext x
            simp [nbecChannel_apply_some, ha0]
          rw [hfilt0 x₁, hfilt0 x₂]
        · obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.1 hz₁
          obtain ⟨x₂, -, rfl⟩ := Finset.mem_image.1 hz₂
          have hfilt : ∀ x' : CombinatorialSymbol M k,
              Finset.univ.filter (fun x : CombinatorialSymbol M k ↦
                nbecChannel M hk hR x (some x') = ENNReal.ofReal (couponCollectorCDF k R)) =
                {x'} := fun x' ↦ by
            ext x
            simp [nbecChannel_apply_some, ha_ne.symm, eq_comm]
          rw [hfilt x₁, hfilt x₂]
          simp
    · refine ⟨fun x₁ x₂ ↦ ⟨Equiv.refl _, fun z ↦ ?_⟩, fun z₁ z₂ ↦ ⟨Equiv.refl _, fun x ↦ ?_⟩⟩
      · have hz1 : z.1 = none := Finset.mem_singleton.1 z.2
        simp [hz1]
      · have hz1 : z₁.1 = none := Finset.mem_singleton.1 z₁.2
        have hz2 : z₂.1 = none := Finset.mem_singleton.1 z₂.2
        simp [hz1, hz2]

/-- **Capacity of the Erasure Version `NBEC(n, k, R)`**:
`infoCapacity (nbecChannel M hk hR) = nbecCapacityFormula (Fintype.card M) k R`. -/
theorem infoCapacity_nbecChannel (M : Type*) [Fintype M] [DecidableEq M] {k R : ℕ}
    (hk : 0 < k) (hkn : k ≤ Fintype.card M) (hR : 0 < R) :
    infoCapacity (nbecChannel M hk hR) = nbecCapacityFormula (Fintype.card M) k R := by
  have : Nonempty (CombinatorialSymbol M k) := nonempty_combinatorialSymbol M hkn
  set X := CombinatorialSymbol M k
  set W := nbecChannel M hk hR
  set u := PMF.uniformFintype X
  set n := Fintype.card M
  set F := couponCollectorCDF k R
  have hF0 : 0 ≤ F := couponCollectorCDF_nonneg k R
  have hF1 : 0 ≤ 1 - F := sub_nonneg.2 (couponCollectorCDF_le_one hk hR)
  have hcardX : (Fintype.card X : ℝ) = (n.choose k : ℝ) := by
    exact_mod_cast card_combinatorialSymbol M k
  have hcardX_pos : (0 : ℝ) < (n.choose k : ℝ) := by
    exact_mod_cast Nat.choose_pos hkn
  rw [(isSymmetricChannel_nbecChannel M hk hkn hR).infoCapacity_eq_channelMutualInfo_uniformFintype,
    channelMutualInfo_eq_sum]
  have hq_some : ∀ x' : X, (channelOutputPMF u W (some x')).toReal = F / (n.choose k : ℝ) :=
    fun x' ↦ by
      rw [toReal_channelOutputPMF_apply, Finset.sum_eq_single x']
      · dsimp only [W, F]
        rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcardX,
          nbecChannel_apply_some, ite_eq_left rfl, ENNReal.toReal_ofReal hF0, inv_mul_eq_div]
      · intro x _ hx
        dsimp only [W]
        rw [nbecChannel_apply_some, ite_eq_right hx.symm]
        simp
      · intro hx'
        exact False.elim (hx' (Finset.mem_univ x'))
  have hq_none : (channelOutputPMF u W none).toReal = 1 - F := by
    rw [toReal_channelOutputPMF_apply]
    change (∑ x : X, (u x).toReal * (nbecChannel M hk hR x none).toReal) = 1 - F
    dsimp only [F] at hF1
    simp_rw [nbecChannel_apply_none, ENNReal.toReal_ofReal hF1]
    rw [← Finset.sum_mul, PMF.sum_toReal_eq_one u, one_mul]
  have hlog_none : Real.logb 2 ((1 - F) / (1 - F)) = 0 := by
    rcases eq_or_ne (1 - F) 0 with h0 | hne
    · simp [h0]
    · rw [div_self hne, Real.logb_one]
  have hrow : ∀ x : X,
      (∑ z : Option X, (u x).toReal * (W x z).toReal *
        Real.logb 2 ((W x z).toReal / (channelOutputPMF u W z).toReal)) =
        (1 / (n.choose k : ℝ)) * (F * Real.logb 2 (n.choose k)) := fun x ↦ by
    rw [Fintype.sum_option, Finset.sum_eq_single x]
    · dsimp only [W, F]
      rw [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcardX,
        nbecChannel_apply_some, ite_eq_left rfl,
        nbecChannel_apply_none, ENNReal.toReal_ofReal hF0, ENNReal.toReal_ofReal hF1,
        hq_some, hq_none, hlog_none, mul_zero, zero_add]
      rcases eq_or_lt_of_le hF0 with hFzero | hFpos
      · dsimp only [F] at hFzero ⊢
        simp [← hFzero]
      · have hdiv_some : F / (F / (n.choose k : ℝ)) = (n.choose k : ℝ) := by
          field_simp [hFpos.ne', hcardX_pos.ne']
        dsimp only [F] at hdiv_some
        rw [hdiv_some, one_div]
        ring
    · intro x' _ hx'
      dsimp only [W]
      rw [nbecChannel_apply_some, ite_eq_right hx']
      simp
    · intro hx
      exact False.elim (hx (Finset.mem_univ x))
  rw [Finset.sum_congr rfl fun x _ ↦ hrow x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hcardX, nbecCapacityFormula_def]
  dsimp only [F]
  field_simp [hcardX_pos.ne']

private lemma choose_sub_le_choose {n k ℓ : ℕ} (hℓk : ℓ ≤ k) (hkn : k ≤ n) :
    (n - ℓ).choose (k - ℓ) ≤ n.choose k := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
    have h1 : n - ℓ = (n - (ℓ + 1)) + 1 := by omega
    have h2 : k - ℓ = (k - (ℓ + 1)) + 1 := by omega
    have hpas : (n - ℓ).choose (k - ℓ) =
        (n - (ℓ + 1)).choose (k - (ℓ + 1)) + (n - (ℓ + 1)).choose (k - ℓ) := by
      rw [h1, h2, Nat.choose_succ_succ]
    exact (Nat.le_add_right _ _).trans (hpas ▸ ih (Nat.le_of_succ_le hℓk))

private lemma choose_sub_lt_choose {n k ℓ : ℕ} (h1ℓ : 1 ≤ ℓ) (hℓk : ℓ ≤ k) (hkn : k < n) :
    (n - ℓ).choose (k - ℓ) < n.choose k := by
  obtain ⟨ℓ', rfl⟩ := Nat.exists_eq_add_of_le h1ℓ
  rw [Nat.add_comm 1 ℓ']
  have h1 : n - ℓ' = (n - (ℓ' + 1)) + 1 := by omega
  have h2 : k - ℓ' = (k - (ℓ' + 1)) + 1 := by omega
  have hpas : (n - ℓ').choose (k - ℓ') =
      (n - (ℓ' + 1)).choose (k - (ℓ' + 1)) + (n - (ℓ' + 1)).choose (k - ℓ') := by
    rw [h1, h2, Nat.choose_succ_succ]
  have hpos : 0 < (n - (ℓ' + 1)).choose (k - ℓ') := Nat.choose_pos (by omega)
  calc (n - (ℓ' + 1)).choose (k - (ℓ' + 1))
      < (n - (ℓ' + 1)).choose (k - (ℓ' + 1)) + (n - (ℓ' + 1)).choose (k - ℓ') :=
        Nat.lt_add_of_pos_right hpos
    _ = (n - ℓ').choose (k - ℓ') := hpas.symm
    _ ≤ n.choose k := choose_sub_le_choose (by omega) hkn.le

/-- Non-binary erasure capacity never exceeds the full Coupon Collector Channel capacity:
`C_NBEC(n, k, R) ≤ C_CC(n, k, R)` for `0 < k ≤ n` and `0 < R`. -/
theorem nbecCapacityFormula_le_ccCapacityFormula {n k R : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hR : 0 < R) :
    nbecCapacityFormula n k R ≤ ccCapacityFormula n k R := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 hk
  have hsum_kr :
      (∑ ℓ ∈ Finset.Icc 1 (min k R),
        (k.choose ℓ : ℝ) * (R.stirlingSecond ℓ : ℝ) * (ℓ.factorial : ℝ)) = (k : ℝ) ^ R := by
    exact_mod_cast sum_Icc_choose_mul_stirlingSecond_mul_factorial k hR
  have hcancel : (k : ℝ) ^ (-(R : ℤ)) * (k : ℝ) ^ R = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero R hk_pos.ne')]
  have hrewrite :
      ccCapacityFormula n k R =
        (k : ℝ) ^ (-(R : ℤ)) *
          ∑ ℓ ∈ Finset.Icc 1 (min k R),
            (k.choose ℓ : ℝ) * (R.stirlingSecond ℓ : ℝ) * (ℓ.factorial : ℝ) *
              (Real.logb 2 (n.choose k) - Real.logb 2 ((n - ℓ).choose (k - ℓ))) := by
    rw [ccCapacityFormula_def]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_kr, mul_sub,
      ← mul_assoc, hcancel, one_mul]
  rw [hrewrite]
  have hterm_nonneg : ∀ ℓ ∈ Finset.Icc 1 (min k R),
      0 ≤ (k.choose ℓ : ℝ) * (R.stirlingSecond ℓ : ℝ) * (ℓ.factorial : ℝ) *
        (Real.logb 2 (n.choose k) - Real.logb 2 ((n - ℓ).choose (k - ℓ))) := fun ℓ hℓ ↦ by
    obtain ⟨_, hℓL⟩ := Finset.mem_Icc.1 hℓ
    have hℓk : ℓ ≤ k := hℓL.trans (min_le_left k R)
    refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
    have hpos : (0 : ℝ) < ((n - ℓ).choose (k - ℓ) : ℝ) :=
      Nat.cast_pos.2 (Nat.choose_pos (Nat.sub_le_sub_right hkn ℓ))
    have hpos_nk : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hkn)
    have hle : (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) ≤ (n.choose k : ℝ) := by
      exact_mod_cast choose_sub_le_choose hℓk hkn
    exact (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hpos hpos_nk).2 hle
  by_cases hkR : k ≤ R
  · have hmem : k ∈ Finset.Icc 1 (min k R) := Finset.mem_Icc.2 ⟨hk, le_min le_rfl hkR⟩
    have hsingle := Finset.single_le_sum hterm_nonneg hmem
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Nat.choose_zero_right,
      Real.logb_one, sub_zero] at hsingle
    have hmul := mul_le_mul_of_nonneg_left hsingle (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (-(R : ℤ)))
    rw [nbecCapacityFormula_def, couponCollectorCDF_def]
    linarith
  · have hst0 : R.stirlingSecond k = 0 := Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_of_not_ge hkR)
    have hnbec0 : nbecCapacityFormula n k R = 0 := by
      simp [nbecCapacityFormula_def, couponCollectorCDF_def, hst0]
    rw [hnbec0]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg hterm_nonneg)

/-- Strict capacity gain from utilizing partial motif combinations:
`C_NBEC(n, k, R) < C_CC(n, k, R)` whenever `2 ≤ k < n` and `1 ≤ R`. -/
theorem nbecCapacityFormula_lt_ccCapacityFormula {n k R : ℕ} (hk : 2 ≤ k) (hkn : k < n)
    (hR : 1 ≤ R) :
    nbecCapacityFormula n k R < ccCapacityFormula n k R := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hsum_kr :
      (∑ ℓ ∈ Finset.Icc 1 (min k R),
        (k.choose ℓ : ℝ) * (R.stirlingSecond ℓ : ℝ) * (ℓ.factorial : ℝ)) = (k : ℝ) ^ R := by
    exact_mod_cast sum_Icc_choose_mul_stirlingSecond_mul_factorial k hR
  have hcancel : (k : ℝ) ^ (-(R : ℤ)) * (k : ℝ) ^ R = 1 := by
    rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero R hk_pos.ne')]
  have hrewrite :
      ccCapacityFormula n k R =
        (k : ℝ) ^ (-(R : ℤ)) *
          ∑ ℓ ∈ Finset.Icc 1 (min k R),
            (k.choose ℓ : ℝ) * (R.stirlingSecond ℓ : ℝ) * (ℓ.factorial : ℝ) *
              (Real.logb 2 (n.choose k) - Real.logb 2 ((n - ℓ).choose (k - ℓ))) := by
    rw [ccCapacityFormula_def]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_kr, mul_sub,
      ← mul_assoc, hcancel, one_mul]
  rw [hrewrite]
  have hterm_nonneg : ∀ ℓ ∈ Finset.Icc 1 (min k R),
      0 ≤ (k.choose ℓ : ℝ) * (R.stirlingSecond ℓ : ℝ) * (ℓ.factorial : ℝ) *
        (Real.logb 2 (n.choose k) - Real.logb 2 ((n - ℓ).choose (k - ℓ))) := fun ℓ hℓ ↦ by
    obtain ⟨_, hℓL⟩ := Finset.mem_Icc.1 hℓ
    have hℓk : ℓ ≤ k := hℓL.trans (min_le_left k R)
    refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
    have hpos : (0 : ℝ) < ((n - ℓ).choose (k - ℓ) : ℝ) :=
      Nat.cast_pos.2 (Nat.choose_pos (Nat.sub_le_sub_right hkn.le ℓ))
    have hpos_nk : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.2 (Nat.choose_pos hkn.le)
    have hle : (((n - ℓ).choose (k - ℓ) : ℕ) : ℝ) ≤ (n.choose k : ℝ) := by
      exact_mod_cast choose_sub_le_choose hℓk hkn.le
    exact (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hpos hpos_nk).2 hle
  have h1_mem : 1 ∈ Finset.Icc 1 (min k R) := Finset.mem_Icc.2 ⟨le_rfl, le_min (by omega) hR⟩
  have h1_pos :
      0 < (k.choose 1 : ℝ) * (R.stirlingSecond 1 : ℝ) * ((1 : ℕ).factorial : ℝ) *
        (Real.logb 2 (n.choose k) - Real.logb 2 ((n - 1).choose (k - 1))) := by
    have hst1_all : ∀ m : ℕ, 1 ≤ m → m.stirlingSecond 1 = 1 := by
      intro m hm
      induction m with
      | zero => omega
      | succ m' ih =>
        cases m' with
        | zero => simp [Nat.stirlingSecond]
        | succ m'' =>
          simp only [Nat.stirlingSecond] at ih ⊢
          linarith [ih (by omega)]
    have hst1 : R.stirlingSecond 1 = 1 := hst1_all R hR
    have hpos_sub : (0 : ℝ) < ((n - 1).choose (k - 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : k - 1 ≤ n - 1)
    have hlt_sub : (((n - 1).choose (k - 1) : ℕ) : ℝ) < (n.choose k : ℝ) := by
      exact_mod_cast choose_sub_lt_choose le_rfl (by omega : 1 ≤ k) hkn
    have hlog_lt : Real.logb 2 ((n - 1).choose (k - 1)) < Real.logb 2 (n.choose k) :=
      Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) hpos_sub hlt_sub
    rw [hst1, Nat.choose_one_right]
    refine mul_pos (by positivity) (sub_pos.2 hlog_lt)
  by_cases hkR : k ≤ R
  · have hk_mem : k ∈ Finset.Icc 1 (min k R) := Finset.mem_Icc.2 ⟨by omega, le_min le_rfl hkR⟩
    have h1_ne_k : (1 : ℕ) ≠ k := by omega
    have hsum_gt :
        (k.choose k : ℝ) * (R.stirlingSecond k : ℝ) * (k.factorial : ℝ) *
          (Real.logb 2 (n.choose k) - Real.logb 2 ((n - k).choose (k - k))) <
          ∑ ℓ ∈ Finset.Icc 1 (min k R),
            (k.choose ℓ : ℝ) * (R.stirlingSecond ℓ : ℝ) * (ℓ.factorial : ℝ) *
              (Real.logb 2 (n.choose k) - Real.logb 2 ((n - ℓ).choose (k - ℓ))) := by
      have hsub : ({1, k} : Finset ℕ) ⊆ Finset.Icc 1 (min k R) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hpair :
          (∑ ℓ ∈ ({1, k} : Finset ℕ),
            (k.choose ℓ : ℝ) * (R.stirlingSecond ℓ : ℝ) * (ℓ.factorial : ℝ) *
              (Real.logb 2 (n.choose k) - Real.logb 2 ((n - ℓ).choose (k - ℓ)))) ≤
            ∑ ℓ ∈ Finset.Icc 1 (min k R),
              (k.choose ℓ : ℝ) * (R.stirlingSecond ℓ : ℝ) * (ℓ.factorial : ℝ) *
                (Real.logb 2 (n.choose k) - Real.logb 2 ((n - ℓ).choose (k - ℓ))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ ↦ hterm_nonneg ℓ hℓ
      rw [Finset.sum_pair h1_ne_k] at hpair
      linarith
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Nat.choose_zero_right,
      Real.logb_one, sub_zero] at hsum_gt
    have hmul := mul_lt_mul_of_pos_left hsum_gt (by positivity : (0 : ℝ) < (k : ℝ) ^ (-(R : ℤ)))
    rw [nbecCapacityFormula_def, couponCollectorCDF_def]
    linarith
  · have hst0 : R.stirlingSecond k = 0 := Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_of_not_ge hkR)
    have hnbec0 : nbecCapacityFormula n k R = 0 := by
      simp [nbecCapacityFormula_def, couponCollectorCDF_def, hst0]
    rw [hnbec0]
    refine mul_pos (by positivity) ?_
    exact lt_of_lt_of_le h1_pos (Finset.single_le_sum hterm_nonneg h1_mem)

end ErasureChannel

end Papers.arxiv_2406_04141

end
