module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunlin Wang, "Expansions in completions of
   global function fields", arXiv:2404.09175v1, https://arxiv.org/abs/2404.09175. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2404_09175.RationalNecessity
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

import PaperLib.Computability.Automata.Substitution
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FinCases
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.RingTheory.LaurentSeries.Basic

/-!
# Characterization of Property A for $(\Gamma, \pi)$-Expansions

Polynomial-span sufficiency and full necessary and sufficient characterization of Property A for
$(\Gamma, \pi)$-expansions in completions of global function fields (`arXiv:2404.09175v1`,
Sections 1 and 2), together with concrete intended-domain witnesses over `RatFunc (ZMod 2)`.

## Main declarations

* `Papers.«arxiv-2404.09175».Place.hasPropertyA_of_subset_poly_span`: if
  `[F : k(π₀)] = [P.Completion : k((π))]` and `Γ` lies in the `k[π₀]`-linear span of a lifted
  `k`-basis of `A / π₀ A`, then `(Γ, π)` has Property A.
* `Papers.«arxiv-2404.09175».Place.hasPropertyA_of_subset_poly_span_of_card_eq`: the
  `e * f`-element form indexed by `Fin ((P.ord π₀).toNat * P.degree)` requiring only `k`-linear
  independence modulo `π₀ A`.
* `Papers.«arxiv-2404.09175».Place.hasPropertyA_iff_isRational_and_finrank_eq`: complete
  characterization of Property A by rationality of `π` and `Γ` together with
  `[F : k(π₀)] = [P.Completion : k((π))]`.
* `Papers.«arxiv-2404.09175».Place.hasPropertyA_quadratic_irreducible_F2` and
  `Papers.«arxiv-2404.09175».Place.not_hasPropertyA_X_adic_quadratic_F2`: concrete positive and
  negative witnesses on `RatFunc (ZMod 2)`.

## Source correspondence

* `arXiv:2404.09175v1`, Section 2, Lemma 2.3 (`\label{sufficiency step ii}`):
  `Papers.«arxiv-2404.09175».Place.hasPropertyA_of_subset_poly_span` and
  `Papers.«arxiv-2404.09175».Place.hasPropertyA_of_subset_poly_span_of_card_eq`.
* `arXiv:2404.09175v1`, Section 1, Theorem 1.1 (`\label{Property A}`, proved in Section 2):
  `Papers.«arxiv-2404.09175».Place.hasPropertyA_iff_isRational_and_finrank_eq`.
-/

public section

open scoped LaurentSeries PowerSeries Polynomial WithZero IntermediateField

namespace Papers.arxiv_2404_09175

namespace Place

open TauCeti (Place IsFunctionField)

section PropertyACharacterization

variable {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F] (P : Place k F)

/-- If `π = P.completionEmbedding π₀` with `0 < P.ord π₀`, `[F : k(π₀)] = [P.Completion : k((π))]`,
`α₀ : ι → P.integers` reduces to a `k`-basis of `P.integers / π₀ P.integers`, and every element of
a complete residue system `Γ` modulo `π` lies in the `k[π₀]`-linear span of `α₀`, then `(Γ, π)`
has Property A. -/
theorem hasPropertyA_of_subset_poly_span (hF : IsFunctionField k F)
    {π₀ : F} (hπ₀ : 0 < P.ord π₀)
    {Γ : Set P.Completion} (hΓ : IsCompleteResidueSystem P Γ (P.completionEmbedding π₀))
    {ι : Type*} [Fintype ι] {α₀ : ι → P.integers}
    (hli₀ : LinearIndependent k fun i ↦ residueMkIntegers P π₀ (α₀ i))
    (hsp₀ : Submodule.span k (Set.range fun i ↦ residueMkIntegers P π₀ (α₀ i)) = ⊤)
    (heq : Module.finrank k⟮π₀⟯ F =
      Module.finrank (laurentSubfield P (P.ord_completionEmbedding π₀ ▸ hπ₀)) P.Completion)
    (hpoly : ∀ γ ∈ Γ, ∃ p : ι → k[X],
      γ = ∑ i : ι, P.completionEmbedding (Polynomial.aeval π₀ (p i) * (α₀ i : F))) :
    HasPropertyA P Γ (P.completionEmbedding π₀) := by
  classical
  let π : P.Completion := P.completionEmbedding π₀
  have hπ : 0 < P.completionPlace.ord π := by rwa [P.ord_completionEmbedding]
  have hπ0 : π ≠ 0 := fun h ↦ by simp [h] at hπ
  let α : ι → P.completionPlace.integers := fun i ↦ P.completionIntegersEmbedding (α₀ i)
  have hli_c : LinearIndependent k fun i ↦ residueMkCompletion P π (α i) :=
    linearIndependent_residueMkCompletion_of_integers P hπ₀ hli₀
  let Γ' : Set P.Completion := Set.range fun c : ι → k ↦
    ∑ i : ι, algebraMap k P.Completion (c i) * P.completionEmbedding (α₀ i).1
  obtain ⟨hΓ'_crs, hΓ'_A⟩ := hasPropertyA_of_range_basis P hF hπ₀ hli₀ hsp₀ heq
  let p_poly : P.Completion → ι → k[X] := fun γ ↦
    if hγ : γ ∈ Γ then (hpoly γ hγ).choose else 0
  have hp_spec : ∀ {γ : P.Completion} (hγ : γ ∈ Γ),
      γ = ∑ i : ι, P.completionEmbedding (Polynomial.aeval π₀ (p_poly γ i) * (α₀ i : F)) := by
    intro γ hγ; simp only [p_poly, dite_eq_left hγ]; exact (hpoly γ hγ).choose_spec
  have hΓ_fin : Γ.Finite := hΓ.finite hF hπ
  have : Fintype Γ := hΓ_fin.fintype
  let d : ℕ := Finset.univ.sup fun q : Γ × ι ↦ (p_poly q.1.1 q.2).natDegree
  have hd_ge : ∀ {γ : P.Completion} (hγ : γ ∈ Γ) (i : ι), (p_poly γ i).natDegree ≤ d := by
    intro γ hγ i
    exact Finset.le_sup (f := fun q : Γ × ι ↦ (p_poly q.1.1 q.2).natDegree)
      (Finset.mem_univ (⟨γ, hγ⟩, i))
  rw [hasPropertyA_iff_forall_isExpansionFrom hF hπ hΓ]
  intro x m a ha
  have ha_mem : ∀ n : ℕ, a n ∈ Γ :=
    ((isExpansionFrom_iff_forall_sub_mem_filtration hπ hΓ.subset_integers).mp ha).1
  have ha_expand : ∀ n : ℕ, a n = ∑ i : ι,
      (∑ r ∈ Finset.range (d + 1),
        algebraMap k P.Completion ((p_poly (a n) i).coeff r) * π ^ r) * (α i : P.Completion) := by
    intro n
    conv_lhs => rw [hp_spec (ha_mem n)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_mul, Polynomial.aeval_def,
      Polynomial.eval₂_eq_sum_range' (f := algebraMap k F) (x := π₀)
        (Nat.lt_succ_of_le (hd_ge (ha_mem n) i)),
      map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [map_mul, map_pow, P.completionEmbedding.commutes]
    · rw [P.completionIntegersEmbedding_apply]
  let c_coeff : ℕ → ι → ℕ → k := fun n i r ↦ (p_poly (a n) i).coeff r
  let b_coeff : ℕ → ι → k := fun n i ↦
    ∑ r ∈ Finset.range (d + 1), if r ≤ n then c_coeff (n - r) i r else 0
  let b : ℕ → P.Completion := fun n ↦
    ∑ i : ι, algebraMap k P.Completion (b_coeff n i) * (α i : P.Completion)
  constructor
  · intro hrat
    have hb_exp : IsExpansionFrom P Γ' π m x b := by
      rw [isExpansionFrom_iff_forall_sub_mem_filtration hπ hΓ'_crs.subset_integers]
      refine ⟨fun n ↦ ⟨b_coeff n, ?_⟩, fun N ↦ ?_⟩
      · dsimp only [b]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [P.completionIntegersEmbedding_apply]
      have hxNd := isExpansionFrom_sub_sum_mem hπ hΓ.subset_integers ha (N + d)
      have hanti :
          P.completionPlace.filtration ((m + ((N + d : ℕ) : ℤ)) * P.completionPlace.ord π) ≤
            P.completionPlace.filtration ((m + (N : ℤ)) * P.completionPlace.ord π) :=
        P.completionPlace.filtration_antitone (mul_le_mul_of_nonneg_right (by omega) hπ.le)
      have hdiff_sum : (∑ n ∈ Finset.range (N + d), a n * π ^ (m + (n : ℤ))) -
          ∑ n ∈ Finset.range N, b n * π ^ (m + (n : ℤ)) ∈
            P.completionPlace.filtration ((m + (N : ℤ)) * P.completionPlace.ord π) := by
        let lhs_i : ι → P.Completion := fun i ↦
          ∑ p ∈ Finset.range (N + d) ×ˢ Finset.range (d + 1),
            algebraMap k P.Completion (c_coeff p.1 i p.2) * π ^ (m + (p.1 : ℤ) + (p.2 : ℤ))
        let rhs_i : ι → P.Completion := fun i ↦
          ∑ p ∈ (Finset.range (N + d) ×ˢ Finset.range (d + 1)).filter (fun p ↦ p.1 + p.2 < N),
            algebraMap k P.Completion (c_coeff p.1 i p.2) * π ^ (m + (p.1 : ℤ) + (p.2 : ℤ))
        have hLHS : ∑ n ∈ Finset.range (N + d), a n * π ^ (m + (n : ℤ)) =
            ∑ i : ι, lhs_i i * (α i : P.Completion) := by
          have h1 : ∀ n ∈ Finset.range (N + d), a n * π ^ (m + (n : ℤ)) =
              ∑ i : ι, (∑ r ∈ Finset.range (d + 1),
                algebraMap k P.Completion (c_coeff n i r) * π ^ (m + (n : ℤ) + (r : ℤ))) *
                (α i : P.Completion) := fun n _ ↦ by
            rw [ha_expand n, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_right_comm, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [mul_assoc, ← zpow_natCast π r, ← zpow_add₀ hπ0]
            congr 2; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_product]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [Finset.sum_mul]
        have hRHS_filter : ∀ i : ι, rhs_i i =
            ∑ q ∈ (Finset.range N ×ˢ Finset.range (d + 1)).filter (fun q ↦ q.2 ≤ q.1),
              algebraMap k P.Completion (c_coeff (q.1 - q.2) i q.2) * π ^ (m + (q.1 : ℤ)) := by
          intro i; dsimp only [rhs_i]
          refine Finset.sum_nbij' (fun p ↦ (p.1 + p.2, p.2)) (fun q ↦ (q.1 - q.2, q.2))
            ?_ ?_ ?_ ?_ ?_
          · intro p hp
            obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp2, (Finset.mem_product.mp hp1).2⟩,
                Nat.le_add_left p.2 p.1⟩
          · intro q hq
            obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
            obtain ⟨hqN, hqd⟩ := Finset.mem_product.mp hq1
            rw [Finset.mem_range] at hqN
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), hqd⟩, by omega⟩
          · intro p _; ext <;> dsimp; omega
          · intro q hq
            have hq2 := (Finset.mem_filter.mp hq).2
            ext <;> dsimp; omega
          · intro p _; dsimp only; rw [Nat.add_sub_cancel]; push_cast; ring_nf
        have hRHS' : ∑ n ∈ Finset.range N, b n * π ^ (m + (n : ℤ)) =
            ∑ i : ι, rhs_i i * (α i : P.Completion) := by
          have h1 : ∀ n ∈ Finset.range N, b n * π ^ (m + (n : ℤ)) =
              ∑ i : ι, (∑ r ∈ Finset.range (d + 1),
                (if r ≤ n then algebraMap k P.Completion (c_coeff (n - r) i r) *
                  π ^ (m + (n : ℤ)) else 0)) * (α i : P.Completion) := fun n _ ↦ by
            dsimp only [b, b_coeff]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_right_comm, map_sum, Finset.sum_mul]; congr 1
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            split_ifs <;> [ring; simp only [map_zero, zero_mul]]
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_mul, hRHS_filter i, Finset.sum_filter, Finset.sum_product]
        rw [hLHS, hRHS', ← Finset.sum_sub_distrib]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [← sub_mul, ← Finset.sum_sdiff_eq_sub (Finset.filter_subset _ _)]
        have hrem_mem : ∑ p ∈ (Finset.range (N + d) ×ˢ Finset.range (d + 1)) \
            (Finset.range (N + d) ×ˢ Finset.range (d + 1)).filter (fun p ↦ p.1 + p.2 < N),
            algebraMap k P.Completion (c_coeff p.1 i p.2) * π ^ (m + (p.1 : ℤ) + (p.2 : ℤ)) ∈
            P.completionPlace.filtration ((m + (N : ℤ)) * P.completionPlace.ord π) := by
          refine Submodule.sum_mem _ fun p hp ↦ ?_
          have hnot := (Finset.mem_sdiff.mp hp).2
          rw [Finset.mem_filter, not_and] at hnot
          have hge : N ≤ p.1 + p.2 := not_lt.mp (hnot (Finset.mem_sdiff.mp hp).1)
          refine P.completionPlace.filtration_antitone
            (mul_le_mul_of_nonneg_right
              (by omega : m + (N : ℤ) ≤ m + (p.1 : ℤ) + (p.2 : ℤ)) hπ.le) ?_
          exact term_mem_filtration_rat (P.completionPlace.algebraMap_mem_integers _)
            (m + (p.1 : ℤ) + (p.2 : ℤ))
        have hmul := P.completionPlace.mul_mem_filtration hrem_mem
          (P.completionPlace.mem_filtration_zero_iff.mpr (α i).2)
        rwa [add_zero] at hmul
      have hcomb : x - ∑ n ∈ Finset.range N, b n * π ^ (m + (n : ℤ)) =
          (x - ∑ n ∈ Finset.range (N + d), a n * π ^ (m + (n : ℤ))) +
            ((∑ n ∈ Finset.range (N + d), a n * π ^ (m + (n : ℤ))) -
              ∑ n ∈ Finset.range N, b n * π ^ (m + (n : ℤ))) := by ring
      rw [hcomb]; exact (P.completionPlace.filtration _).add_mem (hanti hxNd) hdiff_sum
    have hb_per : Function.IsEventuallyPeriodicSeq b :=
      ((hasPropertyA_iff_forall_isExpansionFrom hF hπ hΓ'_crs).mp hΓ'_A x m b hb_exp).mp hrat
    obtain ⟨N, L, hL, hperL⟩ := Function.isEventuallyPeriodicSeq_iff.mp hb_per
    let N₁ : ℕ := max N d
    let K_card : ℕ := Fintype.card Γ ^ (d + 1)
    let block : Fin (K_card + 1) → (Fin (d + 1) → Γ) := fun s j ↦
      ⟨a (N₁ + s.1 * L + j.1), ha_mem _⟩
    have hcard_lt : Fintype.card (Fin (d + 1) → Γ) < Fintype.card (Fin (K_card + 1)) := by
      simp [K_card]
    obtain ⟨s₁, s₂, hs_ne, hs_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt block hcard_lt
    have hblocks : ∃ (n₀ q_mul : ℕ), N₁ ≤ n₀ ∧ 0 < q_mul ∧
        ∀ j ≤ d, a (n₀ + j + q_mul * L) = a (n₀ + j) := by
      rcases lt_trichotomy s₁.1 s₂.1 with hlt | heq_val | hgt
      · refine ⟨N₁ + s₁.1 * L, s₂.1 - s₁.1, Nat.le_add_right _ _, by omega, fun j hj ↦ ?_⟩
        have h1 := congrArg (fun f : Fin (d + 1) → Γ ↦ (f ⟨j, Nat.lt_succ_of_le hj⟩).1) hs_eq
        dsimp only [block] at h1
        rw [show N₁ + s₁.1 * L + j + (s₂.1 - s₁.1) * L = N₁ + s₂.1 * L + j by
          have : s₁.1 * L + (s₂.1 - s₁.1) * L = s₂.1 * L := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' hlt.le]
          omega]
        exact h1.symm
      · exact (hs_ne (Fin.ext heq_val)).elim
      · refine ⟨N₁ + s₂.1 * L, s₁.1 - s₂.1, Nat.le_add_right _ _, by omega, fun j hj ↦ ?_⟩
        have h1 := congrArg (fun f : Fin (d + 1) → Γ ↦ (f ⟨j, Nat.lt_succ_of_le hj⟩).1) hs_eq
        dsimp only [block] at h1
        rw [show N₁ + s₂.1 * L + j + (s₁.1 - s₂.1) * L = N₁ + s₁.1 * L + j by
          have : s₂.1 * L + (s₁.1 - s₂.1) * L = s₁.1 * L := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' hgt.le]
          omega]
        exact h1
    obtain ⟨n₀, q_mul, hn₀_ge, hq_pos, hblock_eq⟩ := hblocks
    let P_per : ℕ := q_mul * L
    have hP_pos : 0 < P_per := Nat.mul_pos hq_pos hL
    have hb_P : ∀ n ≥ N₁, b (n + P_per) = b n := fun n hn ↦
      Function.add_mul_eventually_period_eq hperL q_mul (le_trans (le_max_left N d) hn)
    have ha_step : ∀ t : ℕ, a (n₀ + t + P_per) = a (n₀ + t) := by
      intro t
      induction t using Nat.strong_induction_on with
      | ind t ih =>
        by_cases htd : t ≤ d
        · exact hblock_eq t htd
        · let n : ℕ := n₀ + t
          have hn_ge_d : d ≤ n := by have := le_max_right N d; omega
          have hb_eq_n : b (n + P_per) = b n := hb_P n (by omega)
          have hq0 : ∑ i : ι, (b_coeff (n + P_per) i - b_coeff n i) •
              residueMkCompletion P π (α i) = 0 := by
            have hb_sub : b (n + P_per) - b n = 0 := sub_eq_zero.mpr hb_eq_n
            have hmem_int : ∑ i : ι, algebraMap k P.Completion
                (b_coeff (n + P_per) i - b_coeff n i) * (α i : P.Completion) ∈
                P.completionPlace.integers :=
              P.completionPlace.mem_filtration_zero_iff.mp (Submodule.sum_mem _ fun i _ ↦
                P.completionPlace.mem_filtration_zero_iff.mpr
                  (mul_mem (P.completionPlace.algebraMap_mem_integers _) (α i).2))
            have hsum0 : (⟨_, hmem_int⟩ : P.completionPlace.integers) = 0 := by
              apply Subtype.ext; dsimp only [b] at hb_sub
              simp_rw [map_sub, sub_mul, Finset.sum_sub_distrib]; exact hb_sub
            have hq_eq : ∑ i : ι, (b_coeff (n + P_per) i - b_coeff n i) •
                residueMkCompletion P π (α i) =
                residueMkCompletion P π ⟨_, hmem_int⟩ := by
              rw [residueMkCompletion_sum]; congr 1; apply Subtype.ext
              simp
            rw [hq_eq, hsum0, residueMkCompletion_zero]
          have hb_coeff_eq : ∀ i : ι, b_coeff (n + P_per) i = b_coeff n i := fun i ↦
            sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli_c _ hq0 i)
          have hc0_eq : ∀ i : ι, c_coeff (n + P_per) i 0 = c_coeff n i 0 := by
            intro i
            have hbi := hb_coeff_eq i
            dsimp only [b_coeff] at hbi
            rw [Finset.sum_range_succ', Finset.sum_range_succ',
              ite_eq_left (Nat.zero_le _), ite_eq_left (Nat.zero_le _),
              Nat.sub_zero, Nat.sub_zero] at hbi
            have htail_eq : ∑ r ∈ Finset.range d,
                (if r + 1 ≤ n + P_per then c_coeff (n + P_per - (r + 1)) i (r + 1) else 0) =
                ∑ r ∈ Finset.range d,
                  (if r + 1 ≤ n then c_coeff (n - (r + 1)) i (r + 1) else 0) := by
              refine Finset.sum_congr rfl fun r hr ↦ ?_
              have hrd : r + 1 ≤ d := Finset.mem_range.mp hr
              rw [ite_eq_left (by omega), ite_eq_left (by omega)]
              have ha_prev : a (n + P_per - (r + 1)) = a (n - (r + 1)) := by
                have hsub1 : n + P_per - (r + 1) = n₀ + (t - (r + 1)) + P_per := by
                  dsimp only [n]; omega
                have hsub2 : n - (r + 1) = n₀ + (t - (r + 1)) := by dsimp only [n]; omega
                rw [hsub1, hsub2]; exact ih (t - (r + 1)) (by omega)
              dsimp only [c_coeff]; simp_rw [ha_prev]
            rw [htail_eq] at hbi; exact add_left_cancel hbi
          have hdiff_filt : a (n + P_per) - a n ∈
              P.completionPlace.filtration (P.completionPlace.ord π) := by
            rw [ha_expand (n + P_per), ha_expand n, ← Finset.sum_sub_distrib]
            refine Submodule.sum_mem _ fun i _ ↦ ?_; rw [← sub_mul]
            have hsum_tail : (∑ r ∈ Finset.range (d + 1),
                algebraMap k P.Completion (c_coeff (n + P_per) i r) * π ^ r) -
                ∑ r ∈ Finset.range (d + 1),
                  algebraMap k P.Completion (c_coeff n i r) * π ^ r =
                π * ∑ r ∈ Finset.range d,
                  algebraMap k P.Completion (c_coeff (n + P_per) i (r + 1) - c_coeff n i (r + 1)) *
                    π ^ r := by
              rw [Finset.sum_range_succ', Finset.sum_range_succ', hc0_eq i, Finset.mul_sum]
              have hsub_add : ∀ A B C : P.Completion, (A + C) - (B + C) = A - B :=
                fun _ _ _ ↦ by ring
              rw [hsub_add, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [pow_succ', map_sub]; ring
            rw [hsum_tail]
            have hrem_int : (∑ r ∈ Finset.range d,
                algebraMap k P.Completion (c_coeff (n + P_per) i (r + 1) - c_coeff n i (r + 1)) *
                  π ^ r) * (α i : P.Completion) ∈ P.completionPlace.integers :=
              mul_mem (P.completionPlace.mem_filtration_zero_iff.mp (Submodule.sum_mem _ fun r _ ↦
                P.completionPlace.mem_filtration_zero_iff.mpr (mul_mem
                  (P.completionPlace.algebraMap_mem_integers _)
                  (pow_mem (P.completionPlace.mem_filtration_zero_iff.mp
                    (P.completionPlace.filtration_antitone hπ.le
                      (P.completionPlace.mem_filtration_ord π))) r)))) (α i).2
            rw [mul_assoc]
            have hmul := P.completionPlace.mul_mem_filtration
              (P.completionPlace.mem_filtration_ord π)
              (P.completionPlace.mem_filtration_zero_iff.mpr hrem_int)
            rwa [add_zero] at hmul
          obtain ⟨u, hu, hdiff⟩ := (exists_mem_integers_mul_eq_iff_mem_filtration hπ).mpr hdiff_filt
          exact ((Eq.mp (isCompleteResidueSystem_def P Γ π) hΓ).2 (a (n + P_per))
            (hΓ.subset_integers (ha_mem (n + P_per)))).unique
            ⟨ha_mem (n + P_per), 0, zero_mem _, by rw [sub_self, mul_zero]⟩
            ⟨ha_mem n, u, hu, hdiff⟩
    refine Function.isEventuallyPeriodicSeq_iff.mpr ⟨n₀, P_per, hP_pos, fun n hn ↦ ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact ha_step t
  · intro ha_per
    obtain ⟨N, L, hL, hperL⟩ := Function.isEventuallyPeriodicSeq_iff.mp ha_per
    have hπ_rat : IsRational P π := Eq.mpr (isRational_def P π) ⟨π₀, rfl⟩
    have ha_rat : ∀ n : ℕ, IsRational P (a n) := by
      intro n; obtain ⟨p, hp⟩ := hpoly (a n) (ha_mem n)
      refine Eq.mpr (isRational_def P (a n))
        ⟨∑ i : ι, Polynomial.aeval π₀ (p i) * (α₀ i : F), ?_⟩
      rw [hp, map_sum]
    have h1πL_ne : (1 - π ^ L : P.Completion) ≠ 0 := by
      intro h0; have h1 : π ^ L = 1 := (sub_eq_zero.mp h0).symm
      have hord := congrArg P.completionPlace.ord h1
      rw [P.completionPlace.ord_pow, P.completionPlace.ord_one] at hord
      have : (L : ℤ) * P.completionPlace.ord π > 0 := mul_pos (Nat.cast_pos.mpr hL) hπ
      omega
    let y : P.Completion := π ^ (-m) * x
    have hy_filt : ∀ N' : ℕ, y - ∑ n ∈ Finset.range N', a n * π ^ (n : ℤ) ∈
        P.completionPlace.filtration ((N' : ℤ) * P.completionPlace.ord π) := by
      intro N'
      have hxN := isExpansionFrom_sub_sum_mem hπ hΓ.subset_integers ha N'
      have hπm := P.completionPlace.mem_filtration_ord (π ^ (-m))
      rw [P.completionPlace.ord_zpow] at hπm
      have hmul := P.completionPlace.mul_mem_filtration hπm hxN
      rw [show (-m) * P.completionPlace.ord π + (m + (N' : ℤ)) * P.completionPlace.ord π =
        (N' : ℤ) * P.completionPlace.ord π by ring] at hmul
      convert hmul using 1; rw [mul_sub, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← mul_assoc, mul_comm (π ^ (-m)) (a n), mul_assoc (a n), ← zpow_add₀ hπ0]
      congr 2; ring
    let S_fin : P.Completion :=
      (∑ n ∈ Finset.range (N + L), a n * π ^ n) - π ^ L * ∑ n ∈ Finset.range N, a n * π ^ n
    have hS_rat : IsRational P S_fin := by
      refine IsRational.sub ?_ (IsRational.mul (hπ_rat.zpow L) ?_)
      · exact Finset.induction_on (Finset.range (N + L)) (isRational_zero P) fun n _ hn ih ↦ by
          rw [Finset.sum_insert hn]; exact (ha_rat n).mul (hπ_rat.zpow n) |>.add ih
      · exact Finset.induction_on (Finset.range N) (isRational_zero P) fun n _ hn ih ↦ by
          rw [Finset.sum_insert hn]; exact (ha_rat n).mul (hπ_rat.zpow n) |>.add ih
    have heq_y : (1 - π ^ L) * y = S_fin := by
      refine sub_eq_zero.mp (eq_zero_of_forall_mem_filtration_rat hπ fun M ↦ ?_)
      let M' := M + N + L
      have hM' := hy_filt M'
      have h1πL_int : (1 - π ^ L : P.Completion) ∈ P.completionPlace.filtration 0 := by
        have hord_pow := P.completionPlace.mem_filtration_ord (π ^ L)
        rw [P.completionPlace.ord_pow] at hord_pow
        exact P.completionPlace.mem_filtration_zero_iff.mpr (sub_mem (one_mem _)
          (P.completionPlace.mem_filtration_zero_iff.mp (P.completionPlace.filtration_antitone
            (mul_nonneg (Nat.cast_nonneg L) hπ.le) hord_pow)))
      have hmul := P.completionPlace.mul_mem_filtration h1πL_int hM'
      rw [zero_add] at hmul
      have hsum_id : (1 - π ^ L) * ∑ n ∈ Finset.range M', a n * π ^ (n : ℤ) =
          S_fin - ∑ n ∈ Finset.Ico (M + N) M', a n * π ^ (n + L) := by
        have h1 : ∑ n ∈ Finset.range M', a n * π ^ (n : ℤ) =
            (∑ n ∈ Finset.range (N + L), a n * π ^ n) +
              ∑ n ∈ Finset.Ico (N + L) M', a n * π ^ n := by
          rw [← Finset.sum_range_add_sum_Ico _ (by omega : N + L ≤ M')]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun n _ ↦ by rw [zpow_natCast])
            (Finset.sum_congr rfl fun n _ ↦ by rw [zpow_natCast])
        have h2 : π ^ L * ((∑ n ∈ Finset.range (N + L), a n * π ^ n) +
              ∑ n ∈ Finset.Ico (N + L) M', a n * π ^ n) =
            (π ^ L * ∑ n ∈ Finset.range N, a n * π ^ n) +
              ((∑ n ∈ Finset.Ico N (M + N), a n * π ^ (n + L)) +
                ∑ n ∈ Finset.Ico (M + N) M', a n * π ^ (n + L)) := by
          rw [← h1, show ∑ n ∈ Finset.range M', a n * π ^ (n : ℤ) =
              (∑ n ∈ Finset.range N, a n * π ^ n) + ∑ n ∈ Finset.Ico N M', a n * π ^ n by
            rw [← Finset.sum_range_add_sum_Ico _ (by omega : N ≤ M')]
            refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun n _ ↦ by rw [zpow_natCast])
              (Finset.sum_congr rfl fun n _ ↦ by rw [zpow_natCast])]
          rw [mul_add, Finset.mul_sum,
            ← Finset.sum_Ico_consecutive _ (by omega : N ≤ M + N) (by omega : M + N ≤ M'),
            mul_add, Finset.mul_sum, Finset.mul_sum]
          have hsum1 : ∑ n ∈ Finset.Ico N (M + N), π ^ L * (a n * π ^ n) =
              ∑ n ∈ Finset.Ico N (M + N), a n * π ^ (n + L) :=
            Finset.sum_congr rfl fun n _ ↦ by rw [pow_add]; ring
          have hsum2 : ∑ n ∈ Finset.Ico (M + N) M', π ^ L * (a n * π ^ n) =
              ∑ n ∈ Finset.Ico (M + N) M', a n * π ^ (n + L) :=
            Finset.sum_congr rfl fun n _ ↦ by rw [pow_add]; ring
          rw [hsum1, hsum2]
        have hshift : ∑ n ∈ Finset.Ico (N + L) M', a n * π ^ n =
            ∑ n ∈ Finset.Ico N (M + N), a n * π ^ (n + L) := by
          have hM'_eq : M' = (M + N) + L := by omega
          rw [hM'_eq, ← Finset.sum_Ico_add']
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [hperL n (Finset.mem_Ico.mp hn).1]
        rw [sub_mul, one_mul, h1, h2, hshift]; dsimp only [S_fin]; ring
      have htail : ∑ n ∈ Finset.Ico (M + N) M', a n * π ^ (n + L) ∈
          P.completionPlace.filtration ((M : ℤ) * P.completionPlace.ord π) := by
        refine Submodule.sum_mem _ fun n hn ↦ ?_
        have hn_ge : M + N ≤ n := (Finset.mem_Ico.mp hn).1
        refine P.completionPlace.filtration_antitone
          (mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr (by omega : M ≤ n + L)) hπ.le) ?_
        simpa only [zpow_natCast] using
          term_mem_filtration_rat (hΓ.subset_integers (ha_mem n)) ((n + L : ℕ) : ℤ)
      have hM'_le : P.completionPlace.filtration ((M' : ℤ) * P.completionPlace.ord π) ≤
          P.completionPlace.filtration ((M : ℤ) * P.completionPlace.ord π) :=
        P.completionPlace.filtration_antitone
          (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hπ.le)
      have hsub_eq : (1 - π ^ L) * y - S_fin =
          ((1 - π ^ L) * y - (1 - π ^ L) * ∑ n ∈ Finset.range M', a n * π ^ (n : ℤ)) -
            ∑ n ∈ Finset.Ico (M + N) M', a n * π ^ (n + L) := by
        rw [hsum_id]; ring
      rw [hsub_eq, ← mul_sub]
      exact (P.completionPlace.filtration _).sub_mem (hM'_le hmul) htail
    have hy_rat : IsRational P y := by
      have hy_eq : y = S_fin / (1 - π ^ L) := by
        rw [eq_div_iff h1πL_ne, mul_comm]; exact heq_y
      rw [hy_eq]
      exact hS_rat.div ((isRational_one P).sub (hπ_rat.zpow L))
    have hx_eq : x = π ^ m * y := by
      dsimp only [y]; rw [← mul_assoc, ← zpow_add₀ hπ0, add_neg_cancel, zpow_zero, one_mul]
    rw [hx_eq]
    exact (hπ_rat.zpow m).mul hy_rat

/-- If `π = P.completionEmbedding π₀` with `0 < P.ord π₀`, `[F : k(π₀)] = [P.Completion : k((π))]`,
`α₀ : Fin ((P.ord π₀).toNat * P.degree) → P.integers` has `k`-linearly independent reductions
modulo `π₀ P.integers`, and every element of a complete residue system `Γ` modulo `π` lies in the
`k[π₀]`-linear span of `α₀`, then `(Γ, π)` has Property A. -/
theorem hasPropertyA_of_subset_poly_span_of_card_eq (hF : IsFunctionField k F)
    {π₀ : F} (hπ₀ : 0 < P.ord π₀)
    {Γ : Set P.Completion} (hΓ : IsCompleteResidueSystem P Γ (P.completionEmbedding π₀))
    {α₀ : Fin ((P.ord π₀).toNat * P.degree) → P.integers}
    (hli₀ : LinearIndependent k fun i ↦ residueMkIntegers P π₀ (α₀ i))
    (heq : Module.finrank k⟮π₀⟯ F =
      Module.finrank (laurentSubfield P (P.ord_completionEmbedding π₀ ▸ hπ₀)) P.Completion)
    (hpoly : ∀ γ ∈ Γ, ∃ p : Fin ((P.ord π₀).toNat * P.degree) → k[X],
      γ = ∑ i, P.completionEmbedding (Polynomial.aeval π₀ (p i) * (α₀ i : F))) :
    HasPropertyA P Γ (P.completionEmbedding π₀) := by
  have := P.finiteDimensional_residueField hF
  have : FiniteDimensional k (IntegersModPi P π₀) :=
    P.finiteDimensional_quotient_filtration 0 (P.ord π₀)
  have hpos : 0 < (P.ord π₀).toNat * P.degree :=
    Nat.mul_pos (Int.lt_toNat.mpr hπ₀) (P.one_le_degree_of_isFunctionField hF)
  have : Nonempty (Fin ((P.ord π₀).toNat * P.degree)) := Fin.pos_iff_nonempty.mp hpos
  have hsp₀ : Submodule.span k (Set.range fun i ↦ residueMkIntegers P π₀ (α₀ i)) = ⊤ :=
    hli₀.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, finrank_integersModPi P hF hπ₀])
  exact hasPropertyA_of_subset_poly_span P hF hπ₀ hΓ hli₀ hsp₀ heq hpoly

/-- A complete residue system `(Γ, π)` in `P.Completion` with `0 < P.completionPlace.ord π` has
Property A if and only if `π` and every element of `Γ` are rational (`IsRational P`) and
`[F : k(π₀)] = [P.Completion : k((π))]` for `π = P.completionEmbedding π₀`. -/
theorem hasPropertyA_iff_isRational_and_finrank_eq (hF : IsFunctionField k F)
    {Γ : Set P.Completion} {π : P.Completion}
    (hπ : 0 < P.completionPlace.ord π) (hΓ : IsCompleteResidueSystem P Γ π) :
    HasPropertyA P Γ π ↔
      (IsRational P π ∧ ∀ γ ∈ Γ, IsRational P γ) ∧
        ∃ π₀ : F, 0 < P.ord π₀ ∧ P.completionEmbedding π₀ = π ∧
          Module.finrank k⟮π₀⟯ F = Module.finrank (laurentSubfield P hπ) P.Completion := by
  constructor
  · intro hA
    obtain ⟨hπ_rat, hΓ_rat⟩ := isRational_pi_and_mem_of_hasPropertyA hF hπ hΓ hA
    obtain ⟨π₀, rfl⟩ := Eq.mp (isRational_def P π) hπ_rat
    have hπ₀ : 0 < P.ord π₀ := by rwa [← P.ord_completionEmbedding]
    have hle := finrank_laurentSubfield_le_finrank_adjoin P hF hπ₀ hπ
    refine ⟨⟨Eq.mpr (isRational_def P _) ⟨π₀, rfl⟩, hΓ_rat⟩, π₀, hπ₀, rfl, le_antisymm ?_ hle⟩
    by_contra hlt; push Not at hlt
    exact not_hasPropertyA_of_finrank_gt P hF hπ₀ hΓ hΓ_rat hlt hA
  · rintro ⟨⟨_, hΓ_rat⟩, π₀, hπ₀, rfl, heq⟩
    classical
    let π : P.Completion := P.completionEmbedding π₀
    have hπ0 : π ≠ 0 := fun h ↦ by dsimp only [π] at h; simp [h] at hπ
    have := P.finiteDimensional_residueField hF
    have : FiniteDimensional k (IntegersModPi P π₀) :=
      P.finiteDimensional_quotient_filtration 0 (P.ord π₀)
    let bQ := Module.finBasis k (IntegersModPi P π₀)
    choose α₀ hα₀ using fun i ↦ residueMkIntegers_surjective π₀ (bQ i)
    have hli₀ : LinearIndependent k fun i ↦ residueMkIntegers P π₀ (α₀ i) := by
      simpa [hα₀] using bQ.linearIndependent
    have hsp₀ : Submodule.span k (Set.range fun i ↦ residueMkIntegers P π₀ (α₀ i)) = ⊤ := by
      have hr : (Set.range fun i ↦ residueMkIntegers P π₀ (α₀ i)) = Set.range bQ := by
        ext y; simp [hα₀]
      rw [hr]; exact bQ.span_eq
    let α : Fin (Module.finrank k (IntegersModPi P π₀)) → P.completionPlace.integers :=
      fun i ↦ P.completionIntegersEmbedding (α₀ i)
    have hli_c : LinearIndependent k fun i ↦ residueMkCompletion P π (α i) :=
      linearIndependent_residueMkCompletion_of_integers P hπ₀ hli₀
    have hsp_c : Submodule.span k (Set.range fun i ↦ residueMkCompletion P π (α i)) = ⊤ := by
      rw [eq_top_iff]; intro q _
      obtain ⟨u, rfl⟩ := residueMkCompletion_surjective π q
      let eQ := P.completionFiltrationQuotientEquiv 0 (P.ord π₀)
      obtain ⟨q₀, hq₀⟩ := eQ.surjective
        (Submodule.Quotient.mk ⟨u.1, P.completionPlace.mem_filtration_zero_iff.mpr u.2⟩)
      have hq₀_mem : q₀ ∈ Submodule.span k (Set.range fun i ↦ residueMkIntegers P π₀ (α₀ i)) :=
        hsp₀ ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp hq₀_mem
      let s₀ : P.integers :=
        ∑ i, ⟨algebraMap k F (c i), P.algebraMap_mem_integers _⟩ * α₀ i
      have heQ_s₀ : eQ (residueMkIntegers P π₀ s₀) =
          Submodule.Quotient.mk ⟨u.1, P.completionPlace.mem_filtration_zero_iff.mpr u.2⟩ := by
        rw [← hq₀, ← hc, residueMkIntegers_sum]
      have hdiff_s₀ : P.completionEmbedding (s₀ : F) - (u : P.Completion) ∈
          P.completionPlace.filtration (P.ord π₀) :=
        sub_mem_filtration_of_quotientEquiv_residueMkIntegers heQ_s₀
      have hsum_eq : ∑ i, c i • residueMkCompletion P π (α i) =
          residueMkCompletion P π u := by
        rw [residueMkCompletion_sum]
        have hsub0 : residueMkCompletion P π
            ((∑ i, ⟨algebraMap k P.Completion (c i),
              P.completionPlace.algebraMap_mem_integers _⟩ * α i) - u) = 0 := by
          rw [residueMkCompletion_eq_zero_iff P hπ,
            exists_mem_integers_mul_eq_iff_mem_filtration hπ]
          have hcoe_eq : ((∑ i, ⟨algebraMap k P.Completion (c i),
              P.completionPlace.algebraMap_mem_integers _⟩ * α i : P.completionPlace.integers) :
              P.Completion) = P.completionEmbedding (s₀ : F) := by
            simp [s₀, α, map_sum, map_mul, P.completionEmbedding.commutes]
          change ((∑ i, ⟨algebraMap k P.Completion (c i),
            P.completionPlace.algebraMap_mem_integers _⟩ * α i : P.completionPlace.integers) :
            P.Completion) - (u : P.Completion) ∈
            P.completionPlace.filtration (P.completionPlace.ord π)
          rw [hcoe_eq, P.ord_completionEmbedding]
          exact hdiff_s₀
        rw [residueMkCompletion_sub] at hsub0
        exact sub_eq_zero.mp hsub0
      rw [← hsum_eq]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ (c i) (Submodule.subset_span ⟨i, rfl⟩)
    let bL : Module.Basis (Fin (Module.finrank k (IntegersModPi P π₀)))
        (laurentSubfield P hπ) P.Completion :=
      Module.Basis.mk (linearIndependent_laurentPiEmbedding P hπ hli_c)
        (span_laurentPiEmbedding_eq_top P hπ hsp_c).ge
    have hbL_apply : ∀ i, bL i = (α i : P.Completion) := fun i ↦ Module.Basis.mk_apply _ _ i
    have hli_bL : LinearIndependent (laurentSubfield P hπ) fun i ↦ (α i : P.Completion) :=
      linearIndependent_laurentPiEmbedding P hπ hli_c
    have htr : Transcendental k π₀ := P.transcendental_of_ord_ne_zero hπ₀.ne'
    have : FiniteDimensional k⟮π₀⟯ F := hF.finiteDimensional_adjoin htr
    have hli_F : LinearIndependent k⟮π₀⟯ fun i ↦ (α₀ i : F) :=
      linearIndependent_adjoin_of_residue P hπ₀ hli₀
    have hcard_F : Fintype.card (Fin (Module.finrank k (IntegersModPi P π₀))) =
        Module.finrank k⟮π₀⟯ F := by
      rw [heq, Module.finrank_eq_card_basis bL]
    have : Nonempty (Fin (Module.finrank k (IntegersModPi P π₀))) := Fintype.card_pos_iff.mp
      (by have := Module.finrank_pos (R := k⟮π₀⟯) (M := F); omega)
    let bF : Module.Basis (Fin (Module.finrank k (IntegersModPi P π₀))) k⟮π₀⟯ F :=
      Module.Basis.mk hli_F (hli_F.span_eq_top_of_card_eq_finrank hcard_F).ge
    have hbF_apply : ∀ i, bF i = (α₀ i : F) := fun i ↦ Module.Basis.mk_apply _ _ i
    have hex_f : ∀ (γ : P.Completion) (_ : γ ∈ Γ)
        (i : Fin (Module.finrank k (IntegersModPi P π₀))),
        ∃ f : PowerSeries k, f.IsRational ∧
          powerSeriesPiEmbedding P hπ f = (bL.repr γ i : P.Completion) := by
      intro γ hγ i
      obtain ⟨γ₀, hγ₀⟩ := Eq.mp (isRational_def P γ) (hΓ_rat γ hγ)
      have hγ₀_sum : γ = ∑ j, P.completionEmbedding (bF.repr γ₀ j).1 * (α j : P.Completion) := by
        have h1 : γ₀ = ∑ j, (bF.repr γ₀ j).1 * (α₀ j : F) := by
          conv_lhs => rw [← bF.sum_repr γ₀]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Algebra.smul_def, hbF_apply]; rfl
        conv_lhs => rw [← hγ₀, h1, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_mul, P.completionIntegersEmbedding_apply]
      have hcoord_eq : (bL.repr γ i : P.Completion) =
          P.completionEmbedding (bF.repr γ₀ i).1 := by
        have hzero : ∑ j,
            (bL.repr γ j - ⟨P.completionEmbedding (bF.repr γ₀ j).1, by
              let M : IntermediateField k F :=
                ((laurentSubfield P hπ).toSubfield.comap P.completionEmbedding.toRingHom
                  ).toIntermediateField fun c ↦ by
                    change P.completionEmbedding (algebraMap k F c) ∈ laurentSubfield P hπ
                    rw [P.completionEmbedding.commutes]
                    exact (laurentSubfield P hπ).algebraMap_mem c
              have hπ₀M : π₀ ∈ M := adjoin_le_laurentSubfield P hπ
                (IntermediateField.subset_adjoin k ({π} : Set P.Completion) (Set.mem_singleton π))
              exact (IntermediateField.adjoin_simple_le_iff.mpr hπ₀M) (bF.repr γ₀ j).2⟩ :
              laurentSubfield P hπ) • (α j : P.Completion) = 0 := by
          have hsub : γ - ∑ j, P.completionEmbedding (bF.repr γ₀ j).1 * (α j : P.Completion) = 0 :=
            sub_eq_zero.mpr hγ₀_sum
          conv_lhs at hsub => lhs; rw [← bL.sum_repr γ]
          rw [← Finset.sum_sub_distrib] at hsub; convert hsub using 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sub_smul, Algebra.smul_def, Algebra.smul_def, hbL_apply]; rfl
        have hc0 := Fintype.linearIndependent_iff.mp hli_bL _ hzero
        exact sub_eq_zero.mp (congrArg Subtype.val (hc0 i))
      obtain ⟨f_ps, hf_ps⟩ := exists_powerSeries_coeffs_of_span_top P hπ hsp_c
        ⟨γ, hΓ.subset_integers hγ⟩
      have hcoord_ps : (bL.repr γ i : P.Completion) = powerSeriesPiEmbedding P hπ (f_ps i) := by
        have hzero : ∑ j,
            (bL.repr γ j - ⟨powerSeriesPiEmbedding P hπ (f_ps j),
              (mem_laurentSubfield_iff P hπ).mpr
                ⟨(f_ps j : LaurentSeries k), laurentPiEmbedding_coe_powerSeries P hπ (f_ps j)⟩⟩ :
              laurentSubfield P hπ) • (α j : P.Completion) = 0 := by
          have hsub : γ - ∑ j, powerSeriesPiEmbedding P hπ (f_ps j) * (α j : P.Completion) = 0 :=
            sub_eq_zero.mpr hf_ps
          conv_lhs at hsub => lhs; rw [← bL.sum_repr γ]
          rw [← Finset.sum_sub_distrib] at hsub; convert hsub using 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sub_smul, Algebra.smul_def, Algebra.smul_def, hbL_apply]; rfl
        have hc0 := Fintype.linearIndependent_iff.mp hli_bL _ hzero
        exact sub_eq_zero.mp (congrArg Subtype.val (hc0 i))
      refine ⟨f_ps i, ?_, hcoord_ps.symm⟩
      rw [← LaurentSeries.isRational_coe_powerSeries_iff,
        ← laurentPiEmbedding_mem_adjoin_iff P hπ, laurentPiEmbedding_coe_powerSeries,
        ← hcoord_ps, hcoord_eq]
      let M : IntermediateField k F :=
        ((IntermediateField.adjoin k ({π} : Set P.Completion)).toSubfield.comap
          P.completionEmbedding.toRingHom).toIntermediateField fun c ↦ by
            change P.completionEmbedding (algebraMap k F c) ∈
              IntermediateField.adjoin k ({π} : Set P.Completion)
            rw [P.completionEmbedding.commutes]
            exact (IntermediateField.adjoin k ({π} : Set P.Completion)).algebraMap_mem c
      have hπ₀M : π₀ ∈ M := IntermediateField.subset_adjoin k _ (Set.mem_singleton π)
      exact (IntermediateField.adjoin_simple_le_iff.mpr hπ₀M) (bF.repr γ₀ i).2
    have hΓ_fin : Γ.Finite := hΓ.finite hF hπ
    have : Fintype Γ := hΓ_fin.fintype
    choose f_γ hf_rat hf_eq using fun (q : Γ × Fin (Module.finrank k (IntegersModPi P π₀))) ↦
      hex_f q.1.1 q.1.2 q.2
    choose L_q hL_pos r_q hr_eq using fun q ↦
      exists_poly_mul_one_sub_X_pow_of_isRational (hf_rat q)
    let L : ℕ := ∏ q : Γ × Fin (Module.finrank k (IntegersModPi P π₀)), L_q q
    have hL_pos_all : 0 < L := Finset.prod_pos fun q _ ↦ hL_pos q
    have h1πL_ne : (1 - π ^ L : P.Completion) ≠ 0 := by
      intro h0; have h1 : π ^ L = 1 := (sub_eq_zero.mp h0).symm
      have hord := congrArg P.completionPlace.ord h1
      rw [P.completionPlace.ord_pow, P.completionPlace.ord_one] at hord
      have : (L : ℤ) * P.completionPlace.ord π > 0 := mul_pos (Nat.cast_pos.mpr hL_pos_all) hπ
      omega
    have h1πL_mem_int : (1 - π ^ L : P.Completion) ∈ P.completionPlace.integers :=
      sub_mem (one_mem _) (pow_mem (P.completionPlace.mem_filtration_zero_iff.mp
        (P.completionPlace.filtration_antitone hπ.le (P.completionPlace.mem_filtration_ord π))) L)
    have h1πL_unit : IsUnit (⟨1 - π ^ L, h1πL_mem_int⟩ : P.completionPlace.integers) := by
      have hord_pow : P.completionPlace.ord (π ^ L) = (L : ℤ) * P.completionPlace.ord π :=
        P.completionPlace.ord_pow π L
      have hord_lt : P.completionPlace.ord (1 : P.Completion) <
          P.completionPlace.ord (-(π ^ L)) := by
        rw [P.completionPlace.ord_one, P.completionPlace.ord_neg, hord_pow]
        exact mul_pos (Nat.cast_pos.mpr hL_pos_all) hπ
      have hmin := P.completionPlace.ord_add_eq_min_of_ord_ne one_ne_zero
        (neg_ne_zero.mpr (pow_ne_zero L hπ0)) (ne_of_lt hord_lt)
      have hord_eq : P.completionPlace.ord (1 - π ^ L) = 0 := by
        rw [sub_eq_add_neg, hmin, min_eq_left hord_lt.le, P.completionPlace.ord_one]
      exact (P.completionPlace.isUnit_iff_ord_eq_zero h1πL_ne).mpr hord_eq
    let Γ' : Set P.Completion := ((1 - π ^ L) * ·) '' Γ
    have hΓ'_crs : IsCompleteResidueSystem P Γ' π := by
      rw [isCompleteResidueSystem_def]
      refine ⟨?_, fun x hx ↦ ?_⟩
      · rintro _ ⟨γ, hγ, rfl⟩
        exact mul_mem h1πL_mem_int (hΓ.subset_integers hγ)
      · obtain ⟨u_inv, hu_inv⟩ := isUnit_iff_exists_inv.mp h1πL_unit
        have hu_inv_eq : (1 - π ^ L) * (u_inv : P.Completion) = 1 :=
          congrArg Subtype.val hu_inv
        obtain ⟨γ, ⟨hγ, u, hu, hdiff⟩, huniq⟩ :=
          (Eq.mp (isCompleteResidueSystem_def P Γ π) hΓ).2
            ((u_inv : P.Completion) * x) (mul_mem u_inv.2 hx)
        refine ⟨(1 - π ^ L) * γ, ⟨⟨γ, hγ, rfl⟩, (1 - π ^ L) * u,
          mul_mem h1πL_mem_int hu, ?_⟩, ?_⟩
        · have h1 := congrArg ((1 - π ^ L) * ·) hdiff
          rw [mul_sub, ← mul_assoc, hu_inv_eq, one_mul] at h1
          exact h1.trans (by ring)
        · rintro _ ⟨⟨γ', hγ', rfl⟩, u', hu', hdiff'⟩
          congr 1; apply huniq
          refine ⟨hγ', (u_inv : P.Completion) * u', mul_mem u_inv.2 hu', ?_⟩
          have h1 := congrArg ((u_inv : P.Completion) * ·) hdiff'
          rw [mul_sub, ← mul_assoc, mul_comm (u_inv : P.Completion) (1 - π ^ L),
            hu_inv_eq, one_mul] at h1
          exact h1.trans (by ring)
    have hΓ'_A : HasPropertyA P Γ' π := by
      refine hasPropertyA_of_subset_poly_span P hF hπ₀ hΓ'_crs hli₀ hsp₀ heq ?_
      rintro _ ⟨γ, hγ, rfl⟩
      refine ⟨fun i ↦ ∑ s ∈ Finset.range (L / L_q (⟨γ, hγ⟩, i)),
        (Polynomial.X ^ (s * L_q (⟨γ, hγ⟩, i))) * r_q (⟨γ, hγ⟩, i), ?_⟩
      have hγ_sum : γ = ∑ i, (bL.repr γ i : P.Completion) * (α i : P.Completion) := by
        conv_lhs => rw [← bL.sum_repr γ]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Algebra.smul_def, hbL_apply]; rfl
      have hleft : (1 - π ^ L) * γ =
          ∑ i, (1 - π ^ L) * (bL.repr γ i : P.Completion) * (α i : P.Completion) := by
        conv_lhs => rw [hγ_sum]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      dsimp only
      rw [hleft]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let q : Γ × Fin (Module.finrank k (IntegersModPi P π₀)) := (⟨γ, hγ⟩, i)
      have hdvd : L_q q ∣ L := Finset.dvd_prod_of_mem L_q (Finset.mem_univ q)
      have hgeom : (1 - π ^ L) * (bL.repr γ i : P.Completion) =
          P.completionEmbedding (Polynomial.aeval π₀
            (∑ s ∈ Finset.range (L / L_q q), Polynomial.X ^ (s * L_q q) * r_q q)) := by
        have hgeom_X : (1 - Polynomial.X ^ L : k[X]) =
            (∑ s ∈ Finset.range (L / L_q q), Polynomial.X ^ (s * L_q q)) *
              (1 - Polynomial.X ^ L_q q) := by
          have hid : ∀ m : ℕ, (1 - Polynomial.X ^ L_q q : k[X]) *
              ∑ s ∈ Finset.range m, Polynomial.X ^ (s * L_q q) =
                1 - Polynomial.X ^ (m * L_q q) := by
            intro m; induction m with
            | zero => simp
            | succ m ih =>
              rw [Finset.sum_range_succ, mul_add, ih, Nat.succ_mul, pow_add]; ring
          have hid' := hid (L / L_q q)
          rw [Nat.div_mul_cancel hdvd] at hid'
          rw [mul_comm, hid']
        have hpoly_coe : ((∑ s ∈ Finset.range (L / L_q q),
            Polynomial.X ^ (s * L_q q) * r_q q : k[X]) : PowerSeries k) =
            ∑ s ∈ Finset.range (L / L_q q),
              PowerSeries.X ^ (s * L_q q) * (r_q q : PowerSeries k) := by
          induction (L / L_q q) with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, Polynomial.coe_add, ih, Finset.sum_range_succ,
              Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
        have hsum_coe : ((∑ s ∈ Finset.range (L / L_q q),
            Polynomial.X ^ (s * L_q q) : k[X]) : PowerSeries k) =
            ∑ s ∈ Finset.range (L / L_q q), PowerSeries.X ^ (s * L_q q) := by
          induction (L / L_q q) with
          | zero => rw [Finset.range_zero, Finset.sum_empty, Polynomial.coe_zero, Finset.sum_empty]
          | succ m ih =>
            simp only [Finset.sum_range_succ, Polynomial.coe_add, ih, Polynomial.coe_pow,
              Polynomial.coe_X]
        rw [← hf_eq q, ← Polynomial.aeval_algHom_apply P.completionEmbedding π₀,
          ← powerSeriesPiEmbedding_coe_polynomial P hπ, hpoly_coe, map_sum]
        have hsum_rw : ∑ s ∈ Finset.range (L / L_q q),
            (powerSeriesPiEmbedding P hπ) (PowerSeries.X ^ (s * L_q q) * (r_q q : PowerSeries k)) =
            (powerSeriesPiEmbedding P hπ)
              ((∑ s ∈ Finset.range (L / L_q q), PowerSeries.X ^ (s * L_q q)) *
                ((1 - PowerSeries.X ^ L_q q) * f_γ q)) := by
          rw [Finset.sum_mul, map_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← hr_eq q, ← mul_assoc]
        have h1_coe : ((1 - Polynomial.X ^ L_q q : k[X]) : PowerSeries k) =
            1 - PowerSeries.X ^ L_q q := by
          rw [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X]
        rw [hsum_rw, ← hsum_coe, ← mul_assoc, ← h1_coe, ← Polynomial.coe_mul, ← hgeom_X,
          Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow, Polynomial.coe_X,
          map_mul, map_sub, map_one, map_pow, powerSeriesPiEmbedding_X]
      rw [hgeom, P.completionIntegersEmbedding_apply, ← map_mul]
    rw [hasPropertyA_iff_forall_isExpansionFrom hF hπ hΓ]
    intro x m a ha
    have ha_mem : ∀ n : ℕ, a n ∈ Γ :=
      ((isExpansionFrom_iff_forall_sub_mem_filtration hπ hΓ.subset_integers).mp ha).1
    let x' : P.Completion := (1 - π ^ L) * x
    let a' : ℕ → P.Completion := fun n ↦ (1 - π ^ L) * a n
    have ha'_exp : IsExpansionFrom P Γ' π m x' a' := by
      rw [isExpansionFrom_iff_forall_sub_mem_filtration hπ hΓ'_crs.subset_integers]
      refine ⟨fun n ↦ ⟨a n, ha_mem n, rfl⟩, fun N ↦ ?_⟩
      have h1πL_int : (1 - π ^ L : P.Completion) ∈ P.completionPlace.filtration 0 := by
        have hord_pow := P.completionPlace.mem_filtration_ord (π ^ L)
        rw [P.completionPlace.ord_pow] at hord_pow
        exact P.completionPlace.mem_filtration_zero_iff.mpr (sub_mem (one_mem _)
          (P.completionPlace.mem_filtration_zero_iff.mp (P.completionPlace.filtration_antitone
            (mul_nonneg (Nat.cast_nonneg L) hπ.le) hord_pow)))
      have hmul := P.completionPlace.mul_mem_filtration h1πL_int
        (isExpansionFrom_sub_sum_mem hπ hΓ.subset_integers ha N)
      rw [zero_add] at hmul; convert hmul using 1
      dsimp only [x', a']; rw [mul_sub, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun n _ ↦ by ring
    have hx_iff : IsRational P x ↔ IsRational P x' := by
      have hπ_rat : IsRational P π := Eq.mpr (isRational_def P π) ⟨π₀, rfl⟩
      have h1πL_rat : IsRational P (1 - π ^ L) :=
        (isRational_one P).sub (hπ_rat.zpow L)
      refine ⟨fun hx ↦ h1πL_rat.mul hx, fun hx' ↦ ?_⟩
      have heq_x : x = x' / (1 - π ^ L) := by
        dsimp only [x']; rw [mul_div_cancel_left₀ _ h1πL_ne]
      rw [heq_x]; exact hx'.div h1πL_rat
    have ha_iff : Function.IsEventuallyPeriodicSeq a ↔ Function.IsEventuallyPeriodicSeq a' :=
      (Function.IsEventuallyPeriodicSeq.comp_injective_iff
        (mul_right_injective₀ h1πL_ne)).symm
    rw [hx_iff, ha_iff]
    exact ((hasPropertyA_iff_forall_isExpansionFrom hF hπ hΓ'_crs).mp hΓ'_A) x' m a' ha'_exp

end PropertyACharacterization

section Examples

/-- The quadratic polynomial `X ^ 2 + X + 1` is irreducible over `ZMod 2`. -/
theorem irreducible_X_sq_add_X_add_one_F2 :
    Irreducible (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X]) := by
  have hdeg : (Polynomial.X ^ 2 + Polynomial.X + 1 : (ZMod 2)[X]).natDegree = 2 := by
    compute_degree!
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [hdeg]; decide
  · intro x
    rw [Polynomial.IsRoot.def]
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    fin_cases x <;> decide

/-- Concrete degree-`2` witness over `RatFunc (ZMod 2)`: at the `(X ^ 2 + X + 1)`-adic place `P`
with uniformizer `π₀ = X ^ 2 + X + 1`, `P.degree = 2`, `P.ord π₀ = 1`,
`[RatFunc (ZMod 2) : (ZMod 2)(π₀)] = [P.Completion : (ZMod 2)((π₀))] = 2`, and the polynomials of
degree `< 2` form a complete residue system with Property A. -/
theorem hasPropertyA_quadratic_irreducible_F2 :
    let q : (ZMod 2)[X] := Polynomial.X ^ 2 + Polynomial.X + 1
    let P : Place (ZMod 2) (RatFunc (ZMod 2)) :=
      Place.adicOfIrreducible irreducible_X_sq_add_X_add_one_F2
    let π₀ : RatFunc (ZMod 2) := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) q
    let Γ : Set P.Completion :=
      {γ | ∃ r : (ZMod 2)[X], r.natDegree < 2 ∧
        P.completionEmbedding (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) r) = γ}
    Irreducible q ∧
      P.degree = 2 ∧
      P.ord π₀ = 1 ∧
      (∃ hπ : 0 < P.completionPlace.ord (P.completionEmbedding π₀),
        Module.finrank (ZMod 2)⟮π₀⟯ (RatFunc (ZMod 2)) = 2 ∧
          Module.finrank (laurentSubfield P hπ) P.Completion = 2) ∧
      IsCompleteResidueSystem P Γ (P.completionEmbedding π₀) ∧
      HasPropertyA P Γ (P.completionEmbedding π₀) := by
  intro q P π₀ Γ
  classical
  have hq : Irreducible q := irreducible_X_sq_add_X_add_one_F2
  have hqdeg : q.natDegree = 2 := by dsimp only [q]; compute_degree!
  have hPdeg : P.degree = 2 := by
    dsimp only [P]
    rw [Place.degree_adicOfIrreducible hq, hqdeg]
  have hord : P.ord π₀ = 1 := by
    dsimp only [P, π₀]
    rw [Place.ord_adicOfIrreducible_algebraMap_irreducible hq hq,
      ite_eq_left_iff.mpr fun h ↦ (h Associated.rfl).elim]
  have hπ₀ : 0 < P.ord π₀ := by omega
  have hπ : 0 < P.completionPlace.ord (P.completionEmbedding π₀) := by
    rwa [P.ord_completionEmbedding]
  have hF : IsFunctionField (ZMod 2) (RatFunc (ZMod 2)) := TauCeti.IsFunctionField.ratFunc (ZMod 2)
  have hfin_F : Module.finrank (ZMod 2)⟮π₀⟯ (RatFunc (ZMod 2)) = 2 := by
    have hr := RatFunc.finrank_eq_max_natDegree π₀
    dsimp only [π₀] at hr
    rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, hqdeg, Polynomial.natDegree_one] at hr
    exact hr
  have hfin_C : Module.finrank (laurentSubfield P hπ) P.Completion = 2 := by
    rw [finrank_laurentSubfield P hF hπ, P.ord_completionEmbedding, hord, hPdeg]
    rfl
  have hpoly_int : ∀ r : (ZMod 2)[X],
      algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) r ∈ P.integers := fun r ↦ by
    by_contra hr
    exact Place.adicOfIrreducible_ne_infty hq
      (Place.exists_algebraMap_notMem_integers_iff_eq_infty.mp ⟨r, hr⟩)
  let ef : ℕ := (P.ord π₀).toNat * P.degree
  have hef : ef = 2 := by dsimp only [ef]; rw [hord, hPdeg]; rfl
  let α₀ : Fin ef → P.integers := fun i ↦
    ⟨algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) (Polynomial.X ^ (i : ℕ)), hpoly_int _⟩
  have hs_deg : ∀ c : Fin ef → ZMod 2,
      (∑ i : Fin ef, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree ≤ 1 := fun c ↦ by
    refine (Polynomial.natDegree_sum_le Finset.univ _).trans (Finset.sup_le fun i _ ↦ ?_)
    exact (Polynomial.natDegree_C_mul_X_pow_le (c i) (i : ℕ)).trans (by have := i.2; omega)
  have hli₀ : LinearIndependent (ZMod 2) fun i : Fin ef ↦ residueMkIntegers P π₀ (α₀ i) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let s : (ZMod 2)[X] := ∑ i : Fin ef, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
    have hs_eq : ((∑ i : Fin ef, ⟨algebraMap (ZMod 2) (RatFunc (ZMod 2)) (c i),
        P.algebraMap_mem_integers _⟩ * α₀ i : P.integers) : RatFunc (ZMod 2)) =
        algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) s := by
      dsimp only [s, α₀]
      conv_lhs => tactic => push_cast
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply (ZMod 2) (ZMod 2)[X] (RatFunc (ZMod 2))]
      push_cast; rfl
    have hs_filt : algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) s ∈ P.filtration (P.ord π₀) := by
      rw [residueMkIntegers_sum, residueMkIntegers_apply, Submodule.Quotient.mk_eq_zero] at hc
      have hc' : ((∑ i : Fin ef, ⟨algebraMap (ZMod 2) (RatFunc (ZMod 2)) (c i),
          P.algebraMap_mem_integers _⟩ * α₀ i : P.integers) : RatFunc (ZMod 2)) ∈
          P.filtration (P.ord π₀) := hc
      rwa [hs_eq] at hc'
    have hs0 : s = 0 := by
      by_contra hs_ne
      have hmap_ne : algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) s ≠ 0 :=
        RatFunc.algebraMap_ne_zero hs_ne
      have hord_pos : 0 < P.ord (algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) s) :=
        lt_of_lt_of_le hπ₀ ((P.mem_filtration_iff_le_ord hmap_ne).mp hs_filt)
      have hdvd : q ∣ s := by
        have hd := (Place.ord_adicOfIrreducible_pos_iff hq hmap_ne).mp hord_pos
        rwa [RatFunc.num_algebraMap] at hd
      have hle1 := Polynomial.natDegree_le_of_dvd hdvd hs_ne
      have hle2 := hs_deg c
      rw [hqdeg] at hle1
      dsimp only [s] at hle1
      omega
    intro i
    have hci : s.coeff (i : ℕ) = c i := by
      change (Polynomial.lcoeff (ZMod 2) (i : ℕ)) s = c i
      dsimp only [s]
      rw [map_sum]
      simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ (hj (Fin.ext h.symm)).elim, mul_zero])
        (fun hni ↦ (hni (Finset.mem_univ i)).elim)]
      simp
    rw [← hci, hs0, Polynomial.coeff_zero]
  obtain ⟨hΓ'_crs, hΓ'_A⟩ := hasPropertyA_of_linearIndependent_card_eq P hF hπ₀ hli₀
    (hfin_F.trans hfin_C.symm)
  have hΓ_eq : Γ = Set.range fun c : Fin ef → ZMod 2 ↦
      ∑ i : Fin ef, algebraMap (ZMod 2) P.Completion (c i) * P.completionEmbedding (α₀ i).1 := by
    ext γ
    constructor
    · rintro ⟨r, hr_deg, rfl⟩
      refine ⟨fun i ↦ r.coeff (i : ℕ), ?_⟩
      have hr_sum : r = ∑ i : Fin ef, Polynomial.C (r.coeff (i : ℕ)) * Polynomial.X ^ (i : ℕ) := by
        rw [Fin.sum_univ_eq_sum_range
          (fun j ↦ Polynomial.C (r.coeff j) * Polynomial.X ^ j), hef]
        exact Polynomial.as_sum_range_C_mul_X_pow' r hr_deg
      dsimp only [α₀]
      conv_rhs => rw [hr_sum]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_mul, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply (ZMod 2) (ZMod 2)[X] (RatFunc (ZMod 2)),
        P.completionEmbedding.commutes]
    · rintro ⟨c, rfl⟩
      let r : (ZMod 2)[X] := ∑ i : Fin ef, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)
      refine ⟨r, Nat.lt_succ_of_le (hs_deg c), ?_⟩
      dsimp only [r, α₀]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_mul, map_mul, ← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply (ZMod 2) (ZMod 2)[X] (RatFunc (ZMod 2)),
        P.completionEmbedding.commutes]
  rw [hΓ_eq]
  exact ⟨hq, hPdeg, hord, ⟨hπ, hfin_F, hfin_C⟩, hΓ'_crs, hΓ'_A⟩

/-- Concrete negative witness over `RatFunc (ZMod 2)`: at the `X`-adic place `P` with uniformizer
`π₀ = X ^ 2 + X`, `P.ord π₀ = 1`, `[P.Completion : (ZMod 2)((π₀))] = 1 < 2 =
[RatFunc (ZMod 2) : (ZMod 2)(π₀)]`, `{0, 1}` is a complete residue system modulo `π₀`, and no
complete residue system modulo `π₀` has Property A. -/
theorem not_hasPropertyA_X_adic_quadratic_F2 :
    let P : Place (ZMod 2) (RatFunc (ZMod 2)) :=
      Place.adicOfIrreducible (Polynomial.irreducible_X (R := ZMod 2))
    let π₀ : RatFunc (ZMod 2) :=
      algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) (Polynomial.X ^ 2 + Polynomial.X)
    P.ord π₀ = 1 ∧
      (∃ hπ : 0 < P.completionPlace.ord (P.completionEmbedding π₀),
        Module.finrank (laurentSubfield P hπ) P.Completion = 1 ∧
          Module.finrank (laurentSubfield P hπ) P.Completion <
            Module.finrank (ZMod 2)⟮π₀⟯ (RatFunc (ZMod 2))) ∧
      IsCompleteResidueSystem P (Set.range (algebraMap (ZMod 2) P.Completion))
        (P.completionEmbedding π₀) ∧
      ∀ Γ : Set P.Completion,
        IsCompleteResidueSystem P Γ (P.completionEmbedding π₀) →
          ¬ HasPropertyA P Γ (P.completionEmbedding π₀) := by
  intro P π₀
  classical
  have h1_neg : (-1 : ZMod 2) = 1 := rfl
  have hfac : (Polynomial.X ^ 2 + Polynomial.X : (ZMod 2)[X]) =
      Polynomial.X * (Polynomial.X - Polynomial.C 1) := by
    rw [sub_eq_add_neg, ← map_neg, h1_neg, map_one]; ring
  have hπ₀_mul : π₀ = RatFunc.X * (RatFunc.X - RatFunc.C 1) := by
    dsimp only [π₀]
    rw [hfac, map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
  have hnot_assoc : ¬ Associated (Polynomial.X : (ZMod 2)[X]) (Polynomial.X - Polynomial.C 1) := by
    intro hassoc
    have hdvd : (Polynomial.X : (ZMod 2)[X]) ∣ Polynomial.X - Polynomial.C 1 := hassoc.dvd
    obtain ⟨t, ht⟩ := hdvd
    have hev := congrArg (Polynomial.eval 0) ht
    simp at hev
  have hX1_ne : (RatFunc.X - RatFunc.C 1 : RatFunc (ZMod 2)) ≠ 0 :=
    TauCeti.RatFunc.X_sub_C_ne_zero (1 : ZMod 2)
  have hord : P.ord π₀ = 1 := by
    rw [hπ₀_mul, P.ord_mul RatFunc.X_ne_zero hX1_ne]
    dsimp only [P]
    have hord2 : (Place.adicOfIrreducible (Polynomial.irreducible_X (R := ZMod 2))).ord
        (RatFunc.X - RatFunc.C 1) = 0 := by
      rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub,
        Place.ord_adicOfIrreducible_algebraMap_irreducible Polynomial.irreducible_X
          (Polynomial.irreducible_X_sub_C 1),
        ite_eq_right_iff.mpr fun h ↦ (hnot_assoc h).elim]
    rw [Place.ord_adicOfIrreducible_X_self, hord2, add_zero]
  have hπ₀_pos : 0 < P.ord π₀ := by omega
  let π : P.Completion := P.completionEmbedding π₀
  have hπ : 0 < P.completionPlace.ord π := by
    dsimp only [π]
    rwa [P.ord_completionEmbedding]
  have hF : IsFunctionField (ZMod 2) (RatFunc (ZMod 2)) := TauCeti.IsFunctionField.ratFunc (ZMod 2)
  have hPdeg : P.degree = 1 := by
    dsimp only [P]
    rw [Place.degree_adicOfIrreducible, Polynomial.natDegree_X]
  have hfin_C : Module.finrank (laurentSubfield P hπ) P.Completion = 1 := by
    rw [finrank_laurentSubfield P hF hπ]
    dsimp only [π]
    rw [P.ord_completionEmbedding, hord, hPdeg]
    rfl
  have hpdeg : (Polynomial.X ^ 2 + Polynomial.X : (ZMod 2)[X]).natDegree = 2 := by
    compute_degree!
  have hfin_F : Module.finrank (ZMod 2)⟮π₀⟯ (RatFunc (ZMod 2)) = 2 := by
    have hr := RatFunc.finrank_eq_max_natDegree π₀
    dsimp only [π₀] at hr
    rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, hpdeg, Polynomial.natDegree_one] at hr
    exact hr
  have hcrs_01 : IsCompleteResidueSystem P (Set.range (algebraMap (ZMod 2) P.Completion)) π := by
    have := P.finiteDimensional_residueField hF
    have := P.residueFieldEquivCompletion.toLinearEquiv.finiteDimensional
    have : FiniteDimensional (ZMod 2) (CompletionModPi P π) :=
      P.completionPlace.finiteDimensional_quotient_filtration 0 (P.completionPlace.ord π)
    have hfrQ : Module.finrank (ZMod 2) (CompletionModPi P π) = 1 := by
      rw [finrank_completionModPi P hF hπ]
      dsimp only [π]
      rw [P.ord_completionEmbedding, hord, hPdeg]
      rfl
    have hres1_ne : residueMkCompletion P π 1 ≠ 0 := by
      intro h0
      obtain ⟨v, hv, hv_eq⟩ := (residueMkCompletion_eq_zero_iff P hπ 1).mp h0
      have hv_ne : v ≠ 0 := fun hv0 ↦ by simp [hv0] at hv_eq
      have hπ_ne : π ≠ 0 := fun hp0 ↦ by simp [hp0] at hπ
      have hord1 := congrArg P.completionPlace.ord hv_eq
      change P.completionPlace.ord (1 : P.Completion) = P.completionPlace.ord (π * v) at hord1
      rw [P.completionPlace.ord_one, P.completionPlace.ord_mul hπ_ne hv_ne] at hord1
      have hv_nn := P.completionPlace.mem_integers_iff_ord_nonneg.mp hv
      omega
    have hli1 : LinearIndependent (ZMod 2) (fun _ : Fin 1 ↦ residueMkCompletion P π 1) := by
      refine Fintype.linearIndependent_iff.mpr fun c hc i ↦ ?_
      fin_cases i
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hc
      exact (smul_eq_zero.mp hc).resolve_right hres1_ne
    have hsp1 : Submodule.span (ZMod 2)
        (Set.range fun _ : Fin 1 ↦ residueMkCompletion P π 1) = ⊤ :=
      hli1.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hfrQ])
    rw [isCompleteResidueSystem_def]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rintro _ ⟨c, rfl⟩
      exact P.completionPlace.algebraMap_mem_integers c
    · have hmem : residueMkCompletion P π ⟨x, hx⟩ ∈
          Submodule.span (ZMod 2) (Set.range fun _ : Fin 1 ↦ residueMkCompletion P π 1) :=
        hsp1 ▸ Submodule.mem_top
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mp hmem
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hc
      have hdiff0 : residueMkCompletion P π
          (⟨x, hx⟩ - ⟨algebraMap (ZMod 2) P.Completion (c 0),
            P.completionPlace.algebraMap_mem_integers _⟩) = 0 := by
        have hc_mk : c 0 • residueMkCompletion P π 1 =
            residueMkCompletion P π ⟨algebraMap (ZMod 2) P.Completion (c 0),
              P.completionPlace.algebraMap_mem_integers _⟩ := by
          have hs := residueMkCompletion_sum (P := P) {0} π c (fun _ : Fin 1 ↦ 1)
          simpa using hs
        rw [residueMkCompletion_sub, ← hc_mk, hc, sub_self]
      obtain ⟨u, hu, hdiff⟩ := (residueMkCompletion_eq_zero_iff P hπ _).mp hdiff0
      refine ⟨algebraMap (ZMod 2) P.Completion (c 0), ⟨⟨c 0, rfl⟩, u, hu, hdiff⟩, ?_⟩
      rintro _ ⟨⟨c', rfl⟩, u', hu', hdiff'⟩
      congr 1
      by_contra hne
      have hsub_ne : algebraMap (ZMod 2) P.Completion (c' - c 0) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap (ZMod 2) P.Completion).injective).mpr (sub_ne_zero.mpr hne)
      have heq_mul : algebraMap (ZMod 2) P.Completion (c' - c 0) = π * (u - u') := by
        rw [map_sub]
        change x - algebraMap (ZMod 2) P.Completion (c 0) = π * u at hdiff
        linear_combination hdiff - hdiff'
      have hu_ne : u - u' ≠ 0 := fun h0 ↦ hsub_ne (by rw [heq_mul, h0, mul_zero])
      have hπ_ne : π ≠ 0 := fun h0 ↦ by simp [h0] at hπ
      have hord_c := congrArg P.completionPlace.ord heq_mul
      rw [P.completionPlace.ord_algebraMap,
        P.completionPlace.ord_mul hπ_ne hu_ne] at hord_c
      have hu_nn := P.completionPlace.mem_integers_iff_ord_nonneg.mp (sub_mem hu hu')
      omega
  refine ⟨hord, ⟨hπ, hfin_C, by omega⟩, hcrs_01, fun Γ hΓ hA ↦ ?_⟩
  obtain ⟨-, π₀', _, hπ₀'_eq, hfr_eq⟩ :=
    (hasPropertyA_iff_isRational_and_finrank_eq P hF hπ hΓ).mp hA
  have hπ₀'_same : π₀' = π₀ := P.completionEmbedding.injective hπ₀'_eq
  subst hπ₀'_same
  omega

end Examples

end Place

end Papers.arxiv_2404_09175
