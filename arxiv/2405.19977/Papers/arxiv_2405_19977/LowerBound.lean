module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Dütting, Federico Fusco, Silvio
   Lattanzi, Ashkan Norouzi-Fard, Morteza Zadimoghaddam, "Consistent Submodular Maximization",
   arXiv:2405.19977, https://arxiv.org/abs/2405.19977. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19977.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Impossibility Result for Consistent Deterministic Submodular Maximization

This module formalizes Section 3 (`sec:lower_bound`, Theorem `thm:2_deterministic`) of
*Consistent Submodular Maximization* (`arXiv:2405.19977`): for any constant `C : ℕ` and precision
parameter `ε ∈ (0, 1)`, no `C`-consistent deterministic online algorithm maintains a
`(2 - ε)`-approximation for monotone submodular maximization under a cardinality constraint.

The hard instance is an unweighted covering function
(`Cslib.Algorithms.Lean.Submodular.weightedCoverage`) over the ground set `Fin (2 * k)` whose
universe consists of all subsets of cardinality `1` or `k`.

## Main definitions

* `Papers.arxiv_2405_19977.unweightedCoverage`: unweighted set-coverage objective on `Finset U`.
* `Papers.arxiv_2405_19977.lowerBoundUniverse`: subsets of `Fin (2 * k)` of cardinality `1`
  or `k`.
* `Papers.arxiv_2405_19977.singletonStream`: stream of all `2 * k` singletons in `Fin (2 * k)`.

## Main results

* `Papers.arxiv_2405_19977.no_consistent_lt_two_approx`: Theorem `thm:2_deterministic` for any
  deterministic online algorithm `List _ → Finset _`.
* `Papers.arxiv_2405_19977.no_consistent_streaming_lt_two_approx`: Theorem `thm:2_deterministic`
  instantiated for `Cslib.Streaming.Algorithm`.
-/

public section

namespace Papers.arxiv_2405_19977

open Cslib.Algorithms.Lean.Submodular

/-! ## Unweighted covering instance -/

/-- Unweighted set-coverage function `f S = |⋃_{s ∈ S} s|` as a real-valued `weightedCoverage`. -/
def unweightedCoverage {U : Type*} [DecidableEq U] (S : Finset (Finset U)) : ℝ :=
  weightedCoverage id (fun _ : U ↦ (1 : ℝ)) S

/-- `unweightedCoverage` evaluates to the cardinality of the covered union. -/
theorem unweightedCoverage_eq_card {U : Type*} [DecidableEq U] (S : Finset (Finset U)) :
    unweightedCoverage S = ((S.biUnion id).card : ℝ) := by
  simp only [unweightedCoverage, weightedCoverage, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- `unweightedCoverage` is normalized (`f ∅ = 0`). -/
@[simp] theorem unweightedCoverage_empty {U : Type*} [DecidableEq U] :
    unweightedCoverage (∅ : Finset (Finset U)) = 0 :=
  weightedCoverage_empty id (fun _ : U ↦ (1 : ℝ))

/-- `unweightedCoverage` is monotone. -/
theorem monotone_unweightedCoverage {U : Type*} [DecidableEq U] :
    Monotone (unweightedCoverage (U := U)) :=
  monotone_weightedCoverage id (fun _ ↦ zero_le_one)

/-- `unweightedCoverage` is submodular. -/
theorem isSubmodular_unweightedCoverage {U : Type*} [DecidableEq U] :
    IsSubmodular (unweightedCoverage (U := U)) :=
  isSubmodular_weightedCoverage id (fun _ ↦ zero_le_one)

/-- The lower-bound universe `V` consisting of all subsets of `Fin (2 * k)` of size `1` or `k`. -/
def lowerBoundUniverse (k : ℕ) : Finset (Finset (Fin (2 * k))) :=
  Finset.univ.filter (fun A : Finset (Fin (2 * k)) ↦ A.card = 1 ∨ A.card = k)

/-- The initial prefix stream `{0}, {1}, ..., {2k - 1}` of all singletons of `Fin (2 * k)`. -/
def singletonStream (k : ℕ) : List (Finset (Fin (2 * k))) :=
  (List.finRange (2 * k)).map (fun g ↦ {g})

private theorem singletonStream_length (k : ℕ) : (singletonStream k).length = 2 * k := by
  simp only [singletonStream, List.length_map, List.length_finRange]

private theorem singletonStream_nodup (k : ℕ) : (singletonStream k).Nodup := by
  refine (List.nodup_finRange (2 * k)).map ?_
  intro a b hab
  exact Finset.singleton_injective hab

private theorem mem_singletonStream_iff {k : ℕ} {s : Finset (Fin (2 * k))} :
    s ∈ singletonStream k ↔ ∃ g : Fin (2 * k), s = {g} := by
  simp only [singletonStream, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g, rfl⟩

private theorem singletonStream_mem_universe {k : ℕ} {s : Finset (Fin (2 * k))}
    (hs : s ∈ singletonStream k) : s ∈ lowerBoundUniverse k := by
  obtain ⟨g, rfl⟩ := mem_singletonStream_iff.mp hs
  simp only [lowerBoundUniverse, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.card_singleton, true_or]

private theorem card_biUnion_of_singletons {U : Type*} [DecidableEq U]
    {S : Finset (Finset U)} (hS : ∀ s ∈ S, s.card = 1) :
    (S.biUnion id).card ≤ S.card := by
  calc
    (S.biUnion id).card ≤ ∑ s ∈ S, s.card := Finset.card_biUnion_le
    _ = ∑ _s ∈ S, 1 := Finset.sum_congr rfl fun s hs ↦ hS s hs
    _ = S.card := by simp

/-! ## Lower-bound proof (`thm:2_deterministic`) -/

/-- **Theorem 3.1 (`thm:2_deterministic`)**: For any constant `C : ℕ` and precision parameter
`ε ∈ (0, 1)`, there is a covering instance `(k, V, f)` with `0 < k` and normalized monotone
submodular `f` on which no deterministic online algorithm can be simultaneously feasible,
`C`-consistent, and a `(2 - ε)`-approximation across all duplicate-free streams over `V`. -/
theorem no_consistent_lt_two_approx (C : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (k : ℕ) (_ : 0 < k) (V : Finset (Finset (Fin (2 * k))))
      (f : Finset (Finset (Fin (2 * k))) → ℝ),
      f ∅ = 0 ∧ Monotone f ∧ IsSubmodular f ∧
      ∀ alg : List (Finset (Fin (2 * k))) → Finset (Finset (Fin (2 * k))),
        (∀ stream : List (Finset (Fin (2 * k))),
          stream.Nodup → (∀ x ∈ stream, x ∈ V) →
          IsOnlineFeasible k alg stream ∧ IsConsistentOn C alg stream ∧
          IsApproxOn f k (2 - ε) alg stream) → False := by
  -- Step 1: Choose `k ≥ 2` large enough so `(2 - ε) * (k + C) < 2 * k - 1`.
  let k : ℕ := max 2 (Nat.ceil ((2 * (C : ℝ) + 1) / ε) + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hkpos : 0 < k := by omega
  refine ⟨k, hkpos, lowerBoundUniverse k, unweightedCoverage,
    unweightedCoverage_empty, monotone_unweightedCoverage, isSubmodular_unweightedCoverage, ?_⟩
  intro alg halg
  -- Step 2: Observe `S = alg (singletonStream k)` on the prefix of all `2k` singletons.
  let s₀ := singletonStream k
  let S := alg s₀
  have hs₀_props := halg s₀ (singletonStream_nodup k) fun x hx ↦ singletonStream_mem_universe hx
  have hS_feas : IsFeasibleOn k s₀.toFinset S := by
    have h := hs₀_props.1.apply le_rfl
    simpa only [List.take_length] using h
  have hS_singletons : ∀ s ∈ S, s.card = 1 := by
    intro s hs
    obtain ⟨g, rfl⟩ := mem_singletonStream_iff.mp (List.mem_toFinset.mp (hS_feas.subset hs))
    exact Finset.card_singleton g
  let U : Finset (Fin (2 * k)) := S.biUnion id
  have hU_card : U.card ≤ k := (card_biUnion_of_singletons hS_singletons).trans hS_feas.card_le
  -- Step 3: Extend `U` to a `k`-element set `A ⊆ Fin (2 * k)` and append `A` to `s₀`.
  have hcompl_card : k - U.card ≤ (Finset.univ \ U).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨E, hE_sub, hE_card⟩ := Finset.exists_subset_card_eq hcompl_card
  let A : Finset (Fin (2 * k)) := U ∪ E
  have hUE_disj : Disjoint U E :=
    Disjoint.mono_right hE_sub Finset.disjoint_sdiff
  have hA_card : A.card = k := by
    rw [Finset.card_union_of_disjoint hUE_disj, hE_card]
    omega
  have hA_not_s₀ : A ∉ s₀ := by
    intro hA_mem
    obtain ⟨g, hg⟩ := mem_singletonStream_iff.mp hA_mem
    have : A.card = 1 := by rw [hg, Finset.card_singleton]
    omega
  have hA_mem_V : A ∈ lowerBoundUniverse k := by
    simp only [lowerBoundUniverse, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr hA_card
  let stream := s₀ ++ [A]
  have hstream_nodup : stream.Nodup :=
    List.nodup_append.mpr ⟨singletonStream_nodup k, List.nodup_singleton A,
      fun x hx y hy hxy ↦ hA_not_s₀ (by rw [← List.mem_singleton.mp hy, ← hxy]; exact hx)⟩
  have hstream_sub : ∀ x ∈ stream, x ∈ lowerBoundUniverse k := by
    intro x hx
    rcases List.mem_append.mp hx with hx₀ | hxA
    · exact singletonStream_mem_universe hx₀
    · rw [List.mem_singleton.mp hxA]
      exact hA_mem_V
  have hstream_props := halg stream hstream_nodup hstream_sub
  have hlen : stream.length = 2 * k + 1 := by
    simp only [stream, s₀, List.length_append, List.length_singleton, singletonStream_length]
  have htake_prev : stream.take (2 * k) = s₀ := by
    change (s₀ ++ [A]).take (2 * k) = s₀
    rw [List.take_append_of_le_length (by rw [singletonStream_length]),
      List.take_of_length_le (by rw [singletonStream_length])]
  have htake_full : stream.take (2 * k + 1) = stream := by
    rw [← hlen, List.take_length]
  -- Step 4: Lower-bound `OPT_{2k+1}` by `2k - 1` using `A` and `k - 1` outside singletons.
  have hA_compl_card : k - 1 ≤ (Finset.univ \ A).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hA_card]
    omega
  obtain ⟨G', hG'_sub, hG'_card⟩ := Finset.exists_subset_card_eq hA_compl_card
  let T : Finset (Finset (Fin (2 * k))) := insert A (G'.image (fun g ↦ {g}))
  have hT_sub : T ⊆ stream.toFinset := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact List.mem_toFinset.mpr (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
    · obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hx'
      exact List.mem_toFinset.mpr
        (List.mem_append.mpr (Or.inl (mem_singletonStream_iff.mpr ⟨g, rfl⟩)))
  have hT_card : T.card ≤ k := by
    calc
      T.card ≤ (G'.image (fun g ↦ ({g} : Finset (Fin (2 * k))))).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ G'.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = k := by rw [hG'_card]; omega
  have hT_biUnion : T.biUnion id = A ∪ G' := by
    ext g
    simp only [T, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, id_eq,
      Finset.mem_union]
    constructor
    · rintro ⟨x, rfl | ⟨g', hg', rfl⟩, hgx⟩
      · exact Or.inl hgx
      · rw [Finset.mem_singleton.mp hgx]
        exact Or.inr hg'
    · rintro (hgA | hgG')
      · exact ⟨A, Or.inl rfl, hgA⟩
      · exact ⟨{g}, Or.inr ⟨g, hgG', rfl⟩, Finset.mem_singleton_self g⟩
  have hAG'_disj : Disjoint A G' :=
    Disjoint.mono_right hG'_sub Finset.disjoint_sdiff
  have hopt_ge : (2 * k - 1 : ℝ) ≤ optValue unweightedCoverage k stream.toFinset := by
    have hcov : unweightedCoverage T = (2 * k - 1 : ℝ) := by
      rw [unweightedCoverage_eq_card, hT_biUnion, Finset.card_union_of_disjoint hAG'_disj,
        hA_card, hG'_card]
      have hnat : k + (k - 1) = 2 * k - 1 := by omega
      rw [hnat, Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [← hcov]
    exact le_optValue hT_sub hT_card
  -- Step 5: Upper-bound `f (alg stream)` by `k + C` using `C`-consistency.
  let S' := alg stream
  have hS'_feas : IsFeasibleOn k stream.toFinset S' := by
    have h := hstream_props.1.apply le_rfl
    simpa only [List.take_length] using h
  have hcons : (S' \ S).card ≤ C := by
    have h := hstream_props.2.1.apply (t := 2 * k) (by omega) (by omega)
    simpa only [htake_full, htake_prev] using h
  have hS'_le : unweightedCoverage S' ≤ (k : ℝ) + (C : ℝ) := by
    rw [unweightedCoverage_eq_card]
    have hcard_le : (S'.biUnion id).card ≤ k + C := by
      by_cases hAS' : A ∈ S'
      · have hbi_sub : S'.biUnion id ⊆ A ∪ ((S' \ S).erase A).biUnion id := by
          intro g hg
          obtain ⟨s, hsS', hgs⟩ := Finset.mem_biUnion.mp hg
          by_cases hsA : s = A
          · exact Finset.mem_union_left _ (hsA ▸ hgs)
          · by_cases hsS : s ∈ S
            · have hgU : g ∈ U := Finset.mem_biUnion.mpr ⟨s, hsS, hgs⟩
              exact Finset.mem_union_left _ (Finset.mem_union_left _ hgU)
            · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨s, ?_, hgs⟩)
              exact Finset.mem_erase.mpr ⟨hsA, Finset.mem_sdiff.mpr ⟨hsS', hsS⟩⟩
        have hrem_single : ∀ s ∈ (S' \ S).erase A, s.card = 1 := by
          intro s hs
          have hneA : s ≠ A := (Finset.mem_erase.mp hs).1
          have hs_stream : s ∈ stream :=
            List.mem_toFinset.mp
              (hS'_feas.subset (Finset.mem_sdiff.mp (Finset.mem_erase.mp hs).2).1)
          have hs_s₀ : s ∈ s₀ := by
            rcases List.mem_append.mp hs_stream with h | h
            · exact h
            · exact (hneA (List.mem_singleton.mp h)).elim
          obtain ⟨g, rfl⟩ := mem_singletonStream_iff.mp hs_s₀
          exact Finset.card_singleton g
        calc
          (S'.biUnion id).card
              ≤ (A ∪ ((S' \ S).erase A).biUnion id).card := Finset.card_le_card hbi_sub
          _ ≤ A.card + (((S' \ S).erase A).biUnion id).card := Finset.card_union_le _ _
          _ ≤ k + ((S' \ S).erase A).card := by
                rw [hA_card]
                exact Nat.add_le_add_left (card_biUnion_of_singletons hrem_single) k
          _ ≤ k + (S' \ S).card := Nat.add_le_add_left (Finset.card_erase_le) k
          _ ≤ k + C := Nat.add_le_add_left hcons k
      · have hS'_single : ∀ s ∈ S', s.card = 1 := by
          intro s hs
          have hs_stream : s ∈ stream := List.mem_toFinset.mp (hS'_feas.subset hs)
          have hs_s₀ : s ∈ s₀ := by
            rcases List.mem_append.mp hs_stream with h | h
            · exact h
            · exact (hAS' (List.mem_singleton.mp h ▸ hs)).elim
          obtain ⟨g, rfl⟩ := mem_singletonStream_iff.mp hs_s₀
          exact Finset.card_singleton g
        calc
          (S'.biUnion id).card ≤ S'.card := card_biUnion_of_singletons hS'_single
          _ ≤ k := hS'_feas.card_le
          _ ≤ k + C := Nat.le_add_right k C
    exact_mod_cast hcard_le
  -- Step 6: Derive the contradiction with `(2 - ε)`-approximation at `t = 2k + 1`.
  have happrox : optValue unweightedCoverage k stream.toFinset ≤
      (2 - ε) * unweightedCoverage S' := by
    have h := hstream_props.2.2.apply (t := 2 * k + 1) (by omega) (by omega)
    simpa only [htake_full] using h
  have hk_large : (2 * (C : ℝ) + 1) / ε < (k : ℝ) := by
    have hceil : (2 * (C : ℝ) + 1) / ε ≤ (Nat.ceil ((2 * (C : ℝ) + 1) / ε) : ℝ) :=
      Nat.le_ceil _
    have hlt : (Nat.ceil ((2 * (C : ℝ) + 1) / ε) : ℝ) <
        ((Nat.ceil ((2 * (C : ℝ) + 1) / ε) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_succ_self _
    have hle_nat : Nat.ceil ((2 * (C : ℝ) + 1) / ε) + 1 ≤ k :=
      le_max_right 2 (Nat.ceil ((2 * (C : ℝ) + 1) / ε) + 1)
    have hle : ((Nat.ceil ((2 * (C : ℝ) + 1) / ε) + 1 : ℕ) : ℝ) ≤ (k : ℝ) :=
      Nat.cast_le.mpr hle_nat
    linarith
  have hmul : 2 * (C : ℝ) + 1 < ε * (k : ℝ) := by
    have h := (div_lt_iff₀ hε0).mp hk_large
    linarith
  have h2me_nonneg : (0 : ℝ) ≤ 2 - ε := by linarith
  have hbound : (2 - ε) * unweightedCoverage S' ≤ (2 - ε) * ((k : ℝ) + (C : ℝ)) :=
    mul_le_mul_of_nonneg_left hS'_le h2me_nonneg
  have hC_nonneg : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
  have hεC_nonneg : 0 ≤ ε * (C : ℝ) := mul_nonneg hε0.le hC_nonneg
  nlinarith

/-- Corollary of `no_consistent_lt_two_approx` stated directly for `Cslib.Streaming.Algorithm`. -/
theorem no_consistent_streaming_lt_two_approx (C : ℕ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (k : ℕ) (_ : 0 < k) (V : Finset (Finset (Fin (2 * k))))
      (f : Finset (Finset (Fin (2 * k))) → ℝ),
      f ∅ = 0 ∧ Monotone f ∧ IsSubmodular f ∧
      ∀ {σ : Type*} (A : Cslib.Streaming.Algorithm σ (Finset (Fin (2 * k)))
        (Finset (Finset (Fin (2 * k))))),
        (∀ stream : List (Finset (Fin (2 * k))),
          stream.Nodup → (∀ x ∈ stream, x ∈ V) →
          IsOnlineFeasible k A.run stream ∧ IsConsistentOn C A.run stream ∧
          IsApproxOn f k (2 - ε) A.run stream) → False := by
  obtain ⟨k, hk, V, f, hf0, hmono, hsub, hno⟩ := no_consistent_lt_two_approx C hε0 hε1
  exact ⟨k, hk, V, f, hf0, hmono, hsub, fun A hA ↦ hno A.run hA⟩

end Papers.arxiv_2405_19977
