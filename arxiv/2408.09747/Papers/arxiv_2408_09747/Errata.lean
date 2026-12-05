module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Samanta, S. Jana, S. Kar, "Quotient of
   Topological Ternary Semigroup", arXiv:2408.09747, https://arxiv.org/abs/2408.09747v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Papers.arxiv_2408_09747.ReesQuotient

import Mathlib.Order.Filter.Ultrafilter.Cardinality
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Formal Errata Counterexamples for Section 3 of `arXiv:2408.09747`

This module constructs three formal Lean counterexamples demonstrating the exact boundary
hypotheses in Section 3 (lines 274–324) of S. Samanta, S. Jana, and S. Kar, *Quotient of Topological
Ternary Semigroup* (`arXiv:2408.09747`), under standard Lean axioms:

1. `ErrataFanPoint` and `errataFanIdeal`: counterexample to the un-repaired `(a) → (b)` direction
   of Theorem `\ref{T: th2}` (lines 313–318) and Behnam's Theorem (lines 305–309) when the ambient
   space `S` is neither regular nor compactly coherent. Here `ErrataFanPoint` is a Hausdorff
   topological ternary (and binary) semigroup, `errataFanIdeal` is a regular closed ideal,
   `ReesQuotient ErrataFanPoint errataFanIdeal` is a Hausdorff $k_w$-space (homeomorphic to the
   countable sequential fan $S_\omega$), yet `¬ HasKwDecomposition ErrataFanPoint errataFanIdeal`.
2. `ErrataUSpace errataUltrafilterSet` and `errataUltrafilterIdeal errataUltrafilterSet`:
   counterexample to the un-repaired theorem at line 320 (lines 320–324) of `main.tex`. Here
   `S' := ErrataUSpace errataUltrafilterSet` is a zero-dimensional regular Hausdorff topological
   ternary semigroup, `I' := errataUltrafilterIdeal errataUltrafilterSet` is a regular closed
   ternary ideal, `ReesQuotient S' I'` is a compact Hausdorff (hence $k_w$) space, and
   `HasKwDecomposition S' I'` holds, yet the induced ternary multiplication on `ReesQuotient S' I'`
   is not continuous.
3. `not_isOpenMap_prod3_nonnegReal`: counterexample showing that in the locally compact
   $\sigma$-compact quotient theorem (`main.tex` line 286), `π_ρ × π_ρ × π_ρ` need not be an
   open mapping (even for `NonnegReal` modulo `nonnegRealIdeal`), although
   `isQuotientMap_prod3_of_locallyCompact_sigmaCompact` still establishes directly that it is a
   quotient map.

## Main declarations

* `ErrataFanPoint`, `errataFanIdeal`, `errataFanIdeal_isRegularIdeal`,
  `errataFanIdeal_isBinaryRegularIdeal`, `t2Space_reesQuotient_errataFan`,
  `isKwSpace_reesQuotient_errataFan`, `not_hasKwDecomposition_errataFan`,
  `behnam_counterexample_errataFan`: counterexample to un-repaired Theorem `\ref{T: th2}` and
  Behnam's Theorem.
* `swapEvenOdd`, `errataUltrafilterSet`, `ErrataUSpace`, `errataUltrafilterIdeal`,
  `isRegularIdeal_errataUltrafilterIdeal`, `compactSpace_reesQuotient_errataUltrafilter`,
  `isKwSpace_reesQuotient_errataUltrafilter`, `hasKwDecomposition_errataUltrafilter`,
  `not_continuous_tmul_reesQuotient_errataUltrafilter`,
  `not_topologicalTernarySemigroup_reesQuotient_errataUltrafilter`: counterexample to the
  un-repaired theorem at line 320 of `main.tex`.
* `not_isOpenMap_prod3_nonnegReal`: counterexample to the open-map claim at line 286 of `main.tex`
  on `[0, ∞)` modulo `[1, ∞)`.

## Source correspondence

* `main.tex`, lines 286 and 305–324 (Section 3).
-/

@[expose] public section

namespace Papers.arxiv_2408_09747

open Filter Set Topology

/-! ### 1. Counterexample to un-repaired Theorem `\ref{T: th2}` and Behnam's Theorem -/

section ErrataFan

/-- Carrier for the sequential-fan counterexample showing that a Hausdorff $k_w$ Rees quotient
need not admit a $k_w$-style decomposition of `(S, I)` without regularity or compact coherence. -/
inductive ErrataFanPoint : Type
  | zero
  | p (n : ℕ)
  | pt (n k : ℕ)
  deriving DecidableEq

/-- Sequential-fan topology on `ErrataFanPoint`. -/
instance instTopologicalSpaceErrataFanPoint : TopologicalSpace ErrataFanPoint where
  IsOpen U :=
    (ErrataFanPoint.zero ∈ U →
      ∃ N : ℕ, ∃ f : ℕ → ℕ, ∀ n ≥ N, ∀ k ≥ f n, ErrataFanPoint.pt n k ∈ U) ∧
    (∀ n : ℕ, ErrataFanPoint.p n ∈ U → ∃ K : ℕ, ∀ k ≥ K, ErrataFanPoint.pt n k ∈ U)
  isOpen_univ := ⟨fun _ ↦ ⟨0, fun _ ↦ 0, fun _ _ _ _ ↦ trivial⟩, fun _ _ ↦ ⟨0, fun _ _ ↦ trivial⟩⟩
  isOpen_inter s t hs ht := by
    refine ⟨fun h0 ↦ ?_, fun n hn ↦ ?_⟩
    · obtain ⟨Ns, fs, hfs⟩ := hs.1 h0.1
      obtain ⟨Nt, ft, hft⟩ := ht.1 h0.2
      exact ⟨max Ns Nt, fun n ↦ max (fs n) (ft n), fun n hn k hk ↦
        ⟨hfs n (le_trans (le_max_left _ _) hn) k (le_trans (le_max_left _ _) hk),
          hft n (le_trans (le_max_right _ _) hn) k (le_trans (le_max_right _ _) hk)⟩⟩
    · obtain ⟨Ks, hKs⟩ := hs.2 n hn.1
      obtain ⟨Kt, hKt⟩ := ht.2 n hn.2
      exact ⟨max Ks Kt, fun k hk ↦
        ⟨hKs k (le_trans (le_max_left _ _) hk), hKt k (le_trans (le_max_right _ _) hk)⟩⟩
  isOpen_sUnion S' hS' := by
    refine ⟨?_, fun n ⟨t, htS, hpt⟩ ↦ ?_⟩
    · rintro ⟨t, htS, h0t⟩
      obtain ⟨N, f, hf⟩ := (hS' t htS).1 h0t
      exact ⟨N, f, fun n hn k hk ↦ ⟨t, htS, hf n hn k hk⟩⟩
    · obtain ⟨K, hK⟩ := (hS' t htS).2 n hpt
      exact ⟨K, fun k hk ↦ ⟨t, htS, hK k hk⟩⟩

private lemma isOpen_errataFanPoint_pt (n k : ℕ) :
    IsOpen ({ErrataFanPoint.pt n k} : Set ErrataFanPoint) := by
  refine ⟨fun h ↦ ?_, fun _ hm ↦ ?_⟩
  · cases h
  · cases hm

private lemma isOpen_errataFanPoint_col (n K : ℕ) :
    IsOpen ({ErrataFanPoint.p n} ∪ {x | ∃ k ≥ K, x = ErrataFanPoint.pt n k}) := by
  refine ⟨fun h ↦ ?_, fun m hm ↦ ?_⟩
  · rcases h with h | ⟨k, _, hk⟩
    · change ErrataFanPoint.zero = ErrataFanPoint.p n at h
      cases h
    · cases hk
  · rcases hm with hm | ⟨k, _, hk⟩
    · change ErrataFanPoint.p m = ErrataFanPoint.p n at hm
      cases hm
      exact ⟨K, fun k hk ↦ Or.inr ⟨k, hk, rfl⟩⟩
    · cases hk

private lemma isOpen_errataFanPoint_zero (N : ℕ) (f : ℕ → ℕ) :
    IsOpen ({ErrataFanPoint.zero} ∪
      {x | ∃ n ≥ N, ∃ k ≥ f n, x = ErrataFanPoint.pt n k}) := by
  refine ⟨fun _ ↦ ⟨N, f, fun n hn k hk ↦ Or.inr ⟨n, hn, k, hk, rfl⟩⟩, fun m hm ↦ ?_⟩
  rcases hm with h | ⟨n, _, k, _, hk⟩
  · change ErrataFanPoint.p m = ErrataFanPoint.zero at h
    cases h
  · cases hk

/-- Hausdorff separation on `ErrataFanPoint`. -/
instance instT2SpaceErrataFanPoint : T2Space ErrataFanPoint where
  t2 x y hxy := by
    cases x <;> cases y
    · exact absurd rfl hxy
    · rename_i n
      refine ⟨_, _, isOpen_errataFanPoint_zero (n + 1) (fun _ ↦ 0),
        isOpen_errataFanPoint_col n 0, Or.inl rfl, Or.inl rfl, Set.disjoint_left.mpr ?_⟩
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      rintro z (rfl | ⟨m, hm, k, _, rfl⟩) (h1 | ⟨k', _, hk'⟩)
      · cases h1
      · cases hk'
      · cases h1
      · obtain ⟨rfl, _⟩ := ErrataFanPoint.pt.inj hk'
        omega
    · rename_i n k
      refine ⟨_, _, isOpen_errataFanPoint_zero (n + 1) (fun _ ↦ 0),
        isOpen_errataFanPoint_pt n k, Or.inl rfl, rfl, Set.disjoint_left.mpr ?_⟩
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      rintro z (rfl | ⟨m, hm, j, _, rfl⟩) hz
      · cases hz
      · obtain ⟨rfl, _⟩ := ErrataFanPoint.pt.inj hz
        omega
    · rename_i n
      refine ⟨_, _, isOpen_errataFanPoint_col n 0,
        isOpen_errataFanPoint_zero (n + 1) (fun _ ↦ 0), Or.inl rfl, Or.inl rfl,
        Set.disjoint_left.mpr ?_⟩
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      rintro z (rfl | ⟨k', _, rfl⟩) (h1 | ⟨m, hm, k, _, hk⟩)
      · cases h1
      · cases hk
      · cases h1
      · obtain ⟨rfl, _⟩ := ErrataFanPoint.pt.inj hk
        omega
    · rename_i n m
      have hnm : n ≠ m := fun h ↦ hxy (h ▸ rfl)
      refine ⟨_, _, isOpen_errataFanPoint_col n 0, isOpen_errataFanPoint_col m 0,
        Or.inl rfl, Or.inl rfl, Set.disjoint_left.mpr ?_⟩
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      rintro z (rfl | ⟨k, _, rfl⟩) (h1 | ⟨j, _, hj⟩)
      · exact hnm (ErrataFanPoint.p.inj h1)
      · cases hj
      · cases h1
      · exact hnm (ErrataFanPoint.pt.inj hj).1
    · rename_i n m k
      refine ⟨_, _, isOpen_errataFanPoint_col n (k + 1), isOpen_errataFanPoint_pt m k,
        Or.inl rfl, rfl, Set.disjoint_left.mpr ?_⟩
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      rintro z (rfl | ⟨j, hj, rfl⟩) hz
      · cases hz
      · obtain ⟨_, rfl⟩ := ErrataFanPoint.pt.inj hz
        omega
    · rename_i n k
      refine ⟨_, _, isOpen_errataFanPoint_pt n k,
        isOpen_errataFanPoint_zero (n + 1) (fun _ ↦ 0), rfl, Or.inl rfl,
        Set.disjoint_left.mpr ?_⟩
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      rintro z rfl (h1 | ⟨m, hm, j, _, hj⟩)
      · cases h1
      · obtain ⟨rfl, _⟩ := ErrataFanPoint.pt.inj hj
        omega
    · rename_i n k m
      refine ⟨_, _, isOpen_errataFanPoint_pt n k, isOpen_errataFanPoint_col m (k + 1),
        rfl, Or.inl rfl, Set.disjoint_left.mpr ?_⟩
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      rintro z rfl (h1 | ⟨j, hj, hj'⟩)
      · cases h1
      · obtain ⟨_, rfl⟩ := ErrataFanPoint.pt.inj hj'
        omega
    · rename_i n k m j
      refine ⟨_, _, isOpen_errataFanPoint_pt n k, isOpen_errataFanPoint_pt m j,
        rfl, rfl, Set.disjoint_singleton.mpr hxy⟩

/-- Constant zero ternary semigroup structure on `ErrataFanPoint`. -/
instance instTernarySemigroupErrataFanPoint : TernarySemigroup ErrataFanPoint where
  tmul _ _ _ := ErrataFanPoint.zero
  tmul_assoc_left _ _ _ _ _ := rfl
  tmul_assoc_right _ _ _ _ _ := rfl

/-- Constant zero topological ternary semigroup structure on `ErrataFanPoint`. -/
instance instTopologicalTernarySemigroupErrataFanPoint :
    TopologicalTernarySemigroup ErrataFanPoint where
  nonempty := ⟨ErrataFanPoint.zero⟩
  t2Space := instT2SpaceErrataFanPoint
  continuous_tmul := continuous_const

/-- Constant zero binary semigroup structure on `ErrataFanPoint`. -/
instance instSemigroupErrataFanPoint : Semigroup ErrataFanPoint where
  mul _ _ := ErrataFanPoint.zero
  mul_assoc _ _ _ := rfl

/-- Continuity of constant zero binary multiplication on `ErrataFanPoint`. -/
instance instContinuousMulErrataFanPoint : ContinuousMul ErrataFanPoint where
  continuous_mul := continuous_const

/-- `ErrataFanPoint` is nonempty (witnessed by `ErrataFanPoint.zero`). -/
instance instNonemptyErrataFanPoint : Nonempty ErrataFanPoint :=
  ⟨ErrataFanPoint.zero⟩

/-- The regular closed ternary ideal `{zero} ∪ Set.range p` of `ErrataFanPoint`. -/
def errataFanIdeal : Set ErrataFanPoint :=
  {ErrataFanPoint.zero} ∪ Set.range ErrataFanPoint.p

/-- `errataFanIdeal` is a regular closed ternary ideal of `ErrataFanPoint`. -/
theorem errataFanIdeal_isRegularIdeal : IsRegularIdeal errataFanIdeal := by
  refine ⟨⟨⟨ErrataFanPoint.zero, Or.inl rfl⟩, ?_, ?_, ?_⟩, ?_, fun s hs ↦ ?_⟩
  · intro _ _ _ _
    exact Or.inl rfl
  · intro _ _ _ _
    exact Or.inl rfl
  · intro _ _ _ _
    exact Or.inl rfl
  · rw [← isOpen_compl_iff]
    refine ⟨fun h ↦ ?_, fun n hn ↦ ?_⟩
    · exact absurd (Or.inl rfl) h
    · exact absurd (Or.inr ⟨n, rfl⟩) hn
  · rcases s with _ | n | ⟨n, k⟩
    · exact absurd (Or.inl rfl) hs
    · exact absurd (Or.inr ⟨n, rfl⟩) hs
    · refine ⟨{ErrataFanPoint.pt n k}, {ErrataFanPoint.pt n k}ᶜ,
        isOpen_errataFanPoint_pt n k, ?_, rfl, fun x hx h ↦ ?_, disjoint_compl_right⟩
      · refine ⟨fun _ ↦ ⟨n + 1, fun _ ↦ 0, fun m hm j _ h' ↦ ?_⟩,
          fun m _ ↦ ⟨k + 1, fun j hj h' ↦ ?_⟩⟩
        · have heq := ErrataFanPoint.pt.inj h'
          omega
        · have heq := ErrataFanPoint.pt.inj h'
          omega
      · rcases hx with rfl | ⟨m, rfl⟩ <;> cases h

/-- `errataFanIdeal` is also a regular closed two-sided binary ideal of `ErrataFanPoint`. -/
theorem errataFanIdeal_isBinaryRegularIdeal : IsBinaryRegularIdeal errataFanIdeal :=
  ⟨⟨errataFanIdeal_isRegularIdeal.1.1, fun _ _ _ ↦ Or.inl rfl, fun _ _ _ ↦ Or.inl rfl⟩,
    errataFanIdeal_isRegularIdeal.2⟩

/-- `ReesQuotient ErrataFanPoint errataFanIdeal` is Hausdorff. -/
theorem t2Space_reesQuotient_errataFan :
    T2Space (ReesQuotient ErrataFanPoint errataFanIdeal) :=
  t2Space_reesQuotient_of_isRegularIdeal errataFanIdeal_isRegularIdeal

/-- `ReesQuotient ErrataFanPoint errataFanIdeal` is a $k_w$-space (sequential fan $S_\omega$). -/
theorem isKwSpace_reesQuotient_errataFan :
    IsKwSpace (ReesQuotient ErrataFanPoint errataFanIdeal) := by
  classical
  let π := Quotient.mk (reesSetoid errataFanIdeal)
  let q₀ := π ErrataFanPoint.zero
  let C : ℕ → Set (ReesQuotient ErrataFanPoint errataFanIdeal) := fun n ↦
    insert q₀ { q | ∃ m ≤ n, ∃ k : ℕ, q = π (ErrataFanPoint.pt m k) }
  refine ⟨C, fun n ↦ ?_, ?_, ?_⟩
  · refine isCompact_iff_finite_subcover.mpr fun {ι} U hUo hUcov ↦ ?_
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hUcov (Set.mem_insert q₀ _))
    let V : Set ErrataFanPoint := π ⁻¹' (U i₀)
    have hVo : IsOpen V := (hUo i₀).preimage continuous_quotient_mk'
    have hKex : ∀ m : ℕ, ∃ K : ℕ, ∀ k ≥ K, ErrataFanPoint.pt m k ∈ V := fun m ↦ by
      have hmV : ErrataFanPoint.p m ∈ V := by
        have heq : π (ErrataFanPoint.p m) = q₀ :=
          Quotient.sound ((reesSetoid_apply errataFanIdeal _ _).mpr
            (Or.inl ⟨Or.inr ⟨m, rfl⟩, Or.inl rfl⟩))
        change π (ErrataFanPoint.p m) ∈ U i₀
        rwa [heq]
      exact hVo.2 m hmV
    choose K hK using hKex
    let finPairs : Finset (Σ m : ℕ, ℕ) :=
      (Finset.range (n + 1)).sigma (fun m ↦ Finset.range (K m))
    have hcov_pair : ∀ x ∈ finPairs, ∃ i : ι, π (ErrataFanPoint.pt x.1 x.2) ∈ U i := by
      intro ⟨m, k⟩ hx
      have hm : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_sigma.mp hx).1)
      exact Set.mem_iUnion.mp (hUcov (Set.mem_insert_of_mem _ ⟨m, hm, k, rfl⟩))
    choose idx hidx using hcov_pair
    refine ⟨insert i₀ (finPairs.attach.image fun x ↦ idx x.1 x.2), fun q hq ↦ ?_⟩
    rcases hq with rfl | ⟨m, hm, k, rfl⟩
    · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hi₀⟩
    · by_cases hk : k < K m
      · have hmem : ⟨m, k⟩ ∈ finPairs :=
          Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hm),
            Finset.mem_range.mpr hk⟩
        refine Set.mem_iUnion₂.mpr ⟨idx ⟨m, k⟩ hmem, Finset.mem_insert_of_mem ?_,
          hidx ⟨m, k⟩ hmem⟩
        exact Finset.mem_image.mpr ⟨⟨⟨m, k⟩, hmem⟩, Finset.mem_attach _ _, rfl⟩
      · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hK m k (not_lt.mp hk)⟩
  · refine Set.eq_univ_of_forall fun q ↦ ?_
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
    rcases x with _ | m | ⟨m, k⟩
    · exact Set.mem_iUnion.mpr ⟨0, Set.mem_insert _ _⟩
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      have heq : π (ErrataFanPoint.p m) = q₀ :=
        Quotient.sound ((reesSetoid_apply errataFanIdeal _ _).mpr
          (Or.inl ⟨Or.inr ⟨m, rfl⟩, Or.inl rfl⟩))
      change π (ErrataFanPoint.p m) ∈ C 0
      rw [heq]
      exact Set.mem_insert _ _
    · exact Set.mem_iUnion.mpr ⟨m, Set.mem_insert_of_mem _ ⟨m, le_rfl, k, rfl⟩⟩
  · refine ⟨fun W hW ↦ ?_⟩
    rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
    let V : Set ErrataFanPoint := π ⁻¹' W
    change IsOpen V
    have hW_tail : q₀ ∈ W → ∀ m : ℕ, ∃ K : ℕ, ∀ k ≥ K, ErrataFanPoint.pt m k ∈ V := by
      intro hq₀ m
      rcases isOpen_induced_iff.mp (hW (C m) ⟨m, rfl⟩) with ⟨Vm, hVmo, hVmW⟩
      have hpVm : ErrataFanPoint.p m ∈ π ⁻¹' Vm := by
        have heq : π (ErrataFanPoint.p m) = q₀ :=
          Quotient.sound ((reesSetoid_apply errataFanIdeal _ _).mpr
            (Or.inl ⟨Or.inr ⟨m, rfl⟩, Or.inl rfl⟩))
        change π (ErrataFanPoint.p m) ∈ Vm
        rw [heq]
        have : (⟨q₀, Set.mem_insert _ _⟩ : C m) ∈ (↑) ⁻¹' W := hq₀
        rw [← hVmW] at this
        exact this
      obtain ⟨K, hK⟩ := (hVmo.preimage continuous_quotient_mk').2 m hpVm
      refine ⟨K, fun k hk ↦ ?_⟩
      have hCmk : π (ErrataFanPoint.pt m k) ∈ C m := Set.mem_insert_of_mem _ ⟨m, le_rfl, k, rfl⟩
      have : (⟨π (ErrataFanPoint.pt m k), hCmk⟩ : C m) ∈ (↑) ⁻¹' Vm := hK k hk
      rw [hVmW] at this
      exact this
    refine ⟨fun h0 ↦ ?_, fun m hm ↦ ?_⟩
    · choose K hK using hW_tail h0
      exact ⟨0, K, fun n _ k hk ↦ hK n k hk⟩
    · have hq₀ : q₀ ∈ W := by
        have heq : π (ErrataFanPoint.p m) = q₀ :=
          Quotient.sound ((reesSetoid_apply errataFanIdeal _ _).mpr
            (Or.inl ⟨Or.inr ⟨m, rfl⟩, Or.inl rfl⟩))
        change π (ErrataFanPoint.p m) ∈ W at hm
        rwa [← heq]
      exact hW_tail hq₀ m

/-- Yet `ErrataFanPoint` does NOT admit a `HasKwDecomposition` relative to `errataFanIdeal`:
together with `t2Space_reesQuotient_errataFan` and `isKwSpace_reesQuotient_errataFan`, this shows
that a Hausdorff $k_w$ Rees quotient alone does not force `HasKwDecomposition` when the ambient
space is neither regular nor compactly coherent. -/
theorem not_hasKwDecomposition_errataFan :
    ¬ HasKwDecomposition ErrataFanPoint errataFanIdeal := by
  classical
  rintro ⟨J, K', hBin, hWeak, hDich⟩
  let π := Quotient.mk (reesSetoid errataFanIdeal)
  let q₀ := π ErrataFanPoint.zero
  have hcol_bound : ∀ j : J, ∃ M : ℕ, ∀ m ≥ M, ∀ k : ℕ, ErrataFanPoint.pt m k ∉ K' j := by
    intro j
    have hMj_comp : IsCompact (π '' K' j) := by
      rcases hDich j with ⟨_, hKc⟩ | ⟨K, hKc, hEq⟩
      · exact hKc.image continuous_quotient_mk'
      · rw [hEq, Set.image_union]
        have hIimg : π '' errataFanIdeal = {q₀} := by
          ext q
          simp only [Set.mem_image, Set.mem_singleton_iff]
          constructor
          · rintro ⟨x, hxI, rfl⟩
            exact Quotient.sound ((reesSetoid_apply errataFanIdeal _ _).mpr
              (Or.inl ⟨hxI, Or.inl rfl⟩))
          · rintro rfl
            exact ⟨ErrataFanPoint.zero, Or.inl rfl, rfl⟩
        have hc :
            IsCompact ((fun x : ReesExteriorSpace ErrataFanPoint errataFanIdeal ↦ π x.1) '' K) :=
          hKc.image (continuous_quotientMk_reesExterior errataFanIdeal)
        have himg_eq :
            π '' Subtype.val '' K =
              (fun x : ReesExteriorSpace ErrataFanPoint errataFanIdeal ↦ π x.1) '' K := by
          ext q
          constructor
          · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
            exact ⟨x, hx, rfl⟩
          · rintro ⟨x, hx, rfl⟩
            exact ⟨x.1, ⟨x, hx, rfl⟩, rfl⟩
        rw [hIimg, himg_eq]
        exact isCompact_singleton.union hc
    by_contra hinf
    push Not at hinf
    let pick : ℕ → ℕ := fun m ↦
      if h : ∃ k : ℕ, ErrataFanPoint.pt m k ∈ K' j then Classical.choose h else 0
    let O : Set ErrataFanPoint :=
      errataFanIdeal ∪ { x | ∃ m k, x = ErrataFanPoint.pt m k ∧ k ≠ pick m }
    have hOo : IsOpen O := by
      refine ⟨fun _ ↦ ⟨0, fun m ↦ pick m + 1, fun m _ k hk ↦ ?_⟩,
        fun m _ ↦ ⟨pick m + 1, fun k hk ↦ ?_⟩⟩
      · refine Or.inr ⟨m, k, rfl, ?_⟩
        dsimp only at hk
        omega
      · exact Or.inr ⟨m, k, rfl, by omega⟩
    have hOsat : (reesSetoid errataFanIdeal).IsSaturated O := fun a b hab ha ↦ by
      rcases (reesSetoid_apply errataFanIdeal a b).mp hab with ⟨_, hbI⟩ | rfl
      · exact Or.inl hbI
      · exact ha
    let W₀ : Set (ReesQuotient ErrataFanPoint errataFanIdeal) := π '' O
    have hW₀o : IsOpen W₀ := (hOsat.isOpen_image_quotientMk_iff).mpr hOo
    let W : Option ℕ → Set (ReesQuotient ErrataFanPoint errataFanIdeal)
      | none => W₀
      | some m => {π (ErrataFanPoint.pt m (pick m))}
    have hWo : ∀ i, IsOpen (W i) := by
      rintro (_ | m)
      · exact hW₀o
      · have hsat : (reesSetoid errataFanIdeal).IsSaturated {ErrataFanPoint.pt m (pick m)} := by
          intro a b hab ha
          rw [Set.mem_singleton_iff] at ha
          subst ha
          rcases (reesSetoid_apply errataFanIdeal _ _).mp hab with ⟨haI, _⟩ | rfl
          · exact absurd haI (by rintro (h | ⟨_, h⟩) <;> cases h)
          · rfl
        have himg : π '' {ErrataFanPoint.pt m (pick m)} = {π (ErrataFanPoint.pt m (pick m))} := by
          simp
        change IsOpen (W (some m))
        dsimp only [W]
        rw [← himg]
        exact (hsat.isOpen_image_quotientMk_iff).mpr (isOpen_errataFanPoint_pt m (pick m))
    have hcov : π '' K' j ⊆ ⋃ i, W i := by
      rintro q ⟨x, _, rfl⟩
      rcases x with _ | m | ⟨m, k⟩
      · exact Set.mem_iUnion.mpr ⟨none, ErrataFanPoint.zero, Or.inl (Or.inl rfl), rfl⟩
      · exact Set.mem_iUnion.mpr ⟨none, ErrataFanPoint.p m, Or.inl (Or.inr ⟨m, rfl⟩), rfl⟩
      · by_cases hk : k = pick m
        · subst hk
          exact Set.mem_iUnion.mpr ⟨some m, rfl⟩
        · exact Set.mem_iUnion.mpr ⟨none, ErrataFanPoint.pt m k, Or.inr ⟨m, k, rfl, hk⟩, rfl⟩
    obtain ⟨t, ht⟩ := hMj_comp.elim_finite_subcover W hWo hcov
    let M₀ : ℕ := t.sup (fun i ↦ match i with | none => 0 | some m => m + 1)
    obtain ⟨m, hm, k, hkK⟩ := hinf M₀
    have hexk : ∃ k', ErrataFanPoint.pt m k' ∈ K' j := ⟨k, hkK⟩
    have hpick : ErrataFanPoint.pt m (pick m) ∈ K' j := by
      simpa [pick, hexk] using Classical.choose_spec hexk
    obtain ⟨i, hit, hiW⟩ := Set.mem_iUnion₂.mp (ht ⟨_, hpick, rfl⟩)
    rcases i with _ | m'
    · obtain ⟨y, hyO, hyx⟩ := hiW
      rcases (reesSetoid_apply errataFanIdeal y _).mp (Quotient.exact hyx) with ⟨_, hI⟩ | rfl
      · exact absurd hI (by rintro (h | ⟨_, h⟩) <;> cases h)
      · rcases hyO with (h | ⟨_, h⟩) | ⟨m', k', hEq, hne⟩
        · cases h
        · cases h
        · obtain ⟨rfl, rfl⟩ := ErrataFanPoint.pt.inj hEq
          exact hne rfl
    · have hle : m' + 1 ≤ M₀ :=
        Finset.le_sup hit (f := fun i ↦ match i with | none => 0 | some m => m + 1)
      have heq : π (ErrataFanPoint.pt m (pick m)) = π (ErrataFanPoint.pt m' (pick m')) := hiW
      rcases (reesSetoid_apply errataFanIdeal _ _).mp (Quotient.exact heq) with ⟨hI, _⟩ | hEq
      · exact absurd hI (by rintro (h | ⟨_, h⟩) <;> cases h)
      · have hm' : m = m' := (ErrataFanPoint.pt.inj hEq).1
        omega
  let A : Set ErrataFanPoint := {ErrataFanPoint.zero}ᶜ
  have hA_ideal : IsClosed ((↑) ⁻¹' A : Set errataFanIdeal) := by
    rw [← isOpen_compl_iff]
    have hpre : ((↑) ⁻¹' A : Set errataFanIdeal)ᶜ = (↑) ⁻¹'
        ({ErrataFanPoint.zero} ∪ {x | ∃ n ≥ 0, ∃ k ≥ 0, x = ErrataFanPoint.pt n k}) := by
      ext ⟨x, hxI⟩
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_union, Set.mem_singleton_iff, A]
      constructor
      · intro h
        exact Or.inl (not_ne_iff.mp h)
      · rintro (rfl | ⟨n, _, k, _, rfl⟩)
        · exact not_not.mpr rfl
        · exact absurd hxI (by rintro (h | ⟨_, h⟩) <;> cases h)
    rw [hpre]
    exact (isOpen_errataFanPoint_zero 0 (fun _ ↦ 0)).preimage continuous_subtype_val
  have hA_K : ∀ j : J, IsClosed ((↑) ⁻¹' A : Set (K' j)) := by
    intro j
    obtain ⟨M, hM⟩ := hcol_bound j
    rw [← isOpen_compl_iff]
    have hpre : ((↑) ⁻¹' A : Set (K' j))ᶜ = (↑) ⁻¹'
        ({ErrataFanPoint.zero} ∪ {x | ∃ m ≥ M, ∃ k ≥ 0, x = ErrataFanPoint.pt m k}) := by
      ext ⟨x, hxK⟩
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_union, Set.mem_singleton_iff, A]
      constructor
      · intro h
        exact Or.inl (not_ne_iff.mp h)
      · rintro (rfl | ⟨m, hm, k, _, rfl⟩)
        · exact not_not.mpr rfl
        · exact absurd hxK (hM m hm k)
    rw [hpre]
    exact (isOpen_errataFanPoint_zero M (fun _ ↦ 0)).preimage continuous_subtype_val
  have hA_weak : IsClosed ((↑) ⁻¹' A : Set ↥(⋃ j : J, K' j)) := by
    rw [hWeak.2.isClosed_iff]
    rintro _ ⟨j, rfl⟩
    let h : ((↑) ⁻¹' K' j : Set ↥(⋃ j' : J, K' j')) → K' j := fun x ↦ ⟨x.1.1, x.2⟩
    have hh : Continuous h :=
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _
    exact (hA_K j).preimage hh
  have hA_closed : IsClosed A := by
    rw [hBin.2.isClosed_iff]
    rintro s (rfl | rfl)
    · exact hA_ideal
    · exact hA_weak
  have h0_open : IsOpen ({ErrataFanPoint.zero} : Set ErrataFanPoint) := by
    simpa [A] using hA_closed.isOpen_compl
  obtain ⟨N, f, hf⟩ := h0_open.1 rfl
  exact absurd (hf N le_rfl (f N) le_rfl) (by simp)

/-- Complete binary counterexample to Behnam's un-repaired equivalence: `ErrataFanPoint` is a
nonempty Hausdorff topological binary semigroup, `errataFanIdeal` is a closed two-sided ideal,
`ReesQuotient ErrataFanPoint errataFanIdeal` is a Hausdorff $k_w$-space, yet `HasKwDecomposition`
fails. -/
theorem behnam_counterexample_errataFan :
    IsBinaryIdeal errataFanIdeal ∧ IsClosed errataFanIdeal ∧
      T2Space (ReesQuotient ErrataFanPoint errataFanIdeal) ∧
      IsKwSpace (ReesQuotient ErrataFanPoint errataFanIdeal) ∧
      ¬ (IsBinaryRegularIdeal errataFanIdeal ∧ HasKwDecomposition ErrataFanPoint errataFanIdeal) :=
  ⟨errataFanIdeal_isBinaryRegularIdeal.1, errataFanIdeal_isBinaryRegularIdeal.2.1,
    t2Space_reesQuotient_errataFan, isKwSpace_reesQuotient_errataFan,
    fun ⟨_, hdec⟩ ↦ not_hasKwDecomposition_errataFan hdec⟩

end ErrataFan

/-! ### 2. Counterexample to the un-repaired theorem at line 320 of `main.tex` -/

section ErrataUltrafilter

open scoped Cardinal

noncomputable section

/-- Fixed-point-free involution on `ℕ` swapping `2k` and `2k + 1`. -/
def swapEvenOdd (n : ℕ) : ℕ :=
  if n % 2 = 0 then n + 1 else n - 1

private lemma swapEvenOdd_involutive : Function.Involutive swapEvenOdd := by
  intro n
  unfold swapEvenOdd
  split_ifs <;> omega

private lemma swapEvenOdd_ne (n : ℕ) : swapEvenOdd n ≠ n := by
  unfold swapEvenOdd
  split_ifs <;> omega

private lemma ultrafilter_map_swapEvenOdd_ne (u : Ultrafilter ℕ) :
    Ultrafilter.map swapEvenOdd u ≠ u := by
  intro h
  rcases Ultrafilter.mem_or_compl_mem u {k : ℕ | k % 2 = 0} with heven | hodd
  · have himg : {k : ℕ | k % 2 = 1} ∈ Ultrafilter.map swapEvenOdd u := by
      rw [Ultrafilter.mem_map]
      refine Filter.mem_of_superset heven fun k hk ↦ ?_
      change (swapEvenOdd k) % 2 = 1
      dsimp only [Set.mem_ofPred_eq] at hk
      unfold swapEvenOdd
      split_ifs
      omega
    rw [h] at himg
    have hempty : ({k : ℕ | k % 2 = 0} ∩ {k : ℕ | k % 2 = 1}) ∈ u := Filter.inter_mem heven himg
    have hsub : ({k : ℕ | k % 2 = 0} ∩ {k : ℕ | k % 2 = 1}) = ∅ := by
      ext k
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      omega
    exact Ultrafilter.empty_notMem (hsub ▸ hempty)
  · have himg : {k : ℕ | k % 2 = 0} ∈ Ultrafilter.map swapEvenOdd u := by
      rw [Ultrafilter.mem_map]
      refine Filter.mem_of_superset hodd fun k hk ↦ ?_
      change (swapEvenOdd k) % 2 = 0
      unfold swapEvenOdd
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hk
      split_ifs
      omega
    rw [h] at himg
    have hmt : ({k : ℕ | k % 2 = 0}ᶜ ∩ {k : ℕ | k % 2 = 0}) = ∅ := Set.compl_inter_self _
    exact Ultrafilter.empty_notMem (hmt ▸ Filter.inter_mem hodd himg)

private structure ErrataInfNat : Type where
  val : Set ℕ
  infinite : val.Infinite

/-- Transfinite construction of a family `I` of non-principal ultrafilters on `ℕ` meeting every
infinite subset of `ℕ` while remaining disjoint from its `swapEvenOdd`-pushforward. -/
theorem exists_errataUltrafilterSet :
    ∃ I : Set (Ultrafilter ℕ),
      (∀ u ∈ I, ∀ n : ℕ, u ≠ pure n) ∧
      (∀ A : Set ℕ, A.Infinite → ∃ u ∈ I, A ∈ u) ∧
      (∀ u ∈ I, Ultrafilter.map swapEvenOdd u ∉ I) := by
  classical
  obtain ⟨r, hr_wo, _⟩ := Cardinal.exists_ord_eq_type_lt ErrataInfNat
  let _ : LinearOrder ErrataInfNat := r
  let _ : WellFoundedLT ErrataInfNat := hr_wo
  have hex : ∀ (i : ErrataInfNat) (g : ∀ j : ErrataInfNat, j < i → Ultrafilter ℕ),
      ∃ u : Ultrafilter ℕ, i.val ∈ u ∧ (∀ n : ℕ, u ≠ pure n) ∧
        (∀ j (hj : j < i), u ≠ g j hj) ∧
        (∀ j (hj : j < i), u ≠ Ultrafilter.map swapEvenOdd (g j hj)) := by
    intro i g
    let forbid : Set (Ultrafilter ℕ) :=
      Set.range (pure : ℕ → Ultrafilter ℕ) ∪
      Set.range (fun j : Set.Iio i ↦ g j.1 j.2) ∪
      Set.range (fun j : Set.Iio i ↦ Ultrafilter.map swapEvenOdd (g j.1 j.2))
    have hc_2aleph : (ℵ₀ : Cardinal) ≤ 2 ^ ℵ₀ := (Cardinal.cantor ℵ₀).le
    have hc_pure : #(Set.range (pure : ℕ → Ultrafilter ℕ)) ≤ 2 ^ ℵ₀ :=
      (Cardinal.mk_range_le).trans (by simpa using hc_2aleph)
    have hc_inf : #ErrataInfNat ≤ 2 ^ ℵ₀ := by
      refine (Cardinal.mk_le_of_injective (f := ErrataInfNat.val)
        fun a b h ↦ by cases a; cases b; cases h; rfl).trans ?_
      rw [Cardinal.mk_set]
      simp
    have hc_Iio : #(Set.Iio i) ≤ 2 ^ ℵ₀ :=
      (Cardinal.mk_subtype_le _).trans hc_inf
    have hc_g1 : #(Set.range (fun j : Set.Iio i ↦ g j.1 j.2)) ≤ 2 ^ ℵ₀ :=
      (Cardinal.mk_range_le).trans hc_Iio
    have hc_g2 : #(Set.range (fun j : Set.Iio i ↦
        Ultrafilter.map swapEvenOdd (g j.1 j.2))) ≤ 2 ^ ℵ₀ :=
      (Cardinal.mk_range_le).trans hc_Iio
    have hc_forbid : #forbid ≤ 2 ^ ℵ₀ := by
      refine (Cardinal.mk_union_le _ _).trans ?_
      refine Cardinal.add_le_of_le hc_2aleph ?_ hc_g2
      exact (Cardinal.mk_union_le _ _).trans (Cardinal.add_le_of_le hc_2aleph hc_pure hc_g1)
    have hinf_sub : Infinite ↥i.val := i.infinite.to_subtype
    have hcard_i : #(↥i.val) = ℵ₀ :=
      le_antisymm
        ((Cardinal.mk_subtype_le (fun x ↦ x ∈ i.val)).trans_eq (show #ℕ = ℵ₀ from by simp))
        (@Cardinal.aleph0_le_mk i.val hinf_sub)
    have hc_ultra : #(Ultrafilter i.val) = (2 : Cardinal) ^ ((2 : Cardinal) ^ ℵ₀) := by
      rw [@Cardinal.mk_ultrafilter_of_infinite i.val hinf_sub, hcard_i]
    have hmap_inj : Function.Injective (Ultrafilter.map (Subtype.val : i.val → ℕ)) := by
      intro a b h
      refine Ultrafilter.ext fun s ↦ ?_
      have hs := Ultrafilter.ext_iff.mp h (Subtype.val '' s)
      simpa [Ultrafilter.mem_map, Subtype.val_injective.preimage_image] using hs
    have hnot_sub : ¬ Set.range (Ultrafilter.map (Subtype.val : i.val → ℕ)) ⊆ forbid := by
      intro hsub
      have hle : #(Ultrafilter i.val) ≤ #forbid :=
        Cardinal.mk_le_of_injective (f := fun w : Ultrafilter i.val ↦
          (⟨Ultrafilter.map Subtype.val w, hsub ⟨w, rfl⟩⟩ : forbid))
          fun a b h ↦ hmap_inj (congrArg Subtype.val h)
      have hlt : #forbid < #(Ultrafilter i.val) := by
        rw [hc_ultra]
        exact hc_forbid.trans_lt (Cardinal.cantor ((2 : Cardinal) ^ ℵ₀))
      exact not_lt_of_ge hle hlt
    rcases Set.not_subset.mp hnot_sub with ⟨u, hu_mem, hu_not⟩
    rcases hu_mem with ⟨w, rfl⟩
    refine ⟨Ultrafilter.map Subtype.val w, ?_, ?_, ?_, ?_⟩
    · rw [Ultrafilter.mem_map,
        show (Subtype.val : i.val → ℕ) ⁻¹' i.val = Set.univ from Set.ext fun x ↦ by simp]
      exact Filter.univ_mem
    · intro n hn
      exact hu_not (Or.inl (Or.inl ⟨n, hn.symm⟩))
    · intro j hj hEq
      exact hu_not (Or.inl (Or.inr ⟨⟨j, hj⟩, hEq.symm⟩))
    · intro j hj hEq
      exact hu_not (Or.inr ⟨⟨j, hj⟩, hEq.symm⟩)
  let F : ErrataInfNat → Ultrafilter ℕ := WellFoundedLT.fix (fun i g ↦ Classical.choose (hex i g))
  have hF : ∀ i : ErrataInfNat, i.val ∈ F i ∧ (∀ n : ℕ, F i ≠ pure n) ∧
      (∀ j (hj : j < i), F i ≠ F j) ∧
      (∀ j (hj : j < i), F i ≠ Ultrafilter.map swapEvenOdd (F j)) := by
    intro i
    have hfix : F i = Classical.choose (hex i (fun j _ ↦ F j)) := WellFoundedLT.fix_eq _ i
    rw [hfix]
    exact Classical.choose_spec (hex i (fun j _ ↦ F j))
  refine ⟨Set.range F, ?_, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩ n
    exact (hF i).2.1 n
  · intro A hA
    exact ⟨F ⟨A, hA⟩, ⟨⟨A, hA⟩, rfl⟩, (hF ⟨A, hA⟩).1⟩
  · rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact absurd hj ((hF j).2.2.2 i hij)
    · exact absurd hj.symm (ultrafilter_map_swapEvenOdd_ne (F i))
    · have hi_eq : F i = Ultrafilter.map swapEvenOdd (F j) := by
        rw [hj, Ultrafilter.map_map]
        have hid : swapEvenOdd ∘ swapEvenOdd = id := funext swapEvenOdd_involutive
        rw [hid, Ultrafilter.map_id]
      exact absurd hi_eq ((hF i).2.2.2 j hji)

/-- Non-principal ultrafilter family witnessing the topological quotient counterexample. -/
noncomputable def errataUltrafilterSet : Set (Ultrafilter ℕ) :=
  Classical.choose exists_errataUltrafilterSet

private lemma errataUltrafilterSet_ne_pure (u : errataUltrafilterSet) (n : ℕ) : u.1 ≠ pure n :=
  (Classical.choose_spec exists_errataUltrafilterSet).1 u.1 u.2 n

private lemma errataUltrafilterSet_singleton_notMem (u : errataUltrafilterSet) (n : ℕ) :
    ({n} : Set ℕ) ∉ (u.1 : Ultrafilter ℕ) := fun h ↦ by
  refine errataUltrafilterSet_ne_pure u n (Ultrafilter.ext fun s ↦ ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩)
  · by_contra hns
    have hmt : ({n} ∩ s) = ∅ := Set.singleton_inter_eq_empty.mpr hns
    exact Ultrafilter.empty_notMem (hmt ▸ Filter.inter_mem h hs)
  · exact Filter.mem_of_superset h (Set.singleton_subset_iff.mpr hs)

private lemma errataUltrafilterSet_hits_infinite {A : Set ℕ} (hA : A.Infinite) :
    ∃ u : errataUltrafilterSet, A ∈ u.1 := by
  obtain ⟨u, huI, huA⟩ := (Classical.choose_spec exists_errataUltrafilterSet).2.1 A hA
  exact ⟨⟨u, huI⟩, huA⟩

private lemma errataUltrafilterSet_map_ne (u v : errataUltrafilterSet) :
    Ultrafilter.map swapEvenOdd u.1 ≠ v.1 := by
  intro h
  have hmem : Ultrafilter.map swapEvenOdd u.1 ∈ errataUltrafilterSet := h ▸ v.2
  exact (Classical.choose_spec exists_errataUltrafilterSet).2.2 u.1 u.2 hmem

/-- Carrier of the regular Hausdorff ultrafilter counterexample `S'` showing that Rees quotient
multiplication need not be continuous without domain or quotient-product hypotheses. -/
inductive ErrataUSpace (I : Set (Ultrafilter ℕ)) : Type
  | ideal (u : I)
  | sink
  | zero
  | nat (n : ℕ)

/-- Zero-dimensional ultrafilter-fan topology on `ErrataUSpace I`. -/
@[implicit_reducible]
instance instTopologicalSpaceErrataUSpace (I : Set (Ultrafilter ℕ)) :
    TopologicalSpace (ErrataUSpace I) where
  IsOpen U :=
    ∀ u : I, ErrataUSpace.ideal u ∈ U →
      ∃ A ∈ (u.1 : Ultrafilter ℕ),
        (∀ v : I, A ∈ (v.1 : Ultrafilter ℕ) → ErrataUSpace.ideal v ∈ U) ∧
        (∀ n ∈ A, ErrataUSpace.nat n ∈ U)
  isOpen_univ u _ := ⟨Set.univ, Filter.univ_mem, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  isOpen_inter s t hs ht u hu := by
    obtain ⟨As, hAs, hs1, hs2⟩ := hs u hu.1
    obtain ⟨At, hAt, ht1, ht2⟩ := ht u hu.2
    exact ⟨As ∩ At, Filter.inter_mem hAs hAt,
      fun v hv ↦ ⟨hs1 v (Filter.mem_of_superset hv Set.inter_subset_left),
        ht1 v (Filter.mem_of_superset hv Set.inter_subset_right)⟩,
      fun n hn ↦ ⟨hs2 n hn.1, ht2 n hn.2⟩⟩
  isOpen_sUnion S' hS' u := by
    rintro ⟨t, htS, hut⟩
    obtain ⟨A, hA, h1, h2⟩ := hS' t htS u hut
    exact ⟨A, hA, fun v hv ↦ ⟨t, htS, h1 v hv⟩, fun n hn ↦ ⟨t, htS, h2 n hn⟩⟩

/-- Basic clopen neighborhood `B(A)` in `ErrataUSpace I`. -/
def errataUClopen (I : Set (Ultrafilter ℕ)) (A : Set ℕ) : Set (ErrataUSpace I) :=
  { x | (∃ v : I, x = ErrataUSpace.ideal v ∧ A ∈ (v.1 : Ultrafilter ℕ)) ∨
    (∃ n ∈ A, x = ErrataUSpace.nat n) }

private lemma isOpen_errataUClopen (I : Set (Ultrafilter ℕ)) (A : Set ℕ) :
    IsOpen (errataUClopen I A) := by
  rintro u (⟨v, hv, huA⟩ | ⟨n, _, hn⟩)
  · cases hv
    exact ⟨A, huA, fun w hw ↦ Or.inl ⟨w, rfl, hw⟩, fun n hn ↦ Or.inr ⟨n, hn, rfl⟩⟩
  · cases hn

private lemma isClosed_errataUClopen (I : Set (Ultrafilter ℕ)) (A : Set ℕ) :
    IsClosed (errataUClopen I A) := by
  rw [← isOpen_compl_iff]
  rintro u hu
  have huA : A ∉ (u.1 : Ultrafilter ℕ) := fun h ↦ hu (Or.inl ⟨u, rfl, h⟩)
  have huAc : Aᶜ ∈ (u.1 : Ultrafilter ℕ) :=
    (Ultrafilter.mem_or_compl_mem u.1 A).resolve_left huA
  refine ⟨Aᶜ, huAc, fun v hv hmem ↦ ?_, fun n hn hmem ↦ ?_⟩
  · rcases hmem with ⟨w, hw, hwA⟩ | ⟨n, _, hn⟩
    · cases hw
      have hmt : A ∩ Aᶜ = ∅ := Set.inter_compl_self A
      exact Ultrafilter.empty_notMem (hmt ▸ Filter.inter_mem hwA hv)
    · cases hn
  · rcases hmem with ⟨_, h, _⟩ | ⟨m, hm, hm'⟩
    · cases h
    · cases hm'
      exact hn hm

private lemma isOpen_errataUSpace_sink (I : Set (Ultrafilter ℕ)) :
    IsOpen ({ErrataUSpace.sink} : Set (ErrataUSpace I)) := fun _ h ↦ by cases h

private lemma isOpen_errataUSpace_zero (I : Set (Ultrafilter ℕ)) :
    IsOpen ({ErrataUSpace.zero} : Set (ErrataUSpace I)) := fun _ h ↦ by cases h

private lemma isOpen_errataUSpace_nat (I : Set (Ultrafilter ℕ)) (n : ℕ) :
    IsOpen ({ErrataUSpace.nat n} : Set (ErrataUSpace I)) := fun _ h ↦ by cases h

private lemma isClosed_errataUSpace_sink (I : Set (Ultrafilter ℕ)) :
    IsClosed ({ErrataUSpace.sink} : Set (ErrataUSpace I)) := by
  rw [← isOpen_compl_iff]
  intro u _
  refine ⟨Set.univ, Filter.univ_mem, fun v _ h ↦ ?_, fun n _ h ↦ ?_⟩ <;> simp at h

private lemma isClosed_errataUSpace_zero (I : Set (Ultrafilter ℕ)) :
    IsClosed ({ErrataUSpace.zero} : Set (ErrataUSpace I)) := by
  rw [← isOpen_compl_iff]
  intro u _
  refine ⟨Set.univ, Filter.univ_mem, fun v _ h ↦ ?_, fun n _ h ↦ ?_⟩ <;> simp at h

private lemma isClosed_errataUSpace_nat (n : ℕ) :
    IsClosed ({ErrataUSpace.nat n} : Set (ErrataUSpace errataUltrafilterSet)) := by
  rw [← isOpen_compl_iff]
  intro u _
  have hcompl : ({n}ᶜ : Set ℕ) ∈ (u.1 : Ultrafilter ℕ) :=
    (Ultrafilter.mem_or_compl_mem u.1 {n}).resolve_left (errataUltrafilterSet_singleton_notMem u n)
  refine ⟨{n}ᶜ, hcompl, fun v _ h ↦ by simp at h, fun m hm ↦ ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hm ⊢
  exact fun heq ↦ hm (ErrataUSpace.nat.inj heq)

/-- Hausdorff separation on `ErrataUSpace errataUltrafilterSet`. -/
instance instT2SpaceErrataUSpace : T2Space (ErrataUSpace errataUltrafilterSet) where
  t2 x y hxy := by
    cases x <;> cases y
    · rename_i u v
      have huv : u.1 ≠ v.1 := fun h ↦ hxy (by congr 1; exact Subtype.ext h)
      obtain ⟨A, huA, hvA⟩ : ∃ A ∈ u.1, A ∉ v.1 := by
        by_contra! h
        apply huv
        ext s
        exact ⟨fun hs ↦ h s hs, fun hs ↦ by
          by_contra hs'
          have hsc : sᶜ ∈ u.1 := (Ultrafilter.mem_or_compl_mem u.1 s).resolve_left hs'
          have hmt : s ∩ sᶜ = ∅ := Set.inter_compl_self s
          exact Ultrafilter.empty_notMem (hmt ▸ Filter.inter_mem hs (h sᶜ hsc))⟩
      refine ⟨errataUClopen _ A, (errataUClopen _ A)ᶜ, isOpen_errataUClopen _ A,
        (isClosed_errataUClopen _ A).isOpen_compl, Or.inl ⟨u, rfl, huA⟩, fun h ↦ hvA (by
          rcases h with ⟨w, hw, hwA⟩ | ⟨_, _, hn⟩
          · cases hw
            exact hwA
          · cases hn),
        disjoint_compl_right⟩
    · exact ⟨{ErrataUSpace.sink}ᶜ, {ErrataUSpace.sink},
        (isClosed_errataUSpace_sink _).isOpen_compl, isOpen_errataUSpace_sink _,
        by simp, rfl, disjoint_compl_left⟩
    · exact ⟨{ErrataUSpace.zero}ᶜ, {ErrataUSpace.zero},
        (isClosed_errataUSpace_zero _).isOpen_compl, isOpen_errataUSpace_zero _,
        by simp, rfl, disjoint_compl_left⟩
    · rename_i u n
      exact ⟨{ErrataUSpace.nat n}ᶜ, {ErrataUSpace.nat n},
        (isClosed_errataUSpace_nat n).isOpen_compl, isOpen_errataUSpace_nat _ n,
        by simp, rfl, disjoint_compl_left⟩
    · exact ⟨{ErrataUSpace.sink}, {ErrataUSpace.sink}ᶜ, isOpen_errataUSpace_sink _,
        (isClosed_errataUSpace_sink _).isOpen_compl, rfl, by simp, disjoint_compl_right⟩
    · exact absurd rfl hxy
    · exact ⟨{ErrataUSpace.sink}, {ErrataUSpace.zero}, isOpen_errataUSpace_sink _,
        isOpen_errataUSpace_zero _, rfl, rfl, Set.disjoint_singleton.mpr (fun h ↦ by cases h)⟩
    · rename_i n
      exact ⟨{ErrataUSpace.sink}, {ErrataUSpace.nat n}, isOpen_errataUSpace_sink _,
        isOpen_errataUSpace_nat _ n, rfl, rfl, Set.disjoint_singleton.mpr (fun h ↦ by cases h)⟩
    · exact ⟨{ErrataUSpace.zero}, {ErrataUSpace.zero}ᶜ, isOpen_errataUSpace_zero _,
        (isClosed_errataUSpace_zero _).isOpen_compl, rfl, by simp, disjoint_compl_right⟩
    · exact ⟨{ErrataUSpace.zero}, {ErrataUSpace.sink}, isOpen_errataUSpace_zero _,
        isOpen_errataUSpace_sink _, rfl, rfl, Set.disjoint_singleton.mpr (fun h ↦ by cases h)⟩
    · exact absurd rfl hxy
    · rename_i n
      exact ⟨{ErrataUSpace.zero}, {ErrataUSpace.nat n}, isOpen_errataUSpace_zero _,
        isOpen_errataUSpace_nat _ n, rfl, rfl, Set.disjoint_singleton.mpr (fun h ↦ by cases h)⟩
    · rename_i n u
      exact ⟨{ErrataUSpace.nat n}, {ErrataUSpace.nat n}ᶜ, isOpen_errataUSpace_nat _ n,
        (isClosed_errataUSpace_nat n).isOpen_compl, rfl, by simp, disjoint_compl_right⟩
    · rename_i n
      exact ⟨{ErrataUSpace.nat n}, {ErrataUSpace.sink}, isOpen_errataUSpace_nat _ n,
        isOpen_errataUSpace_sink _, rfl, rfl, Set.disjoint_singleton.mpr (fun h ↦ by cases h)⟩
    · rename_i n
      exact ⟨{ErrataUSpace.nat n}, {ErrataUSpace.zero}, isOpen_errataUSpace_nat _ n,
        isOpen_errataUSpace_zero _, rfl, rfl, Set.disjoint_singleton.mpr (fun h ↦ by cases h)⟩
    · rename_i n m
      exact ⟨{ErrataUSpace.nat n}, {ErrataUSpace.nat m}, isOpen_errataUSpace_nat _ n,
        isOpen_errataUSpace_nat _ m, rfl, rfl, Set.disjoint_singleton.mpr hxy⟩

/-- Regularity (zero-dimensionality via clopen neighborhoods) of
`ErrataUSpace errataUltrafilterSet`. -/
instance instRegularSpaceErrataUSpace : RegularSpace (ErrataUSpace errataUltrafilterSet) := by
  refine RegularSpace.of_exists_mem_nhds_isClosed_subset fun x U hxU ↦ ?_
  rw [mem_nhds_iff] at hxU
  obtain ⟨O, hOU, hOo, hxO⟩ := hxU
  rcases x with u | _ | _ | n
  · obtain ⟨A, huA, h1, h2⟩ := hOo u hxO
    refine ⟨errataUClopen _ A, ?_, isClosed_errataUClopen _ A, ?_⟩
    · exact (isOpen_errataUClopen _ A).mem_nhds (Or.inl ⟨u, rfl, huA⟩)
    · rintro y (⟨v, rfl, hvA⟩ | ⟨n, hn, rfl⟩)
      · exact hOU (h1 v hvA)
      · exact hOU (h2 n hn)
  · exact ⟨{ErrataUSpace.sink}, (isOpen_errataUSpace_sink _).mem_nhds rfl,
      isClosed_errataUSpace_sink _, Set.singleton_subset_iff.mpr (hOU hxO)⟩
  · exact ⟨{ErrataUSpace.zero}, (isOpen_errataUSpace_zero _).mem_nhds rfl,
      isClosed_errataUSpace_zero _, Set.singleton_subset_iff.mpr (hOU hxO)⟩
  · exact ⟨{ErrataUSpace.nat n}, (isOpen_errataUSpace_nat _ n).mem_nhds rfl,
      isClosed_errataUSpace_nat n, Set.singleton_subset_iff.mpr (hOU hxO)⟩

/-- Ternary multiplication on `ErrataUSpace I` sending `(nat k, nat (swapEvenOdd k), nat k)` to
`zero` and all other triples to `sink`. -/
noncomputable def errataUTmul (I : Set (Ultrafilter ℕ)) (a b c : ErrataUSpace I) :
    ErrataUSpace I :=
  match a with
  | ErrataUSpace.nat k =>
      match b with
      | ErrataUSpace.nat m =>
          match c with
          | ErrataUSpace.nat r =>
              if m = swapEvenOdd k ∧ r = k then ErrataUSpace.zero else ErrataUSpace.sink
          | _ => ErrataUSpace.sink
      | _ => ErrataUSpace.sink
  | _ => ErrataUSpace.sink

private lemma errataUTmul_eq_zero_or_sink {I : Set (Ultrafilter ℕ)} (a b c : ErrataUSpace I) :
    errataUTmul I a b c = ErrataUSpace.zero ∨ errataUTmul I a b c = ErrataUSpace.sink := by
  cases a <;> cases b <;> cases c <;> try exact Or.inr rfl
  simp only [errataUTmul]
  split_ifs <;> simp

private lemma errataUTmul_zero_or_sink_left {I : Set (Ultrafilter ℕ)} {a b c : ErrataUSpace I}
    (ha : a = ErrataUSpace.zero ∨ a = ErrataUSpace.sink) :
    errataUTmul I a b c = ErrataUSpace.sink := by
  rcases ha with rfl | rfl <;> simp [errataUTmul]

private lemma errataUTmul_zero_or_sink_right {I : Set (Ultrafilter ℕ)} {a b c : ErrataUSpace I}
    (hc : c = ErrataUSpace.zero ∨ c = ErrataUSpace.sink) :
    errataUTmul I a b c = ErrataUSpace.sink := by
  rcases hc with rfl | rfl <;> cases a <;> cases b <;> simp [errataUTmul]

/-- Ternary semigroup structure on `ErrataUSpace errataUltrafilterSet`. -/
instance instTernarySemigroupErrataUSpace :
    TernarySemigroup (ErrataUSpace errataUltrafilterSet) where
  tmul := errataUTmul errataUltrafilterSet
  tmul_assoc_left a b c d e := by
    have h1 := errataUTmul_zero_or_sink_left (b := d) (c := e) (errataUTmul_eq_zero_or_sink a b c)
    have h2 : errataUTmul errataUltrafilterSet a (errataUTmul errataUltrafilterSet b c d) e =
        ErrataUSpace.sink := by
      rcases errataUTmul_eq_zero_or_sink b c d with h | h <;> rw [h] <;> cases a <;>
        simp [errataUTmul]
    rw [h1, h2]
  tmul_assoc_right a b c d e := by
    have h2 : errataUTmul errataUltrafilterSet a (errataUTmul errataUltrafilterSet b c d) e =
        ErrataUSpace.sink := by
      rcases errataUTmul_eq_zero_or_sink b c d with h | h <;> rw [h] <;> cases a <;>
        simp [errataUTmul]
    have h3 := errataUTmul_zero_or_sink_right (a := a) (b := b) (errataUTmul_eq_zero_or_sink c d e)
    rw [h2, h3]

private lemma tmul_errataUSpace_eq (a b c : ErrataUSpace errataUltrafilterSet) :
    tmul a b c = errataUTmul errataUltrafilterSet a b c := rfl

private lemma errataUTmul_eq_sink_of {I : Set (Ultrafilter ℕ)} {a b c : ErrataUSpace I}
    (h : ¬ ∃ k : ℕ, a = ErrataUSpace.nat k ∧ b = ErrataUSpace.nat (swapEvenOdd k) ∧
      c = ErrataUSpace.nat k) :
    errataUTmul I a b c = ErrataUSpace.sink := by
  rcases a with _ | _ | _ | k <;> rcases b with _ | _ | _ | m <;>
    rcases c with _ | _ | _ | r <;> try rfl
  simp only [errataUTmul]
  rw [ite_eq_right_iff]
  rintro ⟨hm, hr⟩
  exact absurd ⟨k, rfl, hm ▸ rfl, hr ▸ rfl⟩ h

/-- Topological ternary semigroup structure on `ErrataUSpace errataUltrafilterSet`. -/
instance instTopologicalTernarySemigroupErrataUSpace :
    TopologicalTernarySemigroup (ErrataUSpace errataUltrafilterSet) where
  nonempty := ⟨ErrataUSpace.sink⟩
  t2Space := instT2SpaceErrataUSpace
  continuous_tmul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨a, b, c⟩
    let I := errataUltrafilterSet
    have hconst : ∀ (U V W : Set (ErrataUSpace I)),
        IsOpen U → IsOpen V → IsOpen W → a ∈ U → b ∈ V → c ∈ W →
        (∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ W,
          tmul x y z = tmul a b c) →
        ContinuousAt (tmulUncurry (ErrataUSpace I)) (a, b, c) := by
      intro U V W hUo hVo hWo haU hbV hcW hEq
      have hnhds : U ×ˢ (V ×ˢ W) ∈ 𝓝 (a, b, c) :=
        (hUo.prod (hVo.prod hWo)).mem_nhds ⟨haU, hbV, hcW⟩
      exact ContinuousAt.congr_of_eventuallyEq continuousAt_const
        (Filter.eventually_of_mem hnhds fun ⟨x, y, z⟩ ⟨hx, hy, hz⟩ ↦ hEq x hx y hy z hz)
    have hAvoid : ∀ (u : I) (n : ℕ),
        ∃ U : Set (ErrataUSpace I), IsOpen U ∧ ErrataUSpace.ideal u ∈ U ∧
          ErrataUSpace.nat n ∉ U := by
      intro u n
      have hc : ({n}ᶜ : Set ℕ) ∈ u.1 :=
        (Ultrafilter.mem_or_compl_mem u.1 {n}).resolve_left
          (errataUltrafilterSet_singleton_notMem u n)
      refine ⟨errataUClopen I {n}ᶜ, isOpen_errataUClopen I {n}ᶜ, Or.inl ⟨u, rfl, hc⟩, ?_⟩
      rintro (⟨_, h, _⟩ | ⟨m, hm, hm'⟩)
      · cases h
      · cases hm'
        exact hm rfl
    have hconstSink : ∀ (U V W : Set (ErrataUSpace I)),
        IsOpen U → IsOpen V → IsOpen W → a ∈ U → b ∈ V → c ∈ W →
        (∀ x ∈ U, ∀ y ∈ V, ∀ z ∈ W,
          ¬ ∃ k : ℕ, x = ErrataUSpace.nat k ∧ y = ErrataUSpace.nat (swapEvenOdd k) ∧
            z = ErrataUSpace.nat k) →
        ContinuousAt (tmulUncurry (ErrataUSpace I)) (a, b, c) := by
      intro U V W hUo hVo hWo haU hbV hcW hno
      refine hconst U V W hUo hVo hWo haU hbV hcW fun x hx y hy z hz ↦ ?_
      rw [tmul_errataUSpace_eq, tmul_errataUSpace_eq,
        errataUTmul_eq_sink_of (hno x hx y hy z hz),
        errataUTmul_eq_sink_of (hno a haU b hbV c hcW)]
    rcases a with u | _ | _ | k
    · rcases b with v | _ | _ | m
      · obtain ⟨A, huA, hvA⟩ : ∃ A ∈ u.1, (swapEvenOdd '' A)ᶜ ∈ v.1 := by
          have hne : Ultrafilter.map swapEvenOdd u.1 ≠ v.1 := errataUltrafilterSet_map_ne u v
          by_contra! h
          apply hne
          ext s
          constructor
          · intro hs
            rw [Ultrafilter.mem_map] at hs
            by_contra hsv
            have hsc : sᶜ ∈ v.1 := (Ultrafilter.mem_or_compl_mem v.1 s).resolve_left hsv
            have h1 := h (swapEvenOdd ⁻¹' s) hs
            have hsub : swapEvenOdd '' (swapEvenOdd ⁻¹' s) ⊆ s := Set.image_preimage_subset _ _
            have h2 : s ∈ v.1 := by
              by_contra hns
              exact h1 (Filter.mem_of_superset hsc (Set.compl_subset_compl.mpr hsub))
            exact hsv h2
          · intro hs
            rw [Ultrafilter.mem_map]
            by_contra hs'
            have hsc : (swapEvenOdd ⁻¹' s)ᶜ ∈ u.1 :=
              (Ultrafilter.mem_or_compl_mem u.1 _).resolve_left hs'
            have h1 := h _ hsc
            have himg : swapEvenOdd '' ((swapEvenOdd ⁻¹' s)ᶜ) = sᶜ := by
              ext y
              simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_preimage]
              constructor
              · rintro ⟨x, hx, rfl⟩
                exact hx
              · intro hy
                exact ⟨swapEvenOdd y, by rwa [swapEvenOdd_involutive y], swapEvenOdd_involutive y⟩
            rw [himg] at h1
            exact h1 (by simpa using hs)
        refine hconstSink (errataUClopen I A) (errataUClopen I (swapEvenOdd '' A)ᶜ) Set.univ
          (isOpen_errataUClopen I A) (isOpen_errataUClopen I _) isOpen_univ
          (Or.inl ⟨u, rfl, huA⟩) (Or.inl ⟨v, rfl, hvA⟩) trivial ?_
        rintro x hx y hy _ _ ⟨k, rfl, rfl, _⟩
        rcases hx with ⟨_, hx, _⟩ | ⟨k', hk', hkEq⟩
        · cases hx
        · rcases hy with ⟨_, hy, _⟩ | ⟨m', hm', hmEq⟩
          · cases hy
          · obtain rfl := ErrataUSpace.nat.inj hkEq
            obtain rfl := ErrataUSpace.nat.inj hmEq
            exact hm' ⟨k, hk', rfl⟩
      · exact hconstSink Set.univ {ErrataUSpace.sink} Set.univ isOpen_univ
          (isOpen_errataUSpace_sink I) isOpen_univ trivial rfl trivial
          fun _ _ _ hy _ _ ⟨_, _, h, _⟩ ↦ by cases hy ▸ h
      · exact hconstSink Set.univ {ErrataUSpace.zero} Set.univ isOpen_univ
          (isOpen_errataUSpace_zero I) isOpen_univ trivial rfl trivial
          fun _ _ _ hy _ _ ⟨_, _, h, _⟩ ↦ by cases hy ▸ h
      · obtain ⟨U, hUo, huU, hkU⟩ := hAvoid u (swapEvenOdd m)
        exact hconstSink U {ErrataUSpace.nat m} Set.univ hUo (isOpen_errataUSpace_nat I m)
          isOpen_univ huU rfl trivial fun x hx y hy _ _ ⟨k, hx', hy', _⟩ ↦ by
          obtain rfl := ErrataUSpace.nat.inj (hy.symm.trans hy').symm
          rw [swapEvenOdd_involutive] at hkU
          exact hkU (hx'.symm ▸ hx)
    · exact hconstSink {ErrataUSpace.sink} Set.univ Set.univ (isOpen_errataUSpace_sink I)
        isOpen_univ isOpen_univ rfl trivial trivial fun _ hx _ _ _ _ ⟨_, h, _⟩ ↦ by cases hx ▸ h
    · exact hconstSink {ErrataUSpace.zero} Set.univ Set.univ (isOpen_errataUSpace_zero I)
        isOpen_univ isOpen_univ rfl trivial trivial fun _ hx _ _ _ _ ⟨_, h, _⟩ ↦ by cases hx ▸ h
    · rcases b with v | _ | _ | m
      · obtain ⟨V, hVo, hvV, hmV⟩ := hAvoid v (swapEvenOdd k)
        exact hconstSink {ErrataUSpace.nat k} V Set.univ (isOpen_errataUSpace_nat I k) hVo
          isOpen_univ rfl hvV trivial fun x hx y hy _ _ ⟨k', hx', hy', _⟩ ↦ by
          obtain rfl := ErrataUSpace.nat.inj (hx ▸ hx')
          exact hmV (hy' ▸ hy)
      · exact hconstSink {ErrataUSpace.nat k} {ErrataUSpace.sink} Set.univ
          (isOpen_errataUSpace_nat I k) (isOpen_errataUSpace_sink I) isOpen_univ rfl rfl trivial
          fun _ _ _ hy _ _ ⟨_, _, h, _⟩ ↦ by cases hy ▸ h
      · exact hconstSink {ErrataUSpace.nat k} {ErrataUSpace.zero} Set.univ
          (isOpen_errataUSpace_nat I k) (isOpen_errataUSpace_zero I) isOpen_univ rfl rfl trivial
          fun _ _ _ hy _ _ ⟨_, _, h, _⟩ ↦ by cases hy ▸ h
      · rcases c with w | _ | _ | r
        · obtain ⟨W, hWo, hwW, hkW⟩ := hAvoid w k
          exact hconstSink {ErrataUSpace.nat k} {ErrataUSpace.nat m} W
            (isOpen_errataUSpace_nat I k) (isOpen_errataUSpace_nat I m) hWo rfl rfl hwW
            fun x hx _ _ z hz ⟨k', hx', _, hz'⟩ ↦ by
            obtain rfl := ErrataUSpace.nat.inj (hx ▸ hx')
            exact hkW (hz' ▸ hz)
        · exact hconstSink {ErrataUSpace.nat k} {ErrataUSpace.nat m} {ErrataUSpace.sink}
            (isOpen_errataUSpace_nat I k) (isOpen_errataUSpace_nat I m)
            (isOpen_errataUSpace_sink I) rfl rfl rfl
            fun _ _ _ _ _ hz ⟨_, _, _, h⟩ ↦ by cases hz ▸ h
        · exact hconstSink {ErrataUSpace.nat k} {ErrataUSpace.nat m} {ErrataUSpace.zero}
            (isOpen_errataUSpace_nat I k) (isOpen_errataUSpace_nat I m)
            (isOpen_errataUSpace_zero I) rfl rfl rfl
            fun _ _ _ _ _ hz ⟨_, _, _, h⟩ ↦ by cases hz ▸ h
        · exact hconst {ErrataUSpace.nat k} {ErrataUSpace.nat m} {ErrataUSpace.nat r}
            (isOpen_errataUSpace_nat I k) (isOpen_errataUSpace_nat I m)
            (isOpen_errataUSpace_nat I r) rfl rfl rfl fun x hx y hy z hz ↦ by rw [hx, hy, hz]

/-- The regular closed ternary ideal `Set.range ideal ∪ {sink}` of `ErrataUSpace I`. -/
def errataUltrafilterIdeal (I : Set (Ultrafilter ℕ)) : Set (ErrataUSpace I) :=
  { x | x = ErrataUSpace.sink ∨ ∃ u : I, x = ErrataUSpace.ideal u }

/-- `errataUltrafilterIdeal errataUltrafilterSet` is a regular closed ternary ideal. -/
theorem isRegularIdeal_errataUltrafilterIdeal :
    IsRegularIdeal (errataUltrafilterIdeal errataUltrafilterSet) := by
  refine ⟨⟨⟨ErrataUSpace.sink, Or.inl rfl⟩, ?_, ?_, ?_⟩, ?_, fun s hs ↦ ?_⟩
  · intro a b x hx
    refine Or.inl ?_
    rw [tmul_errataUSpace_eq, errataUTmul_eq_sink_of]
    rintro ⟨_, _, _, h⟩
    rcases hx with rfl | ⟨_, rfl⟩ <;> cases h
  · intro a b x hx
    refine Or.inl ?_
    rw [tmul_errataUSpace_eq, errataUTmul_eq_sink_of]
    rintro ⟨_, _, h, _⟩
    rcases hx with rfl | ⟨_, rfl⟩ <;> cases h
  · intro a b x hx
    refine Or.inl ?_
    rw [tmul_errataUSpace_eq, errataUTmul_eq_sink_of]
    rintro ⟨_, h, _, _⟩
    rcases hx with rfl | ⟨_, rfl⟩ <;> cases h
  · rw [← isOpen_compl_iff]
    change ∀ u : errataUltrafilterSet, ErrataUSpace.ideal u ∈ (errataUltrafilterIdeal _)ᶜ → _
    exact fun u hu ↦ absurd (Or.inr ⟨u, rfl⟩) hu
  · rcases s with u | _ | _ | n
    · exact absurd (Or.inr ⟨u, rfl⟩) hs
    · exact absurd (Or.inl rfl) hs
    · refine ⟨{ErrataUSpace.zero}, {ErrataUSpace.zero}ᶜ, isOpen_errataUSpace_zero _,
        (isClosed_errataUSpace_zero _).isOpen_compl, rfl, fun x hx h ↦ ?_,
        disjoint_compl_right⟩
      rcases hx with rfl | ⟨u, rfl⟩ <;> cases h
    · refine ⟨{ErrataUSpace.nat n}, {ErrataUSpace.nat n}ᶜ, isOpen_errataUSpace_nat _ n,
        (isClosed_errataUSpace_nat n).isOpen_compl, rfl, fun x hx h ↦ ?_,
        disjoint_compl_right⟩
      rcases hx with rfl | ⟨u, rfl⟩ <;> cases h

private lemma isOpen_errataUSpace_iff (I : Set (Ultrafilter ℕ)) (U : Set (ErrataUSpace I)) :
    IsOpen U ↔ ∀ u : I, ErrataUSpace.ideal u ∈ U →
      ∃ A ∈ (u.1 : Ultrafilter ℕ),
        (∀ v : I, A ∈ (v.1 : Ultrafilter ℕ) → ErrataUSpace.ideal v ∈ U) ∧
        (∀ n ∈ A, ErrataUSpace.nat n ∈ U) := by
  change (instTopologicalSpaceErrataUSpace I).IsOpen U ↔ _
  rfl

private lemma finite_compl_nat_of_open_superset_ideal {V : Set (ErrataUSpace errataUltrafilterSet)}
    (hVo : IsOpen V) (hIV : errataUltrafilterIdeal errataUltrafilterSet ⊆ V) :
    { n : ℕ | ErrataUSpace.nat n ∉ V }.Finite := by
  by_contra hinf
  obtain ⟨u, huB⟩ := errataUltrafilterSet_hits_infinite hinf
  rw [isOpen_errataUSpace_iff] at hVo
  obtain ⟨A, huA, _, h2⟩ := hVo u (hIV (Or.inr ⟨u, rfl⟩))
  obtain ⟨n, hnB, hnA⟩ := u.1.nonempty_of_mem (Filter.inter_mem huB huA)
  exact hnB (h2 n hnA)

/-- `ReesQuotient (ErrataUSpace errataUltrafilterSet) (errataUltrafilterIdeal ...)` is compact. -/
theorem compactSpace_reesQuotient_errataUltrafilter :
    CompactSpace
      (ReesQuotient (ErrataUSpace errataUltrafilterSet)
        (errataUltrafilterIdeal errataUltrafilterSet)) := by
  classical
  let π := Quotient.mk (reesSetoid (errataUltrafilterIdeal errataUltrafilterSet))
  let q₀ := π ErrataUSpace.sink
  refine ⟨isCompact_iff_finite_subcover.mpr fun {ι} U hUo hUcov ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hUcov (Set.mem_univ q₀))
  obtain ⟨iz, hiz⟩ := Set.mem_iUnion.mp (hUcov (Set.mem_univ (π ErrataUSpace.zero)))
  let V : Set (ErrataUSpace errataUltrafilterSet) := π ⁻¹' (U i₀)
  have hVo : IsOpen V := (hUo i₀).preimage continuous_quotient_mk'
  have hIV : errataUltrafilterIdeal errataUltrafilterSet ⊆ V := fun x hx ↦ by
    have heq : π x = q₀ := Quotient.sound ((reesSetoid_apply _ _ _).mpr
      (Or.inl ⟨hx, Or.inl rfl⟩))
    change π x ∈ U i₀
    rwa [heq]
  have hfin : { n : ℕ | ErrataUSpace.nat n ∉ V }.Finite :=
    finite_compl_nat_of_open_superset_ideal hVo hIV
  have hex : ∀ n : hfin.toFinset, ∃ i : ι, π (ErrataUSpace.nat n.1) ∈ U i :=
    fun n ↦ Set.mem_iUnion.mp (hUcov (Set.mem_univ _))
  choose idx hidx using hex
  refine ⟨insert i₀ (insert iz (hfin.toFinset.attach.image fun n ↦ idx n)), fun q _ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective q
  rcases x with u | _ | _ | n
  · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hIV (Or.inr ⟨u, rfl⟩)⟩
  · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hi₀⟩
  · exact Set.mem_iUnion₂.mpr ⟨iz, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hiz⟩
  · by_cases hn : ErrataUSpace.nat n ∈ V
    · exact Set.mem_iUnion₂.mpr ⟨i₀, Finset.mem_insert_self _ _, hn⟩
    · have hmem : n ∈ hfin.toFinset := hfin.mem_toFinset.mpr hn
      refine Set.mem_iUnion₂.mpr ⟨idx ⟨n, hmem⟩, Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem ?_), hidx ⟨n, hmem⟩⟩
      exact Finset.mem_image.mpr ⟨⟨n, hmem⟩, Finset.mem_attach _ _, rfl⟩

/-- `ReesQuotient (ErrataUSpace errataUltrafilterSet) (errataUltrafilterIdeal ...)` is a
Hausdorff $k_w$-space. -/
theorem isKwSpace_reesQuotient_errataUltrafilter :
    IsKwSpace
      (ReesQuotient (ErrataUSpace errataUltrafilterSet)
        (errataUltrafilterIdeal errataUltrafilterSet)) := by
  have : T2Space
      (ReesQuotient (ErrataUSpace errataUltrafilterSet)
        (errataUltrafilterIdeal errataUltrafilterSet)) :=
    t2Space_reesQuotient_of_isRegularIdeal isRegularIdeal_errataUltrafilterIdeal
  have : CompactSpace
      (ReesQuotient (ErrataUSpace errataUltrafilterSet)
        (errataUltrafilterIdeal errataUltrafilterSet)) :=
    compactSpace_reesQuotient_errataUltrafilter
  exact IsKwSpace.of_compactSpace

/-- `(ErrataUSpace errataUltrafilterSet, errataUltrafilterIdeal ...)` satisfies
`HasKwDecomposition` (even with `J = {0}` and `K'_0 = Set.univ`). -/
theorem hasKwDecomposition_errataUltrafilter :
    HasKwDecomposition (ErrataUSpace errataUltrafilterSet)
      (errataUltrafilterIdeal errataUltrafilterSet) := by
  let S' := ErrataUSpace errataUltrafilterSet
  let I' := errataUltrafilterIdeal errataUltrafilterSet
  have hcompQ : CompactSpace (ReesQuotient S' I') := compactSpace_reesQuotient_errataUltrafilter
  have hcompExt : IsCompact (Set.univ : Set (ReesExteriorSpace S' I')) := by
    refine isCompact_iff_finite_subcover.mpr fun {ι} U hUo hUcov ↦ ?_
    let valExt : ReesExteriorSpace S' I' → S' := Subtype.val
    have hOo_ex : ∀ i, ∃ O : Set S',
        @IsOpen S' (saturatedIdealTopology S' I') O ∧ valExt ⁻¹' O = U i := fun i ↦
      (@isOpen_induced_iff (ReesExteriorSpace S' I') S' (saturatedIdealTopology S' I')
        (U i) valExt).mp (hUo i)
    choose O hOo hOU using hOo_ex
    have hWex : ∀ i, ∃ W : Set (ReesQuotient S' I'),
        IsOpen W ∧ Quotient.mk (reesSetoid I') ⁻¹' W = O i := by
      intro i
      have hOi : @IsOpen S' (saturatedIdealTopology S' I') (O i) := hOo i
      rw [saturatedIdealTopology_eq_induced, isOpen_induced_iff] at hOi
      exact hOi
    choose W hWo hWO using hWex
    obtain ⟨u₀, _⟩ := errataUltrafilterSet_hits_infinite Set.infinite_univ
    have hu₀_notInt : ErrataUSpace.ideal u₀ ∉ interior I' := by
      intro hint
      obtain ⟨U₀, hU₀I, hU₀o, hu₀U⟩ := mem_interior.mp hint
      rw [isOpen_errataUSpace_iff] at hU₀o
      obtain ⟨A, huA, _, h2⟩ := hU₀o u₀ hu₀U
      obtain ⟨n, hnA⟩ := u₀.1.nonempty_of_mem huA
      rcases hU₀I (h2 n hnA) with h | ⟨_, h⟩ <;> cases h
    have hsurj : ∀ q : ReesQuotient S' I',
        ∃ x : ReesExteriorSpace S' I', Quotient.mk (reesSetoid I') x.1 = q := by
      intro q
      obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
      rcases y with u | _ | _ | n
      · refine ⟨(⟨ErrataUSpace.ideal u₀, ⟨trivial, hu₀_notInt⟩⟩ : ReesExteriorSpace S' I'), ?_⟩
        exact Quotient.sound ((reesSetoid_apply I' _ _).mpr
          (Or.inl ⟨Or.inr ⟨u₀, rfl⟩, Or.inr ⟨u, rfl⟩⟩))
      · refine ⟨(⟨ErrataUSpace.ideal u₀, ⟨trivial, hu₀_notInt⟩⟩ : ReesExteriorSpace S' I'), ?_⟩
        exact Quotient.sound ((reesSetoid_apply I' _ _).mpr
          (Or.inl ⟨Or.inr ⟨u₀, rfl⟩, Or.inl rfl⟩))
      · refine ⟨(⟨ErrataUSpace.zero, ⟨trivial, fun h ↦ ?_⟩⟩ : ReesExteriorSpace S' I'), rfl⟩
        rcases interior_subset h with h' | ⟨_, h'⟩ <;> cases h'
      · refine ⟨(⟨ErrataUSpace.nat n, ⟨trivial, fun h ↦ ?_⟩⟩ : ReesExteriorSpace S' I'), rfl⟩
        rcases interior_subset h with h' | ⟨_, h'⟩ <;> cases h'
    have hcovW : (Set.univ : Set (ReesQuotient S' I')) ⊆ ⋃ i, W i := by
      intro q _
      obtain ⟨x, rfl⟩ := hsurj q
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hUcov (Set.mem_univ x))
      refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      have : x ∈ valExt ⁻¹' O i := hOU i ▸ hi
      rw [← hWO i] at this
      exact this
    obtain ⟨t, ht⟩ := hcompQ.isCompact_univ.elim_finite_subcover W hWo hcovW
    refine ⟨t, fun x _ ↦ ?_⟩
    obtain ⟨i, hit, hiW⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ (Quotient.mk (reesSetoid I') x.1)))
    refine Set.mem_iUnion₂.mpr ⟨i, hit, ?_⟩
    have hxO : x ∈ valExt ⁻¹' O i := by
      change Quotient.mk (reesSetoid I') x.1 ∈ W i at hiW
      rw [← hWO i]
      exact hiW
    rwa [hOU i] at hxO
  refine ⟨{0}, fun _ ↦ Set.univ, ⟨by simp, ?_⟩, ⟨by simp, ?_⟩, fun _ ↦ ?_⟩
  · refine Topology.IsCoherentWith.of_continuous_prop fun f hf ↦ ?_
    simpa [continuousOn_univ] using hf Set.univ (by simp)
  · refine Topology.IsCoherentWith.of_continuous_prop fun f hf ↦ ?_
    have h1 : ContinuousOn f Set.univ := by
      simpa using hf Set.univ ⟨⟨0, rfl⟩, by ext; simp⟩
    simpa [continuousOn_univ] using h1
  · refine Or.inr ⟨Set.univ, hcompExt, ?_⟩
    ext x
    simp only [Set.mem_univ, Set.mem_union, true_iff]
    by_cases hxI : x ∈ I'
    · exact Or.inl hxI
    · refine Or.inr ⟨(⟨x, ⟨trivial, fun h ↦ hxI (interior_subset h)⟩⟩ : ReesExteriorSpace S' I'),
        trivial, rfl⟩

/-- The induced ternary multiplication on `ReesQuotient (ErrataUSpace errataUltrafilterSet) ...`
is discontinuous, showing that topological ternary semigroup structure does not pass automatically
to Rees quotients of arbitrary regular Hausdorff topological ternary semigroups. -/
theorem not_continuous_tmul_reesQuotient_errataUltrafilter :
    ¬ @Continuous _ _ _ inferInstance
      (@tmulUncurry
        (ReesQuotient (ErrataUSpace errataUltrafilterSet)
          (errataUltrafilterIdeal errataUltrafilterSet))
        (quotientTernarySemigroup
          (reesSetoid (errataUltrafilterIdeal errataUltrafilterSet))
          (isTernaryCongruence_reesSetoid isRegularIdeal_errataUltrafilterIdeal.1))) := by
  let S' := ErrataUSpace errataUltrafilterSet
  let I' := errataUltrafilterIdeal errataUltrafilterSet
  let _ := quotientTernarySemigroup (reesSetoid I')
    (isTernaryCongruence_reesSetoid isRegularIdeal_errataUltrafilterIdeal.1)
  let π := Quotient.mk (reesSetoid I')
  let q₀ : ReesQuotient S' I' := π ErrataUSpace.sink
  let qzero : ReesQuotient S' I' := π ErrataUSpace.zero
  intro hcont
  have hqzero_closed : IsClosed ({qzero} : Set (ReesQuotient S' I')) := by
    let _ := reesSetoid I'
    rw [← isQuotientMap_quotient_mk'.isClosed_preimage]
    have hpre : Quotient.mk' ⁻¹' {qzero} = {ErrataUSpace.zero} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, qzero]
      constructor
      · intro h
        rcases (reesSetoid_apply I' x ErrataUSpace.zero).mp (Quotient.exact h) with ⟨_, hI⟩ | rfl
        · rcases hI with h' | ⟨_, h'⟩ <;> cases h'
        · rfl
      · rintro rfl
        rfl
    rw [hpre]
    exact isClosed_errataUSpace_zero errataUltrafilterSet
  have hne : q₀ ≠ qzero := by
    intro h
    rcases (reesSetoid_apply I' ErrataUSpace.sink ErrataUSpace.zero).mp (Quotient.exact h) with
      ⟨_, hI⟩ | hEq
    · rcases hI with h' | ⟨_, h'⟩ <;> cases h'
    · cases hEq
  have hcontAt : ContinuousAt (tmulUncurry (ReesQuotient S' I')) (q₀, q₀, q₀) :=
    hcont.continuousAt
  have hnhds : tmulUncurry (ReesQuotient S' I') ⁻¹' ({qzero}ᶜ) ∈ 𝓝 (q₀, q₀, q₀) := by
    refine hcontAt.preimage_mem_nhds (hqzero_closed.isOpen_compl.mem_nhds ?_)
    change tmul q₀ q₀ q₀ ≠ qzero
    have hmul : tmul q₀ q₀ q₀ = q₀ :=
      Quotient.sound ((reesSetoid_apply I' _ _).mpr (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩))
    rwa [hmul]
  rw [nhds_prod_eq, nhds_prod_eq, Filter.mem_prod_iff] at hnhds
  obtain ⟨U, hU, VW, hVW, hUVW⟩ := hnhds
  rw [Filter.mem_prod_iff] at hVW
  obtain ⟨V, hV, W, hW, hVW'⟩ := hVW
  rw [mem_nhds_iff] at hU hV hW
  obtain ⟨U₀, hU₀U, hU₀o, hqU₀⟩ := hU
  obtain ⟨V₀, hV₀V, hV₀o, hqV₀⟩ := hV
  obtain ⟨W₀, hW₀W, hW₀o, hqW₀⟩ := hW
  let G : Set (ReesQuotient S' I') := U₀ ∩ V₀ ∩ W₀
  have hGo : IsOpen G := (hU₀o.inter hV₀o).inter hW₀o
  let preG : Set S' := π ⁻¹' G
  have hpreGo : IsOpen preG := hGo.preimage continuous_quotient_mk'
  have hIpreG : I' ⊆ preG := fun x hx ↦ by
    have heq : π x = q₀ := Quotient.sound ((reesSetoid_apply I' _ _).mpr (Or.inl ⟨hx, Or.inl rfl⟩))
    change π x ∈ G
    rw [heq]
    exact ⟨⟨hqU₀, hqV₀⟩, hqW₀⟩
  have hfin : { n : ℕ | ErrataUSpace.nat n ∉ preG }.Finite :=
    finite_compl_nat_of_open_superset_ideal hpreGo hIpreG
  let N : ℕ := hfin.toFinset.sup id + 1
  let k : ℕ := 2 * N
  have hk_not : k ∉ { n : ℕ | ErrataUSpace.nat n ∉ preG } := by
    intro hmem
    have hle : k ≤ hfin.toFinset.sup id := Finset.le_sup (hfin.mem_toFinset.mpr hmem) (f := id)
    omega
  have hk_mem : ErrataUSpace.nat k ∈ preG := not_not.mp hk_not
  have hfk_not : swapEvenOdd k ∉ { n : ℕ | ErrataUSpace.nat n ∉ preG } := by
    intro hmem
    have hle : swapEvenOdd k ≤ hfin.toFinset.sup id :=
      Finset.le_sup (hfin.mem_toFinset.mpr hmem) (f := id)
    dsimp [swapEvenOdd, k, N] at hle
    split_ifs at hle <;> omega
  have hfk_mem : ErrataUSpace.nat (swapEvenOdd k) ∈ preG := not_not.mp hfk_not
  have hbad : tmul (π (ErrataUSpace.nat k)) (π (ErrataUSpace.nat (swapEvenOdd k)))
      (π (ErrataUSpace.nat k)) ∈ ({qzero}ᶜ : Set (ReesQuotient S' I')) := by
    change tmulUncurry (ReesQuotient S' I')
      (π (ErrataUSpace.nat k), π (ErrataUSpace.nat (swapEvenOdd k)), π (ErrataUSpace.nat k)) ∈
      ({qzero}ᶜ : Set (ReesQuotient S' I'))
    apply hUVW
    refine ⟨hU₀U hk_mem.1.1, hVW' ⟨hV₀V hfk_mem.1.2, hW₀W hk_mem.2⟩⟩
  have hval : tmul (π (ErrataUSpace.nat k)) (π (ErrataUSpace.nat (swapEvenOdd k)))
      (π (ErrataUSpace.nat k)) = qzero := by
    change π (tmul (ErrataUSpace.nat k) (ErrataUSpace.nat (swapEvenOdd k)) (ErrataUSpace.nat k)) =
      qzero
    simp [tmul_errataUSpace_eq, errataUTmul, qzero]
  exact hbad (hval ▸ Set.mem_singleton qzero)

/-- No `TopologicalTernarySemigroup` structure on `ReesQuotient (ErrataUSpace errataUltrafilterSet)`
extending the quotient ternary multiplication exists. -/
theorem not_topologicalTernarySemigroup_reesQuotient_errataUltrafilter :
    ¬ ∃ inst : TopologicalTernarySemigroup
        (ReesQuotient (ErrataUSpace errataUltrafilterSet)
          (errataUltrafilterIdeal errataUltrafilterSet)),
        inst.toTernarySemigroup =
          quotientTernarySemigroup
            (reesSetoid (errataUltrafilterIdeal errataUltrafilterSet))
            (isTernaryCongruence_reesSetoid isRegularIdeal_errataUltrafilterIdeal.1) := by
  rintro ⟨inst, hEq⟩
  apply not_continuous_tmul_reesQuotient_errataUltrafilter
  have hcont := inst.continuous_tmul
  have hfun : @tmulUncurry (ReesQuotient (ErrataUSpace errataUltrafilterSet)
      (errataUltrafilterIdeal errataUltrafilterSet)) inst.toTernarySemigroup =
      @tmulUncurry (ReesQuotient (ErrataUSpace errataUltrafilterSet)
      (errataUltrafilterIdeal errataUltrafilterSet))
      (quotientTernarySemigroup
        (reesSetoid (errataUltrafilterIdeal errataUltrafilterSet))
        (isTernaryCongruence_reesSetoid isRegularIdeal_errataUltrafilterIdeal.1)) :=
    congrArg (@tmulUncurry _) hEq
  rwa [← hfun]

end

end ErrataUltrafilter

/-! ### 3. Counterexample to the open-map remark at line 286 of `main.tex` -/

section OpenMapCounterexample

open scoped NNReal

/-- On the locally compact $\sigma$-compact topological ternary semigroup `NonnegReal` (`[0, ∞)`
under addition) with closed congruence `reesSetoid nonnegRealIdeal` (`[1, ∞)`), the triple
quotient map `π_I × π_I × π_I` is not an open map (witnessed by `(2, 3)^3`, whose projection is
`{(q₀, q₀, q₀)}` with preimage `[1, ∞)^3`, which is not open in `NonnegReal^3`), even though
`isQuotientMap_prod3_of_locallyCompact_sigmaCompact` proves directly that it is a quotient map. -/
theorem not_isOpenMap_prod3_nonnegReal :
    ¬ IsOpenMap
      (Prod.map (Quotient.mk (reesSetoid nonnegRealIdeal))
        (Prod.map (Quotient.mk (reesSetoid nonnegRealIdeal))
          (Quotient.mk (reesSetoid nonnegRealIdeal)))) := by
  intro hopen
  let π := Quotient.mk (reesSetoid nonnegRealIdeal)
  let π₃ : NonnegReal × NonnegReal × NonnegReal →
      ReesQuotient NonnegReal nonnegRealIdeal × ReesQuotient NonnegReal nonnegRealIdeal ×
        ReesQuotient NonnegReal nonnegRealIdeal :=
    Prod.map π (Prod.map π π)
  let U : Set NonnegReal := { x | (2 : ℝ≥0) < x.toNNReal ∧ x.toNNReal < 3 }
  let w : NonnegReal := ⟨(5 / 2 : ℝ≥0)⟩
  have hwU : w ∈ U := by
    refine ⟨NNReal.coe_lt_coe.mp (by norm_num), NNReal.coe_lt_coe.mp (by norm_num)⟩
  have hwI : w ∈ nonnegRealIdeal := NNReal.coe_le_coe.mp (by norm_num)
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const nonnegRealHomeomorph.continuous).inter
      (isOpen_lt nonnegRealHomeomorph.continuous continuous_const)
  have himg_eq : π₃ '' (U ×ˢ U ×ˢ U) = {(π w, π w, π w)} := by
    ext ⟨q₁, q₂, q₃⟩
    refine ⟨?_, fun h ↦ ⟨(w, w, w), ⟨hwU, hwU, hwU⟩, h.symm⟩⟩
    rintro ⟨⟨a, b, c⟩, ⟨ha, hb, hc⟩, hEq⟩
    have haI : a ∈ nonnegRealIdeal := le_trans (by norm_num) ha.1.le
    have hbI : b ∈ nonnegRealIdeal := le_trans (by norm_num) hb.1.le
    have hcI : c ∈ nonnegRealIdeal := le_trans (by norm_num) hc.1.le
    rw [← hEq, Set.mem_singleton_iff]
    exact Prod.ext
      (Quotient.sound ((reesSetoid_apply nonnegRealIdeal a w).mpr (Or.inl ⟨haI, hwI⟩)))
      (Prod.ext
        (Quotient.sound ((reesSetoid_apply nonnegRealIdeal b w).mpr (Or.inl ⟨hbI, hwI⟩)))
        (Quotient.sound ((reesSetoid_apply nonnegRealIdeal c w).mpr (Or.inl ⟨hcI, hwI⟩))))
  have hpre_open : IsOpen (π₃ ⁻¹' {(π w, π w, π w)}) := by
    rw [← himg_eq]
    exact (hopen _ (hUo.prod (hUo.prod hUo))).preimage
      (continuous_quotient_mk'.prodMap (continuous_quotient_mk'.prodMap continuous_quotient_mk'))
  let f : NonnegReal → NonnegReal × NonnegReal × NonnegReal := fun x ↦ (x, w, w)
  have hI_open : IsOpen nonnegRealIdeal := by
    have hpre : f ⁻¹' (π₃ ⁻¹' {(π w, π w, π w)}) = nonnegRealIdeal := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, f]
      refine ⟨fun h ↦ ?_, fun hx ↦ ?_⟩
      · have h1 : π x = π w := congrArg Prod.fst h
        rcases (reesSetoid_apply nonnegRealIdeal x w).mp (Quotient.exact h1) with ⟨hx, _⟩ | rfl
        · exact hx
        · exact hwI
      · exact Prod.ext
          (Quotient.sound ((reesSetoid_apply nonnegRealIdeal x w).mpr (Or.inl ⟨hx, hwI⟩))) rfl
    rw [← hpre]
    exact hpre_open.preimage (continuous_id.prodMk (continuous_const.prodMk continuous_const))
  rcases isOpen_induced_iff.mp hI_open with ⟨W, hWo, hWeq⟩
  have h1W : (1 : ℝ≥0) ∈ W :=
    show (⟨1⟩ : NonnegReal) ∈ NonnegReal.toNNReal ⁻¹' W from hWeq ▸ (le_rfl : (1 : ℝ≥0) ≤ 1)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hWo 1 h1W
  let y : ℝ≥0 := ⟨1 - min ε 1 / 2, by linarith [min_le_right ε 1]⟩
  have hy_dist : dist y 1 < ε := by
    rw [NNReal.dist_eq, abs_lt]
    change -ε < (1 - min ε 1 / 2) - 1 ∧ (1 - min ε 1 / 2) - 1 < ε
    constructor <;> linarith [min_le_left ε 1, lt_min hε zero_lt_one]
  have hyI : NonnegReal.mk y ∈ nonnegRealIdeal := hWeq ▸ hball hy_dist
  have hylt : y < 1 := NNReal.coe_lt_coe.mp (by
    change 1 - min ε 1 / 2 < 1
    linarith [lt_min hε zero_lt_one])
  exact not_le_of_gt hylt hyI

end OpenMapCounterexample

end Papers.arxiv_2408_09747
