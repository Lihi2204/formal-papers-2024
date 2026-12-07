module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yeyuan Chen, Zihan Zhang, "Explicit Folded
   Reed-Solomon and Multiplicity Codes Achieve Relaxed Generalized Singleton Bounds",
   arXiv:2408.15925 (v3), https://arxiv.org/abs/2408.15925v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2408_15925.AffineHypergraph

import Papers.arxiv_2408_15925.AffineFlatPartition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Hyperedge Loss Upper Bounds and Minimal Heavy Reductions

This module formalizes the warm-up and general upper bounds on the total hyperedge loss
(`thm:bound_loss`), together with the minimal heavy subset extraction, translation shift, and
resulting affine-dimension lower bound used in the list-decoding proofs of Chen and Zhang
(`arXiv:2408.15925v3`).
-/

namespace Papers.arxiv_2408_15925

public section

/-! ### Warm-up and full upper bounds on the hyperedge loss -/

/-- Warm-up loss upper bound when every hyperedge contains `0`. -/
theorem sum_hyperedgeLoss_le_of_zero_mem (F : Type*) {V ι : Type*}
    [Field F] [AddCommGroup V] [Module F V] [Fintype ι] [DecidableEq V]
    (F_set : Finset V) (h0 : ∀ v ∈ F_set, v ≠ 0)
    {s : ℕ} {k : ℝ} (hL1 : 1 ≤ F_set.card) (hLs : F_set.card ≤ s) (hk : 0 ≤ k)
    (E : ι → Finset V) (hES : ∀ i, E i ⊆ insert (0 : V) F_set)
    (hE0 : ∀ i, (0 : V) ∈ E i)
    (hproper : ∀ H : Finset V, H ⊂ insert (0 : V) F_set → 2 ≤ H.card →
      (hypergraphWeight (restrictEdges E H) : ℝ) <
        ((H.card - 1 : ℕ) : ℝ) * k / ((s + 2 - H.card : ℕ) : ℝ)) :
    (∑ i : ι, (hyperedgeLoss F (E i) : ℝ)) ≤
      ((F_set.card - Module.finrank F (Submodule.span F (F_set : Set V)) : ℕ) : ℝ) * k /
        ((s - F_set.card + 1 : ℕ) : ℝ) := by
  set L : ℕ := F_set.card
  set ℓ : ℕ := Module.finrank F (Submodule.span F (F_set : Set V))
  set S : Finset V := insert (0 : V) F_set
  have h0notF : (0 : V) ∉ F_set := fun hmem ↦ h0 0 hmem rfl
  have hScard : S.card = L + 1 := Finset.card_insert_of_notMem h0notF
  rcases exists_finset_linearIndependent_span F F_set with ⟨T, hTF, hliT, _, hTcard⟩
  have hℓpos : 1 ≤ ℓ := by
    rcases Finset.card_pos.mp (by omega : 0 < F_set.card) with ⟨v, hv⟩
    have hvne : v ≠ 0 := h0 v hv
    have hle : (F ∙ v) ≤ Submodule.span F (F_set : Set V) :=
      (Submodule.span_singleton_le_iff_mem v _).mpr (Submodule.subset_span hv)
    have : Module.Finite F (Submodule.span F (F_set : Set V)) :=
      Module.Finite.span_of_finite F F_set.finite_toSet
    have h1 := finrank_le_of_le_of_finite hle
    rw [finrank_span_singleton hvne] at h1
    exact h1
  have hℓleL : ℓ ≤ L := by
    dsimp only [ℓ]
    rw [← hTcard]
    exact Finset.card_le_card hTF
  let H : Finset V := S \ T
  have hTS : T ⊆ S := hTF.trans (Finset.subset_insert 0 F_set)
  have h0H : (0 : V) ∈ H :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self 0 F_set, fun h ↦ h0notF (hTF h)⟩
  have hHcard : H.card = L + 1 - ℓ := by
    rw [Finset.card_sdiff_of_subset hTS, hScard, hTcard]
  have hHssub : H ⊂ S := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.sdiff_subset, ?_⟩
    intro heq
    have hcardeq := congrArg Finset.card heq
    omega
  have hpointwise : ∀ i : ι, hyperedgeLoss F (E i) ≤ hyperedgeWeight (restrictEdges E H i) := by
    intro i
    have hdisj : Disjoint (E i ∩ T) (E i ∩ H) := by
      rw [Finset.disjoint_left]
      intro v hvT hvH
      exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hvH).2).2 (Finset.mem_inter.mp hvT).2
    have hunion : (E i ∩ T) ∪ (E i ∩ H) = E i := by
      ext v
      simp only [Finset.mem_union, Finset.mem_inter, H, Finset.mem_sdiff]
      constructor
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
      · intro hv
        by_cases hvT : v ∈ T
        · exact Or.inl ⟨hv, hvT⟩
        · exact Or.inr ⟨hv, hES i hv, hvT⟩
    have hcardSplit : (E i).card = (E i ∩ T).card + (E i ∩ H).card := by
      conv_lhs => rw [← hunion]
      exact Finset.card_union_of_disjoint hdisj
    have h0inEH : (0 : V) ∈ E i ∩ H := Finset.mem_inter.mpr ⟨hE0 i, h0H⟩
    have hEHpos : 1 ≤ (E i ∩ H).card := Finset.card_pos.mpr ⟨0, h0inEH⟩
    have hliSub : LinearIndependent F (fun x : (E i ∩ T : Finset V) ↦ (x : V)) :=
      hliT.comp (fun x ↦ ⟨x.1, (Finset.mem_inter.mp x.2).2⟩)
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    have hdimGe : (E i ∩ T).card ≤ affineDim F (E i) := by
      rw [affineDim_eq_finrank_span_of_zero_mem F (hE0 i)]
      have hsub : Submodule.span F ((E i ∩ T : Finset V) : Set V) ≤
          Submodule.span F ((E i : Finset V) : Set V) :=
        Submodule.span_mono (Finset.coe_subset.mpr Finset.inter_subset_left)
      have : Module.Finite F (Submodule.span F ((E i : Finset V) : Set V)) :=
        Module.Finite.span_of_finite F (E i).finite_toSet
      have hfin := finrank_le_of_le_of_finite hsub
      have hr :
          Set.range (fun x : (E i ∩ T : Finset V) ↦ (x : V)) = ((E i ∩ T : Finset V) : Set V) := by
        ext v
        simp
      have hcard := finrank_span_eq_card hliSub
      rw [hr, Fintype.card_coe] at hcard
      omega
    rw [hyperedgeLoss_def, hyperedgeWeight_def, hyperedgeWeight_def, restrictEdges_def]
    omega
  have hsumNat : ∑ i : ι, hyperedgeLoss F (E i) ≤ hypergraphWeight (restrictEdges E H) := by
    rw [hypergraphWeight_def]
    exact Finset.sum_le_sum fun i _ ↦ hpointwise i
  have hsumReal : (∑ i : ι, (hyperedgeLoss F (E i) : ℝ)) ≤
      (hypergraphWeight (restrictEdges E H) : ℝ) := by
    exact_mod_cast hsumNat
  refine hsumReal.trans ?_
  by_cases hH2 : 2 ≤ H.card
  · have hlt := hproper H hHssub hH2
    have hnum_eq : H.card - 1 = L - ℓ := by omega
    have hden_le : s - L + 1 ≤ s + 2 - H.card := by omega
    have hden_pos : (0 : ℝ) < ((s - L + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < s - L + 1)
    have hden_leR : ((s - L + 1 : ℕ) : ℝ) ≤ ((s + 2 - H.card : ℕ) : ℝ) := by
      exact_mod_cast hden_le
    have hnum_nonneg : (0 : ℝ) ≤ ((L - ℓ : ℕ) : ℝ) * k := by positivity
    rw [hnum_eq] at hlt
    exact hlt.le.trans (div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_leR)
  · have hH1 : H.card ≤ 1 := by omega
    have hwt0 : hypergraphWeight (restrictEdges E H) = 0 :=
      hypergraphWeight_restrict_singleton E hH1
    have hLℓ : L - ℓ = 0 := by omega
    simp [hwt0, hLℓ]

/-- Upper bound on the total hyperedge loss of a geometric agreement hypergraph whose proper
sub-hypergraphs of size at least `2` satisfy the strict weight bound (`thm:bound_loss`). -/
theorem sum_hyperedgeLoss_le (F : Type*) {V ι : Type*}
    [Field F] [AddCommGroup V] [Module F V] [Fintype ι] [DecidableEq V]
    (F_set : Finset V) (h0 : ∀ v ∈ F_set, v ≠ 0)
    {s : ℕ} {k : ℝ} (hL1 : 1 ≤ F_set.card) (hLs : F_set.card ≤ s) (hk : 0 ≤ k)
    (E : ι → Finset V) (hES : ∀ i, E i ⊆ insert (0 : V) F_set)
    (hproper : ∀ H : Finset V, H ⊂ insert (0 : V) F_set → 2 ≤ H.card →
      (hypergraphWeight (restrictEdges E H) : ℝ) <
        ((H.card - 1 : ℕ) : ℝ) * k / ((s + 2 - H.card : ℕ) : ℝ)) :
    (∑ i : ι, (hyperedgeLoss F (E i) : ℝ)) ≤
      ((F_set.card - Module.finrank F (Submodule.span F (F_set : Set V)) : ℕ) : ℝ) * k /
        ((s - F_set.card + 1 : ℕ) : ℝ) := by
  classical
  set L : ℕ := F_set.card
  set ℓ : ℕ := Module.finrank F (Submodule.span F (F_set : Set V))
  set S : Finset V := insert (0 : V) F_set
  have h0notF : (0 : V) ∉ F_set := fun hmem ↦ h0 0 hmem rfl
  have hScard : S.card = L + 1 := Finset.card_insert_of_notMem h0notF
  have hℓpos : 1 ≤ ℓ := by
    rcases Finset.card_pos.mp (by omega : 0 < F_set.card) with ⟨v, hv⟩
    have hle : (F ∙ v) ≤ Submodule.span F (F_set : Set V) :=
      (Submodule.span_singleton_le_iff_mem v _).mpr (Submodule.subset_span hv)
    have : Module.Finite F (Submodule.span F (F_set : Set V)) :=
      Module.Finite.span_of_finite F F_set.finite_toSet
    have h1 := finrank_le_of_le_of_finite hle
    rw [finrank_span_singleton (h0 v hv)] at h1
    exact h1
  have hℓleL : ℓ ≤ L := finrank_span_finset_le_card F_set
  rcases exists_partition_affineDim_eq F F_set h0 rfl hℓpos with
    ⟨H, hHne, hHdisj, hHunion, hHdim⟩
  have hHsub : ∀ j : Fin (ℓ + 1), H j ⊆ S := by
    intro j v hv
    change v ∈ insert (0 : V) F_set
    rw [← hHunion]
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hv⟩
  have hsumHcard : ∑ j : Fin (ℓ + 1), (H j).card = L + 1 := by
    rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hHdisj hij), hHunion, hScard]
  have hHcard_le : ∀ j : Fin (ℓ + 1), (H j).card ≤ L := by
    intro j
    have hsplit := Finset.add_sum_erase Finset.univ (fun r : Fin (ℓ + 1) ↦ (H r).card)
      (Finset.mem_univ j)
    have hrest : ℓ ≤ ∑ r ∈ Finset.univ.erase j, (H r).card := by
      calc
        ℓ = ∑ _r ∈ Finset.univ.erase j, (1 : ℕ) := by
          simp [Finset.card_erase_of_mem, Fintype.card_fin]
        _ ≤ ∑ r ∈ Finset.univ.erase j, (H r).card :=
          Finset.sum_le_sum fun r _ ↦ Finset.card_pos.mpr (hHne r)
    omega
  have hHssub : ∀ j : Fin (ℓ + 1), H j ⊂ S := by
    intro j
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hHsub j, fun heq ↦ ?_⟩
    have hcard := congrArg Finset.card heq
    have hle := hHcard_le j
    omega
  have hpointwise : ∀ i : ι,
      hyperedgeLoss F (E i) ≤ ∑ j : Fin (ℓ + 1), hyperedgeWeight (restrictEdges E (H j) i) := by
    intro i
    rcases (E i).eq_empty_or_nonempty with hEe | hEne
    · simp [hEe]
    · let I : Finset (Fin (ℓ + 1)) := Finset.univ.filter fun j ↦ (E i ∩ H j).Nonempty
      have hIne : I.Nonempty := by
        rcases hEne with ⟨v, hvE⟩
        have hvU : v ∈ Finset.univ.biUnion H := hHunion.symm ▸ hES i hvE
        rcases Finset.mem_biUnion.mp hvU with ⟨j, _, hvj⟩
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨v, Finset.mem_inter.mpr ⟨hvE, hvj⟩⟩⟩⟩
      let h : Fin (ℓ + 1) → V := fun j ↦
        if hj : (E i ∩ H j).Nonempty then hj.choose else (hHne j).choose
      have hhH : ∀ j, h j ∈ H j := by
        intro j
        simp only [h]
        split_ifs with hj
        · exact (Finset.mem_inter.mp hj.choose_spec).2
        · exact (hHne j).choose_spec
      have hIimgSub : I.image h ⊆ E i := by
        intro v hv
        rcases Finset.mem_image.mp hv with ⟨j, hjI, rfl⟩
        have hj : (E i ∩ H j).Nonempty := (Finset.mem_filter.mp hjI).2
        have : h j = hj.choose := by simp [h, hj]
        rw [this]
        exact (Finset.mem_inter.mp hj.choose_spec).1
      have hdimGe : I.card - 1 ≤ affineDim F (E i) := by
        rw [← affineDim_sub_transversal F (hHdim h hhH) hIne]
        exact affineDim_mono F hIimgSub
      have hEeq : E i = Finset.univ.biUnion (fun j : Fin (ℓ + 1) ↦ E i ∩ H j) := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · intro hvE
          have hvU : v ∈ Finset.univ.biUnion H := hHunion.symm ▸ hES i hvE
          rcases Finset.mem_biUnion.mp hvU with ⟨j, _, hvj⟩
          exact ⟨j, hvE, hvj⟩
        · rintro ⟨_, hvE, _⟩
          exact hvE
      have hEcard : (E i).card = ∑ j ∈ I, (E i ∩ H j).card := by
        have hdisjE : Pairwise fun j₁ j₂ : Fin (ℓ + 1) ↦ Disjoint (E i ∩ H j₁) (E i ∩ H j₂) :=
          fun j₁ j₂ hne ↦ (hHdisj hne).mono Finset.inter_subset_right Finset.inter_subset_right
        conv_lhs => rw [hEeq, Finset.card_biUnion (fun j₁ _ j₂ _ hne ↦ hdisjE hne)]
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro j _ hjnotI
        have hnotne : ¬ (E i ∩ H j).Nonempty := by
          intro hne
          exact hjnotI (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
        rw [Finset.not_nonempty_iff_eq_empty.mp hnotne, Finset.card_empty]
      have hwtSum : ∑ j : Fin (ℓ + 1), hyperedgeWeight (restrictEdges E (H j) i) =
          ∑ j ∈ I, ((E i ∩ H j).card - 1) := by
        symm
        calc
          ∑ j ∈ I, ((E i ∩ H j).card - 1)
              = ∑ j ∈ I, hyperedgeWeight (restrictEdges E (H j) i) := by
                simp only [hyperedgeWeight_def, restrictEdges_def]
          _ = ∑ j : Fin (ℓ + 1), hyperedgeWeight (restrictEdges E (H j) i) := by
              apply Finset.sum_subset (Finset.filter_subset _ _)
              intro j _ hjnotI
              have hnotne : ¬ (E i ∩ H j).Nonempty := by
                intro hne
                exact hjnotI (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
              rw [restrictEdges_def, Finset.not_nonempty_iff_eq_empty.mp hnotne,
                hyperedgeWeight_empty]
      have hIcardAdd : (∑ j ∈ I, ((E i ∩ H j).card - 1)) + I.card = (E i).card := by
        have h1 : I.card = ∑ _j ∈ I, (1 : ℕ) := by simp
        rw [hEcard, h1, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j hjI
        have hpos : 1 ≤ (E i ∩ H j).card := Finset.card_pos.mpr (Finset.mem_filter.mp hjI).2
        omega
      have hIpos : 1 ≤ I.card := Finset.card_pos.mpr hIne
      rw [hwtSum, hyperedgeLoss_def, hyperedgeWeight_def]
      omega
  have hsumNat :
      ∑ i : ι, hyperedgeLoss F (E i) ≤
        ∑ j : Fin (ℓ + 1), hypergraphWeight (restrictEdges E (H j)) := by
    calc
      ∑ i : ι, hyperedgeLoss F (E i)
          ≤ ∑ i : ι, ∑ j : Fin (ℓ + 1), hyperedgeWeight (restrictEdges E (H j) i) :=
            Finset.sum_le_sum fun i _ ↦ hpointwise i
      _ = ∑ j : Fin (ℓ + 1), ∑ i : ι, hyperedgeWeight (restrictEdges E (H j) i) :=
            Finset.sum_comm
      _ = ∑ j : Fin (ℓ + 1), hypergraphWeight (restrictEdges E (H j)) := by
            simp only [hypergraphWeight_def]
  have hsumReal :
      (∑ i : ι, (hyperedgeLoss F (E i) : ℝ)) ≤
        ∑ j : Fin (ℓ + 1), (hypergraphWeight (restrictEdges E (H j)) : ℝ) := by
    exact_mod_cast hsumNat
  have hterm : ∀ j : Fin (ℓ + 1),
      (hypergraphWeight (restrictEdges E (H j)) : ℝ) ≤
        (((H j).card - 1 : ℕ) : ℝ) * k / ((s - L + 1 : ℕ) : ℝ) := by
    intro j
    by_cases hHj2 : 2 ≤ (H j).card
    · have hlt := hproper (H j) (hHssub j) hHj2
      have hle := hHcard_le j
      have hden_pos : (0 : ℝ) < ((s - L + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 0 < s - L + 1)
      have hden_le : ((s - L + 1 : ℕ) : ℝ) ≤ ((s + 2 - (H j).card : ℕ) : ℝ) := by
        exact_mod_cast (by omega : s - L + 1 ≤ s + 2 - (H j).card)
      have hnum_nonneg : (0 : ℝ) ≤ (((H j).card - 1 : ℕ) : ℝ) * k := by positivity
      exact hlt.le.trans (div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le)
    · have hHj1 : (H j).card ≤ 1 := by omega
      have hwt0 : hypergraphWeight (restrictEdges E (H j)) = 0 :=
        hypergraphWeight_restrict_singleton E hHj1
      have hsub0 : (H j).card - 1 = 0 := by omega
      simp [hwt0, hsub0]
  have hsumSubNat : ∑ j : Fin (ℓ + 1), ((H j).card - 1) = L - ℓ := by
    have hadd : (∑ j : Fin (ℓ + 1), ((H j).card - 1)) + (ℓ + 1) = L + 1 := by
      have hconst : (ℓ + 1 : ℕ) = ∑ _j : Fin (ℓ + 1), (1 : ℕ) := by
        simp [Fintype.card_fin]
      conv_lhs => rhs; rw [hconst]
      rw [← Finset.sum_add_distrib, ← hsumHcard]
      apply Finset.sum_congr rfl
      intro j _
      have hpos : 1 ≤ (H j).card := Finset.card_pos.mpr (hHne j)
      omega
    omega
  calc
    (∑ i : ι, (hyperedgeLoss F (E i) : ℝ))
        ≤ ∑ j : Fin (ℓ + 1), (hypergraphWeight (restrictEdges E (H j)) : ℝ) := hsumReal
    _ ≤ ∑ j : Fin (ℓ + 1), (((H j).card - 1 : ℕ) : ℝ) * k / ((s - L + 1 : ℕ) : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (∑ j : Fin (ℓ + 1), (((H j).card - 1 : ℕ) : ℝ)) * k / ((s - L + 1 : ℕ) : ℝ) := by
        simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    _ = ((L - ℓ : ℕ) : ℝ) * k / ((s - L + 1 : ℕ) : ℝ) := by
        have hcast : (∑ j : Fin (ℓ + 1), (((H j).card - 1 : ℕ) : ℝ)) = ((L - ℓ : ℕ) : ℝ) := by
          exact_mod_cast hsumSubNat
        rw [hcast]

/-! ### Minimal heavy subset reduction and affine dimension lower bound -/

/-- Extraction of an inclusion-minimal heavy subset of cardinality at least `2`. -/
theorem exists_minimal_heavy_subset {V ι : Type*} [Fintype ι] [DecidableEq V]
    (S : Finset V) (hS : 2 ≤ S.card) (s : ℕ) (k : ℝ)
    (E : ι → Finset V) (hES : ∀ i, E i ⊆ S)
    (hheavy : ((S.card - 1 : ℕ) : ℝ) * k / ((s + 2 - S.card : ℕ) : ℝ) ≤
      (hypergraphWeight E : ℝ)) :
    ∃ S₀ : Finset V, S₀ ⊆ S ∧ 2 ≤ S₀.card ∧
      ((S₀.card - 1 : ℕ) : ℝ) * k / ((s + 2 - S₀.card : ℕ) : ℝ) ≤
        (hypergraphWeight (restrictEdges E S₀) : ℝ) ∧
      ∀ H : Finset V, H ⊂ S₀ → 2 ≤ H.card →
        (hypergraphWeight (restrictEdges E H) : ℝ) <
          ((H.card - 1 : ℕ) : ℝ) * k / ((s + 2 - H.card : ℕ) : ℝ) := by
  classical
  let P : Finset V → Prop := fun T ↦
    T ⊆ S ∧ 2 ≤ T.card ∧
      ((T.card - 1 : ℕ) : ℝ) * k / ((s + 2 - T.card : ℕ) : ℝ) ≤
        (hypergraphWeight (restrictEdges E T) : ℝ)
  have hPS : P S := by
    refine ⟨Finset.Subset.rfl, hS, ?_⟩
    simpa [restrictEdges_eq_self hES] using hheavy
  have hex : ∃ n : ℕ, ∃ T : Finset V, P T ∧ T.card = n := ⟨S.card, S, hPS, rfl⟩
  let n₀ : ℕ := Nat.find hex
  rcases Nat.find_spec hex with ⟨S₀, hPS₀, hcardS₀⟩
  refine ⟨S₀, hPS₀.1, hPS₀.2.1, hPS₀.2.2, ?_⟩
  intro H hHS₀ hH2
  by_contra hnotlt
  push Not at hnotlt
  have hPH : P H := ⟨hHS₀.subset.trans hPS₀.1, hH2, hnotlt⟩
  have hlt : H.card < n₀ := by
    dsimp only [n₀]
    rw [← hcardS₀]
    exact Finset.card_lt_card hHS₀
  exact Nat.find_min hex hlt ⟨H, hPH, rfl⟩

/-- Shifting a minimal heavy subset `S₀` by any vertex `v₀ ∈ S₀` produces a zero-containing
minimal heavy hypergraph of the same size and weight. -/
theorem minimal_heavy_shift_sub {V ι : Type*} [Fintype ι] [AddCommGroup V] [DecidableEq V]
    {S₀ : Finset V} {v₀ : V} (hv₀ : v₀ ∈ S₀) (s : ℕ) (k : ℝ)
    {E : ι → Finset V} (hES₀ : ∀ i, E i ⊆ S₀)
    (hheavy : ((S₀.card - 1 : ℕ) : ℝ) * k / ((s + 2 - S₀.card : ℕ) : ℝ) ≤
      (hypergraphWeight E : ℝ))
    (hproper : ∀ H : Finset V, H ⊂ S₀ → 2 ≤ H.card →
      (hypergraphWeight (restrictEdges E H) : ℝ) <
        ((H.card - 1 : ℕ) : ℝ) * k / ((s + 2 - H.card : ℕ) : ℝ)) :
    let F_set : Finset V := (S₀.erase v₀).image (· - v₀)
    let E' : ι → Finset V := fun i ↦ (E i).image (· - v₀)
    (∀ v ∈ F_set, v ≠ 0) ∧
    F_set.card = S₀.card - 1 ∧
    insert (0 : V) F_set = S₀.image (· - v₀) ∧
    (∀ i, E' i ⊆ insert (0 : V) F_set) ∧
    ((F_set.card : ℕ) : ℝ) * k / ((s + 1 - F_set.card : ℕ) : ℝ) ≤
      (hypergraphWeight E' : ℝ) ∧
    ∀ H : Finset V, H ⊂ insert (0 : V) F_set → 2 ≤ H.card →
      (hypergraphWeight (restrictEdges E' H) : ℝ) <
        ((H.card - 1 : ℕ) : ℝ) * k / ((s + 2 - H.card : ℕ) : ℝ) := by
  dsimp only
  set F_set : Finset V := (S₀.erase v₀).image (· - v₀)
  set E' : ι → Finset V := fun i ↦ (E i).image (· - v₀)
  have hsub_inj : Function.Injective (fun v : V ↦ v - v₀) := sub_left_injective
  have hadd_inj : Function.Injective (fun v : V ↦ v + v₀) := add_left_injective v₀
  have h0F : ∀ v ∈ F_set, v ≠ 0 := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    exact sub_ne_zero.mpr (Finset.mem_erase.mp hu).1
  have hFcard : F_set.card = S₀.card - 1 := by
    rw [Finset.card_image_of_injective _ hsub_inj, Finset.card_erase_of_mem hv₀]
  have hins : insert (0 : V) F_set = S₀.image (· - v₀) := by
    ext w
    simp only [Finset.mem_insert, F_set, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨u, ⟨_, huS⟩, rfl⟩)
      · exact ⟨v₀, hv₀, sub_self v₀⟩
      · exact ⟨u, huS, rfl⟩
    · rintro ⟨u, huS, rfl⟩
      by_cases huv : u = v₀
      · subst huv
        exact Or.inl (sub_self u)
      · exact Or.inr ⟨u, ⟨huv, huS⟩, rfl⟩
  have hE'sub : ∀ i, E' i ⊆ insert (0 : V) F_set := by
    intro i
    rw [hins]
    exact Finset.image_subset_image (hES₀ i)
  have hSpos : 1 ≤ S₀.card := Finset.card_pos.mpr ⟨v₀, hv₀⟩
  have hE'heavy : ((F_set.card : ℕ) : ℝ) * k / ((s + 1 - F_set.card : ℕ) : ℝ) ≤
      (hypergraphWeight E' : ℝ) := by
    rw [hypergraphWeight_image_of_injective hsub_inj, hFcard]
    have hden : s + 1 - (S₀.card - 1) = s + 2 - S₀.card := by omega
    rw [hden]
    exact hheavy
  refine ⟨h0F, hFcard, hins, hE'sub, hE'heavy, ?_⟩
  intro H hHssub hH2
  let H' : Finset V := H.image (· + v₀)
  have hH'card : H'.card = H.card := Finset.card_image_of_injective H hadd_inj
  have hH'sub : H' ⊆ S₀ := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨w, hwH, rfl⟩
    have hwImg : w ∈ S₀.image (· - v₀) := hins ▸ hHssub.subset hwH
    rcases Finset.mem_image.mp hwImg with ⟨z, hzS₀, rfl⟩
    simpa [sub_add_cancel] using hzS₀
  have hH'ssub : H' ⊂ S₀ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hH'sub, fun heq ↦ ?_⟩
    have hcard := congrArg Finset.card heq
    have hlt := Finset.card_lt_card hHssub
    have himgCard : (insert (0 : V) F_set).card = S₀.card := by
      rw [hins, Finset.card_image_of_injective _ hsub_inj]
    omega
  rw [hypergraphWeight_restrict_image_sub, ← hH'card]
  exact hproper H' hH'ssub (hH'card.symm ▸ hH2)

/-- Lower bound on the sum of affine dimensions of hyperedges of a zero-containing minimal heavy
hypergraph. -/
theorem sum_affineDim_ge_of_minimal_heavy (F : Type*) {V ι : Type*}
    [Field F] [AddCommGroup V] [Module F V] [Fintype ι] [DecidableEq V]
    (F_set : Finset V) (h0 : ∀ v ∈ F_set, v ≠ 0)
    {s : ℕ} {k : ℝ} (hL1 : 1 ≤ F_set.card) (hLs : F_set.card ≤ s) (hk : 0 ≤ k)
    (E : ι → Finset V) (hES : ∀ i, E i ⊆ insert (0 : V) F_set)
    (hheavy : ((F_set.card : ℕ) : ℝ) * k / ((s - F_set.card + 1 : ℕ) : ℝ) ≤
      (hypergraphWeight E : ℝ))
    (hproper : ∀ H : Finset V, H ⊂ insert (0 : V) F_set → 2 ≤ H.card →
      (hypergraphWeight (restrictEdges E H) : ℝ) <
        ((H.card - 1 : ℕ) : ℝ) * k / ((s + 2 - H.card : ℕ) : ℝ)) :
    (Module.finrank F (Submodule.span F (F_set : Set V)) : ℝ) * k /
      ((s - Module.finrank F (Submodule.span F (F_set : Set V)) + 1 : ℕ) : ℝ) ≤
      ∑ i : ι, (affineDim F (E i) : ℝ) := by
  set L : ℕ := F_set.card
  set ℓ : ℕ := Module.finrank F (Submodule.span F (F_set : Set V))
  have hℓleL : ℓ ≤ L := finrank_span_finset_le_card F_set
  have hloss := sum_hyperedgeLoss_le F F_set h0 hL1 hLs hk E hES hproper
  have hsumEq :
      (∑ i : ι, (affineDim F (E i) : ℝ)) + (∑ i : ι, (hyperedgeLoss F (E i) : ℝ)) =
        (hypergraphWeight E : ℝ) := by
    have hnat :
        (∑ i : ι, affineDim F (E i)) + (∑ i : ι, hyperedgeLoss F (E i)) = hypergraphWeight E := by
      rw [← Finset.sum_add_distrib, hypergraphWeight_def]
      exact Finset.sum_congr rfl fun i _ ↦ affineDim_add_hyperedgeLoss F (E i)
    exact_mod_cast hnat
  have hstep1 :
      (ℓ : ℝ) * k / ((s - L + 1 : ℕ) : ℝ) ≤ ∑ i : ι, (affineDim F (E i) : ℝ) := by
    have hsub : ((L : ℝ) - ((L - ℓ : ℕ) : ℝ)) = (ℓ : ℝ) := by
      have hnat : (L - ℓ) + ℓ = L := Nat.sub_add_cancel hℓleL
      have hcast : ((L - ℓ : ℕ) : ℝ) + (ℓ : ℝ) = (L : ℝ) := by exact_mod_cast hnat
      linarith
    have hdiff :
        ((L : ℝ) * k / ((s - L + 1 : ℕ) : ℝ)) -
          (((L - ℓ : ℕ) : ℝ) * k / ((s - L + 1 : ℕ) : ℝ)) =
          (ℓ : ℝ) * k / ((s - L + 1 : ℕ) : ℝ) := by
      rw [← sub_div, ← sub_mul, hsub]
    linarith
  have hden_pos : (0 : ℝ) < ((s - L + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < s - L + 1)
  have hden_le : ((s - L + 1 : ℕ) : ℝ) ≤ ((s - ℓ + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : s - L + 1 ≤ s - ℓ + 1)
  have hnum_nonneg : (0 : ℝ) ≤ (ℓ : ℝ) * k := by positivity
  exact (div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le).trans hstep1

/-- Multiplicative form of `sum_affineDim_ge_of_minimal_heavy`. -/
theorem mul_sum_affineDim_ge_of_minimal_heavy (F : Type*) {V ι : Type*}
    [Field F] [AddCommGroup V] [Module F V] [Fintype ι] [DecidableEq V]
    (F_set : Finset V) (h0 : ∀ v ∈ F_set, v ≠ 0)
    {s : ℕ} {k : ℝ} (hL1 : 1 ≤ F_set.card) (hLs : F_set.card ≤ s) (hk : 0 ≤ k)
    (E : ι → Finset V) (hES : ∀ i, E i ⊆ insert (0 : V) F_set)
    (hheavy : ((F_set.card : ℕ) : ℝ) * k / ((s - F_set.card + 1 : ℕ) : ℝ) ≤
      (hypergraphWeight E : ℝ))
    (hproper : ∀ H : Finset V, H ⊂ insert (0 : V) F_set → 2 ≤ H.card →
      (hypergraphWeight (restrictEdges E H) : ℝ) <
        ((H.card - 1 : ℕ) : ℝ) * k / ((s + 2 - H.card : ℕ) : ℝ)) :
    (Module.finrank F (Submodule.span F (F_set : Set V)) : ℝ) * k ≤
      ((s - Module.finrank F (Submodule.span F (F_set : Set V)) + 1 : ℕ) : ℝ) *
        ∑ i : ι, (affineDim F (E i) : ℝ) := by
  have hℓleL : Module.finrank F (Submodule.span F (F_set : Set V)) ≤ F_set.card :=
    finrank_span_finset_le_card F_set
  have hpos :
      (0 : ℝ) < ((s - Module.finrank F (Submodule.span F (F_set : Set V)) + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < s - Module.finrank F (Submodule.span F (F_set : Set V)) + 1)
  have h := sum_affineDim_ge_of_minimal_heavy F F_set h0 hL1 hLs hk E hES hheavy hproper
  rwa [div_le_iff₀' hpos] at h

end

end Papers.arxiv_2408_15925
