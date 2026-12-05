module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Leonardo N. Coregliano, Jarosław Swaczyna, and Agnieszka Widz, "How to Get the Random Graph with
Non-Uniform Probabilities?", arXiv:2405.16142, https://arxiv.org/abs/2405.16142, published in
The Electronic Journal of Combinatorics (2025), https://doi.org/10.37236/12960. Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2405_16142.Preliminaries
public import Papers.arxiv_2405_16142.RandomModel

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Denumerable
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.TFAE
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2405_16142.HypergraphRado

/-!
# Characterization of Non-Uniform Probability Sequences Generating the Random Graph

This module proves the main characterization theorem for generating the countable Rado graph
(Random Graph) from independent non-uniform Bernoulli edge probabilities, together with its
`0`/`1`-law dichotomy, its extension to arbitrary countably infinite vertex sets, the
introduction's observations on uniformly separated probabilities, summable sequences, and
permutation non-invariance, and the concrete `1 / log (n + 3)` witness.

## Main declarations

- `ProbabilityTheory.setOf_nonempty_iso_radoGraph_eq_hasExtensionProperty`,
  `ProbabilityTheory.bernoulliProductMeasure_radoGraph_eq_hasExtensionProperty`,
  `ProbabilityTheory.bernoulliProductMeasure_radoGraph_symm`: equivalence between isomorphism to
  `TauCeti.radoGraph` and `SimpleGraph.HasExtensionProperty`, and probability invariance under
  complementation `q ↦ 1 - q`.
- `ProbabilityTheory.exists_equiv_bernoulliProductMeasure_hasExtensionProperty_eq_one`,
  `ProbabilityTheory.exists_equiv_bernoulliProductMeasure_radoGraph_eq_one`: constructive
  existence of a bijection `f : {e : Finset ℕ // e.card = 2} ≃ ℕ` generating the Random Graph
  almost surely whenever `∑ n, (p n) ^ k` and `∑ n, (1 - p n) ^ k` diverge for all `k`.
- `ProbabilityTheory.bernoulliProductMeasure_hasExtensionProperty_eq_zero_of_summable_pow`,
  `ProbabilityTheory.bernoulliProductMeasure_hasExtensionProperty_eq_zero_of_summable_one_sub_pow`,
  `ProbabilityTheory.bernoulliProductMeasure_radoGraph_eq_zero_of_not_forall_not_summable`:
  probability `0` for every bijection `f` whenever some power series converges.
- `ProbabilityTheory.tfae_radoGraph_bernoulliProductMeasure`,
  `ProbabilityTheory.exists_bernoulliProductMeasure_radoGraph_eq_one_iff`,
  `ProbabilityTheory.exists_bernoulliProductMeasure_radoGraph_pos_iff`,
  `ProbabilityTheory.bernoulliProductMeasure_radoGraph_dichotomy`: full equivalence and `0`/`1`-law
  dichotomy on `ℕ`.
- `ProbabilityTheory.tfae_radoGraph_bernoulliProductMeasure_of_countable`,
  `ProbabilityTheory.exists_bernoulliProductMeasure_radoGraph_eq_one_iff_of_countable`,
  `ProbabilityTheory.bernoulliProductMeasure_radoGraph_dichotomy_of_countable`: full equivalence and
  `0`/`1`-law dichotomy on any countably infinite vertex type `V`.
- `ProbabilityTheory.bernoulliProductMeasure_radoGraph_eq_one_of_mem_Icc`,
  `ProbabilityTheory.bernoulliProductMeasure_radoGraph_eq_one_const`: almost-sure generation for
  arbitrary edge probabilities separated from `0` and `1` (including constant `p ∈ (0, 1)`).
- `ProbabilityTheory.ae_finite_edges_of_summable`,
  `ProbabilityTheory.bernoulliProductMeasure_radoGraph_eq_zero_of_summable`: almost-sure finiteness
  of edges and zero probability of the Random Graph when `Summable p`.
- `ProbabilityTheory.exists_equiv_bernoulliProductMeasure_radoGraph_eq_zero_of_not_eventually_ge`,
  `ProbabilityTheory.exists_equiv_bernoulliProductMeasure_radoGraph_eq_zero_of_not_eventually_le`,
  `ProbabilityTheory.exists_equiv_radoGraph_prob_one_and_prob_zero_invLogShiftSeq`: non-invariance
  under permutations for sequences not eventually bounded away from `0` or `1`, witnessed
  explicitly on `invLogShiftSeq`.

## Source correspondence

- `\label{QM}` (`main.tex`, lines 89–91):
  `ProbabilityTheory.tfae_radoGraph_bernoulliProductMeasure_of_countable`,
  `ProbabilityTheory.exists_bernoulliProductMeasure_radoGraph_eq_one_iff_of_countable`,
  `ProbabilityTheory.bernoulliProductMeasure_radoGraph_dichotomy_of_countable`.
- Introduction observations (`main.tex`, lines 79–94):
  `ProbabilityTheory.bernoulliProductMeasure_radoGraph_eq_one_of_mem_Icc`,
  `ProbabilityTheory.bernoulliProductMeasure_radoGraph_eq_one_const`,
  `ProbabilityTheory.ae_finite_edges_of_summable`,
  `ProbabilityTheory.bernoulliProductMeasure_radoGraph_eq_zero_of_summable`,
  `ProbabilityTheory.exists_equiv_bernoulliProductMeasure_radoGraph_eq_zero_of_not_eventually_ge`,
  `ProbabilityTheory.exists_equiv_bernoulliProductMeasure_radoGraph_eq_zero_of_not_eventually_le`.
- `\label{mainthm}`, `\label{RGP1}`, `\label{RGPpos}`, `\label{series}`, and the `0`/`1`-law
  (`main.tex`, lines 163–216):
  `ProbabilityTheory.tfae_radoGraph_bernoulliProductMeasure`,
  `ProbabilityTheory.exists_bernoulliProductMeasure_radoGraph_eq_one_iff`,
  `ProbabilityTheory.exists_bernoulliProductMeasure_radoGraph_pos_iff`,
  `ProbabilityTheory.bernoulliProductMeasure_radoGraph_dichotomy`,
  `ProbabilityTheory.exists_equiv_bernoulliProductMeasure_radoGraph_eq_one`,
  `ProbabilityTheory.bernoulliProductMeasure_radoGraph_eq_zero_of_not_forall_not_summable`.
- Standard example `p_n = 1 / log (n + 3)` (`main.tex`, line 178):
  `ProbabilityTheory.exists_equiv_radoGraph_prob_one_and_prob_zero_invLogShiftSeq`.

-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology unitInterval

namespace Papers.arxiv_2405_16142

namespace ProbabilityTheory

/-! ### Graph isomorphism event, complement symmetry, and vertex reindexing -/

section SymmetryAndTransport

/-- On a countable vertex type `V`, the event that `randomSimpleGraph ω` is isomorphic to
`TauCeti.radoGraph` coincides with the extension-property event. -/
theorem setOf_nonempty_iso_radoGraph_eq_hasExtensionProperty {V : Type*}
    [DecidableEq V] [Countable V] :
    {ω : {e : Finset V // e.card = 2} → Bool |
      Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} =
    {ω | (randomSimpleGraph ω).HasExtensionProperty} := by
  ext ω
  exact TauCeti.nonempty_iso_radoGraph_iff

/-- On a countable vertex type `V`, the probability that `randomSimpleGraph ω` is isomorphic to
`TauCeti.radoGraph` equals the probability that it has the extension property. -/
theorem bernoulliProductMeasure_radoGraph_eq_hasExtensionProperty {V : Type*}
    [DecidableEq V] [Countable V] (q : {e : Finset V // e.card = 2} → I) :
    bernoulliProductMeasure q {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} =
      bernoulliProductMeasure q {ω | (randomSimpleGraph ω).HasExtensionProperty} := by
  rw [setOf_nonempty_iso_radoGraph_eq_hasExtensionProperty]

private lemma bernoulliMeasure_map_not (p : I) :
    (_root_.ProbabilityTheory.bernoulliMeasure true false p).map (!·) =
      _root_.ProbabilityTheory.bernoulliMeasure true false (unitInterval.symm p) := by
  rw [_root_.ProbabilityTheory.map_bernoulliMeasure]
  simp only [Bool.not_true, Bool.not_false]
  rw [_root_.ProbabilityTheory.bernoulliMeasure_def,
    _root_.ProbabilityTheory.bernoulliMeasure_def, unitInterval.symm_symm, add_comm]

private lemma bernoulliProductMeasure_map_not {E : Type*} (q : E → I) :
    (bernoulliProductMeasure q).map (fun ω e ↦ !(ω e)) =
      bernoulliProductMeasure (fun e ↦ unitInterval.symm (q e)) := by
  rw [bernoulliProductMeasure_def, bernoulliProductMeasure_def]
  rw [Measure.infinitePi_map_pi
    (μ := fun e ↦ _root_.ProbabilityTheory.bernoulliMeasure true false (q e))
    (f := fun _ : E ↦ (!·)) (fun _ ↦ measurable_of_finite _)]
  congr 1
  ext e : 1
  exact bernoulliMeasure_map_not (q e)

private lemma hasExtensionProperty_randomSimpleGraph_not_iff {V : Type*} [DecidableEq V]
    (ω : {e : Finset V // e.card = 2} → Bool) :
    (randomSimpleGraph (fun e ↦ !(ω e))).HasExtensionProperty ↔
      (randomSimpleGraph ω).HasExtensionProperty := by
  have hfwd : ∀ ω' : {e : Finset V // e.card = 2} → Bool,
      (randomSimpleGraph ω').HasExtensionProperty →
      (randomSimpleGraph (fun e ↦ !(ω' e))).HasExtensionProperty := by
    intro ω' hω'
    rw [SimpleGraph.hasExtensionProperty_def] at hω' ⊢
    intro A B hAB
    obtain ⟨v, hvA, hvB, hvA'⟩ := hω' B A hAB.symm
    have hvB' : v ∉ B := fun hB ↦ (hvB v hB).ne rfl
    refine ⟨v, hvB', ?_, ?_⟩
    · intro a ha
      have hva : v ≠ a := fun h ↦ hvA (h ▸ ha)
      rw [randomSimpleGraph_adj_of_ne _ hva]
      have hfalse := (not_randomSimpleGraph_adj_of_ne ω' hva).mp (hvA' a ha)
      simp [hfalse]
    · intro b hb
      have hvb : v ≠ b := fun h ↦ hvB' (h ▸ hb)
      rw [not_randomSimpleGraph_adj_of_ne _ hvb]
      have htrue := (randomSimpleGraph_adj_of_ne ω' hvb).mp (hvB b hb)
      simp [htrue]
  refine ⟨fun h ↦ ?_, hfwd ω⟩
  have h1 := hfwd (fun e ↦ !(ω e)) h
  have heq : (fun e ↦ !(!(ω e))) = ω := by
    ext e
    simp
  rwa [heq] at h1

/-- Replacing every edge probability `q e` by `1 - q e` leaves unchanged the probability that
`randomSimpleGraph ω` is isomorphic to `TauCeti.radoGraph`. -/
theorem bernoulliProductMeasure_radoGraph_symm {V : Type*} [DecidableEq V] [Countable V]
    (q : {e : Finset V // e.card = 2} → I) :
    bernoulliProductMeasure (fun e ↦ unitInterval.symm (q e))
        {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} =
      bernoulliProductMeasure q {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} := by
  rw [bernoulliProductMeasure_radoGraph_eq_hasExtensionProperty,
    bernoulliProductMeasure_radoGraph_eq_hasExtensionProperty,
    ← bernoulliProductMeasure_map_not q]
  have hmeas : Measurable (fun ω : {e : Finset V // e.card = 2} → Bool ↦ fun e ↦ !(ω e)) :=
    measurable_pi_iff.mpr fun e ↦ (measurable_of_finite _).comp (measurable_pi_apply e)
  rw [Measure.map_apply hmeas measurableSet_hasExtensionProperty_randomSimpleGraph]
  congr 1
  ext ω
  exact hasExtensionProperty_randomSimpleGraph_not_iff ω

private def pairEquivOfEquiv {V W : Type*} (eV : V ≃ W) :
    {e : Finset V // e.card = 2} ≃ {e : Finset W // e.card = 2} where
  toFun e := ⟨e.1.map eV.toEmbedding, by rw [Finset.card_map, e.2]⟩
  invFun e := ⟨e.1.map eV.symm.toEmbedding, by rw [Finset.card_map, e.2]⟩
  left_inv e := Subtype.ext (by ext v; simp)
  right_inv e := Subtype.ext (by ext w; simp)

private lemma pairEquivOfEquiv_pair {V W : Type*} [DecidableEq V] [DecidableEq W]
    (eV : V ≃ W) {u v : V} (h : u ≠ v) :
    pairEquivOfEquiv eV ⟨{u, v}, Finset.card_pair h⟩ =
      ⟨{eV u, eV v}, Finset.card_pair (eV.injective.ne h)⟩ := by
  apply Subtype.ext
  ext w
  simp [pairEquivOfEquiv]

private lemma bernoulliProductMeasure_radoGraph_congr_equiv
    {V W : Type*} [DecidableEq V] [Countable V] [DecidableEq W] [Countable W]
    (eV : V ≃ W) (q : {e : Finset W // e.card = 2} → I) :
    bernoulliProductMeasure (fun e ↦ q (pairEquivOfEquiv eV e))
        {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} =
      bernoulliProductMeasure q {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} := by
  let eE := pairEquivOfEquiv eV
  let Φ : ({e : Finset V // e.card = 2} → Bool) ≃ᵐ ({e : Finset W // e.card = 2} → Bool) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ Bool) eE
  have hmap : (bernoulliProductMeasure (fun e ↦ q (eE e))).map Φ = bernoulliProductMeasure q := by
    rw [bernoulliProductMeasure_def, bernoulliProductMeasure_def]
    exact Measure.infinitePi_map_piCongrLeft
      (fun e ↦ _root_.ProbabilityTheory.bernoulliMeasure true false (q e)) eE
  rw [bernoulliProductMeasure_radoGraph_eq_hasExtensionProperty,
    bernoulliProductMeasure_radoGraph_eq_hasExtensionProperty, ← hmap,
    Measure.map_apply Φ.measurable measurableSet_hasExtensionProperty_randomSimpleGraph]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, ← TauCeti.nonempty_iso_radoGraph_iff]
  have hiso : randomSimpleGraph ω ≃g randomSimpleGraph (Φ ω) :=
    { toEquiv := eV
      map_rel_iff' := by
        intro u v
        by_cases huv : u = v
        · subst huv; simp
        · rw [randomSimpleGraph_adj_of_ne _ (eV.injective.ne huv),
            randomSimpleGraph_adj_of_ne _ huv, ← pairEquivOfEquiv_pair eV huv,
            MeasurableEquiv.piCongrLeft_apply_apply] }
  exact ⟨fun ⟨ψ⟩ ↦ ⟨hiso.symm.trans ψ⟩, fun ⟨ψ⟩ ↦ ⟨hiso.trans ψ⟩⟩

end SymmetryAndTransport

/-! ### Constructive direction `(3) → (1)` of the main theorem -/

section ConstructiveDirection

private lemma prob_iInter_eq_one_of_forall_eq_one {Ω ι : Type*} [MeasurableSpace Ω]
    [Countable ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : ι → Set Ω}
    (hmeas : ∀ i, MeasurableSet (E i)) (hprob : ∀ i, μ (E i) = 1) :
    μ (⋂ i, E i) = 1 := by
  have hcompl : ∀ i, μ (E i)ᶜ = 0 := fun i ↦ by
    rw [prob_compl_eq_zero_iff (hmeas i)]
    exact hprob i
  have hunion : μ (⋃ i, (E i)ᶜ) = 0 := measure_iUnion_null hcompl
  rw [← Set.compl_iInter] at hunion
  exact (prob_compl_eq_zero_iff (MeasurableSet.iInter hmeas)).mp hunion

private lemma exists_equiv_extend_of_infinite_compl {α β ι : Type*}
    [Countable α] [Countable β]
    {φ : ι → α} (hφ : Function.Injective φ) (hφ_coinf : (Set.range φ)ᶜ.Infinite)
    {ψ : ι → β} (hψ : Function.Injective ψ) (hψ_coinf : (Set.range ψ)ᶜ.Infinite) :
    ∃ f : α ≃ β, ∀ x : ι, f (φ x) = ψ x := by
  classical
  have : Infinite ((Set.range φ)ᶜ : Set α) := Set.infinite_coe_iff.mpr hφ_coinf
  have : Infinite ((Set.range ψ)ᶜ : Set β) := Set.infinite_coe_iff.mpr hψ_coinf
  obtain ⟨eCompl⟩ :=
    nonempty_equiv_of_countable (α := ((Set.range φ)ᶜ : Set α)) (β := ((Set.range ψ)ᶜ : Set β))
  let eRange : Set.range φ ≃ Set.range ψ :=
    (Equiv.ofInjective φ hφ).symm.trans (Equiv.ofInjective ψ hψ)
  let f : α ≃ β :=
    (Equiv.Set.sumCompl (Set.range φ)).symm.trans
      ((Equiv.sumCongr eRange eCompl).trans (Equiv.Set.sumCompl (Set.range ψ)))
  refine ⟨f, fun x ↦ ?_⟩
  have hmem : φ x ∈ Set.range φ := ⟨x, rfl⟩
  have hleft : (Equiv.Set.sumCompl (Set.range φ)).symm (φ x) = Sum.inl ⟨φ x, hmem⟩ := by
    apply (Equiv.Set.sumCompl (Set.range φ)).injective
    simp
  have heRange : eRange ⟨φ x, hmem⟩ = ⟨ψ x, ⟨x, rfl⟩⟩ := by
    change Equiv.ofInjective ψ hψ ((Equiv.ofInjective φ hφ).symm ⟨φ x, hmem⟩) = _
    have hinv : (Equiv.ofInjective φ hφ).symm ⟨φ x, hmem⟩ = x := by
      exact (Equiv.ofInjective φ hφ).symm_apply_apply x
    rw [hinv]
    rfl
  change Equiv.Set.sumCompl (Set.range ψ)
    (Equiv.sumCongr eRange eCompl ((Equiv.Set.sumCompl (Set.range φ)).symm (φ x))) = ψ x
  rw [hleft, Equiv.sumCongr_apply, Sum.map_inl, heRange]
  rfl

private noncomputable def splitInf (S : Set ℕ) : Set ℕ × Set ℕ :=
  (Set.range fun j : ℕ ↦ Nat.nth (· ∈ S) (2 * j),
    Set.range fun j : ℕ ↦ Nat.nth (· ∈ S) (2 * j + 1))

private lemma splitInf_fst_subset {S : Set ℕ} (hS : S.Infinite) : (splitInf S).1 ⊆ S := by
  rintro _ ⟨j, rfl⟩
  exact Nat.nth_mem_of_infinite hS (2 * j)

private lemma splitInf_snd_subset {S : Set ℕ} (hS : S.Infinite) : (splitInf S).2 ⊆ S := by
  rintro _ ⟨j, rfl⟩
  exact Nat.nth_mem_of_infinite hS (2 * j + 1)

private lemma splitInf_disjoint {S : Set ℕ} (hS : S.Infinite) :
    Disjoint (splitInf S).1 (splitInf S).2 := by
  rw [Set.disjoint_left]
  rintro _ ⟨j₁, rfl⟩ ⟨j₂, h⟩
  have h1 := Nat.nth_injective hS h
  omega

private lemma splitInf_fst_infinite {S : Set ℕ} (hS : S.Infinite) : (splitInf S).1.Infinite := by
  refine Set.infinite_range_of_injective fun j₁ j₂ h ↦ ?_
  have h1 := Nat.nth_injective hS h
  omega

private lemma splitInf_snd_infinite {S : Set ℕ} (hS : S.Infinite) : (splitInf S).2.Infinite := by
  refine Set.infinite_range_of_injective fun j₁ j₂ h ↦ ?_
  have h1 := Nat.nth_injective hS h
  omega

private noncomputable def radoSplitRem (A B : ℕ → Finset ℕ) : ℕ → Set ℕ :=
  Nat.rec Set.univ fun n cur ↦ (splitInf (cur \ ↑(A n ∪ B n))).2

private noncomputable def radoSplitPiece (A B : ℕ → Finset ℕ) (n : ℕ) : Set ℕ :=
  (splitInf (radoSplitRem A B n \ ↑(A n ∪ B n))).1

private lemma radoSplitRem_infinite (A B : ℕ → Finset ℕ) (n : ℕ) :
    (radoSplitRem A B n).Infinite := by
  induction n with
  | zero => exact Set.infinite_univ
  | succ n ih => exact splitInf_snd_infinite (ih.sdiff (A n ∪ B n).finite_toSet)

private lemma radoSplitPiece_infinite (A B : ℕ → Finset ℕ) (n : ℕ) :
    (radoSplitPiece A B n).Infinite :=
  splitInf_fst_infinite ((radoSplitRem_infinite A B n).sdiff (A n ∪ B n).finite_toSet)

private lemma radoSplitPiece_subset (A B : ℕ → Finset ℕ) (n : ℕ) :
    radoSplitPiece A B n ⊆ radoSplitRem A B n \ ↑(A n ∪ B n) :=
  splitInf_fst_subset ((radoSplitRem_infinite A B n).sdiff (A n ∪ B n).finite_toSet)

private lemma radoSplitRem_succ_subset (A B : ℕ → Finset ℕ) (n : ℕ) :
    radoSplitRem A B (n + 1) ⊆ radoSplitRem A B n \ ↑(A n ∪ B n) :=
  splitInf_snd_subset ((radoSplitRem_infinite A B n).sdiff (A n ∪ B n).finite_toSet)

private lemma radoSplitPiece_disjoint_rem_succ (A B : ℕ → Finset ℕ) (n : ℕ) :
    Disjoint (radoSplitPiece A B n) (radoSplitRem A B (n + 1)) :=
  splitInf_disjoint ((radoSplitRem_infinite A B n).sdiff (A n ∪ B n).finite_toSet)

private lemma radoSplitRem_antitone (A B : ℕ → Finset ℕ) : Antitone (radoSplitRem A B) :=
  antitone_nat_of_succ_le fun n ↦ (radoSplitRem_succ_subset A B n).trans Set.sdiff_subset

private lemma radoSplitPiece_notMem_union (A B : ℕ → Finset ℕ) (n : ℕ) {x : ℕ}
    (hx : x ∈ radoSplitPiece A B n) : x ∉ A n ∪ B n :=
  (radoSplitPiece_subset A B n hx).2

private lemma radoSplitPiece_disjoint_of_lt (A B : ℕ → Finset ℕ) {n m : ℕ} (hnm : n < m)
    {x : ℕ} (hx : x ∈ radoSplitPiece A B m) :
    x ∉ A n ∪ B n ∧ x ∉ radoSplitPiece A B n := by
  have hxD : x ∈ radoSplitRem A B (n + 1) :=
    radoSplitRem_antitone A B (Nat.succ_le_of_lt hnm) (radoSplitPiece_subset A B m hx).1
  exact ⟨(radoSplitRem_succ_subset A B n hxD).2,
    Set.disjoint_right.mp (radoSplitPiece_disjoint_rem_succ A B n) hxD⟩

private def radoOccIdx (A : ℕ → Finset ℕ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i ↦ (A i).card = (A n).card).card

private lemma radoCardOcc_injective (A : ℕ → Finset ℕ) :
    Function.Injective fun n ↦ ((A n).card, radoOccIdx A n) := by
  have hlt_imp : ∀ {n₁ n₂ : ℕ}, n₁ < n₂ → (A n₁).card = (A n₂).card →
      radoOccIdx A n₁ < radoOccIdx A n₂ := by
    intro n₁ n₂ hlt hk
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      exact ⟨hi.1.trans hlt, hi.2.trans hk⟩
    · have hmem : n₁ ∈ (Finset.range n₂).filter (fun i ↦ (A i).card = (A n₂).card) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hk⟩
      rw [← heq, Finset.mem_filter, Finset.mem_range] at hmem
      exact (lt_irrefl n₁) hmem.1
  intro n₁ n₂ h
  rcases Prod.mk.inj h with ⟨hk, hl⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hlt_imp hlt hk).ne hl
  · exact (hlt_imp hgt hk.symm).ne hl.symm

private lemma infinite_equalCardDisjoint :
    Infinite {ab : Finset ℕ × Finset ℕ // Disjoint ab.1 ab.2 ∧ ab.1.card = ab.2.card} := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ ⟨({n}, {n + 1}), by simp, by simp⟩) fun n₁ n₂ h ↦ ?_
  have h1 : ({n₁} : Finset ℕ) = {n₂} := congrArg (fun x ↦ x.1.1) h
  exact Finset.singleton_injective h1

private def radoAbVert (A B : ℕ → Finset ℕ) (hcard : ∀ n, (A n).card = (B n).card)
    (n : ℕ) (i : Fin (2 * (A n).card)) : ℕ :=
  if h : i.1 < (A n).card then
    ((A n).orderIsoOfFin rfl ⟨i.1, h⟩).1
  else
    ((B n).orderIsoOfFin (hcard n).symm ⟨i.1 - (A n).card, by omega⟩).1

private lemma radoAbVert_mem (A B : ℕ → Finset ℕ) (hcard : ∀ n, (A n).card = (B n).card)
    (n : ℕ) (i : Fin (2 * (A n).card)) :
    radoAbVert A B hcard n i ∈ A n ∪ B n := by
  dsimp only [radoAbVert]
  split_ifs with h
  · exact Finset.mem_union_left _ ((A n).orderIsoOfFin rfl ⟨i.1, h⟩).2
  · exact Finset.mem_union_right _ ((B n).orderIsoOfFin (hcard n).symm ⟨i.1 - (A n).card, _⟩).2

private lemma radoAbVert_injective (A B : ℕ → Finset ℕ)
    (hAB : ∀ n, Disjoint (A n) (B n)) (hcard : ∀ n, (A n).card = (B n).card) (n : ℕ) :
    Function.Injective (radoAbVert A B hcard n) := by
  intro i₁ i₂ h
  dsimp only [radoAbVert] at h
  by_cases h₁ : i₁.1 < (A n).card <;> by_cases h₂ : i₂.1 < (A n).card
  · simp only [dite_eq_left h₁, dite_eq_left h₂] at h
    have hfin := ((A n).orderIsoOfFin rfl).injective (Subtype.ext h)
    exact Fin.ext (by simpa using congrArg Fin.val hfin)
  · simp only [dite_eq_left h₁, dite_eq_right h₂] at h
    have hmA := ((A n).orderIsoOfFin rfl ⟨i₁.1, h₁⟩).2
    have hmB := ((B n).orderIsoOfFin (hcard n).symm ⟨i₂.1 - (A n).card, by omega⟩).2
    exact (Finset.disjoint_left.mp (hAB n) hmA (h ▸ hmB)).elim
  · simp only [dite_eq_right h₁, dite_eq_left h₂] at h
    have hmB := ((B n).orderIsoOfFin (hcard n).symm ⟨i₁.1 - (A n).card, by omega⟩).2
    have hmA := ((A n).orderIsoOfFin rfl ⟨i₂.1, h₂⟩).2
    exact (Finset.disjoint_left.mp (hAB n) hmA (h.symm ▸ hmB)).elim
  · simp only [dite_eq_right h₁, dite_eq_right h₂] at h
    have hfin := ((B n).orderIsoOfFin (hcard n).symm).injective (Subtype.ext h)
    have hval : i₁.1 - (A n).card = i₂.1 - (A n).card := congrArg Fin.val hfin
    exact Fin.ext (by omega)

private noncomputable def radoCSeq (A B : ℕ → Finset ℕ) (n j : ℕ) : ℕ :=
  Nat.nth (· ∈ radoSplitPiece A B n) j

private lemma radoCSeq_mem (A B : ℕ → Finset ℕ) (n j : ℕ) :
    radoCSeq A B n j ∈ radoSplitPiece A B n :=
  Nat.nth_mem_of_infinite (radoSplitPiece_infinite A B n) j

private lemma radoCSeq_injective (A B : ℕ → Finset ℕ) (n : ℕ) :
    Function.Injective (radoCSeq A B n) :=
  Nat.nth_injective (radoSplitPiece_infinite A B n)

private lemma radoAbVert_ne_cSeq (A B : ℕ → Finset ℕ)
    (hcard : ∀ n, (A n).card = (B n).card) (n j : ℕ) (i : Fin (2 * (A n).card)) :
    radoAbVert A B hcard n i ≠ radoCSeq A B n j := by
  intro h
  have hc : radoCSeq A B n j ∉ A n ∪ B n :=
    radoSplitPiece_notMem_union A B n (radoCSeq_mem A B n j)
  rw [← h] at hc
  exact hc (radoAbVert_mem A B hcard n i)

private noncomputable def radoEdgeOf (A B : ℕ → Finset ℕ)
    (hcard : ∀ n, (A n).card = (B n).card)
    (x : Σ n : ℕ, ℕ × Fin (2 * (A n).card)) : {e : Finset ℕ // e.card = 2} :=
  ⟨{radoAbVert A B hcard x.1 x.2.2, radoCSeq A B x.1 x.2.1},
    Finset.card_pair (radoAbVert_ne_cSeq A B hcard x.1 x.2.1 x.2.2)⟩

private lemma radoEdgeOf_injective (A B : ℕ → Finset ℕ)
    (hAB : ∀ n, Disjoint (A n) (B n)) (hcard : ∀ n, (A n).card = (B n).card) :
    Function.Injective (radoEdgeOf A B hcard) := by
  have hlt_absurd : ∀ {n₁ n₂ j₁ j₂} {i₁ : Fin (2 * (A n₁).card)} {i₂ : Fin (2 * (A n₂).card)},
      n₁ < n₂ →
      ({radoAbVert A B hcard n₁ i₁, radoCSeq A B n₁ j₁} : Finset ℕ) =
        {radoAbVert A B hcard n₂ i₂, radoCSeq A B n₂ j₂} → False := by
    intro n₁ n₂ j₁ j₂ i₁ i₂ hlt hset
    have hc₂ : radoCSeq A B n₂ j₂ ∈ radoSplitPiece A B n₂ := radoCSeq_mem A B n₂ j₂
    have hmem : radoCSeq A B n₂ j₂ ∈
        ({radoAbVert A B hcard n₁ i₁, radoCSeq A B n₁ j₁} : Finset ℕ) := by
      rw [hset]
      simp
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · have hnot := (radoSplitPiece_disjoint_of_lt A B hlt hc₂).1
      rw [h1] at hnot
      exact hnot (radoAbVert_mem A B hcard n₁ i₁)
    · have hnot := (radoSplitPiece_disjoint_of_lt A B hlt hc₂).2
      rw [Finset.mem_singleton.mp h2] at hnot
      exact hnot (radoCSeq_mem A B n₁ j₁)
  rintro ⟨n₁, j₁, i₁⟩ ⟨n₂, j₂, i₂⟩ h
  have hset : ({radoAbVert A B hcard n₁ i₁, radoCSeq A B n₁ j₁} : Finset ℕ) =
      {radoAbVert A B hcard n₂ i₂, radoCSeq A B n₂ j₂} := congrArg Subtype.val h
  have hn : n₁ = n₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt_absurd hlt hset
    · exact hlt_absurd hgt hset.symm
  subst hn
  have hc_mem : radoCSeq A B n₁ j₁ ∈
      ({radoAbVert A B hcard n₁ i₂, radoCSeq A B n₁ j₂} : Finset ℕ) := by
    rw [← hset]
    simp
  have hc_eq : radoCSeq A B n₁ j₁ = radoCSeq A B n₁ j₂ := by
    rcases Finset.mem_insert.mp hc_mem with h1 | h2
    · have hnot := radoSplitPiece_notMem_union A B n₁ (radoCSeq_mem A B n₁ j₁)
      rw [h1] at hnot
      exact (hnot (radoAbVert_mem A B hcard n₁ i₂)).elim
    · exact Finset.mem_singleton.mp h2
  have hj : j₁ = j₂ := radoCSeq_injective A B n₁ hc_eq
  subst hj
  have ha_mem : radoAbVert A B hcard n₁ i₁ ∈
      ({radoAbVert A B hcard n₁ i₂, radoCSeq A B n₁ j₁} : Finset ℕ) := by
    rw [← hset]
    simp
  have ha_eq : radoAbVert A B hcard n₁ i₁ = radoAbVert A B hcard n₁ i₂ := by
    rcases Finset.mem_insert.mp ha_mem with h1 | h2
    · exact h1
    · exact (radoAbVert_ne_cSeq A B hcard n₁ j₁ i₁ (Finset.mem_singleton.mp h2)).elim
  have hi : i₁ = i₂ := radoAbVert_injective A B hAB hcard n₁ ha_eq
  subst hi
  rfl

private lemma radoEdgeOf_compl_infinite (A B : ℕ → Finset ℕ)
    (hcard : ∀ n, (A n).card = (B n).card) :
    (Set.range (radoEdgeOf A B hcard))ᶜ.Infinite := by
  obtain ⟨u, huC0, huNotAB1⟩ :=
    ((radoSplitPiece_infinite A B 0).sdiff (A 1 ∪ B 1).finite_toSet).nonempty
  have hu_ne : ∀ j, u ≠ radoCSeq A B 1 j := fun j h ↦ by
    have hnot := (radoSplitPiece_disjoint_of_lt A B (show 0 < 1 by omega)
      (radoCSeq_mem A B 1 j)).2
    rw [← h] at hnot
    exact hnot huC0
  let freeEdge : ℕ → {e : Finset ℕ // e.card = 2} :=
    fun j ↦ ⟨{u, radoCSeq A B 1 j}, Finset.card_pair (hu_ne j)⟩
  have hfree_inj : Function.Injective freeEdge := fun j₁ j₂ h ↦ by
    have hset : ({u, radoCSeq A B 1 j₁} : Finset ℕ) = {u, radoCSeq A B 1 j₂} :=
      congrArg Subtype.val h
    have hmem : radoCSeq A B 1 j₁ ∈ ({u, radoCSeq A B 1 j₂} : Finset ℕ) := by
      rw [← hset]
      simp
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact ((hu_ne j₁) h1.symm).elim
    · exact radoCSeq_injective A B 1 (Finset.mem_singleton.mp h2)
  have hfree_sub : Set.range freeEdge ⊆ (Set.range (radoEdgeOf A B hcard))ᶜ := by
    rintro _ ⟨j, rfl⟩ ⟨⟨n, j', i⟩, h⟩
    have hset : ({radoAbVert A B hcard n i, radoCSeq A B n j'} : Finset ℕ) =
        {u, radoCSeq A B 1 j} := congrArg Subtype.val h
    have hc1 : radoCSeq A B 1 j ∈ radoSplitPiece A B 1 := radoCSeq_mem A B 1 j
    by_cases hn0 : n = 0
    · have hab0 : radoAbVert A B hcard n i ∈ A 0 ∪ B 0 :=
        hn0 ▸ radoAbVert_mem A B hcard n i
      have hx : radoAbVert A B hcard n i ∈ ({u, radoCSeq A B 1 j} : Finset ℕ) := by
        rw [← hset]
        simp
      rcases Finset.mem_insert.mp hx with h1 | h2
      · rw [h1] at hab0
        exact radoSplitPiece_notMem_union A B 0 huC0 hab0
      · rw [Finset.mem_singleton.mp h2] at hab0
        exact (radoSplitPiece_disjoint_of_lt A B (show 0 < 1 by omega) hc1).1 hab0
    · by_cases hn1 : n = 1
      · have hab1 : radoAbVert A B hcard n i ∈ A 1 ∪ B 1 :=
          hn1 ▸ radoAbVert_mem A B hcard n i
        have hx : radoAbVert A B hcard n i ∈ ({u, radoCSeq A B 1 j} : Finset ℕ) := by
          rw [← hset]
          simp
        rcases Finset.mem_insert.mp hx with h1 | h2
        · rw [h1] at hab1
          exact huNotAB1 hab1
        · rw [Finset.mem_singleton.mp h2] at hab1
          exact radoSplitPiece_notMem_union A B 1 hc1 hab1
      · have hc : radoCSeq A B n j' ∈ radoSplitPiece A B n := radoCSeq_mem A B n j'
        have hcmem : radoCSeq A B n j' ∈ ({u, radoCSeq A B 1 j} : Finset ℕ) := by
          rw [← hset]
          simp
        rcases Finset.mem_insert.mp hcmem with h1 | h2
        · have hnot := (radoSplitPiece_disjoint_of_lt A B (by omega : 0 < n) hc).2
          rw [h1] at hnot
          exact hnot huC0
        · have hnot := (radoSplitPiece_disjoint_of_lt A B (by omega : 1 < n) hc).2
          rw [Finset.mem_singleton.mp h2] at hnot
          exact hnot hc1
  exact (Set.infinite_range_of_injective hfree_inj).mono hfree_sub

/-- If `p : ℕ → ℝ` takes values in `[0, 1]` and both `∑ n, (p n) ^ k` and `∑ n, (1 - p n) ^ k`
diverge for every `k : ℕ`, then there exists a bijection `f : {e : Finset ℕ // e.card = 2} ≃ ℕ`
such that `randomSimpleGraph ω` satisfies the extension property with probability `1`. -/
theorem exists_equiv_bernoulliProductMeasure_hasExtensionProperty_eq_one {p : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1)
    (hp_sum : ∀ k : ℕ, ¬ Summable (fun n ↦ (p n) ^ k))
    (h1p_sum : ∀ k : ℕ, ¬ Summable (fun n ↦ (1 - p n) ^ k)) :
    ∃ f : {e : Finset ℕ // e.card = 2} ≃ ℕ,
      bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
        {ω | (randomSimpleGraph ω).HasExtensionProperty} = 1 := by
  classical
  obtain ⟨g, hg_inj, hg_coinf, hg_div⟩ :=
    exists_inj_radoIndexSet_not_summable hp hp_sum h1p_sum
  have : Infinite {ab : Finset ℕ × Finset ℕ // Disjoint ab.1 ab.2 ∧ ab.1.card = ab.2.card} :=
    infinite_equalCardDisjoint
  obtain ⟨ab⟩ := nonempty_equiv_of_countable (α := ℕ)
    (β := {ab : Finset ℕ × Finset ℕ // Disjoint ab.1 ab.2 ∧ ab.1.card = ab.2.card})
  let A : ℕ → Finset ℕ := fun n ↦ (ab n).1.1
  let B : ℕ → Finset ℕ := fun n ↦ (ab n).1.2
  have hAB : ∀ n, Disjoint (A n) (B n) := fun n ↦ (ab n).2.1
  have hcard : ∀ n, (A n).card = (B n).card := fun n ↦ (ab n).2.2
  let natOf : (Σ n : ℕ, ℕ × Fin (2 * (A n).card)) → ℕ :=
    fun ⟨n, j, i⟩ ↦
      g ⟨((A n).card, radoOccIdx A n, j, i.1), by rw [mem_radoIndexSet_iff]; exact i.2⟩
  have hnatOf_inj : Function.Injective natOf := by
    rintro ⟨n₁, j₁, i₁⟩ ⟨n₂, j₂, i₂⟩ h
    have hval := congrArg Subtype.val (hg_inj h)
    simp only [Prod.mk.injEq] at hval
    rcases hval with ⟨hk, hl, hj, hi⟩
    have hn : n₁ = n₂ := radoCardOcc_injective A (Prod.ext hk hl)
    subst hn
    subst hj
    have hi' : i₁ = i₂ := Fin.ext hi
    subst hi'
    rfl
  have hnatOf_coinf : (Set.range natOf)ᶜ.Infinite := by
    refine hg_coinf.mono fun x hx hmem ↦ ?_
    rcases hmem with ⟨⟨n, j, i⟩, rfl⟩
    exact hx ⟨⟨((A n).card, radoOccIdx A n, j, i.1), by rw [mem_radoIndexSet_iff]; exact i.2⟩, rfl⟩
  obtain ⟨f, hf_eq⟩ := exists_equiv_extend_of_infinite_compl
    (radoEdgeOf_injective A B hAB hcard) (radoEdgeOf_compl_infinite A B hcard)
    hnatOf_inj hnatOf_coinf
  refine ⟨f, ?_⟩
  let q : {e : Finset ℕ // e.card = 2} → I := fun e ↦ ⟨p (f e), hp (f e)⟩
  let S : ℕ → ℕ → Finset {e : Finset ℕ // e.card = 2} := fun n j ↦
    Finset.univ.image fun i : Fin (A n).card ↦ radoEdgeOf A B hcard ⟨n, j, ⟨i.1, by omega⟩⟩
  let T : ℕ → ℕ → Finset {e : Finset ℕ // e.card = 2} := fun n j ↦
    Finset.univ.image fun i : Fin (A n).card ↦
      radoEdgeOf A B hcard ⟨n, j, ⟨(A n).card + i.1, by omega⟩⟩
  let E : ℕ → Set ({e : Finset ℕ // e.card = 2} → Bool) := fun n ↦
    ⋃ j : ℕ, edgePatternEvent (S n j) (T n j)
  have hE_prob : ∀ n, bernoulliProductMeasure q (E n) = 1 := by
    intro n
    have hE_eq : E n = {ω | ∃ j : ℕ, ω ∈ edgePatternEvent (S n j) (T n j)} := by
      ext ω
      simp [E]
    rw [hE_eq]
    refine bernoulliProductMeasure_exists_edgePatternEvent_eq_one q (S n) (T n) ?_ ?_ ?_
    · intro j₁ j₂ hjne
      rw [Finset.disjoint_left]
      intro e he₁ he₂
      rcases Finset.mem_union.mp he₁ with h1 | h1 <;>
        rcases Finset.mem_union.mp he₂ with h2 | h2 <;>
        · rcases Finset.mem_image.mp h1 with ⟨i₁, -, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨i₂, -, heq⟩
          have hidx := radoEdgeOf_injective A B hAB hcard heq
          exact hjne (congrArg (fun x ↦ x.2.1) hidx).symm
    · intro j
      rw [Finset.disjoint_left]
      intro e heS heT
      rcases Finset.mem_image.mp heS with ⟨i₁, -, rfl⟩
      rcases Finset.mem_image.mp heT with ⟨i₂, -, heq⟩
      have hidx := radoEdgeOf_injective A B hAB hcard heq
      have hpair := eq_of_heq (Sigma.mk.inj_iff.mp hidx).2
      have hval := congrArg Fin.val (Prod.mk.inj hpair).2
      dsimp only at hval
      omega
    · have hterm_eq : (fun j ↦ (∏ e ∈ S n j, (q e : ℝ)) * (∏ e ∈ T n j, (1 - (q e : ℝ)))) =
          fun j ↦ radoTerm p g (A n).card (radoOccIdx A n) j := by
        ext j
        rw [radoTerm_def]
        congr 1
        · rw [Finset.prod_image]
          · refine Finset.prod_congr rfl fun i _ ↦ ?_
            change p (f (radoEdgeOf A B hcard ⟨n, j, ⟨i.1, by omega⟩⟩)) = _
            rw [hf_eq]
          · intro i₁ _ i₂ _ heq
            have hpair := eq_of_heq (Sigma.mk.inj_iff.mp
              (radoEdgeOf_injective A B hAB hcard heq)).2
            have hval := congrArg Fin.val (Prod.mk.inj hpair).2
            exact Fin.ext hval
        · rw [Finset.prod_image]
          · refine Finset.prod_congr rfl fun i _ ↦ ?_
            change 1 - p (f (radoEdgeOf A B hcard ⟨n, j, ⟨(A n).card + i.1, by omega⟩⟩)) = _
            rw [hf_eq]
          · intro i₁ _ i₂ _ heq
            have hpair := eq_of_heq (Sigma.mk.inj_iff.mp
              (radoEdgeOf_injective A B hAB hcard heq)).2
            have hval := congrArg Fin.val (Prod.mk.inj hpair).2
            dsimp only at hval
            exact Fin.ext (by omega)
      rw [hterm_eq]
      exact hg_div (A n).card (radoOccIdx A n)
  have hInter : bernoulliProductMeasure q (⋂ n, E n) = 1 :=
    prob_iInter_eq_one_of_forall_eq_one
      (fun n ↦ MeasurableSet.iUnion fun j ↦ measurableSet_edgePatternEvent (S n j) (T n j))
      hE_prob
  refine le_antisymm prob_le_one ?_
  rw [← hInter]
  refine measure_mono fun ω hω ↦ ?_
  rw [Set.mem_ofPred_eq, SimpleGraph.hasExtensionProperty_iff_card_eq]
  intro A₀ B₀ hdisj₀ hcard₀
  let n : ℕ := ab.symm ⟨(A₀, B₀), hdisj₀, hcard₀⟩
  have hAn : A n = A₀ := congrArg (fun x ↦ x.1.1) (ab.apply_symm_apply _)
  have hBn : B n = B₀ := congrArg (fun x ↦ x.1.2) (ab.apply_symm_apply _)
  rcases Set.mem_iUnion.mp (Set.mem_iInter.mp hω n) with ⟨j, hj⟩
  rw [mem_edgePatternEvent_iff] at hj
  refine ⟨radoCSeq A B n j, fun hvB ↦ radoSplitPiece_notMem_union A B n (radoCSeq_mem A B n j)
    (Finset.mem_union_right _ (hBn.symm ▸ hvB)), ?_, ?_⟩
  · intro a ha
    have haA : a ∈ A n := hAn.symm ▸ ha
    let i : Fin (A n).card := ((A n).orderIsoOfFin rfl).symm ⟨a, haA⟩
    have ha_eq : radoAbVert A B hcard n ⟨i.1, by omega⟩ = a := by
      dsimp only [radoAbVert]
      rw [dite_eq_left i.2]
      exact congrArg Subtype.val (((A n).orderIsoOfFin rfl).apply_symm_apply ⟨a, haA⟩)
    have hne : radoCSeq A B n j ≠ a :=
      (ha_eq ▸ radoAbVert_ne_cSeq A B hcard n j ⟨i.1, by omega⟩).symm
    rw [randomSimpleGraph_adj_of_ne ω hne]
    have htrue := hj.1 _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have hedge_eq : (⟨{radoCSeq A B n j, a}, Finset.card_pair hne⟩ :
        {e : Finset ℕ // e.card = 2}) = radoEdgeOf A B hcard ⟨n, j, ⟨i.1, by omega⟩⟩ := by
      apply Subtype.ext; dsimp only [radoEdgeOf]; rw [ha_eq, Finset.pair_comm]
    rwa [hedge_eq]
  · intro b hb
    have hbB : b ∈ B n := hBn.symm ▸ hb
    let i : Fin (A n).card := ((B n).orderIsoOfFin (hcard n).symm).symm ⟨b, hbB⟩
    have hb_eq : radoAbVert A B hcard n ⟨(A n).card + i.1, by omega⟩ = b := by
      dsimp only [radoAbVert]
      rw [dite_eq_right (by omega)]
      have hfin : (⟨(A n).card + i.1 - (A n).card, by omega⟩ : Fin (A n).card) = i :=
        Fin.ext (Nat.add_sub_cancel_left (A n).card i.1)
      rw [hfin]
      exact congrArg Subtype.val (((B n).orderIsoOfFin (hcard n).symm).apply_symm_apply ⟨b, hbB⟩)
    have hne : radoCSeq A B n j ≠ b :=
      (hb_eq ▸ radoAbVert_ne_cSeq A B hcard n j ⟨(A n).card + i.1, by omega⟩).symm
    rw [not_randomSimpleGraph_adj_of_ne ω hne]
    have hfalse := hj.2 _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    have hedge_eq : (⟨{radoCSeq A B n j, b}, Finset.card_pair hne⟩ :
        {e : Finset ℕ // e.card = 2}) =
        radoEdgeOf A B hcard ⟨n, j, ⟨(A n).card + i.1, by omega⟩⟩ := by
      apply Subtype.ext; dsimp only [radoEdgeOf]; rw [hb_eq, Finset.pair_comm]
    rwa [hedge_eq]

/-- If `p : ℕ → ℝ` takes values in `[0, 1]` and both `∑ n, (p n) ^ k` and `∑ n, (1 - p n) ^ k`
diverge for every `k : ℕ`, then there exists a bijection `f : {e : Finset ℕ // e.card = 2} ≃ ℕ`
such that `randomSimpleGraph ω` is isomorphic to `TauCeti.radoGraph` with probability `1`. -/
theorem exists_equiv_bernoulliProductMeasure_radoGraph_eq_one {p : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1)
    (hp_sum : ∀ k : ℕ, ¬ Summable (fun n ↦ (p n) ^ k))
    (h1p_sum : ∀ k : ℕ, ¬ Summable (fun n ↦ (1 - p n) ^ k)) :
    ∃ f : {e : Finset ℕ // e.card = 2} ≃ ℕ,
      bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
        {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} = 1 := by
  obtain ⟨f, hf⟩ :=
    exists_equiv_bernoulliProductMeasure_hasExtensionProperty_eq_one hp hp_sum h1p_sum
  exact ⟨f, by rwa [bernoulliProductMeasure_radoGraph_eq_hasExtensionProperty]⟩

end ConstructiveDirection

/-! ### Converse direction and zero-one law -/

section ConverseDirection

private lemma prod_le_sum_pow_of_nonneg {k : ℕ} (hk : 0 < k) {u : Fin k → ℝ}
    (hu : ∀ i, 0 ≤ u i) :
    ∏ i : Fin k, u i ≤ ∑ i : Fin k, (u i) ^ k := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ u hne
  calc
    ∏ i : Fin k, u i ≤ ∏ _i : Fin k, u i₀ :=
      Finset.prod_le_prod₀ (fun i _ ↦ hu i) (fun i _ ↦ hi₀ i (Finset.mem_univ i))
    _ = (u i₀) ^ k := by simp [Finset.prod_const]
    _ ≤ ∑ i : Fin k, (u i) ^ k :=
      Finset.single_le_sum (fun i _ ↦ pow_nonneg (hu i) k) (Finset.mem_univ i₀)

/-- If `∑ n, (p n) ^ k` converges for some `k : ℕ`, then for every bijection
`f : {e : Finset ℕ // e.card = 2} ≃ ℕ`, `randomSimpleGraph ω` satisfies the extension property with
probability `0`. -/
theorem bernoulliProductMeasure_hasExtensionProperty_eq_zero_of_summable_pow {p : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1)
    (hsum : ∃ k : ℕ, Summable (fun n ↦ (p n) ^ k))
    (f : {e : Finset ℕ // e.card = 2} ≃ ℕ) :
    bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
      {ω | (randomSimpleGraph ω).HasExtensionProperty} = 0 := by
  obtain ⟨k, hk_sum⟩ := hsum
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [pow_zero] at hk_sum
    have h0' : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := hk_sum.tendsto_atTop_zero
    have h1 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h0'
    norm_num at h1
  let q : {e : Finset ℕ // e.card = 2} → I := fun e ↦ ⟨p (f e), hp (f e)⟩
  let edgeAt : ℕ → Fin k → {e : Finset ℕ // e.card = 2} :=
    fun m i ↦ ⟨{i.1, m + k}, Finset.card_pair (by omega)⟩
  let S : ℕ → Finset {e : Finset ℕ // e.card = 2} :=
    fun m ↦ Finset.univ.image (edgeAt m)
  have hedgeAt_inj_i : ∀ m, Function.Injective (edgeAt m) := fun m i₁ i₂ h ↦ by
    have hset : ({i₁.1, m + k} : Finset ℕ) = {i₂.1, m + k} := congrArg Subtype.val h
    have hmem : i₁.1 ∈ ({i₂.1, m + k} : Finset ℕ) := by
      rw [← hset]
      simp
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact Fin.ext h1
    · have := Finset.mem_singleton.mp h2
      omega
  have hedgeAt_inj_m : ∀ i : Fin k, Function.Injective (fun m ↦ f (edgeAt m i)) :=
      fun i m₁ m₂ h ↦ by
    have hset : ({i.1, m₁ + k} : Finset ℕ) = {i.1, m₂ + k} := congrArg Subtype.val (f.injective h)
    have hmem : m₁ + k ∈ ({i.1, m₂ + k} : Finset ℕ) := by
      rw [← hset]
      simp
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · omega
    · have := Finset.mem_singleton.mp h2
      omega
  have hsum_prod : Summable fun m ↦
      (∏ e ∈ S m, (q e : ℝ)) * (∏ e ∈ (∅ : Finset _), (1 - (q e : ℝ))) := by
    have hsum_rhs : Summable fun m ↦ ∑ i : Fin k, (p (f (edgeAt m i))) ^ k :=
      summable_sum fun i _ ↦ hk_sum.comp_injective (hedgeAt_inj_m i)
    refine hsum_rhs.of_nonneg_of_le (fun m ↦ ?_) (fun m ↦ ?_)
    · simp only [Finset.prod_empty, mul_one]
      exact Finset.prod_nonneg fun e _ ↦ (hp (f e)).1
    · simp only [Finset.prod_empty, mul_one]
      rw [Finset.prod_image (fun i₁ _ i₂ _ h ↦ hedgeAt_inj_i m h)]
      exact prod_le_sum_pow_of_nonneg hk_pos fun i ↦ (hp _).1
  have hzero : bernoulliProductMeasure q
      {ω | {m : ℕ | ω ∈ edgePatternEvent (S m) ∅}.Infinite} = 0 :=
    bernoulliProductMeasure_infinite_edgePatternEvent_eq_zero q S (fun _ ↦ ∅)
      (fun m ↦ Finset.disjoint_empty_right (S m)) hsum_prod
  refine measure_mono_null (fun ω hω ↦ ?_) hzero
  have hinf := SimpleGraph.HasExtensionProperty.infinite_setOf_wellConnected hω
    (A := Finset.range k) (B := ∅) (Finset.disjoint_empty_right _)
  have hinf_diff : ({v : ℕ | v ∉ (∅ : Finset ℕ) ∧
      (∀ a ∈ Finset.range k, (randomSimpleGraph ω).Adj v a) ∧
      ∀ b ∈ (∅ : Finset ℕ), ¬ (randomSimpleGraph ω).Adj v b} \ ↑(Finset.range k)).Infinite :=
    hinf.sdiff (Finset.range k).finite_toSet
  have hinj : Set.InjOn (fun v : ℕ ↦ v - k)
      ({v : ℕ | v ∉ (∅ : Finset ℕ) ∧
        (∀ a ∈ Finset.range k, (randomSimpleGraph ω).Adj v a) ∧
        ∀ b ∈ (∅ : Finset ℕ), ¬ (randomSimpleGraph ω).Adj v b} \ ↑(Finset.range k)) := by
    intro v₁ hv₁ v₂ hv₂ h
    dsimp only at h
    have hv₁_ge : k ≤ v₁ := by
      have hnot : v₁ ∉ Finset.range k := hv₁.2
      rw [Finset.mem_range] at hnot
      omega
    have hv₂_ge : k ≤ v₂ := by
      have hnot : v₂ ∉ Finset.range k := hv₂.2
      rw [Finset.mem_range] at hnot
      omega
    omega
  refine (hinf_diff.image hinj).mono ?_
  rintro _ ⟨v, ⟨hv, hv_not⟩, rfl⟩
  have hv_ge : k ≤ v := by
    have hnot : v ∉ Finset.range k := hv_not
    rw [Finset.mem_range] at hnot
    omega
  rw [Set.mem_ofPred_eq, mem_edgePatternEvent_iff]
  refine ⟨fun e he ↦ ?_, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  rcases Finset.mem_image.mp he with ⟨i, -, rfl⟩
  have hadj : (randomSimpleGraph ω).Adj v i.1 := hv.2.1 i.1 (Finset.mem_range.mpr i.2)
  have hne : i.1 ≠ v := by omega
  have htrue := (randomSimpleGraph_adj_of_ne ω hne).mp (SimpleGraph.adj_comm _ _ _ |>.mp hadj)
  have hedge : edgeAt (v - k) i = ⟨{i.1, v}, Finset.card_pair hne⟩ := by
    apply Subtype.ext
    dsimp only [edgeAt]
    rw [Nat.sub_add_cancel hv_ge]
  rwa [hedge]

/-- If `∑ n, (1 - p n) ^ k` converges for some `k : ℕ`, then for every bijection
`f : {e : Finset ℕ // e.card = 2} ≃ ℕ`, `randomSimpleGraph ω` satisfies the extension property with
probability `0`. -/
theorem bernoulliProductMeasure_hasExtensionProperty_eq_zero_of_summable_one_sub_pow {p : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1)
    (hsum : ∃ k : ℕ, Summable (fun n ↦ (1 - p n) ^ k))
    (f : {e : Finset ℕ // e.card = 2} ≃ ℕ) :
    bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
      {ω | (randomSimpleGraph ω).HasExtensionProperty} = 0 := by
  have hp' : ∀ n, 1 - p n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨sub_nonneg.mpr (hp n).2, by linarith [(hp n).1]⟩
  have h0 := bernoulliProductMeasure_hasExtensionProperty_eq_zero_of_summable_pow hp' hsum f
  rw [← bernoulliProductMeasure_radoGraph_eq_hasExtensionProperty] at h0 ⊢
  have heq : (fun e : {e : Finset ℕ // e.card = 2} ↦ (⟨1 - p (f e), hp' (f e)⟩ : I)) =
      fun e ↦ unitInterval.symm ⟨p (f e), hp (f e)⟩ := by
    ext e
    rfl
  rw [heq, bernoulliProductMeasure_radoGraph_symm] at h0
  exact h0

/-- If there exists `k : ℕ` such that either `∑ n, (p n) ^ k` or `∑ n, (1 - p n) ^ k` converges,
then for every bijection `f : {e : Finset ℕ // e.card = 2} ≃ ℕ`, `randomSimpleGraph ω` is
isomorphic to `TauCeti.radoGraph` with probability `0`. -/
theorem bernoulliProductMeasure_radoGraph_eq_zero_of_not_forall_not_summable {p : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1)
    (hfail : ¬ ∀ k : ℕ, ¬ Summable (fun n ↦ (p n) ^ k) ∧ ¬ Summable (fun n ↦ (1 - p n) ^ k))
    (f : {e : Finset ℕ // e.card = 2} ≃ ℕ) :
    bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
      {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} = 0 := by
  rw [bernoulliProductMeasure_radoGraph_eq_hasExtensionProperty]
  push Not at hfail
  obtain ⟨k, hk⟩ := hfail
  by_cases h1 : Summable (fun n ↦ (p n) ^ k)
  · exact bernoulliProductMeasure_hasExtensionProperty_eq_zero_of_summable_pow hp ⟨k, h1⟩ f
  · exact bernoulliProductMeasure_hasExtensionProperty_eq_zero_of_summable_one_sub_pow hp
      ⟨k, hk h1⟩ f

end ConverseDirection

/-! ### Main characterization theorem and countably infinite vertex sets -/

section MainTheorem

/-- **Main Characterization Theorem.** For a sequence `p : ℕ → ℝ` with values in `[0, 1]`, the
following are equivalent:
1. There exists a bijection `f : {e : Finset ℕ // e.card = 2} ≃ ℕ` generating the Rado graph with
   probability `1`.
2. There exists a bijection `f : {e : Finset ℕ // e.card = 2} ≃ ℕ` generating the Rado graph with
   positive probability.
3. For every `k : ℕ`, both series `∑ n, (p n) ^ k` and `∑ n, (1 - p n) ^ k` diverge. -/
theorem tfae_radoGraph_bernoulliProductMeasure {p : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1) :
    List.TFAE [
      ∃ f : {e : Finset ℕ // e.card = 2} ≃ ℕ,
        bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
          {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} = 1,
      ∃ f : {e : Finset ℕ // e.card = 2} ≃ ℕ,
        0 < bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
          {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)},
      ∀ k : ℕ, ¬ Summable (fun n ↦ (p n) ^ k) ∧ ¬ Summable (fun n ↦ (1 - p n) ^ k)
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨f, hf⟩
    exact ⟨f, by rw [hf]; exact zero_lt_one⟩
  tfae_have 2 → 3 := by
    rintro ⟨f, hf⟩
    by_contra hfail
    have h0 := bernoulliProductMeasure_radoGraph_eq_zero_of_not_forall_not_summable hp hfail f
    exact (ne_of_gt hf) h0
  tfae_have 3 → 1 := fun h ↦
    exists_equiv_bernoulliProductMeasure_radoGraph_eq_one hp
      (fun k ↦ (h k).1) (fun k ↦ (h k).2)
  tfae_finish

/-- A probability sequence `p : ℕ → [0, 1]` admits a bijective assignment to pairs in `ℕ`
generating the Rado graph with probability `1` if and only if `∑ n, (p n) ^ k` and
`∑ n, (1 - p n) ^ k` diverge for every `k : ℕ`. -/
theorem exists_bernoulliProductMeasure_radoGraph_eq_one_iff {p : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1) :
    (∃ f : {e : Finset ℕ // e.card = 2} ≃ ℕ,
      bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
        {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} = 1) ↔
      ∀ k : ℕ, ¬ Summable (fun n ↦ (p n) ^ k) ∧ ¬ Summable (fun n ↦ (1 - p n) ^ k) :=
  (tfae_radoGraph_bernoulliProductMeasure hp).out 1 3

/-- A probability sequence `p : ℕ → [0, 1]` admits a bijective assignment to pairs in `ℕ`
generating the Rado graph with positive probability if and only if `∑ n, (p n) ^ k` and
`∑ n, (1 - p n) ^ k` diverge for every `k : ℕ`. -/
theorem exists_bernoulliProductMeasure_radoGraph_pos_iff {p : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1) :
    (∃ f : {e : Finset ℕ // e.card = 2} ≃ ℕ,
      0 < bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
        {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)}) ↔
      ∀ k : ℕ, ¬ Summable (fun n ↦ (p n) ^ k) ∧ ¬ Summable (fun n ↦ (1 - p n) ^ k) :=
  (tfae_radoGraph_bernoulliProductMeasure hp).out 2 3

/-- **Zero-one dichotomy for generating the Rado graph.** For any sequence `p : ℕ → ℝ` in `[0, 1]`,
either there exists a bijection `f : {e : Finset ℕ // e.card = 2} ≃ ℕ` generating the Rado graph
with probability `1`, or every bijection generates it with probability `0`. -/
theorem bernoulliProductMeasure_radoGraph_dichotomy {p : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1) :
    (∃ f : {e : Finset ℕ // e.card = 2} ≃ ℕ,
      bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
        {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} = 1) ∨
    (∀ f : {e : Finset ℕ // e.card = 2} ≃ ℕ,
      bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
        {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} = 0) := by
  by_cases h : ∀ k : ℕ, ¬ Summable (fun n ↦ (p n) ^ k) ∧ ¬ Summable (fun n ↦ (1 - p n) ^ k)
  · exact Or.inl ((exists_bernoulliProductMeasure_radoGraph_eq_one_iff hp).mpr h)
  · exact Or.inr (bernoulliProductMeasure_radoGraph_eq_zero_of_not_forall_not_summable hp h)

private lemma bernoulliProductMeasure_radoGraph_trans_equiv
    {V : Type*} [DecidableEq V] [Countable V] (eV : V ≃ ℕ)
    {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1)
    (f : {e : Finset ℕ // e.card = 2} ≃ ℕ) :
    bernoulliProductMeasure (fun e ↦ ⟨p (((pairEquivOfEquiv eV).trans f) e), hp _⟩)
        {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} =
      bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
        {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} :=
  bernoulliProductMeasure_radoGraph_congr_equiv eV (fun e ↦ ⟨p (f e), hp (f e)⟩)

private lemma bernoulliProductMeasure_radoGraph_symm_trans_equiv
    {V : Type*} [DecidableEq V] [Countable V] (eV : V ≃ ℕ)
    {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1)
    (f : {e : Finset V // e.card = 2} ≃ ℕ) :
    bernoulliProductMeasure (fun e ↦ ⟨p (((pairEquivOfEquiv eV).symm.trans f) e), hp _⟩)
        {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} =
      bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
        {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} := by
  have h := bernoulliProductMeasure_radoGraph_congr_equiv eV
    (fun e ↦ ⟨p (((pairEquivOfEquiv eV).symm.trans f) e), hp _⟩)
  have hfun : (fun e ↦ (⟨p (((pairEquivOfEquiv eV).symm.trans f) (pairEquivOfEquiv eV e)),
      hp _⟩ : I)) = fun e ↦ ⟨p (f e), hp (f e)⟩ := by
    ext e
    simp [Equiv.trans_apply]
  rw [hfun] at h
  exact h.symm

/-- **Main Characterization Theorem on an arbitrary countably infinite vertex set `V`.** -/
theorem tfae_radoGraph_bernoulliProductMeasure_of_countable
    {V : Type*} [DecidableEq V] [Countable V] [Infinite V]
    {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1) :
    List.TFAE [
      ∃ f : {e : Finset V // e.card = 2} ≃ ℕ,
        bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
          {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} = 1,
      ∃ f : {e : Finset V // e.card = 2} ≃ ℕ,
        0 < bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
          {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)},
      ∀ k : ℕ, ¬ Summable (fun n ↦ (p n) ^ k) ∧ ¬ Summable (fun n ↦ (1 - p n) ^ k)
    ] := by
  obtain ⟨eV⟩ := nonempty_equiv_of_countable (α := V) (β := ℕ)
  have h1 :
      (∃ f : {e : Finset V // e.card = 2} ≃ ℕ,
        bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
          {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} = 1) ↔
      (∃ f : {e : Finset ℕ // e.card = 2} ≃ ℕ,
        bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
          {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} = 1) := by
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨(pairEquivOfEquiv eV).symm.trans f, ?_⟩
      rwa [bernoulliProductMeasure_radoGraph_symm_trans_equiv eV hp f]
    · rintro ⟨f, hf⟩
      refine ⟨(pairEquivOfEquiv eV).trans f, ?_⟩
      rwa [bernoulliProductMeasure_radoGraph_trans_equiv eV hp f]
  have h2 :
      (∃ f : {e : Finset V // e.card = 2} ≃ ℕ,
        0 < bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
          {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)}) ↔
      (∃ f : {e : Finset ℕ // e.card = 2} ≃ ℕ,
        0 < bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
          {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)}) := by
    constructor
    · rintro ⟨f, hf⟩
      refine ⟨(pairEquivOfEquiv eV).symm.trans f, ?_⟩
      rwa [bernoulliProductMeasure_radoGraph_symm_trans_equiv eV hp f]
    · rintro ⟨f, hf⟩
      refine ⟨(pairEquivOfEquiv eV).trans f, ?_⟩
      rwa [bernoulliProductMeasure_radoGraph_trans_equiv eV hp f]
  have hN := tfae_radoGraph_bernoulliProductMeasure hp
  tfae_have 1 ↔ 3 := h1.trans (hN.out 1 3)
  tfae_have 2 ↔ 3 := h2.trans (hN.out 2 3)
  tfae_finish

/-- On any countably infinite vertex type `V`, there exists a bijection
`f : {e : Finset V // e.card = 2} ≃ ℕ` generating the Rado graph almost surely if and only if
`∑ n, (p n) ^ k` and `∑ n, (1 - p n) ^ k` diverge for every `k : ℕ`. -/
theorem exists_bernoulliProductMeasure_radoGraph_eq_one_iff_of_countable
    {V : Type*} [DecidableEq V] [Countable V] [Infinite V]
    {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1) :
    (∃ f : {e : Finset V // e.card = 2} ≃ ℕ,
      bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
        {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} = 1) ↔
      ∀ k : ℕ, ¬ Summable (fun n ↦ (p n) ^ k) ∧ ¬ Summable (fun n ↦ (1 - p n) ^ k) :=
  (tfae_radoGraph_bernoulliProductMeasure_of_countable hp).out 1 3

/-- **Zero-one dichotomy on an arbitrary countably infinite vertex set `V`.** -/
theorem bernoulliProductMeasure_radoGraph_dichotomy_of_countable
    {V : Type*} [DecidableEq V] [Countable V] [Infinite V]
    {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1) :
    (∃ f : {e : Finset V // e.card = 2} ≃ ℕ,
      bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
        {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} = 1) ∨
    (∀ f : {e : Finset V // e.card = 2} ≃ ℕ,
      bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
        {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} = 0) := by
  by_cases h : ∀ k : ℕ, ¬ Summable (fun n ↦ (p n) ^ k) ∧ ¬ Summable (fun n ↦ (1 - p n) ^ k)
  · exact Or.inl ((exists_bernoulliProductMeasure_radoGraph_eq_one_iff_of_countable hp).mpr h)
  · refine Or.inr fun f ↦ ?_
    obtain ⟨eV⟩ := nonempty_equiv_of_countable (α := V) (β := ℕ)
    rw [← bernoulliProductMeasure_radoGraph_symm_trans_equiv eV hp f]
    exact bernoulliProductMeasure_radoGraph_eq_zero_of_not_forall_not_summable hp h
      ((pairEquivOfEquiv eV).symm.trans f)

end MainTheorem

/-! ### Introduction observations and concrete non-uniform witness -/

section IntroductionObservations

private lemma measurableSet_exists_wellConnected {V : Type*} [DecidableEq V] [Countable V]
    (A B : Finset V) :
    MeasurableSet
      {ω : {e : Finset V // e.card = 2} → Bool | ∃ v : V, v ∉ B ∧
        (∀ a ∈ A, (randomSimpleGraph ω).Adj v a) ∧
        ∀ b ∈ B, ¬ (randomSimpleGraph ω).Adj v b} := by
  have hset :
      {ω : {e : Finset V // e.card = 2} → Bool | ∃ v : V, v ∉ B ∧
        (∀ a ∈ A, (randomSimpleGraph ω).Adj v a) ∧
        ∀ b ∈ B, ¬ (randomSimpleGraph ω).Adj v b} =
      ⋃ v : {v : V // v ∉ A ∪ B},
        edgePatternEvent
          (A.attach.image fun a ↦
            ⟨{v.1, a.1}, Finset.card_pair fun h ↦ v.2 (Finset.mem_union_left _ (h ▸ a.2))⟩)
          (B.attach.image fun b ↦
            ⟨{v.1, b.1}, Finset.card_pair fun h ↦ v.2 (Finset.mem_union_right _ (h ▸ b.2))⟩) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_edgePatternEvent_iff, Subtype.exists]
    constructor
    · rintro ⟨v, hvB, hvA, hvB'⟩
      have hvAB : v ∉ A ∪ B :=
        SimpleGraph.HasExtensionProperty.notMem_union_of_wellConnected hvB hvA
      refine ⟨v, hvAB, fun e he ↦ ?_, fun e he ↦ ?_⟩
      · rcases Finset.mem_image.mp he with ⟨a, -, rfl⟩
        have hne : v ≠ a.1 := fun h ↦ hvAB (Finset.mem_union_left B (h.symm ▸ a.2))
        exact (randomSimpleGraph_adj_of_ne ω hne).mp (hvA a.1 a.2)
      · rcases Finset.mem_image.mp he with ⟨b, -, rfl⟩
        have hne : v ≠ b.1 := fun h ↦ hvAB (Finset.mem_union_right A (h.symm ▸ b.2))
        exact (not_randomSimpleGraph_adj_of_ne ω hne).mp (hvB' b.1 b.2)
    · rintro ⟨v, hvAB, hS, hT⟩
      refine ⟨v, fun hB ↦ hvAB (Finset.mem_union_right _ hB), fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · have hne : v ≠ a := fun h ↦ hvAB (Finset.mem_union_left _ (h ▸ ha))
        rw [randomSimpleGraph_adj_of_ne ω hne]
        exact hS _ (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)
      · have hne : v ≠ b := fun h ↦ hvAB (Finset.mem_union_right _ (h ▸ hb))
        rw [not_randomSimpleGraph_adj_of_ne ω hne]
        exact hT _ (Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩)
  rw [hset]
  exact MeasurableSet.iUnion fun v ↦ measurableSet_edgePatternEvent _ _

private lemma bernoulliProductMeasure_exists_wellConnected_eq_one_of_mem_Icc
    {V : Type*} [DecidableEq V] [Infinite V]
    {q : {e : Finset V // e.card = 2} → I} {ε : ℝ} (hε : 0 < ε)
    (hq : ∀ e, (q e : ℝ) ∈ Set.Icc ε (1 - ε))
    {A B : Finset V} (hAB : Disjoint A B) :
    bernoulliProductMeasure q
      {ω | ∃ v : V, v ∉ B ∧ (∀ a ∈ A, (randomSimpleGraph ω).Adj v a) ∧
        ∀ b ∈ B, ¬ (randomSimpleGraph ω).Adj v b} = 1 := by
  have hcompl_inf : ((A ∪ B : Finset V) : Set V)ᶜ.Infinite := (A ∪ B).finite_toSet.infinite_compl
  have : Infinite {v : V // v ∉ A ∪ B} := Set.infinite_coe_iff.mpr hcompl_inf
  let emb : ℕ ↪ {v : V // v ∉ A ∪ B} := Infinite.natEmbedding {v : V // v ∉ A ∪ B}
  let S : ℕ → Finset {e : Finset V // e.card = 2} := fun j ↦
    A.attach.image fun a ↦
      ⟨{(emb j).1, a.1},
        Finset.card_pair fun h ↦ (emb j).2 (Finset.mem_union_left B (h ▸ a.2))⟩
  let T : ℕ → Finset {e : Finset V // e.card = 2} := fun j ↦
    B.attach.image fun b ↦
      ⟨{(emb j).1, b.1},
        Finset.card_pair fun h ↦ (emb j).2 (Finset.mem_union_right A (h ▸ b.2))⟩
  have hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (S j₁ ∪ T j₁) (S j₂ ∪ T j₂) := by
    intro j₁ j₂ hjne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    have hv_unique : ∀ j, e ∈ S j ∪ T j → ∃ x ∈ A ∪ B, e.1 = {(emb j).1, x} := by
      intro j he
      rcases Finset.mem_union.mp he with hS | hT
      · rcases Finset.mem_image.mp hS with ⟨a, -, rfl⟩
        exact ⟨a.1, Finset.mem_union_left B a.2, rfl⟩
      · rcases Finset.mem_image.mp hT with ⟨b, -, rfl⟩
        exact ⟨b.1, Finset.mem_union_right A b.2, rfl⟩
    obtain ⟨x₁, -, h₁⟩ := hv_unique j₁ he₁
    obtain ⟨x₂, hx₂, h₂⟩ := hv_unique j₂ he₂
    have hset : ({(emb j₁).1, x₁} : Finset V) = {(emb j₂).1, x₂} := h₁.symm.trans h₂
    have hmem : (emb j₁).1 ∈ ({(emb j₂).1, x₂} : Finset V) := by
      rw [← hset]
      simp
    rcases Finset.mem_insert.mp hmem with hEq | hEq
    · exact hjne (emb.injective (Subtype.ext hEq))
    · exact (emb j₁).2 ((Finset.mem_singleton.mp hEq) ▸ hx₂)
  have hST : ∀ j, Disjoint (S j) (T j) := by
    intro j
    rw [Finset.disjoint_left]
    intro e heS heT
    rcases Finset.mem_image.mp heS with ⟨a, -, rfl⟩
    rcases Finset.mem_image.mp heT with ⟨b, -, hEq⟩
    have hset : ({(emb j).1, b.1} : Finset V) = {(emb j).1, a.1} := congrArg Subtype.val hEq
    have hmem : b.1 ∈ ({(emb j).1, a.1} : Finset V) := by
      rw [← hset]
      simp
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · exact (emb j).2 (Finset.mem_union_right A (h1.symm ▸ b.2))
    · exact Finset.disjoint_left.mp hAB a.2 ((Finset.mem_singleton.mp h2) ▸ b.2)
  have hdiv : ¬ Summable fun j ↦
      (∏ e ∈ S j, (q e : ℝ)) * (∏ e ∈ T j, (1 - (q e : ℝ))) := by
    intro hsum
    have h0 := hsum.tendsto_atTop_zero
    have hbound : ∀ j, ε ^ (A.card + B.card) ≤
        (∏ e ∈ S j, (q e : ℝ)) * (∏ e ∈ T j, (1 - (q e : ℝ))) := by
      intro j
      have hScard : (S j).card = A.card := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_attach
        · intro a₁ a₂ hEq
          have hset : ({(emb j).1, a₁.1} : Finset V) = {(emb j).1, a₂.1} :=
            congrArg Subtype.val hEq
          have hmem : a₁.1 ∈ ({(emb j).1, a₂.1} : Finset V) := by
            rw [← hset]
            simp
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · exact ((emb j).2 (Finset.mem_union_left B (h1 ▸ a₁.2))).elim
          · exact Subtype.ext (Finset.mem_singleton.mp h2)
      have hTcard : (T j).card = B.card := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_attach
        · intro b₁ b₂ hEq
          have hset : ({(emb j).1, b₁.1} : Finset V) = {(emb j).1, b₂.1} :=
            congrArg Subtype.val hEq
          have hmem : b₁.1 ∈ ({(emb j).1, b₂.1} : Finset V) := by
            rw [← hset]
            simp
          rcases Finset.mem_insert.mp hmem with h1 | h2
          · exact ((emb j).2 (Finset.mem_union_right A (h1 ▸ b₁.2))).elim
          · exact Subtype.ext (Finset.mem_singleton.mp h2)
      calc
        ε ^ (A.card + B.card) = (∏ _e ∈ S j, ε) * (∏ _e ∈ T j, ε) := by
          rw [Finset.prod_const, Finset.prod_const, hScard, hTcard, pow_add]
        _ ≤ (∏ e ∈ S j, (q e : ℝ)) * (∏ e ∈ T j, (1 - (q e : ℝ))) := by
          refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ ↦ hε.le)
            (Finset.prod_nonneg fun e _ ↦ unitInterval.nonneg (q e))
          · exact Finset.prod_le_prod₀ (fun _ _ ↦ hε.le) fun e _ ↦ (hq e).1
          · refine Finset.prod_le_prod₀ (fun _ _ ↦ hε.le) fun e _ ↦ ?_
            linarith [(hq e).2]
    obtain ⟨j, hj⟩ := (h0.eventually (Iio_mem_nhds (pow_pos hε (A.card + B.card)))).exists
    linarith [hbound j]
  have h1 := bernoulliProductMeasure_exists_edgePatternEvent_eq_one q S T hdisj hST hdiv
  refine le_antisymm prob_le_one ?_
  rw [← h1]
  refine measure_mono fun ω ⟨j, hj⟩ ↦ ?_
  rw [mem_edgePatternEvent_iff] at hj
  refine ⟨(emb j).1, fun hB ↦ (emb j).2 (Finset.mem_union_right A hB), ?_, ?_⟩
  · intro a ha
    have hne : (emb j).1 ≠ a := fun h ↦ (emb j).2 (Finset.mem_union_left B (h ▸ ha))
    rw [randomSimpleGraph_adj_of_ne ω hne]
    exact hj.1 _ (Finset.mem_image.mpr ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩)
  · intro b hb
    have hne : (emb j).1 ≠ b := fun h ↦ (emb j).2 (Finset.mem_union_right A (h ▸ hb))
    rw [not_randomSimpleGraph_adj_of_ne ω hne]
    exact hj.2 _ (Finset.mem_image.mpr ⟨⟨b, hb⟩, Finset.mem_attach _ _, rfl⟩)

/-- If edge probabilities on a countably infinite vertex set `V` are uniformly separated from `0`
and `1` (that is, `q e ∈ [ε, 1 - ε]` for some `ε > 0`), then every such assignment `q` generates
the Rado graph with probability `1`. -/
theorem bernoulliProductMeasure_radoGraph_eq_one_of_mem_Icc
    {V : Type*} [DecidableEq V] [Countable V] [Infinite V]
    {q : {e : Finset V // e.card = 2} → I} {ε : ℝ} (hε : 0 < ε)
    (hq : ∀ e, (q e : ℝ) ∈ Set.Icc ε (1 - ε)) :
    bernoulliProductMeasure q {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} = 1 := by
  rw [bernoulliProductMeasure_radoGraph_eq_hasExtensionProperty]
  let P : Type _ := {ab : Finset V × Finset V // Disjoint ab.1 ab.2}
  have hP_eq :
      {ω : {e : Finset V // e.card = 2} → Bool | (randomSimpleGraph ω).HasExtensionProperty} =
        ⋂ ab : P,
          {ω | ∃ v : V, v ∉ ab.1.2 ∧
            (∀ a ∈ ab.1.1, (randomSimpleGraph ω).Adj v a) ∧
            ∀ b ∈ ab.1.2, ¬ (randomSimpleGraph ω).Adj v b} := by
    ext ω
    simp [SimpleGraph.hasExtensionProperty_def, P]
  rw [hP_eq]
  exact prob_iInter_eq_one_of_forall_eq_one
    (fun ab ↦ measurableSet_exists_wellConnected ab.1.1 ab.1.2)
    (fun ab ↦ bernoulliProductMeasure_exists_wellConnected_eq_one_of_mem_Icc hε hq ab.2)

/-- In the uniform Erdős–Rényi random graph model `G_{V, p}` with constant edge probability
`p ∈ (0, 1)` on a countably infinite vertex set `V` (in particular `p = 1 / 2`), the resulting
graph is isomorphic to `TauCeti.radoGraph` with probability `1`. -/
theorem bernoulliProductMeasure_radoGraph_eq_one_const
    {V : Type*} [DecidableEq V] [Countable V] [Infinite V]
    {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    bernoulliProductMeasure
        (fun _ : {e : Finset V // e.card = 2} ↦ (⟨p, ⟨hp.1.le, hp.2.le⟩⟩ : I))
        {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} = 1 := by
  refine bernoulliProductMeasure_radoGraph_eq_one_of_mem_Icc (ε := min p (1 - p))
    (lt_min hp.1 (sub_pos.mpr hp.2)) fun _ ↦ ⟨min_le_left _ _, ?_⟩
  have hle : min p (1 - p) ≤ 1 - p := min_le_right _ _
  linarith

/-- **First Borel–Cantelli observation.** If `Summable p`, then for every bijection
`f : {e : Finset V // e.card = 2} ≃ ℕ`, almost every configuration `ω` has only finitely many
edges. -/
theorem ae_finite_edges_of_summable {V : Type*}
    {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1)
    (hsum : Summable p) (f : {e : Finset V // e.card = 2} ≃ ℕ) :
    ∀ᵐ ω ∂(bernoulliProductMeasure fun e ↦ ⟨p (f e), hp (f e)⟩),
      {e : {e : Finset V // e.card = 2} | ω e = true}.Finite := by
  let q : {e : Finset V // e.card = 2} → I := fun e ↦ ⟨p (f e), hp (f e)⟩
  have hae := ae_finite_edgePatternEvent q (fun n ↦ {f.symm n}) (fun _ ↦ ∅)
    (fun _ ↦ Finset.disjoint_empty_right _) (by simpa [q] using hsum)
  filter_upwards [hae] with ω hω
  have himg : f.symm '' {n : ℕ | ω ∈ edgePatternEvent {f.symm n} ∅} =
      {e : {e : Finset V // e.card = 2} | ω e = true} := by
    ext e
    simp only [Set.mem_image, Set.mem_ofPred_eq, edgePatternEvent_singleton_empty]
    exact ⟨fun ⟨n, hn, hne⟩ ↦ hne ▸ hn, fun he ↦ ⟨f e, by simpa using he, f.symm_apply_apply e⟩⟩
  rw [← himg]
  exact hω.image f.symm

/-- If `Summable p`, then for every bijection `f : {e : Finset V // e.card = 2} ≃ ℕ`, the random
graph is isomorphic to `TauCeti.radoGraph` with probability `0`. -/
theorem bernoulliProductMeasure_radoGraph_eq_zero_of_summable
    {V : Type*} [DecidableEq V] [Countable V]
    {p : ℕ → ℝ} (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1)
    (hsum : Summable p) (f : {e : Finset V // e.card = 2} ≃ ℕ) :
    bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
      {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} = 0 := by
  rw [bernoulliProductMeasure_radoGraph_eq_hasExtensionProperty]
  have hae := ae_finite_edges_of_summable hp hsum f
  rw [ae_iff] at hae
  refine measure_mono_null (fun ω hω ↦ ?_) hae
  change {e : {e : Finset V // e.card = 2} | ω e = true}.Infinite
  intro hfin
  let toSym2 : {e : Finset V // e.card = 2} → Sym2 V := fun e ↦
    s((Finset.card_eq_two.mp e.2).choose, (Finset.card_eq_two.mp e.2).choose_spec.choose)
  have hmap_sub : (randomSimpleGraph ω).edgeSet ⊆
      toSym2 '' {e : {e : Finset V // e.card = 2} | ω e = true} := by
    intro s hs
    induction s using Sym2.ind with
    | _ u v =>
      have hadj : (randomSimpleGraph ω).Adj u v := hs
      have huv : u ≠ v := hadj.ne
      let e : {e : Finset V // e.card = 2} := ⟨{u, v}, Finset.card_pair huv⟩
      have he_mem : ω e = true := (randomSimpleGraph_adj_of_ne ω huv).mp hadj
      refine ⟨e, he_mem, ?_⟩
      let a := (Finset.card_eq_two.mp e.2).choose
      let b := (Finset.card_eq_two.mp e.2).choose_spec.choose
      have hspec := (Finset.card_eq_two.mp e.2).choose_spec.choose_spec
      have hab : a ≠ b := hspec.1
      have hpair : ({a, b} : Finset V) = {u, v} := hspec.2.symm
      have ha_mem : a ∈ ({u, v} : Finset V) := by rw [← hpair]; simp
      have hb_mem : b ∈ ({u, v} : Finset V) := by rw [← hpair]; simp
      change s(a, b) = s(u, v)
      rcases Finset.mem_insert.mp ha_mem with ha | ha'
      · rcases Finset.mem_insert.mp hb_mem with hb | hb'
        · exact (hab (ha.trans hb.symm)).elim
        · rw [ha, Finset.mem_singleton.mp hb']
      · have ha' := Finset.mem_singleton.mp ha'
        rcases Finset.mem_insert.mp hb_mem with hb | hb'
        · rw [ha', hb, Sym2.eq_swap]
        · exact (hab (ha'.trans (Finset.mem_singleton.mp hb').symm)).elim
  exact SimpleGraph.HasExtensionProperty.infinite_edgeSet hω
    ((hfin.image toSym2).subset hmap_sub)

/-- **Permutation non-invariance (probabilities not eventually bounded away from `0`).** If `p`
takes values in `[0, 1]` and is not eventually bounded below by any `ε > 0`, then there exists a
bijection `f : {e : Finset ℕ // e.card = 2} ≃ ℕ` for which `randomSimpleGraph ω` is isomorphic to
`TauCeti.radoGraph` with probability `0`. -/
theorem exists_equiv_bernoulliProductMeasure_radoGraph_eq_zero_of_not_eventually_ge {p : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1)
    (hnot : ¬ ∃ ε > 0, ∀ᶠ n in atTop, ε ≤ p n) :
    ∃ f : {e : Finset ℕ // e.card = 2} ≃ ℕ,
      bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
        {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} = 0 := by
  classical
  have hfreq : ∀ (ε : ℝ), 0 < ε → ∀ N : ℕ, ∃ n ≥ N, p n < ε := by
    intro ε hε N
    by_contra h
    push Not at h
    exact hnot ⟨ε, hε, eventually_atTop.mpr ⟨N, h⟩⟩
  let step : ℕ → ℕ → ℕ := fun k cur ↦
    Classical.choose (hfreq ((1 / 2 : ℝ) ^ (k + 1)) (by positivity) (cur + 2))
  have hstep : ∀ k cur, cur + 2 ≤ step k cur ∧ p (step k cur) < (1 / 2 : ℝ) ^ (k + 1) :=
    fun k cur ↦ Classical.choose_spec (hfreq ((1 / 2 : ℝ) ^ (k + 1)) (by positivity) (cur + 2))
  let c : ℕ → ℕ := Nat.rec (step 0 0) fun k cur ↦ step (k + 1) cur
  have hc_step : ∀ k, c k + 2 ≤ c (k + 1) := fun k ↦ (hstep (k + 1) (c k)).1
  have hc_lt : ∀ k, p (c k) < (1 / 2 : ℝ) ^ (k + 1) := fun k ↦ by
    cases k with
    | zero => exact (hstep 0 0).2
    | succ k => exact (hstep (k + 1) (c k)).2
  have hc_strict : StrictMono c := strictMono_nat_of_lt_succ fun k ↦ by linarith [hc_step k]
  have hc_coinf : (Set.range c)ᶜ.Infinite := by
    have hsub : Set.range (fun k ↦ c k + 1) ⊆ (Set.range c)ᶜ := by
      rintro _ ⟨k, rfl⟩ ⟨m, hm⟩
      dsimp only at hm
      rcases le_or_gt m k with hle | hgt
      · have hcm : c m ≤ c k := hc_strict.monotone hle
        omega
      · have hcm : c (k + 1) ≤ c m := hc_strict.monotone (Nat.succ_le_of_lt hgt)
        have := hc_step k
        omega
    refine (Set.infinite_range_of_injective fun k₁ k₂ h ↦ ?_).mono hsub
    exact hc_strict.injective (by omega)
  let nonInc : Set {e : Finset ℕ // e.card = 2} := {e | 0 ∉ e.1}
  have hnonInc_inf : nonInc.Infinite := by
    have hsub : Set.range (fun j : ℕ ↦ (⟨{1, j + 2}, Finset.card_pair (by omega)⟩ :
        {e : Finset ℕ // e.card = 2})) ⊆ nonInc := by
      rintro _ ⟨j, rfl⟩
      simp [nonInc]
    refine (Set.infinite_range_of_injective fun j₁ j₂ h ↦ ?_).mono hsub
    have hset : ({1, j₁ + 2} : Finset ℕ) = {1, j₂ + 2} := congrArg Subtype.val h
    have hmem : j₁ + 2 ∈ ({1, j₂ + 2} : Finset ℕ) := by
      rw [← hset]
      simp
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · omega
    · have := Finset.mem_singleton.mp h2
      omega
  have hnonInc_coinf : nonIncᶜ.Infinite := by
    have hsub : Set.range (fun j : ℕ ↦ (⟨{0, j + 1}, Finset.card_pair (by omega)⟩ :
        {e : Finset ℕ // e.card = 2})) ⊆ nonIncᶜ := by
      rintro _ ⟨j, rfl⟩
      simp [nonInc]
    refine (Set.infinite_range_of_injective fun j₁ j₂ h ↦ ?_).mono hsub
    have hset : ({0, j₁ + 1} : Finset ℕ) = {0, j₂ + 1} := congrArg Subtype.val h
    have hmem : j₁ + 1 ∈ ({0, j₂ + 1} : Finset ℕ) := by
      rw [← hset]
      simp
    rcases Finset.mem_insert.mp hmem with h1 | h2
    · omega
    · have := Finset.mem_singleton.mp h2
      omega
  have : Infinite nonInc := Set.infinite_coe_iff.mpr hnonInc_inf
  obtain ⟨eNonInc⟩ := nonempty_equiv_of_countable (α := ℕ) (β := nonInc)
  let φ : ℕ → {e : Finset ℕ // e.card = 2} := fun k ↦ (eNonInc k).1
  have hφ_inj : Function.Injective φ := Subtype.val_injective.comp eNonInc.injective
  have hφ_range : Set.range φ = nonInc := by
    ext e
    constructor
    · rintro ⟨k, rfl⟩
      exact (eNonInc k).2
    · intro he
      exact ⟨eNonInc.symm ⟨e, he⟩, by simp [φ]⟩
  have hφ_coinf : (Set.range φ)ᶜ.Infinite := hφ_range.symm ▸ hnonInc_coinf
  obtain ⟨f, hf_eq⟩ :=
    exists_equiv_extend_of_infinite_compl hφ_inj hφ_coinf hc_strict.injective hc_coinf
  refine ⟨f, ?_⟩
  rw [bernoulliProductMeasure_radoGraph_eq_hasExtensionProperty]
  let q : {e : Finset ℕ // e.card = 2} → I := fun e ↦ ⟨p (f e), hp (f e)⟩
  have hsum_c : Summable fun k ↦ p (c k) := by
    have hgeom : Summable fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1) := by
      simpa [pow_succ] using (summable_geometric_two).mul_right (1 / 2 : ℝ)
    exact hgeom.of_nonneg_of_le (fun k ↦ (hp (c k)).1) (fun k ↦ (hc_lt k).le)
  have hae := ae_finite_edgePatternEvent q (fun k ↦ {φ k}) (fun _ ↦ ∅)
    (fun _ ↦ Finset.disjoint_empty_right _) (by simpa [q, hf_eq] using hsum_c)
  rw [ae_iff] at hae
  refine measure_mono_null (fun ω hω ↦ ?_) hae
  change {k : ℕ | ω ∈ edgePatternEvent {φ k} ∅}.Infinite
  intro hfin
  let U : Finset ℕ := hfin.toFinset.biUnion fun k ↦ (φ k).1
  obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset (insert 0 U)
  have hw0 : w ≠ 0 := fun h ↦ hw (Finset.mem_insert.mpr (Or.inl h))
  have hwU : w ∉ U := fun h ↦ hw (Finset.mem_insert.mpr (Or.inr h))
  have hdisj : Disjoint ({w} : Finset ℕ) {0} := Finset.disjoint_singleton.mpr hw0
  obtain ⟨z, hz0, hzw, -⟩ := SimpleGraph.hasExtensionProperty_def.mp hω {w} {0} hdisj
  have hz_ne0 : z ≠ 0 := fun h ↦ hz0 (Finset.mem_singleton.mpr h)
  have hadj : (randomSimpleGraph ω).Adj z w := hzw w (Finset.mem_singleton_self w)
  have hzw_ne : z ≠ w := hadj.ne
  let e : {e : Finset ℕ // e.card = 2} := ⟨{z, w}, Finset.card_pair hzw_ne⟩
  have he_nonInc : e ∈ nonInc := by
    simp [nonInc, e, hz_ne0.symm, hw0.symm]
  have he_range : e ∈ Set.range φ := hφ_range.symm ▸ he_nonInc
  obtain ⟨k, hk⟩ := he_range
  have hk_mem : ω ∈ edgePatternEvent {φ k} ∅ := by
    rw [edgePatternEvent_singleton_empty, Set.mem_ofPred_eq, hk]
    exact (randomSimpleGraph_adj_of_ne ω hzw_ne).mp hadj
  have hk_fin : k ∈ hfin.toFinset := hfin.mem_toFinset.mpr hk_mem
  have hw_in_U : w ∈ U := Finset.mem_biUnion.mpr ⟨k, hk_fin, by rw [hk]; simp [e]⟩
  exact hwU hw_in_U

/-- **Permutation non-invariance (probabilities not eventually bounded away from `1`).** If `p`
takes values in `[0, 1]` and is not eventually bounded above by `1 - ε` for any `ε > 0`, then there
exists a bijection `f : {e : Finset ℕ // e.card = 2} ≃ ℕ` for which `randomSimpleGraph ω` is
isomorphic to `TauCeti.radoGraph` with probability `0`. -/
theorem exists_equiv_bernoulliProductMeasure_radoGraph_eq_zero_of_not_eventually_le {p : ℕ → ℝ}
    (hp : ∀ n, p n ∈ Set.Icc (0 : ℝ) 1)
    (hnot : ¬ ∃ ε > 0, ∀ᶠ n in atTop, p n ≤ 1 - ε) :
    ∃ f : {e : Finset ℕ // e.card = 2} ≃ ℕ,
      bernoulliProductMeasure (fun e ↦ ⟨p (f e), hp (f e)⟩)
        {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} = 0 := by
  have hp' : ∀ n, 1 - p n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨sub_nonneg.mpr (hp n).2, by linarith [(hp n).1]⟩
  have hnot' : ¬ ∃ ε > 0, ∀ᶠ n in atTop, ε ≤ 1 - p n := by
    rintro ⟨ε, hε, hev⟩
    refine hnot ⟨ε, hε, ?_⟩
    filter_upwards [hev] with n hn
    linarith
  obtain ⟨f, hf⟩ :=
    exists_equiv_bernoulliProductMeasure_radoGraph_eq_zero_of_not_eventually_ge hp' hnot'
  refine ⟨f, ?_⟩
  have heq : (fun e : {e : Finset ℕ // e.card = 2} ↦ (⟨1 - p (f e), hp' (f e)⟩ : I)) =
      fun e ↦ unitInterval.symm ⟨p (f e), hp (f e)⟩ := by
    ext e
    rfl
  rw [heq, bernoulliProductMeasure_radoGraph_symm] at hf
  exact hf

/-- **Concrete non-uniform witness (`p_n = 1 / log (n + 3)`).** The sequence `invLogShiftSeq`
admits a bijective edge assignment generating `TauCeti.radoGraph` with probability `1` and another
bijective edge assignment generating `TauCeti.radoGraph` with probability `0`. -/
theorem exists_equiv_radoGraph_prob_one_and_prob_zero_invLogShiftSeq :
    (∃ f : {e : Finset ℕ // e.card = 2} ≃ ℕ,
      bernoulliProductMeasure (fun e ↦ ⟨invLogShiftSeq (f e), invLogShiftSeq_mem_Icc (f e)⟩)
        {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} = 1) ∧
    (∃ f : {e : Finset ℕ // e.card = 2} ≃ ℕ,
      bernoulliProductMeasure (fun e ↦ ⟨invLogShiftSeq (f e), invLogShiftSeq_mem_Icc (f e)⟩)
        {ω | Nonempty (randomSimpleGraph ω ≃g TauCeti.radoGraph)} = 0) := by
  constructor
  · exact exists_equiv_bernoulliProductMeasure_radoGraph_eq_one
      invLogShiftSeq_mem_Icc
      not_summable_invLogShiftSeq_pow
      not_summable_one_sub_invLogShiftSeq_pow
  · refine exists_equiv_bernoulliProductMeasure_radoGraph_eq_zero_of_not_eventually_ge
      invLogShiftSeq_mem_Icc ?_
    rintro ⟨ε, hε, hev⟩
    have hlt : ∀ᶠ n in atTop, invLogShiftSeq n < ε :=
      tendsto_invLogShiftSeq_zero.eventually (Iio_mem_nhds hε)
    obtain ⟨n, hge, hlt'⟩ := (hev.and hlt).exists
    linarith

end IntroductionObservations

end ProbabilityTheory

end Papers.arxiv_2405_16142
